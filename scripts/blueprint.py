#!/usr/bin/env python3
"""Check the annotated mathematics and export a dependency-ordered work list."""
import argparse
import collections
import graphlib
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "blueprint/src"
MANIFEST = ROOT / "blueprint/plan.json"
PIN = "db584cd6d46c92f209a44c0f1c829460d327499d"
SUPPLEMENTS = {
    "q1:upper": "Upper", "q1:almost": "Almost", "q1:orderBounded": "OrderBounded",
    "f1:consequences": "Generators", "f1:hilbert": "Comparison/Hilbert",
    "f1:comparison": "Comparison",
}
KINDS = "definition|lemma|theorem|proposition|corollary|obligation"
NODE = re.compile(
    r"\\begin\{(" + KINDS + r")\}(?:\[(.*?)\])?\s*"
    r"\\label\{([^}]+)\}\s*\\lean\{([^}]+)\}(.*?)\\end\{\1\}"
    r"(?:\s*\\begin\{proof\}(.*?)\\end\{proof\})?", re.S)
USES = re.compile(r"\\uses\{([^}]*)\}")
LABEL = re.compile(r"\\label\{([^}]+)\}")
REF = re.compile(r"\\(?:eq)?ref\{([^}]+)\}")


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


def dependencies(fragment):
    return list(dict.fromkeys(d.strip() for arg in USES.findall(fragment)
                              for d in arg.split(",")))


def scan():
    files = re.findall(r"\\input\{(chapters/[^}]+)\}", (SRC / "content.tex").read_text())
    require({SRC / (f + ".tex") for f in files} == set((SRC / "chapters").glob("*.tex")),
            "Missing chapter or chapter omitted from content.tex")
    nodes, names, labels, refs, owners = {}, set(), set(), {}, {}
    for file in files:
        path = SRC / (file + ".tex")
        source = re.sub(r"(?<!\\)%[^\n]*", "", path.read_text())
        for label in LABEL.findall(source):
            require(label not in labels, f"Duplicate label {label}")
            labels.add(label)
        matches = list(NODE.finditer(source))
        require(sum(m[0].count(r"\leanok") for m in matches) == source.count(r"\leanok"),
                f"Unattached Lean status in {file}")
        require(len(matches) == len(re.findall(r"\\begin\{(?:" + KINDS + r")\}", source))
                == source.count(r"\lean{"), f"{file} has malformed node annotations")
        require(sum(m[6] is not None for m in matches) == source.count(r"\begin{proof}"),
                f"Unattached proof in {file}")
        require(sum(m[0].count(r"\uses{") for m in matches) == source.count(r"\uses{"),
                f"Unattached dependency list in {file}")
        for m in matches:
            kind, title, label, name, statement, proof = m.groups()
            verified = label.endswith(":main") or label in SUPPLEMENTS
            for part in (statement, proof or ""):
                require(part.count(r"\leanok") == int(verified),
                        f"Incorrect Lean status in {label}")
            require(kind != "obligation", f"Unproved input {label}")
            require(kind == "definition" or (proof and USES.sub("", proof).strip()),
                    f"No proof for {label}")
            require(label not in nodes and name not in names, f"Duplicate node {label} or {name}")
            require(re.fullmatch(r"BL(?:\.[A-Za-z][A-Za-z0-9_']*)+", name),
                    f"Malformed declaration {name}")
            names.add(name)
            refs[label] = set(REF.findall(m[0]))
            for inside in LABEL.findall(m[0]):
                owners[inside] = label
            node = dict(kind=kind, title=title, name=name,
                        file=path.relative_to(ROOT).as_posix(),
                        start=source.count("\n", 0, m.start()) + 1,
                        end=source.count("\n", 0, m.end()) + 1,
                        statement=dependencies(statement), proof=dependencies(proof or ""))
            if label in SUPPLEMENTS:
                loc = f"Lean_Code/Supplements/{SUPPLEMENTS[label]}.lean"
                lines = (ROOT / loc).read_text().splitlines()
                ident = name.split(".")[-1]
                found = [i for i, t in enumerate(lines, 1)
                         if re.match(r"^theorem " + re.escape(ident) + r"\b", t)]
                require(len(found) == 1, f"Missing or ambiguous {name} in {loc}")
                node["lean_file"] = loc
                node["lean_line"] = found[0]
            nodes[label] = node
    require(SUPPLEMENTS.keys() <= nodes.keys(), "Missing supplementary results")
    edges = {k: list(dict.fromkeys(n["statement"] + n["proof"])) for k, n in nodes.items()}
    for key, deps in edges.items():
        require(set(deps) <= nodes.keys(), f"{key} unknown dependencies {set(deps)-nodes.keys()}")
        require(refs[key] <= labels, f"{key} unknown references {refs[key]-labels}")
    order = list(graphlib.TopologicalSorter(edges).static_order())
    ancestors = {}
    uncovered = {}
    for key in order:
        ancestors[key] = {key}.union(*(ancestors[d] for d in edges[key]))
        missing = {owners[r] for r in refs[key] if r in owners} - ancestors[key]
        if missing:
            uncovered[key] = sorted(missing)
    return {k: nodes[k] for k in order}, edges, ancestors, uncovered


def showcase(nodes, partial):
    paper = (ROOT / "paper.tex").read_text()
    source = (ROOT / "Showcase.tex").read_text()
    original = {m[1]: paper.count("\n", 0, m.start()) + 1
                for m in re.finditer(r"^\\answer\{([^}]+)\}", paper, re.M)}
    entries = re.findall(r"^\\result\{([^}]+)\}\{[^}]*\}\{([^}]+)\}", source, re.M)
    require([k for k, _ in entries] == list(original), "Showcase must follow the manuscript")
    results = (ROOT / "Results/results.tex").read_text()
    links = re.findall(r"\\lean\{(\d+)\}\{([a-z]\d+)\}", results)
    require([key.upper() for _, key in links] == list(original),
            "The linked results must follow the manuscript")
    lean = (ROOT / "Showcase.lean").read_text().splitlines()
    for line, name in links:
        require(1 <= int(line) <= len(lean) and
                re.match(r"^def " + re.escape(name) + r"\b", lean[int(line)-1]),
                f"Stale Lean link in Results/results.tex for {name} at line {line}")
    targets = {}
    for code, name in entries:
        label = code.lower() + ":main"
        if partial and label not in nodes:
            continue
        require(label in nodes and nodes[label]["name"] == name, f"Missing target {code}, {name}")
        require(nodes[label]["kind"] in ("theorem", "corollary", "proposition"),
                f"Not a theorem {label}")
        targets[code] = {"paper_start": original[code], "target": label,
                         "statement": f"BL.Statements.{code.lower()}",
                         "theorem": f"BL.Showcase.{code.lower()}"}
    require({s for s in nodes if s.endswith(":main")} == {v["target"] for v in targets.values()},
            "Unlisted main result")
    return targets


def check_mathlib(path):
    head = subprocess.check_output(["git", "-C", path, "rev-parse", "HEAD"], text=True).strip()
    require(head == PIN, f"Expected mathlib {PIN}, got {head}")
    anchors = json.loads((ROOT / "blueprint/mathlib.json").read_text())
    for file, snippets in anchors.items():
        text = (path / "Mathlib" / file).read_text()
        for snippet in snippets:
            require(snippet in text, f"Missing {snippet} in {file}")
    print(f"Found {sum(map(len, anchors.values()))} source anchors in {len(anchors)} mathlib files.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--target", help="List prerequisites for one node, e.g. Q7 or a1:labels")
    parser.add_argument("--write", action="store_true", help="Refresh blueprint/plan.json")
    parser.add_argument("--web", action="store_true", help="Compare plasTeX declarations and anchors")
    parser.add_argument("--mathlib", type=Path, help="Local checkout of pinned mathlib")
    parser.add_argument("--draft", action="store_true", help="Report incomplete targets during editing")
    options = parser.parse_args()
    nodes, edges, closure, missing = scan()
    targets = showcase(nodes, options.draft)
    if missing:
        print("References outside dependency closure", missing, file=sys.stderr)
        require(options.draft, "Add missing dependencies")
    if options.draft:
        print("Nonessential nodes", sorted(set(nodes) - set().union(
            *(closure[v["target"]] for v in targets.values()))))
    else:
        data = {"mathlib": PIN, "targets": targets, "nodes": nodes}
        payload = json.dumps(data, ensure_ascii=False, indent=2) + "\n"
        if options.write:
            MANIFEST.write_text(payload)
        else:
            require(MANIFEST.exists() and MANIFEST.read_text() == payload,
                    "Stale plan. Run python3 scripts/blueprint.py --write")
    if options.target:
        key = targets[options.target]["target"] if options.target in targets else options.target
        require(key in closure, f"Unknown target {key}")
        for label, item in nodes.items():
            if label in closure[key]:
                print(f"{label:23} {item['name']:36} {item['file']}:{item['start']}-{item['end']}")
    if options.mathlib:
        check_mathlib(options.mathlib)
    if options.web:
        generated = (ROOT / "blueprint/lean_decls").read_text().splitlines()
        require(collections.Counter(generated) == collections.Counter(n["name"] for n in nodes.values()),
                "plasTeX declarations differ from blueprint")
        web = ROOT / "blueprint/web"
        pages = [p for p in web.glob("*.html") if not p.name.startswith("dep_graph")]
        anchors = set(re.findall(r'id="([^"]+)"', "\n".join(p.read_text() for p in pages)))
        require(nodes.keys() <= anchors, f"Missing HTML anchors {nodes.keys()-anchors}")
        require((web / "dep_graph_document.html").stat().st_size > 0, "Graph missing")
    print(f"{len(targets)} targets, {len(nodes)} nodes, {sum(map(len, edges.values()))} edges, "
          f"{sum(n['kind']=='definition' for n in nodes.values())} definitions. Graph is acyclic.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError) as err:
        sys.exit(str(err))
