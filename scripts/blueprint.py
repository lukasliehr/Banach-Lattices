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
FOUR = ROOT / "blueprint/four"
FOUR_TITLES = {
    "RK": "The Riesz–Kantorovich formula",
    "CM": "Uniformity of Calderón couples",
    "FX": "Projections from the bidual",
    "AB": "Weakly Fatou norms on C[0,1]",
}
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


def scan(four=False):
    folder = "four" if four else "chapters"
    content = "four-content.tex" if four else "content.tex"
    files = re.findall(r"\\input\{(" + folder + r"/[^}]+)\}", (SRC / content).read_text())
    require({SRC / (f + ".tex") for f in files} == set((SRC / folder).glob("*.tex")),
            f"Missing chapter or chapter omitted from {content}")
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
            if four:
                prefix = path.stem
                require(label.startswith(prefix + ":") and name.startswith("BL." + prefix.upper() + "."),
                        f"Unexpected namespace or label in {file}: {label}, {name}")
                require(title and USES.sub("", statement).strip(), f"Empty title or statement {label}")
                require(kind != "definition" or proof is None, f"Separate the proof from {label}")
                require(re.fullmatch(r"[a-z]+:[a-zA-Z0-9_-]+", label), f"Invalid label {label}")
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
    if not four:
        require(SUPPLEMENTS.keys() <= nodes.keys(), "Missing supplementary results")
    edges = {k: list(dict.fromkeys(n["statement"] + n["proof"])) for k, n in nodes.items()}
    for key, deps in edges.items():
        require(set(deps) <= nodes.keys(), f"{key} unknown dependencies {set(deps)-nodes.keys()}")
        require(refs[key] <= labels, f"{key} unknown references {refs[key]-labels}")
        if four:
            require(all(dep.split(':')[0] == key.split(':')[0] for dep in deps),
                    f"Unexpected inter-chapter dependency in {key}")
    order = list(graphlib.TopologicalSorter(edges).static_order())
    ancestors = {}
    uncovered = {}
    for key in order:
        ancestors[key] = {key}.union(*(ancestors[d] for d in edges[key]))
        missing = {owners[r] for r in refs[key] if r in owners} - ancestors[key]
        if missing:
            uncovered[key] = sorted(missing)
    if four:
        for i, key in enumerate(order):
            nodes[key]["order"] = i + 1
            nodes[key]["status"] = "verified" if key.endswith(":main") else "blueprint"
    return {k: nodes[k] for k in order}, edges, ancestors, uncovered


def four_targets(nodes):
    paper = (ROOT / "four-solutions.tex").read_text()
    statements = (ROOT / "Results/four-statements.tex").read_text()
    questions = [key.upper() for key in re.findall(
        r"^\\questionhead\{\d+\}\{.*?\}\{([a-z]+)\}", paper, re.M)]
    require(questions == list(FOUR_TITLES), "Unexpected manuscript questions or order")
    pairs = re.findall(r"\\target\{([^}]+)\}\{(\d+)\}", statements)
    links = [name for name, _ in pairs]
    showcase_lines = (ROOT / "Showcase.lean").read_text().splitlines()
    for name, line in pairs:
        code = name.split(".")[1].lower()
        require(1 <= int(line) <= len(showcase_lines) and
                re.match(r"^def " + re.escape(code) + r"\b", showcase_lines[int(line)-1]),
                f"Stale Lean link in four-statements.tex for {name} at line {line}")
    require(links == [f"BL.{k}.main" for k in questions], "Statement guide differs from manuscript")
    targets = {}
    for code, name in zip(questions, links):
        key = code.lower() + ":main"
        require(key in nodes and nodes[key]["name"] == name and nodes[key]["kind"] == "theorem",
                f"Missing Lean target {key} with name {name}")
        marker = r"\begin{theorem}\label{" + key + "}"
        require(paper.count(marker) == 1, f"Missing manuscript theorem {key}")
        targets[code] = {"title": FOUR_TITLES[code], "target": key,
                         "paper_start": paper[:paper.index(marker)].count("\n") + 1,
                         "statement": f"BL.Statements.{code.lower()}",
                         "theorem": f"BL.Showcase.{code.lower()}", "status": nodes[key]["status"],
                         "interface": f"blueprint/four/{code}.md",
                         "anchors": f"blueprint/four/{code}.json"}
    require({s for s in nodes if s.endswith(":main")} == {v["target"] for v in targets.values()},
            "Unlisted additional result")
    return targets


def check_four_sources(path=None):
    """Validate the source manifests, resolving mathlib only on an explicit library check."""
    if path:
        head = subprocess.check_output(["git", "-C", path, "rev-parse", "HEAD"], text=True).strip()
        require(head == PIN, f"Expected mathlib {PIN}, got {head}")
    count = 0
    for k in FOUR_TITLES:
        require((FOUR / f"{k}.md").is_file(), f"Missing interface for {k}")
        anchors = json.loads((FOUR / f"{k}.json").read_text())
        require(isinstance(anchors, dict) and anchors, f"Empty source inventory for {k}")
        for source, snippets in anchors.items():
            require(source.endswith(".lean") and ".." not in Path(source).parts,
                    f"Invalid source {source}")
            require(isinstance(snippets, list) and snippets and
                    all(isinstance(s, str) and s.strip() for s in snippets), f"Empty anchor in {source}")
            if source.startswith(".lake/packages/mathlib/Mathlib/"):
                if path is None:
                    continue
                file = path / source.removeprefix(".lake/packages/mathlib/")
            else:
                require(source.startswith("Lean_Code/"), f"Unexpected library source {source}")
                file = ROOT / source
            text = file.read_text()
            for snippet in snippets:
                require(snippet in text, f"{k} missing {snippet} in {file}")
                count += 1
    if path:
        print(f"Found {count} source anchors for the four additional results.")


def showcase(nodes, partial):
    paper = (ROOT / "paper.tex").read_text()
    source = (ROOT / "Showcase.tex").read_text()
    original = {m[1]: paper.count("\n", 0, m.start()) + 1
                for m in re.finditer(r"^\\answer\{([^}]+)\}", paper, re.M)}
    entries = re.findall(r"^\\result\{([^}]+)\}\{[^}]*\}\{([^}]+)\}", source, re.M)
    require([k for k, _ in entries] == list(original), "Showcase must follow the manuscript")
    results = (ROOT / "Results/results.tex").read_text()
    links = re.findall(r"\\lean\{(\d+)\}\{([a-z]+\d*)\}", results)
    require([key.upper() for _, key in links] == [*original, *FOUR_TITLES],
            "The linked results must follow both manuscripts")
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
    parser.add_argument("--four", action="store_true", help="use the four new mathematical chapters")
    parser.add_argument("--target", help="List prerequisites for one target or node, e.g. RK or ab:step")
    parser.add_argument("--write", action="store_true", help="Refresh blueprint/plan.json")
    parser.add_argument("--web", action="store_true", help="Compare plasTeX declarations and anchors")
    parser.add_argument("--mathlib", type=Path, help="Local checkout of pinned mathlib")
    parser.add_argument("--draft", action="store_true", help="Report incomplete targets during editing")
    options = parser.parse_args()
    four = options.four or (options.target or "").split(":")[0].upper() in FOUR_TITLES
    manifest = FOUR / "plan.json" if four else MANIFEST
    nodes, edges, closure, missing = scan(four)
    targets = four_targets(nodes) if four else showcase(nodes, options.draft)
    if four and not options.draft:
        check_four_sources(options.mathlib)
    if missing:
        print("References outside dependency closure", missing, file=sys.stderr)
        require(options.draft, "Add missing dependencies")
    if options.draft:
        print("Nonessential nodes", sorted(set(nodes) - set().union(
            *(closure[v["target"]] for v in targets.values()))))
    else:
        data = {"mathlib": PIN, "targets": targets, "nodes": nodes}
        if four:
            packages = json.loads((ROOT / "lake-manifest.json").read_text())["packages"]
            require(any(p["name"] == "mathlib" and p["rev"] == PIN for p in packages),
                    "The blueprint and Lake mathlib revisions differ")
            data["manuscript"] = "four-solutions.tex"
            data["toolchain"] = (ROOT / "lean-toolchain").read_text().strip()
            data["statement_checks"] = "blueprint/four/Statements.md"
            data["library_declarations"] = "blueprint/four/interfaces.json"
            data["routes"] = {k: [n for n in nodes if n in closure[goal["target"]]]
                              for k, goal in targets.items()}
            main_nodes = set().union(*data["routes"].values())
            data["supplementary"] = [n for n in nodes if n not in main_nodes]
        payload = json.dumps(data, ensure_ascii=False, indent=2) + "\n"
        if options.write:
            manifest.write_text(payload)
        else:
            require(manifest.exists() and manifest.read_text() == payload,
                    "Stale plan. Run make " + ("four-plan" if four else "plan"))
    if options.target:
        code = options.target.upper()
        key = targets[code]["target"] if code in targets else options.target
        require(key in closure, f"Unknown target {key}")
        for label, item in nodes.items():
            if label in closure[key]:
                print(f"{label:23} {item['name']:36} {item['file']}:{item['start']}-{item['end']}")
    if options.mathlib and not four:
        check_mathlib(options.mathlib)
    if options.web:
        build = ROOT / (".build/four" if four else "blueprint")
        generated = (build / "lean_decls").read_text().splitlines()
        require(collections.Counter(generated) == collections.Counter(n["name"] for n in nodes.values()),
                "plasTeX declarations differ from blueprint")
        web = build / "web"
        pages = [p for p in web.glob("*.html") if not p.name.startswith("dep_graph")]
        anchors = set(re.findall(r'id="([^"]+)"', "\n".join(p.read_text() for p in pages)))
        require(nodes.keys() <= anchors, f"Missing HTML anchors {nodes.keys()-anchors}")
        require((web / "dep_graph_document.html").stat().st_size > 0, "Graph missing")
    print(f"{len(targets)} targets, {len(nodes)} nodes, {sum(map(len, edges.values()))} edges, "
          f"{sum(n['kind']=='definition' for n in nodes.values())} definitions. Graph is acyclic.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError) as err:
        sys.exit(str(err))
