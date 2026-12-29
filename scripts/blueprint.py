#!/usr/bin/env python3
"""Check the two dependency inventories, the Lean links and the optional source anchors."""
import argparse
import graphlib
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = ROOT / "blueprint/plan.json"
FOUR = ROOT / "blueprint/four"
FOUR_TITLES = {
    "RK": "The Riesz–Kantorovich formula",
    "CM": "Uniformity of Calderón couples",
    "FX": "Projections from the bidual",
    "AB": "Weakly Fatou norms on C[0,1]",
}
PIN = "db584cd6d46c92f209a44c0f1c829460d327499d"
KINDS = "definition|lemma|theorem|proposition|corollary|obligation"
NODE = re.compile(
    r"\\begin\{(" + KINDS + r")\}(?:\[(.*?)\])?\s*"
    r"\\label\{([^}]+)\}\s*\\lean\{([^}]+)\}(.*?)\\end\{\1\}"
    r"(?:\s*\\begin\{proof\}(.*?)\\end\{proof\})?", re.S)
USES = re.compile(r"\\uses\{([^}]*)\}")
def require(cond, msg):
    if not cond:
        raise ValueError(msg)


def inventory(four=False):
    """The graph is a snapshot. All build checks work without the old TeX sources."""
    path = FOUR / "plan.json" if four else MANIFEST
    plan = json.loads(path.read_text())
    require(plan["mathlib"] == PIN, f"Unexpected mathlib revision in {path}")
    nodes, targets = plan["nodes"], plan["targets"]
    expected = set(t["target"] for t in targets.values())
    require({k for k in nodes if k.endswith(":main")} == expected,
            f"Missing or unlisted main result in {path}")
    edges = {k: list(dict.fromkeys(n["statement"] + n["proof"])) for k, n in nodes.items()}
    closure = {}
    for key in graphlib.TopologicalSorter(edges).static_order():
        require(key in nodes, f"Missing prerequisite {key}")
        closure[key] = {key}.union(*(closure[k] for k in edges[key]))
        if "lean_file" in nodes[key]:
            node = nodes[key]
            check_line(node["lean_file"], node["lean_line"], "theorem", node["name"].split(".")[-1])
    if four:
        require(list(targets) == list(FOUR_TITLES), "Unexpected target order")
        for code, goal in targets.items():
            require(plan["routes"][code] == [n for n in nodes if n in closure[goal["target"]]],
                    f"Incorrect dependency order for {code}")
    return plan, closure


def check_line(path, line, kind, name):
    lines = (ROOT / path).read_text().splitlines()
    require(1 <= line <= len(lines) and
            re.match(r"^" + kind + " " + re.escape(name) + r"\b", lines[line-1]),
            f"Expected {kind} {name} at {path}:{line}")


def public_names(goals):
    """Keep the original problem codes independent of the public Lean identifiers."""
    names = {}
    for code, goal in goals.items():
        name = goal["statement"].removeprefix("BL.Statements.")
        require(re.fullmatch(r"[a-zA-Z][a-zA-Z0-9_]*", name) and
                goal["theorem"] == "BL.Showcase." + name, f"Invalid showcase names for {code}")
        require(name not in names.values(), f"Duplicate Lean identifier {name}")
        names[code] = name
    return names


def check_article():
    source = (ROOT / "Results/results.tex").read_text()
    goals = {k: v for kind in (False, True) for k, v in inventory(kind)[0]["targets"].items()}
    names = public_names(goals)
    links = re.findall(r"\\lean\{(\d+)\}\{(\w+)\}\{(\d+)\}", source)
    require([name for _, name, _ in links] == list(names.values()), "Article and public results differ")
    labels = re.findall(r"\\label\{(?:thm|cor):([a-z]+\d*)\}", source)
    require(labels == [k.lower() for k in goals], "Missing or out-of-order theorem label")
    for statement, name, proof in links:
        check_line("Showcase.lean", int(statement), "def", name)
        check_line("Showcase_WithProofs.lean", int(proof), "theorem", name)
    extras = re.findall(r"\\support\{([^}]+)\}\{(\d+)\}", source)
    for module, line in extras:
        path = ROOT / "Lean_Code" / (module + ".lean")
        lines = path.read_text().splitlines()
        require(1 <= int(line) <= len(lines) and lines[int(line)-1].startswith("theorem "),
                f"Stale supplementary link to {module}:{line}")
    print(f"Checked {len(links)} statement/proof pairs and {len(extras)} supplementary links.")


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
    parser.add_argument("--target", help="List prerequisites for a result or node, e.g. RK or ab:step")
    parser.add_argument("--four", action="store_true", help="Use the second dependency inventory")
    parser.add_argument("--mathlib", type=Path, help="Local checkout of pinned mathlib")
    options = parser.parse_args()
    four = options.four or (options.target or "").split(":")[0].upper() in FOUR_TITLES
    plan, closure = inventory(four)
    nodes, targets = plan["nodes"], plan["targets"]
    if options.target:
        code = options.target.upper()
        key = targets[code]["target"] if code in targets else options.target
        require(key in closure, f"Unknown target {key}")
        for label, item in nodes.items():
            if label in closure[key]:
                print(f"{label:23} {item['name']:36} {item['title']}")
    if four:
        check_four_sources(options.mathlib)
    else:
        check_article()
        if options.mathlib:
            check_mathlib(options.mathlib)
    print(f"{len(targets)} targets and {len(nodes)} nodes. Graph is acyclic.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError) as err:
        sys.exit(str(err))
