#!/usr/bin/env python3
"""Read an original mathematical proof from Git history without restoring the TeX files."""
import argparse
from functools import cache
import json
import re
import sys
import subprocess

from blueprint import FOUR, FOUR_TITLES, NODE, ROOT, USES, require, inventory as graph

REVISION = json.loads((FOUR / "plan.json").read_text())["source_revision"]


@cache
def archived(path):
    result = subprocess.run(["git", "show", f"{REVISION}:{path}"], cwd=ROOT,
                            capture_output=True, text=True)
    require(result.returncode == 0, f"The optional proof archive needs commit {REVISION} in local Git history.")
    return result.stdout


def sections(path):
    source = re.sub(r"(?<!\\)%[^\n]*", "", archived(path))
    context, items, previous = [], {}, 0
    for m in NODE.finditer(source):
        gap = source[previous:m.start()].strip()
        if gap:
            context.append(gap)
        label = m[3]
        items[label] = {
            "statement_tex": USES.sub("", m[5]).replace(r"\leanok", "").strip(),
            "proof_tex": USES.sub("", m[6] or "").replace(r"\leanok", "").strip(),
            "preceding_context_tex": list(context),
        }
        previous = m.end()
    return items


def inventory():
    plan, closure = graph(True)
    nodes = plan["nodes"]
    docs = {tag: (FOUR / f"{tag}.md").read_text() for tag in FOUR_TITLES}
    anchors = {tag: json.loads((FOUR / f"{tag}.json").read_text()) for tag in FOUR_TITLES}
    statements = {key: value for tag in FOUR_TITLES
                  for key, value in sections("blueprint/src/four/" + tag.lower() + ".tex").items()}
    require(statements.keys() == nodes.keys(), "Plan and chapter inventories differ")
    macros = "\n".join(archived("blueprint/src/macros/" + name) for name in ("common.tex", "four.tex"))
    names = json.loads((FOUR / "interfaces.json").read_text())
    goals = (FOUR / "Statements.md").read_text()
    parts = re.split(r"^## ([A-Z]+)$", goals, flags=re.M)
    require(parts[1::2] == list(FOUR_TITLES), "Unexpected statement blocks")
    target_types = {k: parts[0] + "## " + k + b for k, b in zip(parts[1::2], parts[2::2])}
    return plan, closure, docs, anchors, statements, macros, names, target_types


def packet(key, data):
    plan, closure, docs, anchors, statements, macros, names, target_types = data
    if key.upper() in plan["targets"]:
        key = plan["targets"][key.upper()]["target"]
    require(key in closure, f"Unknown four-problem node {key}")
    nodes = plan["nodes"]
    tag = key.split(":")[0].upper()
    deps = [k for k in nodes if k != key and k in closure[key]]
    return {
        "status": nodes[key]["status"],
        "public_result": plan["targets"][tag],
        "toolchain": plan["toolchain"],
        "mathlib": plan["mathlib"],
        "problem": tag,
        "source_revision": REVISION,
        "manuscript": plan["manuscript"],
        "target": {"id": key, **nodes[key], **statements[key]},
        "chapter_goal_markdown": target_types[tag],
        "prerequisites": [
            {"id": dep, **nodes[dep], "statement_tex": statements[dep]["statement_tex"]}
            for dep in deps
        ],
        "interface_markdown": docs[tag],
        "library_declarations": names["common"] + names[tag],
        "source_anchors": anchors[tag],
        "macros_tex": macros,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("node", nargs="?", help="problem code or individual label")
    parser.add_argument("--check", action="store_true", help="validate all task packets in memory")
    args = parser.parse_args()
    data = inventory()
    if args.check:
        nodes = data[0]["nodes"]
        for key in nodes:
            task = packet(key, data)
            seen = set()
            for item in [*task["prerequisites"], task["target"]]:
                need = set(item["statement"]) | set(item["proof"])
                require(need <= seen, f"Task {key} missing {need-seen} before {item['id']}")
                require(item["statement_tex"] and item["status"] in {"verified", "blueprint"}, f"Bad task {key}")
                seen.add(item["id"])
            node = task["target"]
            require((node["kind"] == "definition") == (not node["proof_tex"]), key)
            lines = archived(node["file"]).splitlines()
            block = "\n".join(lines[node["start"]-1:node["end"]])
            require(r"\label{" + key + "}" in block, f"Stale source range for {key}")
        print(f"Checked {len(nodes)} tasks and their complete prerequisite order.")
    elif args.node:
        print(json.dumps(packet(args.node, data), ensure_ascii=False, indent=2))
    else:
        parser.error("Pass a node such as ab:step, a target such as RK, or --check.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError) as exc:
        sys.exit(str(exc))
