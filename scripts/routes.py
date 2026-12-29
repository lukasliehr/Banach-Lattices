#!/usr/bin/env python3
"""Build a portable, searchable route index. Run after the final LaTeX pass."""
from pathlib import Path
import json
import re
import sys
from blueprint import ROOT, FOUR_TITLES, scan, showcase, four_targets, require

four = "--four" in sys.argv
nodes, edges, closure, errors = scan(four)
require(not errors, "Incomplete dependencies")
targets = four_targets(nodes) if four else showcase(nodes, False)
if four:
    titles = FOUR_TITLES
else:
    tex = (ROOT / "Showcase.tex").read_text()
    titles = dict(re.findall(r"^\\result\{([^}]+)\}\{([^}]+)\}", tex, re.M))
aux = (ROOT / ".build" / ("four-blueprint.aux" if four else "Showcase_WithProofs.aux")).read_text()
where = {k: (n, int(p)) for k, n, p in
         re.findall(r"\\newlabel\{([^}]+)\}\{\{([\d.]+)\}\{(\d+)\}", aux)}
require(nodes.keys() <= where.keys(), f"Missing PDF labels {nodes.keys()-where.keys()}")
data = {"entries": [], "goals": {code: [d["target"], titles[code]] for code, d in targets.items()},
        "formal": {d["target"]: [d["statement"], d["theorem"]] for d in targets.values()},
        "supplements": {key: n["lean_file"] + "#L" + str(n["lean_line"])
                        for key, n in nodes.items() if "lean_file" in n}}
for k, n in nodes.items():
    number, page = where[k]
    data["entries"].append([k, n["name"], n["kind"], n["title"], number, page,
                            n["statement"], n["proof"], n["file"], n["start"], n["end"]])
template = Path(__file__).with_name("routes.html.in").read_text()
if four:
    template = template.replace("Banach lattices", "Four problems in Banach lattice theory")
    template = template.replace("blueprint.pdf", "four-blueprint.pdf").replace("results.pdf", "four-statements.pdf")
    template = re.sub(r"<p>Lean has verified .*?</p>",
        "<p>Choose a problem to see its mathematical prerequisites in dependency order. "
        "Lean has verified all four main conclusions. Each page link opens the proof companion. "
        "Open a row for its source and implementation notes.</p>", template)
    template = template.replace("  add(detail,'b','Source');", """
  add(detail,'b','Proof and library notes');
  const chapter=id.split(':')[0].toUpperCase();
  add(detail,'a','Interface and review','../blueprint/four/'+chapter+'.md');
  add(detail,'a','Library sources','../blueprint/four/'+chapter+'.json');
  add(detail,'b','Source');""")
text = json.dumps(data, ensure_ascii=False, separators=(",", ":")).replace("<", r"\u003c")
(ROOT / "Results" / ("four-routes.html" if four else "routes.html")).write_text(
    template.replace("/*DATA*/", text))
print(f"Indexed {len(nodes)} PDF destinations and {len(targets)} result routes.")
