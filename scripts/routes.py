#!/usr/bin/env python3
"""Build a portable, searchable route index. Run after the final LaTeX pass."""
from pathlib import Path
import json
import re
from blueprint import ROOT, scan, showcase, require

nodes, edges, closure, errors = scan()
require(not errors, "Incomplete dependencies")
targets = showcase(nodes, False)
tex = (ROOT / "Showcase.tex").read_text()
titles = dict(re.findall(r"^\\result\{([^}]+)\}\{([^}]+)\}", tex, re.M))
aux = (ROOT / ".build/Showcase_WithProofs.aux").read_text()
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
text = json.dumps(data, ensure_ascii=False, separators=(",", ":")).replace("<", r"\u003c")
(ROOT / "Results/routes.html").write_text(template.replace("/*DATA*/", text))
print(f"Indexed {len(nodes)} PDF destinations and {len(targets)} result routes.")
