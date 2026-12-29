#!/usr/bin/env python3
"""Render the mathematical blueprint. Run make verify-complete for Lean checks."""
import json
from html import escape
from pathlib import Path
import re
import shutil
import subprocess
import sys

from blueprint import ROOT, SRC, four_targets, require, scan, showcase

four = "--four" in sys.argv
source = SRC
WEB = ROOT / "blueprint/web"
if four:
    # The plugin writes lean_decls in the parent of its working directory.
    # Isolate that generated inventory from the first collection.
    source = ROOT / ".build/four/src"
    WEB = source.parent / "web"
    source.mkdir(parents=True, exist_ok=True)
    for folder in ("four", "macros"):
        shutil.copytree(SRC / folder, source / folder, dirs_exist_ok=True)
    for file in ("four-content.tex", "plastex.cfg"):
        shutil.copyfile(SRC / file, source / file)
    shutil.copyfile(SRC / "four-web.tex", source / "web.tex")
nodes, edges, closure, missing = scan(four)
targets = four_targets(nodes) if four else showcase(nodes, False)
require(not missing, "Fix the reference graph first")
WEB.mkdir(exist_ok=True)
plastex = Path(sys.executable).with_name("plastex")
subprocess.run([str(plastex) if plastex.exists() else "plastex", "-c", "plastex.cfg", "web.tex"], cwd=source, check=True)
pages = {path.name: path.read_text() for path in WEB.glob("*.html")}
graph_page = "dep_graph_document.html"
locations = {k: file + "#" + k for file, text in pages.items() if file != graph_page
             for k in nodes if f'id="{k}"' in text}
require(locations.keys() == nodes.keys(), "Missing generated destinations")

# The default Lean Blueprint template assumes every declaration has documentation
# online. Auxiliary names can describe a different proof route.
for file, page in pages.items():
    page = re.sub(r'<a [^>]*href="https://leanprover-community.github.io/mathlib4_docs/find/'
                  r'#doc/(BL\.[^"]+)"[^>]*>[^<]+</a>',
                  r'<code class="lean_decl">\1</code>', page)
    # plasTeX can serialize a nested group inside a substack as an environment.
    # MathJax needs the original TeX grouping braces in both pages and modals.
    page = page.replace(r"\begin{bgroup}", "{").replace(r"\end{bgroup}", "}")
    pages[file] = page.replace("Lean declarations", "Blueprint names")

# Label every main result with its question code. The optional selector shows the
# induced subgraph of a single route. A path in the reduced graph must exist for
# each mathematical dependency, including those omitted by transitive reduction.
page = pages[graph_page]
start = page.index(".renderDot(") + len(".renderDot(")
finish = page.index(")", page.index("\x60", start + 1))
dot = page[start + 1:finish - 1]
incoming = {k: set() for k in nodes}
for src, dst in re.findall(r'"([^"]+)" -> "([^"]+)"', dot):
    require(src in edges[dst], f"Unexpected edge {src} -> {dst}")
    incoming[dst].add(src)
for key in nodes:
    require({key}.union(*(closure[d] for d in incoming[key])) == closure[key],
            f"Missing generated prerequisite for {key}")
require(set(re.findall(r'id="([^"]+)_modal"', page)) == nodes.keys(), "Missing graph modal")


def relabel(match):
    key, attr = match.groups()
    if key not in nodes or "label=" not in attr:
        return match[0]
    group, short = key.split(":")
    label = group.upper() if short == "main" else f"{group.upper()} · {short}"
    attr = re.sub(r'label=("[^"]*"|[^,\]\s]+)', f'label="{label}"', attr)
    if short == "main":
        attr += ',penwidth=3,fontsize=18'
    return f'"{key}" [{attr}]'


dot = re.sub(r'"([^"]+)"\s*\[([^\]]+)\]', relabel, dot)
slices = {"all": list(nodes)}
links = []
for code, target in targets.items():
    key = target["target"]
    slices[code] = sorted(closure[key])
    links.append(f'<a href="{locations[key]}">{escape(code)}</a> '
                 f'<a href="{graph_page}?target={code}">graph ({len(closure[key])})</a>')
nav = '<p style="line-height:2">' + ' &nbsp; · &nbsp; '.join(links) + '</p>'
pages["index.html"] = pages["index.html"].replace("</div> <!--main-text -->",
                                                  nav + "</div> <!--main-text -->", 1)
options = ''.join(f'<option value="{code}">{code if code != "all" else "All results"}</option>'
                  for code in slices)
page = page[:start] + "selectedDot" + page[finish:]
page = page.replace('<h1 id="doc_title">Dependencies</h1>',
                    '<h1 id="doc_title">Dependencies</h1>'
                    '<select aria-label="Show prerequisites for" id="route" '
                    'style="margin: 0 1rem; font-size: 1rem">' + options + '</select>')
controls = """
const routes = %s;
const selector = document.querySelector('#route');
const q = new URLSearchParams(location.search).get('target');
selector.value = Object.hasOwn(routes, q) ? q : 'all';
selector.onchange = () => { location.search = '?target=' + selector.value; };
const visible = new Set(routes[selector.value]);
const allDot = %s;
const selectedDot = allDot.split(';').filter(part => {
  const keys = part.match(/"[a-z0-9]+:[a-zA-Z0-9_-]+"/g) || [];
  return keys.every(k => visible.has(k.slice(1, -1)));
}).join(';');
""" % (json.dumps(slices), json.dumps(dot, ensure_ascii=False))
pages[graph_page] = page.replace('const graphContainer =', controls + 'const graphContainer =', 1)
for file, page in pages.items():
    require("#doc/BL." not in page, "Unexpected declaration URL")
    (WEB / file).write_text(page)
print(f"Verified the transitive closure of all {len(nodes)} web nodes.")
