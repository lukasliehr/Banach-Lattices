#!/usr/bin/env python3
"""Check public signatures, blueprint targets, module coverage and transitive axiom use."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys

from four_interfaces import comparisons
from blueprint import check_article, public_names

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}
FOUR_SUPPLEMENTS = {
    "BL.CM.nonuniform": "CM/Uniformity",
    "BL.CM.complex": "CM/Complex",
    "BL.CM.idealSum": "CM/General",
    "BL.CM.fixedInput": "CM/Fixed",
    "BL.CM.fixedInputGeneral": "CM/General/Fixed",
    "BL.CM.fixedInputIdeals": "CM/General",
    "BL.FX.constants": "FX/Constants",
    "BL.FX.projectionConstants": "FX/Projection",
    "BL.FX.short": "FX/Short",
    "BL.FX.order_continuous_dual_zero": "FX/Short",
    "BL.AB.step": "AB/Step",
}
SUPPORTING = [
    "BL.Q7.functionIdeal", "BL.Q7.sequenceIdeal", "BL.Q6.basis_iff",
    "BL.F1.free", "BL.F1.freeP", "BL.F1.pConvex_iff", "BL.F1.all_targets",
    "BL.F8.represent", "BL.A1.joint", "BL.A3.coloring", "BL.F1.wcg_of_complemented",
    "BL.F1.noCanonicalGenerators", "BL.F1.noCanonicalGeneratorsP",
    "BL.RK.operators", "BL.RK.System.decompose", "BL.CM.obstruction",
    "BL.FX.exists_projection_iff", *FOUR_SUPPLEMENTS,
]


def entries(file, kind, codes):
    result = {}
    pattern = re.compile(r"^" + kind + r" (\w+)\b(\.\{[a-z,]+\})?")
    for line, text in enumerate((ROOT / file).read_text().splitlines(), 1):
        m = pattern.match(text)
        if m:
            if m[1] not in codes:
                sys.exit(f"Unlisted {kind} {m[1]} in {file}.")
            code = codes[m[1]]
            if code in result:
                sys.exit(f"Duplicate {kind} for {code} in {file}.")
            result[code] = (m[2] or "", line)
    return result


def report(plan, names, stmts, proofs, counts, axioms):
    version = (ROOT / "lean-toolchain").read_text().strip().split(":")[-1]
    result = [
        "# Lean verification",
        "",
        f"Lean {version} checked all {len(names)} public theorems. "
        f"The audit covered {int(counts[1]):,} declarations in {counts[2]} project modules. "
        f"The pinned mathlib revision is [{plan['mathlib'][:12]}]"
        f"(https://github.com/leanprover-community/mathlib4/tree/{plan['mathlib']}).",
        "",
        "Each row links the results article to the exact proposition and its proof. "
        "The last column names the construction in the proof library.",
        "",
        "| Problem | Statement | Proof | Construction |",
        "| --- | --- | --- | --- |",
    ]
    article = (ROOT / "Results/results.tex").read_text().splitlines()
    for code in names:
        goal = plan["targets"][code]
        base = plan["nodes"][goal["target"]]["name"]
        line, = [i for i, t in enumerate(article, 1)
                 if re.search(r"\\label\{(?:thm|cor):" + code.lower() + r"\}", t)]
        result.append(f"| [{code}](../Results/results.tex#L{line}) "
                      f"| [{goal['statement']}](../Showcase.lean#L{stmts[code][1]}) "
                      f"| [{goal['theorem']}](../Showcase_WithProofs.lean#L{proofs[code][1]}) "
                      f"| {base} |")
    result += ["", "## Supplementary results", ""]
    for node in plan["nodes"].values():
        if "lean_file" in node:
            result.append(f"- [{node['name']}](../{node['lean_file']}#L{node['lean_line']})")
    for name, module in FOUR_SUPPLEMENTS.items():
        path = f"Lean_Code/{module}.lean"
        source = (ROOT / path).read_text().splitlines()
        decl = name.split(".")[-1]
        line, = [i for i, t in enumerate(source, 1)
                 if re.match(r"^theorem " + re.escape(decl) + r"\b", t)]
        result.append(f"- [{name}](../{path}#L{line})")
    result += [
        "",
        "## Axioms",
        "",
        "Every public theorem uses only " + ", ".join(f"`{a}`" for a in sorted(axioms)) + ". "
        "The [declaration audit](../scripts/Audit.lean) rejects any other axiom, "
        "including the placeholder axiom, anywhere in the project modules.",
        "",
        "Run **make verify-complete** at the repository root to reproduce the checks. "
        "Run **make report** to refresh this file. For a separate replay of compiled "
        "proofs by the Lean kernel, run **make replay**.",
        "",
        "Lean checks the four additional "
        "[expanded propositions](../blueprint/four/Statements.md) against the public "
        "statements and the internal construction targets by definitional equality. "
        "[The second guide](../blueprint/four/README.md) and "
        "[the review](../blueprint/Review.md) record alternate constructions and "
        "proofs. The graphs record the original mathematical dependencies.",
    ]
    (ROOT / "blueprint/verification.md").write_text("\n".join(result) + "\n")


def check():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--complete", action="store_true", help="require every manuscript target")
    parser.add_argument("--report", action="store_true", help="regenerate blueprint/verification.md")
    args = parser.parse_args()
    check_article()
    plan = json.loads((ROOT / "blueprint/plan.json").read_text())
    four = json.loads((ROOT / "blueprint/four/plan.json").read_text())
    plan["targets"].update(four["targets"])
    plan["nodes"].update(four["nodes"])
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    rev = next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib")
    if plan["mathlib"] != rev or four["mathlib"] != rev:
        sys.exit("Blueprint and Lake use different mathlib revisions.")
    goals = plan["targets"]
    codes = {name: code for code, name in public_names(goals).items()}
    stmts = entries("Showcase.lean", "def", codes)
    proofs = entries("Showcase_WithProofs.lean", "theorem", codes)
    names = list(stmts)
    if not names or names != list(proofs) or any(stmts[n][0] != proofs[n][0] for n in names):
        sys.exit("Statement/proof mismatch in the public Lean modules.")
    if names != [n for n in goals if n in stmts]:
        sys.exit("Unknown or out-of-order result in the Lean showcase.")
    if names != list(goals) and (args.complete or args.report):
        sys.exit(f"Missing manuscript results: {sorted(goals.keys() - stmts.keys())}")
    subprocess.run(["lake", "build"], cwd=ROOT, check=True)
    public = [goals[n]["theorem"] for n in names]
    primary = [plan["nodes"][goals[n]["target"]]["name"] for n in names]
    primary.extend(n["name"] for n in plan["nodes"].values() if "lean_file" in n)
    commands = (ROOT / "scripts/Audit.lean").read_text() + "\nuniverse u v w\n"
    for n in names:
        goal, levels = goals[n], stmts[n][0]
        statement = goal["statement"] + levels
        theorem = goal["theorem"] + levels
        commands += f"example : {statement} := {theorem}\n"
        commands += f"example : BL.Statements.{n.lower()}{levels} = {statement} := rfl\n"
        commands += f"example : {statement} := BL.Showcase.{n.lower()}{levels}\n"
    commands += "open Filter Topology Set\nopen scoped BL\n" + comparisons(four)
    commands += "".join("#print axioms " + n + "\n" for n in public + primary + SUPPORTING)
    audit = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT, input=commands,
                           capture_output=True, text=True)
    print(audit.stdout, end="")
    if audit.returncode:
        sys.exit(audit.stderr or "Axiom queries failed.")
    counts = re.search(r"Audited (\d+) declarations across (\d+) project modules\.", audit.stdout)
    expected = 3 + sum(1 for _ in (ROOT / "Lean_Code").rglob("*.lean"))
    if not counts or int(counts[2]) != expected:
        sys.exit(f"Expected {expected} project modules. Check imports in Lean_Code.lean.")
    found = {}
    for name in public + primary + SUPPORTING:
        result = re.search("'" + re.escape(name) + r"' depends on axioms:\s*\[([^]]*)\]", audit.stdout)
        if not result:
            sys.exit("Missing axiom report for " + name)
        found[name] = {a.strip() for a in result[1].split(",")}
        unexpected = found[name] - ALLOWED
        if unexpected:
            sys.exit(f"Unexpected axioms for {name} {unexpected}")
    print(f"Verified {len(names)} of {len(goals)} public statements.")
    if args.report:
        if not all(found[name] == found[public[0]] for name in public):
            sys.exit("Public axiom sets differ. Report them individually.")
        report(plan, names, stmts, proofs, counts, found[public[0]])


if __name__ == "__main__":
    check()
