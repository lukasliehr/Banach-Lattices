#!/usr/bin/env python3
"""Compare the mathematical blueprint, construction targets and public Lean types."""
import json
import re
import subprocess
import sys

from blueprint import FOUR, ROOT, require


def expressions(plan):
    source = (FOUR / "Statements.md").read_text()
    blocks = re.findall(r"^```lean\n([\s\S]*?)^```", source, re.M)
    require(re.findall(r"^## ([A-Z]+)$", source, re.M) == list(plan["targets"]),
            "Unexpected order of the four statement checks")
    prefix = "#check (show Prop from"
    require(len(blocks) == 5 and all(b.startswith(prefix) for b in blocks[1:]),
            "Expected an import block and four statement checks")
    return blocks[0], {code: b.removeprefix("#check ").strip()
                       for code, b in zip(plan["targets"], blocks[1:])}


def comparisons(plan):
    """Use definitional equality, including the independent universe in FX."""
    _, types = expressions(plan)
    tests = []
    for code, expr in types.items():
        goal = plan["targets"][code]
        levels = ".{v}" if code == "FX" else ""
        public = goal["statement"] + levels
        internal = "BL.Targets." + code.lower() + levels
        tests += [f"example : {public} = {expr} := rfl",
                  f"example : {public} = {internal} := rfl",
                  f"example : {internal} := {goal['theorem']}{levels}",
                  f"example : {public} := BL.{code}.main{levels}"]
    return "\n".join(tests) + "\n"


def main():
    plan = json.loads((FOUR / "plan.json").read_text())
    interfaces = json.loads((FOUR / "interfaces.json").read_text())
    names = sorted({n for group in interfaces.values() for n in group})
    for n in names:
        require(re.fullmatch(r"[a-zA-Z_][a-zA-Z0-9_'.]*", n), f"Invalid Lean identifier {n}")
    require(set(interfaces) == {"common", *plan["targets"]}, "Missing interface group")
    preamble, _ = expressions(plan)
    commands = [preamble, comparisons(plan)] + ["#check " + n for n in names]
    for goal in plan["targets"].values():
        commands.append("#check " + goal["theorem"])
    result = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT, text=True,
                            input="\n".join(commands) + "\n", capture_output=True)
    if result.returncode:
        sys.exit(result.stdout + result.stderr)
    log = ROOT / ".build/four/interfaces.txt"
    log.parent.mkdir(exist_ok=True, parents=True)
    log.write_text(result.stdout)
    print(f"Lean checked four public results and resolved {len(names)} library declarations.")
    print("All four types agree with the expanded propositions in Statements.md.")
    print("Signatures are recorded in .build/four/interfaces.txt.")


if __name__ == "__main__":
    main()
