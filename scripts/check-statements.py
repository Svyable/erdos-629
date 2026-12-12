#!/usr/bin/env python3
"""QA controls for the Erdős 629 package.

Positive controls: Challenge.lean and Solution.lean carry identical
definition bodies and the identical theorem signature for
erdos_629.variants.n_two; Solution.lean has no sorry / native_decide /
extra axiom declarations.
Negative (falsifier) control: the checker must reject a mutated
signature (n 2 = 7) and a mutated definition body — verified by
self-test below, so a checker that cannot fail is not shipped.
Boundary control: the exact statement is n 2 = 6 (not <=, not n 3).
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

DEFS = ["IsKChoosable", "listChromaticNumber", "n"]
THEOREM_SIG = "theorem erdos_629.variants.n_two : n 2 = 6"


def extract(text: str, name: str) -> str:
    """Return the normalized definition block for `name`."""
    pat = re.compile(
        r"^(?:noncomputable\s+)?def\s+" + re.escape(name) + r"\b.*?(?=^\S|\Z)",
        re.M | re.S,
    )
    m = pat.search(text)
    if not m:
        raise SystemExit(f"FAIL: definition {name} not found")
    return re.sub(r"\s+", " ", m.group(0)).strip()


def check(challenge: str, solution: str) -> list[str]:
    errors = []
    for name in DEFS:
        if extract(challenge, name) != extract(solution, name):
            errors.append(f"definition {name} differs Challenge vs Solution")
    for label, text in [("Challenge", challenge), ("Solution", solution)]:
        if THEOREM_SIG not in text:
            errors.append(f"{label}: exact signature '{THEOREM_SIG}' missing")
    for bad in ["sorry", "native_decide", "axiom "]:
        # strip comments before scanning the solution path
        code = re.sub(r"/-.*?-/", "", solution, flags=re.S)
        code = re.sub(r"--.*", "", code)
        if bad in code:
            errors.append(f"Solution: forbidden token '{bad}' present")
    return errors


def main() -> int:
    challenge = (ROOT / "Challenge.lean").read_text()
    solution = (ROOT / "Solution.lean").read_text()

    errors = check(challenge, solution)
    if errors:
        for e in errors:
            print("FAIL:", e)
        return 1
    print("OK: definitions + signature match; no sorry/native_decide/axiom")

    # Falsifier controls: mutations must be rejected.
    mut_sig = solution.replace("n 2 = 6", "n 2 = 7")
    if not check(challenge, mut_sig):
        print("FAIL: falsifier control — mutated signature accepted")
        return 1
    mut_def = solution.replace("k < G.listChromaticNumber",
                                 "k ≤ G.listChromaticNumber")
    if not check(challenge, mut_def):
        print("FAIL: falsifier control — mutated definition accepted")
        return 1
    mut_sorry = solution + "\ntheorem bogus : True := by sorry\n"
    if not check(challenge, mut_sorry):
        print("FAIL: falsifier control — sorry accepted")
        return 1
    print("OK: falsifier controls reject mutated signature/definition/sorry")
    return 0


if __name__ == "__main__":
    sys.exit(main())
