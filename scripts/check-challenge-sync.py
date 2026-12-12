#!/usr/bin/env python3
"""Check that every definition in Challenge.lean is copied verbatim from PolylogToughness/Defs.lean,
and that both files import the same Mathlib modules (docstrings are ignored).

Comparator requires each declaration used by a compared statement to be identical in the Challenge
and Solution environments; this cheap textual check catches drift before a full build."""
import re
import sys
from pathlib import Path

root = Path(__file__).resolve().parents[1]
DECL = re.compile(r"^(noncomputable )?(def|abbrev) (\w+)", re.M)


def imports(text):
    return sorted(re.findall(r"^(?:public )?import (\S+)", text, re.M))


def blocks(text):
    text = re.sub(r"/--.*?-/\n", "", text, flags=re.S)  # drop docstrings
    out = {}
    for m in DECL.finditer(text):
        rest = text[m.start():]
        end = re.search(r"\n(?=\S)", rest[1:])
        out[m.group(3)] = rest[: end.start() + 1 if end else len(rest)].rstrip()
    return out


challenge = (root / "Challenge.lean").read_text()
defs = (root / "PolylogToughness" / "Defs.lean").read_text()
ok = True
if imports(challenge) != imports(defs):
    print("import mismatch:\n  Challenge:", imports(challenge), "\n  Defs:     ", imports(defs))
    ok = False
cb, db = blocks(challenge), blocks(defs)
for name, body in cb.items():
    if name not in db:
        print(f"{name}: not defined in Defs.lean"); ok = False
    elif db[name] != body:
        print(f"{name}: differs from Defs.lean"); ok = False
print(f"{len(cb)} definitions checked:", "OK" if ok else "MISMATCH")
sys.exit(0 if ok else 1)
