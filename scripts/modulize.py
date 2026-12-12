#!/usr/bin/env python3
"""Convert the PolylogToughness library to Lean's module system (one-time port).

For every `.lean` file under `PolylogToughness/` and the root `PolylogToughness.lean`:

* insert the `module` header as the first command;
* turn each header `import X` into `public import X`;
* open `@[expose] public section` right after the imports, so that every
  declaration stays public and every definition body stays visible to the
  modules that import it (the behaviour the library had before the port).

The script is idempotent: files that already start with `module` are skipped.
Run it once from the repository root:

    python3 scripts/modulize.py

It does not touch `Challenge.lean` or `Solution.lean`, which are written as
modules already.
"""
from __future__ import annotations

import re
import sys
from pathlib import Path

IMPORT = re.compile(r"^import\s+(\S+)\s*$")


def convert(text: str) -> str | None:
    lines = text.split("\n")
    i = 0
    # Leading blank lines and plain `--` comments may precede the header.
    while i < len(lines) and (lines[i].strip() == "" or lines[i].lstrip().startswith("--")):
        i += 1
    if i < len(lines) and re.match(r"^module(\s|$)", lines[i]):
        return None  # already a module
    prefix = lines[:i]
    j = i
    imports: list[str] = []
    while j < len(lines):
        stripped = lines[j].strip()
        m = IMPORT.match(stripped)
        if m:
            imports.append(f"public import {m.group(1)}")
            j += 1
        elif stripped == "":
            j += 1
        else:
            break
    if not imports:
        raise ValueError("no import header found")
    body = lines[j:]
    out = prefix + ["module", ""] + imports + ["", "@[expose] public section", ""] + body
    return "\n".join(out)


def main() -> int:
    root = Path(__file__).resolve().parents[1]
    targets = [root / "PolylogToughness.lean", *sorted((root / "PolylogToughness").glob("*.lean"))]
    changed = 0
    for path in targets:
        new = convert(path.read_text(encoding="utf-8"))
        if new is None:
            print(f"skip   {path.relative_to(root)} (already a module)")
            continue
        path.write_text(new, encoding="utf-8")
        changed += 1
        print(f"module {path.relative_to(root)}")
    print(f"{changed} file(s) converted")
    return 0


if __name__ == "__main__":
    sys.exit(main())
