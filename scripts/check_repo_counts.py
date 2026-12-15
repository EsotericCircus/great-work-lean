#!/usr/bin/env python3
"""Verify README.md, GreatWorkLean.lean, AXIOMS.txt, and disk .lean file counts match."""

from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent.parent


def main() -> int:
    lean_files = sorted(
        p for p in ROOT.rglob("*.lean") if ".lake" not in p.parts
    )
    content_modules = sorted((ROOT / "GreatWorkLean").rglob("*.lean"))
    root_imports = [
        line.strip()
        for line in (ROOT / "GreatWorkLean.lean").read_text(encoding="utf-8").splitlines()
        if line.strip().startswith("import GreatWorkLean.")
    ]
    axioms_lines = [
        line
        for line in (ROOT / "AXIOMS.txt").read_text(encoding="utf-8").splitlines()
        if line.strip()
    ]
    readme = (ROOT / "README.md").read_text(encoding="utf-8")

    n_files = len(lean_files)
    n_modules = len(content_modules)
    n_imports = len(root_imports)
    n_axioms = len(axioms_lines)

    errors: list[str] = []
    if n_modules != n_imports:
        errors.append(
            f"GreatWorkLean/ module count ({n_modules}) != GreatWorkLean.lean imports ({n_imports})"
        )

    expected_snippet = f"{n_axioms} user theorems across the {n_modules} content modules"
    if expected_snippet not in readme:
        errors.append(f"README.md missing headline snippet: {expected_snippet!r}")

    expected_files_snippet = f"({n_files} `.lean` files"
    if expected_files_snippet not in readme:
        errors.append(f"README.md missing file count snippet: {expected_files_snippet!r}")

    # Verify every imported module appears in README.md (SignFlip/* or module filename)
    for mod in content_modules:
        rel = mod.relative_to(ROOT).as_posix()
        if rel not in readme:
            errors.append(f"README.md missing module row for {rel}")

    if errors:
        for err in errors:
            print(f"ERROR: {err}", file=sys.stderr)
        return 1

    print(
        f"COUNT CHECK OK: modules={n_modules}, imports={n_imports}, "
        f"lean_files={n_files}, axioms={n_axioms}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
