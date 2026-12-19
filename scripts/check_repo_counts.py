#!/usr/bin/env python3
"""Verify README.md, GreatWorkLean.lean, AXIOMS.txt, and disk .lean file counts match."""

from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent.parent

# Ladder theorems that existed through rung 9; the review header counts additions after it.
LADDER_THROUGH_RUNG_9 = 102

DECLARATION = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:protected|public|nonrec|noncomputable)\s+)*(?:theorem|lemma)\s",
    re.M,
)


def count_theorems(path: Path) -> int:
    """Count non-private theorem and lemma declarations outside block comments."""
    source = re.sub(r"/-.*?-/", "", path.read_text(encoding="utf-8"), flags=re.S)
    return len(DECLARATION.findall(source))


def check_readme_rows(readme: str) -> list[str]:
    """Every module row that states a theorem count must match its source file."""
    errors = []
    for line in readme.splitlines():
        row = re.match(r"\| `(GreatWorkLean/[^`]+\.lean)`", line)
        stated = re.findall(r"\((\d+) theorems?\b", line)
        if not (row and stated and (ROOT / row[1]).is_file()):
            continue
        actual = count_theorems(ROOT / row[1])
        if int(stated[-1]) != actual:
            errors.append(f"README.md row for {row[1]} says {stated[-1]} theorems, file has {actual}")
    return errors


def check_ladder_review(axioms_lines: list[str]) -> list[str]:
    """The counts in the ladder review header must match the ledger."""
    path = ROOT / "docs" / "ladder" / "Lean-review.md"
    if not path.is_file():
        return []
    text = path.read_text(encoding="utf-8")
    ladder = sum(".Ladder." in line or line.startswith("'Ladder.") for line in axioms_lines)
    expected = [
        (r"\*\*([\d,]+) named ladder theorems\*\*", ladder),
        (r"including ([\d,]+) additions following rung 9", ladder - LADDER_THROUGH_RUNG_9),
        (r"full repository contains ([\d,]+) user theorems", len(axioms_lines)),
    ]
    errors = []
    for pattern, actual in expected:
        found = re.search(pattern, text)
        if not found:
            errors.append(f"Lean-review.md: no text matches {pattern!r}")
        elif int(found[1].replace(",", "")) != actual:
            errors.append(f"Lean-review.md says {found[0]!r}, expected {actual}")
    index = ROOT / "docs" / "ladder" / "README.md"
    if index.is_file():
        stated = re.search(r"The ([\d,]+) named Lean statements", index.read_text(encoding="utf-8"))
        if not stated or int(stated[1].replace(",", "")) != ladder:
            errors.append(f"docs/ladder/README.md named statement count should be {ladder}")
    return errors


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

    if len(set(axioms_lines)) != n_axioms:
        errors.append("AXIOMS.txt has repeated lines")

    errors += check_readme_rows(readme)
    errors += check_ladder_review(axioms_lines)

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
