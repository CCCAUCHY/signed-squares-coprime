# Signed coprime square representations

This repository contains the paper and Lean 4 formalization for the exact
classification of signed representations of a positive integer as a sum of distinct
pairwise-coprime positive squares.

For a positive integer `N` and a nonnegative number of terms `j`, the classification is:

- `j = 0, 1, 2`: no positive `N` has infinitely many representations;
- `j = 3`: infinitely many representations exactly when `N mod 8` is not `3` or `5`;
- `j = 4`: infinitely many representations exactly when `N mod 8` is not `4`;
- `j >= 5`: every positive `N` has infinitely many representations.

Each term is the square of a positive integer root, with a sign outside the square.
Roots are distinct and pairwise coprime, and no nonempty subset with the original signs
may sum to zero.  The paper proves the finite cases and then constructs the infinite
families by induction.

## Contents

- `paper/signed-squares.pdf` and `paper/signed-squares.tex`: the 5-page paper.
- `paper/Proof.md`: Chinese proof narrative.
- `lean/`: the Lean 4 source and Lake lock.

## Build

The project is pinned to Lean `4.36.0` and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

```bash
cd lean
lake exe cache get
lake build
```

Do not run `lake update`.  The repository contains source and papers only, not
compiled artifacts or a Lean installation.

## Scope and provenance

This is the square case only, not a general signed-power theorem and not the earlier
historical signed-square package.  The paper states its own finite and infinite
quantifier ranges.  The Lean source was checked in a private workflow; this public
archive preserves the source, lock, and paper.  No claim of external peer review or
journal acceptance is made.  See `NOTICE.md` for attribution.
