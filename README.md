# Numerical Semigroup Stability

Supporting code for **Sharp Stability Bounds for Generalized Quasi-Ordinarization of Numerical Semigroups**, by PJ Hayes.

## Main Results

- **Jiklim Stability Theorem:** After k − 2 successful initial admissible transformations, every remaining admissible transformation succeeds.
- **Jiklim Bound:** B(k) = k − 2 is the optimal universal threshold for every k ≥ 2.
- **Jiklim Orbit Criterion:** An entire orbit can be checked using at most (k − 1)(k − 2) membership tests after preprocessing.

## Repository Contents

| File | Description |
| --- | --- |
| `JiklimSolution.lean` | Full Lean 4 formal proofs |
| `JiklimChallenge.lean` | Challenge file for Lean Comparator |
| `JiklimCompact.lean` | Alternative, condensed formalization |
| `jiklim_orbit_check.py` | Computational verification of the static orbit criterion |

## Formal Verification

The principal stability and optimality theorems were formally verified using Lean 4 and Lean Comparator.

The proofs can be inspected using [Lean Online](https://live.lean-lang.org/) with Mathlib.

To reproduce the Comparator verification, use `JiklimChallenge.lean` as the challenge and `JiklimSolution.lean` as the candidate solution.

## Computational Verification

Requires Python 3. No third-party packages are required.

```bash
python jiklim_orbit_check.py --genus 17
```

For a smaller test:

```bash
python jiklim_orbit_check.py --genus 10
```

The script compares the static orbit criterion against direct simulation of successive transformations.

The static criterion is proved mathematically in the manuscript and tested computationally.

## Author

PJ Hayes — Independent Researcher

The Jiklim bound is named in honor of my friend Jiklim.

## AI Disclosure

AI-assisted tools were used in computational exploration, proof development, literature searching, and Lean 4 formalization. The principal formal results were verified using Lean Comparator.
