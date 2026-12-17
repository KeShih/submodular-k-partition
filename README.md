# Lean 4 formalization of "Minimum Submodular k-Partition for Fixed k"

Formalizes the paper by Yuhao Liu, Ke Shi and Chao Xu, in its version of 2026-12-17; theorem
numbers refer to that version.
Lean v4.33.1, Mathlib `0df444a3`. No `sorry`; the main results use only the axioms `propext`,
`Classical.choice` and `Quot.sound`, which `SubK/Audit.lean` checks on every build.

To build, with [elan](https://github.com/leanprover/elan) installed:

    lake exe cache get
    lake build

## Paper to Lean

| Paper | Lean | File |
|---|---|---|
| Theorem 1.1 (main) | `main` | `Main.lean` |
| Theorem 1.2 (restricted paths) | `restrict` | `Count.lean` |
| Lemma 2.1 (splitting costs) | `split_nonneg`, `split_mono` | `Basic.lean` |
| Section 2, tie-breaking | `perturb_spec`, `eventually_unique` | `Prog.lean`, `TieBreak.lean` |
| Section 3.1, profiles, `h_i`, `λ_i`, `Δ_i` | `IsProfile`, `hfun`, `lam`, `delta` | `Profile.lean` |
| Section 3.1, branching steps | `applyOp`, `Legal` | `Steps.lean` |
| Figure 3.1 (`MinPartition`) | `minPartition`, `minPartition_spec` | `Algorithm.lean` |
| Lemma 4.1 | `transfer` | `Residual.lean` |
| Lemma 4.2 | `initial` | `Residual.lean` |
| Lemma 4.3 | `exists_initial_sets`, `phase_one` | `Residual.lean`, `Count.lean` |
| Lemma 4.4 | `pair` | `Residual.lean` |
| Lemma 5.1 | `lam_mono`, `delta_anti`, `lam_step` | `Growth.lean` |
| Lemma 5.2 | `growth` | `Growth.lean` |
| Corollary 5.3 | `gap` | `Growth.lean` |
| Lemma 6.1 | `exists_forest`, `no_split`, `sum_nbr_le` | `Count.lean` |
| Section 6, counting | `label_count`, `phase2_count` | `Count.lean` |
| Lemma 7.2 | `terminal_cut`, `terminal_cut'` | `Terminals.lean` |
| Theorem 7.1, Figure 7.1 (`Separate`) | `terminals`, `separate` | `Terminals.lean` |

`Examples.lean` runs both algorithms on small instances and compares them with exhaustive search.

## What is assumed

Submodular function minimization is not formalized. `main` takes as an explicit hypothesis a
program minimizing every submodular function on `n` vertices with at most `C (n+1)^c` operations,
which is what the paper cites from Iwata and Orlin. `minPartition_spec` and `terminals` hold for
any minimization program and any bound `T` on its operations.

## What is counted

A program (`Prog`) keeps function values in a store it cannot read. It can only query the oracle,
add, subtract and compare, and each of these costs one unit, as in Section 2 of the paper. Other
work (graph searches, the integers in the tie-breaking function) is not charged, so the theorems
bound the number of operations on function values, not the bookkeeping time.

## Differences from the paper

* The search tree is explored depth first instead of by increasing depth.
* Pairs of vertices are numbered by `u n + v` instead of by a bijection onto `{1, ..., n(n-1)/2}`.
* Theorem 7.1 is stated with an explicit bound, `21 n³ (T + 1)` operations, instead of a count of
  `O(n³)` minimizations.
* Lemma 6.1 is not stated as a division into sublists. Sublists are the maximal runs on which the
  count `cnt` is constant, and the backward induction in `label_count` handles them directly.
