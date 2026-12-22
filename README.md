# Recovering order statistics from count moments on a finite grid

Y. Kenan Yılmaz · [ORCID 0009-0003-0368-556X](https://orcid.org/0009-0003-0368-556X) · 22 December 2026 · version 2.0.0

Start with RankRecovery.pdf. The paper and the source use finite probability laws with strictly positive row weights. Each row has the same number of entries, in strictly increasing order. Different rows may share values. At each threshold t, let H be the number of entries at or below t. The observations are the first k raw moments of H as functions of t.

## Main results

1. On a given grid of m possible values with 1 ≤ n ≤ m entries per row, the least k guaranteeing all rank distributions for every law is min(n, m − n). A particular law can require fewer curves.
2. At a cut where the possible counts run from L to L + k + 1, the largest possible gap at rank L + i + 1 between laws agreeing on the first k moment curves is binomial(k, i) / 2^k. A single pair of laws attains every bound at once. The paired rows have identical counts everywhere outside that cut.
3. Two raw moment curves also certify whether each observed value occupies just one rank across the rows. If so, their jumps give the full distribution of every rank.

These statements concern marginal rank distributions. They assume exact observations and allow arbitrary dependence within the row. They do not address reconstruction of a joint law, estimation with noise or rounded times with ties.

## Match the notation to Lean

| Paper | Lean expression | Meaning |
| --- | --- | --- |
| νₚ(t) | `P.moment p t` | Raw moment of order p |
| ν₁(t) | `P.ν₁ t` | Mean count, also written `P.moment 1 t` |
| ν₂(t) | `P.ν₂ t` | Second raw moment, also written `P.moment 2 t` |
| Δν₁(y) | `P.jump 1 y` | Jump in the first raw moment at y |
| Δν₂(y) | `P.jump 2 y` | Jump in the second raw moment at y |

The variance is ν₂(t) − ν₁(t)². The jump rule uses the two raw moments. In particular, `P.ν₂` is the second raw moment function. The earlier `moment` interface remains available.

## Check the proofs

Install Elan and Git. From the directory containing lakefile.toml, run the following commands with internet access for the initial download.

```sh
lake update
lake exe cache get
lake env lean -j3 -DwarningAsError=true RankRecovery.lean
```

The configuration pins Lean and Mathlib to v4.24.0. The archive excludes compiled libraries. The recorded run in audit.log used the Lean executable directly with prebuilt dependencies on LEAN_PATH. It prints theorem types and the axioms used for 34 declarations. The only reported axioms are propext, Classical.choice and Quot.sound.

## Read the source

In `RankRecovery.Grid` the following declarations cover Sections 1–3.

- `count_range` and `cut_identified` give the feasible count interval and recovery from moments at one threshold. `grid_identified` proves the sufficient condition for the entire grid.
- `cancel_steps` and `hidden_cut` construct the two laws in the proof of Theorem 1. The proof uses two adjacent values and alternating binomial weights.
- `first_nullspace` and `gap_bound` give the upper bound in Theorem 2. The signed differences in `hidden_cut` attain it with a = L.
- `threshold_iff` combines the two directions of Theorem 1. Its statement uses natural-number subtraction and `G.card` for m.

In `RankRecovery.Law`, column j in `Fin n` corresponds to rank j.val + 1 in the paper.

- jumps_at and recover_rank express the information in a jump.
- reconstruct recovers the distribution of each rank. exact_iff gives the precise condition for the local decoding rule.
- energy_gap, energy_le and certificate test rank separation from the two curves. identified compares two laws when one has separated ranks.
- RankRecovery.Example.same_curves and RankRecovery.Example.different_cdf give a counterexample for three observations per row.

The six-minute counterexample in Section 4 is formalized. The five-point calculation and the separate eight-minute café example are worked by hand in the paper. The conditional variance and divergence interpretations are explanatory. The proof of the equality test uses finite sums directly.

## Paper and integrity

Compile RankRecovery.tex twice with XeLaTeX, using Latin Modern and Open Sans. To check the original files before rebuilding, run `sha256sum -c SHA256SUMS` inside this directory on a system with GNU coreutils.

For transparency, I received substantial AI assistance from OpenAI's ChatGPT environment in developing the formalization and preparing the accompanying note.
