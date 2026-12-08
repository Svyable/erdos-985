# Bach's Lemma 1 — decomposition into smallest certifiable pieces

Burner 3H9 (Dec 7/08). Target: `bach_lemma1` in `Solution.lean`
([MTT16, Lemma 1], from [Bach 1997, Lemma 2.1]).

## The statement

For non-principal Dirichlet character `χ` mod `p`, `x ≥ 1`:
- (3) `|∑_{n<x} Λ(n)(1 − n/x) − x/2| ≤ √x/20 + 3`
- (4) `|∑_{n<x} Λ(n)χ(n)(1 − n/x)| ≤ c(p,x) √x log p`

with `c(p,x)` the explicit constant in `cBach`. The GRH import is the only
analytic input; everything else is the explicit formula + zero counting +
contour estimates. **Verdict: BLOCKED as a whole; decomposable into the pieces
below, of which only (E) is certifiable today.**

## Pieces, in dependency order

### (A) Smoothed Perron / Mellin inversion for `L(s, χ)` — MISSING, large
Statement: for `x ≥ 1`, `∑_{n<x} Λ(n)χ(n)(1 − n/x) = (1/2πi) ∫_{(2)}
  -(L'/L)(s,χ) · x^s / (s(s+1)) ds`.
What it needs: `LSeries` analytic continuation for `L(s,χ)` (Mathlib HAS:
`DirichletContinuation.lean`, `LFunction χ s = LSeries (χ ·) s` for `Re s > 1`,
functional equation), plus a Mellin inversion / Perron formula for Dirichlet
series (Mathlib does NOT have: no Perron formula in `Mathlib/NumberTheory/`;
only the `MellinEqDirichlet` identity). Then shift the contour to `Re s = 1/2`
using the GRH import (all zeros on the line) and the functional equation.
Size: multi-hundred lines even given the continuation; the contour shift with
explicit error terms is the hard part. No smaller certifiable sub-piece exists
until Perron is in Mathlib.

### (B) Zero-counting `N(T, χ) ≪ T log (pT)` — MISSING, large
Statement: the number of zeros of `L(s,χ)` with `|Im s| ≤ T` is `O(T log (pT))`
with an explicit constant.
What it needs: Jensen's formula / argument principle for `L(s,χ)` on a
rectangle, plus a bound on `(L'/L)(s,χ)` on the rectangle's edge. Mathlib has
only discreteness/compactness of the zero set (`ZetaZeros.lean`:
`isDiscrete_riemannZetaZeros`) — no counting function, no `N(T) ≪ T log T`
even for ζ. This is a standalone project (argument principle for `L`-functions
is itself missing). Size: many hundreds of lines. **This is the piece that
makes (A) quantitative: without (B) the contour shift gives no bound.**

### (C) The zero-sum estimate (GRH + (B) ⇒ (4)) — blocked on (A)+(B)
Statement: `|∑_ρ x^ρ / (ρ(ρ+1))| ≤ c(p,x) √x log p`, where the sum is over
zeros `ρ` of `L(s,χ)`.
What it needs: GRH import (every `ρ` has `Re ρ = 1/2`, so `|x^ρ| = √x`) +
(B) to bound the tail (`∑_{|Im ρ| > T} 1/|ρ|²` converges like `log(pT)/T`).
This is the only step where the GRH import is used, and it is *short* once
(A) and (B) exist: the import gives `|x^ρ| = √x` for every zero, (B) controls
the sum. Certifiable the day (A)+(B) land; not before.
**Decomposition note:** (C) splits further into (C1) `|x^ρ| = √x` from the
import (pure complex arithmetic — certifiable NOW as a standalone lemma about
`DirichletLNonvanishingRightOfHalf` + the zero-location theorem
`LFunction_eq_zero_re`), and (C2) the tail estimate (needs (B)).

### (D) The principal-character case (3) — blocked on (A)+(B) for ζ
Statement: `|∑_{n<x} Λ(n)(1 − n/x) − x/2| ≤ √x/20 + 3`.
Same shape as (4) with `χ = 1`: the explicit formula for `ψ(x)` (Chebyshev),
GRH for ζ (`riemannHypothesis`, part of the import), and `N(T) ≪ T log T`
for ζ. The constant `√x/20 + 3` comes from the same contour computation with
the pole at `s = 1` contributing `x/2`. Same blockers as (4), ζ-flavoured.

### (E) The `c(p,x)` constant chase — CERTIFIABLE TODAY (given (A)–(D))
Statement: `cBach_le_seven_ninths` (`c(p,x) ≤ 7/9` for `p ≥ 10^9`, `x ≥ 1099`)
and `log_p_ge_20` (`log p ≥ 20` for `p ≥ 10^9`).
Pure real analysis: monotonicity of the explicit formula for `cBach` in `p`
and `x`, plus `Real.log`/`Real.exp` numeric bounds (`20/9 < log 10` from
`exp(20/9) < 10`). No number theory, no `L`-functions. These are the next
lemmas to Lean-check after `mtt16_thm2_algebra` (same difficulty class:
`linarith`/`nlinarith` + `Real.log` bounds). Written as sorry TODOs in
`Solution.lean`; the proofs are elementary and fully specified in the
docstrings.

## Dependency graph

```
(A) Perron/Mellin ──┐
(B) zero-counting ──┤──► (C) zero-sum ──► (4)   [blocked]
(A) + (B) for ζ ────┤──► (D) (3)                [blocked]
                    └──► (E) constants          [CERTIFIABLE NOW]
```

## Bottom line

`bach_lemma1` is not one lemma but a ~60–70% project: an explicit formula for
Dirichlet `L` (A), zero counting (B), and the contour computation (C/D) — none
of which exists in Mathlib. The only certifiable pieces today are (C1) (the
`|x^ρ| = √x` step from the import) and (E) (the constants). Recommended order
for future burners: (1) `mtt16_thm2_algebra` (running), (2) (E), (3) (C1),
(4) `primitiveRoot_indicator` (character orthogonality — buildable from
Mathlib today, see `Solution.lean` §2), (5) the sieving inequality assembly
(given Lemma 1). The analytic core (A)+(B) is a separate multi-thousand-line
project and should be scoped as its own lane, not attempted inside 985.
