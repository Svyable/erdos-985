import Mathlib
import Erdos985.Defs
import ExplicitFormulaCore.ImprimitiveBound
import ExplicitFormulaCore.ZetaLeftHalfPlaneAssembly
-- NOTE (Dec 10, 985 lane): this file is PLAIN, not a `module` file — a
-- `module` file cannot import a non-`module` file, and EFC's files are
-- plain (CI run 48446305340 failed at Solution.lean:1:0 with exactly
-- that error). Plain files import both `module` files (Mathlib, Defs)
-- and plain files (EFC); all declarations here are public by default,
-- so the Palomar Comparator still finds the same-named proofs.
-- NOTE (Dec 8, burner 3GH-985): this file must NOT import `Challenge`
-- (the first attempt, `import Erdos985.Challenge`, could not resolve at
-- all — no such module — and a corrected `import Challenge` collides:
-- the assembly theorems below have the same names and statements as
-- their Challenge counterparts by design, and Lean forbids redeclaring
-- them in one environment). That is the Palomar layout: `Challenge.lean`
-- holds the statements, this file holds same-named proofs, and the
-- Comparator matches them by name across the two oleans (cf.
-- `erdos-1218-palomar`'s `Solution.lean:8` and `erdos-517`, where
-- `Solution.lean` likewise never imports `Challenge.lean`). The one
-- definition both files need, `leastPrimePrimitiveRoot`, lives in
-- `Erdos985/Defs.lean` (same fully-qualified name as before).

/-!
# Erdős Problem 985: proof skeleton

Target: [MTT16, Theorem 1] — under GRH for Dirichlet `L`-functions, the least
prime primitive root `ĝ(p) < √p − 2` for all primes `p > 2791` — plus the finite
check for odd `p ≤ 2791`, jointly giving `FormalConjectures.erdos_985`.

## Proof architecture (MTT16)

1. **GRH import** (§0 below): the only analytic input is Bach's Lemma 1, which is
   proved from the explicit formula + GRH. The import is the statement
   `LFunction_ne_zero_of_half_lt_re` from `lsernau/grh-lean`,
   `grh-compact/src/Main.lean:8`. See `GRH-IMPORT.md` in this directory and the
   README for the integration TODO (matching `(toolchain, mathlib rev)` pair).
2. **Lemma 1 (Bach)** (`bach_lemma1`): smoothed Chebyshev estimates (3)–(4).
   THIS IS THE BLOCKER: deriving them from the import needs the explicit formula
   for `L(s, χ)`, zero-counting `N(T, χ)`, and contour integration — none of
   which is in Mathlib (see README §5).
3. **Theorem 2** (`mtt16_theorem2`): explicit Ankeny-type bound
   `ĝ(p) ≤ ((8/5)(2^ω(p−1) − 1) log p)²` for `p ≥ 10^9`. Given Lemma 1 this is
   algebra + character orthogonality (buildable from Mathlib); the final
   real-arithmetic step is `mtt16_thm2_algebra`, proved below.
4. **Corollary 2**: Theorem 1 except possibly `p ∈ (2.5·10^15, 10^43)`,
   `ω(p−1) ∈ [7, 28]` — uses Robin's unconditional `ω` bound (not in Mathlib).
5. **Theorem 3 / §3.2** (`mtt16_sieve_inequality`): the sieving inequality
   (6)/(9)–(11) for `e`-free numbers. Given Lemma 1 this is algebra + character
   orthogonality (buildable).
6. **Corollary 4 + §3.1 Algorithm 1** (`mtt16_algorithm1`): reduces the remaining
   cases to `ω(p−1) ∈ {12, 13, 14}` and then to 68,030 explicit exceptional
   primes, checked in Sage in the paper. The Lean version needs a verified
   enumeration of those exceptions (major engineering TODO).
7. **Finite check** (`finite_check_le_2791`): odd `p ≤ 2791` have a prime
   primitive root `q < p`. Design in the docstring; feasibility assessed, not
   executed.

## Honesty ledger

Every `sorry` below is a localized, labelled TODO with its literature source.
Nothing else is faked: the only analytic input carried as an assumption is the
GRH import itself, and every downstream lemma takes it (or a lemma depending on
it) as an explicit hypothesis where it matters. `mtt16_thm2_algebra` is the one
lemma with a complete proof *text* in this file; that proof has NOT been
elaborated by Lean (see the Lean-check note in the README).
-/

open Real

namespace Erdos985

/-! ## §0. The GRH import -/

/-- GRH for Dirichlet `L`-functions, copied verbatim from `lsernau/grh-lean`,
`grh-compact/src/Statements.lean:6–9` (Apache-2.0; Alpöge's proof, community
cleanup). No zero with `Re s > 1/2`, for every modulus `N` and every character
`χ`, except the excluded pole point `s = 1` for the principal character. -/
def DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

/-- The import, as a stand-in. PROVENANCE: `lsernau/grh-lean`,
`grh-compact/src/Main.lean:8`:
`theorem LFunction_ne_zero_of_half_lt_re : DirichletLNonvanishingRightOfHalf :=
New.grh`, with zero `sorry` in `grh-compact/src/` (coordinator-verified premise).
In the final build this declaration is DELETED and replaced by a real
`[[require]]` of `grh-compact` (see `lakefile.toml`); until then it is the
single explicitly-labelled assumption on which everything below rests. -/
theorem grh_import : DirichletLNonvanishingRightOfHalf := by
  sorry

/-! ## §1. Bach's Lemma 1 — the analytic core (BLOCKER) -/

/-- The explicit constant `c(p, x)` of [MTT16, (4)]: -/
noncomputable def cBach (p x : ℝ) : ℝ :=
  (2 / 3) * (1 + 2 / Real.sqrt x + 3 / x ^ (3 / 2 : ℝ)) * (1 + (5 / 3) / Real.log p)
    + (Real.log x + 2) / (Real.sqrt x * Real.log p)

/--
[MTT16, Lemma 1 (Bach)]. Let `χ` be a non-principal Dirichlet character mod `p`.
For `x ≥ 1`:
  (3) `|∑_{n<x} Λ(n)(1 − n/x) − x/2| ≤ √x/20 + 3`, and
  (4) `|∑_{n<x} Λ(n)χ(n)(1 − n/x)| ≤ c(p,x) √x log p`.
The proof in [MTT16] is "easily established following the proof of Lemma 2.1 in
[Bach 1997]": the smoothed explicit formula for `ψ(x, χ)`, the GRH import
applied to every zero of `L(s, χ)` (all on `Re s = 1/2`), and the zero-counting
bound `N(T, χ) ≪ T log (pT)`. NONE of the explicit-formula machinery exists in
Mathlib — see README §5. This is the dominant gap in the whole formalization.
-/
-- NOTE (Dec 8, burner 3GH-985): the second conjunct uses `‖·‖`, not `|·|`:
-- the sum is complex-valued and `|·|` needs a `Lattice` instance, which
-- `ℂ` does not have (`Complex.abs` is a removed constant in this Mathlib
-- rev); `‖·‖` is the norm, the same quantity. First conjunct (real sum)
-- keeps `|·|`.
theorem bach_lemma1 (hGRH : DirichletLNonvanishingRightOfHalf)
    (p : ℕ) (hp : p.Prime) (χ : DirichletCharacter ℂ p) (hχ : χ ≠ 1)
    (x : ℝ) (hx : 1 ≤ x) :
    |∑ n ∈ Finset.range ⌈x⌉₊, (ArithmeticFunction.vonMangoldt n : ℝ)
        * (1 - n / x) - x / 2| ≤ Real.sqrt x / 20 + 3
    ∧ ‖∑ n ∈ Finset.range ⌈x⌉₊, (ArithmeticFunction.vonMangoldt n : ℝ)
        * χ n * (1 - n / x)‖
      ≤ cBach p x * Real.sqrt x * Real.log p := by
  sorry

/-! ## §1 (continued). Weak Bach — exponent-2 form from the explicit-formula core -/

/--
GRH in nonvanishing form implies GRH in zeros-on-line form: every zero of
`L(s, χ)` in the critical strip lies on `Re s = 1/2`. Port of
`lsernau/grh-lean`, `grh-compact/src/New/Main.lean` (`New.zeros_on_line`),
which proves the same implication by the functional equation
(`LFunction_one_sub_eq_zero` + the gamma factor). This is the bridge that
lets 985's `grh_import` feed the explicit-formula core, whose theorems
take `ExplicitFormulaCore.GRHZerosOnLine` as their GRH hypothesis.
-/
theorem grh_zeros_on_line (h : DirichletLNonvanishingRightOfHalf) :
    ExplicitFormulaCore.GRHZerosOnLine :=
  fun N _ ↦ by
    grind [h N, Complex.one_re, Complex.sub_re, → LFunction_one_sub_eq_zero,
      Complex.ext_iff, DirichletCharacter.gammaFactor, Complex.Gammaℝ_ne_zero_of_re_pos]

/--
Weak form of Bach's Lemma 1 (4) [MTT16, Lemma 1]: the smoothed character
sum is `O(√x · (log px)²)`, with an *existential* constant, in place of the
sharp `c(p,x) · √x · log p` with `c(p,x) ≤ 7/9`.

PROVED (Dec 9/10, 2026) from the explicit-formula core
(Svyable/explicit-formula-core, 3CORE-4 branch head 5ed6b16, CI verify PASS):
`ExplicitFormulaCore.smoothed_explicit_bound_exp2_of_ne_one` gives the
exponent-2 bound for every non-principal `χ`, and the main term vanishes
for `χ ≠ 1` (`mainTermSmooth_eq_zero_of_ne_one`). The sum here is the
core's `chebPsiSmooth` (over `Finset.Icc 1 ⌊x⌋₊`); the sum in `bach_lemma1`
is over `Finset.range ⌈x⌉₊` — see the note below.

What is still missing for the full (4): (a) the sum-shape bridge — the two
index sets differ only in the `n = 0` term (`Λ 0 = 0`) and, when `x` is an
integer, the `n = x` term (weight `1 - x/x = 0`), plus coercion placement;
(b) the constants — one `log` factor must go (`(log px)² → log p`) and the
existential constant must be made explicit and `≤ 7/9`. Both need the
truncated explicit formula with explicit constants, still `sorry` in the
core's `Spec.lean` (`explicitFormula_truncated`).
-/
theorem bach_lemma1_part4_exp2 (hGRH2 : ExplicitFormulaCore.GRHZerosOnLine)
    (p : ℕ) (hp : p.Prime) (χ : DirichletCharacter ℂ p) (hχ : χ ≠ 1)
    (x : ℝ) (hx : 1 ≤ x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 1 ≤ y →
      ‖ExplicitFormulaCore.chebPsiSmooth χ y‖ ≤
        C * Real.sqrt y * (Real.log ((p : ℝ) * y)) ^ 2 := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨C, hC0, hC⟩ :=
    ExplicitFormulaCore.smoothed_explicit_bound_exp2_of_ne_one χ hχ hGRH2
  refine ⟨C, hC0, fun y hy => ?_⟩
  rw [ExplicitFormulaCore.mainTermSmooth_eq_zero_of_ne_one χ hχ y, sub_zero]
  exact hC y hy

/--
Weak form of Bach's Lemma 1 (3) [MTT16, Lemma 1]: the smoothed prime sum
is `x/2` up to `O(√x · (log x + 1)²)`, with an *existential* constant, in
place of the sharp `√x/20 + 3`.

PROVED (Dec 9/10, 2026) from the explicit-formula core (3CORE-4 branch
head 5ed6b16, CI verify PASS):
`ExplicitFormulaCore.zetaSmoothedAssemblyGapCorrected_of_GRH` is the
corrected ζ smoothed assembly, closed by the proved (Rζ) + (Gζ) pieces.
Same caveats as `bach_lemma1_part4_exp2`: the sum is the core's
`chebPsiSmooth` for the principal character (the real sum in `bach_lemma1`
needs the same sum-shape bridge), and the sharp constant `√x/20 + 3`
needs the truncated explicit formula with explicit constants.
-/
theorem bach_lemma1_part3_exp2 (hGRH2 : ExplicitFormulaCore.GRHZerosOnLine) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
      ‖ExplicitFormulaCore.chebPsiSmooth (1 : DirichletCharacter ℂ 1) x - (x : ℂ) / 2‖ ≤
        C * Real.sqrt x * (Real.log x + 1) ^ 2 :=
  ExplicitFormulaCore.zetaSmoothedAssemblyGapCorrected_of_GRH hGRH2

/-- `c(p, x) ≤ 7/9` for `p ≥ 10^9`, `x ≥ 1099` [MTT16, proof of Thm 2].
Pure real analysis (monotonicity of the explicit formula in `cBach`); no number
theory. TODO: prove from `Real.log` bounds (`log p ≥ log 10^9 > 20`, see
`log_p_ge_20` below). -/
theorem cBach_le_seven_ninths {p x : ℝ} (hp : 10 ^ 9 ≤ p) (hx : 1099 ≤ x) :
    cBach p x ≤ 7 / 9 := by
  sorry

/-- `log p ≥ 20` for `p ≥ 10^9` (since `log 10^9 = 9 log 10 ≈ 20.72`).
Proved Dec 8 (burner 3GH-A4): `20 ≤ log p` iff `exp 20 ≤ p`, and
`exp 20 = (exp 1)^20 ≤ 2.7182818286^20 < 10^9 ≤ p`
(`Real.exp_one_lt_d9`; `2.7182818286^20 ≈ 4.85·10^8`). Lean-checked exit 0,
standard axioms (see `research/985-MICRO-TRACE.md`). -/
theorem log_p_ge_20 {p : ℝ} (hp : 10 ^ 9 ≤ p) : 20 ≤ Real.log p := by
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le (by norm_num) hp
  rw [Real.le_log_iff_exp_le hp0]
  have hexp : Real.exp 20 ≤ (10 : ℝ) ^ 9 := by
    have h1 : Real.exp 20 = (Real.exp 1) ^ 20 := by
      rw [← Real.exp_nat_mul]
      congr 1
      norm_num
    have h2 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    calc Real.exp 20 = (Real.exp 1) ^ 20 := h1
      _ ≤ (2.7182818286 : ℝ) ^ 20 := pow_le_pow_left₀ (Real.exp_pos 1).le h2.le 20
      _ ≤ (10 : ℝ) ^ 9 := by norm_num
  exact le_trans hexp hp

/-! ## §2. The primitive-root indicator (algebra — buildable) -/

/--
[MTT16, §2, eq. before (5)] / Burgess [1962, §4]. For `p` prime, the indicator
`f` of primitive roots mod `p` is
  `f(n) = φ(p−1)/(p−1) · {1 + ∑_{d∣p−1, d>1} μ(d)/φ(d) · ∑_{χ : orderOf χ = d} χ(n)}`.
Proof: Möbius inversion on the lattice of subgroups of `(ZMod p)ˣ` + character
orthogonality. BUILDABLE from Mathlib: `DirichletCharacter.sum_characters_eq`
and `sum_char_inv_mul_char_eq` (`Mathlib/NumberTheory/DirichletCharacter/
Orthogonality.lean:58–79`), `Fintype (DirichletCharacter ℂ p)`
(`Orthogonality.lean:27`), `ArithmeticFunction.moebius`
(`Mathlib/NumberTheory/ArithmeticFunction/Moebius.lean`). TODO: write it.
-/
theorem primitiveRoot_indicator (p : ℕ) (hp : p.Prime) (n : ℕ) :
    (if orderOf (n : ZMod p) = p - 1 then (1 : ℂ) else 0)
      = (Nat.totient (p - 1) : ℂ) / (p - 1)
        * (1 + ∑ d ∈ (Nat.divisors (p - 1)).filter (fun d => 1 < d),
            (ArithmeticFunction.moebius d : ℂ) / (Nat.totient d : ℂ)
              * ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ p => orderOf χ = d),
                χ n) := by
  sorry

/-! ## §2 (continued). Theorem 2 — the explicit Ankeny-type bound -/

/--
The final real-arithmetic step of the proof of [MTT16, Theorem 2]. From
Bach's Lemma 1, if there is no prime primitive root below `x` (so the
character-sum identity sums to zero), one gets
  `x/2 ≤ √x/20 + 3 + (7/9)(2^ω − 1)√x log p`,
i.e. with `s = √x`, `w = 2^ω − 1`, `L = log p`:
  `s²/2 ≤ s/20 + 3 + (7/9)·w·s·L`.
This lemma is the elementary deduction `s ≤ (8/5)·w·L` from that hypothesis,
using `s ≥ √1099 > 33`, `w ≥ 1`, `L ≥ 20` (paper, proof of Thm 2:
`√x ≤ 1/10 + 6/√x + (14/9)(2^ω−1) log p ≤ (8/5)(2^ω−1) log p`).
PROVED below as proof text; NOT Lean-checked (two elaboration attempts timed
out on the overloaded shared cell — see README §6). No number theory is used here.
-/
theorem mtt16_thm2_algebra {s w L : ℝ} (hs : 33 ≤ s) (hw : 1 ≤ w) (hL : 20 ≤ L)
    (h : s ^ 2 / 2 ≤ s / 20 + 3 + (7 / 9) * w * s * L) :
    s ≤ (8 / 5) * w * L := by
  have hs0 : (0 : ℝ) < s := by linarith
  have hwL : (20 : ℝ) ≤ w * L := by
    have hmul := mul_le_mul hw hL (by norm_num : (0 : ℝ) ≤ (20 : ℝ)) (by linarith : (0 : ℝ) ≤ w)
    simpa using hmul
  have h2 : s ^ 2 ≤ s / 10 + 6 + (14 / 9) * w * s * L := by linarith
  have h3 : s / 10 + 6 ≤ (2 / 45) * w * L * s := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ w * L - 20 by linarith) (show (0 : ℝ) ≤ s by linarith),
      mul_nonneg (show (0 : ℝ) ≤ s - 33 by linarith) (show (0 : ℝ) ≤ w * L by linarith)]
  have key : s * s ≤ (8 / 5) * w * L * s := by nlinarith [h2, h3]
  -- NOTE (Dec 8, burner 3GH-985): was `(mul_le_mul_right hs0).mp key` —
  -- `mul_le_mul_right` in this Mathlib rev is the monotone form, not the
  -- iff, so `.mp` does not apply. `le_of_mul_le_mul_right` is the
  -- cancellation lemma; proof repair only, statement untouched.
  exact le_of_mul_le_mul_right key hs0

/--
[MTT16, Theorem 2]. Assume GRH. For `p ≥ 10^9`, if there is no prime primitive
root below `x` (`1099 ≤ x`), then `√x ≤ (8/5)(2^ω(p−1) − 1) log p`.
Proved from `bach_lemma1` + `primitiveRoot_indicator` + `mtt16_thm2_algebra`:
multiply the indicator identity (5) by `Λ(n)(1 − n/x)`, sum over `n < x`,
apply (3)–(4) and `cBach_le_seven_ninths`, then take `s = √x`. TODO: write the
summation assembly (finite sums over divisors/characters, triangle inequality);
the only analytic input is `bach_lemma1`.
-/
theorem mtt16_theorem2_aux (hGRH : DirichletLNonvanishingRightOfHalf)
    (p : ℕ) (hp : p.Prime) (hp9 : 10 ^ 9 ≤ p)
    {x : ℝ} (hx : 1099 ≤ x) (hxg : x < leastPrimePrimitiveRoot p) :
    Real.sqrt x ≤ (8 / 5) * (2 ^ (p - 1).primeFactors.card - 1) * Real.log p := by
  sorry

/-- [MTT16, Theorem 2] in `ĝ(p)` form: `ĝ(p) ≤ ((8/5)(2^ω(p−1) − 1) log p)²`
for `p ≥ 10^9`. Follows from `mtt16_theorem2_aux` by taking `x` up to `ĝ(p)`
(the case `ĝ(p) ≤ 1099` is trivial since `((8/5) log 10^9)² ≈ 1099.4`).
TODO: write the sup argument. -/
theorem mtt16_theorem2 (hGRH : DirichletLNonvanishingRightOfHalf)
    (p : ℕ) (hp : p.Prime) (hp9 : 10 ^ 9 ≤ p) :
    (leastPrimePrimitiveRoot p : ℝ)
      ≤ ((8 / 5) * (2 ^ (p - 1).primeFactors.card - 1) * Real.log p) ^ 2 := by
  sorry

/-! ## §2 (end). Corollary 2 — reduction to a finite `ω` range -/

/-- Robin [1983, Thm 11], unconditional: `ω(n) ≤ 1.385 · log n / log log n`
for `n ≥ 3`. NOT in Mathlib (no `ω` bound at all — `Nat.primeFactors` exists,
but no estimate). TODO: formalize from the primorial lower bound
`∏_{q ≤ y} q ≥ ...` (Chebyshev-type estimates; Mathlib has PNT-level material
in `Mathlib/NumberTheory/LSeries/PrimesInAP.lean` and the Chebyshev bounds used
for PNT, but Robin's explicit constant needs work). -/
theorem robin_omega_bound (n : ℕ) (hn : 3 ≤ n) :
    (n.primeFactors.card : ℝ) ≤ 1.385 * Real.log n / Real.log (Real.log n) := by
  sorry

/--
[MTT16, Corollary 2]. Theorem 1 holds except possibly when
`p ∈ (2.5·10^15, 10^43)` and `ω(p−1) ∈ [7, 28]`. Proof: iterate
`mtt16_theorem2` + `robin_omega_bound` (each round shrinks the `p` range and
hence the `ω` cap: `p ≥ 10^49 → p ≤ 10^49 → ω ≤ 31 → p ≤ 10^47 → ω ≤ 28 →
p ≤ 10^43`); the lower end `p ≥ 2.5·10^15` is the unconditional computation of
Cohen–Oliveira e Silva–Trudgian [2016, Thm 1.1] (`g(p) < √p − 2` for
`409 < p < 2.5·10^15` and `p > 3.38·10^71`), itself a formalization project of
comparable size (explicit Burgess bounds + sieve). TODO.
-/
-- NOTE (Dec 8, burner 3GH-985): the range below is written `25 * 10 ^ 14`
-- (not `2.5 * 10 ^ 15` as in the paper's prose): `OfScientific ℕ` does not
-- exist, so the decimal literal cannot elaborate against `p : ℕ`. The two
-- are the same natural number (2.5·10^15); meaning unchanged.
theorem mtt16_corollary2 (hGRH : DirichletLNonvanishingRightOfHalf)
    (p : ℕ) (hp : p.Prime) :
    (leastPrimePrimitiveRoot p : ℝ) < Real.sqrt p - 2
      ∨ (25 * 10 ^ 14 < p ∧ p < 10 ^ 43 ∧ 7 ≤ (p - 1).primeFactors.card
          ∧ (p - 1).primeFactors.card ≤ 28) := by
  sorry

/-! ## §3. The sieving inequality -/

/--
[MTT16, Theorem 3 + §3.2, eqs. (9)–(11)]. Assume GRH. Let `e` be an even
divisor of `p − 1`, `p₁,…,pₛ` the primes dividing `p − 1` but not `e`,
`δ = 1 − ∑ pᵢ⁻¹ > 0`, `n = ω(p−1)`. If `ĝ(p) > x` then
  `ĝ(p) ≤ (2·c(p,x)·(2 + (s−1)/δ)·2^(n−s)·log p)²`.
Proof: the `e`-free indicator `f_e` and the sieve inequality (9),
`f_{p−1}(n) ≥ ∑ f_{pᵢe}(n) − (s−1) f_e(n)`, expanded via
`primitiveRoot_indicator`-type character sums (10), then (11) summed against
`Λ(n)(1 − n/x)` with `bach_lemma1`. Given Lemma 1 this is algebra + character
orthogonality (buildable); the `δ > 0` bookkeeping is elementary. TODO.
-/
theorem mtt16_sieve_inequality (hGRH : DirichletLNonvanishingRightOfHalf)
    (p : ℕ) (hp : p.Prime) (e : ℕ) (he : e ∣ p - 1) (he2 : 2 ∣ e)
    (s : ℕ) (δ : ℝ) (hδ : 0 < δ)
    {x : ℝ} (hx : 1 ≤ x) (hxg : x < leastPrimePrimitiveRoot p) :
    (leastPrimePrimitiveRoot p : ℝ)
      ≤ (2 * cBach p x * (2 + (s - 1 : ℝ) / δ)
          * 2 ^ ((p - 1).primeFactors.card - s) * Real.log p) ^ 2 := by
  sorry

/--
[MTT16, Corollary 4]. Theorem 1 holds except possibly when `ω(p−1) ∈ {12, 13, 14}`.
Proof: apply `mtt16_sieve_inequality` with the optimal `s` (`s = n − 2` for
`7 ≤ n ≤ 12`, `s = n − 3` for `13 ≤ n ≤ 28`) and the lower bound
`p − 1 ≥ ∏_{i≤n} qᵢ` (`qᵢ` the `i`-th prime), checking the resulting explicit
real inequalities for each `n ∈ [7, 28] ∖ {12, 13, 14}`. TODO: the per-`n`
numeric verifications are elementary real arithmetic (each a `nlinarith`/
`norm_num`-scale computation once the `δ` lower bounds are fixed).
-/
theorem mtt16_corollary4 (hGRH : DirichletLNonvanishingRightOfHalf)
    (p : ℕ) (hp : p.Prime) :
    (leastPrimePrimitiveRoot p : ℝ) < Real.sqrt p - 2
      ∨ (p - 1).primeFactors.card = 12 ∨ (p - 1).primeFactors.card = 13
      ∨ (p - 1).primeFactors.card = 14 := by
  sorry

/--
[MTT16, §3.1, Algorithm 1]. For `n ∈ {12, 13, 14}`, the recursive case-split
on which small primes divide `p − 1` (with the `δ` / interval-shrinking update
at each step) leaves only finitely many exceptional primes — 61,114 for
`n = 12`, 6,916 for `n = 13`, 0 for `n = 14` (Table 2) — each of which is then
checked directly in Sage (4.5 minutes total in the paper).
LEAN TODO (major engineering): reproduce Algorithm 1 as a verified computation
(the recursion + interval arithmetic), embed the generated exception list
(~68,030 primes, each `< ~10^17`, so they cannot be enumerated by `decide`),
and check each one by a `native_decide`-style powmod primitive-root test.
The algorithm's *correctness* (every `p` with `ω(p−1) = n` is either ruled out
by the sieve bound or appears in the list) is the mathematical content; the
list itself is data.
-/
theorem mtt16_algorithm1 (hGRH : DirichletLNonvanishingRightOfHalf)
    (p : ℕ) (hp : p.Prime) (hn : (p - 1).primeFactors.card = 12
      ∨ (p - 1).primeFactors.card = 13 ∨ (p - 1).primeFactors.card = 14) :
    (leastPrimePrimitiveRoot p : ℝ) < Real.sqrt p - 2 := by
  sorry

/-! ## §4. The finite check `p ≤ 2791` -/

/--
Finite check: every odd prime `p ≤ 2791` has a prime primitive root `q < p`
(in fact `q ≤ 53` — the largest least-prime-primitive-root in this range is
`ĝ(2791) = 53`, per the champions table in Treviño's slides).
DESIGN (not executed): define a `Bool` checker on `ℕ` that, for each `p`,
(i) tests primality by trial division to `√p`, (ii) factors `p − 1` by trial
division, (iii) tests primes `q < p` in increasing order for
`∀ l ∈ (p−1).primeFactors, q ^ ((p−1)/l) % p ≠ 1` (powmod), and returns
`true` iff some `q` passes; prove the checker sound (powmod computes the
`ZMod p` power, and `q ^ ((p−1)/l) ≠ 1` for all prime `l ∣ p−1` iff
`orderOf (q : ZMod p) = p − 1`, by cyclicity of `(ZMod p)ˣ`); then close the
`∀ p ≤ 2791` statement by `native_decide` on the closed decidable proposition
over `List.range 2792`. The compute is trivial (2791 tiny primes); the work is
the soundness proof, which is elementary group theory + `Nat.powMod` API.
Feasibility: assessed, NOT attempted in this run (no checker written, no
`native_decide` run). Note `native_decide` needs the statement to be a closed
`Decidable` prop — the checker must be a plain `ℕ → Bool` function, not a
`Prop`-level search.
-/
theorem finite_check_le_2791 (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp2791 : p ≤ 2791) :
    ∃ q, q.Prime ∧ q < p ∧ orderOf (q : ZMod p) = p - 1 := by
  sorry

/-! ## §5. Assembly — the main theorems -/

/-- [MTT16, Theorem 1] (prime-primitive-root part): `ĝ(p) < √p − 2` for `p > 2791`. -/
theorem mtt16_theorem1 (p : ℕ) (hp : p.Prime) (hp_large : 2791 < p) :
    (leastPrimePrimitiveRoot p : ℝ) < Real.sqrt p - 2 :=
  -- From Corollary 4 + Algorithm 1: every `p` is covered, since `p > 2791`
  -- rules out nothing by itself — the argument is: by `mtt16_corollary4`
  -- either the bound holds or `ω(p−1) ∈ {12,13,14}`, and in the latter case
  -- `mtt16_algorithm1` gives it. (The `2791 < p` hypothesis is used only via
  -- the `p > 409` / computation range in Corollary 2's unconditional input.)
  by
    rcases mtt16_corollary4 grh_import p hp with h | h | h | h
    · exact h
    · exact mtt16_algorithm1 grh_import p hp (Or.inl h)
    · exact mtt16_algorithm1 grh_import p hp (Or.inr (Or.inl h))
    · exact mtt16_algorithm1 grh_import p hp (Or.inr (Or.inr h))

/-- The sharp bound, in `∃ q` form (statement of `Challenge.erdos_985_sqrt_bound`). -/
theorem erdos_985_sqrt_bound (p : ℕ) (hp_prime : p.Prime) (hp_large : 2791 < p) :
    ∃ q : ℕ, q.Prime ∧ (q : ℝ) < Real.sqrt p - 2 ∧ orderOf (q : ZMod p) = p - 1 := by
  have hbound := mtt16_theorem1 p hp_prime hp_large
  -- `mtt16_theorem1` bounds `sInf S`, where `S` is the set of prime primitive
  -- roots. If `S` were empty, `sInf S = 0` and the bound would be vacuous, so
  -- the `∃ q` form needs `S` nonempty. TODO: prove nonemptiness for odd `p`:
  -- take a primitive root `g` mod `p` (exists, `(ZMod p)ˣ` is cyclic); by
  -- Dirichlet's theorem on primes in arithmetic progression
  -- (`Mathlib/NumberTheory/LSeries/PrimesInAP.lean`) there is a prime
  -- `q ≡ g (mod p)`, and any such `q` is a prime primitive root. Then
  -- `leastPrimePrimitiveRoot p ≤ q` by `Nat.sInf_le`, and the bound on the
  -- infimum transfers to `q` only after also knowing `q` attains it — in fact
  -- use `Nat.sInf_mem` (nonemptiness) to get `ĝ(p) ∈ S` and conclude directly.
  sorry

/-- The problem as posed (statement of `Challenge.erdos_985`). -/
theorem erdos_985 : ∀ (p : ℕ), p.Prime → p ≠ 2 →
    ∃ q, q.Prime ∧ q < p ∧ orderOf (q : ZMod p) = p - 1 := by
  intro p hp hp2
  by_cases hlarge : 2791 < p
  · obtain ⟨q, hq_prime, hq_bound, hq_order⟩ := erdos_985_sqrt_bound p hp hlarge
    refine ⟨q, hq_prime, ?_, hq_order⟩
    -- `q < √p − 2 < p` for `p > 2791`: `√p < p + 2` since `p ≥ 1`.
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hsqrt : Real.sqrt p < p + 2 := by
      -- NOTE (Dec 8, burner 3GH-985): was `by norm_num` — `norm_num` does not
      -- use the hypothesis `hp_pos : 0 < (p : ℝ)`, so it cannot prove
      -- `0 < (p : ℝ) + 2`; `linarith` closes it from `hp_pos`. Proof repair
      -- only, statement untouched.
      rw [Real.sqrt_lt' (by linarith : (0:ℝ) < p + 2)]
      nlinarith [hp_pos]
    have hq_lt : (q : ℝ) < p := by linarith
    exact_mod_cast hq_lt
  · push_neg at hlarge
    exact finite_check_le_2791 p hp hp2 hlarge

/-- The infimum form of the sharp bound (statement of
`Challenge.leastPrimePrimitiveRoot_lt_sqrt`). -/
theorem leastPrimePrimitiveRoot_lt_sqrt (p : ℕ) (hp_prime : p.Prime)
    (hp_large : 2791 < p) :
    (leastPrimePrimitiveRoot p : ℝ) < Real.sqrt p - 2 :=
  mtt16_theorem1 p hp_prime hp_large

end Erdos985
