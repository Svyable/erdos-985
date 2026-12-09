import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# (C1): the `|x^ρ| = √x` step from the GRH import — PROVED (port from 3CORE)

Burner 3H9 (Dec 7/08) wrote the statement; burner 3GH-A4 (Dec 8) ported the
proof from 3CORE's `ExplicitFormulaCore.zero_abs_pow`
(`explicit-formula-core/ExplicitFormulaCore/Basic.lean:68`, exit 0) and
Lean-checked this file's exact statement: exit 0, standard axioms only
(`[propext, Classical.choice, Quot.sound]`, no `sorryAx`) — see
`research/985-MICRO-TRACE.md`.

Note on the statement: this file originally stated the lemma with
`Complex.abs`, but `Complex.abs` is a REMOVED constant in this Mathlib rev
(no `def abs` in any `Complex` namespace; only stale doc mentions and one
unused `local notation` in `Mathlib/Analysis/Complex/Isometry.lean:44`
survive; the docstring's `Complex.abs_cpow_eq_rpow_re_of_pos` does not
exist either). The port therefore adopts 3CORE's `‖·‖` statement verbatim.

This is the one step of the zero-sum estimate (BACH-DECOMPOSITION.md, piece
(C)) that does NOT need the explicit formula or zero counting: given that a
zero `ρ` of `L(s, χ)` lies on `Re s = 1/2` (the companion theorem
`LFunction_eq_zero_re` in `lsernau/grh-lean`), the summand `x^ρ` has absolute
value exactly `√x`. It is the only place the GRH import enters the estimate,
and it is pure complex arithmetic.
-/

open Complex in
/-- If `ρ` lies on the critical line, `|x^ρ| = √x` for `x > 0`.
Ported Dec 8 (burner 3GH-A4) from `ExplicitFormulaCore.zero_abs_pow`
(3CORE `Basic.lean:68`); statement in 3CORE's `‖·‖` form verbatim, since
`Complex.abs` no longer exists in this Mathlib (see the file header). The
zero-location hypothesis `hρ` is taken as an explicit hypothesis here; in
the final build it is discharged by `LFunction_eq_zero_re` from the
grh-compact import (the nonvanishing form alone does not locate zeros — it
only rules out `Re s > 1/2`; the functional equation + nonvanishing gives
`Re s = 1/2`). -/
theorem zero_abs_pow {x : ℝ} (hx : 0 < x) {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    ‖(x : ℂ) ^ ρ‖ = Real.sqrt x := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, hρ, Real.sqrt_eq_rpow]
