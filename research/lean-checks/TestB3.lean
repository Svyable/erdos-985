import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-- (b) ported, attempt 4: 3CORE's norm-form statement verbatim, with the
`Pow.Real` import that provides `Complex.norm_cpow_eq_rpow_re_of_pos`. -/
theorem zero_abs_pow_test {x : ℝ} (hx : 0 < x) {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    ‖(x : ℂ) ^ ρ‖ = Real.sqrt x := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, hρ, Real.sqrt_eq_rpow]

#print axioms zero_abs_pow_test
