import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-- (c) standalone, clean run for exit 0 + axiom check. -/
theorem log_p_ge_20_test {p : ℝ} (hp : 10 ^ 9 ≤ p) : 20 ≤ Real.log p := by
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

#print axioms log_p_ge_20_test
