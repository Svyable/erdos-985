import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-- Farm-985 test copy of `cBach_le_seven_ninths` (Solution.lean).
Targeted imports only (no full Mathlib) so it elaborates on the starved cell.
Recreated after the Dec 10 ~21:05 UTC runtime restart wiped /tmp. -/

noncomputable def cBach (p x : ℝ) : ℝ :=
  (2 / 3) * (1 + 2 / Real.sqrt x + 3 / x ^ (3 / 2 : ℝ)) * (1 + (5 / 3) / Real.log p)
    + (Real.log x + 2) / (Real.sqrt x * Real.log p)

/-- `log 10 ≥ 2.3025`, from the `d9` bounds on `log 2` and `log 5`. -/
theorem log_ten_ge_test : (23025 / 10000 : ℝ) ≤ Real.log 10 := by
  have h : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  rw [h]
  have h2 := Real.log_two_gt_d9
  have h5 := Real.log_five_gt_d9
  linarith

/-- `log 1099 ≤ 7.01`: `exp 7.01 ≥ (exp 1)^7 · 1.01 > 2.718^7 · 1.01 > 1099`. -/
theorem log_1099_le_test : Real.log 1099 ≤ (701 / 100 : ℝ) := by
  rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 1099)]
  have h7 : Real.exp 7 = (Real.exp 1) ^ 7 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  have h701 : Real.exp (701 / 100 : ℝ) = Real.exp 7 * Real.exp (1 / 100 : ℝ) := by
    rw [← Real.exp_add]
    congr 1
    norm_num
  have hexp1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hge : (1099 : ℝ) ≤ (Real.exp 1) ^ 7 * (1 + (1 / 100 : ℝ)) := by
    calc (1099 : ℝ) ≤ (2.718 : ℝ) ^ 7 * (1 + (1 / 100 : ℝ)) := by norm_num
      _ ≤ (Real.exp 1) ^ 7 * (1 + (1 / 100 : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.718) hexp1.le 7) (by norm_num)
  rw [h701]
  calc (1099 : ℝ) ≤ (Real.exp 1) ^ 7 * (1 + (1 / 100 : ℝ)) := hge
    _ = Real.exp 7 * (1 + (1 / 100 : ℝ)) := by rw [h7]
    _ ≤ Real.exp 7 * Real.exp (1 / 100 : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos 7).le
        have := Real.add_one_le_exp (1 / 100 : ℝ)
        linarith

/-- `√1099 ≥ 33.15`. -/
theorem sqrt_1099_ge_test : (3315 / 100 : ℝ) ≤ Real.sqrt 1099 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3315 / 100)]
  exact Real.sqrt_le_sqrt (by norm_num)

/-- The smoothed-occupancy ratio `(log x + 2)/√x` is antitone on `[1099, ∞)`,
proved without derivatives: with `t = x/1099 ≥ 1`,
`log t ≤ 2(√t - 1)` and `log 1099 + 2 ≥ 2` do the work. -/
theorem g_antitone_test {x : ℝ} (hx : 1099 ≤ x) :
    (Real.log x + 2) / Real.sqrt x ≤ (Real.log 1099 + 2) / Real.sqrt 1099 := by
  have hx0 : (0 : ℝ) < x := by linarith
  have h1099 : (0 : ℝ) < (1099 : ℝ) := by norm_num
  set t : ℝ := x / 1099 with ht_def
  have ht1 : (1 : ℝ) ≤ t := by rw [ht_def, le_div_iff₀ h1099]; linarith
  have ht0 : (0 : ℝ) < t := by linarith
  have hlogt : Real.log t ≤ 2 * (Real.sqrt t - 1) := by
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ht0)
    rw [Real.log_sqrt ht0.le] at h
    linarith
  have hlogx : Real.log x = Real.log 1099 + Real.log t := by
    have : x = 1099 * t := by rw [ht_def]; field_simp
    rw [this, Real.log_mul (by norm_num : (1099 : ℝ) ≠ 0) (ne_of_gt ht0)]
  have hsqrtx : Real.sqrt x = Real.sqrt 1099 * Real.sqrt t := by
    have : x = 1099 * t := by rw [ht_def]; field_simp
    rw [this, Real.sqrt_mul h1099.le]
  have hL : (2 : ℝ) ≤ Real.log 1099 + 2 := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 1099)
    linarith
  have hu1 : (1 : ℝ) ≤ Real.sqrt t := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ht1
  have hs0 : (0 : ℝ) < Real.sqrt 1099 := Real.sqrt_pos.mpr h1099
  have hu0 : (0 : ℝ) < Real.sqrt t := Real.sqrt_pos.mpr ht0
  rw [hlogx, hsqrtx]
  rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < Real.sqrt 1099 * Real.sqrt t) hs0]
  -- `(log 1099 + log t + 2) * √1099 ≤ (log 1099 + 2) * (√1099 * √t)`
  -- i.e. `L + log t ≤ L * √t`, from `log t ≤ 2(√t - 1)` and `L ≥ 2`, `√t ≥ 1`.
  have key : Real.log t ≤ (Real.log 1099 + 2) * (Real.sqrt t - 1) := by
    have h1 : (2 : ℝ) * (Real.sqrt t - 1) ≤ (Real.log 1099 + 2) * (Real.sqrt t - 1) :=
      mul_le_mul_of_nonneg_right hL (by linarith)
    linarith
  nlinarith [key, hs0, hu0, hu1, Real.log_nonneg (by norm_num : (1:ℝ) ≤ 1099)]

theorem cBach_le_seven_ninths_test {p x : ℝ} (hp : 10 ^ 9 ≤ p) (hx : 1099 ≤ x) :
    cBach p x ≤ 7 / 9 := by
  have hp0 : (0 : ℝ) < p := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  -- `log p ≥ 20.7`
  have hlogp : (207 / 10 : ℝ) ≤ Real.log p := by
    have h1 : Real.log (10 ^ 9 : ℝ) ≤ Real.log p :=
      Real.log_le_log (by positivity) hp
    rw [Real.log_pow] at h1
    have h10 := log_ten_ge_test
    push_cast at h1
    -- `9 * log 10 ≥ 9 * 2.3025 = 20.7225 ≥ 20.7`
    linarith
  -- `√x ≥ 33.15`
  have hsqrtx : (3315 / 100 : ℝ) ≤ Real.sqrt x :=
    le_trans sqrt_1099_ge_test (Real.sqrt_le_sqrt hx)
  -- `x^(3/2) = x * √x ≥ 1099 * 33.15`
  have hrpow : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx0, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hrpow_ge : (1099 : ℝ) * (3315 / 100) ≤ x ^ (3 / 2 : ℝ) := by
    rw [hrpow]
    exact mul_le_mul hx hsqrtx (by norm_num) (by linarith)
  -- First factor `≤ 707/1000`
  have hA : (2 / 3 : ℝ) * (1 + 2 / Real.sqrt x + 3 / x ^ (3 / 2 : ℝ)) ≤ 707 / 1000 := by
    have h1 : (2 : ℝ) / Real.sqrt x ≤ 2 / (3315 / 100) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqrtx
    have h2 : (3 : ℝ) / x ^ (3 / 2 : ℝ) ≤ 3 / (1099 * (3315 / 100)) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity) hrpow_ge
    have h3 : (1 : ℝ) + 2 / Real.sqrt x + 3 / x ^ (3 / 2 : ℝ)
        ≤ 1 + 2 / (3315 / 100) + 3 / (1099 * (3315 / 100)) := by linarith
    have h4 : (2 / 3 : ℝ) * (1 + 2 / (3315 / 100) + 3 / (1099 * (3315 / 100)))
        ≤ 707 / 1000 := by norm_num
    calc (2 / 3 : ℝ) * (1 + 2 / Real.sqrt x + 3 / x ^ (3 / 2 : ℝ))
        ≤ (2 / 3) * (1 + 2 / (3315 / 100) + 3 / (1099 * (3315 / 100))) :=
          mul_le_mul_of_nonneg_left h3 (by norm_num)
      _ ≤ 707 / 1000 := h4
  -- Second factor `≤ 671/621`
  have hB : (1 : ℝ) + (5 / 3) / Real.log p ≤ 671 / 621 := by
    have h1 : (5 / 3 : ℝ) / Real.log p ≤ (5 / 3) / (207 / 10) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlogp
    have h2 : (1 : ℝ) + (5 / 3) / (207 / 10) = 671 / 621 := by norm_num
    linarith
  -- Tail term `≤ 9010/686205`
  have hC : (Real.log x + 2) / (Real.sqrt x * Real.log p) ≤ 9010 / 686205 := by
    have hg := g_antitone_test hx
    have hg2 : (Real.log x + 2) / Real.sqrt x ≤ 901 / 3315 := by
      have h1 : (Real.log 1099 + 2) / Real.sqrt 1099 ≤ 901 / 3315 := by
        have hnum : Real.log 1099 + 2 ≤ 701 / 100 + 2 := by linarith [log_1099_le_test]
        have hden : (3315 / 100 : ℝ) ≤ Real.sqrt 1099 := sqrt_1099_ge_test
        have h2 : (701 / 100 + 2 : ℝ) / (3315 / 100) = 901 / 3315 := by norm_num
        rw [← h2]
        gcongr
      exact le_trans hg h1
    have hC' : (Real.log x + 2) / (Real.sqrt x * Real.log p)
        = ((Real.log x + 2) / Real.sqrt x) / Real.log p := by
      rw [div_mul_eq_div_div]
    rw [hC']
    have hpos : (0 : ℝ) ≤ (Real.log x + 2) / Real.sqrt x := by
      apply div_nonneg _ (Real.sqrt_nonneg x)
      have hxl : (1 : ℝ) ≤ x := by linarith
      have := Real.log_nonneg hxl
      linarith
    calc ((Real.log x + 2) / Real.sqrt x) / Real.log p
        ≤ ((Real.log x + 2) / Real.sqrt x) / (207 / 10) :=
          div_le_div_of_nonneg_left hpos (by norm_num) hlogp
      _ ≤ (901 / 3315) / (207 / 10) :=
          div_le_div_of_nonneg_right hg2 (by norm_num)
      _ = 9010 / 686205 := by norm_num
  -- Assemble
  have hA0 : (0 : ℝ) ≤ (2 / 3) * (1 + 2 / Real.sqrt x + 3 / x ^ (3 / 2 : ℝ)) := by
    apply mul_nonneg (by norm_num)
    have h1 : (0 : ℝ) ≤ 2 / Real.sqrt x := by positivity
    have h2 : (0 : ℝ) ≤ 3 / x ^ (3 / 2 : ℝ) := by positivity
    linarith
  have hB0 : (0 : ℝ) ≤ 1 + (5 / 3) / Real.log p := by
    have : (0 : ℝ) ≤ (5 / 3) / Real.log p := by positivity
    linarith
  unfold cBach
  calc (2 / 3) * (1 + 2 / Real.sqrt x + 3 / x ^ (3 / 2 : ℝ)) * (1 + (5 / 3) / Real.log p)
        + (Real.log x + 2) / (Real.sqrt x * Real.log p)
      ≤ (707 / 1000) * (671 / 621) + 9010 / 686205 := by
        apply add_le_add _ hC
        exact mul_le_mul hA hB hB0 (by norm_num)
    _ ≤ 7 / 9 := by norm_num

#print axioms cBach_le_seven_ninths_test
