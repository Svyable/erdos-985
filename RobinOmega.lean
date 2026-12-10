import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset

/-!
# Robin's ω bound — primorial caps for the Erdős 985 assembly

PINNED STATEMENTS (the exact forms the assembly needs).
The assembly (`Solution.lean`, `mtt16_corollary2`) needs upper bounds on
`ω(p - 1)` at the three scales of its bootstrap:

* `n < 10 ^ 43` ⟹ `ω(n) ≤ 28` (`omega_card_le_28_of_lt_1e43`),
* `n < 10 ^ 47` ⟹ `ω(n) ≤ 30` (`omega_card_le_30_of_lt_1e47`),
* `n < 10 ^ 49` ⟹ `ω(n) ≤ 31` (`omega_card_le_31_of_lt_1e49`),

with `p - 1` wrappers (`omega_card_sub_one_le_*`) for direct use in the
assembly. These are proved here, certified, from the primorial lower bound
(`prod_nth_prime_le_prod_of_primes`): if `ω(n) ≥ k` then `n` is at least the
product of the first `k` primes, and the three primorials exceed `10 ^ 43`,
`10 ^ 47`, `10 ^ 49` respectively (exact integer arithmetic, see
`prod_nth_prime_29`, `prod_nth_prime_31`, `prod_nth_prime_32`).

NOTE on the 1.385 form. The statement as written in `Solution.lean`,
`ω(n) ≤ 1.385 * log n / log log n` for `n ≥ 3` (Robin 1983, Acta Arith. 42,
367–389), is NOT proved here. It is BLOCKED on an explicit Chebyshev lower
bound `θ(x) ≥ c * x` with `c > 1 / 1.385 ≈ 0.722` (e.g. the classical
`θ(x) ≥ 0.92129 * x` for `x ≥ 59`) or equivalently Rosser's `p_k > k * log k`:
Mathlib's `Nat.Chebyshev.theta_ge` has constant `log 2 ≈ 0.693 < 0.722`, and
the leading-term product `0.693 * 1.385 < 1` makes the standard
primorial + Chebyshev argument fail for `log log n ≳ 70`; and Mathlib has no
`n`-th prime lower bound beyond `n + 2 ≤ p_n` (`Nat.add_two_le_nth_prime`).
The caps above are what the assembly actually consumes, and at the top scale
they are *stronger* than the 1.385 bound (which would give only `ω ≤ 29` at
`10 ^ 43` and `ω ≤ 33` at `10 ^ 49`). The sketch in `mtt16_corollary2`
claiming `ω ≤ 28` at `10 ^ 47` is false: the primorial
`2·3·…·109 ≈ 2.8 * 10 ^ 44` itself has `ω = 29` and is `< 10 ^ 47`; the true
cap there is `30`.
-/

open Finset

/-- Counting lemma: if `p` is a prime strictly above the `j`-th prime, then
there are at least `j + 2` primes `< p + 1` (the first `j + 1` primes, plus
`p` itself). -/
theorem count_prime_lt_succ {j : ℕ} {p : ℕ} (hp : p.Prime)
    (h : Nat.nth Nat.Prime j < p) : j + 2 ≤ Nat.count Nat.Prime (p + 1) := by
  classical
  set F := (Finset.range (j + 1)).image (Nat.nth Nat.Prime) ∪ {p} with hF
  have hcardF : F.card = j + 2 := by
    rw [hF, Finset.card_union_of_disjoint]
    · rw [Finset.card_image_of_injective _
        (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective,
        Finset.card_range, Finset.card_singleton]
    · rw [Finset.disjoint_singleton_right]
      simp only [Finset.mem_image, Finset.mem_range]
      rintro ⟨i, hi, rfl⟩
      have hle : Nat.nth Nat.Prime i ≤ Nat.nth Nat.Prime j :=
        (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mpr (Nat.lt_succ_iff.mp hi)
      exact absurd (hle.trans_lt h) (lt_irrefl _)
  have hsub : F ⊆ (Finset.range (p + 1)).filter Nat.Prime := by
    intro x hx
    rw [hF] at hx
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      rw [Finset.mem_filter, Finset.mem_range]
      have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      refine ⟨?_, Nat.prime_nth_prime i⟩
      have hle : Nat.nth Nat.Prime i ≤ Nat.nth Nat.Prime j :=
        (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mpr hi'
      exact Nat.lt_succ_of_lt (hle.trans_lt h)
    · rw [Finset.mem_singleton.mp hx, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_self p, hp⟩
  calc j + 2 = F.card := hcardF.symm
    _ ≤ ((Finset.range (p + 1)).filter Nat.Prime).card := Finset.card_le_card hsub
    _ = Nat.count Nat.Prime (p + 1) := (Nat.count_eq_card_filter_range _ _).symm

/-- Primorial comparison: the product of the first `k` primes from the `j`-th
onwards is at most the product of any `k` distinct primes that are all
`≥` the `j`-th prime. -/
theorem prod_nth_prime_le_prod_of_primes {j k : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hge : ∀ p ∈ S, Nat.nth Nat.Prime j ≤ p)
    (hcard : S.card = k) :
    ∏ i ∈ Finset.range k, Nat.nth Nat.Prime (j + i) ≤ ∏ p ∈ S, p := by
  induction k generalizing j S with
  | zero =>
    rw [Finset.card_eq_zero] at hcard
    simp [hcard]
  | succ k ih =>
    have hSne : S.Nonempty := Finset.card_pos.mp (by rw [hcard]; exact Nat.succ_pos k)
    have ha : S.min' hSne ∈ S := Finset.min'_mem S hSne
    have ha_prime : (S.min' hSne).Prime := hS _ ha
    have ha_ge : Nat.nth Nat.Prime j ≤ S.min' hSne := hge _ ha
    have hmin : ∀ p ∈ S, S.min' hSne ≤ p := fun p hp => Finset.min'_le S p hp
    have hcard' : (S.erase (S.min' hSne)).card = k := by
      rw [Finset.card_erase_of_mem ha, hcard]
      exact Nat.add_sub_cancel _ _
    have hS' : ∀ p ∈ S.erase (S.min' hSne), p.Prime :=
      fun p hp => hS p (Finset.mem_of_mem_erase hp)
    have hge' : ∀ p ∈ S.erase (S.min' hSne), Nat.nth Nat.Prime (j + 1) ≤ p := by
      intro p hp
      have hpS : p ∈ S := Finset.mem_of_mem_erase hp
      have hpne : p ≠ S.min' hSne := (Finset.mem_erase.mp hp).1
      have hplt : S.min' hSne < p := lt_of_le_of_ne (hmin p hpS) (Ne.symm hpne)
      have hjlt : Nat.nth Nat.Prime j < p := lt_of_le_of_lt ha_ge hplt
      have hcnt : j + 1 < Nat.count Nat.Prime (p + 1) := by
        have h2 := count_prime_lt_succ (hS p hpS) hjlt
        omega
      have hlt := (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).mp hcnt
      exact Nat.lt_succ_iff.mp hlt
    have ih' := ih (j := j + 1) (S := S.erase (S.min' hSne)) hS' hge' hcard'
    rw [Finset.prod_range_succ']
    have hprod : ∏ p ∈ S, p
        = S.min' hSne * ∏ p ∈ S.erase (S.min' hSne), p :=
      (Finset.mul_prod_erase S (fun p => p) ha).symm
    rw [hprod, Nat.add_zero, Nat.mul_comm (S.min' hSne)]
    have hshift : ∀ i : ℕ, Nat.nth Nat.Prime (j + (i + 1))
        = Nat.nth Nat.Prime (j + 1 + i) := by
      intro i
      congr 1
      omega
    rw [Finset.prod_congr rfl (fun i _ => hshift i)]
    exact Nat.mul_le_mul ih' ha_ge

/-- The `i`-th prime is the unique prime `m` with exactly `i` primes below it. -/
theorem nth_prime_eq_of_count {i m : ℕ} (hm : m.Prime)
    (hc : Nat.count Nat.Prime m = i) : Nat.nth Nat.Prime i = m := by
  have h1 : m ≤ Nat.nth Nat.Prime i := by
    rw [← Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime]
    exact hc.le
  have h2 : Nat.nth Nat.Prime i < m + 1 := by
    have hlt : i < Nat.count Nat.Prime (m + 1) := by
      have hsucc : Nat.count Nat.Prime (m + 1) = i + 1 := by
        simp only [Nat.count_succ, hm, hc, ite_true]
      rw [hsucc]
      exact Nat.lt_succ_self i
    exact (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).mp hlt
  exact le_antisymm (Nat.lt_succ_iff.mp h2) h1

set_option maxRecDepth 100000
/-- The first 32 primes, as values of `Nat.nth Nat.Prime`.
The `Nat.count` facts are discharged by `decide`; they need a raised
recursion depth because the kernel evaluation walks `List.countP` over the
whole range with a `minFac`-based primality test per element. -/
theorem nth_prime_0 : Nat.nth Nat.Prime 0 = 2 :=
  nth_prime_eq_of_count (by decide) (by decide)
theorem nth_prime_1 : Nat.nth Nat.Prime 1 = 3 :=
  nth_prime_eq_of_count (by decide) (by decide)
theorem nth_prime_2 : Nat.nth Nat.Prime 2 = 5 :=
  nth_prime_eq_of_count (by decide) (by decide)
theorem nth_prime_3 : Nat.nth Nat.Prime 3 = 7 :=
  nth_prime_eq_of_count (by decide) (by decide)
theorem nth_prime_4 : Nat.nth Nat.Prime 4 = 11 :=
  nth_prime_eq_of_count (by decide) (by decide)
theorem nth_prime_5 : Nat.nth Nat.Prime 5 = 13 :=
  nth_prime_eq_of_count (by decide) (by decide)
theorem nth_prime_6 : Nat.nth Nat.Prime 6 = 17 :=
  nth_prime_eq_of_count (by decide) (by decide)
theorem nth_prime_7 : Nat.nth Nat.Prime 7 = 19 :=
  nth_prime_eq_of_count (by decide) (by decide)
theorem nth_prime_8 : Nat.nth Nat.Prime 8 = 23 :=
  nth_prime_eq_of_count (by decide) (by decide)
theorem nth_prime_9 : Nat.nth Nat.Prime 9 = 29 :=
  nth_prime_eq_of_count (by decide) (by decide)
theorem nth_prime_10 : Nat.nth Nat.Prime 10 = 31 :=
  nth_prime_eq_of_count (by decide) (by decide)
theorem nth_prime_11 : Nat.nth Nat.Prime 11 = 37 :=
  nth_prime_eq_of_count (by decide) (by decide)
theorem nth_prime_12 : Nat.nth Nat.Prime 12 = 41 :=
  nth_prime_eq_of_count (by decide) (by decide)
theorem nth_prime_13 : Nat.nth Nat.Prime 13 = 43 :=
  nth_prime_eq_of_count (by decide) (by decide)
theorem nth_prime_14 : Nat.nth Nat.Prime 14 = 47 :=
  nth_prime_eq_of_count (by decide) (by decide)
theorem nth_prime_15 : Nat.nth Nat.Prime 15 = 53 :=
  nth_prime_eq_of_count (by decide) (by decide)
theorem nth_prime_16 : Nat.nth Nat.Prime 16 = 59 :=
  nth_prime_eq_of_count (by decide) (by decide)
theorem nth_prime_17 : Nat.nth Nat.Prime 17 = 61 :=
  nth_prime_eq_of_count (by decide) (by decide)
theorem nth_prime_18 : Nat.nth Nat.Prime 18 = 67 :=
  nth_prime_eq_of_count (by decide) (by decide)
theorem nth_prime_19 : Nat.nth Nat.Prime 19 = 71 :=
  nth_prime_eq_of_count (by decide) (by decide)
theorem nth_prime_20 : Nat.nth Nat.Prime 20 = 73 :=
  nth_prime_eq_of_count (by decide) (by decide)
theorem nth_prime_21 : Nat.nth Nat.Prime 21 = 79 :=
  nth_prime_eq_of_count (by decide) (by decide)
theorem nth_prime_22 : Nat.nth Nat.Prime 22 = 83 :=
  nth_prime_eq_of_count (by decide) (by decide)
theorem nth_prime_23 : Nat.nth Nat.Prime 23 = 89 :=
  nth_prime_eq_of_count (by decide) (by decide)
theorem nth_prime_24 : Nat.nth Nat.Prime 24 = 97 :=
  nth_prime_eq_of_count (by decide) (by decide)
theorem nth_prime_25 : Nat.nth Nat.Prime 25 = 101 :=
  nth_prime_eq_of_count (by decide) (by decide)
theorem nth_prime_26 : Nat.nth Nat.Prime 26 = 103 :=
  nth_prime_eq_of_count (by decide) (by decide)
theorem nth_prime_27 : Nat.nth Nat.Prime 27 = 107 :=
  nth_prime_eq_of_count (by decide) (by decide)
theorem nth_prime_28 : Nat.nth Nat.Prime 28 = 109 :=
  nth_prime_eq_of_count (by decide) (by decide)
theorem nth_prime_29 : Nat.nth Nat.Prime 29 = 113 :=
  nth_prime_eq_of_count (by decide) (by decide)
theorem nth_prime_30 : Nat.nth Nat.Prime 30 = 127 :=
  nth_prime_eq_of_count (by decide) (by decide)
theorem nth_prime_31 : Nat.nth Nat.Prime 31 = 131 :=
  nth_prime_eq_of_count (by decide) (by decide)

/-- The product of the first 29 primes (exact). -/
theorem prod_nth_prime_29 :
    ∏ i ∈ Finset.range 29, Nat.nth Nat.Prime i
      = 279734996817854936178276161872067809674997230 := by
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, nth_prime_0, nth_prime_1, nth_prime_2,
    nth_prime_3, nth_prime_4, nth_prime_5, nth_prime_6, nth_prime_7,
    nth_prime_8, nth_prime_9, nth_prime_10, nth_prime_11, nth_prime_12,
    nth_prime_13, nth_prime_14, nth_prime_15, nth_prime_16, nth_prime_17,
    nth_prime_18, nth_prime_19, nth_prime_20, nth_prime_21, nth_prime_22,
    nth_prime_23, nth_prime_24, nth_prime_25, nth_prime_26, nth_prime_27,
    nth_prime_28]
  decide

/-- The product of the first 31 primes (exact). -/
theorem prod_nth_prime_31 :
    ∏ i ∈ Finset.range 31, Nat.nth Nat.Prime i
      = 4014476939333036189094441199026045136645885247730 := by
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, nth_prime_0, nth_prime_1, nth_prime_2,
    nth_prime_3, nth_prime_4, nth_prime_5, nth_prime_6, nth_prime_7,
    nth_prime_8, nth_prime_9, nth_prime_10, nth_prime_11, nth_prime_12,
    nth_prime_13, nth_prime_14, nth_prime_15, nth_prime_16, nth_prime_17,
    nth_prime_18, nth_prime_19, nth_prime_20, nth_prime_21, nth_prime_22,
    nth_prime_23, nth_prime_24, nth_prime_25, nth_prime_26, nth_prime_27,
    nth_prime_28, nth_prime_29, nth_prime_30]
  decide

/-- The product of the first 32 primes (exact). -/
theorem prod_nth_prime_32 :
    ∏ i ∈ Finset.range 32, Nat.nth Nat.Prime i
      = 525896479052627740771371797072411912900610967452630 := by
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, nth_prime_0, nth_prime_1, nth_prime_2,
    nth_prime_3, nth_prime_4, nth_prime_5, nth_prime_6, nth_prime_7,
    nth_prime_8, nth_prime_9, nth_prime_10, nth_prime_11, nth_prime_12,
    nth_prime_13, nth_prime_14, nth_prime_15, nth_prime_16, nth_prime_17,
    nth_prime_18, nth_prime_19, nth_prime_20, nth_prime_21, nth_prime_22,
    nth_prime_23, nth_prime_24, nth_prime_25, nth_prime_26, nth_prime_27,
    nth_prime_28, nth_prime_29, nth_prime_30, nth_prime_31]
  decide

/-- General primorial cap: if `n` is below the product of the first `k`
primes (with `k ≥ 1`), then `ω(n) < k`. -/
theorem omega_card_lt_of_lt_prod_nth_prime {n k : ℕ} (hk0 : 0 < k)
    (hn : n < ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i) :
    n.primeFactors.card < k := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp [hk0]
  · by_contra h
    have hk : k ≤ n.primeFactors.card := Nat.not_lt.mp h
    obtain ⟨T, hT⟩ := Finset.powersetCard_nonempty.mpr hk
    rw [Finset.mem_powersetCard] at hT
    obtain ⟨hTsub, hTcard⟩ := hT
    have hTprime : ∀ p ∈ T, p.Prime :=
      fun p hp => Nat.prime_of_mem_primeFactors (hTsub hp)
    have hTge : ∀ p ∈ T, Nat.nth Nat.Prime 0 ≤ p := by
      intro p hp
      rw [nth_prime_0]
      exact (hTprime p hp).two_le
    have hle := prod_nth_prime_le_prod_of_primes (j := 0) hTprime hTge hTcard
    simp only [Nat.zero_add] at hle
    have hTle : ∏ p ∈ T, p ≤ ∏ p ∈ n.primeFactors, p := by
      apply Finset.prod_le_prod_of_subset_of_one_le hTsub
      intro p hp _
      exact (Nat.prime_of_mem_primeFactors hp).one_le
    have hle2 : ∏ p ∈ n.primeFactors, p ≤ n :=
      Nat.le_of_dvd hpos (Nat.prod_primeFactors_dvd n)
    exact absurd (hle.trans (hTle.trans hle2)) (not_le.mpr hn)

/-- Robin cap at `10 ^ 43`: `ω(n) ≤ 28` for `n < 10 ^ 43`. -/
theorem omega_card_le_28_of_lt_1e43 {n : ℕ} (hn : n < 10 ^ 43) :
    n.primeFactors.card ≤ 28 := by
  have hlt : n < ∏ i ∈ Finset.range 29, Nat.nth Nat.Prime i := by
    rw [prod_nth_prime_29]
    exact lt_trans hn (by decide)
  have h := omega_card_lt_of_lt_prod_nth_prime (by decide) hlt
  omega

/-- Robin cap at `10 ^ 47`: `ω(n) ≤ 30` for `n < 10 ^ 47`. -/
theorem omega_card_le_30_of_lt_1e47 {n : ℕ} (hn : n < 10 ^ 47) :
    n.primeFactors.card ≤ 30 := by
  have hlt : n < ∏ i ∈ Finset.range 31, Nat.nth Nat.Prime i := by
    rw [prod_nth_prime_31]
    exact lt_trans hn (by decide)
  have h := omega_card_lt_of_lt_prod_nth_prime (by decide) hlt
  omega

/-- Robin cap at `10 ^ 49`: `ω(n) ≤ 31` for `n < 10 ^ 49`. -/
theorem omega_card_le_31_of_lt_1e49 {n : ℕ} (hn : n < 10 ^ 49) :
    n.primeFactors.card ≤ 31 := by
  have hlt : n < ∏ i ∈ Finset.range 32, Nat.nth Nat.Prime i := by
    rw [prod_nth_prime_32]
    exact lt_trans hn (by decide)
  have h := omega_card_lt_of_lt_prod_nth_prime (by decide) hlt
  omega

/-- Assembly form: `ω(p - 1) ≤ 28` for `p < 10 ^ 43`. -/
theorem omega_card_sub_one_le_28_of_lt_1e43 {p : ℕ} (hp : p < 10 ^ 43) :
    (p - 1).primeFactors.card ≤ 28 :=
  omega_card_le_28_of_lt_1e43 (by omega)

/-- Assembly form: `ω(p - 1) ≤ 30` for `p < 10 ^ 47`. -/
theorem omega_card_sub_one_le_30_of_lt_1e47 {p : ℕ} (hp : p < 10 ^ 47) :
    (p - 1).primeFactors.card ≤ 30 :=
  omega_card_le_30_of_lt_1e47 (by omega)

/-- Assembly form: `ω(p - 1) ≤ 31` for `p < 10 ^ 49`. -/
theorem omega_card_sub_one_le_31_of_lt_1e49 {p : ℕ} (hp : p < 10 ^ 49) :
    (p - 1).primeFactors.card ≤ 31 :=
  omega_card_le_31_of_lt_1e49 (by omega)
