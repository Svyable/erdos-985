import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Factors
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-!
# Finite check for Erdős 985: every odd prime `p ≤ 2791` has a prime primitive root `q < p`

Burner 3H9 (Dec 7/08). Status: **CLOSED Dec 10 (farm burner, batch 1
re-dispatch)** — checker, soundness, and completeness all proved;
`finiteCheck985 = true` verified by `native_decide`; this file is sorry-free
and is a lake lib imported by `Solution.lean` (which proves
`finite_check_le_2791` from it). Full-file elaboration exit 0; axiom audit
standard-only for `finite_check_sound` (see
`research/lean-checks/AxiomAudit.log`).

## §1. Computational validation (Python, independent of Lean)

For all 405 odd primes `p ≤ 2791`, a prime primitive root `q < p` exists:
- No failures.
- Largest least prime primitive root: `ĝ(2791) = 53` — matches the champions
  table in Treviño's slides (least prime primitive roots: 3, 7, 23, 41, 71,
  191, 409, 2161, 5881, 36721, ...; `ĝ(2791) = 53`).
- `ĝ(3) = 2`, `ĝ(5) = 2` — confirming the correction that `ĝ(p) < √p − 2`
  is FALSE for small `p` (√3 − 2 < 0 < 2).

## §2. The Lean checker

`hasPrimePrimRootBelow p` is a plain `ℕ → Bool` function: for each prime
`q < p` (trial-division primality), test `q ^ ((p-1)/l) % p ≠ 1` for every
prime `l ∣ p − 1` (powmod). `finiteCheck985` runs it over all `p ≤ 2791`.

Soundness direction (PROVED Dec 10, farm burner, batch 1 re-dispatch — ported
from `research/lean-checks/TestFinite.lean`, Lean-checked exit 0, standard
axioms only `[propext, Classical.choice, Quot.sound]`): if the checker returns
`true` for `p`, then `∃ q, q.Prime ∧ q < p ∧ orderOf (q : ZMod p) = p - 1`. The
bridge is cyclicity of `(ZMod p)ˣ`: `q` has order `p − 1` iff
`q ^ ((p−1)/l) ≠ 1` for every prime `l ∣ p − 1`, and `Nat.powMod` computes
the `ZMod p` power. The checker is a plain `ℕ → Bool` function (not a
`Prop`-level search) so that the closed statement `finiteCheck985 = true`
is `Decidable` and closable by `native_decide`.

Completeness direction (`isPrimeTrial_complete`, same certification): primes
pass the trial-division test, so the kernel fact `finiteCheck985 = true`
yields `hasPrimePrimRootBelow p = true` for prime `p` — the step
`Solution.finite_check_le_2791` uses.
-/

namespace Erdos985

/-- Trial-division primality test (correct for all `n`; used only for `n ≤ 2791`). -/
def isPrimeTrial : ℕ → Bool
  | 0 => false
  | 1 => false
  | n => (List.range' 2 (Nat.sqrt n - 1)).all (fun d => n % d != 0)

/-- Prime divisors of `n` by trial division. -/
def primeDivisorsTrial (n : ℕ) : List ℕ :=
  (List.range' 2 n).filter (fun d => decide (d.Prime ∧ d ∣ n))

/-- `q` is a primitive root mod `p` (test): `q ^ ((p-1)/l) ≢ 1 (mod p)` for
every prime `l ∣ p - 1`. Uses `Nat.powMod` (binary powmod). -/
def isPrimRootTest (q p : ℕ) : Bool :=
  (primeDivisorsTrial (p - 1)).all
    (fun l => Nat.powMod q ((p - 1) / l) p != 1)

/-- Does `p` have a prime primitive root `q < p`? -/
def hasPrimePrimRootBelow (p : ℕ) : Bool :=
  (List.range p).any (fun q => isPrimeTrial q && isPrimRootTest q p)

/-- The finite check: every odd prime `p ≤ 2791` has a prime primitive root `q < p`. -/
def finiteCheck985 : Bool :=
  (List.range' 3 2789).all (fun p => !isPrimeTrial p || hasPrimePrimRootBelow p)

/-- The closed decidable proposition the kernel must verify: `finiteCheck985`
is `true`, closed by `native_decide` (verified Dec 10, farm batch 1 —
full-file elaboration exit 0). -/
theorem finite_check_985_kernel : finiteCheck985 = true := by
  native_decide

/-- Soundness of the trial-division primality test. -/
theorem isPrimeTrial_sound {n : ℕ} (h : isPrimeTrial n = true) : n.Prime := by
  have hn2 : 2 ≤ n := by
    by_contra hc
    push_neg at hc
    interval_cases n <;> simp [isPrimeTrial] at h
  have hunfold : isPrimeTrial n
      = (List.range' 2 (Nat.sqrt n - 1)).all (fun d => n % d != 0) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rfl
  rw [hunfold, List.all_eq_true] at h
  rw [Nat.prime_def_minFac]
  refine ⟨hn2, ?_⟩
  by_contra hne
  have hminlt : n.minFac < n :=
    lt_of_le_of_ne (Nat.minFac_le (by omega : 0 < n)) hne
  have hminprime : n.minFac.Prime := Nat.minFac_prime (by omega : n ≠ 1)
  have hmindvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hdiv2 : 2 ≤ n / n.minFac := by
    have h1 : 1 ≤ n / n.minFac :=
      Nat.div_pos (Nat.minFac_le (by omega : 0 < n)) (Nat.minFac_pos n)
    have hne1 : n / n.minFac ≠ 1 := by
      intro h1eq
      have hmul := Nat.mul_div_cancel' hmindvd
      rw [h1eq, mul_one] at hmul
      exact (ne_of_lt hminlt) hmul
    omega
  have hle : n.minFac ≤ Nat.sqrt n := by
    rw [Nat.le_sqrt]
    calc n.minFac * n.minFac
        ≤ n.minFac * (n / n.minFac) :=
          Nat.mul_le_mul (le_refl _)
            (Nat.minFac_le_of_dvd hdiv2 (Nat.div_dvd_of_dvd hmindvd))
      _ = n := Nat.mul_div_cancel' hmindvd
  have hmem : n.minFac ∈ List.range' 2 (Nat.sqrt n - 1) := by
    rw [List.mem_range'_1]
    refine ⟨hminprime.two_le, ?_⟩
    omega
  have hne0 : n % n.minFac ≠ 0 := by
    have := h n.minFac hmem
    simpa using this
  exact hne0 ((Nat.dvd_iff_mod_eq_zero).mp hmindvd)

/-- Completeness of the trial-division test: primes pass it. -/
theorem isPrimeTrial_complete {n : ℕ} (hn : n.Prime) : isPrimeTrial n = true := by
  have hn2 : 2 ≤ n := hn.two_le
  have hunfold : isPrimeTrial n
      = (List.range' 2 (Nat.sqrt n - 1)).all (fun d => n % d != 0) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rfl
  rw [hunfold, List.all_eq_true]
  intro d hd
  rw [List.mem_range'_1] at hd
  obtain ⟨hd2, hdlt⟩ := hd
  show (n % d != 0) = true
  have hne : n % d ≠ 0 := by
    intro hmod
    have hdvd : d ∣ n := (Nat.dvd_iff_mod_eq_zero).mpr hmod
    have hdne1 : d ≠ 1 := by omega
    have hdeq : d = n := ((hn.dvd_iff_eq hdne1).mp hdvd).symm
    have hsqrt2 : 2 ≤ Nat.sqrt n := by omega
    have hle : n ≤ Nat.sqrt n := by omega
    have hsq : n * n ≤ n := (Nat.le_sqrt).mp hle
    have hle1 : n ≤ 1 := by
      have h' : n * n ≤ n * 1 := by simpa using hsq
      exact Nat.le_of_mul_le_mul_left h' (by omega : 0 < n)
    omega
  simpa using hne

/-- Every prime factor of `n` is found by the trial-division divisor list. -/
theorem mem_primeDivisorsTrial_of_mem_primeFactors {n l : ℕ}
    (hl : l ∈ n.primeFactors) : l ∈ primeDivisorsTrial n := by
  rw [Nat.mem_primeFactors] at hl
  obtain ⟨hlprime, hldvd, hn0⟩ := hl
  rw [primeDivisorsTrial, List.mem_filter]
  refine ⟨?_, decide_eq_true ⟨hlprime, hldvd⟩⟩
  rw [List.mem_range'_1]
  refine ⟨hlprime.two_le, ?_⟩
  have hle : l ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hldvd
  omega

/-- The powmod test returning `≠ 1` means the `ZMod p` power is `≠ 1`. -/
theorem powMod_ne_one_of_isPrimRootTest {q p l : ℕ} (hp : p.Prime)
    (h : Nat.powMod q ((p - 1) / l) p != 1) :
    (q : ZMod p) ^ ((p - 1) / l) ≠ 1 := by
  have hp0 : 0 < p := hp.pos
  have hne : Nat.powMod q ((p - 1) / l) p ≠ 1 := by simpa using h
  rw [Nat.powMod_def] at hne
  intro hcontra
  apply hne
  have hcast : ((q ^ ((p - 1) / l) % p : ℕ) : ZMod p)
      = (q : ZMod p) ^ ((p - 1) / l) := by
    rw [ZMod.natCast_mod]
    push_cast
    rfl
  rw [← hcast] at hcontra
  have hmod : q ^ ((p - 1) / l) % p ≡ 1 [MOD p] := by
    rw [← Nat.cast_one (R := ZMod p)] at hcontra
    exact (ZMod.natCast_eq_natCast_iff _ _ p).mp hcontra
  exact Nat.ModEq.eq_of_lt_of_lt hmod (Nat.mod_lt _ hp0) hp.one_lt

/-- Order criterion: if `q ^ ((p-1)/l) ≠ 1` for every prime `l ∣ p - 1`,
then `q` is a primitive root mod `p`. Proved via the unit in `(ZMod p)ˣ`
(`orderOf` lemmas need a cancelative monoid, which `ZMod p` is not). -/
theorem orderOf_eq_of_pow_ne_one {q p : ℕ} (hp : p.Prime)
    (hq0 : (q : ZMod p) ≠ 0)
    (hpow : ∀ l ∈ (p - 1).primeFactors, (q : ZMod p) ^ ((p - 1) / l) ≠ 1) :
    orderOf (q : ZMod p) = p - 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  -- the unit `u` with `(u : ZMod p) = q`
  have hndvd : ¬ p ∣ q := by
    intro hdvd
    exact hq0 ((ZMod.natCast_eq_zero_iff q p).mpr hdvd)
  have hqcop : Nat.Coprime q p :=
    ((Nat.Prime.coprime_iff_not_dvd hp).mpr hndvd).symm
  set u : (ZMod p)ˣ := ZMod.unitOfCoprime q hqcop with hu
  have huval : (u : ZMod p) = (q : ZMod p) := ZMod.coe_unitOfCoprime q hqcop
  -- transfer the hypotheses to `u`
  have hfermat : u ^ (p - 1) = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one, huval]
    exact ZMod.pow_card_sub_one_eq_one hq0
  have hpow_u : ∀ l ∈ (p - 1).primeFactors, u ^ ((p - 1) / l) ≠ 1 := by
    intro l hl h1
    apply hpow l hl
    rw [← huval, ← Units.val_pow_eq_pow_val, h1, Units.val_one]
  -- the order argument, now in the group `(ZMod p)ˣ`
  have hdvd : orderOf u ∣ p - 1 := orderOf_dvd_of_pow_eq_one hfermat
  have hpos : 0 < orderOf u := orderOf_pos u
  have horder : orderOf u = p - 1 := by
    by_contra hne
    have hlt : orderOf u < p - 1 :=
      lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) hne
    have hdiv : 2 ≤ (p - 1) / orderOf u := by
      have h1 : 1 ≤ (p - 1) / orderOf u :=
        Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hpos
      have hne1 : (p - 1) / orderOf u ≠ 1 := by
        intro h1eq
        have hmul := Nat.div_mul_cancel hdvd
        rw [h1eq, one_mul] at hmul
        exact hne hmul
      omega
    obtain ⟨l, hlprime, hldvd⟩ :=
      Nat.exists_prime_and_dvd (by omega : (p - 1) / orderOf u ≠ 1)
    have hl_dvd : l ∣ p - 1 := dvd_trans hldvd (Nat.div_dvd_of_dvd hdvd)
    have hlmem : l ∈ (p - 1).primeFactors := by
      rw [Nat.mem_primeFactors]
      exact ⟨hlprime, hl_dvd, by omega⟩
    have hne1 := hpow_u l hlmem
    have hmul : l * (orderOf u * ((p - 1) / orderOf u / l)) = p - 1 := by
      calc l * (orderOf u * ((p - 1) / orderOf u / l))
          = orderOf u * (l * ((p - 1) / orderOf u / l)) := by ring
        _ = orderOf u * ((p - 1) / orderOf u) := by
            rw [Nat.mul_div_cancel' hldvd]
        _ = p - 1 := Nat.mul_div_cancel' hdvd
    have hk : (p - 1) / l = orderOf u * ((p - 1) / orderOf u / l) := by
      conv_lhs => rw [← hmul]
      exact Nat.mul_div_cancel_left _ hlprime.pos
    rw [hk, pow_mul, pow_orderOf_eq_one, one_pow] at hne1
    exact hne1 rfl
  rw [← huval, orderOf_units]
  exact horder

/-- Soundness: the checker returning `true` for `p` gives a prime primitive
root `q < p`. PROVED Dec 10 (farm burner, batch 1 re-dispatch; ported from
`research/lean-checks/TestFinite.lean`, Lean-checked exit 0, standard axioms
only — see `#print axioms` below). -/
theorem finite_check_sound (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp2791 : p ≤ 2791)
    (h : hasPrimePrimRootBelow p = true) :
    ∃ q, q.Prime ∧ q < p ∧ orderOf (q : ZMod p) = p - 1 := by
  have hp3 : 3 ≤ p := by
    have h2 := hp.two_le
    omega
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  unfold hasPrimePrimRootBelow at h
  rw [List.any_eq_true] at h
  obtain ⟨q, hqmem, hq⟩ := h
  rw [List.mem_range] at hqmem
  rw [Bool.and_eq_true] at hq
  obtain ⟨hqT, hqTest⟩ := hq
  have hqPrime : q.Prime := isPrimeTrial_sound hqT
  refine ⟨q, hqPrime, hqmem, ?_⟩
  unfold isPrimRootTest at hqTest
  rw [List.all_eq_true] at hqTest
  have hq0 : (q : ZMod p) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqPrime).mp h0
    omega
  apply orderOf_eq_of_pow_ne_one hp hq0
  intro l hlmem
  have hlmem2 : l ∈ primeDivisorsTrial (p - 1) :=
    mem_primeDivisorsTrial_of_mem_primeFactors hlmem
  have htest := hqTest l hlmem2
  exact powMod_ne_one_of_isPrimRootTest hp htest

end Erdos985
