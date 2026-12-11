import Mathlib.GroupTheory.OrderOfElement
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Common
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases

/-!
# Erdős Problem 985, variant `two_three_five_primitive_root` (Heath-Brown)

Target statement (verbatim from `FormalConjectures/ErdosProblems/985.lean`,
`Erdos985.erdos_985.variants.two_three_five_primitive_root`, fetched live from
google-deepmind/formal-conjectures main on 2026-12-10; see the byte-check note in
`research/985-TWO-THREE-FIVE.md`):

> `Set.Infinite {p : ℕ | p.Prime ∧ (orderOf (2 : ZMod p) = p - 1 ∨
>   orderOf (3 : ZMod p) = p - 1 ∨ orderOf (5 : ZMod p) = p - 1)}`

i.e. at least one of 2, 3, 5 is a primitive root modulo `p` for infinitely many
primes `p`. Category "research solved", body `sorry`, no `formal_proof` link,
no Palomar entry.

## Literature (corrected)

The `TODO` comment in formal-conjectures mentions Hooley's GRH-conditional proof
that a *single* base `a` is a primitive root infinitely often (RH for the
Dedekind zeta functions of the Kummer fields `ℚ(ζ_q, a^{1/q})`). But this
variant is Heath-Brown's theorem, and it is **unconditional**:

- D. R. Heath-Brown, *Artin's conjecture for primitive roots*,
  Quart. J. Math. Oxford (2) 37 (1986), 27–38. DOI: 10.1093/qmath/37.1.27.
  Theorem: if `q, r, s` are three multiplicatively independent integers, none
  of `q, r, s, -3qr, -3qs, -3rs, qrs` a square, then at least one of them is a
  primitive root mod `p` for infinitely many primes `p`. In particular at
  least one of 2, 3, 5 is (there are at most two prime bases for which Artin's
  conjecture can fail). See also Perucca, *On the introductory notes on
  Artin's conjecture*, §5 (Theorem 5.1, Corollary 5.2).

Proof outline (Heath-Brown 1986, via Gupta–Murty). Fix the residue class
`p ≡ 197 (mod 240)` and the sieve set `S₂` of primes `p` with `(p-1)/4`
prime or a product of two primes `q₁ ≤ q₂` with `q₁ ≥ ((p-1)/4)^α`
(`P₂(α)` condition). A Chen-type linear sieve + Bombieri–Vinogradov gives
`#S₂(x) ≫ x / log²x`. For `p ∈ S₂`, quadratic reciprocity gives
`(2/p) = (3/p) = (5/p) = -1`, so each of 2, 3, 5 has order in
`{4, 4q₁, 4q₂, 4q₁q₂}`; the order-`4` case happens only for `p ≤ 13`. The
"bad" primes of `S₂` — those where none of 2, 3, 5 is primitive, i.e. every
order is `4q₁` or `4q₂` — are counted by character-sum / Chebotarev bounds:
`O(x^{1-2δ} / log²x)` for the `4q₁` case and `O(x^{4(1-α)/3} / log²x)` for
the `4q₂` case, both `o(x / log²x)` for the paper's parameters. Hence
infinitely many `p ∈ S₂` have one of 2, 3, 5 primitive.

## What is certified here

- §1 `primitiveRoot_test`, `not_primitiveRoot_witness`: the prime-divisor test
  for primitive roots mod `p`.
- §2 `legendre_two_three_five_neg`: for `p ≡ 197 (mod 240)` prime,
  `(2/p) = (3/p) = (5/p) = -1`.
- §3 `orderOf_mem_four_mul`, `pow_four_ne_one_of_prime_gt`: the order
  classification for `(p-1)/4 = q₁q₂`, and the exclusion of order `4` for
  `p > 13`. These are exactly the algebraic inputs to the bad-case bounds.
- §4 `two_three_five_primitive_root_of_heathBrownInputs`: the counting
  assembly — the fc statement follows from the two analytic inputs
  (`heathBrownInputs`), stated precisely as a sieve lower bound plus a
  bad-case `o(x / log²x)` bound.

## Blocker (exact)

`heathBrownInputs α`: the sieve lower bound `#S₂(x) ≫ x/log²x` and the
bad-case bound `bad(x) = o(x/log²x)`. Neither is in Mathlib: there is no
linear sieve, no Bombieri–Vinogradov, no Chebotarev density theorem, and no
Brun–Titchmarsh bound. Discharging `heathBrownInputs` is the whole remaining
mathematics of this variant. The algebraic lemmas above are the complete
non-analytic content of Heath-Brown's proof.
-/

namespace Erdos985

open Filter Asymptotics

/-! ## §1. The primitive-root test -/

/-- The prime-divisor test for primitive roots: for `p` prime and `a ≠ 0`
mod `p`, `a` is a primitive root iff `a ^ ((p-1)/q) ≠ 1` for every prime
`q ∣ p - 1`. (Cf. Perucca, *op. cit.*, Exercise 8.) -/
theorem primitiveRoot_test {p : ℕ} (hp : p.Prime) {a : ZMod p} (ha : a ≠ 0) :
    orderOf a = p - 1 ↔ ∀ q : ℕ, q.Prime → q ∣ p - 1 → a ^ ((p - 1) / q) ≠ 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hpos : 0 < p - 1 := by have := hp.two_le; omega
  constructor
  · intro hord q hq hqdvd hpow
    have hdvd : orderOf a ∣ (p - 1) / q := orderOf_dvd_iff_pow_eq_one.mpr hpow
    rw [hord] at hdvd
    have hdivpos : 0 < (p - 1) / q := Nat.div_pos (Nat.le_of_dvd hpos hqdvd) hq.pos
    have hle := Nat.le_of_dvd hdivpos hdvd
    have hlt : (p - 1) / q < p - 1 :=
      Nat.div_lt_self hpos (by have := hq.two_le; omega)
    omega
  · intro hd
    have hpow : a ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha
    exact orderOf_eq_of_pow_and_pow_div_prime hpos hpow hd

/-- Failure witness: if `a ≠ 0` is not a primitive root mod `p`, some prime
`q ∣ p - 1` has `a ^ ((p-1)/q) = 1`. -/
theorem not_primitiveRoot_witness {p : ℕ} (hp : p.Prime) {a : ZMod p} (ha : a ≠ 0)
    (h : orderOf a ≠ p - 1) :
    ∃ q : ℕ, q.Prime ∧ q ∣ p - 1 ∧ a ^ ((p - 1) / q) = 1 := by
  by_contra hcon
  apply h
  apply (primitiveRoot_test hp ha).mpr
  intro q hq hqdvd hpow
  exact hcon ⟨q, hq, hqdvd, hpow⟩

/-! ## §2. Legendre symbols at `p ≡ 197 (mod 240)` -/

/-- For `p ≡ 197 (mod 240)` prime, 2, 3 and 5 are all quadratic nonresidues
mod `p`. Indeed `p ≡ 5 (mod 8)` gives `(2/p) = -1`; `p ≡ 1 (mod 4)` gives
`(3/p) = (p/3)` and `(5/p) = (p/5)` by quadratic reciprocity, and
`p ≡ 2 (mod 3)`, `p ≡ 2 (mod 5)` with 2 a non-square mod 3 and mod 5 give
the other two. -/
theorem legendre_two_three_five_neg {p : ℕ} [Fact p.Prime] (hp : p.Prime) (h : p % 240 = 197) :
    legendreSym p 2 = -1 ∧ legendreSym p 3 = -1 ∧ legendreSym p 5 = -1 := by
  have hp2 : p ≠ 2 := by omega
  have hpmod8 : p % 8 = 5 := by omega
  have hpmod4 : p % 4 = 1 := by omega
  have hpmod3 : p % 3 = 2 := by omega
  have hpmod5 : p % 5 = 2 := by omega
  have hnsq2mod3 : ¬ IsSquare (2 : ZMod 3) := by decide
  have hnsq2mod5 : ¬ IsSquare (2 : ZMod 5) := by decide
  have hp3 : (p : ZMod 3) = 2 := by
    rw [← ZMod.natCast_mod p 3, hpmod3, Nat.cast_ofNat]
  have hp5 : (p : ZMod 5) = 2 := by
    rw [← ZMod.natCast_mod p 5, hpmod5, Nat.cast_ofNat]
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  haveI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  refine ⟨?_, ?_, ?_⟩
  · apply legendreSym.eq_neg_one_iff' (p := p) |>.mpr
    have h2cast : ((2 : ℕ) : ZMod p) = 2 := by norm_num
    rw [h2cast, ZMod.exists_sq_eq_two_iff (p := p) hp2]
    omega
  · apply legendreSym.eq_neg_one_iff' (p := p) |>.mpr
    rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := p) (q := 3) hpmod4
      (by norm_num), hp3]
    exact hnsq2mod3
  · apply legendreSym.eq_neg_one_iff' (p := p) |>.mpr
    rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := p) (q := 5) hpmod4
      (by norm_num), hp5]
    exact hnsq2mod5

/-! ## §3. Order classification for `(p-1)/4 = q₁q₂` -/

/-- Divisors of `4`: only `1, 2, 4`. -/
theorem dvd_four {d : ℕ} (h : d ∣ 4) : d = 1 ∨ d = 2 ∨ d = 4 := by
  have hle : d ≤ 4 := Nat.le_of_dvd (by norm_num) h
  interval_cases d <;> omega

/-- Divisors of `4 * q` for `q` prime. -/
theorem dvd_four_mul_prime {q : ℕ} (hq : q.Prime) {d : ℕ} (h : d ∣ 4 * q) :
    d = 1 ∨ d = 2 ∨ d = 4 ∨ d = q ∨ d = 2 * q ∨ d = 4 * q := by
  by_cases hqd : q ∣ d
  · obtain ⟨e, he⟩ := hqd
    have he4 : e ∣ 4 := by
      have h' : q * e ∣ 4 * q := he ▸ h
      rw [mul_comm (4 : ℕ) q] at h'
      exact (mul_dvd_mul_iff_left hq.ne_zero).mp h'
    rcases dvd_four he4 with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [he, mul_one]))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [he]; ring)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [he]; ring)))))
  · have hcop : Nat.Coprime d q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqd).symm
    have hd4 : d ∣ 4 := hcop.dvd_of_dvd_mul_right h
    rcases dvd_four hd4 with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))

/-- The order classification at the heart of Heath-Brown's argument: if
`(p-1)/4 = q₁q₂` with `q₁, q₂` prime and `a` is a quadratic nonresidue
mod `p`, then `orderOf a ∈ {4, 4q₁, 4q₂, 4q₁q₂}`. Indeed `orderOf a ∣ 4q₁q₂`
but `orderOf a ∤ 2q₁q₂` (the non-square condition), and the divisor analysis
above leaves exactly these four possibilities. -/
theorem orderOf_mem_four_mul {p : ℕ} (hp : p.Prime) {a : ZMod p} (ha : a ≠ 0)
    (hnsq : a ^ ((p - 1) / 2) ≠ 1) {q₁ q₂ : ℕ} (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (h : p - 1 = 4 * q₁ * q₂) :
    orderOf a = 4 ∨ orderOf a = 4 * q₁ ∨ orderOf a = 4 * q₂ ∨
      orderOf a = 4 * q₁ * q₂ := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hpow : a ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha
  have hdvd : orderOf a ∣ 4 * q₁ * q₂ := h ▸ orderOf_dvd_of_pow_eq_one hpow
  have h2 : (p - 1) / 2 = 2 * q₁ * q₂ := by
    rw [h, show 4 * q₁ * q₂ = 2 * (2 * q₁ * q₂) by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have hndvd : ¬ orderOf a ∣ 2 * q₁ * q₂ := by
    rw [← h2, orderOf_dvd_iff_pow_eq_one]
    exact hnsq
  -- Auxiliary divisibility facts: when `4` (resp. `4q₁`, `4q₂`) divides
  -- `2q₁q₂`, the corresponding prime factor must be `2`.
  have h4dvd : (4 : ℕ) ∣ 2 * q₁ * q₂ ↔ q₁ = 2 ∨ q₂ = 2 := by
    constructor
    · intro hd
      obtain ⟨k, hk⟩ := hd
      have h2dvd : (2 : ℕ) ∣ q₁ * q₂ := ⟨k, by linarith [hk]⟩
      rcases Nat.prime_two.dvd_mul.mp h2dvd with h1 | h1
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq₁).mp h1).symm
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq₂).mp h1).symm
    · rintro (rfl | rfl)
      · exact ⟨q₂, by ring⟩
      · exact ⟨q₁, by ring⟩
  have h4q₁dvd : (4 * q₁ : ℕ) ∣ 2 * q₁ * q₂ ↔ q₂ = 2 := by
    constructor
    · intro hd
      obtain ⟨k, hk⟩ := hd
      have h2dvd : (2 : ℕ) ∣ q₂ := by
        have hq₁pos : 0 < q₁ := hq₁.pos
        have hmul : q₁ * (2 * q₂) = q₁ * (4 * k) := by
          calc q₁ * (2 * q₂) = 2 * q₁ * q₂ := by ring
            _ = 4 * q₁ * k := hk
            _ = q₁ * (4 * k) := by ring
        have heq := Nat.eq_of_mul_eq_mul_left hq₁pos hmul
        use k
        omega
      exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq₂).mp h2dvd).symm
    · rintro rfl
      exact ⟨1, by ring⟩
  have h4q₂dvd : (4 * q₂ : ℕ) ∣ 2 * q₁ * q₂ ↔ q₁ = 2 := by
    constructor
    · intro hd
      obtain ⟨k, hk⟩ := hd
      have h2dvd : (2 : ℕ) ∣ q₁ := by
        have hq₂pos : 0 < q₂ := hq₂.pos
        have hmul : q₂ * (2 * q₁) = q₂ * (4 * k) := by
          calc q₂ * (2 * q₁) = 2 * q₁ * q₂ := by ring
            _ = 4 * q₂ * k := hk
            _ = q₂ * (4 * k) := by ring
        have heq := Nat.eq_of_mul_eq_mul_left hq₂pos hmul
        use k
        omega
      exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq₁).mp h2dvd).symm
    · rintro rfl
      exact ⟨1, by ring⟩
  by_cases hq₂d : q₂ ∣ orderOf a
  · obtain ⟨e, he⟩ := hq₂d
    have he4q₁ : e ∣ 4 * q₁ := by
      have h' : q₂ * e ∣ 4 * q₁ * q₂ := he ▸ hdvd
      rw [mul_comm q₂ e] at h'
      exact (mul_dvd_mul_iff_right hq₂.ne_zero).mp h'
    rcases dvd_four_mul_prime hq₁ he4q₁ with rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso; apply hndvd; rw [he]; exact ⟨2 * q₁, by ring⟩
    · exfalso; apply hndvd; rw [he]; exact ⟨q₁, by ring⟩
    · by_cases hq₁2 : q₁ = 2
      · exfalso; apply hndvd
        have hdvd4 : (4 * q₂ : ℕ) ∣ 2 * q₁ * q₂ := h4q₂dvd.mpr hq₁2
        rw [he, mul_comm q₂ 4]; exact hdvd4
      · exact Or.inr (Or.inr (Or.inl (by rw [he]; ring)))
    · exfalso; apply hndvd; rw [he]; exact ⟨2, by ring⟩
    · exfalso; apply hndvd; rw [he]; exact ⟨1, by ring⟩
    · exact Or.inr (Or.inr (Or.inr (by rw [he]; ring)))
  · have hcop : Nat.Coprime (orderOf a) q₂ :=
      ((Nat.Prime.coprime_iff_not_dvd hq₂).mpr hq₂d).symm
    have hd4q₁ : orderOf a ∣ 4 * q₁ :=
      hcop.dvd_of_dvd_mul_right hdvd
    rcases dvd_four_mul_prime hq₁ hd4q₁ with h1 | h2 | h3 | h4 | h5 | h6
    · exfalso; apply hndvd; rw [h1]; exact one_dvd _
    · exfalso; apply hndvd; rw [h2]; exact ⟨q₁ * q₂, by ring⟩
    · by_cases hq12 : q₁ = 2 ∨ q₂ = 2
      · exfalso; apply hndvd; rw [h3]; exact h4dvd.mpr hq12
      · exact Or.inl (by rw [h3])
    · exfalso; apply hndvd; rw [h4]; exact ⟨2 * q₂, by ring⟩
    · exfalso; apply hndvd; rw [h5]; exact ⟨q₂, by ring⟩
    · by_cases hq₂2 : q₂ = 2
      · exfalso; apply hndvd; rw [h6]; exact h4q₁dvd.mpr hq₂2
      · exact Or.inr (Or.inl (by rw [h6]))

/-- For `p > 13` prime, none of 2, 3, 5 has order 4 mod `p`: if
`(a : ZMod p)^4 = 1` then `p ∣ a^4 - 1 ∈ {15, 80, 624}`, whose prime
divisors are all `≤ 13`. Together with `orderOf_mem_four_mul` this says
that for `p ∈ S₂`, `p > 13`, each of 2, 3, 5 is either a primitive root or
has order `4q₁` or `4q₂`. -/
theorem pow_four_ne_one_of_prime_gt {p : ℕ} (hp : p.Prime) (hp13 : 13 < p)
    {a : ℕ} (ha : a = 2 ∨ a = 3 ∨ a = 5) : (a : ZMod p) ^ 4 ≠ 1 := by
  intro h
  have h1le : 1 ≤ a ^ 4 := by rcases ha with rfl | rfl | rfl <;> norm_num
  have hcast : ((a ^ 4 : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    rw [Nat.cast_pow, Nat.cast_one]
    exact h
  have hmodeq : a ^ 4 ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
  have hdvd : p ∣ a ^ 4 - 1 :=
    (Nat.modEq_iff_dvd' h1le).mp hmodeq.symm
  rcases ha with rfl | rfl | rfl
  · have h15 : p ∣ 15 := by norm_num at hdvd ⊢; exact hdvd
    have h35 : p ∣ 3 * 5 := h15
    rcases (Nat.Prime.dvd_mul hp).mp h35 with h3 | h5
    · have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3
      omega
    · have hp5 : p = 5 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp h5
      omega
  · have h80 : p ∣ 80 := by norm_num at hdvd ⊢; exact hdvd
    have h165 : p ∣ 16 * 5 := h80
    rcases (Nat.Prime.dvd_mul hp).mp h165 with h16 | h5
    · have h2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ (2 : ℕ) ^ 4 from h16)
      have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
      omega
    · have hp5 : p = 5 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp h5
      omega
  · have h624 : p ∣ 624 := by norm_num at hdvd ⊢; exact hdvd
    have h1639 : p ∣ 16 * 39 := h624
    rcases (Nat.Prime.dvd_mul hp).mp h1639 with h16 | h39
    · have h2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ (2 : ℕ) ^ 4 from h16)
      have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
      omega
    · have h313 : p ∣ 3 * 13 := h39
      rcases (Nat.Prime.dvd_mul hp).mp h313 with h3 | h13
      · have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3
        omega
      · have hp13' : p = 13 :=
          (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13)).mp h13
        omega

/-! ## §4. The counting assembly -/

/-- `n` is prime or a product of two primes `q₁ ≤ q₂` with `q₁ ≥ n^α`:
the `P₂(α)` condition of Gupta–Murty / Heath-Brown (1986). The paper's
`P₂(α, δ)` has a second parameter `δ` controlling the upper range of the
large factor; it enters only the proof of the bad-case bounds, so it is
absorbed into `heathBrownInputs` below. -/
def IsP2 (α : ℝ) (n : ℕ) : Prop :=
  n.Prime ∨ ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ ≤ q₂ ∧ q₁ * q₂ = n ∧
    (n : ℝ) ^ α ≤ (q₁ : ℝ)

/-- The sieve set: primes `p ≤ n` with `p ≡ 197 (mod 240)` and `(p-1)/4`
a `P₂(α)` number. -/
def sieveSet (α : ℝ) (n : ℕ) : Set ℕ :=
  {p | p.Prime ∧ p % 240 = 197 ∧ IsP2 α ((p - 1) / 4) ∧ p ≤ n}

/-- The bad primes of the sieve set: those where none of 2, 3, 5 is a
primitive root. -/
def badSet (α : ℝ) (n : ℕ) : Set ℕ :=
  {p ∈ sieveSet α n | ∀ a ∈ ({2, 3, 5} : Finset ℕ), orderOf (a : ZMod p) ≠ p - 1}

/-- The good primes: sieve primes with at least one of 2, 3, 5 primitive. -/
def goodSet (α : ℝ) (n : ℕ) : Set ℕ := sieveSet α n \ badSet α n

theorem sieveSet_finite (α : ℝ) (n : ℕ) : (sieveSet α n).Finite :=
  (Finset.finite_toSet (Finset.Icc 2 n)).subset
    (by intro p hp; exact Finset.mem_Icc.mpr ⟨hp.1.two_le, hp.2.2.2⟩)

theorem badSet_finite (α : ℝ) (n : ℕ) : (badSet α n).Finite :=
  (sieveSet_finite α n).subset (by intro p hp; exact hp.1)

theorem goodSet_finite (α : ℝ) (n : ℕ) : (goodSet α n).Finite :=
  (sieveSet_finite α n).subset Set.sdiff_subset

theorem badSet_subset_sieve (α : ℝ) (n : ℕ) : badSet α n ⊆ sieveSet α n :=
  fun _ hp => hp.1

/-- The two analytic inputs of Heath-Brown (1986), packaged as one
hypothesis:

* (sieve) the sieve set is large: `#S₂(n) ≥ c · n / log²n` eventually;
* (bad) the bad primes are sparse: `bad(n) = o(n / log²n)`.

The sieve bound is the Chen-type linear sieve + Bombieri–Vinogradov
(Gupta–Murty, improved by Heath-Brown). The bad-case bound is the
`O(x^{1-2δ}/log²x)` + `O(x^{4(1-α)/3}/log²x)` character-sum / Chebotarev
estimate, whose *algebraic* input is exactly §2–§3 above (the Legendre
symbols and the order classification); the analytic estimate itself is
not in Mathlib. The parameter regime `1/4 < α < 1/2` is the paper's: it
makes the `4q₂` bound `o(x/log²x)` (needs `α > 1/4`) while keeping the
sieve lemma true. -/
def heathBrownInputs (α : ℝ) : Prop :=
  (∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
    c * (n : ℝ) / (Real.log n) ^ 2 ≤ ((sieveSet α n).ncard : ℝ))
  ∧ (fun n : ℕ => ((badSet α n).ncard : ℝ)) =o[Filter.atTop]
      (fun n : ℕ => (n : ℝ) / (Real.log n) ^ 2)

/-- `x / log²x → ∞` on the reals: `log x = o(x^{1/4})`, so eventually
`(log x)² ≤ √x` and `x / log²x ≥ √x`. -/
theorem tendsto_div_log_sq_real :
    Filter.Tendsto (fun x : ℝ => x / (Real.log x) ^ 2) Filter.atTop Filter.atTop := by
  have h1 : (Real.log : ℝ → ℝ) =o[Filter.atTop] fun x => x ^ (1 / 4 : ℝ) :=
    isLittleO_log_rpow_atTop (by norm_num)
  have hev : ∀ᶠ x : ℝ in Filter.atTop, Real.log x ≤ x ^ (1 / 4 : ℝ) := by
    have h := (Asymptotics.isLittleO_iff.mp h1) (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [h, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hrpow : 0 ≤ x ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
    rw [Real.norm_of_nonneg hlog, Real.norm_of_nonneg hrpow, one_mul] at hx
    exact hx
  have hsqrt : Filter.Tendsto (fun x : ℝ => x ^ (1 / 2 : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop (by norm_num)
  apply Filter.tendsto_atTop_mono' Filter.atTop _ hsqrt
  filter_upwards [hev, Filter.eventually_ge_atTop (2 : ℝ)] with x hx hx2
  have hx0 : (0 : ℝ) < x := by linarith
  have hlogpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog2 : (Real.log x) ^ 2 ≤ x ^ (1 / 2 : ℝ) := by
    have hsq : (x ^ (1 / 4 : ℝ)) ^ 2 = x ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (show (0 : ℝ) ≤ x by linarith)]
      congr 1
      norm_num
    rw [← hsq]
    apply pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hx 2
  rw [le_div_iff₀ (pow_pos hlogpos 2)]
  calc x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2
      ≤ x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hlog2 (Real.rpow_nonneg hx0.le _)
    _ = x := by
        rw [← Real.rpow_add hx0, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
          Real.rpow_one]

/-- The same, sampled at naturals. -/
theorem tendsto_div_log_sq_nat :
    Filter.Tendsto (fun n : ℕ => (n : ℝ) / (Real.log n) ^ 2) Filter.atTop Filter.atTop :=
  tendsto_div_log_sq_real.comp tendsto_natCast_atTop_atTop

/-- The counting assembly: Heath-Brown's two analytic inputs imply the
`two_three_five_primitive_root` variant, with the exact
formal-conjectures statement as the conclusion. The parameter bounds
`1/4 < α < 1/2` are not used in the assembly itself — they are the regime
in which the inputs are true (see `heathBrownInputs`). -/
theorem two_three_five_primitive_root_of_heathBrownInputs {α : ℝ}
    (hα : 1 / 4 < α) (hα2 : α < 1 / 2) (h : heathBrownInputs α) :
    Set.Infinite {p : ℕ | p.Prime ∧ (orderOf (2 : ZMod p) = p - 1 ∨
      orderOf (3 : ZMod p) = p - 1 ∨ orderOf (5 : ZMod p) = p - 1)} := by
  set T : Set ℕ := {p : ℕ | p.Prime ∧ (orderOf (2 : ZMod p) = p - 1 ∨
    orderOf (3 : ZMod p) = p - 1 ∨ orderOf (5 : ZMod p) = p - 1)} with hTdef
  obtain ⟨⟨c, hc0, hsieve⟩, hbad⟩ := h
  -- The bad count is eventually at most `(c/2) · n / log²n`.
  have hbad_ev : ∀ᶠ n : ℕ in Filter.atTop,
      ((badSet α n).ncard : ℝ) ≤ (c / 2) * ((n : ℝ) / (Real.log n) ^ 2) := by
    have hε := (Asymptotics.isLittleO_iff.mp hbad) (show (0 : ℝ) < c / 2 by linarith)
    filter_upwards [hε, Filter.eventually_ge_atTop (2 : ℕ)] with n hn hn2
    have hnn : (0 : ℝ) ≤ (n : ℝ) / (Real.log n) ^ 2 :=
      div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hnn] at hn
    exact hn
  -- So the good count is eventually at least `(c/2) · n / log²n`.
  have hgood_ev : ∀ᶠ n : ℕ in Filter.atTop,
      (c / 2) * ((n : ℝ) / (Real.log n) ^ 2) ≤ ((goodSet α n).ncard : ℝ) := by
    filter_upwards [hsieve, hbad_ev, Filter.eventually_ge_atTop (2 : ℕ)] with n hs hb hn2
    have hunion : sieveSet α n ⊆ goodSet α n ∪ badSet α n := by
      intro p hp
      by_cases hpb : p ∈ badSet α n
      · exact Or.inr hpb
      · exact Or.inl ⟨hp, hpb⟩
    have hle2 : ((sieveSet α n).ncard : ℝ)
        ≤ ((goodSet α n).ncard : ℝ) + ((badSet α n).ncard : ℝ) := by
      have h2 : (sieveSet α n).ncard ≤ (goodSet α n).ncard + (badSet α n).ncard :=
        le_trans (Set.ncard_le_ncard hunion
          ((goodSet_finite α n).union (badSet_finite α n)))
          (Set.ncard_union_le _ _)
      exact_mod_cast h2
    have hs2 : c * (n : ℝ) / (Real.log n) ^ 2
        = 2 * ((c / 2) * ((n : ℝ) / (Real.log n) ^ 2)) := by ring
    rw [hs2] at hs
    linarith
  -- Every good prime lies in the target set.
  have hsub : ∀ n : ℕ, goodSet α n ⊆ T := by
    intro n p hp
    simp only [goodSet, Set.mem_sdiff] at hp
    obtain ⟨hpS, hpB⟩ := hp
    have hQ : ¬ ∀ a ∈ ({2, 3, 5} : Finset ℕ), orderOf (a : ZMod p) ≠ p - 1 := by
      intro hQ
      exact hpB ⟨hpS, hQ⟩
    obtain ⟨a, ha, haord⟩ : ∃ a ∈ ({2, 3, 5} : Finset ℕ), orderOf (a : ZMod p) = p - 1 := by
      by_contra hcon
      apply hQ
      intro a ha hne
      exact hcon ⟨a, ha, hne⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨hpS.1, Or.inl haord⟩
    · exact ⟨hpS.1, Or.inr (Or.inl haord)⟩
    · exact ⟨hpS.1, Or.inr (Or.inr haord)⟩
  -- Suppose the target set is finite; the good count is bounded by its size.
  by_contra hfin
  rw [Set.not_infinite] at hfin
  have hbig : ∀ᶠ n : ℕ in Filter.atTop,
      (T.ncard : ℝ) + 1 ≤ (c / 2) * ((n : ℝ) / (Real.log n) ^ 2) := by
    have h := tendsto_div_log_sq_nat.eventually
      (Filter.eventually_ge_atTop (2 * ((T.ncard : ℝ) + 1) / c))
    filter_upwards [h] with n hn
    have hc2 : (0 : ℝ) < c / 2 := by linarith
    have hcalc : (c / 2) * (2 * ((T.ncard : ℝ) + 1) / c) = (T.ncard : ℝ) + 1 := by
      have hc0' : (c : ℝ) ≠ 0 := ne_of_gt hc0
      field_simp
    calc (T.ncard : ℝ) + 1 = (c / 2) * (2 * ((T.ncard : ℝ) + 1) / c) := hcalc.symm
      _ ≤ (c / 2) * ((n : ℝ) / (Real.log n) ^ 2) :=
          mul_le_mul_of_nonneg_left hn hc2.le
  obtain ⟨n, hng, hnb⟩ := (hgood_ev.and hbig).exists
  have hleN : (goodSet α n).ncard ≤ T.ncard := Set.ncard_le_ncard (hsub n) hfin
  have hleN' : ((goodSet α n).ncard : ℝ) ≤ (T.ncard : ℝ) := by exact_mod_cast hleN
  linarith

end Erdos985
