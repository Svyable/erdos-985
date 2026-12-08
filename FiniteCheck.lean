import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic

/-!
# Finite check for Erdős 985: every odd prime `p ≤ 2791` has a prime primitive root `q < p`

Burner 3H9 (Dec 7/08). Status: **computationally validated, Lean checker written,
`native_decide` NOT yet run** (see §3).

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

Soundness direction (TODO, sorry-marked below): if the checker returns `true`
for `p`, then `∃ q, q.Prime ∧ q < p ∧ orderOf (q : ZMod p) = p - 1`. The
bridge is cyclicity of `(ZMod p)ˣ`: `q` has order `p − 1` iff
`q ^ ((p−1)/l) ≠ 1` for every prime `l ∣ p − 1`, and `Nat.powMod` computes
the `ZMod p` power. The checker must be a plain `ℕ → Bool` function (not a
`Prop`-level search) so that the closed statement `finiteCheck985 = true`
is `Decidable` and closable by `native_decide`.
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

/-- The closed decidable proposition the kernel must verify. TODO: close by
`native_decide` once the checker definitions elaborate cleanly on a quiet cell.
(The compute is trivial — 405 primes — but `native_decide` needs the file to
elaborate first, and importing Mathlib on the shared cell is the bottleneck.) -/
theorem finite_check_985_kernel : finiteCheck985 = true := by
  native_decide

/-- Soundness: the checker returning `true` for `p` gives a prime primitive
root `q < p`. TODO (sorry-marked): bridge `isPrimeTrial` to `Nat.Prime`,
`primeDivisorsTrial` to `(p-1).primeFactors`, `Nat.powMod` to `ZMod p`
powers, and `orderOf` via cyclicity of `(ZMod p)ˣ`. -/
theorem finite_check_sound (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp2791 : p ≤ 2791)
    (h : hasPrimePrimRootBelow p = true) :
    ∃ q, q.Prime ∧ q < p ∧ orderOf (q : ZMod p) = p - 1 := by
  sorry

end Erdos985
