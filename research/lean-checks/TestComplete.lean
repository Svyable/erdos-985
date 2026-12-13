import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic

/-- Farm-985 test copy of the completeness direction of the trial-division
test: primes pass it. Needed to extract `hasPrimePrimRootBelow p = true`
from the `native_decide` kernel fact `finiteCheck985 = true` (the kernel
fact gives `!isPrimeTrial p || hasPrimePrimRootBelow p = true`; completeness
rules out the first disjunct for prime `p`). -/

namespace Erdos985

/-- Trial-division primality test (correct for all `n`; used only for `n ≤ 2791`). -/
def isPrimeTrial : ℕ → Bool
  | 0 => false
  | 1 => false
  | n => (List.range' 2 (Nat.sqrt n - 1)).all (fun d => n % d != 0)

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
  show n % d != 0 = true
  have hne : n % d ≠ 0 := by
    intro hmod
    have hdvd : d ∣ n := (Nat.dvd_iff_mod_eq_zero).mpr hmod
    have hdne1 : d ≠ 1 := by omega
    have hdeq : d = n := (hn.dvd_iff_eq hdne1).mp hdvd
    have hsqrt2 : 2 ≤ Nat.sqrt n := by omega
    have hle : n ≤ Nat.sqrt n := by omega
    have hsq : n * n ≤ n := (Nat.le_sqrt).mp hle
    have hle1 : n ≤ 1 := by
      have h' : n * n ≤ n * 1 := by simpa using hsq
      exact Nat.le_of_mul_le_mul_left h' (by omega : 0 < n)
    omega
  simpa using hne

#print axioms isPrimeTrial_complete

end Erdos985
