import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/- Farm-985 test copy of the Dirichlet nonemptiness lemma for
`erdos_985_sqrt_bound` (Solution.lean): for odd `p` there is a prime
primitive root mod `p` (a generator of the cyclic `(ZMod p)ˣ` plus
Dirichlet's theorem on primes in arithmetic progression). -/

namespace Erdos985

theorem exists_prime_primitive_root_test (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ q, q.Prime ∧ orderOf (q : ZMod p) = p - 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime hp
  obtain ⟨g, hg⟩ :=
    (isCyclic_iff_exists_orderOf_eq_natCard (α := (ZMod p)ˣ)).mp inferInstance
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp] at hg
  obtain ⟨q, -, hqprime, hqeq⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (a := (g : ZMod p)) ⟨g, rfl⟩ p
  exact ⟨q, hqprime, by rw [hqeq, orderOf_units]; exact hg⟩

#print axioms exists_prime_primitive_root_test

end Erdos985
