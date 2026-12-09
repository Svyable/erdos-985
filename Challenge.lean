module

public import Mathlib
public import Erdos985.Defs

/-!
# Erdős Problem 985: least prime primitive root

[erdosproblems.com/985](https://www.erdosproblems.com/985) asks whether, for every
prime `p`, there is a prime `q ≤ p` which is a primitive root modulo `p`.

The answer is yes. The sharp form is McGown–Treviño–Trudgian [MTT16, Theorem 1]:
under GRH for Dirichlet `L`-functions, the least prime primitive root `ĝ(p)` satisfies
`ĝ(p) < √p − 2` for all primes `p > 2791`. A finite computation covers the odd primes
`p ≤ 2791` for the weaker statement (a prime primitive root below `p`).

**Warning — the `√p − 2` bound does NOT hold for all primes.** For small `p` it is
false on its face: `ĝ(3) = 2` but `√3 − 2 < 0`, and `ĝ(5) = 2` but `√5 − 2 < 1`.
The bound is a large-`p` statement (`p > 2791`); the finite range only yields a prime
primitive root `q < p`. The headline theorem below is therefore stated with the
`2791 < p` hypothesis, and the problem-as-posed (`q < p`, matching
`FormalConjectures.erdos_985`) is the corollary combining it with the finite check.

References:
- [MTT16] McGown, K., Treviño, E. and Trudgian, T., *Resolving Grosswald's
  conjecture on GRH*. Funct. Approx. Comment. Math. 55 (2016), 215–225.
  [arXiv:1508.05182](https://arxiv.org/abs/1508.05182)
- [Al26] Alpöge, L., *Note on the Riemann Hypothesis* (2026) — the GRH for
  Dirichlet `L`-functions used by [MTT16] is proved (see `Solution.lean` for the
  exact import and its provenance).
-/

@[expose] public section

namespace Erdos985

-- NOTE (Dec 8, burner 3GH-985): `leastPrimePrimitiveRoot` used to be defined
-- here; it now lives in `Erdos985/Defs.lean` (same fully-qualified name),
-- because `Solution.lean` also needs it and must NOT import this file (see
-- `Solution.lean`'s import note).

/--
The sharp form: [MTT16, Theorem 1] (prime-primitive-root part). Under GRH for
Dirichlet `L`-functions — discharged in `Solution.lean` by the `grh-compact`
import — the least prime primitive root is `< √p − 2` for every prime `p > 2791`.
-/
-- FormalConjectures metadata (not a Lean attribute here): category
-- "research solved, question, AMS 11". (The `@[category …]` attribute is
-- defined only by FormalConjectures, not by Mathlib; it broke elaboration
-- under `import Mathlib` alone. Removed Dec 8, burner 3GH-985; the
-- statement below is unchanged.)
theorem erdos_985_sqrt_bound (p : ℕ) (hp_prime : p.Prime) (hp_large : 2791 < p) :
    ∃ q : ℕ, q.Prime ∧ (q : ℝ) < Real.sqrt p - 2 ∧ orderOf (q : ZMod p) = p - 1 := by
  sorry

/--
The problem as posed, matching `FormalConjectures.erdos_985` (verbatim statement
up to the namespace): for every odd prime `p` there is a prime primitive root
`q < p`. For `p > 2791` this follows from `erdos_985_sqrt_bound` since
`√p − 2 < p`; for odd `p ≤ 2791` it is the finite check.
-/
-- FormalConjectures metadata (not a Lean attribute here): category
-- "research solved, question, AMS 11". (Same removal as above, Dec 8,
-- burner 3GH-985; statement unchanged.)
theorem erdos_985 : ∀ᵉ (p : ℕ) (hp_prime : p.Prime) (hp_nontrivial : p ≠ 2),
    ∃ q, q.Prime ∧ q < p ∧ orderOf (q : ZMod p) = p - 1 := by
  sorry

/-- The infimum form of the sharp bound: `ĝ(p) < √p − 2` for `p > 2791`. -/
theorem leastPrimePrimitiveRoot_lt_sqrt (p : ℕ) (hp_prime : p.Prime)
    (hp_large : 2791 < p) :
    (leastPrimePrimitiveRoot p : ℝ) < Real.sqrt p - 2 := by
  sorry

-- TODO (excluded variant, do NOT touch): Artin conjectured that 2 is a primitive
-- root for infinitely many primes `p`, which Hooley proved assuming the Riemann
-- hypothesis for the Dedekind zeta functions of certain Kummer fields. That
-- hypothesis is NOT covered by the Dirichlet-`L` GRH import (see `Solution.lean`),
-- so the `erdos_985.variants.two_three_five_primitive_root` statement from
-- FormalConjectures is out of scope here.

end Erdos985
