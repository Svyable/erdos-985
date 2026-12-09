module

public import Mathlib

/-!
# Erdős Problem 985: shared definitions

The definitions shared by `Challenge.lean` (the problem statements) and
`Solution.lean` (the proofs). They live here — not in `Challenge.lean` —
because the Palomar layout requires `Solution.lean` NOT to import
`Challenge.lean`: the Solution's assembly theorems have the same names and
statements as their Challenge counterparts (see `Solution.lean`'s header and
`erdos-1218-palomar`'s `Solution.lean:8` for the pattern), and the
Comparator matches them by name across the two oleans. If `Solution.lean`
imported `Challenge.lean`, those same-named declarations would collide
("has already been declared"). So the shared definition lives in this
module, imported by both files (Dec 8, burner 3GH-985).
-/

@[expose] public section

namespace Erdos985

/-- The least prime primitive root modulo `p`, as an infimum over the (possibly
empty, for `p = 2`) set of prime primitive roots. `sInf ∅ = 0` by convention, so
this definition is total; the theorems using it are only claimed for odd `p`,
where the set is nonempty. (Moved verbatim from `Challenge.lean`, Dec 8,
burner 3GH-985; the fully-qualified name `Erdos985.leastPrimePrimitiveRoot`
is unchanged.) -/
noncomputable def leastPrimePrimitiveRoot (p : ℕ) : ℕ :=
  sInf {q | q.Prime ∧ orderOf (q : ZMod p) = p - 1}

end Erdos985
