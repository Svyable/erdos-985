# `primitiveRoot_indicator` — scoping note (farm burner, batch 1 re-dispatch, Dec 10, 2026)

Target: `Solution.lean`'s `primitiveRoot_indicator` (MTT16 §2 / Burgess 1962 §4):
the indicator of primitive roots mod `p` as a character sum,
`f(n) = φ(p−1)/(p−1) · (1 + Σ_{d∣p−1, d>1} μ(d)/φ(d) · Σ_{χ : orderOf χ = d} χ(n))`.

STATUS: not attempted in Lean this run (cell starvation: each elaboration run
takes 30+ min wall at ~2% CPU share; the full Solution.lean verification of the
three closes in this batch is the priority). This note pins the proof plan and
the exact Mathlib gaps so the next burner starts from a spec, not a search.

## What Mathlib HAS (verified by grep in mathlib rev 0653561, v4.35.0-rc2)

- `Mathlib/NumberTheory/DirichletCharacter/Orthogonality.lean`:
  - `DirichletCharacter.sum_characters_eq_zero` (line 58): `∑ χ, χ a = 0` for `a ≠ 1`.
  - `DirichletCharacter.sum_characters_eq` (line 68): `∑ χ, χ a = if a = 1 then φ(n) else 0`.
  - `DirichletCharacter.sum_char_inv_mul_char_eq` (line 79): the `χ a⁻¹ * χ b` form.
  - `DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity` (line 39):
    `Nat.card (DirichletCharacter R n) = n.totient`.
  - `Fintype (DirichletCharacter ℂ p)` instance (line 27).
- `ArithmeticFunction.moebius` (`Mathlib/NumberTheory/ArithmeticFunction/Moebius.lean`).
- Cyclic-group machinery: `ZMod.isCyclic_units_prime`, `IsCyclic.exists_generator`,
  `isCyclic_iff_exists_orderOf_eq_natCard` (see `research/lean-checks/TestNonempty.lean`
  usage, verified by grep).

## What Mathlib does NOT have (the actual work)

No "characters of a cyclic group of given order" API: no count of `χ` with
`orderOf χ = d`, no sum `∑_{χ^d = 1} χ(a)`, no Ramanujan-sum evaluation.
The proof must build the dual group of the cyclic `(ZMod p)ˣ` from scratch
(a fixed primitive character `χ₀` with `orderOf χ₀ = p − 1`; every character
is `χ₀^k`).

## Proof skeleton (classical; Burgess §4)

Let `G = (ZMod p)ˣ`, cyclic of order `m = p − 1`, `a ∈ G`, `t = log a`
(discrete log w.r.t. a fixed generator). `a` is primitive iff `gcd(t, m) = 1`.

1. **Power detection.** For `d ∣ m`: `∑_{χ : χ^d = 1} χ(a) = d` if `d ∣ t`
   (i.e. `a` is a `d`-th power in `G`), else `0`. Proof: the `χ` with
   `χ^d = 1` are the characters of the quotient `G / G^d` (cyclic of order `d`);
   apply `sum_characters_eq` to that quotient. Needs the dual-group
   identification of `χ^d = 1` characters with characters of `G/G^d`
   (not in Mathlib — build via `χ₀`).
2. **Möbius detection of generators.** `1_{gcd(t,m)=1} = ∑_{d ∣ gcd(t,m)} μ(d)`
   (`Nat.moebius` sum over divisors; Mathlib has `ArithmeticFunction.moebius`
   and divisor-sum API, but the `∑_{d ∣ n} μ(d) = [n = 1]` identity needs
   assembly: `ArithmeticFunction.moebius` + `Nat.divisors` + Möbius inversion
   over `Nat.divisorsAntidiagonal` or `Finset.sum_divisors`).
3. **Combine + regroup by exact order.**
   `1_{gen}(a) = ∑_{d∣m} μ(d)/d · ∑_{χ^d=1} χ(a)`
   `= ∑_{d∣m} μ(d)/d · ∑_{e∣d} S_e` where `S_e = ∑_{ord χ = e} χ(a)`
   `= ∑_{e∣m} S_e · ∑_{d : e∣d∣m} μ(d)/d`
   and the inner sum is `μ(e)/φ(e) · φ(m)/m` (prime-product computation:
   `∑_{k ∣ m/e, gcd(k,e)=1} μ(k)/k = ∏_{q ∣ m/e, q ∤ e} (1 − 1/q) =
   (φ(m)/m) / (φ(e)/e)`).
   The `e = 1` term is `S_1 = 1`, giving the `1 + ∑_{d>1}` shape of the
   stated formula (with `χ n` for `n : ℕ` coerced to `ZMod p`; note `χ n = 0`
   when `p ∣ n`, and the LHS is `0` then since `orderOf (n : ZMod p) = 1 ≠ p − 1`
   for `p > 2` — the `p ∣ n` case needs a one-line side check).
4. **Complex-number bookkeeping.** All sums are in `ℂ`; `μ(d)/φ(d)` are
   rational casts; `φ(p−1)/(p−1)` is a real cast. Division by `φ(d)` needs
   `φ(d) ≠ 0` for `d ∣ p − 1`, `d ≥ 1` (`Nat.totient_pos`).

## Size estimate

- Step 1 (dual group of cyclic `G`, power detection): ~150–250 lines, the
  hard part (character-group API does not exist).
- Step 2 (Möbius detection): ~50–80 lines.
- Step 3 (regrouping + prime-product identity): ~80–120 lines of divisor-sum
  manipulation.
- Step 4 (coercions, `p ∣ n` case): ~30 lines.
- Total ~300–450 lines. NOT a micro-close; a dedicated burner task on a
  quiet cell. Do not attempt inside a batch that also verifies Solution.lean.

## Downstream

`primitiveRoot_indicator` unblocks only the *assembly* of `mtt16_theorem2_aux`
and `mtt16_sieve_inequality`, both of which additionally need the sharp
`bach_lemma1` (analytic core, BLOCKED). So the indicator alone closes no
further sorry in the assembly chain — it is a standalone certified lemma
until Bach lands. Priority below the Bach/explicit-formula lane.
