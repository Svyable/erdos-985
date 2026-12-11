# Erdős 985 variant `two_three_five_primitive_root` — free-variant farm note

Branch: `research/farm-985-two-three-five` · File: `TwoThreeFive.lean` (standalone,
`import Mathlib` only; checked by direct `lean` with `LEAN_PATH` to the
erdos-514 Mathlib v4.35.0-rc2 oleans — not wired into `lakefile.toml`, since
`lake build` in this repo needs the ExplicitFormulaCore dep).

## Verdict: BLOCKED (analytic inputs) — algebraic core + counting assembly certified

## Statement match (byte-check, 2026-12-10)

Fetched `FormalConjectures/ErdosProblems/985.lean` live from
google-deepmind/formal-conjectures main. The variant statement:

```lean
theorem erdos_985.variants.two_three_five_primitive_root :
    Set.Infinite
      {p : ℕ | p.Prime ∧
      (orderOf (2 : ZMod p) = p - 1 ∨
       orderOf (3 : ZMod p) = p - 1 ∨
       orderOf (5 : ZMod p) = p - 1)} := by
  sorry
```

Category `research solved, AMS 11`; body `sorry` (2 sorries in the file);
no `formal_proof` link; no Palomar entry. The conclusion of
`two_three_five_primitive_root_of_heathBrownInputs` in `TwoThreeFive.lean`
matches this statement exactly after whitespace normalization (checked
mechanically, `/tmp/985-235` script).

## Literature correction

The fc `TODO` comment cites Hooley's GRH-conditional proof for a *single*
base (RH for Dedekind zeta functions of Kummer fields). This variant is
Heath-Brown's theorem and is **unconditional**:

- D. R. Heath-Brown, *Artin's conjecture for primitive roots*, Quart. J.
  Math. Oxford (2) 37 (1986), 27–38. DOI: 10.1093/qmath/37.1.27.
  If `q, r, s` are multiplicatively independent, none of
  `q, r, s, −3qr, −3qs, −3rs, qrs` a square, then at least one is a
  primitive root mod `p` for infinitely many `p`. Hence at most two prime
  bases can fail Artin, so at least one of 2, 3, 5 works.
- Exposition: Perucca, *On the introductory notes on Artin's conjecture*,
  §5, Theorem 5.1 / Corollary 5.2.

Argument: sieve set `S₂` = primes `p ≡ 197 (mod 240)` with `(p−1)/4`
prime or `q₁q₂` with `q₁ ≥ ((p−1)/4)^α`. Sieve lower bound
`#S₂(x) ≫ x/log²x` (Chen-type linear sieve + Bombieri–Vinogradov).
For `p ∈ S₂`, `(2/p) = (3/p) = (5/p) = −1`, so orders lie in
`{4, 4q₁, 4q₂, 4q₁q₂}`; order 4 only for `p ≤ 13`. Bad primes (no
primitive root among 2, 3, 5) number `O(x^{1−2δ}/log²x)` (order `4q₁`
case) + `O(x^{4(1−α)/3}/log²x)` (order `4q₂` case), both `o(x/log²x)`.

## Certified in `TwoThreeFive.lean` (zero sorry; see check log)

- §1 `primitiveRoot_test`, `not_primitiveRoot_witness` — prime-divisor test.
- §2 `legendre_two_three_five_neg` — `(2/p)=(3/p)=(5/p)=−1` for
  `p ≡ 197 (mod 240)`.
- §3 `dvd_four`, `dvd_four_mul_prime`, `orderOf_mem_four_mul`,
  `pow_four_ne_one_of_prime_gt` — order classification + exclusion of
  order 4 for `p > 13`.
- §4 `tendsto_div_log_sq_real`, `tendsto_div_log_sq_nat`,
  `two_three_five_primitive_root_of_heathBrownInputs` — the counting
  assembly: the exact fc statement follows from `heathBrownInputs α`.

## Exact blocker

`heathBrownInputs α` (in the file): the sieve lower bound
`#S₂(n) ≥ c·n/log²n` eventually, plus `bad(n) = o(n/log²n)`.
Missing from Mathlib: linear sieve, Bombieri–Vinogradov, Chebotarev
density, Brun–Titchmarsh. Discharging it is the whole remaining
mathematics. Notes for whoever attacks it:

- The `P₂(α)` shape in the file drops the paper's second parameter `δ`
  (upper range of the large factor); `δ` enters only the proof of the
  bad-case bounds, which is absorbed into `heathBrownInputs`. The exact
  parameter regime should be re-verified against Heath-Brown 1986 Lemma 1
  before discharging.
- The `1/4 < α < 1/2` bounds are hypotheses of the assembly theorem but
  unused in its proof (they constrain where the inputs are true, not how
  they are used).
- No `sorry`/`admit`/custom axioms anywhere in the file; `#print axioms`
  audit to be appended once the check lands.
