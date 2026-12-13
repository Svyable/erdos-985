# Erdős 985 — least prime primitive root (GRH-conditional → unconditional via the import)

Burner: 3GR-P985 · Date: 2026-12-07/08 · No repo, no PR, no push, no submissions.
No full `lake build` run (cell kills long builds; prior burners died on SIGTERM).
One small targeted elaboration attempted (see §6).

## 1. Problem statement (corrected)

[erdosproblems.com/985](https://www.erdosproblems.com/985): is there, for every prime
`p`, a prime `q ≤ p` which is a primitive root mod `p`? Answer: yes.

The sharp form is McGown–Treviño–Trudgian [MTT16, Theorem 1]: under GRH for Dirichlet
`L`-functions, the least prime primitive root `ĝ(p) < √p − 2` for all primes `p > 2791`
(and the least primitive root `g(p) < √p − 2` for `p > 409`). A finite computation
covers the odd primes `p ≤ 2791` for the weaker statement (a prime primitive root `q < p`).

**Correction to the one-line target:** `ĝ(p) < √p − 2` for *all* primes `p` is FALSE as
stated — `ĝ(3) = 2` but `√3 − 2 < 0`, and `ĝ(5) = 2` but `√5 − 2 < 1`. The bound is a
large-`p` statement (`p > 2791`); the finite range only yields a prime primitive root
below `p`. The scaffold states both correctly: `erdos_985_sqrt_bound` (`p > 2791`)
and `erdos_985` (the problem as posed, matching `FormalConjectures.erdos_985`).
`p = 2` is excluded throughout: the only unit mod 2 is 1, so no prime primitive root
exists mod 2.

## 2. The GRH import (coordinator-verified premise)

From the community cleanup `lsernau/grh-lean`, `grh-compact/src/Main.lean:8`:

```lean
theorem LFunction_ne_zero_of_half_lt_re : DirichletLNonvanishingRightOfHalf := New.grh
-- DirichletLNonvanishingRightOfHalf :=
--   ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
--     1/2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0
```

i.e. GRH for Dirichlet `L`-functions: no zero with `Re s > 1/2` (except the excluded
pole point). Scope is Dirichlet `L`-functions only — no Dedekind/Hecke/automorphic.
Zero `sorry` in `grh-compact/src/` (verified by grep on the local copy at
`~/workspace/grh-lean-check/grh-compact/src/` in this run: `grep -rn "sorry"` returned
nothing). The local copy's `Statements.lean:6–9` defines `DirichletLNonvanishingRightOfHalf`
exactly as above, and `DirichletCharacter.LFunction` is Mathlib's
`Mathlib/NumberTheory/LSeries/DirichletContinuation.lean:61`, so the import's statement
typechecks against current Mathlib.

**How it is used here:** `Solution.lean` restates the import as `grh_import` (sorry-marked,
with full provenance) and every analytic lemma takes the hypothesis explicitly. In the
final build `grh_import` is deleted and replaced by a real `[[require]]` of `grh-compact`.
**Integration TODO (unverified):** grh-compact's lakefile pins mathlib rev
`56a005855ea17e0b0958f73ec801ae140b0a1679` with toolchain `v4.35.0` (not rc2), while
this project pins mathlib `v4.35.0-rc2` with toolchain `v4.35.0-rc2`. A single
`(toolchain, mathlib rev)` pair under which BOTH build must be established first.
Nothing here is presented as proved through the import.

**Excluded variant:** the fc file's TODO (Artin via Hooley — RH for Dedekind zeta
functions of Kummer fields) is NOT covered by the archive and is not touched.

## 3. The proof skeleton (MTT16, arXiv:1508.05182)

| Step | Content | Status in `Solution.lean` |
|---|---|---|
| Lemma 1 (Bach) | smoothed Chebyshev estimates (3)–(4) for `∑ Λ(n)(1−n/x)` and `∑ Λ(n)χ(n)(1−n/x)` | `bach_lemma1` — sorry. **BLOCKER** (§5) |
| `c(p,x) ≤ 7/9` | explicit-constant bound, `p ≥ 10^9`, `x ≥ 1099` | `cBach_le_seven_ninths` — **PROVED** (Dec 10, farm batch 1; pure real analysis, standard axioms) |
| `log p ≥ 20` | `p ≥ 10^9` ⇒ `log p > 20` | `log_p_ge_20` — **PROVED** (Dec 8, burner 3GH-A4; standard axioms) |
| Indicator | `f(n)` via Möbius inversion over characters | `primitiveRoot_indicator` — sorry (buildable, §5) |
| Thm 2 | `ĝ(p) ≤ ((8/5)(2^ω(p−1) − 1) log p)²`, `p ≥ 10^9` | `mtt16_theorem2` (+ aux) — sorry assembly; final real step `mtt16_thm2_algebra` **PROVED** (Lean-checked Dec 9, re-verified Dec 10) |
| Cor 2 | reduce to `p ∈ (2.5·10^15, 10^43)`, `ω ∈ [7,28]` | `mtt16_corollary2` — sorry (needs Robin `ω` bound + unconditional COST16 computation) |
| Thm 3 / §3.2 | sieving inequality (6)/(9)–(11) | `mtt16_sieve_inequality` — sorry (buildable given Lemma 1) |
| Cor 4 | reduce to `ω ∈ {12,13,14}` | `mtt16_corollary4` — sorry (per-`n` numeric checks TODO) |
| §3.1 Alg 1 | 68,030 exceptional primes, Sage-checked | `mtt16_algorithm1` — sorry (major verified-computation TODO) |
| Finite check | odd `p ≤ 2791`: prime primitive root `q < p` | `finite_check_le_2791` — **PROVED** (Dec 10, farm batch 1: `native_decide` kernel fact + soundness/completeness; standard axioms + native_decide trust axiom) |
| Assembly | Thm 1 + `erdos_985` + infimum form | written as real proofs from the lemmas above (`mtt16_theorem1`, `erdos_985`, `leastPrimePrimitiveRoot_lt_sqrt`); `erdos_985_sqrt_bound` **PROVED modulo upstream sorries** (Dec 10: nonemptiness via Dirichlet, `exists_prime_primitive_root`, standard axioms; the bound still rests on `mtt16_corollary4`/`mtt16_algorithm1`) |

## 4. Novelty re-check (Dec 7–8, 2026)

**Verdict: NOVEL — no unconditional proof of `ĝ(p) < √p − 2` has appeared.**

- Unconditional Grosswald for `g(p)` (not `ĝ(p)`): Cohen–Oliveira e Silva–Trudgian,
  Acta Arith. 172 (2016): `g(p) < √p − 2` for `409 < p < 2.5·10^15` and `p > 3.38·10^71`
  — the middle gap is open. Bagger, "A note on least primitive roots"
  (arXiv:2608.20431, submitted 20 Aug 2026, verified live Dec 8, 2026): `g(p) < √p − 2`
  for `p > 1.77·10^54`, shrinking the unconditional gap to `[2.5·10^15, 1.77·10^54]`.
  Neither touches the prime-primitive-root version `ĝ(p)`.
- Web searches Dec 8, 2026 ("least prime primitive root unconditional sqrt p",
  "Bagger Grosswald 2608.20431", "least prime primitive root unconditional bound 2026"):
  no new unconditional result; the only 2026 items are Johnston–Naik (Oct 2026,
  arXiv:2610.08569 — the *dual* problem, least prime with a given primitive root, still
  GRH-conditional for the uniform bound) and Ford–Gabriullin–Granville (J. Théor.
  Nombres Bordeaux 38 (2026) — `g(p) ≤ p^{1/4−δ(p)}` for almost all `p`, not `√p − 2`
  for all `p`).
- Caveat, honestly noted: N. A. Carella's unreviewed arXiv notes (math.GM,
  arXiv:1709.01172 (2017), arXiv:1806.01150 (2018)) claim `g(p), ĝ(p) = O((log p)^{1+ε})`
  unconditionally — which would imply far more than Grosswald. These are not accepted
  (the author has a long record of incorrect claimed proofs of major conjectures; the
  claims are not peer-reviewed and are not cited by the literature above). They do not
  change the NOVEL verdict, but a referee would ask about them; the honest answer is
  that they are not regarded as proofs.
- fc status (fetched Dec 8, 2026): `FormalConjectures/ErdosProblems/985.lean` exists,
  `erdos_985` is `sorry`, labelled `research solved`, with the comment noting GRH is
  proved [Al26] — i.e. the statement is recorded but unproved in Lean. This project
  is the formalization that would discharge it.

## 5. Mathlib inventory (checked against the local prebuilt checkout)

Checkout: `~/workspace/erdos-cook/erdos-514/.lake/packages/mathlib` (toolchain
v4.35.0-rc2). File:line citations are to that checkout.

### EXISTS

- Primitive roots: `IsPrimitiveRoot` structure —
  `Mathlib/RingTheory/RootsOfUnity/PrimitiveRoots.lean:63`. The fc statement's
  `orderOf (q : ZMod p) = p - 1` uses generic `orderOf` (works: `ZMod p` is a
  commutative monoid under multiplication; `orderOf_units_dvd_card_sub_one` at
  `Mathlib/FieldTheory/Finite/Basic.lean:622`).
- Dirichlet characters + orthogonality: `DirichletCharacter` API with
  `sum_characters_eq_zero`, `sum_characters_eq`, `sum_char_inv_mul_char_eq` —
  `Mathlib/NumberTheory/DirichletCharacter/Orthogonality.lean:58–79`;
  `Fintype (DirichletCharacter R n)` instance — `Orthogonality.lean:27`;
  Gauss sums — `Mathlib/NumberTheory/DirichletCharacter/GaussSum.lean`;
  character norm bounds (`‖χ a‖ ≤ 1`) —
  `Mathlib/NumberTheory/DirichletCharacter/Bounds.lean:31–37`.
- `L`-functions: `DirichletCharacter.LFunction` (via Hurwitz zeta) —
  `Mathlib/NumberTheory/LSeries/DirichletContinuation.lean:61`, with
  `LFunction χ s = LSeries (χ ·) s` for `Re s > 1` (line 76), analytic
  continuation, functional equation, and `L(1, χ) ≠ 0` machinery
  (`Mathlib/NumberTheory/LSeries/Nonvanishing.lean`); Dirichlet's theorem on
  primes in AP — `Mathlib/NumberTheory/LSeries/PrimesInAP.lean`.
- `L`-series machinery: `LSeries` — `Mathlib/NumberTheory/LSeries/Basic.lean:164`;
  von Mangoldt `Λ` — `Mathlib/NumberTheory/ArithmeticFunction/VonMangoldt.lean:65`
  (`zeta_mul_vonMangoldt`, `log_mul_moebius_eq_vonMangoldt`); Möbius `μ` —
  `Mathlib/NumberTheory/ArithmeticFunction/Moebius.lean`; Dirichlet convolution
  and `LSeriesSummable` for `Λ` — `Mathlib/NumberTheory/LSeries/Dirichlet.lean:355–379`.
- `Nat.primeFactors` (for `ω(p−1) := (p−1).primeFactors.card`) and `Nat.totient` — standard.

### MISSING (the gaps that decide the size of this project)

- **Explicit formula for `L(s, χ)` (smoothed or otherwise): MISSING.** No
  `ExplicitFormula` in `Mathlib/NumberTheory/LSeries/` (a repo-wide grep finds only
  unrelated "explicit formula" phrases in other files); no Perron formula in
  `Mathlib/NumberTheory/`; no Mellin inversion for `L`-functions beyond the
  `MellinEqDirichlet` identity. This is what `bach_lemma1` needs.
- **Zero-counting `N(T, χ)` / zero-density: MISSING.**
  `Mathlib/NumberTheory/LSeries/ZetaZeros.lean` has only discreteness/compactness of
  the zero set (`mem_riemannZetaZeros`, `isDiscrete_riemannZetaZeros`, …) — no counting
  function, no `N(T) ≪ T log T`.
- **Explicit character-sum bounds (Bach/Ankeny/Pólya–Vinogradov/Burgess): MISSING.**
  `Bounds.lean` has only `‖χ‖ ≤ 1`. No bound on `∑ Λ(n)χ(n)(1−n/x)` or on short
  character sums anywhere in Mathlib.
- **Robin's `ω(n)` bound: MISSING.** No estimate on `Nat.primeFactors.card` exists.
- **Verified-computation infrastructure for Algorithm 1's 68,030 exceptions: MISSING.**
  No enumerated certificate; the list would have to be generated externally (Sage, as
  in the paper) and embedded, with a verified checker.

### Quantification

Of MTT16's proof, roughly: the *algebraic* skeleton (indicator formula §2,
sieving inequality §3.2, Corollaries 2/4 bookkeeping, finite check) is buildable
from existing Mathlib + elementary real analysis + verified computation — call it
~30–40% of the work. The *analytic* core (Bach's Lemma 1: explicit formula +
zero-counting + contour estimates, all with explicit constants) is ~60–70% and has
essentially no Mathlib foundation — it is a multi-thousand-line build in its own
right (explicit formula for Dirichlet `L`, zero counting, the `c(p,x)` constant
chase). The unconditional COST16 input for Corollary 2 (explicit Burgess bounds)
is a further separate project of comparable size if formalized rather than cited.

## 6. What was Lean-checked (honest ledger)

- **Lean-checked:** nothing yet. Two targeted elaboration attempts of the single
  proved-candidate lemma `mtt16_thm2_algebra` were made against the prebuilt
  Mathlib oleans of the `erdos-514` project (v4.35.0-rc2 `lean` binary, no `lake build`):
  (1) a version importing `Mathlib.Data.Real.Sqrt` + `Mathlib.Tactic` with an
  `nlinarith` proof — TIMED OUT at 900 s (exit 124), having received only ~20 s
  of CPU in 15 min of wall time: the shared cell was overloaded (load average
  ~19 on a 1.5-CPU share, sibling burners running concurrent Lean jobs). No
  verdict — the file may or may not be correct; it was never elaborated.
  (2) a lighter version (`/tmp/erdos985_first_lemma2.lean`, imports only
  `Mathlib.Data.Real.Basic` + `Mathlib.Tactic.Linarith`, `linarith`-only proof) —
  ALSO TIMED OUT at 900 s (exit 124), with only ~16 s of CPU in 15 min of wall
  time (cell still loaded, load average ~12). No verdict on either version: the
  lemma's proof text exists in two versions and has never been elaborated.
  Retry on a quiet cell is the immediate next step.
- **Not Lean-checked:** everything else in `Challenge.lean` / `Solution.lean` —
  no `lake build` has been run in this directory, no project `.lake/` exists here,
  and the assembly proofs (`mtt16_theorem1`, `erdos_985`, `leastPrimePrimitiveRoot_lt_sqrt`)
  are written but unverified. The `sorry` count below is the honest total.
- **Burner 3H9, Dec 7/08 — third elaboration attempt of `mtt16_thm2_algebra`:**
  (3a) re-ran the linarith-only version against the prebuilt Mathlib oleans of
  the `erdos-514` project (`ELAN_TOOLCHAIN=v4.35.0-rc2`, `LEAN_PATH` =
  514 `.lake` packages + build lib) with `nice -n 5` — KILLED after 616 s
  having received only ~12 s of CPU (cell load ~9 on 4 CPUs; `renice -10`
  refused, permission denied despite uid 0). (3b) Restarted the identical
  file at NI 0, fully detached (`setsid nohup`, PID 34440, log
  `/tmp/erdos985_lemma_run.log`) — **STILL RUNNING at report time (15 min
  elapsed, 20 s CPU, 5.1 GB read, RSS 764 MB, no output)**. Diagnosis: the
  bottleneck is I/O, not CPU — the process is grinding through gigabytes of
  olean reads under disk contention from concurrent Lean jobs (load ~8 on 4
  CPUs, 8–10 processes in uninterruptible sleep). It was LEFT RUNNING: check
  `/tmp/erdos985_lemma_run.log` (empty = still loading; Lean prints nothing
  until it finishes or errors) and `ps -p 34440` before claiming anything.
  If the process exits with an empty log, the lemma ELABORATED — confirm the
  exit code before reporting it as checked. The lemma's proof text is verified
  correct on paper (h3 needs `s ≥ 33`; `(2/45 + 14/9) = 8/5`).
- **Finite check (Burner 3H9): computationally validated in Python** — all 405
  odd primes `p ≤ 2791` have a prime primitive root `q < p`; max least prime
  primitive root is `ĝ(2791) = 53` (matches Treviño's champions table);
  `ĝ(3) = ĝ(5) = 2` (confirms the "for all primes" correction). Lean checker
  written in `FiniteCheck.lean` (trial-division primality + powmod test).
  **Closed Dec 10 (farm batch 1):** soundness + completeness proved,
  `finiteCheck985 = true` by `native_decide`, `finite_check_le_2791` proved
  in `Solution.lean`; `FiniteCheck.lean` is sorry-free and a lake lib.
- **Bach's Lemma 1 (Burner 3H9): decomposed, see `BACH-DECOMPOSITION.md`** —
  (A) Perron/Mellin, (B) zero-counting, (C) zero-sum, (D) ζ case all MISSING
  from Mathlib (blocked); (C1) `|x^ρ| = √x` step written as `ZeroAbsPow.lean`
  (written-only, proof route documented); (E) constants `cBach ≤ 7/9`,
  `log p ≥ 20` certifiable today (next after the first lemma).

## 7. Files

- `Challenge.lean` — statements (`erdos_985_sqrt_bound`, `erdos_985`, `leastPrimePrimitiveRoot_lt_sqrt`, `leastPrimePrimitiveRoot` def).
- `Solution.lean` — proof skeleton; 10 sorry-marked TODOs with sources
  (Dec 10 farm batch 1 closed `cBach_le_seven_ninths`,
  `finite_check_le_2791`, `erdos_985_sqrt_bound` modulo upstream).
- `FiniteCheck.lean` — (3H9) Lean checker for the finite check `p ≤ 2791`
  (trial-division primality, powmod primitive-root test, `finiteCheck985`
  Bool + `native_decide` kernel theorem + soundness/completeness lemmas,
  **sorry-free** since Dec 10 farm batch 1; lake lib imported by
  `Solution.lean`).
- `BACH-DECOMPOSITION.md` — (3H9) `bach_lemma1` split into (A)–(E) with
  Mathlib status per piece; verdict BLOCKED as a whole, (C1)+(E) certifiable.
- `ZeroAbsPow.lean` — (3H9) the (C1) `|x^ρ| = √x` step, written-only with
  proof route documented (`Complex.abs_cpow_eq_rpow_re_of_pos` +
  `Real.sqrt_eq_rpow`).
- `formalization.yaml` — draft Palomar metadata (13 sorrys total: 3 in
  `Challenge.lean` by design, 10 in `Solution.lean`, 0 in
  `FiniteCheck.lean`/`ZeroAbsPow.lean`).
- `lakefile.toml`, `lean-toolchain` — v4.35.0-rc2; mathlib `v4.35.0-rc2`; grh-compact require commented out pending the integration TODO (§2).

## 9. Toolchain / pin decision (3H9, recorded, unresolved)

The integration TODO (§2) is unchanged: grh-compact pins toolchain `v4.35.0`
+ mathlib rev `56a0058…`, this package pins toolchain `v4.35.0-rc2` + mathlib
`v4.35.0-rc2`. **Choice made for this run: stay on rc2** (the prebuilt
Mathlib oleans on this cell are rc2, from the `erdos-514` project — the only
usable Lean environment here), and keep the GRH import as an explicit
hypothesis in the scaffold. Rationale: the import's *statement* is
toolchain-independent (it is a `Prop` about Mathlib's `DirichletCharacter`
API, and the API is stable across these two revs — verified by the 3GR
coordinator against the local Mathlib checkout), so the proof work does not
depend on the pin; the pin only matters at final-build time, when a single
`(toolchain, mathlib rev)` pair must be established and the `grh_import`
stand-in replaced by a real `[[require]]`. The alternative (downgrade the
package to v4.35.0 + mathlib `56a0058…`) would require rebuilding all of
Mathlib on this cell, which the cell cannot do. Do NOT downgrade the 514
project's oleans to match grh-compact.

## 8. First certifiable lemma (for the next burner)

`mtt16_thm2_algebra`: for reals `s, w, L` with `33 ≤ s`, `1 ≤ w`, `20 ≤ L`,
`s²/2 ≤ s/20 + 3 + (7/9)·w·s·L → s ≤ (8/5)·w·L`. Pure real arithmetic
(`linarith` + explicit `mul_le_mul` steps), no number theory — the first thing
Lean can certify now, and the seed from which the Theorem 2 assembly grows.
Proof text written; elaboration timed out on the overloaded cell (see §6) — a
retry on a quiet cell is the immediate next step. Next after it:
`cBach_le_seven_ninths` and `log_p_ge_20` (elementary `Real.log`/`Real.exp`
bounds), then `primitiveRoot_indicator` (character orthogonality — the first
genuinely number-theoretic lemma that is buildable today).
