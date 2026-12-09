# Erdős 985 micro-closes — attempt trace (burner 3GH-A4, Dec 8, 2026)

Goal: close the three cheapest sorries in `Svyable/erdos-985` so that Bach
Lemma 1 is the only remaining analytic gap. Bach Lemma 1 is NOT attempted
here (needs the explicit-formula core, 3CORE's lane).

Environment: `~/.elan/bin/lean`, toolchain `leanprover/lean4:v4.35.0-rc2`,
elaborated standalone against the prebuilt Mathlib oleans of
`~/workspace/erdos-cook/erdos-514/.lake` (same toolchain + mathlib rev as
erdos-985). No `lake build` in the 985 repo (no `.lake/` there; the cell
kills long builds — see README §6).

## SPEC (pinned before any Lean work)

### (a) `grh_import` (Solution.lean:74–75) — BLOCKED, task premise FALSE

Task premise: "`LFunction_ne_zero_of_half_lt_re` already proved two lines
above (Solution.lean:69–70, `:= New.grh`)". **False as written.**
Solution.lean:69–70 is *docstring prose* inside the `grh_import` doc comment
quoting the grh-compact source — there is NO such declaration in the 985
repo (grep confirms: the only occurrences of the identifier are in comments
and in `formalization.yaml`). There is nothing for `exact ...` to refer to,
so the one-liner cannot be done.

What DOES exist (verified firsthand):
- Local grh-compact checkout `~/workspace/grh-lean-check/grh-compact`,
  `src/Main.lean:8`: `theorem LFunction_ne_zero_of_half_lt_re :
  DirichletLNonvanishingRightOfHalf := New.grh`.
- Its `src/Statements.lean` definition of `DirichletLNonvanishingRightOfHalf`
  is **byte-identical** to 985's `Solution.lean:62–66` (same binders,
  same `1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → LFunction χ s ≠ 0`). The spec
  matches; only the *dependency* is missing.
- The real close is the `[[require]]` of grh-compact (the file's own
  docstring says so). It is blocked by the documented toolchain mismatch:
  grh-compact pins mathlib rev `56a005855ea17e0b0958f73ec801ae140b0a1679` +
  toolchain `v4.35.0`; erdos-985 pins mathlib `v4.35.0-rc2` + toolchain
  `v4.35.0-rc2` (see `lakefile.toml:21–30`). That is the follow-up, not a
  micro-close. `grh_import` keeps its sorry; nothing here is presented
  as proved.

### (b) `zero_abs_pow` (ZeroAbsPow.lean:30–32) — PORT of 3CORE C1

- 985 statement: `Complex.abs ((x : ℂ) ^ ρ) = Real.sqrt x`, `hx : 0 < x`,
  `hρ : ρ.re = 1 / 2`.
- 3CORE statement (`ExplicitFormulaCore/Basic.lean:68`, exit 0 per 3CORE):
  `‖(x : ℂ) ^ ρ‖ = Real.sqrt x`, same hypotheses.
- Exact difference: `Complex.abs` vs `‖·‖` (norm). NOT byte-identical.
  In Mathlib `Complex.abs z` is the norm (`Complex.abs_def`), so the
  statements are definitionally equal; the port is the 3CORE proof with
  one `Complex.abs_def` rewrite prepended, plus a provenance note.
- Proof (3CORE): `rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, hρ,
  Real.sqrt_eq_rpow]`.

### (c) `log_p_ge_20` (Solution.lean:116–117) — AUTOMATION

- Statement: `{p : ℝ} (hp : 10 ^ 9 ≤ p) : 20 ≤ Real.log p`.
- Route: `Real.le_log_iff_exp_le` turns it into `Real.exp 20 ≤ p`; then
  `Real.exp 20 = (Real.exp 1)^20 ≤ 2.7182818286^20 < 10^9 ≤ p`, using
  `Real.exp_nat_mul`, `Real.exp_one_lt_d9`, `pow_le_pow_left₀`, `norm_num`.
  (2.7182818286^20 ≈ 4.85·10^8 < 10^9.)

## ATTEMPTS

### Attempt 1 — (c) standalone (`/tmp/985-micro/TestC.lean`)

Ran `lean TestC.lean` (imports `Log.Basic` + `Mathlib.Tactic`) against the
514 oleans. Wall 7m47s, only ~4s user CPU — the shared cell starves Lean
(same pattern as README §6). FAILED, exit 1, three errors, all repair
signal (no import/load failure — the file elaborated):

1. `Real.exp_nat_mul` rewrite failed: `20 * 1` is an `OfNat` literal, not
   the `↑(n : ℕ)` cast the lemma's LHS needs. Fix: rewrite backwards
   (`← Real.exp_nat_mul`) then `congr 1; norm_num`.
2. `Real.exp_one_lt_d9` unknown with these imports — it lives in
   `Mathlib/Analysis/Complex/ExponentialBounds.lean:38` (verified by grep),
   not in `Log.Basic`. Fix: import that module.
3. `calc` relation mismatch: `=` then `≤` then `<` yields `<`, but the
   `have` claimed `≤`. Fix: final step stated as `≤` (proved by `norm_num`).

### Attempt 2 — (b) + (c) combined (`/tmp/985-micro/TestBC.lean`)

One file, both candidates. Wall 8m59s. Result: exactly ONE error —

- `TestBC.lean:9:4: error(lean.unknownIdentifier): Unknown constant
  'Complex.abs'`.

The (b) *statement* fails: `Complex.abs` does not resolve even under the
broad imports (`Log.Basic`, `ExponentialBounds`, `Pow.Complex`, `Sqrt`,
`Mathlib.Tactic`). The (c) theorem produced NO errors — its proof
elaborated (its exit-1 was entirely due to (b)'s error).

`Complex.abs` hunt (source grep over this Mathlib tree):
- No `def abs` / `abbrev abs` / `irreducible_def abs` in any `Complex`
  namespace; `Mathlib/Basic/Complex/Basic.lean` contains zero occurrences
  of "abs"; `Complex.abs_re_le_norm` etc. are `|z.re|` (real abs), not
  `Complex.abs`.
- Only three references to `Complex.abs` survive in the tree: doc comments
  in `Circle.lean:37` and `CompareExp.lean:18`, and an *unused*
  `local notation "|" x "|" => Complex.abs x` in `Isometry.lean:44`
  (the notation is never used in that file, so its RHS is never elaborated
  — consistent with the constant being removed in the norm migration while
  stale mentions survive). `Isometry.olean` exists, but that proves
  nothing about the constant since the notation is unused.
- Conclusion: `Complex.abs` is a REMOVED constant in this Mathlib rev.
  The 985 `zero_abs_pow` statement as written cannot elaborate, and the
  docstring's suggested `Complex.abs_cpow_eq_rpow_re_of_pos` also does not
  exist (only `Complex.norm_cpow_eq_rpow_re_of_pos`, `Pow/Real.lean:338`).
  The port therefore adopts 3CORE's `‖·‖` statement verbatim — a statement
  change, not just a proof port. Recorded as such in the PR.

### Attempt 3 — clean certification runs

- `TestB2.lean`: (b) in 3CORE's norm form, under EXACTLY ZeroAbsPow.lean's
  own imports (`Pow.Complex` + `Sqrt`), plus `#print axioms`. Wall 15m49s.
  FAILED, exit 1: `error(lean.unknownIdentifier): Unknown constant
  'Complex.norm_cpow_eq_rpow_re_of_pos'`. That lemma lives in
  `Mathlib/Analysis/SpecialFunctions/Pow/Real.lean:338`, which is NOT
  transitively imported by `Pow.Complex`. (The `#print axioms` line showed
  `sorryAx`, as expected for a failed proof — not a verdict on the lemma.)
  Fix: add `import Mathlib.Analysis.SpecialFunctions.Pow.Real` — the same
  import 3CORE's `Basic.lean` already carries.
- `TestC2.lean`: (c) alone — NO CONFIRMED RESULT. The run was killed by a
  runtime/VM restart (~00:10 UTC) before it finished; `/tmp/985-micro`
  was wiped by the restart and elan's default-toolchain config was lost.
  Per the recovery note: do not treat as run. Its proof text had already
  elaborated error-free inside Attempt 2 (`TestBC.lean`), so the redo is a
  clean-exit-0 + axiom confirmation, not a first attempt.

### RECOVERY (runtime restart, ~00:10 UTC Dec 9)

- Test files recreated byte-identical from context in `/tmp/985-micro`
  (`TestB3.lean`, `TestC2.lean`); copies kept in
  `research/lean-checks/` inside this repo so the evidence survives
  another `/tmp` wipe.
- elan shim unusable post-restart ("no default toolchain configured");
  using the toolchain binary directly:
  `~/.elan/toolchains/leanprover--lean4---v4.35.0-rc2/bin/lean`.
  Same toolchain + same prebuilt oleans as before; no other change.

### Attempt 4 — (b) with `Pow.Real` + (c) clean redo — BOTH CERTIFIED

Run after the restart, direct toolchain binary
`~/.elan/toolchains/leanprover--lean4---v4.35.0-rc2/bin/lean`, same oleans:

- `TestB3.lean`: exit **0** in 4m39s. `'zero_abs_pow_test' depends on
  axioms: [propext, Classical.choice, Quot.sound]` — standard axioms only,
  no `sorryAx`. (b) PROVED.
- `TestC2.lean` (redo): exit **0** in 2m19s. `'log_p_ge_20_test' depends
  on axioms: [propext, Classical.choice, Quot.sound]` — standard axioms
  only, no `sorryAx`. (c) PROVED.

## VERDICTS

- (a) `grh_import`: BLOCKED — task premise false (no proved declaration
  exists in-repo; the "proof" is docstring prose). Real close is the
  `[[require]]` of grh-compact, blocked by the toolchain mismatch
  (grh-compact: mathlib `56a00585…` + v4.35.0; 985: rc2). Follow-up, not a
  micro-close. Sorry kept, honestly labelled.
- (b) `zero_abs_pow`: PROVED by port (statement changed to 3CORE's `‖·‖`
  form verbatim — the `Complex.abs` form cannot elaborate at all).
  Shipped in `ZeroAbsPow.lean` (+ `Pow.Real` import). The actual shipped
  file was also elaborated directly: exit 0 (see below).
- (c) `log_p_ge_20`: PROVED (first-attempt proof, three mechanical fixes
  from Attempt 1's errors). Shipped in `Solution.lean:116–128`.
- 3CORE's C1 does NOT change Bach's status: Bach Lemma 1 needs the full
  explicit formula + zero counting + contour integration; C1 is one line
  of that machinery (`|x^ρ| = √x` given `Re ρ = 1/2`). The analytic core
  blocker stands.

## SHIPPED-FILE CHECKS

- `ZeroAbsPow.lean` (the file as shipped, not just the test copy):
  elaborated directly with the same toolchain/oleans — exit **0**, no
  errors, 15s wall once the cell went quiet.
- `Solution.lean`: full-file elaboration via a scratch `Challenge.olean`
  is BLOCKED by a PRE-EXISTING break in `Challenge.lean` (untouched by
  this branch): building `Challenge.olean` fails, exit 1, 16m59s — errors
  at `Challenge.lean:48:19` and `:59:19` ("unexpected identifier; expected
  ']'", on the `@[category research solved, question, AMS 11]` attributes)
  with cascading type errors at `:50`. The `@[category …]` attribute is a
  FormalConjectures-only attribute, not defined by Mathlib, so
  `Challenge.lean` cannot elaborate under `import Mathlib` alone — and
  `Solution.lean` imports `Erdos985.Challenge`. This is a scaffold-level
  condition (the yaml already says no lake build was ever run here), not
  caused by this branch. The `log_p_ge_20` proof text is identical to the
  certified standalone test (fully-qualified names; no dependence on the
  file's `open Real` or the `Erdos985` namespace), and the repo has no CI
  workflows, so nothing checks the PR automatically — the standalone runs
  in this trace are the certification. Before merging, either fix the
  `category`-attribute dependency (import FormalConjectures' attribute or
  drop the attribute) and re-run the full-file check, or accept the
  standalone certification as sufficient for a draft.

## SORRY COUNT

Recounted by grep over code lines (excluding comment mentions): before this
work the repo had **19** code sorries (Challenge 3 — by design;
Solution 14; FiniteCheck 1; ZeroAbsPow 1). The yaml's stated 17 was stale
by 2. After the two closes: **17** (Solution 13; ZeroAbsPow 0). The yaml
now states 17 with this recount noted.
