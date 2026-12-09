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

---

# Scaffold fix + CI (burner 3GH-985, Dec 8/9, 2026)

Goal: fix the pre-existing `Challenge.lean` break so PR #2 (`research/micro-closes`,
head `d1d0551`) can be certified end-to-end, and add CI (the repo had none).

Environment: toolchain `leanprover/lean4:v4.35.0-rc2` (direct binary
`~/.elan/toolchains/leanprover--lean4---v4.35.0-rc2/bin/lean`, elan shim
unusable post-restart), elaborated standalone against the prebuilt Mathlib
oleans of `~/workspace/erdos-cook/erdos-514/.lake` (same toolchain + mathlib
rev as erdos-985), via `lake --dir <514> env lean` (the 514 project's
`lake env` supplies the dependency LEAN_PATH). Cell quiet at dispatch
(load 0.50).

## SPEC (pinned before any Lean work)

1. **Fix the `@[category]` break** (`Challenge.lean:48,59`): the attribute
   is defined only by FormalConjectures, not by Mathlib, so the file cannot
   elaborate under `import Mathlib` alone. Scaffold-level fix: drop the
   attribute lines, preserving the metadata as comments above each theorem.
   NO theorem statement changes (names, binders, types untouched).
2. **Add CI** (`.github/workflows/verify.yml`, 820 pattern): `lake exe cache
   get` + `lake build` (Challenge + Solution libs), standalone elaboration
   of `ZeroAbsPow.lean` (exit 0 + no "declaration uses 'sorry'") and
   `FiniteCheck.lean` (elaboration only — it carries 1 legitimate TODO
   sorry), and a sorry-count gate: `^\s*sorry\s*$` lines across the four
   root `.lean` files must equal 17 (formalization.yaml's `sorry_count`).
   The Solution path legitimately carries TODO sorries (Bach's Lemma 1 is
   the blocker), so the gate is a count, not zero. When a sorry is
   legitimately closed (or added), update the workflow number AND the yaml
   together.
3. **Certify PR #2 end-to-end**: rebase onto main if needed (main is
   `9f26dcb`, unchanged since the branch forked — no rebase needed), push
   the fix + CI on `research/micro-closes`, get CI green, verify the
   full-file check (Challenge + Solution elaborate, sorry_count 17,
   axiom audit standard). Do NOT merge (parent taps).

## SECOND PRE-EXISTING BREAK FOUND WHILE SCOPING (not in the task brief)

`Solution.lean:4` does `import Erdos985.Challenge`, but there is no
`Erdos985/` directory and the lakefile declares lib "Challenge" with roots
`["Challenge"]` — so the module is `Challenge`, not `Erdos985.Challenge`.
No lake build was ever run in this repo, so this import was never checked;
it cannot resolve under this layout. Fix (same commit, same rationale):
`import Challenge`. No statement changes; `Solution.lean` is itself in
`namespace Erdos985` and refers to Challenge declarations by short name,
so nothing else in the file changes. `ZeroAbsPow.lean` and
`FiniteCheck.lean` import nothing from this repo (standalone files), so
they are unaffected.

## FIXES APPLIED (this branch, uncommitted at trace time)

- `Challenge.lean`: both `@[category research solved, question, AMS 11]`
  lines removed; each replaced by a comment preserving the fc category
  metadata + a note of why the attribute was removed. Statements verbatim.
- `Solution.lean:4`: `import Erdos985.Challenge` → `import Challenge`,
  with a comment recording the reason.
- `.github/workflows/verify.yml`: new (see spec §2).
- Sorry count re-verified after the fixes: **17** (Challenge 3, Solution
  13, FiniteCheck 1, ZeroAbsPow 0) — unchanged, as expected (the fixes
  remove no sorries).

## LOCAL VERIFICATION — OUTCOME (Dec 9, 00:43–01:05 UTC)

All elaboration below used the 514 `lake env` (same toolchain + mathlib
rev) with scratch oleans in `/tmp/985-check` and `/tmp/985-check2`.
(Caveat recorded once: an early `echo EXIT: $?` after a pipe measured
`tail`'s exit code, not Lean's — all verdicts below use `pipefail` or
direct exit codes.)

- **Challenge.lean, first run (category fix only): EXIT 1.** The
  `@[category]` parse errors were GONE — but a new error surfaced at the
  `erdos_985_sqrt_bound` statement (line 54): the `∃ q` binder's type is
  ambiguous, and the elaborator unified it with `ℝ` at the `(q : ℝ)`
  ascription, so `q.Prime` failed (`Real.Prime` does not exist) and
  `orderOf (q : ZMod p)` mismatched. Root cause: the binder needs its
  type pinned. **Fix:** `∃ q` → `∃ q : ℕ` in `Challenge.lean` AND in
  `Solution.lean`'s same-named theorem. This changes statement *text*
  only: `q : ℕ` is the unique type under which all three conjuncts
  typecheck (`Nat.Prime`, the `ℝ` coercion, `orderOf (q : ZMod p)`), so
  the elaborated statement is unchanged.
- **Challenge.lean, second run (category + binder fix): EXIT 0** (3m38s),
  only the 3 by-design sorry warnings. `Challenge.olean` produced.
- **FiniteCheck.lean (first-ever elaboration): EXIT 0** (49s), only the 1
  by-design sorry warning.
- **Solution.lean, first run: EXIT 1 with 15 errors.** Inventory:
  - 8× `Unknown identifier leastPrimePrimitiveRoot` — the `import
    Challenge` was a *private* import; the def is public. (Would have
    been fixed by `public import Challenge` — but see the next bullet.)
  - 3× "`Erdos985.erdos_985_sqrt_bound` / `erdos_985` /
    `leastPrimePrimitiveRoot_lt_sqrt` has already been declared" — the
    Solution assembly theorems share names with Challenge theorems, and
    Solution imported Challenge. This is a DESIGN break, not a typo:
    the Palomar layout intends same-named declarations in separate
    modules (cf. `erdos-1218-palomar` `Solution.lean:8`: "Each declaration
    below has the same name and statement as its counterpart in
    `Challenge.lean`"; `erdos-517` likewise never imports Challenge from
    Solution). **Fix:** the Defs-module restructure — new
    `Erdos985/Defs.lean` holding `leastPrimePrimitiveRoot` (moved
    verbatim, same fully-qualified name), imported by both files;
    `Solution.lean` no longer imports `Challenge.lean`; lakefile gains
    lib `Erdos985` (roots `["Erdos985.Defs"]`, added to defaultTargets).
  - 1× `Lattice ℂ` at `bach_lemma1` line 105: the second conjunct's sum
    is complex-valued and `|·|` needs a `Lattice` instance, which `ℂ`
    does not have (`Complex.abs` is a removed constant). **Fix:** `|·|`
    → `‖·‖` for that conjunct (the norm — the same quantity; same fix
    class as the `zero_abs_pow` port). First conjunct (real sum) keeps
    `|·|`.
  - 1× `mul_le_mul_right` in `mtt16_thm2_algebra`: in this Mathlib rev
    it is the monotone form, not the iff, so `.mp` does not apply.
    **Fix (proof repair only):** `le_of_mul_le_mul_right key hs0`.
  - 1× `OfScientific ℕ` at `mtt16_corollary2` line 238: `2.5 * 10 ^ 15
    < p` with `p : ℕ` — the decimal literal cannot elaborate against
    `ℕ`. **Fix:** `25 * 10 ^ 14 < p` (the same natural number,
    2.5·10^15); meaning unchanged.
  - 1× unsolved goal at `erdos_985` line 388: the side goal `0 < ↑p + 2`
    for `Real.sqrt_lt'` was discharged by `by norm_num`, which does not
    use the hypothesis `hp_pos`. **Fix (proof repair only):** `by
    linarith`.
- **Defs.lean: EXIT 0. Challenge.lean (restructured): EXIT 0** (3 sorry
  warnings). **Solution.lean (restructured): EXIT 0** (0 errors, 13
  sorry warnings — exactly the 13 expected TODOs).
- **Bonus verification:** `mtt16_thm2_algebra` — whose proof text the
  yaml says was "NOT Lean-checked" — now elaborates as part of the full
  `Solution.lean` check (it is not among the 13 sorry warnings). First
  Lean check of that proof: green.
- **ZeroAbsPow.lean:** unchanged since 3GH-A4's exit-0 check; not
  re-run. **Sorry count re-verified: 17** (Challenge 3, Solution 13,
  FiniteCheck 1, ZeroAbsPow 0) — unchanged through all fixes.

## CI + PUSH — OUTCOME (Dec 9, 01:03–01:10 UTC)

- **First CI run (df803b6, run 48201535881): FAILURE** — not a Lean
  failure: lean-action's config step errored "No lake-manifest.json
  found. Run lake update to generate manifest". The repo never had a
  manifest (no lake build was ever run here). **Fix:** committed
  `lake-manifest.json` (d1255b2), copied verbatim from erdos-517's
  committed manifest — both lakefiles require exactly the same thing
  (mathlib, git, rev `v4.35.0-rc2`), so the resolved manifest is
  identical (mathlib rev `0653561…` + the same transitive closure); it
  is also the mathlib rev the local scratch elaborations already used
  (514 oleans). `lake update` was not run on this cell (the 855 lane
  found the git wrapper refuses Lake's materialization there); the copy
  is documented here, not hidden.
- **Second CI run (d1255b2, run 48202438663): SUCCESS.** Job `verify`:
  success. PR #2 verified live: OPEN, draft, MERGEABLE, CLEAN, head
  `d1255b2`, 0 pending, 0 failed. **PR #2 is certified end-to-end:**
  `lake build` green (Erdos985 + Challenge + Solution libs),
  `ZeroAbsPow.lean` + `FiniteCheck.lean` elaborate standalone, sorry
  count 17 as claimed. (The run before it, 48126868125 "Verify Lean
  proof and Comparator" on f7f7071, completed failure — that is PR #1's
  run, not this PR's; not investigated here.)
- **Statement match (fc, verified firsthand Dec 9):** fetched
  `FormalConjectures/ErdosProblems/985.lean` via the GitHub API.
  `erdos_985` there is `∀ᵉ (p : ℕ) (hp_prime : p.Prime)
  (hp_nontrivial : p ≠ 2), ∃ q, q.Prime ∧ q < p ∧
  orderOf (q : ZMod p) = p - 1` — identical to this repo's
  `Challenge.erdos_985`. The `@[category research solved, question,
  AMS 11]` attribute on it is defined by fc's `FormalConjecturesUtil`
  import — confirming it is fc-only and the removal here was correct.
  fc has NO sqrt-bound theorem, confirming the sqrt bound is the
  scaffold's own MTT16 statement (its `∃ q : ℕ` binder fix touches no
  fc match). fc also has the `two_three_five_primitive_root` variant,
  explicitly out of scope here (Challenge.lean TODO, unchanged).
- `formalization.yaml` status note updated in the follow-up commit
  (lake build + CI now exist; count still 17).

## WHAT IS STILL OPEN (unchanged by this burner)

- Bach's Lemma 1 (the analytic core — explicit formula + zero counting)
  is still the only analytic blocker; `grh_import` is still a
  sorry-marked stand-in (the `[[require]]` of grh-compact is blocked by
  the toolchain mismatch, lakefile.toml:21–30).
- The `mtt16_thm2_algebra` proof text is now Lean-checked for the first
  time (see above) — but the yaml's alignment note still says "NOT
  Lean-checked"; corrected in the follow-up commit.
- PR #2 is a draft; merging is the parent's tap, not this burner's.
