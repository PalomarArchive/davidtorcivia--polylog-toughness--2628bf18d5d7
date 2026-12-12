# Preparing the Palomar submission

Palomar's current rules require three things this repository did not meet at `cde006a`:

- Lean `v4.35.0-rc2` or later, with a Mathlib pin whose own `lean-toolchain` matches exactly;
- every `.lean` file must use Lean's module system (a `module` header);
- the `Challenge.lean` / `Solution.lean` / `comparator.json` / `formalization.yaml` layout.

This change set does the mechanical part. **It has not been compiled.** The port from Lean and
Mathlib `v4.33.1` to `v4.35.0`, together with the module-system switch, will almost certainly need
a round of build fixes. Those fixes need a machine that can run Lean.

## What changed

| File | Change |
|---|---|
| `lean-toolchain`, `lakefile.toml` | Lean and Mathlib `v4.35.0` (inside Palomar's support window); adds the `Challenge` and `Solution` libraries |
| `PolylogToughness/*.lean`, `PolylogToughness.lean` | `module` header, `public import`, `@[expose] public section` (made by `scripts/modulize.py`; no proof text changed) |
| `Challenge.lean` | statement surface: 17 definitions copied verbatim from `Defs.lean`, 12 theorems with `sorry` |
| `Solution.lean` | imports the library, which already proves all 12 under the same names |
| `comparator.json` | the 12 compared theorem names |
| `formalization.yaml` | Palomar metadata (validated against the v0.4 schema and Palomar's source rules) |
| `scripts/check-lean-sources.py`, `verify-comparator.sh`, `validate-formalization.rb`, `Gemfile*` | from the Palomar template (the validator is set to MIT) |
| `scripts/check-challenge-sync.py` | fails if `Challenge.lean` definitions or imports drift from `Defs.lean` |
| `.github/workflows/ci.yml` | adds metadata, licence, source-rule and `lake comparator` jobs; keeps the escape-hatch scan and the 64-theorem axiom audit |
| `README.md` | Palomar section, new versions and line counts |

## Steps

1. **Regenerate the manifest and build.**
   ```bash
   lake update
   lake exe cache get
   lake build
   ```
   `lake update` rewrites `lake-manifest.json` for Mathlib `v4.35.0`. Commit the result, because
   Palomar requires a committed manifest.

2. **Fix build errors.** Expect two kinds:
   - *Mathlib API drift* between `v4.33.1` and `v4.35.0`: renamed or removed lemmas, changed
     simp sets. Deprecation warnings are harmless.
   - *Module-system visibility.* A public statement, or an exposed definition body, cannot refer
     to a `private` declaration. Remove `private` from the helper it names. Nothing in the library
     defines macros or tactics, so `meta` should not be needed.

   This is a good job for a local coding agent, with these constraints: do not change any theorem
   statement; do not add `sorry`, `axiom`, `native_decide` or `set_option`; and if `Defs.lean`
   changes (an import path, say), make the identical change in `Challenge.lean`, then run
   `python3 scripts/check-challenge-sync.py`.

3. **Run the Palomar checks** (on Linux, with `bwrap` installed for Comparator):
   ```bash
   python3 scripts/check-lean-sources.py
   python3 scripts/check-challenge-sync.py
   ruby scripts/validate-formalization.rb
   ./scripts/verify-comparator.sh
   ```
   If Comparator reports a statement mismatch even though the text is identical, the cause is
   almost always instance or elaboration context. Make `Challenge.lean` import exactly what the
   library module stating that theorem imports from Mathlib. The axiom-audit CI step imports
   the library from a non-module file. If the module system hides proof bodies from it, rely on
   Comparator, which is the check Palomar runs.

4. **Edit `formalization.yaml` until it is accurate in every detail.** In particular:
   - `automation.methods[*].models`: add the model versions if you know them.
   - The `manual` entry claims that you audited the Challenge definitions and statements. Do that
     audit, or remove the claim.
   - `review`: it says "agent-reviewed (partial)". Change it to `unchecked` if you would rather
     not count AI review.

5. **Push to `main` and wait for all three CI jobs to pass.** Then copy the full 40-character commit
   SHA (`git rev-parse HEAD`).

6. **Submit at <https://submit.palomar-registry.org/>.**
   - Repository: `davidtorcivia/polylog-toughness`.
   - Commit: the full SHA.
   - Leave the path fields blank.
   - Declare that you maintain the formalization, and sign in with GitHub.
   - Keep the status-page link: it is the only way back to the submission.

   An AI editorial review follows. It can ask for revisions; a revision is a new commit SHA.
   Registration is permanent, and nothing is public until you choose to register.
