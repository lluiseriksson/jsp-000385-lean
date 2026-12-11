# Independent Lean 4 Verification Report: JSP-000385 (Erdos Problem #473)

## Conclusion

> **Overall verdict: Verification passed.**
>
> For **JSP-000385** (Erdos Problem #473: *"Can all natural numbers be permuted so that every adjacent pair has prime sum?"*), the submission in `https://github.com/lluiseriksson/jsp-000385-lean` at commit `065974e15d02d8b8234ded65f8aa09aefe94157b` **fully solves the original problem**. Decisive reason: `JSP000385.erdos_473` matches the canonical statement in `FormalConjectures/ErdosProblems/473.lean` and `problems/catalog-0301-0400.md#JSP-000385` verbatim, builds cleanly from source with zero errors and zero warnings across all 4 modules (3,770 Lake jobs), passes `skills/lean-verify/scripts/audit.py preflight` and `audit.py run` with exit code 0, `mechanical_status: standard_axioms_only`, `inputs_stable: true`, and depends solely on `[propext, Classical.choice, Quot.sound]`, independently corroborated by GitHub Actions CI (`Lean CI`, Run `48797580726`, GREEN in 1m49s).

| Required question | Explicit judgment | Decisive evidence |
| --- | --- | --- |
| Does the proof address the specified original problem? | Yes | `JSP000385.erdos_473 : ∃ a : ℕ ≃ ℕ+, ∀ n : ℕ, ((a n : ℕ) + (a (n + 1) : ℕ)).Prime` matches `FormalConjectures/ErdosProblems/473.lean` and `problems/catalog-0301-0400.md#JSP-000385` verbatim. |
| Did the specified commit actually pass verification? | Yes | Unmodified clean build of `065974e15d02d8b8234ded65f8aa09aefe94157b` exited 0 (3,770 jobs, zero warnings); `audit.py preflight` and `audit.py run` both exited 0 with `inputs_stable: true` (`verification/preflight_result.json`, `verification/check_result.json`, `verification/clean_build.log`); GitHub Actions Run `48797580726` passed GREEN in 1m49s. |
| Does it fully solve the original problem? | Yes | Single required obligation (`JSP-000385`) has full coverage with zero `sorry`, zero `admit`, zero `native_decide`, zero extra assumptions, and only `[propext, Classical.choice, Quot.sound]` (`verification/audit_0000.log`). |
| Does it meet the Lean completeness requirements for this verification? | Meets | All static, build, source-check, and transitive axiom checks pass with standard Lean foundations only and full coverage of `JSP-000385`. |

Verification levels completed: static review, isolated clean source build, explicit module and source rechecks, `#check` / `#print` / `#print axioms` via `skills/lean-verify/scripts/audit.py`, and GitHub Actions CI build and axiom audit on fresh `ubuntu-latest`. External kernel replay (`leanchecker` / `nanoda`) was not run in this environment (not installed locally).

## Pinned Evidence

- Verification date: 2026-12-11 UTC.
- Awards catalog entry: `TheJustinSunPrize/awards` `problems/catalog-0301-0400.md#JSP-000385` ("Can all natural numbers be permuted so that every adjacent pair has prime sum?", citing `[ErGr80]` P. Erdos and R. L. Graham, *Old and new problems and results in combinatorial number theory*, Monographies de L'Enseignement Mathematique 28, 1980, p. 94).
- Canonical Lean statement reference: `FormalConjectures/ErdosProblems/473.lean` (`Erdos473.erdos_473`).
- Proof repository: `https://github.com/lluiseriksson/jsp-000385-lean`
- Checked branch: `main`
- Checked proof commit SHA (Commit A): `065974e15d02d8b8234ded65f8aa09aefe94157b`
- Target declaration: `JSP000385.erdos_473` at `https://github.com/lluiseriksson/jsp-000385-lean/blob/065974e15d02d8b8234ded65f8aa09aefe94157b/JSP000385/Erdos473.lean#L300-L302`
- GitHub Actions CI run on Commit A: `https://github.com/lluiseriksson/jsp-000385-lean/actions/runs/48797580726` (GREEN in 1m49s)
- Manifest: `verification/targets.json` (SHA-256 `62f02d4a64efd044016bf82800bddbd9bea20b24e9dbe2c9a7720ce3025d86c4`)
- Audit script: `TheJustinSunPrize/awards` `skills/lean-verify/scripts/audit.py` (SHA-256 `5db45dddcb4d588bc27e7c7161fbca5cedaa3e73e1c40843d21f5a214323cd07`)

## Mathematical Statement and Coverage

Original problem (`problems/catalog-0301-0400.md#JSP-000385`, Erdos Problem #473, [ErGr80, p. 94]):

> Is there a permutation `a_1, a_2, ...` of the positive integers such that `a_k + a_{k+1}` is always prime?

Formal target in `JSP000385/Erdos473.lean`:

```lean
theorem erdos_473 :
    ∃ a : ℕ ≃ ℕ+, ∀ n : ℕ, ((a n : ℕ) + (a (n + 1) : ℕ)).Prime
```

| Requirement | Lean declaration | Correspondence | Coverage | Evidence |
| --- | --- | --- | --- | --- |
| Existence of a bijection between `ℕ` and `ℕ+` whose consecutive terms always sum to a prime (`JSP-000385`) | `JSP000385.erdos_473` (`JSP000385/Erdos473.lean`) | Exact match to `FormalConjectures/ErdosProblems/473.lean` (`ℕ ≃ ℕ+` is a permutation of the positive integers; `((a n : ℕ) + (a (n + 1) : ℕ)).Prime` asserts primality of every adjacent pair sum for all `n : ℕ`) | Full | `verification/check_result.json`, `verification/audit_0000.log` |

Scope note: Segal's separate finite question (`erdos_473.variants.finite` for `{1, ..., n}`) is not part of `problems/catalog-0301-0400.md#JSP-000385` and is not claimed by this repository.

## Environment and Execution

| Item | Observed value and evidence |
| --- | --- |
| OS / architecture | Linux `x86_64-unknown-linux-gnu`; isolated checkout in `/tmp/opencode/verify-000385/checkout` |
| Toolchain | `leanprover/lean4:v4.34.1` (`lean-toolchain` SHA-256 `d5edba4e4b8faad9c1baeadb265716d20d03be4d1a2647dc5e35b0c0325bea7b`); Lean 4.34.1 commit `5045d0056413266e57c625dcd7c365b10e377c52`, Lake `5.0.0-src+5045d00` |
| Dependencies | `mathlib` `v4.34.1` (`d13f23b723b8a846827a245b89c10fc7d3f11612`), pinned in `lake-manifest.json` (SHA-256 `cb54755ed6ab277694b78896ae8f23cd2b4d0637832a3430703f7bd8dd57e496`) |
| Unmodified clean build | `lake build` in `/tmp/opencode/verify-000385/checkout`: exit code 0, 3,770 jobs, zero warnings (`verification/clean_build.log`); `JSP000385.ChebyshevInterval` (21s), `JSP000385.PrimeSumGraph` (11s), `JSP000385.Erdos473` (7.6s), `JSP000385` (5.7s) |
| `audit.py preflight` | `ready_for_target_checks: true`, `issues: []`, `exit_code: 0` (`verification/preflight_result.json`) |
| `audit.py run` | `mechanical_status: standard_axioms_only`, `inputs_stable: true`, `exit_code: 0` (`verification/check_result.json`) |
| Explicit target checks | `lake build +JSP000385.Erdos473` (exit 0, 2.38s), `lake env lean JSP000385/Erdos473.lean` (exit 0, 8.15s), `lake env lean Audit0000.lean` (exit 0, 7.75s) |
| GitHub Actions CI | `Lean CI` Run `48797580726` on Commit A (`065974e15d02d8b8234ded65f8aa09aefe94157b`), fresh `ubuntu-latest` with `lake exe cache get`, `lake build`, and axiom audit: GREEN in 1m49s |
| Post-run state | `git_status: ""`, all file SHA-256 hashes unchanged (`inputs_stable: true`) |

## Proof Dependencies and Gaps

Complete `#print axioms` output (`verification/audit_0000.log`):

```text
'JSP000385.erdos_473' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- `sorryAx`: absent.
- `Lean.ofReduceBool` / `Lean.trustCompiler` (`native_decide`): absent.
- Custom axioms: none.
- Warnings: zero across all four modules (`JSP000385.lean`, `JSP000385/ChebyshevInterval.lean`, `JSP000385/PrimeSumGraph.lean`, `JSP000385/Erdos473.lean`).

## Findings, Limitations, and Next Steps

- No defects or proof gaps were found.
- Limitation: external independent kernel replay (`leanchecker` / `nanoda`) was not executed locally because those binaries are not installed in this environment; all proofs were kernel-checked by the official Lean `v4.34.1` kernel both locally in an isolated checkout and on GitHub Actions `ubuntu-latest`.

## Reproducible Artifacts

- `verification/targets.json`: target manifest for Commit A (`065974e15d02d8b8234ded65f8aa09aefe94157b`).
- `verification/preflight_result.json`: raw output of `audit.py preflight`.
- `verification/check_result.json`: raw output of `audit.py run`.
- `verification/clean_build.log`: raw output of the isolated clean `lake build`.
- `verification/audit_0000.log`: raw output of `#check`, `#print`, and `#print axioms` on `JSP000385.erdos_473`.
