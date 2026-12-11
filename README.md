# JSP-000385: Erdos Problem #473 (Prime-Sum Permutation of the Positive Integers)

This repository provides a complete, independent Lean 4 (`v4.34.1` + Mathlib) formalization of **The Justin Sun Prize problem JSP-000385** (**Erdos Problem #473**), matching the canonical statement in `FormalConjectures/ErdosProblems/473.lean`.

## Problem Statement

Is there a permutation `a_1, a_2, ...` of the positive integers such that `a_k + a_{k+1}` is always prime?

Formally, in Lean 4:

```lean
theorem JSP000385.erdos_473 :
    ∃ a : ℕ ≃ ℕ+, ∀ n : ℕ, ((a n : ℕ) + (a (n + 1) : ℕ)).Prime
```

## Formalized Result

The canonical theorem is proved completely with zero `sorry`, zero `admit`, zero `native_decide`, zero warnings, and only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

| Declaration | Statement | Module |
| --- | --- | --- |
| `JSP000385.erdos_473` | `∃ a : ℕ ≃ ℕ+, ∀ n : ℕ, ((a n : ℕ) + (a (n + 1) : ℕ)).Prime` | `JSP000385/Erdos473.lean` |

## Mathematical References

1. **P. Erdos and R. L. Graham (1980)**, *Old and new problems and results in combinatorial number theory*, Monographies de L'Enseignement Mathematique 28, p. 94: records Segal's question and attributes the affirmative answer to A. M. Odlyzko.
2. **Erdos Problems #473**, https://www.erdosproblems.com/473.

## Proof Architecture

1. **`JSP000385/ChebyshevInterval.lean`**: Establishes Chebyshev's 30-factorial linear bounds on `Chebyshev.psi` using the periodic 0-1 weight `k - k/2 - k/3 - k/5 + k/30` and elementary telescoping Stirling bounds via `Real.log_le_sub_one_of_pos`, proving `exists_prime_in_four_thirds`: for all sufficiently large `n`, there exists a prime `p` with `n < p` and `3 * p < 4 * n`.
2. **`JSP000385/PrimeSumGraph.lean`**: For any threshold `M : ℕ`, considers the prime-sum graph `G_{>M}` on `{x : ℕ | M < x}`. Proves that every reflection-invariant predicate on `{x | M < x}` has global period `q - p` for every close prime pair `3 * q < 4 * p` with `p` large, uses Dirichlet's theorem (`Nat.forall_exists_prime_gt_and_modEq`) on `1` and `g - 1` modulo the minimal positive period `g` to force `g <= 2`, and deduces that `G_{>M}` is connected (`primeSumReach_connected`). Combines this with loop-erasure (`simple_walk_of_walk`) to prove `exists_simple_primeSum_path_avoiding`: between any two distinct positive integers avoiding a finite set `S`, there is a duplicate-free prime-sum path avoiding `S`.
3. **`JSP000385/Erdos473.lean`**: Constructs an increasing chain of duplicate-free finite prime-sum paths `rayStage : ℕ -> RayStage` starting from `[1]` and inductively extending each stage to visit the smallest missing positive integer while avoiding all prior interior vertices. Extracts the limit bijection `a : ℕ ≃ ℕ+` and proves `JSP000385.erdos_473`.
4. **`JSP000385.lean`**: Root library module re-exporting all submodules.

## Building and Verification

```bash
lake exe cache get
lake build
```

To verify axioms directly:

```lean
import JSP000385
#check @JSP000385.erdos_473
#print axioms JSP000385.erdos_473
```

Full independent verification artifacts (`verification/report.md`, `verification/targets.json`, `verification/preflight_result.json`, `verification/check_result.json`, and `verification/clean_build.log`) are recorded in the `verification/` directory.

## License

MIT License (see `LICENSE`).
