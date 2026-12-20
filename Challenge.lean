/-
Copyright (c) 2026 Toru Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# All-Powers Transitive Operators with Arbitrary Decay and Negative Resolution of Tcaciuc's Question 1 on `ℓ²(ℕ, ℂ)`

This challenge file states seven theorems on the separable infinite-dimensional complex Hilbert
space `ℓ²(ℕ, ℂ)` (`lp (fun _ : ℕ => ℂ) 2`) directly in terms of Mathlib primitives (with zero
custom definitions):

- **Hilbert-space and rank-one non-vacuity certifications**:
  - `l2_separable`: `lp (fun _ : ℕ => ℂ) 2` is separable.
  - `l2_not_finiteDimensional`: `lp (fun _ : ℕ => ℂ) 2` is infinite-dimensional over `ℂ`.
  - `exists_rank_one_operator_l2`: there exists a bounded linear operator `F` on `ℓ²(ℕ, ℂ)` with
    `Module.finrank ℂ (LinearMap.range F.toLinearMap) = 1`.
- **Main operator-theoretic theorems**:
  - `halmos_all_powers_isp_with_arbitrary_decay_l2`: for every positive sequence `φ : ℕ → ℝ`, there
    exists a bounded contraction `T` on `ℓ²(ℕ, ℂ)` (`‖T‖ ≤ 1`) satisfying the all-`k` power decay
    bound `‖T ^ k‖ ≤ (φ k) ^ k` for all `k ≥ 1` such that every positive power `T ^ m` (`m ≥ 1`)
    has no non-trivial closed invariant subspaces (`M = ⊥ ∨ M = ⊤`).
  - `all_powers_tcaciuc_counterexample_l2`: there exists a single bounded contraction `T` on
    `ℓ²(ℕ, ℂ)` with `‖T ^ k‖ ≤ (((k + 1 : ℝ) ^ 2)⁻¹) ^ k` for all `k ≥ 1` such that for every
    `m ≥ 1`, `T ^ m` has no non-trivial closed invariant subspaces, is super-quasinilpotent
    (`∀ C > 0, ∃ M > 0, ∀ n, ‖(T ^ m) ^ n‖ ≤ M * (C ^ n / n!)` and
    `lim_{k → ∞} k * ‖(T ^ m) ^ k‖ ^ (1 / k) = 0`), satisfies `spectrum ℂ (T ^ m) = {0}` and
    `spectralRadius ℂ (T ^ m) = 0`, and for every bounded rank-one operator `F` and every `α ≠ 0`,
    `T ^ m + α • F` has infinitely many distinct non-zero eigenvalues, infinite non-zero spectrum,
    strictly positive spectral radius, and trivial spectral-radius stability set
    `{α : ℂ | spectralRadius ℂ (T ^ m + α • F) ≤ spectralRadius ℂ (T ^ m)} = {0}`.
  - `exists_separable_hilbert_all_powers_tcaciuc`: existential separable infinite-dimensional
    complex Hilbert-space formulation of the all-powers counterexample.
  - `not_tcaciuc_question_one_l2`: direct negation on `ℓ²(ℕ, ℂ)` of Adi Tcaciuc's Question 1
    (*J. Math. Anal. Appl.* **477** (2019), 187–195).

## Scope notes

- Every statement in this file uses only standard Mathlib types and predicates; no custom wrapper
  definitions are introduced.
- For `m = 1`, `all_powers_tcaciuc_counterexample_l2` and `not_tcaciuc_question_one_l2` negate
  Tcaciuc's 2019 Question 1 on `ℓ²(ℕ, ℂ)` (whether every quasinilpotent bounded operator `Q` admits
  a bounded rank-one operator `F` with `Q + F` still quasinilpotent); Banach spaces outside
  separable complex Hilbert spaces and rank-two or higher finite-rank perturbations are outside the
  scope of these statements.
-/

public section

open Filter Topology
open scoped ENNReal

namespace PowerTransitiveOperators

/-- Separability certification: `ℓ²(ℕ, ℂ)` (`lp (fun _ : ℕ => ℂ) 2`) is a separable topological
space. -/
theorem l2_separable : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ => ℂ) 2) := by
  sorry

/-- Infinite-dimensionality certification: `ℓ²(ℕ, ℂ)` (`lp (fun _ : ℕ => ℂ) 2`) is not
finite-dimensional over `ℂ`. -/
theorem l2_not_finiteDimensional : ¬ FiniteDimensional ℂ (lp (fun _ : ℕ => ℂ) 2) := by
  sorry

/-- Explicit non-vacuity witness: `ℓ²(ℕ, ℂ)` admits bounded rank-one operators
(`Module.finrank ℂ (LinearMap.range F.toLinearMap) = 1`). -/
theorem exists_rank_one_operator_l2 :
    ∃ F : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2,
      Module.finrank ℂ (LinearMap.range F.toLinearMap) = 1 := by
  sorry

/-- **Theorem 1 (All-Powers Transitivity with Arbitrary All-`k` Power Decay on `ℓ²(ℕ, ℂ)`)**:
For every positive rate sequence `φ : ℕ → ℝ` (`∀ k, 0 < φ k`), there exists a bounded linear
contraction `T : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2` (`‖T‖ ≤ 1`) such that
`‖T ^ k‖ ≤ (φ k) ^ k` for every `k ≥ 1` and, for every integer `m ≥ 1`, the only closed
`T ^ m`-invariant subspaces of `ℓ²(ℕ, ℂ)` are `⊥` and `⊤`. -/
theorem halmos_all_powers_isp_with_arbitrary_decay_l2 (φ : ℕ → ℝ) (hφ : ∀ k : ℕ, 0 < φ k) :
    ∃ T : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2,
      ‖T‖ ≤ 1 ∧
      (∀ k : ℕ, 1 ≤ k → ‖T ^ k‖ ≤ (φ k) ^ k) ∧
      (∀ m : ℕ, 1 ≤ m → ∀ M : Submodule ℂ (lp (fun _ : ℕ => ℂ) 2),
        IsClosed (M : Set (lp (fun _ : ℕ => ℂ) 2)) →
          (∀ x ∈ M, (T ^ m) x ∈ M) → M = ⊥ ∨ M = ⊤) := by
  sorry

/-- **Theorem 2 (Unified All-Powers Super-Quasinilpotent Operator & Negative Resolution of
Tcaciuc's Question 1 on `ℓ²(ℕ, ℂ)`)**:
There exists a bounded linear contraction `T` on `ℓ²(ℕ, ℂ)` (`‖T‖ ≤ 1`) with uniform power decay
`‖T ^ k‖ ≤ (((k + 1 : ℝ) ^ 2)⁻¹) ^ k` for all `k ≥ 1` such that for every integer `m ≥ 1`:
1. Every closed `T ^ m`-invariant subspace of `ℓ²(ℕ, ℂ)` is `⊥` or `⊤`;
2. `∀ C > 0, ∃ M > 0, ∀ n : ℕ, ‖(T ^ m) ^ n‖ ≤ M * (C ^ n / (n.factorial : ℝ))`, and
   `lim_{k → ∞} k * ‖(T ^ m) ^ k‖ ^ (1 / k) = 0`;
3. `spectrum ℂ (T ^ m) = {0}` and `spectralRadius ℂ (T ^ m) = 0`;
4. For every bounded rank-one operator `F` on `ℓ²(ℕ, ℂ)`
   (`Module.finrank ℂ (LinearMap.range F.toLinearMap) = 1`) and every `α : ℂ` with `α ≠ 0`:
   - `{μ : ℂ | μ ≠ 0 ∧ ∃ v : lp (fun _ : ℕ => ℂ) 2, v ≠ 0 ∧ (T ^ m + α • F) v = μ • v}` is
     infinite;
   - `spectrum ℂ (T ^ m + α • F) \ {0}` is infinite;
   - `0 < spectralRadius ℂ (T ^ m + α • F)`;
   - `{α : ℂ | spectralRadius ℂ (T ^ m + α • F) ≤ spectralRadius ℂ (T ^ m)} = {0}`. -/
theorem all_powers_tcaciuc_counterexample_l2 :
    ∃ T : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2,
      ‖T‖ ≤ 1 ∧
      (∀ k : ℕ, 1 ≤ k → ‖T ^ k‖ ≤ ((((k : ℝ) + 1) ^ 2)⁻¹) ^ k) ∧
      ∀ m : ℕ, 1 ≤ m →
        (∀ M : Submodule ℂ (lp (fun _ : ℕ => ℂ) 2),
          IsClosed (M : Set (lp (fun _ : ℕ => ℂ) 2)) →
            (∀ x ∈ M, (T ^ m) x ∈ M) → M = ⊥ ∨ M = ⊤) ∧
        (∀ C : ℝ, 0 < C → ∃ M : ℝ, 0 < M ∧
          ∀ n : ℕ, ‖(T ^ m) ^ n‖ ≤ M * (C ^ n / (n.factorial : ℝ))) ∧
        Tendsto (fun k : ℕ => (k : ℝ) * ‖(T ^ m) ^ k‖ ^ ((1 : ℝ) / (k : ℝ))) atTop (𝓝 0) ∧
        spectrum ℂ (T ^ m) = {0} ∧
        spectralRadius ℂ (T ^ m) = 0 ∧
        ∀ F : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2,
          Module.finrank ℂ (LinearMap.range F.toLinearMap) = 1 →
            (∀ α : ℂ, α ≠ 0 →
              ({μ : ℂ | μ ≠ 0 ∧ ∃ v : lp (fun _ : ℕ => ℂ) 2,
                v ≠ 0 ∧ (T ^ m + α • F) v = μ • v}).Infinite ∧
              (spectrum ℂ (T ^ m + α • F) \ {0}).Infinite ∧
              0 < spectralRadius ℂ (T ^ m + α • F)) ∧
            {α : ℂ | spectralRadius ℂ (T ^ m + α • F) ≤ spectralRadius ℂ (T ^ m)} = {0} := by
  sorry

/-- **Theorem 3 (Separable Infinite-Dimensional Hilbert-Space Formulation)**:
There exists a separable infinite-dimensional complex Hilbert space `H` carrying a bounded
contraction `T : H →L[ℂ] H` (`‖T‖ ≤ 1`) such that for every `m ≥ 1`, `T ^ m` is quasinilpotent
(`spectrum ℂ (T ^ m) = {0}`), has no non-trivial closed invariant subspaces, and every non-zero
scalar multiple `α • F` (`α ≠ 0`) of every bounded rank-one operator `F : H →L[ℂ] H` perturbs
`T ^ m` to an operator `T ^ m + α • F` with infinitely many distinct non-zero complex eigenvalues
and strictly positive spectral radius. -/
theorem exists_separable_hilbert_all_powers_tcaciuc :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H),
      TopologicalSpace.SeparableSpace H ∧
      ¬ FiniteDimensional ℂ H ∧
      ∃ T : H →L[ℂ] H,
        ‖T‖ ≤ 1 ∧
        ∀ m : ℕ, 1 ≤ m →
          (∀ M : Submodule ℂ H,
            IsClosed (M : Set H) → (∀ x ∈ M, (T ^ m) x ∈ M) → M = ⊥ ∨ M = ⊤) ∧
          spectrum ℂ (T ^ m) = {0} ∧
          spectralRadius ℂ (T ^ m) = 0 ∧
          ∀ F : H →L[ℂ] H,
            Module.finrank ℂ (LinearMap.range F.toLinearMap) = 1 →
              ∀ α : ℂ, α ≠ 0 →
                ({μ : ℂ | μ ≠ 0 ∧ ∃ v : H, v ≠ 0 ∧ (T ^ m + α • F) v = μ • v}).Infinite ∧
                0 < spectralRadius ℂ (T ^ m + α • F) := by
  sorry

/-- **Corollary (Direct Negation of Tcaciuc's 2019 Question 1 on `ℓ²(ℕ, ℂ)`)**:
Tcaciuc (*J. Math. Anal. Appl.* **477** (2019), 187–195, Question 1) asked whether every
quasinilpotent bounded operator `Q` on an infinite-dimensional Banach space admits at least one
bounded rank-one operator `F` such that `Q + F` remains quasinilpotent
(`spectrum ℂ (Q + F) = {0}` or `spectralRadius ℂ (Q + F) = 0`). This is false on `ℓ²(ℕ, ℂ)`. -/
theorem not_tcaciuc_question_one_l2 :
    ¬ (∀ Q : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2,
        spectrum ℂ Q = {0} →
        ∃ F : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2,
          Module.finrank ℂ (LinearMap.range F.toLinearMap) = 1 ∧
          (spectrum ℂ (Q + F) = {0} ∨ spectralRadius ℂ (Q + F) = 0)) := by
  sorry

end PowerTransitiveOperators
