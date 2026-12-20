# All-Powers Transitive Operators with Arbitrary Decay and Negative Resolution of Tcaciuc's Question 1 on `ℓ²(ℕ, ℂ)`

Standalone Lean 4.35.0 formalization over Mathlib establishing two operator-theoretic theorems on
the separable infinite-dimensional complex Hilbert space `ℓ²(ℕ, ℂ)` (`lp (fun _ : ℕ => ℂ) 2`):

1. **All-powers transitivity with arbitrary prescribed all-`k` power decay**: for every positive
   sequence `φ : ℕ → ℝ`, there exists a bounded linear contraction `T` on `ℓ²(ℕ, ℂ)` (`‖T‖ ≤ 1`)
   with `‖T ^ k‖ ≤ (φ k) ^ k` for every `k ≥ 1` such that every positive power `T ^ m` (`m ≥ 1`)
   has no non-trivial closed invariant subspaces (`M = ⊥ ∨ M = ⊤`).
2. **All-powers super-quasinilpotent operator and negative resolution of Tcaciuc's Question 1**:
   there exists a single bounded contraction `T` on `ℓ²(ℕ, ℂ)` (`‖T ^ k‖ ≤ (((k + 1 : ℝ) ^ 2)⁻¹) ^ k`
   for all `k ≥ 1`) such that for every `m ≥ 1`, `T ^ m` is transitive and super-quasinilpotent
   (`∀ C > 0, ∃ M > 0, ∀ n, ‖(T ^ m) ^ n‖ ≤ M * (C ^ n / n!)` and
   `lim_{k → ∞} k * ‖(T ^ m) ^ k‖ ^ (1 / k) = 0`), satisfies `spectrum ℂ (T ^ m) = {0}` and
   `spectralRadius ℂ (T ^ m) = 0`, and for every bounded rank-one operator `F` and every `α ≠ 0`,
   `T ^ m + α • F` has infinitely many distinct non-zero eigenvalues, infinite non-zero spectrum,
   strictly positive spectral radius, and trivial spectral-radius stability set
   `{α : ℂ | spectralRadius ℂ (T ^ m + α • F) ≤ spectralRadius ℂ (T ^ m)} = {0}`.

## Mathematical Context

- **Invariant subspace problem and coupled-block constructions**: The single-power invariant
  subspace problem on `ℓ²(ℕ, ℂ)` was disproved in the Hexagon preprint
  *A counterexample to the invariant subspace problem on `ℓ²`*
  (`https://hexagonmath.org/2612.00240v1`, 2026-12-02) together with its Apache-2.0 Lean 4
  formalization `anthropics/formal-math` (`isp-hilbert-spaces`, commit
  `6bb031d7ecd6f25331359cd20e5d4333f389da9b`) and the Palomar Registry entry
  `PALOMAR-2026-12-12-000014` (Mira Leung). Related recent studies investigate the coupled-block
  construction (Badea, `https://hexagonmath.org/2612.00458v1` and `arXiv:2612.11974`), closed
  invariant subsets (`PALOMAR-2026-12-05-000022`, Lua Viana Reis), and the complementary direction
  of transitive quasinilpotent operators whose powers `T ^ m` admit finite cyclic gradings
  (Sendall, `https://hexagonmath.org/2612.00726v1`). Classical background on transitive operators
  and algebraic operations on invariant-subspace lattices goes back to P. R. Halmos (*Ten problems
  in Hilbert space*, Bull. Amer. Math. Soc. **76**, 1970, 887–934, `doi:10.1090/s0002-9904-1970-12502-2`;
  all-powers transitivity is a companion question in this line rather than one of Halmos's ten
  numbered problems, though the identifier `halmos_all_powers_isp_with_arbitrary_decay_l2` is
  retained from the source development).
- **Relation to `PALOMAR-2026-12-07-000002` and Badea (`arXiv:2612.11974`)**: CoolRmal's Palomar
  entry `PALOMAR-2026-12-07-000002` (*Transitive operators on classical Banach spaces: prescribed
  spectra, inversion, dense orbits and norm closure*) already formalizes an all-powers (in fact,
  all-nonconstant-polynomial) transitive quasinilpotent Hilbert-space operator via its
  `prescribed_prime_divisors` result with `P = ∅`, and Badea (`arXiv:2612.11974`) constructs
  quasinilpotent transitive Hilbert-space operators without establishing all-`n`
  super-quasinilpotent decay `n ‖(T ^ m) ^ n‖ ^ (1 / n) → 0`. What this repository newly
  establishes beyond those constructions is: (1) an unconditional contraction `T` on `ℓ²(ℕ, ℂ)`
  with arbitrary prescribed all-`k` power decay `‖T ^ k‖ ≤ (φ k) ^ k` for every positive sequence
  `φ : ℕ → ℝ` and all-powers transitivity (`halmos_all_powers_isp_with_arbitrary_decay_l2`),
  yielding super-quasinilpotent factorial decay and `lim_{k → ∞} k * ‖(T ^ m) ^ k‖ ^ (1 / k) = 0`
  for every positive power `T ^ m`; and (2) combining that construction with a self-contained
  Lean 4 adaptation of the weak-resolvent criterion of Bračič et al. (`arXiv:2612.04103v2`), the
  unconditional machine-checked negative resolution of Tcaciuc's 2019 Question 1 on `ℓ²(ℕ, ℂ)`
  simultaneously across all positive powers `T ^ m`, with infinitely many distinct non-zero
  eigenvalues of `T ^ m + α • F` and trivial spectral-radius stability set `K(T ^ m, F) = {0}`
  for every bounded rank-one operator `F` and every `α ≠ 0`. Priority relative to unindexed work
  outside the cited literature and Palomar Registry is unverified.
- **Tcaciuc's Question 1 and rank-one spectral-radius stability**: A. Tcaciuc (*On quasinilpotent
  operators and the invariant subspace problem*, J. Math. Anal. Appl. **477**, 2019, 187–195,
  `doi:10.1016/j.jmaa.2019.04.026`, Question 1) asked whether every quasinilpotent bounded operator
  `Q` on an infinite-dimensional Banach space admits at least one bounded rank-one operator `F`
  such that `Q + F` remains quasinilpotent. J. Bračič, R. Drnovšek, M. Kandić, V. Müller, and
  A. Peperko (*Bounded spectral radii of rank-one perturbationsand invariant subspaces*,
  `arXiv:2612.04103v2`, 2026-12-09, `doi:10.48550/arXiv.2612.04103`, Corollary 4.5, Theorem 6.3,
  and Section 6) proved that if `n ‖T ^ n‖ ^ (1 / n) → 0`, then `K(T, F)` is `ℂ` or `{0}` and
  the weak-resolvent entire function is either a polynomial or takes every complex value infinitely
  many times, explicitly noting at the end of Section 6 that exhibiting a transitive operator `Q`
  (or power `Q ^ k`) satisfying `n ‖(Q ^ k) ^ n‖ ^ (1 / n) → 0` would give `K(Q ^ k, F) = {0}`
  for every rank-one `F` and answer Tcaciuc's Question 1 negatively, without constructing such an
  operator. `PowerTransitiveOperators/RankOneSpectrum.lean` adapts this weak-resolvent
  exponential-type-zero criterion in Lean 4 (replacing Hadamard factorization with inductive
  `dslope` zero-factoring, global holomorphic logarithms, the maximum modulus principle, and
  Borel–Carathéodory). Combined with our new all-powers arbitrary-decay operator construction,
  theorems `all_powers_tcaciuc_counterexample_l2`, `exists_separable_hilbert_all_powers_tcaciuc`,
  and `not_tcaciuc_question_one_l2` unconditionally resolve Tcaciuc's Question 1 in the negative
  on `ℓ²(ℕ, ℂ)` simultaneously across all positive powers `T ^ m`.
- **Scope boundary**: Non-Hilbert Banach spaces and rank-two or higher finite-rank perturbations
  are outside the scope of this repository.

## Main Verified Theorems (`Challenge.lean`)

All 7 declarations below are stated in [`Challenge.lean`](Challenge.lean) using only Mathlib
primitives (zero custom definitions, zero `_private` constants) and proved in
[`Solution.lean`](Solution.lean) (via `PowerTransitiveOperators`) with zero `sorry`, zero
`native_decide`, and only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

| Declaration | Statement |
| :--- | :--- |
| `PowerTransitiveOperators.l2_separable` | `TopologicalSpace.SeparableSpace (lp (fun _ : ℕ => ℂ) 2)` |
| `PowerTransitiveOperators.l2_not_finiteDimensional` | `¬ FiniteDimensional ℂ (lp (fun _ : ℕ => ℂ) 2)` |
| `PowerTransitiveOperators.exists_rank_one_operator_l2` | Non-vacuity: `∃ F : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2, Module.finrank ℂ (LinearMap.range F.toLinearMap) = 1` |
| `PowerTransitiveOperators.halmos_all_powers_isp_with_arbitrary_decay_l2` | For every `φ : ℕ → ℝ` (`∀ k, 0 < φ k`), `∃ T` with `‖T‖ ≤ 1`, `∀ k ≥ 1, ‖T ^ k‖ ≤ (φ k) ^ k`, and every closed `T ^ m`-invariant subspace (`m ≥ 1`) is `⊥` or `⊤` |
| `PowerTransitiveOperators.all_powers_tcaciuc_counterexample_l2` | `∃ T` (`‖T‖ ≤ 1`, `‖T ^ k‖ ≤ (((k + 1)²)⁻¹) ^ k`) such that for every `m ≥ 1`, `T ^ m` is transitive, super-quasinilpotent, has `k ‖(T ^ m) ^ k‖ ^ (1/k) → 0`, `spectrum ℂ (T ^ m) = {0}`, `spectralRadius ℂ (T ^ m) = 0`, and for every rank-one `F` and `α ≠ 0`, `T ^ m + α • F` has infinitely many non-zero eigenvalues, infinite non-zero spectrum, positive spectral radius, and stability set `{0}` |
| `PowerTransitiveOperators.exists_separable_hilbert_all_powers_tcaciuc` | Existential separable infinite-dimensional complex Hilbert-space formulation of the all-powers quasinilpotent transitive contraction and rank-one perturbation counterexample (stronger super-quasinilpotent decay bounds are in `all_powers_tcaciuc_counterexample_l2`) |
| `PowerTransitiveOperators.not_tcaciuc_question_one_l2` | Direct negation of Tcaciuc's 2019 Question 1 on `lp (fun _ : ℕ => ℂ) 2` |

## Module and Declaration Index

| Module | License | Verified Public Definitions and Declarations |
| :--- | :--- | :--- |
| `Challenge.lean` | Apache-2.0 | Zero-definition Mathlib-only challenge interface stating all 7 compared theorems |
| `PowerTransitiveOperators/Resolvent.lean` | Apache-2.0 | `ringInverse_eq_of_mul_eq_one`, `mul_resolvent_eq_one`, `resolvent_mul_eq_one`, `mem_resolventSet_smul_iff`, `resolvent_smul`, `isUnit_one_sub_smul_iff`, `ringInverse_one_sub_smul`, `differentiableAt_ringInverse_one_sub_smul`, `hasDerivAt_ringInverse_one_sub_smul_zero`, `conjIsometry`, `resolventSet_conjIsometry`, `resolvent_conjIsometry`, `restrictInvariant`, `mem_resolventSet_restrictInvariant`, `resolvent_restrictInvariant`, `mem_spectrum_of_eigenvector` |
| `PowerTransitiveOperators/CoupledBlocks/Blocks.lean` | Apache-2.0 | `IsBlock`, `AlgK`, `I1K`, `l1`, `ell`, `CoeffBoundK`, `LconstK`, `ell_X_pow_mul_le`, `norm_aeval_intertwine`, `exists_coeffBoundK`, `LconstK_spec`, `IsBlock.pow_eq_zero` |
| `PowerTransitiveOperators/CoupledBlocks/Slots.lean` | Apache-2.0 | `Pw`, `prj`, `mkPi`, `sing`, `coord`, `lift`, `shift`, `isq2`, `sq2`, `Vminus`, `Vplus`, `Vmap`, `sepOp` |
| `PowerTransitiveOperators/CoupledBlocks/Multipliers.lean` | Apache-2.0 | `ω3`, `ω3_sq_add_ω3_add_one`, `ω3_cubed`, `norm_ω3`, `norm_ω3_sq`, `prod_three_roots_X`, `exists_multipliers_two`, `exists_multipliers_three` |
| `PowerTransitiveOperators/CoupledBlocks/Step.lean` | Apache-2.0 | `norm_mul_le_of_le`, `step_two_root`, `step_three_root` |
| `PowerTransitiveOperators/CoupledBlocks/Tower.lean` | Apache-2.0 | `ℓ2`, `Tower`, `Tower.gam`, `Tower.up`, `Tower.splitting`, `Tower.fibers`, `IsEmbed`, `exists_embed`, `Tower.exists_limit_op`, `Tower.IsLimit`, `Tower.exists_limit`, `Tower.no_invariant_subspace_of_sq_and_cube`, `Tower.no_invariant_subspace`, `ℓ2_separable`, `ℓ2_not_finiteDimensional` |
| `PowerTransitiveOperators/AlternatingTower.lean` | Apache-2.0 | `decayEnv`, `decayEnv_pos`, `decayEnv_le_half`, `decayEnv_antitone`, `two_mul_decayEnv_pow_le`, `stepExp`, `AltLevel`, `AltLink`, `altTower`, `exists_all_powers_transitive_with_decay`, `IsSuperQuasinilpotent`, `isSuperQuasinilpotent_pow_of_inv_sq_decay` |
| `PowerTransitiveOperators/RankOneSpectrum.lean` | Apache-2.0 | `rankOneOp`, `innerRightCLM`, `IsRankOne`, `isRankOne_iff_ne_zero_and_finrank_le_one`, `isRankOne_iff_exists_rankOneOp`, `neumannSeries`, `isUnit_one_sub_smul_of_superQuasinilpotent`, `spectrum_and_spectralRadius_of_superQuasinilpotent`, `weakResolvent`, `weakResolvent_exponential_type_zero`, `frequently_inner_pow_ne_zero`, `exists_poly_of_entire_exp_type_zero_finite_zeros`, `nonZeroPointSpectrum`, `nonZeroPointSpectrum_subset_spectrum_diff_zero`, `spectralRadiusStabilitySet`, `infinite_nonZeroPointSpectrum_of_superQuasinilpotent_transitive` |
| `PowerTransitiveOperators/Main.lean` | Apache-2.0 | `l2_separable`, `l2_not_finiteDimensional`, `exists_rank_one_operator_l2`, `halmos_all_powers_isp_with_arbitrary_decay_l2`, `all_powers_tcaciuc_counterexample_l2`, `exists_separable_hilbert_all_powers_tcaciuc`, `not_tcaciuc_question_one_l2` |
| `PowerTransitiveOperators.lean` | Apache-2.0 | Root library re-exporting all submodules under `PowerTransitiveOperators/` |
| `Solution.lean` | Apache-2.0 | Thin top-level entry point re-exporting `PowerTransitiveOperators` for Palomar Comparator |

## Building and Verifying

Requires Lean `v4.35.0` (managed automatically via `elan` and [`lean-toolchain`](lean-toolchain)).

```sh
lake exe cache get
lake build Challenge Solution
lake comparator --config comparator.json
```

## Provenance and Citations

### Adapted Sources

- **Anthropic**, *A counterexample to the invariant subspace problem on `ℓ²`*, Hexagon preprint
  `https://hexagonmath.org/2612.00240v1` (2026-12-02), and companion Apache-2.0 Lean 4 repository
  `https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces`
  (Copyright 2026 Anthropic, PBC). The five modules under `PowerTransitiveOperators/CoupledBlocks/`
  adapt and generalize its coupled-block tower infrastructure under Apache-2.0; see [`NOTICE`](NOTICE)
  for the file-by-file modification list and preserved Mathlib proof-tracking sub-attributions.
- **J. Bračič, R. Drnovšek, M. Kandić, V. Müller, and A. Peperko**, *Bounded spectral radii of
  rank-one perturbationsand invariant subspaces*, `arXiv:2612.04103v2` (2026-12-09),
  `doi:10.48550/arXiv.2612.04103` (Corollary 4.5, Theorem 6.3, and Section 6).
  `PowerTransitiveOperators/RankOneSpectrum.lean` adapts their weak-resolvent
  exponential-type-zero rank-one perturbation criterion in a self-contained Lean 4 proof (using
  `dslope` zero-factoring, global holomorphic logarithms, and Borel–Carathéodory instead of
  Hadamard factorization).

### Background Literature and Related Formalizations

- A. Tcaciuc, *On quasinilpotent operators and the invariant subspace problem*, Journal of
  Mathematical Analysis and Applications **477** (2019), 187–195,
  `doi:10.1016/j.jmaa.2019.04.026`.
- P. R. Halmos, *Ten problems in Hilbert space*, Bulletin of the American Mathematical Society
  **76** (1970), 887–934, `doi:10.1090/s0002-9904-1970-12502-2`.
- C. Badea, *Quasinilpotent and quasidiagonal operators without invariant subspaces on real and
  complex Hilbert spaces*, `arXiv:2612.11974` (2026-12-07), `doi:10.48550/arXiv.2612.11974`.
- C. Badea, *A Hilbert space operator without non-trivial closed invariant subspaces: The
  coupled-block construction explained*, `https://hexagonmath.org/2612.00458v1` (2026-12-04).
- J. Sendall, *Finite cyclic gradings of transitive quasinilpotent operators and their generated
  radical Banach algebras*, `https://hexagonmath.org/2612.00726v1` (2026-12-08).
- Related Palomar Registry entries: `PALOMAR-2026-12-12-000014` (Mira Leung),
  `PALOMAR-2026-12-07-000002` (CoolRmal), and `PALOMAR-2026-12-05-000022` (Lua Viana Reis).

All Lean files in this repository were produced with agentic AI assistance under human supervision
by Toru Tanaka; see [`formalization.yaml`](formalization.yaml) for structured provenance,
automation, and review metadata (`review.status: agent-reviewed`, reflecting distinct
pre-submission automated editorial reviews and mechanical Lean/Comparator verification; no
independent human mathematical peer review has yet been completed).

## License

This entire repository is licensed under the **Apache License, Version 2.0** (SPDX identifier:
`Apache-2.0`) — see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).

- Original files (`Challenge.lean`, `Solution.lean`, `PowerTransitiveOperators.lean`,
  `PowerTransitiveOperators/Resolvent.lean`, `PowerTransitiveOperators/AlternatingTower.lean`,
  `PowerTransitiveOperators/RankOneSpectrum.lean`, `PowerTransitiveOperators/Main.lean`, and
  repository metadata/documentation) are Copyright (c) 2026 Toru Tanaka and licensed under
  Apache-2.0.
- The five adapted modules under `PowerTransitiveOperators/CoupledBlocks/` are adapted from
  `anthropics/formal-math` (`isp-hilbert-spaces`) under Apache-2.0, preserving all upstream
  copyright notices and Mathlib proof-tracking sub-attributions — see [`NOTICE`](NOTICE).
