module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohan R. Pote, Bhaskar D. Rao, "Maximum
   Likelihood-based Gridless DoA Estimation Using Structured Covariance Matrix Recovery and SBL
   with Grid Refinement", arXiv:2210.03266 (v1), https://arxiv.org/abs/2210.03266v1, DOI:
   https://doi.org/10.1109/TSP.2023.3254919. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_03266.Defs

import TauCeti.Topology.Instances.Matrix

/-!
# Equivalence of Structured Covariance MLE, Classical MLE, and Dictionary-Optimized SBL

This module formalizes Section III.C and Appendices B–C of `arXiv:2210.03266v1` under standard
Lean axioms:

- **Classical unconditional MLE**: `uncondMLECov`,
  `UncondMLEFeasible`, `uncondMLECost`, and feasible objective value sets `structCovMLECostSet`,
  `uncondMLECostSet` (`0 ≤ K < M_apt`), and `uncondMLECostSetPos` (`0 < K < M_apt`).
- **Dictionary-optimized SBL**: `GridSBLFeasible`, `dictOptSBLCost`,
  and feasible objective value sets `dictOptSBLCostSet` and `dictOptSBLCostSetPos`.
- **Theorem 1 (`\label{thm:mleeqprop}`, Appendix B `\label{prf:mleeqprop}`)**:
  - Exact feasible-domain and minimum equivalence between `structCovMLECostSet` and
    `uncondMLECostSet` (`0 ≤ K < M_apt`).
  - Infimum equivalence between `structCovMLECostSet` and `uncondMLECostSetPos` (`0 < K < M_apt`)
    when `2 ≤ A.aperture`, proved via continuity of `gaussNegLogLik` on `PosDef` as a single
    vanishing source perturbs the `K = 0` isotropic covariance `(c : ℂ) • 1`.
  - Global minimum attainment in `uncondMLECostSetPos` whenever a structured MLE minimizer
    `vStar` is non-isotropic
    (`∀ c : ℝ, Matrix.toeplitzFromFirstRow A.aperture vStar ≠ (c : ℂ) • 1`).
  - Concrete counterexamples (`errata_thm_mleeqprop_strict_pos_counterexample` for `M = 2`,
    `R = 1`, and `errata_thm_mleeqprop_aperture_one_empty` for `M_apt = 1`) showing why strict
    `0 < K` can fail to attain the global minimum or yield an empty feasible set.
- **Theorem 2 (`\label{thm:sbleqprop}`, Appendix C `\label{prf:sbleqprop}`)**: unconditional
  equivalence of `structCovMLECostSet`, `dictOptSBLCostSet`, and `dictOptSBLCostSetPos`, including
  identical infima and global minimum attainment.
- **Non-vacuity (`modelEquivalence_nonvacuity_witness`)**: concrete `M = 2` non-isotropic sample
  covariance witnessing simultaneous global minimum attainment across `StructCovMLE`,
  `eq:mlcostKopt` (`K = 1`), and `eq:sbloptphiopt` (`G = 1`).
-/

public section

noncomputable section

open scoped ComplexOrder Matrix MatrixOrder Topology

namespace Papers.arxiv_2210_03266

/-! ### 1. Classical Unconditional MLE Formulation -/

section ClassicalMLE

/-- Classical unconditional MLE covariance matrix `Φ_θ diag(p) Φ_θ^H + λ I` parameterized by
arrival angles `θ : Fin K → [-π / 2, π / 2)`, source powers `p : Fin K → ℝ`, and noise variance
`lam : ℝ` (`main.tex` `\label{eq:mlcost}`). -/
def uncondMLECov {M K : ℕ} (A : UniformGridArray M)
    (θ : Fin K → Set.Ico (-Real.pi / 2) (Real.pi / 2)) (p : Fin K → ℝ) (lam : ℝ) :
    Matrix (Fin M) (Fin M) ℂ :=
  parametricDict (realPositions A) (fun k ↦ (θ k).1) * Matrix.diagonal (fun k ↦ (p k : ℂ)) *
      (parametricDict (realPositions A) (fun k ↦ (θ k).1))ᴴ +
    (lam : ℂ) • 1

/-- Definitional expansion of `uncondMLECov`. -/
theorem uncondMLECov_def {M K : ℕ} (A : UniformGridArray M)
    (θ : Fin K → Set.Ico (-Real.pi / 2) (Real.pi / 2)) (p : Fin K → ℝ) (lam : ℝ) :
    uncondMLECov A θ p lam =
      parametricDict (realPositions A) (fun k ↦ (θ k).1) * Matrix.diagonal (fun k ↦ (p k : ℂ)) *
          (parametricDict (realPositions A) (fun k ↦ (θ k).1))ᴴ +
        (lam : ℂ) • 1 := by
  rfl

/-- `uncondMLECov` coincides with `sblCov` evaluated on the parametric dictionary `Φ_θ`. -/
theorem uncondMLECov_eq_sblCov {M K : ℕ} (A : UniformGridArray M)
    (θ : Fin K → Set.Ico (-Real.pi / 2) (Real.pi / 2)) (p : Fin K → ℝ) (lam : ℝ) :
    uncondMLECov A θ p lam =
      sblCov (parametricDict (realPositions A) (fun k ↦ (θ k).1)) p lam := by
  rw [uncondMLECov_def, sblCov_def]

/-- `uncondMLECov` expressed in terms of directional cosines `u k = (angleDirEquiv (θ k)).1`. -/
theorem uncondMLECov_eq_sblCov_dictionaryMatrix {M K : ℕ} (A : UniformGridArray M)
    (θ : Fin K → Set.Ico (-Real.pi / 2) (Real.pi / 2)) (p : Fin K → ℝ) (lam : ℝ) :
    uncondMLECov A θ p lam =
      sblCov (dictionaryMatrix (realPositions A) (fun k ↦ (angleDirEquiv (θ k)).1)) p lam := by
  rw [uncondMLECov_eq_sblCov, parametricDict_eq_dictionaryMatrix_angleDirEquiv]

/-- `uncondMLECov A θ p lam` is Hermitian for all real `p` and `lam`. -/
theorem isHermitian_uncondMLECov {M K : ℕ} (A : UniformGridArray M)
    (θ : Fin K → Set.Ico (-Real.pi / 2) (Real.pi / 2)) (p : Fin K → ℝ) (lam : ℝ) :
    (uncondMLECov A θ p lam).IsHermitian := by
  rw [uncondMLECov_eq_sblCov]
  exact isHermitian_sblCov _ p lam

/-- `uncondMLECov A θ p lam` is positive semidefinite when `∀ k, 0 ≤ p k` and `0 ≤ lam`. -/
theorem posSemidef_uncondMLECov {M K : ℕ} (A : UniformGridArray M)
    (θ : Fin K → Set.Ico (-Real.pi / 2) (Real.pi / 2)) {p : Fin K → ℝ}
    (hp : ∀ k, 0 ≤ p k) {lam : ℝ} (hlam : 0 ≤ lam) :
    (uncondMLECov A θ p lam).PosSemidef := by
  rw [uncondMLECov_eq_sblCov]
  exact posSemidef_sblCov _ hp hlam

/-- `uncondMLECov A θ p lam` is positive definite when `∀ k, 0 ≤ p k` and `0 < lam`. -/
theorem posDef_uncondMLECov_of_pos {M K : ℕ} (A : UniformGridArray M)
    (θ : Fin K → Set.Ico (-Real.pi / 2) (Real.pi / 2)) {p : Fin K → ℝ}
    (hp : ∀ k, 0 ≤ p k) {lam : ℝ} (hlam : 0 < lam) :
    (uncondMLECov A θ p lam).PosDef := by
  rw [uncondMLECov_eq_sblCov]
  exact posDef_sblCov _ hp hlam

/-- Feasibility predicate for classical unconditional MLE: strictly positive source powers `p k
> 0`, nonnegative noise variance
`lam ≥ 0`, and positive-definite covariance `uncondMLECov A θ p lam`. -/
def UncondMLEFeasible {M : ℕ} (A : UniformGridArray M) (K : ℕ)
    (θ : Fin K → Set.Ico (-Real.pi / 2) (Real.pi / 2)) (p : Fin K → ℝ) (lam : ℝ) : Prop :=
  (∀ k, 0 < p k) ∧ 0 ≤ lam ∧ (uncondMLECov A θ p lam).PosDef

/-- Definitional expansion of `UncondMLEFeasible`. -/
theorem uncondMLEFeasible_def {M : ℕ} (A : UniformGridArray M) (K : ℕ)
    (θ : Fin K → Set.Ico (-Real.pi / 2) (Real.pi / 2)) (p : Fin K → ℝ) (lam : ℝ) :
    UncondMLEFeasible A K θ p lam ↔
      (∀ k, 0 < p k) ∧ 0 ≤ lam ∧ (uncondMLECov A θ p lam).PosDef := by
  rfl

/-- Classical unconditional MLE Gaussian negative log-likelihood objective. -/
def uncondMLECost {M K : ℕ} (A : UniformGridArray M) (R : Matrix (Fin M) (Fin M) ℂ)
    (θ : Fin K → Set.Ico (-Real.pi / 2) (Real.pi / 2)) (p : Fin K → ℝ) (lam : ℝ) : ℝ :=
  gaussNegLogLik (uncondMLECov A θ p lam) R

/-- Definitional expansion of `uncondMLECost`. -/
theorem uncondMLECost_def {M K : ℕ} (A : UniformGridArray M) (R : Matrix (Fin M) (Fin M) ℂ)
    (θ : Fin K → Set.Ico (-Real.pi / 2) (Real.pi / 2)) (p : Fin K → ℝ) (lam : ℝ) :
    uncondMLECost A R θ p lam = gaussNegLogLik (uncondMLECov A θ p lam) R := by
  rfl

/-- Set of achievable objective values of the structured covariance MLE problem. -/
def structCovMLECostSet {M : ℕ} (A : UniformGridArray M) (R : Matrix (Fin M) (Fin M) ℂ) :
    Set ℝ :=
  {t : ℝ | ∃ (v : Fin A.aperture → ℂ) (lam : ℝ),
    StructCovFeasible A v lam ∧ t = structCovMLECost A R v lam}

/-- Definitional expansion of `structCovMLECostSet`. -/
theorem structCovMLECostSet_def {M : ℕ} (A : UniformGridArray M) (R : Matrix (Fin M) (Fin M) ℂ) :
    structCovMLECostSet A R = {t : ℝ | ∃ (v : Fin A.aperture → ℂ) (lam : ℝ),
      StructCovFeasible A v lam ∧ t = structCovMLECost A R v lam} := by
  rfl

/-- Membership characterization for `structCovMLECostSet`. -/
@[simp, grind =]
theorem mem_structCovMLECostSet_iff {M : ℕ} (A : UniformGridArray M)
    (R : Matrix (Fin M) (Fin M) ℂ) (t : ℝ) :
    t ∈ structCovMLECostSet A R ↔
      ∃ (v : Fin A.aperture → ℂ) (lam : ℝ),
        StructCovFeasible A v lam ∧ t = structCovMLECost A R v lam := by
  rfl

private lemma toeplitzFromFirstRow_zero (n : ℕ) : Matrix.toeplitzFromFirstRow n 0 = 0 := by
  ext i j
  by_cases hij : i ≤ j
  · simp [Matrix.toeplitzFromFirstRow_apply_le _ hij]
  · simp [Matrix.toeplitzFromFirstRow_apply_lt _ (lt_of_not_ge hij)]

/-- `structCovMLECostSet A R` is always nonempty (witnessed by `v = 0`, `lam = 1`). -/
theorem structCovMLECostSet_nonempty {M : ℕ} (A : UniformGridArray M)
    (R : Matrix (Fin M) (Fin M) ℂ) : (structCovMLECostSet A R).Nonempty :=
  ⟨structCovMLECost A R 0 1, 0, 1,
    structCovFeasible_of_pos A
      (toeplitzFromFirstRow_zero A.aperture ▸ Matrix.PosSemidef.zero) zero_lt_one,
    rfl⟩

/-- Set of achievable objective values of the unconditional MLE problem over model orders
`0 ≤ K < A.aperture`. -/
def uncondMLECostSet {M : ℕ} (A : UniformGridArray M) (R : Matrix (Fin M) (Fin M) ℂ) : Set ℝ :=
  {t : ℝ | ∃ (K : ℕ) (θ : Fin K → Set.Ico (-Real.pi / 2) (Real.pi / 2)) (p : Fin K → ℝ)
    (lam : ℝ), K < A.aperture ∧ UncondMLEFeasible A K θ p lam ∧ t = uncondMLECost A R θ p lam}

/-- Definitional expansion of `uncondMLECostSet`. -/
theorem uncondMLECostSet_def {M : ℕ} (A : UniformGridArray M) (R : Matrix (Fin M) (Fin M) ℂ) :
    uncondMLECostSet A R = {t : ℝ | ∃ (K : ℕ)
      (θ : Fin K → Set.Ico (-Real.pi / 2) (Real.pi / 2)) (p : Fin K → ℝ) (lam : ℝ),
      K < A.aperture ∧ UncondMLEFeasible A K θ p lam ∧ t = uncondMLECost A R θ p lam} := by
  rfl

/-- Membership characterization for `uncondMLECostSet`. -/
@[simp, grind =]
theorem mem_uncondMLECostSet_iff {M : ℕ} (A : UniformGridArray M)
    (R : Matrix (Fin M) (Fin M) ℂ) (t : ℝ) :
    t ∈ uncondMLECostSet A R ↔
      ∃ (K : ℕ) (θ : Fin K → Set.Ico (-Real.pi / 2) (Real.pi / 2)) (p : Fin K → ℝ) (lam : ℝ),
        K < A.aperture ∧ UncondMLEFeasible A K θ p lam ∧ t = uncondMLECost A R θ p lam := by
  rfl

/-- Set of achievable objective values of the unconditional MLE problem over strictly positive
model orders `0 < K < A.aperture`. -/
def uncondMLECostSetPos {M : ℕ} (A : UniformGridArray M) (R : Matrix (Fin M) (Fin M) ℂ) :
    Set ℝ :=
  {t : ℝ | ∃ (K : ℕ) (θ : Fin K → Set.Ico (-Real.pi / 2) (Real.pi / 2)) (p : Fin K → ℝ)
    (lam : ℝ), 0 < K ∧ K < A.aperture ∧ UncondMLEFeasible A K θ p lam ∧
      t = uncondMLECost A R θ p lam}

/-- Definitional expansion of `uncondMLECostSetPos`. -/
theorem uncondMLECostSetPos_def {M : ℕ} (A : UniformGridArray M) (R : Matrix (Fin M) (Fin M) ℂ) :
    uncondMLECostSetPos A R = {t : ℝ | ∃ (K : ℕ)
      (θ : Fin K → Set.Ico (-Real.pi / 2) (Real.pi / 2)) (p : Fin K → ℝ) (lam : ℝ),
      0 < K ∧ K < A.aperture ∧ UncondMLEFeasible A K θ p lam ∧ t = uncondMLECost A R θ p lam} := by
  rfl

/-- Membership characterization for `uncondMLECostSetPos`. -/
@[simp, grind =]
theorem mem_uncondMLECostSetPos_iff {M : ℕ} (A : UniformGridArray M)
    (R : Matrix (Fin M) (Fin M) ℂ) (t : ℝ) :
    t ∈ uncondMLECostSetPos A R ↔
      ∃ (K : ℕ) (θ : Fin K → Set.Ico (-Real.pi / 2) (Real.pi / 2)) (p : Fin K → ℝ) (lam : ℝ),
        0 < K ∧ K < A.aperture ∧ UncondMLEFeasible A K θ p lam ∧
          t = uncondMLECost A R θ p lam := by
  rfl

/-- Every feasible objective value for `0 < K < A.aperture` lies in `uncondMLECostSet A R`. -/
theorem uncondMLECostSetPos_subset_uncondMLECostSet {M : ℕ} (A : UniformGridArray M)
    (R : Matrix (Fin M) (Fin M) ℂ) : uncondMLECostSetPos A R ⊆ uncondMLECostSet A R := by
  rintro t ⟨K, θ, p, lam, _, hK_lt, hfeas, rfl⟩
  exact ⟨K, θ, p, lam, hK_lt, hfeas, rfl⟩

end ClassicalMLE

/-! ### 2. Dictionary-Optimized SBL Formulation -/

section DictionaryOptimizedSBL

/-- Feasibility predicate for dictionary-optimized SBL:
nonnegative hyperparameters `γ g ≥ 0`, nonnegative noise variance `lam ≥ 0`, and
positive-definite covariance `sblCov (dictionaryMatrix (realPositions A) u) γ lam`. -/
def GridSBLFeasible {M : ℕ} (A : UniformGridArray M) (G : ℕ)
    (u : Fin G → Set.Ico (-1 : ℝ) 1) (γ : Fin G → ℝ) (lam : ℝ) : Prop :=
  (∀ g, 0 ≤ γ g) ∧ 0 ≤ lam ∧
    (sblCov (dictionaryMatrix (realPositions A) (fun g ↦ (u g).1)) γ lam).PosDef

/-- Definitional expansion of `GridSBLFeasible`. -/
theorem gridSBLFeasible_def {M : ℕ} (A : UniformGridArray M) (G : ℕ)
    (u : Fin G → Set.Ico (-1 : ℝ) 1) (γ : Fin G → ℝ) (lam : ℝ) :
    GridSBLFeasible A G u γ lam ↔
      (∀ g, 0 ≤ γ g) ∧ 0 ≤ lam ∧
        (sblCov (dictionaryMatrix (realPositions A) (fun g ↦ (u g).1)) γ lam).PosDef := by
  rfl

/-- Objective value of dictionary-optimized SBL at dictionary directional cosines
`u : Fin G → [-1, 1)`, powers `γ : Fin G → ℝ`, and noise variance `lam : ℝ`. -/
def dictOptSBLCost {M G : ℕ} (A : UniformGridArray M) (R : Matrix (Fin M) (Fin M) ℂ)
    (u : Fin G → Set.Ico (-1 : ℝ) 1) (γ : Fin G → ℝ) (lam : ℝ) : ℝ :=
  sblCost (dictionaryMatrix (realPositions A) (fun g ↦ (u g).1)) R γ lam

/-- Definitional expansion of `dictOptSBLCost`. -/
theorem dictOptSBLCost_def {M G : ℕ} (A : UniformGridArray M) (R : Matrix (Fin M) (Fin M) ℂ)
    (u : Fin G → Set.Ico (-1 : ℝ) 1) (γ : Fin G → ℝ) (lam : ℝ) :
    dictOptSBLCost A R u γ lam =
      sblCost (dictionaryMatrix (realPositions A) (fun g ↦ (u g).1)) R γ lam := by
  rfl

/-- Set of achievable objective values of dictionary-optimized SBL over all dictionary sizes
`G : ℕ`. -/
def dictOptSBLCostSet {M : ℕ} (A : UniformGridArray M) (R : Matrix (Fin M) (Fin M) ℂ) : Set ℝ :=
  {t : ℝ | ∃ (G : ℕ) (u : Fin G → Set.Ico (-1 : ℝ) 1) (γ : Fin G → ℝ) (lam : ℝ),
    GridSBLFeasible A G u γ lam ∧ t = dictOptSBLCost A R u γ lam}

/-- Definitional expansion of `dictOptSBLCostSet`. -/
theorem dictOptSBLCostSet_def {M : ℕ} (A : UniformGridArray M) (R : Matrix (Fin M) (Fin M) ℂ) :
    dictOptSBLCostSet A R = {t : ℝ | ∃ (G : ℕ) (u : Fin G → Set.Ico (-1 : ℝ) 1)
      (γ : Fin G → ℝ) (lam : ℝ),
      GridSBLFeasible A G u γ lam ∧ t = dictOptSBLCost A R u γ lam} := by
  rfl

/-- Membership characterization for `dictOptSBLCostSet`. -/
@[simp, grind =]
theorem mem_dictOptSBLCostSet_iff {M : ℕ} (A : UniformGridArray M)
    (R : Matrix (Fin M) (Fin M) ℂ) (t : ℝ) :
    t ∈ dictOptSBLCostSet A R ↔
      ∃ (G : ℕ) (u : Fin G → Set.Ico (-1 : ℝ) 1) (γ : Fin G → ℝ) (lam : ℝ),
        GridSBLFeasible A G u γ lam ∧ t = dictOptSBLCost A R u γ lam := by
  rfl

/-- Set of achievable objective values of dictionary-optimized SBL over nonempty dictionaries
`0 < G`. -/
def dictOptSBLCostSetPos {M : ℕ} (A : UniformGridArray M) (R : Matrix (Fin M) (Fin M) ℂ) :
    Set ℝ :=
  {t : ℝ | ∃ (G : ℕ) (u : Fin G → Set.Ico (-1 : ℝ) 1) (γ : Fin G → ℝ) (lam : ℝ),
    0 < G ∧ GridSBLFeasible A G u γ lam ∧ t = dictOptSBLCost A R u γ lam}

/-- Definitional expansion of `dictOptSBLCostSetPos`. -/
theorem dictOptSBLCostSetPos_def {M : ℕ} (A : UniformGridArray M)
    (R : Matrix (Fin M) (Fin M) ℂ) :
    dictOptSBLCostSetPos A R = {t : ℝ | ∃ (G : ℕ) (u : Fin G → Set.Ico (-1 : ℝ) 1)
      (γ : Fin G → ℝ) (lam : ℝ),
      0 < G ∧ GridSBLFeasible A G u γ lam ∧ t = dictOptSBLCost A R u γ lam} := by
  rfl

/-- Membership characterization for `dictOptSBLCostSetPos`. -/
@[simp, grind =]
theorem mem_dictOptSBLCostSetPos_iff {M : ℕ} (A : UniformGridArray M)
    (R : Matrix (Fin M) (Fin M) ℂ) (t : ℝ) :
    t ∈ dictOptSBLCostSetPos A R ↔
      ∃ (G : ℕ) (u : Fin G → Set.Ico (-1 : ℝ) 1) (γ : Fin G → ℝ) (lam : ℝ),
        0 < G ∧ GridSBLFeasible A G u γ lam ∧ t = dictOptSBLCost A R u γ lam := by
  rfl

/-- Every feasible objective value for `0 < G` lies in `dictOptSBLCostSet A R`. -/
theorem dictOptSBLCostSetPos_subset_dictOptSBLCostSet {M : ℕ} (A : UniformGridArray M)
    (R : Matrix (Fin M) (Fin M) ℂ) : dictOptSBLCostSetPos A R ⊆ dictOptSBLCostSet A R := by
  rintro t ⟨G, u, γ, lam, _, hfeas, rfl⟩
  exact ⟨G, u, γ, lam, hfeas, rfl⟩

end DictionaryOptimizedSBL

/-! ### 3. Gaussian Negative Log-Likelihood Bounds and Continuity -/

section LikelihoodBounds

/-- Evaluation of `gaussNegLogLik R R` when `R.PosDef`: `Real.log (Complex.re R.det) + M`. -/
theorem gaussNegLogLik_self {M : ℕ} {R : Matrix (Fin M) (Fin M) ℂ} (hR : R.PosDef) :
    gaussNegLogLik R R = Real.log (Complex.re R.det) + M := by
  rw [gaussNegLogLik_def]
  have hunit : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit
  rw [Matrix.nonsing_inv_mul R hunit, Matrix.trace_one, Fintype.card_fin, Complex.natCast_re]

/-- Global lower bound on `gaussNegLogLik C R` for positive-definite `C` and `R`:
`Real.log (Complex.re R.det) + M ≤ gaussNegLogLik C R`. -/
theorem gaussNegLogLik_ge_log_det_add_card {M : ℕ} {C R : Matrix (Fin M) (Fin M) ℂ}
    (hC : C.PosDef) (hR : R.PosDef) :
    Real.log (Complex.re R.det) + M ≤ gaussNegLogLik C R := by
  have htan := Matrix.re_log_det_le_add_re_trace_mul_sub hC hR
  have hunit : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC.isUnit
  have htr : Complex.re (C⁻¹ * (R - C)).trace = Complex.re (C⁻¹ * R).trace - M := by
    rw [Matrix.mul_sub, Matrix.nonsing_inv_mul C hunit, Matrix.trace_sub, Matrix.trace_one,
      Fintype.card_fin, Complex.sub_re, Complex.natCast_re]
  rw [gaussNegLogLik_def]
  linarith

/-- Strict lower bound on `gaussNegLogLik C R` when `C` and `R` are distinct positive-definite
matrices: `Real.log (Complex.re R.det) + M < gaussNegLogLik C R`. -/
theorem gaussNegLogLik_gt_log_det_add_card {M : ℕ} {C R : Matrix (Fin M) (Fin M) ℂ}
    (hC : C.PosDef) (hR : R.PosDef) (hne : C ≠ R) :
    Real.log (Complex.re R.det) + M < gaussNegLogLik C R := by
  have htan := Matrix.re_log_det_lt_add_re_trace_mul_sub hC hR hne
  have hunit : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC.isUnit
  have htr : Complex.re (C⁻¹ * (R - C)).trace = Complex.re (C⁻¹ * R).trace - M := by
    rw [Matrix.mul_sub, Matrix.nonsing_inv_mul C hunit, Matrix.trace_sub, Matrix.trace_one,
      Fintype.card_fin, Complex.sub_re, Complex.natCast_re]
  rw [gaussNegLogLik_def]
  linarith

/-- Exact global-minimum characterization of `gaussNegLogLik · R` on positive-definite matrices. -/
theorem gaussNegLogLik_eq_log_det_add_card_iff {M : ℕ} {C R : Matrix (Fin M) (Fin M) ℂ}
    (hC : C.PosDef) (hR : R.PosDef) :
    gaussNegLogLik C R = Real.log (Complex.re R.det) + M ↔ C = R := by
  constructor
  · intro heq
    by_contra hne
    exact (gaussNegLogLik_gt_log_det_add_card hC hR hne).ne' heq
  · rintro rfl
    exact gaussNegLogLik_self hR

/-- Specialization of `gaussNegLogLik_ge_log_det_add_card` to `R = 1`:
`(M : ℝ) ≤ gaussNegLogLik C 1`. -/
theorem gaussNegLogLik_ge_card_one {M : ℕ} {C : Matrix (Fin M) (Fin M) ℂ} (hC : C.PosDef) :
    (M : ℝ) ≤ gaussNegLogLik C 1 := by
  have h := gaussNegLogLik_ge_log_det_add_card hC (Matrix.PosDef.one (n := Fin M) (R := ℂ))
  simpa using h

/-- Strict specialization of `gaussNegLogLik_gt_log_det_add_card` to `R = 1` when `C ≠ 1`. -/
theorem gaussNegLogLik_gt_card_one {M : ℕ} {C : Matrix (Fin M) (Fin M) ℂ} (hC : C.PosDef)
    (hne : C ≠ 1) : (M : ℝ) < gaussNegLogLik C 1 := by
  have h := gaussNegLogLik_gt_log_det_add_card hC (Matrix.PosDef.one (n := Fin M) (R := ℂ)) hne
  simpa using h

/-- Evaluation `gaussNegLogLik 1 1 = M`. -/
theorem gaussNegLogLik_one_one {M : ℕ} :
    gaussNegLogLik (1 : Matrix (Fin M) (Fin M) ℂ) 1 = M := by
  have h := gaussNegLogLik_self (Matrix.PosDef.one (n := Fin M) (R := ℂ))
  simpa using h

private lemma continuousAt_gaussNegLogLik {M : ℕ} {γ : ℝ → Matrix (Fin M) (Fin M) ℂ}
    (hγ : Continuous γ) (hPD0 : (γ 0).PosDef) (R : Matrix (Fin M) (Fin M) ℂ) :
    ContinuousAt (fun t ↦ gaussNegLogLik (γ t) R) 0 := by
  have hdet_cont : Continuous (fun t ↦ (γ t).det) := Continuous.matrix_det hγ
  have hre_det_cont : Continuous (fun t ↦ Complex.re (γ t).det) :=
    Complex.continuous_re.comp hdet_cont
  have hlog : ContinuousAt (fun t ↦ Real.log (Complex.re (γ t).det)) 0 :=
    hre_det_cont.continuousAt.log hPD0.complex_re_det_pos.ne'
  have hdet0 : (γ 0).det ≠ 0 := by
    intro h0
    have hre := hPD0.complex_re_det_pos
    rw [h0, Complex.zero_re] at hre
    exact lt_irrefl 0 hre
  have hinv : ContinuousAt (fun t ↦ (γ t)⁻¹) 0 :=
    hγ.continuousAt.matrix_inv hdet0
  have hmul : ContinuousAt (fun t ↦ (γ t)⁻¹ * R) 0 := hinv.mul continuousAt_const
  have htr : ContinuousAt (fun t ↦ Complex.re ((γ t)⁻¹ * R).trace) 0 := by
    have htr_cont : Continuous (fun X : Matrix (Fin M) (Fin M) ℂ ↦ Complex.re X.trace) :=
      Complex.continuous_re.comp continuous_id.matrix_trace
    exact htr_cont.continuousAt.comp hmul
  have hfun : (fun t ↦ gaussNegLogLik (γ t) R) =
      fun t ↦ Real.log (Complex.re (γ t).det) + Complex.re ((γ t)⁻¹ * R).trace := by
    ext t
    rw [gaussNegLogLik_def]
  rw [hfun]
  exact Filter.Tendsto.add hlog htr

end LikelihoodBounds

/-! ### 4. Theorem 1: Equivalence with Classical Unconditional MLE (Appendix B) -/

section ClassicalMLEEquivalence

private lemma posSemidef_toeplitzFromFirstRow_steering_sum {M K : ℕ} (A : UniformGridArray M)
    (u : Fin K → ℝ) {p : Fin K → ℝ} (hp : ∀ k, 0 ≤ p k) :
    let v : Fin A.aperture → ℂ :=
      fun d ↦ ∑ k : Fin K, (p k : ℂ) * Complex.exp ((d : ℂ) * Real.pi * Complex.I * u k)
    (Matrix.toeplitzFromFirstRow A.aperture v).PosSemidef := by
  intro v
  have hula := structCovMat_steering_sum_eq (ulaGridArray A.aperture A.aperture_pos) u p
  dsimp only at hula
  change _ = structCovMat (ulaGridArray A.aperture A.aperture_pos) v at hula
  rw [structCovMat_ulaGridArray A.aperture_pos v] at hula
  rw [← hula]
  have hD : (Matrix.diagonal (fun k ↦ (p k : ℂ))).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun k ↦ Complex.zero_le_real.mpr (hp k)
  exact hD.mul_mul_conjTranspose_same _

private lemma sInf_eq_sInf_of_subset_of_approx {S₁ S₂ : Set ℝ} (hsub : S₂ ⊆ S₁)
    (happrox : ∀ x ∈ S₁, ∀ δ : ℝ, 0 < δ → ∃ y ∈ S₂, y < x + δ) : sInf S₁ = sInf S₂ := by
  by_cases hne : S₁.Nonempty
  · by_cases hbdd : BddBelow S₁
    · have ⟨x₀, hx₀⟩ := hne
      obtain ⟨y₀, hy₀, _⟩ := happrox x₀ hx₀ 1 zero_lt_one
      have hne₂ : S₂.Nonempty := ⟨y₀, hy₀⟩
      refine le_antisymm (csInf_le_csInf hbdd hne₂ hsub) (le_csInf hne fun x hx ↦ ?_)
      refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
      obtain ⟨y, hy, hlt⟩ := happrox x hx δ hδ
      exact lt_of_le_of_lt (csInf_le (hbdd.mono hsub) hy) hlt
    · have hnotbdd₂ : ¬ BddBelow S₂ := by
        rintro ⟨b, hb⟩
        apply hbdd
        refine ⟨b - 1, fun x hx ↦ ?_⟩
        by_contra! hlt
        obtain ⟨y, hy, hlt'⟩ := happrox x hx 1 zero_lt_one
        exact absurd (hb hy) (not_le.mpr (by linarith))
      rw [Real.sInf_of_not_bddBelow hbdd, Real.sInf_of_not_bddBelow hnotbdd₂]
  · have hS₁ : S₁ = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hS₂ : S₂ = ∅ := Set.subset_empty_iff.mp (hS₁ ▸ hsub)
    rw [hS₁, hS₂]

/-- **Forward domain inclusion (`\mathcal{D}_1 \subseteq \mathcal{D}_2`)**: every feasible
classical unconditional MLE parameter tuple `(K, θ, p, lam)` produces a feasible structured
covariance vector `v` with the exact same covariance matrix and objective value. -/
theorem exists_structCov_of_uncondMLE {M K : ℕ} (A : UniformGridArray M)
    (R : Matrix (Fin M) (Fin M) ℂ) {θ : Fin K → Set.Ico (-Real.pi / 2) (Real.pi / 2)}
    {p : Fin K → ℝ} {lam : ℝ} (hfeas : UncondMLEFeasible A K θ p lam) :
    ∃ v : Fin A.aperture → ℂ,
      StructCovFeasible A v lam ∧
      structCovMat A v + (lam : ℂ) • 1 = uncondMLECov A θ p lam ∧
      structCovMLECost A R v lam = uncondMLECost A R θ p lam := by
  rw [uncondMLEFeasible_def] at hfeas
  rcases hfeas with ⟨hp, hlam, hPD⟩
  let u : Fin K → ℝ := fun k ↦ (angleDirEquiv (θ k)).1
  let v : Fin A.aperture → ℂ :=
    fun d ↦ ∑ k : Fin K, (p k : ℂ) * Complex.exp ((d : ℂ) * Real.pi * Complex.I * u k)
  have hT_psd : (Matrix.toeplitzFromFirstRow A.aperture v).PosSemidef :=
    posSemidef_toeplitzFromFirstRow_steering_sum A u fun k ↦ (hp k).le
  have hcov : structCovMat A v + (lam : ℂ) • 1 = uncondMLECov A θ p lam := by
    rw [uncondMLECov_eq_sblCov_dictionaryMatrix, sblCov_def]
    congr 1
    exact (structCovMat_steering_sum_eq A u p).symm
  refine ⟨v, (structCovFeasible_def _ _ _).mpr ⟨hT_psd, hlam, ?_⟩, hcov, ?_⟩
  · simpa only [hcov] using hPD
  · rw [structCovMLECost_def, uncondMLECost_def, hcov]

/-- Every objective value in `uncondMLECostSet A R` lies in `structCovMLECostSet A R`. -/
theorem uncondMLECostSet_subset_structCovMLECostSet {M : ℕ} (A : UniformGridArray M)
    (R : Matrix (Fin M) (Fin M) ℂ) : uncondMLECostSet A R ⊆ structCovMLECostSet A R := by
  rintro t ⟨K, θ, p, lam, _, hfeas, rfl⟩
  obtain ⟨v, hS_feas, _, hcost⟩ := exists_structCov_of_uncondMLE A R hfeas
  exact ⟨v, lam, hS_feas, hcost.symm⟩

private lemma exists_uncondMLE_core {M : ℕ} (A : UniformGridArray M)
    (R : Matrix (Fin M) (Fin M) ℂ) {v : Fin A.aperture → ℂ} {lam : ℝ}
    (hfeas : StructCovFeasible A v lam) :
    ∃ (K : ℕ) (θ : Fin K → Set.Ico (-Real.pi / 2) (Real.pi / 2)) (p : Fin K → ℝ) (lam' : ℝ),
      K < A.aperture ∧ Function.Injective θ ∧ UncondMLEFeasible A K θ p lam' ∧
      uncondMLECov A θ p lam' = structCovMat A v + (lam : ℂ) • 1 ∧
      uncondMLECost A R θ p lam' = structCovMLECost A R v lam ∧
      ((∀ c : ℝ, Matrix.toeplitzFromFirstRow A.aperture v ≠ (c : ℂ) • 1) → 0 < K) := by
  rw [structCovFeasible_def] at hfeas
  rcases hfeas with ⟨hT_psd, hlam, hPD⟩
  set T : Matrix (Fin A.aperture) (Fin A.aperture) ℂ := Matrix.toeplitzFromFirstRow A.aperture v
  have hT_toep : T.IsToeplitz := Matrix.isToeplitz_toeplitzFromFirstRow v
  obtain ⟨lam₀, K, p, z, hlam₀, hK_lt, hp_pos, hz_inj, hz_norm, hT_eq⟩ :=
    Matrix.exists_noise_plus_vandermonde_decomposition A.aperture_pos hT_toep hT_psd
  choose u hu_mem hu_exp using
    fun k ↦ (Matrix.existsUnique_mem_Ico_exp_neg_pi_mul_I (hz_norm k)).exists
  let θ : Fin K → Set.Ico (-Real.pi / 2) (Real.pi / 2) := fun k ↦ angleDirEquiv.symm ⟨u k, hu_mem k⟩
  have hθ_inj : Function.Injective θ := by
    intro k₁ k₂ hθ_eq
    have hu_eq : u k₁ = u k₂ := by
      have h := congrArg (fun x ↦ (angleDirEquiv x).1) hθ_eq
      simpa [θ] using h
    apply hz_inj
    rw [← hu_exp k₁, ← hu_exp k₂, hu_eq]
  have hstruct : structCovMat A v =
      dictionaryMatrix (realPositions A) u * Matrix.diagonal (fun k ↦ (p k : ℂ)) *
        (dictionaryMatrix (realPositions A) u)ᴴ + (lam₀ : ℂ) • 1 := by
    let idx : Fin M → Fin A.aperture := fun i ↦ ⟨A.pos i, A.pos_lt i⟩
    have hidx_inj : Function.Injective idx := by
      intro i j hij
      exact A.strictMono.injective (congrArg Fin.val hij)
    have hsub : structCovMat A v = T.submatrix idx idx :=
      structCovMat_eq_submatrix_toeplitzFromFirstRow A v
    have hsum_eq :
        dictionaryMatrix (realPositions A) u * Matrix.diagonal (fun k ↦ (p k : ℂ)) *
          (dictionaryMatrix (realPositions A) u)ᴴ =
        (∑ k : Fin K, (p k : ℂ) • Matrix.vecMulVec (Matrix.toeplitzSteeringVec A.aperture (z k))
          (star (Matrix.toeplitzSteeringVec A.aperture (z k)))).submatrix idx idx := by
      ext i j
      rw [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, dictionaryMatrix_apply,
        steeringVec_apply, realPositions_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        Matrix.toeplitzSteeringVec_apply, Pi.star_apply, smul_eq_mul, idx]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← hu_exp k, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      push_cast
      have h1 : Complex.exp ((A.pos i : ℂ) * (-(u k : ℂ) * Real.pi * Complex.I)) =
          Complex.exp (-(A.pos i : ℂ) * Real.pi * Complex.I * u k) := by
        congr 1; ring
      have h2 : Complex.exp ((A.pos j : ℂ) * (-(u k : ℂ) * Real.pi * Complex.I)) =
          Complex.exp (-(A.pos j : ℂ) * Real.pi * Complex.I * u k) := by
        congr 1; ring
      rw [h1, h2]
      ring
    have honesub :
        ((lam₀ : ℂ) • (1 : Matrix (Fin A.aperture) (Fin A.aperture) ℂ)).submatrix idx idx =
          (lam₀ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · have hne : idx i ≠ idx j := fun h ↦ hij (hidx_inj h)
        simp [hij, hne]
    rw [hsub, hT_eq]
    simp only [Matrix.submatrix_add, Pi.add_apply]
    rw [honesub, hsum_eq, add_comm]
  have hcov : uncondMLECov A θ p (lam₀ + lam) = structCovMat A v + (lam : ℂ) • 1 := by
    have hu_eq : (fun k ↦ (angleDirEquiv (θ k)).1) = u := by
      ext k; simp [θ]
    rw [uncondMLECov_eq_sblCov_dictionaryMatrix, hu_eq, sblCov_def, hstruct, add_assoc]
    congr 1
    rw [← add_smul, Complex.ofReal_add]
  have hnoniso : (∀ c : ℝ, T ≠ (c : ℂ) • 1) → 0 < K := by
    intro hne
    by_contra hK0
    have hKeq : K = 0 := Nat.eq_zero_of_not_pos hK0
    subst hKeq
    apply hne lam₀
    simpa using hT_eq
  refine ⟨K, θ, p, lam₀ + lam, hK_lt, hθ_inj, ⟨hp_pos, add_nonneg hlam₀ hlam, ?_⟩, hcov, ?_,
    hnoniso⟩
  · simpa only [hcov] using hPD
  · rw [uncondMLECost_def, structCovMLECost_def, hcov]

/-- **Reverse domain inclusion (`\mathcal{D}_2 \subseteq \mathcal{D}_1`, allowing `K = 0`)**:
every feasible structured covariance parameter `(v, lam)` arises from a feasible classical
unconditional MLE tuple `(K, θ, p, lam')` with `0 ≤ K < A.aperture` and distinct angles `θ`. -/
theorem exists_uncondMLE_of_structCov {M : ℕ} (A : UniformGridArray M)
    (R : Matrix (Fin M) (Fin M) ℂ) {v : Fin A.aperture → ℂ} {lam : ℝ}
    (hfeas : StructCovFeasible A v lam) :
    ∃ (K : ℕ) (θ : Fin K → Set.Ico (-Real.pi / 2) (Real.pi / 2)) (p : Fin K → ℝ) (lam' : ℝ),
      K < A.aperture ∧ Function.Injective θ ∧ UncondMLEFeasible A K θ p lam' ∧
      uncondMLECov A θ p lam' = structCovMat A v + (lam : ℂ) • 1 ∧
      uncondMLECost A R θ p lam' = structCovMLECost A R v lam := by
  obtain ⟨K, θ, p, lam', hK_lt, hθ_inj, hU, hcov, hcost, _⟩ := exists_uncondMLE_core A R hfeas
  exact ⟨K, θ, p, lam', hK_lt, hθ_inj, hU, hcov, hcost⟩

/-- Every objective value in `structCovMLECostSet A R` lies in `uncondMLECostSet A R`. -/
theorem structCovMLECostSet_subset_uncondMLECostSet {M : ℕ} (A : UniformGridArray M)
    (R : Matrix (Fin M) (Fin M) ℂ) : structCovMLECostSet A R ⊆ uncondMLECostSet A R := by
  rintro t ⟨v, lam, hfeas, rfl⟩
  obtain ⟨K, θ, p, lam', hK_lt, _, hU, _, hcost⟩ := exists_uncondMLE_of_structCov A R hfeas
  exact ⟨K, θ, p, lam', hK_lt, hU, hcost.symm⟩

/-- **Repaired Theorem 1 (`\label{thm:mleeqprop}` with `0 ≤ K < M_apt`)**: the feasible objective
value sets of the structured covariance MLE and unconditional MLE over
`0 ≤ K < A.aperture` are identical. -/
theorem structCovMLECostSet_eq_uncondMLECostSet {M : ℕ} (A : UniformGridArray M)
    (R : Matrix (Fin M) (Fin M) ℂ) : structCovMLECostSet A R = uncondMLECostSet A R :=
  Set.Subset.antisymm (structCovMLECostSet_subset_uncondMLECostSet A R)
    (uncondMLECostSet_subset_structCovMLECostSet A R)

/-- Equality of infima for Theorem 1 with `0 ≤ K < A.aperture`. -/
theorem sInf_structCovMLECostSet_eq_sInf_uncondMLECostSet {M : ℕ} (A : UniformGridArray M)
    (R : Matrix (Fin M) (Fin M) ℂ) :
    sInf (structCovMLECostSet A R) = sInf (uncondMLECostSet A R) := by
  rw [structCovMLECostSet_eq_uncondMLECostSet]

/-- Global minimum attainment equivalence for Theorem 1 with `0 ≤ K < A.aperture`. -/
theorem isLeast_structCov_iff_isLeast_uncondMLE {M : ℕ} (A : UniformGridArray M)
    (R : Matrix (Fin M) (Fin M) ℂ) (t : ℝ) :
    IsLeast (structCovMLECostSet A R) t ↔ IsLeast (uncondMLECostSet A R) t := by
  rw [structCovMLECostSet_eq_uncondMLECostSet]

/-- Existence of a global minimizer agrees between structured covariance MLE and classical
unconditional MLE over `0 ≤ K < A.aperture`. -/
theorem exists_globalMin_structCov_iff_exists_globalMin_uncondMLE {M : ℕ} (A : UniformGridArray M)
    (R : Matrix (Fin M) (Fin M) ℂ) :
    (∃ t, IsLeast (structCovMLECostSet A R) t) ↔ (∃ t, IsLeast (uncondMLECostSet A R) t) := by
  rw [structCovMLECostSet_eq_uncondMLECostSet]

/-- **Theorem 1 infimum equivalence under `0 < K < M_apt`**: whenever `2 ≤ A.aperture`, the
infimum over `structCovMLECostSet A R` equals the infimum over `uncondMLECostSetPos A R`. -/
theorem sInf_structCovMLECostSet_eq_sInf_uncondMLECostSetPos {M : ℕ} (A : UniformGridArray M)
    (hApt : 2 ≤ A.aperture) (R : Matrix (Fin M) (Fin M) ℂ) :
    sInf (structCovMLECostSet A R) = sInf (uncondMLECostSetPos A R) := by
  refine sInf_eq_sInf_of_subset_of_approx
    ((uncondMLECostSetPos_subset_uncondMLECostSet A R).trans
      (uncondMLECostSet_subset_structCovMLECostSet A R)) ?_
  rintro x ⟨v, lam, hfeas, rfl⟩ δ hδ
  obtain ⟨K, θ, p, lam', hK_lt, _, hU_feas, hcov, hcost⟩ := exists_uncondMLE_of_structCov A R hfeas
  by_cases hK_pos : 0 < K
  · exact ⟨structCovMLECost A R v lam,
      ⟨K, θ, p, lam', hK_pos, hK_lt, hU_feas, hcost.symm⟩, by linarith⟩
  · have hK0 : K = 0 := Nat.eq_zero_of_not_pos hK_pos
    subst hK0
    have hU_PD : (uncondMLECov A θ p lam').PosDef := hU_feas.2.2
    have hU_eq : uncondMLECov A θ p lam' = (lam' : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
      have h0 : parametricDict (realPositions A) (fun k : Fin 0 ↦ (θ k).1) *
          Matrix.diagonal (fun k : Fin 0 ↦ (p k : ℂ)) *
          (parametricDict (realPositions A) (fun k : Fin 0 ↦ (θ k).1))ᴴ = 0 := by
        ext i j
        simp [Matrix.mul_apply]
      rw [uncondMLECov_def, h0, zero_add]
    let θ₁ : Fin 1 → Set.Ico (-Real.pi / 2) (Real.pi / 2) :=
      fun _ ↦ ⟨0, by constructor <;> linarith [Real.pi_pos]⟩
    by_cases hM : M = 0
    · subst hM
      let p₁ : Fin 1 → ℝ := fun _ ↦ 1
      have hcov₁ : uncondMLECov A θ₁ p₁ 0 = uncondMLECov A θ p lam' := Subsingleton.elim _ _
      have hfeas₁ : UncondMLEFeasible A 1 θ₁ p₁ 0 :=
        ⟨fun _ ↦ zero_lt_one, le_rfl, hcov₁ ▸ hU_PD⟩
      refine ⟨uncondMLECost A R θ₁ p₁ 0,
        ⟨1, θ₁, p₁, 0, Nat.one_pos, by omega, hfeas₁, rfl⟩, ?_⟩
      rw [uncondMLECost_def, hcov₁, ← hcost, uncondMLECost_def]
      linarith
    · have hM_pos : 0 < M := Nat.pos_of_ne_zero hM
      have hlam'_pos : 0 < lam' := by
        let e₀ : Fin M → ℂ := Pi.single ⟨0, hM_pos⟩ 1
        have he₀ : e₀ ≠ 0 := by
          intro h
          have h0 : e₀ ⟨0, hM_pos⟩ = 0 := congrFun h _
          simp [e₀] at h0
        have hpos := hU_PD.re_dotProduct_pos he₀
        have hval : Complex.re (star e₀ ⬝ᵥ uncondMLECov A θ p lam' *ᵥ e₀) = lam' := by
          rw [hU_eq, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
            smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
          have hdot : star e₀ ⬝ᵥ e₀ = 1 := by simp [e₀]
          rw [hdot, Complex.one_re, Complex.one_im]
          ring
        simpa [hval] using hpos
      let Φ₁ : Matrix (Fin M) (Fin 1) ℂ :=
        parametricDict (realPositions A) (fun k ↦ (θ₁ k).1)
      let γ : ℝ → Matrix (Fin M) (Fin M) ℂ :=
        fun ε ↦ uncondMLECov A θ₁ (fun _ ↦ ε) (lam' - ε)
      have hγ_eq : ∀ ε : ℝ, γ ε = (ε : ℂ) • (Φ₁ * Φ₁ᴴ) + ((lam' - ε : ℝ) : ℂ) • 1 := by
        intro ε
        dsimp only [γ]
        rw [uncondMLECov_def]
        congr 1
        have hD : Matrix.diagonal (fun _ : Fin 1 ↦ (ε : ℂ)) = (ε : ℂ) • 1 := by
          ext i j
          fin_cases i; fin_cases j; simp
        rw [hD, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      have hγ_cont : Continuous γ := by
        refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
        have hcomp : (fun ε : ℝ ↦ γ ε i j) =
            fun ε : ℝ ↦ (ε : ℂ) * (Φ₁ * Φ₁ᴴ) i j +
              ((lam' - ε : ℝ) : ℂ) * (1 : Matrix (Fin M) (Fin M) ℂ) i j := by
          ext ε
          simp [hγ_eq ε]
        rw [hcomp]
        exact (Complex.continuous_ofReal.mul continuous_const).add
          ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
            continuous_const)
      have hγ0 : γ 0 = uncondMLECov A θ p lam' := by
        rw [hγ_eq 0, hU_eq]
        simp
      have hPD0 : (γ 0).PosDef := hγ0 ▸ hU_PD
      have hcont0 : ContinuousAt (fun ε ↦ gaussNegLogLik (γ ε) R) 0 :=
        continuousAt_gaussNegLogLik hγ_cont hPD0 R
      have hlim_nhds :
          (fun ε ↦ gaussNegLogLik (γ ε) R) ⁻¹' Set.Iio (structCovMLECost A R v lam + δ) ∈
            𝓝 (0 : ℝ) := by
        refine hcont0.preimage_mem_nhds (Iio_mem_nhds ?_)
        have hval0 : gaussNegLogLik (γ 0) R = structCovMLECost A R v lam := by
          rw [hγ0, ← hcost, uncondMLECost_def]
        linarith
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hlim_nhds
      let ε : ℝ := min (r / 2) (lam' / 2)
      have hε_pos : 0 < ε := lt_min (half_pos hr_pos) (half_pos hlam'_pos)
      have hε_lt_r : ε < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos)
      have hε_lt_lam' : ε < lam' := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hlam'_pos)
      have hε_ball : ε ∈ Metric.ball (0 : ℝ) r := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]
        exact hε_lt_r
      have hfeas_ε : UncondMLEFeasible A 1 θ₁ (fun _ ↦ ε) (lam' - ε) :=
        ⟨fun _ ↦ hε_pos, sub_nonneg.mpr hε_lt_lam'.le,
          posDef_uncondMLECov_of_pos A θ₁ (fun _ ↦ hε_pos.le) (sub_pos.mpr hε_lt_lam')⟩
      refine ⟨uncondMLECost A R θ₁ (fun _ ↦ ε) (lam' - ε),
        ⟨1, θ₁, fun _ ↦ ε, lam' - ε, Nat.one_pos, by omega, hfeas_ε, rfl⟩, ?_⟩
      exact hr_sub hε_ball

/-- **Non-isotropic attainment under `0 < K < M_apt`**: if `(v, lam)` is feasible for structured
covariance MLE and `Matrix.toeplitzFromFirstRow A.aperture v` is not a scalar multiple of the
identity, then it is realized in `uncondMLECostSetPos A R` with `0 < K < A.aperture`. -/
theorem exists_uncondMLE_pos_of_structCov_nonIsotropic {M : ℕ} (A : UniformGridArray M)
    (R : Matrix (Fin M) (Fin M) ℂ) {v : Fin A.aperture → ℂ} {lam : ℝ}
    (hfeas : StructCovFeasible A v lam)
    (hnoniso : ∀ c : ℝ, Matrix.toeplitzFromFirstRow A.aperture v ≠ (c : ℂ) • 1) :
    ∃ (K : ℕ) (θ : Fin K → Set.Ico (-Real.pi / 2) (Real.pi / 2)) (p : Fin K → ℝ) (lam' : ℝ),
      0 < K ∧ K < A.aperture ∧ Function.Injective θ ∧ UncondMLEFeasible A K θ p lam' ∧
      uncondMLECov A θ p lam' = structCovMat A v + (lam : ℂ) • 1 ∧
      uncondMLECost A R θ p lam' = structCovMLECost A R v lam := by
  obtain ⟨K, θ, p, lam', hK_lt, hθ_inj, hU, hcov, hcost, hpos⟩ :=
    exists_uncondMLE_core A R hfeas
  exact ⟨K, θ, p, lam', hpos hnoniso, hK_lt, hθ_inj, hU, hcov, hcost⟩

/-- **Non-isotropic global minimum attainment for `eq:mlcostKopt`**: any non-isotropic global
minimizer `(vStar, lamStar)` of `structCovMLECost A R` yields a global minimizer of
`uncondMLECostSetPos A R` (`0 < K < A.aperture`) achieving the exact same minimum cost. -/
theorem globalMin_uncondMLE_pos_of_nonIsotropic {M : ℕ} (A : UniformGridArray M)
    (R : Matrix (Fin M) (Fin M) ℂ) {vStar : Fin A.aperture → ℂ} {lamStar : ℝ}
    (hfeas : StructCovFeasible A vStar lamStar)
    (hmin : IsLeast (structCovMLECostSet A R) (structCovMLECost A R vStar lamStar))
    (hnoniso : ∀ c : ℝ, Matrix.toeplitzFromFirstRow A.aperture vStar ≠ (c : ℂ) • 1) :
    ∃ (K : ℕ) (θ : Fin K → Set.Ico (-Real.pi / 2) (Real.pi / 2)) (p : Fin K → ℝ) (lam' : ℝ),
      0 < K ∧ K < A.aperture ∧ UncondMLEFeasible A K θ p lam' ∧
      IsLeast (uncondMLECostSetPos A R) (uncondMLECost A R θ p lam') ∧
      uncondMLECost A R θ p lam' = structCovMLECost A R vStar lamStar := by
  obtain ⟨K, θ, p, lam', hK_pos, hK_lt, _, hU, _, hcost⟩ :=
    exists_uncondMLE_pos_of_structCov_nonIsotropic A R hfeas hnoniso
  refine ⟨K, θ, p, lam', hK_pos, hK_lt, hU, ⟨?_, ?_⟩, hcost⟩
  · exact ⟨K, θ, p, lam', hK_pos, hK_lt, hU, rfl⟩
  · rintro t ht
    rw [hcost]
    exact hmin.2 (uncondMLECostSet_subset_structCovMLECostSet A R
      (uncondMLECostSetPos_subset_uncondMLECostSet A R ht))

/-- **Source Erratum Counterexample (Strict `0 < K < M_apt` Unattained Global Minimum)**:
For a 2-element ULA (`A = ulaGridArray 2`), snapshots
`Y = ![![(Real.sqrt 2 : ℂ), 0], ![0, (Real.sqrt 2 : ℂ)]]`, and sample covariance
`R = sampleCov Y = 1`, the structured covariance MLE attains global minimum `2` at
`(v, lam) = (0, 1)` (corresponding to `K = 0` sources), while `inf = 2` is strictly smaller than
`uncondMLECost A R θ p lam` for every feasible tuple with `0 < K < 2` (`K = 1`). -/
theorem errata_thm_mleeqprop_strict_pos_counterexample :
    let A : UniformGridArray 2 := ulaGridArray 2 (by norm_num)
    let Y : Fin 2 → Fin 2 → ℂ := ![![(Real.sqrt 2 : ℂ), 0], ![0, (Real.sqrt 2 : ℂ)]]
    let R : Matrix (Fin 2) (Fin 2) ℂ := sampleCov Y
    R = 1 ∧ R.PosDef ∧ StructCovFeasible A 0 1 ∧
      IsLeast (structCovMLECostSet A R) 2 ∧ structCovMLECost A R 0 1 = 2 ∧
      sInf (uncondMLECostSetPos A R) = 2 ∧
      (∀ (K : ℕ) (θ : Fin K → Set.Ico (-Real.pi / 2) (Real.pi / 2)) (p : Fin K → ℝ) (lam : ℝ),
        0 < K → K < A.aperture → UncondMLEFeasible A K θ p lam →
          2 < uncondMLECost A R θ p lam) := by
  intro A Y R
  have hR_eq : R = 1 := by
    ext i j
    have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    rw [show R = sampleCov Y from rfl, sampleCov_def]
    fin_cases i <;> fin_cases j <;>
      simp [Y, Fin.sum_univ_two, Matrix.vecMulVec, hsq]
  have hR_PD : R.PosDef := hR_eq ▸ (Matrix.PosDef.one (n := Fin 2) (R := ℂ))
  have hfeas0 : StructCovFeasible A 0 1 :=
    structCovFeasible_of_pos A
      (toeplitzFromFirstRow_zero A.aperture ▸ Matrix.PosSemidef.zero) zero_lt_one
  have hcost0 : structCovMLECost A R 0 1 = 2 := by
    rw [structCovMLECost_def, structCovMat_zero, zero_add, Complex.ofReal_one, one_smul, hR_eq]
    simpa using (gaussNegLogLik_one_one (M := 2))
  have hleast : IsLeast (structCovMLECostSet A R) 2 := by
    refine ⟨⟨0, 1, hfeas0, hcost0.symm⟩, ?_⟩
    rintro t ⟨v, lam, hv, rfl⟩
    rw [structCovMLECost_def, hR_eq]
    have h2 := gaussNegLogLik_ge_card_one (M := 2) (structCovFeasible_def _ _ _ |>.mp hv).2.2
    simpa using h2
  have hsInf : sInf (uncondMLECostSetPos A R) = 2 := by
    rw [← sInf_structCovMLECostSet_eq_sInf_uncondMLECostSetPos A (by simp [A]) R]
    exact hleast.csInf_eq
  refine ⟨hR_eq, hR_PD, hfeas0, hleast, hcost0, hsInf, ?_⟩
  intro K θ p lam hK_pos hK_lt hU_feas
  have hK1 : K = 1 := by
    have : K < 2 := by simpa [A] using hK_lt
    omega
  subst hK1
  have hne1 : uncondMLECov A θ p lam ≠ 1 := by
    intro h1
    have h01 := congrFun (congrFun h1 0) 1
    have h1_01 : (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by simp
    have hcov_01 : uncondMLECov A θ p lam 0 1 =
        (p 0 : ℂ) * steeringVec (realPositions A) (Real.sin (θ 0).1) 0 *
          star (steeringVec (realPositions A) (Real.sin (θ 0).1) 1) := by
      rw [uncondMLECov_def, Matrix.add_apply, Matrix.smul_apply, h1_01, smul_zero, add_zero,
        Matrix.mul_apply, Fin.sum_univ_one]
      simp [Matrix.mul_diagonal, parametricDict_apply]
      ring
    have hp0 : (p 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hU_feas.1 0).ne'
    have hs0 : steeringVec (realPositions A) (Real.sin (θ 0).1) 0 ≠ 0 := by
      rw [steeringVec_apply]; exact Complex.exp_ne_zero _
    have hs1 : star (steeringVec (realPositions A) (Real.sin (θ 0).1) 1) ≠ 0 := by
      rw [steeringVec_apply, star_ne_zero]; exact Complex.exp_ne_zero _
    rw [hcov_01, h1_01] at h01
    exact mul_ne_zero (mul_ne_zero hp0 hs0) hs1 h01
  rw [uncondMLECost_def, hR_eq]
  simpa using gaussNegLogLik_gt_card_one (M := 2) hU_feas.2.2 hne1

/-- **Source Erratum Counterexample (`M_apt = 1` Empty Domain)**: when `A = ulaGridArray 1`,
`A.aperture = 1`, so `{K : ℕ | 0 < K ∧ K < A.aperture}` is empty, `uncondMLECostSetPos A R = ∅`,
and its infimum `0` disagrees with the structured covariance MLE minimum `1` for `R = 1`. -/
theorem errata_thm_mleeqprop_aperture_one_empty :
    let A : UniformGridArray 1 := ulaGridArray 1 (by norm_num)
    let Y : Fin 1 → Fin 1 → ℂ := ![![1]]
    let R : Matrix (Fin 1) (Fin 1) ℂ := sampleCov Y
    A.aperture = 1 ∧ R = 1 ∧ R.PosDef ∧ IsLeast (structCovMLECostSet A R) 1 ∧
      uncondMLECostSetPos A R = ∅ ∧
      sInf (structCovMLECostSet A R) = 1 ∧ sInf (uncondMLECostSetPos A R) = 0 := by
  intro A Y R
  have hR_eq : R = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [R, Y, sampleCov_def, Matrix.vecMulVec]
  have hR_PD : R.PosDef := hR_eq ▸ (Matrix.PosDef.one (n := Fin 1) (R := ℂ))
  have hfeas0 : StructCovFeasible A 0 1 :=
    structCovFeasible_of_pos A
      (toeplitzFromFirstRow_zero A.aperture ▸ Matrix.PosSemidef.zero) zero_lt_one
  have hcost0 : structCovMLECost A R 0 1 = 1 := by
    rw [structCovMLECost_def, structCovMat_zero, zero_add, Complex.ofReal_one, one_smul, hR_eq]
    simpa using (gaussNegLogLik_one_one (M := 1))
  have hleast : IsLeast (structCovMLECostSet A R) 1 := by
    refine ⟨⟨0, 1, hfeas0, hcost0.symm⟩, ?_⟩
    rintro t ⟨v, lam, hv, rfl⟩
    rw [structCovMLECost_def, hR_eq]
    simpa using gaussNegLogLik_ge_card_one (M := 1) (structCovFeasible_def _ _ _ |>.mp hv).2.2
  have hempty : uncondMLECostSetPos A R = ∅ := by
    ext t
    simp only [mem_uncondMLECostSetPos_iff, Set.mem_empty_iff_false, iff_false, not_exists,
      not_and]
    intro K _ _ _ hK_pos hK_lt _
    have : K < 1 := by simpa [A] using hK_lt
    omega
  refine ⟨rfl, hR_eq, hR_PD, hleast, hempty, hleast.csInf_eq, ?_⟩
  rw [hempty, Real.sInf_empty]

end ClassicalMLEEquivalence

/-! ### 5. Theorem 2: Equivalence with Dictionary-Optimized SBL (Appendix C) -/

section DictionaryOptimizedSBLEquivalence

/-- **Forward domain inclusion for Theorem 2**: every feasible dictionary-optimized SBL tuple
`(G, u, γ, lam)` yields a feasible structured covariance vector `v` with identical covariance matrix
and objective value. -/
theorem exists_structCov_of_dictOptSBL {M G : ℕ} (A : UniformGridArray M)
    (R : Matrix (Fin M) (Fin M) ℂ) {u : Fin G → Set.Ico (-1 : ℝ) 1} {γ : Fin G → ℝ}
    {lam : ℝ} (hfeas : GridSBLFeasible A G u γ lam) :
    ∃ v : Fin A.aperture → ℂ,
      StructCovFeasible A v lam ∧
      structCovMat A v + (lam : ℂ) • 1 =
        sblCov (dictionaryMatrix (realPositions A) (fun g ↦ (u g).1)) γ lam ∧
      structCovMLECost A R v lam = dictOptSBLCost A R u γ lam := by
  rw [gridSBLFeasible_def] at hfeas
  rcases hfeas with ⟨hγ, hlam, hPD⟩
  let v : Fin A.aperture → ℂ :=
    fun d ↦ ∑ g : Fin G, (γ g : ℂ) * Complex.exp ((d : ℂ) * Real.pi * Complex.I * (u g).1)
  have hT_psd : (Matrix.toeplitzFromFirstRow A.aperture v).PosSemidef :=
    posSemidef_toeplitzFromFirstRow_steering_sum A (fun g ↦ (u g).1) hγ
  have hcov : structCovMat A v + (lam : ℂ) • 1 =
      sblCov (dictionaryMatrix (realPositions A) (fun g ↦ (u g).1)) γ lam := by
    rw [sblCov_def]
    congr 1
    exact (structCovMat_steering_sum_eq A (fun g ↦ (u g).1) γ).symm
  refine ⟨v, (structCovFeasible_def _ _ _).mpr ⟨hT_psd, hlam, ?_⟩, hcov, ?_⟩
  · simpa only [hcov] using hPD
  · rw [structCovMLECost_def, dictOptSBLCost_def, sblCost_def, hcov]

/-- **Reverse domain inclusion for Theorem 2**: every feasible structured
covariance pair `(v, lam)` arises via Carathéodory–Fejér Vandermonde decomposition from a
feasible dictionary-optimized SBL tuple `(G, u, γ, lam)` with `G ≤ A.aperture` and `∀ g, 0 < γ g`.
-/
theorem exists_dictOptSBL_of_structCov {M : ℕ} (A : UniformGridArray M)
    (R : Matrix (Fin M) (Fin M) ℂ) {v : Fin A.aperture → ℂ} {lam : ℝ}
    (hfeas : StructCovFeasible A v lam) :
    ∃ (G : ℕ) (u : Fin G → Set.Ico (-1 : ℝ) 1) (γ : Fin G → ℝ),
      G ≤ A.aperture ∧ (∀ g, 0 < γ g) ∧ GridSBLFeasible A G u γ lam ∧
      sblCov (dictionaryMatrix (realPositions A) (fun g ↦ (u g).1)) γ lam =
        structCovMat A v + (lam : ℂ) • 1 ∧
      dictOptSBLCost A R u γ lam = structCovMLECost A R v lam := by
  rw [structCovFeasible_def] at hfeas
  rcases hfeas with ⟨hT_psd, hlam, hPD⟩
  set T : Matrix (Fin A.aperture) (Fin A.aperture) ℂ := Matrix.toeplitzFromFirstRow A.aperture v
  have hT_toep : T.IsToeplitz := Matrix.isToeplitz_toeplitzFromFirstRow v
  obtain ⟨G, γ, z, hG_le, hγ_pos, _, hz_norm, hT_eq⟩ :=
    Matrix.exists_vandermonde_decomposition A.aperture_pos hT_toep hT_psd
  choose u_raw hu_mem hu_exp using
    fun g ↦ (Matrix.existsUnique_mem_Ico_exp_neg_pi_mul_I (hz_norm g)).exists
  let u : Fin G → Set.Ico (-1 : ℝ) 1 := fun g ↦ ⟨u_raw g, hu_mem g⟩
  have hstruct : structCovMat A v =
      dictionaryMatrix (realPositions A) (fun g ↦ (u g).1) *
        Matrix.diagonal (fun g ↦ (γ g : ℂ)) *
        (dictionaryMatrix (realPositions A) (fun g ↦ (u g).1))ᴴ := by
    let idx : Fin M → Fin A.aperture := fun i ↦ ⟨A.pos i, A.pos_lt i⟩
    rw [structCovMat_eq_submatrix_toeplitzFromFirstRow A v,
      show Matrix.toeplitzFromFirstRow A.aperture v = T from rfl, hT_eq]
    ext i j
    rw [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, dictionaryMatrix_apply,
      steeringVec_apply, realPositions_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Matrix.toeplitzSteeringVec_apply, Pi.star_apply, smul_eq_mul, u]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [← hu_exp g, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    push_cast
    have h1 : Complex.exp ((A.pos i : ℂ) * (-(u_raw g : ℂ) * Real.pi * Complex.I)) =
        Complex.exp (-(A.pos i : ℂ) * Real.pi * Complex.I * u_raw g) := by
      congr 1; ring
    have h2 : Complex.exp ((A.pos j : ℂ) * (-(u_raw g : ℂ) * Real.pi * Complex.I)) =
        Complex.exp (-(A.pos j : ℂ) * Real.pi * Complex.I * u_raw g) := by
      congr 1; ring
    rw [h1, h2]
    ring
  have hcov : sblCov (dictionaryMatrix (realPositions A) (fun g ↦ (u g).1)) γ lam =
      structCovMat A v + (lam : ℂ) • 1 := by
    rw [sblCov_def, hstruct]
  refine ⟨G, u, γ, hG_le, hγ_pos, ⟨fun g ↦ (hγ_pos g).le, hlam, ?_⟩, hcov, ?_⟩
  · simpa only [hcov] using hPD
  · rw [dictOptSBLCost_def, sblCost_def, structCovMLECost_def, hcov]

/-- Variant of `exists_dictOptSBL_of_structCov` ensuring a nonempty dictionary `0 < G` (when the
Toeplitz decomposition has `G = 0`, we pick `G = 1` with `γ = 0`). -/
theorem exists_dictOptSBL_pos_of_structCov {M : ℕ} (A : UniformGridArray M)
    (R : Matrix (Fin M) (Fin M) ℂ) {v : Fin A.aperture → ℂ} {lam : ℝ}
    (hfeas : StructCovFeasible A v lam) :
    ∃ (G : ℕ) (u : Fin G → Set.Ico (-1 : ℝ) 1) (γ : Fin G → ℝ),
      0 < G ∧ GridSBLFeasible A G u γ lam ∧
      sblCov (dictionaryMatrix (realPositions A) (fun g ↦ (u g).1)) γ lam =
        structCovMat A v + (lam : ℂ) • 1 ∧
      dictOptSBLCost A R u γ lam = structCovMLECost A R v lam := by
  obtain ⟨G, u, γ, _, hγ_pos, hG_feas, hcov, hcost⟩ := exists_dictOptSBL_of_structCov A R hfeas
  by_cases hG_pos : 0 < G
  · exact ⟨G, u, γ, hG_pos, hG_feas, hcov, hcost⟩
  · have hG0 : G = 0 := Nat.eq_zero_of_not_pos hG_pos
    subst hG0
    let u₁ : Fin 1 → Set.Ico (-1 : ℝ) 1 := fun _ ↦ ⟨0, by norm_num⟩
    let γ₁ : Fin 1 → ℝ := fun _ ↦ 0
    have hcov_eq : sblCov (dictionaryMatrix (realPositions A) (fun g ↦ (u₁ g).1)) γ₁ lam =
        sblCov (dictionaryMatrix (realPositions A) (fun g : Fin 0 ↦ (u g).1)) γ lam := by
      rw [sblCov_def, sblCov_def]
      congr 1
      ext i j
      simp [Matrix.mul_apply, γ₁]
    refine ⟨1, u₁, γ₁, Nat.one_pos, ⟨fun _ ↦ le_rfl, hG_feas.2.1, ?_⟩, ?_, ?_⟩
    · simpa only [hcov_eq] using hG_feas.2.2
    · rw [hcov_eq, hcov]
    · rw [dictOptSBLCost_def, sblCost_def, hcov_eq, hcov, ← structCovMLECost_def]

/-- **Theorem 2**: exact equality of feasible objective value sets
between structured covariance MLE and dictionary-optimized SBL. -/
theorem structCovMLECostSet_eq_dictOptSBLCostSet {M : ℕ} (A : UniformGridArray M)
    (R : Matrix (Fin M) (Fin M) ℂ) : structCovMLECostSet A R = dictOptSBLCostSet A R := by
  ext t
  constructor
  · rintro ⟨v, lam, hfeas, rfl⟩
    obtain ⟨G, u, γ, _, _, hG_feas, _, hcost⟩ := exists_dictOptSBL_of_structCov A R hfeas
    exact ⟨G, u, γ, lam, hG_feas, hcost.symm⟩
  · rintro ⟨G, u, γ, lam, hfeas, rfl⟩
    obtain ⟨v, hS_feas, _, hcost⟩ := exists_structCov_of_dictOptSBL A R hfeas
    exact ⟨v, lam, hS_feas, hcost.symm⟩

/-- Exact equality of feasible objective value sets between structured covariance MLE and
dictionary-optimized SBL restricted to nonempty dictionaries `0 < G`. -/
theorem structCovMLECostSet_eq_dictOptSBLCostSetPos {M : ℕ} (A : UniformGridArray M)
    (R : Matrix (Fin M) (Fin M) ℂ) : structCovMLECostSet A R = dictOptSBLCostSetPos A R := by
  ext t
  constructor
  · rintro ⟨v, lam, hfeas, rfl⟩
    obtain ⟨G, u, γ, hG_pos, hG_feas, _, hcost⟩ := exists_dictOptSBL_pos_of_structCov A R hfeas
    exact ⟨G, u, γ, lam, hG_pos, hG_feas, hcost.symm⟩
  · rintro ⟨G, u, γ, lam, _, hfeas, rfl⟩
    obtain ⟨v, hS_feas, _, hcost⟩ := exists_structCov_of_dictOptSBL A R hfeas
    exact ⟨v, lam, hS_feas, hcost.symm⟩

/-- Equality of infima for Theorem 2 (`dictOptSBLCostSet`). -/
theorem sInf_structCovMLECostSet_eq_sInf_dictOptSBLCostSet {M : ℕ} (A : UniformGridArray M)
    (R : Matrix (Fin M) (Fin M) ℂ) :
    sInf (structCovMLECostSet A R) = sInf (dictOptSBLCostSet A R) := by
  rw [structCovMLECostSet_eq_dictOptSBLCostSet]

/-- Equality of infima for Theorem 2 over nonempty dictionaries `0 < G`. -/
theorem sInf_structCovMLECostSet_eq_sInf_dictOptSBLCostSetPos {M : ℕ} (A : UniformGridArray M)
    (R : Matrix (Fin M) (Fin M) ℂ) :
    sInf (structCovMLECostSet A R) = sInf (dictOptSBLCostSetPos A R) := by
  rw [structCovMLECostSet_eq_dictOptSBLCostSetPos]

/-- Global minimum attainment equivalence for Theorem 2 (`dictOptSBLCostSet`). -/
theorem isLeast_structCov_iff_isLeast_dictOptSBL {M : ℕ} (A : UniformGridArray M)
    (R : Matrix (Fin M) (Fin M) ℂ) (t : ℝ) :
    IsLeast (structCovMLECostSet A R) t ↔ IsLeast (dictOptSBLCostSet A R) t := by
  rw [structCovMLECostSet_eq_dictOptSBLCostSet]

/-- Global minimum attainment equivalence for Theorem 2 over nonempty dictionaries `0 < G`. -/
theorem isLeast_structCov_iff_isLeast_dictOptSBLPos {M : ℕ} (A : UniformGridArray M)
    (R : Matrix (Fin M) (Fin M) ℂ) (t : ℝ) :
    IsLeast (structCovMLECostSet A R) t ↔ IsLeast (dictOptSBLCostSetPos A R) t := by
  rw [structCovMLECostSet_eq_dictOptSBLCostSetPos]

/-- Existence of a global minimizer agrees between structured covariance MLE and
dictionary-optimized SBL. -/
theorem exists_globalMin_structCov_iff_exists_globalMin_dictOptSBL {M : ℕ} (A : UniformGridArray M)
    (R : Matrix (Fin M) (Fin M) ℂ) :
    (∃ t, IsLeast (structCovMLECostSet A R) t) ↔ (∃ t, IsLeast (dictOptSBLCostSet A R) t) := by
  rw [structCovMLECostSet_eq_dictOptSBLCostSet]

end DictionaryOptimizedSBLEquivalence

/-! ### 6. Non-Vacuity Witness -/

section NonVacuityWitness

/-- **Concrete `M = 2` non-vacuity witness** for Theorems 1 and 2:
for a 2-element ULA (`A = ulaGridArray 2`), two snapshots `Y = ![![2, 1], ![1, 2]]` yield a
positive-definite non-diagonal sample covariance `R = sampleCov Y = ![![5 / 2, 2], ![2, 5 / 2]]`
(`R 0 1 ≠ 0`, `det R = 9 / 4`) where:
1. `(vStar, lamStar) = (![2, 2], 1 / 2)` is non-isotropic and globally minimizes
   `structCovMLECost A R` with optimal cost `Real.log (9 / 4) + 2`.
2. Classical unconditional MLE (`0 < K < 2`, `K = 1`) and dictionary-optimized SBL (`0 < G`,
   `G = 1`) both attain the exact same global minimum `Real.log (9 / 4) + 2`. -/
theorem modelEquivalence_nonvacuity_witness :
    let A : UniformGridArray 2 := ulaGridArray 2 (by norm_num)
    let Y : Fin 2 → Fin 2 → ℂ := ![![(2 : ℂ), 1], ![1, 2]]
    let R : Matrix (Fin 2) (Fin 2) ℂ := sampleCov Y
    let vStar : Fin A.aperture → ℂ := ![(2 : ℂ), (2 : ℂ)]
    let lamStar : ℝ := 1 / 2
    R.PosDef ∧ R 0 1 ≠ 0 ∧
      (∀ c : ℝ, Matrix.toeplitzFromFirstRow A.aperture vStar ≠ (c : ℂ) • 1) ∧
      StructCovFeasible A vStar lamStar ∧
      IsLeast (structCovMLECostSet A R) (structCovMLECost A R vStar lamStar) ∧
      structCovMLECost A R vStar lamStar = Real.log (9 / 4) + 2 ∧
      (∃ (K : ℕ) (θ : Fin K → Set.Ico (-Real.pi / 2) (Real.pi / 2)) (p : Fin K → ℝ) (lam : ℝ),
        0 < K ∧ K < A.aperture ∧ UncondMLEFeasible A K θ p lam ∧
        IsLeast (uncondMLECostSetPos A R) (uncondMLECost A R θ p lam) ∧
        uncondMLECost A R θ p lam = structCovMLECost A R vStar lamStar) ∧
      (∃ (G : ℕ) (u : Fin G → Set.Ico (-1 : ℝ) 1) (γ : Fin G → ℝ) (lam : ℝ),
        0 < G ∧ GridSBLFeasible A G u γ lam ∧
        IsLeast (dictOptSBLCostSetPos A R) (dictOptSBLCost A R u γ lam) ∧
        dictOptSBLCost A R u γ lam = structCovMLECost A R vStar lamStar) ∧
      sInf (structCovMLECostSet A R) = Real.log (9 / 4) + 2 ∧
      sInf (uncondMLECostSetPos A R) = Real.log (9 / 4) + 2 ∧
      sInf (dictOptSBLCostSetPos A R) = Real.log (9 / 4) + 2 := by
  intro A Y R vStar lamStar
  have hvStar : ∀ k : Fin A.aperture, vStar k = 2 := by
    intro k
    fin_cases k <;> rfl
  have hT_psd : (Matrix.toeplitzFromFirstRow A.aperture vStar).PosSemidef := by
    have hT_eq : Matrix.toeplitzFromFirstRow A.aperture vStar =
        ((2 : ℝ) : ℂ) • Matrix.vecMulVec (1 : Fin A.aperture → ℂ)
          (star (1 : Fin A.aperture → ℂ)) := by
      ext i j
      by_cases hij : i ≤ j
      · rw [Matrix.toeplitzFromFirstRow_apply_le vStar hij, hvStar]
        simp [Matrix.vecMulVec]
      · rw [Matrix.toeplitzFromFirstRow_apply_lt vStar (lt_of_not_ge hij), hvStar]
        simp [Matrix.vecMulVec]
    rw [hT_eq]
    exact (Matrix.posSemidef_vecMulVec_self_star _).smul (Complex.zero_le_real.mpr (by norm_num))
  have hfeas : StructCovFeasible A vStar lamStar :=
    structCovFeasible_of_pos A hT_psd (by norm_num : (0 : ℝ) < 1 / 2)
  have hstruct2 : ∀ i j : Fin 2, structCovMat A vStar i j = 2 := by
    intro i j
    by_cases hij : i ≤ j
    · rw [structCovMat_apply_le A vStar hij, hvStar]
    · rw [structCovMat_apply_lt A vStar (lt_of_not_ge hij), hvStar, Complex.star_def, map_ofNat]
  have hR_eq : structCovMat A vStar + (lamStar : ℂ) • 1 = R := by
    ext i j
    rw [show R = sampleCov Y from rfl, sampleCov_def, Matrix.add_apply, hstruct2]
    fin_cases i <;> fin_cases j <;>
      simp [Y, lamStar, Fin.sum_univ_two, Matrix.vecMulVec, map_ofNat] <;> norm_num
  have hR_PD : R.PosDef := hR_eq ▸ (structCovFeasible_def _ _ _ |>.mp hfeas).2.2
  have hR_01 : R 0 1 ≠ 0 := by
    rw [← hR_eq, Matrix.add_apply, hstruct2]
    simp
  have hnoniso : ∀ c : ℝ, Matrix.toeplitzFromFirstRow A.aperture vStar ≠ (c : ℂ) • 1 := by
    intro c hc
    let i0 : Fin A.aperture := ⟨0, A.aperture_pos⟩
    let i1 : Fin A.aperture := ⟨1, by change 1 < 2; norm_num⟩
    have h01 := congrFun (congrFun hc i0) i1
    have hlhs : Matrix.toeplitzFromFirstRow A.aperture vStar i0 i1 = 2 := by
      rw [Matrix.toeplitzFromFirstRow_apply_le vStar (Fin.le_def.mpr (by norm_num : i0.1 ≤ i1.1)),
        hvStar]
    have hne01 : i0 ≠ i1 := Fin.ext_iff.not.mpr (by simp [i0, i1])
    have hrhs : ((c : ℂ) • (1 : Matrix (Fin A.aperture) (Fin A.aperture) ℂ)) i0 i1 = 0 := by
      simp [hne01]
    rw [hlhs, hrhs] at h01
    norm_num at h01
  have hR_det : R.det = (9 / 4 : ℝ) := by
    rw [← hR_eq, Matrix.det_fin_two]
    simp only [Matrix.add_apply, hstruct2, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
    simp [lamStar]
    norm_num
  have hcost_def := structCovMLECost_def A R vStar lamStar
  have hcost_eq : structCovMLECost A R vStar lamStar = Real.log (9 / 4) + 2 := by
    rw [hcost_def, hR_eq, gaussNegLogLik_self hR_PD, hR_det, Complex.ofReal_re]
    norm_num
  have hleast_S : IsLeast (structCovMLECostSet A R) (structCovMLECost A R vStar lamStar) := by
    refine ⟨⟨vStar, lamStar, hfeas, rfl⟩, ?_⟩
    rintro t ⟨v, lam, hv, rfl⟩
    rw [hcost_eq, structCovMLECost_def]
    have hle := gaussNegLogLik_ge_log_det_add_card (structCovFeasible_def _ _ _ |>.mp hv).2.2 hR_PD
    rw [hR_det, Complex.ofReal_re] at hle
    norm_num at hle ⊢
    exact hle
  obtain ⟨K, θ, p, lam, hK_pos, hK_lt, hU_feas, hleast_U, hcost_U⟩ :=
    globalMin_uncondMLE_pos_of_nonIsotropic A R hfeas hleast_S hnoniso
  obtain ⟨G, u, γ, hG_pos, hG_feas, _, hcost_G⟩ := exists_dictOptSBL_pos_of_structCov A R hfeas
  have hleast_G : IsLeast (dictOptSBLCostSetPos A R) (dictOptSBLCost A R u γ lamStar) := by
    rw [hcost_G, ← isLeast_structCov_iff_isLeast_dictOptSBLPos]
    exact hleast_S
  have hsInf_S : sInf (structCovMLECostSet A R) = Real.log (9 / 4) + 2 :=
    hleast_S.csInf_eq.trans hcost_eq
  have hsInf_U : sInf (uncondMLECostSetPos A R) = Real.log (9 / 4) + 2 :=
    (sInf_structCovMLECostSet_eq_sInf_uncondMLECostSetPos A (by simp [A]) R).symm.trans hsInf_S
  have hsInf_G : sInf (dictOptSBLCostSetPos A R) = Real.log (9 / 4) + 2 :=
    (sInf_structCovMLECostSet_eq_sInf_dictOptSBLCostSetPos A R).symm.trans hsInf_S
  exact ⟨hR_PD, hR_01, hnoniso, hfeas, hleast_S, hcost_eq,
    ⟨K, θ, p, lam, hK_pos, hK_lt, hU_feas, hleast_U, hcost_U⟩,
    ⟨G, u, γ, lamStar, hG_pos, hG_feas, hleast_G, hcost_G⟩,
    hsInf_S, hsInf_U, hsInf_G⟩

end NonVacuityWitness

end Papers.arxiv_2210_03266
