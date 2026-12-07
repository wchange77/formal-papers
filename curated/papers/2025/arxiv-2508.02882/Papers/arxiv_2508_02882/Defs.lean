module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Massucco, Davide Murari,
   Carola-Bibiane Schönlieb, "Deep Network Trainability via Persistent Subspace Orthogonality",
   arXiv:2508.02882 (v1), https://arxiv.org/abs/2508.02882. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.BarronRidge
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Dynamics.FixedPoints.OstrowskiLinearRate
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Connected.Basic

import Mathlib.Analysis.Calculus.Rademacher

/-!
# Shared Definitions for Persistent Subspace Orthogonality

Shared geometric, analytic, and neural-network definitions and API lemmas for Alex Massucco,
Davide Murari, and Carola-Bibiane Schönlieb, *Deep Network Trainability via Persistent Subspace
Orthogonality* (`arXiv:2508.02882v1`), proved under standard Lean axioms.

## Main declarations

* Primitives & partitions: `onesVec`, `entrywiseMap`, `supNorm`, `leakyRelu`, `feedforwardBlock`,
  `residualBlock`, `spectralNorm_jacobianMatrix`, `HasLipschitzZeroMeasureBoundary`,
  `IsAdmissiblePartition`, `HasLipschitzZeroMeasureBoundary.interior_closure_eq`,
  `IsAdmissiblePartition.volume_diff_iUnion_eq_zero`, `isAdmissiblePartition_univ_fin_one`.
* Piecewise regularity & layers: `nonDiffSetOn`, `IsPiecewiseC1Map`, `IsPiecewiseAffineMap`,
  `IsPiecewiseRigidMap`, `scalarNonDiffSet`, `IsScalarPiecewiseC1`, `IsScalarPiecewiseAffine`,
  `TwoSlopePiecewiseAffine`, `pieceLayer`, `focusMap`, `rotatedFocusMap`, `reluStair`,
  `modifiedResNetLayer`, `genAbsActivation`, `modifiedFeedforwardLayer`, `discontinuousSkipLayer`,
  `TwoSlopeMaxMinForm`, `piecewiseConstSum`, `paramFocusLayer`, `reluLimitLayer`.
* Subspace & persistent subspace orthogonality: `HasSubspaceOrthogonalityOn`, `layerIter`,
  `networkComp`, `layerJacobianProd`, `prefixJacobianCLM`, `pulledBackSubspace`,
  `HasPersistentSubspaceOrthogonalityOn`.

## Source correspondence

* `mainArxiv_new.tex` (`arXiv:2508.02882v1`): `\eqref{eq:type_A}`,
  `\eqref{eq:type_B}`, `\label{se:theory}` (`\label{ass:partition}`, `\eqref{eq:focusMap}`,
  `\label{co:corollary}`, `\eqref{eq:ReLUk}`, `\eqref{eq:stair}`, `\eqref{eq:generalAbs}`,
  `\eqref{eq:pwcontinuous}`), `\label{app:limitLayers}` (`\eqref{eq:pwl}`,
  `\eqref{eq:limit_layers}`), and `\label{se:PSO}` (`\eqref{eq:Wx}`, `\label{def:pso}`).

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2508_02882

local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)
local notation "Mat " n:arg => Matrix (Fin n) (Fin n) ℝ

/-! ### 1. Notation, Euclidean Sup-Norm, Activations, and Jacobian Helpers -/

/-- The all-ones vector $1_n \in \mathbb{R}^n$ represented in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def onesVec (n : ℕ) : Euc n := WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))
theorem onesVec_def (n : ℕ) : onesVec n = WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)) := by rfl
@[simp, grind =] theorem onesVec_apply (n : ℕ) (i : Fin n) : onesVec n i = 1 := by rfl

/-- The Euclidean norm of `onesVec n` equals $\sqrt{n}$. -/
@[simp] theorem norm_onesVec (n : ℕ) : ‖onesVec n‖ = Real.sqrt n := by
  rw [EuclideanSpace.norm_eq]; simp

/-- Coordinatewise lift of $\sigma : \mathbb{R} \to \mathbb{R}$ to `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def entrywiseMap {n : ℕ} (σ : ℝ → ℝ) (x : Euc n) : Euc n :=
  WithLp.toLp 2 (fun i : Fin n ↦ σ (x i))
theorem entrywiseMap_def {n : ℕ} (σ : ℝ → ℝ) :
    entrywiseMap (n := n) σ = fun x ↦ WithLp.toLp 2 (fun i : Fin n ↦ σ (x i)) := by rfl
@[simp, grind =] theorem entrywiseMap_apply {n : ℕ} (σ : ℝ → ℝ) (x : Euc n) (i : Fin n) :
    entrywiseMap σ x i = σ (x i) := by rfl

/-- The $\ell^\infty$ coordinate sup-norm $\|x\|_\infty$ on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def supNorm {n : ℕ} (x : Euc n) : ℝ := ‖x.ofLp‖
theorem supNorm_def {n : ℕ} (x : Euc n) : supNorm x = ‖x.ofLp‖ := by rfl
/-- Nonnegativity of `supNorm`. -/
theorem supNorm_nonneg {n : ℕ} (x : Euc n) : 0 ≤ supNorm x := by
  rw [supNorm_def]; exact norm_nonneg x.ofLp
/-- Coordinatewise bound `|x i| ≤ supNorm x`. -/
theorem abs_apply_le_supNorm {n : ℕ} (x : Euc n) (i : Fin n) : |x i| ≤ supNorm x := by
  simpa [supNorm_def, Real.norm_eq_abs] using norm_le_pi_norm x.ofLp i
theorem supNorm_le_iff {n : ℕ} {x : Euc n} {M : ℝ} (hM : 0 ≤ M) :
    supNorm x ≤ M ↔ ∀ i : Fin n, |x i| ≤ M := by
  rw [supNorm_def, pi_norm_le_iff_of_nonneg hM]; simp_rw [Real.norm_eq_abs]
theorem supNorm_lt_iff {n : ℕ} {x : Euc n} {M : ℝ} (hM : 0 < M) :
    supNorm x < M ↔ ∀ i : Fin n, |x i| < M := by
  rw [supNorm_def, pi_norm_lt_iff hM]; simp_rw [Real.norm_eq_abs]
@[simp, grind =] theorem supNorm_zero {n : ℕ} : supNorm (0 : Euc n) = 0 := by
  rw [supNorm_def]; exact norm_zero
@[simp, grind =] theorem supNorm_neg {n : ℕ} (x : Euc n) : supNorm (-x) = supNorm x := by
  rw [supNorm_def, supNorm_def]; exact norm_neg x.ofLp
/-- Triangle inequality for `supNorm`. -/
theorem supNorm_add_le {n : ℕ} (x y : Euc n) : supNorm (x + y) ≤ supNorm x + supNorm y := by
  rw [supNorm_def, supNorm_def, supNorm_def]; exact norm_add_le x.ofLp y.ofLp
@[simp, grind =] theorem supNorm_smul {n : ℕ} (c : ℝ) (x : Euc n) :
    supNorm (c • x) = |c| * supNorm x := by
  rw [supNorm_def, WithLp.ofLp_smul, norm_smul, Real.norm_eq_abs, supNorm_def]

/-- Lower comparison `supNorm x ≤ ‖x‖`. -/
theorem supNorm_le_norm {n : ℕ} (x : Euc n) : supNorm x ≤ ‖x‖ :=
  (supNorm_le_iff (norm_nonneg x)).mpr fun i ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

/-- Upper comparison `‖x‖ ≤ √n * supNorm x`. -/
theorem norm_le_sqrt_mul_supNorm {n : ℕ} (x : Euc n) : ‖x‖ ≤ Real.sqrt n * supNorm x := by
  have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt n * supNorm x) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    refine (Finset.sum_le_sum (g := fun _ ↦ supNorm x ^ 2) fun i _ ↦ ?_).trans_eq (by simp)
    rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg (x i)) (abs_apply_le_supNorm x i) 2
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg n) (supNorm_nonneg x))).2

/-- Scalar LeakyReLU activation $\mathrm{LeakyReLU}_\alpha(s) = \max(\alpha s, s)$. -/
def leakyRelu (α s : ℝ) : ℝ := max (α * s) s
theorem leakyRelu_def (α s : ℝ) : leakyRelu α s = max (α * s) s := by rfl
@[simp, grind =] theorem leakyRelu_zero_left (s : ℝ) : leakyRelu 0 s = Real.relu s := by
  rw [leakyRelu_def, zero_mul, Real.relu_def]
@[simp, grind =] theorem leakyRelu_zero_right (α : ℝ) : leakyRelu α 0 = 0 := by
  rw [leakyRelu_def, mul_zero, max_self]
/-- On `(0, ∞)`, `leakyRelu α s = s` whenever `α ≤ 1`. -/
theorem leakyRelu_of_pos {α s : ℝ} (hα : α ≤ 1) (hs : 0 < s) : leakyRelu α s = s := by
  rw [leakyRelu_def]; exact max_eq_right (by nlinarith)
/-- On `(-∞, 0)`, `leakyRelu α s = α * s` whenever `α ≤ 1`. -/
theorem leakyRelu_of_neg {α s : ℝ} (hα : α ≤ 1) (hs : s < 0) : leakyRelu α s = α * s := by
  rw [leakyRelu_def]; exact max_eq_left (by nlinarith)

/-- Feedforward LeakyReLU block $x \mapsto A^\top \mathrm{LeakyReLU}_\alpha(Bx + b)$. -/
noncomputable def feedforwardBlock {n : ℕ} (α : ℝ) (A B : Mat n) (b x : Euc n) : Euc n :=
  Aᵀ.toEuclideanLin (entrywiseMap (leakyRelu α) (B.toEuclideanLin x + b))
theorem feedforwardBlock_def {n : ℕ} (α : ℝ) (A B : Mat n) (b : Euc n) :
    feedforwardBlock α A B b =
      fun x ↦ Aᵀ.toEuclideanLin (entrywiseMap (leakyRelu α) (B.toEuclideanLin x + b)) := by rfl
@[simp, grind =] theorem feedforwardBlock_apply {n : ℕ} (α : ℝ) (A B : Mat n) (b x : Euc n) :
    feedforwardBlock α A B b x =
      Aᵀ.toEuclideanLin (entrywiseMap (leakyRelu α) (B.toEuclideanLin x + b)) := by rfl

/-- Residual LeakyReLU block $x \mapsto x + A^\top \mathrm{LeakyReLU}_\alpha(Bx + b)$. -/
noncomputable def residualBlock {n : ℕ} (α : ℝ) (A B : Mat n) (b x : Euc n) : Euc n :=
  x + feedforwardBlock α A B b x
theorem residualBlock_def {n : ℕ} (α : ℝ) (A B : Mat n) (b : Euc n) :
    residualBlock α A B b = fun x ↦ x + feedforwardBlock α A B b x := by rfl
@[simp, grind =] theorem residualBlock_apply {n : ℕ} (α : ℝ) (A B : Mat n) (b x : Euc n) :
    residualBlock α A B b x = x + feedforwardBlock α A B b x := by rfl

/-- The matrix spectral norm of `EuclideanSpace.jacobianMatrix F x` equals `‖fderiv ℝ F x‖`. -/
theorem spectralNorm_jacobianMatrix {n : ℕ} (F : Euc n → Euc n) (x : Euc n) :
    (EuclideanSpace.jacobianMatrix F x).spectralNorm = ‖fderiv ℝ F x‖ := by
  rw [Matrix.spectralNorm_def]
  exact congrArg norm (ContinuousLinearMap.ext fun v ↦
    EuclideanSpace.toEuclideanLin_jacobianMatrix F x v)

/-! ### 2. Admissible Lipschitz Partitions -/

/-- A subset $U \subseteq \mathbb{R}^n$ has a Lipschitz zero-measure boundary if (for $1 \le n$)
$U$ is a Lipschitz domain modelled on $\mathbb{R} \times \mathbb{R}^{n-1}$ and
$\partial \overline{U}$ has zero Lebesgue measure. -/
def HasLipschitzZeroMeasureBoundary {n : ℕ} (U : Set (Euc n)) : Prop :=
  (1 ≤ n → U.IsLipschitzDomain (Euc (n - 1))) ∧ volume (frontier (closure U)) = 0
@[simp, grind =] theorem hasLipschitzZeroMeasureBoundary_iff {n : ℕ} {U : Set (Euc n)} :
    HasLipschitzZeroMeasureBoundary U ↔
      (1 ≤ n → U.IsLipschitzDomain (Euc (n - 1))) ∧ volume (frontier (closure U)) = 0 := by rfl

/-- Every open Lipschitz domain in $\mathbb{R}^n$ is regular open: `interior (closure U) = U`. -/
theorem HasLipschitzZeroMeasureBoundary.interior_closure_eq {n : ℕ} {U : Set (Euc n)}
    (hUo : IsOpen U) (hU : HasLipschitzZeroMeasureBoundary U) : interior (closure U) = U := by
  rw [hasLipschitzZeroMeasureBoundary_iff] at hU
  refine Subset.antisymm (fun x hx ↦ ?_) (interior_maximal subset_closure hUo)
  by_contra hxU
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨y, hy⟩ := closure_nonempty_iff.mp ⟨x, interior_subset hx⟩
    exact hxU (Subsingleton.elim y x ▸ hy)
  · have hx_fr : x ∈ frontier U := ⟨interior_subset hx, by rwa [hUo.interior_eq]⟩
    obtain ⟨e, γ, K, h, r, hc, hxC⟩ :=
      Set.isLipschitzDomain_iff_exists_mem_normalCylinder.mp (hU.1 hn) x hx_fr
    have hfst := hc.fst_apply_eq_of_mem_frontier hx_fr hxC
    let φ : ℝ → Euc n := fun t ↦ e.symm (e x - WithLp.toLp 2 (t, (0 : Euc (n - 1))))
    have hφ_cont : Continuous φ :=
      e.symm.continuous.comp <| continuous_const.sub <|
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (Euc (n - 1))).symm.continuous.comp
          (continuous_id.prodMk continuous_const)
    have hφ0 : φ 0 = x := by
      have hz : WithLp.toLp 2 ((0 : ℝ), (0 : Euc (n - 1))) = 0 := rfl; simp [φ, hz]
    have hopen : IsOpen (interior (closure U) ∩ e ⁻¹' TauCeti.normalCylinder h r) :=
      isOpen_interior.inter ((TauCeti.isOpen_normalCylinder h r).preimage e.continuous)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
      (hφ_cont.continuousAt.preimage_mem_nhds (hφ0.symm ▸ hopen.mem_nhds ⟨hx, hxC⟩))
    have ht_mem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith
    obtain ⟨hy_int, hy_cyl⟩ := hball ht_mem
    have hmem_im : e (φ (δ / 2)) ∈ e '' closure U ∩ TauCeti.normalCylinder h r :=
      ⟨mem_image_of_mem e (interior_subset hy_int), hy_cyl⟩
    rw [hc.image_closure_inter_normalCylinder] at hmem_im
    have hle : γ (e (φ (δ / 2))).snd ≤ (e (φ (δ / 2))).fst := hmem_im.1
    simp only [φ, AffineIsometryEquiv.apply_symm_apply, WithLp.sub_fst, WithLp.sub_snd,
      WithLp.toLp_fst, WithLp.toLp_snd, sub_zero] at hle
    linarith [hfst, half_pos hδ]

/-- Open `HasLipschitzZeroMeasureBoundary` sets satisfy `frontier (closure U) = frontier U`. -/
theorem HasLipschitzZeroMeasureBoundary.frontier_closure_eq {n : ℕ} {U : Set (Euc n)}
    (hUo : IsOpen U) (hU : HasLipschitzZeroMeasureBoundary U) :
    frontier (closure U) = frontier U := by
  rw [frontier, closure_closure, hU.interior_closure_eq hUo, frontier, hUo.interior_eq]

/-- For an open set with `HasLipschitzZeroMeasureBoundary`, `frontier U` has zero measure. -/
theorem HasLipschitzZeroMeasureBoundary.volume_frontier_eq_zero {n : ℕ} {U : Set (Euc n)}
    (hUo : IsOpen U) (hU : HasLipschitzZeroMeasureBoundary U) : volume (frontier U) = 0 := by
  rw [← hU.frontier_closure_eq hUo]; exact (hasLipschitzZeroMeasureBoundary_iff.mp hU).2

/-- The whole space `Set.univ` satisfies `HasLipschitzZeroMeasureBoundary`. -/
theorem hasLipschitzZeroMeasureBoundary_univ (n : ℕ) :
    HasLipschitzZeroMeasureBoundary (Set.univ : Set (Euc n)) := by
  rw [hasLipschitzZeroMeasureBoundary_iff]
  exact ⟨fun _ ↦ by rw [Set.isLipschitzDomain_iff_exists_mem_normalCylinder]; simp, by simp⟩

/-- Membership of $\{\Omega_1, \dots, \Omega_N\}$ in the partition class $\mathcal{P}(\Omega)$. -/
def IsAdmissiblePartition {n N : ℕ} (Ω : Set (Euc n)) (Ωs : Fin N → Set (Euc n)) : Prop :=
  IsClosed Ω ∧ IsConnected Ω ∧ Pairwise (fun i j ↦ Disjoint (Ωs i) (Ωs j)) ∧
    (∀ i, Ωs i ⊆ Ω ∧ IsOpen (Ωs i) ∧ IsConnected (Ωs i)) ∧
    Ω = (⋃ i, closure (Ωs i)) ∧ ∀ i, HasLipschitzZeroMeasureBoundary (Ωs i)
@[simp, grind =] theorem isAdmissiblePartition_iff {n N : ℕ} {Ω : Set (Euc n)}
    {Ωs : Fin N → Set (Euc n)} : IsAdmissiblePartition Ω Ωs ↔
      IsClosed Ω ∧ IsConnected Ω ∧ Pairwise (fun i j ↦ Disjoint (Ωs i) (Ωs j)) ∧
        (∀ i, Ωs i ⊆ Ω ∧ IsOpen (Ωs i) ∧ IsConnected (Ωs i)) ∧
        Ω = (⋃ i, closure (Ωs i)) ∧ ∀ i, HasLipschitzZeroMeasureBoundary (Ωs i) := by rfl

/-- Every piece frontier `frontier (Ωs i)` of an admissible partition has measure zero. -/
theorem IsAdmissiblePartition.volume_frontier_eq_zero {n N : ℕ} {Ω : Set (Euc n)}
    {Ωs : Fin N → Set (Euc n)} (h : IsAdmissiblePartition Ω Ωs) (i : Fin N) :
    volume (frontier (Ωs i)) = 0 :=
  ((isAdmissiblePartition_iff.mp h).2.2.2.2.2 i).volume_frontier_eq_zero
    ((isAdmissiblePartition_iff.mp h).2.2.2.1 i).2.1

/-- The boundary complement $\Omega \setminus \bigcup_i \Omega_i$ has Lebesgue measure zero. -/
theorem IsAdmissiblePartition.volume_diff_iUnion_eq_zero {n N : ℕ} {Ω : Set (Euc n)}
    {Ωs : Fin N → Set (Euc n)} (h : IsAdmissiblePartition Ω Ωs) :
    volume (Ω \ ⋃ i, Ωs i) = 0 := by
  have h' := isAdmissiblePartition_iff.mp h
  refine measure_mono_null (fun x ⟨hxΩ, hxU⟩ ↦ ?_)
    (measure_iUnion_null fun i ↦ h.volume_frontier_eq_zero i)
  rw [h'.2.2.2.2.1, mem_iUnion] at hxΩ; obtain ⟨i, hxi⟩ := hxΩ
  rw [mem_iUnion] at hxU; push Not at hxU
  exact mem_iUnion.mpr ⟨i, hxi, by rw [(h'.2.2.2.1 i).2.1.interior_eq]; exact hxU i⟩

/-- Trivial single-cell admissible partition `Ωs = fun _ : Fin 1 ↦ Set.univ` of `ℝⁿ`. -/
theorem isAdmissiblePartition_univ_fin_one (n : ℕ) :
    IsAdmissiblePartition (Set.univ : Set (Euc n)) (fun _ : Fin 1 ↦ Set.univ) := by
  rw [isAdmissiblePartition_iff]
  exact ⟨isClosed_univ, isConnected_univ, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim,
    fun _ ↦ ⟨Subset.rfl, isOpen_univ, isConnected_univ⟩, by ext x; simp,
    fun _ ↦ hasLipschitzZeroMeasureBoundary_univ n⟩

/-! ### 3. Piecewise $C^1$, Piecewise Affine, and Two-Slope Activation Classes -/

/-- Set $\Sigma \subseteq \Omega$ of points where $F$ is not differentiable within $\Omega$. -/
def nonDiffSetOn {n : ℕ} (F : Euc n → Euc n) (Ω : Set (Euc n)) : Set (Euc n) :=
  {x ∈ Ω | ¬ DifferentiableWithinAt ℝ F Ω x}
theorem nonDiffSetOn_def {n : ℕ} (F : Euc n → Euc n) (Ω : Set (Euc n)) :
    nonDiffSetOn F Ω = {x ∈ Ω | ¬ DifferentiableWithinAt ℝ F Ω x} := by rfl
@[simp, grind =] theorem mem_nonDiffSetOn_iff {n : ℕ} {F : Euc n → Euc n} {Ω : Set (Euc n)}
    {x : Euc n} : x ∈ nonDiffSetOn F Ω ↔ x ∈ Ω ∧ ¬ DifferentiableWithinAt ℝ F Ω x := by rfl

/-- Piecewise $C^1$ vector field on $\Omega \subseteq \mathbb{R}^n$. -/
def IsPiecewiseC1Map {n : ℕ} (F : Euc n → Euc n) (Ω : Set (Euc n)) : Prop :=
  (∃ L : ℝ≥0, LipschitzOnWith L F Ω) ∧
    IsClosed ((Subtype.val : Ω → Euc n) ⁻¹' nonDiffSetOn F Ω) ∧
    (∀ x ∈ Ω \ nonDiffSetOn F Ω,
      ContDiffOn ℝ 1 F (connectedComponentIn (Ω \ nonDiffSetOn F Ω) x)) ∧
    (∀ K ⊆ Ω, IsCompact K →
      {C ∈ connectedComponentIn (Ω \ nonDiffSetOn F Ω) '' (Ω \ nonDiffSetOn F Ω) |
        (C ∩ K).Nonempty}.Finite)
@[simp, grind =] theorem isPiecewiseC1Map_iff {n : ℕ} {F : Euc n → Euc n} {Ω : Set (Euc n)} :
    IsPiecewiseC1Map F Ω ↔ (∃ L : ℝ≥0, LipschitzOnWith L F Ω) ∧
      IsClosed ((Subtype.val : Ω → Euc n) ⁻¹' nonDiffSetOn F Ω) ∧
      (∀ x ∈ Ω \ nonDiffSetOn F Ω,
        ContDiffOn ℝ 1 F (connectedComponentIn (Ω \ nonDiffSetOn F Ω) x)) ∧
      (∀ K ⊆ Ω, IsCompact K →
        {C ∈ connectedComponentIn (Ω \ nonDiffSetOn F Ω) '' (Ω \ nonDiffSetOn F Ω) |
          (C ∩ K).Nonempty}.Finite) := by rfl

/-- Piecewise affine vector field on $\Omega \subseteq \mathbb{R}^n$ ($F \in \mathscr{A}$). -/
def IsPiecewiseAffineMap {n : ℕ} (F : Euc n → Euc n) (Ω : Set (Euc n)) : Prop :=
  IsPiecewiseC1Map F Ω ∧ ∀ x ∈ Ω \ nonDiffSetOn F Ω, ∃ (M : Mat n) (c : Euc n),
    ∀ y ∈ connectedComponentIn (Ω \ nonDiffSetOn F Ω) x, F y = M.toEuclideanLin y + c
@[simp, grind =] theorem isPiecewiseAffineMap_iff {n : ℕ} {F : Euc n → Euc n} {Ω : Set (Euc n)} :
    IsPiecewiseAffineMap F Ω ↔ IsPiecewiseC1Map F Ω ∧ ∀ x ∈ Ω \ nonDiffSetOn F Ω,
      ∃ (M : Mat n) (c : Euc n),
        ∀ y ∈ connectedComponentIn (Ω \ nonDiffSetOn F Ω) x,
          F y = M.toEuclideanLin y + c := by rfl

/-- Piecewise rigid (orthogonal-affine) vector field on $\Omega \subseteq \mathbb{R}^n$. -/
def IsPiecewiseRigidMap {n : ℕ} (F : Euc n → Euc n) (Ω : Set (Euc n)) : Prop :=
  IsPiecewiseC1Map F Ω ∧ ∀ x ∈ Ω \ nonDiffSetOn F Ω,
    ∃ R ∈ Matrix.orthogonalGroup (Fin n) ℝ, ∃ c : Euc n,
      ∀ y ∈ connectedComponentIn (Ω \ nonDiffSetOn F Ω) x, F y = R.toEuclideanLin y + c
@[simp, grind =] theorem isPiecewiseRigidMap_iff {n : ℕ} {F : Euc n → Euc n} {Ω : Set (Euc n)} :
    IsPiecewiseRigidMap F Ω ↔ IsPiecewiseC1Map F Ω ∧ ∀ x ∈ Ω \ nonDiffSetOn F Ω,
      ∃ R ∈ Matrix.orthogonalGroup (Fin n) ℝ, ∃ c : Euc n,
        ∀ y ∈ connectedComponentIn (Ω \ nonDiffSetOn F Ω) x,
          F y = R.toEuclideanLin y + c := by rfl

/-- Set of non-differentiability points of $\sigma : \mathbb{R} \to \mathbb{R}$. -/
def scalarNonDiffSet (σ : ℝ → ℝ) : Set ℝ := {t : ℝ | ¬ DifferentiableAt ℝ σ t}
theorem scalarNonDiffSet_def (σ : ℝ → ℝ) :
    scalarNonDiffSet σ = {t : ℝ | ¬ DifferentiableAt ℝ σ t} := by rfl
@[simp, grind =] theorem mem_scalarNonDiffSet_iff {σ : ℝ → ℝ} {t : ℝ} :
    t ∈ scalarNonDiffSet σ ↔ ¬ DifferentiableAt ℝ σ t := by rfl

/-- Scalar piecewise $C^1$ Lipschitz activation on $\mathbb{R}$. -/
def IsScalarPiecewiseC1 (σ : ℝ → ℝ) : Prop :=
  (∃ L : ℝ≥0, LipschitzWith L σ) ∧ IsClosed (scalarNonDiffSet σ) ∧
    (∀ t ∈ (scalarNonDiffSet σ)ᶜ,
      ContDiffOn ℝ 1 σ (connectedComponentIn (scalarNonDiffSet σ)ᶜ t)) ∧
    (∀ K : Set ℝ, IsCompact K →
      {C ∈ connectedComponentIn (scalarNonDiffSet σ)ᶜ '' (scalarNonDiffSet σ)ᶜ |
        (C ∩ K).Nonempty}.Finite)
@[simp, grind =] theorem isScalarPiecewiseC1_iff {σ : ℝ → ℝ} :
    IsScalarPiecewiseC1 σ ↔ (∃ L : ℝ≥0, LipschitzWith L σ) ∧ IsClosed (scalarNonDiffSet σ) ∧
      (∀ t ∈ (scalarNonDiffSet σ)ᶜ,
        ContDiffOn ℝ 1 σ (connectedComponentIn (scalarNonDiffSet σ)ᶜ t)) ∧
      (∀ K : Set ℝ, IsCompact K →
        {C ∈ connectedComponentIn (scalarNonDiffSet σ)ᶜ '' (scalarNonDiffSet σ)ᶜ |
          (C ∩ K).Nonempty}.Finite) := by rfl

/-- Scalar piecewise affine Lipschitz activation on $\mathbb{R}$ ($\sigma \in \mathscr{A}$). -/
def IsScalarPiecewiseAffine (σ : ℝ → ℝ) : Prop :=
  IsScalarPiecewiseC1 σ ∧ ∀ t ∈ (scalarNonDiffSet σ)ᶜ,
    ∃ a b : ℝ, ∀ s ∈ connectedComponentIn (scalarNonDiffSet σ)ᶜ t, σ s = a * s + b
@[simp, grind =] theorem isScalarPiecewiseAffine_iff {σ : ℝ → ℝ} :
    IsScalarPiecewiseAffine σ ↔ IsScalarPiecewiseC1 σ ∧ ∀ t ∈ (scalarNonDiffSet σ)ᶜ,
      ∃ a b : ℝ, ∀ s ∈ connectedComponentIn (scalarNonDiffSet σ)ᶜ t, σ s = a * s + b := by rfl

/-- Space $\mathcal{L}(\alpha, \beta)$ of continuous scalar piecewise affine maps with a.e. slopes
in $\{\alpha, \beta\}$. -/
def TwoSlopePiecewiseAffine (α β : ℝ) : Set (ℝ → ℝ) :=
  {σ : ℝ → ℝ | (∀ᵐ t : ℝ, deriv σ t ∈ ({α, β} : Set ℝ)) ∧
    IsScalarPiecewiseAffine σ ∧ Continuous σ}
theorem twoSlopePiecewiseAffine_def (α β : ℝ) : TwoSlopePiecewiseAffine α β =
    {σ : ℝ → ℝ | (∀ᵐ t : ℝ, deriv σ t ∈ ({α, β} : Set ℝ)) ∧
      IsScalarPiecewiseAffine σ ∧ Continuous σ} := by rfl
@[simp, grind =] theorem mem_twoSlopePiecewiseAffine_iff {α β : ℝ} {σ : ℝ → ℝ} :
    σ ∈ TwoSlopePiecewiseAffine α β ↔ (∀ᵐ t : ℝ, deriv σ t ∈ ({α, β} : Set ℝ)) ∧
      IsScalarPiecewiseAffine σ ∧ Continuous σ := by rfl

/-! ### 4. Parametric Layers, Architectural Instances, and Limit Layers -/

/-- Single-cell parametric layer $x \mapsto \ell x + c 1_n + d A^\top \sigma(Bx + b)$. -/
noncomputable def pieceLayer {n : ℕ} (A B : Mat n) (b : Euc n) (ℓ c d : ℝ) (σ : ℝ → ℝ)
    (x : Euc n) : Euc n :=
  ℓ • x + c • onesVec n + d • Aᵀ.toEuclideanLin (entrywiseMap σ (B.toEuclideanLin x + b))
theorem pieceLayer_def {n : ℕ} (A B : Mat n) (b : Euc n) (ℓ c d : ℝ) (σ : ℝ → ℝ) :
    pieceLayer A B b ℓ c d σ = fun x ↦ ℓ • x + c • onesVec n +
      d • Aᵀ.toEuclideanLin (entrywiseMap σ (B.toEuclideanLin x + b)) := by rfl
@[simp, grind =] theorem pieceLayer_apply {n : ℕ} (A B : Mat n) (b : Euc n) (ℓ c d : ℝ)
    (σ : ℝ → ℝ) (x : Euc n) : pieceLayer A B b ℓ c d σ x = ℓ • x + c • onesVec n +
      d • Aᵀ.toEuclideanLin (entrywiseMap σ (B.toEuclideanLin x + b)) := by rfl

/-- Partition-gated parametric vector field $\sum_i 1_{\Omega_i}(x) F_i(x)$. -/
noncomputable def focusMap {n N : ℕ} (Ωs : Fin N → Set (Euc n)) (A B : Mat n) (b : Euc n)
    (ℓ c d : Fin N → ℝ) (σ : Fin N → ℝ → ℝ) (x : Euc n) : Euc n :=
  ∑ i, (Ωs i).indicator (pieceLayer A B b (ℓ i) (c i) (d i) (σ i)) x
theorem focusMap_def {n N : ℕ} (Ωs : Fin N → Set (Euc n)) (A B : Mat n) (b : Euc n)
    (ℓ c d : Fin N → ℝ) (σ : Fin N → ℝ → ℝ) : focusMap Ωs A B b ℓ c d σ = fun x ↦
      ∑ i, (Ωs i).indicator (pieceLayer A B b (ℓ i) (c i) (d i) (σ i)) x := by rfl
@[simp, grind =] theorem focusMap_apply {n N : ℕ} (Ωs : Fin N → Set (Euc n)) (A B : Mat n)
    (b : Euc n) (ℓ c d : Fin N → ℝ) (σ : Fin N → ℝ → ℝ) (x : Euc n) :
    focusMap Ωs A B b ℓ c d σ x =
      ∑ i, (Ωs i).indicator (pieceLayer A B b (ℓ i) (c i) (d i) (σ i)) x := by rfl
/-- Partition-gated layer with rotated linear skip connection $\ell_i O x$. -/
noncomputable def rotatedFocusMap {n N : ℕ} (Ωs : Fin N → Set (Euc n)) (O A B : Mat n) (b : Euc n)
    (ℓ c d : Fin N → ℝ) (σ : Fin N → ℝ → ℝ) (x : Euc n) : Euc n :=
  ∑ i, (Ωs i).indicator (fun z ↦ ℓ i • O.toEuclideanLin z + c i • onesVec n +
    d i • Aᵀ.toEuclideanLin (entrywiseMap (σ i) (B.toEuclideanLin z + b))) x
theorem rotatedFocusMap_def {n N : ℕ} (Ωs : Fin N → Set (Euc n)) (O A B : Mat n) (b : Euc n)
    (ℓ c d : Fin N → ℝ) (σ : Fin N → ℝ → ℝ) : rotatedFocusMap Ωs O A B b ℓ c d σ =
      fun x ↦ ∑ i, (Ωs i).indicator (fun z ↦ ℓ i • O.toEuclideanLin z + c i • onesVec n +
        d i • Aᵀ.toEuclideanLin (entrywiseMap (σ i) (B.toEuclideanLin z + b))) x := by rfl
@[simp, grind =] theorem rotatedFocusMap_apply {n N : ℕ} (Ωs : Fin N → Set (Euc n))
    (O A B : Mat n) (b : Euc n) (ℓ c d : Fin N → ℝ) (σ : Fin N → ℝ → ℝ) (x : Euc n) :
    rotatedFocusMap Ωs O A B b ℓ c d σ x = ∑ i, (Ωs i).indicator
      (fun z ↦ ℓ i • O.toEuclideanLin z + c i • onesVec n +
        d i • Aᵀ.toEuclideanLin (entrywiseMap (σ i) (B.toEuclideanLin z + b))) x := by rfl
/-- Alternating ReLU staircase $\mathrm{ReLU}_k(x) = \sum_i (-1)^i \mathrm{ReLU}(x - x_i)$. -/
def reluStair {k : ℕ} (knots : Fin k → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin k, (-1 : ℝ) ^ (i : ℕ) * Real.relu (x - knots i)
theorem reluStair_def {k : ℕ} (knots : Fin k → ℝ) :
    reluStair knots = fun x ↦ ∑ i : Fin k, (-1 : ℝ) ^ (i : ℕ) * Real.relu (x - knots i) := by rfl
@[simp, grind =] theorem reluStair_apply {k : ℕ} (knots : Fin k → ℝ) (x : ℝ) :
    reluStair knots x = ∑ i : Fin k, (-1 : ℝ) ^ (i : ℕ) * Real.relu (x - knots i) := by rfl
/-- Modified ResNet layer $x \mapsto x - 2 B^\top \mathrm{ReLU}_k(Bx + b)$. -/
noncomputable def modifiedResNetLayer {n k : ℕ} (B : Mat n) (b : Euc n) (knots : Fin k → ℝ)
    (x : Euc n) : Euc n :=
  x - (2 : ℝ) • Bᵀ.toEuclideanLin (entrywiseMap (reluStair knots) (B.toEuclideanLin x + b))
theorem modifiedResNetLayer_def {n k : ℕ} (B : Mat n) (b : Euc n) (knots : Fin k → ℝ) :
    modifiedResNetLayer B b knots = fun x ↦ x - (2 : ℝ) • Bᵀ.toEuclideanLin
      (entrywiseMap (reluStair knots) (B.toEuclideanLin x + b)) := by rfl
@[simp, grind =] theorem modifiedResNetLayer_apply {n k : ℕ} (B : Mat n) (b : Euc n)
    (knots : Fin k → ℝ) (x : Euc n) : modifiedResNetLayer B b knots x = x - (2 : ℝ) •
      Bᵀ.toEuclideanLin (entrywiseMap (reluStair knots) (B.toEuclideanLin x + b)) := by rfl
/-- Generalized sawtooth activation $\sigma_k(x) = x - 2 \mathrm{ReLU}_k(x)$. -/
def genAbsActivation {k : ℕ} (knots : Fin k → ℝ) (x : ℝ) : ℝ := x - 2 * reluStair knots x
theorem genAbsActivation_def {k : ℕ} (knots : Fin k → ℝ) :
    genAbsActivation knots = fun x ↦ x - 2 * reluStair knots x := by rfl
@[simp, grind =] theorem genAbsActivation_apply {k : ℕ} (knots : Fin k → ℝ) (x : ℝ) :
    genAbsActivation knots x = x - 2 * reluStair knots x := by rfl
/-- Modified feedforward layer $x \mapsto A^\top \sigma_k(Bx + b)$. -/
noncomputable def modifiedFeedforwardLayer {n k : ℕ} (A B : Mat n) (b : Euc n) (knots : Fin k → ℝ)
    (x : Euc n) : Euc n :=
  Aᵀ.toEuclideanLin (entrywiseMap (genAbsActivation knots) (B.toEuclideanLin x + b))
theorem modifiedFeedforwardLayer_def {n k : ℕ} (A B : Mat n) (b : Euc n) (knots : Fin k → ℝ) :
    modifiedFeedforwardLayer A B b knots = fun x ↦ Aᵀ.toEuclideanLin
      (entrywiseMap (genAbsActivation knots) (B.toEuclideanLin x + b)) := by rfl
@[simp, grind =] theorem modifiedFeedforwardLayer_apply {n k : ℕ} (A B : Mat n) (b : Euc n)
    (knots : Fin k → ℝ) (x : Euc n) : modifiedFeedforwardLayer A B b knots x =
      Aᵀ.toEuclideanLin (entrywiseMap (genAbsActivation knots) (B.toEuclideanLin x + b)) := by rfl
/-- Half-space sign-gated discontinuous skip layer across $\langle a, x \rangle = 0$. -/
noncomputable def discontinuousSkipLayer {n k : ℕ} (a : Euc n) (B : Mat n) (b : Euc n)
    (knots : Fin k → ℝ) (x : Euc n) : Euc n :=
  ({z | ⟪a, z⟫_ℝ < 0} : Set _).indicator (fun z ↦ -modifiedResNetLayer B b knots z) x +
    ({z | 0 < ⟪a, z⟫_ℝ} : Set _).indicator (modifiedResNetLayer B b knots) x
theorem discontinuousSkipLayer_def {n k : ℕ} (a : Euc n) (B : Mat n) (b : Euc n)
    (knots : Fin k → ℝ) : discontinuousSkipLayer a B b knots = fun x ↦
      ({z | ⟪a, z⟫_ℝ < 0} : Set _).indicator (fun z ↦ -modifiedResNetLayer B b knots z) x +
        ({z | 0 < ⟪a, z⟫_ℝ} : Set _).indicator (modifiedResNetLayer B b knots) x := by rfl
@[simp, grind =] theorem discontinuousSkipLayer_apply {n k : ℕ} (a : Euc n) (B : Mat n)
    (b : Euc n) (knots : Fin k → ℝ) (x : Euc n) : discontinuousSkipLayer a B b knots x =
      ({z | ⟪a, z⟫_ℝ < 0} : Set _).indicator (fun z ↦ -modifiedResNetLayer B b knots z) x +
        ({z | 0 < ⟪a, z⟫_ℝ} : Set _).indicator (modifiedResNetLayer B b knots) x := by rfl

/-- Finite max-min lattice template $\max_{i} \min_{j} (a_{i,j} t + b_{i,j})$ with boolean slope
selectors. -/
structure TwoSlopeMaxMinForm where
  /-- Number of outer maximum groups. -/
  k : ℕ
  /-- Positivity of `k`. -/
  hk : 0 < k
  /-- Inner minimum group sizes. -/
  ℓ : Fin k → ℕ
  /-- Positivity of each `ℓ i`. -/
  hℓ : ∀ i, 0 < ℓ i
  /-- Selector choosing slope `α` (`true`) or `β` (`false`). -/
  slopeChoice : ∀ i : Fin k, Fin (ℓ i) → Bool
  /-- Scalar intercept $b_{i,j}$ of branch `(i, j)`. -/
  intercept : ∀ i : Fin k, Fin (ℓ i) → ℝ
/-- Evaluate a `TwoSlopeMaxMinForm` at slopes $\alpha, \beta$ and scalar input $t$. -/
def TwoSlopeMaxMinForm.eval (S : TwoSlopeMaxMinForm) (α β t : ℝ) : ℝ :=
  (Finset.univ : Finset (Fin S.k)).sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, S.hk⟩⟩) fun i ↦
    (Finset.univ : Finset (Fin (S.ℓ i))).inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, S.hℓ i⟩⟩) fun j ↦
      (if S.slopeChoice i j then α else β) * t + S.intercept i j
theorem TwoSlopeMaxMinForm.eval_def (S : TwoSlopeMaxMinForm) (α β : ℝ) : S.eval α β = fun t ↦
    (Finset.univ : Finset (Fin S.k)).sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, S.hk⟩⟩) fun i ↦
      (Finset.univ : Finset (Fin (S.ℓ i))).inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, S.hℓ i⟩⟩)
        fun j ↦ (if S.slopeChoice i j then α else β) * t + S.intercept i j := by rfl
@[simp, grind =] theorem TwoSlopeMaxMinForm.eval_apply (S : TwoSlopeMaxMinForm) (α β t : ℝ) :
    S.eval α β t =
      (Finset.univ : Finset (Fin S.k)).sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, S.hk⟩⟩) fun i ↦
        (Finset.univ : Finset (Fin (S.ℓ i))).inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, S.hℓ i⟩⟩)
          fun j ↦ (if S.slopeChoice i j then α else β) * t + S.intercept i j := by rfl
/-- Canonical two-branch `TwoSlopeMaxMinForm` representing $\max(\alpha t, \beta t)$. -/
def TwoSlopeMaxMinForm.maxTwoSlopes : TwoSlopeMaxMinForm :=
  ⟨2, Nat.zero_lt_two, fun _ ↦ 1, fun _ ↦ Nat.zero_lt_one, fun i _ ↦ i.val == 0, fun _ _ ↦ 0⟩
/-- Evaluation of `TwoSlopeMaxMinForm.maxTwoSlopes` yields `max (α * t) (β * t)`. -/
theorem TwoSlopeMaxMinForm.eval_maxTwoSlopes (α β t : ℝ) :
    TwoSlopeMaxMinForm.maxTwoSlopes.eval α β t = max (α * t) (β * t) := by
  rw [TwoSlopeMaxMinForm.eval_apply]
  simp only [TwoSlopeMaxMinForm.maxTwoSlopes, add_zero, beq_iff_eq, Fin.val_eq_zero_iff]
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> simp) (max_le ?_ ?_)
  · exact Finset.le_sup' _ (Finset.mem_univ (0 : Fin 2)) |>.trans_eq' (by simp)
  · exact Finset.le_sup' _ (Finset.mem_univ (1 : Fin 2)) |>.trans_eq' (by simp)

/-- Piecewise-constant scalar function $\sum_{i=1}^N 1_{\Omega_i}(x) v_i$. -/
noncomputable def piecewiseConstSum {n N : ℕ} (Ωs : Fin N → Set (Euc n)) (vals : Fin N → ℝ)
    (x : Euc n) : ℝ := ∑ i : Fin N, (Ωs i).indicator (fun _ ↦ vals i) x
theorem piecewiseConstSum_def {n N : ℕ} (Ωs : Fin N → Set (Euc n)) (vals : Fin N → ℝ) :
    piecewiseConstSum Ωs vals = fun x ↦ ∑ i, (Ωs i).indicator (fun _ ↦ vals i) x := by rfl
@[simp, grind =] theorem piecewiseConstSum_apply {n N : ℕ} (Ωs : Fin N → Set (Euc n))
    (vals : Fin N → ℝ) (x : Euc n) :
    piecewiseConstSum Ωs vals x = ∑ i : Fin N, (Ωs i).indicator (fun _ ↦ vals i) x := by rfl

/-- Parameterized limit-layer architecture $\mathcal{F}_\Omega(x; m, q)$. -/
noncomputable def paramFocusLayer {n : ℕ} (Ω : Set (Euc n)) (B : Mat n) (b : Euc n)
    (S : TwoSlopeMaxMinForm) (m q : Euc n → ℝ) (x : Euc n) : Euc n :=
  m x • x + q x • onesVec n + Ω.indicator (fun z ↦ Bᵀ.toEuclideanLin
    (entrywiseMap (S.eval (1 - m z) (-1 - m z)) (B.toEuclideanLin z + b))) x
theorem paramFocusLayer_def {n : ℕ} (Ω : Set (Euc n)) (B : Mat n) (b : Euc n)
    (S : TwoSlopeMaxMinForm) (m q : Euc n → ℝ) : paramFocusLayer Ω B b S m q =
      fun x ↦ m x • x + q x • onesVec n + Ω.indicator (fun z ↦ Bᵀ.toEuclideanLin
        (entrywiseMap (S.eval (1 - m z) (-1 - m z)) (B.toEuclideanLin z + b))) x := by rfl
@[simp, grind =] theorem paramFocusLayer_apply {n : ℕ} (Ω : Set (Euc n)) (B : Mat n) (b : Euc n)
    (S : TwoSlopeMaxMinForm) (m q : Euc n → ℝ) (x : Euc n) : paramFocusLayer Ω B b S m q x =
      m x • x + q x • onesVec n + Ω.indicator (fun z ↦ Bᵀ.toEuclideanLin
        (entrywiseMap (S.eval (1 - m z) (-1 - m z)) (B.toEuclideanLin z + b))) x := by rfl

/-- Explicit ReLU limit layer $m(x) x + q(x) 1_n + (1 - m(x))(x + B^\top b) + 2 B^\top
\mathrm{ReLU}(-Bx - b)$. -/
noncomputable def reluLimitLayer {n : ℕ} (B : Mat n) (b : Euc n) (m q : Euc n → ℝ) (x : Euc n) :
    Euc n := m x • x + q x • onesVec n + (1 - m x) • (x + Bᵀ.toEuclideanLin b) +
      (2 : ℝ) • Bᵀ.toEuclideanLin (entrywiseMap Real.relu (-B.toEuclideanLin x - b))
theorem reluLimitLayer_def {n : ℕ} (B : Mat n) (b : Euc n) (m q : Euc n → ℝ) :
    reluLimitLayer B b m q = fun x ↦ m x • x + q x • onesVec n +
      (1 - m x) • (x + Bᵀ.toEuclideanLin b) +
      (2 : ℝ) • Bᵀ.toEuclideanLin (entrywiseMap Real.relu (-B.toEuclideanLin x - b)) := by rfl
@[simp, grind =] theorem reluLimitLayer_apply {n : ℕ} (B : Mat n) (b : Euc n) (m q : Euc n → ℝ)
    (x : Euc n) : reluLimitLayer B b m q x = m x • x + q x • onesVec n +
      (1 - m x) • (x + Bᵀ.toEuclideanLin b) +
      (2 : ℝ) • Bᵀ.toEuclideanLin (entrywiseMap Real.relu (-B.toEuclideanLin x - b)) := by rfl
/-- Simplified form of `reluLimitLayer` cancelling `m x • x + (1 - m x) • x = x`. -/
theorem reluLimitLayer_eq_add {n : ℕ} (B : Mat n) (b : Euc n) (m q : Euc n → ℝ) (x : Euc n) :
    reluLimitLayer B b m q x = q x • onesVec n + (1 - m x) • Bᵀ.toEuclideanLin b +
      (x + (2 : ℝ) • Bᵀ.toEuclideanLin (entrywiseMap Real.relu (-B.toEuclideanLin x - b))) := by
  rw [reluLimitLayer_apply]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-! ### 5. Subspace Orthogonality and Persistent Subspace Orthogonality -/

/-- Layerwise subspace orthogonality on $\Omega \subseteq \mathbb{R}^n$. -/
def HasSubspaceOrthogonalityOn {n : ℕ} (F : Euc n → Euc n) (Ω : Set (Euc n)) : Prop :=
  (∃ L : ℝ≥0, LipschitzWith L F) ∧ ∀ᵐ x ∂(volume.restrict Ω), DifferentiableAt ℝ F x ∧
    ∃ V : Submodule ℝ (Euc n), V ≠ ⊥ ∧ ∀ v ∈ V, ‖fderiv ℝ F x v‖ = ‖v‖
@[simp, grind =] theorem hasSubspaceOrthogonalityOn_iff {n : ℕ} {F : Euc n → Euc n}
    {Ω : Set (Euc n)} : HasSubspaceOrthogonalityOn F Ω ↔
      (∃ L : ℝ≥0, LipschitzWith L F) ∧ ∀ᵐ x ∂(volume.restrict Ω), DifferentiableAt ℝ F x ∧
        ∃ V : Submodule ℝ (Euc n), V ≠ ⊥ ∧ ∀ v ∈ V, ‖fderiv ℝ F x v‖ = ‖v‖ := by rfl
/-- Rademacher characterization of `HasSubspaceOrthogonalityOn` for Lipschitz maps. -/
theorem hasSubspaceOrthogonalityOn_iff_of_lipschitzWith {n : ℕ} {F : Euc n → Euc n}
    {Ω : Set (Euc n)} {L : ℝ≥0} (hLip : LipschitzWith L F) :
    HasSubspaceOrthogonalityOn F Ω ↔ ∀ᵐ x ∂(volume.restrict Ω),
      ∃ V : Submodule ℝ (Euc n), V ≠ ⊥ ∧ ∀ v ∈ V, ‖fderiv ℝ F x v‖ = ‖v‖ := by
  rw [hasSubspaceOrthogonalityOn_iff]
  refine ⟨fun h ↦ h.2.mono fun _ hx ↦ hx.2, fun h ↦ ⟨⟨L, hLip⟩, ?_⟩⟩
  filter_upwards [ae_restrict_of_ae (hLip.ae_differentiableAt (μ := volume)), h] with x hdiff hV
  exact ⟨hdiff, hV⟩

/-- Forward hidden-state trajectory $x_0 = x$, $x_{\ell+1} = F_\ell(x_\ell)$ across $L$ layers. -/
def layerIter {n L : ℕ} (Fs : Fin L → Euc n → Euc n) (x : Euc n) : Fin (L + 1) → Euc n :=
  Fin.induction (motive := fun _ ↦ Euc n) x (fun i acc ↦ Fs i acc)
theorem layerIter_def {n L : ℕ} (Fs : Fin L → Euc n → Euc n) (x : Euc n) :
    layerIter Fs x = Fin.induction (motive := fun _ ↦ Euc n) x (fun i acc ↦ Fs i acc) := by rfl
@[simp, grind =] theorem layerIter_zero {n L : ℕ} (Fs : Fin L → Euc n → Euc n) (x : Euc n) :
    layerIter Fs x 0 = x := by rw [layerIter_def]; exact Fin.induction_zero _ _
@[simp, grind =] theorem layerIter_succ {n L : ℕ} (Fs : Fin L → Euc n → Euc n) (x : Euc n)
    (i : Fin L) : layerIter Fs x i.succ = Fs i (layerIter Fs x i.castSucc) := by
  rw [layerIter_def]; exact Fin.induction_succ _ _ i

/-- End-to-end $L$-layer network composition $F = F_{L-1} \circ \cdots \circ F_0$. -/
def networkComp {n L : ℕ} (Fs : Fin L → Euc n → Euc n) (x : Euc n) : Euc n :=
  layerIter Fs x (Fin.last L)
theorem networkComp_def {n L : ℕ} (Fs : Fin L → Euc n → Euc n) :
    networkComp Fs = fun x ↦ layerIter Fs x (Fin.last L) := by rfl
@[simp, grind =] theorem networkComp_apply {n L : ℕ} (Fs : Fin L → Euc n → Euc n) (x : Euc n) :
    networkComp Fs x = layerIter Fs x (Fin.last L) := by rfl

/-- Cumulative Jacobian product $F_{j-1}'(x_{j-1}) \cdots F_0'(x_0)$ on `Fin (L + 1)`. -/
noncomputable def layerJacobianProd {n L : ℕ} (Fs : Fin L → Euc n → Euc n) (x : Euc n) :
    Fin (L + 1) → (Euc n →L[ℝ] Euc n) :=
  Fin.induction (motive := fun _ ↦ Euc n →L[ℝ] Euc n) (ContinuousLinearMap.id ℝ (Euc n))
    (fun k acc ↦ (fderiv ℝ (Fs k) (layerIter Fs x k.castSucc)).comp acc)
theorem layerJacobianProd_def {n L : ℕ} (Fs : Fin L → Euc n → Euc n) (x : Euc n) :
    layerJacobianProd Fs x = Fin.induction (motive := fun _ ↦ Euc n →L[ℝ] Euc n)
      (ContinuousLinearMap.id ℝ (Euc n))
      (fun k acc ↦ (fderiv ℝ (Fs k) (layerIter Fs x k.castSucc)).comp acc) := by rfl
@[simp, grind =] theorem layerJacobianProd_zero {n L : ℕ} (Fs : Fin L → Euc n → Euc n)
    (x : Euc n) : layerJacobianProd Fs x 0 = ContinuousLinearMap.id ℝ (Euc n) := by
  rw [layerJacobianProd_def]; exact Fin.induction_zero _ _
@[simp, grind =] theorem layerJacobianProd_succ {n L : ℕ} (Fs : Fin L → Euc n → Euc n)
    (x : Euc n) (k : Fin L) : layerJacobianProd Fs x k.succ =
      (fderiv ℝ (Fs k) (layerIter Fs x k.castSucc)).comp (layerJacobianProd Fs x k.castSucc) := by
  rw [layerJacobianProd_def]; exact Fin.induction_succ _ _ k

/-- Prefix Jacobian $F_{\ell-1}'(x_{\ell-1}) \cdots F_0'(x_0)$ entering layer $\ell$. -/
noncomputable def prefixJacobianCLM {n L : ℕ} (Fs : Fin L → Euc n → Euc n) (x : Euc n)
    (ℓ : Fin L) : Euc n →L[ℝ] Euc n := layerJacobianProd Fs x ℓ.castSucc
theorem prefixJacobianCLM_def {n L : ℕ} (Fs : Fin L → Euc n → Euc n) (x : Euc n) :
    prefixJacobianCLM Fs x = fun ℓ ↦ layerJacobianProd Fs x ℓ.castSucc := by rfl
@[simp, grind =] theorem prefixJacobianCLM_apply {n L : ℕ} (Fs : Fin L → Euc n → Euc n)
    (x : Euc n) (ℓ : Fin L) :
    prefixJacobianCLM Fs x ℓ = layerJacobianProd Fs x ℓ.castSucc := by rfl

/-- Pulled-back isometric subspace $W_x = \bigcap_\ell (F_{\ell-1}'(x_{\ell-1}) \cdots
F_0'(x_0))^{-1}(V_\ell)$. -/
noncomputable def pulledBackSubspace {n L : ℕ} (Fs : Fin L → Euc n → Euc n)
    (V : Fin L → Submodule ℝ (Euc n)) (x : Euc n) : Submodule ℝ (Euc n) :=
  ⨅ ℓ : Fin L, (V ℓ).comap (prefixJacobianCLM Fs x ℓ).toLinearMap
theorem pulledBackSubspace_def {n L : ℕ} (Fs : Fin L → Euc n → Euc n)
    (V : Fin L → Submodule ℝ (Euc n)) (x : Euc n) : pulledBackSubspace Fs V x =
      ⨅ ℓ : Fin L, (V ℓ).comap (prefixJacobianCLM Fs x ℓ).toLinearMap := by rfl
@[simp, grind =] theorem mem_pulledBackSubspace_iff {n L : ℕ} {Fs : Fin L → Euc n → Euc n}
    {V : Fin L → Submodule ℝ (Euc n)} {x v : Euc n} :
    v ∈ pulledBackSubspace Fs V x ↔ ∀ ℓ : Fin L, prefixJacobianCLM Fs x ℓ v ∈ V ℓ := by
  rw [pulledBackSubspace_def, Submodule.mem_iInf]
  simp only [Submodule.mem_comap, ContinuousLinearMap.coe_coe]
/-- Chain-rule formula for the Fréchet derivative of `y ↦ layerIter Fs y j`. -/
theorem hasFDerivAt_layerIter {n L : ℕ} {Fs : Fin L → Euc n → Euc n} {x : Euc n}
    (hdiff : ∀ ℓ : Fin L, DifferentiableAt ℝ (Fs ℓ) (layerIter Fs x ℓ.castSucc))
    (j : Fin (L + 1)) : HasFDerivAt (fun y ↦ layerIter Fs y j) (layerJacobianProd Fs x j) x :=
  Fin.induction (by rw [funext fun y ↦ layerIter_zero Fs y, layerJacobianProd_zero]
                    exact hasFDerivAt_id x)
    (fun k ih ↦ by rw [funext fun y ↦ layerIter_succ Fs y k, layerJacobianProd_succ]
                   exact (hdiff k).hasFDerivAt.comp x ih) j
/-- Norm preservation along `pulledBackSubspace` across all prefix Jacobian products. -/
theorem norm_layerJacobianProd_eq_of_mem_pulledBackSubspace {n L : ℕ} {Fs : Fin L → Euc n → Euc n}
    {V : Fin L → Submodule ℝ (Euc n)} {x v : Euc n}
    (hiso : ∀ ℓ : Fin L, ∀ w ∈ V ℓ, ‖fderiv ℝ (Fs ℓ) (layerIter Fs x ℓ.castSucc) w‖ = ‖w‖)
    (hv : v ∈ pulledBackSubspace Fs V x) (j : Fin (L + 1)) :
    ‖layerJacobianProd Fs x j v‖ = ‖v‖ := by
  refine Fin.induction (by simp) (fun k ih ↦ ?_) j
  have hmem : layerJacobianProd Fs x k.castSucc v ∈ V k := by
    simpa only [prefixJacobianCLM_apply] using mem_pulledBackSubspace_iff.mp hv k
  rw [layerJacobianProd_succ, ContinuousLinearMap.comp_apply, hiso k _ hmem, ih]

/-- Persistent subspace orthogonality (PSO) of an $L$-layer network on $\Omega$. -/
def HasPersistentSubspaceOrthogonalityOn {n L : ℕ} (Fs : Fin L → Euc n → Euc n)
    (Ω : Set (Euc n)) : Prop :=
  (∀ ℓ : Fin L, ∃ K : ℝ≥0, LipschitzWith K (Fs ℓ)) ∧
    ∃ V : Fin L → Euc n → Submodule ℝ (Euc n),
      (∀ ℓ : Fin L, ∀ᵐ x ∂(volume.restrict Ω),
        DifferentiableAt ℝ (Fs ℓ) (layerIter Fs x ℓ.castSucc) ∧
          V ℓ (layerIter Fs x ℓ.castSucc) ≠ ⊥ ∧
          ∀ v ∈ V ℓ (layerIter Fs x ℓ.castSucc),
            ‖fderiv ℝ (Fs ℓ) (layerIter Fs x ℓ.castSucc) v‖ = ‖v‖) ∧
      (∀ᵐ x ∂(volume.restrict Ω),
        pulledBackSubspace Fs (fun ℓ ↦ V ℓ (layerIter Fs x ℓ.castSucc)) x ≠ ⊥)
@[simp, grind =] theorem hasPersistentSubspaceOrthogonalityOn_iff {n L : ℕ}
    {Fs : Fin L → Euc n → Euc n} {Ω : Set (Euc n)} :
    HasPersistentSubspaceOrthogonalityOn Fs Ω ↔
      (∀ ℓ : Fin L, ∃ K : ℝ≥0, LipschitzWith K (Fs ℓ)) ∧
        ∃ V : Fin L → Euc n → Submodule ℝ (Euc n),
          (∀ ℓ : Fin L, ∀ᵐ x ∂(volume.restrict Ω),
            DifferentiableAt ℝ (Fs ℓ) (layerIter Fs x ℓ.castSucc) ∧
              V ℓ (layerIter Fs x ℓ.castSucc) ≠ ⊥ ∧
              ∀ v ∈ V ℓ (layerIter Fs x ℓ.castSucc),
                ‖fderiv ℝ (Fs ℓ) (layerIter Fs x ℓ.castSucc) v‖ = ‖v‖) ∧
          (∀ᵐ x ∂(volume.restrict Ω),
            pulledBackSubspace Fs (fun ℓ ↦ V ℓ (layerIter Fs x ℓ.castSucc)) x ≠ ⊥) := by rfl

end Papers.arxiv_2508_02882
