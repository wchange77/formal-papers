module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdessalam Ed-dib, Zhanibek Datbayev, Amine
   Mohamed Aboussalah, "GeLoRA: Geometric Adaptive Ranks For Efficient LoRA Fine-tuning",
   arXiv:2412.09250 (v1), https://arxiv.org/abs/2412.09250v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_09250.IntrinsicDimension
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Topology.Compactness.Lindelof
import TauCeti.Analysis.Calculus.Sard.LowDimension
import TauCeti.Analysis.Calculus.Sard.OutermostStratum

/-!
# Jacobian Rank Bound and Parameter Optimization Lower Bound for Transformer Blocks

This module formalizes Section 3.2 (Theorem 3.2, Corollary 3.2.1, and Conjecture 3.1) and
Appendix B.2.2–B.2.3 & B.3 (`Project/Approach/theoretical_formulation.tex`, lines 141–168;
`Project/Appendix/pseudo_code_proofs.tex`, lines 84–168) of *GeLoRA: Geometric Adaptive Ranks For
Efficient LoRA Fine-tuning* by Abdessalam Ed-dib, Zhanibek Datbayev, and Amine Mohamed Aboussalah
(`arXiv:2412.09250v1`).

We define the pointwise Fréchet-derivative rank (`jacobianRank`) and the hidden-state supremum rank
of a transformer block (`transformerBlockRank`). Using countable Lindelöf chart coverings of
`HasLocalSmoothChart` domains together with the Morse–Sard theorem on critical values
(`TauCeti.addHaar_image_criticalPoints_eq_zero`) and the low-dimensional Haar image vanishing
theorem (`DifferentiableOn.addHaar_image_eq_zero_of_finrank_lt_finrank`) on slice charts of
`Manifold.IsEmbeddedSubmanifold`, we prove Theorem 3.2 (`d_curr ≤ transformerBlockRank T H_prev θ`)
and Corollary 3.2.1 (`max(d_curr - d_prev, 0) ≤ N_prev`) without auxiliary rank assumptions. We
also formalize the restricted tangent-subspace rank subadditivity decomposition of Appendix B.2.3
on `Manifold.submanifoldTangentSubspace`, Conjecture 3.1 on fine-tuning rank dynamics (together
with conditional gap monotonicity, non-constant inhabitation, and independence from stepwise rank
bounds), and a concrete residual-parameter linear block witness achieving equality in both bounds.

## Main declarations

* `Papers.arxiv_2412_09250.jacobianRank`,
  `Papers.arxiv_2412_09250.jacobianRank_comp_le_left`,
  `Papers.arxiv_2412_09250.jacobianRank_comp_le_right`: pointwise Fréchet-derivative rank and
  chain-rule rank bounds.
* `Papers.arxiv_2412_09250.transformerBlockRank`,
  `Papers.arxiv_2412_09250.bddAbove_transformerBlockRanks`,
  `Papers.arxiv_2412_09250.jacobianRank_le_transformerBlockRank`: supremum Jacobian rank of a
  transformer block over an input hidden-state set.
* `Papers.arxiv_2412_09250.rank_bound_transformer_block`,
  `Papers.arxiv_2412_09250.rank_bound_transformer_block_submanifold`: lower bound on
  `transformerBlockRank` by the embedded output submanifold dimension `d_curr` and `intrinsicDim`.
* `Papers.arxiv_2412_09250.finrank_map_prod_le_add`,
  `Papers.arxiv_2412_09250.finrank_map_fderiv_submanifoldTangentSubspace_le_add`: subadditivity
  of linear-map and differential rank across product subspaces and `submanifoldTangentSubspace`.
* `Papers.arxiv_2412_09250.param_bound_transformer_block`,
  `Papers.arxiv_2412_09250.param_bound_transformer_block_submanifold`: lower bound
  `max(d_curr - d_prev, 0) ≤ N_prev` on active optimization parameter dimension.
* `Papers.arxiv_2412_09250.blockOutputSet`,
  `Papers.arxiv_2412_09250.TransformerRankBoundDynamicsConjecture`,
  `Papers.arxiv_2412_09250.transformerRankGap_anti_of_conjecture`,
  `Papers.arxiv_2412_09250.exists_transformerRankBoundDynamicsConjecture`,
  `Papers.arxiv_2412_09250.exists_stepwise_rank_bound_not_conjecture`: output hidden-state image,
  fine-tuning rank dynamics conjecture predicate in terms of `intrinsicDim`, conditional gap
  monotonicity, genuine `ℝ³` embedded-submanifold inhabitation, and independence.
* `Papers.arxiv_2412_09250.isEmbeddedSubmanifold_lastCoordZero`,
  `Papers.arxiv_2412_09250.benchmarkTransformerBlock`,
  `Papers.arxiv_2412_09250.benchmarkTransformerBlock_sharp_bounds`: coordinate-hyperplane
  submanifold lemma and `ℝ² × ℝ² →L[ℝ] ℝ³` block witness verifying joint satisfiability and
  sharpness on smooth embedded submanifolds.

## Source correspondence

* Formalized version: `arXiv:2412.09250v1` (`template.tex`).
* Theorem 3.2 (`\label{rank_theorem}`, `Project/Approach/theoretical_formulation.tex`, line 141;
  proved in `Project/Appendix/pseudo_code_proofs.tex`, line 84): `jacobianRank`,
  `jacobianRank_comp_le_left`, `transformerBlockRank`, `rank_bound_transformer_block`,
  `rank_bound_transformer_block_submanifold`.
* Corollary 3.2.1 (`\label{corollary}`, `Project/Approach/theoretical_formulation.tex`, line 150;
  proved in `Project/Appendix/pseudo_code_proofs.tex`, line 117): `finrank_map_prod_le_add`,
  `finrank_map_fderiv_submanifoldTangentSubspace_le_add`, `param_bound_transformer_block`,
  `param_bound_transformer_block_submanifold`, `benchmarkTransformerBlock`,
  `benchmarkTransformerBlock_sharp_bounds`.
* Conjecture 3.1 (`\label{conjecture}`, `Project/Approach/theoretical_formulation.tex`, line 161;
  `Project/Appendix/pseudo_code_proofs.tex`, line 157): `blockOutputSet`,
  `TransformerRankBoundDynamicsConjecture`, `transformerRankGap_anti_of_conjecture`,
  `exists_transformerRankBoundDynamicsConjecture`, `exists_stepwise_rank_bound_not_conjecture`.

## Formalization Notes

None.
-/

public section

open scoped ContDiff Manifold Topology
open Filter Function MeasureTheory Set

namespace Papers.arxiv_2412_09250

section JacobianRank

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The rank of the Fréchet derivative `fderiv ℝ f x : E →L[ℝ] F` of a map `f : E → F` at `x : E`,
defined as the finite dimension `Module.finrank ℝ` of its linear range. -/
noncomputable def jacobianRank (f : E → F) (x : E) : ℕ :=
  Module.finrank ℝ (LinearMap.range ((fderiv ℝ f x : E →L[ℝ] F) : E →ₗ[ℝ] F))

lemma jacobianRank_def (f : E → F) (x : E) :
    jacobianRank f x =
      Module.finrank ℝ (LinearMap.range ((fderiv ℝ f x : E →L[ℝ] F) : E →ₗ[ℝ] F)) := by
  rfl

/-- The Jacobian rank of `f : E → F` at `x` is at most the codomain dimension
`Module.finrank ℝ F`. -/
theorem jacobianRank_le_finrank_codomain [FiniteDimensional ℝ F] (f : E → F) (x : E) :
    jacobianRank f x ≤ Module.finrank ℝ F :=
  Submodule.finrank_le _

/-- The Jacobian rank of `f : E → F` at `x` is at most the domain dimension
`Module.finrank ℝ E`. -/
theorem jacobianRank_le_finrank_domain [FiniteDimensional ℝ E] (f : E → F) (x : E) :
    jacobianRank f x ≤ Module.finrank ℝ E := by
  rw [jacobianRank_def]
  have h := LinearMap.finrank_range_add_finrank_ker ((fderiv ℝ f x : E →L[ℝ] F) : E →ₗ[ℝ] F)
  omega

/-- Chain-rule left rank inequality: if `f` is differentiable at `x` and `g` is differentiable at
`f x` into a finite-dimensional space `G`, then `jacobianRank (g ∘ f) x ≤ jacobianRank g (f x)`. -/
theorem jacobianRank_comp_le_left [FiniteDimensional ℝ G]
    {g : F → G} {f : E → F} {x : E}
    (hg : DifferentiableAt ℝ g (f x)) (hf : DifferentiableAt ℝ f x) :
    jacobianRank (g ∘ f) x ≤ jacobianRank g (f x) := by
  rw [jacobianRank_def, jacobianRank_def, fderiv_comp x hg hf]
  refine Submodule.finrank_mono ?_
  rintro _ ⟨v, rfl⟩
  exact ⟨fderiv ℝ f x v, rfl⟩

/-- Chain-rule right rank inequality: if `f` is differentiable at `x` on a finite-dimensional
domain `E` and `g` is differentiable at `f x`, then `jacobianRank (g ∘ f) x ≤ jacobianRank f x`. -/
theorem jacobianRank_comp_le_right [FiniteDimensional ℝ E]
    {g : F → G} {f : E → F} {x : E}
    (hg : DifferentiableAt ℝ g (f x)) (hf : DifferentiableAt ℝ f x) :
    jacobianRank (g ∘ f) x ≤ jacobianRank f x := by
  rw [jacobianRank_def, jacobianRank_def, fderiv_comp x hg hf]
  have hrange : LinearMap.range
      ((((fderiv ℝ g (f x)).comp (fderiv ℝ f x) : E →L[ℝ] G) : E →ₗ[ℝ] G)) =
      Submodule.map ((fderiv ℝ g (f x) : F →L[ℝ] G) : F →ₗ[ℝ] G)
        (LinearMap.range ((fderiv ℝ f x : E →L[ℝ] F) : E →ₗ[ℝ] F)) := by
    ext z
    simp [LinearMap.range_comp]
  rw [hrange]
  exact Submodule.finrank_map_le _ _

private lemma not_surjective_fderiv_of_jacobianRank_lt
    {f : E → F} {x : E} (hlt : jacobianRank f x < Module.finrank ℝ F) :
    ¬ Function.Surjective (fderiv ℝ f x) := by
  intro hsurj
  have htop : LinearMap.range ((fderiv ℝ f x : E →L[ℝ] F) : E →ₗ[ℝ] F) = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  have heq : jacobianRank f x = Module.finrank ℝ F := by
    rw [jacobianRank_def, htop, finrank_top]
  exact hlt.ne heq

end JacobianRank

section TransformerBlockBounds

/-- For a map
`T : EuclideanSpace ℝ (Fin n_prev) × EuclideanSpace ℝ (Fin p_prev) → EuclideanSpace ℝ (Fin n_curr)`
evaluated at parameter vector `θ` across a hidden-state subset `H_prev`, the transformer block rank
is the supremum `sSup {r : ℕ | ∃ x ∈ H_prev, jacobianRank T (x, θ) = r}` of the Jacobian ranks over
`x ∈ H_prev`. -/
noncomputable def transformerBlockRank {n_prev p_prev n_curr : ℕ}
    (T : EuclideanSpace ℝ (Fin n_prev) × EuclideanSpace ℝ (Fin p_prev) →
      EuclideanSpace ℝ (Fin n_curr))
    (H_prev : Set (EuclideanSpace ℝ (Fin n_prev)))
    (θ : EuclideanSpace ℝ (Fin p_prev)) : ℕ :=
  sSup {r : ℕ | ∃ x ∈ H_prev, jacobianRank T (x, θ) = r}

lemma transformerBlockRank_def {n_prev p_prev n_curr : ℕ}
    (T : EuclideanSpace ℝ (Fin n_prev) × EuclideanSpace ℝ (Fin p_prev) →
      EuclideanSpace ℝ (Fin n_curr))
    (H_prev : Set (EuclideanSpace ℝ (Fin n_prev)))
    (θ : EuclideanSpace ℝ (Fin p_prev)) :
    transformerBlockRank T H_prev θ =
      sSup {r : ℕ | ∃ x ∈ H_prev, jacobianRank T (x, θ) = r} := by
  rfl

/-- The set of Jacobian ranks of `T` evaluated at `(x, θ)` for `x ∈ H_prev` is bounded above by the
codomain ambient dimension `n_curr`. -/
theorem bddAbove_transformerBlockRanks {n_prev p_prev n_curr : ℕ}
    (T : EuclideanSpace ℝ (Fin n_prev) × EuclideanSpace ℝ (Fin p_prev) →
      EuclideanSpace ℝ (Fin n_curr))
    (H_prev : Set (EuclideanSpace ℝ (Fin n_prev)))
    (θ : EuclideanSpace ℝ (Fin p_prev)) :
    BddAbove {r : ℕ | ∃ x ∈ H_prev, jacobianRank T (x, θ) = r} := by
  refine ⟨n_curr, ?_⟩
  rintro r ⟨x, _, rfl⟩
  calc
    jacobianRank T (x, θ) ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n_curr)) :=
      jacobianRank_le_finrank_codomain T (x, θ)
    _ = n_curr := finrank_euclideanSpace_fin

/-- For every hidden state `x ∈ H_prev`, the pointwise Jacobian rank `jacobianRank T (x, θ)` is at
most `transformerBlockRank T H_prev θ`. -/
theorem jacobianRank_le_transformerBlockRank {n_prev p_prev n_curr : ℕ}
    (T : EuclideanSpace ℝ (Fin n_prev) × EuclideanSpace ℝ (Fin p_prev) →
      EuclideanSpace ℝ (Fin n_curr))
    {H_prev : Set (EuclideanSpace ℝ (Fin n_prev))}
    {x : EuclideanSpace ℝ (Fin n_prev)} (hx : x ∈ H_prev)
    (θ : EuclideanSpace ℝ (Fin p_prev)) :
    jacobianRank T (x, θ) ≤ transformerBlockRank T H_prev θ := by
  rw [transformerBlockRank_def]
  exact le_csSup (bddAbove_transformerBlockRanks T H_prev θ) ⟨x, hx, rfl⟩

private lemma exists_countable_chart_cover {D d : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin D))} (hM : HasLocalSmoothChart M d) :
    ∃ (S : Set (EuclideanSpace ℝ (Fin D)))
      (U : EuclideanSpace ℝ (Fin D) → Set (EuclideanSpace ℝ (Fin D)))
      (φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)),
      S.Countable ∧ S ⊆ M ∧
      (∀ x ∈ S, IsOpen (U x) ∧ ContDiff ℝ ∞ (φ x) ∧ Set.range (φ x) ∩ U x = M ∩ U x) ∧
      M ⊆ ⋃ x ∈ S, U x := by
  classical
  rw [hasLocalSmoothChart_iff] at hM
  let U : EuclideanSpace ℝ (Fin D) → Set (EuclideanSpace ℝ (Fin D)) :=
    fun x ↦ if hx : x ∈ M then (hM x hx).choose else ∅
  let φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D) :=
    fun x ↦ if hx : x ∈ M then (hM x hx).choose_spec.choose else 0
  have hspec : ∀ x (hx : x ∈ M),
      IsOpen (U x) ∧ x ∈ U x ∧ ContDiff ℝ ∞ (φ x) ∧ Set.range (φ x) ∩ U x = M ∩ U x := by
    intro x hx
    simpa only [U, φ, hx, ↓reduceDIte] using (hM x hx).choose_spec.choose_spec
  have hnhds : ∀ x ∈ M, U x ∈ 𝓝 x := fun x hx ↦ (hspec x hx).1.mem_nhds (hspec x hx).2.1
  obtain ⟨S, hS_count, hSM, hcover⟩ :=
    (HereditarilyLindelofSpace.isLindelof M).elim_nhds_subcover U hnhds
  refine ⟨S, U, φ, hS_count, hSM, fun x hxS ↦ ?_, hcover⟩
  obtain ⟨h1, _, h3, h4⟩ := hspec x (hSM x hxS)
  exact ⟨h1, h3, h4⟩

private lemma exists_slice_ball_of_isEmbeddedSubmanifold {D d : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin D))}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ d M)
    (hne : M.Nonempty) :
    ∃ (U_tgt : Set (EuclideanSpace ℝ (Fin D)))
      (π : EuclideanSpace ℝ (Fin D) → (Fin d → ℝ))
      (z₀ : Fin d → ℝ) (δ : ℝ),
      IsOpen U_tgt ∧ 0 < δ ∧
      (∀ y ∈ U_tgt, ContDiffAt ℝ ∞ π y) ∧
      ∀ z ∈ Metric.ball z₀ δ, ∃ y ∈ M ∩ U_tgt, π y = z := by
  obtain ⟨y₀, hy₀⟩ := hne
  obtain ⟨_, hcharts⟩ := (Manifold.isEmbeddedSubmanifold_iff _ _ _ _).mp hM
  obtain ⟨e, hy₀_src, hslice, he_mdiff, _⟩ := hcharts y₀ hy₀
  have he_diff : ContDiffOn ℝ ∞ e e.source := contMDiffOn_iff_contDiffOn.mp he_mdiff
  have hey₀_2 : (e y₀).2 = 0 := (hslice y₀ hy₀_src).mp hy₀
  have hey₀_tgt : ((e y₀).1,
      (0 : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin D)) - d) → ℝ)) ∈ e.target := by
    have heq : ((e y₀).1,
        (0 : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin D)) - d) → ℝ)) = e y₀ :=
      Prod.ext rfl hey₀_2.symm
    rw [heq]
    exact e.map_source hy₀_src
  have hslice_open : IsOpen {z : Fin d → ℝ |
      (z, (0 : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin D)) - d) → ℝ)) ∈ e.target} :=
    e.open_target.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨δ, hδ, hball_tgt⟩ := Metric.isOpen_iff.mp hslice_open (e y₀).1 hey₀_tgt
  refine ⟨e.source, fun y ↦ (e y).1, (e y₀).1, δ, e.open_source, hδ, ?_, ?_⟩
  · intro y hy
    exact contDiff_fst.contDiffAt.comp y (he_diff.contDiffAt (e.open_source.mem_nhds hy))
  · intro z hz
    have hz_tgt := hball_tgt hz
    let y := e.symm (z, 0)
    have hy_src : y ∈ e.source := e.map_target hz_tgt
    have hey : e y = (z, 0) := e.right_inv hz_tgt
    have hyM : y ∈ M := by rw [hslice y hy_src, hey]
    refine ⟨y, ⟨hyM, hy_src⟩, ?_⟩
    change (e y).1 = z
    rw [hey]

/-- If `T : ℝ^{n_prev} × ℝ^{p_prev} → ℝ^{n_curr}` is `C^∞` smooth, `H_prev` admits local
`d_prev`-dimensional smooth charts, and `H_curr` is a nonempty `d_curr`-dimensional `C^∞` embedded
submanifold contained in the fixed-parameter image `(fun x ↦ T (x, θ)) '' H_prev`, then
`d_curr ≤ transformerBlockRank T H_prev θ`. -/
theorem rank_bound_transformer_block {n_prev p_prev n_curr d_prev d_curr : ℕ}
    {T : EuclideanSpace ℝ (Fin n_prev) × EuclideanSpace ℝ (Fin p_prev) →
      EuclideanSpace ℝ (Fin n_curr)}
    (hT : ContDiff ℝ ∞ T)
    {H_prev : Set (EuclideanSpace ℝ (Fin n_prev))}
    (hH_prev : HasLocalSmoothChart H_prev d_prev)
    (θ : EuclideanSpace ℝ (Fin p_prev))
    {H_curr : Set (EuclideanSpace ℝ (Fin n_curr))}
    (hH_curr : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n_curr)) ∞ d_curr H_curr)
    (hH_ne : H_curr.Nonempty)
    (hsub : H_curr ⊆ (fun x ↦ T (x, θ)) '' H_prev) :
    d_curr ≤ transformerBlockRank T H_prev θ := by
  by_contra hnot
  have hrank_lt : transformerBlockRank T H_prev θ < d_curr := Nat.lt_of_not_ge hnot
  obtain ⟨U_tgt, π, z₀, δ, _, hδ, hπ, hball⟩ :=
    exists_slice_ball_of_isEmbeddedSubmanifold hH_curr hH_ne
  obtain ⟨S, U, φ, hS_count, _, hcharts, hcover⟩ := exists_countable_chart_cover hH_prev
  let W : EuclideanSpace ℝ (Fin n_prev) → Set (EuclideanSpace ℝ (Fin d_prev)) :=
    fun x ↦ {u | φ x u ∈ U x ∧ T (φ x u, θ) ∈ U_tgt}
  let h : EuclideanSpace ℝ (Fin n_prev) → EuclideanSpace ℝ (Fin d_prev) → (Fin d_curr → ℝ) :=
    fun x u ↦ π (T (φ x u, θ))
  have h_null : ∀ x ∈ S, MeasureTheory.volume (h x '' W x) = 0 := by
    intro x hxS
    obtain ⟨_, hφ_smooth, hrange⟩ := hcharts x hxS
    let ψ : EuclideanSpace ℝ (Fin d_prev) →
        EuclideanSpace ℝ (Fin n_prev) × EuclideanSpace ℝ (Fin p_prev) :=
      fun u ↦ (φ x u, θ)
    have hψ_smooth : ContDiff ℝ ∞ ψ := hφ_smooth.prodMk contDiff_const
    have h_smooth : ∀ u ∈ W x, ContDiffAt ℝ ∞ (h x) u := by
      intro u hu
      exact (hπ (T (ψ u)) hu.2).comp u (hT.contDiffAt.comp u hψ_smooth.contDiffAt)
    have h_crit : ∀ u ∈ W x, ¬ Function.Surjective (fderiv ℝ (h x) u) := by
      intro u hu
      have hφu_mem : φ x u ∈ H_prev := by
        have hmem : φ x u ∈ Set.range (φ x) ∩ U x := ⟨⟨u, rfl⟩, hu.1⟩
        rw [hrange] at hmem
        exact hmem.1
      have hπ_diff : DifferentiableAt ℝ π (T (ψ u)) :=
        (hπ (T (ψ u)) hu.2).differentiableAt (by simp)
      have hT_diff : DifferentiableAt ℝ T (ψ u) := hT.differentiable (by simp) (ψ u)
      have hψ_diff : DifferentiableAt ℝ ψ u := hψ_smooth.differentiable (by simp) u
      have hlt : jacobianRank (h x) u < Module.finrank ℝ (Fin d_curr → ℝ) := by
        calc
          jacobianRank (h x) u = jacobianRank (π ∘ (T ∘ ψ)) u := rfl
          _ ≤ jacobianRank (T ∘ ψ) u :=
            jacobianRank_comp_le_right hπ_diff (hT_diff.comp u hψ_diff)
          _ ≤ jacobianRank T (ψ u) := jacobianRank_comp_le_left hT_diff hψ_diff
          _ = jacobianRank T (φ x u, θ) := rfl
          _ ≤ transformerBlockRank T H_prev θ :=
            jacobianRank_le_transformerBlockRank T hφu_mem θ
          _ < d_curr := hrank_lt
          _ = Module.finrank ℝ (Fin d_curr → ℝ) := (Module.finrank_fin_fun ℝ).symm
      exact not_surjective_fderiv_of_jacobianRank_lt hlt
    have hsard : MeasureTheory.volume
        (h x '' (W x ∩ {u | ¬ Function.Surjective (fderiv ℝ (h x) u)})) = 0 :=
      TauCeti.addHaar_image_criticalPoints_eq_zero (U := W x) MeasureTheory.volume
        h_smooth (by simp)
    have hinter : W x ∩ {u | ¬ Function.Surjective (fderiv ℝ (h x) u)} = W x :=
      Set.inter_eq_self_of_subset_left fun u hu ↦ h_crit u hu
    rwa [hinter] at hsard
  have hball_sub : Metric.ball z₀ δ ⊆ ⋃ x ∈ S, h x '' W x := by
    intro z hz
    obtain ⟨y, ⟨hy_curr, hy_tgt⟩, hπy⟩ := hball z hz
    obtain ⟨x₀, hx₀_prev, hTx₀⟩ := hsub hy_curr
    have hTx₀' : T (x₀, θ) = y := hTx₀
    obtain ⟨x, hxS, hx₀_Ux⟩ := Set.mem_iUnion₂.mp (hcover hx₀_prev)
    obtain ⟨_, _, hrange⟩ := hcharts x hxS
    have hx₀_range : x₀ ∈ Set.range (φ x) ∩ U x := by
      rw [hrange]
      exact ⟨hx₀_prev, hx₀_Ux⟩
    obtain ⟨u, hφu⟩ := hx₀_range.1
    refine Set.mem_iUnion₂.mpr ⟨x, hxS, u, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · rw [hφu]
        exact hx₀_Ux
      · rw [hφu, hTx₀']
        exact hy_tgt
    · change π (T (φ x u, θ)) = z
      rw [hφu, hTx₀', hπy]
  have hunion_null : MeasureTheory.volume (⋃ x ∈ S, h x '' W x) = 0 :=
    (MeasureTheory.measure_biUnion_null_iff hS_count).mpr h_null
  have hball_null : MeasureTheory.volume (Metric.ball z₀ δ) = 0 :=
    MeasureTheory.measure_mono_null hball_sub hunion_null
  exact (Metric.measure_ball_pos MeasureTheory.volume z₀ hδ).ne' hball_null

/-- When both `H_prev` and `H_curr` are `C^∞` embedded submanifolds of dimensions `d_prev` and
`d_curr` with `H_curr` nonempty and `H_curr ⊆ (fun x ↦ T (x, θ)) '' H_prev` under a `C^∞` map `T`,
both `d_curr` and `intrinsicDim H_curr` are bounded above by `transformerBlockRank T H_prev θ`. -/
theorem rank_bound_transformer_block_submanifold {n_prev p_prev n_curr d_prev d_curr : ℕ}
    {T : EuclideanSpace ℝ (Fin n_prev) × EuclideanSpace ℝ (Fin p_prev) →
      EuclideanSpace ℝ (Fin n_curr)}
    (hT : ContDiff ℝ ∞ T)
    {H_prev : Set (EuclideanSpace ℝ (Fin n_prev))}
    (hH_prev : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n_prev)) ∞ d_prev H_prev)
    (θ : EuclideanSpace ℝ (Fin p_prev))
    {H_curr : Set (EuclideanSpace ℝ (Fin n_curr))}
    (hH_curr : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n_curr)) ∞ d_curr H_curr)
    (hH_ne : H_curr.Nonempty)
    (hsub : H_curr ⊆ (fun x ↦ T (x, θ)) '' H_prev) :
    d_curr ≤ transformerBlockRank T H_prev θ ∧
    intrinsicDim H_curr ≤ transformerBlockRank T H_prev θ := by
  have hd : d_curr ≤ transformerBlockRank T H_prev θ :=
    rank_bound_transformer_block hT (hasLocalSmoothChart_of_isEmbeddedSubmanifold hH_prev) θ
      hH_curr hH_ne hsub
  refine ⟨hd, ?_⟩
  rw [intrinsicDim_eq_of_isEmbeddedSubmanifold hH_curr hH_ne]
  exact hd

private lemma finrank_sup_le_add {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (U₁ U₂ : Submodule ℝ V) :
    Module.finrank ℝ ↥(U₁ ⊔ U₂) ≤ Module.finrank ℝ U₁ + Module.finrank ℝ U₂ := by
  let g : U₁ × U₂ →ₗ[ℝ] V := U₁.subtype.coprod U₂.subtype
  have hrange : LinearMap.range g = U₁ ⊔ U₂ := by
    ext x
    simp only [LinearMap.mem_range, Prod.exists, LinearMap.coprod_apply, Submodule.coe_subtype,
      Submodule.mem_sup, g]
    exact ⟨fun ⟨u, v, huv⟩ ↦ ⟨u.1, u.2, v.1, v.2, huv⟩,
      fun ⟨y, hy, z, hz, hyz⟩ ↦ ⟨⟨y, hy⟩, ⟨z, hz⟩, hyz⟩⟩
  have hrank := LinearMap.finrank_range_add_finrank_ker g
  rw [hrange, Module.finrank_prod] at hrank
  omega

/-- Subadditivity of linear-map rank across a product subspace `U_x.prod U_θ ⊆ E × P`: the rank of
`L` restricted to `U_x.prod U_θ` is bounded by the sum of the ranks of its left and right partial
restrictions along `U_x` and `U_θ`, and hence by `Module.finrank ℝ U_x + Module.finrank ℝ U_θ`. -/
theorem finrank_map_prod_le_add
    {E P F : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup P] [Module ℝ P] [FiniteDimensional ℝ P]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (L : (E × P) →ₗ[ℝ] F) (U_x : Submodule ℝ E) (U_θ : Submodule ℝ P) :
    Module.finrank ℝ (Submodule.map L (U_x.prod U_θ)) ≤
      Module.finrank ℝ (Submodule.map (L.comp (LinearMap.inl ℝ E P)) U_x) +
      Module.finrank ℝ (Submodule.map (L.comp (LinearMap.inr ℝ E P)) U_θ) ∧
    Module.finrank ℝ (Submodule.map L (U_x.prod U_θ)) ≤
      Module.finrank ℝ U_x + Module.finrank ℝ U_θ := by
  have hsub : Submodule.map L (U_x.prod U_θ) ≤
      Submodule.map (L.comp (LinearMap.inl ℝ E P)) U_x ⊔
      Submodule.map (L.comp (LinearMap.inr ℝ E P)) U_θ := by
    rintro _ ⟨⟨v, w⟩, ⟨hv, hw⟩, rfl⟩
    have hvw : (v, w) = LinearMap.inl ℝ E P v + LinearMap.inr ℝ E P w := by ext <;> simp
    rw [hvw, map_add]
    exact Submodule.add_mem_sup ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩
  have hfirst : Module.finrank ℝ (Submodule.map L (U_x.prod U_θ)) ≤
      Module.finrank ℝ (Submodule.map (L.comp (LinearMap.inl ℝ E P)) U_x) +
      Module.finrank ℝ (Submodule.map (L.comp (LinearMap.inr ℝ E P)) U_θ) :=
    (Submodule.finrank_mono hsub).trans (finrank_sup_le_add _ _)
  exact ⟨hfirst, hfirst.trans
    (Nat.add_le_add (Submodule.finrank_map_le _ U_x) (Submodule.finrank_map_le _ U_θ))⟩

/-- At any point `(x, θ) ∈ H_prev ×ˢ Θ_prev` of `C^∞` embedded submanifolds `H_prev` (dimension
`d_prev`) and `Θ_prev` (dimension `N_prev`), the image of the joint intrinsic tangent subspace
`Manifold.submanifoldTangentSubspace` under `fderiv ℝ T (x, θ)` has dimension bounded by the sum of
the partial differential ranks along `H_prev` and `Θ_prev`, and hence by `d_prev + N_prev`. -/
theorem finrank_map_fderiv_submanifoldTangentSubspace_le_add
    {n_prev p_prev n_curr d_prev N_prev : ℕ}
    (T : EuclideanSpace ℝ (Fin n_prev) × EuclideanSpace ℝ (Fin p_prev) →
      EuclideanSpace ℝ (Fin n_curr))
    {H_prev : Set (EuclideanSpace ℝ (Fin n_prev))}
    (hH_prev : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n_prev)) ∞ d_prev H_prev)
    {Θ_prev : Set (EuclideanSpace ℝ (Fin p_prev))}
    (hΘ_prev : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin p_prev)) ∞ N_prev Θ_prev)
    {x : EuclideanSpace ℝ (Fin n_prev)} (hx : x ∈ H_prev)
    {θ : EuclideanSpace ℝ (Fin p_prev)} (hθ : θ ∈ Θ_prev) :
    let Df : (EuclideanSpace ℝ (Fin n_prev) × EuclideanSpace ℝ (Fin p_prev)) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin n_curr) :=
      ((fderiv ℝ T (x, θ) :
        EuclideanSpace ℝ (Fin n_prev) × EuclideanSpace ℝ (Fin p_prev) →L[ℝ]
          EuclideanSpace ℝ (Fin n_curr)) :
        (EuclideanSpace ℝ (Fin n_prev) × EuclideanSpace ℝ (Fin p_prev)) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin n_curr))
    let U_joint : Submodule ℝ (EuclideanSpace ℝ (Fin n_prev) × EuclideanSpace ℝ (Fin p_prev)) :=
      Manifold.submanifoldTangentSubspace
        (𝓘(ℝ, EuclideanSpace ℝ (Fin n_prev)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin p_prev)))
        (H_prev ×ˢ Θ_prev) (x, θ)
    let U_x : Submodule ℝ (EuclideanSpace ℝ (Fin n_prev)) :=
      Manifold.submanifoldTangentSubspace 𝓘(ℝ, EuclideanSpace ℝ (Fin n_prev)) H_prev x
    let U_θ : Submodule ℝ (EuclideanSpace ℝ (Fin p_prev)) :=
      Manifold.submanifoldTangentSubspace 𝓘(ℝ, EuclideanSpace ℝ (Fin p_prev)) Θ_prev θ
    Module.finrank ℝ (Submodule.map Df U_joint) ≤
      Module.finrank ℝ (Submodule.map (Df.comp (LinearMap.inl ℝ _ _)) U_x) +
      Module.finrank ℝ (Submodule.map (Df.comp (LinearMap.inr ℝ _ _)) U_θ) ∧
    Module.finrank ℝ (Submodule.map Df U_joint) ≤ d_prev + N_prev := by
  intro Df U_joint U_x U_θ
  have hprod : U_joint = U_x.prod U_θ :=
    Manifold.submanifoldTangentSubspace_prod (by simp : (1 : ℕ∞ω) ≤ ∞) hH_prev hΘ_prev hx hθ
  have hdim_x : Module.finrank ℝ U_x = d_prev :=
    hH_prev.finrank_submanifoldTangentSubspace (by simp : (1 : ℕ∞ω) ≤ ∞) hx
  have hdim_θ : Module.finrank ℝ U_θ = N_prev :=
    hΘ_prev.finrank_submanifoldTangentSubspace (by simp : (1 : ℕ∞ω) ≤ ∞) hθ
  rw [hprod]
  obtain ⟨h1, h2⟩ := finrank_map_prod_le_add Df U_x U_θ
  rw [hdim_x, hdim_θ] at h2
  exact ⟨h1, h2⟩

/-- If `T : ℝ^{n_prev} × ℝ^{p_prev} → ℝ^{n_curr}` is `C^∞` smooth, `H_prev` admits local
`d_prev`-dimensional smooth charts, `Θ_prev` admits local `N_prev`-dimensional smooth charts, and
`H_curr` is a nonempty `d_curr`-dimensional `C^∞` embedded submanifold contained in
`T '' (H_prev ×ˢ Θ_prev)`, then `d_curr ≤ d_prev + N_prev` and
`max(d_curr - d_prev, 0) ≤ N_prev`. -/
theorem param_bound_transformer_block {n_prev p_prev n_curr d_prev d_curr N_prev : ℕ}
    {T : EuclideanSpace ℝ (Fin n_prev) × EuclideanSpace ℝ (Fin p_prev) →
      EuclideanSpace ℝ (Fin n_curr)}
    (hT : ContDiff ℝ ∞ T)
    {H_prev : Set (EuclideanSpace ℝ (Fin n_prev))}
    (hH_prev : HasLocalSmoothChart H_prev d_prev)
    {Θ_prev : Set (EuclideanSpace ℝ (Fin p_prev))}
    (hΘ_prev : HasLocalSmoothChart Θ_prev N_prev)
    {H_curr : Set (EuclideanSpace ℝ (Fin n_curr))}
    (hH_curr : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n_curr)) ∞ d_curr H_curr)
    (hH_ne : H_curr.Nonempty)
    (hsub : H_curr ⊆ T '' (H_prev ×ˢ Θ_prev)) :
    d_curr ≤ d_prev + N_prev ∧
    d_curr - d_prev ≤ N_prev ∧
    max ((d_curr : ℤ) - (d_prev : ℤ)) 0 ≤ (N_prev : ℤ) := by
  have hle : d_curr ≤ d_prev + N_prev := by
    by_contra hnot
    have hlt : d_prev + N_prev < d_curr := Nat.lt_of_not_ge hnot
    obtain ⟨U_tgt, π, z₀, δ, _, hδ, hπ, hball⟩ :=
      exists_slice_ball_of_isEmbeddedSubmanifold hH_curr hH_ne
    obtain ⟨S₁, U₁, φ₁, hS₁_count, _, hcharts₁, hcover₁⟩ := exists_countable_chart_cover hH_prev
    obtain ⟨S₂, U₂, φ₂, hS₂_count, _, hcharts₂, hcover₂⟩ := exists_countable_chart_cover hΘ_prev
    let W : EuclideanSpace ℝ (Fin n_prev) × EuclideanSpace ℝ (Fin p_prev) →
        Set (EuclideanSpace ℝ (Fin d_prev) × EuclideanSpace ℝ (Fin N_prev)) :=
      fun p ↦ {q | φ₁ p.1 q.1 ∈ U₁ p.1 ∧ φ₂ p.2 q.2 ∈ U₂ p.2 ∧ T (φ₁ p.1 q.1, φ₂ p.2 q.2) ∈ U_tgt}
    let g : EuclideanSpace ℝ (Fin n_prev) × EuclideanSpace ℝ (Fin p_prev) →
        EuclideanSpace ℝ (Fin d_prev) × EuclideanSpace ℝ (Fin N_prev) → (Fin d_curr → ℝ) :=
      fun p q ↦ π (T (φ₁ p.1 q.1, φ₂ p.2 q.2))
    have hdim_lt :
        Module.finrank ℝ (EuclideanSpace ℝ (Fin d_prev) × EuclideanSpace ℝ (Fin N_prev)) <
          Module.finrank ℝ (Fin d_curr → ℝ) := by
      simpa [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_fin_fun] using hlt
    have hg_null : ∀ p ∈ S₁ ×ˢ S₂, MeasureTheory.volume (g p '' W p) = 0 := by
      rintro ⟨x, θ⟩ ⟨hxS₁, hθS₂⟩
      obtain ⟨_, hφ₁_smooth, _⟩ := hcharts₁ x hxS₁
      obtain ⟨_, hφ₂_smooth, _⟩ := hcharts₂ θ hθS₂
      have hg_diff : DifferentiableOn ℝ (g (x, θ)) (W (x, θ)) := by
        intro q hq
        have hpair_diff : DifferentiableAt ℝ
            (fun r : EuclideanSpace ℝ (Fin d_prev) × EuclideanSpace ℝ (Fin N_prev) ↦
              (φ₁ x r.1, φ₂ θ r.2)) q :=
          ((hφ₁_smooth.differentiable (by simp) q.1).comp q differentiableAt_fst).prodMk
            ((hφ₂_smooth.differentiable (by simp) q.2).comp q differentiableAt_snd)
        have hT_diff : DifferentiableAt ℝ T (φ₁ x q.1, φ₂ θ q.2) :=
          hT.differentiable (by simp) _
        have hπ_diff : DifferentiableAt ℝ π (T (φ₁ x q.1, φ₂ θ q.2)) :=
          (hπ _ hq.2.2).differentiableAt (by simp)
        exact (hπ_diff.comp q (hT_diff.comp q hpair_diff)).differentiableWithinAt
      exact hg_diff.addHaar_image_eq_zero_of_finrank_lt_finrank MeasureTheory.volume hdim_lt
    have hball_sub : Metric.ball z₀ δ ⊆ ⋃ p ∈ S₁ ×ˢ S₂, g p '' W p := by
      intro z hz
      obtain ⟨y, ⟨hy_curr, hy_tgt⟩, hπy⟩ := hball z hz
      obtain ⟨⟨x₀, θ₀⟩, ⟨hx₀_prev, hθ₀_prev⟩, hT_eq⟩ := hsub hy_curr
      obtain ⟨x, hxS₁, hx₀_U₁⟩ := Set.mem_iUnion₂.mp (hcover₁ hx₀_prev)
      obtain ⟨θ, hθS₂, hθ₀_U₂⟩ := Set.mem_iUnion₂.mp (hcover₂ hθ₀_prev)
      obtain ⟨_, _, hrange₁⟩ := hcharts₁ x hxS₁
      obtain ⟨_, _, hrange₂⟩ := hcharts₂ θ hθS₂
      have hx₀_range : x₀ ∈ Set.range (φ₁ x) ∩ U₁ x := by
        rw [hrange₁]
        exact ⟨hx₀_prev, hx₀_U₁⟩
      have hθ₀_range : θ₀ ∈ Set.range (φ₂ θ) ∩ U₂ θ := by
        rw [hrange₂]
        exact ⟨hθ₀_prev, hθ₀_U₂⟩
      obtain ⟨u, hφ₁u⟩ := hx₀_range.1
      obtain ⟨η, hφ₂η⟩ := hθ₀_range.1
      refine Set.mem_iUnion₂.mpr ⟨(x, θ), ⟨hxS₁, hθS₂⟩, (u, η), ?_, ?_⟩
      · refine ⟨?_, ?_, ?_⟩
        · simpa only [hφ₁u] using hx₀_U₁
        · simpa only [hφ₂η] using hθ₀_U₂
        · simpa only [hφ₁u, hφ₂η, hT_eq] using hy_tgt
      · change π (T (φ₁ x u, φ₂ θ η)) = z
        rw [hφ₁u, hφ₂η, hT_eq, hπy]
    have hunion_null : MeasureTheory.volume (⋃ p ∈ S₁ ×ˢ S₂, g p '' W p) = 0 :=
      (MeasureTheory.measure_biUnion_null_iff (hS₁_count.prod hS₂_count)).mpr hg_null
    have hball_null : MeasureTheory.volume (Metric.ball z₀ δ) = 0 :=
      MeasureTheory.measure_mono_null hball_sub hunion_null
    exact (Metric.measure_ball_pos MeasureTheory.volume z₀ hδ).ne' hball_null
  exact ⟨hle, Nat.sub_le_iff_le_add'.mpr (by omega), max_le (by omega) (Nat.cast_nonneg N_prev)⟩

/-- Embedded-submanifold formulation of the parameter optimization bound: if `H_prev`, `Θ_prev`,
and nonempty `H_curr` are `C^∞` embedded submanifolds of dimensions `d_prev`, `N_prev`, and
`d_curr` satisfying `H_curr ⊆ T '' (H_prev ×ˢ Θ_prev)` under a `C^∞` map `T`, then
`max(intrinsicDim H_curr - intrinsicDim H_prev, 0) ≤ N_prev`. -/
theorem param_bound_transformer_block_submanifold {n_prev p_prev n_curr d_prev d_curr N_prev : ℕ}
    {T : EuclideanSpace ℝ (Fin n_prev) × EuclideanSpace ℝ (Fin p_prev) →
      EuclideanSpace ℝ (Fin n_curr)}
    (hT : ContDiff ℝ ∞ T)
    {H_prev : Set (EuclideanSpace ℝ (Fin n_prev))}
    (hH_prev : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n_prev)) ∞ d_prev H_prev)
    {Θ_prev : Set (EuclideanSpace ℝ (Fin p_prev))}
    (hΘ_prev : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin p_prev)) ∞ N_prev Θ_prev)
    {H_curr : Set (EuclideanSpace ℝ (Fin n_curr))}
    (hH_curr : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n_curr)) ∞ d_curr H_curr)
    (hH_ne : H_curr.Nonempty)
    (hsub : H_curr ⊆ T '' (H_prev ×ˢ Θ_prev)) :
    d_curr ≤ d_prev + N_prev ∧
    max ((d_curr : ℤ) - (d_prev : ℤ)) 0 ≤ (N_prev : ℤ) ∧
    max ((intrinsicDim H_curr : ℤ) - (intrinsicDim H_prev : ℤ)) 0 ≤ (N_prev : ℤ) := by
  obtain ⟨y₀, hy₀⟩ := hH_ne
  obtain ⟨⟨x₀, _⟩, ⟨hx₀, _⟩, _⟩ := hsub hy₀
  have hH_prev_ne : H_prev.Nonempty := ⟨x₀, hx₀⟩
  obtain ⟨hle, _, hmax⟩ := param_bound_transformer_block hT
    (hasLocalSmoothChart_of_isEmbeddedSubmanifold hH_prev)
    (hasLocalSmoothChart_of_isEmbeddedSubmanifold hΘ_prev)
    hH_curr ⟨y₀, hy₀⟩ hsub
  refine ⟨hle, hmax, ?_⟩
  rw [intrinsicDim_eq_of_isEmbeddedSubmanifold hH_curr ⟨y₀, hy₀⟩,
    intrinsicDim_eq_of_isEmbeddedSubmanifold hH_prev hH_prev_ne]
  exact hmax

end TransformerBlockBounds

/-- The coordinate hyperplane `{x : EuclideanSpace ℝ (Fin (d + 1)) | x (Fin.last d) = 0}` is a
`d`-dimensional `C^∞` embedded submanifold of `EuclideanSpace ℝ (Fin (d + 1))`. -/
theorem isEmbeddedSubmanifold_lastCoordZero (d : ℕ) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) ∞ d
      {x : EuclideanSpace ℝ (Fin (d + 1)) | x (Fin.last d) = 0} := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1 :=
    finrank_euclideanSpace_fin
  refine Manifold.isEmbeddedSubmanifold_of_sliceCharts (F := Fin d → ℝ) (G := ℝ)
    (by simp) (by simp [hfin]) fun y _ ↦ ?_
  let fwd : EuclideanSpace ℝ (Fin (d + 1)) → (Fin d → ℝ) × ℝ :=
    fun x ↦ (fun i ↦ x i.castSucc, x (Fin.last d))
  let bwd : (Fin d → ℝ) × ℝ → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun p ↦ (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm (Fin.snoc p.1 p.2)
  have hleft : Function.LeftInverse bwd fwd := by
    intro x
    ext i
    exact congrFun (Fin.snoc_init_self (x : Fin (d + 1) → ℝ)) i
  have hright : Function.RightInverse bwd fwd := by
    rintro ⟨u, w⟩
    refine Prod.ext (funext fun i ↦ ?_) ?_
    · simp [fwd, bwd, Fin.snoc_castSucc]
    · simp [fwd, bwd, Fin.snoc_last]
  have hcoord : ∀ j : Fin (d + 1),
      ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦ x j) :=
    fun j ↦ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) ↦ ℝ) j).comp
      (EuclideanSpace.equiv (Fin (d + 1)) ℝ).toContinuousLinearMap).contDiff
  have hfwd_smooth : ContDiff ℝ ∞ fwd :=
    (contDiff_pi.mpr fun i : Fin d ↦ hcoord (Fin.castSucc i)).prodMk (hcoord (Fin.last d))
  have hbwd_smooth : ContDiff ℝ ∞ bwd := by
    refine (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.contDiff.comp
      (contDiff_pi.mpr fun j ↦ ?_)
    refine Fin.lastCases ?_ ?_ j
    · simpa [Fin.snoc_last] using (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : (Fin d → ℝ) × ℝ → ℝ))
    · intro i
      simpa [Fin.snoc_castSucc, Function.comp_def] using
        (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i).comp
          (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : (Fin d → ℝ) × ℝ → (Fin d → ℝ)))
  let eHomeo : EuclideanSpace ℝ (Fin (d + 1)) ≃ₜ ((Fin d → ℝ) × ℝ) :=
    { toFun := fwd
      invFun := bwd
      left_inv := hleft
      right_inv := hright
      continuous_toFun := hfwd_smooth.continuous
      continuous_invFun := hbwd_smooth.continuous }
  let e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (d + 1))) ((Fin d → ℝ) × ℝ) :=
    eHomeo.toOpenPartialHomeomorph
  refine ⟨e, Set.mem_univ y, ?_, contMDiffOn_iff_contDiffOn.mpr hfwd_smooth.contDiffOn,
    contMDiffOn_iff_contDiffOn.mpr hbwd_smooth.contDiffOn⟩
  rw [TauCeti.isSliceChart_iff]
  intro z _
  simp [e, eHomeo, fwd]

section ConjectureDynamics

/-- Output hidden-state subset `(fun x ↦ T (x, θ)) '' H_prev` produced by applying a transformer
block `T` at parameter vector `θ` across input hidden states `H_prev`. -/
def blockOutputSet {n_prev p_prev n_curr : ℕ}
    (T : EuclideanSpace ℝ (Fin n_prev) × EuclideanSpace ℝ (Fin p_prev) →
      EuclideanSpace ℝ (Fin n_curr))
    (H_prev : Set (EuclideanSpace ℝ (Fin n_prev)))
    (θ : EuclideanSpace ℝ (Fin p_prev)) : Set (EuclideanSpace ℝ (Fin n_curr)) :=
  (fun x ↦ T (x, θ)) '' H_prev

lemma blockOutputSet_def {n_prev p_prev n_curr : ℕ}
    (T : EuclideanSpace ℝ (Fin n_prev) × EuclideanSpace ℝ (Fin p_prev) →
      EuclideanSpace ℝ (Fin n_curr))
    (H_prev : Set (EuclideanSpace ℝ (Fin n_prev)))
    (θ : EuclideanSpace ℝ (Fin p_prev)) :
    blockOutputSet T H_prev θ = (fun x ↦ T (x, θ)) '' H_prev := by
  rfl

@[simp]
lemma mem_blockOutputSet_iff {n_prev p_prev n_curr : ℕ}
    {T : EuclideanSpace ℝ (Fin n_prev) × EuclideanSpace ℝ (Fin p_prev) →
      EuclideanSpace ℝ (Fin n_curr)}
    {H_prev : Set (EuclideanSpace ℝ (Fin n_prev))}
    {θ : EuclideanSpace ℝ (Fin p_prev)}
    {y : EuclideanSpace ℝ (Fin n_curr)} :
    y ∈ blockOutputSet T H_prev θ ↔ ∃ x ∈ H_prev, T (x, θ) = y := by
  rfl

/-- Fine-tuning rank dynamics predicate: across gradient steps `t : ℕ`, each output hidden-state
set `blockOutputSet (T_seq t) (H_seq t) (θ_seq t)` admits a local smooth Euclidean chart, both the
transformer block rank `transformerBlockRank (T_seq t) (H_seq t) (θ_seq t)` and the output
intrinsic dimension `intrinsicDim (blockOutputSet (T_seq t) (H_seq t) (θ_seq t))` are `Antitone`
(monotonically non-increasing), and the initial output intrinsic dimension
`intrinsicDim (blockOutputSet (T_seq 0) (H_seq 0) (θ_seq 0))` remains a uniform lower bound on
`transformerBlockRank (T_seq t) (H_seq t) (θ_seq t)` for every step `t`. -/
def TransformerRankBoundDynamicsConjecture {n_prev p_prev n_curr : ℕ}
    (T_seq : ℕ → EuclideanSpace ℝ (Fin n_prev) × EuclideanSpace ℝ (Fin p_prev) →
      EuclideanSpace ℝ (Fin n_curr))
    (H_seq : ℕ → Set (EuclideanSpace ℝ (Fin n_prev)))
    (θ_seq : ℕ → EuclideanSpace ℝ (Fin p_prev)) : Prop :=
  (∀ t : ℕ, ∃ d : ℕ, HasLocalSmoothChart (blockOutputSet (T_seq t) (H_seq t) (θ_seq t)) d) ∧
  Antitone (fun t ↦ transformerBlockRank (T_seq t) (H_seq t) (θ_seq t)) ∧
  Antitone (fun t ↦ intrinsicDim (blockOutputSet (T_seq t) (H_seq t) (θ_seq t))) ∧
  ∀ t : ℕ, intrinsicDim (blockOutputSet (T_seq 0) (H_seq 0) (θ_seq 0)) ≤
    transformerBlockRank (T_seq t) (H_seq t) (θ_seq t)

lemma transformerRankBoundDynamicsConjecture_def {n_prev p_prev n_curr : ℕ}
    (T_seq : ℕ → EuclideanSpace ℝ (Fin n_prev) × EuclideanSpace ℝ (Fin p_prev) →
      EuclideanSpace ℝ (Fin n_curr))
    (H_seq : ℕ → Set (EuclideanSpace ℝ (Fin n_prev)))
    (θ_seq : ℕ → EuclideanSpace ℝ (Fin p_prev)) :
    TransformerRankBoundDynamicsConjecture T_seq H_seq θ_seq =
      ((∀ t : ℕ, ∃ d : ℕ, HasLocalSmoothChart (blockOutputSet (T_seq t) (H_seq t) (θ_seq t)) d) ∧
        Antitone (fun t ↦ transformerBlockRank (T_seq t) (H_seq t) (θ_seq t)) ∧
        Antitone (fun t ↦ intrinsicDim (blockOutputSet (T_seq t) (H_seq t) (θ_seq t))) ∧
        ∀ t : ℕ, intrinsicDim (blockOutputSet (T_seq 0) (H_seq 0) (θ_seq 0)) ≤
          transformerBlockRank (T_seq t) (H_seq t) (θ_seq t)) := by
  rfl

@[simp]
lemma transformerRankBoundDynamicsConjecture_iff {n_prev p_prev n_curr : ℕ}
    {T_seq : ℕ → EuclideanSpace ℝ (Fin n_prev) × EuclideanSpace ℝ (Fin p_prev) →
      EuclideanSpace ℝ (Fin n_curr)}
    {H_seq : ℕ → Set (EuclideanSpace ℝ (Fin n_prev))}
    {θ_seq : ℕ → EuclideanSpace ℝ (Fin p_prev)} :
    TransformerRankBoundDynamicsConjecture T_seq H_seq θ_seq ↔
      (∀ t : ℕ, ∃ d : ℕ, HasLocalSmoothChart (blockOutputSet (T_seq t) (H_seq t) (θ_seq t)) d) ∧
        Antitone (fun t ↦ transformerBlockRank (T_seq t) (H_seq t) (θ_seq t)) ∧
        Antitone (fun t ↦ intrinsicDim (blockOutputSet (T_seq t) (H_seq t) (θ_seq t))) ∧
        ∀ t : ℕ, intrinsicDim (blockOutputSet (T_seq 0) (H_seq 0) (θ_seq 0)) ≤
          transformerBlockRank (T_seq t) (H_seq t) (θ_seq t) := by
  rfl

/-- Under `TransformerRankBoundDynamicsConjecture`, at every step `t` the current output intrinsic
dimension `intrinsicDim (blockOutputSet (T_seq t) (H_seq t) (θ_seq t))` is bounded above by
`transformerBlockRank (T_seq t) (H_seq t) (θ_seq t)`, and the excess rank gap above the initial
output intrinsic dimension is `Antitone` in `t`. -/
theorem transformerRankGap_anti_of_conjecture {n_prev p_prev n_curr : ℕ}
    {T_seq : ℕ → EuclideanSpace ℝ (Fin n_prev) × EuclideanSpace ℝ (Fin p_prev) →
      EuclideanSpace ℝ (Fin n_curr)}
    {H_seq : ℕ → Set (EuclideanSpace ℝ (Fin n_prev))}
    {θ_seq : ℕ → EuclideanSpace ℝ (Fin p_prev)}
    (hConj : TransformerRankBoundDynamicsConjecture T_seq H_seq θ_seq) :
    (∀ t : ℕ, intrinsicDim (blockOutputSet (T_seq t) (H_seq t) (θ_seq t)) ≤
        transformerBlockRank (T_seq t) (H_seq t) (θ_seq t)) ∧
    Antitone (fun t ↦ transformerBlockRank (T_seq t) (H_seq t) (θ_seq t) -
      intrinsicDim (blockOutputSet (T_seq 0) (H_seq 0) (θ_seq 0))) := by
  obtain ⟨_, hRankAnti, hdAnti, hLower⟩ := hConj
  refine ⟨fun t ↦ (hdAnti (Nat.zero_le t)).trans (hLower t), ?_⟩
  intro s t hst
  exact Nat.sub_le_sub_right (hRankAnti hst) _

private noncomputable def coordZeroCLM (m : ℕ) [NeZero m] :
    EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) 0).comp
    (EuclideanSpace.equiv (Fin m) ℝ).toContinuousLinearMap

private noncomputable def coordOneCLM :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
    (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap

private noncomputable def rankThreeBlockCLM :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 1))

private noncomputable def rankTwoProjThreeCLM :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi fun i : Fin 3 ↦
      match i with
      | ⟨0, _⟩ => 0
      | ⟨1, _⟩ => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).comp
          (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 1)))
      | ⟨2, _⟩ => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).comp
          (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 1))))

private lemma transformerBlockRank_rankThreeBlockCLM
    {H : Set (EuclideanSpace ℝ (Fin 3))} (hH : H.Nonempty) :
    transformerBlockRank rankThreeBlockCLM H 0 = 3 := by
  have hpt : ∀ x : EuclideanSpace ℝ (Fin 3),
      jacobianRank rankThreeBlockCLM (x, (0 : EuclideanSpace ℝ (Fin 1))) = 3 := by
    intro x
    rw [jacobianRank_def, rankThreeBlockCLM.fderiv]
    have hsurj : Function.Surjective
        ((rankThreeBlockCLM : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1) →L[ℝ]
          EuclideanSpace ℝ (Fin 3)) :
          EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin 3)) :=
      fun y ↦ ⟨(y, 0), rfl⟩
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_euclideanSpace_fin]
  obtain ⟨x₀, hx₀⟩ := hH
  rw [transformerBlockRank_def]
  have hset : {r : ℕ | ∃ x ∈ H, jacobianRank rankThreeBlockCLM (x, 0) = r} = {3} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨x, _, hr⟩ ↦ hr.symm.trans (hpt x),
      fun hr ↦ ⟨x₀, hx₀, (hpt x₀).trans hr.symm⟩⟩
  rw [hset, csSup_singleton]

private lemma transformerBlockRank_rankTwoProjThreeCLM
    {H : Set (EuclideanSpace ℝ (Fin 3))} (hH : H.Nonempty) :
    transformerBlockRank rankTwoProjThreeCLM H 0 = 2 := by
  have hpt : ∀ x : EuclideanSpace ℝ (Fin 3),
      jacobianRank rankTwoProjThreeCLM (x, (0 : EuclideanSpace ℝ (Fin 1))) = 2 := by
    intro x
    rw [jacobianRank_def, rankTwoProjThreeCLM.fderiv]
    let L := ((rankTwoProjThreeCLM : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1) →L[ℝ]
        EuclideanSpace ℝ (Fin 3)) :
        EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin 3))
    let ι₂ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      { toFun := fun u ↦ !₂[0, u 0, u 1]
        map_add' := fun u v ↦ by
          ext i
          fin_cases i <;> simp
        map_smul' := fun c u ↦ by
          ext i
          fin_cases i <;> simp }
    have hι_inj : Function.Injective ι₂ := by
      intro u v huv
      have h1 : u 0 = v 0 := congrFun (congrArg WithLp.ofLp huv) 1
      have h2 : u 1 = v 1 := congrFun (congrArg WithLp.ofLp huv) 2
      ext i
      fin_cases i
      · exact h1
      · exact h2
    have hrange : LinearMap.range L = LinearMap.range ι₂ := by
      ext y
      simp only [LinearMap.mem_range, Prod.exists]
      constructor
      · rintro ⟨u, _, rfl⟩
        refine ⟨!₂[u 1, u 2], ?_⟩
        ext i
        fin_cases i <;> rfl
      · rintro ⟨w, rfl⟩
        refine ⟨!₂[0, w 0, w 1], 0, ?_⟩
        ext i
        fin_cases i <;> rfl
    rw [hrange, LinearMap.finrank_range_of_inj hι_inj, finrank_euclideanSpace_fin]
  obtain ⟨x₀, hx₀⟩ := hH
  rw [transformerBlockRank_def]
  have hset : {r : ℕ | ∃ x ∈ H, jacobianRank rankTwoProjThreeCLM (x, 0) = r} = {2} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨x, _, hr⟩ ↦ hr.symm.trans (hpt x),
      fun hr ↦ ⟨x₀, hx₀, (hpt x₀).trans hr.symm⟩⟩
  rw [hset, csSup_singleton]

private noncomputable def rankTwoBlockCLM :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1))

private noncomputable def rankOneBlockCLM :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi fun i : Fin 2 ↦
      match i with
      | ⟨0, _⟩ => (coordZeroCLM 2).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1)))
      | ⟨1, _⟩ => 0)

private lemma transformerBlockRank_rankTwoBlockCLM :
    transformerBlockRank rankTwoBlockCLM Set.univ 0 = 2 := by
  have hpt : ∀ x : EuclideanSpace ℝ (Fin 2),
      jacobianRank rankTwoBlockCLM (x, (0 : EuclideanSpace ℝ (Fin 1))) = 2 := by
    intro x
    rw [jacobianRank_def, rankTwoBlockCLM.fderiv]
    have hsurj : Function.Surjective
        ((rankTwoBlockCLM : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) →L[ℝ]
          EuclideanSpace ℝ (Fin 2)) :
          EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin 2)) :=
      fun y ↦ ⟨(y, 0), rfl⟩
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_euclideanSpace_fin]
  rw [transformerBlockRank_def]
  have hset : {r : ℕ | ∃ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
      jacobianRank rankTwoBlockCLM (x, 0) = r} = {2} := by
    ext r
    simp [hpt]
  rw [hset, csSup_singleton]

private lemma transformerBlockRank_rankOneBlockCLM :
    transformerBlockRank rankOneBlockCLM Set.univ 0 = 1 := by
  have hpt : ∀ x : EuclideanSpace ℝ (Fin 2),
      jacobianRank rankOneBlockCLM (x, (0 : EuclideanSpace ℝ (Fin 1))) = 1 := by
    intro x
    rw [jacobianRank_def, rankOneBlockCLM.fderiv]
    let L := ((rankOneBlockCLM : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) →L[ℝ]
        EuclideanSpace ℝ (Fin 2)) :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin 2))
    let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    have he₀_ne : e₀ ≠ 0 := by
      intro h0
      have h10 : (1 : ℝ) = 0 := congrFun (congrArg WithLp.ofLp h0) 0
      norm_num at h10
    have hrange : LinearMap.range L = Submodule.span ℝ {e₀} := by
      ext y
      simp only [LinearMap.mem_range, Prod.exists, Submodule.mem_span_singleton]
      constructor
      · rintro ⟨u, _, rfl⟩
        refine ⟨u 0, ?_⟩
        ext i
        fin_cases i <;> simp [L, rankOneBlockCLM, coordZeroCLM, e₀]
      · rintro ⟨c, rfl⟩
        refine ⟨!₂[c, 0], 0, ?_⟩
        ext i
        fin_cases i <;> simp [L, rankOneBlockCLM, coordZeroCLM, e₀]
    rw [hrange, finrank_span_singleton he₀_ne]
  rw [transformerBlockRank_def]
  have hset : {r : ℕ | ∃ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
      jacobianRank rankOneBlockCLM (x, 0) = r} = {1} := by
    ext r
    simp [hpt]
  rw [hset, csSup_singleton]

/-- Non-degenerate inhabitation of `TransformerRankBoundDynamicsConjecture`: there exist smooth
transformer block trajectories in `ℝ³` whose block rank strictly decreases (`3 → 2`) and whose
output hidden-state manifold `intrinsicDim` strictly decreases (`2 → 1`) from step `0` to step `1`
while satisfying `TransformerRankBoundDynamicsConjecture`. -/
theorem exists_transformerRankBoundDynamicsConjecture :
    ∃ (T_seq : ℕ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 3))
      (H_seq : ℕ → Set (EuclideanSpace ℝ (Fin 3)))
      (θ_seq : ℕ → EuclideanSpace ℝ (Fin 1)),
      TransformerRankBoundDynamicsConjecture T_seq H_seq θ_seq ∧
      transformerBlockRank (T_seq 1) (H_seq 1) (θ_seq 1) <
        transformerBlockRank (T_seq 0) (H_seq 0) (θ_seq 0) ∧
      intrinsicDim (blockOutputSet (T_seq 1) (H_seq 1) (θ_seq 1)) <
        intrinsicDim (blockOutputSet (T_seq 0) (H_seq 0) (θ_seq 0)) := by
  let H₀ : Set (EuclideanSpace ℝ (Fin 3)) := {x | x (Fin.last 2) = 0}
  let H₁ : Set (EuclideanSpace ℝ (Fin 3)) := helixSet 0 1
  let T_seq : ℕ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1) →
      EuclideanSpace ℝ (Fin 3) :=
    fun t ↦ if t = 0 then rankThreeBlockCLM else rankTwoProjThreeCLM
  let H_seq : ℕ → Set (EuclideanSpace ℝ (Fin 3)) :=
    fun t ↦ if t = 0 then H₀ else H₁
  let θ_seq : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  have hH₀_ne : H₀.Nonempty := ⟨0, by simp [H₀]⟩
  have hH₁_ne : H₁.Nonempty := helixSet_nonempty 0 1
  have hH₀_sub : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ 2 H₀ :=
    isEmbeddedSubmanifold_lastCoordZero 2
  have hH₁_sub : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ 1 H₁ :=
    isEmbeddedSubmanifold_helixSet one_ne_zero
  have hout0 : blockOutputSet (T_seq 0) (H_seq 0) (θ_seq 0) = H₀ := by
    ext y
    simp [blockOutputSet_def, T_seq, H_seq, θ_seq, rankThreeBlockCLM]
  have hout_pos : ∀ {t : ℕ}, t ≠ 0 → blockOutputSet (T_seq t) (H_seq t) (θ_seq t) = H₁ := by
    intro t ht
    ext y
    simp only [blockOutputSet_def, T_seq, H_seq, θ_seq, ht, ↓reduceIte, H₁, helixSet_def,
      Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨x, ⟨s, rfl⟩, rfl⟩
      refine ⟨s, ?_⟩
      ext i
      fin_cases i <;> simp [rankTwoProjThreeCLM]
    · rintro ⟨s, rfl⟩
      refine ⟨helixMap 0 1 s, ⟨s, rfl⟩, ?_⟩
      ext i
      fin_cases i <;> simp [rankTwoProjThreeCLM]
  have hrank : ∀ t, transformerBlockRank (T_seq t) (H_seq t) (θ_seq t) =
      if t = 0 then 3 else 2 := by
    intro t
    by_cases ht : t = 0
    · subst ht
      simpa [T_seq, H_seq, θ_seq] using transformerBlockRank_rankThreeBlockCLM hH₀_ne
    · simpa [T_seq, H_seq, θ_seq, ht] using transformerBlockRank_rankTwoProjThreeCLM hH₁_ne
  have hdim : ∀ t, intrinsicDim (blockOutputSet (T_seq t) (H_seq t) (θ_seq t)) =
      if t = 0 then 2 else 1 := by
    intro t
    by_cases ht : t = 0
    · subst ht
      simp only [hout0, ↓reduceIte]
      exact intrinsicDim_eq_of_isEmbeddedSubmanifold hH₀_sub hH₀_ne
    · simp only [hout_pos ht, ht, ↓reduceIte]
      exact intrinsicDim_helixSet_eq_one one_ne_zero
  refine ⟨T_seq, H_seq, θ_seq, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro t
    by_cases ht : t = 0
    · subst ht
      rw [hout0]
      exact ⟨2, hasLocalSmoothChart_of_isEmbeddedSubmanifold hH₀_sub⟩
    · rw [hout_pos ht]
      exact ⟨1, hasLocalSmoothChart_of_isEmbeddedSubmanifold hH₁_sub⟩
  · intro s t hst
    dsimp only
    rw [hrank s, hrank t]
    split_ifs <;> omega
  · intro s t hst
    dsimp only
    rw [hdim s, hdim t]
    split_ifs <;> omega
  · intro t
    rw [hdim 0, hrank t]
    split_ifs <;> omega
  · rw [hrank 1, hrank 0]
    norm_num
  · rw [hdim 1, hdim 0]
    norm_num

/-- Independence of `TransformerRankBoundDynamicsConjecture` from stepwise rank bounds: local
smooth chart existence, monotone decay of both `transformerBlockRank` and output `intrinsicDim`,
and the stepwise bound `∀ t, intrinsicDim (blockOutputSet ...) ≤ transformerBlockRank ...` do not
imply the uniform initial lower bound on `transformerBlockRank`. -/
theorem exists_stepwise_rank_bound_not_conjecture :
    ∃ (T_seq : ℕ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 2))
      (H_seq : ℕ → Set (EuclideanSpace ℝ (Fin 2)))
      (θ_seq : ℕ → EuclideanSpace ℝ (Fin 1)),
      (∀ t : ℕ, ∃ d : ℕ, HasLocalSmoothChart (blockOutputSet (T_seq t) (H_seq t) (θ_seq t)) d) ∧
      Antitone (fun t ↦ transformerBlockRank (T_seq t) (H_seq t) (θ_seq t)) ∧
      Antitone (fun t ↦ intrinsicDim (blockOutputSet (T_seq t) (H_seq t) (θ_seq t))) ∧
      (∀ t : ℕ, intrinsicDim (blockOutputSet (T_seq t) (H_seq t) (θ_seq t)) ≤
        transformerBlockRank (T_seq t) (H_seq t) (θ_seq t)) ∧
      ¬ TransformerRankBoundDynamicsConjecture T_seq H_seq θ_seq := by
  let T_seq : ℕ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) →
      EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ if t = 0 then rankTwoBlockCLM else rankOneBlockCLM
  let H_seq : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ Set.univ
  let θ_seq : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let L₁ : Set (EuclideanSpace ℝ (Fin 2)) := {y | y (Fin.last 1) = 0}
  have hUniv_sub : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ 2
      (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) := by
    have hfin2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
    simpa [hfin2] using
      (Manifold.isEmbeddedSubmanifold_univ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ :
        Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))
          (Set.univ : Set (EuclideanSpace ℝ (Fin 2))))
  have hL₁_sub : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ 1 L₁ :=
    isEmbeddedSubmanifold_lastCoordZero 1
  have hout0 : blockOutputSet (T_seq 0) (H_seq 0) (θ_seq 0) = Set.univ := by
    ext y
    simp only [blockOutputSet_def, T_seq, H_seq, θ_seq, ↓reduceIte, Set.mem_image, Set.mem_univ,
      true_and, iff_true]
    exact ⟨y, rfl⟩
  have hout_pos : ∀ {t : ℕ}, t ≠ 0 → blockOutputSet (T_seq t) (H_seq t) (θ_seq t) = L₁ := by
    intro t ht
    ext y
    simp only [blockOutputSet_def, T_seq, H_seq, θ_seq, ht, ↓reduceIte, Set.mem_image,
      Set.mem_univ, true_and, L₁, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, rfl⟩
      rfl
    · intro hy1
      refine ⟨!₂[y 0, 0], ?_⟩
      ext i
      fin_cases i
      · rfl
      · exact hy1.symm
  have hrank : ∀ t, transformerBlockRank (T_seq t) (H_seq t) (θ_seq t) =
      if t = 0 then 2 else 1 := by
    intro t
    by_cases ht : t = 0 <;>
      simp [T_seq, H_seq, θ_seq, ht, transformerBlockRank_rankTwoBlockCLM,
        transformerBlockRank_rankOneBlockCLM]
  have hdim : ∀ t, intrinsicDim (blockOutputSet (T_seq t) (H_seq t) (θ_seq t)) =
      if t = 0 then 2 else 1 := by
    intro t
    by_cases ht : t = 0
    · subst ht
      simp only [hout0, ↓reduceIte]
      exact intrinsicDim_eq_of_isEmbeddedSubmanifold hUniv_sub Set.univ_nonempty
    · simp only [hout_pos ht, ht, ↓reduceIte]
      exact intrinsicDim_eq_of_isEmbeddedSubmanifold hL₁_sub ⟨0, by simp [L₁]⟩
  refine ⟨T_seq, H_seq, θ_seq, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    by_cases ht : t = 0
    · subst ht
      rw [hout0]
      exact ⟨2, hasLocalSmoothChart_univ 2⟩
    · rw [hout_pos ht]
      exact ⟨1, hasLocalSmoothChart_of_isEmbeddedSubmanifold hL₁_sub⟩
  · intro s t hst
    dsimp only
    rw [hrank s, hrank t]
    split_ifs <;> omega
  · intro s t hst
    dsimp only
    rw [hdim s, hdim t]
    split_ifs <;> omega
  · intro t
    rw [hdim t, hrank t]
  · rw [transformerRankBoundDynamicsConjecture_iff]
    rintro ⟨_, _, _, hLower⟩
    have h1 := hLower 1
    rw [hdim 0, hrank 1] at h1
    norm_num at h1

end ConjectureDynamics

section BenchmarkBlock

/-- Concrete continuous linear transformer block witness
`benchmarkTransformerBlock (x, θ) = (x₀, x₁ + θ₀, 0) : ℝ² × ℝ² →L[ℝ] ℝ³` mapping a `1`-dimensional
input submanifold `{x | x 1 = 0}` and a `1`-dimensional active parameter submanifold `{θ | θ 1 = 0}`
onto the `2`-dimensional output submanifold `{y | y 2 = 0}`. -/
noncomputable def benchmarkTransformerBlock :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi fun i : Fin 3 ↦
      match i with
      | ⟨0, _⟩ => (coordZeroCLM 2).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
      | ⟨1, _⟩ => (coordOneCLM.comp
            (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))) +
          ((coordZeroCLM 2).comp
            (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))))
      | ⟨2, _⟩ => 0)

@[simp]
lemma benchmarkTransformerBlock_apply_zero (x θ : EuclideanSpace ℝ (Fin 2)) :
    benchmarkTransformerBlock (x, θ) 0 = x 0 := by rfl

@[simp]
lemma benchmarkTransformerBlock_apply_one (x θ : EuclideanSpace ℝ (Fin 2)) :
    benchmarkTransformerBlock (x, θ) 1 = x 1 + θ 0 := by rfl

@[simp]
lemma benchmarkTransformerBlock_apply_two (x θ : EuclideanSpace ℝ (Fin 2)) :
    benchmarkTransformerBlock (x, θ) 2 = 0 := by rfl

/-- Joint satisfiability and exact sharpness of `rank_bound_transformer_block_submanifold` and
`param_bound_transformer_block_submanifold` on `benchmarkTransformerBlock`: the coordinate
submanifolds `H_prev = {x : ℝ² | x 1 = 0}` (`intrinsicDim = 1`), `Θ_prev = {θ : ℝ² | θ 1 = 0}`
(`intrinsicDim = 1`), and `H_curr = {y : ℝ³ | y 2 = 0}` (`intrinsicDim = 2`) satisfy every
smoothness, embedded-submanifold, nonemptiness, and image-inclusion hypothesis and achieve exact
equality `transformerBlockRank = 2` and `max(intrinsicDim H_curr - intrinsicDim H_prev, 0) = 1`. -/
theorem benchmarkTransformerBlock_sharp_bounds :
    let H_prev : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 1 = 0}
    let Θ_prev : Set (EuclideanSpace ℝ (Fin 2)) := {θ | θ 1 = 0}
    let H_curr : Set (EuclideanSpace ℝ (Fin 3)) := {y | y 2 = 0}
    ContDiff ℝ ∞ benchmarkTransformerBlock ∧
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ 1 H_prev ∧
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ 1 Θ_prev ∧
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ 2 H_curr ∧
    H_curr.Nonempty ∧
    H_curr ⊆ benchmarkTransformerBlock '' (H_prev ×ˢ Θ_prev) ∧
    H_curr ⊆ (fun x ↦ benchmarkTransformerBlock (x, 0)) '' Set.univ ∧
    transformerBlockRank benchmarkTransformerBlock H_prev 0 = 2 ∧
    intrinsicDim H_prev = 1 ∧
    intrinsicDim H_curr = 2 ∧
    max ((intrinsicDim H_curr : ℤ) - (intrinsicDim H_prev : ℤ)) 0 = (1 : ℤ) := by
  intro H_prev Θ_prev H_curr
  have hH_prev : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ 1 H_prev :=
    isEmbeddedSubmanifold_lastCoordZero 1
  have hΘ_prev : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ 1 Θ_prev :=
    isEmbeddedSubmanifold_lastCoordZero 1
  have hH_curr : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ 2 H_curr :=
    isEmbeddedSubmanifold_lastCoordZero 2
  have hH_prev_ne : H_prev.Nonempty := ⟨0, by simp [H_prev]⟩
  have hH_curr_ne : H_curr.Nonempty := ⟨0, by simp [H_curr]⟩
  have hsub_joint : H_curr ⊆ benchmarkTransformerBlock '' (H_prev ×ˢ Θ_prev) := by
    intro y hy
    refine ⟨(!₂[y 0, 0], !₂[y 1, 0]), ⟨by simp [H_prev], by simp [Θ_prev]⟩, ?_⟩
    ext i
    fin_cases i
    · simp
    · simp
    · simpa [H_curr] using hy.symm
  have hsub_univ : H_curr ⊆ (fun x ↦ benchmarkTransformerBlock (x, 0)) '' Set.univ := by
    intro y hy
    refine ⟨!₂[y 0, y 1], Set.mem_univ _, ?_⟩
    ext i
    fin_cases i
    · simp
    · simp
    · simpa [H_curr] using hy.symm
  have hdim_prev : intrinsicDim H_prev = 1 :=
    intrinsicDim_eq_of_isEmbeddedSubmanifold hH_prev hH_prev_ne
  have hdim_curr : intrinsicDim H_curr = 2 :=
    intrinsicDim_eq_of_isEmbeddedSubmanifold hH_curr hH_curr_ne
  have hrank : transformerBlockRank benchmarkTransformerBlock H_prev 0 = 2 := by
    have hpt : ∀ x : EuclideanSpace ℝ (Fin 2),
        jacobianRank benchmarkTransformerBlock (x, (0 : EuclideanSpace ℝ (Fin 2))) = 2 := by
      intro x
      rw [jacobianRank_def, benchmarkTransformerBlock.fderiv]
      let L := ((benchmarkTransformerBlock :
          EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →L[ℝ]
            EuclideanSpace ℝ (Fin 3)) :
          EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
            EuclideanSpace ℝ (Fin 3))
      let M : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
        L.comp (LinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
      have hM_eq : ∀ v : EuclideanSpace ℝ (Fin 2), M v = benchmarkTransformerBlock (v, 0) :=
        fun _ ↦ rfl
      have hM_inj : Function.Injective M := by
        intro v w hvw
        rw [hM_eq, hM_eq] at hvw
        have h0 : v 0 = w 0 := by
          simpa only [benchmarkTransformerBlock_apply_zero] using
            congrFun (congrArg WithLp.ofLp hvw) 0
        have h1 : v 1 = w 1 := by
          simpa using congrFun (congrArg WithLp.ofLp hvw) 1
        ext i
        fin_cases i
        · exact h0
        · exact h1
      have hrange_eq : LinearMap.range L = LinearMap.range M := by
        apply le_antisymm
        · rintro _ ⟨⟨u, η⟩, rfl⟩
          refine ⟨!₂[u 0, u 1 + η 0], ?_⟩
          rw [hM_eq]
          change benchmarkTransformerBlock (!₂[u 0, u 1 + η 0], 0) =
            benchmarkTransformerBlock (u, η)
          ext i
          fin_cases i <;> simp
        · exact LinearMap.range_comp_le_range _ _
      rw [hrange_eq, LinearMap.finrank_range_of_inj hM_inj, finrank_euclideanSpace_fin]
    rw [transformerBlockRank_def]
    have hset : {r : ℕ | ∃ x ∈ H_prev,
        jacobianRank benchmarkTransformerBlock (x, 0) = r} = {2} := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨x, _, hr⟩ ↦ hr.symm.trans (hpt x),
        fun hr ↦ ⟨0, by simp [H_prev], (hpt 0).trans hr.symm⟩⟩
    rw [hset, csSup_singleton]
  refine ⟨benchmarkTransformerBlock.contDiff, hH_prev, hΘ_prev, hH_curr, hH_curr_ne,
    hsub_joint, hsub_univ, hrank, hdim_prev, hdim_curr, ?_⟩
  rw [hdim_curr, hdim_prev]
  norm_num

end BenchmarkBlock

end Papers.arxiv_2412_09250
