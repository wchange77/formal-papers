module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renato Vizuete, Julien M. Hendrickx,
   "Path-Based Conditions for the Identifiability of Non-additive Nonlinear Networks with Full
   Measurements", arXiv:2510.20537, https://arxiv.org/abs/2510.20537. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2510_20537.LinearCancel
public import Papers.arxiv_2510_20537.SinksSourcesAndMapping

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Vertex-Disjoint Path Sufficiency for Generic Identifiability (Theorem 1)

Formalizes Theorem 1 of `arXiv:2510.20537` (Section 4.1) and
Assumption 1 (`\label{ass:full_excitation}`, `IsValidEdgeDependence`) genericity:
- **Theorem 1**:
  `generic_identifiability_nonAdditive_of_vertexDisjointPaths`,
  `generic_identifiability_nonAdditive_isGenericProperty`,
  `isGenericallyIdentifiable_nonAdditive_of_vertexDisjointPaths`,
  `generic_identifiability_fullyAdditive_of_vertexDisjointPaths`,
  `generic_identifiability_paramFamily_of_vertexDisjointPaths`.
- **Assumption 1 (`IsValidEdgeDependence`) genericity**: `ae_isValidEdgeDependence_nonAdditive`,
  `generic_identifiability_nonAdditive_validEdge_of_vertexDisjointPaths`.
-/

public section

open Filter Finset Function MeasureTheory Set TauCeti Topology

namespace Papers.arxiv_2510_20537

/-! ### Theorem 1: Vertex-Disjoint Path Sufficient Condition for Generic Identifiability -/

section Theorem1

variable {V : Type*}

/-- For any jointly real-analytic family of dynamics `Φfam : (Q → ℝ) → NodeDynamics G d`, the
node outputs are jointly real-analytic in `(q, uVec)`. -/
private theorem analyticOnNhd_nodeOutput_param [Fintype V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsAcyclic) {d : DelayConfig G} {Q : Type*} [Fintype Q]
    (Ne : Set V) [DecidablePred (· ∈ Ne)]
    (Φfam : (Q → ℝ) → NodeDynamics G d)
    (hΦan : ∀ v : V, AnalyticOnNhd ℝ
      (fun p : (Q → ℝ) × NodeInputSpace G d v ↦ Φfam p.1 v p.2) Set.univ)
    (v : V) (k : ℤ) :
    AnalyticOnNhd ℝ
      (fun p : (Q → ℝ) × (UnfoldedVertex G d → ℝ) ↦
        nodeOutput hG (Φfam p.1) (restrictExcitation Ne (excitationOfUnfolded Ne p.2)) v k)
      Set.univ := by
  induction v using (wf_adj_of_isAcyclic hG).induction generalizing k with
  | h v ih =>
    have hfun : (fun p : (Q → ℝ) × (UnfoldedVertex G d → ℝ) ↦
        nodeOutput hG (Φfam p.1) (restrictExcitation Ne (excitationOfUnfolded Ne p.2)) v k) =
        fun p ↦ excitationOfUnfolded Ne p.2 v (k - 1) +
          Φfam p.1 v (fun idx ↦ nodeOutput hG (Φfam p.1)
            (restrictExcitation Ne (excitationOfUnfolded Ne p.2)) idx.1.1 (k - idx.2.1)) := by
      funext p
      rw [nodeOutput_eq, restrictExcitation_excitationOfUnfolded]
    rw [hfun]
    intro p _
    have hu : AnalyticAt ℝ (fun q : (Q → ℝ) × (UnfoldedVertex G d → ℝ) ↦
        excitationOfUnfolded Ne q.2 v (k - 1)) p := by
      simp only [excitationOfUnfolded_apply]
      split_ifs with h1 h2
      · exact ((ContinuousLinearMap.proj (R := ℝ) (v, ⟨(-(k - 1 + 1)).toNat, h2.2⟩)).comp
          (ContinuousLinearMap.snd ℝ (Q → ℝ) (UnfoldedVertex G d → ℝ))).analyticAt p
      · exact analyticAt_const
      · exact analyticAt_const
    have harg : AnalyticAt ℝ
        (fun q : (Q → ℝ) × (UnfoldedVertex G d → ℝ) ↦
          (q.1, fun idx : NodeInputIdx G d v ↦
            nodeOutput hG (Φfam q.1) (restrictExcitation Ne (excitationOfUnfolded Ne q.2))
              idx.1.1 (k - idx.2.1))) p :=
      ((ContinuousLinearMap.fst ℝ (Q → ℝ) (UnfoldedVertex G d → ℝ)).analyticAt p).prod
        (AnalyticAt.pi fun idx ↦ ih idx.1.1 idx.1.2 (k - idx.2.1) p (Set.mem_univ p))
    have hcomp : AnalyticAt ℝ (fun q : (Q → ℝ) × (UnfoldedVertex G d → ℝ) ↦
        Φfam q.1 v (fun idx ↦ nodeOutput hG (Φfam q.1)
          (restrictExcitation Ne (excitationOfUnfolded Ne q.2)) idx.1.1 (k - idx.2.1))) p :=
      AnalyticAt.comp (g := fun r : (Q → ℝ) × NodeInputSpace G d v ↦ Φfam r.1 v r.2)
        (hΦan v _ (Set.mem_univ _)) harg
    exact hu.add hcomp

/-- Directional derivative `fderiv ℝ (fun u ↦ f (q, u)) u₀ (Pi.single b 1)` of a jointly analytic
function `f : E₁ × E₂ → ℝ` is jointly analytic in `(q, u₀)`. -/
private theorem analyticOnNhd_partial_deriv_snd
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {f : (ι₁ → ℝ) × (ι₂ → ℝ) → ℝ} (hf : AnalyticOnNhd ℝ f Set.univ) (b : ι₂) :
    AnalyticOnNhd ℝ
      (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
        fderiv ℝ (fun u : ι₂ → ℝ ↦ f (p.1, u)) p.2 (Pi.single b 1))
      Set.univ := by
  have heq : (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
      fderiv ℝ (fun u : ι₂ → ℝ ↦ f (p.1, u)) p.2 (Pi.single b 1)) =
      fun p ↦ fderiv ℝ f p ((0 : ι₁ → ℝ), Pi.single b 1) := by
    funext ⟨q, u⟩
    have hdiff : HasFDerivAt f (fderiv ℝ f (q, u)) (q, u) :=
      (hf (q, u) (Set.mem_univ _)).differentiableAt.hasFDerivAt
    let ι_u : (ι₂ → ℝ) →L[ℝ] (ι₁ → ℝ) × (ι₂ → ℝ) := ContinuousLinearMap.inr ℝ (ι₁ → ℝ) (ι₂ → ℝ)
    have haff : HasFDerivAt (fun v : ι₂ → ℝ ↦ (q, v)) ι_u u := by
      have h2 := (hasFDerivAt_const (q, (0 : ι₂ → ℝ)) u).fun_add ι_u.hasFDerivAt
      have h1 : (fun v : ι₂ → ℝ ↦ (q, (0 : ι₂ → ℝ)) + ι_u v) = fun v ↦ (q, v) := by
        funext v; simp [ι_u, ContinuousLinearMap.inr]
      rw [h1, zero_add] at h2
      exact h2
    have hcomp : HasFDerivAt (fun v : ι₂ → ℝ ↦ f (q, v)) ((fderiv ℝ f (q, u)).comp ι_u) u :=
      hdiff.comp u haff
    change (fderiv ℝ (fun v : ι₂ → ℝ ↦ f (q, v)) u) (Pi.single b 1) =
      fderiv ℝ f (q, u) (0, Pi.single b 1)
    rw [hcomp.fderiv]
    rfl
  rw [heq]
  intro p _
  exact ((ContinuousLinearMap.apply ℝ ℝ ((0 : ι₁ → ℝ), Pi.single b 1)).analyticAt _).comp
    (hf p (Set.mem_univ p)).fderiv

/-- If a square submatrix of the Jacobian of `Ξ` at `u₀` has nonzero determinant, then
`fderiv ℝ Ξ u₀` is surjective. -/
private theorem surjective_fderiv_of_det_submatrix_ne_zero
    {σ τ : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq τ] [Finite τ]
    {Ξ : (τ → ℝ) → (σ → ℝ)} {u₀ : τ → ℝ}
    (hΞ : DifferentiableAt ℝ Ξ u₀)
    (col : σ → τ)
    (hdet : (Matrix.of fun r c : σ ↦
      fderiv ℝ (fun u ↦ Ξ u r) u₀ (Pi.single (col c) 1)).det ≠ 0) :
    Function.Surjective (fderiv ℝ Ξ u₀) := by
  cases nonempty_fintype τ
  let M : Matrix σ σ ℝ := Matrix.of fun r c : σ ↦
    fderiv ℝ (fun u ↦ Ξ u r) u₀ (Pi.single (col c) 1)
  have hcol_apply : ∀ (c r : σ), fderiv ℝ Ξ u₀ (Pi.single (col c) 1) r = M r c := by
    intro c r
    have h1 : fderiv ℝ (fun u ↦ Ξ u r) u₀ =
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℝ) r).comp (fderiv ℝ Ξ u₀) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℝ) r).hasFDerivAt.comp
        u₀ hΞ.hasFDerivAt).fderiv
    change fderiv ℝ Ξ u₀ (Pi.single (col c) 1) r = fderiv ℝ (fun u ↦ Ξ u r) u₀ (Pi.single (col c) 1)
    rw [h1]
    rfl
  let w := M⁻¹.mulVec
  refine fun y ↦ ⟨∑ c : σ, w y c • Pi.single (col c) (1 : ℝ), ?_⟩
  ext r
  rw [map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hcol_apply]
  have hmul : ∑ c : σ, w y c * M r c = (M.mulVec (w y)) r := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
  have hinv : M.mulVec (w y) = y := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  rw [hmul, congrFun hinv r]

/-- Core nonsingular-Jacobian criterion for finite-parameter jointly analytic families
`Φfam : (Q → ℝ) → NodeDynamics G d`: if for each node `i` there exist `q₀ : Q → ℝ` and
`col : NodeInputIdx G d i → UnfoldedVertex G d` where the Jacobian determinant of
`unfoldedInNeighborMap hG (Φfam q₀) Ne i` along `col` at `uVec = 0` is nonzero, then
`IsIdentifiableNetworkAt` in $\mathcal{F}^A$ holds for Lebesgue-almost all `q : Q → ℝ`. -/
private theorem ae_identifiable_of_analytic_family [Fintype V] [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsAcyclic) (d : DelayConfig G) (Ne : Set V)
    [DecidablePred (· ∈ Ne)] {Q : Type*} [Fintype Q]
    (Φfam : (Q → ℝ) → NodeDynamics G d)
    (hΦ_each : ∀ q, IsAnalyticNodeDynamics (Φfam q))
    (hΦ_joint : ∀ v : V, AnalyticOnNhd ℝ
      (fun p : (Q → ℝ) × NodeInputSpace G d v ↦ Φfam p.1 v p.2) Set.univ)
    (hwit : ∀ i : V, ∃ (q₀ : Q → ℝ) (col : NodeInputIdx G d i → UnfoldedVertex G d),
      (Matrix.of fun r c : NodeInputIdx G d i ↦
        fderiv ℝ (fun uVec : UnfoldedVertex G d → ℝ ↦
          unfoldedInNeighborMap hG (Φfam q₀) Ne i uVec r) 0
          (Pi.single (col c) 1)).det ≠ 0) :
    (volume : Measure (Q → ℝ))
      {q | ¬ IsIdentifiableNetworkAt hG {Ψ | IsAnalyticNodeDynamics Ψ} Ne (Φfam q)} = 0 := by
  have hsub : {q : Q → ℝ |
      ¬ IsIdentifiableNetworkAt hG {Ψ | IsAnalyticNodeDynamics Ψ} Ne (Φfam q)} ⊆
      ⋃ i : V, {q : Q → ℝ |
        ¬ IsIdentifiableNodeAt hG {Ψ | IsAnalyticNodeDynamics Ψ} Ne i (Φfam q)} := by
    intro q hq
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hq ⊢
    rw [isIdentifiableNetworkAt_iff_forall] at hq
    push Not at hq
    exact hq
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
  obtain ⟨q₀, col, hq₀⟩ := hwit i
  let detFn : (Q → ℝ) → ℝ := fun q ↦
    (Matrix.of fun r c : NodeInputIdx G d i ↦
      fderiv ℝ (fun uVec : UnfoldedVertex G d → ℝ ↦
        unfoldedInNeighborMap hG (Φfam q) Ne i uVec r) 0
        (Pi.single (col c) 1)).det
  have hdet_an : AnalyticOnNhd ℝ detFn Set.univ := by
    refine analyticOnNhd_det_of_entries fun r c ↦ ?_
    have hjoint : AnalyticOnNhd ℝ
        (fun p : (Q → ℝ) × (UnfoldedVertex G d → ℝ) ↦
          unfoldedInNeighborMap hG (Φfam p.1) Ne i p.2 r) Set.univ :=
      analyticOnNhd_nodeOutput_param hG Ne Φfam hΦ_joint r.1.1 (0 - (r.2.1 : ℤ))
    have hpderiv := analyticOnNhd_partial_deriv_snd hjoint (col c)
    intro q _
    exact AnalyticAt.comp
      (g := fun p : (Q → ℝ) × (UnfoldedVertex G d → ℝ) ↦
        fderiv ℝ (fun u : UnfoldedVertex G d → ℝ ↦
          unfoldedInNeighborMap hG (Φfam p.1) Ne i u r) p.2 (Pi.single (col c) 1))
      (f := fun q' : Q → ℝ ↦ (q', (0 : UnfoldedVertex G d → ℝ)))
      (hpderiv (q, 0) (Set.mem_univ _))
      ((ContinuousLinearMap.inl ℝ (Q → ℝ) (UnfoldedVertex G d → ℝ)).analyticAt q)
  have hnull : (volume : Measure (Q → ℝ)) {q ∈ (Set.univ : Set (Q → ℝ)) | detFn q = 0} = 0 :=
    hdet_an.measure_setOf_eq_zero isPreconnected_univ ⟨q₀, Set.mem_univ _, hq₀⟩
  refine measure_mono_null (fun q hq ↦ ?_) hnull
  simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and] at hq ⊢
  by_contra hdet_nz
  apply hq
  let Ξ : (UnfoldedVertex G d → ℝ) → NodeInputSpace G d i :=
    unfoldedInNeighborMap hG (Φfam q) Ne i
  have hΞ_an : AnalyticOnNhd ℝ Ξ Set.univ := by
    intro uVec _
    refine AnalyticAt.pi fun r ↦ ?_
    have hjoint := analyticOnNhd_nodeOutput_param hG Ne Φfam hΦ_joint r.1.1 (0 - (r.2.1 : ℤ))
    have hinr : AnalyticAt ℝ (fun u' : UnfoldedVertex G d → ℝ ↦ (q, u')) uVec := by
      have hfun : (fun u' : UnfoldedVertex G d → ℝ ↦ (q, u')) =
          fun u' ↦ (q, (0 : UnfoldedVertex G d → ℝ)) +
            ContinuousLinearMap.inr ℝ (Q → ℝ) (UnfoldedVertex G d → ℝ) u' := by
        funext u'; simp [ContinuousLinearMap.inr]
      rw [hfun]
      exact analyticAt_const.add
        ((ContinuousLinearMap.inr ℝ (Q → ℝ) (UnfoldedVertex G d → ℝ)).analyticAt uVec)
    exact AnalyticAt.comp
      (g := fun p : (Q → ℝ) × (UnfoldedVertex G d → ℝ) ↦
        unfoldedInNeighborMap hG (Φfam p.1) Ne i p.2 r)
      (f := fun u' : UnfoldedVertex G d → ℝ ↦ (q, u'))
      (hjoint (q, uVec) (Set.mem_univ _)) hinr
  have hsurj : Function.Surjective (fderiv ℝ Ξ 0) :=
    surjective_fderiv_of_det_submatrix_ne_zero
      (hΞ_an 0 (Set.mem_univ 0)).differentiableAt col hdet_nz
  have himg_nhds : Ξ '' Set.univ ∈ 𝓝 (Ξ 0) :=
    range_contains_nhds_of_surjective_fderiv (by simp)
      ((hΞ_an 0 (Set.mem_univ 0)).contDiffAt.of_le le_top) hsurj
  have hrange_sub : Ξ '' Set.univ ⊆
      Set.range (fun u : ExcitationSignal V ↦ inNeighborOutputMap hG (Φfam q) Ne i u 0) := by
    rintro _ ⟨uVec, -, rfl⟩
    exact ⟨excitationOfUnfolded Ne uVec, rfl⟩
  exact isIdentifiableNodeAt_of_nhds_subset_range hG (hΦ_each q i)
    (Filter.mem_of_superset himg_nhds hrange_sub)

private theorem exists_col_det_ne_zero_linearCancel [Fintype V] [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsAcyclic) (d : DelayConfig G) {K : ℕ} (hK : 0 < K)
    (Ne : Finset V) {i : V} (hpath_i : HasVertexDisjointPathsToInNeighbors G Ne i)
    (β : EdgeDelayIdx G d → AnalyticTail K) {g : NodeDynamics G d}
    (hg_an : IsAnalyticNodeDynamics g) :
    ∃ (α₀ : ParamIdx G d K → ℝ) (col : NodeInputIdx G d i → UnfoldedVertex G d),
      (Matrix.of fun r c : NodeInputIdx G d i ↦
        fderiv ℝ (fun uVec : UnfoldedVertex G d → ℝ ↦
          unfoldedInNeighborMap hG (nonAdditiveDynamics α₀ β g) (Ne : Set V) i uVec r) 0
          (Pi.single (col c) 1)).det ≠ 0 := by
  obtain ⟨a, P, ha, hP, hdisj, hint⟩ := exists_trimmed_vertexDisjointPaths hpath_i
  let col : NodeInputIdx G d i → UnfoldedVertex G d := fun idx ↦
    (a ⟨idx.1.1, mem_inNeighborFinset.mpr idx.1.2⟩, ⟨idx.2.1, delay_lt_maxLagBound_succ idx⟩)
  have hcol_inj : Function.Injective col := by
    rintro ⟨j₁, ℓ₁⟩ ⟨j₂, ℓ₂⟩ heq
    have hinj_prod := Prod.mk.inj heq
    have hb : (⟨j₁.1, mem_inNeighborFinset.mpr j₁.2⟩ : inNeighborFinset G i) =
        ⟨j₂.1, mem_inNeighborFinset.mpr j₂.2⟩ :=
      start_injective_of_pairwise_disjoint hdisj hinj_prod.1
    have hj : j₁ = j₂ := Subtype.ext (Subtype.mk.inj hb)
    subst hj
    have hval : ℓ₁.1 = ℓ₂.1 := congrArg (Fin.val (n := maxLagBound d + 1)) hinj_prod.2
    have hℓ : ℓ₁ = ℓ₂ := Fin.ext hval
    subst hℓ
    rfl
  let c₀ : EdgeDelayIdx G d → ℝ := fun e ↦ linearPathWitness d K P (e, ⟨0, hK⟩)
  let α₀ : ParamIdx G d K → ℝ := linearCancelAlpha hG c₀ β g
  refine ⟨α₀, col, ?_⟩
  have hmat_eq : ((Matrix.of fun r c : NodeInputIdx G d i ↦
      fderiv ℝ (fun uVec : UnfoldedVertex G d → ℝ ↦
        unfoldedInNeighborMap hG (nonAdditiveDynamics α₀ β g) (Ne : Set V) i uVec r) 0
        (Pi.single (col c) 1)) : Matrix (NodeInputIdx G d i) (NodeInputIdx G d i) ℝ) = 1 := by
    ext r c
    simp only [Matrix.of_apply, Matrix.one_apply]
    let αlin : ParamIdx G d K → ℝ := fun ⟨e, s⟩ ↦ if s.1 = 0 then c₀ e else 0
    have hαlin_eq : αlin = linearPathWitness d K P := by
      funext ⟨e, s⟩
      dsimp only [αlin, c₀]
      split_ifs with hs
      · congr 2; exact Fin.ext hs.symm
      · exact (linearPathWitness_higher_eq_zero d K P e s hs).symm
    have hsame : fderiv ℝ (fun uVec : UnfoldedVertex G d → ℝ ↦
        unfoldedInNeighborMap hG (nonAdditiveDynamics α₀ β g) (Ne : Set V) i uVec r) 0 =
        fderiv ℝ (fun uVec : UnfoldedVertex G d → ℝ ↦
          unfoldedInNeighborMap hG
            (fullyAdditiveDynamics (linearPathWitness d K P) (fun _ ↦ AnalyticTail.zero K))
            (Ne : Set V) i uVec r) 0 := by
      have hf1 : (fun uVec : UnfoldedVertex G d → ℝ ↦
          unfoldedInNeighborMap hG (nonAdditiveDynamics α₀ β g) (Ne : Set V) i uVec r) =
          fun uVec ↦ nodeOutput hG (nonAdditiveDynamics α₀ β g)
            (excitationOfUnfolded (Ne : Set V) uVec) r.1.1 (0 - (r.2.1 : ℤ)) := by
        funext uVec; simp [unfoldedInNeighborMap_apply]
      have hf2 : (fun uVec : UnfoldedVertex G d → ℝ ↦
          unfoldedInNeighborMap hG
            (fullyAdditiveDynamics (linearPathWitness d K P) (fun _ ↦ AnalyticTail.zero K))
            (Ne : Set V) i uVec r) =
          fun uVec ↦ nodeOutput hG (fullyAdditiveDynamics αlin (fun _ ↦ AnalyticTail.zero K))
            (excitationOfUnfolded (Ne : Set V) uVec) r.1.1 (0 - (r.2.1 : ℤ)) := by
        funext uVec; simp [unfoldedInNeighborMap_apply, hαlin_eq]
      rw [hf1, hf2]
      exact fderiv_nodeOutput_linearCancel_zero_eq hG d hK (Ne : Set V) c₀ β hg_an
        r.1.1 (0 - (r.2.1 : ℤ))
    rw [hsame]
    have hproj : (fun uVec : UnfoldedVertex G d → ℝ ↦
        unfoldedInNeighborMap hG
          (fullyAdditiveDynamics (linearPathWitness d K P) (fun _ ↦ AnalyticTail.zero K))
          (Ne : Set V) i uVec r) = fun uVec ↦ uVec (col r) := by
      funext uVec
      exact unfoldedInNeighborMap_linearPathWitness hG d hK P ha hP hdisj hint uVec r
    have hfproj : fderiv ℝ (fun uVec : UnfoldedVertex G d → ℝ ↦ uVec (col r)) 0 =
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : UnfoldedVertex G d ↦ ℝ) (col r) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : UnfoldedVertex G d ↦ ℝ)
        (col r)).hasFDerivAt.fderiv
    rw [hproj, hfproj]
    simp only [ContinuousLinearMap.proj_apply]
    by_cases hrc : r = c
    · subst hrc; simp
    · simp [hrc, Pi.single_eq_of_ne (fun h ↦ hrc (hcol_inj h))]
  rw [hmat_eq, Matrix.det_one]
  exact one_ne_zero

/-- **Theorem 1 (`\label{thm:sufficiency}`, General non-additive $K$-generic identifiability):**
In the full measurement case on a finite DAG `G`, if every node `i ∈ V` admits vertex-disjoint
directed paths from `Ne` to its in-neighbors, then for every delay configuration `d`, every `K ≥ 1`,
every analytic tail family `β`, and **every** real-analytic higher-order interaction `g` (without
zero-constant or zero-derivative restrictions), the network `nonAdditiveDynamics α β g` is
identifiable in $\mathcal{F}^A$ for Lebesgue-almost all parameter vectors
`α : ParamIdx G d K → ℝ`. -/
theorem generic_identifiability_nonAdditive_of_vertexDisjointPaths
    [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsAcyclic) (d : DelayConfig G) (Ne : Finset V)
    (hpaths : ∀ i : V, HasVertexDisjointPathsToInNeighbors G Ne i)
    (K : ℕ) (hK : 0 < K)
    (g : NodeDynamics G d) (hg_an : IsAnalyticNodeDynamics g) :
    IsKGeneric d K fun α β ↦
      IsIdentifiableNetworkAt hG {Ψ | IsAnalyticNodeDynamics Ψ} (Ne : Set V)
        (nonAdditiveDynamics α β g) := by
  intro β
  refine ae_identifiable_of_analytic_family hG d (Ne : Set V)
    (fun α ↦ nonAdditiveDynamics α β g)
    (fun α ↦ isAnalyticNodeDynamics_nonAdditive α β hg_an) ?_
    (fun i ↦ exists_col_det_ne_zero_linearCancel hG d hK Ne (hpaths i) β hg_an)
  intro v p _
  simp only [nonAdditiveDynamics_apply, fullyAdditiveDynamics_apply]
  have hadd : AnalyticAt ℝ (fun q : (ParamIdx G d K → ℝ) × NodeInputSpace G d v ↦
      ∑ idx : NodeInputIdx G d v, edgeDelayFn q.1 β ⟨v, idx⟩ (q.2 idx)) p := by
    refine Finset.analyticAt_fun_sum Finset.univ fun idx _ ↦ ?_
    have hx : AnalyticAt ℝ (fun q : (ParamIdx G d K → ℝ) × NodeInputSpace G d v ↦ q.2 idx) p :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : NodeInputIdx G d v ↦ ℝ) idx).comp
        (ContinuousLinearMap.snd ℝ (ParamIdx G d K → ℝ) (NodeInputSpace G d v))).analyticAt p
    simp only [edgeDelayFn_def]
    refine (Finset.analyticAt_fun_sum Finset.univ fun s _ ↦ ?_).add
      (((β ⟨v, idx⟩).analyticOnNhd_eval _ (Set.mem_univ _)).comp hx)
    have hα : AnalyticAt ℝ (fun q : (ParamIdx G d K → ℝ) × NodeInputSpace G d v ↦
        q.1 (⟨v, idx⟩, s)) p :=
      ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : ParamIdx G d K ↦ ℝ) (⟨v, idx⟩, s)).comp
        (ContinuousLinearMap.fst ℝ (ParamIdx G d K → ℝ) (NodeInputSpace G d v))).analyticAt p
    exact hα.mul (hx.pow (s.1 + 1))
  exact hadd.add (AnalyticAt.comp (g := g v) (hg_an v p.2 (Set.mem_univ _))
    ((ContinuousLinearMap.snd ℝ (ParamIdx G d K → ℝ) (NodeInputSpace G d v)).analyticAt p))

/-- **Theorem 1 (`\label{thm:sufficiency}`, Non-additive `IsGenericProperty` form):**
In the full measurement case on a finite DAG `G`, if every node `i ∈ V` admits vertex-disjoint
directed paths from `Ne` to its in-neighbors, then for any family of real-analytic higher-order
interactions `g : ∀ d, NodeDynamics G d`, identifiability of `nonAdditiveDynamics α β (g d)` in
$\mathcal{F}^A$ holds generically (`IsGenericProperty G`) in the sense of Definition 5. -/
theorem generic_identifiability_nonAdditive_isGenericProperty
    [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsAcyclic) (Ne : Finset V)
    (hpaths : ∀ i : V, HasVertexDisjointPathsToInNeighbors G Ne i)
    (g : ∀ d : DelayConfig G, NodeDynamics G d)
    (hg_an : ∀ d : DelayConfig G, IsAnalyticNodeDynamics (g d)) :
    IsGenericProperty G fun d _K α β ↦
      IsIdentifiableNetworkAt hG {Ψ | IsAnalyticNodeDynamics Ψ} (Ne : Set V)
        (nonAdditiveDynamics α β (g d)) :=
  ⟨1, zero_lt_one, fun d ↦
    generic_identifiability_nonAdditive_of_vertexDisjointPaths hG d Ne hpaths 1 zero_lt_one
      (g d) (hg_an d)⟩

/-- **Theorem 1 (`\label{thm:sufficiency}`, Definition 2 `IsGenericallyIdentifiableNetwork` form):**
Under the vertex-disjoint path condition, for any delay config `d`, `K ≥ 1`, tail `β`, and
real-analytic interaction `g`, the network `G` is generically identifiable in $\mathcal{F}^A$
with respect to `α ↦ nonAdditiveDynamics α β g` in the exact sense of Definition 2. -/
theorem isGenericallyIdentifiable_nonAdditive_of_vertexDisjointPaths
    [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsAcyclic) (d : DelayConfig G) (Ne : Finset V)
    (hpaths : ∀ i : V, HasVertexDisjointPathsToInNeighbors G Ne i)
    (K : ℕ) (hK : 0 < K) (β : EdgeDelayIdx G d → AnalyticTail K)
    (g : NodeDynamics G d) (hg_an : IsAnalyticNodeDynamics g) :
    IsGenericallyIdentifiableNetwork hG {Ψ | IsAnalyticNodeDynamics Ψ} (Ne : Set V)
      (fun α : ParamIdx G d K → ℝ ↦ nonAdditiveDynamics α β g) :=
  generic_identifiability_nonAdditive_of_vertexDisjointPaths hG d Ne hpaths K hK g hg_an β

/-- **Theorem 1 (Fully additive $K$-generic identifiability in $\mathcal{F}^A$ — exact Definition 5
generic property):**
In the full measurement case on a finite DAG `G`, if every node `i ∈ V` admits vertex-disjoint
directed paths from `Ne` to its in-neighbors, then identifiability in the full non-additive
analytic class $\mathcal{F}^A$ holds **generically** (`IsGenericProperty G`). -/
theorem generic_identifiability_fullyAdditive_of_vertexDisjointPaths
    [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsAcyclic) (Ne : Finset V)
    (hpaths : ∀ i : V, HasVertexDisjointPathsToInNeighbors G Ne i) :
    IsGenericProperty G fun _d _K α β ↦
      IsIdentifiableNetworkAt hG {Ψ | IsAnalyticNodeDynamics Ψ} (Ne : Set V)
        (fullyAdditiveDynamics α β) := by
  refine ⟨1, zero_lt_one, fun d ↦ ?_⟩
  have h := generic_identifiability_nonAdditive_of_vertexDisjointPaths hG d Ne hpaths 1 zero_lt_one
    (fun _ _ ↦ 0) (fun _ ↦ analyticOnNhd_const)
  have heq : ∀ (α : ParamIdx G d 1 → ℝ) (β : EdgeDelayIdx G d → AnalyticTail 1),
      nonAdditiveDynamics α β (fun _ _ ↦ 0) = fullyAdditiveDynamics α β := by
    intro α β; funext i x; simp [nonAdditiveDynamics_apply]
  intro β; simpa only [heq] using h β

/-- **Theorem 1 (General non-additive finite-parameter generic identifiability matching
$Q_{\min} = (P_{\min}, G)^T$ in the proof of Theorem 1):**
Let `gFam : (Γ → ℝ) → NodeDynamics G d` be any finite-dimensional real-analytic family of
non-additive parts (which may include arbitrary constant terms and multivariate interactions,
without requiring `gFam 0 = 0`). Then for every `K ≥ 1` and every analytic tail `β`, for
Lebesgue-almost all joint parameter vectors `(α, G) : (ParamIdx G d K → ℝ) × (Γ → ℝ)`, the
non-additive network `nonAdditiveDynamics α β (gFam G)` is identifiable in the full non-additive
analytic class $\mathcal{F}^A$. -/
theorem generic_identifiability_paramFamily_of_vertexDisjointPaths
    [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsAcyclic) (d : DelayConfig G) (Ne : Finset V)
    (hpaths : ∀ i : V, HasVertexDisjointPathsToInNeighbors G Ne i)
    (K : ℕ) (hK : 0 < K) (β : EdgeDelayIdx G d → AnalyticTail K)
    {Γ : Type*} [Fintype Γ]
    (gFam : (Γ → ℝ) → NodeDynamics G d)
    (hgFam_an : ∀ v : V, AnalyticOnNhd ℝ
      (fun p : (Γ → ℝ) × NodeInputSpace G d v ↦ gFam p.1 v p.2) Set.univ) :
    (volume : Measure ((ParamIdx G d K → ℝ) × (Γ → ℝ)))
      {p | ¬ IsIdentifiableNetworkAt hG {Ψ | IsAnalyticNodeDynamics Ψ} (Ne : Set V)
        (nonAdditiveDynamics p.1 β (gFam p.2))} = 0 := by
  let Q := ParamIdx G d K ⊕ Γ
  let eQ : ((ParamIdx G d K → ℝ) × (Γ → ℝ)) ≃L[ℝ] (Q → ℝ) :=
    (LinearEquiv.sumArrowLequivProdArrow (ParamIdx G d K) Γ ℝ ℝ).symm.toContinuousLinearEquiv
  let Φfam : (Q → ℝ) → NodeDynamics G d :=
    fun q ↦ nonAdditiveDynamics (eQ.symm q).1 β (gFam (eQ.symm q).2)
  have hg_each : ∀ γ : Γ → ℝ, IsAnalyticNodeDynamics (gFam γ) := by
    intro γ v x _
    have hinr : AnalyticAt ℝ (fun y : NodeInputSpace G d v ↦ (γ, y)) x := by
      have hfun : (fun y : NodeInputSpace G d v ↦ (γ, y)) =
          fun y ↦ (γ, (0 : NodeInputSpace G d v)) +
            ContinuousLinearMap.inr ℝ (Γ → ℝ) (NodeInputSpace G d v) y := by
        funext y; simp [ContinuousLinearMap.inr]
      rw [hfun]
      exact analyticAt_const.add
        ((ContinuousLinearMap.inr ℝ (Γ → ℝ) (NodeInputSpace G d v)).analyticAt x)
    exact AnalyticAt.comp (g := fun p : (Γ → ℝ) × NodeInputSpace G d v ↦ gFam p.1 v p.2)
      (hgFam_an v (γ, x) (Set.mem_univ _)) hinr
  have hΦfam_an_each : ∀ q : Q → ℝ, IsAnalyticNodeDynamics (Φfam q) :=
    fun q ↦ isAnalyticNodeDynamics_nonAdditive (eQ.symm q).1 β (hg_each (eQ.symm q).2)
  have hΦfam_joint : ∀ v : V, AnalyticOnNhd ℝ
      (fun p : (Q → ℝ) × NodeInputSpace G d v ↦ Φfam p.1 v p.2) Set.univ := by
    intro v p _
    simp only [Φfam, nonAdditiveDynamics_apply, fullyAdditiveDynamics_apply]
    have hfst : AnalyticAt ℝ (fun r : (Q → ℝ) × NodeInputSpace G d v ↦ (eQ.symm r.1).1) p :=
      (((ContinuousLinearMap.fst ℝ (ParamIdx G d K → ℝ) (Γ → ℝ)).comp
        eQ.symm.toContinuousLinearMap).comp
        (ContinuousLinearMap.fst ℝ (Q → ℝ) (NodeInputSpace G d v))).analyticAt p
    have hsnd : AnalyticAt ℝ (fun r : (Q → ℝ) × NodeInputSpace G d v ↦ (eQ.symm r.1).2) p :=
      (((ContinuousLinearMap.snd ℝ (ParamIdx G d K → ℝ) (Γ → ℝ)).comp
        eQ.symm.toContinuousLinearMap).comp
        (ContinuousLinearMap.fst ℝ (Q → ℝ) (NodeInputSpace G d v))).analyticAt p
    have hadd : AnalyticAt ℝ (fun r : (Q → ℝ) × NodeInputSpace G d v ↦
        ∑ idx : NodeInputIdx G d v, edgeDelayFn (eQ.symm r.1).1 β ⟨v, idx⟩ (r.2 idx)) p := by
      refine Finset.analyticAt_fun_sum Finset.univ fun idx _ ↦ ?_
      have hx : AnalyticAt ℝ (fun r : (Q → ℝ) × NodeInputSpace G d v ↦ r.2 idx) p :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : NodeInputIdx G d v ↦ ℝ) idx).comp
          (ContinuousLinearMap.snd ℝ (Q → ℝ) (NodeInputSpace G d v))).analyticAt p
      simp only [edgeDelayFn_def]
      refine (Finset.analyticAt_fun_sum Finset.univ fun s _ ↦ ?_).add
        (((β ⟨v, idx⟩).analyticOnNhd_eval _ (Set.mem_univ _)).comp hx)
      have hα : AnalyticAt ℝ (fun r : (Q → ℝ) × NodeInputSpace G d v ↦
          (eQ.symm r.1).1 (⟨v, idx⟩, s)) p :=
        ((ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : ParamIdx G d K ↦ ℝ) (⟨v, idx⟩, s)).analyticAt _).comp hfst
      exact hα.mul (hx.pow (s.1 + 1))
    have hg_at : AnalyticAt ℝ (fun r : (Q → ℝ) × NodeInputSpace G d v ↦
        gFam (eQ.symm r.1).2 v r.2) p :=
      AnalyticAt.comp (g := fun r : (Γ → ℝ) × NodeInputSpace G d v ↦ gFam r.1 v r.2)
        (hgFam_an v _ (Set.mem_univ _))
        (hsnd.prod ((ContinuousLinearMap.snd ℝ (Q → ℝ) (NodeInputSpace G d v)).analyticAt p))
    exact hadd.add hg_at
  have hwit : ∀ i : V, ∃ (q₀ : Q → ℝ) (col : NodeInputIdx G d i → UnfoldedVertex G d),
      (Matrix.of fun r c : NodeInputIdx G d i ↦
        fderiv ℝ (fun uVec : UnfoldedVertex G d → ℝ ↦
          unfoldedInNeighborMap hG (Φfam q₀) (Ne : Set V) i uVec r) 0
          (Pi.single (col c) 1)).det ≠ 0 := by
    intro i
    obtain ⟨α₀, col, hdet₀⟩ :=
      exists_col_det_ne_zero_linearCancel hG d hK Ne (hpaths i) β (hg_each 0)
    refine ⟨eQ (α₀, 0), col, ?_⟩
    have hΦq₀ : Φfam (eQ (α₀, 0)) = nonAdditiveDynamics α₀ β (gFam 0) := by simp [Φfam]
    simpa only [hΦq₀] using hdet₀
  have hnull_Q := ae_identifiable_of_analytic_family hG d (Ne : Set V) Φfam hΦfam_an_each
    hΦfam_joint hwit
  have _hhaar_prod : (volume : Measure ((ParamIdx G d K → ℝ) × (Γ → ℝ))).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have _hhaar_map : ((volume : Measure (Q → ℝ)).map eQ.symm).IsAddHaarMeasure :=
    eQ.symm.isAddHaarMeasure_map volume
  have hac : (volume : Measure ((ParamIdx G d K → ℝ) × (Γ → ℝ))) ≪
      (volume : Measure (Q → ℝ)).map eQ.symm :=
    Measure.absolutelyContinuous_isAddHaarMeasure _ _
  have hmap0 : ((volume : Measure (Q → ℝ)).map eQ.symm)
      {p | ¬ IsIdentifiableNetworkAt hG {Ψ | IsAnalyticNodeDynamics Ψ} (Ne : Set V)
        (nonAdditiveDynamics p.1 β (gFam p.2))} = 0 := by
    have hpre : eQ.symm ⁻¹' {p | ¬ IsIdentifiableNetworkAt hG {Ψ | IsAnalyticNodeDynamics Ψ}
        (Ne : Set V) (nonAdditiveDynamics p.1 β (gFam p.2))} =
        {q | ¬ IsIdentifiableNetworkAt hG {Ψ | IsAnalyticNodeDynamics Ψ}
          (Ne : Set V) (Φfam q)} := by
      ext q; simp [Φfam]
    have h1 := eQ.symm.toHomeomorph.toMeasurableEquiv.map_apply
      (μ := (volume : Measure (Q → ℝ)))
      {p | ¬ IsIdentifiableNetworkAt hG {Ψ | IsAnalyticNodeDynamics Ψ}
        (Ne : Set V) (nonAdditiveDynamics p.1 β (gFam p.2))}
    simp only [Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph] at h1
    rw [h1, hpre]
    exact hnull_Q
  exact hac hmap0

/-- For any `K ≥ 1`, tail `β`, and real-analytic `g`, `nonAdditiveDynamics α β g` satisfies
`IsValidEdgeDependence` for Lebesgue-almost all `α : ParamIdx G d K → ℝ`. -/
theorem ae_isValidEdgeDependence_nonAdditive [Fintype V] [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] {d : DelayConfig G} {K : ℕ} (hK : 0 < K)
    (β : EdgeDelayIdx G d → AnalyticTail K) {g : NodeDynamics G d}
    (hg_an : IsAnalyticNodeDynamics g) :
    (volume : Measure (ParamIdx G d K → ℝ))
      {α | ¬ IsValidEdgeDependence (nonAdditiveDynamics α β g)} = 0 := by
  have hsub : {α : ParamIdx G d K → ℝ |
      ¬ IsValidEdgeDependence (nonAdditiveDynamics α β g)} ⊆
      ⋃ p : {q : V × V // G.Adj q.2 q.1}, {α : ParamIdx G d K → ℝ |
        fderiv ℝ (nonAdditiveDynamics α β g p.1.1) 0
          (Pi.single ⟨⟨p.1.2, p.2⟩, ⟨0, Nat.succ_pos _⟩⟩ 1) = 0} := by
    intro α hα; simp only [Set.mem_ofPred_eq] at hα
    rw [isValidEdgeDependence_def] at hα; push Not at hα
    obtain ⟨i, j, hji, hzero⟩ := hα; exact Set.mem_iUnion.mpr ⟨⟨(i, j), hji⟩, hzero _ 0⟩
  refine measure_mono_null hsub (measure_iUnion_null fun ⟨⟨i, j⟩, hji⟩ ↦ ?_)
  let idx₀ : NodeInputIdx G d i := ⟨⟨j, hji⟩, ⟨0, Nat.succ_pos _⟩⟩
  let c : ℝ := deriv (β ⟨i, idx₀⟩).eval 0 + fderiv ℝ (g i) 0 (Pi.single idx₀ 1)
  let L : (ParamIdx G d K → ℝ) → ℝ := fun α ↦ α (⟨i, idx₀⟩, ⟨0, hK⟩) + c
  have hL_eq : ∀ α : ParamIdx G d K → ℝ,
      fderiv ℝ (nonAdditiveDynamics α β g i) 0 (Pi.single idx₀ 1) = L α := fun α ↦ by
    let proj : NodeInputIdx G d i → NodeInputSpace G d i →L[ℝ] ℝ :=
      fun idx ↦ ContinuousLinearMap.proj (R := ℝ) idx
    have hterm : ∀ idx ∈ (Finset.univ : Finset (NodeInputIdx G d i)),
        HasFDerivAt (fun x : NodeInputSpace G d i ↦ edgeDelayFn α β ⟨i, idx⟩ (x idx))
          ((fderiv ℝ (edgeDelayFn α β ⟨i, idx⟩) 0).comp (proj idx)) 0 := fun idx _ ↦
      HasFDerivAt.comp (x := (0 : NodeInputSpace G d i))
        (g := edgeDelayFn α β ⟨i, idx⟩) (f := proj idx)
        (analyticOnNhd_edgeDelayFn α β ⟨i, idx⟩ 0 (Set.mem_univ _)).differentiableAt.hasFDerivAt
        (proj idx).hasFDerivAt
    have hf : fderiv ℝ (nonAdditiveDynamics α β g i) 0 (Pi.single idx₀ 1) =
        deriv (edgeDelayFn α β ⟨i, idx₀⟩) 0 + fderiv ℝ (g i) 0 (Pi.single idx₀ 1) := by
      rw [show nonAdditiveDynamics α β g i =
          fun x ↦ (∑ idx, edgeDelayFn α β ⟨i, idx⟩ (x idx)) + g i x from rfl,
        ((HasFDerivAt.fun_sum hterm).fun_add
          (hg_an i 0 (Set.mem_univ _)).differentiableAt.hasFDerivAt).fderiv]
      simp only [add_apply, sum_apply, ContinuousLinearMap.comp_apply, proj,
        ContinuousLinearMap.proj_apply]
      rw [Finset.sum_eq_single idx₀ (fun idx _ hne ↦ by rw [Pi.single_eq_of_ne hne, map_zero])
        (fun hnot ↦ False.elim (hnot (Finset.mem_univ _))), Pi.single_eq_same,
        fderiv_eq_smul_deriv, one_smul]
    have hd : deriv (edgeDelayFn α β ⟨i, idx₀⟩) 0 =
        α (⟨i, idx₀⟩, ⟨0, hK⟩) + deriv (β ⟨i, idx₀⟩).eval 0 := by
      change edgeDelayDeriv α β ⟨i, idx₀⟩ 0 = _
      rw [edgeDelayDeriv_eq, Finset.sum_eq_single ⟨0, hK⟩
        (fun s _ hs ↦ by simp [zero_pow fun h ↦ hs (Fin.ext h)])
        (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))]
      simp
    rw [hf, hd, add_assoc]
  have hL_an : AnalyticOnNhd ℝ L Set.univ := fun α _ ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ParamIdx G d K ↦ ℝ)
      (⟨i, idx₀⟩, ⟨0, hK⟩)).analyticAt α).add analyticAt_const
  let α₁ : ParamIdx G d K → ℝ := Pi.single (⟨i, idx₀⟩, ⟨0, hK⟩) (1 - c)
  refine measure_mono_null (fun α hα ↦ ?_)
    (hL_an.measure_setOf_eq_zero isPreconnected_univ ⟨α₁, Set.mem_univ _, by simp [L, α₁]⟩)
  simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and] at hα ⊢; exact (hL_eq α).symm.trans hα

/-- **Theorem 1 (`\label{thm:sufficiency}`, Assumption 1 valid-edge form):**
Under the vertex-disjoint path condition, `$K$-generically` `nonAdditiveDynamics α β g` satisfies
`IsValidEdgeDependence` and is identifiable in the valid-edge analytic class. -/
theorem generic_identifiability_nonAdditive_validEdge_of_vertexDisjointPaths
    [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsAcyclic) (d : DelayConfig G) (Ne : Finset V)
    (hpaths : ∀ i : V, HasVertexDisjointPathsToInNeighbors G Ne i)
    (K : ℕ) (hK : 0 < K)
    (g : NodeDynamics G d) (hg_an : IsAnalyticNodeDynamics g) :
    IsKGeneric d K fun α β ↦
      IsValidEdgeDependence (nonAdditiveDynamics α β g) ∧
      IsIdentifiableNetworkAt hG {Ψ | IsAnalyticNodeDynamics Ψ ∧ IsValidEdgeDependence Ψ}
        (Ne : Set V) (nonAdditiveDynamics α β g) := by
  intro β
  refine measure_mono_null (fun α hα ↦ ?_) (measure_union_null
    (ae_isValidEdgeDependence_nonAdditive hK β hg_an)
    (generic_identifiability_nonAdditive_of_vertexDisjointPaths hG d Ne hpaths K hK g hg_an β))
  by_contra hmem
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hmem
  exact hα ⟨hmem.1, fun Φ' hΦ' hF ↦ hmem.2 Φ' hΦ'.1 hF⟩

end Theorem1

end Papers.arxiv_2510_20537
