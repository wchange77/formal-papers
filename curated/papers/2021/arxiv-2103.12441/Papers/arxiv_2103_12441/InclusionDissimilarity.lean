module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre-Louis Antonsanti, Joan Glaunès,
   Thomas Benseghir, Vincent Jugnon, Irène Kaltenmark, "Partial Matching in the Space of
   Varifolds", arXiv:2103.12441 (v1), https://arxiv.org/abs/2103.12441. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2103_12441.Dissimilarity

import PaperLib.Geometry.MeasureTheory.ApproximateTangent.Basic
import PaperLib.Geometry.MeasureTheory.ApproximateTangent.Uniqueness
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Inclusion, Monotonicity, and Disjoint Zero-Dissimilarity Properties (Propositions 2–4)

Formalization of Section 2.2 of `arXiv:2103.12441v1` (*Partial Matching in the Space of Varifolds*),
proved under standard Lean axioms:

* **Proposition 2**: residual integral identity (Eq. (1))
  and vanishing $\Delta(S, T) = 0$ for oriented subshapes (`S.IsSubshape T`), plus bare-subset
  vanishing (`S.carrier ⊆ T.carrier`) for even/unoriented spherical kernels $k_t$.
* **Proposition 3**: pointwise representer monotonicity
  $\omega_{S'} \le \omega_S$ and dissimilarity monotonicity $\Delta(S', T) \le \Delta(S, T)$ for
  oriented subshapes (`S'.IsSubshape S`) and bare subsets under even spherical kernels.
* Planar horizontal segment shapes (`horizontalSegmentShape`), exact 1-dimensional Hausdorff length
  and Bochner line-integral reduction (`setIntegral_horizontalSegmentShape`), and a genuine-carrier
  counterexample (`exists_subset_carrier_partialDissimilarity_pos`) showing that bare carrier
  inclusion without orientation agreement fails Propositions 2–3 for oriented exponential kernels.
* **Proposition 4**: radial line-integral bounds (Eqs. (2)–(3))
  and existence of disjoint shifted horizontal segments
  $S_\epsilon^\alpha \cap T^\beta = \emptyset$ (`0 < α < β`, `0 < ε`) with
  $\Delta(S_\epsilon^\alpha, T^\beta) = 0$ for every nonnegative antitone radial spatial profile.

## Main declarations

* `Papers.arxiv_2103_12441.shapeRepresenter_sub_eq_neg_setIntegral_diff_of_isSubshape`,
  `Papers.arxiv_2103_12441.partialDissimilarity_eq_zero_of_isSubshape`,
  `Papers.arxiv_2103_12441.shapeRepresenter_mono_of_isSubshape`,
  `Papers.arxiv_2103_12441.partialDissimilarity_le_of_isSubshape`,
  `Papers.arxiv_2103_12441.partialDissimilarity_eq_zero_of_isSubshape_of_eq_zero`
* `Papers.arxiv_2103_12441.partialDissimilarity_eq_zero_of_subset_of_even`,
  `Papers.arxiv_2103_12441.partialDissimilarity_le_of_subset_of_even`,
  `Papers.arxiv_2103_12441.partialDissimilarity_eq_zero_of_subset_of_even_of_eq_zero`
* `Papers.arxiv_2103_12441.horizontalSegmentPoint`,
  `Papers.arxiv_2103_12441.horizontalSegmentShape`,
  `Papers.arxiv_2103_12441.setIntegral_horizontalSegmentShape`,
  `Papers.arxiv_2103_12441.exists_subset_carrier_partialDissimilarity_pos`
* `Papers.arxiv_2103_12441.shiftedSegmentShape`, `Papers.arxiv_2103_12441.targetSegmentShape`,
  `Papers.arxiv_2103_12441.sourceRadialIntegral`,
  `Papers.arxiv_2103_12441.targetRadialIntegral`,
  `Papers.arxiv_2103_12441.sourceRadialIntegral_bounds`,
  `Papers.arxiv_2103_12441.targetRadialIntegral_bounds`,
  `Papers.arxiv_2103_12441.exists_shifted_segment_radial_ineq`,
  `Papers.arxiv_2103_12441.proposition_4_disjoint_zero_partialDissimilarity`,
  `Papers.arxiv_2103_12441.exists_disjoint_gaussian_segments_partialDissimilarity_zero`

## Source correspondence

In `template.tex` (`arXiv:2103.12441v1`), Section 2.2 (lines
254–297): Proposition 2 (Eq. (1), lines 254–267),
Proposition 3 (lines 273–280), and Proposition 4
(Eqs. (2)–(3), lines 282–296).
-/

public section

namespace Papers.arxiv_2103_12441

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal ZeroAtInfty

/-! ### 1. Propositions 2 and 3 for Oriented Subshapes and Even Spherical Kernels -/

section SubshapeInclusion

variable {d : ℕ} [NeZero d] {kind : ShapeKind}
  (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [RKHS ℝ W (VarifoldPhaseSpace d) ℝ]
  (k_e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
  (k_t : UnitSphere d → UnitSphere d → ℝ)
  [IsVarifoldKernelPair d W k_e k_t]

private lemma partialDissimilarity_le_of_aligned_ae {S' S T : OrientedShape d kind}
    (hsub : S'.carrier ⊆ S.carrier)
    (hae : (fun x ↦ posSqThreshold (shapeRepresenter W k_e k_t S' (x, S'.orientSphere x) -
        shapeRepresenter W k_e k_t T (x, S'.orientSphere x)))
          =ᵐ[μHE[kind.dim d].restrict S'.carrier]
      fun x ↦ posSqThreshold (shapeRepresenter W k_e k_t S' (x, S.orientSphere x) -
        shapeRepresenter W k_e k_t T (x, S.orientSphere x)))
    (hmono : ∀ x ∈ S'.carrier,
      shapeRepresenter W k_e k_t S' (x, S.orientSphere x) ≤
        shapeRepresenter W k_e k_t S (x, S.orientSphere x)) :
    partialDissimilarity W k_e k_t S' T ≤ partialDissimilarity W k_e k_t S T := by
  have hIntS := integrableOn_partialDissimilarity W k_e k_t S T
  have hIntS' := (integrableOn_partialDissimilarity W k_e k_t S' T).congr_fun_ae hae
  rw [partialDissimilarity_def, partialDissimilarity_def, integral_congr_ae hae]
  exact (setIntegral_mono_on hIntS' (hIntS.mono_set hsub) S'.measurableSet_carrier
    fun x hx ↦ monotone_posSqThreshold (by linarith [hmono x hx])).trans
    (setIntegral_mono_set hIntS (Eventually.of_forall fun _ ↦ posSqThreshold_nonneg _)
      (Eventually.of_forall hsub))

/-- Residual integral identity (Eq. (1), `template.tex:264`): when $S$ is an oriented
subshape of $T$, $\omega_S(\mathbf{x}) - \omega_T(\mathbf{x}) = -\int_{T \setminus S} k(\mathbf{x},
\mathbf{y}) \, d\mathcal{H}^m(y)$. -/
theorem shapeRepresenter_sub_eq_neg_setIntegral_diff_of_isSubshape
    {S T : OrientedShape d kind} (hST : S.IsSubshape T) (p : VarifoldPhaseSpace d) :
    shapeRepresenter W k_e k_t S p - shapeRepresenter W k_e k_t T p =
      -∫ y in T.carrier \ S.carrier,
        k_e p.1 y * k_t p.2 (T.orientSphere y) ∂μHE[kind.dim d] := by
  obtain ⟨hST_sub, hST_ae⟩ := OrientedShape.isSubshape_iff.mp hST
  rw [shapeRepresenter_apply, shapeRepresenter_apply]
  have hIntT : IntegrableOn (fun y ↦ k_e p.1 y * k_t p.2 (T.orientSphere y))
      T.carrier μHE[kind.dim d] := by
    simpa only [varifoldKernel_apply] using integrableOn_varifoldKernel_right W k_e k_t T p
  have hsplit : (∫ y in T.carrier, k_e p.1 y * k_t p.2 (T.orientSphere y) ∂μHE[kind.dim d]) =
      (∫ y in S.carrier, k_e p.1 y * k_t p.2 (T.orientSphere y) ∂μHE[kind.dim d]) +
        ∫ y in T.carrier \ S.carrier, k_e p.1 y * k_t p.2 (T.orientSphere y) ∂μHE[kind.dim d] := by
    conv_lhs => rw [← Set.union_sdiff_cancel hST_sub]
    exact setIntegral_union disjoint_sdiff_self_right
      (T.measurableSet_carrier.diff S.measurableSet_carrier)
      (hIntT.mono_set hST_sub) (hIntT.mono_set Set.sdiff_subset)
  have hcongr : (∫ y in S.carrier, k_e p.1 y * k_t p.2 (S.orientSphere y) ∂μHE[kind.dim d]) =
      ∫ y in S.carrier, k_e p.1 y * k_t p.2 (T.orientSphere y) ∂μHE[kind.dim d] := by
    refine setIntegral_congr_ae S.measurableSet_carrier ?_
    filter_upwards [hST_ae] with y hy hyS
    rw [OrientedShape.orientSphere_def, OrientedShape.orientSphere_def, hy hyS]
  rw [hsplit, hcongr]; ring

/-- **Proposition 2 (`template.tex:254–267`)**: if $S$ is an oriented
subshape of $T$, then $\Delta(S, T) = 0$. -/
theorem partialDissimilarity_eq_zero_of_isSubshape
    {S T : OrientedShape d kind} (hST : S.IsSubshape T) :
    partialDissimilarity W k_e k_t S T = 0 := by
  rw [partialDissimilarity_def]
  refine setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ ?_
  rw [shapeRepresenter_sub_eq_neg_setIntegral_diff_of_isSubshape W k_e k_t hST]
  refine posSqThreshold_of_nonpos (neg_nonpos.mpr (integral_nonneg fun y ↦ ?_))
  exact show 0 ≤ k_e x y * k_t (S.orientSphere x) (T.orientSphere y) from
    mul_nonneg (IsVarifoldKernelPair.nonneg_spatial (W := W) (k_t := k_t) x y)
      (IsVarifoldKernelPair.nonneg_spherical (W := W) (k_e := k_e) _ _)

/-- Pointwise representer monotonicity (`template.tex:277`): if $S'$ is an oriented subshape of
$S$, then $\omega_{S'}(\mathbf{y}) \le \omega_S(\mathbf{y})$ for all $\mathbf{y} \in \mathbb{R}^d
\times \mathbb{S}^{d-1}$. -/
theorem shapeRepresenter_mono_of_isSubshape
    {S' S : OrientedShape d kind} (hS'S : S'.IsSubshape S) (p : VarifoldPhaseSpace d) :
    shapeRepresenter W k_e k_t S' p ≤ shapeRepresenter W k_e k_t S p := by
  have hsub := shapeRepresenter_sub_eq_neg_setIntegral_diff_of_isSubshape W k_e k_t hS'S p
  have hnn : 0 ≤ ∫ y in S.carrier \ S'.carrier,
      k_e p.1 y * k_t p.2 (S.orientSphere y) ∂μHE[kind.dim d] :=
    integral_nonneg fun y ↦ show 0 ≤ k_e p.1 y * k_t p.2 (S.orientSphere y) from
      mul_nonneg (IsVarifoldKernelPair.nonneg_spatial (W := W) (k_t := k_t) p.1 y)
        (IsVarifoldKernelPair.nonneg_spherical (W := W) (k_e := k_e) p.2 _)
  linarith

/-- **Proposition 3 (`template.tex:273–280`)**: if $S'$ is an oriented
subshape of $S$, then $\Delta(S', T) \le \Delta(S, T)$. -/
theorem partialDissimilarity_le_of_isSubshape
    {S' S : OrientedShape d kind} (hS'S : S'.IsSubshape S) (T : OrientedShape d kind) :
    partialDissimilarity W k_e k_t S' T ≤ partialDissimilarity W k_e k_t S T := by
  obtain ⟨hS'S_sub, hS'S_ae⟩ := OrientedShape.isSubshape_iff.mp hS'S
  refine partialDissimilarity_le_of_aligned_ae W k_e k_t hS'S_sub ?_
    fun x _ ↦ shapeRepresenter_mono_of_isSubshape W k_e k_t hS'S (x, S.orientSphere x)
  rw [EventuallyEq, ae_restrict_iff' S'.measurableSet_carrier]
  filter_upwards [hS'S_ae] with x hx hxS'
  rw [OrientedShape.orientSphere_def, OrientedShape.orientSphere_def, hx hxS']

/-- **Proposition 3, zero-inheritance clause (`template.tex:274–275`)**:
if $S'$ is an oriented subshape of $S$ and $\Delta(S, T) = 0$, then $\Delta(S', T) = 0$. -/
theorem partialDissimilarity_eq_zero_of_isSubshape_of_eq_zero
    {S' S T : OrientedShape d kind} (hS'S : S'.IsSubshape S)
    (h0 : partialDissimilarity W k_e k_t S T = 0) :
    partialDissimilarity W k_e k_t S' T = 0 :=
  le_antisymm ((partialDissimilarity_le_of_isSubshape W k_e k_t hS'S T).trans_eq h0)
    (partialDissimilarity_nonneg W k_e k_t S' T)

end SubshapeInclusion

section UnorientedSubsetInclusion

private lemma isApproximateTangentPlaneAt_of_subset {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} {M₁ M₂ : Set E} {x : E} {P Q : Submodule ℝ E}
    (hsub : M₁ ⊆ M₂) (hP : IsApproximateTangentPlaneAt m M₁ x P)
    (hQ : IsApproximateTangentPlaneAt m M₂ x Q) :
    IsApproximateTangentPlaneAt m M₁ x Q := by
  rw [isApproximateTangentPlaneAt_iff] at hP hQ ⊢
  refine ⟨hQ.1, hP.2.1, fun ε hε ↦ ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hQ.2.2 ε hε)
    (fun _ ↦ bot_le) fun r ↦ ENNReal.div_le_div_right (measure_mono ?_) _
  exact fun z hz ↦ ⟨⟨hsub hz.1.1, hz.1.2⟩, hz.2⟩

private lemma eq_or_eq_neg_of_plane_eq {d : ℕ} {kind : ShapeKind}
    {u v : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hplane : kind.plane u = kind.plane v) :
    u = v ∨ u = -v := by
  have hspan : (ℝ ∙ u) = (ℝ ∙ v) := by
    cases kind with
    | curve => simpa only [ShapeKind.plane_curve] using hplane
    | hypersurface =>
      simpa only [ShapeKind.plane_hypersurface, Submodule.orthogonal_orthogonal] using
        congrArg Submodule.orthogonal hplane
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_span_singleton_self u)
  have habs : |c| = 1 := by
    have hnorm := congrArg norm hc
    rwa [norm_smul, Real.norm_eq_abs, hv, hu, mul_one] at hnorm
  rcases abs_eq (zero_le_one' ℝ) |>.mp habs with rfl | rfl
  · left; simpa using hc.symm
  · right; simpa using hc.symm

/-- For bare carrier inclusion $S \subseteq T$ between compact `m`-rectifiable shapes, the unit
orientations satisfy $\tau_x S = \tau_x T$ or $\tau_x S = -\tau_x T$ at $\mathcal{H}^m$-almost
every $x \in S$. -/
theorem ae_orient_eq_or_eq_neg_of_subset {d : ℕ} {kind : ShapeKind}
    {S T : OrientedShape d kind} (hsub : S.carrier ⊆ T.carrier) :
    ∀ᵐ x ∂μHE[kind.dim d], x ∈ S.carrier →
      S.orient x = T.orient x ∨ S.orient x = -T.orient x := by
  filter_upwards [S.ae_isApproximateTangentPlaneAt, T.ae_isApproximateTangentPlaneAt,
    S.countablyRectifiable.ae_unique_isApproximateTangentPlaneAt,
    S.ae_norm_orient, T.ae_norm_orient] with x hStan hTtan hSuniq hSnorm hTnorm hxS
  exact eq_or_eq_neg_of_plane_eq (hSnorm hxS) (hTnorm (hsub hxS))
    (hSuniq hxS _ _ (hStan hxS)
      (isApproximateTangentPlaneAt_of_subset hsub (hStan hxS) (hTtan (hsub hxS))))

variable {d : ℕ} [NeZero d] {kind : ShapeKind}
  (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [RKHS ℝ W (VarifoldPhaseSpace d) ℝ]
  (k_e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
  (k_t : UnitSphere d → UnitSphere d → ℝ)
  [IsVarifoldKernelPair d W k_e k_t]

include W k_e in
omit [NeZero d] in
private lemma spherical_symm_of_kernelPair (u v : UnitSphere d) : k_t u v = k_t v u := by
  simpa using ((IsVarifoldKernelPair.posSemidef_spherical (d := d) (W := W) (k_e := k_e)
    (k_t := k_t)).1.apply v u)

include W k_e in
omit [NeZero d] in
private lemma spherical_even_left
    (heven : ∀ u v : UnitSphere d,
      k_t u ⟨-(v : EuclideanSpace ℝ (Fin d)), by simp⟩ = k_t u v)
    (u v : UnitSphere d) :
    k_t ⟨-(u : EuclideanSpace ℝ (Fin d)), by simp⟩ v = k_t u v := by
  rw [spherical_symm_of_kernelPair W k_e k_t _ v, heven v u,
    spherical_symm_of_kernelPair W k_e k_t v u]

private lemma ae_orientSphere_eq_or_neg_of_subset {S T : OrientedShape d kind}
    (hsub : S.carrier ⊆ T.carrier) :
    ∀ᵐ x ∂μHE[kind.dim d], x ∈ S.carrier →
      S.orientSphere x = T.orientSphere x ∨
        S.orientSphere x = ⟨-(T.orientSphere x : EuclideanSpace ℝ (Fin d)), by simp⟩ := by
  filter_upwards [ae_orient_eq_or_eq_neg_of_subset hsub, S.ae_coe_orientSphere,
    T.ae_coe_orientSphere] with x hor hScoe hTcoe hxS
  rcases hor hxS with heq | hneg
  · left; exact Subtype.ext (by rw [hScoe hxS, hTcoe (hsub hxS), heq])
  · right; exact Subtype.ext (by rw [hScoe hxS, Subtype.coe_mk, hTcoe (hsub hxS), hneg])

/-- Pointwise representer monotonicity for bare carrier inclusion $S' \subseteq S$ under an even
(unoriented) spherical kernel $k_t(u, -v) = k_t(u, v)$. -/
theorem shapeRepresenter_mono_of_subset_of_even
    (heven : ∀ u v : UnitSphere d,
      k_t u ⟨-(v : EuclideanSpace ℝ (Fin d)), by simp⟩ = k_t u v)
    {S' S : OrientedShape d kind} (hsub : S'.carrier ⊆ S.carrier)
    (p : VarifoldPhaseSpace d) :
    shapeRepresenter W k_e k_t S' p ≤ shapeRepresenter W k_e k_t S p := by
  rw [shapeRepresenter_apply, shapeRepresenter_apply]
  have hIntS : IntegrableOn (fun y ↦ k_e p.1 y * k_t p.2 (S.orientSphere y))
      S.carrier μHE[kind.dim d] := by
    simpa only [varifoldKernel_apply] using integrableOn_varifoldKernel_right W k_e k_t S p
  have hcongr :
      (∫ y in S'.carrier, k_e p.1 y * k_t p.2 (S'.orientSphere y) ∂μHE[kind.dim d]) =
        ∫ y in S'.carrier, k_e p.1 y * k_t p.2 (S.orientSphere y) ∂μHE[kind.dim d] := by
    refine setIntegral_congr_ae S'.measurableSet_carrier ?_
    filter_upwards [ae_orientSphere_eq_or_neg_of_subset hsub] with y hy hyS'
    rcases hy hyS' with heq | hneg
    · rw [heq]
    · rw [hneg, heven]
  rw [hcongr]
  refine setIntegral_mono_set hIntS (Eventually.of_forall fun y ↦ ?_) (Eventually.of_forall hsub)
  exact show 0 ≤ k_e p.1 y * k_t p.2 (S.orientSphere y) from
    mul_nonneg (IsVarifoldKernelPair.nonneg_spatial (W := W) (k_t := k_t) p.1 y)
      (IsVarifoldKernelPair.nonneg_spherical (W := W) (k_e := k_e) p.2 _)

/-- **Proposition 2 for even/unoriented kernels**: when $k_t(u, -v) =
k_t(u, v)$, bare carrier inclusion $S \subseteq T$ suffices for $\Delta(S, T) = 0$. -/
theorem partialDissimilarity_eq_zero_of_subset_of_even
    (heven : ∀ u v : UnitSphere d,
      k_t u ⟨-(v : EuclideanSpace ℝ (Fin d)), by simp⟩ = k_t u v)
    {S T : OrientedShape d kind} (hsub : S.carrier ⊆ T.carrier) :
    partialDissimilarity W k_e k_t S T = 0 := by
  rw [partialDissimilarity_def]
  refine setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ posSqThreshold_of_nonpos ?_
  linarith [shapeRepresenter_mono_of_subset_of_even W k_e k_t heven hsub (x, S.orientSphere x)]

/-- **Proposition 3 for even/unoriented kernels**: when $k_t(u, -v) =
k_t(u, v)$, bare carrier inclusion $S' \subseteq S$ implies $\Delta(S', T) \le \Delta(S, T)$. -/
theorem partialDissimilarity_le_of_subset_of_even
    (heven : ∀ u v : UnitSphere d,
      k_t u ⟨-(v : EuclideanSpace ℝ (Fin d)), by simp⟩ = k_t u v)
    {S' S : OrientedShape d kind} (hsub : S'.carrier ⊆ S.carrier)
    (T : OrientedShape d kind) :
    partialDissimilarity W k_e k_t S' T ≤ partialDissimilarity W k_e k_t S T := by
  have hω_even (Q : OrientedShape d kind) (x : EuclideanSpace ℝ (Fin d)) (u : UnitSphere d) :
      shapeRepresenter W k_e k_t Q (x, ⟨-(u : EuclideanSpace ℝ (Fin d)), by simp⟩) =
        shapeRepresenter W k_e k_t Q (x, u) := by
    rw [shapeRepresenter_apply, shapeRepresenter_apply]
    exact setIntegral_congr_fun Q.measurableSet_carrier fun y _ ↦ by
      rw [spherical_even_left W k_e k_t heven u (Q.orientSphere y)]
  refine partialDissimilarity_le_of_aligned_ae W k_e k_t hsub ?_
    fun x _ ↦ shapeRepresenter_mono_of_subset_of_even W k_e k_t heven hsub (x, S.orientSphere x)
  rw [EventuallyEq, ae_restrict_iff' S'.measurableSet_carrier]
  filter_upwards [ae_orientSphere_eq_or_neg_of_subset hsub] with x hx hxS'
  rcases hx hxS' with heq | hneg
  · rw [heq]
  · rw [hneg, hω_even S' x (S.orientSphere x), hω_even T x (S.orientSphere x)]

/-- **Proposition 3, zero-inheritance clause for even/unoriented kernels**: if $k_t(u, -v) =
k_t(u, v)$, $S' \subseteq S$, and $\Delta(S, T) = 0$, then $\Delta(S', T) = 0$. -/
theorem partialDissimilarity_eq_zero_of_subset_of_even_of_eq_zero
    (heven : ∀ u v : UnitSphere d,
      k_t u ⟨-(v : EuclideanSpace ℝ (Fin d)), by simp⟩ = k_t u v)
    {S' S T : OrientedShape d kind} (hsub : S'.carrier ⊆ S.carrier)
    (h0 : partialDissimilarity W k_e k_t S T = 0) :
    partialDissimilarity W k_e k_t S' T = 0 :=
  le_antisymm ((partialDissimilarity_le_of_subset_of_even W k_e k_t heven hsub T).trans_eq h0)
    (partialDissimilarity_nonneg W k_e k_t S' T)

end UnorientedSubsetInclusion

/-! ### 2. Planar Horizontal Segment Shapes and Opposite-Orientation Counterexample -/

/-- Planar point $(s, y_0) \in \mathbb{R}^2$. -/
def horizontalSegmentPoint (s y₀ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![s, y₀]

/-- Unfolding equation for `horizontalSegmentPoint`. -/
theorem horizontalSegmentPoint_def (s y₀ : ℝ) :
    horizontalSegmentPoint s y₀ = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![s, y₀] := by rfl

@[simp]
theorem horizontalSegmentPoint_apply_zero (s y₀ : ℝ) : horizontalSegmentPoint s y₀ 0 = s := by rfl

@[simp]
theorem horizontalSegmentPoint_apply_one (s y₀ : ℝ) : horizontalSegmentPoint s y₀ 1 = y₀ := by rfl

/-- Squared Euclidean distance between `horizontalSegmentPoint s₁ y₁` and
`horizontalSegmentPoint s₂ y₂`. -/
theorem norm_sq_horizontalSegmentPoint_sub (s₁ y₁ s₂ y₂ : ℝ) :
    ‖horizontalSegmentPoint s₁ y₁ - horizontalSegmentPoint s₂ y₂‖ ^ 2 =
      (s₁ - s₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Horizontal parametrization `s ↦ (s, y₀)` is a global isometry from $\mathbb{R}$ into
$\mathbb{R}^2$. -/
theorem isometry_horizontalSegmentPoint (y₀ : ℝ) :
    Isometry (fun s ↦ horizontalSegmentPoint s y₀) := by
  refine Isometry.of_dist_eq fun s₁ s₂ ↦ ?_
  rw [dist_eq_norm, Real.dist_eq, ← Real.sqrt_sq_eq_abs (s₁ - s₂)]
  have h := norm_sq_horizontalSegmentPoint_sub s₁ y₀ s₂ y₀
  rw [sub_self, zero_pow two_ne_zero, add_zero] at h
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

private lemma euclideanHausdorffMeasure_one_real : (μHE[1] : Measure ℝ) = volume := by
  simpa [Module.finrank_self] using
    (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := ℝ))

private lemma norm_smul_e0_fin_two {sgn : ℝ} (hsgn : |sgn| = 1) :
    ‖sgn • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  have he0 : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
    (defaultUnitVector_def 2) ▸ norm_eq_of_mem_sphere (defaultUnitVector 2)
  rw [norm_smul, Real.norm_eq_abs, hsgn, he0, mul_one]

private lemma restrict_horizontalSegmentImage_eq_map (y₀ : ℝ) {s : Set ℝ} :
    μHE[1].restrict ((fun t ↦ horizontalSegmentPoint t y₀) '' s) =
      Measure.map (fun t ↦ horizontalSegmentPoint t y₀) (volume.restrict s) := by
  let φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ horizontalSegmentPoint t y₀
  have hφ : Isometry φ := isometry_horizontalSegmentPoint y₀
  ext B hB
  rw [Measure.restrict_apply hB, Measure.map_apply hφ.continuous.measurable hB,
    Measure.restrict_apply (hφ.continuous.measurable hB)]
  have hset : B ∩ φ '' s = φ '' (φ ⁻¹' B ∩ s) := by
    ext p; constructor
    · rintro ⟨hpB, t, hts, rfl⟩; exact ⟨t, ⟨hpB, hts⟩, rfl⟩
    · rintro ⟨t, ⟨htB, hts⟩, rfl⟩; exact ⟨htB, t, hts, rfl⟩
  rw [hset, hφ.euclideanHausdorffMeasure_image, euclideanHausdorffMeasure_one_real]

private lemma isApproximateTangentPlaneAt_horizontalSegment_interior {a b y₀ s sgn : ℝ}
    (hsgn : |sgn| = 1) (hs : s ∈ Set.Ioo a b) :
    IsApproximateTangentPlaneAt 1 ((fun t ↦ horizontalSegmentPoint t y₀) '' Set.Icc a b)
      (horizontalSegmentPoint s y₀)
      (ℝ ∙ (sgn • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)))) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ e₀
  let C : Set (EuclideanSpace ℝ (Fin 2)) := (fun t ↦ horizontalSegmentPoint t y₀) '' Set.Icc a b
  let x := horizontalSegmentPoint s y₀
  have hsgn_ne : sgn ≠ 0 := fun h0 ↦ by simp [h0] at hsgn
  rw [Submodule.span_singleton_smul_eq (IsUnit.mk0 sgn hsgn_ne) e₀]
  have he0_norm : ‖e₀‖ = 1 := by
    simpa only [one_smul] using norm_smul_e0_fin_two (sgn := 1) (by simp)
  have he0_ne : e₀ ≠ 0 := fun h0 ↦ by simp [h0] at he0_norm
  have hW_tan : IsApproximateTangentPlaneAt 1 (W : Set (EuclideanSpace ℝ (Fin 2))) 0 W :=
    isApproximateTangentPlaneAt_submodule W (finrank_span_singleton he0_ne) W.zero_mem
  rw [isApproximateTangentPlaneAt_iff] at hW_tan ⊢
  let δ : ℝ := min (s - a) (b - s)
  have hδ : 0 < δ := lt_min (sub_pos.mpr hs.1) (sub_pos.mpr hs.2)
  have hadd_pt (u : ℝ) : x + u • e₀ = horizontalSegmentPoint (s + u) y₀ := by
    ext i; fin_cases i <;> simp [x, e₀, horizontalSegmentPoint]
  have hlocal {r : ℝ} (hr : r ∈ Set.Ioo 0 δ) :
      ((fun w ↦ x + w) '' ((W : Set (EuclideanSpace ℝ (Fin 2))) ∩ closedBall 0 r)) =
        C ∩ closedBall x r := by
    ext z; constructor
    · rintro ⟨w, ⟨hwW, hwB⟩, rfl⟩
      obtain ⟨u, rfl⟩ := Submodule.mem_span_singleton.mp hwW
      have hu_norm : |u| ≤ r := by
        have h := mem_closedBall_zero_iff.mp hwB
        rwa [norm_smul, Real.norm_eq_abs, he0_norm, mul_one] at h
      have hrδ : r < δ := hr.2
      rw [abs_le] at hu_norm
      refine ⟨⟨s + u, ⟨by linarith [min_le_left (s - a) (b - s)],
        by linarith [min_le_right (s - a) (b - s)]⟩, (hadd_pt u).symm⟩, ?_⟩
      simpa [mem_closedBall, dist_eq_norm] using mem_closedBall_zero_iff.mp hwB
    · rintro ⟨⟨t, _, rfl⟩, htB⟩
      refine ⟨(t - s) • e₀, ⟨Submodule.mem_span_singleton.mpr ⟨t - s, rfl⟩, ?_⟩, ?_⟩
      · rw [mem_closedBall_zero_iff]
        have hdiff : horizontalSegmentPoint t y₀ - x = (t - s) • e₀ := by
          ext i; fin_cases i <;> simp [x, e₀, horizontalSegmentPoint]
        rw [← hdiff]; simpa [mem_closedBall, dist_eq_norm] using htB
      · dsimp only; rw [hadd_pt, add_sub_cancel]
  refine ⟨hW_tan.1, ?_, fun ε hε ↦ ?_⟩
  · have hev : (fun r ↦ μHE[1] (C ∩ closedBall x r) /
          volume (closedBall (0 : EuclideanSpace ℝ (Fin 1)) r)) =ᶠ[𝓝[>] 0]
        (fun r ↦ μHE[1] ((W : Set (EuclideanSpace ℝ (Fin 2))) ∩ closedBall 0 r) /
          volume (closedBall (0 : EuclideanSpace ℝ (Fin 1)) r)) := by
      filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
      rw [← hlocal hr, (isometry_add_left x).euclideanHausdorffMeasure_image]
    rw [Filter.limsup_congr hev]; exact hW_tan.2.1
  · refine (hW_tan.2.2 ε hε).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    have hcone : (fun w ↦ x + w) ''
          {w ∈ (W : Set (EuclideanSpace ℝ (Fin 2))) ∩ closedBall 0 r |
            ε * dist w 0 < infDist (w - 0) (W : Set (EuclideanSpace ℝ (Fin 2)))} =
        {z ∈ C ∩ closedBall x r |
          ε * dist z x < infDist (z - x) (W : Set (EuclideanSpace ℝ (Fin 2)))} := by
      ext z; constructor
      · rintro ⟨w, ⟨hw, hlt⟩, rfl⟩
        exact ⟨hlocal hr ▸ ⟨w, hw, rfl⟩, by simpa [dist_eq_norm] using hlt⟩
      · rintro ⟨hz, hlt⟩
        rw [← hlocal hr] at hz; obtain ⟨w, hw, rfl⟩ := hz
        exact ⟨w, ⟨hw, by simpa [dist_eq_norm] using hlt⟩, rfl⟩
    rw [← hcone, (isometry_add_left x).euclideanHausdorffMeasure_image]

/-- Compact `1`-rectifiable oriented horizontal segment $[a, b] \times \{y_0\} \subseteq
\mathbb{R}^2$ (`a < b`) equipped with constant unit tangent `sgn • e₁` (`|sgn| = 1`). -/
def horizontalSegmentShape (a b y₀ : ℝ) (hab : a < b) (sgn : ℝ) (hsgn : |sgn| = 1) :
    OrientedShape 2 .curve where
  carrier := (fun s ↦ horizontalSegmentPoint s y₀) '' Set.Icc a b
  isCompact := by
    rw [← Set.uIcc_of_le hab.le]
    exact isCompact_uIcc.image (isometry_horizontalSegmentPoint y₀).continuous
  countablyRectifiable := by
    rw [ShapeKind.dim_curve]
    exact ((IsCountableLipschitzImage.isometry_image_iff
      (isometry_horizontalSegmentPoint y₀)).mpr
      (isCountableLipschitzImage_one_univ_real.mono (subset_univ _))).countablyRectifiable
  measure_lt_top := by
    rw [ShapeKind.dim_curve,
      (isometry_horizontalSegmentPoint y₀).euclideanHausdorffMeasure_image,
      euclideanHausdorffMeasure_one_real, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  orient := fun _ ↦ sgn • EuclideanSpace.single 0 1
  aestronglyMeasurable_orient := aestronglyMeasurable_const
  ae_norm_orient := Eventually.of_forall fun _ _ ↦ norm_smul_e0_fin_two hsgn
  ae_isApproximateTangentPlaneAt := by
    rw [ShapeKind.dim_curve, ShapeKind.plane_curve]
    have hpt0 (t : ℝ) : (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2)))
        {horizontalSegmentPoint t y₀} = 0 := by
      rw [← Set.image_singleton (f := fun s ↦ horizontalSegmentPoint s y₀),
        (isometry_horizontalSegmentPoint y₀).euclideanHausdorffMeasure_image,
        euclideanHausdorffMeasure_one_real, measure_singleton]
    filter_upwards [compl_mem_ae_iff.mpr (hpt0 a), compl_mem_ae_iff.mpr (hpt0 b)]
      with x hxa hxb ⟨s, hsIcc, hxs⟩
    subst hxs
    exact isApproximateTangentPlaneAt_horizontalSegment_interior hsgn
      ⟨lt_of_le_of_ne hsIcc.1 fun h ↦ hxa (by simp [h]),
        lt_of_le_of_ne hsIcc.2 fun h ↦ hxb (by simp [h])⟩

@[simp]
theorem horizontalSegmentShape_carrier (a b y₀ : ℝ) (hab : a < b) (sgn : ℝ) (hsgn : |sgn| = 1) :
    (horizontalSegmentShape a b y₀ hab sgn hsgn).carrier =
      (fun s ↦ horizontalSegmentPoint s y₀) '' Set.Icc a b := by rfl

@[simp]
theorem horizontalSegmentShape_orient (a b y₀ : ℝ) (hab : a < b) (sgn : ℝ) (hsgn : |sgn| = 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (horizontalSegmentShape a b y₀ hab sgn hsgn).orient x =
      sgn • EuclideanSpace.single 0 1 := by rfl

@[simp]
theorem coe_orientSphere_horizontalSegmentShape (a b y₀ : ℝ) (hab : a < b) (sgn : ℝ)
    (hsgn : |sgn| = 1) (x : EuclideanSpace ℝ (Fin 2)) :
    ((horizontalSegmentShape a b y₀ hab sgn hsgn).orientSphere x :
        EuclideanSpace ℝ (Fin 2)) = sgn • EuclideanSpace.single 0 1 := by
  rw [OrientedShape.orientSphere_def, horizontalSegmentShape_orient,
    coe_toUnitSphere_of_norm_eq_one (norm_smul_e0_fin_two hsgn)]

/-- Exact `1`-dimensional Euclidean Hausdorff measure of `horizontalSegmentShape`:
$\mathcal{H}^1([a, b] \times \{y_0\}) = b - a$. -/
theorem measure_horizontalSegmentShape (a b y₀ : ℝ) (hab : a < b) (sgn : ℝ) (hsgn : |sgn| = 1) :
    μHE[1] (horizontalSegmentShape a b y₀ hab sgn hsgn).carrier = ENNReal.ofReal (b - a) := by
  rw [horizontalSegmentShape_carrier,
    (isometry_horizontalSegmentPoint y₀).euclideanHausdorffMeasure_image,
    euclideanHausdorffMeasure_one_real, Real.volume_Icc]

/-- Bochner integrability on `horizontalSegmentShape` reduces to interval integrability on
`a..b`. -/
theorem integrableOn_horizontalSegmentShape_iff {E : Type*} [NormedAddCommGroup E]
    (a b y₀ : ℝ) (hab : a < b) (sgn : ℝ) (hsgn : |sgn| = 1)
    (f : EuclideanSpace ℝ (Fin 2) → E) :
    IntegrableOn f (horizontalSegmentShape a b y₀ hab sgn hsgn).carrier μHE[1] ↔
      IntervalIntegrable (fun s ↦ f (horizontalSegmentPoint s y₀)) volume a b := by
  rw [IntegrableOn, horizontalSegmentShape_carrier, restrict_horizontalSegmentImage_eq_map,
    (isometry_horizontalSegmentPoint y₀).isClosedEmbedding.measurableEmbedding.integrable_map_iff,
    intervalIntegrable_iff_integrableOn_Icc_of_le hab.le]
  rfl

/-- Exact Bochner line-integral reduction on `horizontalSegmentShape`:
$\int_{[a, b] \times \{y_0\}} f(x) \, d\mathcal{H}^1(x) = \int_a^b f(s, y_0) \, ds$. -/
theorem setIntegral_horizontalSegmentShape {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b y₀ : ℝ) (hab : a < b) (sgn : ℝ) (hsgn : |sgn| = 1)
    (f : EuclideanSpace ℝ (Fin 2) → E) :
    (∫ x in (horizontalSegmentShape a b y₀ hab sgn hsgn).carrier, f x ∂μHE[1]) =
      ∫ s in a..b, f (horizontalSegmentPoint s y₀) := by
  rw [horizontalSegmentShape_carrier, restrict_horizontalSegmentImage_eq_map,
    (isometry_horizontalSegmentPoint y₀).isClosedEmbedding.measurableEmbedding.integral_map,
    intervalIntegral.integral_of_le hab.le, Measure.restrict_congr_set Ioc_ae_eq_Icc]

/-- Pointwise representer formula on `horizontalSegmentShape`. -/
theorem shapeRepresenter_horizontalSegmentShape
    (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [RKHS ℝ W (VarifoldPhaseSpace 2) ℝ]
    (k_e : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (k_t : UnitSphere 2 → UnitSphere 2 → ℝ)
    [IsVarifoldKernelPair 2 W k_e k_t]
    (a b y₀ : ℝ) (hab : a < b) (sgn : ℝ) (hsgn : |sgn| = 1)
    (p : VarifoldPhaseSpace 2) :
    shapeRepresenter W k_e k_t (horizontalSegmentShape a b y₀ hab sgn hsgn) p =
      ∫ s in a..b, k_e p.1 (horizontalSegmentPoint s y₀) *
        k_t p.2 (toUnitSphere (sgn • EuclideanSpace.single 0 1)) := by
  rw [shapeRepresenter_apply, ShapeKind.dim_curve, setIntegral_horizontalSegmentShape]
  simp only [OrientedShape.orientSphere_def, horizontalSegmentShape_orient]

instance instIsVarifoldKernelPairGaussianSphericalOne (d : ℕ) :
    IsVarifoldKernelPair d (GaussianSphericalRKHS d 1)
      (gaussianSpatialKernel d 1) (sphericalExpKernel d) :=
  isVarifoldKernelPair_gaussianSpherical one_pos

/-- **Opposite-orientation counterexample on genuine `OrientedShape` carriers**: on $[0, 1] \times
\{0\} \subseteq \mathbb{R}^2$ with the canonical Gaussian spatial kernel ($\sigma_W = 1$) and
oriented exponential spherical kernel $k_t(u, v) = e^{\langle u, v \rangle}$, reversing the unit
tangent orientation preserves the underlying carrier (`S_neg.carrier = S_pos.carrier`) and
satisfies $\Delta(S_{\mathrm{pos}}, S_{\mathrm{pos}}) = 0$, yet yields
$\Delta(S_{\mathrm{neg}}, S_{\mathrm{pos}}) > 0$. -/
theorem exists_subset_carrier_partialDissimilarity_pos :
    ∃ S_neg S_pos : OrientedShape 2 .curve,
      S_neg.carrier = S_pos.carrier ∧
      S_neg.carrier ⊆ S_pos.carrier ∧
      partialDissimilarity (GaussianSphericalRKHS 2 1)
        (gaussianSpatialKernel 2 1) (sphericalExpKernel 2) S_pos S_pos = 0 ∧
      0 < partialDissimilarity (GaussianSphericalRKHS 2 1)
        (gaussianSpatialKernel 2 1) (sphericalExpKernel 2) S_neg S_pos := by
  let S_pos := horizontalSegmentShape 0 1 0 zero_lt_one 1 (by norm_num)
  let S_neg := horizontalSegmentShape 0 1 0 zero_lt_one (-1) (by norm_num)
  let ω := shapeRepresenter (kind := .curve) (GaussianSphericalRKHS 2 1)
    (gaussianSpatialKernel 2 1) (sphericalExpKernel 2)
  refine ⟨S_neg, S_pos, rfl, Subset.rfl,
    partialDissimilarity_eq_zero_of_isSubshape _ _ _ (OrientedShape.IsSubshape.refl S_pos), ?_⟩
  let u_pos : UnitSphere 2 := toUnitSphere ((1 : ℝ) • EuclideanSpace.single 0 1)
  let u_neg : UnitSphere 2 := toUnitSphere ((-1 : ℝ) • EuclideanSpace.single 0 1)
  have hu_pos : (u_pos : EuclideanSpace ℝ (Fin 2)) = EuclideanSpace.single 0 1 := by
    simpa only [u_pos, one_smul] using
      coe_toUnitSphere_of_norm_eq_one (norm_smul_e0_fin_two (sgn := 1) (by norm_num))
  have hu_neg : (u_neg : EuclideanSpace ℝ (Fin 2)) = -EuclideanSpace.single 0 1 := by
    simpa only [u_neg, neg_one_smul] using
      coe_toUnitSphere_of_norm_eq_one (norm_smul_e0_fin_two (sgn := -1) (by norm_num))
  have hkt_same : sphericalExpKernel 2 u_neg u_neg = Real.exp 1 := by
    rw [sphericalExpKernel_apply, hu_neg, inner_neg_left, inner_neg_right, neg_neg]; simp
  have hkt_opp : sphericalExpKernel 2 u_neg u_pos = Real.exp (-1) := by
    rw [sphericalExpKernel_apply, hu_neg, hu_pos, inner_neg_left]; simp
  let c : ℝ := (Real.exp 1 - Real.exp (-1)) * Real.exp (-1)
  have hc_pos : 0 < c :=
    mul_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num))) (Real.exp_pos _)
  have hpt {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1) :
      c ^ 2 ≤ posSqThreshold (ω S_neg (horizontalSegmentPoint s₀ 0, u_neg) -
        ω S_pos (horizontalSegmentPoint s₀ 0, u_neg)) := by
    have hscale (a : ℝ) :
        (∫ s in (0 : ℝ)..1,
          Real.exp (-‖horizontalSegmentPoint s₀ 0 - horizontalSegmentPoint s 0‖ ^ 2) * a) =
          a * ∫ s in (0 : ℝ)..1, Real.exp (-(s₀ - s) ^ 2) := by
      have hcongr : (fun s : ℝ ↦
          Real.exp (-‖horizontalSegmentPoint s₀ 0 - horizontalSegmentPoint s 0‖ ^ 2) * a) =
          fun s : ℝ ↦ a * Real.exp (-(s₀ - s) ^ 2) := by
        ext s
        rw [norm_sq_horizontalSegmentPoint_sub, sub_self, zero_pow two_ne_zero, add_zero, mul_comm]
      rw [hcongr, intervalIntegral.integral_const_mul]
    have hdiff : ω S_neg (horizontalSegmentPoint s₀ 0, u_neg) -
          ω S_pos (horizontalSegmentPoint s₀ 0, u_neg) =
        (Real.exp 1 - Real.exp (-1)) * ∫ s in (0 : ℝ)..1, Real.exp (-(s₀ - s) ^ 2) := by
      dsimp only [ω, S_neg, S_pos]
      rw [shapeRepresenter_horizontalSegmentShape, shapeRepresenter_horizontalSegmentShape]
      simp only [u_neg, u_pos, hkt_same, hkt_opp, gaussianSpatialKernel_apply, one_pow, div_one]
      rw [hscale (Real.exp 1), hscale (Real.exp (-1))]; ring
    have hint_ge : Real.exp (-1) ≤ ∫ s in (0 : ℝ)..1, Real.exp (-(s₀ - s) ^ 2) := by
      have hmono := intervalIntegral.integral_mono_on (a := 0) (b := 1) zero_le_one
        ((continuous_const : Continuous fun _ : ℝ ↦ Real.exp (-1)).intervalIntegrable
          (μ := volume) 0 1)
        ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-(s₀ - s) ^ 2)).intervalIntegrable
          (μ := volume) 0 1)
        fun s hs ↦ Real.exp_le_exp.mpr (by nlinarith [hs.1, hs.2, hs₀.1, hs₀.2])
      simpa using hmono
    calc c ^ 2 = posSqThreshold c := (posSqThreshold_of_nonneg hc_pos.le).symm
      _ ≤ _ := monotone_posSqThreshold <| by
        rw [hdiff]
        exact mul_le_mul_of_nonneg_left hint_ge
          (sub_nonneg.mpr (Real.exp_le_exp.mpr (by norm_num)))
  have hInt_raw := integrableOn_partialDissimilarity (GaussianSphericalRKHS 2 1)
    (gaussianSpatialKernel 2 1) (sphericalExpKernel 2) S_neg S_pos
  rw [ShapeKind.dim_curve] at hInt_raw
  have hIntP := (integrableOn_horizontalSegmentShape_iff 0 1 0 zero_lt_one (-1)
    (by norm_num) _).mp hInt_raw
  rw [partialDissimilarity_def, ShapeKind.dim_curve,
    show S_neg.carrier =
      (horizontalSegmentShape 0 1 0 zero_lt_one (-1) (by norm_num)).carrier from rfl,
    setIntegral_horizontalSegmentShape]
  have hmono := intervalIntegral.integral_mono_on (a := 0) (b := 1) zero_le_one
    ((continuous_const : Continuous fun _ : ℝ ↦ c ^ 2).intervalIntegrable 0 1) hIntP
    fun s₀ hs₀ ↦ by
      simpa only [ω, S_neg, OrientedShape.orientSphere_def, horizontalSegmentShape_orient, u_neg]
        using hpt hs₀
  have hc_int : (∫ _ in (0 : ℝ)..1, c ^ 2) = c ^ 2 := by simp
  linarith [sq_pos_of_pos hc_pos]

/-! ### 3. Proposition 4: Shifted Segments, Radial Integrals, and Disjoint Zero Dissimilarity -/

/-- Source horizontal segment $S_\epsilon^\alpha = [-\alpha, \alpha] \times \{\epsilon\}$
(`0 < α`) oriented by $+e_1$, from Proposition 4 (`template.tex:283`). -/
def shiftedSegmentShape (α ε : ℝ) (hα : 0 < α) : OrientedShape 2 .curve :=
  horizontalSegmentShape (-α) α ε (by linarith) 1 (by simp)

/-- Unfolding equation for `shiftedSegmentShape`. -/
theorem shiftedSegmentShape_def (α ε : ℝ) (hα : 0 < α) :
    shiftedSegmentShape α ε hα =
      horizontalSegmentShape (-α) α ε (by linarith) 1 (by simp) := by rfl

/-- Target horizontal segment $T^\beta = [-\beta, \beta] \times \{0\}$ (`0 < β`) oriented by
$+e_1$, from Proposition 4 (`template.tex:283`). -/
def targetSegmentShape (β : ℝ) (hβ : 0 < β) : OrientedShape 2 .curve :=
  horizontalSegmentShape (-β) β 0 (by linarith) 1 (by simp)

/-- Unfolding equation for `targetSegmentShape`. -/
theorem targetSegmentShape_def (β : ℝ) (hβ : 0 < β) :
    targetSegmentShape β hβ =
      horizontalSegmentShape (-β) β 0 (by linarith) 1 (by simp) := by rfl

/-- Source radial line integral $I_\alpha(s_0) = \int_{-\alpha}^\alpha \rho((s - s_0)^2) \, ds$
from Proposition 4 (`template.tex:287`). -/
def sourceRadialIntegral (ρ : ℝ → ℝ) (α s₀ : ℝ) : ℝ :=
  ∫ s in -α..α, ρ ((s - s₀) ^ 2)

/-- Unfolding equation for `sourceRadialIntegral`. -/
theorem sourceRadialIntegral_def (ρ : ℝ → ℝ) (α s₀ : ℝ) :
    sourceRadialIntegral ρ α s₀ = ∫ s in -α..α, ρ ((s - s₀) ^ 2) := by rfl

/-- Target radial line integral
$I_\beta(s_0, \epsilon) = \int_{-\beta}^\beta \rho((s - s_0)^2 + \epsilon^2) \, ds$ from
Proposition 4 (`template.tex:287`). -/
def targetRadialIntegral (ρ : ℝ → ℝ) (β s₀ ε : ℝ) : ℝ :=
  ∫ s in -β..β, ρ ((s - s₀) ^ 2 + ε ^ 2)

/-- Unfolding equation for `targetRadialIntegral`. -/
theorem targetRadialIntegral_def (ρ : ℝ → ℝ) (β s₀ ε : ℝ) :
    targetRadialIntegral ρ β s₀ ε = ∫ s in -β..β, ρ ((s - s₀) ^ 2 + ε ^ 2) := by rfl

theorem sourceRadialIntegral_eq_targetRadialIntegral_zero (ρ : ℝ → ℝ) (α s₀ : ℝ) :
    sourceRadialIntegral ρ α s₀ = targetRadialIntegral ρ α s₀ 0 := by
  simp [sourceRadialIntegral_def, targetRadialIntegral_def]

private lemma intervalIntegrable_radial {ρ : ℝ → ℝ}
    (hρ_nn : ∀ r, 0 ≤ r → 0 ≤ ρ r) (hρ_anti : AntitoneOn ρ (Set.Ici 0))
    (s₀ c a b : ℝ) (hc : 0 ≤ c) :
    IntervalIntegrable (fun s ↦ ρ ((s - s₀) ^ 2 + c)) volume a b := by
  let g : ℝ → ℝ := fun r ↦ ρ (max 0 r)
  have hg_anti : Antitone g := fun r₁ r₂ hr ↦
    hρ_anti (le_max_left 0 r₁) (le_max_left 0 r₂) (max_le_max_left 0 hr)
  have hmeas : Measurable (fun s : ℝ ↦ ρ ((s - s₀) ^ 2 + c)) := by
    have heq : (fun s : ℝ ↦ ρ ((s - s₀) ^ 2 + c)) = fun s : ℝ ↦ g ((s - s₀) ^ 2 + c) := by
      ext s; dsimp [g]; rw [max_eq_right (add_nonneg (sq_nonneg _) hc)]
    rw [heq]; exact hg_anti.measurable.comp (by fun_prop)
  rw [intervalIntegrable_iff]
  have : IsFiniteMeasure (volume.restrict (Set.uIoc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
  refine Integrable.of_bound hmeas.aestronglyMeasurable (ρ 0) (Eventually.of_forall fun s ↦ ?_)
  have hr : 0 ≤ (s - s₀) ^ 2 + c := add_nonneg (sq_nonneg _) hc
  rw [Real.norm_of_nonneg (hρ_nn _ hr)]; exact hρ_anti (le_refl (0 : ℝ)) hr hr

private lemma targetRadialIntegral_neg (ρ : ℝ → ℝ) (β s₀ ε : ℝ) :
    targetRadialIntegral ρ β (-s₀) ε = targetRadialIntegral ρ β s₀ ε := by
  rw [targetRadialIntegral_def, targetRadialIntegral_def]
  have hcomp := intervalIntegral.integral_comp_neg
    (fun s ↦ ρ ((s - s₀) ^ 2 + ε ^ 2)) (a := -β) (b := β)
  rw [neg_neg] at hcomp; rw [← hcomp]
  congr 1; ext s; congr 1; ring

private lemma targetRadialIntegral_antitone_nonneg {ρ : ℝ → ℝ}
    (hρ_nn : ∀ r, 0 ≤ r → 0 ≤ ρ r) (hρ_anti : AntitoneOn ρ (Set.Ici 0))
    {β s₀ s₁ : ℝ} (ε : ℝ) (hs₀ : 0 ≤ s₀) (hs₀₁ : s₀ ≤ s₁) (hs₁β : s₁ ≤ β) :
    targetRadialIntegral ρ β s₁ ε ≤ targetRadialIntegral ρ β s₀ ε := by
  let f : ℝ → ℝ := fun u ↦ ρ (u ^ 2 + ε ^ 2)
  have hf_int (a b : ℝ) : IntervalIntegrable f volume a b := by
    simpa [f] using intervalIntegrable_radial hρ_nn hρ_anti 0 (ε ^ 2) a b (sq_nonneg ε)
  have hshift (z : ℝ) : targetRadialIntegral ρ β z ε = ∫ u in (-β - z)..(β - z), f u := by
    rw [targetRadialIntegral_def]
    exact intervalIntegral.integral_comp_sub_right f z (a := -β) (b := β)
  rw [hshift s₁, hshift s₀]
  have hsplit₀ := (intervalIntegral.integral_add_adjacent_intervals
    (hf_int (-β - s₀) (β - s₁)) (hf_int (β - s₁) (β - s₀))).symm
  have hsplit₁ := (intervalIntegral.integral_add_adjacent_intervals
    (hf_int (-β - s₁) (-β - s₀)) (hf_int (-β - s₀) (β - s₁))).symm
  rw [hsplit₀, hsplit₁]
  suffices htail : (∫ u in (-β - s₁)..(-β - s₀), f u) ≤ ∫ u in (β - s₁)..(β - s₀), f u by
    linarith
  have hright : (∫ u in (β - s₁)..(β - s₀), f u) =
      ∫ t in (0 : ℝ)..(s₁ - s₀), f (t + (β - s₁)) := by
    have h := (intervalIntegral.integral_comp_add_right f (β - s₁) (a := 0) (b := s₁ - s₀)).symm
    have ha : (0 : ℝ) + (β - s₁) = β - s₁ := zero_add _
    have hb : s₁ - s₀ + (β - s₁) = β - s₀ := by ring
    rwa [ha, hb] at h
  have hleft : (∫ u in (-β - s₁)..(-β - s₀), f u) =
      ∫ t in (0 : ℝ)..(s₁ - s₀), f (-β - s₀ - t) := by
    have h := (intervalIntegral.integral_comp_sub_left f (-β - s₀) (a := 0) (b := s₁ - s₀)).symm
    have ha : -β - s₀ - (s₁ - s₀) = -β - s₁ := by ring
    have hb : -β - s₀ - 0 = -β - s₀ := sub_zero _
    rwa [ha, hb] at h
  have hIntL : IntervalIntegrable (fun t ↦ f (-β - s₀ - t)) volume 0 (s₁ - s₀) :=
    (intervalIntegrable_radial hρ_nn hρ_anti (-β - s₀) (ε ^ 2) 0 (s₁ - s₀)
      (sq_nonneg ε)).congr fun t _ ↦ by dsimp [f]; congr 1; ring
  have hIntR : IntervalIntegrable (fun t ↦ f (t + (β - s₁))) volume 0 (s₁ - s₀) :=
    (intervalIntegrable_radial hρ_nn hρ_anti (s₁ - β) (ε ^ 2) 0 (s₁ - s₀)
      (sq_nonneg ε)).congr fun t _ ↦ by dsimp [f]; congr 1; ring
  rw [hleft, hright]
  refine intervalIntegral.integral_mono_on (a := 0) (b := s₁ - s₀) (sub_nonneg.mpr hs₀₁)
    hIntL hIntR fun t ht ↦ hρ_anti (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (add_nonneg (sq_nonneg _) (sq_nonneg _)) ?_
  have hsq : (-β - s₀ - t) ^ 2 - (t + (β - s₁)) ^ 2 =
      (s₀ + s₁) * (2 * β + s₀ - s₁ + 2 * t) := by ring
  have hprod : 0 ≤ (s₀ + s₁) * (2 * β + s₀ - s₁ + 2 * t) :=
    mul_nonneg (by linarith) (by linarith [ht.1])
  linarith

/-- **Equation (3) (`template.tex:290`)**: for $0 \le \alpha \le \beta$,
$s_0 \in [-\alpha, \alpha]$, and any $\epsilon \in \mathbb{R}$,
$I_\beta(\alpha, \epsilon) \le I_\beta(s_0, \epsilon) \le I_\beta(0, \epsilon)$. -/
theorem targetRadialIntegral_bounds {ρ : ℝ → ℝ}
    (hρ_nn : ∀ r, 0 ≤ r → 0 ≤ ρ r) (hρ_anti : AntitoneOn ρ (Set.Ici 0))
    {α β s₀ : ℝ} (ε : ℝ) (hαβ : α ≤ β) (hs₀ : s₀ ∈ Set.Icc (-α) α) :
    targetRadialIntegral ρ β α ε ≤ targetRadialIntegral ρ β s₀ ε ∧
      targetRadialIntegral ρ β s₀ ε ≤ targetRadialIntegral ρ β 0 ε := by
  have habs_α : |s₀| ≤ α := abs_le.mpr hs₀
  have hsymm : targetRadialIntegral ρ β |s₀| ε = targetRadialIntegral ρ β s₀ ε := by
    rcases le_total 0 s₀ with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_nonpos h0, targetRadialIntegral_neg]
  rw [← hsymm]
  exact ⟨targetRadialIntegral_antitone_nonneg hρ_nn hρ_anti ε (abs_nonneg s₀) habs_α hαβ,
    targetRadialIntegral_antitone_nonneg hρ_nn hρ_anti ε le_rfl (abs_nonneg s₀)
      (habs_α.trans hαβ)⟩

/-- **Equation (2) (`template.tex:289`)**: for $s_0 \in [-\alpha, \alpha]$,
$I_\alpha(\alpha) \le I_\alpha(s_0) \le I_\alpha(0)$. -/
theorem sourceRadialIntegral_bounds {ρ : ℝ → ℝ}
    (hρ_nn : ∀ r, 0 ≤ r → 0 ≤ ρ r) (hρ_anti : AntitoneOn ρ (Set.Ici 0))
    {α s₀ : ℝ} (hs₀ : s₀ ∈ Set.Icc (-α) α) :
    sourceRadialIntegral ρ α α ≤ sourceRadialIntegral ρ α s₀ ∧
      sourceRadialIntegral ρ α s₀ ≤ sourceRadialIntegral ρ α 0 := by
  simp only [sourceRadialIntegral_eq_targetRadialIntegral_zero]
  exact targetRadialIntegral_bounds hρ_nn hρ_anti 0 le_rfl hs₀

/-- Core radial-integral comparison for Proposition 4 (`template.tex:292–295`): for every
nonnegative antitone profile $\rho : [0, \infty) \to [0, \infty)$, there exist $\epsilon > 0$,
$\alpha > 0$, and $\beta > \alpha$ such that $I_\alpha(0) \le I_\beta(\alpha, \epsilon)$ and hence
$I_\alpha(s_0) \le I_\beta(s_0, \epsilon)$ for all $s_0 \in [-\alpha, \alpha]$. -/
theorem exists_shifted_segment_radial_ineq {ρ : ℝ → ℝ}
    (hρ_nn : ∀ r, 0 ≤ r → 0 ≤ ρ r) (hρ_anti : AntitoneOn ρ (Set.Ici 0)) :
    ∃ ε α β : ℝ, 0 < ε ∧ 0 < α ∧ α < β ∧
      sourceRadialIntegral ρ α 0 ≤ targetRadialIntegral ρ β α ε ∧
      ∀ s₀ ∈ Set.Icc (-α) α, sourceRadialIntegral ρ α s₀ ≤ targetRadialIntegral ρ β s₀ ε := by
  by_cases hzero : ∀ r > 0, ρ r = 0
  · have hsrc (z : ℝ) : sourceRadialIntegral ρ 1 z = 0 := by
      rw [sourceRadialIntegral_def, intervalIntegral.integral_of_le (by norm_num)]
      have hae : (fun s : ℝ ↦ ρ ((s - z) ^ 2)) =ᵐ[volume.restrict (Set.Ioc (-1) 1)]
          fun _ ↦ (0 : ℝ) := by
        refine ae_restrict_of_ae ?_
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton z)] with s hs
        exact hzero _ (sq_pos_of_ne_zero (sub_ne_zero.mpr hs))
      rw [integral_congr_ae hae, integral_zero]
    have htgt (z : ℝ) : targetRadialIntegral ρ 2 z 1 = 0 := by
      rw [targetRadialIntegral_def,
        show (fun s : ℝ ↦ ρ ((s - z) ^ 2 + 1 ^ 2)) = fun _ ↦ (0 : ℝ) from
          funext fun s ↦ hzero _ (by positivity)]
      simp
    exact ⟨1, 1, 2, one_pos, one_pos, one_lt_two, by rw [hsrc, htgt],
      fun s₀ _ ↦ by rw [hsrc, htgt]⟩
  · push Not at hzero
    obtain ⟨r₀, hr₀, hρr₀_ne⟩ := hzero
    have hρr₀ : 0 < ρ r₀ := lt_of_le_of_ne (hρ_nn r₀ hr₀.le) hρr₀_ne.symm
    let A : Set ℝ := ρ '' Set.Ioi 0
    have hA_bdd : BddAbove A := ⟨ρ 0, fun _ ⟨r, hr, h⟩ ↦ h ▸ hρ_anti le_rfl hr.le hr.le⟩
    let S : ℝ := sSup A
    have hS_pos : 0 < S := hρr₀.trans_le (le_csSup hA_bdd ⟨r₀, hr₀, rfl⟩)
    have hA_ne : A.Nonempty := ⟨ρ r₀, r₀, hr₀, rfl⟩
    obtain ⟨_, ⟨r₁, hr₁, rfl⟩, hr₁_gt⟩ :=
      exists_lt_of_lt_csSup hA_ne (show 2 / 3 * S < S by linarith)
    have hr₁_pos : 0 < r₁ := hr₁
    let α : ℝ := √r₁ / 3
    have hα : 0 < α := div_pos (Real.sqrt_pos.mpr hr₁_pos) (by norm_num)
    let ε : ℝ := α
    let β : ℝ := 3 * α
    have hαβ : α < β := by dsimp [β]; linarith
    have hsrc_le : sourceRadialIntegral ρ α 0 ≤ 2 * α * S := by
      rw [sourceRadialIntegral_def, intervalIntegral.integral_of_le (by linarith)]
      have hInt : IntegrableOn (fun s : ℝ ↦ ρ ((s - 0) ^ 2)) (Set.Ioc (-α) α) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
          (by simpa using intervalIntegrable_radial hρ_nn hρ_anti 0 0 (-α) α le_rfl)
      have hae : ∀ᵐ s ∂volume.restrict (Set.Ioc (-α) α), ρ ((s - 0) ^ 2) ≤ S := by
        refine ae_restrict_of_ae ?_
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with s hs
        simpa using le_csSup hA_bdd ⟨s ^ 2, sq_pos_of_ne_zero hs, rfl⟩
      have hmono := integral_mono_ae hInt (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hae
      have hconst : (∫ _ in Set.Ioc (-α) α, S) = 2 * α * S := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith)]; ring
      exact hmono.trans_eq hconst
    have htgt_ge : 4 * α * ρ r₁ ≤ targetRadialIntegral ρ β α ε := by
      let f : ℝ → ℝ := fun u ↦ ρ (u ^ 2 + ε ^ 2)
      have hf_int (a b : ℝ) : IntervalIntegrable f volume a b := by
        simpa [f] using intervalIntegrable_radial hρ_nn hρ_anti 0 (ε ^ 2) a b (sq_nonneg ε)
      have hshift : targetRadialIntegral ρ β α ε = ∫ u in (-4 * α)..(2 * α), f u := by
        rw [targetRadialIntegral_def]
        have h := intervalIntegral.integral_comp_sub_right f α (a := -β) (b := β)
        have ha : -β - α = -4 * α := by dsimp [β]; ring
        have hb : β - α = 2 * α := by dsimp [β]; ring
        rwa [ha, hb] at h
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals
        (hf_int (-4 * α) (-2 * α)) (hf_int (-2 * α) (2 * α))).symm
      have hleft_nn : 0 ≤ ∫ u in (-4 * α)..(-2 * α), f u :=
        intervalIntegral.integral_nonneg (by linarith) fun u _ ↦
          hρ_nn _ (add_nonneg (sq_nonneg _) (sq_nonneg _))
      have hmid_ge : 4 * α * ρ r₁ ≤ ∫ u in (-2 * α)..(2 * α), f u := by
        have hmono : (∫ _ in (-2 * α)..(2 * α), ρ r₁) ≤ ∫ u in (-2 * α)..(2 * α), f u := by
          refine intervalIntegral.integral_mono_on (a := -2 * α) (b := 2 * α) (by linarith)
            ((continuous_const : Continuous fun _ : ℝ ↦ ρ r₁).intervalIntegrable (-2 * α) (2 * α))
            (hf_int (-2 * α) (2 * α)) fun u hu ↦
              hρ_anti (add_nonneg (sq_nonneg _) (sq_nonneg _)) hr₁_pos.le ?_
          have hu_sq : u ^ 2 ≤ 4 * α ^ 2 := by nlinarith [hu.1, hu.2]
          have hα_sq : α ^ 2 = r₁ / 9 := by
            dsimp [α]; rw [div_pow, Real.sq_sqrt hr₁_pos.le]; norm_num
          dsimp [ε]; linarith
        have hconst : (∫ _ in (-2 * α)..(2 * α), ρ r₁) = 4 * α * ρ r₁ := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        linarith
      rw [hshift, hsplit]; linarith
    have hkey : sourceRadialIntegral ρ α 0 ≤ targetRadialIntegral ρ β α ε := by nlinarith
    exact ⟨ε, α, β, hα, hα, hαβ, hkey, fun s₀ hs₀ ↦
      ((sourceRadialIntegral_bounds hρ_nn hρ_anti hs₀).2.trans hkey).trans
        (targetRadialIntegral_bounds hρ_nn hρ_anti ε hαβ.le hs₀).1⟩

/-- **Proposition 4 (`template.tex:282–296`)**: for any admissible planar
varifold kernel pair `(k_e, k_t)` whose spatial kernel has the radial form
$k_e(x, x') = \rho(\|x - x'\|^2)$ with $\rho : [0, \infty) \to [0, \infty)$ antitone, there exist
$\epsilon > 0$, $\alpha > 0$, and $\beta > \alpha$ such that the shifted source segment
$S_\epsilon^\alpha = [-\alpha, \alpha] \times \{\epsilon\}$ and target segment
$T^\beta = [-\beta, \beta] \times \{0\}$ are disjoint ($S_\epsilon^\alpha \cap T^\beta = \emptyset$)
yet satisfy $\Delta(S_\epsilon^\alpha, T^\beta) = 0$. -/
theorem proposition_4_disjoint_zero_partialDissimilarity
    (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [RKHS ℝ W (VarifoldPhaseSpace 2) ℝ]
    (k_e : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (k_t : UnitSphere 2 → UnitSphere 2 → ℝ)
    [IsVarifoldKernelPair 2 W k_e k_t]
    {ρ : ℝ → ℝ}
    (hρ_nn : ∀ r, 0 ≤ r → 0 ≤ ρ r)
    (hρ_anti : AntitoneOn ρ (Set.Ici 0))
    (hk_e : ∀ x x' : EuclideanSpace ℝ (Fin 2), k_e x x' = ρ (‖x - x'‖ ^ 2)) :
    ∃ (ε α β : ℝ) (hα : 0 < α) (hβ : 0 < β),
      0 < ε ∧ α < β ∧
      (shiftedSegmentShape α ε hα).carrier ∩ (targetSegmentShape β hβ).carrier = ∅ ∧
      partialDissimilarity W k_e k_t
        (shiftedSegmentShape α ε hα) (targetSegmentShape β hβ) = 0 := by
  obtain ⟨ε, α, β, hε, hα, hαβ, _, hineq⟩ := exists_shifted_segment_radial_ineq hρ_nn hρ_anti
  have hβ : 0 < β := hα.trans hαβ
  refine ⟨ε, α, β, hα, hβ, hε, hαβ, ?_, ?_⟩
  · refine Set.eq_empty_of_forall_notMem fun p ⟨hpS, hpT⟩ ↦ ?_
    rw [shiftedSegmentShape_def, horizontalSegmentShape_carrier] at hpS
    rw [targetSegmentShape_def, horizontalSegmentShape_carrier] at hpT
    obtain ⟨s, _, hs_eq⟩ := hpS; obtain ⟨t, _, ht_eq⟩ := hpT
    have h1 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) (hs_eq.trans ht_eq.symm)
    simp only [horizontalSegmentPoint_apply_one] at h1
    exact hε.ne' h1
  · rw [partialDissimilarity_def]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x₀ hx₀ ↦ ?_
    rw [shiftedSegmentShape_def, horizontalSegmentShape_carrier] at hx₀
    obtain ⟨s₀, hs₀, rfl⟩ := hx₀
    let u₀ : UnitSphere 2 := toUnitSphere ((1 : ℝ) • EuclideanSpace.single 0 1)
    have huS : (shiftedSegmentShape α ε hα).orientSphere (horizontalSegmentPoint s₀ ε) = u₀ := by
      rw [shiftedSegmentShape_def, OrientedShape.orientSphere_def, horizontalSegmentShape_orient]
    rw [huS]
    have hωS : shapeRepresenter W k_e k_t (shiftedSegmentShape α ε hα)
          (horizontalSegmentPoint s₀ ε, u₀) = sourceRadialIntegral ρ α s₀ * k_t u₀ u₀ := by
      rw [shiftedSegmentShape_def, shapeRepresenter_horizontalSegmentShape,
        sourceRadialIntegral_def, ← intervalIntegral.integral_mul_const]
      congr 1; ext s
      rw [hk_e, norm_sq_horizontalSegmentPoint_sub, sub_self, zero_pow two_ne_zero, add_zero,
        show (s₀ - s) ^ 2 = (s - s₀) ^ 2 by ring]
    have hωT : shapeRepresenter W k_e k_t (targetSegmentShape β hβ)
          (horizontalSegmentPoint s₀ ε, u₀) = targetRadialIntegral ρ β s₀ ε * k_t u₀ u₀ := by
      rw [targetSegmentShape_def, shapeRepresenter_horizontalSegmentShape,
        targetRadialIntegral_def, ← intervalIntegral.integral_mul_const]
      congr 1; ext s
      rw [hk_e, norm_sq_horizontalSegmentPoint_sub, sub_zero,
        show (s₀ - s) ^ 2 = (s - s₀) ^ 2 by ring]
    rw [hωS, hωT]
    apply posSqThreshold_of_nonpos
    nlinarith [hineq s₀ hs₀,
      IsVarifoldKernelPair.nonneg_spherical (d := 2) (W := W) (k_e := k_e) (k_t := k_t) u₀ u₀]

/-- Concrete Gaussian–spherical instance for any positive spatial scale `σ : ℝ≥0` (`[NeZero σ]`). -/
instance instIsVarifoldKernelPairGaussianSphericalNNReal (d : ℕ) (σ : ℝ≥0) [NeZero σ] :
    IsVarifoldKernelPair d (GaussianSphericalRKHS d σ)
      (gaussianSpatialKernel d σ) (sphericalExpKernel d) :=
  isVarifoldKernelPair_gaussianSpherical (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (NeZero.ne σ)))

/-- Concrete specialization of Proposition 4 to `GaussianSphericalRKHS 2 σ` for any positive scale
`σ > 0`. -/
theorem exists_disjoint_gaussian_segments_partialDissimilarity_zero (σ : ℝ≥0) [NeZero σ] :
    ∃ (ε α β : ℝ) (hα : 0 < α) (hβ : 0 < β),
      0 < ε ∧ α < β ∧
      (shiftedSegmentShape α ε hα).carrier ∩ (targetSegmentShape β hβ).carrier = ∅ ∧
      partialDissimilarity (GaussianSphericalRKHS 2 σ)
        (gaussianSpatialKernel 2 σ) (sphericalExpKernel 2)
        (shiftedSegmentShape α ε hα) (targetSegmentShape β hβ) = 0 := by
  refine proposition_4_disjoint_zero_partialDissimilarity
    (GaussianSphericalRKHS 2 σ) (gaussianSpatialKernel 2 σ) (sphericalExpKernel 2)
    (ρ := fun r ↦ Real.exp (-r / (σ : ℝ) ^ 2))
    (fun r _ ↦ (Real.exp_pos _).le) ?_ (fun x x' ↦ gaussianSpatialKernel_apply 2 σ x x')
  intro r₁ _ r₂ _ hr
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hr) (sq_nonneg (σ : ℝ)))

end
end Papers.arxiv_2103_12441
