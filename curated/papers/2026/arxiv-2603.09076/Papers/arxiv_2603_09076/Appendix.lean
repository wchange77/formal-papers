module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bowen Yi, Leyan Fang, Romeo Ortega, "On the
   solvability of parameter estimation-based observers for nonlinear systems",
   arXiv:2603.09076 (v2), https://arxiv.org/abs/2603.09076. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_09076.Defs
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Order.Compact
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-!
# Appendix Lemmata: Embedding Stability, Identifiability Monotonicity, and Variational Flows

Formalization of the Appendix of `arXiv:2603.09076` (v2):

- `IsHomotopyStable`, `IsSmoothHomotopyStable`, `IsCompactInjectiveImmersion`: stability under
  continuous or `C^n` homotopies (Appendix Definition) and compact Euclidean injective immersions.
- `injectiveImmersion_homotopy_stable_compact`, `isCompactInjectiveImmersion_homotopy_stable`,
  `embedding_homotopy_stable_of_one_le`, `embedding_homotopy_stable`,
  `isSmoothHomotopyStable_isSmoothEmbedding`: stability of injective immersions on compact
  Euclidean sets and of `C^n` (`1 ≤ n`, in particular `C¹`) smooth embeddings of compact
  boundaryless manifolds (Appendix Lemma 1, `lem:embedding`, Guillemin–Pollack p. 35).
- `IsLocallyIdentifiableAt.mono_interval`, `IsLocallyIdentifiableOnAt.mono_interval`,
  `IsGloballyIdentifiableAt.mono_interval`, `IsGloballyIdentifiableOnAt.mono_interval`:
  monotonicity of local and global parameter identifiability in the time interval (Appendix
  Lemma 2, `lem:id_interval`).
- `IsVariationalSolutionOn`, `IsVariationalSolutionOn.unique`,
  `fderiv_flow_isVariationalSolutionOn`, `variational_solutionOn_eqOn_fderiv_flow`,
  `variational_solutionOn_apply_eq_fderiv_flow` (and `Set.univ` specializations
  `IsVariationalSolution`, `IsVariationalSolution.unique`, `fderiv_flow_isVariationalSolution`,
  `variational_solution_eq_fderiv_flow`, `variational_solution_apply_eq_fderiv_flow`):
  characterization of solutions to the variational ODE Eq. (18) as `(∂X/∂x)(x, t; s) δx` along
  local and complete `C¹` flows (Appendix Lemma 3, `lem:3`, Eqs. (38)–(39)).

## Source correspondence

Corresponds to Section 4.3 (Eq. (18)) and Appendix B (`lem:embedding`, `lem:id_interval`,
`lem:3`, Eqs. (38)–(39)) of `arXiv:2603.09076` (v2).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_09076

open Set Filter Topology
open scoped Manifold ContDiff

section HomotopyStability

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A property `P` of maps `X → Y` is stable under continuous homotopy at `f₀` if for every
continuous homotopy `H : ℝ × X → Y` with `H (0, ·) = f₀`, there exists `ε > 0` such that
`P (fun x ↦ H (t, x))` holds for all `t` with `|t| < ε` (in particular, for `0 < t < ε`). -/
def IsHomotopyStable (P : (X → Y) → Prop) (f₀ : X → Y) : Prop :=
  ∀ H : ℝ × X → Y, Continuous H → (∀ x, H (0, x) = f₀ x) →
    ∃ ε > (0 : ℝ), ∀ t : ℝ, |t| < ε → P (fun x ↦ H (t, x))

theorem isHomotopyStable_def (P : (X → Y) → Prop) (f₀ : X → Y) :
    IsHomotopyStable P f₀ =
      (∀ H : ℝ × X → Y, Continuous H → (∀ x, H (0, x) = f₀ x) →
        ∃ ε > (0 : ℝ), ∀ t : ℝ, |t| < ε → P (fun x ↦ H (t, x))) := by rfl

@[simp]
theorem isHomotopyStable_iff {P : (X → Y) → Prop} {f₀ : X → Y} :
    IsHomotopyStable P f₀ ↔
      ∀ H : ℝ × X → Y, Continuous H → (∀ x, H (0, x) = f₀ x) →
        ∃ ε > (0 : ℝ), ∀ t : ℝ, |t| < ε → P (fun x ↦ H (t, x)) := by rfl

/-- Two-sided stability `|t| < ε` implies one-sided stability `0 < t < ε` (Appendix Definition). -/
theorem IsHomotopyStable.eventually_pos {P : (X → Y) → Prop} {f₀ : X → Y}
    (h : IsHomotopyStable P f₀) {H : ℝ × X → Y} (hH : Continuous H) (h0 : ∀ x, H (0, x) = f₀ x) :
    ∃ ε > (0 : ℝ), ∀ t : ℝ, 0 < t → t < ε → P (fun x ↦ H (t, x)) := by
  obtain ⟨ε, hε, hP⟩ := h H hH h0
  exact ⟨ε, hε, fun t ht0 htε ↦ hP t (by rw [abs_of_pos ht0]; exact htε)⟩

section Smooth

variable {E E' H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H] [TopologicalSpace H']
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]

/-- A property `P` of manifold maps `M → N` is stable under `C^n` smooth homotopy at `f₀` if for
every `C^n` homotopy `F : ℝ × M → N` with `F (0, ·) = f₀`, there exists `ε > 0` such that
`P (fun x ↦ F (t, x))` holds for all `t` with `|t| < ε`. -/
def IsSmoothHomotopyStable (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    (n : ℕ∞ω) (P : (M → N) → Prop) (f₀ : M → N) : Prop :=
  ∀ F : ℝ × M → N, ContMDiff (𝓘(ℝ, ℝ).prod I) J n F → (∀ x, F (0, x) = f₀ x) →
    ∃ ε > (0 : ℝ), ∀ t : ℝ, |t| < ε → P (fun x ↦ F (t, x))

theorem isSmoothHomotopyStable_def (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    (n : ℕ∞ω) (P : (M → N) → Prop) (f₀ : M → N) :
    IsSmoothHomotopyStable I J n P f₀ =
      (∀ F : ℝ × M → N, ContMDiff (𝓘(ℝ, ℝ).prod I) J n F → (∀ x, F (0, x) = f₀ x) →
        ∃ ε > (0 : ℝ), ∀ t : ℝ, |t| < ε → P (fun x ↦ F (t, x))) := by rfl

@[simp]
theorem isSmoothHomotopyStable_iff {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {n : ℕ∞ω} {P : (M → N) → Prop} {f₀ : M → N} :
    IsSmoothHomotopyStable I J n P f₀ ↔
      ∀ F : ℝ × M → N, ContMDiff (𝓘(ℝ, ℝ).prod I) J n F → (∀ x, F (0, x) = f₀ x) →
        ∃ ε > (0 : ℝ), ∀ t : ℝ, |t| < ε → P (fun x ↦ F (t, x)) := by rfl

/-- Two-sided `C^n` homotopy stability implies the one-sided `0 < t < ε` property. -/
theorem IsSmoothHomotopyStable.eventually_pos {I : ModelWithCorners ℝ E H}
    {J : ModelWithCorners ℝ E' H'} {n : ℕ∞ω} {P : (M → N) → Prop} {f₀ : M → N}
    (h : IsSmoothHomotopyStable I J n P f₀)
    {F : ℝ × M → N} (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) J n F) (h0 : ∀ x, F (0, x) = f₀ x) :
    ∃ ε > (0 : ℝ), ∀ t : ℝ, 0 < t → t < ε → P (fun x ↦ F (t, x)) := by
  obtain ⟨ε, hε, hP⟩ := h F hF h0
  exact ⟨ε, hε, fun t ht0 htε ↦ hP t (by rw [abs_of_pos ht0]; exact htε)⟩

end Smooth

end HomotopyStability

section Lemma1

section Euclidean

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A map `g : E → F` is an injective immersion on a set `K ⊆ E` if it is injective on `K` and
its Fréchet derivative `fderiv ℝ g x` is injective at every `x ∈ K`. -/
def IsCompactInjectiveImmersion (K : Set E) (g : E → F) : Prop :=
  Set.InjOn g K ∧ ∀ x ∈ K, Function.Injective (fderiv ℝ g x)

theorem isCompactInjectiveImmersion_def (K : Set E) (g : E → F) :
    IsCompactInjectiveImmersion K g =
      (Set.InjOn g K ∧ ∀ x ∈ K, Function.Injective (fderiv ℝ g x)) := by rfl

@[simp]
theorem isCompactInjectiveImmersion_iff {K : Set E} {g : E → F} :
    IsCompactInjectiveImmersion K g ↔
      Set.InjOn g K ∧ ∀ x ∈ K, Function.Injective (fderiv ℝ g x) := by rfl

/-- Spatial Fréchet derivative of a jointly `C¹` map `H : E → ℝ → F` as the first-factor
restriction of its total Fréchet derivative. -/
private lemma fderiv_slice_eq {H : E → ℝ → F}
    (hH : ContDiff ℝ 1 (fun p : E × ℝ ↦ H p.1 p.2)) (x : E) (t : ℝ) :
    fderiv ℝ (fun y ↦ H y t) x =
      (fderiv ℝ (fun p : E × ℝ ↦ H p.1 p.2) (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ) :=
  (HasFDerivAt.comp (g := fun p : E × ℝ ↦ H p.1 p.2) (f := fun y : E ↦ (y, t)) x
    (hH.differentiable one_ne_zero (x, t)).hasFDerivAt
    ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))).fderiv

/-- An injective continuous linear map on a finite-dimensional real normed space is bounded below
by a positive multiple of the norm. -/
private lemma exists_pos_mul_norm_le_of_injective [FiniteDimensional ℝ E]
    {L : E →L[ℝ] F} (hL : Function.Injective L) :
    ∃ c > (0 : ℝ), ∀ v : E, c * ‖v‖ ≤ ‖L v‖ := by
  by_cases hne : (Metric.sphere (0 : E) 1).Nonempty
  · obtain ⟨v₀, hv₀_mem, hv₀_min⟩ :=
      (isCompact_sphere (0 : E) 1).exists_isMinOn hne L.continuous.norm.continuousOn
    have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by simp [h0] at hv₀_mem
    have hc_pos : 0 < ‖L v₀‖ := norm_pos_iff.2 fun h0 ↦ hv₀_ne (hL (h0.trans (map_zero L).symm))
    refine ⟨‖L v₀‖, hc_pos, fun v ↦ ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · have hp : 0 < ‖v‖ := norm_pos_iff.2 hv
      have hle : ‖L v₀‖ ≤ ‖L (‖v‖⁻¹ • v)‖ :=
        hv₀_min (by simp [norm_smul, inv_mul_cancel₀ hp.ne'])
      simp only [map_smul, norm_smul, norm_inv, norm_norm] at hle
      calc ‖L v₀‖ * ‖v‖ ≤ (‖v‖⁻¹ * ‖L v‖) * ‖v‖ := mul_le_mul_of_nonneg_right hle hp.le
        _ = ‖L v‖ := by rw [mul_comm (‖v‖⁻¹), mul_assoc, inv_mul_cancel₀ hp.ne', mul_one]
  · refine ⟨1, zero_lt_one, fun v ↦ ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · exfalso
      have hp : 0 < ‖v‖ := norm_pos_iff.2 hv
      exact hne ⟨‖v‖⁻¹ • v, by simp [norm_smul, inv_mul_cancel₀ hp.ne']⟩

/-- **Appendix Lemma 1 (Euclidean compact form)**: If `H : E → ℝ → F` is jointly `C¹`, `K ⊆ E` is
compact, and `x ↦ H x t₀` is an injective immersion on `K`, then there exists `ε > 0` such that
`x ↦ H x t` remains an injective immersion on `K` for every `t` with `|t - t₀| < ε`. -/
theorem injectiveImmersion_homotopy_stable_compact [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsCompact K) {H : E → ℝ → F}
    (hH : ContDiff ℝ 1 (fun p : E × ℝ ↦ H p.1 p.2)) {t₀ : ℝ}
    (hinj : Set.InjOn (fun x ↦ H x t₀) K)
    (himm : ∀ x ∈ K, Function.Injective (fderiv ℝ (fun y ↦ H y t₀) x)) :
    ∃ ε > (0 : ℝ), ∀ t : ℝ, |t - t₀| < ε →
      Set.InjOn (fun x ↦ H x t) K ∧ ∀ x ∈ K, Function.Injective (fderiv ℝ (fun y ↦ H y t) x) := by
  let Φ : E × ℝ → F := fun p ↦ H p.1 p.2
  have hev_imm : ∀ᶠ t : ℝ in 𝓝 t₀, ∀ p ∈ K ×ˢ Metric.sphere (0 : E) 1,
      0 < ‖fderiv ℝ Φ (p.1, t) (p.2, (0 : ℝ))‖ := by
    refine (hK.prod (isCompact_sphere (0 : E) 1)).eventually_forall_of_forall_eventually ?_
    intro ⟨x, v⟩ ⟨hx, hv⟩
    have hcont : Continuous (fun z : ℝ × (E × E) ↦ ‖fderiv ℝ Φ (z.2.1, z.1) (z.2.2, (0 : ℝ))‖) :=
      (((hH.continuous_fderiv one_ne_zero).comp
        ((continuous_fst.comp continuous_snd).prodMk continuous_fst)).clm_apply
        ((continuous_snd.comp continuous_snd).prodMk continuous_const)).norm
    have hpos : 0 < ‖fderiv ℝ Φ (x, t₀) (v, (0 : ℝ))‖ := by
      have hne : fderiv ℝ (fun y ↦ H y t₀) x v ≠ 0 := fun h0 ↦
        (show v ≠ 0 from fun h ↦ by simp [h] at hv) (himm x hx (h0.trans (map_zero _).symm))
      rw [fderiv_slice_eq hH x t₀] at hne
      exact norm_pos_iff.2 hne
    exact hcont.continuousAt.eventually (isOpen_Ioi.mem_nhds hpos)
  have hev_inj : ∀ᶠ t : ℝ in 𝓝 t₀, ∀ p ∈ K ×ˢ K, H p.1 t = H p.2 t → p.1 = p.2 := by
    refine (hK.prod hK).eventually_forall_of_forall_eventually ?_
    intro ⟨x, y⟩ ⟨hx, hy⟩
    by_cases hxy : x = y
    · subst hxy
      obtain ⟨c, hc_pos, hc⟩ := exists_pos_mul_norm_le_of_injective (himm x hx)
      have hbound := (hH.hasStrictFDerivAt (x := (x, t₀)) one_ne_zero).isLittleO.bound
        (half_pos hc_pos)
      have hpair : Continuous (fun z : ℝ × (E × E) ↦ ((z.2.1, z.1), (z.2.2, z.1))) :=
        ((continuous_fst.comp continuous_snd).prodMk continuous_fst).prodMk
          ((continuous_snd.comp continuous_snd).prodMk continuous_fst)
      filter_upwards [hpair.continuousAt (x := (t₀, (x, x))) |>.eventually hbound] with z hz heq
      have hsub : (z.2.1, z.1) - (z.2.2, z.1) = (z.2.1 - z.2.2, (0 : ℝ)) := by ext <;> simp
      have hnorm : ‖(z.2.1, z.1) - (z.2.2, z.1)‖ = ‖z.2.1 - z.2.2‖ := by
        rw [hsub, Prod.norm_def]; simp
      have hdiff_eq : fderiv ℝ Φ (x, t₀) ((z.2.1, z.1) - (z.2.2, z.1)) =
          fderiv ℝ (fun u ↦ H u t₀) x (z.2.1 - z.2.2) := by
        rw [hsub, fderiv_slice_eq hH x t₀]; rfl
      rw [sub_eq_zero.2 heq, zero_sub, norm_neg, hdiff_eq, hnorm] at hz
      have hle := le_trans (hc (z.2.1 - z.2.2)) hz
      exact sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg (z.2.1 - z.2.2)]))
    · have hc1 : Continuous (fun z : ℝ × (E × E) ↦ H z.2.1 z.1) :=
        hH.continuous.comp ((continuous_fst.comp continuous_snd).prodMk continuous_fst)
      have hc2 : Continuous (fun z : ℝ × (E × E) ↦ H z.2.2 z.1) :=
        hH.continuous.comp ((continuous_snd.comp continuous_snd).prodMk continuous_fst)
      filter_upwards [(isOpen_ne_fun hc1 hc2).mem_nhds (fun heq ↦ hxy (hinj hx hy heq))]
        with z hne' heq
      exact absurd heq hne'
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hev_inj.and hev_imm)
  refine ⟨ε, hε, fun t ht ↦ ?_⟩
  obtain ⟨ht_inj, ht_imm⟩ := hball (by simpa [Real.dist_eq] using ht)
  refine ⟨fun x hx y hy hxy ↦ ht_inj (x, y) ⟨hx, hy⟩ hxy, fun x hx ↦ ?_⟩
  refine (injective_iff_map_eq_zero (fderiv ℝ (fun y ↦ H y t) x)).2 fun w hw ↦ ?_
  by_contra hw_ne
  have hp : 0 < ‖w‖ := norm_pos_iff.2 hw_ne
  have hpos := ht_imm (x, ‖w‖⁻¹ • w) ⟨hx, by simp [norm_smul, inv_mul_cancel₀ hp.ne']⟩
  have hzero : fderiv ℝ Φ (x, t) (‖w‖⁻¹ • w, (0 : ℝ)) = 0 := by
    have h1 : fderiv ℝ (fun y ↦ H y t) x (‖w‖⁻¹ • w) = 0 := by rw [map_smul, hw, smul_zero]
    rwa [fderiv_slice_eq hH x t] at h1
  rw [hzero, norm_zero] at hpos
  exact lt_irrefl _ hpos

/-- Compact Euclidean injective immersions are stable under `C¹` homotopies. -/
theorem isCompactInjectiveImmersion_homotopy_stable [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsCompact K) {H : E → ℝ → F}
    (hH : ContDiff ℝ 1 (fun p : E × ℝ ↦ H p.1 p.2)) {t₀ : ℝ}
    (h0 : IsCompactInjectiveImmersion K (fun x ↦ H x t₀)) :
    ∃ ε > (0 : ℝ), ∀ t : ℝ, |t - t₀| < ε → IsCompactInjectiveImmersion K (fun x ↦ H x t) := by
  rw [isCompactInjectiveImmersion_iff] at h0
  obtain ⟨ε, hε, hst⟩ := injectiveImmersion_homotopy_stable_compact hK hH h0.1 h0.2
  exact ⟨ε, hε, fun t ht ↦ (isCompactInjectiveImmersion_iff).2 (hst t ht)⟩

end Euclidean

section Manifold

variable {E E' H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N]

/-- Any immersion at a point `x` is injective on the source of its normal-form domain chart. -/
private lemma isImmersionAt_injOn_domChart_source {n : ℕ∞ω} {f : M → N} {x : M}
    (h : Manifold.IsImmersionAt I J n f x) :
    Set.InjOn f h.domChart.source := by
  intro p₁ hp₁ p₂ hp₂ heq
  have hp₁' : p₁ ∈ (h.domChart.extend I).source := by
    simpa [OpenPartialHomeomorph.extend_source] using hp₁
  have hp₂' : p₂ ∈ (h.domChart.extend I).source := by
    simpa [OpenPartialHomeomorph.extend_source] using hp₂
  have h₁ := h.writtenInCharts ((h.domChart.extend I).map_source hp₁')
  have h₂ := h.writtenInCharts ((h.domChart.extend I).map_source hp₂')
  simp only [Function.comp_apply, (h.domChart.extend I).left_inv hp₁',
    (h.domChart.extend I).left_inv hp₂'] at h₁ h₂
  have heq_equiv : h.equiv ((h.domChart.extend I) p₁, 0) = h.equiv ((h.domChart.extend I) p₂, 0) :=
    h₁.symm.trans ((congrArg (h.codChart.extend J) heq).trans h₂)
  exact (h.domChart.extend I).injOn hp₁' hp₂' (Prod.mk.inj (h.equiv.injective heq_equiv)).1

variable [FiniteDimensional ℝ E'] [I.Boundaryless] [J.Boundaryless] [CompactSpace M] [T2Space N]

/-- **Appendix Lemma 1 (Manifold form, Guillemin–Pollack p. 35, general `C^n`, `1 ≤ n`)**:
If `F : ℝ × M → N` is a `C^n` homotopy between boundaryless manifolds with `M` compact and `N`
Hausdorff and finite-dimensional, and `F (0, ·)` is a `C^n` smooth embedding, then there exists
`ε > 0` such that `F (t, ·)` is a `C^n` smooth embedding for all `|t| < ε`. -/
theorem embedding_homotopy_stable_of_one_le {n : ℕ∞ω} (hn : 1 ≤ n)
    [IsManifold I n M] [IsManifold J n N]
    {F : ℝ × M → N} (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) J n F)
    (h0 : Manifold.IsSmoothEmbedding I J n (fun x ↦ F (0, x))) :
    ∃ ε > (0 : ℝ), ∀ t : ℝ, |t| < ε → Manifold.IsSmoothEmbedding I J n (fun x ↦ F (t, x)) := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  let G : ℝ × M → ℝ × N := fun q ↦ (q.1, F q)
  have hG_imm0 : ∀ x : M,
      Manifold.IsImmersionAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod J) n G (0, x) := fun x ↦
    hF.isImmersionAt_fst_prod hn (h0.isImmersion.isDiffImmersionAt hn0 x)
  have hev_imm : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ x ∈ (univ : Set M),
      Manifold.IsImmersionAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod J) n G (t, x) :=
    isCompact_univ.eventually_forall_of_forall_eventually fun x _ ↦
      (IsOpen.isImmersionAt (I := 𝓘(ℝ, ℝ).prod I) (J := 𝓘(ℝ, ℝ).prod J) (n := n)
        (f := G)).mem_nhds (hG_imm0 x)
  have hev_inj : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ p ∈ (univ : Set (M × M)),
      F (t, p.1) = F (t, p.2) → p.1 = p.2 := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun ⟨x, y⟩ _ ↦ ?_
    by_cases hxy : x = y
    · subst hxy
      have himm := hG_imm0 x
      have hnhds := himm.domChart.open_source.mem_nhds himm.mem_domChart_source
      have h1 := (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt
        (x := (0, (x, x))) |>.eventually hnhds
      have h2 := (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousAt
        (x := (0, (x, x))) |>.eventually hnhds
      filter_upwards [h1, h2] with z hz1 hz2 hFeq
      exact (Prod.mk.inj (isImmersionAt_injOn_domChart_source himm hz1 hz2
        (Prod.ext rfl hFeq))).2
    · have hne : F (0, x) ≠ F (0, y) := fun heq ↦ hxy (h0.isEmbedding.injective heq)
      have hc1 : Continuous (fun z : ℝ × (M × M) ↦ F (z.1, z.2.1)) :=
        hF.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
      have hc2 : Continuous (fun z : ℝ × (M × M) ↦ F (z.1, z.2.2)) :=
        hF.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
      filter_upwards [(isOpen_ne_fun hc1 hc2).mem_nhds hne] with z hne' heq
      exact absurd heq hne'
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hev_imm.and hev_inj)
  refine ⟨ε, hε, fun t ht ↦ ?_⟩
  obtain ⟨ht_imm, ht_inj⟩ := hball (by simpa [Real.dist_eq] using ht)
  have hslice_cd : ContMDiff I J n (fun x ↦ F (t, x)) :=
    hF.comp (contMDiff_const.prodMk contMDiff_id)
  have hslice_imm : Manifold.IsImmersion I J n (fun x ↦ F (t, x)) := by
    refine hslice_cd.isImmersion_of_injective_mfderiv hn fun x ↦ ?_
    have hG_left := isDiffImmersionAt_iff.mp ((ht_imm x (mem_univ x)).isDiffImmersionAt hn0)
    exact (((hF (t, x)).mdifferentiableAt hn0).hasLeftInverse_mfderiv_fst_prod_iff.mp
      hG_left).injective
  exact hslice_imm.isSmoothEmbedding_of_isProperMap
    (fun x y hxy ↦ ht_inj (x, y) (mem_univ (x, y)) hxy) hslice_cd.continuous.isProperMap

/-- **Appendix Lemma 1 (`lem:embedding`, Guillemin–Pollack p. 35)**:
`C¹` smooth embeddings of a compact boundaryless manifold `M` into a Hausdorff finite-dimensional
boundaryless manifold `N` are stable under `C¹` smooth homotopies. -/
theorem embedding_homotopy_stable [IsManifold I 1 M] [IsManifold J 1 N]
    {F : ℝ × M → N} (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) J 1 F)
    (h0 : Manifold.IsSmoothEmbedding I J 1 (fun x ↦ F (0, x))) :
    ∃ ε > (0 : ℝ), ∀ t : ℝ, |t| < ε → Manifold.IsSmoothEmbedding I J 1 (fun x ↦ F (t, x)) :=
  embedding_homotopy_stable_of_one_le le_rfl hF h0

/-- Reformulation of Appendix Lemma 1 (`lem:embedding`) directly via `IsSmoothHomotopyStable`. -/
theorem isSmoothHomotopyStable_isSmoothEmbedding {n : ℕ∞ω} (hn : 1 ≤ n)
    [IsManifold I n M] [IsManifold J n N]
    {f₀ : M → N} (hf₀ : Manifold.IsSmoothEmbedding I J n f₀) :
    IsSmoothHomotopyStable I J n (Manifold.IsSmoothEmbedding I J n) f₀ := by
  rw [isSmoothHomotopyStable_iff]
  intro F hF h0
  have h0_emb : Manifold.IsSmoothEmbedding I J n (fun x ↦ F (0, x)) := by
    have heq : (fun x ↦ F (0, x)) = f₀ := funext h0
    rwa [heq]
  exact embedding_homotopy_stable_of_one_le hn hF h0_emb

end Manifold

end Lemma1

section Lemma2

variable {G F : Type*} {Φ : G → ℝ → F} {θ₁ : G}

/-- Contrapositive characterization of global identifiability (used in the proof of Lemma 2):
distinct parameters are separated at some instant `t' ∈ I`. -/
theorem isGloballyIdentifiableAt_iff_exists_ne {I : Set ℝ} :
    IsGloballyIdentifiableAt Φ θ₁ I ↔ ∀ θ : G, θ ≠ θ₁ → ∃ t' ∈ I, Φ θ t' ≠ Φ θ₁ t' := by
  rw [isGloballyIdentifiableAt_iff]
  exact forall_congr' fun θ ↦ not_imp_not.symm.trans (by simp [eq_comm])

/-- Contrapositive characterization of global identifiability restricted to a subset `S`. -/
theorem isGloballyIdentifiableOnAt_iff_exists_ne {S : Set G} {I : Set ℝ} :
    IsGloballyIdentifiableOnAt Φ S θ₁ I ↔ ∀ θ ∈ S, θ ≠ θ₁ → ∃ t' ∈ I, Φ θ t' ≠ Φ θ₁ t' := by
  rw [isGloballyIdentifiableOnAt_iff]
  exact forall_congr' fun θ ↦ imp_congr_right fun _ ↦ not_imp_not.symm.trans (by simp [eq_comm])

/-- Contrapositive characterization of local identifiability. -/
theorem isLocallyIdentifiableAt_iff_exists_ne [PseudoMetricSpace G] {I : Set ℝ} :
    IsLocallyIdentifiableAt Φ θ₁ I ↔
      ∃ δ > (0 : ℝ), ∀ θ ∈ Metric.ball θ₁ δ, θ ≠ θ₁ → ∃ t' ∈ I, Φ θ t' ≠ Φ θ₁ t' := by
  rw [isLocallyIdentifiableAt_iff]
  exact exists_congr fun δ ↦ and_congr_right fun _ ↦
    forall_congr' fun θ ↦ imp_congr_right fun _ ↦ not_imp_not.symm.trans (by simp [eq_comm])

/-- Contrapositive characterization of local identifiability restricted to a subset `S`. -/
theorem isLocallyIdentifiableOnAt_iff_exists_ne [PseudoMetricSpace G] {S : Set G} {I : Set ℝ} :
    IsLocallyIdentifiableOnAt Φ S θ₁ I ↔
      ∃ δ > (0 : ℝ), ∀ θ ∈ Metric.ball θ₁ δ ∩ S, θ ≠ θ₁ → ∃ t' ∈ I, Φ θ t' ≠ Φ θ₁ t' := by
  rw [isLocallyIdentifiableOnAt_iff]
  exact exists_congr fun δ ↦ and_congr_right fun _ ↦
    forall_congr' fun θ ↦ imp_congr_right fun _ ↦ not_imp_not.symm.trans (by simp [eq_comm])

/-- **Appendix Lemma 2 (`lem:id_interval`, local form)**: If `I₁ ⊆ I₂` and a regressor `Φ` is
locally identifiable at `θ₁` over `I₁`, then it is locally identifiable at `θ₁` over `I₂`. -/
theorem IsLocallyIdentifiableAt.mono_interval [PseudoMetricSpace G] {I₁ I₂ : Set ℝ}
    (h : IsLocallyIdentifiableAt Φ θ₁ I₁) (hsub : I₁ ⊆ I₂) :
    IsLocallyIdentifiableAt Φ θ₁ I₂ := by
  rw [isLocallyIdentifiableAt_iff_exists_ne] at h ⊢
  obtain ⟨δ, hδ, hball⟩ := h
  exact ⟨δ, hδ, fun θ hθ hne ↦ let ⟨t', ht', hne'⟩ := hball θ hθ hne; ⟨t', hsub ht', hne'⟩⟩

/-- **Appendix Lemma 2 (`lem:id_interval`, local subset form)**: If `I₁ ⊆ I₂` and a regressor `Φ`
is locally identifiable on a subset `S` at `θ₁` over `I₁`, then it is locally identifiable on `S`
at `θ₁` over `I₂`. -/
theorem IsLocallyIdentifiableOnAt.mono_interval [PseudoMetricSpace G] {S : Set G}
    {I₁ I₂ : Set ℝ} (h : IsLocallyIdentifiableOnAt Φ S θ₁ I₁) (hsub : I₁ ⊆ I₂) :
    IsLocallyIdentifiableOnAt Φ S θ₁ I₂ := by
  rw [isLocallyIdentifiableOnAt_iff_exists_ne] at h ⊢
  obtain ⟨δ, hδ, hball⟩ := h
  exact ⟨δ, hδ, fun θ hθ hne ↦ let ⟨t', ht', hne'⟩ := hball θ hθ hne; ⟨t', hsub ht', hne'⟩⟩

/-- **Appendix Lemma 2 (`lem:id_interval`, global form)**: If `I₁ ⊆ I₂` and a regressor `Φ` is
globally identifiable at `θ₁` over `I₁`, then it is globally identifiable at `θ₁` over `I₂`. -/
theorem IsGloballyIdentifiableAt.mono_interval {I₁ I₂ : Set ℝ}
    (h : IsGloballyIdentifiableAt Φ θ₁ I₁) (hsub : I₁ ⊆ I₂) :
    IsGloballyIdentifiableAt Φ θ₁ I₂ := by
  rw [isGloballyIdentifiableAt_iff_exists_ne] at h ⊢
  exact fun θ hne ↦ let ⟨t', ht', hne'⟩ := h θ hne; ⟨t', hsub ht', hne'⟩

/-- **Appendix Lemma 2 (`lem:id_interval`, global subset form)**: If `I₁ ⊆ I₂` and a regressor
`Φ` is globally identifiable on a subset `S` at `θ₁` over `I₁`, then it is globally
identifiable on `S` at `θ₁` over `I₂`. -/
theorem IsGloballyIdentifiableOnAt.mono_interval {S : Set G} {I₁ I₂ : Set ℝ}
    (h : IsGloballyIdentifiableOnAt Φ S θ₁ I₁) (hsub : I₁ ⊆ I₂) :
    IsGloballyIdentifiableOnAt Φ S θ₁ I₂ := by
  rw [isGloballyIdentifiableOnAt_iff_exists_ne] at h ⊢
  exact fun θ hθ hne ↦ let ⟨t', ht', hne'⟩ := h θ hθ hne; ⟨t', hsub ht', hne'⟩

end Lemma2

section Lemma3

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve `δX : ℝ → E` solves the linearized variational system Eq. (18) along the flow
`X(x, t; ·)` with initial tangent vector `δx` at time `t` if `δX t = δx` and
`d/ds δX(s) = (∂f/∂x)(X(x, t; s), s) δX(s)` for all `s ∈ ℝ`. -/
def IsVariationalSolution (f : E → ℝ → E) (X : E → ℝ → ℝ → E) (x δx : E) (t : ℝ)
    (δX : ℝ → E) : Prop :=
  δX t = δx ∧ ∀ s : ℝ, HasDerivAt δX (fderiv ℝ (fun y ↦ f y s) (X x t s) (δX s)) s

theorem isVariationalSolution_def (f : E → ℝ → E) (X : E → ℝ → ℝ → E) (x δx : E) (t : ℝ)
    (δX : ℝ → E) :
    IsVariationalSolution f X x δx t δX =
      (δX t = δx ∧ ∀ s : ℝ, HasDerivAt δX (fderiv ℝ (fun y ↦ f y s) (X x t s) (δX s)) s) := by rfl

/-- A curve `δX : ℝ → E` solves the linearized variational system Eq. (18) on a time set `J`
along the flow `X(x, t; ·)` with initial tangent vector `δx` at time `t` if `δX t = δx` and
`d/ds δX(s) = (∂f/∂x)(X(x, t; s), s) δX(s)` for all `s ∈ J`. -/
def IsVariationalSolutionOn (f : E → ℝ → E) (X : E → ℝ → ℝ → E) (x δx : E) (t : ℝ)
    (J : Set ℝ) (δX : ℝ → E) : Prop :=
  δX t = δx ∧ ∀ s ∈ J, HasDerivAt δX (fderiv ℝ (fun y ↦ f y s) (X x t s) (δX s)) s

theorem isVariationalSolutionOn_def (f : E → ℝ → E) (X : E → ℝ → ℝ → E) (x δx : E) (t : ℝ)
    (J : Set ℝ) (δX : ℝ → E) :
    IsVariationalSolutionOn f X x δx t J δX =
      (δX t = δx ∧
        ∀ s ∈ J, HasDerivAt δX (fderiv ℝ (fun y ↦ f y s) (X x t s) (δX s)) s) := by rfl

variable {f : E → ℝ → E} {X : E → ℝ → ℝ → E} {x δx : E} {t : ℝ} {δX : ℝ → E}

@[simp]
theorem isVariationalSolution_iff :
    IsVariationalSolution f X x δx t δX ↔
      δX t = δx ∧ ∀ s : ℝ, HasDerivAt δX (fderiv ℝ (fun y ↦ f y s) (X x t s) (δX s)) s := by rfl

theorem IsVariationalSolution.init (h : IsVariationalSolution f X x δx t δX) : δX t = δx := h.1

theorem IsVariationalSolution.hasDerivAt (h : IsVariationalSolution f X x δx t δX) (s : ℝ) :
    HasDerivAt δX (fderiv ℝ (fun y ↦ f y s) (X x t s) (δX s)) s := h.2 s

@[simp]
theorem isVariationalSolutionOn_iff {J : Set ℝ} :
    IsVariationalSolutionOn f X x δx t J δX ↔
      δX t = δx ∧ ∀ s ∈ J, HasDerivAt δX (fderiv ℝ (fun y ↦ f y s) (X x t s) (δX s)) s := by rfl

theorem IsVariationalSolutionOn.init {J : Set ℝ}
    (h : IsVariationalSolutionOn f X x δx t J δX) : δX t = δx := h.1

theorem IsVariationalSolutionOn.hasDerivAt {J : Set ℝ}
    (h : IsVariationalSolutionOn f X x δx t J δX) {s : ℝ} (hs : s ∈ J) :
    HasDerivAt δX (fderiv ℝ (fun y ↦ f y s) (X x t s) (δX s)) s := h.2 s hs

theorem IsVariationalSolutionOn.mono {J J' : Set ℝ}
    (h : IsVariationalSolutionOn f X x δx t J δX) (hJ : J' ⊆ J) :
    IsVariationalSolutionOn f X x δx t J' δX :=
  ⟨h.init, fun _ hs ↦ h.hasDerivAt (hJ hs)⟩

theorem IsVariationalSolution.isVariationalSolutionOn
    (h : IsVariationalSolution f X x δx t δX) (J : Set ℝ) :
    IsVariationalSolutionOn f X x δx t J δX :=
  ⟨h.init, fun s _ ↦ h.hasDerivAt s⟩

theorem isVariationalSolutionOn_univ_iff :
    IsVariationalSolutionOn f X x δx t Set.univ δX ↔ IsVariationalSolution f X x δx t δX := by
  simp

/-- Uniqueness of solutions to the linear time-varying variational ODE Eq. (18) on any convex
time set `J` containing `t` along a time-continuous curve `u ↦ X x t u`. -/
theorem IsVariationalSolutionOn.eqOn_of_continuousOn {J : Set ℝ}
    (hf : ContDiff ℝ 1 (fun p : E × ℝ ↦ f p.1 p.2))
    (hX_cont : ContinuousOn (fun u ↦ X x t u) J) (hJ_conv : Convex ℝ J) (ht : t ∈ J)
    {δX₁ δX₂ : ℝ → E}
    (h₁ : IsVariationalSolutionOn f X x δx t J δX₁)
    (h₂ : IsVariationalSolutionOn f X x δx t J δX₂) :
    Set.EqOn δX₁ δX₂ J := by
  intro s hs
  have hIcc_J : Icc (min t s) (max t s) ⊆ J := hJ_conv.ordConnected.uIcc_subset ht hs
  let v : ℝ → E → E := fun u w ↦ fderiv ℝ (fun y ↦ f y u) (X x t u) w
  have hA_cont : ContinuousOn
      (fun u : ℝ ↦ ‖fderiv ℝ (fun p : E × ℝ ↦ f p.1 p.2) (X x t u, u)‖)
      (Icc (min t s) (max t s)) :=
    ((hf.continuous_fderiv one_ne_zero).comp_continuousOn
      ((hX_cont.mono hIcc_J).prodMk continuousOn_id)).norm
  obtain ⟨C, hC⟩ :=
    isCompact_Icc (a := min t s) (b := max t s) |>.exists_bound_of_continuousOn hA_cont
  set K : NNReal := ⟨max C 0, le_max_right _ _⟩
  have hlip : ∀ u ∈ Icc (min t s) (max t s), LipschitzOnWith K (v u) univ := by
    intro u hu
    have h1 := ContinuousLinearMap.opNorm_comp_le
      (fderiv ℝ (fun p : E × ℝ ↦ f p.1 p.2) (X x t u, u)) (ContinuousLinearMap.inl ℝ E ℝ)
    have hinl : ‖ContinuousLinearMap.inl ℝ E ℝ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by simp [Prod.norm_def]
    have hb : ‖fderiv ℝ (fun p : E × ℝ ↦ f p.1 p.2) (X x t u, u)‖ ≤ C := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hC u hu
    have hnorm_le : ‖fderiv ℝ (fun y ↦ f y u) (X x t u)‖ ≤ (K : ℝ) := by
      rw [fderiv_slice_eq hf (X x t u) u]
      have hnn := norm_nonneg (fderiv ℝ (fun p : E × ℝ ↦ f p.1 p.2) (X x t u, u))
      exact le_trans (by nlinarith) (le_max_left C 0)
    exact ((fderiv ℝ (fun y ↦ f y u) (X x t u)).lipschitzWith.weaken
      (by exact_mod_cast hnorm_le)).lipschitzOnWith
  have hc₁ : ContinuousOn δX₁ (Icc (min t s) (max t s)) :=
    fun u hu ↦ (h₁.hasDerivAt (hIcc_J hu)).continuousAt.continuousWithinAt
  have hc₂ : ContinuousOn δX₂ (Icc (min t s) (max t s)) :=
    fun u hu ↦ (h₂.hasDerivAt (hIcc_J hu)).continuousAt.continuousWithinAt
  rcases le_total t s with hts | hst
  · have hsub : Icc t s ⊆ Icc (min t s) (max t s) :=
      Icc_subset_Icc (min_le_left t s) (le_max_right t s)
    exact ODE_solution_unique_of_mem_Icc_right (v := v) (s := fun _ ↦ univ) (K := K)
      (fun u hu ↦ hlip u (hsub ⟨hu.1, hu.2.le⟩))
      (hc₁.mono hsub)
      (fun u hu ↦ (h₁.hasDerivAt (hIcc_J (hsub ⟨hu.1, hu.2.le⟩))).hasDerivWithinAt)
      (fun _ _ ↦ mem_univ _)
      (hc₂.mono hsub)
      (fun u hu ↦ (h₂.hasDerivAt (hIcc_J (hsub ⟨hu.1, hu.2.le⟩))).hasDerivWithinAt)
      (fun _ _ ↦ mem_univ _)
      (h₁.init.trans h₂.init.symm) ⟨hts, le_rfl⟩
  · have hsub : Icc s t ⊆ Icc (min t s) (max t s) :=
      Icc_subset_Icc (min_le_right t s) (le_max_left t s)
    exact ODE_solution_unique_of_mem_Icc_left (v := v) (s := fun _ ↦ univ) (K := K)
      (fun u hu ↦ hlip u (hsub ⟨hu.1.le, hu.2⟩))
      (hc₁.mono hsub)
      (fun u hu ↦ (h₁.hasDerivAt (hIcc_J (hsub ⟨hu.1.le, hu.2⟩))).hasDerivWithinAt)
      (fun _ _ ↦ mem_univ _)
      (hc₂.mono hsub)
      (fun u hu ↦ (h₂.hasDerivAt (hIcc_J (hsub ⟨hu.1.le, hu.2⟩))).hasDerivWithinAt)
      (fun _ _ ↦ mem_univ _)
      (h₁.init.trans h₂.init.symm) ⟨le_rfl, hst⟩

/-- Uniqueness of solutions to the linear time-varying variational ODE Eq. (18) on a convex time
set `J` along a local `C¹` flow `X` on `U × J × J`. -/
theorem IsVariationalSolutionOn.unique {U : Set E} {J : Set ℝ}
    (hf : ContDiff ℝ 1 (fun p : E × ℝ ↦ f p.1 p.2))
    (hX : IsFlowOn f X U J) (hJ_conv : Convex ℝ J)
    (hx : x ∈ U) (ht : t ∈ J) {δX₁ δX₂ : ℝ → E}
    (h₁ : IsVariationalSolutionOn f X x δx t J δX₁)
    (h₂ : IsVariationalSolutionOn f X x δx t J δX₂) :
    Set.EqOn δX₁ δX₂ J :=
  h₁.eqOn_of_continuousOn hf (hX.continuousOn_time hx ht) hJ_conv ht h₂

/-- Uniqueness of solutions to the linear time-varying variational ODE Eq. (18) along any complete
`C¹` flow. -/
theorem IsVariationalSolution.unique (hf : ContDiff ℝ 1 (fun p : E × ℝ ↦ f p.1 p.2))
    (hX : IsCompleteFlow f X) {δX₁ δX₂ : ℝ → E}
    (h₁ : IsVariationalSolution f X x δx t δX₁) (h₂ : IsVariationalSolution f X x δx t δX₂) :
    δX₁ = δX₂ :=
  funext fun s ↦
    ((h₁.isVariationalSolutionOn univ).unique hf (hX.isFlowOn univ univ) convex_univ
      (mem_univ x) (mem_univ t) (h₂.isVariationalSolutionOn univ)) (mem_univ s)

end Normed

section FiniteDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → ℝ → E} {X : E → ℝ → ℝ → E}

/-- The spatial Jacobian curve `s ↦ (∂X/∂x)(x, t; s) δx` solves the localized variational system
Eq. (18) on `J` with initial condition `δx` at time `t` (Eq. (39)). -/
theorem fderiv_flow_isVariationalSolutionOn {U : Set E} {J : Set ℝ}
    (hf : ContDiff ℝ 1 (fun p : E × ℝ ↦ f p.1 p.2)) (hX : IsFlowOn f X U J)
    (hU : IsOpen U) (hJ : IsOpen J) (hJ_conv : Convex ℝ J)
    {x : E} (hx : x ∈ U) (δx : E) {t : ℝ} (ht : t ∈ J) :
    IsVariationalSolutionOn f X x δx t J (fun s ↦ fderiv ℝ (fun y ↦ X y t s) x δx) := by
  rw [isVariationalSolutionOn_iff]
  refine ⟨?_, fun s hs ↦ ?_⟩
  · have hid : (fun y ↦ X y t t) =ᶠ[𝓝 x] id := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact hX.init hy ht
    rw [hid.fderiv_eq, fderiv_id, ContinuousLinearMap.id_apply]
  · have hvar := hX.hasDerivAt_fderiv hf hU hJ hJ_conv hx ht hs
    have happ := (ContinuousLinearMap.apply ℝ E δx).hasFDerivAt.comp_hasDerivAt s hvar
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.comp_apply] using happ

/-- **Appendix Lemma 3 (`lem:3`, Eq. (38), localized)**: Any solution `δX` of the variational
system Eq. (18) on a convex open interval `J` along a local `C¹` flow `X(x, t; ·)` on `U × J × J`
with initial condition `δX t = δx` equals the spatial Jacobian applied to `δx` on `J`:
`Set.EqOn δX (fun s ↦ (∂X/∂x)(x, t; s) δx) J`. -/
theorem variational_solutionOn_eqOn_fderiv_flow {U : Set E} {J : Set ℝ}
    (hf : ContDiff ℝ 1 (fun p : E × ℝ ↦ f p.1 p.2)) (hX : IsFlowOn f X U J)
    (hU : IsOpen U) (hJ : IsOpen J) (hJ_conv : Convex ℝ J)
    {x δx : E} (hx : x ∈ U) {t : ℝ} (ht : t ∈ J) {δX : ℝ → E}
    (hδX : IsVariationalSolutionOn f X x δx t J δX) :
    Set.EqOn δX (fun s ↦ fderiv ℝ (fun y ↦ X y t s) x δx) J :=
  hδX.unique hf hX hJ_conv hx ht
    (fderiv_flow_isVariationalSolutionOn hf hX hU hJ hJ_conv hx δx ht)

/-- Pointwise localized form of Appendix Lemma 3 (`lem:3`, Eq. (38)):
`δX s = (∂X/∂x)(x, t; s) δx` for all `s ∈ J`. -/
theorem variational_solutionOn_apply_eq_fderiv_flow {U : Set E} {J : Set ℝ}
    (hf : ContDiff ℝ 1 (fun p : E × ℝ ↦ f p.1 p.2)) (hX : IsFlowOn f X U J)
    (hU : IsOpen U) (hJ : IsOpen J) (hJ_conv : Convex ℝ J)
    {x δx : E} (hx : x ∈ U) {t : ℝ} (ht : t ∈ J) {δX : ℝ → E}
    (hδX : IsVariationalSolutionOn f X x δx t J δX) {s : ℝ} (hs : s ∈ J) :
    δX s = fderiv ℝ (fun y ↦ X y t s) x δx :=
  variational_solutionOn_eqOn_fderiv_flow hf hX hU hJ hJ_conv hx ht hδX hs

/-- The spatial Jacobian curve `s ↦ (∂X/∂x)(x, t; s) δx` solves the variational system Eq. (18)
with initial condition `δx` at time `t` (Eq. (39)). -/
theorem fderiv_flow_isVariationalSolution (hf : ContDiff ℝ 1 (fun p : E × ℝ ↦ f p.1 p.2))
    (hX : IsCompleteFlow f X) (x δx : E) (t : ℝ) :
    IsVariationalSolution f X x δx t (fun s ↦ fderiv ℝ (fun y ↦ X y t s) x δx) :=
  isVariationalSolutionOn_univ_iff.1 <|
    fderiv_flow_isVariationalSolutionOn hf (hX.isFlowOn univ univ) isOpen_univ isOpen_univ
      convex_univ (mem_univ x) δx (mem_univ t)

/-- **Appendix Lemma 3 (`lem:3`, Eq. (38))**: Any solution `δX` of the variational system Eq. (18)
along a complete `C¹` flow `X(x, t; ·)` with initial condition `δX t = δx` equals the spatial
Jacobian applied to `δx`: `δX = fun s ↦ (∂X/∂x)(x, t; s) δx`. -/
theorem variational_solution_eq_fderiv_flow (hf : ContDiff ℝ 1 (fun p : E × ℝ ↦ f p.1 p.2))
    (hX : IsCompleteFlow f X) {x δx : E} {t : ℝ} {δX : ℝ → E}
    (hδX : IsVariationalSolution f X x δx t δX) :
    δX = fun s ↦ fderiv ℝ (fun y ↦ X y t s) x δx :=
  funext fun s ↦
    (variational_solutionOn_eqOn_fderiv_flow hf (hX.isFlowOn univ univ) isOpen_univ isOpen_univ
      convex_univ (mem_univ x) (mem_univ t) (hδX.isVariationalSolutionOn univ)) (mem_univ s)

/-- Pointwise form of Appendix Lemma 3 (`lem:3`, Eq. (38)):
`δX s = (∂X/∂x)(x, t; s) δx` for all `s ∈ ℝ`. -/
theorem variational_solution_apply_eq_fderiv_flow (hf : ContDiff ℝ 1 (fun p : E × ℝ ↦ f p.1 p.2))
    (hX : IsCompleteFlow f X) {x δx : E} {t : ℝ} {δX : ℝ → E}
    (hδX : IsVariationalSolution f X x δx t δX) (s : ℝ) :
    δX s = fderiv ℝ (fun y ↦ X y t s) x δx :=
  variational_solutionOn_apply_eq_fderiv_flow hf (hX.isFlowOn univ univ) isOpen_univ isOpen_univ
    convex_univ (mem_univ x) (mem_univ t) (hδX.isVariationalSolutionOn univ) (mem_univ s)

end FiniteDim

end Lemma3

end Papers.arxiv_2603_09076

end
