module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baoli Shi, Zhi-Feng Pang, and Jing Xu,
   "Image segmentation based on the hybrid total variation model and the K-means clustering
   strategy", arXiv:1605.09116 (v1), https://arxiv.org/abs/1605.09116. Original paper copyright
   (c) 2016 Baoli Shi, Zhi-Feng Pang, and Jing Xu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import TauCeti.Analysis.BoundedVariation.TotalVariation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# First- and Second-Order Distributional Variations (Definition 3.1)

Formalization under standard Lean axioms of the first- and second-order distributional total
variations in Section 3.1 (Definition 3.1, lines 199–214) from Baoli Shi, Zhi-Feng Pang, and
Jing Xu, *Image segmentation based on the hybrid total variation model and the K-means clustering
strategy* (`arXiv:1605.09116v1`).

## Main declarations

- `Papers.arxiv_1605_09116.IsCc1TestField`, `Papers.arxiv_1605_09116.vecDivergence`,
  `Papers.arxiv_1605_09116.cc1TotalVariationOn`,
  `Papers.arxiv_1605_09116.cc1TotalVariationOn_eq_totalVariationOn`: $C_c^1$ first-order
  distributional variation (`\kappa = 1` in Definition 3.1) and its equality with
  `TauCeti.totalVariationOn` on locally integrable functions.
- `Papers.arxiv_1605_09116.IsCc2TestField`, `Papers.arxiv_1605_09116.matDiv2`,
  `Papers.arxiv_1605_09116.hessianVariationOn`,
  `Papers.arxiv_1605_09116.hessianVariationOn_eq_smoothTestSup`: $C_c^2$ second-order
  distributional Hessian variation (`\kappa = 2` in Definition 3.1, with the Frobenius norm on
  `EuclideanSpace ℝ (Fin d × Fin d)`) and smooth test-function equivalence.
- `Papers.arxiv_1605_09116.hessianVariationOn_affine`,
  `Papers.arxiv_1605_09116.hessianVariationOn_le_liminf`: seminorm calculus, vanishing on affine
  functions `x ↦ ⟪v, x⟫_ℝ + c`, and $L^1_{\mathrm{loc}}$-lower semicontinuity.

## Source correspondence

Anchored to `arXiv:1605.09116v1`, Section 3.1, Definition 3.1 (lines 199–214).
-/

public section

namespace Papers.arxiv_1605_09116

open Set TopologicalSpace Filter MeasureTheory TauCeti ContinuousLinearMap
open scoped ENNReal NNReal Topology Distributions Convolution BigOperators
open scoped ContDiff InnerProductSpace RealInnerProductSpace Pointwise

section SmoothApproxHelpers

private lemma exists_smooth_approx_norm_le {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {N : ℕ} {f : E → F} {U : Opens E} {M : ℝ}
    (hf : ContDiff ℝ N f) (hfc : HasCompactSupport f) (hfU : tsupport f ⊆ U)
    (hM : ∀ x, ‖f x‖ ≤ M) :
    ∃ (g : ℕ → 𝓓(U, F)) (K : Set E), IsCompact K ∧ K ⊆ U ∧ tsupport f ⊆ K ∧
      (∀ n, tsupport (g n : E → F) ⊆ K ∧ ∀ x, ‖g n x‖ ≤ M) ∧
      ∀ k : ℕ, k ≤ N → TendstoUniformly (fun n ↦ iteratedFDeriv ℝ k (g n : E → F))
        (iteratedFDeriv ℝ k f) atTop := by
  obtain ⟨δ, hδ, hδU⟩ := hfc.isCompact.exists_cthickening_subset_open U.isOpen hfU
  let ρ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking hδ
  have hK : IsCompact (Metric.closedBall (0 : E) δ + tsupport f) :=
    (isCompact_closedBall (0 : E) δ).add hfc.isCompact
  have hKU : Metric.closedBall (0 : E) δ + tsupport f ⊆ U := by
    simpa only [hfc.isCompact.closedBall_add hδ.le, zero_vadd] using hδU
  have hfK : tsupport f ⊆ Metric.closedBall (0 : E) δ + tsupport f := fun x hx ↦
    Set.mem_add.mpr ⟨0, Metric.mem_closedBall_self hδ.le, x, hx, zero_add x⟩
  have hsupp : ∀ n, tsupport ((ρ n).normed volume ⋆[lsmul ℝ ℝ, volume] f) ⊆
      Metric.closedBall (0 : E) δ + tsupport f := fun n ↦ by
    have hρδ : (ρ n).rOut ≤ δ := by
      simpa only [ρ, ContDiffBump.rOut_shrinking] using
        div_le_self hδ.le (by simp : (1 : ℝ) ≤ n + 1)
    exact (ρ n).tsupport_normed_convolution_subset.trans
      (add_subset_add (Metric.closedBall_subset_closedBall (x := (0 : E)) hρδ) Subset.rfl)
  let g : ℕ → 𝓓(U, F) := fun n ↦
    ⟨(ρ n).normed volume ⋆[lsmul ℝ ℝ, volume] f,
      (ρ n).hasCompactSupport_normed.contDiff_convolution_left _
        (ρ n).contDiff_normed hf.continuous.locallyIntegrable,
      hK.of_isClosed_subset (isClosed_tsupport _) (hsupp n), (hsupp n).trans hKU⟩
  refine ⟨g, Metric.closedBall (0 : E) δ + tsupport f, hK, hKU, hfK,
    fun n ↦ ⟨hsupp n, (ρ n).norm_normed_convolution_le hM⟩, fun k hk ↦ ?_⟩
  exact hfc.tendstoUniformly_iteratedFDeriv_normed_convolution hf
    (ContDiffBump.tendsto_rOut_shrinking hδ) (by exact_mod_cast hk)

private lemma setIntegral_mul_eq_of_support_subset {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {Ω K : Set E} (hΩ : MeasurableSet Ω) (hK : MeasurableSet K) (hKΩ : K ⊆ Ω)
    (u ψ : E → ℝ) (hψ : ∀ x ∉ K, ψ x = 0) :
    ∫ x in Ω, u x * ψ x ∂μ = ∫ x in K, u x * ψ x ∂μ := by
  rw [← integral_indicator hΩ, ← integral_indicator hK]
  congr 1 with x
  by_cases hxK : x ∈ K
  · simp [hxK, hKΩ hxK]
  · by_cases hxΩ : x ∈ Ω <;> simp [hxK, hxΩ, hψ x hxK]

private lemma tendsto_setIntegral_mul_of_tendstoUniformly {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {Ω : Opens E} {K : Set E} {u : E → ℝ} {ψ : ℕ → E → ℝ} {ψ₀ : E → ℝ}
    (hu : LocallyIntegrableOn u Ω μ) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hψ : ∀ n, Continuous (ψ n)) (hψ₀ : Continuous ψ₀)
    (hsupp : ∀ n, tsupport (ψ n) ⊆ K) (hsupp₀ : tsupport ψ₀ ⊆ K)
    (hunif : TendstoUniformly ψ ψ₀ atTop) :
    Tendsto (fun n ↦ ∫ x in Ω, u x * ψ n x ∂μ) atTop (𝓝 (∫ x in Ω, u x * ψ₀ x ∂μ)) := by
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have huK : IntegrableOn u K μ := hu.integrableOn_compact_subset hKΩ hK
  have heq_n : ∀ n, ∫ x in Ω, u x * ψ n x ∂μ = ∫ x in K, u x * ψ n x ∂μ := fun n ↦
    setIntegral_mul_eq_of_support_subset Ω.isOpen.measurableSet hKm hKΩ u (ψ n)
      fun x hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp n h)
  have heq_0 : ∫ x in Ω, u x * ψ₀ x ∂μ = ∫ x in K, u x * ψ₀ x ∂μ :=
    setIntegral_mul_eq_of_support_subset Ω.isOpen.measurableSet hKm hKΩ u ψ₀
      fun x hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp₀ h)
  simp_rw [heq_n, heq_0]
  have hint : ∀ f : E → ℝ, Continuous f → tsupport f ⊆ K →
      IntegrableOn (fun x ↦ u x * f x) K μ := fun f hf hfK ↦
    (hu.integrable_smul_right_of_hasCompactSupport hf
      (hK.of_isClosed_subset (isClosed_tsupport f) hfK) (hfK.trans hKΩ)).integrableOn
  rw [Metric.tendsto_atTop]
  intro ε hε
  let C : ℝ := (∫ x in K, ‖u x‖ ∂μ) + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ norm_nonneg _) zero_lt_one
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (Metric.tendstoUniformly_iff.mp hunif (ε / C) (div_pos hε hC))
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, ← integral_sub (hint (ψ n) (hψ n) (hsupp n)) (hint ψ₀ hψ₀ hsupp₀)]
  have hle : ‖∫ x in K, (u x * ψ n x - u x * ψ₀ x) ∂μ‖ ≤ (∫ x in K, ‖u x‖ ∂μ) * (ε / C) := by
    rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le (huK.norm.mul_const _) (Eventually.of_forall fun x ↦ ?_)
    rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left
      (by simpa [dist_eq_norm, norm_sub_rev] using (hN n hn x).le) (norm_nonneg _)
  calc ‖∫ x in K, (u x * ψ n x - u x * ψ₀ x) ∂μ‖
      ≤ (∫ x in K, ‖u x‖ ∂μ) * (ε / C) := hle
    _ < C * (ε / C) := mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hε hC)
    _ = ε := mul_div_cancel₀ ε hC.ne'

/-- Pairing a sequence converging in $L^1_{\mathrm{loc}}(\Omega)$ against a continuous compactly
supported weight inside `Ω` converges to the limit pairing. -/
theorem tendsto_setIntegral_mul_of_locallyIntegrableOn {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ι : Type*} {l : Filter ι} {u : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ∀ᶠ i in l, LocallyIntegrableOn (u i) Ω μ) (hu₀ : LocallyIntegrableOn u₀ Ω μ)
    (hψc : Continuous ψ) (hψs : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω)
    (h : ∀ K, IsCompact K → K ⊆ Ω →
      Tendsto (fun i ↦ ∫⁻ x in K, ‖u i x - u₀ x‖ₑ ∂μ) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ x in Ω, u i x * ψ x ∂μ) l (𝓝 (∫ x in Ω, u₀ x * ψ x ∂μ)) := by
  let K : Set (EuclideanSpace ℝ (Fin d)) := tsupport ψ
  have hK : IsCompact K := hψs.isCompact
  have hKm : MeasurableSet K := (isClosed_tsupport ψ).measurableSet
  have hzero : ∀ x ∉ K, ψ x = 0 := fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hψc.continuousOn
  let M : ℝ := max B 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hψM : ∀ x, ‖ψ x‖ ≤ M := fun x ↦ by
    by_cases hx : x ∈ K
    · exact (hB x hx).trans (le_max_left _ _)
    · simp [hzero x hx, hM0]
  have hint : ∀ {w : EuclideanSpace ℝ (Fin d) → ℝ}, LocallyIntegrableOn w Ω μ →
      IntegrableOn (fun x ↦ w x * ψ x) K μ := fun hw ↦
    (hw.integrable_smul_right_of_hasCompactSupport hψc hψs hψΩ).integrableOn
  simp_rw [setIntegral_mul_eq_of_support_subset Ω.isOpen.measurableSet hKm hψΩ _ ψ hzero]
  rw [tendsto_iff_edist_tendsto_0]
  have hlim := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal M)
    (h K hK hψΩ) (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ zero_le) (hu.mono fun i hi ↦ ?_)
  rw [eDist_eq_eNorm_sub, ← integral_sub (hint hi) (hint hu₀)]
  calc ‖∫ x in K, (u i x * ψ x - u₀ x * ψ x) ∂μ‖ₑ
      ≤ ∫⁻ x in K, ‖(u i x - u₀ x) * ψ x‖ₑ ∂μ := by
        simpa only [sub_mul] using
          eNorm_integral_le_lintegral_eNorm (fun x ↦ (u i x - u₀ x) * ψ x)
    _ ≤ ∫⁻ x in K, ENNReal.ofReal M * ‖u i x - u₀ x‖ₑ ∂μ := lintegral_mono fun x ↦ by
        rw [eNorm_mul, mul_comm]
        have hle : ‖ψ x‖ₑ ≤ ENNReal.ofReal M := by
          rw [Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (by simpa using hψM x)
        gcongr
    _ = ENNReal.ofReal M * ∫⁻ x in K, ‖u i x - u₀ x‖ₑ ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end SmoothApproxHelpers

/-! ### First-order $C_c^1$ total variation (`\kappa = 1` in Definition 3.1) -/

section FirstOrderVariation

variable {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Admissible $C_c^1(\Omega, \mathbb{R}^d)$ vector test fields on `Ω` (Definition 3.1 at
`\kappa = 1`, lines 204–213 of `arXiv:1605.09116v1`). -/
def IsCc1TestField (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ContDiff ℝ 1 p ∧ HasCompactSupport p ∧ tsupport p ⊆ Ω

/-- Unfolding characterization of `IsCc1TestField`. -/
@[simp]
theorem isCc1TestField_iff {p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsCc1TestField Ω p ↔ ContDiff ℝ 1 p ∧ HasCompactSupport p ∧ tsupport p ⊆ Ω := by rfl

/-- `IsCc1TestField Ω` is closed under scalar multiplication. -/
theorem IsCc1TestField.smul {p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hp : IsCc1TestField Ω p) (c : ℝ) : IsCc1TestField Ω (c • p) :=
  ⟨contDiff_const.smul hp.1, hp.2.1.smul_left,
    (tsupport_smul_subset_right (fun _ ↦ c) p).trans hp.2.2⟩

/-- Any `IsCc1TestField Ω` vanishes outside `Ω`. -/
theorem IsCc1TestField.eq_zero_of_notMem {p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hp : IsCc1TestField Ω p) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∉ (Ω : Set (EuclideanSpace ℝ (Fin d)))) : p x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ hx (hp.2.2 h)

/-- Coordinate divergence $\mathrm{div}\, p(x) = \sum_{i=1}^d \partial_{x_i} p_i(x)$. -/
noncomputable def vecDivergence (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, fderiv ℝ (fun y ↦ p y i) x (EuclideanSpace.single i 1)

/-- Defining formula for `vecDivergence`. -/
theorem vecDivergence_def (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    vecDivergence p x = ∑ i : Fin d, fderiv ℝ (fun y ↦ p y i) x (EuclideanSpace.single i 1) := by
  rfl

/-- `vecDivergence` is homogeneous under scalar multiplication. -/
theorem vecDivergence_smul (c : ℝ) (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : vecDivergence (c • p) x = c * vecDivergence p x := by
  simp only [vecDivergence_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfun : (fun y ↦ (c • p) y i) = c • fun y ↦ p y i := rfl
  rw [hfun, fderiv_const_smul_field]
  simp [Pi.smul_apply]

private lemma vecDivergence_eq_iteratedFDeriv_one
    {p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hp : ContDiff ℝ 1 p)
    (x : EuclideanSpace ℝ (Fin d)) : vecDivergence p x =
      ∑ i : Fin d, (iteratedFDeriv ℝ 1 p x ![EuclideanSpace.single i 1]) i := by
  rw [vecDivergence_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let L := EuclideanSpace.proj (𝕜 := ℝ) i
  have hd : HasFDerivAt (L ∘ p) (L.comp (fderiv ℝ p x)) x :=
    L.hasFDerivAt.comp x (hp.differentiable one_ne_zero x).hasFDerivAt
  change fderiv ℝ (L ∘ p) x (EuclideanSpace.single i 1) = _
  rw [hd.fderiv, iteratedFDeriv_one_apply]
  rfl

/-- For `p` in `IsCc1TestField Ω`, `vecDivergence p` is continuous. -/
theorem IsCc1TestField.continuous_vecDivergence
    {p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hp : IsCc1TestField Ω p) :
    Continuous (vecDivergence p) := by
  refine continuous_finsetSum _ fun i _ ↦ ?_
  have hp_i : ContDiff ℝ 1 (fun y ↦ p y i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hp.1
  exact (hp_i.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma tsupport_vecDivergence_subset
    (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    tsupport (vecDivergence p) ⊆ tsupport p := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport p)
  rw [Function.mem_support] at hx
  by_contra hnot
  refine hx (by
    rw [vecDivergence_def]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h0 : (fun y ↦ p y i) =ᶠ[𝓝 x] 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp hnot).mono fun y hy ↦ by simp [hy]
    simp [h0.fderiv_eq])

/-- For `p` in `IsCc1TestField Ω`, `vecDivergence p` has compact support inside `Ω`. -/
theorem IsCc1TestField.hasCompactSupport_vecDivergence
    {p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hp : IsCc1TestField Ω p) :
    HasCompactSupport (vecDivergence p) ∧ tsupport (vecDivergence p) ⊆ Ω :=
  ⟨hp.2.1.isCompact.of_isClosed_subset (isClosed_tsupport _) (tsupport_vecDivergence_subset p),
    (tsupport_vecDivergence_subset p).trans hp.2.2⟩

/-- Pairing a locally integrable function on `Ω` with `vecDivergence p` is integrable on `Ω`. -/
theorem IsCc1TestField.integrableOn_mul_vecDivergence
    {p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hp : IsCc1TestField Ω p)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : LocallyIntegrableOn u Ω μ) :
    IntegrableOn (fun x ↦ u x * vecDivergence p x) Ω μ :=
  (hu.integrable_smul_right_of_hasCompactSupport hp.continuous_vecDivergence
    hp.hasCompactSupport_vecDivergence.1 hp.hasCompactSupport_vecDivergence.2).integrableOn

/-- First-order $C_c^1$ distributional total variation (`\kappa = 1` in Definition 3.1). -/
noncomputable def cc1TotalVariationOn (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  ⨆ (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (_ : IsCc1TestField Ω p) (_ : ∀ x, ‖p x‖ ≤ 1),
    ENNReal.ofReal (∫ x in Ω, u x * vecDivergence p x ∂μ)

/-- Defining supremum of `cc1TotalVariationOn`. -/
theorem cc1TotalVariationOn_def (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    cc1TotalVariationOn μ Ω u =
      ⨆ (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (_ : IsCc1TestField Ω p) (_ : ∀ x, ‖p x‖ ≤ 1),
        ENNReal.ofReal (∫ x in Ω, u x * vecDivergence p x ∂μ) := by rfl

/-- Upper-bound characterization of `cc1TotalVariationOn`. -/
theorem cc1TotalVariationOn_le_iff {u : EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ≥0∞} :
    cc1TotalVariationOn μ Ω u ≤ c ↔
      ∀ p, IsCc1TestField Ω p → (∀ x, ‖p x‖ ≤ 1) →
        ENNReal.ofReal (∫ x in Ω, u x * vecDivergence p x ∂μ) ≤ c := by
  simp [cc1TotalVariationOn_def]

/-- On locally integrable functions, Definition 3.1's $C_c^1$ total variation coincides with
`TauCeti.totalVariationOn` (defined over smooth test vector fields `𝓓(Ω, _)`). -/
theorem cc1TotalVariationOn_eq_totalVariationOn (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (hu : LocallyIntegrableOn u Ω volume) :
    cc1TotalVariationOn volume Ω u = TauCeti.totalVariationOn volume Ω u := by
  have hdiv : ∀ (φ : 𝓓(Ω, EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)),
      TestFunction.divergenceCLM φ x = vecDivergence φ x := fun φ x ↦ by
    rw [TestFunction.divergenceCLM_apply_eq_sum (EuclideanSpace.basisFun (Fin d) ℝ).toBasis φ x,
      vecDivergence_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrepr : (fun y ↦ (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.repr (φ y) i) =
        fun y ↦ (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) y i := by
      ext y; simp [EuclideanSpace.basisFun_repr]
    have hb : (EuclideanSpace.basisFun (Fin d) ℝ).toBasis i = EuclideanSpace.single i 1 := by
      simp [EuclideanSpace.basisFun_apply]
    have hdiff : DifferentiableAt ℝ
        (fun y ↦ (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) y i) x :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp φ.contDiff).differentiable (by simp) x
    rw [hrepr, hb, hdiff.lineDeriv_eq_fderiv]
  have hint_eq : ∀ φ : 𝓓(Ω, EuclideanSpace ℝ (Fin d)),
      ∫ x, TestFunction.divergenceCLM φ x * u x = ∫ x in Ω, u x * vecDivergence φ x := fun φ ↦ by
    have hcc : IsCc1TestField Ω φ :=
      ⟨φ.contDiff.of_le (by simp), φ.hasCompactSupport, φ.tsupport_subset⟩
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hcc.hasCompactSupport_vecDivergence.2 h)]]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [hdiv φ x, mul_comm])
  refine le_antisymm (cc1TotalVariationOn_le_iff.mpr fun p hp hp1 ↦ ?_)
    (TauCeti.totalVariationOn_le_iff.mpr fun φ hφ ↦ ?_)
  · obtain ⟨g, K, hK, hKΩ, hpK, hgK, hgunif⟩ :=
      exists_smooth_approx_norm_le hp.1 hp.2.1 hp.2.2 hp1
    have hvunif : TendstoUniformly (fun n ↦ vecDivergence (g n)) (vecDivergence p) atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      let D : ℝ := (d : ℝ) + 1
      have hD : 0 < D := by positivity
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (Metric.tendstoUniformly_iff.mp (hgunif 1 le_rfl) (ε / D) (div_pos hε hD))
      refine eventually_atTop.mpr ⟨N, fun n hn x ↦ ?_⟩
      rw [dist_comm, dist_eq_norm,
        vecDivergence_eq_iteratedFDeriv_one ((g n).contDiff.of_le (by simp)),
        vecDivergence_eq_iteratedFDeriv_one hp.1, ← Finset.sum_sub_distrib]
      have hterm : ∀ i : Fin d,
          ‖(iteratedFDeriv ℝ 1 (g n : _ → _) x ![EuclideanSpace.single i 1]) i -
            (iteratedFDeriv ℝ 1 p x ![EuclideanSpace.single i 1]) i‖ ≤ ε / D := fun i ↦ by
        have h1 := PiLp.norm_apply_le
          ((iteratedFDeriv ℝ 1 (g n : _ → _) x - iteratedFDeriv ℝ 1 p x)
            ![EuclideanSpace.single i 1]) i
        have h2 : ‖(iteratedFDeriv ℝ 1 (g n : _ → _) x - iteratedFDeriv ℝ 1 p x)
            ![EuclideanSpace.single i 1]‖ ≤
            ‖iteratedFDeriv ℝ 1 (g n : _ → _) x - iteratedFDeriv ℝ 1 p x‖ := by
          have hs : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp [EuclideanSpace.single]
          simpa [hs] using
            (iteratedFDeriv ℝ 1 (g n : _ → _) x - iteratedFDeriv ℝ 1 p x).le_opNorm
              ![EuclideanSpace.single i 1]
        exact h1.trans (h2.trans (by simpa [dist_eq_norm, norm_sub_rev] using (hN n hn x).le))
      calc ‖∑ i : Fin d, ((iteratedFDeriv ℝ 1 (g n : _ → _) x ![EuclideanSpace.single i 1]) i -
              (iteratedFDeriv ℝ 1 p x ![EuclideanSpace.single i 1]) i)‖
          ≤ ∑ i : Fin d, _ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin d, (ε / D) := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (d : ℝ) * (ε / D) := by simp
        _ < D * (ε / D) := mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hε hD)
        _ = ε := mul_div_cancel₀ ε hD.ne'
    have hlim := tendsto_setIntegral_mul_of_tendstoUniformly hu hK hKΩ
      (fun n ↦ IsCc1TestField.continuous_vecDivergence
        ⟨(g n).contDiff.of_le (by simp), (g n).hasCompactSupport, (g n).tsupport_subset⟩)
      hp.continuous_vecDivergence
      (fun n ↦ (tsupport_vecDivergence_subset _).trans (hgK n).1)
      ((tsupport_vecDivergence_subset _).trans hpK) hvunif
    refine le_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp hlim)
      (Eventually.of_forall fun n ↦ ?_)
    simp only [Function.comp_apply, ← hint_eq (g n)]
    exact TauCeti.ofReal_integral_le_totalVariationOn (g n) (hgK n).2
  · rw [hint_eq φ]
    exact le_iSup₂_of_le (φ : _ → _)
      ⟨φ.contDiff.of_le (by simp), φ.hasCompactSupport, φ.tsupport_subset⟩
      (le_iSup (fun _ : ∀ x, ‖(φ : _ → _) x‖ ≤ 1 ↦ _) hφ)

end FirstOrderVariation

/-! ### Second-order distributional Hessian variation (`\kappa = 2` in Definition 3.1) -/

section SecondOrderVariation

variable {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Admissible $C_c^2(\Omega, \mathbb{R}^{d \times d})$ matrix test fields on `Ω` equipped with the
Frobenius norm on `EuclideanSpace ℝ (Fin d × Fin d)` (Definition 3.1 at `\kappa = 2`). -/
def IsCc2TestField (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d × Fin d)) : Prop :=
  ContDiff ℝ 2 p ∧ HasCompactSupport p ∧ tsupport p ⊆ Ω

/-- Unfolding characterization of `IsCc2TestField`. -/
@[simp]
theorem isCc2TestField_iff {p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d × Fin d)} :
    IsCc2TestField Ω p ↔ ContDiff ℝ 2 p ∧ HasCompactSupport p ∧ tsupport p ⊆ Ω := by rfl

/-- `IsCc2TestField Ω` is closed under scalar multiplication. -/
theorem IsCc2TestField.smul {p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d × Fin d)}
    (hp : IsCc2TestField Ω p) (c : ℝ) : IsCc2TestField Ω (c • p) :=
  ⟨contDiff_const.smul hp.1, hp.2.1.smul_left,
    (tsupport_smul_subset_right (fun _ ↦ c) p).trans hp.2.2⟩

/-- Any `IsCc2TestField Ω` vanishes outside `Ω`. -/
theorem IsCc2TestField.eq_zero_of_notMem
    {p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d × Fin d)} (hp : IsCc2TestField Ω p)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ (Ω : Set (EuclideanSpace ℝ (Fin d)))) : p x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ hx (hp.2.2 h)

/-- Second-order divergence $\mathrm{div}^2 p(x) = \sum_{i,j=1}^d \partial_{x_i} \partial_{x_j}
p_{i,j}(x)$. -/
noncomputable def matDiv2 (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d × Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ ij : Fin d × Fin d,
    fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ p y ij) z (EuclideanSpace.single ij.2 1)) x
      (EuclideanSpace.single ij.1 1)

/-- Defining formula for `matDiv2`. -/
theorem matDiv2_def (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d × Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    matDiv2 p x = ∑ ij : Fin d × Fin d,
      fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ p y ij) z (EuclideanSpace.single ij.2 1)) x
        (EuclideanSpace.single ij.1 1) := by rfl

/-- `matDiv2` is homogeneous under scalar multiplication. -/
theorem matDiv2_smul (c : ℝ) (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d × Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : matDiv2 (c • p) x = c * matDiv2 p x := by
  simp only [matDiv2_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  have h1 : (fun z ↦ fderiv ℝ (fun y ↦ (c • p) y ij) z (EuclideanSpace.single ij.2 1)) =
      c • fun z ↦ fderiv ℝ (fun y ↦ p y ij) z (EuclideanSpace.single ij.2 1) := by
    ext z
    have h0 : (fun y ↦ (c • p) y ij) = c • fun y ↦ p y ij := rfl
    rw [h0, fderiv_const_smul_field]
    simp [Pi.smul_apply]
  rw [h1, fderiv_const_smul_field]
  simp [Pi.smul_apply]

private lemma matDiv2_eq_iteratedFDeriv_two
    {p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d × Fin d)} (hp : ContDiff ℝ 2 p)
    (x : EuclideanSpace ℝ (Fin d)) : matDiv2 p x = ∑ ij : Fin d × Fin d,
      (iteratedFDeriv ℝ 2 p x
        ![EuclideanSpace.single ij.1 1, EuclideanSpace.single ij.2 1]) ij := by
  rw [matDiv2_def]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  let L := EuclideanSpace.proj (𝕜 := ℝ) ij
  have hp_ij : ContDiff ℝ 2 (L ∘ p) := L.contDiff.comp hp
  have hdf : DifferentiableAt ℝ (fderiv ℝ (L ∘ p)) x :=
    (hp_ij.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  change fderiv ℝ (fun z ↦ fderiv ℝ (L ∘ p) z (EuclideanSpace.single ij.2 1)) x
    (EuclideanSpace.single ij.1 1) = _
  rw [TauCeti.fderiv_clm_apply_const_apply hdf]
  have h2 := iteratedFDeriv_two_apply (𝕜 := ℝ) (L ∘ p) x
    ![EuclideanSpace.single ij.1 1, EuclideanSpace.single ij.2 1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
  rw [← h2, L.iteratedFDeriv_comp_left hp.contDiffAt (by norm_num)]
  rfl

/-- For `p` in `IsCc2TestField Ω`, `matDiv2 p` is continuous. -/
theorem IsCc2TestField.continuous_matDiv2
    {p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d × Fin d)} (hp : IsCc2TestField Ω p) :
    Continuous (matDiv2 p) := by
  refine continuous_finsetSum _ fun ij _ ↦ ?_
  have hg : ContDiff ℝ 2 (fun y ↦ p y ij) := (EuclideanSpace.proj (𝕜 := ℝ) ij).contDiff.comp hp.1
  have hh : ContDiff ℝ 1 (fun z ↦ fderiv ℝ (fun y ↦ p y ij) z (EuclideanSpace.single ij.2 1)) :=
    (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  exact (hh.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma tsupport_matDiv2_subset
    (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d × Fin d)) :
    tsupport (matDiv2 p) ⊆ tsupport p := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport p)
  rw [Function.mem_support] at hx
  by_contra hnot
  refine hx (by
    rw [matDiv2_def]
    refine Finset.sum_eq_zero fun ij _ ↦ ?_
    have h1 : (fun z ↦ fderiv ℝ (fun y ↦ p y ij) z (EuclideanSpace.single ij.2 1)) =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport p).isOpen_compl.mem_nhds hnot] with z hz
      have h0 : (fun y ↦ p y ij) =ᶠ[𝓝 z] 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp hz).mono fun y hy ↦ by simp [hy]
      simp [h0.fderiv_eq]
    simp [h1.fderiv_eq])

/-- For `p` in `IsCc2TestField Ω`, `matDiv2 p` has compact support inside `Ω`. -/
theorem IsCc2TestField.hasCompactSupport_matDiv2
    {p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d × Fin d)} (hp : IsCc2TestField Ω p) :
    HasCompactSupport (matDiv2 p) ∧ tsupport (matDiv2 p) ⊆ Ω :=
  ⟨hp.2.1.isCompact.of_isClosed_subset (isClosed_tsupport _) (tsupport_matDiv2_subset p),
    (tsupport_matDiv2_subset p).trans hp.2.2⟩

/-- Pairing a locally integrable function on `Ω` with `matDiv2 p` is integrable on `Ω`. -/
theorem IsCc2TestField.integrableOn_mul_matDiv2
    {p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d × Fin d)} (hp : IsCc2TestField Ω p)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : LocallyIntegrableOn u Ω μ) :
    IntegrableOn (fun x ↦ u x * matDiv2 p x) Ω μ :=
  (hu.integrable_smul_right_of_hasCompactSupport hp.continuous_matDiv2
    hp.hasCompactSupport_matDiv2.1 hp.hasCompactSupport_matDiv2.2).integrableOn

/-- Second-order distributional Hessian variation $\int_\Omega |D^2 u|$ (`\kappa = 2` in
Definition 3.1, lines 204–213 of `arXiv:1605.09116v1`). -/
noncomputable def hessianVariationOn (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  ⨆ (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d × Fin d))
    (_ : IsCc2TestField Ω p) (_ : ∀ x, ‖p x‖ ≤ 1),
    ENNReal.ofReal (∫ x in Ω, u x * matDiv2 p x ∂μ)

/-- Defining supremum of `hessianVariationOn`. -/
theorem hessianVariationOn_def (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    hessianVariationOn μ Ω u =
      ⨆ (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d × Fin d))
        (_ : IsCc2TestField Ω p) (_ : ∀ x, ‖p x‖ ≤ 1),
        ENNReal.ofReal (∫ x in Ω, u x * matDiv2 p x ∂μ) := by rfl

/-- Any admissible $C_c^2$ matrix field bounds `hessianVariationOn` from below. -/
theorem ofReal_setIntegral_le_hessianVariationOn {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d × Fin d)}
    (hp : IsCc2TestField Ω p) (hp1 : ∀ x, ‖p x‖ ≤ 1) :
    ENNReal.ofReal (∫ x in Ω, u x * matDiv2 p x ∂μ) ≤ hessianVariationOn μ Ω u :=
  le_iSup₂_of_le p hp (le_iSup (fun _ : ∀ x, ‖p x‖ ≤ 1 ↦ _) hp1)

/-- Upper-bound characterization of `hessianVariationOn`. -/
theorem hessianVariationOn_le_iff {u : EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ≥0∞} :
    hessianVariationOn μ Ω u ≤ c ↔
      ∀ p, IsCc2TestField Ω p → (∀ x, ‖p x‖ ≤ 1) →
        ENNReal.ofReal (∫ x in Ω, u x * matDiv2 p x ∂μ) ≤ c := by
  simp [hessianVariationOn_def]

/-- For locally integrable `u`, Definition 3.1's $C_c^2$ Hessian variation equals the supremum over
smooth compactly supported matrix test fields `𝓓(Ω, EuclideanSpace ℝ (Fin d × Fin d))`. -/
theorem hessianVariationOn_eq_smoothTestSup (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (hu : LocallyIntegrableOn u Ω volume) :
    hessianVariationOn volume Ω u =
      ⨆ (φ : 𝓓(Ω, EuclideanSpace ℝ (Fin d × Fin d))) (_ : ∀ x, ‖φ x‖ ≤ 1),
        ENNReal.ofReal (∫ x in Ω, u x * matDiv2 φ x) := by
  refine le_antisymm (hessianVariationOn_le_iff.mpr fun p hp hp1 ↦ ?_)
    (iSup₂_le fun φ hφ ↦ ofReal_setIntegral_le_hessianVariationOn
      ⟨φ.contDiff.of_le (by simp), φ.hasCompactSupport, φ.tsupport_subset⟩ hφ)
  obtain ⟨g, K, hK, hKΩ, hpK, hgK, hgunif⟩ :=
    exists_smooth_approx_norm_le hp.1 hp.2.1 hp.2.2 hp1
  have hvunif : TendstoUniformly (fun n ↦ matDiv2 (g n)) (matDiv2 p) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    let D : ℝ := (d * d : ℕ) + 1
    have hD : 0 < D := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (Metric.tendstoUniformly_iff.mp (hgunif 2 le_rfl) (ε / D) (div_pos hε hD))
    refine eventually_atTop.mpr ⟨N, fun n hn x ↦ ?_⟩
    rw [dist_comm, dist_eq_norm, matDiv2_eq_iteratedFDeriv_two ((g n).contDiff.of_le (by simp)),
      matDiv2_eq_iteratedFDeriv_two hp.1, ← Finset.sum_sub_distrib]
    have hterm : ∀ ij : Fin d × Fin d,
        ‖(iteratedFDeriv ℝ 2 (g n : _ → _) x
            ![EuclideanSpace.single ij.1 1, EuclideanSpace.single ij.2 1]) ij -
          (iteratedFDeriv ℝ 2 p x
            ![EuclideanSpace.single ij.1 1, EuclideanSpace.single ij.2 1]) ij‖ ≤
          ε / D := fun ij ↦ by
      let m : Fin 2 → EuclideanSpace ℝ (Fin d) :=
        ![EuclideanSpace.single ij.1 1, EuclideanSpace.single ij.2 1]
      have hm : ∏ k : Fin 2, ‖m k‖ = 1 := by
        simp [m, Fin.prod_univ_two, EuclideanSpace.single]
      have h1 := PiLp.norm_apply_le
        ((iteratedFDeriv ℝ 2 (g n : _ → _) x - iteratedFDeriv ℝ 2 p x) m) ij
      have h2 : ‖(iteratedFDeriv ℝ 2 (g n : _ → _) x - iteratedFDeriv ℝ 2 p x) m‖ ≤
          ‖iteratedFDeriv ℝ 2 (g n : _ → _) x - iteratedFDeriv ℝ 2 p x‖ := by
        simpa [hm] using (iteratedFDeriv ℝ 2 (g n : _ → _) x - iteratedFDeriv ℝ 2 p x).le_opNorm m
      exact h1.trans (h2.trans (by simpa [dist_eq_norm, norm_sub_rev] using (hN n hn x).le))
    calc ‖∑ ij : Fin d × Fin d, _‖ ≤ ∑ ij : Fin d × Fin d, _ := norm_sum_le _ _
      _ ≤ ∑ _ij : Fin d × Fin d, (ε / D) := Finset.sum_le_sum fun ij _ ↦ hterm ij
      _ = ((d * d : ℕ) : ℝ) * (ε / D) := by simp
      _ < D * (ε / D) := mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hε hD)
      _ = ε := mul_div_cancel₀ ε hD.ne'
  have hlim := tendsto_setIntegral_mul_of_tendstoUniformly hu hK hKΩ
    (fun n ↦ IsCc2TestField.continuous_matDiv2
      ⟨(g n).contDiff.of_le (by simp), (g n).hasCompactSupport, (g n).tsupport_subset⟩)
    hp.continuous_matDiv2
    (fun n ↦ (tsupport_matDiv2_subset _).trans (hgK n).1)
    ((tsupport_matDiv2_subset _).trans hpK) hvunif
  refine le_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp hlim)
    (Eventually.of_forall fun n ↦ ?_)
  exact le_iSup₂_of_le (g n) (hgK n).2 le_rfl

/-- `hessianVariationOn` vanishes on `0`. -/
@[simp]
theorem hessianVariationOn_zero (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) : hessianVariationOn μ Ω 0 = 0 := by
  simp [hessianVariationOn_def]

/-- `hessianVariationOn` depends only on the `μ.restrict Ω`-a.e. class of `u`. -/
theorem hessianVariationOn_congr_ae {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : u =ᵐ[μ.restrict Ω] v) : hessianVariationOn μ Ω u = hessianVariationOn μ Ω v := by
  simp_rw [hessianVariationOn_def]
  refine iSup_congr fun p ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ congrArg ENNReal.ofReal ?_
  exact integral_congr_ae (h.mono fun x hx ↦ by dsimp only; rw [hx])

/-- `hessianVariationOn` is invariant under negation. -/
@[simp]
theorem hessianVariationOn_neg (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    hessianVariationOn μ Ω (-u) = hessianVariationOn μ Ω u := by
  have key : ∀ w : EuclideanSpace ℝ (Fin d) → ℝ,
      hessianVariationOn μ Ω (-w) ≤ hessianVariationOn μ Ω w := fun w ↦
    hessianVariationOn_le_iff.mpr fun p hp hp1 ↦ by
      have heq : ∫ x in Ω, (-w) x * matDiv2 p x ∂μ =
          ∫ x in Ω, w x * matDiv2 ((-1 : ℝ) • p) x ∂μ :=
        integral_congr_ae (Eventually.of_forall fun x ↦ by
          simp only [Pi.neg_apply, matDiv2_smul]; ring)
      rw [heq]
      exact ofReal_setIntegral_le_hessianVariationOn (hp.smul (-1)) fun x ↦ by
        simpa [norm_smul] using hp1 x
  exact le_antisymm (key u) (by simpa using key (-u))

/-- Positive homogeneity of `hessianVariationOn`. -/
theorem hessianVariationOn_smul_of_nonneg (u : EuclideanSpace ℝ (Fin d) → ℝ) {c : ℝ}
    (hc : 0 ≤ c) :
    hessianVariationOn μ Ω (c • u) = ENNReal.ofReal c * hessianVariationOn μ Ω u := by
  simp_rw [hessianVariationOn_def, ENNReal.mul_iSup]
  refine iSup_congr fun p ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ ?_
  rw [← ENNReal.ofReal_mul hc, ← integral_const_mul]
  congr 2 with x
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- Absolute homogeneity of `hessianVariationOn`. -/
theorem hessianVariationOn_smul (c : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    hessianVariationOn μ Ω (c • u) = ‖c‖ₑ * hessianVariationOn μ Ω u := by
  rw [Real.eNorm_eq_ofReal_abs]
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc, hessianVariationOn_smul_of_nonneg u hc]
  · rw [abs_of_nonpos hc, ← hessianVariationOn_smul_of_nonneg u (neg_nonneg.mpr hc), neg_smul,
      hessianVariationOn_neg]

/-- Subadditivity of `hessianVariationOn` when `u` is locally integrable on `Ω`. -/
theorem hessianVariationOn_add_le {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : LocallyIntegrableOn u Ω μ) :
    hessianVariationOn μ Ω (u + v) ≤ hessianVariationOn μ Ω u + hessianVariationOn μ Ω v := by
  refine hessianVariationOn_le_iff.mpr fun p hp hp1 ↦ ?_
  have hiu : IntegrableOn (fun x ↦ u x * matDiv2 p x) Ω μ := hp.integrableOn_mul_matDiv2 hu
  by_cases hiv : IntegrableOn (fun x ↦ v x * matDiv2 p x) Ω μ
  · have hsplit : ∫ x in Ω, (u + v) x * matDiv2 p x ∂μ =
        (∫ x in Ω, u x * matDiv2 p x ∂μ) + ∫ x in Ω, v x * matDiv2 p x ∂μ := by
      simp_rw [Pi.add_apply, add_mul]
      exact integral_add hiu hiv
    rw [hsplit]
    exact ENNReal.ofReal_add_le.trans (add_le_add (ofReal_setIntegral_le_hessianVariationOn hp hp1)
      (ofReal_setIntegral_le_hessianVariationOn hp hp1))
  · rw [integral_undef fun h ↦ hiv ((h.sub hiu).congr
      (Eventually.of_forall fun x ↦ by simp [add_mul]))]
    simp

/-- Every affine function `x ↦ ⟪v, x⟫_ℝ + c` has zero second-order Hessian variation on `Ω`. -/
@[simp]
theorem hessianVariationOn_affine (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    hessianVariationOn volume Ω (fun x ↦ ⟪v, x⟫_ℝ + c) = 0 := by
  refine le_antisymm (hessianVariationOn_le_iff.mpr fun p hp _ ↦ ?_) zero_le
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ⟪v, x⟫_ℝ + c
  have hf_diff : Differentiable ℝ f := (innerSL ℝ v).differentiable.add (differentiable_const c)
  have hf_fderiv : ∀ x, fderiv ℝ f x = innerSL ℝ v := fun x ↦
    (((innerSL ℝ v).hasFDerivAt.add_const c)).fderiv
  have hterm_int : ∀ ij : Fin d × Fin d,
      ContDiff ℝ 2 (fun y ↦ p y ij) ∧ HasCompactSupport (fun y ↦ p y ij) := fun ij ↦
    ⟨(EuclideanSpace.proj (𝕜 := ℝ) ij).contDiff.comp hp.1,
      hp.2.1.mono fun y hy h0 ↦ hy (by simp [h0])⟩
  have hzero : ∫ x in Ω, f x * matDiv2 p x = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hp.hasCompactSupport_matDiv2.2 h)]]
    simp_rw [matDiv2_def, Finset.mul_sum]
    have hint_ij : ∀ ij : Fin d × Fin d, Integrable (fun x ↦ f x *
        (fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ p y ij) z (EuclideanSpace.single ij.2 1)) x)
          (EuclideanSpace.single ij.1 1)) := fun ij ↦ by
      obtain ⟨hg, hgs⟩ := hterm_int ij
      have hh : ContDiff ℝ 1
          (fun z ↦ fderiv ℝ (fun y ↦ p y ij) z (EuclideanSpace.single ij.2 1)) :=
        (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
      have hhs := hgs.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single ij.2 1)
      exact (hf_diff.continuous.mul ((hh.continuous_fderiv one_ne_zero).clm_apply
        continuous_const)).integrable_of_hasCompactSupport
        (hhs.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single ij.1 1)).mul_left
    have hsum_int : ∀ s : Finset (Fin d × Fin d),
        Integrable (fun x ↦ ∑ ij ∈ s, f x *
          (fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ p y ij) z (EuclideanSpace.single ij.2 1)) x)
            (EuclideanSpace.single ij.1 1)) ∧
        ∫ x, ∑ ij ∈ s, f x *
          (fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ p y ij) z (EuclideanSpace.single ij.2 1)) x)
            (EuclideanSpace.single ij.1 1) =
        ∑ ij ∈ s, ∫ x, f x *
          (fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ p y ij) z (EuclideanSpace.single ij.2 1)) x)
            (EuclideanSpace.single ij.1 1) := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ⟨(hint_ij a).add ih.1, by rw [integral_add (hint_ij a) ih.1, ih.2]⟩
    rw [(hsum_int Finset.univ).2]
    refine Finset.sum_eq_zero fun ij _ ↦ ?_
    obtain ⟨hg, hgs⟩ := hterm_int ij
    let h : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun z ↦ fderiv ℝ (fun y ↦ p y ij) z (EuclideanSpace.single ij.2 1)
    have hh : ContDiff ℝ 1 h := (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    have hhs : HasCompactSupport h := hgs.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single ij.2 1)
    have h_int1 : Integrable (fun x ↦ (fderiv ℝ f x) (EuclideanSpace.single ij.1 1) • h x) := by
      simp_rw [hf_fderiv]
      exact (continuous_const.mul hh.continuous).integrable_of_hasCompactSupport hhs.mul_left
    have h_int2 : Integrable (fun x ↦ f x • (fderiv ℝ h x) (EuclideanSpace.single ij.1 1)) :=
      ((hf_diff.continuous.mul ((hh.continuous_fderiv one_ne_zero).clm_apply
        continuous_const)).integrable_of_hasCompactSupport
        (hhs.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single ij.1 1)).mul_left)
    have h_int3 : Integrable (fun x ↦ f x • h x) :=
      (hf_diff.continuous.mul hh.continuous).integrable_of_hasCompactSupport hhs.mul_left
    have hibp := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume)
      (f := f) (g := h) (v := EuclideanSpace.single ij.1 1)
      h_int1 h_int2 h_int3
      (fun x _ ↦ hf_diff x) (fun x _ ↦ hh.differentiable one_ne_zero x)
    simp only [smul_eq_mul, hf_fderiv, innerSL_apply_apply] at hibp
    rw [hibp, integral_const_mul,
      TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (hg.of_le (by norm_num)) hgs
        (EuclideanSpace.single ij.2 1), mul_zero, neg_zero]
  simp [f, hzero]

/-- Every constant function has zero second-order Hessian variation on `Ω`. -/
@[simp]
theorem hessianVariationOn_const (Ω : Opens (EuclideanSpace ℝ (Fin d))) (c : ℝ) :
    hessianVariationOn volume Ω (fun _ ↦ c) = 0 := by
  simpa using hessianVariationOn_affine Ω 0 c

/-- **$L^1_{\mathrm{loc}}$-lower semicontinuity of `hessianVariationOn`.** -/
theorem hessianVariationOn_le_liminf {ι : Type*} {l : Filter ι}
    {u : ι → EuclideanSpace ℝ (Fin d) → ℝ} {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ∀ᶠ i in l, LocallyIntegrableOn (u i) Ω μ) (hu₀ : LocallyIntegrableOn u₀ Ω μ)
    (h : ∀ K, IsCompact K → K ⊆ Ω →
      Tendsto (fun i ↦ ∫⁻ x in K, ‖u i x - u₀ x‖ₑ ∂μ) l (𝓝 0)) :
    hessianVariationOn μ Ω u₀ ≤ liminf (fun i ↦ hessianVariationOn μ Ω (u i)) l := by
  obtain rfl | hl := l.eq_or_neBot
  · simp
  refine hessianVariationOn_le_iff.mpr fun p hp hp1 ↦ ?_
  have htend := tendsto_setIntegral_mul_of_locallyIntegrableOn hu hu₀
    hp.continuous_matDiv2 hp.hasCompactSupport_matDiv2.1 hp.hasCompactSupport_matDiv2.2 h
  rw [← ((ENNReal.continuous_ofReal.tendsto _).comp htend).liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun i ↦
    ofReal_setIntegral_le_hessianVariationOn hp hp1)

end SecondOrderVariation

end Papers.arxiv_1605_09116
