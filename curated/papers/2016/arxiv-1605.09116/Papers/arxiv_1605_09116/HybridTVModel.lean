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

public import Papers.arxiv_1605_09116.WeightedVariations
public import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Box-Constrained Hybrid Total Variation Model

Formalization under standard Lean axioms of the classical and distributional box-constrained
hybrid total variation energies (Eqs. `(3.8)`, `(3.9)`), the box indicator (Eq. `(3.10)`), and
the indicator-penalized formulation (Eq. `(3.11)`) from Section 3.1 (lines 184–239) of Baoli Shi,
Zhi-Feng Pang, and Jing Xu, *Image segmentation based on the hybrid total variation model and the
K-means clustering strategy* (`arXiv:1605.09116v1`).

## Main declarations

- `Papers.arxiv_1605_09116.DomainL2`: the real $L^2(\Omega)$ Hilbert space.
- `Papers.arxiv_1605_09116.IsBoxAdmissible`,
  `Papers.arxiv_1605_09116.boxConstraintIndicator`: box-admissible class
  $\mathcal{D} = [0, \iota]$ and its $\{0, \infty\}$-valued indicator $\delta_{\mathcal{D}}$
  (Eq. `(3.10)`).
- `Papers.arxiv_1605_09116.hybridTVDataFidelity`,
  `Papers.arxiv_1605_09116.classicalGradVec`, `Papers.arxiv_1605_09116.classicalHessianMat`,
  `Papers.arxiv_1605_09116.classicalHybridTVEnergy`: classical $W^{2,1}(\Omega)$ hybrid total
  variation objective (Eq. `(3.8)`).
- `Papers.arxiv_1605_09116.hybridTVEnergy`,
  `Papers.arxiv_1605_09116.hybridTVEnergy_le_classicalHybridTVEnergy`: distributional hybrid
  total variation relaxation (Eq. `(3.9)`) and its upper bound by the classical energy on $C^2$
  functions.
- `Papers.arxiv_1605_09116.hybridTVPenalizedEnergy`,
  `Papers.arxiv_1605_09116.isMinOn_hybridTVEnergy_iff_forall_penalized_le`:
  indicator-penalized unconstrained objective (Eq. `(3.11)`) and minimizer equivalence with
  Eq. `(3.9)`.

## Source correspondence

Anchored to `arXiv:1605.09116v1`, Section 3.1 (lines 184–239): Eqs. `(3.8)`, `(3.9)`, `(3.10)`,
and `(3.11)`.
-/

public section

namespace Papers.arxiv_1605_09116

open Set TopologicalSpace Filter MeasureTheory TauCeti ContinuousLinearMap
open scoped ENNReal NNReal Topology BigOperators InnerProductSpace RealInnerProductSpace

local notation "Euc" => EuclideanSpace ℝ

/-! ### Hybrid TV energies (Eqs. `(3.8)`, `(3.9)`, `(3.10)`, `(3.11)`) -/

section HybridTVModel

variable {d : ℕ} {Ω : Opens (Euc (Fin d))}

/-- Real $L^2(\Omega)$ Hilbert space on `Ω : Opens (EuclideanSpace ℝ (Fin d))`. -/
abbrev DomainL2 (Ω : Opens (Euc (Fin d))) : Type :=
  Lp ℝ 2 (volume.restrict (Ω : Set (Euc (Fin d))))

/-- Box-constrained admissible class $\mathcal{D}$ (Eqs. `(3.8)`, `(3.9)`, `(3.10)`). -/
def IsBoxAdmissible (Ω : Opens (Euc (Fin d))) (ι : ℝ) (g : Euc (Fin d) → ℝ) : Prop :=
  AEStronglyMeasurable g (volume.restrict (Ω : Set (Euc (Fin d)))) ∧
    ∀ᵐ x ∂volume.restrict (Ω : Set (Euc (Fin d))), g x ∈ Set.Icc 0 ι

/-- Characterization of `IsBoxAdmissible`. -/
@[simp] theorem isBoxAdmissible_iff {ι : ℝ} {g : Euc (Fin d) → ℝ} :
    IsBoxAdmissible Ω ι g ↔
      AEStronglyMeasurable g (volume.restrict (Ω : Set (Euc (Fin d)))) ∧
        ∀ᵐ x ∂volume.restrict (Ω : Set (Euc (Fin d))), g x ∈ Set.Icc 0 ι := by rfl

/-- Measurability extracted from `IsBoxAdmissible`. -/
theorem IsBoxAdmissible.aestronglyMeasurable {ι : ℝ} {g : Euc (Fin d) → ℝ}
    (hg : IsBoxAdmissible Ω ι g) :
    AEStronglyMeasurable g (volume.restrict (Ω : Set (Euc (Fin d)))) := hg.1

/-- Almost-everywhere `[0, ι]` range extracted from `IsBoxAdmissible`. -/
theorem IsBoxAdmissible.ae_mem {ι : ℝ} {g : Euc (Fin d) → ℝ} (hg : IsBoxAdmissible Ω ι g) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (Euc (Fin d))), g x ∈ Set.Icc 0 ι := hg.2

/-- The zero function is box-admissible whenever `0 ≤ ι`. -/
theorem IsBoxAdmissible.zero {ι : ℝ} (hι : 0 ≤ ι) :
    IsBoxAdmissible Ω ι (0 : Euc (Fin d) → ℝ) :=
  ⟨aestronglyMeasurable_zero, Eventually.of_forall fun _ ↦ ⟨le_rfl, hι⟩⟩

/-- `IsBoxAdmissible` is invariant under `volume.restrict Ω`-a.e. equality. -/
theorem isBoxAdmissible_congr_ae {ι : ℝ} {g₁ g₂ : Euc (Fin d) → ℝ}
    (h : g₁ =ᵐ[volume.restrict (Ω : Set (Euc (Fin d)))] g₂) :
    IsBoxAdmissible Ω ι g₁ ↔ IsBoxAdmissible Ω ι g₂ :=
  ⟨fun hg ↦ ⟨hg.1.congr h, hg.2.mp (h.mono fun _ hx hm ↦ hx ▸ hm)⟩,
    fun hg ↦ ⟨hg.1.congr h.symm, hg.2.mp (h.symm.mono fun _ hx hm ↦ hx ▸ hm)⟩⟩

/-- Convex combinations preserve `IsBoxAdmissible`. -/
theorem IsBoxAdmissible.convexCombo {ι a b : ℝ} {g₁ g₂ : Euc (Fin d) → ℝ}
    (hg₁ : IsBoxAdmissible Ω ι g₁) (hg₂ : IsBoxAdmissible Ω ι g₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsBoxAdmissible Ω ι (a • g₁ + b • g₂) :=
  ⟨(hg₁.1.const_smul a).add (hg₂.1.const_smul b),
    (hg₁.2.and hg₂.2).mono fun _ ⟨h1, h2⟩ ↦ (convex_Icc 0 ι) h1 h2 ha hb hab⟩

/-- Every box-admissible function lies in $L^\infty(\Omega)$. -/
theorem IsBoxAdmissible.memLp_top {ι : ℝ} {g : Euc (Fin d) → ℝ} (hg : IsBoxAdmissible Ω ι g) :
    MemLp g ⊤ (volume.restrict (Ω : Set (Euc (Fin d)))) :=
  memLp_top_of_bound hg.1 ι (hg.2.mono fun _ hx ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2)

/-- On a bounded open set `Ω`, $L^\infty(\Omega)$ functions belong to $L^2(\Omega)$. -/
theorem memLp_two_of_memLp_top (hbdd : Bornology.IsBounded (Ω : Set (Euc (Fin d))))
    {g : Euc (Fin d) → ℝ} (hg : MemLp g ⊤ (volume.restrict (Ω : Set (Euc (Fin d))))) :
    MemLp g 2 (volume.restrict (Ω : Set (Euc (Fin d)))) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Euc (Fin d)))) :=
    ⟨by simpa using hbdd.measure_lt_top (μ := volume)⟩
  exact hg.mono_exponent le_top

/-- On a bounded open set `Ω`, $L^\infty(\Omega)$ functions are integrable on `Ω`. -/
theorem integrableOn_of_memLp_top (hbdd : Bornology.IsBounded (Ω : Set (Euc (Fin d))))
    {g : Euc (Fin d) → ℝ} (hg : MemLp g ⊤ (volume.restrict (Ω : Set (Euc (Fin d))))) :
    IntegrableOn g Ω volume := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Euc (Fin d)))) :=
    ⟨by simpa using hbdd.measure_lt_top (μ := volume)⟩
  exact memLp_one_iff_integrable.mp (hg.mono_exponent le_top)

/-- Box constraint indicator $\delta_{\mathcal{D}}(g) \in \{0, \infty\}$ (Eq. `(3.10)`). -/
noncomputable def boxConstraintIndicator (Ω : Opens (Euc (Fin d))) (ι : ℝ)
    (g : Euc (Fin d) → ℝ) : ℝ≥0∞ := by
  classical exact if IsBoxAdmissible Ω ι g then 0 else ⊤

/-- `boxConstraintIndicator` vanishes on box-admissible functions. -/
theorem boxConstraintIndicator_of_isBoxAdmissible {ι : ℝ} {g : Euc (Fin d) → ℝ}
    (hg : IsBoxAdmissible Ω ι g) : boxConstraintIndicator Ω ι g = 0 := by
  rw [boxConstraintIndicator]; split_ifs; rfl

/-- `boxConstraintIndicator` equals `⊤` outside the box-admissible class. -/
theorem boxConstraintIndicator_of_not_isBoxAdmissible {ι : ℝ} {g : Euc (Fin d) → ℝ}
    (hg : ¬ IsBoxAdmissible Ω ι g) : boxConstraintIndicator Ω ι g = ⊤ := by
  rw [boxConstraintIndicator]; split_ifs; rfl

/-- Squared $L^2(\Omega)$ data-fitting functional $\|f - \mathcal{A} g\|_{L^2(\Omega)}^2$. -/
noncomputable def hybridTVDataFidelity (Ω : Opens (Euc (Fin d))) (A : DomainL2 Ω →L[ℝ] DomainL2 Ω)
    (f g : Euc (Fin d) → ℝ) : ℝ≥0∞ := by
  classical
  exact if hf : MemLp f 2 (volume.restrict (Ω : Set (Euc (Fin d)))) then
    if hg : MemLp g 2 (volume.restrict (Ω : Set (Euc (Fin d)))) then
      ENNReal.ofReal (‖hf.toLp f - A (hg.toLp g)‖ ^ 2)
    else ⊤
  else ⊤

/-- Explicit value of `hybridTVDataFidelity` for $L^2(\Omega)$ inputs `f` and `g`. -/
theorem hybridTVDataFidelity_eq_of_memLp (A : DomainL2 Ω →L[ℝ] DomainL2 Ω) {f g : Euc (Fin d) → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ω : Set (Euc (Fin d)))))
    (hg : MemLp g 2 (volume.restrict (Ω : Set (Euc (Fin d))))) :
    hybridTVDataFidelity Ω A f g = ENNReal.ofReal (‖hf.toLp f - A (hg.toLp g)‖ ^ 2) := by
  simp [hybridTVDataFidelity, hf, hg]

/-- `hybridTVDataFidelity` equals $\int_\Omega (f(x) - (\mathcal{A}g)(x))^2\,dx$
on $L^2(\Omega)$. -/
theorem hybridTVDataFidelity_toReal_eq_setIntegral (A : DomainL2 Ω →L[ℝ] DomainL2 Ω)
    {f g : Euc (Fin d) → ℝ} (hf : MemLp f 2 (volume.restrict (Ω : Set (Euc (Fin d)))))
    (hg : MemLp g 2 (volume.restrict (Ω : Set (Euc (Fin d))))) :
    (hybridTVDataFidelity Ω A f g).toReal = ∫ x in Ω, (f x - (A (hg.toLp g)) x) ^ 2 := by
  rw [hybridTVDataFidelity_eq_of_memLp A hf hg, ENNReal.toReal_ofReal (sq_nonneg _),
    ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (hf.toLp f) (A (hg.toLp g)), hf.coeFn_toLp] with x hsub hfx
  simp only [RCLike.inner_apply, conj_trivial]; rw [hsub, Pi.sub_apply, hfx, sq]

/-- `hybridTVDataFidelity` is invariant under `volume.restrict Ω`-a.e. equality. -/
theorem hybridTVDataFidelity_congr_ae (A : DomainL2 Ω →L[ℝ] DomainL2 Ω)
    {f g₁ g₂ : Euc (Fin d) → ℝ} (h : g₁ =ᵐ[volume.restrict (Ω : Set (Euc (Fin d)))] g₂) :
    hybridTVDataFidelity Ω A f g₁ = hybridTVDataFidelity Ω A f g₂ := by
  by_cases hf : MemLp f 2 (volume.restrict (Ω : Set (Euc (Fin d))))
  · by_cases hg₁ : MemLp g₁ 2 (volume.restrict (Ω : Set (Euc (Fin d))))
    · have hg₂ := hg₁.ae_eq h
      simp [hybridTVDataFidelity, hf, hg₁, hg₂, MemLp.toLp_congr hg₁ hg₂ h]
    · have hg₂ : ¬ MemLp g₂ 2 (volume.restrict (Ω : Set _)) :=
        fun hg₂ ↦ hg₁ (hg₂.ae_eq h.symm)
      simp [hybridTVDataFidelity, hf, hg₁, hg₂]
  · simp [hybridTVDataFidelity, hf]

/-- Classical pointwise gradient vector $(\partial_{x_i} g(x))_{i=1}^d$. -/
noncomputable def classicalGradVec (g : Euc (Fin d) → ℝ) (x : Euc (Fin d)) : Euc (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ fderiv ℝ g x (EuclideanSpace.single i 1)

/-- Classical pointwise Hessian matrix $(\partial_{x_j}\partial_{x_i} g(x))_{i,j=1}^d$. -/
noncomputable def classicalHessianMat (g : Euc (Fin d) → ℝ) (x : Euc (Fin d)) :
    Euc (Fin d × Fin d) :=
  WithLp.toLp 2 fun ij : Fin d × Fin d ↦
    fderiv ℝ (fun z ↦ fderiv ℝ g z (EuclideanSpace.single ij.1 1)) x
      (EuclideanSpace.single ij.2 1)

/-- Classical $W^{2,1}(\Omega)$ hybrid total variation objective (Eq. `(3.8)`, lines 184–188). -/
noncomputable def classicalHybridTVEnergy (Ω : Opens (Euc (Fin d)))
    (A : DomainL2 Ω →L[ℝ] DomainL2 Ω) (f ω : Euc (Fin d) → ℝ) (lam γ : ℝ)
    (g : Euc (Fin d) → ℝ) : ℝ≥0∞ :=
  hybridTVDataFidelity Ω A f g +
    ENNReal.ofReal lam * (∫⁻ x in Ω, ENNReal.ofReal ((1 - ω x) * ‖classicalHessianMat g x‖)) +
    ENNReal.ofReal γ * (∫⁻ x in Ω, ENNReal.ofReal (ω x * ‖classicalGradVec g x‖))

/-- Distributional hybrid total variation energy (Eq. `(3.9)`, lines 218–221). -/
noncomputable def hybridTVEnergy (Ω : Opens (Euc (Fin d))) (A : DomainL2 Ω →L[ℝ] DomainL2 Ω)
    (f ω : Euc (Fin d) → ℝ) (lam γ : ℝ) (g : Euc (Fin d) → ℝ) : ℝ≥0∞ :=
  hybridTVDataFidelity Ω A f g +
    ENNReal.ofReal lam * weightedHessianVariationOn volume Ω (fun x ↦ 1 - ω x) g +
    ENNReal.ofReal γ * weightedTotalVariationOn volume Ω ω g

/-- Definition unfolding lemma for `hybridTVEnergy`. -/
theorem hybridTVEnergy_def (Ω : Opens (Euc (Fin d))) (A : DomainL2 Ω →L[ℝ] DomainL2 Ω)
    (f ω : Euc (Fin d) → ℝ) (lam γ : ℝ) (g : Euc (Fin d) → ℝ) :
    hybridTVEnergy Ω A f ω lam γ g =
      hybridTVDataFidelity Ω A f g +
        ENNReal.ofReal lam * weightedHessianVariationOn volume Ω (fun x ↦ 1 - ω x) g +
        ENNReal.ofReal γ * weightedTotalVariationOn volume Ω ω g := by rfl

/-- `hybridTVEnergy` is invariant under `volume.restrict Ω`-a.e. equality. -/
theorem hybridTVEnergy_congr_ae (A : DomainL2 Ω →L[ℝ] DomainL2 Ω) {f ω g₁ g₂ : Euc (Fin d) → ℝ}
    {lam γ : ℝ} (h : g₁ =ᵐ[volume.restrict (Ω : Set (Euc (Fin d)))] g₂) :
    hybridTVEnergy Ω A f ω lam γ g₁ = hybridTVEnergy Ω A f ω lam γ g₂ := by
  rw [hybridTVEnergy_def, hybridTVEnergy_def, hybridTVDataFidelity_congr_ae A h,
    weightedHessianVariationOn_congr_ae h, weightedTotalVariationOn_congr_ae h]

private lemma integral_univ_sum {ι : Type*} [Fintype ι] {f : ι → Euc (Fin d) → ℝ}
    (hf : ∀ i, Integrable (f i)) : ∫ x, ∑ i, f i x = ∑ i, ∫ x, f i x := by
  classical
  have h : ∀ s : Finset ι, (Integrable fun x ↦ ∑ i ∈ s, f i x) ∧
      ∫ x, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x, f i x := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ⟨(hf a).add ih.1, by rw [integral_add (hf a) ih.1, ih.2]⟩
  exact (h Finset.univ).2

private lemma ibp_compactSupport {f ψ : Euc (Fin d) → ℝ} (hf : ContDiff ℝ 1 f)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (v : Euc (Fin d)) :
    Integrable (fun x ↦ f x * fderiv ℝ ψ x v) ∧
      Integrable (fun x ↦ ψ x * fderiv ℝ f x v) ∧
      ∫ x, f x * fderiv ℝ ψ x v = -∫ x, ψ x * fderiv ℝ f x v := by
  have hi1 : Integrable (fun x ↦ f x • fderiv ℝ ψ x v) :=
    (hf.continuous.mul ((hψ.continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport (hψc.fderiv_apply (𝕜 := ℝ) v).mul_left
  have hi2 : Integrable (fun x ↦ fderiv ℝ f x v • ψ x) :=
    (((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      hψ.continuous).integrable_of_hasCompactSupport hψc.mul_left
  have hi3 : Integrable (fun x ↦ f x • ψ x) :=
    (hf.continuous.mul hψ.continuous).integrable_of_hasCompactSupport hψc.mul_left
  have hibp := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume)
    (f := f) (g := ψ) (v := v) hi2 hi1 hi3
    (fun x _ ↦ hf.differentiable one_ne_zero x) (fun x _ ↦ hψ.differentiable one_ne_zero x)
  have hi2' : Integrable (fun x ↦ ψ x * fderiv ℝ f x v) :=
    hi2.congr (Eventually.of_forall fun _ ↦ by dsimp only [smul_eq_mul]; rw [mul_comm])
  simp only [smul_eq_mul] at hibp
  exact ⟨hi1, hi2', hibp.trans (congrArg Neg.neg (integral_congr_ae
    (Eventually.of_forall fun _ ↦ by dsimp only; rw [mul_comm])))⟩

private lemma enorm_setIntegral_inner_le {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {M p : Euc (Fin d) → F} {w : Euc (Fin d) → ℝ}
    (hpw : ∀ x ∈ (Ω : Set _), ‖p x‖ ≤ w x) :
    ‖∫ x in Ω, ⟪M x, p x⟫_ℝ‖ₑ ≤ ∫⁻ x in Ω, ENNReal.ofReal (w x * ‖M x‖) :=
  (eNorm_integral_le_lintegral_eNorm _).trans <| lintegral_mono_ae <|
    (ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ by
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal ((abs_real_inner_le_norm _ _).trans
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hpw x hx) (norm_nonneg _)))

/-- Distributional relaxation inequality (Eq. `(3.8)` → Eq. `(3.9)`, lines 185–189): on $C^2$
functions `g`, `hybridTVEnergy` is bounded above by `classicalHybridTVEnergy`. -/
theorem hybridTVEnergy_le_classicalHybridTVEnergy (A : DomainL2 Ω →L[ℝ] DomainL2 Ω)
    {f ω g : Euc (Fin d) → ℝ} {lam γ : ℝ} (hg : ContDiff ℝ 2 g) :
    hybridTVEnergy Ω A f ω lam γ g ≤ classicalHybridTVEnergy Ω A f ω lam γ g := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  refine add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ zero_le))
    (mul_le_mul_of_nonneg_left ?_ zero_le)
  · refine weightedHessianVariationOn_le_iff.mpr fun p hp hpw ↦ ?_
    obtain ⟨hpc, hps, _⟩ := isCc2TestField_iff.mp hp
    have hibp :
        ∫ x in Ω, g x * matDiv2 p x = ∫ x in Ω, ⟪classicalHessianMat g x, p x⟫_ℝ := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hp.hasCompactSupport_matDiv2.2 h)],
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          simp [hp.eq_zero_of_notMem hx]]
      simp_rw [matDiv2_def, Finset.mul_sum, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct, classicalHessianMat]
      have hterm (ij : Fin d × Fin d) :
          Integrable (fun x ↦ g x * fderiv ℝ (fun z ↦
            fderiv ℝ (fun y ↦ p y ij) z (EuclideanSpace.single ij.2 1)) x
              (EuclideanSpace.single ij.1 1)) ∧
          Integrable (fun x ↦ p x ij * fderiv ℝ (fun z ↦
            fderiv ℝ g z (EuclideanSpace.single ij.1 1)) x
              (EuclideanSpace.single ij.2 1)) ∧
          ∫ x, g x * fderiv ℝ (fun z ↦
            fderiv ℝ (fun y ↦ p y ij) z (EuclideanSpace.single ij.2 1)) x
              (EuclideanSpace.single ij.1 1) =
          ∫ x, p x ij * fderiv ℝ (fun z ↦
            fderiv ℝ g z (EuclideanSpace.single ij.1 1)) x
              (EuclideanSpace.single ij.2 1) := by
        have hp_ij : ContDiff ℝ 2 (fun y ↦ p y ij) :=
          (ContinuousLinearMap.contDiff (EuclideanSpace.proj (𝕜 := ℝ) ij)).comp hpc
        have hps_ij : HasCompactSupport (fun y ↦ p y ij) :=
          hps.mono fun _ hy h0 ↦ hy (by simp [h0])
        have s1 := ibp_compactSupport hg1
          ((hp_ij.fderiv_right (m := 1) (by norm_num)).clm_apply
            (contDiff_const (c := EuclideanSpace.single ij.2 (1 : ℝ))))
          (hps_ij.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single ij.2 1))
          (EuclideanSpace.single ij.1 1)
        have s2 := ibp_compactSupport (f := fun z ↦ fderiv ℝ g z (EuclideanSpace.single ij.1 1))
          ((hg.fderiv_right (m := 1) (by norm_num)).clm_apply
            (contDiff_const (c := EuclideanSpace.single ij.1 (1 : ℝ))))
          (hp_ij.of_le (by norm_num)) hps_ij (EuclideanSpace.single ij.2 1)
        exact ⟨s1.1, s2.2.1, (s1.2.2.trans (congrArg Neg.neg (integral_congr_ae
          (Eventually.of_forall fun _ ↦ mul_comm _ _)))).trans (by rw [s2.2.2, neg_neg])⟩
      rw [integral_univ_sum fun ij ↦ (hterm ij).1, integral_univ_sum fun ij ↦ (hterm ij).2.1]
      exact Finset.sum_congr rfl fun ij _ ↦ (hterm ij).2.2
    rw [hibp]
    have hle :
        ENNReal.ofReal (∫ x in Ω, ⟪classicalHessianMat g x, p x⟫_ℝ) ≤
          ‖∫ x in Ω, ⟪classicalHessianMat g x, p x⟫_ℝ‖ₑ := by
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    exact hle.trans (enorm_setIntegral_inner_le hpw)
  · refine weightedTotalVariationOn_le_iff.mpr fun p hp hpw ↦ ?_
    obtain ⟨hpc, hps, _⟩ := isCc1TestField_iff.mp hp
    have hibp :
        ∫ x in Ω, g x * vecDivergence p x = -∫ x in Ω, ⟪classicalGradVec g x, p x⟫_ℝ := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          simp [image_eq_zero_of_notMem_tsupport fun h ↦
            hx (hp.hasCompactSupport_vecDivergence.2 h)],
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          simp [hp.eq_zero_of_notMem hx]]
      simp_rw [vecDivergence_def, Finset.mul_sum, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, dotProduct, classicalGradVec]
      have hterm (i : Fin d) :
          Integrable (fun x ↦ g x * fderiv ℝ (fun y ↦ p y i) x (EuclideanSpace.single i 1)) ∧
          Integrable (fun x ↦ p x i * fderiv ℝ g x (EuclideanSpace.single i 1)) ∧
          ∫ x, g x * fderiv ℝ (fun y ↦ p y i) x (EuclideanSpace.single i 1) =
            -∫ x, p x i * fderiv ℝ g x (EuclideanSpace.single i 1) := by
        have hp_i : ContDiff ℝ 1 (fun y ↦ p y i) :=
          (ContinuousLinearMap.contDiff (EuclideanSpace.proj (𝕜 := ℝ) i)).comp hpc
        exact ibp_compactSupport hg1 hp_i (hps.mono fun _ hy h0 ↦ hy (by simp [h0]))
          (EuclideanSpace.single i 1)
      rw [integral_univ_sum fun i ↦ (hterm i).1, integral_univ_sum fun i ↦ (hterm i).2.1,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (hterm i).2.2
    rw [hibp]
    have hle :
        ENNReal.ofReal (-∫ x in Ω, ⟪classicalGradVec g x, p x⟫_ℝ) ≤
          ‖∫ x in Ω, ⟪classicalGradVec g x, p x⟫_ℝ‖ₑ := by
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (neg_le_abs _)
    exact hle.trans (enorm_setIntegral_inner_le hpw)

/-- Indicator-penalized unconstrained hybrid TV objective (Eq. `(3.11)`, lines 236–239). -/
noncomputable def hybridTVPenalizedEnergy (Ω : Opens (Euc (Fin d)))
    (A : DomainL2 Ω →L[ℝ] DomainL2 Ω) (f ω : Euc (Fin d) → ℝ) (lam γ ι : ℝ)
    (g : Euc (Fin d) → ℝ) : ℝ≥0∞ :=
  hybridTVEnergy Ω A f ω lam γ g + boxConstraintIndicator Ω ι g

/-- Definition unfolding lemma for `hybridTVPenalizedEnergy`. -/
theorem hybridTVPenalizedEnergy_def (Ω : Opens (Euc (Fin d))) (A : DomainL2 Ω →L[ℝ] DomainL2 Ω)
    (f ω : Euc (Fin d) → ℝ) (lam γ ι : ℝ) (g : Euc (Fin d) → ℝ) :
    hybridTVPenalizedEnergy Ω A f ω lam γ ι g =
      hybridTVEnergy Ω A f ω lam γ g + boxConstraintIndicator Ω ι g := by rfl

/-- Exact minimizer equivalence between constrained Eq. `(3.9)` and unconstrained Eq. `(3.11)`. -/
theorem isMinOn_hybridTVEnergy_iff_forall_penalized_le (A : DomainL2 Ω →L[ℝ] DomainL2 Ω)
    {f ω gStar : Euc (Fin d) → ℝ} {lam γ ι : ℝ}
    (hf : MemLp f 2 (volume.restrict (Ω : Set (Euc (Fin d))))) (hι : 0 ≤ ι) :
    (IsBoxAdmissible Ω ι gStar ∧
        IsMinOn (hybridTVEnergy Ω A f ω lam γ) {g | IsBoxAdmissible Ω ι g} gStar) ↔
      ∀ g, hybridTVPenalizedEnergy Ω A f ω lam γ ι gStar ≤
        hybridTVPenalizedEnergy Ω A f ω lam γ ι g := by
  constructor
  · rintro ⟨hadm, hmin⟩ g
    by_cases hg : IsBoxAdmissible Ω ι g
    · rw [hybridTVPenalizedEnergy_def, hybridTVPenalizedEnergy_def,
        boxConstraintIndicator_of_isBoxAdmissible hadm,
        boxConstraintIndicator_of_isBoxAdmissible hg, add_zero, add_zero]
      exact hmin hg
    · rw [hybridTVPenalizedEnergy_def, hybridTVPenalizedEnergy_def,
        boxConstraintIndicator_of_not_isBoxAdmissible hg, add_top]
      exact le_top
  · intro hpen
    have hstar_lt : hybridTVPenalizedEnergy Ω A f ω lam γ ι gStar < ⊤ := by
      refine (hpen 0).trans_lt ?_
      rw [hybridTVPenalizedEnergy_def,
        boxConstraintIndicator_of_isBoxAdmissible (IsBoxAdmissible.zero hι), add_zero,
        hybridTVEnergy_def, hybridTVDataFidelity_eq_of_memLp A hf MemLp.zero]
      simp
    have hadm : IsBoxAdmissible Ω ι gStar := by
      by_contra hnot
      rw [hybridTVPenalizedEnergy_def, boxConstraintIndicator_of_not_isBoxAdmissible hnot,
        add_top] at hstar_lt
      exact lt_irrefl ⊤ hstar_lt
    refine ⟨hadm, fun g hg ↦ ?_⟩
    have hle := hpen g
    rwa [hybridTVPenalizedEnergy_def, hybridTVPenalizedEnergy_def,
      boxConstraintIndicator_of_isBoxAdmissible hadm,
      boxConstraintIndicator_of_isBoxAdmissible hg, add_zero, add_zero] at hle

end HybridTVModel

end Papers.arxiv_1605_09116
