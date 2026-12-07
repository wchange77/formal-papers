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

public import Papers.arxiv_1605_09116.BV2Space

/-!
# Spatially Weighted First- and Second-Order Distributional Variations

Formalization under standard Lean axioms of the spatially weighted first-order and second-order
distributional variations $\int_\Omega w(x)\,|Du|$ and $\int_\Omega w(x)\,|D^2 u|$ from
Section 3.1 (Eq. `(3.9)`, lines 218–221) of Baoli Shi, Zhi-Feng Pang, and Jing Xu, *Image
segmentation based on the hybrid total variation model and the K-means clustering strategy*
(`arXiv:1605.09116v1`).

## Main declarations

- `Papers.arxiv_1605_09116.weightedTotalVariationOn`,
  `Papers.arxiv_1605_09116.weightedHessianVariationOn`: weighted distributional variations
  $\int_\Omega w\,|Du|$ and $\int_\Omega w\,|D^2 u|$ over admissible $C_c^1(\Omega)$ and
  $C_c^2(\Omega)$ test fields bounded pointwise by $w$.
- `Papers.arxiv_1605_09116.ofReal_mul_totalVariationOn_le_weighted`,
  `Papers.arxiv_1605_09116.ofReal_mul_hessianVariationOn_le_weighted`,
  `Papers.arxiv_1605_09116.weightedTotalVariationOn_le_ofReal_mul`,
  `Papers.arxiv_1605_09116.weightedHessianVariationOn_le_ofReal_mul`: upper and lower
  comparison bounds against unweighted total and Hessian variations under uniform weight bounds.
- `Papers.arxiv_1605_09116.weightedTotalVariationOn_le_liminf`,
  `Papers.arxiv_1605_09116.weightedHessianVariationOn_le_liminf`:
  $L^1_{\mathrm{loc}}(\Omega)$ lower semicontinuity of both weighted variations.

## Source correspondence

Anchored to `arXiv:1605.09116v1`, Section 3.1 (Eq. `(3.9)`, lines 218–221).
-/

public section

namespace Papers.arxiv_1605_09116

open Set TopologicalSpace Filter MeasureTheory TauCeti ContinuousLinearMap
open scoped ENNReal NNReal Topology BigOperators

local notation "Euc" => EuclideanSpace ℝ

/-! ### Spatially weighted first- and second-order distributional variations -/

section WeightedVariations

variable {d : ℕ} {μ : Measure (Euc (Fin d))} {Ω : Opens (Euc (Fin d))}

private noncomputable def weightedPairingSup {F : Type*} [NormedAddCommGroup F]
    (μ : Measure (Euc (Fin d))) (Ω : Opens (Euc (Fin d))) (P : (Euc (Fin d) → F) → Prop)
    (D : (Euc (Fin d) → F) → Euc (Fin d) → ℝ) (w u : Euc (Fin d) → ℝ) : ℝ≥0∞ :=
  ⨆ (p : Euc (Fin d) → F) (_ : P p) (_ : ∀ x ∈ (Ω : Set (Euc (Fin d))), ‖p x‖ ≤ w x),
    ENNReal.ofReal (∫ x in Ω, u x * D p x ∂μ)

private lemma weightedPairingSup_congr_ae {F : Type*} [NormedAddCommGroup F]
    {P : (Euc (Fin d) → F) → Prop} {D : (Euc (Fin d) → F) → Euc (Fin d) → ℝ}
    {w u v : Euc (Fin d) → ℝ} (h : u =ᵐ[μ.restrict Ω] v) :
    weightedPairingSup μ Ω P D w u = weightedPairingSup μ Ω P D w v :=
  iSup_congr fun _ ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ congrArg ENNReal.ofReal
    (integral_congr_ae (h.mono fun _ hx ↦ by dsimp only; rw [hx]))

private lemma weightedPairingSup_smul_of_nonneg {F : Type*} [NormedAddCommGroup F]
    {P : (Euc (Fin d) → F) → Prop} {D : (Euc (Fin d) → F) → Euc (Fin d) → ℝ}
    (w u : Euc (Fin d) → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    weightedPairingSup μ Ω P D w (c • u) = ENNReal.ofReal c * weightedPairingSup μ Ω P D w u := by
  simp_rw [weightedPairingSup, ENNReal.mul_iSup]
  refine iSup_congr fun _ ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ ?_
  rw [← ENNReal.ofReal_mul hc, ← integral_const_mul]
  congr 2 with x; simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

private lemma weightedPairingSup_add_le {F : Type*} [NormedAddCommGroup F]
    {P : (Euc (Fin d) → F) → Prop} {D : (Euc (Fin d) → F) → Euc (Fin d) → ℝ}
    {w u v : Euc (Fin d) → ℝ} (hint : ∀ p, P p → IntegrableOn (fun x ↦ u x * D p x) Ω μ) :
    weightedPairingSup μ Ω P D w (u + v) ≤
      weightedPairingSup μ Ω P D w u + weightedPairingSup μ Ω P D w v := by
  refine iSup₂_le fun p hp ↦ iSup_le fun hpw ↦ ?_
  have hiu := hint p hp
  by_cases hiv : IntegrableOn (fun x ↦ v x * D p x) Ω μ
  · simp_rw [Pi.add_apply, add_mul]; rw [integral_add hiu hiv]
    exact ENNReal.ofReal_add_le.trans (add_le_add
      (le_iSup₂_of_le p hp (le_iSup_of_le hpw le_rfl))
      (le_iSup₂_of_le p hp (le_iSup_of_le hpw le_rfl)))
  · rw [integral_undef fun h ↦ hiv ((h.sub hiu).congr
      (Eventually.of_forall fun _ ↦ by simp [add_mul]))]; simp

private lemma weightedPairingSup_scale_bounds {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {P : (Euc (Fin d) → F) → Prop} {D : (Euc (Fin d) → F) → Euc (Fin d) → ℝ}
    (hsmul : ∀ {p}, P p → ∀ c : ℝ, P (c • p))
    (hout : ∀ {p x}, P p → x ∉ (Ω : Set (Euc (Fin d))) → p x = 0)
    (hD0 : D 0 = 0) (hDsmul : ∀ c p x, D (c • p) x = c * D p x) :
    (∀ {w u : Euc (Fin d) → ℝ} {c : ℝ}, 0 ≤ c → (∀ x ∈ (Ω : Set _), c ≤ w x) →
      ENNReal.ofReal c *
        (⨆ (q : _ → F) (_ : P q) (_ : ∀ x, ‖q x‖ ≤ 1),
          ENNReal.ofReal (∫ x in Ω, u x * D q x ∂μ)) ≤
        weightedPairingSup μ Ω P D w u) ∧
    (∀ {w u : Euc (Fin d) → ℝ} {C : ℝ}, 0 ≤ C → (∀ x ∈ (Ω : Set _), w x ≤ C) →
      weightedPairingSup μ Ω P D w u ≤ ENNReal.ofReal C *
        (⨆ (q : _ → F) (_ : P q) (_ : ∀ x, ‖q x‖ ≤ 1),
          ENNReal.ofReal (∫ x in Ω, u x * D q x ∂μ))) :=
  ⟨fun {w u c} hc hw ↦ by
    rw [ENNReal.mul_iSup]; refine iSup_le fun q ↦ ?_
    rw [ENNReal.mul_iSup]; refine iSup_le fun hq ↦ ?_
    rw [ENNReal.mul_iSup]; refine iSup_le fun hq1 ↦ ?_
    have hpw : ∀ x ∈ (Ω : Set _), ‖(c • q) x‖ ≤ w x := fun x hx ↦ by
      rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hc]
      exact (mul_le_of_le_one_right hc (hq1 x)).trans (hw x hx)
    have hint : c * ∫ x in Ω, u x * D q x ∂μ = ∫ x in Ω, u x * D (c • q) x ∂μ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; rw [hDsmul]; ring)
    rw [← ENNReal.ofReal_mul hc, hint]
    exact le_iSup₂_of_le (c • q) (hsmul hq c) (le_iSup_of_le hpw le_rfl),
   fun {w u C} hC hw ↦ iSup₂_le fun p hp ↦ iSup_le fun hpw ↦ by
    rcases eq_or_lt_of_le hC with rfl | hCpos
    · classical
      have hp0 : p = 0 := funext fun x ↦
        if hx : x ∈ (Ω : Set _) then norm_le_zero_iff.mp ((hpw x hx).trans (hw x hx))
        else hout hp hx
      simp [hp0, hD0]
    · have hq1 : ∀ x, ‖(C⁻¹ • p) x‖ ≤ 1 := fun x ↦ by
        by_cases hx : x ∈ (Ω : Set _)
        · rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hCpos.le)]
          exact inv_mul_le_iff₀ hCpos |>.mpr (by simpa using (hpw x hx).trans (hw x hx))
        · simp [hout hp hx]
      have hpq : p = C • (C⁻¹ • p) := (smul_inv_smul₀ hCpos.ne' p).symm
      have hint : ∫ x in Ω, u x * D p x ∂μ = C * ∫ x in Ω, u x * D (C⁻¹ • p) x ∂μ := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
          dsimp only; conv_lhs => rw [hpq, hDsmul]
          ring)
      rw [hint, ENNReal.ofReal_mul hC]
      exact mul_le_mul_of_nonneg_left
        (le_iSup₂_of_le (C⁻¹ • p) (hsmul hp C⁻¹) (le_iSup_of_le hq1 le_rfl)) zero_le⟩

/-- Spatially weighted first-order distributional total variation $\int_\Omega w(x)\,|Du|$
(Eq. `(3.9)`, line 220 of `arXiv:1605.09116v1`). -/
noncomputable def weightedTotalVariationOn (μ : Measure (Euc (Fin d))) (Ω : Opens (Euc (Fin d)))
    (w u : Euc (Fin d) → ℝ) : ℝ≥0∞ :=
  ⨆ (p : Euc (Fin d) → Euc (Fin d)) (_ : IsCc1TestField Ω p)
    (_ : ∀ x ∈ (Ω : Set (Euc (Fin d))), ‖p x‖ ≤ w x),
    ENNReal.ofReal (∫ x in Ω, u x * vecDivergence p x ∂μ)

/-- Definition unfolding lemma for `weightedTotalVariationOn`. -/
theorem weightedTotalVariationOn_def (μ : Measure (Euc (Fin d))) (Ω : Opens (Euc (Fin d)))
    (w u : Euc (Fin d) → ℝ) :
    weightedTotalVariationOn μ Ω w u =
      ⨆ (p : Euc (Fin d) → Euc (Fin d)) (_ : IsCc1TestField Ω p)
        (_ : ∀ x ∈ (Ω : Set (Euc (Fin d))), ‖p x‖ ≤ w x),
        ENNReal.ofReal (∫ x in Ω, u x * vecDivergence p x ∂μ) := by rfl

/-- Any admissible $C_c^1(\Omega)$ pairing bounds `weightedTotalVariationOn` from below. -/
theorem ofReal_setIntegral_le_weightedTotalVariationOn {w u : Euc (Fin d) → ℝ}
    {p : Euc (Fin d) → Euc (Fin d)} (hp : IsCc1TestField Ω p)
    (hpw : ∀ x ∈ (Ω : Set (Euc (Fin d))), ‖p x‖ ≤ w x) :
    ENNReal.ofReal (∫ x in Ω, u x * vecDivergence p x ∂μ) ≤ weightedTotalVariationOn μ Ω w u :=
  le_iSup₂_of_le p hp (le_iSup_of_le hpw le_rfl)

/-- Supremum upper-bound characterization for `weightedTotalVariationOn`. -/
theorem weightedTotalVariationOn_le_iff {w u : Euc (Fin d) → ℝ} {c : ℝ≥0∞} :
    weightedTotalVariationOn μ Ω w u ≤ c ↔
      ∀ p, IsCc1TestField Ω p → (∀ x ∈ (Ω : Set (Euc (Fin d))), ‖p x‖ ≤ w x) →
        ENNReal.ofReal (∫ x in Ω, u x * vecDivergence p x ∂μ) ≤ c := by
  simp [weightedTotalVariationOn_def]

/-- Spatially weighted second-order distributional Hessian variation $\int_\Omega w(x)\,|D^2 u|$
(Eq. `(3.9)`, line 219 of `arXiv:1605.09116v1`). -/
noncomputable def weightedHessianVariationOn (μ : Measure (Euc (Fin d)))
    (Ω : Opens (Euc (Fin d))) (w u : Euc (Fin d) → ℝ) : ℝ≥0∞ :=
  ⨆ (p : Euc (Fin d) → Euc (Fin d × Fin d)) (_ : IsCc2TestField Ω p)
    (_ : ∀ x ∈ (Ω : Set (Euc (Fin d))), ‖p x‖ ≤ w x),
    ENNReal.ofReal (∫ x in Ω, u x * matDiv2 p x ∂μ)

/-- Definition unfolding lemma for `weightedHessianVariationOn`. -/
theorem weightedHessianVariationOn_def (μ : Measure (Euc (Fin d))) (Ω : Opens (Euc (Fin d)))
    (w u : Euc (Fin d) → ℝ) :
    weightedHessianVariationOn μ Ω w u =
      ⨆ (p : Euc (Fin d) → Euc (Fin d × Fin d)) (_ : IsCc2TestField Ω p)
        (_ : ∀ x ∈ (Ω : Set (Euc (Fin d))), ‖p x‖ ≤ w x),
        ENNReal.ofReal (∫ x in Ω, u x * matDiv2 p x ∂μ) := by rfl

/-- Any admissible $C_c^2(\Omega)$ pairing bounds `weightedHessianVariationOn` from below. -/
theorem ofReal_setIntegral_le_weightedHessianVariationOn {w u : Euc (Fin d) → ℝ}
    {p : Euc (Fin d) → Euc (Fin d × Fin d)} (hp : IsCc2TestField Ω p)
    (hpw : ∀ x ∈ (Ω : Set (Euc (Fin d))), ‖p x‖ ≤ w x) :
    ENNReal.ofReal (∫ x in Ω, u x * matDiv2 p x ∂μ) ≤ weightedHessianVariationOn μ Ω w u :=
  le_iSup₂_of_le p hp (le_iSup_of_le hpw le_rfl)

/-- Supremum upper-bound characterization for `weightedHessianVariationOn`. -/
theorem weightedHessianVariationOn_le_iff {w u : Euc (Fin d) → ℝ} {c : ℝ≥0∞} :
    weightedHessianVariationOn μ Ω w u ≤ c ↔
      ∀ p, IsCc2TestField Ω p → (∀ x ∈ (Ω : Set (Euc (Fin d))), ‖p x‖ ≤ w x) →
        ENNReal.ofReal (∫ x in Ω, u x * matDiv2 p x ∂μ) ≤ c := by
  simp [weightedHessianVariationOn_def]

/-- `weightedTotalVariationOn` vanishes on the zero function. -/
@[simp] theorem weightedTotalVariationOn_zero (μ : Measure (Euc (Fin d)))
    (Ω : Opens (Euc (Fin d))) (w : Euc (Fin d) → ℝ) : weightedTotalVariationOn μ Ω w 0 = 0 := by
  simp [weightedTotalVariationOn_def]

/-- `weightedHessianVariationOn` vanishes on the zero function. -/
@[simp] theorem weightedHessianVariationOn_zero (μ : Measure (Euc (Fin d)))
    (Ω : Opens (Euc (Fin d))) (w : Euc (Fin d) → ℝ) : weightedHessianVariationOn μ Ω w 0 = 0 := by
  simp [weightedHessianVariationOn_def]

/-- `weightedTotalVariationOn` depends only on the `μ.restrict Ω`-a.e. equivalence class. -/
theorem weightedTotalVariationOn_congr_ae {w u v : Euc (Fin d) → ℝ} (h : u =ᵐ[μ.restrict Ω] v) :
    weightedTotalVariationOn μ Ω w u = weightedTotalVariationOn μ Ω w v :=
  weightedPairingSup_congr_ae h

/-- `weightedHessianVariationOn` depends only on the `μ.restrict Ω`-a.e. equivalence class. -/
theorem weightedHessianVariationOn_congr_ae {w u v : Euc (Fin d) → ℝ}
    (h : u =ᵐ[μ.restrict Ω] v) :
    weightedHessianVariationOn μ Ω w u = weightedHessianVariationOn μ Ω w v :=
  weightedPairingSup_congr_ae h

/-- Positive homogeneity of `weightedTotalVariationOn`. -/
theorem weightedTotalVariationOn_smul_of_nonneg (w u : Euc (Fin d) → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    weightedTotalVariationOn μ Ω w (c • u) =
      ENNReal.ofReal c * weightedTotalVariationOn μ Ω w u :=
  weightedPairingSup_smul_of_nonneg w u hc

/-- Positive homogeneity of `weightedHessianVariationOn`. -/
theorem weightedHessianVariationOn_smul_of_nonneg (w u : Euc (Fin d) → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    weightedHessianVariationOn μ Ω w (c • u) =
      ENNReal.ofReal c * weightedHessianVariationOn μ Ω w u :=
  weightedPairingSup_smul_of_nonneg w u hc

/-- Subadditivity of `weightedTotalVariationOn` when `u` is locally integrable on `Ω`. -/
theorem weightedTotalVariationOn_add_le {w u v : Euc (Fin d) → ℝ}
    (hu : LocallyIntegrableOn u Ω μ) :
    weightedTotalVariationOn μ Ω w (u + v) ≤
      weightedTotalVariationOn μ Ω w u + weightedTotalVariationOn μ Ω w v :=
  weightedPairingSup_add_le fun _ hp ↦ hp.integrableOn_mul_vecDivergence hu

/-- Subadditivity of `weightedHessianVariationOn` when `u` is locally integrable on `Ω`. -/
theorem weightedHessianVariationOn_add_le {w u v : Euc (Fin d) → ℝ}
    (hu : LocallyIntegrableOn u Ω μ) :
    weightedHessianVariationOn μ Ω w (u + v) ≤
      weightedHessianVariationOn μ Ω w u + weightedHessianVariationOn μ Ω w v :=
  weightedPairingSup_add_le fun _ hp ↦ hp.integrableOn_mul_matDiv2 hu

/-- Lower bound on `weightedTotalVariationOn` in terms of `cc1TotalVariationOn`. -/
theorem ofReal_mul_cc1TotalVariationOn_le_weighted {w u : Euc (Fin d) → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hw : ∀ x ∈ (Ω : Set (Euc (Fin d))), c ≤ w x) :
    ENNReal.ofReal c * cc1TotalVariationOn μ Ω u ≤ weightedTotalVariationOn μ Ω w u := by
  rw [cc1TotalVariationOn_def]
  exact (weightedPairingSup_scale_bounds (μ := μ) (Ω := Ω) (fun hp c ↦ hp.smul c)
    (fun hp hx ↦ hp.eq_zero_of_notMem hx) (funext fun _ ↦ by simp [vecDivergence_def])
    vecDivergence_smul).1 hc hw

/-- Lower bound on `weightedTotalVariationOn` in terms of `TauCeti.totalVariationOn`. -/
theorem ofReal_mul_totalVariationOn_le_weighted {w u : Euc (Fin d) → ℝ} {c : ℝ}
    (hu : LocallyIntegrableOn u Ω volume) (hc : 0 ≤ c)
    (hw : ∀ x ∈ (Ω : Set (Euc (Fin d))), c ≤ w x) :
    ENNReal.ofReal c * TauCeti.totalVariationOn volume Ω u ≤
      weightedTotalVariationOn volume Ω w u := by
  rw [← cc1TotalVariationOn_eq_totalVariationOn Ω u hu]
  exact ofReal_mul_cc1TotalVariationOn_le_weighted hc hw

/-- Lower bound on `weightedHessianVariationOn` in terms of `hessianVariationOn`. -/
theorem ofReal_mul_hessianVariationOn_le_weighted {w u : Euc (Fin d) → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hw : ∀ x ∈ (Ω : Set (Euc (Fin d))), c ≤ w x) :
    ENNReal.ofReal c * hessianVariationOn μ Ω u ≤ weightedHessianVariationOn μ Ω w u := by
  rw [hessianVariationOn_def]
  exact (weightedPairingSup_scale_bounds (μ := μ) (Ω := Ω) (fun hp c ↦ hp.smul c)
    (fun hp hx ↦ hp.eq_zero_of_notMem hx) (funext fun _ ↦ by simp [matDiv2_def])
    matDiv2_smul).1 hc hw

/-- Upper bound on `weightedTotalVariationOn` in terms of `cc1TotalVariationOn`. -/
theorem weightedTotalVariationOn_le_ofReal_mul {w u : Euc (Fin d) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ x ∈ (Ω : Set (Euc (Fin d))), w x ≤ C) :
    weightedTotalVariationOn μ Ω w u ≤ ENNReal.ofReal C * cc1TotalVariationOn μ Ω u := by
  rw [cc1TotalVariationOn_def]
  exact (weightedPairingSup_scale_bounds (μ := μ) (Ω := Ω) (fun hp c ↦ hp.smul c)
    (fun hp hx ↦ hp.eq_zero_of_notMem hx) (funext fun _ ↦ by simp [vecDivergence_def])
    vecDivergence_smul).2 hC hw

/-- Upper bound on `weightedHessianVariationOn` in terms of `hessianVariationOn`. -/
theorem weightedHessianVariationOn_le_ofReal_mul {w u : Euc (Fin d) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ x ∈ (Ω : Set (Euc (Fin d))), w x ≤ C) :
    weightedHessianVariationOn μ Ω w u ≤ ENNReal.ofReal C * hessianVariationOn μ Ω u := by
  rw [hessianVariationOn_def]
  exact (weightedPairingSup_scale_bounds (μ := μ) (Ω := Ω) (fun hp c ↦ hp.smul c)
    (fun hp hx ↦ hp.eq_zero_of_notMem hx) (funext fun _ ↦ by simp [matDiv2_def])
    matDiv2_smul).2 hC hw

/-- For constant nonnegative weight `c`, `weightedTotalVariationOn` scales
`cc1TotalVariationOn`. -/
theorem weightedTotalVariationOn_const_weight (u : Euc (Fin d) → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    weightedTotalVariationOn μ Ω (fun _ ↦ c) u =
      ENNReal.ofReal c * cc1TotalVariationOn μ Ω u :=
  le_antisymm (weightedTotalVariationOn_le_ofReal_mul hc fun _ _ ↦ le_rfl)
    (ofReal_mul_cc1TotalVariationOn_le_weighted hc fun _ _ ↦ le_rfl)

/-- For constant nonnegative weight `c`, `weightedHessianVariationOn` scales
`hessianVariationOn`. -/
theorem weightedHessianVariationOn_const_weight (u : Euc (Fin d) → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    weightedHessianVariationOn μ Ω (fun _ ↦ c) u =
      ENNReal.ofReal c * hessianVariationOn μ Ω u :=
  le_antisymm (weightedHessianVariationOn_le_ofReal_mul hc fun _ _ ↦ le_rfl)
    (ofReal_mul_hessianVariationOn_le_weighted hc fun _ _ ↦ le_rfl)

/-- **$L^1_{\mathrm{loc}}(\Omega)$-lower semicontinuity of `weightedTotalVariationOn`.** -/
theorem weightedTotalVariationOn_le_liminf {ι : Type*} {l : Filter ι} {w u₀ : Euc (Fin d) → ℝ}
    {u : ι → Euc (Fin d) → ℝ} (hu : ∀ᶠ i in l, LocallyIntegrableOn (u i) Ω μ)
    (hu₀ : LocallyIntegrableOn u₀ Ω μ)
    (h : ∀ K, IsCompact K → K ⊆ Ω →
      Tendsto (fun i ↦ ∫⁻ x in K, ‖u i x - u₀ x‖ₑ ∂μ) l (𝓝 0)) :
    weightedTotalVariationOn μ Ω w u₀ ≤
      liminf (fun i ↦ weightedTotalVariationOn μ Ω w (u i)) l := by
  obtain rfl | _ := l.eq_or_neBot; · simp
  refine weightedTotalVariationOn_le_iff.mpr fun p hp hpw ↦ ?_
  rw [← ((ENNReal.continuous_ofReal.tendsto _).comp
    (tendsto_setIntegral_mul_of_locallyIntegrableOn hu hu₀ hp.continuous_vecDivergence
      hp.hasCompactSupport_vecDivergence.1 hp.hasCompactSupport_vecDivergence.2 h)).liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun _ ↦
    ofReal_setIntegral_le_weightedTotalVariationOn hp hpw)

/-- **$L^1_{\mathrm{loc}}(\Omega)$-lower semicontinuity of `weightedHessianVariationOn`.** -/
theorem weightedHessianVariationOn_le_liminf {ι : Type*} {l : Filter ι} {w u₀ : Euc (Fin d) → ℝ}
    {u : ι → Euc (Fin d) → ℝ} (hu : ∀ᶠ i in l, LocallyIntegrableOn (u i) Ω μ)
    (hu₀ : LocallyIntegrableOn u₀ Ω μ)
    (h : ∀ K, IsCompact K → K ⊆ Ω →
      Tendsto (fun i ↦ ∫⁻ x in K, ‖u i x - u₀ x‖ₑ ∂μ) l (𝓝 0)) :
    weightedHessianVariationOn μ Ω w u₀ ≤
      liminf (fun i ↦ weightedHessianVariationOn μ Ω w (u i)) l := by
  obtain rfl | _ := l.eq_or_neBot; · simp
  refine weightedHessianVariationOn_le_iff.mpr fun p hp hpw ↦ ?_
  rw [← ((ENNReal.continuous_ofReal.tendsto _).comp
    (tendsto_setIntegral_mul_of_locallyIntegrableOn hu hu₀ hp.continuous_matDiv2
      hp.hasCompactSupport_matDiv2.1 hp.hasCompactSupport_matDiv2.2 h)).liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun _ ↦
    ofReal_setIntegral_le_weightedHessianVariationOn hp hpw)

end WeightedVariations

end Papers.arxiv_1605_09116
