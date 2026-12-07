module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Jin, Emmanuel J. Candès, "Model-free
   selective inference under covariate shift via weighted conformal p-values", arXiv:2307.09291
   (v1), https://arxiv.org/abs/2307.09291. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09291.OutlierDetection

/-!
# Conditional, Atomless, and Example Instantiations for Algorithm 2 (Section 6)

Complements `Papers.arxiv_2307_09291.OutlierDetection` for Section 6 (`outlier.tex`) of Jin and
Candès (`arXiv:2307.09291v1`) under standard Lean axioms:

1. **Null p-value super-uniformity (`outlier.tex:165`)**: `condWcs_tieInclusive_pval_superunif`
   and `condWcs_tieInclusive_pval_cond_superunif`.
2. **Theorem 6.5 extensions**: strict-`<` homogeneous/heterogeneous
   pruning under a.s. no score ties (`condWcsAlgHomoSet_fdr_le_of_ae_ne`,
   `condWcsAlgHeteSet_fdr_le_of_ae_ne`), atomless specializations
   (`condWcsAlg{Dtm,Homo,Hete}Set_fdr_le_of_atomless`), and conditional-measure homogeneous and
   heterogeneous pruning (`condWcsAlgTie{Homo,Hete}Set_cond_fdr_le`).
3. **Examples 6.3 and 6.4 (`outlier.tex:70-115`)**: outlier detection with arbitrary outlier
   distributions (`condWcsAlgTie{Dtm,Homo,Hete}Set_outlier_fdr_le`) and concept shift detection
   with covariate-dependent weights (`condWcsAlgTie{Dtm,Homo,Hete}Set_conceptShift_fdr_le`).
-/

public section

open MeasureTheory ProbabilityTheory Set Statistics
open scoped ENNReal Finset

namespace Papers.arxiv_2307_09291

section OutlierHelpers

variable {𝒵 𝒳 Ω : Type*}

private lemma outlier_map_and_indepFun' [MeasurableSpace 𝒵] [MeasurableSpace Ω] {n m : ℕ}
    {P Q : Measure 𝒵} {μ : Measure Ω} [IsProbabilityMeasure μ] {Z_cal : Ω → Fin n → 𝒵}
    {Z_test : Ω → Fin m → 𝒵} (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test)
    (hZ_cal_law : ∀ i : Fin n, μ.map (fun ω ↦ Z_cal ω i) = P) (j : Fin m)
    (hZ_test_j : μ.map (fun ω ↦ Z_test ω j) = Q) (h_indep : iIndepFun (fun
      (k : Fin n ⊕ Fin m) ω ↦ Sum.elim (fun i ↦ Z_cal ω i) (fun l ↦ Z_test ω l) k) μ) :
    μ.map (fun ω ↦ (fun i ↦ (Z_cal ω i, ()), (Z_test ω j, ()))) =
        (Measure.pi fun _ : Fin n ↦ P.map (fun z ↦ (z, ()))).prod (Q.map (fun z ↦ (z, ()))) ∧
      IndepFun (fun ω ↦ (fun i ↦ (Z_cal ω i, ()), (Z_test ω j, ())))
        (fun ω (ℓ : {ℓ : Fin m // ℓ ≠ j}) ↦ ((Z_test ω ℓ.1, ()).1, ())) μ := by
  have hm_u : Measurable (fun z : 𝒵 ↦ (z, ())) := measurable_id.prodMk measurable_const
  let aug : Fin n ⊕ Fin m → Ω → 𝒵 × Unit :=
    fun k ω ↦ (Sum.elim (fun i ↦ Z_cal ω i) (fun l ↦ Z_test ω l) k, ())
  have h_aug : iIndepFun aug μ := h_indep.comp (fun _ z ↦ (z, ())) fun _ ↦ hm_u
  have haug_m (k : Fin n ⊕ Fin m) : Measurable (aug k) := by
    cases k with
    | inl i => exact hm_u.comp ((measurable_pi_apply i).comp hZ_cal)
    | inr l => exact hm_u.comp ((measurable_pi_apply l).comp hZ_test)
  let Z_cal_u : Ω → Fin n → 𝒵 × Unit := fun ω i ↦ (Z_cal ω i, ())
  have hZ_cal_u : Measurable Z_cal_u :=
    measurable_pi_iff.mpr fun i ↦ hm_u.comp ((measurable_pi_apply i).comp hZ_cal)
  have h_cal_pi : μ.map Z_cal_u = Measure.pi fun _ : Fin n ↦ P.map (fun z ↦ (z, ())) := by
    refine ((by simpa [aug, Z_cal_u] using h_aug.precomp Sum.inl_injective :
        iIndepFun (fun i ω ↦ Z_cal_u ω i) μ).map_fun_eq_pi_map fun i ↦
      ((measurable_pi_apply i).comp hZ_cal_u : Measurable fun ω ↦ Z_cal_u ω i).aemeasurable).trans
      ?_
    congr 1; funext i
    rw [show ((fun f ↦ f i) ∘ Z_cal_u) = (fun z ↦ (z, ())) ∘ fun ω ↦ Z_cal ω i from rfl,
      ← Measure.map_map (f := fun ω ↦ Z_cal ω i) hm_u ((measurable_pi_apply i).comp hZ_cal),
      hZ_cal_law i]
  have h_cal_j : IndepFun Z_cal_u (fun ω ↦ (Z_test ω j, ())) μ := by
    let S₁ : Finset (Fin n ⊕ Fin m) := Finset.univ.image Sum.inl
    let S₂ : Finset (Fin n ⊕ Fin m) := {Sum.inr j}
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_right.mpr fun x hx₁ hx₂ ↦ by
      simp only [S₂, Finset.mem_singleton] at hx₁; subst hx₁; simp [S₁] at hx₂
    let φ₁ : (S₁ → 𝒵 × Unit) → (Fin n → 𝒵 × Unit) :=
      fun f i ↦ f ⟨Sum.inl i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    let φ₂ : (S₂ → 𝒵 × Unit) → 𝒵 × Unit := fun f ↦ f ⟨Sum.inr j, Finset.mem_singleton_self _⟩
    have hcomp := (h_aug.indepFun_finset S₁ S₂ hdisj haug_m).comp
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _ : Measurable φ₁)
      (measurable_pi_apply _ : Measurable φ₂)
    rwa [show (φ₁ ∘ fun a (i : S₁) ↦ aug i.1 a) = Z_cal_u from by ext ω i; simp [φ₁, aug, Z_cal_u],
      show (φ₂ ∘ fun a (i : S₂) ↦ aug i.1 a) = fun ω ↦ (Z_test ω j, ()) from by
        ext ω; simp [φ₂, aug]] at hcomp
  have hj_law : μ.map (fun ω ↦ (Z_test ω j, ())) = Q.map (fun z ↦ (z, ())) := by
    rw [show (fun ω ↦ (Z_test ω j, ())) = (fun z ↦ (z, ())) ∘ fun ω ↦ Z_test ω j from rfl,
      ← Measure.map_map (f := fun ω ↦ Z_test ω j) hm_u ((measurable_pi_apply j).comp hZ_test),
      hZ_test_j]
  refine ⟨?_, ?_⟩
  · have hZju : Measurable fun ω ↦ (Z_test ω j, ()) :=
      hm_u.comp ((measurable_pi_apply j).comp hZ_test)
    rw [show (fun ω ↦ (fun i ↦ (Z_cal ω i, ()), (Z_test ω j, ()))) =
        fun ω ↦ (Z_cal_u ω, (Z_test ω j, ())) from rfl,
      h_cal_j.map_prod_eq_prod_map_map hZ_cal_u.aemeasurable hZju.aemeasurable, h_cal_pi, hj_law]
  · let T₁ : Finset (Fin n ⊕ Fin m) := insert (Sum.inr j) (Finset.univ.image Sum.inl)
    let T₂ : Finset (Fin n ⊕ Fin m) := Finset.univ.image fun ℓ : {ℓ : Fin m // ℓ ≠ j} ↦ Sum.inr ℓ.1
    have hdisj : Disjoint T₁ T₂ := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      rcases Finset.mem_image.mp hx₂ with ⟨ℓ, _, rfl⟩
      simp only [T₁, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
        Sum.inr.injEq] at hx₁
      rcases hx₁ with h | ⟨_, h⟩; exacts [ℓ.2 h, by cases h]
    let ψ₁ : (T₁ → 𝒵 × Unit) → (Fin n → 𝒵 × Unit) × (𝒵 × Unit) := fun f ↦
      (fun i ↦ f ⟨Sum.inl i, Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩,
       f ⟨Sum.inr j, Finset.mem_insert_self _ _⟩)
    let ψ₂ : (T₂ → 𝒵 × Unit) → ({ℓ : Fin m // ℓ ≠ j} → 𝒵 × Unit) :=
      fun f ℓ ↦ f ⟨Sum.inr ℓ.1, Finset.mem_image_of_mem _ (Finset.mem_univ ℓ)⟩
    have hcomp := (h_aug.indepFun_finset T₁ T₂ hdisj haug_m).comp
      ((measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).prodMk (measurable_pi_apply _) :
        Measurable ψ₁)
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _ : Measurable ψ₂)
    rwa [show (ψ₁ ∘ fun a (i : T₁) ↦ aug i.1 a) = fun ω ↦ (Z_cal_u ω, (Z_test ω j, ())) from by
        ext ω <;> simp [ψ₁, aug, Z_cal_u],
      show (ψ₂ ∘ fun a (i : T₂) ↦ aug i.1 a) =
        fun ω (ℓ : {ℓ : Fin m // ℓ ≠ j}) ↦ ((Z_test ω ℓ.1, ()).1, ()) from by
        ext ω ℓ; simp [ψ₂, aug]] at hcomp

private lemma measurable_weighted_unit [MeasurableSpace 𝒵] [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    {n m : ℕ} {feat : 𝒵 → 𝒳} {P Q : Measure 𝒵} {w : 𝒳 → ℝ}
    (hcov : IsFeatureCovariateShift feat P Q w) {V : 𝒵 → ℝ} (hV : Measurable V)
    {Z_cal : Ω → Fin n → 𝒵} {Z_test : Ω → Fin m → 𝒵} (hZ_cal : Measurable Z_cal)
    (hZ_test : Measurable Z_test) (j : Fin m) :
    Measurable fun ω ↦ weightedConformalPVal (w ∘ feat) (fun z _ ↦ V z)
      (fun i ↦ (Z_cal ω i, ())) (Z_test ω j) () :=
  measurable_weightedConformalPVal hcov.toUnitCovariateShift.measurable_weight
    (show Measurable (Function.uncurry fun z (_ : Unit) ↦ V z) from hV.comp measurable_fst)
    (measurable_pi_iff.mpr fun i ↦ ((measurable_pi_apply i).comp hZ_cal).prodMk measurable_const)
    ((measurable_pi_apply j).comp hZ_test) measurable_const

private lemma measurable_wcsLOOCount_unit' [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [MeasurableSpace Ω] {n m : ℕ} (q : ℝ) {feat : 𝒵 → 𝒳} {P Q : Measure 𝒵} {w : 𝒳 → ℝ}
    (hcov : IsFeatureCovariateShift feat P Q w) {V : 𝒵 → ℝ} (hV : Measurable V)
    {Z_cal : Ω → Fin n → 𝒵} {Z_test : Ω → Fin m → 𝒵} (hZ_cal : Measurable Z_cal)
    (hZ_test : Measurable Z_test) (j : Fin m) :
    Measurable fun ω ↦ wcsLOOCount q (w ∘ feat) (fun z _ ↦ V z)
      (fun i ↦ (Z_cal ω i, ())) (Z_test ω) (fun _ ↦ ()) j :=
  measurable_wcsLOOCount q hcov.toUnitCovariateShift.measurable_weight
    (show Measurable (Function.uncurry fun z (_ : Unit) ↦ V z) from hV.comp measurable_fst)
    (measurable_pi_iff.mpr fun i ↦ ((measurable_pi_apply i).comp hZ_cal).prodMk measurable_const)
    hZ_test measurable_const j

private lemma integrable_ite_inv_of_one_le [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {p t : Ω → ℝ} {k : Ω → ℕ} (hp : Measurable p) (ht : Measurable t)
    (hk : Measurable k) (h1 : ∀ ω, 1 ≤ k ω) :
    Integrable (fun ω ↦ if p ω ≤ t ω then (k ω : ℝ)⁻¹ else 0) μ :=
  Integrable.of_bound (Measurable.ite (measurableSet_le hp ht)
    ((Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ)⁻¹)).comp hk)
    measurable_const).aestronglyMeasurable 1 (ae_of_all μ fun ω ↦ by
      split_ifs
      · rw [Real.norm_of_nonneg (by positivity)]
        exact inv_le_one_of_one_le₀ (by exact_mod_cast h1 ω)
      · simp)

private lemma outlier_sum_ite_weighted_le [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [MeasurableSpace Ω] {n m : ℕ} {feat : 𝒵 → 𝒳} {P Q : Measure 𝒵} {w : 𝒳 → ℝ}
    (hcov : IsFeatureCovariateShift feat P Q w) {V : 𝒵 → ℝ} (hV : Measurable V) {q : ℝ}
    (hq : 0 ≤ q) {μ : Measure Ω} [IsProbabilityMeasure μ] {Z_cal : Ω → Fin n → 𝒵}
    {Z_test : Ω → Fin m → 𝒵} (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test)
    (I₀ : Finset (Fin m)) (hZ_cal_law : ∀ i : Fin n, μ.map (fun ω ↦ Z_cal ω i) = P)
    (hZ_test_law : ∀ j ∈ I₀, μ.map (fun ω ↦ Z_test ω j) = Q) (h_indep : iIndepFun (fun
      (k : Fin n ⊕ Fin m) ω ↦ Sum.elim (fun i ↦ Z_cal ω i) (fun l ↦ Z_test ω l) k) μ)
    (h_no_ties : ∀ j ∈ I₀, ∀ᵐ ω ∂μ, ∀ i : Fin n, V (Z_cal ω i) ≠ V (Z_test ω j)) :
    ∑ j ∈ I₀, ∫ ω, (if weightedConformalPVal (w ∘ feat) (fun z _ ↦ V z)
          (fun i ↦ (Z_cal ω i, ())) (Z_test ω j) () ≤ wcsThreshold q (wcsLOOCount q (w ∘ feat)
            (fun z _ ↦ V z) (fun i ↦ (Z_cal ω i, ())) (Z_test ω) (fun _ ↦ ())) j
        then (wcsLOOCount q (w ∘ feat) (fun z _ ↦ V z)
          (fun i ↦ (Z_cal ω i, ())) (Z_test ω) (fun _ ↦ ()) j : ℝ)⁻¹ else 0) ∂μ ≤
      q * (#I₀ : ℝ) / (m : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | _
  · simp [Finset.eq_empty_of_forall_notMem fun j _ ↦ Fin.elim0 j]
  have hu := hcov.toUnitCovariateShift
  have hVu : Measurable (Function.uncurry fun z (_ : Unit) ↦ V z) := hV.comp measurable_fst
  have hZcu : Measurable fun ω (i : Fin n) ↦ (Z_cal ω i, ()) :=
    measurable_pi_iff.mpr fun i ↦ ((measurable_pi_apply i).comp hZ_cal).prodMk measurable_const
  have hZtu : Measurable fun ω (l : Fin m) ↦ (Z_test ω l, ()) :=
    measurable_pi_iff.mpr fun l ↦ ((measurable_pi_apply l).comp hZ_test).prodMk measurable_const
  have h_each (j : Fin m) (hj : j ∈ I₀) :
      ∫ ω, (if weightedConformalPVal (w ∘ feat) (fun z _ ↦ V z) (fun i ↦ (Z_cal ω i, ()))
            (Z_test ω j) () ≤ wcsThreshold q (wcsLOOCount q (w ∘ feat) (fun z _ ↦ V z)
              (fun i ↦ (Z_cal ω i, ())) (Z_test ω) (fun _ ↦ ())) j
          then (wcsLOOCount q (w ∘ feat) (fun z _ ↦ V z)
            (fun i ↦ (Z_cal ω i, ())) (Z_test ω) (fun _ ↦ ()) j : ℝ)⁻¹ else 0) ∂μ ≤
        q / (m : ℝ) := by
    let k_u (ω : Ω) :=
      wcsLOOCount q (w ∘ feat) (fun z _ ↦ V z) (fun i ↦ (Z_cal ω i, ())) (Z_test ω) (fun _ ↦ ()) j
    let k_o (ω : Ω) := oracleLOOCount q (w ∘ feat) (fun z _ ↦ V z)
      (fun i ↦ (Z_cal ω i, ())) (Z_test ω j, ()) (Z_test ω) (fun _ ↦ ()) j
    have hkj := measurable_wcsLOOCount_unit' q hcov hV hZ_cal hZ_test j
    have hko := measurable_oracleLOOCount q hu.measurable_weight hVu hZcu
      ((measurable_pi_apply j).comp hZtu) hZ_test
      (measurable_const : Measurable fun _ : Ω ↦ fun _ : Fin m ↦ ()) j
    have h_obs := integrable_ite_inv_of_one_le μ (measurable_weighted_unit hcov hV hZ_cal hZ_test j)
      (((measurable_const (a := q)).mul ((Measurable.of_discrete (f := fun k : ℕ ↦
        (k : ℝ))).comp hkj)).div_const (m : ℝ)) hkj fun ω ↦ one_le_wcsLOOCount hq _ _ _ _ _ j
    have h_orc := integrable_ite_inv_of_one_le μ (measurable_oracleWeightedConformalPVal
        hu.measurable_weight hVu hZcu ((measurable_pi_apply j).comp hZtu))
      ((Measurable.of_discrete (f := bhThreshold (Fin m) q)).comp hko) hko fun ω ↦
        one_le_oracleLOOCount hq _ _ _ _ _ _ j
    have h1 := integral_mono h_obs h_orc fun ω ↦ by
      simpa [k_u, k_o, wcsThreshold_def, Fintype.card_fin] using
        ite_inv_wcsLOOCount_le_oracle_weighted hq (fun z ↦ (hu.weight_pos z).le)
          (fun _ _ _ _ ↦ le_rfl : IsMonotoneScore (fun z (_ : Unit) ↦ V z))
          (fun i ↦ (Z_cal ω i, ())) (Z_test ω j, ()) (Z_test ω) (fun _ ↦ ()) j rfl
    have h2 : (fun ω ↦ if oracleWeightedConformalPVal (w ∘ feat) (fun z _ ↦ V z)
          (fun i ↦ (Z_cal ω i, ())) (Z_test ω j, ()) ≤ bhThreshold (Fin m) q (k_o ω)
          then (k_o ω : ℝ)⁻¹ else 0) =ᵐ[μ]
        (fun ω ↦ if oracleTieInclusiveConformalPVal (w ∘ feat) (fun z _ ↦ V z)
          (fun i ↦ (Z_cal ω i, ())) (Z_test ω j, ()) ≤ bhThreshold (Fin m) q (k_o ω)
          then (k_o ω : ℝ)⁻¹ else 0) := by
      filter_upwards [h_no_ties j hj] with ω hω
      rw [oracleWeightedConformalPVal_eq_oracleTieInclusiveConformalPVal_of_ne
        (w ∘ feat) (fun z _ ↦ V z) (fun i ↦ (Z_cal ω i, ())) (Z_test ω j, ()) hω]
    obtain ⟨hmap, hind⟩ := outlier_map_and_indepFun' hZ_cal hZ_test hZ_cal_law j
      (hZ_test_law j hj) h_indep
    simpa [k_u, k_o, wcsThreshold_def, Fintype.card_fin] using
      (h1.trans_eq (integral_congr_ae h2)).trans
        (integral_oracleTieInclusive_div_oracleLOOCount_le_of_map_indep
          hu hVu hq hZcu hZtu measurable_const j hmap hind)
  exact (Finset.sum_le_sum h_each).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]; ring)

private lemma outlier_ae_ne_of_atomless [MeasurableSpace 𝒵] [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    {n m : ℕ} {feat : 𝒵 → 𝒳} {P Q : Measure 𝒵} {w : 𝒳 → ℝ}
    (hcov : IsFeatureCovariateShift feat P Q w) {V : 𝒵 → ℝ} (hV : Measurable V)
    (hP_atom : ∀ v : ℝ, P {z | V z = v} = 0) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z_cal : Ω → Fin n → 𝒵} {Z_test : Ω → Fin m → 𝒵} (hZ_cal : Measurable Z_cal)
    (hZ_test : Measurable Z_test) {I₀ : Finset (Fin m)}
    (hZ_cal_law : ∀ i : Fin n, μ.map (fun ω ↦ Z_cal ω i) = P)
    (hZ_test_law : ∀ j ∈ I₀, μ.map (fun ω ↦ Z_test ω j) = Q) (h_indep : iIndepFun (fun
      (k : Fin n ⊕ Fin m) ω ↦ Sum.elim (fun i ↦ Z_cal ω i) (fun l ↦ Z_test ω l) k) μ) :
    ∀ j ∈ I₀, ∀ᵐ ω ∂μ, ∀ i : Fin n, V (Z_cal ω i) ≠ V (Z_test ω j) := fun j hj ↦
  ae_ne_scores_of_atomless hcov.toUnitCovariateShift
    (show Measurable (Function.uncurry fun z (_ : Unit) ↦ V z) from hV.comp measurable_fst)
    (fun v ↦ (Measure.map_apply (measurable_id.prodMk measurable_const)
      (measurableSet_eq_fun (hV.comp measurable_fst) measurable_const)).trans (hP_atom v))
    (measurable_pi_iff.mpr fun i ↦ ((measurable_pi_apply i).comp hZ_cal).prodMk measurable_const)
    (measurable_pi_iff.mpr fun (_ : Fin 1) ↦
      ((measurable_pi_apply j).comp hZ_test).prodMk measurable_const)
    (fun _ ↦ (outlier_map_and_indepFun' hZ_cal hZ_test hZ_cal_law j
      (hZ_test_law j hj) h_indep).1) (0 : Fin 1)

private lemma ae_cond_inter_fdp_eq [MeasurableSpace Ω] {m : ℕ} {μ : Measure Ω}
    (R : Ω → Finset (Fin m)) {H₀ : Ω → Finset (Fin m)} (I₀ : Finset (Fin m))
    (hH₀_meas : MeasurableSet {ω | H₀ ω = I₀}) :
    (fun ω ↦ (#(R ω ∩ H₀ ω) : ℝ) / max (#(R ω) : ℝ) 1) =ᵐ[μ[|{ω | H₀ ω = I₀}]]
      (fun ω ↦ (#(R ω ∩ I₀) : ℝ) / max (#(R ω) : ℝ) 1) := by
  filter_upwards [ae_cond_of_forall_mem hH₀_meas fun _ h ↦ h] with ω hω; rw [hω]

end OutlierHelpers

section OutlierConditionalExtensions

variable {𝒵 𝒳 Ω : Type*}

/-- **Single null p-value super-uniformity (`outlier.tex:165`)**: under hypothesis-conditional
covariate shift `IsFeatureCovariateShift feat P Q w` and null coordinate `j ∈ I₀`,
`ℙ(p_j ≤ t) ≤ t` for all `t ∈ [0, 1]`. -/
theorem condWcs_tieInclusive_pval_superunif [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [MeasurableSpace Ω] {n m : ℕ} {feat : 𝒵 → 𝒳} {P Q : Measure 𝒵} {w : 𝒳 → ℝ}
    (hcov : IsFeatureCovariateShift feat P Q w) {V : 𝒵 → ℝ} (hV : Measurable V) {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z_cal : Ω → Fin n → 𝒵} {Z_test : Ω → Fin m → 𝒵}
    (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test) (I₀ : Finset (Fin m))
    (hZ_cal_law : ∀ i : Fin n, μ.map (fun ω ↦ Z_cal ω i) = P)
    (hZ_test_law : ∀ j ∈ I₀, μ.map (fun ω ↦ Z_test ω j) = Q) (h_indep : iIndepFun (fun
      (k : Fin n ⊕ Fin m) ω ↦ Sum.elim (fun i ↦ Z_cal ω i) (fun l ↦ Z_test ω l) k) μ)
    {j : Fin m} (hj : j ∈ I₀) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {ω | tieInclusiveConformalPVal (w ∘ feat) (fun z _ ↦ V z)
      (fun i ↦ (Z_cal ω i, ())) (Z_test ω j) () ≤ t} ≤ t := by
  have hu := hcov.toUnitCovariateShift
  have hVu : Measurable (Function.uncurry fun z (_ : Unit) ↦ V z) := hV.comp measurable_fst
  have hφ : Measurable fun ω ↦ (fun i ↦ (Z_cal ω i, ()), (Z_test ω j, ())) :=
    (measurable_pi_iff.mpr fun i ↦
      ((measurable_pi_apply i).comp hZ_cal).prodMk measurable_const).prodMk
      (((measurable_pi_apply j).comp hZ_test).prodMk measurable_const)
  let E : Set ((Fin n → 𝒵 × Unit) × (𝒵 × Unit)) :=
    {p | tieInclusiveConformalPVal (w ∘ feat) (fun z _ ↦ V z) p.1 p.2.1 () ≤ t}
  have hE_meas : MeasurableSet E := measurableSet_le (measurable_tieInclusiveConformalPVal
    hu.measurable_weight hVu measurable_fst (measurable_fst.comp measurable_snd) measurable_const)
    measurable_const
  rw [show {ω | tieInclusiveConformalPVal (w ∘ feat) (fun z _ ↦ V z) (fun i ↦ (Z_cal ω i, ()))
      (Z_test ω j) () ≤ t} = (fun ω ↦ (fun i ↦ (Z_cal ω i, ()), (Z_test ω j, ()))) ⁻¹' E from
      rfl, Measure.real, ← Measure.map_apply hφ hE_meas,
    (outlier_map_and_indepFun' hZ_cal hZ_test hZ_cal_law j (hZ_test_law j hj) h_indep).1,
    ← Measure.real]
  simpa [E] using measureReal_tieInclusiveConformalPVal_le (n := n) hu
    (fun _ _ _ _ ↦ le_rfl : IsMonotoneScore (fun z (_ : Unit) ↦ V z)) hVu (fun _ ↦ ()) ht

/-- **Conditional single null p-value super-uniformity (`outlier.tex:165`)**: on the conditional
probability space `μ[|{ω | H₀ ω = I₀}]`, every `j ∈ I₀` satisfies `ℙ(p_j ≤ t | H₀ = I₀) ≤ t`. -/
theorem condWcs_tieInclusive_pval_cond_superunif [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [MeasurableSpace Ω] {n m : ℕ} {feat : 𝒵 → 𝒳} {P Q : Measure 𝒵} {w : 𝒳 → ℝ}
    (hcov : IsFeatureCovariateShift feat P Q w) {V : 𝒵 → ℝ} (hV : Measurable V) {μ : Measure Ω}
    [IsFiniteMeasure μ] {Z_cal : Ω → Fin n → 𝒵} {Z_test : Ω → Fin m → 𝒵}
    (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test) {H₀ : Ω → Finset (Fin m)}
    (I₀ : Finset (Fin m)) (hH₀_pos : μ {ω | H₀ ω = I₀} ≠ 0)
    (hZ_cal_law : ∀ i : Fin n, (μ[|{ω | H₀ ω = I₀}]).map (fun ω ↦ Z_cal ω i) = P)
    (hZ_test_law : ∀ j ∈ I₀, (μ[|{ω | H₀ ω = I₀}]).map (fun ω ↦ Z_test ω j) = Q)
    (h_indep : iIndepFun (fun (k : Fin n ⊕ Fin m) ω ↦ Sum.elim (fun i ↦ Z_cal ω i)
      (fun l ↦ Z_test ω l) k) (μ[|{ω | H₀ ω = I₀}])) {j : Fin m} (hj : j ∈ I₀) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (μ[|{ω | H₀ ω = I₀}]).real {ω | tieInclusiveConformalPVal (w ∘ feat) (fun z _ ↦ V z)
      (fun i ↦ (Z_cal ω i, ())) (Z_test ω j) () ≤ t} ≤ t :=
  let _ : IsProbabilityMeasure (μ[|{ω | H₀ ω = I₀}]) :=
    cond_isProbabilityMeasure_of_finite hH₀_pos (measure_ne_top _ _)
  condWcs_tieInclusive_pval_superunif hcov hV hZ_cal hZ_test I₀ hZ_cal_law hZ_test_law h_indep hj ht

/-- Strict-`<` Theorem 6.5 (`\label{thm:fdr_cond}`, homogeneous pruning) under a.s. no score
ties between calibration scores and null test scores `j ∈ I₀`. -/
theorem condWcsAlgHomoSet_fdr_le_of_ae_ne [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [MeasurableSpace Ω] {n m : ℕ} {feat : 𝒵 → 𝒳} {P Q : Measure 𝒵} {w : 𝒳 → ℝ}
    (hcov : IsFeatureCovariateShift feat P Q w) {V : 𝒵 → ℝ} (hV : Measurable V) {q : ℝ}
    (hq : 0 ≤ q) {μ : Measure Ω} [IsProbabilityMeasure μ] {Z_cal : Ω → Fin n → 𝒵}
    {Z_test : Ω → Fin m → 𝒵} (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test)
    (I₀ : Finset (Fin m)) (hZ_cal_law : ∀ i : Fin n, μ.map (fun ω ↦ Z_cal ω i) = P)
    (hZ_test_law : ∀ j ∈ I₀, μ.map (fun ω ↦ Z_test ω j) = Q) (h_indep : iIndepFun (fun
      (k : Fin n ⊕ Fin m) ω ↦ Sum.elim (fun i ↦ Z_cal ω i) (fun l ↦ Z_test ω l) k) μ)
    (h_no_ties : ∀ j ∈ I₀, ∀ᵐ ω ∂μ, ∀ i : Fin n, V (Z_cal ω i) ≠ V (Z_test ω j))
    {ξ₀ : Ω → ℝ} (hξ₀_meas : Measurable ξ₀) (hξ₀_unif : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      μ.real {ω | ξ₀ ω ≤ u} ≤ u) (hξ₀_indep : IndepFun ξ₀ (fun ω ↦ (Z_cal ω, Z_test ω)) μ) :
    ∫ ω, (#(condWcsAlgHomoSet q w feat V (Z_cal ω) (Z_test ω) (ξ₀ ω) ∩ I₀) : ℝ) /
        max (#(condWcsAlgHomoSet q w feat V (Z_cal ω) (Z_test ω) (ξ₀ ω)) : ℝ) 1 ∂μ ≤
      q * (#I₀ : ℝ) / (m : ℝ) := by
  let ψ : (Fin n → 𝒵) × (Fin m → 𝒵) → (Fin m → ℝ) × (Fin m → ℕ) := fun d ↦
    (fun j ↦ weightedConformalPVal (w ∘ feat) (fun z _ ↦ V z) (fun i ↦ (d.1 i, ())) (d.2 j) (),
     wcsLOOCount q (w ∘ feat) (fun z _ ↦ V z) (fun i ↦ (d.1 i, ())) d.2 (fun _ ↦ ()))
  have hψ : Measurable ψ :=
    (measurable_pi_iff.mpr fun j ↦
      measurable_weighted_unit hcov hV measurable_fst measurable_snd j).prodMk
      (measurable_pi_iff.mpr fun j ↦
        measurable_wcsLOOCount_unit' q hcov hV measurable_fst measurable_snd j)
  exact (integral_wcsHomoSet_fdp_le (μ := μ) I₀ q (measurable_weighted_unit hcov hV hZ_cal hZ_test)
    (measurable_wcsLOOCount_unit' q hcov hV hZ_cal hZ_test)
    (fun j ω ↦ one_le_wcsLOOCount hq _ _ _ _ _ j)
    (fun j ω ↦ (wcsLOOCount_le_card _ _ _ _ _ _ j).trans_eq (Fintype.card_fin m).symm)
    hξ₀_meas hξ₀_unif (hξ₀_indep.comp measurable_id hψ)).trans (outlier_sum_ite_weighted_le hcov hV
    hq hZ_cal hZ_test I₀ hZ_cal_law hZ_test_law h_indep h_no_ties)

/-- Strict-`<` Theorem 6.5 (`\label{thm:fdr_cond}`, heterogeneous pruning) under a.s. no score
ties between calibration scores and null test scores `j ∈ I₀`. -/
theorem condWcsAlgHeteSet_fdr_le_of_ae_ne [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [MeasurableSpace Ω] {n m : ℕ} {feat : 𝒵 → 𝒳} {P Q : Measure 𝒵} {w : 𝒳 → ℝ}
    (hcov : IsFeatureCovariateShift feat P Q w) {V : 𝒵 → ℝ} (hV : Measurable V) {q : ℝ}
    (hq : 0 ≤ q) {μ : Measure Ω} [IsProbabilityMeasure μ] {Z_cal : Ω → Fin n → 𝒵}
    {Z_test : Ω → Fin m → 𝒵} (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test)
    (I₀ : Finset (Fin m)) (hZ_cal_law : ∀ i : Fin n, μ.map (fun ω ↦ Z_cal ω i) = P)
    (hZ_test_law : ∀ j ∈ I₀, μ.map (fun ω ↦ Z_test ω j) = Q) (h_indep : iIndepFun (fun
      (k : Fin n ⊕ Fin m) ω ↦ Sum.elim (fun i ↦ Z_cal ω i) (fun l ↦ Z_test ω l) k) μ)
    (h_no_ties : ∀ j ∈ I₀, ∀ᵐ ω ∂μ, ∀ i : Fin n, V (Z_cal ω i) ≠ V (Z_test ω j))
    {ξ : Ω → Fin m → ℝ} (hξ_meas : Measurable ξ) (hξ_unif : ∀ j : Fin m, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      μ.real {ω | ξ ω j ≤ u} ≤ u) (hξ_indep_data : IndepFun ξ (fun ω ↦ (Z_cal ω, Z_test ω)) μ)
    (hξ_iid : iIndepFun (fun j ω ↦ ξ ω j) μ) :
    ∫ ω, (#(condWcsAlgHeteSet q w feat V (Z_cal ω) (Z_test ω) (ξ ω) ∩ I₀) : ℝ) /
        max (#(condWcsAlgHeteSet q w feat V (Z_cal ω) (Z_test ω) (ξ ω)) : ℝ) 1 ∂μ ≤
      q * (#I₀ : ℝ) / (m : ℝ) := by
  have hu := hcov.toUnitCovariateShift
  have hVu : Measurable (Function.uncurry fun z (_ : Unit) ↦ V z) := hV.comp measurable_fst
  have hUnit_le : MeasurableSet {p : Unit × Unit | p.1 ≤ p.2} := by
    rw [show {p : Unit × Unit | p.1 ≤ p.2} = Set.univ from
      Set.eq_univ_of_forall fun p ↦ le_of_eq (Subsingleton.elim p.1 p.2)]
    exact MeasurableSet.univ
  have h_emb : Measurable fun d : (Fin n → 𝒵) × (Fin m → 𝒵) ↦
      (fun i : Fin n ↦ (d.1 i, ()), fun l : Fin m ↦ (d.2 l, ()), fun _ : Fin m ↦ ()) :=
    (measurable_pi_iff.mpr fun i ↦ ((measurable_pi_apply i).comp measurable_fst).prodMk
      measurable_const).prodMk ((measurable_pi_iff.mpr fun l ↦
      ((measurable_pi_apply l).comp measurable_snd).prodMk measurable_const).prodMk
      measurable_const)
  have h_ind_all (j : Fin m) :=
    (indepFun_pruning_hete hu.measurable_weight hVu q
      (measurable_pi_iff.mpr fun i ↦ ((measurable_pi_apply i).comp hZ_cal).prodMk measurable_const)
      (measurable_pi_iff.mpr fun l ↦ ((measurable_pi_apply l).comp hZ_test).prodMk measurable_const)
      (measurable_const : Measurable fun _ : Ω ↦ fun _ : Fin m ↦ ()) hUnit_le
      (weightedConformalPVal (w ∘ feat) (fun z _ ↦ V z))
      (measurable_weightedPVal_uncurry hu.measurable_weight hVu) hξ_meas
      (hξ_indep_data.comp measurable_id h_emb) hξ_iid j).comp measurable_id
      (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  exact (integral_wcsHeteSet_fdp_le (μ := μ) I₀ q (measurable_weighted_unit hcov hV hZ_cal hZ_test)
    (measurable_wcsLOOCount_unit' q hcov hV hZ_cal hZ_test)
    (fun j ω ↦ one_le_wcsLOOCount hq _ _ _ _ _ j)
    (fun j ω ↦ (wcsLOOCount_le_card _ _ _ _ _ _ j).trans_eq (Fintype.card_fin m).symm)
    (fun j ↦ (measurable_pi_apply j).comp hξ_meas) hξ_unif h_ind_all).trans
    (outlier_sum_ite_weighted_le hcov hV hq hZ_cal hZ_test I₀ hZ_cal_law hZ_test_law h_indep
      h_no_ties)

/-- Atomless strict-`<` Theorem 6.5 (`\label{thm:fdr_cond}`, deterministic pruning). -/
theorem condWcsAlgDtmSet_fdr_le_of_atomless [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [MeasurableSpace Ω] {n m : ℕ} {feat : 𝒵 → 𝒳} {P Q : Measure 𝒵} {w : 𝒳 → ℝ}
    (hcov : IsFeatureCovariateShift feat P Q w) {V : 𝒵 → ℝ} (hV : Measurable V)
    (hP_atom : ∀ v : ℝ, P {z | V z = v} = 0) {q : ℝ} (hq : 0 ≤ q) {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z_cal : Ω → Fin n → 𝒵} {Z_test : Ω → Fin m → 𝒵}
    (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test) (I₀ : Finset (Fin m))
    (hZ_cal_law : ∀ i : Fin n, μ.map (fun ω ↦ Z_cal ω i) = P) (hZ_test_law : ∀ j ∈ I₀,
      μ.map (fun ω ↦ Z_test ω j) = Q) (h_indep : iIndepFun (fun (k : Fin n ⊕ Fin m) ω ↦
      Sum.elim (fun i ↦ Z_cal ω i) (fun l ↦ Z_test ω l) k) μ) :
    ∫ ω, (#(condWcsAlgDtmSet q w feat V (Z_cal ω) (Z_test ω) ∩ I₀) : ℝ) / max
        (#(condWcsAlgDtmSet q w feat V (Z_cal ω) (Z_test ω)) : ℝ) 1 ∂μ ≤ q * (#I₀ : ℝ) / m :=
  condWcsAlgDtmSet_fdr_le_of_ae_ne hcov hV hq hZ_cal hZ_test I₀ hZ_cal_law hZ_test_law h_indep
    (outlier_ae_ne_of_atomless hcov hV hP_atom hZ_cal hZ_test hZ_cal_law hZ_test_law h_indep)

/-- Atomless strict-`<` Theorem 6.5 (`\label{thm:fdr_cond}`, homogeneous pruning). -/
theorem condWcsAlgHomoSet_fdr_le_of_atomless [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [MeasurableSpace Ω] {n m : ℕ} {feat : 𝒵 → 𝒳} {P Q : Measure 𝒵} {w : 𝒳 → ℝ}
    (hcov : IsFeatureCovariateShift feat P Q w) {V : 𝒵 → ℝ} (hV : Measurable V)
    (hP_atom : ∀ v : ℝ, P {z | V z = v} = 0) {q : ℝ} (hq : 0 ≤ q) {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z_cal : Ω → Fin n → 𝒵} {Z_test : Ω → Fin m → 𝒵}
    (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test) (I₀ : Finset (Fin m))
    (hZ_cal_law : ∀ i : Fin n, μ.map (fun ω ↦ Z_cal ω i) = P) (hZ_test_law : ∀ j ∈ I₀,
      μ.map (fun ω ↦ Z_test ω j) = Q) (h_indep : iIndepFun (fun (k : Fin n ⊕ Fin m) ω ↦
      Sum.elim (fun i ↦ Z_cal ω i) (fun l ↦ Z_test ω l) k) μ) {ξ₀ : Ω → ℝ}
    (hξ₀_meas : Measurable ξ₀) (hξ₀_unif : ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {ω | ξ₀ ω ≤ u} ≤ u)
    (hξ₀_indep : IndepFun ξ₀ (fun ω ↦ (Z_cal ω, Z_test ω)) μ) :
    ∫ ω, (#(condWcsAlgHomoSet q w feat V (Z_cal ω) (Z_test ω) (ξ₀ ω) ∩ I₀) : ℝ) / max
        (#(condWcsAlgHomoSet q w feat V (Z_cal ω) (Z_test ω) (ξ₀ ω)) : ℝ) 1 ∂μ ≤
      q * (#I₀ : ℝ) / m :=
  condWcsAlgHomoSet_fdr_le_of_ae_ne hcov hV hq hZ_cal hZ_test I₀ hZ_cal_law hZ_test_law h_indep
    (outlier_ae_ne_of_atomless hcov hV hP_atom hZ_cal hZ_test hZ_cal_law hZ_test_law h_indep)
    hξ₀_meas hξ₀_unif hξ₀_indep

/-- Atomless strict-`<` Theorem 6.5 (`\label{thm:fdr_cond}`, heterogeneous pruning). -/
theorem condWcsAlgHeteSet_fdr_le_of_atomless [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [MeasurableSpace Ω] {n m : ℕ} {feat : 𝒵 → 𝒳} {P Q : Measure 𝒵} {w : 𝒳 → ℝ}
    (hcov : IsFeatureCovariateShift feat P Q w) {V : 𝒵 → ℝ} (hV : Measurable V)
    (hP_atom : ∀ v : ℝ, P {z | V z = v} = 0) {q : ℝ} (hq : 0 ≤ q) {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z_cal : Ω → Fin n → 𝒵} {Z_test : Ω → Fin m → 𝒵}
    (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test) (I₀ : Finset (Fin m))
    (hZ_cal_law : ∀ i : Fin n, μ.map (fun ω ↦ Z_cal ω i) = P) (hZ_test_law : ∀ j ∈ I₀,
      μ.map (fun ω ↦ Z_test ω j) = Q) (h_indep : iIndepFun (fun (k : Fin n ⊕ Fin m) ω ↦
      Sum.elim (fun i ↦ Z_cal ω i) (fun l ↦ Z_test ω l) k) μ) {ξ : Ω → Fin m → ℝ}
    (hξ_meas : Measurable ξ) (hξ_unif : ∀ j : Fin m, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      μ.real {ω | ξ ω j ≤ u} ≤ u) (hξ_indep_data : IndepFun ξ (fun ω ↦ (Z_cal ω, Z_test ω)) μ)
    (hξ_iid : iIndepFun (fun j ω ↦ ξ ω j) μ) :
    ∫ ω, (#(condWcsAlgHeteSet q w feat V (Z_cal ω) (Z_test ω) (ξ ω) ∩ I₀) : ℝ) / max
        (#(condWcsAlgHeteSet q w feat V (Z_cal ω) (Z_test ω) (ξ ω)) : ℝ) 1 ∂μ ≤
      q * (#I₀ : ℝ) / m :=
  condWcsAlgHeteSet_fdr_le_of_ae_ne hcov hV hq hZ_cal hZ_test I₀ hZ_cal_law hZ_test_law h_indep
    (outlier_ae_ne_of_atomless hcov hV hP_atom hZ_cal hZ_test hZ_cal_law hZ_test_law h_indep)
    hξ_meas hξ_unif hξ_indep_data hξ_iid

/-- **Conditional-measure Theorem 6.5 (`\label{thm:fdr_cond}`, homogeneous pruning)**. -/
theorem condWcsAlgTieHomoSet_cond_fdr_le [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [MeasurableSpace Ω] {n m : ℕ} {feat : 𝒵 → 𝒳} {P Q : Measure 𝒵} {w : 𝒳 → ℝ}
    (hcov : IsFeatureCovariateShift feat P Q w) {V : 𝒵 → ℝ} (hV : Measurable V) {q : ℝ}
    (hq : 0 ≤ q) {μ : Measure Ω} [IsFiniteMeasure μ] {Z_cal : Ω → Fin n → 𝒵}
    {Z_test : Ω → Fin m → 𝒵} (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test)
    {H₀ : Ω → Finset (Fin m)} (I₀ : Finset (Fin m)) (hH₀_meas : MeasurableSet {ω | H₀ ω = I₀})
    (hH₀_pos : μ {ω | H₀ ω = I₀} ≠ 0)
    (hZ_cal_law : ∀ i : Fin n, (μ[|{ω | H₀ ω = I₀}]).map (fun ω ↦ Z_cal ω i) = P)
    (hZ_test_law : ∀ j ∈ I₀, (μ[|{ω | H₀ ω = I₀}]).map (fun ω ↦ Z_test ω j) = Q)
    (h_indep : iIndepFun (fun (k : Fin n ⊕ Fin m) ω ↦ Sum.elim (fun i ↦ Z_cal ω i)
      (fun l ↦ Z_test ω l) k) (μ[|{ω | H₀ ω = I₀}])) {ξ₀ : Ω → ℝ} (hξ₀_meas : Measurable ξ₀)
    (hξ₀_unif : ∀ u ∈ Set.Icc (0 : ℝ) 1, (μ[|{ω | H₀ ω = I₀}]).real {ω | ξ₀ ω ≤ u} ≤ u)
    (hξ₀_indep : IndepFun ξ₀ (fun ω ↦ (Z_cal ω, Z_test ω)) (μ[|{ω | H₀ ω = I₀}])) :
    ∫ ω, (#(condWcsAlgTieHomoSet q w feat V (Z_cal ω) (Z_test ω) (ξ₀ ω) ∩ H₀ ω) : ℝ) / max
        (#(condWcsAlgTieHomoSet q w feat V (Z_cal ω) (Z_test ω) (ξ₀ ω)) : ℝ) 1
        ∂(μ[|{ω | H₀ ω = I₀}]) ≤ q * (#I₀ : ℝ) / m := by
  have _ := cond_isProbabilityMeasure_of_finite hH₀_pos (measure_ne_top _ _)
  rw [integral_congr_ae (ae_cond_inter_fdp_eq
    (fun ω ↦ condWcsAlgTieHomoSet q w feat V (Z_cal ω) (Z_test ω) (ξ₀ ω)) I₀ hH₀_meas)]
  exact condWcsAlgTieHomoSet_fdr_le hcov hV hq hZ_cal hZ_test I₀ hZ_cal_law hZ_test_law h_indep
    hξ₀_meas hξ₀_unif hξ₀_indep

/-- **Conditional-measure Theorem 6.5 (`\label{thm:fdr_cond}`, heterogeneous pruning)**. -/
theorem condWcsAlgTieHeteSet_cond_fdr_le [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [MeasurableSpace Ω] {n m : ℕ} {feat : 𝒵 → 𝒳} {P Q : Measure 𝒵} {w : 𝒳 → ℝ}
    (hcov : IsFeatureCovariateShift feat P Q w) {V : 𝒵 → ℝ} (hV : Measurable V) {q : ℝ}
    (hq : 0 ≤ q) {μ : Measure Ω} [IsFiniteMeasure μ] {Z_cal : Ω → Fin n → 𝒵}
    {Z_test : Ω → Fin m → 𝒵} (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test)
    {H₀ : Ω → Finset (Fin m)} (I₀ : Finset (Fin m)) (hH₀_meas : MeasurableSet {ω | H₀ ω = I₀})
    (hH₀_pos : μ {ω | H₀ ω = I₀} ≠ 0)
    (hZ_cal_law : ∀ i : Fin n, (μ[|{ω | H₀ ω = I₀}]).map (fun ω ↦ Z_cal ω i) = P)
    (hZ_test_law : ∀ j ∈ I₀, (μ[|{ω | H₀ ω = I₀}]).map (fun ω ↦ Z_test ω j) = Q)
    (h_indep : iIndepFun (fun (k : Fin n ⊕ Fin m) ω ↦ Sum.elim (fun i ↦ Z_cal ω i)
      (fun l ↦ Z_test ω l) k) (μ[|{ω | H₀ ω = I₀}])) {ξ : Ω → Fin m → ℝ}
    (hξ_meas : Measurable ξ) (hξ_unif : ∀ j : Fin m, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      (μ[|{ω | H₀ ω = I₀}]).real {ω | ξ ω j ≤ u} ≤ u)
    (hξ_indep_data : IndepFun ξ (fun ω ↦ (Z_cal ω, Z_test ω)) (μ[|{ω | H₀ ω = I₀}]))
    (hξ_iid : iIndepFun (fun j ω ↦ ξ ω j) (μ[|{ω | H₀ ω = I₀}])) :
    ∫ ω, (#(condWcsAlgTieHeteSet q w feat V (Z_cal ω) (Z_test ω) (ξ ω) ∩ H₀ ω) : ℝ) / max
        (#(condWcsAlgTieHeteSet q w feat V (Z_cal ω) (Z_test ω) (ξ ω)) : ℝ) 1
        ∂(μ[|{ω | H₀ ω = I₀}]) ≤ q * (#I₀ : ℝ) / m := by
  have _ := cond_isProbabilityMeasure_of_finite hH₀_pos (measure_ne_top _ _)
  rw [integral_congr_ae (ae_cond_inter_fdp_eq
    (fun ω ↦ condWcsAlgTieHeteSet q w feat V (Z_cal ω) (Z_test ω) (ξ ω)) I₀ hH₀_meas)]
  exact condWcsAlgTieHeteSet_fdr_le hcov hV hq hZ_cal hZ_test I₀ hZ_cal_law hZ_test_law h_indep
    hξ_meas hξ_unif hξ_indep_data hξ_iid

/-- **Example 6.3 (`outlier.tex:70-90`, outlier detection, deterministic pruning)**: with
`feat = id`, `dQ/dP(z) = w(z)` on `I₀`, and arbitrary outlier laws outside `I₀`, `FDR ≤ q|I₀|/m`.
-/
theorem condWcsAlgTieDtmSet_outlier_fdr_le [MeasurableSpace 𝒵] [MeasurableSpace Ω] {n m : ℕ}
    {P Q : Measure 𝒵} (hP : IsProbabilityMeasure P) (hQ : IsProbabilityMeasure Q) {w : 𝒵 → ℝ}
    (hw : Measurable w) (hw_pos : ∀ z, 0 < w z) (hwd : Q = P.withDensity fun z ↦
      ENNReal.ofReal (w z)) {V : 𝒵 → ℝ} (hV : Measurable V) {q : ℝ} (hq : 0 ≤ q) {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z_cal : Ω → Fin n → 𝒵} {Z_test : Ω → Fin m → 𝒵}
    (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test) (I₀ : Finset (Fin m))
    (hZ_cal_law : ∀ i : Fin n, μ.map (fun ω ↦ Z_cal ω i) = P) (hZ_test_law : ∀ j ∈ I₀,
      μ.map (fun ω ↦ Z_test ω j) = Q) (h_indep : iIndepFun (fun (k : Fin n ⊕ Fin m) ω ↦
      Sum.elim (fun i ↦ Z_cal ω i) (fun l ↦ Z_test ω l) k) μ) :
    ∫ ω, (#(condWcsAlgTieDtmSet q w id V (Z_cal ω) (Z_test ω) ∩ I₀) : ℝ) / max
        (#(condWcsAlgTieDtmSet q w id V (Z_cal ω) (Z_test ω)) : ℝ) 1 ∂μ ≤ q * (#I₀ : ℝ) / m :=
  condWcsAlgTieDtmSet_fdr_le ⟨hP, hQ, measurable_id, hw, hw_pos, hwd⟩ hV hq hZ_cal hZ_test I₀
    hZ_cal_law hZ_test_law h_indep

/-- **Example 6.3 (`outlier.tex:70-90`, outlier detection, homogeneous pruning)**. -/
theorem condWcsAlgTieHomoSet_outlier_fdr_le [MeasurableSpace 𝒵] [MeasurableSpace Ω] {n m : ℕ}
    {P Q : Measure 𝒵} (hP : IsProbabilityMeasure P) (hQ : IsProbabilityMeasure Q) {w : 𝒵 → ℝ}
    (hw : Measurable w) (hw_pos : ∀ z, 0 < w z) (hwd : Q = P.withDensity fun z ↦
      ENNReal.ofReal (w z)) {V : 𝒵 → ℝ} (hV : Measurable V) {q : ℝ} (hq : 0 ≤ q) {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z_cal : Ω → Fin n → 𝒵} {Z_test : Ω → Fin m → 𝒵}
    (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test) (I₀ : Finset (Fin m))
    (hZ_cal_law : ∀ i : Fin n, μ.map (fun ω ↦ Z_cal ω i) = P) (hZ_test_law : ∀ j ∈ I₀,
      μ.map (fun ω ↦ Z_test ω j) = Q) (h_indep : iIndepFun (fun (k : Fin n ⊕ Fin m) ω ↦
      Sum.elim (fun i ↦ Z_cal ω i) (fun l ↦ Z_test ω l) k) μ) {ξ₀ : Ω → ℝ}
    (hξ₀_meas : Measurable ξ₀) (hξ₀_unif : ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {ω | ξ₀ ω ≤ u} ≤ u)
    (hξ₀_indep : IndepFun ξ₀ (fun ω ↦ (Z_cal ω, Z_test ω)) μ) :
    ∫ ω, (#(condWcsAlgTieHomoSet q w id V (Z_cal ω) (Z_test ω) (ξ₀ ω) ∩ I₀) : ℝ) / max
        (#(condWcsAlgTieHomoSet q w id V (Z_cal ω) (Z_test ω) (ξ₀ ω)) : ℝ) 1 ∂μ ≤
      q * (#I₀ : ℝ) / m :=
  condWcsAlgTieHomoSet_fdr_le ⟨hP, hQ, measurable_id, hw, hw_pos, hwd⟩ hV hq hZ_cal hZ_test I₀
    hZ_cal_law hZ_test_law h_indep hξ₀_meas hξ₀_unif hξ₀_indep

/-- **Example 6.3 (`outlier.tex:70-90`, outlier detection, heterogeneous pruning)**. -/
theorem condWcsAlgTieHeteSet_outlier_fdr_le [MeasurableSpace 𝒵] [MeasurableSpace Ω] {n m : ℕ}
    {P Q : Measure 𝒵} (hP : IsProbabilityMeasure P) (hQ : IsProbabilityMeasure Q) {w : 𝒵 → ℝ}
    (hw : Measurable w) (hw_pos : ∀ z, 0 < w z) (hwd : Q = P.withDensity fun z ↦
      ENNReal.ofReal (w z)) {V : 𝒵 → ℝ} (hV : Measurable V) {q : ℝ} (hq : 0 ≤ q) {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z_cal : Ω → Fin n → 𝒵} {Z_test : Ω → Fin m → 𝒵}
    (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test) (I₀ : Finset (Fin m))
    (hZ_cal_law : ∀ i : Fin n, μ.map (fun ω ↦ Z_cal ω i) = P) (hZ_test_law : ∀ j ∈ I₀,
      μ.map (fun ω ↦ Z_test ω j) = Q) (h_indep : iIndepFun (fun (k : Fin n ⊕ Fin m) ω ↦
      Sum.elim (fun i ↦ Z_cal ω i) (fun l ↦ Z_test ω l) k) μ) {ξ : Ω → Fin m → ℝ}
    (hξ_meas : Measurable ξ) (hξ_unif : ∀ j : Fin m, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      μ.real {ω | ξ ω j ≤ u} ≤ u) (hξ_indep_data : IndepFun ξ (fun ω ↦ (Z_cal ω, Z_test ω)) μ)
    (hξ_iid : iIndepFun (fun j ω ↦ ξ ω j) μ) :
    ∫ ω, (#(condWcsAlgTieHeteSet q w id V (Z_cal ω) (Z_test ω) (ξ ω) ∩ I₀) : ℝ) / max
        (#(condWcsAlgTieHeteSet q w id V (Z_cal ω) (Z_test ω) (ξ ω)) : ℝ) 1 ∂μ ≤
      q * (#I₀ : ℝ) / m :=
  condWcsAlgTieHeteSet_fdr_le ⟨hP, hQ, measurable_id, hw, hw_pos, hwd⟩ hV hq hZ_cal hZ_test I₀
    hZ_cal_law hZ_test_law h_indep hξ_meas hξ_unif hξ_indep_data hξ_iid

/-- **Example 6.4 (`outlier.tex:95-115`, concept shift detection, deterministic pruning)**: on
`𝒳 × 𝒵` under `IsCovariateShift P Q w` (`feat = Prod.fst`), `FDR ≤ q * (#I₀ : ℝ) / m`. -/
theorem condWcsAlgTieDtmSet_conceptShift_fdr_le [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    [MeasurableSpace Ω] {n m : ℕ} {P Q : Measure (𝒳 × 𝒵)} {w : 𝒳 → ℝ}
    (hcov : IsCovariateShift P Q w) {V : 𝒳 × 𝒵 → ℝ} (hV : Measurable V) {q : ℝ} (hq : 0 ≤ q)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z_cal : Ω → Fin n → 𝒳 × 𝒵}
    {Z_test : Ω → Fin m → 𝒳 × 𝒵} (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test)
    (I₀ : Finset (Fin m)) (hZ_cal_law : ∀ i : Fin n, μ.map (fun ω ↦ Z_cal ω i) = P)
    (hZ_test_law : ∀ j ∈ I₀, μ.map (fun ω ↦ Z_test ω j) = Q) (h_indep : iIndepFun (fun
      (k : Fin n ⊕ Fin m) ω ↦ Sum.elim (fun i ↦ Z_cal ω i) (fun l ↦ Z_test ω l) k) μ) :
    ∫ ω, (#(condWcsAlgTieDtmSet q w Prod.fst V (Z_cal ω) (Z_test ω) ∩ I₀) : ℝ) / max
        (#(condWcsAlgTieDtmSet q w Prod.fst V (Z_cal ω) (Z_test ω)) : ℝ) 1 ∂μ ≤
      q * (#I₀ : ℝ) / m :=
  condWcsAlgTieDtmSet_fdr_le ⟨hcov.isProbabilityMeasure_left, hcov.isProbabilityMeasure_right,
    measurable_fst, hcov.measurable_weight, hcov.weight_pos, hcov.eq_withDensity⟩ hV hq
    hZ_cal hZ_test I₀ hZ_cal_law hZ_test_law h_indep

/-- **Example 6.4 (`outlier.tex:95-115`, concept shift detection, homogeneous pruning)**. -/
theorem condWcsAlgTieHomoSet_conceptShift_fdr_le [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    [MeasurableSpace Ω] {n m : ℕ} {P Q : Measure (𝒳 × 𝒵)} {w : 𝒳 → ℝ}
    (hcov : IsCovariateShift P Q w) {V : 𝒳 × 𝒵 → ℝ} (hV : Measurable V) {q : ℝ} (hq : 0 ≤ q)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z_cal : Ω → Fin n → 𝒳 × 𝒵}
    {Z_test : Ω → Fin m → 𝒳 × 𝒵} (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test)
    (I₀ : Finset (Fin m)) (hZ_cal_law : ∀ i : Fin n, μ.map (fun ω ↦ Z_cal ω i) = P)
    (hZ_test_law : ∀ j ∈ I₀, μ.map (fun ω ↦ Z_test ω j) = Q) (h_indep : iIndepFun (fun
      (k : Fin n ⊕ Fin m) ω ↦ Sum.elim (fun i ↦ Z_cal ω i) (fun l ↦ Z_test ω l) k) μ)
    {ξ₀ : Ω → ℝ} (hξ₀_meas : Measurable ξ₀) (hξ₀_unif : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      μ.real {ω | ξ₀ ω ≤ u} ≤ u) (hξ₀_indep : IndepFun ξ₀ (fun ω ↦ (Z_cal ω, Z_test ω)) μ) :
    ∫ ω, (#(condWcsAlgTieHomoSet q w Prod.fst V (Z_cal ω) (Z_test ω) (ξ₀ ω) ∩ I₀) : ℝ) / max
        (#(condWcsAlgTieHomoSet q w Prod.fst V (Z_cal ω) (Z_test ω) (ξ₀ ω)) : ℝ) 1 ∂μ ≤
      q * (#I₀ : ℝ) / m :=
  condWcsAlgTieHomoSet_fdr_le ⟨hcov.isProbabilityMeasure_left, hcov.isProbabilityMeasure_right,
    measurable_fst, hcov.measurable_weight, hcov.weight_pos, hcov.eq_withDensity⟩ hV hq
    hZ_cal hZ_test I₀ hZ_cal_law hZ_test_law h_indep hξ₀_meas hξ₀_unif hξ₀_indep

/-- **Example 6.4 (`outlier.tex:95-115`, concept shift detection, heterogeneous pruning)**. -/
theorem condWcsAlgTieHeteSet_conceptShift_fdr_le [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    [MeasurableSpace Ω] {n m : ℕ} {P Q : Measure (𝒳 × 𝒵)} {w : 𝒳 → ℝ}
    (hcov : IsCovariateShift P Q w) {V : 𝒳 × 𝒵 → ℝ} (hV : Measurable V) {q : ℝ} (hq : 0 ≤ q)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z_cal : Ω → Fin n → 𝒳 × 𝒵}
    {Z_test : Ω → Fin m → 𝒳 × 𝒵} (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test)
    (I₀ : Finset (Fin m)) (hZ_cal_law : ∀ i : Fin n, μ.map (fun ω ↦ Z_cal ω i) = P)
    (hZ_test_law : ∀ j ∈ I₀, μ.map (fun ω ↦ Z_test ω j) = Q) (h_indep : iIndepFun (fun
      (k : Fin n ⊕ Fin m) ω ↦ Sum.elim (fun i ↦ Z_cal ω i) (fun l ↦ Z_test ω l) k) μ)
    {ξ : Ω → Fin m → ℝ} (hξ_meas : Measurable ξ) (hξ_unif : ∀ j : Fin m, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      μ.real {ω | ξ ω j ≤ u} ≤ u) (hξ_indep_data : IndepFun ξ (fun ω ↦ (Z_cal ω, Z_test ω)) μ)
    (hξ_iid : iIndepFun (fun j ω ↦ ξ ω j) μ) :
    ∫ ω, (#(condWcsAlgTieHeteSet q w Prod.fst V (Z_cal ω) (Z_test ω) (ξ ω) ∩ I₀) : ℝ) / max
        (#(condWcsAlgTieHeteSet q w Prod.fst V (Z_cal ω) (Z_test ω) (ξ ω)) : ℝ) 1 ∂μ ≤
      q * (#I₀ : ℝ) / m :=
  condWcsAlgTieHeteSet_fdr_le ⟨hcov.isProbabilityMeasure_left, hcov.isProbabilityMeasure_right,
    measurable_fst, hcov.measurable_weight, hcov.weight_pos, hcov.eq_withDensity⟩ hV hq
    hZ_cal hZ_test I₀ hZ_cal_law hZ_test_law h_indep hξ_meas hξ_unif hξ_indep_data hξ_iid

end OutlierConditionalExtensions

end Papers.arxiv_2307_09291
