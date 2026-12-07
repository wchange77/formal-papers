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

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2307_09291.WeightedPValuesMeasure

/-!
# Weighted FDR Control for Unweighted Conformal P-Values (Theorem A.2)

Formalization of Appendix A.3 Theorem A.2 and its proof in
Appendix B.2 of Jin and Candès (arXiv:2307.09291v1):

When the Benjamini--Hochberg procedure at level `q ∈ (0, 1)` is applied to the randomized
unweighted conformal p-values `{p_j^nw}_{j=1}^m` (`\eqref{eq:conformal_pval}`) under covariate
shift `IsCovariateShift P Q w` between calibration data `{(X_i, Y_i)}_{i=1}^n ~ P` and test
data `{(X_{n+j}, Y_{n+j})}_{j=1}^m ~ Q`, the inverse-weight selective false discovery rate obeys
`𝔼[∑_{j ∈ ℛ_nw, Y_{n+j} ≤ c_{n+j}} (w(X_{n+j}))⁻¹ / (1 ∨ |ℛ_nw|)] ≤
  q · 𝔼[(n + 1) / (∑_{i=1}^n w(X_i) + w(X_{n+1}))]`.

## Main declarations

- `Papers.arxiv_2307_09291.unitIntervalMeasure`: uniform probability measure on `[0, 1]`.
- `Papers.arxiv_2307_09291.bhRejectionSet_inv_card_eq_leaveOneOut`: exact deterministic
  leave-one-out equality for the Benjamini--Hochberg rejection indicator divided by `1 ∨ |ℛ|`.
- `Papers.arxiv_2307_09291.bhWeightedFDR`: Theorem A.2 on an
  arbitrary probability space `(Ω, μ)` under `j`-wise mutual independence of
  `{(X_i, Y_i)}_{i=1}^n ∪ {(X_{n+ℓ}, c_{n+ℓ})}_{ℓ ≠ j} ∪ {(X_{n+j}, Y_{n+j})}` and independent
  i.i.d. uniform tie-breakers `U`.
- `Papers.arxiv_2307_09291.bhWeightedFDR_witness_fin2`: concrete `[Nontrivial]` non-vacuity
  witness on `Fin 2` (`m = 2`, `n = 1`) with genuine covariate shift `P ≠ Q` and non-constant
  correlated thresholds `c_test ω 0 = c_test ω 1`, verifying all hypotheses of `bhWeightedFDR`.

## Source correspondence

- Appendix A.3, Theorem A.2 (`\label{thm:bh_weighted_fdr}`, `appendix.tex:78-92`) and Appendix B.2
  (`\label{app:thm_bh_wfdr}`, `appendix.tex:199-347`): `bhWeightedFDR`.
-/

public section

open MeasureTheory ProbabilityTheory Set Statistics
open scoped ENNReal Finset

namespace Papers.arxiv_2307_09291

section WeightedBHAlgebra

variable {𝒳 𝒴 : Type*}

/-- Uniform probability measure on `[0, 1]`. -/
@[expose] noncomputable def unitIntervalMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

theorem unitIntervalMeasure_def :
    unitIntervalMeasure = volume.restrict (Set.Icc (0 : ℝ) 1) := rfl

instance isProbabilityMeasure_unitIntervalMeasure :
    IsProbabilityMeasure unitIntervalMeasure where
  measure_univ := by
    rw [unitIntervalMeasure, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
      ENNReal.ofReal_one]

/-- Exact deterministic Benjamini--Hochberg leave-one-out identity for `0 ≤ q`. -/
theorem bhRejectionSet_inv_card_eq_leaveOneOut {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℝ} (hq : 0 ≤ q) (p : ι → ℝ) (j : ι) :
    (if j ∈ bhRejectionSet q p then (max (#(bhRejectionSet q p) : ℝ) 1)⁻¹ else 0) =
      if p j ≤ bhThreshold ι q (stepUpLeaveOneOutCount (bhThreshold ι q) p j)
      then (stepUpLeaveOneOutCount (bhThreshold ι q) p j : ℝ)⁻¹ else 0 := by
  classical
  have hτ : MonotoneOn (bhThreshold ι q) (Set.Icc 1 (Fintype.card ι)) :=
    (monotone_bhThreshold ι hq).monotoneOn _
  have hmem := mem_stepUpSet_iff_le_stepUpLeaveOneOutCount hτ p j
  change j ∈ bhRejectionSet q p ↔
    p j ≤ bhThreshold ι q (stepUpLeaveOneOutCount (bhThreshold ι q) p j) at hmem
  by_cases hj : j ∈ bhRejectionSet q p
  · have hpos : 1 ≤ #(bhRejectionSet q p) := Finset.card_pos.mpr ⟨j, hj⟩
    have hloo := (mem_stepUpSet_and_card_eq_iff hτ p hpos (Finset.card_le_univ _)).mp ⟨hj, rfl⟩
    have hpos_card : (1 : ℝ) ≤ (#(bhRejectionSet q p) : ℝ) := by exact_mod_cast hpos
    have hmax : max (#(bhRejectionSet q p) : ℝ) 1 =
        (stepUpLeaveOneOutCount (bhThreshold ι q) p j : ℝ) := by
      rw [max_eq_left hpos_card, hloo.2]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h,
      ite_eq_left_iff.mpr fun h ↦ absurd (hmem.mp hj) h, hmax]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj,
      ite_eq_right_iff.mpr fun h ↦ absurd (hmem.mpr h) hj]

private theorem unweightedConformalPVal_swap_mono_score {n : ℕ}
    (V : 𝒳 → 𝒴 → ℝ) (z : Fin (n + 1) → 𝒳 × 𝒴) {k₁ k₂ : Fin (n + 1)}
    (hk : V (z k₁).1 (z k₁).2 ≤ V (z k₂).1 (z k₂).2)
    (X_test : 𝒳) (c_test : 𝒴) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    unweightedConformalPVal V
        (fun i : Fin n ↦ (z ∘ Equiv.swap k₁ (Fin.last n)) (Fin.castSucc i)) X_test c_test u ≤
      unweightedConformalPVal V
        (fun i : Fin n ↦ (z ∘ Equiv.swap k₂ (Fin.last n)) (Fin.castSucc i)) X_test c_test u := by
  rw [unweightedConformalPVal_def, unweightedConformalPVal_def,
    unweightedPValFromScores_def, unweightedPValFromScores_def]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  let A : Fin (n + 1) → ℝ := fun i ↦
    (if V (z i).1 (z i).2 < V X_test c_test then (1 : ℝ) else 0) +
      (if V (z i).1 (z i).2 = V X_test c_test then (1 : ℝ) else 0) * u
  have hA_anti : A k₂ ≤ A k₁ := by
    simp only [A]
    rcases lt_trichotomy (V (z k₂).1 (z k₂).2) (V X_test c_test) with h₂ | h₂ | h₂
    · have h₁ : V (z k₁).1 (z k₁).2 < V X_test c_test := lt_of_le_of_lt hk h₂
      simp [h₁, h₁.ne, h₂, h₂.ne]
    · rcases eq_or_lt_of_le (hk.trans_eq h₂) with h₁ | h₁
      · simp [h₁, h₂]
      · simp [h₁, h₁.ne, h₂, hu.2]
    · have h_not_lt : ¬ V (z k₂).1 (z k₂).2 < V X_test c_test := not_lt_of_gt h₂
      have h_ne : V (z k₂).1 (z k₂).2 ≠ V X_test c_test := ne_of_gt h₂
      simp only [h_not_lt, ↓reduceIte, h_ne, zero_mul, add_zero]
      have h_pos₁ : 0 ≤ if V (z k₁).1 (z k₁).2 < V X_test c_test then (1 : ℝ) else 0 := by
        split_ifs <;> norm_num
      have h_pos₂ :
          0 ≤ (if V (z k₁).1 (z k₁).2 = V X_test c_test then (1 : ℝ) else 0) * u := by
        refine mul_nonneg ?_ hu.1; split_ifs <;> norm_num
      linarith
  have h_sum_swap (k : Fin (n + 1)) :
      (∑ i : Fin n, if V ((z ∘ Equiv.swap k (Fin.last n)) (Fin.castSucc i)).1
            ((z ∘ Equiv.swap k (Fin.last n)) (Fin.castSucc i)).2 < V X_test c_test
          then (1 : ℝ) else 0) +
        (1 + ∑ i : Fin n, if V ((z ∘ Equiv.swap k (Fin.last n)) (Fin.castSucc i)).1
            ((z ∘ Equiv.swap k (Fin.last n)) (Fin.castSucc i)).2 = V X_test c_test
          then (1 : ℝ) else 0) * u =
      (∑ i : Fin (n + 1), A i) - A k + u := by
    have h_split :
        (∑ i : Fin (n + 1), A i) =
          (∑ i : Fin n, A (Equiv.swap k (Fin.last n) (Fin.castSucc i))) + A k := by
      calc ∑ i : Fin (n + 1), A i
          = ∑ i : Fin (n + 1), A (Equiv.swap k (Fin.last n) i) :=
            (Equiv.sum_comp (Equiv.swap k (Fin.last n)) A).symm
        _ = (∑ i : Fin n, A (Equiv.swap k (Fin.last n) (Fin.castSucc i))) +
              A (Equiv.swap k (Fin.last n) (Fin.last n)) :=
            Fin.sum_univ_castSucc (fun i ↦ A (Equiv.swap k (Fin.last n) i))
        _ = (∑ i : Fin n, A (Equiv.swap k (Fin.last n) (Fin.castSucc i))) + A k := by simp
    have h_expand :
        (∑ i : Fin n, A (Equiv.swap k (Fin.last n) (Fin.castSucc i))) =
          (∑ i : Fin n, if V ((z ∘ Equiv.swap k (Fin.last n)) (Fin.castSucc i)).1
              ((z ∘ Equiv.swap k (Fin.last n)) (Fin.castSucc i)).2 < V X_test c_test
            then (1 : ℝ) else 0) +
          (∑ i : Fin n, if V ((z ∘ Equiv.swap k (Fin.last n)) (Fin.castSucc i)).1
              ((z ∘ Equiv.swap k (Fin.last n)) (Fin.castSucc i)).2 = V X_test c_test
            then (1 : ℝ) else 0) * u := by
      simp only [A, Function.comp_apply, Finset.sum_add_distrib, Finset.sum_mul]
    linarith
  rw [h_sum_swap k₁, h_sum_swap k₂]
  linarith

private theorem stepUpLeaveOneOutCount_swap_anti_score {n m : ℕ}
    (q : ℝ) (V : 𝒳 → 𝒴 → ℝ) (z : Fin (n + 1) → 𝒳 × 𝒴) {k₁ k₂ : Fin (n + 1)}
    (hk : V (z k₁).1 (z k₁).2 ≤ V (z k₂).1 (z k₂).2)
    (j : Fin m) (rest : {l : Fin m // l ≠ j} → (𝒳 × 𝒴) × ℝ)
    (h_u : ∀ l : {l : Fin m // l ≠ j}, (rest l).2 ∈ Set.Icc (0 : ℝ) 1) :
    let pFun (k : Fin (n + 1)) (l : Fin m) : ℝ :=
      if hlj : l = j then 0
      else unweightedConformalPVal V
        (fun i : Fin n ↦ (z ∘ Equiv.swap k (Fin.last n)) (Fin.castSucc i))
        (rest ⟨l, hlj⟩).1.1 (rest ⟨l, hlj⟩).1.2 (rest ⟨l, hlj⟩).2
    stepUpLeaveOneOutCount (bhThreshold (Fin m) q) (pFun k₂) j ≤
      stepUpLeaveOneOutCount (bhThreshold (Fin m) q) (pFun k₁) j := by
  classical
  intro pFun
  rw [stepUpLeaveOneOutCount_def, stepUpLeaveOneOutCount_def]
  refine Finset.sup_le fun r hr ↦ ?_
  split_ifs with hcond
  · refine le_trans ?_ (Finset.le_sup hr)
    have h_card_le :
        #(@Finset.filter (Fin m) (fun l ↦ pFun k₂ l ≤ bhThreshold (Fin m) q r)
            (Classical.decPred _) (Finset.univ.erase j)) ≤
          #(@Finset.filter (Fin m) (fun l ↦ pFun k₁ l ≤ bhThreshold (Fin m) q r)
            (Classical.decPred _) (Finset.univ.erase j)) := by
      refine Finset.card_le_card fun l hl ↦ ?_
      rw [Finset.mem_filter] at hl ⊢
      have hlj : l ≠ j := (Finset.mem_erase.mp hl.1).1
      refine ⟨hl.1, le_trans ?_ hl.2⟩
      dsimp only [pFun]
      rw [dite_eq_right (fun h ↦ absurd h hlj), dite_eq_right (fun h ↦ absurd h hlj)]
      exact unweightedConformalPVal_swap_mono_score V z hk _ _ (h_u ⟨l, hlj⟩)
    have hcond' : r ≤ 1 + #(@Finset.filter (Fin m) (fun l ↦
        pFun k₁ l ≤ bhThreshold (Fin m) q r) (Classical.decPred _) (Finset.univ.erase j)) :=
      hcond.trans (Nat.add_le_add_left h_card_le 1)
    simp [hcond']
  · exact Nat.zero_le _

end WeightedBHAlgebra

section WeightedBH

variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

private theorem measurable_unweightedConformalPVal_fun {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} (hZ_cal : Measurable Z_cal)
    {X : Ω → 𝒳} (hX : Measurable X) {c : Ω → 𝒴} (hc : Measurable c)
    {u : Ω → ℝ} (hu : Measurable u) :
    Measurable fun ω ↦ unweightedConformalPVal V (Z_cal ω) (X ω) (c ω) (u ω) := by
  simp only [unweightedConformalPVal_def, unweightedPValFromScores_def]
  have h_cal (i : Fin n) : Measurable fun ω ↦ V (Z_cal ω i).1 (Z_cal ω i).2 :=
    hV.comp ((measurable_pi_apply i).comp hZ_cal)
  have h_vtest : Measurable fun ω ↦ V (X ω) (c ω) := hV.comp (hX.prodMk hc)
  have h_lt : Measurable fun ω ↦
      ∑ i : Fin n, if V (Z_cal ω i).1 (Z_cal ω i).2 < V (X ω) (c ω) then (1 : ℝ) else 0 :=
    Finset.measurable_fun_sum Finset.univ fun i _ ↦
      Measurable.ite (measurableSet_lt (h_cal i) h_vtest) measurable_const measurable_const
  have h_eq : Measurable fun ω ↦
      ∑ i : Fin n, if V (Z_cal ω i).1 (Z_cal ω i).2 = V (X ω) (c ω) then (1 : ℝ) else 0 :=
    Finset.measurable_fun_sum Finset.univ fun i _ ↦
      Measurable.ite (measurableSet_eq_fun (h_cal i) h_vtest) measurable_const measurable_const
  exact (h_lt.add ((measurable_const.add h_eq).mul hu)).div_const _

private theorem measurable_oracleUnweighted_core {n : ℕ}
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V)) :
    Measurable fun c : ((Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴)) × ℝ ↦
      oracleUnweightedConformalPVal V c.1.1 c.1.2 c.2 := by
  simp only [oracleUnweightedConformalPVal_def]
  exact measurable_unweightedConformalPVal_fun hV (measurable_fst.comp measurable_fst)
    (measurable_fst.comp (measurable_snd.comp measurable_fst))
    (measurable_snd.comp (measurable_snd.comp measurable_fst)) measurable_snd

private theorem enNReal_ofReal_setIntegral_Icc_eq_lintegral {c t : ℝ}
    (hc : 0 ≤ c) (p_u : ℝ → ℝ) (hp_meas : Measurable p_u) :
    ENNReal.ofReal (∫ u in Set.Icc (0 : ℝ) 1, if p_u u ≤ t then c else 0) =
      ∫⁻ u, (if p_u u ≤ t then ENNReal.ofReal c else 0) ∂unitIntervalMeasure := by
  have hf_meas : Measurable fun u : ℝ ↦ if p_u u ≤ t then c else 0 :=
    Measurable.ite (measurableSet_le hp_meas measurable_const) measurable_const measurable_const
  have hf_ae : 0 ≤ᵐ[unitIntervalMeasure] fun u ↦ if p_u u ≤ t then c else 0 :=
    Filter.Eventually.of_forall fun u ↦ by dsimp only; split_ifs <;> [exact hc; exact le_rfl]
  change ENNReal.ofReal (∫ u, (if p_u u ≤ t then c else 0) ∂unitIntervalMeasure) = _
  rw [integral_eq_lintegral_of_nonneg_ae hf_ae hf_meas.aestronglyMeasurable]
  have h_ne_top :
      (∫⁻ u, ENNReal.ofReal (if p_u u ≤ t then c else 0) ∂unitIntervalMeasure) ≠ ⊤ := by
    have h_le : ∀ u, ENNReal.ofReal (if p_u u ≤ t then c else 0) ≤ ENNReal.ofReal c := fun u ↦
      ENNReal.ofReal_le_ofReal (by split_ifs; exacts [le_rfl, hc])
    exact ne_of_lt ((lintegral_mono h_le).trans_lt (by simp))
  rw [ENNReal.ofReal_toReal h_ne_top]
  refine lintegral_congr fun u ↦ ?_
  split_ifs <;> simp

private theorem ae_mem_Icc_of_map_eq_unitIntervalMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {u : Ω → ℝ} (hu_meas : Measurable u)
    (hu_law : μ.map u = unitIntervalMeasure) :
    ∀ᵐ ω ∂μ, u ω ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_iff]
  have h_eq : {ω | ¬ u ω ∈ Set.Icc (0 : ℝ) 1} = u ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ := rfl
  rw [h_eq, ← Measure.map_apply hu_meas measurableSet_Icc.compl, hu_law, unitIntervalMeasure_def]
  exact ae_iff.mp (ae_restrict_mem measurableSet_Icc)

private theorem map_and_indepFun_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {n m : ℕ} {P Q : Measure (𝒳 × 𝒴)} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} {Z_test : Ω → Fin m → 𝒳 × 𝒴} {c_test : Ω → Fin m → 𝒴}
    (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test) (hc_test : Measurable c_test)
    (hZ_cal_law : ∀ i : Fin n, μ.map (fun ω ↦ Z_cal ω i) = P)
    (hZ_test_law : ∀ j : Fin m, μ.map (fun ω ↦ Z_test ω j) = Q)
    (h_indep : ∀ j : Fin m, iIndepFun (fun (k : Fin n ⊕ Fin m) ω ↦
      Sum.elim (fun i ↦ Z_cal ω i)
        (fun l ↦ if l = j then Z_test ω j else ((Z_test ω l).1, c_test ω l)) k) μ)
    (j : Fin m) :
    μ.map (fun ω ↦ (Z_cal ω, Z_test ω j)) = (Measure.pi fun _ : Fin n ↦ P).prod Q ∧
      IndepFun (fun ω ↦ (Z_cal ω, Z_test ω j))
        (fun ω (ℓ : {ℓ : Fin m // ℓ ≠ j}) ↦ ((Z_test ω ℓ.1).1, c_test ω ℓ.1)) μ := by
  let aug : Fin n ⊕ Fin m → Ω → 𝒳 × 𝒴 := fun k ω ↦
    Sum.elim (fun i ↦ Z_cal ω i)
      (fun l ↦ if l = j then Z_test ω j else ((Z_test ω l).1, c_test ω l)) k
  have haug_meas (k : Fin n ⊕ Fin m) : Measurable (aug k) := by
    cases k with
    | inl i => exact (measurable_pi_apply i).comp hZ_cal
    | inr l =>
      by_cases hlj : l = j
      · simp only [aug, hlj, Sum.elim_inr, ↓reduceIte]
        exact (measurable_pi_apply j).comp hZ_test
      · simp only [aug, hlj, Sum.elim_inr, ↓reduceIte]
        exact (measurable_fst.comp ((measurable_pi_apply l).comp hZ_test)).prodMk
          ((measurable_pi_apply l).comp hc_test)
  have h_cal_pi : μ.map Z_cal = Measure.pi fun _ : Fin n ↦ P := by
    have h_inl : iIndepFun (fun i ω ↦ Z_cal ω i) μ := by
      simpa [aug] using (h_indep j).precomp Sum.inl_injective
    have h_map := h_inl.map_fun_eq_pi_map fun i ↦
      ((measurable_pi_apply i).comp hZ_cal : Measurable fun ω ↦ Z_cal ω i).aemeasurable
    exact h_map.trans (congrArg Measure.pi (funext hZ_cal_law))
  have h_cal_indep_j : IndepFun Z_cal (fun ω ↦ Z_test ω j) μ := by
    let S₁ : Finset (Fin n ⊕ Fin m) := Finset.univ.image Sum.inl
    let S₂ : Finset (Fin n ⊕ Fin m) := {Sum.inr j}
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_right]
      intro x hx₁ hx₂
      simp only [S₂, Finset.mem_singleton] at hx₁; subst hx₁; simp [S₁] at hx₂
    have h12 := (h_indep j).indepFun_finset S₁ S₂ hdisj haug_meas
    let φ₁ : (S₁ → 𝒳 × 𝒴) → (Fin n → 𝒳 × 𝒴) :=
      fun f i ↦ f ⟨Sum.inl i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    let φ₂ : (S₂ → 𝒳 × 𝒴) → 𝒳 × 𝒴 := fun f ↦ f ⟨Sum.inr j, Finset.mem_singleton_self _⟩
    have hφ₁ : Measurable φ₁ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have hφ₂ : Measurable φ₂ := measurable_pi_apply _
    have hcomp := h12.comp hφ₁ hφ₂
    have heq₁ : (φ₁ ∘ fun a (i : S₁) ↦ aug i.1 a) = Z_cal := by ext ω i <;> simp [φ₁, aug]
    have heq₂ : (φ₂ ∘ fun a (i : S₂) ↦ aug i.1 a) = fun ω ↦ Z_test ω j := by
      ext ω <;> simp [φ₂, aug]
    rwa [heq₁, heq₂] at hcomp
  refine ⟨?_, ?_⟩
  · have hZj : Measurable fun ω ↦ Z_test ω j := (measurable_pi_apply j).comp hZ_test
    rw [h_cal_indep_j.map_prod_eq_prod_map_map hZ_cal.aemeasurable hZj.aemeasurable,
      h_cal_pi, hZ_test_law j]
  · let T₁ : Finset (Fin n ⊕ Fin m) := insert (Sum.inr j) (Finset.univ.image Sum.inl)
    let T₂ : Finset (Fin n ⊕ Fin m) :=
      Finset.univ.image fun ℓ : {ℓ : Fin m // ℓ ≠ j} ↦ Sum.inr ℓ.1
    have hdisj : Disjoint T₁ T₂ := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [T₂, Finset.mem_image, Finset.mem_univ, true_and] at hx₂
      rcases hx₂ with ⟨ℓ, rfl⟩
      simp only [T₁, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
        Sum.inr.injEq] at hx₁
      rcases hx₁ with h | ⟨_, h⟩ <;> [exact ℓ.2 h; cases h]
    have h12 := (h_indep j).indepFun_finset T₁ T₂ hdisj haug_meas
    let ψ₁ : (T₁ → 𝒳 × 𝒴) → (Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴) := fun f ↦
      (fun i ↦ f ⟨Sum.inl i, Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩,
       f ⟨Sum.inr j, Finset.mem_insert_self _ _⟩)
    let ψ₂ : (T₂ → 𝒳 × 𝒴) → ({ℓ : Fin m // ℓ ≠ j} → 𝒳 × 𝒴) := fun f ℓ ↦
      f ⟨Sum.inr ℓ.1, Finset.mem_image_of_mem _ (Finset.mem_univ ℓ)⟩
    have hψ₁ : Measurable ψ₁ :=
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).prodMk (measurable_pi_apply _)
    have hψ₂ : Measurable ψ₂ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have hcomp := h12.comp hψ₁ hψ₂
    have heq₁ : (ψ₁ ∘ fun a (i : T₁) ↦ aug i.1 a) = fun ω ↦ (Z_cal ω, Z_test ω j) := by
      ext ω <;> simp [ψ₁, aug]
    have heq₂ : (ψ₂ ∘ fun a (i : T₂) ↦ aug i.1 a) =
        fun ω (ℓ : {ℓ : Fin m // ℓ ≠ j}) ↦ ((Z_test ω ℓ.1).1, c_test ω ℓ.1) := by
      ext ω ℓ <;> simp [ψ₂, aug, ℓ.2]
    rwa [heq₁, heq₂] at hcomp

private theorem measurePreserving_prodProdProdComm {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μa : Measure α) (μb : Measure β) (μc : Measure γ) (μd : Measure δ)
    [IsProbabilityMeasure μa] [IsProbabilityMeasure μb]
    [IsProbabilityMeasure μc] [IsProbabilityMeasure μd] :
    MeasurePreserving (fun p : (α × β) × (γ × δ) ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      ((μa.prod μb).prod (μc.prod μd)) ((μa.prod μc).prod (μb.prod μd)) := by
  have h1 := MeasureTheory.measurePreserving_prodAssoc μa μb (μc.prod μd)
  have h2 := (MeasurePreserving.id μa).prod
    (MeasureTheory.measurePreserving_prodAssoc μb μc μd).symm
  have h3 := (MeasurePreserving.id μa).prod
    ((⟨measurable_swap, Measure.prod_swap⟩ :
      MeasurePreserving Prod.swap (μb.prod μc) (μc.prod μb)).prod (MeasurePreserving.id μd))
  have h4 := (MeasurePreserving.id μa).prod
    (MeasureTheory.measurePreserving_prodAssoc μc μb μd)
  have h5 := (MeasureTheory.measurePreserving_prodAssoc μa μc (μb.prod μd)).symm
  have h_eq :
      (fun p : (α × β) × (γ × δ) ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))) =
        ⇑(MeasurableEquiv.prodAssoc.symm) ∘ Prod.map id (⇑MeasurableEquiv.prodAssoc) ∘
          Prod.map id (Prod.map Prod.swap id) ∘ Prod.map id (⇑(MeasurableEquiv.prodAssoc.symm)) ∘
          ⇑MeasurableEquiv.prodAssoc := by funext ⟨⟨a, b⟩, ⟨c, d⟩⟩; rfl
  rw [h_eq]; exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

private theorem bh_map_core_rest_eq {Ω : Type*} [MeasurableSpace Ω]
    {n m : ℕ} {P Q : Measure (𝒳 × 𝒴)} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} {Z_test : Ω → Fin m → 𝒳 × 𝒴} {c_test : Ω → Fin m → 𝒴}
    (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test) (hc_test : Measurable c_test)
    (hZ_cal_law : ∀ i : Fin n, μ.map (fun ω ↦ Z_cal ω i) = P)
    (hZ_test_law : ∀ j : Fin m, μ.map (fun ω ↦ Z_test ω j) = Q)
    (h_indep : ∀ j : Fin m, iIndepFun (fun (k : Fin n ⊕ Fin m) ω ↦
      Sum.elim (fun i ↦ Z_cal ω i)
        (fun l ↦ if l = j then Z_test ω j else ((Z_test ω l).1, c_test ω l)) k) μ)
    {U : Ω → Fin m → ℝ} (hU_meas : Measurable U)
    (hU_law : ∀ j : Fin m, μ.map (fun ω ↦ U ω j) = unitIntervalMeasure)
    (hU_indep_data : IndepFun U (fun ω ↦ (Z_cal ω, Z_test ω, c_test ω)) μ)
    (hU_iid : iIndepFun (fun j ω ↦ U ω j) μ) (j : Fin m) :
    let core : Ω → ((Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴)) × ℝ :=
      fun ω ↦ ((Z_cal ω, Z_test ω j), U ω j)
    let rest : Ω → {ℓ : Fin m // ℓ ≠ j} → (𝒳 × 𝒴) × ℝ :=
      fun ω ℓ ↦ (((Z_test ω ℓ.1).1, c_test ω ℓ.1), U ω ℓ.1)
    μ.map (fun ω ↦ (core ω, rest ω)) =
      (((Measure.pi fun _ : Fin n ↦ P).prod Q).prod unitIntervalMeasure).prod (μ.map rest) := by
  intro core rest
  let Y₁ : Ω → (Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴) := fun ω ↦ (Z_cal ω, Z_test ω j)
  let Y₂ : Ω → {ℓ : Fin m // ℓ ≠ j} → 𝒳 × 𝒴 := fun ω ℓ ↦ ((Z_test ω ℓ.1).1, c_test ω ℓ.1)
  let U₁ : Ω → ℝ := fun ω ↦ U ω j
  let U₂ : Ω → {ℓ : Fin m // ℓ ≠ j} → ℝ := fun ω ℓ ↦ U ω ℓ.1
  have hY₁ : Measurable Y₁ := hZ_cal.prodMk ((measurable_pi_apply j).comp hZ_test)
  have hY₂ : Measurable Y₂ := measurable_pi_iff.mpr fun ℓ ↦
    (measurable_fst.comp ((measurable_pi_apply ℓ.1).comp hZ_test)).prodMk
      ((measurable_pi_apply ℓ.1).comp hc_test)
  have hU₁ : Measurable U₁ := (measurable_pi_apply j).comp hU_meas
  have hU₂ : Measurable U₂ := measurable_pi_iff.mpr fun ℓ ↦
    (measurable_pi_apply ℓ.1).comp hU_meas
  obtain ⟨hY_map, hY_indep⟩ :=
    map_and_indepFun_of_iIndepFun hZ_cal hZ_test hc_test hZ_cal_law hZ_test_law h_indep j
  have hU_indep : IndepFun U₁ U₂ μ := by
    let S₁ : Finset (Fin m) := {j}
    let S₂ : Finset (Fin m) := Finset.univ.erase j
    have hdisj : Disjoint S₁ S₂ :=
      Finset.disjoint_singleton_left.mpr (Finset.notMem_erase j Finset.univ)
    have h12 := hU_iid.indepFun_finset S₁ S₂ hdisj fun l ↦ (measurable_pi_apply l).comp hU_meas
    let φ₁ : (S₁ → ℝ) → ℝ := fun f ↦ f ⟨j, Finset.mem_singleton_self j⟩
    let φ₂ : (S₂ → ℝ) → ({ℓ : Fin m // ℓ ≠ j} → ℝ) :=
      fun f ℓ ↦ f ⟨ℓ.1, Finset.mem_erase.mpr ⟨ℓ.2, Finset.mem_univ _⟩⟩
    have hφ₁ : Measurable φ₁ := measurable_pi_apply _
    have hφ₂ : Measurable φ₂ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    exact h12.comp hφ₁ hφ₂
  have hYU_indep : IndepFun (fun ω ↦ (Y₁ ω, Y₂ ω)) (fun ω ↦ (U₁ ω, U₂ ω)) μ := by
    let ψ_U : (Fin m → ℝ) → ℝ × ({ℓ : Fin m // ℓ ≠ j} → ℝ) := fun u ↦ (u j, fun ℓ ↦ u ℓ.1)
    let ψ_D : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) × (Fin m → 𝒴) →
        ((Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴)) × ({ℓ : Fin m // ℓ ≠ j} → 𝒳 × 𝒴) :=
      fun d ↦ ((d.1, d.2.1 j), fun ℓ ↦ ((d.2.1 ℓ.1).1, d.2.2 ℓ.1))
    have hψ_U : Measurable ψ_U :=
      (measurable_pi_apply j).prodMk (measurable_pi_iff.mpr fun ℓ ↦ measurable_pi_apply ℓ.1)
    have hψ_D : Measurable ψ_D :=
      (measurable_fst.prodMk
        ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd))).prodMk
        (measurable_pi_iff.mpr fun ℓ ↦
          (measurable_fst.comp ((measurable_pi_apply ℓ.1).comp
            (measurable_fst.comp measurable_snd))).prodMk
            ((measurable_pi_apply ℓ.1).comp (measurable_snd.comp measurable_snd)))
    exact (hU_indep_data.comp hψ_U hψ_D).symm
  have hY₂_U₂_indep : IndepFun Y₂ U₂ μ := hYU_indep.comp measurable_snd measurable_snd
  have : IsProbabilityMeasure (μ.map Y₁) :=
    (Measure.isProbabilityMeasure_map_iff hY₁.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (μ.map Y₂) :=
    (Measure.isProbabilityMeasure_map_iff hY₂.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (μ.map U₁) :=
    (Measure.isProbabilityMeasure_map_iff hU₁.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (μ.map U₂) :=
    (Measure.isProbabilityMeasure_map_iff hU₂.aemeasurable).mpr inferInstance
  have hcomm_mp := measurePreserving_prodProdProdComm
    (μ.map Y₁) (μ.map Y₂) (μ.map U₁) (μ.map U₂)
  let zip : ({ℓ : Fin m // ℓ ≠ j} → 𝒳 × 𝒴) × ({ℓ : Fin m // ℓ ≠ j} → ℝ) →
      ({ℓ : Fin m // ℓ ≠ j} → (𝒳 × 𝒴) × ℝ) := fun p ℓ ↦ (p.1 ℓ, p.2 ℓ)
  have hzip_meas : Measurable zip :=
    measurable_pi_iff.mpr fun ℓ ↦
      ((measurable_pi_apply ℓ).comp measurable_fst).prodMk
        ((measurable_pi_apply ℓ).comp measurable_snd)
  have h_map_core_pair :
      μ.map (fun ω ↦ ((Y₁ ω, U₁ ω), (Y₂ ω, U₂ ω))) =
        ((μ.map Y₁).prod (μ.map U₁)).prod ((μ.map Y₂).prod (μ.map U₂)) := by
    rw [show (fun ω ↦ ((Y₁ ω, U₁ ω), (Y₂ ω, U₂ ω))) =
        (fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))) ∘
          (fun ω ↦ ((Y₁ ω, Y₂ ω), (U₁ ω, U₂ ω))) from rfl,
      ← Measure.map_map hcomm_mp.measurable ((hY₁.prodMk hY₂).prodMk (hU₁.prodMk hU₂)),
      hYU_indep.map_prod_eq_prod_map_map (hY₁.prodMk hY₂).aemeasurable
        (hU₁.prodMk hU₂).aemeasurable,
      hY_indep.map_prod_eq_prod_map_map hY₁.aemeasurable hY₂.aemeasurable,
      hU_indep.map_prod_eq_prod_map_map hU₁.aemeasurable hU₂.aemeasurable,
      hcomm_mp.map_eq]
  rw [show (fun ω ↦ (core ω, rest ω)) =
      (Prod.map id zip) ∘ (fun ω ↦ ((Y₁ ω, U₁ ω), (Y₂ ω, U₂ ω))) from rfl,
    ← Measure.map_map (measurable_id.prodMap hzip_meas)
      ((hY₁.prodMk hU₁).prodMk (hY₂.prodMk hU₂)),
    h_map_core_pair, ← Measure.map_prod_map _ _ measurable_id hzip_meas,
    Measure.map_id, hY_map, hU_law j,
    ← hY₂_U₂_indep.map_prod_eq_prod_map_map hY₂.aemeasurable hU₂.aemeasurable,
    Measure.map_map hzip_meas (hY₂.prodMk hU₂)]
  rfl

private noncomputable def bhPValRest {n m : ℕ}
    (V : 𝒳 → 𝒴 → ℝ) (j : Fin m)
    (cal : Fin n → 𝒳 × 𝒴) (rest : {ℓ : Fin m // ℓ ≠ j} → (𝒳 × 𝒴) × ℝ)
    (l : Fin m) : ℝ :=
  if hlj : l = j then 0
  else unweightedConformalPVal V cal (rest ⟨l, hlj⟩).1.1 (rest ⟨l, hlj⟩).1.2 (rest ⟨l, hlj⟩).2

private noncomputable def bhLeaveOneOutRest {n m : ℕ}
    (q : ℝ) (V : 𝒳 → 𝒴 → ℝ) (j : Fin m)
    (cal : Fin n → 𝒳 × 𝒴) (rest : {ℓ : Fin m // ℓ ≠ j} → (𝒳 × 𝒴) × ℝ) : ℕ :=
  stepUpLeaveOneOutCount (bhThreshold (Fin m) q) (bhPValRest V j cal rest) j

private theorem measurable_bhLeaveOneOutRest {n m : ℕ}
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V)) (q : ℝ) (j : Fin m) :
    Measurable fun p : (Fin n → 𝒳 × 𝒴) × ({ℓ : Fin m // ℓ ≠ j} → (𝒳 × 𝒴) × ℝ) ↦
      bhLeaveOneOutRest q V j p.1 p.2 := by
  refine measurable_stepUpLeaveOneOutCount (bhThreshold (Fin m) q) (fun l ↦ ?_) j
  by_cases hlj : l = j
  · have h_eq : (fun p : (Fin n → 𝒳 × 𝒴) × ({ℓ : Fin m // ℓ ≠ j} → (𝒳 × 𝒴) × ℝ) ↦
        bhPValRest V j p.1 p.2 l) = fun _ ↦ 0 := by
      ext p; simp [bhPValRest, hlj]
    rw [h_eq]; exact measurable_const
  · have h_eq : (fun p : (Fin n → 𝒳 × 𝒴) × ({ℓ : Fin m // ℓ ≠ j} → (𝒳 × 𝒴) × ℝ) ↦
        bhPValRest V j p.1 p.2 l) =
        fun p : (Fin n → 𝒳 × 𝒴) × ({ℓ : Fin m // ℓ ≠ j} → (𝒳 × 𝒴) × ℝ) ↦
          unweightedConformalPVal V p.1
            (p.2 ⟨l, hlj⟩).1.1 (p.2 ⟨l, hlj⟩).1.2 (p.2 ⟨l, hlj⟩).2 := by
      ext p; simp [bhPValRest, hlj]
    rw [h_eq]
    have h_rest :
        Measurable fun p : (Fin n → 𝒳 × 𝒴) × ({ℓ : Fin m // ℓ ≠ j} → (𝒳 × 𝒴) × ℝ) ↦
          p.2 ⟨l, hlj⟩ :=
      (measurable_pi_apply (⟨l, hlj⟩ : {ℓ : Fin m // ℓ ≠ j})).comp measurable_snd
    exact measurable_unweightedConformalPVal_fun hV measurable_fst
      (measurable_fst.comp (measurable_fst.comp h_rest))
      (measurable_snd.comp (measurable_fst.comp h_rest))
      (measurable_snd.comp h_rest)

private noncomputable def bhCoreIntegrand {n m : ℕ}
    (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ) (q : ℝ) (j : Fin m)
    (s : (((Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴)) × ℝ) ×
      ({ℓ : Fin m // ℓ ≠ j} → (𝒳 × 𝒴) × ℝ)) : ℝ≥0∞ :=
  if oracleUnweightedConformalPVal V s.1.1.1 s.1.1.2 s.1.2 ≤
      bhThreshold (Fin m) q (bhLeaveOneOutRest q V j s.1.1.1 s.2)
  then ENNReal.ofReal ((bhLeaveOneOutRest q V j s.1.1.1 s.2 : ℝ)⁻¹ * (w s.1.1.2.1)⁻¹)
  else 0

private theorem measurable_bhCoreIntegrand {n m : ℕ}
    {w : 𝒳 → ℝ} (hw : Measurable w)
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V)) (q : ℝ) (j : Fin m) :
    Measurable (bhCoreIntegrand (n := n) (m := m) w V q j) := by
  have hK : Measurable fun s : (((Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴)) × ℝ) ×
        ({ℓ : Fin m // ℓ ≠ j} → (𝒳 × 𝒴) × ℝ) ↦
      bhLeaveOneOutRest q V j s.1.1.1 s.2 := by
    change Measurable
      ((fun p : (Fin n → 𝒳 × 𝒴) × ({ℓ : Fin m // ℓ ≠ j} → (𝒳 × 𝒴) × ℝ) ↦
          bhLeaveOneOutRest q V j p.1 p.2) ∘
        fun s : (((Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴)) × ℝ) ×
          ({ℓ : Fin m // ℓ ≠ j} → (𝒳 × 𝒴) × ℝ) ↦ (s.1.1.1, s.2))
    exact (measurable_bhLeaveOneOutRest hV q j).comp
      ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)
  have hp : Measurable fun s : (((Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴)) × ℝ) ×
        ({ℓ : Fin m // ℓ ≠ j} → (𝒳 × 𝒴) × ℝ) ↦
      oracleUnweightedConformalPVal V s.1.1.1 s.1.1.2 s.1.2 :=
    (measurable_oracleUnweighted_core hV).comp measurable_fst
  have h_thr := (Measurable.of_discrete (f := bhThreshold (Fin m) q)).comp hK
  have hK_inv := (Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ)⁻¹)).comp hK
  have h_x : Measurable fun s : (((Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴)) × ℝ) ×
        ({ℓ : Fin m // ℓ ≠ j} → (𝒳 × 𝒴) × ℝ) ↦ w s.1.1.2.1 :=
    hw.comp (measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_fst)))
  exact Measurable.ite (measurableSet_le hp h_thr)
    ((hK_inv.mul h_x.inv).ennreal_ofReal) measurable_const

private noncomputable def bhCorePhi {n m : ℕ}
    (w : 𝒳 → ℝ) (V : 𝒳 → 𝒴 → ℝ) (q : ℝ) (j : Fin m)
    (rest : {ℓ : Fin m // ℓ ≠ j} → (𝒳 × 𝒴) × ℝ) (z' : Fin (n + 1) → 𝒳 × 𝒴) : ℝ≥0∞ :=
  ENNReal.ofReal (∫ u in Set.Icc (0 : ℝ) 1,
    if oracleUnweightedConformalPVal V (fun i ↦ z' (Fin.castSucc i)) (z' (Fin.last n)) u ≤
        bhThreshold (Fin m) q (bhLeaveOneOutRest q V j (fun i ↦ z' (Fin.castSucc i)) rest)
    then (bhLeaveOneOutRest q V j (fun i ↦ z' (Fin.castSucc i)) rest : ℝ)⁻¹ *
      (w (z' (Fin.last n)).1)⁻¹
    else 0)

private theorem bh_coord_pointwise_bound {n m' : ℕ}
    {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ} (h_cov : IsCovariateShift P Q w)
    (V : 𝒳 → 𝒴 → ℝ) {q : ℝ} (hq : 0 ≤ q) (j : Fin (m' + 1))
    (rest : {ℓ : Fin (m' + 1) // ℓ ≠ j} → (𝒳 × 𝒴) × ℝ)
    (h_u : ∀ ℓ : {ℓ : Fin (m' + 1) // ℓ ≠ j}, (rest ℓ).2 ∈ Set.Icc (0 : ℝ) 1)
    (z : Fin (n + 1) → 𝒳 × 𝒴) :
    (∑ k : Fin (n + 1),
      (ENNReal.ofReal (w (z k).1) / ∑ i : Fin (n + 1), ENNReal.ofReal (w (z i).1)) *
        bhCorePhi w V q j rest (z ∘ Equiv.swap k (Fin.last n))) ≤
      ENNReal.ofReal (q / ((m' : ℝ) + 1)) *
        ENNReal.ofReal (((n : ℝ) + 1) / (∑ i : Fin (n + 1), w (z i).1)) := by
  have hW_pos : 0 < ∑ i : Fin (n + 1), w (z i).1 :=
    Finset.sum_pos (fun i _ ↦ h_cov.weight_pos _) Finset.univ_nonempty
  have hW_ofReal :
      ∑ i : Fin (n + 1), ENNReal.ofReal (w (z i).1) =
        ENNReal.ofReal (∑ i : Fin (n + 1), w (z i).1) :=
    (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ h_cov.weight_nonneg _).symm
  let K_z : Fin (n + 1) → ℕ := fun k ↦
    bhLeaveOneOutRest q V j (fun i : Fin n ↦ (z ∘ Equiv.swap k (Fin.last n)) (Fin.castSucc i))
      rest
  have hKz_pos (k : Fin (n + 1)) : 1 ≤ K_z k :=
    one_le_stepUpLeaveOneOutCount (bhThreshold (Fin (m' + 1)) q) _ j
  have hKz_anti (k₁ k₂ : Fin (n + 1))
      (hk : V (z k₁).1 (z k₁).2 ≤ V (z k₂).1 (z k₂).2) :
      K_z k₂ ≤ K_z k₁ :=
    stepUpLeaveOneOutCount_swap_anti_score q V z hk j rest h_u
  have h_thr (k : ℕ) :
      bhThreshold (Fin (m' + 1)) q k = (q / ((m' : ℝ) + 1)) * (k : ℝ) := by
    simp [bhThreshold_def]; ring
  let I_k (k : Fin (n + 1)) : ℝ :=
    ∫ u in Set.Icc (0 : ℝ) 1,
      if unweightedPValFromScores
          (fun i : Fin n ↦
            V (z (Equiv.swap k (Fin.last n) (Fin.castSucc i))).1
              (z (Equiv.swap k (Fin.last n) (Fin.castSucc i))).2)
          (V (z k).1 (z k).2) u ≤ (q / ((m' : ℝ) + 1)) * (K_z k : ℝ)
      then (K_z k : ℝ)⁻¹ else 0
  have h_term_eq (k : Fin (n + 1)) :
      (ENNReal.ofReal (w (z k).1) / ∑ i : Fin (n + 1), ENNReal.ofReal (w (z i).1)) *
        bhCorePhi w V q j rest (z ∘ Equiv.swap k (Fin.last n)) =
      ENNReal.ofReal ((∑ i : Fin (n + 1), w (z i).1)⁻¹ * I_k k) := by
    rw [hW_ofReal, ← ENNReal.ofReal_div_of_pos hW_pos]
    have hΦ_pull :
        bhCorePhi w V q j rest (z ∘ Equiv.swap k (Fin.last n)) =
          ENNReal.ofReal ((w (z k).1)⁻¹ * I_k k) := by
      dsimp only [bhCorePhi, I_k]
      rw [show K_z k = bhLeaveOneOutRest q V j
          (fun i ↦ (z ∘ Equiv.swap k (Fin.last n)) (Fin.castSucc i)) rest from rfl]
      simp only [Function.comp_apply, Equiv.swap_apply_right,
        oracleUnweightedConformalPVal_def, unweightedConformalPVal_def, h_thr]
      congr 1
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Icc fun u _ ↦ ?_
      split_ifs <;> ring
    rw [hΦ_pull, ← ENNReal.ofReal_mul (div_nonneg (h_cov.weight_nonneg _) hW_pos.le)]
    congr 1
    have hwk : w (z k).1 ≠ 0 := (h_cov.weight_pos _).ne'
    calc w (z k).1 / (∑ i : Fin (n + 1), w (z i).1) * ((w (z k).1)⁻¹ * I_k k)
        = (w (z k).1 * (w (z k).1)⁻¹) * ((∑ i : Fin (n + 1), w (z i).1)⁻¹ * I_k k) := by ring
      _ = (∑ i : Fin (n + 1), w (z i).1)⁻¹ * I_k k := by rw [mul_inv_cancel₀ hwk, one_mul]
  simp_rw [h_term_eq]
  have h_term_nonneg (k : Fin (n + 1)) :
      0 ≤ (∑ i : Fin (n + 1), w (z i).1)⁻¹ * I_k k :=
    mul_nonneg (inv_nonneg.mpr hW_pos.le) (integral_nonneg fun u ↦ by split_ifs <;> positivity)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ h_term_nonneg k), ← Finset.mul_sum]
  have h_bag : (∑ k : Fin (n + 1), I_k k) ≤ (q / ((m' : ℝ) + 1)) * ((n : ℝ) + 1) :=
    sum_integral_unweightedPVal_inv_antitone_le
      (fun i ↦ V (z i).1 (z i).2) hKz_pos hKz_anti
      (c := q / ((m' : ℝ) + 1)) (div_nonneg hq (by positivity))
  have h_le_real :
      (∑ i : Fin (n + 1), w (z i).1)⁻¹ * (∑ k : Fin (n + 1), I_k k) ≤
        q / ((m' : ℝ) + 1) * (((n : ℝ) + 1) / (∑ i : Fin (n + 1), w (z i).1)) :=
    (mul_le_mul_of_nonneg_left h_bag (inv_nonneg.mpr hW_pos.le)).trans_eq (by ring)
  calc ENNReal.ofReal ((∑ i : Fin (n + 1), w (z i).1)⁻¹ * ∑ k : Fin (n + 1), I_k k)
      ≤ ENNReal.ofReal (q / ((m' : ℝ) + 1) *
          (((n : ℝ) + 1) / (∑ i : Fin (n + 1), w (z i).1))) :=
        ENNReal.ofReal_le_ofReal h_le_real
    _ = ENNReal.ofReal (q / ((m' : ℝ) + 1)) *
          ENNReal.ofReal (((n : ℝ) + 1) / (∑ i : Fin (n + 1), w (z i).1)) :=
        ENNReal.ofReal_mul (div_nonneg hq (by positivity))

private theorem bh_core_lintegral_le {n m' : ℕ}
    {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ} (h_cov : IsCovariateShift P Q w)
    {V : 𝒳 → 𝒴 → ℝ} (hV_meas : Measurable (Function.uncurry V))
    {q : ℝ} (hq : 0 ≤ q) (j : Fin (m' + 1))
    (rest : {ℓ : Fin (m' + 1) // ℓ ≠ j} → (𝒳 × 𝒴) × ℝ)
    (h_u : ∀ ℓ : {ℓ : Fin (m' + 1) // ℓ ≠ j}, (rest ℓ).2 ∈ Set.Icc (0 : ℝ) 1) :
    (∫⁻ c : ((Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴)) × ℝ,
        bhCoreIntegrand (n := n) (m := m' + 1) w V q j (c, rest)
        ∂(((Measure.pi fun _ : Fin n ↦ P).prod Q).prod unitIntervalMeasure)) ≤
      ENNReal.ofReal (q / ((m' : ℝ) + 1)) *
        ∫⁻ p : (Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴),
          ENNReal.ofReal (((n : ℝ) + 1) / ((∑ i : Fin n, w (p.1 i).1) + w p.2.1))
          ∂((Measure.pi fun _ : Fin n ↦ P).prod Q) := by
  have := h_cov.isProbabilityMeasure_left
  have := h_cov.isProbabilityMeasure_right
  let μ_cal : Measure (Fin n → 𝒳 × 𝒴) := Measure.pi fun _ : Fin n ↦ P
  let μ_core : Measure (((Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴)) × ℝ) :=
    (μ_cal.prod Q).prod unitIntervalMeasure
  let G := bhCoreIntegrand (n := n) (m := m' + 1) w V q j
  have hG_meas : Measurable G :=
    measurable_bhCoreIntegrand h_cov.measurable_weight hV_meas q j
  have hΦ_eq_lint (cal : Fin n → 𝒳 × 𝒴) (zj : 𝒳 × 𝒴) :
      ENNReal.ofReal (∫ u in Set.Icc (0 : ℝ) 1,
        if oracleUnweightedConformalPVal V cal zj u ≤
            bhThreshold (Fin (m' + 1)) q (bhLeaveOneOutRest q V j cal rest)
        then (bhLeaveOneOutRest q V j cal rest : ℝ)⁻¹ * (w zj.1)⁻¹ else 0) =
      ∫⁻ u, G (((cal, zj), u), rest) ∂unitIntervalMeasure := by
    have h_pu : Measurable fun u : ℝ ↦ oracleUnweightedConformalPVal V cal zj u := by
      simp only [oracleUnweightedConformalPVal_def, unweightedConformalPVal_def,
        unweightedPValFromScores_def]
      exact (measurable_const.add (measurable_const.mul measurable_id)).div_const _
    have hc_nonneg : 0 ≤ (bhLeaveOneOutRest q V j cal rest : ℝ)⁻¹ * (w zj.1)⁻¹ :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (inv_nonneg.mpr (h_cov.weight_nonneg _))
    exact (enNReal_ofReal_setIntegral_Icc_eq_lintegral hc_nonneg _ h_pu).trans
      (lintegral_congr fun u ↦ by dsimp only [G, bhCoreIntegrand])
  have hΦ_meas : Measurable (bhCorePhi (n := n) w V q j rest) := by
    have h_map : Measurable fun z : Fin (n + 1) → 𝒳 × 𝒴 ↦
        ((fun i : Fin n ↦ z (Fin.castSucc i)), z (Fin.last n)) :=
      (Measurable.of_eval fun _ ↦ measurable_pi_apply _).prodMk (measurable_pi_apply (Fin.last n))
    have h_ga_comp :
        Measurable fun p : (Fin (n + 1) → 𝒳 × 𝒴) × ℝ ↦
          G ((((fun i : Fin n ↦ p.1 (Fin.castSucc i)), p.1 (Fin.last n)), p.2), rest) :=
      (hG_meas.comp (measurable_id.prodMk measurable_const)).comp
        ((h_map.comp measurable_fst).prodMk measurable_snd)
    have h_eq : bhCorePhi (n := n) w V q j rest = fun z ↦
        ∫⁻ u, G ((((fun i : Fin n ↦ z (Fin.castSucc i)), z (Fin.last n)), u), rest)
          ∂unitIntervalMeasure := by
      ext z; dsimp only [bhCorePhi]; exact hΦ_eq_lint _ _
    rw [h_eq]; exact h_ga_comp.lintegral_prod_right'
  have h_core_eq :
      (∫⁻ c, G (c, rest) ∂μ_core) =
        ∫⁻ p : (Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴),
          bhCorePhi (n := n) w V q j rest (Fin.snoc p.1 p.2) ∂(μ_cal.prod Q) := by
    have hG_c : Measurable fun c : ((Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴)) × ℝ ↦ G (c, rest) :=
      hG_meas.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_prod (fun c ↦ G (c, rest)) hG_c.aemeasurable]
    refine lintegral_congr fun p ↦ ?_
    have hp1 : (fun i : Fin n ↦ (Fin.snoc p.1 p.2 : Fin (n + 1) → 𝒳 × 𝒴) (Fin.castSucc i)) =
        p.1 := by funext i; simp
    have hp2 : (Fin.snoc p.1 p.2 : Fin (n + 1) → 𝒳 × 𝒴) (Fin.last n) = p.2 := by simp
    dsimp only [bhCorePhi]; rw [hp1, hp2]; exact (hΦ_eq_lint p.1 p.2).symm
  have h_rhs_meas :
      Measurable fun p : (Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴) ↦
        ENNReal.ofReal (((n : ℝ) + 1) / ((∑ i : Fin n, w (p.1 i).1) + w p.2.1)) :=
    (measurable_const.div ((Finset.measurable_fun_sum _ fun i _ ↦
      h_cov.measurable_weight.comp (measurable_fst.comp
        ((measurable_pi_apply i).comp measurable_fst))).add
      (h_cov.measurable_weight.comp (measurable_fst.comp measurable_snd)))).ennreal_ofReal
  have h_pt (p : (Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴)) :
      (∑ k : Fin (n + 1),
        (ENNReal.ofReal (w ((Fin.snoc p.1 p.2 : Fin (n + 1) → 𝒳 × 𝒴) k).1) /
          ∑ i : Fin (n + 1),
            ENNReal.ofReal (w ((Fin.snoc p.1 p.2 : Fin (n + 1) → 𝒳 × 𝒴) i).1)) *
          bhCorePhi (n := n) w V q j rest
            ((Fin.snoc p.1 p.2) ∘ Equiv.swap k (Fin.last n))) ≤
        ENNReal.ofReal (q / ((m' : ℝ) + 1)) *
          ENNReal.ofReal (((n : ℝ) + 1) / ((∑ i : Fin n, w (p.1 i).1) + w p.2.1)) := by
    have h_snoc_sum :
        ∑ i : Fin (n + 1), w ((Fin.snoc p.1 p.2 : Fin (n + 1) → 𝒳 × 𝒴) i).1 =
          (∑ i : Fin n, w (p.1 i).1) + w p.2.1 := by
      rw [Fin.sum_univ_castSucc]; simp
    have h_bd := bh_coord_pointwise_bound h_cov V hq j rest h_u (Fin.snoc p.1 p.2)
    rwa [h_snoc_sum] at h_bd
  calc (∫⁻ c, bhCoreIntegrand (n := n) (m := m' + 1) w V q j (c, rest) ∂μ_core)
      = ∫⁻ p : (Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴),
          bhCorePhi (n := n) w V q j rest (Fin.snoc p.1 p.2) ∂(μ_cal.prod Q) := h_core_eq
    _ = ∫⁻ p : (Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴),
          (∑ k : Fin (n + 1),
            (ENNReal.ofReal (w ((Fin.snoc p.1 p.2 : Fin (n + 1) → 𝒳 × 𝒴) k).1) /
              ∑ i : Fin (n + 1),
                ENNReal.ofReal (w ((Fin.snoc p.1 p.2 : Fin (n + 1) → 𝒳 × 𝒴) i).1)) *
              bhCorePhi (n := n) w V q j rest
                ((Fin.snoc p.1 p.2) ∘ Equiv.swap k (Fin.last n))) ∂(μ_cal.prod Q) :=
        IsCovariateShift.lintegral_snoc_eq_weighted_sum_swap h_cov hΦ_meas
    _ ≤ ∫⁻ p : (Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴),
          ENNReal.ofReal (q / ((m' : ℝ) + 1)) *
            ENNReal.ofReal (((n : ℝ) + 1) / ((∑ i : Fin n, w (p.1 i).1) + w p.2.1))
          ∂(μ_cal.prod Q) := lintegral_mono h_pt
    _ = ENNReal.ofReal (q / ((m' : ℝ) + 1)) *
          ∫⁻ p : (Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴),
            ENNReal.ofReal (((n : ℝ) + 1) / ((∑ i : Fin n, w (p.1 i).1) + w p.2.1))
            ∂(μ_cal.prod Q) :=
        lintegral_const_mul _ h_rhs_meas

private theorem bh_coord_bound_lintegral {n m' : ℕ}
    {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ} (h_cov : IsCovariateShift P Q w)
    {V : 𝒳 → 𝒴 → ℝ} (hV_meas : Measurable (Function.uncurry V))
    {q : ℝ} (hq : 0 ≤ q)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} {Z_test : Ω → Fin (m' + 1) → 𝒳 × 𝒴}
    {c_test : Ω → Fin (m' + 1) → 𝒴}
    (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test) (hc_test : Measurable c_test)
    (hZ_cal_law : ∀ i : Fin n, μ.map (fun ω ↦ Z_cal ω i) = P)
    (hZ_test_law : ∀ j : Fin (m' + 1), μ.map (fun ω ↦ Z_test ω j) = Q)
    (h_indep : ∀ j : Fin (m' + 1), iIndepFun (fun (k : Fin n ⊕ Fin (m' + 1)) ω ↦
      Sum.elim (fun i ↦ Z_cal ω i)
        (fun l ↦ if l = j then Z_test ω j else ((Z_test ω l).1, c_test ω l)) k) μ)
    {U : Ω → Fin (m' + 1) → ℝ} (hU_meas : Measurable U)
    (hU_law : ∀ j : Fin (m' + 1), μ.map (fun ω ↦ U ω j) = unitIntervalMeasure)
    (hU_indep_data : IndepFun U (fun ω ↦ (Z_cal ω, Z_test ω, c_test ω)) μ)
    (hU_iid : iIndepFun (fun j ω ↦ U ω j) μ) (j : Fin (m' + 1)) :
    (∫⁻ ω : Ω,
      (let p_vec : Fin (m' + 1) → ℝ := fun l ↦
          unweightedConformalPVal V (Z_cal ω) (Z_test ω l).1 (c_test ω l) (U ω l)
        if oracleUnweightedConformalPVal V (Z_cal ω) (Z_test ω j) (U ω j) ≤
            bhThreshold (Fin (m' + 1)) q
              (stepUpLeaveOneOutCount (bhThreshold (Fin (m' + 1)) q) p_vec j)
        then ENNReal.ofReal
          ((stepUpLeaveOneOutCount (bhThreshold (Fin (m' + 1)) q) p_vec j : ℝ)⁻¹ *
            (w (Z_test ω j).1)⁻¹)
        else 0) ∂μ) ≤
      ENNReal.ofReal (q / ((m' : ℝ) + 1)) *
        ∫⁻ p : (Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴),
          ENNReal.ofReal (((n : ℝ) + 1) / ((∑ i : Fin n, w (p.1 i).1) + w p.2.1))
          ∂((Measure.pi fun _ : Fin n ↦ P).prod Q) := by
  have := h_cov.isProbabilityMeasure_left
  have := h_cov.isProbabilityMeasure_right
  let core : Ω → ((Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴)) × ℝ :=
    fun ω ↦ ((Z_cal ω, Z_test ω j), U ω j)
  let rest_fn : Ω → {ℓ : Fin (m' + 1) // ℓ ≠ j} → (𝒳 × 𝒴) × ℝ :=
    fun ω ℓ ↦ (((Z_test ω ℓ.1).1, c_test ω ℓ.1), U ω ℓ.1)
  have h_core : Measurable core :=
    (hZ_cal.prodMk ((measurable_pi_apply j).comp hZ_test)).prodMk
      ((measurable_pi_apply j).comp hU_meas)
  have h_rest : Measurable rest_fn := measurable_pi_iff.mpr fun ℓ ↦
    ((measurable_fst.comp ((measurable_pi_apply ℓ.1).comp hZ_test)).prodMk
      ((measurable_pi_apply ℓ.1).comp hc_test)).prodMk ((measurable_pi_apply ℓ.1).comp hU_meas)
  let μ_core : Measure (((Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴)) × ℝ) :=
    ((Measure.pi fun _ : Fin n ↦ P).prod Q).prod unitIntervalMeasure
  let ν_rest : Measure ({ℓ : Fin (m' + 1) // ℓ ≠ j} → (𝒳 × 𝒴) × ℝ) := μ.map rest_fn
  have hν_prob : IsProbabilityMeasure ν_rest :=
    (Measure.isProbabilityMeasure_map_iff h_rest.aemeasurable).mpr inferInstance
  have h_map := bh_map_core_rest_eq hZ_cal hZ_test hc_test hZ_cal_law hZ_test_law h_indep
    hU_meas hU_law hU_indep_data hU_iid j
  let G := bhCoreIntegrand (n := n) (m := m' + 1) w V q j
  have hG_meas : Measurable G :=
    measurable_bhCoreIntegrand h_cov.measurable_weight hV_meas q j
  have h_eq_G (ω : Ω) :
      (let p_vec : Fin (m' + 1) → ℝ := fun l ↦
          unweightedConformalPVal V (Z_cal ω) (Z_test ω l).1 (c_test ω l) (U ω l)
        if oracleUnweightedConformalPVal V (Z_cal ω) (Z_test ω j) (U ω j) ≤
            bhThreshold (Fin (m' + 1)) q
              (stepUpLeaveOneOutCount (bhThreshold (Fin (m' + 1)) q) p_vec j)
        then ENNReal.ofReal
          ((stepUpLeaveOneOutCount (bhThreshold (Fin (m' + 1)) q) p_vec j : ℝ)⁻¹ *
            (w (Z_test ω j).1)⁻¹)
        else 0) = G (core ω, rest_fn ω) := by
    have hK_eq :
        stepUpLeaveOneOutCount (bhThreshold (Fin (m' + 1)) q)
          (fun l ↦ unweightedConformalPVal V (Z_cal ω) (Z_test ω l).1 (c_test ω l) (U ω l)) j =
          bhLeaveOneOutRest q V j (Z_cal ω) (rest_fn ω) :=
      stepUpLeaveOneOutCount_congr (bhThreshold (Fin (m' + 1)) q) fun l hlj ↦ by
        simp [bhPValRest, hlj, rest_fn]
    change (if oracleUnweightedConformalPVal V (Z_cal ω) (Z_test ω j) (U ω j) ≤
          bhThreshold (Fin (m' + 1)) q
            (stepUpLeaveOneOutCount (bhThreshold (Fin (m' + 1)) q) _ j)
        then ENNReal.ofReal ((stepUpLeaveOneOutCount (bhThreshold (Fin (m' + 1)) q) _ j : ℝ)⁻¹ *
          (w (Z_test ω j).1)⁻¹) else 0) = G (core ω, rest_fn ω)
    rw [hK_eq]; rfl
  simp_rw [h_eq_G]
  have h_comp_lint :
      (∫⁻ ω : Ω, G (core ω, rest_fn ω) ∂μ) = ∫⁻ s, G s ∂(μ_core.prod ν_rest) := by
    rw [← h_map, lintegral_map hG_meas (h_core.prodMk h_rest)]
  rw [h_comp_lint, lintegral_prod_symm G hG_meas.aemeasurable]
  have h_ae_rest :
      ∀ᵐ rest : {ℓ : Fin (m' + 1) // ℓ ≠ j} → (𝒳 × 𝒴) × ℝ ∂ν_rest,
        ∀ ℓ : {ℓ : Fin (m' + 1) // ℓ ≠ j}, (rest ℓ).2 ∈ Set.Icc (0 : ℝ) 1 := by
    refine ae_all_iff.mpr fun ℓ ↦ ?_
    rw [ae_iff]
    have h_meas_set :
        MeasurableSet {r : {ℓ : Fin (m' + 1) // ℓ ≠ j} → (𝒳 × 𝒴) × ℝ |
          (r ℓ).2 ∉ Set.Icc (0 : ℝ) 1} :=
      measurableSet_Icc.compl.preimage (measurable_snd.comp (measurable_pi_apply ℓ))
    rw [Measure.map_apply h_rest h_meas_set]
    exact ae_iff.mp (ae_mem_Icc_of_map_eq_unitIntervalMeasure
      ((measurable_pi_apply ℓ.1).comp hU_meas) (hU_law ℓ.1))
  have h_rhs_eq :
      ENNReal.ofReal (q / ((m' : ℝ) + 1)) *
          ∫⁻ p : (Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴),
            ENNReal.ofReal (((n : ℝ) + 1) / ((∑ i : Fin n, w (p.1 i).1) + w p.2.1))
            ∂((Measure.pi fun _ : Fin n ↦ P).prod Q) =
        ∫⁻ _rest : {ℓ : Fin (m' + 1) // ℓ ≠ j} → (𝒳 × 𝒴) × ℝ,
          (ENNReal.ofReal (q / ((m' : ℝ) + 1)) *
            ∫⁻ p : (Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴),
              ENNReal.ofReal (((n : ℝ) + 1) / ((∑ i : Fin n, w (p.1 i).1) + w p.2.1))
              ∂((Measure.pi fun _ : Fin n ↦ P).prod Q)) ∂ν_rest := by
    rw [lintegral_const, measure_univ, mul_one]
  rw [h_rhs_eq]
  refine lintegral_mono_ae ?_
  filter_upwards [h_ae_rest] with rest h_u
  exact bh_core_lintegral_le h_cov hV_meas hq j rest h_u

private theorem lintegral_inv_sum_weights_eq_one {n : ℕ}
    {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ} (h_cov : IsCovariateShift P Q w) :
    ∫⁻ p : (Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴),
      ENNReal.ofReal (((n : ℝ) + 1) / ((∑ i : Fin n, w (p.1 i).1) + w p.2.1))
      ∂((Measure.pi fun _ : Fin n ↦ P).prod Q) = 1 := by
  have := h_cov.isProbabilityMeasure_left
  have := h_cov.isProbabilityMeasure_right
  let Φ : (Fin (n + 1) → 𝒳 × 𝒴) → ℝ≥0∞ := fun _ ↦ 1
  have h_id := IsCovariateShift.lintegral_div_weight_snoc_eq_sum_swap h_cov (n := n)
    (Φ := Φ) measurable_const
  have h_lhs :
      (∫⁻ p : (Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴),
        Φ (Fin.snoc p.1 p.2) / ENNReal.ofReal (w p.2.1)
        ∂((Measure.pi fun _ : Fin n ↦ P).prod Q)) = 1 := by
    have h_meas : Measurable fun p : (Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴) ↦
        (1 : ℝ≥0∞) / ENNReal.ofReal (w p.2.1) :=
      measurable_const.div
        ((h_cov.measurable_weight.comp (measurable_fst.comp measurable_snd)).ennreal_ofReal)
    rw [lintegral_prod_symm _ h_meas.aemeasurable]
    have h_inner (z_test : 𝒳 × 𝒴) :
        (∫⁻ _z_cal : Fin n → 𝒳 × 𝒴, (1 : ℝ≥0∞) / ENNReal.ofReal (w z_test.1)
          ∂(Measure.pi fun _ : Fin n ↦ P)) = (ENNReal.ofReal (w z_test.1))⁻¹ := by
      rw [lintegral_const, measure_univ, mul_one, one_div]
    simp_rw [h_inner]
    have h_w_meas : Measurable fun z : 𝒳 × 𝒴 ↦ (ENNReal.ofReal (w z.1))⁻¹ :=
      ((h_cov.measurable_weight.comp measurable_fst).ennreal_ofReal).inv
    rw [h_cov.lintegral_eq h_w_meas]
    have h_ae_one :
        (fun z : 𝒳 × 𝒴 ↦ ENNReal.ofReal (w z.1) * (ENNReal.ofReal (w z.1))⁻¹) =
          fun _ ↦ (1 : ℝ≥0∞) := by
      ext z
      exact ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (h_cov.weight_pos _)).ne'
        ENNReal.ofReal_ne_top
    rw [h_ae_one, lintegral_const, measure_univ, one_mul]
  have h_rhs_eq (p : (Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴)) :
      (∑ _k : Fin (n + 1), Φ ((Fin.snoc p.1 p.2) ∘ Equiv.swap _k (Fin.last n))) /
          (∑ i : Fin (n + 1),
            ENNReal.ofReal (w ((Fin.snoc p.1 p.2 : Fin (n + 1) → 𝒳 × 𝒴) i).1)) =
        ENNReal.ofReal (((n : ℝ) + 1) / ((∑ i : Fin n, w (p.1 i).1) + w p.2.1)) := by
    have h_num : (∑ _k : Fin (n + 1), (1 : ℝ≥0∞)) = ENNReal.ofReal ((n : ℝ) + 1) := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, ← ENNReal.ofReal_natCast,
        Nat.cast_add, Nat.cast_one]
    have h_den :
        (∑ i : Fin (n + 1),
            ENNReal.ofReal (w ((Fin.snoc p.1 p.2 : Fin (n + 1) → 𝒳 × 𝒴) i).1)) =
          ENNReal.ofReal ((∑ i : Fin n, w (p.1 i).1) + w p.2.1) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ h_cov.weight_nonneg _),
        Fin.sum_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last]
    have h_pos : 0 < (∑ i : Fin n, w (p.1 i).1) + w p.2.1 :=
      add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ h_cov.weight_nonneg _)
        (h_cov.weight_pos _)
    simp only [Φ]
    rw [h_num, h_den, ENNReal.ofReal_div_of_pos h_pos]
  simp_rw [← h_rhs_eq, ← h_id, h_lhs]

/-- Symmetrization identity showing `𝔼[(n + 1) / (∑_{i=1}^n w(X_i) + w(X_{n+1}))] = 1`
under `IsCovariateShift P Q w` on `(Measure.pi fun _ : Fin n ↦ P).prod Q`. -/
theorem integral_inv_sum_weights_eq_one {n : ℕ}
    {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ} (h_cov : IsCovariateShift P Q w) :
    ∫ p : (Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴),
      ((n : ℝ) + 1) / ((∑ i : Fin n, w (p.1 i).1) + w p.2.1)
      ∂((Measure.pi fun _ : Fin n ↦ P).prod Q) = 1 := by
  let μ_pq : Measure ((Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴)) := (Measure.pi fun _ : Fin n ↦ P).prod Q
  let g : (Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴) → ℝ := fun p ↦
    ((n : ℝ) + 1) / ((∑ i : Fin n, w (p.1 i).1) + w p.2.1)
  have hg_meas : Measurable g :=
    measurable_const.div ((Finset.measurable_fun_sum _ fun i _ ↦
      h_cov.measurable_weight.comp (measurable_fst.comp
        ((measurable_pi_apply i).comp measurable_fst))).add
      (h_cov.measurable_weight.comp (measurable_fst.comp measurable_snd)))
  have hg_nonneg : ∀ᵐ p ∂μ_pq, 0 ≤ g p := ae_of_all _ fun p ↦
    div_nonneg (by positivity) (add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun _ _ ↦ h_cov.weight_nonneg _) (h_cov.weight_pos _)).le
  rw [integral_eq_lintegral_of_nonneg_ae hg_nonneg hg_meas.aestronglyMeasurable,
    lintegral_inv_sum_weights_eq_one h_cov, ENNReal.toReal_one]

/-- **Theorem A.2** (`appendix.tex:78-92`, Appendix B.2
`\label{app:thm_bh_wfdr}`): applying `BH(q)` to the randomized unweighted conformal p-values
`{p_j^{nw}}_{j=1}^m` (`\eqref{eq:conformal_pval}`) under covariate shift `IsCovariateShift P Q w`
on an arbitrary probability space `(Ω, μ)` controls the inverse-weight selective false discovery
rate at `q * 𝔼[(n + 1) / (∑_{i=1}^n w(X_i) + w(X_{n+1}))]`. -/
theorem bhWeightedFDR {n m : ℕ}
    {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ} (h_cov : IsCovariateShift P Q w)
    [Preorder 𝒴] (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2})
    {V : 𝒳 → 𝒴 → ℝ} (hV_mono : IsMonotoneScore V) (hV_meas : Measurable (Function.uncurry V))
    {q : ℝ} (hq : 0 ≤ q)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} {Z_test : Ω → Fin m → 𝒳 × 𝒴} {c_test : Ω → Fin m → 𝒴}
    (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test) (hc_test : Measurable c_test)
    (hZ_cal_law : ∀ i : Fin n, μ.map (fun ω ↦ Z_cal ω i) = P)
    (hZ_test_law : ∀ j : Fin m, μ.map (fun ω ↦ Z_test ω j) = Q)
    (h_indep : ∀ j : Fin m, iIndepFun (fun (k : Fin n ⊕ Fin m) ω ↦
      Sum.elim (fun i ↦ Z_cal ω i)
        (fun l ↦ if l = j then Z_test ω j else ((Z_test ω l).1, c_test ω l)) k) μ)
    {U : Ω → Fin m → ℝ} (hU_meas : Measurable U)
    (hU_law : ∀ j : Fin m, μ.map (fun ω ↦ U ω j) = unitIntervalMeasure)
    (hU_indep_data : IndepFun U (fun ω ↦ (Z_cal ω, Z_test ω, c_test ω)) μ)
    (hU_iid : iIndepFun (fun j ω ↦ U ω j) μ) :
    let p_nw (ω : Ω) (l : Fin m) : ℝ :=
      unweightedConformalPVal V (Z_cal ω) (Z_test ω l).1 (c_test ω l) (U ω l)
    let R (ω : Ω) : Finset (Fin m) :=
      bhRejectionSet q (p_nw ω)
    let H0 (ω : Ω) : Finset (Fin m) :=
      @Finset.filter (Fin m) (fun j ↦ (Z_test ω j).2 ≤ c_test ω j)
        (Classical.decPred _) Finset.univ
    (∫ ω, weightedSelectiveFDP (fun j ↦ w (Z_test ω j).1) (R ω) (H0 ω) ∂μ) ≤
      q * ∫ p : (Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴),
        ((n : ℝ) + 1) / ((∑ i : Fin n, w (p.1 i).1) + w p.2.1)
        ∂((Measure.pi fun _ : Fin n ↦ P).prod Q) := by
  classical
  cases m with
  | zero =>
    intro p_nw R H0
    have h_lhs : (∫ ω, weightedSelectiveFDP (fun j ↦ w (Z_test ω j).1) (R ω) (H0 ω) ∂μ) = 0 := by
      have h_zero (ω : Ω) :
          weightedSelectiveFDP (fun j ↦ w (Z_test ω j).1) (R ω) (H0 ω) = 0 := by
        rw [weightedSelectiveFDP_def, Finset.sum_eq_zero fun x _ ↦ Fin.elim0 x, zero_div]
      simp_rw [h_zero, integral_zero]
    have h_rhs : 0 ≤ q * ∫ p : (Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴),
        ((n : ℝ) + 1) / ((∑ i : Fin n, w (p.1 i).1) + w p.2.1)
        ∂((Measure.pi fun _ : Fin n ↦ P).prod Q) := by
      rw [integral_inv_sum_weights_eq_one h_cov, mul_one]; exact hq
    linarith
  | succ m' =>
    intro p_nw R H0
    have := h_cov.isProbabilityMeasure_left
    have := h_cov.isProbabilityMeasure_right
    have hp_meas (l : Fin (m' + 1)) : Measurable fun ω : Ω ↦ p_nw ω l :=
      measurable_unweightedConformalPVal_fun hV_meas hZ_cal
        (measurable_fst.comp ((measurable_pi_apply l).comp hZ_test))
        ((measurable_pi_apply l).comp hc_test) ((measurable_pi_apply l).comp hU_meas)
    have hR_ind_meas (j : Fin (m' + 1)) :
        Measurable fun ω ↦ if j ∈ R ω then (1 : ℝ) else 0 := by
      have h_mem : ∀ ω, j ∈ R ω ↔
          0 < stepUpCount (bhThreshold (Fin (m' + 1)) q) (p_nw ω) ∧
            p_nw ω j ≤ bhThreshold (Fin (m' + 1)) q
              (stepUpCount (bhThreshold (Fin (m' + 1)) q) (p_nw ω)) := fun ω ↦ by
        change j ∈ stepUpSet (bhThreshold (Fin (m' + 1)) q) (p_nw ω) ↔ _
        exact mem_stepUpSet_iff _ _ _
      simp_rw [h_mem]
      have h_cnt := measurable_stepUpCount (bhThreshold (Fin (m' + 1)) q) hp_meas
      have h_thr := (Measurable.of_discrete (f := bhThreshold (Fin (m' + 1)) q)).comp h_cnt
      exact Measurable.ite ((measurableSet_lt measurable_const h_cnt).inter
        (measurableSet_le (hp_meas j) h_thr)) measurable_const measurable_const
    have hH0_ind_meas (j : Fin (m' + 1)) :
        Measurable fun ω ↦ if j ∈ H0 ω then (1 : ℝ) else 0 := by
      have h_mem : ∀ ω, j ∈ H0 ω ↔ (Z_test ω j).2 ≤ c_test ω j := fun ω ↦ by simp [H0]
      simp_rw [h_mem]
      exact Measurable.ite (hY_le.preimage
        ((measurable_snd.comp ((measurable_pi_apply j).comp hZ_test)).prodMk
          ((measurable_pi_apply j).comp hc_test))) measurable_const measurable_const
    have h_card_meas : Measurable fun ω ↦ max (#(R ω) : ℝ) 1 := by
      have h_eq : (fun ω ↦ (#(R ω) : ℕ)) =
          fun ω ↦ stepUpCount (bhThreshold (Fin (m' + 1)) q) (p_nw ω) := by
        ext ω
        exact card_stepUpSet ((monotone_bhThreshold (Fin (m' + 1)) hq).monotoneOn _) (p_nw ω)
      have h_nat := measurable_stepUpCount (bhThreshold (Fin (m' + 1)) q) hp_meas
      rw [← h_eq] at h_nat
      exact (Measurable.of_discrete (f := fun k : ℕ ↦ max (k : ℝ) 1)).comp h_nat
    have hFDP_eq (ω : Ω) :
        weightedSelectiveFDP (fun j ↦ w (Z_test ω j).1) (R ω) (H0 ω) =
          (∑ j : Fin (m' + 1),
            (if j ∈ R ω then (1 : ℝ) else 0) * (if j ∈ H0 ω then (1 : ℝ) else 0) *
              (w (Z_test ω j).1)⁻¹) / max (#(R ω) : ℝ) 1 := by
      rw [weightedSelectiveFDP_def]
      congr 1
      rw [show R ω ∩ H0 ω = Finset.univ.filter fun j ↦ j ∈ R ω ∧ j ∈ H0 ω by ext j; simp,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h1 : j ∈ R ω <;> by_cases h2 : j ∈ H0 ω <;> simp [h1, h2]
    have hFDP_meas :
        Measurable fun ω ↦ weightedSelectiveFDP (fun j ↦ w (Z_test ω j).1) (R ω) (H0 ω) := by
      simp_rw [hFDP_eq]
      refine (Finset.measurable_fun_sum _ fun j _ ↦ ?_).div h_card_meas
      exact ((hR_ind_meas j).mul (hH0_ind_meas j)).mul
        ((h_cov.measurable_weight.comp (measurable_fst.comp
          ((measurable_pi_apply j).comp hZ_test))).inv)
    have hFDP_nonneg (ω : Ω) :
        0 ≤ weightedSelectiveFDP (fun j ↦ w (Z_test ω j).1) (R ω) (H0 ω) := by
      rw [weightedSelectiveFDP_def]
      exact div_nonneg (Finset.sum_nonneg fun j _ ↦ inv_nonneg.mpr (h_cov.weight_nonneg _))
        (by positivity)
    have h_ae_u : ∀ᵐ ω ∂μ, ∀ j : Fin (m' + 1), U ω j ∈ Set.Icc (0 : ℝ) 1 :=
      ae_all_iff.mpr fun j ↦ ae_mem_Icc_of_map_eq_unitIntervalMeasure
        ((measurable_pi_apply j).comp hU_meas) (hU_law j)
    let g_coord (j : Fin (m' + 1)) (ω : Ω) : ℝ≥0∞ :=
      if oracleUnweightedConformalPVal V (Z_cal ω) (Z_test ω j) (U ω j) ≤
          bhThreshold (Fin (m' + 1)) q
            (stepUpLeaveOneOutCount (bhThreshold (Fin (m' + 1)) q) (p_nw ω) j)
      then ENNReal.ofReal
        ((stepUpLeaveOneOutCount (bhThreshold (Fin (m' + 1)) q) (p_nw ω) j : ℝ)⁻¹ *
          (w (Z_test ω j).1)⁻¹)
      else 0
    have h_pt_ae :
        ∀ᵐ ω ∂μ,
          ENNReal.ofReal (weightedSelectiveFDP (fun j ↦ w (Z_test ω j).1) (R ω) (H0 ω)) ≤
            ∑ j : Fin (m' + 1), g_coord j ω := by
      filter_upwards [h_ae_u] with ω hω_u
      have hwi (j : Fin (m' + 1)) : 0 ≤ (w (Z_test ω j).1)⁻¹ :=
        inv_nonneg.mpr (h_cov.weight_nonneg _)
      have h_real_le :
          weightedSelectiveFDP (fun j ↦ w (Z_test ω j).1) (R ω) (H0 ω) ≤
            ∑ j : Fin (m' + 1),
              if oracleUnweightedConformalPVal V (Z_cal ω) (Z_test ω j) (U ω j) ≤
                  bhThreshold (Fin (m' + 1)) q
                    (stepUpLeaveOneOutCount (bhThreshold (Fin (m' + 1)) q) (p_nw ω) j)
              then (stepUpLeaveOneOutCount (bhThreshold (Fin (m' + 1)) q) (p_nw ω) j : ℝ)⁻¹ *
                (w (Z_test ω j).1)⁻¹
              else 0 := by
        rw [weightedSelectiveFDP_def, Finset.sum_div,
          show R ω ∩ H0 ω = Finset.univ.filter fun j ↦ j ∈ R ω ∧ j ∈ H0 ω by ext j; simp,
          Finset.sum_filter]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        by_cases hjH : j ∈ H0 ω
        · have hj_le : (Z_test ω j).2 ≤ c_test ω j := by simpa [H0] using hjH
          have horc_le :
              oracleUnweightedConformalPVal V (Z_cal ω) (Z_test ω j) (U ω j) ≤ p_nw ω j :=
            oracleUnweightedConformalPVal_le_of_le hV_mono (Z_cal ω) (Z_test ω j) hj_le (hω_u j)
          have h_loo := bhRejectionSet_inv_card_eq_leaveOneOut hq (p_nw ω) j
          change (if j ∈ R ω then (max (#(R ω) : ℝ) 1)⁻¹ else 0) = _ at h_loo
          by_cases hjR : j ∈ R ω
          · have h_val :
                (w (Z_test ω j).1)⁻¹ / max (#(R ω) : ℝ) 1 =
                  (if j ∈ R ω then (max (#(R ω) : ℝ) 1)⁻¹ else 0) * (w (Z_test ω j).1)⁻¹ := by
              rw [ite_eq_left_iff.mpr fun h ↦ absurd hjR h]; ring
            rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hjR, hjH⟩ h, h_val, h_loo]
            have hp_le : p_nw ω j ≤ bhThreshold (Fin (m' + 1)) q
                (stepUpLeaveOneOutCount (bhThreshold (Fin (m' + 1)) q) (p_nw ω) j) := by
              have h_aux := h_loo
              rw [ite_eq_left_iff.mpr fun h ↦ absurd hjR h] at h_aux
              by_contra h_gt
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h h_gt] at h_aux
              have h_pos : (0 : ℝ) < (max (#(R ω) : ℝ) 1)⁻¹ := by positivity
              exact h_pos.ne' h_aux
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hp_le h,
              ite_eq_left_iff.mpr fun h ↦ absurd (horc_le.trans hp_le) h]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hjR]
            split_ifs <;>
              [exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hwi j); exact le_rfl]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hjH]
          split_ifs <;>
            [exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hwi j); exact le_rfl]
      refine (ENNReal.ofReal_le_ofReal h_real_le).trans_eq ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by
        split_ifs <;> [exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hwi j); exact le_rfl]]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [g_coord]; split_ifs <;> simp
    have h_lint_le :
        (∫⁻ ω, ENNReal.ofReal (weightedSelectiveFDP (fun j ↦ w (Z_test ω j).1) (R ω) (H0 ω))
            ∂μ) ≤
          ENNReal.ofReal q *
            ∫⁻ p : (Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴),
              ENNReal.ofReal (((n : ℝ) + 1) / ((∑ i : Fin n, w (p.1 i).1) + w p.2.1))
              ∂((Measure.pi fun _ : Fin n ↦ P).prod Q) := by
      have hg_meas (j : Fin (m' + 1)) : Measurable (g_coord j) := by
        have hK := measurable_stepUpLeaveOneOutCount (bhThreshold (Fin (m' + 1)) q) hp_meas j
        have ho := (measurable_oracleUnweighted_core hV_meas).comp
          ((hZ_cal.prodMk ((measurable_pi_apply j).comp hZ_test)).prodMk
            ((measurable_pi_apply j).comp hU_meas))
        have hthr := (Measurable.of_discrete (f := bhThreshold (Fin (m' + 1)) q)).comp hK
        have hwj := (h_cov.measurable_weight.comp (measurable_fst.comp
          ((measurable_pi_apply j).comp hZ_test))).inv
        exact Measurable.ite (measurableSet_le ho hthr)
          ((((Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ)⁻¹)).comp hK).mul
            hwj).ennreal_ofReal) measurable_const
      refine (lintegral_mono_ae h_pt_ae).trans ?_
      rw [lintegral_finsetSum Finset.univ fun j _ ↦ hg_meas j]
      have h_each (j : Fin (m' + 1)) :
          (∫⁻ ω, g_coord j ω ∂μ) ≤
            ENNReal.ofReal (q / ((m' : ℝ) + 1)) *
              ∫⁻ p : (Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴),
                ENNReal.ofReal (((n : ℝ) + 1) / ((∑ i : Fin n, w (p.1 i).1) + w p.2.1))
                ∂((Measure.pi fun _ : Fin n ↦ P).prod Q) :=
        bh_coord_bound_lintegral h_cov hV_meas hq hZ_cal hZ_test hc_test hZ_cal_law hZ_test_law
          h_indep hU_meas hU_law hU_indep_data hU_iid j
      refine (Finset.sum_le_sum fun j _ ↦ h_each j).trans_eq ?_
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc]
      congr 1
      have hm_pos : (0 : ℝ) < (m' : ℝ) + 1 := by positivity
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      push_cast
      field_simp [hm_pos.ne']
    rw [lintegral_inv_sum_weights_eq_one h_cov, mul_one] at h_lint_le
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hFDP_nonneg)
      hFDP_meas.aestronglyMeasurable, integral_inv_sum_weights_eq_one h_cov, mul_one]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h_lint_le).trans_eq
      (ENNReal.toReal_ofReal hq)

end WeightedBH

/-! ### Non-vacuity witness on `Fin 2` -/

section Witness

private theorem iIndepFun_fin1_sum_fin2_of_map_prod {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Fin 1 ⊕ Fin 2 → Ω → α} (hf : ∀ k, Measurable (f k))
    (j l : Fin 2) (hlj : l ≠ j) {ν₀ ν₁ ν₂ : Measure α}
    [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hmap : μ.map (fun ω ↦ (f (Sum.inl 0) ω, (f (Sum.inr j) ω, f (Sum.inr l) ω))) =
      ν₀.prod (ν₁.prod ν₂)) :
    iIndepFun f μ := by
  have hm₀ : μ.map (f (Sum.inl 0)) = ν₀ := by
    rw [show f (Sum.inl 0) = Prod.fst ∘
        (fun ω ↦ (f (Sum.inl 0) ω, (f (Sum.inr j) ω, f (Sum.inr l) ω))) from rfl,
      ← Measure.map_map measurable_fst ((hf _).prodMk ((hf _).prodMk (hf _))), hmap,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hm₁ : μ.map (f (Sum.inr j)) = ν₁ := by
    rw [show f (Sum.inr j) = (Prod.fst ∘ Prod.snd) ∘
        (fun ω ↦ (f (Sum.inl 0) ω, (f (Sum.inr j) ω, f (Sum.inr l) ω))) from rfl,
      ← Measure.map_map (measurable_fst.comp measurable_snd)
        ((hf _).prodMk ((hf _).prodMk (hf _))), hmap,
      ← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod, measure_univ, one_smul,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hm₂ : μ.map (f (Sum.inr l)) = ν₂ := by
    rw [show f (Sum.inr l) = (Prod.snd ∘ Prod.snd) ∘
        (fun ω ↦ (f (Sum.inl 0) ω, (f (Sum.inr j) ω, f (Sum.inr l) ω))) from rfl,
      ← Measure.map_map (measurable_snd.comp measurable_snd)
        ((hf _).prodMk ((hf _).prodMk (hf _))), hmap,
      ← Measure.map_map measurable_snd measurable_snd, Measure.map_snd_prod, measure_univ, one_smul,
      Measure.map_snd_prod, measure_univ, one_smul]
  refine (iIndepFun_iff_map_fun_eq_pi_map fun k ↦ (hf k).aemeasurable).mpr ?_
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have h_pre : (fun ω k ↦ f k ω) ⁻¹' (Set.univ.pi s) =
      (fun ω ↦ (f (Sum.inl 0) ω, (f (Sum.inr j) ω, f (Sum.inr l) ω))) ⁻¹'
        (s (Sum.inl 0) ×ˢ (s (Sum.inr j) ×ˢ s (Sum.inr l))) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    refine ⟨fun h ↦ ⟨h _, h _, h _⟩, fun ⟨h0, hj, hl⟩ k ↦ ?_⟩
    rcases k with i | k'
    · rw [Subsingleton.elim i 0]; exact h0
    · by_cases hk : k' = j
      · subst hk; exact hj
      · have hk' : k' = l := by fin_cases j <;> fin_cases l <;> fin_cases k' <;> simp_all
        subst hk'; exact hl
  have h_lhs : μ.map (fun ω k ↦ f k ω) (Set.univ.pi s) =
      ν₀ (s (Sum.inl 0)) * (ν₁ (s (Sum.inr j)) * ν₂ (s (Sum.inr l))) := by
    rw [Measure.map_apply (measurable_pi_iff.mpr hf) (MeasurableSet.univ_pi hs), h_pre,
      ← Measure.map_apply ((hf _).prodMk ((hf _).prodMk (hf _)))
        ((hs _).prod ((hs _).prod (hs _))), hmap, Measure.prod_prod, Measure.prod_prod]
  have h_rhs :
      (∏ k : Fin 1 ⊕ Fin 2, (μ.map (f k)) (s k)) =
        ν₀ (s (Sum.inl 0)) * (ν₁ (s (Sum.inr j)) * ν₂ (s (Sum.inr l))) := by
    rw [Fintype.prod_sum_type, Fin.prod_univ_one, hm₀]
    have hj_or : (j = 0 ∧ l = 1) ∨ (j = 1 ∧ l = 0) := by
      fin_cases j <;> fin_cases l <;> simp_all
    rcases hj_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [Fin.prod_univ_two, hm₁, hm₂]
    · rw [Fin.prod_univ_two, hm₁, hm₂, mul_comm (ν₂ _) (ν₁ _)]
  rw [h_lhs, h_rhs]

/-- Concrete non-vacuity witness for `bhWeightedFDR` on `Fin 2` (`m = 2`, `n = 1`) with genuine
covariate shift `P ≠ Q` on `Bool × ℝ` and non-constant correlated thresholds
`c_test ω 0 = c_test ω 1` driven by an independent coin, verifying all theorem hypotheses and
non-empty rejection with positive inverse-weight selective FDP at a realized point. -/
theorem bhWeightedFDR_witness_fin2 :
    let μ_b : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true +
      (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let P : Measure (Bool × ℝ) := μ_b.map fun b : Bool ↦ (b, if b then (1 : ℝ) else 0)
    let w : Bool → ℝ := fun b ↦ if b then 3 / 2 else 1 / 2
    let Q : Measure (Bool × ℝ) := P.withDensity fun z ↦ ENNReal.ofReal (w z.1)
    let V : Bool → ℝ → ℝ := fun _ y ↦ y
    let Ω := ((Fin 1 → Bool × ℝ) × ((Fin 2 → Bool × ℝ) × Bool)) × (Fin 2 → ℝ)
    let μ : Measure Ω :=
      ((Measure.pi fun _ : Fin 1 ↦ P).prod ((Measure.pi fun _ : Fin 2 ↦ Q).prod μ_b)).prod
        (Measure.pi fun _ : Fin 2 ↦ unitIntervalMeasure)
    let Z_cal : Ω → Fin 1 → Bool × ℝ := fun ω ↦ ω.1.1
    let Z_test : Ω → Fin 2 → Bool × ℝ := fun ω ↦ ω.1.2.1
    let c_test : Ω → Fin 2 → ℝ := fun ω _ ↦ if ω.1.2.2 then 1 else 0
    let U : Ω → Fin 2 → ℝ := fun ω ↦ ω.2
    IsCovariateShift P Q w ∧ P ≠ Q ∧
      IsMonotoneScore V ∧ Measurable (Function.uncurry V) ∧
      Measurable Z_cal ∧ Measurable Z_test ∧ Measurable c_test ∧ Measurable U ∧
      (∀ i : Fin 1, μ.map (fun ω ↦ Z_cal ω i) = P) ∧
      (∀ j : Fin 2, μ.map (fun ω ↦ Z_test ω j) = Q) ∧
      (∀ j : Fin 2, iIndepFun (fun (k : Fin 1 ⊕ Fin 2) ω ↦
        Sum.elim (fun i ↦ Z_cal ω i)
          (fun l ↦ if l = j then Z_test ω j else ((Z_test ω l).1, c_test ω l)) k) μ) ∧
      (∀ j : Fin 2, μ.map (fun ω ↦ U ω j) = unitIntervalMeasure) ∧
      IndepFun U (fun ω ↦ (Z_cal ω, Z_test ω, c_test ω)) μ ∧
      iIndepFun (fun j ω ↦ U ω j) μ ∧
      (∀ ω, c_test ω 0 = c_test ω 1) ∧
      μ {ω | c_test ω 0 = 0} = 1 / 2 ∧
      (∫ ω, weightedSelectiveFDP (fun j ↦ w (Z_test ω j).1)
          (bhRejectionSet (1 / 2 : ℝ) fun l ↦
            unweightedConformalPVal V (Z_cal ω) (Z_test ω l).1 (c_test ω l) (U ω l))
          (@Finset.filter (Fin 2) (fun j ↦ (Z_test ω j).2 ≤ c_test ω j)
            (Classical.decPred _) Finset.univ)
          ∂μ) ≤
        (1 / 2 : ℝ) * ∫ p : (Fin 1 → Bool × ℝ) × (Bool × ℝ),
          ((1 : ℝ) + 1) / ((∑ i : Fin 1, w (p.1 i).1) + w p.2.1)
          ∂((Measure.pi fun _ : Fin 1 ↦ P).prod Q) ∧
      (let ω₀ : Ω :=
          ((fun _ ↦ (true, (1 : ℝ)), (fun _ ↦ (false, (0 : ℝ)), false)), fun _ ↦ (1 / 4 : ℝ));
        0 < weightedSelectiveFDP (fun j ↦ w (Z_test ω₀ j).1)
          (bhRejectionSet (1 / 2 : ℝ) fun l ↦
            unweightedConformalPVal V (Z_cal ω₀) (Z_test ω₀ l).1 (c_test ω₀ l) (U ω₀ l))
          (@Finset.filter (Fin 2) (fun j ↦ (Z_test ω₀ j).2 ≤ c_test ω₀ j)
            (Classical.decPred _) Finset.univ)) := by
  intro μ_b P w Q V Ω μ Z_cal Z_test c_test U
  have hμ_prob : IsProbabilityMeasure μ_b := by
    constructor
    simp only [μ_b, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [show (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 from ENNReal.add_halves 1]
  have hP_prob : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr hμ_prob
  have hw_meas : Measurable w := Measurable.of_discrete
  have hw_pos : ∀ x, 0 < w x := by intro x; cases x <;> norm_num [w]
  have hQ_prob : IsProbabilityMeasure Q := by
    constructor
    dsimp only [Q]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hf_meas : Measurable fun z : Bool × ℝ ↦ ENNReal.ofReal (w z.1) :=
      (hw_meas.comp measurable_fst).ennreal_ofReal
    dsimp only [P]
    rw [lintegral_map hf_meas Measurable.of_discrete]
    simp only [μ_b, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul, w,
      ite_true, Bool.false_eq_true, ite_false]
    have h_half : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rw [h_half, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have h_cov : IsCovariateShift P Q w := ⟨hP_prob, hQ_prob, hw_meas, hw_pos, rfl⟩
  have hP_ne_Q : P ≠ Q := by
    intro h_eq
    have h1 := congrArg (fun ν : Measure (Bool × ℝ) ↦ ν {(true, (1 : ℝ))}) h_eq
    have hp : P {(true, (1 : ℝ))} = 1 / 2 := by
      dsimp only [P]
      rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
        show (fun b : Bool ↦ (b, if b then (1 : ℝ) else 0)) ⁻¹' {(true, (1 : ℝ))} = {true} by
          ext b; cases b <;> simp]
      simp [μ_b]
    have hq_val : Q {(true, (1 : ℝ))} = 3 / 4 := by
      dsimp only [Q]
      rw [withDensity_apply _ (measurableSet_singleton _), lintegral_singleton]
      simp only [w, ite_true, hp]
      have h_half : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      have h_tf : (3 / 4 : ℝ≥0∞) = ENNReal.ofReal (3 / 4) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
      rw [h_half, h_tf, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
    rw [hp, hq_val] at h1
    have h_toReal := congrArg ENNReal.toReal h1
    norm_num [ENNReal.toReal_div] at h_toReal
  have hV_mono : IsMonotoneScore V := fun _ _ _ h ↦ h
  have hV_meas : Measurable (Function.uncurry V) := measurable_snd
  have hY_le : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} := measurableSet_le'
  have hZ_cal_meas : Measurable Z_cal := measurable_fst.comp measurable_fst
  have hZ_test_meas : Measurable Z_test :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hc_test_meas : Measurable c_test :=
    measurable_pi_iff.mpr fun _ ↦
      (Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
        (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hU_meas : Measurable U := measurable_snd
  let μ_cal : Measure (Fin 1 → Bool × ℝ) := Measure.pi fun _ : Fin 1 ↦ P
  let μ_test : Measure (Fin 2 → Bool × ℝ) := Measure.pi fun _ : Fin 2 ↦ Q
  let μ_data_coin : Measure ((Fin 1 → Bool × ℝ) × ((Fin 2 → Bool × ℝ) × Bool)) :=
    μ_cal.prod (μ_test.prod μ_b)
  let μ_U : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ unitIntervalMeasure
  have h_cal_law (i : Fin 1) : μ.map (fun ω ↦ Z_cal ω i) = P := by
    rw [show (fun ω : Ω ↦ Z_cal ω i) =
        (fun f : Fin 1 → Bool × ℝ ↦ f i) ∘ Prod.fst ∘ Prod.fst from rfl,
      ← Measure.map_map (measurable_pi_apply i) (measurable_fst.comp measurable_fst),
      ← Measure.map_map measurable_fst measurable_fst,
      show μ = μ_data_coin.prod μ_U from rfl, Measure.map_fst_prod, measure_univ, one_smul,
      show μ_data_coin = μ_cal.prod (μ_test.prod μ_b) from rfl,
      Measure.map_fst_prod, measure_univ, one_smul,
      (measurePreserving_eval (fun _ : Fin 1 ↦ P) i).map_eq]
  have h_test_law (j : Fin 2) : μ.map (fun ω ↦ Z_test ω j) = Q := by
    rw [show (fun ω : Ω ↦ Z_test ω j) =
        (fun f : Fin 2 → Bool × ℝ ↦ f j) ∘ (Prod.fst ∘ Prod.snd) ∘ Prod.fst from rfl,
      ← Measure.map_map (measurable_pi_apply j)
        ((measurable_fst.comp measurable_snd).comp measurable_fst),
      ← Measure.map_map (measurable_fst.comp measurable_snd) measurable_fst,
      show μ = μ_data_coin.prod μ_U from rfl, Measure.map_fst_prod, measure_univ, one_smul,
      ← Measure.map_map measurable_fst measurable_snd,
      show μ_data_coin = μ_cal.prod (μ_test.prod μ_b) from rfl,
      Measure.map_snd_prod, measure_univ, one_smul,
      Measure.map_fst_prod, measure_univ, one_smul,
      (measurePreserving_eval (fun _ : Fin 2 ↦ Q) j).map_eq]
  have hU_law (j : Fin 2) : μ.map (fun ω ↦ U ω j) = unitIntervalMeasure := by
    rw [show (fun ω : Ω ↦ U ω j) = (fun u : Fin 2 → ℝ ↦ u j) ∘ Prod.snd from rfl,
      ← Measure.map_map (measurable_pi_apply j) measurable_snd,
      show μ = μ_data_coin.prod μ_U from rfl, Measure.map_snd_prod, measure_univ, one_smul,
      (measurePreserving_eval (fun _ : Fin 2 ↦ unitIntervalMeasure) j).map_eq]
  have hU_indep_data : IndepFun U (fun ω ↦ (Z_cal ω, Z_test ω, c_test ω)) μ := by
    let ψ : (Fin 1 → Bool × ℝ) × ((Fin 2 → Bool × ℝ) × Bool) →
        (Fin 1 → Bool × ℝ) × (Fin 2 → Bool × ℝ) × (Fin 2 → ℝ) :=
      fun d ↦ (d.1, d.2.1, fun _ ↦ if d.2.2 then 1 else 0)
    have hψ : Measurable ψ := measurable_fst.prodMk
      ((measurable_fst.comp measurable_snd).prodMk (measurable_pi_iff.mpr fun _ ↦
        (Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
          (measurable_snd.comp measurable_snd)))
    exact (indepFun_prod (μ := μ_data_coin) (ν := μ_U)
      measurable_id measurable_id).symm.comp measurable_id hψ
  have hU_iid : iIndepFun (fun j ω ↦ U ω j) μ := by
    refine (iIndepFun_iff_map_fun_eq_pi_map fun j ↦
      ((measurable_pi_apply j).comp hU_meas).aemeasurable).mpr ?_
    have h_lhs : μ.map (fun ω j ↦ U ω j) = μ_U := by
      change μ.map Prod.snd = μ_U
      rw [show μ = μ_data_coin.prod μ_U from rfl, Measure.map_snd_prod, measure_univ, one_smul]
    have h_rhs : Measure.pi (fun j : Fin 2 ↦ μ.map fun ω ↦ U ω j) = μ_U := by
      congr 1; funext j; exact hU_law j
    change μ.map (fun ω j ↦ U ω j) = Measure.pi fun j : Fin 2 ↦ μ.map fun ω ↦ U ω j
    rw [h_lhs, h_rhs]
  have h_indep (j : Fin 2) : iIndepFun (fun (k : Fin 1 ⊕ Fin 2) ω ↦
      Sum.elim (fun i ↦ Z_cal ω i)
        (fun l ↦ if l = j then Z_test ω j else ((Z_test ω l).1, c_test ω l)) k) μ := by
    let l : Fin 2 := if j = 0 then 1 else 0
    have hlj : l ≠ j := by fin_cases j <;> simp [l]
    let f : Fin 1 ⊕ Fin 2 → Ω → Bool × ℝ := fun k ω ↦
      Sum.elim (fun i ↦ Z_cal ω i)
        (fun r ↦ if r = j then Z_test ω j else ((Z_test ω r).1, c_test ω r)) k
    have hf (k : Fin 1 ⊕ Fin 2) : Measurable (f k) := by
      cases k with
      | inl i => exact (measurable_pi_apply i).comp hZ_cal_meas
      | inr r =>
        by_cases hrj : r = j
        · simp only [f, hrj, Sum.elim_inr, ↓reduceIte]
          exact (measurable_pi_apply j).comp hZ_test_meas
        · simp only [f, hrj, Sum.elim_inr, ↓reduceIte]
          exact (measurable_fst.comp ((measurable_pi_apply r).comp hZ_test_meas)).prodMk
            ((measurable_pi_apply r).comp hc_test_meas)
    let g_b : (Bool × ℝ) × Bool → Bool × ℝ := fun p ↦ (p.1.1, if p.2 then 1 else 0)
    have hg_b : Measurable g_b :=
      (measurable_fst.comp measurable_fst).prodMk
        ((Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
          measurable_snd)
    let ν₂ : Measure (Bool × ℝ) := (Q.prod μ_b).map g_b
    have hν₂_prob : IsProbabilityMeasure ν₂ :=
      (Measure.isProbabilityMeasure_map_iff hg_b.aemeasurable).mpr inferInstance
    have h_pair_test : μ_test.map (fun t : Fin 2 → Bool × ℝ ↦ (t j, t l)) = Q.prod Q := by
      have hiQ : iIndepFun (fun (r : Fin 2) (t : Fin 2 → Bool × ℝ) ↦ t r) μ_test :=
        iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
      rw [(hiQ.indepFun hlj.symm).map_prod_eq_prod_map_map (measurable_pi_apply j).aemeasurable
          (measurable_pi_apply l).aemeasurable,
        (measurePreserving_eval (fun _ : Fin 2 ↦ Q) j).map_eq,
        (measurePreserving_eval (fun _ : Fin 2 ↦ Q) l).map_eq]
    have h_cal_map : μ_cal.map (fun c : Fin 1 → Bool × ℝ ↦ c 0) = P :=
      (measurePreserving_eval (fun _ : Fin 1 ↦ P) 0).map_eq
    let φ_test : (Fin 2 → Bool × ℝ) → (Bool × ℝ) × (Bool × ℝ) := fun t ↦ (t j, t l)
    have hφ_test : Measurable φ_test := (measurable_pi_apply j).prodMk (measurable_pi_apply l)
    have h_tb : (μ_test.prod μ_b).map (fun p ↦ (p.1 j, (p.1 l, p.2))) = Q.prod (Q.prod μ_b) := by
      have h_assoc := MeasureTheory.measurePreserving_prodAssoc Q Q μ_b
      rw [show (fun p : (Fin 2 → Bool × ℝ) × Bool ↦ (p.1 j, (p.1 l, p.2))) =
          MeasurableEquiv.prodAssoc ∘ (Prod.map φ_test id) from rfl,
        ← Measure.map_map h_assoc.measurable (hφ_test.prodMap measurable_id),
        ← Measure.map_prod_map _ _ hφ_test measurable_id, Measure.map_id, h_pair_test,
        h_assoc.map_eq]
    have h_dc : μ_data_coin.map (fun d ↦ (d.1 0, (d.2.1 j, (d.2.1 l, d.2.2)))) =
        P.prod (Q.prod (Q.prod μ_b)) := by
      let ψ_tb : (Fin 2 → Bool × ℝ) × Bool → (Bool × ℝ) × (Bool × ℝ) × Bool :=
        fun p ↦ (p.1 j, (p.1 l, p.2))
      have hψ_tb : Measurable ψ_tb :=
        ((measurable_pi_apply j).comp measurable_fst).prodMk
          (((measurable_pi_apply l).comp measurable_fst).prodMk measurable_snd)
      rw [show (fun d : (Fin 1 → Bool × ℝ) × ((Fin 2 → Bool × ℝ) × Bool) ↦
          (d.1 0, (d.2.1 j, (d.2.1 l, d.2.2)))) =
          Prod.map (fun c : Fin 1 → Bool × ℝ ↦ c 0) ψ_tb from rfl,
        ← Measure.map_prod_map _ _ (measurable_pi_apply 0) hψ_tb, h_cal_map, h_tb]
    have h_map_f : μ.map (fun ω ↦ (f (Sum.inl 0) ω, (f (Sum.inr j) ω, f (Sum.inr l) ω))) =
        P.prod (Q.prod ν₂) := by
      have h_fst_ω : μ.map (fun ω : Ω ↦ ω.1) = μ_data_coin := by
        rw [show μ = μ_data_coin.prod μ_U from rfl, Measure.map_fst_prod, measure_univ, one_smul]
      let ψ_dc : (Fin 1 → Bool × ℝ) × ((Fin 2 → Bool × ℝ) × Bool) →
          (Bool × ℝ) × (Bool × ℝ) × ((Bool × ℝ) × Bool) :=
        fun d ↦ (d.1 0, (d.2.1 j, (d.2.1 l, d.2.2)))
      have hψ_dc : Measurable ψ_dc :=
        ((measurable_pi_apply 0).comp measurable_fst).prodMk
          (((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)).prodMk
            (((measurable_pi_apply l).comp (measurable_fst.comp measurable_snd)).prodMk
              (measurable_snd.comp measurable_snd)))
      have h_eq : (fun ω : Ω ↦ (f (Sum.inl 0) ω, (f (Sum.inr j) ω, f (Sum.inr l) ω))) =
          (Prod.map id (Prod.map id g_b)) ∘ ψ_dc ∘ Prod.fst := by
        ext ω <;> simp [f, hlj, g_b, c_test, ψ_dc, Z_cal, Z_test]
      rw [h_eq, ← Measure.map_map (measurable_id.prodMap (measurable_id.prodMap hg_b))
          (hψ_dc.comp measurable_fst),
        ← Measure.map_map hψ_dc measurable_fst, h_fst_ω, h_dc,
        ← Measure.map_prod_map _ _ measurable_id (measurable_id.prodMap hg_b),
        ← Measure.map_prod_map _ _ measurable_id hg_b, Measure.map_id, Measure.map_id]
    exact iIndepFun_fin1_sum_fin2_of_map_prod hf j l hlj h_map_f
  have hc_corr : ∀ ω : Ω, c_test ω 0 = c_test ω 1 := fun _ ↦ rfl
  have hc_nonconst : μ {ω : Ω | c_test ω 0 = 0} = 1 / 2 := by
    have h_set : {ω : Ω | c_test ω 0 = 0} =
        ((Set.univ ×ˢ (Set.univ ×ˢ ({false} : Set Bool))) ×ˢ Set.univ) := by
      ext ⟨⟨_, ⟨_, b⟩⟩, _⟩
      rw [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_prod, Set.mem_prod]
      cases b <;> simp [c_test]
    rw [h_set, show μ = μ_data_coin.prod μ_U from rfl, Measure.prod_prod,
      show μ_data_coin = μ_cal.prod (μ_test.prod μ_b) from rfl,
      Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, measure_univ,
      one_mul, one_mul, mul_one]
    simp [μ_b]
  have h_fdr := bhWeightedFDR h_cov hY_le hV_mono hV_meas (by norm_num : (0 : ℝ) ≤ 1 / 2)
    hZ_cal_meas hZ_test_meas hc_test_meas h_cal_law h_test_law h_indep
    hU_meas hU_law hU_indep_data hU_iid
  dsimp only at h_fdr; rw [Nat.cast_one] at h_fdr
  have h_fdp_pos :
      (let ω₀ : Ω :=
          ((fun _ ↦ (true, (1 : ℝ)), (fun _ ↦ (false, (0 : ℝ)), false)), fun _ ↦ (1 / 4 : ℝ));
        0 < weightedSelectiveFDP (fun j ↦ w (Z_test ω₀ j).1)
          (bhRejectionSet (1 / 2 : ℝ) fun l ↦
            unweightedConformalPVal V (Z_cal ω₀) (Z_test ω₀ l).1 (c_test ω₀ l) (U ω₀ l))
          (@Finset.filter (Fin 2) (fun j ↦ (Z_test ω₀ j).2 ≤ c_test ω₀ j)
            (Classical.decPred _) Finset.univ)) := by
    intro ω₀
    have hp_eq :
        (fun l : Fin 2 ↦
          unweightedConformalPVal V (Z_cal ω₀) (Z_test ω₀ l).1 (c_test ω₀ l) (U ω₀ l)) =
          fun _ : Fin 2 ↦ (1 / 8 : ℝ) := by
      ext l
      simp [unweightedConformalPVal_def, unweightedPValFromScores_def, V, Z_cal, Z_test,
        c_test, U, ω₀]
      norm_num
    have hR_eq :
        bhRejectionSet (1 / 2 : ℝ) (fun l : Fin 2 ↦
          unweightedConformalPVal V (Z_cal ω₀) (Z_test ω₀ l).1 (c_test ω₀ l) (U ω₀ l)) =
          Finset.univ := by
      rw [hp_eq]; ext j; simp only [bhRejectionSet_def, stepUpSet_def]
      have h_ge2 :
          2 ≤ stepUpCount (bhThreshold (Fin 2) (1 / 2)) (fun _ : Fin 2 ↦ (1 / 8 : ℝ)) := by
        refine le_stepUpCount_of_le_card_filter _ _ (k := 2) (by decide) le_rfl ?_
        have h_all : (Finset.univ.filter fun _l : Fin 2 ↦
            (1 / 8 : ℝ) ≤ bhThreshold (Fin 2) (1 / 2) 2) = Finset.univ := by
          ext _l; simp [bhThreshold_def]; norm_num
        rw [h_all]; simp
      have h_le2 := stepUpCount_le_card (bhThreshold (Fin 2) (1 / 2)) (fun _ : Fin 2 ↦ (1 / 8 : ℝ))
      have h_eq2 :
          stepUpCount (bhThreshold (Fin 2) (1 / 2)) (fun _ : Fin 2 ↦ (1 / 8 : ℝ)) = 2 :=
        le_antisymm (h_le2.trans_eq (Fintype.card_fin 2)) h_ge2
      rw [h_eq2]; simp [bhThreshold_def]; norm_num
    rw [weightedSelectiveFDP_def, hR_eq]
    have hH0 :
        @Finset.filter (Fin 2) (fun j ↦ (Z_test ω₀ j).2 ≤ c_test ω₀ j)
          (Classical.decPred _) Finset.univ = Finset.univ := by
      ext j; simp [Z_test, c_test, ω₀]
    rw [hH0, Finset.univ_inter]; norm_num [Z_test, w, ω₀]
  exact ⟨h_cov, hP_ne_Q, hV_mono, hV_meas, hZ_cal_meas, hZ_test_meas, hc_test_meas, hU_meas,
    h_cal_law, h_test_law, h_indep, hU_law, hU_indep_data, hU_iid, hc_corr, hc_nonconst,
    h_fdr, h_fdp_pos⟩

end Witness

end Papers.arxiv_2307_09291
