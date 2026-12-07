module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zifeng Zhang, Peng Ding, Wen Zhou, Haonan
   Wang, "With random regressors, least squares inference is robust to correlated errors with
   unknown correlation structure", arXiv:2410.05567, https://arxiv.org/abs/2410.05567v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_05567.LinearRegression
public import Papers.arxiv_2410_05567.SelfNormalized
public import Papers.arxiv_2410_05567.SubgaussianConcentration

import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Berry--Esseen Decomposition, Measurability, and Conditional Decoupling Tools

Shared Berry--Esseen decomposition (`Lemma S.18`), Fubini decoupling, conditional Berry--Esseen
bound for $u_j^\top Z^\top v_0$, measurability of OLS test statistics in $(Z, w)$, and third
moment bounds for self-normalized errors used by both `Coverage.lean` (Theorem 2.1) and
`Power.lean` (Theorem 3.1).

## Main declarations

- `sSup_abs_measureReal_le_sub_cdf_le`, `berryEsseenDecomp`: **Lemma S.18**.
- `measurable_matrix_inv`, `measurable_olsSigmaHatSq`, `measurable_olsStdErr_Zw`,
  `measurable_olsTestStat_Zw`: joint measurability in $(Z, w)$.
- `prob_indep_fubini_eq_integral`: Fubini decoupling for independent random variables.
- `deltaBerryEsseenBound_of_vec`: conditional Berry--Esseen bound on
  $\sup_t |\mathbb{P}(u^\top Z^\top v_0 \le t) - \Phi(t)|$.
- `integral_sum_abs_cube_selfNormErrorVec_le`: $\sum_i \mathbb{E}[|v_i|^3] \lesssim
  \lambda_{\min}^{-3/2}(V) n^{-1/2}$.

## Source correspondence

From `ArxivVersionFinal.tex` (`arXiv:2410.05567v1`):
- Lines 2198--2360 (`\label{lemma: BEB decomposition}`, Lemma S.18 & conditional Berry--Esseen).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder NNReal
  RealInnerProductSpace Topology

namespace Papers.arxiv_2410_05567

local instance instNonUnitalCFCMatrixBET {ι : Type*} [Fintype ι] :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix ι ι ℝ) IsSelfAdjoint := by
  classical
  open scoped Matrix.Norms.L2Operator in
  infer_instance

/-! ### 1. Berry--Esseen Decomposition (Lemma S.18) -/

section BerryEsseenDecomp

/-- General Berry--Esseen perturbation decomposition: for real random variables `T, S` on a
probability space and any `η ≥ 0`,
`sup_t |P(T ≤ t) - Φ(t)| ≤ P(|T - S| ≥ η) + sup_t |P(S ≤ t) - Φ(t)| + η / √(2π)`. -/
theorem sSup_abs_measureReal_le_sub_cdf_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (T S : Ω → ℝ) {η : ℝ} (hη : 0 ≤ η) :
    sSup (Set.range fun t : ℝ ↦ |P.real {ω | T ω ≤ t} - stdNormalCdf t|) ≤
      P.real {ω | η ≤ |T ω - S ω|} +
        sSup (Set.range fun t : ℝ ↦ |P.real {ω | S ω ≤ t} - stdNormalCdf t|) +
        η / Real.sqrt (2 * π) := by
  have hbdd_S : BddAbove (Set.range fun t : ℝ ↦ |P.real {ω | S ω ≤ t} - stdNormalCdf t|) :=
    ⟨2, by
      rintro _ ⟨t, rfl⟩
      refine (abs_sub _ _).trans ((add_le_add ?_ ?_).trans_eq one_add_one_eq_two)
      · rw [abs_of_nonneg measureReal_nonneg]
        exact (measureReal_mono (Set.subset_univ _) (measure_ne_top P _)).trans
          (by rw [probReal_univ])
      · rw [stdNormalCdf_def, abs_of_nonneg (cdf_nonneg _ _)]
        exact cdf_le_one _ _⟩
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨t, rfl⟩
  let Δ := sSup (Set.range fun u : ℝ ↦ |P.real {ω | S ω ≤ u} - stdNormalCdf u|)
  let Eη := {ω | η ≤ |T ω - S ω|}
  have h_cdf (x y : ℝ) : |stdNormalCdf x - stdNormalCdf y| ≤ |x - y| / Real.sqrt (2 * π) := by
    have h := ProbabilityTheory.abs_cdf_gaussianReal_sub_le 0 one_ne_zero x y
    simpa [stdNormalCdf_def, div_eq_inv_mul, mul_comm] using h
  have hup_set : {ω | T ω ≤ t} ⊆ Eη ∪ {ω | S ω ≤ t + η} := fun ω hω ↦ by
    simp only [Set.mem_union, Set.mem_ofPred_eq, Eη] at hω ⊢
    by_cases hE : η ≤ |T ω - S ω|
    · exact Or.inl hE
    · right
      have hlt : S ω - T ω < η :=
        (le_abs_self _).trans_lt (abs_sub_comm (T ω) (S ω) ▸ not_le.1 hE)
      linarith
  have hup_S : P.real {ω | S ω ≤ t + η} ≤ Δ + stdNormalCdf (t + η) := by
    have hle := le_csSup hbdd_S (Set.mem_range_self (t + η))
    linarith [(le_abs_self _).trans hle]
  have hup_phi : stdNormalCdf (t + η) - stdNormalCdf t ≤ η / Real.sqrt (2 * π) := by
    have h := (le_abs_self _).trans (h_cdf (t + η) t)
    simpa [abs_of_nonneg hη] using h
  have hup : P.real {ω | T ω ≤ t} - stdNormalCdf t ≤
      P.real Eη + Δ + η / Real.sqrt (2 * π) := by
    have hm := (measureReal_mono hup_set (measure_ne_top P _)).trans (measureReal_union_le Eη _)
    linarith
  have hlo_set : {ω | S ω ≤ t - η} ⊆ Eη ∪ {ω | T ω ≤ t} := fun ω hω ↦ by
    simp only [Set.mem_union, Set.mem_ofPred_eq, Eη] at hω ⊢
    by_cases hE : η ≤ |T ω - S ω|
    · exact Or.inl hE
    · right
      have hlt : T ω - S ω < η := (le_abs_self _).trans_lt (not_le.1 hE)
      linarith
  have hlo_S : stdNormalCdf (t - η) - Δ ≤ P.real {ω | S ω ≤ t - η} := by
    have hle := le_csSup hbdd_S (Set.mem_range_self (t - η))
    linarith [(neg_le_abs _).trans hle]
  have hlo_phi : stdNormalCdf t - stdNormalCdf (t - η) ≤ η / Real.sqrt (2 * π) := by
    have h := (le_abs_self _).trans (h_cdf t (t - η))
    simpa [abs_of_nonneg hη] using h
  have hlo : -(P.real Eη + Δ + η / Real.sqrt (2 * π)) ≤
      P.real {ω | T ω ≤ t} - stdNormalCdf t := by
    have hm := (measureReal_mono hlo_set (measure_ne_top P _)).trans (measureReal_union_le Eη _)
    linarith
  exact abs_le.2 ⟨hlo, hup⟩

/-- **Berry--Esseen decomposition for $T_j$ (Lemma S.18)** (`\label{lemma: BEB decomposition}`,
`arXiv:2410.05567v1` lines 2198--2215):
`sup_{t ∈ ℝ} |P(T_j ≤ t) - Φ(t)| ≤ P(|T_j - u_jᵀ Zᵀ v| ≥ η) + Δ + η / √(2π)`. -/
theorem berryEsseenDecomp {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {V : Matrix (Fin n) (Fin n) ℝ}
    {SigmaX : Matrix (Fin d) (Fin d) ℝ}
    (Z : Ω → Matrix (Fin n) (Fin d) ℝ) (w : Ω → Fin n → ℝ) (σ : ℝ)
    (β : Fin d → ℝ) (j : Fin d) {η : ℝ} (hη : 0 ≤ η) :
    let X := fun ω ↦ Z ω * CFC.sqrt SigmaX
    let ε := fun ω ↦ σ • (CFC.sqrt V *ᵥ w ω)
    let y := fun ω ↦ X ω *ᵥ β + ε ω
    let u := unitCovariateDir SigmaX j
    let v := fun ω ↦ selfNormErrorVec (ε ω)
    let T := fun ω ↦ olsTStat (X ω) (y ω) β j
    let S := fun ω ↦ u ⬝ᵥ ((Z ω)ᵀ *ᵥ v ω)
    sSup (Set.range fun t : ℝ ↦ |P.real {ω | T ω ≤ t} - stdNormalCdf t|) ≤
      P.real {ω | η ≤ |T ω - S ω|} +
        sSup (Set.range fun t : ℝ ↦ |P.real {ω | S ω ≤ t} - stdNormalCdf t|) +
        η / Real.sqrt (2 * π) :=
  sSup_abs_measureReal_le_sub_cdf_le _ _ hη

end BerryEsseenDecomp

/-! ### 2. Measurability, Fubini Decoupling, Conditional Berry--Esseen, and Third-Moment Bound -/

section Helpers

/-- Entrywise measurability of matrix inversion `M ↦ M⁻¹` on `Matrix ι ι ℝ`. -/
lemma measurable_matrix_inv {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Measurable (fun M : Matrix ι ι ℝ ↦ M⁻¹) := by
  have hdet : Continuous (fun M : Matrix ι ι ℝ ↦ M.det) := continuous_id.matrix_det
  have hadj : Continuous (fun M : Matrix ι ι ℝ ↦ M.adjugate) := continuous_id.matrix_adjugate
  have hinv_eq : (fun M : Matrix ι ι ℝ ↦ M⁻¹) = fun M ↦ (M.det)⁻¹ • M.adjugate := by
    ext M i j
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  rw [hinv_eq]
  exact hdet.measurable.inv.smul hadj.measurable

/-- Joint measurability of `(X, y) ↦ olsSigmaHatSq X y`. -/
lemma measurable_olsSigmaHatSq {n d : ℕ} :
    Measurable (fun p : Matrix (Fin n) (Fin d) ℝ × (Fin n → ℝ) ↦ olsSigmaHatSq p.1 p.2) := by
  have hG : Measurable (fun M : Matrix (Fin n) (Fin d) ℝ ↦
      (ProbabilityTheory.gramMatrix M)⁻¹) :=
    measurable_matrix_inv.comp (by
      change Measurable (fun M : Matrix (Fin n) (Fin d) ℝ ↦ Mᵀ * M)
      have hid : Continuous (fun M : Matrix (Fin n) (Fin d) ℝ ↦ M) := continuous_id
      exact (hid.matrix_transpose.matrix_mul hid).measurable)
  have hβ : Measurable (fun p : Matrix (Fin n) (Fin d) ℝ × (Fin n → ℝ) ↦
      ProbabilityTheory.multipleOlsEstimate p.1 p.2) := by
    simp only [ProbabilityTheory.multipleOlsEstimate_def]
    refine Measurable.of_eval fun j ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.measurable_sum Finset.univ fun k _ ↦
      ((hG.comp measurable_fst).eval_matrix).mul
        (Finset.measurable_sum Finset.univ fun i _ ↦
          (measurable_fst.eval_matrix).mul ((measurable_pi_apply i).comp measurable_snd))
  have hres : Measurable (fun p : Matrix (Fin n) (Fin d) ℝ × (Fin n → ℝ) ↦
      ProbabilityTheory.multipleOlsResidual p.1 p.2) := by
    refine Measurable.of_eval fun i ↦ ?_
    simp only [ProbabilityTheory.multipleOlsResidual_apply, Matrix.mulVec, dotProduct]
    exact ((measurable_pi_apply i).comp measurable_snd).sub
      (Finset.measurable_sum Finset.univ fun j _ ↦
        (measurable_fst.eval_matrix).mul ((measurable_pi_apply j).comp hβ))
  simp only [olsSigmaHatSq_def, ProbabilityTheory.olsObjective_multipleOlsEstimate]
  exact (Finset.measurable_sum Finset.univ fun i _ ↦
    ((measurable_pi_apply i).comp hres).pow_const 2).div_const _

/-- Joint measurability of `(Z, w) ↦ olsStdErr (Z * √Σ) (Z * √Σ *ᵥ β + σ • √V *ᵥ w) j`. -/
lemma measurable_olsStdErr_Zw {n d : ℕ} (SigmaX : Matrix (Fin d) (Fin d) ℝ)
    (V : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) (β : Fin d → ℝ) (j : Fin d) :
    Measurable (fun p : Matrix (Fin n) (Fin d) ℝ × (Fin n → ℝ) ↦
      olsStdErr (p.1 * CFC.sqrt SigmaX)
        ((p.1 * CFC.sqrt SigmaX) *ᵥ β + σ • (CFC.sqrt V *ᵥ p.2)) j) := by
  have hX : Measurable (fun p : Matrix (Fin n) (Fin d) ℝ × (Fin n → ℝ) ↦
      p.1 * CFC.sqrt SigmaX) :=
    ((continuous_fst.matrix_mul continuous_const) : Continuous _).measurable
  have hy : Measurable (fun p : Matrix (Fin n) (Fin d) ℝ × (Fin n → ℝ) ↦
      (p.1 * CFC.sqrt SigmaX) *ᵥ β + σ • (CFC.sqrt V *ᵥ p.2)) := by
    refine Measurable.of_eval fun i ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    refine (Finset.measurable_sum Finset.univ fun k _ ↦
      (hX.eval_matrix).mul measurable_const).add
      (measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦
        measurable_const.mul ((measurable_pi_apply k).comp measurable_snd)))
  have hGinv : Measurable (fun p : Matrix (Fin n) (Fin d) ℝ × (Fin n → ℝ) ↦
      (ProbabilityTheory.gramMatrix (p.1 * CFC.sqrt SigmaX))⁻¹ j j) :=
    (measurable_matrix_inv.comp (by
      refine Measurable.of_eval_matrix _ fun a b ↦ ?_
      simp only [ProbabilityTheory.gramMatrix_apply]
      exact Finset.measurable_sum Finset.univ fun i _ ↦
        (hX.eval_matrix).mul (hX.eval_matrix))).eval_matrix
  exact ((measurable_olsSigmaHatSq.comp (hX.prodMk hy)).mul hGinv).sqrt

/-- Joint measurability of `(Z, w) ↦ olsTestStat (Z * √Σ) (Z * √Σ *ᵥ β + σ • √V *ᵥ w) j`. -/
lemma measurable_olsTestStat_Zw {n d : ℕ} (SigmaX : Matrix (Fin d) (Fin d) ℝ)
    (V : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) (β : Fin d → ℝ) (j : Fin d) :
    Measurable (fun p : Matrix (Fin n) (Fin d) ℝ × (Fin n → ℝ) ↦
      olsTestStat (p.1 * CFC.sqrt SigmaX)
        ((p.1 * CFC.sqrt SigmaX) *ᵥ β + σ • (CFC.sqrt V *ᵥ p.2)) j) := by
  have hX : Measurable (fun p : Matrix (Fin n) (Fin d) ℝ × (Fin n → ℝ) ↦
      p.1 * CFC.sqrt SigmaX) :=
    ((continuous_fst.matrix_mul continuous_const) : Continuous _).measurable
  have hy : Measurable (fun p : Matrix (Fin n) (Fin d) ℝ × (Fin n → ℝ) ↦
      (p.1 * CFC.sqrt SigmaX) *ᵥ β + σ • (CFC.sqrt V *ᵥ p.2)) := by
    refine Measurable.of_eval fun i ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    refine (Finset.measurable_sum Finset.univ fun k _ ↦
      (hX.eval_matrix).mul measurable_const).add
      (measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦
        measurable_const.mul ((measurable_pi_apply k).comp measurable_snd)))
  have hGinv : Measurable (fun p : Matrix (Fin n) (Fin d) ℝ × (Fin n → ℝ) ↦
      (ProbabilityTheory.gramMatrix (p.1 * CFC.sqrt SigmaX))⁻¹) :=
    measurable_matrix_inv.comp (by
      refine Measurable.of_eval_matrix _ fun a b ↦ ?_
      simp only [ProbabilityTheory.gramMatrix_apply]
      exact Finset.measurable_sum Finset.univ fun i _ ↦
        (hX.eval_matrix).mul (hX.eval_matrix))
  have hnum : Measurable (fun p : Matrix (Fin n) (Fin d) ℝ × (Fin n → ℝ) ↦
      ProbabilityTheory.multipleOlsEstimate (p.1 * CFC.sqrt SigmaX)
        ((p.1 * CFC.sqrt SigmaX) *ᵥ β + σ • (CFC.sqrt V *ᵥ p.2)) j) := by
    simp only [ProbabilityTheory.multipleOlsEstimate_def, Matrix.mulVec, dotProduct]
    refine Finset.measurable_sum Finset.univ fun k _ ↦
      (hGinv.eval_matrix).mul (Finset.measurable_sum Finset.univ fun i _ ↦
        (hX.eval_matrix).mul ((measurable_pi_apply i).comp hy))
  exact hnum.div (measurable_olsStdErr_Zw SigmaX V σ β j)

/-- Fubini decoupling for two independent random objects `X` and `Y` on a probability space:
`P.real {(X, Y) ∈ E} = ∫ ω', P.real {(X ω, Y ω') ∈ E} ∂P`. -/
lemma prob_indep_fubini_eq_integral {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β}
    (hX : Measurable X) (hY : Measurable Y) (hXY : IndepFun X Y P)
    {E : Set (α × β)} (hE : MeasurableSet E) :
    P.real {ω | (X ω, Y ω) ∈ E} = ∫ ω', P.real {ω | (X ω, Y ω') ∈ E} ∂P ∧
      Measurable (fun y : β ↦ P.real {ω | (X ω, y) ∈ E}) := by
  let μX := P.map X
  let μY := P.map Y
  let E' : Set (β × α) := Prod.swap ⁻¹' E
  have hE' : MeasurableSet E' := hE.preimage measurable_swap
  have hm_enn : Measurable (fun y : β ↦ μX (Prod.mk y ⁻¹' E')) :=
    measurable_measure_prodMk_left hE'
  have hm_real : Measurable (fun y : β ↦ (μX (Prod.mk y ⁻¹' E')).toReal) := hm_enn.ennreal_toReal
  have hrew (y : β) : P.real {ω | (X ω, y) ∈ E} = (μX (Prod.mk y ⁻¹' E')).toReal := by
    rw [Measure.real, Measure.map_apply hX (hE'.preimage measurable_prodMk_left)]
    rfl
  refine ⟨?_, by simpa only [hrew] using hm_real⟩
  have hmap_pair : P.real {ω | (X ω, Y ω) ∈ E} = ((μY.prod μX) E').toReal := by
    rw [Measure.real, ← hXY.symm.map_prod_eq_prod_map_map hY.aemeasurable hX.aemeasurable,
      Measure.map_apply (hY.prodMk hX) hE']
    rfl
  rw [hmap_pair, Measure.prod_apply hE']
  have h_ae_lt : ∀ᵐ y ∂μY, μX (Prod.mk y ⁻¹' E') < ⊤ :=
    ae_of_all _ fun _ ↦ measure_lt_top _ _
  rw [← MeasureTheory.integral_toReal hm_enn.aemeasurable h_ae_lt,
    integral_map hY.aemeasurable hm_real.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ fun ω' ↦ (hrew (Y ω')).symm)

private lemma iIndepFun_row_dot_of_entries {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → Matrix (Fin n) (Fin d) ℝ}
    (hZ_meas : Measurable Z)
    (hZ_indep : iIndepFun (fun p : Fin n × Fin d ↦ fun ω ↦ Z ω p.1 p.2) P)
    (u : Fin d → ℝ) (v₀ : Fin n → ℝ) :
    iIndepFun ((Finset.range n).restrict fun i : ℕ ↦ fun ω : Ω ↦
      if hi : i < n then v₀ ⟨i, hi⟩ * (u ⬝ᵥ Z ω ⟨i, hi⟩) else 0) P := by
  have hrows : iIndepFun (fun (i : Fin n) (ω : Ω) (j : Fin d) ↦ Z ω i j) P := by
    rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦
      (Measurable.of_eval fun j ↦ hZ_meas.eval_matrix).aemeasurable]
    let e : (Fin n × Fin d → ℝ) ≃ᵐ (Fin n → Fin d → ℝ) :=
      { toFun := fun f i j ↦ f (i, j)
        invFun := fun g p ↦ g p.1 p.2
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        measurable_toFun := Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦
          measurable_pi_apply _
        measurable_invFun := Measurable.of_eval fun p ↦
          (measurable_pi_apply p.2).comp (measurable_pi_apply p.1) }
    have hrow (i : Fin n) : P.map (fun ω (j : Fin d) ↦ Z ω i j) =
        Measure.pi (fun j ↦ P.map (fun ω ↦ Z ω i j)) :=
      (hZ_indep.precomp (Prod.mk_right_injective i)).map_fun_eq_pi_map fun j ↦
        (hZ_meas.eval_matrix (i := i) (j := j)).aemeasurable
    have hmap : P.map (fun ω (p : Fin n × Fin d) ↦ Z ω p.1 p.2) =
        Measure.pi (fun p : Fin n × Fin d ↦ P.map (fun ω ↦ Z ω p.1 p.2)) :=
      (iIndepFun_iff_map_fun_eq_pi_map fun p ↦ (hZ_meas.eval_matrix).aemeasurable).1 hZ_indep
    have hsymm : (Measure.pi (fun i ↦ P.map (fun ω (j : Fin d) ↦ Z ω i j))).map e.symm =
        Measure.pi (fun p : Fin n × Fin d ↦ P.map (fun ω ↦ Z ω p.1 p.2)) := by
      refine (Measure.pi_eq fun s hs ↦ ?_).symm
      rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hs),
        show e.symm ⁻¹' (Set.univ.pi s) =
          Set.univ.pi (fun i ↦ Set.univ.pi (fun j ↦ s (i, j))) from by ext g; simp [e],
        Measure.pi_pi]
      simp_rw [hrow, Measure.pi_pi]
      exact (Fintype.prod_prod_type
        (fun p : Fin n × Fin d ↦ P.map (fun ω ↦ Z ω p.1 p.2) (s p))).symm
    rw [show (fun ω i j ↦ Z ω i j) = e ∘ (fun ω (p : Fin n × Fin d) ↦ Z ω p.1 p.2) from rfl,
      ← Measure.map_map e.measurable (Measurable.of_eval fun p ↦ hZ_meas.eval_matrix),
      hmap, ← hsymm, Measure.map_map e.measurable e.symm.measurable,
      show (⇑e ∘ ⇑e.symm) = id from funext fun _ ↦ rfl, Measure.map_id]
  have hcomp : iIndepFun (fun (i : Fin n) (ω : Ω) ↦ v₀ i * (u ⬝ᵥ Z ω i)) P :=
    hrows.comp (fun i (r : Fin d → ℝ) ↦ v₀ i * (u ⬝ᵥ r)) fun i ↦
      measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦
        measurable_const.mul (measurable_pi_apply k))
  let g : Finset.range n → Fin n := fun i ↦ ⟨i.1, Finset.mem_range.1 i.2⟩
  have hg_inj : Function.Injective g := fun a b hab ↦
    Subtype.ext (congrArg Fin.val hab)
  refine (hcomp.precomp hg_inj).congr (fun i ↦ ae_of_all _ fun ω ↦ ?_)
  simp [g, Finset.mem_range.1 i.2]

/-- Conditional Berry--Esseen bound for `u ⬝ᵥ (Zᵀ *ᵥ v₀)` with fixed unit vector `v₀`
and unit direction `u` (`‖u‖_2 = 1`, `‖v₀‖_2 = 1`). Used both in Theorem 2.1 (after Fubini
integration over `v`) and conditionally in Lemma S.21. -/
theorem deltaBerryEsseenBound_of_vec {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → Matrix (Fin n) (Fin d) ℝ} {K_z : ℝ} (hKz : 0 < K_z)
    (hZ_meas : Measurable Z)
    (hZ_indep : iIndepFun (fun p : Fin n × Fin d ↦ fun ω ↦ Z ω p.1 p.2) P)
    (hZ_mean : ∀ i j, ∫ ω, Z ω i j ∂P = 0)
    (hZ_var : ∀ i j, Var[fun ω ↦ Z ω i j; P] = 1)
    (hZ_psi2 : ∀ i j, eLuxemburgNorm (expPowerYoung 2) (fun ω ↦ Z ω i j) P ≤ ENNReal.ofReal K_z)
    {u : Fin d → ℝ} (hu : ‖WithLp.toLp 2 u‖ = 1)
    {v₀ : Fin n → ℝ} (hv₀ : ‖WithLp.toLp 2 v₀‖ = 1) :
    sSup (Set.range fun t : ℝ ↦
        |P.real {ω | u ⬝ᵥ ((Z ω)ᵀ *ᵥ v₀) ≤ t} - stdNormalCdf t|) ≤
      81 * (Real.sqrt 48 * K_z) ^ 3 * ∑ i : Fin n, |v₀ i| ^ 3 := by
  let rowDot : Fin n → Ω → ℝ := fun i ω ↦ u ⬝ᵥ Z ω i
  let X : ℕ → Ω → ℝ := fun i ω ↦ if hi : i < n then v₀ ⟨i, hi⟩ * rowDot ⟨i, hi⟩ ω else 0
  have hrow_meas (i : Fin n) : Measurable (rowDot i) :=
    Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_const.mul (hZ_meas.eval_matrix (i := i) (j := k))
  have hrow_mean (i : Fin n) : ∫ ω, rowDot i ω ∂P = 0 := by
    have hint (k : Fin d) : Integrable (fun ω ↦ Z ω i k) P :=
      (memLp_two_of_variance_ne_zero (hZ_meas.eval_matrix.aestronglyMeasurable)
        (by rw [hZ_var i k]; exact one_ne_zero)).integrable one_le_two
    simp only [rowDot, dotProduct]
    rw [integral_finsetSum Finset.univ fun k _ ↦ (hint k).const_mul _]
    simp [integral_const_mul, hZ_mean]
  have hu_sq : ∑ k : Fin d, u k ^ 2 = 1 := by
    have := EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 u)
    rw [hu, one_pow] at this
    simpa [PiLp.toLp_apply] using this.symm
  have hrow_sq (i : Fin n) : ∫ ω, rowDot i ω ^ 2 ∂P = 1 := by
    have hind_row := hZ_indep.precomp (Prod.mk_right_injective i)
    have hm (k : Fin d) : MemLp (fun ω ↦ u k * Z ω i k) 2 P :=
      (memLp_two_of_variance_ne_zero (hZ_meas.eval_matrix.aestronglyMeasurable)
        (by rw [hZ_var i k]; exact one_ne_zero)).const_mul (u k)
    have hsum_mem : MemLp (∑ k : Fin d, fun ω ↦ u k * Z ω i k) 2 P := by
      simpa only [Finset.sum_fn] using memLp_finsetSum Finset.univ fun k _ ↦ hm k
    have hsum_eq : rowDot i = ∑ k : Fin d, fun ω ↦ u k * Z ω i k := by
      ext ω; simp [rowDot, dotProduct]
    have hv := variance_eq_sub hsum_mem
    rw [show ∫ ω, (∑ k : Fin d, fun ω' ↦ u k * Z ω' i k) ω ∂P = 0 by
        rw [← hsum_eq]; exact hrow_mean i,
      zero_pow two_ne_zero, sub_zero] at hv
    rw [show (fun ω ↦ rowDot i ω ^ 2) = fun ω ↦ ((∑ k : Fin d, fun ω' ↦ u k * Z ω' i k) ^ 2) ω
        from funext fun ω ↦ by rw [Pi.pow_apply, ← hsum_eq],
      ← hv, IndepFun.variance_sum (fun k _ ↦ hm k) fun k _ l _ hkl ↦
        (hind_row.indepFun hkl).comp (measurable_const_mul _) (measurable_const_mul _)]
    simp [variance_const_mul, hZ_var, hu_sq]
  have hrow_psi2 (i : Fin n) :
      eLuxemburgNorm (expPowerYoung 2) (rowDot i) P ≤ ENNReal.ofReal (Real.sqrt 48 * K_z) := by
    have hind_row := hZ_indep.precomp (Prod.mk_right_injective i)
    have hnorm_k (k : Fin d) :
        eLuxemburgNorm (expPowerYoung 2) (fun ω ↦ u k * Z ω i k) P ≤
          ENNReal.ofReal (|u k| * K_z) := by
      rw [show (fun ω ↦ u k * Z ω i k) = u k • fun ω ↦ Z ω i k from rfl,
        eLuxemburgNorm_const_smul_of_map_zero (expPowerYoung_zero two_pos) (u k) _ P,
        Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_mul (abs_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hZ_psi2 i k) zero_le
    refine (eLuxemburgNorm_expPowerYoung_two_sum_le_of_iIndepFun (s := Finset.univ)
      (hind_row.comp (fun k x ↦ u k * x) fun _ ↦ measurable_const_mul _)
      (fun k _ ↦ (measurable_const_mul _ |>.comp hZ_meas.eval_matrix).aestronglyMeasurable)
      (fun k _ ↦ by
        dsimp only [Function.comp_apply]
        rw [integral_const_mul, hZ_mean i k, mul_zero])
      (fun _ _ ↦ by positivity) (fun k _ ↦ hnorm_k k)).trans_eq ?_
    simp_rw [mul_pow, sq_abs, ← Finset.sum_mul, hu_sq, one_mul]
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hKz.le]
  have hrow_cube (i : Fin n) :
      Integrable (fun ω ↦ |rowDot i ω| ^ 3) P ∧
        ∫ ω, |rowDot i ω| ^ 3 ∂P ≤ 3 * (Real.sqrt 48 * K_z) ^ 3 :=
    integrable_abs_pow_three_and_integral_le_of_eLuxemburgNorm_two
      (hrow_meas i).aestronglyMeasurable (by positivity) (hrow_psi2 i)
  have hX_aem (i : ℕ) (hi : i < n) : AEMeasurable (X i) P := by
    refine Measurable.aemeasurable ?_
    simp only [X, dite_eq_left hi]
    exact measurable_const.mul (hrow_meas _)
  have hX_ind : iIndepFun ((Finset.range n).restrict X) P :=
    iIndepFun_row_dot_of_entries hZ_meas hZ_indep u v₀
  have hX_int3 (i : ℕ) (hi : i < n) : Integrable (fun ω ↦ |X i ω| ^ 3) P := by
    simp only [X, dite_eq_left hi, abs_mul, mul_pow]
    exact (hrow_cube ⟨i, hi⟩).1.const_mul _
  have hX_mean (i : ℕ) (hi : i < n) : ∫ ω, X i ω ∂P = 0 := by
    simp only [X, dite_eq_left hi, integral_const_mul, hrow_mean ⟨i, hi⟩, mul_zero]
  have hv_sq : ∑ i : Fin n, v₀ i ^ 2 = 1 := by
    have := EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 v₀)
    rw [hv₀, one_pow] at this
    simpa [PiLp.toLp_apply] using this.symm
  have hB_eq : ∑ j ∈ Finset.range n, ∫ ω, X j ω ^ 2 ∂P = 1 := by
    rw [Finset.sum_range fun i ↦ ∫ ω, X i ω ^ 2 ∂P]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hv_sq
    simp only [X, dite_eq_left i.isLt, mul_pow, integral_const_mul, hrow_sq, mul_one]
  have hB_pos : 0 < ∑ j ∈ Finset.range n, ∫ ω, X j ω ^ 2 ∂P := hB_eq ▸ zero_lt_one
  have hsum_eq (ω : Ω) : (√(∑ j ∈ Finset.range n, ∫ ω', X j ω' ^ 2 ∂P))⁻¹ *
      ∑ j ∈ Finset.range n, X j ω = u ⬝ᵥ ((Z ω)ᵀ *ᵥ v₀) := by
    rw [hB_eq, Real.sqrt_one, inv_one, one_mul, Finset.sum_range fun i ↦ X i ω]
    have hX_fin (i : Fin n) : X i.1 ω = v₀ i * (u ⬝ᵥ Z ω i) := by
      simp [X, i.isLt, rowDot]
    have hdot_lhs : (∑ i : Fin n, X i.1 ω) =
        ∑ i : Fin n, ∑ k : Fin d, v₀ i * (u k * Z ω i k) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hX_fin i]; simp only [dotProduct, Finset.mul_sum]
    have hdot_rhs : u ⬝ᵥ ((Z ω)ᵀ *ᵥ v₀) =
        ∑ k : Fin d, ∑ i : Fin n, u k * (Z ω i k * v₀ i) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
    rw [hdot_lhs, hdot_rhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hbe := ProbabilityTheory.sSup_abs_measureReal_sum_le_sub_cdf_gaussianReal_le_div
    hX_aem hX_ind hX_int3 hX_mean hB_pos
  have hrange : (Set.range fun t : ℝ ↦
      |P.real {ω | u ⬝ᵥ ((Z ω)ᵀ *ᵥ v₀) ≤ t} - stdNormalCdf t|) =
      Set.range fun t : ℝ ↦ |P.real {ω | (√(∑ j ∈ Finset.range n, ∫ ω', X j ω' ^ 2 ∂P))⁻¹ *
        ∑ j ∈ Finset.range n, X j ω ≤ t} - cdf (gaussianReal 0 1) t| := by
    congr 1; ext t; simp only [hsum_eq, stdNormalCdf_def]
  rw [hrange]
  refine hbe.trans ?_
  rw [hB_eq, Real.sqrt_one, one_pow, div_one]
  have hcube_le : ∑ j ∈ Finset.range n, ∫ ω, |X j ω| ^ 3 ∂P ≤
      3 * (Real.sqrt 48 * K_z) ^ 3 * ∑ i : Fin n, |v₀ i| ^ 3 := by
    rw [Finset.sum_range fun i ↦ ∫ ω, |X i ω| ^ 3 ∂P, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [X, dite_eq_left i.isLt]
    simp_rw [abs_mul, mul_pow]
    rw [integral_const_mul]
    calc
      |v₀ i| ^ 3 * ∫ ω, |rowDot i ω| ^ 3 ∂P
          ≤ |v₀ i| ^ 3 * (3 * (Real.sqrt 48 * K_z) ^ 3) :=
            mul_le_mul_of_nonneg_left (hrow_cube i).2 (pow_nonneg (abs_nonneg _) 3)
      _ = 3 * (Real.sqrt 48 ^ 3 * K_z ^ 3) * |v₀ i| ^ 3 := by ring
  exact (mul_le_mul_of_nonneg_left hcube_le (by norm_num)).trans_eq (by ring)

/-- Sub-Gaussian Orlicz $\psi_2$-norm bound $\|v_i\|_{\psi_2} \le \sqrt{5} \,
(n \, c \, \lambda_{\min}(V))^{-1/2}$ for the coordinates of the self-normalized error vector
$v = \varepsilon / \|\varepsilon\|_2$, deduced from Lemma A.1
(`\label{lemma: self-normlz epsilon sub-G property}`, `ArxivVersionFinal.tex:L1164`). -/
theorem eLuxemburgNorm_two_selfNormErrorVec_le {n : ℕ} [NeZero n] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V.PosDef) (hV_tr : V.trace = (n : ℝ)) {w : Ω → Fin n → ℝ} (hw_meas : Measurable w)
    (hw_indep : iIndepFun (fun i ω ↦ w ω i) P) (hw_mean : ∀ i : Fin n, ∫ ω, w ω i ∂P = 0)
    (hw_var : ∀ i : Fin n, Var[fun ω ↦ w ω i; P] = 1) {K_w : ℝ} (hKw : 0 < K_w)
    (hw_psi2 : ∀ i, eLuxemburgNorm (expPowerYoung 2) (fun ω ↦ w ω i) P ≤ ENNReal.ofReal K_w)
    {σ V_lo V_up : ℝ} (hσ : σ ≠ 0) (hVlo : 0 < V_lo) (hVup : 0 < V_up)
    (hV_diag : ∀ i : Fin n, V i i ≤ V_up / V_lo)
    (hε0 : P {ω | σ • (CFC.sqrt V *ᵥ w ω) = 0} = 0) (i : Fin n) :
    let c := selfNormTailConst K_w V_lo V_up
    let lamMin := hV.isHermitian.minEigenvalue
    eLuxemburgNorm (expPowerYoung 2)
      (fun ω ↦ selfNormErrorVec (σ • (CFC.sqrt V *ᵥ w ω)) i) P ≤
      ENNReal.ofReal (Real.sqrt 5 * (Real.sqrt ((n : ℝ) * (c * lamMin)))⁻¹) := by
  dsimp only
  set c := selfNormTailConst K_w V_lo V_up
  set lamMin := hV.isHermitian.minEigenvalue
  have hc_pos := selfNormTailConst_pos hKw hVlo hVup
  have hlam_pos := hV.minEigenvalue_pos
  have hcl_pos : 0 < c * lamMin := mul_pos hc_pos hlam_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  let s : ℝ := (Real.sqrt (c * lamMin))⁻¹
  have hs_pos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr hcl_pos)
  have hS_meas : Measurable (fun ω ↦ σ • (CFC.sqrt V *ᵥ w ω)) := by
    refine Measurable.of_eval fun j ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_const.mul ((measurable_pi_apply k).comp hw_meas))
  let Y : Ω → ℝ := fun ω ↦ Real.sqrt n * selfNormErrorVec (σ • (CFC.sqrt V *ᵥ w ω)) i
  have hsnv : Measurable (fun ε : Fin n → ℝ ↦ selfNormErrorVec ε i) := by
    simp only [selfNormErrorVec_def, Pi.smul_apply, smul_eq_mul]
    exact ((continuous_norm.comp
      (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ))).measurable.inv).mul (measurable_pi_apply i)
  have hY_meas : Measurable Y := measurable_const.mul (hsnv.comp hS_meas)
  have htail (t : ℝ) (ht : 0 ≤ t) :
      P {ω | t ≤ ‖Y ω‖} ≤ ENNReal.ofReal (4 * Real.exp (-((t / s) ^ 2))) := by
    have hset : {ω | t ≤ ‖Y ω‖} =
        {ω | t ≤ Real.sqrt n * |selfNormErrorVec (σ • (CFC.sqrt V *ᵥ w ω)) i|} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Y, Real.norm_eq_abs, abs_mul, abs_of_nonneg hsn_pos.le]
    rw [hset, ← ENNReal.ofReal_toReal (measure_ne_top P _), ← Measure.real_def]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp_eq : -((t / s) ^ 2) = -c * lamMin * t ^ 2 := by
      dsimp only [s]; rw [div_inv_eq_mul, mul_pow, Real.sq_sqrt hcl_pos.le]; ring
    rw [hexp_eq]
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        Real.exp_zero, mul_one]
      exact (measureReal_mono (Set.subset_univ _) (measure_ne_top P _)).trans
        (by rw [probReal_univ]; norm_num)
    · exact prob_sqrt_card_abs_selfNormErrorVec_ge hV hV_tr hw_meas hw_indep hw_mean hw_var
        hKw hw_psi2 hσ hVlo hVup (hV_diag i) hε0 ht_pos
  have hnorm := eLuxemburgNorm_expPowerYoung_two_le_of_tail hY_meas.aestronglyMeasurable
    (by norm_num : (0 : ℝ) < 4) hs_pos htail
  rw [show (1 : ℝ) + 4 = 5 by norm_num] at hnorm
  have hrew : (fun ω ↦ selfNormErrorVec (σ • (CFC.sqrt V *ᵥ w ω)) i) = (Real.sqrt n)⁻¹ • Y := by
    ext ω; simp [Y, inv_mul_cancel_left₀ hsn_pos.ne']
  rw [hrew, eLuxemburgNorm_const_smul_of_map_zero (expPowerYoung_zero two_pos) (Real.sqrt n)⁻¹,
    Real.eNorm_eq_ofReal_abs, abs_of_pos (inv_pos.mpr hsn_pos)]
  refine (mul_le_mul_of_nonneg_left hnorm zero_le).trans_eq ?_
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hsn_pos.le)]
  congr 1
  dsimp only [s]
  rw [Real.sqrt_mul hn_pos.le, mul_inv]
  ring

/-- Specialization of `eLuxemburgNorm_two_selfNormErrorVec_le` under `RegularityConditions`
(`\label{lemma: self-normlz epsilon sub-G property}`, `ArxivVersionFinal.tex:L1164`). -/
theorem RegularityConditions.eLuxemburgNorm_two_selfNormErrorVec_le {n₀ : ℕ} {d : ℕ → ℕ}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {V : ∀ n, Matrix (Fin n) (Fin n) ℝ} {SigmaX : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ}
    {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (d n)) ℝ} {w : ∀ n, Ω n → Fin n → ℝ} {σ : ℕ → ℝ}
    {K_w K_z V_lo V_up : ℝ} (h : RegularityConditions n₀ d P V SigmaX Z w σ K_w K_z V_lo V_up)
    {n : ℕ} [NeZero n] (hn : n₀ ≤ n) (i : Fin n) :
    let c := selfNormTailConst K_w V_lo V_up
    let lamMin := (h.V_posDef n hn).isHermitian.minEigenvalue
    eLuxemburgNorm (expPowerYoung 2)
      (fun ω ↦ selfNormErrorVec (σ n • (CFC.sqrt (V n) *ᵥ w n ω)) i) (P n) ≤
      ENNReal.ofReal (Real.sqrt 5 * (Real.sqrt ((n : ℝ) * (c * lamMin)))⁻¹) :=
  have : IsProbabilityMeasure (P n) := h.prob n hn
  Papers.arxiv_2410_05567.eLuxemburgNorm_two_selfNormErrorVec_le (h.V_posDef n hn)
    (h.V_trace n hn) (h.w_meas n hn) (h.w_indep n hn) (h.w_mean n hn) (h.w_var n hn) h.K_w_pos
    (h.w_psi2 n hn) (h.σ_pos n hn).ne' h.V_lo_pos h.V_up_pos (fun j ↦ h.diag_V_le hn j)
    (h.ae_eps_ne_zero hn) i

/-- Bound on `∑ i, E[|v_i|^3]` via Lemma A.1 and `eLuxemburgNorm_expPowerYoung_two_le_of_tail`. -/
lemma integral_sum_abs_cube_selfNormErrorVec_le {n : ℕ} [NeZero n] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V.PosDef) (hV_tr : V.trace = (n : ℝ)) {w : Ω → Fin n → ℝ} (hw_meas : Measurable w)
    (hw_indep : iIndepFun (fun i ω ↦ w ω i) P) (hw_mean : ∀ i : Fin n, ∫ ω, w ω i ∂P = 0)
    (hw_var : ∀ i : Fin n, Var[fun ω ↦ w ω i; P] = 1) {K_w : ℝ} (hKw : 0 < K_w)
    (hw_psi2 : ∀ i, eLuxemburgNorm (expPowerYoung 2) (fun ω ↦ w ω i) P ≤ ENNReal.ofReal K_w)
    {σ V_lo V_up : ℝ} (hσ : σ ≠ 0) (hVlo : 0 < V_lo) (hVup : 0 < V_up)
    (hV_diag : ∀ i : Fin n, V i i ≤ V_up / V_lo)
    (hε0 : P {ω | σ • (CFC.sqrt V *ᵥ w ω) = 0} = 0) :
    let c := selfNormTailConst K_w V_lo V_up
    let lamMin := hV.isHermitian.minEigenvalue
    ∑ i : Fin n, ∫ ω, |selfNormErrorVec (σ • (CFC.sqrt V *ᵥ w ω)) i| ^ 3 ∂P ≤
      15 * Real.sqrt 5 * (c * lamMin) ^ (-(3 / 2 : ℝ)) * (Real.sqrt n)⁻¹ := by
  dsimp only
  set c := selfNormTailConst K_w V_lo V_up
  set lamMin := hV.isHermitian.minEigenvalue
  have hc_pos := selfNormTailConst_pos hKw hVlo hVup
  have hlam_pos := hV.minEigenvalue_pos
  have hcl_pos : 0 < c * lamMin := mul_pos hc_pos hlam_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  let s : ℝ := (Real.sqrt (c * lamMin))⁻¹
  have hs_pos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr hcl_pos)
  have hS_meas : Measurable (fun ω ↦ σ • (CFC.sqrt V *ᵥ w ω)) := by
    refine Measurable.of_eval fun i ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_const.mul ((measurable_pi_apply k).comp hw_meas))
  have hterm (i : Fin n) :
      ∫ ω, |selfNormErrorVec (σ • (CFC.sqrt V *ᵥ w ω)) i| ^ 3 ∂P ≤
        15 * Real.sqrt 5 * (c * lamMin) ^ (-(3 / 2 : ℝ)) * ((n : ℝ) * Real.sqrt n)⁻¹ := by
    let Y : Ω → ℝ := fun ω ↦ Real.sqrt n * selfNormErrorVec (σ • (CFC.sqrt V *ᵥ w ω)) i
    have hY_meas : Measurable Y := by
      have hsnv : Measurable (fun ε : Fin n → ℝ ↦ selfNormErrorVec ε i) := by
        simp only [selfNormErrorVec_def, Pi.smul_apply, smul_eq_mul]
        exact ((continuous_norm.comp
          (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ))).measurable.inv).mul (measurable_pi_apply i)
      exact measurable_const.mul (hsnv.comp hS_meas)
    have htail (t : ℝ) (ht : 0 ≤ t) :
        P {ω | t ≤ ‖Y ω‖} ≤ ENNReal.ofReal (4 * Real.exp (-((t / s) ^ 2))) := by
      have hset : {ω | t ≤ ‖Y ω‖} =
          {ω | t ≤ Real.sqrt n * |selfNormErrorVec (σ • (CFC.sqrt V *ᵥ w ω)) i|} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Y, Real.norm_eq_abs, abs_mul, abs_of_nonneg hsn_pos.le]
      rw [hset, ← ENNReal.ofReal_toReal (measure_ne_top P _), ← Measure.real_def]
      refine ENNReal.ofReal_le_ofReal ?_
      have hexp_eq : -((t / s) ^ 2) = -c * lamMin * t ^ 2 := by
        dsimp only [s]; rw [div_inv_eq_mul, mul_pow, Real.sq_sqrt hcl_pos.le]; ring
      rw [hexp_eq]
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          Real.exp_zero, mul_one]
        exact (measureReal_mono (Set.subset_univ _) (measure_ne_top P _)).trans
          (by rw [probReal_univ]; norm_num)
      · exact prob_sqrt_card_abs_selfNormErrorVec_ge hV hV_tr hw_meas hw_indep hw_mean hw_var
          hKw hw_psi2 hσ hVlo hVup (hV_diag i) hε0 ht_pos
    have hnorm := eLuxemburgNorm_expPowerYoung_two_le_of_tail hY_meas.aestronglyMeasurable
      (by norm_num : (0 : ℝ) < 4) hs_pos htail
    rw [show (1 : ℝ) + 4 = 5 by norm_num] at hnorm
    have hcube := (integrable_abs_pow_three_and_integral_le_of_eLuxemburgNorm_two
      hY_meas.aestronglyMeasurable (by positivity) hnorm).2
    have hY_cube : (fun ω ↦ |Y ω| ^ 3) =
        fun ω ↦ ((n : ℝ) * Real.sqrt n) * |selfNormErrorVec (σ • (CFC.sqrt V *ᵥ w ω)) i| ^ 3 := by
      ext ω
      dsimp only [Y]
      rw [abs_mul, abs_of_nonneg hsn_pos.le, mul_pow,
        show Real.sqrt n ^ 3 = (n : ℝ) * Real.sqrt n by
          rw [pow_succ, Real.sq_sqrt hn_pos.le]]
    rw [hY_cube, integral_const_mul] at hcube
    have h5 : (Real.sqrt 5 * s) ^ 3 = 5 * Real.sqrt 5 * (c * lamMin) ^ (-(3 / 2 : ℝ)) := by
      have hs3 : s ^ 3 = (c * lamMin) ^ (-(3 / 2 : ℝ)) := by
        dsimp only [s]
        rw [inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3,
          ← Real.rpow_mul hcl_pos.le, ← Real.rpow_neg hcl_pos.le]
        norm_num
      rw [mul_pow, show Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 by
        rw [pow_succ, Real.sq_sqrt (by norm_num)], hs3]
    rw [h5] at hcube
    have hndiv := (le_inv_mul_iff₀ (mul_pos hn_pos hsn_pos)).mpr hcube
    exact hndiv.trans_eq (by ring)
  calc
    ∑ i : Fin n, ∫ ω, |selfNormErrorVec (σ • (CFC.sqrt V *ᵥ w ω)) i| ^ 3 ∂P
        ≤ ∑ _i : Fin n,
            (15 * Real.sqrt 5 * (c * lamMin) ^ (-(3 / 2 : ℝ)) * ((n : ℝ) * Real.sqrt n)⁻¹) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
    _ = 15 * Real.sqrt 5 * (c * lamMin) ^ (-(3 / 2 : ℝ)) * (Real.sqrt n)⁻¹ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hn_pos.ne', hsn_pos.ne']

end Helpers

end Papers.arxiv_2410_05567
