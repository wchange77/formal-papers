module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Gründler, Moritz Maibaum, Philipp
   Petersen, "Certified and accurate computation of function space norms of deep neural
   networks", arXiv:2603.06431v2, https://arxiv.org/abs/2603.06431. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntervalCalculus.BoxEnclosure
public import Papers.arxiv_2603_06431.FvalBounds

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Interval Matrix Hölder and Smoothness Helpers

Reusable helpers for higher-order enclosures in `arXiv:2603.06431` (under standard Lean axioms):
- `ContDiff ℝ 1` / `ContDiff ℝ 2` from global univariate Hölder enclosures.
- Matrix inclusion monotonicity `IsBoxMatInclusionMonotonicOn`, `pureMat_transpose`, and
  `matColSumNorm` monotonicity/evaluation lemmas.
- Vector and matrix box-Hölder combinators: exponent weakening, sums, diagonal and pointwise
  matrix products, entrywise products, coordinatewise activations, composition, projections, and
  affine layer evaluations.
-/

public section

namespace Papers.arxiv_2603_06431

open NonemptyInterval Set
open scoped Matrix

/-! ### `ContDiff` from Global Univariate Hölder Enclosures -/

private lemma fderiv_eq_smulRight_of_hasDerivAt {σ σ' : ℝ → ℝ}
    (hDeriv : ∀ t, HasDerivAt σ (σ' t) t) :
    fderiv ℝ σ = fun t ↦ (ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1) (σ' t) := by
  funext t; rw [(hDeriv t).hasFDerivAt.fderiv]; rfl

/-- If `σ` has derivative `σ'` everywhere and `σ'` is continuous, then `σ` is `C¹`. -/
theorem contDiff_one_of_hasDerivAt_continuous {σ σ' : ℝ → ℝ}
    (hDeriv : ∀ t, HasDerivAt σ (σ' t) t) (hCont : Continuous σ') : ContDiff ℝ 1 σ := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun t ↦ (hDeriv t).differentiableAt, ?_⟩
  rw [fderiv_eq_smulRight_of_hasDerivAt hDeriv]
  exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp hCont

/-- If `σ` has derivative `σ'` with a global Hölder interval enclosure, then `σ` is `C¹`. -/
theorem contDiff_one_of_hasDerivAt_holder_enclosures {σ σ' : ℝ → ℝ}
    {Fσ' : NonemptyInterval ℝ → NonemptyInterval ℝ} {C' γ' : ℝ}
    (hDeriv : ∀ t, HasDerivAt σ (σ' t) t)
    (hEnc' : IsGlobalIntervalEnclosure₁ σ' Fσ')
    (hHold' : IsGlobalIntervalHolder₁ Fσ' C' γ') : ContDiff ℝ 1 σ :=
  contDiff_one_of_hasDerivAt_continuous hDeriv
    (continuous_of_global_holder_enclosure hEnc' hHold')

/-- If `σ` has second derivative `σ''` with a global Hölder enclosure, then `σ` is `C²`. -/
theorem contDiff_two_of_hasDerivAt_holder_enclosures {σ σ' σ'' : ℝ → ℝ}
    {Fσ'' : NonemptyInterval ℝ → NonemptyInterval ℝ} {C'' γ'' : ℝ}
    (hDeriv1 : ∀ t, HasDerivAt σ (σ' t) t) (hDeriv2 : ∀ t, HasDerivAt σ' (σ'' t) t)
    (hEnc'' : IsGlobalIntervalEnclosure₁ σ'' Fσ'')
    (hHold'' : IsGlobalIntervalHolder₁ Fσ'' C'' γ'') : ContDiff ℝ 2 σ := by
  have hσ' : ContDiff ℝ 1 σ' :=
    contDiff_one_of_hasDerivAt_holder_enclosures hDeriv2 hEnc'' hHold''
  rw [← one_add_one_eq_two, contDiff_succ_iff_fderiv]
  refine ⟨fun t ↦ (hDeriv1 t).differentiableAt, fun h ↦ by simp at h, ?_⟩
  rw [fderiv_eq_smulRight_of_hasDerivAt hDeriv1]
  exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).contDiff.comp hσ'

/-! ### Box & Matrix Monotonicity and Transpose Norm Lemmas -/

/-- Entrywise inclusion monotonicity of an interval matrix map on subboxes of `Ω`. -/
def IsBoxMatInclusionMonotonicOn {d : ℕ} {M N : Type*} (Ω : Fin d → NonemptyInterval ℝ)
    (F : (Fin d → NonemptyInterval ℝ) → Matrix M N (NonemptyInterval ℝ)) : Prop :=
  ∀ K' K, K' ≤ Ω → K ≤ Ω → K' ≤ K → ∀ i j, F K' i j ≤ F K i j

/-- Characterization of `IsBoxMatInclusionMonotonicOn`. -/
lemma isBoxMatInclusionMonotonicOn_iff {d : ℕ} {M N : Type*}
    (Ω : Fin d → NonemptyInterval ℝ)
    (F : (Fin d → NonemptyInterval ℝ) → Matrix M N (NonemptyInterval ℝ)) :
    IsBoxMatInclusionMonotonicOn Ω F ↔
      ∀ K' K, K' ≤ Ω → K ≤ Ω → K' ≤ K → ∀ i j, F K' i j ≤ F K i j := Iff.rfl

/-- Pointwise embedding commutes with matrix transpose. -/
@[simp]
theorem pureMat_transpose {M N : Type*} (W : Matrix M N ℝ) :
    (pureMat W)ᵀ = pureMat Wᵀ := by
  ext i j <;> simp

/-- Column-sum norm of a pointwise matrix equals the row-sum norm of its transpose. -/
@[simp]
theorem matColSumNorm_pureMat {M N : Type*} [Fintype M] [Fintype N] (W : Matrix M N ℝ) :
    matColSumNorm (pureMat W) = realMatRowSumNorm Wᵀ := by
  rw [matColSumNorm_def, pureMat_transpose, matRowSumNorm_pureMat]

/-- Column-sum norm is inclusion-monotonic entrywise. -/
theorem matColSumNorm_mono {M N : Type*} [Fintype M] [Fintype N]
    {A B : Matrix M N (NonemptyInterval ℝ)} (h : ∀ i j, A i j ≤ B i j) :
    matColSumNorm A ≤ matColSumNorm B := by
  rw [matColSumNorm_def, matColSumNorm_def]
  exact matRowSumNorm_mono fun j i ↦ h i j

/-! ### Vector & Matrix Box-Hölder Combinators -/

private lemma holder_weaken_bound {d : ℕ} {Ω K : Fin d → NonemptyInterval ℝ} (hK : K ≤ Ω)
    {C γ γ' lhs : ℝ} (hC : 0 ≤ C) (hγ'0 : 0 < γ') (hγ'le : γ' ≤ γ)
    (hlhs : lhs ≤ C * (boxWidth K) ^ γ) :
    lhs ≤ (C * max (boxWidth Ω) 1 ^ (γ - γ')) * (boxWidth K) ^ γ' := by
  have hr : (boxWidth K) ^ γ ≤ max (boxWidth Ω) 1 ^ (γ - γ') * (boxWidth K) ^ γ' := by
    have hKΩ : boxWidth K ≤ max (boxWidth Ω) 1 := (boxWidth_mono hK).trans (le_max_left _ _)
    rcases eq_or_lt_of_le (boxWidth_nonneg K) with hw0 | hwpos
    · rw [← hw0, Real.zero_rpow (by linarith), Real.zero_rpow hγ'0.ne', mul_zero]
    · rw [show (boxWidth K) ^ γ = (boxWidth K) ^ (γ - γ') * (boxWidth K) ^ γ' by
        rw [← Real.rpow_add hwpos, sub_add_cancel]]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (boxWidth_nonneg K) hKΩ (sub_nonneg.mpr hγ'le))
        (Real.rpow_nonneg (boxWidth_nonneg K) _)
  exact hlhs.trans ((mul_le_mul_of_nonneg_left hr hC).trans_eq (by ring))

private lemma holder_comp_bound {w₁ w₂ w C₁ C₂ γ₁ γ₂ : ℝ} (hw₂ : 0 ≤ w₂) (hw : 0 ≤ w)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hγ₁ : 0 < γ₁)
    (h1 : w₁ ≤ C₁ * w₂ ^ γ₁) (h2 : w₂ ≤ C₂ * w ^ γ₂) :
    w₁ ≤ (C₁ * C₂ ^ γ₁) * w ^ (γ₁ * γ₂) := by
  calc w₁ ≤ C₁ * w₂ ^ γ₁ := h1
    _ ≤ C₁ * (C₂ * w ^ γ₂) ^ γ₁ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hw₂ h2 hγ₁.le) hC₁
    _ = C₁ * (C₂ ^ γ₁ * w ^ (γ₂ * γ₁)) := by
        rw [Real.mul_rpow hC₂ (Real.rpow_nonneg hw _), ← Real.rpow_mul hw]
    _ = (C₁ * C₂ ^ γ₁) * w ^ (γ₁ * γ₂) := by rw [mul_comm γ₂ γ₁]; ring

private lemma prod_holder_bound {M₁ M₂ C₁ C₂ a₁ a₂ b₁ b₂ w lhs : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (ha₁ : a₁ ≤ M₁) (ha₂ : a₂ ≤ M₂) (h1 : b₁ ≤ C₁ * w) (h2 : b₂ ≤ C₂ * w)
    (hlhs : lhs ≤ a₁ * b₂ + a₂ * b₁) :
    lhs ≤ (M₁ * C₂ + M₂ * C₁) * w :=
  hlhs.trans ((add_le_add (mul_le_mul ha₁ h2 hb₂ hM₁)
    (mul_le_mul ha₂ h1 hb₁ hM₂)).trans_eq (by ring))

/-- Weakening the Hölder exponent of a vector box-Hölder bound on subboxes of `Ω`. -/
theorem isBoxHolder_weaken_exp {d : ℕ} {ι : Type*} [Fintype ι]
    {Ω : Fin d → NonemptyInterval ℝ}
    {F : (Fin d → NonemptyInterval ℝ) → (ι → NonemptyInterval ℝ)} {C γ γ' : ℝ}
    (hF : IsBoxHolder Ω F C γ) (hγ'0 : 0 < γ') (hγ'le : γ' ≤ γ) :
    IsBoxHolder Ω F (C * max (boxWidth Ω) 1 ^ (γ - γ')) γ' := by
  rcases (isBoxHolder_iff _ _ _ _).mp hF with ⟨hC, ⟨_, hγ1⟩, hbd⟩
  exact (isBoxHolder_iff _ _ _ _).mpr ⟨mul_pos hC (Real.rpow_pos_of_pos
    (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) _), ⟨hγ'0, hγ'le.trans hγ1⟩,
    fun K hK ↦ holder_weaken_bound hK hC.le hγ'0 hγ'le (hbd K hK)⟩

/-- Weakening the Hölder exponent of a matrix box-Hölder bound on subboxes of `Ω`. -/
theorem isBoxMatHolder_weaken_exp {d : ℕ} {M N : Type*} [Fintype M] [Fintype N]
    {Ω : Fin d → NonemptyInterval ℝ}
    {F : (Fin d → NonemptyInterval ℝ) → Matrix M N (NonemptyInterval ℝ)} {C γ γ' : ℝ}
    (hF : IsBoxMatHolder Ω F C γ) (hγ'0 : 0 < γ') (hγ'le : γ' ≤ γ) :
    IsBoxMatHolder Ω F (C * max (boxWidth Ω) 1 ^ (γ - γ')) γ' := by
  rcases (isBoxMatHolder_iff _ _ _ _).mp hF with ⟨hC, ⟨_, hγ1⟩, hbd⟩
  exact (isBoxMatHolder_iff _ _ _ _).mpr ⟨mul_pos hC (Real.rpow_pos_of_pos
    (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) _), ⟨hγ'0, hγ'le.trans hγ1⟩,
    fun K hK ↦ holder_weaken_bound hK hC.le hγ'0 hγ'le (hbd K hK)⟩

/-- Sum of two matrix box-Hölder maps is matrix box-Hölder with exponent `min γA γB`. -/
theorem isBoxMatHolder_add {d : ℕ} {M N : Type*} [Fintype M] [Fintype N]
    {Ω : Fin d → NonemptyInterval ℝ}
    {A B : (Fin d → NonemptyInterval ℝ) → Matrix M N (NonemptyInterval ℝ)} {CA γA CB γB : ℝ}
    (hA : IsBoxMatHolder Ω A CA γA) (hB : IsBoxMatHolder Ω B CB γB) :
    ∃ C > 0, IsBoxMatHolder Ω (fun K ↦ A K + B K) C (min γA γB) := by
  have hg0 : 0 < min γA γB := lt_min
    ((isBoxMatHolder_iff _ _ _ _).mp hA).2.1.1 ((isBoxMatHolder_iff _ _ _ _).mp hB).2.1.1
  have hA' := (isBoxMatHolder_iff _ _ _ _).mp
    (isBoxMatHolder_weaken_exp hA hg0 (min_le_left _ _))
  have hB' := (isBoxMatHolder_iff _ _ _ _).mp
    (isBoxMatHolder_weaken_exp hB hg0 (min_le_right _ _))
  refine ⟨_, add_pos hA'.1 hB'.1, (isBoxMatHolder_iff _ _ _ _).mpr
    ⟨add_pos hA'.1 hB'.1, hA'.2.1, fun K hK ↦ (matWidth_add_le (A K) (B K)).trans ?_⟩⟩
  exact (add_le_add (hA'.2.2 K hK) (hB'.2.2 K hK)).trans_eq (add_mul _ _ _).symm

/-- Diagonal matrix construction preserves box-Hölder continuity. -/
theorem isBoxMatHolder_diagMat_of_holder {d : ℕ} {N : Type*} [DecidableEq N] [Fintype N]
    {Ω : Fin d → NonemptyInterval ℝ}
    {F : (Fin d → NonemptyInterval ℝ) → N → NonemptyInterval ℝ} {C γ : ℝ}
    (hF : IsBoxHolder Ω F C γ) : IsBoxMatHolder Ω (fun K ↦ diagMat (F K)) C γ := by
  rcases (isBoxHolder_iff _ _ _ _).mp hF with ⟨hC, hγ, hbd⟩
  exact (isBoxMatHolder_iff _ _ _ _).mpr
    ⟨hC, hγ, fun K hK ↦ (matWidth_diagMat_le (F K)).trans (hbd K hK)⟩

/-- Composing a box-Hölder vector map with a Hölder interval activation has exponent `γσ * γ`. -/
theorem isBoxHolder_multidimAct_comp {d k : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    {Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ} {Cσ γσ : ℝ}
    {F : (Fin d → NonemptyInterval ℝ) → Fin k → NonemptyInterval ℝ} {C γ : ℝ}
    (hσ : IsGlobalIntervalHolder₁ Fσ Cσ γσ) (hF : IsBoxHolder Ω F C γ) :
    IsBoxHolder Ω (fun K ↦ multidimIntervalAct Fσ (F K)) (Cσ * C ^ γσ) (γσ * γ) := by
  rcases (isGlobalIntervalHolder₁_iff Fσ Cσ γσ).mp hσ with ⟨hCσ, ⟨hγσ0, hγσ1⟩, _⟩
  rcases (isBoxHolder_iff _ _ _ _).mp hF with ⟨hC, ⟨hγ0, hγ1⟩, hbd⟩
  exact (isBoxHolder_iff _ _ _ _).mpr ⟨mul_pos hCσ (Real.rpow_pos_of_pos hC _),
    ⟨mul_pos hγσ0 hγ0, (mul_le_mul hγσ1 hγ1 hγ0.le zero_le_one).trans_eq (one_mul 1)⟩,
    fun K hK ↦ holder_comp_bound (boxWidth_nonneg _) (boxWidth_nonneg K) hCσ.le hC.le hγσ0
      (boxWidth_multidimIntervalAct_le hσ (F K)) (hbd K hK)⟩

/-- Entrywise product of inclusion-monotonic box-Hölder vector maps has exponent `min γF γG`. -/
theorem isBoxHolder_entrywiseMul {d : ℕ} {ι : Type*} [Fintype ι]
    {Ω : Fin d → NonemptyInterval ℝ}
    {F G : (Fin d → NonemptyInterval ℝ) → ι → NonemptyInterval ℝ} {CF γF CG γG : ℝ}
    (hmF : IsBoxInclusionMonotonicOn Ω F) (hmG : IsBoxInclusionMonotonicOn Ω G)
    (hF : IsBoxHolder Ω F CF γF) (hG : IsBoxHolder Ω G CG γG) :
    ∃ C > 0, IsBoxHolder Ω (fun K i ↦ F K i * G K i) C (min γF γG) := by
  have hg0 : 0 < min γF γG := lt_min
    ((isBoxHolder_iff _ _ _ _).mp hF).2.1.1 ((isBoxHolder_iff _ _ _ _).mp hG).2.1.1
  have hF' := (isBoxHolder_iff _ _ _ _).mp (isBoxHolder_weaken_exp hF hg0 (min_le_left _ _))
  have hG' := (isBoxHolder_iff _ _ _ _).mp (isBoxHolder_weaken_exp hG hg0 (min_le_right _ _))
  have hMF : 0 < ∑ j : ι, ‖F Ω j‖ + 1 :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) zero_lt_one
  have hMG : 0 < ∑ j : ι, ‖G Ω j‖ + 1 :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) zero_lt_one
  have hC := add_pos (mul_pos hMF hG'.1) (mul_pos hMG hF'.1)
  refine ⟨_, hC, (isBoxHolder_iff _ _ _ _).mpr ⟨hC, hF'.2.1, fun K hK ↦ ?_⟩⟩
  refine (boxWidth_le_iff (mul_nonneg hC.le (Real.rpow_nonneg (boxWidth_nonneg K) _))).mpr
    fun i ↦ prod_holder_bound hMF.le hMG.le (length_nonneg _) (length_nonneg _) ?_ ?_
      ((length_apply_le_boxWidth (F K) i).trans (hF'.2.2 K hK))
      ((length_apply_le_boxWidth (G K) i).trans (hG'.2.2 K hK)) (length_mul_le _ _)
  · exact (norm_mono (((isBoxInclusionMonotonicOn_iff _ _).mp hmF) K Ω hK le_rfl hK i)).trans
      ((Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)).trans (by linarith))
  · exact (norm_mono (((isBoxInclusionMonotonicOn_iff _ _).mp hmG) K Ω hK le_rfl hK i)).trans
      ((Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)).trans (by linarith))

/-- Left multiplication by a point matrix `pureMat W` preserves matrix box-Hölder continuity. -/
theorem isBoxMatHolder_mul_pureMat_left {d : ℕ} {M N O : Type*}
    [Fintype M] [Fintype N] [Fintype O] {Ω : Fin d → NonemptyInterval ℝ} (W : Matrix M N ℝ)
    {F : (Fin d → NonemptyInterval ℝ) → Matrix N O (NonemptyInterval ℝ)} {C γ : ℝ}
    (hF : IsBoxMatHolder Ω F C γ) :
    IsBoxMatHolder Ω (fun K ↦ matMul (pureMat W) (F K)) ((realMatRowSumNorm W + 1) * C) γ := by
  rcases (isBoxMatHolder_iff _ _ _ _).mp hF with ⟨hC, hγ, hbd⟩
  have hW : 0 < realMatRowSumNorm W + 1 := by linarith [realMatRowSumNorm_nonneg W]
  exact (isBoxMatHolder_iff _ _ _ _).mpr ⟨mul_pos hW hC, hγ, fun K hK ↦
    (matWidth_pureMat_mul_le W (F K)).trans ((mul_le_mul (le_add_of_nonneg_right zero_le_one)
      (hbd K hK) (matWidth_nonneg _) hW.le).trans_eq (by ring))⟩

/-- Right multiplication by a point matrix `pureMat W` preserves matrix box-Hölder continuity. -/
theorem isBoxMatHolder_mul_pureMat_right {d : ℕ} {M N O : Type*}
    [Fintype M] [Fintype N] [Fintype O] {Ω : Fin d → NonemptyInterval ℝ}
    {F : (Fin d → NonemptyInterval ℝ) → Matrix M N (NonemptyInterval ℝ)} {C γ : ℝ}
    (hF : IsBoxMatHolder Ω F C γ) (W : Matrix N O ℝ) :
    IsBoxMatHolder Ω (fun K ↦ matMul (F K) (pureMat W)) ((realMatRowSumNorm Wᵀ + 1) * C) γ := by
  rcases (isBoxMatHolder_iff _ _ _ _).mp hF with ⟨hC, hγ, hbd⟩
  have hW : 0 < realMatRowSumNorm Wᵀ + 1 := by linarith [realMatRowSumNorm_nonneg Wᵀ]
  exact (isBoxMatHolder_iff _ _ _ _).mpr ⟨mul_pos hW hC, hγ, fun K hK ↦ by
    have hmul := matWidth_mul_le (F K) (pureMat W)
    rw [matWidth_pureMat, mul_zero, zero_add, matColSumNorm_pureMat] at hmul
    exact hmul.trans ((mul_le_mul (le_add_of_nonneg_right zero_le_one) (hbd K hK)
      (matWidth_nonneg _) hW.le).trans_eq (by ring))⟩

/-- Product of two inclusion-monotonic matrix box-Hölder maps has exponent `min γA γB`. -/
theorem isBoxMatHolder_mul {d : ℕ} {M N O : Type*} [Fintype M] [Fintype N] [Fintype O]
    {Ω : Fin d → NonemptyInterval ℝ}
    {A : (Fin d → NonemptyInterval ℝ) → Matrix M N (NonemptyInterval ℝ)}
    {B : (Fin d → NonemptyInterval ℝ) → Matrix N O (NonemptyInterval ℝ)} {CA γA CB γB : ℝ}
    (hmA : IsBoxMatInclusionMonotonicOn Ω A) (hmB : IsBoxMatInclusionMonotonicOn Ω B)
    (hA : IsBoxMatHolder Ω A CA γA) (hB : IsBoxMatHolder Ω B CB γB) :
    ∃ C > 0, IsBoxMatHolder Ω (fun K ↦ matMul (A K) (B K)) C (min γA γB) := by
  have hg0 : 0 < min γA γB := lt_min
    ((isBoxMatHolder_iff _ _ _ _).mp hA).2.1.1 ((isBoxMatHolder_iff _ _ _ _).mp hB).2.1.1
  have hA' := (isBoxMatHolder_iff _ _ _ _).mp (isBoxMatHolder_weaken_exp hA hg0 (min_le_left _ _))
  have hB' := (isBoxMatHolder_iff _ _ _ _).mp
    (isBoxMatHolder_weaken_exp hB hg0 (min_le_right _ _))
  have hMA : 0 < matRowSumNorm (A Ω) + 1 := by linarith [matRowSumNorm_nonneg (A Ω)]
  have hMB : 0 < matColSumNorm (B Ω) + 1 := by linarith [matColSumNorm_nonneg (B Ω)]
  have hC := add_pos (mul_pos hMA hB'.1) (mul_pos hMB hA'.1)
  exact ⟨_, hC, (isBoxMatHolder_iff _ _ _ _).mpr ⟨hC, hA'.2.1, fun K hK ↦
    prod_holder_bound hMA.le hMB.le (matWidth_nonneg _) (matWidth_nonneg _)
      ((matRowSumNorm_mono (hmA K Ω hK le_rfl hK)).trans (le_add_of_nonneg_right zero_le_one))
      ((matColSumNorm_mono (hmB K Ω hK le_rfl hK)).trans (le_add_of_nonneg_right zero_le_one))
      (hA'.2.2 K hK) (hB'.2.2 K hK) (matWidth_mul_le (A K) (B K))⟩⟩

/-- Composing a matrix box-Hölder map with a box-Hölder box map has exponent `γG * γT`. -/
theorem isBoxMatHolder_comp_boxMap {d k : ℕ} {M N : Type*} [Fintype M] [Fintype N]
    {Ω : Fin d → NonemptyInterval ℝ} {Ω₁ : Fin k → NonemptyInterval ℝ}
    {T : (Fin d → NonemptyInterval ℝ) → Fin k → NonemptyInterval ℝ}
    {G : (Fin k → NonemptyInterval ℝ) → Matrix M N (NonemptyInterval ℝ)} {CT γT CG γG : ℝ}
    (hsub : ∀ K, K ≤ Ω → T K ≤ Ω₁) (hT : IsBoxHolder Ω T CT γT)
    (hG : IsBoxMatHolder Ω₁ G CG γG) :
    IsBoxMatHolder Ω (fun K ↦ G (T K)) (CG * CT ^ γG) (γG * γT) := by
  rcases (isBoxHolder_iff _ _ _ _).mp hT with ⟨hCT, ⟨hγT0, hγT1⟩, hbdT⟩
  rcases (isBoxMatHolder_iff _ _ _ _).mp hG with ⟨hCG, ⟨hγG0, hγG1⟩, hbdG⟩
  exact (isBoxMatHolder_iff _ _ _ _).mpr ⟨mul_pos hCG (Real.rpow_pos_of_pos hCT _),
    ⟨mul_pos hγG0 hγT0, (mul_le_mul hγG1 hγT1 hγT0.le zero_le_one).trans_eq (one_mul 1)⟩,
    fun K hK ↦ holder_comp_bound (boxWidth_nonneg _) (boxWidth_nonneg K) hCG.le hCT.le hγG0
      (hbdG (T K) (hsub K hK)) (hbdT K hK)⟩

/-- Composition of a matrix inclusion-monotonic map with a box map is inclusion monotonic. -/
theorem isBoxMatMono_comp_boxMap {d k : ℕ} {M N : Type*}
    {Ω : Fin d → NonemptyInterval ℝ} {Ω₁ : Fin k → NonemptyInterval ℝ}
    {T : (Fin d → NonemptyInterval ℝ) → Fin k → NonemptyInterval ℝ}
    {G : (Fin k → NonemptyInterval ℝ) → Matrix M N (NonemptyInterval ℝ)}
    (hsub : ∀ K, K ≤ Ω → T K ≤ Ω₁) (hT : IsBoxInclusionMonotonicOn Ω T)
    (hG : IsBoxMatInclusionMonotonicOn Ω₁ G) :
    IsBoxMatInclusionMonotonicOn Ω (fun K ↦ G (T K)) :=
  fun K' K hK' hK hKK' i j ↦ hG (T K') (T K) (hsub K' hK') (hsub K hK)
    (((isBoxInclusionMonotonicOn_iff _ _).mp hT) K' K hK' hK hKK') i j

/-- Extracting a fixed row `i` from a matrix box-Hölder map gives a vector box-Hölder map. -/
theorem isBoxHolder_row_of_isBoxMatHolder {d : ℕ} {M N : Type*} [Fintype M] [Fintype N]
    {Ω : Fin d → NonemptyInterval ℝ}
    {F : (Fin d → NonemptyInterval ℝ) → Matrix M N (NonemptyInterval ℝ)} {C γ : ℝ}
    (hF : IsBoxMatHolder Ω F C γ) (i : M) : IsBoxHolder Ω (fun K j ↦ F K i j) C γ := by
  rcases (isBoxMatHolder_iff _ _ _ _).mp hF with ⟨hC, hγ, hbd⟩
  exact (isBoxHolder_iff _ _ _ _).mpr ⟨hC, hγ, fun K hK ↦ (boxWidth_le_iff
    (mul_nonneg hC.le (Real.rpow_nonneg (boxWidth_nonneg K) _))).mpr fun j ↦
      (length_entry_le_matWidth (F K) i j).trans (hbd K hK)⟩

/-- Extracting entry `(i, j)` from a matrix box-Hölder map gives a scalar box-Hölder map. -/
theorem isBoxHolder₁_entry_of_isBoxMatHolder {d : ℕ} {M N : Type*} [Fintype M] [Fintype N]
    {Ω : Fin d → NonemptyInterval ℝ}
    {F : (Fin d → NonemptyInterval ℝ) → Matrix M N (NonemptyInterval ℝ)} {C γ : ℝ}
    (hF : IsBoxMatHolder Ω F C γ) (i : M) (j : N) :
    IsBoxHolder₁ Ω (fun K ↦ F K i j) C γ := by
  rcases (isBoxMatHolder_iff _ _ _ _).mp hF with ⟨hC, hγ, hbd⟩
  exact (isBoxHolder₁_iff _ _ _ _).mpr
    ⟨hC, hγ, fun K hK ↦ (length_entry_le_matWidth (F K) i j).trans (hbd K hK)⟩

/-- Box inclusion monotonicity of `affineLayerBoxEval L` on subboxes of `Ω`. -/
theorem isBoxInclusionMonotonicOn_affineLayerBoxEval {m n : ℕ}
    (L : NeuralNetwork.AffineLayer m n) (Ω : Fin m → NonemptyInterval ℝ) :
    IsBoxInclusionMonotonicOn Ω (affineLayerBoxEval L) :=
  (isBoxInclusionMonotonicOn_iff _ _).mpr fun _ _ _ _ hKK' ↦ affineLayerBoxEval_mono L hKK'

/-- Box-Hölder continuity of `affineLayerBoxEval L` on subboxes of `Ω` with exponent `1`. -/
theorem isBoxHolder_affineLayerBoxEval {m n : ℕ}
    (L : NeuralNetwork.AffineLayer m n) (Ω : Fin m → NonemptyInterval ℝ) :
    IsBoxHolder Ω (affineLayerBoxEval L) (realMatRowSumNorm L.weight + 1) 1 := by
  have hC : 0 < realMatRowSumNorm L.weight + 1 := by linarith [realMatRowSumNorm_nonneg L.weight]
  exact (isBoxHolder_iff _ _ _ _).mpr ⟨hC, ⟨zero_lt_one, le_rfl⟩, fun K _ ↦ by
    rw [Real.rpow_one]
    exact (boxWidth_affineLayerBoxEval_le L K).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (boxWidth_nonneg K))⟩

end Papers.arxiv_2603_06431

end
