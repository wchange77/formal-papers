module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Levent Sarioglu,
   "Observer-Quotient Security: Composable Leakage Bounds for Hidden State Continuations",
   arXiv:2607.03610 (v1), https://arxiv.org/abs/2607.03610. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
public import PaperLib.InformationTheory.Renyi.Gaussian
public import PaperLib.Order.Partition.Coarsening
public import Papers.arxiv_2607_03610.ControlInterpretation
public import TauCeti.Analysis.Matrix.Sqrt

import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Worked LTI Sensor-Design Template, Partition Refinement, and Gaussian Output Gap

Formalization of the worked 3D LTI sensor-design template, sensor row improvement, kernel
partition refinement on tested continuation directions, and Gaussian output boundary gap /
total-variation bounds from `main.tex` (`arXiv:2607.03610v1`).
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2607_03610

/-! ### Worked 3D LTI Template and Sensor Row Improvement -/

section LTITemplate

/-- State transition matrix `A` for the worked 3D LTI sensor-design template. -/
noncomputable def ltiTemplateA : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => 1 | 0, 1 => 1 | 1, 1 => 1 | 2, 2 => 4 / 5 | _, _ => 0

/-- Definitional unfolding of `ltiTemplateA`. -/
theorem ltiTemplateA_def : ltiTemplateA = Matrix.of fun i j : Fin 3 ↦ match i.1, j.1 with
    | 0, 0 => (1 : ℝ) | 0, 1 => 1 | 1, 1 => 1 | 2, 2 => 4 / 5 | _, _ => 0 := by rfl

/-- Entrywise evaluation of `ltiTemplateA`. -/
@[simp, grind =]
theorem ltiTemplateA_apply (i j : Fin 3) : ltiTemplateA i j = match i.1, j.1 with
    | 0, 0 => (1 : ℝ) | 0, 1 => 1 | 1, 1 => 1 | 2, 2 => 4 / 5 | _, _ => 0 := by rfl

/-- Public single-row sensor matrix `C₀ = [1, 0, 0]` for the worked 3D LTI template. -/
def ltiTemplateC0 : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ j ↦ if j.1 = 0 then 1 else 0

/-- Definitional unfolding of `ltiTemplateC0`. -/
theorem ltiTemplateC0_def : ltiTemplateC0 =
    Matrix.of fun (_ : Fin 1) (j : Fin 3) ↦ if j.1 = 0 then (1 : ℝ) else 0 := by rfl

/-- Entrywise evaluation of `ltiTemplateC0`. -/
@[simp, grind =]
theorem ltiTemplateC0_apply (i : Fin 1) (j : Fin 3) :
    ltiTemplateC0 i j = if j.1 = 0 then 1 else 0 := by rfl

/-- Augmented two-row sensor matrix `C₁ = [1, 0, 0; 0, 0, 1]` for the worked 3D LTI template. -/
def ltiTemplateC1 : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with | 0, 0 => 1 | 1, 2 => 1 | _, _ => 0

/-- Definitional unfolding of `ltiTemplateC1`. -/
theorem ltiTemplateC1_def : ltiTemplateC1 = Matrix.of fun (i : Fin 2) (j : Fin 3) ↦
    match i.1, j.1 with | 0, 0 => (1 : ℝ) | 1, 2 => 1 | _, _ => 0 := by rfl

/-- Entrywise evaluation of `ltiTemplateC1`. -/
@[simp, grind =]
theorem ltiTemplateC1_apply (i : Fin 2) (j : Fin 3) :
    ltiTemplateC1 i j = match i.1, j.1 with | 0, 0 => 1 | 1, 2 => 1 | _, _ => 0 := by rfl

/-- Append a candidate sensor row `c : Fin n → ℝ` as the bottom row of `C`. -/
def appendRow {p n : ℕ} (C : Matrix (Fin p) (Fin n) ℝ) (c : Fin n → ℝ) :
    Matrix (Fin (p + 1)) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if h : i.1 < p then C ⟨i.1, h⟩ j else c j

/-- Definitional unfolding of `appendRow`. -/
theorem appendRow_def {p n : ℕ} (C : Matrix (Fin p) (Fin n) ℝ) (c : Fin n → ℝ) :
    appendRow C c = Matrix.of fun i j ↦ if h : i.1 < p then C ⟨i.1, h⟩ j else c j := by rfl

/-- Entrywise evaluation of `appendRow`. -/
@[simp, grind =]
theorem appendRow_apply {p n : ℕ} (C : Matrix (Fin p) (Fin n) ℝ) (c : Fin n → ℝ)
    (i : Fin (p + 1)) (j : Fin n) :
    appendRow C c i j = if h : i.1 < p then C ⟨i.1, h⟩ j else c j := by rfl

/-- Top block row evaluation of `appendRow`. -/
theorem appendRow_castSucc {p n : ℕ} (C : Matrix (Fin p) (Fin n) ℝ) (c : Fin n → ℝ)
    (i : Fin p) (j : Fin n) : appendRow C c i.castSucc j = C i j := by
  simp [appendRow_apply, i.isLt]

/-- Bottom row evaluation of `appendRow`. -/
theorem appendRow_last {p n : ℕ} (C : Matrix (Fin p) (Fin n) ℝ) (c : Fin n → ℝ) (j : Fin n) :
    appendRow C c (Fin.last p) j = c j := by simp [appendRow_apply]

/-- `ltiTemplateC1` equals `appendRow ltiTemplateC0 ![0, 0, 1]`. -/
theorem ltiTemplateC1_eq_appendRow : ltiTemplateC1 = appendRow ltiTemplateC0 ![0, 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma ltiTemplateA_mulVec (v : Fin 3 → ℝ) :
    ltiTemplateA *ᵥ v = ![v 0 + v 1, v 1, (4 / 5 : ℝ) * v 2] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm]

private lemma ltiTemplateC0_mulVec (v : Fin 3 → ℝ) : ltiTemplateC0 *ᵥ v = ![v 0] := by
  ext i; fin_cases i; simp [Matrix.mulVec, dotProduct]

private lemma ltiTemplateC1_mulVec (v : Fin 3 → ℝ) : ltiTemplateC1 *ᵥ v = ![v 0, v 2] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Exact observability matrix rank `2` at horizon `T = 2` for `ltiTemplateC0`. -/
theorem ltiTemplateC0_observability_rank :
    (observabilityStackMatrix ltiTemplateA ltiTemplateC0 2).rank = 2 := by
  let M := observabilityStackMatrix ltiTemplateA ltiTemplateC0 2
  let B : Matrix (Fin 3 × Fin 1) (Fin 2) ℝ := Matrix.of fun idx j ↦ match idx.1.1, j.1 with
    | 0, 0 => 1 | 1, 0 => 1 | 1, 1 => 1 | 2, 0 => 1 | 2, 1 => 2 | _, _ => 0
  let R : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => 1 | 1, 1 => 1 | _, _ => 0
  let BL : Matrix (Fin 2) (Fin 3 × Fin 1) ℝ := Matrix.of fun i idx ↦
    match i.1, idx.1.1 with | 0, 0 => 1 | 1, 0 => -1 | 1, 1 => 1 | _, _ => 0
  let RR : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => 1 | 1, 1 => 1 | _, _ => 0
  have hM : M = B * R := by
    ext ⟨t, i⟩ j; fin_cases t <;> fin_cases i <;> fin_cases j <;>
      · simp only [M, B, R, observabilityStackMatrix_apply, Matrix.mul_apply, Matrix.of_apply,
          ltiTemplateA_apply, ltiTemplateC0_apply, pow_zero, pow_one, pow_two,
          Matrix.one_apply, Fin.sum_univ_two, Fin.sum_univ_three]; norm_num
  have hBL : BL * B = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [BL, B, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
  have hRR : R * RR = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [R, RR, Matrix.mul_apply, Fin.sum_univ_three]
  have hle : M.rank ≤ 2 := hM ▸ (Matrix.rank_mul_le_right B R).trans
    (R.rank_le_card_height.trans_eq (Fintype.card_fin 2))
  have hge : 2 ≤ M.rank := by
    have hone : (1 : Matrix (Fin 2) (Fin 2) ℝ) = (BL * M) * RR := by
      rw [hM, ← Matrix.mul_assoc, hBL, Matrix.one_mul, hRR]
    have hr1 : ((BL * M) * RR).rank = 2 := by rw [← hone, Matrix.rank_one, Fintype.card_fin]
    exact hr1.symm.trans_le ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))
  exact le_antisymm hle hge

/-- Hidden continuation subspace of `(ltiTemplateA, ltiTemplateC0)` over horizon `T = 3`. -/
theorem ker_ltiTemplateC0_eq_span_e2 :
    LinearMap.ker (observabilityTrajectoryMap ltiTemplateA ltiTemplateC0 3) =
      Submodule.span ℝ ({Pi.single 2 (1 : ℝ)} : Set (Fin 3 → ℝ)) := by
  ext v; rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro hv
    have h0 := congrFun (congrFun hv 0) 0
    have h1 := congrFun (congrFun hv 1) 0
    simp only [observabilityTrajectoryMap_apply, Fin.val_zero, pow_zero, Matrix.one_mulVec,
      ltiTemplateC0_mulVec, Matrix.cons_val_zero, Pi.zero_apply] at h0
    simp only [observabilityTrajectoryMap_apply, Fin.val_one, pow_one, ltiTemplateA_mulVec,
      ltiTemplateC0_mulVec, Matrix.cons_val_zero, Pi.zero_apply] at h1
    refine ⟨v 2, ?_⟩; ext i; simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Fin.reduceEq, ↓reduceIte, mul_zero, mul_one] <;> linarith
  · rintro ⟨a, rfl⟩; ext t i; fin_cases t <;> fin_cases i <;>
      simp [pow_succ, ← Matrix.mulVec_mulVec, ltiTemplateA_mulVec, ltiTemplateC0_mulVec]

/-- Exact observability matrix rank `2` at horizon `T = 3` for `ltiTemplateC0`. -/
theorem ltiTemplateC0_observability_rank_three :
    (observabilityStackMatrix ltiTemplateA ltiTemplateC0 3).rank = 2 := by
  let M := observabilityStackMatrix ltiTemplateA ltiTemplateC0 3
  have hker : LinearMap.ker M.mulVecLin =
      Submodule.span ℝ ({Pi.single 2 (1 : ℝ)} : Set (Fin 3 → ℝ)) := by
    rw [ker_observabilityStackMatrix_eq_ker_observabilityTrajectoryMap]
    exact ker_ltiTemplateC0_eq_span_e2
  have hv0 : (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ) ≠ 0 := fun h ↦ by simpa using congrFun h 2
  have hker_dim : Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 1 := by
    rw [hker, finrank_span_singleton hv0]
  have hnull := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [hker_dim, Module.finrank_fin_fun] at hnull
  change (observabilityStackMatrix ltiTemplateA ltiTemplateC0 3).rank + 1 = 3 at hnull
  exact Nat.add_right_cancel hnull

/-- Augmented sensor `ltiTemplateC1` makes the horizon-`3` observer equality-reflecting. -/
theorem ltiTemplateC1_isEqualityReflecting :
    IsEqualityReflecting (observabilityTrajectoryMap ltiTemplateA ltiTemplateC1 3) ∧
      LinearMap.ker (observabilityTrajectoryMap ltiTemplateA ltiTemplateC1 3) = ⊥ ∧
      (observabilityStackMatrix ltiTemplateA ltiTemplateC1 3).rank = 3 := by
  have hker : LinearMap.ker (observabilityTrajectoryMap ltiTemplateA ltiTemplateC1 3) = ⊥ := by
    rw [eq_bot_iff]; intro v hv; rw [LinearMap.mem_ker] at hv
    have h00 := congrFun (congrFun hv 0) 0; have h01 := congrFun (congrFun hv 0) 1
    have h10 := congrFun (congrFun hv 1) 0
    simp only [observabilityTrajectoryMap_apply, Fin.val_zero, pow_zero, Matrix.one_mulVec,
      ltiTemplateC1_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Pi.zero_apply] at h00 h01
    simp only [observabilityTrajectoryMap_apply, Fin.val_one, pow_one, ltiTemplateA_mulVec,
      ltiTemplateC1_mulVec, Matrix.cons_val_zero, Pi.zero_apply] at h10
    rw [Submodule.mem_bot]; ext i; simp only [Pi.zero_apply]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
      linarith
  exact ⟨(observability_eq_equality_reflection ltiTemplateA ltiTemplateC1 3).1.mpr hker,
    hker, (observability_eq_equality_reflection ltiTemplateA ltiTemplateC1 3).2.1.mp hker⟩

private lemma ne_zero_of_appendRow_ker {n p : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {C : Matrix (Fin p) (Fin n) ℝ} {c : Fin n → ℝ} {T : ℕ} {v : Fin n → ℝ}
    (hv : observabilityTrajectoryMap A (appendRow C c) T v = 0)
    (ht : ∃ t : Fin (T + 1), c ⬝ᵥ (A ^ (t : ℕ) *ᵥ v) ≠ 0) : False := by
  obtain ⟨t, htc⟩ := ht
  have hrow := congrFun (congrFun hv t) (Fin.last p)
  simp only [observabilityTrajectoryMap_apply, Matrix.mulVec, appendRow_last,
    Pi.zero_apply] at hrow
  exact htc hrow

/-- **Sensor row improvement**: appending a row `c` with `c ⬝ᵥ (A ^ (t : ℕ) *ᵥ v) ≠ 0` on
`v ∈ ker 𝒪_T(C)` strictly shrinks the unobservable kernel. -/
theorem sensor_row_improvement {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (c : Fin n → ℝ) (T : ℕ) {v : Fin n → ℝ}
    (hv : v ∈ LinearMap.ker (observabilityTrajectoryMap A C T))
    (ht : ∃ t : Fin (T + 1), c ⬝ᵥ (A ^ (t : ℕ) *ᵥ v) ≠ 0) :
    LinearMap.ker (observabilityTrajectoryMap A (appendRow C c) T) <
      LinearMap.ker (observabilityTrajectoryMap A C T) := by
  refine lt_of_le_of_ne ?_ ?_
  · intro w hw; rw [LinearMap.mem_ker] at hw ⊢; ext t i
    simpa [observabilityTrajectoryMap_apply, Matrix.mulVec, dotProduct, appendRow_castSucc]
      using congrFun (congrFun hw t) i.castSucc
  · intro heq
    have hv' : v ∈ LinearMap.ker (observabilityTrajectoryMap A (appendRow C c) T) := heq ▸ hv
    exact ne_zero_of_appendRow_ker (LinearMap.mem_ker.mp hv') ht

end LTITemplate

/-! ### Observer Partition Refinement Corollary -/

section PartitionRefinement

variable {n p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (c : Fin n → ℝ) (T : ℕ)
  [DecidableEq (Fin (T + 1) → Fin p → ℝ)] [DecidableEq (Fin (T + 1) → Fin (p + 1) → ℝ)]

/-- Appending any sensor row `c` refines the kernel partition of `𝒪_T(C)` on finite samples. -/
theorem ker_observabilityTrajectoryMap_appendRow_le (x : ι → Fin n → ℝ) :
    Finpartition.ker (fun i ↦ observabilityTrajectoryMap A (appendRow C c) T (x i)) ≤
      Finpartition.ker (fun i ↦ observabilityTrajectoryMap A C T (x i)) := by
  rw [Finpartition.le_ker_iff]; intro B hB i hi j hj
  have heq := Finpartition.eq_of_mem_parts_ker hB hi hj; ext t k
  simpa only [observabilityTrajectoryMap_apply, Matrix.mulVec, dotProduct,
    appendRow_castSucc] using congrFun (congrFun heq t) k.castSucc

/-- **Observer partition strict refinement** on a sample containing a difference `x i₁ - x i₀ = v`
in `ker 𝒪_T(C)` detected by `c`. -/
theorem sensor_row_improvement_partition (x : ι → Fin n → ℝ) {v : Fin n → ℝ}
    (hv : v ∈ LinearMap.ker (observabilityTrajectoryMap A C T))
    (ht : ∃ t : Fin (T + 1), c ⬝ᵥ (A ^ (t : ℕ) *ᵥ v) ≠ 0)
    (i₀ i₁ : ι) (hdiff : x i₁ - x i₀ = v) :
    Finpartition.ker (fun i ↦ observabilityTrajectoryMap A (appendRow C c) T (x i)) <
      Finpartition.ker (fun i ↦ observabilityTrajectoryMap A C T (x i)) := by
  refine lt_of_le_of_ne (ker_observabilityTrajectoryMap_appendRow_le A C c T x) ?_
  intro heq
  have hC_eq : observabilityTrajectoryMap A C T (x i₀) =
      observabilityTrajectoryMap A C T (x i₁) := by
    rw [← sub_eq_zero, ← map_sub, show x i₀ - x i₁ = -v from by rw [← hdiff]; abel,
      map_neg, LinearMap.mem_ker.mp hv, neg_zero]
  have hi₁_mem : i₁ ∈ (Finpartition.ker (fun i ↦ observabilityTrajectoryMap A C T (x i))).part i₀ :=
    Finpartition.mem_part_ker_iff.mpr hC_eq
  rw [← heq] at hi₁_mem
  have hv_zero : observabilityTrajectoryMap A (appendRow C c) T v = 0 := by
    rw [← hdiff, map_sub, Finpartition.mem_part_ker_iff.mp hi₁_mem, sub_self]
  exact ne_zero_of_appendRow_ker hv_zero ht

/-- **Span-sample strict partition refinement**: on a finite sample in `span {v}` with distinct
entries `x i₀ ≠ x i₁`, appending `c` strictly refines the observer partition from `⊤`. -/
theorem sensor_row_improvement_partition_span (x : ι → Fin n → ℝ) {v : Fin n → ℝ}
    (hv : v ∈ LinearMap.ker (observabilityTrajectoryMap A C T))
    (ht : ∃ t : Fin (T + 1), c ⬝ᵥ (A ^ (t : ℕ) *ᵥ v) ≠ 0)
    (hspan : ∀ i, x i ∈ Submodule.span ℝ ({v} : Set (Fin n → ℝ)))
    {i₀ i₁ : ι} (hne : x i₀ ≠ x i₁) :
    Finpartition.ker (fun i ↦ observabilityTrajectoryMap A (appendRow C c) T (x i)) <
        Finpartition.ker (fun i ↦ observabilityTrajectoryMap A C T (x i)) ∧
      Finpartition.ker (fun i ↦ observabilityTrajectoryMap A C T (x i)) = ⊤ := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (Submodule.sub_mem _ (hspan i₁) (hspan i₀))
  have ha0 : a ≠ 0 := fun h0 ↦ hne (sub_eq_zero.mp (by rw [← ha, h0, zero_smul])).symm
  obtain ⟨t, htc⟩ := ht
  have htc_a : ∃ t : Fin (T + 1), c ⬝ᵥ (A ^ (t : ℕ) *ᵥ (a • v)) ≠ 0 :=
    ⟨t, by rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]; exact mul_ne_zero ha0 htc⟩
  refine ⟨sensor_row_improvement_partition A C c T x (Submodule.smul_mem _ a hv) htc_a i₀ i₁
    ha.symm, ?_⟩
  have hpart : (Finpartition.ker (fun i ↦ observabilityTrajectoryMap A C T (x i))).part i₀ =
      Finset.univ := by
    ext j; refine ⟨fun _ ↦ Finset.mem_univ j, fun _ ↦ Finpartition.mem_part_ker_iff.mpr ?_⟩
    obtain ⟨ci, hci⟩ := Submodule.mem_span_singleton.mp (hspan i₀)
    obtain ⟨cj, hcj⟩ := Submodule.mem_span_singleton.mp (hspan j)
    rw [← hci, ← hcj, map_smul, map_smul, LinearMap.mem_ker.mp hv, smul_zero, smul_zero]
  have hmem := (Finpartition.ker (fun i ↦ observabilityTrajectoryMap A C T (x i))).part_mem.2
    (Finset.mem_univ i₀)
  rw [hpart] at hmem; exact Finpartition.eq_top_of_mem_parts hmem

/-- Explicit two-point span instantiation `{0, v}` (`0 ≠ v`), refining from `⊤` to `⊥`. -/
theorem sensor_row_improvement_partition_pair {v : Fin n → ℝ}
    (hv : v ∈ LinearMap.ker (observabilityTrajectoryMap A C T))
    (ht : ∃ t : Fin (T + 1), c ⬝ᵥ (A ^ (t : ℕ) *ᵥ v) ≠ 0) :
    let x : Fin 2 → Fin n → ℝ := ![(0 : Fin n → ℝ), v]
    (0 : Fin n → ℝ) ≠ v ∧
      Finpartition.ker (fun i ↦ observabilityTrajectoryMap A (appendRow C c) T (x i)) <
        Finpartition.ker (fun i ↦ observabilityTrajectoryMap A C T (x i)) ∧
      Finpartition.ker (fun i ↦ observabilityTrajectoryMap A C T (x i)) = ⊤ ∧
      Finpartition.ker (fun i ↦ observabilityTrajectoryMap A (appendRow C c) T (x i)) = ⊥ := by
  intro x
  have hv0 : (0 : Fin n → ℝ) ≠ v := fun h0 ↦ by
    obtain ⟨t, htc⟩ := ht; exact htc (by rw [← h0, Matrix.mulVec_zero, dotProduct_zero])
  have hspan : ∀ i : Fin 2, x i ∈ Submodule.span ℝ ({v} : Set (Fin n → ℝ)) := fun i ↦ by
    fin_cases i <;> simp [x]
  obtain ⟨hlt, htop⟩ := sensor_row_improvement_partition_span A C c T x hv ht hspan
    (i₀ := (0 : Fin 2)) (i₁ := (1 : Fin 2)) hv0
  have hbot :
      Finpartition.ker (fun i ↦ observabilityTrajectoryMap A (appendRow C c) T (x i)) = ⊥ := by
    rw [eq_bot_iff]; intro B hB
    obtain ⟨j, hj⟩ := (Finpartition.ker _).nonempty_of_mem_parts hB
    refine ⟨{j}, Finpartition.mem_bot_iff.mpr ⟨j, Finset.mem_univ j, rfl⟩, fun k hk ↦ ?_⟩
    rw [← (Finpartition.ker _).part_eq_of_mem hB hj] at hk
    have heq := Finpartition.mem_part_ker_iff.mp hk; rw [Finset.mem_singleton]; by_contra hkj
    have hdiff_zero : observabilityTrajectoryMap A (appendRow C c) T v = 0 := by
      fin_cases j <;> fin_cases k
      · exact absurd rfl hkj
      · simpa [x, map_zero] using heq.symm
      · simpa [x, map_zero] using heq
      · exact absurd rfl hkj
    exact ne_zero_of_appendRow_ker hdiff_zero ht
  exact ⟨hv0, hlt, htop, hbot⟩

end PartitionRefinement

/-! ### Gaussian Output Boundary Gap and Total-Variation Bounds -/

section GaussianOutputGap

private lemma probTvDist_le_sqrt_of_tvDist_sq_le {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} {r : ℝ} (h : tvDist μ ν ^ 2 ≤ 4 * r) : probTvDist μ ν ≤ √r := by
  have hsq : probTvDist μ ν ^ 2 ≤ r := by rw [probTvDist_def]; linarith
  calc probTvDist μ ν = √(probTvDist μ ν ^ 2) := (Real.sqrt_sq (probTvDist_nonneg μ ν)).symm
    _ ≤ √r := Real.sqrt_le_sqrt hsq

section Parameterized

variable {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (T : ℕ)

/-- Stacked finite-horizon observation vector `𝒪_T(C) x` in Euclidean space. -/
def obsVec (x : Fin n → ℝ) : EuclideanSpace ℝ (Fin (T + 1) × Fin p) :=
  WithLp.toLp 2 (fun idx ↦ (observabilityStackMatrix A C T *ᵥ x) idx)

/-- Definitional unfolding of `obsVec`. -/
theorem obsVec_def (x : Fin n → ℝ) :
    obsVec A C T x = WithLp.toLp 2 (fun idx ↦ (observabilityStackMatrix A C T *ᵥ x) idx) := by rfl

/-- Coordinate evaluation of `obsVec`. -/
@[simp, grind =]
theorem obsVec_apply (x : Fin n → ℝ) (idx : Fin (T + 1) × Fin p) :
    obsVec A C T x idx = (observabilityStackMatrix A C T *ᵥ x) idx := by rfl

/-- Linearity of `obsVec` with respect to subtraction. -/
theorem obsVec_sub (x x' : Fin n → ℝ) :
    obsVec A C T (x - x') = obsVec A C T x - obsVec A C T x' := by
  ext idx; simp [Matrix.mulVec_sub]

/-- `obsVec A C T v = 0` iff `v ∈ LinearMap.ker (observabilityTrajectoryMap A C T)`. -/
theorem obsVec_eq_zero_iff_mem_ker (v : Fin n → ℝ) :
    obsVec A C T v = 0 ↔ v ∈ LinearMap.ker (observabilityTrajectoryMap A C T) := by
  rw [← ker_observabilityStackMatrix_eq_ker_observabilityTrajectoryMap, LinearMap.mem_ker,
    Matrix.mulVecLin_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> ext idx
  · simpa [obsVec_apply] using congrArg (fun u : EuclideanSpace ℝ _ ↦ u idx) h
  · simpa [obsVec_apply] using congrFun h idx

section Covariance

variable (S_N : Matrix (Fin (T + 1) × Fin p) (Fin (T + 1) × Fin p) ℝ)

/-- Law of the noisy Gaussian output `Y_{0:T} = 𝒪_T(C) x + N` (`N ~ multivariateGaussian 0 S_N`). -/
noncomputable def gaussianOutputLaw (x : Fin n → ℝ) :
    Measure (EuclideanSpace ℝ (Fin (T + 1) × Fin p)) :=
  multivariateGaussian (WithLp.toLp 2 (fun idx ↦ (observabilityStackMatrix A C T *ᵥ x) idx)) S_N

/-- Definitional unfolding of `gaussianOutputLaw`. -/
theorem gaussianOutputLaw_def (x : Fin n → ℝ) :
    gaussianOutputLaw A C T S_N x = multivariateGaussian (obsVec A C T x) S_N := by rfl

/-- `gaussianOutputLaw A C T S_N x` is a probability measure. -/
instance isProbabilityMeasure_gaussianOutputLaw (x : Fin n → ℝ) :
    IsProbabilityMeasure (gaussianOutputLaw A C T S_N x) :=
  inferInstanceAs (IsProbabilityMeasure (multivariateGaussian _ S_N))

/-- Gaussian output boundary gap `B_C(x, x') = ‖S_N⁻¹/² 𝒪_T(C)(x - x')‖`. -/
noncomputable def gaussianObsGap (x x' : Fin n → ℝ) : ℝ :=
  ‖(CFC.sqrt S_N)⁻¹.toEuclideanLin (obsVec A C T (x - x'))‖

/-- Definitional unfolding of `gaussianObsGap`. -/
theorem gaussianObsGap_def (x x' : Fin n → ℝ) :
    gaussianObsGap A C T S_N x x' =
      ‖(CFC.sqrt S_N)⁻¹.toEuclideanLin (obsVec A C T (x - x'))‖ := by rfl

/-- `gaussianObsGap` is always nonnegative. -/
theorem gaussianObsGap_nonneg (x x' : Fin n → ℝ) :
    0 ≤ gaussianObsGap A C T S_N x x' := norm_nonneg _

end Covariance

/-- Shifting `N ~ multivariateGaussian 0 S_N` by `obsVec A C T x` gives `gaussianOutputLaw`. -/
theorem gaussianOutputLaw_eq_map_add
    {S_N : Matrix (Fin (T + 1) × Fin p) (Fin (T + 1) × Fin p) ℝ} (hS : S_N.PosSemidef)
    (x : Fin n → ℝ) :
    (multivariateGaussian 0 S_N).map (fun z ↦ obsVec A C T x + z) =
      gaussianOutputLaw A C T S_N x := by
  simpa [one_smul, smul_zero, add_zero, gaussianOutputLaw_def] using
    TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin (T + 1) × Fin p)) hS (obsVec A C T x) 1

section PosDefBounds

variable {S_N : Matrix (Fin (T + 1) × Fin p) (Fin (T + 1) × Fin p) ℝ} (hS : S_N.PosDef)
include hS

/-- If `S_N.PosDef` and `obsVec A C T (x - x') ≠ 0`, then `0 < gaussianObsGap A C T S_N x x'`. -/
theorem gaussianObsGap_pos_of_obsVec_ne_zero {x x' : Fin n → ℝ}
    (hne : obsVec A C T (x - x') ≠ 0) : 0 < gaussianObsGap A C T S_N x x' := by
  rw [gaussianObsGap_def, norm_pos_iff]
  have hdet : (CFC.sqrt S_N).det ≠ 0 := fun h ↦ by
    have hpos := hS.det_pos
    rw [← CFC.sqrt_mul_sqrt_self S_N hS.posSemidef.nonneg, Matrix.det_mul, h, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  intro h0; apply hne
  have h := Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hdet
    (obsVec A C T (x - x'))
  simp only [Matrix.toEuclideanCLM_apply] at h; rw [h0, map_zero] at h; exact h.symm

variable (x x' : Fin n → ℝ)

/-- Squared Mahalanobis representation of `gaussianObsGap` when `S_N.PosDef`. -/
theorem gaussianObsGap_sq :
    gaussianObsGap A C T S_N x x' ^ 2 =
      ⟪obsVec A C T (x - x'), S_N⁻¹.toEuclideanLin (obsVec A C T (x - x'))⟫ := by
  rw [gaussianObsGap_def, ← real_inner_self_eq_norm_sq]
  have hsqrt_herm : (CFC.sqrt S_N)ᴴ = CFC.sqrt S_N :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S_N)).isHermitian.eq
  have hinv_mul : ((CFC.sqrt S_N)⁻¹)ᴴ * 1 * (CFC.sqrt S_N)⁻¹ = S_N⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, hsqrt_herm, Matrix.mul_one, ← Matrix.mul_inv_rev,
      CFC.sqrt_mul_sqrt_self S_N hS.posSemidef.nonneg]
  calc ⟪(CFC.sqrt S_N)⁻¹.toEuclideanLin (obsVec A C T (x - x')),
          (CFC.sqrt S_N)⁻¹.toEuclideanLin (obsVec A C T (x - x'))⟫
      = ⟪(CFC.sqrt S_N)⁻¹.toEuclideanLin (obsVec A C T (x - x')),
          (1 : Matrix (Fin (T + 1) × Fin p) (Fin (T + 1) × Fin p) ℝ).toEuclideanLin
            ((CFC.sqrt S_N)⁻¹.toEuclideanLin (obsVec A C T (x - x')))⟫ := by simp
    _ = ⟪obsVec A C T (x - x'), S_N⁻¹.toEuclideanLin (obsVec A C T (x - x'))⟫ := by
          rw [Matrix.inner_toEuclideanLin_toEuclideanLin, hinv_mul]

/-- Exact Rényi divergence of positive order `q > 0` between two Gaussian output laws. -/
theorem renyiDiv_gaussianOutputLaw {q : ℝ} (hq : 0 < q) :
    renyiDiv (ENNReal.ofReal q) (gaussianOutputLaw A C T S_N x)
        (gaussianOutputLaw A C T S_N x') =
      ENNReal.ofReal (q * gaussianObsGap A C T S_N x x' ^ 2 / 2) := by
  rw [gaussianOutputLaw_def, gaussianOutputLaw_def,
    renyiDiv_multivariateGaussian_same_cov _ _ hS hq,
    show obsVec A C T x' - obsVec A C T x = -obsVec A C T (x - x') by rw [obsVec_sub, neg_sub],
    map_neg, inner_neg_neg, ← gaussianObsGap_sq A C T hS x x']

/-- Exact Kullback–Leibler divergence between two Gaussian output laws. -/
theorem klDiv_gaussianOutputLaw :
    klDiv (gaussianOutputLaw A C T S_N x) (gaussianOutputLaw A C T S_N x') =
      ENNReal.ofReal (gaussianObsGap A C T S_N x x' ^ 2 / 2) := by
  have h := renyiDiv_gaussianOutputLaw A C T hS x x' zero_lt_one
  rw [ENNReal.ofReal_one, renyiDiv_one, one_mul] at h; exact h

/-- Order-`1/2` Rényi divergence between two Gaussian output laws. -/
theorem renyiDiv_half_gaussianOutputLaw :
    renyiDiv (1 / 2) (gaussianOutputLaw A C T S_N x) (gaussianOutputLaw A C T S_N x') =
      ENNReal.ofReal (gaussianObsGap A C T S_N x x' ^ 2 / 4) := by
  have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rw [hhalf, renyiDiv_gaussianOutputLaw A C T hS x x' (by norm_num)]; congr 1; ring

/-- Exact Hellinger affinity between two Gaussian output laws via `exp_mul_renyiDiv`. -/
theorem hellingerAffinity_gaussianOutputLaw :
    hellingerAffinity (gaussianOutputLaw A C T S_N x) (gaussianOutputLaw A C T S_N x') =
      Real.exp (-(gaussianObsGap A C T S_N x x' ^ 2 / 8)) := by
  let μ := gaussianOutputLaw A C T S_N x; let ν := gaussianOutputLaw A C T S_N x'
  have hexp := exp_mul_renyiDiv (μ := μ) (ν := ν) (α := 1 / 2) (by simp) (by norm_num) (by simp)
  rw [show (1 / 2 : ℝ≥0∞).toReal = 1 / 2 by norm_num, renyiDiv_half_gaussianOutputLaw A C T hS x x',
    EReal.coe_ennreal_ofReal, max_eq_left (by positivity), ← EReal.coe_mul, EReal.exp_coe,
    ← ehellingerAffinity_def, ehellingerAffinity_eq_ofReal_hellingerAffinity] at hexp
  have htr := congrArg ENNReal.toReal hexp
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (hellingerAffinity_nonneg μ ν)] at htr
  dsimp only [μ, ν] at htr; rw [← htr]; congr 1; ring

/-- Pinsker total-variation upper bound in terms of `gaussianObsGap`. -/
theorem probTvDist_gaussianOutputLaw_le_pinsker :
    probTvDist (gaussianOutputLaw A C T S_N x) (gaussianOutputLaw A C T S_N x') ≤
      gaussianObsGap A C T S_N x x' / 2 := by
  have hkl := klDiv_gaussianOutputLaw A C T hS x x'
  have hp := probTvDist_le_sqrt_half_klDiv (by rw [hkl]; exact ENNReal.ofReal_ne_top)
  rw [hkl, ENNReal.toReal_ofReal (by positivity),
    show gaussianObsGap A C T S_N x x' ^ 2 / 2 / 2 = (gaussianObsGap A C T S_N x x' / 2) ^ 2
      by ring, Real.sqrt_sq (div_nonneg (gaussianObsGap_nonneg A C T S_N x x') zero_le_two)] at hp
  exact hp

/-- Le Cam / Rényi-`1/2` Hellinger total-variation upper bound in terms of `gaussianObsGap`. -/
theorem probTvDist_gaussianOutputLaw_le_hellinger :
    probTvDist (gaussianOutputLaw A C T S_N x) (gaussianOutputLaw A C T S_N x') ≤
      √(1 - Real.exp (-(gaussianObsGap A C T S_N x x') ^ 2 / 4)) := by
  let μ := gaussianOutputLaw A C T S_N x; let ν := gaussianOutputLaw A C T S_N x'
  have haff_sq : hellingerAffinity μ ν ^ 2 =
      Real.exp (-(gaussianObsGap A C T S_N x x' ^ 2 / 4)) := by
    rw [hellingerAffinity_gaussianOutputLaw A C T hS x x', sq, ← Real.exp_add]; congr 1; ring
  have hle := tvDist_sq_le_four_mul_one_sub_sq_hellingerAffinity μ ν
  rw [haff_sq, ← neg_div] at hle; exact probTvDist_le_sqrt_of_tvDist_sq_le hle

/-- Bretagnolle–Huber KL total-variation upper bound in terms of `gaussianObsGap`. -/
theorem probTvDist_gaussianOutputLaw_le_bretagnolleHuber :
    probTvDist (gaussianOutputLaw A C T S_N x) (gaussianOutputLaw A C T S_N x') ≤
      √(1 - Real.exp (-(gaussianObsGap A C T S_N x x') ^ 2 / 2)) := by
  let μ := gaussianOutputLaw A C T S_N x; let ν := gaussianOutputLaw A C T S_N x'
  have hkl := klDiv_gaussianOutputLaw A C T hS x x'
  have hbh := tvDist_sq_le_four_mul_one_sub_exp_neg_toReal_klDiv
    (μ := μ) (ν := ν) (by dsimp only [μ, ν]; rw [hkl]; exact ENNReal.ofReal_ne_top)
  dsimp only [μ, ν] at hbh; rw [hkl, ENNReal.toReal_ofReal (by positivity), ← neg_div] at hbh
  exact probTvDist_le_sqrt_of_tvDist_sq_le hbh

end PosDefBounds

/-- Appending an informative row `c` strictly increases `gaussianObsGap` from `0` on
`x - x' ∈ ker 𝒪_T(C)` for any positive-definite augmented noise covariance `S_aug`. -/
theorem gaussianObsGap_lt_appendRow_of_mem_ker (c : Fin n → ℝ)
    (S_N : Matrix (Fin (T + 1) × Fin p) (Fin (T + 1) × Fin p) ℝ)
    {S_aug : Matrix (Fin (T + 1) × Fin (p + 1)) (Fin (T + 1) × Fin (p + 1)) ℝ}
    (hS_aug : S_aug.PosDef) {x x' : Fin n → ℝ}
    (hv : x - x' ∈ LinearMap.ker (observabilityTrajectoryMap A C T))
    (ht : ∃ t : Fin (T + 1), c ⬝ᵥ (A ^ (t : ℕ) *ᵥ (x - x')) ≠ 0) :
    gaussianObsGap A C T S_N x x' = 0 ∧
      gaussianObsGap A C T S_N x x' < gaussianObsGap A (appendRow C c) T S_aug x x' := by
  have hzero : gaussianObsGap A C T S_N x x' = 0 := by
    rw [gaussianObsGap_def, (obsVec_eq_zero_iff_mem_ker A C T (x - x')).mpr hv, map_zero, norm_zero]
  have hne : obsVec A (appendRow C c) T (x - x') ≠ 0 := by
    obtain ⟨t, htc⟩ := ht; intro h0; apply htc
    have hi := congrArg (fun u : EuclideanSpace ℝ _ ↦ u (t, Fin.last p)) h0
    rw [obsVec_apply, observabilityStackMatrix_mulVec_apply, observabilityTrajectoryMap_apply] at hi
    simpa only [Matrix.mulVec, appendRow_last, PiLp.zero_apply] using hi
  exact ⟨hzero, by rw [hzero]; exact gaussianObsGap_pos_of_obsVec_ne_zero A _ T hS_aug hne⟩

/-- Norm-squared decomposition of `obsVec` upon appending sensor row `c`. -/
theorem norm_sq_obsVec_appendRow (c : Fin n → ℝ) (v : Fin n → ℝ) :
    ‖obsVec A (appendRow C c) T v‖ ^ 2 =
      ‖obsVec A C T v‖ ^ 2 + ∑ t : Fin (T + 1), (c ⬝ᵥ (A ^ (t : ℕ) *ᵥ v)) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hrow_sum : ∀ t : Fin (T + 1),
      (∑ i : Fin (p + 1), (obsVec A (appendRow C c) T v (t, i)) ^ 2) =
        (∑ i : Fin p, (obsVec A C T v (t, i)) ^ 2) + (c ⬝ᵥ (A ^ (t : ℕ) *ᵥ v)) ^ 2 := by
    intro t; rw [Fin.sum_univ_castSucc]; congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [obsVec_apply, obsVec_apply, observabilityStackMatrix_mulVec_apply,
        observabilityStackMatrix_mulVec_apply, observabilityTrajectoryMap_apply,
        observabilityTrajectoryMap_apply]
      simp only [Matrix.mulVec, dotProduct, appendRow_castSucc]
    · rw [obsVec_apply, observabilityStackMatrix_mulVec_apply, observabilityTrajectoryMap_apply]
      simp only [Matrix.mulVec, dotProduct, appendRow_last]
  simp_rw [hrow_sum, Finset.sum_add_distrib]

/-- Closed-form squared gap under isotropic noise `S_N = (σ ^ 2) • 1` (`σ ≠ 0`). -/
theorem gaussianObsGap_smul_one_sq {σ : ℝ} (hσ : σ ≠ 0) (x x' : Fin n → ℝ) :
    gaussianObsGap A C T ((σ ^ 2) • (1 : Matrix _ _ ℝ)) x x' ^ 2 =
      ‖obsVec A C T (x - x')‖ ^ 2 / σ ^ 2 := by
  let I : Matrix (Fin (T + 1) × Fin p) (Fin (T + 1) × Fin p) ℝ := 1
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hpos : ((σ ^ 2) • I).PosDef := Matrix.PosDef.one.smul hσ2
  have hinv : ((σ ^ 2) • I)⁻¹ = (σ ^ 2)⁻¹ • I := Matrix.inv_eq_right_inv
    (by rw [smul_mul_smul_comm, mul_inv_cancel₀ hσ2.ne', Matrix.mul_one, one_smul])
  rw [gaussianObsGap_sq A C T hpos x x', hinv, map_smul, LinearMap.smul_apply,
    show I.toEuclideanLin (obsVec A C T (x - x')) = obsVec A C T (x - x') by simp [I],
    inner_smul_right, real_inner_self_eq_norm_sq, div_eq_inv_mul, mul_comm]

/-- Under isotropic noise `(σ ^ 2) • 1`, appending `c` non-decreases `gaussianObsGap`, and
strictly increases it whenever `∃ t, c ⬝ᵥ (A ^ (t : ℕ) *ᵥ (x - x')) ≠ 0`. -/
theorem gaussianObsGap_smul_one_lt_appendRow (c : Fin n → ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (x x' : Fin n → ℝ) :
    gaussianObsGap A C T ((σ ^ 2) • (1 : Matrix _ _ ℝ)) x x' ≤
        gaussianObsGap A (appendRow C c) T ((σ ^ 2) • (1 : Matrix _ _ ℝ)) x x' ∧
      ((∃ t : Fin (T + 1), c ⬝ᵥ (A ^ (t : ℕ) *ᵥ (x - x')) ≠ 0) →
        gaussianObsGap A C T ((σ ^ 2) • (1 : Matrix _ _ ℝ)) x x' <
          gaussianObsGap A (appendRow C c) T ((σ ^ 2) • (1 : Matrix _ _ ℝ)) x x') := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have h0 := gaussianObsGap_smul_one_sq A C T hσ x x'
  have h1 := gaussianObsGap_smul_one_sq A (appendRow C c) T hσ x x'
  have hdec := norm_sq_obsVec_appendRow A C T c (x - x')
  have hsq_le : gaussianObsGap A C T ((σ ^ 2) • (1 : Matrix _ _ ℝ)) x x' ^ 2 ≤
      gaussianObsGap A (appendRow C c) T ((σ ^ 2) • (1 : Matrix _ _ ℝ)) x x' ^ 2 := by
    rw [h0, h1, hdec]; exact div_le_div_of_nonneg_right
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hσ2.le
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (gaussianObsGap_nonneg _ _ _ _ _ _),
      ← Real.sqrt_sq (gaussianObsGap_nonneg A (appendRow C c) T _ x x')]
    exact Real.sqrt_le_sqrt hsq_le
  · rintro ⟨t, htc⟩
    have hsum_pos := lt_of_lt_of_le (sq_pos_of_ne_zero htc) (Finset.single_le_sum
      (f := fun s : Fin (T + 1) ↦ (c ⬝ᵥ (A ^ (s : ℕ) *ᵥ (x - x'))) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ t))
    exact lt_of_pow_lt_pow_left₀ 2 (gaussianObsGap_nonneg _ _ _ _ _ _)
      (by rw [h0, h1, hdec]; exact div_lt_div_of_pos_right (lt_add_of_pos_right _ hsum_pos) hσ2)

end Parameterized

/-- Monotonicity on `[0, ∞)` of the Pinsker, Hellinger, and Bretagnolle–Huber TV bounds. -/
theorem monotoneOn_gaussianTvBound :
    MonotoneOn (fun b : ℝ ↦ b / 2) (Set.Ici 0) ∧
      MonotoneOn (fun b : ℝ ↦ √(1 - Real.exp (-(b ^ 2) / 4))) (Set.Ici 0) ∧
      MonotoneOn (fun b : ℝ ↦ √(1 - Real.exp (-(b ^ 2) / 2))) (Set.Ici 0) := by
  refine ⟨fun b₁ _ b₂ _ h ↦ div_le_div_of_nonneg_right h zero_le_two, ?_, ?_⟩ <;>
  · intro b₁ hb₁ b₂ _ h; have hsq : b₁ ^ 2 ≤ b₂ ^ 2 := pow_le_pow_left₀ hb₁ h 2
    exact Real.sqrt_le_sqrt (sub_le_sub_left (Real.exp_le_exp.mpr (by linarith)) 1)

/-- Worked 3D LTI Gaussian gap example along `e₂ = Pi.single 2 1` under isotropic noise. -/
theorem ltiTemplate_gaussianObsGap_strict {σ : ℝ} (hσ : σ ≠ 0) :
    let e₂ : Fin 3 → ℝ := Pi.single 2 1
    gaussianObsGap ltiTemplateA ltiTemplateC0 3 ((σ ^ 2) • (1 : Matrix _ _ ℝ)) e₂ 0 = 0 ∧
      0 < gaussianObsGap ltiTemplateA ltiTemplateC1 3 ((σ ^ 2) • (1 : Matrix _ _ ℝ)) e₂ 0 ∧
      0 < klDiv
        (gaussianOutputLaw ltiTemplateA ltiTemplateC1 3 ((σ ^ 2) • (1 : Matrix _ _ ℝ)) e₂)
        (gaussianOutputLaw ltiTemplateA ltiTemplateC1 3 ((σ ^ 2) • (1 : Matrix _ _ ℝ)) 0) := by
  intro e₂
  have hv : e₂ - 0 ∈ LinearMap.ker (observabilityTrajectoryMap ltiTemplateA ltiTemplateC0 3) := by
    rw [sub_zero, ker_ltiTemplateC0_eq_span_e2]; exact Submodule.subset_span (Set.mem_singleton e₂)
  have ht : ∃ t : Fin (3 + 1),
      (![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ (ltiTemplateA ^ (t : ℕ) *ᵥ (e₂ - 0)) ≠ 0 :=
    ⟨0, by simp [e₂, dotProduct, Fin.sum_univ_three]⟩
  let I₂ : Matrix (Fin (3 + 1) × Fin 2) (Fin (3 + 1) × Fin 2) ℝ := 1
  have hpos_cov : ((σ ^ 2) • I₂).PosDef := Matrix.PosDef.one.smul (sq_pos_of_ne_zero hσ)
  obtain ⟨h0, hlt⟩ := gaussianObsGap_lt_appendRow_of_mem_ker ltiTemplateA ltiTemplateC0 3
    ![0, 0, 1] ((σ ^ 2) • 1) hpos_cov hv ht
  rw [← ltiTemplateC1_eq_appendRow] at hlt
  have hgap_pos : 0 < gaussianObsGap ltiTemplateA ltiTemplateC1 3 ((σ ^ 2) • 1) e₂ 0 := by
    linarith
  have hkl := klDiv_gaussianOutputLaw ltiTemplateA ltiTemplateC1 3 hpos_cov e₂ 0
  have hkl_pos : 0 < klDiv
      (gaussianOutputLaw ltiTemplateA ltiTemplateC1 3 ((σ ^ 2) • 1) e₂)
      (gaussianOutputLaw ltiTemplateA ltiTemplateC1 3 ((σ ^ 2) • 1) 0) := by
    rw [hkl, ENNReal.ofReal_pos]; positivity
  exact ⟨h0, hgap_pos, hkl_pos⟩

end GaussianOutputGap

end Papers.arxiv_2607_03610
