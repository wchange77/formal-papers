module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiale Chen, Yalda Shabanzadeh, Elvir
   Crnčević, Torsten Hoefler, Dan Alistarh, "The Geometry of LLM Quantization: GPTQ as Babai's
   Nearest Plane Algorithm", arXiv:2507.18553 (v4), https://arxiv.org/abs/2507.18553. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_18553.Defs
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Data.Fin.Tuple.Sort

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import PaperLib.LinearAlgebra.Matrix.SemidefLDLT
import TauCeti.Analysis.InnerProductSpace.GramSchmidtOrtho
import TauCeti.Analysis.Matrix.LDL
import Papers.arxiv_2507_18553.BatchedBabai

/-!
# Quantization Order Heuristics, Act-Order, and Min-Pivot Greedy Schur-Complement Theory

This module formalizes channel-independent quantization order heuristics for GPTQ and Babai's
nearest plane algorithm from `arXiv:2507.18553v4` (*"The Geometry of LLM Quantization: GPTQ as
Babai's Nearest Plane Algorithm"*): uniform-scale trace reduction of the error-bound quadratic
form, ascending Babai and descending GPTQ `act-order` permutations, rank-1 Schur-complement
orthogonal-residual geometry and loop invariants of `Min-Pivot`, greedy shortest-residual
Gram-Schmidt optimality and `LDL.diag` agreement, and a `3 × 3` rational positive-definite witness
where `Min-Pivot` strictly improves `tr(D)` over `act-order`. Proved under standard Lean axioms.

## Main declarations

- `transpose_permMatrix_mul_self_apply`, `posDef_transpose_permMatrix_mul_self`,
  `uniform_scale_quadForm_eq_trace`: permutation conjugation and uniform-scale trace reduction.
- `babaiActOrderPerm`, `gptqActOrderPerm`, `monotone_babaiActOrderPerm_diag`,
  `antitone_gptqActOrderPerm_diag`: ascending Babai and descending GPTQ `act-order` permutations.
- `rankOneSchurUpdate_gram`, `sub_starProjection_span_singleton_sub_eq_sup`, `minPivotAt`,
  `minPivotLoop_invariants`, `minPivotPerm`, `minPivotPerm_spec`, `minPivotOrder_exists_perm`:
  Schur residual Gram identity, `minPivotLoop` invariants, and output permutation theorem.
- `gramSchmidt_eq_sub_starProjection_span_Iio`, `norm_gramSchmidt_minPivotPerm_le`,
  `ldl_diag_eq_sq_choleskyUpper`, `minPivotLoop_pivot_eq_gramSchmidt_and_ldl_diag`,
  `minPivotLoop_pivot_pos_and_eq_ldl_diag`, `minPivot_strict_trace_improvement_witness_fin_three`:
  shortest-residual Gram-Schmidt optimality, `LDL.diag` identity, and `3 × 3` witness.

## Source correspondence

- `main.tex` (`arXiv:2507.18553v4`): Section 4.5
  (`sec:quant_order`, `alg:ldl_pivot`) and Appendix C.3 (`sec:app_quant_order_comparison`).
-/

public section

namespace Papers.arxiv_2507_18553

open Matrix InnerProductSpace

/-! ### Part 1: Uniform-Scale Trace Objective & Act-Order -/

section UniformScaleAndActOrder

private lemma permMatrix_apply_eq {c : ℕ} {R : Type*} [Semiring R]
    (σ : Equiv.Perm (Fin c)) (i j : Fin c) :
    σ.permMatrix R i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

private lemma perm_apply_inv_self {α} (τ : Equiv.Perm α) (x : α) : τ (τ⁻¹ x) = x := by simp

private lemma perm_inv_apply_self {α} (τ : Equiv.Perm α) (x : α) : τ⁻¹ (τ x) = x := by simp

/-- Conjugating `M` by `T = τ.permMatrix ℝ` permutes rows and columns by `τ⁻¹`:
`(Tᵀ * M * T) i j = M (τ⁻¹ i) (τ⁻¹ j)`. -/
theorem transpose_permMatrix_mul_self_apply {c : ℕ} (τ : Equiv.Perm (Fin c))
    (M : Matrix (Fin c) (Fin c) ℝ) (i j : Fin c) :
    ((τ.permMatrix ℝ)ᵀ * M * τ.permMatrix ℝ) i j = M (τ⁻¹ i) (τ⁻¹ j) := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (τ⁻¹ j) fun k hk ↦ by
      rw [permMatrix_apply_eq, ite_eq_right_iff.mpr
        (fun h ↦ absurd (by rw [← h, perm_inv_apply_self]) hk), mul_zero],
    permMatrix_apply_eq, ite_eq_left_iff.mpr (fun h ↦ absurd (perm_apply_inv_self τ j) h),
    mul_one, Matrix.mul_apply, Fintype.sum_eq_single (τ⁻¹ i) fun k hk ↦ by
      rw [Matrix.transpose_apply, permMatrix_apply_eq, ite_eq_right_iff.mpr
        (fun h ↦ absurd (by rw [← h, perm_inv_apply_self]) hk), zero_mul],
    Matrix.transpose_apply, permMatrix_apply_eq,
    ite_eq_left_iff.mpr (fun h ↦ absurd (perm_apply_inv_self τ i) h), one_mul]

/-- Conjugating a positive-definite matrix `H` by `τ.permMatrix ℝ` preserves positive
definiteness. -/
theorem posDef_transpose_permMatrix_mul_self {c : ℕ} {H : Matrix (Fin c) (Fin c) ℝ}
    (hH : H.PosDef) (τ : Equiv.Perm (Fin c)) :
    ((τ.permMatrix ℝ)ᵀ * H * τ.permMatrix ℝ).PosDef := by
  have hu : IsUnit ((τ⁻¹).permMatrix ℝ) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr (by
      rw [Matrix.det_permutation]; exact Int.cast_ne_zero.mpr (Units.ne_zero _))
  simpa [Matrix.star_eq_conjTranspose, Matrix.transpose_permMatrix] using
    (Matrix.IsUnit.posDef_star_right_conjugate_iff hu).mpr hH

/-- For a uniform scale vector `s = fun _ ↦ s₀`, `T = τ.permMatrix ℝ`, and `D = Matrix.diagonal d`,
`(T⁻¹ *ᵥ s) ⬝ᵥ (D *ᵥ (T⁻¹ *ᵥ s)) = s₀ ^ 2 * D.trace` (`= s₀ ^ 2 * ∑ j, d j`). -/
theorem uniform_scale_quadForm_eq_trace {c : ℕ} (τ : Equiv.Perm (Fin c))
    (d : Fin c → ℝ) (s₀ : ℝ) :
    let T := τ.permMatrix ℝ
    let D := Matrix.diagonal d
    let s : Fin c → ℝ := fun _ ↦ s₀
    (T⁻¹ *ᵥ s) ⬝ᵥ (D *ᵥ (T⁻¹ *ᵥ s)) = s₀ ^ 2 * D.trace ∧ D.trace = ∑ j : Fin c, d j := by
  intro T D s
  have hs : T⁻¹ *ᵥ s = fun _ ↦ s₀ := by
    rw [(diagonal_mul_permMatrix τ s).2.1, (diagonal_mul_permMatrix τ s).2.2]; rfl
  refine ⟨?_, Matrix.trace_diagonal d⟩
  rw [hs, Matrix.trace_diagonal, dotProduct]
  simp only [D, Matrix.mulVec_diagonal, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Ascending Hessian-diagonal `act-order` permutation for Babai's nearest plane algorithm:
permuting `H` by `(babaiActOrderPerm H).permMatrix ℝ` sorts diagonal entries in ascending order. -/
noncomputable def babaiActOrderPerm {c : ℕ} (H : Matrix (Fin c) (Fin c) ℝ) : Equiv.Perm (Fin c) :=
  (Tuple.sort (fun j : Fin c ↦ H j j))⁻¹

/-- Definitional expansion of `babaiActOrderPerm`. -/
theorem babaiActOrderPerm_def {c : ℕ} (H : Matrix (Fin c) (Fin c) ℝ) :
    babaiActOrderPerm H = (Tuple.sort (fun j : Fin c ↦ H j j))⁻¹ := by rfl

@[simp, grind =]
theorem babaiActOrderPerm_apply {c : ℕ} (H : Matrix (Fin c) (Fin c) ℝ) (j : Fin c) :
    babaiActOrderPerm H j = (Tuple.sort (fun i : Fin c ↦ H i i))⁻¹ j := by rfl

@[simp, grind =]
theorem babaiActOrderPerm_symm_apply {c : ℕ} (H : Matrix (Fin c) (Fin c) ℝ) (j : Fin c) :
    (babaiActOrderPerm H)⁻¹ j = Tuple.sort (fun i : Fin c ↦ H i i) j := by rfl

/-- GPTQ's descending Hessian-diagonal `act-order` permutation `Fin.revPerm * babaiActOrderPerm H`,
corresponding to `babaiActOrderPerm H` under `gptqAlg_eq_babaiQuantize`. -/
noncomputable def gptqActOrderPerm {c : ℕ} (H : Matrix (Fin c) (Fin c) ℝ) : Equiv.Perm (Fin c) :=
  Fin.revPerm * babaiActOrderPerm H

/-- Definitional expansion of `gptqActOrderPerm`. -/
theorem gptqActOrderPerm_def {c : ℕ} (H : Matrix (Fin c) (Fin c) ℝ) :
    gptqActOrderPerm H = Fin.revPerm * babaiActOrderPerm H := by rfl

@[simp, grind =]
theorem gptqActOrderPerm_apply {c : ℕ} (H : Matrix (Fin c) (Fin c) ℝ) (j : Fin c) :
    gptqActOrderPerm H j = ((Tuple.sort (fun i : Fin c ↦ H i i))⁻¹ j).rev := by rfl

@[simp, grind =]
theorem gptqActOrderPerm_symm_apply {c : ℕ} (H : Matrix (Fin c) (Fin c) ℝ) (j : Fin c) :
    (gptqActOrderPerm H)⁻¹ j = Tuple.sort (fun i : Fin c ↦ H i i) j.rev := by
  have hrev_inv : (Fin.revPerm : Equiv.Perm (Fin c))⁻¹ = Fin.revPerm := Equiv.ext fun _ ↦ by simp
  rw [gptqActOrderPerm_def, _root_.mul_inv_rev, hrev_inv, Equiv.Perm.mul_apply,
    babaiActOrderPerm_symm_apply]; rfl

/-- Under `babaiActOrderPerm H`, the permuted Hessian diagonal is monotone (ascending). -/
theorem monotone_babaiActOrderPerm_diag {c : ℕ} (H : Matrix (Fin c) (Fin c) ℝ) :
    let τ := babaiActOrderPerm H
    let T := τ.permMatrix ℝ
    Monotone (fun j : Fin c ↦ H (τ⁻¹ j) (τ⁻¹ j)) ∧
      Monotone (fun j : Fin c ↦ (Tᵀ * H * T) j j) := by
  intro τ T
  have hmono : Monotone (fun j : Fin c ↦ H (τ⁻¹ j) (τ⁻¹ j)) :=
    Tuple.monotone_sort (fun i : Fin c ↦ H i i)
  exact ⟨hmono, by simpa only [T, transpose_permMatrix_mul_self_apply] using hmono⟩

/-- Under `gptqActOrderPerm H`, the permuted Hessian diagonal is antitone (descending). -/
theorem antitone_gptqActOrderPerm_diag {c : ℕ} (H : Matrix (Fin c) (Fin c) ℝ) :
    let σ := gptqActOrderPerm H
    let P := σ.permMatrix ℝ
    Antitone (fun j : Fin c ↦ H (σ⁻¹ j) (σ⁻¹ j)) ∧
      Antitone (fun j : Fin c ↦ (Pᵀ * H * P) j j) := by
  intro σ P
  have hant : Antitone (fun j : Fin c ↦ H (σ⁻¹ j) (σ⁻¹ j)) := fun _ _ hab ↦ by
    simp only [σ, gptqActOrderPerm_symm_apply]
    exact Tuple.monotone_sort (fun i : Fin c ↦ H i i) (Fin.rev_le_rev.mpr hab)
  exact ⟨hant, by simpa only [P, transpose_permMatrix_mul_self_apply] using hant⟩

end UniformScaleAndActOrder

/-! ### Part 2: Rank-1 Schur Update, `Min-Pivot` Invariants, Gram-Schmidt & LDL Diagonal -/

section MinPivotTheory

/-- Rank-1 Schur complement of a Gram matrix `Matrix.gram ℝ r` at pivot `p` equals the Gram matrix
of the orthogonal residuals `r i - (ℝ ∙ r p).starProjection (r i)`. -/
theorem rankOneSchurUpdate_gram {n c : ℕ} (r : Fin c → EuclideanSpace ℝ (Fin n)) (p : Fin c) :
    rankOneSchurUpdate (Matrix.gram ℝ r) p =
      Matrix.gram ℝ (fun i ↦ r i - (ℝ ∙ r p).starProjection (r i)) := by
  ext i j
  simp only [rankOneSchurUpdate_apply, Matrix.gram_apply, Submodule.starProjection_singleton,
    RCLike.ofReal_real_eq_id, id_eq]
  by_cases hrp : r p = 0
  · simp [hrp]
  · have hnorm_ne : ‖r p‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hrp)
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm (r p) (r i)]
    field_simp [hnorm_ne]; ring

/-- Projecting `u - K.starProjection u` orthogonally away from `v - K.starProjection v` yields
`u - (K ⊔ (ℝ ∙ v)).starProjection u`. -/
theorem sub_starProjection_span_singleton_sub_eq_sup {n : ℕ}
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (v u : EuclideanSpace ℝ (Fin n)) :
    (u - K.starProjection u) -
        (ℝ ∙ (v - K.starProjection v)).starProjection (u - K.starProjection u) =
      u - (K ⊔ (ℝ ∙ v)).starProjection u := by
  let rv := v - K.starProjection v
  let ru := u - K.starProjection u
  set w : EuclideanSpace ℝ (Fin n) := K.starProjection u + (ℝ ∙ rv).starProjection ru
  have hw_mem : w ∈ K ⊔ (ℝ ∙ v) := by
    refine Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.starProjection_apply_mem K u)) ?_
    rw [Submodule.starProjection_singleton]; simp only [RCLike.ofReal_real_eq_id, id_eq]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))
      (Submodule.mem_sup_left (Submodule.starProjection_apply_mem K v)))
  have hu_sub_w : u - w = ru - (ℝ ∙ rv).starProjection ru := by dsimp only [w, ru]; abel
  have horth_K : ∀ k ∈ K, ⟪u - w, k⟫_ℝ = 0 := fun k hk ↦ by
    rw [hu_sub_w, inner_sub_left, Submodule.starProjection_inner_eq_zero u k hk,
      Submodule.starProjection_singleton, real_inner_smul_left,
      Submodule.starProjection_inner_eq_zero v k hk, mul_zero, sub_zero]
  have horth_v : ⟪u - w, v⟫_ℝ = 0 := by
    have hv_decomp : v = K.starProjection v + rv := by dsimp only [rv]; abel
    rw [hv_decomp, inner_add_right, horth_K _ (Submodule.starProjection_apply_mem K v),
      hu_sub_w, Submodule.starProjection_inner_eq_zero ru rv (Submodule.mem_span_singleton_self rv),
      add_zero]
  have hproj : (K ⊔ (ℝ ∙ v)).starProjection u = w := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hw_mem fun z hz ↦ ?_
    obtain ⟨k, hk, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [inner_add_right, real_inner_smul_right, horth_K k hk, horth_v, mul_zero, add_zero]
  rw [hproj, hu_sub_w]

/-- `chooseMinPivot H hJ` belongs to `J` and minimizes `H i i` over `i ∈ J`. -/
theorem chooseMinPivot_spec {c : ℕ} (H : Matrix (Fin c) (Fin c) ℝ) {J : Finset (Fin c)}
    (hJ : J.Nonempty) :
    chooseMinPivot H hJ ∈ J ∧
      ∀ i ∈ J, H (chooseMinPivot H hJ) (chooseMinPivot H hJ) ≤ H i i := by
  have hmem : chooseMinPivot H hJ ∈
      J.filter (fun i ↦ H i i = (J.image (fun k ↦ H k k)).min' (hJ.image _)) := by
    rw [chooseMinPivot_def]; exact Finset.min'_mem _ _
  obtain ⟨hJ_mem, hval⟩ := Finset.mem_filter.mp hmem
  exact ⟨hJ_mem, fun i hi ↦ hval ▸ Finset.min'_le _ _ (Finset.mem_image_of_mem _ hi)⟩

private lemma chooseMinPivot_eq_of_lt {c : ℕ} (H : Matrix (Fin c) (Fin c) ℝ)
    {J : Finset (Fin c)} (hJ : J.Nonempty) {p : Fin c} (hp : p ∈ J)
    (hlt : ∀ i ∈ J, i ≠ p → H p p < H i i) :
    chooseMinPivot H hJ = p := by
  by_contra hne
  exact not_lt_of_ge ((chooseMinPivot_spec H hJ).2 p hp) (hlt _ (chooseMinPivot_spec H hJ).1 hne)

/-- After `k ≤ c` iterations of `minPivotLoop` from `Finset.univ`, `c - k` active indices remain. -/
theorem minPivotLoop_active_card {c : ℕ} (H : Matrix (Fin c) (Fin c) ℝ) :
    ∀ (k : ℕ) (hk : k ≤ c), (minPivotLoop k hk ⟨Finset.univ, H, 0⟩).active.card = c - k
  | 0, _ => by simp
  | k + 1, hk => by
      have ih := minPivotLoop_active_card H k (Nat.le_of_lt hk)
      have hne : (minPivotLoop k (Nat.le_of_lt hk) ⟨Finset.univ, H, 0⟩).active.Nonempty :=
        Finset.card_pos.mp (by omega)
      rw [minPivotLoop_succ]; simp only [hne, ↓reduceDIte, minPivotStep_def]
      rw [Finset.card_erase_of_mem (chooseMinPivot_spec _ hne).1, ih]; omega

/-- At every step `j : Fin c`, the active set of `minPivotLoop` is nonempty. -/
theorem minPivotLoop_active_nonempty {c : ℕ} (H : Matrix (Fin c) (Fin c) ℝ) (j : Fin c) :
    (minPivotLoop j.1 j.isLt.le ⟨Finset.univ, H, 0⟩).active.Nonempty :=
  Finset.card_pos.mp (by rw [minPivotLoop_active_card]; omega)

/-- Pivot coordinate selected at iteration `j : Fin c` of `minPivotLoop` on `H`. -/
noncomputable def minPivotAt {c : ℕ} (H : Matrix (Fin c) (Fin c) ℝ) (j : Fin c) : Fin c :=
  chooseMinPivot (minPivotLoop j.1 j.isLt.le ⟨Finset.univ, H, 0⟩).mat
    (minPivotLoop_active_nonempty H j)

/-- Definitional expansion of `minPivotAt`. -/
theorem minPivotAt_def {c : ℕ} (H : Matrix (Fin c) (Fin c) ℝ) (j : Fin c) :
    minPivotAt H j = chooseMinPivot (minPivotLoop j.1 j.isLt.le ⟨Finset.univ, H, 0⟩).mat
      (minPivotLoop_active_nonempty H j) := by rfl

private lemma minPivotLoop_succ_eq_step {c : ℕ} (H : Matrix (Fin c) (Fin c) ℝ)
    (k : ℕ) (hk : k + 1 ≤ c) :
    minPivotLoop (k + 1) hk ⟨Finset.univ, H, 0⟩ =
      minPivotStep ⟨k, hk⟩ (minPivotLoop k (Nat.le_of_lt hk) ⟨Finset.univ, H, 0⟩)
        (minPivotLoop_active_nonempty H ⟨k, hk⟩) := by
  have hne := minPivotLoop_active_nonempty H ⟨k, hk⟩
  rw [minPivotLoop_succ]; simp only [hne, ↓reduceDIte]

private lemma range_fin_succ_eq_union {α : Type*} {c k : ℕ} (hk : k + 1 ≤ c) (f : Fin c → α) :
    (Set.range fun m : Fin (k + 1) ↦ f ⟨m.1, lt_of_lt_of_le m.2 hk⟩) =
      (Set.range fun m : Fin k ↦ f ⟨m.1, lt_of_lt_of_le m.2 (Nat.le_of_lt hk)⟩) ∪
        {f ⟨k, hk⟩} := by
  ext x; simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
  exact ⟨fun ⟨⟨m, hm⟩, hx⟩ ↦ (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm)).elim
      (fun hlt ↦ Or.inl ⟨⟨m, hlt⟩, hx⟩) (fun heq ↦ Or.inr (hx ▸ by subst heq; rfl)),
    fun h ↦ h.elim (fun ⟨⟨m, hm⟩, hx⟩ ↦ ⟨⟨m, Nat.lt_succ_of_lt hm⟩, hx⟩)
      (fun hx ↦ ⟨⟨k, Nat.lt_succ_self k⟩, hx.symm⟩)⟩

private lemma minPivotLoop_active_and_permMat {c : ℕ} (H : Matrix (Fin c) (Fin c) ℝ) :
    ∀ (k : ℕ) (hk : k ≤ c),
      Function.Injective (fun m : Fin k ↦ minPivotAt H ⟨m.1, lt_of_lt_of_le m.2 hk⟩) ∧
        (minPivotLoop k hk ⟨Finset.univ, H, 0⟩).active =
          Finset.univ \
            Finset.image (fun m : Fin k ↦ minPivotAt H ⟨m.1, lt_of_lt_of_le m.2 hk⟩) Finset.univ ∧
        ∀ a j : Fin c,
          (minPivotLoop k hk ⟨Finset.univ, H, 0⟩).permMat a j =
            if h : j.1 < k then
              if a = minPivotAt H ⟨j.1, lt_of_lt_of_le h hk⟩ then 1 else 0
            else 0
  | 0, _ => ⟨fun m ↦ Fin.elim0 m, by ext x; simp, fun _ _ ↦ by simp⟩
  | k + 1, hk => by
      obtain ⟨hinj_k, hact_k, hperm_k⟩ := minPivotLoop_active_and_permMat H k (Nat.le_of_lt hk)
      rw [minPivotLoop_succ_eq_step, minPivotStep_def]; dsimp only
      let pk := minPivotAt H ⟨k, hk⟩
      have hpk_mem : pk ∈ (minPivotLoop k (Nat.le_of_lt hk) ⟨Finset.univ, H, 0⟩).active :=
        (chooseMinPivot_spec _ (minPivotLoop_active_nonempty H ⟨k, hk⟩)).1
      have hpk_ne : ∀ m : Fin k, pk ≠ minPivotAt H ⟨m.1, lt_of_lt_of_le m.2 (Nat.le_of_lt hk)⟩ :=
        fun m heq ↦ (Finset.mem_sdiff.mp (hact_k ▸ hpk_mem)).2
          (Finset.mem_image.mpr ⟨m, Finset.mem_univ m, heq.symm⟩)
      have himg_eq : Finset.image (fun m : Fin (k + 1) ↦ minPivotAt H ⟨m.1, lt_of_lt_of_le m.2 hk⟩)
          Finset.univ = insert pk (Finset.image
            (fun m : Fin k ↦ minPivotAt H ⟨m.1, lt_of_lt_of_le m.2 (Nat.le_of_lt hk)⟩)
            Finset.univ) := by
        apply Finset.coe_inj.mp
        simpa [Set.union_comm] using range_fin_succ_eq_union hk (minPivotAt H)
      refine ⟨?_, ?_, ?_⟩
      · intro ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ heq
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm₁) with h₁ | rfl <;>
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm₂) with h₂ | rfl
        · exact Fin.ext (Fin.mk.inj (hinj_k (a₁ := ⟨m₁, h₁⟩) (a₂ := ⟨m₂, h₂⟩) heq))
        · exact False.elim (hpk_ne ⟨m₁, h₁⟩ heq.symm)
        · exact False.elim (hpk_ne ⟨m₂, h₂⟩ heq)
        · rfl
      · change (minPivotLoop k (Nat.le_of_lt hk) ⟨Finset.univ, H, 0⟩).active.erase pk = _
        rw [hact_k, himg_eq]; ext x; simp
      · intro a j
        change (if a = pk ∧ j = ⟨k, hk⟩ then 1
          else (minPivotLoop k (Nat.le_of_lt hk) ⟨Finset.univ, H, 0⟩).permMat a j) = _
        rw [hperm_k a j]
        by_cases hjk : j.1 = k
        · have hj_eq : j = ⟨k, hk⟩ := Fin.ext hjk; simp [hj_eq, pk]
        · have hj_ne : j ≠ ⟨k, hk⟩ := fun h ↦ hjk (congr_arg Fin.val h)
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hj_ne)]
          by_cases hlt : j.1 < k
          · simp [hlt, show j.1 < k + 1 by omega]
          · simp [hlt, show ¬ j.1 < k + 1 by omega]

private lemma minPivotLoop_gram_mat {n c : ℕ} (b : Fin c → EuclideanSpace ℝ (Fin n)) :
    ∀ (k : ℕ) (hk : k ≤ c),
      (minPivotLoop k hk ⟨Finset.univ, Matrix.gram ℝ b, 0⟩).mat =
        Matrix.gram ℝ (fun i ↦ b i - (Submodule.span ℝ (Set.range fun m : Fin k ↦
          b (minPivotAt (Matrix.gram ℝ b) ⟨m.1, lt_of_lt_of_le m.2 hk⟩))).starProjection (b i))
  | 0, _ => by
      have hrange : (Set.range fun m : Fin 0 ↦ Fin.elim0 m) =
          (∅ : Set (EuclideanSpace ℝ (Fin n))) := by ext x; simp
      have hfn : (fun m : Fin 0 ↦ b (minPivotAt (Matrix.gram ℝ b) ⟨m.1, Fin.elim0 m⟩)) =
          fun m : Fin 0 ↦ Fin.elim0 m := funext fun m ↦ Fin.elim0 m
      simp [hfn, hrange]
  | k + 1, hk => by
      have ih := minPivotLoop_gram_mat b k (Nat.le_of_lt hk)
      rw [minPivotLoop_succ_eq_step, minPivotStep_def]
      change rankOneSchurUpdate
          (minPivotLoop k (Nat.le_of_lt hk) ⟨Finset.univ, Matrix.gram ℝ b, 0⟩).mat
          (minPivotAt (Matrix.gram ℝ b) ⟨k, hk⟩) = _
      rw [ih, rankOneSchurUpdate_gram]
      have hspan : Submodule.span ℝ (Set.range fun m : Fin k ↦
            b (minPivotAt (Matrix.gram ℝ b) ⟨m.1, lt_of_lt_of_le m.2 (Nat.le_of_lt hk)⟩)) ⊔
          (ℝ ∙ b (minPivotAt (Matrix.gram ℝ b) ⟨k, hk⟩)) =
          Submodule.span ℝ (Set.range fun m : Fin (k + 1) ↦
            b (minPivotAt (Matrix.gram ℝ b) ⟨m.1, lt_of_lt_of_le m.2 hk⟩)) := by
        rw [← Submodule.span_union,
          ← range_fin_succ_eq_union hk (fun m ↦ b (minPivotAt (Matrix.gram ℝ b) m))]
      have hproj_congr : ∀ {U₁ U₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))}, U₁ = U₂ →
          ∀ x, U₁.starProjection x = U₂.starProjection x := by rintro _ _ rfl _; rfl
      congr 1; funext i
      rw [sub_starProjection_span_singleton_sub_eq_sup, hproj_congr hspan]

/-- Step-by-step invariants of `minPivotLoop` (`0 ≤ k ≤ c`) on `H = Matrix.gram ℝ b` for a
linearly independent family `b : Fin c → EuclideanSpace ℝ (Fin n)`. -/
theorem minPivotLoop_invariants {n c : ℕ} {b : Fin c → EuclideanSpace ℝ (Fin n)}
    (hb : LinearIndependent ℝ b) (k : ℕ) (hk : k ≤ c) :
    let H := Matrix.gram ℝ b
    let st := minPivotLoop k hk ⟨Finset.univ, H, 0⟩
    let pivots : Fin k → Fin c := fun m ↦ minPivotAt H ⟨m.1, lt_of_lt_of_le m.2 hk⟩
    st.active.card = c - k ∧
      Function.Injective pivots ∧
      st.active = Finset.univ \ Finset.image pivots Finset.univ ∧
      (∀ a j : Fin c, st.permMat a j =
        if h : j.1 < k then (if a = pivots ⟨j.1, h⟩ then 1 else 0) else 0) ∧
      st.mat = Matrix.gram ℝ (fun i ↦
        b i - (Submodule.span ℝ ((b ∘ pivots) '' Set.univ)).starProjection (b i)) ∧
      (∀ i ∈ st.active, 0 < st.mat i i) := by
  intro H st pivots
  obtain ⟨hinj, hact, hperm⟩ := minPivotLoop_active_and_permMat H k hk
  have hmat := minPivotLoop_gram_mat b k hk
  refine ⟨minPivotLoop_active_card H k hk, hinj, hact, hperm, by rwa [Set.image_univ], ?_⟩
  intro i hi
  have hi_not_range : i ∉ Set.range pivots := fun ⟨m, hm⟩ ↦
    (Finset.mem_sdiff.mp (hact ▸ hi)).2 (hm ▸ Finset.mem_image_of_mem pivots (Finset.mem_univ m))
  have hnot_mem : b i ∉ Submodule.span ℝ (Set.range (b ∘ pivots)) := by
    rw [Set.range_comp]; exact hb.notMem_span_image hi_not_range
  have hres_ne : b i - (Submodule.span ℝ (Set.range (b ∘ pivots))).starProjection (b i) ≠ 0 :=
    fun hsub ↦ hnot_mem (sub_eq_zero.mp hsub ▸ Submodule.starProjection_apply_mem _ (b i))
  change 0 < (minPivotLoop k hk ⟨Finset.univ, Matrix.gram ℝ b, 0⟩).mat i i
  rw [hmat, Matrix.gram_apply, real_inner_self_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr hres_ne)

/-- The sequence of pivots `minPivotAt H : Fin c → Fin c` is injective. -/
theorem minPivotAt_injective {c : ℕ} (H : Matrix (Fin c) (Fin c) ℝ) :
    Function.Injective (minPivotAt H) := by
  simpa using (minPivotLoop_active_and_permMat H c le_rfl).1

/-- Canonical permutation `τ : Equiv.Perm (Fin c)` produced by `Min-Pivot` on `H`, satisfying
`minPivotOrder H = τ.permMatrix ℝ` and `τ⁻¹ j = minPivotAt H j`. -/
noncomputable def minPivotPerm {c : ℕ} (H : Matrix (Fin c) (Fin c) ℝ) : Equiv.Perm (Fin c) :=
  (Equiv.ofBijective (minPivotAt H)
    (Finite.injective_iff_bijective.mp (minPivotAt_injective H)))⁻¹

/-- Definitional expansion of `minPivotPerm`. -/
theorem minPivotPerm_def {c : ℕ} (H : Matrix (Fin c) (Fin c) ℝ) :
    minPivotPerm H = (Equiv.ofBijective (minPivotAt H)
      (Finite.injective_iff_bijective.mp (minPivotAt_injective H)))⁻¹ := by rfl

@[simp, grind =]
theorem minPivotPerm_symm_apply {c : ℕ} (H : Matrix (Fin c) (Fin c) ℝ) (j : Fin c) :
    (minPivotPerm H)⁻¹ j = minPivotAt H j := by simp [minPivotPerm]

@[simp, grind =]
theorem minPivotPerm_minPivotAt {c : ℕ} (H : Matrix (Fin c) (Fin c) ℝ) (j : Fin c) :
    minPivotPerm H (minPivotAt H j) = j := by
  rw [← minPivotPerm_symm_apply, perm_apply_inv_self]

/-- `minPivotOrder H` equals `(minPivotPerm H).permMatrix ℝ` and has all entries in `{0, 1}`. -/
theorem minPivotPerm_spec {c : ℕ} (H : Matrix (Fin c) (Fin c) ℝ) :
    minPivotOrder H = (minPivotPerm H).permMatrix ℝ ∧
      ∀ a j : Fin c, minPivotOrder H a j ∈ ({0, 1} : Set ℝ) := by
  have hperm := (minPivotLoop_active_and_permMat H c le_rfl).2.2
  have heq : minPivotOrder H = (minPivotPerm H).permMatrix ℝ := by
    ext a j
    rw [minPivotOrder_def, hperm a j, permMatrix_apply_eq]; simp only [j.isLt, ↓reduceDIte]
    exact if_congr ⟨fun h ↦ by rw [h, minPivotPerm_minPivotAt],
      fun h ↦ by rw [← h, ← minPivotPerm_symm_apply, perm_inv_apply_self]⟩ rfl rfl
  refine ⟨heq, fun a j ↦ ?_⟩
  rw [heq, permMatrix_apply_eq]; split_ifs <;> simp

/-- Existence and uniqueness of `τ : Equiv.Perm (Fin c)` with `minPivotOrder H = τ.permMatrix ℝ`,
together with `{0, 1}`-valuedness of `minPivotOrder H`. -/
theorem minPivotOrder_exists_perm {c : ℕ} (H : Matrix (Fin c) (Fin c) ℝ) :
    (∃! τ : Equiv.Perm (Fin c), minPivotOrder H = τ.permMatrix ℝ) ∧
      ∀ a j : Fin c, minPivotOrder H a j ∈ ({0, 1} : Set ℝ) := by
  obtain ⟨heq, h01⟩ := minPivotPerm_spec H
  refine ⟨⟨minPivotPerm H, heq, fun τ hτ ↦ Equiv.ext fun a ↦ ?_⟩, h01⟩
  have hentry := congr_fun (congr_fun (hτ.symm.trans heq) a) (τ a)
  rw [permMatrix_apply_eq, permMatrix_apply_eq] at hentry; simp only [↓reduceIte] at hentry
  by_contra hne
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hne)] at hentry
  exact one_ne_zero hentry

/-- The `k`-th unnormalized Gram-Schmidt vector of `v` equals the orthogonal residual
`v k - (Submodule.span ℝ (v '' Set.Iio k)).starProjection (v k)`. -/
theorem gramSchmidt_eq_sub_starProjection_span_Iio {n c : ℕ}
    (v : Fin c → EuclideanSpace ℝ (Fin n)) (k : Fin c) :
    InnerProductSpace.gramSchmidt ℝ v k =
      v k - (Submodule.span ℝ (v '' Set.Iio k)).starProjection (v k) := by
  let U := Submodule.span ℝ (v '' Set.Iio k)
  let w := ∑ i ∈ Finset.Iio k, (ℝ ∙ InnerProductSpace.gramSchmidt ℝ v i).starProjection (v k)
  have hgs : InnerProductSpace.gramSchmidt ℝ v k = v k - w :=
    InnerProductSpace.gramSchmidt_def ℝ v k
  have hw_mem : w ∈ U := by
    change w ∈ Submodule.span ℝ (v '' Set.Iio k)
    rw [← InnerProductSpace.span_gramSchmidt_Iio ℝ v k]
    exact Submodule.sum_mem _ fun i hi ↦ Submodule.span_mono
      (by rintro _ rfl; exact ⟨i, Finset.mem_Iio.mp hi, rfl⟩)
      (Submodule.starProjection_apply_mem _ (v k))
  have hproj : U.starProjection (v k) = w := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hw_mem fun z hz ↦ ?_
    rw [← hgs]
    exact Submodule.span_induction
      (fun _ ⟨i, hi, hxi⟩ ↦ hxi ▸ InnerProductSpace.gramSchmidt_inv_triangular ℝ v hi)
      (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
      (fun _ _ _ hx ↦ by rw [real_inner_smul_right, hx, mul_zero]) hz
  rw [hproj, hgs]

private lemma span_pivots_eq_span_Iio {n c : ℕ} (b : Fin c → EuclideanSpace ℝ (Fin n))
    (k : Fin c) :
    Submodule.span ℝ (Set.range fun m : Fin k.1 ↦
        b (minPivotAt (Matrix.gram ℝ b) ⟨m.1, lt_of_lt_of_le m.2 k.isLt.le⟩)) =
      Submodule.span ℝ ((b ∘ ⇑(minPivotPerm (Matrix.gram ℝ b))⁻¹) '' Set.Iio k) := by
  congr 1; ext x
  simp only [Set.mem_range, Function.comp_apply, Set.mem_image, Set.mem_Iio,
    minPivotPerm_symm_apply]
  exact ⟨fun ⟨⟨m, hm⟩, hx⟩ ↦ ⟨⟨m, lt_trans hm k.isLt⟩, hm, hx⟩,
    fun ⟨⟨m, _⟩, hmk, hx⟩ ↦ ⟨⟨m, hmk⟩, hx⟩⟩

/-- Greedy shortest-residual property of `Min-Pivot`: at step `k : Fin c`, the `k`-th Gram-Schmidt
vector along `b ∘ ⇑(minPivotPerm H)⁻¹` has norm at most `‖b i - K_k.starProjection (b i)‖` for
every unpivoted index `i` (`∀ m < k, i ≠ (minPivotPerm H)⁻¹ m`). -/
theorem norm_gramSchmidt_minPivotPerm_le {n c : ℕ} (b : Fin c → EuclideanSpace ℝ (Fin n))
    (k i : Fin c)
    (hi : ∀ m : Fin c, m < k → i ≠ (minPivotPerm (Matrix.gram ℝ b))⁻¹ m) :
    let H := Matrix.gram ℝ b
    let τ := minPivotPerm H
    let K := Submodule.span ℝ ((b ∘ ⇑τ⁻¹) '' Set.Iio k)
    ‖InnerProductSpace.gramSchmidt ℝ (b ∘ ⇑τ⁻¹) k‖ ≤ ‖b i - K.starProjection (b i)‖ := by
  dsimp only
  have hact := (minPivotLoop_active_and_permMat (Matrix.gram ℝ b) k.1 k.isLt.le).2.1
  have hi_act : i ∈ (minPivotLoop k.1 k.isLt.le ⟨Finset.univ, Matrix.gram ℝ b, 0⟩).active := by
    rw [hact, Finset.mem_sdiff]
    refine ⟨Finset.mem_univ i, fun hmem ↦ ?_⟩
    obtain ⟨⟨m, hm⟩, _, rfl⟩ := Finset.mem_image.mp hmem
    exact hi ⟨m, lt_trans hm k.isLt⟩ hm (by simp)
  have hle := (chooseMinPivot_spec
    (minPivotLoop k.1 k.isLt.le ⟨Finset.univ, Matrix.gram ℝ b, 0⟩).mat
    (minPivotLoop_active_nonempty (Matrix.gram ℝ b) k)).2 i hi_act
  change (minPivotLoop k.1 k.isLt.le ⟨Finset.univ, Matrix.gram ℝ b, 0⟩).mat
      (minPivotAt (Matrix.gram ℝ b) k) (minPivotAt (Matrix.gram ℝ b) k) ≤
    (minPivotLoop k.1 k.isLt.le ⟨Finset.univ, Matrix.gram ℝ b, 0⟩).mat i i at hle
  rw [minPivotLoop_gram_mat b k.1 k.isLt.le, span_pivots_eq_span_Iio b k,
    Matrix.gram_apply, Matrix.gram_apply, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq] at hle
  have hgs_eq : b (minPivotAt (Matrix.gram ℝ b) k) -
      (Submodule.span ℝ ((b ∘ ⇑(minPivotPerm (Matrix.gram ℝ b))⁻¹) '' Set.Iio k)).starProjection
        (b (minPivotAt (Matrix.gram ℝ b) k)) =
      InnerProductSpace.gramSchmidt ℝ (b ∘ ⇑(minPivotPerm (Matrix.gram ℝ b))⁻¹) k := by
    rw [gramSchmidt_eq_sub_starProjection_span_Iio (b ∘ ⇑(minPivotPerm (Matrix.gram ℝ b))⁻¹) k]
    simp only [Function.comp_apply, minPivotPerm_symm_apply]
  rw [hgs_eq] at hle
  exact le_of_sq_le_sq hle (norm_nonneg _)

/-- For any positive-definite real matrix `S`, `LDL.diagEntries hS` equals the squared diagonal of
`hS.choleskyUpper`, and `LDL.diag hS k k = (hS.choleskyUpper k k) ^ 2`. -/
theorem ldl_diag_eq_sq_choleskyUpper {c : ℕ} {S : Matrix (Fin c) (Fin c) ℝ} (hS : S.PosDef) :
    LDL.diagEntries hS = (fun j ↦ (hS.choleskyUpper j j) ^ 2) ∧
      ∀ k : Fin c, LDL.diag hS k k = (hS.choleskyUpper k k) ^ 2 := by
  let R := hS.choleskyUpper
  let invD : Fin c → ℝ := fun j ↦ (R j j)⁻¹
  let LR : Matrix (Fin c) (Fin c) ℝ := Rᵀ * Matrix.diagonal invD
  have hLR_unit : LR.IsUnitLowerTriangular := by
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · dsimp only [LR, R]; have hij' : i < j := hij
      rw [Matrix.mul_diagonal, Matrix.transpose_apply, hS.isUpperTriangular_choleskyUpper hij',
        zero_mul]
    · dsimp only [LR, R]; rw [Matrix.mul_diagonal, Matrix.transpose_apply]
      exact mul_inv_cancel₀ (ne_of_gt (hS.choleskyUpper_diag_pos i))
  have h1 : S.IsSemidefLDLT (LDL.lower hS) (LDL.diagEntries hS) := by
    refine ⟨⟨LDL.isLowerTriangular_lower hS, LDL.lower_apply_diag hS⟩,
      fun i ↦ le_of_lt (LDL.diagEntries_pos hS i),
      fun _ j h0 _ ↦ False.elim ((ne_of_gt (LDL.diagEntries_pos hS j)) h0), ?_⟩
    have hconj := LDL.lower_conj_diag hS
    rw [LDL.diag, conjTranspose_eq_transpose_of_trivial] at hconj; exact hconj.symm
  have h2 : S.IsSemidefLDLT LR (fun j ↦ (R j j) ^ 2) := by
    refine ⟨hLR_unit, fun _ ↦ sq_nonneg _,
      fun _ j h0 _ ↦ False.elim ((ne_of_gt (sq_pos_of_pos (hS.choleskyUpper_diag_pos j))) h0), ?_⟩
    have hLR_T : LRᵀ = Matrix.diagonal invD * R := by simp [LR, Matrix.transpose_mul]
    have hmid : Matrix.diagonal invD * Matrix.diagonal (fun j ↦ (R j j) ^ 2) *
        Matrix.diagonal invD = 1 := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext j
      have hne : R j j ≠ 0 := ne_of_gt (hS.choleskyUpper_diag_pos j)
      dsimp only [invD]; field_simp [hne]
    calc S = Rᵀ * R := hS.transpose_choleskyUpper_mul_self.symm
      _ = Rᵀ * (Matrix.diagonal invD * Matrix.diagonal (fun j ↦ (R j j) ^ 2) *
            Matrix.diagonal invD) * R := by rw [hmid, Matrix.mul_one]
      _ = LR * Matrix.diagonal (fun j ↦ (R j j) ^ 2) * LRᵀ := by
            rw [hLR_T]; simp only [LR, Matrix.mul_assoc]
  have hd_eq : LDL.diagEntries hS = fun j ↦ (R j j) ^ 2 := (h1.unique h2).2
  exact ⟨hd_eq, fun k ↦ by rw [LDL.diag, Matrix.diagonal_apply_eq, hd_eq]⟩

private lemma ldl_diag_perm_gram_eq_norm_gramSchmidt_sq {n c : ℕ}
    {b : Fin c → EuclideanSpace ℝ (Fin n)} (τ : Equiv.Perm (Fin c))
    (hHT : ((τ.permMatrix ℝ)ᵀ * Matrix.gram ℝ b * τ.permMatrix ℝ).PosDef) (k : Fin c) :
    LDL.diag hHT k k = ‖InnerProductSpace.gramSchmidt ℝ (b ∘ ⇑τ⁻¹) k‖ ^ 2 := by
  have hBT_gram : (matrixOfCols b * τ.permMatrix ℝ)ᵀ * (matrixOfCols b * τ.permMatrix ℝ) =
      hHT.choleskyUpperᵀ * hHT.choleskyUpper := by
    rw [hHT.transpose_choleskyUpper_mul_self, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (matrixOfCols b)ᵀ, ← gram_matCol, matCol_matrixOfCols, Matrix.mul_assoc]
  have hchol_gs := (gramSchmidt_upperTriangular_pos_diag
    hHT.isUpperTriangular_choleskyUpper hHT.choleskyUpper_diag_pos k).1
  have hchol_norm :
      ‖gramSchmidtUnnormCol hHT.choleskyUpper k‖ ^ 2 = (hHT.choleskyUpper k k) ^ 2 := by
    rw [hchol_gs, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, sq_abs]
  have hmatCol_BT : matCol (matrixOfCols b * τ.permMatrix ℝ) = b ∘ ⇑τ⁻¹ := by
    ext j i
    rw [matCol_apply, Matrix.mul_apply, Fintype.sum_eq_single (τ⁻¹ j) fun m hm ↦ by
        rw [permMatrix_apply_eq, ite_eq_right_iff.mpr
          (fun h ↦ absurd (by rw [← h, perm_inv_apply_self]) hm), mul_zero],
      permMatrix_apply_eq, ite_eq_left_iff.mpr (fun h ↦ absurd (perm_apply_inv_self τ j) h),
      mul_one, matrixOfCols_apply, Function.comp_apply]
  rw [(ldl_diag_eq_sq_choleskyUpper hHT).2 k, ← hchol_norm,
    ← norm_gramSchmidtUnnormCol_eq_of_transpose_mul_self_eq hBT_gram k,
    gramSchmidtUnnormCol_def, hmatCol_BT]

/-- At every step `k : Fin c` of `Min-Pivot` on `H = Matrix.gram ℝ b`
(`hb : LinearIndependent ℝ b`), the selected Schur diagonal entry is strictly positive, equals
`‖InnerProductSpace.gramSchmidt ℝ (b ∘ ⇑τ⁻¹) k‖ ^ 2` (`τ = minPivotPerm H`), and equals
`LDL.diag hHT k k` for `T = τ.permMatrix ℝ = minPivotOrder H`. -/
theorem minPivotLoop_pivot_eq_gramSchmidt_and_ldl_diag {n c : ℕ}
    {b : Fin c → EuclideanSpace ℝ (Fin n)} (hb : LinearIndependent ℝ b) (k : Fin c) :
    let H := Matrix.gram ℝ b
    let τ := minPivotPerm H
    let hH : H.PosDef := Matrix.posDef_gram_iff_linearIndependent.mpr hb
    let hHT := posDef_transpose_permMatrix_mul_self hH τ
    let pivotVal := (minPivotLoop k.1 k.isLt.le ⟨Finset.univ, H, 0⟩).mat (τ⁻¹ k) (τ⁻¹ k)
    0 < pivotVal ∧ pivotVal = ‖InnerProductSpace.gramSchmidt ℝ (b ∘ ⇑τ⁻¹) k‖ ^ 2 ∧
      pivotVal = LDL.diag hHT k k := by
  dsimp only
  have hmem : (minPivotPerm (Matrix.gram ℝ b))⁻¹ k ∈
      (minPivotLoop k.1 k.isLt.le ⟨Finset.univ, Matrix.gram ℝ b, 0⟩).active := by
    rw [minPivotPerm_symm_apply]
    exact (chooseMinPivot_spec _ (minPivotLoop_active_nonempty (Matrix.gram ℝ b) k)).1
  have hpivot_gs : (minPivotLoop k.1 k.isLt.le ⟨Finset.univ, Matrix.gram ℝ b, 0⟩).mat
      ((minPivotPerm (Matrix.gram ℝ b))⁻¹ k) ((minPivotPerm (Matrix.gram ℝ b))⁻¹ k) =
      ‖InnerProductSpace.gramSchmidt ℝ (b ∘ ⇑(minPivotPerm (Matrix.gram ℝ b))⁻¹) k‖ ^ 2 := by
    rw [minPivotLoop_gram_mat b k.1 k.isLt.le, span_pivots_eq_span_Iio b k,
      Matrix.gram_apply, real_inner_self_eq_norm_sq, minPivotPerm_symm_apply]
    congr 1
    rw [gramSchmidt_eq_sub_starProjection_span_Iio (b ∘ ⇑(minPivotPerm (Matrix.gram ℝ b))⁻¹) k]
    simp only [Function.comp_apply, minPivotPerm_symm_apply]
  exact ⟨(minPivotLoop_invariants hb k.1 k.isLt.le).2.2.2.2.2 _ hmem, hpivot_gs,
    hpivot_gs.trans (ldl_diag_perm_gram_eq_norm_gramSchmidt_sq _ _ k).symm⟩

/-- For any positive-definite matrix `H : Matrix (Fin c) (Fin c) ℝ`, every Schur pivot selected by
`Min-Pivot` is strictly positive and equals `LDL.diag hHT k k` for
`T = (minPivotPerm H).permMatrix ℝ`. -/
theorem minPivotLoop_pivot_pos_and_eq_ldl_diag {c : ℕ} {H : Matrix (Fin c) (Fin c) ℝ}
    (hH : H.PosDef) (k : Fin c) :
    let τ := minPivotPerm H
    let hHT := posDef_transpose_permMatrix_mul_self hH τ
    let pivotVal := (minPivotLoop k.1 k.isLt.le ⟨Finset.univ, H, 0⟩).mat (τ⁻¹ k) (τ⁻¹ k)
    0 < pivotVal ∧ pivotVal = LDL.diag hHT k k := by
  have hgram : Matrix.gram ℝ (matCol hH.choleskyUpper) = H := by
    rw [gram_matCol, hH.transpose_choleskyUpper_mul_self]
  have hb : LinearIndependent ℝ (matCol hH.choleskyUpper) :=
    Matrix.posDef_gram_iff_linearIndependent.mp (by rwa [hgram])
  have hmain := minPivotLoop_pivot_eq_gramSchmidt_and_ldl_diag hb k
  have htrans : ∀ (M : Matrix (Fin c) (Fin c) ℝ) (_ : M = H) (hM : M.PosDef),
      (let p := (minPivotLoop k.1 k.isLt.le ⟨Finset.univ, M, 0⟩).mat
        ((minPivotPerm M)⁻¹ k) ((minPivotPerm M)⁻¹ k)
       0 < p ∧ p = LDL.diag (posDef_transpose_permMatrix_mul_self hM (minPivotPerm M)) k k) →
      let p := (minPivotLoop k.1 k.isLt.le ⟨Finset.univ, H, 0⟩).mat
        ((minPivotPerm H)⁻¹ k) ((minPivotPerm H)⁻¹ k)
      0 < p ∧ p = LDL.diag (posDef_transpose_permMatrix_mul_self hH (minPivotPerm H)) k k := by
    rintro M rfl _ h; exact h
  exact htrans _ hgram (Matrix.posDef_gram_iff_linearIndependent.mpr hb) ⟨hmain.1, hmain.2.2⟩

end MinPivotTheory

/-! ### Part 3: Concrete `3 × 3` Non-Vacuity & Strict Trace-Improvement Witness -/

section NonVacuityWitness

/-- Concrete `3 × 3` rational positive-definite Hessian `H = Bᵀ * B` with strictly monotone
diagonal `(4, 9, 11)` on which `babaiActOrderPerm H = 1` gives `(LDL.diag hHT_act).trace = 14`,
while `minPivotPerm H = Equiv.swap 1 2 ≠ babaiActOrderPerm H` gives
`(LDL.diag hHT_min).trace = 21 / 2 < 14`. -/
theorem minPivot_strict_trace_improvement_witness_fin_three :
    let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![2, 0, 3], ![0, 3, 1], ![0, 0, 1]]
    let H : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![4, 0, 6], ![0, 9, 3], ![6, 3, 11]]
    ∃ hH : H.PosDef,
      let hHT_min := posDef_transpose_permMatrix_mul_self hH (minPivotPerm H)
      let hHT_act := posDef_transpose_permMatrix_mul_self hH (babaiActOrderPerm H)
      H = Bᵀ * B ∧ StrictMono (fun j : Fin 3 ↦ H j j) ∧
        babaiActOrderPerm H = 1 ∧ minPivotPerm H = Equiv.swap 1 2 ∧
        minPivotPerm H ≠ babaiActOrderPerm H ∧
        (LDL.diag hHT_act).trace = 14 ∧ (LDL.diag hHT_min).trace = 21 / 2 ∧
        (LDL.diag hHT_min).trace < (LDL.diag hHT_act).trace := by
  intro B H
  have hHB : Bᵀ * B = H := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, H, Matrix.mul_apply, Fin.sum_univ_three] <;>
      norm_num
  have hB_upper : B.IsUpperTriangular := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [B]
  have hB_pos : ∀ j : Fin 3, 0 < B j j := fun j ↦ by fin_cases j <;> simp [B]
  have hH : H.PosDef := by
    have huT : IsUnit Bᵀ := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
      exact hB_upper.isUnit_of_diag_ne_zero fun j ↦ ne_of_gt (hB_pos j)
    simpa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, hHB] using
      (Matrix.IsUnit.posDef_star_right_conjugate_iff huT).mpr (Matrix.PosDef.one)
  refine ⟨hH, ?_⟩; dsimp only
  set hHT_min := posDef_transpose_permMatrix_mul_self hH (minPivotPerm H)
  set hHT_act := posDef_transpose_permMatrix_mul_self hH (babaiActOrderPerm H)
  have hstrict : StrictMono (fun j : Fin 3 ↦ H j j) := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [H] <;> norm_num
  have hact : babaiActOrderPerm H = 1 := by
    rw [babaiActOrderPerm_def, Tuple.sort_eq_refl_iff_monotone.mpr hstrict.monotone]; rfl
  have hp0 : minPivotAt H 0 = 0 := by
    rw [minPivotAt_def]; refine chooseMinPivot_eq_of_lt _ _ (by simp) fun i _ hi ↦ ?_
    fin_cases i <;> first | exact absurd rfl hi | (simp [H]; norm_num)
  have hst1 : minPivotLoop 1 (by decide) ⟨Finset.univ, H, 0⟩ =
      ⟨Finset.univ.erase 0, rankOneSchurUpdate H 0,
        Matrix.of fun a b ↦ if a = 0 ∧ b = 0 then 1 else 0⟩ := by
    rw [minPivotLoop_succ_eq_step, minPivotStep_def]; dsimp only
    have hp0' : chooseMinPivot (minPivotLoop 0 (by decide) ⟨Finset.univ, H, 0⟩).mat
        (minPivotLoop_active_nonempty H 0) = 0 := hp0
    rw [hp0']; simp
  have hp1 : minPivotAt H 1 = 2 := by
    rw [minPivotAt_def]
    have hmem2 : (2 : Fin 3) ∈
        (minPivotLoop (1 : Fin 3).1 (1 : Fin 3).isLt.le ⟨Finset.univ, H, 0⟩).active := by
      simp only [Fin.val_one, hst1]; decide
    refine chooseMinPivot_eq_of_lt _ _ hmem2 fun i hi hne ↦ ?_
    simp only [Fin.val_one, hst1] at hi ⊢
    fin_cases i
    · simp at hi
    · simp [H]; norm_num
    · exact absurd rfl hne
  have hp2 : minPivotAt H 2 = 1 := by
    have hinj := minPivotAt_injective H
    have h20 : minPivotAt H 2 ≠ 0 := fun h ↦ by have := hinj (h.trans hp0.symm); simp at this
    have h21 : minPivotAt H 2 ≠ 2 := fun h ↦ by have := hinj (h.trans hp1.symm); simp at this
    generalize minPivotAt H 2 = m at h20 h21
    fin_cases m <;> first | exact absurd rfl h20 | exact absurd rfl h21 | rfl
  have hminPerm : minPivotPerm H = Equiv.swap 1 2 := by
    apply inv_injective; refine Equiv.ext fun j ↦ ?_; fin_cases j
    · simp only [Fin.zero_eta, minPivotPerm_symm_apply, hp0]; decide
    · simp [hp1]
    · simp [hp2]
  have hne : minPivotPerm H ≠ babaiActOrderPerm H := fun h ↦ by
    have h1 := congr_arg (fun σ : Equiv.Perm (Fin 3) ↦ σ 1) (hminPerm.symm.trans (h.trans hact))
    simp at h1
  have hB_chol : B = hHT_act.choleskyUpper :=
    hHT_act.eq_choleskyUpper_of_isUpperTriangular hB_upper hB_pos (by
      rw [conjTranspose_eq_transpose_of_trivial, hHB, hact, Matrix.permMatrix_one,
        Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one])
  have htr_act : (LDL.diag hHT_act).trace = 14 := by
    rw [Matrix.trace, Fin.sum_univ_three]
    simp only [Matrix.diag_apply, (ldl_diag_eq_sq_choleskyUpper hHT_act).2, ← hB_chol]
    simp [B]; norm_num
  have hst2_mat : (minPivotLoop 2 (by decide) ⟨Finset.univ, H, 0⟩).mat =
      rankOneSchurUpdate (rankOneSchurUpdate H 0) 2 := by
    rw [minPivotLoop_succ_eq_step, minPivotStep_def]; dsimp only
    have hp1' : chooseMinPivot (minPivotLoop 1 (by decide) ⟨Finset.univ, H, 0⟩).mat
        (minPivotLoop_active_nonempty H 1) = 2 := hp1
    rw [hp1', hst1]
  have htr_min : (LDL.diag hHT_min).trace = 21 / 2 := by
    rw [Matrix.trace, Fin.sum_univ_three]; simp only [Matrix.diag_apply]
    change LDL.diag hHT_min 0 0 + LDL.diag hHT_min 1 1 + LDL.diag hHT_min 2 2 = 21 / 2
    rw [← (minPivotLoop_pivot_pos_and_eq_ldl_diag hH 0).2,
      ← (minPivotLoop_pivot_pos_and_eq_ldl_diag hH 1).2,
      ← (minPivotLoop_pivot_pos_and_eq_ldl_diag hH 2).2]
    simp only [minPivotPerm_symm_apply, hp0, hp1, hp2, Fin.val_zero, Fin.val_one, Fin.val_two,
      minPivotLoop_zero, hst1, hst2_mat]
    simp [H]; norm_num
  exact ⟨hHB.symm, hstrict, hact, hminPerm, hne, htr_act, htr_min, by linarith⟩

end NonVacuityWitness

end Papers.arxiv_2507_18553
