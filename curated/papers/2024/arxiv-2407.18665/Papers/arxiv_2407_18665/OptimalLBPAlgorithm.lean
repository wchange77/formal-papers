module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeinab Sedaghatjoo, Hossein Hosseinzadeh,
   Bahram Sadeghi Bigham, "Local Binary Pattern(LBP) Optimization for Feature Extraction",
   arXiv:2407.18665 (v1), https://arxiv.org/abs/2407.18665. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2407_18665.SVDOptimization
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Greedy SVD-Guided LBP Selection Algorithm and Residual Norm Analysis

This module formalizes Section 6 of Zeinab Sedaghatjoo, Hossein Hosseinzadeh, and Bahram Sadeghi
Bigham, *Local Binary Pattern(LBP) Optimization for Feature Extraction* (`arXiv:2407.18665v1`),
which extracts optimal sparse LBP basis vectors $\mathbf{h}_i = \mathbf{e}_{\mathrm{ind}_i}$ and
normalized spatial projection rows $\mathbf{t}_i^T$ via iterative SVD column deflation
(Algorithm 2), and evaluates the residual approximation error
$R = \|\bar{E}_{1,2} - (\bar{E}_{1,2} H) H^T\|_F$.

## Main declarations

* `Papers.arxiv_2407_18665.argmaxAbs`: index maximizing entrywise magnitude $|v_j|$.
* `Papers.arxiv_2407_18665.deflateColumn`: rank-one column deflation
  $M \leftarrow M - (M \mathbf{e}_j) \mathbf{e}_j^T$ zeroing column `j`.
* `Papers.arxiv_2407_18665.Alg2State`, `Papers.arxiv_2407_18665.alg2Step`,
  `Papers.arxiv_2407_18665.runAlg2`, `Papers.arxiv_2407_18665.alg2Indices`,
  `Papers.arxiv_2407_18665.alg2RightMatrix`, `Papers.arxiv_2407_18665.alg2LeftMatrix`:
  Algorithm 2 greedy selection of `m` optimal LBP bins and corresponding
  transformation matrices $H \in \mathbb{R}^{256 \times m}$ and $T \in \mathbb{R}^{m \times P}$.
* `Papers.arxiv_2407_18665.alg2_indices_nodup`,
  `Papers.arxiv_2407_18665.isOrthonormalCols_alg2RightMatrix`,
  `Papers.arxiv_2407_18665.alg2LeftMatrix_row_unit`: distinctness of selected LBP bins,
  orthonormality of columns of $H$, and unit Euclidean norm of active rows of $T$.
* `Papers.arxiv_2407_18665.residualMatrix`,
  `Papers.arxiv_2407_18665.residualFrobeniusError`,
  `Papers.arxiv_2407_18665.sq_frobeniusNorm_eq_add_sq_residual`,
  `Papers.arxiv_2407_18665.alg2_residualMatrix_eq_finalCurrentE`: residual error
  $R = \|\bar{E}_{1,2} - (\bar{E}_{1,2} H) H^T\|_F$, Pythagorean Frobenius norm decomposition
  $\|\bar{E}_{1,2}\|_F^2 = \|\bar{E}_{1,2} H\|_F^2 + R^2$, and exact identification of the
  residual matrix with the deflated state of Algorithm 2.
* `Papers.arxiv_2407_18665.witnessClassDiffMatrix`,
  `Papers.arxiv_2407_18665.witness_alg2_strict_residual_drop`: concrete non-vacuity witness on
  a two-class $3 \times 3$ image dataset.

## Source correspondence

Corresponds to `latex3.tex` (`arXiv:2407.18665v1`, Section 6
`\section{Optimal LBP values}\label{Sec6}`, lines 412–505):
- `Algorithm \ref{alg2}` (lines 416–433): `argmaxAbs`, `deflateColumn`, `Alg2State`, `alg2Step`,
  `runAlg2`, `alg2Indices`, `alg2RightMatrix`, `alg2LeftMatrix`.
- Residual norm formula (line 479): `residualMatrix`, `residualFrobeniusError`,
  `sq_frobeniusNorm_eq_add_sq_residual`, `residualFrobeniusError_le`,
  `alg2_residualMatrix_eq_finalCurrentE`.

## Formalization Notes

None. (In Algorithm 2 line 427, normalizing $\mathbf{t}_i = \mathbf{t}_i / \|\mathbf{t}_i\|$ is
guarded by `if dotProduct t_raw t_raw = 0 then 0 else ...` so that total division in Lean
produces `0` when all remaining columns are zero; whenever step `i` acts on a nonzero matrix,
the selected column is guaranteed nonzero and $\|\mathbf{t}_i\|_2 = 1$.)
-/

@[expose] public section

namespace Papers.arxiv_2407_18665

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Argmax Magnitude and Column Deflation -/

section Deflation

/-- Index in `Fin q` maximizing the absolute value `|v j|` of `v : Fin q → ℝ`
(Algorithm 2, line 424: `[max, ind] = max(abs(v_1))`). -/
noncomputable def argmaxAbs {q : ℕ} [NeZero q] (v : Fin q → ℝ) : Fin q :=
  Classical.choose
    (Finset.exists_max_image Finset.univ (fun j ↦ |v j|) Finset.univ_nonempty)

/-- Every entry `|v j|` is bounded above by `|v (argmaxAbs v)|`. -/
theorem abs_le_abs_argmaxAbs {q : ℕ} [NeZero q] (v : Fin q → ℝ) (j : Fin q) :
    |v j| ≤ |v (argmaxAbs v)| :=
  (Classical.choose_spec
    (Finset.exists_max_image Finset.univ (fun j ↦ |v j|) Finset.univ_nonempty)).2
    j (Finset.mem_univ j)

/-- If `v : Fin q → ℝ` is nonzero, then `0 < |v (argmaxAbs v)|`. -/
theorem abs_argmaxAbs_pos_of_ne_zero {q : ℕ} [NeZero q] {v : Fin q → ℝ} (hv : v ≠ 0) :
    0 < |v (argmaxAbs v)| := by
  have hex : ∃ j : Fin q, v j ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  obtain ⟨j, hj⟩ := hex
  exact lt_of_lt_of_le (abs_pos.mpr hj) (abs_le_abs_argmaxAbs v j)

/-- Rank-one column deflation `M ↦ M - (M e_j) e_jᵀ` (Algorithm 2, line 429:
`\bar{E}_{1,2} ← \bar{E}_{1,2} - (\bar{E}_{1,2} h_i) h_iᵀ`). -/
def deflateColumn {P q : ℕ} (M : Matrix (Fin P) (Fin q) ℝ) (j : Fin q) :
    Matrix (Fin P) (Fin q) ℝ :=
  M - Matrix.of fun p b ↦ (M *ᵥ (Pi.single j (1 : ℝ) : Fin q → ℝ)) p *
    (Pi.single j (1 : ℝ) : Fin q → ℝ) b

/-- Definitional expansion of `deflateColumn`. -/
theorem deflateColumn_def {P q : ℕ} (M : Matrix (Fin P) (Fin q) ℝ) (j : Fin q) :
    deflateColumn M j =
      M - Matrix.of fun p b ↦ (M *ᵥ (Pi.single j (1 : ℝ) : Fin q → ℝ)) p *
        (Pi.single j (1 : ℝ) : Fin q → ℝ) b := rfl

/-- Entrywise characterization of `deflateColumn M j`: column `j` is zeroed and all other
columns are unchanged. -/
theorem deflateColumn_apply {P q : ℕ} (M : Matrix (Fin P) (Fin q) ℝ) (j : Fin q)
    (p : Fin P) (b : Fin q) :
    deflateColumn M j p b = if b = j then 0 else M p b := by
  have hmul : (M *ᵥ (Pi.single j (1 : ℝ) : Fin q → ℝ)) p = M p j := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
    · simp only [Pi.single_eq_same, mul_one]
    · intro c _ hc
      simp only [Pi.single_eq_of_ne hc, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  simp only [deflateColumn, Matrix.sub_apply, Matrix.of_apply, hmul]
  by_cases hbj : b = j
  · subst hbj
    simp only [Pi.single_eq_same, mul_one, sub_self, ↓reduceIte]
  · simp only [Pi.single_eq_of_ne hbj, mul_zero, sub_zero, hbj, ↓reduceIte]

/-- Column `j` of `deflateColumn M j` is identically zero. -/
theorem deflateColumn_col_eq_zero {P q : ℕ} (M : Matrix (Fin P) (Fin q) ℝ) (j : Fin q)
    (p : Fin P) :
    deflateColumn M j p j = 0 := by
  simp only [deflateColumn_apply, ↓reduceIte]

/-- Columns `b ≠ j` of `deflateColumn M j` agree with `M`. -/
theorem deflateColumn_col_of_ne {P q : ℕ} (M : Matrix (Fin P) (Fin q) ℝ) {j b : Fin q}
    (hb : b ≠ j) (p : Fin P) :
    deflateColumn M j p b = M p b := by
  simp only [deflateColumn_apply, hb, ↓reduceIte]

/-- If column `j` of `M` is identically zero, then for any full SVD `D` of `M` and any singular
index `k` with `0 < D.s k`, the `j`-th coordinate of the `k`-th right singular vector vanishes. -/
theorem col_zero_imp_svdRight_eq_zero {P : ℕ} {D : Matrix.FullSVD P 256}
    {M : Matrix (Fin P) (Fin 256) ℝ} (hD : D.IsFullSVD M) {j : Fin 256}
    (hcol : ∀ p : Fin P, M p j = 0) {k : Fin (min P 256)} (hs : 0 < D.s k) :
    D.V j (Fin.castLE (min_le_right P 256) k) = 0 := by
  have htr := congrFun (hD.toOrderedThinSVD.1.transpose_mulVec_col_U k) j
  simp only [Matrix.FullSVD.toThin_U, Matrix.FullSVD.toThin_V, Matrix.FullSVD.toThin_s,
    Matrix.submatrix_apply, id_eq, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply] at htr
  have hlhs : ∑ p : Fin P, M p j * D.U p (Fin.castLE (min_le_left P 256) k) = 0 :=
    Finset.sum_eq_zero fun p _ ↦ by rw [hcol p, zero_mul]
  rw [hlhs] at htr
  exact (mul_eq_zero.mp htr.symm).resolve_left hs.ne'

/-- If `M : Matrix (Fin P) (Fin 256) ℝ` is nonzero and `hD : D.IsFullSVD M`, then the leading
singular value `D.s 0` is strictly positive. -/
theorem topSingularValue_pos_of_ne_zero {P : ℕ} [NeZero P] {D : Matrix.FullSVD P 256}
    {M : Matrix (Fin P) (Fin 256) ℝ} (hD : D.IsFullSVD M) (hM : M ≠ 0) :
    0 < D.s ⟨0, Nat.lt_min.2 ⟨NeZero.pos P, by decide⟩⟩ := by
  let k₀ : Fin (min P 256) := ⟨0, Nat.lt_min.2 ⟨NeZero.pos P, by decide⟩⟩
  by_contra hle
  push Not at hle
  have hs0 : D.s k₀ = 0 := le_antisymm hle (hD.2.2.1 k₀)
  have hall : ∀ k : Fin (min P 256), D.s k = 0 := fun k ↦
    le_antisymm ((hD.2.2.2.1 (Nat.zero_le k.1)).trans_eq hs0) (hD.2.2.1 k)
  have hsum := hD.toOrderedThinSVD.1.sum_sq_eq_sum_sq_entries
  simp only [Matrix.FullSVD.toThin_s, hall, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_const_zero] at hsum
  have hzero_entries : ∀ p : Fin P, ∀ b : Fin 256, M p b = 0 := by
    intro p b
    have hp : ∑ c : Fin 256, M p c ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
        Finset.sum_nonneg fun c _ ↦ sq_nonneg _).mp hsum.symm p (Finset.mem_univ p)
    have hpb : M p b ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun c _ ↦ sq_nonneg _).mp hp b (Finset.mem_univ b)
    exact sq_eq_zero_iff.mp hpb
  exact hM (Matrix.ext fun p b ↦ hzero_entries p b)

end Deflation

/-! ### 2. Algorithm 2: Iterative SVD-Guided LBP Selection -/

section Algorithm2

/-- State maintained across the `m` iterations of Algorithm 2:
the deflated class-difference matrix `currentE`, right transform `H`, left transform `T`, and
selected LBP bin indices `indices`. -/
structure Alg2State (P m : ℕ) where
  /-- Current deflated class-difference matrix $\bar{E}_{1,2}$. -/
  currentE : Matrix (Fin P) (Fin 256) ℝ
  /-- Accumulated right transformation matrix $H \in \mathbb{R}^{256 \times m}$. -/
  H : Matrix (Fin 256) (Fin m) ℝ
  /-- Accumulated left transformation matrix $T \in \mathbb{R}^{m \times P}$. -/
  T : Matrix (Fin m) (Fin P) ℝ
  /-- List of LBP bin indices selected so far. -/
  indices : List (Fin 256)

/-- Initial state of Algorithm 2 (`\label{alg2}`, line 420) for input matrix `E` and `m`
features. -/
def initAlg2State {P : ℕ} (E : Matrix (Fin P) (Fin 256) ℝ) (m : ℕ) : Alg2State P m :=
  ⟨E, 0, 0, []⟩

/-- One iteration `i : Fin m` of Algorithm 2 (`\label{alg2}`, lines 422–429):
1. Compute canonical full SVD of `st.currentE` and extract leading right singular vector `v₁`.
2. Pick `ind = argmaxAbs v₁` and set `h_i = Pi.single ind 1`.
3. Project `t_raw = st.currentE *ᵥ h_i` and normalize `t_i = t_raw / ‖t_raw‖₂` (or `0` if zero).
4. Write column `i` of `H` and row `i` of `T`, record `ind`, and deflate column `ind` of
   `st.currentE`. -/
noncomputable def alg2Step {P m : ℕ} (st : Alg2State P m) (i : Fin m) :
    Alg2State P m :=
  let D := Matrix.canonicalFullSVD st.currentE
  let v₁ := svdRightCol D 0
  let ind := argmaxAbs v₁
  let h_i : Fin 256 → ℝ := Pi.single ind (1 : ℝ)
  let t_raw : Fin P → ℝ := st.currentE *ᵥ h_i
  let normSq := dotProduct t_raw t_raw
  let t_i : Fin P → ℝ :=
    if normSq = 0 then 0 else (Real.sqrt normSq)⁻¹ • t_raw
  let H' : Matrix (Fin 256) (Fin m) ℝ :=
    Matrix.of fun b col ↦ if col = i then h_i b else st.H b col
  let T' : Matrix (Fin m) (Fin P) ℝ :=
    Matrix.of fun row p ↦ if row = i then t_i p else st.T row p
  ⟨deflateColumn st.currentE ind, H', T', st.indices ++ [ind]⟩

/-- Execute all `m` steps of Algorithm 2 on class-difference matrix `E`. -/
noncomputable def runAlg2 {P : ℕ} (E : Matrix (Fin P) (Fin 256) ℝ) (m : ℕ) :
    Alg2State P m :=
  (List.finRange m).foldl alg2Step (initAlg2State E m)

/-- The `i`-th LBP bin index selected by Algorithm 2 on input `E`. -/
noncomputable def alg2Index {P : ℕ} (E : Matrix (Fin P) (Fin 256) ℝ) (i : ℕ) :
    Fin 256 :=
  argmaxAbs (svdRightCol (Matrix.canonicalFullSVD (runAlg2 E i).currentE) 0)

/-- The $256 \times m$ right transformation matrix $H$ output by Algorithm 2. -/
noncomputable def alg2RightMatrix {P : ℕ} (E : Matrix (Fin P) (Fin 256) ℝ) (m : ℕ) :
    Matrix (Fin 256) (Fin m) ℝ :=
  (runAlg2 E m).H

/-- The $m \times P$ left transformation matrix $T$ output by Algorithm 2. -/
noncomputable def alg2LeftMatrix {P : ℕ} (E : Matrix (Fin P) (Fin 256) ℝ) (m : ℕ) :
    Matrix (Fin m) (Fin P) ℝ :=
  (runAlg2 E m).T

/-- Invariant of `alg2Step`: if every previously selected column `j ∈ st.indices` is zero in
`st.currentE`, then after `alg2Step st i`, every column `j ∈ (alg2Step st i).indices` is zero in
`(alg2Step st i).currentE`. -/
theorem alg2Step_preserves_zero_cols {P m : ℕ} (st : Alg2State P m) (i : Fin m)
    (hinv : ∀ j ∈ st.indices, ∀ p : Fin P, st.currentE p j = 0) :
    ∀ j ∈ (alg2Step st i).indices, ∀ p : Fin P, (alg2Step st i).currentE p j = 0 := by
  intro j hj p
  simp only [alg2Step, List.mem_append, List.mem_singleton] at hj ⊢
  rcases hj with hj | rfl
  · by_cases hjeq : j = argmaxAbs (svdRightCol (Matrix.canonicalFullSVD st.currentE) 0)
    · subst hjeq
      exact deflateColumn_col_eq_zero st.currentE _ p
    · rw [deflateColumn_col_of_ne st.currentE hjeq p]
      exact hinv j hj p
  · exact deflateColumn_col_eq_zero st.currentE _ p

/-- If `st.currentE ≠ 0` and every previously selected column `j ∈ st.indices` is zero in
`st.currentE`, then the newly selected index `ind` is not in `st.indices`. -/
theorem alg2Step_new_index_not_mem {P m : ℕ} [NeZero P] (st : Alg2State P m) (_i : Fin m)
    (hE : st.currentE ≠ 0)
    (hinv : ∀ j ∈ st.indices, ∀ p : Fin P, st.currentE p j = 0) :
    argmaxAbs (svdRightCol (Matrix.canonicalFullSVD st.currentE) 0) ∉ st.indices := by
  intro hmem
  set D := Matrix.canonicalFullSVD st.currentE
  have hD : D.IsFullSVD st.currentE := Matrix.isFullSVD_canonicalFullSVD st.currentE
  set ind := argmaxAbs (svdRightCol D 0)
  have hv_norm : dotProduct (svdRightCol D 0) (svdRightCol D 0) = 1 :=
    (abs_dotProduct_mulVec_topSingularVectors hD).2.1
  have hv_ne : svdRightCol D 0 ≠ 0 := by
    intro hzero
    rw [hzero, dotProduct_zero] at hv_norm
    exact zero_ne_one hv_norm
  have hpos : 0 < |svdRightCol D 0 ind| := abs_argmaxAbs_pos_of_ne_zero hv_ne
  let k₀ : Fin (min P 256) := ⟨0, Nat.lt_min.2 ⟨NeZero.pos P, by decide⟩⟩
  have hs_pos : 0 < D.s k₀ := topSingularValue_pos_of_ne_zero hD hE
  have hcast : Fin.castLE (min_le_right P 256) k₀ = (0 : Fin 256) := Fin.ext rfl
  have hv_zero : svdRightCol D 0 ind = 0 := by
    have h := col_zero_imp_svdRight_eq_zero hD (hinv ind hmem) hs_pos
    simpa only [svdRightCol_apply, hcast] using h
  rw [hv_zero, abs_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Folding `alg2Step` over any list `l : List (Fin m)` preserves the zero-column invariant and,
whenever `currentE` stays nonzero at every step, preserves `Nodup` of `indices`. -/
theorem foldl_alg2Step_invariant {P m : ℕ} [NeZero P] (l : List (Fin m)) (st : Alg2State P m)
    (hinv : ∀ j ∈ st.indices, ∀ p : Fin P, st.currentE p j = 0)
    (hnodup : st.indices.Nodup)
    (hnonzero : ∀ l₁ i l₂, l = l₁ ++ i :: l₂ → (l₁.foldl alg2Step st).currentE ≠ 0) :
    (∀ j ∈ (l.foldl alg2Step st).indices, ∀ p : Fin P, (l.foldl alg2Step st).currentE p j = 0) ∧
      (l.foldl alg2Step st).indices.Nodup := by
  induction l generalizing st with
  | nil => exact ⟨hinv, hnodup⟩
  | cons i tl ih =>
    have hE0 : st.currentE ≠ 0 := hnonzero [] i tl rfl
    have hnotmem := alg2Step_new_index_not_mem st i hE0 hinv
    have hinv' := alg2Step_preserves_zero_cols st i hinv
    have hnodup' : (alg2Step st i).indices.Nodup := by
      simp only [alg2Step, List.nodup_append, List.nodup_cons, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_self, List.mem_singleton, forall_eq, true_and]
      exact ⟨hnodup, fun j hj heq ↦ hnotmem (heq ▸ hj)⟩
    exact ih (alg2Step st i) hinv' hnodup' fun l₁ j l₂ hdecomp ↦
      hnonzero (i :: l₁) j l₂ (by simp [hdecomp])

/-- **Algorithm 2 distinctness theorem**: if the deflated matrix `(l₁.foldl alg2Step (initAlg2State
E m)).currentE` remains nonzero before every step of `List.finRange m`, then all `m` selected LBP
bin indices in `(runAlg2 E m).indices` are pairwise distinct (`Nodup`). -/
theorem alg2_indices_nodup {P : ℕ} [NeZero P] (E : Matrix (Fin P) (Fin 256) ℝ) (m : ℕ)
    (hnonzero : ∀ l₁ i l₂, List.finRange m = l₁ ++ i :: l₂ →
      (l₁.foldl alg2Step (initAlg2State E m)).currentE ≠ 0) :
    (runAlg2 E m).indices.Nodup :=
  (foldl_alg2Step_invariant (List.finRange m) (initAlg2State E m)
    (fun _ h ↦ by simp [initAlg2State] at h) List.nodup_nil hnonzero).2

/-- Helper characterization of column `j` of `(l.foldl alg2Step st).H` when `l.Nodup`:
if `j ∉ l`, column `j` equals `st.H _ j`; if `l = l₁ ++ j :: l₂`, column `j` is the standard
basis vector `Pi.single ind 1` selected at step `j`. -/
theorem foldl_alg2Step_H_col {P m : ℕ} (l : List (Fin m)) (hl : l.Nodup)
    (st : Alg2State P m) :
    (∀ j ∉ l, ∀ b : Fin 256, (l.foldl alg2Step st).H b j = st.H b j) ∧
      (∀ l₁ j l₂, l = l₁ ++ j :: l₂ →
        ∀ b : Fin 256, (l.foldl alg2Step st).H b j =
          (Pi.single (argmaxAbs (svdRightCol (Matrix.canonicalFullSVD
            (l₁.foldl alg2Step st).currentE) 0)) (1 : ℝ) : Fin 256 → ℝ) b) := by
  induction l generalizing st with
  | nil =>
    refine ⟨fun _ _ _ ↦ rfl, fun l₁ j l₂ h ↦ ?_⟩
    cases l₁ <;> simp at h
  | cons i tl ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨hi_not_mem, htl_nodup⟩ := hl
    obtain ⟨ih_not_mem, ih_mem⟩ := ih htl_nodup (alg2Step st i)
    refine ⟨?_, ?_⟩
    · intro j hj b
      simp only [List.mem_cons, not_or] at hj
      rw [List.foldl_cons, ih_not_mem j hj.2 b]
      simp only [alg2Step, Matrix.of_apply, hj.1, ↓reduceIte]
    · intro l₁ j l₂ hdecomp b
      cases l₁ with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hdecomp
        obtain ⟨rfl, rfl⟩ := hdecomp
        rw [List.foldl_cons, ih_not_mem i hi_not_mem b]
        simp only [alg2Step, Matrix.of_apply, ↓reduceIte, List.foldl_nil]
      | cons i' l₁' =>
        simp only [List.cons_append, List.cons.injEq] at hdecomp
        obtain ⟨rfl, rfl⟩ := hdecomp
        rw [List.foldl_cons]
        exact ih_mem l₁' j l₂ rfl b

/-- Each column `j : Fin m` of `H = alg2RightMatrix E m` is the standard basis vector
`Pi.single (ind j) 1` selected at step `j` of Algorithm 2. -/
theorem alg2RightMatrix_col {P : ℕ} (E : Matrix (Fin P) (Fin 256) ℝ) (m : ℕ)
    (j : Fin m) :
    ∃ ind : Fin 256,
      ∀ b : Fin 256, alg2RightMatrix E m b j = (Pi.single ind (1 : ℝ) : Fin 256 → ℝ) b := by
  obtain ⟨l₁, l₂, hdecomp⟩ := List.append_of_mem (List.mem_finRange j)
  refine ⟨argmaxAbs (svdRightCol (Matrix.canonicalFullSVD
    (l₁.foldl alg2Step (initAlg2State E m)).currentE) 0), fun b ↦ ?_⟩
  exact (foldl_alg2Step_H_col (List.finRange m) (List.nodup_finRange m)
    (initAlg2State E m)).2 l₁ j l₂ hdecomp b

/-- Helper tracking `st.indices` alongside `st.H`: when `l.Nodup`, the list of indices added
during `l.foldl alg2Step st` has length `l.length` and its `k`-th added index is the basis index
of column `l[k]` of `(l.foldl alg2Step st).H`. -/
theorem foldl_alg2Step_indices_eq {P m : ℕ} (l : List (Fin m)) (hl : l.Nodup)
    (st : Alg2State P m) :
    ∃ (added : List (Fin 256)) (hlen : added.length = l.length),
      (l.foldl alg2Step st).indices = st.indices ++ added ∧
      ∀ (k : ℕ) (hk : k < l.length) (b : Fin 256),
        (l.foldl alg2Step st).H b (l[k]'hk) =
          (Pi.single (added[k]'(hlen ▸ hk)) (1 : ℝ) : Fin 256 → ℝ) b := by
  induction l generalizing st with
  | nil =>
    exact ⟨[], rfl, by simp, fun k hk ↦ by simp at hk⟩
  | cons i tl ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨hi_not_mem, htl_nodup⟩ := hl
    obtain ⟨added_tl, hlen_tl, hidx_tl, hcol_tl⟩ := ih htl_nodup (alg2Step st i)
    let ind₀ := argmaxAbs (svdRightCol (Matrix.canonicalFullSVD st.currentE) 0)
    have hlen : (ind₀ :: added_tl).length = (i :: tl).length := by simp [hlen_tl]
    refine ⟨ind₀ :: added_tl, hlen, ?_, ?_⟩
    · rw [List.foldl_cons, hidx_tl]
      simp [alg2Step, ind₀, List.append_assoc]
    · intro k hk b
      cases k with
      | zero =>
        simp only [List.getElem_cons_zero, List.foldl_cons]
        rw [(foldl_alg2Step_H_col tl htl_nodup (alg2Step st i)).1 i hi_not_mem b]
        simp [alg2Step, ind₀]
      | succ k' =>
        simp only [List.getElem_cons_succ, List.foldl_cons]
        exact hcol_tl k' (by simpa using hk) b

/-- **Algorithm 2 column-orthonormality theorem**: whenever the deflated matrix stays nonzero
before every step of Algorithm 2, the output right transformation matrix
`H = alg2RightMatrix E m` has orthonormal columns (`H.IsOrthonormalCols`, i.e. `Hᵀ * H = 1`). -/
theorem isOrthonormalCols_alg2RightMatrix {P : ℕ} [NeZero P] (E : Matrix (Fin P) (Fin 256) ℝ)
    (m : ℕ)
    (hnonzero : ∀ l₁ i l₂, List.finRange m = l₁ ++ i :: l₂ →
      (l₁.foldl alg2Step (initAlg2State E m)).currentE ≠ 0) :
    (alg2RightMatrix E m).IsOrthonormalCols := by
  have hnodup_idx := alg2_indices_nodup E m hnonzero
  obtain ⟨added, hlen_eq, hidx_eq, hcol_eq⟩ :=
    foldl_alg2Step_indices_eq (List.finRange m) (List.nodup_finRange m) (initAlg2State E m)
  simp only [runAlg2, initAlg2State, List.nil_append] at hidx_eq hnodup_idx
  rw [hidx_eq] at hnodup_idx
  rw [Matrix.isOrthonormalCols_iff]
  ext j₁ j₂
  have hj₁ : (List.finRange m)[j₁.1]'(by simp) = j₁ := List.getElem_finRange _
  have hj₂ : (List.finRange m)[j₂.1]'(by simp) = j₂ := List.getElem_finRange _
  have hc₁ : ∀ b, alg2RightMatrix E m b j₁ =
      (Pi.single (added[j₁.1]'(hlen_eq ▸ by simp)) (1 : ℝ) : Fin 256 → ℝ) b := by
    intro b
    have h := hcol_eq j₁.1 (by simp) b
    rwa [hj₁] at h
  have hc₂ : ∀ b, alg2RightMatrix E m b j₂ =
      (Pi.single (added[j₂.1]'(hlen_eq ▸ by simp)) (1 : ℝ) : Fin 256 → ℝ) b := by
    intro b
    have h := hcol_eq j₂.1 (by simp) b
    rwa [hj₂] at h
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hc₁, hc₂, Matrix.one_apply]
  by_cases hj : j₁ = j₂
  · subst hj
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single (added[j₁.1]'(hlen_eq ▸ by simp))]
    · simp only [Pi.single_eq_same, mul_one]
    · intro b _ hb
      simp only [Pi.single_eq_of_ne hb, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · simp only [hj, ↓reduceIte]
    have hne_idx : added[j₁.1]'(hlen_eq ▸ by simp) ≠
        added[j₂.1]'(hlen_eq ▸ by simp) := by
      intro heq
      have hval := (List.Nodup.getElem_inj_iff hnodup_idx).mp heq
      exact hj (Fin.ext hval)
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hb : b = added[j₁.1]'(hlen_eq ▸ by simp)
    · subst hb
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne_idx, mul_zero]
    · simp only [Pi.single_eq_of_ne hb, zero_mul]

/-- Helper tracking row `j` of `(l.foldl alg2Step st).T` when `l.Nodup`. -/
theorem foldl_alg2Step_T_row {P m : ℕ} (l : List (Fin m)) (hl : l.Nodup)
    (st : Alg2State P m) :
    (∀ j ∉ l, ∀ p : Fin P, (l.foldl alg2Step st).T j p = st.T j p) ∧
      (∀ l₁ j l₂, l = l₁ ++ j :: l₂ →
        let st_j := l₁.foldl alg2Step st
        let ind := argmaxAbs (svdRightCol (Matrix.canonicalFullSVD st_j.currentE) 0)
        let t_raw := st_j.currentE *ᵥ Pi.single ind (1 : ℝ)
        let normSq := dotProduct t_raw t_raw
        ∀ p : Fin P, (l.foldl alg2Step st).T j p =
          if normSq = 0 then 0 else ((Real.sqrt normSq)⁻¹ • t_raw) p) := by
  induction l generalizing st with
  | nil =>
    refine ⟨fun _ _ _ ↦ rfl, fun l₁ j l₂ h ↦ ?_⟩
    cases l₁ <;> simp at h
  | cons i tl ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨hi_not_mem, htl_nodup⟩ := hl
    obtain ⟨ih_not_mem, ih_mem⟩ := ih htl_nodup (alg2Step st i)
    refine ⟨?_, ?_⟩
    · intro j hj p
      simp only [List.mem_cons, not_or] at hj
      rw [List.foldl_cons, ih_not_mem j hj.2 p]
      simp only [alg2Step, Matrix.of_apply, hj.1, ↓reduceIte]
    · intro l₁ j l₂ hdecomp
      dsimp only
      intro p
      cases l₁ with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hdecomp
        obtain ⟨rfl, rfl⟩ := hdecomp
        rw [List.foldl_cons, ih_not_mem i hi_not_mem p]
        simp only [alg2Step, Matrix.of_apply, ↓reduceIte, List.foldl_nil]
        exact apply_ite (fun f : Fin P → ℝ ↦ f p) _ _ _
      | cons i' l₁' =>
        simp only [List.cons_append, List.cons.injEq] at hdecomp
        obtain ⟨rfl, rfl⟩ := hdecomp
        rw [List.foldl_cons]
        exact ih_mem l₁' j l₂ rfl p

/-- **Algorithm 2 left-row normalization theorem**: for any step `j : Fin m` whose selected column
`t_raw` is nonzero, the `j`-th row of `T = alg2LeftMatrix E m` is a unit vector in `ℝ^P`
(`dotProduct (T j) (T j) = 1`). -/
theorem alg2LeftMatrix_row_unit {P : ℕ} (E : Matrix (Fin P) (Fin 256) ℝ) (m : ℕ)
    (j : Fin m) :
    let l₁ := (List.finRange m).take j.1
    let st_j := l₁.foldl alg2Step (initAlg2State E m)
    let ind := argmaxAbs (svdRightCol (Matrix.canonicalFullSVD st_j.currentE) 0)
    let t_raw := st_j.currentE *ᵥ Pi.single ind 1
    t_raw ≠ 0 → dotProduct (alg2LeftMatrix E m j) (alg2LeftMatrix E m j) = 1 := by
  dsimp only
  intro hraw
  have hdecomp : List.finRange m =
      (List.finRange m).take j.1 ++ j :: (List.finRange m).drop (j.1 + 1) := by
    have h := (List.take_append_drop j.1 (List.finRange m)).symm
    have hdrop : (List.finRange m).drop j.1 = j :: (List.finRange m).drop (j.1 + 1) := by
      rw [List.drop_eq_getElem_cons (by simp)]
      simp
    rwa [hdrop] at h
  have hrow := (foldl_alg2Step_T_row (List.finRange m) (List.nodup_finRange m)
    (initAlg2State E m)).2 ((List.finRange m).take j.1) j
    ((List.finRange m).drop (j.1 + 1)) hdecomp
  dsimp only at hrow
  set st_j := ((List.finRange m).take j.1).foldl alg2Step (initAlg2State E m)
  set ind := argmaxAbs (svdRightCol (Matrix.canonicalFullSVD st_j.currentE) 0)
  set t_raw := st_j.currentE *ᵥ Pi.single ind (1 : ℝ)
  have hnorm_pos : 0 < dotProduct t_raw t_raw := by
    have hnonneg : 0 ≤ dotProduct t_raw t_raw :=
      Finset.sum_nonneg fun p _ ↦ mul_self_nonneg (t_raw p)
    refine lt_of_le_of_ne hnonneg fun heq ↦ hraw (funext fun p ↦ ?_)
    have hp : t_raw p * t_raw p = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ mul_self_nonneg (t_raw r)).mp
        heq.symm p (Finset.mem_univ p)
    exact mul_self_eq_zero.mp hp
  have hnorm_ne : dotProduct t_raw t_raw ≠ 0 := hnorm_pos.ne'
  have hrow_eq : alg2LeftMatrix E m j = (Real.sqrt (dotProduct t_raw t_raw))⁻¹ • t_raw := by
    ext p
    rw [alg2LeftMatrix, runAlg2, hrow p, ite_eq_right_iff.mpr fun h ↦ absurd h hnorm_ne]
  rw [hrow_eq, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  calc
    (Real.sqrt (dotProduct t_raw t_raw))⁻¹ * (Real.sqrt (dotProduct t_raw t_raw))⁻¹ *
        dotProduct t_raw t_raw
        = (Real.sqrt (dotProduct t_raw t_raw) * Real.sqrt (dotProduct t_raw t_raw))⁻¹ *
            dotProduct t_raw t_raw := by rw [mul_inv]
    _ = (dotProduct t_raw t_raw)⁻¹ * dotProduct t_raw t_raw := by
          rw [Real.mul_self_sqrt hnorm_pos.le]
    _ = 1 := inv_mul_cancel₀ hnorm_ne

end Algorithm2

/-! ### 3. Residual Approximation Matrix and Pythagorean Frobenius Error Bound -/

section ResidualError

/-- Residual approximation matrix `E - (E * H) * Hᵀ` after projecting `E` onto the column space
of `H` (Section 6, line 479: $R = \|\bar{E}_{1,2} - (\bar{E}_{1,2} H) H^T\|$). -/
def residualMatrix {P m : ℕ} (E : Matrix (Fin P) (Fin 256) ℝ) (H : Matrix (Fin 256) (Fin m) ℝ) :
    Matrix (Fin P) (Fin 256) ℝ :=
  E - (E * H) * Hᵀ

/-- Definitional expansion of `residualMatrix`. -/
theorem residualMatrix_def {P m : ℕ} (E : Matrix (Fin P) (Fin 256) ℝ)
    (H : Matrix (Fin 256) (Fin m) ℝ) :
    residualMatrix E H = E - (E * H) * Hᵀ := rfl

/-- Frobenius norm `‖E - (E * H) * Hᵀ‖_F` of the residual approximation matrix
(Section 6, line 479). -/
noncomputable def residualFrobeniusError {P m : ℕ} (E : Matrix (Fin P) (Fin 256) ℝ)
    (H : Matrix (Fin 256) (Fin m) ℝ) : ℝ :=
  ‖residualMatrix E H‖

/-- Definitional expansion of `residualFrobeniusError`. -/
theorem residualFrobeniusError_def {P m : ℕ} (E : Matrix (Fin P) (Fin 256) ℝ)
    (H : Matrix (Fin 256) (Fin m) ℝ) :
    residualFrobeniusError E H = ‖residualMatrix E H‖ := rfl

/-- Squared Frobenius norm of a real matrix equals the sum of squares of all its entries. -/
theorem frobenius_norm_sq_eq_sum_sq {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin p, ∑ j : Fin q, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Right-multiplying by `Hᵀ` when `H` has orthonormal columns (`Hᵀ * H = 1`) preserves the
squared Frobenius norm: `‖(E * H) * Hᵀ‖_F^2 = ‖E * H‖_F^2`. -/
theorem frobenius_norm_sq_mul_transpose_of_isOrthonormalCols {P m : ℕ}
    (E : Matrix (Fin P) (Fin 256) ℝ) {H : Matrix (Fin 256) (Fin m) ℝ}
    (hH : H.IsOrthonormalCols) :
    ‖(E * H) * Hᵀ‖ ^ 2 = ‖E * H‖ ^ 2 := by
  have hHH : Hᵀ * H = 1 := Matrix.isOrthonormalCols_iff.mp hH
  rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sq]
  calc
    ∑ b : Fin 256, (∑ i₁ : Fin m, (E * H) p i₁ * H b i₁) *
        (∑ i₂ : Fin m, (E * H) p i₂ * H b i₂)
        = ∑ b : Fin 256, ∑ i₁ : Fin m, ∑ i₂ : Fin m,
            (Hᵀ i₁ b * H b i₂) * ((E * H) p i₁ * (E * H) p i₂) := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
          simp only [Matrix.transpose_apply]
          ring
    _ = ∑ i₁ : Fin m, ∑ i₂ : Fin m,
          (∑ b : Fin 256, Hᵀ i₁ b * H b i₂) * ((E * H) p i₁ * (E * H) p i₂) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
          rw [Finset.sum_mul]
    _ = ∑ i₁ : Fin m, ∑ i₂ : Fin m,
          (1 : Matrix (Fin m) (Fin m) ℝ) i₁ i₂ * ((E * H) p i₁ * (E * H) p i₂) := by
          refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
          have hentry := congrFun (congrFun hHH i₁) i₂
          rw [Matrix.mul_apply] at hentry
          rw [hentry]
    _ = ∑ i₁ : Fin m, (E * H) p i₁ * (E * H) p i₁ := by
          refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
          simp [Matrix.one_apply]

/-- Orthogonality of the residual `E - (E * H) * Hᵀ` and the orthogonal projection `(E * H) * Hᵀ`
under the Frobenius inner product when `H.IsOrthonormalCols`. -/
theorem frobenius_inner_residual_proj_eq_zero {P m : ℕ}
    (E : Matrix (Fin P) (Fin 256) ℝ) {H : Matrix (Fin 256) (Fin m) ℝ}
    (hH : H.IsOrthonormalCols) :
    ⟪residualMatrix E H, (E * H) * Hᵀ⟫_ℝ = 0 := by
  have hHH : Hᵀ * H = 1 := Matrix.isOrthonormalCols_iff.mp hH
  have hright : ((E * H) * Hᵀ) * H = E * H := by
    rw [Matrix.mul_assoc, hHH, Matrix.mul_one]
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  have hterm : ∀ (A : Matrix (Fin P) (Fin 256) ℝ),
      ∑ p : Fin P, ∑ b : Fin 256, A p b * ((E * H) * Hᵀ) p b =
        ∑ p : Fin P, ∑ i : Fin m, (A * H) p i * (E * H) p i := by
    intro A
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    calc
      ∑ b : Fin 256, A p b * ∑ i : Fin m, (E * H) p i * H b i
          = ∑ b : Fin 256, ∑ i : Fin m, (A p b * H b i) * (E * H) p i := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
      _ = ∑ i : Fin m, (∑ b : Fin 256, A p b * H b i) * (E * H) p i := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_mul]
  rw [hterm]
  refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
  have hsub : (residualMatrix E H * H) p i = 0 := by
    rw [residualMatrix_def, Matrix.sub_mul, hright, sub_self, Matrix.zero_apply]
  rw [hsub, zero_mul]

/-- **Pythagorean Frobenius norm identity for the residual error**: whenever `H` has orthonormal
columns (`H.IsOrthonormalCols`),
`‖E‖_F^2 = ‖E * H‖_F^2 + (residualFrobeniusError E H)^2`. -/
theorem sq_frobeniusNorm_eq_add_sq_residual {P m : ℕ}
    (E : Matrix (Fin P) (Fin 256) ℝ) {H : Matrix (Fin 256) (Fin m) ℝ}
    (hH : H.IsOrthonormalCols) :
    ‖E‖ ^ 2 = ‖E * H‖ ^ 2 + (residualFrobeniusError E H) ^ 2 := by
  have hdecomp : E = residualMatrix E H + (E * H) * Hᵀ := by
    rw [residualMatrix_def, sub_add_cancel]
  have horth := frobenius_inner_residual_proj_eq_zero E hH
  calc
    ‖E‖ ^ 2 = ‖residualMatrix E H + (E * H) * Hᵀ‖ ^ 2 := by rw [← hdecomp]
    _ = ‖residualMatrix E H‖ ^ 2 + 2 * ⟪residualMatrix E H, (E * H) * Hᵀ⟫_ℝ +
          ‖(E * H) * Hᵀ‖ ^ 2 := norm_add_sq_real _ _
    _ = ‖E * H‖ ^ 2 + (residualFrobeniusError E H) ^ 2 := by
          rw [horth, mul_zero, add_zero,
            frobenius_norm_sq_mul_transpose_of_isOrthonormalCols E hH,
            residualFrobeniusError_def]
          ring

/-- **Residual Frobenius error bound**: for any matrix `H` with orthonormal columns,
`residualFrobeniusError E H ≤ ‖E‖`. -/
theorem residualFrobeniusError_le {P m : ℕ}
    (E : Matrix (Fin P) (Fin 256) ℝ) {H : Matrix (Fin 256) (Fin m) ℝ}
    (hH : H.IsOrthonormalCols) :
    residualFrobeniusError E H ≤ ‖E‖ := by
  have hsq := sq_frobeniusNorm_eq_add_sq_residual E hH
  have hnonneg : 0 ≤ ‖E * H‖ ^ 2 := sq_nonneg _
  have hle : (residualFrobeniusError E H) ^ 2 ≤ ‖E‖ ^ 2 := by linarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle

/-- Helper relating `deflateColumn M ind` to `residualMatrix`: deflating column `ind` zeroes out
every selected column while leaving unselected columns equal to `st.currentE`. -/
theorem foldl_alg2Step_currentE_apply {P m : ℕ} (l : List (Fin m))
    (st : Alg2State P m) (hinv : ∀ j ∈ st.indices, ∀ p : Fin P, st.currentE p j = 0)
    (p : Fin P) (b : Fin 256) :
    (l.foldl alg2Step st).currentE p b =
      if b ∈ (l.foldl alg2Step st).indices then 0 else st.currentE p b := by
  induction l generalizing st with
  | nil =>
    by_cases hb : b ∈ st.indices
    · rw [List.foldl_nil, ite_eq_left_iff.mpr fun h ↦ absurd hb h, hinv b hb p]
    · rw [List.foldl_nil, ite_eq_right_iff.mpr fun h ↦ absurd h hb]
  | cons i tl ih =>
    have hsub : ∀ (l' : List (Fin m)) (st' : Alg2State P m),
        st'.indices ⊆ (l'.foldl alg2Step st').indices := by
      intro l'
      induction l' with
      | nil => intro _ _ hx; exact hx
      | cons x xs ih' =>
        intro st' y hy
        rw [List.foldl_cons]
        exact ih' (alg2Step st' x) (List.subset_append_left st'.indices _ hy)
    have hinv' := alg2Step_preserves_zero_cols st i hinv
    rw [List.foldl_cons, ih (alg2Step st i) hinv']
    have hcur : (alg2Step st i).currentE p b =
        if b = argmaxAbs (svdRightCol (Matrix.canonicalFullSVD st.currentE) 0) then 0
        else st.currentE p b :=
      deflateColumn_apply st.currentE _ p b
    rw [hcur]
    by_cases hbind : b = argmaxAbs (svdRightCol (Matrix.canonicalFullSVD st.currentE) 0)
    · have hb_step : b ∈ (alg2Step st i).indices := by simp [alg2Step, hbind]
      have hb_all : b ∈ (tl.foldl alg2Step (alg2Step st i)).indices :=
        hsub tl (alg2Step st i) hb_step
      simp only [hb_all, ↓reduceIte]
    · by_cases hb_all : b ∈ (tl.foldl alg2Step (alg2Step st i)).indices
      · simp only [hb_all, ↓reduceIte]
      · simp only [hb_all, hbind, ↓reduceIte]

/-- **Exact identification of the Algorithm 2 residual matrix**: when the `m` selected LBP
indices are distinct (`Nodup`), `residualMatrix E (alg2RightMatrix E m)` equals the final
deflated matrix `(runAlg2 E m).currentE`. -/
theorem alg2_residualMatrix_eq_finalCurrentE {P : ℕ} [NeZero P]
    (E : Matrix (Fin P) (Fin 256) ℝ) (m : ℕ)
    (hnonzero : ∀ l₁ i l₂, List.finRange m = l₁ ++ i :: l₂ →
      (l₁.foldl alg2Step (initAlg2State E m)).currentE ≠ 0) :
    residualMatrix E (alg2RightMatrix E m) = (runAlg2 E m).currentE := by
  have hnodup_idx := alg2_indices_nodup E m hnonzero
  obtain ⟨added, hlen_eq, hidx_eq, hcol_eq⟩ :=
    foldl_alg2Step_indices_eq (List.finRange m) (List.nodup_finRange m) (initAlg2State E m)
  simp only [runAlg2, initAlg2State, List.nil_append] at hidx_eq hnodup_idx
  rw [hidx_eq] at hnodup_idx
  ext p b
  rw [residualMatrix_def, Matrix.sub_apply, runAlg2, foldl_alg2Step_currentE_apply _ _
    (fun _ h ↦ by simp [initAlg2State] at h)]
  simp only [initAlg2State, hidx_eq]
  have hproj : ((E * alg2RightMatrix E m) * (alg2RightMatrix E m)ᵀ) p b =
      if b ∈ added then E p b else 0 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    have hterm : ∀ j : Fin m,
        (∑ c : Fin 256, E p c * alg2RightMatrix E m c j) * alg2RightMatrix E m b j =
          if b = added[j.1]'(hlen_eq ▸ by simp) then E p b else 0 := by
      intro j
      have hj : (List.finRange m)[j.1]'(by simp) = j := List.getElem_finRange _
      have hcj : ∀ c, alg2RightMatrix E m c j =
          (Pi.single (added[j.1]'(hlen_eq ▸ by simp)) (1 : ℝ) : Fin 256 → ℝ) c := by
        intro c
        have h := hcol_eq j.1 (by simp) c
        rwa [hj] at h
      simp only [hcj]
      rw [Finset.sum_eq_single (added[j.1]'(hlen_eq ▸ by simp))]
      · simp only [Pi.single_eq_same, mul_one]
        by_cases hbj : b = added[j.1]'(hlen_eq ▸ by simp)
        · subst hbj
          simp only [Pi.single_eq_same, mul_one, ↓reduceIte]
        · simp only [Pi.single_eq_of_ne hbj, mul_zero, hbj, ↓reduceIte]
      · intro c _ hc
        simp only [Pi.single_eq_of_ne hc, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    simp_rw [hterm]
    by_cases hb : b ∈ added
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hb h]
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hb
      have hk_m : k < m := by
        have hlen_fr : (List.finRange m).length = m := List.length_finRange
        omega
      rw [Finset.sum_eq_single (⟨k, hk_m⟩ : Fin m)]
      · simp [hget]
      · intro j _ hj
        have hne_val : j.1 ≠ k := fun hv ↦ hj (Fin.ext hv)
        have hne_elem : added[j.1]'(hlen_eq ▸ by simp) ≠ b := by
          rw [← hget]
          intro heq
          exact hne_val ((List.Nodup.getElem_inj_iff hnodup_idx).mp heq)
        simp [hne_elem.symm]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : b ≠ added[j.1]'(hlen_eq ▸ by simp) :=
        fun heq ↦ hb (heq ▸ List.getElem_mem _)
      simp [hne]
  rw [hproj]
  split_ifs <;> ring

end ResidualError

/-! ### 4. Non-Vacuity Witness on a Concrete Two-Class Image Dataset -/

section NonVacuityWitness

/-- Synthetic $3 \times 3$ dark-center / bright-surround patch (`0` at center `(1, 1)`, `1` on the
$8$ surrounding pixels), whose center LBP code is `255`. -/
def darkCenterPatch : Matrix (Fin 3) (Fin 3) ℕ :=
  Matrix.of fun r c ↦ if r = 1 ∧ c = 1 then 0 else 1

/-- Synthetic $3 \times 3$ bright-center / dark-surround patch (`1` at center `(1, 1)`, `0` on the
$8$ surrounding pixels), whose center LBP code is `0`. -/
def brightCenterPatch : Matrix (Fin 3) (Fin 3) ℕ :=
  Matrix.of fun r c ↦ if r = 1 ∧ c = 1 then 1 else 0

/-- The center pixel `(1, 1)` of `darkCenterPatch` has LBP code `255`. -/
theorem lbpPatch3x3_darkCenter_center :
    lbpPatch3x3 darkCenterPatch = ⟨255, by decide⟩ := by
  decide

/-- The center pixel `(1, 1)` of `brightCenterPatch` has LBP code `0`. -/
theorem lbpPatch3x3_brightCenter_center :
    lbpPatch3x3 brightCenterPatch = ⟨0, by decide⟩ := by
  decide

/-- Class-difference matrix $\bar{E}_{1,2} = \bar{E}_2 - \bar{E}_1$ for the two-class $3 \times 3$
image dataset (`Class 1` = dark-center patch, `Class 2` = bright-center patch), flattened to
$9 \times 256$. -/
noncomputable def witnessClassDiffMatrix : Matrix (Fin 9) (Fin 256) ℝ :=
  classDiffMatrix
    (meanLBPMatrix (P := 9)
      (fun _ : Fin 1 ↦ lbpMatrix fun _ : Fin 9 ↦ lbpPatch3x3 darkCenterPatch))
    (meanLBPMatrix (P := 9)
      (fun _ : Fin 1 ↦ lbpMatrix fun _ : Fin 9 ↦ lbpPatch3x3 brightCenterPatch))

/-- Entry `(0, 0)` of `witnessClassDiffMatrix` equals `1`, establishing that
`witnessClassDiffMatrix ≠ 0`. -/
theorem witnessClassDiffMatrix_ne_zero : witnessClassDiffMatrix ≠ 0 := by
  intro hzero
  have hentry := congrFun (congrFun hzero 0) 0
  simp only [witnessClassDiffMatrix, classDiffMatrix_def, meanLBPMatrix_def, Matrix.sub_apply,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Nat.cast_one, inv_one, one_smul, lbpMatrix_apply, lbpPatch3x3_brightCenter_center,
    lbpPatch3x3_darkCenter_center, Matrix.zero_apply] at hentry
  have h00 : (⟨0, by decide⟩ : Fin 256) = (0 : Fin 256) := rfl
  have hne : (⟨255, by decide⟩ : Fin 256) ≠ (0 : Fin 256) := by decide
  rw [ite_eq_left_iff.mpr fun h ↦ absurd h00 h,
    ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hentry
  norm_num at hentry

/-- **Non-vacuity & strict error-reduction witness**: on the two-class $3 \times 3$ image dataset
`witnessClassDiffMatrix`, Algorithm 2 with `m = 1` selects a valid LBP bin and produces an
orthonormal right transform `H = alg2RightMatrix witnessClassDiffMatrix 1` (`H.IsOrthonormalCols`)
whose residual Frobenius error is strictly smaller than `‖witnessClassDiffMatrix‖`. -/
theorem witness_alg2_strict_residual_drop :
    let H := alg2RightMatrix witnessClassDiffMatrix 1
    H.IsOrthonormalCols ∧
      residualFrobeniusError witnessClassDiffMatrix H < ‖witnessClassDiffMatrix‖ := by
  dsimp only
  have hnonzero : ∀ l₁ i l₂, List.finRange 1 = l₁ ++ i :: l₂ →
      (l₁.foldl alg2Step (initAlg2State witnessClassDiffMatrix 1)).currentE ≠ 0 := by
    intro l₁ i l₂ hdecomp
    have hfr : List.finRange 1 = [0] := rfl
    rw [hfr] at hdecomp
    cases l₁ with
    | nil => exact witnessClassDiffMatrix_ne_zero
    | cons a l₁' =>
      simp only [List.cons_append, List.cons.injEq] at hdecomp
      cases l₁' <;> simp at hdecomp
  have hH : (alg2RightMatrix witnessClassDiffMatrix 1).IsOrthonormalCols :=
    isOrthonormalCols_alg2RightMatrix witnessClassDiffMatrix 1 hnonzero
  refine ⟨hH, ?_⟩
  have hsq := sq_frobeniusNorm_eq_add_sq_residual witnessClassDiffMatrix hH
  have hEH_ne : witnessClassDiffMatrix * alg2RightMatrix witnessClassDiffMatrix 1 ≠ 0 := by
    intro hEH_zero
    have hres_eq := alg2_residualMatrix_eq_finalCurrentE witnessClassDiffMatrix 1 hnonzero
    have hres_eq2 : residualMatrix witnessClassDiffMatrix
        (alg2RightMatrix witnessClassDiffMatrix 1) = witnessClassDiffMatrix := by
      rw [residualMatrix_def, hEH_zero, Matrix.zero_mul, sub_zero]
    have hcur_eq : (runAlg2 witnessClassDiffMatrix 1).currentE = witnessClassDiffMatrix :=
      hres_eq.symm.trans hres_eq2
    set D := Matrix.canonicalFullSVD witnessClassDiffMatrix
    have hD : D.IsFullSVD witnessClassDiffMatrix :=
      Matrix.isFullSVD_canonicalFullSVD witnessClassDiffMatrix
    set ind := argmaxAbs (svdRightCol D 0)
    have hcol_zero : ∀ p : Fin 9, (runAlg2 witnessClassDiffMatrix 1).currentE p ind = 0 := by
      intro p
      simp only [runAlg2, List.finRange_succ, List.finRange_zero, List.map_nil, List.foldl_cons,
        List.foldl_nil, initAlg2State, alg2Step]
      exact deflateColumn_col_eq_zero witnessClassDiffMatrix ind p
    rw [hcur_eq] at hcol_zero
    have hv_norm : dotProduct (svdRightCol D 0) (svdRightCol D 0) = 1 :=
      (abs_dotProduct_mulVec_topSingularVectors hD).2.1
    have hv_ne : svdRightCol D 0 ≠ 0 := by
      intro hzero
      rw [hzero, dotProduct_zero] at hv_norm
      exact zero_ne_one hv_norm
    have hpos : 0 < |svdRightCol D 0 ind| := abs_argmaxAbs_pos_of_ne_zero hv_ne
    let k₀ : Fin (min 9 256) := ⟨0, by decide⟩
    have hs_pos : 0 < D.s k₀ :=
      topSingularValue_pos_of_ne_zero hD witnessClassDiffMatrix_ne_zero
    have hcast : Fin.castLE (min_le_right 9 256) k₀ = (0 : Fin 256) := Fin.ext rfl
    have hv_zero : svdRightCol D 0 ind = 0 := by
      have h := col_zero_imp_svdRight_eq_zero hD hcol_zero hs_pos
      simpa only [svdRightCol_apply, hcast] using h
    rw [hv_zero, abs_zero] at hpos
    exact lt_irrefl 0 hpos
  have hEH_sq_pos :
      0 < ‖witnessClassDiffMatrix * alg2RightMatrix witnessClassDiffMatrix 1‖ ^ 2 := by
    rw [sq_pos_iff]
    exact norm_ne_zero_iff.mpr hEH_ne
  have hlt_sq :
      (residualFrobeniusError witnessClassDiffMatrix
        (alg2RightMatrix witnessClassDiffMatrix 1)) ^ 2 < ‖witnessClassDiffMatrix‖ ^ 2 := by
    linarith
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hlt_sq

end NonVacuityWitness

end Papers.arxiv_2407_18665
