module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Budzinskiy, Marian Gloser,
   Tolunay Yilmaz, Ying Hong Tham, Yuanyi Lin, Wenyi Fang, Fan Wu, Philipp Petersen,
   "LampAttention: Look-Ahead Mixed-Precision FlashAttention for Dedicated Accelerators",
   arXiv:2609.39361 (v1), https://arxiv.org/abs/2609.39361. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Papers.arxiv_2609_39361.InputRounding

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Propagation of Mixed-Precision Rounding Errors (Proposition 1 and Appendix A)

This module formalizes Subsection 2.3 and Appendix A of Budzinskiy et al., *LampAttention:
Look-Ahead Mixed-Precision FlashAttention for Dedicated Accelerators* (`arXiv:2609.39361v1`), in
standard Lean axioms:

1. **Precision-routing mask factorization (`propErrorMask`, `wHat_eq_diag_mask_mul`,
   `wHat_from_precisions_eq_diag_mask_mul`)**: Equation `\eqref{eq:h_via_g}` expressing the
   relative error vector $\hat{\mathbf{w}} = \mathrm{diag}(\mathbf{h})\,\hat{\mathbf{w}}$ via the
   binary mask $\mathbf{h} \in \{0, 1\}^{n+m}$, both abstractly and directly from the two-tier
   precision assignment $\Omega \subseteq \{1, \dots, m\}$ ($\epsilon = 0, u_{\hat{\alpha}} = 0$).
2. **Matrix identity and Appendix A counterexample (`appendix_matrix_entry_eq`,
   `appendix_row_abs_sum_eq`, `erratum_appendix_row_sum_counterexample`)**: exact identity
   $\mathbf{J}_\eta(\mathbf{z})\,\mathrm{diag}(\mathbf{z})\,\mathrm{diag}(\mathbf{h}) =
   (\mathbf{I} - \boldsymbol{\eta}\mathbf{1}^\top)\,\mathrm{diag}(\boldsymbol{\eta})\,
   \mathrm{diag}(\mathbf{h})$, exact evaluation of $|\mathbf{e}_l^\top \mathbf{A}|\,\mathbf{1}$,
   and counterexample on $n = 1, m = 1$ showing that the un-abs'd intermediate inequality
   $|\mathbf{e}_l^\top \mathbf{A}|\,\hat{\mathbf{w}} \le \mathbf{e}_l^\top \mathbf{A}\,\mathbf{1}\,
   \|\hat{\mathbf{w}}\|_\infty$ in Appendix A fails due to nonpositive off-diagonal entries
   $-\eta_l \eta_i h_i \le 0$.
3. **Proposition 1 and total $\ell_1$ probability error (`proposition_error_propagation`,
   `proposition_error_propagation_norm`, `mixed_precision_l1_error_repaired`,
   `mixed_precision_l1_error_online`, `mixed_precision_l1_error_online_isBigO`,
   `sensitivity_quadratic_le_all_ones`)**: coordinatewise and total $\ell_1$ probability mass
   shift bounds (Equation `\eqref{eq:mixed_precision_error}`) and maximization at $\mathbf{h} =
   \mathbf{1}_{n+m}$.

## Main declarations

- `Papers.«arxiv-2609.39361».propErrorMask` (`_def`),
  `Papers.«arxiv-2609.39361».wHat_eq_diag_mask_mul`,
  `Papers.«arxiv-2609.39361».wHat_from_precisions_eq_diag_mask_mul`.
- `Papers.«arxiv-2609.39361».appendix_matrix_entry_eq`,
  `Papers.«arxiv-2609.39361».appendix_row_abs_sum_eq`,
  `Papers.«arxiv-2609.39361».erratum_appendix_row_sum_counterexample`.
- `Papers.«arxiv-2609.39361».proposition_error_propagation`,
  `Papers.«arxiv-2609.39361».proposition_error_propagation_norm`,
  `Papers.«arxiv-2609.39361».mixed_precision_l1_error_repaired`,
  `Papers.«arxiv-2609.39361».mixed_precision_l1_error_online`,
  `Papers.«arxiv-2609.39361».mixed_precision_l1_error_online_isBigO`,
  `Papers.«arxiv-2609.39361».sensitivity_quadratic_le_all_ones`.

## Source correspondence

- `main.tex` (`arXiv:2609.39361v1`), Subsection 2.3 (Equations
  `\eqref{eq:h_via_g}` and `\eqref{eq:mixed_precision_error}`, Proposition
  `\ref{proposition:error_propagation}`) and Appendix A (`\label{appendix:proof}`).

## Formalization notes

- **Sign of off-diagonal entries in the Jacobian row sum (Appendix A)**: The matrix
  $\mathbf{A} = (\mathbf{I} - \boldsymbol{\eta}\mathbf{1}^\top)\,\mathrm{diag}(\boldsymbol{\eta})\,
  \mathrm{diag}(\mathbf{h})$ has nonpositive off-diagonal entries $-\eta_l \eta_i h_i \le 0$ for
  $i \ne l$. Thus the intermediate step $|\mathbf{e}_l^\top \mathbf{A}|\,\hat{\mathbf{w}} \le
  \mathbf{e}_l^\top \mathbf{A}\,\mathbf{1}\,\|\hat{\mathbf{w}}\|_\infty$ and un-abs'd identity
  $\mathbf{e}_l^\top \mathbf{A}\,\mathbf{1} = \eta_l \sum_{i \ne l} \eta_i h_i +
  (1 - \eta_l)\eta_l h_l$ fail at $n = 1, m = 1, \mathbf{z} = (1, 1), \mathbf{h} = (0, 1),
  \hat{\mathbf{w}} = (0, 1), l = 0$ (`erratum_appendix_row_sum_counterexample`), while Proposition 1
  itself holds because $|\mathbf{e}_l^\top \mathbf{A}|\,\mathbf{1}$ equals that right-hand side
  (`appendix_row_abs_sum_eq`).
-/

@[expose] public section

namespace Papers.arxiv_2609_39361

open Filter Topology

section MixedPrecisionPropagation

/-- Precision-routing indicator mask on `Fin (n + m)`: returns `Fin.append (fun _ ↦ 0) g` when
`cond` holds (historical logits and high-precision new logits incur zero first-order error),
and `fun _ ↦ 1` otherwise (all coordinates may incur rounding error). -/
noncomputable def propErrorMask {n m : ℕ} (g : Fin m → ℝ) (cond : Prop) [Decidable cond] :
    Fin (n + m) → ℝ :=
  if cond then Fin.append (fun _ ↦ 0) g else fun _ ↦ 1

/-- Definitional expansion of `propErrorMask`. -/
theorem propErrorMask_def {n m : ℕ} (g : Fin m → ℝ) (cond : Prop) [Decidable cond] :
    (propErrorMask (n := n) g cond : Fin (n + m) → ℝ) =
      if cond then Fin.append (fun _ ↦ 0) g else fun _ ↦ 1 := rfl

/-- Factorization $\hat{\mathbf{w}} = \mathrm{diag}(\mathbf{h})\,\hat{\mathbf{w}}$ when
$\hat{\alpha}$ is evaluated in exact arithmetic ($u_{\hat{\alpha}} = 0$), the running-maximum
error vanishes whenever $\mu \ge \max\{y_c, \mathsf{fl}(y_c)\}$ or $c \in \Omega$, and `g j = 0`
forces `wHat (Fin.natAdd n j) = 0`. -/
theorem wHat_eq_diag_mask_mul {n m : ℕ} (μ μHat y_c yFl_c ΔμHat Δy_c : ℝ)
    (c_in_Omega : Prop) [Decidable (μ ≥ max y_c yFl_c ∨ c_in_Omega)]
    (g : Fin m → ℝ) (hg : ∀ j, g j = 0 ∨ g j = 1) (wHat : Fin (n + m) → ℝ)
    (hw_left : ∀ i : Fin n, wHat (Fin.castAdd m i) = alphaScaledRelBound 0 μ μHat ΔμHat)
    (hΔμ_nn : 0 ≤ ΔμHat)
    (hΔμ_le : ΔμHat ≤ if μ ≥ max y_c yFl_c then 0 else Δy_c)
    (hc_high : c_in_Omega → Δy_c = 0)
    (hw_right : ∀ j : Fin m, (μ ≥ max y_c yFl_c ∨ c_in_Omega) → g j = 0 →
      wHat (Fin.natAdd n j) = 0)
    (k : Fin (n + m)) :
    wHat k = propErrorMask g (μ ≥ max y_c yFl_c ∨ c_in_Omega) k * wHat k := by
  rw [propErrorMask_def]
  split_ifs with hcond
  · have hΔμ_zero : ΔμHat = 0 := by
      rcases hcond with hmax | hc
      · rw [ite_eq_left hmax] at hΔμ_le; linarith
      · have hdy : Δy_c = 0 := hc_high hc
        rw [hdy, ite_self] at hΔμ_le; linarith
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · rw [Fin.append_left, zero_mul, hw_left i, hΔμ_zero, alphaScaledRelBound_zero,
        Real.exp_zero, sub_self]
    · rw [Fin.append_right]
      rcases hg j with hj0 | hj1
      · rw [hj0, zero_mul, hw_right j hcond hj0]
      · rw [hj1, one_mul]
  · rw [one_mul]

/-- Explicit two-tier precision instantiation of the precision-routing factorization: when
$\hat{\alpha}$ is evaluated in exact arithmetic ($u_{\hat{\alpha}} = 0$), high-precision logits
$j \in \Omega$ have $u_j = 0$ and $\Delta y_j = 0$ ($\epsilon = 0$ limit), and
$g_j = \mathbf{1}_{j \notin \Omega}$, the relative error vector `wHat` defined from
`alphaScaledRelBound` and `newExpRelBound` satisfies
`wHat k = propErrorMask g (μ ≥ max (y c) yFl_c ∨ c ∈ Ω) k * wHat k`. -/
theorem wHat_from_precisions_eq_diag_mask_mul {n m : ℕ} (Ω : Finset (Fin m))
    (u μ μHat : ℝ) (y : Fin m → ℝ) (c : Fin m) (yFl_c ΔμHat : ℝ) (Δy_low : Fin m → ℝ)
    (hΔμ_nn : 0 ≤ ΔμHat)
    (hΔμ_le : ΔμHat ≤ if μ ≥ max (y c) yFl_c then 0 else if c ∈ Ω then 0 else Δy_low c)
    (k : Fin (n + m)) :
    let g : Fin m → ℝ := fun j ↦ if j ∈ Ω then 0 else 1
    let u_vec : Fin m → ℝ := fun j ↦ if j ∈ Ω then 0 else u
    let Δy : Fin m → ℝ := fun j ↦ if j ∈ Ω then 0 else Δy_low j
    let wHat : Fin (n + m) → ℝ :=
      Fin.append (fun _ : Fin n ↦ alphaScaledRelBound 0 μ μHat ΔμHat)
        (fun j : Fin m ↦ newExpRelBound (u_vec j) μHat (y j) ΔμHat (Δy j))
    wHat k = propErrorMask g (μ ≥ max (y c) yFl_c ∨ c ∈ Ω) k * wHat k := by
  classical
  intro g u_vec Δy wHat
  refine wHat_eq_diag_mask_mul μ μHat (y c) yFl_c ΔμHat (if c ∈ Ω then 0 else Δy_low c)
    (c ∈ Ω) g (fun j ↦ by dsimp [g]; split_ifs <;> simp) wHat
    (fun i ↦ Fin.append_left _ _ i) hΔμ_nn hΔμ_le (fun hc ↦ ite_eq_left hc)
    (fun j hcond hj0 ↦ ?_) k
  have hj_mem : j ∈ Ω := by
    by_contra hnot
    have h1 : g j = 1 := ite_eq_right hnot
    linarith
  have hΔμ_zero : ΔμHat = 0 := by
    rcases hcond with hmax | hc
    · rw [ite_eq_left hmax] at hΔμ_le; linarith
    · rw [ite_eq_left hc, ite_self] at hΔμ_le; linarith
  dsimp only [wHat]
  rw [Fin.append_right]
  dsimp only [u_vec, Δy]
  simp_rw [ite_eq_left hj_mem]
  rw [hΔμ_zero, newExpRelBound_zero]

/-- Matrix-entry identity for the scaled Jacobian product:
`l1NormalizeJacobian z l i * z i * h i = ((if l = i then 1 else 0) - p l) * p i * h i`
where `p = l1Normalize z`. -/
theorem appendix_matrix_entry_eq {n m : ℕ} {z : Fin (n + m) → ℝ} (hz : ∀ k, 0 < z k)
    (h : Fin (n + m) → ℝ) (l i : Fin (n + m)) :
    l1NormalizeJacobian z l i * z i * h i =
      ((if l = i then (1 : ℝ) else 0) - l1Normalize z l) * l1Normalize z i * h i := by
  rw [l1NormalizeJacobian_mul_diag hz l i]

/-- Exact row-wise absolute Jacobian sum identity: for positive `z : Fin (n + m) → ℝ` and
binary `h : Fin (n + m) → ℝ`,
`∑ i, |l1NormalizeJacobian z l i * z i * h i| =
  l1Normalize z l * ((∑ i, h i * l1Normalize z i) + h l * (1 - 2 * l1Normalize z l))`. -/
theorem appendix_row_abs_sum_eq {n m : ℕ} {z : Fin (n + m) → ℝ} (hz : ∀ k, 0 < z k)
    {h : Fin (n + m) → ℝ} (hh : ∀ k, h k = 0 ∨ h k = 1) (l : Fin (n + m)) :
    ∑ i : Fin (n + m), |l1NormalizeJacobian z l i * z i * h i| =
      l1Normalize z l *
        ((∑ i : Fin (n + m), h i * l1Normalize z i) +
          h l * (1 - 2 * l1Normalize z l)) := by
  set p : Fin (n + m) → ℝ := l1Normalize z
  have hp_pos : ∀ k, 0 < p k := l1Normalize_pos_of_pos hz
  have hp_le : p l ≤ 1 := l1Normalize_le_one_of_nonneg (fun k ↦ (hz k).le) l
  have hh_nn : ∀ k, 0 ≤ h k := fun k ↦ by rcases hh k with h0 | h1 <;> linarith
  have hterm : ∀ i : Fin (n + m),
      |l1NormalizeJacobian z l i * z i * h i| =
        p l * (h i * p i) + if l = i then p l * (h l * (1 - 2 * p l)) else 0 := by
    intro i
    rw [appendix_matrix_entry_eq hz h l i]
    by_cases hli : l = i
    · subst hli
      rw [ite_eq_left rfl, ite_eq_left rfl]
      have hnn : 0 ≤ (1 - p l) * p l * h l :=
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hp_le) (hp_pos l).le) (hh_nn l)
      rw [abs_of_nonneg hnn]
      ring
    · rw [ite_eq_right hli, ite_eq_right hli, zero_sub, neg_mul, neg_mul, abs_neg]
      have hnn : 0 ≤ p l * p i * h i :=
        mul_nonneg (mul_nonneg (hp_pos l).le (hp_pos i).le) (hh_nn i)
      rw [abs_of_nonneg hnn]
      ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp [← mul_add]

/-- Counterexample to the un-abs'd intermediate row-sum inequality and identity:
at `n = 1, m = 1`, `z = (1, 1)`, `h = (0, 1)`, `wHat = (0, 1)`, and `l = 0`, the off-diagonal
entry `J(z)_{0,1} z_1 h_1 = -1 / 4` is negative, so the un-abs'd row sum equals
`-1 / 4 < 1 / 4 = ∑ i, |J(z)_{0,i} z_i h_i| * wHat i`. -/
theorem erratum_appendix_row_sum_counterexample :
    let z : Fin (1 + 1) → ℝ := fun _ ↦ 1
    let h : Fin (1 + 1) → ℝ := fun i ↦ if i.val = 0 then 0 else 1
    let wHat : Fin (1 + 1) → ℝ := fun i ↦ if i.val = 0 then 0 else 1
    let l : Fin (1 + 1) := 0
    (∀ k, 0 < z k) ∧
    (∀ k, h k = 0 ∨ h k = 1) ∧
    (∀ k, |wHat k| ≤ 1) ∧
    (∑ i : Fin (1 + 1), (l1NormalizeJacobian z l i * z i * h i) * 1 = -1 / 4) ∧
    (∑ i : Fin (1 + 1), |l1NormalizeJacobian z l i * z i * h i| * wHat i = 1 / 4) ∧
    (-1 / 4 : ℝ) < 1 / 4 := by
  intro z h wHat l
  have hz : ∀ k, 0 < z k := fun _ ↦ zero_lt_one
  have hh : ∀ k, h k = 0 ∨ h k = 1 := fun k ↦ by dsimp [h]; split_ifs <;> simp
  have hw : ∀ k, |wHat k| ≤ 1 := fun k ↦ by dsimp [wHat]; split_ifs <;> norm_num
  have hnorm0 : l1Normalize z 0 = 1 / 2 := by
    rw [l1Normalize_eq_div_sum_of_pos hz 0, Fin.sum_univ_two]; dsimp [z]; norm_num
  have hnorm1 : l1Normalize z 1 = 1 / 2 := by
    rw [l1Normalize_eq_div_sum_of_pos hz 1, Fin.sum_univ_two]; dsimp [z]; norm_num
  refine ⟨hz, hh, hw, ?_, ?_, by norm_num⟩
  · simp_rw [l1NormalizeJacobian_mul_diag hz l]
    rw [Fin.sum_univ_two, hnorm0, hnorm1]; dsimp [l, h]; norm_num
  · simp_rw [l1NormalizeJacobian_mul_diag hz l]
    rw [Fin.sum_univ_two, hnorm0, hnorm1]; dsimp [l, h, wHat]; norm_num

/-- Coordinatewise mixed-precision error propagation bound: for positive `z : Fin (n + m) → ℝ`,
binary mask `h : Fin (n + m) → ℝ`, and perturbation vector `wHat` bounded by `∀ k, |wHat k| ≤ W`,
`∑ i, |l1NormalizeJacobian z l i * z i * h i| * wHat i ≤
  l1Normalize z l * ((∑ i, h i * l1Normalize z i) + h l * (1 - 2 * l1Normalize z l)) * W`. -/
theorem proposition_error_propagation {n m : ℕ} {z : Fin (n + m) → ℝ} (hz : ∀ k, 0 < z k)
    (wHat : Fin (n + m) → ℝ) {h : Fin (n + m) → ℝ} (hh : ∀ k, h k = 0 ∨ h k = 1)
    {W : ℝ} (hW : ∀ k, |wHat k| ≤ W) (l : Fin (n + m)) :
    ∑ i : Fin (n + m), |l1NormalizeJacobian z l i * z i * h i| * wHat i ≤
      l1Normalize z l *
        ((∑ i : Fin (n + m), h i * l1Normalize z i) +
          h l * (1 - 2 * l1Normalize z l)) * W := by
  calc ∑ i : Fin (n + m), |l1NormalizeJacobian z l i * z i * h i| * wHat i
      ≤ ∑ i : Fin (n + m), |l1NormalizeJacobian z l i * z i * h i| * W :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left ((le_abs_self (wHat i)).trans (hW i)) (abs_nonneg _)
    _ = (∑ i : Fin (n + m), |l1NormalizeJacobian z l i * z i * h i|) * W :=
        (Finset.sum_mul _ _ _).symm
    _ = l1Normalize z l *
          ((∑ i : Fin (n + m), h i * l1Normalize z i) +
            h l * (1 - 2 * l1Normalize z l)) * W := by
        rw [appendix_row_abs_sum_eq hz hh l]

/-- Sup-norm form of `proposition_error_propagation` with `W = ‖WithLp.toLp ⊤ wHat‖`. -/
theorem proposition_error_propagation_norm {n m : ℕ} {z : Fin (n + m) → ℝ}
    (hz : ∀ k, 0 < z k) (wHat : Fin (n + m) → ℝ) {h : Fin (n + m) → ℝ}
    (hh : ∀ k, h k = 0 ∨ h k = 1) (l : Fin (n + m)) :
    ∑ i : Fin (n + m), |l1NormalizeJacobian z l i * z i * h i| * wHat i ≤
      l1Normalize z l *
        ((∑ i : Fin (n + m), h i * l1Normalize z i) +
          h l * (1 - 2 * l1Normalize z l)) * ‖WithLp.toLp ⊤ wHat‖ :=
  proposition_error_propagation hz wHat hh
    (fun k ↦ by simpa using PiLp.norm_apply_le (WithLp.toLp ⊤ wHat) k) l

private lemma sum_l1Normalize_error_le {n m : ℕ} (hnm : 0 < n + m)
    {z zFl wHat h : Fin (n + m) → ℝ} (hz : ∀ k, 0 < z k)
    (hh : ∀ k, h k = 0 ∨ h k = 1)
    (hw : ∀ k, |zFl k - z k| ≤ z k * wHat k)
    (hmask : ∀ k, wHat k = h k * wHat k)
    {W : ℝ} (hW : ∀ k, |wHat k| ≤ W) (hW1 : W < 1) :
    let p : Fin (n + m) → ℝ := l1Normalize z
    let Q : ℝ := ∑ k : Fin (n + m), h k * (1 - p k) * p k
    ∑ l : Fin (n + m), |l1Normalize zFl l - p l| ≤
      2 * Q * W + (2 / (1 - W)) * Q * W ^ 2 := by
  intro p Q
  have hh_nn : ∀ k, 0 ≤ h k := fun k ↦ by rcases hh k with h0 | h1 <;> linarith
  have hW_le : ∀ k, wHat k ≤ W := fun k ↦ (le_abs_self (wHat k)).trans (hW k)
  obtain ⟨_, h1W, hbound⟩ := abs_l1Normalize_sub_le_of_pos hz hw hW_le hW1
  have hpt : ∀ l : Fin (n + m),
      |l1Normalize zFl l - p l| ≤
        (1 / (1 - W)) * (p l * ((∑ i : Fin (n + m), h i * p i) + h l * (1 - 2 * p l)) * W) := by
    intro l
    have hsum_eq :
        ∑ i : Fin (n + m), |((if l = i then (1 : ℝ) else 0) - p l) * p i| * wHat i =
        ∑ i : Fin (n + m), |l1NormalizeJacobian z l i * z i * h i| * wHat i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← l1NormalizeJacobian_mul_diag hz l i]
      calc |l1NormalizeJacobian z l i * z i| * wHat i
          = |l1NormalizeJacobian z l i * z i| * (h i * wHat i) :=
              congrArg (|l1NormalizeJacobian z l i * z i| * ·) (hmask i)
        _ = |l1NormalizeJacobian z l i * z i| * |h i| * wHat i := by
              rw [abs_of_nonneg (hh_nn i)]; ring
        _ = |l1NormalizeJacobian z l i * z i * h i| * wHat i := by
              rw [← abs_mul]
    have hprop := proposition_error_propagation hz wHat hh hW l
    rw [← hsum_eq] at hprop
    exact le_trans (hbound l) (mul_le_mul_of_nonneg_left hprop (one_div_nonneg.mpr h1W.le))
  have hsum_p : ∑ l : Fin (n + m), p l = 1 := sum_l1Normalize_eq_one_of_pos hnm hz
  have hsum_rhs :
      (∑ l : Fin (n + m),
        p l * ((∑ i : Fin (n + m), h i * p i) + h l * (1 - 2 * p l)) * W) = 2 * Q * W := by
    have hsplit :
        (∑ l : Fin (n + m),
          p l * ((∑ i : Fin (n + m), h i * p i) + h l * (1 - 2 * p l))) =
        (∑ l : Fin (n + m), p l) * (∑ i : Fin (n + m), h i * p i) +
          ∑ l : Fin (n + m), p l * (h l * (1 - 2 * p l)) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [← Finset.sum_mul, hsplit, hsum_p, one_mul]
    have hQ2 : (∑ i : Fin (n + m), h i * p i) +
        ∑ l : Fin (n + m), p l * (h l * (1 - 2 * p l)) = 2 * Q := by
      dsimp [Q]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hQ2]
  have hsum_le : ∑ l : Fin (n + m), |l1Normalize zFl l - p l| ≤
      (1 / (1 - W)) * (2 * Q * W) := by
    calc ∑ l : Fin (n + m), |l1Normalize zFl l - p l|
        ≤ ∑ l : Fin (n + m),
            (1 / (1 - W)) *
              (p l * ((∑ i : Fin (n + m), h i * p i) + h l * (1 - 2 * p l)) * W) :=
          Finset.sum_le_sum fun l _ ↦ hpt l
      _ = (1 / (1 - W)) *
            ∑ l : Fin (n + m),
              p l * ((∑ i : Fin (n + m), h i * p i) + h l * (1 - 2 * p l)) * W :=
          (Finset.mul_sum _ _ _).symm
      _ = (1 / (1 - W)) * (2 * Q * W) := by rw [hsum_rhs]
  have h1W_ne : 1 - W ≠ 0 := h1W.ne'
  have hid : (1 / (1 - W)) * (2 * Q * W) = 2 * Q * W + (2 / (1 - W)) * Q * W ^ 2 := by
    field_simp; ring
  linarith

private lemma sum_mixed_precision_combine {n m : ℕ} (hnm : 0 < n + m)
    {z zFl flEtaZ wHat h : Fin (n + m) → ℝ} (hz : ∀ k, 0 < z k)
    {γ W : ℝ} (hγ : 0 ≤ γ)
    (hpt : ∀ l : Fin (n + m),
      |flEtaZ l - l1Normalize z l| ≤
        γ * l1Normalize z l + (1 + γ) * |l1Normalize zFl l - l1Normalize z l|)
    (hh : ∀ k, h k = 0 ∨ h k = 1)
    (hw : ∀ k, |zFl k - z k| ≤ z k * wHat k)
    (hmask : ∀ k, wHat k = h k * wHat k)
    (hW : ∀ k, |wHat k| ≤ W) (hW1 : W < 1) :
    let p : Fin (n + m) → ℝ := l1Normalize z
    let Q : ℝ := ∑ k : Fin (n + m), h k * (1 - p k) * p k
    ∑ l : Fin (n + m), |flEtaZ l - p l| ≤
      γ + 2 * (1 + γ) * Q * W + (2 * (1 + γ) / (1 - W)) * Q * W ^ 2 := by
  intro p Q
  have hsum_p : ∑ l : Fin (n + m), p l = 1 := sum_l1Normalize_eq_one_of_pos hnm hz
  have herr := sum_l1Normalize_error_le hnm hz hh hw hmask hW hW1
  calc ∑ l : Fin (n + m), |flEtaZ l - p l|
      ≤ ∑ l : Fin (n + m), (γ * p l + (1 + γ) * |l1Normalize zFl l - p l|) :=
        Finset.sum_le_sum fun l _ ↦ hpt l
    _ = γ * (∑ l : Fin (n + m), p l) +
          (1 + γ) * ∑ l : Fin (n + m), |l1Normalize zFl l - p l| := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ γ * 1 + (1 + γ) * (2 * Q * W + (2 / (1 - W)) * Q * W ^ 2) := by
        rw [hsum_p]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left herr (by linarith))
    _ = γ + 2 * (1 + γ) * Q * W + (2 * (1 + γ) / (1 - W)) * Q * W ^ 2 := by ring

/-- Total $\ell_1$-norm error bound for general floating-point $\ell_1$-normalization under
mixed-precision input perturbations, summing `proposition_error_propagation` over all
`l : Fin (n + m)` and combining with `fp_l1Norm_error_bound_repaired`. -/
theorem mixed_precision_l1_error_repaired {n m : ℕ} (hnm : 0 < n + m)
    {z zFl wHat h : Fin (n + m) → ℝ} (hz : ∀ k, 0 < z k) (hzFl : ∀ k, 0 < zFl k)
    {u_η : ℝ} (hu : 0 ≤ u_η) (hNu : ((n + m : ℕ) : ℝ) * u_η < 1)
    (ηAdd δDiv flEtaZ : Fin (n + m) → ℝ)
    (hη : ∀ k, |ηAdd k| ≤ u_η) (hδ : ∀ k, |δDiv k| ≤ u_η)
    (hq : ∀ k, flEtaZ k = (zFl k / FloatingPoint.flSum zFl ηAdd) * (1 + δDiv k))
    (hh : ∀ k, h k = 0 ∨ h k = 1)
    (hw : ∀ k, |zFl k - z k| ≤ z k * wHat k)
    (hmask : ∀ k, wHat k = h k * wHat k)
    {W : ℝ} (hW : ∀ k, |wHat k| ≤ W) (hW1 : W < 1) :
    let p : Fin (n + m) → ℝ := l1Normalize z
    let Q : ℝ := ∑ k : Fin (n + m), h k * (1 - p k) * p k
    let γ : ℝ := gammaFactor (n + m) u_η
    ∑ l : Fin (n + m), |flEtaZ l - p l| ≤
      γ + 2 * (1 + γ) * Q * W + (2 * (1 + γ) / (1 - W)) * Q * W ^ 2 :=
  sum_mixed_precision_combine hnm hz (gammaFactor_nonneg hu hNu)
    (fun l ↦ fp_l1Norm_error_bound_repaired hnm hz hzFl hu hNu ηAdd δDiv flEtaZ hη hδ hq l)
    hh hw hmask hW hW1

/-- Total $\ell_1$-norm error bound for two-block online floating-point normalization under
mixed-precision input perturbations, summing `proposition_error_propagation` over all
`l : Fin (n + m)` and combining with `fp_onlineNorm_error_bound`. -/
theorem mixed_precision_l1_error_online {n m : ℕ}
    {z wHat h : Fin (n + m) → ℝ} {zFl₁ : Fin n → ℝ} {zFl₂ : Fin m → ℝ}
    (hz : ∀ k, 0 < z k) (hzFl₁ : ∀ i, 0 < zFl₁ i) (hzFl₂ : ∀ j, 0 < zFl₂ j)
    {u_η : ℝ} (hu : 0 ≤ u_η) (hmu : ((m + 1 : ℕ) : ℝ) * u_η < 1)
    (ηAdd : Fin (m + 1) → ℝ) (δDiv flEtaZ : Fin (n + m) → ℝ)
    (hη : ∀ k, |ηAdd k| ≤ u_η) (hδ : ∀ k, |δDiv k| ≤ u_η)
    (hq : ∀ l, flEtaZ l =
      (Fin.append zFl₁ zFl₂ l / FloatingPoint.flSum (Fin.cons (∑ i : Fin n, zFl₁ i) zFl₂) ηAdd) *
        (1 + δDiv l))
    (hh : ∀ k, h k = 0 ∨ h k = 1)
    (hw : ∀ k, |Fin.append zFl₁ zFl₂ k - z k| ≤ z k * wHat k)
    (hmask : ∀ k, wHat k = h k * wHat k)
    {W : ℝ} (hW : ∀ k, |wHat k| ≤ W) (hW1 : W < 1) :
    let p : Fin (n + m) → ℝ := l1Normalize z
    let Q : ℝ := ∑ k : Fin (n + m), h k * (1 - p k) * p k
    let γ : ℝ := gammaFactor (m + 1) u_η
    ∑ l : Fin (n + m), |flEtaZ l - p l| ≤
      γ + 2 * (1 + γ) * Q * W + (2 * (1 + γ) / (1 - W)) * Q * W ^ 2 := by
  intro p Q γ
  have hγ_nn : 0 ≤ γ := gammaFactor_nonneg hu hmu
  rcases Nat.eq_zero_or_pos (n + m) with hnm | hnm_pos
  · have huniv : (Finset.univ : Finset (Fin (n + m))) = ∅ :=
      Finset.univ_eq_empty_iff.mpr ⟨fun l ↦ by have := l.isLt; omega⟩
    simp [Q, huniv, hγ_nn]
  · exact sum_mixed_precision_combine hnm_pos hz hγ_nn
      (fun l ↦ fp_onlineNorm_error_bound hz hzFl₁ hzFl₂ hu hmu ηAdd δDiv flEtaZ hη hδ hq l)
      hh hw hmask hW hW1

/-- Asymptotic $O(W^2)$ remainder upper-bound rate as $W \to 0^+$ for the total $\ell_1$-norm
error in `mixed_precision_l1_error_online`: there exists `R : ℝ → ℝ` with
`R =O[𝓝[>] 0] (fun W ↦ W ^ 2)` such that eventually as `W → 0⁺`,
`∑ l, |flEtaZ W l - p l| ≤ γ + 2 * (1 + γ) * Q * W + R W`. -/
theorem mixed_precision_l1_error_online_isBigO {n m : ℕ}
    {z h : Fin (n + m) → ℝ} (hz : ∀ k, 0 < z k) (hh : ∀ k, h k = 0 ∨ h k = 1)
    {u_η : ℝ} (hu : 0 ≤ u_η) (hmu : ((m + 1 : ℕ) : ℝ) * u_η < 1)
    (zFl₁ : ℝ → Fin n → ℝ) (zFl₂ : ℝ → Fin m → ℝ)
    (wHat : ℝ → Fin (n + m) → ℝ) (ηAdd : ℝ → Fin (m + 1) → ℝ)
    (δDiv flEtaZ : ℝ → Fin (n + m) → ℝ)
    (hzFl₁ : ∀ᶠ W in 𝓝[>] (0 : ℝ), ∀ i, 0 < zFl₁ W i)
    (hzFl₂ : ∀ᶠ W in 𝓝[>] (0 : ℝ), ∀ j, 0 < zFl₂ W j)
    (hη : ∀ᶠ W in 𝓝[>] (0 : ℝ), ∀ k, |ηAdd W k| ≤ u_η)
    (hδ : ∀ᶠ W in 𝓝[>] (0 : ℝ), ∀ k, |δDiv W k| ≤ u_η)
    (hq : ∀ᶠ W in 𝓝[>] (0 : ℝ), ∀ l, flEtaZ W l =
      (Fin.append (zFl₁ W) (zFl₂ W) l /
        FloatingPoint.flSum (Fin.cons (∑ i : Fin n, zFl₁ W i) (zFl₂ W)) (ηAdd W)) *
        (1 + δDiv W l))
    (hw : ∀ᶠ W in 𝓝[>] (0 : ℝ), ∀ k, |Fin.append (zFl₁ W) (zFl₂ W) k - z k| ≤ z k * wHat W k)
    (hmask : ∀ᶠ W in 𝓝[>] (0 : ℝ), ∀ k, wHat W k = h k * wHat W k)
    (hW : ∀ᶠ W in 𝓝[>] (0 : ℝ), ∀ k, |wHat W k| ≤ W) :
    let p : Fin (n + m) → ℝ := l1Normalize z
    let Q : ℝ := ∑ k : Fin (n + m), h k * (1 - p k) * p k
    let γ : ℝ := gammaFactor (m + 1) u_η
    ∃ R : ℝ → ℝ,
      (∀ᶠ W in 𝓝[>] (0 : ℝ),
        ∑ l : Fin (n + m), |flEtaZ W l - p l| ≤ γ + 2 * (1 + γ) * Q * W + R W) ∧
      R =O[𝓝[>] 0] (fun W ↦ W ^ 2) := by
  intro p Q γ
  let R : ℝ → ℝ := fun W ↦ (2 * (1 + γ) / (1 - W)) * Q * W ^ 2
  refine ⟨R, ?_, ?_⟩
  · have hone : ∀ᶠ W : ℝ in 𝓝[>] (0 : ℝ), W < 1 :=
      nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) < 1))
    filter_upwards [hzFl₁, hzFl₂, hη, hδ, hq, hw, hmask, hW, hone] with
      W hz1 hz2 hηW hδW hqW hwW hmaskW hWW hW1
    exact mixed_precision_l1_error_online hz hz1 hz2 hu hmu (ηAdd W) (δDiv W) (flEtaZ W)
      hηW hδW hqW hh hwW hmaskW hWW hW1
  · have hγ_nn : 0 ≤ γ := gammaFactor_nonneg hu hmu
    have hh_nn : ∀ k, 0 ≤ h k := fun k ↦ by rcases hh k with h0 | h1 <;> linarith
    have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun k _ ↦ by
      have hp_nn : 0 ≤ p k := (l1Normalize_pos_of_pos hz k).le
      have hp_le : p k ≤ 1 := l1Normalize_le_one_of_nonneg (fun j ↦ (hz j).le) k
      exact mul_nonneg (mul_nonneg (hh_nn k) (sub_nonneg.mpr hp_le)) hp_nn
    refine Asymptotics.isBigO_iff.mpr ⟨4 * (1 + γ) * Q, ?_⟩
    have hhalf : ∀ᶠ W : ℝ in 𝓝[>] (0 : ℝ), W < 1 / 2 :=
      nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hhalf, self_mem_nhdsWithin] with W hW_half hW_pos
    have hcoeff : 2 * (1 + γ) / (1 - W) ≤ 4 * (1 + γ) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hR_nn : 0 ≤ R W := by
      dsimp [R]
      have h1W : 0 ≤ 1 - W := by linarith
      positivity
    have hR_le : R W ≤ 4 * (1 + γ) * Q * W ^ 2 := by
      dsimp [R]
      have h1 : (2 * (1 + γ) / (1 - W)) * Q ≤ (4 * (1 + γ)) * Q :=
        mul_le_mul_of_nonneg_right hcoeff hQ_nn
      have hmul := mul_le_mul_of_nonneg_right h1 (sq_nonneg W)
      linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hR_nn, abs_of_nonneg (sq_nonneg W)]
    exact hR_le

/-- Worst-case all-ones sensitivity bound: for any nonnegative vector `z : Fin N → ℝ` and any
weight vector `h : Fin N → ℝ` with `∀ k, 0 ≤ h k ∧ h k ≤ 1`, the quadratic sensitivity sum
`∑ k, h k * (1 - p k) * p k` is maximized at the all-ones vector `h = 1`. -/
theorem sensitivity_quadratic_le_all_ones {N : ℕ} {z : Fin N → ℝ} (hz : ∀ k, 0 ≤ z k)
    {h : Fin N → ℝ} (hh : ∀ k, 0 ≤ h k ∧ h k ≤ 1) :
    ∑ k : Fin N, h k * (1 - l1Normalize z k) * l1Normalize z k ≤
      ∑ k : Fin N, (1 - l1Normalize z k) * l1Normalize z k := by
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hp_nn : 0 ≤ l1Normalize z k := l1Normalize_nonneg_of_nonneg hz k
  have hp_le : l1Normalize z k ≤ 1 := l1Normalize_le_one_of_nonneg hz k
  have hquad_nn : 0 ≤ (1 - l1Normalize z k) * l1Normalize z k :=
    mul_nonneg (sub_nonneg.mpr hp_le) hp_nn
  calc h k * (1 - l1Normalize z k) * l1Normalize z k
      = h k * ((1 - l1Normalize z k) * l1Normalize z k) := by ring
    _ ≤ 1 * ((1 - l1Normalize z k) * l1Normalize z k) :=
        mul_le_mul_of_nonneg_right (hh k).2 hquad_nn
    _ = (1 - l1Normalize z k) * l1Normalize z k := one_mul _

end MixedPrecisionPropagation

end Papers.arxiv_2609_39361
