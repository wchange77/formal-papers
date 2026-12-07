/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. S. Shalgin, "Local identifiability of a
   parameter function in a system of differential equations", arXiv:2512.22053v1,
   https://arxiv.org/abs/2512.22053v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2512_22053.AsymptoticZeros
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

import Papers.arxiv_2512_22053.MatrixMininorm
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Spectral Perturbation and Implicit Eigenpair Branches for Matrix Mininorm Differentiation

This module develops the spectral and differential prerequisites used to prove endpoint
$C^1$-regularity and one-sided derivatives of the matrix mininorm $\mu(A(t))$ at second-order
determinant degeneracies of the Gram matrix $B(t) = A(t)^T A(t)$ in `arXiv:2512.22053v1`
(`main.tex`):

1. **Product of nonzero eigenvalues**: `nonzeroEigenvalueProd` (the product $\Lambda_c$ of all
   nonzero sorted eigenvalues of a real Hermitian matrix), strict positivity on
   positive-semidefinite matrices (`nonzeroEigenvalueProd_pos`), and simple-zero factorization
   (`nonzeroEigenvalueProd_eq_prod_of_simple_zero`).
2. **$C^1$ interval extension and Euclidean linear map regularity**:
   `exists_contDiff_extension_Icc` (tangent-line $C^1$ extension from `[a, b]` to `ℝ`),
   `contDiff_toEuclideanCLM_rect`, `toEuclideanLin_eigenvectorBasis`, and
   `inner_toEuclideanLin_transpose_mul_self`.
3. **Zero-eigenvalue simplicity and implicit eigenpair branch**:
   `simple_zero_eigenvalue_of_det_asymp` (quadratic Gram determinant asymptotics force the zero
   eigenvalue of $B(a)$ to be simple) and `exists_implicit_eigenpair_of_simple_zero` ($C^1$ local
   continuation of the simple zero eigenpair $(\lambda(t), q(t))$ via the implicit function
   theorem).

## Main declarations

All declarations live in `namespace Papers.arxiv_2512_22053`:

* `nonzeroEigenvalueProd`, `nonzeroEigenvalueProd_def`, `nonzeroEigenvalueProd_pos`,
  `nonzeroEigenvalueProd_eq_prod_of_simple_zero`.
* `exists_contDiff_extension_Icc`, `contDiff_toEuclideanCLM_rect`,
  `toEuclideanLin_eigenvectorBasis`, `inner_toEuclideanLin_transpose_mul_self`.
* `simple_zero_eigenvalue_of_det_asymp`, `exists_implicit_eigenpair_of_simple_zero`.

## Source correspondence

* `main.tex` (`arXiv:2512.22053v1`, V. S. Shalgin):
  * Lines 675–725 (Lemma 2, including $\Lambda_c$ at line 696, simplicity of the
    zero eigenvalue of $B(0)$ at lines 705–709, and $C^1$ continuation of the separated minimal
    eigenpair $(\lambda(t), q(t))$ at lines 711–724).

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped ContDiff InnerProductSpace Matrix

namespace Papers.arxiv_2512_22053

/-! ### 1. Product of Nonzero Eigenvalues -/

section NonzeroEigenvalueProd

/-- Product of all nonzero sorted eigenvalues of a real Hermitian matrix (evaluating to `1` when
no eigenvalue is nonzero). -/
@[nolint defsWithUnderscore]
noncomputable def nonzeroEigenvalueProd {l : ℕ} (M : Matrix (Fin l) (Fin l) ℝ)
    (hM : M.IsHermitian) : ℝ :=
  ∏ i : Fin (Fintype.card (Fin l)),
    @ite ℝ (hM.eigenvalues₀ i ≠ 0) (Classical.propDecidable _) (hM.eigenvalues₀ i) 1

/-- Definitional unfolding of `nonzeroEigenvalueProd`. -/
theorem nonzeroEigenvalueProd_def {l : ℕ} (M : Matrix (Fin l) (Fin l) ℝ)
    (hM : M.IsHermitian) :
    nonzeroEigenvalueProd M hM =
      ∏ i : Fin (Fintype.card (Fin l)),
        @ite ℝ (hM.eigenvalues₀ i ≠ 0) (Classical.propDecidable _) (hM.eigenvalues₀ i) 1 := by
  rfl

/-- For any positive-semidefinite real matrix, `nonzeroEigenvalueProd` is strictly positive. -/
theorem nonzeroEigenvalueProd_pos {l : ℕ} {M : Matrix (Fin l) (Fin l) ℝ}
    {hM : M.IsHermitian} (hpsd : M.PosSemidef) :
    0 < nonzeroEigenvalueProd M hM := by
  classical
  rw [nonzeroEigenvalueProd_def]
  refine Finset.prod_pos fun i _ ↦ ?_
  split_ifs with hne
  · exact lt_of_le_of_ne (hpsd.eigenvalues₀_nonneg i) (Ne.symm hne)
  · exact one_pos

/-- Simple-zero factorization for `nonzeroEigenvalueProd`: when `M` is positive semidefinite and
`0` appears solely at the last sorted index `l - 1`, `nonzeroEigenvalueProd` equals the product of
the first `l - 1` sorted eigenvalues. -/
theorem nonzeroEigenvalueProd_eq_prod_of_simple_zero {l : ℕ} [NeZero l]
    {M : Matrix (Fin l) (Fin l) ℝ} {hM : M.IsHermitian} (hpsd : M.PosSemidef)
    (hzero : hM.eigenvalues₀
      ⟨l - 1, (Nat.sub_lt (NeZero.pos l) one_pos).trans_eq (Fintype.card_fin l).symm⟩ = 0)
    (hne : ∀ i : Fin (Fintype.card (Fin l)), i.val < l - 1 → hM.eigenvalues₀ i ≠ 0) :
    nonzeroEigenvalueProd M hM =
      ∏ i : Fin (l - 1), hM.eigenvalues₀
        ⟨i.val, (Nat.lt_of_lt_of_le i.isLt (Nat.sub_le l 1)).trans_eq
          (Fintype.card_fin l).symm⟩ := by
  classical
  have hl : 0 < l := NeZero.pos l
  have hcard : l - 1 + 1 = Fintype.card (Fin l) := by
    rw [Fintype.card_fin, Nat.sub_add_cancel hl]
  let e : Fin (l - 1 + 1) ≃ Fin (Fintype.card (Fin l)) := finCongr hcard
  rw [nonzeroEigenvalueProd_def, ← Equiv.prod_comp e, Fin.prod_univ_castSucc]
  have hlast :
      (@ite ℝ (hM.eigenvalues₀ (e (Fin.last (l - 1))) ≠ 0) (Classical.propDecidable _)
        (hM.eigenvalues₀ (e (Fin.last (l - 1)))) 1) = 1 := by
    have heq : e (Fin.last (l - 1)) =
        ⟨l - 1, (Nat.sub_lt hl one_pos).trans_eq (Fintype.card_fin l).symm⟩ := by
      ext; rfl
    rw [heq, hzero]
    simp
  rw [hlast, mul_one]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hi : (e i.castSucc).val < l - 1 := by simp [e]
  have hpos : 0 < hM.eigenvalues₀ (e i.castSucc) :=
    lt_of_le_of_ne (hpsd.eigenvalues₀_nonneg _) (hne _ hi).symm
  simp only [hpos.ne', ne_eq, not_false_eq_true, ↓reduceIte]
  rfl

end NonzeroEigenvalueProd

/-! ### 2. $C^1$ Extension, Euclidean Linear Maps, and Zero-Eigenvalue Simplicity -/

section SpectralRegularity

/-- Tangent-line $C^1$ extension of a $C^1$ function on a nondegenerate closed interval `[a, b]`
(`a < b`) to all of `ℝ`. -/
theorem exists_contDiff_extension_Icc {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Set.Icc a b)) :
    ∃ G : ℝ → ℝ, ContDiff ℝ 1 G ∧ Set.EqOn G g (Set.Icc a b) := by
  let d : ℝ → ℝ := derivWithin g (Set.Icc a b)
  let G : ℝ → ℝ := fun t ↦
    if t < a then g a + d a * (t - a)
    else if b < t then g b + d b * (t - b)
    else g t
  let G' : ℝ → ℝ := fun t ↦
    if t < a then d a
    else if b < t then d b
    else d t
  have hEq : Set.EqOn G g (Set.Icc a b) := fun t ht ↦ by
    simp [G, not_lt.mpr ht.1, not_lt.mpr ht.2]
  have hd_cont : ContinuousOn d (Set.Icc a b) :=
    hg.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hG'_Iic : ContinuousOn G' (Set.Iic a) :=
    (continuousOn_const (c := d a)).congr fun t ht ↦ by
      rcases eq_or_ne t a with rfl | hne
      · simp [G', not_lt.mpr hab.le]
      · simp [G', (Set.mem_Iic.mp ht).lt_of_ne hne]
  have hG'_Icc : ContinuousOn G' (Set.Icc a b) :=
    hd_cont.congr fun t ht ↦ by simp [G', not_lt.mpr ht.1, not_lt.mpr ht.2]
  have hG'_Ici : ContinuousOn G' (Set.Ici b) :=
    (continuousOn_const (c := d b)).congr fun t ht ↦ by
      have hna : ¬ t < a := not_lt.mpr (hab.le.trans ht)
      rcases eq_or_ne t b with rfl | hne
      · simp [G', hna]
      · simp [G', hna, (Set.mem_Ici.mp ht).lt_of_ne' hne]
  have hG'_cont : Continuous G' := by
    rw [← continuousOn_univ,
      show (Set.univ : Set ℝ) = Set.Iic a ∪ (Set.Icc a b ∪ Set.Ici b) by
        ext t; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iic, Set.mem_Icc, Set.mem_Ici,
          true_iff]
        by_cases h1 : t ≤ a
        · exact Or.inl h1
        · by_cases h2 : t ≤ b
          · exact Or.inr (Or.inl ⟨(not_le.mp h1).le, h2⟩)
          · exact Or.inr (Or.inr (not_le.mp h2).le)]
    exact hG'_Iic.union_of_isClosed
      (hG'_Icc.union_of_isClosed hG'_Ici isClosed_Icc isClosed_Ici)
      isClosed_Iic (isClosed_Icc.union isClosed_Ici)
  have hdiff_on : DifferentiableOn ℝ g (Set.Icc a b) := hg.differentiableOn one_ne_zero
  have hderiv : ∀ t : ℝ, HasDerivAt G (G' t) t := by
    intro t
    by_cases hlt_a : t < a
    · rw [show G' t = d a by simp [G', hlt_a]]
      exact (by simpa using ((hasDerivAt_id t).sub_const a).const_mul (d a) |>.const_add (g a) :
        HasDerivAt (fun u ↦ g a + d a * (u - a)) (d a) t).congr_of_eventuallyEq
          (Eventually.mono (isOpen_Iio.mem_nhds hlt_a) fun u hu ↦ by
            simp [G, Set.mem_Iio.mp hu])
    · by_cases hlt_b : b < t
      · rw [show G' t = d b by simp [G', hlt_a, hlt_b]]
        exact (by simpa using ((hasDerivAt_id t).sub_const b).const_mul (d b) |>.const_add (g b) :
          HasDerivAt (fun u ↦ g b + d b * (u - b)) (d b) t).congr_of_eventuallyEq
            (Eventually.mono (isOpen_Ioi.mem_nhds hlt_b) fun u hu ↦ by
              simp [G, not_lt.mpr (hab.le.trans (Set.mem_Ioi.mp hu).le), Set.mem_Ioi.mp hu])
      · have hta : a ≤ t := not_lt.mp hlt_a
        have htb : t ≤ b := not_lt.mp hlt_b
        rcases eq_or_ne t a with hta_eq | hta_ne
        · rw [hta_eq, show G' a = d a by simp [G', not_lt.mpr hab.le]]
          have hleft : HasDerivWithinAt G (d a) (Set.Iic a) a := by
            refine (by simpa using (((hasDerivWithinAt_id a (Set.Iic a)).sub_const a).const_mul
              (d a)).const_add (g a) : HasDerivWithinAt (fun u ↦ g a + d a * (u - a)) (d a)
              (Set.Iic a) a).congr (fun u hu ↦ ?_) (by simp [G, not_lt.mpr hab.le])
            rcases eq_or_ne u a with rfl | hu_ne
            · simp [G, not_lt.mpr hab.le]
            · simp [G, (Set.mem_Iic.mp hu).lt_of_ne hu_ne]
          have hright : HasDerivWithinAt G (d a) (Set.Ici a) a :=
            (((hdiff_on a (Set.left_mem_Icc.mpr hab.le)).hasDerivWithinAt).congr
              (fun _ hu ↦ hEq hu) (hEq (Set.left_mem_Icc.mpr hab.le))).mono_of_mem_nhdsWithin
              (Icc_mem_nhdsGE hab)
          exact hasDerivWithinAt_univ.mp
            (by simpa only [Set.Iic_union_Ici] using hleft.union hright)
        · rcases eq_or_ne t b with htb_eq | htb_ne
          · rw [htb_eq, show G' b = d b by simp [G', not_lt.mpr hab.le]]
            have hleft : HasDerivWithinAt G (d b) (Set.Iic b) b :=
              (((hdiff_on b (Set.right_mem_Icc.mpr hab.le)).hasDerivWithinAt).congr
                (fun _ hu ↦ hEq hu) (hEq (Set.right_mem_Icc.mpr hab.le))).mono_of_mem_nhdsWithin
                (Icc_mem_nhdsLE hab)
            have hright : HasDerivWithinAt G (d b) (Set.Ici b) b := by
              refine (by simpa using (((hasDerivWithinAt_id b (Set.Ici b)).sub_const b).const_mul
                (d b)).const_add (g b) : HasDerivWithinAt (fun u ↦ g b + d b * (u - b)) (d b)
                (Set.Ici b) b).congr (fun u hu ↦ ?_) (by simp [G, not_lt.mpr hab.le])
              rcases eq_or_ne u b with rfl | hu_ne
              · simp [G, not_lt.mpr hab.le]
              · simp [G, not_lt.mpr (hab.le.trans (Set.mem_Ici.mp hu)),
                  (Set.mem_Ici.mp hu).lt_of_ne' hu_ne]
            exact hasDerivWithinAt_univ.mp
              (by simpa only [Set.Iic_union_Ici] using hleft.union hright)
          · have ha_lt : a < t := hta.lt_of_ne' hta_ne
            have hb_lt : t < b := htb.lt_of_ne htb_ne
            rw [show G' t = d t by simp [G', hlt_a, hlt_b]]
            exact ((hdiff_on t ⟨ha_lt.le, hb_lt.le⟩).hasDerivWithinAt.hasDerivAt
              (Icc_mem_nhds ha_lt hb_lt)).congr_of_eventuallyEq
              (Eventually.mono (Ioo_mem_nhds ha_lt hb_lt) fun u hu ↦ hEq ⟨hu.1.le, hu.2.le⟩)
  exact ⟨G, contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hderiv t).differentiableAt,
    hG'_cont.congr fun t ↦ (hderiv t).deriv.symm⟩, hEq⟩

private noncomputable def toEuclideanCLMMap (n l : ℕ) :
    (Fin n → Fin l → ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ LinearMap.toContinuousLinearMap (Matrix.of M).toEuclideanLin
      map_add' := fun A B ↦ by
        ext x i
        simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c A ↦ by
        ext x i
        simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc] }

/-- Entrywise $C^1$ regularity of a rectangular matrix family `M : ℝ → Matrix (Fin n) (Fin l) ℝ`
implies $C^1$ regularity of `t ↦ LinearMap.toContinuousLinearMap (M t).toEuclideanLin`. -/
theorem contDiff_toEuclideanCLM_rect {n l : ℕ} {M : ℝ → Matrix (Fin n) (Fin l) ℝ}
    (hM : ∀ i j, ContDiff ℝ 1 (fun t ↦ M t i j)) :
    ContDiff ℝ 1 (fun t ↦ LinearMap.toContinuousLinearMap (M t).toEuclideanLin) :=
  (toEuclideanCLMMap n l).contDiff.comp (contDiff_pi' fun i ↦ contDiff_pi' fun j ↦ hM i j)

/-- Action of `M.toEuclideanLin` on the orthonormal eigenvector basis of a real Hermitian matrix
`M`. -/
theorem toEuclideanLin_eigenvectorBasis {l : ℕ} {M : Matrix (Fin l) (Fin l) ℝ}
    (hM : M.IsHermitian) (k : Fin l) :
    M.toEuclideanLin (hM.eigenvectorBasis k) =
      hM.eigenvalues k • hM.eigenvectorBasis k := by
  apply WithLp.ofLp_injective 2
  simpa only [Matrix.toLpLin_apply, WithLp.ofLp_smul] using hM.mulVec_eigenvectorBasis k

/-- Inner-product adjoint identity `⟪A u, A v⟫ = ⟪u, (Aᵀ * A) v⟫` for `Matrix.toEuclideanLin`. -/
theorem inner_toEuclideanLin_transpose_mul_self {n l : ℕ}
    (A : Matrix (Fin n) (Fin l) ℝ) (u v : EuclideanSpace ℝ (Fin l)) :
    ⟪A.toEuclideanLin u, A.toEuclideanLin v⟫_ℝ =
      ⟪u, (Aᵀ * A).toEuclideanLin v⟫_ℝ := by
  simp only [PiLp.inner_apply, Matrix.toLpLin_apply, RCLike.inner_apply, conj_trivial]
  change (A *ᵥ v.ofLp) ⬝ᵥ (A *ᵥ u.ofLp) = ((Aᵀ * A) *ᵥ v.ofLp) ⬝ᵥ u.ofLp
  rw [dotProduct_comm (A *ᵥ v.ofLp), ← Matrix.vecMul_transpose A u.ofLp,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, dotProduct_comm]

private lemma det_quartic_of_zero_cols {n l : ℕ} [NeZero l] (hn : 0 < n) {a b : ℝ} (hab : a < b)
    {A extA : ℝ → Matrix (Fin n) (Fin l) ℝ} (hBa : ((A a)ᵀ * A a).IsHermitian)
    (hext_cd : ∀ i j, ContDiff ℝ 1 (fun t ↦ extA t i j))
    (hext_eq : ∀ t ∈ Set.Icc a b, extA t = A t)
    {S : Finset (Fin l)} (hS_card : 2 ≤ S.card)
    (hS_zero : ∀ k ∈ S, hBa.eigenvalues k = 0) :
    ∃ C₂ ≥ 0, ∀ t ∈ Set.Icc 0 (min 1 (b - a)),
      ((A (a + t))ᵀ * A (a + t)).det ≤ C₂ * t ^ 4 := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  let Q : Matrix (Fin l) (Fin l) ℝ := hBa.eigenvectorUnitary
  have hQTQ : Qᵀ * Q = 1 := Matrix.mem_unitaryGroup_iff'.mp hBa.eigenvectorUnitary.2
  let C : ℝ → Matrix (Fin n) (Fin l) ℝ := fun t ↦ extA (a + t) * Q
  have hC_cd : ∀ r k, ContDiff ℝ 1 (fun t ↦ C t r k) := fun r k ↦ by
    simp only [C, Matrix.mul_apply]
    exact ContDiff.sum fun j _ ↦ ((hext_cd r j).comp (contDiff_const.add contDiff_id)).mul
      contDiff_const
  have hC0_zero : ∀ r, ∀ k ∈ S, C 0 r k = 0 := by
    intro r k hkS
    have hAa_eq : extA (a + 0) = A a := by
      rw [add_zero]; exact hext_eq a (Set.left_mem_Icc.mpr hab.le)
    have hvec_norm : ‖(A a).toEuclideanLin (hBa.eigenvectorBasis k)‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_transpose_mul_self,
        toEuclideanLin_eigenvectorBasis hBa k, hS_zero k hkS, zero_smul, inner_zero_right]
    have hvec0 : (A a).toEuclideanLin (hBa.eigenvectorBasis k) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hvec_norm)
    have hmul0 : (A a *ᵥ (hBa.eigenvectorBasis k).ofLp) r = 0 := by
      simpa only [Matrix.toLpLin_apply, WithLp.ofLp_zero, Pi.zero_apply] using
        congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v r) hvec0
    have hcol : C 0 r k = ((A a) *ᵥ (Q *ᵥ Pi.single k 1)) r := by
      simp only [C, hAa_eq, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [Pi.single_apply]
    have hQcol : Q *ᵥ Pi.single k (1 : ℝ) = ⇑(hBa.eigenvectorBasis k) := by simp [Q]
    rw [hcol, hQcol, hmul0]
  let valPair : Fin n × Fin l → ℝ := fun p ↦
    sSup ((fun t ↦ |C t p.1 p.2|) '' Set.Icc (-1) 1) +
      sSup ((fun t ↦ |deriv (fun s ↦ C s p.1 p.2) t|) '' Set.Icc (-1) 1)
  let K : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty valPair)
  have hK_pos : 0 < K := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hK_entry : ∀ r k, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |C t r k| ≤ K ∧ |deriv (fun s ↦ C s r k) t| ≤ K := fun r k t ht ↦ by
    have hb1 : BddAbove ((fun s ↦ |C s r k|) '' Set.Icc (-1 : ℝ) 1) :=
      isCompact_Icc.bddAbove_image (hC_cd r k).continuous.abs.continuousOn
    have hb2 : BddAbove ((fun s ↦ |deriv (fun u ↦ C u r k) s|) '' Set.Icc (-1 : ℝ) 1) :=
      isCompact_Icc.bddAbove_image ((hC_cd r k).continuous_deriv le_rfl).abs.continuousOn
    have hn1 : 0 ≤ sSup ((fun s ↦ |C s r k|) '' Set.Icc (-1 : ℝ) 1) :=
      (abs_nonneg _).trans (le_csSup hb1 ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩)
    have hn2 : 0 ≤ sSup ((fun s ↦ |deriv (fun u ↦ C u r k) s|) '' Set.Icc (-1 : ℝ) 1) :=
      (abs_nonneg _).trans (le_csSup hb2 ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩)
    have hsup := (Finset.le_sup' valPair (Finset.mem_univ (r, k))).trans (le_max_right 1 _)
    exact ⟨(le_csSup hb1 ⟨t, ht, rfl⟩).trans ((le_add_of_nonneg_right hn2).trans hsup),
      (le_csSup hb2 ⟨t, ht, rfl⟩).trans ((le_add_of_nonneg_left hn1).trans hsup)⟩
  let w : Fin l → ℕ := fun k ↦ if k ∈ S then 1 else 0
  have hC_bound : ∀ r k, ∀ t ∈ Set.Icc (-1 : ℝ) 1, |C t r k| ≤ K * |t| ^ w k := by
    intro r k t ht
    by_cases hkS : k ∈ S
    · have hw : w k = 1 := by simp [w, hkS]
      rw [hw, pow_one]
      have hmvt := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
        (fun s _ ↦ ((hC_cd r k).differentiable one_ne_zero s))
        (fun s hs ↦ by simpa only [Real.norm_eq_abs] using (hK_entry r k s hs).2)
        ⟨(by norm_num : (-1 : ℝ) ≤ 0), (by norm_num : (0 : ℝ) ≤ 1)⟩ ht
      simpa only [Real.norm_eq_abs, hC0_zero r k hkS, sub_zero] using hmvt
    · have hw : w k = 0 := by simp [w, hkS]
      rw [hw, pow_zero, mul_one]
      exact (hK_entry r k t ht).1
  let M : ℝ → Matrix (Fin l) (Fin l) ℝ := fun t ↦ (C t)ᵀ * C t
  have hM_entry : ∀ i j, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |M t i j| ≤ (n : ℝ) * K ^ 2 * |t| ^ (w i + w j) := by
    intro i j t ht
    simp only [M, Matrix.mul_apply, Matrix.transpose_apply]
    calc |∑ r : Fin n, C t r i * C t r j|
        ≤ ∑ r : Fin n, |C t r i * C t r j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ r : Fin n, |C t r i| * |C t r j| := by simp only [abs_mul]
      _ ≤ ∑ _r : Fin n, (K * |t| ^ w i) * (K * |t| ^ w j) :=
          Finset.sum_le_sum fun r _ ↦
            mul_le_mul (hC_bound r i t ht) (hC_bound r j t ht) (abs_nonneg _) (by positivity)
      _ = (n : ℝ) * K ^ 2 * |t| ^ (w i + w j) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, pow_add]; ring
  let C₂ : ℝ := (Nat.factorial l : ℝ) * ((n : ℝ) * K ^ 2) ^ l
  refine ⟨C₂, by positivity, fun t ht ↦ ?_⟩
  have ht_le1 : t ≤ 1 := ht.2.trans (min_le_left _ _)
  have ht_Icc : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht_le1⟩
  have ht_ba : t ≤ b - a := ht.2.trans (min_le_right _ _)
  have hat_mem : a + t ∈ Set.Icc a b := ⟨by linarith [ht.1], by linarith⟩
  have hM_eq_B : (M t).det = ((A (a + t))ᵀ * A (a + t)).det := by
    have hM_mat : M t = Qᵀ * ((A (a + t))ᵀ * A (a + t)) * Q := by
      simp only [M, C, hext_eq (a + t) hat_mem, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hM_mat, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hQTQ,
      Matrix.det_one, one_mul]
  have hdet_abs : |(M t).det| ≤ C₂ * |t| ^ 4 := by
    rw [Matrix.det_apply]
    simp only [Units.smul_def, zsmul_eq_mul]
    calc |∑ σ : Equiv.Perm (Fin l), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ i : Fin l, M t (σ i) i|
        ≤ ∑ σ : Equiv.Perm (Fin l), |((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ i : Fin l, M t (σ i) i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ σ : Equiv.Perm (Fin l), ∏ i : Fin l, |M t (σ i) i| := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [abs_mul, Finset.abs_prod]
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      _ ≤ ∑ σ : Equiv.Perm (Fin l),
            ∏ i : Fin l, ((n : ℝ) * K ^ 2 * |t| ^ (w (σ i) + w i)) := by
          refine Finset.sum_le_sum fun σ _ ↦ ?_
          have hprod_le : ∀ s : Finset (Fin l),
              ∏ i ∈ s, |M t (σ i) i| ≤
                ∏ i ∈ s, ((n : ℝ) * K ^ 2 * |t| ^ (w (σ i) + w i)) :=
            fun s ↦ by
              induction s using Finset.induction_on with
              | empty => simp
              | @insert i s hi ih =>
                rw [Finset.prod_insert hi, Finset.prod_insert hi]
                exact mul_le_mul (hM_entry (σ i) i t ht_Icc) ih
                  (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
          exact hprod_le Finset.univ
      _ = ∑ σ : Equiv.Perm (Fin l),
            ((n : ℝ) * K ^ 2) ^ l * |t| ^ (∑ i, (w (σ i) + w i)) := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
            Finset.prod_pow_eq_pow_sum]
      _ ≤ ∑ _σ : Equiv.Perm (Fin l), ((n : ℝ) * K ^ 2) ^ l * |t| ^ 4 := by
          refine Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hsum_eq : ∑ i : Fin l, (w (σ i) + w i) = 2 * S.card := by
            rw [Finset.sum_add_distrib, Equiv.sum_comp σ w, ← two_mul]
            congr 1
            simp [w]
          rw [hsum_eq]
          exact pow_le_pow_of_le_one (abs_nonneg t) (abs_le.mpr ht_Icc) (by omega)
      _ = C₂ * |t| ^ 4 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul, mul_assoc]
  rw [hM_eq_B, abs_of_nonneg ht.1] at hdet_abs
  exact (le_abs_self _).trans hdet_abs

/-- Simplicity of the zero eigenvalue of the Gram matrix `(A a)ᵀ * A a` when
`det ((A t)ᵀ * A t) = h_a ^ 2 * (t - a) ^ 2 + o((t - a) ^ 2)` at `a` with `h_a > 0`. -/
theorem simple_zero_eigenvalue_of_det_asymp {n l : ℕ} [NeZero l] (hle : l ≤ n)
    {a b : ℝ} (hab : a < b) {A extA : ℝ → Matrix (Fin n) (Fin l) ℝ}
    (hext_cd : ∀ i j, ContDiff ℝ 1 (fun t ↦ extA t i j))
    (hext_eq : ∀ t ∈ Set.Icc a b, extA t = A t)
    (ha_zero : ((A a)ᵀ * A a).det = 0)
    {h_a : ℝ} (hh_a : 0 < h_a)
    (ha_asymp : HasZeroAsympOrder (fun t ↦ ((A t)ᵀ * A t).det) a 2 (h_a ^ 2)
      (Set.Icc a b)) :
    let hBa : ((A a)ᵀ * A a).IsHermitian :=
      Matrix.conjTranspose_eq_transpose_of_trivial (A a) ▸
        Matrix.isHermitian_conjTranspose_mul_self (A a)
    hBa.eigenvalues₀
        ⟨l - 1, (Nat.sub_lt (NeZero.pos l) one_pos).trans_eq (Fintype.card_fin l).symm⟩ = 0 ∧
      ∀ i : Fin (Fintype.card (Fin l)), i.val < l - 1 → hBa.eigenvalues₀ i ≠ 0 := by
  classical
  intro hBa
  have hn_pos : 0 < n := lt_of_lt_of_le (NeZero.pos l) hle
  have hl_pos : 0 < l := NeZero.pos l
  have hl_last : l - 1 < Fintype.card (Fin l) :=
    (Nat.sub_lt hl_pos one_pos).trans_eq (Fintype.card_fin l).symm
  have hpsd_a : ((A a)ᵀ * A a).PosSemidef := posSemidef_transpose_mul_self_rect (A a)
  let e : Fin (Fintype.card (Fin l)) ≃ Fin l :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin l)))
  have hlast_zero : hBa.eigenvalues₀ ⟨l - 1, hl_last⟩ = 0 := by
    have hprod_zero : ∏ i : Fin l, hBa.eigenvalues i = 0 := by
      have hd := hBa.det_eq_prod_eigenvalues
      rw [ha_zero] at hd
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using hd.symm
    obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.mp hprod_zero
    have hjk : hBa.eigenvalues₀ (e.symm k) = 0 := by
      rw [← hBa.eigenvalues_apply_equivOfCardEq (e.symm k)]
      simpa [e] using hk
    have hlt_l : (e.symm k).val < l := lt_of_lt_of_eq (e.symm k).isLt (Fintype.card_fin l)
    have hle_last : hBa.eigenvalues₀ ⟨l - 1, hl_last⟩ ≤ hBa.eigenvalues₀ (e.symm k) :=
      hBa.eigenvalues₀_antitone (by change (e.symm k).val ≤ l - 1; omega)
    exact le_antisymm (hle_last.trans hjk.le) (hpsd_a.eigenvalues₀_nonneg ⟨l - 1, hl_last⟩)
  refine ⟨hlast_zero, fun i₀ hi₀ hzero_i₀ ↦ ?_⟩
  let k₁ : Fin l := e i₀
  let k₂ : Fin l := e ⟨l - 1, hl_last⟩
  have hk_ne : k₁ ≠ k₂ := fun h ↦ by
    have : i₀.val = l - 1 := congrArg Fin.val (e.injective h)
    omega
  let S : Finset (Fin l) := Finset.univ.filter (fun k ↦ hBa.eigenvalues k = 0)
  have hk₁_S : k₁ ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by simpa [k₁, e] using hzero_i₀⟩
  have hk₂_S : k₂ ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by simpa [k₂, e] using hlast_zero⟩
  have hS_card : 2 ≤ S.card := by
    have hsub : ({k₁, k₂} : Finset (Fin l)) ⊆ S := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact hk₁_S
      · rw [Finset.mem_singleton.mp hx2]; exact hk₂_S
    exact (Finset.card_pair hk_ne) ▸ Finset.card_le_card hsub
  obtain ⟨C₂, hC₂_nn, hM_det⟩ := det_quartic_of_zero_cols hn_pos hab hBa hext_cd hext_eq hS_card
    (fun k hkS ↦ (Finset.mem_filter.mp hkS).2)
  have hasymp_abs := hasAbsZeroAsympOrder_of_hasZeroAsympOrder_nonneg_on_Icc hab
    (Set.left_mem_Icc.mpr hab.le) (fun t _ ↦ det_transpose_mul_self_nonneg (A t))
    (pow_ne_zero 2 hh_a.ne') ha_asymp
  rw [abs_of_pos (pow_pos hh_a 2)] at hasymp_abs
  obtain ⟨L_low, hL_pos, δ_low, hδ_low_pos, h_low⟩ :=
    hasymp_abs.eventually_ge_const_mul_abs_pow (pow_pos hh_a 2)
  have hsqrt_pos : 0 < Real.sqrt (L_low / (C₂ + 1)) :=
    Real.sqrt_pos.mpr (div_pos hL_pos (by positivity))
  let t₀ : ℝ := (1 / 2 : ℝ) * min (min 1 (b - a)) (min δ_low (Real.sqrt (L_low / (C₂ + 1))))
  have ht₀_pos : 0 < t₀ := by positivity
  have ht₀_le_min : t₀ ≤ min 1 (b - a) := by
    have h1 := mul_le_mul_of_nonneg_left (min_le_left (min 1 (b - a))
      (min δ_low (Real.sqrt (L_low / (C₂ + 1))))) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    change t₀ ≤ (1 / 2 : ℝ) * min 1 (b - a) at h1
    have h2 : (0 : ℝ) ≤ min 1 (b - a) := le_min zero_le_one (sub_nonneg.mpr hab.le)
    linarith
  have ht₀_lt_δ : t₀ < δ_low := by
    have h1 : t₀ ≤ (1 / 2 : ℝ) * δ_low :=
      mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
    linarith
  have ht₀_sq_lt : t₀ ^ 2 < L_low / (C₂ + 1) := by
    have h1 : t₀ ≤ (1 / 2 : ℝ) * Real.sqrt (L_low / (C₂ + 1)) :=
      mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
    have hsq : t₀ ^ 2 < (Real.sqrt (L_low / (C₂ + 1))) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) ht₀_pos.le two_ne_zero
    rwa [Real.sq_sqrt (div_nonneg hL_pos.le (by positivity))] at hsq
  have hat_mem : a + t₀ ∈ Set.Icc a b :=
    ⟨by linarith, by linarith [ht₀_le_min.trans (min_le_right 1 (b - a))]⟩
  have hlow_at : L_low * t₀ ^ 2 ≤ ((A (a + t₀))ᵀ * A (a + t₀)).det := by
    simpa [abs_of_pos ht₀_pos] using
      h_low (a + t₀) hat_mem (by simpa [abs_of_pos ht₀_pos] using ht₀_lt_δ)
  have hup_at : ((A (a + t₀))ᵀ * A (a + t₀)).det ≤ C₂ * t₀ ^ 4 :=
    hM_det t₀ ⟨ht₀_pos.le, ht₀_le_min⟩
  have h_div : L_low ≤ C₂ * t₀ ^ 2 := by nlinarith [pow_pos ht₀_pos 2]
  have hC₂1_pos : (0 : ℝ) < C₂ + 1 := by positivity
  have h_strict : C₂ * t₀ ^ 2 < L_low := by
    calc C₂ * t₀ ^ 2 < (C₂ + 1) * t₀ ^ 2 := by nlinarith [pow_pos ht₀_pos 2]
      _ < (C₂ + 1) * (L_low / (C₂ + 1)) := mul_lt_mul_of_pos_left ht₀_sq_lt hC₂1_pos
      _ = L_low := mul_div_cancel₀ _ hC₂1_pos.ne'
  linarith

end SpectralRegularity

/-! ### 3. Implicit Function Continuation of a Simple Zero Eigenpair -/

section ImplicitEigenpair

private lemma ker_orth_of_simple_zero {l : ℕ} [NeZero l] {M : Matrix (Fin l) (Fin l) ℝ}
    (hM : M.IsHermitian)
    (hne : ∀ i : Fin (Fintype.card (Fin l)), i.val < l - 1 → hM.eigenvalues₀ i ≠ 0)
    {u : EuclideanSpace ℝ (Fin l)} (hu_ker : M.toEuclideanLin u = 0)
    (hu_orth : ⟪hM.eigenvectorBasis
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin l)))
          ⟨l - 1, (Nat.sub_lt (NeZero.pos l) one_pos).trans_eq (Fintype.card_fin l).symm⟩),
      u⟫_ℝ = 0) :
    u = 0 := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin l)))
  let hl_last : l - 1 < Fintype.card (Fin l) :=
    (Nat.sub_lt (NeZero.pos l) one_pos).trans_eq (Fintype.card_fin l).symm
  apply hM.eigenvectorBasis.repr.injective
  ext k
  rw [map_zero, PiLp.zero_apply, hM.eigenvectorBasis.repr_apply_apply]
  rcases eq_or_ne k (e ⟨l - 1, hl_last⟩) with rfl | hki
  · exact hu_orth
  · have hk_lt : (e.symm k).val < l - 1 := by
      have hne_symm : e.symm k ≠ ⟨l - 1, hl_last⟩ := fun h ↦ hki (by simpa using congrArg e h)
      have hval_ne : (e.symm k).val ≠ l - 1 := fun h ↦ hne_symm (Fin.ext h)
      have hlt : (e.symm k).val < l := lt_of_lt_of_eq (e.symm k).isLt (Fintype.card_fin l)
      omega
    have hk_eig_ne : hM.eigenvalues k ≠ 0 := by
      rw [← e.apply_symm_apply k, hM.eigenvalues_apply_equivOfCardEq (e.symm k)]
      exact hne (e.symm k) hk_lt
    have hmul0 : hM.eigenvalues k * ⟪hM.eigenvectorBasis k, u⟫_ℝ = 0 := by
      calc hM.eigenvalues k * ⟪hM.eigenvectorBasis k, u⟫_ℝ
          = ⟪M.toEuclideanLin (hM.eigenvectorBasis k), u⟫_ℝ := by
              rw [toEuclideanLin_eigenvectorBasis hM k, real_inner_smul_left]
        _ = ⟪hM.eigenvectorBasis k, M.toEuclideanLin u⟫_ℝ :=
            (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM) (hM.eigenvectorBasis k) u
        _ = 0 := by rw [hu_ker, inner_zero_right]
    exact (mul_eq_zero.mp hmul0).resolve_left hk_eig_ne

/-- $C^1$ local continuation of a simple zero eigenpair `(λ(t), q(t))` of a $C^1$ matrix family
`extB` near `a`, with `λ(a) = 0`, `q(a)` equal to the `(l - 1)`-th sorted eigenvector, and
`‖q(t)‖ = 1` on an open neighborhood `U` of `a`. -/
theorem exists_implicit_eigenpair_of_simple_zero {l : ℕ} [NeZero l] {a : ℝ}
    {extB : ℝ → Matrix (Fin l) (Fin l) ℝ}
    (hextB_cd : ∀ i j, ContDiff ℝ 1 (fun t ↦ extB t i j))
    (hBa : (extB a).IsHermitian)
    (hlast_zero : hBa.eigenvalues₀
      ⟨l - 1, (Nat.sub_lt (NeZero.pos l) one_pos).trans_eq (Fintype.card_fin l).symm⟩ = 0)
    (hne_init : ∀ i : Fin (Fintype.card (Fin l)), i.val < l - 1 → hBa.eigenvalues₀ i ≠ 0) :
    ∃ (U : Set ℝ) (lam : ℝ → ℝ) (q : ℝ → EuclideanSpace ℝ (Fin l)),
      IsOpen U ∧ a ∈ U ∧ ContDiffOn ℝ 1 lam U ∧ ContDiffOn ℝ 1 q U ∧
        lam a = 0 ∧
        q a = hBa.eigenvectorBasis
          (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin l)))
            ⟨l - 1, (Nat.sub_lt (NeZero.pos l) one_pos).trans_eq (Fintype.card_fin l).symm⟩) ∧
        ∀ t ∈ U, (extB t).toEuclideanLin (q t) = lam t • q t ∧ ‖q t‖ = 1 := by
  classical
  let hl_last : l - 1 < Fintype.card (Fin l) :=
    (Nat.sub_lt (NeZero.pos l) one_pos).trans_eq (Fintype.card_fin l).symm
  let e : Fin (Fintype.card (Fin l)) ≃ Fin l :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin l)))
  let i_last : Fin l := e ⟨l - 1, hl_last⟩
  let v₀ : EuclideanSpace ℝ (Fin l) := hBa.eigenvectorBasis i_last
  have hv₀_norm : ‖v₀‖ = 1 := hBa.eigenvectorBasis.norm_eq_one i_last
  have hi_last_eig : hBa.eigenvalues i_last = 0 := by simpa [i_last, e] using hlast_zero
  have hv₀_ker : (extB a).toEuclideanLin v₀ = 0 := by
    rw [toEuclideanLin_eigenvectorBasis hBa i_last, hi_last_eig, zero_smul]
  let E₂ := ℝ × EuclideanSpace ℝ (Fin l)
  let G := EuclideanSpace ℝ (Fin l) × ℝ
  let extB_CLM : ℝ → (EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin l)) :=
    fun t ↦ LinearMap.toContinuousLinearMap (extB t).toEuclideanLin
  have hextB_CLM_cd : ContDiff ℝ 1 extB_CLM := contDiff_toEuclideanCLM_rect hextB_cd
  let F : ℝ × E₂ → G := fun p ↦
    (extB_CLM p.1 p.2.2 - p.2.1 • p.2.2, (1 / 2 : ℝ) * (‖p.2.2‖ ^ 2 - 1))
  have hF_cd : ContDiff ℝ 1 F := by
    have h1 : ContDiff ℝ 1 (fun p : ℝ × E₂ ↦ extB_CLM p.1 p.2.2) :=
      (hextB_CLM_cd.comp contDiff_fst).clm_apply (contDiff_snd.comp contDiff_snd)
    have h2 : ContDiff ℝ 1 (fun p : ℝ × E₂ ↦ p.2.1 • p.2.2) :=
      (contDiff_fst.comp contDiff_snd).smul (contDiff_snd.comp contDiff_snd)
    have h3 : ContDiff ℝ 1 (fun p : ℝ × E₂ ↦ (1 / 2 : ℝ) * (‖p.2.2‖ ^ 2 - 1)) :=
      contDiff_const.mul (((contDiff_norm_sq ℝ).comp (contDiff_snd.comp contDiff_snd)).sub
        contDiff_const)
    exact (h1.sub h2).prodMk h3
  let u₀ : ℝ × E₂ := (a, (0, v₀))
  have hFu₀ : F u₀ = (0, 0) := by
    ext i
    · simp only [F, u₀, extB_CLM, LinearMap.coe_toContinuousLinearMap', zero_smul, sub_zero,
        hv₀_ker, PiLp.zero_apply]
    · simp [F, u₀, hv₀_norm]
  let L_lin : E₂ →ₗ[ℝ] G :=
    { toFun := fun dq ↦ ((extB a).toEuclideanLin dq.2 - dq.1 • v₀, ⟪v₀, dq.2⟫_ℝ)
      map_add' := fun x y ↦ Prod.ext
        (by
          change (extB a).toEuclideanLin (x.2 + y.2) - (x.1 + y.1) • v₀ =
            ((extB a).toEuclideanLin x.2 - x.1 • v₀) +
              ((extB a).toEuclideanLin y.2 - y.1 • v₀)
          rw [map_add, add_smul]
          abel)
        (by
          change ⟪v₀, x.2 + y.2⟫_ℝ = ⟪v₀, x.2⟫_ℝ + ⟪v₀, y.2⟫_ℝ
          rw [inner_add_right])
      map_smul' := fun c x ↦ Prod.ext
        (by
          change (extB a).toEuclideanLin (c • x.2) - (c * x.1) • v₀ =
            c • ((extB a).toEuclideanLin x.2 - x.1 • v₀)
          rw [map_smul, smul_sub, mul_smul])
        (by
          change ⟪v₀, c • x.2⟫_ℝ = c * ⟪v₀, x.2⟫_ℝ
          rw [inner_smul_right]) }
  let L : E₂ →L[ℝ] G := L_lin.toContinuousLinearMap
  have hF_slice_deriv : HasFDerivAt (fun y : E₂ ↦ F (a, y)) L (0, v₀) := by
    have h1 : HasFDerivAt (fun y : E₂ ↦ extB_CLM a y.2)
        ((extB_CLM a).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin l)))) (0, v₀) :=
      (extB_CLM a).hasFDerivAt.comp (0, v₀) hasFDerivAt_snd
    have h2 : HasFDerivAt (fun y : E₂ ↦ y.1 • y.2)
        ((0 : ℝ) • ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin l)) +
          (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin l))).smulRight v₀) (0, v₀) := by
      have hf1 : HasFDerivAt (fun y : E₂ ↦ y.1)
          (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin l))) (0, v₀) := hasFDerivAt_fst
      have hf2 : HasFDerivAt (fun y : E₂ ↦ y.2)
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin l))) (0, v₀) := hasFDerivAt_snd
      exact hf1.smul hf2
    have h3 : HasFDerivAt (fun y : E₂ ↦ (1 / 2 : ℝ) * (‖y.2‖ ^ 2 - 1))
        ((innerSL ℝ v₀).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin l))))
        (0, v₀) := by
      have hnsq := (hasStrictFDerivAt_norm_sq v₀).hasFDerivAt
      have hsnd : HasFDerivAt (fun y : E₂ ↦ y.2)
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin l))) (0, v₀) := hasFDerivAt_snd
      have hsq : HasFDerivAt (fun y : E₂ ↦ ‖y.2‖ ^ 2 - 1)
          ((2 • innerSL ℝ v₀).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin l))))
          (0, v₀) := (hnsq.comp (0, v₀) hsnd).sub_const 1
      have hmul := hsq.const_mul (1 / 2 : ℝ)
      have hclm : (1 / 2 : ℝ) • ((2 • innerSL ℝ v₀).comp
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin l)))) =
          (innerSL ℝ v₀).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin l))) := by
        apply ContinuousLinearMap.ext
        rintro ⟨dlam, dq⟩
        simp [two_smul]
        ring
      rwa [hclm] at hmul
    convert (h1.sub h2).prodMk h3 using 1
    apply ContinuousLinearMap.ext
    rintro ⟨dlam, dq⟩
    change L (dlam, dq) =
      (((extB_CLM a).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin l))) -
          ((0 : ℝ) • ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin l)) +
            (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin l))).smulRight v₀)) (dlam, dq),
        ((innerSL ℝ v₀).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin l)))) (dlam, dq))
    apply Prod.ext <;> simp [L, L_lin, extB_CLM]
  have hF_inr_eq : fderiv ℝ F u₀ ∘L ContinuousLinearMap.inr ℝ ℝ E₂ = L := by
    have hF_at : HasFDerivAt F (fderiv ℝ F u₀) u₀ :=
      (hF_cd.differentiable one_ne_zero u₀).hasFDerivAt
    have hinr : HasFDerivAt (fun y : E₂ ↦ (a, y)) (ContinuousLinearMap.inr ℝ ℝ E₂) (0, v₀) :=
      (hasFDerivAt_const a (0, v₀)).prodMk (hasFDerivAt_id (0, v₀))
    exact (hF_at.comp (0, v₀) hinr).unique hF_slice_deriv
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro ⟨dlam, dq⟩ hL0
    have h1 : (extB a).toEuclideanLin dq = dlam • v₀ := sub_eq_zero.mp (congrArg Prod.fst hL0)
    have h2 : ⟪v₀, dq⟫_ℝ = 0 := congrArg Prod.snd hL0
    have hdlam : dlam = 0 := by
      have hinner : dlam * ‖v₀‖ ^ 2 = 0 := by
        calc dlam * ‖v₀‖ ^ 2
            = ⟪v₀, dlam • v₀⟫_ℝ := by rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
          _ = ⟪v₀, (extB a).toEuclideanLin dq⟫_ℝ := by rw [h1]
          _ = ⟪(extB a).toEuclideanLin v₀, dq⟫_ℝ :=
              ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hBa) v₀ dq).symm
          _ = 0 := by rw [hv₀_ker, inner_zero_left]
      rw [hv₀_norm, one_pow, mul_one] at hinner
      exact hinner
    exact Prod.ext hdlam (ker_orth_of_simple_zero hBa hne_init (by simpa [hdlam] using h1) h2)
  have hL_inv : (fderiv ℝ F u₀ ∘L ContinuousLinearMap.inr ℝ ℝ E₂).IsInvertible := by
    rw [hF_inr_eq]
    have hdim : Module.finrank ℝ E₂ = Module.finrank ℝ G := by simp [E₂, G, add_comm]
    have hbij : Function.Bijective L.toLinearMap :=
      ⟨hL_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hL_inj⟩
    exact ⟨(LinearEquiv.ofBijective L.toLinearMap hbij).toContinuousLinearEquivOfContinuous
      L.continuous, rfl⟩
  obtain ⟨U₀, hU₀_open, haU₀, hψ_cd⟩ :=
    hF_cd.contDiffOn.exists_isOpen_contDiffOn_implicitFunction isOpen_univ (Set.mem_univ u₀)
      one_ne_zero hL_inv
  let ψ :=
    ((hF_cd.contDiffOn.contDiffAt (isOpen_univ.mem_nhds (Set.mem_univ u₀))).implicitFunction
      one_ne_zero hL_inv)
  have hψ_at_a : ψ a = (0, v₀) :=
    ContDiffAt.implicitFunction_apply_self _ one_ne_zero hL_inv
  have hψ_eq : ∀ᶠ t in 𝓝 a, F (t, ψ t) = (0, 0) := by
    simpa [hFu₀] using ContDiffAt.eventually_apply_implicitFunction
      (hF_cd.contDiffOn.contDiffAt (isOpen_univ.mem_nhds (Set.mem_univ u₀))) one_ne_zero hL_inv
  obtain ⟨V, hV_sub, hV_open, haV⟩ := mem_nhds_iff.mp hψ_eq
  refine ⟨V ∩ U₀, fun t ↦ (ψ t).1, fun t ↦ (ψ t).2, hV_open.inter hU₀_open, ⟨haV, haU₀⟩,
    (hψ_cd.mono Set.inter_subset_right).fst, (hψ_cd.mono Set.inter_subset_right).snd,
    congrArg Prod.fst hψ_at_a, congrArg Prod.snd hψ_at_a, fun t ht ↦ ?_⟩
  have hF0 : F (t, ψ t) = (0, 0) := hV_sub ht.1
  refine ⟨sub_eq_zero.mp (congrArg Prod.fst hF0), ?_⟩
  have h2 : (1 / 2 : ℝ) * (‖(ψ t).2‖ ^ 2 - 1) = 0 := congrArg Prod.snd hF0
  have hsq : ‖(ψ t).2‖ ^ 2 = 1 := by linarith
  exact (sq_eq_sq₀ (norm_nonneg (ψ t).2) zero_le_one).mp (by simpa using hsq)

end ImplicitEigenpair

end Papers.arxiv_2512_22053
