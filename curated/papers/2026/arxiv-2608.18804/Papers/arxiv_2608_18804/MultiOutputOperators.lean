module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Haotian, Xinquan Shao, Liu Shuai,
   "Simple Verification and Implementation of Observer Error Dynamics Linearization: A Pascal's
   Triangle--Hessian Matrix Criterion", arXiv:2608.18804 (v1), https://arxiv.org/abs/2608.18804.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18804.Defs
public import Papers.arxiv_2608_18804.SingleOutputOperators

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Data.Nat.Choose.Basic

/-!
# Multi-Output Total Derivative Calculus and Necessity of Theorem 3

Formalizes Lemma 4 (`lem:D-multi` and `2order`) and the necessity direction of Theorem 3
(`thm:PHm`) in `FMCF_arXiv.tex` §4 for multi-output nonlinear systems with equal observability
indices `v` (`n = ω * v`):

- `block_div_eq`, `block_mod_eq`: block-index quotient and offset remainder identities for
  Kronecker state indices `v * a + r` (needed across `MultiOutputOperators`, `MultiOutputMain`,
  and `MultiOutputOcf`).
- `multiSectionEmbed_of_mod_ne_zero`, `multiOutputProj_multiSectionEmbed`,
  `contDiff_multiSectionEmbed`, `contDiff_multiOutputProj`: coordinate section embedding and
  projection calculus.
- `contDiff_multiTotalDerivOp`, `contDiff_iterMultiTotalDeriv`: smoothness preservation under
  the multi-output total derivative operator `D^m`.
- `partialCoord_iterMultiTotalDeriv`, `secondPartialCoord_iterMultiTotalDeriv`: Lemma 4
  (`lem:D-multi` and `2order`), computing first- and second-order coordinate derivatives of
  `D^m F(x_1)` in multi-output observer coordinates.
- `satisfiesMultiPascalHessian_of_fms`: necessity direction of Theorem 3 (`thm:PHm`).

## Source correspondence

- `FMCF_arXiv.tex` §4 (`fms:mo`, `lem:D-multi`, `2order`, `FMS-MO`, `PH:MO`, `thm:PHm`).
-/

public section

namespace Papers.arxiv_2608_18804

open scoped Matrix

/-! ### Block-Index and Section-Embedding Helpers -/

/-- Block start index `v * a` lies strictly below `ω * v` when `0 < v` and `a < ω`. -/
theorem block_start_lt {ω v : ℕ} (hv : 0 < v) {a : ℕ} (ha : a < ω) :
    v * a < ω * v := by
  calc v * a
      < v * (a + 1) := Nat.lt_add_of_pos_right hv
    _ ≤ v * ω := Nat.mul_le_mul_left v ha
    _ = ω * v := Nat.mul_comm v ω

/-- Block-offset index `v * a + r` lies strictly below `ω * v` when `a < ω` and `r < v`. -/
theorem block_offset_lt {ω v : ℕ} {a r : ℕ} (ha : a < ω) (hr : r < v) :
    v * a + r < ω * v := by
  calc v * a + r
      < v * a + v := by omega
    _ = v * (a + 1) := by ring
    _ ≤ v * ω := Nat.mul_le_mul_left v ha
    _ = ω * v := Nat.mul_comm v ω

/-- Quotient `(v * a + r) / v` recovers the block index `a` when `0 < v` and `r < v`. -/
theorem block_div_eq {v a r : ℕ} (hv : 0 < v) (hr : r < v) :
    (v * a + r) / v = a := by
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ hv, Nat.div_eq_of_lt hr, Nat.zero_add]

/-- Remainder `(v * a + r) % v` recovers the within-block offset `r` when `r < v`. -/
theorem block_mod_eq {v r : ℕ} (a : ℕ) (hr : r < v) :
    (v * a + r) % v = r := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

private theorem contDiff_coord_proj {n : ℕ} (i : Fin n) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : Fin n → ℝ ↦ x i) :=
  contDiff_pi.mp contDiff_id i

/-- Off-section coordinates (`i % v ≠ 0`) vanish under `multiSectionEmbed`. -/
theorem multiSectionEmbed_of_mod_ne_zero {ω v : ℕ} (hv : 0 < v) (y : Fin ω → ℝ)
    {i : Fin (ω * v)} (hi : i.val % v ≠ 0) :
    multiSectionEmbed ω v hv y i = 0 := by
  rw [multiSectionEmbed_apply]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hi

/-- `multiOutputProj` is a left inverse to `multiSectionEmbed`. -/
theorem multiOutputProj_multiSectionEmbed {ω v : ℕ} (hv : 0 < v) (y : Fin ω → ℝ) :
    multiOutputProj ω v hv (multiSectionEmbed ω v hv y) = y := by
  ext a
  rw [multiOutputProj_apply, multiSectionEmbed_blockStart]

/-- `multiSectionEmbed` is globally `C^∞`. -/
theorem contDiff_multiSectionEmbed (ω v : ℕ) (hv : 0 < v) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (multiSectionEmbed ω v hv) := by
  rw [contDiff_pi]
  intro i
  by_cases hmod : i.val % v = 0
  · have hfun : (fun y : Fin ω → ℝ ↦ multiSectionEmbed ω v hv y i) =
        fun y ↦ y ⟨i.val / v, (Nat.div_lt_iff_lt_mul hv).mpr i.isLt⟩ := by
      ext y
      rw [multiSectionEmbed_apply]
      exact ite_eq_left_iff.mpr fun h ↦ absurd hmod h
    rw [hfun]
    exact contDiff_coord_proj _
  · have hfun : (fun y : Fin ω → ℝ ↦ multiSectionEmbed ω v hv y i) = fun _ ↦ 0 := by
      ext y
      exact multiSectionEmbed_of_mod_ne_zero hv y hmod
    rw [hfun]
    exact contDiff_const

/-- `multiOutputProj` is globally `C^∞`. -/
theorem contDiff_multiOutputProj (ω v : ℕ) (hv : 0 < v) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (multiOutputProj ω v hv) := by
  rw [contDiff_pi]
  intro a
  have hfun : (fun x : Fin (ω * v) → ℝ ↦ multiOutputProj ω v hv x a) =
      fun x ↦ x ⟨v * a.val, block_start_lt hv a.isLt⟩ := by
    ext x
    rw [multiOutputProj_apply]
  rw [hfun]
  exact contDiff_coord_proj _

/-! ### Smoothness and Coordinate Calculus of `multiTotalDerivOp` -/

/-- The multi-output total derivative operator preserves `C^∞` smoothness. -/
theorem contDiff_multiTotalDerivOp (ω v : ℕ) {g : (Fin (ω * v) → ℝ) → ℝ}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (multiTotalDerivOp ω v g) := by
  have hfun : multiTotalDerivOp ω v g = fun x ↦
      ∑ a : Fin ω, ∑ l : Fin (v - 1),
        x ⟨v * a.val + l.val + 1,
          block_offset_lt (r := l.val + 1) a.isLt (by have := l.isLt; omega)⟩ *
          partialCoord ⟨v * a.val + l.val,
            block_offset_lt (r := l.val) a.isLt (by have := l.isLt; omega)⟩ g x :=
    funext fun x ↦ multiTotalDerivOp_def ω v g x
  rw [hfun]
  refine ContDiff.sum fun a _ ↦ ContDiff.sum fun l _ ↦ ?_
  exact (contDiff_coord_proj _).mul (contDiff_partialCoord hg _)

/-- Iterated multi-output total derivatives preserve `C^∞` smoothness. -/
theorem contDiff_iterMultiTotalDeriv (ω v m : ℕ) {g : (Fin (ω * v) → ℝ) → ℝ}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (iterMultiTotalDeriv ω v m g) := by
  induction m with
  | zero =>
    rw [iterMultiTotalDeriv_zero]
    exact hg
  | succ m ih =>
    rw [iterMultiTotalDeriv_succ]
    exact contDiff_multiTotalDerivOp ω v ih

private theorem partialCoord_coord {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) :
    partialCoord i (fun y : Fin n → ℝ ↦ y j) x = if j = i then 1 else 0 := by
  rw [partialCoord_def]
  have hd : HasFDerivAt (fun y : Fin n → ℝ ↦ y j) (ContinuousLinearMap.proj j) x :=
    ((contDiff_coord_proj j).contDiffAt.differentiableAt (by simp)).hasFDerivAt.congr_fderiv
      (hasFDerivAt_apply j x).fderiv
  rw [hd.fderiv]
  simp [Pi.single_apply]

private theorem partialCoord_mul {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (i : Fin n) (x : Fin n → ℝ) :
    partialCoord i (fun y ↦ f y * g y) x =
      partialCoord i f x * g x + f x * partialCoord i g x := by
  rw [partialCoord_def, partialCoord_def, partialCoord_def]
  have h1 : HasFDerivAt f (fderiv ℝ f x) x :=
    (hf.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt g (fderiv ℝ g x) x :=
    (hg.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have hd : HasFDerivAt (fun y ↦ f y * g y) (f x • fderiv ℝ g x + g x • fderiv ℝ f x) x :=
    h1.mul h2
  rw [hd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private theorem multiTotalDerivOp_sum (ω v : ℕ) {ι : Type*} (s : Finset ι)
    (f : ι → (Fin (ω * v) → ℝ) → ℝ)
    (hf : ∀ u ∈ s, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f u))
    (x : Fin (ω * v) → ℝ) :
    multiTotalDerivOp ω v (fun y ↦ ∑ u ∈ s, f u y) x =
      ∑ u ∈ s, multiTotalDerivOp ω v (f u) x := by
  rw [multiTotalDerivOp_def]
  simp_rw [partialCoord_finset_sum s hf, Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := s)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [multiTotalDerivOp_def]

private theorem multiTotalDerivOp_smul (ω v : ℕ) (c : ℝ) {g : (Fin (ω * v) → ℝ) → ℝ}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (x : Fin (ω * v) → ℝ) :
    multiTotalDerivOp ω v (fun y ↦ c * g y) x = c * multiTotalDerivOp ω v g x := by
  rw [multiTotalDerivOp_def, multiTotalDerivOp_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [partialCoord_smul hg c]
  ring

private theorem iterMultiTotalDeriv_zero_fun (ω v m : ℕ) :
    iterMultiTotalDeriv ω v m (fun _ : Fin (ω * v) → ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 := by
  induction m with
  | zero => rw [iterMultiTotalDeriv_zero]
  | succ m ih =>
    ext x
    rw [iterMultiTotalDeriv_succ, ih, multiTotalDerivOp_def]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
    rw [partialCoord_zero, mul_zero]

private theorem partialCoord_multiTotalDerivOp (ω v : ℕ) (hv : 0 < v)
    {g : (Fin (ω * v) → ℝ) → ℝ} (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
    (i : Fin (ω * v)) (x : Fin (ω * v) → ℝ) :
    partialCoord i (multiTotalDerivOp ω v g) x =
      multiTotalDerivOp ω v (partialCoord i g) x +
        if 0 < i.val % v then partialCoord ⟨i.val - 1, by omega⟩ g x else 0 := by
  have hfun : multiTotalDerivOp ω v g = fun y ↦
      ∑ a : Fin ω, ∑ l : Fin (v - 1),
        y ⟨v * a.val + l.val + 1,
          block_offset_lt (r := l.val + 1) a.isLt (by have := l.isLt; omega)⟩ *
          partialCoord ⟨v * a.val + l.val,
            block_offset_lt (r := l.val) a.isLt (by have := l.isLt; omega)⟩ g y :=
    funext fun y ↦ multiTotalDerivOp_def ω v g y
  rw [hfun, partialCoord_finset_sum Finset.univ
    (fun a _ ↦ ContDiff.sum fun l _ ↦ (contDiff_coord_proj _).mul (contDiff_partialCoord hg _)) i x]
  have hsum_l : ∀ a : Fin ω,
      partialCoord i (fun y ↦ ∑ l : Fin (v - 1),
        y ⟨v * a.val + l.val + 1,
          block_offset_lt (r := l.val + 1) a.isLt (by have := l.isLt; omega)⟩ *
          partialCoord ⟨v * a.val + l.val,
            block_offset_lt (r := l.val) a.isLt (by have := l.isLt; omega)⟩ g y) x =
      ∑ l : Fin (v - 1), partialCoord i (fun y ↦
        y ⟨v * a.val + l.val + 1,
          block_offset_lt (r := l.val + 1) a.isLt (by have := l.isLt; omega)⟩ *
          partialCoord ⟨v * a.val + l.val,
            block_offset_lt (r := l.val) a.isLt (by have := l.isLt; omega)⟩ g y) x := fun a ↦
    partialCoord_finset_sum Finset.univ
      (fun l _ ↦ (contDiff_coord_proj _).mul (contDiff_partialCoord hg _)) i x
  have hterm : ∀ (a : Fin ω) (l : Fin (v - 1)),
      partialCoord i (fun y ↦
        y ⟨v * a.val + l.val + 1,
          block_offset_lt (r := l.val + 1) a.isLt (by have := l.isLt; omega)⟩ *
          partialCoord ⟨v * a.val + l.val,
            block_offset_lt (r := l.val) a.isLt (by have := l.isLt; omega)⟩ g y) x =
        x ⟨v * a.val + l.val + 1,
          block_offset_lt (r := l.val + 1) a.isLt (by have := l.isLt; omega)⟩ *
          partialCoord ⟨v * a.val + l.val,
            block_offset_lt (r := l.val) a.isLt (by have := l.isLt; omega)⟩
            (partialCoord i g) x +
        (if (⟨v * a.val + l.val + 1,
          block_offset_lt (r := l.val + 1) a.isLt
            (by have := l.isLt; omega)⟩ : Fin (ω * v)) = i then
          partialCoord ⟨v * a.val + l.val,
            block_offset_lt (r := l.val) a.isLt (by have := l.isLt; omega)⟩ g x
        else 0) := by
    intro a l
    rw [partialCoord_mul (contDiff_coord_proj _) (contDiff_partialCoord hg _) i x,
      partialCoord_coord]
    have hcomm : partialCoord i
        (partialCoord ⟨v * a.val + l.val,
          block_offset_lt (r := l.val) a.isLt (by have := l.isLt; omega)⟩ g) x =
        partialCoord ⟨v * a.val + l.val,
          block_offset_lt (r := l.val) a.isLt (by have := l.isLt; omega)⟩
          (partialCoord i g) x := by
      rw [← secondPartialCoord_def, ← secondPartialCoord_def, partialCoord_comm hg]
    rw [hcomm]
    split_ifs <;> ring
  simp only [hsum_l, hterm, Finset.sum_add_distrib]
  rw [← multiTotalDerivOp_def]
  congr 1
  by_cases hi : 0 < i.val % v
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]
    have ha_lt : i.val / v < ω := (Nat.div_lt_iff_lt_mul hv).mpr i.isLt
    have hl_lt : i.val % v - 1 < v - 1 := by
      have hmod_lt : i.val % v < v := Nat.mod_lt _ hv
      omega
    let a₀ : Fin ω := ⟨i.val / v, ha_lt⟩
    let l₀ : Fin (v - 1) := ⟨i.val % v - 1, hl_lt⟩
    have hlt_l0 : l₀.val + 1 < v := by
      have := l₀.isLt
      omega
    rw [Finset.sum_eq_single a₀, Finset.sum_eq_single l₀]
    · have hid : (⟨v * a₀.val + l₀.val + 1, block_offset_lt a₀.isLt hlt_l0⟩ :
          Fin (ω * v)) = i := by
        ext
        have hdm := Nat.div_add_mod i.val v
        dsimp [a₀, l₀]
        omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hid h]
      congr 1
      ext
      have hdm := Nat.div_add_mod i.val v
      dsimp [a₀, l₀]
      omega
    · intro l _ hl_ne
      refine ite_eq_right_iff.mpr fun hid ↦ ?_
      exfalso
      apply hl_ne
      ext
      have hval := congrArg Fin.val hid
      dsimp [a₀, l₀] at hval ⊢
      have hdm := Nat.div_add_mod i.val v
      omega
    · intro hl_mem
      exact False.elim (hl_mem (Finset.mem_univ _))
    · intro a _ ha_ne
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      refine ite_eq_right_iff.mpr fun hid ↦ ?_
      exfalso
      apply ha_ne
      ext
      have hval := congrArg Fin.val hid
      dsimp [a₀] at hval ⊢
      have h1 : (v * a.val + (l.val + 1)) / v = a.val := block_div_eq hv (by omega)
      have h2 : v * a.val + l.val + 1 = v * a.val + (l.val + 1) := by omega
      rw [h2] at hval
      rw [← hval, h1]
    · intro ha_mem
      exact False.elim (ha_mem (Finset.mem_univ _))
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
    refine ite_eq_right_iff.mpr fun hid ↦ ?_
    exfalso
    have hval : v * a.val + l.val + 1 = i.val := congrArg Fin.val hid
    have h2 : v * a.val + l.val + 1 = v * a.val + (l.val + 1) := by omega
    rw [h2] at hval
    have hmod : (v * a.val + (l.val + 1)) % v = l.val + 1 := block_mod_eq a.val (by omega)
    rw [hval] at hmod
    omega

/-! ### Lemma 4 (`lem:D-multi` and `2order`) and Necessity of Theorem 3 -/

private theorem partialCoord_iterMultiTotalDeriv_general (ω v : ℕ) (hv : 0 < v) (m : ℕ)
    {g : (Fin (ω * v) → ℝ) → ℝ} (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
    (i : Fin (ω * v)) (x : Fin (ω * v) → ℝ) :
    partialCoord i (iterMultiTotalDeriv ω v m g) x =
      ∑ k ∈ Finset.range (min (i.val % v + 1) (m + 1)),
        (Nat.choose m k : ℝ) *
          iterMultiTotalDeriv ω v (m - k) (partialCoord ⟨i.val - k, by omega⟩ g) x := by
  induction m generalizing i x with
  | zero =>
    have hmin : min (i.val % v + 1) 1 = 1 := by omega
    rw [iterMultiTotalDeriv_zero, hmin, Finset.sum_range_one]
    simp [iterMultiTotalDeriv_zero]
  | succ m ih =>
    rw [iterMultiTotalDeriv_succ,
      partialCoord_multiTotalDerivOp ω v hv (contDiff_iterMultiTotalDeriv ω v m hg) i x]
    have hih1 : multiTotalDerivOp ω v (partialCoord i (iterMultiTotalDeriv ω v m g)) x =
        ∑ k ∈ Finset.range (min (i.val % v + 1) (m + 1)),
          (Nat.choose m k : ℝ) *
            iterMultiTotalDeriv ω v (m + 1 - k)
              (partialCoord ⟨i.val - k, by omega⟩ g) x := by
      have hfun : partialCoord i (iterMultiTotalDeriv ω v m g) = fun y ↦
          ∑ k ∈ Finset.range (min (i.val % v + 1) (m + 1)),
            (Nat.choose m k : ℝ) *
              iterMultiTotalDeriv ω v (m - k) (partialCoord ⟨i.val - k, by omega⟩ g) y := by
        ext y
        exact ih i y
      rw [hfun, multiTotalDerivOp_sum ω v _ _ (fun k _ ↦
        contDiff_const.mul (contDiff_iterMultiTotalDeriv ω v _ (contDiff_partialCoord hg _)))]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < m + 1 := (Finset.mem_range.mp hk).trans_le (Nat.min_le_right _ _)
      rw [multiTotalDerivOp_smul ω v _ (contDiff_iterMultiTotalDeriv ω v _
        (contDiff_partialCoord hg _))]
      congr 1
      have hsub : m + 1 - k = (m - k) + 1 := by omega
      rw [hsub, iterMultiTotalDeriv_succ]
    rw [hih1]
    by_cases hi : 0 < i.val % v
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]
      let i' : Fin (ω * v) := ⟨i.val - 1, by omega⟩
      have hi'_mod : i'.val % v = i.val % v - 1 := by
        have hdm := Nat.div_add_mod i.val v
        have hlt : i.val % v - 1 < v := by
          have := Nat.mod_lt i.val hv
          omega
        have heq : i.val - 1 = v * (i.val / v) + (i.val % v - 1) := by omega
        dsimp [i']
        rw [heq]
        exact block_mod_eq (i.val / v) hlt
      rw [ih i' x]
      have hshift :
          (∑ k ∈ Finset.range (min (i'.val % v + 1) (m + 1)),
            (Nat.choose m k : ℝ) *
              iterMultiTotalDeriv ω v (m - k) (partialCoord ⟨i'.val - k, by omega⟩ g) x) =
          ∑ k ∈ Finset.Ico 1 (min (i.val % v + 1) (m + 2)),
            (Nat.choose m (k - 1) : ℝ) *
              iterMultiTotalDeriv ω v (m + 1 - k)
                (partialCoord ⟨i.val - k, by omega⟩ g) x := by
        have hbound : min (i'.val % v + 1) (m + 1) + 1 = min (i.val % v + 1) (m + 2) := by
          omega
        rw [← hbound, Finset.sum_Ico_eq_sum_range]
        simp only [add_tsub_cancel_left]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Nat.add_comm 1 k]
        have hsub1 : m + 1 - (k + 1) = m - k := by omega
        have hsub2 : (⟨i'.val - k, by omega⟩ : Fin (ω * v)) =
            ⟨i.val - (k + 1), by omega⟩ := by
          ext
          dsimp [i']
          omega
        rw [hsub1, hsub2]
      rw [hshift]
      have htop : min (i.val % v + 1) (m + 2) =
          max 1 (min (i.val % v + 1) (m + 2)) := by omega
      have hsplit2 :
          (∑ k ∈ Finset.range (min (i.val % v + 1) (m + 2)),
            (Nat.choose (m + 1) k : ℝ) *
              iterMultiTotalDeriv ω v (m + 1 - k) (partialCoord ⟨i.val - k, by omega⟩ g) x) =
          (Nat.choose (m + 1) 0 : ℝ) *
            iterMultiTotalDeriv ω v (m + 1) (partialCoord i g) x +
          ∑ k ∈ Finset.Ico 1 (min (i.val % v + 1) (m + 2)),
            (Nat.choose (m + 1) k : ℝ) *
              iterMultiTotalDeriv ω v (m + 1 - k)
                (partialCoord ⟨i.val - k, by omega⟩ g) x := by
        rw [htop, Finset.range_eq_Ico,
          Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < max 1 (min (i.val % v + 1) (m + 2)))]
        simp
      rw [hsplit2]
      by_cases hle : i.val % v ≤ m
      · have hm1 : min (i.val % v + 1) (m + 1) = i.val % v + 1 := by omega
        have hm2 : min (i.val % v + 1) (m + 2) = i.val % v + 1 := by omega
        rw [hm1, hm2]
        have hsplit1 :
            (∑ k ∈ Finset.range (i.val % v + 1),
              (Nat.choose m k : ℝ) *
                iterMultiTotalDeriv ω v (m + 1 - k)
                  (partialCoord ⟨i.val - k, by omega⟩ g) x) =
            (Nat.choose m 0 : ℝ) *
              iterMultiTotalDeriv ω v (m + 1) (partialCoord i g) x +
            ∑ k ∈ Finset.Ico 1 (i.val % v + 1),
              (Nat.choose m k : ℝ) *
                iterMultiTotalDeriv ω v (m + 1 - k)
                  (partialCoord ⟨i.val - k, by omega⟩ g) x := by
          rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < i.val % v + 1)]
          simp
        rw [hsplit1, add_assoc, ← Finset.sum_add_distrib]
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        rw [Nat.succ_sub_one, Nat.choose_succ_succ, Nat.cast_add]
        ring
      · have hm1 : min (i.val % v + 1) (m + 1) = m + 1 := by omega
        have hm2 : min (i.val % v + 1) (m + 2) = m + 2 := by omega
        rw [hm1, hm2]
        have hsplit1 :
            (∑ k ∈ Finset.range (m + 1),
              (Nat.choose m k : ℝ) *
                iterMultiTotalDeriv ω v (m + 1 - k)
                  (partialCoord ⟨i.val - k, by omega⟩ g) x) =
            (Nat.choose m 0 : ℝ) *
              iterMultiTotalDeriv ω v (m + 1) (partialCoord i g) x +
            ∑ k ∈ Finset.Ico 1 (m + 1),
              (Nat.choose m k : ℝ) *
                iterMultiTotalDeriv ω v (m + 1 - k)
                  (partialCoord ⟨i.val - k, by omega⟩ g) x := by
          rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < m + 1)]
          simp
        have hsplit_ico :
            (∑ k ∈ Finset.Ico 1 (m + 2),
              (Nat.choose m (k - 1) : ℝ) *
                iterMultiTotalDeriv ω v (m + 1 - k)
                  (partialCoord ⟨i.val - k, by omega⟩ g) x) =
            (∑ k ∈ Finset.Ico 1 (m + 1),
              (Nat.choose m (k - 1) : ℝ) *
                iterMultiTotalDeriv ω v (m + 1 - k)
                  (partialCoord ⟨i.val - k, by omega⟩ g) x) +
            (Nat.choose m m : ℝ) *
              iterMultiTotalDeriv ω v 0 (partialCoord ⟨i.val - (m + 1), by omega⟩ g) x := by
          rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1)]
          simp
        have hsplit_rhs :
            (∑ k ∈ Finset.Ico 1 (m + 2),
              (Nat.choose (m + 1) k : ℝ) *
                iterMultiTotalDeriv ω v (m + 1 - k)
                  (partialCoord ⟨i.val - k, by omega⟩ g) x) =
            (∑ k ∈ Finset.Ico 1 (m + 1),
              (Nat.choose (m + 1) k : ℝ) *
                iterMultiTotalDeriv ω v (m + 1 - k)
                  (partialCoord ⟨i.val - k, by omega⟩ g) x) +
            (Nat.choose (m + 1) (m + 1) : ℝ) *
              iterMultiTotalDeriv ω v 0 (partialCoord ⟨i.val - (m + 1), by omega⟩ g) x := by
          rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1)]
          simp
        rw [hsplit1, hsplit_ico, hsplit_rhs]
        simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul]
        rw [add_assoc, ← add_assoc (∑ k ∈ Finset.Ico 1 (m + 1), _), ← Finset.sum_add_distrib]
        congr 1
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        rw [Nat.succ_sub_one, Nat.choose_succ_succ, Nat.cast_add]
        ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, add_zero]
      have hmod0 : i.val % v = 0 := by omega
      have hm1 : min (i.val % v + 1) (m + 1) = 1 := by omega
      have hm2 : min (i.val % v + 1) (m + 2) = 1 := by omega
      rw [hm1, hm2, Finset.sum_range_one, Finset.sum_range_one]
      simp

private theorem partialCoord_comp_multiOutputProj (ω v : ℕ) (hv : 0 < v)
    {F : (Fin ω → ℝ) → ℝ} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
    (j : Fin (ω * v)) (x : Fin (ω * v) → ℝ) :
    partialCoord j (fun z ↦ F (multiOutputProj ω v hv z)) x =
      if j.val % v = 0 then
        partialCoord ⟨j.val / v, (Nat.div_lt_iff_lt_mul hv).mpr j.isLt⟩ F
          (multiOutputProj ω v hv x)
      else 0 := by
  rw [partialCoord_def]
  have hproj_fderiv : HasFDerivAt (multiOutputProj ω v hv)
      (fderiv ℝ (multiOutputProj ω v hv) x) x :=
    ((contDiff_multiOutputProj ω v hv).contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have hF_fderiv : HasFDerivAt F (fderiv ℝ F (multiOutputProj ω v hv x))
      (multiOutputProj ω v hv x) :=
    (hF.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have hcomp := hF_fderiv.comp x hproj_fderiv
  change HasFDerivAt (fun z ↦ F (multiOutputProj ω v hv z)) _ x at hcomp
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  have hdir : fderiv ℝ (multiOutputProj ω v hv) x (Pi.single j 1) =
      if j.val % v = 0 then
        Pi.single ⟨j.val / v, (Nat.div_lt_iff_lt_mul hv).mpr j.isLt⟩ 1
      else 0 := by
    have hlin : ∀ u : Fin (ω * v) → ℝ,
        fderiv ℝ (multiOutputProj ω v hv) x u = multiOutputProj ω v hv u := by
      intro u
      have hd1 : HasDerivAt (fun t : ℝ ↦ multiOutputProj ω v hv (x + t • u))
          (fderiv ℝ (multiOutputProj ω v hv) x u) 0 := by
        have hline : HasDerivAt (fun t : ℝ ↦ x + t • u) u 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
        have hproj0 : HasFDerivAt (multiOutputProj ω v hv)
            (fderiv ℝ (multiOutputProj ω v hv) x) (x + (0 : ℝ) • u) := by
          simpa using hproj_fderiv
        have hc := hproj0.comp_hasDerivAt (0 : ℝ) hline
        exact hc
      have hd2 : HasDerivAt (fun t : ℝ ↦ multiOutputProj ω v hv (x + t • u))
          (multiOutputProj ω v hv u) 0 := by
        rw [hasDerivAt_iff_tendsto_slope_zero]
        simp only [zero_add, zero_smul, add_zero]
        have hslope : (fun t : ℝ ↦ t⁻¹ • (multiOutputProj ω v hv (x + t • u) -
            multiOutputProj ω v hv x)) =ᶠ[nhdsWithin 0 {0}ᶜ]
            fun _ ↦ multiOutputProj ω v hv u := by
          filter_upwards [self_mem_nhdsWithin] with t ht
          have ht0 : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht
          ext a
          simp [multiOutputProj_apply, inv_mul_cancel_left₀ ht0]
        rw [Filter.tendsto_congr' hslope]
        exact tendsto_const_nhds
      exact hd1.unique hd2
    rw [hlin]
    ext a
    rw [multiOutputProj_apply, Pi.single_apply]
    split_ifs with hj hidx1 hidx2
    · rw [Pi.single_apply, ite_eq_left_iff.mpr]
      intro ha
      exfalso
      apply ha
      ext
      have hval : v * a.val = j.val := congrArg Fin.val hj
      dsimp
      rw [← hval, Nat.mul_div_cancel_left a.val hv]
    · exfalso
      apply hidx1
      have hval : v * a.val = j.val := congrArg Fin.val hj
      rw [← hval]
      exact Nat.mul_mod_right v a.val
    · rw [Pi.single_apply, ite_eq_right_iff.mpr]
      intro ha
      exfalso
      apply hj
      ext
      have hval : a.val = j.val / v := congrArg Fin.val ha
      dsimp
      rw [hval]
      exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hidx2)
    · simp
  rw [hdir]
  split_ifs
  · rw [partialCoord_def]
  · simp

/-- **Lemma 4 (`lem:D-multi`)**: first-order coordinate partial derivative of `D^m F(x_1)` in
multi-output observer coordinates. -/
theorem partialCoord_iterMultiTotalDeriv (ω v : ℕ) (hv : 0 < v) (m : ℕ)
    {F : (Fin ω → ℝ) → ℝ} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
    (i : Fin (ω * v)) (x : Fin (ω * v) → ℝ) :
    partialCoord i (iterMultiTotalDeriv ω v m (fun z ↦ F (multiOutputProj ω v hv z))) x =
      if i.val % v ≤ m then
        (Nat.choose m (i.val % v) : ℝ) *
          iterMultiTotalDeriv ω v (m - i.val % v)
            (fun z ↦ partialCoord ⟨i.val / v, (Nat.div_lt_iff_lt_mul hv).mpr i.isLt⟩ F
              (multiOutputProj ω v hv z)) x
      else 0 := by
  have hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z ↦ F (multiOutputProj ω v hv z)) :=
    hF.comp (contDiff_multiOutputProj ω v hv)
  rw [partialCoord_iterMultiTotalDeriv_general ω v hv m hg i x]
  have hterm : ∀ k ∈ Finset.range (min (i.val % v + 1) (m + 1)),
      (Nat.choose m k : ℝ) *
        iterMultiTotalDeriv ω v (m - k)
          (partialCoord ⟨i.val - k, by omega⟩ (fun z ↦ F (multiOutputProj ω v hv z))) x =
      if k = i.val % v then
        (Nat.choose m (i.val % v) : ℝ) *
          iterMultiTotalDeriv ω v (m - i.val % v)
            (fun z ↦ partialCoord ⟨i.val / v, (Nat.div_lt_iff_lt_mul hv).mpr i.isLt⟩ F
              (multiOutputProj ω v hv z)) x
      else 0 := by
    intro k hk
    have hk_le : k ≤ i.val % v := by
      have := (Finset.mem_range.mp hk).trans_le (Nat.min_le_left _ _)
      omega
    have hmod : (i.val - k) % v = i.val % v - k := by
      have hdm := Nat.div_add_mod i.val v
      have hlt : i.val % v - k < v := by
        have := Nat.mod_lt i.val hv
        omega
      have heq : i.val - k = v * (i.val / v) + (i.val % v - k) := by omega
      rw [heq]
      exact block_mod_eq (i.val / v) hlt
    have hdiv : (i.val - k) / v = i.val / v := by
      have hdm := Nat.div_add_mod i.val v
      have hlt : i.val % v - k < v := by
        have := Nat.mod_lt i.val hv
        omega
      have heq : i.val - k = v * (i.val / v) + (i.val % v - k) := by omega
      rw [heq]
      exact block_div_eq hv hlt
    have hfun : partialCoord ⟨i.val - k, by omega⟩ (fun z ↦ F (multiOutputProj ω v hv z)) =
        if k = i.val % v then
          fun z ↦ partialCoord ⟨i.val / v, (Nat.div_lt_iff_lt_mul hv).mpr i.isLt⟩ F
            (multiOutputProj ω v hv z)
        else fun _ ↦ 0 := by
      ext z
      rw [partialCoord_comp_multiOutputProj ω v hv hF]
      dsimp only
      rw [hmod]
      split_ifs with h1 h2 h3
      · congr 1
        ext
        exact hdiv
      · omega
      · omega
      · rfl
    rw [hfun]
    split_ifs with hkeq
    · subst hkeq
      rfl
    · rw [iterMultiTotalDeriv_zero_fun, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hmem : i.val % v ∈ Finset.range (min (i.val % v + 1) (m + 1))
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
    have hle : i.val % v ≤ m := by
      have := (Finset.mem_range.mp hmem).trans_le (Nat.min_le_right _ _)
      omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem]
    have hnle : ¬ i.val % v ≤ m := by
      rw [Finset.mem_range] at hmem
      omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnle]

/-- **Lemma 4 (`2order`)**: second-order coordinate partial derivative of `D^m F(x_1)` in
multi-output observer coordinates. -/
theorem secondPartialCoord_iterMultiTotalDeriv (ω v : ℕ) (hv : 0 < v) (m : ℕ)
    {F : (Fin ω → ℝ) → ℝ} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
    (i j : Fin (ω * v)) (x : Fin (ω * v) → ℝ) :
    secondPartialCoord i j
        (iterMultiTotalDeriv ω v m (fun z ↦ F (multiOutputProj ω v hv z))) x =
      if i.val % v + j.val % v ≤ m then
        (Nat.choose m (i.val % v) : ℝ) *
          (Nat.choose (m - i.val % v) (j.val % v) : ℝ) *
          iterMultiTotalDeriv ω v (m - i.val % v - j.val % v)
            (fun z ↦ secondPartialCoord
              ⟨i.val / v, (Nat.div_lt_iff_lt_mul hv).mpr i.isLt⟩
              ⟨j.val / v, (Nat.div_lt_iff_lt_mul hv).mpr j.isLt⟩ F
              (multiOutputProj ω v hv z)) x
      else 0 := by
  rw [secondPartialCoord_def]
  have hinner : partialCoord j
      (iterMultiTotalDeriv ω v m (fun z ↦ F (multiOutputProj ω v hv z))) =
      fun z ↦ if hj : j.val % v ≤ m then
        (Nat.choose m (j.val % v) : ℝ) *
          iterMultiTotalDeriv ω v (m - j.val % v)
            (fun w ↦ partialCoord ⟨j.val / v, (Nat.div_lt_iff_lt_mul hv).mpr j.isLt⟩ F
              (multiOutputProj ω v hv w)) z
      else 0 := by
    ext z
    exact partialCoord_iterMultiTotalDeriv ω v hv m hF j z
  rw [hinner]
  by_cases hj : j.val % v ≤ m
  · have hfn : (fun z ↦ if hj' : j.val % v ≤ m then
        (Nat.choose m (j.val % v) : ℝ) *
          iterMultiTotalDeriv ω v (m - j.val % v)
            (fun w ↦ partialCoord ⟨j.val / v, (Nat.div_lt_iff_lt_mul hv).mpr j.isLt⟩ F
              (multiOutputProj ω v hv w)) z
      else 0) =
      fun z ↦ (Nat.choose m (j.val % v) : ℝ) *
        iterMultiTotalDeriv ω v (m - j.val % v)
          (fun w ↦ partialCoord ⟨j.val / v, (Nat.div_lt_iff_lt_mul hv).mpr j.isLt⟩ F
            (multiOutputProj ω v hv w)) z := by
      ext z
      exact dite_eq_left_iff.mpr fun h ↦ absurd hj h
    rw [hfn,
      partialCoord_smul
        (g := iterMultiTotalDeriv ω v (m - j.val % v)
          (fun w ↦ partialCoord ⟨j.val / v, (Nat.div_lt_iff_lt_mul hv).mpr j.isLt⟩ F
            (multiOutputProj ω v hv w)))
        (contDiff_iterMultiTotalDeriv ω v (m - j.val % v)
          ((contDiff_partialCoord hF _).comp (contDiff_multiOutputProj ω v hv)))
        (Nat.choose m (j.val % v) : ℝ) i x,
      partialCoord_iterMultiTotalDeriv ω v hv (m - j.val % v) (contDiff_partialCoord hF _) i x]
    split_ifs with h1 h2 h3
    · have hchoose_nat : Nat.choose m (j.val % v) * Nat.choose (m - j.val % v) (i.val % v) =
          Nat.choose m (i.val % v) * Nat.choose (m - i.val % v) (j.val % v) := by
        have hA := Nat.choose_mul (n := m) (k := i.val % v + j.val % v) (s := j.val % v)
          (by omega)
        have hB := Nat.choose_mul (n := m) (k := i.val % v + j.val % v) (s := i.val % v)
          (by omega)
        have hsub1 : i.val % v + j.val % v - j.val % v = i.val % v := by omega
        have hsub2 : i.val % v + j.val % v - i.val % v = j.val % v := by omega
        rw [hsub1] at hA
        rw [hsub2] at hB
        rw [← hA, ← hB]
        rw [add_comm (i.val % v) (j.val % v)]
        congr 1
        exact Nat.choose_symm_add
      have hchoose : (Nat.choose m (j.val % v) : ℝ) *
          (Nat.choose (m - j.val % v) (i.val % v) : ℝ) =
          (Nat.choose m (i.val % v) : ℝ) *
          (Nat.choose (m - i.val % v) (j.val % v) : ℝ) := by
        exact_mod_cast hchoose_nat
      have hsub : m - j.val % v - i.val % v = m - i.val % v - j.val % v := by omega
      rw [← mul_assoc, hchoose, hsub]
      simp [secondPartialCoord_def]
    · omega
    · omega
    · rw [mul_zero]
  · have hfn : (fun z ↦ if hj' : j.val % v ≤ m then
        (Nat.choose m (j.val % v) : ℝ) *
          iterMultiTotalDeriv ω v (m - j.val % v)
            (fun w ↦ partialCoord ⟨j.val / v, (Nat.div_lt_iff_lt_mul hv).mpr j.isLt⟩ F
              (multiOutputProj ω v hv w)) z
      else 0) = fun _ ↦ 0 := by
      ext z
      exact dite_eq_right_iff.mpr fun h ↦ absurd h hj
    rw [hfn, partialCoord_zero, ite_eq_right_iff.mpr fun h ↦ absurd (by omega) hj]

private theorem satisfiesMultiPascalHessian_term (ω v : ℕ) (hv : 0 < v)
    {F : (Fin ω → ℝ) → ℝ} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
    (r : Fin v) (Ω : Set (Fin (ω * v) → ℝ)) :
    SatisfiesMultiPascalHessian ω v hv
      (fun _ z ↦ iterMultiTotalDeriv ω v r.val (fun w ↦ F (multiOutputProj ω v hv w)) z) Ω := by
  rw [satisfiesMultiPascalHessian_def]
  intro _ x _ i j
  dsimp only
  split_ifs with hlt
  · have ha_lt : i.val / v < ω := (Nat.div_lt_iff_lt_mul hv).mpr i.isLt
    have hb_lt : j.val / v < ω := (Nat.div_lt_iff_lt_mul hv).mpr j.isLt
    let ia : Fin (ω * v) := ⟨v * (i.val / v), block_start_lt hv ha_lt⟩
    let jb : Fin (ω * v) := ⟨v * (j.val / v) + (i.val % v + j.val % v), block_offset_lt hb_lt hlt⟩
    rw [secondPartialCoord_iterMultiTotalDeriv ω v hv r.val hF i j x,
      secondPartialCoord_iterMultiTotalDeriv ω v hv r.val hF ia jb x]
    have hia_mod : ia.val % v = 0 := Nat.mul_mod_right v (i.val / v)
    have hia_div : ia.val / v = i.val / v := Nat.mul_div_cancel_left (i.val / v) hv
    have hjb_mod : jb.val % v = i.val % v + j.val % v := block_mod_eq (j.val / v) hlt
    have hjb_div : jb.val / v = j.val / v := block_div_eq hv hlt
    simp only [hia_mod, hia_div, hjb_mod, hjb_div, zero_add, Nat.choose_zero_right,
      Nat.cast_one, one_mul, Nat.sub_zero]
    split_ifs with hle
    · have hchoose_nat : Nat.choose r.val (i.val % v) *
          Nat.choose (r.val - i.val % v) (j.val % v) =
          Nat.choose (i.val % v + j.val % v) (i.val % v) *
          Nat.choose r.val (i.val % v + j.val % v) := by
        have hA := Nat.choose_mul (n := r.val) (k := i.val % v + j.val % v) (s := i.val % v)
          (by omega)
        have hsub : i.val % v + j.val % v - i.val % v = j.val % v := by omega
        rw [hsub] at hA
        rw [← hA, mul_comm]
      have hchoose : (Nat.choose r.val (i.val % v) : ℝ) *
          (Nat.choose (r.val - i.val % v) (j.val % v) : ℝ) =
          (Nat.choose (i.val % v + j.val % v) (i.val % v) : ℝ) *
          (Nat.choose r.val (i.val % v + j.val % v) : ℝ) := by
        exact_mod_cast hchoose_nat
      have hsub : r.val - i.val % v - j.val % v = r.val - (i.val % v + j.val % v) := by omega
      rw [← mul_assoc, hchoose, hsub]
    · rw [mul_zero]
  · rw [secondPartialCoord_iterMultiTotalDeriv ω v hv r.val hF i j x,
      ite_eq_right_iff.mpr fun h ↦ absurd (by omega) hlt]

/-- Local germ invariance of `iterMultiTotalDeriv ω v m`: if `g₁ =ᶠ[nhds x] g₂`, then
`iterMultiTotalDeriv ω v m g₁ =ᶠ[nhds x] iterMultiTotalDeriv ω v m g₂`. -/
theorem iterMultiTotalDeriv_congr_eventuallyEq {ω v : ℕ} (m : ℕ)
    {g₁ g₂ : (Fin (ω * v) → ℝ) → ℝ} {x : Fin (ω * v) → ℝ} (h : g₁ =ᶠ[nhds x] g₂) :
    iterMultiTotalDeriv ω v m g₁ =ᶠ[nhds x] iterMultiTotalDeriv ω v m g₂ := by
  induction m with
  | zero => simpa only [iterMultiTotalDeriv_zero] using h
  | succ m ih =>
    simp only [iterMultiTotalDeriv_succ]
    obtain ⟨U, hU_eq, hU_open, hxU⟩ := eventually_nhds_iff.mp ih
    filter_upwards [hU_open.mem_nhds hxU] with y hy
    rw [multiTotalDerivOp_def, multiTotalDerivOp_def]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    have hev_y : iterMultiTotalDeriv ω v m g₁ =ᶠ[nhds y] iterMultiTotalDeriv ω v m g₂ :=
      Filter.eventuallyEq_of_mem (hU_open.mem_nhds hy) fun z hz ↦ hU_eq z hz
    rw [partialCoord_def, partialCoord_def, hev_y.fderiv_eq]

/-- **Necessity of Theorem 3 (`thm:PHm`)**: any smooth multi-output system in high-order fully
measured form (`FMS-MO`) satisfies the multi-output Pascal--Hessian condition (`PH:MO`). -/
theorem satisfiesMultiPascalHessian_of_fms (ω v : ℕ) (hv : 0 < v)
    {p : Fin ω → (Fin (ω * v) → ℝ) → ℝ}
    {Ω : Set (Fin (ω * v) → ℝ)} (hfms : IsFullyMeasuredMultiOutput ω v hv p Ω)
    (hΩ : IsOpen Ω) :
    SatisfiesMultiPascalHessian ω v hv p Ω := by
  rw [isFullyMeasuredMultiOutput_def] at hfms
  obtain ⟨B, hB_smooth, hp_eq⟩ := hfms
  rw [satisfiesMultiPascalHessian_def]
  intro k x hx i j
  let y₀ : Fin ω → ℝ := multiOutputProj ω v hv x
  have hy₀_nhds : multiOutputProj ω v hv '' Ω ∈ nhds y₀ := by
    let lift : (Fin ω → ℝ) → Fin (ω * v) → ℝ := fun z ↦ x + multiSectionEmbed ω v hv (z - y₀)
    have hlift_cont : Continuous lift :=
      continuous_const.add ((contDiff_multiSectionEmbed ω v hv).continuous.comp
        (continuous_id.sub continuous_const))
    have h0 : multiSectionEmbed ω v hv 0 = 0 := by
      ext m
      rw [multiSectionEmbed_apply]
      simp
    have hlift_0 : lift y₀ = x := by simp [lift, h0]
    refine Filter.mem_of_superset
      (hlift_cont.continuousAt.preimage_mem_nhds (by rw [hlift_0]; exact hΩ.mem_nhds hx)) ?_
    intro z hz
    refine ⟨lift z, hz, ?_⟩
    dsimp [lift]
    ext a
    rw [multiOutputProj_apply, Pi.add_apply, multiSectionEmbed_blockStart, Pi.sub_apply]
    simp [y₀, multiOutputProj_apply]
  obtain ⟨r₀, hr₀, hball_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hy₀_nhds
  choose B_ext hB_ext_smooth hB_ext_eq using fun r : Fin v ↦
    exists_smooth_extension_from_ball y₀ hr₀ ((hB_smooth k r).mono hball_sub)
  have hB_nhds : ∀ r : Fin v,
      (fun w ↦ B k r (multiOutputProj ω v hv w)) =ᶠ[nhds x]
        fun w ↦ B_ext r (multiOutputProj ω v hv w) := by
    intro r
    have hpre : multiOutputProj ω v hv ⁻¹' Metric.ball y₀ (r₀ / 4) ∈ nhds x :=
      (contDiff_multiOutputProj ω v hv).continuous.continuousAt.preimage_mem_nhds
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity)))
    filter_upwards [hpre] with w hw
    exact (hB_ext_eq r (multiOutputProj ω v hv w) hw).symm
  have h2_eq : ∀ a b : Fin (ω * v), secondPartialCoord a b (p k) x =
      secondPartialCoord a b (fun z ↦
        ∑ r : Fin v, iterMultiTotalDeriv ω v r.val
          (fun w ↦ B_ext r (multiOutputProj ω v hv w)) z) x := by
    intro a b
    have h1b_nhds : partialCoord b (p k) =ᶠ[nhds x]
        partialCoord b (fun z ↦
          ∑ r : Fin v, iterMultiTotalDeriv ω v r.val
            (fun w ↦ B_ext r (multiOutputProj ω v hv w)) z) := by
      have hp_nhds : p k =ᶠ[nhds x] fun z ↦
          ∑ r : Fin v, iterMultiTotalDeriv ω v r.val
            (fun w ↦ B_ext r (multiOutputProj ω v hv w)) z := by
        have hsum_nhds : (fun z ↦ ∑ r : Fin v, iterMultiTotalDeriv ω v r.val
              (fun w ↦ B k r (multiOutputProj ω v hv w)) z) =ᶠ[nhds x]
            fun z ↦ ∑ r : Fin v, iterMultiTotalDeriv ω v r.val
              (fun w ↦ B_ext r (multiOutputProj ω v hv w)) z := by
          have hall : ∀ᶠ z in nhds x, ∀ r ∈ (Finset.univ : Finset (Fin v)),
              iterMultiTotalDeriv ω v r.val (fun w ↦ B k r (multiOutputProj ω v hv w)) z =
                iterMultiTotalDeriv ω v r.val (fun w ↦ B_ext r (multiOutputProj ω v hv w)) z :=
            Filter.eventually_all_finset Finset.univ |>.mpr fun r _ ↦
              iterMultiTotalDeriv_congr_eventuallyEq r.val (hB_nhds r)
          filter_upwards [hall] with z hz
          exact Finset.sum_congr rfl fun r _ ↦ hz r (Finset.mem_univ r)
        filter_upwards [hΩ.mem_nhds hx, hsum_nhds] with z hz hsz
        rw [hp_eq k z hz, hsz]
      obtain ⟨V, hV_eq, hV_open, hxV⟩ := eventually_nhds_iff.mp hp_nhds
      filter_upwards [hV_open.mem_nhds hxV] with y hy
      have hy_eq : p k =ᶠ[nhds y] fun z ↦
          ∑ r : Fin v, iterMultiTotalDeriv ω v r.val
            (fun w ↦ B_ext r (multiOutputProj ω v hv w)) z :=
        Filter.eventuallyEq_of_mem (hV_open.mem_nhds hy) fun z hz ↦ hV_eq z hz
      rw [partialCoord_def, partialCoord_def, hy_eq.fderiv_eq]
    rw [secondPartialCoord_def, secondPartialCoord_def, partialCoord_def, partialCoord_def,
      h1b_nhds.fderiv_eq]
  rw [h2_eq i j,
    secondPartialCoord_finset_sum Finset.univ
      (g := fun r z ↦ iterMultiTotalDeriv ω v r.val (fun w ↦ B_ext r (multiOutputProj ω v hv w)) z)
      (fun r _ ↦ contDiff_iterMultiTotalDeriv ω v r.val
        ((hB_ext_smooth r).comp (contDiff_multiOutputProj ω v hv)))]
  have hterm : ∀ r : Fin v,
      secondPartialCoord i j
        (iterMultiTotalDeriv ω v r.val (fun w ↦ B_ext r (multiOutputProj ω v hv w))) x =
      if h : i.val % v + j.val % v < v then
        (Nat.choose (i.val % v + j.val % v) (i.val % v) : ℝ) *
          secondPartialCoord
            ⟨v * (i.val / v), block_start_lt hv ((Nat.div_lt_iff_lt_mul hv).mpr i.isLt)⟩
            ⟨v * (j.val / v) + (i.val % v + j.val % v),
              block_offset_lt ((Nat.div_lt_iff_lt_mul hv).mpr j.isLt) h⟩
            (iterMultiTotalDeriv ω v r.val (fun w ↦ B_ext r (multiOutputProj ω v hv w))) x
      else 0 := by
    intro r
    have hsat := satisfiesMultiPascalHessian_term ω v hv (hB_ext_smooth r) r Ω
    rw [satisfiesMultiPascalHessian_def] at hsat
    have hsat_pt := hsat k x hx i j
    dsimp at hsat_pt
    by_cases h : i.val % v + j.val % v < v
    · simp only [h, ↓reduceDIte] at hsat_pt ⊢
      exact hsat_pt
    · simp only [h, ↓reduceDIte] at hsat_pt ⊢
      exact hsat_pt
  simp_rw [hterm]
  split_ifs with hlt
  · rw [← Finset.mul_sum, h2_eq _ _,
      secondPartialCoord_finset_sum Finset.univ
        (g := fun r z ↦ iterMultiTotalDeriv ω v r.val
          (fun w ↦ B_ext r (multiOutputProj ω v hv w)) z)
        (fun r _ ↦ contDiff_iterMultiTotalDeriv ω v r.val
          ((hB_ext_smooth r).comp (contDiff_multiOutputProj ω v hv)))]
  · simp

end Papers.arxiv_2608_18804
