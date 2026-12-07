module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchao He, Mengda Wu, Yonghui Xia, "The
   eigenvector-eigenvalue identity for the quaternion matrix with its algorithm and computer
   program", arXiv:2203.02273, https://arxiv.org/abs/2203.02273. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Papers.arxiv_2203_02273.QuaternionDet

import Mathlib.Data.Finset.Sort

/-!
# Properties of Chen's Quaternion Determinant for Hermitian Matrices

This module proves reality and permutation similarity invariance of Chen's quaternion determinant
$\det H$ on quaternion Hermitian matrices $H^* = H \in \mathbb{H}^{n \times n}$ from Section 2
of Yuchao He, Mengda Wu, and Yonghui Xia (`arXiv:2203.02273`):

- Reality of $\det H$ for any quaternion Hermitian matrix $H$.
- Permutation similarity invariance $\det(P_\pi^* H P_\pi) = \det H$.

## Main declarations

- `Papers.arxiv_2203_02273.qdet_eq_sum_re_of_isHermitian`: expansion of $\det H$ as a signed
  sum of real parts of cycle products.
- `Papers.arxiv_2203_02273.qdet_isReal_of_isHermitian`: reality of $\det H$ for Hermitian $H$.
- `Papers.arxiv_2203_02273.qdet_permMatrix_conj`: permutation similarity invariance of $\det H$.
- `Papers.arxiv_2203_02273.invertCycleAt`, `cycleChainRe`: cycle-inversion involution and
  per-cycle real-part factors used in determinant invariance proofs.

## Source correspondence

- Section 2 (`main.tex`, lines 177–200): Definition 2.1 and Hermitian determinant structure.
-/

public section

namespace Papers.arxiv_2203_02273

open Matrix Equiv.Perm

private lemma two_eq_coe_two : (2 : Quaternion ℝ) = ((2 : ℝ) : Quaternion ℝ) := by
  rw [← one_add_one_eq_two, ← one_add_one_eq_two]
  ext <;> simp

private lemma quat_re_eq_half_add_star (q : Quaternion ℝ) :
    ((q.re : ℝ) : Quaternion ℝ) * 2 = q + star q := by
  rw [two_eq_coe_two]
  ext <;> simp; ring

theorem real_coe_mul_comm (r : ℝ) (q : Quaternion ℝ) :
    ((r : ℝ) : Quaternion ℝ) * q = q * ((r : ℝ) : Quaternion ℝ) := by
  ext <;> simp <;> ring

/-! ### 1. Disjoint cycle normal form and reality of `qdet` on Hermitian matrices -/

private lemma perm_cycle_len_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) (m : Fin n) (hm : σ m ≠ m) :
    (σ.cycleOf m).support.card = orderOf (σ.cycleOf m) :=
  (Equiv.Perm.isCycle_cycleOf σ hm).orderOf.symm

theorem cycleOf_pow_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (m : Fin n)
    (t : ℕ) : ((σ.cycleOf m) ^ t) m = (σ ^ t) m := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
    exact Equiv.Perm.SameCycle.cycleOf_apply ⟨t, rfl⟩

private lemma chainProd_append_singleton {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    ∀ (xs : List (Fin n)) (x z : Fin n) (y : Fin n),
      (x :: xs).getLast (List.cons_ne_nil x xs) = z →
      chainProd A x xs * A z y = chainProd A x (xs ++ [y])
  | [], _, _, y, hlast => by
    simp only [List.getLast_singleton] at hlast
    subst hlast
    simp
  | a :: xs, _, z, y, hlast => by
    have hlast' : (a :: xs).getLast (List.cons_ne_nil a xs) = z := by
      simpa using hlast
    simp only [chainProd_cons, List.cons_append, mul_assoc]
    congr 1
    exact chainProd_append_singleton A xs a z y hlast'

private lemma chainProd_eq_range_foldl {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (f : ℕ → Fin n) :
    ∀ t : ℕ,
      (List.range t).foldl (fun acc i ↦ acc * A (f i) (f (i + 1))) 1 =
        chainProd A (f 0) ((List.range t).map fun i ↦ f (i + 1))
  | 0 => by simp
  | t + 1 => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.map_append, List.map_singleton, chainProd_eq_range_foldl A f t]
    apply chainProd_append_singleton A
      ((List.range t).map fun i ↦ f (i + 1)) (f 0) (f t) (f (t + 1))
    cases t with
    | zero => simp
    | succ t' =>
      rw [List.range_succ, List.map_append, List.map_singleton]
      simp

private lemma chainProd_eq_cycleProd {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (σ : Equiv.Perm (Fin n)) (m : Fin n) (hm : σ m ≠ m)
    (hmax : ∀ x ∈ (σ.cycleOf m).support, x ≤ m) :
    cycleProd A σ m =
      chainProd A m
        ((List.range ((σ.cycleOf m).support.card - 1)).map (fun t ↦ (σ ^ (t + 1)) m) ++ [m]) := by
  have hcard_pos : 0 < (σ.cycleOf m).support.card :=
    Finset.card_pos.mpr ⟨m, Equiv.Perm.mem_support.mpr (by
      rw [Equiv.Perm.cycleOf_apply_self]
      exact hm)⟩
  have hord : (σ ^ (σ.cycleOf m).support.card) m = m := by
    rw [← cycleOf_pow_apply σ m, perm_cycle_len_eq σ m hm, pow_orderOf_eq_one,
      Equiv.Perm.coe_one, id_eq]
  rw [cycleProd_def, ite_eq_right_of_eq_false _ _ (eq_false hm),
    ite_eq_left_of_eq_true _ _ (eq_true hmax)]
  set k := (σ.cycleOf m).support.card
  have hsub : k = (k - 1) + 1 := (Nat.sub_add_cancel hcard_pos).symm
  conv_lhs => rw [hsub]
  have hfold := chainProd_eq_range_foldl A (fun t ↦ (σ ^ t) m) (k - 1 + 1)
  have h0 : (σ ^ 0) m = m := rfl
  rw [h0] at hfold
  rw [hfold, List.range_succ, List.map_append, List.map_singleton, ← hsub, hord]

private lemma cycleOf_disjoint_compl {n : ℕ} (σ : Equiv.Perm (Fin n)) (m : Fin n) :
    (σ.cycleOf m).Disjoint ((σ.cycleOf m)⁻¹ * σ) := by
  intro x
  by_cases hx : σ.SameCycle m x
  · right
    have hx' : (σ.cycleOf m) x = σ x := hx.cycleOf_apply
    calc ((σ.cycleOf m)⁻¹ * σ) x = (σ.cycleOf m)⁻¹ (σ x) := rfl
      _ = (σ.cycleOf m)⁻¹ ((σ.cycleOf m) x) := by rw [hx']
      _ = x := Equiv.symm_apply_apply (σ.cycleOf m) x
  · left
    exact Equiv.Perm.cycleOf_apply_of_not_sameCycle hx

/-- Involution on $S_n$ inverting the disjoint cycle containing $m$ while leaving all other
cycles untouched. -/
def invertCycleAt {n : ℕ} (m : Fin n) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  (σ.cycleOf m)⁻¹ * ((σ.cycleOf m)⁻¹ * σ)

theorem invertCycleAt_apply_of_sameCycle {n : ℕ} (σ : Equiv.Perm (Fin n)) (m x : Fin n)
    (hx : σ.SameCycle m x) :
    invertCycleAt m σ x = (σ.cycleOf m)⁻¹ x := by
  have hx' : ((σ.cycleOf m)⁻¹ * σ) x = x := by
    calc ((σ.cycleOf m)⁻¹ * σ) x = (σ.cycleOf m)⁻¹ (σ x) := rfl
      _ = (σ.cycleOf m)⁻¹ ((σ.cycleOf m) x) := by rw [hx.cycleOf_apply]
      _ = x := Equiv.symm_apply_apply (σ.cycleOf m) x
  simp only [invertCycleAt, Equiv.Perm.mul_apply, hx']

theorem invertCycleAt_apply_of_not_sameCycle {n : ℕ} (σ : Equiv.Perm (Fin n)) (m x : Fin n)
    (hx : ¬ σ.SameCycle m x) :
    invertCycleAt m σ x = σ x := by
  have hnot_σx : ¬ σ.SameCycle m (σ x) := by
    intro h
    exact hx (h.trans ⟨-1, by simp⟩)
  have hx2 : (σ.cycleOf m)⁻¹ (σ x) = σ x := by
    apply (σ.cycleOf m).injective
    have hinv : (σ.cycleOf m) ((σ.cycleOf m)⁻¹ (σ x)) = σ x := Equiv.apply_symm_apply _ _
    rw [hinv, Equiv.Perm.cycleOf_apply_of_not_sameCycle hnot_σx]
  simp only [invertCycleAt, Equiv.Perm.mul_apply, hx2]

private lemma invertCycleAt_apply_inv_of_sameCycle {n : ℕ} (σ : Equiv.Perm (Fin n)) (m x : Fin n)
    (hx : σ.SameCycle m x) :
    (invertCycleAt m σ)⁻¹ x = σ x := by
  have hx' : σ.SameCycle m (σ x) := hx.trans ⟨1, rfl⟩
  apply (invertCycleAt m σ).injective
  have hinv1 : (invertCycleAt m σ) ((invertCycleAt m σ)⁻¹ x) = x := Equiv.apply_symm_apply _ _
  rw [hinv1, invertCycleAt_apply_of_sameCycle σ m (σ x) hx']
  apply (σ.cycleOf m).injective
  have hinv2 : (σ.cycleOf m) ((σ.cycleOf m)⁻¹ (σ x)) = σ x := Equiv.apply_symm_apply _ _
  rw [hinv2, hx.cycleOf_apply]

private lemma invertCycleAt_apply_inv_of_not_sameCycle {n : ℕ} (σ : Equiv.Perm (Fin n))
    (m x : Fin n) (hx : ¬ σ.SameCycle m x) :
    (invertCycleAt m σ)⁻¹ x = σ⁻¹ x := by
  have hx' : ¬ σ.SameCycle m (σ⁻¹ x) := by
    intro h
    exact hx (h.trans ⟨1, by simp⟩)
  apply (invertCycleAt m σ).injective
  have hinv1 : (invertCycleAt m σ) ((invertCycleAt m σ)⁻¹ x) = x := Equiv.apply_symm_apply _ _
  rw [hinv1, invertCycleAt_apply_of_not_sameCycle σ m (σ⁻¹ x) hx']
  exact (Equiv.apply_symm_apply σ x).symm

theorem zpow_add_one_apply {n : ℕ} (τ : Equiv.Perm (Fin n)) (k : ℤ) (z : Fin n) :
    (τ ^ (k + 1)) z = τ ((τ ^ k) z) := by
  have h : τ ^ (k + 1) = τ * τ ^ k := by
    rw [add_comm, _root_.zpow_one_add]
  rw [h, Equiv.Perm.mul_apply]

theorem zpow_sub_one_apply {n : ℕ} (τ : Equiv.Perm (Fin n)) (k : ℤ) (z : Fin n) :
    (τ ^ (k - 1)) z = τ⁻¹ ((τ ^ k) z) := by
  have h : τ ^ (k - 1) = τ⁻¹ * τ ^ k := by
    rw [sub_eq_add_neg, add_comm, _root_.zpow_add, _root_.zpow_neg_one]
  rw [h, Equiv.Perm.mul_apply]

theorem invertCycleAt_zpow_of_sameCycle {n : ℕ} (σ : Equiv.Perm (Fin n)) (m : Fin n) :
    ∀ (k : ℤ) (z : Fin n), σ.SameCycle m z →
      ((invertCycleAt m σ) ^ k) z = (σ ^ (-k)) z := by
  intro k
  induction k using Int.induction_on with
  | zero => intro z _; simp
  | succ k ih =>
    intro z hz
    have hk : σ.SameCycle m ((σ ^ (-k : ℤ)) z) := hz.trans ⟨-k, rfl⟩
    rw [zpow_add_one_apply, ih z hz, invertCycleAt_apply_of_sameCycle σ m _ hk]
    have hk1 : (σ.cycleOf m) ((σ ^ (-(↑k + 1 : ℤ))) z) = (σ ^ (-k : ℤ)) z := by
      have hk' : σ.SameCycle m ((σ ^ (-(↑k + 1 : ℤ))) z) := hz.trans ⟨-(↑k + 1), rfl⟩
      rw [hk'.cycleOf_apply, ← Equiv.Perm.mul_apply, ← _root_.zpow_one_add]
      congr 2
      ring
    apply (σ.cycleOf m).injective
    have hinv : (σ.cycleOf m) ((σ.cycleOf m)⁻¹ ((σ ^ (-k : ℤ)) z)) = (σ ^ (-k : ℤ)) z :=
      Equiv.apply_symm_apply _ _
    rw [hinv, hk1]
  | pred k ih =>
    intro z hz
    rw [zpow_sub_one_apply, ih z hz]
    rw [show -(-(k : ℤ)) = (k : ℤ) by ring]
    rw [invertCycleAt_apply_inv_of_sameCycle σ m _ (hz.trans ⟨k, rfl⟩)]
    rw [← Equiv.Perm.mul_apply, ← _root_.zpow_one_add]
    congr 2
    ring

theorem invertCycleAt_zpow_of_not_sameCycle {n : ℕ} (σ : Equiv.Perm (Fin n)) (m : Fin n) :
    ∀ (k : ℤ) (z : Fin n), ¬ σ.SameCycle m z →
      ((invertCycleAt m σ) ^ k) z = (σ ^ k) z := by
  intro k
  induction k using Int.induction_on with
  | zero => intro z _; simp
  | succ k ih =>
    intro z hz
    have hk : ¬ σ.SameCycle m ((σ ^ (k : ℤ)) z) := fun h ↦ hz (h.trans ⟨-k, by
      rw [← Equiv.Perm.mul_apply, ← _root_.zpow_add, neg_add_cancel, zpow_zero,
        Equiv.Perm.coe_one, id_eq]⟩)
    rw [zpow_add_one_apply, ih z hz, invertCycleAt_apply_of_not_sameCycle σ m _ hk,
      ← zpow_add_one_apply]
  | pred k ih =>
    intro z hz
    have hk : ¬ σ.SameCycle m ((σ ^ (-k : ℤ)) z) := fun h ↦ hz (h.trans ⟨k, by
      rw [← Equiv.Perm.mul_apply, ← _root_.zpow_add, add_neg_cancel, zpow_zero,
        Equiv.Perm.coe_one, id_eq]⟩)
    rw [zpow_sub_one_apply, ih z hz, invertCycleAt_apply_inv_of_not_sameCycle σ m _ hk,
      ← zpow_sub_one_apply]

theorem invertCycleAt_sameCycle_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (m x y : Fin n) :
    (invertCycleAt m σ).SameCycle x y ↔ σ.SameCycle x y := by
  by_cases hx : σ.SameCycle m x
  · constructor
    · rintro ⟨k, hk⟩
      rw [invertCycleAt_zpow_of_sameCycle σ m k x hx] at hk
      exact ⟨-k, hk⟩
    · rintro ⟨k, hk⟩
      refine ⟨-k, ?_⟩
      rw [invertCycleAt_zpow_of_sameCycle σ m (-k) x hx, neg_neg, hk]
  · constructor
    · rintro ⟨k, hk⟩
      rw [invertCycleAt_zpow_of_not_sameCycle σ m k x hx] at hk
      exact ⟨k, hk⟩
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [invertCycleAt_zpow_of_not_sameCycle σ m k x hx, hk]

theorem invertCycleAt_cycleOf_self {n : ℕ} (σ : Equiv.Perm (Fin n)) (m : Fin n) :
    (invertCycleAt m σ).cycleOf m = (σ.cycleOf m)⁻¹ := by
  ext y
  by_cases hy : σ.SameCycle m y
  · have hy' : (invertCycleAt m σ).SameCycle m y :=
      (invertCycleAt_sameCycle_iff σ m m y).mpr hy
    rw [hy'.cycleOf_apply, invertCycleAt_apply_of_sameCycle σ m y hy]
  · have hy' : ¬ (invertCycleAt m σ).SameCycle m y := by
      rwa [invertCycleAt_sameCycle_iff]
    rw [Equiv.Perm.cycleOf_apply_of_not_sameCycle hy']
    refine congrArg Fin.val ?_
    apply (σ.cycleOf m).injective
    have hinv : (σ.cycleOf m) ((σ.cycleOf m)⁻¹ y) = y := Equiv.apply_symm_apply _ _
    rw [hinv, Equiv.Perm.cycleOf_apply_of_not_sameCycle hy]

theorem invertCycleAt_cycleOf_of_not_sameCycle {n : ℕ} (σ : Equiv.Perm (Fin n))
    {m x : Fin n} (hmx : ¬ σ.SameCycle m x) :
    (invertCycleAt m σ).cycleOf x = σ.cycleOf x := by
  ext y
  by_cases hy : σ.SameCycle x y
  · have hy' : (invertCycleAt m σ).SameCycle x y :=
      (invertCycleAt_sameCycle_iff σ m x y).mpr hy
    have hmy : ¬ σ.SameCycle m y := fun h ↦ hmx (h.trans hy.symm)
    rw [hy'.cycleOf_apply, hy.cycleOf_apply, invertCycleAt_apply_of_not_sameCycle σ m y hmy]
  · have hy' : ¬ (invertCycleAt m σ).SameCycle x y := by
      rwa [invertCycleAt_sameCycle_iff]
    rw [Equiv.Perm.cycleOf_apply_of_not_sameCycle hy', Equiv.Perm.cycleOf_apply_of_not_sameCycle hy]

theorem invertCycleAt_involutive {n : ℕ} (m : Fin n) :
    Function.Involutive (invertCycleAt m) := by
  intro σ
  ext y
  by_cases hy : σ.SameCycle m y
  · have hy' : (invertCycleAt m σ).SameCycle m y :=
      (invertCycleAt_sameCycle_iff σ m m y).mpr hy
    rw [invertCycleAt_apply_of_sameCycle (invertCycleAt m σ) m y hy',
      invertCycleAt_cycleOf_self, inv_inv, hy.cycleOf_apply]
  · have hy' : ¬ (invertCycleAt m σ).SameCycle m y := by
      rwa [invertCycleAt_sameCycle_iff]
    rw [invertCycleAt_apply_of_not_sameCycle (invertCycleAt m σ) m y hy',
      invertCycleAt_apply_of_not_sameCycle σ m y hy]

theorem sign_invertCycleAt {n : ℕ} (σ : Equiv.Perm (Fin n)) (m : Fin n) :
    Equiv.Perm.sign (invertCycleAt m σ) = Equiv.Perm.sign σ := by
  have h1 : σ = (σ.cycleOf m) * ((σ.cycleOf m)⁻¹ * σ) := by simp
  have h2 : invertCycleAt m σ = (σ.cycleOf m)⁻¹ * ((σ.cycleOf m)⁻¹ * σ) := rfl
  conv_lhs => rw [h2, map_mul, map_inv]
  conv_rhs => rw [h1, map_mul]
  congr 1
  simp [Int.units_inv_eq_self]

private lemma cycleProd_invertCycleAt_eq_star {n : ℕ}
    {H : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hH : H.IsHermitian)
    (σ : Equiv.Perm (Fin n)) (m : Fin n) :
    cycleProd H (invertCycleAt m σ) m = star (cycleProd H σ m) := by
  have hcyc : (invertCycleAt m σ).cycleOf m = (σ.cycleOf m)⁻¹ :=
    invertCycleAt_cycleOf_self σ m
  have hsupp : ((invertCycleAt m σ).cycleOf m).support = (σ.cycleOf m).support := by
    rw [hcyc, Equiv.Perm.support_inv]
  by_cases hm : σ m = m
  · have hm' : invertCycleAt m σ m = m := by
      rw [invertCycleAt_apply_of_sameCycle σ m m (Equiv.Perm.SameCycle.refl σ m)]
      apply (σ.cycleOf m).injective
      have hinv : (σ.cycleOf m) ((σ.cycleOf m)⁻¹ m) = m := Equiv.apply_symm_apply _ _
      rw [hinv, Equiv.Perm.cycleOf_apply_self, hm]
    have hdiag : star (H m m) = H m m := by
      have := congrFun (congrFun hH.eq m) m
      simpa [Matrix.conjTranspose_apply] using this
    rw [cycleProd_def H (invertCycleAt m σ) m, cycleProd_def H σ m,
      ite_eq_left_of_eq_true _ _ (eq_true hm'),
      ite_eq_left_of_eq_true _ _ (eq_true hm), hdiag]
  · have hm' : invertCycleAt m σ m ≠ m := by
      rw [invertCycleAt_apply_of_sameCycle σ m m (Equiv.Perm.SameCycle.refl σ m)]
      intro h
      apply hm
      have h1 := congrArg (σ.cycleOf m) h
      have hinv : (σ.cycleOf m) ((σ.cycleOf m)⁻¹ m) = m := Equiv.apply_symm_apply _ _
      rw [hinv, Equiv.Perm.cycleOf_apply_self] at h1
      exact h1.symm
    by_cases hmax : ∀ x ∈ (σ.cycleOf m).support, x ≤ m
    · have hmax' : ∀ x ∈ ((invertCycleAt m σ).cycleOf m).support, x ≤ m := hsupp ▸ hmax
      rw [chainProd_eq_cycleProd H σ m hm hmax,
        chainProd_eq_cycleProd H (invertCycleAt m σ) m hm' hmax',
        star_chainProd_of_isHermitian hH, hsupp]
      set k := (σ.cycleOf m).support.card
      have hord : (σ ^ k) m = m := by
        rw [← cycleOf_pow_apply σ m]
        change ((σ.cycleOf m) ^ (σ.cycleOf m).support.card) m = m
        rw [perm_cycle_len_eq σ m hm, pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq]
      congr 2
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
      simp only [List.length_reverse, List.length_map, List.length_range] at hi₁ hi₂
      rw [List.getElem_reverse]
      simp only [List.getElem_map, List.getElem_range]
      have hlen : (List.map (fun t ↦ (σ ^ (t + 1)) m) (List.range (k - 1))).length = k - 1 := by
        simp
      have hsub :
          (List.map (fun t ↦ (σ ^ (t + 1)) m) (List.range (k - 1))).length - 1 - i + 1 =
            k - (i + 1) := by
        rw [hlen]; omega
      rw [hsub]
      have h1 : ((invertCycleAt m σ) ^ (i + 1)) m = (σ ^ (-(i + 1 : ℤ))) m := by
        rw [← zpow_natCast, invertCycleAt_zpow_of_sameCycle σ m (↑(i + 1)) m
          (Equiv.Perm.SameCycle.refl σ m)]
        congr 1
      have h2 : (σ ^ (k - (i + 1))) m = (σ ^ (-(i + 1 : ℤ))) m := by
        have hmul : (σ ^ (i + 1)) ((σ ^ (k - (i + 1))) m) = (σ ^ k) m := by
          rw [← Equiv.Perm.mul_apply, ← pow_add]
          congr 2
          omega
        rw [hord] at hmul
        have := congrArg ((σ ^ (i + 1))⁻¹ : Equiv.Perm (Fin n)) hmul
        rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.coe_one, id_eq] at this
        rw [this, ← zpow_natCast, ← _root_.zpow_neg]
        congr 1
      exact h1.trans h2.symm
    · have hmax' : ¬ ∀ x ∈ ((invertCycleAt m σ).cycleOf m).support, x ≤ m := hsupp ▸ hmax
      rw [cycleProd_def H (invertCycleAt m σ) m, cycleProd_def H σ m,
        ite_eq_right_of_eq_false _ _ (eq_false hm'),
        ite_eq_right_of_eq_false _ _ (eq_false hmax'),
        ite_eq_right_of_eq_false _ _ (eq_false hm),
        ite_eq_right_of_eq_false _ _ (eq_false hmax)]
      simp

private lemma cycleProd_invertCycleAt_of_not_sameCycle {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (σ : Equiv.Perm (Fin n))
    {m x : Fin n} (hmx : ¬ σ.SameCycle m x) :
    cycleProd A (invertCycleAt m σ) x = cycleProd A σ x := by
  have hcyc : (invertCycleAt m σ).cycleOf x = σ.cycleOf x :=
    invertCycleAt_cycleOf_of_not_sameCycle σ hmx
  have happ : invertCycleAt m σ x = σ x :=
    invertCycleAt_apply_of_not_sameCycle σ m x hmx
  have hpow : ∀ t : ℕ, ((invertCycleAt m σ) ^ t) x = (σ ^ t) x := by
    intro t
    rw [← zpow_natCast, invertCycleAt_zpow_of_not_sameCycle σ m t x hmx, zpow_natCast]
  rw [cycleProd_def, cycleProd_def, happ, hcyc]
  by_cases hfx : σ x = x
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hfx), ite_eq_left_of_eq_true _ _ (eq_true hfx)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hfx), ite_eq_right_of_eq_false _ _ (eq_false hfx)]
    by_cases hmax : ∀ y ∈ (σ.cycleOf x).support, y ≤ x
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hmax), ite_eq_left_of_eq_true _ _ (eq_true hmax)]
      apply List.foldl_ext
      intro acc t _
      rw [hpow t, hpow (t + 1)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hmax),
        ite_eq_right_of_eq_false _ _ (eq_false hmax)]

private lemma cycleProd_eq_one_of_not_max {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (σ : Equiv.Perm (Fin n)) (m : Fin n) (hx : ∃ x ∈ (σ.cycleOf m).support, m < x) :
    cycleProd A σ m = 1 := by
  by_cases hm : σ m = m
  · obtain ⟨x, hx1, _⟩ := hx
    have hns : ¬ σ.SameCycle m x := by
      rintro ⟨k, hk⟩
      have hfix : ∀ t : ℤ, (σ ^ t) m = m := by
        intro t
        induction t using Int.induction_on with
        | zero => rfl
        | succ t ih => rw [zpow_add_one_apply, ih, hm]
        | pred t ih =>
          have hm' : σ⁻¹ m = m := by apply σ.injective; simpa using hm.symm
          rw [zpow_sub_one_apply, ih, hm']
      rw [hfix k] at hk
      subst hk
      exact absurd (Equiv.Perm.cycleOf_apply_self σ m ▸ hm) (Equiv.Perm.mem_support.mp hx1)
    exact absurd (Equiv.Perm.cycleOf_apply_of_not_sameCycle hns) (Equiv.Perm.mem_support.mp hx1)
  · have hnot : ¬ ∀ x ∈ (σ.cycleOf m).support, x ≤ m := by
      intro hall
      obtain ⟨x, hx1, hx2⟩ := hx
      exact absurd (hall x hx1) (not_le_of_gt hx2)
    rw [cycleProd_def, ite_eq_right_of_eq_false _ _ (eq_false hm),
      ite_eq_right_of_eq_false _ _ (eq_false hnot)]

private lemma cycleProd_eq_one_of_sameCycle_lt {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (σ : Equiv.Perm (Fin n))
    {a b : Fin n} (hab : σ.SameCycle a b) (hlt : a < b) :
    cycleProd A σ a = 1 := by
  by_cases ha : σ a = a
  · obtain ⟨k, hk⟩ := hab
    have hfix : ∀ t : ℤ, (σ ^ t) a = a := by
      intro t
      induction t using Int.induction_on with
      | zero => rfl
      | succ t ih => rw [zpow_add_one_apply, ih, ha]
      | pred t ih =>
        have ha' : σ⁻¹ a = a := by apply σ.injective; simpa using ha.symm
        rw [zpow_sub_one_apply, ih, ha']
    rw [hfix k] at hk
    exact absurd (hk ▸ hlt) (lt_irrefl _)
  · apply cycleProd_eq_one_of_not_max A σ a
    refine ⟨b, Equiv.Perm.mem_support.mpr ?_, hlt⟩
    rw [hab.cycleOf_apply]
    intro hσb
    apply ha
    have hba : σ.SameCycle b a := hab.symm
    obtain ⟨k, hk⟩ := hba
    have hfix : ∀ t : ℤ, (σ ^ t) b = b := by
      intro t
      induction t using Int.induction_on with
      | zero => rfl
      | succ t ih => rw [zpow_add_one_apply, ih, hσb]
      | pred t ih =>
        have hb' : σ⁻¹ b = b := by apply σ.injective; simpa using hσb.symm
        rw [zpow_sub_one_apply, ih, hb']
    rw [hfix k] at hk
    subst hk
    exact hσb

private lemma invertCycleAt_eq_of_sameCycle {n : ℕ} (σ : Equiv.Perm (Fin n)) {m x : Fin n}
    (hmx : σ.SameCycle m x) :
    invertCycleAt m σ = invertCycleAt x σ := by
  simp only [invertCycleAt, hmx.cycleOf_eq]

private lemma re_cycleProd_invertCycleAt {n : ℕ}
    {H : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hH : H.IsHermitian)
    (σ : Equiv.Perm (Fin n)) (m x : Fin n) :
    (cycleProd H (invertCycleAt m σ) x).re = (cycleProd H σ x).re := by
  by_cases hmx : σ.SameCycle m x
  · rw [invertCycleAt_eq_of_sameCycle σ hmx, cycleProd_invertCycleAt_eq_star hH]
    simp
  · rw [cycleProd_invertCycleAt_of_not_sameCycle H σ hmx]

private lemma cycleProd_invertCycleAt_of_lt {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (σ : Equiv.Perm (Fin n))
    {a b : Fin n} (hab : b < a) :
    cycleProd A (invertCycleAt a σ) b = cycleProd A σ b := by
  by_cases hsame : σ.SameCycle a b
  · have hsame' : (invertCycleAt a σ).SameCycle a b :=
      (invertCycleAt_sameCycle_iff σ a a b).mpr hsame
    rw [cycleProd_eq_one_of_sameCycle_lt A (invertCycleAt a σ) hsame'.symm hab,
      cycleProd_eq_one_of_sameCycle_lt A σ hsame.symm hab]
  · exact cycleProd_invertCycleAt_of_not_sameCycle A σ hsame

private lemma foldl_mul_eq_prod {α : Type*} (l : List α) (g : α → Quaternion ℝ)
    (q : Quaternion ℝ) :
    l.foldl (fun acc x ↦ acc * g x) q = q * (l.map g).prod := by
  induction l generalizing q with
  | nil => simp
  | cons a l ih => simp [ih, mul_assoc]

private lemma perm_split_sum_replace_re {n : ℕ}
    {H : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hH : H.IsHermitian)
    (l₁ l₂ : List (Fin n)) (a : Fin n) (hlt : ∀ b ∈ l₂, b < a) :
    (∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) •
        ((l₁.map fun x ↦ ((cycleProd H σ x).re : Quaternion ℝ)).prod *
          cycleProd H σ a * (l₂.map (cycleProd H σ)).prod)) =
    ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) •
        ((l₁.map fun x ↦ ((cycleProd H σ x).re : Quaternion ℝ)).prod *
          ((cycleProd H σ a).re : Quaternion ℝ) * (l₂.map (cycleProd H σ)).prod) := by
  let invA : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
    ⟨invertCycleAt a, invertCycleAt a, invertCycleAt_involutive a, invertCycleAt_involutive a⟩
  have hsum_inv :
      (∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) •
          ((l₁.map fun x ↦ ((cycleProd H σ x).re : Quaternion ℝ)).prod *
            cycleProd H σ a * (l₂.map (cycleProd H σ)).prod)) =
      ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) •
          ((l₁.map fun x ↦ ((cycleProd H σ x).re : Quaternion ℝ)).prod *
            star (cycleProd H σ a) * (l₂.map (cycleProd H σ)).prod) := by
    refine Fintype.sum_equiv invA _ _ fun σ ↦ ?_
    change ((Equiv.Perm.sign σ : ℤ) : ℝ) •
        ((l₁.map fun x ↦ ((cycleProd H σ x).re : Quaternion ℝ)).prod *
          cycleProd H σ a * (l₂.map (cycleProd H σ)).prod) =
      ((Equiv.Perm.sign (invertCycleAt a σ) : ℤ) : ℝ) •
        ((l₁.map fun x ↦ ((cycleProd H (invertCycleAt a σ) x).re : Quaternion ℝ)).prod *
          star (cycleProd H (invertCycleAt a σ) a) *
          (l₂.map (cycleProd H (invertCycleAt a σ))).prod)
    rw [sign_invertCycleAt, cycleProd_invertCycleAt_eq_star hH, star_star]
    have h1 : l₁.map (fun x ↦ ((cycleProd H (invertCycleAt a σ) x).re : Quaternion ℝ)) =
        l₁.map (fun x ↦ ((cycleProd H σ x).re : Quaternion ℝ)) := by
      refine List.map_congr_left fun x _ ↦ ?_
      rw [re_cycleProd_invertCycleAt hH]
    have h2 : l₂.map (cycleProd H (invertCycleAt a σ)) = l₂.map (cycleProd H σ) := by
      refine List.map_congr_left fun b hb ↦ ?_
      exact cycleProd_invertCycleAt_of_lt H σ (hlt b hb)
    rw [h1, h2]
  have hdouble :
      (∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) •
          ((l₁.map fun x ↦ ((cycleProd H σ x).re : Quaternion ℝ)).prod *
            cycleProd H σ a * (l₂.map (cycleProd H σ)).prod)) * 2 =
      (∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) •
          ((l₁.map fun x ↦ ((cycleProd H σ x).re : Quaternion ℝ)).prod *
            ((cycleProd H σ a).re : Quaternion ℝ) * (l₂.map (cycleProd H σ)).prod)) * 2 := by
    calc
      (∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) •
          ((l₁.map fun x ↦ ((cycleProd H σ x).re : Quaternion ℝ)).prod *
            cycleProd H σ a * (l₂.map (cycleProd H σ)).prod)) * 2
          = (∑ σ : Equiv.Perm (Fin n),
              ((Equiv.Perm.sign σ : ℤ) : ℝ) •
                ((l₁.map fun x ↦ ((cycleProd H σ x).re : Quaternion ℝ)).prod *
                  cycleProd H σ a * (l₂.map (cycleProd H σ)).prod)) +
            (∑ σ : Equiv.Perm (Fin n),
              ((Equiv.Perm.sign σ : ℤ) : ℝ) •
                ((l₁.map fun x ↦ ((cycleProd H σ x).re : Quaternion ℝ)).prod *
                  star (cycleProd H σ a) * (l₂.map (cycleProd H σ)).prod)) := by
            conv_rhs => rw [← hsum_inv, ← mul_two]
      _ = ∑ σ : Equiv.Perm (Fin n),
            ((Equiv.Perm.sign σ : ℤ) : ℝ) •
              ((l₁.map fun x ↦ ((cycleProd H σ x).re : Quaternion ℝ)).prod *
                (cycleProd H σ a + star (cycleProd H σ a)) *
                (l₂.map (cycleProd H σ)).prod) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            rw [← smul_add, ← add_mul, ← mul_add]
      _ = ∑ σ : Equiv.Perm (Fin n),
            ((Equiv.Perm.sign σ : ℤ) : ℝ) •
              ((l₁.map fun x ↦ ((cycleProd H σ x).re : Quaternion ℝ)).prod *
                (((cycleProd H σ a).re : Quaternion ℝ) * 2) *
                (l₂.map (cycleProd H σ)).prod) := by
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            rw [quat_re_eq_half_add_star]
      _ = (∑ σ : Equiv.Perm (Fin n),
            ((Equiv.Perm.sign σ : ℤ) : ℝ) •
              ((l₁.map fun x ↦ ((cycleProd H σ x).re : Quaternion ℝ)).prod *
                ((cycleProd H σ a).re : Quaternion ℝ) *
                (l₂.map (cycleProd H σ)).prod)) * 2 := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            rw [smul_mul_assoc]
            congr 1
            rw [two_eq_coe_two]
            calc
              (l₁.map fun x ↦ ((cycleProd H σ x).re : Quaternion ℝ)).prod *
                  (((cycleProd H σ a).re : Quaternion ℝ) * ((2 : ℝ) : Quaternion ℝ)) *
                  (l₂.map (cycleProd H σ)).prod
                  = (l₁.map fun x ↦ ((cycleProd H σ x).re : Quaternion ℝ)).prod *
                      ((cycleProd H σ a).re : Quaternion ℝ) *
                      (((2 : ℝ) : Quaternion ℝ) * (l₂.map (cycleProd H σ)).prod) := by
                    simp [mul_assoc]
              _ = (l₁.map fun x ↦ ((cycleProd H σ x).re : Quaternion ℝ)).prod *
                    ((cycleProd H σ a).re : Quaternion ℝ) *
                    ((l₂.map (cycleProd H σ)).prod * ((2 : ℝ) : Quaternion ℝ)) := by
                    rw [real_coe_mul_comm]
              _ = (l₁.map fun x ↦ ((cycleProd H σ x).re : Quaternion ℝ)).prod *
                    ((cycleProd H σ a).re : Quaternion ℝ) *
                    (l₂.map (cycleProd H σ)).prod * ((2 : ℝ) : Quaternion ℝ) := by
                    simp [mul_assoc]
  have htwo : (2 : Quaternion ℝ) ≠ 0 := by
    rw [two_eq_coe_two]
    intro h
    have := congrArg QuaternionAlgebra.re h
    norm_num at this
  exact mul_right_cancel₀ htwo hdouble

private lemma perm_prefix_replace_re {n : ℕ}
    {H : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hH : H.IsHermitian) :
    ∀ (l₂ l₁ : List (Fin n)), l₂.Pairwise (· > ·) →
      (∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) •
          ((l₁.map fun x ↦ ((cycleProd H σ x).re : Quaternion ℝ)).prod *
            (l₂.map (cycleProd H σ)).prod)) =
      ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) •
          ((l₁.map fun x ↦ ((cycleProd H σ x).re : Quaternion ℝ)).prod *
            (l₂.map fun x ↦ ((cycleProd H σ x).re : Quaternion ℝ)).prod)
  | [], _, _ => by simp
  | a :: l₂, l₁, hp => by
    rw [List.pairwise_cons] at hp
    have hstep := perm_split_sum_replace_re hH l₁ l₂ a hp.1
    have ih := perm_prefix_replace_re hH l₂ (l₁ ++ [a]) hp.2
    simp only [List.map_cons, List.prod_cons, List.map_append, List.prod_append] at ih ⊢
    have hlhs :
        (∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) •
            ((l₁.map fun x ↦ ((cycleProd H σ x).re : Quaternion ℝ)).prod *
              (cycleProd H σ a * (l₂.map (cycleProd H σ)).prod))) =
        ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) •
            (((l₁.map fun x ↦ ((cycleProd H σ x).re : Quaternion ℝ)).prod *
              ((cycleProd H σ a).re : Quaternion ℝ)) *
              (l₂.map (cycleProd H σ)).prod) := by
      simp_rw [← mul_assoc]
      exact hstep
    rw [hlhs]
    have ih' :
        (∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) •
            (((l₁.map fun x ↦ ((cycleProd H σ x).re : Quaternion ℝ)).prod *
              ((cycleProd H σ a).re : Quaternion ℝ)) *
              (l₂.map (cycleProd H σ)).prod)) =
        ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) •
            (((l₁.map fun x ↦ ((cycleProd H σ x).re : Quaternion ℝ)).prod *
              ((cycleProd H σ a).re : Quaternion ℝ)) *
              (l₂.map fun x ↦ ((cycleProd H σ x).re : Quaternion ℝ)).prod) := by
      simpa [mul_assoc] using ih
    rw [ih']
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [mul_assoc]

/-- For any quaternion Hermitian matrix $H^* = H \in \mathbb{H}^{n \times n}$, Chen's
determinant $\det H$ is a real quaternion (its imaginary parts vanish) and equals the signed sum
of real parts of its disjoint-cycle products. -/
theorem qdet_eq_sum_re_of_isHermitian {n : ℕ}
    {H : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hH : H.IsHermitian) :
    qdet H = ∑ σ : Equiv.Perm (Fin n),
      ((((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ m : Fin n, (cycleProd H σ m).re : ℝ) : Quaternion ℝ) := by
  have hpair : (List.finRange n).reverse.Pairwise (· > ·) := by
    rw [List.pairwise_reverse]
    exact List.pairwise_lt_finRange n
  have hrep := perm_prefix_replace_re hH (List.finRange n).reverse [] hpair
  simp only [List.map_nil, List.prod_nil, one_mul] at hrep
  rw [qdet_def]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      permTerm H σ = ((Equiv.Perm.sign σ : ℤ) : ℝ) •
        ((List.finRange n).reverse.map (cycleProd H σ)).prod := fun σ ↦ by
    rw [permTerm_def, foldl_mul_eq_prod, one_mul]
  simp_rw [hterm]
  rw [hrep]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hprod : ∀ l : List (Fin n),
      (l.map fun x ↦ ((cycleProd H σ x).re : Quaternion ℝ)).prod =
        (((l.map fun x ↦ (cycleProd H σ x).re).prod : ℝ) : Quaternion ℝ) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.prod_cons, ih]
      ext <;> simp
  rw [hprod, List.map_reverse, List.prod_reverse, ← Fin.prod_univ_def]
  ext <;> simp

/-- Chen's determinant of any quaternion Hermitian matrix $H^* = H$ is a real number. -/
theorem qdet_isReal_of_isHermitian {n : ℕ}
    {H : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hH : H.IsHermitian) :
    qdet H = (((qdet H).re : ℝ) : Quaternion ℝ) := by
  rw [qdet_eq_sum_re_of_isHermitian hH]
  have hsum : ∀ (s : Finset (Equiv.Perm (Fin n))) (f : Equiv.Perm (Fin n) → ℝ),
      ∑ σ ∈ s, (f σ : Quaternion ℝ) = ((∑ σ ∈ s, f σ : ℝ) : Quaternion ℝ) := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [hsum]
  ext <;> simp

/-! ### 2. Permutation similarity invariance of `qdet` on Hermitian matrices -/

private lemma conjTranspose_permMatrix_mul_mul_permMatrix {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    ((π.permMatrix (Quaternion ℝ))ᴴ * A * π.permMatrix (Quaternion ℝ)) i j =
      A (π⁻¹ i) (π⁻¹ j) := by
  rw [Matrix.conjTranspose_permMatrix]
  simp only [Matrix.mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_some_iff]
  have hL : ∀ k : Fin n,
      (∑ x : Fin n, (if π⁻¹ i = x then (1 : Quaternion ℝ) else 0) * A x k) = A (π⁻¹ i) k := by
    intro k
    rw [Finset.sum_eq_single (π⁻¹ i)]
    · simp
    · intro x _ hx
      have hne : ¬ (π⁻¹ i = x) := hx.symm
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne), zero_mul]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  simp_rw [hL]
  rw [Finset.sum_eq_single (π⁻¹ j)]
  · simp
  · intro k _ hk
    have hne : ¬ (π k = j) := fun h ↦ hk (by subst h; simp)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hne), mul_zero]
  · intro h
    exact (h (Finset.mem_univ _)).elim

private lemma chainProd_list_rotate {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    ∀ (u v : List (Fin n)) (x z : Fin n),
      (chainProd A x (u ++ z :: v ++ [x])).re = (chainProd A z (v ++ x :: u ++ [z])).re := by
  intro u v x z
  have h := re_chainProd_rotate A u v x z
  simpa [List.append_assoc] using h

private lemma chainProd_eq_cycleProd_of_mem_cycleFactorsFinset {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (σ c : Equiv.Perm (Fin n))
    (hc : c ∈ σ.cycleFactorsFinset) (m : Fin n) (hmc : m ∈ c.support)
    (hmax : ∀ x ∈ c.support, x ≤ m) :
    cycleProd A σ m =
      chainProd A m
        ((List.range (c.support.card - 1)).map (fun t ↦ (c ^ (t + 1)) m) ++ [m]) := by
  have hc_eq : c = σ.cycleOf m :=
    (Equiv.Perm.eq_cycleOf_of_mem_cycleFactorsFinset_iff σ c hc m).mpr hmc
  have hσm : σ m ≠ m := by
    have hcm : c m ≠ m := Equiv.Perm.mem_support.mp hmc
    have hcm2 : c m = σ m := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 m hmc
    exact hcm2 ▸ hcm
  rw [chainProd_eq_cycleProd A σ m hσm (hc_eq ▸ hmax)]
  refine congrArg (chainProd A m) ?_
  have hpow : ∀ t : ℕ, (c ^ (t + 1)) m = (σ ^ (t + 1)) m := by
    intro t
    have hpow' : ∀ k : ℕ, (σ.cycleOf m ^ k) m = (σ ^ k) m := fun k ↦ cycleOf_pow_apply σ m k
    rw [hc_eq]
    exact hpow' (t + 1)
  rw [← hc_eq]
  simp only [List.append_cancel_right_eq]
  exact List.map_congr_left fun t _ ↦ (hpow t).symm

private lemma chainProd_map_equiv {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (π : Equiv.Perm (Fin n)) :
    ∀ (ys : List (Fin n)) (x : Fin n),
      chainProd (Matrix.of fun i j ↦ A (π⁻¹ i) (π⁻¹ j)) (π x) (ys.map π) =
        chainProd A x ys
  | [], x => by simp
  | y :: ys, x => by
    simp only [List.map_cons, chainProd_cons, Matrix.of_apply]
    have hx : π⁻¹ (π x) = x := Equiv.symm_apply_apply π x
    have hy : π⁻¹ (π y) = y := Equiv.symm_apply_apply π y
    rw [hx, hy, chainProd_map_equiv A π ys y]

private lemma chainProd_cycle_shift_one_re {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (c : Equiv.Perm (Fin n)) (hc : c.IsCycle) (x : Fin n) (_hx : x ∈ c.support) :
    (chainProd A x
      ((List.range (c.support.card - 1)).map (fun t ↦ (c ^ (t + 1)) x) ++ [x])).re =
    (chainProd A (c x)
      ((List.range (c.support.card - 1)).map (fun t ↦ (c ^ (t + 1)) (c x)) ++ [c x])).re := by
  have htwo : 2 ≤ c.support.card := hc.two_le_card_support
  set k := c.support.card
  have hk1 : k - 1 = (k - 2) + 1 := by omega
  have hord : (c ^ k) x = x := by
    have hk_ord : c.support.card = orderOf c := hc.orderOf.symm
    change (c ^ c.support.card) x = x
    rw [hk_ord, pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq]
  have hleft :
      ((List.range (k - 1)).map (fun t ↦ (c ^ (t + 1)) x) ++ [x]) =
        [] ++ (c x :: ((List.range (k - 2)).map (fun t ↦ (c ^ (t + 1)) (c x)) ++ [x])) := by
    rw [hk1, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [zero_add, pow_one, Function.comp_def, List.nil_append, List.cons_append]
    have hmap :
        List.map (fun x_1 ↦ (c ^ (x_1 + 1 + 1)) x) (List.range (k - 2)) =
          List.map (fun t ↦ (c ^ (t + 1)) (c x)) (List.range (k - 2)) := by
      refine List.map_congr_left fun t _ ↦ ?_
      rw [pow_succ, Equiv.Perm.mul_apply]
    rw [hmap]
  have hright :
      ((List.range (k - 1)).map (fun t ↦ (c ^ (t + 1)) (c x)) ++ [c x]) =
        ((List.range (k - 2)).map (fun t ↦ (c ^ (t + 1)) (c x)) ++ x :: [] ++ [c x]) := by
    rw [hk1, List.range_succ, List.map_append, List.map_singleton]
    congr 2
    rw [← Equiv.Perm.mul_apply, ← pow_succ, show k - 2 + 1 + 1 = k from by omega, hord]
  have hleft' :
      ((List.range (k - 1)).map (fun t ↦ (c ^ (t + 1)) x) ++ [x]) =
        [] ++ c x :: (List.map (fun t ↦ (c ^ (t + 1)) (c x)) (List.range (k - 2))) ++ [x] := by
    simpa [List.append_assoc] using hleft
  rw [hleft', hright]
  exact chainProd_list_rotate A [] ((List.range (k - 2)).map (fun t ↦ (c ^ (t + 1)) (c x))) x (c x)

private lemma chainProd_cycle_pow_re {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (c : Equiv.Perm (Fin n)) (hc : c.IsCycle) (x : Fin n) (hx : x ∈ c.support) :
    ∀ t : ℕ,
      (chainProd A ((c ^ t) x)
        ((List.range (c.support.card - 1)).map (fun s ↦ (c ^ (s + 1)) ((c ^ t) x)) ++
          [(c ^ t) x])).re =
      (chainProd A x
        ((List.range (c.support.card - 1)).map (fun s ↦ (c ^ (s + 1)) x) ++ [x])).re
  | 0 => rfl
  | t + 1 => by
    have hmem : (c ^ t) x ∈ c.support := by
      rw [Equiv.Perm.mem_support] at hx ⊢
      intro hfix
      apply hx
      have hcomm : (c ^ t) (c x) = c ((c ^ t) x) := by
        rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ, ← pow_succ']
      exact (c ^ t).injective (by rw [hcomm, hfix])
    have hstep := chainProd_cycle_shift_one_re A c hc ((c ^ t) x) hmem
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact hstep.symm.trans (chainProd_cycle_pow_re A c hc x hx t)

private lemma chainProd_cycle_rotate_re {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (c : Equiv.Perm (Fin n)) (hc : c.IsCycle) (m₁ m₂ : Fin n)
    (hm₁ : m₁ ∈ c.support) (hm₂ : m₂ ∈ c.support) :
    (chainProd A m₁
      ((List.range (c.support.card - 1)).map (fun t ↦ (c ^ (t + 1)) m₁) ++ [m₁])).re =
    (chainProd A m₂
      ((List.range (c.support.card - 1)).map (fun t ↦ (c ^ (t + 1)) m₂) ++ [m₂])).re := by
  have hsame : c.SameCycle m₁ m₂ :=
    hc.sameCycle (Equiv.Perm.mem_support.mp hm₁) (Equiv.Perm.mem_support.mp hm₂)
  obtain ⟨t, _, ht⟩ := hsame.exists_pow_eq_of_mem_support hm₁
  rw [← ht]
  exact (chainProd_cycle_pow_re A c hc m₁ hm₁ t).symm

/-- Real part of the ordered cycle product for a single disjoint cycle $c \in S_n$. -/
noncomputable def cycleChainRe {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (c : Equiv.Perm (Fin n)) : ℝ :=
  if h : c.support.Nonempty then
    let m := c.support.max' h
    (chainProd A m
      ((List.range (c.support.card - 1)).map (fun t ↦ (c ^ (t + 1)) m) ++ [m])).re
  else 1

theorem cycleChainRe_eq_of_mem_support {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (c : Equiv.Perm (Fin n)) (hc : c.IsCycle) (x : Fin n) (hx : x ∈ c.support) :
    cycleChainRe A c =
      (chainProd A x
        ((List.range (c.support.card - 1)).map (fun t ↦ (c ^ (t + 1)) x) ++ [x])).re := by
  have hne : c.support.Nonempty := ⟨x, hx⟩
  rw [cycleChainRe, dite_eq_left_of_eq_true (eq_true hne)]
  exact chainProd_cycle_rotate_re A c hc (c.support.max' hne) x (Finset.max'_mem _ hne) hx

private lemma cycleChainRe_conj {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (π c : Equiv.Perm (Fin n)) (hc : c.IsCycle) :
    cycleChainRe (Matrix.of fun i j ↦ A (π⁻¹ i) (π⁻¹ j)) (π * c * π⁻¹) = cycleChainRe A c := by
  obtain ⟨x, hx⟩ := hc.nonempty_support
  have hx' : π x ∈ (π * c * π⁻¹).support := by
    rw [Equiv.Perm.mem_support] at hx ⊢
    intro h
    apply hx
    apply π.injective
    simpa [Equiv.Perm.mul_apply] using h
  have hc' : (π * c * π⁻¹).IsCycle := by
    obtain ⟨a, ha, hsame⟩ := hc
    refine ⟨π a, ?_, ?_⟩
    · intro h
      apply ha
      apply π.injective
      simpa [Equiv.Perm.mul_apply] using h
    · intro y hy
      have hy1 : c (π⁻¹ y) ≠ π⁻¹ y := by
        intro hfix
        apply hy
        simp only [Equiv.Perm.mul_apply]
        calc π (c (π⁻¹ y)) = π (π⁻¹ y) := congrArg π hfix
          _ = y := Equiv.apply_symm_apply _ _
      obtain ⟨k, hk⟩ := hsame hy1
      refine ⟨k, ?_⟩
      have hpow : (π * c * π⁻¹) ^ k = π * c ^ k * π⁻¹ := by simp
      rw [hpow, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      have ha_inv : π⁻¹ (π a) = a := Equiv.symm_apply_apply π a
      rw [ha_inv, hk]
      exact Equiv.apply_symm_apply π y
  rw [cycleChainRe_eq_of_mem_support _ (π * c * π⁻¹) hc' (π x) hx',
    cycleChainRe_eq_of_mem_support _ c hc x hx]
  have hsupp : (π * c * π⁻¹).support = c.support.map π.toEmbedding := by
    ext y
    simp only [Equiv.Perm.mem_support, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · intro hy
      refine ⟨π⁻¹ y, ?_, Equiv.apply_symm_apply _ _⟩
      intro hfix
      apply hy
      simp only [Equiv.Perm.mul_apply]
      calc π (c (π⁻¹ y)) = π (π⁻¹ y) := congrArg π hfix
        _ = y := Equiv.apply_symm_apply _ _
    · rintro ⟨z, hz, rfl⟩
      intro hfix
      apply hz
      apply π.injective
      simpa [Equiv.Perm.mul_apply] using hfix
  have hcard : (π * c * π⁻¹).support.card = c.support.card := by
    rw [hsupp, Finset.card_map]
  rw [hcard]
  have hlist :
      ((List.range (c.support.card - 1)).map (fun t ↦ ((π * c * π⁻¹) ^ (t + 1)) (π x)) ++ [π x]) =
        ((List.range (c.support.card - 1)).map (fun t ↦ (c ^ (t + 1)) x) ++ [x]).map π := by
    rw [List.map_append, List.map_singleton, List.map_map]
    congr 1
    refine List.map_congr_left fun t _ ↦ ?_
    have hpow : (π * c * π⁻¹) ^ (t + 1) = π * c ^ (t + 1) * π⁻¹ := by simp
    simp [hpow, Equiv.Perm.mul_apply]
  rw [hlist, chainProd_map_equiv]

theorem prod_cycleProd_re_eq_prod_cycleFactors {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (σ : Equiv.Perm (Fin n)) :
    (∏ m : Fin n, (cycleProd A σ m).re) =
      (∏ m ∈ Finset.univ.filter (fun m : Fin n ↦ σ m = m), (A m m).re) *
        ∏ c ∈ σ.cycleFactorsFinset, cycleChainRe A c := by
  let sFix : Finset (Fin n) := Finset.univ.filter fun m ↦ σ m = m
  let sMax : Finset (Fin n) :=
    Finset.univ.filter (fun m ↦ σ m ≠ m ∧ ∀ x ∈ (σ.cycleOf m).support, x ≤ m)
  let sRest : Finset (Fin n) :=
    Finset.univ.filter fun m ↦ σ m ≠ m ∧ ¬ ∀ x ∈ (σ.cycleOf m).support, x ≤ m
  have hpart : (Finset.univ : Finset (Fin n)) = sFix ∪ sMax ∪ sRest := by
    ext m
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
      sFix, sMax, sRest]
    by_cases h1 : σ m = m
    · exact ⟨fun _ ↦ Or.inl (Or.inl h1), fun _ ↦ trivial⟩
    · by_cases h2 : ∀ x ∈ (σ.cycleOf m).support, x ≤ m
      · exact ⟨fun _ ↦ Or.inl (Or.inr ⟨h1, h2⟩), fun _ ↦ trivial⟩
      · exact ⟨fun _ ↦ Or.inr ⟨h1, h2⟩, fun _ ↦ trivial⟩
  have hd1 : Disjoint sFix sMax := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [Finset.mem_filter, sFix, sMax] at hm1 hm2
    exact hm2.2.1 hm1.2
  have hd2 : Disjoint (sFix ∪ sMax) sRest := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [Finset.mem_union, Finset.mem_filter, sFix, sMax, sRest] at hm1 hm2
    rcases hm1 with ⟨_, h1⟩ | ⟨_, h1, h2⟩
    · exact hm2.2.1 h1
    · exact hm2.2.2 h2
  have hprod_split :
      (∏ m : Fin n, (cycleProd A σ m).re) =
        (∏ m ∈ sFix, (cycleProd A σ m).re) * (∏ m ∈ sMax, (cycleProd A σ m).re) *
          (∏ m ∈ sRest, (cycleProd A σ m).re) := by
    conv_lhs => rw [← Finset.prod_congr rfl (fun _ _ ↦ rfl), hpart]
    rw [Finset.prod_union hd2, Finset.prod_union hd1]
  rw [hprod_split]
  have hfix : (∏ m ∈ sFix, (cycleProd A σ m).re) = ∏ m ∈ sFix, (A m m).re := by
    refine Finset.prod_congr rfl fun m hm ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sFix] at hm
    rw [cycleProd_def, ite_eq_left_of_eq_true _ _ (eq_true hm)]
  have hrest : (∏ m ∈ sRest, (cycleProd A σ m).re) = 1 := by
    refine Finset.prod_eq_one fun m hm ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sRest] at hm
    rw [cycleProd_def, ite_eq_right_of_eq_false _ _ (eq_false hm.1),
      ite_eq_right_of_eq_false _ _ (eq_false hm.2)]
    simp
  rw [hfix, hrest, mul_one]
  congr 1
  refine Finset.prod_bij (fun m _ ↦ σ.cycleOf m) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sMax] at hm
    exact Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Equiv.Perm.mem_support.mpr hm.1)
  · intro m₁ hm₁ m₂ hm₂ hEq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sMax] at hm₁ hm₂
    have hm₁_mem : m₁ ∈ (σ.cycleOf m₁).support :=
      Equiv.Perm.mem_support.mpr (by rw [Equiv.Perm.cycleOf_apply_self]; exact hm₁.1)
    have hm₂_mem : m₂ ∈ (σ.cycleOf m₂).support :=
      Equiv.Perm.mem_support.mpr (by rw [Equiv.Perm.cycleOf_apply_self]; exact hm₂.1)
    have hm₁_mem2 : m₁ ∈ (σ.cycleOf m₂).support := hEq ▸ hm₁_mem
    have hm₂_mem1 : m₂ ∈ (σ.cycleOf m₁).support := hEq.symm ▸ hm₂_mem
    exact le_antisymm (hm₂.2 m₁ hm₁_mem2) (hm₁.2 m₂ hm₂_mem1)
  · intro c hc
    have hcyc : c.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
    have hne : c.support.Nonempty := hcyc.nonempty_support
    let m := c.support.max' hne
    have hm_mem : m ∈ c.support := Finset.max'_mem c.support hne
    have hc_eq : c = σ.cycleOf m :=
      (Equiv.Perm.eq_cycleOf_of_mem_cycleFactorsFinset_iff σ c hc m).mpr hm_mem
    refine ⟨m, ?_, hc_eq.symm⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sMax]
    refine ⟨?_, ?_⟩
    · have hcm : c m ≠ m := Equiv.Perm.mem_support.mp hm_mem
      have hcm2 : c m = σ m := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 m hm_mem
      exact hcm2 ▸ hcm
    · intro x hx
      rw [← hc_eq] at hx
      exact Finset.le_max' c.support x hx
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sMax] at hm
    have hc : σ.cycleOf m ∈ σ.cycleFactorsFinset :=
      Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Equiv.Perm.mem_support.mpr hm.1)
    have hcyc : (σ.cycleOf m).IsCycle := Equiv.Perm.isCycle_cycleOf σ hm.1
    have hm_mem : m ∈ (σ.cycleOf m).support :=
      Equiv.Perm.mem_support.mpr (by rw [Equiv.Perm.cycleOf_apply_self]; exact hm.1)
    rw [cycleChainRe_eq_of_mem_support A (σ.cycleOf m) hcyc m hm_mem,
      chainProd_eq_cycleProd_of_mem_cycleFactorsFinset A σ (σ.cycleOf m) hc m hm_mem hm.2]

/-- Permutation similarity preserves Chen's determinant for quaternion Hermitian matrices:
$\det(P_\pi^* H P_\pi) = \det H$. -/
theorem qdet_permMatrix_conj {n : ℕ}
    {H : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hH : H.IsHermitian)
    (π : Equiv.Perm (Fin n)) :
    qdet ((π.permMatrix (Quaternion ℝ))ᴴ * H * π.permMatrix (Quaternion ℝ)) = qdet H := by
  have hH' : ((π.permMatrix (Quaternion ℝ))ᴴ * H * π.permMatrix (Quaternion ℝ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hH.eq, Matrix.mul_assoc]
  rw [qdet_eq_sum_re_of_isHermitian hH', qdet_eq_sum_re_of_isHermitian hH]
  let conjπ : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
    { toFun := fun σ ↦ π * σ * π⁻¹
      invFun := fun σ ↦ π⁻¹ * σ * π
      left_inv := fun σ ↦ by simp [mul_assoc]
      right_inv := fun σ ↦ by simp [mul_assoc] }
  refine (Fintype.sum_equiv conjπ _ _ fun σ ↦ ?_).symm
  change ((((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ m : Fin n, (cycleProd H σ m).re : ℝ) :
      Quaternion ℝ) =
    ((((Equiv.Perm.sign (π * σ * π⁻¹) : ℤ) : ℝ) *
      ∏ m : Fin n,
        (cycleProd ((π.permMatrix (Quaternion ℝ))ᴴ * H * π.permMatrix (Quaternion ℝ))
          (π * σ * π⁻¹) m).re : ℝ) : Quaternion ℝ)
  have hsign : Equiv.Perm.sign (π * σ * π⁻¹) = Equiv.Perm.sign σ := by
    rw [map_mul, map_mul, map_inv, mul_comm (Equiv.Perm.sign π * Equiv.Perm.sign σ),
      ← mul_assoc, inv_mul_cancel, one_mul]
  have hmat :
      ((π.permMatrix (Quaternion ℝ))ᴴ * H * π.permMatrix (Quaternion ℝ)) =
        Matrix.of fun i j ↦ H (π⁻¹ i) (π⁻¹ j) := by
    refine Matrix.ext fun i j ↦ ?_
    exact conjTranspose_permMatrix_mul_mul_permMatrix H π i j
  have hprod :
      (∏ m : Fin n, (cycleProd H σ m).re) =
        ∏ m : Fin n,
          (cycleProd ((π.permMatrix (Quaternion ℝ))ᴴ * H * π.permMatrix (Quaternion ℝ))
            (π * σ * π⁻¹) m).re := by
    rw [hmat, prod_cycleProd_re_eq_prod_cycleFactors H σ,
      prod_cycleProd_re_eq_prod_cycleFactors (Matrix.of fun i j ↦ H (π⁻¹ i) (π⁻¹ j)) (π * σ * π⁻¹)]
    congr 1
    · refine Finset.prod_bij (fun m _ ↦ π m) ?_ (fun _ _ _ _ h ↦ π.injective h) ?_ ?_
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
        simp [Equiv.Perm.mul_apply, hm]
      · intro m' hm'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm'
        refine ⟨π⁻¹ m', ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        apply π.injective
        simpa [Equiv.Perm.mul_apply] using hm'
      · intro m _
        simp
    · refine Finset.prod_bij (fun c _ ↦ π * c * π⁻¹) ?_ ?_ ?_ ?_
      · intro c hc
        exact (Equiv.Perm.mem_cycleFactorsFinset_conj σ π c).mpr hc
      · intro c₁ _ c₂ _ h
        have := congrArg (fun x ↦ π⁻¹ * x * π) h
        simpa [mul_assoc] using this
      · intro c' hc'
        refine ⟨π⁻¹ * c' * π, ?_, by simp [mul_assoc]⟩
        have hconj : π⁻¹ * c' * π ∈ (π⁻¹ * (π * σ * π⁻¹) * π).cycleFactorsFinset :=
          (Equiv.Perm.mem_cycleFactorsFinset_conj (π * σ * π⁻¹) π⁻¹ c').mpr hc'
        simpa [mul_assoc] using hconj
      · intro c hc
        exact (cycleChainRe_conj H π c (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1).symm
  rw [hsign, hprod]

end Papers.arxiv_2203_02273

end
