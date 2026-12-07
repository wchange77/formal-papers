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

public import PaperLib.LinearAlgebra.Quaternion.Interlacing
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2203_02273.QuaternionDetTransvection

/-!
# Unitary Congruence Invariance and Determinant-Eigenvalue Identity

This module establishes diagonal congruence scaling, general unitary congruence invariance, and
Lemma 2.5 for Chen's determinant $\det H$ on quaternion Hermitian matrices
from Section 2 of Yuchao He, Mengda Wu, and Yonghui Xia (`arXiv:2203.02273`).

## Main declarations

- `Papers.arxiv_2203_02273.qdet_conj_diagonal`: diagonal congruence scaling
  $\det(D^* H D) = (\prod_i |d_i|^2) \det H$.
- `Papers.arxiv_2203_02273.qdet_conj_unitary`: unitary congruence invariance
  $\det(U^* H U) = \det H$.
- `Papers.arxiv_2203_02273.qdet_conj_isUnit`: general invertible congruence scaling
  $\det(P^* H P) = r \det H$ with $r > 0$ and $r^2 = |\det \Phi(P)|$.
- `Papers.arxiv_2203_02273.qdet_eq_prod_of_unitary_diag`,
  `Papers.arxiv_2203_02273.qdet_eq_prod_quatHermitianEigenvalues`,
  `qdet_eq_prod_of_orthonormal_rightEigenpairs`: Lemma 2.5, $\det A = \prod_{i=1}^n \lambda_i(A)$.
- `Papers.arxiv_2203_02273.qdet_isUnit_iff`: invertibility equivalence $\det H \ne 0$.

## Source correspondence

- Section 2 (`main.tex`, lines 212–213): Lemma 2.5 and determinant identities used in Section 3.
-/

public section

namespace Papers.arxiv_2203_02273

open Matrix Equiv.Perm

/-! ### 1. Diagonal congruence scaling of Chen's determinant -/

private lemma star_mul_mul_re (q z : Quaternion ℝ) :
    (star q * z * q).re = Quaternion.normSq q * z.re := by
  rw [Quaternion.normSq_def']
  simp
  ring

private lemma conj_diagonal_entry {n : ℕ}
    (H : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (d : Fin n → Quaternion ℝ) (a b : Fin n) :
    ((Matrix.diagonal d)ᴴ * H * Matrix.diagonal d) a b = star (d a) * H a b * d b := by
  simp [Matrix.mul_apply, Matrix.diagonal_apply]

private lemma chainProd_conj_diagonal {n : ℕ}
    (H : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (d : Fin n → Quaternion ℝ) :
    ∀ (ys : List (Fin n)) (x z : Fin n),
      chainProd ((Matrix.diagonal d)ᴴ * H * Matrix.diagonal d) x (ys ++ [z]) =
        (((ys.map fun y ↦ Quaternion.normSq (d y)).prod : ℝ) : Quaternion ℝ) *
          (star (d x) * chainProd H x (ys ++ [z]) * d z)
  | [], x, z => by
    simp only [List.nil_append, chainProd_cons, chainProd_nil, mul_one, List.map_nil,
      List.prod_nil]
    rw [conj_diagonal_entry]
    simp
  | y :: ys, x, z => by
    have ih := chainProd_conj_diagonal H d ys y z
    simp only [List.cons_append, chainProd_cons, conj_diagonal_entry, ih,
      List.map_cons, List.prod_cons]
    set p : ℝ := (ys.map fun w ↦ Quaternion.normSq (d w)).prod
    set Q := chainProd H y (ys ++ [z])
    have hcoe : ((p : ℝ) : Quaternion ℝ) * ((Quaternion.normSq (d y) : ℝ) : Quaternion ℝ) =
        ((Quaternion.normSq (d y) * p : ℝ) : Quaternion ℝ) := by
      ext <;> simp; ring
    have h1 : d y * (((p : ℝ) : Quaternion ℝ) * (star (d y) * Q * d z)) =
        ((Quaternion.normSq (d y) * p : ℝ) : Quaternion ℝ) * (Q * d z) := by
      calc d y * (((p : ℝ) : Quaternion ℝ) * (star (d y) * Q * d z))
          = (d y * ((p : ℝ) : Quaternion ℝ)) * (star (d y) * (Q * d z)) := by
              simp only [mul_assoc]
        _ = (((p : ℝ) : Quaternion ℝ) * d y) * (star (d y) * (Q * d z)) := by
              rw [real_coe_mul_comm p (d y)]
        _ = ((p : ℝ) : Quaternion ℝ) * ((d y * star (d y)) * (Q * d z)) := by
              simp only [mul_assoc]
        _ = ((p : ℝ) : Quaternion ℝ) * (((Quaternion.normSq (d y) : ℝ) : Quaternion ℝ) *
              (Q * d z)) := by
              rw [Quaternion.self_mul_star]
        _ = ((Quaternion.normSq (d y) * p : ℝ) : Quaternion ℝ) * (Q * d z) := by
              rw [← mul_assoc ((p : ℝ) : Quaternion ℝ), hcoe]
    calc
      (star (d x) * H x y * d y) *
          (((p : ℝ) : Quaternion ℝ) * (star (d y) * Q * d z))
          = (star (d x) * H x y) * (d y * (((p : ℝ) : Quaternion ℝ) *
              (star (d y) * Q * d z))) := by simp only [mul_assoc]
      _ = (star (d x) * H x y) *
            (((Quaternion.normSq (d y) * p : ℝ) : Quaternion ℝ) * (Q * d z)) := by rw [h1]
      _ = (star (d x) * H x y * ((Quaternion.normSq (d y) * p : ℝ) : Quaternion ℝ)) *
            (Q * d z) := by simp only [mul_assoc]
      _ = (((Quaternion.normSq (d y) * p : ℝ) : Quaternion ℝ) * (star (d x) * H x y)) *
            (Q * d z) := by
              rw [real_coe_mul_comm (Quaternion.normSq (d y) * p) (star (d x) * H x y)]
      _ = ((Quaternion.normSq (d y) * p : ℝ) : Quaternion ℝ) *
            (star (d x) * (H x y * Q) * d z) := by simp only [mul_assoc]

private lemma cycle_orbit_nodup {n : ℕ} (c : Equiv.Perm (Fin n)) (hc : c.IsCycle)
    (m : Fin n) (hm : m ∈ c.support) :
    ((List.range c.support.card).map fun t ↦ (c ^ t) m).Nodup := by
  rw [List.nodup_iff_getElem?_ne_getElem?]
  intro i j hij hjlen
  rw [List.length_map, List.length_range] at hjlen
  have hilen : i < c.support.card := lt_trans hij hjlen
  rw [List.getElem?_eq_getElem (by simp [hilen]), List.getElem?_eq_getElem (by simp [hjlen])]
  simp only [List.getElem_map, List.getElem_range]
  intro heq
  injection heq with heq
  have hpow_ji : (c ^ (j - i)) m = m := by
    have hmul : (c ^ i) ((c ^ (j - i)) m) = (c ^ j) m := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hij)]
    rw [← heq] at hmul
    exact (c ^ i).injective hmul
  have h1 : c ^ (j - i) = 1 := by
    refine Equiv.Perm.ext fun y ↦ ?_
    by_cases hy : c.SameCycle m y
    · obtain ⟨k, hk⟩ := hy
      rw [← hk]
      calc ((c ^ (j - i)) ((c ^ k) m))
          = ((c ^ ((j - i : ℕ) : ℤ)) ((c ^ k) m)) := by rw [zpow_natCast]
        _ = (c ^ (((j - i : ℕ) : ℤ) + k)) m := by
            rw [← Equiv.Perm.mul_apply, ← _root_.zpow_add]
        _ = (c ^ (k + ((j - i : ℕ) : ℤ))) m := by rw [add_comm]
        _ = (c ^ k) ((c ^ ((j - i : ℕ) : ℤ)) m) := by
            rw [_root_.zpow_add, Equiv.Perm.mul_apply]
        _ = (c ^ k) m := by rw [zpow_natCast, hpow_ji]
        _ = (1 : Equiv.Perm (Fin n)) ((c ^ k) m) := rfl
    · have hcy : c y = y := by
        by_contra hne
        exact hy (hc.sameCycle (Equiv.Perm.mem_support.mp hm) hne)
      have hfixp : ∀ t : ℕ, (c ^ t) y = y := fun t ↦ by
        induction t with
        | zero => rfl
        | succ t ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hcy]
      exact hfixp (j - i)
  have hdvd : orderOf c ∣ j - i := orderOf_dvd_iff_pow_eq_one.mpr h1
  have hle : orderOf c ≤ j - i := Nat.le_of_dvd (Nat.sub_pos_of_lt hij) hdvd
  rw [hc.orderOf] at hle
  omega

private lemma cycle_orbit_toFinset {n : ℕ} (c : Equiv.Perm (Fin n)) (hc : c.IsCycle)
    (m : Fin n) (hm : m ∈ c.support) :
    ((List.range c.support.card).map fun t ↦ (c ^ t) m).toFinset = c.support := by
  have hnodup := cycle_orbit_nodup c hc m hm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [List.mem_toFinset, List.mem_map, List.mem_range] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    clear ht
    induction t with
    | zero => exact hm
    | succ t ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      rw [Equiv.Perm.mem_support] at ih ⊢
      intro hfix
      exact ih (c.injective hfix)
  · rw [List.toFinset_card_of_nodup hnodup, List.length_map, List.length_range]

private lemma cycleChainRe_conj_diagonal {n : ℕ}
    (H : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (d : Fin n → Quaternion ℝ)
    (c : Equiv.Perm (Fin n)) (hc : c.IsCycle) :
    cycleChainRe ((Matrix.diagonal d)ᴴ * H * Matrix.diagonal d) c =
      (∏ x ∈ c.support, Quaternion.normSq (d x)) * cycleChainRe H c := by
  obtain ⟨m, hm⟩ := hc.nonempty_support
  have hcard_pos : 0 < c.support.card := Finset.card_pos.mpr ⟨m, hm⟩
  set H' := (Matrix.diagonal d)ᴴ * H * Matrix.diagonal d
  rw [cycleChainRe_eq_of_mem_support H' c hc m hm,
    cycleChainRe_eq_of_mem_support H c hc m hm, chainProd_conj_diagonal H d]
  set p : ℝ := ((List.range (c.support.card - 1)).map (fun t ↦ (c ^ (t + 1)) m) |>.map
    (fun y ↦ Quaternion.normSq (d y))).prod
  have hre :
      (((p : ℝ) : Quaternion ℝ) * (star (d m) * chainProd H m
        ((List.range (c.support.card - 1)).map (fun t ↦ (c ^ (t + 1)) m) ++ [m]) * d m)).re =
      p * Quaternion.normSq (d m) * (chainProd H m
        ((List.range (c.support.card - 1)).map (fun t ↦ (c ^ (t + 1)) m) ++ [m])).re := by
    set Q := chainProd H m
      ((List.range (c.support.card - 1)).map (fun t ↦ (c ^ (t + 1)) m) ++ [m])
    have hmul : (((p : ℝ) : Quaternion ℝ) * (star (d m) * Q * d m)).re =
        p * (star (d m) * Q * d m).re := by
      simp
    rw [hmul, star_mul_mul_re, mul_assoc]
  rw [hre]
  congr 1
  have hnodup := cycle_orbit_nodup c hc m hm
  have htoFin := cycle_orbit_toFinset c hc m hm
  have hprod_fin :
      (∏ x ∈ c.support, Quaternion.normSq (d x)) =
        (((List.range c.support.card).map fun t ↦ (c ^ t) m).map
          fun y ↦ Quaternion.normSq (d y)).prod := by
    conv_lhs => rw [← htoFin]
    rw [List.prod_toFinset _ hnodup]
  have hrange : List.range c.support.card =
      0 :: (List.range (c.support.card - 1)).map (· + 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hcard_pos, List.range_succ_eq_map]
  rw [hprod_fin, hrange, List.map_cons, List.map_cons, List.prod_cons, pow_zero,
    Equiv.Perm.coe_one, id_eq, mul_comm (Quaternion.normSq (d m))]
  simp [p, List.map_map, Function.comp_def]

private lemma prod_normSq_partition {n : ℕ} (σ : Equiv.Perm (Fin n)) (d : Fin n → Quaternion ℝ) :
    (∏ m ∈ Finset.univ.filter (fun m : Fin n ↦ σ m = m), Quaternion.normSq (d m)) *
        (∏ c ∈ σ.cycleFactorsFinset, ∏ x ∈ c.support, Quaternion.normSq (d x)) =
      ∏ x : Fin n, Quaternion.normSq (d x) := by
  let sFix : Finset (Fin n) := Finset.univ.filter fun m : Fin n ↦ σ m = m
  let sMoved : Finset (Fin n) := σ.cycleFactorsFinset.biUnion Equiv.Perm.support
  have hdisj_cyc : ∀ c₁ ∈ σ.cycleFactorsFinset, ∀ c₂ ∈ σ.cycleFactorsFinset, c₁ ≠ c₂ →
      Disjoint c₁.support c₂.support := by
    intro c₁ hc₁ c₂ hc₂ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have e1 := (Equiv.Perm.eq_cycleOf_of_mem_cycleFactorsFinset_iff σ c₁ hc₁ x).mpr hx₁
    have e2 := (Equiv.Perm.eq_cycleOf_of_mem_cycleFactorsFinset_iff σ c₂ hc₂ x).mpr hx₂
    exact hne (e1.trans e2.symm)
  have hbi : (∏ c ∈ σ.cycleFactorsFinset, ∏ x ∈ c.support, Quaternion.normSq (d x)) =
      ∏ x ∈ sMoved, Quaternion.normSq (d x) :=
    (Finset.prod_biUnion hdisj_cyc).symm
  have hdisj : Disjoint sFix sMoved := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sFix] at hx₁
    simp only [Finset.mem_biUnion, sMoved] at hx₂
    obtain ⟨c, hc, hxc⟩ := hx₂
    have hcx : c x = σ x := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 x hxc
    exact Equiv.Perm.mem_support.mp hxc (hcx.trans hx₁)
  have hunion : sFix ∪ sMoved = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, sFix, sMoved, iff_true]
    by_cases hx : σ x = x
    · exact Or.inl hx
    · right
      refine ⟨σ.cycleOf x,
        Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Equiv.Perm.mem_support.mpr hx),
        Equiv.Perm.mem_support.mpr (by rw [Equiv.Perm.cycleOf_apply_self]; exact hx)⟩
  rw [hbi, ← Finset.prod_union hdisj, hunion]

/-- Diagonal congruence scaling for Chen's determinant on quaternion Hermitian matrices:
$$\det(D^* H D) = \Bigl(\prod_{i} |d_i|^2\Bigr) \det H.$$ -/
theorem qdet_conj_diagonal {n : ℕ}
    {H : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hH : H.IsHermitian)
    (d : Fin n → Quaternion ℝ) :
    qdet ((Matrix.diagonal d)ᴴ * H * Matrix.diagonal d) =
      ((∏ i : Fin n, Quaternion.normSq (d i) : ℝ) : Quaternion ℝ) * qdet H := by
  set H' := (Matrix.diagonal d)ᴴ * H * Matrix.diagonal d
  have hH' : H'.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hH.eq, ← Matrix.mul_assoc]
  rw [qdet_eq_sum_re_of_isHermitian hH', qdet_eq_sum_re_of_isHermitian hH]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      (∏ m : Fin n, (cycleProd H' σ m).re) =
        (∏ i : Fin n, Quaternion.normSq (d i)) * ∏ m : Fin n, (cycleProd H σ m).re := by
    intro σ
    rw [prod_cycleProd_re_eq_prod_cycleFactors H' σ,
      prod_cycleProd_re_eq_prod_cycleFactors H σ]
    have hfix :
        (∏ m ∈ Finset.univ.filter (fun m : Fin n ↦ σ m = m), (H' m m).re) =
          (∏ m ∈ Finset.univ.filter (fun m : Fin n ↦ σ m = m), Quaternion.normSq (d m)) *
            ∏ m ∈ Finset.univ.filter (fun m : Fin n ↦ σ m = m), (H m m).re := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      rw [show H' m m = star (d m) * H m m * d m from conj_diagonal_entry H d m m,
        star_mul_mul_re]
    have hcyc :
        (∏ c ∈ σ.cycleFactorsFinset, cycleChainRe H' c) =
          (∏ c ∈ σ.cycleFactorsFinset, ∏ x ∈ c.support, Quaternion.normSq (d x)) *
            ∏ c ∈ σ.cycleFactorsFinset, cycleChainRe H c := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun c hc ↦ ?_
      exact cycleChainRe_conj_diagonal H d c (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
    rw [hfix, hcyc]
    calc
      ((∏ m ∈ Finset.univ.filter (fun m : Fin n ↦ σ m = m), Quaternion.normSq (d m)) *
          ∏ m ∈ Finset.univ.filter (fun m : Fin n ↦ σ m = m), (H m m).re) *
          ((∏ c ∈ σ.cycleFactorsFinset, ∏ x ∈ c.support, Quaternion.normSq (d x)) *
            ∏ c ∈ σ.cycleFactorsFinset, cycleChainRe H c)
          = ((∏ m ∈ Finset.univ.filter (fun m : Fin n ↦ σ m = m), Quaternion.normSq (d m)) *
              (∏ c ∈ σ.cycleFactorsFinset, ∏ x ∈ c.support, Quaternion.normSq (d x))) *
              ((∏ m ∈ Finset.univ.filter (fun m : Fin n ↦ σ m = m), (H m m).re) *
                ∏ c ∈ σ.cycleFactorsFinset, cycleChainRe H c) := by ring
      _ = (∏ i : Fin n, Quaternion.normSq (d i)) *
            ((∏ m ∈ Finset.univ.filter (fun m : Fin n ↦ σ m = m), (H m m).re) *
              ∏ c ∈ σ.cycleFactorsFinset, cycleChainRe H c) := by
          rw [prod_normSq_partition]
  simp_rw [hterm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  ext <;> simp; ring

/-! ### 2. Real embedding determinants and elementary factorization of `GL_n(ℍ)` -/

private lemma det_phiMatrix_diagonal {n : ℕ} (d : Fin n → Quaternion ℝ) :
    (phiMatrix (Matrix.diagonal d)).det = (∏ i : Fin n, Quaternion.normSq (d i)) ^ 2 := by
  have hbd : phiMatrix (Matrix.diagonal d) =
      Matrix.blockDiagonal (fun i ↦ quatBlockPhi (d i)) := by
    ext ⟨a, i⟩ ⟨b, j⟩
    simp only [phiMatrix_apply, Matrix.diagonal_apply, Matrix.blockDiagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hbd, Matrix.det_blockDiagonal]
  simp_rw [det_quatBlockPhi]
  rw [Finset.prod_pow]

private lemma det_phiMatrix_transvectionCol {n : ℕ} {j k : Fin n} (hjk : j ≠ k)
    (lam : Quaternion ℝ) :
    (phiMatrix (transvectionCol k j lam)).det = 1 := by
  let pairs : List (Fin 4 × Fin 4) :=
    [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3),
     (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3)]
  have hmem : ∀ p : Fin 4 × Fin 4, p ∈ pairs := by decide
  have hnodup : pairs.Nodup := by decide
  let stepT (p : Fin 4 × Fin 4) : Matrix (Fin 4 × Fin n) (Fin 4 × Fin n) ℝ :=
    Matrix.transvection (p.1, j) (p.2, k) (quatBlockPhi lam p.1 p.2)
  have hsingle_mul : ∀ (p q : Fin 4 × Fin 4) (c d : ℝ),
      (Matrix.single (p.1, j) (p.2, k) c : Matrix (Fin 4 × Fin n) (Fin 4 × Fin n) ℝ) *
        Matrix.single (q.1, j) (q.2, k) d = 0 := by
    intro p q c d
    ext ⟨a, x⟩ ⟨b, y⟩
    simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun ⟨z, r⟩ _ ↦ ?_
    by_cases h1 : (p.1, j) = (a, x) ∧ (p.2, k) = (z, r)
    · have hr : r = k := congrArg Prod.snd h1.2.symm
      have hne : (q.1, j) ≠ (z, r) := fun h ↦ hjk ((congrArg Prod.snd h).trans hr)
      simp [hne]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), zero_mul]
  have hfold : ∀ (l : List (Fin 4 × Fin 4)), l.Nodup →
      (l.foldl (fun acc p ↦ acc * stepT p) 1) =
        1 + ∑ p ∈ l.toFinset, Matrix.single (p.1, j) (p.2, k) (quatBlockPhi lam p.1 p.2) ∧
      (l.foldl (fun acc p ↦ acc * stepT p) 1).det = 1 := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      intro _
      simp
    | append_singleton l a ih =>
      intro hnd
      have hnd_l : l.Nodup := List.nodup_append.mp hnd |>.1
      have ha_not : a ∉ l := fun h ↦ (List.nodup_append.mp hnd).2.2 a h a (by simp) rfl
      obtain ⟨hmat, hdet⟩ := ih hnd_l
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hmat]
      refine ⟨?_, ?_⟩
      · have hprod_zero :
            (∑ p ∈ l.toFinset, Matrix.single (p.1, j) (p.2, k) (quatBlockPhi lam p.1 p.2)) *
              Matrix.single (a.1, j) (a.2, k) (quatBlockPhi lam a.1 a.2) = 0 := by
          rw [Finset.sum_mul]
          exact Finset.sum_eq_zero fun p _ ↦ hsingle_mul p a _ _
        simp only [stepT, Matrix.transvection, Matrix.mul_add, Matrix.add_mul,
          Matrix.mul_one, Matrix.one_mul, hprod_zero, add_zero]
        rw [List.toFinset_append, show [a].toFinset = {a} by rfl, Finset.union_comm,
          ← Finset.insert_eq, Finset.sum_insert (by simpa using ha_not), add_assoc]
        abel
      · rw [← hmat, Matrix.det_mul, hdet, one_mul]
        exact Matrix.det_transvection_of_ne (a.1, j) (a.2, k)
          (fun h ↦ hjk (congrArg Prod.snd h)) _
  obtain ⟨hmat, hdet⟩ := hfold pairs hnodup
  have heq : phiMatrix (transvectionCol k j lam) =
      1 + ∑ p ∈ pairs.toFinset, Matrix.single (p.1, j) (p.2, k) (quatBlockPhi lam p.1 p.2) := by
    ext ⟨a, x⟩ ⟨b, y⟩
    rw [phiMatrix_apply, transvectionCol_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.sum_apply]
    by_cases hxy : j = x ∧ k = y
    · obtain ⟨hjx, hky⟩ := hxy
      subst hjx hky
      rw [Finset.sum_eq_single (a, b)]
      · simp [hjk]
      · intro p _ hp
        simp only [Matrix.single_apply, Prod.mk.injEq]
        split_ifs with h
        · exact absurd (Prod.ext h.1.1 h.2.1) hp
        · rfl
      · intro hnot
        exact absurd (List.mem_toFinset.mpr (hmem (a, b))) hnot
    · have hzero : (∑ p ∈ pairs.toFinset,
          (Matrix.single (p.1, j) (p.2, k) (quatBlockPhi lam p.1 p.2)) (a, x) (b, y)) = 0 := by
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        simp only [Matrix.single_apply, Prod.mk.injEq]
        split_ifs with h
        · exact absurd ⟨h.1.2, h.2.2⟩ hxy
        · rfl
      rw [hzero, add_zero]
      by_cases hax : x = y
      · subst hax
        by_cases hab : a = b <;> simp [hab, hxy]
      · simp [hax, hxy]
  rw [heq, ← hmat, hdet]

private lemma permMatrix_mul_inv_self {n : ℕ} (π : Equiv.Perm (Fin n)) :
    π.permMatrix (Quaternion ℝ) * π⁻¹.permMatrix (Quaternion ℝ) = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_some_iff, Matrix.one_apply]
  rw [Finset.sum_eq_single (π i)]
  · simp
  · intro k _ hk
    have hne : ¬ (π i = k) := hk.symm
    rw [ite_eq_right_of_eq_false _ _ (eq_false hne), zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma det_sq_phiMatrix_permMatrix {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ((phiMatrix (π.permMatrix (Quaternion ℝ))).det) ^ 2 = 1 := by
  have hunit : π.permMatrix (Quaternion ℝ) ∈ unitary (Matrix (Fin n) (Fin n) (Quaternion ℝ)) := by
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix]
    refine ⟨?_, permMatrix_mul_inv_self π⟩
    simpa using permMatrix_mul_inv_self π⁻¹
  have horth := phiMatrix_mem_unitaryGroup hunit
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] at horth
  have hdet := congrArg Matrix.det horth
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at hdet
  exact hdet

/-- Elementary matrix generation predicate over $\mathbb{H}^{n \times n}$ from identity,
column transvections, permutation matrices, invertible diagonals, and products. -/
inductive IsElemFactor : {n : ℕ} → Matrix (Fin n) (Fin n) (Quaternion ℝ) → Prop
  | one (n : ℕ) : IsElemFactor (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ))
  | transvection {n : ℕ} {j k : Fin n} (hjk : j ≠ k) (lam : Quaternion ℝ) :
      IsElemFactor (transvectionCol k j lam)
  | perm {n : ℕ} (π : Equiv.Perm (Fin n)) :
      IsElemFactor (π.permMatrix (Quaternion ℝ))
  | diag {n : ℕ} (d : Fin n → Quaternion ℝ) (hd : ∀ i, d i ≠ 0) :
      IsElemFactor (Matrix.diagonal d)
  | mul {n : ℕ} {A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)}
      (hA : IsElemFactor A) (hB : IsElemFactor B) : IsElemFactor (A * B)

private lemma isElemFactor_scale {n : ℕ} {P : Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hP : IsElemFactor P) :
    ∃ c : ℝ, 0 < c ∧ (phiMatrix P).det ^ 2 = c ^ 4 ∧
      ∀ H : Matrix (Fin n) (Fin n) (Quaternion ℝ), H.IsHermitian →
        qdet (Pᴴ * H * P) = ((c : ℝ) : Quaternion ℝ) * qdet H := by
  induction hP with
  | one =>
    exact ⟨1, zero_lt_one, by simp, fun H _ ↦ by simp⟩
  | transvection hjk lam =>
    refine ⟨1, zero_lt_one, ?_, fun H hH ↦ ?_⟩
    · rw [det_phiMatrix_transvectionCol hjk lam]; norm_num
    · rw [qdet_conj_transvection hH hjk lam]; simp
  | perm π =>
    refine ⟨1, zero_lt_one, ?_, fun H hH ↦ ?_⟩
    · rw [det_sq_phiMatrix_permMatrix π]; norm_num
    · rw [qdet_permMatrix_conj hH π]; simp
  | diag d hd =>
    have hc_pos : 0 < ∏ i : Fin n, Quaternion.normSq (d i) := by
      refine Finset.prod_pos fun i _ ↦ ?_
      rw [Quaternion.normSq_def']
      by_contra hle
      push Not at hle
      apply hd i
      ext <;> simp <;>
        nlinarith [sq_nonneg (d i).re, sq_nonneg (d i).imI,
          sq_nonneg (d i).imJ, sq_nonneg (d i).imK]
    refine ⟨∏ i : Fin n, Quaternion.normSq (d i), hc_pos, ?_, fun H hH ↦ ?_⟩
    · rw [det_phiMatrix_diagonal d]; ring
    · exact qdet_conj_diagonal hH d
  | mul _ _ ihA ihB =>
    obtain ⟨cA, hcA, hdA, hqA⟩ := ihA
    obtain ⟨cB, hcB, hdB, hqB⟩ := ihB
    refine ⟨cA * cB, mul_pos hcA hcB, ?_, fun H hH ↦ ?_⟩
    · rw [phiMatrix_mul, Matrix.det_mul, mul_pow, hdA, hdB]; ring
    · rename_i A B _ _
      have hHA : (Aᴴ * H * A).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, hH.eq, ← Matrix.mul_assoc]
      have hassoc : (A * B)ᴴ * H * (A * B) = Bᴴ * (Aᴴ * H * A) * B := by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      rw [hassoc, hqB _ hHA, hqA _ hH]
      have hcoe : ((cB : ℝ) : Quaternion ℝ) * ((cA : ℝ) : Quaternion ℝ) =
          ((cA * cB : ℝ) : Quaternion ℝ) := by
        ext <;> simp; ring
      rw [← mul_assoc, hcoe]

private lemma mul_transvectionCol_apply {n : ℕ}
    (X : Matrix (Fin n) (Fin n) (Quaternion ℝ)) {j k : Fin n} (hjk : j ≠ k)
    (lam : Quaternion ℝ) (a b : Fin n) :
    (X * transvectionCol k j lam) a b =
      if b = k then X a k + X a j * lam else X a b := by
  simp only [Matrix.mul_apply, transvectionCol_apply, mul_add, mul_ite, mul_one, mul_zero,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hbk : b = k
  · subst hbk
    have hsum : (∑ x : Fin n, if j = x ∧ b = b then X a x * lam else 0) = X a j * lam := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro c _ hcj
        simp [hcj.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp
  · have hsum : (∑ x : Fin n, if j = x ∧ k = b then X a x * lam else 0) = 0 :=
      Finset.sum_eq_zero fun c _ ↦ by simp [Ne.symm hbk]
    simp [hsum, hbk]

private lemma isElemFactor_exists_inv {n : ℕ} {A : Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hA : IsElemFactor A) :
    ∃ B, IsElemFactor B ∧ A * B = 1 ∧ B * A = 1 := by
  induction hA with
  | one =>
    exact ⟨1, IsElemFactor.one _, Matrix.one_mul _, Matrix.one_mul _⟩
  | transvection hjk lam =>
    rename_i j k
    refine ⟨transvectionCol k j (-lam), IsElemFactor.transvection hjk (-lam), ?_, ?_⟩ <;>
    · refine Matrix.ext fun a b ↦ ?_
      rw [mul_transvectionCol_apply _ hjk, transvectionCol_apply]
      by_cases hbk : b = k
      · subst hbk
        by_cases hak : a = b
        · subst hak
          simp [hjk, Ne.symm hjk]
        · by_cases haj : a = j
          · subst haj
            simp [hjk, Ne.symm hjk]
          · simp [hak, haj, Ne.symm haj]
      · simp [hbk, Ne.symm hbk, Matrix.one_apply]
  | perm π =>
    refine ⟨π⁻¹.permMatrix (Quaternion ℝ), IsElemFactor.perm π⁻¹,
      permMatrix_mul_inv_self π, by simpa using permMatrix_mul_inv_self π⁻¹⟩
  | diag d hd =>
    refine ⟨Matrix.diagonal (fun i ↦ (d i)⁻¹),
      IsElemFactor.diag _ (fun i ↦ inv_ne_zero (hd i)), ?_, ?_⟩ <;>
    · refine Matrix.ext fun i j ↦ ?_
      by_cases hij : i = j
      · subst hij; simp [mul_inv_cancel₀ (hd i), inv_mul_cancel₀ (hd i)]
      · simp [hij]
  | mul _ _ ihA ihB =>
    obtain ⟨B₁, hB₁, hAB₁, hBA₁⟩ := ihA
    obtain ⟨B₂, hB₂, hAB₂, hBA₂⟩ := ihB
    rename_i A B _ _
    refine ⟨B₂ * B₁, IsElemFactor.mul hB₂ hB₁, ?_, ?_⟩
    · calc (A * B) * (B₂ * B₁) = A * (B * B₂) * B₁ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hAB₂, Matrix.mul_one, hAB₁]
    · calc (B₂ * B₁) * (A * B) = B₂ * (B₁ * A) * B := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hBA₁, Matrix.mul_one, hBA₂]

private lemma borderOne_mul {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    borderOne (A * B) = borderOne A * borderOne B := by
  refine Matrix.ext fun i j ↦ ?_
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [Matrix.mul_apply, Fin.sum_univ_castSucc]

private lemma isElemFactor_borderOne {n : ℕ} {A : Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hA : IsElemFactor A) : IsElemFactor (borderOne A) := by
  induction hA with
  | one =>
    have h1 : borderOne (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) = 1 := by
      refine Matrix.ext fun i j ↦ ?_
      induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
        simp [Matrix.one_apply, Fin.castSucc_ne_last, Ne.symm]
    rw [h1]
    exact IsElemFactor.one (n + 1)
  | transvection hjk lam =>
    rename_i j k
    have ht : borderOne (transvectionCol k j lam) =
        transvectionCol k.castSucc j.castSucc lam := by
      refine Matrix.ext fun a b ↦ ?_
      induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
        simp [transvectionCol_apply, Fin.castSucc_ne_last, Ne.symm]
    rw [ht]
    exact IsElemFactor.transvection (Fin.castSucc_injective n |>.ne hjk) lam
  | perm π =>
    let subEq : Fin n ≃ { x : Fin (n + 1) // x ≠ Fin.last n } :=
      { toFun := fun i ↦ ⟨i.castSucc, Fin.castSucc_ne_last i⟩
        invFun := fun x ↦ x.1.castPred x.2
        left_inv := fun _ ↦ Fin.castPred_castSucc
        right_inv := fun x ↦ Subtype.ext (Fin.castSucc_castPred x.1 x.2) }
    let embπ : Equiv.Perm (Fin (n + 1)) := Equiv.Perm.extendDomain π subEq
    have hnot : ¬ ((Fin.last n : Fin (n + 1)) ≠ Fin.last n) := not_not.mpr rfl
    have hemb_last : embπ (Fin.last n) = Fin.last n :=
      Equiv.Perm.extendDomain_apply_not_subtype π subEq hnot
    have hemb_cast : ∀ i : Fin n, embπ i.castSucc = (π i).castSucc := fun i ↦ by
      have happ := Equiv.Perm.extendDomain_apply_subtype π subEq (Fin.castSucc_ne_last i)
      change (π.extendDomain subEq) i.castSucc = (π i).castSucc
      rw [happ]
      simp [subEq]
    have hp : borderOne (π.permMatrix (Quaternion ℝ)) = embπ.permMatrix (Quaternion ℝ) := by
      refine Matrix.ext fun a b ↦ ?_
      induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
        simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
          hemb_last, hemb_cast, Fin.castSucc_ne_last, Ne.symm]
    rw [hp]
    exact IsElemFactor.perm embπ
  | diag d hd =>
    have hd_eq : borderOne (Matrix.diagonal d) =
        Matrix.diagonal (Fin.lastCases 1 d) := by
      refine Matrix.ext fun a b ↦ ?_
      induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
        simp [Matrix.diagonal_apply, Fin.castSucc_ne_last, Ne.symm]
    rw [hd_eq]
    refine IsElemFactor.diag _ fun i ↦ ?_
    induction i using Fin.lastCases
    · simp
    · simpa using hd _
  | mul _ _ ihA ihB =>
    rw [borderOne_mul]
    exact IsElemFactor.mul ihA ihB

private lemma exists_clearLastRow {n : ℕ} (l : List (Fin n)) (hl : l.Nodup) :
    ∀ X : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ),
      X (Fin.last n) (Fin.last n) = 1 →
      ∃ T : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ),
        IsElemFactor T ∧ (X * T) (Fin.last n) (Fin.last n) = 1 ∧
        ∀ i : Fin n,
          (i ∈ l → (X * T) (Fin.last n) i.castSucc = 0) ∧
          (i ∉ l → (X * T) (Fin.last n) i.castSucc = X (Fin.last n) i.castSucc) := by
  induction l with
  | nil =>
    intro X hX
    exact ⟨1, IsElemFactor.one _, by simpa using hX,
      fun i ↦ ⟨fun h ↦ by simp at h, fun _ ↦ by simp⟩⟩
  | cons k l ih =>
    intro X hX
    have hnd := List.nodup_cons.mp hl
    let T₁ := transvectionCol k.castSucc (Fin.last n) (-(X (Fin.last n) k.castSucc))
    have hne : (Fin.last n : Fin (n + 1)) ≠ k.castSucc := (Fin.castSucc_ne_last k).symm
    have hT₁ : IsElemFactor T₁ := IsElemFactor.transvection hne _
    have hXT_last : (X * T₁) (Fin.last n) (Fin.last n) = 1 := by
      rw [mul_transvectionCol_apply X hne]
      simp [hne, hX]
    obtain ⟨T₂, hT₂, hlast₂, hi₂⟩ := ih hnd.2 (X * T₁) hXT_last
    refine ⟨T₁ * T₂, IsElemFactor.mul hT₁ hT₂, by simpa [Matrix.mul_assoc] using hlast₂, fun i ↦ ?_⟩
    rw [← Matrix.mul_assoc]
    constructor
    · intro hi
      simp only [List.mem_cons] at hi
      rcases hi with rfl | hi'
      · rw [(hi₂ i).2 hnd.1, mul_transvectionCol_apply X hne]
        simp [hX]
      · exact (hi₂ i).1 hi'
    · intro hi
      simp only [List.mem_cons, not_or] at hi
      rw [(hi₂ i).2 hi.2, mul_transvectionCol_apply X hne]
      have hne_ik : i.castSucc ≠ k.castSucc := fun h ↦ hi.1 (Fin.castSucc_inj.mp h)
      simp [hne_ik]

private lemma exists_clearLastCol {n : ℕ} (l : List (Fin n)) (hl : l.Nodup) :
    ∀ X : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ),
      X.submatrix Fin.castSucc Fin.castSucc = 1 →
      X (Fin.last n) (Fin.last n) = 1 →
      (∀ i : Fin n, X (Fin.last n) i.castSucc = 0) →
      ∃ T : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ),
        IsElemFactor T ∧ (X * T).submatrix Fin.castSucc Fin.castSucc = 1 ∧
        (X * T) (Fin.last n) (Fin.last n) = 1 ∧
        (∀ i : Fin n, (X * T) (Fin.last n) i.castSucc = 0) ∧
        ∀ i : Fin n,
          (i ∈ l → (X * T) i.castSucc (Fin.last n) = 0) ∧
          (i ∉ l → (X * T) i.castSucc (Fin.last n) = X i.castSucc (Fin.last n)) := by
  induction l with
  | nil =>
    intro X hsub hlast hrow
    refine ⟨1, IsElemFactor.one _, by simpa using hsub, by simpa using hlast,
      fun i ↦ by simpa using hrow i, fun i ↦ ⟨fun h ↦ by simp at h, fun _ ↦ by simp⟩⟩
  | cons k l ih =>
    intro X hsub hlast hrow
    have hnd := List.nodup_cons.mp hl
    let T₁ := transvectionCol (Fin.last n) k.castSucc (-(X k.castSucc (Fin.last n)))
    have hne : k.castSucc ≠ Fin.last n := Fin.castSucc_ne_last k
    have hT₁ : IsElemFactor T₁ := IsElemFactor.transvection hne _
    have hsub₁ : (X * T₁).submatrix Fin.castSucc Fin.castSucc = 1 := by
      refine Matrix.ext fun a b ↦ ?_
      simp only [Matrix.submatrix_apply]
      rw [mul_transvectionCol_apply X hne]
      simp only [Fin.castSucc_ne_last, ↓reduceIte]
      exact congrFun (congrFun hsub a) b
    have hlast₁ : (X * T₁) (Fin.last n) (Fin.last n) = 1 := by
      rw [mul_transvectionCol_apply X hne]
      simp [hrow k, hlast]
    have hrow₁ : ∀ i : Fin n, (X * T₁) (Fin.last n) i.castSucc = 0 := by
      intro i
      rw [mul_transvectionCol_apply X hne]
      simp [Fin.castSucc_ne_last, hrow i]
    obtain ⟨T₂, hT₂, hsub₂, hlast₂, hrow₂, hi₂⟩ := ih hnd.2 (X * T₁) hsub₁ hlast₁ hrow₁
    refine ⟨T₁ * T₂, IsElemFactor.mul hT₁ hT₂,
      by simpa [Matrix.mul_assoc] using hsub₂,
      by simpa [Matrix.mul_assoc] using hlast₂,
      fun i ↦ by simpa [Matrix.mul_assoc] using hrow₂ i, fun i ↦ ?_⟩
    rw [← Matrix.mul_assoc]
    constructor
    · intro hi
      simp only [List.mem_cons] at hi
      rcases hi with rfl | hi'
      · rw [(hi₂ i).2 hnd.1, mul_transvectionCol_apply X hne]
        have hkk := congrFun (congrFun hsub i) i
        simp only [Matrix.submatrix_apply, Matrix.one_apply_eq] at hkk
        simp [hkk]
      · exact (hi₂ i).1 hi'
    · intro hi
      simp only [List.mem_cons, not_or] at hi
      rw [(hi₂ i).2 hi.2, mul_transvectionCol_apply X hne]
      simp only [↓reduceIte]
      have hik := congrFun (congrFun hsub i) k
      simp only [Matrix.submatrix_apply] at hik
      rw [hik, Matrix.one_apply_ne hi.1, zero_mul, add_zero]

private lemma exists_right_mul_elem_eq_one :
    ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) (Quaternion ℝ)), IsUnit M →
      ∃ R : Matrix (Fin n) (Fin n) (Quaternion ℝ), IsElemFactor R ∧ M * R = 1
  | 0, M, _ => ⟨1, IsElemFactor.one 0, Subsingleton.elim _ _⟩
  | n + 1, M, hM => by
    obtain ⟨u, hu⟩ := hM
    have hrow_ne : ∃ j : Fin (n + 1), M (Fin.last n) j ≠ 0 := by
      by_contra hall
      push Not at hall
      have h1 : (M * (↑u⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)))
          (Fin.last n) (Fin.last n) = 1 := by
        rw [← hu]
        simp
      have h0 : (M * (↑u⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)))
          (Fin.last n) (Fin.last n) = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun j _ ↦ by simp [hall j]
      rw [h1] at h0
      exact one_ne_zero h0
    obtain ⟨j, hj⟩ := hrow_ne
    let P₁ := (Equiv.swap j (Fin.last n)).permMatrix (Quaternion ℝ)
    have hP₁ : IsElemFactor P₁ := IsElemFactor.perm _
    let A₁ := M * P₁
    have ha₀ : A₁ (Fin.last n) (Fin.last n) ≠ 0 := by
      have hswap : A₁ (Fin.last n) (Fin.last n) = M (Fin.last n) j := by
        simp only [A₁, P₁, Matrix.mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
          Equiv.toPEquiv_apply, Option.mem_some_iff]
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk
          have hne : ¬ (Equiv.swap j (Fin.last n) k = Fin.last n) := fun h ↦ by
            apply hk
            have := congrArg (Equiv.swap j (Fin.last n)) h
            simpa using this
          simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rwa [hswap]
    let d₂ : Fin (n + 1) → Quaternion ℝ :=
      Fin.lastCases (A₁ (Fin.last n) (Fin.last n))⁻¹ (fun _ ↦ 1)
    let P₂ := Matrix.diagonal d₂
    have hP₂ : IsElemFactor P₂ := IsElemFactor.diag d₂ fun i ↦ by
      induction i using Fin.lastCases
      · simp only [d₂, Fin.lastCases_last]; exact inv_ne_zero ha₀
      · simp only [d₂, Fin.lastCases_castSucc]; exact one_ne_zero
    let A₂ := A₁ * P₂
    have hA₂_last : A₂ (Fin.last n) (Fin.last n) = 1 := by
      simp [A₂, P₂, d₂, mul_inv_cancel₀ ha₀]
    obtain ⟨P₃, hP₃, hA₃_last_raw, hA₃_row⟩ :=
      exists_clearLastRow (List.finRange n) (List.nodup_finRange n) A₂ hA₂_last
    let A₃ := A₂ * P₃
    have hA₃_last : A₃ (Fin.last n) (Fin.last n) = 1 := hA₃_last_raw
    have hA₃_zero : ∀ i : Fin n, A₃ (Fin.last n) i.castSucc = 0 := fun i ↦
      (hA₃_row i).1 (List.mem_finRange i)
    have hA₃_unit : IsUnit A₃ := by
      have huP₁ : IsUnit P₁ := by
        obtain ⟨Q, _, h1, h2⟩ := isElemFactor_exists_inv hP₁
        exact ⟨⟨P₁, Q, h1, h2⟩, rfl⟩
      have huP₂ : IsUnit P₂ := by
        obtain ⟨Q, _, h1, h2⟩ := isElemFactor_exists_inv hP₂
        exact ⟨⟨P₂, Q, h1, h2⟩, rfl⟩
      have huP₃ : IsUnit P₃ := by
        obtain ⟨Q, _, h1, h2⟩ := isElemFactor_exists_inv hP₃
        exact ⟨⟨P₃, Q, h1, h2⟩, rfl⟩
      have huM : IsUnit M := ⟨u, hu⟩
      exact ((huM.mul huP₁).mul huP₂).mul huP₃
    let B := A₃.submatrix Fin.castSucc Fin.castSucc
    have hB_unit : IsUnit B := by
      obtain ⟨v, hv⟩ := hA₃_unit
      let N : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ) := ↑v⁻¹
      have hAN : A₃ * N = 1 := by dsimp [N]; rw [← hv]; simp
      have hNA : N * A₃ = 1 := by dsimp [N]; rw [← hv]; simp
      have hN_last : N (Fin.last n) (Fin.last n) = 1 := by
        have h := congrFun (congrFun hAN (Fin.last n)) (Fin.last n)
        rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.one_apply_eq] at h
        simpa [hA₃_zero, hA₃_last] using h
      have hN_row : ∀ i : Fin n, N (Fin.last n) i.castSucc = 0 := by
        intro i
        have h := congrFun (congrFun hAN (Fin.last n)) i.castSucc
        rw [Matrix.mul_apply, Fin.sum_univ_castSucc,
          Matrix.one_apply_ne (Fin.castSucc_ne_last i).symm] at h
        simpa [hA₃_zero, hA₃_last] using h
      let B' := N.submatrix Fin.castSucc Fin.castSucc
      have hBB' : B * B' = 1 := by
        refine Matrix.ext fun i k ↦ ?_
        have h := congrFun (congrFun hAN i.castSucc) k.castSucc
        simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, hN_row k, mul_zero, add_zero,
          Matrix.one_apply, Fin.castSucc_inj] at h
        simpa [B, B', Matrix.mul_apply, Matrix.one_apply] using h
      have hB'B : B' * B = 1 := by
        refine Matrix.ext fun i k ↦ ?_
        have h := congrFun (congrFun hNA i.castSucc) k.castSucc
        simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, hA₃_zero k, mul_zero, add_zero,
          Matrix.one_apply, Fin.castSucc_inj] at h
        simpa [B, B', Matrix.mul_apply, Matrix.one_apply] using h
      exact ⟨⟨B, B', hBB', hB'B⟩, rfl⟩
    obtain ⟨R₀, hR₀, hBR₀⟩ := exists_right_mul_elem_eq_one B hB_unit
    let P₄ := borderOne R₀
    have hP₄ : IsElemFactor P₄ := isElemFactor_borderOne hR₀
    let A₄ := A₃ * P₄
    have hA₄_sub : A₄.submatrix Fin.castSucc Fin.castSucc = 1 := by
      refine Matrix.ext fun i k ↦ ?_
      have h := congrFun (congrFun hBR₀ i) k
      simpa [A₄, P₄, B, Matrix.mul_apply, Fin.sum_univ_castSucc] using h
    have hA₄_last : A₄ (Fin.last n) (Fin.last n) = 1 := by
      simp [A₄, P₄, Matrix.mul_apply, Fin.sum_univ_castSucc, hA₃_zero, hA₃_last]
    have hA₄_row : ∀ i : Fin n, A₄ (Fin.last n) i.castSucc = 0 := by
      intro i
      simp [A₄, P₄, Matrix.mul_apply, Fin.sum_univ_castSucc, hA₃_zero]
    obtain ⟨P₅, hP₅, hA₅_sub, hA₅_last, hA₅_row, hA₅_col⟩ :=
      exists_clearLastCol (List.finRange n) (List.nodup_finRange n) A₄ hA₄_sub hA₄_last hA₄_row
    have hA₅_one : A₄ * P₅ = 1 := by
      refine Matrix.ext fun a b ↦ ?_
      induction a using Fin.lastCases <;> induction b using Fin.lastCases
      · simp [hA₅_last]
      · rename_i j'
        simp [hA₅_row j', (Fin.castSucc_ne_last j').symm]
      · rename_i i'
        simp [(hA₅_col i').1 (List.mem_finRange i'), Fin.castSucc_ne_last i']
      · rename_i i' j'
        have h := congrFun (congrFun hA₅_sub i') j'
        simpa [Matrix.one_apply, Fin.castSucc_inj] using h
    refine ⟨P₁ * P₂ * P₃ * P₄ * P₅,
      IsElemFactor.mul (IsElemFactor.mul (IsElemFactor.mul (IsElemFactor.mul hP₁ hP₂) hP₃) hP₄) hP₅,
      ?_⟩
    simpa [A₁, A₂, A₃, A₄, Matrix.mul_assoc] using hA₅_one

/-- Every invertible quaternion matrix factors into elementary matrices. -/
theorem isElemFactor_of_isUnit {n : ℕ} {M : Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hM : IsUnit M) : IsElemFactor M := by
  obtain ⟨R, hR, hMR⟩ := exists_right_mul_elem_eq_one M hM
  obtain ⟨R', hR', hRR', _⟩ := isElemFactor_exists_inv hR
  have hMeq : M = R' := by
    calc M = M * 1 := (Matrix.mul_one M).symm
      _ = M * (R * R') := by rw [hRR']
      _ = (M * R) * R' := by rw [Matrix.mul_assoc]
      _ = 1 * R' := by rw [hMR]
      _ = R' := Matrix.one_mul R'
  exact hMeq ▸ hR'

/-- Invertible congruence scaling for Chen's determinant on quaternion Hermitian matrices: for any
unit $P \in (\mathbb{H}^{n \times n})^\times$ and Hermitian $H^* = H$, there exists $r > 0$
with $r^2 = |\det \Phi(P)|$ and $\det(P^* H P) = r \det H$. -/
theorem qdet_conj_isUnit {n : ℕ}
    {H : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hH : H.IsHermitian)
    {P : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hP : IsUnit P) :
    ∃ r : ℝ, 0 < r ∧ r ^ 4 = (phiMatrix P).det ^ 2 ∧
      qdet (Pᴴ * H * P) = ((r : ℝ) : Quaternion ℝ) * qdet H := by
  obtain ⟨r, hr_pos, hr_det, hq⟩ := isElemFactor_scale (isElemFactor_of_isUnit hP)
  exact ⟨r, hr_pos, hr_det.symm, hq H hH⟩

/-- Unitary congruence invariance of Chen's determinant on quaternion Hermitian matrices:
$$\det(U^* H U) = \det H.$$ -/
theorem qdet_conj_unitary {n : ℕ}
    {H : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hH : H.IsHermitian)
    {U : Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hU : U ∈ unitary (Matrix (Fin n) (Fin n) (Quaternion ℝ))) :
    qdet (Uᴴ * H * U) = qdet H := by
  have hU_mem := hU
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose] at hU_mem
  have hU_unit : IsUnit U := ⟨⟨U, Uᴴ, hU_mem.2, hU_mem.1⟩, rfl⟩
  obtain ⟨r, hr_pos, hr_det, hq⟩ := qdet_conj_isUnit hH hU_unit
  have horth := phiMatrix_mem_unitaryGroup hU
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] at horth
  have hdet1 : (phiMatrix U).det ^ 2 = 1 := by
    have h := congrArg Matrix.det horth
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at h
    exact h
  have hr4 : r ^ 4 = 1 := hr_det.trans hdet1
  have hr1 : r = 1 := by
    have hr2 : r ^ 2 = 1 := by nlinarith [sq_nonneg r]
    nlinarith
  rw [hq, hr1]
  simp

/-! ### 3. Lemma 2.5: Determinant as Product of Eigenvalues -/

/-- Lemma 2.5 (`\label{det-eig}`, unitary diagonalization form): if $V^* H V =
\mathrm{diag}(\lambda_1, \dots, \lambda_n)$ for unitary $V$ and real $\lambda_i$, then
$\det H = \prod_{i=1}^n \lambda_i$. -/
theorem qdet_eq_prod_of_unitary_diag {n : ℕ}
    {H : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hH : H.IsHermitian)
    {V : Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hV : V ∈ unitary (Matrix (Fin n) (Fin n) (Quaternion ℝ)))
    {lam : Fin n → ℝ}
    (hdiag : Vᴴ * H * V = Matrix.diagonal (fun i ↦ (lam i : Quaternion ℝ))) :
    qdet H = ((∏ i : Fin n, lam i : ℝ) : Quaternion ℝ) := by
  rw [← qdet_conj_unitary hH hV, hdiag, qdet_diagonal_coe]

/-- Lemma 2.5 (`\label{det-eig}`, canonical ordered spectrum form):
$\det H = \prod_{i=1}^n \lambda_i(H)$ for the canonical quaternion Hermitian eigenvalues. -/
theorem qdet_eq_prod_quatHermitianEigenvalues {n : ℕ}
    {H : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hH : H.IsHermitian) :
    qdet H = ((∏ i : Fin n, Matrix.quatHermitianEigenvalues H hH i : ℝ) : Quaternion ℝ) := by
  obtain ⟨U, hU, hfac⟩ := Matrix.exists_unitary_mul_diagonal_quatHermitianEigenvalues H hH
  have hUm := hU
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose] at hUm
  let D : Matrix (Fin n) (Fin n) (Quaternion ℝ) :=
    Matrix.diagonal (fun i ↦ (Matrix.quatHermitianEigenvalues H hH i : Quaternion ℝ))
  have hdiag : Uᴴ * H * U = D := by
    calc Uᴴ * H * U = Uᴴ * (U * D * Uᴴ) * U := by rw [hfac]
      _ = (Uᴴ * U) * (D * (Uᴴ * U)) := by simp only [Matrix.mul_assoc]
      _ = D := by rw [hUm.1, Matrix.one_mul, Matrix.mul_one]
  exact qdet_eq_prod_of_unitary_diag hH hU hdiag

/-- Lemma 2.5 (`\label{det-eig}`, orthonormal right-eigenpairs form): for any orthonormal basis of
right eigenvectors $v_1, \dots, v_n$ with real eigenvalues $\lambda_1, \dots, \lambda_n$,
$\det H = \prod_{i=1}^n \lambda_i$. -/
theorem qdet_eq_prod_of_orthonormal_rightEigenpairs {n : ℕ}
    {H : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hH : H.IsHermitian)
    {lam : Fin n → ℝ} {v : Fin n → Fin n → Quaternion ℝ}
    (hv_orth : IsQuatOrthonormal v)
    (hv_eig : ∀ i : Fin n, H.IsRightEigenpair (v i) (lam i : Quaternion ℝ)) :
    qdet H = ((∏ i : Fin n, lam i : ℝ) : Quaternion ℝ) := by
  let V : Matrix (Fin n) (Fin n) (Quaternion ℝ) := Matrix.of fun i j ↦ v j i
  have hV1 : Vᴴ * V = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    rw [isQuatOrthonormal_iff] at hv_orth
    simpa [dotProduct, V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
      hv_orth i j
  have hphiV1 : (phiMatrix V)ᵀ * phiMatrix V = 1 := by
    rw [← phiMatrix_conjTranspose, ← phiMatrix_mul, hV1, phiMatrix_one]
  have hphiV2 : phiMatrix V * (phiMatrix V)ᵀ = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin 4 × Fin n))).mpr hphiV1
  have hV2 : V * Vᴴ = 1 := by
    apply phiMatrix_injective
    rw [phiMatrix_mul, phiMatrix_conjTranspose, hphiV2, phiMatrix_one]
  have hV : V ∈ unitary (Matrix (Fin n) (Fin n) (Quaternion ℝ)) := by
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose]
    exact ⟨hV1, hV2⟩
  have hdiag : Vᴴ * H * V = Matrix.diagonal (fun i ↦ (lam i : Quaternion ℝ)) := by
    have hHV : H * V = V * Matrix.diagonal (fun i ↦ (lam i : Quaternion ℝ)) := by
      refine Matrix.ext fun i j ↦ ?_
      have heig := (Matrix.isRightEigenpair_iff H _ _).mp (hv_eig j) |>.2
      have hij := congrFun heig i
      simpa [V, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply] using hij
    calc Vᴴ * H * V = Vᴴ * (H * V) := by rw [Matrix.mul_assoc]
      _ = Vᴴ * (V * Matrix.diagonal _) := by rw [hHV]
      _ = (Vᴴ * V) * Matrix.diagonal _ := by rw [Matrix.mul_assoc]
      _ = Matrix.diagonal _ := by rw [hV1, Matrix.one_mul]
  exact qdet_eq_prod_of_unitary_diag hH hV hdiag

/-- Invertibility criterion via Chen's determinant for quaternion Hermitian matrices: $H$ is
invertible if and only if $\det H \ne 0$. -/
theorem qdet_isUnit_iff {n : ℕ}
    {H : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hH : H.IsHermitian) :
    IsUnit H ↔ qdet H ≠ 0 := by
  obtain ⟨V, lam, _, hdiag⟩ := exists_unitary_conjTranspose_mul_mul_eq_diagonal hH
  have hV := V.2
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose] at hV
  have hV_unit : IsUnit V.1 := ⟨⟨V.1, V.1ᴴ, hV.2, hV.1⟩, rfl⟩
  have hVstar_unit : IsUnit V.1ᴴ := ⟨⟨V.1ᴴ, V.1, hV.1, hV.2⟩, rfl⟩
  have hD_iff : IsUnit (Matrix.diagonal fun i : Fin n ↦ (lam i : Quaternion ℝ)) ↔
      (∏ i : Fin n, lam i) ≠ 0 := by
    constructor
    · intro ⟨u, hu⟩
      rw [Finset.prod_ne_zero_iff]
      intro i _ hli
      have h1 : (Matrix.diagonal (fun k ↦ (lam k : Quaternion ℝ)) *
          (↑u⁻¹ : Matrix (Fin n) (Fin n) (Quaternion ℝ))) i i = 1 := by
        rw [← hu]; simp
      have h0 : (Matrix.diagonal (fun k ↦ (lam k : Quaternion ℝ)) *
          (↑u⁻¹ : Matrix (Fin n) (Fin n) (Quaternion ℝ))) i i = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun j _ ↦ by
          by_cases hij : i = j
          · subst hij; simp [hli]
          · simp [hij]
      rw [h1] at h0
      exact one_ne_zero h0
    · intro hprod
      have hne : ∀ i : Fin n, lam i ≠ 0 := fun i ↦
        (Finset.prod_ne_zero_iff.mp hprod) i (Finset.mem_univ i)
      refine ⟨⟨Matrix.diagonal (fun i ↦ (lam i : Quaternion ℝ)),
        Matrix.diagonal (fun i ↦ ((lam i)⁻¹ : Quaternion ℝ)), ?_, ?_⟩, rfl⟩ <;>
      · refine Matrix.ext fun i j ↦ ?_
        by_cases hij : i = j
        · subst hij
          rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single i]
          · simp only [Matrix.diagonal_apply_eq]
            have hq : (lam i : Quaternion ℝ) ≠ 0 :=
              fun h ↦ hne i (congrArg QuaternionAlgebra.re h)
            first | exact mul_inv_cancel₀ hq | exact inv_mul_cancel₀ hq
          · intro k _ hki; simp [hki.symm]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · simp [hij]
  have hH_iff : IsUnit H ↔ IsUnit (Matrix.diagonal fun i : Fin n ↦ (lam i : Quaternion ℝ)) := by
    rw [← hdiag]
    constructor
    · intro h
      exact (hVstar_unit.mul h).mul hV_unit
    · intro h
      have hHeq : H = V.1 * (V.1ᴴ * H * V.1) * V.1ᴴ := by
        calc H = (V.1 * V.1ᴴ) * H * (V.1 * V.1ᴴ) := by rw [hV.2, Matrix.one_mul, Matrix.mul_one]
          _ = V.1 * (V.1ᴴ * H * V.1) * V.1ᴴ := by simp only [Matrix.mul_assoc]
      rw [hHeq]
      exact (hV_unit.mul h).mul hVstar_unit
  rw [hH_iff, hD_iff, qdet_eq_prod_of_unitary_diag hH V.2 hdiag]
  constructor
  · intro hp hc
    apply hp
    exact congrArg QuaternionAlgebra.re hc
  · intro hc hp
    apply hc
    rw [hp]
    simp

end Papers.arxiv_2203_02273

end
