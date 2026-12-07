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

public import Papers.arxiv_2203_02273.QuaternionDetProps

/-!
# Elementary Column-Transvection Congruence Invariance of Chen's Determinant

This module formalizes Lemma 2.6 from Section 2 of Yuchao He, Mengda Wu,
and Yonghui Xia (`arXiv:2203.02273`): adding a quaternion multiple $\lambda$ of one column to
another distinct column preserves Chen's determinant under Hermitian congruence,
$$\det\bigl(P^*(k, j_\lambda) H P(k, j_\lambda)\bigr) = \det H \quad (j \ne k).$$

## Main declarations

- `Papers.arxiv_2203_02273.transvectionCol`: elementary column-addition matrix
  $P(k, j_\lambda) = E + \lambda E_{j, k}$.
- `Papers.arxiv_2203_02273.qdet_conj_transvection`: invariance under elementary Hermitian
  congruence $P^*(k, j_\lambda) H P(k, j_\lambda)$ (Lemma 2.6).

## Source correspondence

- Section 2 (`main.tex`, lines 214–217): Lemma 2.6.
-/

public section

namespace Papers.arxiv_2203_02273

open Matrix Equiv.Perm

/-- The elementary column-addition matrix $P(k, j_\lambda) = E + \lambda E_{j, k}$ obtained by
adding $\lambda$ times the $j$-th column to the $k$-th column of the identity matrix. -/
def transvectionCol {n : ℕ} (k j : Fin n) (lam : Quaternion ℝ) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) :=
  1 + Matrix.single j k lam

theorem transvectionCol_def {n : ℕ} (k j : Fin n) (lam : Quaternion ℝ) :
    transvectionCol k j lam = 1 + Matrix.single j k lam := by
  unfold transvectionCol
  rfl

@[simp]
theorem transvectionCol_apply {n : ℕ} (k j : Fin n) (lam : Quaternion ℝ) (a b : Fin n) :
    transvectionCol k j lam a b =
      (if a = b then 1 else 0) + (if j = a ∧ k = b then lam else 0) := by
  rw [transvectionCol_def, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]

private lemma conjTranspose_transvectionCol_mul_mul {n : ℕ}
    (H : Matrix (Fin n) (Fin n) (Quaternion ℝ)) {j k : Fin n} (hjk : j ≠ k)
    (lam : Quaternion ℝ) (a b : Fin n) :
    ((transvectionCol k j lam)ᴴ * H * transvectionCol k j lam) a b =
      H a b + (if a = k then star lam * H j b else 0) +
        (if b = k then H a j * lam else 0) +
        (if a = k ∧ b = k then star lam * H j j * lam else 0) := by
  have h1 : ∀ c : Fin n,
      ((transvectionCol k j lam)ᴴ * H) a c =
        H a c + (if a = k then star lam * H j c else 0) := by
    intro c
    rw [Matrix.mul_apply]
    have hterm : ∀ r : Fin n,
        (transvectionCol k j lam)ᴴ a r * H r c =
          (if r = a then H a c else 0) +
            (if r = j then (if a = k then star lam * H j c else 0) else 0) := by
      intro r
      rw [Matrix.conjTranspose_apply, transvectionCol_apply, star_add, add_mul]
      congr 1
      · by_cases h : r = a
        · simp [h]
        · simp [h]
      · by_cases h1 : j = r
        · by_cases h2 : k = a
          · simp [h1, h2]
          · have h2' : a ≠ k := Ne.symm h2
            simp [h1, h2, h2']
        · have h1' : r ≠ j := Ne.symm h1
          simp [h1, h1']
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
    simp
  rw [Matrix.mul_apply]
  have hterm2 : ∀ c : Fin n,
      ((transvectionCol k j lam)ᴴ * H) a c * transvectionCol k j lam c b =
        (if c = b then ((transvectionCol k j lam)ᴴ * H) a b else 0) +
          (if c = j then (if b = k then ((transvectionCol k j lam)ᴴ * H) a j * lam else 0)
            else 0) := by
    intro c
    rw [transvectionCol_apply, mul_add]
    congr 1
    · by_cases h : c = b
      · simp [h]
      · simp [h]
    · by_cases h1 : j = c
      · by_cases h2 : k = b
        · simp [h1, h2]
        · have h2' : b ≠ k := Ne.symm h2
          simp [h1, h2, h2']
      · have h1' : c ≠ j := Ne.symm h1
        simp [h1, h1']
  simp_rw [hterm2, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
  simp only [↓reduceIte, h1]
  by_cases ha : a = k <;> by_cases hb : b = k
  · subst ha hb
    simp [add_mul, add_assoc]
  · subst ha
    simp [hb]
  · subst hb
    simp [ha]
  · simp [ha, hb]

private lemma orderOf_cycleOf_pos {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    0 < orderOf (σ.cycleOf x) :=
  orderOf_pos (σ.cycleOf x)

private lemma cycleOf_eq_one_of_fix {n : ℕ} (σ : Equiv.Perm (Fin n)) {x : Fin n}
    (hx : σ x = x) : σ.cycleOf x = 1 := by
  ext y
  by_cases h : σ.SameCycle x y
  · obtain ⟨k, hk⟩ := h
    have hfix : ∀ t : ℤ, (σ ^ t) x = x := by
      intro t
      induction t using Int.induction_on with
      | zero => rfl
      | succ t ih => rw [zpow_add_one_apply, ih, hx]
      | pred t ih =>
        have hx' : σ⁻¹ x = x := by apply σ.injective; simpa using hx.symm
        rw [zpow_sub_one_apply, ih, hx']
    rw [hfix k] at hk
    subst hk
    rw [Equiv.Perm.cycleOf_apply_self, hx]
    rfl
  · rw [Equiv.Perm.cycleOf_apply_of_not_sameCycle h]
    rfl

private lemma orderOf_cycleOf_eq_one_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    orderOf (σ.cycleOf x) = 1 ↔ σ x = x := by
  constructor
  · intro h1
    have hcyc1 : σ.cycleOf x = 1 := orderOf_eq_one_iff.mp h1
    have h := congrArg (fun f : Equiv.Perm (Fin n) ↦ f x) hcyc1
    simpa [Equiv.Perm.cycleOf_apply_self] using h
  · intro hx
    rw [cycleOf_eq_one_of_fix σ hx, orderOf_one]

private noncomputable def midList {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) : List (Fin n) :=
  (List.range (orderOf (σ.cycleOf x) - 1)).map fun t ↦ (σ ^ (t + 1)) x

private noncomputable def orbitList {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) : List (Fin n) :=
  midList σ x ++ [x]

private lemma midList_of_fix {n : ℕ} (σ : Equiv.Perm (Fin n)) {x : Fin n} (hx : σ x = x) :
    midList σ x = [] := by
  simp [midList, (orderOf_cycleOf_eq_one_iff σ x).mpr hx]

private lemma orbitList_of_fix {n : ℕ} (σ : Equiv.Perm (Fin n)) {x : Fin n} (hx : σ x = x) :
    orbitList σ x = [x] := by
  simp [orbitList, midList_of_fix σ hx]

private lemma orderOf_cycleOf_eq_card_support {n : ℕ} (σ : Equiv.Perm (Fin n)) {x : Fin n}
    (hx : σ x ≠ x) :
    orderOf (σ.cycleOf x) = (σ.cycleOf x).support.card :=
  (Equiv.Perm.isCycle_cycleOf σ hx).orderOf

private lemma orbitList_of_ne {n : ℕ} (σ : Equiv.Perm (Fin n)) {x : Fin n} (hx : σ x ≠ x) :
    orbitList σ x =
      (List.range ((σ.cycleOf x).support.card - 1)).map (fun t ↦ (σ ^ (t + 1)) x) ++ [x] := by
  simp [orbitList, midList, orderOf_cycleOf_eq_card_support σ hx]

private lemma cycleChainRe_cycleOf_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (σ : Equiv.Perm (Fin n)) {x : Fin n} (hx : σ x ≠ x) :
    cycleChainRe A (σ.cycleOf x) = (chainProd A x (orbitList σ x)).re := by
  have hcyc := Equiv.Perm.isCycle_cycleOf σ hx
  have hmem : x ∈ (σ.cycleOf x).support := by
    rw [Equiv.Perm.mem_support, Equiv.Perm.cycleOf_apply_self]
    exact hx
  rw [cycleChainRe_eq_of_mem_support A (σ.cycleOf x) hcyc x hmem, orbitList_of_ne σ hx]
  congr 3
  refine List.map_congr_left fun t _ ↦ ?_
  exact cycleOf_pow_apply σ x (t + 1)

private lemma pow_cycleOf_eq_self_imp_dvd {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n)
    {t : ℕ} (ht : (σ ^ t) x = x) :
    orderOf (σ.cycleOf x) ∣ t := by
  by_cases hx : σ x = x
  · rw [(orderOf_cycleOf_eq_one_iff σ x).mpr hx]
    exact one_dvd t
  · have hcyc := Equiv.Perm.isCycle_cycleOf σ hx
    have hpow : ((σ.cycleOf x) ^ t) x = x := (cycleOf_pow_apply σ x t).trans ht
    have h1 : (σ.cycleOf x) ^ t = 1 := by
      ext y
      by_cases hy : (σ.cycleOf x).SameCycle x y
      · obtain ⟨k, hk⟩ := hy
        rw [← hk]
        change Fin.val (((σ.cycleOf x) ^ t) (((σ.cycleOf x) ^ k) x)) =
          Fin.val (((σ.cycleOf x) ^ k) x)
        refine congrArg Fin.val ?_
        calc (((σ.cycleOf x) ^ t) (((σ.cycleOf x) ^ k) x))
            = (((σ.cycleOf x) ^ (t : ℤ)) (((σ.cycleOf x) ^ k) x)) := by rw [zpow_natCast]
          _ = ((σ.cycleOf x) ^ ((t : ℤ) + k)) x := by
              rw [← Equiv.Perm.mul_apply, ← _root_.zpow_add]
          _ = ((σ.cycleOf x) ^ (k + (t : ℤ))) x := by rw [add_comm]
          _ = ((σ.cycleOf x) ^ k) (((σ.cycleOf x) ^ (t : ℤ)) x) := by
              rw [_root_.zpow_add, Equiv.Perm.mul_apply]
          _ = ((σ.cycleOf x) ^ k) x := by rw [zpow_natCast, hpow]
      · have hfix : (σ.cycleOf x) y = y := by
          by_contra hne
          have hmem : y ∈ (σ.cycleOf x).support := Equiv.Perm.mem_support.mpr hne
          have hmemx : x ∈ (σ.cycleOf x).support :=
            Equiv.Perm.mem_support.mpr (by rw [Equiv.Perm.cycleOf_apply_self]; exact hx)
          exact hy (hcyc.sameCycle (Equiv.Perm.mem_support.mp hmemx)
            (Equiv.Perm.mem_support.mp hmem))
        have hfixp : ∀ m : ℕ, ((σ.cycleOf x) ^ m) y = y := by
          intro m
          induction m with
          | zero => rfl
          | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
        simp [hfixp t]
    exact orderOf_dvd_iff_pow_eq_one.mpr h1

private lemma mem_midList_ne {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n)
    {y : Fin n} (hy : y ∈ midList σ x) :
    y ≠ x := by
  simp only [midList, List.mem_map, List.mem_range] at hy
  obtain ⟨t, ht, rfl⟩ := hy
  intro heq
  have hdvd := pow_cycleOf_eq_self_imp_dvd σ x heq
  have hle : orderOf (σ.cycleOf x) ≤ t + 1 := Nat.le_of_dvd (Nat.succ_pos t) hdvd
  omega

private lemma mem_orbitList_sameCycle {n : ℕ} (σ : Equiv.Perm (Fin n)) (x y : Fin n)
    (hy : y ∈ orbitList σ x) :
    σ.SameCycle x y := by
  simp only [orbitList, midList, List.mem_append, List.mem_map, List.mem_range,
    List.mem_singleton] at hy
  rcases hy with ⟨t, _, rfl⟩ | rfl
  · exact ⟨((t + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩
  · exact Equiv.Perm.SameCycle.refl σ _

private lemma chainProd_transvection_tail {n : ℕ}
    (H : Matrix (Fin n) (Fin n) (Quaternion ℝ)) {j k : Fin n} (hjk : j ≠ k)
    (lam : Quaternion ℝ) :
    ∀ (u : List (Fin n)) (x : Fin n),
      x ≠ k → (∀ y ∈ u, y ≠ k) →
      chainProd ((transvectionCol k j lam)ᴴ * H * transvectionCol k j lam) x (u ++ [k]) =
        chainProd H x (u ++ [k]) + chainProd H x (u ++ [j]) * lam
  | [], x, hx, _ => by
    simp only [List.nil_append, chainProd_cons, chainProd_nil, mul_one]
    rw [conjTranspose_transvectionCol_mul_mul H hjk lam x k]
    simp [hx]
  | y :: us, x, hx, hu => by
    have hy : y ≠ k := hu y (by simp)
    have hus : ∀ w ∈ us, w ≠ k := fun w hw ↦ hu w (by simp [hw])
    have hxy : ((transvectionCol k j lam)ᴴ * H * transvectionCol k j lam) x y = H x y := by
      rw [conjTranspose_transvectionCol_mul_mul H hjk lam x y]
      simp [hx, hy]
    rw [List.cons_append, chainProd_cons, hxy,
      chainProd_transvection_tail H hjk lam us y hy hus]
    simp only [List.cons_append, chainProd_cons, mul_add, mul_assoc]

private lemma chainProd_transvection_orbit {n : ℕ}
    (H : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (σ : Equiv.Perm (Fin n))
    {j k : Fin n} (hjk : j ≠ k) (lam : Quaternion ℝ) :
    chainProd ((transvectionCol k j lam)ᴴ * H * transvectionCol k j lam) k (orbitList σ k) =
      chainProd H k (midList σ k ++ [k]) +
        star lam * chainProd H j (midList σ k ++ [k]) +
        chainProd H k (midList σ k ++ [j]) * lam +
        star lam * chainProd H j (midList σ k ++ [j]) * lam := by
  rw [orbitList]
  have hnot : ∀ y ∈ midList σ k, y ≠ k := fun _ hy ↦ mem_midList_ne σ k hy
  cases hmid : midList σ k with
  | nil =>
    simp only [List.nil_append, chainProd_cons, chainProd_nil, mul_one]
    simpa [add_assoc] using conjTranspose_transvectionCol_mul_mul H hjk lam k k
  | cons b us =>
    have hb : b ≠ k := hnot b (by rw [hmid]; simp)
    have hus : ∀ y ∈ us, y ≠ k := fun y hy ↦ hnot y (by rw [hmid]; simp [hy])
    have hkb : ((transvectionCol k j lam)ᴴ * H * transvectionCol k j lam) k b =
        H k b + star lam * H j b := by
      rw [conjTranspose_transvectionCol_mul_mul H hjk lam k b]
      simp [hb]
    rw [List.cons_append, chainProd_cons, hkb,
      chainProd_transvection_tail H hjk lam us b hb hus]
    simp only [List.cons_append, chainProd_cons, mul_add, add_mul, mul_assoc]
    abel

private lemma midList_invertCycleAt_reverse {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    midList (invertCycleAt k σ) k = (midList σ k).reverse := by
  by_cases hk : σ k = k
  · have hk' : invertCycleAt k σ k = k := by
      rw [invertCycleAt_apply_of_sameCycle σ k k (Equiv.Perm.SameCycle.refl σ k)]
      apply (σ.cycleOf k).injective
      have hinv : (σ.cycleOf k) ((σ.cycleOf k)⁻¹ k) = k := Equiv.apply_symm_apply _ _
      rw [hinv, Equiv.Perm.cycleOf_apply_self, hk]
    rw [midList_of_fix _ hk', midList_of_fix _ hk, List.reverse_nil]
  · have hcyc : (σ.cycleOf k).IsCycle := Equiv.Perm.isCycle_cycleOf σ hk
    have hord_eq :
        orderOf ((invertCycleAt k σ).cycleOf k) = orderOf (σ.cycleOf k) := by
      rw [invertCycleAt_cycleOf_self, orderOf_inv]
    have hm2 : 2 ≤ orderOf (σ.cycleOf k) := by
      rw [orderOf_cycleOf_eq_card_support σ hk]
      exact hcyc.two_le_card_support
    set m := orderOf (σ.cycleOf k)
    have hord : (σ ^ m) k = k := by
      change (σ ^ orderOf (σ.cycleOf k)) k = k
      rw [← cycleOf_pow_apply σ k, pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq]
    rw [midList, midList, hord_eq]
    change List.map (fun t ↦ ((invertCycleAt k σ) ^ (t + 1)) k) (List.range (m - 1)) =
      (List.map (fun t ↦ (σ ^ (t + 1)) k) (List.range (m - 1))).reverse
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    simp only [List.length_map, List.length_range] at hi₁
    simp only [List.length_reverse, List.length_map, List.length_range] at hi₂
    rw [List.getElem_reverse]
    simp only [List.getElem_map, List.getElem_range]
    have hlen : (List.map (fun t ↦ (σ ^ (t + 1)) k) (List.range (m - 1))).length = m - 1 := by
      simp
    have hsub : (List.map (fun t ↦ (σ ^ (t + 1)) k) (List.range (m - 1))).length - 1 - i + 1 =
        m - (i + 1) := by
      rw [hlen]; omega
    rw [hsub]
    have h1 : ((invertCycleAt k σ) ^ (i + 1)) k = (σ ^ (-(i + 1 : ℤ))) k := by
      rw [← zpow_natCast, invertCycleAt_zpow_of_sameCycle σ k (↑(i + 1)) k
        (Equiv.Perm.SameCycle.refl σ k)]
      congr 1
    have h2 : (σ ^ (m - (i + 1))) k = (σ ^ (-(i + 1 : ℤ))) k := by
      have hmul : (σ ^ (i + 1)) ((σ ^ (m - (i + 1))) k) = (σ ^ m) k := by
        rw [← Equiv.Perm.mul_apply, ← pow_add]
        congr 2
        omega
      rw [hord] at hmul
      have := congrArg ((σ ^ (i + 1))⁻¹ : Equiv.Perm (Fin n)) hmul
      rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.coe_one, id_eq] at this
      rw [this, ← zpow_natCast, ← _root_.zpow_neg]
      congr 1
    exact h1.trans h2.symm

private lemma re_chainProd_col_eq_row_invertCycleAt {n : ℕ}
    {H : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hH : H.IsHermitian)
    (σ : Equiv.Perm (Fin n)) (j k : Fin n) (lam : Quaternion ℝ) :
    (chainProd H k (midList σ k ++ [j]) * lam).re =
      (star lam * chainProd H j (midList (invertCycleAt k σ) k ++ [k])).re := by
  have hstar : star (chainProd H k (midList σ k ++ [j]) * lam) =
      star lam * chainProd H j (midList (invertCycleAt k σ) k ++ [k]) := by
    rw [star_mul, star_chainProd_path_of_isHermitian hH, midList_invertCycleAt_reverse]
  rw [← Quaternion.re_star (chainProd H k (midList σ k ++ [j]) * lam), hstar]

private lemma midList_mul_swap_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) {j k : Fin n}
    (hns : ¬ σ.SameCycle j k) :
    midList (σ * Equiv.swap j k) k = orbitList σ j ++ midList σ k := by
  set τ : Equiv.Perm (Fin n) := Equiv.swap j k
  set p := orderOf (σ.cycleOf j)
  set q := orderOf (σ.cycleOf k)
  have hp : 1 ≤ p := orderOf_cycleOf_pos σ j
  have hq : 1 ≤ q := orderOf_cycleOf_pos σ k
  have hp_pow : (σ ^ p) j = j := by
    rw [← cycleOf_pow_apply σ j p, pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq]
  have hq_pow : (σ ^ q) k = k := by
    rw [← cycleOf_pow_apply σ k q, pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq]
  have hstep_j : ∀ t : ℕ, t < p → ((σ * τ) ^ (t + 1)) k = (σ ^ (t + 1)) j := by
    intro t ht
    induction t with
    | zero => simp [τ, Equiv.Perm.mul_apply]
    | succ t ih =>
      have ht' : t < p := Nat.lt_of_succ_lt ht
      have hne_j : (σ ^ (t + 1)) j ≠ j := by
        intro heq
        have hdvd := pow_cycleOf_eq_self_imp_dvd σ j heq
        have hle := Nat.le_of_dvd (Nat.succ_pos t) hdvd
        omega
      have hne_k : (σ ^ (t + 1)) j ≠ k := fun heq ↦
        hns ⟨((t + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact heq⟩
      have hτ : τ ((σ ^ (t + 1)) j) = (σ ^ (t + 1)) j :=
        Equiv.swap_apply_of_ne_of_ne hne_j hne_k
      rw [pow_succ', Equiv.Perm.mul_apply, ih ht', Equiv.Perm.mul_apply, hτ,
        ← Equiv.Perm.mul_apply, ← pow_succ']
  have hp_wrap : ((σ * τ) ^ p) k = j := by
    have h := hstep_j (p - 1) (Nat.sub_lt hp Nat.one_pos)
    rwa [Nat.sub_add_cancel hp, hp_pow] at h
  have hstep_k : ∀ s : ℕ, s < q → ((σ * τ) ^ (p + s + 1)) k = (σ ^ (s + 1)) k := by
    intro s hs
    induction s with
    | zero =>
      rw [add_zero, pow_succ', Equiv.Perm.mul_apply, hp_wrap, Equiv.Perm.mul_apply,
        Equiv.swap_apply_left, zero_add, pow_one]
    | succ s ih =>
      have hs' : s < q := Nat.lt_of_succ_lt hs
      have hne_k : (σ ^ (s + 1)) k ≠ k := by
        intro heq
        have hdvd := pow_cycleOf_eq_self_imp_dvd σ k heq
        have hle := Nat.le_of_dvd (Nat.succ_pos s) hdvd
        omega
      have hne_j : (σ ^ (s + 1)) k ≠ j := fun heq ↦ hns ⟨-((s + 1 : ℕ) : ℤ), by
        rw [← heq, ← Equiv.Perm.mul_apply, _root_.zpow_neg, _root_.zpow_natCast,
          inv_mul_cancel, Equiv.Perm.coe_one, id_eq]⟩
      have hτ : τ ((σ ^ (s + 1)) k) = (σ ^ (s + 1)) k :=
        Equiv.swap_apply_of_ne_of_ne hne_j hne_k
      rw [show p + (s + 1) + 1 = p + s + 1 + 1 by omega, pow_succ', Equiv.Perm.mul_apply,
        ih hs', Equiv.Perm.mul_apply, hτ, ← Equiv.Perm.mul_apply, ← pow_succ']
  have hcycle_pow : ((σ * τ) ^ (p + q)) k = k := by
    have h := hstep_k (q - 1) (Nat.sub_lt hq Nat.one_pos)
    rwa [show p + (q - 1) + 1 = p + q by omega, Nat.sub_add_cancel hq, hq_pow] at h
  have hord_dvd : orderOf ((σ * τ).cycleOf k) ∣ p + q :=
    pow_cycleOf_eq_self_imp_dvd (σ * τ) k hcycle_pow
  have hord_ge : p + q ≤ orderOf ((σ * τ).cycleOf k) := by
    by_contra hlt
    push Not at hlt
    set m := orderOf ((σ * τ).cycleOf k)
    have hm_pos : 0 < m := orderOf_cycleOf_pos (σ * τ) k
    have hm_pow : ((σ * τ) ^ m) k = k := by
      change ((σ * τ) ^ orderOf ((σ * τ).cycleOf k)) k = k
      rw [← cycleOf_pow_apply (σ * τ) k, pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq]
    rcases le_or_gt m p with hmp | hmp
    · have := hstep_j (m - 1) (by omega)
      rw [Nat.sub_add_cancel hm_pos, hm_pow] at this
      exact hns ⟨(m : ℤ), by rw [zpow_natCast]; exact this.symm⟩
    · have := hstep_k (m - p - 1) (by omega)
      rw [show p + (m - p - 1) + 1 = m by omega, hm_pow] at this
      have hdvd := pow_cycleOf_eq_self_imp_dvd σ k this.symm
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
  have hord_eq : orderOf ((σ * τ).cycleOf k) = p + q :=
    Nat.le_antisymm (Nat.le_of_dvd (by omega) hord_dvd) hord_ge
  rw [midList, hord_eq, orbitList, midList, midList]
  have hsplit : p + q - 1 = p + (q - 1) := by omega
  rw [hsplit, List.range_add, List.map_append]
  have hp_split : p = (p - 1) + 1 := (Nat.sub_add_cancel hp).symm
  have h1 :
      List.map (fun t ↦ ((σ * τ) ^ (t + 1)) k) (List.range p) =
        List.map (fun t ↦ (σ ^ (t + 1)) j) (List.range (p - 1)) ++ [j] := by
    conv_lhs => rw [hp_split, List.range_succ, List.map_append, List.map_singleton]
    congr 1
    · refine List.map_congr_left fun t ht ↦ ?_
      rw [List.mem_range] at ht
      exact hstep_j t (by omega)
    · have h := hstep_j (p - 1) (Nat.sub_lt hp Nat.one_pos)
      rw [Nat.sub_add_cancel hp, hp_pow] at h
      congr 1
      simpa [← hp_split] using h
  have h2 :
      List.map (fun t ↦ ((σ * τ) ^ (t + 1)) k) (List.map (p + ·) (List.range (q - 1))) =
        List.map (fun t ↦ (σ ^ (t + 1)) k) (List.range (q - 1)) := by
    rw [List.map_map]
    refine List.map_congr_left fun s hs ↦ ?_
    rw [List.mem_range] at hs
    exact hstep_k s (by omega)
  rw [h1, h2, List.append_assoc]

private lemma sameCycle_mul_swap_iff_not {n : ℕ} (σ : Equiv.Perm (Fin n)) {j k : Fin n}
    (hjk : j ≠ k) :
    (σ * Equiv.swap j k).SameCycle j k ↔ ¬ σ.SameCycle j k := by
  set τ : Equiv.Perm (Fin n) := Equiv.swap j k
  constructor
  · intro hs hσ
    have hnot : ¬ (σ * τ).SameCycle j k := by
      have hex : ∃ s : ℕ, 0 < s ∧ s < orderOf (σ.cycleOf j) ∧ (σ ^ s) j = k := by
        obtain ⟨r, hr⟩ := hσ
        set m := orderOf (σ.cycleOf j)
        have hm_pos : 0 < m := orderOf_cycleOf_pos σ j
        have hm_int : (m : ℤ) ≠ 0 := by exact_mod_cast hm_pos.ne'
        let s : ℕ := Int.toNat (r % m)
        have hs_nonneg : 0 ≤ r % m := Int.emod_nonneg r hm_int
        have hs_lt : r % m < m := Int.emod_lt_of_pos r (by exact_mod_cast hm_pos)
        have hs_nat : (s : ℤ) = r % m := Int.toNat_of_nonneg hs_nonneg
        have hdiv : ∃ q : ℤ, r = m * q + s :=
          ⟨r / m, by rw [hs_nat]; linarith [Int.emod_add_mul_ediv r m]⟩
        obtain ⟨q, hq⟩ := hdiv
        have hpow_m : σ.cycleOf j ^ m = 1 := pow_orderOf_eq_one _
        have hcyc_zpow : ∀ z : ℤ, ((σ.cycleOf j) ^ z) j = (σ ^ z) j := by
          intro z
          induction z using Int.induction_on with
          | zero => rfl
          | succ z ih =>
            rw [zpow_add_one_apply, zpow_add_one_apply, ih]
            exact Equiv.Perm.SameCycle.cycleOf_apply ⟨z, rfl⟩
          | pred z ih =>
            rw [zpow_sub_one_apply, zpow_sub_one_apply, ih]
            have hsame_prev : σ.SameCycle j (σ⁻¹ ((σ ^ (-(z : ℤ))) j)) :=
              ⟨-(z : ℤ) - 1, by rw [zpow_sub_one_apply]⟩
            apply (σ.cycleOf j).injective
            have h1 : (σ.cycleOf j) ((σ.cycleOf j)⁻¹ ((σ ^ (-(z : ℤ))) j)) =
                (σ ^ (-(z : ℤ))) j := Equiv.apply_symm_apply _ _
            have h2 : σ (σ⁻¹ ((σ ^ (-(z : ℤ))) j)) = (σ ^ (-(z : ℤ))) j :=
              Equiv.apply_symm_apply _ _
            rw [h1, hsame_prev.cycleOf_apply, h2]
        have hpow_mj : ∀ a : ℤ, (σ ^ (m * a)) j = j := by
          intro a
          rw [← hcyc_zpow (m * a), _root_.zpow_mul (σ.cycleOf j) (m : ℤ) a, zpow_natCast _ m,
            hpow_m, _root_.one_zpow, Equiv.Perm.coe_one, id_eq]
        have hs_eq : (σ ^ s) j = k := by
          rw [← zpow_natCast, ← hr, hq, add_comm, _root_.zpow_add, Equiv.Perm.mul_apply, hpow_mj]
        refine ⟨s, ?_, by omega, hs_eq⟩
        by_contra hs0
        have hs_zero : s = 0 := by omega
        rw [hs_zero] at hs_eq
        exact hjk (by simpa using hs_eq)
      obtain ⟨s, hs0, hsm, hsk⟩ := hex
      let A : Finset (Fin n) :=
        insert k ((Finset.range s).filter (1 ≤ ·) |>.image fun t ↦ (σ ^ t) j)
      have hkA : k ∈ A := Finset.mem_insert_self k _
      have hjA : j ∉ A := by
        simp only [A, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
        rintro (rfl | ⟨t, ⟨ht1, ht2⟩, htj⟩)
        · exact hjk rfl
        · have hdvd := pow_cycleOf_eq_self_imp_dvd σ j htj
          have hle := Nat.le_of_dvd ht2 hdvd
          omega
      have hclosed : ∀ x ∈ A, (σ * τ) x ∈ A := by
        intro x hx
        simp only [A, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
          Finset.mem_range] at hx ⊢
        rcases hx with rfl | ⟨t, ⟨hts, ht1⟩, rfl⟩
        · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
          by_cases hs1 : s = 1
          · left
            simpa [hs1] using hsk
          · right
            exact ⟨1, ⟨by omega, le_rfl⟩, by simp⟩
        · have hne_j : (σ ^ t) j ≠ j := by
            intro htj
            have hdvd := pow_cycleOf_eq_self_imp_dvd σ j htj
            have hle := Nat.le_of_dvd ht1 hdvd
            omega
          have hne_k : (σ ^ t) j ≠ k := by
            intro htk
            have hdif : (σ ^ (s - t)) j = j := by
              have hmul : (σ ^ t) ((σ ^ (s - t)) j) = (σ ^ s) j := by
                rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hts)]
              rw [hsk, ← htk] at hmul
              exact (σ ^ t).injective hmul
            have hdvd := pow_cycleOf_eq_self_imp_dvd σ j hdif
            have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hts) hdvd
            omega
          rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_j hne_k,
            ← Equiv.Perm.mul_apply, ← pow_succ']
          by_cases hts1 : t + 1 = s
          · left
            rw [hts1, hsk]
          · right
            exact ⟨t + 1, ⟨by omega, by omega⟩, rfl⟩
      have hpowA : ∀ m : ℕ, ((σ * τ) ^ m) k ∈ A := by
        intro m
        induction m with
        | zero => simpa using hkA
        | succ m ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          exact hclosed _ ih
      intro hs_jk
      obtain ⟨r, hr⟩ := hs_jk.symm
      set M := orderOf (σ * τ)
      have hM_pos : 0 < M := orderOf_pos (σ * τ)
      have hM_int : (M : ℤ) ≠ 0 := by exact_mod_cast hM_pos.ne'
      let s' : ℕ := Int.toNat (r % M)
      have hr' : ((σ * τ) ^ s') k = j := by
        have hs_nat : (s' : ℤ) = r % M := Int.toNat_of_nonneg (Int.emod_nonneg r hM_int)
        have hq : ∃ q : ℤ, r = M * q + s' :=
          ⟨r / M, by rw [hs_nat]; linarith [Int.emod_add_mul_ediv r M]⟩
        obtain ⟨q, hq⟩ := hq
        have hpow_M : (σ * τ) ^ M = 1 := pow_orderOf_eq_one (σ * τ)
        rw [← zpow_natCast, ← hr, hq, add_comm, _root_.zpow_add, Equiv.Perm.mul_apply,
          _root_.zpow_mul (σ * τ) (M : ℤ) q, zpow_natCast (σ * τ) M, hpow_M, _root_.one_zpow,
          Equiv.Perm.coe_one, id_eq]
      exact hjA (hr' ▸ hpowA s')
    exact hnot hs
  · intro hns
    have hmid := midList_mul_swap_eq σ hns
    have hj_mem : j ∈ orbitList (σ * τ) k := by
      rw [orbitList, hmid]
      simp [orbitList]
    exact (mem_orbitList_sameCycle (σ * τ) k j hj_mem).symm

private lemma chainProd_eq_of_off_eq' {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (S : Finset (Fin n))
    (hAB : ∀ a b : Fin n, a ∉ S → b ∉ S → A a b = B a b) :
    ∀ (u : List (Fin n)) (x z : Fin n),
      x ∉ S → z ∉ S → (∀ y ∈ u, y ∉ S) →
      chainProd A x (u ++ [z]) = chainProd B x (u ++ [z])
  | [], x, z, hx, hz, _ => by simp [hAB x z hx hz]
  | y :: us, x, z, hx, hz, hu => by
    have hy : y ∉ S := hu y (by simp)
    have hus : ∀ w ∈ us, w ∉ S := fun w hw ↦ hu w (by simp [hw])
    simp only [List.cons_append, chainProd_cons, hAB x y hx hy,
      chainProd_eq_of_off_eq' A B S hAB us y z hy hz hus]

private noncomputable def otherCycleProdRe {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) : ℝ :=
  (∏ m ∈ Finset.univ.filter (fun m : Fin n ↦ σ m = m ∧ m ∉ S), (A m m).re) *
    ∏ c ∈ σ.cycleFactorsFinset.filter (fun c ↦ Disjoint c.support S), cycleChainRe A c

private lemma prod_cycleProd_re_eq_orbit_mul_other {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    (∏ m : Fin n, (cycleProd A σ m).re) =
      (chainProd A k (orbitList σ k)).re * otherCycleProdRe A σ {k} := by
  rw [prod_cycleProd_re_eq_prod_cycleFactors, otherCycleProdRe]
  by_cases hk : σ k = k
  · have hfix_split :
        (∏ m ∈ Finset.univ.filter (fun m : Fin n ↦ σ m = m), (A m m).re) =
          (A k k).re *
            ∏ m ∈ Finset.univ.filter (fun m : Fin n ↦ σ m = m ∧ m ∉ ({k} : Finset (Fin n))),
              (A m m).re := by
      have hpart :
          Finset.univ.filter (fun m : Fin n ↦ σ m = m) =
            insert k (Finset.univ.filter fun m : Fin n ↦ σ m = m ∧ m ∉ ({k} : Finset (Fin n))) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        by_cases hmk : m = k
        · subst hmk; simp [hk]
        · simp [hmk]
      rw [hpart, Finset.prod_insert]
      simp
    have hdisj :
        σ.cycleFactorsFinset.filter (fun c ↦ Disjoint c.support {k}) = σ.cycleFactorsFinset := by
      rw [Finset.filter_eq_self]
      intro c hc
      rw [Finset.disjoint_singleton_right]
      intro hmem
      have hck : c k = σ k := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 k hmem
      exact Equiv.Perm.mem_support.mp hmem (hck.trans hk)
    rw [hfix_split, hdisj, orbitList_of_fix σ hk, chainProd_cons, chainProd_nil, mul_one, mul_assoc]
  · have hfix_eq :
        Finset.univ.filter (fun m : Fin n ↦ σ m = m) =
          Finset.univ.filter (fun m : Fin n ↦ σ m = m ∧ m ∉ ({k} : Finset (Fin n))) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hm
        exact ⟨hm, fun hmk ↦ hk (hmk ▸ hm)⟩
      · exact And.left
    have hcyc_mem : σ.cycleOf k ∈ σ.cycleFactorsFinset :=
      Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Equiv.Perm.mem_support.mpr hk)
    have hcyc_not_disj : ¬ Disjoint (σ.cycleOf k).support {k} := by
      rw [Finset.disjoint_singleton_right]
      push Not
      exact Equiv.Perm.mem_support.mpr (by rw [Equiv.Perm.cycleOf_apply_self]; exact hk)
    have hcyc_insert :
        σ.cycleFactorsFinset =
          insert (σ.cycleOf k)
            (σ.cycleFactorsFinset.filter fun c ↦ Disjoint c.support {k}) := by
      ext c
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.disjoint_singleton_right]
      constructor
      · intro hc
        by_cases hkc : k ∈ c.support
        · left
          exact (Equiv.Perm.eq_cycleOf_of_mem_cycleFactorsFinset_iff σ c hc k).mpr hkc
        · right
          exact ⟨hc, hkc⟩
      · rintro (rfl | ⟨hc, _⟩)
        · exact hcyc_mem
        · exact hc
    have hnotmem :
        σ.cycleOf k ∉ σ.cycleFactorsFinset.filter (fun c ↦ Disjoint c.support {k}) := by
      simp only [Finset.mem_filter, not_and]
      intro _
      exact hcyc_not_disj
    rw [hfix_eq]
    conv_lhs => rw [hcyc_insert, Finset.prod_insert hnotmem]
    rw [cycleChainRe_cycleOf_eq A σ hk]
    ring

private lemma otherCycleProdRe_eq_of_off_eq {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (hAB : ∀ a b : Fin n, a ∉ S → b ∉ S → A a b = B a b) :
    otherCycleProdRe A σ S = otherCycleProdRe B σ S := by
  rw [otherCycleProdRe, otherCycleProdRe]
  congr 1
  · refine Finset.prod_congr rfl fun m hm ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    rw [hAB m m hm.2 hm.2]
  · refine Finset.prod_congr rfl fun c hc ↦ ?_
    simp only [Finset.mem_filter] at hc
    have hcyc : c.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc.1).1
    obtain ⟨x, hx⟩ := hcyc.nonempty_support
    rw [cycleChainRe_eq_of_mem_support A c hcyc x hx,
      cycleChainRe_eq_of_mem_support B c hcyc x hx]
    have hdisj : ∀ y ∈ c.support, y ∉ S := fun y hy hyS ↦
      Finset.disjoint_left.mp hc.2 hy hyS
    have hxS : x ∉ S := hdisj x hx
    have hmem_supp : ∀ t : ℕ, (c ^ t) x ∈ c.support := by
      intro t
      rw [Equiv.Perm.mem_support] at hx ⊢
      intro hfix
      apply hx
      have hcomm : (c ^ t) (c x) = c ((c ^ t) x) := by
        rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ, ← pow_succ']
      exact (c ^ t).injective (by rw [hcomm, hfix])
    have hlist_not : ∀ y ∈ (List.range (c.support.card - 1)).map (fun t ↦ (c ^ (t + 1)) x),
        y ∉ S := by
      intro y hy
      simp only [List.mem_map, List.mem_range] at hy
      obtain ⟨t, _, rfl⟩ := hy
      exact hdisj _ (hmem_supp (t + 1))
    congr 1
    exact chainProd_eq_of_off_eq' A B S hAB _ x x hxS hxS hlist_not

private lemma mem_cycleFactorsFinset_invertCycleAt_of_disjoint {n : ℕ}
    (σ : Equiv.Perm (Fin n)) {m : Fin n} {S : Finset (Fin n)} (hmS : m ∈ S)
    {c : Equiv.Perm (Fin n)} (hc : c ∈ σ.cycleFactorsFinset) (hdisj : Disjoint c.support S) :
    c ∈ (invertCycleAt m σ).cycleFactorsFinset := by
  rw [Equiv.Perm.mem_cycleFactorsFinset_iff] at hc ⊢
  refine ⟨hc.1, fun a ha ↦ ?_⟩
  have hma : ¬ σ.SameCycle m a := by
    intro h
    obtain ⟨r, hr⟩ := h.symm
    set M := orderOf σ
    have hM_pos : 0 < M := orderOf_pos σ
    have hM_int : (M : ℤ) ≠ 0 := by exact_mod_cast hM_pos.ne'
    let s : ℕ := Int.toNat (r % M)
    have hs_nat : (s : ℤ) = r % M := Int.toNat_of_nonneg (Int.emod_nonneg r hM_int)
    have hdiv : ∃ q : ℤ, r = M * q + s :=
      ⟨r / M, by rw [hs_nat]; linarith [Int.emod_add_mul_ediv r M]⟩
    obtain ⟨q, hq⟩ := hdiv
    have hpow_M : σ ^ M = 1 := pow_orderOf_eq_one σ
    have hrs : (σ ^ s) a = m := by
      rw [← zpow_natCast, ← hr, hq, add_comm, _root_.zpow_add, Equiv.Perm.mul_apply,
        _root_.zpow_mul σ (M : ℤ) q, zpow_natCast σ M, hpow_M, _root_.one_zpow,
        Equiv.Perm.coe_one, id_eq]
    have hsupp_pow : ∀ t : ℕ, (σ ^ t) a ∈ c.support := by
      intro t
      induction t with
      | zero => simpa using ha
      | succ t ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ← hc.2 _ ih]
        rw [Equiv.Perm.mem_support] at ih ⊢
        intro hfix
        apply ih
        exact c.injective hfix
    have hm_supp : m ∈ c.support := hrs ▸ hsupp_pow s
    exact Finset.disjoint_left.mp hdisj hm_supp hmS
  rw [hc.2 a ha, invertCycleAt_apply_of_not_sameCycle σ m a hma]

private lemma otherCycleProdRe_invertCycleAt {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (σ : Equiv.Perm (Fin n))
    {m : Fin n} {S : Finset (Fin n)} (hmS : m ∈ S) :
    otherCycleProdRe A (invertCycleAt m σ) S = otherCycleProdRe A σ S := by
  rw [otherCycleProdRe, otherCycleProdRe]
  have hfix :
      Finset.univ.filter (fun x : Fin n ↦ invertCycleAt m σ x = x ∧ x ∉ S) =
        Finset.univ.filter (fun x : Fin n ↦ σ x = x ∧ x ∉ S) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine and_congr_left fun _ ↦ ?_
    by_cases hsmx : σ.SameCycle m x
    · rw [invertCycleAt_apply_of_sameCycle σ m x hsmx]
      constructor
      · intro hinv
        have h1 := congrArg (σ.cycleOf m) hinv
        have happ : (σ.cycleOf m) ((σ.cycleOf m)⁻¹ x) = x := Equiv.apply_symm_apply _ _
        rw [happ, hsmx.cycleOf_apply] at h1
        exact h1.symm
      · intro hx
        apply (σ.cycleOf m).injective
        have happ : (σ.cycleOf m) ((σ.cycleOf m)⁻¹ x) = x := Equiv.apply_symm_apply _ _
        rw [happ, hsmx.cycleOf_apply, hx]
    · rw [invertCycleAt_apply_of_not_sameCycle σ m x hsmx]
  have hcyc :
      (invertCycleAt m σ).cycleFactorsFinset.filter (fun c ↦ Disjoint c.support S) =
        σ.cycleFactorsFinset.filter (fun c ↦ Disjoint c.support S) := by
    ext c
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hc, hdisj⟩
      refine ⟨?_, hdisj⟩
      have h1 := mem_cycleFactorsFinset_invertCycleAt_of_disjoint (invertCycleAt m σ) hmS hc hdisj
      rwa [invertCycleAt_involutive m σ] at h1
    · rintro ⟨hc, hdisj⟩
      exact ⟨mem_cycleFactorsFinset_invertCycleAt_of_disjoint σ hmS hc hdisj, hdisj⟩
  rw [hfix, hcyc]

private lemma otherCycleProdRe_split_pair {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (σ : Equiv.Perm (Fin n))
    {j k : Fin n} (hjk : j ≠ k) (hns : ¬ σ.SameCycle j k) :
    otherCycleProdRe A σ {k} =
      (chainProd A j (orbitList σ j)).re * otherCycleProdRe A σ {j, k} := by
  rw [otherCycleProdRe, otherCycleProdRe]
  by_cases hj : σ j = j
  · have hfix_split :
        (∏ m ∈ Finset.univ.filter (fun m : Fin n ↦ σ m = m ∧ m ∉ ({k} : Finset (Fin n))),
            (A m m).re) =
          (A j j).re *
            ∏ m ∈ Finset.univ.filter
                (fun m : Fin n ↦ σ m = m ∧ m ∉ ({j, k} : Finset (Fin n))),
              (A m m).re := by
      have hpart :
          Finset.univ.filter (fun m : Fin n ↦ σ m = m ∧ m ∉ ({k} : Finset (Fin n))) =
            insert j (Finset.univ.filter
              fun m : Fin n ↦ σ m = m ∧ m ∉ ({j, k} : Finset (Fin n))) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        by_cases hmj : m = j
        · subst hmj; simp [hj, hjk]
        · simp [hmj]
      rw [hpart, Finset.prod_insert]
      simp
    have hcyc_eq :
        σ.cycleFactorsFinset.filter (fun c ↦ Disjoint c.support {k}) =
          σ.cycleFactorsFinset.filter (fun c ↦ Disjoint c.support {j, k}) := by
      ext c
      simp only [Finset.mem_filter, Finset.disjoint_insert_right, Finset.disjoint_singleton_right]
      constructor
      · rintro ⟨hc, hkc⟩
        refine ⟨hc, ?_, hkc⟩
        intro hjc
        have hcj : c j = σ j := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 j hjc
        exact Equiv.Perm.mem_support.mp hjc (hcj.trans hj)
      · rintro ⟨hc, _, hkc⟩
        exact ⟨hc, hkc⟩
    rw [hfix_split, hcyc_eq, orbitList_of_fix σ hj, chainProd_cons, chainProd_nil, mul_one,
      mul_assoc]
  · have hfix_eq :
        Finset.univ.filter (fun m : Fin n ↦ σ m = m ∧ m ∉ ({k} : Finset (Fin n))) =
          Finset.univ.filter (fun m : Fin n ↦ σ m = m ∧ m ∉ ({j, k} : Finset (Fin n))) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hm, hmk⟩
        refine ⟨hm, ?_⟩
        rintro (rfl | hmk')
        · exact hj hm
        · exact hmk hmk'
      · rintro ⟨hm, hmj⟩
        exact ⟨hm, fun hmk ↦ hmj (Or.inr hmk)⟩
    have hcyc_mem : σ.cycleOf j ∈ σ.cycleFactorsFinset :=
      Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Equiv.Perm.mem_support.mpr hj)
    have hcyc_disj_k : Disjoint (σ.cycleOf j).support {k} := by
      rw [Finset.disjoint_singleton_right]
      intro hk_mem
      have hsame : σ.SameCycle j k :=
        (Equiv.Perm.mem_support.mp hk_mem |> fun h ↦ by
          by_contra hns'
          exact h (Equiv.Perm.cycleOf_apply_of_not_sameCycle hns'))
      exact hns hsame
    have hcyc_insert :
        σ.cycleFactorsFinset.filter (fun c ↦ Disjoint c.support {k}) =
          insert (σ.cycleOf j)
            (σ.cycleFactorsFinset.filter fun c ↦ Disjoint c.support {j, k}) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.disjoint_insert_right,
        Finset.disjoint_singleton_right]
      constructor
      · rintro ⟨hc, hkc⟩
        by_cases hjc : j ∈ c.support
        · left
          exact (Equiv.Perm.eq_cycleOf_of_mem_cycleFactorsFinset_iff σ c hc j).mpr hjc
        · right
          exact ⟨hc, hjc, hkc⟩
      · rintro (rfl | ⟨hc, _, hkc⟩)
        · exact ⟨hcyc_mem, Finset.disjoint_singleton_right.mp hcyc_disj_k⟩
        · exact ⟨hc, hkc⟩
    have hnotmem :
        σ.cycleOf j ∉ σ.cycleFactorsFinset.filter (fun c ↦ Disjoint c.support {j, k}) := by
      simp only [Finset.mem_filter, not_and]
      intro _ hdisj
      exact Finset.disjoint_left.mp hdisj
        (Equiv.Perm.mem_support.mpr (by rw [Equiv.Perm.cycleOf_apply_self]; exact hj))
        (by simp : j ∈ ({j, k} : Finset (Fin n)))
    rw [hfix_eq]
    conv_lhs => rw [hcyc_insert, Finset.prod_insert hnotmem]
    rw [cycleChainRe_cycleOf_eq A σ hj]
    ring

private lemma otherCycleProdRe_mul_swap {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (σ : Equiv.Perm (Fin n))
    {j k : Fin n} (hjk : j ≠ k) (hns : ¬ σ.SameCycle j k) :
    otherCycleProdRe A (σ * Equiv.swap j k) {k} = otherCycleProdRe A σ {j, k} := by
  set τ : Equiv.Perm (Fin n) := Equiv.swap j k
  rw [otherCycleProdRe, otherCycleProdRe]
  have hfix :
      Finset.univ.filter (fun m : Fin n ↦ (σ * τ) m = m ∧ m ∉ ({k} : Finset (Fin n))) =
        Finset.univ.filter (fun m : Fin n ↦ σ m = m ∧ m ∉ ({j, k} : Finset (Fin n))) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hm, hmk⟩
      have hmj : m ≠ j := by
        intro heq
        subst heq
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left] at hm
        exact hns (Equiv.Perm.SameCycle.symm ⟨1, by simpa using hm⟩)
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hmj hmk] at hm
      refine ⟨hm, ?_⟩
      rintro (rfl | rfl) <;> contradiction
    · rintro ⟨hm, hmjk⟩
      have hmj : m ≠ j := fun h ↦ hmjk (Or.inl h)
      have hmk : m ≠ k := fun h ↦ hmjk (Or.inr h)
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hmj hmk]
      exact ⟨hm, hmk⟩
  have hcyc :
      (σ * τ).cycleFactorsFinset.filter (fun c ↦ Disjoint c.support {k}) =
        σ.cycleFactorsFinset.filter (fun c ↦ Disjoint c.support {j, k}) := by
    have hsame_στ : (σ * τ).SameCycle j k := (sameCycle_mul_swap_iff_not σ hjk).mpr hns
    ext c
    simp only [Finset.mem_filter, Equiv.Perm.mem_cycleFactorsFinset_iff,
      Finset.disjoint_insert_right, Finset.disjoint_singleton_right]
    constructor
    · rintro ⟨⟨hc1, hc2⟩, hkc⟩
      have hjc : j ∉ c.support := by
        intro hjc
        have heq := (Equiv.Perm.eq_cycleOf_of_mem_cycleFactorsFinset_iff (σ * τ) c
          (Equiv.Perm.mem_cycleFactorsFinset_iff.mpr ⟨hc1, hc2⟩) j).mpr hjc
        have hmem_k : k ∈ c.support := by
          rw [heq, Equiv.Perm.mem_support, hsame_στ.cycleOf_apply]
          intro hfix_k
          have h1 : (σ * τ) k = k := hfix_k
          rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right] at h1
          exact hns ⟨1, by simpa using h1⟩
        exact hkc hmem_k
      refine ⟨⟨hc1, fun a ha ↦ ?_⟩, hjc, hkc⟩
      have haj : a ≠ j := fun h ↦ hjc (h ▸ ha)
      have hak : a ≠ k := fun h ↦ hkc (h ▸ ha)
      rw [hc2 a ha, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne haj hak]
    · rintro ⟨⟨hc1, hc2⟩, hjc, hkc⟩
      refine ⟨⟨hc1, fun a ha ↦ ?_⟩, hkc⟩
      have haj : a ≠ j := fun h ↦ hjc (h ▸ ha)
      have hak : a ≠ k := fun h ↦ hkc (h ▸ ha)
      rw [hc2 a ha, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne haj hak]
  rw [hfix, hcyc]

private lemma chainProd_orbit_invertCycleAt_star {n : ℕ}
    {H : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hH : H.IsHermitian)
    (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    chainProd H j (orbitList (invertCycleAt j σ) j) = star (chainProd H j (orbitList σ j)) := by
  rw [orbitList, orbitList, midList_invertCycleAt_reverse, star_chainProd_of_isHermitian hH]

private lemma midList_invertCycleAt_of_not_sameCycle {n : ℕ}
    (σ : Equiv.Perm (Fin n)) {j k : Fin n} (hns : ¬ σ.SameCycle j k) :
    midList (invertCycleAt j σ) k = midList σ k := by
  have hpow : ∀ t : ℕ, ((invertCycleAt j σ) ^ t) k = (σ ^ t) k := fun t ↦ by
    rw [← zpow_natCast, invertCycleAt_zpow_of_not_sameCycle σ j (↑t) k hns, zpow_natCast]
  have hcyc : (invertCycleAt j σ).cycleOf k = σ.cycleOf k :=
    invertCycleAt_cycleOf_of_not_sameCycle σ hns
  rw [midList, midList, hcyc]
  refine List.map_congr_left fun t _ ↦ ?_
  exact hpow (t + 1)

private lemma chainProd_join_orbit_mid {n : ℕ}
    (H : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (σ : Equiv.Perm (Fin n))
    {j k : Fin n} (hns : ¬ σ.SameCycle j k) (z : Fin n) :
    chainProd H j (midList (σ * Equiv.swap j k) k ++ [z]) =
      chainProd H j (orbitList σ j) * chainProd H j (midList σ k ++ [z]) := by
  rw [midList_mul_swap_eq σ hns, orbitList, List.append_assoc, List.append_assoc,
    List.singleton_append, chainProd_append_cons H (midList σ j) (midList σ k ++ [z]) j j,
    ← orbitList]

private lemma sum_transvection_cross_eq_zero {n : ℕ}
    {H : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hH : H.IsHermitian)
    {j k : Fin n} (hjk : j ≠ k) (lam mu : Quaternion ℝ) (z : Fin n) :
    (∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ((star lam * chainProd H j (midList σ k ++ [z]) * mu).re *
          otherCycleProdRe H σ {k})) = 0 := by
  set τ : Equiv.Perm (Fin n) := Equiv.swap j k
  let sDisj : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ ¬ σ.SameCycle j k
  let sSame : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ.SameCycle j k
  let f : Equiv.Perm (Fin n) → ℝ := fun σ ↦
    ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ((star lam * chainProd H j (midList σ k ++ [z]) * mu).re * otherCycleProdRe H σ {k})
  have hsplit : (∑ σ : Equiv.Perm (Fin n), f σ) = (∑ σ ∈ sDisj, f σ) + ∑ σ ∈ sSame, f σ := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ : Equiv.Perm (Fin n) ↦
      ¬ σ.SameCycle j k)]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext σ
    simp [sSame]
  have hbij_same : (∑ σ ∈ sSame, f σ) = ∑ σ ∈ sDisj, f (σ * τ) := by
    refine (Finset.sum_bij (fun σ _ ↦ σ * τ) ?_ ?_ ?_ fun _ _ ↦ rfl).symm
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, sDisj, sSame] at hσ ⊢
      exact (sameCycle_mul_swap_iff_not σ hjk).mpr hσ
    · intro σ₁ _ σ₂ _ h
      have := congrArg (· * τ) h
      simpa [τ, mul_assoc] using this
    · intro σ' hσ'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, sSame, sDisj] at hσ' ⊢
      refine ⟨σ' * τ, ?_, by simp [τ, mul_assoc]⟩
      intro hns
      exact (sameCycle_mul_swap_iff_not σ' hjk).mp hns hσ'
  let invJ : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
    ⟨invertCycleAt j, invertCycleAt j, invertCycleAt_involutive j, invertCycleAt_involutive j⟩
  have hinvJ_eq : ∀ σ : Equiv.Perm (Fin n), invJ σ = invertCycleAt j σ := fun _ ↦ rfl
  have hinvJ_disj : ∀ σ : Equiv.Perm (Fin n), invJ σ ∈ sDisj ↔ σ ∈ sDisj := by
    intro σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sDisj, hinvJ_eq]
    rw [invertCycleAt_sameCycle_iff]
  have hsum_disj_inv : (∑ σ ∈ sDisj, f σ) = ∑ σ ∈ sDisj, f (invJ σ) := by
    refine Finset.sum_bij (fun σ _ ↦ invJ σ) ?_ ?_ ?_ ?_
    · intro σ hσ; exact (hinvJ_disj σ).mpr hσ
    · intro σ₁ _ σ₂ _ h; exact invJ.injective h
    · intro σ hσ
      refine ⟨invJ σ, (hinvJ_disj σ).mpr hσ, ?_⟩
      simp [hinvJ_eq, invertCycleAt_involutive j σ]
    · intro σ _
      simp [hinvJ_eq, invertCycleAt_involutive j σ]
  have hsum_same_inv : (∑ σ ∈ sDisj, f (σ * τ)) = ∑ σ ∈ sDisj, f (invJ σ * τ) := by
    refine Finset.sum_bij (fun σ _ ↦ invJ σ) ?_ ?_ ?_ ?_
    · intro σ hσ; exact (hinvJ_disj σ).mpr hσ
    · intro σ₁ _ σ₂ _ h; exact invJ.injective h
    · intro σ hσ
      refine ⟨invJ σ, (hinvJ_disj σ).mpr hσ, ?_⟩
      simp [hinvJ_eq, invertCycleAt_involutive j σ]
    · intro σ _
      simp [hinvJ_eq, invertCycleAt_involutive j σ]
  have hdouble : 2 * (∑ σ : Equiv.Perm (Fin n), f σ) = 0 := by
    have hdisj2 : 2 * (∑ σ ∈ sDisj, f σ) = ∑ σ ∈ sDisj, (f σ + f (invJ σ)) := by
      rw [two_mul]
      conv_rhs => rw [Finset.sum_add_distrib]
      conv_lhs => rhs; rw [hsum_disj_inv]
    have hsame2 : 2 * (∑ σ ∈ sDisj, f (σ * τ)) = ∑ σ ∈ sDisj, (f (σ * τ) + f (invJ σ * τ)) := by
      rw [two_mul]
      conv_rhs => rw [Finset.sum_add_distrib]
      conv_lhs => rhs; rw [hsum_same_inv]
    rw [hsplit, hbij_same, mul_add, hdisj2, hsame2, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun σ hσ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sDisj] at hσ
    have hsign_inv : Equiv.Perm.sign (invJ σ) = Equiv.Perm.sign σ :=
      sign_invertCycleAt σ j
    have hsign_swap : Equiv.Perm.sign (σ * τ) = -Equiv.Perm.sign σ := by
      rw [map_mul, Equiv.Perm.sign_swap hjk, mul_neg_one]
    have hsign_swap_inv : Equiv.Perm.sign (invJ σ * τ) = -Equiv.Perm.sign σ := by
      rw [map_mul, Equiv.Perm.sign_swap hjk, mul_neg_one, hsign_inv]
    have hmid_inv : midList (invJ σ) k = midList σ k :=
      midList_invertCycleAt_of_not_sameCycle σ hσ
    have hother_σ :
        otherCycleProdRe H σ {k} =
          (chainProd H j (orbitList σ j)).re * otherCycleProdRe H σ {j, k} :=
      otherCycleProdRe_split_pair H σ hjk hσ
    have hother_inv :
        otherCycleProdRe H (invJ σ) {k} =
          (chainProd H j (orbitList σ j)).re * otherCycleProdRe H σ {j, k} := by
      have hns_inv : ¬ (invJ σ).SameCycle j k := by
        rwa [hinvJ_eq, invertCycleAt_sameCycle_iff]
      rw [otherCycleProdRe_split_pair H (invJ σ) hjk hns_inv, hinvJ_eq,
        chainProd_orbit_invertCycleAt_star hH σ j,
        otherCycleProdRe_invertCycleAt H σ (by simp : j ∈ ({j, k} : Finset (Fin n)))]
      simp
    have hother_στ : otherCycleProdRe H (σ * τ) {k} = otherCycleProdRe H σ {j, k} :=
      otherCycleProdRe_mul_swap H σ hjk hσ
    have hother_invτ :
        otherCycleProdRe H (invJ σ * τ) {k} = otherCycleProdRe H σ {j, k} := by
      have hns_inv : ¬ (invJ σ).SameCycle j k := by
        rwa [hinvJ_eq, invertCycleAt_sameCycle_iff]
      rw [otherCycleProdRe_mul_swap H (invJ σ) hjk hns_inv, hinvJ_eq,
        otherCycleProdRe_invertCycleAt H σ (by simp : j ∈ ({j, k} : Finset (Fin n)))]
    have hns_inv : ¬ (invJ σ).SameCycle j k := by
      rwa [hinvJ_eq, invertCycleAt_sameCycle_iff]
    have hwalk_στ :
        chainProd H j (midList (σ * τ) k ++ [z]) =
          chainProd H j (orbitList σ j) * chainProd H j (midList σ k ++ [z]) :=
      chainProd_join_orbit_mid H σ hσ z
    have hwalk_invτ :
        chainProd H j (midList (invJ σ * τ) k ++ [z]) =
          star (chainProd H j (orbitList σ j)) * chainProd H j (midList σ k ++ [z]) := by
      rw [chainProd_join_orbit_mid H (invJ σ) hns_inv z, hinvJ_eq,
        chainProd_orbit_invertCycleAt_star hH σ j, ← hinvJ_eq, hmid_inv]
    set C := chainProd H j (orbitList σ j)
    set W := chainProd H j (midList σ k ++ [z])
    set P := otherCycleProdRe H σ {j, k}
    set s : ℝ := ((Equiv.Perm.sign σ : ℤ) : ℝ)
    have hCadd : C + star C = ((2 * C.re : ℝ) : Quaternion ℝ) := by
      ext <;> simp; ring
    have hre_sum :
        (star lam * (C * W) * mu).re + (star lam * (star C * W) * mu).re =
          2 * C.re * (star lam * W * mu).re := by
      have h1 :
          (star lam * (C * W) * mu) + (star lam * (star C * W) * mu) =
            ((2 * C.re : ℝ) : Quaternion ℝ) * (star lam * W * mu) := by
        calc
          star lam * (C * W) * mu + star lam * (star C * W) * mu
              = star lam * ((C + star C) * W) * mu := by simp only [add_mul, mul_add]
          _ = star lam * (((2 * C.re : ℝ) : Quaternion ℝ) * W) * mu := by rw [hCadd]
          _ = ((2 * C.re : ℝ) : Quaternion ℝ) * (star lam * W * mu) := by
              rw [← mul_assoc (star lam), ← real_coe_mul_comm (2 * C.re) (star lam)]
              simp only [mul_assoc]
      have h2 := congrArg QuaternionAlgebra.re h1
      simpa using h2
    have hf1 : f σ = s * ((star lam * W * mu).re * (C.re * P)) := by
      simp only [f, s]
      rw [hother_σ]
    have hf2 : f (invJ σ) = s * ((star lam * W * mu).re * (C.re * P)) := by
      simp only [f, s]
      rw [hsign_inv, hmid_inv, hother_inv]
    have hf3 : f (σ * τ) = -s * ((star lam * (C * W) * mu).re * P) := by
      simp only [f, s]
      rw [hsign_swap, hwalk_στ, hother_στ]
      simp [Int.cast_neg]
    have hf4 : f (invJ σ * τ) = -s * ((star lam * (star C * W) * mu).re * P) := by
      simp only [f, s]
      rw [hsign_swap_inv, hwalk_invτ, hother_invτ]
      simp [Int.cast_neg]
    rw [hf1, hf2, hf3, hf4]
    calc
      s * ((star lam * W * mu).re * (C.re * P)) + s * ((star lam * W * mu).re * (C.re * P)) +
          (-s * ((star lam * (C * W) * mu).re * P) + -s * ((star lam * (star C * W) * mu).re * P))
          = s * P * (2 * C.re * (star lam * W * mu).re -
              ((star lam * (C * W) * mu).re + (star lam * (star C * W) * mu).re)) := by ring
      _ = 0 := by rw [hre_sum, sub_self, mul_zero]
  linarith

/-- Lemma 2.6: for any quaternion Hermitian matrix $H^* = H$, distinct
indices $j \ne k$, and quaternion $\lambda \in \mathbb{H}$,
$$\det\bigl(P^*(k, j_\lambda) H P(k, j_\lambda)\bigr) = \det H.$$ -/
theorem qdet_conj_transvection {n : ℕ}
    {H : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hH : H.IsHermitian)
    {j k : Fin n} (hjk : j ≠ k) (lam : Quaternion ℝ) :
    qdet ((transvectionCol k j lam)ᴴ * H * transvectionCol k j lam) = qdet H := by
  set P := transvectionCol k j lam
  set H' := Pᴴ * H * P
  have hH' : H'.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hH.eq, ← Matrix.mul_assoc]
  rw [qdet_eq_sum_re_of_isHermitian hH', qdet_eq_sum_re_of_isHermitian hH]
  have h_off : ∀ a b : Fin n, a ∉ ({k} : Finset (Fin n)) → b ∉ ({k} : Finset (Fin n)) →
      H' a b = H a b := by
    intro a b ha hb
    simp only [Finset.mem_singleton] at ha hb
    rw [show H' = Pᴴ * H * P from rfl, conjTranspose_transvectionCol_mul_mul H hjk lam a b]
    simp [ha, hb]
  have hother : ∀ σ : Equiv.Perm (Fin n),
      otherCycleProdRe H' σ {k} = otherCycleProdRe H σ {k} := fun σ ↦
    otherCycleProdRe_eq_of_off_eq H' H σ {k} h_off
  have horbit_re : ∀ σ : Equiv.Perm (Fin n),
      (chainProd H' k (orbitList σ k)).re =
        (chainProd H k (orbitList σ k)).re +
          (star lam * chainProd H j (midList σ k ++ [k]) * 1).re +
          (chainProd H k (midList σ k ++ [j]) * lam).re +
          (star lam * chainProd H j (midList σ k ++ [j]) * lam).re := by
    intro σ
    rw [show H' = Pᴴ * H * P from rfl, chainProd_transvection_orbit H σ hjk lam, orbitList]
    simp [mul_one]
  let S0 : ℝ := ∑ σ : Equiv.Perm (Fin n),
    ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ((chainProd H k (orbitList σ k)).re * otherCycleProdRe H σ {k})
  let S1 : ℝ := ∑ σ : Equiv.Perm (Fin n),
    ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ((star lam * chainProd H j (midList σ k ++ [k]) * 1).re * otherCycleProdRe H σ {k})
  let S2 : ℝ := ∑ σ : Equiv.Perm (Fin n),
    ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ((chainProd H k (midList σ k ++ [j]) * lam).re * otherCycleProdRe H σ {k})
  let S3 : ℝ := ∑ σ : Equiv.Perm (Fin n),
    ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ((star lam * chainProd H j (midList σ k ++ [j]) * lam).re * otherCycleProdRe H σ {k})
  have hS1 : S1 = 0 := sum_transvection_cross_eq_zero hH hjk lam 1 k
  have hS3 : S3 = 0 := sum_transvection_cross_eq_zero hH hjk lam lam j
  have hS2 : S2 = S1 := by
    let invK : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
      ⟨invertCycleAt k, invertCycleAt k, invertCycleAt_involutive k, invertCycleAt_involutive k⟩
    refine Fintype.sum_equiv invK _ _ fun σ ↦ ?_
    change ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ((chainProd H k (midList σ k ++ [j]) * lam).re * otherCycleProdRe H σ {k}) =
      ((Equiv.Perm.sign (invertCycleAt k σ) : ℤ) : ℝ) *
        ((star lam * chainProd H j (midList (invertCycleAt k σ) k ++ [k]) * 1).re *
          otherCycleProdRe H (invertCycleAt k σ) {k})
    rw [sign_invertCycleAt, re_chainProd_col_eq_row_invertCycleAt hH σ j k lam, mul_one,
      otherCycleProdRe_invertCycleAt H σ (Finset.mem_singleton_self k)]
  have hsum_coe : ∀ g : Equiv.Perm (Fin n) → ℝ,
      (∑ σ : Equiv.Perm (Fin n), (g σ : Quaternion ℝ)) =
        ((∑ σ : Equiv.Perm (Fin n), g σ : ℝ) : Quaternion ℝ) := by
    intro g
    induction (Finset.univ : Finset (Equiv.Perm (Fin n))) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]
      ext <;> simp
  have hLHS :
      (∑ σ : Equiv.Perm (Fin n),
        ((((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ m : Fin n, (cycleProd H' σ m).re : ℝ) :
          Quaternion ℝ)) =
        (((S0 + S1 + S2 + S3 : ℝ)) : Quaternion ℝ) := by
    have hreal :
        (∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ m : Fin n, (cycleProd H' σ m).re) =
          S0 + S1 + S2 + S3 := by
      simp only [S0, S1, S2, S3]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [prod_cycleProd_re_eq_orbit_mul_other H' σ k, horbit_re σ, hother σ]
      ring
    rw [hsum_coe, hreal]
  have hRHS :
      (∑ σ : Equiv.Perm (Fin n),
        ((((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ m : Fin n, (cycleProd H σ m).re : ℝ) :
          Quaternion ℝ)) =
        ((S0 : ℝ) : Quaternion ℝ) := by
    have hreal :
        (∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ m : Fin n, (cycleProd H σ m).re) = S0 := by
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [prod_cycleProd_re_eq_orbit_mul_other H σ k]
    rw [hsum_coe, hreal]
  rw [hLHS, hRHS, hS2, hS1, hS3]
  simp

end Papers.arxiv_2203_02273

end
