module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Służalec, Marcin Łoś, Askold Vilkha,
   Maciej Paszyński, "Python library supporting Discrete Variational Formulations and training
   solutions with Collocation-based Robust Variational Physics Informed Neural Networks
   (DVF-CRVPINN)", arXiv:2604.15398 (v1), https://arxiv.org/abs/2604.15398v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15398.DiscreteStokesSpaces

/-!
# Range of the Discrete Divergence Operator and Explicit Right Inverse

This module characterizes the exact image of the discrete backward divergence operator
$\mathrm{div}_h = \nabla_- \cdot : V_h \to D_h$ on the $2\mathrm{D}$ uniform collocation
grid $\Omega_h$ and constructs an explicit linear right inverse $\mathrm{div}_h^\dagger :
P_h \to V_h$:

1. Every discrete divergence $\mathrm{div}_h \bm{u}_h$ ($\bm{u}_h \in V_h$) satisfies
   $(\mathrm{div}_h \bm{u}_h)|_{\Gamma_p} = 0$ and $(\mathrm{div}_h \bm{u}_h, 1)_h = 0$,
   so $\mathrm{range}(\mathrm{div}_h) \subseteq D_h^p$ (`divH_mem_PhSubmodule`).
2. Construction of an explicit linear right inverse $\mathrm{div}_h^\dagger : P_h \to V_h$
   (`divRightInv`) satisfying $\mathrm{div}_h(\mathrm{div}_h^\dagger p) = p$ for all
   $N \ge 1$ and $p \in P_h$ (`divH_divRightInv`), yielding
   $\mathrm{range}(\mathrm{div}_h) = D_h^p$ (`range_divH_eq_Ph`).

## Main declarations

* `Papers.arxiv_2604_15398.divH_mem_PhSubmodule`: inclusion
  $\mathrm{range}(\mathrm{div}_h) \subseteq D_h^p$.
* `Papers.arxiv_2604_15398.divRightInv`: explicit linear right inverse
  $\mathrm{div}_h^\dagger : P_h \to V_h$.
* `Papers.arxiv_2604_15398.divH_divRightInv`: exact right-inverse identity
  $\mathrm{div}_h(\mathrm{div}_h^\dagger p) = p$.
* `Papers.arxiv_2604_15398.range_divH_eq_Ph`: exact image characterization
  $\mathrm{range}(\mathrm{div}_h) = D_h^p$.

## Source correspondence

Corresponds to Section 3 (`paper.tex`, `arXiv:2604.15398v1`):
* `\label{lem:divh-image}`: `divH_mem_PhSubmodule`, `range_divH_eq_Ph`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators RealInnerProductSpace
open NumericalAnalysis

namespace Papers.arxiv_2604_15398

/-! ### 1. Inclusion $\mathrm{range}(\mathrm{div}_h) \subseteq D_h^p$ -/

/-- Every discrete divergence $\mathrm{div}_h \bm{u}_h$ ($\bm{u}_h \in V_h$) belongs to
$P_h = D_h^p$. -/
theorem divH_mem_PhSubmodule {N : ℕ} [NeZero N] (u : Vh N) :
    divH N u ∈ PhSubmodule N := by
  rw [mem_PhSubmodule_iff]
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [divH_apply, DiscreteL2Space.add_apply, diffXNeg_apply, diffYNeg_apply]
    rcases hp with hi0 | hj0 | ⟨hiN, hjN⟩
    · have hy1 : u.y.val (p.1, p.2) = 0 := u.y.mem _ (Or.inl hi0)
      have hx0 : (if h : 0 < p.1.1 then
          (u.x.val p - u.x.val (⟨p.1.1 - 1, by omega⟩, p.2)) / gridStep N else 0) = 0 := by
        simp [hi0]
      have hy0 : (if h : 0 < p.2.1 then
          (u.y.val p - u.y.val (p.1, ⟨p.2.1 - 1, by omega⟩)) / gridStep N else 0) = 0 := by
        split_ifs with h
        · have hy2 : u.y.val (p.1, ⟨p.2.1 - 1, by omega⟩) = 0 := u.y.mem _ (Or.inl hi0)
          simp [hy1, hy2]
        · rfl
      rw [hx0, hy0, add_zero]
    · have hx1 : u.x.val (p.1, p.2) = 0 := u.x.mem _ (Or.inr (Or.inr (Or.inl hj0)))
      have hx0 : (if h : 0 < p.1.1 then
          (u.x.val p - u.x.val (⟨p.1.1 - 1, by omega⟩, p.2)) / gridStep N else 0) = 0 := by
        split_ifs with h
        · have hx2 : u.x.val (⟨p.1.1 - 1, by omega⟩, p.2) = 0 :=
            u.x.mem _ (Or.inr (Or.inr (Or.inl hj0)))
          simp [hx1, hx2]
        · rfl
      have hy0 : (if h : 0 < p.2.1 then
          (u.y.val p - u.y.val (p.1, ⟨p.2.1 - 1, by omega⟩)) / gridStep N else 0) = 0 := by
        simp [hj0]
      rw [hx0, hy0, add_zero]
    · have hx1 : u.x.val (p.1, p.2) = 0 := u.x.mem _ (Or.inr (Or.inl hiN))
      have hy1 : u.y.val (p.1, p.2) = 0 := u.y.mem _ (Or.inr (Or.inr (Or.inr hjN)))
      have hx0 : (if h : 0 < p.1.1 then
          (u.x.val p - u.x.val (⟨p.1.1 - 1, by omega⟩, p.2)) / gridStep N else 0) = 0 := by
        split_ifs with h
        · have hx2 : u.x.val (⟨p.1.1 - 1, by omega⟩, p.2) = 0 :=
            u.x.mem _ (Or.inr (Or.inr (Or.inr hjN)))
          simp [hx1, hx2]
        · rfl
      have hy0 : (if h : 0 < p.2.1 then
          (u.y.val p - u.y.val (p.1, ⟨p.2.1 - 1, by omega⟩)) / gridStep N else 0) = 0 := by
        split_ifs with h
        · have hy2 : u.y.val (p.1, ⟨p.2.1 - 1, by omega⟩) = 0 :=
            u.y.mem _ (Or.inr (Or.inl hiN))
          simp [hy1, hy2]
        · rfl
      rw [hx0, hy0, add_zero]
  · rw [inner_divH_eq_neg_inner_gradScalarPos]
    have hx : diffXPos N (oneDh N) = 0 := by
      ext p
      simp only [diffXPos_apply, oneDh_apply, DiscreteL2Space.zero_apply]
      split_ifs <;> simp
    have hy : diffYPos N (oneDh N) = 0 := by
      ext p
      simp only [diffYPos_apply, oneDh_apply, DiscreteL2Space.zero_apply]
      split_ifs <;> simp
    simp [hx, hy]

/-- On the $2 \times 2$ grid ($N = 1$), every point of $\Omega_h$ lies in $\Gamma_p$, so
$P_h(1) = \{0\}$. -/
lemma Ph_eq_zero_of_N_eq_one (p : Ph 1) : p = 0 := by
  ext ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  refine p.mem.1 (⟨i, hi⟩, ⟨j, hj⟩) ?_
  rw [isPressureBoundaryPoint_iff]
  omega

/-! ### 2. Vertical Weight Profile and Cumulative Column Sums -/

/-- Parabolic vertical weight $\phi(j) = j(N - j)$ vanishing at $j = 0$ and $j = N$. -/
def vertProfile (N j : ℕ) : ℝ :=
  (j : ℝ) * ((N : ℝ) - (j : ℝ))

/-- Sum of `vertProfile N j` over $0 \le j \le N$. -/
def vertProfileSum (N : ℕ) : ℝ :=
  ∑ j : Fin (N + 1), vertProfile N j.1

lemma vertProfile_zero (N : ℕ) : vertProfile N 0 = 0 := by
  simp [vertProfile]

lemma vertProfile_self (N : ℕ) : vertProfile N N = 0 := by
  simp [vertProfile]

lemma vertProfile_nonneg {N j : ℕ} (hj : j ≤ N) : 0 ≤ vertProfile N j := by
  have hjR : (j : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hj
  exact mul_nonneg (Nat.cast_nonneg j) (sub_nonneg.mpr hjR)

lemma vertProfile_le_sq {N j : ℕ} (hj : j ≤ N) :
    vertProfile N j ≤ (N : ℝ) ^ 2 := by
  have hjR : (j : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hj
  have h1 : (N : ℝ) - (j : ℝ) ≤ (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
  calc vertProfile N j = (j : ℝ) * ((N : ℝ) - (j : ℝ)) := rfl
    _ ≤ (N : ℝ) * (N : ℝ) := mul_le_mul hjR h1 (sub_nonneg.mpr hjR) (Nat.cast_nonneg N)
    _ = (N : ℝ) ^ 2 := by ring

lemma vertProfile_diff_abs_le {N j : ℕ} (hj : j < N) :
    |vertProfile N (j + 1) - vertProfile N j| ≤ (N : ℝ) := by
  have hdiff : vertProfile N (j + 1) - vertProfile N j = (N : ℝ) - 2 * (j : ℝ) - 1 := by
    simp only [vertProfile, Nat.cast_add, Nat.cast_one]
    ring
  rw [hdiff, abs_le]
  have hj1 : (j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  constructor <;> linarith

private lemma sum_fin_val_ge (m : ℕ) :
    (m : ℝ) * ((m : ℝ) + 1) / 2 ≤ ∑ j : Fin (m + 1), (j.1 : ℝ) := by
  induction m with
  | zero => simp
  | succ k ihk =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
    linarith

lemma vertProfileSum_ge_cube_div_twelve {N : ℕ} (hN : 2 ≤ N) :
    (N : ℝ) ^ 3 / 12 ≤ vertProfileSum N := by
  induction N, hN using Nat.le_induction with
  | base =>
    have h2 : vertProfileSum 2 = 1 := by
      simp [vertProfileSum, Fin.sum_univ_three, vertProfile]
      norm_num
    rw [h2]
    norm_num
  | succ m hm ih =>
    have hrec : vertProfileSum (m + 1) = vertProfileSum m + ∑ j : Fin (m + 1), (j.1 : ℝ) := by
      rw [vertProfileSum, Fin.sum_univ_castSucc]
      simp only [Fin.val_last, vertProfile_self, add_zero, Fin.val_castSucc]
      rw [vertProfileSum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [vertProfile, Nat.cast_add, Nat.cast_one]
      ring
    have hlin := sum_fin_val_ge m
    have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hpoly : ((m : ℝ) + 1) ^ 3 / 12 ≤ (m : ℝ) ^ 3 / 12 + (m : ℝ) * ((m : ℝ) + 1) / 2 := by
      nlinarith
    have hcast : ((m + 1 : ℕ) : ℝ) ^ 3 / 12 = ((m : ℝ) + 1) ^ 3 / 12 := by push_cast; ring
    rw [hrec, hcast]
    linarith

lemma vertProfileSum_pos {N : ℕ} (hN : 2 ≤ N) : 0 < vertProfileSum N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h1 : 0 < (N : ℝ) ^ 3 / 12 := by positivity
  linarith [vertProfileSum_ge_cube_div_twelve hN]

/-- Column sum $S(i) = \sum_{j=0}^N f(i, j)$. -/
def colSum {N : ℕ} (f : Dh N) (i : Fin (N + 1)) : ℝ :=
  ∑ j : Fin (N + 1), f (i, j)

/-- Cumulative column sum $C(k) = \sum_{1 \le i \le k} S(i)$ for $1 \le k \le N$, $C(0) = 0$. -/
def cumColSum {N : ℕ} (f : Dh N) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.filter (fun idx : Fin (N + 1) ↦ 1 ≤ idx.1 ∧ idx.1 ≤ k) Finset.univ,
    colSum f i

lemma cumColSum_zero {N : ℕ} (f : Dh N) : cumColSum f 0 = 0 := by
  have hfilt : Finset.filter (fun idx : Fin (N + 1) ↦ 1 ≤ idx.1 ∧ idx.1 ≤ 0) Finset.univ = ∅ := by
    ext idx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    omega
  rw [cumColSum, hfilt, Finset.sum_empty]

lemma cumColSum_succ {N : ℕ} (f : Dh N) {k : ℕ} (hk : k + 1 ≤ N) :
    cumColSum f (k + 1) = cumColSum f k + colSum f ⟨k + 1, by omega⟩ := by
  simp only [cumColSum]
  have hsplit :
      Finset.filter (fun idx : Fin (N + 1) ↦ 1 ≤ idx.1 ∧ idx.1 ≤ k + 1) Finset.univ =
        insert ⟨k + 1, by omega⟩
          (Finset.filter (fun idx : Fin (N + 1) ↦ 1 ≤ idx.1 ∧ idx.1 ≤ k) Finset.univ) := by
    ext idx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hsplit, Finset.sum_insert]
  · ring
  · simp

lemma cumColSum_pred_eq_neg_last {N : ℕ} [NeZero N] (hN : 2 ≤ N) (p : Ph N) :
    cumColSum p.val (N - 1) = -colSum p.val (Fin.last N) := by
  have htot : ∑ i : Fin (N + 1), colSum p.val i = 0 := by
    have h0 := p.mem.2
    rw [DiscreteL2Space.inner_eq_sum, Fintype.sum_prod_type] at h0
    have hh2 : (gridStep N) ^ 2 ≠ 0 := (gridStep_sq_pos N).ne'
    have hsum0 : ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), p.val (i, j) * oneDh N (i, j) = 0 :=
      (mul_eq_zero.mp h0).resolve_left hh2
    simpa [colSum] using hsum0
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc] at htot
  have hcol0 : colSum p.val 0 = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ p.mem.1 (0, j) (Or.inl rfl)
  rw [hcol0, zero_add] at htot
  have hfin : ∑ i : Fin m, colSum p.val i.castSucc.succ = cumColSum p.val m := by
    simp only [cumColSum]
    refine Finset.sum_bij
      (fun (i : Fin m) _ ↦ (i.castSucc.succ : Fin (m + 1 + 1))) ?_ ?_ ?_ ?_
    · intro i _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc, Fin.val_succ]
      omega
    · intro i₁ _ i₂ _ h
      have h' := congrArg Fin.val h
      simp only [Fin.val_castSucc, Fin.val_succ] at h'
      exact Fin.ext (by omega)
    · intro idx hidx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
      refine ⟨⟨idx.1 - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      ext
      simp only [Fin.val_castSucc, Fin.val_succ]
      omega
    · intro _ _
      rfl
  simp only [Nat.add_sub_cancel] at hfin ⊢
  simp only [Fin.succ_last] at htot
  rw [hfin] at htot
  linarith

/-! ### 3. Constructive Linear Right Inverse $\mathrm{div}_h^\dagger : P_h \to V_h$ -/

/-- Explicit horizontal velocity field $u_x(p)$ for the constructive divergence right inverse
when $N \ge 2$. -/
def rightInvUxVal (N : ℕ) (f : Dh N) (pt : GridPoint N) : ℝ :=
  if pt.1.1 = 0 ∨ pt.1.1 = N ∨ pt.2.1 = 0 ∨ pt.2.1 = N then 0
  else if pt.1.1 = N - 1 then -gridStep N * f (Fin.last N, pt.2)
  else gridStep N * (vertProfile N pt.2.1 / vertProfileSum N) * cumColSum f pt.1.1

lemma rightInvUxVal_eq_zero_of_bd {N : ℕ} (f : Dh N) {pt : GridPoint N}
    (hb : isBoundaryPoint pt) : rightInvUxVal N f pt = 0 := by
  simp only [rightInvUxVal, isBoundaryPoint_iff] at hb ⊢
  simp only [hb, ↓reduceIte]

lemma rightInvUxVal_eq_last_of_ph {N : ℕ} [NeZero N] (hN : 2 ≤ N) (p : Ph N)
    {i j : Fin (N + 1)} (hi : i.1 = N - 1) :
    rightInvUxVal N p.val (i, j) = -gridStep N * p.val (Fin.last N, j) := by
  by_cases hj : j.1 = 0 ∨ j.1 = N
  · have hp0 : p.val (Fin.last N, j) = 0 := by
      rcases hj with hj0 | hjN
      · exact p.mem.1 (Fin.last N, j) (Or.inr (Or.inl hj0))
      · exact p.mem.1 (Fin.last N, j) (Or.inr (Or.inr ⟨rfl, hjN⟩))
    have hb : isBoundaryPoint (i, j) := by
      rw [isBoundaryPoint_iff]
      dsimp only
      omega
    rw [rightInvUxVal_eq_zero_of_bd p.val hb, hp0, mul_zero]
  · have hb : ¬(N - 1 = 0 ∨ N - 1 = N ∨ j.1 = 0 ∨ j.1 = N) := by omega
    simp only [rightInvUxVal, hi, hb, ↓reduceIte]

lemma rightInvUxVal_eq_bulk {N : ℕ} (f : Dh N)
    {i j : Fin (N + 1)} (hi : i.1 < N - 1) :
    rightInvUxVal N f (i, j) =
      gridStep N * (vertProfile N j.1 / vertProfileSum N) * cumColSum f i.1 := by
  by_cases hi0 : i.1 = 0
  · simp [rightInvUxVal, hi0, cumColSum_zero]
  · by_cases hj : j.1 = 0 ∨ j.1 = N
    · rcases hj with hj0 | hjN
      · simp [rightInvUxVal, hj0, vertProfile_zero]
      · simp [rightInvUxVal, hjN, vertProfile_self]
    · have hb : ¬(i.1 = 0 ∨ i.1 = N ∨ j.1 = 0 ∨ j.1 = N) := by omega
      have hne : i.1 ≠ N - 1 := by omega
      simp only [rightInvUxVal, hb, hne, ↓reduceIte]

lemma rightInvUxVal_mem_D0h (N : ℕ) (f : Dh N) :
    (⟨rightInvUxVal N f⟩ : Dh N) ∈ D0hSubmodule N :=
  fun _ hp ↦ rightInvUxVal_eq_zero_of_bd f hp

lemma rightInvUxVal_col_sum {N : ℕ} [NeZero N] (hN : 2 ≤ N) (p : Ph N)
    {k : ℕ} (hk : k ≤ N - 1) :
    ∑ j : Fin (N + 1), rightInvUxVal N p.val (⟨k, by omega⟩, j) =
      gridStep N * cumColSum p.val k := by
  by_cases hklast : k = N - 1
  · subst hklast
    rw [cumColSum_pred_eq_neg_last hN p]
    have hterm : ∀ j : Fin (N + 1),
        rightInvUxVal N p.val (⟨N - 1, by omega⟩, j) =
          -gridStep N * p.val (Fin.last N, j) := fun j ↦
      rightInvUxVal_eq_last_of_ph hN p rfl
    simp_rw [hterm, colSum, ← Finset.mul_sum]
    ring
  · have hPhi : vertProfileSum N ≠ 0 := (vertProfileSum_pos hN).ne'
    have hklt : k < N - 1 := by omega
    have hterm : ∀ j : Fin (N + 1),
        rightInvUxVal N p.val (⟨k, by omega⟩, j) =
          gridStep N * (vertProfile N j.1 / vertProfileSum N) * cumColSum p.val k := fun j ↦
      rightInvUxVal_eq_bulk p.val hklt
    simp_rw [hterm]
    calc ∑ j : Fin (N + 1),
          gridStep N * (vertProfile N j.1 / vertProfileSum N) * cumColSum p.val k
        = ∑ j : Fin (N + 1),
            (gridStep N * cumColSum p.val k / vertProfileSum N) * vertProfile N j.1 :=
          Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (gridStep N * cumColSum p.val k / vertProfileSum N) * vertProfileSum N := by
          rw [← Finset.mul_sum, vertProfileSum]
      _ = gridStep N * cumColSum p.val k := div_mul_cancel₀ _ hPhi

/-- Explicit vertical velocity field $u_y(p)$ for the constructive divergence right inverse
when $N \ge 2$. -/
def rightInvUyVal (N : ℕ) (f : Dh N) (pt : GridPoint N) : ℝ :=
  if pt.1.1 = 0 ∨ pt.1.1 = N ∨ pt.2.1 = 0 ∨ pt.2.1 = N then 0
  else gridStep N *
    ∑ m ∈ Finset.filter (fun idx : Fin (N + 1) ↦ 1 ≤ idx.1 ∧ idx.1 ≤ pt.2.1) Finset.univ,
      (f (pt.1, m) - diffXNeg N ⟨rightInvUxVal N f⟩ (pt.1, m))

lemma rightInvUyVal_eq_zero_of_bd {N : ℕ} (f : Dh N) {pt : GridPoint N}
    (hb : isBoundaryPoint pt) : rightInvUyVal N f pt = 0 := by
  simp only [rightInvUyVal, isBoundaryPoint_iff] at hb ⊢
  simp only [hb, ↓reduceIte]

lemma rightInvUyVal_eq_sum {N : ℕ} (f : Dh N)
    {i j : Fin (N + 1)} (hi0 : i.1 ≠ 0) (hiN : i.1 ≠ N) (hjN : j.1 ≠ N) :
    rightInvUyVal N f (i, j) = gridStep N *
      ∑ m ∈ Finset.filter (fun idx : Fin (N + 1) ↦ 1 ≤ idx.1 ∧ idx.1 ≤ j.1) Finset.univ,
        (f (i, m) - diffXNeg N ⟨rightInvUxVal N f⟩ (i, m)) := by
  by_cases hj0 : j.1 = 0
  · have hb : i.1 = 0 ∨ i.1 = N ∨ j.1 = 0 ∨ j.1 = N := Or.inr (Or.inr (Or.inl hj0))
    have hfilt :
        Finset.filter (fun idx : Fin (N + 1) ↦ 1 ≤ idx.1 ∧ idx.1 ≤ j.1) Finset.univ = ∅ := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      omega
    simp only [rightInvUyVal, hb, ↓reduceIte, hfilt, Finset.sum_empty, mul_zero]
  · have hb : ¬(i.1 = 0 ∨ i.1 = N ∨ j.1 = 0 ∨ j.1 = N) := by omega
    simp only [rightInvUyVal, hb, ↓reduceIte]

lemma rightInvUyVal_mem_D0h (N : ℕ) (f : Dh N) :
    (⟨rightInvUyVal N f⟩ : Dh N) ∈ D0hSubmodule N :=
  fun _ hp ↦ rightInvUyVal_eq_zero_of_bd f hp

/-- Constructive linear right inverse $\mathrm{div}_h^\dagger : P_h \to V_h$ of
$\mathrm{div}_h$. -/
def divRightInv (N : ℕ) [NeZero N] : Ph N →ₗ[ℝ] Vh N where
  toFun p :=
    if 2 ≤ N then
      ⟨⟨⟨rightInvUxVal N p.val⟩, rightInvUxVal_mem_D0h N p.val⟩,
       ⟨⟨rightInvUyVal N p.val⟩, rightInvUyVal_mem_D0h N p.val⟩⟩
    else 0
  map_add' p q := by
    split_ifs with hN
    · ext1
      · ext pt
        simp only [Vh.add_x, D0h.val_add, DiscreteL2Space.add_apply, DiscreteL2Space.mk_apply,
          rightInvUxVal, Ph.val_add, cumColSum, colSum]
        split_ifs
        · ring
        · ring
        · simp [Finset.sum_add_distrib]
          ring
      · ext pt
        have hux_add : (⟨rightInvUxVal N (p.val + q.val)⟩ : Dh N) =
            (⟨rightInvUxVal N p.val⟩ : Dh N) + (⟨rightInvUxVal N q.val⟩ : Dh N) := by
          ext pt'
          simp only [DiscreteL2Space.add_apply, DiscreteL2Space.mk_apply,
            rightInvUxVal, cumColSum, colSum]
          split_ifs
          · ring
          · ring
          · simp [Finset.sum_add_distrib]
            ring
        simp only [Vh.add_y, D0h.val_add, DiscreteL2Space.add_apply, DiscreteL2Space.mk_apply,
          rightInvUyVal, Ph.val_add, hux_add, map_add]
        split_ifs
        · ring
        · calc gridStep N *
                ∑ m ∈ Finset.filter
                    (fun idx : Fin (N + 1) ↦ 1 ≤ idx.1 ∧ idx.1 ≤ pt.2.1) Finset.univ,
                  (p.val (pt.1, m) + q.val (pt.1, m) -
                    (diffXNeg N ⟨rightInvUxVal N p.val⟩ (pt.1, m) +
                      diffXNeg N ⟨rightInvUxVal N q.val⟩ (pt.1, m)))
              = gridStep N *
                  ∑ m ∈ Finset.filter
                      (fun idx : Fin (N + 1) ↦ 1 ≤ idx.1 ∧ idx.1 ≤ pt.2.1) Finset.univ,
                    ((p.val (pt.1, m) - diffXNeg N ⟨rightInvUxVal N p.val⟩ (pt.1, m)) +
                      (q.val (pt.1, m) - diffXNeg N ⟨rightInvUxVal N q.val⟩ (pt.1, m))) := by
                congr 1
                refine Finset.sum_congr rfl fun m _ ↦ by ring
            _ = _ := by rw [Finset.sum_add_distrib, mul_add]
    · simp
  map_smul' r p := by
    split_ifs with hN
    · ext1
      · ext pt
        simp only [Vh.smul_x, D0h.val_smul, DiscreteL2Space.smul_apply, DiscreteL2Space.mk_apply,
          rightInvUxVal, Ph.val_smul, cumColSum, colSum, RingHom.id_apply]
        split_ifs
        · ring
        · ring
        · simp [← Finset.mul_sum]
          ring
      · have hux_smul : (⟨rightInvUxVal N (r • p.val)⟩ : Dh N) =
            r • (⟨rightInvUxVal N p.val⟩ : Dh N) := by
          ext pt'
          simp only [DiscreteL2Space.smul_apply, DiscreteL2Space.mk_apply,
            rightInvUxVal, cumColSum, colSum]
          split_ifs
          · ring
          · ring
          · simp [← Finset.mul_sum]
            ring
        ext pt
        simp only [Vh.smul_y, D0h.val_smul, DiscreteL2Space.smul_apply, DiscreteL2Space.mk_apply,
          rightInvUyVal, Ph.val_smul, hux_smul, map_smul, RingHom.id_apply]
        split_ifs
        · ring
        · calc gridStep N *
                ∑ m ∈ Finset.filter
                    (fun idx : Fin (N + 1) ↦ 1 ≤ idx.1 ∧ idx.1 ≤ pt.2.1) Finset.univ,
                  (r * p.val (pt.1, m) -
                    r * diffXNeg N ⟨rightInvUxVal N p.val⟩ (pt.1, m))
              = gridStep N *
                  ∑ m ∈ Finset.filter
                      (fun idx : Fin (N + 1) ↦ 1 ≤ idx.1 ∧ idx.1 ≤ pt.2.1) Finset.univ,
                    r * (p.val (pt.1, m) -
                      diffXNeg N ⟨rightInvUxVal N p.val⟩ (pt.1, m)) := by
                congr 1
                refine Finset.sum_congr rfl fun m _ ↦ by ring
            _ = _ := by rw [← Finset.mul_sum]; ring
    · simp

lemma divRightInv_x_val {N : ℕ} [NeZero N] (hN : 2 ≤ N) (p : Ph N) :
    (divRightInv N p).x.val = ⟨rightInvUxVal N p.val⟩ := by
  simp only [divRightInv, LinearMap.coe_mk, AddHom.coe_mk, hN, ↓reduceIte]

lemma divRightInv_y_val {N : ℕ} [NeZero N] (hN : 2 ≤ N) (p : Ph N) :
    (divRightInv N p).y.val = ⟨rightInvUyVal N p.val⟩ := by
  simp only [divRightInv, LinearMap.coe_mk, AddHom.coe_mk, hN, ↓reduceIte]

private lemma sum_interior_diffXNeg_rightInvUx {N : ℕ} [NeZero N] (hN : 2 ≤ N) (p : Ph N)
    {i : Fin (N + 1)} (hi0 : i.1 ≠ 0) (hiN : i.1 ≠ N) :
    ∑ m ∈ Finset.filter (fun idx : Fin (N + 1) ↦ 1 ≤ idx.1 ∧ idx.1 ≤ N - 1) Finset.univ,
      diffXNeg N ⟨rightInvUxVal N p.val⟩ (i, m) = colSum p.val i := by
  have hh : gridStep N ≠ 0 := gridStep_ne_zero N
  have hi_pos : 0 < i.1 := by omega
  have hfull :
      ∑ m ∈ Finset.filter (fun idx : Fin (N + 1) ↦ 1 ≤ idx.1 ∧ idx.1 ≤ N - 1) Finset.univ,
        diffXNeg N ⟨rightInvUxVal N p.val⟩ (i, m) =
      ∑ m : Fin (N + 1), diffXNeg N ⟨rightInvUxVal N p.val⟩ (i, m) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun m _ hm ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hm
    have hm_bd : m.1 = 0 ∨ m.1 = N := by omega
    simp only [diffXNeg_apply, DiscreteL2Space.mk_apply, dite_eq_left_of_eq_true (eq_true hi_pos)]
    rw [rightInvUxVal_eq_zero_of_bd p.val (Or.inr (Or.inr hm_bd)),
      rightInvUxVal_eq_zero_of_bd p.val (Or.inr (Or.inr hm_bd)), sub_self, zero_div]
  rw [hfull]
  have hdiff_sum :
      ∑ m : Fin (N + 1), diffXNeg N ⟨rightInvUxVal N p.val⟩ (i, m) =
        ((∑ m : Fin (N + 1), rightInvUxVal N p.val (⟨i.1, i.2⟩, m)) -
          ∑ m : Fin (N + 1), rightInvUxVal N p.val (⟨i.1 - 1, by omega⟩, m)) /
            gridStep N := by
    simp only [diffXNeg_apply, DiscreteL2Space.mk_apply,
      dite_eq_left_of_eq_true (eq_true hi_pos), ← Finset.sum_div, Finset.sum_sub_distrib]
  rw [hdiff_sum, rightInvUxVal_col_sum hN p (by omega), rightInvUxVal_col_sum hN p (by omega)]
  have hi_eq : (⟨(i.1 - 1) + 1, by omega⟩ : Fin (N + 1)) = i := Fin.ext (by dsimp only; omega)
  have hi_val : (i.1 - 1) + 1 = i.1 := by omega
  have hcum := cumColSum_succ p.val (k := i.1 - 1) (by omega)
  rw [hi_eq, hi_val] at hcum
  rw [hcum]
  field_simp [hh]
  ring

private lemma sum_interior_p_eq_colSum_sub {N : ℕ} [NeZero N] (p : Ph N)
    {i j : Fin (N + 1)} (hj0 : j.1 ≠ 0) (hjN : j.1 = N) :
    ∑ m ∈ Finset.filter (fun idx : Fin (N + 1) ↦ 1 ≤ idx.1 ∧ idx.1 ≤ N - 1) Finset.univ,
      p.val (i, m) = colSum p.val i - p.val (i, j) := by
  have hsplit : (Finset.univ : Finset (Fin (N + 1))) =
      insert 0 (insert j
        (Finset.filter (fun idx : Fin (N + 1) ↦ 1 ≤ idx.1 ∧ idx.1 ≤ N - 1) Finset.univ)) := by
    ext m
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and]
    refine ⟨fun _ ↦ ?_, fun _ ↦ trivial⟩
    rcases Nat.eq_zero_or_pos m.1 with hm0 | hmpos
    · exact Or.inl (Fin.ext hm0)
    · by_cases hmN : m.1 = N
      · exact Or.inr (Or.inl (Fin.ext (hmN.trans hjN.symm)))
      · have hm := m.2
        exact Or.inr (Or.inr ⟨hmpos, by omega⟩)
  have hp0 : p.val (i, 0) = 0 := p.mem.1 (i, 0) (Or.inr (Or.inl rfl))
  have h0_not_mem : (0 : Fin (N + 1)) ∉ insert j
      (Finset.filter (fun idx : Fin (N + 1) ↦ 1 ≤ idx.1 ∧ idx.1 ≤ N - 1) Finset.univ) := by
    intro hmem
    have h0 : ((0 : Fin (N + 1)) : ℕ) = 0 := rfl
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.ext_iff] at hmem
    omega
  have hj_not_mem : j ∉
      Finset.filter (fun idx : Fin (N + 1) ↦ 1 ≤ idx.1 ∧ idx.1 ≤ N - 1) Finset.univ := by
    intro hmem
    have hNpos := NeZero.pos N
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hjN] at hmem
    omega
  have hsum : colSum p.val i = p.val (i, 0) + (p.val (i, j) +
      ∑ m ∈ Finset.filter (fun idx : Fin (N + 1) ↦ 1 ≤ idx.1 ∧ idx.1 ≤ N - 1)
        Finset.univ, p.val (i, m)) := by
    dsimp [colSum]
    conv_lhs => rw [hsplit]
    rw [Finset.sum_insert h0_not_mem, Finset.sum_insert hj_not_mem]
  linarith

/-- Exact right-inverse identity $\mathrm{div}_h(\mathrm{div}_h^\dagger p) = p$ for all
$N \ge 1$ and all $p \in P_h$. -/
theorem divH_divRightInv {N : ℕ} [NeZero N] (p : Ph N) :
    divH N (divRightInv N p) = p.val := by
  by_cases hN : 2 ≤ N
  · have hh : gridStep N ≠ 0 := gridStep_ne_zero N
    ext ⟨i, j⟩
    rw [divH_apply, DiscreteL2Space.add_apply, divRightInv_x_val hN p, divRightInv_y_val hN p,
      diffXNeg_apply, diffYNeg_apply]
    dsimp only
    simp only [DiscreteL2Space.mk_apply]
    by_cases hi0 : i.1 = 0
    · rw [p.mem.1 (i, j) (Or.inl hi0)]
      have hy0 : rightInvUyVal N p.val (i, j) = 0 :=
        rightInvUyVal_eq_zero_of_bd p.val (Or.inl hi0)
      have hy1 : ∀ h : 0 < j.1, rightInvUyVal N p.val (i, ⟨j.1 - 1, by omega⟩) = 0 := fun _ ↦
        rightInvUyVal_eq_zero_of_bd p.val (Or.inl hi0)
      simp only [hi0, lt_self_iff_false, ↓reduceDIte, hy0]
      split_ifs with hj
      · rw [hy1 hj]
        ring
      · ring
    · by_cases hj0 : j.1 = 0
      · rw [p.mem.1 (i, j) (Or.inr (Or.inl hj0))]
        have hx0 : rightInvUxVal N p.val (i, j) = 0 :=
          rightInvUxVal_eq_zero_of_bd p.val (Or.inr (Or.inr (Or.inl hj0)))
        have hx1 : ∀ h : 0 < i.1, rightInvUxVal N p.val (⟨i.1 - 1, by omega⟩, j) = 0 := fun _ ↦
          rightInvUxVal_eq_zero_of_bd p.val (Or.inr (Or.inr (Or.inl hj0)))
        simp only [hj0, lt_self_iff_false, ↓reduceDIte, hx0]
        split_ifs with hi
        · rw [hx1 hi]
          ring
        · ring
      · by_cases hiN : i.1 = N
        · by_cases hjN : j.1 = N
          · rw [p.mem.1 (i, j) (Or.inr (Or.inr ⟨hiN, hjN⟩))]
            have hx0 := rightInvUxVal_eq_zero_of_bd p.val
              (Or.inr (Or.inl hiN) : isBoundaryPoint (i, j))
            have hy0 := rightInvUyVal_eq_zero_of_bd p.val
              (Or.inr (Or.inl hiN) : isBoundaryPoint (i, j))
            rw [hx0, hy0]
            split_ifs with hi hj
            · rw [rightInvUxVal_eq_zero_of_bd p.val
                  (Or.inr (Or.inr (Or.inr hjN)) : isBoundaryPoint (⟨i.1 - 1, by omega⟩, j)),
                rightInvUyVal_eq_zero_of_bd p.val
                  (Or.inr (Or.inl hiN) : isBoundaryPoint (i, ⟨j.1 - 1, by omega⟩))]
              ring
            · rw [rightInvUxVal_eq_zero_of_bd p.val
                  (Or.inr (Or.inr (Or.inr hjN)) : isBoundaryPoint (⟨i.1 - 1, by omega⟩, j))]
              ring
            · rw [rightInvUyVal_eq_zero_of_bd p.val
                  (Or.inr (Or.inl hiN) : isBoundaryPoint (i, ⟨j.1 - 1, by omega⟩))]
              ring
            · ring
          · have hi_pos : 0 < i.1 := by omega
            have hj_pos : 0 < j.1 := by omega
            rw [dite_eq_left_of_eq_true (eq_true hi_pos), dite_eq_left_of_eq_true (eq_true hj_pos),
              rightInvUxVal_eq_zero_of_bd p.val (Or.inr (Or.inl hiN) : isBoundaryPoint (i, j)),
              rightInvUxVal_eq_last_of_ph hN p (by dsimp only; omega),
              rightInvUyVal_eq_zero_of_bd p.val (Or.inr (Or.inl hiN) : isBoundaryPoint (i, j)),
              rightInvUyVal_eq_zero_of_bd p.val
                (Or.inr (Or.inl hiN) : isBoundaryPoint (i, ⟨j.1 - 1, by omega⟩))]
            have hi_last : i = Fin.last N := Fin.ext hiN
            rw [hi_last]
            field_simp [hh]
            ring
        · have hi_pos : 0 < i.1 := by omega
          have hj_pos : 0 < j.1 := by omega
          rw [dite_eq_left_of_eq_true (eq_true hi_pos), dite_eq_left_of_eq_true (eq_true hj_pos)]
          by_cases hjN : j.1 = N
          · rw [rightInvUxVal_eq_zero_of_bd p.val
                  (Or.inr (Or.inr (Or.inr hjN)) : isBoundaryPoint (i, j)),
              rightInvUxVal_eq_zero_of_bd p.val
                (Or.inr (Or.inr (Or.inr hjN)) : isBoundaryPoint (⟨i.1 - 1, by omega⟩, j)),
              rightInvUyVal_eq_zero_of_bd p.val
                (Or.inr (Or.inr (Or.inr hjN)) : isBoundaryPoint (i, j)),
              rightInvUyVal_eq_sum p.val hi0 hiN (by dsimp only; omega)]
            have hj1 : j.1 - 1 = N - 1 := by omega
            simp only [hj1, Finset.sum_sub_distrib, sum_interior_diffXNeg_rightInvUx hN p hi0 hiN,
              sum_interior_p_eq_colSum_sub p hj0 hjN]
            field_simp [hh]
            ring
          · rw [rightInvUyVal_eq_sum p.val hi0 hiN hjN,
              rightInvUyVal_eq_sum p.val hi0 hiN (by dsimp only; omega)]
            have hfilt_insert :
                Finset.filter (fun idx : Fin (N + 1) ↦ 1 ≤ idx.1 ∧ idx.1 ≤ j.1) Finset.univ =
                  insert j
                    (Finset.filter (fun idx : Fin (N + 1) ↦ 1 ≤ idx.1 ∧ idx.1 ≤ j.1 - 1)
                      Finset.univ) := by
              ext m
              have hm := m.2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.ext_iff]
              omega
            have hj_not_mem : j ∉
                Finset.filter
                  (fun idx : Fin (N + 1) ↦ 1 ≤ idx.1 ∧ idx.1 ≤ j.1 - 1) Finset.univ := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              omega
            rw [hfilt_insert, Finset.sum_insert hj_not_mem]
            have hux_curr : diffXNeg N ⟨rightInvUxVal N p.val⟩ (i, j) =
                (rightInvUxVal N p.val (i, j) -
                  rightInvUxVal N p.val (⟨i.1 - 1, by omega⟩, j)) / gridStep N := by
              simp only [diffXNeg_apply, DiscreteL2Space.mk_apply,
                dite_eq_left_of_eq_true (eq_true hi_pos)]
            rw [hux_curr]
            field_simp [hh]
            ring
  · have hN1 : N = 1 := by
      have hne : N ≠ 0 := NeZero.ne N
      omega
    subst hN1
    rw [Ph_eq_zero_of_N_eq_one p]
    simp

/-- Exact image characterization of $\mathrm{div}_h : V_h \to D_h$ (`lem:divh-image`):
$\mathrm{range}(\mathrm{div}_h) = D_h^p$. -/
theorem range_divH_eq_Ph (N : ℕ) [NeZero N] :
    LinearMap.range (divH N) = PhSubmodule N := by
  ext f
  simp only [LinearMap.mem_range]
  constructor
  · rintro ⟨u, rfl⟩
    exact divH_mem_PhSubmodule u
  · intro hf
    exact ⟨divRightInv N ⟨f, hf⟩, divH_divRightInv ⟨f, hf⟩⟩

end Papers.arxiv_2604_15398
