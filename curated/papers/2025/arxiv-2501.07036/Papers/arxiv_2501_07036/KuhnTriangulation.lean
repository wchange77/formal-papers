module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Fraigniaud, Minh Hang Nguyen, Ami
   Paz, "A Simple Lower Bound for Set Agreement in Dynamic Networks", arXiv:2501.07036,
   https://arxiv.org/abs/2501.07036. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.Sperner.Kuhn
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Papers.arxiv_2501_07036.Sperner
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kuhn's Triangulation of the Monotone `k`-Simplex `Δ`

This module formalizes Section 3.1 (`main.tex:392-412`) of Fraigniaud, Nguyen, and Paz
(`arXiv:2501.07036`): the `k`-simplex `Δ = conv{v₀, ..., v_k} ⊆ ℝ^k` with
`v_j = (n, ..., n, 0, ..., 0)` (`j` coordinates equal to `n`), its lattice vertices
`V(T) = {x ∈ ℕ^k | n ≥ x₁ ≥ ... ≥ x_k ≥ 0}`, the primitive simplices of Kuhn's triangulation
(represented via `Cslib.Sperner.KuhnSimplex`), and the proof that Kuhn's triangulation `T` is a
genuine `SimplicialSubdivision` of `Δ`.

## Main definitions

* `Papers.arxiv_2501_07036.simplexVertex`: the vertices `v₀, ..., v_k` of `Δ` (`main.tex:394`).
* `Papers.arxiv_2501_07036.toRealVec`: canonical embedding `ℕ^k → ℝ^k`.
* `Papers.arxiv_2501_07036.IsKuhnVertex`: characterization `n ≥ x₁ ≥ ... ≥ x_k ≥ 0` of `V(T)`
  (`main.tex:402`).
* `Papers.arxiv_2501_07036.kuhnAscVertex` and `kuhnStepPerm`: ascending vertex order
  `y₀, y₁, ..., y_k` (`y_i = y_{i-1} + e_{π(i)}`) on a `Cslib.Sperner.KuhnSimplex k`
  (`main.tex:406-409`).
* `Papers.arxiv_2501_07036.IsPrimitiveInDelta` and `kuhnSimplicesInDelta`: primitive simplices
  fully contained in `Δ` (`main.tex:410`).
* `Papers.arxiv_2501_07036.kuhnSubdivision`: Kuhn's triangulation `T` as a
  `SimplicialSubdivision (simplexVertex n k)`.

## Main results

* `Papers.arxiv_2501_07036.affineIndependent_simplexVertex`: `v₀, ..., v_k` are affinely
  independent for `1 ≤ n`.
* `Papers.arxiv_2501_07036.mem_convexHull_simplexVertex_iff`: `x ∈ Δ ↔ 0 ≤ x_k ≤ ... ≤ x₁ ≤ n`
  for `1 ≤ n`.
* `Papers.arxiv_2501_07036.mem_kuhnSubdivision_vertices_iff`: the vertices of `kuhnSubdivision`
  are precisely the lattice points satisfying `IsKuhnVertex n k`.
-/

public section

namespace Papers.arxiv_2501_07036

open Set

/-- The `j`-th vertex `v_j = (n, ..., n, 0, ..., 0)` of the simplex `Δ ⊆ ℝ^k` (`main.tex:394, 571`),
with the first `j` coordinates equal to `n` and the remaining `k - j` coordinates equal to `0`. -/
def simplexVertex (n k : ℕ) (j : Fin (k + 1)) : Fin k → ℝ :=
  fun i ↦ if i.val < j.val then (n : ℝ) else 0

/-- Coordinate formula for `simplexVertex`. -/
theorem simplexVertex_apply (n k : ℕ) (j : Fin (k + 1)) (i : Fin k) :
    simplexVertex n k j i = if i.val < j.val then (n : ℝ) else 0 := by
  rfl

/-- Canonical coercion from lattice points `Fin k → ℕ` into `Fin k → ℝ`. -/
def toRealVec {k : ℕ} (x : Fin k → ℕ) : Fin k → ℝ :=
  fun i ↦ (x i : ℝ)

/-- Coordinate evaluation of `toRealVec`. -/
theorem toRealVec_apply {k : ℕ} (x : Fin k → ℕ) (i : Fin k) :
    toRealVec x i = (x i : ℝ) := by
  rfl

/-- `toRealVec` is injective. -/
theorem toRealVec_injective {k : ℕ} : Function.Injective (toRealVec (k := k)) := by
  intro x y h
  funext i
  exact Nat.cast_injective (congrFun h i)

/-- A lattice point `x ∈ ℕ^k` lies in `V(T)` iff `n ≥ x_0 ≥ x_1 ≥ ... ≥ x_{k-1} ≥ 0`
(`main.tex:400-403`). -/
def IsKuhnVertex (n k : ℕ) (x : Fin k → ℕ) : Prop :=
  (∀ i : Fin k, x i ≤ n) ∧ Antitone x

/-- Characterization of `IsKuhnVertex`. -/
theorem isKuhnVertex_iff {n k : ℕ} {x : Fin k → ℕ} :
    IsKuhnVertex n k x ↔ (∀ i : Fin k, x i ≤ n) ∧ Antitone x :=
  Iff.rfl

/-- For `1 ≤ n`, the `k + 1` vertices `v₀, ..., v_k` of `Δ` are affinely independent. -/
theorem affineIndependent_simplexVertex {n k : ℕ} (hn : 1 ≤ n) :
    AffineIndependent ℝ (simplexVertex n k) := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw_sum hw_wvs i
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcoord : ∀ p : Fin k, ∑ j : Fin (k + 1), (if p.val < j.val then w j else 0) = 0 := by
    intro p
    have hv : ∑ j : Fin (k + 1), w j • simplexVertex n k j = 0 := by
      have h := Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero Finset.univ
        w (simplexVertex n k) hw_sum (0 : Fin k → ℝ)
      rw [Finset.weightedVSubOfPoint_apply] at h
      simpa [vsub_eq_sub, sub_zero] using h.symm.trans hw_wvs
    have hp := congrFun hv p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, simplexVertex] at hp
    have hfactor : (∑ j : Fin (k + 1), w j * if p.val < j.val then (n : ℝ) else 0) =
        (n : ℝ) * ∑ j : Fin (k + 1), if p.val < j.val then w j else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    rw [hfactor] at hp
    exact (mul_eq_zero.mp hp).resolve_left hn_pos.ne'
  -- Tail sums `T m = ∑ j, if m ≤ j then w j else 0` vanish for every `m : ℕ` with `m ≤ k`.
  have htail : ∀ m : ℕ, m ≤ k → ∑ j : Fin (k + 1), (if m ≤ j.val then w j else 0) = 0 := by
    intro m hm
    cases m with
    | zero =>
      simpa using hw_sum
    | succ m' =>
      have hm' : m' < k := by omega
      have h := hcoord ⟨m', hm'⟩
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h
      have : (m' + 1 ≤ j.val) ↔ (m' < j.val) := by omega
      simp [this]
  have hsucc_tail : ∀ j : Fin (k + 1),
      w j = (∑ l : Fin (k + 1), if j.val ≤ l.val then w l else 0) -
        (∑ l : Fin (k + 1), if j.val + 1 ≤ l.val then w l else 0) := by
    intro j
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ l : Fin (k + 1),
        (if j.val ≤ l.val then w l else 0) - (if j.val + 1 ≤ l.val then w l else 0) =
          if l = j then w j else 0 := by
      intro l
      by_cases hlj : l = j
      · subst hlj
        simp
      · have hne : l.val ≠ j.val := fun h ↦ hlj (Fin.ext h)
        by_cases hle : j.val ≤ l.val
        · have hle1 : j.val + 1 ≤ l.val := by omega
          simp [hlj, hle, hle1]
        · have hle1 : ¬ j.val + 1 ≤ l.val := by omega
          simp [hlj, hle, hle1]
    simp_rw [hterm]
    simp
  rw [hsucc_tail i, htail i.val (Nat.le_of_lt_succ i.isLt)]
  by_cases hi : i.val + 1 ≤ k
  · rw [htail (i.val + 1) hi, sub_self]
  · have hzero : ∑ l : Fin (k + 1), (if i.val + 1 ≤ l.val then w l else 0) = 0 := by
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      have : ¬ i.val + 1 ≤ l.val := by omega
      simp [this]
    rw [hzero, sub_self]

/-- Coordinate formula for an affine combination of the vertices `v₀, ..., v_k`
(`main.tex:580-583`): coordinate `i` equals `n * ∑_{j > i} λ_j`. -/
theorem sum_smul_simplexVertex_apply (n k : ℕ) (w : Fin (k + 1) → ℝ) (i : Fin k) :
    (∑ j : Fin (k + 1), w j • simplexVertex n k j) i =
      (n : ℝ) * ∑ j : Fin (k + 1), if i.val < j.val then w j else 0 := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, simplexVertex]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

/-- Helper: finite telescoping sum on `Fin (k + 1)` for a sequence `F : Fin (k + 2) → ℝ`. -/
private theorem sum_fin_sub_succ {k : ℕ} (F : Fin (k + 2) → ℝ) :
    ∑ m : Fin (k + 1), (F m.castSucc - F m.succ) = F 0 - F (Fin.last (k + 1)) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hih : ∑ i : Fin (k + 1), (F i.castSucc.castSucc - F i.castSucc.succ) =
        F 0 - F (Fin.last (k + 1)).castSucc := by
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (ih (fun j ↦ F j.castSucc))
      rw [Fin.succ_castSucc]
    rw [hih, Fin.succ_last]
    ring

/-- Helper: tail sum of `F m.castSucc - F m.succ` over `{m : Fin (k + 1) | r < m}`. -/
private theorem sum_fin_sub_succ_filter_gt {k : ℕ} (F : Fin (k + 2) → ℝ) (r : Fin k) :
    ∑ m : Fin (k + 1), (if r.val < m.val then F m.castSucc - F m.succ else 0) =
      F r.succ.castSucc - F (Fin.last (k + 1)) := by
  induction k with
  | zero => exact Fin.elim0 r
  | succ k ih =>
    refine Fin.lastCases ?_ (fun r' ↦ ?_) r
    · have hterm : ∀ m : Fin (k + 2),
          (if (Fin.last k).val < m.val then F m.castSucc - F m.succ else 0) =
            if m = Fin.last (k + 1) then F (Fin.last (k + 1)).castSucc - F (Fin.last (k + 2))
            else 0 := by
        intro m
        by_cases hm : m = Fin.last (k + 1)
        · subst hm
          simp
        · have hne : ¬ k < m.val := by
            have := m.isLt
            have hne' : m.val ≠ k + 1 := fun h ↦ hm (Fin.ext h)
            omega
          simp [hm, hne]
      simp_rw [hterm]
      simp
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc]
      have hlast_gt : r'.val < (Fin.last (k + 1)).val := by
        simp only [Fin.val_last]
        omega
      simp only [hlast_gt, ↓reduceIte]
      have hsum_eq : ∑ x : Fin (k + 1),
          (if r'.val < x.val then F x.castSucc.castSucc - F x.castSucc.succ else 0) =
          F r'.succ.castSucc.castSucc - F (Fin.last (k + 1)).castSucc := by
        refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans (ih (fun j ↦ F j.castSucc) r')
        rw [Fin.succ_castSucc]
      rw [hsum_eq, Fin.succ_castSucc, Fin.succ_last]
      ring

/-- Characterization of `Δ = conv{v₀, ..., v_k}` (`main.tex:394, 402`): for `1 ≤ n`, a point
`x : Fin k → ℝ` belongs to `Δ` iff `0 ≤ x_i ≤ n` for all `i` and `x` is antitone. -/
theorem mem_convexHull_simplexVertex_iff {n k : ℕ} (hn : 1 ≤ n) {x : Fin k → ℝ} :
    x ∈ convexHull ℝ (Set.range (simplexVertex n k)) ↔
      (∀ i : Fin k, 0 ≤ x i) ∧ (∀ i : Fin k, x i ≤ n) ∧ Antitone x := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  constructor
  · intro hx
    have hrange : Set.range (simplexVertex n k) =
        (Finset.univ.image (simplexVertex n k) : Set (Fin k → ℝ)) := by simp
    rw [hrange, Finset.convexHull_eq] at hx
    obtain ⟨w, hw0, hwsum, hweq⟩ := hx
    let lw : Fin (k + 1) → ℝ := fun j ↦ w (simplexVertex n k j)
    have hlw0 : ∀ j, 0 ≤ lw j := fun j ↦
      hw0 _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    have hlwsum : ∑ j, lw j = 1 := by
      have hinj := (affineIndependent_simplexVertex (k := k) hn).injective
      have := Finset.sum_image (f := w) (g := simplexVertex n k) (s := Finset.univ)
        (fun a _ b _ h ↦ hinj h)
      simpa [lw] using this.symm.trans hwsum
    have hx_eq : x = ∑ j : Fin (k + 1), lw j • simplexVertex n k j := by
      have hweq' : ∑ y ∈ Finset.univ.image (simplexVertex n k), w y • y = x := by
        simpa [Finset.centerMass_eq_of_sum_1 _ (z := id) hwsum] using hweq
      have hinj := (affineIndependent_simplexVertex (k := k) hn).injective
      have := Finset.sum_image (f := fun y ↦ w y • y) (g := simplexVertex n k) (s := Finset.univ)
        (fun a _ b _ h ↦ hinj h)
      simpa [lw] using hweq'.symm.trans this
    have hcoord : ∀ i : Fin k,
        x i = (n : ℝ) * ∑ j : Fin (k + 1), if i.val < j.val then lw j else 0 := by
      intro i
      rw [hx_eq, sum_smul_simplexVertex_apply]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i₁ i₂ hle ↦ ?_⟩
    · rw [hcoord i]
      exact mul_nonneg hn_pos.le
        (Finset.sum_nonneg fun j _ ↦ by split_ifs; exacts [hlw0 j, le_rfl])
    · rw [hcoord i]
      have hle1 : (∑ j : Fin (k + 1), if i.val < j.val then lw j else 0) ≤ 1 := by
        rw [← hlwsum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        split_ifs
        · exact le_rfl
        · exact hlw0 j
      nlinarith
    · rw [hcoord i₁, hcoord i₂]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hn_pos.le
      split_ifs with h2 h1
      · exact le_rfl
      · exfalso
        exact h1 (lt_of_le_of_lt hle h2)
      · exact hlw0 j
      · exact le_rfl
  · rintro ⟨hx0, hxn, hant⟩
    let F : Fin (k + 2) → ℝ := fun m ↦
      if hm0 : m.val = 0 then (n : ℝ)
      else if hmk : m.val ≤ k then x ⟨m.val - 1, by omega⟩
      else 0
    have hF_anti : Antitone F := by
      intro a b hab
      simp only [F]
      by_cases ha0 : a.val = 0
      · simp only [ha0, ↓reduceDIte]
        by_cases hb0 : b.val = 0
        · simp [hb0]
        · by_cases hbk : b.val ≤ k
          · simp only [hb0, hbk, ↓reduceDIte]
            exact hxn _
          · simp only [hb0, hbk, ↓reduceDIte]
            exact hn_pos.le
      · by_cases hak : a.val ≤ k
        · have hb0 : b.val ≠ 0 := by omega
          simp only [ha0, hak, hb0, ↓reduceDIte]
          by_cases hbk : b.val ≤ k
          · simp only [hbk, ↓reduceDIte]
            exact hant (by change a.val - 1 ≤ b.val - 1; omega)
          · simp only [hbk, ↓reduceDIte]
            exact hx0 _
        · have hb0 : b.val ≠ 0 := by omega
          have hbk : ¬ b.val ≤ k := by omega
          simp [ha0, hak, hb0, hbk]
    let lw : Fin (k + 1) → ℝ := fun j ↦ (F j.castSucc - F j.succ) / (n : ℝ)
    have hlw0 : ∀ j : Fin (k + 1), 0 ≤ lw j := fun j ↦
      div_nonneg (sub_nonneg.mpr (hF_anti (Fin.castSucc_le_succ j))) hn_pos.le
    have hlwsum : ∑ j : Fin (k + 1), lw j = 1 := by
      simp only [lw, div_eq_mul_inv, ← Finset.sum_mul, sum_fin_sub_succ]
      have hF0 : F 0 = (n : ℝ) := by simp [F]
      have hFlast : F (Fin.last (k + 1)) = 0 := by simp [F]
      rw [hF0, hFlast, sub_zero, mul_inv_cancel₀ hn_pos.ne']
    have hx_eq : ∑ j : Fin (k + 1), lw j • simplexVertex n k j = x := by
      funext i
      rw [sum_smul_simplexVertex_apply]
      have hsum_filt : (∑ j : Fin (k + 1), if i.val < j.val then lw j else 0) =
          (F i.succ.castSucc - F (Fin.last (k + 1))) / (n : ℝ) := by
        rw [← sum_fin_sub_succ_filter_gt F i, div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> simp [lw, div_eq_mul_inv]
      rw [hsum_filt]
      have hFlast : F (Fin.last (k + 1)) = 0 := by simp [F]
      have hFi : F i.succ.castSucc = x i := by
        have h1 : i.succ.castSucc.val ≠ 0 := by simp
        have h2 : i.succ.castSucc.val ≤ k := by simp; omega
        simp only [F, h1, h2, ↓reduceDIte]
        congr 1
      rw [hFi, hFlast, sub_zero, mul_div_cancel₀ _ hn_pos.ne']
    rw [← hx_eq]
    exact (convex_convexHull ℝ (Set.range (simplexVertex n k))).sum_mem
      (fun j _ ↦ hlw0 j) hlwsum (fun j _ ↦ subset_convexHull ℝ _ ⟨j, rfl⟩)

/-- The permutation `π : Equiv.Perm (Fin k)` of unit vectors for a `Cslib.Sperner.KuhnSimplex k`
in the paper's ascending ordering (`main.tex:406-409`). -/
def kuhnStepPerm {k : ℕ} (s : Cslib.Sperner.KuhnSimplex k) : Equiv.Perm (Fin k) :=
  Fin.revPerm.trans s.rank.symm

/-- Explicit action of `kuhnStepPerm s`. -/
theorem kuhnStepPerm_apply {k : ℕ} (s : Cslib.Sperner.KuhnSimplex k) (i : Fin k) :
    kuhnStepPerm s i = s.rank.symm i.rev := by
  simp [kuhnStepPerm]

/-- The `m`-th vertex `y_m` of a primitive simplex in ascending order `y_0, y_1, ..., y_k`
(`main.tex:406-409`), obtained from `Cslib.Sperner.KuhnSimplex.vertex` by reversing the vertex
index. -/
def kuhnAscVertex {k : ℕ} (s : Cslib.Sperner.KuhnSimplex k) (m : Fin (k + 1)) : Fin k → ℕ :=
  s.vertex m.rev

/-- Explicit coordinate formula for `kuhnAscVertex`: coordinate `i` gets `+1` iff
`(kuhnStepPerm s).symm i < m`. -/
theorem kuhnAscVertex_apply {k : ℕ} (s : Cslib.Sperner.KuhnSimplex k)
    (m : Fin (k + 1)) (i : Fin k) :
    kuhnAscVertex s m i = s.base i + if ((kuhnStepPerm s).symm i).val < m.val then 1 else 0 := by
  simp only [kuhnAscVertex, Cslib.Sperner.KuhnSimplex.vertex, kuhnStepPerm, Equiv.symm_trans_apply,
    Equiv.symm_symm, Fin.revPerm_symm, Fin.revPerm_apply, Fin.le_iff_val_le_val, Fin.val_rev,
    Fin.val_castSucc]
  have hm := m.isLt
  have hr := (s.rank i).isLt
  have hiff : (k - m.val ≤ (s.rank i).val) ↔ (k - ((s.rank i).val + 1) < m.val) := by omega
  simp [hiff]

/-- The minimum vertex `y_0` of `s` is `s.base`. -/
@[simp]
theorem kuhnAscVertex_zero {k : ℕ} (s : Cslib.Sperner.KuhnSimplex k) :
    kuhnAscVertex s 0 = s.base := by
  funext i
  simp [kuhnAscVertex_apply]

/-- The maximum vertex `y_k` of `s` is `s.base + 1`. -/
theorem kuhnAscVertex_last {k : ℕ} (s : Cslib.Sperner.KuhnSimplex k) (i : Fin k) :
    kuhnAscVertex s (Fin.last k) i = s.base i + 1 := by
  rw [kuhnAscVertex_apply]
  simp

/-- Step relation `y_{m + 1} = y_m + e_{π(m)}` (`main.tex:408`). -/
theorem kuhnAscVertex_succ {k : ℕ} (s : Cslib.Sperner.KuhnSimplex k) (m : Fin k) (i : Fin k) :
    kuhnAscVertex s m.succ i =
      kuhnAscVertex s m.castSucc i + if i = kuhnStepPerm s m then 1 else 0 := by
  rw [kuhnAscVertex_apply, kuhnAscVertex_apply]
  simp only [Fin.val_succ, Fin.val_castSucc]
  have heq : (i = kuhnStepPerm s m) ↔ ((kuhnStepPerm s).symm i = m) :=
    (Equiv.symm_apply_eq (kuhnStepPerm s)).symm
  by_cases h : i = kuhnStepPerm s m
  · have h' : ((kuhnStepPerm s).symm i).val = m.val := congrArg Fin.val (heq.mp h)
    rw [h']
    simp [h]
  · have h' : ((kuhnStepPerm s).symm i).val ≠ m.val := fun hv ↦ h (heq.mpr (Fin.ext hv))
    have hiff : (((kuhnStepPerm s).symm i).val < m.val + 1) ↔
        (((kuhnStepPerm s).symm i).val < m.val) := by omega
    simp [h, hiff]

/-- `kuhnAscVertex s` is monotone in `m`. -/
theorem kuhnAscVertex_mono {k : ℕ} (s : Cslib.Sperner.KuhnSimplex k) {m₁ m₂ : Fin (k + 1)}
    (h : m₁ ≤ m₂) (i : Fin k) :
    kuhnAscVertex s m₁ i ≤ kuhnAscVertex s m₂ i := by
  rw [kuhnAscVertex_apply, kuhnAscVertex_apply]
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso
    exact h2 (lt_of_lt_of_le h1 h)
  · omega
  · exact le_rfl

/-- `kuhnAscVertex s` is injective in `m : Fin (k + 1)`. -/
theorem kuhnAscVertex_injective {k : ℕ} (s : Cslib.Sperner.KuhnSimplex k) :
    Function.Injective (kuhnAscVertex s) := by
  intro m₁ m₂ h
  by_contra hne
  wlog hlt : m₁ < m₂ generalizing m₁ m₂
  · exact this h.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  let r : Fin k := ⟨m₁.val, by omega⟩
  let i : Fin k := kuhnStepPerm s r
  have hi := congrFun h i
  rw [kuhnAscVertex_apply, kuhnAscVertex_apply] at hi
  have hsymm : (kuhnStepPerm s).symm i = r := Equiv.symm_apply_apply _ _
  have h1 : ¬ ((kuhnStepPerm s).symm i).val < m₁.val := by simp [hsymm, r]
  have h2 : ((kuhnStepPerm s).symm i).val < m₂.val := by simp only [hsymm, r]; exact hlt
  simp only [h1, h2, ↓reduceIte] at hi
  omega

/-- The `k + 1` vertices of a `Cslib.Sperner.KuhnSimplex k` embedded in `ℝ^k` are affinely
independent. -/
theorem affineIndependent_kuhnAscVertex {k : ℕ} (s : Cslib.Sperner.KuhnSimplex k) :
    AffineIndependent ℝ (fun m : Fin (k + 1) ↦ toRealVec (kuhnAscVertex s m)) := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw_sum hw_wvs m
  have hcoord : ∀ r : Fin k, ∑ l : Fin (k + 1), (if r.val < l.val then w l else 0) = 0 := by
    intro r
    let i := kuhnStepPerm s r
    have hv : ∑ l : Fin (k + 1), w l • toRealVec (kuhnAscVertex s l) = 0 := by
      have h := Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero Finset.univ
        w (fun l ↦ toRealVec (kuhnAscVertex s l)) hw_sum (0 : Fin k → ℝ)
      rw [Finset.weightedVSubOfPoint_apply] at h
      simpa [vsub_eq_sub, sub_zero] using h.symm.trans hw_wvs
    have hp := congrFun hv i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, toRealVec,
      kuhnAscVertex_apply, i, Equiv.symm_apply_apply, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, mul_add] at hp
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw_sum, zero_mul, zero_add] at hp
    refine (Finset.sum_congr rfl fun l _ ↦ ?_).trans hp
    split_ifs <;> ring
  have htail : ∀ t : ℕ, t ≤ k → ∑ l : Fin (k + 1), (if t ≤ l.val then w l else 0) = 0 := by
    intro t ht
    cases t with
    | zero => simpa using hw_sum
    | succ t' =>
      have ht' : t' < k := by omega
      have h := hcoord ⟨t', ht'⟩
      refine (Finset.sum_congr rfl fun l _ ↦ ?_).trans h
      have : (t' + 1 ≤ l.val) ↔ (t' < l.val) := by omega
      simp [this]
  have hdiff :
      w m = (∑ l : Fin (k + 1), if m.val ≤ l.val then w l else 0) -
        (∑ l : Fin (k + 1), if m.val + 1 ≤ l.val then w l else 0) := by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ l : Fin (k + 1),
        (if m.val ≤ l.val then w l else 0) - (if m.val + 1 ≤ l.val then w l else 0) =
          if l = m then w m else 0 := by
      intro l
      by_cases hlm : l = m
      · subst hlm; simp
      · have hne : l.val ≠ m.val := fun h ↦ hlm (Fin.ext h)
        by_cases hle : m.val ≤ l.val
        · have hle1 : m.val + 1 ≤ l.val := by omega
          simp [hlm, hle, hle1]
        · have hle1 : ¬ m.val + 1 ≤ l.val := by omega
          simp [hlm, hle, hle1]
    simp_rw [hterm]
    simp
  rw [hdiff, htail m.val (Nat.le_of_lt_succ m.isLt)]
  by_cases hm : m.val + 1 ≤ k
  · rw [htail (m.val + 1) hm, sub_self]
  · have hzero : ∑ l : Fin (k + 1), (if m.val + 1 ≤ l.val then w l else 0) = 0 := by
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      have : ¬ m.val + 1 ≤ l.val := by omega
      simp [this]
    rw [hzero, sub_self]

/-- The finite set of `k + 1` real vertex vectors of a `Cslib.Sperner.KuhnSimplex k`. -/
noncomputable def kuhnVertexSet {k : ℕ} (s : Cslib.Sperner.KuhnSimplex k) : Finset (Fin k → ℝ) :=
  Finset.univ.image (fun m : Fin (k + 1) ↦ toRealVec (kuhnAscVertex s m))

/-- Membership in `kuhnVertexSet s`. -/
theorem mem_kuhnVertexSet_iff {k : ℕ} {s : Cslib.Sperner.KuhnSimplex k} {u : Fin k → ℝ} :
    u ∈ kuhnVertexSet s ↔ ∃ m : Fin (k + 1), toRealVec (kuhnAscVertex s m) = u := by
  simp [kuhnVertexSet]

/-- Every `kuhnVertexSet s` has cardinality `k + 1`. -/
theorem card_kuhnVertexSet {k : ℕ} (s : Cslib.Sperner.KuhnSimplex k) :
    (kuhnVertexSet s).card = k + 1 := by
  have hinj : Function.Injective (fun m : Fin (k + 1) ↦ toRealVec (kuhnAscVertex s m)) :=
    toRealVec_injective.comp (kuhnAscVertex_injective s)
  rw [kuhnVertexSet, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- The vertices of `kuhnVertexSet s` are affinely independent. -/
theorem affineIndependent_kuhnVertexSet {k : ℕ} (s : Cslib.Sperner.KuhnSimplex k) :
    AffineIndependent ℝ ((↑) : kuhnVertexSet s → Fin k → ℝ) := by
  let f : Fin (k + 1) → Fin k → ℝ := fun m ↦ toRealVec (kuhnAscVertex s m)
  have hfi : Function.Injective f := toRealVec_injective.comp (kuhnAscVertex_injective s)
  let g : Fin (k + 1) → kuhnVertexSet s :=
    fun m ↦ ⟨f m, Finset.mem_image_of_mem f (Finset.mem_univ m)⟩
  have hgbij : Function.Bijective g := by
    refine ⟨fun a b h ↦ hfi (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ ?_⟩
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨m, rfl⟩
  let e : kuhnVertexSet s ≃ Fin (k + 1) := (Equiv.ofBijective g hgbij).symm
  have hcomp : ((↑) : kuhnVertexSet s → Fin k → ℝ) = f ∘ e := by
    funext x
    have hge : g (e x) = x := Equiv.apply_symm_apply (Equiv.ofBijective g hgbij) x
    exact (congrArg Subtype.val hge).symm
  rw [hcomp]
  exact (affineIndependent_kuhnAscVertex s).comp_embedding e.toEmbedding

/-- A primitive simplex `s` belongs to Kuhn's triangulation `T` of `Δ` iff all its vertices lie in
`V(T)` (`main.tex:410`). -/
def IsPrimitiveInDelta (n k : ℕ) (s : Cslib.Sperner.KuhnSimplex k) : Prop :=
  ∀ m : Fin (k + 1), IsKuhnVertex n k (kuhnAscVertex s m)

/-- Characterization of `IsPrimitiveInDelta`. -/
theorem isPrimitiveInDelta_iff {n k : ℕ} {s : Cslib.Sperner.KuhnSimplex k} :
    IsPrimitiveInDelta n k s ↔ ∀ m : Fin (k + 1), IsKuhnVertex n k (kuhnAscVertex s m) :=
  Iff.rfl

instance (n k : ℕ) (s : Cslib.Sperner.KuhnSimplex k) : Decidable (IsPrimitiveInDelta n k s) :=
  inferInstanceAs (Decidable (∀ m : Fin (k + 1),
    (∀ i : Fin k, kuhnAscVertex s m i ≤ n) ∧
    ∀ ⦃i j : Fin k⦄, i ≤ j → kuhnAscVertex s m j ≤ kuhnAscVertex s m i))

/-- For `1 ≤ n`, a primitive simplex satisfies `IsPrimitiveInDelta n k s` iff its convex hull is
contained in `Δ` (`main.tex:410`). -/
theorem isPrimitiveInDelta_iff_convexHull_subset {n k : ℕ} (hn : 1 ≤ n)
    (s : Cslib.Sperner.KuhnSimplex k) :
    IsPrimitiveInDelta n k s ↔
      convexHull ℝ (kuhnVertexSet s : Set (Fin k → ℝ)) ⊆
        convexHull ℝ (Set.range (simplexVertex n k)) := by
  constructor
  · intro hs
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    intro y hy
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    rw [mem_convexHull_simplexVertex_iff hn]
    refine ⟨fun i ↦ Nat.cast_nonneg _, fun i ↦ Nat.cast_le.mpr ((hs m).1 i), fun i j hij ↦
      Nat.cast_le.mpr ((hs m).2 hij)⟩
  · intro hsub m
    have hm : toRealVec (kuhnAscVertex s m) ∈ convexHull ℝ (Set.range (simplexVertex n k)) :=
      hsub (subset_convexHull ℝ _ (Finset.mem_coe.mpr
        (Finset.mem_image_of_mem _ (Finset.mem_univ m))))
    obtain ⟨-, hle, hant⟩ := (mem_convexHull_simplexVertex_iff hn).mp hm
    exact ⟨fun i ↦ Nat.cast_le.mp (hle i), fun i j hij ↦ Nat.cast_le.mp (hant hij)⟩

/-- Every primitive simplex in `Δ` belongs to `Cslib.Sperner.kuhnSimplices k (fun _ ↦ n)`. -/
theorem mem_kuhnSimplices_of_isPrimitiveInDelta {n k : ℕ} {s : Cslib.Sperner.KuhnSimplex k}
    (hs : IsPrimitiveInDelta n k s) :
    s ∈ Cslib.Sperner.kuhnSimplices k (fun _ ↦ n) := by
  rw [Cslib.Sperner.mem_kuhnSimplices]
  intro i
  have hlast := (hs (Fin.last k)).1 i
  rw [kuhnAscVertex_last] at hlast
  omega

/-- The finite set of all primitive simplices of Kuhn's triangulation `T` contained in `Δ`. -/
def kuhnSimplicesInDelta (n k : ℕ) : Finset (Cslib.Sperner.KuhnSimplex k) :=
  (Cslib.Sperner.kuhnSimplices k (fun _ ↦ n)).filter (IsPrimitiveInDelta n k)

/-- Membership in `kuhnSimplicesInDelta`. -/
theorem mem_kuhnSimplicesInDelta {n k : ℕ} {s : Cslib.Sperner.KuhnSimplex k} :
    s ∈ kuhnSimplicesInDelta n k ↔ IsPrimitiveInDelta n k s := by
  simp only [kuhnSimplicesInDelta, Finset.mem_filter, and_iff_right_iff_imp]
  exact mem_kuhnSimplices_of_isPrimitiveInDelta

/-- Canonical fractional-part support vertex `v(x, t)` used to prove the face-intersection
property of Kuhn's triangulation. -/
private noncomputable def canonVert {k : ℕ} (x : Fin k → ℝ) (t : ℝ) : Fin k → ℝ :=
  fun i ↦ (⌊x i⌋ : ℝ) + if t < Int.fract (x i) then 1 else 0

/-- Canonical support finset `F(x)` determined solely by `x : Fin k → ℝ`. -/
private noncomputable def canonSupport {k : ℕ} (x : Fin k → ℝ) : Finset (Fin k → ℝ) := by
  classical
  exact (insert (0 : ℝ) (Finset.univ.image (fun i : Fin k ↦ Int.fract (x i)))).image (canonVert x)

/-- Any point `x` in the convex hull of a Kuhn simplex `s` lies in the convex hull of
`canonSupport x`, and `canonSupport x ⊆ kuhnVertexSet s`. -/
private theorem canonSupport_spec {k : ℕ} (s : Cslib.Sperner.KuhnSimplex k) {x : Fin k → ℝ}
    (hx : x ∈ convexHull ℝ (kuhnVertexSet s : Set (Fin k → ℝ))) :
    canonSupport x ⊆ kuhnVertexSet s ∧ x ∈ convexHull ℝ (canonSupport x : Set (Fin k → ℝ)) := by
  classical
  rw [Finset.convexHull_eq] at hx
  obtain ⟨α, hα0, hαsum, hαeq⟩ := hx
  let f : Fin (k + 1) → Fin k → ℝ := fun m ↦ toRealVec (kuhnAscVertex s m)
  have hfi : Function.Injective f := toRealVec_injective.comp (kuhnAscVertex_injective s)
  let w : Fin (k + 1) → ℝ := fun m ↦ α (f m)
  have hw0 : ∀ m, 0 ≤ w m := fun m ↦
    hα0 (f m) (Finset.mem_image_of_mem f (Finset.mem_univ m))
  have hwsum : ∑ m : Fin (k + 1), w m = 1 := by
    have := Finset.sum_image (f := α) (g := f) (s := Finset.univ) (fun a _ b _ h ↦ hfi h)
    simpa [w, kuhnVertexSet, f] using this.symm.trans hαsum
  have hx_eq : ∑ m : Fin (k + 1), w m • f m = x := by
    have hαeq' : ∑ y ∈ kuhnVertexSet s, α y • y = x := by
      simpa [Finset.centerMass_eq_of_sum_1 _ (z := id) hαsum] using hαeq
    have := Finset.sum_image (f := fun y ↦ α y • y) (g := f) (s := Finset.univ)
      (fun a _ b _ h ↦ hfi h)
    simpa [w, kuhnVertexSet, f] using this.symm.trans hαeq'
  let M : Finset (Fin (k + 1)) := Finset.univ.filter (fun m ↦ 0 < w m)
  have hM_ne : M.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hzero : ∑ m : Fin (k + 1), w m = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ le_antisymm ?_ (hw0 m)
      by_contra hpos
      push Not at hpos
      have : m ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ m, hpos⟩
      rw [hne] at this
      exact Finset.notMem_empty m this
    linarith
  have hM_sum : ∑ m ∈ M, w m = 1 := by
    rw [← hwsum]
    refine Finset.sum_subset (Finset.subset_univ M) fun m _ hmM ↦ ?_
    simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hmM
    exact le_antisymm hmM (hw0 m)
  have hM_eq : ∑ m ∈ M, w m • f m = x := by
    rw [← hx_eq]
    refine Finset.sum_subset (Finset.subset_univ M) fun m _ hmM ↦ ?_
    simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hmM
    rw [le_antisymm hmM (hw0 m), zero_smul]
  let m₀ : Fin (k + 1) := M.min' hM_ne
  let m₁ : Fin (k + 1) := M.max' hM_ne
  have hm₀_mem : m₀ ∈ M := Finset.min'_mem M hM_ne
  have hm₁_mem : m₁ ∈ M := Finset.max'_mem M hM_ne
  have hm₀_pos : 0 < w m₀ := (Finset.mem_filter.mp hm₀_mem).2
  have hm₁_pos : 0 < w m₁ := (Finset.mem_filter.mp hm₁_mem).2
  let tail : ℕ → ℝ := fun r ↦ ∑ m ∈ M, if r < m.val then w m else 0
  have hx_coord : ∀ i : Fin k, x i = (s.base i : ℝ) + tail ((kuhnStepPerm s).symm i).val := by
    intro i
    rw [← hM_eq]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, f, toRealVec, kuhnAscVertex_apply,
      Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hM_sum, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs <;> ring
  have htail_eq_one : ∀ r : ℕ, r < m₀.val → tail r = 1 := by
    intro r hr
    have hall : ∀ m ∈ M, r < m.val := fun m hm ↦ lt_of_lt_of_le hr (Finset.min'_le M m hm)
    calc tail r = ∑ m ∈ M, w m := Finset.sum_congr rfl fun m hm ↦ by simp [hall m hm]
      _ = 1 := hM_sum
  have htail_eq_zero : ∀ r : ℕ, m₁.val ≤ r → tail r = 0 := by
    intro r hr
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hmle : m.val ≤ m₁.val := Finset.le_max' M m hm
    have : ¬ r < m.val := by omega
    simp [this]
  have htail_Ioo : ∀ r : ℕ, m₀.val ≤ r → r < m₁.val → 0 < tail r ∧ tail r < 1 := by
    intro r hlo hhi
    constructor
    · have hle : w m₁ ≤ tail r := by
        simpa [hhi] using Finset.single_le_sum (f := fun m ↦ if r < m.val then w m else 0)
          (fun m _ ↦ by split_ifs; exacts [hw0 m, le_rfl]) hm₁_mem
      linarith
    · have hsum_add : tail r + w m₀ ≤ ∑ m ∈ M, w m := by
        rw [← Finset.add_sum_erase _ _ hm₀_mem, add_comm]
        have hm₀_not : ¬ r < m₀.val := by omega
        have htail_erase : tail r = ∑ m ∈ M.erase m₀, if r < m.val then w m else 0 := by
          simp only [tail]
          rw [← Finset.add_sum_erase _ _ hm₀_mem]
          simp only [hm₀_not, ↓reduceIte, zero_add]
        rw [htail_erase]
        refine add_le_add_right (Finset.sum_le_sum fun m _ ↦ ?_) _
        split_ifs
        · exact le_rfl
        · exact hw0 m
      linarith
  -- Floor and fractional part of `x i`.
  have hfloor_fract : ∀ i : Fin k,
      (let r := ((kuhnStepPerm s).symm i).val
       if r < m₀.val then ⌊x i⌋ = (s.base i + 1 : ℤ) ∧ Int.fract (x i) = 0
       else if r < m₁.val then ⌊x i⌋ = (s.base i : ℤ) ∧ Int.fract (x i) = tail r
       else ⌊x i⌋ = (s.base i : ℤ) ∧ Int.fract (x i) = 0) := by
    intro i
    dsimp only
    set r := ((kuhnStepPerm s).symm i).val
    rw [hx_coord i]
    by_cases h1 : r < m₀.val
    · simp only [h1, ↓reduceIte]
      rw [htail_eq_one r h1]
      have hcast : ((s.base i : ℝ) + 1) = (((s.base i + 1 : ℕ) : ℤ) : ℝ) := by push_cast; ring
      rw [hcast, Int.floor_intCast, Int.fract_intCast]
      exact ⟨by push_cast; rfl, rfl⟩
    · simp only [h1, ↓reduceIte]
      by_cases h2 : r < m₁.val
      · simp only [h2, ↓reduceIte]
        obtain ⟨hpos, hlt1⟩ := htail_Ioo r (not_lt.mp h1) h2
        have hfl : ⌊(s.base i : ℝ) + tail r⌋ = (s.base i : ℤ) := by
          rw [Int.floor_eq_iff]
          push_cast
          constructor <;> linarith
        have hfr : Int.fract ((s.base i : ℝ) + tail r) = tail r := by
          rw [Int.fract, hfl]
          push_cast
          ring
        exact ⟨hfl, hfr⟩
      · simp only [h2, ↓reduceIte]
        rw [htail_eq_zero r (not_lt.mp h2), add_zero]
        have hcast : (s.base i : ℝ) = ((s.base i : ℤ) : ℝ) := by push_cast; rfl
        rw [hcast, Int.floor_intCast, Int.fract_intCast]
        exact ⟨rfl, rfl⟩
  -- Every `m ∈ M` satisfies `f m = canonVert x (tail m.val)`.
  have hf_eq_canon : ∀ m ∈ M, f m = canonVert x (tail m.val) := by
    intro m hm
    have hwm_pos : 0 < w m := (Finset.mem_filter.mp hm).2
    have hm_ge : m₀.val ≤ m.val := Finset.min'_le M m hm
    have hm_le : m.val ≤ m₁.val := Finset.le_max' M m hm
    have htail_nn : 0 ≤ tail m.val :=
      Finset.sum_nonneg fun m' _ ↦ by split_ifs; exacts [hw0 m', le_rfl]
    funext i
    set r := ((kuhnStepPerm s).symm i).val with hr_def
    have hff := hfloor_fract i
    dsimp only at hff
    rw [← hr_def] at hff
    simp only [f, toRealVec, kuhnAscVertex_apply, canonVert, Nat.cast_add, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
    rw [← hr_def]
    by_cases h1 : r < m₀.val
    · simp only [h1, ↓reduceIte] at hff
      have hrm : r < m.val := lt_of_lt_of_le h1 hm_ge
      have hnot_lt : ¬ tail m.val < Int.fract (x i) := by rw [hff.2]; linarith
      rw [hff.1]
      simp only [hrm, hnot_lt, ↓reduceIte]
      push_cast
      ring
    · simp only [h1, ↓reduceIte] at hff
      by_cases h2 : r < m₁.val
      · simp only [h2, ↓reduceIte] at hff
        rw [hff.1, hff.2]
        have hiff : r < m.val ↔ tail m.val < tail r := by
          constructor
          · intro hrm
            have hle : tail m.val + w m ≤ tail r := by
              have hm_not : ¬ m.val < m.val := lt_irrefl _
              have htail_m :
                  tail m.val = ∑ m' ∈ M.erase m, if m.val < m'.val then w m' else 0 := by
                simp only [tail]
                rw [← Finset.add_sum_erase _ _ hm]
                simp only [hm_not, ↓reduceIte, zero_add]
              have htail_r :
                  tail r = w m + ∑ m' ∈ M.erase m, if r < m'.val then w m' else 0 := by
                simp only [tail]
                rw [← Finset.add_sum_erase _ _ hm]
                simp only [hrm, ↓reduceIte]
              rw [htail_m, htail_r, add_comm (w m)]
              refine add_le_add (Finset.sum_le_sum fun m' _ ↦ ?_) le_rfl
              split_ifs with hlt1 hlt2
              · exact le_rfl
              · exfalso
                exact hlt2 (lt_trans hrm hlt1)
              · exact hw0 m'
              · exact le_rfl
            linarith
          · intro hlt
            by_contra hnot
            have hmr : m.val ≤ r := not_lt.mp hnot
            have hle : tail r ≤ tail m.val := by
              refine Finset.sum_le_sum fun m' _ ↦ ?_
              split_ifs with hlt1 hlt2
              · exact le_rfl
              · exfalso
                exact hlt2 (lt_of_le_of_lt hmr hlt1)
              · exact hw0 m'
              · exact le_rfl
            linarith
        simp [hiff]
      · simp only [h2, ↓reduceIte] at hff
        have hrm : ¬ r < m.val := by omega
        have hnot_lt : ¬ tail m.val < Int.fract (x i) := by rw [hff.2]; linarith
        rw [hff.1]
        simp only [hrm, hnot_lt, ↓reduceIte]
        push_cast
        ring
  -- Show `canonSupport x = M.image f`.
  have hcanon_eq : canonSupport x = M.image f := by
    ext y
    simp only [canonSupport, Finset.mem_image, Finset.mem_insert, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, rfl | ⟨i, rfl⟩, rfl⟩
      · refine ⟨m₁, hm₁_mem, ?_⟩
        rw [hf_eq_canon m₁ hm₁_mem, htail_eq_zero m₁.val le_rfl]
      · set r := ((kuhnStepPerm s).symm i).val with hr_def
        have hff := hfloor_fract i
        dsimp only at hff
        rw [← hr_def] at hff
        by_cases h1 : r < m₀.val
        · simp only [h1, ↓reduceIte] at hff
          refine ⟨m₁, hm₁_mem, ?_⟩
          rw [hf_eq_canon m₁ hm₁_mem, htail_eq_zero m₁.val le_rfl, hff.2]
        · simp only [h1, ↓reduceIte] at hff
          by_cases h2 : r < m₁.val
          · simp only [h2, ↓reduceIte] at hff
            let Mle := M.filter (fun m ↦ m.val ≤ r)
            have hMle_ne : Mle.Nonempty := ⟨m₀, Finset.mem_filter.mpr ⟨hm₀_mem, not_lt.mp h1⟩⟩
            let m := Mle.max' hMle_ne
            have hm_mem : m ∈ M := (Finset.mem_filter.mp (Finset.max'_mem Mle hMle_ne)).1
            have hm_le_r : m.val ≤ r := (Finset.mem_filter.mp (Finset.max'_mem Mle hMle_ne)).2
            have htail_eq : tail m.val = tail r := by
              refine Finset.sum_congr rfl fun m' hm' ↦ ?_
              have hiff : m.val < m'.val ↔ r < m'.val := by
                constructor
                · intro hlt
                  by_contra hnot
                  have hm'le : m' ≤ m :=
                    Finset.le_max' Mle m' (Finset.mem_filter.mpr ⟨hm', not_lt.mp hnot⟩)
                  exact not_lt_of_ge hm'le hlt
                · intro hlt
                  exact lt_of_le_of_lt hm_le_r hlt
              simp [hiff]
            refine ⟨m, hm_mem, ?_⟩
            rw [hf_eq_canon m hm_mem, htail_eq, hff.2]
          · simp only [h2, ↓reduceIte] at hff
            refine ⟨m₁, hm₁_mem, ?_⟩
            rw [hf_eq_canon m₁ hm₁_mem, htail_eq_zero m₁.val le_rfl, hff.2]
    · rintro ⟨m, hm, rfl⟩
      rw [hf_eq_canon m hm]
      by_cases hm1 : m = m₁
      · subst hm1
        exact ⟨0, Or.inl rfl, by rw [htail_eq_zero m₁.val le_rfl]⟩
      · have hm_lt : m.val < m₁.val :=
          lt_of_le_of_ne (Finset.le_max' M m hm) (fun h ↦ hm1 (Fin.ext h))
        have hm_ge : m₀.val ≤ m.val := Finset.min'_le M m hm
        let r : Fin k := ⟨m.val, lt_of_lt_of_le hm_lt (Nat.le_of_lt_succ m₁.isLt)⟩
        let i : Fin k := kuhnStepPerm s r
        have hff := hfloor_fract i
        dsimp only at hff
        have hr_eq : ((kuhnStepPerm s).symm i).val = m.val := by simp [i, r]
        have h1 : ¬ ((kuhnStepPerm s).symm i).val < m₀.val := by omega
        have h2 : ((kuhnStepPerm s).symm i).val < m₁.val := by omega
        simp only [h1, h2, ↓reduceIte] at hff
        rw [hr_eq] at hff
        exact ⟨Int.fract (x i), Or.inr ⟨i, rfl⟩, by rw [hff.2]⟩
  constructor
  · rw [hcanon_eq]
    intro y hy
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image_of_mem f (Finset.mem_univ m)
  · rw [hcanon_eq, ← hM_eq]
    exact (convex_convexHull ℝ _).sum_mem (fun m _ ↦ hw0 m) hM_sum
      (fun m hm ↦ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem f hm)))

/-- Any two Kuhn simplices intersect in the convex hull of their shared vertices. -/
theorem convexHull_kuhnVertexSet_inter {k : ℕ} (s₁ s₂ : Cslib.Sperner.KuhnSimplex k) :
    convexHull ℝ (kuhnVertexSet s₁ : Set (Fin k → ℝ)) ∩
        convexHull ℝ (kuhnVertexSet s₂ : Set (Fin k → ℝ)) =
      convexHull ℝ
        ((kuhnVertexSet s₁ ∩ kuhnVertexSet s₂ : Finset (Fin k → ℝ)) : Set (Fin k → ℝ)) := by
  apply Subset.antisymm
  · rintro x ⟨hx₁, hx₂⟩
    obtain ⟨hsub₁, hx_mem⟩ := canonSupport_spec s₁ hx₁
    obtain ⟨hsub₂, -⟩ := canonSupport_spec s₂ hx₂
    have hsub : (canonSupport x : Set (Fin k → ℝ)) ⊆
        ((kuhnVertexSet s₁ ∩ kuhnVertexSet s₂ : Finset (Fin k → ℝ)) : Set (Fin k → ℝ)) := by
      intro y hy
      exact Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hsub₁ hy, hsub₂ hy⟩)
    exact convexHull_mono hsub hx_mem
  · refine subset_inter ?_ ?_
    · exact convexHull_mono (by intro y hy; exact Finset.mem_coe.mpr (Finset.mem_inter.mp hy).1)
    · exact convexHull_mono (by intro y hy; exact Finset.mem_coe.mpr (Finset.mem_inter.mp hy).2)

/-- Coverage of `Δ` by primitive Kuhn simplices (`main.tex:410`): every point `x ∈ Δ` lies in the
convex hull of some primitive simplex `s ∈ kuhnSimplicesInDelta n k`. -/
theorem exists_primitiveInDelta_mem_convexHull {n k : ℕ} (hn : 1 ≤ n) {x : Fin k → ℝ}
    (hx : x ∈ convexHull ℝ (Set.range (simplexVertex n k))) :
    ∃ s ∈ kuhnSimplicesInDelta n k, x ∈ convexHull ℝ (kuhnVertexSet s : Set (Fin k → ℝ)) := by
  obtain ⟨hx0, hxn, hant⟩ := (mem_convexHull_simplexVertex_iff hn).mp hx
  let b : Fin k → ℕ := fun i ↦ if x i < (n : ℝ) then Int.toNat ⌊x i⌋ else n - 1
  let f : Fin k → ℝ := fun i ↦ x i - (b i : ℝ)
  have hb_lt : ∀ i : Fin k, b i < n := by
    intro i
    simp only [b]
    split_ifs with hlt
    · have hfl : ⌊x i⌋ < (n : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hlt)
      have hnn : 0 ≤ ⌊x i⌋ := Int.floor_nonneg.mpr (hx0 i)
      omega
    · omega
  have hb_cast : ∀ i : Fin k, (b i : ℝ) = if x i < (n : ℝ) then (⌊x i⌋ : ℝ) else (n : ℝ) - 1 := by
    intro i
    simp only [b]
    split_ifs with hlt
    · have hnn : 0 ≤ ⌊x i⌋ := Int.floor_nonneg.mpr (hx0 i)
      have hto : ((Int.toNat ⌊x i⌋ : ℕ) : ℤ) = ⌊x i⌋ := Int.toNat_of_nonneg hnn
      exact_mod_cast hto
    · rw [Nat.cast_sub hn, Nat.cast_one]
  have hf_mem : ∀ i : Fin k, 0 ≤ f i ∧ f i ≤ 1 := by
    intro i
    simp only [f, hb_cast i]
    split_ifs with hlt
    · exact ⟨sub_nonneg.mpr (Int.floor_le (x i)), by linarith [Int.lt_floor_add_one (x i)]⟩
    · have heq : x i = (n : ℝ) := le_antisymm (hxn i) (not_lt.mp hlt)
      rw [heq]
      constructor <;> linarith
  have hb_anti : Antitone b := by
    intro i j hij
    have hxji : x j ≤ x i := hant hij
    simp only [b]
    split_ifs with hj hi hi
    · exact Int.toNat_le_toNat (Int.floor_mono hxji)
    · have hfl : ⌊x j⌋ < (n : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hj)
      have hnn : 0 ≤ ⌊x j⌋ := Int.floor_nonneg.mpr (hx0 j)
      omega
    · exfalso
      exact hj (lt_of_le_of_lt hxji hi)
    · exact le_rfl
  let π : Equiv.Perm (Fin k) := Tuple.sortDesc f
  let s : Cslib.Sperner.KuhnSimplex k := ⟨b, (Fin.revPerm.trans π).symm⟩
  have hbase : s.base = b := rfl
  have hperm : kuhnStepPerm s = π := by
    ext i
    simp [kuhnStepPerm, s, Fin.revPerm_symm]
  have hprim : IsPrimitiveInDelta n k s := by
    intro m
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [kuhnAscVertex_apply, hbase]
      have := hb_lt i
      split_ifs <;> omega
    · rw [kuhnAscVertex_apply, kuhnAscVertex_apply, hperm, hbase]
      by_cases hbeq : b i = b j
      · have hle_f : f j ≤ f i := by
          simp only [f, hbeq]
          linarith [hant hij]
        have hπ_le : (π.symm i).val ≤ (π.symm j).val := by
          by_cases hfeq : f i = f j
          · exact ((Tuple.isStable_iff f π).mp (Tuple.isStable_sortDesc f) hfeq).mp hij
          · have hflt : f j < f i := lt_of_le_of_ne hle_f (Ne.symm hfeq)
            by_contra hnot
            have hgt : π.symm j ≤ π.symm i := le_of_lt (not_le.mp hnot)
            have hanti := Tuple.antitone_sortDesc f hgt
            simp only [Function.comp_apply] at hanti
            have hπeq : Tuple.sortDesc f = π := rfl
            rw [hπeq, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hanti
            linarith
        rw [hbeq]
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso
          exact h2 (lt_of_le_of_lt hπ_le h1)
        · omega
        · exact le_rfl
      · have hblt : b j < b i := lt_of_le_of_ne (hb_anti hij) (Ne.symm hbeq)
        split_ifs <;> omega
  refine ⟨s, mem_kuhnSimplicesInDelta.mpr hprim, ?_⟩
  let F : Fin (k + 2) → ℝ := fun m ↦
    if hm0 : m.val = 0 then 1
    else if hmk : m.val ≤ k then f (π ⟨m.val - 1, by omega⟩)
    else 0
  have hF_anti : Antitone F := by
    intro a b hab
    simp only [F]
    by_cases ha0 : a.val = 0
    · simp only [ha0, ↓reduceDIte]
      by_cases hb0 : b.val = 0
      · simp [hb0]
      · by_cases hbk : b.val ≤ k
        · simp only [hb0, hbk, ↓reduceDIte]
          exact (hf_mem _).2
        · simp only [hb0, hbk, ↓reduceDIte]
          exact zero_le_one
    · by_cases hak : a.val ≤ k
      · have hb0 : b.val ≠ 0 := by omega
        simp only [ha0, hak, hb0, ↓reduceDIte]
        by_cases hbk : b.val ≤ k
        · simp only [hbk, ↓reduceDIte]
          exact Tuple.antitone_sortDesc f (by change a.val - 1 ≤ b.val - 1; omega)
        · simp only [hbk, ↓reduceDIte]
          exact (hf_mem _).1
      · have hb0 : b.val ≠ 0 := by omega
        have hbk : ¬ b.val ≤ k := by omega
        simp [ha0, hak, hb0, hbk]
  let μ : Fin (k + 1) → ℝ := fun m ↦ F m.castSucc - F m.succ
  have hμ0 : ∀ m : Fin (k + 1), 0 ≤ μ m := fun m ↦
    sub_nonneg.mpr (hF_anti (Fin.castSucc_le_succ m))
  have hμsum : ∑ m : Fin (k + 1), μ m = 1 := by
    rw [sum_fin_sub_succ]
    have hF0 : F 0 = 1 := by simp [F]
    have hFlast : F (Fin.last (k + 1)) = 0 := by simp [F]
    rw [hF0, hFlast, sub_zero]
  have hx_eq : ∑ m : Fin (k + 1), μ m • toRealVec (kuhnAscVertex s m) = x := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, toRealVec, kuhnAscVertex_apply,
      hperm, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hμsum, one_mul]
    have hsum_filt : (∑ m : Fin (k + 1), μ m * if (π.symm i).val < m.val then (1 : ℝ) else 0) =
        f i := by
      have hrewrite : (∑ m : Fin (k + 1), μ m * if (π.symm i).val < m.val then (1 : ℝ) else 0) =
          ∑ m : Fin (k + 1), if (π.symm i).val < m.val then F m.castSucc - F m.succ else 0 := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        split_ifs <;> simp [μ]
      rw [hrewrite, sum_fin_sub_succ_filter_gt F (π.symm i)]
      have hFlast : F (Fin.last (k + 1)) = 0 := by simp [F]
      have hFi : F (π.symm i).succ.castSucc = f i := by
        have h1 : (π.symm i).succ.castSucc.val ≠ 0 := by simp
        have h2 : (π.symm i).succ.castSucc.val ≤ k := by simp; omega
        simp only [F, h1, h2, ↓reduceDIte]
        have hfin : (⟨(π.symm i).succ.castSucc.val - 1, by omega⟩ : Fin k) = π.symm i := by
          ext; simp
        rw [hfin, Equiv.apply_symm_apply]
      rw [hFi, hFlast, sub_zero]
    rw [hsum_filt]
    simp only [f]
    ring
  rw [← hx_eq]
  exact (convex_convexHull ℝ _).sum_mem (fun m _ ↦ hμ0 m) hμsum
    (fun m _ ↦ subset_convexHull ℝ _ (Finset.mem_coe.mpr
      (Finset.mem_image_of_mem _ (Finset.mem_univ m))))

/-- Kuhn's triangulation `T` of the `k`-simplex `Δ` as a genuine `SimplicialSubdivision`
(`main.tex:398-411`). -/
noncomputable def kuhnSubdivision (n k : ℕ) (hn : 1 ≤ n) :
    SimplicialSubdivision (simplexVertex n k) where
  simplices := (kuhnSimplicesInDelta n k).image kuhnVertexSet
  card_eq := by
    intro σ hσ
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hσ
    exact card_kuhnVertexSet s
  indep := by
    intro σ hσ
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hσ
    exact affineIndependent_kuhnVertexSet s
  cover := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨σ, hσ, hxσ⟩ := Set.mem_iUnion₂.mp hx
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hσ
      exact (isPrimitiveInDelta_iff_convexHull_subset hn s).mp
        (mem_kuhnSimplicesInDelta.mp hs) hxσ
    · intro x hx
      obtain ⟨s, hs, hxs⟩ := exists_primitiveInDelta_mem_convexHull hn hx
      exact mem_biUnion (Finset.mem_image_of_mem kuhnVertexSet hs) hxs
  inter_eq := by
    intro σ hσ τ hτ
    obtain ⟨s₁, -, rfl⟩ := Finset.mem_image.mp hσ
    obtain ⟨s₂, -, rfl⟩ := Finset.mem_image.mp hτ
    rw [← Finset.coe_inter]
    exact convexHull_kuhnVertexSet_inter s₁ s₂

/-- The simplices of `kuhnSubdivision n k hn` are the images of `kuhnSimplicesInDelta n k` under
`kuhnVertexSet`. -/
theorem kuhnSubdivision_simplices {n k : ℕ} (hn : 1 ≤ n) :
    (kuhnSubdivision n k hn).simplices = (kuhnSimplicesInDelta n k).image kuhnVertexSet := by
  rfl

/-- Membership of a vertex in `(kuhnSubdivision n k hn).vertices` is equivalent to `IsKuhnVertex`
(`main.tex:400-404`). -/
theorem mem_kuhnSubdivision_vertices_iff {n k : ℕ} (hn : 1 ≤ n) {u : Fin k → ℝ} :
    u ∈ (kuhnSubdivision n k hn).vertices ↔
      ∃ x : Fin k → ℕ, IsKuhnVertex n k x ∧ toRealVec x = u := by
  rw [SimplicialSubdivision.mem_vertices_iff]
  constructor
  · rintro ⟨σ, hσ, huσ⟩
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hσ
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp huσ
    exact ⟨kuhnAscVertex s m, (mem_kuhnSimplicesInDelta.mp hs) m, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have hxΔ : toRealVec x ∈ convexHull ℝ (Set.range (simplexVertex n k)) := by
      rw [mem_convexHull_simplexVertex_iff hn]
      exact ⟨fun i ↦ Nat.cast_nonneg _, fun i ↦ Nat.cast_le.mpr (hx.1 i),
        fun i j hij ↦ Nat.cast_le.mpr (hx.2 hij)⟩
    obtain ⟨s, hs, hxs⟩ := exists_primitiveInDelta_mem_convexHull hn hxΔ
    obtain ⟨hsub, -⟩ := canonSupport_spec s hxs
    have hmem_canon : toRealVec x ∈ canonSupport (toRealVec x) := by
      classical
      refine Finset.mem_image.mpr ⟨0, Finset.mem_insert_self 0 _, ?_⟩
      funext i
      simp [canonVert, toRealVec]
    exact ⟨kuhnVertexSet s, Finset.mem_image_of_mem kuhnVertexSet hs, hsub hmem_canon⟩

end Papers.arxiv_2501_07036
