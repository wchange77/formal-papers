module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saied Zarrinmehr, Ergun Akleman, Jianer
   Chen, "A Modified de Casteljau Subdivision that Supports Smooth Stitching with Hierarchically
   Organized Bicubic Bezier Patches", arXiv:2402.04319 (v1), https://arxiv.org/abs/2402.04319.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.BicubicBezier
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Data.ZMod.Defs

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Extraordinary Vertex C^1 / G^1 Analysis and Subdivision Propagation

Formalizes Section 3 of Zarrinmehr, Akleman, and Chen (arXiv:2402.04319v1) on cyclic bicubic
Bézier patch fans around a $K$-valent extraordinary vertex:

* **Sec. 3.1**: Boundary-stitching system `V k + V (k+1) + V (k+2) + V (k+3) = 0`,
  4-periodicity, vanishing for odd `K`, even-valence counterexamples at `K = 6` and `K = 8` (with
  an explicit 8-patch `FanEdgeC1` fan), sharp injectivity repair `K = 4`, and positive `K = 4`
  construction from any 4 vertices.
* **Sec. 3.2**: Preservation of `InPlaneAtOrigin` under `deCasteljauSubpatch P 0 0`.
* **Sec. 3.3**: Exact residual `(1/2) • (V' k + V' (k+1)) - B' k`, exact characterization
  `UnbrokenLineC1 ↔ K = 4` under the standing zero-sum centroid hypothesis (Sec. 3.2) and vertex
  distinctness or strict convexity, concrete 5-valent failure, and boundary-edge propagation of
  broken lines all the way to `m = 3`.
-/

public section

namespace Papers.arxiv_2402_04319

open BicubicBezier

section ControlPointExtraction

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private noncomputable def leftWeight (m i : Fin 4) : ℝ :=
  if m = 0 then if i = 0 then 1 else 0
  else if m = 1 then if i = 0 ∨ i = 1 then 1 / 2 else 0
  else if m = 2 then if i = 0 ∨ i = 2 then 1 / 4 else if i = 1 then 1 / 2 else 0
  else if i = 0 ∨ i = 3 then 1 / 8 else 3 / 8

private lemma leftWeight_rows :
    leftWeight 0 0 = 1 ∧ leftWeight 0 1 = 0 ∧ leftWeight 0 2 = 0 ∧ leftWeight 0 3 = 0 ∧
    leftWeight 1 0 = 1 / 2 ∧ leftWeight 1 1 = 1 / 2 ∧
      leftWeight 1 2 = 0 ∧ leftWeight 1 3 = 0 := by
  norm_num [leftWeight]

private lemma sum_leftWeight_mul_cubicBernstein (i : Fin 4) (u : ℝ) :
    ∑ m : Fin 4, leftWeight m i * cubicBernstein m u = cubicBernstein i (u / 2) := by
  fin_cases i <;>
  · simp only [Fin.sum_univ_four, cubicBernstein_zero_idx, cubicBernstein_one_idx,
      cubicBernstein_two_idx, cubicBernstein_three_idx]
    norm_num [leftWeight]
    ring

private lemma bicubicPatchEval_injective {P Q : Fin 4 → Fin 4 → E}
    (h : ∀ u v : ℝ, bicubicPatchEval P u v = bicubicPatchEval Q u v) : P = Q := by
  have hv : ∀ (u : ℝ) (j : Fin 4),
      ∑ i : Fin 4, cubicBernstein i u • (P i j - Q i j) = 0 := by
    intro u j
    have hlin : ∀ v : ℝ, ∑ k : Fin 4,
        cubicBernstein k v • (∑ i : Fin 4, cubicBernstein i u • (P i k - Q i k)) = 0 := by
      intro v
      have huv := h u v
      simp only [bicubicPatchEval_apply] at huv
      calc
        ∑ k : Fin 4, cubicBernstein k v • (∑ i : Fin 4, cubicBernstein i u • (P i k - Q i k))
          = ∑ i : Fin 4, ∑ k : Fin 4,
              (cubicBernstein i u * cubicBernstein k v) • (P i k - Q i k) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, mul_comm]
        _ = 0 := by simp only [smul_sub, Finset.sum_sub_distrib, huv, sub_self]
    exact cubicBernstein_linearIndependent hlin j
  funext i j
  exact sub_eq_zero.mp (cubicBernstein_linearIndependent (fun u ↦ hv u j) i)

private lemma deCasteljauSubpatch_zero_zero_eq (P : Fin 4 → Fin 4 → E) :
    deCasteljauSubpatch P 0 0 =
      fun m n ↦ ∑ i : Fin 4, ∑ j : Fin 4, (leftWeight m i * leftWeight n j) • P i j := by
  refine bicubicPatchEval_injective fun u v ↦ ?_
  rw [bicubicPatchEval_deCasteljauSubpatch_bl, bicubicPatchEval_apply, bicubicPatchEval_apply]
  symm
  simp only [Finset.smul_sum, smul_smul]
  calc
    ∑ m : Fin 4, ∑ n : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
        (cubicBernstein m u * cubicBernstein n v * (leftWeight m i * leftWeight n j)) • P i j
      = ∑ m : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, ∑ n : Fin 4,
          ((leftWeight m i * cubicBernstein m u) *
            (leftWeight n j * cubicBernstein n v)) • P i j := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
        congr 1; ring
    _ = ∑ i : Fin 4, ∑ m : Fin 4, ∑ j : Fin 4, ∑ n : Fin 4,
          ((leftWeight m i * cubicBernstein m u) *
            (leftWeight n j * cubicBernstein n v)) • P i j := Finset.sum_comm
    _ = ∑ i : Fin 4, ∑ j : Fin 4, ∑ m : Fin 4, ∑ n : Fin 4,
          ((leftWeight m i * cubicBernstein m u) *
            (leftWeight n j * cubicBernstein n v)) • P i j :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ i : Fin 4, ∑ j : Fin 4,
          (cubicBernstein i (u / 2) * cubicBernstein j (v / 2)) • P i j := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        simp_rw [← Finset.sum_smul]
        rw [Finset.sum_congr rfl (fun m _ ↦ (Finset.mul_sum _ _ _).symm), ← Finset.sum_mul,
          sum_leftWeight_mul_cubicBernstein, sum_leftWeight_mul_cubicBernstein]

private lemma adjacentC0_iff_ctrl {P Q : Fin 4 → Fin 4 → E} :
    AdjacentC0 P Q ↔ ∀ i : Fin 4, P i 0 = Q i 0 := by
  rw [adjacentC0_iff_eval]
  refine ⟨fun h i ↦ ?_, fun h u ↦ ?_⟩
  · have hlin : ∀ u : ℝ, ∑ k : Fin 4, cubicBernstein k u • (P k 0 - Q k 0) = 0 := fun u ↦ by
      have hu := h u
      simp only [bicubicPatchEval_v_zero] at hu
      simp only [smul_sub, Finset.sum_sub_distrib, hu, sub_self]
    exact sub_eq_zero.mp (cubicBernstein_linearIndependent hlin i)
  · simp only [bicubicPatchEval_v_zero]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [h i]

private lemma adjacentC1_iff_ctrl {P Q : Fin 4 → Fin 4 → E} :
    AdjacentC1 P Q ↔ AdjacentC0 P Q ∧ ∀ i : Fin 4, P i 1 - P i 0 = Q i 0 - Q i 1 := by
  rw [adjacentC1_iff_eval_and_dv, ← adjacentC0_iff_eval]
  refine and_congr_right fun _ ↦ ⟨fun hdv i ↦ ?_, fun h1 u ↦ ?_⟩
  · have hlin : ∀ u : ℝ,
        ∑ k : Fin 4, cubicBernstein k u • ((P k 1 - P k 0) - (Q k 0 - Q k 1)) = 0 := by
      intro u
      have hu := congrArg ((1 / 3 : ℝ) • ·) (hdv u)
      simp only [bicubicPatchDv_zero, smul_neg, smul_smul,
        show (1 / 3 : ℝ) * 3 = 1 by norm_num, one_smul] at hu
      calc
        ∑ k : Fin 4, cubicBernstein k u • ((P k 1 - P k 0) - (Q k 0 - Q k 1))
          = (∑ k : Fin 4, cubicBernstein k u • (P k 1 - P k 0)) +
              (∑ k : Fin 4, cubicBernstein k u • (Q k 1 - Q k 0)) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun k _ ↦ by module
        _ = 0 := by rw [hu, neg_add_cancel]
    exact sub_eq_zero.mp (cubicBernstein_linearIndependent hlin i)
  · simp only [bicubicPatchDv_zero, ← Finset.sum_neg_distrib, ← smul_neg]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [h1 i, neg_sub]

end ControlPointExtraction

/-! ### 1. Cyclic Patch Fans around an Extraordinary Vertex (Sec. 3.1) -/

section FanDefinitions

/-- All `K` patches in a cyclic fan share the common extraordinary vertex `O` at `(0, 0)`. -/
def HasCommonOrigin {E : Type*} {K : ℕ} (P : ZMod K → Fin 4 → Fin 4 → E) (O : E) : Prop :=
  ∀ k : ZMod K, P k 0 0 = O

@[simp]
theorem hasCommonOrigin_iff {E : Type*} {K : ℕ} (P : ZMod K → Fin 4 → Fin 4 → E) (O : E) :
    HasCommonOrigin P O ↔ ∀ k : ZMod K, P k 0 0 = O :=
  Iff.rfl

variable {E : Type*} [AddCommGroup E]

/-- Cross-boundary `C^1` stitching along the `v = 0` edge at all interior indices `i ≠ 0`,
leaving the `i = 0` corner at the extraordinary vertex unconstrained. -/
def AdjacentC1ExceptOrigin (P Q : Fin 4 → Fin 4 → E) : Prop :=
  AdjacentC0 P Q ∧ ∀ i : Fin 4, i ≠ 0 → P i 1 - P i 0 = Q i 0 - Q i 1

@[simp]
theorem adjacentC1ExceptOrigin_iff (P Q : Fin 4 → Fin 4 → E) :
    AdjacentC1ExceptOrigin P Q ↔
      AdjacentC0 P Q ∧ ∀ i : Fin 4, i ≠ 0 → P i 1 - P i 0 = Q i 0 - Q i 1 :=
  Iff.rfl

/-- Full `C^1` stitching across all spoke edges of a cyclic `K`-patch fan, including `i = 0`
at the extraordinary vertex as demanded in Sec. 3.1. -/
def FanEdgeC1 {K : ℕ} (P : ZMod K → Fin 4 → Fin 4 → E) : Prop :=
  ∀ k : ZMod K, AdjacentC1 (fun i j ↦ P k j i) (P (k + 1))

@[simp]
theorem fanEdgeC1_iff {K : ℕ} (P : ZMod K → Fin 4 → Fin 4 → E) :
    FanEdgeC1 P ↔ ∀ k : ZMod K, AdjacentC1 (fun i j ↦ P k j i) (P (k + 1)) :=
  Iff.rfl

/-- Interior spoke `C^1` stitching (`C^0` at `i = 0, 1, 2, 3` and `C^1` at `i = 1, 2, 3`), which
holds around general `K`-valent extraordinary vertices. -/
def FanEdgeInteriorC1 {K : ℕ} (P : ZMod K → Fin 4 → Fin 4 → E) : Prop :=
  ∀ k : ZMod K, AdjacentC1ExceptOrigin (fun i j ↦ P k j i) (P (k + 1))

@[simp]
theorem fanEdgeInteriorC1_iff {K : ℕ} (P : ZMod K → Fin 4 → Fin 4 → E) :
    FanEdgeInteriorC1 P ↔
      ∀ k : ZMod K, AdjacentC1ExceptOrigin (fun i j ↦ P k j i) (P (k + 1)) :=
  Iff.rfl

variable [Module ℝ E]

/-- Full `FanEdgeC1` implies `FanEdgeInteriorC1`. -/
theorem FanEdgeC1.fanEdgeInteriorC1 {K : ℕ} {P : ZMod K → Fin 4 → Fin 4 → E}
    (h : FanEdgeC1 P) : FanEdgeInteriorC1 P := fun k ↦
  let hk := adjacentC1_iff_ctrl.mp (h k)
  ⟨hk.1, fun i _ ↦ hk.2 i⟩

/-- Along a `FanEdgeInteriorC1` spoke, `P k 0 1` is the midpoint of `P k 1 1` and
`P (k + 1) 1 1`. -/
theorem fanEdgeInteriorC1_corner_midpoint {K : ℕ} {P : ZMod K → Fin 4 → Fin 4 → E}
    (h : FanEdgeInteriorC1 P) (k : ZMod K) :
    P k 0 1 = (1 / 2 : ℝ) • (P k 1 1 + P (k + 1) 1 1) := by
  obtain ⟨hc0, hc1⟩ := h k
  have h01 : P k 0 1 = P (k + 1) 1 0 := adjacentC0_iff_ctrl.mp hc0 1
  have h11 : P k 1 1 - P k 0 1 = P (k + 1) 1 0 - P (k + 1) 1 1 := hc1 1 (by decide)
  rw [← h01] at h11
  have h2 : (2 : ℝ) • P k 0 1 = P k 1 1 + P (k + 1) 1 1 := by
    calc
      (2 : ℝ) • P k 0 1 = (P k 0 1 - P (k + 1) 1 1) + P k 0 1 + P (k + 1) 1 1 := by module
      _ = (P k 1 1 - P k 0 1) + P k 0 1 + P (k + 1) 1 1 := by rw [← h11]
      _ = P k 1 1 + P (k + 1) 1 1 := by module
  have hs := congrArg ((1 / 2 : ℝ) • ·) h2
  rwa [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at hs

/-- Along a `FanEdgeInteriorC1` spoke, `P k 1 0` is the midpoint of `P (k - 1) 1 1` and
`P k 1 1`. -/
theorem fanEdgeInteriorC1_corner_prev_midpoint {K : ℕ} {P : ZMod K → Fin 4 → Fin 4 → E}
    (h : FanEdgeInteriorC1 P) (k : ZMod K) :
    P k 1 0 = (1 / 2 : ℝ) • (P (k - 1) 1 1 + P k 1 1) := by
  have h01 := adjacentC0_iff_ctrl.mp (h (k - 1)).1 1
  rw [sub_add_cancel] at h01
  rw [← h01, fanEdgeInteriorC1_corner_midpoint h (k - 1), sub_add_cancel]

/-- Sec. 3.1 (`article.tex:359`): full `FanEdgeC1` around `0` forces every four consecutive
inner corners `V k := P k 1 1` to sum to `0`. -/
theorem sec31_four_sum_of_fanEdgeC1 {K : ℕ} {P : ZMod K → Fin 4 → Fin 4 → E}
    (hO : HasCommonOrigin P 0) (hfan : FanEdgeC1 P) (k : ZMod K) :
    P k 1 1 + P (k + 1) 1 1 + P (k + 2) 1 1 + P (k + 3) 1 1 = 0 := by
  have hint := hfan.fanEdgeInteriorC1
  have hk1 := (adjacentC1_iff_ctrl.mp (hfan (k + 1))).2 0
  rw [hO (k + 1), hO ((k + 1) + 1), sub_zero, zero_sub] at hk1
  have hL : P (k + 1) 1 0 = (1 / 2 : ℝ) • (P k 1 1 + P (k + 1) 1 1) := by
    rw [fanEdgeInteriorC1_corner_prev_midpoint hint (k + 1), add_sub_cancel_right]
  have hR : P ((k + 1) + 1) 0 1 = (1 / 2 : ℝ) • (P (k + 2) 1 1 + P (k + 3) 1 1) := by
    rw [fanEdgeInteriorC1_corner_midpoint hint ((k + 1) + 1)]
    congr 2 <;> ring_nf
  rw [hL, hR] at hk1
  have hsum : (1 / 2 : ℝ) • (P k 1 1 + P (k + 1) 1 1 + P (k + 2) 1 1 + P (k + 3) 1 1) = 0 := by
    calc
      (1 / 2 : ℝ) • (P k 1 1 + P (k + 1) 1 1 + P (k + 2) 1 1 + P (k + 3) 1 1)
        = (1 / 2 : ℝ) • (P k 1 1 + P (k + 1) 1 1) +
            (1 / 2 : ℝ) • (P (k + 2) 1 1 + P (k + 3) 1 1) := by module
      _ = 0 := by rw [hk1]; module
  have h2 := congrArg ((2 : ℝ) • ·) hsum
  rwa [smul_zero, smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul] at h2

/-- Shifted version of `sec31_four_sum_of_fanEdgeC1` for an arbitrary common origin `O`:
`O = (1/4) • (V k + V (k+1) + V (k+2) + V (k+3))`. -/
theorem sec31_four_sum_of_fanEdgeC1_vertex {K : ℕ} {P : ZMod K → Fin 4 → Fin 4 → E} {O : E}
    (hO : HasCommonOrigin P O) (hfan : FanEdgeC1 P) (k : ZMod K) :
    (1 / 4 : ℝ) • (P k 1 1 + P (k + 1) 1 1 + P (k + 2) 1 1 + P (k + 3) 1 1) = O := by
  let Q : ZMod K → Fin 4 → Fin 4 → E := fun j i m ↦ P j i m - O
  have hQfan : FanEdgeC1 Q := fun j ↦
    let hj := adjacentC1_iff_ctrl.mp (hfan j)
    adjacentC1_iff_ctrl.mpr
      ⟨adjacentC0_iff_ctrl.mpr fun i ↦ by simp [Q, adjacentC0_iff_ctrl.mp hj.1 i],
       fun i ↦ by simp only [Q, sub_sub_sub_cancel_right]; exact hj.2 i⟩
  have h4 := sec31_four_sum_of_fanEdgeC1 (fun j ↦ by simp [Q, hO j]) hQfan k
  have h4' : P k 1 1 + P (k + 1) 1 1 + P (k + 2) 1 1 + P (k + 3) 1 1 = (4 : ℝ) • O := by
    have hstep := congrArg (· + (4 : ℝ) • O) h4
    calc
      P k 1 1 + P (k + 1) 1 1 + P (k + 2) 1 1 + P (k + 3) 1 1
        = (Q k 1 1 + Q (k + 1) 1 1 + Q (k + 2) 1 1 + Q (k + 3) 1 1) + (4 : ℝ) • O := by
          simp only [Q]; module
      _ = (4 : ℝ) • O := by rw [hstep, zero_add]
  rw [h4', smul_smul, show (1 / 4 : ℝ) * 4 = 1 by norm_num, one_smul]

end FanDefinitions

/-!
### 2. Sec. 3.1 Linear System, Even-Valence Counterexamples, Sharp Repair & `K = 4` Construction
-/

section Sec31System

/-- The Sec. 3.1 four-term cyclic linear system `V k + V (k+1) + V (k+2) + V (k+3) = 0`. -/
def Sec31FourSumZero {E : Type*} [AddCommGroup E] {K : ℕ} (V : ZMod K → E) : Prop :=
  ∀ k : ZMod K, V k + V (k + 1) + V (k + 2) + V (k + 3) = 0

@[simp]
theorem sec31FourSumZero_iff {E : Type*} [AddCommGroup E] {K : ℕ} (V : ZMod K → E) :
    Sec31FourSumZero V ↔ ∀ k : ZMod K, V k + V (k + 1) + V (k + 2) + V (k + 3) = 0 :=
  Iff.rfl

/-- Any solution of `Sec31FourSumZero` is 4-periodic: `V (k + 4) = V k`. -/
theorem sec31FourSumZero_four_periodic {E : Type*} [AddCommGroup E] {K : ℕ}
    {V : ZMod K → E} (h : Sec31FourSumZero V) (k : ZMod K) : V (k + 4) = V k := by
  have hk := h k
  have hk1 := h (k + 1)
  rw [show (k + 1) + 1 = k + 2 by ring, show (k + 1) + 2 = k + 3 by ring,
    show (k + 1) + 3 = k + 4 by ring] at hk1
  exact sub_eq_zero.mp <| by
    calc
      V (k + 4) - V k
        = (V (k + 1) + V (k + 2) + V (k + 3) + V (k + 4)) -
            (V k + V (k + 1) + V (k + 2) + V (k + 3)) := by abel
      _ = 0 := by rw [hk1, hk, sub_self]

private lemma sec31FourSumZero_add_four_mul {E : Type*} [AddCommGroup E] {K : ℕ}
    {V : ZMod K → E} (h : Sec31FourSumZero V) :
    ∀ (n : ℕ) (k : ZMod K), V (k + ((4 * n : ℕ) : ZMod K)) = V k
  | 0, k => by simp
  | n + 1, k => by
    rw [show k + ((4 * (n + 1) : ℕ) : ZMod K) = (k + ((4 * n : ℕ) : ZMod K)) + 4 by
      push_cast; ring, sec31FourSumZero_four_periodic h, sec31FourSumZero_add_four_mul h n k]

/-- For odd `K` (over a real vector space), the only solution to `Sec31FourSumZero` is `0`. -/
theorem sec31FourSumZero_eq_zero_of_odd {E : Type*} [AddCommGroup E] [Module ℝ E] {K : ℕ}
    (hK : Odd K) {V : ZMod K → E} (h : Sec31FourSumZero V) (k : ZMod K) : V k = 0 := by
  cases K with
  | zero => exact absurd hK (by decide)
  | succ n =>
    have hKcast : ((n + 1 : ℕ) : ZMod (n + 1)) = 0 :=
      Fin.ext (by change (n + 1) % (n + 1) = 0; simp)
    have hm : ∃ m : ℕ, ((4 * m : ℕ) : ZMod (n + 1)) = 1 := by
      obtain ⟨j, _⟩ := hK
      rcases Nat.even_or_odd j with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · refine ⟨3 * t + 1, ?_⟩
        rw [show 4 * (3 * t + 1) = 3 * (n + 1) + 1 by omega, Nat.cast_add, Nat.cast_mul,
          hKcast, mul_zero, zero_add, Nat.cast_one]
      · refine ⟨t + 1, ?_⟩
        rw [show 4 * (t + 1) = (n + 1) + 1 by omega, Nat.cast_add, hKcast, zero_add,
          Nat.cast_one]
    obtain ⟨m, hm⟩ := hm
    have hstep : ∀ x : ZMod (n + 1), V (x + 1) = V x := fun x ↦ by
      rw [← hm, sec31FourSumZero_add_four_mul h m x]
    have hnat : ∀ r : ℕ, V (r : ZMod (n + 1)) = V 0 := fun r ↦ by
      induction r with
      | zero => simp
      | succ r ih => rw [Nat.cast_add, Nat.cast_one, hstep, ih]
    have hconst : ∀ x : ZMod (n + 1), V x = V 0 := fun x ↦ by
      have hx : x = ((x.val : ℕ) : ZMod (n + 1)) :=
        Fin.ext (by change x.val = x.val % (n + 1); exact (Nat.mod_eq_of_lt x.isLt).symm)
      rw [hx]; exact hnat x.val
    have h4 : (4 : ℝ) • V 0 = 0 := by
      have hk := h 0
      rw [hconst 0, hconst (0 + 1), hconst (0 + 2), hconst (0 + 3)] at hk
      calc (4 : ℝ) • V 0 = V 0 + V 0 + V 0 + V 0 := by module
      _ = 0 := hk
    have h0 := congrArg ((1 / 4 : ℝ) • ·) h4
    rw [smul_zero, smul_smul, show (1 / 4 : ℝ) * 4 = 1 by norm_num, one_smul] at h0
    rw [hconst k, h0]

private def altSixInt (k : ZMod 6) : ℤ := if k.val % 2 = 0 then 1 else -1

private lemma altSixInt_ok :
    (∀ k : ZMod 6, altSixInt k + altSixInt (k + 1) + altSixInt (k + 2) + altSixInt (k + 3) = 0) ∧
    (∀ k : ZMod 6, altSixInt k ≠ 0) := by
  decide

/-- Counterexample (`article.tex:360`): at `K = 6`, `V k := (-1)^k` is an everywhere-nonzero
solution to `Sec31FourSumZero`, refuting the paper's claim that nonzero solutions occur only
for `K = 4`. -/
theorem sec31_nonzero_solution_at_six :
    ∃ V : ZMod 6 → ℝ, Sec31FourSumZero V ∧ ∀ k : ZMod 6, V k ≠ 0 :=
  ⟨fun k ↦ (altSixInt k : ℝ),
    fun k ↦ by dsimp only; exact_mod_cast altSixInt_ok.1 k,
    fun k ↦ by dsimp only; exact_mod_cast altSixInt_ok.2 k⟩

/-- Top-level negation disproof of Sec. 3.1 (`article.tex:360`): without injectivity of `V`,
`Sec31FourSumZero V` with everywhere-nonzero vertices does not force `K = 4` among `K ≥ 3`. -/
theorem sec31_not_unique_four :
    ¬ (∀ (K : ℕ) (_hK : 3 ≤ K) (V : ZMod K → ℝ),
      Sec31FourSumZero V → (∀ k : ZMod K, V k ≠ 0) → K = 4) := by
  intro h
  obtain ⟨V, hsum, hnz⟩ := sec31_nonzero_solution_at_six
  exact absurd (h 6 (by decide) V hsum hnz) (by decide)

private def eightInt (k : ZMod 8) (j : Fin 2) : ℤ :=
  match k.val % 4, j.val with
  | 0, 0 => 1 | 1, 1 => 1 | 2, 0 => -1 | 3, 1 => -1 | _, _ => 0

private lemma eightInt_ok :
    (∀ (k : ZMod 8) (j : Fin 2),
      eightInt k j + eightInt (k + 1) j + eightInt (k + 2) j + eightInt (k + 3) j = 0) ∧
    (∀ k : ZMod 8, eightInt k 0 ≠ 0 ∨ eightInt k 1 ≠ 0) ∧
    (∀ k : ZMod 8,
      eightInt k 0 + eightInt (k + 1) 0 ≠ 0 ∨ eightInt k 1 + eightInt (k + 1) 1 ≠ 0) := by
  decide

/-- Explicit 4-periodic 8-valent ring `(1,0), (0,1), (-1,0), (0,-1), ...` in `ℝ²`. -/
noncomputable def fourPeriodicEightRing (k : ZMod 8) (j : Fin 2) : ℝ :=
  match k.val % 4, j.val with
  | 0, 0 => 1 | 1, 1 => 1 | 2, 0 => -1 | 3, 1 => -1 | _, _ => 0

theorem fourPeriodicEightRing_apply (k : ZMod 8) (j : Fin 2) :
    fourPeriodicEightRing k j =
      match k.val % 4, j.val with
      | 0, 0 => 1 | 1, 1 => 1 | 2, 0 => -1 | 3, 1 => -1 | _, _ => 0 := by
  rfl

private lemma fourPeriodicEightRing_eq_int (k : ZMod 8) (j : Fin 2) :
    fourPeriodicEightRing k j = (eightInt k j : ℝ) := by
  fin_cases k <;> fin_cases j <;> norm_num [fourPeriodicEightRing, eightInt]

/-- Canonical cyclic `K`-patch fan built from a 1-ring `V : ZMod K → E`:
it always has common origin `0`, inner corners `V k`, and `FanEdgeInteriorC1`; it satisfies
full `FanEdgeC1` whenever `Sec31FourSumZero V` holds. -/
noncomputable def cyclicFanFromFourSum {E : Type*} [AddCommGroup E] [Module ℝ E] {K : ℕ}
    (V : ZMod K → E) (k : ZMod K) (i j : Fin 4) : E :=
  if i = 0 then (j.val : ℝ) • ((1 / 2 : ℝ) • (V k + V (k + 1)))
  else if j = 0 then (i.val : ℝ) • ((1 / 2 : ℝ) • (V (k - 1) + V k))
  else ((i.val : ℝ) * (j.val : ℝ)) • V k

theorem cyclicFanFromFourSum_apply {E : Type*} [AddCommGroup E] [Module ℝ E] {K : ℕ}
    (V : ZMod K → E) (k : ZMod K) (i j : Fin 4) :
    cyclicFanFromFourSum V k i j =
      if i = 0 then (j.val : ℝ) • ((1 / 2 : ℝ) • (V k + V (k + 1)))
      else if j = 0 then (i.val : ℝ) • ((1 / 2 : ℝ) • (V (k - 1) + V k))
      else ((i.val : ℝ) * (j.val : ℝ)) • V k := by
  rfl

theorem cyclicFanFromFourSum_origin {E : Type*} [AddCommGroup E] [Module ℝ E] {K : ℕ}
    (V : ZMod K → E) : HasCommonOrigin (cyclicFanFromFourSum V) 0 := fun k ↦ by
  simp [cyclicFanFromFourSum]

theorem cyclicFanFromFourSum_corner {E : Type*} [AddCommGroup E] [Module ℝ E] {K : ℕ}
    (V : ZMod K → E) (k : ZMod K) : cyclicFanFromFourSum V k 1 1 = V k := by
  simp [cyclicFanFromFourSum]

theorem cyclicFanFromFourSum_fanEdgeInteriorC1 {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : ℕ} (V : ZMod K → E) : FanEdgeInteriorC1 (cyclicFanFromFourSum V) := by
  intro k
  refine ⟨adjacentC0_iff_ctrl.mpr fun i ↦ ?_, fun i hi ↦ ?_⟩
  · fin_cases i <;> simp [cyclicFanFromFourSum]
  · fin_cases i
    · exact absurd rfl hi
    all_goals simp [cyclicFanFromFourSum]; module

theorem cyclicFanFromFourSum_fanEdgeC1 {E : Type*} [AddCommGroup E] [Module ℝ E] {K : ℕ}
    {V : ZMod K → E} (h : Sec31FourSumZero V) : FanEdgeC1 (cyclicFanFromFourSum V) := by
  intro k
  refine adjacentC1_iff_ctrl.mpr ⟨(cyclicFanFromFourSum_fanEdgeInteriorC1 V k).1, fun i ↦ ?_⟩
  rcases eq_or_ne i 0 with rfl | hi
  · simp only [cyclicFanFromFourSum, ↓reduceIte, Fin.val_zero, Nat.cast_zero, zero_smul,
      sub_zero, zero_sub, Fin.val_one, Nat.cast_one, one_smul]
    split_ifs with h10
    · exact absurd h10 (by decide)
    · have hk := h (k - 1)
      rw [show (k - 1) + 1 = k by ring, show (k - 1) + 2 = k + 1 by ring,
        show (k - 1) + 3 = k + 2 by ring] at hk
      have hsum : V (k - 1) + V k + (V (k + 1) + V (k + 2)) = 0 := by
        simpa only [add_assoc] using hk
      have hs := congrArg ((1 / 2 : ℝ) • ·) (eq_neg_of_add_eq_zero_left hsum)
      rw [smul_neg] at hs
      simpa only [add_assoc, one_add_one_eq_two] using hs
  · exact (cyclicFanFromFourSum_fanEdgeInteriorC1 V k).2 i hi

/-- Explicit 8-patch `FanEdgeC1` fan extending `fourPeriodicEightRing`. -/
noncomputable def fourPeriodicEightFan : ZMod 8 → Fin 4 → Fin 4 → (Fin 2 → ℝ) :=
  cyclicFanFromFourSum fourPeriodicEightRing

theorem fourPeriodicEightFan_def :
    fourPeriodicEightFan = cyclicFanFromFourSum fourPeriodicEightRing := by
  rfl

/-- Counterexample (`article.tex:360`): at `K = 8`, `fourPeriodicEightRing` satisfies
`Sec31FourSumZero` with every vertex `V k ≠ 0` and every midpoint `(1/2)•(V k + V (k+1)) ≠ 0`,
and extends explicitly to an 8-patch `FanEdgeC1` fan `fourPeriodicEightFan`. -/
theorem sec31_nonzero_distinct_midpoints_at_eight :
    Sec31FourSumZero fourPeriodicEightRing ∧
    (∀ k : ZMod 8, fourPeriodicEightRing k ≠ 0 ∧
      (1 / 2 : ℝ) • (fourPeriodicEightRing k + fourPeriodicEightRing (k + 1)) ≠ 0) ∧
    HasCommonOrigin fourPeriodicEightFan 0 ∧
    FanEdgeC1 fourPeriodicEightFan ∧
    (∀ k : ZMod 8, fourPeriodicEightFan k 1 1 = fourPeriodicEightRing k) := by
  have hsum : Sec31FourSumZero fourPeriodicEightRing := fun k ↦ by
    ext j
    simp only [Pi.add_apply, Pi.zero_apply, fourPeriodicEightRing_eq_int]
    exact_mod_cast eightInt_ok.1 k j
  have hnz : ∀ k : ZMod 8, fourPeriodicEightRing k ≠ 0 ∧
      (1 / 2 : ℝ) • (fourPeriodicEightRing k + fourPeriodicEightRing (k + 1)) ≠ 0 := by
    intro k
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h' : ∀ j : Fin 2, (eightInt k j : ℝ) = 0 := fun j ↦ by
        rw [← fourPeriodicEightRing_eq_int]; exact congrFun h j
      rcases eightInt_ok.2.1 k with h0 | h1
      · exact h0 (by exact_mod_cast h' 0)
      · exact h1 (by exact_mod_cast h' 1)
    · have h' : ∀ j : Fin 2, (eightInt k j + eightInt (k + 1) j : ℝ) = 0 := fun j ↦ by
        have h2 := congrFun (congrArg ((2 : ℝ) • ·) h) j
        simp only [smul_zero, smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul,
          Pi.add_apply, Pi.zero_apply, fourPeriodicEightRing_eq_int] at h2
        exact_mod_cast h2
      rcases eightInt_ok.2.2 k with h0 | h1
      · exact h0 (by exact_mod_cast h' 0)
      · exact h1 (by exact_mod_cast h' 1)
  exact ⟨hsum, hnz, cyclicFanFromFourSum_origin fourPeriodicEightRing,
    cyclicFanFromFourSum_fanEdgeC1 hsum, cyclicFanFromFourSum_corner fourPeriodicEightRing⟩

/-- Sharp repair of Sec. 3.1 (`article.tex:360`): when `K ≥ 3` and `V` is injective (all
inner corners are distinct), `Sec31FourSumZero V` forces `K = 4`. -/
theorem sec31_unique_four_of_injective {E : Type*} [AddCommGroup E] {K : ℕ} (hK : 3 ≤ K)
    {V : ZMod K → E} (hsum : Sec31FourSumZero V) (hinj : Function.Injective V) : K = 4 := by
  have h4 : (4 : ZMod K) = 0 := by
    simpa only [zero_add] using hinj (sec31FourSumZero_four_periodic hsum 0)
  rcases Nat.lt_trichotomy K 4 with hlt | rfl | hgt
  · have h3 : K = 3 := by omega
    subst h3
    exact absurd h4 (by decide)
  · rfl
  · exfalso
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, K = m + 4 + 1 := ⟨K - 5, by omega⟩
    have h4val : (4 : Fin (m + 4 + 1)).val = (0 : Fin (m + 4 + 1)).val := congrArg Fin.val h4
    change 4 % (m + 4 + 1) = 0 at h4val
    rw [Nat.mod_eq_of_lt (by omega)] at h4val
    omega

private lemma sum_zmod4 {E : Type*} [AddCommGroup E] (f : ZMod 4 → E) :
    ∑ k : ZMod 4, f k = f 0 + f 1 + f 2 + f 3 := by
  have hu : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc, add_assoc]

private lemma sec31FourSumZero_of_sum_four_eq_zero {E : Type*} [AddCommGroup E]
    {V : ZMod 4 → E} (hsum : ∑ k : ZMod 4, V k = 0) : Sec31FourSumZero V := by
  rw [sum_zmod4] at hsum
  intro k
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by revert k; decide
  rcases hk with rfl | rfl | rfl | rfl
  · exact hsum
  · rw [show (1 : ZMod 4) + 1 = 2 from rfl, show (1 : ZMod 4) + 2 = 3 from rfl,
      show (1 : ZMod 4) + 3 = 0 from rfl, ← hsum]; abel
  · rw [show (2 : ZMod 4) + 1 = 3 from rfl, show (2 : ZMod 4) + 2 = 0 from rfl,
      show (2 : ZMod 4) + 3 = 1 from rfl, ← hsum]; abel
  · rw [show (3 : ZMod 4) + 1 = 0 from rfl, show (3 : ZMod 4) + 2 = 1 from rfl,
      show (3 : ZMod 4) + 3 = 2 from rfl, ← hsum]; abel

/-- Positive `K = 4` construction from a zero-sum 4-ring: any `V : ZMod 4 → E` with
`∑ k, V k = 0` yields a `FanEdgeC1` fan with common origin `0` and `P k 1 1 = V k`. -/
theorem sec31_four_patch_fan_of_sum_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (V : ZMod 4 → E) (hsum : ∑ k : ZMod 4, V k = 0) :
    ∃ P : ZMod 4 → Fin 4 → Fin 4 → E,
      HasCommonOrigin P 0 ∧ FanEdgeC1 P ∧ ∀ k : ZMod 4, P k 1 1 = V k :=
  ⟨cyclicFanFromFourSum V, cyclicFanFromFourSum_origin V,
    cyclicFanFromFourSum_fanEdgeC1 (sec31FourSumZero_of_sum_four_eq_zero hsum),
    cyclicFanFromFourSum_corner V⟩

/-- Positive `K = 4` construction (`article.tex:360`): given any four corner positions
`W : ZMod 4 → E`, setting `O := (1 / 4 : ℝ) • ∑ k : ZMod 4, W k` constructs a full 4-patch
`FanEdgeC1` fan with common origin `O` and `P k 1 1 = W k`. -/
theorem sec31_four_patch_fan {E : Type*} [AddCommGroup E] [Module ℝ E] (W : ZMod 4 → E) :
    let O : E := (1 / 4 : ℝ) • ∑ k : ZMod 4, W k
    ∃ P : ZMod 4 → Fin 4 → Fin 4 → E,
      HasCommonOrigin P O ∧ FanEdgeC1 P ∧ ∀ k : ZMod 4, P k 1 1 = W k := by
  intro O
  let V : ZMod 4 → E := fun k ↦ W k - O
  have hsum : ∑ k : ZMod 4, V k = 0 := by
    simp only [V, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card]
    have h4O : (4 : ℝ) • O = ∑ k : ZMod 4, W k := by
      dsimp only [O]
      rw [smul_smul, show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, one_smul]
    rw [← Nat.cast_smul_eq_nsmul ℝ 4 O, Nat.cast_ofNat, h4O, sub_self]
  obtain ⟨Q, hQO, hQfan, hQV⟩ := sec31_four_patch_fan_of_sum_zero V hsum
  refine ⟨fun k i j ↦ O + Q k i j, fun k ↦ by simp [hQO k], fun k ↦ ?_, fun k ↦ by simp [hQV k, V]⟩
  have hk := adjacentC1_iff_ctrl.mp (hQfan k)
  exact adjacentC1_iff_ctrl.mpr
    ⟨adjacentC0_iff_ctrl.mpr fun i ↦ by simp [adjacentC0_iff_ctrl.mp hk.1 i],
     fun i ↦ by simp only [add_sub_add_left_eq_sub]; exact hk.2 i⟩

end Sec31System

/-! ### 3. Sec. 3.2 Planar `G^1` Preservation -/

section Sec32Planar

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Tangent-plane configuration at `0` (`article.tex:369`): the extraordinary vertex is `0` and
the three adjacent ring vertices `(1,0)`, `(0,1)`, `(1,1)` lie in the plane `S`. -/
def InPlaneAtOrigin (S : Submodule ℝ E) (P : Fin 4 → Fin 4 → E) : Prop :=
  P 0 0 = 0 ∧ P 1 0 ∈ S ∧ P 0 1 ∈ S ∧ P 1 1 ∈ S

@[simp]
theorem inPlaneAtOrigin_iff (S : Submodule ℝ E) (P : Fin 4 → Fin 4 → E) :
    InPlaneAtOrigin S P ↔ P 0 0 = 0 ∧ P 1 0 ∈ S ∧ P 0 1 ∈ S ∧ P 1 1 ∈ S :=
  Iff.rfl

/-- Sec. 3.2 (`article.tex:397`): standard de Casteljau subdivision at `(0, 0)` preserves
`InPlaneAtOrigin S`. -/
theorem dc_preserves_inPlaneAtOrigin {S : Submodule ℝ E} {P : Fin 4 → Fin 4 → E}
    (h : InPlaneAtOrigin S P) : InPlaneAtOrigin S (deCasteljauSubpatch P 0 0) := by
  rcases h with ⟨h00, h10, h01, h11⟩
  rw [deCasteljauSubpatch_zero_zero_eq]
  refine ⟨by simp [leftWeight, h00], ?_, ?_, ?_⟩
  · dsimp only
    rw [show (∑ i : Fin 4, ∑ j : Fin 4, (leftWeight 1 i * leftWeight 0 j) • P i j) =
        (1 / 2 : ℝ) • P 1 0 by simp [Fin.sum_univ_four, leftWeight, h00]]
    exact S.smul_mem (1 / 2) h10
  · dsimp only
    rw [show (∑ i : Fin 4, ∑ j : Fin 4, (leftWeight 0 i * leftWeight 1 j) • P i j) =
        (1 / 2 : ℝ) • P 0 1 by simp [Fin.sum_univ_four, leftWeight, h00]]
    exact S.smul_mem (1 / 2) h01
  · dsimp only
    rw [show (∑ i : Fin 4, ∑ j : Fin 4, (leftWeight 1 i * leftWeight 1 j) • P i j) =
        (1 / 4 : ℝ) • (P 1 0 + P 0 1 + P 1 1) by
      simp [Fin.sum_univ_four, leftWeight, h00]; module]
    exact S.smul_mem (1 / 4) (S.add_mem (S.add_mem h10 h01) h11)

end Sec32Planar

/-! ### 4. Sec. 3.3 Unbroken Line Property, 5-Valent Failure & Boundary Propagation -/

section Sec33UnbrokenLine

/-- One-step standard de Casteljau image of inner corner `V k` (`article.tex:430–431`). -/
noncomputable def dcStepDiag {E : Type*} [AddCommGroup E] [Module ℝ E] {K : ℕ}
    (V : ZMod K → E) (k : ZMod K) : E :=
  (1 / 2 : ℝ) • V k + (1 / 8 : ℝ) • (V (k - 1) + V (k + 1))

@[simp]
theorem dcStepDiag_apply {E : Type*} [AddCommGroup E] [Module ℝ E] {K : ℕ}
    (V : ZMod K → E) (k : ZMod K) :
    dcStepDiag V k = (1 / 2 : ℝ) • V k + (1 / 8 : ℝ) • (V (k - 1) + V (k + 1)) := by
  rfl

/-- One-step standard de Casteljau image of spoke midpoint `(V k + V (k+1)) / 2`. -/
noncomputable def dcStepEdgeMid {E : Type*} [AddCommGroup E] [Module ℝ E] {K : ℕ}
    (V : ZMod K → E) (k : ZMod K) : E :=
  (1 / 4 : ℝ) • (V k + V (k + 1))

@[simp]
theorem dcStepEdgeMid_apply {E : Type*} [AddCommGroup E] [Module ℝ E] {K : ℕ}
    (V : ZMod K → E) (k : ZMod K) :
    dcStepEdgeMid V k = (1 / 4 : ℝ) • (V k + V (k + 1)) := by
  rfl

/-- Under `HasCommonOrigin P 0` and `FanEdgeInteriorC1 P`, the subdivided corner ring of
`deCasteljauSubpatch (P k) 0 0` is given explicitly by `dcStepDiag` and `dcStepEdgeMid`. -/
theorem deCasteljauSubpatch_corner_ring_eq {E : Type*} [AddCommGroup E] [Module ℝ E] {K : ℕ}
    {P : ZMod K → Fin 4 → Fin 4 → E} (hO : HasCommonOrigin P 0) (hfan : FanEdgeInteriorC1 P)
    (k : ZMod K) :
    (deCasteljauSubpatch (P k) 0 0) 0 0 = 0 ∧
    (deCasteljauSubpatch (P k) 0 0) 1 1 = dcStepDiag (fun j ↦ P j 1 1) k ∧
    (deCasteljauSubpatch (P k) 0 0) 0 1 = dcStepEdgeMid (fun j ↦ P j 1 1) k ∧
    (deCasteljauSubpatch (P k) 0 0) 1 0 = dcStepEdgeMid (fun j ↦ P j 1 1) (k - 1) := by
  rw [deCasteljauSubpatch_zero_zero_eq]
  have h01 := fanEdgeInteriorC1_corner_midpoint hfan k
  have h10 := fanEdgeInteriorC1_corner_prev_midpoint hfan k
  refine ⟨by simp [leftWeight, hO k],
    by simp [Fin.sum_univ_four, leftWeight, hO k, h01, h10]; module,
    by simp [Fin.sum_univ_four, leftWeight, hO k, h01]; module,
    by simp [Fin.sum_univ_four, leftWeight, hO k, h10]; module⟩

/-- Exact unbroken-line residual under one step of standard de Casteljau subdivision
(`article.tex:430–431`). -/
theorem dc_unbrokenLine_residual {E : Type*} [AddCommGroup E] [Module ℝ E] {K : ℕ}
    (V : ZMod K → E) (k : ZMod K) :
    (1 / 2 : ℝ) • (dcStepDiag V k + dcStepDiag V (k + 1)) - dcStepEdgeMid V k =
      (1 / 16 : ℝ) • (V (k - 1) + V k + V (k + 1) + V (k + 2)) := by
  simp only [dcStepDiag_apply, dcStepEdgeMid_apply,
    show (k + 1) - 1 = k by ring, show (k + 1) + 1 = k + 2 by ring]
  module

/-- The `C^1` unbroken-line property: each spoke point `B' k` is the midpoint of `V' k` and
`V' (k + 1)`. -/
def UnbrokenLineC1 {E : Type*} [AddCommGroup E] [Module ℝ E] {K : ℕ}
    (V' B' : ZMod K → E) : Prop :=
  ∀ k : ZMod K, B' k = (1 / 2 : ℝ) • (V' k + V' (k + 1))

@[simp]
theorem unbrokenLineC1_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {K : ℕ}
    (V' B' : ZMod K → E) :
    UnbrokenLineC1 V' B' ↔ ∀ k : ZMod K, B' k = (1 / 2 : ℝ) • (V' k + V' (k + 1)) :=
  Iff.rfl

/-- Determinant (2D cross product) `u₀ v₁ - u₁ v₀` in `Fin 2 → ℝ`. -/
def det2 (u v : Fin 2 → ℝ) : ℝ := u 0 * v 1 - u 1 * v 0

@[simp]
theorem det2_apply (u v : Fin 2 → ℝ) : det2 u v = u 0 * v 1 - u 1 * v 0 := by rfl

/-- The `G^1` unbroken-line property in `ℝ²`: `B' k`, `V' k`, and `V' (k + 1)` are collinear. -/
def UnbrokenLineG1 {K : ℕ} (V' B' : ZMod K → (Fin 2 → ℝ)) : Prop :=
  ∀ k : ZMod K, det2 (B' k - V' k) (V' (k + 1) - V' k) = 0

@[simp]
theorem unbrokenLineG1_iff {K : ℕ} (V' B' : ZMod K → (Fin 2 → ℝ)) :
    UnbrokenLineG1 V' B' ↔ ∀ k : ZMod K, det2 (B' k - V' k) (V' (k + 1) - V' k) = 0 :=
  Iff.rfl

/-- Strict CCW convexity of a `K`-gon `V` enclosing `(0, 0)` strictly inside. -/
def StrictCCWConvexAroundOrigin {K : ℕ} (V : ZMod K → (Fin 2 → ℝ)) : Prop :=
  (∀ k : ZMod K, 0 < det2 (V k) (V (k + 1))) ∧
  (∀ k : ZMod K, 0 < det2 (V k - V (k - 1)) (V (k + 1) - V k)) ∧
  (∀ k m : ZMod K, m ≠ k → m ≠ k + 1 → 0 < det2 (V (k + 1) - V k) (V m - V k))

@[simp]
theorem strictCCWConvexAroundOrigin_iff {K : ℕ} (V : ZMod K → (Fin 2 → ℝ)) :
    StrictCCWConvexAroundOrigin V ↔
      (∀ k : ZMod K, 0 < det2 (V k) (V (k + 1))) ∧
      (∀ k : ZMod K, 0 < det2 (V k - V (k - 1)) (V (k + 1) - V k)) ∧
      (∀ k m : ZMod K, m ≠ k → m ≠ k + 1 → 0 < det2 (V (k + 1) - V k) (V m - V k)) :=
  Iff.rfl

theorem unbrokenLineG1_of_unbrokenLineC1 {K : ℕ} {V' B' : ZMod K → (Fin 2 → ℝ)}
    (h : UnbrokenLineC1 V' B') : UnbrokenLineG1 V' B' := fun k ↦ by
  rw [h k]
  simp only [det2_apply, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

theorem unbrokenLineC1_iff_sec31FourSumZero {E : Type*} [AddCommGroup E] [Module ℝ E] {K : ℕ}
    (V : ZMod K → E) :
    UnbrokenLineC1 (dcStepDiag V) (dcStepEdgeMid V) ↔ Sec31FourSumZero V := by
  constructor
  · intro h k
    have hsub := congrArg ((16 : ℝ) • ·) (dc_unbrokenLine_residual V (k + 1))
    rw [h (k + 1), sub_self, smul_zero, smul_smul,
      show (16 : ℝ) * (1 / 16 : ℝ) = 1 by norm_num, one_smul,
      show (k + 1) - 1 = k by ring, show (k + 1) + 1 = k + 2 by ring,
      show (k + 1) + 2 = k + 3 by ring] at hsub
    exact hsub.symm
  · intro h k
    have hres := dc_unbrokenLine_residual V k
    have hk := h (k - 1)
    rw [show (k - 1) + 1 = k by ring, show (k - 1) + 2 = k + 1 by ring,
      show (k - 1) + 3 = k + 2 by ring] at hk
    rw [hk, smul_zero, sub_eq_zero] at hres
    exact hres.symm

private def det2Int (u v : Fin 2 → ℤ) : ℤ := u 0 * v 1 - u 1 * v 0

private def strictCCWInt {K : ℕ} (P : ZMod K → Fin 2 → ℤ) : Prop :=
  (∀ k : ZMod K, 0 < det2Int (P k) (P (k + 1))) ∧
  (∀ k : ZMod K, 0 < det2Int (P k - P (k - 1)) (P (k + 1) - P k)) ∧
  (∀ k m : ZMod K, m ≠ k → m ≠ k + 1 → 0 < det2Int (P (k + 1) - P k) (P m - P k))

private def dcG1Res0Int {K : ℕ} (P : ZMod K → Fin 2 → ℤ) : ℤ :=
  det2Int (fun j ↦ 2 * (P 0 j + P 1 j) - (4 * P 0 j + (P (-1) j + P 1 j)))
    (fun j ↦ (4 * P 1 j + (P 0 j + P 2 j)) - (4 * P 0 j + (P (-1) j + P 1 j)))

private lemma strictCCWConvexAroundOrigin_of_int {K : ℕ} {V : ZMod K → (Fin 2 → ℝ)}
    (P : ZMod K → Fin 2 → ℤ) (hV : ∀ k j, V k j = (P k j : ℝ)) (hP : strictCCWInt P) :
    StrictCCWConvexAroundOrigin V :=
  ⟨fun k ↦ by simp only [det2_apply, hV]; exact_mod_cast hP.1 k,
   fun k ↦ by simp only [det2_apply, Pi.sub_apply, hV]; exact_mod_cast hP.2.1 k,
   fun k m hmk hmk1 ↦ by
     simp only [det2_apply, Pi.sub_apply, hV]; exact_mod_cast hP.2.2 k m hmk hmk1⟩

private lemma dcG1Res0Int_eq_zero {K : ℕ} {V : ZMod K → (Fin 2 → ℝ)}
    (P : ZMod K → Fin 2 → ℤ) (hV : ∀ k j, V k j = (P k j : ℝ))
    (hG1 : UnbrokenLineG1 (dcStepDiag V) (dcStepEdgeMid V)) : dcG1Res0Int P = 0 := by
  have h0 : 64 * det2 (dcStepEdgeMid V 0 - dcStepDiag V 0)
      (dcStepDiag V (0 + 1) - dcStepDiag V 0) = 0 := by rw [hG1 0, mul_zero]
  simp only [det2_apply, dcStepDiag_apply, dcStepEdgeMid_apply, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, zero_sub, zero_add, sub_self,
    show (1 + 1 : ZMod K) = 2 by ring, hV] at h0
  have hcast : ((dcG1Res0Int P : ℤ) : ℝ) =
      64 * (((1 / 4 : ℝ) * (P 0 0 + P 1 0) -
            ((1 / 2 : ℝ) * P 0 0 + (1 / 8 : ℝ) * (P (-1) 0 + P 1 0))) *
            ((1 / 2 : ℝ) * P 1 1 + (1 / 8 : ℝ) * (P 0 1 + P 2 1) -
              ((1 / 2 : ℝ) * P 0 1 + (1 / 8 : ℝ) * (P (-1) 1 + P 1 1))) -
          ((1 / 4 : ℝ) * (P 0 1 + P 1 1) -
            ((1 / 2 : ℝ) * P 0 1 + (1 / 8 : ℝ) * (P (-1) 1 + P 1 1))) *
            ((1 / 2 : ℝ) * P 1 0 + (1 / 8 : ℝ) * (P 0 0 + P 2 0) -
              ((1 / 2 : ℝ) * P 0 0 + (1 / 8 : ℝ) * (P (-1) 0 + P 1 0)))) := by
    dsimp [dcG1Res0Int, det2Int]; push_cast; ring
  exact_mod_cast hcast.trans h0

/-- Strict CCW convexity around the origin implies that all vertices `V k` are pairwise
distinct. -/
theorem StrictCCWConvexAroundOrigin.injective {K : ℕ} {V : ZMod K → (Fin 2 → ℝ)}
    (h : StrictCCWConvexAroundOrigin V) : Function.Injective V := by
  intro a b hab
  by_contra hne
  by_cases hba : b = a + 1
  · have hpos := h.1 a
    rw [← hba, ← hab, det2_apply] at hpos
    have hzero : V a 0 * V a 1 - V a 1 * V a 0 = 0 := by ring
    rw [hzero] at hpos
    exact lt_irrefl 0 hpos
  · have hpos := h.2.2 a b (Ne.symm hne) hba
    rw [← hab, sub_self] at hpos
    simp [det2_apply] at hpos

/-- Section 3.3 unbroken-line characterization (`article.tex:369, 430–431`): under the standing
zero-sum centroid hypothesis `∑ k : ZMod K, V k = 0` and vertex distinctness `Function.Injective V`,
for `K ≥ 3` we have `UnbrokenLineC1 (dcStepDiag V) (dcStepEdgeMid V) ↔ K = 4`. -/
theorem sec33_unbrokenLineC1_iff_four_of_centroid_injective {E : Type*} [AddCommGroup E]
    [Module ℝ E] {K : ℕ} [NeZero K] (hK : 3 ≤ K) {V : ZMod K → E}
    (hsum : ∑ k : ZMod K, V k = 0) (hinj : Function.Injective V) :
    UnbrokenLineC1 (dcStepDiag V) (dcStepEdgeMid V) ↔ K = 4 := by
  rw [unbrokenLineC1_iff_sec31FourSumZero]
  exact ⟨fun h4 ↦ sec31_unique_four_of_injective hK h4 hinj,
    by rintro rfl; exact sec31FourSumZero_of_sum_four_eq_zero hsum⟩

/-- Section 3.3 unbroken-line characterization for a strictly convex CCW `K`-gon enclosing the
origin (`article.tex:369, 430–431`): under the standing zero-sum centroid hypothesis
`∑ k : ZMod K, V k = 0`, for `K ≥ 3` we have
`UnbrokenLineC1 (dcStepDiag V) (dcStepEdgeMid V) ↔ K = 4`. -/
theorem sec33_unbrokenLineC1_iff_four_of_convex_centroid {K : ℕ} [NeZero K] (hK : 3 ≤ K)
    {V : ZMod K → (Fin 2 → ℝ)} (hconv : StrictCCWConvexAroundOrigin V)
    (hsum : ∑ k : ZMod K, V k = 0) :
    UnbrokenLineC1 (dcStepDiag V) (dcStepEdgeMid V) ↔ K = 4 :=
  sec33_unbrokenLineC1_iff_four_of_centroid_injective hK hsum hconv.injective

/-- For a centroid `K = 4` planar configuration (`∑ k : ZMod 4, V k = 0`), one step of `DC`
preserves both `UnbrokenLineC1` and `UnbrokenLineG1`. -/
theorem sec33_four_centroid_unbrokenLineG1 {V : ZMod 4 → (Fin 2 → ℝ)}
    (hsum : ∑ k : ZMod 4, V k = 0) :
    UnbrokenLineC1 (dcStepDiag V) (dcStepEdgeMid V) ∧
    UnbrokenLineG1 (dcStepDiag V) (dcStepEdgeMid V) :=
  have hC1 := (unbrokenLineC1_iff_sec31FourSumZero V).mpr
    (sec31FourSumZero_of_sum_four_eq_zero hsum)
  ⟨hC1, unbrokenLineG1_of_unbrokenLineC1 hC1⟩

private def pentInt (k : ZMod 5) (j : Fin 2) : ℤ :=
  match k.val, j.val with
  | 0, 0 => 4 | 0, _ => 0
  | 1, 0 => 2 | 1, _ => 4
  | 2, 0 => -4 | 2, _ => 2
  | 3, 0 => -4 | 3, _ => -2
  | _, 0 => 2 | _, _ => -4

/-- Concrete strictly convex CCW pentagon `[(4,0), (2,4), (-4,2), (-4,-2), (2,-4)]` with
centroid `(0, 0)`. -/
noncomputable def fiveValentPentagon (k : ZMod 5) (j : Fin 2) : ℝ :=
  match k.val, j.val with
  | 0, 0 => 4 | 0, _ => 0
  | 1, 0 => 2 | 1, _ => 4
  | 2, 0 => -4 | 2, _ => 2
  | 3, 0 => -4 | 3, _ => -2
  | _, 0 => 2 | _, _ => -4

theorem fiveValentPentagon_apply (k : ZMod 5) (j : Fin 2) :
    fiveValentPentagon k j =
      match k.val, j.val with
      | 0, 0 => 4 | 0, _ => 0
      | 1, 0 => 2 | 1, _ => 4
      | 2, 0 => -4 | 2, _ => 2
      | 3, 0 => -4 | 3, _ => -2
      | _, 0 => 2 | _, _ => -4 := by
  rfl

private lemma pent_checks :
    strictCCWInt pentInt ∧
    (∀ j : Fin 2, pentInt 0 j + pentInt 1 j + pentInt 2 j + pentInt 3 j + pentInt 4 j = 0) ∧
    dcG1Res0Int pentInt ≠ 0 := by
  dsimp only [strictCCWInt]
  decide

private lemma sum_zmod5 {E : Type*} [AddCommGroup E] (f : ZMod 5 → E) :
    ∑ k : ZMod 5, f k = f 0 + f 1 + f 2 + f 3 + f 4 := by
  have hu : (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, add_assoc, add_assoc, add_assoc]

/-- Concrete 5-valent failure (`article.tex:431`): `fiveValentPentagon` is strictly convex CCW
with centroid `(0, 0)`, yet breaks both `UnbrokenLineC1` and `UnbrokenLineG1` under `DC`. -/
theorem sec33_five_valent_breaks_C1_G1 :
    StrictCCWConvexAroundOrigin fiveValentPentagon ∧
    (∑ k : ZMod 5, fiveValentPentagon k = 0) ∧
    ¬ UnbrokenLineC1 (dcStepDiag fiveValentPentagon) (dcStepEdgeMid fiveValentPentagon) ∧
    ¬ UnbrokenLineG1 (dcStepDiag fiveValentPentagon) (dcStepEdgeMid fiveValentPentagon) := by
  have hp : ∀ k j, fiveValentPentagon k j = (pentInt k j : ℝ) := fun k j ↦ by
    fin_cases k <;> fin_cases j <;> norm_num [fiveValentPentagon, pentInt]
  have hsum : ∑ k : ZMod 5, fiveValentPentagon k = 0 := by
    ext j
    rw [sum_zmod5]
    simp only [Pi.add_apply, Pi.zero_apply, hp]
    exact_mod_cast pent_checks.2.1 j
  have hG1 :
      ¬ UnbrokenLineG1 (dcStepDiag fiveValentPentagon) (dcStepEdgeMid fiveValentPentagon) :=
    fun h ↦ pent_checks.2.2 (dcG1Res0Int_eq_zero pentInt hp h)
  exact ⟨strictCCWConvexAroundOrigin_of_int pentInt hp pent_checks.1, hsum,
    fun hC1 ↦ hG1 (unbrokenLineG1_of_unbrokenLineC1 hC1), hG1⟩

/-- Exact boundary-edge propagation identity (`article.tex:435`): under `HasCommonOrigin P 0`
and `FanEdgeInteriorC1 P`, the `C^1` midpoint mismatch of `P' k := deCasteljauSubpatch (P k) 0 0`
at every edge index `m : Fin 4` equals `(1 / 2) ^ (m.val + 3)` times `V(k-1)+V k+V(k+1)+V(k+2)`. -/
theorem dc_fanEdge_midpoint_mismatch {E : Type*} [AddCommGroup E] [Module ℝ E] {K : ℕ}
    {P : ZMod K → Fin 4 → Fin 4 → E} (hO : HasCommonOrigin P 0) (hfan : FanEdgeInteriorC1 P)
    (k : ZMod K) (m : Fin 4) :
    (1 / 2 : ℝ) •
        ((deCasteljauSubpatch (P k) 0 0) 1 m + (deCasteljauSubpatch (P (k + 1)) 0 0) m 1) -
      (deCasteljauSubpatch (P k) 0 0) 0 m =
      ((1 / 2 : ℝ) ^ (m.val + 3)) •
        (P (k - 1) 1 1 + P k 1 1 + P (k + 1) 1 1 + P (k + 2) 1 1) := by
  rw [deCasteljauSubpatch_zero_zero_eq, deCasteljauSubpatch_zero_zero_eq]
  dsimp only
  have heq0 : ∀ j : Fin 4, P k 0 j = P (k + 1) j 0 := adjacentC0_iff_ctrl.mp (hfan k).1
  have heq1 : ∀ j : Fin 4, j ≠ 0 → P k 1 j + P (k + 1) j 1 = (2 : ℝ) • P k 0 j := fun j hj ↦ by
    have hdiff := (hfan k).2 j hj
    dsimp only at hdiff
    rw [← heq0 j] at hdiff
    calc P k 1 j + P (k + 1) j 1 = (P k 1 j - P k 0 j) + P k 0 j + P (k + 1) j 1 := by module
    _ = (P k 0 j - P (k + 1) j 1) + P k 0 j + P (k + 1) j 1 := by rw [hdiff]
    _ = (2 : ℝ) • P k 0 j := by module
  obtain ⟨w00, w01, w02, w03, w10, w11, w12, w13⟩ := leftWeight_rows
  have ht1 : (∑ i : Fin 4, ∑ j : Fin 4, (leftWeight 1 i * leftWeight m j) • P k i j) =
      ∑ j : Fin 4, leftWeight m j • ((1 / 2 : ℝ) • (P k 0 j + P k 1 j)) := by
    rw [Fin.sum_univ_four, w10, w11, w12, w13]
    simp only [zero_mul, zero_smul, Finset.sum_const_zero, add_zero, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by module
  have ht2 : (∑ i : Fin 4, ∑ j : Fin 4, (leftWeight m i * leftWeight 1 j) • P (k + 1) i j) =
      ∑ j : Fin 4, leftWeight m j • ((1 / 2 : ℝ) • (P (k + 1) j 0 + P (k + 1) j 1)) := by
    rw [Finset.sum_comm, Fin.sum_univ_four, w10, w11, w12, w13]
    simp only [mul_zero, zero_smul, Finset.sum_const_zero, add_zero, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by module
  have ht3 : (∑ i : Fin 4, ∑ j : Fin 4, (leftWeight 0 i * leftWeight m j) • P k i j) =
      ∑ j : Fin 4, leftWeight m j • P k 0 j := by
    rw [Fin.sum_univ_four, w00, w01, w02, w03]
    simp only [zero_mul, zero_smul, Finset.sum_const_zero, add_zero, one_mul]
  rw [ht1, ht2, ht3]
  have hsum :
      (1 / 2 : ℝ) • ((∑ j : Fin 4, leftWeight m j • ((1 / 2 : ℝ) • (P k 0 j + P k 1 j))) +
          ∑ j : Fin 4, leftWeight m j • ((1 / 2 : ℝ) • (P (k + 1) j 0 + P (k + 1) j 1))) -
        ∑ j : Fin 4, leftWeight m j • P k 0 j =
        ∑ j : Fin 4, leftWeight m j •
          ((1 / 4 : ℝ) • (P k 0 j + P k 1 j + P (k + 1) j 0 + P (k + 1) j 1) - P k 0 j) := by
    rw [← Finset.sum_add_distrib, Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by module
  rw [hsum, Fin.sum_univ_four]
  have hz : ∀ j : Fin 4, j ≠ 0 →
      (1 / 4 : ℝ) • (P k 0 j + P k 1 j + P (k + 1) j 0 + P (k + 1) j 1) - P k 0 j = 0 := by
    intro j hj
    rw [← heq0 j, add_assoc (P k 0 j), add_comm (P k 1 j) (P k 0 j), ← add_assoc,
      add_assoc (P k 0 j + P k 0 j), heq1 j hj]
    module
  simp only [hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), smul_zero, add_zero,
    hO k, hO (k + 1), fanEdgeInteriorC1_corner_prev_midpoint hfan k]
  have h01 : P (k + 1) 0 1 = (1 / 2 : ℝ) • (P (k + 1) 1 1 + P (k + 2) 1 1) := by
    rw [fanEdgeInteriorC1_corner_midpoint hfan (k + 1), show (k + 1) + 1 = k + 2 by ring]
  have hpow : leftWeight m 0 / 8 = (1 / 2 : ℝ) ^ (m.val + 3) := by
    fin_cases m <;> norm_num [leftWeight]
  rw [h01, ← hpow]
  module

/-- Broken-line propagation (`article.tex:435`): whenever the corner line at spoke `k` breaks
under `DC`, `C^0` still holds along the subdivided spoke `P' k` / `P' (k + 1)`, while `C^1`
fails at EVERY boundary control point `m = 0, 1, 2, 3` (all the way to `m = 3` at the opposite
4-valent corner, both in control points and in `bicubicPatchDu`/`bicubicPatchDv` at `v = 1`). -/
theorem dc_propagates_brokenLine_edge {E : Type*} [AddCommGroup E] [Module ℝ E] {K : ℕ}
    {P : ZMod K → Fin 4 → Fin 4 → E} (hO : HasCommonOrigin P 0) (hfan : FanEdgeInteriorC1 P)
    (k : ZMod K)
    (hbreak : dcStepEdgeMid (fun j ↦ P j 1 1) k ≠
      (1 / 2 : ℝ) • (dcStepDiag (fun j ↦ P j 1 1) k +
        dcStepDiag (fun j ↦ P j 1 1) (k + 1))) :
    let P' : ZMod K → Fin 4 → Fin 4 → E := fun j ↦ deCasteljauSubpatch (P j) 0 0
    AdjacentC0 (fun i j ↦ P' k j i) (P' (k + 1)) ∧
    (∀ m : Fin 4, P' k 1 m - P' k 0 m ≠ P' (k + 1) m 0 - P' (k + 1) m 1) ∧
    ¬ AdjacentC1ExceptOrigin (fun i j ↦ P' k j i) (P' (k + 1)) ∧
    bicubicPatchDu (P' k) 0 1 ≠ -bicubicPatchDv (P' (k + 1)) 1 0 := by
  intro P'
  have hsum_ne : P (k - 1) 1 1 + P k 1 1 + P (k + 1) 1 1 + P (k + 2) 1 1 ≠ 0 := fun hz ↦ by
    have hres := dc_unbrokenLine_residual (fun j ↦ P j 1 1) k
    rw [hz, smul_zero, sub_eq_zero] at hres
    exact hbreak hres.symm
  have hc0 : AdjacentC0 (fun i j ↦ P' k j i) (P' (k + 1)) := by
    refine adjacentC0_iff_ctrl.mpr fun m ↦ ?_
    have heq0 := adjacentC0_iff_ctrl.mp (hfan k).1
    dsimp only [P']
    rw [deCasteljauSubpatch_zero_zero_eq, deCasteljauSubpatch_zero_zero_eq]
    fin_cases m <;> simp [Fin.sum_univ_four, leftWeight, hO k, hO (k + 1), heq0 1, heq0 2, heq0 3]
  have hfail : ∀ m : Fin 4, P' k 1 m - P' k 0 m ≠ P' (k + 1) m 0 - P' (k + 1) m 1 := by
    intro m heq
    have hm := dc_fanEdge_midpoint_mismatch hO hfan k m
    have hc0m : P' k 0 m = P' (k + 1) m 0 := adjacentC0_iff_ctrl.mp hc0 m
    have hmid : (1 / 2 : ℝ) • (P' k 1 m + P' (k + 1) m 1) - P' k 0 m = 0 := by
      have h2 : P' k 1 m + P' (k + 1) m 1 = (2 : ℝ) • P' k 0 m := by
        calc P' k 1 m + P' (k + 1) m 1
          = (P' k 1 m - P' k 0 m) + P' k 0 m + P' (k + 1) m 1 := by module
        _ = (P' (k + 1) m 0 - P' (k + 1) m 1) + P' k 0 m + P' (k + 1) m 1 := by rw [heq]
        _ = (2 : ℝ) • P' k 0 m := by rw [← hc0m]; module
      rw [h2, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, sub_self]
    rw [hmid] at hm
    have hpow : (1 / 2 : ℝ) ^ (m.val + 3) ≠ 0 := by positivity
    have hmul := congrArg (((1 / 2 : ℝ) ^ (m.val + 3))⁻¹ • ·) hm.symm
    rw [smul_zero, smul_smul, inv_mul_cancel₀ hpow, one_smul] at hmul
    exact hsum_ne hmul
  have hderiv : bicubicPatchDu (P' k) 0 1 ≠ -bicubicPatchDv (P' (k + 1)) 1 0 := fun hdv ↦ by
    have hdu : bicubicPatchDu (P' k) 0 1 = (3 : ℝ) • (P' k 1 3 - P' k 0 3) := by
      simp [bicubicPatchDu_zero]
    have hdv1 : bicubicPatchDv (P' (k + 1)) 1 0 =
        (3 : ℝ) • (P' (k + 1) 3 1 - P' (k + 1) 3 0) := by
      simp [bicubicPatchDv_zero]
    rw [hdu, hdv1, ← smul_neg] at hdv
    have hs := congrArg ((1 / 3 : ℝ) • ·) hdv
    rw [smul_smul, smul_smul, show (1 / 3 : ℝ) * 3 = 1 by norm_num, one_smul, one_smul,
      neg_sub] at hs
    exact hfail 3 hs
  exact ⟨hc0, hfail, fun ⟨_, h1⟩ ↦ hfail 1 (h1 1 (by decide)), hderiv⟩

end Sec33UnbrokenLine

end Papers.arxiv_2402_04319
