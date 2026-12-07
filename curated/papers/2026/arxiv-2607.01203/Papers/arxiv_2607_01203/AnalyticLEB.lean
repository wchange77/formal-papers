module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Fang, Keyi Shen, Anutam Srinivasan,
   Glen Chou, "GPU-Parallel Linearization Error Bounds for Real-Time Robust Optimal Control of
   Nonlinear and Neural Network Dynamics", arXiv:2607.01203 (v1),
   https://arxiv.org/abs/2607.01203. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_01203.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytic Linearization Error Bounds (Path-Based Hessian Enclosure)

Formalization of Section 4.1 of
`arXiv:2607.01203v1`, establishing the path-based interval Hessian linearization error bound
(`thm:path_hessian`), the containment hierarchy among the path-based, expanded, and classical
interval Hessian bounds (`cor:path_not_looser`), an explicit non-symmetric displacement
counterexample showing the necessity of symmetric displacements for the interval quadratic-form
inclusion, and a two-dimensional witness exhibiting strict containment and endpoint sharpness.

## Main declarations

- `Papers.arxiv_2607_01203.intervalSubset`, `IsSymmInterval`.
- `Papers.arxiv_2607_01203.coordPath`, `prefixBox`, `coordPath_mem_prefixBox`,
  `prefixBox_subset`, `coordPath_segment_mem_prefixBox`.
- `Papers.arxiv_2607_01203.partialDeriv`, `hessianEntry`, `hessianEntry_symm`.
- `Papers.arxiv_2607_01203.IntervalEncloses`, `IsIntervalHessianEnclosure`,
  `IsIntervalHessianSymm`, `IsIntervalHessianMono`, `IsSymmBoxDisp`.
- `Papers.arxiv_2607_01203.classicHessianBound`, `classicDoubleSumBound`,
  `expandHessianBound`, `pathHessianBound`.
- `Papers.arxiv_2607_01203.mem_pathHessianBound`,
  `taylorRemainderVec_mem_pathHessianBound`, `mem_classicHessianBound`.
- `Papers.arxiv_2607_01203.pathHessianBound_subset_expandHessianBound`,
  `expandHessianBound_subset_classicDoubleSumBound`,
  `expandHessianBound_subset_classicHessianBound_of_symm`, `path_not_looser`.
- `Papers.arxiv_2607_01203.nonsymm_disp_expand_not_subset_classic`,
  `strict_containment_fin2_witness`.

## Source correspondence

From `arxiv.tex` (`arXiv:2607.01203v1`, Section 4.1):
- `\eqref{eq:interval_quadratic_form}` (`classicHessianBound`, `classicDoubleSumBound`).
- `\eqref{eq:expanded_interval_hessian}` (`expandHessianBound`).
- Coordinatewise path and prefix sets (`coordPath`, `prefixBox`).
- `\label{thm:path_hessian}` and `\eqref{eq:path_based_hessian}` (`pathHessianBound`,
  `mem_pathHessianBound`, `taylorRemainderVec_mem_pathHessianBound`).
- `\label{cor:path_not_looser}` (`path_not_looser`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_01203

open NumericalAnalysis
open scoped Topology

/-! ### Interval inclusion, finite interval sums, and symmetric intervals -/

/-- Closed interval inclusion `I ⊆ J` on `RealInterval`. -/
def intervalSubset (I J : RealInterval) : Prop :=
  J.lo ≤ I.lo ∧ I.hi ≤ J.hi

/-- Unfolding equation for `intervalSubset`. -/
theorem intervalSubset_def (I J : RealInterval) :
    intervalSubset I J = (J.lo ≤ I.lo ∧ I.hi ≤ J.hi) := by rw [intervalSubset]

@[simp, grind =]
lemma intervalSubset_iff {I J : RealInterval} :
    intervalSubset I J ↔ J.lo ≤ I.lo ∧ I.hi ≤ J.hi := by rw [intervalSubset]

/-- Pointwise membership characterization of closed interval inclusion. -/
theorem intervalSubset_iff_forall_mem {I J : RealInterval} :
    intervalSubset I J ↔ ∀ x, I.mem x → J.mem x := by
  rw [intervalSubset_iff]
  exact ⟨fun h x hx ↦ RealInterval.mem_of_le h.1 h.2 hx,
    fun h ↦ ⟨(h I.lo I.mem_lo).1, (h I.hi I.mem_hi).2⟩⟩

/-- Reflexivity of `intervalSubset`. -/
theorem intervalSubset_refl (I : RealInterval) : intervalSubset I I := ⟨le_rfl, le_rfl⟩

/-- Transitivity of `intervalSubset`. -/
theorem intervalSubset_trans {I J K : RealInterval}
    (hIJ : intervalSubset I J) (hJK : intervalSubset J K) : intervalSubset I K := by
  rw [intervalSubset_iff] at hIJ hJK ⊢
  exact ⟨le_trans hJK.1 hIJ.1, le_trans hIJ.2 hJK.2⟩

/-- Inclusion monotonicity of `RealInterval.add`. -/
theorem intervalSubset_add {I₁ I₂ J₁ J₂ : RealInterval}
    (h₁ : intervalSubset I₁ J₁) (h₂ : intervalSubset I₂ J₂) :
    intervalSubset (I₁.add I₂) (J₁.add J₂) := by
  rw [intervalSubset_iff] at h₁ h₂ ⊢
  simp only [RealInterval.add_lo, RealInterval.add_hi]
  exact ⟨add_le_add h₁.1 h₂.1, add_le_add h₁.2 h₂.2⟩

/-- Inclusion monotonicity of `RealInterval.smul`. -/
theorem intervalSubset_smul {c : ℝ} {I J : RealInterval} (hIJ : intervalSubset I J) :
    intervalSubset (RealInterval.smul c I) (RealInterval.smul c J) := by
  rw [intervalSubset_iff] at hIJ ⊢
  rcases le_total 0 c with hc | hc
  · rw [RealInterval.smul_lo_of_nonneg hc, RealInterval.smul_hi_of_nonneg hc,
      RealInterval.smul_lo_of_nonneg hc, RealInterval.smul_hi_of_nonneg hc]
    exact ⟨mul_le_mul_of_nonneg_left hIJ.1 hc, mul_le_mul_of_nonneg_left hIJ.2 hc⟩
  · rw [RealInterval.smul_lo_of_nonpos hc, RealInterval.smul_hi_of_nonpos hc,
      RealInterval.smul_lo_of_nonpos hc, RealInterval.smul_hi_of_nonpos hc]
    exact ⟨mul_le_mul_of_nonpos_left hIJ.2 hc, mul_le_mul_of_nonpos_left hIJ.1 hc⟩

/-- Inclusion monotonicity of `RealInterval.mul`. -/
theorem intervalSubset_mul {I₁ I₂ J₁ J₂ : RealInterval}
    (h₁ : intervalSubset I₁ J₁) (h₂ : intervalSubset I₂ J₂) :
    intervalSubset (I₁.mul I₂) (J₁.mul J₂) := by
  rw [intervalSubset_iff] at h₁ h₂ ⊢
  have m1lo := RealInterval.mem_of_le h₁.1 h₁.2 I₁.mem_lo
  have m1hi := RealInterval.mem_of_le h₁.1 h₁.2 I₁.mem_hi
  have m2lo := RealInterval.mem_of_le h₂.1 h₂.2 I₂.mem_lo
  have m2hi := RealInterval.mem_of_le h₂.1 h₂.2 I₂.mem_hi
  have c₁ := RealInterval.mem_mul m1lo m2lo
  have c₂ := RealInterval.mem_mul m1lo m2hi
  have c₃ := RealInterval.mem_mul m1hi m2lo
  have c₄ := RealInterval.mem_mul m1hi m2hi
  rw [RealInterval.mul_lo, RealInterval.mul_hi]
  exact ⟨le_min (le_min c₁.1 c₂.1) (le_min c₃.1 c₄.1),
    max_le (max_le c₁.2 c₂.2) (max_le c₃.2 c₄.2)⟩

/-- Exact interval squaring `I.sq` is contained in self-multiplication `I.mul I`. -/
theorem intervalSubset_sq_mul (I : RealInterval) : intervalSubset I.sq (I.mul I) := by
  rw [intervalSubset_iff, RealInterval.sq_lo, RealInterval.sq_hi]
  have h11 := RealInterval.mem_mul I.mem_lo I.mem_lo
  have h12 := RealInterval.mem_mul I.mem_lo I.mem_hi
  have h22 := RealInterval.mem_mul I.mem_hi I.mem_hi
  constructor
  · split_ifs with h0
    · exact le_trans h12.1 (mul_nonpos_of_nonpos_of_nonneg h0.1 h0.2)
    · exact le_min (by simpa [sq] using h11.1) (by simpa [sq] using h22.1)
  · exact max_le (by simpa [sq] using h11.2) (by simpa [sq] using h22.2)

private lemma mul_subset_comm (I J : RealInterval) : intervalSubset (I.mul J) (J.mul I) := by
  rw [intervalSubset_iff, RealInterval.mul_lo, RealInterval.mul_hi]
  have h1 := RealInterval.mem_mul J.mem_lo I.mem_lo
  have h2 := RealInterval.mem_mul J.mem_hi I.mem_lo
  have h3 := RealInterval.mem_mul J.mem_lo I.mem_hi
  have h4 := RealInterval.mem_mul J.mem_hi I.mem_hi
  rw [mul_comm J.lo I.lo] at h1; rw [mul_comm J.hi I.lo] at h2
  rw [mul_comm J.lo I.hi] at h3; rw [mul_comm J.hi I.hi] at h4
  exact ⟨le_min (le_min h1.1 h2.1) (le_min h3.1 h4.1),
    max_le (max_le h1.2 h2.2) (max_le h3.2 h4.2)⟩

/-- Commutativity of `RealInterval.mul`. -/
theorem realInterval_mul_comm (I J : RealInterval) : I.mul J = J.mul I := by
  have h1 := intervalSubset_iff.mp (mul_subset_comm I J)
  have h2 := intervalSubset_iff.mp (mul_subset_comm J I)
  ext <;> exact le_antisymm (by linarith) (by linarith)

private lemma mem_of_endpoint {I : RealInterval} {x : ℝ} (hx : x = I.lo ∨ x = I.hi) :
    I.mem x := by
  rcases hx with rfl | rfl <;> [exact I.mem_lo; exact I.mem_hi]

private lemma mul_endpoint_mem {I J : RealInterval} {u : ℝ}
    (hu : u = (I.mul J).lo ∨ u = (I.mul J).hi) :
    ∃ x, (x = I.lo ∨ x = I.hi) ∧ ∃ y, (y = J.lo ∨ y = J.hi) ∧ u = x * y := by
  rcases hu with rfl | rfl
  · rw [RealInterval.mul_lo]
    rcases min_choice (Min.min (I.lo * J.lo) (I.lo * J.hi))
        (Min.min (I.hi * J.lo) (I.hi * J.hi)) with h | h <;> rw [h]
    · rcases min_choice (I.lo * J.lo) (I.lo * J.hi) with h' | h' <;> rw [h']
      · exact ⟨I.lo, Or.inl rfl, J.lo, Or.inl rfl, rfl⟩
      · exact ⟨I.lo, Or.inl rfl, J.hi, Or.inr rfl, rfl⟩
    · rcases min_choice (I.hi * J.lo) (I.hi * J.hi) with h' | h' <;> rw [h']
      · exact ⟨I.hi, Or.inr rfl, J.lo, Or.inl rfl, rfl⟩
      · exact ⟨I.hi, Or.inr rfl, J.hi, Or.inr rfl, rfl⟩
  · rw [RealInterval.mul_hi]
    rcases max_choice (Max.max (I.lo * J.lo) (I.lo * J.hi))
        (Max.max (I.hi * J.lo) (I.hi * J.hi)) with h | h <;> rw [h]
    · rcases max_choice (I.lo * J.lo) (I.lo * J.hi) with h' | h' <;> rw [h']
      · exact ⟨I.lo, Or.inl rfl, J.lo, Or.inl rfl, rfl⟩
      · exact ⟨I.lo, Or.inl rfl, J.hi, Or.inr rfl, rfl⟩
    · rcases max_choice (I.hi * J.lo) (I.hi * J.hi) with h' | h' <;> rw [h']
      · exact ⟨I.hi, Or.inr rfl, J.lo, Or.inl rfl, rfl⟩
      · exact ⟨I.hi, Or.inr rfl, J.hi, Or.inr rfl, rfl⟩

/-- Associativity of `RealInterval.mul`. -/
theorem realInterval_mul_assoc (I J K : RealInterval) : (I.mul J).mul K = I.mul (J.mul K) := by
  ext
  · refine le_antisymm ?_ ?_
    · obtain ⟨x, hx, v, hv, hlo⟩ := mul_endpoint_mem (I := I) (J := J.mul K) (Or.inl rfl)
      obtain ⟨y, hy, z, hz, hv_eq⟩ := mul_endpoint_mem (I := J) (J := K) hv
      rw [hlo, hv_eq, ← mul_assoc]
      exact (RealInterval.mem_mul
        (RealInterval.mem_mul (mem_of_endpoint hx) (mem_of_endpoint hy)) (mem_of_endpoint hz)).1
    · obtain ⟨u, hu, z, hz, hlo⟩ := mul_endpoint_mem (I := I.mul J) (J := K) (Or.inl rfl)
      obtain ⟨x, hx, y, hy, hu_eq⟩ := mul_endpoint_mem (I := I) (J := J) hu
      rw [hlo, hu_eq, mul_assoc]
      exact (RealInterval.mem_mul (mem_of_endpoint hx)
        (RealInterval.mem_mul (mem_of_endpoint hy) (mem_of_endpoint hz))).1
  · refine le_antisymm ?_ ?_
    · obtain ⟨u, hu, z, hz, hhi⟩ := mul_endpoint_mem (I := I.mul J) (J := K) (Or.inr rfl)
      obtain ⟨x, hx, y, hy, hu_eq⟩ := mul_endpoint_mem (I := I) (J := J) hu
      rw [hhi, hu_eq, mul_assoc]
      exact (RealInterval.mem_mul (mem_of_endpoint hx)
        (RealInterval.mem_mul (mem_of_endpoint hy) (mem_of_endpoint hz))).2
    · obtain ⟨x, hx, v, hv, hhi⟩ := mul_endpoint_mem (I := I) (J := J.mul K) (Or.inr rfl)
      obtain ⟨y, hy, z, hz, hv_eq⟩ := mul_endpoint_mem (I := J) (J := K) hv
      rw [hhi, hv_eq, ← mul_assoc]
      exact (RealInterval.mem_mul
        (RealInterval.mem_mul (mem_of_endpoint hx) (mem_of_endpoint hy)) (mem_of_endpoint hz)).2

/-- Inclusion monotonicity of `intervalSum`. -/
theorem intervalSubset_intervalSum {ι : Type*} {s : Finset ι} {f g : ι → RealInterval}
    (h : ∀ i ∈ s, intervalSubset (f i) (g i)) :
    intervalSubset (intervalSum s f) (intervalSum s g) := by
  rw [intervalSubset_iff, intervalSum_lo, intervalSum_hi, intervalSum_lo, intervalSum_hi]
  exact ⟨Finset.sum_le_sum fun i hi ↦ (intervalSubset_iff.mp (h i hi)).1,
    Finset.sum_le_sum fun i hi ↦ (intervalSubset_iff.mp (h i hi)).2⟩

/-- Nonnegative scalar multiplication distributes over `RealInterval.add`. -/
theorem smul_add_of_nonneg {c : ℝ} (hc : 0 ≤ c) (I J : RealInterval) :
    RealInterval.smul c (I.add J) = (RealInterval.smul c I).add (RealInterval.smul c J) := by
  ext
  · rw [RealInterval.smul_lo_of_nonneg hc, RealInterval.add_lo, RealInterval.add_lo,
      RealInterval.smul_lo_of_nonneg hc, RealInterval.smul_lo_of_nonneg hc]; ring
  · rw [RealInterval.smul_hi_of_nonneg hc, RealInterval.add_hi, RealInterval.add_hi,
      RealInterval.smul_hi_of_nonneg hc, RealInterval.smul_hi_of_nonneg hc]; ring

/-- Halving the self-sum `I + I` recovers `I` for any real interval. -/
theorem smul_half_add_self (I : RealInterval) : RealInterval.smul (1 / 2 : ℝ) (I.add I) = I := by
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  ext
  · rw [RealInterval.smul_lo_of_nonneg h0, RealInterval.add_lo]; ring
  · rw [RealInterval.smul_hi_of_nonneg h0, RealInterval.add_hi]; ring

/-- Predicate asserting that an interval is symmetric around zero (`I.lo = -I.hi`). -/
def IsSymmInterval (I : RealInterval) : Prop :=
  I.lo = -I.hi

/-- Unfolding equation for `IsSymmInterval`. -/
theorem isSymmInterval_def (I : RealInterval) : IsSymmInterval I = (I.lo = -I.hi) := by
  rw [IsSymmInterval]

@[simp, grind =]
lemma isSymmInterval_iff {I : RealInterval} : IsSymmInterval I ↔ I.lo = -I.hi := by
  rw [IsSymmInterval]

/-- Symmetry around zero is equivalent to vanishing midpoint. -/
theorem isSymmInterval_iff_mid_eq_zero {I : RealInterval} : IsSymmInterval I ↔ I.mid = 0 := by
  rw [isSymmInterval_iff, RealInterval.mid_def]
  constructor <;> intro h <;> linarith

/-- Upper endpoint of a symmetric interval is nonnegative. -/
theorem isSymmInterval_hi_nonneg {I : RealInterval} (hI : IsSymmInterval I) : 0 ≤ I.hi := by
  rw [isSymmInterval_iff] at hI; linarith [I.le]

/-- Absolute upper bound of a symmetric interval equals its upper endpoint. -/
theorem abs_hi_eq_hi_of_isSymmInterval {I : RealInterval} (hI : IsSymmInterval I) :
    I.abs.hi = I.hi := by
  rw [RealInterval.abs_hi, isSymmInterval_iff.mp hI, neg_neg, max_self]

/-- Exact endpoints of `A.mul B` when `A` is symmetric around zero. -/
theorem mul_endpoints_of_isSymmInterval_left {A B : RealInterval} (hA : IsSymmInterval A) :
    (A.mul B).lo = -(A.hi * B.abs.hi) ∧ (A.mul B).hi = A.hi * B.abs.hi := by
  have hAn : 0 ≤ A.hi := isSymmInterval_hi_nonneg hA
  have hAlo : A.lo = -A.hi := isSymmInterval_iff.mp hA
  have hbound : ∀ x y, A.mem x → B.mem y →
      -(A.hi * B.abs.hi) ≤ x * y ∧ x * y ≤ A.hi * B.abs.hi := fun x y hx hy ↦
    abs_le.mp <| by
      rw [abs_mul]
      exact mul_le_mul (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩)
        (RealInterval.abs_le_of_mem hy) (abs_nonneg y) hAn
  have hlo_ge : -(A.hi * B.abs.hi) ≤ (A.mul B).lo := by
    obtain ⟨x, hx, y, hy, hlo⟩ := mul_endpoint_mem (I := A) (J := B) (Or.inl rfl)
    rw [hlo]; exact (hbound x y (mem_of_endpoint hx) (mem_of_endpoint hy)).1
  have hhi_le : (A.mul B).hi ≤ A.hi * B.abs.hi := by
    obtain ⟨x, hx, y, hy, hhi⟩ := mul_endpoint_mem (I := A) (J := B) (Or.inr rfl)
    rw [hhi]; exact (hbound x y (mem_of_endpoint hx) (mem_of_endpoint hy)).2
  rw [RealInterval.abs_hi] at hlo_ge hhi_le ⊢
  rcases le_total (-B.lo) B.hi with hle | hle
  · rw [max_eq_right hle] at hlo_ge hhi_le ⊢
    have m1 := RealInterval.mem_mul A.mem_lo B.mem_hi
    have m2 := RealInterval.mem_mul A.mem_hi B.mem_hi
    rw [hAlo] at m1
    exact ⟨le_antisymm (le_trans m1.1 (by linarith)) hlo_ge, le_antisymm hhi_le m2.2⟩
  · rw [max_eq_left hle] at hlo_ge hhi_le ⊢
    have m1 := RealInterval.mem_mul A.mem_hi B.mem_lo
    have m2 := RealInterval.mem_mul A.mem_lo B.mem_lo
    rw [hAlo] at m2
    exact ⟨le_antisymm (le_trans m1.1 (by linarith)) hlo_ge,
      le_antisymm hhi_le (by linarith [m2.2])⟩

/-- Product with a left symmetric factor is symmetric around zero. -/
theorem isSymmInterval_mul_left {A B : RealInterval} (hA : IsSymmInterval A) :
    IsSymmInterval (A.mul B) := by
  rw [isSymmInterval_iff]
  have h := mul_endpoints_of_isSymmInterval_left (B := B) hA
  linarith [h.1, h.2]

/-- Product with a right symmetric factor is symmetric around zero. -/
theorem isSymmInterval_mul_right {A B : RealInterval} (hB : IsSymmInterval B) :
    IsSymmInterval (A.mul B) := by
  rw [realInterval_mul_comm]; exact isSymmInterval_mul_left hB

/-- Finite sum of symmetric intervals is symmetric around zero. -/
theorem isSymmInterval_intervalSum {ι : Type*} {s : Finset ι} {f : ι → RealInterval}
    (hf : ∀ i ∈ s, IsSymmInterval (f i)) : IsSymmInterval (intervalSum s f) := by
  rw [isSymmInterval_iff, intervalSum_lo, intervalSum_hi, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i hi ↦ isSymmInterval_iff.mp (hf i hi)

/-- Exact distributivity of `A.mul` over a sum of symmetric intervals when `A` is symmetric. -/
theorem mul_intervalSum_of_isSymmInterval {ι : Type*} {A : RealInterval} {s : Finset ι}
    {f : ι → RealInterval} (hA : IsSymmInterval A) (hf : ∀ i ∈ s, IsSymmInterval (f i)) :
    A.mul (intervalSum s f) = intervalSum s (fun i ↦ A.mul (f i)) := by
  have hsum := isSymmInterval_intervalSum hf
  have hlhs := mul_endpoints_of_isSymmInterval_left (B := intervalSum s f) hA
  have hrhs : ∀ i ∈ s,
      (A.mul (f i)).lo = -(A.hi * (f i).hi) ∧ (A.mul (f i)).hi = A.hi * (f i).hi := by
    intro i hi
    have h := mul_endpoints_of_isSymmInterval_left (B := f i) hA
    rw [abs_hi_eq_hi_of_isSymmInterval (hf i hi)] at h
    exact h
  rw [abs_hi_eq_hi_of_isSymmInterval hsum] at hlhs
  ext
  · rw [hlhs.1, intervalSum_lo, intervalSum_hi, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi ↦ (hrhs i hi).1.symm
  · rw [hlhs.2, intervalSum_hi, intervalSum_hi, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi ↦ (hrhs i hi).2.symm

/-! ### Coordinatewise path and prefix boxes -/

/-- Coordinatewise path `α^{(k)}` from `αtilde` (`k = 0`) to `α` (`k = n`). -/
def coordPath {n : ℕ} (α αtilde : Fin n → ℝ) (k : ℕ) : Fin n → ℝ :=
  fun i ↦ if i.val < k then α i else αtilde i

/-- Unfolding equation for `coordPath`. -/
theorem coordPath_def {n : ℕ} (α αtilde : Fin n → ℝ) (k : ℕ) :
    coordPath α αtilde k = fun i ↦ if i.val < k then α i else αtilde i := by
  funext i; rw [coordPath]

@[simp, grind =]
lemma coordPath_apply {n : ℕ} (α αtilde : Fin n → ℝ) (k : ℕ) (i : Fin n) :
    coordPath α αtilde k i = if i.val < k then α i else αtilde i := by rw [coordPath]

@[simp, grind =]
lemma coordPath_zero {n : ℕ} (α αtilde : Fin n → ℝ) :
    coordPath α αtilde 0 = αtilde := by ext i; simp

@[simp, grind =]
lemma coordPath_self_len {n : ℕ} (α αtilde : Fin n → ℝ) :
    coordPath α αtilde n = α := by ext i; simp [i.isLt]

/-- One step of `coordPath` updates coordinate `k` to `α k`. -/
theorem coordPath_succ_eq_update {n : ℕ} (α αtilde : Fin n → ℝ) (k : Fin n) :
    coordPath α αtilde (k.val + 1) = Function.update (coordPath α αtilde k.val) k (α k) := by
  ext i
  rw [coordPath_apply]
  by_cases hik : i = k
  · subst hik; simp
  · rw [Function.update_of_ne hik, coordPath_apply]
    have hne : i.val ≠ k.val := Fin.val_ne_of_ne hik
    have hiff : i.val < k.val + 1 ↔ i.val < k.val := by omega
    simp [hiff]

/-- Updating `coordPath α αtilde k.val` at `k` with `αtilde k` leaves it unchanged. -/
theorem coordPath_eq_update_self {n : ℕ} (α αtilde : Fin n → ℝ) (k : Fin n) :
    Function.update (coordPath α αtilde k.val) k (αtilde k) = coordPath α αtilde k.val := by
  ext i
  by_cases hik : i = k
  · subst hik; simp
  · simp [Function.update_of_ne hik]

/-- Prefix box `\mathcal{X}^{(k)}(\tilde{\alpha})` obtained from `I` by fixing coordinates `i ≥ k`
to the singleton `[αtilde i, αtilde i]`. -/
def prefixBox {n : ℕ} (I : Box n) (αtilde : Fin n → ℝ) (_hα : boxMem I αtilde) (k : ℕ) : Box n :=
  fun i ↦ if i.val < k then I i else RealInterval.singleton (αtilde i)

/-- Unfolding equation for `prefixBox`. -/
theorem prefixBox_def {n : ℕ} (I : Box n) (αtilde : Fin n → ℝ) (hα : boxMem I αtilde) (k : ℕ) :
    prefixBox I αtilde hα k =
      fun i ↦ if i.val < k then I i else RealInterval.singleton (αtilde i) := by
  funext i; rw [prefixBox]

@[simp, grind =]
lemma prefixBox_apply {n : ℕ} (I : Box n) (αtilde : Fin n → ℝ) (hα : boxMem I αtilde) (k : ℕ)
    (i : Fin n) :
    prefixBox I αtilde hα k i = if i.val < k then I i else RealInterval.singleton (αtilde i) := by
  rw [prefixBox]

/-- Every prefix box `prefixBox I αtilde hα k` is a subbox of `I`. -/
theorem prefixBox_subset {n : ℕ} (I : Box n) (αtilde : Fin n → ℝ) (hα : boxMem I αtilde)
    (k : ℕ) : boxSubset (prefixBox I αtilde hα k) I := by
  rw [boxSubset_iff]
  intro i
  rw [prefixBox_apply]
  split_ifs
  · exact ⟨le_rfl, le_rfl⟩
  · have hm := (boxMem_iff.mp hα) i
    rw [RealInterval.mem_def] at hm
    simpa [RealInterval.singleton_lo, RealInterval.singleton_hi] using hm

/-- Monotonicity of prefix boxes `prefixBox I αtilde hα` in the prefix index `k`. -/
theorem prefixBox_mono {n : ℕ} (I : Box n) (αtilde : Fin n → ℝ) (hα : boxMem I αtilde)
    {j k : ℕ} (hjk : j ≤ k) :
    boxSubset (prefixBox I αtilde hα j) (prefixBox I αtilde hα k) := by
  rw [boxSubset_iff]
  intro i
  rw [prefixBox_apply, prefixBox_apply]
  by_cases hij : i.val < j <;> by_cases hik : i.val < k
  · simp [hij, hik]
  · exact absurd (lt_of_lt_of_le hij hjk) hik
  · simp only [hij, hik, ↓reduceIte, RealInterval.singleton_lo, RealInterval.singleton_hi]
    exact (RealInterval.mem_def _ _).mp ((boxMem_iff.mp hα) i)
  · simp [hij, hik]

/-- Each point `coordPath α αtilde k` lies in `prefixBox I αtilde hαtilde k`. -/
theorem coordPath_mem_prefixBox {n : ℕ} {I : Box n} {α αtilde : Fin n → ℝ}
    (hα : boxMem I α) (hαtilde : boxMem I αtilde) (k : ℕ) :
    boxMem (prefixBox I αtilde hαtilde k) (coordPath α αtilde k) := by
  rw [boxMem_iff]
  intro i
  rw [prefixBox_apply, coordPath_apply]
  split_ifs
  · exact (boxMem_iff.mp hα) i
  · exact (RealInterval.mem_singleton _ _).mpr rfl

/-- Updating the `k`-th coordinate of `coordPath α αtilde k.val` within `[αtilde k, α k]` stays in
`prefixBox I αtilde hαtilde (k.val + 1)`. -/
theorem coordPath_update_mem_prefixBox {n : ℕ} {I : Box n} {α αtilde : Fin n → ℝ}
    (hα : boxMem I α) (hαtilde : boxMem I αtilde) (k : Fin n) {t : ℝ}
    (ht : t ∈ Set.uIcc (αtilde k) (α k)) :
    boxMem (prefixBox I αtilde hαtilde (k.val + 1))
      (Function.update (coordPath α αtilde k.val) k t) := by
  rw [boxMem_iff]
  intro i
  rw [prefixBox_apply]
  by_cases hik : i = k
  · subst hik
    simp only [Nat.lt_add_one, ↓reduceIte, Function.update_self]
    have h1 : (I i).mem (αtilde i) := (boxMem_iff.mp hαtilde) i
    have h2 : (I i).mem (α i) := (boxMem_iff.mp hα) i
    rw [RealInterval.mem_def] at h1 h2 ⊢
    rcases Set.mem_uIcc.mp ht with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · exact ⟨le_trans h1.1 hlo, le_trans hhi h2.2⟩
    · exact ⟨le_trans h2.1 hlo, le_trans hhi h1.2⟩
  · rw [Function.update_of_ne hik, coordPath_apply]
    have hne : i.val ≠ k.val := Fin.val_ne_of_ne hik
    have hiff : i.val < k.val + 1 ↔ i.val < k.val := by omega
    simp only [hiff]
    split_ifs
    · exact (boxMem_iff.mp hα) i
    · exact (RealInterval.mem_singleton _ _).mpr rfl

/-- Convex interpolation between `coordPath α αtilde k.val` and `coordPath α αtilde (k.val + 1)`
lies in `boxSet (prefixBox I αtilde hαtilde (k.val + 1))`. -/
theorem coordPath_segment_mem_prefixBox {n : ℕ} {I : Box n} {α αtilde : Fin n → ℝ}
    (hα : boxMem I α) (hαtilde : boxMem I αtilde) (k : Fin n) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (1 - θ) • coordPath α αtilde k.val + θ • coordPath α αtilde (k.val + 1) ∈
      boxSet (prefixBox I αtilde hαtilde (k.val + 1)) := by
  rw [mem_boxSet_iff]
  have hseg :
      (1 - θ) • coordPath α αtilde k.val + θ • coordPath α αtilde (k.val + 1) =
        Function.update (coordPath α αtilde k.val) k ((1 - θ) * αtilde k + θ * α k) := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coordPath_apply]
    by_cases hik : i = k
    · subst hik; simp
    · rw [Function.update_of_ne hik, coordPath_apply]
      have hne : i.val ≠ k.val := Fin.val_ne_of_ne hik
      have hiff : i.val < k.val + 1 ↔ i.val < k.val := by omega
      simp only [hiff]
      split_ifs <;> ring
  rw [hseg]
  refine coordPath_update_mem_prefixBox hα hαtilde k ?_
  rcases le_total (αtilde k) (α k) with hle | hle
  · rw [Set.uIcc_of_le hle, Set.mem_Icc]
    exact ⟨by nlinarith [hθ.1, hθ.2], by nlinarith [hθ.1, hθ.2]⟩
  · rw [Set.uIcc_of_ge hle, Set.mem_Icc]
    exact ⟨by nlinarith [hθ.1, hθ.2], by nlinarith [hθ.1, hθ.2]⟩

/-! ### Partial derivatives, Hessian entries, and one-dimensional slice calculus -/

/-- Coordinate partial derivative `\partial_j g(x) = Dg(x)(e_j)`. -/
noncomputable def partialDeriv {n : ℕ} (g : (Fin n → ℝ) → ℝ) (j : Fin n) (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ g x (Pi.single j 1)

/-- Unfolding equation for `partialDeriv`. -/
theorem partialDeriv_def {n : ℕ} (g : (Fin n → ℝ) → ℝ) (j : Fin n) (x : Fin n → ℝ) :
    partialDeriv g j x = fderiv ℝ g x (Pi.single j 1) := by rw [partialDeriv]

/-- Second partial derivative `H_{j,k}(x) = \partial_j (\partial_k g)(x)`. -/
noncomputable def hessianEntry {n : ℕ} (g : (Fin n → ℝ) → ℝ) (j k : Fin n) (x : Fin n → ℝ) :
    ℝ :=
  partialDeriv (partialDeriv g k) j x

/-- Unfolding equation for `hessianEntry`. -/
theorem hessianEntry_def {n : ℕ} (g : (Fin n → ℝ) → ℝ) (j k : Fin n) (x : Fin n → ℝ) :
    hessianEntry g j k x = partialDeriv (partialDeriv g k) j x := by rw [hessianEntry]

private lemma partialDeriv_eq_comp_fderiv {n : ℕ} (g : (Fin n → ℝ) → ℝ) (k : Fin n) :
    partialDeriv g k =
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ))) ∘ fderiv ℝ g := by
  ext x
  rw [Function.comp_apply, partialDeriv_def, ContinuousLinearMap.apply_apply]

/-- Coordinate partial derivative of a `C^2` function is `C^1`. -/
lemma contDiffAt_partialDeriv {n : ℕ} {g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hg : ContDiffAt ℝ 2 g x) (k : Fin n) : ContDiffAt ℝ 1 (partialDeriv g k) x := by
  rw [partialDeriv_eq_comp_fderiv]
  have hf : ContDiffAt ℝ 1 (fderiv ℝ g) x := hg.fderiv_right (by norm_num)
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ))).contDiff.contDiffAt.comp x hf

/-- Representation of `hessianEntry g j k x` as the bilinear second Fréchet derivative
applied to `(e_j, e_k)` when `g` is `C^2` at `x`. -/
theorem hessianEntry_eq_sndFDeriv {n : ℕ} {g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hg : ContDiffAt ℝ 2 g x) (j k : Fin n) :
    hessianEntry g j k x = fderiv ℝ (fderiv ℝ g) x (Pi.single j 1) (Pi.single k 1) := by
  have hf : ContDiffAt ℝ 1 (fderiv ℝ g) x := hg.fderiv_right (by norm_num)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ g) x := hf.differentiableAt one_ne_zero
  let L : ((Fin n → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ))
  have hderiv : HasFDerivAt (partialDeriv g k) (L.comp (fderiv ℝ (fderiv ℝ g) x)) x := by
    rw [partialDeriv_eq_comp_fderiv]
    exact L.hasFDerivAt.comp x hdiff.hasFDerivAt
  rw [hessianEntry_def, partialDeriv_def, hderiv.fderiv, ContinuousLinearMap.comp_apply]
  rfl

/-- Symmetry of second partial derivatives `\partial_j (\partial_k g)(x) =
\partial_k (\partial_j g)(x)` for `C^2` functions (Schwarz's theorem). -/
theorem hessianEntry_symm {n : ℕ} {g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hg : ContDiffAt ℝ 2 g x) (j k : Fin n) :
    hessianEntry g j k x = hessianEntry g k j x := by
  rw [hessianEntry_eq_sndFDeriv hg j k, hessianEntry_eq_sndFDeriv hg k j]
  exact hg.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])
    (Pi.single j 1) (Pi.single k 1)

private lemma update_eq_add_smul {n : ℕ} (y : Fin n → ℝ) (k : Fin n) :
    (fun s : ℝ ↦ Function.update y k s) =
      fun s ↦ Function.update y k 0 + s • Pi.single k (1 : ℝ) := by
  ext s i
  by_cases hik : i = k
  · subst hik; simp
  · simp [Function.update_of_ne hik, Pi.single_eq_of_ne hik]

private lemma hasDerivAt_update_single {n : ℕ} (y : Fin n → ℝ) (k : Fin n) (t : ℝ) :
    HasDerivAt (fun s ↦ Function.update y k s) (Pi.single k (1 : ℝ)) t := by
  rw [update_eq_add_smul]
  have h := (hasDerivAt_id t).smul_const (Pi.single k (1 : ℝ) : Fin n → ℝ)
  convert (hasDerivAt_const t (Function.update y k 0)).add h <;> simp

private lemma contDiff_update {n : ℕ} (y : Fin n → ℝ) (k : Fin n) :
    ContDiff ℝ 2 (fun s : ℝ ↦ Function.update y k s) := by
  rw [update_eq_add_smul]
  exact contDiff_const.add (contDiff_id.smul contDiff_const)

private lemma hasDerivAt_comp_update {n : ℕ} {g : (Fin n → ℝ) → ℝ} {y : Fin n → ℝ} {k : Fin n}
    {t : ℝ} (hg : DifferentiableAt ℝ g (Function.update y k t)) :
    HasDerivAt (fun s ↦ g (Function.update y k s))
      (partialDeriv g k (Function.update y k t)) t := by
  rw [partialDeriv_def]
  exact hg.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_update_single y k t)

private lemma deriv_comp_update {n : ℕ} {g : (Fin n → ℝ) → ℝ} {y : Fin n → ℝ} {k : Fin n} {t : ℝ}
    (hg : DifferentiableAt ℝ g (Function.update y k t)) :
    deriv (fun s ↦ g (Function.update y k s)) t = partialDeriv g k (Function.update y k t) :=
  (hasDerivAt_comp_update hg).deriv

private lemma exists_coord_taylor_remainder {n : ℕ} {g : (Fin n → ℝ) → ℝ} {y : Fin n → ℝ}
    {k : Fin n} {a b : ℝ}
    (hg : ∀ t ∈ Set.uIcc a b, ContDiffAt ℝ 2 g (Function.update y k t)) :
    ∃ t ∈ Set.uIcc a b,
      g (Function.update y k b) - g (Function.update y k a) =
        partialDeriv g k (Function.update y k a) * (b - a) +
          (1 / 2 : ℝ) * hessianEntry g k k (Function.update y k t) * (b - a) ^ 2 := by
  by_cases hab : a = b
  · subst hab
    exact ⟨a, Set.left_mem_uIcc, by ring⟩
  · let φ : ℝ → ℝ := fun s ↦ g (Function.update y k s)
    have hφ_at : ∀ t ∈ Set.uIcc a b, ContDiffAt ℝ 2 φ t := fun t ht ↦
      (hg t ht).comp t (contDiff_update y k).contDiffAt
    have hφ_on : ContDiffOn ℝ 2 φ (Set.uIcc a b) := fun t ht ↦ (hφ_at t ht).contDiffWithinAt
    obtain ⟨t, ht_uoo, ht_eq⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hab hφ_on
    have ht_ucc : t ∈ Set.uIcc a b := Set.Ioo_subset_Icc_self ht_uoo
    have hu : UniqueDiffOn ℝ (Set.uIcc a b) := uniqueDiffOn_uIcc hab
    have ha_diff1 : ContDiffAt ℝ 1 φ a := (hφ_at a Set.left_mem_uIcc).of_le (by norm_num)
    have h_it1 : iteratedDerivWithin 1 φ (Set.uIcc a b) a = deriv φ a := by
      rw [iteratedDerivWithin_eq_iteratedDeriv hu ha_diff1 Set.left_mem_uIcc, iteratedDeriv_one]
    have h_deriv_a : deriv φ a = partialDeriv g k (Function.update y k a) :=
      deriv_comp_update ((hg a Set.left_mem_uIcc).differentiableAt two_ne_zero)
    have h_ev : deriv φ =ᶠ[𝓝 t] fun s ↦ partialDeriv g k (Function.update y k s) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht_uoo] with s hs
      exact deriv_comp_update ((hg s (Set.Ioo_subset_Icc_self hs)).differentiableAt two_ne_zero)
    have h_it2 : iteratedDeriv 2 φ t = hessianEntry g k k (Function.update y k t) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, h_ev.deriv_eq]
      exact deriv_comp_update ((contDiffAt_partialDeriv (hg t ht_ucc) k).differentiableAt
        one_ne_zero)
    rw [taylorWithinEval_succ, taylor_within_zero_eval, h_it1, h_deriv_a, h_it2] at ht_eq
    refine ⟨t, ht_ucc, ?_⟩
    have hfact : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
    rw [hfact] at ht_eq
    simp only [Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.cast_one, mul_one, inv_one,
      pow_one, one_mul, smul_eq_mul] at ht_eq
    linarith [ht_eq]

private lemma coord_mvt_lt {n : ℕ} {h : (Fin n → ℝ) → ℝ} {y : Fin n → ℝ} {j : Fin n}
    {a b : ℝ} (hab : a < b)
    (hh : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ h (Function.update y j t)) :
    ∃ t ∈ Set.Icc a b,
      h (Function.update y j b) - h (Function.update y j a) =
        partialDeriv h j (Function.update y j t) * (b - a) := by
  have hc : ContinuousOn (fun s ↦ h (Function.update y j s)) (Set.Icc a b) := fun s hs ↦
    ((hh s hs).continuousAt.comp (contDiff_update y j).continuous.continuousAt).continuousWithinAt
  have hd : ∀ s ∈ Set.Ioo a b, HasDerivAt (fun t ↦ h (Function.update y j t))
      (partialDeriv h j (Function.update y j s)) s := fun s hs ↦
    hasDerivAt_comp_update (hh s (Set.Ioo_subset_Icc_self hs))
  obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope _ _ hab hc hd
  exact ⟨t, Set.Ioo_subset_Icc_self ht,
    by rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]⟩

private lemma exists_coord_partialDeriv_mvt {n : ℕ} {h : (Fin n → ℝ) → ℝ} {y : Fin n → ℝ}
    {j : Fin n} {a b : ℝ}
    (hh : ∀ t ∈ Set.uIcc a b, DifferentiableAt ℝ h (Function.update y j t)) :
    ∃ t ∈ Set.uIcc a b,
      h (Function.update y j b) - h (Function.update y j a) =
        partialDeriv h j (Function.update y j t) * (b - a) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · obtain ⟨t, ht, heq⟩ := coord_mvt_lt hab (Set.uIcc_of_le hab.le ▸ hh)
    exact ⟨t, Set.uIcc_of_le hab.le ▸ ht, heq⟩
  · exact ⟨a, Set.left_mem_uIcc, by ring⟩
  · obtain ⟨t, ht, heq⟩ := coord_mvt_lt hba (Set.uIcc_of_ge hba.le ▸ hh)
    exact ⟨t, Set.uIcc_of_ge hba.le ▸ ht, by linarith⟩

private lemma vec_eq_sum_pi_single' {n : ℕ} (v : Fin n → ℝ) :
    v = ∑ j : Fin n, v j • Pi.single j (1 : ℝ) := by
  ext i; simp [Pi.single_apply]

private lemma fderiv_eq_sum_partialDeriv {n : ℕ} (g : (Fin n → ℝ) → ℝ) (x δ : Fin n → ℝ) :
    fderiv ℝ g x δ = ∑ k : Fin n, partialDeriv g k x * δ k := by
  conv_lhs => rw [vec_eq_sum_pi_single' δ, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, smul_eq_mul, partialDeriv_def, mul_comm]

private lemma fderiv_proj_eq {n m : ℕ} {p : (Fin n → ℝ) → (Fin m → ℝ)} {x : Fin n → ℝ}
    (hp : DifferentiableAt ℝ p x) (δ : Fin n → ℝ) (ℓ : Fin m) :
    fderiv ℝ p x δ ℓ = fderiv ℝ (fun y ↦ p y ℓ) x δ := by
  let projL : (Fin m → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) ℓ
  have hderiv : HasFDerivAt (fun y ↦ p y ℓ) (projL.comp (fderiv ℝ p x)) x :=
    projL.hasFDerivAt.comp x hp.hasFDerivAt
  rw [hderiv.fderiv, ContinuousLinearMap.comp_apply]
  rfl

/-! ### Interval Hessian enclosures and the three analytic bounds -/

/-- Index set of strictly upper-triangular coordinate pairs `(j, k)` with `j < k`. -/
def offDiagLt (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ p.1 < p.2

@[simp, grind =]
lemma mem_offDiagLt {n : ℕ} {p : Fin n × Fin n} :
    p ∈ offDiagLt n ↔ p.1 < p.2 := by
  rw [offDiagLt, Finset.mem_filter]
  simp

/-- Interval enclosure predicate `g(S) ⊆ B` for a scalar function `g` on a box `S`. -/
def IntervalEncloses {n : ℕ} (g : (Fin n → ℝ) → ℝ) (S : Box n) (B : RealInterval) : Prop :=
  ∀ x, boxMem S x → B.mem (g x)

/-- Unfolding equation for `IntervalEncloses`. -/
theorem intervalEncloses_def {n : ℕ} (g : (Fin n → ℝ) → ℝ) (S : Box n) (B : RealInterval) :
    IntervalEncloses g S B = ∀ x, boxMem S x → B.mem (g x) := by rw [IntervalEncloses]

@[simp, grind =]
lemma intervalEncloses_iff {n : ℕ} {g : (Fin n → ℝ) → ℝ} {S : Box n} {B : RealInterval} :
    IntervalEncloses g S B ↔ ∀ x, boxMem S x → B.mem (g x) := by rw [IntervalEncloses]

/-- Soundness of an interval Hessian operator `H` for `p` over all subboxes `S ⊆ I`. -/
def IsIntervalHessianEnclosure {n m : ℕ} (p : (Fin n → ℝ) → (Fin m → ℝ))
    (H : Box n → Fin m → Fin n → Fin n → RealInterval) (I : Box n) : Prop :=
  ∀ S, boxSubset S I → ∀ ℓ j k,
    IntervalEncloses (hessianEntry (fun x ↦ p x ℓ) j k) S (H S ℓ j k)

/-- Unfolding equation for `IsIntervalHessianEnclosure`. -/
theorem isIntervalHessianEnclosure_def {n m : ℕ} (p : (Fin n → ℝ) → (Fin m → ℝ))
    (H : Box n → Fin m → Fin n → Fin n → RealInterval) (I : Box n) :
    IsIntervalHessianEnclosure p H I =
      ∀ S, boxSubset S I → ∀ ℓ j k,
        IntervalEncloses (hessianEntry (fun x ↦ p x ℓ) j k) S (H S ℓ j k) := by
  rw [IsIntervalHessianEnclosure]

@[simp, grind =]
lemma isIntervalHessianEnclosure_iff {n m : ℕ} {p : (Fin n → ℝ) → (Fin m → ℝ)}
    {H : Box n → Fin m → Fin n → Fin n → RealInterval} {I : Box n} :
    IsIntervalHessianEnclosure p H I ↔
      ∀ S, boxSubset S I → ∀ ℓ j k,
        IntervalEncloses (hessianEntry (fun x ↦ p x ℓ) j k) S (H S ℓ j k) := by
  rw [IsIntervalHessianEnclosure]

/-- Symmetry of the interval Hessian matrix `[H_ℓ](S)` (`[H_{ℓ,kj}] = [H_{ℓ,jk}]`). -/
def IsIntervalHessianSymm {n m : ℕ}
    (H : Box n → Fin m → Fin n → Fin n → RealInterval) (S : Box n) (ℓ : Fin m) : Prop :=
  ∀ j k, H S ℓ k j = H S ℓ j k

/-- Unfolding equation for `IsIntervalHessianSymm`. -/
theorem isIntervalHessianSymm_def {n m : ℕ}
    (H : Box n → Fin m → Fin n → Fin n → RealInterval) (S : Box n) (ℓ : Fin m) :
    IsIntervalHessianSymm H S ℓ = ∀ j k, H S ℓ k j = H S ℓ j k := by
  rw [IsIntervalHessianSymm]

/-- Inclusion monotonicity of the interval Hessian enclosure over subboxes `S ⊆ I`. -/
def IsIntervalHessianMono {n m : ℕ}
    (H : Box n → Fin m → Fin n → Fin n → RealInterval) (I : Box n) : Prop :=
  ∀ S, boxSubset S I → ∀ ℓ j k, intervalSubset (H S ℓ j k) (H I ℓ j k)

/-- Unfolding equation for `IsIntervalHessianMono`. -/
theorem isIntervalHessianMono_def {n m : ℕ}
    (H : Box n → Fin m → Fin n → Fin n → RealInterval) (I : Box n) :
    IsIntervalHessianMono H I =
      ∀ S, boxSubset S I → ∀ ℓ j k, intervalSubset (H S ℓ j k) (H I ℓ j k) := by
  rw [IsIntervalHessianMono]

/-- Symmetry of the displacement box `Δ = boxDisp I αtilde` around zero (`αtilde = mid(I)`). -/
def IsSymmBoxDisp {n : ℕ} (I : Box n) (αtilde : Fin n → ℝ) : Prop :=
  ∀ i, IsSymmInterval (boxDisp I αtilde i)

/-- Unfolding equation for `IsSymmBoxDisp`. -/
theorem isSymmBoxDisp_def {n : ℕ} (I : Box n) (αtilde : Fin n → ℝ) :
    IsSymmBoxDisp I αtilde = ∀ i, IsSymmInterval (boxDisp I αtilde i) := by
  rw [IsSymmBoxDisp]

/-- Characterization of `IsSymmBoxDisp I αtilde` as `αtilde` matching the box midpoint. -/
theorem isSymmBoxDisp_iff_mid_eq {n : ℕ} {I : Box n} {αtilde : Fin n → ℝ} :
    IsSymmBoxDisp I αtilde ↔ ∀ i, (I i).mid = αtilde i := by
  rw [isSymmBoxDisp_def]
  refine forall_congr' fun i ↦ ?_
  rw [isSymmInterval_iff_mid_eq_zero, boxDisp_apply, RealInterval.mid_sub,
    RealInterval.mid_singleton, sub_eq_zero]

/-- Classical interval quadratic-form Hessian bound
`R_{ℓ,classic} = (1/2) * Δᵀ ([H_ℓ](I) Δ)` of `\eqref{eq:interval_quadratic_form}`. -/
noncomputable def classicHessianBound {n m : ℕ}
    (H : Box n → Fin m → Fin n → Fin n → RealInterval)
    (I : Box n) (αtilde : Fin n → ℝ) (ℓ : Fin m) : RealInterval :=
  let Δ := boxDisp I αtilde
  RealInterval.smul (1 / 2 : ℝ)
    (intervalSum Finset.univ fun j ↦
      (Δ j).mul (intervalSum Finset.univ fun k ↦ (H I ℓ j k).mul (Δ k)))

/-- Unfolding equation for `classicHessianBound`. -/
theorem classicHessianBound_def {n m : ℕ}
    (H : Box n → Fin m → Fin n → Fin n → RealInterval)
    (I : Box n) (αtilde : Fin n → ℝ) (ℓ : Fin m) :
    classicHessianBound H I αtilde ℓ =
      RealInterval.smul (1 / 2 : ℝ)
        (intervalSum Finset.univ fun j ↦
          (boxDisp I αtilde j).mul
            (intervalSum Finset.univ fun k ↦ (H I ℓ j k).mul (boxDisp I αtilde k))) := by
  rw [classicHessianBound]

/-- Elementwise double-sum quadratic-form bound
`(1/2) * ∑_{j,k} ([H_{ℓ,jk}](I) Δ_j) Δ_k`. -/
noncomputable def classicDoubleSumBound {n m : ℕ}
    (H : Box n → Fin m → Fin n → Fin n → RealInterval)
    (I : Box n) (αtilde : Fin n → ℝ) (ℓ : Fin m) : RealInterval :=
  let Δ := boxDisp I αtilde
  RealInterval.smul (1 / 2 : ℝ)
    (intervalSum Finset.univ fun j ↦
      intervalSum Finset.univ fun k ↦ ((H I ℓ j k).mul (Δ j)).mul (Δ k))

/-- Unfolding equation for `classicDoubleSumBound`. -/
theorem classicDoubleSumBound_def {n m : ℕ}
    (H : Box n → Fin m → Fin n → Fin n → RealInterval)
    (I : Box n) (αtilde : Fin n → ℝ) (ℓ : Fin m) :
    classicDoubleSumBound H I αtilde ℓ =
      RealInterval.smul (1 / 2 : ℝ)
        (intervalSum Finset.univ fun j ↦
          intervalSum Finset.univ fun k ↦
            ((H I ℓ j k).mul (boxDisp I αtilde j)).mul (boxDisp I αtilde k)) := by
  rw [classicDoubleSumBound]

/-- Expanded interval Hessian bound `R_{ℓ,expand}` of `\eqref{eq:expanded_interval_hessian}`. -/
noncomputable def expandHessianBound {n m : ℕ}
    (H : Box n → Fin m → Fin n → Fin n → RealInterval)
    (I : Box n) (αtilde : Fin n → ℝ) (ℓ : Fin m) : RealInterval :=
  let Δ := boxDisp I αtilde
  (intervalSum (offDiagLt n) fun jk ↦
      ((H I ℓ jk.2 jk.1).mul (Δ jk.1)).mul (Δ jk.2)).add
    (RealInterval.smul (1 / 2 : ℝ)
      (intervalSum Finset.univ fun k ↦ (H I ℓ k k).mul (Δ k).sq))

/-- Unfolding equation for `expandHessianBound`. -/
theorem expandHessianBound_def {n m : ℕ}
    (H : Box n → Fin m → Fin n → Fin n → RealInterval)
    (I : Box n) (αtilde : Fin n → ℝ) (ℓ : Fin m) :
    expandHessianBound H I αtilde ℓ =
      (intervalSum (offDiagLt n) fun jk ↦
          ((H I ℓ jk.2 jk.1).mul (boxDisp I αtilde jk.1)).mul (boxDisp I αtilde jk.2)).add
        (RealInterval.smul (1 / 2 : ℝ)
          (intervalSum Finset.univ fun k ↦ (H I ℓ k k).mul (boxDisp I αtilde k).sq)) := by
  rw [expandHessianBound]

/-- Path-based interval Hessian bound `R_{ℓ,path}` of `\eqref{eq:path_based_hessian}`. -/
noncomputable def pathHessianBound {n m : ℕ}
    (H : Box n → Fin m → Fin n → Fin n → RealInterval)
    (I : Box n) (αtilde : Fin n → ℝ) (hα : boxMem I αtilde) (ℓ : Fin m) : RealInterval :=
  let Δ := boxDisp I αtilde
  (intervalSum (offDiagLt n) fun jk ↦
      ((H (prefixBox I αtilde hα (jk.1.val + 1)) ℓ jk.2 jk.1).mul (Δ jk.1)).mul (Δ jk.2)).add
    (RealInterval.smul (1 / 2 : ℝ)
      (intervalSum Finset.univ fun k ↦
        (H (prefixBox I αtilde hα (k.val + 1)) ℓ k k).mul (Δ k).sq))

/-- Unfolding equation for `pathHessianBound`. -/
theorem pathHessianBound_def {n m : ℕ}
    (H : Box n → Fin m → Fin n → Fin n → RealInterval)
    (I : Box n) (αtilde : Fin n → ℝ) (hα : boxMem I αtilde) (ℓ : Fin m) :
    pathHessianBound H I αtilde hα ℓ =
      (intervalSum (offDiagLt n) fun jk ↦
          ((H (prefixBox I αtilde hα (jk.1.val + 1)) ℓ jk.2 jk.1).mul (boxDisp I αtilde jk.1)).mul
            (boxDisp I αtilde jk.2)).add
        (RealInterval.smul (1 / 2 : ℝ)
          (intervalSum Finset.univ fun k ↦
            (H (prefixBox I αtilde hα (k.val + 1)) ℓ k k).mul (boxDisp I αtilde k).sq)) := by
  rw [pathHessianBound]

/-! ### Path-based Hessian bound and soundness theorems -/

private lemma taylorRemainderVec_eq_path_sum {n m : ℕ} {p : (Fin n → ℝ) → (Fin m → ℝ)}
    {I : Box n} {U : Set (Fin n → ℝ)} (hU : IsOpen U) (hIU : boxSet I ⊆ U)
    (hp : ContDiffOn ℝ 2 p U) {α αtilde : Fin n → ℝ}
    (hα : boxMem I α) (hαtilde : boxMem I αtilde) (ℓ : Fin m) :
    ∃ (η : Fin n → Fin n → Fin n → ℝ) (ξ : Fin n → Fin n → ℝ),
      (∀ j k : Fin n, j < k →
        boxMem (prefixBox I αtilde hαtilde (j.val + 1)) (η j k)) ∧
      (∀ k : Fin n, boxMem (prefixBox I αtilde hαtilde (k.val + 1)) (ξ k)) ∧
      taylorRemainderVec p α αtilde ℓ =
        (∑ jk ∈ offDiagLt n,
          hessianEntry (fun x ↦ p x ℓ) jk.2 jk.1 (η jk.1 jk.2) *
            (α jk.1 - αtilde jk.1) * (α jk.2 - αtilde jk.2)) +
          (1 / 2 : ℝ) * ∑ k : Fin n,
            hessianEntry (fun x ↦ p x ℓ) k k (ξ k) * (α k - αtilde k) ^ 2 := by
  let g : (Fin n → ℝ) → ℝ := fun x ↦ p x ℓ
  have hg_U : ContDiffOn ℝ 2 g U :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) ℓ).contDiff.comp_contDiffOn hp
  have hg_box : ∀ x, boxMem I x → ContDiffAt ℝ 2 g x := fun x hx ↦
    hg_U.contDiffAt (hU.mem_nhds (hIU (mem_boxSet_iff.mpr hx)))
  have hp_at : DifferentiableAt ℝ p αtilde :=
    (hp.contDiffAt (hU.mem_nhds (hIU (mem_boxSet_iff.mpr hαtilde)))).differentiableAt two_ne_zero
  have hdiag : ∀ k : Fin n, ∃ ξk,
      boxMem (prefixBox I αtilde hαtilde (k.val + 1)) ξk ∧
      g (coordPath α αtilde (k.val + 1)) - g (coordPath α αtilde k.val) =
        partialDeriv g k (coordPath α αtilde k.val) * (α k - αtilde k) +
          (1 / 2 : ℝ) * hessianEntry g k k ξk * (α k - αtilde k) ^ 2 := by
    intro k
    obtain ⟨t, ht, ht_eq⟩ := exists_coord_taylor_remainder (g := g)
      (y := coordPath α αtilde k.val) (k := k) fun t ht ↦ hg_box _ (boxMem_of_boxSubset
        (prefixBox_subset I αtilde hαtilde (k.val + 1))
        (coordPath_update_mem_prefixBox hα hαtilde k ht))
    refine ⟨Function.update (coordPath α αtilde k.val) k t,
      coordPath_update_mem_prefixBox hα hαtilde k ht, ?_⟩
    rw [coordPath_succ_eq_update]; rwa [coordPath_eq_update_self] at ht_eq
  choose ξ hξ_mem hξ_eq using hdiag
  have hoff : ∀ k j : Fin n, ∃ ηjk,
      boxMem (prefixBox I αtilde hαtilde (j.val + 1)) ηjk ∧
      partialDeriv g k (coordPath α αtilde (j.val + 1)) -
          partialDeriv g k (coordPath α αtilde j.val) =
        hessianEntry g k j ηjk * (α j - αtilde j) := by
    intro k j
    have hcd : ∀ t ∈ Set.uIcc (αtilde j) (α j),
        ContDiffAt ℝ 2 g (Function.update (coordPath α αtilde j.val) j t) := fun t ht ↦
      hg_box _ (boxMem_of_boxSubset (prefixBox_subset I αtilde hαtilde (j.val + 1))
        (coordPath_update_mem_prefixBox hα hαtilde j ht))
    obtain ⟨t, ht, ht_eq⟩ := exists_coord_partialDeriv_mvt (h := partialDeriv g k)
      (y := coordPath α αtilde j.val) (j := j)
      fun t ht ↦ (contDiffAt_partialDeriv (hcd t ht) k).differentiableAt one_ne_zero
    refine ⟨Function.update (coordPath α αtilde j.val) j t,
      coordPath_update_mem_prefixBox hα hαtilde j ht, ?_⟩
    rw [coordPath_succ_eq_update]; rw [coordPath_eq_update_self] at ht_eq
    rw [ht_eq, ← hessianEntry_def, hessianEntry_symm (hcd t ht) j k]
  choose η' hη_mem hη_eq using fun (j k : Fin n) ↦ hoff k j
  refine ⟨η', ξ, fun j k _ ↦ hη_mem j k, hξ_mem, ?_⟩
  rw [taylorRemainderVec_apply, fderiv_proj_eq hp_at, fderiv_eq_sum_partialDeriv g αtilde]
  have htele : g α - g αtilde =
      ∑ k : Fin n, (g (coordPath α αtilde (k.val + 1)) - g (coordPath α αtilde k.val)) := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ g (coordPath α αtilde (k + 1)) -
      g (coordPath α αtilde k)), Finset.sum_range_sub (fun k ↦ g (coordPath α αtilde k)) n,
      coordPath_self_len, coordPath_zero]
  have hsub : g α - g αtilde - ∑ k : Fin n, partialDeriv g k αtilde * (α k - αtilde k) =
      ∑ k : Fin n, (partialDeriv g k (coordPath α αtilde k.val) - partialDeriv g k αtilde) *
          (α k - αtilde k) +
        (1 / 2 : ℝ) * ∑ k : Fin n, hessianEntry g k k (ξ k) * (α k - αtilde k) ^ 2 := by
    rw [htele]; simp_rw [hξ_eq]
    rw [Finset.sum_add_distrib, add_sub_right_comm, ← Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ by ring
  change g α - g αtilde - ∑ k : Fin n, partialDeriv g k αtilde * (α - αtilde) k = _
  simp only [Pi.sub_apply]
  rw [hsub]
  have hgrad : ∀ k : Fin n,
      (partialDeriv g k (coordPath α αtilde k.val) - partialDeriv g k αtilde) * (α k - αtilde k) =
        ∑ j ∈ Finset.Iio k,
          hessianEntry g k j (η' j k) * (α j - αtilde j) * (α k - αtilde k) := by
    intro k
    have htele_k : partialDeriv g k (coordPath α αtilde k.val) - partialDeriv g k αtilde =
        ∑ j ∈ Finset.Iio k, (partialDeriv g k (coordPath α αtilde (j.val + 1)) -
          partialDeriv g k (coordPath α αtilde j.val)) := by
      have h1 : partialDeriv g k (coordPath α αtilde k.val) - partialDeriv g k αtilde =
          ∑ j ∈ Finset.range k.val, (partialDeriv g k (coordPath α αtilde (j + 1)) -
            partialDeriv g k (coordPath α αtilde j)) := by
        rw [Finset.sum_range_sub (fun j ↦ partialDeriv g k (coordPath α αtilde j)) k.val,
          coordPath_zero]
      rw [h1]
      exact Finset.sum_bij (fun (j : ℕ) hj ↦ ⟨j, lt_trans (Finset.mem_range.mp hj) k.isLt⟩)
        (fun j hj ↦ Finset.mem_Iio.mpr (Fin.mk_lt_mk.mpr (Finset.mem_range.mp hj)))
        (fun a _ b _ hab ↦ by simpa using congrArg Fin.val hab)
        (fun j hj ↦ ⟨j.val, Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_Iio.mp hj)), rfl⟩)
        (fun _ _ ↦ rfl)
    rw [htele_k, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hη_eq j k]
  simp_rw [hgrad]
  congr 1
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun (p : Σ _ : Fin n, Fin n) _ ↦ (p.2, p.1))
    (fun p hp ↦ mem_offDiagLt.mpr (Finset.mem_Iio.mp (Finset.mem_sigma.mp hp).2))
    (fun p₁ _ p₂ _ h ↦ by
      cases p₁; cases p₂; simp only [Prod.mk.injEq] at h
      rcases h with ⟨h1, h2⟩; subst h1; subst h2; rfl)
    (fun p hp ↦ ⟨⟨p.2, p.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
      Finset.mem_Iio.mpr (mem_offDiagLt.mp hp)⟩, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Componentwise path-based Hessian enclosure theorem (`thm:path_hessian`): for any `C^2`
function `p` on an open neighborhood `U ⊇ boxSet I`, any `α ∈ boxSet I`, and any sound
interval Hessian `H`, the `ℓ`-th component of the Taylor remainder `taylorRemainderVec p α αtilde`
belongs to `pathHessianBound H I αtilde hαtilde ℓ`. -/
theorem mem_pathHessianBound {n m : ℕ} {p : (Fin n → ℝ) → (Fin m → ℝ)}
    {H : Box n → Fin m → Fin n → Fin n → RealInterval} {I : Box n} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (hIU : boxSet I ⊆ U) (hp : ContDiffOn ℝ 2 p U)
    (hH : IsIntervalHessianEnclosure p H I) {α αtilde : Fin n → ℝ}
    (hα : boxMem I α) (hαtilde : boxMem I αtilde) (ℓ : Fin m) :
    (pathHessianBound H I αtilde hαtilde ℓ).mem (taylorRemainderVec p α αtilde ℓ) := by
  obtain ⟨η, ξ, hη, hξ, heq⟩ := taylorRemainderVec_eq_path_sum hU hIU hp hα hαtilde ℓ
  rw [heq, pathHessianBound_def]
  have hδ : ∀ i : Fin n, (boxDisp I αtilde i).mem (α i - αtilde i) := fun i ↦
    (boxMem_iff.mp (boxMem_boxDisp hα)) i
  refine RealInterval.mem_add ?_ ?_
  · refine mem_intervalSum fun jk hjk ↦ ?_
    have hη_mem := hη jk.1 jk.2 (mem_offDiagLt.mp hjk)
    have hH_mem :=
      hH (prefixBox I αtilde hαtilde (jk.1.val + 1)) (prefixBox_subset I αtilde hαtilde _)
        ℓ jk.2 jk.1 (η jk.1 jk.2) hη_mem
    exact RealInterval.mem_mul (RealInterval.mem_mul hH_mem (hδ jk.1)) (hδ jk.2)
  · refine RealInterval.mem_smul (mem_intervalSum fun k _ ↦ ?_)
    have hH_mem :=
      hH (prefixBox I αtilde hαtilde (k.val + 1)) (prefixBox_subset I αtilde hαtilde _)
        ℓ k k (ξ k) (hξ k)
    exact RealInterval.mem_mul hH_mem (RealInterval.mem_sq (hδ k))

/-- Vector-box version of the path-based Hessian enclosure theorem:
`taylorRemainderVec p α αtilde` lies in `fun ℓ ↦ pathHessianBound H I αtilde hαtilde ℓ`. -/
theorem taylorRemainderVec_mem_pathHessianBound {n m : ℕ} {p : (Fin n → ℝ) → (Fin m → ℝ)}
    {H : Box n → Fin m → Fin n → Fin n → RealInterval} {I : Box n} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (hIU : boxSet I ⊆ U) (hp : ContDiffOn ℝ 2 p U)
    (hH : IsIntervalHessianEnclosure p H I) {α αtilde : Fin n → ℝ}
    (hα : boxMem I α) (hαtilde : boxMem I αtilde) :
    boxMem (fun ℓ ↦ pathHessianBound H I αtilde hαtilde ℓ) (taylorRemainderVec p α αtilde) := by
  rw [boxMem_iff]
  exact fun ℓ ↦ mem_pathHessianBound hU hIU hp hH hα hαtilde ℓ

/-- Soundness of the classical interval quadratic-form bound `classicHessianBound` for arbitrary
(possibly non-symmetric) displacement boxes `Δ = boxDisp I αtilde`. -/
theorem mem_classicHessianBound {n m : ℕ} {p : (Fin n → ℝ) → (Fin m → ℝ)}
    {H : Box n → Fin m → Fin n → Fin n → RealInterval} {I : Box n} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (hIU : boxSet I ⊆ U) (hp : ContDiffOn ℝ 2 p U)
    (hH : IsIntervalHessianEnclosure p H I) {α αtilde : Fin n → ℝ}
    (hα : boxMem I α) (hαtilde : boxMem I αtilde) (ℓ : Fin m) :
    (classicHessianBound H I αtilde ℓ).mem (taylorRemainderVec p α αtilde ℓ) := by
  let g : (Fin n → ℝ) → ℝ := fun x ↦ p x ℓ
  let δ : Fin n → ℝ := α - αtilde
  let γ : ℝ → Fin n → ℝ := fun t ↦ αtilde + t • δ
  have hg_U : ContDiffOn ℝ 2 g U :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) ℓ).contDiff.comp_contDiffOn hp
  have hγ_box : ∀ t ∈ Set.uIcc (0 : ℝ) 1, boxMem I (γ t) := by
    intro t ht
    rw [Set.uIcc_of_le (zero_le_one' ℝ), Set.mem_Icc] at ht
    have hγ_conv : γ t = (1 - t) • αtilde + t • α := by
      ext i; simp only [γ, δ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    rw [hγ_conv]
    exact mem_boxSet_iff.mp ((convex_boxSet I) (mem_boxSet_iff.mpr hαtilde)
      (mem_boxSet_iff.mpr hα) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t))
  have hγ_cd : ContDiff ℝ 2 γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hφ_at : ∀ t ∈ Set.uIcc (0 : ℝ) 1, ContDiffAt ℝ 2 (g ∘ γ) t := fun t ht ↦
    (hg_U.contDiffAt (hU.mem_nhds (hIU (mem_boxSet_iff.mpr (hγ_box t ht))))).comp t
      hγ_cd.contDiffAt
  obtain ⟨t, ht_uoo, ht_eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) zero_ne_one
    fun t ht ↦ (hφ_at t ht).contDiffWithinAt
  have ht_ucc : t ∈ Set.uIcc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht_uoo
  have hγ_hasDeriv : ∀ s, HasDerivAt γ δ s := fun s ↦ by
    convert (hasDerivAt_const s αtilde).add ((hasDerivAt_id s).smul_const δ)
    · ext x; simp [γ]
    · simp
  have hφ_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, deriv (g ∘ γ) s = fderiv ℝ g (γ s) δ := fun s hs ↦
    (((hg_U.contDiffAt (hU.mem_nhds (hIU (mem_boxSet_iff.mpr (hγ_box s hs))))).differentiableAt
      two_ne_zero).hasFDerivAt.comp_hasDerivAt s (hγ_hasDeriv s)).deriv
  have h_it1 : iteratedDerivWithin 1 (g ∘ γ) (Set.uIcc 0 1) 0 = fderiv ℝ g αtilde δ := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc (zero_ne_one (α := ℝ)))
      ((hφ_at 0 Set.left_mem_uIcc).of_le (by norm_num)) Set.left_mem_uIcc, iteratedDeriv_one,
      hφ_deriv 0 Set.left_mem_uIcc]
    simp [γ]
  have h_ev : deriv (g ∘ γ) =ᶠ[𝓝 t] fun s ↦ ∑ j : Fin n, partialDeriv g j (γ s) * δ j := by
    filter_upwards [isOpen_Ioo.mem_nhds ht_uoo] with s hs
    rw [hφ_deriv s (Set.Ioo_subset_Icc_self hs), fderiv_eq_sum_partialDeriv g (γ s) δ]
  have hg_t : ContDiffAt ℝ 2 g (γ t) :=
    hg_U.contDiffAt (hU.mem_nhds (hIU (mem_boxSet_iff.mpr (hγ_box t ht_ucc))))
  have h_sum_deriv : HasDerivAt (fun s ↦ ∑ j : Fin n, partialDeriv g j (γ s) * δ j)
      (∑ j : Fin n, δ j * ∑ k : Fin n, hessianEntry g j k (γ t) * δ k) t := by
    convert HasDerivAt.sum fun j _ ↦ by
      have hcomp := (((contDiffAt_partialDeriv hg_t j).differentiableAt
        one_ne_zero).hasFDerivAt.comp_hasDerivAt t (hγ_hasDeriv t)).mul_const (δ j)
      have h_rhs : fderiv ℝ (partialDeriv g j) (γ t) δ * δ j =
          δ j * ∑ k : Fin n, hessianEntry g j k (γ t) * δ k := by
        rw [fderiv_eq_sum_partialDeriv (partialDeriv g j) (γ t) δ, mul_comm]
        exact congrArg (δ j * ·) (Finset.sum_congr rfl fun k _ ↦ by
          rw [← hessianEntry_def, hessianEntry_symm hg_t j k])
      rwa [h_rhs] at hcomp
    simp [Finset.sum_apply]
  have h_it2 : iteratedDeriv 2 (g ∘ γ) t =
      ∑ j : Fin n, δ j * ∑ k : Fin n, hessianEntry g j k (γ t) * δ k := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, h_ev.deriv_eq, h_sum_deriv.deriv]
  have hp_at : DifferentiableAt ℝ p αtilde :=
    (hp.contDiffAt (hU.mem_nhds (hIU (mem_boxSet_iff.mpr hαtilde)))).differentiableAt two_ne_zero
  have hrem_eq : taylorRemainderVec p α αtilde ℓ =
      (1 / 2 : ℝ) * ∑ j : Fin n, δ j * ∑ k : Fin n, hessianEntry g j k (γ t) * δ k := by
    rw [taylorRemainderVec_apply, fderiv_proj_eq hp_at]
    rw [taylorWithinEval_succ, taylor_within_zero_eval, h_it1, h_it2] at ht_eq
    have hγ0 : (g ∘ γ) 0 = p αtilde ℓ := by simp [g, γ]
    have hγ1 : (g ∘ γ) 1 = p α ℓ := by
      have : γ 1 = α := by ext i; simp [γ, δ]
      simp [g, this]
    have hfact : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
    rw [hγ0, hγ1, hfact] at ht_eq
    simp only [Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.cast_one, mul_one, inv_one,
      sub_zero, pow_one, one_pow, smul_eq_mul] at ht_eq
    change p α ℓ - p αtilde ℓ - fderiv ℝ g αtilde δ = _; linarith [ht_eq]
  rw [hrem_eq, classicHessianBound_def]
  have hδ_mem : ∀ i : Fin n, (boxDisp I αtilde i).mem (δ i) := fun i ↦
    (boxMem_iff.mp (boxMem_boxDisp hα)) i
  refine RealInterval.mem_smul (mem_intervalSum fun j _ ↦ RealInterval.mem_mul (hδ_mem j)
    (mem_intervalSum fun k _ ↦ RealInterval.mem_mul
      (hH I (boxSubset_iff.mpr fun _ ↦ ⟨le_rfl, le_rfl⟩) ℓ j k (γ t) (hγ_box t ht_ucc))
      (hδ_mem k)))

/-! ### Containment hierarchy (Corollary `cor:path_not_looser`) -/

/-- First inclusion of `cor:path_not_looser`: whenever `[H]` is inclusion-monotonic over prefix
boxes `prefixBox I ⊆ I`, `pathHessianBound ⊆ expandHessianBound`. -/
theorem pathHessianBound_subset_expandHessianBound {n m : ℕ}
    {H : Box n → Fin m → Fin n → Fin n → RealInterval} {I : Box n} {αtilde : Fin n → ℝ}
    (hα : boxMem I αtilde) (hMono : IsIntervalHessianMono H I) (ℓ : Fin m) :
    intervalSubset (pathHessianBound H I αtilde hα ℓ) (expandHessianBound H I αtilde ℓ) := by
  rw [pathHessianBound_def, expandHessianBound_def]
  refine intervalSubset_add ?_ ?_
  · refine intervalSubset_intervalSum fun jk _ ↦ ?_
    have hm := hMono (prefixBox I αtilde hα (jk.1.val + 1))
      (prefixBox_subset I αtilde hα _) ℓ jk.2 jk.1
    exact intervalSubset_mul (intervalSubset_mul hm (intervalSubset_refl _))
      (intervalSubset_refl _)
  · refine intervalSubset_smul (intervalSubset_intervalSum fun k _ ↦ ?_)
    have hm := hMono (prefixBox I αtilde hα (k.val + 1))
      (prefixBox_subset I αtilde hα _) ℓ k k
    exact intervalSubset_mul hm (intervalSubset_refl _)

private lemma sum_prod_offDiag_add_diag {n : ℕ} (f : Fin n → Fin n → ℝ) :
    (∑ j : Fin n, ∑ k : Fin n, f j k) =
      (∑ jk ∈ offDiagLt n, (f jk.1 jk.2 + f jk.2 jk.1)) + ∑ k : Fin n, f k k := by
  rw [← Fintype.sum_prod_type']
  have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n × Fin n))
    (fun p ↦ p.1 < p.2) (fun p ↦ f p.1 p.2)).symm
  have h2 := (Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter fun p : Fin n × Fin n ↦ ¬ p.1 < p.2)
    (fun p ↦ p.1 = p.2) (fun p ↦ f p.1 p.2)).symm
  simp only [not_lt] at h1
  simp only [Finset.filter_filter, not_lt, ← ne_eq] at h2
  have hoff_eq : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2) = offDiagLt n := by
    ext p; simp [mem_offDiagLt]
  have hgt : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 ≤ p.1 ∧ p.1 ≠ p.2),
      f p.1 p.2 = ∑ jk ∈ offDiagLt n, f jk.2 jk.1 :=
    Finset.sum_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ mem_offDiagLt.mpr (lt_of_le_of_ne (Finset.mem_filter.mp hp).2.1
        (Finset.mem_filter.mp hp).2.2.symm))
      (fun a _ b _ h ↦ by ext <;> simp_all)
      (fun p hp ↦ ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (mem_offDiagLt.mp hp).le, (mem_offDiagLt.mp hp).ne'⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have hdiag : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 ≤ p.1 ∧ p.1 = p.2),
      f p.1 p.2 = ∑ k : Fin n, f k k :=
    Finset.sum_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
      (fun a ha b hb h ↦ Prod.ext h ((Finset.mem_filter.mp ha).2.2.symm.trans
        (h.trans (Finset.mem_filter.mp hb).2.2)))
      (fun k _ ↦ ⟨(k, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, rfl⟩, rfl⟩)
      (fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2.2])
  rw [h1, hoff_eq, h2, hdiag, hgt, Finset.sum_add_distrib]; ring

private lemma intervalSum_sq_split {n : ℕ} (F : Fin n → Fin n → RealInterval) :
    (intervalSum Finset.univ fun j ↦ intervalSum Finset.univ fun k ↦ F j k) =
      (intervalSum (offDiagLt n) fun jk ↦ (F jk.1 jk.2).add (F jk.2 jk.1)).add
        (intervalSum Finset.univ fun k ↦ F k k) := by
  ext
  · simp only [intervalSum_lo, RealInterval.add_lo]
    exact sum_prod_offDiag_add_diag fun j k ↦ (F j k).lo
  · simp only [intervalSum_hi, RealInterval.add_hi]
    exact sum_prod_offDiag_add_diag fun j k ↦ (F j k).hi

/-- The expanded interval Hessian bound is always enclosed in the elementwise double-sum
quadratic form when `[H_ℓ](I)` is symmetric (even without symmetric `Δ`), because
`I.sq ⊆ I.mul I`. -/
theorem expandHessianBound_subset_classicDoubleSumBound {n m : ℕ}
    {H : Box n → Fin m → Fin n → Fin n → RealInterval} {I : Box n} {αtilde : Fin n → ℝ}
    {ℓ : Fin m} (hSymm : IsIntervalHessianSymm H I ℓ) :
    intervalSubset (expandHessianBound H I αtilde ℓ) (classicDoubleSumBound H I αtilde ℓ) := by
  rw [expandHessianBound_def, classicDoubleSumBound_def]
  let Δ := boxDisp I αtilde
  let F : Fin n → Fin n → RealInterval := fun j k ↦ ((H I ℓ j k).mul (Δ j)).mul (Δ k)
  change intervalSubset _ (RealInterval.smul (1 / 2 : ℝ)
    (intervalSum Finset.univ fun j ↦ intervalSum Finset.univ fun k ↦ F j k))
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  rw [intervalSum_sq_split F, smul_add_of_nonneg hhalf]
  refine intervalSubset_add ?_ ?_
  · rw [intervalSum_smul_of_nonneg hhalf (offDiagLt n)]
    have heq : (intervalSum (offDiagLt n) fun jk ↦
        RealInterval.smul (1 / 2 : ℝ) ((F jk.1 jk.2).add (F jk.2 jk.1))) =
        intervalSum (offDiagLt n) fun jk ↦ ((H I ℓ jk.2 jk.1).mul (Δ jk.1)).mul (Δ jk.2) := by
      refine congrArg (intervalSum (offDiagLt n)) (funext fun jk ↦ ?_)
      have hterm1 : F jk.1 jk.2 = ((H I ℓ jk.2 jk.1).mul (Δ jk.1)).mul (Δ jk.2) := by
        dsimp [F]; rw [hSymm jk.1 jk.2]
      have hterm2 : F jk.2 jk.1 = ((H I ℓ jk.2 jk.1).mul (Δ jk.1)).mul (Δ jk.2) := by
        dsimp [F]
        rw [realInterval_mul_assoc, realInterval_mul_comm (Δ jk.2) (Δ jk.1),
          ← realInterval_mul_assoc]
      rw [hterm1, hterm2, smul_half_add_self]
    rw [heq]; exact intervalSubset_refl _
  · refine intervalSubset_smul (intervalSubset_intervalSum fun k _ ↦ ?_)
    dsimp [F]; rw [realInterval_mul_assoc]
    exact intervalSubset_mul (intervalSubset_refl _) (intervalSubset_sq_mul (Δ k))

/-- When the displacement box `Δ = boxDisp I αtilde` is symmetric, interval matrix-vector
multiplication followed by dot product coincides with the elementwise double sum. -/
theorem classicHessianBound_eq_classicDoubleSumBound_of_symm {n m : ℕ}
    (H : Box n → Fin m → Fin n → Fin n → RealInterval) (I : Box n) (αtilde : Fin n → ℝ)
    (hΔ : IsSymmBoxDisp I αtilde) (ℓ : Fin m) :
    classicHessianBound H I αtilde ℓ = classicDoubleSumBound H I αtilde ℓ := by
  rw [classicHessianBound_def, classicDoubleSumBound_def]
  congr 1
  refine congrArg (intervalSum Finset.univ) (funext fun j ↦ ?_)
  have hj : IsSymmInterval (boxDisp I αtilde j) := hΔ j
  have hk : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      IsSymmInterval ((H I ℓ j k).mul (boxDisp I αtilde k)) := fun k _ ↦
    isSymmInterval_mul_right (hΔ k)
  rw [mul_intervalSum_of_isSymmInterval hj hk]
  refine congrArg (intervalSum Finset.univ) (funext fun k ↦ ?_)
  rw [realInterval_mul_comm (boxDisp I αtilde j), realInterval_mul_assoc,
    realInterval_mul_comm (boxDisp I αtilde k) (boxDisp I αtilde j), ← realInterval_mul_assoc]

/-- Second inclusion of `cor:path_not_looser`: when `Δ = boxDisp I αtilde` is symmetric and
`[H_ℓ](I)` is symmetric, `expandHessianBound ⊆ classicHessianBound`. -/
theorem expandHessianBound_subset_classicHessianBound_of_symm {n m : ℕ}
    {H : Box n → Fin m → Fin n → Fin n → RealInterval} {I : Box n} {αtilde : Fin n → ℝ}
    {ℓ : Fin m} (hSymm : IsIntervalHessianSymm H I ℓ) (hΔ : IsSymmBoxDisp I αtilde) :
    intervalSubset (expandHessianBound H I αtilde ℓ) (classicHessianBound H I αtilde ℓ) := by
  rw [classicHessianBound_eq_classicDoubleSumBound_of_symm H I αtilde hΔ ℓ]
  exact expandHessianBound_subset_classicDoubleSumBound hSymm

/-- Full chain of interval inclusions (`cor:path_not_looser`): when `Δ` is symmetric, `[H_ℓ](I)`
is symmetric, and `[H]` is inclusion-monotonic over prefix boxes,
`R_{ℓ,path} ⊆ R_{ℓ,expand} ⊆ R_{ℓ,classic}`. -/
theorem path_not_looser {n m : ℕ} {H : Box n → Fin m → Fin n → Fin n → RealInterval}
    {I : Box n} {αtilde : Fin n → ℝ} (hα : boxMem I αtilde)
    (hMono : IsIntervalHessianMono H I) {ℓ : Fin m} (hSymm : IsIntervalHessianSymm H I ℓ)
    (hΔ : IsSymmBoxDisp I αtilde) :
    intervalSubset (pathHessianBound H I αtilde hα ℓ) (expandHessianBound H I αtilde ℓ) ∧
      intervalSubset (expandHessianBound H I αtilde ℓ) (classicHessianBound H I αtilde ℓ) :=
  ⟨pathHessianBound_subset_expandHessianBound hα hMono ℓ,
    expandHessianBound_subset_classicHessianBound_of_symm hSymm hΔ⟩

/-! ### Non-symmetric counterexample and two-dimensional strict-containment witness -/

private lemma offDiagLt_two : offDiagLt 2 = {(0, 1)} := by
  decide

private lemma hasFDerivAt_fin2_proj (i : Fin 2) (x : Fin 2 → ℝ) :
    HasFDerivAt (fun y : Fin 2 → ℝ ↦ y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt

/-- Counterexample showing that symmetry of `Δ = boxDisp I αtilde` is genuinely required for
`expandHessianBound ⊆ classicHessianBound` when `classicHessianBound` evaluates
`(1/2) * Δᵀ ([H_ℓ](I) Δ)`: for the quadratic map `p(x₀, x₁) = (x₀ + x₁)^2 / 2`, box
`I = [-2, 1] × [0, 2]`, and `αtilde = (0, 0) ∈ I`, the exact constant symmetric Hessian gives
`R_expand = [-4, 6]` while `R_classic = [-5, 5]`, so `R_expand ⊈ R_classic`. -/
theorem nonsymm_disp_expand_not_subset_classic :
    let p : (Fin 2 → ℝ) → (Fin 1 → ℝ) := fun x _ ↦ (x 0 + x 1) ^ 2 / 2
    let I : Box 2 := fun i ↦
      if i = 0 then ⟨-2, 1, by norm_num⟩ else ⟨0, 2, by norm_num⟩
    let αtilde : Fin 2 → ℝ := 0
    let H : Box 2 → Fin 1 → Fin 2 → Fin 2 → RealInterval :=
      fun _ _ _ _ ↦ RealInterval.singleton 1
    ContDiff ℝ 2 p ∧
      boxMem I αtilde ∧
      IsIntervalHessianEnclosure p H I ∧
      IsIntervalHessianSymm H I 0 ∧
      IsIntervalHessianMono H I ∧
      ¬ intervalSubset (expandHessianBound H I αtilde 0) (classicHessianBound H I αtilde 0) := by
  intro p I αtilde H
  have h_cd : ContDiff ℝ 2 p := by
    refine contDiff_pi.mpr fun _ ↦ ?_
    have h0 : ContDiff ℝ 2 (fun x : Fin 2 → ℝ ↦ x 0) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff
    have h1 : ContDiff ℝ 2 (fun x : Fin 2 → ℝ ↦ x 1) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff
    exact ((h0.add h1).pow 2).div_const 2
  have hα_mem : boxMem I αtilde := by
    rw [boxMem_iff]; intro i; fin_cases i <;> simp [I, αtilde, RealInterval.mem_def]
  have h_hess : ∀ x (j k : Fin 2), hessianEntry (fun y ↦ p y 0) j k x = 1 := by
    have hpd : ∀ j : Fin 2, ∀ x, partialDeriv (fun y ↦ p y 0) j x = x 0 + x 1 := fun j x ↦ by
      have hsum : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0 + y 1)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) x :=
        (hasFDerivAt_fin2_proj 0 x).add (hasFDerivAt_fin2_proj 1 x)
      have hf := ((hsum.pow 2).const_mul (1 / 2 : ℝ))
      have hfun : (fun y : Fin 2 → ℝ ↦ (y 0 + y 1) ^ 2 / 2) =
          fun y ↦ (1 / 2 : ℝ) * (y 0 + y 1) ^ 2 := by ext y; ring
      rw [partialDeriv_def, hfun, hf.fderiv]
      fin_cases j <;> simp <;> ring
    intro x j k
    have hfun : partialDeriv (fun y ↦ p y 0) k = fun y : Fin 2 → ℝ ↦ y 0 + y 1 :=
      funext (hpd k)
    have hsum : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0 + y 1)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) x :=
      (hasFDerivAt_fin2_proj 0 x).add (hasFDerivAt_fin2_proj 1 x)
    rw [hessianEntry_def, hfun, partialDeriv_def, hsum.fderiv]
    fin_cases j <;> simp
  have hEnc : IsIntervalHessianEnclosure p H I := by
    intro S _ ℓ j k x _
    fin_cases ℓ; dsimp only; rw [h_hess x j k]; exact (RealInterval.mem_singleton _ _).mpr rfl
  refine ⟨h_cd, hα_mem, hEnc, fun _ _ ↦ rfl, fun _ _ _ _ _ ↦ intervalSubset_refl _, ?_⟩
  rw [intervalSubset_iff, expandHessianBound_def, classicHessianBound_def, offDiagLt_two]
  simp only [H, I, αtilde, intervalSum_lo, intervalSum_hi, Finset.sum_singleton,
    Fin.sum_univ_two, Fin.isValue, boxDisp_apply, RealInterval.add_lo, RealInterval.add_hi,
    RealInterval.smul_lo, RealInterval.smul_hi, RealInterval.mul_lo, RealInterval.mul_hi,
    RealInterval.sq_lo, RealInterval.sq_hi, RealInterval.sub_lo, RealInterval.sub_hi,
    RealInterval.singleton_lo, RealInterval.singleton_hi]
  norm_num

/-- Non-vacuity and strict-containment witness in two dimensions (`Fin 2`): for
`p(x₀, x₁) = x₀^2 / 2 + x₀ x₁^2 / 2` on `I = [-1, 1]^2` around `αtilde = (0, 0)` with exact
natural interval Hessian enclosure `H`, all hypotheses of the path-based bound and its
containment corollary hold jointly, yielding `R_path = [-1/2, 1] ⊂ R_expand = [-3/2, 2] ⊂
R_classic = [-2, 2]`, while `taylorRemainderVec p (1, 1) (0, 0) 0 = 1` attains the upper
endpoint of `R_path`. -/
theorem strict_containment_fin2_witness :
    let p : (Fin 2 → ℝ) → (Fin 1 → ℝ) := fun x _ ↦ x 0 ^ 2 / 2 + x 0 * x 1 ^ 2 / 2
    let I : Box 2 := fun _ ↦ RealInterval.unitInterval
    let αtilde : Fin 2 → ℝ := 0
    let H : Box 2 → Fin 1 → Fin 2 → Fin 2 → RealInterval := fun S _ j k ↦
      if j = 0 ∧ k = 0 then RealInterval.singleton 1
      else if j = 1 ∧ k = 1 then S 0
      else S 1
    ContDiff ℝ 2 p ∧
      boxMem I αtilde ∧
      IsIntervalHessianEnclosure p H I ∧
      IsIntervalHessianSymm H I 0 ∧
      IsIntervalHessianMono H I ∧
      IsSymmBoxDisp I αtilde ∧
      ∃ hα : boxMem I αtilde,
        let Rp := pathHessianBound H I αtilde hα 0
        let Re := expandHessianBound H I αtilde 0
        let Rc := classicHessianBound H I αtilde 0
        intervalSubset Rp Re ∧ ¬ intervalSubset Re Rp ∧
          intervalSubset Re Rc ∧ ¬ intervalSubset Rc Re ∧
          Rp.mem (taylorRemainderVec p (fun _ ↦ 1) αtilde 0) ∧
          taylorRemainderVec p (fun _ ↦ 1) αtilde 0 = 1 := by
  intro p I αtilde H
  have h0_cd : ContDiff ℝ 2 (fun x : Fin 2 → ℝ ↦ x 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff
  have h1_cd : ContDiff ℝ 2 (fun x : Fin 2 → ℝ ↦ x 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff
  have h_cd : ContDiff ℝ 2 p := contDiff_pi.mpr fun _ ↦
    ((h0_cd.pow 2).div_const 2).add ((h0_cd.mul (h1_cd.pow 2)).div_const 2)
  have hα_mem : boxMem I αtilde := by
    rw [boxMem_iff]; intro i; simp [I, αtilde, RealInterval.mem_unitInterval_iff_abs]
  have hp_eq : (fun y : Fin 2 → ℝ ↦ p y 0) =
      fun y ↦ (1 / 2 : ℝ) * y 0 ^ 2 + (1 / 2 : ℝ) * (y 0 * y 1 ^ 2) := by
    ext y; simp only [p]; ring
  have hpd_der : ∀ x : Fin 2 → ℝ,
      HasFDerivAt (fun y : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * y 0 ^ 2 + (1 / 2 : ℝ) * (y 0 * y 1 ^ 2))
        _ x := fun x ↦
    (((hasFDerivAt_fin2_proj 0 x).pow 2).const_mul (1 / 2 : ℝ)).add
      (((hasFDerivAt_fin2_proj 0 x).mul ((hasFDerivAt_fin2_proj 1 x).pow 2)).const_mul
        (1 / 2 : ℝ))
  have hpd0 : ∀ x : Fin 2 → ℝ, partialDeriv (fun y ↦ p y 0) 0 x = x 0 + x 1 ^ 2 / 2 := fun x ↦ by
    rw [partialDeriv_def, hp_eq, (hpd_der x).fderiv]; simp; ring
  have hpd1 : ∀ x : Fin 2 → ℝ, partialDeriv (fun y ↦ p y 0) 1 x = x 0 * x 1 := fun x ↦ by
    rw [partialDeriv_def, hp_eq, (hpd_der x).fderiv]; simp; ring
  have hpd0_fun : partialDeriv (fun y ↦ p y 0) 0 =
      (fun y : Fin 2 → ℝ ↦ y 0) + (fun y : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * y 1 ^ 2) := by
    ext y; simp [hpd0 y]; ring
  have hpd1_fun : partialDeriv (fun y ↦ p y 0) 1 =
      (fun y : Fin 2 → ℝ ↦ y 0) * (fun y : Fin 2 → ℝ ↦ y 1) := funext hpd1
  have hhess00 : ∀ x, hessianEntry (fun y ↦ p y 0) 0 0 x = 1 := fun x ↦ by
    have hd := (hasFDerivAt_fin2_proj 0 x).add
      (((hasFDerivAt_fin2_proj 1 x).pow 2).const_mul (1 / 2 : ℝ))
    rw [hessianEntry_def, hpd0_fun, partialDeriv_def, hd.fderiv]; simp
  have hhess01 : ∀ x, hessianEntry (fun y ↦ p y 0) 0 1 x = x 1 := fun x ↦ by
    rw [hessianEntry_def, hpd1_fun, partialDeriv_def,
      ((hasFDerivAt_fin2_proj 0 x).mul (hasFDerivAt_fin2_proj 1 x)).fderiv]; simp
  have hhess10 : ∀ x, hessianEntry (fun y ↦ p y 0) 1 0 x = x 1 := fun x ↦ by
    have hp0_cd : ContDiffAt ℝ 2 (fun y ↦ p y 0) x :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).contDiff.comp
        h_cd).contDiffAt
    rw [hessianEntry_symm hp0_cd 1 0, hhess01 x]
  have hhess11 : ∀ x, hessianEntry (fun y ↦ p y 0) 1 1 x = x 0 := fun x ↦ by
    rw [hessianEntry_def, hpd1_fun, partialDeriv_def,
      ((hasFDerivAt_fin2_proj 0 x).mul (hasFDerivAt_fin2_proj 1 x)).fderiv]; simp
  have hEnc : IsIntervalHessianEnclosure p H I := by
    intro S _ ℓ j k x hx
    fin_cases ℓ; fin_cases j <;> fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, H, ite_true, ite_false, and_self,
        zero_ne_one, and_false, false_and]
    · rw [hhess00 x]; exact (RealInterval.mem_singleton _ _).mpr rfl
    · rw [hhess01 x]; exact (boxMem_iff.mp hx) 1
    · rw [hhess10 x]; exact (boxMem_iff.mp hx) 1
    · rw [hhess11 x]; exact (boxMem_iff.mp hx) 0
  have hSymm : IsIntervalHessianSymm H I 0 := fun j k ↦ by fin_cases j <;> fin_cases k <;> rfl
  have hMono : IsIntervalHessianMono H I := fun S hSI ℓ j k ↦ by
    have h := boxSubset_iff.mp hSI
    fin_cases ℓ; fin_cases j <;> fin_cases k
    · exact intervalSubset_refl _
    · exact intervalSubset_iff.mpr (h 1)
    · exact intervalSubset_iff.mpr (h 1)
    · exact intervalSubset_iff.mpr (h 0)
  have hΔ : IsSymmBoxDisp I αtilde := fun i ↦ by
    rw [isSymmInterval_iff, boxDisp_apply, RealInterval.sub_lo, RealInterval.sub_hi,
      RealInterval.singleton_lo, RealInterval.singleton_hi]
    simp [I, αtilde, RealInterval.unitInterval_lo, RealInterval.unitInterval_hi]
  refine ⟨h_cd, hα_mem, hEnc, hSymm, hMono, hΔ, hα_mem, ?_⟩
  have hcor := path_not_looser hα_mem hMono hSymm hΔ (ℓ := 0)
  have h_not_ep : ¬ intervalSubset (expandHessianBound H I αtilde 0)
      (pathHessianBound H I αtilde hα_mem 0) := by
    rw [intervalSubset_iff, pathHessianBound_def, expandHessianBound_def, offDiagLt_two]
    simp only [H, I, αtilde, intervalSum_lo, intervalSum_hi, Finset.sum_singleton,
      Fin.sum_univ_two, Fin.isValue, prefixBox_apply, boxDisp_apply, RealInterval.add_lo,
      RealInterval.add_hi, RealInterval.smul_lo, RealInterval.smul_hi, RealInterval.mul_lo,
      RealInterval.mul_hi, RealInterval.sq_lo, RealInterval.sq_hi, RealInterval.sub_lo,
      RealInterval.sub_hi, RealInterval.singleton_lo, RealInterval.singleton_hi,
      RealInterval.unitInterval_lo, RealInterval.unitInterval_hi]
    norm_num
  have h_not_ce : ¬ intervalSubset (classicHessianBound H I αtilde 0)
      (expandHessianBound H I αtilde 0) := by
    rw [intervalSubset_iff, expandHessianBound_def, classicHessianBound_def, offDiagLt_two]
    simp only [H, I, αtilde, intervalSum_lo, intervalSum_hi, Finset.sum_singleton,
      Fin.sum_univ_two, Fin.isValue, boxDisp_apply, RealInterval.add_lo, RealInterval.add_hi,
      RealInterval.smul_lo, RealInterval.smul_hi, RealInterval.mul_lo, RealInterval.mul_hi,
      RealInterval.sq_lo, RealInterval.sq_hi, RealInterval.sub_lo, RealInterval.sub_hi,
      RealInterval.singleton_lo, RealInterval.singleton_hi, RealInterval.unitInterval_lo,
      RealInterval.unitInterval_hi]
    norm_num
  have h_one_mem : boxMem I (fun _ ↦ 1) := by
    rw [boxMem_iff]; intro i; simp [I, RealInterval.mem_unitInterval_iff_abs]
  have h_rem_mem : (pathHessianBound H I αtilde hα_mem 0).mem
      (taylorRemainderVec p (fun _ ↦ 1) αtilde 0) :=
    mem_pathHessianBound isOpen_univ (Set.subset_univ _) h_cd.contDiffOn hEnc h_one_mem hα_mem 0
  have h_rem_eq : taylorRemainderVec p (fun _ ↦ 1) αtilde 0 = 1 := by
    rw [taylorRemainderVec_apply]
    have h0 : p αtilde 0 = 0 := by simp [p, αtilde]
    have h1 : p (fun _ ↦ 1) 0 = 1 := by norm_num [p]
    have hfd : fderiv ℝ p αtilde ((fun _ ↦ 1) - αtilde) 0 = 0 := by
      have hp0 := h_cd.differentiable two_ne_zero αtilde
      rw [fderiv_proj_eq hp0, fderiv_eq_sum_partialDeriv]
      simp [αtilde, hpd0, hpd1]
    rw [h0, h1, hfd]; norm_num
  exact ⟨hcor.1, h_not_ep, hcor.2, h_not_ce, h_rem_mem, h_rem_eq⟩

end Papers.arxiv_2607_01203
