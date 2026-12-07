module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nedialko S. Nedialkov, John D. Pryce,
   "Sub-ODEs Simplify Taylor Series Algorithms for Ordinary Differential Equations",
   arXiv:2503.21078, https://arxiv.org/abs/2503.21078, DOI: https://doi.org/10.1137/24m1716161.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.JetDAE
public import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_2503_21078.SpringPendulum

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv

/-!
# Spring-Pendulum 23-Line Code-List DAE Equivalence and Structural Amenability

Formalization of Appendix B (`\label{ap:springpend}`, `cl_SpringPendNL.tex`) of Nedialkov and
Pryce (`arXiv:2503.21078v1`): exact bidirectional solution equivalence between the 4-state
first-order nonlinear spring-pendulum ODE (`g = 9.81, k = 40, m = 1, a = 1`) and the 23-variable
sub-ODE jet DAE `springPendCodeListDAE` (containing both the 2-component `(cos, sin)` sub-ODE and
the scalar `exp` sub-ODE), together with its `23 × 23` signature matrix (`sigVal = 7`), unit
lower-triangular system Jacobian (`det = 1`), and global `S`-amenability.

## Main declarations

* 23-line code-list DAE & bidirectional lift equivalence:
  `Papers.arxiv_2503_21078.springPendCodeListDAE`,
  `Papers.arxiv_2503_21078.springPendCodeListLift`,
  `Papers.arxiv_2503_21078.IsSpringPendCodeListBIV`,
  `Papers.arxiv_2503_21078.springPendCodeListDAE_to_firstOrder`,
  `Papers.arxiv_2503_21078.isJetDAESolutionOn_springPendCodeListLift`,
  `Papers.arxiv_2503_21078.springPendCodeListDAE_sol_iff`.
* `23 × 23` signature matrix, unit lower-triangular Jacobian & `S`-amenability:
  `Papers.arxiv_2503_21078.springPendCodeListSig`,
  `Papers.arxiv_2503_21078.springPendOffsetsC`,
  `Papers.arxiv_2503_21078.springPendOffsetsD`,
  `Papers.arxiv_2503_21078.hasSignatureBound_springPendCodeListDAE`,
  `Papers.arxiv_2503_21078.isTightOffsets_springPendCodeListSig`,
  `Papers.arxiv_2503_21078.isNormalizedOffsets_springPendOffsetsC`,
  `Papers.arxiv_2503_21078.sigVal_springPendCodeListSig`,
  `Papers.arxiv_2503_21078.isLowerTriangular_systemJacobian_springPendCodeListDAE`,
  `Papers.arxiv_2503_21078.det_systemJacobian_springPendCodeListDAE`,
  `Papers.arxiv_2503_21078.isSAmenableAt_springPendCodeListDAE`.

## Source correspondence

From `TaylorSeries.tex` (`arXiv:2503.21078v1`) and
`cl_SpringPendNL.tex`:

* `cl_SpringPendNL.tex`, lines 1714–1718, and `\label{th:main1}`:
  `springPendCodeListDAE`, `springPendCodeListLift`, `IsSpringPendCodeListBIV`,
  `springPendCodeListDAE_to_firstOrder`, `isJetDAESolutionOn_springPendCodeListLift`,
  `springPendCodeListDAE_sol_iff`, `springPendCodeListSig`, `springPendOffsetsC`,
  `springPendOffsetsD`, `hasSignatureBound_springPendCodeListDAE`,
  `isTightOffsets_springPendCodeListSig`, `isNormalizedOffsets_springPendOffsetsC`,
  `sigVal_springPendCodeListSig`, `isLowerTriangular_systemJacobian_springPendCodeListDAE`,
  `det_systemJacobian_springPendCodeListDAE`, `isSAmenableAt_springPendCodeListDAE`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Topology

namespace Papers.arxiv_2503_21078

open NumericalAnalysis

/-! ### Appendix B: Exact Equivalence with the 23-Line Code-List (`cl_SpringPendNL.tex`) -/

section CodeListEquivalence

private lemma jetProlong_one {ι : Type*} (x : ℝ → ι → ℝ) (t : ℝ) (j : ι) :
    jetProlong x t j 1 = deriv (fun s ↦ x s j) t := by
  rw [jetProlong_succ x t j 0]; simp only [jetProlong_zero]
private lemma eq_of_hasDerivAt_zero_Ioo_le {f : ℝ → ℝ} {t₁ t₂ : ℝ}
    (hf : ∀ t ∈ Set.Ioo t₁ t₂, HasDerivAt f 0 t) {a b : ℝ}
    (ha : a ∈ Set.Ioo t₁ t₂) (hb : b ∈ Set.Ioo t₁ t₂) (hab : a ≤ b) : f a = f b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rfl
  · have hsub : Set.Icc a b ⊆ Set.Ioo t₁ t₂ :=
      fun x hx ↦ ⟨lt_of_lt_of_le ha.1 hx.1, lt_of_le_of_lt hx.2 hb.2⟩
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hlt
      (fun x hx ↦ (hf x (hsub hx)).continuousAt.continuousWithinAt) fun x hx ↦
        (hf x (hsub (Set.Ioo_subset_Icc_self hx))).differentiableAt.differentiableWithinAt
    rw [(hf c (hsub (Set.Ioo_subset_Icc_self hc))).deriv, eq_comm, div_eq_zero_iff] at hslope
    rcases hslope with hsub0 | hba <;> linarith
private lemma eq_of_hasDerivAt_zero_Ioo {f : ℝ → ℝ} {t₁ t₂ : ℝ}
    (hf : ∀ t ∈ Set.Ioo t₁ t₂, HasDerivAt f 0 t) {a b : ℝ}
    (ha : a ∈ Set.Ioo t₁ t₂) (hb : b ∈ Set.Ioo t₁ t₂) : f a = f b := by
  rcases le_total a b with hab | hba
  · exact eq_of_hasDerivAt_zero_Ioo_le hf ha hb hab
  · exact (eq_of_hasDerivAt_zero_Ioo_le hf hb ha hba).symm
private lemma eq_cos_and_eq_sin_of_subODE_Ioo {t₁ t₂ t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo t₁ t₂)
    {u c s : ℝ → ℝ} (hu : ∀ t ∈ Set.Ioo t₁ t₂, DifferentiableAt ℝ u t)
    (hc : ∀ t ∈ Set.Ioo t₁ t₂, DifferentiableAt ℝ c t)
    (hs : ∀ t ∈ Set.Ioo t₁ t₂, DifferentiableAt ℝ s t)
    (hcd : ∀ t ∈ Set.Ioo t₁ t₂, deriv c t = -s t * deriv u t)
    (hsd : ∀ t ∈ Set.Ioo t₁ t₂, deriv s t = c t * deriv u t)
    (hc₀ : c t₀ = Real.cos (u t₀)) (hs₀ : s t₀ = Real.sin (u t₀)) :
    ∀ t ∈ Set.Ioo t₁ t₂, c t = Real.cos (u t) ∧ s t = Real.sin (u t) := by
  let φ : ℝ → ℝ := fun t ↦ (c t - Real.cos (u t)) ^ 2 + (s t - Real.sin (u t)) ^ 2
  have hφ' : ∀ t ∈ Set.Ioo t₁ t₂, HasDerivAt φ 0 t := fun t ht ↦ by
    have h1 := (((hc t ht).hasDerivAt.sub (hu t ht).hasDerivAt.cos).pow 2).add
      (((hs t ht).hasDerivAt.sub (hu t ht).hasDerivAt.sin).pow 2)
    refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    simp only [Pi.sub_apply, hcd t ht, hsd t ht]; ring
  intro t ht
  have hval : φ t = 0 := by rw [eq_of_hasDerivAt_zero_Ioo hφ' ht ht₀]; simp [φ, hc₀, hs₀]
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
      (by linarith [hval, sq_nonneg (s t - Real.sin (u t))]) (sq_nonneg _))),
    sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
      (by linarith [hval, sq_nonneg (c t - Real.cos (u t))]) (sq_nonneg _)))⟩
private lemma eq_exp_of_subODE_Ioo {t₁ t₂ t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo t₁ t₂) {u v : ℝ → ℝ}
    (hu : ∀ t ∈ Set.Ioo t₁ t₂, DifferentiableAt ℝ u t)
    (hv : ∀ t ∈ Set.Ioo t₁ t₂, DifferentiableAt ℝ v t)
    (hvd : ∀ t ∈ Set.Ioo t₁ t₂, deriv v t = v t * deriv u t)
    (hv₀ : v t₀ = Real.exp (u t₀)) : ∀ t ∈ Set.Ioo t₁ t₂, v t = Real.exp (u t) := by
  let ψ : ℝ → ℝ := fun t ↦ v t * Real.exp (-u t)
  have hψ' : ∀ t ∈ Set.Ioo t₁ t₂, HasDerivAt ψ 0 t := fun t ht ↦ by
    have h1 := (hv t ht).hasDerivAt.mul (hu t ht).hasDerivAt.neg.exp
    refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    rw [hvd t ht]; ring
  intro t ht
  have hval : ψ t = 1 := by
    rw [eq_of_hasDerivAt_zero_Ioo hψ' ht ht₀]; simp [ψ, hv₀, ← Real.exp_add]
  calc v t = ψ t * Real.exp (u t) := by simp [ψ, mul_assoc, ← Real.exp_add]
    _ = Real.exp (u t) := by rw [hval, one_mul]
/-- The 23-variable jet DAE matching all 23 lines of `cl_SpringPendNL.tex` (`0`-indexed `0..22`
for lines `1..23`, with `k = 40`, `m = 1`, `g = 981 / 100`, `a = 1`). -/
noncomputable def springPendCodeListDAE (i : Fin 23) (_t : ℝ) (X : Fin 23 → ℕ → ℝ) : ℝ :=
  ![X 0 1 - X 1 0, X 1 1 - X 17 0, X 2 1 - X 3 0, X 3 1 - X 22 0, X 4 0 - (X 0 0 - 1),
    X 5 0 - X 0 0 * X 3 0, X 6 0 - X 5 0 * X 3 0, X 7 1 - X 9 0 * X 2 1, X 8 1 - X 7 0 * X 2 1,
    X 9 0 - (0 - X 8 0), X 10 0 - (981 / 100 : ℝ) * X 7 0, X 11 0 - (X 6 0 + X 10 0),
    X 12 0 - (X 4 0 + 1), X 13 0 - (0 - X 4 0), X 14 1 - X 14 0 * X 13 1,
    X 15 0 - (X 12 0 - X 14 0), X 16 0 - 40 * X 15 0, X 17 0 - (X 11 0 - X 16 0),
    X 18 0 - (-2 * X 1 0), X 19 0 - X 18 0 * X 3 0, X 20 0 - (981 / 100 : ℝ) * X 8 0,
    X 21 0 - (X 19 0 - X 20 0), X 22 0 - X 21 0 / X 0 0] i
theorem springPendCodeListDAE_def (i : Fin 23) (t : ℝ) (X : Fin 23 → ℕ → ℝ) :
    springPendCodeListDAE i t X = ![X 0 1 - X 1 0, X 1 1 - X 17 0, X 2 1 - X 3 0, X 3 1 - X 22 0,
      X 4 0 - (X 0 0 - 1), X 5 0 - X 0 0 * X 3 0, X 6 0 - X 5 0 * X 3 0, X 7 1 - X 9 0 * X 2 1,
      X 8 1 - X 7 0 * X 2 1, X 9 0 - (0 - X 8 0), X 10 0 - (981 / 100 : ℝ) * X 7 0,
      X 11 0 - (X 6 0 + X 10 0), X 12 0 - (X 4 0 + 1), X 13 0 - (0 - X 4 0),
      X 14 1 - X 14 0 * X 13 1, X 15 0 - (X 12 0 - X 14 0), X 16 0 - 40 * X 15 0,
      X 17 0 - (X 11 0 - X 16 0), X 18 0 - (-2 * X 1 0), X 19 0 - X 18 0 * X 3 0,
      X 20 0 - (981 / 100 : ℝ) * X 8 0, X 21 0 - (X 19 0 - X 20 0), X 22 0 - X 21 0 / X 0 0] i :=
  rfl
/-- Built-in initial value (BIV) condition at `t₀` for the `cs` (`x_7, x_8`) and `exp` (`x_{14}`)
sub-ODE rows of `springPendCodeListDAE`. -/
def IsSpringPendCodeListBIV (x : ℝ → Fin 23 → ℝ) (t₀ : ℝ) : Prop :=
  x t₀ 7 = Real.cos (x t₀ 2) ∧ x t₀ 8 = Real.sin (x t₀ 2) ∧ x t₀ 14 = Real.exp (x t₀ 13)
theorem isSpringPendCodeListBIV_def (x : ℝ → Fin 23 → ℝ) (t₀ : ℝ) :
    IsSpringPendCodeListBIV x t₀ = (x t₀ 7 = Real.cos (x t₀ 2) ∧
      x t₀ 8 = Real.sin (x t₀ 2) ∧ x t₀ 14 = Real.exp (x t₀ 13)) := rfl
@[simp, grind =] theorem isSpringPendCodeListBIV_iff {x : ℝ → Fin 23 → ℝ} {t₀ : ℝ} :
    IsSpringPendCodeListBIV x t₀ ↔ x t₀ 7 = Real.cos (x t₀ 2) ∧
      x t₀ 8 = Real.sin (x t₀ 2) ∧ x t₀ 14 = Real.exp (x t₀ 13) := Iff.rfl
/-- Canonical 23-component code-list lift of a 4-state trajectory `y : ℝ → Fin 4 → ℝ`. -/
noncomputable def springPendCodeListLift (y : ℝ → Fin 4 → ℝ) (t : ℝ) (i : Fin 23) : ℝ :=
  ![y t 0, y t 1, y t 2, y t 3, y t 0 - 1, y t 0 * y t 3, (y t 0 * y t 3) * y t 3,
    Real.cos (y t 2), Real.sin (y t 2), 0 - Real.sin (y t 2), (981 / 100 : ℝ) * Real.cos (y t 2),
    (y t 0 * y t 3) * y t 3 + (981 / 100 : ℝ) * Real.cos (y t 2), (y t 0 - 1) + 1,
    0 - (y t 0 - 1), Real.exp (0 - (y t 0 - 1)), ((y t 0 - 1) + 1) - Real.exp (0 - (y t 0 - 1)),
    40 * (((y t 0 - 1) + 1) - Real.exp (0 - (y t 0 - 1))),
    ((y t 0 * y t 3) * y t 3 + (981 / 100 : ℝ) * Real.cos (y t 2)) -
      40 * (((y t 0 - 1) + 1) - Real.exp (0 - (y t 0 - 1))),
    -2 * y t 1, (-2 * y t 1) * y t 3, (981 / 100 : ℝ) * Real.sin (y t 2),
    (-2 * y t 1) * y t 3 - (981 / 100 : ℝ) * Real.sin (y t 2),
    ((-2 * y t 1) * y t 3 - (981 / 100 : ℝ) * Real.sin (y t 2)) / y t 0] i
theorem springPendCodeListLift_def (y : ℝ → Fin 4 → ℝ) (t : ℝ) (i : Fin 23) :
    springPendCodeListLift y t i = ![y t 0, y t 1, y t 2, y t 3, y t 0 - 1, y t 0 * y t 3,
      (y t 0 * y t 3) * y t 3, Real.cos (y t 2), Real.sin (y t 2), 0 - Real.sin (y t 2),
      (981 / 100 : ℝ) * Real.cos (y t 2),
      (y t 0 * y t 3) * y t 3 + (981 / 100 : ℝ) * Real.cos (y t 2), (y t 0 - 1) + 1,
      0 - (y t 0 - 1), Real.exp (0 - (y t 0 - 1)), ((y t 0 - 1) + 1) - Real.exp (0 - (y t 0 - 1)),
      40 * (((y t 0 - 1) + 1) - Real.exp (0 - (y t 0 - 1))),
      ((y t 0 * y t 3) * y t 3 + (981 / 100 : ℝ) * Real.cos (y t 2)) -
        40 * (((y t 0 - 1) + 1) - Real.exp (0 - (y t 0 - 1))),
      -2 * y t 1, (-2 * y t 1) * y t 3, (981 / 100 : ℝ) * Real.sin (y t 2),
      (-2 * y t 1) * y t 3 - (981 / 100 : ℝ) * Real.sin (y t 2),
      ((-2 * y t 1) * y t 3 - (981 / 100 : ℝ) * Real.sin (y t 2)) / y t 0] i := rfl
@[simp, grind =] theorem springPendCodeListLift_firstFour (y : ℝ → Fin 4 → ℝ) (t : ℝ) (i : Fin 4) :
    springPendCodeListLift y t ⟨i.1, by omega⟩ = y t i := by fin_cases i <;> rfl
theorem isSpringPendCodeListBIV_lift (y : ℝ → Fin 4 → ℝ) (t₀ : ℝ) :
    IsSpringPendCodeListBIV (springPendCodeListLift y) t₀ := by
  simp [IsSpringPendCodeListBIV, springPendCodeListLift_def]
/-- Along any collision-free (`x t 0 ≠ 0`) differentiable solution `x : ℝ → Fin 23 → ℝ` of
`springPendCodeListDAE` on `Set.Ioo t₁ t₂` satisfying the BIVs at `t₀ ∈ Set.Ioo t₁ t₂`, `x` equals
the canonical lift of its first 4 components `y t i = x t i`, and `y` solves
`springPendFirstOrder 40 1 (981 / 100) 1`. -/
theorem springPendCodeListDAE_to_firstOrder {t₁ t₂ t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo t₁ t₂)
    {x : ℝ → Fin 23 → ℝ}
    (hdiff : ∀ t ∈ Set.Ioo t₁ t₂, ∀ j : Fin 23, DifferentiableAt ℝ (fun s ↦ x s j) t)
    (hx0 : ∀ t ∈ Set.Ioo t₁ t₂, x t 0 ≠ 0)
    (hsol : IsJetDAESolutionOn springPendCodeListDAE x (Set.Ioo t₁ t₂))
    (hbiv : IsSpringPendCodeListBIV x t₀) :
    (∀ t ∈ Set.Ioo t₁ t₂, x t = springPendCodeListLift (fun s i ↦ x s ⟨i.1, by omega⟩) t) ∧
      IsSpringPendFirstOrderSolOn 40 1 (981 / 100) 1
        (fun s i ↦ x s ⟨i.1, by omega⟩) (Set.Ioo t₁ t₂) := by
  rw [isJetDAESolutionOn_iff] at hsol
  rcases isSpringPendCodeListBIV_iff.mp hbiv with ⟨hb7, hb8, hb14⟩
  have hx9 : ∀ t ∈ Set.Ioo t₁ t₂, x t 9 = 0 - x t 8 := fun t ht ↦
    sub_eq_zero.mp (by simpa [springPendCodeListDAE_def] using hsol t ht 9)
  have hcs : ∀ t ∈ Set.Ioo t₁ t₂, x t 7 = Real.cos (x t 2) ∧ x t 8 = Real.sin (x t 2) := by
    refine eq_cos_and_eq_sin_of_subODE_Ioo ht₀
      (fun t ht ↦ hdiff t ht 2) (fun t ht ↦ hdiff t ht 7) (fun t ht ↦ hdiff t ht 8)
      (fun t ht ↦ ?_) (fun t ht ↦ ?_) hb7 hb8
    · have h := hsol t ht 7
      simp only [springPendCodeListDAE_def, Fin.isValue, Matrix.cons_val, jetProlong_one,
        jetProlong_zero, hx9 t ht] at h; linarith
    · have h := hsol t ht 8
      simp only [springPendCodeListDAE_def, Fin.isValue, Matrix.cons_val, jetProlong_one,
        jetProlong_zero] at h; linarith
  have hexp : ∀ t ∈ Set.Ioo t₁ t₂, x t 14 = Real.exp (x t 13) := by
    refine eq_exp_of_subODE_Ioo ht₀ (fun t ht ↦ hdiff t ht 13) (fun t ht ↦ hdiff t ht 14)
      (fun t ht ↦ ?_) hb14
    have h := hsol t ht 14
    simp only [springPendCodeListDAE_def, Fin.isValue, Matrix.cons_val, jetProlong_one,
      jetProlong_zero] at h; linarith
  have hlift : ∀ t ∈ Set.Ioo t₁ t₂,
      x t = springPendCodeListLift (fun s i ↦ x s ⟨i.1, by omega⟩) t := fun t ht ↦ by
    have h4 := hsol t ht 4; have h5 := hsol t ht 5; have h6 := hsol t ht 6
    have h10 := hsol t ht 10; have h11 := hsol t ht 11; have h12 := hsol t ht 12
    have h13 := hsol t ht 13; have h15 := hsol t ht 15; have h16 := hsol t ht 16
    have h17 := hsol t ht 17; have h18 := hsol t ht 18; have h19 := hsol t ht 19
    have h20 := hsol t ht 20; have h21 := hsol t ht 21; have h22 := hsol t ht 22
    simp only [springPendCodeListDAE_def, Fin.isValue, Matrix.cons_val,
      jetProlong_zero, sub_eq_zero] at h4 h5 h6 h10 h11 h12 h13 h15 h16 h17 h18 h19 h20 h21 h22
    have h7 := (hcs t ht).1; have h8 := (hcs t ht).2; have h9 := hx9 t ht; have h14 := hexp t ht
    ext j; fin_cases j
    all_goals dsimp [springPendCodeListLift]
    all_goals simp only [h22, h21, h20, h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8,
      h7, h6, h5, h4]
  refine ⟨hlift, isSpringPendFirstOrderSolOn_iff.mpr fun t ht i ↦ ?_⟩
  have hlt := hlift t ht; fin_cases i
  · have h := hsol t ht 0
    simp only [springPendCodeListDAE_def, Fin.isValue, Matrix.cons_val_zero, jetProlong_one,
      jetProlong_zero] at h
    simpa [springPendFirstOrder_zero, sub_eq_zero.mp h] using (hdiff t ht 0).hasDerivAt
  · have h := hsol t ht 1; have hc := congr_fun hlt 17
    simp only [springPendCodeListDAE_def, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
      jetProlong_one, jetProlong_zero] at h
    simp only [springPendCodeListLift_def, Fin.isValue, Matrix.cons_val] at hc
    have h17 : x t 17 =
        springPendFirstOrder 40 1 (981 / 100) 1 (fun k ↦ x t ⟨k.1, by omega⟩) 1 := by
      rw [hc, springPendFirstOrder_one]; dsimp
      rw [show Real.exp (0 - (x t 0 - 1)) = Real.exp (-(x t 0 - 1)) by ring_nf]; ring
    exact ((sub_eq_zero.mp h).trans h17) ▸ (hdiff t ht 1).hasDerivAt
  · have h := hsol t ht 2
    simp only [springPendCodeListDAE_def, Fin.isValue, Matrix.cons_val, jetProlong_one,
      jetProlong_zero] at h
    simpa [springPendFirstOrder_two, sub_eq_zero.mp h] using (hdiff t ht 2).hasDerivAt
  · have h := hsol t ht 3; have hc := congr_fun hlt 22
    simp only [springPendCodeListDAE_def, Fin.isValue, Matrix.cons_val, jetProlong_one,
      jetProlong_zero] at h
    simp only [springPendCodeListLift_def, Fin.isValue, Matrix.cons_val] at hc
    have h22 : x t 22 =
        springPendFirstOrder 40 1 (981 / 100) 1 (fun k ↦ x t ⟨k.1, by omega⟩) 3 := by
      rw [hc, springPendFirstOrder_three]; dsimp; field_simp [hx0 t ht]; ring
    exact ((sub_eq_zero.mp h).trans h22) ▸ (hdiff t ht 3).hasDerivAt
/-- Conversely, any solution `y` of `springPendFirstOrder 40 1 (981 / 100) 1` on `Set.Ioo t₁ t₂`
with `y t 0 ≠ 0` lifts via `springPendCodeListLift y` to a differentiable solution of
`springPendCodeListDAE` satisfying the BIVs, and this lift is unique. -/
theorem isJetDAESolutionOn_springPendCodeListLift {t₁ t₂ t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo t₁ t₂)
    {y : ℝ → Fin 4 → ℝ} (hsol : IsSpringPendFirstOrderSolOn 40 1 (981 / 100) 1 y (Set.Ioo t₁ t₂))
    (hy0 : ∀ t ∈ Set.Ioo t₁ t₂, y t 0 ≠ 0) :
    (∀ t ∈ Set.Ioo t₁ t₂, ∀ j : Fin 23,
        DifferentiableAt ℝ (fun s ↦ springPendCodeListLift y s j) t) ∧
      IsJetDAESolutionOn springPendCodeListDAE (springPendCodeListLift y) (Set.Ioo t₁ t₂) ∧
      IsSpringPendCodeListBIV (springPendCodeListLift y) t₀ ∧
      ∀ x' : ℝ → Fin 23 → ℝ,
        (∀ t ∈ Set.Ioo t₁ t₂, ∀ j : Fin 23, DifferentiableAt ℝ (fun s ↦ x' s j) t) →
        IsJetDAESolutionOn springPendCodeListDAE x' (Set.Ioo t₁ t₂) →
        IsSpringPendCodeListBIV x' t₀ →
        (∀ t ∈ Set.Ioo t₁ t₂, ∀ i : Fin 4, x' t ⟨i.1, by omega⟩ = y t i) →
        ∀ t ∈ Set.Ioo t₁ t₂, x' t = springPendCodeListLift y t := by
  refine ⟨?_, ?_, isSpringPendCodeListBIV_lift y t₀, ?_⟩
  · intro t ht j
    have d0 := (hsol t ht 0).differentiableAt; have d1 := (hsol t ht 1).differentiableAt
    have d2 := (hsol t ht 2).differentiableAt; have d3 := (hsol t ht 3).differentiableAt
    have d4 := d0.sub_const 1; have d5 := d0.mul d3; have d6 := d5.mul d3
    have d10 := d2.cos.const_mul (981 / 100 : ℝ); have d11 := d6.add d10
    have d12 := d4.add_const 1; have d13 := (differentiableAt_const 0).sub d4
    have d14 := d13.exp; have d15 := d12.sub d14; have d16 := d15.const_mul 40
    have d18 := d1.const_mul (-2 : ℝ); have d19 := d18.mul d3
    have d20 := d2.sin.const_mul (981 / 100 : ℝ); have d21 := d19.sub d20
    fin_cases j <;> dsimp [springPendCodeListLift] <;> first
      | exact d0 | exact d1 | exact d2 | exact d3 | exact d4 | exact d5 | exact d6
      | exact d2.cos | exact d2.sin | exact (differentiableAt_const 0).sub d2.sin
      | exact d10 | exact d11 | exact d12 | exact d13 | exact d14 | exact d15 | exact d16
      | exact d11.sub d16 | exact d18 | exact d19 | exact d20 | exact d21
      | exact d21.div d0 (hy0 t ht)
  · rw [isJetDAESolutionOn_iff]; intro t ht j
    have hu : HasDerivAt (fun s ↦ 0 - (y s 0 - 1)) (-y t 1) t := by
      have h0 := (hasDerivAt_const t (0 : ℝ)).sub ((hsol t ht 0).sub_const 1)
      rw [springPendFirstOrder_zero] at h0
      exact (h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by ring)
    have hexp_eq : Real.exp (0 - (y t 0 - 1)) = Real.exp (-(y t 0 - 1)) := by ring_nf
    rw [springPendCodeListDAE_def]
    simp only [jetProlong_one, jetProlong_zero, springPendCodeListLift_def, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      (hsol t ht 0).deriv, (hsol t ht 1).deriv, (hsol t ht 2).deriv, (hsol t ht 3).deriv,
      (hsol t ht 2).cos.deriv, (hsol t ht 2).sin.deriv, hu.exp.deriv, hu.deriv,
      springPendFirstOrder_zero, springPendFirstOrder_one, springPendFirstOrder_two,
      springPendFirstOrder_three, hexp_eq]
    fin_cases j <;> (dsimp; ring)
  · intro x' hx' hsol' hbiv' hproj t ht
    have hx'0 : ∀ s ∈ Set.Ioo t₁ t₂, x' s 0 ≠ 0 :=
      fun s hs ↦ (hproj s hs 0).symm ▸ hy0 s hs
    rw [(springPendCodeListDAE_to_firstOrder ht₀ hx' hx'0 hsol' hbiv').1 t ht]
    ext j; rw [springPendCodeListLift_def, springPendCodeListLift_def,
      hproj t ht 0, hproj t ht 1, hproj t ht 2, hproj t ht 3]
/-- Bidirectional characterization of collision-free differentiable solutions of
`springPendCodeListDAE` on `Set.Ioo t₁ t₂` with BIVs at `t₀ ∈ Set.Ioo t₁ t₂`. -/
theorem springPendCodeListDAE_sol_iff {t₁ t₂ t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo t₁ t₂)
    {x : ℝ → Fin 23 → ℝ} :
    ((∀ t ∈ Set.Ioo t₁ t₂, ∀ j : Fin 23, DifferentiableAt ℝ (fun s ↦ x s j) t) ∧
      (∀ t ∈ Set.Ioo t₁ t₂, x t 0 ≠ 0) ∧
      IsJetDAESolutionOn springPendCodeListDAE x (Set.Ioo t₁ t₂) ∧
      IsSpringPendCodeListBIV x t₀) ↔
    ∃ y : ℝ → Fin 4 → ℝ, IsSpringPendFirstOrderSolOn 40 1 (981 / 100) 1 y (Set.Ioo t₁ t₂) ∧
      (∀ t ∈ Set.Ioo t₁ t₂, y t 0 ≠ 0) ∧
      (∀ t ∈ Set.Ioo t₁ t₂, x t = springPendCodeListLift y t) ∧ IsSpringPendCodeListBIV x t₀ := by
  refine ⟨fun ⟨hdiff, hx0, hsol, hbiv⟩ ↦ ?_, fun ⟨y, hfo, hy0, hxeq, hbiv⟩ ↦ ?_⟩
  · obtain ⟨hlift, hfo⟩ := springPendCodeListDAE_to_firstOrder ht₀ hdiff hx0 hsol hbiv
    exact ⟨fun s i ↦ x s ⟨i.1, by omega⟩, hfo, hx0, hlift, hbiv⟩
  · obtain ⟨hdiff_lift, hsol_lift, -, -⟩ := isJetDAESolutionOn_springPendCodeListLift ht₀ hfo hy0
    have hnhds : ∀ t ∈ Set.Ioo t₁ t₂, ∀ j : Fin 23,
        (fun s ↦ x s j) =ᶠ[𝓝 t] fun s ↦ springPendCodeListLift y s j := fun t ht j ↦ by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs; rw [hxeq s hs]
    refine ⟨fun t ht j ↦ (hdiff_lift t ht j).congr_of_eventuallyEq (hnhds t ht j),
      fun t ht ↦ by rw [hxeq t ht]; exact hy0 t ht, ?_, hbiv⟩
    rw [isJetDAESolutionOn_iff] at hsol_lift ⊢; intro t ht i
    have hjet : jetProlong x t = jetProlong (springPendCodeListLift y) t := by
      ext j d; rw [jetProlong_def, jetProlong_def, (hnhds t ht j).iteratedDeriv_eq d]
    rw [hjet]; exact hsol_lift t ht i

end CodeListEquivalence

/-! ### Structural Amenability of the 23-Line Spring-Pendulum Code-List DAE -/

section CodeListSAmenability

/-- Exact `23 × 23` signature matrix `Σ` of `springPendCodeListDAE` (`cl_SpringPendNL.tex`). -/
def springPendCodeListSig : Matrix (Fin 23) (Fin 23) (WithBot ℤ) := Matrix.of fun i j ↦
  if (i = 7 ∧ j = 2) ∨ (i = 8 ∧ j = 2) ∨ (i = 14 ∧ j = 13) then 1
  else if i = j then if i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 7 ∨ i = 8 ∨ i = 14 then 1 else 0
  else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 17) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 22) ∨
      (i = 4 ∧ j = 0) ∨ (i = 5 ∧ (j = 0 ∨ j = 3)) ∨ (i = 6 ∧ (j = 5 ∨ j = 3)) ∨ (i = 7 ∧ j = 9) ∨
      (i = 8 ∧ j = 7) ∨ (i = 9 ∧ j = 8) ∨ (i = 10 ∧ j = 7) ∨ (i = 11 ∧ (j = 6 ∨ j = 10)) ∨
      (i = 12 ∧ j = 4) ∨ (i = 13 ∧ j = 4) ∨ (i = 15 ∧ (j = 12 ∨ j = 14)) ∨ (i = 16 ∧ j = 15) ∨
      (i = 17 ∧ (j = 11 ∨ j = 16)) ∨ (i = 18 ∧ j = 1) ∨ (i = 19 ∧ (j = 18 ∨ j = 3)) ∨
      (i = 20 ∧ j = 8) ∨ (i = 21 ∧ (j = 19 ∨ j = 20)) ∨ (i = 22 ∧ (j = 21 ∨ j = 0)) then 0 else ⊥
theorem springPendCodeListSig_def : springPendCodeListSig = Matrix.of fun i j ↦
    if (i = 7 ∧ j = 2) ∨ (i = 8 ∧ j = 2) ∨ (i = 14 ∧ j = 13) then 1
    else if i = j then if i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 7 ∨ i = 8 ∨ i = 14 then 1 else 0
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 17) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 22) ∨
      (i = 4 ∧ j = 0) ∨ (i = 5 ∧ (j = 0 ∨ j = 3)) ∨ (i = 6 ∧ (j = 5 ∨ j = 3)) ∨ (i = 7 ∧ j = 9) ∨
      (i = 8 ∧ j = 7) ∨ (i = 9 ∧ j = 8) ∨ (i = 10 ∧ j = 7) ∨ (i = 11 ∧ (j = 6 ∨ j = 10)) ∨
      (i = 12 ∧ j = 4) ∨ (i = 13 ∧ j = 4) ∨ (i = 15 ∧ (j = 12 ∨ j = 14)) ∨ (i = 16 ∧ j = 15) ∨
      (i = 17 ∧ (j = 11 ∨ j = 16)) ∨ (i = 18 ∧ j = 1) ∨ (i = 19 ∧ (j = 18 ∨ j = 3)) ∨
      (i = 20 ∧ j = 8) ∨ (i = 21 ∧ (j = 19 ∨ j = 20)) ∨ (i = 22 ∧ (j = 21 ∨ j = 0)) then 0 else ⊥ :=
  rfl
@[simp, grind =] theorem springPendCodeListSig_apply (i j : Fin 23) : springPendCodeListSig i j =
    if (i = 7 ∧ j = 2) ∨ (i = 8 ∧ j = 2) ∨ (i = 14 ∧ j = 13) then 1
    else if i = j then if i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 7 ∨ i = 8 ∨ i = 14 then 1 else 0
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 17) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 22) ∨
      (i = 4 ∧ j = 0) ∨ (i = 5 ∧ (j = 0 ∨ j = 3)) ∨ (i = 6 ∧ (j = 5 ∨ j = 3)) ∨ (i = 7 ∧ j = 9) ∨
      (i = 8 ∧ j = 7) ∨ (i = 9 ∧ j = 8) ∨ (i = 10 ∧ j = 7) ∨ (i = 11 ∧ (j = 6 ∨ j = 10)) ∨
      (i = 12 ∧ j = 4) ∨ (i = 13 ∧ j = 4) ∨ (i = 15 ∧ (j = 12 ∨ j = 14)) ∨ (i = 16 ∧ j = 15) ∨
      (i = 17 ∧ (j = 11 ∨ j = 16)) ∨ (i = 18 ∧ j = 1) ∨ (i = 19 ∧ (j = 18 ∨ j = 3)) ∨
      (i = 20 ∧ j = 8) ∨ (i = 21 ∧ (j = 19 ∨ j = 20)) ∨ (i = 22 ∧ (j = 21 ∨ j = 0)) then 0 else ⊥ :=
  rfl
/-- Equation offset vector `c` for `springPendCodeListDAE`: `0` on ODE/sub-ODE rows
`{0, 1, 2, 3, 7, 8, 14}` and `1` on ordinary algebraic rows. -/
def springPendOffsetsC : Fin 23 → ℤ :=
  fun i ↦ if i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 7 ∨ i = 8 ∨ i = 14 then 0 else 1
theorem springPendOffsetsC_def : springPendOffsetsC =
    fun i ↦ if i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 7 ∨ i = 8 ∨ i = 14 then 0 else 1 := rfl
@[simp, grind =] theorem springPendOffsetsC_apply (i : Fin 23) : springPendOffsetsC i =
    if i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 7 ∨ i = 8 ∨ i = 14 then 0 else 1 := rfl
/-- Variable offset vector `d` for `springPendCodeListDAE`: identically `1` on all `23` columns. -/
def springPendOffsetsD : Fin 23 → ℤ := fun _ ↦ 1
theorem springPendOffsetsD_def : springPendOffsetsD = fun _ : Fin 23 ↦ (1 : ℤ) := rfl
@[simp, grind =] theorem springPendOffsetsD_apply (j : Fin 23) : springPendOffsetsD j = 1 := rfl
/-- `springPendCodeListDAE` satisfies `HasSignatureBound` with `springPendCodeListSig`. -/
theorem hasSignatureBound_springPendCodeListDAE :
    HasSignatureBound springPendCodeListDAE springPendCodeListSig := by
  rw [hasSignatureBound_iff]; refine ⟨fun i j ↦ ?_, fun i j d hlt t X w ↦ ?_⟩
  · rw [springPendCodeListSig_apply]; split_ifs <;> simp
  · have h : ∀ {a : Fin 23} {b : ℕ}, ((b : ℤ) : WithBot ℤ) ≤ springPendCodeListSig i a →
        updateJet X j d w a b = X a b := fun {a b} hba ↦ by
      by_cases hja : j = a
      · subst hja; exact updateJet_ne_ord
          (by have := WithBot.coe_lt_coe.mp (hba.trans_lt hlt); omega) X j w
      · exact updateJet_ne_var (Ne.symm hja) X d b w
    have h0 : ∀ a : Fin 23, (0 : WithBot ℤ) ≤ springPendCodeListSig i a →
        updateJet X j d w a 0 = X a 0 := fun _ ↦ h
    have h1 : ∀ a : Fin 23, (1 : WithBot ℤ) ≤ springPendCodeListSig i a →
        updateJet X j d w a 1 = X a 1 := fun _ ↦ h
    simp_rw [springPendCodeListDAE_def]; fin_cases i <;>
      (dsimp only at h0 h1 ⊢; dsimp;
       simp (discharger := simp only [springPendCodeListSig_apply, Fin.isValue, Fin.reduceFinMk,
         Fin.reduceEq, true_and, false_and, and_true, and_false, true_or, false_or, or_true,
         or_false, ↓reduceIte, le_refl, zero_le_one]) only [h0, h1])
/-- `(springPendOffsetsC, springPendOffsetsD)` is tight for `springPendCodeListSig`. -/
theorem isTightOffsets_springPendCodeListSig :
    IsTightOffsets springPendCodeListSig springPendOffsetsC springPendOffsetsD := by
  refine isTightOffsets_of_diag_eq (isFeasibleOffsets_iff.mpr ⟨fun i ↦ ?_, fun i j ↦ ?_⟩)
    fun i ↦ ?_
  · rw [springPendOffsetsC_apply]; split_ifs <;> omega
  · rw [springPendCodeListSig_apply, springPendOffsetsD_apply, springPendOffsetsC_apply]
    split_ifs <;> simp_all
  · rw [springPendCodeListSig_apply, springPendOffsetsD_apply, springPendOffsetsC_apply]
    split_ifs <;> simp_all
/-- `springPendOffsetsC` is normalized (`min_i c_i = 0`). -/
theorem isNormalizedOffsets_springPendOffsetsC : IsNormalizedOffsets springPendOffsetsC :=
  isNormalizedOffsets_iff.mpr ⟨isTightOffsets_springPendCodeListSig.1.1,
    fun _ ↦ ⟨0, by simp [springPendOffsetsC_apply]⟩⟩
/-- The structural value of `springPendCodeListSig` equals `7` (`4` ODE + `3` sub-ODE rows). -/
theorem sigVal_springPendCodeListSig : sigVal springPendCodeListSig = 7 := by
  rw [(isTightOffsets_iff.mp isTightOffsets_springPendCodeListSig).2,
    show ∑ j : Fin 23, springPendOffsetsD j = 23 by simp [springPendOffsetsD_apply],
    show ∑ i : Fin 23, springPendOffsetsC i = 16 by
      rw [Finset.sum_congr rfl fun i _ ↦ springPendOffsetsC_apply i]; decide]; norm_num
/-- The system Jacobian of `springPendCodeListDAE` with `(springPendOffsetsC, springPendOffsetsD)`
is lower triangular (`Matrix.IsLowerTriangular`). -/
theorem isLowerTriangular_systemJacobian_springPendCodeListDAE (t : ℝ) (X : Fin 23 → ℕ → ℝ) :
    (systemJacobian springPendCodeListDAE
      springPendOffsetsC springPendOffsetsD t X).IsLowerTriangular := by
  intro i j (hij : i < j)
  refine systemJacobian_eq_zero_of_lt hasSignatureBound_springPendCodeListDAE ?_ t X
  rw [springPendCodeListSig_apply, springPendOffsetsD_apply, springPendOffsetsC_apply]
  have hsub : ¬ ((i = 7 ∧ j = 2) ∨ (i = 8 ∧ j = 2) ∨ (i = 14 ∧ j = 13)) := by
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact absurd hij (by decide)
  simp only [hsub, ↓reduceIte, hij.ne]
  by_cases hdiff : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 7 ∨ i = 8 ∨ i = 14
  · simp only [hdiff, ↓reduceIte, sub_zero]; split_ifs <;> simp
  · simp only [hdiff, ↓reduceIte, sub_self]; split_ifs with h0
    · exfalso; fin_cases i <;> dsimp only at hdiff h0 hij ⊢
      all_goals first | exact hdiff (by decide) |
        (simp only [Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, false_and, true_and,
           false_or, or_false] at h0
         first | (subst h0; exact absurd hij (by decide)) |
           (rcases h0 with rfl | rfl <;> exact absurd hij (by decide)))
    · exact WithBot.bot_lt_coe 0
/-- Because the system Jacobian of `springPendCodeListDAE` is unit lower triangular, its
determinant equals `1` at every jet point `(t, X)`. -/
theorem det_systemJacobian_springPendCodeListDAE (t : ℝ) (X : Fin 23 → ℕ → ℝ) :
    (systemJacobian springPendCodeListDAE
      springPendOffsetsC springPendOffsetsD t X).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _
    (isLowerTriangular_systemJacobian_springPendCodeListDAE t X)]
  have hdiag : ∀ i : Fin 23, systemJacobian springPendCodeListDAE
      springPendOffsetsC springPendOffsetsD t X i i = 1 := fun i ↦ by
    rw [systemJacobian_apply, springPendOffsetsD_apply, springPendOffsetsC_apply, partialJet_def]
    simp_rw [springPendCodeListDAE_def]; fin_cases i <;>
      (dsimp; simp (discharger := decide) only [Fin.isValue, updateJet_apply_self,
        updateJet_ne_var, updateJet_ne_ord, deriv_sub_const, deriv_id''])
  simp_rw [hdiag, Finset.prod_const_one]
/-- The 23-line nonlinear spring-pendulum code-list DAE `springPendCodeListDAE` is `S`-amenable
with `(springPendOffsetsC, springPendOffsetsD)` and `S`-amenable at every jet point `(t, X)`. -/
theorem isSAmenableAt_springPendCodeListDAE (t : ℝ) (X : Fin 23 → ℕ → ℝ) :
    IsSAmenableWith springPendCodeListDAE springPendCodeListSig
        springPendOffsetsC springPendOffsetsD t X ∧
      IsSAmenableAt springPendCodeListDAE springPendCodeListSig t X :=
  let h : IsSAmenableWith springPendCodeListDAE springPendCodeListSig
      springPendOffsetsC springPendOffsetsD t X :=
    isSAmenableWith_iff.mpr ⟨hasSignatureBound_springPendCodeListDAE,
      isTightOffsets_springPendCodeListSig,
      by rw [det_systemJacobian_springPendCodeListDAE]; exact one_ne_zero⟩
  ⟨h, isSAmenableAt_iff.mpr ⟨_, _, h⟩⟩

end CodeListSAmenability

end Papers.arxiv_2503_21078
