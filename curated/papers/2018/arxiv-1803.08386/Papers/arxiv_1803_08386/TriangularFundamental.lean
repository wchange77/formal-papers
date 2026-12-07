/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Tsinias, Constantinos Kitsos,
   "Observability and State Estimation for a Class of Nonlinear Systems", arXiv:1803.08386,
   https://arxiv.org/abs/1803.08386. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1803_08386.GramianOperator

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Triangular Control Systems and Nilpotent Fundamental Matrix Expansion

Section III of Tsinias–Kitsos (`arXiv:1803.08386v1`): triangular nonlinear control systems (3.1),
matrix representation (3.2), triangular regularity hypothesis **H1** (line 316), lower-triangular
vanishing, factorial iterated-integral upper bounds, and right-Lebesgue-point asymptotic expansion
(3.4)–(3.7) of the fundamental matrix $\Phi(t, t_0)$.

## Main declarations

* `TriangularControlSystem`, `TriangularControlSystem.toNonlinearControlSystem`:
  nonlinear triangular control system (3.1)–(3.2).
* `HasTriangularRegularityH1`, `HasTriangularRegularityH1.isCaratheodoryRegular`:
  triangular regularity assumption **H1** and reduction to `IsCaratheodoryRegular`.
* `triangular_fundamentalMatrix_eq_zero_of_lt`, `triangular_fundamentalMatrix_diag`,
  `abs_triangular_fundamentalMatrix_le`: nilpotent structure and factorial entry bounds on
  $\Phi(t, s)$.
* `IsRightLebesguePointAt`, `triangularCoeffLimit`, `triangular_fundamentalMatrix_row0_asymptotic`:
  right-Lebesgue-point Taylor asymptotics (3.4)–(3.7) of $\Phi(t, t_0)$.

## Source correspondence

* `Observability_and_State_Estimation_for_a_Class_of_Nonlinear_Systems.tex` (`arXiv:1803.08386v1`):
  Section III, equations (3.1)–(3.2), hypothesis **H1** (line 316), and equations (3.4)–(3.7).

## Formalization Notes

* None.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Interval Matrix Topology

namespace Papers.arxiv_1803_08386

attribute [local instance] Matrix.instL2OpNormedAddCommGroup Matrix.instL2OpNormedRing
  Matrix.instL2OpNormedSpace Matrix.instL2OpNormedAlgebra

/-! ### Triangular Control Systems and Regularity Hypothesis H1 (eqs. 3.1–3.2) -/

section TriangularSystem

/-- A nonlinear control system in triangular form (equation (3.1)):
`ẋ_i = a_{i+1}(t, x_1, u) x_{i+1} + f_i(t, x_1, u)` for `i = 1, ..., n - 1`,
`ẋ_n = f_n(t, x_1, ..., x_n, u)`, with scalar output `y = x_1`.
Here `a ⟨i + 1, _⟩` represents `a_{i+1}` (`0 < j.1`). -/
structure TriangularControlSystem (n m : ℕ) where
  /-- Superdiagonal coefficients `a_{j+1}(t, x_1, u)` (`0 < j.1`). -/
  a : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin m) → ℝ
  /-- Drift terms `f_i(t, x_1, u)` for `i + 1 < n`. -/
  fInit : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin m) → ℝ
  /-- Last drift term `f_n(t, x_1, ..., x_n, u)`. -/
  fLast : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ

/-- Embed a `TriangularControlSystem n m` into `NonlinearControlSystem n m 1` (equation (3.2)). -/
noncomputable def TriangularControlSystem.toNonlinearControlSystem {n m : ℕ}
    (sys : TriangularControlSystem n m) : NonlinearControlSystem n m 1 where
  A t y u := Matrix.of fun i j ↦ if j.1 = i.1 + 1 then sys.a j t (y 0) u else 0
  f t y x u := (WithLp.equiv 2 (Fin n → ℝ)).symm fun i ↦
    if i.1 + 1 < n then sys.fInit i t (y 0) u else sys.fLast t x u
  C _ _ := Matrix.of fun _ j ↦ if j.1 = 0 then 1 else 0

@[simp]
theorem TriangularControlSystem.toNonlinearControlSystem_A_apply {n m : ℕ}
    (sys : TriangularControlSystem n m) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin 1)) (u : EuclideanSpace ℝ (Fin m)) (i j : Fin n) :
    sys.toNonlinearControlSystem.A t y u i j =
      if j.1 = i.1 + 1 then sys.a j t (y 0) u else 0 := rfl

@[simp]
theorem TriangularControlSystem.toNonlinearControlSystem_f_apply {n m : ℕ}
    (sys : TriangularControlSystem n m) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin 1)) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    sys.toNonlinearControlSystem.f t y x u i =
      if i.1 + 1 < n then sys.fInit i t (y 0) u else sys.fLast t x u := rfl

@[simp]
theorem TriangularControlSystem.toNonlinearControlSystem_C_apply {n m : ℕ}
    (sys : TriangularControlSystem n m) (t : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (r : Fin 1) (j : Fin n) :
    sys.toNonlinearControlSystem.C t u r j = if j.1 = 0 then 1 else 0 := rfl

/-- **Hypothesis H1 (Triangular Regularity Assumptions, line 316):**
1. Joint continuity of `a_j(t, ·, ·)`, `fInit_i(t, ·, ·)`, and `fLast(t, ·, ·)` for each `t ≥ 0`;
2. Measurability of `a_j(·, x₁, u)`, `fInit_i(·, x₁, u)`, and `fLast(·, x, u)` on `[0, ∞)`;
3. Local Lipschitz continuity of `a_j`, `fInit_i` in `x₁` and of `fLast` in `x`;
4. Local uniform essential boundedness of `a_j`, `fInit_i`, and `fLast(·, 0, ·)` on bounded
   `(t, x₁, u)`-balls. -/
def HasTriangularRegularityH1 {n m : ℕ} (sys : TriangularControlSystem n m) : Prop :=
  (∀ j : Fin n, 0 < j.1 → ∀ t ≥ (0 : ℝ),
    Continuous fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ sys.a j t p.1 p.2) ∧
  (∀ i : Fin n, i.1 + 1 < n → ∀ t ≥ (0 : ℝ),
    Continuous fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ sys.fInit i t p.1 p.2) ∧
  (∀ t ≥ (0 : ℝ),
    Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      sys.fLast t p.1 p.2) ∧
  (∀ j : Fin n, 0 < j.1 → ∀ x₁ u,
    AEStronglyMeasurable (fun t ↦ sys.a j t x₁ u) (volume.restrict (Ici 0))) ∧
  (∀ i : Fin n, i.1 + 1 < n → ∀ x₁ u,
    AEStronglyMeasurable (fun t ↦ sys.fInit i t x₁ u) (volume.restrict (Ici 0))) ∧
  (∀ x u,
    AEStronglyMeasurable (fun t ↦ sys.fLast t x u) (volume.restrict (Ici 0))) ∧
  (∀ j : Fin n, 0 < j.1 → ∀ a b Rx₁ Ru : ℝ, 0 ≤ a → a ≤ b → 0 ≤ Rx₁ → 0 ≤ Ru →
    ∃ L > 0, ∀ t ∈ Icc a b, ∀ u, ‖u‖ ≤ Ru →
      ∀ x₁ x₁', |x₁| ≤ Rx₁ → |x₁'| ≤ Rx₁ →
        |sys.a j t x₁ u - sys.a j t x₁' u| ≤ L * |x₁ - x₁'|) ∧
  (∀ i : Fin n, i.1 + 1 < n → ∀ a b Rx₁ Ru : ℝ, 0 ≤ a → a ≤ b → 0 ≤ Rx₁ → 0 ≤ Ru →
    ∃ L > 0, ∀ t ∈ Icc a b, ∀ u, ‖u‖ ≤ Ru →
      ∀ x₁ x₁', |x₁| ≤ Rx₁ → |x₁'| ≤ Rx₁ →
        |sys.fInit i t x₁ u - sys.fInit i t x₁' u| ≤ L * |x₁ - x₁'|) ∧
  (∀ a b Rx Ru : ℝ, 0 ≤ a → a ≤ b → 0 ≤ Rx → 0 ≤ Ru →
    ∃ L > 0, ∀ t ∈ Icc a b, ∀ u, ‖u‖ ≤ Ru →
      ∀ z₁ z₂, ‖z₁‖ ≤ Rx → ‖z₂‖ ≤ Rx →
        |sys.fLast t z₁ u - sys.fLast t z₂ u| ≤ L * ‖z₁ - z₂‖) ∧
  (∀ a b Rx₁ Ru : ℝ, 0 ≤ a → a ≤ b → 0 ≤ Rx₁ → 0 ≤ Ru →
    ∃ B > 0, ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x₁ u, |x₁| ≤ Rx₁ → ‖u‖ ≤ Ru →
      (∀ j : Fin n, 0 < j.1 → |sys.a j t x₁ u| ≤ B) ∧
      (∀ i : Fin n, i.1 + 1 < n → |sys.fInit i t x₁ u| ≤ B) ∧
      |sys.fLast t 0 u| ≤ B)

private lemma norm_matrix_le_of_entry_bound {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hM : ∀ i j, |M i j| ≤ C) :
    ‖M‖ ≤ (p : ℝ) * (q : ℝ) * C := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  let Av := (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) M v
  have hrow : ∀ i : Fin p, |Av i| ≤ (q : ℝ) * C * ‖v‖ := by
    intro i
    have hAv : Av i = ∑ j : Fin q, M i j * v j := by
      simp [Av, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_apply, Matrix.mulVec,
        dotProduct, EuclideanSpace.basisFun_apply, Pi.single_apply]
    rw [hAv]
    calc |∑ j : Fin q, M i j * v j|
      _ ≤ ∑ j : Fin q, |M i j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin q, C * ‖v‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul (hM i j) (PiLp.norm_apply_le v j) (abs_nonneg _) hC
      _ = (q : ℝ) * C * ‖v‖ := by simp [mul_assoc]
  have hsq : ‖Av‖ ^ 2 ≤ ((p : ℝ) * (q : ℝ) * C * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin p, ‖Av i‖ ^ 2
      _ ≤ ∑ _i : Fin p, ((q : ℝ) * C * ‖v‖) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Real.norm_eq_abs]
          exact sq_le_sq' (by nlinarith [abs_nonneg (Av i), hrow i]) (hrow i)
      _ = (p : ℝ) * ((q : ℝ) * C * ‖v‖) ^ 2 := by simp
      _ ≤ ((p : ℝ) * (q : ℝ) * C * ‖v‖) ^ 2 := by
          have hp1 : (p : ℝ) ≤ (p : ℝ) ^ 2 := by
            rcases Nat.eq_zero_or_pos p with rfl | hp
            · simp
            · have hp' : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp; nlinarith
          have hnonneg : 0 ≤ ((q : ℝ) * C * ‖v‖) ^ 2 := sq_nonneg _
          calc (p : ℝ) * ((q : ℝ) * C * ‖v‖) ^ 2
            _ ≤ (p : ℝ) ^ 2 * ((q : ℝ) * C * ‖v‖) ^ 2 := mul_le_mul_of_nonneg_right hp1 hnonneg
            _ = ((p : ℝ) * (q : ℝ) * C * ‖v‖) ^ 2 := by ring
  nlinarith [norm_nonneg Av, show 0 ≤ (p : ℝ) * (q : ℝ) * C * ‖v‖ by positivity]

private lemma norm_euclidean_le_of_coord_bound {n : ℕ} (w : EuclideanSpace ℝ (Fin n))
    {C : ℝ} (hC : 0 ≤ C) (hw : ∀ i : Fin n, |w i| ≤ C) :
    ‖w‖ ≤ (n : ℝ) * C := by
  have hsq : ‖w‖ ^ 2 ≤ ((n : ℝ) * C) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin n, ‖w i‖ ^ 2
      _ ≤ ∑ _i : Fin n, C ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Real.norm_eq_abs]
          exact sq_le_sq' (by nlinarith [abs_nonneg (w i), hw i]) (hw i)
      _ = (n : ℝ) * C ^ 2 := by simp
      _ ≤ ((n : ℝ) * C) ^ 2 := by
          have hn1 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
            rcases Nat.eq_zero_or_pos n with rfl | hn
            · simp
            · have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn; nlinarith
          nlinarith [sq_nonneg C]
  nlinarith [norm_nonneg w, show 0 ≤ (n : ℝ) * C by positivity]

/-- Triangular regularity **H1** implies `IsCaratheodoryRegular` for the embedded control system. -/
theorem HasTriangularRegularityH1.isCaratheodoryRegular {n m : ℕ}
    {sys : TriangularControlSystem n m} (hH1 : HasTriangularRegularityH1 sys) :
    IsCaratheodoryRegular sys.toNonlinearControlSystem := by
  obtain ⟨ha_cont, hfInit_cont, hfLast_cont, ha_meas, hfInit_meas, hfLast_meas,
    _, _, hfLast_lip, hbound⟩ := hH1
  rw [isCaratheodoryRegular_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [TriangularControlSystem.toNonlinearControlSystem_A_apply]
    split_ifs with hij
    · have hy0 : Continuous fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m) ↦
          (p.1 0, p.2) :=
        ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_fst).prodMk continuous_snd
      exact (ha_cont j (by omega) t ht).comp hy0
    · exact continuous_const
  · intro _ _
    exact continuous_const
  · intro t ht
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.continuous.comp
      (continuous_pi fun i ↦ ?_)
    change Continuous fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) ↦ sys.toNonlinearControlSystem.f t p.1 p.2.1 p.2.2 i
    simp only [TriangularControlSystem.toNonlinearControlSystem_f_apply]
    split_ifs with hi
    · have hyu : Continuous fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin n) ×
          EuclideanSpace ℝ (Fin m) ↦ (p.1 0, p.2.2) :=
        ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_fst).prodMk
          (continuous_snd.comp continuous_snd)
      exact (hfInit_cont i hi t ht).comp hyu
    · have hxu : Continuous fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin n) ×
          EuclideanSpace ℝ (Fin m) ↦ (p.2.1, p.2.2) :=
        (continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd)
      exact (hfLast_cont t ht).comp hxu
  · intro y u
    have heq : (fun t ↦ sys.toNonlinearControlSystem.A t y u) =
        fun t ↦ ∑ i : Fin n, ∑ j : Fin n,
          (sys.toNonlinearControlSystem.A t y u i j) • Matrix.single i j (1 : ℝ) := by
      ext t i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hj'; simp [hj']
        · intro hm; exact absurd (Finset.mem_univ j) hm
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun j' _ ↦ ?_
        simp [hi']
      · intro hm; exact absurd (Finset.mem_univ i) hm
    rw [heq]
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ ?_
    have hentry : AEStronglyMeasurable (fun t ↦ sys.toNonlinearControlSystem.A t y u i j)
        (volume.restrict (Ici 0)) := by
      simp only [TriangularControlSystem.toNonlinearControlSystem_A_apply]
      split_ifs with hij
      · exact ha_meas j (by omega) (y 0) u
      · exact aestronglyMeasurable_const
    exact hentry.smul_const _
  · intro _
    exact aestronglyMeasurable_const
  · intro y x u
    have heq : (fun t ↦ sys.toNonlinearControlSystem.f t y x u) =
        fun t ↦ ∑ i : Fin n,
          (sys.toNonlinearControlSystem.f t y x u i) • EuclideanSpace.single i (1 : ℝ) := by
      ext t i
      change (sys.toNonlinearControlSystem.f t y x u).ofLp i =
        (∑ c : Fin n, (sys.toNonlinearControlSystem.f t y x u c) •
          EuclideanSpace.single c (1 : ℝ)).ofLp i
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single i]
      · simp [-TriangularControlSystem.toNonlinearControlSystem_f_apply]
      · intro i' _ hi'
        simp [-TriangularControlSystem.toNonlinearControlSystem_f_apply, Ne.symm hi']
      · intro hm; exact absurd (Finset.mem_univ i) hm
    rw [heq]
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ ?_
    have hcoord : AEStronglyMeasurable (fun t ↦ sys.toNonlinearControlSystem.f t y x u i)
        (volume.restrict (Ici 0)) := by
      simp only [TriangularControlSystem.toNonlinearControlSystem_f_apply]
      split_ifs with hi
      · exact hfInit_meas i hi (y 0) u
      · exact hfLast_meas x u
    exact hcoord.smul_const _
  · intro a b Ry Ru Rx ha hab _ hRu hRx
    obtain ⟨L, hL, hLip⟩ := hfLast_lip a b Rx Ru ha hab hRx hRu
    refine ⟨L, hL, fun t ht y u _ hu z₁ z₂ hz₁ hz₂ ↦ ?_⟩
    have hdiff_sq : ‖sys.toNonlinearControlSystem.f t y z₁ u -
        sys.toNonlinearControlSystem.f t y z₂ u‖ ^ 2 ≤ (L * ‖z₁ - z₂‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ i : Fin n,
          ‖(sys.toNonlinearControlSystem.f t y z₁ u -
            sys.toNonlinearControlSystem.f t y z₂ u) i‖ ^ 2 ≤
          if i.1 + 1 < n then 0 else (L * ‖z₁ - z₂‖) ^ 2 := by
        intro i
        rw [PiLp.sub_apply, TriangularControlSystem.toNonlinearControlSystem_f_apply,
          TriangularControlSystem.toNonlinearControlSystem_f_apply]
        split_ifs with hi
        · simp
        · rw [Real.norm_eq_abs]
          have h1 := hLip t ht u hu z₁ z₂ hz₁ hz₂
          exact sq_le_sq' (by nlinarith [abs_nonneg (sys.fLast t z₁ u - sys.fLast t z₂ u), h1]) h1
      calc ∑ i : Fin n,
            ‖(sys.toNonlinearControlSystem.f t y z₁ u -
              sys.toNonlinearControlSystem.f t y z₂ u) i‖ ^ 2
        _ ≤ ∑ i : Fin n, if i.1 + 1 < n then (0 : ℝ) else (L * ‖z₁ - z₂‖) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ ≤ (L * ‖z₁ - z₂‖) ^ 2 := by
            rcases Nat.eq_zero_or_pos n with rfl | hn
            · simp only [Finset.univ_eq_empty, Finset.sum_empty]
              positivity
            · let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
              have hi_not_lt : ¬ (n - 1 + 1 < n) := by omega
              have hsum_single : (∑ i : Fin n,
                  if i.1 + 1 < n then (0 : ℝ) else (L * ‖z₁ - z₂‖) ^ 2) =
                  (L * ‖z₁ - z₂‖) ^ 2 := by
                rw [Finset.sum_eq_single lastIdx]
                · simp [lastIdx, hi_not_lt]
                · intro i _ hne
                  have hi_lt : i.1 + 1 < n := by
                    have : i.1 ≠ n - 1 := fun h ↦ hne (Fin.ext h)
                    omega
                  simp [hi_lt]
                · intro hmem; exact absurd (Finset.mem_univ lastIdx) hmem
              rw [hsum_single]
    nlinarith [norm_nonneg (sys.toNonlinearControlSystem.f t y z₁ u -
      sys.toNonlinearControlSystem.f t y z₂ u),
      show 0 ≤ L * ‖z₁ - z₂‖ by positivity]
  · intro a b Ry Ru ha hab hRy hRu
    obtain ⟨B₀, hB₀, hB⟩ := hbound a b Ry Ru ha hab hRy hRu
    let B : ℝ := (n : ℝ) * (n : ℝ) * B₀ + (n : ℝ) + 1
    refine ⟨B, by positivity, ?_⟩
    filter_upwards [hB] with t ht y u hy hu
    have hy0 : |y 0| ≤ Ry := (PiLp.norm_apply_le y 0).trans hy
    obtain ⟨haB, hfInitB, hfLastB⟩ := ht (y 0) u hy0 hu
    refine ⟨?_, ?_, ?_⟩
    · refine (norm_matrix_le_of_entry_bound _ (le_of_lt hB₀) fun i j ↦ ?_).trans (by
        dsimp only [B]; nlinarith)
      simp only [TriangularControlSystem.toNonlinearControlSystem_A_apply]
      split_ifs with hij
      · exact haB j (by omega)
      · simpa using le_of_lt hB₀
    · refine (norm_matrix_le_of_entry_bound _ zero_le_one fun _ j ↦ ?_).trans (by
        have hnn : 0 ≤ (n : ℝ) * (n : ℝ) * B₀ := by positivity
        dsimp only [B]
        norm_num
        linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity])
      simp only [TriangularControlSystem.toNonlinearControlSystem_C_apply]
      split_ifs <;> norm_num
    · refine (norm_euclidean_le_of_coord_bound _ (le_of_lt hB₀) fun i ↦ ?_).trans ?_
      · simp only [TriangularControlSystem.toNonlinearControlSystem_f_apply]
        split_ifs with hi
        · exact hfInitB i hi
        · exact hfLastB
      · have hn_le : (n : ℝ) * B₀ ≤ (n : ℝ) * (n : ℝ) * B₀ := by
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · simp
          · have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
            have : 1 * ((n : ℝ) * B₀) ≤ (n : ℝ) * ((n : ℝ) * B₀) :=
              mul_le_mul_of_nonneg_right hn' (by positivity)
            linarith
        dsimp only [B]
        linarith

/-- Extract a uniform a.e. bound `B > 0` on all superdiagonal entries `|sys.a k r (y r 0) (u r)|`
along `L_∞([t₀, τ])` trajectories `y` and inputs `u`. -/
theorem HasTriangularRegularityH1.exists_bound_superdiag {n m : ℕ}
    {sys : TriangularControlSystem n m} (hH1 : HasTriangularRegularityH1 sys)
    {t₀ τ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀τ : t₀ ≤ τ)
    {y : ℝ → EuclideanSpace ℝ (Fin 1)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : IsBoundedMeasurableOn y t₀ τ) (hu : IsBoundedMeasurableOn u t₀ τ) :
    ∃ B > 0, ∀ᵐ r ∂volume.restrict (Icc t₀ τ),
      ∀ k : Fin n, 0 < k.1 → |sys.a k r (y r 0) (u r)| ≤ B := by
  obtain ⟨Ry, hRy0, hRy⟩ := hy.exists_nonneg_norm_le
  obtain ⟨Ru, hRu0, hRu⟩ := hu.exists_nonneg_norm_le
  obtain ⟨B, hB, hbound⟩ := hH1.2.2.2.2.2.2.2.2.2 t₀ τ Ry Ru ht₀ ht₀τ hRy0 hRu0
  refine ⟨B, hB, ?_⟩
  filter_upwards [hRy, hRu, hbound] with r hyr hur hbr k hk
  exact (hbr (y r 0) (u r) ((PiLp.norm_apply_le (y r) 0).trans hyr) hur).1 k hk

end TriangularSystem

/-! ### Nilpotent Iterated-Integral Expansion of `sysFundamentalMatrix` (eqs. 3.4–3.7) -/

section TriangularFundamentalMatrix

/-- Coordinatewise integral equation for `sysFundamentalMatrix` of a triangular system:
for all `s, t ∈ [t₀, τ]` and `i, j : Fin n`,
`Φ(t, s) i j = δ_{i, j} + ∫ r in s..t, a_{i+1}(r, y(r) 0, u(r)) Φ(r, s) (i + 1) j`. -/
theorem triangular_fundamentalMatrix_apply_eq_add_intervalIntegral {n m : ℕ}
    (sys : TriangularControlSystem n m) (hH1 : HasTriangularRegularityH1 sys)
    {t₀ τ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀τ : t₀ ≤ τ)
    {y : ℝ → EuclideanSpace ℝ (Fin 1)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : IsBoundedMeasurableOn y t₀ τ) (hu : IsBoundedMeasurableOn u t₀ τ)
    {s t : ℝ} (hs : s ∈ Icc t₀ τ) (ht : t ∈ Icc t₀ τ) (i j : Fin n) :
    sysFundamentalMatrix sys.toNonlinearControlSystem hH1.isCaratheodoryRegular
        ht₀ ht₀τ hy hu t s i j =
      (if i = j then (1 : ℝ) else 0) +
      ∫ r in s..t,
        if h : i.1 + 1 < n then
          sys.a ⟨i.1 + 1, h⟩ r (y r 0) (u r) *
            sysFundamentalMatrix sys.toNonlinearControlSystem hH1.isCaratheodoryRegular
              ht₀ ht₀τ hy hu r s ⟨i.1 + 1, h⟩ j
        else 0 := by
  have hreg : IsCaratheodoryRegular sys.toNonlinearControlSystem := hH1.isCaratheodoryRegular
  let M : ℝ → Matrix (Fin n) (Fin n) ℝ := fun r ↦ sys.toNonlinearControlSystem.A r (y r) (u r)
  have hM_meas := hreg.aestronglyMeasurable_A_comp ht₀ hy.1 hu.1
  have hM_bound : ∀ᵐ r ∂volume.restrict (Icc t₀ τ), ‖M r‖ ≤
      (hreg.exists_bound_A_C_comp ht₀ ht₀τ hy hu).choose :=
    (hreg.exists_bound_A_C_comp ht₀ ht₀τ hy hu).choose_spec.2.2.2.mono fun _ h ↦ h.1
  have hcol := fundamentalMatrixCol_eq_add_intervalIntegral M t₀ τ ht₀τ hM_meas hM_bound hs ht j
  let pi : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i
  have hlip := isCaratheodoryLipschitzOn_linearMatrixField ht₀τ hM_meas hM_bound
  have hint_all := hlip.integrableOn_comp
    (continuousOn_fundamentalMatrixCol M t₀ τ ht₀τ hM_meas hM_bound hs j)
  have hii : IntervalIntegrable
      (fun r ↦ linearMatrixField M r
        (fundamentalMatrixCol M t₀ τ ht₀τ hM_meas hM_bound s j r)) volume s t := by
    rcases le_total s t with hst | hts
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr
        (hint_all.mono_set (Icc_subset_Icc hs.1 ht.2))
    · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hts).mpr
        (hint_all.mono_set (Icc_subset_Icc ht.1 hs.2))).symm
  have hproj := congrArg pi hcol
  have hcomm := pi.intervalIntegral_comp_comm hii
  change sysFundamentalMatrix sys.toNonlinearControlSystem hreg ht₀ ht₀τ hy hu t s i j =
    pi (EuclideanSpace.single j 1) +
      pi (∫ r in s..t, linearMatrixField M r
        (fundamentalMatrixCol M t₀ τ ht₀τ hM_meas hM_bound s j r)) at hproj
  rw [← hcomm] at hproj
  simp only [pi, PiLp.proj_apply, PiLp.single_apply] at hproj
  rw [hproj]
  congr 1
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  simp only [linearMatrixField_apply, ← Matrix.toEuclideanCLM_apply,
    Matrix.toEuclideanCLM_apply_apply, M,
    TriangularControlSystem.toNonlinearControlSystem_A_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i.1 + 1, h⟩]
    · simp [sysFundamentalMatrix_def, fundamentalMatrix_apply]
    · intro k _ hne
      have hk : k.1 ≠ i.1 + 1 := fun h1 ↦ hne (Fin.ext h1)
      simp [hk]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk : k.1 ≠ i.1 + 1 := fun h1 ↦ h (h1 ▸ k.2)
    simp [hk]

/-- **Lower-triangular vanishing of `Φ(t, s)`:** `Φ(t, s) i j = 0` whenever `j.1 < i.1`. -/
theorem triangular_fundamentalMatrix_eq_zero_of_lt {n m : ℕ}
    (sys : TriangularControlSystem n m) (hH1 : HasTriangularRegularityH1 sys)
    {t₀ τ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀τ : t₀ ≤ τ)
    {y : ℝ → EuclideanSpace ℝ (Fin 1)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : IsBoundedMeasurableOn y t₀ τ) (hu : IsBoundedMeasurableOn u t₀ τ)
    {t s : ℝ} (ht : t ∈ Icc t₀ τ) (hs : s ∈ Icc t₀ τ) {i j : Fin n} (hij : j.1 < i.1) :
    sysFundamentalMatrix sys.toNonlinearControlSystem hH1.isCaratheodoryRegular
      ht₀ ht₀τ hy hu t s i j = 0 := by
  have hind : ∀ k : ℕ, ∀ (i' : Fin n), n - 1 - i'.1 = k → ∀ t' ∈ Icc t₀ τ,
      j.1 < i'.1 →
      sysFundamentalMatrix sys.toNonlinearControlSystem hH1.isCaratheodoryRegular
        ht₀ ht₀τ hy hu t' s i' j = 0 := by
    intro k
    induction k with
    | zero =>
        intro i' hk t' ht' hj'
        rw [triangular_fundamentalMatrix_apply_eq_add_intervalIntegral
          sys hH1 ht₀ ht₀τ hy hu hs ht' i' j]
        have hne : i' ≠ j := fun h ↦ by omega
        have hnot : ¬ (i'.1 + 1 < n) := by omega
        simp [hne, hnot]
    | succ k ih =>
        intro i' hk t' ht' hj'
        rw [triangular_fundamentalMatrix_apply_eq_add_intervalIntegral
          sys hH1 ht₀ ht₀τ hy hu hs ht' i' j]
        have hne : i' ≠ j := fun h ↦ by omega
        simp only [hne, ↓reduceIte, zero_add]
        have hint0 : ∀ r ∈ uIcc s t',
            (if h : i'.1 + 1 < n then
              sys.a ⟨i'.1 + 1, h⟩ r (y r 0) (u r) *
                sysFundamentalMatrix sys.toNonlinearControlSystem hH1.isCaratheodoryRegular
                  ht₀ ht₀τ hy hu r s ⟨i'.1 + 1, h⟩ j
            else 0) = 0 := by
          intro r hr
          split_ifs with h
          · have hr_mem : r ∈ Icc t₀ τ := uIcc_subset_Icc hs ht' hr
            rw [ih ⟨i'.1 + 1, h⟩ (by dsimp; omega) r hr_mem (by dsimp; omega), mul_zero]
          · rfl
        rw [intervalIntegral.integral_congr hint0, intervalIntegral.integral_zero]
  exact hind (n - 1 - i.1) i rfl t ht hij

/-- **Diagonal ones of `Φ(t, s)`:** `Φ(t, s) i i = 1` for all `t, s ∈ [t₀, τ]` and `i : Fin n`. -/
theorem triangular_fundamentalMatrix_diag {n m : ℕ}
    (sys : TriangularControlSystem n m) (hH1 : HasTriangularRegularityH1 sys)
    {t₀ τ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀τ : t₀ ≤ τ)
    {y : ℝ → EuclideanSpace ℝ (Fin 1)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : IsBoundedMeasurableOn y t₀ τ) (hu : IsBoundedMeasurableOn u t₀ τ)
    {t s : ℝ} (ht : t ∈ Icc t₀ τ) (hs : s ∈ Icc t₀ τ) (i : Fin n) :
    sysFundamentalMatrix sys.toNonlinearControlSystem hH1.isCaratheodoryRegular
      ht₀ ht₀τ hy hu t s i i = 1 := by
  rw [triangular_fundamentalMatrix_apply_eq_add_intervalIntegral
    sys hH1 ht₀ ht₀τ hy hu hs ht i i]
  simp only [↓reduceIte]
  have hint0 : ∀ r ∈ uIcc s t,
      (if h : i.1 + 1 < n then
        sys.a ⟨i.1 + 1, h⟩ r (y r 0) (u r) *
          sysFundamentalMatrix sys.toNonlinearControlSystem hH1.isCaratheodoryRegular
            ht₀ ht₀τ hy hu r s ⟨i.1 + 1, h⟩ i
      else 0) = 0 := by
    intro r hr
    split_ifs with h
    · have hr_mem : r ∈ Icc t₀ τ := uIcc_subset_Icc hs ht hr
      rw [triangular_fundamentalMatrix_eq_zero_of_lt sys hH1 ht₀ ht₀τ hy hu hr_mem hs
        (by dsimp; omega), mul_zero]
    · rfl
  rw [intervalIntegral.integral_congr hint0, intervalIntegral.integral_zero, add_zero]

/-- Superdiagonal recurrence for `i.1 < j.1`:
`Φ(t, s) i j = ∫ r in s..t, a_{i+1}(r, y(r) 0, u(r)) Φ(r, s) (i + 1) j`. -/
theorem triangular_fundamentalMatrix_eq_intervalIntegral_succ {n m : ℕ}
    (sys : TriangularControlSystem n m) (hH1 : HasTriangularRegularityH1 sys)
    {t₀ τ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀τ : t₀ ≤ τ)
    {y : ℝ → EuclideanSpace ℝ (Fin 1)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : IsBoundedMeasurableOn y t₀ τ) (hu : IsBoundedMeasurableOn u t₀ τ)
    {t s : ℝ} (ht : t ∈ Icc t₀ τ) (hs : s ∈ Icc t₀ τ) {i j : Fin n} (hij : i.1 < j.1) :
    sysFundamentalMatrix sys.toNonlinearControlSystem hH1.isCaratheodoryRegular
        ht₀ ht₀τ hy hu t s i j =
      ∫ r in s..t,
        sys.a ⟨i.1 + 1, lt_of_le_of_lt hij j.2⟩ r (y r 0) (u r) *
          sysFundamentalMatrix sys.toNonlinearControlSystem hH1.isCaratheodoryRegular
            ht₀ ht₀τ hy hu r s ⟨i.1 + 1, lt_of_le_of_lt hij j.2⟩ j := by
  rw [triangular_fundamentalMatrix_apply_eq_add_intervalIntegral
    sys hH1 ht₀ ht₀τ hy hu hs ht i j]
  have hne : i ≠ j := fun h ↦ by omega
  have hi_succ : i.1 + 1 < n := lt_of_le_of_lt hij j.2
  simp [hne, hi_succ]

/-- Interval integral of `(r - s) ^ d` over `[s, t]`. -/
theorem intervalIntegral_sub_left_pow (s t : ℝ) (d : ℕ) :
    (∫ r in s..t, (r - s) ^ d) = (t - s) ^ (d + 1) / ((d + 1 : ℕ) : ℝ) := by
  have hderiv : ∀ r ∈ uIcc s t,
      HasDerivAt (fun x : ℝ ↦ (x - s) ^ (d + 1) / ((d + 1 : ℕ) : ℝ)) ((r - s) ^ d) r := by
    intro r _
    have h1 : HasDerivAt (fun x : ℝ ↦ x - s) 1 r := (hasDerivAt_id r).sub_const s
    have h2 : HasDerivAt (fun x : ℝ ↦ (x - s) ^ (d + 1))
        (((d + 1 : ℕ) : ℝ) * (r - s) ^ d * 1) r := h1.pow (d + 1)
    have hne : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
    exact (h2.div_const ((d + 1 : ℕ) : ℝ)).congr_deriv (by field_simp [hne])
  have hint : IntervalIntegrable (fun r : ℝ ↦ (r - s) ^ d) volume s t :=
    ((continuous_id.sub continuous_const).pow d).intervalIntegrable s t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp

private lemma intervalIntegral_left_sub_pow (t s : ℝ) (d : ℕ) :
    (∫ r in t..s, (s - r) ^ d) = (s - t) ^ (d + 1) / ((d + 1 : ℕ) : ℝ) := by
  have hderiv : ∀ r ∈ uIcc t s,
      HasDerivAt (fun x : ℝ ↦ -((s - x) ^ (d + 1) / ((d + 1 : ℕ) : ℝ))) ((s - r) ^ d) r := by
    intro r _
    have h1 : HasDerivAt (fun x : ℝ ↦ s - x) (-1) r := (hasDerivAt_id r).const_sub s
    have h2 : HasDerivAt (fun x : ℝ ↦ (s - x) ^ (d + 1))
        (((d + 1 : ℕ) : ℝ) * (s - r) ^ d * (-1)) r := h1.pow (d + 1)
    have hne : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
    exact ((h2.div_const ((d + 1 : ℕ) : ℝ)).neg).congr_deriv (by field_simp [hne])
  have hint : IntervalIntegrable (fun r : ℝ ↦ (s - r) ^ d) volume t s :=
    ((continuous_const.sub continuous_id).pow d).intervalIntegrable t s
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp

/-- **Factorial entry bound on `Φ(t, s)`:**
If `|a_k(r, y(r) 0, u(r))| ≤ B` a.e. on `[t₀, τ]`, then for all `t, s ∈ [t₀, τ]` and `i.1 ≤ j.1`,
`|Φ(t, s) i j| ≤ (B * |t - s|) ^ (j.1 - i.1) / (j.1 - i.1)!`. -/
theorem abs_triangular_fundamentalMatrix_le {n m : ℕ}
    (sys : TriangularControlSystem n m) (hH1 : HasTriangularRegularityH1 sys)
    {t₀ τ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀τ : t₀ ≤ τ)
    {y : ℝ → EuclideanSpace ℝ (Fin 1)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : IsBoundedMeasurableOn y t₀ τ) (hu : IsBoundedMeasurableOn u t₀ τ)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB_ae : ∀ᵐ r ∂volume.restrict (Icc t₀ τ),
      ∀ k : Fin n, 0 < k.1 → |sys.a k r (y r 0) (u r)| ≤ B)
    {t s : ℝ} (ht : t ∈ Icc t₀ τ) (hs : s ∈ Icc t₀ τ) {i j : Fin n} (hij : i.1 ≤ j.1) :
    |sysFundamentalMatrix sys.toNonlinearControlSystem hH1.isCaratheodoryRegular
        ht₀ ht₀τ hy hu t s i j| ≤
      (B * |t - s|) ^ (j.1 - i.1) / ((j.1 - i.1).factorial : ℝ) := by
  let hreg := hH1.isCaratheodoryRegular
  let Φ := sysFundamentalMatrix sys.toNonlinearControlSystem hreg ht₀ ht₀τ hy hu
  have hind : ∀ d : ℕ, ∀ (i' : Fin n), j.1 - i'.1 = d → i'.1 ≤ j.1 →
      ∀ t' ∈ Icc t₀ τ,
        |Φ t' s i' j| ≤ (B * |t' - s|) ^ d / (d.factorial : ℝ) := by
    intro d
    induction d with
    | zero =>
        intro i' hd hi'j t' ht'
        have heq : i' = j := Fin.ext (by omega)
        subst heq
        dsimp only [Φ]
        rw [triangular_fundamentalMatrix_diag sys hH1 ht₀ ht₀τ hy hu ht' hs]
        simp
    | succ d ih =>
        intro i' hd hi'j t' ht'
        have hij' : i'.1 < j.1 := by omega
        have hi'_succ : i'.1 + 1 < n := lt_of_le_of_lt hij' j.2
        let i1 : Fin n := ⟨i'.1 + 1, hi'_succ⟩
        dsimp only [Φ]
        rw [triangular_fundamentalMatrix_eq_intervalIntegral_succ
          sys hH1 ht₀ ht₀τ hy hu ht' hs hij']
        let C : ℝ := B ^ (d + 1) / (d.factorial : ℝ)
        have hC0 : 0 ≤ C := by positivity
        rcases le_total s t' with hst' | ht's
        · have hnorm_ii : IntervalIntegrable (fun r : ℝ ↦ C * (r - s) ^ d) volume s t' :=
            (continuous_const.mul ((continuous_id.sub continuous_const).pow d)).intervalIntegrable
              s t'
          have hle : |∫ r in s..t', sys.a i1 r (y r 0) (u r) * Φ r s i1 j| ≤
              ∫ r in s..t', C * (r - s) ^ d := by
            rw [← Real.norm_eq_abs]
            refine intervalIntegral.norm_integral_le_of_norm_le hst' ?_ hnorm_ii
            filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hB_ae] with r hrB hr_mem
            have hr_t₀τ : r ∈ Icc t₀ τ := ⟨hs.1.trans hr_mem.1.le, hr_mem.2.trans ht'.2⟩
            have hih := ih i1 (by dsimp [i1]; omega) (by dsimp [i1]; omega) r hr_t₀τ
            rw [abs_of_nonneg (sub_nonneg.mpr hr_mem.1.le)] at hih
            rw [Real.norm_eq_abs, abs_mul]
            calc |sys.a i1 r (y r 0) (u r)| * |Φ r s i1 j|
              _ ≤ B * ((B * (r - s)) ^ d / (d.factorial : ℝ)) :=
                  mul_le_mul (hrB hr_t₀τ i1 (by dsimp [i1]; omega)) hih (abs_nonneg _) hB0
              _ = C * (r - s) ^ d := by dsimp only [C]; rw [mul_pow, pow_succ]; ring
          rw [intervalIntegral.integral_const_mul, intervalIntegral_sub_left_pow] at hle
          rw [abs_of_nonneg (sub_nonneg.mpr hst')]
          refine hle.trans_eq ?_
          dsimp only [C]
          rw [Nat.factorial_succ, Nat.cast_mul, mul_pow]
          field_simp [Nat.factorial_ne_zero d, Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)]
        · rw [intervalIntegral.integral_symm t' s, abs_neg]
          have hnorm_ii : IntervalIntegrable (fun r : ℝ ↦ C * (s - r) ^ d) volume t' s :=
            (continuous_const.mul ((continuous_const.sub continuous_id).pow d)).intervalIntegrable
              t' s
          have hle : |∫ r in t'..s, sys.a i1 r (y r 0) (u r) * Φ r s i1 j| ≤
              ∫ r in t'..s, C * (s - r) ^ d := by
            rw [← Real.norm_eq_abs]
            refine intervalIntegral.norm_integral_le_of_norm_le ht's ?_ hnorm_ii
            filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hB_ae] with r hrB hr_mem
            have hr_t₀τ : r ∈ Icc t₀ τ := ⟨ht'.1.trans hr_mem.1.le, hr_mem.2.trans hs.2⟩
            have hih := ih i1 (by dsimp [i1]; omega) (by dsimp [i1]; omega) r hr_t₀τ
            rw [abs_of_nonpos (sub_nonpos.mpr hr_mem.2), neg_sub] at hih
            rw [Real.norm_eq_abs, abs_mul]
            calc |sys.a i1 r (y r 0) (u r)| * |Φ r s i1 j|
              _ ≤ B * ((B * (s - r)) ^ d / (d.factorial : ℝ)) :=
                  mul_le_mul (hrB hr_t₀τ i1 (by dsimp [i1]; omega)) hih (abs_nonneg _) hB0
              _ = C * (s - r) ^ d := by dsimp only [C]; rw [mul_pow, pow_succ]; ring
          rw [intervalIntegral.integral_const_mul, intervalIntegral_left_sub_pow] at hle
          rw [abs_of_nonpos (sub_nonpos.mpr ht's), neg_sub]
          refine hle.trans_eq ?_
          dsimp only [C]
          rw [Nat.factorial_succ, Nat.cast_mul, mul_pow]
          field_simp [Nat.factorial_ne_zero d, Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)]
  exact hind (j.1 - i.1) i rfl hij t ht

/-- Right Lebesgue point predicate at `t₀` with right limit `L`:
`(t - t₀)⁻¹ ∫_{t₀}^t |g(s) - L| ds → 0` as `t → t₀⁺`. -/
def IsRightLebesguePointAt (g : ℝ → ℝ) (t₀ L : ℝ) : Prop :=
  Tendsto (fun t ↦ (t - t₀)⁻¹ * ∫ s in t₀..t, |g s - L|) (𝓝[>] t₀) (𝓝 0)

theorem isRightLebesguePointAt_def (g : ℝ → ℝ) (t₀ L : ℝ) :
    IsRightLebesguePointAt g t₀ L =
      Tendsto (fun t ↦ (t - t₀)⁻¹ * ∫ s in t₀..t, |g s - L|) (𝓝[>] t₀) (𝓝 0) := rfl

/-- Asymptotic coefficient `E_{i, j} := (∏_{r = i+1}^j a₀(r)) / (j - i)!` for `i ≤ j`
(equations (3.5)–(3.6)). -/
noncomputable def triangularCoeffLimit {n : ℕ} (a₀ : Fin n → ℝ) (i j : Fin n) : ℝ :=
  (∏ r ∈ Finset.Ioc i.1 j.1, if hr : r < n then a₀ ⟨r, hr⟩ else 1) /
    ((j.1 - i.1).factorial : ℝ)

/-- Nonvanishing of `E_{i, j}` whenever `i.1 ≤ j.1` and `a₀ r ≠ 0` for all `0 < r.1`. -/
theorem triangularCoeffLimit_ne_zero {n : ℕ} {a₀ : Fin n → ℝ}
    (ha₀ : ∀ r : Fin n, 0 < r.1 → a₀ r ≠ 0) {i j : Fin n} (_hij : i.1 ≤ j.1) :
    triangularCoeffLimit a₀ i j ≠ 0 := by
  dsimp only [triangularCoeffLimit]
  refine div_ne_zero (Finset.prod_ne_zero_iff.mpr fun r hr ↦ ?_)
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  rw [Finset.mem_Ioc] at hr
  split_ifs with hrn
  · exact ha₀ ⟨r, hrn⟩ (by dsimp; omega)
  · exact one_ne_zero

private lemma triangularCoeffLimit_succ {n : ℕ} (a₀ : Fin n → ℝ) {i j : Fin n} (hij : i.1 < j.1) :
    triangularCoeffLimit a₀ i j =
      a₀ ⟨i.1 + 1, lt_of_le_of_lt hij j.2⟩ *
        triangularCoeffLimit a₀ ⟨i.1 + 1, lt_of_le_of_lt hij j.2⟩ j /
        (((j.1 - i.1) : ℕ) : ℝ) := by
  dsimp only [triangularCoeffLimit]
  have hsplit : Finset.Ioc i.1 j.1 = insert (i.1 + 1) (Finset.Ioc (i.1 + 1) j.1) := by
    ext r
    simp only [Finset.mem_Ioc, Finset.mem_insert]
    omega
  have hnotmem : i.1 + 1 ∉ Finset.Ioc (i.1 + 1) j.1 := by simp
  have hi_succ : i.1 + 1 < n := lt_of_le_of_lt hij j.2
  have hfact : (j.1 - i.1).factorial = (j.1 - i.1) * (j.1 - (i.1 + 1)).factorial := by
    have heq : j.1 - i.1 = (j.1 - (i.1 + 1)) + 1 := by omega
    rw [heq, Nat.factorial_succ]
  have hdite : (if hr : i.1 + 1 < n then a₀ ⟨i.1 + 1, hr⟩ else 1) =
      a₀ ⟨i.1 + 1, hi_succ⟩ := by
    split_ifs
    rfl
  rw [hsplit, Finset.prod_insert hnotmem, hdite, hfact, Nat.cast_mul]
  have h1 : (((j.1 - i.1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : ((j.1 - (i.1 + 1)).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [h1, h2]

/-- Right interval-average limit `(t - t₀)⁻¹ ∫_{t₀}^t g → 0` for nonnegative locally
a.e.-strongly measurable `g → 0` on `𝓝[>] t₀`. -/
theorem tendsto_right_average_of_tendsto_nhdsGT {g : ℝ → ℝ} {t₀ : ℝ}
    (hg_nonneg : ∀ r, 0 ≤ g r) (hg_tend : Tendsto g (𝓝[>] t₀) (𝓝 0))
    (hg_meas : ∀ᶠ t in 𝓝[>] t₀, AEStronglyMeasurable g (volume.restrict (Ioc t₀ t))) :
    Tendsto (fun t ↦ (t - t₀)⁻¹ * ∫ r in t₀..t, g r) (𝓝[>] t₀) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hg_tend (ε / 2) (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT (by linarith : t₀ < t₀ + δ), hg_meas] with t ht ht_meas
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg
    (inv_nonneg.mpr (sub_nonneg.mpr (le_of_lt ht.1)))
    (intervalIntegral.integral_nonneg (le_of_lt ht.1) fun r _ ↦ hg_nonneg r))]
  have hbound_Ioc : ∀ r ∈ Ioc t₀ t, g r ≤ ε / 2 := fun r hr ↦ by
    have hdist : dist r t₀ < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr.1)]
      linarith [hr.2, ht.2]
    have hgr := hball hr.1 hdist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg_nonneg r)] at hgr
    exact le_of_lt hgr
  have hg_ii : IntervalIntegrable g volume t₀ t := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt ht.1)).mpr ?_
    refine (integrableOn_const (C := ε / 2) (hs := measure_Ioc_lt_top.ne)).mono' ht_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg r)]
    exact hbound_Ioc r hr
  have hle : ∫ r in t₀..t, g r ≤ ∫ _ in t₀..t, ε / 2 := by
    refine intervalIntegral.integral_mono_ae_restrict (le_of_lt ht.1) hg_ii
      intervalIntegrable_const ?_
    have hne : ∀ᵐ r : ℝ, r ≠ t₀ := by simp [ae_iff, measure_singleton]
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne] with r hr hrt₀
    exact hbound_Ioc r ⟨lt_of_le_of_ne hr.1 (Ne.symm hrt₀), hr.2⟩
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  have hpos : 0 < t - t₀ := sub_pos.mpr ht.1
  calc (t - t₀)⁻¹ * ∫ r in t₀..t, g r
    _ ≤ (t - t₀)⁻¹ * ((t - t₀) * (ε / 2)) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (le_of_lt hpos))
    _ = ε / 2 := by field_simp [ne_of_gt hpos]
    _ < ε := half_lt_self hε

/-- **Right-Lebesgue-point asymptotic expansion of `Φ(t, t₀)` (equations (3.4)–(3.6)):**
If `t₀` is a right Lebesgue point of each superdiagonal coefficient `s ↦ a_r(s, y(s) 0, u(s))` with
limit `a₀ r`, then `Φ(t, t₀) i j / (t - t₀) ^ (j.1 - i.1) → E_{i, j}` as `t → t₀⁺` for `i ≤ j`. -/
theorem triangular_fundamentalMatrix_tendsto_asymptotic {n m : ℕ}
    (sys : TriangularControlSystem n m) (hH1 : HasTriangularRegularityH1 sys)
    {t₀ τ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀τ : t₀ < τ)
    {y : ℝ → EuclideanSpace ℝ (Fin 1)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : IsBoundedMeasurableOn y t₀ τ) (hu : IsBoundedMeasurableOn u t₀ τ)
    {a₀ : Fin n → ℝ}
    (hLeb : ∀ r : Fin n, 0 < r.1 →
      IsRightLebesguePointAt (fun s ↦ sys.a r s (y s 0) (u s)) t₀ (a₀ r))
    {i j : Fin n} (hij : i.1 ≤ j.1) :
    Tendsto
      (fun t ↦ sysFundamentalMatrix sys.toNonlinearControlSystem hH1.isCaratheodoryRegular
        ht₀ (le_of_lt ht₀τ) hy hu t t₀ i j / (t - t₀) ^ (j.1 - i.1))
      (𝓝[>] t₀) (𝓝 (triangularCoeffLimit a₀ i j)) := by
  let hreg := hH1.isCaratheodoryRegular
  let Φ := sysFundamentalMatrix sys.toNonlinearControlSystem hreg ht₀ (le_of_lt ht₀τ) hy hu
  obtain ⟨B, hB, hB_ae⟩ := hH1.exists_bound_superdiag ht₀ (le_of_lt ht₀τ) hy hu
  have ht₀_mem : t₀ ∈ Icc t₀ τ := left_mem_Icc.mpr (le_of_lt ht₀τ)
  have hioo : Ioo t₀ τ ∈ 𝓝[>] t₀ := Ioo_mem_nhdsGT ht₀τ
  have hind : ∀ d : ℕ, ∀ (i' : Fin n), j.1 - i'.1 = d → i'.1 ≤ j.1 →
      Tendsto (fun t ↦ Φ t t₀ i' j / (t - t₀) ^ d) (𝓝[>] t₀)
        (𝓝 (triangularCoeffLimit a₀ i' j)) := by
    intro d
    induction d with
    | zero =>
        intro i' hd hi'j
        have heq : i' = j := Fin.ext (by omega)
        subst heq
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hioo] with t ht
        dsimp only [Φ]
        rw [triangular_fundamentalMatrix_diag sys hH1 ht₀ (le_of_lt ht₀τ) hy hu
          (Ioo_subset_Icc_self ht) ht₀_mem]
        simp [triangularCoeffLimit]
    | succ d ih =>
        intro i' hd hi'j
        have hij' : i'.1 < j.1 := by omega
        have hi'_succ : i'.1 + 1 < n := lt_of_le_of_lt hij' j.2
        let i1 : Fin n := ⟨i'.1 + 1, hi'_succ⟩
        have hih := ih i1 (by dsimp [i1]; omega) (by dsimp [i1]; omega)
        let E' : ℝ := triangularCoeffLimit a₀ i1 j
        let a₁ : ℝ := a₀ i1
        let C' : ℝ := B ^ d / (d.factorial : ℝ)
        have hC'0 : 0 ≤ C' := by positivity
        let epsR : ℝ → ℝ := fun r ↦ if r = t₀ then E' else Φ r t₀ i1 j / (r - t₀) ^ d
        let g₁ : ℝ → ℝ := fun t ↦ (t - t₀)⁻¹ * ∫ r in t₀..t, |sys.a i1 r (y r 0) (u r) - a₁|
        let g₂ : ℝ → ℝ := fun t ↦ (t - t₀)⁻¹ * ∫ r in t₀..t, |epsR r - E'|
        have hg₁_tend : Tendsto g₁ (𝓝[>] t₀) (𝓝 0) := hLeb i1 (by dsimp [i1]; omega)
        have hcont_Φ_all : ContinuousOn (fun r ↦ Φ r t₀ i1 j) (Icc t₀ τ) :=
          continuousOn_pi.mp (continuousOn_pi.mp
            (continuousOn_sysFundamentalMatrix sys.toNonlinearControlSystem hreg
              ht₀ (le_of_lt ht₀τ) hy hu ht₀_mem) i1) j
        have hg₂_meas : ∀ᶠ t in 𝓝[>] t₀,
            AEStronglyMeasurable (fun r ↦ |epsR r - E'|) (volume.restrict (Ioc t₀ t)) := by
          filter_upwards [hioo] with t ht
          have hsub : Ioc t₀ t ⊆ Icc t₀ τ :=
            Ioc_subset_Icc_self.trans (Icc_subset_Icc_right (le_of_lt ht.2))
          have hcont_quot : ContinuousOn (fun r ↦ |Φ r t₀ i1 j / (r - t₀) ^ d - E'|) (Ioc t₀ t) :=
            (((hcont_Φ_all.mono hsub).div
              ((continuous_id.sub continuous_const).pow d).continuousOn
              fun r hr ↦ pow_ne_zero d (ne_of_gt (sub_pos.mpr hr.1))).sub continuousOn_const).abs
          refine (hcont_quot.aestronglyMeasurable measurableSet_Ioc).congr ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          simp [epsR, ne_of_gt hr.1]
        have hg₂_tend : Tendsto g₂ (𝓝[>] t₀) (𝓝 0) := by
          refine tendsto_right_average_of_tendsto_nhdsGT (fun _ ↦ abs_nonneg _) ?_ hg₂_meas
          have hcongr : (fun r ↦ |epsR r - E'|) =ᶠ[𝓝[>] t₀]
              (fun r ↦ |Φ r t₀ i1 j / (r - t₀) ^ d - E'|) := by
            filter_upwards [self_mem_nhdsWithin] with r hr
            simp [epsR, ne_of_gt hr]
          rw [tendsto_congr' hcongr]
          simpa using tendsto_iff_norm_sub_tendsto_zero.mp hih
        have hsum_tend : Tendsto (fun t ↦ C' * g₁ t + |a₁| * g₂ t) (𝓝[>] t₀) (𝓝 0) := by
          simpa using (hg₁_tend.const_mul C').add (hg₂_tend.const_mul |a₁|)
        refine tendsto_iff_norm_sub_tendsto_zero.mpr
          (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hsum_tend)
        filter_upwards [hioo] with t ht
        have ht_mem : t ∈ Icc t₀ τ := Ioo_subset_Icc_self ht
        have hpos : 0 < t - t₀ := sub_pos.mpr ht.1
        have hpow_pos : 0 < (t - t₀) ^ (d + 1) := pow_pos hpos (d + 1)
        have hrec := triangular_fundamentalMatrix_eq_intervalIntegral_succ
          sys hH1 ht₀ (le_of_lt ht₀τ) hy hu ht_mem ht₀_mem hij'
        have hE_int : (∫ r in t₀..t, a₁ * E' * (r - t₀) ^ d) =
            triangularCoeffLimit a₀ i' j * (t - t₀) ^ (d + 1) := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral_sub_left_pow,
            triangularCoeffLimit_succ a₀ hij']
          have hd_eq : ((j.1 - i'.1 : ℕ) : ℝ) = ((d + 1 : ℕ) : ℝ) := by exact_mod_cast hd
          dsimp only [a₁, E', i1]
          rw [hd_eq]
          field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)]
        have hcont_Φ : ContinuousOn (fun r ↦ Φ r t₀ i1 j) (Icc t₀ t) := by
          have hcont_mat := (continuousOn_sysFundamentalMatrix sys.toNonlinearControlSystem hreg
            ht₀ (le_of_lt ht₀τ) hy hu ht₀_mem).mono (Icc_subset_Icc_right ht_mem.2)
          exact continuousOn_pi.mp (continuousOn_pi.mp hcont_mat i1) j
        have hmeas_a : AEStronglyMeasurable (fun r ↦ sys.a i1 r (y r 0) (u r))
            (volume.restrict (Icc t₀ t)) := by
          have hA_meas := (hreg.aestronglyMeasurable_A_comp ht₀ hy.1 hu.1).mono_measure
            (Measure.restrict_mono (Icc_subset_Icc_right ht_mem.2) le_rfl)
          have hcont_entry : Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i' i1 :=
            (continuous_pi_iff.mp ((continuous_pi_iff.mp continuous_id) i')) i1
          have hcomp : AEStronglyMeasurable
              (fun r ↦ sys.toNonlinearControlSystem.A r (y r) (u r) i' i1)
              (volume.restrict (Icc t₀ t)) :=
            hcont_entry.comp_aestronglyMeasurable hA_meas
          refine hcomp.congr (Eventually.of_forall fun r ↦ ?_)
          simp only [TriangularControlSystem.toNonlinearControlSystem_A_apply, i1, ↓reduceIte]
        have hint_a : IntervalIntegrable
            (fun r ↦ sys.a i1 r (y r 0) (u r) * Φ r t₀ i1 j) volume t₀ t := by
          refine (intervalIntegrable_iff_integrableOn_Icc_of_le (le_of_lt ht.1)).mpr ?_
          obtain ⟨CΦ, hCΦ⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_Φ
          refine (integrableOn_const (C := B * max CΦ 0) (hs := measure_Icc_lt_top.ne)).mono'
            (hmeas_a.mul (hcont_Φ.aestronglyMeasurable measurableSet_Icc)) ?_
          filter_upwards [ae_restrict_of_ae_restrict_of_subset
            (Icc_subset_Icc_right ht_mem.2) hB_ae,
            ae_restrict_mem measurableSet_Icc] with r hrB hr_mem
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hrB i1 (by dsimp [i1]; omega))
            ((hCΦ r hr_mem).trans (le_max_left CΦ 0)) (abs_nonneg _) (le_of_lt hB)
        have hint_E : IntervalIntegrable (fun r : ℝ ↦ a₁ * E' * (r - t₀) ^ d) volume t₀ t :=
          (continuous_const.mul ((continuous_id.sub continuous_const).pow d)).intervalIntegrable
            t₀ t
        have hdiff_eq : Φ t t₀ i' j / (t - t₀) ^ (d + 1) - triangularCoeffLimit a₀ i' j =
            ((t - t₀) ^ (d + 1))⁻¹ *
              ∫ r in t₀..t,
                (sys.a i1 r (y r 0) (u r) * Φ r t₀ i1 j - a₁ * E' * (r - t₀) ^ d) := by
          dsimp only [Φ]
          rw [hrec, intervalIntegral.integral_sub hint_a hint_E, hE_int]
          field_simp [ne_of_gt hpow_pos]
          ring
        rw [Real.norm_eq_abs, hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr hpow_pos)]
        have hi1_val : i1.1 = i'.1 + 1 := rfl
        have hi1_pos : 0 < i1.1 := by omega
        have hd_eq : j.1 - i1.1 = d := by omega
        have heps_le : ∀ r ∈ Icc t₀ t, |epsR r| ≤ C' := by
          intro r hr
          dsimp only [epsR]
          split_ifs with hrt₀
          · subst hrt₀
            refine le_of_tendsto hih.abs ?_
            filter_upwards [hioo] with s hs
            have hs_pos : 0 < s - r := sub_pos.mpr hs.1
            rw [abs_div, abs_of_pos (pow_pos hs_pos d)]
            have hfac := abs_triangular_fundamentalMatrix_le sys hH1 ht₀ (le_of_lt ht₀τ)
              hy hu (le_of_lt hB) hB_ae (Ioo_subset_Icc_self hs) ht₀_mem
              (i := i1) (j := j) (by omega)
            rw [hd_eq, abs_of_pos hs_pos, mul_pow] at hfac
            rw [div_le_iff₀ (pow_pos hs_pos d)]
            calc |Φ s r i1 j|
              _ ≤ B ^ d * (s - r) ^ d / (d.factorial : ℝ) := hfac
              _ = C' * (s - r) ^ d := by dsimp only [C']; ring
          · have hr_pos : 0 < r - t₀ := sub_pos.mpr (lt_of_le_of_ne hr.1 (Ne.symm hrt₀))
            rw [abs_div, abs_of_pos (pow_pos hr_pos d)]
            have hfac := abs_triangular_fundamentalMatrix_le sys hH1 ht₀ (le_of_lt ht₀τ)
              hy hu (le_of_lt hB) hB_ae ⟨hr.1, hr.2.trans ht_mem.2⟩ ht₀_mem
              (i := i1) (j := j) (by omega)
            rw [hd_eq, abs_of_pos hr_pos, mul_pow] at hfac
            rw [div_le_iff₀ (pow_pos hr_pos d)]
            calc |Φ r t₀ i1 j|
              _ ≤ B ^ d * (r - t₀) ^ d / (d.factorial : ℝ) := hfac
              _ = C' * (r - t₀) ^ d := by dsimp only [C']; ring
        have hint_abs1 : IntervalIntegrable
            (fun r ↦ |sys.a i1 r (y r 0) (u r) - a₁|) volume t₀ t := by
          refine (intervalIntegrable_iff_integrableOn_Icc_of_le (le_of_lt ht.1)).mpr ?_
          refine (integrableOn_const (C := B + |a₁|) (hs := measure_Icc_lt_top.ne)).mono'
            ((hmeas_a.sub aestronglyMeasurable_const).norm) ?_
          filter_upwards [ae_restrict_of_ae_restrict_of_subset
            (Icc_subset_Icc_right ht_mem.2) hB_ae] with r hrB
          rw [Real.norm_eq_abs, abs_abs]
          exact (abs_sub _ _).trans (add_le_add (hrB i1 hi1_pos) le_rfl)
        have hint_abs2 : IntervalIntegrable (fun r ↦ |epsR r - E'|) volume t₀ t := by
          refine (intervalIntegrable_iff_integrableOn_Icc_of_le (le_of_lt ht.1)).mpr ?_
          have hmeas_quot : AEStronglyMeasurable (fun r ↦ Φ r t₀ i1 j / (r - t₀) ^ d)
              (volume.restrict (Icc t₀ t)) := by
            have hcont_quot : ContinuousOn (fun r ↦ Φ r t₀ i1 j / (r - t₀) ^ d) (Ioc t₀ t) :=
              (hcont_Φ.mono Ioc_subset_Icc_self).div
                ((continuous_id.sub continuous_const).pow d).continuousOn
                fun r hr ↦ pow_ne_zero d (ne_of_gt (sub_pos.mpr hr.1))
            rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
            exact hcont_quot.aestronglyMeasurable measurableSet_Ioc
          have hmeas_eps : AEStronglyMeasurable epsR (volume.restrict (Icc t₀ t)) := by
            refine hmeas_quot.congr ?_
            have hne : ∀ᵐ r : ℝ, r ≠ t₀ := by simp [ae_iff, measure_singleton]
            filter_upwards [ae_restrict_of_ae hne] with r hrt₀
            dsimp only [epsR]
            simp [hrt₀]
          refine (integrableOn_const (C := C' + |E'|) (hs := measure_Icc_lt_top.ne)).mono'
            ((hmeas_eps.sub aestronglyMeasurable_const).norm) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
          rw [Real.norm_eq_abs, abs_abs]
          exact (abs_sub _ _).trans (add_le_add (heps_le r hr) le_rfl)
        let boundFn : ℝ → ℝ := fun r ↦
          C' * (t - t₀) ^ d * |sys.a i1 r (y r 0) (u r) - a₁| +
          |a₁| * (t - t₀) ^ d * |epsR r - E'|
        have hint_le : |∫ r in t₀..t,
            (sys.a i1 r (y r 0) (u r) * Φ r t₀ i1 j - a₁ * E' * (r - t₀) ^ d)| ≤
            ∫ r in t₀..t, boundFn r := by
          rw [← Real.norm_eq_abs]
          refine intervalIntegral.norm_integral_le_of_norm_le (le_of_lt ht.1) ?_
            ((hint_abs1.const_mul _).add (hint_abs2.const_mul _))
          filter_upwards with r hr
          have hr_gt : t₀ < r := hr.1
          have hr_pos : 0 < r - t₀ := sub_pos.mpr hr_gt
          have hr_le_t : (r - t₀) ^ d ≤ (t - t₀) ^ d :=
            pow_le_pow_left₀ (le_of_lt hr_pos) (sub_le_sub_right hr.2 t₀) d
          have hΦ_le : |Φ r t₀ i1 j| ≤ C' * (t - t₀) ^ d := by
            have hfac := abs_triangular_fundamentalMatrix_le sys hH1 ht₀ (le_of_lt ht₀τ)
              hy hu (le_of_lt hB) hB_ae ⟨le_of_lt hr_gt, hr.2.trans ht_mem.2⟩ ht₀_mem
              (i := i1) (j := j) (by omega)
            rw [hd_eq, abs_of_pos hr_pos, mul_pow] at hfac
            calc |Φ r t₀ i1 j|
              _ ≤ B ^ d * (r - t₀) ^ d / (d.factorial : ℝ) := hfac
              _ = C' * (r - t₀) ^ d := by dsimp only [C']; ring
              _ ≤ C' * (t - t₀) ^ d := mul_le_mul_of_nonneg_left hr_le_t hC'0
          have hΦ_eq_eps : Φ r t₀ i1 j = epsR r * (r - t₀) ^ d := by
            simp [epsR, ne_of_gt hr_gt, div_mul_cancel₀ _ (pow_ne_zero d (ne_of_gt hr_pos))]
          have hsplit : sys.a i1 r (y r 0) (u r) * Φ r t₀ i1 j - a₁ * E' * (r - t₀) ^ d =
              (sys.a i1 r (y r 0) (u r) - a₁) * Φ r t₀ i1 j +
              a₁ * (epsR r - E') * (r - t₀) ^ d := by
            rw [hΦ_eq_eps]; ring
          rw [Real.norm_eq_abs, hsplit]
          calc |(sys.a i1 r (y r 0) (u r) - a₁) * Φ r t₀ i1 j +
                a₁ * (epsR r - E') * (r - t₀) ^ d|
            _ ≤ |(sys.a i1 r (y r 0) (u r) - a₁) * Φ r t₀ i1 j| +
                |a₁ * (epsR r - E') * (r - t₀) ^ d| := abs_add_le _ _
            _ = |sys.a i1 r (y r 0) (u r) - a₁| * |Φ r t₀ i1 j| +
                |a₁| * |epsR r - E'| * (r - t₀) ^ d := by
                rw [abs_mul, abs_mul, abs_mul, abs_of_pos (pow_pos hr_pos d)]
            _ ≤ |sys.a i1 r (y r 0) (u r) - a₁| * (C' * (t - t₀) ^ d) +
                |a₁| * |epsR r - E'| * (t - t₀) ^ d :=
                add_le_add (mul_le_mul_of_nonneg_left hΦ_le (abs_nonneg _))
                  (mul_le_mul_of_nonneg_left hr_le_t (by positivity))
            _ = boundFn r := by dsimp only [boundFn]; ring
        have hint_boundFn : (∫ r in t₀..t, boundFn r) =
            (t - t₀) ^ (d + 1) * (C' * g₁ t + |a₁| * g₂ t) := by
          rw [intervalIntegral.integral_add (hint_abs1.const_mul _) (hint_abs2.const_mul _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
          dsimp only [g₁, g₂]
          rw [pow_succ']
          field_simp [ne_of_gt hpos]
        calc ((t - t₀) ^ (d + 1))⁻¹ *
              |∫ r in t₀..t,
                (sys.a i1 r (y r 0) (u r) * Φ r t₀ i1 j - a₁ * E' * (r - t₀) ^ d)|
          _ ≤ ((t - t₀) ^ (d + 1))⁻¹ * ∫ r in t₀..t, boundFn r :=
              mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (le_of_lt hpow_pos))
          _ = C' * g₁ t + |a₁| * g₂ t := by
              rw [hint_boundFn, inv_mul_cancel_left₀ (ne_of_gt hpow_pos)]
  exact hind (j.1 - i.1) i rfl hij

/-- **Row-0 Taylor expansion of `Φ(t, t₀)` (equations (3.5)–(3.7)):**
For `0 < n` and each `j : Fin n`, writing `Φ(t, t₀) 0 j = ε₁ j t * (t - t₀) ^ j.1` for
`t > t₀`, we have `ε₁ j t → E₁ j` as `t → t₀⁺` with
`E₁ j = (∏ r ∈ Finset.Ioc 0 j.1, a₀ ⟨r, _⟩) / j.1! ≠ 0`. -/
theorem triangular_fundamentalMatrix_row0_asymptotic {n m : ℕ} (hn : 0 < n)
    (sys : TriangularControlSystem n m) (hH1 : HasTriangularRegularityH1 sys)
    {t₀ τ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀τ : t₀ < τ)
    {y : ℝ → EuclideanSpace ℝ (Fin 1)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : IsBoundedMeasurableOn y t₀ τ) (hu : IsBoundedMeasurableOn u t₀ τ)
    {a₀ : Fin n → ℝ} (ha₀ : ∀ r : Fin n, 0 < r.1 → a₀ r ≠ 0)
    (hLeb : ∀ r : Fin n, 0 < r.1 →
      IsRightLebesguePointAt (fun s ↦ sys.a r s (y s 0) (u s)) t₀ (a₀ r))
    (j : Fin n) :
    let i₀ : Fin n := ⟨0, hn⟩
    let ε₁ : ℝ → ℝ := fun t ↦
      sysFundamentalMatrix sys.toNonlinearControlSystem hH1.isCaratheodoryRegular
        ht₀ (le_of_lt ht₀τ) hy hu t t₀ i₀ j / (t - t₀) ^ j.1
    let E₁ : ℝ := triangularCoeffLimit a₀ i₀ j
    (∀ t : ℝ, t₀ < t →
      sysFundamentalMatrix sys.toNonlinearControlSystem hH1.isCaratheodoryRegular
        ht₀ (le_of_lt ht₀τ) hy hu t t₀ i₀ j = ε₁ t * (t - t₀) ^ j.1) ∧
    Tendsto ε₁ (𝓝[>] t₀) (𝓝 E₁) ∧
    E₁ ≠ 0 := by
  dsimp only
  let i₀ : Fin n := ⟨0, hn⟩
  refine ⟨fun t ht ↦ ?_, ?_, triangularCoeffLimit_ne_zero ha₀ (Nat.zero_le j.1)⟩
  · exact (div_mul_cancel₀ _ (pow_ne_zero j.1 (ne_of_gt (sub_pos.mpr ht)))).symm
  · simpa [i₀] using triangular_fundamentalMatrix_tendsto_asymptotic sys hH1 ht₀ ht₀τ
      hy hu hLeb (i := i₀) (j := j) (Nat.zero_le j.1)

end TriangularFundamentalMatrix

end Papers.arxiv_1803_08386
