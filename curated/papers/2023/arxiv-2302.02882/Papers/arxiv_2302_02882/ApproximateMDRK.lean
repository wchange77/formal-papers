module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Chouchoulis, Jochen Schütz,
   "Jacobian-free implicit MDRK methods for stiff systems of ODEs", arXiv:2302.02882 (v1),
   https://arxiv.org/abs/2302.02882v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2302_02882.ApproximateTaylor
public import Papers.arxiv_2302_02882.ButcherTableaux

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Approximate Multiderivative Runge–Kutta Methods, Consistency Order, and Newton Solver

This module formalizes Section 2.2–2.4 of Chouchoulis and Schütz (`arXiv:2302.02882v1`), building
on `ApproximateTaylor.lean` and `ButcherTableaux.lean`:

1. **AMDRK schemes, solvability, Theorem 2 consistency, and sharpness** (`approxJets`,
   `amdrkStageMap`, `amdrkStageOut`, `IsAMDRKStageSolution`,
   `existsUnique_isAMDRKStageSolution_closedBall`, `HasAMDRKConsistencyOrderOn`,
   `amdrk_stageOut_sub_exact_isBigO`, `amdrk_hasConsistencyOrderOn_min`,
   `amdrk_optimal_halfWidth_min_eq`, `amdrk_hasConsistencyOrderOn_optimal`,
   `not_amdrk_hasConsistencyOrderOn_explicitTaylor2_zero`,
   `not_amdrk_hasConsistencyOrderOn_explicitTaylor4_one`).
2. **Concrete Theorem 2 scheme instantiations** (`amdrk_explicitTaylor_hasConsistencyOrderOn`,
   `amdrk_implicitTaylor_hasConsistencyOrderOn`, `amdrk_hbI2DRK4s2_hasConsistencyOrderOn`,
   `amdrk_hbI2DRK6s3_hasConsistencyOrderOn`, `amdrk_hbI2DRK8s4_hasConsistencyOrderOn`,
   `amdrk_hbI3DRK6s2_hasConsistencyOrderOn`, `amdrk_hbI3DRK9s3_hasConsistencyOrderOn`,
   `amdrk_hbI4DRK8s2_hasConsistencyOrderOn`, `amdrk_sspI2DRK3s2_hasConsistencyOrderOn`, and
   `*_optimal` corollaries at Remark 2 half-width $p = \lfloor q/2 \rfloor$).
3. **FSMDRK vs. DIMDRK decoupling and nonlinear Newton solver** (`fsmdrkResidual`,
   `dimdrkStageResidual`, `fsmdrkResidual_eq_zero_iff_dimdrk`, `satisfiesNewtonCriteria`,
   `satisfiesNewtonCriteria_euclideanSpace_iff`, `IsNewtonStep`, `newtonStep`,
   `newtonStep_quadratic_convergence`).

## Source correspondence

* `arXiv:2302.02882v1`, `sec_mdrk.tex` (, ,
  Remark 2, , ,
  , ): Sections 1–3 declarations.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_02882

open Asymptotics Filter Finset NumericalAnalysis Set
open scoped ContDiff Nat Topology

/-! ### 1. AMDRK Schemes, Local Solvability, Theorem 2 Consistency, and Sharpness -/

section AMDRKSchemeAndConsistency

private lemma sum_Icc_one_eq_sum_fin {α : Type*} [AddCommMonoid α] (m : ℕ) (f : ℕ → α) :
    ∑ i ∈ Finset.Icc 1 m, f i = ∑ i : Fin m, f (i.1 + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun n ↦ f (n + 1))]
  refine Finset.sum_bij (fun i _ ↦ i - 1)
    (fun i hi ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega))
    (fun a ha b hb hab ↦ by rw [Finset.mem_Icc] at ha hb; omega)
    (fun n hn ↦ ⟨n + 1, Finset.mem_Icc.mpr ⟨by omega,
      by rw [Finset.mem_range] at hn; omega⟩, Nat.add_sub_cancel n 1⟩)
    fun i hi ↦ by rw [Finset.mem_Icc] at hi; rw [Nat.sub_add_cancel hi.1]

private lemma abs_centeredNodes_le_add_one (p : ℕ) (j : Fin (2 * p + 1)) :
    |centeredNodes p j| ≤ (p : ℝ) + 1 := by
  rw [centeredNodes_apply, abs_le]
  have hj : (j : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp j.2
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j.1]

private lemma finset_fold_min_pos {ι : Type*} (s : Finset ι) {a : ℝ} {f : ι → ℝ}
    (ha : 0 < a) (hf : ∀ i ∈ s, 0 < f i) : 0 < s.fold min a f := by
  induction s using Finset.cons_induction with
  | empty => simpa using ha
  | cons x t _ ih =>
    rw [Finset.fold_cons]
    exact lt_min (hf x (Finset.mem_cons_self x t)) (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma finset_fold_min_le_init {ι : Type*} (s : Finset ι) (a : ℝ) (f : ι → ℝ) :
    s.fold min a f ≤ a := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons _ _ _ ih => rw [Finset.fold_cons]; exact (min_le_right _ _).trans ih

private lemma finset_fold_min_le_mem {ι : Type*} (s : Finset ι) (a : ℝ) (f : ι → ℝ)
    {i : ι} (hi : i ∈ s) : s.fold min a f ≤ f i := by
  induction s using Finset.cons_induction with
  | empty => simp at hi
  | cons x _ _ ih =>
    rw [Finset.fold_cons]
    rcases Finset.mem_cons.mp hi with rfl | hit
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hit)

private lemma inf'_pos_fin {n : ℕ} (f : Fin (n + 1) → ℝ) (hf : ∀ i, 0 < f i) :
    0 < Finset.univ.inf' Finset.univ_nonempty f := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f; rw [hi]; exact hf i

section AMDRKDefs

variable {r s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Family of approximate Taylor jets `k ↦ approxTimeDeriv p Φ Δt (k + 1)` on `Fin r`. -/
noncomputable def approxJets (p : ℕ) (Φ : E → E) (Δt : ℝ) (r : ℕ) : Fin r → E → E :=
  fun k ↦ approxTimeDeriv p Φ Δt (k.1 + 1)

theorem approxJets_def (p : ℕ) (Φ : E → E) (Δt : ℝ) (r : ℕ) :
    approxJets p Φ Δt r = fun k ↦ approxTimeDeriv p Φ Δt (k.1 + 1) := rfl

@[simp, grind =] theorem approxJets_apply (p : ℕ) (Φ : E → E) (Δt : ℝ) {r : ℕ} (k : Fin r) (y : E) :
    approxJets p Φ Δt r k y = approxTimeDeriv p Φ Δt (k.1 + 1) y := rfl

/-- Approximate MDRK stage fixed-point map `T.stageMap (approxJets p Φ Δt r) Δt y₀`. -/
noncomputable def amdrkStageMap (p : ℕ) (T : ExtendedButcherTableau r s) (Φ : E → E) (Δt : ℝ)
    (y₀ : E) (Y : Fin s → E) : Fin s → E := T.stageMap (approxJets p Φ Δt r) Δt y₀ Y

theorem amdrkStageMap_def (p : ℕ) (T : ExtendedButcherTableau r s) (Φ : E → E) (Δt : ℝ) (y₀ : E)
    (Y : Fin s → E) : amdrkStageMap p T Φ Δt y₀ Y = T.stageMap (approxJets p Φ Δt r) Δt y₀ Y := rfl

@[simp, grind =] theorem amdrkStageMap_apply (p : ℕ) (T : ExtendedButcherTableau r s) (Φ : E → E)
    (Δt : ℝ) (y₀ : E) (Y : Fin s → E) (l : Fin s) :
    amdrkStageMap p T Φ Δt y₀ Y l = y₀ + ∑ k : Fin r, Δt ^ (k.1 + 1) •
      ∑ ν : Fin s, T.matrix k l ν • approxTimeDeriv p Φ Δt (k.1 + 1) (Y ν) := rfl

/-- Approximate MDRK update readout map `T.stageOut (approxJets p Φ Δt r) Δt y₀`. -/
noncomputable def amdrkStageOut (p : ℕ) (T : ExtendedButcherTableau r s) (Φ : E → E) (Δt : ℝ)
    (y₀ : E) (Y : Fin s → E) : E := T.stageOut (approxJets p Φ Δt r) Δt y₀ Y

theorem amdrkStageOut_def (p : ℕ) (T : ExtendedButcherTableau r s) (Φ : E → E) (Δt : ℝ) (y₀ : E)
    (Y : Fin s → E) : amdrkStageOut p T Φ Δt y₀ Y = T.stageOut (approxJets p Φ Δt r) Δt y₀ Y := rfl

@[simp, grind =] theorem amdrkStageOut_apply (p : ℕ) (T : ExtendedButcherTableau r s) (Φ : E → E)
    (Δt : ℝ) (y₀ : E) (Y : Fin s → E) :
    amdrkStageOut p T Φ Δt y₀ Y = y₀ + ∑ k : Fin r, Δt ^ (k.1 + 1) •
      ∑ l : Fin s, T.weights k l • approxTimeDeriv p Φ Δt (k.1 + 1) (Y l) := rfl

/-- Stage-solution predicate for the AMDRK scheme. -/
def IsAMDRKStageSolution (p : ℕ) (T : ExtendedButcherTableau r s) (Φ : E → E) (Δt : ℝ)
    (y₀ : E) (Y : Fin s → E) : Prop := T.IsStageSolution (approxJets p Φ Δt r) Δt y₀ Y

theorem isAMDRKStageSolution_def (p : ℕ) (T : ExtendedButcherTableau r s) (Φ : E → E) (Δt : ℝ)
    (y₀ : E) (Y : Fin s → E) :
    IsAMDRKStageSolution p T Φ Δt y₀ Y = T.IsStageSolution (approxJets p Φ Δt r) Δt y₀ Y := rfl

@[simp, grind =] theorem isAMDRKStageSolution_iff {p : ℕ} {T : ExtendedButcherTableau r s}
    {Φ : E → E} {Δt : ℝ} {y₀ : E} {Y : Fin s → E} :
    IsAMDRKStageSolution p T Φ Δt y₀ Y ↔ amdrkStageMap p T Φ Δt y₀ Y = Y := Iff.rfl

/-- At `Δt = 0`, `amdrkStageMap` collapses to the constant stage tuple `y₀`. -/
@[simp] theorem amdrkStageMap_zero_step (p : ℕ) (T : ExtendedButcherTableau r s) (Φ : E → E)
    (y₀ : E) (Y : Fin s → E) : amdrkStageMap p T Φ 0 y₀ Y = fun _ ↦ y₀ :=
  T.stageMap_zero_step (approxJets p Φ 0 r) y₀ Y

/-- At `Δt = 0`, `amdrkStageOut` returns `y₀`. -/
theorem amdrkStageOut_zero_step (p : ℕ) (T : ExtendedButcherTableau r s) (Φ : E → E)
    (y₀ : E) (Y : Fin s → E) : amdrkStageOut p T Φ 0 y₀ Y = y₀ :=
  T.stageOut_zero_step (approxJets p Φ 0 r) y₀ Y

/-- Denominator-free stage-map identity: for `Δt ≠ 0`, `amdrkStageMap` depends smoothly on `Δt`
through `scaledApproxTimeDeriv`. -/
theorem amdrkStageMap_eq_scaled (p : ℕ) (T : ExtendedButcherTableau r s) (Φ : E → E) {Δt : ℝ}
    (hΔt : Δt ≠ 0) (y₀ : E) (Y : Fin s → E) (l : Fin s) :
    amdrkStageMap p T Φ Δt y₀ Y l = y₀ + Δt • ∑ k : Fin r, ∑ ν : Fin s,
      T.matrix k l ν • scaledApproxTimeDeriv p Φ Δt (k.1 + 1) (Y ν) := by
  rw [amdrkStageMap_apply, Finset.smul_sum]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.smul_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun ν _ ↦ by
    rw [smul_comm (Δt ^ (k.1 + 1)), smul_comm Δt,
      smul_pow_approxTimeDeriv_eq_smul_scaled p Φ hΔt (Nat.succ_pos k.1) (Y ν)]

/-- Denominator-free readout identity: for `Δt ≠ 0`, `amdrkStageOut` factors out a single `Δt`
times the weighted sum of `scaledApproxTimeDeriv`. -/
theorem amdrkStageOut_eq_scaled (p : ℕ) (T : ExtendedButcherTableau r s) (Φ : E → E) {Δt : ℝ}
    (hΔt : Δt ≠ 0) (y₀ : E) (Y : Fin s → E) :
    amdrkStageOut p T Φ Δt y₀ Y = y₀ + Δt • ∑ k : Fin r, ∑ l : Fin s,
      T.weights k l • scaledApproxTimeDeriv p Φ Δt (k.1 + 1) (Y l) := by
  rw [amdrkStageOut_apply, Finset.smul_sum]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.smul_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [smul_comm (Δt ^ (k.1 + 1)), smul_comm Δt,
      smul_pow_approxTimeDeriv_eq_smul_scaled p Φ hΔt (Nat.succ_pos k.1) (Y l)]

end AMDRKDefs

section AMDRKSolvabilityAndConsistency

variable {r s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma exists_closedBall_c1_bounds {Φ : E → E} (hΦ : ContDiff ℝ 1 Φ) (y₀ : E) :
    ∃ R > 0, ∃ M ≥ 0, ∃ L ≥ 0,
      (∀ u ∈ Metric.closedBall y₀ R, ‖Φ u‖ ≤ M) ∧
      (∀ u ∈ Metric.closedBall y₀ R, ∀ v ∈ Metric.closedBall y₀ R,
        ‖Φ u - Φ v‖ ≤ L * ‖u - v‖) := by
  obtain ⟨R, hR, hbd⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (((hΦ.continuous_fderiv one_ne_zero).norm.continuousAt (x := y₀)).eventually
      (ge_mem_nhds (lt_add_one ‖fderiv ℝ Φ y₀‖)))
  let L : ℝ := ‖fderiv ℝ Φ y₀‖ + 1
  have hLip : ∀ u ∈ Metric.closedBall y₀ R, ∀ v ∈ Metric.closedBall y₀ R,
      ‖Φ u - Φ v‖ ≤ L * ‖u - v‖ := fun u hu v hv ↦
    (convex_closedBall y₀ R).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ ↦ hΦ.differentiable one_ne_zero w) (fun w hw ↦ hbd hw) hv hu
  refine ⟨R, hR, ‖Φ y₀‖ + L * R, by positivity, L, by positivity, fun u hu ↦ ?_, hLip⟩
  have huR : ‖u - y₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
  have htri : ‖Φ u‖ ≤ ‖Φ u - Φ y₀‖ + ‖Φ y₀‖ := by simpa using norm_add_le (Φ u - Φ y₀) (Φ y₀)
  have h1 := hLip u hu y₀ (Metric.mem_closedBall_self hR.le)
  have h2 : L * ‖u - y₀‖ ≤ L * R := mul_le_mul_of_nonneg_left huR (by positivity)
  linarith

private lemma scaledApproxTimeDeriv_closedBall_bounds (p : ℕ) {Φ : E → E}
    (hΦ : ContDiff ℝ 1 Φ) (y₀ : E) (k : ℕ) :
    ∃ R > 0, ∃ h₀ > 0, ∃ M ≥ 0, ∃ L ≥ 0,
      ∀ Δt : ℝ, |Δt| ≤ h₀ →
        (∀ u ∈ Metric.closedBall y₀ R, ‖scaledApproxTimeDeriv p Φ Δt k u‖ ≤ M) ∧
        (∀ u ∈ Metric.closedBall y₀ R, ∀ v ∈ Metric.closedBall y₀ R,
          ‖scaledApproxTimeDeriv p Φ Δt k u - scaledApproxTimeDeriv p Φ Δt k v‖ ≤
            L * ‖u - v‖) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 =>
      refine ⟨1, zero_lt_one, 1, zero_lt_one, ‖y₀‖ + 1, by positivity, 1, zero_le_one,
        fun _ _ ↦ ⟨fun u hu ↦ ?_, fun u _ v _ ↦ by simp⟩⟩
      rw [scaledApproxTimeDeriv_zero]
      have hu1 : ‖u - y₀‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
      have htri : ‖u‖ ≤ ‖u - y₀‖ + ‖y₀‖ := by simpa using norm_add_le (u - y₀) y₀
      linarith
    | 1 =>
      obtain ⟨R, hR, M, hM, L, hL, hBd, hLip⟩ := exists_closedBall_c1_bounds hΦ y₀
      exact ⟨R, hR, 1, zero_lt_one, M, hM, L, hL, fun _ _ ↦
        ⟨fun u hu ↦ by simpa [scaledApproxTimeDeriv_one] using hBd u hu,
         fun u hu v hv ↦ by simpa [scaledApproxTimeDeriv_one] using hLip u hu v hv⟩⟩
    | m + 2 =>
      obtain ⟨R_Φ, hR_Φ, M_Φ, hM_Φ, L_Φ, hL_Φ, hBd_Φ, hLip_Φ⟩ := exists_closedBall_c1_bounds hΦ y₀
      choose R_i hR_i h_i hh_i M_i hM_i L_i hL_i hbd_i using
        (fun i : Fin (m + 1) ↦ ih (i.1 + 1) (by omega))
      let R : ℝ := min (R_Φ / 2) (Finset.univ.inf' Finset.univ_nonempty R_i)
      have hR_pos : 0 < R := lt_min (half_pos hR_Φ) (inf'_pos_fin R_i hR_i)
      let P_rad : ℝ := (p : ℝ) + 1
      let S_M : ℝ := (∑ i : Fin (m + 1), P_rad ^ (i.1 + 1) * M_i i) + 1
      let S_L : ℝ := ∑ i : Fin (m + 1), P_rad ^ (i.1 + 1) * L_i i
      have hS_M_pos : 0 < S_M := add_pos_of_nonneg_of_pos
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (pow_nonneg (by positivity) _) (hM_i i))
        zero_lt_one
      have hS_L_nn : 0 ≤ S_L := Finset.sum_nonneg fun i _ ↦
        mul_nonneg (pow_nonneg (by positivity) _) (hL_i i)
      let h₀ : ℝ := min (Finset.univ.inf' Finset.univ_nonempty h_i) (min 1 (R_Φ / (2 * S_M)))
      have hh₀_pos : 0 < h₀ := lt_min (inf'_pos_fin h_i hh_i)
        (lt_min zero_lt_one (div_pos hR_Φ (by positivity)))
      let W : ℝ := ∑ j : Fin (2 * p + 1), |centeredDiffWeight p (m + 1) j|
      have hW_nn : 0 ≤ W := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      refine ⟨R, hR_pos, h₀, hh₀_pos, W * M_Φ, by positivity, W * (L_Φ * (1 + S_L)),
        by positivity, fun Δt hΔt ↦ ?_⟩
      have hΔt_1 : |Δt| ≤ 1 := hΔt.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hΔt_R : |Δt| * S_M ≤ R_Φ / 2 := by
        have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * S_M)).mp
          (hΔt.trans ((min_le_right _ _).trans (min_le_right _ _)))
        linarith
      have hΔt_i : ∀ i : Fin (m + 1), |Δt| ≤ h_i i := fun i ↦
        hΔt.trans ((min_le_left _ _).trans (Finset.inf'_le h_i (Finset.mem_univ i)))
      have hu_i : ∀ {u}, u ∈ Metric.closedBall y₀ R → ∀ i : Fin (m + 1),
          u ∈ Metric.closedBall y₀ (R_i i) := fun hu i ↦
        Metric.closedBall_subset_closedBall
          ((min_le_right _ _).trans (Finset.inf'_le R_i (Finset.mem_univ i))) hu
      have hdiv_node : ∀ (j : Fin (2 * p + 1)) (i : Fin (m + 1)),
          |centeredNodes p j| ^ (i.1 + 1) / ((i.1 + 1).factorial : ℝ) ≤ P_rad ^ (i.1 + 1) :=
        fun j i ↦ (div_le_self (pow_nonneg (abs_nonneg _) _)
          (by exact_mod_cast Nat.factorial_pos (i.1 + 1))).trans
            (pow_le_pow_left₀ (abs_nonneg _) (abs_centeredNodes_le_add_one p j) _)
      have harg_mem : ∀ u ∈ Metric.closedBall y₀ R, ∀ j : Fin (2 * p + 1),
          u + Δt • (∑ i ∈ Finset.Icc 1 (m + 1),
            ((centeredNodes p j ^ i / (i.factorial : ℝ)) •
              scaledApproxTimeDeriv p Φ Δt i u)) ∈ Metric.closedBall y₀ R_Φ := fun u hu j ↦ by
        have hu_RΦ : ‖u - y₀‖ ≤ R_Φ / 2 := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using
            Metric.closedBall_subset_closedBall (min_le_left _ _) hu
        set Svec : E := ∑ i ∈ Finset.Icc 1 (m + 1),
          (centeredNodes p j ^ i / (i.factorial : ℝ)) • scaledApproxTimeDeriv p Φ Δt i u
        have hSvec : ‖Svec‖ ≤ S_M := by
          refine (norm_sum_le _ _).trans ?_; rw [sum_Icc_one_eq_sum_fin]
          refine (Finset.sum_le_sum fun i _ ↦ ?_).trans (le_add_of_nonneg_right zero_le_one)
          rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
          exact mul_le_mul (hdiv_node j i) ((hbd_i i Δt (hΔt_i i)).1 u (hu_i hu i))
            (norm_nonneg _) (by positivity)
        rw [Metric.mem_closedBall, dist_eq_norm]
        have htri : ‖u + Δt • Svec - y₀‖ ≤ ‖u - y₀‖ + |Δt| * ‖Svec‖ := by
          rw [show u + Δt • Svec - y₀ = (u - y₀) + Δt • Svec by abel]
          exact (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs])
        have hmul : |Δt| * ‖Svec‖ ≤ R_Φ / 2 :=
          (mul_le_mul_of_nonneg_left hSvec (abs_nonneg Δt)).trans hΔt_R
        linarith
      refine ⟨fun u hu ↦ ?_, fun u hu v hv ↦ ?_⟩
      · rw [scaledApproxTimeDeriv_add_two]; refine (norm_sum_le _ _).trans ?_
        calc
          (∑ j : Fin (2 * p + 1), _) ≤
              ∑ j : Fin (2 * p + 1), |centeredDiffWeight p (m + 1) j| * M_Φ :=
            Finset.sum_le_sum fun j _ ↦ by
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left (hBd_Φ _ (harg_mem u hu j)) (abs_nonneg _)
          _ = W * M_Φ := by rw [← Finset.sum_mul]
      · rw [scaledApproxTimeDeriv_add_two, scaledApproxTimeDeriv_add_two, ← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans ?_
        calc
          (∑ j : Fin (2 * p + 1), _) ≤ ∑ j : Fin (2 * p + 1),
              |centeredDiffWeight p (m + 1) j| * (L_Φ * (1 + S_L) * ‖u - v‖) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [← smul_sub, norm_smul, Real.norm_eq_abs]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            refine (hLip_Φ _ (harg_mem u hu j) _ (harg_mem v hv j)).trans ?_
            rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ hL_Φ
            have hdiff_eq : (u + Δt • ∑ i ∈ Finset.Icc 1 (m + 1),
                  (centeredNodes p j ^ i / (i.factorial : ℝ)) • scaledApproxTimeDeriv p Φ Δt i u) -
                (v + Δt • ∑ i ∈ Finset.Icc 1 (m + 1),
                  (centeredNodes p j ^ i / (i.factorial : ℝ)) • scaledApproxTimeDeriv p Φ Δt i v) =
                (u - v) + Δt • ∑ i ∈ Finset.Icc 1 (m + 1),
                  (centeredNodes p j ^ i / (i.factorial : ℝ)) •
                    (scaledApproxTimeDeriv p Φ Δt i u - scaledApproxTimeDeriv p Φ Δt i v) := by
              rw [add_sub_add_comm, ← smul_sub, ← Finset.sum_sub_distrib]
              congr 2; exact Finset.sum_congr rfl fun _ _ ↦ (smul_sub _ _ _).symm
            rw [hdiff_eq]; refine (norm_add_le _ _).trans ?_; rw [norm_smul, Real.norm_eq_abs]
            have hsum_lip : ‖∑ i ∈ Finset.Icc 1 (m + 1),
                (centeredNodes p j ^ i / (i.factorial : ℝ)) •
                  (scaledApproxTimeDeriv p Φ Δt i u - scaledApproxTimeDeriv p Φ Δt i v)‖ ≤
                S_L * ‖u - v‖ := by
              refine (norm_sum_le _ _).trans ?_; rw [sum_Icc_one_eq_sum_fin]
              calc
                (∑ i : Fin (m + 1), _) ≤
                    ∑ i : Fin (m + 1), P_rad ^ (i.1 + 1) * L_i i * ‖u - v‖ :=
                  Finset.sum_le_sum fun i _ ↦ by
                    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast, mul_assoc]
                    exact mul_le_mul (hdiv_node j i)
                      ((hbd_i i Δt (hΔt_i i)).2 u (hu_i hu i) v (hu_i hv i))
                      (norm_nonneg _) (by positivity)
                _ = S_L * ‖u - v‖ := by rw [← Finset.sum_mul]
            have hΔt_lip : |Δt| * _ ≤ S_L * ‖u - v‖ :=
              (mul_le_mul hΔt_1 hsum_lip (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
            linarith
          _ = W * (L_Φ * (1 + S_L)) * ‖u - v‖ := by rw [← Finset.sum_mul]; ring

private lemma existsUnique_isAMDRKStageSolution_closedBall_le [CompleteSpace E] (p : ℕ)
    (T : ExtendedButcherTableau r s) {Φ : E → E} (hΦ : ContDiff ℝ 1 Φ) (y₀ : E)
    {R_cap : ℝ} (hR_cap : 0 < R_cap) :
    ∃ R > 0, R ≤ R_cap ∧ ∃ h₀ > 0, ∀ Δt : ℝ, |Δt| ≤ h₀ →
      ∃! Y : Fin s → E, (∀ l : Fin s, Y l ∈ Metric.closedBall y₀ R) ∧
        IsAMDRKStageSolution p T Φ Δt y₀ Y := by
  cases r with
  | zero =>
    refine ⟨R_cap, hR_cap, le_rfl, 1, zero_lt_one, fun Δt _ ↦
      ⟨fun _ ↦ y₀, ⟨fun _ ↦ Metric.mem_closedBall_self hR_cap.le, by ext l; simp⟩,
        fun Y ⟨_, hY⟩ ↦ by ext l; rw [← congrFun hY l]; simp⟩⟩
  | succ r' =>
    choose R_k hR_k h_k hh_k M_k hM_k L_k hL_k hbd_k using
      (fun k : Fin (r' + 1) ↦ scaledApproxTimeDeriv_closedBall_bounds p hΦ y₀ (k.1 + 1))
    let R : ℝ := min R_cap (Finset.univ.inf' Finset.univ_nonempty R_k)
    have hR_pos : 0 < R := lt_min hR_cap (inf'_pos_fin R_k hR_k)
    let M : ℝ := ∑ k : Fin (r' + 1), M_k k
    let L : ℝ := ∑ k : Fin (r' + 1), L_k k
    have hM_nn : 0 ≤ M := Finset.sum_nonneg fun k _ ↦ hM_k k
    have hL_nn : 0 ≤ L := Finset.sum_nonneg fun k _ ↦ hL_k k
    have hdenM : 0 < T.totalMatrixNorm * M + 1 :=
      add_pos_of_nonneg_of_pos (mul_nonneg T.totalMatrixNorm_nonneg hM_nn) zero_lt_one
    have hdenL : 0 < T.totalMatrixNorm * L + 1 :=
      add_pos_of_nonneg_of_pos (mul_nonneg T.totalMatrixNorm_nonneg hL_nn) zero_lt_one
    let h₀ : ℝ := min (Finset.univ.inf' Finset.univ_nonempty h_k)
      (min (R / (T.totalMatrixNorm * M + 1)) ((1 / 2) / (T.totalMatrixNorm * L + 1)))
    have hh₀_pos : 0 < h₀ := lt_min (inf'_pos_fin h_k hh_k)
      (lt_min (div_pos hR_pos hdenM) (div_pos (by norm_num) hdenL))
    refine ⟨R, hR_pos, min_le_left _ _, h₀, hh₀_pos, fun Δt hΔt ↦ ?_⟩
    rcases eq_or_ne Δt 0 with rfl | hΔt_ne
    · refine ⟨fun _ ↦ y₀, ⟨fun _ ↦ Metric.mem_closedBall_self hR_pos.le,
        by rw [isAMDRKStageSolution_iff, amdrkStageMap_zero_step]⟩, fun Y ⟨_, hY⟩ ↦ by
        rw [isAMDRKStageSolution_iff, amdrkStageMap_zero_step] at hY; exact hY.symm⟩
    · have hΔt_k : ∀ k : Fin (r' + 1), |Δt| ≤ h_k k := fun k ↦
        hΔt.trans ((min_le_left _ _).trans (Finset.inf'_le h_k (Finset.mem_univ k)))
      have hR_le_k : ∀ k : Fin (r' + 1), R ≤ R_k k := fun k ↦
        (min_le_right _ _).trans (Finset.inf'_le R_k (Finset.mem_univ k))
      have hM_all : ∀ k : Fin (r' + 1), ∀ u ∈ Metric.closedBall y₀ R,
          ‖scaledApproxTimeDeriv p Φ Δt (k.1 + 1) u‖ ≤ M := fun k u hu ↦
        ((hbd_k k Δt (hΔt_k k)).1 u (Metric.closedBall_subset_closedBall (hR_le_k k) hu)).trans
          (Finset.single_le_sum (fun j _ ↦ hM_k j) (Finset.mem_univ k))
      have hL_all : ∀ k : Fin (r' + 1), ∀ u ∈ Metric.closedBall y₀ R, ∀ v ∈ Metric.closedBall y₀ R,
          ‖scaledApproxTimeDeriv p Φ Δt (k.1 + 1) u -
            scaledApproxTimeDeriv p Φ Δt (k.1 + 1) v‖ ≤ L * ‖u - v‖ := fun k u hu v hv ↦
        ((hbd_k k Δt (hΔt_k k)).2 u (Metric.closedBall_subset_closedBall (hR_le_k k) hu)
          v (Metric.closedBall_subset_closedBall (hR_le_k k) hv)).trans
          (mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (fun j _ ↦ hL_k j) (Finset.mem_univ k)) (norm_nonneg _))
      let S : Set (Fin s → E) := {Y | ∀ l : Fin s, Y l ∈ Metric.closedBall y₀ R}
      have hS_closed : IsClosed S := by
        have hSeq : S = ⋂ l : Fin s, (fun Y : Fin s → E ↦ Y l) ⁻¹' Metric.closedBall y₀ R := by
          ext Y; simp [S]
        rw [hSeq]
        exact isClosed_iInter fun l ↦ Metric.isClosed_closedBall.preimage (continuous_apply l)
      have hΔt_R : |Δt| * (T.totalMatrixNorm * M + 1) ≤ R :=
        (le_div_iff₀ hdenM).mp (hΔt.trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hΔt_L : |Δt| * (T.totalMatrixNorm * L + 1) ≤ 1 / 2 :=
        (le_div_iff₀ hdenL).mp (hΔt.trans ((min_le_right _ _).trans (min_le_right _ _)))
      have hmaps : MapsTo (amdrkStageMap p T Φ Δt y₀) S S := fun Y hY l ↦ by
        rw [Metric.mem_closedBall, dist_eq_norm, amdrkStageMap_eq_scaled p T Φ hΔt_ne y₀ Y l,
          add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        have hsum : ‖∑ k : Fin (r' + 1), ∑ ν : Fin s,
            T.matrix k l ν • scaledApproxTimeDeriv p Φ Δt (k.1 + 1) (Y ν)‖ ≤
            T.totalMatrixNorm * M := by
          refine (norm_sum_le _ _).trans ?_
          calc
            (∑ k : Fin (r' + 1), _) ≤ ∑ k : Fin (r' + 1), (∑ ν : Fin s, |T.matrix k l ν|) * M :=
              Finset.sum_le_sum fun k _ ↦ (norm_sum_le _ _).trans (by
                rw [Finset.sum_mul]; refine Finset.sum_le_sum fun ν _ ↦ ?_
                rw [norm_smul, Real.norm_eq_abs]
                exact mul_le_mul_of_nonneg_left (hM_all k (Y ν) (hY ν)) (abs_nonneg _))
            _ = (∑ k : Fin (r' + 1), ∑ ν : Fin s, |T.matrix k l ν|) * M := by rw [← Finset.sum_mul]
            _ ≤ T.totalMatrixNorm * M :=
              mul_le_mul_of_nonneg_right (T.sum_abs_matrix_le_totalMatrixNorm l) hM_nn
        exact ((mul_le_mul_of_nonneg_left hsum (abs_nonneg Δt)).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (abs_nonneg Δt))).trans
            hΔt_R
      have hlip_map : ∀ Y ∈ S, ∀ Z ∈ S,
          ‖amdrkStageMap p T Φ Δt y₀ Y - amdrkStageMap p T Φ Δt y₀ Z‖ ≤
            (1 / 2 : ℝ) * ‖Y - Z‖ := fun Y hY Z hZ ↦ by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l ↦ ?_
        change ‖amdrkStageMap p T Φ Δt y₀ Y l - amdrkStageMap p T Φ Δt y₀ Z l‖ ≤ _
        rw [amdrkStageMap_eq_scaled p T Φ hΔt_ne y₀ Y l,
          amdrkStageMap_eq_scaled p T Φ hΔt_ne y₀ Z l, add_sub_add_left_eq_sub, ← smul_sub,
          norm_smul, Real.norm_eq_abs, ← Finset.sum_sub_distrib]
        have hsum : ‖∑ k : Fin (r' + 1),
            ((∑ ν : Fin s, T.matrix k l ν • scaledApproxTimeDeriv p Φ Δt (k.1 + 1) (Y ν)) -
             (∑ ν : Fin s, T.matrix k l ν • scaledApproxTimeDeriv p Φ Δt (k.1 + 1) (Z ν)))‖ ≤
            T.totalMatrixNorm * L * ‖Y - Z‖ := by
          refine (norm_sum_le _ _).trans ?_
          calc
            (∑ k : Fin (r' + 1), _) ≤ ∑ k : Fin (r' + 1),
                (∑ ν : Fin s, |T.matrix k l ν|) * (L * ‖Y - Z‖) :=
              Finset.sum_le_sum fun k _ ↦ by
                rw [← Finset.sum_sub_distrib]; refine (norm_sum_le _ _).trans ?_
                rw [Finset.sum_mul]; refine Finset.sum_le_sum fun ν _ ↦ ?_
                rw [← smul_sub, norm_smul, Real.norm_eq_abs]
                exact mul_le_mul_of_nonneg_left ((hL_all k (Y ν) (hY ν) (Z ν) (hZ ν)).trans
                  (mul_le_mul_of_nonneg_left (norm_le_pi_norm (Y - Z) ν) hL_nn)) (abs_nonneg _)
            _ = (∑ k : Fin (r' + 1), ∑ ν : Fin s, |T.matrix k l ν|) * (L * ‖Y - Z‖) := by
                rw [← Finset.sum_mul]
            _ ≤ T.totalMatrixNorm * (L * ‖Y - Z‖) :=
                mul_le_mul_of_nonneg_right (T.sum_abs_matrix_le_totalMatrixNorm l) (by positivity)
            _ = T.totalMatrixNorm * L * ‖Y - Z‖ := by ring
        calc
          |Δt| * ‖_‖ ≤ |Δt| * (T.totalMatrixNorm * L * ‖Y - Z‖) :=
            mul_le_mul_of_nonneg_left hsum (abs_nonneg Δt)
          _ = (|Δt| * (T.totalMatrixNorm * L)) * ‖Y - Z‖ := by ring
          _ ≤ (|Δt| * (T.totalMatrixNorm * L + 1)) * ‖Y - Z‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (abs_nonneg Δt))
              (norm_nonneg _)
          _ ≤ (1 / 2 : ℝ) * ‖Y - Z‖ := mul_le_mul_of_nonneg_right hΔt_L (norm_nonneg _)
      have hcontr : ContractingWith (1 / 2 : NNReal)
          (hmaps.restrict (amdrkStageMap p T Φ Δt y₀) S S) := by
        refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun Y Z ↦ ?_⟩
        change dist (amdrkStageMap p T Φ Δt y₀ Y.1) (amdrkStageMap p T Φ Δt y₀ Z.1) ≤
          (1 / 2 : ℝ) * dist Y.1 Z.1
        rw [dist_eq_norm, dist_eq_norm]; exact hlip_map Y.1 Y.2 Z.1 Z.2
      obtain ⟨Y, hY_mem, hY_fix, -, -⟩ := hcontr.exists_fixedPoint' hS_closed.isComplete hmaps
        (fun _ : Fin s ↦ Metric.mem_closedBall_self hR_pos.le) (edist_ne_top _ _)
      refine ⟨Y, ⟨hY_mem, hY_fix⟩, fun Y' ⟨hY'_mem, hY'_sol⟩ ↦ ?_⟩
      have hY'_eq : amdrkStageMap p T Φ Δt y₀ Y' = Y' := hY'_sol
      have hY_eq : amdrkStageMap p T Φ Δt y₀ Y = Y := hY_fix
      have hdist : ‖Y' - Y‖ ≤ (1 / 2 : ℝ) * ‖Y' - Y‖ := by
        simpa only [hY'_eq, hY_eq] using hlip_map Y' hY'_mem Y hY_mem
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _)))

/-- **Local closed-ball contraction existence and uniqueness for AMDRK stage equations**:
on a Banach space `E`, if `Φ : E → E` is `C¹`, then for every `y₀ : E` there exist `R > 0` and
`h₀ > 0` such that for every `Δt` with `|Δt| ≤ h₀` (including `Δt = 0`), there is a unique
AMDRK stage solution `Y` in `closedBall y₀ R`. -/
theorem existsUnique_isAMDRKStageSolution_closedBall [CompleteSpace E] (p : ℕ)
    (T : ExtendedButcherTableau r s) {Φ : E → E} (hΦ : ContDiff ℝ 1 Φ) (y₀ : E) :
    ∃ R > 0, ∃ h₀ > 0, ∀ Δt : ℝ, |Δt| ≤ h₀ →
      ∃! Y : Fin s → E, (∀ l : Fin s, Y l ∈ Metric.closedBall y₀ R) ∧
        IsAMDRKStageSolution p T Φ Δt y₀ Y := by
  obtain ⟨R, hR, -, h₀, hh₀, huniq⟩ :=
    existsUnique_isAMDRKStageSolution_closedBall_le p T hΦ y₀ zero_lt_one
  exact ⟨R, hR, h₀, hh₀, huniq⟩

end AMDRKSolvabilityAndConsistency

section AMDRKConsistencyPredicate

variable {r s : ℕ}

/-- **AMDRK consistency order predicate**: an AMDRK scheme `(p, T)` has consistency order `m` on `E`
if for every smooth vector field `Φ : E → E`, every autonomous solution `y'(t) = Φ(y(t))`, and
every `t₀ : ℝ`, there exist `R > 0` and an AMDRK stage solution family `Y(Δt)` in
`closedBall (y t₀) R` near `Δt = 0` with readout defect `O(Δt^{m+1})`. -/
def HasAMDRKConsistencyOrderOn (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ) (T : ExtendedButcherTableau r s) (m : ℕ) : Prop :=
  ∀ (Φ : E → E), ContDiff ℝ ∞ Φ → ∀ (y : ℝ → E), (∀ t : ℝ, HasDerivAt y (Φ (y t)) t) →
    ∀ t₀ : ℝ, ∃ R > 0, ∃ Y : ℝ → Fin s → E,
      (∀ᶠ Δt in 𝓝 (0 : ℝ), (∀ l : Fin s, Y Δt l ∈ Metric.closedBall (y t₀) R) ∧
        IsAMDRKStageSolution p T Φ Δt (y t₀) (Y Δt)) ∧
      (fun Δt ↦ amdrkStageOut p T Φ Δt (y t₀) (Y Δt) - y (t₀ + Δt)) =O[𝓝 (0 : ℝ)]
        fun Δt ↦ Δt ^ (m + 1)

theorem hasAMDRKConsistencyOrderOn_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ) (T : ExtendedButcherTableau r s) (m : ℕ) :
    HasAMDRKConsistencyOrderOn E p T m =
      (∀ (Φ : E → E), ContDiff ℝ ∞ Φ → ∀ (y : ℝ → E), (∀ t : ℝ, HasDerivAt y (Φ (y t)) t) →
        ∀ t₀ : ℝ, ∃ R > 0, ∃ Y : ℝ → Fin s → E,
          (∀ᶠ Δt in 𝓝 (0 : ℝ), (∀ l : Fin s, Y Δt l ∈ Metric.closedBall (y t₀) R) ∧
            IsAMDRKStageSolution p T Φ Δt (y t₀) (Y Δt)) ∧
          (fun Δt ↦ amdrkStageOut p T Φ Δt (y t₀) (Y Δt) - y (t₀ + Δt)) =O[𝓝 (0 : ℝ)]
            fun Δt ↦ Δt ^ (m + 1)) := rfl

@[simp, grind =] theorem hasAMDRKConsistencyOrderOn_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p : ℕ} {T : ExtendedButcherTableau r s} {m : ℕ} :
    HasAMDRKConsistencyOrderOn E p T m ↔
      ∀ (Φ : E → E), ContDiff ℝ ∞ Φ → ∀ (y : ℝ → E), (∀ t : ℝ, HasDerivAt y (Φ (y t)) t) →
        ∀ t₀ : ℝ, ∃ R > 0, ∃ Y : ℝ → Fin s → E,
          (∀ᶠ Δt in 𝓝 (0 : ℝ), (∀ l : Fin s, Y Δt l ∈ Metric.closedBall (y t₀) R) ∧
            IsAMDRKStageSolution p T Φ Δt (y t₀) (Y Δt)) ∧
          (fun Δt ↦ amdrkStageOut p T Φ Δt (y t₀) (Y Δt) - y (t₀ + Δt)) =O[𝓝 (0 : ℝ)]
            fun Δt ↦ Δt ^ (m + 1) := Iff.rfl

end AMDRKConsistencyPredicate

section AMDRKSolvabilityAndConsistency

variable {r s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Finite-regularity quantitative AMDRK local truncation error theorem**: given a
`C^{max(2p+2, q+r)}` vector field `Φ`, a trajectory `y` at `t₀`, and an exact MDRK stage family
`Y_ex` converging to `y t₀` with readout defect `O(Δt^{q+1})`, there exist `R > 0` and an AMDRK
stage solution family `Y(Δt)` in `closedBall (y t₀) R` with readout error
`O(Δt^{min(2p+1, q) + 1})`. -/
theorem amdrk_stageOut_sub_exact_isBigO [CompleteSpace E] {p q : ℕ}
    (T : ExtendedButcherTableau r s) {Φ : E → E}
    (hΦ : ContDiff ℝ (max (2 * p + 2) (q + r) : ℕ) Φ)
    {y : ℝ → E} {t₀ : ℝ} {Y_ex : ℝ → Fin s → E}
    (hY_ex_lim : ∀ l : Fin s, Tendsto (fun Δt ↦ Y_ex Δt l) (𝓝 (0 : ℝ)) (𝓝 (y t₀)))
    (hY_ex_sol : ∀ᶠ Δt in 𝓝 (0 : ℝ), T.IsExactStageSolution Φ Δt (y t₀) (Y_ex Δt))
    (hY_ex_err : (fun Δt ↦ T.exactStageOut Φ Δt (y t₀) (Y_ex Δt) - y (t₀ + Δt)) =O[𝓝 (0 : ℝ)]
      fun Δt ↦ Δt ^ (q + 1)) :
    ∃ R > 0, ∃ Y : ℝ → Fin s → E,
      (∀ᶠ Δt in 𝓝 (0 : ℝ), (∀ l : Fin s, Y Δt l ∈ Metric.closedBall (y t₀) R) ∧
        IsAMDRKStageSolution p T Φ Δt (y t₀) (Y Δt)) ∧
      (fun Δt ↦ amdrkStageOut p T Φ Δt (y t₀) (Y Δt) - y (t₀ + Δt)) =O[𝓝 (0 : ℝ)]
        fun Δt ↦ Δt ^ (min (2 * p + 1) q + 1) := by
  have hΦ_r : ContDiff ℝ (r : ℕ) Φ :=
    hΦ.of_le (by exact_mod_cast (Nat.le_add_left r q).trans (le_max_right (2 * p + 2) (q + r)))
  have hΦ_1 : ContDiff ℝ 1 Φ :=
    hΦ.of_le (by exact_mod_cast (by omega : 1 ≤ max (2 * p + 2) (q + r)))
  have hc1_ex : ∀ k : Fin r, ContDiff ℝ 1 (exactJets Φ r k) := fun k ↦ by
    rw [exactJets_def]
    exact ODE.contDiff_autonomousJet hΦ_r (by exact_mod_cast (by omega : 1 + (k.1 + 1) ≤ r + 1))
  obtain ⟨R_lip, hR_lip, hsub_lip⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (Filter.iInter_mem.mpr fun k : Fin r ↦
      (((hc1_ex k).continuous_fderiv one_ne_zero).norm.continuousAt (x := y t₀)).eventually
        (ge_mem_nhds (lt_add_one _)))
  let L_ex : ℝ := ∑ k : Fin r, (‖fderiv ℝ (exactJets Φ r k) (y t₀)‖ + 1)
  have hL_ex_nn : 0 ≤ L_ex := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hLip_ex : ∀ k : Fin r, ∀ u ∈ Metric.closedBall (y t₀) R_lip,
      ∀ v ∈ Metric.closedBall (y t₀) R_lip,
        ‖exactJets Φ r k u - exactJets Φ r k v‖ ≤ L_ex * ‖u - v‖ := fun k u hu v hv ↦
    (convex_closedBall (y t₀) R_lip).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ ↦ (hc1_ex k).differentiable one_ne_zero w)
      (fun w hw ↦ ((Set.mem_iInter.mp (hsub_lip hw)) k).trans
        (Finset.single_le_sum (f := fun j : Fin r ↦ ‖fderiv ℝ (exactJets Φ r j) (y t₀)‖ + 1)
          (fun _ _ ↦ by positivity) (Finset.mem_univ k))) hv hu
  choose R_j hR_j h_j hh_j C_j hC_j hbd_j using (fun k : Fin r ↦
    approxTimeDeriv_uniform_closedBall_bound p (Nat.succ_pos k.1)
      (hΦ.of_le (by exact_mod_cast (by omega : max (2 * p + 2) (k.1 + 1) ≤
        max (2 * p + 2) (q + r)))) (y t₀))
  let R_cap : ℝ := Finset.univ.fold min R_lip R_j
  have hR_cap_pos : 0 < R_cap := finset_fold_min_pos Finset.univ hR_lip fun k _ ↦ hR_j k
  obtain ⟨R, hR_pos, hR_le_cap, h₀_am, hh₀_am, hAM_uniq⟩ :=
    existsUnique_isAMDRKStageSolution_closedBall_le p T hΦ_1 (y t₀) hR_cap_pos
  have hR_le_lip : R ≤ R_lip := hR_le_cap.trans (finset_fold_min_le_init Finset.univ R_lip R_j)
  have hR_le_Rj : ∀ k : Fin r, R ≤ R_j k := fun k ↦
    hR_le_cap.trans (finset_fold_min_le_mem Finset.univ R_lip R_j (Finset.mem_univ k))
  let h_j_min : ℝ := Finset.univ.fold min 1 h_j
  have hh_j_min_pos : 0 < h_j_min := finset_fold_min_pos Finset.univ zero_lt_one fun k _ ↦ hh_j k
  classical
  let Y_am : ℝ → Fin s → E := fun Δt ↦
    if h : |Δt| ≤ h₀_am then (hAM_uniq Δt h).exists.choose else fun _ ↦ y t₀
  have hY_am_ev : ∀ᶠ Δt in 𝓝 (0 : ℝ),
      (∀ l : Fin s, Y_am Δt l ∈ Metric.closedBall (y t₀) R) ∧
        IsAMDRKStageSolution p T Φ Δt (y t₀) (Y_am Δt) := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hh₀_am] with Δt hΔt
    have hΔt' : |Δt| ≤ h₀_am := by simpa [Real.dist_eq] using hΔt
    dsimp only [Y_am]; split_ifs; exact (hAM_uniq Δt hΔt').exists.choose_spec
  refine ⟨R, hR_pos, Y_am, hY_am_ev, ?_⟩
  have hY_ex_ball : ∀ᶠ Δt in 𝓝 (0 : ℝ), ∀ l : Fin s, Y_ex Δt l ∈ Metric.closedBall (y t₀) R :=
    Filter.eventually_all.mpr fun l ↦ (hY_ex_lim l).eventually (Metric.closedBall_mem_nhds _ hR_pos)
  let h_thr : ℝ := T.localStepThreshold R 0 L_ex
  let h_small : ℝ := min 1 (min h_j_min h_thr)
  have hh_small_pos : 0 < h_small :=
    lt_min zero_lt_one (lt_min hh_j_min_pos (T.localStepThreshold_pos hR_pos 0 L_ex))
  let C_max : ℝ := ∑ k : Fin r, C_j k
  have hC_max_nn : 0 ≤ C_max := Finset.sum_nonneg fun k _ ↦ hC_j k
  let W_wt : ℝ := ∑ k : Fin r, ∑ l : Fin s, |T.weights k l|
  have hW_wt_nn : 0 ≤ W_wt := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hbound_nn : 0 ≤ W_wt * L_ex * (2 * (T.totalMatrixNorm * C_max)) + W_wt * C_max :=
    add_nonneg (mul_nonneg (mul_nonneg hW_wt_nn hL_ex_nn)
      (mul_nonneg (by norm_num) (mul_nonneg T.totalMatrixNorm_nonneg hC_max_nn)))
      (mul_nonneg hW_wt_nn hC_max_nn)
  have hout_diff : (fun Δt ↦ amdrkStageOut p T Φ Δt (y t₀) (Y_am Δt) -
      T.exactStageOut Φ Δt (y t₀) (Y_ex Δt)) =O[𝓝 (0 : ℝ)] fun Δt ↦ Δt ^ (2 * p + 2) := by
    refine Asymptotics.IsBigO.of_bound
      ((W_wt * L_ex) * (2 * (T.totalMatrixNorm * C_max)) + W_wt * C_max) ?_
    filter_upwards [hY_am_ev, hY_ex_ball, hY_ex_sol,
      Metric.closedBall_mem_nhds (0 : ℝ) hh_small_pos] with Δt ⟨hYam_b, hYam_s⟩ hYex_b hYex_s hΔt_b
    have hΔt_sm : |Δt| ≤ h_small := by simpa [Real.dist_eq] using hΔt_b
    rcases eq_or_ne Δt 0 with rfl | hΔt_ne
    · rw [amdrkStageOut_zero_step, ExtendedButcherTableau.exactStageOut_def,
        ExtendedButcherTableau.stageOut_zero_step, sub_self, norm_zero]
      exact mul_nonneg hbound_nn (norm_nonneg _)
    · have hΔt_1 : |Δt| ≤ 1 := hΔt_sm.trans (min_le_left _ _)
      have hΔt_j : ∀ k : Fin r, |Δt| ≤ h_j k := fun k ↦
        hΔt_sm.trans ((min_le_right _ _).trans ((min_le_left _ _).trans
          (finset_fold_min_le_mem Finset.univ 1 h_j (Finset.mem_univ k))))
      have hΔt_thr : |Δt| ≤ h_thr := hΔt_sm.trans ((min_le_right _ _).trans (min_le_right _ _))
      have hLip_R : ∀ k : Fin r, ∀ u ∈ Metric.closedBall (y t₀) R,
          ∀ v ∈ Metric.closedBall (y t₀) R,
            ‖exactJets Φ r k u - exactJets Φ r k v‖ ≤ L_ex * ‖u - v‖ := fun k u hu v hv ↦
        hLip_ex k u (Metric.closedBall_subset_closedBall hR_le_lip hu)
          v (Metric.closedBall_subset_closedBall hR_le_lip hv)
      have hθ : ∀ l : Fin s,
          (∑ k : Fin r, |Δt| ^ (k.1 + 1) * (∑ ν : Fin s, |T.matrix k l ν|) * L_ex) ≤ 1 / 2 :=
        fun l ↦ by
          have h1 : |Δt| ≤ (1 / 2) / (T.totalMatrixNorm * L_ex + 1) := by
            have := hΔt_thr.trans ((min_le_right _ _).trans (min_le_right _ _))
            rwa [max_eq_left hL_ex_nn] at this
          have hden : 0 < T.totalMatrixNorm * L_ex + 1 :=
            add_pos_of_nonneg_of_pos (mul_nonneg T.totalMatrixNorm_nonneg hL_ex_nn) zero_lt_one
          have hmat_le : (∑ k : Fin r, ∑ ν : Fin s, |T.matrix k l ν|) * L_ex ≤
              T.totalMatrixNorm * L_ex + 1 := by
            have := mul_le_mul_of_nonneg_right (T.sum_abs_matrix_le_totalMatrixNorm l) hL_ex_nn
            linarith
          calc
            (∑ k : Fin r, _) ≤ ∑ k : Fin r, |Δt| * (∑ ν : Fin s, |T.matrix k l ν|) * L_ex :=
              Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (pow_le_of_le_one (abs_nonneg Δt) hΔt_1 (Nat.succ_ne_zero k.1))
                (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) hL_ex_nn
            _ = |Δt| * ((∑ k : Fin r, ∑ ν : Fin s, |T.matrix k l ν|) * L_ex) := by
              simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
            _ ≤ |Δt| * (T.totalMatrixNorm * L_ex + 1) :=
              mul_le_mul_of_nonneg_left hmat_le (abs_nonneg Δt)
            _ ≤ 1 / 2 := (le_div_iff₀ hden).mp h1
      have hpert := T.norm_stageOut_sub_of_two_jets_le (D₁ := exactJets Φ r)
        (D₂ := approxJets p Φ Δt r) (h := Δt) (R := R) (L := L_ex) (θ := 1 / 2)
        hYex_s hYam_s hYex_b hYam_b hL_ex_nn hLip_R (by norm_num) hθ
      rw [← norm_neg, neg_sub]
      change ‖T.stageOut (exactJets Φ r) Δt (y t₀) (Y_ex Δt) -
        T.stageOut (approxJets p Φ Δt r) Δt (y t₀) (Y_am Δt)‖ ≤ _
      have hjet_bd : ∀ k : Fin r, ∀ u ∈ Metric.closedBall (y t₀) R,
          ‖Δt ^ (k.1 + 1) • (exactJets Φ r k u - approxJets p Φ Δt r k u)‖ ≤
            C_max * |Δt| ^ (2 * p + 2) := fun k u hu ↦ by
        rw [exactJets_apply, approxJets_apply, ← norm_neg, ← smul_neg, neg_sub]
        exact (hbd_j k u (Metric.closedBall_subset_closedBall (hR_le_Rj k) hu) Δt hΔt_ne
          (hΔt_j k)).trans (mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (fun j _ ↦ hC_j j) (Finset.mem_univ k)) (by positivity))
      have hlin_bd : ∀ (w : Fin r → Fin s → ℝ),
          ‖∑ k : Fin r, Δt ^ (k.1 + 1) • ∑ l : Fin s, w k l •
            (exactJets Φ r k (Y_am Δt l) - approxJets p Φ Δt r k (Y_am Δt l))‖ ≤
          (∑ k : Fin r, ∑ l : Fin s, |w k l|) * (C_max * |Δt| ^ (2 * p + 2)) := fun w ↦ by
        refine (norm_sum_le _ _).trans ?_; rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun k _ ↦ ?_; rw [Finset.smul_sum]
        refine (norm_sum_le _ _).trans ?_; rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun l _ ↦ ?_; rw [smul_comm, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hjet_bd k (Y_am Δt l) (hYam_b l)) (abs_nonneg _)
      have hCpow_nn : 0 ≤ C_max * |Δt| ^ (2 * p + 2) :=
        mul_nonneg hC_max_nn (pow_nonneg (abs_nonneg Δt) _)
      have hmat_bd : ‖fun l : Fin s ↦ ∑ k : Fin r, Δt ^ (k.1 + 1) • ∑ ν : Fin s,
          T.matrix k l ν • (exactJets Φ r k (Y_am Δt ν) - approxJets p Φ Δt r k (Y_am Δt ν))‖ ≤
          T.totalMatrixNorm * C_max * |Δt| ^ (2 * p + 2) :=
        (pi_norm_le_iff_of_nonneg
          (mul_nonneg (mul_nonneg T.totalMatrixNorm_nonneg hC_max_nn)
            (pow_nonneg (abs_nonneg Δt) _))).2 fun l ↦
          (hlin_bd (fun k ν ↦ T.matrix k l ν)).trans (by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_right (T.sum_abs_matrix_le_totalMatrixNorm l) hCpow_nn)
      have hwt_bd : ‖∑ k : Fin r, Δt ^ (k.1 + 1) • ∑ l : Fin s,
          T.weights k l • (exactJets Φ r k (Y_am Δt l) - approxJets p Φ Δt r k (Y_am Δt l))‖ ≤
          W_wt * C_max * |Δt| ^ (2 * p + 2) := (hlin_bd T.weights).trans_eq (by rw [mul_assoc])
      have hwt_coeff : (∑ k : Fin r, |Δt| ^ (k.1 + 1) * (∑ l : Fin s, |T.weights k l|) * L_ex) ≤
          W_wt * L_ex := by
        calc
          (∑ k : Fin r, _) ≤ ∑ k : Fin r, 1 * (∑ l : Fin s, |T.weights k l|) * L_ex :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (pow_le_one₀ (abs_nonneg Δt) hΔt_1) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
              hL_ex_nn
          _ = W_wt * L_ex := by dsimp only [W_wt]; simp_rw [one_mul]; rw [← Finset.sum_mul]
      rw [show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num] at hpert
      refine hpert.trans ?_; rw [Real.norm_eq_abs, abs_pow]
      have hterm1 := mul_le_mul hwt_coeff
        (mul_le_mul_of_nonneg_left hmat_bd (by norm_num : (0 : ℝ) ≤ 2))
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg _)) (mul_nonneg hW_wt_nn hL_ex_nn)
      linarith
  have hpow_le : ∀ {a b : ℕ}, b ≤ a →
      (fun Δt : ℝ ↦ Δt ^ a) =O[𝓝 (0 : ℝ)] fun Δt : ℝ ↦ Δt ^ b := fun hba ↦ by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one] with Δt hΔt
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow]
    exact pow_le_pow_of_le_one (abs_nonneg Δt) (by simpa [Real.dist_eq] using hΔt) hba
  refine ((hout_diff.trans (hpow_le (by omega))).add
    (hY_ex_err.trans (hpow_le (by omega)))).congr'
    (Eventually.of_forall fun Δt ↦ sub_add_sub_cancel _ _ _) EventuallyEq.rfl

/-- AMDRK consistency order `min (2 * p + 1) q` on general Banach spaces for any extended Butcher
tableau whose exact stage family converges locally to `y t₀` and achieves consistency order `q`. -/
theorem amdrk_hasConsistencyOrderOn_min_of_tendsto [CompleteSpace E] {p q : ℕ}
    (T : ExtendedButcherTableau r s)
    (hT : ∀ (Φ : E → E), ContDiff ℝ ∞ Φ →
      ∀ (y : ℝ → E), (∀ t : ℝ, HasDerivAt y (Φ (y t)) t) →
        ∀ t₀ : ℝ, ∃ Y : ℝ → Fin s → E,
          (∀ l : Fin s, Tendsto (fun Δt ↦ Y Δt l) (𝓝 (0 : ℝ)) (𝓝 (y t₀))) ∧
          (∀ᶠ Δt in 𝓝 (0 : ℝ), T.IsExactStageSolution Φ Δt (y t₀) (Y Δt)) ∧
          (fun Δt ↦ T.exactStageOut Φ Δt (y t₀) (Y Δt) - y (t₀ + Δt)) =O[𝓝 (0 : ℝ)]
            fun Δt ↦ Δt ^ (q + 1)) :
    HasAMDRKConsistencyOrderOn E p T (min (2 * p + 1) q) := fun Φ hΦ y hy t₀ ↦ by
  obtain ⟨Y_ex, hY_ex_lim, hY_ex_sol, hY_ex_err⟩ := hT Φ hΦ y hy t₀
  exact amdrk_stageOut_sub_exact_isBigO T (hΦ.of_le (by simp)) hY_ex_lim hY_ex_sol hY_ex_err

/-- On any complete `ProperSpace E` (including every finite-dimensional real normed space `ℝ^M`),
if an extended Butcher tableau `T` has consistency order `q` (`T.HasConsistencyOrderOn E q`), then
the AMDRK scheme `(p, T)` has consistency order `min (2 * p + 1) q`. -/
theorem amdrk_hasConsistencyOrderOn_min [CompleteSpace E] [ProperSpace E] {p q : ℕ}
    (T : ExtendedButcherTableau r s) (hT : T.HasConsistencyOrderOn E q) :
    HasAMDRKConsistencyOrderOn E p T (min (2 * p + 1) q) := by
  refine amdrk_hasConsistencyOrderOn_min_of_tendsto T fun Φ hΦ y hy t₀ ↦ ?_
  obtain ⟨R, hR, Y_ex, hY_ex_ev, hY_ex_err⟩ := hT.of_contDiff_infty hΦ hy t₀
  have hΦ_r : ContDiff ℝ ((r : ℕ) : ℕ∞ω) Φ := hΦ.of_le (by simp)
  have hM_k : ∀ k : Fin r, ∃ M ≥ 0, ∀ u ∈ Metric.closedBall (y t₀) R, ‖exactJets Φ r k u‖ ≤ M :=
    fun k ↦ by
      have hcd : ContDiff ℝ 0 (exactJets Φ r k) :=
        ODE.contDiff_autonomousJet hΦ_r
          (by exact_mod_cast (by omega : (0 : ℕ) + (k.1 + 1) ≤ r + 1))
      obtain ⟨u_max, _, hu_max⟩ := (isCompact_closedBall (y t₀) R).exists_isMaxOn
        ⟨y t₀, Metric.mem_closedBall_self hR.le⟩ hcd.continuous.norm.continuousOn
      exact ⟨‖exactJets Φ r k u_max‖, norm_nonneg _, fun u hu ↦ hu_max hu⟩
  choose M_k hM_k hbd_k using hM_k
  let M : ℝ := ∑ k : Fin r, M_k k
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun k _ ↦ hM_k k
  have hlim : ∀ l : Fin s, Tendsto (fun Δt ↦ Y_ex Δt l) (𝓝 (0 : ℝ)) (𝓝 (y t₀)) := fun l ↦ by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hden : 0 < 2 * (T.totalMatrixNorm * M + 1) := by
      linarith [mul_nonneg T.totalMatrixNorm_nonneg hM_nn]
    let δ : ℝ := min 1 (ε / (2 * (T.totalMatrixNorm * M + 1)))
    have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε hden)
    filter_upwards [hY_ex_ev, Metric.closedBall_mem_nhds (0 : ℝ) hδ] with Δt ⟨hYb, hYs⟩ hΔt
    have hΔt_le : |Δt| ≤ δ := by
      simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hΔt
    have hΔt_1 : |Δt| ≤ 1 := hΔt_le.trans (min_le_left _ _)
    rw [dist_eq_norm, ← congrFun hYs l, ExtendedButcherTableau.stageMap_apply, add_sub_cancel_left]
    have hsum : ‖∑ k : Fin r, Δt ^ (k.1 + 1) • ∑ ν : Fin s,
        T.matrix k l ν • exactJets Φ r k (Y_ex Δt ν)‖ ≤ |Δt| * (T.totalMatrixNorm * M) := by
      refine (norm_sum_le _ _).trans ?_
      calc
        (∑ k : Fin r, _) ≤ ∑ k : Fin r, |Δt| * ((∑ ν : Fin s, |T.matrix k l ν|) * M) :=
          Finset.sum_le_sum fun k _ ↦ by
            rw [norm_smul, Real.norm_eq_abs, abs_pow]
            refine mul_le_mul (pow_le_of_le_one (abs_nonneg Δt) hΔt_1 (Nat.succ_ne_zero k.1))
              ((norm_sum_le _ _).trans (by
                rw [Finset.sum_mul]; refine Finset.sum_le_sum fun ν _ ↦ ?_
                rw [norm_smul, Real.norm_eq_abs]
                exact mul_le_mul_of_nonneg_left ((hbd_k k (Y_ex Δt ν) (hYb ν)).trans
                  (Finset.single_le_sum (fun j _ ↦ hM_k j) (Finset.mem_univ k))) (abs_nonneg _)))
              (norm_nonneg _) (abs_nonneg Δt)
        _ = |Δt| * ((∑ k : Fin r, ∑ ν : Fin s, |T.matrix k l ν|) * M) := by
            rw [← Finset.mul_sum, ← Finset.sum_mul]
        _ ≤ |Δt| * (T.totalMatrixNorm * M) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (T.sum_abs_matrix_le_totalMatrixNorm l) hM_nn)
            (abs_nonneg Δt)
    have h2 := (le_div_iff₀ hden).mp (hΔt_le.trans (min_le_right _ _))
    have h3 : |Δt| * (T.totalMatrixNorm * M) ≤ |Δt| * (T.totalMatrixNorm * M + 1) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (abs_nonneg Δt)
    linarith
  exact ⟨Y_ex, hlim, hY_ex_ev.mono fun _ h ↦ h.2, hY_ex_err⟩

/-- Optimal half-width identity: setting `p = q / 2` yields `min (2 * (q / 2) + 1) q = q`, and any
strictly smaller half-width `p < q / 2` strictly reduces `min (2 * p + 1) q < q`. -/
theorem amdrk_optimal_halfWidth_min_eq (q : ℕ) :
    min (2 * (q / 2) + 1) q = q ∧ ∀ p : ℕ, p < q / 2 → min (2 * p + 1) q < q :=
  ⟨by omega, fun p hp ↦ by omega⟩

/-- On any complete `ProperSpace E`, choosing the stencil half-width `p = q / 2` preserves the full
consistency order `q` of `T`. -/
theorem amdrk_hasConsistencyOrderOn_optimal [CompleteSpace E] [ProperSpace E] {q : ℕ}
    (T : ExtendedButcherTableau r s) (hT : T.HasConsistencyOrderOn E q) :
    HasAMDRKConsistencyOrderOn E (q / 2) T q := by
  simpa only [(amdrk_optimal_halfWidth_min_eq q).1] using
    amdrk_hasConsistencyOrderOn_min (p := q / 2) T hT

end AMDRKSolvabilityAndConsistency

section AMDRKSharpness

private lemma not_pow_isBigO_pow_succ (n : ℕ) :
    ¬ ((fun h : ℝ ↦ h ^ n) =O[𝓝 (0 : ℝ)] fun h : ℝ ↦ h ^ (n + 1)) := by
  intro hO
  obtain ⟨C, hC⟩ := hO.bound
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hC
  let M : ℝ := max C 0 + 1
  let h : ℝ := min (δ / 2) (1 / (2 * M))
  have hh_pos : 0 < h := lt_min (half_pos hδ) (div_pos zero_lt_one (by positivity))
  have hh_mem : h ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hh_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hle := hball h hh_mem
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, abs_of_pos hh_pos, pow_succ] at hle
  have h2 : 1 ≤ C * h := le_of_mul_le_mul_left
    (by simpa [mul_comm, mul_left_comm, mul_assoc] using hle) (pow_pos hh_pos n)
  have h3 : C * h ≤ M * h :=
    mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith [le_max_left C 0]) hh_pos.le
  have h4 :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * M)).mp (min_le_right (δ / 2) (1 / (2 * M)))
  linarith

private lemma exp_sub_taylor_isBigO (n : ℕ) :
    (fun h : ℝ ↦ Real.exp h - ∑ k ∈ Finset.range n, h ^ k / (k.factorial : ℝ)) =O[𝓝 (0 : ℝ)]
      fun h : ℝ ↦ h ^ n := by
  have hcd : ContDiff ℝ (n : ℕ∞ω) Real.exp := Real.contDiff_exp
  have ho : (fun h : ℝ ↦ Real.exp h - taylorWithinEval Real.exp n univ 0 h) =O[𝓝 0]
      fun h : ℝ ↦ h ^ n :=
    (taylor_isLittleO_univ (x₀ := (0 : ℝ)) (n := n) hcd).isBigO.congr' EventuallyEq.rfl
      (Eventually.of_forall fun h ↦ by simp)
  have htop :
      (fun h : ℝ ↦ ((h - 0) ^ n / (n.factorial : ℝ)) • iteratedDeriv n Real.exp 0) =O[𝓝 0]
        fun h : ℝ ↦ h ^ n := by
    refine Asymptotics.IsBigO.of_bound (‖iteratedDeriv n Real.exp 0‖ / (n.factorial : ℝ)) ?_
    filter_upwards with h
    rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_div, Nat.abs_cast, Real.norm_eq_abs,
      Real.norm_eq_abs]
    exact le_of_eq (by ring)
  refine (ho.add htop).congr' (Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
  have hiter : ∀ k : ℕ, iteratedDeriv k Real.exp 0 = 1 := fun k ↦ by
    rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp, Real.exp_zero]
  dsimp only
  rw [taylor_within_apply, Finset.sum_range_succ]
  simp only [iteratedDerivWithin_univ, sub_zero, hiter, smul_eq_mul, mul_one, inv_mul_eq_div]
  ring

/-- **Sharpness witness at `p = 0, q = 2`**: although `explicitTaylorTableau 2` has exact
consistency order `2`, its `p = 0` AMDRK scheme achieves only order `min (2 * 0 + 1) 2 = 1` and
does *not* satisfy `HasAMDRKConsistencyOrderOn ℝ 0 (explicitTaylorTableau 2) 2`. -/
theorem not_amdrk_hasConsistencyOrderOn_explicitTaylor2_zero :
    ¬ HasAMDRKConsistencyOrderOn ℝ 0 (explicitTaylorTableau 2) 2 := by
  intro hord
  obtain ⟨_, _, Y, hY_ev, hY_err⟩ :=
    hord (fun y : ℝ ↦ y) contDiff_id Real.exp Real.hasDerivAt_exp 0
  have hex_taylor : (fun h : ℝ ↦ Real.exp h - (1 + h + h ^ 2 / 2)) =O[𝓝 (0 : ℝ)]
      fun h : ℝ ↦ h ^ 3 := by
    refine (exp_sub_taylor_isBigO 3).congr' (Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
    dsimp only; simp [Finset.sum_range_succ, Nat.factorial]
  have hstep_eq : ∀ᶠ h in 𝓝 (0 : ℝ),
      amdrkStageOut 0 (explicitTaylorTableau 2) (fun y : ℝ ↦ y) h (Real.exp 0) (Y h) = 1 + h := by
    filter_upwards [hY_ev] with h ⟨_, hYs⟩
    have hY0 : Y h 0 = Real.exp 0 := by
      simpa [amdrkStageMap_apply, explicitTaylorTableau_matrix_apply] using (congrFun hYs 0).symm
    rw [amdrkStageOut_apply, Fin.sum_univ_two]
    simp only [Fin.sum_univ_one, Fin.val_zero, Fin.val_one, Nat.zero_add, pow_one,
      explicitTaylorTableau_weights_apply, Nat.factorial_one, Nat.cast_one, div_one,
      approxTimeDeriv_one, hY0, Real.exp_zero, smul_eq_mul, mul_one,
      approxTimeDeriv_add_two, centeredStencilDeriv_eq_zero_of_lt (by omega : 2 * 0 < 0 + 1),
      mul_zero, add_zero]
  have hlead : (fun h : ℝ ↦ -(h ^ 2 / 2)) =O[𝓝 (0 : ℝ)] fun h : ℝ ↦ h ^ 3 :=
    (hY_err.add hex_taylor).congr'
      (hstep_eq.mono fun h hh ↦ by dsimp only; rw [hh, zero_add]; ring) EventuallyEq.rfl
  exact not_pow_isBigO_pow_succ 2
    ((hlead.const_mul_left (-2 : ℝ)).congr'
      (Eventually.of_forall fun h ↦ by ring) EventuallyEq.rfl)

/-- **Sharpness witness at `p = 1, q = 4`**: although `explicitTaylorTableau 4` has exact
consistency order `4`, its `p = 1` AMDRK scheme achieves only order `min (2 * 1 + 1) 4 = 3` and
does *not* satisfy `HasAMDRKConsistencyOrderOn ℝ 1 (explicitTaylorTableau 4) 4`. -/
theorem not_amdrk_hasConsistencyOrderOn_explicitTaylor4_one :
    ¬ HasAMDRKConsistencyOrderOn ℝ 1 (explicitTaylorTableau 4) 4 := by
  intro hord
  obtain ⟨_, _, Y, hY_ev, hY_err⟩ :=
    hord (fun y : ℝ ↦ y) contDiff_id Real.exp Real.hasDerivAt_exp 0
  have hex_taylor : (fun h : ℝ ↦
      Real.exp h - (1 + h + h ^ 2 / 2 + h ^ 3 / 6 + h ^ 4 / 24)) =O[𝓝 (0 : ℝ)]
        fun h : ℝ ↦ h ^ 5 := by
    refine (exp_sub_taylor_isBigO 5).congr' (Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
    dsimp only; simp [Finset.sum_range_succ, Nat.factorial]
  have hstep_eq : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      amdrkStageOut 1 (explicitTaylorTableau 4) (fun y : ℝ ↦ y) h (Real.exp 0) (Y h) =
        1 + h + h ^ 2 / 2 + h ^ 3 / 6 := by
    filter_upwards [nhdsWithin_le_nhds hY_ev, self_mem_nhdsWithin] with h ⟨_, hYs⟩ hh_ne
    have hY0 : Y h 0 = Real.exp 0 := by
      simpa [amdrkStageMap_apply, explicitTaylorTableau_matrix_apply] using (congrFun hYs 0).symm
    let idL : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    have hid_pow : ∀ k : ℕ, (idL ^ k) (1 : ℝ) = 1 := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih => change (idL ^ k) (idL 1) = 1; exact ih
    have hlin : ∀ k : ℕ, 1 ≤ k → k - 1 ≤ 2 → approxTimeDeriv 1 (fun y : ℝ ↦ y) h k 1 = 1 :=
      fun k hk1 hk2 ↦ by simpa [idL, hid_pow] using approxTimeDeriv_clm 1 idL hh_ne hk1 hk2 (1 : ℝ)
    have h4 : approxTimeDeriv 1 (fun y : ℝ ↦ y) h 4 1 = 0 := by
      rw [approxTimeDeriv_add_two, centeredStencilDeriv_eq_zero_of_lt (by omega : 2 * 1 < 2 + 1)]
    have hval3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    rw [amdrkStageOut_apply, Fin.sum_univ_four]
    simp only [Fin.sum_univ_one, Fin.val_zero, Fin.val_one, Fin.val_two, hval3,
      explicitTaylorTableau_weights_apply, hY0, Real.exp_zero, smul_eq_mul]
    rw [hlin 1 (by omega) (by omega), hlin 2 (by omega) (by omega),
      hlin 3 (by omega) (by omega), h4]
    norm_num [Nat.factorial]; ring
  have hlead : (fun h : ℝ ↦ -(h ^ 4 / 24)) =O[𝓝[≠] (0 : ℝ)] fun h : ℝ ↦ h ^ 5 :=
    ((hY_err.add hex_taylor).mono nhdsWithin_le_nhds).congr'
      (hstep_eq.mono fun h hh ↦ by dsimp only; rw [hh, zero_add]; ring) EventuallyEq.rfl
  have hlead_nhds : (fun h : ℝ ↦ -(h ^ 4 / 24)) =O[𝓝 (0 : ℝ)] fun h : ℝ ↦ h ^ 5 := by
    obtain ⟨C, hC⟩ := hlead.bound
    obtain ⟨s, hs_open, h0s, hs_sub⟩ := mem_nhdsWithin.mp hC
    refine Asymptotics.IsBigO.of_bound (max C 0) ?_
    filter_upwards [hs_open.mem_nhds h0s] with h hh
    rcases eq_or_ne h 0 with rfl | hne
    · simp
    · exact (hs_sub ⟨hh, hne⟩).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _))
  exact not_pow_isBigO_pow_succ 4
    ((hlead_nhds.const_mul_left (-24 : ℝ)).congr' (Eventually.of_forall fun h ↦ by ring)
      EventuallyEq.rfl)

end AMDRKSharpness

/-! ### 2. Concrete Theorem 2 Consistency Instantiations -/

section ConcreteSchemeConsistency

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [ProperSpace E]

/-- Explicit Taylor AMDRK (`explicitTaylorTableau r`) has consistency order `min (2 * p + 1) r` for
`1 ≤ r`. -/
theorem amdrk_explicitTaylor_hasConsistencyOrderOn (p : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    HasAMDRKConsistencyOrderOn E p (explicitTaylorTableau r) (min (2 * p + 1) r) :=
  amdrk_hasConsistencyOrderOn_min (explicitTaylorTableau r)
    (explicitTaylor_hasConsistencyOrderOn E hr)

/-- Optimal-stencil Explicit Taylor AMDRK (`p = r / 2`) achieves full consistency order `r`. -/
theorem amdrk_explicitTaylor_hasConsistencyOrderOn_optimal {r : ℕ} (hr : 1 ≤ r) :
    HasAMDRKConsistencyOrderOn E (r / 2) (explicitTaylorTableau r) r :=
  amdrk_hasConsistencyOrderOn_optimal (explicitTaylorTableau r)
    (explicitTaylor_hasConsistencyOrderOn E hr)

/-- Implicit Taylor AMDRK (`implicitTaylorTableau r`) has consistency order `min (2 * p + 1) r` for
`1 ≤ r`. -/
theorem amdrk_implicitTaylor_hasConsistencyOrderOn (p : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    HasAMDRKConsistencyOrderOn E p (implicitTaylorTableau r) (min (2 * p + 1) r) :=
  amdrk_hasConsistencyOrderOn_min (implicitTaylorTableau r)
    (implicitTaylor_hasConsistencyOrderOn E hr)

/-- Optimal-stencil Implicit Taylor AMDRK (`p = r / 2`) achieves full consistency order `r`. -/
theorem amdrk_implicitTaylor_hasConsistencyOrderOn_optimal {r : ℕ} (hr : 1 ≤ r) :
    HasAMDRKConsistencyOrderOn E (r / 2) (implicitTaylorTableau r) r :=
  amdrk_hasConsistencyOrderOn_optimal (implicitTaylorTableau r)
    (implicitTaylor_hasConsistencyOrderOn E hr)

/-- Hermite–Birkhoff `hbI2DRK4s2` AMDRK has consistency order `min (2 * p + 1) 4`. -/
theorem amdrk_hbI2DRK4s2_hasConsistencyOrderOn (p : ℕ) :
    HasAMDRKConsistencyOrderOn E p hbI2DRK4s2 (min (2 * p + 1) 4) :=
  amdrk_hasConsistencyOrderOn_min hbI2DRK4s2 (hbI2DRK4s2_hasConsistencyOrderOn E)

/-- Optimal-stencil `hbI2DRK4s2` AMDRK (`p = 2`) achieves full consistency order `4`. -/
theorem amdrk_hbI2DRK4s2_hasConsistencyOrderOn_optimal :
    HasAMDRKConsistencyOrderOn E 2 hbI2DRK4s2 4 := by
  simpa using amdrk_hasConsistencyOrderOn_optimal hbI2DRK4s2 (hbI2DRK4s2_hasConsistencyOrderOn E)

/-- Hermite–Birkhoff `hbI2DRK6s3` AMDRK has consistency order `min (2 * p + 1) 6`. -/
theorem amdrk_hbI2DRK6s3_hasConsistencyOrderOn (p : ℕ) :
    HasAMDRKConsistencyOrderOn E p hbI2DRK6s3 (min (2 * p + 1) 6) :=
  amdrk_hasConsistencyOrderOn_min hbI2DRK6s3 (hbI2DRK6s3_hasConsistencyOrderOn E)

/-- Optimal-stencil `hbI2DRK6s3` AMDRK (`p = 3`) achieves full consistency order `6`. -/
theorem amdrk_hbI2DRK6s3_hasConsistencyOrderOn_optimal :
    HasAMDRKConsistencyOrderOn E 3 hbI2DRK6s3 6 := by
  simpa using amdrk_hasConsistencyOrderOn_optimal hbI2DRK6s3 (hbI2DRK6s3_hasConsistencyOrderOn E)

/-- Hermite–Birkhoff `hbI2DRK8s4` AMDRK has consistency order `min (2 * p + 1) 8`. -/
theorem amdrk_hbI2DRK8s4_hasConsistencyOrderOn (p : ℕ) :
    HasAMDRKConsistencyOrderOn E p hbI2DRK8s4 (min (2 * p + 1) 8) :=
  amdrk_hasConsistencyOrderOn_min hbI2DRK8s4 (hbI2DRK8s4_hasConsistencyOrderOn E)

/-- Optimal-stencil `hbI2DRK8s4` AMDRK (`p = 4`) achieves full consistency order `8`. -/
theorem amdrk_hbI2DRK8s4_hasConsistencyOrderOn_optimal :
    HasAMDRKConsistencyOrderOn E 4 hbI2DRK8s4 8 := by
  simpa using amdrk_hasConsistencyOrderOn_optimal hbI2DRK8s4 (hbI2DRK8s4_hasConsistencyOrderOn E)

/-- Hermite–Birkhoff `hbI3DRK6s2` AMDRK has consistency order `min (2 * p + 1) 6`. -/
theorem amdrk_hbI3DRK6s2_hasConsistencyOrderOn (p : ℕ) :
    HasAMDRKConsistencyOrderOn E p hbI3DRK6s2 (min (2 * p + 1) 6) :=
  amdrk_hasConsistencyOrderOn_min hbI3DRK6s2 (hbI3DRK6s2_hasConsistencyOrderOn E)

/-- Optimal-stencil `hbI3DRK6s2` AMDRK (`p = 3`) achieves full consistency order `6`. -/
theorem amdrk_hbI3DRK6s2_hasConsistencyOrderOn_optimal :
    HasAMDRKConsistencyOrderOn E 3 hbI3DRK6s2 6 := by
  simpa using amdrk_hasConsistencyOrderOn_optimal hbI3DRK6s2 (hbI3DRK6s2_hasConsistencyOrderOn E)

/-- Hermite–Birkhoff `hbI3DRK9s3` AMDRK has consistency order `min (2 * p + 1) 9`. -/
theorem amdrk_hbI3DRK9s3_hasConsistencyOrderOn (p : ℕ) :
    HasAMDRKConsistencyOrderOn E p hbI3DRK9s3 (min (2 * p + 1) 9) :=
  amdrk_hasConsistencyOrderOn_min hbI3DRK9s3 (hbI3DRK9s3_hasConsistencyOrderOn E)

/-- Optimal-stencil `hbI3DRK9s3` AMDRK (`p = 4`) achieves full consistency order `9`. -/
theorem amdrk_hbI3DRK9s3_hasConsistencyOrderOn_optimal :
    HasAMDRKConsistencyOrderOn E 4 hbI3DRK9s3 9 := by
  simpa using amdrk_hasConsistencyOrderOn_optimal hbI3DRK9s3 (hbI3DRK9s3_hasConsistencyOrderOn E)

/-- Hermite–Birkhoff `hbI4DRK8s2` AMDRK has consistency order `min (2 * p + 1) 8`. -/
theorem amdrk_hbI4DRK8s2_hasConsistencyOrderOn (p : ℕ) :
    HasAMDRKConsistencyOrderOn E p hbI4DRK8s2 (min (2 * p + 1) 8) :=
  amdrk_hasConsistencyOrderOn_min hbI4DRK8s2 (hbI4DRK8s2_hasConsistencyOrderOn E)

/-- Optimal-stencil `hbI4DRK8s2` AMDRK (`p = 4`) achieves full consistency order `8`. -/
theorem amdrk_hbI4DRK8s2_hasConsistencyOrderOn_optimal :
    HasAMDRKConsistencyOrderOn E 4 hbI4DRK8s2 8 := by
  simpa using amdrk_hasConsistencyOrderOn_optimal hbI4DRK8s2 (hbI4DRK8s2_hasConsistencyOrderOn E)

/-- Strong-Stability Preserving `sspI2DRK3s2` AMDRK has consistency order `min (2 * p + 1) 3`. -/
theorem amdrk_sspI2DRK3s2_hasConsistencyOrderOn (p : ℕ) :
    HasAMDRKConsistencyOrderOn E p sspI2DRK3s2 (min (2 * p + 1) 3) :=
  amdrk_hasConsistencyOrderOn_min sspI2DRK3s2 (sspI2DRK3s2_hasConsistencyOrderOn E)

/-- Optimal-stencil `sspI2DRK3s2` AMDRK (`p = 1`) achieves full consistency order `3`. -/
theorem amdrk_sspI2DRK3s2_hasConsistencyOrderOn_optimal :
    HasAMDRKConsistencyOrderOn E 1 sspI2DRK3s2 3 := by
  simpa using amdrk_hasConsistencyOrderOn_optimal sspI2DRK3s2 (sspI2DRK3s2_hasConsistencyOrderOn E)

end ConcreteSchemeConsistency

end AMDRKSchemeAndConsistency

/-! ### 3. FSMDRK vs. DIMDRK Decoupling and Nonlinear Newton Solver -/

section NonlinearNewtonSolver

section StageResiduals

variable {r s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Full-storage MDRK stage residual `F(Y) = Y - T.stageMap D Δt y₀ Y` on `Fin s → E`. -/
def fsmdrkResidual (T : ExtendedButcherTableau r s) (D : Fin r → E → E) (Δt : ℝ) (y₀ : E)
    (Y : Fin s → E) : Fin s → E := Y - T.stageMap D Δt y₀ Y

theorem fsmdrkResidual_def (T : ExtendedButcherTableau r s) (D : Fin r → E → E) (Δt : ℝ) (y₀ : E) :
    fsmdrkResidual T D Δt y₀ = fun Y ↦ Y - T.stageMap D Δt y₀ Y := rfl

@[simp, grind =] theorem fsmdrkResidual_apply (T : ExtendedButcherTableau r s) (D : Fin r → E → E)
    (Δt : ℝ) (y₀ : E) (Y : Fin s → E) (l : Fin s) :
    fsmdrkResidual T D Δt y₀ Y l =
      Y l - (y₀ + ∑ k : Fin r, Δt ^ (k.1 + 1) • ∑ ν : Fin s, T.matrix k l ν • D k (Y ν)) := rfl

/-- `fsmdrkResidual T D Δt y₀ Y = 0` holds if and only if `T.IsStageSolution D Δt y₀ Y`. -/
theorem fsmdrkResidual_eq_zero_iff {T : ExtendedButcherTableau r s} {D : Fin r → E → E} {Δt : ℝ}
    {y₀ : E} {Y : Fin s → E} : fsmdrkResidual T D Δt y₀ Y = 0 ↔ T.IsStageSolution D Δt y₀ Y := by
  rw [fsmdrkResidual_def, sub_eq_zero, eq_comm, ExtendedButcherTableau.isStageSolution_iff]

/-- Single-stage diagonally implicit MDRK residual for stage `l` given previously computed stages
`Y_prev` (used only for `ν < l`) and unknown stage `yl : E`. -/
def dimdrkStageResidual (T : ExtendedButcherTableau r s) (D : Fin r → E → E) (Δt : ℝ) (y₀ : E)
    (l : Fin s) (Y_prev : Fin s → E) (yl : E) : E :=
  yl - (y₀ + ∑ k : Fin r,
    (Δt ^ (k.1 + 1) • ∑ ν ∈ Finset.univ.filter (· < l), T.matrix k l ν • D k (Y_prev ν) +
      (Δt ^ (k.1 + 1) * T.matrix k l l) • D k yl))

theorem dimdrkStageResidual_def (T : ExtendedButcherTableau r s) (D : Fin r → E → E) (Δt : ℝ)
    (y₀ : E) (l : Fin s) (Y_prev : Fin s → E) : dimdrkStageResidual T D Δt y₀ l Y_prev = fun yl ↦
      yl - (y₀ + ∑ k : Fin r,
        (Δt ^ (k.1 + 1) • ∑ ν ∈ Finset.univ.filter (· < l), T.matrix k l ν • D k (Y_prev ν) +
          (Δt ^ (k.1 + 1) * T.matrix k l l) • D k yl)) := rfl

@[simp, grind =] theorem dimdrkStageResidual_apply (T : ExtendedButcherTableau r s)
    (D : Fin r → E → E) (Δt : ℝ) (y₀ : E) (l : Fin s) (Y_prev : Fin s → E) (yl : E) :
    dimdrkStageResidual T D Δt y₀ l Y_prev yl =
      yl - (y₀ + ∑ k : Fin r,
        (Δt ^ (k.1 + 1) • ∑ ν ∈ Finset.univ.filter (· < l), T.matrix k l ν • D k (Y_prev ν) +
          (Δt ^ (k.1 + 1) * T.matrix k l l) • D k yl)) := rfl

/-- **FSMDRK-to-DIMDRK decoupling**: when `T.IsDiagonallyImplicit`, solving the coupled `s`-stage
full-storage system `fsmdrkResidual T D Δt y₀ Y = 0` is equivalent to solving the `s` sequential
single-stage equations `dimdrkStageResidual T D Δt y₀ l Y (Y l) = 0`. -/
theorem fsmdrkResidual_eq_zero_iff_dimdrk {T : ExtendedButcherTableau r s}
    (hT : T.IsDiagonallyImplicit) {D : Fin r → E → E} {Δt : ℝ} {y₀ : E} {Y : Fin s → E} :
    fsmdrkResidual T D Δt y₀ Y = 0 ↔ ∀ l : Fin s, dimdrkStageResidual T D Δt y₀ l Y (Y l) = 0 := by
  rw [fsmdrkResidual_eq_zero_iff, hT.isStageSolution_iff]
  exact forall_congr' fun l ↦ by rw [dimdrkStageResidual_apply, sub_eq_zero]

end StageResiduals

section NewtonCriteria

variable {X : Type*} [NormedAddCommGroup X]

/-- Residual stopping criteria for Newton's method: absolute residual `< 10^{-nTol}` or
guarded relative residual `‖F Yi‖ / ‖F Y0‖ < 10^{-nTol0}` (with `‖F Y0‖ ≠ 0`). -/
def satisfiesNewtonCriteria (F : X → X) (nTol nTol0 : ℕ) (Y0 Yi : X) : Prop :=
  ‖F Yi‖ < (10 : ℝ) ^ (-(nTol : ℤ)) ∨
    (‖F Y0‖ ≠ 0 ∧ ‖F Yi‖ / ‖F Y0‖ < (10 : ℝ) ^ (-(nTol0 : ℤ)))

theorem satisfiesNewtonCriteria_def (F : X → X) (nTol nTol0 : ℕ) (Y0 Yi : X) :
    satisfiesNewtonCriteria F nTol nTol0 Y0 Yi = (‖F Yi‖ < (10 : ℝ) ^ (-(nTol : ℤ)) ∨
      (‖F Y0‖ ≠ 0 ∧ ‖F Yi‖ / ‖F Y0‖ < (10 : ℝ) ^ (-(nTol0 : ℤ)))) := rfl

@[simp, grind =] theorem satisfiesNewtonCriteria_iff {F : X → X} {nTol nTol0 : ℕ} {Y0 Yi : X} :
    satisfiesNewtonCriteria F nTol nTol0 Y0 Yi ↔ ‖F Yi‖ < (10 : ℝ) ^ (-(nTol : ℤ)) ∨
      (‖F Y0‖ ≠ 0 ∧ ‖F Yi‖ / ‖F Y0‖ < (10 : ℝ) ^ (-(nTol0 : ℤ))) := Iff.rfl

/-- An exact root `F Yi = 0` always satisfies the residual stopping criteria. -/
theorem satisfiesNewtonCriteria_of_eq_zero {F : X → X} (nTol nTol0 : ℕ) (Y0 : X) {Yi : X}
    (hYi : F Yi = 0) : satisfiesNewtonCriteria F nTol nTol0 Y0 Yi := by
  left; rw [hYi, norm_zero]; positivity

private lemma norm_euclideanSpace_eq_sqrt {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ = Real.sqrt (∑ i : ι, (x i) ^ 2) := by
  rw [EuclideanSpace.norm_eq]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]

/-- **Euclidean `ℓ²` characterization of the Newton stopping criteria (`eq:criteria_newton`)**:
on `EuclideanSpace ℝ ι` (`ℝ^M` for single-stage DIMDRK solves or `ℝ^{sM}` for full-storage FSMDRK
solves), `satisfiesNewtonCriteria` is expressed directly in terms of the Euclidean 2-norm
`√(∑ i, (F Y i) ^ 2)`. -/
theorem satisfiesNewtonCriteria_euclideanSpace_iff {ι : Type*} [Fintype ι]
    {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {nTol nTol0 : ℕ} {Y0 Yi : EuclideanSpace ℝ ι} :
    satisfiesNewtonCriteria F nTol nTol0 Y0 Yi ↔
      Real.sqrt (∑ i : ι, (F Yi i) ^ 2) < (10 : ℝ) ^ (-(nTol : ℤ)) ∨
        (Real.sqrt (∑ i : ι, (F Y0 i) ^ 2) ≠ 0 ∧
          Real.sqrt (∑ i : ι, (F Yi i) ^ 2) / Real.sqrt (∑ i : ι, (F Y0 i) ^ 2) <
            (10 : ℝ) ^ (-(nTol0 : ℤ))) := by
  rw [satisfiesNewtonCriteria_iff, norm_euclideanSpace_eq_sqrt (F Yi),
    norm_euclideanSpace_eq_sqrt (F Y0)]

end NewtonCriteria

section NewtonIteration

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Linearized Newton iteration relation `F'(Y) ΔY = -F(Y)` and `Y_next = Y + ΔY`. -/
def IsNewtonStep (F : X → X) (Y ΔY Y_next : X) : Prop := fderiv ℝ F Y ΔY = -F Y ∧ Y_next = Y + ΔY

theorem isNewtonStep_def (F : X → X) (Y ΔY Y_next : X) :
    IsNewtonStep F Y ΔY Y_next = (fderiv ℝ F Y ΔY = -F Y ∧ Y_next = Y + ΔY) := rfl

@[simp, grind =] theorem isNewtonStep_iff {F : X → X} {Y ΔY Y_next : X} :
    IsNewtonStep F Y ΔY Y_next ↔ fderiv ℝ F Y ΔY = -F Y ∧ Y_next = Y + ΔY := Iff.rfl

/-- Explicit Newton update `Y - (J⁻¹)(F Y)` given an invertible Jacobian `J : X ≃L[ℝ] X`. -/
def newtonStep (F : X → X) (J : X ≃L[ℝ] X) (Y : X) : X := Y - J.symm (F Y)

theorem newtonStep_def (F : X → X) (J : X ≃L[ℝ] X) : newtonStep F J = fun Y ↦ Y - J.symm (F Y) :=
  rfl

@[simp, grind =] theorem newtonStep_apply (F : X → X) (J : X ≃L[ℝ] X) (Y : X) :
    newtonStep F J Y = Y - J.symm (F Y) := rfl

/-- When `J.toContinuousLinearMap = fderiv ℝ F Y`, `newtonStep F J Y` satisfies `IsNewtonStep`. -/
theorem isNewtonStep_newtonStep {F : X → X} {J : X ≃L[ℝ] X} {Y : X}
    (hJ : J.toContinuousLinearMap = fderiv ℝ F Y) :
    IsNewtonStep F Y (-J.symm (F Y)) (newtonStep F J Y) := by
  refine ⟨?_, by rw [newtonStep_apply, sub_eq_add_neg]⟩
  rw [← hJ, map_neg]; exact congrArg Neg.neg (J.apply_symm_apply (F Y))

/-- **Local quadratic convergence of Newton's method on Banach spaces**: if `F(Y*) = 0`, `F` is `C²`
with `‖iteratedFDeriv ℝ 2 F z‖ ≤ M₂` on `closedBall Y* R`, `Y ∈ closedBall Y* R`, and
`fderiv ℝ F Y` is given by an invertible `J : X ≃L[ℝ] X` with `‖J.symm.toContinuousLinearMap‖ ≤ B`,
then every Newton update `Y_next` satisfies `‖Y_next - Y*‖ ≤ (B * M₂ / 2) * ‖Y - Y*‖ ^ 2`. -/
theorem newtonStep_quadratic_convergence [CompleteSpace X] {F : X → X} {Ystar Y ΔY Y_next : X}
    {R M₂ B : ℝ} {J : X ≃L[ℝ] X}
    (hroot : F Ystar = 0) (hF : ContDiff ℝ 2 F) (hR : 0 ≤ R)
    (hY : Y ∈ Metric.closedBall Ystar R)
    (hM₂ : ∀ z ∈ Metric.closedBall Ystar R, ‖iteratedFDeriv ℝ 2 F z‖ ≤ M₂)
    (hJ : J.toContinuousLinearMap = fderiv ℝ F Y)
    (hB : ‖J.symm.toContinuousLinearMap‖ ≤ B)
    (hstep : IsNewtonStep F Y ΔY Y_next) :
    ‖Y_next - Ystar‖ ≤ (B * M₂ / 2) * ‖Y - Ystar‖ ^ 2 := by
  have hB_nn : 0 ≤ B := (norm_nonneg _).trans hB
  have hJ_err : J (Y_next - Ystar) = fderiv ℝ F Y (Y - Ystar) - F Y := by
    have hJ_apply : ∀ v : X, J v = fderiv ℝ F Y v := fun v ↦ congrFun (congrArg DFunLike.coe hJ) v
    rw [hstep.2, add_sub_right_comm, map_add, hJ_apply (Y - Ystar), hJ_apply ΔY, hstep.1]; abel
  have herr_eq : Y_next - Ystar = J.symm (fderiv ℝ F Y (Y - Ystar) - F Y) := by
    rw [← hJ_err, J.symm_apply_apply]
  set v : X := Ystar - Y
  let γ : ℝ → X := fun t ↦ F (Y + t • v)
  have hγ_cd : ContDiff ℝ 2 γ := hF.comp (contDiff_const.add (contDiff_id.smul_const v))
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, Y + t • v ∈ Metric.closedBall Ystar R := fun t ht ↦ by
    have hconv := (convex_closedBall Ystar R) hY (Metric.mem_closedBall_self hR)
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    rwa [show (1 - t) • Y + t • Ystar = Y + t • v by dsimp only [v]; module] at hconv
  have hγ_deriv1 : deriv γ = fun t ↦ fderiv ℝ F (Y + t • v) v := funext fun t ↦
    ((hF.differentiable two_ne_zero (Y + t • v)).hasFDerivAt.comp_hasDerivAt t
      (by simpa using ((hasDerivAt_id t).smul_const v).const_add Y)).deriv
  have hγ_d2 : ∀ t : ℝ, iteratedDeriv 2 γ t = fderiv ℝ (fderiv ℝ F) (Y + t • v) v v := fun t ↦ by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hγ_deriv1]
    have hF' : DifferentiableAt ℝ (fderiv ℝ F) (Y + t • v) :=
      (hF.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiable one_ne_zero (Y + t • v)
    have hlin : HasDerivAt (fun s : ℝ ↦ Y + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add Y
    simpa [ContinuousLinearMap.comp_apply] using
      ((hF'.hasFDerivAt.comp_hasDerivAt t hlin).clm_apply (hasDerivAt_const t v)).deriv
  have hγ_d2_norm : ∀ t ∈ Set.uIcc (0 : ℝ) 1, ‖iteratedDeriv 2 γ t‖ ≤ M₂ * ‖v‖ ^ 2 := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [hγ_d2 t, show fderiv ℝ (fderiv ℝ F) (Y + t • v) v v =
      iteratedFDeriv ℝ 2 F (Y + t • v) ![v, v] by rw [iteratedFDeriv_two_apply]; rfl]
    have hle := ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ 2 F (Y + t • v)) ![v, v]
    have hprod : (∏ i : Fin 2, ‖(![v, v] : Fin 2 → X) i‖) = ‖v‖ ^ 2 := by
      rw [Fin.prod_univ_two]; simp [sq]
    rw [hprod] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right (hM₂ _ (hγ_mem t ht)) (sq_nonneg _))
  have htay := norm_sub_taylorWithinEval_univ_le (N := 1) (K := M₂ * ‖v‖ ^ 2) (t := 1)
    hγ_cd hγ_d2_norm
  have htay_eval : taylorWithinEval γ 1 univ 0 1 = F Y + fderiv ℝ F Y v := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [iteratedDerivWithin_univ, sub_zero, pow_zero, pow_one, Nat.factorial_zero,
      Nat.factorial_one, Nat.cast_one, inv_one, mul_one, one_smul, iteratedDeriv_zero,
      iteratedDeriv_one, hγ_deriv1, γ, zero_smul, add_zero]
  have hdiff_eq : γ 1 - taylorWithinEval γ 1 univ 0 1 = fderiv ℝ F Y (Y - Ystar) - F Y := by
    rw [show γ 1 = 0 by dsimp only [γ, v]; simp [hroot], htay_eval, zero_sub,
      show v = -(Y - Ystar) by dsimp only [v]; abel, map_neg]; abel
  rw [hdiff_eq, abs_one, one_pow, mul_one, Nat.factorial_two, Nat.cast_ofNat,
    norm_sub_rev Ystar Y] at htay
  rw [herr_eq]
  calc
    ‖J.symm (fderiv ℝ F Y (Y - Ystar) - F Y)‖
        ≤ ‖J.symm.toContinuousLinearMap‖ * ‖fderiv ℝ F Y (Y - Ystar) - F Y‖ :=
          J.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ B * (M₂ * ‖Y - Ystar‖ ^ 2 / 2) := mul_le_mul hB htay (norm_nonneg _) hB_nn
    _ = (B * M₂ / 2) * ‖Y - Ystar‖ ^ 2 := by ring

end NewtonIteration

end NonlinearNewtonSolver

end Papers.arxiv_2302_02882
