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

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_1803_08386.FundamentalMatrix

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Observability Gramian, Nonlinear Integral Operator, and Fixed-Point Operator

System-specialized fundamental matrix $\Phi(t, s)$, observability Gramian
$\Psi(t; t_0, y, u)$ (2.9), nonlinear forcing operator $\Xi(t; t_0, y, d, u)$ (2.10),
initial-state recovery formula (2.15), fixed-point operator
$\mathcal{F}_T(t; t_0, y, z, u)$ (2.16), and trajectory fixed-point identity (2.17).

## Main declarations

* `supNormOn`: supremum norm $\|g\|_{[a, b]} := \sup_{s \in [a, b]} \|g(s)\|$.
* `sysFundamentalMatrix`, `sysVariationOfConstants_eq`: system-specialized fundamental matrix
  $\Phi(t, s)$ and variation-of-constants identity (2.13).
* `gramianPsi`, `gramianPsi_posSemidef`: observability Gramian $\Psi(t; t_0, y, u)$ (2.9).
* `nonlinearOpXi`: nonlinear forcing operator $\Xi(t; t_0, y, d, u)$ (2.10).
* `fixedPointOp`, `initialState_eq_gramianPsi_inv_sub`, `fixedPointOp_self_eq`: fixed-point
  operator (2.16), initial-state identity (2.15), and trajectory fixed-point identity (2.17).

## Source correspondence

* `Observability_and_State_Estimation_for_a_Class_of_Nonlinear_Systems.tex` (`arXiv:1803.08386v1`):
  Section II, equations (2.8)–(2.10) and (2.13)–(2.17).

## Formalization Notes

* Equation (2.15) prints $x_\varepsilon$ in place of $x$ inside $\Xi(t; t_0, y, x, u)$.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Matrix Topology

namespace Papers.arxiv_1803_08386

attribute [local instance] Matrix.instL2OpNormedAddCommGroup Matrix.instL2OpNormedRing
  Matrix.instL2OpNormedSpace Matrix.instL2OpNormedAlgebra

/-! ### Interval Supremum Norm and Linear Helpers -/

section SupNorm

/-- Supremum norm `‖g‖_{[a, b]} := sup_{s ∈ [a, b]} ‖g(s)‖` on a compact interval `[a, b]`. -/
noncomputable def supNormOn {E : Type*} [NormedAddCommGroup E]
    (g : ℝ → E) (a b : ℝ) : ℝ :=
  ⨆ s : Icc a b, ‖g s‖

theorem supNormOn_def {E : Type*} [NormedAddCommGroup E]
    (g : ℝ → E) (a b : ℝ) :
    supNormOn g a b = ⨆ s : Icc a b, ‖g s‖ := rfl

private lemma bddAbove_range_norm_Icc {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {a b : ℝ} (hg : ContinuousOn g (Icc a b)) :
    BddAbove (Set.range fun s : Icc a b ↦ ‖g s‖) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  exact ⟨C, by rintro _ ⟨s, rfl⟩; exact hC s s.2⟩

/-- Pointwise norm bound by `supNormOn` on `[a, b]`. -/
theorem norm_le_supNormOn {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {a b s : ℝ} (hg : ContinuousOn g (Icc a b)) (hs : s ∈ Icc a b) :
    ‖g s‖ ≤ supNormOn g a b :=
  le_ciSup (bddAbove_range_norm_Icc hg) ⟨s, hs⟩

/-- Nonnegativity of `supNormOn` on a nonempty compact interval `[a, b]`. -/
theorem supNormOn_nonneg {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} (a b : ℝ) (hg : ContinuousOn g (Icc a b)) (hab : a ≤ b) :
    0 ≤ supNormOn g a b :=
  (norm_nonneg (g a)).trans (norm_le_supNormOn hg (left_mem_Icc.mpr hab))

/-- Upper bound for `supNormOn` from a uniform pointwise bound on `[a, b]`. -/
theorem supNormOn_le {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} (a b : ℝ) {M : ℝ} (hM : 0 ≤ M) (hle : ∀ s ∈ Icc a b, ‖g s‖ ≤ M) :
    supNormOn g a b ≤ M :=
  Real.iSup_le (fun s ↦ hle s s.2) hM

/-- Monotonicity of `supNormOn` under shrinking the right endpoint. -/
theorem supNormOn_mono_right {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} (a b c : ℝ) (hg : ContinuousOn g (Icc a c)) (hab : a ≤ b) (hbc : b ≤ c) :
    supNormOn g a b ≤ supNormOn g a c :=
  supNormOn_le a b (supNormOn_nonneg a c hg (hab.trans hbc))
    fun _ hs ↦ norm_le_supNormOn hg (Icc_subset_Icc_right hbc hs)

/-- Triangle inequality for `supNormOn` under addition. -/
theorem supNormOn_add_le {E : Type*} [NormedAddCommGroup E]
    {g₁ g₂ : ℝ → E} (a b : ℝ)
    (hg₁ : ContinuousOn g₁ (Icc a b)) (hg₂ : ContinuousOn g₂ (Icc a b)) (hab : a ≤ b) :
    supNormOn (fun s ↦ g₁ s + g₂ s) a b ≤ supNormOn g₁ a b + supNormOn g₂ a b :=
  supNormOn_le a b (add_nonneg (supNormOn_nonneg a b hg₁ hab) (supNormOn_nonneg a b hg₂ hab))
    fun _ hs ↦ (norm_add_le _ _).trans
      (add_le_add (norm_le_supNormOn hg₁ hs) (norm_le_supNormOn hg₂ hs))

/-- Triangle inequality for `supNormOn` under subtraction. -/
theorem supNormOn_sub_le {E : Type*} [NormedAddCommGroup E]
    {g₁ g₂ : ℝ → E} (a b : ℝ)
    (hg₁ : ContinuousOn g₁ (Icc a b)) (hg₂ : ContinuousOn g₂ (Icc a b)) (hab : a ≤ b) :
    supNormOn (fun s ↦ g₁ s - g₂ s) a b ≤ supNormOn g₁ a b + supNormOn g₂ a b := by
  have h := supNormOn_add_le a b hg₁ hg₂.neg hab
  simpa only [Pi.neg_apply, sub_eq_add_neg, supNormOn_def, norm_neg] using h

/-- Associativity of matrix multiplication with `Matrix.toEuclideanLin`. -/
theorem toEuclideanLin_mul_apply {p q r : ℕ}
    (A : Matrix (Fin p) (Fin q) ℝ) (B : Matrix (Fin q) (Fin r) ℝ)
    (v : EuclideanSpace ℝ (Fin r)) :
    Matrix.toEuclideanLin (A * B) v =
      Matrix.toEuclideanLin A (Matrix.toEuclideanLin B v) := by
  ext i
  exact (congrFun (Matrix.mulVec_mulVec v.ofLp A B) i).symm

private lemma toEuclideanLin_one {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ) v = v := by
  rw [← Matrix.toEuclideanCLM_apply, map_one, one_apply_eq_self]

/-- Operator-norm inequality `‖A v‖ ≤ ‖A‖ * ‖v‖` for `Matrix.toEuclideanLin`. -/
theorem norm_toEuclideanLin_le {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (v : EuclideanSpace ℝ (Fin q)) :
    ‖Matrix.toEuclideanLin A v‖ ≤ ‖A‖ * ‖v‖ := by
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.le_opNorm
    ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A) v

private lemma aestronglyMeasurable_matrix_mul {p q r : ℕ} {μ : Measure ℝ}
    {A : ℝ → Matrix (Fin p) (Fin q) ℝ} {B : ℝ → Matrix (Fin q) (Fin r) ℝ}
    (hA : AEStronglyMeasurable A μ) (hB : AEStronglyMeasurable B μ) :
    AEStronglyMeasurable (fun s ↦ A s * B s) μ :=
  (continuous_fst.matrix_mul continuous_snd).comp_aestronglyMeasurable (hA.prodMk hB)

/-- Bochner integrability of `s ↦ M(s) g(s)` on `[a, b]` from a.e. uniform bounds. -/
theorem integrableOn_toEuclideanLin_of_ae_bound {n : ℕ}
    {M : ℝ → Matrix (Fin n) (Fin n) ℝ} {g : ℝ → EuclideanSpace ℝ (Fin n)}
    {a b B Cg : ℝ} (hB : 0 ≤ B)
    (hM_meas : AEStronglyMeasurable M (volume.restrict (Icc a b)))
    (hM_bound : ∀ᵐ s ∂volume.restrict (Icc a b), ‖M s‖ ≤ B)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Icc a b)))
    (hg_bound : ∀ᵐ s ∂volume.restrict (Icc a b), ‖g s‖ ≤ Cg) :
    IntegrableOn (fun s ↦ Matrix.toEuclideanLin (M s) (g s)) (Icc a b) := by
  have hCLM := (Matrix.continuous_toEuclideanCLM (ι := Fin n) (𝕜 := ℝ)).comp_aestronglyMeasurable
    hM_meas
  refine (integrableOn_const (C := B * Cg) (hs := measure_Icc_lt_top.ne)).mono'
    (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (hCLM.prodMk hg_meas)) ?_
  filter_upwards [hM_bound, hg_bound] with s hsM hsg
  exact (norm_toEuclideanLin_le _ _).trans (mul_le_mul hsM hsg (norm_nonneg _) hB)

/-- Bochner integrability of `s ↦ M(s) g(s)` on `[a, b]` when `M` is continuous and `g` is
integrable. -/
theorem integrableOn_toEuclideanLin_of_cont {n : ℕ}
    {M : ℝ → Matrix (Fin n) (Fin n) ℝ} {g : ℝ → EuclideanSpace ℝ (Fin n)}
    {a b : ℝ} (hM : ContinuousOn M (Icc a b)) (hg : IntegrableOn g (Icc a b)) :
    IntegrableOn (fun s ↦ Matrix.toEuclideanLin (M s) (g s)) (Icc a b) := by
  have hCLM := (Matrix.continuous_toEuclideanCLM (ι := Fin n) (𝕜 := ℝ)).comp_continuousOn hM
  obtain ⟨CM, hCM⟩ := isCompact_Icc.exists_bound_of_continuousOn hCLM
  refine (hg.norm.mul_const (max CM 0)).mono'
    (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      ((hCLM.aestronglyMeasurable measurableSet_Icc).prodMk hg.1)) ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards with s hs
  rw [← Matrix.toEuclideanCLM_apply]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    ((mul_le_mul_of_nonneg_right ((hCM s hs).trans (le_max_left CM 0))
      (norm_nonneg _)).trans_eq (mul_comm _ _))

private lemma isBoundedMeasurableOn_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {a b : ℝ} (hg : ContinuousOn g (Icc a b)) :
    IsBoundedMeasurableOn g a b :=
  ⟨hg.aestronglyMeasurable measurableSet_Icc,
    by obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
       exact ⟨C, ae_restrict_of_forall_mem measurableSet_Icc hC⟩⟩

/-- Bochner integrability of `s ↦ f(s, y(s), z(s), u(s))` on `[a, b]` for continuous `z`. -/
theorem integrableOn_f_of_cont {n m k : ℕ}
    {sys : NonlinearControlSystem n m k} (hreg : IsCaratheodoryRegular sys)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {y : ℝ → EuclideanSpace ℝ (Fin k)} {z : ℝ → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : IsBoundedMeasurableOn y a b) (hz : ContinuousOn z (Icc a b))
    (hu : IsBoundedMeasurableOn u a b) :
    IntegrableOn (fun s ↦ sys.f s (y s) (z s) (u s)) (Icc a b) :=
  hreg.integrableOn_f_comp ha hab hy (isBoundedMeasurableOn_of_continuousOn hz) hu

/-- Restriction of `IntegrableOn` on `[a, b]` to `IntervalIntegrable` on `a..t` for `t ∈ [a, b]`. -/
theorem intervalIntegrable_of_integrableOn_sub {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {a b t : ℝ} (hg : IntegrableOn g (Icc a b)) (ht : t ∈ Icc a b) :
    IntervalIntegrable g volume a t :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    (hg.mono_set (Icc_subset_Icc_right ht.2))

/-- Continuity of the primitive `t ↦ ∫ s in a..t, g s` on `[a, b]`. -/
theorem continuousOn_primitive_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hg : IntegrableOn g (Icc a b)) :
    ContinuousOn (fun t ↦ ∫ s in a..t, g s) (Icc a b) := by
  have h := intervalIntegral.continuousOn_primitive_interval'
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hg) left_mem_uIcc
  rwa [uIcc_of_le hab] at h

private lemma intervalIntegrable_toEuclideanLin_const {p q : ℕ}
    {M : ℝ → Matrix (Fin p) (Fin q) ℝ} {a b : ℝ}
    (hM : IntervalIntegrable M volume a b) (v : EuclideanSpace ℝ (Fin q)) :
    IntervalIntegrable (fun s ↦ Matrix.toEuclideanLin (M s) v) volume a b := by
  let L : Matrix (Fin p) (Fin q) ℝ →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ Matrix.toEuclideanLin A v
        map_add' := fun A B ↦ by simp [map_add]
        map_smul' := fun c A ↦ by simp [map_smul] }
  exact ⟨L.integrable_comp hM.1, L.integrable_comp hM.2⟩

private lemma intervalIntegral_toEuclideanLin_const {p q : ℕ}
    {M : ℝ → Matrix (Fin p) (Fin q) ℝ} {a b : ℝ}
    (hM : IntervalIntegrable M volume a b) (v : EuclideanSpace ℝ (Fin q)) :
    Matrix.toEuclideanLin (∫ s in a..b, M s) v =
      ∫ s in a..b, Matrix.toEuclideanLin (M s) v := by
  let L : Matrix (Fin p) (Fin q) ℝ →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ Matrix.toEuclideanLin A v
        map_add' := fun A B ↦ by simp [map_add]
        map_smul' := fun c A ↦ by simp [map_smul] }
  exact (L.intervalIntegral_comp_comm hM).symm

end SupNorm

/-! ### System-Specialized Fundamental Matrix -/

section SysFundamentalMatrix

/-- Fundamental matrix solution `Φ(t, s)` of `∂_t Φ(t, s) = A(t, y(t), u(t)) Φ(t, s)` with
`Φ(s, s) = I_n` on `[t₀, τ]` for a `NonlinearControlSystem` (equation (2.8)). -/
noncomputable def sysFundamentalMatrix {n m k : ℕ}
    (sys : NonlinearControlSystem n m k) (hreg : IsCaratheodoryRegular sys)
    {t₀ τ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀τ : t₀ ≤ τ)
    {y : ℝ → EuclideanSpace ℝ (Fin k)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : IsBoundedMeasurableOn y t₀ τ) (hu : IsBoundedMeasurableOn u t₀ τ)
    (t s : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fundamentalMatrix (fun r ↦ sys.A r (y r) (u r)) t₀ τ ht₀τ
    (hreg.aestronglyMeasurable_A_comp ht₀ hy.1 hu.1)
    ((hreg.exists_bound_A_C_comp ht₀ ht₀τ hy hu).choose_spec.2.2.2.mono fun _ h ↦ h.1) t s

theorem sysFundamentalMatrix_def {n m k : ℕ}
    (sys : NonlinearControlSystem n m k) (hreg : IsCaratheodoryRegular sys)
    {t₀ τ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀τ : t₀ ≤ τ)
    {y : ℝ → EuclideanSpace ℝ (Fin k)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : IsBoundedMeasurableOn y t₀ τ) (hu : IsBoundedMeasurableOn u t₀ τ) (t s : ℝ) :
    sysFundamentalMatrix sys hreg ht₀ ht₀τ hy hu t s =
      fundamentalMatrix (fun r ↦ sys.A r (y r) (u r)) t₀ τ ht₀τ
        (hreg.aestronglyMeasurable_A_comp ht₀ hy.1 hu.1)
        ((hreg.exists_bound_A_C_comp ht₀ ht₀τ hy hu).choose_spec.2.2.2.mono fun _ h ↦ h.1) t s :=
  rfl

/-- Initial condition `Φ(s, s) = I_n` for `sysFundamentalMatrix`. -/
@[simp]
theorem sysFundamentalMatrix_self {n m k : ℕ}
    (sys : NonlinearControlSystem n m k) (hreg : IsCaratheodoryRegular sys)
    {t₀ τ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀τ : t₀ ≤ τ)
    {y : ℝ → EuclideanSpace ℝ (Fin k)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : IsBoundedMeasurableOn y t₀ τ) (hu : IsBoundedMeasurableOn u t₀ τ) (s : ℝ) :
    sysFundamentalMatrix sys hreg ht₀ ht₀τ hy hu s s = 1 := by
  rw [sysFundamentalMatrix_def]; exact fundamentalMatrix_self _ _ _ _ _ _ s

/-- Semigroup/cocycle identity `Φ(t, r) * Φ(r, s) = Φ(t, s)` on `[t₀, τ]`. -/
theorem sysFundamentalMatrix_mul_sysFundamentalMatrix {n m k : ℕ}
    (sys : NonlinearControlSystem n m k) (hreg : IsCaratheodoryRegular sys)
    {t₀ τ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀τ : t₀ ≤ τ)
    {y : ℝ → EuclideanSpace ℝ (Fin k)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : IsBoundedMeasurableOn y t₀ τ) (hu : IsBoundedMeasurableOn u t₀ τ)
    {t r s : ℝ} (ht : t ∈ Icc t₀ τ) (hr : r ∈ Icc t₀ τ) (hs : s ∈ Icc t₀ τ) :
    sysFundamentalMatrix sys hreg ht₀ ht₀τ hy hu t r *
      sysFundamentalMatrix sys hreg ht₀ ht₀τ hy hu r s =
    sysFundamentalMatrix sys hreg ht₀ ht₀τ hy hu t s := by
  rw [sysFundamentalMatrix_def]; exact fundamentalMatrix_mul_fundamentalMatrix _ _ _ _ _ _ ht hr hs

/-- Invertibility identity `Φ(t, s) * Φ(s, t) = I_n` on `[t₀, τ]`. -/
theorem sysFundamentalMatrix_mul_inv {n m k : ℕ}
    (sys : NonlinearControlSystem n m k) (hreg : IsCaratheodoryRegular sys)
    {t₀ τ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀τ : t₀ ≤ τ)
    {y : ℝ → EuclideanSpace ℝ (Fin k)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : IsBoundedMeasurableOn y t₀ τ) (hu : IsBoundedMeasurableOn u t₀ τ)
    {t s : ℝ} (ht : t ∈ Icc t₀ τ) (hs : s ∈ Icc t₀ τ) :
    sysFundamentalMatrix sys hreg ht₀ ht₀τ hy hu t s *
      sysFundamentalMatrix sys hreg ht₀ ht₀τ hy hu s t = 1 := by
  rw [sysFundamentalMatrix_def]; exact fundamentalMatrix_mul_inv _ _ _ _ _ _ ht hs

/-- Continuity of `t ↦ Φ(t, s)` on `[t₀, τ]`. -/
theorem continuousOn_sysFundamentalMatrix {n m k : ℕ}
    (sys : NonlinearControlSystem n m k) (hreg : IsCaratheodoryRegular sys)
    {t₀ τ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀τ : t₀ ≤ τ)
    {y : ℝ → EuclideanSpace ℝ (Fin k)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : IsBoundedMeasurableOn y t₀ τ) (hu : IsBoundedMeasurableOn u t₀ τ)
    {s : ℝ} (hs : s ∈ Icc t₀ τ) :
    ContinuousOn (fun t ↦ sysFundamentalMatrix sys hreg ht₀ ht₀τ hy hu t s) (Icc t₀ τ) := by
  simp only [sysFundamentalMatrix_def]; exact continuousOn_fundamentalMatrix _ _ _ _ _ _ hs

/-- Continuity of `s ↦ Φ(t, s)` on `[t₀, τ]`. -/
theorem continuousOn_sysFundamentalMatrix_right {n m k : ℕ}
    (sys : NonlinearControlSystem n m k) (hreg : IsCaratheodoryRegular sys)
    {t₀ τ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀τ : t₀ ≤ τ)
    {y : ℝ → EuclideanSpace ℝ (Fin k)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : IsBoundedMeasurableOn y t₀ τ) (hu : IsBoundedMeasurableOn u t₀ τ)
    {t : ℝ} (ht : t ∈ Icc t₀ τ) :
    ContinuousOn (fun s ↦ sysFundamentalMatrix sys hreg ht₀ ht₀τ hy hu t s) (Icc t₀ τ) := by
  simp only [sysFundamentalMatrix_def]; exact continuousOn_fundamentalMatrix_right _ _ _ _ _ _ ht

/-- Uniform exponential operator-norm bound `‖Φ(t, s)‖ ≤ exp (B * |t - s|)` on `[t₀, τ]`. -/
theorem norm_sysFundamentalMatrix_le {n m k : ℕ}
    (sys : NonlinearControlSystem n m k) (hreg : IsCaratheodoryRegular sys)
    {t₀ τ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀τ : t₀ ≤ τ)
    {y : ℝ → EuclideanSpace ℝ (Fin k)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : IsBoundedMeasurableOn y t₀ τ) (hu : IsBoundedMeasurableOn u t₀ τ) :
    ∃ B > 0, ∀ t ∈ Icc t₀ τ, ∀ s ∈ Icc t₀ τ,
      ‖sysFundamentalMatrix sys hreg ht₀ ht₀τ hy hu t s‖ ≤ Real.exp (B * |t - s|) := by
  have hex := hreg.exists_bound_A_C_comp ht₀ ht₀τ hy hu
  refine ⟨hex.choose, hex.choose_spec.1, fun t ht s hs ↦ ?_⟩
  rw [sysFundamentalMatrix_def]
  exact (norm_fundamentalMatrix_le _ t₀ τ ht₀τ _ _ ht hs).trans_eq
    (by rw [max_eq_left (le_of_lt hex.choose_spec.1)])

/-- Congruence of `sysFundamentalMatrix` under a.e.-equal outputs and inputs on `[t₀, τ]`. -/
theorem sysFundamentalMatrix_congr_ae {n m k : ℕ}
    (sys : NonlinearControlSystem n m k) (hreg : IsCaratheodoryRegular sys)
    {t₀ τ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀τ : t₀ ≤ τ)
    {y₁ y₂ : ℝ → EuclideanSpace ℝ (Fin k)} {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy₁ : IsBoundedMeasurableOn y₁ t₀ τ) (hu₁ : IsBoundedMeasurableOn u₁ t₀ τ)
    (hy₂ : IsBoundedMeasurableOn y₂ t₀ τ) (hu₂ : IsBoundedMeasurableOn u₂ t₀ τ)
    (hy_ae : ∀ᵐ r ∂volume.restrict (Icc t₀ τ), y₁ r = y₂ r)
    (hu_ae : ∀ᵐ r ∂volume.restrict (Icc t₀ τ), u₁ r = u₂ r)
    {t s : ℝ} (ht : t ∈ Icc t₀ τ) (hs : s ∈ Icc t₀ τ) :
    sysFundamentalMatrix sys hreg ht₀ ht₀τ hy₁ hu₁ t s =
      sysFundamentalMatrix sys hreg ht₀ ht₀τ hy₂ hu₂ t s := by
  rw [sysFundamentalMatrix_def, sysFundamentalMatrix_def]
  refine fundamentalMatrix_congr_ae ht₀τ _ _ _ _ ?_ ht hs
  filter_upwards [hy_ae, hu_ae] with r hyr hur
  rw [hyr, hur]

/-- Variation-of-constants formula (equation (2.13)) for `sysFundamentalMatrix`. -/
theorem sysVariationOfConstants_eq {n m k : ℕ}
    (sys : NonlinearControlSystem n m k) (hreg : IsCaratheodoryRegular sys)
    {t₀ τ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀τ : t₀ ≤ τ)
    {y : ℝ → EuclideanSpace ℝ (Fin k)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : IsBoundedMeasurableOn y t₀ τ) (hu : IsBoundedMeasurableOn u t₀ τ)
    {z g : ℝ → EuclideanSpace ℝ (Fin n)}
    (hz : ContinuousOn z (Icc t₀ τ)) (hg : IntegrableOn g (Icc t₀ τ))
    (hsol : ∀ t ∈ Icc t₀ τ,
      z t = z t₀ + ∫ r in t₀..t, (Matrix.toEuclideanLin (sys.A r (y r) (u r)) (z r) + g r)) :
    ∀ t ∈ Icc t₀ τ,
      z t =
        Matrix.toEuclideanLin
          (sysFundamentalMatrix sys hreg ht₀ ht₀τ hy hu t t₀) (z t₀) +
        ∫ s in t₀..t,
          Matrix.toEuclideanLin
            (sysFundamentalMatrix sys hreg ht₀ ht₀τ hy hu t s) (g s) := by
  simp only [sysFundamentalMatrix_def]
  exact variationOfConstants_eq _ t₀ τ ht₀τ
    (hreg.aestronglyMeasurable_A_comp ht₀ hy.1 hu.1)
    ((hreg.exists_bound_A_C_comp ht₀ ht₀τ hy hu).choose_spec.2.2.2.mono fun _ h ↦ h.1)
    hz hg hsol

end SysFundamentalMatrix

/-! ### Observability Gramian and Nonlinear Forcing Operator (eqs. 2.9–2.10) -/

section GramianAndXi

private noncomputable def gramianIntegrand {n m k : ℕ}
    (sys : NonlinearControlSystem n m k) (hreg : IsCaratheodoryRegular sys)
    {t₀ τ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀τ : t₀ ≤ τ)
    {y : ℝ → EuclideanSpace ℝ (Fin k)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : IsBoundedMeasurableOn y t₀ τ) (hu : IsBoundedMeasurableOn u t₀ τ)
    (s : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (sysFundamentalMatrix sys hreg ht₀ ht₀τ hy hu s t₀)ᵀ *
    (sys.C s (u s))ᵀ * sys.C s (u s) *
    sysFundamentalMatrix sys hreg ht₀ ht₀τ hy hu s t₀

private lemma integrableOn_matrix_mul_of_ae_bound {p q r : ℕ}
    {A : ℝ → Matrix (Fin p) (Fin q) ℝ} {B : ℝ → Matrix (Fin q) (Fin r) ℝ}
    {a b CA CB : ℝ} (hCA : 0 ≤ CA)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hA_bound : ∀ᵐ s ∂volume.restrict (Icc a b), ‖A s‖ ≤ CA)
    (hB_meas : AEStronglyMeasurable B (volume.restrict (Icc a b)))
    (hB_bound : ∀ᵐ s ∂volume.restrict (Icc a b), ‖B s‖ ≤ CB) :
    IntegrableOn (fun s ↦ A s * B s) (Icc a b) := by
  refine (integrableOn_const (C := CA * CB) (hs := measure_Icc_lt_top.ne)).mono'
    (aestronglyMeasurable_matrix_mul hA_meas hB_meas) ?_
  filter_upwards [hA_bound, hB_bound] with s hsA hsB
  exact (Matrix.l2_opNorm_mul (A s) (B s)).trans (mul_le_mul hsA hsB (norm_nonneg (B s)) hCA)

private lemma integrableOn_gramianIntegrand {n m k : ℕ}
    (sys : NonlinearControlSystem n m k) (hreg : IsCaratheodoryRegular sys)
    {t₀ τ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀τ : t₀ ≤ τ)
    {y : ℝ → EuclideanSpace ℝ (Fin k)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : IsBoundedMeasurableOn y t₀ τ) (hu : IsBoundedMeasurableOn u t₀ τ) :
    IntegrableOn (gramianIntegrand sys hreg ht₀ ht₀τ hy hu) (Icc t₀ τ) := by
  have hΦ₀_cont := continuousOn_sysFundamentalMatrix sys hreg ht₀ ht₀τ hy hu
    (left_mem_Icc.mpr ht₀τ)
  obtain ⟨CΦ, hCΦ⟩ := isCompact_Icc.exists_bound_of_continuousOn hΦ₀_cont
  have hC_meas := hreg.aestronglyMeasurable_C_comp ht₀ hu.1
  have hΦ₀_meas :
      AEStronglyMeasurable (fun t ↦ sysFundamentalMatrix sys hreg ht₀ ht₀τ hy hu t t₀)
        (volume.restrict (Icc t₀ τ)) :=
    hΦ₀_cont.aestronglyMeasurable measurableSet_Icc
  obtain ⟨B, hB, _, _, hB_ae⟩ := hreg.exists_bound_A_C_comp ht₀ ht₀τ hy hu
  let C₀ := max CΦ 0
  have hC₀ : 0 ≤ C₀ := le_max_right CΦ 0
  have hB₀ : 0 ≤ B := le_of_lt hB
  have hΦ₀_bound : ∀ᵐ s ∂volume.restrict (Icc t₀ τ),
      ‖sysFundamentalMatrix sys hreg ht₀ ht₀τ hy hu s t₀‖ ≤ C₀ :=
    ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦
      (hCΦ s hs).trans (le_max_left CΦ 0)
  have hΦ₀T_bound : ∀ᵐ s ∂volume.restrict (Icc t₀ τ),
      ‖(sysFundamentalMatrix sys hreg ht₀ ht₀τ hy hu s t₀)ᵀ‖ ≤ C₀ :=
    hΦ₀_bound.mono fun s hs ↦ by
      rwa [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
  have hCT_bound : ∀ᵐ s ∂volume.restrict (Icc t₀ τ), ‖(sys.C s (u s))ᵀ‖ ≤ B :=
    hB_ae.mono fun s hs ↦ by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
      exact hs.2.1
  have h1 := integrableOn_matrix_mul_of_ae_bound hC₀
    (continuous_id.matrix_transpose.comp_aestronglyMeasurable hΦ₀_meas) hΦ₀T_bound
    (continuous_id.matrix_transpose.comp_aestronglyMeasurable hC_meas) hCT_bound
  have h1_bound : ∀ᵐ s ∂volume.restrict (Icc t₀ τ),
      ‖(sysFundamentalMatrix sys hreg ht₀ ht₀τ hy hu s t₀)ᵀ * (sys.C s (u s))ᵀ‖ ≤ C₀ * B := by
    filter_upwards [hΦ₀T_bound, hCT_bound] with s hs1 hs2
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hs1 hs2 (norm_nonneg _) hC₀)
  have h2 := integrableOn_matrix_mul_of_ae_bound (mul_nonneg hC₀ hB₀)
    h1.1 h1_bound hC_meas (hB_ae.mono fun _ h ↦ h.2.1)
  have h2_bound : ∀ᵐ s ∂volume.restrict (Icc t₀ τ),
      ‖(sysFundamentalMatrix sys hreg ht₀ ht₀τ hy hu s t₀)ᵀ *
        (sys.C s (u s))ᵀ * sys.C s (u s)‖ ≤ C₀ * B * B := by
    filter_upwards [h1_bound, hB_ae] with s hs12 hs3
    exact (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul hs12 hs3.2.1 (norm_nonneg _) (mul_nonneg hC₀ hB₀))
  exact integrableOn_matrix_mul_of_ae_bound (mul_nonneg (mul_nonneg hC₀ hB₀) hB₀)
    h2.1 h2_bound hΦ₀_meas hΦ₀_bound

/-- Observability Gramian matrix
`\Psi(t; t_0, y, u) := \int_{t_0}^t \Phi'(s, t_0) C'(s, u(s)) C(s, u(s)) \Phi(s, t_0) ds`
(equation (2.9)). -/
noncomputable def gramianPsi {n m k : ℕ}
    (sys : NonlinearControlSystem n m k) (hreg : IsCaratheodoryRegular sys)
    {t₀ τ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀τ : t₀ ≤ τ)
    {y : ℝ → EuclideanSpace ℝ (Fin k)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : IsBoundedMeasurableOn y t₀ τ) (hu : IsBoundedMeasurableOn u t₀ τ)
    (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∫ s in t₀..t,
    (sysFundamentalMatrix sys hreg ht₀ ht₀τ hy hu s t₀)ᵀ *
      (sys.C s (u s))ᵀ * sys.C s (u s) *
      sysFundamentalMatrix sys hreg ht₀ ht₀τ hy hu s t₀

theorem gramianPsi_def {n m k : ℕ}
    (sys : NonlinearControlSystem n m k) (hreg : IsCaratheodoryRegular sys)
    {t₀ τ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀τ : t₀ ≤ τ)
    {y : ℝ → EuclideanSpace ℝ (Fin k)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : IsBoundedMeasurableOn y t₀ τ) (hu : IsBoundedMeasurableOn u t₀ τ) (t : ℝ) :
    gramianPsi sys hreg ht₀ ht₀τ hy hu t =
      ∫ s in t₀..t,
        (sysFundamentalMatrix sys hreg ht₀ ht₀τ hy hu s t₀)ᵀ *
          (sys.C s (u s))ᵀ * sys.C s (u s) *
          sysFundamentalMatrix sys hreg ht₀ ht₀τ hy hu s t₀ := rfl

/-- Congruence of `gramianPsi` under a.e.-equal outputs and inputs on `[t₀, τ]`. -/
theorem gramianPsi_congr_ae {n m k : ℕ}
    (sys : NonlinearControlSystem n m k) (hreg : IsCaratheodoryRegular sys)
    {t₀ τ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀τ : t₀ ≤ τ)
    {y₁ y₂ : ℝ → EuclideanSpace ℝ (Fin k)} {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy₁ : IsBoundedMeasurableOn y₁ t₀ τ) (hu₁ : IsBoundedMeasurableOn u₁ t₀ τ)
    (hy₂ : IsBoundedMeasurableOn y₂ t₀ τ) (hu₂ : IsBoundedMeasurableOn u₂ t₀ τ)
    (hy_ae : ∀ᵐ r ∂volume.restrict (Icc t₀ τ), y₁ r = y₂ r)
    (hu_ae : ∀ᵐ r ∂volume.restrict (Icc t₀ τ), u₁ r = u₂ r)
    {t : ℝ} (ht : t ∈ Icc t₀ τ) :
    gramianPsi sys hreg ht₀ ht₀τ hy₁ hu₁ t =
      gramianPsi sys hreg ht₀ ht₀τ hy₂ hu₂ t := by
  simp only [gramianPsi_def]
  refine intervalIntegral.integral_congr_ae ?_
  have hsub : uIoc t₀ t ⊆ Icc t₀ τ :=
    Ioc_subset_Icc_self.trans (uIcc_subset_Icc (left_mem_Icc.mpr ht₀τ) ht)
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hy_ae,
    (ae_restrict_iff' measurableSet_Icc).mp hu_ae] with s hys hus hsu
  have hs : s ∈ Icc t₀ τ := hsub hsu
  rw [sysFundamentalMatrix_congr_ae sys hreg ht₀ ht₀τ hy₁ hu₁ hy₂ hu₂ hy_ae hu_ae
    hs (left_mem_Icc.mpr ht₀τ), hus hs]

/-- Positive semidefiniteness of the observability Gramian `Ψ(t; t₀, y, u)` for `t ∈ [t₀, τ]`. -/
theorem gramianPsi_posSemidef {n m k : ℕ}
    (sys : NonlinearControlSystem n m k) (hreg : IsCaratheodoryRegular sys)
    {t₀ τ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀τ : t₀ ≤ τ)
    {y : ℝ → EuclideanSpace ℝ (Fin k)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : IsBoundedMeasurableOn y t₀ τ) (hu : IsBoundedMeasurableOn u t₀ τ)
    {t : ℝ} (ht : t ∈ Icc t₀ τ) :
    (gramianPsi sys hreg ht₀ ht₀τ hy hu t).PosSemidef := by
  let G := gramianIntegrand sys hreg ht₀ ht₀τ hy hu
  have hG_ii : IntervalIntegrable G volume t₀ t :=
    intervalIntegrable_of_integrableOn_sub
      (integrableOn_gramianIntegrand sys hreg ht₀ ht₀τ hy hu) ht
  let trCLM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ Mᵀ, map_add' := Matrix.transpose_add, map_smul' := Matrix.transpose_smul }
  have hsymm : (gramianPsi sys hreg ht₀ ht₀τ hy hu t).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    change trCLM (∫ s in t₀..t, G s) = ∫ s in t₀..t, G s
    rw [← trCLM.intervalIntegral_comp_comm hG_ii]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp only [trCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      G, gramianIntegrand]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun x ↦ ?_
  let qCLM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ x ⬝ᵥ (M *ᵥ x),
        map_add' := fun A B ↦ by rw [Matrix.add_mulVec, dotProduct_add],
        map_smul' := fun c A ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }
  rw [star_trivial]
  change 0 ≤ qCLM (∫ s in t₀..t, G s)
  rw [← qCLM.intervalIntegral_comp_comm hG_ii]
  refine intervalIntegral.integral_nonneg ht.1 fun s _ ↦ ?_
  dsimp only [qCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    G, gramianIntegrand]
  let B := sys.C s (u s) * sysFundamentalMatrix sys hreg ht₀ ht₀τ hy hu s t₀
  have hfactor :
      ((sysFundamentalMatrix sys hreg ht₀ ht₀τ hy hu s t₀)ᵀ *
        (sys.C s (u s))ᵀ * sys.C s (u s) *
        sysFundamentalMatrix sys hreg ht₀ ht₀τ hy hu s t₀) = Bᵀ * B := by
    simp only [B, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hfactor, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _

/-- Nonlinear integral forcing operator `\Xi(t; t_0, y, d, u)` (equation (2.10)). -/
noncomputable def nonlinearOpXi {n m k : ℕ}
    (sys : NonlinearControlSystem n m k) (hreg : IsCaratheodoryRegular sys)
    {t₀ τ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀τ : t₀ ≤ τ)
    {y : ℝ → EuclideanSpace ℝ (Fin k)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : IsBoundedMeasurableOn y t₀ τ) (hu : IsBoundedMeasurableOn u t₀ τ)
    (d : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  ∫ ρ in t₀..t,
    Matrix.toEuclideanLin
      ((sysFundamentalMatrix sys hreg ht₀ ht₀τ hy hu ρ t₀)ᵀ *
        (sys.C ρ (u ρ))ᵀ * sys.C ρ (u ρ) *
        sysFundamentalMatrix sys hreg ht₀ ht₀τ hy hu ρ t₀)
      (∫ s in t₀..ρ,
        Matrix.toEuclideanLin
          (sysFundamentalMatrix sys hreg ht₀ ht₀τ hy hu t₀ s) (sys.f s (y s) (d s) (u s)))

theorem nonlinearOpXi_def {n m k : ℕ}
    (sys : NonlinearControlSystem n m k) (hreg : IsCaratheodoryRegular sys)
    {t₀ τ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀τ : t₀ ≤ τ)
    {y : ℝ → EuclideanSpace ℝ (Fin k)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : IsBoundedMeasurableOn y t₀ τ) (hu : IsBoundedMeasurableOn u t₀ τ)
    (d : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    nonlinearOpXi sys hreg ht₀ ht₀τ hy hu d t =
      ∫ ρ in t₀..t,
        Matrix.toEuclideanLin
          ((sysFundamentalMatrix sys hreg ht₀ ht₀τ hy hu ρ t₀)ᵀ *
            (sys.C ρ (u ρ))ᵀ * sys.C ρ (u ρ) *
            sysFundamentalMatrix sys hreg ht₀ ht₀τ hy hu ρ t₀)
          (∫ s in t₀..ρ,
            Matrix.toEuclideanLin
              (sysFundamentalMatrix sys hreg ht₀ ht₀τ hy hu t₀ s)
              (sys.f s (y s) (d s) (u s))) := rfl

/-- Congruence of `nonlinearOpXi` under a.e.-equal `y`, `u`, and `d` on `[t₀, τ]`. -/
theorem nonlinearOpXi_congr_ae {n m k : ℕ}
    (sys : NonlinearControlSystem n m k) (hreg : IsCaratheodoryRegular sys)
    {t₀ τ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀τ : t₀ ≤ τ)
    {y₁ y₂ : ℝ → EuclideanSpace ℝ (Fin k)} {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin m)}
    {d₁ d₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hy₁ : IsBoundedMeasurableOn y₁ t₀ τ) (hu₁ : IsBoundedMeasurableOn u₁ t₀ τ)
    (hy₂ : IsBoundedMeasurableOn y₂ t₀ τ) (hu₂ : IsBoundedMeasurableOn u₂ t₀ τ)
    (hy_ae : ∀ᵐ r ∂volume.restrict (Icc t₀ τ), y₁ r = y₂ r)
    (hu_ae : ∀ᵐ r ∂volume.restrict (Icc t₀ τ), u₁ r = u₂ r)
    (hd_ae : ∀ᵐ r ∂volume.restrict (Icc t₀ τ), d₁ r = d₂ r)
    {t : ℝ} (ht : t ∈ Icc t₀ τ) :
    nonlinearOpXi sys hreg ht₀ ht₀τ hy₁ hu₁ d₁ t =
      nonlinearOpXi sys hreg ht₀ ht₀τ hy₂ hu₂ d₂ t := by
  simp only [nonlinearOpXi_def]
  have ht₀_mem : t₀ ∈ Icc t₀ τ := left_mem_Icc.mpr ht₀τ
  refine intervalIntegral.integral_congr_ae ?_
  have hsub_t : uIoc t₀ t ⊆ Icc t₀ τ := Ioc_subset_Icc_self.trans (uIcc_subset_Icc ht₀_mem ht)
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hy_ae,
    (ae_restrict_iff' measurableSet_Icc).mp hu_ae] with ρ hyρ huρ hρu
  have hρ : ρ ∈ Icc t₀ τ := hsub_t hρu
  rw [sysFundamentalMatrix_congr_ae sys hreg ht₀ ht₀τ hy₁ hu₁ hy₂ hu₂ hy_ae hu_ae hρ ht₀_mem,
    huρ hρ]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  have hsub_ρ : uIoc t₀ ρ ⊆ Icc t₀ τ := Ioc_subset_Icc_self.trans (uIcc_subset_Icc ht₀_mem hρ)
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hy_ae,
    (ae_restrict_iff' measurableSet_Icc).mp hu_ae,
    (ae_restrict_iff' measurableSet_Icc).mp hd_ae] with s hys hus hds hsu
  have hs : s ∈ Icc t₀ τ := hsub_ρ hsu
  rw [sysFundamentalMatrix_congr_ae sys hreg ht₀ ht₀τ hy₁ hu₁ hy₂ hu₂ hy_ae hu_ae ht₀_mem hs,
    hys hs, hds hs, hus hs]

end GramianAndXi

/-! ### Fixed-Point Operator and Initial-State Recovery (eqs. 2.15–2.17) -/

section FixedPointOperator

/-- Fixed-point operator `\mathcal{F}_T(t; t_0, y, z, u)` (equation (2.16)). -/
noncomputable def fixedPointOp {n m k : ℕ}
    (sys : NonlinearControlSystem n m k) (hreg : IsCaratheodoryRegular sys)
    {t₀ τ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀τ : t₀ ≤ τ)
    {y : ℝ → EuclideanSpace ℝ (Fin k)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : IsBoundedMeasurableOn y t₀ τ) (hu : IsBoundedMeasurableOn u t₀ τ)
    (T : ℝ) (z : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  Matrix.toEuclideanLin
    (sysFundamentalMatrix sys hreg ht₀ ht₀τ hy hu t t₀ *
      (gramianPsi sys hreg ht₀ ht₀τ hy hu T)⁻¹)
    ((∫ ρ in t₀..T,
        Matrix.toEuclideanLin
          ((sysFundamentalMatrix sys hreg ht₀ ht₀τ hy hu ρ t₀)ᵀ * (sys.C ρ (u ρ))ᵀ) (y ρ)) -
      nonlinearOpXi sys hreg ht₀ ht₀τ hy hu z T) +
    ∫ ρ in t₀..t,
      Matrix.toEuclideanLin
        (sysFundamentalMatrix sys hreg ht₀ ht₀τ hy hu t ρ) (sys.f ρ (y ρ) (z ρ) (u ρ))

theorem fixedPointOp_def {n m k : ℕ}
    (sys : NonlinearControlSystem n m k) (hreg : IsCaratheodoryRegular sys)
    {t₀ τ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀τ : t₀ ≤ τ)
    {y : ℝ → EuclideanSpace ℝ (Fin k)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : IsBoundedMeasurableOn y t₀ τ) (hu : IsBoundedMeasurableOn u t₀ τ)
    (T : ℝ) (z : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    fixedPointOp sys hreg ht₀ ht₀τ hy hu T z t =
      Matrix.toEuclideanLin
        (sysFundamentalMatrix sys hreg ht₀ ht₀τ hy hu t t₀ *
          (gramianPsi sys hreg ht₀ ht₀τ hy hu T)⁻¹)
        ((∫ ρ in t₀..T,
            Matrix.toEuclideanLin
              ((sysFundamentalMatrix sys hreg ht₀ ht₀τ hy hu ρ t₀)ᵀ * (sys.C ρ (u ρ))ᵀ) (y ρ)) -
          nonlinearOpXi sys hreg ht₀ ht₀τ hy hu z T) +
        ∫ ρ in t₀..t,
          Matrix.toEuclideanLin
            (sysFundamentalMatrix sys hreg ht₀ ht₀τ hy hu t ρ)
            (sys.f ρ (y ρ) (z ρ) (u ρ)) := rfl

/-- Congruence of `fixedPointOp` under a.e.-equal `y`, `u`, and `z` on `[t₀, τ]`. -/
theorem fixedPointOp_congr_ae {n m k : ℕ}
    (sys : NonlinearControlSystem n m k) (hreg : IsCaratheodoryRegular sys)
    {t₀ τ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀τ : t₀ ≤ τ)
    {y₁ y₂ : ℝ → EuclideanSpace ℝ (Fin k)} {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin m)}
    {z₁ z₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hy₁ : IsBoundedMeasurableOn y₁ t₀ τ) (hu₁ : IsBoundedMeasurableOn u₁ t₀ τ)
    (hy₂ : IsBoundedMeasurableOn y₂ t₀ τ) (hu₂ : IsBoundedMeasurableOn u₂ t₀ τ)
    (hy_ae : ∀ᵐ r ∂volume.restrict (Icc t₀ τ), y₁ r = y₂ r)
    (hu_ae : ∀ᵐ r ∂volume.restrict (Icc t₀ τ), u₁ r = u₂ r)
    (hz_ae : ∀ᵐ r ∂volume.restrict (Icc t₀ τ), z₁ r = z₂ r)
    {T t : ℝ} (hT : T ∈ Icc t₀ τ) (ht : t ∈ Icc t₀ τ) :
    fixedPointOp sys hreg ht₀ ht₀τ hy₁ hu₁ T z₁ t =
      fixedPointOp sys hreg ht₀ ht₀τ hy₂ hu₂ T z₂ t := by
  simp only [fixedPointOp_def]
  have ht₀_mem : t₀ ∈ Icc t₀ τ := left_mem_Icc.mpr ht₀τ
  rw [sysFundamentalMatrix_congr_ae sys hreg ht₀ ht₀τ hy₁ hu₁ hy₂ hu₂ hy_ae hu_ae ht ht₀_mem,
    gramianPsi_congr_ae sys hreg ht₀ ht₀τ hy₁ hu₁ hy₂ hu₂ hy_ae hu_ae hT,
    nonlinearOpXi_congr_ae sys hreg ht₀ ht₀τ hy₁ hu₁ hy₂ hu₂ hy_ae hu_ae hz_ae hT]
  congr 1
  · congr 2
    refine intervalIntegral.integral_congr_ae ?_
    have hsub : uIoc t₀ T ⊆ Icc t₀ τ := Ioc_subset_Icc_self.trans (uIcc_subset_Icc ht₀_mem hT)
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hy_ae,
      (ae_restrict_iff' measurableSet_Icc).mp hu_ae] with ρ hyρ huρ hρu
    have hρ : ρ ∈ Icc t₀ τ := hsub hρu
    rw [sysFundamentalMatrix_congr_ae sys hreg ht₀ ht₀τ hy₁ hu₁ hy₂ hu₂ hy_ae hu_ae hρ ht₀_mem,
      huρ hρ, hyρ hρ]
  · refine intervalIntegral.integral_congr_ae ?_
    have hsub : uIoc t₀ t ⊆ Icc t₀ τ := Ioc_subset_Icc_self.trans (uIcc_subset_Icc ht₀_mem ht)
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hy_ae,
      (ae_restrict_iff' measurableSet_Icc).mp hu_ae,
      (ae_restrict_iff' measurableSet_Icc).mp hz_ae] with ρ hyρ huρ hzρ hρu
    have hρ : ρ ∈ Icc t₀ τ := hsub hρu
    rw [sysFundamentalMatrix_congr_ae sys hreg ht₀ ht₀τ hy₁ hu₁ hy₂ hu₂ hy_ae hu_ae ht hρ,
      hyρ hρ, hzρ hρ, huρ hρ]

/-- Continuity of `t ↦ fixedPointOp ... T z t` on `[t₀, T]` for `T ∈ [t₀, τ]` and `z` continuous on
`[t₀, T]`. -/
theorem continuousOn_fixedPointOp {n m k : ℕ}
    (sys : NonlinearControlSystem n m k) (hreg : IsCaratheodoryRegular sys)
    {t₀ τ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀τ : t₀ ≤ τ)
    {y : ℝ → EuclideanSpace ℝ (Fin k)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : IsBoundedMeasurableOn y t₀ τ) (hu : IsBoundedMeasurableOn u t₀ τ)
    {T : ℝ} (hT : T ∈ Icc t₀ τ) {z : ℝ → EuclideanSpace ℝ (Fin n)}
    (hz : ContinuousOn z (Icc t₀ T)) :
    ContinuousOn (fixedPointOp sys hreg ht₀ ht₀τ hy hu T z) (Icc t₀ T) := by
  let Φ := sysFundamentalMatrix sys hreg ht₀ ht₀τ hy hu
  have ht₀_mem : t₀ ∈ Icc t₀ τ := left_mem_Icc.mpr ht₀τ
  have hsub_T : Icc t₀ T ⊆ Icc t₀ τ := Icc_subset_Icc_right hT.2
  have hΦ_cont : ContinuousOn (fun t ↦ Φ t t₀) (Icc t₀ T) :=
    (continuousOn_sysFundamentalMatrix sys hreg ht₀ ht₀τ hy hu ht₀_mem).mono hsub_T
  let v₀ : EuclideanSpace ℝ (Fin n) :=
    Matrix.toEuclideanLin (gramianPsi sys hreg ht₀ ht₀τ hy hu T)⁻¹
      ((∫ ρ in t₀..T,
          Matrix.toEuclideanLin ((Φ ρ t₀)ᵀ * (sys.C ρ (u ρ))ᵀ) (y ρ)) -
        nonlinearOpXi sys hreg ht₀ ht₀τ hy hu z T)
  have hterm1 : ContinuousOn (fun t ↦ Matrix.toEuclideanLin (Φ t t₀) v₀) (Icc t₀ T) := by
    refine ContinuousOn.congr
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) v₀).continuous.comp_continuousOn
        ((Matrix.continuous_toEuclideanCLM (ι := Fin n) (𝕜 := ℝ)).comp_continuousOn hΦ_cont)) ?_
    intro t _
    rfl
  have hf_int := integrableOn_f_of_cont hreg ht₀ hT.1
    (hy.mono_Icc le_rfl hT.2) hz (hu.mono_Icc le_rfl hT.2)
  let h : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun ρ ↦ Matrix.toEuclideanLin (Φ t₀ ρ) (sys.f ρ (y ρ) (z ρ) (u ρ))
  have hh_int : IntegrableOn h (Icc t₀ T) :=
    integrableOn_toEuclideanLin_of_cont
      ((continuousOn_sysFundamentalMatrix_right sys hreg ht₀ ht₀τ hy hu ht₀_mem).mono hsub_T)
      hf_int
  have hterm2 : ContinuousOn
      (fun t ↦ ∫ ρ in t₀..t,
        Matrix.toEuclideanLin (Φ t ρ) (sys.f ρ (y ρ) (z ρ) (u ρ))) (Icc t₀ T) := by
    refine ContinuousOn.congr
      (isBoundedBilinearMap_apply.continuous.comp_continuousOn
        (((Matrix.continuous_toEuclideanCLM (ι := Fin n) (𝕜 := ℝ)).comp_continuousOn
          hΦ_cont).prodMk (continuousOn_primitive_Icc hT.1 hh_int))) ?_
    intro t ht
    dsimp only [Function.comp_apply]
    rw [← (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (Φ t t₀)).intervalIntegral_comp_comm
      (intervalIntegrable_of_integrableOn_sub hh_int ht)]
    refine intervalIntegral.integral_congr fun ρ hρ ↦ ?_
    rw [uIcc_of_le ht.1] at hρ
    dsimp only [h]
    rw [Matrix.toEuclideanCLM_apply, ← toEuclideanLin_mul_apply,
      sysFundamentalMatrix_mul_sysFundamentalMatrix sys hreg ht₀ ht₀τ hy hu
        (hsub_T ht) ht₀_mem (hsub_T ⟨hρ.1, hρ.2.trans ht.2⟩)]
  have hfun : fixedPointOp sys hreg ht₀ ht₀τ hy hu T z =
      fun t ↦ Matrix.toEuclideanLin (Φ t t₀) v₀ +
        ∫ ρ in t₀..t, Matrix.toEuclideanLin (Φ t ρ) (sys.f ρ (y ρ) (z ρ) (u ρ)) := by
    ext t; simp only [fixedPointOp_def, toEuclideanLin_mul_apply, v₀, Φ]
  rw [hfun]
  exact hterm1.add hterm2

/-- **Initial-state recovery identity (equation (2.15)):**
For any output-trajectory pair `(x, y)` on `[t₀, τ]` with initial state `x₀` and any
`t ∈ (t₀, τ]` where `Ψ(t; t₀, y, u)` is positive definite, `x₀` is recovered explicitly without
differentiating `u` or `y`. -/
theorem initialState_eq_gramianPsi_inv_sub {n m k : ℕ}
    (sys : NonlinearControlSystem n m k) (hreg : IsCaratheodoryRegular sys)
    {t₀ τ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀τ : t₀ ≤ τ)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} {y : ℝ → EuclideanSpace ℝ (Fin k)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hy : IsBoundedMeasurableOn y t₀ τ) (hu : IsBoundedMeasurableOn u t₀ τ)
    (hxy : IsOutputTrajectoryPair sys t₀ τ x₀ u y x)
    {t : ℝ} (ht : t ∈ Ioc t₀ τ)
    (hPsi : (gramianPsi sys hreg ht₀ ht₀τ hy hu t).PosDef) :
    x₀ =
      Matrix.toEuclideanLin (gramianPsi sys hreg ht₀ ht₀τ hy hu t)⁻¹
        ((∫ ρ in t₀..t,
            Matrix.toEuclideanLin
              ((sysFundamentalMatrix sys hreg ht₀ ht₀τ hy hu ρ t₀)ᵀ * (sys.C ρ (u ρ))ᵀ) (y ρ)) -
          nonlinearOpXi sys hreg ht₀ ht₀τ hy hu x t) := by
  have hx_cl := (isOutputTrajectoryPair_def sys t₀ τ x₀ u y x ▸ hxy).1
  have hy_out := (isOutputTrajectoryPair_def sys t₀ τ x₀ u y x ▸ hxy).2
  have hx_props := isClosedLoopTrajectory_def sys t₀ τ x₀ u y x ▸ hx_cl
  have hx_cont : ContinuousOn x (Icc t₀ τ) := hx_props.2.1
  have hx_init : x t₀ = x₀ := hx_props.2.2.1
  have hf_int := integrableOn_f_of_cont hreg ht₀ ht₀τ hy hx_cont hu
  let Φ := sysFundamentalMatrix sys hreg ht₀ ht₀τ hy hu
  have ht₀_mem : t₀ ∈ Icc t₀ τ := left_mem_Icc.mpr ht₀τ
  have hvoc := sysVariationOfConstants_eq sys hreg ht₀ ht₀τ hy hu hx_cont hf_int
    (fun r hr ↦ by rw [hx_init]; exact hx_props.2.2.2 r hr)
  let g_in : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun s ↦ Matrix.toEuclideanLin (Φ t₀ s) (sys.f s (y s) (x s) (u s))
  have hg_in_int : IntegrableOn g_in (Icc t₀ τ) :=
    integrableOn_toEuclideanLin_of_cont
      (continuousOn_sysFundamentalMatrix_right sys hreg ht₀ ht₀τ hy hu ht₀_mem) hf_int
  have hx_repr : ∀ ρ ∈ Icc t₀ τ,
      x ρ = Matrix.toEuclideanLin (Φ ρ t₀) (x₀ + ∫ s in t₀..ρ, g_in s) := by
    intro ρ hρ
    rw [hvoc ρ hρ, hx_init, map_add]
    congr 1
    rw [← Matrix.toEuclideanCLM_apply,
      ← (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (Φ ρ t₀)).intervalIntegral_comp_comm
        (intervalIntegrable_of_integrableOn_sub hg_in_int hρ)]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hρ.1] at hs
    dsimp only [g_in]
    rw [Matrix.toEuclideanCLM_apply, ← toEuclideanLin_mul_apply,
      sysFundamentalMatrix_mul_sysFundamentalMatrix sys hreg ht₀ ht₀τ hy hu
        hρ ht₀_mem ⟨hs.1, hs.2.trans hρ.2⟩]
  let G := gramianIntegrand sys hreg ht₀ ht₀τ hy hu
  let h_nonlin : ℝ → EuclideanSpace ℝ (Fin n) := fun ρ ↦
    Matrix.toEuclideanLin (G ρ) (∫ s in t₀..ρ, g_in s)
  have ht_Icc : t ∈ Icc t₀ τ := Ioc_subset_Icc_self ht
  have hG_int := integrableOn_gramianIntegrand sys hreg ht₀ ht₀τ hy hu
  have hG_ii := intervalIntegrable_of_integrableOn_sub hG_int ht_Icc
  have hprim_cont := continuousOn_primitive_Icc ht₀τ hg_in_int
  obtain ⟨Cp, hCp⟩ := isCompact_Icc.exists_bound_of_continuousOn hprim_cont
  have hG_clm := (Matrix.continuous_toEuclideanCLM (ι := Fin n) (𝕜 := ℝ)).comp_aestronglyMeasurable
    hG_int.1
  have hnonlin_ii : IntervalIntegrable h_nonlin volume t₀ t := by
    refine intervalIntegrable_of_integrableOn_sub
      ((hG_int.norm.mul_const (max Cp 0)).mono'
        (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
          (hG_clm.prodMk (hprim_cont.aestronglyMeasurable measurableSet_Icc))) ?_) ht_Icc
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards with ρ hρ
    dsimp only [h_nonlin]
    exact (norm_toEuclideanLin_le _ _).trans
      (mul_le_mul_of_nonneg_left ((hCp ρ hρ).trans (le_max_left Cp 0)) (norm_nonneg _))
  have hint_eq : (∫ ρ in t₀..t,
      Matrix.toEuclideanLin ((Φ ρ t₀)ᵀ * (sys.C ρ (u ρ))ᵀ) (y ρ)) =
      Matrix.toEuclideanLin (gramianPsi sys hreg ht₀ ht₀τ hy hu t) x₀ +
        nonlinearOpXi sys hreg ht₀ ht₀τ hy hu x t := by
    have hae : ∀ᵐ ρ, ρ ∈ uIoc t₀ t →
        Matrix.toEuclideanLin ((Φ ρ t₀)ᵀ * (sys.C ρ (u ρ))ᵀ) (y ρ) =
          Matrix.toEuclideanLin (G ρ) x₀ + h_nonlin ρ := by
      have hsub : uIoc t₀ t ⊆ Icc t₀ τ := Ioc_subset_Icc_self.trans (uIcc_subset_Icc ht₀_mem ht_Icc)
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hy_out] with ρ hyρ hρu
      have hρ : ρ ∈ Icc t₀ τ := hsub hρu
      rw [hyρ hρ, hx_repr ρ hρ, ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply]
      change Matrix.toEuclideanLin (G ρ) (x₀ + ∫ s in t₀..ρ, g_in s) =
        Matrix.toEuclideanLin (G ρ) x₀ + h_nonlin ρ
      rw [map_add]
    rw [intervalIntegral.integral_congr_ae hae,
      intervalIntegral.integral_add (intervalIntegrable_toEuclideanLin_const hG_ii x₀) hnonlin_ii,
      ← intervalIntegral_toEuclideanLin_const hG_ii x₀]
    rfl
  rw [hint_eq, add_sub_cancel_right, ← toEuclideanLin_mul_apply]
  have hdet : IsUnit (gramianPsi sys hreg ht₀ ht₀τ hy hu t).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hPsi.isUnit
  rw [Matrix.nonsing_inv_mul _ hdet, toEuclideanLin_one]

/-- **Trajectory fixed-point identity (equation (2.17)):**
Every state trajectory `x` of an output-trajectory pair `(x, y)` on `[t₀, τ]` is a fixed point of
`\mathcal{F}_T(\cdot; t_0, y, \cdot, u)` on `[t₀, T]` whenever `T ∈ (t₀, τ]` and `Ψ(T)` is
positive definite. -/
theorem fixedPointOp_self_eq {n m k : ℕ}
    (sys : NonlinearControlSystem n m k) (hreg : IsCaratheodoryRegular sys)
    {t₀ τ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀τ : t₀ ≤ τ)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} {y : ℝ → EuclideanSpace ℝ (Fin k)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hy : IsBoundedMeasurableOn y t₀ τ) (hu : IsBoundedMeasurableOn u t₀ τ)
    (hxy : IsOutputTrajectoryPair sys t₀ τ x₀ u y x)
    {T : ℝ} (hT : T ∈ Ioc t₀ τ)
    (hPsi : (gramianPsi sys hreg ht₀ ht₀τ hy hu T).PosDef)
    {t : ℝ} (ht : t ∈ Icc t₀ T) :
    fixedPointOp sys hreg ht₀ ht₀τ hy hu T x t = x t := by
  have hx_cl := (isOutputTrajectoryPair_def sys t₀ τ x₀ u y x ▸ hxy).1
  have hx_props := isClosedLoopTrajectory_def sys t₀ τ x₀ u y x ▸ hx_cl
  have hx_cont : ContinuousOn x (Icc t₀ τ) := hx_props.2.1
  have hx_init : x t₀ = x₀ := hx_props.2.2.1
  rw [fixedPointOp_def, toEuclideanLin_mul_apply,
    ← initialState_eq_gramianPsi_inv_sub sys hreg ht₀ ht₀τ hy hu hxy hT hPsi, ← hx_init]
  exact (sysVariationOfConstants_eq sys hreg ht₀ ht₀τ hy hu hx_cont
    (integrableOn_f_of_cont hreg ht₀ ht₀τ hy hx_cont hu)
    (fun r hr ↦ by rw [hx_init]; exact hx_props.2.2.2 r hr)
    t (Icc_subset_Icc_right hT.2 ht)).symm

end FixedPointOperator

end Papers.arxiv_1803_08386
