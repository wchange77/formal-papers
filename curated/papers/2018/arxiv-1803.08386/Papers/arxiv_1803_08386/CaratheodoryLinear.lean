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

public import PaperLib.Analysis.ODE.Caratheodory
public import Papers.arxiv_1803_08386.Defs

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory

/-!
# Carathéodory Integrability and Fundamental Matrix Construction

Carathéodory measurability and Bochner integrability lemmas for `NonlinearControlSystem`,
construction of the fundamental matrix solution $\Phi(t, s)$ of
$\partial_t \Phi(t, s) = M(t) \Phi(t, s)$ with $\Phi(s, s) = I_n$ on $[a, b]$, the
semigroup/cocycle identity $\Phi(t, r) \Phi(r, s) = \Phi(t, s)$, invertibility, right continuity,
and exponential operator-norm bounds.

## Main declarations

* `IsCaratheodoryRegular.aestronglyMeasurable_A_comp`, `aestronglyMeasurable_C_comp`,
  `aestronglyMeasurable_f_comp`, `exists_bound_A_C_comp`, `integrableOn_f_comp`:
  Carathéodory composition measurability and Bochner integrability on `[a, b]`.
* `fundamentalMatrix`: fundamental matrix solution $\Phi(t, s)$ of (2.8) on `[a, b]`.
* `fundamentalMatrix_self`, `fundamentalMatrix_mul_fundamentalMatrix`, `fundamentalMatrix_mul_inv`:
  algebraic and semigroup properties of $\Phi(t, s)$.
* `norm_fundamentalMatrix_le`: exponential operator-norm bound $\|\Phi(t, s)\| \le e^{B |t - s|}$.

## Source correspondence

* `Observability_and_State_Estimation_for_a_Class_of_Nonlinear_Systems.tex` (`arXiv:1803.08386`):
  fundamental matrix system (2.8).

## Formalization Notes

* None.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_1803_08386

attribute [local instance] Matrix.instL2OpNormedAddCommGroup Matrix.instL2OpNormedRing
  Matrix.instL2OpNormedSpace Matrix.instL2OpNormedAlgebra

section Helpers

private lemma continuousOn_sum {ι α E : Type*} [TopologicalSpace α] [TopologicalSpace E]
    [AddCommMonoid E] [ContinuousAdd E] (s : Finset ι) {f : ι → α → E} {T : Set α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) T) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) T := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegrable_sum {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have h1 := hf a (Finset.mem_insert_self a s)
      have h2 := intervalIntegrable_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      rw [intervalIntegral.integral_add h1 h2,
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

end Helpers

/-! ### Carathéodory composition measurability and integrability -/

section CaratheodoryIntegrability

/-- Extract a nonnegative essential supremum bound for `IsBoundedMeasurableOn`. -/
theorem IsBoundedMeasurableOn.exists_nonneg_norm_le {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {a b : ℝ} (hg : IsBoundedMeasurableOn g a b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume.restrict (Icc a b), ‖g t‖ ≤ M := by
  obtain ⟨M, hM⟩ := hg.2
  refine ⟨max M 0, le_max_right M 0, ?_⟩
  filter_upwards [hM] with t ht
  exact ht.trans (le_max_left M 0)

/-- Carathéodory measurability of `t ↦ A(t, y(t), u(t))` on `[a, b]`. -/
theorem IsCaratheodoryRegular.aestronglyMeasurable_A_comp {n m k : ℕ}
    {sys : NonlinearControlSystem n m k} (hreg : IsCaratheodoryRegular sys)
    {a b : ℝ} (ha : 0 ≤ a)
    {y : ℝ → EuclideanSpace ℝ (Fin k)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : AEStronglyMeasurable y (volume.restrict (Icc a b)))
    (hu : AEStronglyMeasurable u (volume.restrict (Icc a b))) :
    AEStronglyMeasurable (fun t ↦ sys.A t (y t) (u t)) (volume.restrict (Icc a b)) := by
  have hsub : Icc a b ⊆ Ici 0 := fun _ ht ↦ ha.trans ht.1
  refine (hy.prodMk hu).apply_of_forall_of_continuousAt
    (g := fun t (p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) ↦ sys.A t p.1 p.2)
    (fun p ↦ (hreg.2.2.2.1 p.1 p.2).mono_measure (Measure.restrict_mono hsub le_rfl))
    (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦
      (hreg.1 t (ha.trans ht.1)).continuousAt)

/-- Carathéodory measurability of `t ↦ C(t, u(t))` on `[a, b]`. -/
theorem IsCaratheodoryRegular.aestronglyMeasurable_C_comp {n m k : ℕ}
    {sys : NonlinearControlSystem n m k} (hreg : IsCaratheodoryRegular sys)
    {a b : ℝ} (ha : 0 ≤ a) {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hu : AEStronglyMeasurable u (volume.restrict (Icc a b))) :
    AEStronglyMeasurable (fun t ↦ sys.C t (u t)) (volume.restrict (Icc a b)) := by
  have hsub : Icc a b ⊆ Ici 0 := fun _ ht ↦ ha.trans ht.1
  refine hu.apply_of_forall_of_continuousAt
    (g := fun t (w : EuclideanSpace ℝ (Fin m)) ↦ sys.C t w)
    (fun w ↦ (hreg.2.2.2.2.1 w).mono_measure (Measure.restrict_mono hsub le_rfl))
    (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦
      (hreg.2.1 t (ha.trans ht.1)).continuousAt)

/-- Carathéodory measurability of `t ↦ f(t, y(t), z(t), u(t))` on `[a, b]`. -/
theorem IsCaratheodoryRegular.aestronglyMeasurable_f_comp {n m k : ℕ}
    {sys : NonlinearControlSystem n m k} (hreg : IsCaratheodoryRegular sys)
    {a b : ℝ} (ha : 0 ≤ a)
    {y : ℝ → EuclideanSpace ℝ (Fin k)} {z : ℝ → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : AEStronglyMeasurable y (volume.restrict (Icc a b)))
    (hz : AEStronglyMeasurable z (volume.restrict (Icc a b)))
    (hu : AEStronglyMeasurable u (volume.restrict (Icc a b))) :
    AEStronglyMeasurable (fun t ↦ sys.f t (y t) (z t) (u t)) (volume.restrict (Icc a b)) := by
  have hsub : Icc a b ⊆ Ici 0 := fun _ ht ↦ ha.trans ht.1
  refine (hy.prodMk (hz.prodMk hu)).apply_of_forall_of_continuousAt
    (g := fun t (p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m)) ↦ sys.f t p.1 p.2.1 p.2.2)
    (fun p ↦ (hreg.2.2.2.2.2.1 p.1 p.2.1 p.2.2).mono_measure
      (Measure.restrict_mono hsub le_rfl))
    (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦
      (hreg.2.2.1 t (ha.trans ht.1)).continuousAt)

/-- Uniform a.e. bound and Bochner integrability of `t ↦ A(t, y(t), u(t))` and `t ↦ C(t, u(t))`
on `[a, b]` for `L_∞` inputs and outputs. -/
theorem IsCaratheodoryRegular.exists_bound_A_C_comp {n m k : ℕ}
    {sys : NonlinearControlSystem n m k} (hreg : IsCaratheodoryRegular sys)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {y : ℝ → EuclideanSpace ℝ (Fin k)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : IsBoundedMeasurableOn y a b) (hu : IsBoundedMeasurableOn u a b) :
    ∃ B > 0,
      IntegrableOn (fun t ↦ sys.A t (y t) (u t)) (Icc a b) ∧
      IntegrableOn (fun t ↦ sys.C t (u t)) (Icc a b) ∧
      ∀ᵐ t ∂volume.restrict (Icc a b),
        ‖sys.A t (y t) (u t)‖ ≤ B ∧ ‖sys.C t (u t)‖ ≤ B ∧ ‖sys.f t (y t) 0 (u t)‖ ≤ B := by
  obtain ⟨Ry, hRy0, hRy⟩ := hy.exists_nonneg_norm_le
  obtain ⟨Ru, hRu0, hRu⟩ := hu.exists_nonneg_norm_le
  obtain ⟨B, hBpos, hB⟩ := hreg.2.2.2.2.2.2.2 a b Ry Ru ha hab hRy0 hRu0
  have hae : ∀ᵐ t ∂volume.restrict (Icc a b),
      ‖sys.A t (y t) (u t)‖ ≤ B ∧ ‖sys.C t (u t)‖ ≤ B ∧ ‖sys.f t (y t) 0 (u t)‖ ≤ B := by
    filter_upwards [hRy, hRu, hB] with t hyt hut hBt
    exact hBt (y t) (u t) hyt hut
  have hAint : IntegrableOn (fun t ↦ sys.A t (y t) (u t)) (Icc a b) :=
    (integrableOn_const (C := B) (hs := measure_Icc_lt_top.ne)).mono'
      (hreg.aestronglyMeasurable_A_comp ha hy.1 hu.1)
      (by filter_upwards [hae] with t ht; exact ht.1)
  have hCint : IntegrableOn (fun t ↦ sys.C t (u t)) (Icc a b) :=
    (integrableOn_const (C := B) (hs := measure_Icc_lt_top.ne)).mono'
      (hreg.aestronglyMeasurable_C_comp ha hu.1)
      (by filter_upwards [hae] with t ht; exact ht.2.1)
  exact ⟨B, hBpos, hAint, hCint, hae⟩

/-- Bochner integrability of `t ↦ f(t, y(t), z(t), u(t))` on `[a, b]` when `z` is `L_∞` on
`[a, b]`. -/
theorem IsCaratheodoryRegular.integrableOn_f_comp {n m k : ℕ}
    {sys : NonlinearControlSystem n m k} (hreg : IsCaratheodoryRegular sys)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {y : ℝ → EuclideanSpace ℝ (Fin k)} {z : ℝ → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : IsBoundedMeasurableOn y a b) (hz : IsBoundedMeasurableOn z a b)
    (hu : IsBoundedMeasurableOn u a b) :
    IntegrableOn (fun t ↦ sys.f t (y t) (z t) (u t)) (Icc a b) := by
  obtain ⟨Ry, hRy0, hRy⟩ := hy.exists_nonneg_norm_le
  obtain ⟨Rz, hRz0, hRz⟩ := hz.exists_nonneg_norm_le
  obtain ⟨Ru, hRu0, hRu⟩ := hu.exists_nonneg_norm_le
  obtain ⟨B, _, _, _, hB⟩ := hreg.exists_bound_A_C_comp ha hab hy hu
  obtain ⟨L, _, hL⟩ := hreg.2.2.2.2.2.2.1 a b Ry Ru Rz ha hab hRy0 hRu0 hRz0
  refine (integrableOn_const (C := B + L * Rz) (hs := measure_Icc_lt_top.ne)).mono'
    (hreg.aestronglyMeasurable_f_comp ha hy.1 hz.1 hu.1) ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hRy,
    (ae_restrict_iff' measurableSet_Icc).mp hRz,
    (ae_restrict_iff' measurableSet_Icc).mp hRu,
    (ae_restrict_iff' measurableSet_Icc).mp hB] with t hyt hzt hut hBt ht
  have h1 : ‖sys.f t (y t) (z t) (u t) - sys.f t (y t) 0 (u t)‖ ≤ L * ‖z t - 0‖ :=
    hL t ht (y t) (u t) (hyt ht) (hut ht) (z t) 0 (hzt ht) (by simpa using hRz0)
  rw [sub_zero] at h1
  calc ‖sys.f t (y t) (z t) (u t)‖
    _ ≤ ‖sys.f t (y t) (z t) (u t) - sys.f t (y t) 0 (u t)‖ + ‖sys.f t (y t) 0 (u t)‖ := by
        rw [add_comm]
        exact norm_le_insert' _ _
    _ ≤ L * ‖z t‖ + B := add_le_add h1 (hBt ht).2.2
    _ ≤ B + L * Rz := by nlinarith [hzt ht]

end CaratheodoryIntegrability

/-! ### Fundamental Matrix Solution -/

section FundamentalMatrix

/-- Linear Carathéodory vector field `v ↦ M(r) v` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def linearMatrixField {n : ℕ} (M : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (r : ℝ) (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  Matrix.toEuclideanLin (M r) v

@[simp]
theorem linearMatrixField_apply {n : ℕ} (M : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (r : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    linearMatrixField M r v = Matrix.toEuclideanLin (M r) v := rfl

/-- `linearMatrixField M` satisfies `ODE.IsCaratheodoryLipschitzOn` on `[a, b]` with constant
weight `max B 0` whenever `M` is measurable and a.e. bounded by `B` on `[a, b]`. -/
theorem isCaratheodoryLipschitzOn_linearMatrixField {n : ℕ}
    {M : ℝ → Matrix (Fin n) (Fin n) ℝ} {a b B : ℝ} (hab : a ≤ b)
    (hM_meas : AEStronglyMeasurable M (volume.restrict (Icc a b)))
    (hM_bound : ∀ᵐ r ∂volume.restrict (Icc a b), ‖M r‖ ≤ B) :
    ODE.IsCaratheodoryLipschitzOn (linearMatrixField M) a b (fun _ ↦ max B 0) := by
  let B₀ : ℝ := max B 0
  have hB₀ : 0 ≤ B₀ := le_max_right B 0
  have hCLM : AEStronglyMeasurable (fun r ↦ Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (M r))
      (volume.restrict (Icc a b)) :=
    (Matrix.continuous_toEuclideanCLM (ι := Fin n) (𝕜 := ℝ)).comp_aestronglyMeasurable hM_meas
  have hCLM_bound : ∀ᵐ r ∂volume.restrict (Icc a b),
      ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (M r)‖ ≤ B₀ := by
    filter_upwards [hM_bound] with r hr
    rw [Matrix.l2_opNorm_toEuclideanCLM]
    exact hr.trans (le_max_left B 0)
  rw [ODE.isCaratheodoryLipschitzOn_iff]
  refine ⟨hab, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ hB₀, ?_, ?_, ?_⟩
  · intro v
    have hev := (hCLM.prodMk (aestronglyMeasurable_const (b := v))).apply_of_forall_of_continuousAt
      (g := fun _ (p : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ×
        EuclideanSpace ℝ (Fin n)) ↦ p.1 p.2)
      (fun _ ↦ aestronglyMeasurable_const)
      (Eventually.of_forall fun _ ↦ isBoundedBilinearMap_apply.continuous.continuousAt)
    refine hev.congr (Eventually.of_forall fun r ↦ ?_)
    simp [linearMatrixField, Matrix.toEuclideanCLM_apply]
  · refine integrableOn_zero.congr_fun (fun r _ ↦ ?_) measurableSet_Icc
    simp [linearMatrixField]
  · filter_upwards [hCLM_bound] with r hr v₁ v₂
    have heq : linearMatrixField M r v₁ - linearMatrixField M r v₂ =
        Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (M r) (v₁ - v₂) := by
      simp [linearMatrixField, Matrix.toEuclideanCLM_apply, map_sub]
    rw [heq]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hr (norm_nonneg _))

/-- Column `j` of the fundamental matrix `Φ(t, s)` on `[a, b]` with initial value `e_j` at `t = s`,
constructed via forward Carathéodory flow on `[s, b]` for `s ≤ t` and backward flow on `[a, s]`
for `t < s`. -/
noncomputable def fundamentalMatrixCol {n : ℕ}
    (M : ℝ → Matrix (Fin n) (Fin n) ℝ) (a b : ℝ)
    (_hab : a ≤ b) (hM_meas : AEStronglyMeasurable M (volume.restrict (Icc a b)))
    {B : ℝ} (hM_bound : ∀ᵐ r ∂volume.restrict (Icc a b), ‖M r‖ ≤ B)
    (s : ℝ) (j : Fin n) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  if hs : s ∈ Icc a b then
    if s ≤ t then
      (isCaratheodoryLipschitzOn_linearMatrixField hs.2
        (hM_meas.mono_measure (Measure.restrict_mono (Icc_subset_Icc_left hs.1) le_rfl))
        (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left hs.1) hM_bound)).forwardSol
        (EuclideanSpace.single j 1) t
    else
      (isCaratheodoryLipschitzOn_linearMatrixField hs.1
        (hM_meas.mono_measure (Measure.restrict_mono (Icc_subset_Icc_right hs.2) le_rfl))
        (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hs.2) hM_bound)).backwardSol
        (EuclideanSpace.single j 1) t
  else
    EuclideanSpace.single j 1

/-- On `[a, b]`, column `j` anchored at `s = a` agrees with `forwardSol (e_j)`. -/
theorem fundamentalMatrixCol_eq_forwardSol {n : ℕ}
    (M : ℝ → Matrix (Fin n) (Fin n) ℝ) (a b : ℝ)
    (hab : a ≤ b) (hM_meas : AEStronglyMeasurable M (volume.restrict (Icc a b)))
    {B : ℝ} (hM_bound : ∀ᵐ r ∂volume.restrict (Icc a b), ‖M r‖ ≤ B)
    (j : Fin n) {t : ℝ} (ht : t ∈ Icc a b) :
    fundamentalMatrixCol M a b hab hM_meas hM_bound a j t =
      (isCaratheodoryLipschitzOn_linearMatrixField hab hM_meas hM_bound).forwardSol
        (EuclideanSpace.single j 1) t := by
  have ha_mem : a ∈ Icc a b := left_mem_Icc.mpr hab
  simp [fundamentalMatrixCol, ha_mem, ht.1]

/-- Fundamental matrix solution `Φ(t, s) ∈ ℝ^{n × n}` of `∂_t Φ(t, s) = M(t) Φ(t, s)`,
`Φ(s, s) = I_n` on `[a, b]` (equation (2.8)). -/
noncomputable def fundamentalMatrix {n : ℕ}
    (M : ℝ → Matrix (Fin n) (Fin n) ℝ) (a b : ℝ)
    (hab : a ≤ b) (hM_meas : AEStronglyMeasurable M (volume.restrict (Icc a b)))
    {B : ℝ} (hM_bound : ∀ᵐ r ∂volume.restrict (Icc a b), ‖M r‖ ≤ B)
    (t s : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ fundamentalMatrixCol M a b hab hM_meas hM_bound s j t i

theorem fundamentalMatrix_apply {n : ℕ}
    (M : ℝ → Matrix (Fin n) (Fin n) ℝ) (a b : ℝ)
    (hab : a ≤ b) (hM_meas : AEStronglyMeasurable M (volume.restrict (Icc a b)))
    {B : ℝ} (hM_bound : ∀ᵐ r ∂volume.restrict (Icc a b), ‖M r‖ ≤ B)
    (t s : ℝ) (i j : Fin n) :
    fundamentalMatrix M a b hab hM_meas hM_bound t s i j =
      fundamentalMatrixCol M a b hab hM_meas hM_bound s j t i := rfl

/-- Action of `fundamentalMatrix M ... t s` on a vector `v` equals linear combination of
fundamental columns. -/
theorem toEuclideanLin_fundamentalMatrix_eq_sum {n : ℕ}
    (M : ℝ → Matrix (Fin n) (Fin n) ℝ) (a b : ℝ)
    (hab : a ≤ b) (hM_meas : AEStronglyMeasurable M (volume.restrict (Icc a b)))
    {B : ℝ} (hM_bound : ∀ᵐ r ∂volume.restrict (Icc a b), ‖M r‖ ≤ B)
    (t s : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (fundamentalMatrix M a b hab hM_meas hM_bound t s) v =
      ∑ j : Fin n, v j • fundamentalMatrixCol M a b hab hM_meas hM_bound s j t := by
  ext i
  simp [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_apply, Matrix.mulVec, dotProduct,
    EuclideanSpace.basisFun_apply, Pi.single_apply, fundamentalMatrix_apply, mul_comm]

/-- `Φ(t, s) e_j` equals `fundamentalMatrixCol ... s j t`. -/
theorem toEuclideanLin_fundamentalMatrix_single {n : ℕ}
    (M : ℝ → Matrix (Fin n) (Fin n) ℝ) (a b : ℝ)
    (hab : a ≤ b) (hM_meas : AEStronglyMeasurable M (volume.restrict (Icc a b)))
    {B : ℝ} (hM_bound : ∀ᵐ r ∂volume.restrict (Icc a b), ‖M r‖ ≤ B)
    (t s : ℝ) (j : Fin n) :
    Matrix.toEuclideanLin (fundamentalMatrix M a b hab hM_meas hM_bound t s)
      (EuclideanSpace.single j 1) =
    fundamentalMatrixCol M a b hab hM_meas hM_bound s j t := by
  rw [toEuclideanLin_fundamentalMatrix_eq_sum]
  simp

/-- Initial condition `Φ(s, s) = I_n` (equation (2.8b)). -/
@[simp]
theorem fundamentalMatrix_self {n : ℕ}
    (M : ℝ → Matrix (Fin n) (Fin n) ℝ) (a b : ℝ)
    (hab : a ≤ b) (hM_meas : AEStronglyMeasurable M (volume.restrict (Icc a b)))
    {B : ℝ} (hM_bound : ∀ᵐ r ∂volume.restrict (Icc a b), ‖M r‖ ≤ B)
    (s : ℝ) :
    fundamentalMatrix M a b hab hM_meas hM_bound s s = 1 := by
  ext i j
  simp only [fundamentalMatrix_apply, fundamentalMatrixCol, le_refl, ↓reduceIte, Matrix.one_apply]
  split_ifs with hs <;> simp_all

/-- Continuity of `t ↦ fundamentalMatrixCol ... s j t` on `[a, b]`. -/
theorem continuousOn_fundamentalMatrixCol {n : ℕ}
    (M : ℝ → Matrix (Fin n) (Fin n) ℝ) (a b : ℝ)
    (hab : a ≤ b) (hM_meas : AEStronglyMeasurable M (volume.restrict (Icc a b)))
    {B : ℝ} (hM_bound : ∀ᵐ r ∂volume.restrict (Icc a b), ‖M r‖ ≤ B)
    {s : ℝ} (hs : s ∈ Icc a b) (j : Fin n) :
    ContinuousOn (fundamentalMatrixCol M a b hab hM_meas hM_bound s j) (Icc a b) := by
  let hlip_sb := isCaratheodoryLipschitzOn_linearMatrixField hs.2
    (hM_meas.mono_measure (Measure.restrict_mono (Icc_subset_Icc_left hs.1) le_rfl))
    (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left hs.1) hM_bound)
  let hlip_as := isCaratheodoryLipschitzOn_linearMatrixField hs.1
    (hM_meas.mono_measure (Measure.restrict_mono (Icc_subset_Icc_right hs.2) le_rfl))
    (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hs.2) hM_bound)
  let f1 := hlip_sb.forwardSol (EuclideanSpace.single j 1)
  let f2 := hlip_as.backwardSol (EuclideanSpace.single j 1)
  intro t ht
  rcases lt_trichotomy t s with hlt | rfl | hgt
  · have hnhd : fundamentalMatrixCol M a b hab hM_meas hM_bound s j =ᶠ[𝓝[Icc a b] t] f2 := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with r hr
      simp [fundamentalMatrixCol, hs, not_le.mpr hr, f2]
    have hmem_nhd : Icc a s ∈ 𝓝[Icc a b] t :=
      mem_nhdsWithin.mpr ⟨Iio s, isOpen_Iio, hlt, fun x hx ↦ ⟨hx.2.1, le_of_lt hx.1⟩⟩
    exact ((hlip_as.continuousOn_backwardSol (EuclideanSpace.single j 1) t
      ⟨ht.1, le_of_lt hlt⟩).mono_of_mem_nhdsWithin hmem_nhd).congr_of_eventuallyEq hnhd
      (by simp [fundamentalMatrixCol, hs, not_le.mpr hlt])
  · have h1 : ContinuousWithinAt (fundamentalMatrixCol M a b hab hM_meas hM_bound t j)
        (Icc t b) t := by
      refine (hlip_sb.continuousOn_forwardSol (EuclideanSpace.single j 1) t
        (left_mem_Icc.mpr hs.2)).congr ?_ (by simp [fundamentalMatrixCol, hs])
      intro r hr; simp [fundamentalMatrixCol, hs, hr.1]
    have h2 : ContinuousWithinAt (fundamentalMatrixCol M a b hab hM_meas hM_bound t j)
        (Icc a t) t := by
      refine (hlip_as.continuousOn_backwardSol (EuclideanSpace.single j 1) t
        (right_mem_Icc.mpr hs.1)).congr ?_ (by simp [fundamentalMatrixCol, hs])
      intro r hr
      rcases eq_or_lt_of_le hr.2 with rfl | hlt'
      · simp [fundamentalMatrixCol, hs]
      · simp [fundamentalMatrixCol, hs, not_le.mpr hlt']
    have hunion : Icc t b ∪ Icc a t = Icc a b :=
      (union_comm _ _).trans (Icc_union_Icc_eq_Icc hs.1 hs.2)
    rw [← hunion]
    exact h1.union h2
  · have hnhd : fundamentalMatrixCol M a b hab hM_meas hM_bound s j =ᶠ[𝓝[Icc a b] t] f1 := by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with r hr
      simp [fundamentalMatrixCol, hs, le_of_lt hr, f1]
    have hmem_nhd : Icc s b ∈ 𝓝[Icc a b] t :=
      mem_nhdsWithin.mpr ⟨Ioi s, isOpen_Ioi, hgt, fun x hx ↦ ⟨le_of_lt hx.1, hx.2.2⟩⟩
    exact ((hlip_sb.continuousOn_forwardSol (EuclideanSpace.single j 1) t
      ⟨le_of_lt hgt, ht.2⟩).mono_of_mem_nhdsWithin hmem_nhd).congr_of_eventuallyEq hnhd
      (by simp [fundamentalMatrixCol, hs, le_of_lt hgt])

/-- Integral equation for `fundamentalMatrixCol ... s j t` for all `t, s ∈ [a, b]`:
`φ(t) = e_j + ∫ r in s..t, M(r) φ(r)`. -/
theorem fundamentalMatrixCol_eq_add_intervalIntegral {n : ℕ}
    (M : ℝ → Matrix (Fin n) (Fin n) ℝ) (a b : ℝ)
    (hab : a ≤ b) (hM_meas : AEStronglyMeasurable M (volume.restrict (Icc a b)))
    {B : ℝ} (hM_bound : ∀ᵐ r ∂volume.restrict (Icc a b), ‖M r‖ ≤ B)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ∀ j : Fin n,
      fundamentalMatrixCol M a b hab hM_meas hM_bound s j t =
        EuclideanSpace.single j 1 +
          ∫ r in s..t, linearMatrixField M r
            (fundamentalMatrixCol M a b hab hM_meas hM_bound s j r) := by
  intro j
  rcases le_total s t with hst | hts
  · let hlip_sb := isCaratheodoryLipschitzOn_linearMatrixField hs.2
      (hM_meas.mono_measure (Measure.restrict_mono (Icc_subset_Icc_left hs.1) le_rfl))
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left hs.1) hM_bound)
    have hfg : EqOn (fundamentalMatrixCol M a b hab hM_meas hM_bound s j)
        (hlip_sb.forwardSol (EuclideanSpace.single j 1)) (Icc s t) :=
      fun r hr ↦ by simp [fundamentalMatrixCol, hs, hr.1]
    have hcongr := intervalIntegral.integral_congr_ae (μ := volume) (a := s) (b := t)
      (f := fun r ↦ linearMatrixField M r
        (fundamentalMatrixCol M a b hab hM_meas hM_bound s j r))
      (g := fun r ↦ linearMatrixField M r
        (hlip_sb.forwardSol (EuclideanSpace.single j 1) r))
      (Eventually.of_forall fun r hr ↦ by
        rw [uIoc_of_le hst] at hr
        rw [hfg ⟨hr.1.le, hr.2⟩])
    have hf_eq := hlip_sb.forwardSol_eq_add_intervalIntegral
      (EuclideanSpace.single j 1) t ⟨hst, ht.2⟩
    rw [hfg ⟨hst, le_rfl⟩, hcongr]
    exact hf_eq
  · let hlip_as := isCaratheodoryLipschitzOn_linearMatrixField hs.1
      (hM_meas.mono_measure (Measure.restrict_mono (Icc_subset_Icc_right hs.2) le_rfl))
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hs.2) hM_bound)
    have hfg : EqOn (fundamentalMatrixCol M a b hab hM_meas hM_bound s j)
        (hlip_as.backwardSol (EuclideanSpace.single j 1)) (Icc t s) := by
      intro r hr
      rcases eq_or_lt_of_le hr.2 with rfl | hlt
      · simp [fundamentalMatrixCol, hs]
      · simp [fundamentalMatrixCol, hs, not_le.mpr hlt]
    have hcongr := intervalIntegral.integral_congr_ae (μ := volume) (a := t) (b := s)
      (f := fun r ↦ linearMatrixField M r
        (fundamentalMatrixCol M a b hab hM_meas hM_bound s j r))
      (g := fun r ↦ linearMatrixField M r
        (hlip_as.backwardSol (EuclideanSpace.single j 1) r))
      (Eventually.of_forall fun r hr ↦ by
        rw [uIoc_of_le hts] at hr
        rw [hfg ⟨hr.1.le, hr.2⟩])
    rw [intervalIntegral.integral_symm t s, hcongr, hfg ⟨le_rfl, hts⟩,
      hlip_as.backwardSol_eq_sub_intervalIntegral (EuclideanSpace.single j 1) t ⟨ht.1, hts⟩]
    abel

/-- Continuity of `t ↦ fundamentalMatrix M a b ... t s` on `[a, b]`. -/
theorem continuousOn_fundamentalMatrix {n : ℕ}
    (M : ℝ → Matrix (Fin n) (Fin n) ℝ) (a b : ℝ)
    (hab : a ≤ b) (hM_meas : AEStronglyMeasurable M (volume.restrict (Icc a b)))
    {B : ℝ} (hM_bound : ∀ᵐ r ∂volume.restrict (Icc a b), ‖M r‖ ≤ B)
    {s : ℝ} (hs : s ∈ Icc a b) :
    ContinuousOn (fun t ↦ fundamentalMatrix M a b hab hM_meas hM_bound t s) (Icc a b) := by
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
  exact (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp_continuousOn
    (continuousOn_fundamentalMatrixCol M a b hab hM_meas hM_bound hs j)

/-- **Cocycle / semigroup identity:** `Φ(t, r) * Φ(r, s) = Φ(t, s)` for all `t, r, s ∈ [a, b]`. -/
theorem fundamentalMatrix_mul_fundamentalMatrix {n : ℕ}
    (M : ℝ → Matrix (Fin n) (Fin n) ℝ) (a b : ℝ)
    (hab : a ≤ b) (hM_meas : AEStronglyMeasurable M (volume.restrict (Icc a b)))
    {B : ℝ} (hM_bound : ∀ᵐ r ∂volume.restrict (Icc a b), ‖M r‖ ≤ B)
    {t r s : ℝ} (ht : t ∈ Icc a b) (hr : r ∈ Icc a b) (hs : s ∈ Icc a b) :
    fundamentalMatrix M a b hab hM_meas hM_bound t r *
      fundamentalMatrix M a b hab hM_meas hM_bound r s =
    fundamentalMatrix M a b hab hM_meas hM_bound t s := by
  let hlip := isCaratheodoryLipschitzOn_linearMatrixField hab hM_meas hM_bound
  ext i j
  let lhs : ℝ → EuclideanSpace ℝ (Fin n) := fun τ ↦
    Matrix.toEuclideanLin (fundamentalMatrix M a b hab hM_meas hM_bound τ r)
      (fundamentalMatrixCol M a b hab hM_meas hM_bound s j r)
  let rhs : ℝ → EuclideanSpace ℝ (Fin n) :=
    fundamentalMatrixCol M a b hab hM_meas hM_bound s j
  have hlhs_eq : ∀ τ, lhs τ = ∑ k : Fin n,
      (fundamentalMatrixCol M a b hab hM_meas hM_bound s j r k) •
        fundamentalMatrixCol M a b hab hM_meas hM_bound r k τ :=
    fun τ ↦ toEuclideanLin_fundamentalMatrix_eq_sum M a b hab hM_meas hM_bound τ r _
  have hlhs_cont : ContinuousOn lhs (Icc a b) := by
    have : lhs = fun τ ↦ ∑ k : Fin n,
        (fundamentalMatrixCol M a b hab hM_meas hM_bound s j r k) •
          fundamentalMatrixCol M a b hab hM_meas hM_bound r k τ := funext hlhs_eq
    rw [this]
    exact continuousOn_sum (Finset.univ : Finset (Fin n)) fun k _ ↦
      (continuousOn_const (c := fundamentalMatrixCol M a b hab hM_meas hM_bound s j r k)).smul
        (continuousOn_fundamentalMatrixCol M a b hab hM_meas hM_bound hr k)
  have hlhs_int : ∀ τ ∈ Icc a b,
      lhs τ = rhs r + ∫ ρ in r..τ, linearMatrixField M ρ (lhs ρ) := by
    intro τ hτ
    rw [hlhs_eq τ]
    have hterm : ∀ k : Fin n,
        (fundamentalMatrixCol M a b hab hM_meas hM_bound s j r k) •
          fundamentalMatrixCol M a b hab hM_meas hM_bound r k τ =
        (fundamentalMatrixCol M a b hab hM_meas hM_bound s j r k) •
          EuclideanSpace.single k 1 +
          ∫ ρ in r..τ, linearMatrixField M ρ
            ((fundamentalMatrixCol M a b hab hM_meas hM_bound s j r k) •
              fundamentalMatrixCol M a b hab hM_meas hM_bound r k ρ) := by
      intro k
      rw [fundamentalMatrixCol_eq_add_intervalIntegral M a b hab hM_meas hM_bound hr hτ k,
        smul_add, ← intervalIntegral.integral_smul]
      congr 1
      refine intervalIntegral.integral_congr fun ρ _ ↦ ?_
      simp [linearMatrixField, map_smul]
    simp_rw [hterm, Finset.sum_add_distrib]
    have hsum0 : ∑ k : Fin n,
        (fundamentalMatrixCol M a b hab hM_meas hM_bound s j r k) •
          (EuclideanSpace.single k 1 : EuclideanSpace ℝ (Fin n)) = rhs r := by
      ext m; simp [rhs, Pi.single_apply]
    rw [hsum0]
    congr 1
    rw [← intervalIntegral_sum]
    · refine intervalIntegral.integral_congr fun ρ _ ↦ ?_
      rw [hlhs_eq ρ]
      simp [linearMatrixField, map_sum]
    · intro k _
      have hint_k := hlip.integrableOn_comp
        ((continuousOn_const (c := fundamentalMatrixCol M a b hab hM_meas hM_bound s j r k)).smul
          (continuousOn_fundamentalMatrixCol M a b hab hM_meas hM_bound hr k))
      rcases le_total r τ with hrτ | hτr
      · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hrτ).mpr
          (hint_k.mono_set (Icc_subset_Icc hr.1 hτ.2))
      · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hτr).mpr
          (hint_k.mono_set (Icc_subset_Icc hτ.1 hr.2))).symm
  have heq_t : lhs t = rhs t := by
    rcases le_total r t with hrt | htr
    · have hsub_rb : Icc r b ⊆ Icc a b := Icc_subset_Icc_left hr.1
      have hlip_rb := isCaratheodoryLipschitzOn_linearMatrixField hr.2
        (hM_meas.mono_measure (Measure.restrict_mono hsub_rb le_rfl))
        (ae_restrict_of_ae_restrict_of_subset hsub_rb hM_bound)
      have h1 := hlip_rb.eqOn_forwardSol_of_eq_add_intervalIntegral (hlhs_cont.mono hsub_rb)
        (fun τ hτ ↦ hlhs_int τ (hsub_rb hτ)) ⟨hrt, ht.2⟩
      have h2 := hlip_rb.eqOn_forwardSol_of_eq_add_intervalIntegral
        ((continuousOn_fundamentalMatrixCol M a b hab hM_meas hM_bound hs j).mono hsub_rb)
        (fun τ hτ ↦ by
          have hrs := fundamentalMatrixCol_eq_add_intervalIntegral
            M a b hab hM_meas hM_bound hs hr j
          have hτs := fundamentalMatrixCol_eq_add_intervalIntegral
            M a b hab hM_meas hM_bound hs (hsub_rb hτ) j
          have hadj : (∫ ρ in s..r, linearMatrixField M ρ
              (fundamentalMatrixCol M a b hab hM_meas hM_bound s j ρ)) +
              (∫ ρ in r..τ, linearMatrixField M ρ
                (fundamentalMatrixCol M a b hab hM_meas hM_bound s j ρ)) =
              ∫ ρ in s..τ, linearMatrixField M ρ
                (fundamentalMatrixCol M a b hab hM_meas hM_bound s j ρ) := by
            have hint_all := hlip.integrableOn_comp
              (continuousOn_fundamentalMatrixCol M a b hab hM_meas hM_bound hs j)
            refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
            · rcases le_total s r with hsr | hrs'
              · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hsr).mpr
                  (hint_all.mono_set (Icc_subset_Icc hs.1 hr.2))
              · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hrs').mpr
                  (hint_all.mono_set (Icc_subset_Icc hr.1 hs.2))).symm
            · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).mpr
                (hint_all.mono_set (Icc_subset_Icc hr.1 (hsub_rb hτ).2))
          change fundamentalMatrixCol M a b hab hM_meas hM_bound s j τ =
            fundamentalMatrixCol M a b hab hM_meas hM_bound s j r +
              ∫ ρ in r..τ, linearMatrixField M ρ
                (fundamentalMatrixCol M a b hab hM_meas hM_bound s j ρ)
          rw [hτs, hrs, ← hadj]
          abel) ⟨hrt, ht.2⟩
      exact h1.trans h2.symm
    · have hsub_ar : Icc a r ⊆ Icc a b := Icc_subset_Icc_right hr.2
      have hlip_ar := isCaratheodoryLipschitzOn_linearMatrixField hr.1
        (hM_meas.mono_measure (Measure.restrict_mono hsub_ar le_rfl))
        (ae_restrict_of_ae_restrict_of_subset hsub_ar hM_bound)
      have hlhs_back : ∀ τ ∈ Icc a r,
          lhs τ = rhs r - ∫ ρ in τ..r, linearMatrixField M ρ (lhs ρ) := by
        intro τ hτ
        rw [hlhs_int τ (hsub_ar hτ), intervalIntegral.integral_symm r τ, sub_neg_eq_add]
      have hrhs_back : ∀ τ ∈ Icc a r,
          rhs τ = rhs r - ∫ ρ in τ..r, linearMatrixField M ρ (rhs ρ) := by
        intro τ hτ
        have hτs := fundamentalMatrixCol_eq_add_intervalIntegral
          M a b hab hM_meas hM_bound hs (hsub_ar hτ) j
        have hrs := fundamentalMatrixCol_eq_add_intervalIntegral M a b hab hM_meas hM_bound hs hr j
        have hadj : (∫ ρ in s..τ, linearMatrixField M ρ
            (fundamentalMatrixCol M a b hab hM_meas hM_bound s j ρ)) +
            (∫ ρ in τ..r, linearMatrixField M ρ
              (fundamentalMatrixCol M a b hab hM_meas hM_bound s j ρ)) =
            ∫ ρ in s..r, linearMatrixField M ρ
              (fundamentalMatrixCol M a b hab hM_meas hM_bound s j ρ) := by
          have hint_all := hlip.integrableOn_comp
            (continuousOn_fundamentalMatrixCol M a b hab hM_meas hM_bound hs j)
          refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
          · rcases le_total s τ with hsτ | hτs'
            · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hsτ).mpr
                (hint_all.mono_set (Icc_subset_Icc hs.1 (hsub_ar hτ).2))
            · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hτs').mpr
                (hint_all.mono_set (Icc_subset_Icc (hsub_ar hτ).1 hs.2))).symm
          · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.2).mpr
              (hint_all.mono_set (Icc_subset_Icc (hsub_ar hτ).1 hr.2))
        change fundamentalMatrixCol M a b hab hM_meas hM_bound s j τ =
          fundamentalMatrixCol M a b hab hM_meas hM_bound s j r -
            ∫ ρ in τ..r, linearMatrixField M ρ
              (fundamentalMatrixCol M a b hab hM_meas hM_bound s j ρ)
        rw [hτs, hrs, ← hadj]
        abel
      have h1 := hlip_ar.eqOn_backwardSol_of_eq_sub_intervalIntegral (hlhs_cont.mono hsub_ar)
        hlhs_back ⟨ht.1, htr⟩
      have h2 := hlip_ar.eqOn_backwardSol_of_eq_sub_intervalIntegral
        ((continuousOn_fundamentalMatrixCol M a b hab hM_meas hM_bound hs j).mono hsub_ar)
        hrhs_back ⟨ht.1, htr⟩
      exact h1.trans h2.symm
  have hcomp := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) heq_t
  simpa [lhs, rhs, hlhs_eq t, Matrix.mul_apply, fundamentalMatrix_apply, mul_comm] using hcomp

/-- Invertibility of the fundamental matrix: `Φ(t, s) * Φ(s, t) = I_n`. -/
theorem fundamentalMatrix_mul_inv {n : ℕ}
    (M : ℝ → Matrix (Fin n) (Fin n) ℝ) (a b : ℝ)
    (hab : a ≤ b) (hM_meas : AEStronglyMeasurable M (volume.restrict (Icc a b)))
    {B : ℝ} (hM_bound : ∀ᵐ r ∂volume.restrict (Icc a b), ‖M r‖ ≤ B)
    {t s : ℝ} (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) :
    fundamentalMatrix M a b hab hM_meas hM_bound t s *
      fundamentalMatrix M a b hab hM_meas hM_bound s t = 1 := by
  rw [fundamentalMatrix_mul_fundamentalMatrix M a b hab hM_meas hM_bound ht hs ht,
    fundamentalMatrix_self]

/-- Continuity of `s ↦ fundamentalMatrix M a b ... t s` on `[a, b]`. -/
theorem continuousOn_fundamentalMatrix_right {n : ℕ}
    (M : ℝ → Matrix (Fin n) (Fin n) ℝ) (a b : ℝ)
    (hab : a ≤ b) (hM_meas : AEStronglyMeasurable M (volume.restrict (Icc a b)))
    {B : ℝ} (hM_bound : ∀ᵐ r ∂volume.restrict (Icc a b), ‖M r‖ ≤ B)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ContinuousOn (fun s ↦ fundamentalMatrix M a b hab hM_meas hM_bound t s) (Icc a b) := by
  let Φ_col : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun r ↦ fundamentalMatrix M a b hab hM_meas hM_bound r t
  have hΦ_col_cont : ContinuousOn Φ_col (Icc a b) :=
    continuousOn_fundamentalMatrix M a b hab hM_meas hM_bound ht
  have heq : EqOn (fun s ↦ fundamentalMatrix M a b hab hM_meas hM_bound t s)
      (fun s ↦ (Φ_col s).det⁻¹ • (Φ_col s).adjugate) (Icc a b) := by
    intro s hs
    dsimp only
    have hinv : (Φ_col s)⁻¹ = fundamentalMatrix M a b hab hM_meas hM_bound t s :=
      Matrix.inv_eq_right_inv (fundamentalMatrix_mul_inv M a b hab hM_meas hM_bound hs ht)
    rw [← hinv, Matrix.inv_def, Ring.inverse_eq_inv]
  refine ContinuousOn.congr ?_ heq
  intro s hs
  have hdet_ne : (Φ_col s).det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det
      (fundamentalMatrix_mul_inv M a b hab hM_meas hM_bound hs ht)
    simp [Φ_col, Matrix.det_mul, h0] at h1
  have hdet_cont : ContinuousWithinAt (fun r ↦ (Φ_col r).det) (Icc a b) s :=
    (continuous_id.matrix_det).continuousAt.comp_continuousWithinAt (hΦ_col_cont s hs)
  have hadj_cont : ContinuousWithinAt (fun r ↦ (Φ_col r).adjugate) (Icc a b) s :=
    (continuous_id.matrix_adjugate).continuousAt.comp_continuousWithinAt (hΦ_col_cont s hs)
  exact (hdet_cont.inv₀ hdet_ne).smul hadj_cont

/-- Exponential operator-norm bound `‖Φ(t, s)‖ ≤ exp (max B 0 * |t - s|)` on `[a, b]`. -/
theorem norm_fundamentalMatrix_le {n : ℕ}
    (M : ℝ → Matrix (Fin n) (Fin n) ℝ) (a b : ℝ)
    (hab : a ≤ b) (hM_meas : AEStronglyMeasurable M (volume.restrict (Icc a b)))
    {B : ℝ} (hM_bound : ∀ᵐ r ∂volume.restrict (Icc a b), ‖M r‖ ≤ B)
    {t s : ℝ} (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) :
    ‖fundamentalMatrix M a b hab hM_meas hM_bound t s‖ ≤
      Real.exp (max B 0 * |t - s|) := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _) fun v ↦ ?_
  rw [Matrix.toEuclideanCLM_apply]
  let B₀ : ℝ := max B 0
  have hB₀ : 0 ≤ B₀ := le_max_right B 0
  let φ : ℝ → EuclideanSpace ℝ (Fin n) := fun r ↦
    Matrix.toEuclideanLin (fundamentalMatrix M a b hab hM_meas hM_bound r s) v
  have hφ_eq : ∀ r ∈ Icc a b,
      φ r = v + ∫ ρ in s..r, linearMatrixField M ρ (φ ρ) := by
    intro r hr
    simp only [φ, toEuclideanLin_fundamentalMatrix_eq_sum]
    have hterm : ∀ j : Fin n,
        v j • fundamentalMatrixCol M a b hab hM_meas hM_bound s j r =
        v j • EuclideanSpace.single j 1 +
          ∫ ρ in s..r, linearMatrixField M ρ
            (v j • fundamentalMatrixCol M a b hab hM_meas hM_bound s j ρ) := by
      intro j
      rw [fundamentalMatrixCol_eq_add_intervalIntegral M a b hab hM_meas hM_bound hs hr j,
        smul_add, ← intervalIntegral.integral_smul]
      congr 1
      refine intervalIntegral.integral_congr fun ρ _ ↦ ?_
      simp [linearMatrixField, map_smul]
    simp_rw [hterm, Finset.sum_add_distrib]
    have hv : ∑ j : Fin n, v j • (EuclideanSpace.single j 1 : EuclideanSpace ℝ (Fin n)) = v := by
      ext m; simp [Pi.single_apply]
    rw [hv]
    congr 1
    rw [← intervalIntegral_sum]
    · refine intervalIntegral.integral_congr fun ρ _ ↦ ?_
      simp [linearMatrixField, map_sum]
    · intro j _
      let hlip := isCaratheodoryLipschitzOn_linearMatrixField hab hM_meas hM_bound
      have hint_j := hlip.integrableOn_comp ((continuousOn_const (c := v j)).smul
        (continuousOn_fundamentalMatrixCol M a b hab hM_meas hM_bound hs j))
      rcases le_total s r with hsr | hrs
      · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hsr).mpr
          (hint_j.mono_set (Icc_subset_Icc hs.1 hr.2))
      · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hrs).mpr
          (hint_j.mono_set (Icc_subset_Icc hr.1 hs.2))).symm
  have hφ_cont : ContinuousOn φ (Icc a b) := by
    have : φ = fun r ↦ ∑ j : Fin n,
        v j • fundamentalMatrixCol M a b hab hM_meas hM_bound s j r :=
      funext fun r ↦ toEuclideanLin_fundamentalMatrix_eq_sum M a b hab hM_meas hM_bound r s v
    rw [this]
    exact continuousOn_sum (Finset.univ : Finset (Fin n)) fun j _ ↦
      (continuousOn_const (c := v j)).smul
        (continuousOn_fundamentalMatrixCol M a b hab hM_meas hM_bound hs j)
  rcases le_total s t with hst | hts
  · have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
    have hgr : ∀ r ∈ Icc s t, ‖φ r‖ ≤ ‖v‖ + ∫ ρ in s..r, B₀ * ‖φ ρ‖ := by
      intro r hr
      rw [hφ_eq r (hsub hr)]
      calc ‖v + ∫ ρ in s..r, linearMatrixField M ρ (φ ρ)‖
        _ ≤ ‖v‖ + ‖∫ ρ in s..r, linearMatrixField M ρ (φ ρ)‖ := norm_add_le _ _
        _ ≤ ‖v‖ + ∫ ρ in s..r, B₀ * ‖φ ρ‖ := by
            gcongr
            have hnorm_ii : IntervalIntegrable (fun ρ ↦ B₀ * ‖φ ρ‖) volume s r :=
              (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
                ((continuousOn_const.mul (hφ_cont.norm.mono (hsub.trans'
                  (Icc_subset_Icc_right hr.2)))).integrableOn_Icc)
            refine intervalIntegral.norm_integral_le_of_norm_le hr.1 ?_ hnorm_ii
            filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hM_bound] with ρ hρB hρsr
            have hρab : ρ ∈ Icc a b := hsub ⟨hρsr.1.le, hρsr.2.trans hr.2⟩
            have h1 : ‖linearMatrixField M ρ (φ ρ)‖ ≤ ‖M ρ‖ * ‖φ ρ‖ := by
              rw [linearMatrixField, ← Matrix.toEuclideanCLM_apply,
                ← Matrix.l2_opNorm_toEuclideanCLM]
              exact ContinuousLinearMap.le_opNorm _ _
            exact h1.trans (mul_le_mul_of_nonneg_right
              ((hρB hρab).trans (le_max_left B 0)) (norm_nonneg _))
    have hbound := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
      (hφ_cont.norm.mono hsub) (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (Eventually.of_forall fun _ ↦ hB₀) hgr t ⟨hst, le_rfl⟩
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - s) B₀] at hbound
    rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    calc ‖φ t‖
      _ ≤ ‖v‖ * Real.exp (B₀ * (t - s)) := hbound
      _ = Real.exp (B₀ * (t - s)) * ‖v‖ := mul_comm _ _
  · have hsub : Icc t s ⊆ Icc a b := Icc_subset_Icc ht.1 hs.2
    have hgr : ∀ r ∈ Icc t s, ‖φ r‖ ≤ ‖v‖ + ∫ ρ in r..s, B₀ * ‖φ ρ‖ := by
      intro r hr
      rw [hφ_eq r (hsub hr), intervalIntegral.integral_symm r s]
      calc ‖v + -∫ ρ in r..s, linearMatrixField M ρ (φ ρ)‖
        _ ≤ ‖v‖ + ‖∫ ρ in r..s, linearMatrixField M ρ (φ ρ)‖ := by
            simpa using norm_add_le v (-∫ ρ in r..s, linearMatrixField M ρ (φ ρ))
        _ ≤ ‖v‖ + ∫ ρ in r..s, B₀ * ‖φ ρ‖ := by
            gcongr
            have hnorm_ii : IntervalIntegrable (fun ρ ↦ B₀ * ‖φ ρ‖) volume r s :=
              (intervalIntegrable_iff_integrableOn_Icc_of_le hr.2).mpr
                ((continuousOn_const.mul (hφ_cont.norm.mono (hsub.trans'
                  (Icc_subset_Icc_left hr.1)))).integrableOn_Icc)
            refine intervalIntegral.norm_integral_le_of_norm_le hr.2 ?_ hnorm_ii
            filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hM_bound] with ρ hρB hρrs
            have hρab : ρ ∈ Icc a b := hsub ⟨hr.1.trans hρrs.1.le, hρrs.2⟩
            have h1 : ‖linearMatrixField M ρ (φ ρ)‖ ≤ ‖M ρ‖ * ‖φ ρ‖ := by
              rw [linearMatrixField, ← Matrix.toEuclideanCLM_apply,
                ← Matrix.l2_opNorm_toEuclideanCLM]
              exact ContinuousLinearMap.le_opNorm _ _
            exact h1.trans (mul_le_mul_of_nonneg_right
              ((hρB hρab).trans (le_max_left B 0)) (norm_nonneg _))
    have hbound := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1_right
      (hφ_cont.norm.mono hsub) (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (Eventually.of_forall fun _ ↦ hB₀) hgr t ⟨le_rfl, hts⟩
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (s - t) B₀] at hbound
    rw [abs_of_nonpos (sub_nonpos.mpr hts), neg_sub]
    calc ‖φ t‖
      _ ≤ ‖v‖ * Real.exp (B₀ * (s - t)) := hbound
      _ = Real.exp (B₀ * (s - t)) * ‖v‖ := mul_comm _ _

end FundamentalMatrix

end Papers.arxiv_1803_08386
