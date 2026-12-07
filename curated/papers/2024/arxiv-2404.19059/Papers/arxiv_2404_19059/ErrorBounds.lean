module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Bochacik, Paweł Przybyłowicz,
   "Convergence and stability of randomized implicit two-stage Runge-Kutta schemes",
   arXiv:2404.19059, https://arxiv.org/abs/2404.19059v1, DOI:
   https://doi.org/10.1007/s10543-024-01050-9. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_19059.Defs
public import Papers.arxiv_2404_19059.ODEBounds
public import Papers.arxiv_2404_19059.QuadratureMartingale
public import Papers.arxiv_2404_19059.SchemeExistence

import PaperLib.NumericalAnalysis.TimeIntegration.DiscreteGronwall
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Maximal `L^p` Error Bounds for Randomized Implicit RK2 Schemes

Formalizes Theorems 1 and 2 of
Bochacik–Przybyłowicz (`arXiv:2404.19059v1`), establishing `O(h ^ (ϱ + 1 / 2))` maximal `L^p`
convergence on the mesh for both the semi-implicit scheme `(S1)` and the implicit scheme `(S2)`
across the full implicit contractivity regime `L * h < 1`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `implicitContractionFactor`, `inv_one_sub_mul_gridStep_le`: step-size-independent bound
  `M(a, b, L) ≥ (1 - L * h)⁻¹` valid for all `n ≥ 1` with `L * h < 1`.
- `s1ErrorConst`, `s2ErrorConst`: explicit error constants depending only on
  `(a, b, d, K, L, ϱ, p)`.
- `eLpNorm_sup_sub_s1_le`, `theorem_error_1`: maximal `L^p` error bound for `(S1)` (Theorem 1).
- `eLpNorm_sup_sub_s2_le`, `theorem_error_2`: maximal `L^p` error bound for `(S2)` (Theorem 2).

## Source correspondence

- `main.tex` (`arXiv:2404.19059v1`), Section 2.3.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace Papers.arxiv_2404_19059

section Constants

/-- Finite uniform upper bound on `(1 - L * gridStep a b n)⁻¹` over all `n ≥ 1` with
`L * gridStep a b n < 1`. Equals `2` whenever `L * h ≤ 1 / 2`, plus the finitely many indices
`m ∈ [1, ⌊2 * L * (b - a)⌋₊]` where `1 / 2 < L * gridStep a b m < 1`. -/
noncomputable def implicitContractionFactor (a b L : ℝ) : ℝ :=
  2 + ∑ m ∈ Finset.Icc 1 ⌊2 * L * (b - a)⌋₊,
    if L * gridStep a b m < 1 then (1 - L * gridStep a b m)⁻¹ else 0

/-- Definitional unfolding of `implicitContractionFactor`. -/
lemma implicitContractionFactor_def (a b L : ℝ) :
    implicitContractionFactor a b L =
      2 + ∑ m ∈ Finset.Icc 1 ⌊2 * L * (b - a)⌋₊,
        if L * gridStep a b m < 1 then (1 - L * gridStep a b m)⁻¹ else 0 := by rfl

/-- Lower bound `2 ≤ implicitContractionFactor a b L`. -/
lemma two_le_implicitContractionFactor (a b L : ℝ) :
    2 ≤ implicitContractionFactor a b L := by
  rw [implicitContractionFactor_def]
  have hsum : 0 ≤ ∑ m ∈ Finset.Icc 1 ⌊2 * L * (b - a)⌋₊,
      if L * gridStep a b m < 1 then (1 - L * gridStep a b m)⁻¹ else 0 := by
    refine Finset.sum_nonneg fun m _ ↦ ?_
    split_ifs with hlt
    · exact inv_nonneg.mpr (sub_pos.mpr hlt).le
    · exact le_rfl
  linarith

/-- Positivity of `implicitContractionFactor a b L`. -/
lemma implicitContractionFactor_pos (a b L : ℝ) :
    0 < implicitContractionFactor a b L :=
  lt_of_lt_of_le (by norm_num) (two_le_implicitContractionFactor a b L)

/-- Uniform bound `(1 - L * gridStep a b n)⁻¹ ≤ implicitContractionFactor a b L` valid for all
`0 < n` with `L * gridStep a b n < 1`. -/
lemma inv_one_sub_mul_gridStep_le {a b L : ℝ} {n : ℕ} (hn : 0 < n)
    (hLh : L * gridStep a b n < 1) :
    (1 - L * gridStep a b n)⁻¹ ≤ implicitContractionFactor a b L := by
  by_cases hhalf : L * gridStep a b n ≤ 1 / 2
  · have hge : (1 / 2 : ℝ) ≤ 1 - L * gridStep a b n := by linarith
    have hinv : (1 - L * gridStep a b n)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) hge
    have hinv2 : (1 - L * gridStep a b n)⁻¹ ≤ 2 := by simpa using hinv
    exact hinv2.trans (two_le_implicitContractionFactor a b L)
  · have hgt : 1 / 2 < L * gridStep a b n := lt_of_not_ge hhalf
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn_lt : (n : ℝ) < 2 * L * (b - a) := by
      rw [gridStep_def, ← mul_div_assoc, lt_div_iff₀ hn_pos] at hgt
      linarith
    have hmem : n ∈ Finset.Icc 1 ⌊2 * L * (b - a)⌋₊ :=
      Finset.mem_Icc.mpr ⟨hn, Nat.le_floor hn_lt.le⟩
    let g : ℕ → ℝ := fun m ↦ if L * gridStep a b m < 1 then (1 - L * gridStep a b m)⁻¹ else 0
    have hg_nn : ∀ m ∈ Finset.Icc 1 ⌊2 * L * (b - a)⌋₊, 0 ≤ g m := fun m _ ↦ by
      dsimp only [g]
      split_ifs with hm
      · exact inv_nonneg.mpr (sub_pos.mpr hm).le
      · exact le_rfl
    have hle_sum : g n ≤ ∑ m ∈ Finset.Icc 1 ⌊2 * L * (b - a)⌋₊, g m :=
      Finset.single_le_sum hg_nn hmem
    have hgn : g n = (1 - L * gridStep a b n)⁻¹ := by simp [g, hLh]
    rw [implicitContractionFactor_def]
    linarith

/-- Explicit constant `C(a, b, d, K, L, ϱ, p)` for the maximal `L^p` error bound of `(S1)`. -/
noncomputable def s1ErrorConst (a b : ℝ) (d : ℕ) (K L ϱ p : ℝ) : ℝ :=
  Real.exp (implicitContractionFactor a b L * L * (b - a)) *
    (quadratureBoundConst a b d K L ϱ p +
      Real.sqrt (b - a) * (b - a) * L * implicitContractionFactor a b L *
        (odeDerivHolderConst a b K L ϱ / (ϱ + 1)))

/-- Definitional unfolding of `s1ErrorConst`. -/
lemma s1ErrorConst_def (a b : ℝ) (d : ℕ) (K L ϱ p : ℝ) :
    s1ErrorConst a b d K L ϱ p =
      Real.exp (implicitContractionFactor a b L * L * (b - a)) *
        (quadratureBoundConst a b d K L ϱ p +
          Real.sqrt (b - a) * (b - a) * L * implicitContractionFactor a b L *
            (odeDerivHolderConst a b K L ϱ / (ϱ + 1))) := by rfl

/-- Positivity of `s1ErrorConst a b d K L ϱ p` for `a < b`, `0 ≤ K`, `0 < L`, `0 < ϱ`, `1 < p`. -/
lemma s1ErrorConst_pos {a b : ℝ} (hab : a < b) (d : ℕ) {K L ϱ p : ℝ}
    (hK : 0 ≤ K) (hL : 0 < L) (hϱ : 0 < ϱ) (hp : 1 < p) :
    0 < s1ErrorConst a b d K L ϱ p := by
  rw [s1ErrorConst_def]
  have hQ := quadratureBoundConst_pos hab d (ϱ := ϱ) hK hL hp
  have hM := (implicitContractionFactor_pos a b L).le
  have hC := odeDerivHolderConst_nonneg hab.le hK hL.le ϱ
  have hba : 0 ≤ b - a := (sub_pos.mpr hab).le
  have hadd : 0 ≤ Real.sqrt (b - a) * (b - a) * L * implicitContractionFactor a b L *
      (odeDerivHolderConst a b K L ϱ / (ϱ + 1)) := by positivity
  exact mul_pos (Real.exp_pos _) (lt_of_lt_of_le hQ (le_add_of_nonneg_right hadd))

/-- Explicit constant `C(a, b, d, K, L, ϱ, p)` for the maximal `L^p` error bound of `(S2)`. -/
noncomputable def s2ErrorConst (a b : ℝ) (d : ℕ) (K L ϱ p : ℝ) : ℝ :=
  Real.exp (implicitContractionFactor a b L * L * (b - a)) *
    implicitContractionFactor a b L *
      (quadratureBoundConst a b d K L ϱ p +
        Real.sqrt (b - a) * (b - a) * L * (odeDerivHolderConst a b K L ϱ / (ϱ + 1)))

/-- Definitional unfolding of `s2ErrorConst`. -/
lemma s2ErrorConst_def (a b : ℝ) (d : ℕ) (K L ϱ p : ℝ) :
    s2ErrorConst a b d K L ϱ p =
      Real.exp (implicitContractionFactor a b L * L * (b - a)) *
        implicitContractionFactor a b L *
          (quadratureBoundConst a b d K L ϱ p +
            Real.sqrt (b - a) * (b - a) * L * (odeDerivHolderConst a b K L ϱ / (ϱ + 1))) := by
  rfl

/-- Positivity of `s2ErrorConst a b d K L ϱ p` for `a < b`, `0 ≤ K`, `0 < L`, `0 < ϱ`, `1 < p`. -/
lemma s2ErrorConst_pos {a b : ℝ} (hab : a < b) (d : ℕ) {K L ϱ p : ℝ}
    (hK : 0 ≤ K) (hL : 0 < L) (hϱ : 0 < ϱ) (hp : 1 < p) :
    0 < s2ErrorConst a b d K L ϱ p := by
  rw [s2ErrorConst_def]
  have hQ := quadratureBoundConst_pos hab d (ϱ := ϱ) hK hL hp
  have hM := implicitContractionFactor_pos a b L
  have hC := odeDerivHolderConst_nonneg hab.le hK hL.le ϱ
  have hba : 0 ≤ b - a := (sub_pos.mpr hab).le
  have hadd : 0 ≤ Real.sqrt (b - a) * (b - a) * L *
      (odeDerivHolderConst a b K L ϱ / (ϱ + 1)) := by positivity
  exact mul_pos (mul_pos (Real.exp_pos _) hM) (lt_of_lt_of_le hQ (le_add_of_nonneg_right hadd))

end Constants

section SharedHelpers

private lemma sum_Icc_sub_pred {G : Type*} [AddCommGroup G] (g : ℕ → G) (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 k, (g j - g (j - 1)) = g k - g 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
      ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; omega]
    rw [Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]
    abel

private lemma gridStep_rpow_add_one_le {a b ϱ : ℝ} (hab : a < b) {n : ℕ}
    (hn : 0 < n) :
    gridStep a b n ^ (ϱ + 1) ≤ Real.sqrt (b - a) * gridStep a b n ^ (ϱ + 1 / 2) := by
  have hstep_pos : 0 < gridStep a b n := gridStep_pos hab hn
  have hstep_le : gridStep a b n ≤ b - a := by
    rw [gridStep_def]
    exact div_le_self (sub_nonneg.mpr hab.le) (by exact_mod_cast hn)
  have hhalf : gridStep a b n ^ (1 / 2 : ℝ) ≤ Real.sqrt (b - a) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow hstep_pos.le hstep_le (by norm_num)
  have hsplit : gridStep a b n ^ (ϱ + 1) =
      gridStep a b n ^ (1 / 2 : ℝ) * gridStep a b n ^ (ϱ + 1 / 2) := by
    rw [← Real.rpow_add hstep_pos]
    congr 1
    ring
  rw [hsplit]
  exact mul_le_mul_of_nonneg_right hhalf (Real.rpow_nonneg hstep_pos.le _)

private lemma eLpNorm_sup_sub_meas {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a b : ℝ} {n d : ℕ} (z : ℝ → EuclideanSpace ℝ (Fin d))
    {V : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hV_meas : ∀ j ≤ n, Measurable (V j)) :
    AEStronglyMeasurable (fun ω ↦ Finset.sup' (Finset.Icc 0 n)
      ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le n)⟩
      (fun j ↦ ‖z (gridPoint a b n j) - V j ω‖)) μ := by
  have hne : (Finset.Icc 0 n).Nonempty := ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le n)⟩
  have hterm : ∀ j ∈ Finset.Icc 0 n, Measurable (fun ω ↦ ‖z (gridPoint a b n j) - V j ω‖) := by
    intro j hj
    have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
    exact (measurable_const.sub (hV_meas j hjn)).norm
  have hsup : Measurable (fun ω ↦ Finset.sup' (Finset.Icc 0 n) hne
      (fun j ↦ ‖z (gridPoint a b n j) - V j ω‖)) := by
    have heq : (fun ω ↦ Finset.sup' (Finset.Icc 0 n) hne
          (fun j ↦ ‖z (gridPoint a b n j) - V j ω‖)) =
        Finset.sup' (Finset.Icc 0 n) hne (fun j ω ↦ ‖z (gridPoint a b n j) - V j ω‖) := by
      ext ω
      exact (Finset.sup'_apply hne (fun j ω ↦ ‖z (gridPoint a b n j) - V j ω‖) ω).symm
    rw [heq]
    exact Finset.measurable_sup' hne hterm
  exact hsup.aestronglyMeasurable

private lemma eLpNorm_affine_quadrature_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [μ.IsComplete] {a b : ℝ} (hab : a < b) {d : ℕ}
    {K L ϱ p E D : ℝ} (hK : 0 ≤ K) (hL : 0 < L) (hϱ : ϱ ∈ Set.Ioc 0 1) (hp : 1 < p)
    (hE : 0 ≤ E) (hD : 0 ≤ D) {τ : ℕ → Ω → ℝ} (hτ : IsUniformIID μ τ) {n : ℕ} (hn : 0 < n)
    {η : EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : InClassF a b d K L ϱ η f) {z : ℝ → EuclideanSpace ℝ (Fin d)}
    (hz : IsODESolution a b d η f z) {err : Ω → ℝ}
    (herr_aesm : AEStronglyMeasurable err μ) (herr_nn : ∀ ω, 0 ≤ err ω)
    (herr_ae : ∀ᵐ ω ∂μ, err ω ≤ E * (Finset.sup' (Finset.Icc 1 n)
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
      (fun k ↦ ‖quadratureErrorSum a b n d τ f z k ω‖) + D * gridStep a b n ^ (ϱ + 1 / 2))) :
    eLpNorm err (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (E * (quadratureBoundConst a b d K L ϱ p + D) *
        gridStep a b n ^ (ϱ + 1 / 2)) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by
    simp [ENNReal.ofReal_eq_zero, (zero_lt_one.trans hp).not_ge]
  have hp_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le
  have hne1 : (Finset.Icc 1 n).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
  set S1Max : Ω → ℝ := fun ω ↦ Finset.sup' (Finset.Icc 1 n) hne1
    (fun k ↦ ‖quadratureErrorSum a b n d τ f z k ω‖)
  have hrpow_nn : 0 ≤ gridStep a b n ^ (ϱ + 1 / 2) :=
    Real.rpow_nonneg (gridStep_pos hab hn).le _
  set Cadd : ℝ := E * (D * gridStep a b n ^ (ϱ + 1 / 2))
  have hCadd_nn : 0 ≤ Cadd := by positivity
  have hmono : eLpNorm err (ENNReal.ofReal p) μ ≤
      eLpNorm ((E • S1Max) + fun _ : Ω ↦ Cadd) (ENNReal.ofReal p) μ := by
    refine eLpNorm_mono_ae_real herr_aesm ?_
    filter_upwards [herr_ae] with ω hω
    rw [Real.norm_of_nonneg (herr_nn ω)]
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Cadd, mul_add] using hω
  have hadd := eLpNorm_add_le (f := E • S1Max) (g := fun _ : Ω ↦ Cadd) (μ := μ) hp1
  have hsmul : eLpNorm (E • S1Max) (ENNReal.ofReal p) μ =
      ENNReal.ofReal E * eLpNorm S1Max (ENNReal.ofReal p) μ := by
    rw [eLpNorm_const_smul, Real.eNorm_of_nonneg hE]
  have hS1 := eLpNorm_sup_quadratureErrorSum_le hab hK hL hϱ hp hτ hn hF hz
  have hconst : eLpNorm (fun _ : Ω ↦ Cadd) (ENNReal.ofReal p) μ = ENNReal.ofReal Cadd := by
    rw [eLpNorm_const' Cadd hp0 hp_top, measure_univ, ENNReal.one_rpow, mul_one,
      Real.eNorm_of_nonneg hCadd_nn]
  have hQ_nn : 0 ≤ quadratureBoundConst a b d K L ϱ p :=
    quadratureBoundConst_nonneg hab.le d hK hL.le hp
  calc eLpNorm err (ENNReal.ofReal p) μ
      ≤ eLpNorm (E • S1Max) (ENNReal.ofReal p) μ +
          eLpNorm (fun _ : Ω ↦ Cadd) (ENNReal.ofReal p) μ := hmono.trans hadd
    _ ≤ ENNReal.ofReal E *
          ENNReal.ofReal (quadratureBoundConst a b d K L ϱ p * gridStep a b n ^ (ϱ + 1 / 2)) +
          ENNReal.ofReal Cadd := by rw [hsmul, hconst]; gcongr
    _ = ENNReal.ofReal (E * (quadratureBoundConst a b d K L ϱ p * gridStep a b n ^ (ϱ + 1 / 2))) +
          ENNReal.ofReal Cadd := by rw [← ENNReal.ofReal_mul hE]
    _ = ENNReal.ofReal (E * (quadratureBoundConst a b d K L ϱ p * gridStep a b n ^ (ϱ + 1 / 2)) +
          Cadd) := (ENNReal.ofReal_add (by positivity) hCadd_nn).symm
    _ = ENNReal.ofReal (E * (quadratureBoundConst a b d K L ϱ p + D) *
          gridStep a b n ^ (ϱ + 1 / 2)) := by
        congr 1; dsimp only [Cadd]; ring

end SharedHelpers

section S1ErrorBound

private lemma s1_pathwise_error_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {τ : ℕ → Ω → ℝ} {a b : ℝ} (hab : a < b) {n d : ℕ} (hn : 0 < n)
    {K L ϱ : ℝ} (hL : 0 < L) (hϱ : ϱ ∈ Set.Ioc 0 1) (hLh : L * gridStep a b n < 1)
    {η : EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : InClassF a b d K L ϱ η f) {z : ℝ → EuclideanSpace ℝ (Fin d)}
    (hz : IsODESolution a b d η f z) {vTau V : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hS1 : IsS1Sol μ τ a b n d η f vTau V)
    {ω : Ω} (hτ_mem : ∀ j ∈ Finset.Icc 1 n, τ j ω ∈ Set.Icc (0 : ℝ) 1)
    (hvTau_eq : ∀ j ∈ Finset.Icc 1 n, vTau j ω = V (j - 1) ω +
      (τ j ω * gridStep a b n) • f (randGridPoint a b n τ j ω) (vTau j ω))
    (hV_eq : ∀ j ∈ Finset.Icc 1 n, V j ω = V (j - 1) ω +
      gridStep a b n • f (randGridPoint a b n τ j ω) (vTau j ω)) :
    Finset.sup' (Finset.Icc 0 n) ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le n)⟩
        (fun j ↦ ‖z (gridPoint a b n j) - V j ω‖) ≤
      Real.exp (implicitContractionFactor a b L * L * (b - a)) *
        (Finset.sup' (Finset.Icc 1 n) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
            (fun k ↦ ‖quadratureErrorSum a b n d τ f z k ω‖) +
          (b - a) * L * implicitContractionFactor a b L *
            (odeDerivHolderConst a b K L ϱ / (ϱ + 1)) * gridStep a b n ^ (ϱ + 1)) := by
  have hF' := (inClassF_iff a b d K L ϱ η f).mp hF
  have hK : 0 ≤ K := (norm_nonneg η).trans hF'.1
  have hz' := (isODESolution_iff a b d η f z).mp hz
  have hS1_0 : V 0 ω = η := congrFun ((isS1Sol_iff μ τ a b n d η f vTau V).mp hS1).1 ω
  set h := gridStep a b n
  have hh_pos : 0 < h := gridStep_pos hab hn
  set M := implicitContractionFactor a b L
  have hM_ge : (1 - L * h)⁻¹ ≤ M := inv_one_sub_mul_gridStep_le hn hLh
  have hM_nn : 0 ≤ M := (implicitContractionFactor_pos a b L).le
  set C₂ := odeDerivHolderConst a b K L ϱ
  have hC₂_nn : 0 ≤ C₂ := odeDerivHolderConst_nonneg hab.le hK hL.le ϱ
  have hϱ1_pos : 0 < ϱ + 1 := by linarith [hϱ.1]
  have hne0 : ∀ m, (Finset.Icc 0 m).Nonempty := fun m ↦ ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le m)⟩
  have hne1 : (Finset.Icc 1 n).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
  set u : ℕ → ℝ := fun m ↦ Finset.sup' (Finset.Icc 0 m) (hne0 m)
    (fun j ↦ ‖z (gridPoint a b n j) - V j ω‖)
  set S1Max := Finset.sup' (Finset.Icc 1 n) hne1
    (fun k ↦ ‖quadratureErrorSum a b n d τ f z k ω‖)
  have hS1Max_nn : 0 ≤ S1Max :=
    le_trans (norm_nonneg _)
      (Finset.le_sup' (fun k ↦ ‖quadratureErrorSum a b n d τ f z k ω‖)
        (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩))
  have hu_nn : ∀ m, 0 ≤ u m := fun m ↦
    le_trans (norm_nonneg _)
      (Finset.le_sup' (fun j ↦ ‖z (gridPoint a b n j) - V j ω‖)
        (Finset.left_mem_Icc.mpr (Nat.zero_le m)))
  have hstage_le : ∀ j ∈ Finset.Icc 1 n,
      ‖z (randGridPoint a b n τ j ω) - vTau j ω‖ ≤
        M * ((C₂ / (ϱ + 1)) * h ^ (ϱ + 1) + u (j - 1)) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
    set t₀ := gridPoint a b n (j - 1)
    set t₁ := gridPoint a b n j
    set θ := randGridPoint a b n τ j ω
    have ht₀_Icc : t₀ ∈ Set.Icc a b := gridPoint_mem_Icc hab.le hn ((Nat.sub_le j 1).trans hjn)
    have hθ_sub : θ ∈ Set.Icc t₀ t₁ :=
      randGridPoint_mem_Icc_subinterval hab.le hj1 (hτ_mem j hj)
    have hθ_Icc : θ ∈ Set.Icc a b := randGridPoint_mem_Icc hab.le hn hj1 hjn (hτ_mem j hj)
    have ht₁_sub_t₀ : t₁ - t₀ = h := by
      dsimp only [t₀, t₁]
      conv_lhs => arg 1; rw [← Nat.sub_add_cancel hj1, gridPoint_succ]
      ring
    have hθ_sub_t₀ : θ - t₀ = τ j ω * h := by dsimp only [θ, t₀]; rw [randGridPoint_def]; ring
    have hquad := norm_z_sub_sub_smul_deriv_le hL.le hϱ hF hz ht₀_Icc hθ_Icc hθ_sub.1 hθ_sub.2
    rw [hθ_sub_t₀, ht₁_sub_t₀] at hquad
    have hprev_le : ‖z t₀ - V (j - 1) ω‖ ≤ u (j - 1) :=
      Finset.le_sup' (fun i ↦ ‖z (gridPoint a b n i) - V i ω‖)
        (Finset.right_mem_Icc.mpr (Nat.zero_le (j - 1)))
    have hlip : ‖(τ j ω * h) • (f θ (z θ) - f θ (vTau j ω))‖ ≤
        (L * h) * ‖z θ - vTau j ω‖ := by
      have hτ_nn : 0 ≤ τ j ω := (hτ_mem j hj).1
      have hτ_le1 : τ j ω ≤ 1 := (hτ_mem j hj).2
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hτ_nn hh_pos.le)]
      calc (τ j ω * h) * ‖f θ (z θ) - f θ (vTau j ω)‖
          ≤ (1 * h) * (L * ‖z θ - vTau j ω‖) := by
            gcongr; exact hF'.2.2.2.2 θ hθ_Icc (z θ) (vTau j ω)
        _ = (L * h) * ‖z θ - vTau j ω‖ := by ring
    have hhv : vTau j ω = V (j - 1) ω + (τ j ω * h) • f θ (vTau j ω) := hvTau_eq j hj
    have hsplit : z θ - vTau j ω =
        (z θ - z t₀ - (τ j ω * h) • f θ (z θ)) + (z t₀ - V (j - 1) ω) +
          (τ j ω * h) • (f θ (z θ) - f θ (vTau j ω)) := by
      calc z θ - vTau j ω
          = z θ - (V (j - 1) ω + (τ j ω * h) • f θ (vTau j ω)) := by
              conv_lhs => rw [hhv]
        _ = (z θ - z t₀ - (τ j ω * h) • f θ (z θ)) + (z t₀ - V (j - 1) ω) +
              (τ j ω * h) • (f θ (z θ) - f θ (vTau j ω)) := by
            rw [smul_sub]; abel
    have htri : ‖z θ - vTau j ω‖ ≤
        (C₂ / (ϱ + 1)) * h ^ (ϱ + 1) + u (j - 1) + (L * h) * ‖z θ - vTau j ω‖ := by
      calc ‖z θ - vTau j ω‖
          ≤ ‖(z θ - z t₀ - (τ j ω * h) • f θ (z θ)) + (z t₀ - V (j - 1) ω)‖ +
              ‖(τ j ω * h) • (f θ (z θ) - f θ (vTau j ω))‖ := by
            rw [hsplit]; exact norm_add_le _ _
        _ ≤ ‖z θ - z t₀ - (τ j ω * h) • f θ (z θ)‖ + ‖z t₀ - V (j - 1) ω‖ +
              ‖(τ j ω * h) • (f θ (z θ) - f θ (vTau j ω))‖ := by
            gcongr; exact norm_add_le _ _
        _ ≤ (C₂ / (ϱ + 1)) * h ^ (ϱ + 1) + u (j - 1) + (L * h) * ‖z θ - vTau j ω‖ := by
            gcongr
    have hden_pos : 0 < 1 - L * h := sub_pos.mpr hLh
    have hmul_le : (1 - L * h) * ‖z θ - vTau j ω‖ ≤ (C₂ / (ϱ + 1)) * h ^ (ϱ + 1) + u (j - 1) := by
      linarith
    have hinv_le : ‖z θ - vTau j ω‖ ≤
        (1 - L * h)⁻¹ * ((C₂ / (ϱ + 1)) * h ^ (ϱ + 1) + u (j - 1)) := by
      calc ‖z θ - vTau j ω‖
          = (1 - L * h)⁻¹ * ((1 - L * h) * ‖z θ - vTau j ω‖) := by
            rw [inv_mul_cancel_left₀ hden_pos.ne']
        _ ≤ (1 - L * h)⁻¹ * ((C₂ / (ϱ + 1)) * h ^ (ϱ + 1) + u (j - 1)) :=
            mul_le_mul_of_nonneg_left hmul_le (inv_nonneg.mpr hden_pos.le)
    have hrhs_nn : 0 ≤ (C₂ / (ϱ + 1)) * h ^ (ϱ + 1) + u (j - 1) := by
      have h1 : 0 ≤ (C₂ / (ϱ + 1)) * h ^ (ϱ + 1) := by positivity
      exact add_nonneg h1 (hu_nn (j - 1))
    exact hinv_le.trans (mul_le_mul_of_nonneg_right hM_ge hrhs_nn)
  have herr_step : ∀ {k : ℕ}, 1 ≤ k → k ≤ n →
      ‖z (gridPoint a b n k) - V k ω‖ ≤
        S1Max + (b - a) * L * M * (C₂ / (ϱ + 1)) * h ^ (ϱ + 1) +
          (M * L) * h * ∑ i ∈ Finset.range k, u i := by
    intro k hk1 hkn
    have hdecomp : z (gridPoint a b n k) - V k ω =
        quadratureErrorSum a b n d τ f z k ω +
          ∑ j ∈ Finset.Icc 1 k, h • (f (randGridPoint a b n τ j ω)
            (z (randGridPoint a b n τ j ω)) - f (randGridPoint a b n τ j ω) (vTau j ω)) := by
      have hz_sum : ∑ j ∈ Finset.Icc 1 k,
            ∫ s in gridPoint a b n (j - 1)..gridPoint a b n j, f s (z s) =
          z (gridPoint a b n k) - z (gridPoint a b n 0) := by
        rw [← sum_Icc_sub_pred (fun j ↦ z (gridPoint a b n j)) k]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2.trans hkn
        exact integral_f_odeSolution hF hz
          (gridPoint_mem_Icc hab.le hn ((Nat.sub_le j 1).trans hjn))
          (gridPoint_mem_Icc hab.le hn hjn)
      have hV_sum : ∑ j ∈ Finset.Icc 1 k,
            h • f (randGridPoint a b n τ j ω) (vTau j ω) = V k ω - V 0 ω := by
        rw [← sum_Icc_sub_pred (fun j ↦ V j ω) k]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_mem : j ∈ Finset.Icc 1 n :=
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans hkn⟩
        rw [hV_eq j hj_mem]
        abel
      have hz0 : z (gridPoint a b n 0) = V 0 ω := by rw [gridPoint_zero, hz'.1, hS1_0]
      rw [quadratureErrorSum_def, ← Finset.sum_add_distrib]
      have hsub_term : ∀ j ∈ Finset.Icc 1 k,
          ((∫ s in gridPoint a b n (j - 1)..gridPoint a b n j, f s (z s)) -
            h • f (randGridPoint a b n τ j ω) (z (randGridPoint a b n τ j ω))) +
            h • (f (randGridPoint a b n τ j ω) (z (randGridPoint a b n τ j ω)) -
              f (randGridPoint a b n τ j ω) (vTau j ω)) =
            (∫ s in gridPoint a b n (j - 1)..gridPoint a b n j, f s (z s)) -
              h • f (randGridPoint a b n τ j ω) (vTau j ω) := fun j _ ↦ by
        rw [smul_sub]; abel
      rw [Finset.sum_congr rfl hsub_term, Finset.sum_sub_distrib, hz_sum, hV_sum, hz0]
      abel
    have hS1_le : ‖quadratureErrorSum a b n d τ f z k ω‖ ≤ S1Max :=
      Finset.le_sup' (fun r ↦ ‖quadratureErrorSum a b n d τ f z r ω‖)
        (Finset.mem_Icc.mpr ⟨hk1, hkn⟩)
    have hS2_le : ‖∑ j ∈ Finset.Icc 1 k, h • (f (randGridPoint a b n τ j ω)
          (z (randGridPoint a b n τ j ω)) - f (randGridPoint a b n τ j ω) (vTau j ω))‖ ≤
        (b - a) * L * M * (C₂ / (ϱ + 1)) * h ^ (ϱ + 1) +
          (M * L) * h * ∑ i ∈ Finset.range k, u i := by
      calc ‖∑ j ∈ Finset.Icc 1 k, h • (f (randGridPoint a b n τ j ω)
              (z (randGridPoint a b n τ j ω)) - f (randGridPoint a b n τ j ω) (vTau j ω))‖
          ≤ ∑ j ∈ Finset.Icc 1 k, ‖h • (f (randGridPoint a b n τ j ω)
              (z (randGridPoint a b n τ j ω)) - f (randGridPoint a b n τ j ω) (vTau j ω))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.Icc 1 k,
              (h * L * M * (C₂ / (ϱ + 1)) * h ^ (ϱ + 1) + (M * L) * h * u (j - 1)) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj_mem : j ∈ Finset.Icc 1 n :=
              Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans hkn⟩
            have hθ_Icc := randGridPoint_mem_Icc hab.le hn
              (Finset.mem_Icc.mp hj_mem).1 (Finset.mem_Icc.mp hj_mem).2 (hτ_mem j hj_mem)
            rw [norm_smul, Real.norm_of_nonneg hh_pos.le]
            have hlip := hF'.2.2.2.2 _ hθ_Icc
              (z (randGridPoint a b n τ j ω)) (vTau j ω)
            have hst := hstage_le j hj_mem
            calc h * ‖f (randGridPoint a b n τ j ω) (z (randGridPoint a b n τ j ω)) -
                    f (randGridPoint a b n τ j ω) (vTau j ω)‖
                ≤ h * (L * ‖z (randGridPoint a b n τ j ω) - vTau j ω‖) :=
                  mul_le_mul_of_nonneg_left hlip hh_pos.le
              _ ≤ h * (L * (M * ((C₂ / (ϱ + 1)) * h ^ (ϱ + 1) + u (j - 1)))) := by gcongr
              _ = h * L * M * (C₂ / (ϱ + 1)) * h ^ (ϱ + 1) + (M * L) * h * u (j - 1) := by ring
        _ = (k : ℝ) * h * L * M * (C₂ / (ϱ + 1)) * h ^ (ϱ + 1) +
              (M * L) * h * ∑ j ∈ Finset.Icc 1 k, u (j - 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
              ← Finset.mul_sum]
            have hcast : ((k + 1 - 1 : ℕ) : ℝ) = (k : ℝ) := by simp
            rw [hcast]
            ring
        _ ≤ (b - a) * L * M * (C₂ / (ϱ + 1)) * h ^ (ϱ + 1) +
              (M * L) * h * ∑ i ∈ Finset.range k, u i := by
            have hkh : (k : ℝ) * h ≤ b - a := by
              have hkn_cast : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn
              have hnh : (n : ℝ) * h = b - a := by
                dsimp only [h]
                rw [gridStep_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
              nlinarith [hh_pos.le]
            have hsum_idx : ∑ j ∈ Finset.Icc 1 k, u (j - 1) = ∑ i ∈ Finset.range k, u i := by
              refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
              · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
              · intro j₁ hj₁ j₂ hj₂ h12; rw [Finset.mem_Icc] at hj₁ hj₂; omega
              · intro i hi; rw [Finset.mem_range] at hi
                exact ⟨i + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos i, by omega⟩, by simp⟩
              · intro _ _; rfl
            rw [hsum_idx]
            gcongr
    calc ‖z (gridPoint a b n k) - V k ω‖
        ≤ ‖quadratureErrorSum a b n d τ f z k ω‖ +
            ‖∑ j ∈ Finset.Icc 1 k, h • (f (randGridPoint a b n τ j ω)
              (z (randGridPoint a b n τ j ω)) - f (randGridPoint a b n τ j ω) (vTau j ω))‖ := by
          rw [hdecomp]; exact norm_add_le _ _
      _ ≤ S1Max + ((b - a) * L * M * (C₂ / (ϱ + 1)) * h ^ (ϱ + 1) +
            (M * L) * h * ∑ i ∈ Finset.range k, u i) := add_le_add hS1_le hS2_le
      _ = S1Max + (b - a) * L * M * (C₂ / (ϱ + 1)) * h ^ (ϱ + 1) +
            (M * L) * h * ∑ i ∈ Finset.range k, u i := by ring
  set A := S1Max + (b - a) * L * M * (C₂ / (ϱ + 1)) * h ^ (ϱ + 1)
  have hA_nn : 0 ≤ A := by
    have h1 : 0 ≤ (b - a) * L * M * (C₂ / (ϱ + 1)) * h ^ (ϱ + 1) := by
      have hba := (sub_pos.mpr hab).le
      positivity
    exact add_nonneg hS1Max_nn h1
  have hgronwall : ∀ m ≤ n, u m ≤ A + (M * L) * h * ∑ i ∈ Finset.range m, u i := by
    intro m hm
    refine Finset.sup'_le (hne0 m) _ fun r hr ↦ ?_
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · have hz0 : ‖z (gridPoint a b n 0) - V 0 ω‖ = 0 := by
        rw [gridPoint_zero, hz'.1, hS1_0, sub_self, norm_zero]
      rw [hz0]
      have hsum_nn : 0 ≤ (M * L) * h * ∑ i ∈ Finset.range m, u i :=
        mul_nonneg (mul_nonneg (mul_nonneg hM_nn hL.le) hh_pos.le)
          (Finset.sum_nonneg fun i _ ↦ hu_nn i)
      exact add_nonneg hA_nn hsum_nn
    · have hrm : r ≤ m := (Finset.mem_Icc.mp hr).2
      have hsub_sum : ∑ i ∈ Finset.range r, u i ≤ ∑ i ∈ Finset.range m, u i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hrm) fun i _ _ ↦ hu_nn i
      calc ‖z (gridPoint a b n r) - V r ω‖
          ≤ A + (M * L) * h * ∑ i ∈ Finset.range r, u i := herr_step hr_pos (hrm.trans hm)
        _ ≤ A + (M * L) * h * ∑ i ∈ Finset.range m, u i := by gcongr
  have hbound :=
    discrete_gronwall_time_mesh hA_nn (mul_nonneg hM_nn hL.le) hh_pos.le le_rfl hgronwall
  have hnh : (n : ℝ) * h = b - a := by
    dsimp only [h]; rw [gridStep_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
  rw [hnh] at hbound
  calc u n ≤ A * Real.exp (M * L * (b - a)) := hbound
    _ = Real.exp (M * L * (b - a)) * A := mul_comm _ _

/-- Maximal `L^p` error bound for the semi-implicit randomized scheme `(S1)` valid for all
`1 < p`, `0 < n`, and `L * gridStep a b n < 1`. -/
theorem eLpNorm_sup_sub_s1_le {a b : ℝ} (hab : a < b) {d : ℕ}
    {K L ϱ p : ℝ} (hK : 0 ≤ K) (hL : 0 < L) (hϱ : ϱ ∈ Set.Ioc 0 1) (hp : 1 < p)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [μ.IsComplete]
    {τ : ℕ → Ω → ℝ} (hτ : IsUniformIID μ τ) {n : ℕ} (hn : 0 < n) (hLh : L * gridStep a b n < 1)
    {η : EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : InClassF a b d K L ϱ η f) {z : ℝ → EuclideanSpace ℝ (Fin d)}
    (hz : IsODESolution a b d η f z) {vTau V : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hS1 : IsS1Sol μ τ a b n d η f vTau V) :
    eLpNorm (fun ω ↦ Finset.sup' (Finset.Icc 0 n)
        ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le n)⟩
        (fun j ↦ ‖z (gridPoint a b n j) - V j ω‖)) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (s1ErrorConst a b d K L ϱ p * gridStep a b n ^ (ϱ + 1 / 2)) := by
  have hτlaw := ((isUniformIID_iff μ τ).mp hτ).2.1
  have hτ_all : ∀ᵐ ω ∂μ, ∀ j ∈ Finset.Icc 1 n, τ j ω ∈ Set.Icc (0 : ℝ) 1 :=
    (Finset.eventually_all (Finset.Icc 1 n)).mpr fun j hj ↦
      ae_mem_Icc_of_hasLaw_uniform (hτlaw j (Finset.mem_Icc.mp hj).1)
  have hvTau_all : ∀ᵐ ω ∂μ, ∀ j ∈ Finset.Icc 1 n,
      vTau j ω = V (j - 1) ω + (τ j ω * gridStep a b n) •
        f (randGridPoint a b n τ j ω) (vTau j ω) :=
    (Finset.eventually_all (Finset.Icc 1 n)).mpr fun j hj ↦
      (((isS1Sol_iff μ τ a b n d η f vTau V).mp hS1).2 j
        (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).1
  have hV_all : ∀ᵐ ω ∂μ, ∀ j ∈ Finset.Icc 1 n,
      V j ω = V (j - 1) ω + gridStep a b n •
        f (randGridPoint a b n τ j ω) (vTau j ω) :=
    (Finset.eventually_all (Finset.Icc 1 n)).mpr fun j hj ↦
      (((isS1Sol_iff μ τ a b n d η f vTau V).mp hS1).2 j
        (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).2
  set M := implicitContractionFactor a b L
  have hM_nn : 0 ≤ M := (implicitContractionFactor_pos a b L).le
  set D : ℝ := Real.sqrt (b - a) * (b - a) * L * M * (odeDerivHolderConst a b K L ϱ / (ϱ + 1))
  have hC₂_nn : 0 ≤ odeDerivHolderConst a b K L ϱ :=
    odeDerivHolderConst_nonneg hab.le hK hL.le ϱ
  have hD_nn : 0 ≤ D := by
    have hba := (sub_pos.mpr hab).le
    have hϱ1 : 0 < ϱ + 1 := by linarith [hϱ.1]
    positivity
  have h_ae : ∀ᵐ ω ∂μ, Finset.sup' (Finset.Icc 0 n)
        ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le n)⟩
        (fun j ↦ ‖z (gridPoint a b n j) - V j ω‖) ≤
      Real.exp (M * L * (b - a)) * (Finset.sup' (Finset.Icc 1 n)
          ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
          (fun k ↦ ‖quadratureErrorSum a b n d τ f z k ω‖) +
        D * gridStep a b n ^ (ϱ + 1 / 2)) := by
    filter_upwards [hτ_all, hvTau_all, hV_all] with ω hτω hvω hVω
    have hpw := s1_pathwise_error_le hab hn hL hϱ hLh hF hz hS1 hτω hvω hVω
    have hrpow := gridStep_rpow_add_one_le (ϱ := ϱ) hab hn
    have hcoeff_nn : 0 ≤ (b - a) * L * M * (odeDerivHolderConst a b K L ϱ / (ϱ + 1)) := by
      have hba := (sub_pos.mpr hab).le
      have hϱ1 : 0 < ϱ + 1 := by linarith [hϱ.1]
      positivity
    refine hpw.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (Real.exp_pos _).le)
    calc (b - a) * L * M * (odeDerivHolderConst a b K L ϱ / (ϱ + 1)) *
            gridStep a b n ^ (ϱ + 1)
        ≤ (b - a) * L * M * (odeDerivHolderConst a b K L ϱ / (ϱ + 1)) *
            (Real.sqrt (b - a) * gridStep a b n ^ (ϱ + 1 / 2)) :=
          mul_le_mul_of_nonneg_left hrpow hcoeff_nn
      _ = D * gridStep a b n ^ (ϱ + 1 / 2) := by dsimp only [D]; ring
  have hV_meas : ∀ j ≤ n, Measurable (V j) := by
    have hm := (isS1Sol_measurable hτ hab hn hL.le hF hLh hS1).2
    intro j hj
    exact (hm j hj).mono ((completedGenFiltration τ μ hτ.measurable).le j) le_rfl
  have herr_nn : ∀ ω, 0 ≤ Finset.sup' (Finset.Icc 0 n)
      ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le n)⟩
      (fun j ↦ ‖z (gridPoint a b n j) - V j ω‖) := fun ω ↦
    le_trans (norm_nonneg _)
      (Finset.le_sup' (fun j ↦ ‖z (gridPoint a b n j) - V j ω‖)
        (Finset.left_mem_Icc.mpr (Nat.zero_le n)))
  simpa only [s1ErrorConst_def, M, D] using
    eLpNorm_affine_quadrature_le hab hK hL hϱ hp (Real.exp_pos _).le hD_nn hτ hn hF hz
      (eLpNorm_sup_sub_meas z hV_meas) herr_nn h_ae

/-- Maximal `L^p` convergence bound for the semi-implicit scheme `(S1)`: for `p ∈ [2, ∞)`, there
exists a constant `C = C(a, b, d, K, L, ϱ, p) > 0` such that for every `n ≥ ⌊b - a⌋ + 1` with
`L * h < 1` and every `(η, f) ∈ F^ϱ`, the maximal `L^p` error is at most `C * h ^ (ϱ + 1 / 2)`. -/
theorem theorem_error_1 {a b : ℝ} (hab : a < b) (d : ℕ) {K L ϱ p : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hϱ : ϱ ∈ Set.Ioc 0 1) (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [μ.IsComplete]
        {τ : ℕ → Ω → ℝ}, IsUniformIID μ τ →
        ∀ {n : ℕ}, Nat.floor (b - a) + 1 ≤ n → L * gridStep a b n < 1 →
        ∀ {η : EuclideanSpace ℝ (Fin d)}
          {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)},
          InClassF a b d K L ϱ η f →
        ∀ {z : ℝ → EuclideanSpace ℝ (Fin d)}, IsODESolution a b d η f z →
        ∀ {vTau V : ℕ → Ω → EuclideanSpace ℝ (Fin d)}, IsS1Sol μ τ a b n d η f vTau V →
          eLpNorm (fun ω ↦ Finset.sup' (Finset.Icc 0 n)
              ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le n)⟩
              (fun j ↦ ‖z (gridPoint a b n j) - V j ω‖)) (ENNReal.ofReal p) μ ≤
            ENNReal.ofReal (C * gridStep a b n ^ (ϱ + 1 / 2)) :=
  ⟨s1ErrorConst a b d K L ϱ p, s1ErrorConst_pos hab d hK.le hL hϱ.1 (by linarith),
    fun {_ _ _ _ _ _} hτ {n} hn_floor hLh {_ _} hF {_} hz {_ _} hS1 ↦
      eLpNorm_sup_sub_s1_le hab hK.le hL hϱ (by linarith) hτ
        (lt_of_lt_of_le (Nat.succ_pos _) hn_floor) hLh hF hz hS1⟩

end S1ErrorBound

section S2ErrorBound

private lemma s2_pathwise_error_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {τ : ℕ → Ω → ℝ} {a b : ℝ} (hab : a < b) {n d : ℕ} (hn : 0 < n)
    {K L ϱ : ℝ} (hL : 0 < L) (hϱ : ϱ ∈ Set.Ioc 0 1) (hLh : L * gridStep a b n < 1)
    {η : EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : InClassF a b d K L ϱ η f) {z : ℝ → EuclideanSpace ℝ (Fin d)}
    (hz : IsODESolution a b d η f z) {V : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hS2 : IsS2Sol μ τ a b n d η f V)
    {ω : Ω} (hτ_mem : ∀ j ∈ Finset.Icc 1 n, τ j ω ∈ Set.Icc (0 : ℝ) 1)
    (hV_eq : ∀ j ∈ Finset.Icc 1 n, V j ω = V (j - 1) ω + gridStep a b n •
      f (randGridPoint a b n τ j ω) ((1 - τ j ω) • V (j - 1) ω + τ j ω • V j ω)) :
    Finset.sup' (Finset.Icc 0 n) ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le n)⟩
        (fun j ↦ ‖z (gridPoint a b n j) - V j ω‖) ≤
      Real.exp (implicitContractionFactor a b L * L * (b - a)) *
        implicitContractionFactor a b L *
          (Finset.sup' (Finset.Icc 1 n) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
              (fun k ↦ ‖quadratureErrorSum a b n d τ f z k ω‖) +
            (b - a) * L * (odeDerivHolderConst a b K L ϱ / (ϱ + 1)) *
              gridStep a b n ^ (ϱ + 1)) := by
  have hF' := (inClassF_iff a b d K L ϱ η f).mp hF
  have hK : 0 ≤ K := (norm_nonneg η).trans hF'.1
  have hz' := (isODESolution_iff a b d η f z).mp hz
  have hS2_0 : V 0 ω = η := congrFun ((isS2Sol_iff μ τ a b n d η f V).mp hS2).1 ω
  set h := gridStep a b n
  have hh_pos : 0 < h := gridStep_pos hab hn
  set M := implicitContractionFactor a b L
  have hM_ge : (1 - L * h)⁻¹ ≤ M := inv_one_sub_mul_gridStep_le hn hLh
  have hM_nn : 0 ≤ M := (implicitContractionFactor_pos a b L).le
  set C₂ := odeDerivHolderConst a b K L ϱ
  have hC₂_nn : 0 ≤ C₂ := odeDerivHolderConst_nonneg hab.le hK hL.le ϱ
  have hϱ1_pos : 0 < ϱ + 1 := by linarith [hϱ.1]
  have hne0 : ∀ m, (Finset.Icc 0 m).Nonempty := fun m ↦ ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le m)⟩
  have hne1 : (Finset.Icc 1 n).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
  set u : ℕ → ℝ := fun m ↦ Finset.sup' (Finset.Icc 0 m) (hne0 m)
    (fun j ↦ ‖z (gridPoint a b n j) - V j ω‖)
  set S1Max := Finset.sup' (Finset.Icc 1 n) hne1
    (fun k ↦ ‖quadratureErrorSum a b n d τ f z k ω‖)
  have hS1Max_nn : 0 ≤ S1Max :=
    le_trans (norm_nonneg _)
      (Finset.le_sup' (fun k ↦ ‖quadratureErrorSum a b n d τ f z k ω‖)
        (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩))
  have hu_nn : ∀ m, 0 ≤ u m := fun m ↦
    le_trans (norm_nonneg _)
      (Finset.le_sup' (fun j ↦ ‖z (gridPoint a b n j) - V j ω‖)
        (Finset.left_mem_Icc.mpr (Nat.zero_le m)))
  have hu_mono : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → u m₁ ≤ u m₂ := fun {m₁ m₂} hm ↦ by
    refine Finset.sup'_le (hne0 m₁) _ fun j hj ↦ ?_
    exact Finset.le_sup' (fun i ↦ ‖z (gridPoint a b n i) - V i ω‖)
      (Finset.mem_Icc.mpr ⟨Nat.zero_le j, (Finset.mem_Icc.mp hj).2.trans hm⟩)
  have herr_step : ∀ {r m : ℕ}, 1 ≤ r → r ≤ m → m ≤ n →
      ‖z (gridPoint a b n r) - V r ω‖ ≤
        S1Max + (b - a) * L * (C₂ / (ϱ + 1)) * h ^ (ϱ + 1) +
          (L * h) * (∑ i ∈ Finset.range m, u i + u m) := by
    intro r m hr1 hrm hmn
    have hrn : r ≤ n := hrm.trans hmn
    let avgZ : ℕ → EuclideanSpace ℝ (Fin d) := fun j ↦
      (1 - τ j ω) • z (gridPoint a b n (j - 1)) + τ j ω • z (gridPoint a b n j)
    let avgV : ℕ → EuclideanSpace ℝ (Fin d) := fun j ↦
      (1 - τ j ω) • V (j - 1) ω + τ j ω • V j ω
    have hdecomp : z (gridPoint a b n r) - V r ω =
        quadratureErrorSum a b n d τ f z r ω +
          (∑ j ∈ Finset.Icc 1 r, h • (f (randGridPoint a b n τ j ω)
            (z (randGridPoint a b n τ j ω)) - f (randGridPoint a b n τ j ω) (avgZ j))) +
          (∑ j ∈ Finset.Icc 1 r, h • (f (randGridPoint a b n τ j ω) (avgZ j) -
            f (randGridPoint a b n τ j ω) (avgV j))) := by
      have hz_sum : ∑ j ∈ Finset.Icc 1 r,
            ∫ s in gridPoint a b n (j - 1)..gridPoint a b n j, f s (z s) =
          z (gridPoint a b n r) - z (gridPoint a b n 0) := by
        rw [← sum_Icc_sub_pred (fun j ↦ z (gridPoint a b n j)) r]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2.trans hrn
        exact integral_f_odeSolution hF hz
          (gridPoint_mem_Icc hab.le hn ((Nat.sub_le j 1).trans hjn))
          (gridPoint_mem_Icc hab.le hn hjn)
      have hV_sum : ∑ j ∈ Finset.Icc 1 r,
            h • f (randGridPoint a b n τ j ω) (avgV j) = V r ω - V 0 ω := by
        rw [← sum_Icc_sub_pred (fun j ↦ V j ω) r]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_mem : j ∈ Finset.Icc 1 n :=
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans hrn⟩
        rw [hV_eq j hj_mem]
        dsimp only [avgV]
        abel
      have hz0 : z (gridPoint a b n 0) = V 0 ω := by rw [gridPoint_zero, hz'.1, hS2_0]
      rw [quadratureErrorSum_def, add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      have hsub_term : ∀ j ∈ Finset.Icc 1 r,
          ((∫ s in gridPoint a b n (j - 1)..gridPoint a b n j, f s (z s)) -
            h • f (randGridPoint a b n τ j ω) (z (randGridPoint a b n τ j ω))) +
            (h • (f (randGridPoint a b n τ j ω) (z (randGridPoint a b n τ j ω)) -
              f (randGridPoint a b n τ j ω) (avgZ j)) +
            h • (f (randGridPoint a b n τ j ω) (avgZ j) -
              f (randGridPoint a b n τ j ω) (avgV j))) =
            (∫ s in gridPoint a b n (j - 1)..gridPoint a b n j, f s (z s)) -
              h • f (randGridPoint a b n τ j ω) (avgV j) := fun j _ ↦ by
        simp only [smul_sub]; abel
      rw [Finset.sum_congr rfl hsub_term, Finset.sum_sub_distrib, hz_sum, hV_sum, hz0]
      abel
    have hS1_le : ‖quadratureErrorSum a b n d τ f z r ω‖ ≤ S1Max :=
      Finset.le_sup' (fun k ↦ ‖quadratureErrorSum a b n d τ f z k ω‖)
        (Finset.mem_Icc.mpr ⟨hr1, hrn⟩)
    have hS2_le : ‖∑ j ∈ Finset.Icc 1 r, h • (f (randGridPoint a b n τ j ω)
          (z (randGridPoint a b n τ j ω)) - f (randGridPoint a b n τ j ω) (avgZ j))‖ ≤
        (b - a) * L * (C₂ / (ϱ + 1)) * h ^ (ϱ + 1) := by
      calc ‖∑ j ∈ Finset.Icc 1 r, h • (f (randGridPoint a b n τ j ω)
              (z (randGridPoint a b n τ j ω)) - f (randGridPoint a b n τ j ω) (avgZ j))‖
          ≤ ∑ j ∈ Finset.Icc 1 r, ‖h • (f (randGridPoint a b n τ j ω)
              (z (randGridPoint a b n τ j ω)) - f (randGridPoint a b n τ j ω) (avgZ j))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.Icc 1 r, (h * L * (C₂ / (ϱ + 1)) * h ^ (ϱ + 1)) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj_mem : j ∈ Finset.Icc 1 n :=
              Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans hrn⟩
            have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj_mem).1
            have hjn : j ≤ n := (Finset.mem_Icc.mp hj_mem).2
            have ht₀ := gridPoint_mem_Icc hab.le hn ((Nat.sub_le j 1).trans hjn)
            have ht₁ := gridPoint_mem_Icc hab.le hn hjn
            have ht₀₁ := gridPoint_le_of_le (n := n) hab.le (Nat.sub_le j 1)
            have hθ_Icc := randGridPoint_mem_Icc hab.le hn hj1 hjn (hτ_mem j hj_mem)
            have ht_diff : gridPoint a b n j - gridPoint a b n (j - 1) = h := by
              conv_lhs => arg 1; rw [← Nat.sub_add_cancel hj1, gridPoint_succ]
              dsimp only [h]; ring
            have hθ_eq : randGridPoint a b n τ j ω =
                gridPoint a b n (j - 1) +
                  τ j ω * (gridPoint a b n j - gridPoint a b n (j - 1)) := by
              rw [randGridPoint_def, ht_diff, mul_comm]
            have hconv := norm_z_randGridPoint_sub_convex_le hL.le hϱ hF hz ht₀ ht₁ ht₀₁
              (hτ_mem j hj_mem) hθ_eq
            rw [ht_diff] at hconv
            rw [norm_smul, Real.norm_of_nonneg hh_pos.le]
            have hlip := hF'.2.2.2.2 _ hθ_Icc (z (randGridPoint a b n τ j ω)) (avgZ j)
            calc h * ‖f (randGridPoint a b n τ j ω) (z (randGridPoint a b n τ j ω)) -
                    f (randGridPoint a b n τ j ω) (avgZ j)‖
                ≤ h * (L * ‖z (randGridPoint a b n τ j ω) - avgZ j‖) :=
                  mul_le_mul_of_nonneg_left hlip hh_pos.le
              _ ≤ h * (L * ((C₂ / (ϱ + 1)) * h ^ (ϱ + 1))) := by gcongr
              _ = h * L * (C₂ / (ϱ + 1)) * h ^ (ϱ + 1) := by ring
        _ = (r : ℝ) * h * L * (C₂ / (ϱ + 1)) * h ^ (ϱ + 1) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            have hcast : ((r + 1 - 1 : ℕ) : ℝ) = (r : ℝ) := by simp
            rw [hcast]
            ring
        _ ≤ (b - a) * L * (C₂ / (ϱ + 1)) * h ^ (ϱ + 1) := by
            have hrh : (r : ℝ) * h ≤ b - a := by
              have hrn_cast : (r : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hrn
              have hnh : (n : ℝ) * h = b - a := by
                dsimp only [h]
                rw [gridStep_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
              nlinarith [hh_pos.le]
            gcongr
    have hS3_le : ‖∑ j ∈ Finset.Icc 1 r, h • (f (randGridPoint a b n τ j ω) (avgZ j) -
          f (randGridPoint a b n τ j ω) (avgV j))‖ ≤
        (L * h) * (∑ i ∈ Finset.range m, u i + u m) := by
      have hterm_le : ∀ j ∈ Finset.Icc 1 r,
          ‖h • (f (randGridPoint a b n τ j ω) (avgZ j) -
              f (randGridPoint a b n τ j ω) (avgV j))‖ ≤ (L * h) * u j := by
        intro j hj
        have hj_mem : j ∈ Finset.Icc 1 n :=
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans hrn⟩
        have hθ_Icc := randGridPoint_mem_Icc hab.le hn
          (Finset.mem_Icc.mp hj_mem).1 (Finset.mem_Icc.mp hj_mem).2 (hτ_mem j hj_mem)
        have hτ_nn : 0 ≤ τ j ω := (hτ_mem j hj_mem).1
        have h1τ_nn : 0 ≤ 1 - τ j ω := sub_nonneg.mpr (hτ_mem j hj_mem).2
        have havg_diff : avgZ j - avgV j =
            (1 - τ j ω) • (z (gridPoint a b n (j - 1)) - V (j - 1) ω) +
              τ j ω • (z (gridPoint a b n j) - V j ω) := by
          dsimp only [avgZ, avgV]; simp only [smul_sub]; abel
        have hprev_u : ‖z (gridPoint a b n (j - 1)) - V (j - 1) ω‖ ≤ u j :=
          Finset.le_sup' (fun i ↦ ‖z (gridPoint a b n i) - V i ω‖)
            (Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.sub_le j 1⟩)
        have hcurr_u : ‖z (gridPoint a b n j) - V j ω‖ ≤ u j :=
          Finset.le_sup' (fun i ↦ ‖z (gridPoint a b n i) - V i ω‖)
            (Finset.right_mem_Icc.mpr (Nat.zero_le j))
        have hnorm_avg : ‖avgZ j - avgV j‖ ≤ u j := by
          calc ‖avgZ j - avgV j‖
              ≤ ‖(1 - τ j ω) • (z (gridPoint a b n (j - 1)) - V (j - 1) ω)‖ +
                  ‖τ j ω • (z (gridPoint a b n j) - V j ω)‖ := by
                rw [havg_diff]; exact norm_add_le _ _
            _ = (1 - τ j ω) * ‖z (gridPoint a b n (j - 1)) - V (j - 1) ω‖ +
                  τ j ω * ‖z (gridPoint a b n j) - V j ω‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg h1τ_nn, Real.norm_of_nonneg hτ_nn]
            _ ≤ (1 - τ j ω) * u j + τ j ω * u j := by gcongr
            _ = u j := by ring
        rw [norm_smul, Real.norm_of_nonneg hh_pos.le]
        have hlip := hF'.2.2.2.2 _ hθ_Icc (avgZ j) (avgV j)
        calc h * ‖f (randGridPoint a b n τ j ω) (avgZ j) -
                f (randGridPoint a b n τ j ω) (avgV j)‖
            ≤ h * (L * ‖avgZ j - avgV j‖) := mul_le_mul_of_nonneg_left hlip hh_pos.le
          _ ≤ h * (L * u j) := by gcongr
          _ = (L * h) * u j := by ring
      have hm1 : 1 ≤ m := hr1.trans hrm
      have hIcc_split : ∑ j ∈ Finset.Icc 1 r, u j ≤ ∑ i ∈ Finset.range m, u i + u m := by
        have hle_m : ∑ j ∈ Finset.Icc 1 r, u j ≤ ∑ j ∈ Finset.Icc 1 m, u j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hrm)
            fun j _ _ ↦ hu_nn j
        have hm_eq : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
          ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        have hm_not : m ∉ Finset.Icc 1 (m - 1) := by simp only [Finset.mem_Icc]; omega
        have hsub_range : Finset.Icc 1 (m - 1) ⊆ Finset.range m := by
          intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
        calc ∑ j ∈ Finset.Icc 1 r, u j
            ≤ ∑ j ∈ Finset.Icc 1 m, u j := hle_m
          _ = u m + ∑ j ∈ Finset.Icc 1 (m - 1), u j := by
              rw [hm_eq, Finset.sum_insert hm_not]
          _ ≤ u m + ∑ i ∈ Finset.range m, u i :=
              add_le_add le_rfl
                (Finset.sum_le_sum_of_subset_of_nonneg hsub_range fun i _ _ ↦ hu_nn i)
          _ = ∑ i ∈ Finset.range m, u i + u m := add_comm _ _
      calc ‖∑ j ∈ Finset.Icc 1 r, h • (f (randGridPoint a b n τ j ω) (avgZ j) -
              f (randGridPoint a b n τ j ω) (avgV j))‖
          ≤ ∑ j ∈ Finset.Icc 1 r, ‖h • (f (randGridPoint a b n τ j ω) (avgZ j) -
              f (randGridPoint a b n τ j ω) (avgV j))‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.Icc 1 r, (L * h) * u j := Finset.sum_le_sum hterm_le
        _ = (L * h) * ∑ j ∈ Finset.Icc 1 r, u j := (Finset.mul_sum _ _ _).symm
        _ ≤ (L * h) * (∑ i ∈ Finset.range m, u i + u m) :=
            mul_le_mul_of_nonneg_left hIcc_split (mul_nonneg hL.le hh_pos.le)
    calc ‖z (gridPoint a b n r) - V r ω‖
        ≤ ‖quadratureErrorSum a b n d τ f z r ω +
              ∑ j ∈ Finset.Icc 1 r, h • (f (randGridPoint a b n τ j ω)
                (z (randGridPoint a b n τ j ω)) - f (randGridPoint a b n τ j ω) (avgZ j))‖ +
            ‖∑ j ∈ Finset.Icc 1 r, h • (f (randGridPoint a b n τ j ω) (avgZ j) -
              f (randGridPoint a b n τ j ω) (avgV j))‖ := by
          rw [hdecomp]; exact norm_add_le _ _
      _ ≤ ‖quadratureErrorSum a b n d τ f z r ω‖ +
            ‖∑ j ∈ Finset.Icc 1 r, h • (f (randGridPoint a b n τ j ω)
              (z (randGridPoint a b n τ j ω)) - f (randGridPoint a b n τ j ω) (avgZ j))‖ +
            ‖∑ j ∈ Finset.Icc 1 r, h • (f (randGridPoint a b n τ j ω) (avgZ j) -
              f (randGridPoint a b n τ j ω) (avgV j))‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ S1Max + (b - a) * L * (C₂ / (ϱ + 1)) * h ^ (ϱ + 1) +
            (L * h) * (∑ i ∈ Finset.range m, u i + u m) := by gcongr
  set D := S1Max + (b - a) * L * (C₂ / (ϱ + 1)) * h ^ (ϱ + 1)
  have hD_nn : 0 ≤ D := by
    have h1 : 0 ≤ (b - a) * L * (C₂ / (ϱ + 1)) * h ^ (ϱ + 1) := by
      have hba := (sub_pos.mpr hab).le
      positivity
    exact add_nonneg hS1Max_nn h1
  set A := M * D
  have hA_nn : 0 ≤ A := mul_nonneg hM_nn hD_nn
  have hgronwall : ∀ m ≤ n, u m ≤ A + (M * L) * h * ∑ i ∈ Finset.range m, u i := by
    intro m hm
    have hu_le : u m ≤ D + (L * h) * (∑ i ∈ Finset.range m, u i + u m) := by
      refine Finset.sup'_le (hne0 m) _ fun r hr ↦ ?_
      rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · have hz0 : ‖z (gridPoint a b n 0) - V 0 ω‖ = 0 := by
          rw [gridPoint_zero, hz'.1, hS2_0, sub_self, norm_zero]
        rw [hz0]
        have hsum_nn : 0 ≤ (L * h) * (∑ i ∈ Finset.range m, u i + u m) :=
          mul_nonneg (mul_nonneg hL.le hh_pos.le)
            (add_nonneg (Finset.sum_nonneg fun i _ ↦ hu_nn i) (hu_nn m))
        exact add_nonneg hD_nn hsum_nn
      · exact herr_step hr_pos (Finset.mem_Icc.mp hr).2 hm
    have hden_pos : 0 < 1 - L * h := sub_pos.mpr hLh
    have hmul_le : (1 - L * h) * u m ≤ D + (L * h) * ∑ i ∈ Finset.range m, u i := by linarith
    have hinv_le : u m ≤ (1 - L * h)⁻¹ * (D + (L * h) * ∑ i ∈ Finset.range m, u i) := by
      calc u m = (1 - L * h)⁻¹ * ((1 - L * h) * u m) := by rw [inv_mul_cancel_left₀ hden_pos.ne']
        _ ≤ (1 - L * h)⁻¹ * (D + (L * h) * ∑ i ∈ Finset.range m, u i) :=
            mul_le_mul_of_nonneg_left hmul_le (inv_nonneg.mpr hden_pos.le)
    have hrhs_nn : 0 ≤ D + (L * h) * ∑ i ∈ Finset.range m, u i :=
      add_nonneg hD_nn (mul_nonneg (mul_nonneg hL.le hh_pos.le)
        (Finset.sum_nonneg fun i _ ↦ hu_nn i))
    have hM_le : u m ≤ M * (D + (L * h) * ∑ i ∈ Finset.range m, u i) :=
      hinv_le.trans (mul_le_mul_of_nonneg_right hM_ge hrhs_nn)
    linarith [hM_le]
  have hbound :=
    discrete_gronwall_time_mesh hA_nn (mul_nonneg hM_nn hL.le) hh_pos.le le_rfl hgronwall
  have hnh : (n : ℝ) * h = b - a := by
    dsimp only [h]; rw [gridStep_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
  rw [hnh] at hbound
  calc u n ≤ (M * D) * Real.exp (M * L * (b - a)) := hbound
    _ = Real.exp (M * L * (b - a)) * M * D := by ring

/-- Maximal `L^p` error bound for the implicit randomized scheme `(S2)` valid for all `1 < p`,
`0 < n`, and `L * gridStep a b n < 1`. -/
theorem eLpNorm_sup_sub_s2_le {a b : ℝ} (hab : a < b) {d : ℕ}
    {K L ϱ p : ℝ} (hK : 0 ≤ K) (hL : 0 < L) (hϱ : ϱ ∈ Set.Ioc 0 1) (hp : 1 < p)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [μ.IsComplete]
    {τ : ℕ → Ω → ℝ} (hτ : IsUniformIID μ τ) {n : ℕ} (hn : 0 < n) (hLh : L * gridStep a b n < 1)
    {η : EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : InClassF a b d K L ϱ η f) {z : ℝ → EuclideanSpace ℝ (Fin d)}
    (hz : IsODESolution a b d η f z) {V : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hS2 : IsS2Sol μ τ a b n d η f V) :
    eLpNorm (fun ω ↦ Finset.sup' (Finset.Icc 0 n)
        ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le n)⟩
        (fun j ↦ ‖z (gridPoint a b n j) - V j ω‖)) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (s2ErrorConst a b d K L ϱ p * gridStep a b n ^ (ϱ + 1 / 2)) := by
  have hτlaw := ((isUniformIID_iff μ τ).mp hτ).2.1
  have hτ_all : ∀ᵐ ω ∂μ, ∀ j ∈ Finset.Icc 1 n, τ j ω ∈ Set.Icc (0 : ℝ) 1 :=
    (Finset.eventually_all (Finset.Icc 1 n)).mpr fun j hj ↦
      ae_mem_Icc_of_hasLaw_uniform (hτlaw j (Finset.mem_Icc.mp hj).1)
  have hV_all : ∀ᵐ ω ∂μ, ∀ j ∈ Finset.Icc 1 n,
      V j ω = V (j - 1) ω + gridStep a b n •
        f (randGridPoint a b n τ j ω) ((1 - τ j ω) • V (j - 1) ω + τ j ω • V j ω) :=
    (Finset.eventually_all (Finset.Icc 1 n)).mpr fun j hj ↦
      ((isS2Sol_iff μ τ a b n d η f V).mp hS2).2 j
        (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
  set M := implicitContractionFactor a b L
  have hM_nn : 0 ≤ M := (implicitContractionFactor_pos a b L).le
  set D : ℝ := Real.sqrt (b - a) * (b - a) * L * (odeDerivHolderConst a b K L ϱ / (ϱ + 1))
  have hC₂_nn : 0 ≤ odeDerivHolderConst a b K L ϱ :=
    odeDerivHolderConst_nonneg hab.le hK hL.le ϱ
  have hD_nn : 0 ≤ D := by
    have hba := (sub_pos.mpr hab).le
    have hϱ1 : 0 < ϱ + 1 := by linarith [hϱ.1]
    positivity
  have hE_nn : 0 ≤ Real.exp (M * L * (b - a)) * M := mul_nonneg (Real.exp_pos _).le hM_nn
  have h_ae : ∀ᵐ ω ∂μ, Finset.sup' (Finset.Icc 0 n)
        ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le n)⟩
        (fun j ↦ ‖z (gridPoint a b n j) - V j ω‖) ≤
      (Real.exp (M * L * (b - a)) * M) * (Finset.sup' (Finset.Icc 1 n)
          ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
          (fun k ↦ ‖quadratureErrorSum a b n d τ f z k ω‖) +
        D * gridStep a b n ^ (ϱ + 1 / 2)) := by
    filter_upwards [hτ_all, hV_all] with ω hτω hVω
    have hpw := s2_pathwise_error_le hab hn hL hϱ hLh hF hz hS2 hτω hVω
    have hrpow := gridStep_rpow_add_one_le (ϱ := ϱ) hab hn
    have hcoeff_nn : 0 ≤ (b - a) * L * (odeDerivHolderConst a b K L ϱ / (ϱ + 1)) := by
      have hba := (sub_pos.mpr hab).le
      have hϱ1 : 0 < ϱ + 1 := by linarith [hϱ.1]
      positivity
    refine hpw.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hE_nn)
    calc (b - a) * L * (odeDerivHolderConst a b K L ϱ / (ϱ + 1)) * gridStep a b n ^ (ϱ + 1)
        ≤ (b - a) * L * (odeDerivHolderConst a b K L ϱ / (ϱ + 1)) *
            (Real.sqrt (b - a) * gridStep a b n ^ (ϱ + 1 / 2)) :=
          mul_le_mul_of_nonneg_left hrpow hcoeff_nn
      _ = D * gridStep a b n ^ (ϱ + 1 / 2) := by dsimp only [D]; ring
  have hV_meas : ∀ j ≤ n, Measurable (V j) := by
    have hm := isS2Sol_measurable hτ hab hn hL.le hF hLh hS2
    intro j hj
    exact (hm j hj).mono ((completedGenFiltration τ μ hτ.measurable).le j) le_rfl
  have herr_nn : ∀ ω, 0 ≤ Finset.sup' (Finset.Icc 0 n)
      ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le n)⟩
      (fun j ↦ ‖z (gridPoint a b n j) - V j ω‖) := fun ω ↦
    le_trans (norm_nonneg _)
      (Finset.le_sup' (fun j ↦ ‖z (gridPoint a b n j) - V j ω‖)
        (Finset.left_mem_Icc.mpr (Nat.zero_le n)))
  simpa only [s2ErrorConst_def, M, D] using
    eLpNorm_affine_quadrature_le hab hK hL hϱ hp hE_nn hD_nn hτ hn hF hz
      (eLpNorm_sup_sub_meas z hV_meas) herr_nn h_ae

/-- Maximal `L^p` convergence bound for the implicit scheme `(S2)`: for `p ∈ [2, ∞)`, there exists
a constant `C = C(a, b, d, K, L, ϱ, p) > 0` such that for every `n ≥ ⌊b - a⌋ + 1` with `L * h < 1`
and every `(η, f) ∈ F^ϱ`, the maximal `L^p` error is at most `C * h ^ (ϱ + 1 / 2)`. -/
theorem theorem_error_2 {a b : ℝ} (hab : a < b) (d : ℕ) {K L ϱ p : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hϱ : ϱ ∈ Set.Ioc 0 1) (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [μ.IsComplete]
        {τ : ℕ → Ω → ℝ}, IsUniformIID μ τ →
        ∀ {n : ℕ}, Nat.floor (b - a) + 1 ≤ n → L * gridStep a b n < 1 →
        ∀ {η : EuclideanSpace ℝ (Fin d)}
          {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)},
          InClassF a b d K L ϱ η f →
        ∀ {z : ℝ → EuclideanSpace ℝ (Fin d)}, IsODESolution a b d η f z →
        ∀ {V : ℕ → Ω → EuclideanSpace ℝ (Fin d)}, IsS2Sol μ τ a b n d η f V →
          eLpNorm (fun ω ↦ Finset.sup' (Finset.Icc 0 n)
              ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le n)⟩
              (fun j ↦ ‖z (gridPoint a b n j) - V j ω‖)) (ENNReal.ofReal p) μ ≤
            ENNReal.ofReal (C * gridStep a b n ^ (ϱ + 1 / 2)) :=
  ⟨s2ErrorConst a b d K L ϱ p, s2ErrorConst_pos hab d hK.le hL hϱ.1 (by linarith),
    fun {_ _ _ _ _ _} hτ {n} hn_floor hLh {_ _} hF {_} hz {_} hS2 ↦
      eLpNorm_sup_sub_s2_le hab hK.le hL hϱ (by linarith) hτ
        (lt_of_lt_of_le (Nat.succ_pos _) hn_floor) hLh hF hz hS2⟩

end S2ErrorBound

end Papers.arxiv_2404_19059
