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

public import PaperLib.Probability.Concentration.BoundedMomentsMGF
public import Papers.arxiv_2404_19059.Defs
public import Papers.arxiv_2404_19059.ODEBounds

import PaperLib.Probability.Martingale.ConvexComposition
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Topology.Order.ProjIcc

/-!
# Quadrature Error Martingale and Kruse–Wu Maximal `L^p` Bound

Defines the randomized Riemann-sum quadrature error process `S_1^k` (`quadratureErrorSum`), the
explicit problem-independent constant `quadratureBoundConst`, and proves Theorem 3.1 of Kruse–Wu
(`\cite{KruseWu_1}`, equation `\eqref{eq:semi:bound_S1}`) via Doob's `L^p` maximal inequality and
coordinate-wise Hoeffding `L^p` concentration under standard Lean axioms.

## Main declarations

- `quadratureErrorSum`, `quadratureErrorSum_def`, `quadratureErrorSum_zero`,
  `quadratureErrorSum_succ`: the cumulative randomized quadrature error process `S_1^k`.
- `quadratureBoundConst`, `quadratureBoundConst_def`, `quadratureBoundConst_pos`,
  `quadratureBoundConst_nonneg`: explicit constant depending only on `(a, b, d, K, L, ϱ, p)`.
- `eLpNorm_sup_quadratureErrorSum_le`: maximal `L^p` bound `O(h ^ (ϱ + 1 / 2))` for `1 < p`.

## Source correspondence

- `main.tex` (`arXiv:2404.19059v1`), Section 2.3:
  equation `\eqref{eq:semi:bound_S1}` in the proofs of Theorem 1 and
  Theorem 2.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace Papers.arxiv_2404_19059

section Definitions

/-- Cumulative randomized quadrature error sum
`S_1^k(ω) = ∑ j ∈ Icc 1 k, (∫ s in t_{j-1}..t_j, f s (z s) - h • f (θ_j ω) (z (θ_j ω)))`. -/
noncomputable def quadratureErrorSum {Ω : Type*} (a b : ℝ) (n d : ℕ) (τ : ℕ → Ω → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : ℝ → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  ∑ j ∈ Finset.Icc 1 k,
    ((∫ s in gridPoint a b n (j - 1)..gridPoint a b n j, f s (z s)) -
      gridStep a b n • f (randGridPoint a b n τ j ω) (z (randGridPoint a b n τ j ω)))

/-- Definitional unfolding of `quadratureErrorSum`. -/
lemma quadratureErrorSum_def {Ω : Type*} (a b : ℝ) (n d : ℕ) (τ : ℕ → Ω → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : ℝ → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) :
    quadratureErrorSum a b n d τ f z k ω =
      ∑ j ∈ Finset.Icc 1 k,
        ((∫ s in gridPoint a b n (j - 1)..gridPoint a b n j, f s (z s)) -
          gridStep a b n •
            f (randGridPoint a b n τ j ω) (z (randGridPoint a b n τ j ω))) := by rfl

/-- Initial value `S_1^0 = 0` of `quadratureErrorSum`. -/
@[simp, grind =] lemma quadratureErrorSum_zero {Ω : Type*} (a b : ℝ) (n d : ℕ)
    (τ : ℕ → Ω → ℝ) (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : ℝ → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    quadratureErrorSum a b n d τ f z 0 ω = 0 := by
  simp [quadratureErrorSum_def]

/-- Additive step recurrence for `quadratureErrorSum`. -/
lemma quadratureErrorSum_succ {Ω : Type*} (a b : ℝ) (n d : ℕ) (τ : ℕ → Ω → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : ℝ → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) :
    quadratureErrorSum a b n d τ f z (k + 1) ω =
      quadratureErrorSum a b n d τ f z k ω +
        ((∫ s in gridPoint a b n k..gridPoint a b n (k + 1), f s (z s)) -
          gridStep a b n •
            f (randGridPoint a b n τ (k + 1) ω) (z (randGridPoint a b n τ (k + 1) ω))) := by
  simp only [quadratureErrorSum_def]
  rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
    ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; omega]
  rw [Finset.sum_insert (by simp), add_comm, Nat.add_sub_cancel]

/-- Explicit problem-independent constant `C_S1(a, b, d, K, L, ϱ, p)` for the maximal `L^p`
bound on the randomized quadrature error sum. -/
noncomputable def quadratureBoundConst (a b : ℝ) (d : ℕ) (K L ϱ p : ℝ) : ℝ :=
  (p / (p - 1)) * ((d : ℝ) + 1) * Real.sqrt (b - a) *
    hoeffdingMomentConst p ^ (1 / p) * odeDerivHolderConst a b K L ϱ

/-- Definitional unfolding of `quadratureBoundConst`. -/
lemma quadratureBoundConst_def (a b : ℝ) (d : ℕ) (K L ϱ p : ℝ) :
    quadratureBoundConst a b d K L ϱ p =
      (p / (p - 1)) * ((d : ℝ) + 1) * Real.sqrt (b - a) *
        hoeffdingMomentConst p ^ (1 / p) * odeDerivHolderConst a b K L ϱ := by rfl

/-- Positivity of `quadratureBoundConst a b d K L ϱ p` under `a < b`, `0 ≤ K`, `0 < L`,
and `1 < p`. -/
lemma quadratureBoundConst_pos {a b : ℝ} (hab : a < b) (d : ℕ) {K L ϱ p : ℝ}
    (hK : 0 ≤ K) (hL : 0 < L) (hp : 1 < p) :
    0 < quadratureBoundConst a b d K L ϱ p := by
  rw [quadratureBoundConst_def]
  have h1 : 0 < p / (p - 1) := div_pos (zero_lt_one.trans hp) (sub_pos.mpr hp)
  have h2 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have h3 : 0 < Real.sqrt (b - a) := Real.sqrt_pos.mpr (sub_pos.mpr hab)
  have h4 : 0 < hoeffdingMomentConst p ^ (1 / p) :=
    Real.rpow_pos_of_pos (hoeffdingMomentConst_pos p) (1 / p)
  have h5 : 0 < odeDerivHolderConst a b K L ϱ := odeDerivHolderConst_pos hab.le hK hL ϱ
  positivity

/-- Nonnegativity of `quadratureBoundConst a b d K L ϱ p`. -/
lemma quadratureBoundConst_nonneg {a b : ℝ} (hab : a ≤ b) (d : ℕ) {K L ϱ p : ℝ}
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hp : 1 < p) :
    0 ≤ quadratureBoundConst a b d K L ϱ p := by
  rw [quadratureBoundConst_def]
  have h1 : 0 ≤ p / (p - 1) := div_nonneg (zero_lt_one.trans hp).le (sub_pos.mpr hp).le
  have h2 : (0 : ℝ) ≤ (d : ℝ) + 1 := by positivity
  have h3 : 0 ≤ Real.sqrt (b - a) := Real.sqrt_nonneg _
  have h4 : 0 ≤ hoeffdingMomentConst p ^ (1 / p) :=
    Real.rpow_nonneg (hoeffdingMomentConst_nonneg p) (1 / p)
  have h5 : 0 ≤ odeDerivHolderConst a b K L ϱ := odeDerivHolderConst_nonneg hab hK hL ϱ
  positivity

end Definitions

section CleanSurrogate

private noncomputable def projUnit (t : ℝ) : ℝ :=
  (Set.projIcc 0 1 zero_le_one t : ℝ)

private lemma projUnit_mem_Icc (t : ℝ) : projUnit t ∈ Set.Icc (0 : ℝ) 1 :=
  (Set.projIcc 0 1 zero_le_one t).2

private lemma continuous_projUnit : Continuous projUnit :=
  continuous_subtype_val.comp continuous_projIcc

private lemma projUnit_eq_self {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : projUnit t = t :=
  congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ht)

private noncomputable def τClean {Ω : Type*} (τ : ℕ → Ω → ℝ) (j : ℕ) (ω : Ω) : ℝ :=
  projUnit (τ j ω)

private lemma τClean_ae_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {τ : ℕ → Ω → ℝ} (hτ : IsUniformIID μ τ) {j : ℕ} (hj : 1 ≤ j) :
    τClean τ j =ᵐ[μ] τ j := by
  have hlaw := ((isUniformIID_iff μ τ).mp hτ).2.1 j hj
  have h_ioc : ∀ᵐ ω ∂μ, τ j ω ∈ Set.Ioc 0 1 := by
    rw [hlaw.ae_iff measurableSet_Ioc.mem]
    exact TauCeti.Probability.ae_mem_Ioc_uniformMeasure
  filter_upwards [h_ioc] with ω hω
  exact projUnit_eq_self (Set.Ioc_subset_Icc_self hω)

private noncomputable def stageEval {d : ℕ} (a b : ℝ) (n : ℕ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : ℝ → EuclideanSpace ℝ (Fin d)) (k : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  let θ := gridPoint a b n k + gridStep a b n * projUnit t
  gridStep a b n • f θ (z θ)

private lemma stageEval_mem_Icc_subinterval {a b : ℝ} (hab : a ≤ b) {n k : ℕ} (t : ℝ) :
    gridPoint a b n k + gridStep a b n * projUnit t ∈
      Set.Icc (gridPoint a b n k) (gridPoint a b n (k + 1)) := by
  have hstep : 0 ≤ gridStep a b n := gridStep_nonneg hab n
  have ht := projUnit_mem_Icc t
  refine ⟨by linarith [mul_nonneg hstep ht.1], ?_⟩
  rw [gridPoint_succ]
  linarith [mul_le_of_le_one_right hstep ht.2]

private lemma stageEval_mem_Icc {a b : ℝ} (hab : a ≤ b) {n k : ℕ} (hn : 0 < n)
    (hk : k + 1 ≤ n) (t : ℝ) :
    gridPoint a b n k + gridStep a b n * projUnit t ∈ Set.Icc a b := by
  have hsub := stageEval_mem_Icc_subinterval (n := n) (k := k) hab t
  have h0 := gridPoint_mem_Icc hab hn (Nat.le_of_succ_le hk)
  have h1 := gridPoint_mem_Icc hab hn hk
  exact ⟨h0.1.trans hsub.1, hsub.2.trans h1.2⟩

private lemma continuous_stageEval {a b : ℝ} (hab : a ≤ b) {d : ℕ} {K L ϱ : ℝ}
    {n k : ℕ} (hn : 0 < n) (hk : k + 1 ≤ n)
    {η : EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : InClassF a b d K L ϱ η f) {z : ℝ → EuclideanSpace ℝ (Fin d)}
    (hz : IsODESolution a b d η f z) :
    Continuous (stageEval a b n f z k) := by
  have hθ : Continuous (fun t : ℝ ↦ gridPoint a b n k + gridStep a b n * projUnit t) :=
    continuous_const.add (continuous_const.mul continuous_projUnit)
  have hfz : Continuous (fun t : ℝ ↦
      f (gridPoint a b n k + gridStep a b n * projUnit t)
        (z (gridPoint a b n k + gridStep a b n * projUnit t))) :=
    (continuousOn_f_odeSolution hF hz).comp_continuous hθ (stageEval_mem_Icc hab hn hk)
  exact hfz.const_smul (gridStep a b n)

private lemma integral_uniformMeasure_stageEval {a b : ℝ} (hab : a < b) {d : ℕ}
    {n k : ℕ} (hn : 0 < n)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : ℝ → EuclideanSpace ℝ (Fin d)) :
    ∫ t, stageEval a b n f z k t ∂(TauCeti.Probability.uniformMeasure 0 1) =
      ∫ s in gridPoint a b n k..gridPoint a b n (k + 1), f s (z s) := by
  rw [TauCeti.Probability.integral_uniformMeasure zero_le_one, sub_zero, inv_one, one_smul]
  have hcongr : ∫ t in (0 : ℝ)..1, stageEval a b n f z k t =
      ∫ t in (0 : ℝ)..1,
        gridStep a b n • f (gridPoint a b n k + gridStep a b n * t)
          (z (gridPoint a b n k + gridStep a b n * t)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    simp only [stageEval, projUnit_eq_self ht]
  rw [hcongr, intervalIntegral.integral_smul]
  have hstep_ne : gridStep a b n ≠ 0 := (gridStep_pos hab hn).ne'
  have hmul := intervalIntegral.integral_comp_mul_left
    (fun u ↦ f (gridPoint a b n k + u) (z (gridPoint a b n k + u))) hstep_ne
    (a := (0 : ℝ)) (b := 1)
  have hadd := intervalIntegral.integral_comp_add_left (fun s ↦ f s (z s))
    (gridPoint a b n k) (a := 0) (b := gridStep a b n)
  rw [mul_zero, mul_one] at hmul
  rw [add_zero, ← gridPoint_succ] at hadd
  rw [hmul, hadd, smul_smul, mul_inv_cancel₀ hstep_ne, one_smul]

private noncomputable def incClean {Ω : Type*} {d : ℕ} (a b : ℝ) (n : ℕ) (τ : ℕ → Ω → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : ℝ → EuclideanSpace ℝ (Fin d)) (j : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  (∫ s in gridPoint a b n (j - 1)..gridPoint a b n j, f s (z s)) -
    stageEval a b n f z (j - 1) (τ j ω)

private lemma incClean_eq_sub_randGridPoint {Ω : Type*} {d : ℕ} (a b : ℝ) (n : ℕ)
    (τ : ℕ → Ω → ℝ) (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : ℝ → EuclideanSpace ℝ (Fin d)) (j : ℕ) (ω : Ω) :
    incClean a b n τ f z j ω =
      (∫ s in gridPoint a b n (j - 1)..gridPoint a b n j, f s (z s)) -
        gridStep a b n • f (randGridPoint a b n (τClean τ) j ω)
          (z (randGridPoint a b n (τClean τ) j ω)) := by
  rw [incClean, stageEval, randGridPoint_def]; rfl

private lemma norm_incClean_le {Ω : Type*} {a b : ℝ} (hab : a < b) {d : ℕ} {K L ϱ : ℝ}
    (hL : 0 ≤ L) (hϱ : ϱ ∈ Set.Ioc 0 1) {n j : ℕ} (hn : 0 < n) (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (τ : ℕ → Ω → ℝ) {η : EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : InClassF a b d K L ϱ η f) {z : ℝ → EuclideanSpace ℝ (Fin d)}
    (hz : IsODESolution a b d η f z) (ω : Ω) :
    ‖incClean a b n τ f z j ω‖ ≤ odeDerivHolderConst a b K L ϱ * gridStep a b n ^ (ϱ + 1) := by
  set t₀ := gridPoint a b n (j - 1)
  set t₁ := gridPoint a b n j
  set θ := randGridPoint a b n (τClean τ) j ω
  have hj_succ : j - 1 + 1 = j := Nat.sub_add_cancel hj1
  have ht_succ : t₁ = t₀ + gridStep a b n := by
    dsimp only [t₀, t₁]; conv_lhs => rw [← hj_succ, gridPoint_succ]
  have ht_diff : t₁ - t₀ = gridStep a b n := by rw [ht_succ]; ring
  have ht_le : t₀ ≤ t₁ := gridPoint_le_of_le hab.le (Nat.sub_le j 1)
  have ht₀_Icc : t₀ ∈ Set.Icc a b := gridPoint_mem_Icc hab.le hn ((Nat.sub_le j 1).trans hjn)
  have ht₁_Icc : t₁ ∈ Set.Icc a b := gridPoint_mem_Icc hab.le hn hjn
  have hθ_sub : θ ∈ Set.Icc t₀ t₁ :=
    randGridPoint_mem_Icc_subinterval hab.le hj1 (projUnit_mem_Icc (τ j ω))
  have hθ_Icc : θ ∈ Set.Icc a b := ⟨ht₀_Icc.1.trans hθ_sub.1, hθ_sub.2.trans ht₁_Icc.2⟩
  have hsmul_int : gridStep a b n • f θ (z θ) = ∫ _s in t₀..t₁, f θ (z θ) := by
    rw [intervalIntegral.integral_const, ht_diff]
  have hint_fz : IntervalIntegrable (fun s ↦ f s (z s)) volume t₀ t₁ :=
    intervalIntegrable_f_odeSolution hF hz ht₀_Icc ht₁_Icc
  have heq : incClean a b n τ f z j ω = ∫ s in t₀..t₁, (f s (z s) - f θ (z θ)) := by
    rw [incClean_eq_sub_randGridPoint, hsmul_int,
      ← intervalIntegral.integral_sub hint_fz intervalIntegrable_const]
  rw [heq]
  have hstep_pos : 0 < gridStep a b n := gridStep_pos hab hn
  have hbound : ‖∫ s in t₀..t₁, (f s (z s) - f θ (z θ))‖ ≤
      (odeDerivHolderConst a b K L ϱ * gridStep a b n ^ ϱ) * |t₁ - t₀| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    have hs_sub : s ∈ Set.Icc t₀ t₁ :=
      (Set.uIoc_subset_uIcc.trans (Set.uIcc_of_le ht_le).subset) hs
    have hs_Icc : s ∈ Set.Icc a b := ⟨ht₀_Icc.1.trans hs_sub.1, hs_sub.2.trans ht₁_Icc.2⟩
    have hholder := norm_f_odeSolution_sub_le hL hϱ hF hz hθ_Icc hs_Icc
    have habs_le : |s - θ| ≤ gridStep a b n := by
      rw [← ht_diff]
      exact abs_sub_le_iff.mpr ⟨by linarith [hs_sub.2, hθ_sub.1], by linarith [hs_sub.1, hθ_sub.2]⟩
    have hrpow : |s - θ| ^ ϱ ≤ gridStep a b n ^ ϱ :=
      Real.rpow_le_rpow (abs_nonneg _) habs_le hϱ.1.le
    have hC_nn : 0 ≤ odeDerivHolderConst a b K L ϱ :=
      odeDerivHolderConst_nonneg hab.le ((norm_nonneg η).trans ((inClassF_iff ..).mp hF).1) hL ϱ
    exact hholder.trans (mul_le_mul_of_nonneg_left hrpow hC_nn)
  refine hbound.trans_eq ?_
  rw [ht_diff, abs_of_pos hstep_pos, mul_assoc, ← Real.rpow_add_one hstep_pos.ne']

private lemma integral_incClean_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a b : ℝ} (hab : a < b) {d : ℕ} {K L ϱ : ℝ} {n j : ℕ}
    (hn : 0 < n) (hj1 : 1 ≤ j) (hjn : j ≤ n) {τ : ℕ → Ω → ℝ} (hτ : IsUniformIID μ τ)
    {η : EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : InClassF a b d K L ϱ η f) {z : ℝ → EuclideanSpace ℝ (Fin d)}
    (hz : IsODESolution a b d η f z) :
    ∫ ω, incClean a b n τ f z j ω ∂μ = 0 := by
  have hj_succ : j - 1 + 1 = j := Nat.sub_add_cancel hj1
  have hlaw : HasLaw (τ j) (TauCeti.Probability.uniformMeasure 0 1) μ :=
    ((isUniformIID_iff μ τ).mp hτ).2.1 j hj1
  have hcont : Continuous (stageEval a b n f z (j - 1)) :=
    continuous_stageEval hab.le hn (by omega) hF hz
  have hint_eval : Integrable (fun ω ↦ stageEval a b n f z (j - 1) (τ j ω)) μ := by
    have hcomp : Integrable (fun ω ↦ stageEval a b n f z (j - 1) (τ j ω)) μ ↔
        Integrable (stageEval a b n f z (j - 1)) (TauCeti.Probability.uniformMeasure 0 1) := by
      rw [← hlaw.map_eq]
      exact (integrable_map_measure hcont.aestronglyMeasurable hlaw.aemeasurable).symm
    exact hcomp.mpr (TauCeti.Probability.integrable_uniformMeasure hcont.integrableOn_Ioc)
  have hint_c : Integrable (fun _ : Ω ↦
      ∫ s in gridPoint a b n (j - 1)..gridPoint a b n j, f s (z s)) μ :=
    integrable_const _
  rw [show incClean a b n τ f z j = fun ω ↦
      (∫ s in gridPoint a b n (j - 1)..gridPoint a b n j, f s (z s)) -
        stageEval a b n f z (j - 1) (τ j ω) by rfl,
    integral_sub hint_c hint_eval, integral_const, probReal_univ, one_smul,
    ← integral_map hlaw.aemeasurable hcont.aestronglyMeasurable, hlaw.map_eq]
  have h_eq := integral_uniformMeasure_stageEval hab hn (k := j - 1) f z
  rw [hj_succ] at h_eq
  rw [h_eq, sub_self]

end CleanSurrogate

section MartingaleAndHoeffding

private noncomputable def cleanStep {Ω : Type*} {d : ℕ} (a b : ℝ) (n : ℕ) (τ : ℕ → Ω → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : ℝ → EuclideanSpace ℝ (Fin d)) (j : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  if j ≤ n then incClean a b n τ f z j ω else 0

private lemma cleanStep_of_le {Ω : Type*} {d : ℕ} (a b : ℝ) (n : ℕ) (τ : ℕ → Ω → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : ℝ → EuclideanSpace ℝ (Fin d)) {j : ℕ} (hj : j ≤ n) :
    cleanStep a b n τ f z j = incClean a b n τ f z j :=
  funext fun _ ↦ by simp [cleanStep, hj]

private lemma cleanStep_of_not_le {Ω : Type*} {d : ℕ} (a b : ℝ) (n : ℕ) (τ : ℕ → Ω → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : ℝ → EuclideanSpace ℝ (Fin d)) {j : ℕ} (hj : ¬ j ≤ n) :
    cleanStep a b n τ f z j = 0 :=
  funext fun _ ↦ by simp [cleanStep, hj]

private noncomputable def cleanMartingale {Ω : Type*} {d : ℕ} (a b : ℝ) (n : ℕ)
    (τ : ℕ → Ω → ℝ) (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : ℝ → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  ∑ j ∈ Finset.Icc 1 k, cleanStep a b n τ f z j ω

private lemma cleanMartingale_eq_sum {Ω : Type*} {d : ℕ} (a b : ℝ) (n : ℕ)
    (τ : ℕ → Ω → ℝ) (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : ℝ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    cleanMartingale a b n τ f z k = ∑ j ∈ Finset.Icc 1 k, cleanStep a b n τ f z j := by
  ext ω i; simp [cleanMartingale]

private lemma cleanMartingale_eq_quadratureErrorSum_clean {Ω : Type*} {d : ℕ} (a b : ℝ) (n : ℕ)
    (τ : ℕ → Ω → ℝ) (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : ℝ → EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k ≤ n) (ω : Ω) :
    cleanMartingale a b n τ f z k ω =
      quadratureErrorSum a b n d (τClean τ) f z k ω := by
  rw [cleanMartingale, quadratureErrorSum_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2.trans hk
  simp [cleanStep, hjn, incClean_eq_sub_randGridPoint]

private lemma stronglyMeasurable_comap_incClean {Ω : Type*} {a b : ℝ}
    (hab : a ≤ b) {d : ℕ} {K L ϱ : ℝ} {n j : ℕ} (hn : 0 < n) (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (τ : ℕ → Ω → ℝ) {η : EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : InClassF a b d K L ϱ η f) {z : ℝ → EuclideanSpace ℝ (Fin d)}
    (hz : IsODESolution a b d η f z) :
    StronglyMeasurable[MeasurableSpace.comap (τ j) inferInstance]
      (incClean a b n τ f z j) := by
  have hcont : Continuous (fun u : ℝ ↦
      (∫ s in gridPoint a b n (j - 1)..gridPoint a b n j, f s (z s)) -
        stageEval a b n f z (j - 1) u) :=
    continuous_const.sub (continuous_stageEval hab hn (by omega) hF hz)
  have hmeas_comap : @Measurable Ω ℝ (MeasurableSpace.comap (τ j) inferInstance) _ (τ j) :=
    Measurable.of_comap_le le_rfl
  exact (hcont.measurable.comp hmeas_comap).stronglyMeasurable

private lemma martingale_cleanMartingale {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [μ.IsComplete] {a b : ℝ} (hab : a < b) {d : ℕ} {K L ϱ : ℝ}
    (hL : 0 ≤ L) (hϱ : ϱ ∈ Set.Ioc 0 1) {n : ℕ} (hn : 0 < n)
    {τ : ℕ → Ω → ℝ} (hτ : IsUniformIID μ τ) {η : EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : InClassF a b d K L ϱ η f) {z : ℝ → EuclideanSpace ℝ (Fin d)}
    (hz : IsODESolution a b d η f z) :
    Martingale (cleanMartingale a b n τ f z)
      (completedGenFiltration τ μ ((isUniformIID_iff μ τ).mp hτ).1) μ := by
  have hτ_meas : ∀ j, 1 ≤ j → Measurable (τ j) := ((isUniformIID_iff μ τ).mp hτ).1
  set ℱ := completedGenFiltration τ μ hτ_meas
  have hstep_meas : ∀ k j : ℕ, 1 ≤ j → j ≤ k →
      StronglyMeasurable[ℱ k] (cleanStep a b n τ f z j) := by
    intro k j hj1 hjk
    by_cases hjn : j ≤ n
    · rw [cleanStep_of_le _ _ _ _ _ _ hjn]
      have hcomap : StronglyMeasurable[MeasurableSpace.comap (τ j) inferInstance]
          (incClean a b n τ f z j) :=
        stronglyMeasurable_comap_incClean hab.le hn hj1 hjn τ hF hz
      have hle : MeasurableSpace.comap (τ j) inferInstance ≤ ℱ k := by
        change MeasurableSpace.comap (τ j) inferInstance ≤ completedGenFiltration τ μ hτ_meas k
        rw [completedGenFiltration_apply]
        exact (le_iSup₂ (f := fun r _ ↦ MeasurableSpace.comap (τ r) inferInstance)
          j (Finset.mem_Icc.mpr ⟨hj1, hjk⟩)).trans le_sup_left
      exact hcomap.mono hle
    · rw [cleanStep_of_not_le _ _ _ _ _ _ hjn]
      exact stronglyMeasurable_zero
  have hadp : StronglyAdapted ℱ (cleanMartingale a b n τ f z) := by
    intro k
    rw [cleanMartingale_eq_sum]
    refine Finset.stronglyMeasurable_sum _ fun j hj ↦ ?_
    exact hstep_meas k j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
  have hstep_int : ∀ j : ℕ, 1 ≤ j → Integrable (cleanStep a b n τ f z j) μ := by
    intro j hj1
    by_cases hjn : j ≤ n
    · rw [cleanStep_of_le _ _ _ _ _ _ hjn]
      have hsm : StronglyMeasurable (incClean a b n τ f z j) :=
        (stronglyMeasurable_comap_incClean hab.le hn hj1 hjn τ hF hz).mono
          ((hτ_meas j hj1).comap_le)
      exact Integrable.of_bound hsm.aestronglyMeasurable
        (odeDerivHolderConst a b K L ϱ * gridStep a b n ^ (ϱ + 1))
        (Filter.Eventually.of_forall fun ω ↦ norm_incClean_le hab hL hϱ hn hj1 hjn τ hF hz ω)
    · rw [cleanStep_of_not_le _ _ _ _ _ _ hjn]
      exact integrable_zero _ _ _
  have hint : ∀ k : ℕ, Integrable (cleanMartingale a b n τ f z k) μ := fun k ↦
    integrable_finsetSum (Finset.Icc 1 k) fun j hj ↦ hstep_int j (Finset.mem_Icc.mp hj).1
  refine martingale_of_condExp_sub_eq_zero_nat hadp hint fun k ↦ ?_
  have hsub : cleanMartingale a b n τ f z (k + 1) - cleanMartingale a b n τ f z k =
      cleanStep a b n τ f z (k + 1) := by
    ext ω i
    simp only [Pi.sub_apply, cleanMartingale]
    rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
      ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; omega]
    rw [Finset.sum_insert (by simp), add_sub_cancel_right]
  rw [hsub]
  by_cases hkn : k + 1 ≤ n
  · rw [cleanStep_of_le _ _ _ _ _ _ hkn]
    have hcomap := stronglyMeasurable_comap_incClean hab.le hn (Nat.succ_pos k) hkn τ hF hz
    have hindep : Indep (MeasurableSpace.comap (τ (k + 1)) inferInstance) (ℱ k) μ :=
      (indep_completedGenFiltration_succ τ μ hτ_meas ((isUniformIID_iff μ τ).mp hτ).2.2 k).symm
    have hcond := condExp_indep_eq ((hτ_meas (k + 1) (Nat.succ_pos k)).comap_le) (ℱ.le k)
      hcomap hindep
    have hint0 := integral_incClean_eq_zero hab hn (Nat.succ_pos k) hkn hτ hF hz
    filter_upwards [hcond] with ω hω
    simpa [hint0] using hω
  · rw [cleanStep_of_not_le _ _ _ _ _ _ hkn, condExp_zero]

private lemma memLp_cleanMartingale_terminal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a b : ℝ} (hab : a < b) {d : ℕ} {K L ϱ p : ℝ}
    (hL : 0 ≤ L) (hϱ : ϱ ∈ Set.Ioc 0 1) {n : ℕ} (hn : 0 < n)
    (τ : ℕ → Ω → ℝ) (hτ_meas : ∀ j, 1 ≤ j → Measurable (τ j))
    {η : EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : InClassF a b d K L ϱ η f) {z : ℝ → EuclideanSpace ℝ (Fin d)}
    (hz : IsODESolution a b d η f z) :
    MemLp (cleanMartingale a b n τ f z n) (ENNReal.ofReal p) μ := by
  have hsm : StronglyMeasurable (cleanMartingale a b n τ f z n) := by
    rw [cleanMartingale_eq_sum]
    refine Finset.stronglyMeasurable_sum _ fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
    rw [cleanStep_of_le _ _ _ _ _ _ hjn]
    exact (stronglyMeasurable_comap_incClean hab.le hn hj1 hjn τ hF hz).mono
      ((hτ_meas j hj1).comap_le)
  refine MemLp.of_bound hsm.aestronglyMeasurable
    ((n : ℝ) * (odeDerivHolderConst a b K L ϱ * gridStep a b n ^ (ϱ + 1)))
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [cleanMartingale]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j ∈ Finset.Icc 1 n, ‖cleanStep a b n τ f z j ω‖
      ≤ ∑ _j ∈ Finset.Icc 1 n, (odeDerivHolderConst a b K L ϱ * gridStep a b n ^ (ϱ + 1)) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
        simp only [cleanStep, hjn, ↓reduceIte]
        exact norm_incClean_le hab hL hϱ hn hj1 hjn τ hF hz ω
    _ = (n : ℝ) * (odeDerivHolderConst a b K L ϱ * gridStep a b n ^ (ϱ + 1)) := by
        simp [Nat.card_Icc]

private noncomputable def coordObs {d : ℕ} (a b : ℝ) (n : ℕ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : ℝ → EuclideanSpace ℝ (Fin d)) (i : Fin d) (k : Fin n) (t : ℝ) : ℝ :=
  -(stageEval a b n f z (k : ℕ) t i)

private lemma isBoundedMeasurable_coordObs {a b : ℝ} (hab : a ≤ b) {d : ℕ} {K L ϱ : ℝ}
    {n : ℕ} (hn : 0 < n) {η : EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : InClassF a b d K L ϱ η f) {z : ℝ → EuclideanSpace ℝ (Fin d)}
    (hz : IsODESolution a b d η f z) (i : Fin d) (k : Fin n) :
    IsBoundedMeasurable (coordObs a b n f z i k) := by
  have hcont : Continuous (coordObs a b n f z i k) := by
    have hstage := continuous_stageEval hab hn k.isLt hF hz
    exact ((PiLp.continuous_apply 2 _ i).comp hstage).neg
  refine ⟨hcont.measurable, gridStep a b n * odeDerivBound a b K, fun t ↦ ?_⟩
  have hmem := stageEval_mem_Icc hab hn k.isLt t
  have hnorm : |coordObs a b n f z i k t| ≤ ‖stageEval a b n f z k t‖ := by
    rw [coordObs, abs_neg, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (stageEval a b n f z k t) i
  refine hnorm.trans ?_
  rw [stageEval, norm_smul, Real.norm_of_nonneg (gridStep_nonneg hab n)]
  exact mul_le_mul_of_nonneg_left (norm_f_le_odeDerivBound hF hz hmem) (gridStep_nonneg hab n)

private lemma osc_coordObs_le {a b : ℝ} (hab : a < b) {d : ℕ} {K L ϱ : ℝ}
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hϱ : ϱ ∈ Set.Ioc 0 1) {n : ℕ} (hn : 0 < n)
    {η : EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : InClassF a b d K L ϱ η f) {z : ℝ → EuclideanSpace ℝ (Fin d)}
    (hz : IsODESolution a b d η f z) (i : Fin d) (k : Fin n) :
    osc (coordObs a b n f z i k) ≤
      odeDerivHolderConst a b K L ϱ * gridStep a b n ^ (ϱ + 1) := by
  have hstep_pos : 0 < gridStep a b n := gridStep_pos hab hn
  have hC_nn : 0 ≤ odeDerivHolderConst a b K L ϱ :=
    odeDerivHolderConst_nonneg hab.le hK hL ϱ
  refine osc_le_of_forall_abs_sub_le (by positivity) fun t₁ t₂ ↦ ?_
  set θ₁ := gridPoint a b n k + gridStep a b n * projUnit t₁
  set θ₂ := gridPoint a b n k + gridStep a b n * projUnit t₂
  have hθ₁_sub := stageEval_mem_Icc_subinterval (n := n) (k := k) hab.le t₁
  have hθ₂_sub := stageEval_mem_Icc_subinterval (n := n) (k := k) hab.le t₂
  have hθ₁_Icc := stageEval_mem_Icc hab.le hn k.isLt t₁
  have hθ₂_Icc := stageEval_mem_Icc hab.le hn k.isLt t₂
  have hcoord : |coordObs a b n f z i k t₁ - coordObs a b n f z i k t₂| ≤
      ‖stageEval a b n f z k t₂ - stageEval a b n f z k t₁‖ := by
    have hdiff : coordObs a b n f z i k t₁ - coordObs a b n f z i k t₂ =
        (stageEval a b n f z k t₂ - stageEval a b n f z k t₁) i := by
      simp only [coordObs, PiLp.sub_apply]; ring
    rw [hdiff, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le _ i
  refine hcoord.trans ?_
  rw [stageEval, stageEval, ← smul_sub, norm_smul, Real.norm_of_nonneg hstep_pos.le]
  have hholder := norm_f_odeSolution_sub_le hL hϱ hF hz hθ₁_Icc hθ₂_Icc
  have hdiff_le : |θ₂ - θ₁| ≤ gridStep a b n := by
    have ht_diff : gridPoint a b n (k + 1) - gridPoint a b n k = gridStep a b n := by
      rw [gridPoint_succ]; ring
    rw [← ht_diff]
    exact abs_sub_le_iff.mpr ⟨by linarith [hθ₂_sub.2, hθ₁_sub.1],
      by linarith [hθ₂_sub.1, hθ₁_sub.2]⟩
  have hrpow : |θ₂ - θ₁| ^ ϱ ≤ gridStep a b n ^ ϱ :=
    Real.rpow_le_rpow (abs_nonneg _) hdiff_le hϱ.1.le
  calc gridStep a b n * ‖f θ₂ (z θ₂) - f θ₁ (z θ₁)‖
      ≤ gridStep a b n * (odeDerivHolderConst a b K L ϱ * |θ₂ - θ₁| ^ ϱ) :=
        mul_le_mul_of_nonneg_left hholder hstep_pos.le
    _ ≤ gridStep a b n * (odeDerivHolderConst a b K L ϱ * gridStep a b n ^ ϱ) := by gcongr
    _ = odeDerivHolderConst a b K L ϱ * gridStep a b n ^ (ϱ + 1) := by
        rw [mul_left_comm, mul_comm (gridStep a b n), ← Real.rpow_add_one hstep_pos.ne']

private lemma integral_coordObs_eq {a b : ℝ} (hab : a < b) {d : ℕ} {K L ϱ : ℝ} {n : ℕ}
    (hn : 0 < n) {η : EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : InClassF a b d K L ϱ η f) {z : ℝ → EuclideanSpace ℝ (Fin d)}
    (hz : IsODESolution a b d η f z) (i : Fin d) (k : Fin n) :
    ∫ t, coordObs a b n f z i k t ∂(TauCeti.Probability.uniformMeasure 0 1) =
      -((∫ s in gridPoint a b n k..gridPoint a b n (k + 1), f s (z s)) i) := by
  have hcont : Continuous (stageEval a b n f z k) :=
    continuous_stageEval hab.le hn k.isLt hF hz
  have hint : Integrable (stageEval a b n f z k) (TauCeti.Probability.uniformMeasure 0 1) :=
    TauCeti.Probability.integrable_uniformMeasure hcont.integrableOn_Ioc
  let Lproj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i
  have hcomm := Lproj.integral_comp_comm hint
  have hL : ∀ t, Lproj (stageEval a b n f z k t) = stageEval a b n f z k t i :=
    fun t ↦ PiLp.proj_apply 2 (fun _ : Fin d ↦ ℝ) i (stageEval a b n f z k t)
  simp_rw [coordObs, integral_neg, ← hL]
  rw [hcomm, integral_uniformMeasure_stageEval hab hn f z, PiLp.proj_apply]

private lemma cleanMartingale_terminal_coord_eq {Ω : Type*} {a b : ℝ} (hab : a < b) {d : ℕ}
    {K L ϱ : ℝ} {n : ℕ} (hn : 0 < n) (τ : ℕ → Ω → ℝ) {η : EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : InClassF a b d K L ϱ η f) {z : ℝ → EuclideanSpace ℝ (Fin d)}
    (hz : IsODESolution a b d η f z) (i : Fin d) (ω : Ω) :
    cleanMartingale a b n τ f z n ω i =
      Real.sqrt n * seqEmpiricalFunctional (fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1)
        (fun k : Fin n ↦ τ ((k : ℕ) + 1)) (coordObs a b n f z i) ω := by
  have hsqrt_pos : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  rw [seqEmpiricalFunctional_apply, ← mul_assoc, mul_one_div_cancel hsqrt_pos.ne', one_mul]
  rw [cleanMartingale]
  have hsum_eq : (∑ j ∈ Finset.Icc 1 n, cleanStep a b n τ f z j ω) i =
      ∑ k : Fin n, cleanStep a b n τ f z ((k : ℕ) + 1) ω i := by
    have hIcc : Finset.Icc 1 n = Finset.image (fun k : Fin n ↦ (k : ℕ) + 1) Finset.univ := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro ⟨hj1, hjn⟩
        exact ⟨⟨j - 1, by omega⟩, by dsimp; omega⟩
      · rintro ⟨⟨k, hk⟩, rfl⟩
        exact ⟨Nat.succ_pos k, hk⟩
    rw [hIcc, Finset.sum_image (fun x _ y _ hxy ↦ Fin.ext (Nat.succ.inj hxy))]
    have hproj : ∀ (s : Finset (Fin n)) (g : Fin n → EuclideanSpace ℝ (Fin d)),
        (∑ k ∈ s, g k) i = ∑ k ∈ s, g k i := fun s g ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    exact hproj Finset.univ _
  rw [hsum_eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk_le : (k : ℕ) + 1 ≤ n := k.isLt
  simp only [cleanStep, hk_le, ↓reduceIte, incClean, Nat.add_sub_cancel, PiLp.sub_apply]
  rw [integral_coordObs_eq hab hn hF hz i k, coordObs]
  ring

private lemma eLpNorm_cleanMartingale_terminal_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {a b : ℝ} (hab : a < b) {d : ℕ}
    {K L ϱ p : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (hϱ : ϱ ∈ Set.Ioc 0 1) (hp : 1 < p)
    {n : ℕ} (hn : 0 < n) {τ : ℕ → Ω → ℝ} (hτ : IsUniformIID μ τ)
    {η : EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : InClassF a b d K L ϱ η f) {z : ℝ → EuclideanSpace ℝ (Fin d)}
    (hz : IsODESolution a b d η f z) :
    eLpNorm (cleanMartingale a b n τ f z n) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (((d : ℝ) + 1) * Real.sqrt (b - a) * hoeffdingMomentConst p ^ (1 / p) *
        odeDerivHolderConst a b K L ϱ * gridStep a b n ^ (ϱ + 1 / 2)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le
  have hstep_pos : 0 < gridStep a b n := gridStep_pos hab hn
  have hC_nn : 0 ≤ odeDerivHolderConst a b K L ϱ :=
    odeDerivHolderConst_nonneg hab.le hK hL ϱ
  have hτ_meas : ∀ j, 1 ≤ j → Measurable (τ j) := ((isUniformIID_iff μ τ).mp hτ).1
  set M := cleanMartingale a b n τ f z n
  have hM_aesm : AEStronglyMeasurable M μ :=
    (memLp_cleanMartingale_terminal (p := p) hab hL hϱ hn τ hτ_meas hF hz).aestronglyMeasurable
  have hnorm_sum : ∀ ω : Ω, ‖M ω‖ ≤ ∑ i : Fin d, |M ω i| := fun ω ↦ by
    rw [EuclideanSpace.norm_eq]
    have hsq : ∑ i : Fin d, ‖M ω i‖ ^ 2 ≤ (∑ i : Fin d, |M ω i|) ^ 2 := by
      simpa only [Real.norm_eq_abs] using
        Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i ↦ |M ω i|)
          fun i _ ↦ abs_nonneg _
    exact (Real.sqrt_le_sqrt hsq).trans_eq
      (Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦ abs_nonneg _))
  have hmono : eLpNorm M (ENNReal.ofReal p) μ ≤
      eLpNorm (fun ω ↦ ∑ i : Fin d, |M ω i|) (ENNReal.ofReal p) μ :=
    eLpNorm_mono_real hM_aesm fun ω ↦ hnorm_sum ω
  have hsum_le : eLpNorm (fun ω ↦ ∑ i : Fin d, |M ω i|) (ENNReal.ofReal p) μ ≤
      ∑ i : Fin d, eLpNorm (fun ω ↦ |M ω i|) (ENNReal.ofReal p) μ := by
    have hfun : (fun ω ↦ ∑ i : Fin d, |M ω i|) = ∑ i : Fin d, fun ω ↦ |M ω i| := by
      ext ω; simp
    rw [hfun]
    exact eLpNorm_sum_le hp1
  have hindep : iIndepFun (fun k : Fin n ↦ τ ((k : ℕ) + 1)) μ :=
    ((isUniformIID_iff μ τ).mp hτ).2.2.precomp Fin.val_injective
  have hX_meas : ∀ k : Fin n, AEMeasurable (τ ((k : ℕ) + 1)) μ := fun k ↦
    (hτ_meas ((k : ℕ) + 1) (Nat.succ_pos k)).aemeasurable
  have hlaw : ∀ k : Fin n, μ.map (τ ((k : ℕ) + 1)) = TauCeti.Probability.uniformMeasure 0 1 :=
    fun k ↦ (((isUniformIID_iff μ τ).mp hτ).2.1 ((k : ℕ) + 1) (Nat.succ_pos k)).map_eq
  set B : ℝ := Real.sqrt (b - a) * hoeffdingMomentConst p ^ (1 / p) *
    odeDerivHolderConst a b K L ϱ * gridStep a b n ^ (ϱ + 1 / 2)
  have hB_nn : 0 ≤ B := by
    have := hoeffdingMomentConst_nonneg p
    positivity
  have hcoord_le : ∀ i : Fin d, eLpNorm (fun ω ↦ |M ω i|) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal B := by
    intro i
    have hcongr : (fun ω ↦ M ω i) =
        Real.sqrt n • seqEmpiricalFunctional (fun _ ↦ TauCeti.Probability.uniformMeasure 0 1)
          (fun k : Fin n ↦ τ ((k : ℕ) + 1)) (coordObs a b n f z i) := by
      ext ω; exact cleanMartingale_terminal_coord_eq hab hn τ hF hz i ω
    have hMi_aesm : AEStronglyMeasurable (fun ω ↦ M ω i) μ :=
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_aestronglyMeasurable hM_aesm
    have hnorm_eq : eLpNorm (fun ω ↦ |M ω i|) (ENNReal.ofReal p) μ =
        eLpNorm (fun ω ↦ M ω i) (ENNReal.ofReal p) μ := by
      simpa only [Real.norm_eq_abs] using eLpNorm_norm (fun ω ↦ M ω i) hMi_aesm
    rw [hnorm_eq, hcongr, eLpNorm_const_smul]
    have hhoeff := ProbabilityTheory.eLpNorm_seqEmpiricalFunctional_le hindep hX_meas hlaw
      (isBoundedMeasurable_coordObs hab.le hn hF hz i) hp0
    have hosc_le : seqOscRMS (coordObs a b n f z i) ≤
        odeDerivHolderConst a b K L ϱ * gridStep a b n ^ (ϱ + 1) :=
      seqOscRMS_le_of_forall_osc_le (by positivity) (osc_coordObs_le hab hK hL hϱ hn hF hz i)
    have hscale : Real.sqrt n * (hoeffdingMomentConst p ^ (1 / p) *
        (odeDerivHolderConst a b K L ϱ * gridStep a b n ^ (ϱ + 1))) = B := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hba_pos : 0 < b - a := sub_pos.mpr hab
      have hhalf : Real.sqrt n * gridStep a b n ^ (1 / 2 : ℝ) = Real.sqrt (b - a) := by
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul hn_pos.le, gridStep_def,
          mul_div_cancel₀ _ hn_pos.ne']
      have hrpow_split : gridStep a b n ^ (ϱ + 1) =
          gridStep a b n ^ (1 / 2 : ℝ) * gridStep a b n ^ (ϱ + 1 / 2) := by
        rw [← Real.rpow_add hstep_pos]; congr 1; ring
      dsimp only [B]
      rw [hrpow_split]
      calc Real.sqrt n * (hoeffdingMomentConst p ^ (1 / p) *
              (odeDerivHolderConst a b K L ϱ *
                (gridStep a b n ^ (1 / 2 : ℝ) * gridStep a b n ^ (ϱ + 1 / 2))))
          = (Real.sqrt n * gridStep a b n ^ (1 / 2 : ℝ)) * hoeffdingMomentConst p ^ (1 / p) *
              odeDerivHolderConst a b K L ϱ * gridStep a b n ^ (ϱ + 1 / 2) := by ring
        _ = Real.sqrt (b - a) * hoeffdingMomentConst p ^ (1 / p) *
              odeDerivHolderConst a b K L ϱ * gridStep a b n ^ (ϱ + 1 / 2) := by rw [hhalf]
    have hhoeff_B : ‖Real.sqrt n‖ₑ * eLpNorm (seqEmpiricalFunctional
          (fun _ ↦ TauCeti.Probability.uniformMeasure 0 1)
          (fun k : Fin n ↦ τ ((k : ℕ) + 1)) (coordObs a b n f z i))
          (ENNReal.ofReal p) μ ≤ ENNReal.ofReal B := by
      rw [Real.eNorm_of_nonneg (Real.sqrt_nonneg _)]
      calc ENNReal.ofReal (Real.sqrt n) *
              eLpNorm (seqEmpiricalFunctional _ _ _) (ENNReal.ofReal p) μ
          ≤ ENNReal.ofReal (Real.sqrt n) *
              ENNReal.ofReal (hoeffdingMomentConst p ^ (1 / p) *
                seqOscRMS (coordObs a b n f z i)) := by gcongr
        _ ≤ ENNReal.ofReal (Real.sqrt n) *
              ENNReal.ofReal (hoeffdingMomentConst p ^ (1 / p) *
                (odeDerivHolderConst a b K L ϱ * gridStep a b n ^ (ϱ + 1))) := by
              gcongr; exact Real.rpow_nonneg (hoeffdingMomentConst_nonneg p) _
        _ = ENNReal.ofReal (Real.sqrt n * (hoeffdingMomentConst p ^ (1 / p) *
              (odeDerivHolderConst a b K L ϱ * gridStep a b n ^ (ϱ + 1)))) :=
              (ENNReal.ofReal_mul (Real.sqrt_nonneg _)).symm
        _ = ENNReal.ofReal B := by rw [hscale]
    exact hhoeff_B
  calc eLpNorm M (ENNReal.ofReal p) μ
      ≤ ∑ _i : Fin d, ENNReal.ofReal B := hmono.trans (hsum_le.trans (Finset.sum_le_sum fun i _ ↦
        hcoord_le i))
    _ = ENNReal.ofReal ((d : ℝ) * B) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (((d : ℝ) + 1) * B) := by
        refine ENNReal.ofReal_le_ofReal ?_
        exact mul_le_mul_of_nonneg_right (by linarith) hB_nn
    _ = ENNReal.ofReal (((d : ℝ) + 1) * Real.sqrt (b - a) * hoeffdingMomentConst p ^ (1 / p) *
          odeDerivHolderConst a b K L ϱ * gridStep a b n ^ (ϱ + 1 / 2)) := by
        congr 1; dsimp only [B]; ring

end MartingaleAndHoeffding

section MainTheorem

/-- Kruse–Wu maximal `L^p` bound for the cumulative randomized quadrature error sum
`quadratureErrorSum` of an IVP in class `F^ϱ(a, b, d, K, L)` for `1 < p`. -/
theorem eLpNorm_sup_quadratureErrorSum_le {a b : ℝ} (hab : a < b) {d : ℕ}
    {K L ϱ p : ℝ} (hK : 0 ≤ K) (hL : 0 < L) (hϱ : ϱ ∈ Set.Ioc 0 1) (hp : 1 < p)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [μ.IsComplete]
    {τ : ℕ → Ω → ℝ} (hτ : IsUniformIID μ τ) {n : ℕ} (hn : 0 < n)
    {η : EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : InClassF a b d K L ϱ η f) {z : ℝ → EuclideanSpace ℝ (Fin d)}
    (hz : IsODESolution a b d η f z) :
    eLpNorm (fun ω ↦ Finset.sup' (Finset.Icc 1 n) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
      (fun k ↦ ‖quadratureErrorSum a b n d τ f z k ω‖)) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (quadratureBoundConst a b d K L ϱ p * gridStep a b n ^ (ϱ + 1 / 2)) := by
  have hne : (Finset.Icc 1 n).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
  have hτ_meas : ∀ j, 1 ≤ j → Measurable (τ j) := ((isUniformIID_iff μ τ).mp hτ).1
  set M := cleanMartingale a b n τ f z
  have hM_mgle : Martingale M (completedGenFiltration τ μ hτ_meas) μ :=
    martingale_cleanMartingale hab hL.le hϱ hn hτ hF hz
  have hM_memLp : MemLp (M n) (ENNReal.ofReal p) μ :=
    memLp_cleanMartingale_terminal hab hL.le hϱ hn τ hτ_meas hF hz
  have hDoob := hM_mgle.eLpNorm_ofReal_partialSups_norm_le hp hM_memLp
  have hM_norm := eLpNorm_cleanMartingale_terminal_le hab hK hL.le hϱ hp hn hτ hF hz
  have hτ_all : ∀ᵐ ω ∂μ, ∀ j ∈ Finset.Icc 1 n, τClean τ j ω = τ j ω :=
    (Finset.eventually_all (Finset.Icc 1 n)).mpr fun j hj ↦
      τClean_ae_eq hτ (Finset.mem_Icc.mp hj).1
  have h_ae_eq : (fun ω ↦ Finset.sup' (Finset.Icc 1 n) hne
        (fun k ↦ ‖quadratureErrorSum a b n d τ f z k ω‖)) =ᵐ[μ]
      (fun ω ↦ Finset.sup' (Finset.Icc 1 n) hne (fun k ↦ ‖M k ω‖)) := by
    filter_upwards [hτ_all] with ω hω
    refine Finset.sup'_congr hne rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := (Finset.mem_Icc.mp hk).2
    dsimp only [M]
    rw [cleanMartingale_eq_quadratureErrorSum_clean a b n τ f z hk_le ω]
    congr 1
    simp only [quadratureErrorSum_def]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_mem : j ∈ Finset.Icc 1 n :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans hk_le⟩
    simp only [randGridPoint_def, hω j hj_mem]
  have h_le_partial : ∀ ω : Ω, ‖Finset.sup' (Finset.Icc 1 n) hne (fun k ↦ ‖M k ω‖)‖ ≤
      partialSups (fun k ω ↦ ‖M k ω‖) n ω := by
    intro ω
    have hnn : 0 ≤ Finset.sup' (Finset.Icc 1 n) hne (fun k ↦ ‖M k ω‖) :=
      le_trans (norm_nonneg (M 1 ω))
        (Finset.le_sup' (fun k ↦ ‖M k ω‖) (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩))
    rw [Real.norm_of_nonneg hnn]
    refine Finset.sup'_le hne _ fun k hk ↦ ?_
    exact le_partialSups_of_le (fun k ω ↦ ‖M k ω‖) (Finset.mem_Icc.mp hk).2 ω
  have hsup_aesm : AEStronglyMeasurable
      (fun ω ↦ Finset.sup' (Finset.Icc 1 n) hne (fun k ↦ ‖M k ω‖)) μ := by
    have hM_meas : ∀ k : ℕ, Measurable (fun ω ↦ ‖M k ω‖) := fun k ↦
      ((hM_mgle.stronglyMeasurable k).mono
        ((completedGenFiltration τ μ hτ_meas).le k)).measurable.norm
    have hsup_meas : Measurable (fun ω ↦ Finset.sup' (Finset.Icc 1 n) hne (fun k ↦ ‖M k ω‖)) := by
      have h_eq : (fun ω ↦ Finset.sup' (Finset.Icc 1 n) hne (fun k ↦ ‖M k ω‖)) =
          Finset.sup' (Finset.Icc 1 n) hne (fun k ω ↦ ‖M k ω‖) := by
        ext ω; exact (Finset.sup'_apply hne (fun k ω ↦ ‖M k ω‖) ω).symm
      rw [h_eq]
      exact Finset.measurable_sup' hne fun k _ ↦ hM_meas k
    exact hsup_meas.aestronglyMeasurable
  have hp_nonneg : 0 ≤ p / (p - 1) := div_nonneg (zero_lt_one.trans hp).le (sub_pos.mpr hp).le
  calc eLpNorm (fun ω ↦ Finset.sup' (Finset.Icc 1 n) hne
          (fun k ↦ ‖quadratureErrorSum a b n d τ f z k ω‖)) (ENNReal.ofReal p) μ
      = eLpNorm (fun ω ↦ Finset.sup' (Finset.Icc 1 n) hne (fun k ↦ ‖M k ω‖))
          (ENNReal.ofReal p) μ := eLpNorm_congr_ae h_ae_eq
    _ ≤ eLpNorm (partialSups (fun k ω ↦ ‖M k ω‖) n) (ENNReal.ofReal p) μ :=
          eLpNorm_mono_real hsup_aesm h_le_partial
    _ ≤ ENNReal.ofReal (p / (p - 1)) * eLpNorm (M n) (ENNReal.ofReal p) μ := hDoob
    _ ≤ ENNReal.ofReal (p / (p - 1)) *
          ENNReal.ofReal (((d : ℝ) + 1) * Real.sqrt (b - a) *
            hoeffdingMomentConst p ^ (1 / p) * odeDerivHolderConst a b K L ϱ *
            gridStep a b n ^ (ϱ + 1 / 2)) := by gcongr
    _ = ENNReal.ofReal (quadratureBoundConst a b d K L ϱ p * gridStep a b n ^ (ϱ + 1 / 2)) := by
          rw [← ENNReal.ofReal_mul hp_nonneg, quadratureBoundConst_def]
          congr 1; ring

end MainTheorem

end Papers.arxiv_2404_19059
