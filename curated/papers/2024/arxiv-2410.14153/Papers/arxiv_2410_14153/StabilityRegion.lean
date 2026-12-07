module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaoyang Pang, Wanchun Liu, Dusit Niyato,
   Daniel Quevedo, Branka Vucetic, Yonghui Li, "Wireless Human-Machine Collaboration in Industry
   5.0", arXiv:2410.14153 (v1), https://arxiv.org/abs/2410.14153. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14153.Defs
public import Papers.arxiv_2410_14153.ControlLoopDistributions
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# WHMC Stability Region Geometry, Boundary Curves, and Human/HARQ Comparisons

Stability region geometry, downward rectangle closure, HARQ stochastic dominance monotonicity,
Corollary 1(i)--(iii) boundary linearity/convexity and non-convexity results, and Section III-C
two-state Markovian human lag convexity comparisons.

## Main declarations

* `IsInStabilityRegion`, `IsInCorrectedStabilityRegion`, `isInStabilityRegion_mono`,
  `isInCorrectedStabilityRegion_mono`: stability region predicates and downward rectangle closure.
* `tsum_pow_mul_shDelayProb_mono`, `tsum_pow_mul_closedLoopIntervalProb_mono`,
  `stabilityRegion_mono_of_shDelay_tail`, `isInCorrectedStabilityRegion_mono_of_shDelay_tail`:
  SH HARQ tail-dominance stability region monotonicity.
* `alphaHMBoundary`, `stability_boundary_alphaHM_eq`, `stability_boundary_alphaHM_affine`:
  Corollary 1(i) linear boundary in `(αH, αHM)`.
* `cycleGeneratingFun`, `strictMonoOn_cycleGeneratingFun`, `continuousOn_cycleGeneratingFun`,
  `exists_unique_omegaStar`, `stability_boundary_alphaM_linear`: Corollary 1(ii) exact affine
  boundary in `(αM, α)`.
* `crossPairBoundary`, `strictConvexOn_crossPairBoundary`, `oneLinearEq`,
  `hasDerivAt_oneLinearEq`, `hasDerivAt_deriv_oneLinearEq`, `strictConvexOn_oneLinearEq`,
  `nonconvex_stableRegion_of_deterministic`, `not_convex_stableRegion_of_deterministic`,
  `not_convex_stableRegion_alphaH_alphaM`, `not_convex_stableRegion_alphaHM_alpha`,
  `not_convex_stableRegion_alphaHM_alphaM`: Corollary 1(iii) and Appendix B single-term strict
  convexity and deterministic stability region non-convexity across all cross-pairs.
* `humanLagTwoStates`, `prolongedResponseMatrix`, `randomResponseMatrix`,
  `variableResponseMatrix`, `uniformTwoState`, `humanResponseMatrices_isStochasticMatrix`,
  `uniformTwoState_isStationaryMeasure`, `twoStep_lagSumProb_eq_integral_markovChainLaw`,
  `twoStep_lagMoment_variable_lt_random_lt_prolonged`: Section III-C Markov human lag ordering.

## Source correspondence

* `Human_Machine_Collaboration.tex` (`arXiv:2410.14153v1`), Section III-B.2, Section III-C
  (lines 556--567), and Appendix B.

## Formalization Notes

* Corollary 1(ii) (`\label{eq:linearEqual2}`, lines 462--466) gives a false finite-sum formula;
  `stability_boundary_alphaM_linear` proves the exact affine boundary via the unique positive root
  `exists_unique_omegaStar` (`erratum_coro1_eq23_false_boundary`).
* Appendix B's single-term summation for Corollary 1(iii) does not yield the multi-term stability
  boundary `Λ(Ω) = 1 / E[Ω^L]`, which can fail global convexity
  (`erratum_coro1_part3_boundary_nonconvex`).
* See `README.md#formalization-notes` for full discrepancy notes and compiling counterexamples.
-/

public section
namespace Papers.arxiv_2410_14153
open Function MeasureTheory ProbabilityTheory Filter Topology BigOperators Matrix

/-! ### 1. Stability Region Predicates, Rectangle Closure, and HARQ Dominance -/
section StabilityRegionPredicates

/-- Stability region predicate: $\mathbb{E}[\Omega^L]\Lambda < 1$. -/
def IsInStabilityRegion (pBarM : ℝ) (z : ℕ → ℝ) (αHM αM αH α : ℝ) : Prop :=
  0 ≤ αHM ∧ 0 ≤ αM ∧ 0 ≤ αH ∧ 0 < α ∧
    Summable (fun l : ℕ ↦ (machineStepFactor αM α pBarM) ^ l * z l) ∧
    (∑' l : ℕ, (machineStepFactor αM α pBarM) ^ l * z l) * humanStepFactor αHM αH pBarM < 1
@[simp, grind =]
lemma isInStabilityRegion_iff (pBarM : ℝ) (z : ℕ → ℝ) (αHM αM αH α : ℝ) :
    IsInStabilityRegion pBarM z αHM αM αH α ↔ 0 ≤ αHM ∧ 0 ≤ αM ∧ 0 ≤ αH ∧ 0 < α ∧
      Summable (fun l : ℕ ↦ (machineStepFactor αM α pBarM) ^ l * z l) ∧
      (∑' l : ℕ, (machineStepFactor αM α pBarM) ^ l * z l) *
        humanStepFactor αHM αH pBarM < 1 := Iff.rfl

/-- Corrected cycle-cost stability region predicate with `(l - 1)` exponent (Appendix A). -/
def IsInCorrectedStabilityRegion (pBarM : ℝ) (z : ℕ → ℝ) (αHM αM αH α : ℝ) : Prop :=
  0 ≤ αHM ∧ 0 ≤ αM ∧ 0 ≤ αH ∧ 0 < α ∧
    Summable (fun l : ℕ ↦ (machineStepFactor αM α pBarM) ^ (l - 1) * z l) ∧
    (∑' l : ℕ, (machineStepFactor αM α pBarM) ^ (l - 1) * z l) *
      humanStepFactor αHM αH pBarM < 1
@[simp, grind =]
lemma isInCorrectedStabilityRegion_iff (pBarM : ℝ) (z : ℕ → ℝ) (αHM αM αH α : ℝ) :
    IsInCorrectedStabilityRegion pBarM z αHM αM αH α ↔ 0 ≤ αHM ∧ 0 ≤ αM ∧ 0 ≤ αH ∧ 0 < α ∧
      Summable (fun l : ℕ ↦ (machineStepFactor αM α pBarM) ^ (l - 1) * z l) ∧
      (∑' l : ℕ, (machineStepFactor αM α pBarM) ^ (l - 1) * z l) *
        humanStepFactor αHM αH pBarM < 1 := Iff.rfl

private lemma stability_pow_mono_aux {pBarM : ℝ} {z : ℕ → ℝ} (e : ℕ → ℕ)
    (hp : pBarM ∈ Set.Icc 0 1) (hz : ∀ l, 0 ≤ z l) {αHM αM αH α αHM' αM' αH' α' : ℝ}
    (hHM0 : 0 ≤ αHM') (hM0 : 0 ≤ αM') (hH0 : 0 ≤ αH') (hα0 : 0 < α') (hHM_le : αHM' ≤ αHM)
    (hM_le : αM' ≤ αM) (hH_le : αH' ≤ αH) (hα_le : α' ≤ α)
    (hsum : Summable (fun l : ℕ ↦ (machineStepFactor αM α pBarM) ^ (e l) * z l))
    (hlt : (∑' l : ℕ, (machineStepFactor αM α pBarM) ^ (e l) * z l) *
      humanStepFactor αHM αH pBarM < 1) :
    Summable (fun l : ℕ ↦ (machineStepFactor αM' α' pBarM) ^ (e l) * z l) ∧
      (∑' l : ℕ, (machineStepFactor αM' α' pBarM) ^ (e l) * z l) *
        humanStepFactor αHM' αH' pBarM < 1 := by
  have h1 := sub_nonneg.mpr hp.2
  simp only [machineStepFactor_def, humanStepFactor_def] at hsum hlt ⊢
  have hΩ'0 := add_nonneg (mul_nonneg hM0 h1) (mul_nonneg hα0.le hp.1)
  have hle (l : ℕ) : (αM' * (1 - pBarM) + α' * pBarM) ^ e l * z l ≤ (αM * (1 - pBarM) +
      α * pBarM) ^ e l * z l := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hΩ'0 (add_le_add
    (mul_le_mul_of_nonneg_right hM_le h1) (mul_le_mul_of_nonneg_right hα_le hp.1)) _) (hz l)
  have hs' := Summable.of_nonneg_of_le (fun l ↦ mul_nonneg (pow_nonneg hΩ'0 _) (hz l)) hle hsum
  have hE := hs'.tsum_le_tsum hle hsum
  exact ⟨hs', (mul_le_mul hE (add_le_add (mul_le_mul_of_nonneg_right hHM_le h1)
    (mul_le_mul_of_nonneg_right hH_le hp.1)) (add_nonneg (mul_nonneg hHM0 h1)
    (mul_nonneg hH0 hp.1)) ((tsum_nonneg fun l ↦ mul_nonneg (pow_nonneg hΩ'0 _) (hz l)).trans
      hE)).trans_lt hlt⟩

/-- Downward rectangle closure (Section III-B.2, line 474 & Fig. 4). -/
theorem isInStabilityRegion_mono {pBarM : ℝ} {z : ℕ → ℝ} (hp : pBarM ∈ Set.Icc 0 1)
    (hz : ∀ l, 0 ≤ z l) {αHM αM αH α αHM' αM' αH' α' : ℝ}
    (hstab : IsInStabilityRegion pBarM z αHM αM αH α) (hHM0 : 0 ≤ αHM') (hM0 : 0 ≤ αM')
    (hH0 : 0 ≤ αH') (hα0 : 0 < α') (hHM_le : αHM' ≤ αHM) (hM_le : αM' ≤ αM) (hH_le : αH' ≤ αH)
    (hα_le : α' ≤ α) : IsInStabilityRegion pBarM z αHM' αM' αH' α' :=
  ⟨hHM0, hM0, hH0, hα0, stability_pow_mono_aux id hp hz hHM0 hM0 hH0 hα0 hHM_le hM_le hH_le
    hα_le hstab.2.2.2.2.1 hstab.2.2.2.2.2⟩

/-- Downward rectangle closure for `IsInCorrectedStabilityRegion`. -/
theorem isInCorrectedStabilityRegion_mono {pBarM : ℝ} {z : ℕ → ℝ} (hp : pBarM ∈ Set.Icc 0 1)
    (hz : ∀ l, 0 ≤ z l) {αHM αM αH α αHM' αM' αH' α' : ℝ}
    (hstab : IsInCorrectedStabilityRegion pBarM z αHM αM αH α) (hHM0 : 0 ≤ αHM') (hM0 : 0 ≤ αM')
    (hH0 : 0 ≤ αH') (hα0 : 0 < α') (hHM_le : αHM' ≤ αHM) (hM_le : αM' ≤ αM) (hH_le : αH' ≤ αH)
    (hα_le : α' ≤ α) : IsInCorrectedStabilityRegion pBarM z αHM' αM' αH' α' :=
  ⟨hHM0, hM0, hH0, hα0, stability_pow_mono_aux (· - 1) hp hz hHM0 hM0 hH0 hα0 hHM_le hM_le
    hH_le hα_le hstab.2.2.2.2.1 hstab.2.2.2.2.2⟩

private lemma abel_sum_tail_id (a w : ℕ → ℝ) (hw : HasSum w 1) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), a k * w k = a 0 + ∑ k ∈ Finset.range K,
      (a (k + 1) - a k) * (∑' j, w (k + 1 + j)) - a K * (∑' j, w (K + 1 + j)) := by
  have htl (m : ℕ) : ∑' j, w (j + m) = ∑' j, w (m + j) := tsum_congr fun j ↦ by rw [add_comm]
  have hw0 : w 0 = 1 - ∑' j, w (1 + j) := by
    have := hw.summable.sum_add_tsum_nat_add 1
    rw [hw.tsum_eq, Finset.range_one, Finset.sum_singleton, htl 1] at this; linarith
  have hwk (k : ℕ) : w (k + 1) = (∑' j, w (k + 1 + j)) - ∑' j, w (k + 2 + j) := by
    have h1 := hw.summable.sum_add_tsum_nat_add (k + 1)
    have h2 := hw.summable.sum_add_tsum_nat_add (k + 2)
    rw [Finset.sum_range_succ, htl (k + 2)] at h2; rw [htl (k + 1)] at h1; linarith
  induction K with
  | zero => simp [hw0]; ring
  | succ K ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, hwk K]; ring

/-- Abel summation for SH delay moments (`1 ≤ Ω` and `Θ' ≤ Θ` on `Icc 1 N`). -/
theorem tsum_pow_mul_shDelayProb_mono {N : ℕ} {Θ' Θ : ℕ → ℝ} (hN : 1 ≤ N) (hΘ'N : 0 ≤ Θ' N)
    (hΘN1 : Θ N < 1) (hΘ1 : Θ 1 ≤ 1) (hanti' : AntitoneOn Θ' (Set.Icc 1 N))
    (hanti : AntitoneOn Θ (Set.Icc 1 N)) (hmono : ∀ r ∈ Set.Icc 1 N, Θ' r ≤ Θ r) {Ω : ℝ}
    (hΩ : 1 ≤ Ω) (hsum : Summable (fun k : ℕ ↦ Ω ^ k * shDelayProb N Θ k)) :
    Summable (fun k : ℕ ↦ Ω ^ k * shDelayProb N Θ' k) ∧
      ∑' k : ℕ, Ω ^ k * shDelayProb N Θ' k ≤ ∑' k : ℕ, Ω ^ k * shDelayProb N Θ k := by
  let w := shDelayProb N Θ; let w' := shDelayProb N Θ'
  have hΘ'1 := (hmono 1 ⟨le_rfl, hN⟩).trans hΘ1
  have hw'0 := shDelayProb_nonneg_of_antitoneOn hN hΘ'N hΘ'1 hanti'
  have hw0 := shDelayProb_nonneg_of_antitoneOn hN (hΘ'N.trans (hmono N ⟨hN, le_rfl⟩)) hΘ1 hanti
  have hw' := hasSum_shDelayProb_eq_one hN hΘ'N ((hmono N ⟨hN, le_rfl⟩).trans_lt hΘN1) hΘ'1 hanti'
  have hw := hasSum_shDelayProb_eq_one hN (hΘ'N.trans (hmono N ⟨hN, le_rfl⟩)) hΘN1 hΘ1 hanti
  have htail := shDelayProb_tail_mono hN hΘ'N hΘN1 hΘ1 hanti' hanti hmono
  have ha_m : Monotone (fun k : ℕ ↦ Ω ^ k) := fun _ _ h ↦ pow_le_pow_right₀ hΩ h
  have ha_nn (k : ℕ) : (0 : ℝ) ≤ Ω ^ k := pow_nonneg (zero_le_one.trans hΩ) k
  have hbd (n : ℕ) : ∑ k ∈ Finset.range n, Ω ^ k * w' k ≤ ∑' k, Ω ^ k * w k := by
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ n))
      fun k _ _ ↦ mul_nonneg (ha_nn k) (hw'0 k)
    have h1 := abel_sum_tail_id (fun k ↦ Ω ^ k) _ hw' n ▸
      sub_le_self _ (mul_nonneg (ha_nn n) (tsum_nonneg fun _ ↦ hw'0 _))
    have h2 := add_le_add_right (Finset.sum_le_sum (s := Finset.range n) fun k _ ↦
      mul_le_mul_of_nonneg_left (htail k) (sub_nonneg.mpr (ha_m (Nat.le_succ k)))) (Ω ^ 0)
    have htl : Ω ^ n * (∑' j, w (n + 1 + j)) ≤ ∑' j, Ω ^ (n + 1 + j) * w (n + 1 + j) := by
      rw [← tsum_mul_left]; exact ((((summable_nat_add_iff (n + 1)).mpr hw.summable).congr
          fun j ↦ by rw [add_comm]).mul_left (Ω ^ n)).tsum_le_tsum
        (fun j ↦ mul_le_mul_of_nonneg_right (ha_m (by omega)) (hw0 _))
        (((summable_nat_add_iff (n + 1)).mpr hsum).congr fun j ↦ by rw [add_comm])
    have hs := hsum.sum_add_tsum_nat_add (n + 1)
    rw [tsum_congr fun j ↦ by rw [Nat.add_comm j (n + 1)]] at hs
    linarith [abel_sum_tail_id (fun k ↦ Ω ^ k) _ hw n]
  exact ⟨summable_of_sum_range_le (fun k ↦ mul_nonneg (ha_nn k) (hw'0 k)) hbd,
    Real.tsum_le_of_sum_range_le (fun k ↦ mul_nonneg (ha_nn k) (hw'0 k)) hbd⟩

private lemma hasSum_pow_cauchy_geom {f g : ℕ → ℝ} {c Sf Sg : ℝ} (hc0 : 0 ≤ c)
    (hf0 : ∀ k, 0 ≤ f k) (hg0 : ∀ k, 0 ≤ g k) (hf : HasSum (fun k ↦ c ^ k * f k) Sf)
    (hg : HasSum (fun k ↦ c ^ k * g k) Sg) :
    HasSum (fun k ↦ c ^ k * ∑ i ∈ Finset.range (k + 1), f i * g (k - i)) (Sf * Sg) := by
  let fc : ℕ → ℝ := fun k ↦ c ^ k * f k
  let gc : ℕ → ℝ := fun k ↦ c ^ k * g k
  have hprod : Summable (fun x : ℕ × ℕ ↦ fc x.1 * gc x.2) := by
    rw [summable_prod_of_nonneg fun x ↦
      mul_nonneg (mul_nonneg (pow_nonneg hc0 _) (hf0 _)) (mul_nonneg (pow_nonneg hc0 _) (hg0 _))]
    refine ⟨fun x ↦ hg.summable.mul_left (fc x), ?_⟩
    exact (hf.summable.mul_right (∑' y, gc y)).congr fun x ↦ tsum_mul_left.symm
  have hsum := summable_sum_mul_range_of_summable_mul hprod
  have htsum := hf.summable.tsum_mul_tsum_eq_tsum_sum_range hg.summable hprod
  rw [hf.tsum_eq, hg.tsum_eq] at htsum
  have hcg : (fun k ↦ ∑ i ∈ Finset.range (k + 1), fc i * gc (k - i)) =
      fun k ↦ c ^ k * ∑ i ∈ Finset.range (k + 1), f i * g (k - i) := by
    ext k; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have := Finset.mem_range.mp hi; dsimp [fc, gc]
    rw [show c ^ k = c ^ i * c ^ (k - i) by rw [← pow_add, show i + (k - i) = k by omega]]; ring
  rw [hcg] at hsum htsum
  exact htsum ▸ hsum.hasSum

private lemma closedLoop_tonelli_aux {w : ℕ → ℝ} {vc : ℕ → ℕ → ℝ} (hw0 : w 0 = 0)
    (hw_nn : ∀ k, 0 ≤ w k) (hv0 : ∀ m, 1 ≤ m → vc m 0 = 0)
    (hv_nn : ∀ m, 1 ≤ m → ∀ k, 0 ≤ vc m k) {pBarH Ω : ℝ} (hp0 : 0 ≤ pBarH) (hp1 : pBarH < 1)
    (hΩ0 : 0 ≤ Ω) (h_w : Summable (fun k ↦ Ω ^ k * w k))
    (h_v : ∀ m, 1 ≤ m → Summable (fun k ↦ Ω ^ k * vc m k)) :
    let col : ℕ → ℝ := fun l ↦ Ω ^ l * closedLoopIntervalProb (shDelayConv w) vc pBarH l
    let row : ℕ → ℝ := fun m ↦ if m = 0 then 0 else Ω ^ m *
      ((∑' k, Ω ^ k * w k) ^ m * ∑' k, Ω ^ k * vc m k) * openHumanCountProb pBarH m
    (∀ m, 0 ≤ row m) ∧ (Summable col → Summable row ∧ ∑' l, col l = ∑' m, row m) ∧
      (Summable row → Summable col ∧ ∑' l, col l = ∑' m, row m) := by
  intro col row
  let F : ℕ → ℕ → ℝ := fun m l ↦
    Ω ^ l * closedLoopIntervalCondProb (shDelayConv w) vc m l * openHumanCountProb pBarH m
  have hF0 (p : ℕ × ℕ) : 0 ≤ F p.1 p.2 := by
    rcases Nat.eq_zero_or_pos p.1 with h0 | hm
    · simp [F, h0]
    · exact mul_nonneg (mul_nonneg (pow_nonneg hΩ0 p.2) (closedLoopIntervalCondProb_nonneg
        (shDelayConv_nonneg hw_nn p.1) (hv_nn p.1 hm) p.2))
        (openHumanCountProb_nonneg ⟨hp0, hp1.le⟩ p.1)
  have hcol (l : ℕ) : HasSum (fun m ↦ F m l) (col l) := by
    have heq : (∑ m ∈ Finset.range l, F m l) = col l := by
      rw [show col l = Ω ^ l * closedLoopIntervalProb (shDelayConv w) vc pBarH l by rfl,
        closedLoopIntervalProb_eq_sum_range, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by dsimp [F]; ring
    exact heq ▸ hasSum_sum_of_ne_finset_zero fun m hm ↦ by
      simp only [Finset.mem_range, not_lt] at hm; simp [F, closedLoopIntervalCondProb_def, hm]
  have hrow (m : ℕ) : HasSum (F m) (row m) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm; · simp [F, row, hasSum_zero]
    · dsimp [row]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm.ne']
      suffices h : HasSum (fun l ↦ Ω ^ l * closedLoopIntervalCondProb (shDelayConv w) vc m l)
          (Ω ^ m * ((∑' k, Ω ^ k * w k) ^ m * ∑' k, Ω ^ k * vc m k)) from h.mul_right _
      have hconv : HasSum (fun k ↦ Ω ^ k * shDelayConv w m k) ((∑' k, Ω ^ k * w k) ^ m) := by
        induction m, hm using Nat.le_induction with
        | base => simpa [pow_one] using h_w.hasSum
        | succ m hm ih =>
          have hc := hasSum_pow_cauchy_geom hΩ0 (shDelayConv_nonneg hw_nn m) hw_nn ih h_w.hasSum
          rw [← pow_succ] at hc
          exact (funext fun k ↦ congrArg (Ω ^ k * ·) (shDelayConv_succ_eq_sum_range hw0 hm k)) ▸ hc
      have h1 : HasSum (fun n ↦ Ω ^ (n + 1) * ∑ i ∈ Finset.range (n + 2),
          shDelayConv w m i * vc m (n + 1 - i))
          ((∑' k, Ω ^ k * w k) ^ m * ∑' k, Ω ^ k * vc m k) := by
        have h := hasSum_pow_cauchy_geom hΩ0 (shDelayConv_nonneg hw_nn m) (hv_nn m hm) hconv
          (h_v m hm).hasSum
        rw [← hasSum_nat_add_iff' 1] at h; simpa [hv0 m hm] using h
      rw [← hasSum_nat_add_iff' (m + 1), Finset.sum_eq_zero fun l hl ↦ by
        simp [closedLoopIntervalCondProb_def, show l ≤ m by
          have := Finset.mem_range.mp hl; omega], sub_zero]
      have hfun : (fun n ↦ Ω ^ (n + (m + 1)) *
            closedLoopIntervalCondProb (shDelayConv w) vc m (n + (m + 1))) =
          fun n ↦ Ω ^ m * (Ω ^ (n + 1) * ∑ i ∈ Finset.range (n + 2),
            shDelayConv w m i * vc m (n + 1 - i)) := by
        ext n
        rw [closedLoopIntervalCondProb_def, ite_eq_right_iff.mpr (by omega),
          show n + (m + 1) - m = n + 1 by omega, Finset.range_eq_Ico,
          Finset.sum_eq_sum_Ico_succ_bot (by omega), shDelayConv_zero_of_lt hw0 hm,
          zero_mul, zero_add, ← mul_assoc, ← pow_add, show m + (n + 1) = n + (m + 1) by omega]
        rfl
      exact hfun ▸ h1.mul_left (Ω ^ m)
  have hcomm (hF : Summable (fun p : ℕ × ℕ ↦ F p.1 p.2)) : ∑' l, col l = ∑' m, row m := by
    rw [tsum_congr fun l ↦ (hcol l).tsum_eq.symm, Summable.tsum_comm' (f := F) hF
      (fun m ↦ (hrow m).summable) (fun l ↦ (hcol l).summable), tsum_congr fun m ↦ (hrow m).tsum_eq]
  refine ⟨fun m ↦ (hrow m).tsum_eq ▸ tsum_nonneg fun l ↦ hF0 (m, l), fun hS ↦ ?_, fun hR ↦ ?_⟩
  · have hF : Summable (fun p : ℕ × ℕ ↦ F p.1 p.2) := (Equiv.prodComm ℕ ℕ).summable_iff.mp <|
      (summable_prod_of_nonneg fun p ↦ hF0 (p.2, p.1)).mpr
        ⟨fun l ↦ (hcol l).summable, hS.congr fun l ↦ (hcol l).tsum_eq.symm⟩
    exact ⟨((summable_prod_of_nonneg hF0).mp hF).2.congr fun m ↦ (hrow m).tsum_eq, hcomm hF⟩
  · have hF : Summable (fun p : ℕ × ℕ ↦ F p.1 p.2) := (summable_prod_of_nonneg hF0).mpr
      ⟨fun m ↦ (hrow m).summable, hR.congr fun m ↦ (hrow m).tsum_eq.symm⟩
    exact ⟨((summable_prod_of_nonneg fun p ↦ hF0 (p.2, p.1)).mp
      ((Equiv.prodComm ℕ ℕ).summable_iff.mpr hF)).2.congr fun l ↦ (hcol l).tsum_eq, hcomm hF⟩

/-- HARQ stochastic dominance for `closedLoopIntervalProb` (Fig. 5(b)). -/
theorem tsum_pow_mul_closedLoopIntervalProb_mono {S : Type*} [Fintype S] {N : ℕ}
    {Θ' Θ : ℕ → ℝ} (hN : 1 ≤ N) (hΘ'N : 0 ≤ Θ' N) (hΘN1 : Θ N < 1) (hΘ1 : Θ 1 ≤ 1)
    (hanti' : AntitoneOn Θ' (Set.Icc 1 N)) (hanti : AntitoneOn Θ (Set.Icc 1 N))
    (hmono : ∀ r ∈ Set.Icc 1 N, Θ' r ≤ Θ r) {M : Matrix S S ℝ} (hM : IsStochasticMatrix M)
    {v : S → ℝ} (hv : IsProbDist v) {lag : S → ℕ} (hlag : ∀ s, 1 ≤ lag s) {pBarH : ℝ}
    (hp0 : 0 ≤ pBarH) (hp1 : pBarH < 1) {Ω : ℝ} (hΩ : 1 ≤ Ω) (hsum : Summable fun l : ℕ ↦ Ω ^ l *
      closedLoopIntervalProb (shDelayConv (shDelayProb N Θ)) (lagSumProb M v lag) pBarH l) :
    Summable (fun l : ℕ ↦ Ω ^ l * closedLoopIntervalProb
        (shDelayConv (shDelayProb N Θ')) (lagSumProb M v lag) pBarH l) ∧
      ∑' l : ℕ, Ω ^ l * closedLoopIntervalProb (shDelayConv (shDelayProb N Θ'))
          (lagSumProb M v lag) pBarH l ≤
        ∑' l : ℕ, Ω ^ l * closedLoopIntervalProb (shDelayConv (shDelayProb N Θ))
          (lagSumProb M v lag) pBarH l := by
  have hΩ0 := zero_le_one.trans hΩ; obtain ⟨s₀, hs₀⟩ := hv.exists_pos
  have hv1_pos : 0 < lagSumProb M v lag 1 (lag s₀) := by
    rw [lagSumProb_one]
    exact Finset.sum_pos' (fun s _ ↦ by by_cases hs : lag s = lag s₀ <;> simp [hs, hv.nonneg s])
      ⟨s₀, Finset.mem_univ _, by simp [hs₀]⟩
  have hv_sum (m : ℕ) (hm : 1 ≤ m) : Summable (fun k ↦ Ω ^ k * lagSumProb M v lag m k) := by
    have := hv.nonempty; obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
    obtain ⟨smax, _, hsmax⟩ := Finset.exists_max_image Finset.univ lag Finset.univ_nonempty
    refine summable_of_ne_finset_zero (s := Finset.range ((n + 1) * lag smax + 1)) fun k hk ↦ ?_
    rw [lagSumProb_def]; dsimp
    rw [Finset.sum_eq_zero fun δ _ ↦ ite_eq_right_iff.mpr fun hsum' ↦ ?_, mul_zero]
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hsmax (δ i) (Finset.mem_univ _)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Finset.mem_range, not_lt] at this hk; omega
  let w := shDelayProb N Θ; let w' := shDelayProb N Θ'; let vc := lagSumProb M v lag
  have hw0 : w 0 = 0 := shDelayProb_zero N Θ; have hw'0 : w' 0 = 0 := shDelayProb_zero N Θ'
  have hΘ'1 := (hmono 1 ⟨le_rfl, hN⟩).trans hΘ1
  have hw_nn := shDelayProb_nonneg_of_antitoneOn hN (hΘ'N.trans (hmono N ⟨hN, le_rfl⟩)) hΘ1 hanti
  have hw'_nn := shDelayProb_nonneg_of_antitoneOn hN hΘ'N hΘ'1 hanti'
  have hpH1_nn := sub_nonneg.mpr hp1.le; have hvc := lagSumProb_nonneg hM.1 hv.nonneg lag
  have hsc_nn := shDelayConv_nonneg hw_nn
  have h_w : Summable (fun k : ℕ ↦ Ω ^ k * w k) := by
    let p1 := vc 1 (lag s₀); let c := (p1 * (1 - pBarH))⁻¹
    have hc0 : 0 ≤ c := inv_nonneg.mpr (mul_pos hv1_pos (sub_pos.mpr hp1)).le
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (pow_nonneg hΩ0 k) (hw_nn k))
      (fun k ↦ ?_) (((summable_nat_add_iff (lag s₀ + 1)).mpr hsum).mul_left c)
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [hw0, mul_zero]; exact mul_nonneg hc0 (mul_nonneg (pow_nonneg hΩ0 _)
        (closedLoopIntervalProb_nonneg (fun m _ ↦ hsc_nn m) (fun m _ ↦ hvc m) ⟨hp0, hp1.le⟩ _))
    · have hc1 : w k * (p1 * (1 - pBarH)) ≤
          closedLoopIntervalCondProb (shDelayConv w) vc 1 (k + (lag s₀ + 1)) *
            openHumanCountProb pBarH 1 := by
        rw [show w k * (p1 * (1 - pBarH)) = (w k * p1) * openHumanCountProb pBarH 1 by
          simp [mul_assoc]]
        refine mul_le_mul_of_nonneg_right ?_ (openHumanCountProb_nonneg ⟨hp0, hp1.le⟩ 1)
        rw [closedLoopIntervalCondProb_def, ite_eq_right_iff.mpr (by omega)]
        have hmem : k ∈ Finset.Icc 1 (k + (lag s₀ + 1) - 1) := Finset.mem_Icc.mpr ⟨hk, by omega⟩
        refine (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hsc_nn 1 j) (hvc 1 _)) hmem).trans_eq'
          ?_
        dsimp only [w, p1]
        rw [shDelayConv_one_apply, show k + (lag s₀ + 1) - 1 - k = lag s₀ by omega]
      have hz_ge : w k * (p1 * (1 - pBarH)) ≤
          closedLoopIntervalProb (shDelayConv w) vc pBarH (k + (lag s₀ + 1)) := by
        refine hc1.trans ?_
        rw [closedLoopIntervalProb_eq_sum_range]
        exact Finset.single_le_sum (fun m _ ↦ mul_nonneg
          (closedLoopIntervalCondProb_nonneg (hsc_nn m) (hvc m) _)
          (openHumanCountProb_nonneg ⟨hp0, hp1.le⟩ m))
          (Finset.mem_range.mpr (by have := hlag s₀; omega))
      rw [show Ω ^ k * w k = c * (Ω ^ k * (w k * (p1 * (1 - pBarH)))) by
        dsimp [c]
        rw [← div_eq_inv_mul, eq_div_iff (mul_pos hv1_pos (sub_pos.mpr hp1)).ne']; ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_right₀ hΩ (by omega)) hz_ge
        (mul_nonneg (hw_nn k) (mul_nonneg (hvc 1 _) hpH1_nn)) (pow_nonneg hΩ0 _)) hc0
  obtain ⟨h_w', hSw_le⟩ :=
    tsum_pow_mul_shDelayProb_mono hN hΘ'N hΘN1 hΘ1 hanti' hanti hmono hΩ h_w
  have hlag0 : ∀ m, 1 ≤ m → vc m 0 = 0 := fun m hm ↦ lagSumProb_zero_of_lt M v hlag hm
  obtain ⟨_, hton, _⟩ :=
    closedLoop_tonelli_aux hw0 hw_nn hlag0 (fun m _ ↦ hvc m) hp0 hp1 hΩ0 h_w hv_sum
  obtain ⟨hR'_nn, _, hton'⟩ :=
    closedLoop_tonelli_aux hw'0 hw'_nn hlag0 (fun m _ ↦ hvc m) hp0 hp1 hΩ0 h_w' hv_sum
  obtain ⟨hrow_s, heq_w⟩ := hton hsum
  have hrow_le (m : ℕ) : (if m = 0 then 0 else Ω ^ m * ((∑' k, Ω ^ k * w' k) ^ m *
      ∑' k, Ω ^ k * vc m k) * openHumanCountProb pBarH m) ≤ if m = 0 then 0 else
      Ω ^ m * ((∑' k, Ω ^ k * w k) ^ m * ∑' k, Ω ^ k * vc m k) * openHumanCountProb pBarH m := by
    split_ifs with hm; · exact le_rfl
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (tsum_nonneg fun k ↦ mul_nonneg (pow_nonneg hΩ0 k) (hw'_nn k)) hSw_le m)
        (tsum_nonneg fun k ↦ mul_nonneg (pow_nonneg hΩ0 k) (hvc m k))) (pow_nonneg hΩ0 m))
        (openHumanCountProb_nonneg ⟨hp0, hp1.le⟩ m)
  have hrow'_s := Summable.of_nonneg_of_le hR'_nn hrow_le hrow_s
  obtain ⟨hsum', heq_w'⟩ := hton' hrow'_s
  exact ⟨hsum', heq_w' ▸ heq_w ▸ hrow'_s.tsum_le_tsum hrow_le hrow_s⟩

/-- HARQ stochastic dominance stability-region monotonicity (Fig. 5(b), IR ≤ CC ≤ TI). -/
theorem stabilityRegion_mono_of_shDelay_tail {S : Type*} [Fintype S] {N : ℕ} {Θ' Θ : ℕ → ℝ}
    (hN : 1 ≤ N) (hΘ'N : 0 ≤ Θ' N) (hΘN1 : Θ N < 1) (hΘ1 : Θ 1 ≤ 1)
    (hanti' : AntitoneOn Θ' (Set.Icc 1 N)) (hanti : AntitoneOn Θ (Set.Icc 1 N))
    (hmono : ∀ r ∈ Set.Icc 1 N, Θ' r ≤ Θ r) {M : Matrix S S ℝ} (hM : IsStochasticMatrix M)
    {v : S → ℝ} (hv : IsProbDist v) {lag : S → ℕ} (hlag : ∀ s, 1 ≤ lag s) {pBarH pBarM : ℝ}
    {αHM αM αH α : ℝ} (hpH0 : 0 ≤ pBarH) (hpH1 : pBarH < 1) (hpM : pBarM ∈ Set.Icc 0 1)
    (hΩ : 1 ≤ machineStepFactor αM α pBarM) (hstab : IsInStabilityRegion pBarM
      (closedLoopIntervalProb (shDelayConv (shDelayProb N Θ)) (lagSumProb M v lag) pBarH)
      αHM αM αH α) : IsInStabilityRegion pBarM (closedLoopIntervalProb
      (shDelayConv (shDelayProb N Θ')) (lagSumProb M v lag) pBarH) αHM αM αH α := by
  rcases hstab with ⟨hHM0, hM0, hH0, hα0, hsum, hlt⟩
  obtain ⟨hsum', htsum_le⟩ := tsum_pow_mul_closedLoopIntervalProb_mono hN hΘ'N hΘN1 hΘ1
    hanti' hanti hmono hM hv hlag hpH0 hpH1 hΩ hsum
  exact ⟨hHM0, hM0, hH0, hα0, hsum', (mul_le_mul_of_nonneg_right htsum_le (by
    rw [humanStepFactor_def]; exact add_nonneg (mul_nonneg hHM0 (sub_nonneg.mpr hpM.2))
      (mul_nonneg hH0 hpM.1))).trans_lt hlt⟩

/-- HARQ stochastic dominance stability-region monotonicity for `IsInCorrectedStabilityRegion`. -/
theorem isInCorrectedStabilityRegion_mono_of_shDelay_tail {S : Type*} [Fintype S] {N : ℕ}
    {Θ' Θ : ℕ → ℝ} (hN : 1 ≤ N) (hΘ'N : 0 ≤ Θ' N) (hΘN1 : Θ N < 1) (hΘ1 : Θ 1 ≤ 1)
    (hanti' : AntitoneOn Θ' (Set.Icc 1 N)) (hanti : AntitoneOn Θ (Set.Icc 1 N))
    (hmono : ∀ r ∈ Set.Icc 1 N, Θ' r ≤ Θ r) {M : Matrix S S ℝ} (hM : IsStochasticMatrix M)
    {v : S → ℝ} (hv : IsProbDist v) {lag : S → ℕ} (hlag : ∀ s, 1 ≤ lag s) {pBarH pBarM : ℝ}
    {αHM αM αH α : ℝ} (hpH0 : 0 ≤ pBarH) (hpH1 : pBarH < 1) (hpM : pBarM ∈ Set.Icc 0 1)
    (hΩ : 1 ≤ machineStepFactor αM α pBarM) (hstab : IsInCorrectedStabilityRegion pBarM
      (closedLoopIntervalProb (shDelayConv (shDelayProb N Θ)) (lagSumProb M v lag) pBarH)
      αHM αM αH α) : IsInCorrectedStabilityRegion pBarM (closedLoopIntervalProb
      (shDelayConv (shDelayProb N Θ')) (lagSumProb M v lag) pBarH) αHM αM αH α := by
  rcases hstab with ⟨hHM0, hM0, hH0, hα0, hsum, hlt⟩
  let Ω := machineStepFactor αM α pBarM
  let z := closedLoopIntervalProb (shDelayConv (shDelayProb N Θ)) (lagSumProb M v lag) pBarH
  let z' := closedLoopIntervalProb (shDelayConv (shDelayProb N Θ')) (lagSumProb M v lag) pBarH
  have hΩ_pos : 0 < Ω := zero_lt_one.trans_le hΩ
  have hΩ_ne : Ω ≠ 0 := hΩ_pos.ne'
  have hz0 : z 0 = 0 := closedLoopIntervalProb_zero_of_lt_three
    (fun m hm ↦ lagSumProb_zero_of_lt M v hlag (Nat.pos_of_ne_zero (by omega))) pBarH (by decide)
  have hz'0 : z' 0 = 0 := closedLoopIntervalProb_zero_of_lt_three
    (fun m hm ↦ lagSumProb_zero_of_lt M v hlag (Nat.pos_of_ne_zero (by omega))) pBarH (by decide)
  have hrel (f : ℕ → ℝ) (hf0 : f 0 = 0) :
      (fun l : ℕ ↦ Ω ^ (l - 1) * f l) = fun l : ℕ ↦ Ω⁻¹ * (Ω ^ l * f l) := by
    ext l
    cases l with
    | zero => simp [hf0]
    | succ n =>
      change Ω ^ n * f (n + 1) = Ω⁻¹ * (Ω ^ (n + 1) * f (n + 1))
      rw [pow_succ', ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hΩ_ne, one_mul]
  have hsum_l : Summable (fun l : ℕ ↦ Ω ^ l * z l) :=
    (summable_mul_left_iff (inv_ne_zero hΩ_ne)).mp (hrel z hz0 ▸ hsum)
  obtain ⟨hsum'_l, htsum_l_le⟩ := tsum_pow_mul_closedLoopIntervalProb_mono hN hΘ'N hΘN1 hΘ1
    hanti' hanti hmono hM hv hlag hpH0 hpH1 hΩ hsum_l
  have hsum' : Summable (fun l : ℕ ↦ Ω ^ (l - 1) * z' l) := hrel z' hz'0 ▸ hsum'_l.mul_left Ω⁻¹
  have htsum_le : ∑' l : ℕ, Ω ^ (l - 1) * z' l ≤ ∑' l : ℕ, Ω ^ (l - 1) * z l := by
    rw [hrel z' hz'0, hrel z hz0, tsum_mul_left, tsum_mul_left]
    exact mul_le_mul_of_nonneg_left htsum_l_le (inv_nonneg.mpr hΩ_pos.le)
  exact ⟨hHM0, hM0, hH0, hα0, hsum', (mul_le_mul_of_nonneg_right htsum_le (by
    rw [humanStepFactor_def]; exact add_nonneg (mul_nonneg hHM0 (sub_nonneg.mpr hpM.2))
      (mul_nonneg hH0 hpM.1))).trans_lt hlt⟩

end StabilityRegionPredicates

/-! ### 2. Corollary 1(i): Linear Stability Boundary in `(αH, αHM)` (Eq. 22) -/
section Corollary1Part1

/-- Linear stability boundary $\alpha_{HM}(\alpha_H)$ from Corollary 1(i) (eq. 22). -/
noncomputable def alphaHMBoundary (pBarM EΩL αH : ℝ) : ℝ :=
  -(pBarM / (1 - pBarM)) * αH + 1 / (EΩL * (1 - pBarM))
lemma alphaHMBoundary_def (pBarM EΩL : ℝ) : alphaHMBoundary pBarM EΩL =
    fun αH ↦ -(pBarM / (1 - pBarM)) * αH + 1 / (EΩL * (1 - pBarM)) := by rfl
@[simp, grind =]
lemma alphaHMBoundary_apply (pBarM EΩL αH : ℝ) : alphaHMBoundary pBarM EΩL αH =
    -(pBarM / (1 - pBarM)) * αH + 1 / (EΩL * (1 - pBarM)) := by rfl

/-- Corollary 1(i) (`\label{eq:linearEqual1}`, eq. 22). -/
theorem stability_boundary_alphaHM_eq {pBarM EΩL αHM αH : ℝ} (hp1 : pBarM < 1) (hE : 0 < EΩL) :
    EΩL * humanStepFactor αHM αH pBarM = 1 ↔
      αHM = -(pBarM / (1 - pBarM)) * αH + 1 / (EΩL * (1 - pBarM)) := by
  have hpne : 1 - pBarM ≠ 0 := (sub_pos.mpr hp1).ne'; rw [humanStepFactor_def]
  exact ⟨fun h ↦ by field_simp [hpne, hE.ne'] at h ⊢; linarith,
    fun h ↦ by rw [h]; field_simp [hpne, hE.ne']; ring⟩

/-- Corollary 1(i) boundary `alphaHMBoundary` is affine in `αH` (`ConvexOn` and `ConcaveOn`). -/
theorem stability_boundary_alphaHM_affine (pBarM EΩL : ℝ) {s : Set ℝ} (hs : Convex ℝ s) :
    (∃ f : ℝ →ᵃ[ℝ] ℝ, ∀ αH, f αH = alphaHMBoundary pBarM EΩL αH) ∧
      ConvexOn ℝ s (alphaHMBoundary pBarM EΩL) ∧
      ConcaveOn ℝ s (alphaHMBoundary pBarM EΩL) := by
  let f : ℝ →ᵃ[ℝ] ℝ := ((-(pBarM / (1 - pBarM))) • LinearMap.id).toAffineMap +
    AffineMap.const ℝ ℝ (1 / (EΩL * (1 - pBarM)))
  have hid (x y u v : ℝ) (huv : u + v = 1) : alphaHMBoundary pBarM EΩL (u • x + v • y) =
      u • alphaHMBoundary pBarM EΩL x + v • alphaHMBoundary pBarM EΩL y := by
    simp only [alphaHMBoundary_apply, smul_eq_mul]
    conv_lhs => rw [show 1 / (EΩL * (1 - pBarM)) = (u + v) * (1 / (EΩL * (1 - pBarM))) by
      rw [huv, one_mul]]
    ring
  exact ⟨⟨f, fun αH ↦ by simp [f]⟩, ⟨hs, fun x _ y _ u v _ _ huv ↦ (hid x y u v huv).le⟩,
    ⟨hs, fun x _ y _ u v _ _ huv ↦ (hid x y u v huv).ge⟩⟩

end Corollary1Part1

/-! ### 3. Corollary 1(ii): Cycle Generating Function and Affine Boundary in `(αM, α)` -/
section Corollary1Part2

/-- Cycle generating function $g(\Omega) = \sum_{l=0}^{\infty} \Omega^l z_l$. -/
noncomputable def cycleGeneratingFun (z : ℕ → ℝ) (Ω : ℝ) : ℝ := ∑' l : ℕ, Ω ^ l * z l
lemma cycleGeneratingFun_def (z : ℕ → ℝ) (Ω : ℝ) :
    cycleGeneratingFun z Ω = ∑' l : ℕ, Ω ^ l * z l := by rfl
@[simp, grind =]
lemma cycleGeneratingFun_zero {z : ℕ → ℝ} (hz0 : z 0 = 0) : cycleGeneratingFun z 0 = 0 := by
  simp [cycleGeneratingFun_def, fun l : ℕ ↦ show (0 : ℝ) ^ l * z l = 0 by cases l <;> simp [hz0]]

/-- Strict monotonicity of `cycleGeneratingFun z` on `[0, R]`. -/
theorem strictMonoOn_cycleGeneratingFun {z : ℕ → ℝ} {R : ℝ} (hz_nonneg : ∀ l, 0 ≤ z l)
    (hz0 : z 0 = 0) (hz_pos : ∃ l, 1 ≤ l ∧ 0 < z l)
    (hR : Summable (fun l : ℕ ↦ R ^ l * z l)) :
    StrictMonoOn (cycleGeneratingFun z) (Set.Icc 0 R) := by
  have hsb {Ω : ℝ} (hΩ : Ω ∈ Set.Icc 0 R) : Summable (fun l : ℕ ↦ Ω ^ l * z l) :=
    Summable.of_nonneg_of_le (fun l ↦ mul_nonneg (pow_nonneg hΩ.1 l) (hz_nonneg l))
      (fun l ↦ mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hΩ.1 hΩ.2 l) (hz_nonneg l)) hR
  intro Ω₁ hΩ₁ Ω₂ hΩ₂ hlt; obtain ⟨l₀, hl₀_ge, hl₀_pos⟩ := hz_pos
  rw [cycleGeneratingFun_def, cycleGeneratingFun_def]
  refine (hsb hΩ₁).tsum_lt_tsum (fun l ↦ ?_) (i := l₀)
    (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hlt hΩ₁.1 (by omega)) hl₀_pos) (hsb hΩ₂)
  cases l with
  | zero => simp [hz0]
  | succ n => exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hΩ₁.1 hlt.le _) (hz_nonneg _)

/-- Continuity of `cycleGeneratingFun z` on `[0, R]` via Weierstrass M-test. -/
theorem continuousOn_cycleGeneratingFun {z : ℕ → ℝ} {R : ℝ}
    (hz_nonneg : ∀ l, 0 ≤ z l) (hR : Summable (fun l : ℕ ↦ R ^ l * z l)) :
    ContinuousOn (cycleGeneratingFun z) (Set.Icc 0 R) :=
  continuousOn_tsum (fun l ↦ ((continuous_pow l).mul continuous_const).continuousOn) hR
    fun l _ hΩ ↦ (Real.norm_of_nonneg (mul_nonneg (pow_nonneg hΩ.1 l) (hz_nonneg l))).symm ▸
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hΩ.1 hΩ.2 l) (hz_nonneg l)

/-- Existence and uniqueness of `Ω* ∈ (0, R]` solving `cycleGeneratingFun z Ω* = 1 / Λ`. -/
theorem exists_unique_omegaStar {z : ℕ → ℝ} {R Λ : ℝ} (hR0 : 0 ≤ R) (hz_nonneg : ∀ l, 0 ≤ z l)
    (hz0 : z 0 = 0) (hz_pos : ∃ l, 1 ≤ l ∧ 0 < z l) (hR : Summable (fun l : ℕ ↦ R ^ l * z l))
    (hΛ : 0 < Λ) (hge : 1 / Λ ≤ cycleGeneratingFun z R) :
    ∃! ΩStar : ℝ, ΩStar ∈ Set.Ioc 0 R ∧ cycleGeneratingFun z ΩStar = 1 / Λ := by
  obtain ⟨ΩStar, hmem, heq⟩ := intermediate_value_Icc hR0
    (continuousOn_cycleGeneratingFun hz_nonneg hR)
    (by rw [cycleGeneratingFun_zero hz0]; exact ⟨(one_div_pos.mpr hΛ).le, hge⟩)
  have hpos : 0 < ΩStar := lt_of_le_of_ne hmem.1 fun h0 ↦ (one_div_pos.mpr hΛ).ne'
    (by rw [← h0, cycleGeneratingFun_zero hz0] at heq; exact heq.symm)
  exact ⟨ΩStar, ⟨⟨hpos, hmem.2⟩, heq⟩, fun Ω' ⟨⟨hΩ'0, hΩ'R⟩, hΩ'eq⟩ ↦
    (strictMonoOn_cycleGeneratingFun hz_nonneg hz0 hz_pos hR).injOn
      ⟨hΩ'0.le, hΩ'R⟩ hmem (hΩ'eq.trans heq.symm)⟩

/-- Corollary 1(ii) (true affine boundary in `(αM, α)`). -/
theorem stability_boundary_alphaM_linear {z : ℕ → ℝ} {pBarM Λ R ΩStar αM α : ℝ}
    (hz_nonneg : ∀ l, 0 ≤ z l) (hz0 : z 0 = 0) (hz_pos : ∃ l, 1 ≤ l ∧ 0 < z l)
    (hR : Summable (fun l : ℕ ↦ R ^ l * z l)) (hp1 : pBarM < 1) (hΛ : 0 < Λ)
    (hΩStar_mem : ΩStar ∈ Set.Icc 0 R) (hΩStar_eq : cycleGeneratingFun z ΩStar = 1 / Λ)
    (hΩ_mem : machineStepFactor αM α pBarM ∈ Set.Icc 0 R) :
    cycleGeneratingFun z (machineStepFactor αM α pBarM) * Λ = 1 ↔
      αM = -(pBarM / (1 - pBarM)) * α + ΩStar / (1 - pBarM) := by
  have hpne : 1 - pBarM ≠ 0 := (sub_pos.mpr hp1).ne'
  have h1 : cycleGeneratingFun z (machineStepFactor αM α pBarM) * Λ = 1 ↔
      machineStepFactor αM α pBarM = ΩStar :=
    ⟨fun h ↦ (strictMonoOn_cycleGeneratingFun hz_nonneg hz0 hz_pos hR).injOn hΩ_mem hΩStar_mem
      (by rw [hΩStar_eq, eq_div_iff hΛ.ne', h]),
      fun h ↦ by rw [h, hΩStar_eq, one_div_mul_cancel hΛ.ne']⟩
  rw [h1, machineStepFactor_def]
  exact ⟨fun h ↦ by field_simp [hpne] at h ⊢; linarith,
    fun h ↦ by rw [h]; field_simp [hpne]; ring⟩

end Corollary1Part2

/-! ### 4. Corollary 1(iii) & Appendix B: Cross-Pair Boundary Convexity -/
section Corollary1Part3

/-- Generic single-term boundary curve solving $(\omega_0 + w_2 v)^l (l_0 + w_1 u) = c$
for $v(u)$ across any cross-pair $(u, v) \in \{\alpha_H, \alpha_{HM}\} \times \{\alpha, \alpha_M\}$
(Corollary 1(iii), Appendix B). -/
noncomputable def crossPairBoundary (w₁ l₀ w₂ ω₀ c : ℝ) (l : ℕ) (u : ℝ) : ℝ :=
  (1 / w₂) * ((c / (l₀ + w₁ * u)) ^ ((1 : ℝ) / l) - ω₀)

lemma crossPairBoundary_def (w₁ l₀ w₂ ω₀ c : ℝ) (l : ℕ) (u : ℝ) :
    crossPairBoundary w₁ l₀ w₂ ω₀ c l u =
      (1 / w₂) * ((c / (l₀ + w₁ * u)) ^ ((1 : ℝ) / l) - ω₀) := by rfl

private lemma crossPairBoundary_eq_mul_rpow {w₁ l₀ w₂ ω₀ c : ℝ} (l : ℕ) (hc : 0 < c)
    {u : ℝ} (hlin : 0 < l₀ + w₁ * u) :
    crossPairBoundary w₁ l₀ w₂ ω₀ c l u =
      (1 / w₂) * (c ^ ((1 : ℝ) / l) * (l₀ + w₁ * u) ^ (-((1 : ℝ) / l)) - ω₀) := by
  rw [crossPairBoundary_def, div_eq_mul_inv c _, Real.mul_rpow hc.le (inv_nonneg.mpr hlin.le),
    Real.inv_rpow hlin.le, Real.rpow_neg hlin.le]

private lemma hasDerivAt_affine_rpow {w l₀ : ℝ} (q : ℝ) (hl₀ : 0 ≤ l₀) (hw : 0 < w)
    {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun x : ℝ ↦ (l₀ + w * x) ^ q) (w * q * (l₀ + w * u) ^ (q - 1)) u :=
  (by simpa using ((hasDerivAt_id u).const_mul w).const_add l₀ :
    HasDerivAt (fun x : ℝ ↦ l₀ + w * x) w u).rpow_const
    (p := q) (Or.inl (add_pos_of_nonneg_of_pos hl₀ (mul_pos hw hu)).ne')

/-- First-order derivative of `crossPairBoundary w₁ l₀ w₂ ω₀ c l` on `(0, ∞)`. -/
theorem hasDerivAt_crossPairBoundary {w₁ l₀ w₂ ω₀ c : ℝ} (l : ℕ) (hl₀ : 0 ≤ l₀) (hw₁ : 0 < w₁)
    (hw₂ : 0 < w₂) (hc : 0 < c) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (crossPairBoundary w₁ l₀ w₂ ω₀ c l)
      (-(w₁ / w₂) * (c ^ ((1 : ℝ) / l) / l) * (l₀ + w₁ * u) ^ (-1 - (1 : ℝ) / l)) u := by
  let k := c ^ ((1 : ℝ) / l)
  have hg := (((hasDerivAt_affine_rpow (-((1 : ℝ) / l)) hl₀ hw₁ hu).const_mul
    k).sub_const ω₀).const_mul (1 / w₂)
  refine (hg.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hu) fun x hx ↦
    crossPairBoundary_eq_mul_rpow l hc (add_pos_of_nonneg_of_pos hl₀ (mul_pos hw₁ hx)))).congr_deriv
      ?_
  by_cases hl : l = 0
  · simp [hl, k]
  · dsimp [k]; rw [show -((1 : ℝ) / l) - 1 = -1 - (1 : ℝ) / l by ring]
    field_simp [hw₂.ne', Nat.cast_ne_zero.mpr hl]

/-- Second-order derivative of `crossPairBoundary w₁ l₀ w₂ ω₀ c l` on `(0, ∞)`. -/
theorem hasDerivAt_deriv_crossPairBoundary {w₁ l₀ w₂ ω₀ c : ℝ} (l : ℕ) (hl₀ : 0 ≤ l₀)
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hc : 0 < c) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (deriv (crossPairBoundary w₁ l₀ w₂ ω₀ c l))
      ((w₁ ^ 2 / w₂) * ((1 + (1 : ℝ) / l) * c ^ ((1 : ℝ) / l) / l) *
        (l₀ + w₁ * u) ^ (-2 - (1 : ℝ) / l)) u := by
  let m := -(w₁ / w₂) * (c ^ ((1 : ℝ) / l) / l)
  have hf' := (hasDerivAt_affine_rpow (-1 - (1 : ℝ) / l) hl₀ hw₁ hu).const_mul m
  refine (hf'.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hu) fun x hx ↦ by
    rw [(hasDerivAt_crossPairBoundary l hl₀ hw₁ hw₂ hc hx).deriv])).congr_deriv ?_
  dsimp [m]; rw [show (-1 - (1 : ℝ) / l - 1 : ℝ) = -2 - (1 : ℝ) / l by ring]; ring

/-- Corollary 1(iii) / Appendix B: `crossPairBoundary` is strictly convex on `(0, ∞)` for any of
the four cross-pairs `(αH, α)`, `(αH, αM)`, `(αHM, α)`, and `(αHM, αM)`. -/
theorem strictConvexOn_crossPairBoundary {w₁ l₀ w₂ ω₀ c : ℝ} {l : ℕ} (hl : 1 ≤ l)
    (hl₀ : 0 ≤ l₀) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hc : 0 < c) :
    StrictConvexOn ℝ (Set.Ioi 0) (crossPairBoundary w₁ l₀ w₂ ω₀ c l) := by
  refine strictConvexOn_of_deriv2_pos' (convex_Ioi 0) (fun x hx ↦
    (hasDerivAt_crossPairBoundary l hl₀ hw₁ hw₂ hc hx).continuousAt.continuousWithinAt)
    fun x hx ↦ ?_
  change 0 < deriv (deriv (crossPairBoundary w₁ l₀ w₂ ω₀ c l)) x
  rw [(hasDerivAt_deriv_crossPairBoundary l hl₀ hw₁ hw₂ hc hx).deriv]
  have hlin := add_pos_of_nonneg_of_pos hl₀ (mul_pos hw₁ hx)
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hc0 : 0 < c ^ ((1 : ℝ) / l) := Real.rpow_pos_of_pos hc _
  have hr := Real.rpow_pos_of_pos hlin (-2 - (1 : ℝ) / l)
  positivity

/-- Convexity of `crossPairBoundary` on `(0, ∞)`. -/
theorem convexOn_crossPairBoundary {w₁ l₀ w₂ ω₀ c : ℝ} {l : ℕ} (hl : 1 ≤ l) (hl₀ : 0 ≤ l₀)
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hc : 0 < c) :
    ConvexOn ℝ (Set.Ioi 0) (crossPairBoundary w₁ l₀ w₂ ω₀ c l) :=
  (strictConvexOn_crossPairBoundary hl hl₀ hw₁ hw₂ hc).convexOn

/-- Single-term boundary curve $\alpha(\alpha_H)$ (Appendix B, eq. 46). -/
noncomputable def oneLinearEq (pBarM αM αHM pl Lbar : ℝ) (l : ℕ) (αH : ℝ) : ℝ :=
  crossPairBoundary pBarM (αHM * (1 - pBarM)) pBarM (αM * (1 - pBarM)) (1 / (Lbar * pl)) l αH

lemma oneLinearEq_def (pBarM αM αHM pl Lbar : ℝ) (l : ℕ) (αH : ℝ) :
    oneLinearEq pBarM αM αHM pl Lbar l αH = (1 / pBarM) * ((1 / (Lbar * pl) /
      (αHM * (1 - pBarM) + αH * pBarM)) ^ ((1 : ℝ) / l) - αM * (1 - pBarM)) := by
  rw [oneLinearEq, crossPairBoundary_def, mul_comm αH pBarM]

private lemma oneLinearEq_eq_mul_rpow {pBarM αM αHM pl Lbar : ℝ} (l : ℕ) (hpl : 0 < pl)
    (hL : 0 < Lbar) {αH : ℝ} (hΛ : 0 < αHM * (1 - pBarM) + αH * pBarM) :
    oneLinearEq pBarM αM αHM pl Lbar l αH = (1 / pBarM) * (((Lbar * pl) ^ ((1 : ℝ) / l))⁻¹ *
      (αHM * (1 - pBarM) + αH * pBarM) ^ (-((1 : ℝ) / l)) - αM * (1 - pBarM)) := by
  have hLp := mul_pos hL hpl
  rw [oneLinearEq_def, div_div, one_div (Lbar * pl * _), Real.inv_rpow (mul_pos hLp hΛ).le,
    Real.mul_rpow hLp.le hΛ.le, mul_inv, Real.rpow_neg hΛ.le]

/-- Appendix B, eq. (47): first-order derivative $\dot{\alpha}(\alpha_H)$ of `oneLinearEq`. -/
theorem hasDerivAt_oneLinearEq {pBarM αM αHM pl Lbar : ℝ} (l : ℕ) (hαHM : 0 ≤ αHM)
    (hp0 : 0 < pBarM) (hp1 : pBarM < 1) (hpl : 0 < pl) (hL : 0 < Lbar) {αH : ℝ} (hαH : 0 < αH) :
    HasDerivAt (oneLinearEq pBarM αM αHM pl Lbar l) (-((αHM * (1 - pBarM) + αH * pBarM) ^
      (-1 - (1 : ℝ) / l) / ((l : ℝ) * (Lbar * pl) ^ ((1 : ℝ) / l)))) αH := by
  have hfun : oneLinearEq pBarM αM αHM pl Lbar l =
      crossPairBoundary pBarM (αHM * (1 - pBarM)) pBarM (αM * (1 - pBarM))
        (1 / (Lbar * pl)) l := by
    ext x; rw [oneLinearEq_def, crossPairBoundary_def, mul_comm x pBarM]
  have hd := hasDerivAt_crossPairBoundary (w₁ := pBarM) (l₀ := αHM * (1 - pBarM)) (w₂ := pBarM)
    (ω₀ := αM * (1 - pBarM)) (c := 1 / (Lbar * pl)) l (mul_nonneg hαHM (sub_nonneg.mpr hp1.le))
    hp0 hp0 (one_div_pos.mpr (mul_pos hL hpl)) hαH
  refine (hd.congr_of_eventuallyEq (.of_forall fun x ↦ congrFun hfun x)).congr_deriv ?_
  rw [div_self hp0.ne', mul_comm pBarM αH, one_div, Real.inv_rpow (mul_pos hL hpl).le]; ring

/-- Appendix B, eq. (48): second-order derivative $\ddot{\alpha}(\alpha_H)$ of `oneLinearEq`. -/
theorem hasDerivAt_deriv_oneLinearEq {pBarM αM αHM pl Lbar : ℝ} (l : ℕ) (hαHM : 0 ≤ αHM)
    (hp0 : 0 < pBarM) (hp1 : pBarM < 1) (hpl : 0 < pl) (hL : 0 < Lbar) {αH : ℝ} (hαH : 0 < αH) :
    HasDerivAt (deriv (oneLinearEq pBarM αM αHM pl Lbar l)) ((1 + (1 : ℝ) / l) * pBarM *
      (αHM * (1 - pBarM) + αH * pBarM) ^ (-2 - (1 : ℝ) / l) /
      ((l : ℝ) * (Lbar * pl) ^ ((1 : ℝ) / l))) αH := by
  have hfun : oneLinearEq pBarM αM αHM pl Lbar l =
      crossPairBoundary pBarM (αHM * (1 - pBarM)) pBarM (αM * (1 - pBarM))
        (1 / (Lbar * pl)) l := by
    ext x; rw [oneLinearEq_def, crossPairBoundary_def, mul_comm x pBarM]
  have hd := hasDerivAt_deriv_crossPairBoundary (w₁ := pBarM) (l₀ := αHM * (1 - pBarM))
    (w₂ := pBarM) (ω₀ := αM * (1 - pBarM)) (c := 1 / (Lbar * pl)) l
    (mul_nonneg hαHM (sub_nonneg.mpr hp1.le)) hp0 hp0 (one_div_pos.mpr (mul_pos hL hpl)) hαH
  rw [hfun]; refine hd.congr_deriv ?_
  rw [sq, mul_div_cancel_right₀ _ hp0.ne', mul_comm pBarM αH,
    one_div (Lbar * pl), Real.inv_rpow (mul_pos hL hpl).le]; ring

/-- Corollary 1(iii) / Appendix B: `oneLinearEq` is strictly convex on `(0, ∞)`. -/
theorem strictConvexOn_oneLinearEq {pBarM αM αHM pl Lbar : ℝ} {l : ℕ} (hl : 1 ≤ l)
    (hαHM : 0 ≤ αHM) (hp0 : 0 < pBarM) (hp1 : pBarM < 1) (hpl : 0 < pl) (hL : 0 < Lbar) :
    StrictConvexOn ℝ (Set.Ioi 0) (oneLinearEq pBarM αM αHM pl Lbar l) := by
  have hfun : oneLinearEq pBarM αM αHM pl Lbar l =
      crossPairBoundary pBarM (αHM * (1 - pBarM)) pBarM (αM * (1 - pBarM))
        (1 / (Lbar * pl)) l := by
    ext x; rw [oneLinearEq_def, crossPairBoundary_def, mul_comm x pBarM]
  rw [hfun]
  exact strictConvexOn_crossPairBoundary hl (mul_nonneg hαHM (sub_nonneg.mpr hp1.le))
    hp0 hp0 (one_div_pos.mpr (mul_pos hL hpl))

/-- Convexity of `oneLinearEq` on `(0, ∞)`. -/
theorem convexOn_oneLinearEq {pBarM αM αHM pl Lbar : ℝ} {l : ℕ} (hl : 1 ≤ l) (hαHM : 0 ≤ αHM)
    (hp0 : 0 < pBarM) (hp1 : pBarM < 1) (hpl : 0 < pl) (hL : 0 < Lbar) :
    ConvexOn ℝ (Set.Ioi 0) (oneLinearEq pBarM αM αHM pl Lbar l) :=
  (strictConvexOn_oneLinearEq hl hαHM hp0 hp1 hpl hL).convexOn

private lemma det_prod_eval (pBarM : ℝ) (l : ℕ) (αH α : ℝ) :
    cycleGeneratingFun (Pi.single l 1) (machineStepFactor 0 α pBarM) *
      humanStepFactor 0 αH pBarM = (α * pBarM) ^ l * (αH * pBarM) := by
  rw [cycleGeneratingFun_def, tsum_eq_single l (fun k hk ↦ by simp [Pi.single_eq_of_ne hk])]
  simp [machineStepFactor_def, humanStepFactor_def]

private lemma det_boundary_eval {pBarM : ℝ} (hp0 : 0 < pBarM) {l : ℕ} (hl : 1 ≤ l)
    {αH : ℝ} (hαH : 0 < αH) : let α := oneLinearEq pBarM 0 0 1 1 l αH
    0 < α ∧ cycleGeneratingFun (Pi.single l 1) (machineStepFactor 0 α pBarM) *
      humanStepFactor 0 αH pBarM = 1 := by
  intro α; have hΛ : 0 < αH * pBarM := mul_pos hαH hp0
  have hα_eq : α = (αH * pBarM) ^ (-((1 : ℝ) / l)) / pBarM := by
    have h := oneLinearEq_eq_mul_rpow (pBarM := pBarM) (αM := 0) (αHM := 0) (pl := 1) (Lbar := 1)
      l one_pos one_pos (by simpa using hΛ)
    simpa [α, mul_comm, div_eq_mul_inv] using h
  refine ⟨hα_eq ▸ div_pos (Real.rpow_pos_of_pos hΛ _) hp0, ?_⟩
  rw [det_prod_eval, hα_eq, div_mul_cancel₀ _ hp0.ne', ← Real.rpow_natCast, ← Real.rpow_mul hΛ.le,
    show (-((1 : ℝ) / l)) * (l : ℝ) = -1 by field_simp [(Nat.cast_pos.mpr hl).ne'],
    Real.rpow_neg_one, inv_mul_cancel₀ hΛ.ne']

/-- Non-convexity of the deterministic `L = l ≥ 1` stability region (Fig. 4). -/
theorem nonconvex_stableRegion_of_deterministic {pBarM : ℝ} (hp0 : 0 < pBarM) (hp1 : pBarM < 1)
    {l : ℕ} (hl : 1 ≤ l) : ∃ (αH₁ α₁ αH₂ α₂ : ℝ), 0 < αH₁ ∧ 0 < α₁ ∧ 0 < αH₂ ∧ 0 < α₂ ∧
      αH₁ ≠ αH₂ ∧ cycleGeneratingFun (Pi.single l 1) (machineStepFactor 0 α₁ pBarM) *
        humanStepFactor 0 αH₁ pBarM = 1 ∧
      cycleGeneratingFun (Pi.single l 1) (machineStepFactor 0 α₂ pBarM) *
        humanStepFactor 0 αH₂ pBarM = 1 ∧
      1 < cycleGeneratingFun (Pi.single l 1) (machineStepFactor 0 ((α₁ + α₂) / 2) pBarM) *
        humanStepFactor 0 ((αH₁ + αH₂) / 2) pBarM ∧
      ¬ IsInStabilityRegion pBarM (Pi.single l 1) 0 0 ((αH₁ + αH₂) / 2) ((α₁ + α₂) / 2) := by
  let f := oneLinearEq pBarM 0 0 1 1 l
  have h1 := det_boundary_eval hp0 hl (αH := 1) one_pos
  have h2 := det_boundary_eval hp0 hl (αH := 2) two_pos
  have hm := det_boundary_eval hp0 hl (αH := (1 + 2 : ℝ) / 2) (by norm_num)
  have hsc : f ((1 + 2 : ℝ) / 2) < (f 1 + f 2) / 2 := by
    have h := (strictConvexOn_oneLinearEq (αM := 0) (αHM := 0) (pl := 1) (Lbar := 1) hl le_rfl hp0
      hp1 one_pos one_pos).2 (Set.mem_Ioi.mpr one_pos) (Set.mem_Ioi.mpr two_pos) (by norm_num)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    rw [show (1 / 2 : ℝ) • (1 : ℝ) + (1 / 2 : ℝ) • (2 : ℝ) = (1 + 2 : ℝ) / 2 by ring,
      smul_eq_mul, smul_eq_mul] at h
    change f ((1 + 2 : ℝ) / 2) < 1 / 2 * f 1 + 1 / 2 * f 2 at h; linarith
  have hstrict : 1 < cycleGeneratingFun (Pi.single l 1) (machineStepFactor 0 ((f 1 + f 2) / 2)
      pBarM) * humanStepFactor 0 ((1 + 2 : ℝ) / 2) pBarM := by
    rw [det_prod_eval]
    exact (hm.2.symm.trans (det_prod_eval pBarM l ((1 + 2 : ℝ) / 2) _)).trans_lt
      (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (mul_lt_mul_of_pos_right hsc hp0)
        (mul_nonneg hm.1.le hp0.le) (by omega)) (mul_pos (by norm_num) hp0))
  exact ⟨1, f 1, 2, f 2, one_pos, h1.1, two_pos, h2.1, by norm_num, h1.2, h2.2, hstrict,
    fun h ↦ hstrict.not_gt h.2.2.2.2.2⟩

private lemma isInStabilityRegion_single_iff (pBarM : ℝ) (l : ℕ) (αHM αM αH α : ℝ) :
    IsInStabilityRegion pBarM (Pi.single l 1) αHM αM αH α ↔
      0 ≤ αHM ∧ 0 ≤ αM ∧ 0 ≤ αH ∧ 0 < α ∧
        (machineStepFactor αM α pBarM) ^ l * humanStepFactor αHM αH pBarM < 1 := by
  have hs : Summable (fun k : ℕ ↦
      (machineStepFactor αM α pBarM) ^ k * (Pi.single l 1 : ℕ → ℝ) k) :=
    summable_of_ne_finset_zero (s := {l}) fun k hk ↦ by
      simp [Pi.single_eq_of_ne (Finset.mem_singleton.not.mp hk)]
  have hts : (∑' k : ℕ, (machineStepFactor αM α pBarM) ^ k * (Pi.single l 1 : ℕ → ℝ) k) =
      (machineStepFactor αM α pBarM) ^ l := by
    rw [tsum_eq_single l fun k hk ↦ by simp [Pi.single_eq_of_ne hk]]; simp
  simp [IsInStabilityRegion, hs, hts]

private lemma crossPairBoundary_eval {w₁ w₂ ω₀ : ℝ} {l : ℕ} (hl : 1 ≤ l) (hw₁ : 0 < w₁)
    (hw₂ : 0 < w₂) {u : ℝ} (hu : 0 < u) :
    let v := crossPairBoundary w₁ 0 w₂ ω₀ 1 l u
    0 < ω₀ + w₂ * v ∧ (ω₀ + w₂ * v) ^ l * (w₁ * u) = 1 := by
  intro v; have hwu : 0 < w₁ * u := mul_pos hw₁ hu
  have heq : ω₀ + w₂ * v = (w₁ * u) ^ (-((1 : ℝ) / l)) := by
    rw [show v = crossPairBoundary w₁ 0 w₂ ω₀ 1 l u from rfl,
      crossPairBoundary_eq_mul_rpow l one_pos (by simpa using hwu), Real.one_rpow, one_mul,
      zero_add, ← mul_assoc, mul_one_div_cancel hw₂.ne', one_mul, add_sub_cancel]
  refine ⟨heq ▸ Real.rpow_pos_of_pos hwu _, ?_⟩
  rw [heq, ← Real.rpow_natCast, ← Real.rpow_mul hwu.le,
    show (-((1 : ℝ) / l)) * (l : ℝ) = -1 by field_simp [(Nat.cast_pos.mpr hl).ne'],
    Real.rpow_neg_one, inv_mul_cancel₀ hwu.ne']

private lemma crossPairBoundary_pos_of_lt {w₁ w₂ ω₀ : ℝ} (k : ℝ) {l : ℕ} (hl : 1 ≤ l)
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hω₀ : 0 < ω₀) (hk : 1 < k) :
    0 < crossPairBoundary w₁ 0 w₂ ω₀ 1 l (1 / (k * w₁ * ω₀ ^ l)) := by
  have hk0 : 0 < k := zero_lt_one.trans hk
  rw [crossPairBoundary_def, zero_add]
  have hpow : 1 / (w₁ * (1 / (k * w₁ * ω₀ ^ l))) = k * ω₀ ^ l := by
    field_simp [hw₁.ne', hω₀.ne']
  have hrpow : (k * ω₀ ^ l) ^ ((1 : ℝ) / l) = k ^ ((1 : ℝ) / l) * ω₀ := by
    rw [Real.mul_rpow hk0.le (pow_nonneg hω₀.le l), ← Real.rpow_natCast, ← Real.rpow_mul hω₀.le,
      show (l : ℝ) * ((1 : ℝ) / l) = 1 by field_simp [(Nat.cast_pos.mpr hl).ne'], Real.rpow_one]
  have h1 : 1 < k ^ ((1 : ℝ) / l) := Real.one_lt_rpow hk (one_div_pos.mpr (Nat.cast_pos.mpr hl))
  rw [hpow, hrpow]; exact mul_pos (one_div_pos.mpr hw₂) (by nlinarith)

private lemma not_convex_crossPair_slice {w₁ w₂ : ℝ} (ω₀ : ℝ) {l : ℕ} (hl : 1 ≤ l) (hw₁ : 0 < w₁)
    (hw₂ : 0 < w₂) {u₁ u₂ : ℝ} (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (hne : u₁ ≠ u₂)
    (hv₁ : 0 < crossPairBoundary w₁ 0 w₂ ω₀ 1 l u₁)
    (hv₂ : 0 < crossPairBoundary w₁ 0 w₂ ω₀ 1 l u₂) {S : Set (ℝ × ℝ)}
    (hmem : ∀ ⦃p : ℝ × ℝ⦄, 0 < p.1 → 0 < p.2 → (ω₀ + w₂ * p.2) ^ l * (w₁ * p.1) < 1 → p ∈ S)
    (hbound : ∀ ⦃p : ℝ × ℝ⦄, p ∈ S → (ω₀ + w₂ * p.2) ^ l * (w₁ * p.1) < 1) : ¬ Convex ℝ S := by
  intro hconv; let f := crossPairBoundary w₁ 0 w₂ ω₀ 1 l
  have hsc : f ((u₁ + u₂) / 2) < (f u₁ + f u₂) / 2 := by
    have h := (strictConvexOn_crossPairBoundary (l₀ := 0) (ω₀ := ω₀) hl le_rfl hw₁ hw₂ one_pos).2
      (Set.mem_Ioi.mpr hu₁) (Set.mem_Ioi.mpr hu₂) hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    rw [show (1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂ = (u₁ + u₂) / 2 by rw [smul_eq_mul]; ring,
      smul_eq_mul, smul_eq_mul] at h; linarith
  have hum : 0 < (u₁ + u₂) / 2 := by positivity
  obtain ⟨hfm_pos, hfm_eq⟩ := crossPairBoundary_eval (ω₀ := ω₀) hl hw₁ hw₂ hum
  let M := (ω₀ + w₂ * ((f u₁ + f u₂) / 2)) ^ l * (w₁ * ((u₁ + u₂) / 2))
  have hlt1 : ω₀ + w₂ * f ((u₁ + u₂) / 2) < ω₀ + w₂ * ((f u₁ + f u₂) / 2) :=
    by linarith [mul_lt_mul_of_pos_left hsc hw₂]
  have hM : 1 < M := calc
    (1 : ℝ) = (ω₀ + w₂ * f ((u₁ + u₂) / 2)) ^ l * (w₁ * ((u₁ + u₂) / 2)) := hfm_eq.symm
    _ < M := mul_lt_mul_of_pos_right
      (pow_lt_pow_left₀ hlt1 hfm_pos.le (Nat.pos_iff_ne_zero.mp hl)) (mul_pos hw₁ hum)
  let s := (1 + M) / (2 * M)
  have hs0 : 0 < s := div_pos (by linarith) (by linarith)
  have hs1 : s < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hp1 : (s * u₁, f u₁) ∈ S := hmem (mul_pos hs0 hu₁) hv₁ <| by
    rw [show (ω₀ + w₂ * f u₁) ^ l * (w₁ * (s * u₁)) =
      s * ((ω₀ + w₂ * f u₁) ^ l * (w₁ * u₁)) by ring,
      (crossPairBoundary_eval (ω₀ := ω₀) hl hw₁ hw₂ hu₁).2, mul_one]
    exact hs1
  have hp2 : (s * u₂, f u₂) ∈ S := hmem (mul_pos hs0 hu₂) hv₂ <| by
    rw [show (ω₀ + w₂ * f u₂) ^ l * (w₁ * (s * u₂)) =
      s * ((ω₀ + w₂ * f u₂) ^ l * (w₁ * u₂)) by ring,
      (crossPairBoundary_eval (ω₀ := ω₀) hl hw₁ hw₂ hu₂).2, mul_one]
    exact hs1
  have hmid := hbound (hconv hp1 hp2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  rw [show (1 / 2 : ℝ) • (s * u₁, f u₁) + (1 / 2 : ℝ) • (s * u₂, f u₂) =
      (s * ((u₁ + u₂) / 2), (f u₁ + f u₂) / 2) by ext <;> simp <;> ring] at hmid
  have hsM : (ω₀ + w₂ * ((f u₁ + f u₂) / 2)) ^ l * (w₁ * (s * ((u₁ + u₂) / 2))) =
      (1 + M) / 2 := by
    rw [show (ω₀ + w₂ * ((f u₁ + f u₂) / 2)) ^ l * (w₁ * (s * ((u₁ + u₂) / 2))) = s * M by
      dsimp [M]; ring]
    dsimp [s]; field_simp [(zero_lt_one.trans hM).ne']
  rw [hsM] at hmid; linarith

/-- Corollary 1(iii) non-convexity in `(αH, α)` (`αHM = 0`, `αM = 0`, all `0 < pBarM`). -/
theorem not_convex_stableRegion_of_deterministic {pBarM : ℝ} (hp0 : 0 < pBarM)
    {l : ℕ} (hl : 1 ≤ l) :
    ¬ Convex ℝ { p : ℝ × ℝ | IsInStabilityRegion pBarM (Pi.single l 1) 0 0 p.1 p.2 } :=
  not_convex_crossPair_slice 0 hl hp0 hp0 one_pos two_pos (by norm_num)
    (by rw [crossPairBoundary_def, zero_add, sub_zero]
        exact mul_pos (one_div_pos.mpr hp0)
          (Real.rpow_pos_of_pos (one_div_pos.mpr (by positivity)) _))
    (by rw [crossPairBoundary_def, zero_add, sub_zero]
        exact mul_pos (one_div_pos.mpr hp0)
          (Real.rpow_pos_of_pos (one_div_pos.mpr (by positivity)) _))
    (fun p h1 h2 hlt ↦ (isInStabilityRegion_single_iff pBarM l 0 0 p.1 p.2).mpr
      ⟨le_rfl, le_rfl, h1.le, h2, by
        simpa [machineStepFactor_def, humanStepFactor_def, mul_comm] using hlt⟩)
    (fun p hp ↦ by
      have h := ((isInStabilityRegion_single_iff pBarM l 0 0 p.1 p.2).mp hp).2.2.2.2
      simpa [machineStepFactor_def, humanStepFactor_def, mul_comm] using h)

/-- Corollary 1(iii) non-convexity in `(αH, αM)` for any fixed `α₀ > 0` (`αHM = 0`). -/
theorem not_convex_stableRegion_alphaH_alphaM {pBarM α₀ : ℝ} (hp0 : 0 < pBarM) (hp1 : pBarM < 1)
    (hα₀ : 0 < α₀) {l : ℕ} (hl : 1 ≤ l) :
    ¬ Convex ℝ { p : ℝ × ℝ | IsInStabilityRegion pBarM (Pi.single l 1) 0 p.2 p.1 α₀ } := by
  have hp1' : 0 < 1 - pBarM := sub_pos.mpr hp1
  have hω₀ : 0 < α₀ * pBarM := mul_pos hα₀ hp0
  have hlt : 2 * pBarM * (α₀ * pBarM) ^ l < 4 * pBarM * (α₀ * pBarM) ^ l := by
    simp only [mul_assoc]; exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)
  refine not_convex_crossPair_slice (α₀ * pBarM) hl hp0 hp1' (by positivity) (by positivity)
    (ne_of_lt (one_div_lt_one_div_of_lt (by positivity) hlt))
    (crossPairBoundary_pos_of_lt 4 hl hp0 hp1' hω₀ (by norm_num))
    (crossPairBoundary_pos_of_lt 2 hl hp0 hp1' hω₀ (by norm_num))
    (fun p h1 h2 hlt ↦ (isInStabilityRegion_single_iff pBarM l 0 p.2 p.1 α₀).mpr
      ⟨le_rfl, h2.le, h1.le, hα₀, by
        simpa [machineStepFactor_def, humanStepFactor_def, mul_comm, add_comm] using hlt⟩)
    (fun p hp ↦ by
      have h := ((isInStabilityRegion_single_iff pBarM l 0 p.2 p.1 α₀).mp hp).2.2.2.2
      simpa [machineStepFactor_def, humanStepFactor_def, mul_comm, add_comm] using h)

/-- Corollary 1(iii) non-convexity in `(αHM, α)` (`αH = 0`, `αM = 0`). -/
theorem not_convex_stableRegion_alphaHM_alpha {pBarM : ℝ} (hp0 : 0 < pBarM) (hp1 : pBarM < 1)
    {l : ℕ} (hl : 1 ≤ l) :
    ¬ Convex ℝ { p : ℝ × ℝ | IsInStabilityRegion pBarM (Pi.single l 1) p.1 0 0 p.2 } := by
  have hp1' : 0 < 1 - pBarM := sub_pos.mpr hp1
  refine not_convex_crossPair_slice 0 hl hp1' hp0 one_pos two_pos (by norm_num) ?_ ?_
    (fun p h1 h2 hlt ↦ (isInStabilityRegion_single_iff pBarM l p.1 0 0 p.2).mpr
      ⟨h1.le, le_rfl, le_rfl, h2, by
        simpa [machineStepFactor_def, humanStepFactor_def, mul_comm] using hlt⟩)
    (fun p hp ↦ by
      have h := ((isInStabilityRegion_single_iff pBarM l p.1 0 0 p.2).mp hp).2.2.2.2
      simpa [machineStepFactor_def, humanStepFactor_def, mul_comm] using h)
  · rw [crossPairBoundary_def, zero_add, sub_zero]
    exact mul_pos (one_div_pos.mpr hp0) (Real.rpow_pos_of_pos (one_div_pos.mpr (by positivity)) _)
  · rw [crossPairBoundary_def, zero_add, sub_zero]
    exact mul_pos (one_div_pos.mpr hp0) (Real.rpow_pos_of_pos (one_div_pos.mpr (by positivity)) _)

/-- Corollary 1(iii) non-convexity in `(αHM, αM)` for any fixed `α₀ > 0` (`αH = 0`). -/
theorem not_convex_stableRegion_alphaHM_alphaM {pBarM α₀ : ℝ} (hp0 : 0 < pBarM) (hp1 : pBarM < 1)
    (hα₀ : 0 < α₀) {l : ℕ} (hl : 1 ≤ l) :
    ¬ Convex ℝ { p : ℝ × ℝ | IsInStabilityRegion pBarM (Pi.single l 1) p.1 p.2 0 α₀ } := by
  have hp1' : 0 < 1 - pBarM := sub_pos.mpr hp1
  have hω₀ : 0 < α₀ * pBarM := mul_pos hα₀ hp0
  have hlt : 2 * (1 - pBarM) * (α₀ * pBarM) ^ l < 4 * (1 - pBarM) * (α₀ * pBarM) ^ l := by
    simp only [mul_assoc]; exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)
  refine not_convex_crossPair_slice (α₀ * pBarM) hl hp1' hp1' (by positivity) (by positivity)
    (ne_of_lt (one_div_lt_one_div_of_lt (by positivity) hlt))
    (crossPairBoundary_pos_of_lt 4 hl hp1' hp1' hω₀ (by norm_num))
    (crossPairBoundary_pos_of_lt 2 hl hp1' hp1' hω₀ (by norm_num))
    (fun p h1 h2 hlt ↦ (isInStabilityRegion_single_iff pBarM l p.1 p.2 0 α₀).mpr
      ⟨h1.le, h2.le, le_rfl, hα₀, by
        simpa [machineStepFactor_def, humanStepFactor_def, mul_comm, add_comm] using hlt⟩)
    (fun p hp ↦ by
      have h := ((isInStabilityRegion_single_iff pBarM l p.1 p.2 0 α₀).mp hp).2.2.2.2
      simpa [machineStepFactor_def, humanStepFactor_def, mul_comm, add_comm] using h)

end Corollary1Part3

/-! ### 5. Section III-C Human Markov Lag Models and 2-Step Convexity Comparison -/
section HumanMarkovModels

/-- Two-state human control lag vector $\mathcal{S} = \{5, 25\}$ (Section III-C, line 556). -/
def humanLagTwoStates : Fin 2 → ℕ := ![5, 25]
lemma humanLagTwoStates_def : humanLagTwoStates = ![5, 25] := by rfl
/-- Prolonged Response Model $\mathbf{M}_h$ (Section III-C, lines 557--560). -/
noncomputable def prolongedResponseMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 0.9 | 0, 1 => 0.1 | 1, 0 => 0.1 | 1, 1 => 0.9
lemma prolongedResponseMatrix_def : prolongedResponseMatrix =
    Matrix.of fun i j ↦ match i, j with | 0, 0 => 0.9 | 0, 1 => 0.1 | 1, 0 => 0.1 | 1, 1 => 0.9 :=
  by rfl
/-- Random Response Model $\mathbf{M}_e$ (Section III-C, lines 557--561). -/
noncomputable def randomResponseMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 0.5 | 0, 1 => 0.5 | 1, 0 => 0.5 | 1, 1 => 0.5
lemma randomResponseMatrix_def : randomResponseMatrix =
    Matrix.of fun i j ↦ match i, j with | 0, 0 => 0.5 | 0, 1 => 0.5 | 1, 0 => 0.5 | 1, 1 => 0.5 :=
  by rfl
/-- Variable Response Model $\mathbf{M}_l$ (Section III-C, lines 557--562). -/
noncomputable def variableResponseMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 0.1 | 0, 1 => 0.9 | 1, 0 => 0.9 | 1, 1 => 0.1
lemma variableResponseMatrix_def : variableResponseMatrix =
    Matrix.of fun i j ↦ match i, j with | 0, 0 => 0.1 | 0, 1 => 0.9 | 1, 0 => 0.9 | 1, 1 => 0.1 :=
  by rfl
/-- Stationary distribution $(0.5, 0.5)$ for $\mathbf{M}_h, \mathbf{M}_e, \mathbf{M}_l$. -/
noncomputable def uniformTwoState : Fin 2 → ℝ := ![1 / 2, 1 / 2]
lemma uniformTwoState_def : uniformTwoState = ![1 / 2, 1 / 2] := by rfl

/-- `uniformTwoState` is a finite probability distribution (`IsProbDist`). -/
theorem isProbDist_uniformTwoState : IsProbDist uniformTwoState := by
  rw [isProbDist_iff, uniformTwoState_def]
  exact ⟨fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩

/-- `prolongedResponseMatrix`, `randomResponseMatrix`, `variableResponseMatrix` are stochastic. -/
theorem humanResponseMatrices_isStochasticMatrix : IsStochasticMatrix prolongedResponseMatrix ∧
    IsStochasticMatrix randomResponseMatrix ∧ IsStochasticMatrix variableResponseMatrix := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [isStochasticMatrix_iff] <;> simp only [prolongedResponseMatrix_def,
    randomResponseMatrix_def, variableResponseMatrix_def] <;> exact ⟨fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply] <;> norm_num,
    fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_two, Matrix.of_apply] <;> norm_num⟩

/-- `uniformTwoState` is stationary for $\mathbf{M}_h, \mathbf{M}_e, \mathbf{M}_l$. -/
theorem uniformTwoState_isStationaryMeasure :
    IsStationaryMeasure prolongedResponseMatrix uniformTwoState ∧
      IsStationaryMeasure randomResponseMatrix uniformTwoState ∧
      IsStationaryMeasure variableResponseMatrix uniformTwoState := by
  refine ⟨?_, ?_, ?_⟩ <;> (rw [isStationaryMeasure_iff]; ext i; fin_cases i <;> norm_num
    [vecMul, dotProduct, Fin.sum_univ_two, uniformTwoState_def, prolongedResponseMatrix_def,
      randomResponseMatrix_def, variableResponseMatrix_def, Matrix.of_apply])

private lemma twoStep_path_sum_eval (M : Matrix (Fin 2) (Fin 2) ℝ) (Ω : ℝ) :
    (∑ δ : Fin 2 → Fin 2, (uniformTwoState (δ 0) * M (δ 0) (δ 1)) *
        Ω ^ (humanLagTwoStates (δ 0) + humanLagTwoStates (δ 1))) =
      (1 / 2) * (M 0 0 * Ω ^ 10 + (M 0 1 + M 1 0) * Ω ^ 30 + M 1 1 * Ω ^ 50) := by
  let g : (Fin 2 → Fin 2) → ℝ := fun δ ↦ (uniformTwoState (δ 0) * M (δ 0) (δ 1)) *
    Ω ^ (humanLagTwoStates (δ 0) + humanLagTwoStates (δ 1))
  refine (Equiv.sum_comp (Fin.consEquiv fun _ : Fin 2 ↦ Fin 2) g).symm.trans ?_
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  have hsub (a : Fin 2) : (∑ p : Fin 1 → Fin 2, g (Fin.consEquiv _ (a, p))) =
      (1 / 2) * (M a 0 * Ω ^ (humanLagTwoStates a + 5) +
        M a 1 * Ω ^ (humanLagTwoStates a + 25)) :=
    (Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin 2)).symm _).symm.trans <| by
      simp only [g, Fin.consEquiv_apply, Fin.sum_univ_two, Equiv.funUnique_symm_apply]
      fin_cases a <;> simp [uniformTwoState_def, humanLagTwoStates_def] <;> ring
  rw [hsub 0, hsub 1]; simp [humanLagTwoStates_def]; ring

private lemma twoStep_lagSumProb_tsum_eq (M : Matrix (Fin 2) (Fin 2) ℝ) (Ω : ℝ) :
    (∑' k : ℕ, Ω ^ k * lagSumProb M uniformTwoState humanLagTwoStates 2 k) =
      (1 / 2) * (M 0 0 * Ω ^ 10 + (M 0 1 + M 1 0) * Ω ^ 30 + M 1 1 * Ω ^ 50) := by
  have hbd (δ : Fin 2 → Fin 2) : ∑ i : Fin 2, humanLagTwoStates (δ i) ≤ 50 := by
    have h0 (s : Fin 2) : humanLagTwoStates s ≤ 25 := by
      fin_cases s <;> norm_num [humanLagTwoStates_def]
    rw [Fin.sum_univ_two]; linarith [h0 (δ 0), h0 (δ 1)]
  have h2 (k : ℕ) : lagSumProb M uniformTwoState humanLagTwoStates 2 k = ∑ δ : Fin 2 → Fin 2,
      if (∑ i : Fin 2, humanLagTwoStates (δ i)) = k then
        uniformTwoState (δ 0) * M (δ 0) (δ 1) else 0 := by
    rw [lagSumProb_def]; simp
  refine (tsum_eq_sum (s := Finset.range 51) fun k hk ↦ ?_).trans ?_
  · rw [h2, Finset.sum_eq_zero fun δ _ ↦ ite_eq_right_iff.mpr fun h ↦ by
      have := hbd δ; have := Finset.mem_range.not.mp hk; omega, mul_zero]
  · simp_rw [h2, Finset.mul_sum]; refine Finset.sum_comm.trans <|
      (Finset.sum_congr rfl fun δ _ ↦ ?_).trans (twoStep_path_sum_eval M Ω)
    rw [Finset.sum_eq_single (∑ i : Fin 2, humanLagTwoStates (δ i))]
    · simp [Fin.sum_univ_two, mul_comm]
    · exact fun k _ hk ↦ by rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hk, mul_zero]
    · exact fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (hbd δ))) hnot

/-- Bridge linking 2-step `lagSumProb` exponential moment to `markovChainLaw`. -/
theorem twoStep_lagSumProb_eq_integral_markovChainLaw
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsStochasticMatrix M) (Ω : ℝ) :
    (∑' k : ℕ, Ω ^ k * lagSumProb M uniformTwoState humanLagTwoStates 2 k) =
      ∫ ω : ℕ → Fin 2, Ω ^ (humanLagTwoStates (ω 0) + humanLagTwoStates (ω 1))
        ∂(TauCeti.Probability.markovChainLaw
          (probVecMeasure uniformTwoState isProbDist_uniformTwoState.nonneg
            isProbDist_uniformTwoState.sum_eq_one) (stochasticMatrixKernel M hM.1 hM.2)) := by
  have hint := integral_markovChainLaw_prefix isProbDist_uniformTwoState.nonneg
    isProbDist_uniformTwoState.sum_eq_one hM.1 hM.2 1
    (fun δ : Fin 2 → Fin 2 ↦ Ω ^ (humanLagTwoStates (δ 0) + humanLagTwoStates (δ 1)))
  simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.mod_succ, Fin.prod_univ_one,
    Fin.castSucc_zero, Fin.succ_zero_eq_one] at hint
  exact (twoStep_lagSumProb_tsum_eq M Ω).trans ((twoStep_path_sum_eval M Ω).symm.trans hint.symm)

/-- Section III-C 2-step convexity comparison (Fig. 5(a)): for `0 < Ω` and `Ω ≠ 1`,
`E_{M_l}[Ω^(τ₁ + τ₂)] < E_{M_e}[Ω^(τ₁ + τ₂)] < E_{M_h}[Ω^(τ₁ + τ₂)]`. -/
theorem twoStep_lagMoment_variable_lt_random_lt_prolonged {Ω : ℝ} (hΩ0 : 0 < Ω) (hΩ1 : Ω ≠ 1) :
    (∑' k : ℕ, Ω ^ k * lagSumProb variableResponseMatrix uniformTwoState humanLagTwoStates 2 k) <
      (∑' k : ℕ, Ω ^ k * lagSumProb randomResponseMatrix uniformTwoState humanLagTwoStates 2 k) ∧
      (∑' k : ℕ, Ω ^ k * lagSumProb randomResponseMatrix uniformTwoState humanLagTwoStates 2 k) <
        (∑' k : ℕ, Ω ^ k *
          lagSumProb prolongedResponseMatrix uniformTwoState humanLagTwoStates 2 k) := by
  rw [twoStep_lagSumProb_tsum_eq, twoStep_lagSumProb_tsum_eq, twoStep_lagSumProb_tsum_eq]
  have h20 : Ω ^ 20 ≠ 1 := (lt_or_gt_of_ne hΩ1).elim
    (fun h ↦ (pow_lt_one₀ hΩ0.le h (by norm_num)).ne) (fun h ↦ (one_lt_pow₀ h (by norm_num)).ne')
  have hgap : 0 < (1 / 5 : ℝ) * Ω ^ 10 * (Ω ^ 20 - 1) ^ 2 :=
    mul_pos (mul_pos (by norm_num) (pow_pos hΩ0 10)) (sq_pos_of_ne_zero (sub_ne_zero.mpr h20))
  have hd1 : (1 / 2 : ℝ) * (0.5 * Ω ^ 10 + (0.5 + 0.5) * Ω ^ 30 + 0.5 * Ω ^ 50) - (1 / 2) *
      (0.1 * Ω ^ 10 + (0.9 + 0.9) * Ω ^ 30 + 0.1 * Ω ^ 50) =
      (1 / 5 : ℝ) * Ω ^ 10 * (Ω ^ 20 - 1) ^ 2 := by ring
  have hd2 : (1 / 2 : ℝ) * (0.9 * Ω ^ 10 + (0.1 + 0.1) * Ω ^ 30 + 0.9 * Ω ^ 50) - (1 / 2) *
      (0.5 * Ω ^ 10 + (0.5 + 0.5) * Ω ^ 30 + 0.5 * Ω ^ 50) =
      (1 / 5 : ℝ) * Ω ^ 10 * (Ω ^ 20 - 1) ^ 2 := by ring
  simp only [variableResponseMatrix_def, randomResponseMatrix_def, prolongedResponseMatrix_def,
    Matrix.of_apply]
  exact ⟨by linarith, by linarith⟩

end HumanMarkovModels
end Papers.arxiv_2410_14153
