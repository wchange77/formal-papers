module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angelia Nedich, Tatiana Tatarenko, "Huber
   Loss-Based Penalty Approach to Problems with Linear Constraints", arXiv:2311.00874 (v1),
   https://arxiv.org/abs/2311.00874. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2311_00874.StrongConvexRate

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Joint Multi-Constraint Stochastic Witness and Counterexamples

Concrete multi-constraint i.i.d. stochastic problem witness jointly satisfying all assumptions of
the strongly convex convergence-rate theorem (`exists_joint_stochastic_problem_instance`), together
with the strongly convex constant-penalty counterexample
(`lem_prel_est_strong_verbatim_counterexample`).

## Main declarations

- `Papers.arxiv_2311_00874.lem_prel_est_strong_verbatim_counterexample`: concrete strongly
  convex constant-penalty counterexample violating the un-repaired distance inequality of
  Lemma 13 (lines 1494–1514 of `arXiv:2311.00874v1`).
- `Papers.arxiv_2311_00874.exists_joint_stochastic_problem_instance`: two-constraint i.i.d.
  product-measure stochastic instance on $\mathbb{R}^2$ jointly inhabiting every assumption of
  `prop_converg_rate_strong`.
-/

public section

namespace Papers.arxiv_2311_00874

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Topology

/-- Concrete strongly convex counterexample on $\mathbb{R}^1$ ($m = 1$, $X = (-\infty, 0]$,
$f(x) = \frac{1}{2}(x_0 - 10)^2$, $\mu = 1$, $s = \mathrm{strongStepSeq}\,1$, $\gamma_k = 1$,
$\delta_k = 1 / (\max(k, 1))^2$, $x_1 = 10$) satisfying every verbatim hypothesis of the
preliminary strongly convex lemma (`BoundedIterSubgrad` with $M = 10$ and Hoffman constant
$\beta = 1$), yet satisfying $\mathbb{E}[\mathrm{dist}(\bar{x}_t^{\mathrm{av}}, X)] \ge 8$ for all
$t \ge 1$ while refuting the un-repaired distance inequality for every $k_1 \ge 1$ and $\beta > 0$.
-/
theorem lem_prel_est_strong_verbatim_counterexample :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ (1 / 2 : ℝ) * (z 0 - 10) ^ 2
    let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun z ↦ EuclideanSpace.single 0 (z 0 - 10)
    let a : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 1
    let b : Fin 1 → ℝ := fun _ ↦ 0
    let X := feasibleSet a b
    let P : Measure Unit := Measure.dirac ()
    let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit) :=
      { seq := fun _ ↦ ⊤, mono' := fun _ _ _ ↦ le_rfl, le' := fun _ ↦ le_rfl }
    let x₁ : Unit → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 10
    let idx : ℕ → Unit → Fin 1 := fun _ _ ↦ 0
    let s : ℕ → ℝ := strongStepSeq 1
    let γ : ℕ → ℝ := fun _ ↦ 1
    let δ : ℕ → ℝ := fun k ↦ 1 / (max (k : ℝ) 1) ^ 2
    let x := randIncrementalIter g γ δ s a b x₁ idx
    StrongConvexOn Set.univ 1 f ∧ Measurable g ∧ (∀ z, g z ∈ subdiff f z) ∧ (∀ i, a i ≠ 0) ∧
      X.Nonempty ∧
      (∀ z, Metric.infDist z X ≤
        (1 : ℝ) * ∑ i : Fin 1, Metric.infDist z (constraintSet a b i)) ∧
      IsUniformConstraintSampling ℱ x₁ idx P ∧ MemLp x₁ 2 P ∧
      BoundedIterSubgrad g X x 10 P ∧
      (∀ k : ℕ, 1 ≤ k → 0 < γ k ∧ 0 < δ k ∧ s k = 2 / (1 * (k : ℝ))) ∧
      (∀ t : ℕ, 1 ≤ t →
        8 ≤ ∫ ω, Metric.infDist (invWeightedAvg s (fun k ↦ x k ω) t) X ∂P) ∧
      ∀ β > 0, ¬ ∃ k₁ : ℕ, 1 ≤ k₁ ∧ ∀ t : ℕ, k₁ ≤ t →
        ∫ ω, Metric.infDist (invWeightedAvg s (fun k ↦ x k ω) t) X ∂P ≤
          (invWeightSum s k₁ / invWeightSum s t) *
            ∫ ω, Metric.infDist (invWeightedAvg s (fun k ↦ x k ω) k₁) X ∂P +
          ((1 : ℝ) * β * (γ k₁)⁻¹ * (s (k₁ - 1))⁻¹ ^ 2 / invWeightSum s t) *
            ∫ ω, (Metric.infDist (x k₁ ω) X) ^ 2 ∂P +
          ((1 : ℝ) * β * ∑ k ∈ Finset.Icc k₁ t, (γ k)⁻¹ * strongRateNoise a 10 γ δ s k) /
            invWeightSum s t := by
  intro f g a b X P ℱ x₁ idx s γ δ x
  let z₁₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 10
  have hnorm_s : ∀ r : ℝ, ‖EuclideanSpace.single (0 : Fin 1) r‖ = |r| := fun r ↦ by
    rw [PiLp.norm_eq_of_L2]; simp [Real.sqrt_sq_eq_abs]
  have hnorm_v : ∀ z : EuclideanSpace ℝ (Fin 1), ‖z‖ ^ 2 = (z 0) ^ 2 := fun z ↦ by
    rw [PiLp.norm_sq_eq_of_L2]; simp
  have hf_eq : f = fun z ↦ (1 / 2 : ℝ) * ‖z - z₁₀‖ ^ 2 := by
    ext z; dsimp [f, z₁₀]; rw [hnorm_v]; simp
  have hg_eq : g = fun z ↦ z - z₁₀ := by ext z i; fin_cases i; simp [g, z₁₀]
  obtain ⟨hf_sc, hsub_eq⟩ := strongConvexOn_one_half_norm_sub_sq z₁₀
  rw [← hf_eq] at hf_sc hsub_eq
  have ha_nz : ∀ i, a i ≠ 0 := fun i h0 ↦ by
    have h1 : (a i) 0 = 0 := by rw [h0]; simp
    dsimp [a] at h1; norm_num at h1
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ X := by
    rw [mem_feasibleSet_iff]; intro i; simp [a, b]
  have hne : X.Nonempty := ⟨0, h0_mem⟩
  have hsamp : IsUniformConstraintSampling ℱ x₁ idx P := by
    rw [isUniformConstraintSampling_iff]
    refine ⟨stronglyMeasurable_const, fun _ _ ↦ measurable_const, fun _ _ ↦ ?_, fun _ _ i ↦ ?_⟩
    · rw [Indep_iff]; intro t₁ t₂ _ _
      by_cases h1 : () ∈ t₁ <;> by_cases h2 : () ∈ t₂ <;> simp [P, h1, h2]
    · have hi := Subsingleton.elim i 0; subst hi; simp [P, idx]
  have hstep1 : ∀ (k : ℕ) (r : ℝ), 1 ≤ k → 1 < r →
      incrementalPenaltyStep g (γ k) (δ k) (s k) a b (EuclideanSpace.single 0 r) 0 =
        EuclideanSpace.single 0 (r - s k * (r - 9)) := fun k r hk hr ↦ by
    have hδ1 : δ k ≤ 1 := by
      dsimp [δ]; rw [max_eq_left (Nat.one_le_cast.mpr hk)]
      exact div_le_one_of_le₀ (by have : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk; nlinarith)
        (by positivity)
    rw [incrementalPenaltyStep_apply, huberPenaltyGrad_apply,
      show ⟪a 0, EuclideanSpace.single (0 : Fin 1) r⟫_ℝ - b 0 = r by
        dsimp [a, b]; rw [EuclideanSpace.inner_single_left]; simp,
      show ‖a 0‖ = 1 by dsimp [a]; rw [hnorm_s]; norm_num,
      scalarHuberDeriv_of_gt (hδ1.trans_lt hr), div_one, one_smul]
    ext i; fin_cases i
    simp [g, a]; ring
  have hx_ge8 : ∀ k : ℕ, 1 ≤ k → 8 ≤ (x k ()) 0 ∧ (x k ()) 0 ≤ 10 := by
    have hx1 : x 1 () = EuclideanSpace.single 0 10 := by simp [x, x₁]
    have hx2 : x 2 () = EuclideanSpace.single 0 8 := by
      have hrec := randIncrementalIter_succ g γ δ s a b x₁ idx (k := 1) le_rfl ()
      dsimp only [x] at hx1 ⊢; rw [hrec, hx1, show idx 1 () = 0 from rfl,
        hstep1 1 10 le_rfl (by norm_num), show s 1 = 2 by simp [s]]; norm_num
    have hx3 : ∀ k : ℕ, 3 ≤ k → x k () = EuclideanSpace.single 0 9 := fun k hk ↦ by
      induction k, hk using Nat.le_induction with
      | base =>
        have hrec := randIncrementalIter_succ g γ δ s a b x₁ idx (k := 2) (by omega) ()
        dsimp only [x] at hx2 ⊢; rw [hrec, hx2, show idx 2 () = 0 from rfl,
          hstep1 2 8 (by omega) (by norm_num),
          show s 2 = 1 by dsimp [s]; rw [strongStepSeq_of_one_le 1 (by omega)]; norm_num]; norm_num
      | succ k hk ih =>
        have hrec := randIncrementalIter_succ g γ δ s a b x₁ idx (by omega : 1 ≤ k) ()
        dsimp only [x] at ih ⊢; rw [hrec, ih, show idx k () = 0 from rfl,
          hstep1 k 9 (by omega) (by norm_num)]; congr 1; ring
    intro k hk; rcases eq_or_lt_of_le hk with rfl | hk2
    · rw [hx1]; simp; norm_num
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk2) with rfl | hk3
      · rw [hx2]; simp; norm_num
      · rw [hx3 k (Nat.succ_le_of_lt hk3)]; simp; norm_num
  have hbdd : BoundedIterSubgrad g X x 10 P := by
    rw [boundedIterSubgrad_iff]
    refine ⟨by norm_num, fun k hk ↦ Filter.Eventually.of_forall fun u ↦ ?_⟩
    cases u; rcases hx_ge8 k hk with ⟨hge8, hle10⟩
    let p := euclideanProj X (x k ())
    have hp0 : p 0 ≤ 0 := by
      have h := (mem_feasibleSet_iff.mp
        (euclideanProj_mem hne (isClosed_feasibleSet a b) (convex_feasibleSet a b) (x k ()))) 0
      dsimp [a, b] at h; rw [EuclideanSpace.inner_single_left] at h; simpa [p] using h
    have hp_dist : ‖x k () - p‖ ≤ ‖x k ()‖ := by
      rw [norm_sub_euclideanProj_eq_infDist hne (isClosed_feasibleSet a b)
        (convex_feasibleSet a b) (x k ())]
      simpa using Metric.infDist_le_dist_of_mem h0_mem
    have hp_sq := pow_le_pow_left₀ (norm_nonneg _) hp_dist 2
    rw [hnorm_v, hnorm_v] at hp_sq; simp only [PiLp.sub_apply] at hp_sq
    have hp_zero : p 0 = 0 := by nlinarith
    refine ⟨by dsimp [g]; rw [hnorm_s, abs_le]; constructor <;> linarith,
      by dsimp [g]; rw [hnorm_s, show (euclideanProj X (x k ())) 0 = 0 from hp_zero]; norm_num⟩
  have hdist_ge8 : ∀ t : ℕ, 1 ≤ t →
      8 ≤ ∫ ω, Metric.infDist (invWeightedAvg s (fun k ↦ x k ω) t) X ∂P := fun t ht ↦ by
    rw [integral_dirac _ ()]
    have hs_pos : ∀ k, 1 ≤ k → 0 < s k := fun k _ ↦ strongStepSeq_pos zero_lt_one k
    have hSt_pos : 0 < invWeightSum s t := invWeightSum_pos hs_pos ht
    have hsum0 : ∀ S : Finset ℕ, (∑ k ∈ S, (s k)⁻¹ • x k ()) 0 =
        ∑ k ∈ S, (s k)⁻¹ * (x k ()) 0 := fun S ↦ by
      induction S using Finset.induction_on with
      | empty => simp
      | insert j r hjr ih => simp [Finset.sum_insert hjr, ih]
    have hw0 : 8 ≤ (invWeightedAvg s (fun k ↦ x k ()) t) 0 := by
      rw [invWeightedAvg_eq, PiLp.smul_apply, smul_eq_mul, hsum0, le_inv_mul_iff₀ hSt_pos,
        mul_comm, invWeightSum_apply, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk1 := (Finset.mem_Icc.mp hk).1
      nlinarith [(hx_ge8 k hk1).1, inv_pos.mpr (hs_pos k hk1)]
    refine (Metric.le_infDist hne).mpr fun y hy ↦ ?_
    have hy0 : y 0 ≤ 0 := by
      have h := (mem_feasibleSet_iff.mp hy) 0; dsimp [a, b] at h
      rw [EuclideanSpace.inner_single_left] at h; simpa using h
    rw [dist_eq_norm]
    have hsq : 8 ^ 2 ≤ ‖invWeightedAvg s (fun k ↦ x k ()) t - y‖ ^ 2 := by
      rw [hnorm_v, PiLp.sub_apply]; nlinarith
    exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2
  have hmin_a : minConstraintNorm a = 1 := by
    rw [minConstraintNorm_def]; simp [a, hnorm_s]
  refine ⟨hf_sc, by rw [hg_eq]; exact (continuous_id.sub continuous_const).measurable,
    fun z ↦ by rw [hsub_eq, hg_eq]; rfl, ha_nz, hne,
    fun z ↦ by
      have hX : X = constraintSet a b 0 := by
        ext y; simp [X, mem_feasibleSet_iff, mem_constraintSet_iff]
      simp [hX],
    hsamp, memLp_const _, hbdd,
    fun k hk ↦ ⟨zero_lt_one, by dsimp [δ]; positivity, strongStepSeq_of_one_le 1 hk⟩,
    hdist_ge8, fun β hβ_pos ⟨k₁, hk₁, hclaim⟩ ↦ ?_⟩
  let A : ℝ := invWeightSum s k₁ * Metric.infDist (invWeightedAvg s (fun k ↦ x k ()) k₁) X +
    (1 : ℝ) * β * (γ k₁)⁻¹ * (s (k₁ - 1))⁻¹ ^ 2 * (Metric.infDist (x k₁ ()) X) ^ 2
  have hA_nn : 0 ≤ A := by
    dsimp [A, γ]; have := (invWeightSum_pos (fun k _ ↦ strongStepSeq_pos zero_lt_one k) hk₁).le
    have := Metric.infDist_nonneg (x := invWeightedAvg s (fun k ↦ x k ()) k₁) (s := X); positivity
  let t : ℕ := max k₁ (Nat.ceil (A + β * 203) + 1)
  have htk₁ : k₁ ≤ t := le_max_left _ _; have ht1 : 1 ≤ t := hk₁.trans htk₁
  have ht_gt : A + β * 203 < (t : ℝ) := by
    have : (Nat.ceil (A + β * 203) : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast le_max_right k₁ _
    linarith [Nat.le_ceil (A + β * 203)]
  have hc_le : ∀ k ∈ Finset.Icc k₁ t, (γ k)⁻¹ * strongRateNoise a 10 γ δ s k ≤ 203 :=
    fun k hk ↦ by
      have hk1 : 1 ≤ k := hk₁.trans (Finset.mem_Icc.mp hk).1
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      rw [strongRateNoise_apply, hmin_a, show (s k)⁻¹ = (k : ℝ) / 2 by
        dsimp [s]; rw [strongStepSeq_of_one_le 1 hk1, one_mul, inv_div],
        show δ k = 1 / (k : ℝ) ^ 2 by dsimp [δ]; rw [max_eq_left (Nat.one_le_cast.mpr hk1)]]
      dsimp [γ]
      have h1 : 1 * (1 / (k : ℝ) ^ 2) * ((k : ℝ) / 2) / (2 * 1) = 1 / (4 * (k : ℝ)) := by
        field_simp [hk_pos.ne']; ring
      have h2 : 1 / (4 * (k : ℝ)) ≤ 1 := div_le_one_of_le₀
        (by have : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk1; linarith) (by positivity)
      linarith
  have hcard : ((Finset.Icc k₁ t).card : ℝ) ≤ t := by
    have hsub : (Finset.Icc k₁ t).card ≤ (Finset.Icc 1 t).card := Finset.card_le_card
      fun k hk ↦ Finset.mem_Icc.mpr ⟨hk₁.trans (Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2⟩
    simpa using (Nat.cast_le (α := ℝ)).mpr hsub
  have hsum_c : ∑ k ∈ Finset.Icc k₁ t, (γ k)⁻¹ * strongRateNoise a 10 γ δ s k ≤ 203 * (t : ℝ) :=
    (Finset.sum_le_sum hc_le).trans (by
      rw [Finset.sum_const, nsmul_eq_mul]; nlinarith)
  have hspec := hclaim t htk₁; simp only [P, integral_dirac] at hspec
  have h8 := hdist_ge8 t ht1; simp only [P, integral_dirac] at h8
  have hSt : invWeightSum s t = (1 / 4 : ℝ) * (t : ℝ) * ((t : ℝ) + 1) :=
    invWeightSum_strongStepSeq 1 t
  have hSt_pos : 0 < invWeightSum s t := by
    rw [hSt]; have : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr ht1; positivity
  have hcomb : 8 * invWeightSum s t ≤ A + β * 203 * (t : ℝ) :=
    (le_div_iff₀ hSt_pos).mp (h8.trans (hspec.trans ((show _ =
      (A + (1 : ℝ) * β * ∑ k ∈ Finset.Icc k₁ t, (γ k)⁻¹ * strongRateNoise a 10 γ δ s k) /
      invWeightSum s t from by dsimp [A]; ring).trans_le (div_le_div_of_nonneg_right
        (by linarith [mul_le_mul_of_nonneg_left hsum_c hβ_pos.le]) hSt_pos.le))))
  rw [hSt] at hcomb; have : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr ht1; nlinarith

/-- Concrete intended-domain multi-constraint stochastic optimization instance on
$\Omega = \mathbb{N} \to \mathrm{Fin}\,2$ equipped with the i.i.d. uniform product probability
measure `Measure.infinitePi (fun _ ↦ (2 : ℝ≥0∞)⁻¹ • Measure.count)` and prefix coordinate
filtration, $n = 2$, $m = 2$ linearly independent constraints defining
$X = (-\infty, 0] \times (-\infty, 0]$, and strongly convex quadratic objective
$f(x) = \frac{1}{2}\|x - (1, 1)\|^2$ whose unconstrained minimizer $(1, 1)$ lies outside $X$,
jointly inhabiting every assumption and exhibiting the $O((\ln t)^2 / t)$ convergence rate. -/
theorem exists_joint_stochastic_problem_instance :
    let unifFin2 : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
    let P : Measure (ℕ → Fin 2) := Measure.infinitePi (fun _ : ℕ ↦ unifFin2)
    let idx : ℕ → (ℕ → Fin 2) → Fin 2 := fun k ω ↦ ω k
    let a : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i 1
    let b : Fin 2 → ℝ := fun _ ↦ 0
    let xUnc : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x - xUnc‖ ^ 2
    let gMap : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ x - xUnc
    let x₁ : (ℕ → Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ xUnc
    let s : ℕ → ℝ := strongStepSeq 1
    let δ : ℕ → ℝ := fun k ↦ 1 / (k : ℝ) ^ (2 : ℝ)
    let γ : ℕ → ℝ := fun k ↦ (Real.log (k : ℝ)) ^ (1 : ℝ)
    IsProbabilityMeasure P ∧
      ∃ ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Fin 2)),
        (∀ k : ℕ, ℱ k = MeasurableSpace.comap
          (fun ω : ℕ → Fin 2 ↦ (Set.Iio k).domRestrict ω) inferInstance) ∧
        LinearIndependent ℝ a ∧ (∀ i : Fin 2, a i ≠ 0) ∧ xUnc ∉ feasibleSet a b ∧
        (0 : EuclideanSpace ℝ (Fin 2)) ∈ optimalSet f (feasibleSet a b) ∧
        IsUniformConstraintSampling ℱ x₁ idx P ∧ MemLp x₁ 2 P ∧ StrongConvexOn Set.univ 1 f ∧
        ConvexBoundedSublevels f ∧ LinearSubgradGrowth f 1 2 ∧ Measurable gMap ∧
        (∀ z, gMap z ∈ subdiff f z) ∧
        (fun t : ℕ ↦ |∫ ω, f (invWeightedAvg s
            (fun k ↦ randIncrementalIter gMap γ δ s a b x₁ idx k ω) t) ∂P -
            optimalValue f (feasibleSet a b)|) =O[atTop]
          (fun t : ℕ ↦ (Real.log (t : ℝ)) ^ (2 : ℝ) / (t : ℝ)) := by
  intro unifFin2 P idx a b xUnc f gMap x₁ s δ γ
  have hunif_prob : IsProbabilityMeasure unifFin2 := by
    rw [isProbabilityMeasure_iff]
    simp only [unifFin2, smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hP_prob : IsProbabilityMeasure P := inferInstance
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Fin 2)) :=
    { seq k := MeasurableSpace.comap (fun ω : ℕ → Fin 2 ↦ (Set.Iio k).domRestrict ω) inferInstance
      mono' := fun {i j} hij ↦ by
        dsimp only
        have hcomp : (fun ω : ℕ → Fin 2 ↦ (Set.Iio i).domRestrict ω) =
            (fun (u : Set.Iio j → Fin 2) (v : Set.Iio i) ↦ u ⟨v.1, Set.Iio_subset_Iio hij v.2⟩) ∘
              (fun ω : ℕ → Fin 2 ↦ (Set.Iio j).domRestrict ω) := rfl
        rw [hcomp, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono
          (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).comap_le
      le' := fun k ↦ (Set.measurable_restrict (Set.Iio k)).comap_le }
  have hlin_ind : LinearIndependent ℝ a := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hi : (∑ j : Fin 2, c j • a j) i = 0 := by rw [hc]; simp
    fin_cases i <;>
      simpa [Fin.sum_univ_two, a, EuclideanSpace.single, PiLp.single_apply] using hi
  have ha_nz : ∀ i : Fin 2, a i ≠ 0 := hlin_ind.ne_zero
  have hxUnc_not : xUnc ∉ feasibleSet a b := by
    rw [mem_feasibleSet_iff]; push Not; refine ⟨0, ?_⟩
    dsimp [a, b, xUnc]; rw [EuclideanSpace.inner_single_left]; simp
  have h0_feas : (0 : EuclideanSpace ℝ (Fin 2)) ∈ feasibleSet a b := by
    rw [mem_feasibleSet_iff]; intro i; simp [a, b]
  have h0_opt : (0 : EuclideanSpace ℝ (Fin 2)) ∈ optimalSet f (feasibleSet a b) := by
    rw [mem_optimalSet_iff]; refine ⟨h0_feas, fun y hy ↦ ?_⟩
    have hy0 : y 0 ≤ 0 := by
      have h := (mem_feasibleSet_iff.mp hy) 0; dsimp [a, b] at h
      rw [EuclideanSpace.inner_single_left] at h; simpa using h
    have hy1 : y 1 ≤ 0 := by
      have h := (mem_feasibleSet_iff.mp hy) 1; dsimp [a, b] at h
      rw [EuclideanSpace.inner_single_left] at h; simpa using h
    dsimp [f, xUnc]; rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp [Fin.sum_univ_two]; nlinarith
  have hsamp : IsUniformConstraintSampling ℱ x₁ idx P := by
    rw [isUniformConstraintSampling_iff]
    refine ⟨stronglyMeasurable_const, fun k _ ↦ ?_, fun k _ ↦ ?_, fun k _ i ↦ ?_⟩
    · have hfn : idx k = (fun u : Set.Iio (k + 1) → Fin 2 ↦ u ⟨k, Nat.lt_succ_self k⟩) ∘
          (fun ω : ℕ → Fin 2 ↦ (Set.Iio (k + 1)).domRestrict ω) := rfl
      rw [hfn]; exact (measurable_pi_apply _).comp (Measurable.of_comap_le le_rfl)
    · have hind := (TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ : ℕ ↦ unifFin2)
        (Set.disjoint_singleton_right.mpr (by simp : k ∉ Set.Iio k))).comp measurable_id
          (measurable_pi_apply ⟨k, rfl⟩)
      exact (IndepFun_iff_Indep _ _ P).mp hind
    · rw [← Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton i),
        Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ unifFin2) k]; simp [unifFin2]
  obtain ⟨hf_sc, hsub_eq⟩ := strongConvexOn_one_half_norm_sub_sq xUnc
  have hg_sub : ∀ z, gMap z ∈ subdiff f z := fun z ↦ by dsimp [f, gMap]; rw [hsub_eq]; rfl
  have hg_meas : Measurable gMap := (continuous_id.sub continuous_const).measurable
  have hgrowth : LinearSubgradGrowth f 1 2 := by
    rw [linearSubgradGrowth_iff]; refine ⟨zero_lt_one, zero_lt_two, fun z gz hgz ↦ ?_⟩
    dsimp [f] at hgz; rw [hsub_eq z, Set.mem_singleton_iff] at hgz; subst hgz
    have hxUnc_le : ‖xUnc‖ ≤ 2 := (abs_le_of_sq_le_sq'
      (by dsimp [xUnc]; rw [PiLp.norm_sq_eq_of_L2]; simp [Fin.sum_univ_two]; norm_num)
      (by norm_num)).2
    linarith [norm_sub_le z xUnc]
  have hrate := prop_converg_rate_strong (P := P) zero_lt_one hf_sc hgrowth hg_meas hg_sub ha_nz
    ⟨0, h0_feas⟩ hsamp (memLp_const xUnc) (d := 2) (g := 1) one_lt_two zero_lt_one
    (fun k hk ↦ strongStepSeq_of_one_le 1 hk) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  refine ⟨hP_prob, ℱ, fun _ ↦ rfl, hlin_ind, ha_nz, hxUnc_not, h0_opt, hsamp, memLp_const xUnc,
    hf_sc, convexBoundedSublevels_of_strongConvexOn hf_sc zero_lt_one, hgrowth, hg_meas, hg_sub,
    hrate.congr_right fun _ ↦ by rw [mul_one]⟩

end Papers.arxiv_2311_00874
