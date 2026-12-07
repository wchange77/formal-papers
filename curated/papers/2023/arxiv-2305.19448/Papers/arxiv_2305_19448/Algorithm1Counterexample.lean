module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zawadi Mdoe, Dinesh Krishnamoorthy,
   Johannes Jäschke, "Stability Properties of the Adaptive Horizon Multi-Stage MPC",
   arXiv:2305.19448, https://arxiv.org/abs/2305.19448, DOI:
   https://doi.org/10.1016/j.jprocont.2023.103002. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2305_19448.ISpSStability
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
/-!
# Counterexamples to Algorithm 1 Step 1 and Literal Theorem 4
Machine-checked counterexamples for Section 4.5 and Section 5.2 of Zawadi Mdoe, Dinesh
Krishnamoorthy, and Johannes Jäschke, *Stability Properties of the Adaptive Horizon Multi-Stage
MPC* (`arXiv:2305.19448v1`, `manuscript.tex`, lines 637, 656, 662,
790–798):
1. `algorithm1_step1_nmin_gt_nr_contradiction`: Step 1's printed condition $N_{\min} > N_R$
   contradicts $N_R = N_k \ge N_{\min}$ in Theorem 4 and Definition 6.
2. `exists_algorithm1_taylor_infeasible_counterexample`: on a $C^2$ 1D nonlinear plant satisfying
   Assumptions 4–6 and fully branched tree ($N_R = N_k = 4$), Algorithm 1's first-order KKT
   sensitivity predictor (`algorithm1HorizonUpdate` wired to exact `fderiv ℝ wStar`) predicts early
   entry into $\mathbb{X}_f$ and reduces $N_k = 4 \mapsto N_{k+1} = 2$, yet $2 \notin
   \mathrm{feasibleHorizons}$ at $x_{k+1} = 9/4$.
-/
public section
open Filter Metric Set Dynamics Optimization ODE Matrix
open scoped Topology BigOperators Matrix InnerProductSpace
namespace Papers.arxiv_2305_19448
local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)
section Alg1Counterexamples
private noncomputable def vec1 (a : ℝ) : Euc 1 := (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![a]
@[simp] private lemma vec1_zero (a : ℝ) : vec1 a 0 = a := by rfl
private lemma norm_euc1 (x : Euc 1) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
private lemma norm_vec1 (a : ℝ) : ‖vec1 a‖ = |a| := by simp [norm_euc1]
private noncomputable abbrev proj1 : StrongDual ℝ (Euc 1) := EuclideanSpace.proj (𝕜 := ℝ) 0
@[simp] private lemma proj1_apply (x : Euc 1) : proj1 x = x 0 := rfl
private noncomputable abbrev proj8 (k : Fin 8) : StrongDual ℝ (Euc 8) :=
  EuclideanSpace.proj (𝕜 := ℝ) k
@[simp] private lemma proj8_apply (k : Fin 8) (w : Euc 8) : proj8 k w = w k := rfl
private noncomputable def eUnit8 (k : Fin 8) : Euc 8 :=
  (WithLp.equiv 2 (Fin 8 → ℝ)).symm fun j ↦ if j = k then 1 else 0
@[simp] private lemma eUnit8_apply (k j : Fin 8) : eUnit8 k j = if j = k then 1 else 0 := by rfl
private lemma hasDerivAt_zero_hinge {c₃ c₄ : ℝ} :
    HasDerivAt (fun t : ℝ ↦ if t ≤ 0 then 0 else c₃ * t ^ 3 + c₄ * t ^ 4) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  refine ⟨min 1 (ε / (|c₃| + |c₄| + 1)), lt_min zero_lt_one (by positivity), fun t _ ht ↦ ?_⟩
  simp only [dist_zero_right, Real.norm_eq_abs, smul_eq_mul, zero_add, sub_zero, le_refl,
    ↓reduceIte] at ht ⊢
  have ht1 : |t| ≤ 1 := (ht.trans_le (min_le_left _ _)).le
  by_cases hle : t ≤ 0
  · simp only [hle, ↓reduceIte, mul_zero, abs_zero]; exact hε
  · simp only [hle, ↓reduceIte]; have htp : 0 < t := lt_of_not_ge hle
    have hmul : t⁻¹ * (c₃ * t ^ 3 + c₄ * t ^ 4) = (c₃ * t + c₄ * t ^ 2) * t := by
      field_simp [htp.ne']
    rw [hmul, abs_mul]
    have hb : |c₃ * t + c₄ * t ^ 2| ≤ |c₃| + |c₄| + 1 := (abs_add_le _ _).trans (by
      rw [abs_of_pos htp] at ht1
      rw [abs_mul, abs_mul, abs_pow, abs_of_pos htp]
      calc |c₃| * t + |c₄| * t ^ 2
          ≤ |c₃| * 1 + |c₄| * 1 := add_le_add (mul_le_mul_of_nonneg_left ht1 (abs_nonneg c₃))
            (mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg c₄))
        _ ≤ |c₃| + |c₄| + 1 := by linarith)
    calc |c₃ * t + c₄ * t ^ 2| * |t|
        ≤ (|c₃| + |c₄| + 1) * |t| := mul_le_mul_of_nonneg_right hb (abs_nonneg t)
      _ < (|c₃| + |c₄| + 1) * (ε / (|c₃| + |c₄| + 1)) :=
          mul_lt_mul_of_pos_left (lt_of_lt_of_le ht (min_le_right _ _)) (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)
private lemma hasDerivAt_zero_hinge' {c₃ c₄ : ℝ} :
    HasDerivAt (fun t : ℝ ↦ if t ≤ 0 then 0 else 3 * c₃ * t ^ 2 + 4 * c₄ * t ^ 3) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  refine ⟨min 1 (ε / (3 * |c₃| + 4 * |c₄| + 1)),
    lt_min zero_lt_one (by positivity), fun t _ ht ↦ ?_⟩
  simp only [dist_zero_right, Real.norm_eq_abs, smul_eq_mul, zero_add, sub_zero, le_refl,
    ↓reduceIte] at ht ⊢
  have ht1 : |t| ≤ 1 := (ht.trans_le (min_le_left _ _)).le
  by_cases hle : t ≤ 0
  · simp only [hle, ↓reduceIte, mul_zero, abs_zero]; exact hε
  · simp only [hle, ↓reduceIte]; have htp : 0 < t := lt_of_not_ge hle
    have hmul : t⁻¹ * (3 * c₃ * t ^ 2 + 4 * c₄ * t ^ 3) = (3 * c₃ + 4 * c₄ * t) * t := by
      field_simp [htp.ne']
    rw [hmul, abs_mul]
    have hb : |3 * c₃ + 4 * c₄ * t| ≤ 3 * |c₃| + 4 * |c₄| + 1 := (abs_add_le _ _).trans (by
      rw [abs_of_pos htp] at ht1
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos htp, show |(3 : ℝ)| = 3 by norm_num,
        show |(4 : ℝ)| = 4 by norm_num]
      calc 3 * |c₃| + 4 * |c₄| * t
          ≤ 3 * |c₃| + 4 * |c₄| * 1 :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left ht1 (by positivity))
        _ ≤ 3 * |c₃| + 4 * |c₄| + 1 := by linarith)
    calc |3 * c₃ + 4 * c₄ * t| * |t|
        ≤ (3 * |c₃| + 4 * |c₄| + 1) * |t| := mul_le_mul_of_nonneg_right hb (abs_nonneg t)
      _ < (3 * |c₃| + 4 * |c₄| + 1) * (ε / (3 * |c₃| + 4 * |c₄| + 1)) :=
          mul_lt_mul_of_pos_left (lt_of_lt_of_le ht (min_le_right _ _)) (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)
private lemma contDiff_two_hinge (c₃ c₄ : ℝ) :
    ContDiff ℝ 2 (fun t : ℝ ↦ if t ≤ 0 then 0 else c₃ * t ^ 3 + c₄ * t ^ 4) := by
  let g : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else c₃ * t ^ 3 + c₄ * t ^ 4
  let g₁ : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else 3 * c₃ * t ^ 2 + 4 * c₄ * t ^ 3
  let g₂ : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else 6 * c₃ * t + 12 * c₄ * t ^ 2
  have hg : ∀ t, HasDerivAt g (g₁ t) t := fun t ↦ by
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · rw [show g₁ t = 0 from ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        (Eventually.mono (Iio_mem_nhds hlt) fun s hs ↦
          ite_eq_left_iff.mpr fun h ↦ absurd hs.le h)
    · simp only [g₁, le_rfl, ↓reduceIte]; exact hasDerivAt_zero_hinge
    · rw [show g₁ t = 3 * c₃ * t ^ 2 + 4 * c₄ * t ^ 3 from
        ite_eq_right_iff.mpr fun h ↦ absurd h hgt.not_ge]
      have hd : HasDerivAt (fun s : ℝ ↦ c₃ * s ^ 3 + c₄ * s ^ 4)
          (3 * c₃ * t ^ 2 + 4 * c₄ * t ^ 3) t := by
        convert (((hasDerivAt_pow 3 t).const_mul c₃).add ((hasDerivAt_pow 4 t).const_mul c₄))
          using 1; ring
      exact hd.congr_of_eventuallyEq
        (Eventually.mono (Ioi_mem_nhds hgt) fun s hs ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hs))
  have hg₁ : ∀ t, HasDerivAt g₁ (g₂ t) t := fun t ↦ by
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · rw [show g₂ t = 0 from ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        (Eventually.mono (Iio_mem_nhds hlt) fun s hs ↦
          ite_eq_left_iff.mpr fun h ↦ absurd hs.le h)
    · simp only [g₂, le_rfl, ↓reduceIte]; exact hasDerivAt_zero_hinge'
    · rw [show g₂ t = 6 * c₃ * t + 12 * c₄ * t ^ 2 from
        ite_eq_right_iff.mpr fun h ↦ absurd h hgt.not_ge]
      have hd : HasDerivAt (fun s : ℝ ↦ 3 * c₃ * s ^ 2 + 4 * c₄ * s ^ 3)
          (6 * c₃ * t + 12 * c₄ * t ^ 2) t := by
        convert (((hasDerivAt_pow 2 t).const_mul (3 * c₃)).add
          ((hasDerivAt_pow 3 t).const_mul (4 * c₄))) using 1; ring
      exact hd.congr_of_eventuallyEq
        (Eventually.mono (Ioi_mem_nhds hgt) fun s hs ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hs))
  have hg₂_cont : Continuous g₂ := Continuous.if_le continuous_const
    ((continuous_const.mul continuous_id).add (continuous_const.mul (continuous_id.pow 2)))
    continuous_id continuous_const fun t ht ↦ by simp [ht]
  have hcd1 : ContDiff ℝ (1 : ℕ∞) g₁ := contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hg₁ t).differentiableAt,
      by simpa only [show deriv g₁ = g₂ from funext fun t ↦ (hg₁ t).deriv] using hg₂_cont⟩
  have hdg : deriv (fun t : ℝ ↦ if t ≤ 0 then 0 else c₃ * t ^ 3 + c₄ * t ^ 4) = g₁ :=
    funext fun t ↦ (hg t).deriv
  exact (contDiff_succ_iff_deriv (n := (1 : ℕ∞))).mpr ⟨fun t ↦ (hg t).differentiableAt,
    fun h ↦ by simp at h, by simpa only [hdg] using hcd1⟩
private lemma fderiv_coord_comp_euc1 {f : ℝ → ℝ} {f' x : ℝ} (hd : HasDerivAt f f' x) :
    HasFDerivAt (fun p : Euc 1 ↦ f (p 0)) (f' • proj1) (vec1 x) :=
  (hd.hasFDerivAt.comp (vec1 x) proj1.hasFDerivAt).congr_fderiv (by ext v; simp [mul_comm])
private lemma fderiv_euc8_apply (L : Euc 8 →L[ℝ] ℝ) (v : Euc 8) :
    L v = ∑ k : Fin 8, L (eUnit8 k) * v k := by
  have hv : v = ∑ k : Fin 8, v k • eUnit8 k := by
    ext j; rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro b _ hne; simp [hne.symm]
    · simp
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
private lemma fin18_sum_eq_add56 {M : Type*} [AddCommMonoid M] (F : Fin 18 → M)
    (hF : ∀ j : Fin 18, j ≠ 5 → j ≠ 6 → F j = 0) : ∑ j : Fin 18, F j = F 5 + F 6 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (5 : Fin 18)),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ (6 : Fin 18)⟩),
    ← add_assoc, Finset.sum_eq_zero, add_zero]
  intro j hj; rw [Finset.mem_erase, Finset.mem_erase] at hj; exact hF j hj.2.1 hj.1
/-- Algorithm 1 Step 1 contradiction (`manuscript.tex:637, 656` vs `688, 792`): when
$N_{\min} > N_R$ and $N_R = N_k$, $N_k$ cannot lie in `admissibleHorizons Nmin Nmax`. -/
theorem algorithm1_step1_nmin_gt_nr_contradiction {Nmin Nmax N_R N_k : ℕ}
    (hstep1 : N_R < Nmin) (hfull : N_R = N_k) (hadm : N_k ∈ admissibleHorizons Nmin Nmax) :
    False := by
  have hle := ((mem_admissibleHorizons_iff Nmin Nmax N_k).mp hadm).1; omega
private noncomputable def alg1A_coef : ℝ := 10323 / 2048
private noncomputable def alg1B_coef : ℝ := 4329 / 512
private noncomputable def alg1C3 : ℝ := 500 * alg1A_coef - 25 * alg1B_coef
private noncomputable def alg1C4 : ℝ := 125 * alg1B_coef - 1875 * alg1A_coef
private noncomputable def alg1A (t : ℝ) : ℝ :=
  if t - 14 / 5 ≤ 0 then 0 else alg1C3 * (t - 14 / 5) ^ 3 + alg1C4 * (t - 14 / 5) ^ 4

private lemma alg1A_contDiff : ContDiff ℝ 2 alg1A :=
  (contDiff_two_hinge alg1C3 alg1C4).comp (contDiff_id.sub contDiff_const)

private lemma alg1A_eq_zero {t : ℝ} (ht : t ≤ 14 / 5) : alg1A t = 0 :=
  ite_eq_left_iff.mpr fun h ↦ absurd (by linarith) h

private lemma alg1A_at_three : alg1A 3 = alg1A_coef := by
  dsimp only [alg1A]
  rw [ite_eq_right_iff.mpr (by norm_num)]; norm_num [alg1C3, alg1C4, alg1A_coef, alg1B_coef]

private lemma alg1A_hasDerivAt_three : HasDerivAt alg1A alg1B_coef 3 := by
  have hgt : (14 / 5 : ℝ) < 3 := by norm_num
  have hd : HasDerivAt (fun t : ℝ ↦ alg1C3 * (t - 14 / 5) ^ 3 + alg1C4 * (t - 14 / 5) ^ 4)
      alg1B_coef 3 := by
    refine (((((hasDerivAt_id 3).sub_const (14 / 5 : ℝ)).pow 3).const_mul alg1C3).add
      ((((hasDerivAt_id 3).sub_const (14 / 5 : ℝ)).pow 4).const_mul alg1C4)).congr_deriv ?_
    simp only [id_eq]; norm_num [alg1C3, alg1C4, alg1A_coef, alg1B_coef]
  exact hd.congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds hgt) fun t ht ↦
    ite_eq_right_iff.mpr fun h ↦ by linarith)

private lemma alg1A_linear_bound :
    ∃ Ca : ℝ, 0 ≤ Ca ∧ ∀ t, |t| ≤ 4 → |alg1A t| ≤ Ca * |t| := by
  let Ca : ℝ := |alg1C3| * (6 / 5) ^ 2 + |alg1C4| * (6 / 5) ^ 3
  refine ⟨Ca, by positivity, fun t ht ↦ ?_⟩
  rcases le_or_gt t (14 / 5) with hle | hgt
  · rw [alg1A_eq_zero hle, abs_zero]; positivity
  · have ht4 : t ≤ 4 := (abs_le.mp ht).2
    have hsub_nn : 0 ≤ t - 14 / 5 := by linarith
    have hsub_lt : t - 14 / 5 ≤ t := by linarith
    have hsub_6 : t - 14 / 5 ≤ 6 / 5 := by linarith
    have heq : alg1A t =
        (alg1C3 * (t - 14 / 5) ^ 2 + alg1C4 * (t - 14 / 5) ^ 3) * (t - 14 / 5) := by
      dsimp only [alg1A]; rw [ite_eq_right_iff.mpr fun h ↦ by linarith]; ring
    have hb : |alg1C3 * (t - 14 / 5) ^ 2 + alg1C4 * (t - 14 / 5) ^ 3| ≤ Ca := by
      refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, abs_pow, abs_pow,
        abs_of_nonneg hsub_nn]
      exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsub_nn hsub_6 2)
        (abs_nonneg alg1C3)) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsub_nn hsub_6 3)
        (abs_nonneg alg1C4))
    rw [heq, abs_mul, abs_of_nonneg hsub_nn]
    exact mul_le_mul hb (hsub_lt.trans (le_abs_self t)) hsub_nn (by positivity)

private noncomputable def alg1Plant : UncertainPlant 1 1 1 :=
  { dynamics := fun x u _ ↦ (3 / 4 : ℝ) • x + u
    stateSet := closedBall 0 4, inputSet := closedBall 0 (1 / 2),
    disturbanceSet := closedBall 0 1 }

private noncomputable def alg1StageCost (x u _ : Euc 1) : ℝ :=
  (1 / 4 : ℝ) * x 0 ^ 2 + (1 / 2 : ℝ) * (u 0 + (3 / 4 : ℝ) * x 0 - alg1A (x 0)) ^ 2

private lemma alg1StageCost_le_14_5 {x u : ℝ} (hx : x ≤ 14 / 5) :
    alg1StageCost (vec1 x) (vec1 u) 0 =
      (1 / 4 : ℝ) * x ^ 2 + (1 / 2 : ℝ) * (u + (3 / 4 : ℝ) * x) ^ 2 := by
  dsimp only [alg1StageCost]; simp [alg1A_eq_zero hx]

private noncomputable def alg1TermCost (x _ : Euc 1) : ℝ := 50 * x 0 ^ 2

private noncomputable def alg1Xf : Set (Euc 1) := closedBall 0 (1 / 8)

private noncomputable def alg1Tree : ScenarioTree (Fin 1) (Fin 1) 1 :=
  { weight := fun _ ↦ 1, disturbanceParam := fun _ ↦ 0, scenarioDisturbance := fun _ _ ↦ 0,
    leafRealization := fun _ ↦ 0, robustHorizon := 4 }

private noncomputable def alg1P : MultiStageMPCProblem (Fin 1) (Fin 1) 1 1 1 :=
  MultiStageMPCProblem.ofPlant alg1Plant alg1StageCost alg1TermCost (fun _ ↦ alg1Xf) alg1Tree 4

private noncomputable def alg1J (wp : Euc 8 × Euc 1) : ℝ :=
  alg1StageCost wp.2 (vec1 (wp.1 0)) 0 + alg1StageCost (vec1 (wp.1 4)) (vec1 (wp.1 1)) 0 +
    alg1StageCost (vec1 (wp.1 5)) (vec1 (wp.1 2)) 0 +
    alg1StageCost (vec1 (wp.1 6)) (vec1 (wp.1 3)) 0 + alg1TermCost (vec1 (wp.1 7)) 0

private noncomputable def alg1H : Fin 4 → Euc 8 × Euc 1 → ℝ :=
  ![fun wp ↦ wp.1 4 - ((3 / 4) * wp.2 0 + wp.1 0),
    fun wp ↦ wp.1 5 - ((3 / 4) * wp.1 4 + wp.1 1),
    fun wp ↦ wp.1 6 - ((3 / 4) * wp.1 5 + wp.1 2),
    fun wp ↦ wp.1 7 - ((3 / 4) * wp.1 6 + wp.1 3)]

private noncomputable def alg1G (j : Fin 18) (wp : Euc 8 × Euc 1) : ℝ :=
  if hj4 : j.1 < 4 then wp.1 ⟨j.1, by omega⟩ - 1 / 2
  else if hj8 : j.1 < 8 then -1 / 2 - wp.1 ⟨j.1 - 4, by omega⟩
  else if hj12 : j.1 < 12 then wp.1 ⟨j.1 - 4, by omega⟩ - 4
  else if hj16 : j.1 < 16 then -4 - wp.1 ⟨j.1 - 8, by omega⟩
  else if j.1 = 16 then wp.1 7 - 1 / 8 else -1 / 8 - wp.1 7

private lemma alg1G_contDiff (j : Fin 18) : ContDiff ℝ 2 (alg1G j) := by
  have pw : ∀ k : Fin 8, ContDiff ℝ 2 (fun wp : Euc 8 × Euc 1 ↦ wp.1 k) := fun k ↦
    (proj8 k).contDiff.comp contDiff_fst
  change ContDiff ℝ 2 (fun wp : Euc 8 × Euc 1 ↦
    if hj4 : j.1 < 4 then wp.1 ⟨j.1, by omega⟩ - 1 / 2
    else if hj8 : j.1 < 8 then -1 / 2 - wp.1 ⟨j.1 - 4, by omega⟩
    else if hj12 : j.1 < 12 then wp.1 ⟨j.1 - 4, by omega⟩ - 4
    else if hj16 : j.1 < 16 then -4 - wp.1 ⟨j.1 - 8, by omega⟩
    else if j.1 = 16 then wp.1 7 - 1 / 8 else -1 / 8 - wp.1 7)
  split_ifs
  · exact (pw _).sub contDiff_const
  · exact contDiff_const.sub (pw _)
  · exact (pw _).sub contDiff_const
  · exact contDiff_const.sub (pw _)
  · exact (pw 7).sub contDiff_const
  · exact contDiff_const.sub (pw 7)

private noncomputable def alg1Z1 (p : Euc 1) : ℝ := (512 / 1443 : ℝ) * (alg1A (p 0) + 333 / 256)
private noncomputable def alg1Z2 (p : Euc 1) : ℝ := (3 / 4 : ℝ) * alg1Z1 p - 1 / 2
private noncomputable def alg1Z3 (p : Euc 1) : ℝ := (9 / 16 : ℝ) * alg1Z1 p - 7 / 8
private noncomputable def alg1U0 (p : Euc 1) : ℝ := alg1Z1 p - (3 / 4 : ℝ) * p 0
private noncomputable def alg1U3 (p : Euc 1) : ℝ := -(3 / 4 : ℝ) * alg1Z3 p

private noncomputable def alg1WStar (p : Euc 1) : Euc 8 := (WithLp.equiv 2 (Fin 8 → ℝ)).symm
  ![alg1U0 p, -1 / 2, -1 / 2, alg1U3 p, alg1Z1 p, alg1Z2 p, alg1Z3 p, 0]

private noncomputable def alg1LamStar (p : Euc 1) : Fin 4 → ℝ :=
  ![-((1 / 2) * alg1Z1 p + (9 / 8) * alg1Z2 p + (27 / 32) * alg1Z3 p),
    -((1 / 2) * alg1Z2 p + (9 / 8) * alg1Z3 p), -((1 / 2) * alg1Z3 p), 0]

private noncomputable def alg1MuStar (p : Euc 1) (j : Fin 18) : ℝ :=
  if j.1 = 5 then (3 / 2) * alg1Z2 p + (9 / 8) * alg1Z3 p
  else if j.1 = 6 then (3 / 2) * alg1Z3 p else 0

private noncomputable def alg1U : Set (Euc 1) :=
  {p | |p 0 - 3| < 1 / 100 ∧ |alg1A (p 0) - alg1A_coef| < 1 / 100}

private lemma alg1WStar_comp (p : Euc 1) (k : Fin 8) : alg1WStar p k = match k with
    | 0 => alg1U0 p | 1 => -1 / 2 | 2 => -1 / 2 | 3 => alg1U3 p
    | 4 => alg1Z1 p | 5 => alg1Z2 p | 6 => alg1Z3 p | 7 => 0 := by
  fin_cases k <;> rfl

private lemma alg1U_bds {p : Euc 1} (hp : p ∈ alg1U) : 14 / 5 < p 0 ∧ p 0 < 4 ∧
    |alg1Z1 p - 9 / 4| < 1 / 200 ∧ 2 < alg1Z1 p ∧ alg1Z1 p < 14 / 5 ∧
    1 < alg1Z2 p ∧ alg1Z2 p < 14 / 5 ∧ 3 / 10 < alg1Z3 p ∧ alg1Z3 p < 14 / 5 ∧
    |alg1U0 p| < 1 / 2 ∧ |alg1U3 p| < 1 / 2 := by
  have hp3 : |p 0 - 3| < 1 / 100 := hp.1
  have ha3 : |alg1A (p 0) - alg1A_coef| < 1 / 100 := hp.2
  have hz1d : |alg1Z1 p - 9 / 4| < 1 / 200 := by
    rw [show alg1Z1 p - 9 / 4 = (512 / 1443 : ℝ) * (alg1A (p 0) - alg1A_coef) by
      dsimp only [alg1Z1]; rw [alg1A_coef]; ring, abs_mul,
      show |(512 / 1443 : ℝ)| = 512 / 1443 by norm_num]
    nlinarith
  have hz1 : 2 < alg1Z1 p ∧ alg1Z1 p < 14 / 5 :=
    ⟨by linarith [abs_lt.mp hz1d], by linarith [abs_lt.mp hz1d]⟩
  have hz2 : 1 < alg1Z2 p ∧ alg1Z2 p < 14 / 5 := by
    dsimp only [alg1Z2]; constructor <;> linarith [abs_lt.mp hz1d]
  have hz3 : 3 / 10 < alg1Z3 p ∧ alg1Z3 p < 14 / 5 := by
    dsimp only [alg1Z3]; constructor <;> linarith [abs_lt.mp hz1d]
  have hu0 : |alg1U0 p| < 1 / 2 := by
    rw [abs_lt]; dsimp only [alg1U0]; constructor <;> linarith [abs_lt.mp hp3, abs_lt.mp hz1d]
  have hu3 : |alg1U3 p| < 1 / 2 := by
    rw [abs_lt]; dsimp only [alg1U3, alg1Z3]; constructor <;> linarith [abs_lt.mp hz1d]
  exact ⟨by linarith [abs_lt.mp hp3], by linarith [abs_lt.mp hp3], hz1d, hz1.1, hz1.2,
    hz2.1, hz2.2, hz3.1, hz3.2, hu0, hu3⟩

private lemma alg1_kkt_on_U {p : Euc 1} (hp : p ∈ alg1U) :
    IsLeConKKTPoint alg1J alg1H alg1G (alg1WStar p) (alg1LamStar p) (alg1MuStar p) p ∧
    HasLeConLICQ alg1H alg1G (alg1WStar p) p ∧
    HasLeConStrictComplementarity alg1G (alg1WStar p) (alg1MuStar p) p ∧
    HasLeConSSOSC alg1J alg1H alg1G (alg1WStar p) (alg1LamStar p) (alg1MuStar p) p := by
  obtain ⟨_, _, _, hz1_2, hz1_14, hz2_1, hz2_14, hz3_03, hz3_14, hu0, hu3⟩ := alg1U_bds hp
  have hw4 : alg1WStar p 4 = alg1Z1 p := alg1WStar_comp p 4
  have hw5 : alg1WStar p 5 = alg1Z2 p := alg1WStar_comp p 5
  have hw6 : alg1WStar p 6 = alg1Z3 p := alg1WStar_comp p 6
  have hw7 : alg1WStar p 7 = 0 := alg1WStar_comp p 7
  have hw0 : alg1WStar p 0 = alg1U0 p := alg1WStar_comp p 0
  have hw1 : alg1WStar p 1 = -1 / 2 := alg1WStar_comp p 1
  have hw2 : alg1WStar p 2 = -1 / 2 := alg1WStar_comp p 2
  have hw3 : alg1WStar p 3 = alg1U3 p := alg1WStar_comp p 3
  have hzero_a : ∀ z, z < 14 / 5 → HasDerivAt alg1A 0 z := fun z hz ↦
    (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.mono (Iio_mem_nhds hz) fun t ht ↦ alg1A_eq_zero ht.le)
  have hsub_grad : ∀ {fx fu : Euc 8 → ℝ} {dfx dfu : StrongDual ℝ (Euc 8)} {w : Euc 8},
      HasFDerivAt fx dfx w → HasFDerivAt fu dfu w → fx w < 14 / 5 →
      HasFDerivAt (fun y : Euc 8 ↦ alg1StageCost (vec1 (fx y)) (vec1 (fu y)) 0)
        (((1 / 2 : ℝ) * fx w + (3 / 4 : ℝ) * (fu w + (3 / 4 : ℝ) * fx w)) • dfx +
          (fu w + (3 / 4 : ℝ) * fx w) • dfu) w := by
    intro fx fu dfx dfu w hfx hfu hlt
    have hd_a : HasFDerivAt (fun y ↦ alg1A (fx y)) 0 w :=
      ((hzero_a (fx w) hlt).hasFDerivAt.comp w hfx).congr_fderiv (by ext v; simp)
    have h1 := ((hfx.pow 2).const_mul (1 / 4 : ℝ))
    have h2 := (((hfu.add (hfx.const_mul (3 / 4 : ℝ))).sub hd_a).pow 2).const_mul (1 / 2 : ℝ)
    have heq : (fun y : Euc 8 ↦ alg1StageCost (vec1 (fx y)) (vec1 (fu y)) 0) =
        fun y ↦ (1 / 4 : ℝ) * fx y ^ 2 + (1 / 2 : ℝ) * (fu y + 3 / 4 * fx y - alg1A (fx y)) ^ 2 :=
      funext fun y ↦ by simp [alg1StageCost]
    rw [heq]; refine (h1.add h2).congr_fderiv ?_
    ext v; simp [alg1A_eq_zero hlt.le]; ring
  have hd_s0 : HasFDerivAt (fun w : Euc 8 ↦ alg1StageCost p (vec1 (w 0)) 0)
      ((alg1Z1 p - alg1A (p 0)) • proj8 0) (alg1WStar p) := by
    have heq : (fun w : Euc 8 ↦ alg1StageCost p (vec1 (w 0)) 0) =
        fun w ↦ (1 / 4 : ℝ) * p 0 ^ 2 + (1 / 2 : ℝ) * (w 0 + 3 / 4 * p 0 - alg1A (p 0)) ^ 2 :=
      funext fun w ↦ by simp [alg1StageCost]
    rw [heq]
    refine ((hasFDerivAt_const _ _).add (((((proj8 0).hasFDerivAt.add_const _).sub_const _).pow
      2).const_mul (1 / 2 : ℝ))).congr_fderiv ?_
    ext v; simp only [zero_add, smul_apply, proj8_apply, nsmul_eq_mul, smul_eq_mul,
      Nat.cast_ofNat, hw0, alg1U0]; ring
  have hd_s1 := hsub_grad (w := alg1WStar p) (proj8 4).hasFDerivAt (proj8 1).hasFDerivAt
    (by simpa [hw4] using hz1_14)
  have hd_s2 := hsub_grad (w := alg1WStar p) (proj8 5).hasFDerivAt (proj8 2).hasFDerivAt
    (by simpa [hw5] using hz2_14)
  have hd_s3 := hsub_grad (w := alg1WStar p) (proj8 6).hasFDerivAt (proj8 3).hasFDerivAt
    (by simpa [hw6] using hz3_14)
  have hd_ψ : HasFDerivAt (fun w : Euc 8 ↦ alg1TermCost (vec1 (w 7)) 0)
      (0 : Euc 8 →L[ℝ] ℝ) (alg1WStar p) := by
    have heq : (fun w : Euc 8 ↦ alg1TermCost (vec1 (w 7)) 0) = fun w ↦ 50 * w 7 ^ 2 :=
      funext fun w ↦ by simp [alg1TermCost]
    rw [heq]; refine (((proj8 7).hasFDerivAt.pow 2).const_mul (50 : ℝ)).congr_fderiv ?_
    ext v; simp [hw7]
  have hdJ : HasFDerivAt (fun w : Euc 8 ↦ alg1J (w, p))
      ((alg1Z1 p - alg1A (p 0)) • proj8 0 +
        (((1 / 2) * alg1Z1 p + (3 / 4) * alg1Z2 p) • proj8 4 + alg1Z2 p • proj8 1) +
        (((1 / 2) * alg1Z2 p + (3 / 4) * alg1Z3 p) • proj8 5 + alg1Z3 p • proj8 2) +
        (((1 / 2) * alg1Z3 p) • proj8 6 + (0 : ℝ) • proj8 3) + (0 : Euc 8 →L[ℝ] ℝ))
      (alg1WStar p) := by
    have hJe : (fun w : Euc 8 ↦ alg1J (w, p)) = fun w ↦
        alg1StageCost p (vec1 (w 0)) 0 + alg1StageCost (vec1 (w 4)) (vec1 (w 1)) 0 +
        alg1StageCost (vec1 (w 5)) (vec1 (w 2)) 0 + alg1StageCost (vec1 (w 6)) (vec1 (w 3)) 0 +
        alg1TermCost (vec1 (w 7)) 0 := rfl
    rw [hJe]
    refine ((((hd_s0.add hd_s1).add hd_s2).add hd_s3).add hd_ψ).congr_fderiv ?_
    have h41 : alg1WStar p 1 + 3 / 4 * alg1Z1 p = alg1Z2 p := by
      rw [hw1]; dsimp only [alg1Z2]; ring
    have h52 : alg1WStar p 2 + 3 / 4 * alg1Z2 p = alg1Z3 p := by
      rw [hw2]; dsimp only [alg1Z3, alg1Z2]; ring
    have h63 : alg1WStar p 3 + 3 / 4 * alg1Z3 p = 0 := by
      rw [hw3]; dsimp only [alg1U3]; ring
    ext v
    simp only [add_apply, smul_apply, proj8_apply, smul_eq_mul, hw4, hw5, hw6, h41, h52, h63,
      add_zero]
    ring
  have hdh : ∀ i : Fin 4, fderiv ℝ (fun w ↦ alg1H i (w, p)) (alg1WStar p) = match i with
      | 0 => proj8 4 - proj8 0 | 1 => proj8 5 - (3 / 4 : ℝ) • proj8 4 - proj8 1
      | 2 => proj8 6 - (3 / 4 : ℝ) • proj8 5 - proj8 2
      | 3 => proj8 7 - (3 / 4 : ℝ) • proj8 6 - proj8 3 := fun i ↦ by
    fin_cases i
    · change fderiv ℝ (fun w ↦ alg1H 0 (w, p)) (alg1WStar p) = proj8 4 - proj8 0
      rw [show (fun w : Euc 8 ↦ alg1H 0 (w, p)) = fun w ↦ w 4 - ((3 / 4 : ℝ) * p 0 + w 0) from
        rfl]
      exact (((proj8 4).hasFDerivAt.sub ((hasFDerivAt_const ((3 / 4 : ℝ) * p 0) (alg1WStar p)).add
        (proj8 0).hasFDerivAt)).congr_fderiv (by ext v; simp)).fderiv
    · change fderiv ℝ (fun w ↦ alg1H 1 (w, p)) (alg1WStar p) =
        proj8 5 - (3 / 4 : ℝ) • proj8 4 - proj8 1
      rw [show (fun w : Euc 8 ↦ alg1H 1 (w, p)) = fun w ↦ w 5 - ((3 / 4 : ℝ) * w 4 + w 1) from rfl]
      exact (((proj8 5).hasFDerivAt.sub (((proj8 4).hasFDerivAt.const_mul _).add
        (proj8 1).hasFDerivAt)).congr_fderiv (by ext v; simp; ring)).fderiv
    · change fderiv ℝ (fun w ↦ alg1H 2 (w, p)) (alg1WStar p) =
        proj8 6 - (3 / 4 : ℝ) • proj8 5 - proj8 2
      rw [show (fun w : Euc 8 ↦ alg1H 2 (w, p)) = fun w ↦ w 6 - ((3 / 4 : ℝ) * w 5 + w 2) from rfl]
      exact (((proj8 6).hasFDerivAt.sub (((proj8 5).hasFDerivAt.const_mul _).add
        (proj8 2).hasFDerivAt)).congr_fderiv (by ext v; simp; ring)).fderiv
    · change fderiv ℝ (fun w ↦ alg1H 3 (w, p)) (alg1WStar p) =
        proj8 7 - (3 / 4 : ℝ) • proj8 6 - proj8 3
      rw [show (fun w : Euc 8 ↦ alg1H 3 (w, p)) = fun w ↦ w 7 - ((3 / 4 : ℝ) * w 6 + w 3) from rfl]
      exact (((proj8 7).hasFDerivAt.sub (((proj8 6).hasFDerivAt.const_mul _).add
        (proj8 3).hasFDerivAt)).congr_fderiv (by ext v; simp; ring)).fderiv
  have hdg5 : fderiv ℝ (fun w ↦ alg1G 5 (w, p)) (alg1WStar p) = -proj8 1 := by
    have hg5 : (fun w : Euc 8 ↦ alg1G 5 (w, p)) = fun w ↦ -1 / 2 - w 1 := rfl
    rw [hg5]; exact ((hasFDerivAt_const _ _).sub (proj8 1).hasFDerivAt).congr_fderiv
      (by ext v; simp) |>.fderiv
  have hdg6 : fderiv ℝ (fun w ↦ alg1G 6 (w, p)) (alg1WStar p) = -proj8 2 := by
    have hg6 : (fun w : Euc 8 ↦ alg1G 6 (w, p)) = fun w ↦ -1 / 2 - w 2 := rfl
    rw [hg6]; exact ((hasFDerivAt_const _ _).sub (proj8 2).hasFDerivAt).congr_fderiv
      (by ext v; simp) |>.fderiv
  have hg_lt : ∀ j : Fin 18, j ≠ 5 → j ≠ 6 → alg1G j (alg1WStar p, p) < 0 :=
    fun ⟨j, hj⟩ hj5 hj6 ↦ by
      have h0 := abs_lt.mp hu0; have h3 := abs_lt.mp hu3
      have hw_at : ∀ (k : ℕ) (hk : k < 8), alg1WStar p ⟨k, hk⟩ = match k with
          | 0 => alg1U0 p | 1 => -1 / 2 | 2 => -1 / 2 | 3 => alg1U3 p
          | 4 => alg1Z1 p | 5 => alg1Z2 p | 6 => alg1Z3 p | _ => 0 := fun k hk ↦ by
        interval_cases k <;> rfl
      dsimp only [alg1G]; split_ifs with h4 h8 h12 h16 h16e
      · interval_cases j <;> simp only [hw_at] <;> linarith only [h0.2, h3.2]
      · interval_cases j
        · simp only [hw_at]; linarith only [h0.1]
        · exact absurd rfl hj5
        · exact absurd rfl hj6
        · simp only [Nat.reduceSub, hw_at]; linarith only [h3.1]
      · interval_cases j <;> simp only [Nat.reduceSub, hw_at] <;>
          linarith only [hz1_14, hz2_14, hz3_14]
      · interval_cases j <;> simp only [Nat.reduceSub, hw_at] <;>
          linarith only [hz1_2, hz2_1, hz3_03]
      · simp only [hw7]; norm_num
      · simp only [hw7]; norm_num
  have hg_5 : alg1G 5 (alg1WStar p, p) = 0 := by simp [alg1G, hw1]
  have hg_6 : alg1G 6 (alg1WStar p, p) = 0 := by simp [alg1G, hw2]
  have hact_iff : ∀ j : Fin 18, j ∈ leConActiveSet alg1G (alg1WStar p) p ↔ j = 5 ∨ j = 6 :=
    fun j ↦ by
      rw [mem_leConActiveSet_iff]; refine ⟨fun heq ↦ ?_, ?_⟩
      · by_contra hne; push Not at hne; exact (hg_lt j hne.1 hne.2).ne heq
      · rintro (rfl | rfl)
        · exact hg_5
        · exact hg_6
  have hm5 : alg1MuStar p 5 = (3 / 2) * alg1Z2 p + (9 / 8) * alg1Z3 p := by simp [alg1MuStar]
  have hm6 : alg1MuStar p 6 = (3 / 2) * alg1Z3 p := by simp [alg1MuStar]
  have hm_other : ∀ j : Fin 18, j ≠ 5 → j ≠ 6 → alg1MuStar p j = 0 := fun j hj5 hj6 ↦ by
    have hv5 : j.1 ≠ 5 := fun hv ↦ hj5 (Fin.ext (by simpa using hv))
    have hv6 : j.1 ≠ 6 := fun hv ↦ hj6 (Fin.ext (by simpa using hv))
    simp [alg1MuStar, hv5, hv6]
  have hkkt : IsLeConKKTPoint alg1J alg1H alg1G (alg1WStar p) (alg1LamStar p) (alg1MuStar p) p := by
    refine (isLeConKKTPoint_iff _ _ _ _ _ _ _).mpr ⟨(isLeConFeasible_iff _ _ _ _).mpr
      ⟨fun i ↦ by
        fin_cases i
        · change alg1WStar p 4 - (3 / 4 * p 0 + alg1WStar p 0) = 0
          rw [hw4, hw0]; dsimp only [alg1U0]; ring
        · change alg1WStar p 5 - (3 / 4 * alg1WStar p 4 + alg1WStar p 1) = 0
          rw [hw5, hw4, hw1]; dsimp only [alg1Z2]; ring
        · change alg1WStar p 6 - (3 / 4 * alg1WStar p 5 + alg1WStar p 2) = 0
          rw [hw6, hw5, hw2]; dsimp only [alg1Z3, alg1Z2]; ring
        · change alg1WStar p 7 - (3 / 4 * alg1WStar p 6 + alg1WStar p 3) = 0
          rw [hw7, hw6, hw3]; dsimp only [alg1U3]; ring,
        fun j ↦ by
        by_cases hj5 : j = 5; · subst hj5; exact hg_5.le
        by_cases hj6 : j = 6; · subst hj6; exact hg_6.le
        exact (hg_lt j hj5 hj6).le⟩, fun j ↦ by
      by_cases hj5 : j = 5; · subst hj5; rw [hm5]; linarith only [hz2_1, hz3_03]
      by_cases hj6 : j = 6; · subst hj6; rw [hm6]; linarith only [hz3_03]
      rw [hm_other j hj5 hj6], fun j ↦ by
      by_cases hj5 : j = 5; · subst hj5; simp [hg_5]
      by_cases hj6 : j = 6; · subst hj6; simp [hg_6]
      rw [hm_other j hj5 hj6, zero_mul], ?_⟩
    rw [hdJ.fderiv, Fin.sum_univ_four,
      fin18_sum_eq_add56 _ (fun j hj5 hj6 ↦ by rw [hm_other j hj5 hj6, zero_smul])]
    rw [hdh 0, hdh 1, hdh 2, hdh 3, hdg5, hdg6, hm5, hm6]
    ext v; simp only [alg1LamStar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      smul_apply, add_apply, sub_apply, neg_apply, zero_apply, proj8_apply, smul_eq_mul]
    have hz1_rel : alg1Z1 p - alg1A (p 0) + (1 / 2) * alg1Z1 p + (9 / 8) * alg1Z2 p +
        (27 / 32) * alg1Z3 p = 0 := by dsimp only [alg1Z1, alg1Z2, alg1Z3]; ring
    have hfac : (alg1Z1 p - alg1A (p 0)) * v 0 +
          ((1 / 2 * alg1Z1 p + 3 / 4 * alg1Z2 p) * v 4 + alg1Z2 p * v 1) +
          ((1 / 2 * alg1Z2 p + 3 / 4 * alg1Z3 p) * v 5 + alg1Z3 p * v 2) +
          (1 / 2 * alg1Z3 p * v 6 + 0 * v 3) + 0 +
          (-(1 / 2 * alg1Z1 p + 9 / 8 * alg1Z2 p + 27 / 32 * alg1Z3 p) * (v 4 - v 0) +
            -(1 / 2 * alg1Z2 p + 9 / 8 * alg1Z3 p) * (v 5 - 3 / 4 * v 4 - v 1) +
            -(1 / 2 * alg1Z3 p) * (v 6 - 3 / 4 * v 5 - v 2) +
            0 * (v 7 - 3 / 4 * v 6 - v 3)) +
          ((3 / 2 * alg1Z2 p + 9 / 8 * alg1Z3 p) * -v 1 + (3 / 2 * alg1Z3 p) * -v 2) =
        (alg1Z1 p - alg1A (p 0) + 1 / 2 * alg1Z1 p + 9 / 8 * alg1Z2 p +
          27 / 32 * alg1Z3 p) * v 0 := by ring
    rw [hfac, hz1_rel, zero_mul]
  have hlicq : HasLeConLICQ alg1H alg1G (alg1WStar p) p := by
    rw [hasLeConLICQ_iff_forall_sum_eq_zero]; intro dlam dmu hzero hsum
    have hdmu_other : ∀ j : Fin 18, j ≠ 5 → j ≠ 6 → dmu j = 0 := fun j hj5 hj6 ↦
      hzero j fun hm ↦ by rcases (hact_iff j).mp hm with rfl | rfl <;> contradiction
    rw [Fin.sum_univ_four, fin18_sum_eq_add56 _ (fun j hj5 hj6 ↦ by
      rw [hdmu_other j hj5 hj6, zero_smul]), hdh 0, hdh 1, hdh 2, hdh 3, hdg5, hdg6] at hsum
    have ev : ∀ k : Fin 8, (dlam 0 • (proj8 4 - proj8 0) +
        dlam 1 • (proj8 5 - (3 / 4 : ℝ) • proj8 4 - proj8 1) +
        dlam 2 • (proj8 6 - (3 / 4 : ℝ) • proj8 5 - proj8 2) +
        dlam 3 • (proj8 7 - (3 / 4 : ℝ) • proj8 6 - proj8 3) +
        (dmu 5 • -proj8 1 + dmu 6 • -proj8 2)) (eUnit8 k) = 0 := fun k ↦
      congr_arg (fun L : StrongDual ℝ (Euc 8) ↦ L (eUnit8 k)) hsum
    have e0 := ev 0; have e1 := ev 1; have e2 := ev 2
    have e4 := ev 4; have e5 := ev 5; have e6 := ev 6
    simp only [add_apply, sub_apply, smul_apply, neg_apply, proj8_apply, eUnit8_apply,
      smul_eq_mul] at e0 e1 e2 e4 e5 e6; norm_num at e0 e1 e2 e4 e5 e6
    have hd0 : dlam 0 = 0 := by linarith only [e0]
    have hd1 : dlam 1 = 0 := by linarith only [e4, hd0]
    have hd2 : dlam 2 = 0 := by linarith only [e5, hd1]
    have hd3 : dlam 3 = 0 := by linarith only [e6, hd2]
    have hm5' : dmu 5 = 0 := by linarith only [e1, hd1]
    have hm6' : dmu 6 = 0 := by linarith only [e2, hd2]
    refine ⟨funext fun i ↦ by fin_cases i <;> assumption, funext fun j ↦ ?_⟩
    by_cases hj5 : j = 5; · subst hj5; exact hm5'
    by_cases hj6 : j = 6; · subst hj6; exact hm6'
    exact hdmu_other j hj5 hj6
  have hsc : HasLeConStrictComplementarity alg1G (alg1WStar p) (alg1MuStar p) p :=
    (hasLeConStrictComplementarity_iff _ _ _ _).mpr fun j hj ↦ by
      rcases (hact_iff j).mp hj with rfl | rfl
      · rw [hm5]; linarith only [hz2_1, hz3_03]
      · rw [hm6]; linarith only [hz3_03]
  have hvec1_cd : ∀ k : Fin 8, ContDiff ℝ 2 (fun wp : Euc 8 × Euc 1 ↦ vec1 (wp.1 k)) := fun k ↦ by
    have heq : (fun wp : Euc 8 × Euc 1 ↦ vec1 (wp.1 k)) = fun wp ↦ (wp.1 k) • vec1 1 :=
      funext fun wp ↦ by ext i; fin_cases i; simp [vec1]
    rw [heq]; exact ((proj8 k).contDiff.comp contDiff_fst).smul contDiff_const
  have hℓ_cd : ContDiff ℝ 2 (fun p : Euc 1 × Euc 1 × Euc 1 ↦ alg1StageCost p.1 p.2.1 p.2.2) := by
    have px : ContDiff ℝ 2 (fun p : Euc 1 × Euc 1 × Euc 1 ↦ p.1 0) :=
      proj1.contDiff.comp contDiff_fst
    have pu : ContDiff ℝ 2 (fun p : Euc 1 × Euc 1 × Euc 1 ↦ p.2.1 0) :=
      proj1.contDiff.comp (contDiff_fst.comp contDiff_snd)
    exact (contDiff_const.mul (px.pow 2)).add
      (contDiff_const.mul (((pu.add (contDiff_const.mul px)).sub (alg1A_contDiff.comp px)).pow 2))
  have hℓ_pair : ∀ {fx fu : Euc 8 × Euc 1 → Euc 1}, ContDiff ℝ 2 fx → ContDiff ℝ 2 fu →
      ContDiff ℝ 2 (fun wp ↦ alg1StageCost (fx wp) (fu wp) 0) := fun hfx hfu ↦
    hℓ_cd.comp (hfx.prodMk (hfu.prodMk (contDiff_const (c := (0 : Euc 1)))))
  have hψ_cd : ContDiff ℝ 2 (fun p : Euc 1 × Euc 1 ↦ alg1TermCost p.1 p.2) :=
    contDiff_const.mul ((proj1.contDiff.comp contDiff_fst).pow 2)
  have hJ_cd : ContDiff ℝ 2 alg1J :=
    ((((hℓ_pair contDiff_snd (hvec1_cd 0)).add (hℓ_pair (hvec1_cd 4) (hvec1_cd 1))).add
      (hℓ_pair (hvec1_cd 5) (hvec1_cd 2))).add (hℓ_pair (hvec1_cd 6) (hvec1_cd 3))).add
      (hψ_cd.comp ((hvec1_cd 7).prodMk (contDiff_const (c := (0 : Euc 1)))))
  have hh_cd : ∀ i : Fin 4, ContDiff ℝ 2 (alg1H i) := fun i ↦ by
    have p1 : ContDiff ℝ 2 (fun wp : Euc 8 × Euc 1 ↦ wp.2 0) := proj1.contDiff.comp contDiff_snd
    have pw : ∀ k : Fin 8, ContDiff ℝ 2 (fun wp : Euc 8 × Euc 1 ↦ wp.1 k) := fun k ↦
      (proj8 k).contDiff.comp contDiff_fst
    fin_cases i <;> dsimp only [alg1H, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · exact (pw 4).sub (((contDiff_const (c := (3 / 4 : ℝ))).mul p1).add (pw 0))
    · exact (pw 5).sub (((contDiff_const (c := (3 / 4 : ℝ))).mul (pw 4)).add (pw 1))
    · exact (pw 6).sub (((contDiff_const (c := (3 / 4 : ℝ))).mul (pw 5)).add (pw 2))
    · exact (pw 7).sub (((contDiff_const (c := (3 / 4 : ℝ))).mul (pw 6)).add (pw 3))
  have hg_cd : ∀ j : Fin 18, ContDiff ℝ 2 (alg1G j) := alg1G_contDiff
  have hssosc : HasLeConSSOSC alg1J alg1H alg1G (alg1WStar p) (alg1LamStar p) (alg1MuStar p) p := by
    rw [hasLeConSSOSC_iff]; intro q _ hne
    have hL2 : ContDiff ℝ 2 (fun w : Euc 8 ↦
        leConLagrangian alg1J alg1H alg1G w (alg1LamStar p) (alg1MuStar p) p) := by
      rw [show (fun w : Euc 8 ↦
          leConLagrangian alg1J alg1H alg1G w (alg1LamStar p) (alg1MuStar p) p) = fun w ↦
          alg1J (w, p) + ∑ i, alg1LamStar p i * alg1H i (w, p) +
          ∑ j, alg1MuStar p j * alg1G j (w, p) from funext fun w ↦ by simp [leConLagrangian_apply]]
      refine ((hJ_cd.comp (contDiff_id.prodMk contDiff_const)).add
        (ContDiff.sum fun i _ ↦ contDiff_const.mul
          ((hh_cd i).comp (contDiff_id.prodMk contDiff_const)))).add
        (ContDiff.sum fun j _ ↦ contDiff_const.mul
          ((hg_cd j).comp (contDiff_id.prodMk contDiff_const)))
    let q_sum : ℝ := (1 / 2) * (q 0) ^ 2 + (1 / 4) * (q 4) ^ 2 +
      (1 / 2) * (q 1 + 3 / 4 * q 4) ^ 2 + (1 / 4) * (q 5) ^ 2 +
      (1 / 2) * (q 2 + 3 / 4 * q 5) ^ 2 + (1 / 4) * (q 6) ^ 2 +
      (1 / 2) * (q 3 + 3 / 4 * q 6) ^ 2 + 50 * (q 7) ^ 2
    have hloc : ∀ᶠ t : ℝ in 𝓝 0, (alg1WStar p + t • q) 4 < 14 / 5 ∧
        (alg1WStar p + t • q) 5 < 14 / 5 ∧ (alg1WStar p + t • q) 6 < 14 / 5 := by
      have hm : ∀ (k : Fin 8), alg1WStar p k < 14 / 5 →
          ∀ᶠ t : ℝ in 𝓝 0, (alg1WStar p + t • q) k < 14 / 5 := fun k hk ↦ by
        have ht : ContinuousAt (fun t : ℝ ↦ (alg1WStar p + t • q) k) 0 :=
          ((proj8 k).continuous.comp
            (continuous_const.add (continuous_id.smul continuous_const))).continuousAt
        exact ht.tendsto.eventually (Iio_mem_nhds (by simpa using hk))
      exact (hm 4 (hw4 ▸ hz1_14)).and ((hm 5 (hw5 ▸ hz2_14)).and (hm 6 (hw6 ▸ hz3_14)))
    let lin_J : ℝ := (alg1Z1 p - alg1A (p 0)) * q 0 +
      (1 / 2 * alg1Z1 p + 3 / 4 * alg1Z2 p) * q 4 + alg1Z2 p * q 1 +
      (1 / 2 * alg1Z2 p + 3 / 4 * alg1Z3 p) * q 5 + alg1Z3 p * q 2 + (1 / 2 * alg1Z3 p) * q 6
    let lin_h : ℝ := ∑ i : Fin 4, alg1LamStar p i *
      ((alg1H i (alg1WStar p + (1 : ℝ) • q, p)) - alg1H i (alg1WStar p, p))
    let lin_g : ℝ := ∑ j : Fin 18, alg1MuStar p j *
      ((alg1G j (alg1WStar p + (1 : ℝ) • q, p)) - alg1G j (alg1WStar p, p))
    let lin : ℝ := lin_J + lin_h + lin_g
    let c0 : ℝ := leConLagrangian alg1J alg1H alg1G (alg1WStar p) (alg1LamStar p) (alg1MuStar p) p
    have hh_eval : ∀ (i : Fin 4) (w : Euc 8), alg1H i (w, p) = match i with
        | 0 => w 4 - (3 / 4 * p 0 + w 0) | 1 => w 5 - (3 / 4 * w 4 + w 1)
        | 2 => w 6 - (3 / 4 * w 5 + w 2) | 3 => w 7 - (3 / 4 * w 6 + w 3) := fun i w ↦ by
      fin_cases i <;> rfl
    have hg5_val : ∀ w : Euc 8, alg1G 5 (w, p) = -1 / 2 - w 1 := fun _ ↦ by simp [alg1G]
    have hg6_val : ∀ w : Euc 8, alg1G 6 (w, p) = -1 / 2 - w 2 := fun _ ↦ by simp [alg1G]
    have hadd : ∀ (s : ℝ) (k : Fin 8), (alg1WStar p + s • q) k = alg1WStar p k + s * q k :=
      fun s k ↦ by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hJ_val : ∀ w : Euc 8, w 4 ≤ 14 / 5 → w 5 ≤ 14 / 5 → w 6 ≤ 14 / 5 →
        alg1J (w, p) = ((1 / 4 : ℝ) * p 0 ^ 2 +
          (1 / 2 : ℝ) * (w 0 + 3 / 4 * p 0 - alg1A (p 0)) ^ 2) +
          ((1 / 4 : ℝ) * w 4 ^ 2 + (1 / 2 : ℝ) * (w 1 + 3 / 4 * w 4) ^ 2) +
          ((1 / 4 : ℝ) * w 5 ^ 2 + (1 / 2 : ℝ) * (w 2 + 3 / 4 * w 5) ^ 2) +
          ((1 / 4 : ℝ) * w 6 ^ 2 + (1 / 2 : ℝ) * (w 3 + 3 / 4 * w 6) ^ 2) +
          50 * w 7 ^ 2 := fun w hw4' hw5' hw6' ↦ by
      have hsc0 : alg1StageCost p (vec1 (w 0)) 0 =
          (1 / 4 : ℝ) * p 0 ^ 2 + (1 / 2 : ℝ) * (w 0 + 3 / 4 * p 0 - alg1A (p 0)) ^ 2 := by
        dsimp only [alg1StageCost]; rw [vec1_zero]
      dsimp only [alg1J]
      rw [hsc0, alg1StageCost_le_14_5 hw4', alg1StageCost_le_14_5 hw5', alg1StageCost_le_14_5 hw6']
      dsimp only [alg1TermCost]; rw [vec1_zero]
    have hev_eq : (fun t : ℝ ↦
        leConLagrangian alg1J alg1H alg1G (alg1WStar p + t • q) (alg1LamStar p) (alg1MuStar p) p)
        =ᶠ[𝓝 0] fun t ↦ c0 + lin * t + q_sum * t ^ 2 := by
      filter_upwards [hloc] with t ⟨h4, h5, h6⟩
      have hg_lin : ∑ j : Fin 18, alg1MuStar p j * alg1G j (alg1WStar p + t • q, p) =
          ∑ j : Fin 18, alg1MuStar p j * alg1G j (alg1WStar p, p) + lin_g * t := by
        dsimp only [lin_g]; rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj5 : j = 5
        · subst hj5; simp_rw [hg5_val, hadd, one_mul]; ring
        by_cases hj6 : j = 6
        · subst hj6; simp_rw [hg6_val, hadd, one_mul]; ring
        rw [hm_other j hj5 hj6, zero_mul, zero_mul, zero_mul, zero_add]; ring
      have hh_lin : ∑ i : Fin 4, alg1LamStar p i * alg1H i (alg1WStar p + t • q, p) =
          ∑ i : Fin 4, alg1LamStar p i * alg1H i (alg1WStar p, p) + lin_h * t := by
        dsimp only [lin_h]; rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi_eq : alg1H i (alg1WStar p + t • q, p) = alg1H i (alg1WStar p, p) +
            (alg1H i (alg1WStar p + (1 : ℝ) • q, p) - alg1H i (alg1WStar p, p)) * t := by
          fin_cases i <;> simp only [hh_eval, hadd, one_mul] <;> ring
        rw [hi_eq]; ring
      have hJ_lin : alg1J (alg1WStar p + t • q, p) =
          alg1J (alg1WStar p, p) + lin_J * t + q_sum * t ^ 2 := by
        rw [hJ_val (alg1WStar p + t • q) h4.le h5.le h6.le,
          hJ_val (alg1WStar p) (hw4 ▸ hz1_14).le (hw5 ▸ hz2_14).le (hw6 ▸ hz3_14).le]
        simp only [hadd, hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7]
        dsimp only [lin_J, q_sum, alg1U0, alg1Z2, alg1Z3, alg1U3]; ring
      rw [leConLagrangian_apply]; dsimp only [c0, lin]; rw [leConLagrangian_apply]
      linarith only [hg_lin, hh_lin, hJ_lin]
    have hfd1 : ∀ᶠ t : ℝ in 𝓝 0, fderiv ℝ (fun w ↦
        leConLagrangian alg1J alg1H alg1G w (alg1LamStar p) (alg1MuStar p) p)
        (alg1WStar p + t • q) q = lin + 2 * q_sum * t := by
      have hlin : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ alg1WStar p + s • q) q t :=
        fun t ↦ by simpa using ((hasDerivAt_id t).smul_const q).const_add (alg1WStar p)
      have hd_rhs : ∀ t : ℝ, HasDerivAt (fun s ↦ c0 + lin * s + q_sum * s ^ 2)
          (lin + 2 * q_sum * t) t := fun t ↦
        (((hasDerivAt_const t c0).add ((hasDerivAt_id t).const_mul lin)).add
          ((hasDerivAt_pow 2 t).const_mul q_sum)).congr_deriv (by ring)
      have hev_nhds := eventually_eventually_nhds.mpr hev_eq
      filter_upwards [hev_nhds] with t ht
      have hcomp := (hL2.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t (hlin t)
      exact hcomp.unique ((hd_rhs t).congr_of_eventuallyEq ht)
    have hfd2 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ (fun w ↦
        leConLagrangian alg1J alg1H alg1G w (alg1LamStar p) (alg1MuStar p) p)
        (alg1WStar p + t • q) q) (2 * q_sum) 0 := by
      have hdr : HasDerivAt (fun t : ℝ ↦ lin + 2 * q_sum * t) (2 * q_sum) 0 :=
        ((hasDerivAt_const 0 lin).add ((hasDerivAt_id 0).const_mul (2 * q_sum))).congr_deriv
          (by ring)
      exact hdr.congr_of_eventuallyEq hfd1
    have hfd_val : fderiv ℝ (fun w ↦ fderiv ℝ (fun y ↦
        leConLagrangian alg1J alg1H alg1G y (alg1LamStar p) (alg1MuStar p) p) w)
        (alg1WStar p) q q = 2 * q_sum := by
      have hlin0 : HasDerivAt (fun t : ℝ ↦ alg1WStar p + t • q) q 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const q).const_add (alg1WStar p)
      have hL1 :=
        ((hL2.contDiffAt (x := alg1WStar p)).fderiv_right (m := 1) (by norm_num)).differentiableAt
          one_ne_zero
      have hL1d : HasFDerivAt (fun w ↦ fderiv ℝ (fun y ↦
          leConLagrangian alg1J alg1H alg1G y (alg1LamStar p) (alg1MuStar p) p) w)
          (fderiv ℝ (fun w ↦ fderiv ℝ (fun y ↦
            leConLagrangian alg1J alg1H alg1G y (alg1LamStar p) (alg1MuStar p) p) w)
            (alg1WStar p)) (alg1WStar p + (0 : ℝ) • q) := by simpa using hL1.hasFDerivAt
      have hcomp := (ContinuousLinearMap.apply ℝ ℝ q).hasFDerivAt.comp_hasDerivAt 0
        (hL1d.comp_hasDerivAt 0 hlin0)
      exact hcomp.unique hfd2
    rw [leConLagrangianSecondDeriv_apply, hfd_val]
    by_contra! hle
    have hqz : q_sum = 0 := le_antisymm (by linarith only [hle]) (by dsimp [q_sum]; positivity)
    have h0 : q 0 = 0 := by
      have hsq : (q 0) ^ 2 ≤ 0 := by
        dsimp only [q_sum] at hqz
        linarith only [hqz, sq_nonneg (q 1 + 3 / 4 * q 4), sq_nonneg (q 2 + 3 / 4 * q 5),
          sq_nonneg (q 3 + 3 / 4 * q 6), sq_nonneg (q 4), sq_nonneg (q 5), sq_nonneg (q 6),
          sq_nonneg (q 7)]
      exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    have h4 : q 4 = 0 := by
      have hsq : (q 4) ^ 2 ≤ 0 := by
        dsimp only [q_sum] at hqz
        linarith only [hqz, sq_nonneg (q 0), sq_nonneg (q 1 + 3 / 4 * q 4),
          sq_nonneg (q 2 + 3 / 4 * q 5), sq_nonneg (q 3 + 3 / 4 * q 6), sq_nonneg (q 5),
          sq_nonneg (q 6), sq_nonneg (q 7)]
      exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    have h5 : q 5 = 0 := by
      have hsq : (q 5) ^ 2 ≤ 0 := by
        dsimp only [q_sum] at hqz
        linarith only [hqz, sq_nonneg (q 0), sq_nonneg (q 1 + 3 / 4 * q 4),
          sq_nonneg (q 2 + 3 / 4 * q 5), sq_nonneg (q 3 + 3 / 4 * q 6), sq_nonneg (q 4),
          sq_nonneg (q 6), sq_nonneg (q 7)]
      exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    have h6 : q 6 = 0 := by
      have hsq : (q 6) ^ 2 ≤ 0 := by
        dsimp only [q_sum] at hqz
        linarith only [hqz, sq_nonneg (q 0), sq_nonneg (q 1 + 3 / 4 * q 4),
          sq_nonneg (q 2 + 3 / 4 * q 5), sq_nonneg (q 3 + 3 / 4 * q 6), sq_nonneg (q 4),
          sq_nonneg (q 5), sq_nonneg (q 7)]
      exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    have h7 : q 7 = 0 := by
      have hsq : (q 7) ^ 2 ≤ 0 := by
        dsimp only [q_sum] at hqz
        linarith only [hqz, sq_nonneg (q 0), sq_nonneg (q 1 + 3 / 4 * q 4),
          sq_nonneg (q 2 + 3 / 4 * q 5), sq_nonneg (q 3 + 3 / 4 * q 6), sq_nonneg (q 4),
          sq_nonneg (q 5), sq_nonneg (q 6)]
      exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    have h1 : q 1 + 3 / 4 * q 4 = 0 := by
      have hsq : (q 1 + 3 / 4 * q 4) ^ 2 ≤ 0 := by
        dsimp only [q_sum] at hqz
        linarith only [hqz, sq_nonneg (q 0), sq_nonneg (q 2 + 3 / 4 * q 5),
          sq_nonneg (q 3 + 3 / 4 * q 6), sq_nonneg (q 4), sq_nonneg (q 5), sq_nonneg (q 6),
          sq_nonneg (q 7)]
      exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    have h2 : q 2 + 3 / 4 * q 5 = 0 := by
      have hsq : (q 2 + 3 / 4 * q 5) ^ 2 ≤ 0 := by
        dsimp only [q_sum] at hqz
        linarith only [hqz, sq_nonneg (q 0), sq_nonneg (q 1 + 3 / 4 * q 4),
          sq_nonneg (q 3 + 3 / 4 * q 6), sq_nonneg (q 4), sq_nonneg (q 5), sq_nonneg (q 6),
          sq_nonneg (q 7)]
      exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    have h3 : q 3 + 3 / 4 * q 6 = 0 := by
      have hsq : (q 3 + 3 / 4 * q 6) ^ 2 ≤ 0 := by
        dsimp only [q_sum] at hqz
        linarith only [hqz, sq_nonneg (q 0), sq_nonneg (q 1 + 3 / 4 * q 4),
          sq_nonneg (q 2 + 3 / 4 * q 5), sq_nonneg (q 4), sq_nonneg (q 5), sq_nonneg (q 6),
          sq_nonneg (q 7)]
      exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    have h1' : q 1 = 0 := by linarith only [h1, h4]
    have h2' : q 2 = 0 := by linarith only [h2, h5]
    have h3' : q 3 = 0 := by linarith only [h3, h6]
    exact hne (by ext i; fin_cases i <;> simp [h0, h1', h2', h3', h4, h5, h6, h7])
  exact ⟨hkkt, hlicq, hsc, hssosc⟩

private lemma alg1_opt_on_U {p : Euc 1} (hp : p ∈ alg1U) :
    ∃ z ν, IsMultiStageOptimal (alg1P.withHorizon 4) p z ν ∧ ν 0 0 = vec1 ((alg1WStar p) 0) ∧
      ∀ z' ν', IsMultiStageOptimal (alg1P.withHorizon 4) p z' ν' →
        ν' 0 0 = vec1 ((alg1WStar p) 0) := by
  obtain ⟨_, _, _, hz1_2, hz1_14, hz2_1, hz2_14, hz3_03, hz3_14, hu0, hu3⟩ := alg1U_bds hp
  have hp3 := abs_lt.mp hp.1
  have hP_wh_pos : 0 < (alg1P.withHorizon 4).horizon := by
    rw [MultiStageMPCProblem.withHorizon_horizon]; norm_num
  let νS : Fin 1 → ℕ → Euc 1 := fun _ i ↦ match i with
    | 0 => vec1 (alg1U0 p) | 1 => vec1 (-1 / 2) | 2 => vec1 (-1 / 2) | _ => vec1 (alg1U3 p)
  let zS : Fin 1 → ℕ → Euc 1 := fun _ i ↦ match i with
    | 0 => p | 1 => vec1 (alg1Z1 p) | 2 => vec1 (alg1Z2 p) | 3 => vec1 (alg1Z3 p) | _ => 0
  have hfS : IsMultiStageFeasible (alg1P.withHorizon 4) p zS νS := by
    refine (isMultiStageFeasible_iff _ _ _ _).mpr ⟨hP_wh_pos, fun _ i hi ↦ ?_,
      fun _ ↦ rfl, fun c c' _ _ _ ↦ by fin_cases c; fin_cases c'; rfl, fun _ i hi ↦ ?_,
      fun _ i hi ↦ ?_, fun _ _ _ ↦ ⟨⟨0, rfl⟩, by
        simp only [MultiStageMPCProblem.withHorizon_plant, MultiStageMPCProblem.withHorizon_tree,
          alg1P, MultiStageMPCProblem.ofPlant_plant, MultiStageMPCProblem.ofPlant_tree, alg1Plant,
          alg1Tree, mem_closedBall, dist_zero_right, norm_zero, zero_le_one]⟩,
      fun _ ↦ by
        simp only [MultiStageMPCProblem.withHorizon_terminalSet,
          MultiStageMPCProblem.withHorizon_horizon, alg1P, MultiStageMPCProblem.ofPlant_terminalSet,
          alg1Xf, mem_closedBall, dist_zero_right]
        change ‖(0 : Euc 1)‖ ≤ 1 / 8; norm_num⟩
    · simp only [MultiStageMPCProblem.withHorizon_horizon] at hi
      simp only [MultiStageMPCProblem.withHorizon_plant, MultiStageMPCProblem.withHorizon_tree,
        alg1P, MultiStageMPCProblem.ofPlant_plant, MultiStageMPCProblem.ofPlant_tree, alg1Plant,
        alg1Tree]
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
      · ext k; rw [Fin.eq_zero k]
        change (vec1 (alg1Z1 p)) 0 = ((3 / 4 : ℝ) • p + vec1 (alg1U0 p)) 0
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec1_zero, alg1U0]; ring
      · ext k; rw [Fin.eq_zero k]
        change (vec1 (alg1Z2 p)) 0 = ((3 / 4 : ℝ) • vec1 (alg1Z1 p) + vec1 (-1 / 2)) 0
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec1_zero, alg1Z2]; ring
      · ext k; rw [Fin.eq_zero k]
        change (vec1 (alg1Z3 p)) 0 = ((3 / 4 : ℝ) • vec1 (alg1Z2 p) + vec1 (-1 / 2)) 0
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec1_zero, alg1Z3, alg1Z2]; ring
      · ext k; rw [Fin.eq_zero k]
        change (0 : Euc 1) 0 = ((3 / 4 : ℝ) • vec1 (alg1Z3 p) + vec1 (alg1U3 p)) 0
        simp only [PiLp.zero_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec1_zero,
          alg1U3]; ring
    · simp only [MultiStageMPCProblem.withHorizon_horizon] at hi
      simp only [MultiStageMPCProblem.withHorizon_plant, alg1P,
        MultiStageMPCProblem.ofPlant_plant, alg1Plant, mem_closedBall, dist_zero_right]
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with
          rfl | rfl | rfl | rfl | rfl
      · rw [norm_euc1, abs_le]; change -4 ≤ p 0 ∧ p 0 ≤ 4
        constructor <;> linarith only [hp3.1, hp3.2]
      · rw [norm_euc1, abs_le]; change -4 ≤ (vec1 (alg1Z1 p)) 0 ∧ (vec1 (alg1Z1 p)) 0 ≤ 4
        rw [vec1_zero]; constructor <;> linarith only [hz1_2, hz1_14]
      · rw [norm_euc1, abs_le]; change -4 ≤ (vec1 (alg1Z2 p)) 0 ∧ (vec1 (alg1Z2 p)) 0 ≤ 4
        rw [vec1_zero]; constructor <;> linarith only [hz2_1, hz2_14]
      · rw [norm_euc1, abs_le]; change -4 ≤ (vec1 (alg1Z3 p)) 0 ∧ (vec1 (alg1Z3 p)) 0 ≤ 4
        rw [vec1_zero]; constructor <;> linarith only [hz3_03, hz3_14]
      · simp [zS]
    · simp only [MultiStageMPCProblem.withHorizon_horizon] at hi
      simp only [MultiStageMPCProblem.withHorizon_plant, alg1P,
        MultiStageMPCProblem.ofPlant_plant, alg1Plant, mem_closedBall, dist_zero_right, norm_euc1]
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
      · change |(vec1 (alg1U0 p)) 0| ≤ 1 / 2; rw [vec1_zero, abs_le]
        constructor <;> linarith only [abs_lt.mp hu0 |>.1, abs_lt.mp hu0 |>.2]
      · change |(vec1 (-1 / 2)) 0| ≤ 1 / 2; rw [vec1_zero]; norm_num
      · change |(vec1 (-1 / 2)) 0| ≤ 1 / 2; rw [vec1_zero]; norm_num
      · change |(vec1 (alg1U3 p)) 0| ≤ 1 / 2; rw [vec1_zero, abs_le]
        constructor <;> linarith only [abs_lt.mp hu3 |>.1, abs_lt.mp hu3 |>.2]
  have hdiff_lb : ∀ z' ν', IsMultiStageFeasible (alg1P.withHorizon 4) p z' ν' →
      (1 / 2 : ℝ) * (z' 0 1 0 - alg1Z1 p) ^ 2 ≤
        multiStageObjective (alg1P.withHorizon 4) z' ν' -
          multiStageObjective (alg1P.withHorizon 4) zS νS := by
    intro z' ν' hf'
    have p' := (isMultiStageFeasible_iff _ _ _ _).mp hf'
    have hu' : ∀ i < 4, -1 / 2 ≤ ν' 0 i 0 ∧ ν' 0 i 0 ≤ 1 / 2 := fun i hi ↦ by
      have h : |ν' 0 i 0| ≤ 1 / 2 := by
        have hmem := p'.2.2.2.2.2.1 0 i (by rw [MultiStageMPCProblem.withHorizon_horizon]; exact hi)
        simpa only [MultiStageMPCProblem.withHorizon_plant, alg1P,
          MultiStageMPCProblem.ofPlant_plant, alg1Plant, mem_closedBall, dist_zero_right,
          norm_euc1] using hmem
      have h2 := abs_le.mp h
      constructor <;> linarith only [h2.1, h2.2]
    have hz'1 : z' 0 1 0 = (3 / 4) * p 0 + ν' 0 0 0 := by
      have h0 := congrArg (fun x : Euc 1 ↦ x 0) (p'.2.1 0 0 hP_wh_pos)
      rw [p'.2.2.1 0] at h0
      simpa only [MultiStageMPCProblem.withHorizon_plant, MultiStageMPCProblem.withHorizon_tree,
        alg1P, MultiStageMPCProblem.ofPlant_plant, MultiStageMPCProblem.ofPlant_tree, alg1Plant,
        alg1Tree, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, add_zero] using h0
    have hz'2 : z' 0 2 0 = (3 / 4) * z' 0 1 0 + ν' 0 1 0 := by
      have h1 := congrArg (fun x : Euc 1 ↦ x 0)
        (p'.2.1 0 1 (by rw [MultiStageMPCProblem.withHorizon_horizon]; norm_num))
      simpa only [MultiStageMPCProblem.withHorizon_plant, MultiStageMPCProblem.withHorizon_tree,
        alg1P, MultiStageMPCProblem.ofPlant_plant, MultiStageMPCProblem.ofPlant_tree, alg1Plant,
        alg1Tree, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, add_zero] using h1
    have hz'3 : z' 0 3 0 = (3 / 4) * z' 0 2 0 + ν' 0 2 0 := by
      have h2 := congrArg (fun x : Euc 1 ↦ x 0)
        (p'.2.1 0 2 (by rw [MultiStageMPCProblem.withHorizon_horizon]; norm_num))
      simpa only [MultiStageMPCProblem.withHorizon_plant, MultiStageMPCProblem.withHorizon_tree,
        alg1P, MultiStageMPCProblem.ofPlant_plant, MultiStageMPCProblem.ofPlant_tree, alg1Plant,
        alg1Tree, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, add_zero] using h2
    have hz'4 : z' 0 4 0 = (3 / 4) * z' 0 3 0 + ν' 0 3 0 := by
      have h3 := congrArg (fun x : Euc 1 ↦ x 0)
        (p'.2.1 0 3 (by rw [MultiStageMPCProblem.withHorizon_horizon]; norm_num))
      simpa only [MultiStageMPCProblem.withHorizon_plant, MultiStageMPCProblem.withHorizon_tree,
        alg1P, MultiStageMPCProblem.ofPlant_plant, MultiStageMPCProblem.ofPlant_tree, alg1Plant,
        alg1Tree, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, add_zero] using h3
    have h1_lt : z' 0 1 0 ≤ 14 / 5 := by linarith only [hz'1, hp3.2, (hu' 0 (by omega)).2]
    have h2_lt : z' 0 2 0 ≤ 14 / 5 := by linarith only [hz'2, h1_lt, (hu' 1 (by omega)).2]
    have h3_lt : z' 0 3 0 ≤ 14 / 5 := by linarith only [hz'3, h2_lt, (hu' 2 (by omega)).2]
    have ha'1 := alg1A_eq_zero h1_lt; have ha'2 := alg1A_eq_zero h2_lt
    have ha'3 := alg1A_eq_zero h3_lt
    have ha1 := alg1A_eq_zero hz1_14.le; have ha2 := alg1A_eq_zero hz2_14.le
    have ha3 := alg1A_eq_zero hz3_14.le
    rw [multiStageObjective_of_pos hP_wh_pos, multiStageObjective_of_pos hP_wh_pos]
    simp (config := { zeta := false }) only [Fin.sum_univ_one,
      MultiStageMPCProblem.withHorizon_horizon, MultiStageMPCProblem.withHorizon_terminalCost,
      MultiStageMPCProblem.withHorizon_stageCost, MultiStageMPCProblem.withHorizon_tree,
      alg1P, MultiStageMPCProblem.ofPlant_terminalCost, MultiStageMPCProblem.ofPlant_stageCost,
      MultiStageMPCProblem.ofPlant_tree, alg1Tree, one_mul, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add]
    dsimp only [alg1StageCost, alg1TermCost, zS, νS]
    rw [p'.2.2.1 0]
    simp (config := { zeta := false }) only [vec1_zero]
    rw [ha1, ha2, ha3, ha'1, ha'2, ha'3]
    let z1 := z' 0 1 0; let z2 := z' 0 2 0; let z3 := z' 0 3 0; let z4 := z' 0 4 0
    let Z1 := alg1Z1 p; let Z2 := alg1Z2 p; let Z3 := alg1Z3 p
    let d1 := ν' 0 1 0 + 1 / 2; let d2 := ν' 0 2 0 + 1 / 2
    have hd1_nn : 0 ≤ d1 := by dsimp only [d1]; linarith only [(hu' 1 (by omega)).1]
    have hd2_nn : 0 ≤ d2 := by dsimp only [d2]; linarith only [(hu' 2 (by omega)).1]
    have hid : Z1 - alg1A (p 0) + (1 / 2) * Z1 + (9 / 8) * Z2 + (27 / 32) * Z3 = 0 := by
      dsimp only [Z1, Z2, Z3, alg1Z1, alg1Z2, alg1Z3]; ring
    have hc1 : (3 / 2 : ℝ) * Z2 + (9 / 8) * Z3 ≥ 0 := by
      change (3 / 2 : ℝ) * alg1Z2 p + (9 / 8) * alg1Z3 p ≥ 0; linarith only [hz2_1, hz3_03]
    have hc2 : (3 / 2 : ℝ) * Z3 ≥ 0 := by
      change (3 / 2 : ℝ) * alg1Z3 p ≥ 0; linarith only [hz3_03]
    have hν0 : ν' 0 0 0 = z1 - (3 / 4) * p 0 := by
      change _ = z' 0 1 0 - _; linarith only [hz'1]
    have hν1 : ν' 0 1 0 = z2 - (3 / 4) * z1 := by
      change _ = z' 0 2 0 - (3 / 4) * z' 0 1 0; linarith only [hz'2]
    have hν2 : ν' 0 2 0 = z3 - (3 / 4) * z2 := by
      change _ = z' 0 3 0 - (3 / 4) * z' 0 2 0; linarith only [hz'3]
    have hν3 : ν' 0 3 0 = z4 - (3 / 4) * z3 := by
      change _ = z' 0 4 0 - (3 / 4) * z' 0 3 0; linarith only [hz'4]
    have h0e : (0 : Euc 1) 0 = 0 := rfl
    have hdiff_eq : (50 * z4 ^ 2 + ((1 / 4) * p 0 ^ 2 +
          (1 / 2) * (ν' 0 0 0 + 3 / 4 * p 0 - alg1A (p 0)) ^ 2) +
        ((1 / 4) * z1 ^ 2 + (1 / 2) * (ν' 0 1 0 + 3 / 4 * z1 - 0) ^ 2) +
        ((1 / 4) * z2 ^ 2 + (1 / 2) * (ν' 0 2 0 + 3 / 4 * z2 - 0) ^ 2) +
        ((1 / 4) * z3 ^ 2 + (1 / 2) * (ν' 0 3 0 + 3 / 4 * z3 - 0) ^ 2)) -
        (50 * (0 : Euc 1) 0 ^ 2 + ((1 / 4) * p 0 ^ 2 +
          (1 / 2) * (alg1U0 p + 3 / 4 * p 0 - alg1A (p 0)) ^ 2) +
        ((1 / 4) * Z1 ^ 2 + (1 / 2) * (-1 / 2 + 3 / 4 * Z1 - 0) ^ 2) +
        ((1 / 4) * Z2 ^ 2 + (1 / 2) * (-1 / 2 + 3 / 4 * Z2 - 0) ^ 2) +
        ((1 / 4) * Z3 ^ 2 + (1 / 2) * (alg1U3 p + 3 / 4 * Z3 - 0) ^ 2)) =
        50 * z4 ^ 2 + (1 / 2) * (z1 - Z1) ^ 2 + (1 / 4) * (z1 - Z1) ^ 2 +
          (3 / 4) * (z2 - Z2) ^ 2 + (3 / 4) * (z3 - Z3) ^ 2 + (1 / 2) * z4 ^ 2 +
          ((3 / 2) * Z2 + (9 / 8) * Z3) * d1 + ((3 / 2) * Z3) * d2 +
          (Z1 - alg1A (p 0) + (1 / 2) * Z1 + (9 / 8) * Z2 + (27 / 32) * Z3) * (z1 - Z1) := by
      rw [hν0, hν1, hν2, hν3, h0e]
      dsimp only [d1, d2, Z1, Z2, Z3, alg1U0, alg1Z2, alg1Z3, alg1U3]; rw [hν1, hν2]; ring
    rw [hid, zero_mul, add_zero] at hdiff_eq
    have hnn1 : 0 ≤ ((3 / 2 : ℝ) * Z2 + (9 / 8) * Z3) * d1 := mul_nonneg hc1 hd1_nn
    have hnn2 : 0 ≤ ((3 / 2 : ℝ) * Z3) * d2 := mul_nonneg hc2 hd2_nn
    change (1 / 2 : ℝ) * (z1 - Z1) ^ 2 ≤ _
    linarith only [hdiff_eq, hnn1, hnn2, sq_nonneg z4, sq_nonneg (z1 - Z1), sq_nonneg (z2 - Z2),
      sq_nonneg (z3 - Z3)]
  have hoptS : IsMultiStageOptimal (alg1P.withHorizon 4) p zS νS :=
    isMultiStageOptimal_of_le hfS fun z' ν' hf' ↦
      by linarith only [hdiff_lb z' ν' hf', sq_nonneg (z' 0 1 0 - alg1Z1 p)]
  refine ⟨zS, νS, hoptS, by simp [νS, alg1WStar_comp _ 0], fun z' ν' hopt' ↦ ?_⟩
  have hf' := ((isMultiStageOptimal_iff _ _ _ _).mp hopt').1
  have hfe' := (isMultiStageFeasible_iff _ _ _ _).mp hf'
  have hobj_eq : multiStageObjective (alg1P.withHorizon 4) z' ν' =
      multiStageObjective (alg1P.withHorizon 4) zS νS :=
    ((isMultiStageOptimal_iff _ _ _ _).mp hopt').2.trans
      ((isMultiStageOptimal_iff _ _ _ _).mp hoptS).2.symm
  have hsq0 : (z' 0 1 0 - alg1Z1 p) ^ 2 ≤ 0 := by linarith only [hdiff_lb z' ν' hf', hobj_eq]
  have hz1_eq : z' 0 1 0 = alg1Z1 p :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))
  have hz'1 : z' 0 1 0 = (3 / 4) * p 0 + ν' 0 0 0 := by
    have h0 := congrArg (fun x : Euc 1 ↦ x 0) (hfe'.2.1 0 0 hP_wh_pos)
    rw [hfe'.2.2.1 0] at h0
    simpa only [MultiStageMPCProblem.withHorizon_plant, MultiStageMPCProblem.withHorizon_tree,
      alg1P, MultiStageMPCProblem.ofPlant_plant, MultiStageMPCProblem.ofPlant_tree, alg1Plant,
      alg1Tree, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, add_zero] using h0
  ext k; fin_cases k; simp only [Fin.zero_eta, vec1_zero]; rw [alg1WStar_comp _ 0]
  dsimp only [alg1U0]; linarith only [hz1_eq, hz'1]

/-- Compiling counterexample to literal Theorem 4 for Algorithm 1 (`manuscript.tex:662, 790–798`):
on a $C^2$ 1D nonlinear plant with $f(0, 0, 0) = 0$, fully branched scenario tree ($N_R = N_k = 4$),
Assumptions 4–6, and genuine KKT-sensitivity `wStar` satisfying LICQ, SC, SSOSC, and Equation
(14), `algorithm1HorizonUpdate` reduces $N_k = 4 \mapsto N_{k+1} = 2 < N_k - 1$, yet $2 \notin
\mathrm{feasibleHorizons}$ at $x_{k+1} = 9/4$. -/
theorem exists_algorithm1_taylor_infeasible_counterexample :
    ∃ (P : MultiStageMPCProblem (Fin 1) (Fin 1) 1 1 1) (plant : UncertainPlant 1 1 1)
      (ℓ : Euc 1 → Euc 1 → Euc 1 → ℝ) (ψ : Euc 1 → Euc 1 → ℝ) (Xf : Set (Euc 1)) (d₀ : Euc 1)
      (κ_s κ_f : Euc 1 → Euc 1) (α_p α_q α_pψ α_qψ : ℝ → ℝ)
      (J : Euc 8 × Euc 1 → ℝ) (h : Fin 4 → Euc 8 × Euc 1 → ℝ) (g : Fin 18 → Euc 8 × Euc 1 → ℝ)
      (wStar : Euc 1 → Euc 8) (lamStar : Euc 1 → Fin 4 → ℝ) (muStar : Euc 1 → Fin 18 → ℝ)
      (encodeParam : Euc 1 → Euc 1) (extractStates : Euc 8 → Fin 1 → ℕ → Euc 1) (x_k : Euc 1),
      (∀ c, P.plant c = plant) ∧ (∀ c, P.stageCost c = ℓ) ∧ (∀ c, P.terminalCost c = ψ) ∧
      (∀ c, P.terminalSet c = Xf) ∧ IsFullyBranchedTree P.tree 4 ∧ HasFullBranchingUpTo P.tree 4 ∧
      ContDiff ℝ 2 (fun p : Euc 1 × Euc 1 × Euc 1 ↦ plant.dynamics p.1 p.2.1 p.2.2) ∧
      ContDiff ℝ 2 (fun p : Euc 1 × Euc 1 × Euc 1 ↦ ℓ p.1 p.2.1 p.2.2) ∧
      ContDiff ℝ 2 (fun p : Euc 1 × Euc 1 ↦ ψ p.1 p.2) ∧
      IsCompact plant.stateSet ∧ (0 : Euc 1) ∈ interior plant.stateSet ∧
      IsCompact plant.inputSet ∧ (0 : Euc 1) ∈ interior plant.inputSet ∧
      StageCostProperty plant ℓ P.tree.disturbanceParam d₀ κ_s α_p α_q id ∧
      TerminalConditionsAssumption plant ℓ ψ P.tree.disturbanceParam d₀ (fun _ ↦ Xf) Xf κ_f
        α_pψ α_qψ id ∧
      ContDiff ℝ 2 J ∧ (∀ i, ContDiff ℝ 2 (h i)) ∧ (∀ j, ContDiff ℝ 2 (g j)) ∧
      (∃ U, IsOpen U ∧ x_k ∈ U ∧ ∀ p ∈ U,
        IsLeConKKTPoint J h g (wStar p) (lamStar p) (muStar p) p ∧
        HasLeConLICQ h g (wStar p) p ∧ HasLeConStrictComplementarity g (wStar p) (muStar p) p ∧
        HasLeConSSOSC J h g (wStar p) (lamStar p) (muStar p) p ∧
        (∃ z ν, IsMultiStageOptimal (P.withHorizon 4) p z ν ∧ ν 0 0 0 = (wStar p) 0)) ∧
      4 ∈ feasibleHorizons P 1 4 x_k ∧
      algorithm1HorizonUpdate plant P.tree.disturbanceParam P.tree.leafRealization (fun _ ↦ Xf)
        (wStar (encodeParam x_k)) (fderiv ℝ wStar (encodeParam x_k)) encodeParam extractStates 4 1 4
        x_k (adaptiveFeedback P 4 x_k) = 2 ∧
      2 ∉ feasibleHorizons P 1 4
        (plant.dynamics x_k (adaptiveFeedback P 4 x_k) (P.tree.disturbanceParam 0)) := by
  let κ_s : Euc 1 → Euc 1 := fun _ ↦ 0
  let κ_f : Euc 1 → Euc 1 := fun x ↦ -(1 / 2 : ℝ) • x
  have hdyn_cd : ContDiff ℝ 2
      (fun p : Euc 1 × Euc 1 × Euc 1 ↦ alg1Plant.dynamics p.1 p.2.1 p.2.2) :=
    ((contDiff_const (c := (3 / 4 : ℝ))).smul contDiff_fst).add (contDiff_fst.comp contDiff_snd)
  have hℓ_cd : ContDiff ℝ 2
      (fun p : Euc 1 × Euc 1 × Euc 1 ↦ alg1StageCost p.1 p.2.1 p.2.2) := by
    have px : ContDiff ℝ 2 (fun p : Euc 1 × Euc 1 × Euc 1 ↦ p.1 0) :=
      proj1.contDiff.comp contDiff_fst
    have pu : ContDiff ℝ 2 (fun p : Euc 1 × Euc 1 × Euc 1 ↦ p.2.1 0) :=
      proj1.contDiff.comp (contDiff_fst.comp contDiff_snd)
    exact (contDiff_const.mul (px.pow 2)).add
      (contDiff_const.mul (((pu.add (contDiff_const.mul px)).sub (alg1A_contDiff.comp px)).pow 2))
  have hψ_cd : ContDiff ℝ 2 (fun p : Euc 1 × Euc 1 ↦ alg1TermCost p.1 p.2) :=
    contDiff_const.mul ((proj1.contDiff.comp contDiff_fst).pow 2)
  obtain ⟨Ca, hCa_nn, ha_lin⟩ := alg1A_linear_bound
  let Cq : ℝ := 1 + Ca ^ 2 + 1
  have hs : StageCostProperty alg1Plant alg1StageCost alg1Tree.disturbanceParam 0 κ_s
      (fun s ↦ (1 / 4) * s ^ 2) (fun s ↦ Cq * s ^ 2) id := by
    refine ⟨(ODE.isClassKInf_pow two_ne_zero).const_mul (by norm_num),
      (ODE.isClassKInf_pow two_ne_zero).const_mul (by positivity), ODE.isClassK_id,
      fun _ _ ↦ by simp [alg1Plant, κ_s], fun x _ u _ _ ↦ by
        dsimp only [alg1StageCost]; rw [norm_euc1, sq_abs]
        linarith [sq_nonneg (u 0 + 3 / 4 * x 0 - alg1A (x 0))],
      fun x hx r ↦ by
        have hx4 : |x 0| ≤ 4 := by
          simpa [alg1Plant, mem_closedBall, dist_zero_right, norm_euc1] using hx
        have hal := ha_lin (x 0) hx4
        have hasq : alg1A (x 0) ^ 2 ≤ Ca ^ 2 * x 0 ^ 2 := by
          rw [← sq_abs (alg1A (x 0)), ← sq_abs (x 0)]
          nlinarith [abs_nonneg (alg1A (x 0)), abs_nonneg (x 0)]
        have hsq : ((3 / 4 : ℝ) * x 0 - alg1A (x 0)) ^ 2 ≤
            2 * (9 / 16 * x 0 ^ 2 + alg1A (x 0) ^ 2) := by
          nlinarith [sq_nonneg ((3 / 4 : ℝ) * x 0 + alg1A (x 0))]
        dsimp only [alg1StageCost, κ_s, id_eq, Cq]; rw [norm_euc1, sq_abs]
        have h0 : (0 : Euc 1) 0 = 0 := rfl; rw [h0, zero_add]
        calc (1 / 4 : ℝ) * x 0 ^ 2 + (1 / 2 : ℝ) * (3 / 4 * x 0 - alg1A (x 0)) ^ 2
            ≤ (1 / 4 : ℝ) * x 0 ^ 2 + (9 / 16 * x 0 ^ 2 + alg1A (x 0) ^ 2) := by
              have hhalf := mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
              linarith
          _ ≤ (1 / 4 : ℝ) * x 0 ^ 2 + (9 / 16 * x 0 ^ 2 + Ca ^ 2 * x 0 ^ 2) :=
              add_le_add le_rfl (add_le_add le_rfl hasq)
          _ ≤ (1 + Ca ^ 2 + 1) * x 0 ^ 2 + ‖alg1Tree.disturbanceParam r - 0‖ := by
              have h0le : (0 : ℝ) ≤ x 0 ^ 2 := sq_nonneg _
              have hn : 0 ≤ ‖alg1Tree.disturbanceParam r - 0‖ := norm_nonneg _
              rw [add_mul, add_mul, one_mul]; linarith⟩
  have ht : TerminalConditionsAssumption alg1Plant alg1StageCost alg1TermCost
      alg1Tree.disturbanceParam 0 (fun _ ↦ alg1Xf) alg1Xf κ_f (fun s ↦ 50 * s ^ 2)
      (fun s ↦ 50 * s ^ 2) id :=
    ⟨(iInter_const alg1Xf).symm, fun x hx ↦ by
      have h1 : ‖x‖ ≤ 1 / 8 := by simpa [alg1Xf, mem_closedBall, dist_zero_right] using hx
      simpa [alg1Plant, κ_f, mem_closedBall, dist_zero_right, norm_smul] using by linarith,
    fun x hx r ↦ by
      have h1 : ‖x‖ ≤ 1 / 8 := by simpa [alg1Xf, mem_closedBall, dist_zero_right] using hx
      rw [show alg1Plant.dynamics x (κ_f x) (alg1Tree.disturbanceParam r) = (1 / 4 : ℝ) • x by
        dsimp [alg1Plant, κ_f]; rw [← add_smul]; norm_num]
      simpa [alg1Xf, mem_closedBall, dist_zero_right, norm_smul] using by linarith,
    fun x hx ↦ by
      have h1 : ‖x‖ ≤ 1 / 8 := by simpa [alg1Xf, mem_closedBall, dist_zero_right] using hx
      simpa [alg1Plant, mem_closedBall, dist_zero_right] using h1.trans (by norm_num),
    isCompact_closedBall 0 (1 / 8), interior_maximal ball_subset_closedBall isOpen_ball
      (mem_ball_self (by norm_num)),
    (ODE.isClassKInf_pow two_ne_zero).const_mul (by norm_num),
    (ODE.isClassKInf_pow two_ne_zero).const_mul (by norm_num), ODE.isClassK_id,
    fun x _ _ ↦ by dsimp [alg1TermCost]; rw [norm_euc1, sq_abs],
    fun x _ r ↦ by
      dsimp [alg1TermCost]; rw [norm_euc1, sq_abs]
      linarith [norm_nonneg (alg1Tree.disturbanceParam r - 0)],
    fun x hx _ ↦ by
      have h1 : |x 0| ≤ 1 / 8 := by
        simpa [alg1Xf, mem_closedBall, dist_zero_right, norm_euc1] using hx
      have hax : alg1A (x 0) = 0 := alg1A_eq_zero (by linarith [(abs_le.mp h1).2])
      dsimp only [alg1Plant, alg1TermCost, alg1StageCost, κ_f]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hax]; nlinarith [sq_nonneg (x 0)]⟩
  have hvec1_cd : ∀ k : Fin 8, ContDiff ℝ 2 (fun wp : Euc 8 × Euc 1 ↦ vec1 (wp.1 k)) := fun k ↦ by
    have heq : (fun wp : Euc 8 × Euc 1 ↦ vec1 (wp.1 k)) = fun wp ↦ (wp.1 k) • vec1 1 :=
      funext fun wp ↦ by ext i; fin_cases i; simp [vec1]
    rw [heq]; exact ((proj8 k).contDiff.comp contDiff_fst).smul contDiff_const
  have hℓ_pair : ∀ {fx fu : Euc 8 × Euc 1 → Euc 1}, ContDiff ℝ 2 fx → ContDiff ℝ 2 fu →
      ContDiff ℝ 2 (fun wp ↦ alg1StageCost (fx wp) (fu wp) 0) := fun hfx hfu ↦
    hℓ_cd.comp (hfx.prodMk (hfu.prodMk (contDiff_const (c := (0 : Euc 1)))))
  have hJ_cd : ContDiff ℝ 2 alg1J :=
    ((((hℓ_pair contDiff_snd (hvec1_cd 0)).add (hℓ_pair (hvec1_cd 4) (hvec1_cd 1))).add
      (hℓ_pair (hvec1_cd 5) (hvec1_cd 2))).add (hℓ_pair (hvec1_cd 6) (hvec1_cd 3))).add
      (hψ_cd.comp ((hvec1_cd 7).prodMk (contDiff_const (c := (0 : Euc 1)))))
  have hh_cd : ∀ i : Fin 4, ContDiff ℝ 2 (alg1H i) := fun i ↦ by
    have p1 : ContDiff ℝ 2 (fun wp : Euc 8 × Euc 1 ↦ wp.2 0) := proj1.contDiff.comp contDiff_snd
    have pw : ∀ k : Fin 8, ContDiff ℝ 2 (fun wp : Euc 8 × Euc 1 ↦ wp.1 k) := fun k ↦
      (proj8 k).contDiff.comp contDiff_fst
    fin_cases i <;> dsimp only [alg1H, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · exact (pw 4).sub (((contDiff_const (c := (3 / 4 : ℝ))).mul p1).add (pw 0))
    · exact (pw 5).sub (((contDiff_const (c := (3 / 4 : ℝ))).mul (pw 4)).add (pw 1))
    · exact (pw 6).sub (((contDiff_const (c := (3 / 4 : ℝ))).mul (pw 5)).add (pw 2))
    · exact (pw 7).sub (((contDiff_const (c := (3 / 4 : ℝ))).mul (pw 6)).add (pw 3))
  have hg_cd : ∀ j : Fin 18, ContDiff ℝ 2 (alg1G j) := alg1G_contDiff
  have hU_open : IsOpen alg1U :=
    (isOpen_lt ((proj1.continuous.sub continuous_const).abs) continuous_const).inter
      (isOpen_lt (((alg1A_contDiff.continuous.comp proj1.continuous).sub continuous_const).abs)
        continuous_const)
  have hx_k_mem : vec1 3 ∈ alg1U := by simp [alg1U, alg1A_at_three]
  obtain ⟨z3, ν3, hopt3, hν3, huniq3⟩ := alg1_opt_on_U hx_k_mem
  have h4_feas : 4 ∈ feasibleHorizons alg1P 1 4 (vec1 3) :=
    (mem_feasibleHorizons_iff alg1P 1 4 _ 4).mpr
      ⟨(mem_admissibleHorizons_iff 1 4 4).mpr ⟨by norm_num, le_rfl⟩, z3, ν3,
        ((isMultiStageOptimal_iff _ _ _ _).mp hopt3).1⟩
  have hfb3 : adaptiveFeedback alg1P 4 (vec1 3) = 0 := by
    obtain ⟨z', ν', hopt', hfb'⟩ := adaptiveFeedback_spec ⟨z3, ν3, hopt3⟩
    have hu03 : (alg1WStar (vec1 3)) 0 = 0 := by
      rw [alg1WStar_comp _ 0]; dsimp only [alg1U0, alg1Z1]
      rw [vec1_zero, alg1A_at_three]; norm_num [alg1A_coef]
    rw [← hfb' 0, huniq3 z' ν' hopt', hu03]; ext k; simp [vec1]
  let encodeParam : Euc 1 → Euc 1 := id
  let extractStates : Euc 8 → Fin 1 → ℕ → Euc 1 := fun w _ i ↦
    if i = 0 then vec1 (9 / 4) else if i = 1 then vec1 (w 4) else if i = 2 then vec1 (w 5)
    else if i = 3 then vec1 (w 6) else vec1 (w 7)
  have hdw : HasFDerivAt alg1WStar
      (ContinuousLinearMap.smulRight proj1 ((WithLp.equiv 2 (Fin 8 → ℝ)).symm
        ![9 / 4, 0, 0, -81 / 64, 3, 9 / 4, 27 / 16, 0])) (vec1 3) := by
    have hz1d : HasFDerivAt alg1Z1 ((3 : ℝ) • proj1) (vec1 3) := by
      have ha' : HasFDerivAt (fun p : Euc 1 ↦ alg1A (p 0)) (alg1B_coef • proj1) (vec1 3) :=
        fderiv_coord_comp_euc1 alg1A_hasDerivAt_three
      exact ((ha'.add_const (333 / 256 : ℝ)).const_mul (512 / 1443 : ℝ)).congr_fderiv
        (by ext v; simp [alg1B_coef]; ring)
    have hz2d : HasFDerivAt alg1Z2 ((9 / 4 : ℝ) • proj1) (vec1 3) :=
      ((hz1d.const_mul (3 / 4 : ℝ)).sub_const (1 / 2 : ℝ)).congr_fderiv (by ext v; simp; ring)
    have hz3d : HasFDerivAt alg1Z3 ((27 / 16 : ℝ) • proj1) (vec1 3) :=
      ((hz1d.const_mul (9 / 16 : ℝ)).sub_const (7 / 8 : ℝ)).congr_fderiv (by ext v; simp; ring)
    have hu0d : HasFDerivAt alg1U0 ((9 / 4 : ℝ) • proj1) (vec1 3) :=
      (hz1d.sub (proj1.hasFDerivAt.const_mul (3 / 4 : ℝ))).congr_fderiv (by ext v; simp; ring)
    have hu3d : HasFDerivAt alg1U3 ((-81 / 64 : ℝ) • proj1) (vec1 3) :=
      (hz3d.const_mul (-(3 / 4 : ℝ))).congr_fderiv (by ext v; simp; ring)
    have heq : alg1WStar = fun p ↦ (alg1U0 p) • eUnit8 0 + (-1 / 2 : ℝ) • eUnit8 1 +
        (-1 / 2 : ℝ) • eUnit8 2 + (alg1U3 p) • eUnit8 3 + (alg1Z1 p) • eUnit8 4 +
        (alg1Z2 p) • eUnit8 5 + (alg1Z3 p) • eUnit8 6 := funext fun p ↦ by
      ext k; fin_cases k <;> simp [alg1WStar_comp, eUnit8]
    rw [heq]
    exact (((((((hu0d.smul_const (eUnit8 0)).add (hasFDerivAt_const _ _)).add
      (hasFDerivAt_const _ _)).add (hu3d.smul_const (eUnit8 3))).add
      (hz1d.smul_const (eUnit8 4))).add (hz2d.smul_const (eUnit8 5))).add
      (hz3d.smul_const (eUnit8 6))).congr_fderiv
        (by ext v k; fin_cases k <;> simp [eUnit8] <;> ring)
  have halg : algorithm1HorizonUpdate alg1Plant alg1Tree.disturbanceParam
      alg1Tree.leafRealization (fun _ ↦ alg1Xf) (alg1WStar (encodeParam (vec1 3)))
      (fderiv ℝ alg1WStar (encodeParam (vec1 3))) encodeParam extractStates 4 1 4 (vec1 3)
      (adaptiveFeedback alg1P 4 (vec1 3)) = 2 := by
    have hlin_dyn : alg1Plant.dynamics (vec1 3) (adaptiveFeedback alg1P 4 (vec1 3))
        (alg1Tree.disturbanceParam 0) = vec1 (9 / 4) := by
      rw [hfb3]; ext k; simp [alg1Plant, vec1]; norm_num
    let zPred := sensitivityPredictedStates alg1Plant alg1Tree.disturbanceParam
      (alg1WStar (encodeParam (vec1 3))) (fderiv ℝ alg1WStar (encodeParam (vec1 3))) encodeParam
      extractStates (vec1 3) (adaptiveFeedback alg1P 4 (vec1 3))
    have hzp : ∀ q c i, zPred q c i = if i = 0 then vec1 (9 / 4) else if i = 1 then 0
        else if i = 2 then vec1 (-1 / 2) else if i = 3 then vec1 (-7 / 8) else 0 := fun q c i ↦ by
      dsimp only [zPred]
      rw [sensitivityPredictedStates_def, linearSensitivityApprox_def]
      have hdyn_q : alg1Plant.dynamics (vec1 3) (adaptiveFeedback alg1P 4 (vec1 3))
          (alg1Tree.disturbanceParam q) = vec1 (9 / 4) := by fin_cases q; exact hlin_dyn
      change extractStates (alg1WStar (vec1 3) + (fderiv ℝ alg1WStar (vec1 3))
        (alg1Plant.dynamics (vec1 3) (adaptiveFeedback alg1P 4 (vec1 3))
          (alg1Tree.disturbanceParam q) - vec1 3)) c i = _
      rw [hdyn_q, hdw.fderiv]
      have hsub : vec1 (9 / 4) - vec1 3 = vec1 (-3 / 4) := by
        ext k; rw [Fin.eq_zero k]; simp [vec1]; norm_num
      rw [hsub]
      have hw4_val : (alg1WStar (vec1 3)) 4 + (proj1 (vec1 (-3 / 4))) * 3 = 0 := by
        rw [alg1WStar_comp _ 4]; dsimp only [alg1Z1]; rw [vec1_zero, alg1A_at_three]
        norm_num [alg1A_coef]
      have hw5_val : (alg1WStar (vec1 3)) 5 + (proj1 (vec1 (-3 / 4))) * (9 / 4) = -1 / 2 := by
        rw [alg1WStar_comp _ 5]; dsimp only [alg1Z2, alg1Z1]; rw [vec1_zero, alg1A_at_three]
        norm_num [alg1A_coef]
      have hw6_val : (alg1WStar (vec1 3)) 6 + (proj1 (vec1 (-3 / 4))) * (27 / 16) = -7 / 8 := by
        rw [alg1WStar_comp _ 6]; dsimp only [alg1Z3, alg1Z1]; rw [vec1_zero, alg1A_at_three]
        norm_num [alg1A_coef]
      have hw7_val : (alg1WStar (vec1 3)) 7 + (proj1 (vec1 (-3 / 4))) * 0 = 0 := by
        rw [alg1WStar_comp _ 7]; simp
      dsimp only [extractStates]; split_ifs with h0 h1 h2 h3
      · rfl
      · ext k; rw [Fin.eq_zero k]
        simp only [PiLp.add_apply, PiLp.smul_apply, ContinuousLinearMap.smulRight_apply,
          proj1_apply, smul_eq_mul, WithLp.equiv_symm_apply, Matrix.cons_val, Fin.isValue,
          vec1_zero, PiLp.zero_apply]
        simpa [proj1_apply, vec1_zero] using hw4_val
      · ext k; rw [Fin.eq_zero k]
        simp only [PiLp.add_apply, PiLp.smul_apply, ContinuousLinearMap.smulRight_apply,
          proj1_apply, smul_eq_mul, WithLp.equiv_symm_apply, Matrix.cons_val, Fin.isValue,
          vec1_zero]
        simpa [proj1_apply, vec1_zero] using hw5_val
      · ext k; rw [Fin.eq_zero k]
        simp only [PiLp.add_apply, PiLp.smul_apply, ContinuousLinearMap.smulRight_apply,
          proj1_apply, smul_eq_mul, WithLp.equiv_symm_apply, Matrix.cons_val, Fin.isValue,
          vec1_zero]
        simpa [proj1_apply, vec1_zero] using hw6_val
      · ext k; rw [Fin.eq_zero k]
        simp only [PiLp.add_apply, PiLp.smul_apply, ContinuousLinearMap.smulRight_apply,
          proj1_apply, smul_eq_mul, WithLp.equiv_symm_apply, Matrix.cons_val, Fin.isValue,
          vec1_zero, PiLp.zero_apply]
        simpa [proj1_apply, vec1_zero] using hw7_val
    have hmem4 : ∀ q c : Fin 1, zPred q c 4 ∈ alg1Xf := fun q c ↦ by simp [hzp q c 4, alg1Xf]
    have hmem1 : ∀ q c : Fin 1, zPred q c 1 ∈ alg1Xf := fun q c ↦ by simp [hzp q c 1, alg1Xf]
    have hnot0 : ∀ q c : Fin 1, zPred q c 0 ∉ alg1Xf := fun q c h ↦ by
      simp [hzp q c 0, alg1Xf, mem_closedBall, dist_zero_right, norm_vec1] at h; norm_num at h
    have hst : ∀ q c : Fin 1, stageReachingTerminal alg1Xf 4 (zPred q c) = 1 := fun q c ↦ by
      refine le_antisymm (stageReachingTerminal_le_of_mem (by norm_num) (hmem1 q c)) ?_
      by_contra hlt
      have h0 : stageReachingTerminal alg1Xf 4 (zPred q c) = 0 := by omega
      have hmem := stageReachingTerminal_mem (N_k := 4) ⟨1, by norm_num, hmem1 q c⟩
      rw [h0] at hmem; exact hnot0 q c hmem
    have hsc0 : scenarioPredictedStage alg1Tree.leafRealization (fun _ ↦ alg1Xf) 4 4 (zPred 0)
        = 1 := by
      rw [scenarioPredictedStage_eq_sup'_of_forall_mem alg1Tree.leafRealization (fun _ ↦ alg1Xf)
        4 4 (zPred 0) fun c ↦ hmem4 0 c]
      simp [hst]
    have hsup1 : Finset.univ.sup' (Finset.univ_nonempty (α := Fin 1))
        (fun q ↦ scenarioPredictedStage alg1Tree.leafRealization (fun _ ↦ alg1Xf) 4 4
          (zPred q)) = 1 :=
      le_antisymm (Finset.sup'_le _ _ fun q _ ↦ by rw [Fin.eq_zero q, hsc0])
        (hsc0.symm.trans_le (Finset.le_sup'
          (fun q ↦ scenarioPredictedStage alg1Tree.leafRealization (fun _ ↦ alg1Xf) 4 4
            (zPred q)) (Finset.mem_univ (0 : Fin 1))))
    rw [algorithm1HorizonUpdate_def, sensitivityHorizonUpdate_eq_min_sup']
    change min 4 (Finset.univ.sup' Finset.univ_nonempty (fun q ↦
      scenarioPredictedStage alg1Tree.leafRealization (fun _ ↦ alg1Xf) 4 4 (zPred q)) + 1) = 2
    rw [hsup1]; norm_num
  have hnot_feas : 2 ∉ feasibleHorizons alg1P 1 4
      (alg1Plant.dynamics (vec1 3) (adaptiveFeedback alg1P 4 (vec1 3))
        (alg1Tree.disturbanceParam 0)) := by
    rw [show alg1Plant.dynamics (vec1 3) (adaptiveFeedback alg1P 4 (vec1 3))
        (alg1Tree.disturbanceParam 0) = vec1 (9 / 4) by
      rw [hfb3]; ext k; simp [alg1Plant, vec1]; norm_num]
    intro h2; obtain ⟨_, z, ν, hf⟩ := (mem_feasibleHorizons_iff _ _ _ _ _).mp h2
    have p' := (isMultiStageFeasible_iff _ _ _ _).mp hf
    have hu0 : -1 / 2 ≤ ν 0 0 0 := by
      have hm := p'.2.2.2.2.2.1 0 0 (by simp [alg1P])
      simp only [MultiStageMPCProblem.withHorizon_plant, alg1P, MultiStageMPCProblem.ofPlant_plant,
        alg1Plant, mem_closedBall, dist_zero_right, norm_euc1] at hm
      linarith [(abs_le.mp hm).1]
    have hu1 : -1 / 2 ≤ ν 0 1 0 := by
      have hm := p'.2.2.2.2.2.1 0 1 (by simp [alg1P])
      simp only [MultiStageMPCProblem.withHorizon_plant, alg1P, MultiStageMPCProblem.ofPlant_plant,
        alg1Plant, mem_closedBall, dist_zero_right, norm_euc1] at hm
      linarith [(abs_le.mp hm).1]
    have hz1 : z 0 1 0 = (3 / 4) * (9 / 4) + ν 0 0 0 := by
      have h0 := congrArg (fun x : Euc 1 ↦ x 0) (p'.2.1 0 0 (by simp [alg1P]))
      rw [p'.2.2.1 0] at h0
      simpa only [MultiStageMPCProblem.withHorizon_plant, MultiStageMPCProblem.withHorizon_tree,
        alg1P, MultiStageMPCProblem.ofPlant_plant, MultiStageMPCProblem.ofPlant_tree, alg1Plant,
        alg1Tree, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, add_zero,
        vec1_zero] using h0
    have hz2 : z 0 2 0 = (3 / 4) * z 0 1 0 + ν 0 1 0 := by
      have h1 := congrArg (fun x : Euc 1 ↦ x 0) (p'.2.1 0 1 (by simp [alg1P]))
      simpa only [MultiStageMPCProblem.withHorizon_plant, MultiStageMPCProblem.withHorizon_tree,
        alg1P, MultiStageMPCProblem.ofPlant_plant, MultiStageMPCProblem.ofPlant_tree, alg1Plant,
        alg1Tree, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, add_zero] using h1
    have hz2_xf : |z 0 2 0| ≤ 1 / 8 := by
      simpa only [MultiStageMPCProblem.withHorizon_terminalSet,
        MultiStageMPCProblem.withHorizon_horizon, alg1P, MultiStageMPCProblem.ofPlant_terminalSet,
        alg1Xf, mem_closedBall, dist_zero_right, norm_euc1] using p'.2.2.2.2.2.2.2 0
    linarith [(abs_le.mp hz2_xf).2]
  exact ⟨alg1P, alg1Plant, alg1StageCost, alg1TermCost, alg1Xf, 0, κ_s, κ_f,
    fun s ↦ (1 / 4) * s ^ 2, fun s ↦ Cq * s ^ 2, fun s ↦ 50 * s ^ 2, fun s ↦ 50 * s ^ 2,
    alg1J, alg1H, alg1G, alg1WStar, alg1LamStar, alg1MuStar, id, extractStates, vec1 3,
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, isFullyBranchedTree_iff.mpr rfl,
    hasFullBranchingUpTo_iff.mpr fun _ c ↦ ⟨c, rfl, fun _ _ ↦ rfl⟩, hdyn_cd, hℓ_cd, hψ_cd,
    isCompact_closedBall 0 4,
    interior_maximal ball_subset_closedBall isOpen_ball (mem_ball_self (by norm_num)),
    isCompact_closedBall 0 (1 / 2),
    interior_maximal ball_subset_closedBall isOpen_ball (mem_ball_self (by norm_num)), hs, ht,
    hJ_cd, hh_cd, hg_cd, ⟨alg1U, hU_open, hx_k_mem, fun p hp ↦
      ⟨(alg1_kkt_on_U hp).1, (alg1_kkt_on_U hp).2.1, (alg1_kkt_on_U hp).2.2.1,
        (alg1_kkt_on_U hp).2.2.2, let ⟨z, ν, hopt, heq, _⟩ := alg1_opt_on_U hp
        ⟨z, ν, hopt, by rw [heq]; simp⟩⟩⟩, h4_feas, halg, hnot_feas⟩
end Alg1Counterexamples
end Papers.arxiv_2305_19448
