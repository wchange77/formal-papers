module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Calvo, J. I. Montijano, L. Rández,
   "Modified Singly-Runge–Kutta-TASE Methods for the Numerical Solution of Stiff Differential
   Equations", arXiv:2407.01785 (v1), https://arxiv.org/abs/2407.01785, DOI:
   https://doi.org/10.1007/s10915-025-02813-4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2407_01785.Defs

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Equivalence with Singly $W$-Methods and Linear Stability Theory

Operator-order analysis for multi-pole and Singly-TASE operators, exact stage and step equivalence
between $s$-stage, $r$-term Modified Singly-Runge–Kutta-TASE (MSRKTASE) schemes and $(sr)$-stage
Steihaug–Wolfbrandt singly $W$-methods, and rational/Phragmén–Lindelöf linear stability theory
(`arXiv:2407.01785v1`, Sections 1 and 2).

## Main declarations

- **Section 1 — Stabilized ODE Accuracy and TASE Operator Theory**:
  `explicitStepNonauto_stabilizedField_sub_isBigO`, `explicitStepNonauto_stabilizedField_order_min`,
  `not_exists_rktaseOperator_const_pole_isBigO`, `existsUnique_rktase_beta`,
  `rktaseOperator_isBigO_of_vandermonde`, `canonicalSinglyTaseBeta`,
  `one_sub_singlyTaseOperator_canonical`, `singlyTaseOperator_canonical_isBigO`,
  `eq_canonicalSinglyTaseBeta_of_isBigO`,
  `ModifiedSinglyRKTaseTableau.isSinglyRKTase_of_stageOperator_order`.
- **Section 2 — Recursive Power Evaluation and Equivalence with Singly $W$-Methods**:
  `singlyTasePowers`, `mulVec_singlyTasePowers_zero`, `mulVec_singlyTasePowers_succ`,
  `singlyTaseOperator_mulVec_eq_sum_singlyTasePowers`, `singlyTase_naive_forward_recursion_ne`,
  `eventually_isUnit_one_sub_smul_det`, `isUnit_one_sub_smul_det_of_nonpos_dotProduct`,
  `SinglyWTableau.isStageSol_stages`, `SinglyWTableau.eq_stages_of_isStageSol`,
  `SinglyWTableau.existsUnique_isStageSol`,
  `ModifiedSinglyRKTaseTableau.toSinglyWTableau_stages_stageSubIndex`,
  `ModifiedSinglyRKTaseTableau.sum_beta_toSinglyWTableau_stages`,
  `ModifiedSinglyRKTaseTableau.toSinglyWTableau_step_eq`,
  `ModifiedSinglyRKTaseTableau.stepNonauto_eq_explicitStepNonauto_stabilizedField`.
- **Section 2 — Linear Stability Function, Nilpotent Expansion, and Imaginary-Axis Criteria**:
  `SinglyWTableau.tendsto_stabilityFunction_cobounded`,
  `SinglyWTableau.isLStable_iff_stabilityLimitInf_eq_zero`,
  `SinglyWTableau.isLThetaStable_iff_stabilityLimitInf_eq_zero`, `SinglyWTableau.nilpotentPart`,
  `SinglyWTableau.nilpotentPart_pow_eq_zero`, `SinglyWTableau.det_aHat_add_gammaMat`,
  `SinglyWTableau.det_stabilityPencil`, `SinglyWTableau.stabilityFunction_eq_nilpotent_sum`,
  `SinglyWTableau.isAStable_iff_norm_imag_le_one`,
  `SinglyWTableau.isAThetaStable_pi_div_two_of_norm_imag_lt_one`.

## Source correspondence

- `Modified-SINGLY_TASE.tex` (`arXiv:2407.01785v1`):
  - Section 1, `\label{A1}`–`\label{A3}` (`lines 109–137`), `\label{A8}` (`lines 142–154`), and
    `\label{A9}`–`\label{A11}` (`lines 157–160, 225–226`).
  - Section 2, recursive Singly-TASE evaluation and $(sr)$-stage singly $W$-method equivalence
    (`lines 236–349`), and $A$/$L$/$A(\theta)$/$L(\theta)$-stability
    (`lines 352–373`).

## Formalization Notes

- In Section 2 (`line 272` of `arXiv:2407.01785v1`), the auxiliary power recursion for evaluating
  $T_i v$ is printed as $w_j = (I - h \alpha W) w_{j-1}$ instead of the backward solve
  $(I - h \alpha W) w_j = w_{j-1}$ (equivalently $w_j = (I - h \alpha W)^{-1} w_{j-1}$). Theorem
  `singlyTase_naive_forward_recursion_ne` witnesses that the literal uninverted recursion disagrees
  with $T_2 v$ on $d = 1$ with $\alpha = 1$, $h = 1$, $W = -1$, $v = 1$, and $\beta = (2, -1)$,
  while `mulVec_singlyTasePowers_zero`, `mulVec_singlyTasePowers_succ`, and
  `singlyTaseOperator_mulVec_eq_sum_singlyTasePowers` establish the intended backward-solve
  recursion used in the equivalence derivation (`lines 278–285`).
-/

@[expose] public section

open scoped BigOperators Matrix Matrix.Norms.Operator Topology

namespace Papers.arxiv_2407_01785

open NumericalAnalysis

/-! ### 1. Stabilized ODE Local Order $\min(p, q)$ -/

section StabilizedOrder

private lemma isBigO_pow_le {m k : ℕ} (hmk : m ≤ k) :
    (fun h : ℝ ↦ h ^ k) =O[𝓝 0] (fun h : ℝ ↦ h ^ m) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one] with h hh
  have habs : |h| ≤ 1 := by simpa [Metric.mem_closedBall, Real.dist_eq] using hh
  simp only [one_mul, Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_of_le_one (abs_nonneg h) habs hmk

private lemma explicitStagesNonauto_eq_filter_sum {s : ℕ} {E : Type*} [AddCommMonoid E]
    [Module ℝ E] {rk : ButcherTableau s} (hrk : rk.IsExplicit) (f : ℝ → E → E) (t₀ h : ℝ)
    (y₀ : E) (i : Fin s) :
    rk.explicitStagesNonauto f t₀ h y₀ i =
      y₀ + h • ∑ j ∈ Finset.univ.filter (· < i),
        rk.matrix i j • f (t₀ + h * rk.nodes j) (rk.explicitStagesNonauto f t₀ h y₀ j) := by
  have hsol := (rk.isStageSolutionNonauto_iff_forall.mp
    (rk.isStageSolutionNonauto_explicitStagesNonauto hrk f t₀ h y₀) i).symm
  rw [hsol, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· < i)]
  have hzero : (∑ j ∈ Finset.univ.filter (fun j ↦ ¬ j < i),
      rk.matrix i j • f (t₀ + h * rk.nodes j) (rk.explicitStagesNonauto f t₀ h y₀ j)) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [ButcherTableau.isExplicit_iff.mp hrk i j (le_of_not_gt (Finset.mem_filter.mp hj).2),
        zero_smul]
  rw [hzero, add_zero]

private lemma mem_closedBall_prod_of_le {E : Type*} [SeminormedAddCommGroup E] {t t₀ : ℝ}
    {u u₀ : E} (ht : |t - t₀| ≤ 1) (hu : ‖u - u₀‖ ≤ 1) :
    (t, u) ∈ Metric.closedBall (t₀, u₀) 1 := by
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, dist_eq_norm]; exact ⟨ht, hu⟩

private lemma explicitStagesNonauto_mem_closedBall {s : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {rk : ButcherTableau s} (hrk : rk.IsExplicit) {G : ℝ → E → E}
    {t₀ h K : ℝ} {u₀ : E} (hK : 0 ≤ K) (ht : ∀ j : Fin s, |t₀ + h * rk.nodes j - t₀| ≤ 1)
    (hG : ∀ t u, (t, u) ∈ Metric.closedBall (t₀, u₀) 1 → ‖G t u‖ ≤ K)
    (hh : |h| * (rk.rowSumNorm * K) ≤ 1) (i : Fin s) :
    (t₀ + h * rk.nodes i, rk.explicitStagesNonauto G t₀ h u₀ i) ∈ Metric.closedBall (t₀, u₀) 1 := by
  suffices hrec : ∀ m : ℕ, ∀ j : Fin s, j.1 = m → ‖rk.explicitStagesNonauto G t₀ h u₀ j - u₀‖ ≤ 1
    from mem_closedBall_prod_of_le (ht i) (hrec i.1 i rfl)
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro j hj
    rw [explicitStagesNonauto_eq_filter_sum hrk G t₀ h u₀ j, add_sub_cancel_left,
      norm_smul, Real.norm_eq_abs]
    have hterm : ∀ k ∈ Finset.univ.filter (· < j),
        ‖rk.matrix j k • G (t₀ + h * rk.nodes k) (rk.explicitStagesNonauto G t₀ h u₀ k)‖ ≤
        |rk.matrix j k| * K := fun k hk ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hG _ _ (mem_closedBall_prod_of_le (ht k)
        (ih k.1 (hj ▸ Fin.lt_def.mp (Finset.mem_filter.mp hk).2) k rfl))) (abs_nonneg _)
    have hsum : ‖∑ k ∈ Finset.univ.filter (· < j),
        rk.matrix j k • G (t₀ + h * rk.nodes k) (rk.explicitStagesNonauto G t₀ h u₀ k)‖ ≤
        rk.rowSumNorm * K :=
      (norm_sum_le _ _).trans <| (Finset.sum_le_sum hterm).trans <|
        (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) hK).trans <|
        (Finset.sum_mul _ _ _).symm.trans_le <|
        mul_le_mul_of_nonneg_right (rk.sum_abs_matrix_le_rowSumNorm j) hK
    exact (mul_le_mul_of_nonneg_left hsum (abs_nonneg h)).trans hh

variable {s : ℕ} {n : Type*} [Fintype n] [DecidableEq n]

/-- Perturbation bound between an explicit Runge–Kutta step on the TASE-stabilized system
`U' = T(h) F(t, U)` and on the unstabilized system `Y' = F(t, Y)`: if `F` is `C¹` and
`T(h) - I = O(h^q)` as `h → 0`, the single-step discrepancy is `O(h^{q + 1})`. -/
theorem explicitStepNonauto_stabilizedField_sub_isBigO {q : ℕ} {rk : ButcherTableau s}
    (hrk : rk.IsExplicit) {F : ℝ → (n → ℝ) → (n → ℝ)} (hF : ContDiff ℝ 1 (Function.uncurry F))
    {T : ℝ → Matrix n n ℝ} (hT : (fun h ↦ T h - 1) =O[𝓝 0] (fun h ↦ h ^ q))
    (Y : ℝ → (n → ℝ)) (t₀ : ℝ) :
    (fun h ↦ rk.explicitStepNonauto (stabilizedField T F h) t₀ h (Y t₀) -
      rk.explicitStepNonauto F t₀ h (Y t₀)) =O[𝓝 0] (fun h ↦ h ^ (q + 1)) := by
  let u₀ : n → ℝ := Y t₀
  let S : Set (ℝ × (n → ℝ)) := Metric.closedBall (t₀, u₀) 1
  obtain ⟨L, hLip⟩ := hF.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (t₀, u₀) 1) (isCompact_closedBall (t₀, u₀) 1)
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (t₀, u₀) 1).exists_bound_of_continuousOn
    hF.continuous.continuousOn
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
  have hF_bound : ∀ t u, (t, u) ∈ S → ‖F t u‖ ≤ M := fun t u htu ↦
    (hM₀ (t, u) htu).trans (le_max_left M₀ 0)
  have hT_zero : (fun h ↦ T h - 1) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
    simpa only [pow_zero] using hT.trans (isBigO_pow_le (Nat.zero_le q))
  obtain ⟨C₀, hC₀_pos, hT_ev⟩ := Asymptotics.isBigO_iff'.mp hT_zero
  let C_T : ℝ := C₀ + ‖(1 : Matrix n n ℝ)‖ + 1
  have hC_T_pos : 0 < C_T := by have := norm_nonneg (1 : Matrix n n ℝ); positivity
  let U : ℝ → Fin s → (n → ℝ) := fun h ↦ rk.explicitStagesNonauto (stabilizedField T F h) t₀ h u₀
  let V : ℝ → Fin s → (n → ℝ) := fun h ↦ rk.explicitStagesNonauto F t₀ h u₀
  have ht_ev : ∀ᶠ h : ℝ in 𝓝 0, ∀ j : Fin s, |t₀ + h * rk.nodes j - t₀| ≤ 1 := by
    refine Filter.eventually_all.mpr fun j ↦ ?_
    have hc : Continuous fun h : ℝ ↦ |t₀ + h * rk.nodes j - t₀| := by fun_prop
    have h0 : |t₀ + (0 : ℝ) * rk.nodes j - t₀| = 0 := by simp
    exact (h0 ▸ (hc.continuousAt (x := 0)).tendsto).eventually (Iic_mem_nhds zero_lt_one)
  have hdom1_ev : ∀ᶠ h : ℝ in 𝓝 0, |h| * (rk.rowSumNorm * (C_T * M)) ≤ 1 := by
    have hc : Continuous fun h : ℝ ↦ |h| * (rk.rowSumNorm * (C_T * M)) := by fun_prop
    have h0 : |(0 : ℝ)| * (rk.rowSumNorm * (C_T * M)) = 0 := by simp
    exact (h0 ▸ (hc.continuousAt (x := 0)).tendsto).eventually (Iic_mem_nhds zero_lt_one)
  have hdom2_ev : ∀ᶠ h : ℝ in 𝓝 0, |h| * (rk.rowSumNorm * M) ≤ 1 := by
    have hc : Continuous fun h : ℝ ↦ |h| * (rk.rowSumNorm * M) := by fun_prop
    have h0 : |(0 : ℝ)| * (rk.rowSumNorm * M) = 0 := by simp
    exact (h0 ▸ (hc.continuousAt (x := 0)).tendsto).eventually (Iic_mem_nhds zero_lt_one)
  have hmem_S : ∀ᶠ h : ℝ in 𝓝 0, ∀ i : Fin s,
      (t₀ + h * rk.nodes i, U h i) ∈ S ∧ (t₀ + h * rk.nodes i, V h i) ∈ S := by
    filter_upwards [ht_ev, hdom1_ev, hdom2_ev, hT_ev] with h ht_b hdom1 hdom2 hTh i
    have hTh1 : ‖T h‖ ≤ C_T := by
      have htri : ‖T h‖ ≤ ‖T h - 1‖ + ‖(1 : Matrix n n ℝ)‖ := by
        simpa using norm_add_le (T h - 1) (1 : Matrix n n ℝ)
      simp only [norm_one, mul_one] at hTh; linarith
    refine ⟨explicitStagesNonauto_mem_closedBall hrk (by positivity) ht_b (fun t u htu ↦ ?_)
        hdom1 i, explicitStagesNonauto_mem_closedBall hrk hM_nonneg ht_b hF_bound hdom2 i⟩
    rw [stabilizedField_apply]
    exact (Matrix.linfty_opNorm_mulVec _ _).trans
      (mul_le_mul hTh1 (hF_bound _ _ htu) (norm_nonneg _) hC_T_pos.le)
  let Δ : Fin s → ℝ → (n → ℝ) := fun i h ↦
    stabilizedField T F h (t₀ + h * rk.nodes i) (U h i) - F (t₀ + h * rk.nodes i) (V h i)
  have hΔ_bigO : ∀ i : Fin s, Δ i =O[𝓝 0] (fun h ↦ h ^ q) := by
    suffices hrec : ∀ m : ℕ, ∀ i : Fin s, i.1 = m → Δ i =O[𝓝 0] (fun h ↦ h ^ q) from
      fun i ↦ hrec i.1 i rfl
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro i hi
      have hUV_diff : (fun h ↦ U h i - V h i) =O[𝓝 0] (fun h ↦ h ^ q) := by
        have hsum_O : (fun h ↦ ∑ j ∈ Finset.univ.filter (· < i), rk.matrix i j • Δ j h) =O[𝓝 0]
            (fun h ↦ h ^ q) := by
          refine (Asymptotics.IsBigO.sum (s := Finset.univ.filter (· < i)) fun j hj ↦
            (ih j.1 (hi ▸ Fin.lt_def.mp (Finset.mem_filter.mp hj).2) j rfl).const_smul_left
              (rk.matrix i j)).congr' ?_ Filter.EventuallyEq.rfl
          filter_upwards with h; simp
        have hpow_O : (fun h : ℝ ↦ h * h ^ q) =O[𝓝 0] (fun h : ℝ ↦ h ^ q) := by
          simpa only [pow_succ'] using isBigO_pow_le (Nat.le_succ q)
        refine (((Asymptotics.isBigO_refl (fun h : ℝ ↦ h) (𝓝 0)).smul hsum_O).trans hpow_O).congr'
          ?_ Filter.EventuallyEq.rfl
        filter_upwards with h
        dsimp only [U, V, Δ]
        rw [explicitStagesNonauto_eq_filter_sum hrk (stabilizedField T F h) t₀ h u₀ i,
          explicitStagesNonauto_eq_filter_sum hrk F t₀ h u₀ i,
          add_sub_add_left_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib]
        simp_rw [← smul_sub]
      have hterm1 : (fun h ↦ (T h - 1) *ᵥ F (t₀ + h * rk.nodes i) (U h i)) =O[𝓝 0]
          (fun h ↦ h ^ q) := by
        obtain ⟨C₁, hC₁_pos, hC₁⟩ := Asymptotics.isBigO_iff'.mp hT
        refine Asymptotics.IsBigO.of_bound (C₁ * M) ?_
        filter_upwards [hC₁, hmem_S] with h hh hS
        exact (Matrix.linfty_opNorm_mulVec _ _).trans <|
          (mul_le_mul hh (hF_bound _ _ (hS i).1) (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have hterm2 : (fun h ↦ F (t₀ + h * rk.nodes i) (U h i) -
          F (t₀ + h * rk.nodes i) (V h i)) =O[𝓝 0] (fun h ↦ h ^ q) := by
        obtain ⟨C₂, _, hC₂⟩ := Asymptotics.isBigO_iff'.mp hUV_diff
        refine Asymptotics.IsBigO.of_bound ((L : ℝ) * C₂) ?_
        filter_upwards [hC₂, hmem_S] with h hh hS
        have hlip_i := hLip.norm_sub_le (hS i).1 (hS i).2
        have hp : ‖(t₀ + h * rk.nodes i, U h i) - (t₀ + h * rk.nodes i, V h i)‖ =
            ‖U h i - V h i‖ := by simp [Prod.norm_def]
        exact (show ‖F _ (U h i) - F _ (V h i)‖ ≤ (L : ℝ) * ‖U h i - V h i‖ by
          simpa [Function.uncurry, hp] using hlip_i).trans <|
          (mul_le_mul_of_nonneg_left hh (NNReal.coe_nonneg L)).trans_eq (by ring)
      refine (hterm1.add hterm2).congr' ?_ Filter.EventuallyEq.rfl
      filter_upwards with h; dsimp only [Δ]
      rw [stabilizedField_apply, Matrix.sub_mulVec, Matrix.one_mulVec, sub_add_sub_cancel]
  have hsum_Δ : (fun h ↦ ∑ i : Fin s, rk.weights i • Δ i h) =O[𝓝 0] (fun h ↦ h ^ q) := by
    refine (Asymptotics.IsBigO.sum (s := Finset.univ) fun i _ ↦
      (hΔ_bigO i).const_smul_left (rk.weights i)).congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards with h; simp
  refine ((Asymptotics.isBigO_refl (fun h : ℝ ↦ h) (𝓝 0)).smul hsum_Δ).congr' ?_ ?_
  · filter_upwards with h
    rw [rk.explicitStepNonauto_eq_add_smul, rk.explicitStepNonauto_eq_add_smul,
      add_sub_add_left_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib]
    simp_rw [← smul_sub]; rfl
  · filter_upwards with h; rw [smul_eq_mul, pow_succ']

/-- Local accuracy order `min(p, q)` of an explicit Runge–Kutta step on the TASE-stabilized system:
if the underlying explicit Runge–Kutta step has local error `O(h^{p + 1})` along `Y` and
`T(h) - I = O(h^q)`, then the stabilized step has local error `O(h^{min(p, q) + 1})`. -/
theorem explicitStepNonauto_stabilizedField_order_min {p q : ℕ} {rk : ButcherTableau s}
    (hrk : rk.IsExplicit) {F : ℝ → (n → ℝ) → (n → ℝ)} (hF : ContDiff ℝ 1 (Function.uncurry F))
    {T : ℝ → Matrix n n ℝ} {Y : ℝ → (n → ℝ)} {t₀ : ℝ}
    (hRK : (fun h ↦ rk.explicitStepNonauto F t₀ h (Y t₀) - Y (t₀ + h)) =O[𝓝 0]
      (fun h ↦ h ^ (p + 1)))
    (hT : (fun h ↦ T h - 1) =O[𝓝 0] (fun h ↦ h ^ q)) :
    (fun h ↦ rk.explicitStepNonauto (stabilizedField T F h) t₀ h (Y t₀) - Y (t₀ + h)) =O[𝓝 0]
      (fun h ↦ h ^ (min p q + 1)) := by
  have hpert := (explicitStepNonauto_stabilizedField_sub_isBigO hrk hF hT Y t₀).trans
    (isBigO_pow_le (Nat.add_le_add_right (Nat.min_le_right p q) 1))
  have hbase := hRK.trans (isBigO_pow_le (Nat.add_le_add_right (Nat.min_le_left p q) 1))
  refine (hpert.add hbase).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards with h; abel

end StabilizedOrder

/-! ### 2. Multi-Pole RKTASE and Canonical Singly-TASE Operators -/

section MultiPoleAndSinglyTase

private lemma geom_sum_mul_one_sub {R : Type*} [Ring R] (A : R) (p : ℕ) :
    (∑ k ∈ Finset.range p, A ^ k) * (1 - A) = 1 - A ^ p := by
  induction p with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, ← pow_succ]; abel

private lemma one_sub_mul_geom_sum {R : Type*} [Ring R] (A : R) (p : ℕ) :
    (1 - A) * (∑ k ∈ Finset.range p, A ^ k) = 1 - A ^ p := by
  induction p with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']; abel

private lemma norm_inv_one_sub_le {n : Type*} [Fintype n] [DecidableEq n] {B : Matrix n n ℝ}
    (hB : ‖B‖ ≤ 1 / 2) :
    IsUnit (1 - B).det ∧ ‖(1 - B)⁻¹‖ ≤ 2 * ‖(1 : Matrix n n ℝ)‖ := by
  have hu : IsUnit (1 - B).det := (Matrix.isUnit_iff_isUnit_det (1 - B)).mp
    (isUnit_one_sub_of_norm_lt_one_matrix (by linarith))
  have hid : (1 - B)⁻¹ = 1 + B * (1 - B)⁻¹ := by
    have hmul := Matrix.mul_nonsing_inv (1 - B) hu
    rw [sub_mul, one_mul] at hmul; exact eq_add_of_sub_eq hmul
  have hnorm : ‖(1 - B)⁻¹‖ ≤ ‖(1 : Matrix n n ℝ)‖ + (1 / 2) * ‖(1 : Matrix n n ℝ) * (1 - B)⁻¹‖ := by
    rw [one_mul]
    calc
      ‖(1 - B)⁻¹‖ = ‖1 + B * (1 - B)⁻¹‖ := by rw [← hid]
      _ ≤ ‖(1 : Matrix n n ℝ)‖ + ‖B * (1 - B)⁻¹‖ := norm_add_le _ _
      _ ≤ ‖(1 : Matrix n n ℝ)‖ + (1 / 2) * ‖(1 - B)⁻¹‖ := add_le_add le_rfl <|
        (Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
  rw [one_mul] at hnorm; exact ⟨hu, by linarith⟩

private lemma scalar_one_sub_smul_inv {c : ℝ} (hc : 1 - c ≠ 0) :
    (1 - c • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = (1 - c)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i; fin_cases j
  simp only [Matrix.sub_mul, Matrix.one_mul, smul_mul_smul_comm, mul_one, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
  linarith [mul_inv_cancel₀ hc, show (1 - c) * (1 - c)⁻¹ = (1 - c)⁻¹ - c * (1 - c)⁻¹ by ring]

private lemma coeff_eq_zero_of_sum_range_isBigO :
    ∀ {p : ℕ} {c : ℕ → ℝ},
      ((fun t : ℝ ↦ ∑ k ∈ Finset.range p, c k * t ^ k) =O[𝓝 0] (fun t : ℝ ↦ t ^ p)) →
      ∀ k < p, c k = 0
  | 0, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | m + 1, c, hO, k, hk => by
    let S : ℝ → ℝ := fun t ↦ ∑ l ∈ Finset.range m, c (l + 1) * t ^ l
    have hsplit : ∀ t : ℝ, (∑ l ∈ Finset.range (m + 1), c l * t ^ l) = c 0 + t * S t := fun t ↦ by
      simp only [Finset.sum_range_succ', pow_zero, mul_one]
      rw [add_comm _ (c 0), Finset.mul_sum]; refine congrArg (c 0 + ·) ?_
      refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [pow_succ']; ring
    have hc0 : c 0 = 0 := by
      have hpow_c : Continuous fun t : ℝ ↦ t ^ (m + 1) := by fun_prop
      have hc_cont : Continuous fun t : ℝ ↦ ∑ l ∈ Finset.range (m + 1), c l * t ^ l := by fun_prop
      have ht_O := hO.trans_tendsto (by simpa [zero_pow (Nat.succ_ne_zero m)] using
        (hpow_c.continuousAt (x := 0)).tendsto)
      have ht_c : Filter.Tendsto (fun t : ℝ ↦ ∑ l ∈ Finset.range (m + 1), c l * t ^ l)
          (𝓝 0) (𝓝 (c 0)) := by simpa [hsplit 0] using (hc_cont.continuousAt (x := 0)).tendsto
      exact tendsto_nhds_unique ht_c ht_O
    rcases k with _ | k'
    · exact hc0
    · have hS_O : S =O[𝓝 0] (fun t : ℝ ↦ t ^ m) := by
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · refine Asymptotics.IsBigO.of_bound 0 ?_; filter_upwards with t; simp [S]
        · obtain ⟨C, _, hC⟩ := Asymptotics.isBigO_iff'.mp hO
          refine Asymptotics.IsBigO.of_bound C ?_
          filter_upwards [hC] with t ht
          have hSt_ne : ∀ s : ℝ, s ≠ 0 → ‖∑ l ∈ Finset.range (m + 1), c l * s ^ l‖ ≤
              C * ‖s ^ (m + 1)‖ → |S s| ≤ C * |s| ^ m := fun s hs0 hs ↦ by
            rw [hsplit s, hc0, zero_add, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow,
              pow_succ'] at hs
            exact le_of_mul_le_mul_left (hs.trans_eq (by ring)) (abs_pos.mpr hs0)
          rcases eq_or_ne t 0 with rfl | ht0
          · have h0' : ∀ᶠ s : ℝ in 𝓝[≠] 0, |S s| ≤ C * |s| ^ m := by
              filter_upwards [nhdsWithin_le_nhds hC, self_mem_nhdsWithin] with s hs hs0
              exact hSt_ne s hs0 hs
            have hcS : Continuous fun s : ℝ ↦ |S s| := by dsimp only [S]; fun_prop
            have hcpow : Continuous fun s : ℝ ↦ C * |s| ^ m := by fun_prop
            have ht1 : Filter.Tendsto (fun s : ℝ ↦ |S s|) (𝓝[≠] 0) (𝓝 |S 0|) :=
              (hcS.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
            have hval : C * |(0 : ℝ)| ^ m = 0 := by simp [zero_pow hm.ne']
            have ht2 : Filter.Tendsto (fun s : ℝ ↦ C * |s| ^ m) (𝓝[≠] 0) (𝓝 0) :=
              (hval ▸ (hcpow.continuousAt (x := 0)).tendsto).mono_left nhdsWithin_le_nhds
            have hS0 : S 0 = 0 := abs_eq_zero.mp
              (le_antisymm (le_of_tendsto_of_tendsto ht1 ht2 h0') (abs_nonneg _))
            simp [hS0, zero_pow hm.ne']
          · simpa [Real.norm_eq_abs, abs_pow] using hSt_ne t ht0 ht
      exact coeff_eq_zero_of_sum_range_isBigO hS_O k' (Nat.lt_of_succ_lt_succ hk)

/-- Equal poles `α_j = α₀ ≠ 0` in the multi-pole RKTASE operator `rktaseOperator` are incompatible
with order `p ≥ 2` even on `1 × 1` matrices. -/
theorem not_exists_rktaseOperator_const_pole_isBigO {p : ℕ} (hp : 2 ≤ p) {α₀ : ℝ}
    (hα₀ : α₀ ≠ 0) :
    ¬ ∃ β : Fin p → ℝ,
      (fun h ↦ rktaseOperator p (fun _ ↦ α₀) β (1 : Matrix (Fin 1) (Fin 1) ℝ) h - 1) =O[𝓝 0]
        (fun h ↦ h ^ p) := by
  rintro ⟨β, hβ⟩
  obtain ⟨C, _, hC⟩ := Asymptotics.isBigO_iff'.mp (hβ.trans (isBigO_pow_le hp))
  let S : ℝ := ∑ j : Fin p, β j
  have hsmall : ∀ᶠ h : ℝ in 𝓝 0, |h * α₀| ≤ 1 / 2 := by
    have hc : Continuous fun h : ℝ ↦ |h * α₀| := by fun_prop
    have h0 : |(0 : ℝ) * α₀| = 0 := by simp
    exact (h0 ▸ (hc.continuousAt (x := 0)).tendsto).eventually
      (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  let c : ℕ → ℝ := fun k ↦ if k = 0 then S - 1 else α₀
  have hc_O : (fun h : ℝ ↦ ∑ k ∈ Finset.range 2, c k * h ^ k) =O[𝓝 0] (fun h ↦ h ^ 2) := by
    refine Asymptotics.IsBigO.of_bound (2 * C) ?_
    filter_upwards [hC, hsmall] with h hh hαh
    have hne : 1 - h * α₀ ≠ 0 := fun heq ↦ by
      have : |h * α₀| = 1 := by rw [show h * α₀ = 1 by linarith, abs_one]
      linarith
    have hentry : (rktaseOperator p (fun _ ↦ α₀) β (1 : Matrix (Fin 1) (Fin 1) ℝ) h - 1) 0 0 =
        S * (1 - h * α₀)⁻¹ - 1 := by
      rw [Matrix.sub_apply, rktaseOperator_def, scalar_one_sub_smul_inv hne]
      simp [S, Matrix.sum_apply, Finset.sum_mul]
    have hle00 : |S * (1 - h * α₀)⁻¹ - 1| ≤ C * ‖h ^ 2‖ := by
      have h1 := Matrix.norm_apply_le_linfty_opNorm
        (rktaseOperator p (fun _ ↦ α₀) β (1 : Matrix (Fin 1) (Fin 1) ℝ) h - 1) 0 0
      rw [hentry, Real.norm_eq_abs] at h1; exact h1.trans hh
    have h1m : |1 - h * α₀| ≤ 2 := by
      have := abs_sub_le (1 : ℝ) 0 (h * α₀)
      simp only [sub_zero, abs_one, zero_sub, abs_neg] at this; linarith
    have hsum_eq : ∑ k ∈ Finset.range 2, c k * h ^ k = (S * (1 - h * α₀)⁻¹ - 1) * (1 - h * α₀) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, c,
        ↓reduceIte, Nat.one_ne_zero]
      have := inv_mul_cancel₀ hne; linear_combination -S * this
    rw [hsum_eq, Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul hle00 h1m (abs_nonneg _) (by positivity)).trans_eq (by ring)
  exact hα₀ (by simpa [c] using coeff_eq_zero_of_sum_range_isBigO hc_O 1 (by omega))

/-- For pairwise distinct poles `α : Fin p → ℝ`, there exists a unique weight vector `β : Fin p → ℝ`
solving the `p` Vandermonde order equations `∑_j β_j α_j^k = δ_{k,0}` (`k = 0, ..., p - 1`). -/
theorem existsUnique_rktase_beta {p : ℕ} {α : Fin p → ℝ} (hα : Function.Injective α) :
    ∃! β : Fin p → ℝ,
      ∀ k : Fin p, (∑ j : Fin p, β j * (α j) ^ k.1) = if k.1 = 0 then 1 else 0 := by
  let V : Matrix (Fin p) (Fin p) ℝ := (Matrix.vandermonde α)ᵀ
  let rhs : Fin p → ℝ := fun k ↦ if k.1 = 0 then 1 else 0
  have hdet : IsUnit V.det := isUnit_iff_ne_zero.mpr
    (by rw [Matrix.det_transpose]; exact Matrix.det_vandermonde_ne_zero_iff.mpr hα)
  have hiff : ∀ β : Fin p → ℝ,
      (∀ k : Fin p, (∑ j : Fin p, β j * (α j) ^ k.1) = rhs k) ↔ V *ᵥ β = rhs := fun β ↦ by
    rw [funext_iff]; refine forall_congr' fun k ↦ ?_; simp [V, Matrix.mulVec, dotProduct, mul_comm]
  refine ⟨V⁻¹ *ᵥ rhs, ?_, fun β hβ ↦ ?_⟩
  · dsimp only; rw [hiff, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  · rw [← Matrix.one_mulVec β, ← Matrix.nonsing_inv_mul _ hdet, ← Matrix.mulVec_mulVec,
      (hiff β).mp hβ]

/-- Whenever `β : Fin p → ℝ` satisfies the `p` Vandermonde moment equations for `α : Fin p → ℝ`,
the multi-pole RKTASE operator satisfies `rktaseOperator p α β W h - I = O(h^p)` as `h → 0` for
every matrix `W : Matrix n n ℝ`. -/
theorem rktaseOperator_isBigO_of_vandermonde {p : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    {α β : Fin p → ℝ}
    (hβ : ∀ k : Fin p, (∑ j : Fin p, β j * (α j) ^ k.1) = if k.1 = 0 then 1 else 0)
    (W : Matrix n n ℝ) :
    (fun h ↦ rktaseOperator p α β W h - 1) =O[𝓝 0] (fun h ↦ h ^ p) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · refine Asymptotics.IsBigO.of_bound ‖(1 : Matrix n n ℝ)‖ ?_
    filter_upwards with h; simp [rktaseOperator_def]
  · have hsmall : ∀ᶠ h : ℝ in 𝓝 0, ∀ j : Fin p, ‖(h * α j) • W‖ ≤ 1 / 2 := by
      refine Filter.eventually_all.mpr fun j ↦ ?_
      have hc : Continuous fun h : ℝ ↦ ‖(h * α j) • W‖ := by fun_prop
      have h0 : ‖((0 : ℝ) * α j) • W‖ = 0 := by simp
      exact (h0 ▸ (hc.continuousAt (x := 0)).tendsto).eventually
        (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    let C : ℝ := ∑ j : Fin p, |β j * (α j) ^ p| * (‖W ^ p‖ * (2 * ‖(1 : Matrix n n ℝ)‖))
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [hsmall] with h hh
    have hdecomp : ∀ j : Fin p, (1 - (h * α j) • W)⁻¹ =
        (∑ k : Fin p, ((h * α j) ^ k.1) • W ^ k.1) +
          ((h * α j) ^ p) • (W ^ p * (1 - (h * α j) • W)⁻¹) := fun j ↦ by
      obtain ⟨hu, _⟩ := norm_inv_one_sub_le (hh j)
      let A : Matrix n n ℝ := (h * α j) • W
      have hgeom := congrArg (· * (1 - A)⁻¹) (geom_sum_mul_one_sub A p)
      rw [mul_assoc, Matrix.mul_nonsing_inv _ hu, mul_one, sub_mul, one_mul] at hgeom
      have hinv : (1 - A)⁻¹ = (∑ k ∈ Finset.range p, A ^ k) + A ^ p * (1 - A)⁻¹ :=
        eq_add_of_sub_eq hgeom.symm
      conv_lhs => rw [hinv]
      rw [← Fin.sum_univ_eq_sum_range]; simp_rw [A, smul_pow, smul_mul_assoc]
    have hsum1 : (∑ j : Fin p, β j • ∑ k : Fin p, ((h * α j) ^ k.1) • W ^ k.1) = 1 := by
      simp_rw [Finset.smul_sum, smul_smul, mul_pow]; rw [Finset.sum_comm]
      have hinner : ∀ k : Fin p,
          (∑ j : Fin p, (β j * (h ^ k.1 * (α j) ^ k.1)) • W ^ k.1) =
            (h ^ k.1 * ∑ j : Fin p, β j * (α j) ^ k.1) • W ^ k.1 := fun k ↦ by
        rw [← Finset.sum_smul, Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
      simp_rw [hinner, hβ]; rw [Finset.sum_eq_single (⟨0, hp⟩ : Fin p)]
      · simp
      · intro k _ hk; simp [show k.1 ≠ 0 from fun h0 ↦ hk (Fin.ext h0)]
      · intro hmem; exact absurd (Finset.mem_univ (⟨0, hp⟩ : Fin p)) hmem
    have hrem : rktaseOperator p α β W h - 1 =
        h ^ p • ∑ j : Fin p, (β j * (α j) ^ p) • (W ^ p * (1 - (h * α j) • W)⁻¹) := by
      have hexp : rktaseOperator p α β W h =
          (∑ j : Fin p, β j • ∑ k : Fin p, ((h * α j) ^ k.1) • W ^ k.1) +
            ∑ j : Fin p, β j • (((h * α j) ^ p) • (W ^ p * (1 - (h * α j) • W)⁻¹)) := by
        rw [rktaseOperator_def, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [← smul_add, ← hdecomp j]
      rw [hexp, hsum1, add_sub_cancel_left, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [smul_smul, smul_smul, mul_pow]; congr 1; ring
    rw [hrem, norm_smul, Real.norm_eq_abs, mul_comm]
    refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
      (by simp)
    obtain ⟨_, hinv_le⟩ := norm_inv_one_sub_le (hh j)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      ((Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left hinv_le (norm_nonneg _)))
      (abs_nonneg _)

/-- Canonical order-`p` Singly-TASE binomial coefficients
`β_j = (-1)^j * Nat.choose p (j + 1)` (`j = 0, ..., p - 1`). -/
def canonicalSinglyTaseBeta (p : ℕ) : Fin p → ℝ :=
  fun j ↦ (-1 : ℝ) ^ j.1 * (Nat.choose p (j.1 + 1) : ℝ)

lemma canonicalSinglyTaseBeta_def (p : ℕ) :
    canonicalSinglyTaseBeta p = fun j ↦ (-1 : ℝ) ^ j.1 * (Nat.choose p (j.1 + 1) : ℝ) := rfl

@[simp, grind =] lemma canonicalSinglyTaseBeta_apply (p : ℕ) (j : Fin p) :
    canonicalSinglyTaseBeta p j = (-1 : ℝ) ^ j.1 * (Nat.choose p (j.1 + 1) : ℝ) := rfl

/-- Exact algebraic remainder identity for the canonical order-`p` Singly-TASE operator:
whenever `I - (h * α) • W` is nonsingular,
`I - T_p(h) = (-(h * α))^p • (W * (I - (h * α) • W)⁻¹)^p`. -/
theorem one_sub_singlyTaseOperator_canonical {n : Type*} [Fintype n] [DecidableEq n] (p : ℕ)
    (α : ℝ) (W : Matrix n n ℝ) (h : ℝ) (hu : IsUnit (1 - (h * α) • W).det) :
    1 - singlyTaseOperator p α (canonicalSinglyTaseBeta p) W h =
      (-(h * α)) ^ p • ((W * (1 - (h * α) • W)⁻¹) ^ p) := by
  let U : Matrix n n ℝ := (1 - (h * α) • W)⁻¹
  have h1mU : 1 - U = (-(h * α)) • (W * U) := by
    have hmul : (1 - (h * α) • W) * U = 1 := Matrix.mul_nonsing_inv _ hu
    rw [sub_mul, one_mul, smul_mul_assoc] at hmul
    rw [← hmul, neg_smul]; abel
  suffices hpow_lhs : (1 - U) ^ p = 1 - singlyTaseOperator p α (canonicalSinglyTaseBeta p) W h by
    rw [← hpow_lhs, h1mU, smul_pow]
  rw [sub_eq_neg_add 1 U, (Commute.one_right (-U)).add_pow p, Finset.sum_range_succ']
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one]
  rw [add_comm _ 1, singlyTaseOperator_def, sub_eq_add_neg, ← Finset.sum_neg_distrib,
    ← Fin.sum_univ_eq_sum_range]
  refine congrArg ((1 : Matrix n n ℝ) + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [canonicalSinglyTaseBeta_apply]
  have hneg_pow : (-U) ^ (j.1 + 1) = -(((-1 : ℝ) ^ j.1) • U ^ (j.1 + 1)) := by
    rw [show -U = (-1 : ℝ) • U from (neg_one_smul ℝ U).symm, smul_pow, pow_succ, mul_neg, mul_one,
      neg_smul]
  have hcast : ∀ m : ℕ, (m : Matrix n n ℝ) = (m : ℝ) • (1 : Matrix n n ℝ) := fun m ↦ by
    induction m with | zero => simp | succ k ih => push_cast; rw [ih, add_smul, one_smul]
  rw [hneg_pow, neg_mul, hcast, mul_smul_comm, mul_one, smul_smul, mul_comm]

/-- For every matrix `W : Matrix n n ℝ`, the canonical Singly-TASE operator has approximation order
`p`: `singlyTaseOperator p α (canonicalSinglyTaseBeta p) W h - I = O(h^p)` as `h → 0`. -/
theorem singlyTaseOperator_canonical_isBigO {n : Type*} [Fintype n] [DecidableEq n] (p : ℕ)
    (α : ℝ) (W : Matrix n n ℝ) :
    (fun h ↦ singlyTaseOperator p α (canonicalSinglyTaseBeta p) W h - 1) =O[𝓝 0]
      (fun h ↦ h ^ p) := by
  have hsmall : ∀ᶠ h : ℝ in 𝓝 0, ‖(h * α) • W‖ ≤ 1 / 2 := by
    have hc : Continuous fun h : ℝ ↦ ‖(h * α) • W‖ := by fun_prop
    have h0 : ‖((0 : ℝ) * α) • W‖ = 0 := by simp
    exact (h0 ▸ (hc.continuousAt (x := 0)).tendsto).eventually
      (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  let M_prod : ℝ := ‖W‖ * (2 * ‖(1 : Matrix n n ℝ)‖)
  let C : ℝ := |α| ^ p * (‖(1 : Matrix n n ℝ)‖ + M_prod ^ p)
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [hsmall] with h hh
  obtain ⟨hu, hinv⟩ := norm_inv_one_sub_le hh
  rw [show singlyTaseOperator p α (canonicalSinglyTaseBeta p) W h - 1 =
      -(1 - singlyTaseOperator p α (canonicalSinglyTaseBeta p) W h) by abel,
    one_sub_singlyTaseOperator_canonical p α W h hu, norm_neg, norm_smul,
    Real.norm_eq_abs, abs_pow, abs_neg, abs_mul, mul_pow]
  have hWU : ‖W * (1 - (h * α) • W)⁻¹‖ ≤ M_prod :=
    (Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left hinv (norm_nonneg W))
  have hpow_le : ‖(W * (1 - (h * α) • W)⁻¹) ^ p‖ ≤ ‖(1 : Matrix n n ℝ)‖ + M_prod ^ p := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp
    · linarith [(norm_pow_le' _ hp).trans (pow_le_pow_left₀ (norm_nonneg _) hWU p),
        norm_nonneg (1 : Matrix n n ℝ)]
  exact (mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans_eq
    (by simp [C, Real.norm_eq_abs]; ring)

/-- Uniqueness of the Singly-TASE coefficients: if `α ≠ 0` and
`singlyTaseOperator p α β 1 h - 1 = O(h^p)` on `1 × 1` matrices, then
`β = canonicalSinglyTaseBeta p`. -/
theorem eq_canonicalSinglyTaseBeta_of_isBigO {p : ℕ} {α : ℝ} (hα : α ≠ 0) {β : Fin p → ℝ}
    (hβ : (fun h ↦ singlyTaseOperator p α β (1 : Matrix (Fin 1) (Fin 1) ℝ) h - 1) =O[𝓝 0]
      (fun h ↦ h ^ p)) :
    β = canonicalSinglyTaseBeta p := by
  let δ : Fin p → ℝ := fun j ↦ β j - canonicalSinglyTaseBeta p j
  have hcan := singlyTaseOperator_canonical_isBigO p α (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hδ_O : (fun h ↦ singlyTaseOperator p α δ (1 : Matrix (Fin 1) (Fin 1) ℝ) h) =O[𝓝 0]
      (fun h ↦ h ^ p) := by
    refine (hβ.sub hcan).congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards with h
    rw [sub_sub_sub_cancel_right, singlyTaseOperator_def, singlyTaseOperator_def,
      singlyTaseOperator_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; simp [δ, sub_smul]
  let hOfT : ℝ → ℝ := fun t ↦ t / (α * (1 + t))
  have hh_cont : ContinuousAt hOfT 0 := ContinuousAt.div continuousAt_id
    (continuousAt_const.mul (continuousAt_const.add continuousAt_id)) (by simp [hα])
  have hh_tendsto : Filter.Tendsto hOfT (𝓝 0) (𝓝 0) := by simpa [hOfT] using hh_cont.tendsto
  have hh_O : hOfT =O[𝓝 0] (fun t : ℝ ↦ t) := by
    refine Asymptotics.IsBigO.of_bound (2 / |α|) ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    have habs : |t| ≤ 1 / 2 := by simpa [Metric.mem_closedBall, Real.dist_eq] using ht
    have h1t_abs : 1 / 2 ≤ |1 + t| := (le_abs_self _).trans' (by linarith [neg_abs_le t])
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_mul]
    exact (div_le_div_of_nonneg_left (abs_nonneg t) (mul_pos (abs_pos.mpr hα) (by norm_num))
      (mul_le_mul_of_nonneg_left h1t_abs (abs_nonneg α))).trans_eq (by field_simp)
  have hcomp_O := (hδ_O.comp_tendsto hh_tendsto).trans (hh_O.pow p)
  let c : ℕ → ℝ := fun k ↦ ∑ j : Fin p, δ j * (Nat.choose j.1 k : ℝ)
  have hc_sum : ∀ t : ℝ, (∑ j : Fin p, δ j * (1 + t) ^ j.1) =
      ∑ k ∈ Finset.range p, c k * t ^ k := fun t ↦ by
    have hpow : ∀ j : Fin p, (1 + t) ^ j.1 =
        ∑ k ∈ Finset.range p, (Nat.choose j.1 k : ℝ) * t ^ k := fun j ↦ by
      rw [add_comm 1 t, add_pow]; simp only [one_pow, mul_one]
      have hsub : (∑ k ∈ Finset.range (j.1 + 1), t ^ k * (Nat.choose j.1 k : ℝ)) =
          ∑ k ∈ Finset.range p, t ^ k * (Nat.choose j.1 k : ℝ) :=
        Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt j.2)) fun k _ hkj ↦ by
          simp [Nat.choose_eq_zero_of_lt
            (Nat.lt_of_succ_le (not_lt.mp (Finset.mem_range.not.mp hkj)))]
      rw [hsub]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    simp_rw [hpow, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  have hc_O : (fun t : ℝ ↦ ∑ k ∈ Finset.range p, c k * t ^ k) =O[𝓝 0] (fun t : ℝ ↦ t ^ p) := by
    obtain ⟨C, _, hC⟩ := Asymptotics.isBigO_iff'.mp hcomp_O
    refine Asymptotics.IsBigO.of_bound (2 * C) ?_
    filter_upwards [hC, Metric.closedBall_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with
      t ht hball
    have habs : |t| ≤ 1 / 2 := by simpa [Metric.mem_closedBall, Real.dist_eq] using hball
    have h1t_pos : 0 < 1 + t := by linarith [neg_abs_le t]
    have h1m : 1 - hOfT t * α = (1 + t)⁻¹ := by
      dsimp only [hOfT]; have := h1t_pos.ne'; field_simp; ring
    have hinv_mat : (1 - (hOfT t * α) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
        (1 + t) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [scalar_one_sub_smul_inv (by rw [h1m]; exact inv_ne_zero h1t_pos.ne'), h1m, inv_inv]
    have hentry : (singlyTaseOperator p α δ (1 : Matrix (Fin 1) (Fin 1) ℝ) (hOfT t)) 0 0 =
        (1 + t) * ∑ k ∈ Finset.range p, c k * t ^ k := by
      rw [← hc_sum t, singlyTaseOperator_def, hinv_mat, Finset.mul_sum]
      simp only [smul_pow, one_pow, smul_smul, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [pow_succ']; ring
    have hle00 : |(1 + t) * ∑ k ∈ Finset.range p, c k * t ^ k| ≤ C * ‖t ^ p‖ := by
      have h1 := Matrix.norm_apply_le_linfty_opNorm
        (singlyTaseOperator p α δ (1 : Matrix (Fin 1) (Fin 1) ℝ) (hOfT t)) 0 0
      rw [hentry, Real.norm_eq_abs] at h1; exact h1.trans ht
    rw [abs_mul, abs_of_pos h1t_pos] at hle00
    have h1t_half : 1 / 2 ≤ 1 + t := by linarith [neg_abs_le t]
    rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (∑ k ∈ Finset.range p, c k * t ^ k)]
  have hc_zero := coeff_eq_zero_of_sum_range_isBigO hc_O
  let P : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun k j ↦ (Nat.choose j.1 k.1 : ℝ)
  have hP_tri : P.IsUpperTriangular := fun k j hjk ↦ by
    have hlt : j.1 < k.1 := Fin.lt_def.mp hjk; simp [P, Nat.choose_eq_zero_of_lt hlt]
  have hP_unit : IsUnit P.det := by
    rw [Matrix.det_of_isUpperTriangular hP_tri]; simp [P, Nat.choose_self]
  have hPδ : P *ᵥ δ = 0 := by
    ext k; simpa [P, c, Matrix.mulVec, dotProduct, mul_comm] using hc_zero k.1 k.2
  have hδ0 : δ = 0 := by
    rw [← Matrix.one_mulVec δ, ← Matrix.nonsing_inv_mul _ hP_unit, ← Matrix.mulVec_mulVec, hPδ,
      Matrix.mulVec_zero]
  ext j; exact sub_eq_zero.mp (congrFun hδ0 j)

/-- If an `s`-stage, `p`-term MSRKTASE tableau `M` has `M.alpha ≠ 0` and every stage operator
`M.stageOperator i` achieves order `p` on `1 × 1` matrices, then
`M.beta i = canonicalSinglyTaseBeta p` for every stage `i` and `M` reduces to a stage-independent
Singly-RKTASE scheme (`M.IsSinglyRKTase`). -/
theorem ModifiedSinglyRKTaseTableau.isSinglyRKTase_of_stageOperator_order {s p : ℕ}
    {M : ModifiedSinglyRKTaseTableau s p} (hα : M.alpha ≠ 0)
    (hord : ∀ i : Fin s,
      (fun h ↦ M.stageOperator i (1 : Matrix (Fin 1) (Fin 1) ℝ) h - 1) =O[𝓝 0] (fun h ↦ h ^ p)) :
    (∀ i : Fin s, M.beta i = canonicalSinglyTaseBeta p) ∧ M.IsSinglyRKTase := by
  have hbeta : ∀ i : Fin s, M.beta i = canonicalSinglyTaseBeta p := fun i ↦
    eq_canonicalSinglyTaseBeta_of_isBigO hα (by simpa only [M.stageOperator_def] using hord i)
  exact ⟨hbeta, M.isSinglyRKTase_iff.mpr fun i₁ i₂ l ↦ by rw [hbeta i₁, hbeta i₂]⟩

end MultiPoleAndSinglyTase

/-! ### 3. Recursive Singly-TASE Power Evaluation and Discrepancy Witness -/

section SinglyTasePowers

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Auxiliary power sequence `w_j = ((I - (h * α) • W)⁻¹)^{j + 1} *ᵥ v` (`j : Fin r`) for
evaluating `singlyTaseOperator r α β W h *ᵥ v` via `r` sequential linear solves sharing the
single matrix `I - (h * α) • W`. -/
noncomputable def singlyTasePowers (r : ℕ) (α h : ℝ) (W : Matrix n n ℝ) (v : n → ℝ) :
    Fin r → (n → ℝ) :=
  fun j ↦ (((1 - (h * α) • W)⁻¹) ^ (j.1 + 1)) *ᵥ v

lemma singlyTasePowers_def (r : ℕ) (α h : ℝ) (W : Matrix n n ℝ) (v : n → ℝ) :
    singlyTasePowers r α h W v = fun j ↦ (((1 - (h * α) • W)⁻¹) ^ (j.1 + 1)) *ᵥ v := rfl

@[simp, grind =] lemma singlyTasePowers_apply (r : ℕ) (α h : ℝ) (W : Matrix n n ℝ) (v : n → ℝ)
    (j : Fin r) :
    singlyTasePowers r α h W v j = (((1 - (h * α) • W)⁻¹) ^ (j.1 + 1)) *ᵥ v := rfl

/-- Base linear system `(I - (h * α) • W) *ᵥ w_0 = v` satisfied by `singlyTasePowers`. -/
theorem mulVec_singlyTasePowers_zero {r : ℕ} (hr : 0 < r) (α h : ℝ) (W : Matrix n n ℝ)
    (v : n → ℝ) (hu : IsUnit (1 - (h * α) • W).det) :
    (1 - (h * α) • W) *ᵥ singlyTasePowers r α h W v ⟨0, hr⟩ = v := by
  rw [singlyTasePowers_apply, zero_add, pow_one, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]

/-- Backward-solve recurrence `(I - (h * α) • W) *ᵥ w_{j + 1} = w_j` satisfied by
`singlyTasePowers`. -/
theorem mulVec_singlyTasePowers_succ {r j : ℕ} (hj : j + 1 < r) (α h : ℝ) (W : Matrix n n ℝ)
    (v : n → ℝ) (hu : IsUnit (1 - (h * α) • W).det) :
    (1 - (h * α) • W) *ᵥ singlyTasePowers r α h W v ⟨j + 1, hj⟩ =
      singlyTasePowers r α h W v ⟨j, Nat.lt_of_succ_lt hj⟩ := by
  rw [singlyTasePowers_apply, singlyTasePowers_apply]
  simp only [pow_succ', ← Matrix.mulVec_mulVec]
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]

/-- Linear combination identity `singlyTaseOperator r α β W h *ᵥ v = ∑_j β_j • w_j`. -/
theorem singlyTaseOperator_mulVec_eq_sum_singlyTasePowers (r : ℕ) (α h : ℝ) (β : Fin r → ℝ)
    (W : Matrix n n ℝ) (v : n → ℝ) :
    singlyTaseOperator r α β W h *ᵥ v = ∑ j : Fin r, β j • singlyTasePowers r α h W v j := by
  rw [singlyTaseOperator_def, Matrix.sum_mulVec]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.smul_mulVec, singlyTasePowers_apply]

/-- Counterexample witnessing that the uninverted forward step `w₂ = (I - h α W) w₁` disagrees with
`singlyTaseOperator 2 α β W h *ᵥ v` on `Fin 1 → ℝ` for `α = 1`, `h = 1`, `W = -1`, `v = 1`, and
`β = (2, -1)`. -/
theorem singlyTase_naive_forward_recursion_ne :
    let α : ℝ := 1
    let h : ℝ := 1
    let W : Matrix (Fin 1) (Fin 1) ℝ := -1
    let v : Fin 1 → ℝ := 1
    let β : Fin 2 → ℝ := ![2, -1]
    let w₁ : Fin 1 → ℝ := (1 - (h * α) • W)⁻¹ *ᵥ v
    let w₂Naive : Fin 1 → ℝ := (1 - (h * α) • W) *ᵥ w₁
    β 0 • w₁ + β 1 • w₂Naive ≠ singlyTaseOperator 2 α β W h *ᵥ v := by
  intro α h W v β w₁ w₂Naive heq
  have hmat : 1 - (h * α) • W = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [α, h, W]; norm_num
  have hinv : (1 - (h * α) • W)⁻¹ = (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hmat]; refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i; fin_cases j; simp
  have heval := congrFun heq 0
  dsimp only [w₂Naive, w₁] at heval
  rw [singlyTaseOperator_def, Fin.sum_univ_two, hinv, hmat] at heval
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, smul_pow, one_pow, Matrix.one_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.val_zero, Fin.val_one, β, v] at heval
  norm_num [Pi.one_apply] at heval

end SinglyTasePowers

/-! ### 4. Stage Matrix Invertibility, Unique Solvability, and MSRKTASE ↔ Singly $W$ Equivalence -/

section Equivalence

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For every `α : ℝ` and `WMat : Matrix n n ℝ`, `I - (h * α) • WMat` is nonsingular for all
sufficiently small step sizes `h` (`∀ᶠ h in 𝓝 0`). -/
theorem eventually_isUnit_one_sub_smul_det (α : ℝ) (WMat : Matrix n n ℝ) :
    ∀ᶠ h : ℝ in 𝓝 0, IsUnit (1 - (h * α) • WMat).det := by
  obtain ⟨dt₀, hdt₀_pos, hdt₀⟩ := exists_pos_forall_isUnit_one_sub_smul α WMat
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hdt₀_pos] with h hh
  rw [mul_comm h α]
  exact (Matrix.isUnit_iff_isUnit_det _).mp
    (hdt₀ h (by simpa [Metric.mem_ball, Real.dist_eq] using hh))

/-- Dissipative unconditional stage-matrix invertibility: if `v ⬝ᵥ (WMat *ᵥ v) ≤ 0` for all
`v : n → ℝ` and `0 ≤ h`, `0 ≤ α`, then `I - (h * α) • WMat` is nonsingular. -/
theorem isUnit_one_sub_smul_det_of_nonpos_dotProduct {WMat : Matrix n n ℝ}
    (hdiss : ∀ v : n → ℝ, dotProduct v (WMat *ᵥ v) ≤ 0) {h α : ℝ} (hh : 0 ≤ h) (hα : 0 ≤ α) :
    IsUnit (1 - (h * α) • WMat).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro u w huw
  let v : n → ℝ := u - w
  have hv0 : (1 - (h * α) • WMat) *ᵥ v = 0 := by
    dsimp only [v]; rw [Matrix.mulVec_sub, huw, sub_self]
  have hdot : dotProduct v ((1 - (h * α) • WMat) *ᵥ v) = 0 := by rw [hv0, dotProduct_zero]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at hdot
  have hnonpos : (h * α) * dotProduct v (WMat *ᵥ v) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hh hα) (hdiss v)
  have hv_le : dotProduct v v ≤ 0 := by linarith
  have hsum_zero : dotProduct v v = 0 :=
    le_antisymm hv_le (Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (v k))
  ext k; exact sub_eq_zero.mp (mul_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ mul_self_nonneg (v m)).mp
      hsum_zero k (Finset.mem_univ k)))

namespace SinglyWTableau

variable {sHat : ℕ}

/-- Whenever `I - (h * W.alpha) • WMat` is nonsingular, the forward-substitution stage solver
`W.stages f WMat h y₀` satisfies `W.IsStageSol f WMat h y₀`. -/
theorem isStageSol_stages (W : SinglyWTableau sHat) (f : (n → ℝ) → (n → ℝ))
    (WMat : Matrix n n ℝ) (h : ℝ) (y₀ : n → ℝ) (hu : IsUnit (1 - (h * W.alpha) • WMat).det) :
    W.IsStageSol f WMat h y₀ (W.stages f WMat h y₀) := by
  rw [W.isStageSol_iff]; intro i; conv_lhs => rw [W.stages_apply]
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]

/-- Uniqueness of stage solutions for a singly $W$-method when `I - (h * W.alpha) • WMat` is
nonsingular: every `kHat` satisfying `W.IsStageSol` equals `W.stages`. -/
theorem eq_stages_of_isStageSol (W : SinglyWTableau sHat) {f : (n → ℝ) → (n → ℝ)}
    {WMat : Matrix n n ℝ} {h : ℝ} {y₀ : n → ℝ} {kHat : Fin sHat → (n → ℝ)}
    (hu : IsUnit (1 - (h * W.alpha) • WMat).det) (hk : W.IsStageSol f WMat h y₀ kHat) :
    kHat = W.stages f WMat h y₀ := by
  ext i c
  suffices hrec : ∀ m : ℕ, ∀ i : Fin sHat, i.1 = m → kHat i = W.stages f WMat h y₀ i from
    congrFun (hrec i.1 i rfl) c
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro i hi
    have hsolve : kHat i =
        (1 - (h * W.alpha) • WMat)⁻¹ *ᵥ ((1 - (h * W.alpha) • WMat) *ᵥ kHat i) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
    rw [hsolve, W.isStageSol_iff.mp hk i, W.stages_apply]
    have h1 : (∑ j ∈ Finset.univ.filter (· < i), W.aHat i j • kHat j) =
        ∑ j ∈ Finset.univ.filter (· < i), W.aHat i j • W.stages f WMat h y₀ j :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [ih j.1 (hi ▸ Fin.lt_def.mp (Finset.mem_filter.mp hj).2) j rfl]
    have h2 : (∑ j ∈ Finset.univ.filter (· < i), W.lMat i j • kHat j) =
        ∑ j ∈ Finset.univ.filter (· < i), W.lMat i j • W.stages f WMat h y₀ j :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [ih j.1 (hi ▸ Fin.lt_def.mp (Finset.mem_filter.mp hj).2) j rfl]
    rw [h1, h2]

/-- Existence and uniqueness (`∃!`) of stage solutions `W.IsStageSol f WMat h y₀` whenever
`I - (h * W.alpha) • WMat` is nonsingular. -/
theorem existsUnique_isStageSol (W : SinglyWTableau sHat) (f : (n → ℝ) → (n → ℝ))
    (WMat : Matrix n n ℝ) (h : ℝ) (y₀ : n → ℝ) (hu : IsUnit (1 - (h * W.alpha) • WMat).det) :
    ∃! kHat : Fin sHat → (n → ℝ), W.IsStageSol f WMat h y₀ kHat :=
  ⟨W.stages f WMat h y₀, W.isStageSol_stages f WMat h y₀ hu,
    fun _ hk ↦ W.eq_stages_of_isStageSol hu hk⟩

end SinglyWTableau

namespace ModifiedSinglyRKTaseTableau

variable {s r : ℕ}

/-- Exact substage representation of the `(s * r)`-stage singly $W$-method `M.toSinglyWTableau`:
at block `i : Fin s` and substage `l : Fin r`, `K̂_{r i + l}` equals `h` times
`((I - h α W)⁻¹)^{l+1}` applied to the `i`-th MSRKTASE stage evaluation vector. -/
theorem toSinglyWTableau_stages_stageSubIndex (M : ModifiedSinglyRKTaseTableau s r)
    (f : (n → ℝ) → (n → ℝ)) (WMat : Matrix n n ℝ) (h : ℝ) (y₀ : n → ℝ) (i : Fin s) (l : Fin r) :
    M.toSinglyWTableau.stages f WMat h y₀ (stageSubIndex i l) =
      h • ((((1 - (h * M.alpha) • WMat)⁻¹) ^ (l.1 + 1)) *ᵥ
        f (y₀ + h • ∑ j ∈ Finset.univ.filter (· < i),
          M.rk.matrix i j • M.stages f WMat h y₀ j)) := by
  let A : Matrix n n ℝ := 1 - (h * M.alpha) • WMat
  let U : Matrix n n ℝ := A⁻¹
  by_cases hu : IsUnit A.det
  · have hWU : ((h * M.alpha) • WMat) * U = U - 1 := by
      have hmul : A * U = 1 := Matrix.mul_nonsing_inv A hu
      dsimp only [A] at hmul; rw [sub_mul, one_mul] at hmul
      rw [← hmul]; abel
    suffices hblock : ∀ m : ℕ, ∀ i : Fin s, i.1 = m → ∀ l : Fin r,
        M.toSinglyWTableau.stages f WMat h y₀ (stageSubIndex i l) =
          h • ((U ^ (l.1 + 1)) *ᵥ f (y₀ + h • ∑ j ∈ Finset.univ.filter (· < i),
            M.rk.matrix i j • M.stages f WMat h y₀ j)) from hblock i.1 i rfl l
    intro m; induction m using Nat.strong_induction_on with
    | ind m ihOuter =>
      intro i hi
      let v_i : n → ℝ := f (y₀ + h • ∑ j ∈ Finset.univ.filter (· < i),
        M.rk.matrix i j • M.stages f WMat h y₀ j)
      have hprev_stage : ∀ j : Fin s, j < i →
          (∑ l' : Fin r, M.beta j l' •
            M.toSinglyWTableau.stages f WMat h y₀ (stageSubIndex j l')) =
            h • M.stages f WMat h y₀ j := fun j hji ↦ by
        simp_rw [ihOuter j.1 (hi ▸ Fin.lt_def.mp hji) j rfl, smul_comm _ h, ← Finset.smul_sum]
        congr 1; rw [M.stages_apply, M.stageOperator_def, singlyTaseOperator_def, Matrix.sum_mulVec]
        exact Finset.sum_congr rfl fun l' _ ↦ by rw [Matrix.smul_mulVec]
      suffices hsub : ∀ q : ℕ, ∀ l : Fin r, l.1 = q →
          M.toSinglyWTableau.stages f WMat h y₀ (stageSubIndex i l) =
            h • ((U ^ (l.1 + 1)) *ᵥ v_i) from fun l ↦ hsub l.1 l rfl
      intro q; induction q using Nat.strong_induction_on with
      | ind q ihInner =>
        intro l hl
        rw [SinglyWTableau.stages_apply, toSinglyWTableau_alpha]
        have haHat_sum : (∑ idx ∈ Finset.univ.filter (· < stageSubIndex i l),
            M.toSinglyWTableau.aHat (stageSubIndex i l) idx •
              M.toSinglyWTableau.stages f WMat h y₀ idx) =
            h • ∑ j ∈ Finset.univ.filter (· < i), M.rk.matrix i j • M.stages f WMat h y₀ j := by
          rw [Finset.sum_filter, sum_fin_mul_eq]
          have hblock_j : ∀ j : Fin s, (∑ l' : Fin r,
              if stageSubIndex j l' < stageSubIndex i l then
                M.toSinglyWTableau.aHat (stageSubIndex i l) (stageSubIndex j l') •
                  M.toSinglyWTableau.stages f WMat h y₀ (stageSubIndex j l') else 0) =
              if j < i then M.rk.matrix i j • (h • M.stages f WMat h y₀ j) else 0 := fun j ↦ by
            by_cases hji : j < i
            · have hterm : ∀ l' : Fin r, (if stageSubIndex j l' < stageSubIndex i l then
                  M.toSinglyWTableau.aHat (stageSubIndex i l) (stageSubIndex j l') •
                    M.toSinglyWTableau.stages f WMat h y₀ (stageSubIndex j l') else 0) =
                  M.rk.matrix i j • (M.beta j l' •
                    M.toSinglyWTableau.stages f WMat h y₀ (stageSubIndex j l')) := fun l' ↦ by
                simp [stageSubIndex_lt_iff.mpr (Or.inl hji), hji, mul_smul]
              simp_rw [hterm, ← Finset.smul_sum, hprev_stage j hji, ite_eq_left hji]
            · simp [hji]
          simp_rw [hblock_j, ← Finset.sum_filter, smul_comm _ h, ← Finset.smul_sum]
        have hlMat_sum : (∑ idx ∈ Finset.univ.filter (· < stageSubIndex i l),
            M.toSinglyWTableau.lMat (stageSubIndex i l) idx •
              M.toSinglyWTableau.stages f WMat h y₀ idx) =
            ∑ l' ∈ Finset.univ.filter (· < l), h • ((U ^ (l'.1 + 1)) *ᵥ v_i) := by
          rw [Finset.sum_filter, sum_fin_mul_eq, Finset.sum_eq_single i]
          · rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun l' _ ↦ ?_
            by_cases hl' : l' < l
            · simp only [ite_eq_left (stageSubIndex_lt_iff.mpr (Or.inr ⟨rfl, hl'⟩)),
                toSinglyWTableau_lMat_apply, stageBlockIdx_stageSubIndex, subStageIdx_stageSubIndex,
                ↓reduceIte, lowerOnesMatrix_apply, ite_eq_left hl', one_smul]
              exact ihInner l'.1 (hl ▸ Fin.lt_def.mp hl') l' rfl
            · simp [stageSubIndex_lt_iff, hl']
          · intro j _ hji; exact Finset.sum_eq_zero fun l' _ ↦ by simp [hji.symm]
          · intro hi_mem; exact absurd (Finset.mem_univ i) hi_mem
        have htele : (h * M.alpha) • (WMat *ᵥ ∑ l' ∈ Finset.univ.filter (· < l),
            h • ((U ^ (l'.1 + 1)) *ᵥ v_i)) = h • (((U ^ l.1 - 1) : Matrix n n ℝ) *ᵥ v_i) := by
          rw [Matrix.mulVec_sum, Finset.smul_sum]
          have hterm : ∀ l' ∈ Finset.univ.filter (· < l),
              (h * M.alpha) • (WMat *ᵥ (h • ((U ^ (l'.1 + 1)) *ᵥ v_i))) =
                h • (((U ^ (l'.1 + 1) - U ^ l'.1) : Matrix n n ℝ) *ᵥ v_i) := fun l' _ ↦ by
            rw [Matrix.mulVec_smul, smul_comm (h * M.alpha) h]; congr 1
            rw [← Matrix.smul_mulVec, Matrix.mulVec_mulVec, pow_succ', ← mul_assoc, hWU,
              sub_mul, one_mul]
          rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, ← Matrix.sum_mulVec]; congr 2
          have hbij : (∑ l' ∈ Finset.univ.filter (· < l), (U ^ (l'.1 + 1) - U ^ l'.1)) =
              ∑ k ∈ Finset.range l.1, (U ^ (k + 1) - U ^ k) :=
            Finset.sum_bij (fun l' _ ↦ l'.1)
              (fun _ hl' ↦ Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_filter.mp hl').2))
              (fun _ _ _ _ h12 ↦ Fin.ext h12)
              (fun k hk ↦ ⟨⟨k, (Finset.mem_range.mp hk).trans l.2⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (Finset.mem_range.mp hk)⟩,
                rfl⟩) (fun _ _ ↦ rfl)
          rw [hbij, Finset.sum_range_sub (fun k ↦ U ^ k) l.1, pow_zero]
        rw [haHat_sum, hlMat_sum, htele]
        change U *ᵥ (h • v_i + h • (((U ^ l.1 - 1) : Matrix n n ℝ) *ᵥ v_i)) =
          h • ((U ^ (l.1 + 1)) *ᵥ v_i)
        rw [← smul_add, Matrix.sub_mulVec, Matrix.one_mulVec, add_sub_cancel,
          Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_succ']
  · have hU0 : U = 0 := Matrix.nonsing_inv_apply_not_isUnit A hu
    rw [SinglyWTableau.stages_apply, toSinglyWTableau_alpha]
    change U *ᵥ _ = h • ((U ^ (l.1 + 1)) *ᵥ _)
    rw [hU0, zero_pow (Nat.succ_ne_zero l.1), Matrix.zero_mulVec, Matrix.zero_mulVec, smul_zero]

/-- Recombination identity reconstructing the `i`-th MSRKTASE stage slope `h • K_i` from the
`r` substages of `M.toSinglyWTableau`. -/
theorem sum_beta_toSinglyWTableau_stages (M : ModifiedSinglyRKTaseTableau s r)
    (f : (n → ℝ) → (n → ℝ)) (WMat : Matrix n n ℝ) (h : ℝ) (y₀ : n → ℝ) (i : Fin s) :
    (∑ l : Fin r, M.beta i l • M.toSinglyWTableau.stages f WMat h y₀ (stageSubIndex i l)) =
      h • M.stages f WMat h y₀ i := by
  simp_rw [M.toSinglyWTableau_stages_stageSubIndex, smul_comm _ h, ← Finset.smul_sum]; congr 1
  rw [M.stages_apply, M.stageOperator_def, singlyTaseOperator_def, Matrix.sum_mulVec]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [Matrix.smul_mulVec]

/-- Exact one-step equivalence between any `s`-stage, `r`-term Modified Singly-RKTASE scheme `M`
and its associated `(s * r)`-stage Steihaug–Wolfbrandt singly $W$-method `M.toSinglyWTableau`. -/
theorem toSinglyWTableau_step_eq (M : ModifiedSinglyRKTaseTableau s r)
    (f : (n → ℝ) → (n → ℝ)) (WMat : Matrix n n ℝ) (h : ℝ) (y₀ : n → ℝ) :
    M.toSinglyWTableau.step f WMat h y₀ = M.step f WMat h y₀ := by
  rw [SinglyWTableau.step_def, M.step_apply, sum_fin_mul_eq]; congr 1
  simp_rw [toSinglyWTableau_bHat_apply, stageBlockIdx_stageSubIndex, subStageIdx_stageSubIndex,
    mul_smul, ← Finset.smul_sum, M.sum_beta_toSinglyWTableau_stages, smul_comm _ h,
    ← Finset.smul_sum]

/-- When `M.rk` is explicit and `M` has stage-independent Singly-TASE coefficients
(`M.IsSinglyRKTase`), the non-autonomous MSRKTASE step coincides with the explicit Runge–Kutta
step of `M.rk` on `stabilizedField (singlyTaseOperator r M.alpha (M.beta i₀) WMat) F h`. -/
theorem stepNonauto_eq_explicitStepNonauto_stabilizedField (M : ModifiedSinglyRKTaseTableau s r)
    (hrk : M.rk.IsExplicit) (hSingly : M.IsSinglyRKTase) (i₀ : Fin s)
    (F : ℝ → (n → ℝ) → (n → ℝ)) (WMat : Matrix n n ℝ) (t₀ h : ℝ) (u₀ : n → ℝ) :
    M.stepNonauto F WMat t₀ h u₀ =
      M.rk.explicitStepNonauto
        (stabilizedField (singlyTaseOperator r M.alpha (M.beta i₀) WMat) F h) t₀ h u₀ := by
  let g : ℝ → (n → ℝ) → (n → ℝ) :=
    stabilizedField (singlyTaseOperator r M.alpha (M.beta i₀) WMat) F h
  have hbeta_eq : ∀ i : Fin s, M.beta i = M.beta i₀ := fun i ↦
    funext fun l ↦ M.isSinglyRKTase_iff.mp hSingly i i₀ l
  have hstages : ∀ i : Fin s, M.stagesNonauto F WMat t₀ h u₀ i =
      g (t₀ + h * M.rk.nodes i) (M.rk.explicitStagesNonauto g t₀ h u₀ i) := by
    suffices hrec : ∀ m : ℕ, ∀ i : Fin s, i.1 = m → M.stagesNonauto F WMat t₀ h u₀ i =
        g (t₀ + h * M.rk.nodes i) (M.rk.explicitStagesNonauto g t₀ h u₀ i) from
      fun i ↦ hrec i.1 i rfl
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro i hi
      rw [M.stagesNonauto_apply, M.stageOperator_def, hbeta_eq i,
        explicitStagesNonauto_eq_filter_sum hrk g t₀ h u₀ i]
      dsimp only [g]; rw [stabilizedField_apply, mul_comm (M.rk.nodes i) h]
      congr 2; congr 1; congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [ih j.1 (hi ▸ Fin.lt_def.mp (Finset.mem_filter.mp hj).2) j rfl]
  rw [M.stepNonauto_def, M.rk.explicitStepNonauto_eq_add_smul]; simp_rw [hstages]; rfl

end ModifiedSinglyRKTaseTableau

end Equivalence

/-! ### 5. Linear Stability Function, Nilpotent Expansion, and Imaginary-Axis Criteria -/

namespace SinglyWTableau

section LinearStability

variable {sHat : ℕ}

private lemma tendsto_ofReal_atTop_cobounded :
    Filter.Tendsto (fun x : ℝ ↦ (x : ℂ)) Filter.atTop (Bornology.cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  exact Filter.tendsto_atTop_mono (fun x : ℝ ↦ by simpa [Complex.norm_real] using le_abs_self x)
    Filter.tendsto_id

/-- Limit at infinity of the linear stability function: whenever `Â + Γ` is nonsingular,
`R̂(z) → 1 - b̂ᵀ (Â + Γ)⁻¹ 1 = W.stabilityLimitInf` along `Bornology.cobounded ℂ`. -/
theorem tendsto_stabilityFunction_cobounded {W : SinglyWTableau sHat}
    (hdet : IsUnit (W.aHat + W.gammaMat).det) :
    Filter.Tendsto W.stabilityFunction (Bornology.cobounded ℂ) (𝓝 (W.stabilityLimitInf : ℂ)) := by
  let T := W.stabilityTableau
  let M : Matrix (Fin sHat) (Fin sHat) ℝ := W.aHat + W.gammaMat
  let A : Matrix (Fin sHat) (Fin sHat) ℂ := T.complexMatrix
  let b : Fin sHat → ℂ := T.complexWeights
  have hA_map : A = Complex.ofRealHom.mapMatrix M := by ext i j; simp [A, T, M]
  have hA_det_ne : A.det ≠ 0 := by
    rw [hA_map, ← RingHom.map_det]; exact Complex.ofReal_ne_zero.mpr hdet.ne_zero
  have hnegA_det : (-A).det ≠ 0 :=
    Matrix.det_neg A ▸ mul_ne_zero (neg_one_pow_ne_zero _) hA_det_ne
  let Q : ℂ → Matrix (Fin sHat) (Fin sHat) ℂ :=
    fun z ↦ z⁻¹ • (1 : Matrix (Fin sHat) (Fin sHat) ℂ) - A
  have hinv0 : Filter.Tendsto (fun z : ℂ ↦ z⁻¹) (Bornology.cobounded ℂ) (𝓝 0) :=
    Filter.tendsto_inv₀_cobounded
  have hQ_tendsto : Filter.Tendsto Q (Bornology.cobounded ℂ) (𝓝 (-A)) := by
    simpa [Q, zero_smul, zero_sub] using
      (hinv0.smul_const (1 : Matrix (Fin sHat) (Fin sHat) ℂ)).sub_const A
  have hQ_det_ev : ∀ᶠ z in Bornology.cobounded ℂ, (Q z).det ≠ 0 :=
    (continuous_id.matrix_det.continuousAt.tendsto.comp hQ_tendsto).eventually_ne hnegA_det
  have hz_ne_ev : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, z ≠ 0 := by
    filter_upwards [eventually_cobounded_le_norm (E := ℂ) 1] with z hz h0; subst h0; norm_num at hz
  have hinv_cont : ContinuousAt Inv.inv (-A) := by
    refine continuousAt_matrix_inv (-A) ?_; rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hnegA_det
  have hA_inv : A⁻¹ = Complex.ofRealHom.mapMatrix M⁻¹ := Matrix.inv_eq_right_inv
    (by rw [hA_map, ← map_mul, Matrix.mul_nonsing_inv _ hdet, map_one])
  have hlim_eq : (1 : ℂ) + dotProduct b ((-A)⁻¹ *ᵥ 1) = (W.stabilityLimitInf : ℂ) := by
    have hneg_inv : (-A)⁻¹ = -(A⁻¹) := Matrix.inv_eq_right_inv
      (by rw [neg_mul_neg, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA_det_ne)])
    rw [W.stabilityLimitInf_of_det_ne_zero hdet.ne_zero, hneg_inv, Matrix.neg_mulVec,
      dotProduct_neg, ← sub_eq_add_neg, hA_inv]; simp [b, T, M, dotProduct, Matrix.mulVec]
  have hm : Continuous fun X : Matrix (Fin sHat) (Fin sHat) ℂ ↦ (1 : ℂ) + dotProduct b (X *ᵥ 1) :=
    continuous_const.add
      (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const))
  refine (hlim_eq ▸ hm.continuousAt.tendsto.comp (hinv_cont.tendsto.comp hQ_tendsto)).congr' ?_
  filter_upwards [hQ_det_ev, hz_ne_ev] with z hQz hz
  have hPz : T.stabilityPencil z = z • Q z := by
    rw [T.stabilityPencil_def]; dsimp only [Q, A]
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hz, one_smul]
  have hP_unit : IsUnit (T.stabilityPencil z).det := by
    rw [hPz, Matrix.det_smul, Fintype.card_fin]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero sHat hz) hQz)
  have hP_inv : (T.stabilityPencil z)⁻¹ = z⁻¹ • (Q z)⁻¹ := Matrix.inv_eq_right_inv <| by
    rw [hPz, smul_mul_smul_comm, mul_inv_cancel₀ hz, one_smul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hQz)]
  dsimp only [Function.comp_apply, b]
  rw [W.stabilityFunction_def, T.stabilityFunction_of_isUnit hP_unit, hP_inv, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]

/-- Characterization of $L$-stability via `W.stabilityLimitInf = 0` whenever `Â + Γ` is
nonsingular. -/
theorem isLStable_iff_stabilityLimitInf_eq_zero {W : SinglyWTableau sHat}
    (hdet : IsUnit (W.aHat + W.gammaMat).det) :
    W.IsLStable ↔ W.IsAStable ∧ W.stabilityLimitInf = 0 := by
  rw [W.isLStable_iff]
  refine and_congr_right fun _ ↦ ⟨fun h0 ↦ Complex.ofReal_eq_zero.mp (tendsto_nhds_unique
      ((W.tendsto_stabilityFunction_cobounded hdet).comp tendsto_ofReal_atTop_cobounded)
      (h0.comp tendsto_ofReal_atTop_cobounded)),
    fun h0 ↦ by simpa [h0] using W.tendsto_stabilityFunction_cobounded hdet⟩

/-- Characterization of $L(\theta)$-stability via `W.stabilityLimitInf = 0` whenever `Â + Γ` is
nonsingular. -/
theorem isLThetaStable_iff_stabilityLimitInf_eq_zero {W : SinglyWTableau sHat}
    (hdet : IsUnit (W.aHat + W.gammaMat).det) (θ : ℝ) :
    W.IsLThetaStable θ ↔ W.IsAThetaStable θ ∧ W.stabilityLimitInf = 0 := by
  rw [W.isLThetaStable_iff]
  refine and_congr_right fun _ ↦ ⟨fun h0 ↦ Complex.ofReal_eq_zero.mp (tendsto_nhds_unique
      ((W.tendsto_stabilityFunction_cobounded hdet).comp tendsto_ofReal_atTop_cobounded)
      (h0.comp tendsto_ofReal_atTop_cobounded)),
    fun h0 ↦ by simpa [h0] using W.tendsto_stabilityFunction_cobounded hdet⟩

/-- Strictly lower-triangular off-diagonal part `N = Â + α • L` of `Â + Γ = α • I + N`. -/
def nilpotentPart (W : SinglyWTableau sHat) : Matrix (Fin sHat) (Fin sHat) ℝ :=
  W.aHat + W.alpha • W.lMat

lemma nilpotentPart_def (W : SinglyWTableau sHat) :
    W.nilpotentPart = W.aHat + W.alpha • W.lMat := rfl

@[simp, grind =] lemma nilpotentPart_apply (W : SinglyWTableau sHat) (i j : Fin sHat) :
    W.nilpotentPart i j = W.aHat i j + W.alpha * W.lMat i j := rfl

private lemma strictlyLower_pow_apply_eq_zero {N : Matrix (Fin sHat) (Fin sHat) ℝ}
    (hN : ∀ i j : Fin sHat, i ≤ j → N i j = 0) :
    ∀ k : ℕ, ∀ i j : Fin sHat, i.1 < j.1 + k → (N ^ k) i j = 0
  | 0, i, j, hij => by simp [Matrix.one_apply_ne (show i ≠ j from fun h ↦ by subst h; omega)]
  | k + 1, i, j, hij => by
    rw [pow_succ, Matrix.mul_apply]; refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hmj : m ≤ j
    · rw [hN m j hmj, mul_zero]
    · have hjlt : j.1 < m.1 := Fin.lt_def.mp (lt_of_not_ge hmj)
      rw [strictlyLower_pow_apply_eq_zero hN k i m (by omega), zero_mul]

/-- Nilpotency `W.nilpotentPart ^ sHat = 0` for any explicit singly $W$-method tableau. -/
theorem nilpotentPart_pow_eq_zero {W : SinglyWTableau sHat} (hW : W.IsExplicitSinglyW) :
    W.nilpotentPart ^ sHat = 0 := by
  obtain ⟨ha, hl, _⟩ := W.isExplicitSinglyW_iff.mp hW; ext i j
  exact strictlyLower_pow_apply_eq_zero (fun u v huv ↦ by simp [ha u v huv, hl u v huv])
    sHat i j (i.2.trans_le (Nat.le_add_left sHat j.1))

/-- Determinant `(Â + Γ).det = α^sHat` for any explicit singly $W$-method tableau. -/
theorem det_aHat_add_gammaMat {W : SinglyWTableau sHat} (hW : W.IsExplicitSinglyW) :
    (W.aHat + W.gammaMat).det = W.alpha ^ sHat := by
  obtain ⟨ha, hl, _⟩ := W.isExplicitSinglyW_iff.mp hW
  have htri : (W.aHat + W.gammaMat).IsLowerTriangular := fun i j hij ↦ by
    have hij' : i < j := hij
    rw [Matrix.add_apply, W.gammaMat_apply, ha i j hij'.le, hl i j hij'.le,
      Matrix.one_apply_ne hij'.ne]; ring
  rw [Matrix.det_of_isLowerTriangular _ htri]
  have hdiag : ∀ i : Fin sHat, (W.aHat + W.gammaMat) i i = W.alpha := fun i ↦ by
    simp [ha i i le_rfl, hl i i le_rfl]
  simp_rw [hdiag, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Single-pole stability-pencil determinant `det(I - z (Â + Γ)) = (1 - z α)^sHat` for any
explicit singly $W$-method tableau. -/
theorem det_stabilityPencil {W : SinglyWTableau sHat} (hW : W.IsExplicitSinglyW) (z : ℂ) :
    (W.stabilityTableau.stabilityPencil z).det = (1 - z * (W.alpha : ℂ)) ^ sHat := by
  obtain ⟨ha, hl, _⟩ := W.isExplicitSinglyW_iff.mp hW
  have htri : (W.stabilityTableau.stabilityPencil z).IsLowerTriangular := fun i j hij ↦ by
    have hij' : i < j := hij
    rw [ButcherTableau.stabilityPencil_apply, W.stabilityTableau_matrix, Matrix.add_apply,
      W.gammaMat_apply, ha i j hij'.le, hl i j hij'.le, Matrix.one_apply_ne hij'.ne,
      Matrix.one_apply_ne hij'.ne]; simp
  rw [Matrix.det_of_isLowerTriangular _ htri]
  have hdiag : ∀ i : Fin sHat,
      (W.stabilityTableau.stabilityPencil z) i i = 1 - z * (W.alpha : ℂ) := fun i ↦ by
    rw [ButcherTableau.stabilityPencil_apply, W.stabilityTableau_matrix]
    simp [ha i i le_rfl, hl i i le_rfl]
  simp_rw [hdiag, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Rational nilpotent-power expansion of the linear stability function `W.stabilityFunction z`
for any explicit singly $W$-method tableau away from the single pole `1 - z α = 0`. -/
theorem stabilityFunction_eq_nilpotent_sum {W : SinglyWTableau sHat} (hW : W.IsExplicitSinglyW)
    {z : ℂ} (hz : 1 - z * (W.alpha : ℂ) ≠ 0) :
    W.stabilityFunction z =
      ((1 - z * (W.alpha : ℂ)) ^ sHat +
          ∑ k ∈ Finset.range sHat,
            z ^ (k + 1) * (1 - z * (W.alpha : ℂ)) ^ (sHat - 1 - k) *
              ((dotProduct W.bHat ((W.nilpotentPart ^ k) *ᵥ 1) : ℝ) : ℂ)) /
        (1 - z * (W.alpha : ℂ)) ^ sHat := by
  let μ : ℂ := 1 - z * (W.alpha : ℂ)
  have hμ_pow : μ ^ sHat ≠ 0 := pow_ne_zero sHat hz
  have hdet_ne : (W.stabilityTableau.stabilityPencil z).det ≠ 0 :=
    W.det_stabilityPencil hW z ▸ hμ_pow
  let Nℂ : Matrix (Fin sHat) (Fin sHat) ℂ := Complex.ofRealHom.mapMatrix W.nilpotentPart
  have hN_apply : ∀ i j : Fin sHat, Nℂ i j = (W.nilpotentPart i j : ℂ) := fun _ _ ↦ rfl
  have hN_pow : Nℂ ^ sHat = 0 := by rw [← map_pow, W.nilpotentPart_pow_eq_zero hW, map_zero]
  have hpencil : W.stabilityTableau.stabilityPencil z = μ • (1 - (z / μ) • Nℂ) := by
    ext i j
    rw [ButcherTableau.stabilityPencil_apply, W.stabilityTableau_matrix, Matrix.add_apply,
      W.gammaMat_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply, hN_apply,
      W.nilpotentPart_apply, smul_eq_mul, smul_eq_mul]
    have hmul := mul_div_cancel₀ z hz
    by_cases hij : i = j <;> [subst hij; skip]
    · simp only [Matrix.one_apply_eq]; push_cast; dsimp only [μ] at hmul ⊢
      linear_combination ((W.aHat i i : ℂ) + W.alpha * W.lMat i i) * hmul
    · simp only [Matrix.one_apply_ne hij]; push_cast; dsimp only [μ] at hmul ⊢
      linear_combination ((W.aHat i j : ℂ) + W.alpha * W.lMat i j) * hmul
  have hpencil_inv : (W.stabilityTableau.stabilityPencil z)⁻¹ =
      μ⁻¹ • ∑ k ∈ Finset.range sHat, (z / μ) ^ k • Nℂ ^ k := by
    rw [hpencil]; refine Matrix.inv_eq_right_inv ?_
    have hgeom : (1 - (z / μ) • Nℂ) * (∑ k ∈ Finset.range sHat, ((z / μ) • Nℂ) ^ k) = 1 := by
      rw [one_sub_mul_geom_sum, smul_pow, hN_pow, smul_zero, sub_zero]
    simp_rw [← smul_pow]; rw [smul_mul_smul_comm, mul_inv_cancel₀ hz, one_smul, hgeom]
  rw [W.stabilityFunction_def, W.stabilityTableau.stabilityFunction_of_det_ne_zero hdet_ne,
    hpencil_inv, eq_div_iff hμ_pow, add_mul, one_mul]; congr 1
  rw [Matrix.smul_mulVec, Matrix.sum_mulVec, dotProduct_smul, dotProduct_sum, smul_eq_mul,
    Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hsplit : sHat = (sHat - 1 - k) + (k + 1) := by have := Finset.mem_range.mp hk; omega
  have hdot_cast : dotProduct W.stabilityTableau.complexWeights
      (((z / μ) ^ k • Nℂ ^ k) *ᵥ (1 : Fin sHat → ℂ)) =
      (z / μ) ^ k * ((dotProduct W.bHat ((W.nilpotentPart ^ k) *ᵥ 1) : ℝ) : ℂ) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; congr 1
    rw [(map_pow Complex.ofRealHom.mapMatrix W.nilpotentPart k).symm]
    simp [dotProduct, Matrix.mulVec]
  have hpow_μ : μ ^ sHat = μ ^ (sHat - 1 - k) * μ * μ ^ k := by
    conv_lhs => rw [hsplit, pow_add, pow_succ']
    ring
  have hzk : (z / μ) ^ k * μ ^ k = z ^ k := by rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero k hz)]
  rw [hdot_cast, hpow_μ]
  calc
    z * (μ⁻¹ * ((z / μ) ^ k * ((dotProduct W.bHat ((W.nilpotentPart ^ k) *ᵥ 1) : ℝ) : ℂ))) *
        (μ ^ (sHat - 1 - k) * μ * μ ^ k)
        = z * ((z / μ) ^ k * μ ^ k) * (μ⁻¹ * μ) * μ ^ (sHat - 1 - k) *
            ((dotProduct W.bHat ((W.nilpotentPart ^ k) *ᵥ 1) : ℝ) : ℂ) := by ring
    _ = z ^ (k + 1) * μ ^ (sHat - 1 - k) *
          ((dotProduct W.bHat ((W.nilpotentPart ^ k) *ᵥ 1) : ℝ) : ℂ) := by
        rw [hzk, inv_mul_cancel₀ hz, mul_one, pow_succ']

/-- Holomorphicity of `u ↦ R̂(-u)` on the open half-plane `-(W.alpha)⁻¹ < u.re` for an explicit
singly $W$-method with `0 < W.alpha`. -/
theorem differentiableAt_neg_stabilityFunction {W : SinglyWTableau sHat}
    (hW : W.IsExplicitSinglyW) (hα : 0 < W.alpha) {w : ℂ} (hw : -(W.alpha)⁻¹ < w.re) :
    DifferentiableAt ℂ (fun u ↦ W.stabilityFunction (-u)) w := by
  let U : Set ℂ := {u : ℂ | -(W.alpha)⁻¹ < u.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hne : ∀ u ∈ U, 1 + u * (W.alpha : ℂ) ≠ 0 := fun u hu h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hre
    have hgt : -1 < u.re * W.alpha := by
      have := mul_lt_mul_of_pos_right hu hα; rwa [neg_mul, inv_mul_cancel₀ hα.ne'] at this
    linarith
  let Rrat : ℂ → ℂ := fun u ↦ ((1 + u * (W.alpha : ℂ)) ^ sHat + ∑ k ∈ Finset.range sHat,
    (-u) ^ (k + 1) * (1 + u * (W.alpha : ℂ)) ^ (sHat - 1 - k) *
      ((dotProduct W.bHat ((W.nilpotentPart ^ k) *ᵥ 1) : ℝ) : ℂ)) / (1 + u * (W.alpha : ℂ)) ^ sHat
  have heq : (fun u ↦ W.stabilityFunction (-u)) =ᶠ[𝓝 w] Rrat := by
    filter_upwards [hU_open.mem_nhds hw] with u hu
    have hz : 1 - (-u) * (W.alpha : ℂ) ≠ 0 := by rw [neg_mul, sub_neg_eq_add]; exact hne u hu
    rw [W.stabilityFunction_eq_nilpotent_sum hW hz]; simp only [Rrat, neg_mul, sub_neg_eq_add]
  have hnum_diff : DifferentiableAt ℂ
      (fun u : ℂ ↦ (1 + u * (W.alpha : ℂ)) ^ sHat + ∑ k ∈ Finset.range sHat,
        (-u) ^ (k + 1) * (1 + u * (W.alpha : ℂ)) ^ (sHat - 1 - k) *
          ((dotProduct W.bHat ((W.nilpotentPart ^ k) *ᵥ 1) : ℝ) : ℂ)) w := by fun_prop
  have hden_diff : DifferentiableAt ℂ (fun u : ℂ ↦ (1 + u * (W.alpha : ℂ)) ^ sHat) w := by fun_prop
  exact (hnum_diff.div hden_diff (pow_ne_zero sHat (hne w hw))).congr_of_eventuallyEq heq

/-- Imaginary-axis Phragmén–Lindelöf characterization of $A$-stability for explicit singly
$W$-methods with `0 < W.alpha`: `W` is $A$-stable if and only if `‖R̂(i y)‖ ≤ 1` for all `y : ℝ`. -/
theorem isAStable_iff_norm_imag_le_one {W : SinglyWTableau sHat} (hW : W.IsExplicitSinglyW)
    (hα : 0 < W.alpha) :
    W.IsAStable ↔ ∀ y : ℝ, ‖W.stabilityFunction (Complex.I * y)‖ ≤ 1 := by
  refine ⟨fun hA y ↦ (W.isAStable_iff.mp hA (Complex.I * y) (by simp)).2, fun him ↦ ?_⟩
  let g : ℂ → ℂ := fun w ↦ W.stabilityFunction (-w)
  have hneg_inv_neg : -(W.alpha)⁻¹ < 0 := neg_neg_of_pos (inv_pos.mpr hα)
  have hcl_sub : closure {w : ℂ | 0 < w.re} ⊆ {w : ℂ | 0 ≤ w.re} :=
    closure_minimal (fun _ (hw : 0 < _) ↦ hw.le)
      (isClosed_le continuous_const Complex.continuous_re)
  have hd : DiffContOnCl ℂ g {w : ℂ | 0 < w.re} :=
    ⟨fun w (hw : 0 < w.re) ↦ (differentiableAt_neg_stabilityFunction hW hα
        (hneg_inv_neg.trans hw)).differentiableWithinAt,
      fun w hw ↦ (differentiableAt_neg_stabilityFunction hW hα
        (hneg_inv_neg.trans_le (hcl_sub hw))).continuousAt.continuousWithinAt⟩
  have hdet_unit : IsUnit (W.aHat + W.gammaMat).det :=
    W.det_aHat_add_gammaMat hW ▸ isUnit_iff_ne_zero.mpr (pow_ne_zero sHat hα.ne')
  have hneg_cob : Filter.Tendsto (fun w : ℂ ↦ -w) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) :=
    tendsto_norm_atTop_iff_cobounded.mp
      (by simpa only [norm_neg] using tendsto_norm_cobounded_atTop)
  have hg_cob := (W.tendsto_stabilityFunction_cobounded hdet_unit).comp hneg_cob
  let B₀ : ℝ := ‖(W.stabilityLimitInf : ℂ)‖ + 1
  have hg_ev : ∀ᶠ w : ℂ in Bornology.cobounded ℂ, ‖g w‖ ≤ B₀ := by
    filter_upwards [hg_cob.norm (Metric.closedBall_mem_nhds ‖(W.stabilityLimitInf : ℂ)‖
      zero_lt_one)] with w hw
    have habs : |‖g w‖ - ‖(W.stabilityLimitInf : ℂ)‖| ≤ 1 := by
      simpa [Metric.mem_closedBall, Real.dist_eq] using hw
    linarith [(le_abs_self _).trans habs]
  have hexp : ∃ c < (2 : ℝ), ∃ B,
      g =O[Bornology.cobounded ℂ ⊓ Filter.principal {w : ℂ | 0 < w.re}]
        fun w ↦ Real.exp (B * ‖w‖ ^ c) :=
    ⟨0, by norm_num, 0, Asymptotics.IsBigO.of_bound B₀ <| by
      filter_upwards [Filter.mem_inf_of_left hg_ev] with w hw; simpa using hw⟩
  have hre : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun x : ℝ ↦ ‖g x‖) :=
    ⟨B₀, tendsto_ofReal_atTop_cobounded.eventually hg_ev⟩
  have him_g : ∀ x : ℝ, ‖g (x * Complex.I)‖ ≤ 1 := fun x ↦ by
    have heq : -((x : ℂ) * Complex.I) = Complex.I * ((-x : ℝ) : ℂ) := by push_cast; ring
    simpa [g, heq] using him (-x)
  rw [W.isAStable_iff]; intro z hz
  have hdet_ne : (W.stabilityTableau.stabilityPencil z).det ≠ 0 := by
    rw [W.det_stabilityPencil hW z]; refine pow_ne_zero sHat fun h0 ↦ ?_
    have hre0 := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hre0; nlinarith
  have hw_re : 0 ≤ (-z).re := by simp [hz]
  exact ⟨hdet_ne, by simpa [g] using
    PhragmenLindelof.right_half_plane_of_bounded_on_real hd hexp hre him_g hw_re⟩

/-- Strict imaginary-axis criterion for $A(\pi / 2)$-stability (`A(90°)`-stability): if `W` is an
explicit singly $W$-method with `0 < W.alpha` and `‖R̂(i y)‖ < 1` for every nonzero `y : ℝ`, then
`W.IsAThetaStable (Real.pi / 2)`. -/
theorem isAThetaStable_pi_div_two_of_norm_imag_lt_one {W : SinglyWTableau sHat}
    (hW : W.IsExplicitSinglyW) (hα : 0 < W.alpha)
    (him : ∀ y : ℝ, y ≠ 0 → ‖W.stabilityFunction (Complex.I * y)‖ < 1) :
    W.IsAThetaStable (Real.pi / 2) := by
  have hA : W.IsAStable := (W.isAStable_iff_norm_imag_le_one hW hα).mpr fun y ↦ by
    rcases eq_or_ne y 0 with rfl | hy <;> [simp; exact (him y hy).le]
  rw [W.isAThetaStable_iff]; intro z hz_sec
  obtain ⟨hz_ne, harg⟩ := mem_leftSector_iff.mp hz_sec
  have hw_ne : -z ≠ 0 := neg_ne_zero.mpr hz_ne
  have hcos : 0 ≤ Real.cos (Complex.arg (-z)) := Real.cos_nonneg_of_mem_Icc (abs_le.mp harg)
  rw [Complex.cos_arg hw_ne] at hcos
  have hpos_norm : 0 < ‖-z‖ := norm_pos_iff.mpr hw_ne
  have hz_re_nonpos : z.re ≤ 0 := by
    have : 0 ≤ (-z).re := (mul_nonneg hcos hpos_norm.le).trans_eq (div_mul_cancel₀ _ hpos_norm.ne')
    simpa using this
  obtain ⟨hdet_ne, hnorm_le⟩ := W.isAStable_iff.mp hA z hz_re_nonpos
  refine ⟨hdet_ne, ?_⟩
  rcases hz_re_nonpos.eq_or_lt with hz_re0 | hz_re_neg
  · have hzim_ne : z.im ≠ 0 := fun him0 ↦ hz_ne (Complex.ext hz_re0 him0)
    rw [show z = Complex.I * (z.im : ℂ) by apply Complex.ext <;> simp [hz_re0]]
    exact him z.im hzim_ne
  · by_contra hnot_lt
    have hnorm_eq : ‖W.stabilityFunction z‖ = 1 := le_antisymm hnorm_le (le_of_not_gt hnot_lt)
    let g : ℂ → ℂ := fun w ↦ W.stabilityFunction (-w)
    let H : Set ℂ := {w : ℂ | 0 < w.re}
    have hH_conv : Convex ℝ H := by
      rw [convex_iff_forall_pos]; intro u (hu : 0 < u.re) v (hv : 0 < v.re) a b ha hb _
      change 0 < (a • u + b • v).re
      simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]; positivity
    have hneg_inv_neg : -(W.alpha)⁻¹ < 0 := neg_neg_of_pos (inv_pos.mpr hα)
    have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hH_conv.isPreconnected
      (isOpen_lt continuous_const Complex.continuous_re)
      (fun w (hw : 0 < w.re) ↦ (differentiableAt_neg_stabilityFunction hW hα
        (hneg_inv_neg.trans hw)).differentiableWithinAt)
      (by simp [H, hz_re_neg] : -z ∈ H)
      (fun w (hw : 0 < w.re) ↦ by
        simpa [g, hnorm_eq] using (W.isAStable_iff.mp hA (-w) (by simp [hw.le])).2)
    have hg_cont_negI : ContinuousAt g (-Complex.I) :=
      (differentiableAt_neg_stabilityFunction hW hα (by simpa using hneg_inv_neg)).continuousAt
    let γ : ℝ → ℂ := fun t ↦ (t : ℂ) - Complex.I
    have hc : Continuous γ := by fun_prop
    have h0 : γ 0 = -Complex.I := by simp [γ]
    have hγ_tendsto : Filter.Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 (-Complex.I)) :=
      (h0 ▸ hc.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have hgγ2 : Filter.Tendsto (g ∘ γ) (𝓝[>] (0 : ℝ)) (𝓝 (g (-z))) :=
      tendsto_const_nhds.congr' <| by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        exact (hconst (by simp [γ, H, ht] : γ t ∈ H)).symm
    have hneBot : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have heq_val : g (-Complex.I) = g (-z) :=
      tendsto_nhds_unique (hg_cont_negI.tendsto.comp hγ_tendsto) hgγ2
    have hnorm_I : ‖W.stabilityFunction (Complex.I * (1 : ℝ))‖ = 1 := by
      rw [show W.stabilityFunction (Complex.I * (1 : ℝ)) = g (-Complex.I) by simp [g], heq_val]
      simpa [g] using hnorm_eq
    exact (him 1 one_ne_zero).ne hnorm_I

end LinearStability

end SinglyWTableau

end Papers.arxiv_2407_01785
