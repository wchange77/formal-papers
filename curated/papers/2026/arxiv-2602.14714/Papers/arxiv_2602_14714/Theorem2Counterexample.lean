module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Navid Noroozi, "Distributed Multi-Step Model Predictive Control for Consensus",
arXiv:2602.14714 (v1), https://arxiv.org/abs/2602.14714. Original paper copyright (c) 2026 Navid
Noroozi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2602_14714.LinearIntegrators

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Counterexample to Literal Theorem 2 (Primary-Optimal Lexicographic DMPC)

This module constructs an explicit 8-agent one-dimensional single-integrator (`d = 1`, `m = 1`,
`M = 2`) counterexample to the literal sufficiency claim of Theorem 2, Corollary 1, and
Corollary 2 of *Distributed Multi-Step Model Predictive Control for
Consensus* (Navid Noroozi, `arXiv:2602.14714`), using standard Lean axioms:

- Every literal hypothesis holds: `10`-step joint spanning-tree connectivity
  (`Digraph.HasJointSpanningTree G 10`), full row rank controllability block matrix, unconstrained
  states `X = Set.univ`, compact input ball `U = closedBall 0 2`, positive definite weights
  `Q = 1000 • I` and `R = I`, contraction function `α r = (2 / 3) * r`, horizon
  `M = 2 ≥ singleIntegratorHorizon z₀ 2`, LTI steering slack `SatisfiesLTISteeringSlack`,
  primary-optimal local OCP solutions `IsOCPPrimaryOptimal`, singleton primary-optimal terminal
  sets lying strictly in the intrinsic interior of every nontrivial local hull
  (`SatisfiesRIExistence`), `IsLexicographicDMPCTrajectory`, and `SatisfiesMoreauStrictConvexity`.
- Nevertheless, the disagreement diameter stays bounded below by `9 / 10` for all `j : ℕ`, so
  `¬ AchievesAsymptoticConsensus z`.
- As immediate corollaries, neither uniform positive convex-combination weights
  (`SatisfiesUniformMoreauStrictConvexity`) nor a continuous graph-dependent strict-convexity
  selection map `Φ` can generate this trajectory, confirming the sharpness of the repaired
  sufficiency hypotheses in `Lexicographic.lean` and `LinearIntegrators.lean`.

## Main declarations

- `Dynamics.theorem2CounterexampleGraph`
- `Dynamics.theorem2CounterexampleState`
- `Dynamics.exists_counterexample_theorem2_primaryOptimal_lexicographic`
- `Dynamics.not_uniformWeights_of_counterexample_theorem2`
- `Dynamics.not_continuousSelection_of_counterexample_theorem2`
-/

public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2602_14714

namespace Dynamics

/-! ## 1. One-Dimensional Euclidean Helpers and Local Hull Characterization -/

section OneDimHelpers

private def e1 (x : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![x]

@[simp] private lemma e1_apply (x : ℝ) : e1 x 0 = x := rfl

private lemma e1_eta (v : EuclideanSpace ℝ (Fin 1)) : e1 (v 0) = v := by
  ext a; fin_cases a; rfl

private lemma eq_of_coord_zero {u v : EuclideanSpace ℝ (Fin 1)} (h : u 0 = v 0) : u = v := by
  ext a; fin_cases a; exact h

private lemma norm_eq_abs_zero (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  rw [PiLp.norm_eq_of_L2]; simp [Real.sqrt_sq_eq_abs]

private lemma norm_e1 (x : ℝ) : ‖e1 x‖ = |x| := by
  simpa only [e1_apply] using norm_eq_abs_zero (e1 x)

private lemma sum_eval_zero {ι : Type*} (S : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin 1)) : (∑ k ∈ S, f k) 0 = ∑ k ∈ S, f k 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]

private lemma ltiDynamics_one_one :
    ltiDynamics (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      singleIntegratorDynamics := by
  funext x u; ext a; fin_cases a
  simp [ltiDynamics_def, singleIntegratorDynamics_def]

private lemma quadNormSq_scale_one (c : ℝ) (v : EuclideanSpace ℝ (Fin 1)) :
    Matrix.quadNormSq (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) v = c * (v 0) ^ 2 := by
  rw [Matrix.quadNormSq_def]; simp [dotProduct, Matrix.mulVec]; ring

private lemma quadNormSq_one_fin1 (v : EuclideanSpace ℝ (Fin 1)) :
    Matrix.quadNormSq (1 : Matrix (Fin 1) (Fin 1) ℝ) v = (v 0) ^ 2 := by
  simpa only [one_smul, one_mul] using quadNormSq_scale_one 1 v

private lemma posDef_scale_one {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j; fin_cases i; fin_cases j; simp
  · have hne : x 0 ≠ 0 := fun h0 ↦ hx (funext fun a ↦ by fin_cases a; exact h0)
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, Pi.star_apply, star_trivial]
    have hsq : 0 < x 0 * x 0 := mul_self_pos.2 hne
    nlinarith

private lemma convex_coord_Icc (lo hi : ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc lo hi} := fun _ hx _ hy _ _ ha hb hab ↦
  convex_Icc lo hi hx hy ha hb hab

private lemma convexHull_finset_eq_Icc {ι : Type*} (S : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin 1)) {lo hi : ℝ} (hle : lo ≤ hi)
    (hbound : ∀ k ∈ S, lo ≤ f k 0 ∧ f k 0 ≤ hi)
    (hlo : ∃ k ∈ S, f k 0 = lo) (hhi : ∃ k ∈ S, f k 0 = hi) :
    convexHull ℝ (f '' (S : Set ι)) =
      {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc lo hi} := by
  apply Subset.antisymm
  · refine convexHull_min ?_ (convex_coord_Icc lo hi)
    rintro _ ⟨k, hk, rfl⟩; exact hbound k hk
  · intro x hx
    obtain ⟨k₁, hk₁, hf₁⟩ := hlo; obtain ⟨k₂, hk₂, hf₂⟩ := hhi
    have hm₁ : f k₁ ∈ convexHull ℝ (f '' (S : Set ι)) := subset_convexHull ℝ _ ⟨k₁, hk₁, rfl⟩
    have hm₂ : f k₂ ∈ convexHull ℝ (f '' (S : Set ι)) := subset_convexHull ℝ _ ⟨k₂, hk₂, rfl⟩
    by_cases heq : lo = hi
    · have hxeq : x = f k₁ := by
        ext a; fin_cases a; change x 0 = f k₁ 0; linarith [hx.1, hx.2, hf₁, heq]
      exact hxeq ▸ hm₁
    · have hlt : lo < hi := lt_of_le_of_ne hle heq
      set t : ℝ := (x 0 - lo) / (hi - lo)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 hx.1) (sub_pos.2 hlt).le
      have ht1 : t ≤ 1 := (div_le_one (sub_pos.2 hlt)).2 (sub_le_sub_right hx.2 lo)
      have hcomb : (1 - t) • f k₁ + t • f k₂ = x := by
        ext a; fin_cases a; change (1 - t) * f k₁ 0 + t * f k₂ 0 = x 0
        rw [hf₁, hf₂]; have hne : hi - lo ≠ 0 := (sub_pos.2 hlt).ne'
        dsimp only [t]; field_simp [hne]; ring
      rw [← hcomb]
      exact (convex_convexHull ℝ _) hm₁ hm₂ (sub_nonneg.2 ht1) ht0 (sub_add_cancel 1 t)

private lemma e1_mem_intrinsicInterior_Icc {lo hi ξ : ℝ} (hlo : lo < ξ) (hhi : ξ < hi) :
    e1 ξ ∈ intrinsicInterior ℝ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc lo hi} := by
  let f : Bool → EuclideanSpace ℝ (Fin 1) := fun b ↦ if b then e1 hi else e1 lo
  have hconv : convexHull ℝ (f '' ((Finset.univ : Finset Bool) : Set Bool)) =
      {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc lo hi} := by
    refine convexHull_finset_eq_Icc Finset.univ f (le_of_lt (hlo.trans hhi)) ?_
      ⟨false, Finset.mem_univ _, rfl⟩ ⟨true, Finset.mem_univ _, rfl⟩
    intro b _; cases b <;> simp [f] <;> linarith
  rw [← hconv]
  have hdiff : 0 < hi - lo := sub_pos.2 (hlo.trans hhi)
  have hne : hi - lo ≠ 0 := hdiff.ne'
  let w : Bool → ℝ := fun b ↦ if b then (ξ - lo) / (hi - lo) else (hi - ξ) / (hi - lo)
  have hw_pos : ∀ b ∈ (Finset.univ : Finset Bool), 0 < w b := fun b _ ↦ by
    cases b <;> simp only [w, Bool.false_eq_true, ↓reduceIte]
    · exact div_pos (sub_pos.2 hhi) hdiff
    · exact div_pos (sub_pos.2 hlo) hdiff
  have hw_sum : ∑ b ∈ (Finset.univ : Finset Bool), w b = 1 := by
    simp only [Fintype.sum_bool, w, ↓reduceIte, Bool.false_eq_true]; field_simp [hne]; ring
  have hcomb : ∑ b ∈ (Finset.univ : Finset Bool), w b • f b = e1 ξ := by
    apply eq_of_coord_zero
    rw [sum_eval_zero, Fintype.sum_bool]
    simp only [PiLp.smul_apply, smul_eq_mul, w, f, ↓reduceIte, Bool.false_eq_true, e1_apply]
    field_simp [hne]; ring
  rw [← hcomb]
  exact posWeight_convexComb_mem_intrinsicInterior ⟨true, Finset.mem_univ _⟩ f w hw_pos hw_sum

end OneDimHelpers

/-! ## 2. Exact Closed-Form Solver for the 1D `M = 2` Single-Integrator Local OCP -/

section LocalOCPSolver

private def ceQ : Matrix (Fin 1) (Fin 1) ℝ := (1000 : ℝ) • 1
private def ceR : Matrix (Fin 1) (Fin 1) ℝ := 1
private def ceAlpha (r : ℝ) : ℝ := (2 / 3 : ℝ) * r
private def ceU : Set (EuclideanSpace ℝ (Fin 1)) := {u | ‖u‖ ≤ 2}
private def ceXiUnc (x₀ zbar u_prev : ℝ) : ℝ := x₀ + (2000 * (zbar - x₀) + 2 * u_prev) / 1001
private def ceU0 (x₀ zbar u_prev ξ : ℝ) : ℝ := (1000 * (zbar - x₀) + u_prev + 2 * (ξ - x₀)) / 1005
private def ceU1 (x₀ zbar u_prev ξ : ℝ) : ℝ := ξ - x₀ - ceU0 x₀ zbar u_prev ξ
private def ceOptCtrl (x₀ zbar u_prev ξ : ℝ) : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
  ![e1 (ceU0 x₀ zbar u_prev ξ), e1 (ceU1 x₀ zbar u_prev ξ)]

private lemma rollout_singleIntegrator_two (x₀ : ℝ) (u : Fin 2 → EuclideanSpace ℝ (Fin 1)) :
    agentRollout singleIntegratorDynamics (e1 x₀) (extendControl u) 2 =
      e1 (x₀ + u 0 0 + u 1 0) := by
  ext a; fin_cases a
  simp [singleIntegratorDynamics_def, extendControl_of_lt]

private lemma rollout_ceOptCtrl_two (x₀ zbar u_prev ξ : ℝ) :
    agentRollout singleIntegratorDynamics (e1 x₀)
        (extendControl (ceOptCtrl x₀ zbar u_prev ξ)) 2 = e1 ξ := by
  rw [rollout_singleIntegrator_two]; congr 1
  simp only [ceOptCtrl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    e1_apply, ceU1]; ring

private lemma ocpCost_singleIntegrator_two (x₀ zbar u_prev : ℝ)
    (u : Fin 2 → EuclideanSpace ℝ (Fin 1)) :
    ocpCost singleIntegratorDynamics ceQ ceR 2 (e1 x₀) (e1 zbar) (e1 u_prev) u =
      1000 * (x₀ - zbar) ^ 2 + (u 0 0 - u_prev) ^ 2 +
        1000 * (x₀ + u 0 0 - zbar) ^ 2 + (u 1 0 - u 0 0) ^ 2 := by
  rw [ocpCost_def, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, lt_self_iff_false, zero_lt_one, ↓reduceDIte,
    agentRollout_zero, agentRollout_succ, singleIntegratorDynamics_def,
    Nat.sub_self, ceQ, ceR, quadNormSq_scale_one, quadNormSq_one_fin1, PiLp.sub_apply,
    PiLp.add_apply, e1_apply]
  rw [extendControl_of_lt u (by decide : 0 < 2)]
  change 1000 * (x₀ - zbar) ^ 2 + (u 0 0 - u_prev) ^ 2 +
      (1000 * (x₀ + u 0 0 - zbar) ^ 2 + (u 1 0 - u 0 0) ^ 2) = _
  ring

private lemma ocpCost_sub_opt_eq (x₀ zbar u_prev ξ_star : ℝ)
    (u : Fin 2 → EuclideanSpace ℝ (Fin 1)) :
    let ξ := x₀ + u 0 0 + u 1 0
    let u₀s := ceU0 x₀ zbar u_prev ξ_star
    ocpCost singleIntegratorDynamics ceQ ceR 2 (e1 x₀) (e1 zbar) (e1 u_prev) u -
      ocpCost singleIntegratorDynamics ceQ ceR 2 (e1 x₀) (e1 zbar) (e1 u_prev)
        (ceOptCtrl x₀ zbar u_prev ξ_star) =
      (2002 / 1005 : ℝ) * (ξ_star - ceXiUnc x₀ zbar u_prev) * (ξ - ξ_star) +
        1001 * (u 0 0 - u₀s) ^ 2 + (2 * (u 0 0 - u₀s) - (ξ - ξ_star)) ^ 2 := by
  dsimp only
  rw [ocpCost_singleIntegrator_two, ocpCost_singleIntegrator_two]
  simp only [ceOptCtrl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    e1_apply, ceU1, ceU0, ceXiUnc]; ring

private lemma solve_localOCP_1d {x₀ zbar u_prev C_lo C_hi ξ_star : ℝ}
    (hlo : max C_lo (zbar - (2 / 3 : ℝ) * |x₀ - zbar|) ≤ ξ_star)
    (hhi : ξ_star ≤ min C_hi (zbar + (2 / 3 : ℝ) * |x₀ - zbar|))
    (hopt : ∀ ξ ∈ Icc (max C_lo (zbar - (2 / 3 : ℝ) * |x₀ - zbar|))
        (min C_hi (zbar + (2 / 3 : ℝ) * |x₀ - zbar|)),
      0 ≤ (ξ_star - ceXiUnc x₀ zbar u_prev) * (ξ - ξ_star))
    (hu0 : |ceU0 x₀ zbar u_prev ξ_star| ≤ 2) (hu1 : |ceU1 x₀ zbar u_prev ξ_star| ≤ 2) :
    let C : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Icc C_lo C_hi}
    let u_star := ceOptCtrl x₀ zbar u_prev ξ_star
    IsOCPPrimaryOptimal singleIntegratorDynamics Set.univ ceU ceQ ceR ceAlpha 2
      (e1 x₀) (e1 zbar) (e1 u_prev) C u_star ∧
    primaryOptimalTerminalSet singleIntegratorDynamics Set.univ ceU ceQ ceR ceAlpha 2
      (e1 x₀) (e1 zbar) (e1 u_prev) C = {e1 ξ_star} := by
  intro C u_star
  have hmem_fe : ∀ u : Fin 2 → EuclideanSpace ℝ (Fin 1),
      IsOCPFeasible singleIntegratorDynamics Set.univ ceU ceAlpha 2 (e1 x₀) (e1 zbar) C u →
      x₀ + u 0 0 + u 1 0 ∈ Icc (max C_lo (zbar - (2 / 3 : ℝ) * |x₀ - zbar|))
          (min C_hi (zbar + (2 / 3 : ℝ) * |x₀ - zbar|)) := by
    intro u hu
    have hC : e1 (x₀ + u 0 0 + u 1 0) ∈ C := rollout_singleIntegrator_two x₀ u ▸ hu.2.1.2
    have hα : ‖e1 (x₀ + u 0 0 + u 1 0) - e1 zbar‖ ≤ ceAlpha ‖e1 x₀ - e1 zbar‖ :=
      rollout_singleIntegrator_two x₀ u ▸ hu.2.2
    have habs : |x₀ + u 0 0 + u 1 0 - zbar| ≤ (2 / 3 : ℝ) * |x₀ - zbar| := by
      simpa only [norm_eq_abs_zero, PiLp.sub_apply, e1_apply, ceAlpha] using hα
    rw [abs_le] at habs
    exact ⟨max_le hC.1 (by linarith), le_min hC.2 (by linarith)⟩
  have hfeas_star :
      IsOCPFeasible singleIntegratorDynamics Set.univ ceU ceAlpha 2 (e1 x₀) (e1 zbar) C u_star := by
    refine ⟨fun k ↦ ⟨trivial, ?_⟩, ⟨trivial, ?_⟩, ?_⟩
    · fin_cases k
      · change ‖u_star 0‖ ≤ 2
        simpa only [u_star, ceOptCtrl, Matrix.cons_val_zero, norm_e1] using hu0
      · change ‖u_star 1‖ ≤ 2
        simpa only [u_star, ceOptCtrl, Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_e1]
          using hu1
    · rw [rollout_ceOptCtrl_two]; exact ⟨(le_max_left _ _).trans hlo, hhi.trans (min_le_left _ _)⟩
    · rw [rollout_ceOptCtrl_two]; simp only [norm_eq_abs_zero, PiLp.sub_apply, e1_apply, ceAlpha]
      rw [abs_le]
      exact ⟨by linarith [(le_max_right _ _).trans hlo], by linarith [hhi.trans (min_le_right _ _)]⟩
  have hopt_star : IsOCPPrimaryOptimal singleIntegratorDynamics Set.univ ceU ceQ ceR ceAlpha 2
      (e1 x₀) (e1 zbar) (e1 u_prev) C u_star := by
    refine ⟨hfeas_star, fun u hu ↦ ?_⟩
    have hdiff := ocpCost_sub_opt_eq x₀ zbar u_prev ξ_star u
    have h1 : 0 ≤ (2002 / 1005 : ℝ) * (ξ_star - ceXiUnc x₀ zbar u_prev) *
        (x₀ + u 0 0 + u 1 0 - ξ_star) := by
      rw [mul_assoc]; exact mul_nonneg (by norm_num) (hopt _ (hmem_fe u hu))
    nlinarith [sq_nonneg (u 0 0 - ceU0 x₀ zbar u_prev ξ_star),
      sq_nonneg (2 * (u 0 0 - ceU0 x₀ zbar u_prev ξ_star) - (x₀ + u 0 0 + u 1 0 - ξ_star))]
  refine ⟨hopt_star, ?_⟩
  ext y; simp only [mem_primaryOptimalTerminalSet_iff, mem_singleton_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hle1 := hu.2 u_star hfeas_star; have hle2 := hopt_star.2 u hu.1
    have hdiff := ocpCost_sub_opt_eq x₀ zbar u_prev ξ_star u
    have h1 : 0 ≤ (2002 / 1005 : ℝ) * (ξ_star - ceXiUnc x₀ zbar u_prev) *
        (x₀ + u 0 0 + u 1 0 - ξ_star) := by
      rw [mul_assoc]; exact mul_nonneg (by norm_num) (hopt _ (hmem_fe u hu.1))
    have hsq1 : (u 0 0 - ceU0 x₀ zbar u_prev ξ_star) ^ 2 = 0 := by
      nlinarith [sq_nonneg (u 0 0 - ceU0 x₀ zbar u_prev ξ_star),
        sq_nonneg (2 * (u 0 0 - ceU0 x₀ zbar u_prev ξ_star) - (x₀ + u 0 0 + u 1 0 - ξ_star))]
    have hu0eq : u 0 0 = ceU0 x₀ zbar u_prev ξ_star := sub_eq_zero.1 (sq_eq_zero_iff.1 hsq1)
    have hsq2 : (2 * (u 0 0 - ceU0 x₀ zbar u_prev ξ_star) - (x₀ + u 0 0 + u 1 0 - ξ_star)) ^ 2 =
        0 := by
      nlinarith [sq_nonneg (2 * (u 0 0 - ceU0 x₀ zbar u_prev ξ_star) -
        (x₀ + u 0 0 + u 1 0 - ξ_star))]
    have hξeq : x₀ + u 0 0 + u 1 0 = ξ_star := by linarith [sq_eq_zero_iff.1 hsq2]
    rw [rollout_singleIntegrator_two, hξeq]
  · rintro rfl; exact ⟨u_star, hopt_star, rollout_ceOptCtrl_two x₀ zbar u_prev ξ_star⟩

private lemma solve_localOCP_singleton {x₀ u_prev : ℝ} (hup : |u_prev| ≤ 1) :
    let C : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Icc x₀ x₀}
    let u_star := ceOptCtrl x₀ x₀ u_prev x₀
    IsOCPPrimaryOptimal singleIntegratorDynamics Set.univ ceU ceQ ceR ceAlpha 2
      (e1 x₀) (e1 x₀) (e1 u_prev) C u_star ∧
    primaryOptimalTerminalSet singleIntegratorDynamics Set.univ ceU ceQ ceR ceAlpha 2
      (e1 x₀) (e1 x₀) (e1 u_prev) C = {e1 x₀} := by
  have hopt : ∀ ξ ∈ Icc (max x₀ (x₀ - (2 / 3 : ℝ) * |x₀ - x₀|))
      (min x₀ (x₀ + (2 / 3 : ℝ) * |x₀ - x₀|)),
      0 ≤ (x₀ - ceXiUnc x₀ x₀ u_prev) * (ξ - x₀) := by
    intro ξ hξ
    simp only [sub_self, abs_zero, mul_zero, sub_zero, add_zero, max_self, min_self, mem_Icc] at hξ
    rw [le_antisymm hξ.2 hξ.1, sub_self, mul_zero]
  rw [abs_le] at hup
  exact solve_localOCP_1d (by simp) (by simp) hopt
    (by rw [ceU0, abs_le]; constructor <;> linarith)
    (by rw [ceU1, ceU0, abs_le]; constructor <;> linarith)

end LocalOCPSolver

/-! ## 3. Cycle Sequence, 10-Periodic Digraph, and Closed-Form Trajectory -/

section CycleAndTrajectory

private def ceTriple : ℕ → ℝ × ℝ × ℝ
  | 0 => (1 / 100, 99 / 100, 1)
  | m + 1 =>
    let p := ceTriple m
    ((p.2.2 - p.2.1) / 3, p.2.2 - p.1 / 3, p.2.2 - (5 / 18 : ℝ) * p.1)

private def ceA (m : ℕ) : ℝ := (ceTriple m).1
private def ceB (m : ℕ) : ℝ := (ceTriple m).2.1
private def ceC (m : ℕ) : ℝ := (ceTriple m).2.2
private lemma ceA_zero : ceA 0 = 1 / 100 := rfl
private lemma ceB_zero : ceB 0 = 99 / 100 := rfl
private lemma ceC_zero : ceC 0 = 1 := rfl
private lemma ceA_succ (m : ℕ) : ceA (m + 1) = (ceC m - ceB m) / 3 := rfl
private lemma ceB_succ (m : ℕ) : ceB (m + 1) = ceC m - ceA m / 3 := rfl
private lemma ceC_succ (m : ℕ) : ceC (m + 1) = ceC m - (5 / 18 : ℝ) * ceA m := rfl

private lemma ceCycle_invariants (m : ℕ) :
    0 < ceA m ∧ ceA m ≤ 1 / 100 ∧
    ceA m / 6 ≤ ceC m - ceB m ∧ ceC m - ceB m ≤ ceA m ∧
    99 / 100 + (ceA m + (ceC m - ceB m)) / 2 ≤ ceC m ∧ ceC m ≤ 1 := by
  induction m with
  | zero => simp only [ceA_zero, ceB_zero, ceC_zero]; norm_num
  | succ m ih =>
    rcases ih with ⟨ha_pos, ha_le, hcb_lo, hcb_hi, hc_lo, hc_hi⟩
    rw [ceA_succ, ceB_succ, ceC_succ]
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma ceA_succ_ge (m : ℕ) : ceA m / 18 ≤ ceA (m + 1) := by
  have h := ceCycle_invariants m; rw [ceA_succ]; linarith

private def ceNear0 (m : ℕ) : Fin 8 := if m % 2 = 0 then 3 else 4
private def ceNear1 (m : ℕ) : Fin 8 := if m % 2 = 0 then 4 else 3

private def ceGraphAdj (m s : ℕ) (u v : Fin 8) : Prop :=
  if s = 0 then
    (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ ((u = 0 ∨ u = 5 ∨ u = 6 ∨ u = 7) ∧ v = ceNear0 m)
  else if s = 1 then (u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 5) ∧ v = ceNear1 m
  else if s = 2 then u = ceNear0 m ∧ v = 5
  else if s = 3 then u = ceNear0 m ∧ v = 6
  else if s = 4 then u = ceNear0 m ∧ v = 7
  else False

/-- The 10-periodic time-varying communication digraph on 8 agents for the Theorem 2
counterexample. -/
def theorem2CounterexampleGraph (j : ℕ) : _root_.Digraph (Fin 8) where
  Adj u v := ceGraphAdj (j / 5) (j % 5) u v

private lemma ceGraph_adj_step (m s : ℕ) (hs : s < 5) (u v : Fin 8) :
    (theorem2CounterexampleGraph (5 * m + s)).Adj u v ↔ ceGraphAdj m s u v := by
  have hdiv : (5 * m + s) / 5 = m := by omega
  have hmod : (5 * m + s) % 5 = s := by omega
  change ceGraphAdj ((5 * m + s) / 5) ((5 * m + s) % 5) u v ↔ ceGraphAdj m s u v
  rw [hdiv, hmod]

private lemma ceGraph_hasJointSpanningTree :
    Digraph.HasJointSpanningTree theorem2CounterexampleGraph 10 := by
  refine ⟨by decide, fun j ↦ ⟨0, fun v ↦ ?_⟩⟩
  set m : ℕ := (j + 4) / 5
  have hedge : ∀ s < 5, ∀ u w, ceGraphAdj m s u w →
      (Digraph.unionWindow theorem2CounterexampleGraph j 10).Adj u w := fun s hs u w hadj ↦
    ⟨5 * m + s, by rw [Finset.mem_Ico]; omega, (ceGraph_adj_step m s hs u w).2 hadj⟩
  have h0_p0 : (Digraph.unionWindow theorem2CounterexampleGraph j 10).Adj 0 (ceNear0 m) :=
    hedge 0 (by decide) 0 (ceNear0 m) (by simp [ceGraphAdj])
  have h0_p1 : (Digraph.unionWindow theorem2CounterexampleGraph j 10).Adj 0 (ceNear1 m) :=
    hedge 1 (by decide) 0 (ceNear1 m) (by simp [ceGraphAdj])
  have hpar : m % 2 = 0 ∨ m % 2 = 1 := by omega
  fin_cases v
  · exact .refl
  · exact .single (hedge 0 (by decide) 0 1 (by simp [ceGraphAdj]))
  · exact .single (hedge 0 (by decide) 0 2 (by simp [ceGraphAdj]))
  · rcases hpar with hp | hp
    · exact .single (by simpa [ceNear0, hp] using h0_p0)
    · exact .single (by simpa [ceNear1, hp] using h0_p1)
  · rcases hpar with hp | hp
    · exact .single (by simpa [ceNear1, hp] using h0_p1)
    · exact .single (by simpa [ceNear0, hp] using h0_p0)
  · exact .tail (.single h0_p0) (hedge 2 (by decide) (ceNear0 m) 5 (by simp [ceGraphAdj]))
  · exact .tail (.single h0_p0) (hedge 3 (by decide) (ceNear0 m) 6 (by simp [ceGraphAdj]))
  · exact .tail (.single h0_p0) (hedge 4 (by decide) (ceNear0 m) 7 (by simp [ceGraphAdj]))

private def ceCoord (m s : ℕ) (i : Fin 8) : ℝ :=
  if i = ceNear0 m then if s = 0 then ceA m else ceB (m + 1)
  else if i = ceNear1 m then if s ≤ 1 then ceB m else ceA (m + 1)
  else if i = 5 then if s ≤ 2 then ceC m else ceC (m + 1)
  else if i = 6 then if s ≤ 3 then ceC m else ceC (m + 1)
  else if i = 7 then ceC m
  else 0

/-- The explicit closed-form 8-agent 1D trajectory for the Theorem 2 counterexample. -/
def theorem2CounterexampleState (j : ℕ) : AgentState 8 1 :=
  WithLp.toLp 2 fun i : Fin 8 ↦ e1 (ceCoord (j / 5) (j % 5) i)

private lemma ceState_step (m s : ℕ) (hs : s < 5) (i : Fin 8) :
    theorem2CounterexampleState (5 * m + s) i = e1 (ceCoord m s i) := by
  have hdiv : (5 * m + s) / 5 = m := by omega
  have hmod : (5 * m + s) % 5 = s := by omega
  change e1 (ceCoord ((5 * m + s) / 5) ((5 * m + s) % 5) i) = e1 (ceCoord m s i)
  rw [hdiv, hmod]

private lemma ceState_coord_step (m s : ℕ) (hs : s < 5) (i : Fin 8) :
    theorem2CounterexampleState (5 * m + s) i 0 = ceCoord m s i := by
  rw [ceState_step m s hs i, e1_apply]

private lemma ceState_in_unit (j : ℕ) (i : Fin 8) :
    0 ≤ theorem2CounterexampleState j i 0 ∧ theorem2CounterexampleState j i 0 ≤ 1 := by
  have hj : j = 5 * (j / 5) + j % 5 := (Nat.div_add_mod j 5).symm
  rw [hj, ceState_coord_step (j / 5) (j % 5) (Nat.mod_lt j (by decide)) i]
  have hm := ceCycle_invariants (j / 5); have hm1 := ceCycle_invariants (j / 5 + 1)
  dsimp only [ceCoord]; split_ifs <;> constructor <;> linarith

private lemma ceState_diam_ge (j : ℕ) :
    (9 / 10 : ℝ) ≤ disagreementDiam (theorem2CounterexampleState j) := by
  set m := j / 5; set s := j % 5
  have hs : s < 5 := Nat.mod_lt j (by decide)
  have hj : j = 5 * m + s := (Nat.div_add_mod j 5).symm
  have hm := ceCycle_invariants m
  have hp : m % 2 = 0 ∨ m % 2 = 1 := by omega
  have h0 : theorem2CounterexampleState j 0 = e1 0 := by
    rw [hj, ceState_step m s hs 0]
    rcases hp with hp | hp <;> simp [ceCoord, ceNear0, ceNear1, hp]
  have h7 : theorem2CounterexampleState j 7 = e1 (ceC m) := by
    rw [hj, ceState_step m s hs 7]
    rcases hp with hp | hp <;> simp [ceCoord, ceNear0, ceNear1, hp]
  have hle := norm_sub_le_disagreementDiam (theorem2CounterexampleState j) 7 0
  rw [h7, h0, norm_eq_abs_zero, PiLp.sub_apply, e1_apply, e1_apply, sub_zero,
    abs_of_nonneg (by linarith)] at hle
  linarith

private lemma ceState_not_consensus :
    ¬ AchievesAsymptoticConsensus theorem2CounterexampleState := fun hcons ↦ by
  have hge : (9 / 10 : ℝ) ≤ 0 :=
    ge_of_tendsto hcons (Filter.Eventually.of_forall ceState_diam_ge)
  linarith

private def ceUPrev : ℕ → Fin 8 → EuclideanSpace ℝ (Fin 1)
  | 0 => fun _ ↦ e1 0
  | j + 1 => fun i ↦ e1 (ceU1
      (theorem2CounterexampleState j i 0)
      (localBarycenter (theorem2CounterexampleGraph j) (theorem2CounterexampleState j) i 0)
      (ceUPrev j i 0) (theorem2CounterexampleState (j + 1) i 0))

private def ceCtrl (j : ℕ) (i : Fin 8) : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
  ceOptCtrl (theorem2CounterexampleState j i 0)
    (localBarycenter (theorem2CounterexampleGraph j) (theorem2CounterexampleState j) i 0)
    (ceUPrev j i 0) (theorem2CounterexampleState (j + 1) i 0)

private lemma ceUPrev_succ_eq (j : ℕ) (i : Fin 8) :
    ceUPrev (j + 1) i = ceCtrl j i ⟨1, by decide⟩ := rfl

end CycleAndTrajectory

/-! ## 4. Substep Verification: Local Hulls, `u_prev` Invariants, and Primary Optimality -/

section SubstepVerification

private def ceStepOK (j : ℕ) (i : Fin 8) : Prop :=
  let G := theorem2CounterexampleGraph
  let z := theorem2CounterexampleState
  IsOCPPrimaryOptimal singleIntegratorDynamics Set.univ ceU ceQ ceR ceAlpha 2
    (z j i) (localBarycenter (G j) (z j) i) (ceUPrev j i) (localHull (G j) (z j) i)
    (ceCtrl j i) ∧
  primaryOptimalTerminalSet singleIntegratorDynamics Set.univ ceU ceQ ceR ceAlpha 2
    (z j i) (localBarycenter (G j) (z j) i) (ceUPrev j i) (localHull (G j) (z j) i) =
    {z (j + 1) i} ∧
  SatisfiesRIExistence (localHull (G j) (z j) i)
    (primaryOptimalTerminalSet singleIntegratorDynamics Set.univ ceU ceQ ceR ceAlpha 2
      (z j i) (localBarycenter (G j) (z j) i) (ceUPrev j i) (localHull (G j) (z j) i)) ∧
  |(ceCtrl j i 0) 0| ≤ 1

private lemma ceStep_active_of_1d {j : ℕ} {i : Fin 8} {x₀ zbar C_lo C_hi ξ_star : ℝ}
    (hzi : theorem2CounterexampleState j i 0 = x₀)
    (hzi' : theorem2CounterexampleState (j + 1) i 0 = ξ_star)
    (hbar : localBarycenter (theorem2CounterexampleGraph j)
      (theorem2CounterexampleState j) i = e1 zbar)
    (hhull : localHull (theorem2CounterexampleGraph j) (theorem2CounterexampleState j) i =
      {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc C_lo C_hi})
    (hlo : max C_lo (zbar - (2 / 3 : ℝ) * |x₀ - zbar|) ≤ ξ_star)
    (hhi : ξ_star ≤ min C_hi (zbar + (2 / 3 : ℝ) * |x₀ - zbar|))
    (hopt : ∀ ξ ∈ Icc (max C_lo (zbar - (2 / 3 : ℝ) * |x₀ - zbar|))
        (min C_hi (zbar + (2 / 3 : ℝ) * |x₀ - zbar|)),
      0 ≤ (ξ_star - ceXiUnc x₀ zbar (ceUPrev j i 0)) * (ξ - ξ_star))
    (hu0 : |ceU0 x₀ zbar (ceUPrev j i 0) ξ_star| ≤ 1)
    (hu1 : |ceU1 x₀ zbar (ceUPrev j i 0) ξ_star| ≤ 2)
    (hClo : C_lo < ξ_star) (hChi : ξ_star < C_hi) :
    ceUPrev (j + 1) i 0 = ceU1 x₀ zbar (ceUPrev j i 0) ξ_star ∧ ceStepOK j i := by
  have hsolve := solve_localOCP_1d hlo hhi hopt (hu0.trans (by norm_num)) hu1
  have hzi_e : theorem2CounterexampleState j i = e1 x₀ := by
    rw [← e1_eta (theorem2CounterexampleState j i), hzi]
  have hzi'_e : theorem2CounterexampleState (j + 1) i = e1 ξ_star := by
    rw [← e1_eta (theorem2CounterexampleState (j + 1) i), hzi']
  have hup_e : ceUPrev j i = e1 (ceUPrev j i 0) := (e1_eta _).symm
  have hctrl : ceCtrl j i = ceOptCtrl x₀ zbar (ceUPrev j i 0) ξ_star := by
    dsimp only [ceCtrl]; rw [hzi, hbar, e1_apply, hzi']
  have hup_next : ceUPrev (j + 1) i 0 = ceU1 x₀ zbar (ceUPrev j i 0) ξ_star := by
    change ceU1 (theorem2CounterexampleState j i 0)
      (localBarycenter (theorem2CounterexampleGraph j) (theorem2CounterexampleState j) i 0)
      (ceUPrev j i 0) (theorem2CounterexampleState (j + 1) i 0) = _
    rw [hzi, hbar, e1_apply, hzi']
  have hset : primaryOptimalTerminalSet singleIntegratorDynamics Set.univ ceU ceQ ceR ceAlpha 2
      (theorem2CounterexampleState j i)
      (localBarycenter (theorem2CounterexampleGraph j) (theorem2CounterexampleState j) i)
      (ceUPrev j i) (localHull (theorem2CounterexampleGraph j) (theorem2CounterexampleState j) i) =
      {theorem2CounterexampleState (j + 1) i} := by
    rw [hzi_e, hbar, hup_e, hhull, hzi'_e]; exact hsolve.2
  refine ⟨hup_next, ?_, hset, ?_, ?_⟩
  · rw [hzi_e, hbar, hup_e, hhull, hctrl]; exact hsolve.1
  · intro _; rw [hset, hhull, hzi'_e]
    exact ⟨e1 ξ_star, rfl, e1_mem_intrinsicInterior_Icc hClo hChi⟩
  · rw [hctrl]; simpa only [ceOptCtrl, Matrix.cons_val_zero, e1_apply] using hu0

private lemma ceStep_idle_ok (j : ℕ) (i : Fin 8)
    (hnb :
      let _ := Classical.decRel (theorem2CounterexampleGraph j).Adj
      ∀ k ∈ (theorem2CounterexampleGraph j).closedInNeighbors i,
        theorem2CounterexampleState j k = theorem2CounterexampleState j i)
    (hstay : theorem2CounterexampleState (j + 1) i = theorem2CounterexampleState j i)
    (hup : |ceUPrev j i 0| ≤ 1) :
    ceUPrev (j + 1) i 0 = -ceUPrev j i 0 / 1005 ∧ ceStepOK j i := by
  let G := theorem2CounterexampleGraph; let z := theorem2CounterexampleState
  let _ := Classical.decRel (G j).Adj
  have hbar : localBarycenter (G j) (z j) i = z j i := by
    rw [localBarycenter_def]
    have hsum : ∑ k ∈ (G j).closedInNeighbors i, z j k =
        ((G j).closedInNeighbors i).card • z j i := by
      rw [← Finset.sum_const]; exact Finset.sum_congr rfl fun k hk ↦ hnb k hk
    rw [hsum, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 ((G j).closedInNeighbors_nonempty i).card_ne_zero),
      one_smul]
  have hhull : localHull (G j) (z j) i =
      {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (z j i 0) (z j i 0)} := by
    rw [localHull_def]
    refine convexHull_finset_eq_Icc _ _ le_rfl
      (fun k hk ↦ by rw [hnb k hk]; exact ⟨le_rfl, le_rfl⟩)
      ⟨i, ((G j).mem_closedInNeighbors_iff i i).2 (Or.inl rfl), rfl⟩
      ⟨i, ((G j).mem_closedInNeighbors_iff i i).2 (Or.inl rfl), rfl⟩
  have hup_next : ceUPrev (j + 1) i 0 = -ceUPrev j i 0 / 1005 := by
    change ceU1 (z j i 0) (localBarycenter (G j) (z j) i 0) (ceUPrev j i 0) (z (j + 1) i 0) = _
    rw [hbar, hstay]; simp only [ceU1, ceU0]; ring
  have hsolve := solve_localOCP_singleton (x₀ := z j i 0) (u_prev := ceUPrev j i 0) hup
  have hctrl_eq : ceCtrl j i = ceOptCtrl (z j i 0) (z j i 0) (ceUPrev j i 0) (z j i 0) := by
    dsimp only [ceCtrl]; rw [hbar, hstay]
  refine ⟨hup_next, ?_, ?_, ?_, ?_⟩
  · change IsOCPPrimaryOptimal _ _ _ _ _ _ _ (z j i) _ _ _ _
    rw [hbar, hhull, hctrl_eq, ← e1_eta (z j i), ← e1_eta (ceUPrev j i)]; exact hsolve.1
  · change primaryOptimalTerminalSet _ _ _ _ _ _ _ (z j i) _ _ _ = {z (j + 1) i}
    rw [hbar, hhull, hstay, ← e1_eta (z j i), ← e1_eta (ceUPrev j i)]; exact hsolve.2
  · intro hnt; exfalso; rw [localHull_nontrivial_iff] at hnt
    obtain ⟨k, hk, hne⟩ := hnt
    exact hne (hnb k (((G j).mem_closedInNeighbors_iff i k).2
      (.inr ((Digraph.mem_inNeighbors_iff _ _ _).1 hk))))
  · rw [hctrl_eq]
    simp only [ceOptCtrl, Matrix.cons_val_zero, e1_apply, ceU0, sub_self, mul_zero, zero_add,
      add_zero, abs_le]
    have hup' := abs_le.1 hup
    constructor <;> linarith

private lemma ceStep_s0_active (m : ℕ) (hup : |ceUPrev (5 * m) (ceNear0 m) 0| ≤ 1) :
    |ceUPrev (5 * m + 1) (ceNear0 m) 0| ≤ 1 ∧ ceStepOK (5 * m) (ceNear0 m) := by
  let G := theorem2CounterexampleGraph; let z := theorem2CounterexampleState
  let _ := Classical.decRel (G (5 * m)).Adj
  have hm := ceCycle_invariants m
  have hp : m % 2 = 0 ∨ m % 2 = 1 := by omega
  have hnb : (G (5 * m)).closedInNeighbors (ceNear0 m) = {0, ceNear0 m, 5, 6, 7} := by
    ext k; rw [_root_.Digraph.mem_closedInNeighbors_iff]
    have hadj := ceGraph_adj_step m 0 (by decide) k (ceNear0 m)
    rw [Nat.add_zero] at hadj; rw [hadj]
    rcases hp with hp | hp <;> fin_cases k <;> simp [ceNear0, ceGraphAdj, hp]
  have hz0 : z (5 * m) 0 0 = 0 := by
    have := ceState_coord_step m 0 (by decide) 0
    rcases hp with hp | hp <;> simpa [ceCoord, ceNear0, ceNear1, hp] using this
  have hzi : z (5 * m) (ceNear0 m) 0 = ceA m := by
    simpa [ceCoord] using ceState_coord_step m 0 (by decide) (ceNear0 m)
  have hz5 : z (5 * m) 5 0 = ceC m := by
    have := ceState_coord_step m 0 (by decide) 5
    rcases hp with hp | hp <;> simpa [ceCoord, ceNear0, ceNear1, hp] using this
  have hz6 : z (5 * m) 6 0 = ceC m := by
    have := ceState_coord_step m 0 (by decide) 6
    rcases hp with hp | hp <;> simpa [ceCoord, ceNear0, ceNear1, hp] using this
  have hz7 : z (5 * m) 7 0 = ceC m := by
    have := ceState_coord_step m 0 (by decide) 7
    rcases hp with hp | hp <;> simpa [ceCoord, ceNear0, ceNear1, hp] using this
  have hzi' : z (5 * m + 1) (ceNear0 m) 0 = ceB (m + 1) := by
    simpa [ceCoord] using ceState_coord_step m 1 (by decide) (ceNear0 m)
  have hbar : localBarycenter (G (5 * m)) (z (5 * m)) (ceNear0 m) =
      e1 ((ceA m + 3 * ceC m) / 5) := by
    apply eq_of_coord_zero
    rw [localBarycenter_def, hnb, PiLp.smul_apply, smul_eq_mul, sum_eval_zero]
    have hcard : ({0, ceNear0 m, 5, 6, 7} : Finset (Fin 8)).card = 5 := by
      rcases hp with hp | hp <;> simp [ceNear0, hp]
    have hsum : ∑ k ∈ ({0, ceNear0 m, 5, 6, 7} : Finset (Fin 8)), z (5 * m) k 0 =
        ceA m + 3 * ceC m := by
      rcases hp with hp | hp
      · have h3 : z (5 * m) 3 0 = ceA m := by simpa [ceNear0, hp] using hzi
        simp only [ceNear0, hp, ↓reduceIte, Finset.sum_insert, Finset.mem_insert,
          Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, Finset.sum_singleton]
        linarith [hz0, h3, hz5, hz6, hz7]
      · have h4 : z (5 * m) 4 0 = ceA m := by simpa [ceNear0, hp] using hzi
        simp only [ceNear0, hp, Nat.one_ne_zero, ↓reduceIte, Finset.sum_insert, Finset.mem_insert,
          Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, Finset.sum_singleton]
        linarith [hz0, h4, hz5, hz6, hz7]
    rw [hcard, hsum, e1_apply]; ring
  have hhull : localHull (G (5 * m)) (z (5 * m)) (ceNear0 m) =
      {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc 0 (ceC m)} := by
    rw [localHull_def, hnb]
    refine convexHull_finset_eq_Icc _ _ (by linarith) ?_ ⟨0, by simp, hz0⟩ ⟨5, by simp, hz5⟩
    intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · rw [hz0]; exact ⟨le_rfl, by linarith⟩
    · rw [hzi]; exact ⟨by linarith, by linarith⟩
    · rw [hz5]; exact ⟨by linarith, le_rfl⟩
    · rw [hz6]; exact ⟨by linarith, le_rfl⟩
    · rw [hz7]; exact ⟨by linarith, le_rfl⟩
  set zbar := (ceA m + 3 * ceC m) / 5
  have habs_xz : |ceA m - zbar| = zbar - ceA m := by
    rw [abs_of_neg (by dsimp [zbar]; linarith)]; ring
  have hhi_eq : min (ceC m) (zbar + (2 / 3 : ℝ) * |ceA m - zbar|) = ceB (m + 1) := by
    rw [habs_xz, ceB_succ]
    have : zbar + (2 / 3 : ℝ) * (zbar - ceA m) = ceC m - ceA m / 3 := by dsimp [zbar]; ring
    rw [this, min_eq_right (by linarith)]
  rw [abs_le] at hup
  have hunc_ge : ceB (m + 1) ≤ ceXiUnc (ceA m) zbar (ceUPrev (5 * m) (ceNear0 m) 0) := by
    rw [ceB_succ, ceXiUnc]; dsimp [zbar]; linarith
  have hu1_one : |ceU1 (ceA m) zbar (ceUPrev (5 * m) (ceNear0 m) 0) (ceB (m + 1))| ≤ 1 := by
    rw [ceU1, ceU0, ceB_succ, abs_le]; dsimp [zbar]; constructor <;> linarith
  have hres := ceStep_active_of_1d hzi hzi' hbar hhull
    (by rw [habs_xz, ceB_succ]; exact max_le (by linarith) (by dsimp [zbar]; linarith))
    (le_of_eq hhi_eq.symm)
    (fun ξ hξ ↦ mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hunc_ge)
      (sub_nonpos.2 (hhi_eq ▸ hξ.2)))
    (by rw [ceU0, ceB_succ, abs_le]; dsimp [zbar]; constructor <;> linarith)
    (hu1_one.trans (by norm_num))
    (by rw [ceB_succ]; linarith) (by rw [ceB_succ]; linarith)
  exact ⟨hres.1 ▸ hu1_one, hres.2⟩

private lemma ceStep_s1_active (m : ℕ) (hup : |ceUPrev (5 * m + 1) (ceNear1 m) 0| ≤ 1) :
    |ceUPrev (5 * m + 2) (ceNear1 m) 0| ≤ 1 ∧ ceStepOK (5 * m + 1) (ceNear1 m) := by
  let G := theorem2CounterexampleGraph; let z := theorem2CounterexampleState
  let _ := Classical.decRel (G (5 * m + 1)).Adj
  have hm := ceCycle_invariants m
  have hp : m % 2 = 0 ∨ m % 2 = 1 := by omega
  have hnb : (G (5 * m + 1)).closedInNeighbors (ceNear1 m) = {0, 1, 2, ceNear1 m, 5} := by
    ext k
    rw [_root_.Digraph.mem_closedInNeighbors_iff, ceGraph_adj_step m 1 (by decide) k (ceNear1 m)]
    rcases hp with hp | hp <;> fin_cases k <;> simp [ceNear1, ceGraphAdj, hp]
  have hz0 : z (5 * m + 1) 0 0 = 0 := by
    have := ceState_coord_step m 1 (by decide) 0
    rcases hp with hp | hp <;> simpa [ceCoord, ceNear0, ceNear1, hp] using this
  have hz1 : z (5 * m + 1) 1 0 = 0 := by
    have := ceState_coord_step m 1 (by decide) 1
    rcases hp with hp | hp <;> simpa [ceCoord, ceNear0, ceNear1, hp] using this
  have hz2 : z (5 * m + 1) 2 0 = 0 := by
    have := ceState_coord_step m 1 (by decide) 2
    rcases hp with hp | hp <;> simpa [ceCoord, ceNear0, ceNear1, hp] using this
  have hzi : z (5 * m + 1) (ceNear1 m) 0 = ceB m := by
    have := ceState_coord_step m 1 (by decide) (ceNear1 m)
    rcases hp with hp | hp <;> simpa [ceCoord, ceNear0, ceNear1, hp] using this
  have hz5 : z (5 * m + 1) 5 0 = ceC m := by
    have := ceState_coord_step m 1 (by decide) 5
    rcases hp with hp | hp <;> simpa [ceCoord, ceNear0, ceNear1, hp] using this
  have hzi' : z (5 * m + 2) (ceNear1 m) 0 = ceA (m + 1) := by
    have := ceState_coord_step m 2 (by decide) (ceNear1 m)
    rcases hp with hp | hp <;> simpa [ceCoord, ceNear0, ceNear1, hp] using this
  have hbar : localBarycenter (G (5 * m + 1)) (z (5 * m + 1)) (ceNear1 m) =
      e1 ((ceB m + ceC m) / 5) := by
    apply eq_of_coord_zero
    rw [localBarycenter_def, hnb, PiLp.smul_apply, smul_eq_mul, sum_eval_zero]
    have hcard : ({0, 1, 2, ceNear1 m, 5} : Finset (Fin 8)).card = 5 := by
      rcases hp with hp | hp <;> simp [ceNear1, hp]
    have hsum : ∑ k ∈ ({0, 1, 2, ceNear1 m, 5} : Finset (Fin 8)), z (5 * m + 1) k 0 =
        ceB m + ceC m := by
      rcases hp with hp | hp
      · have h4 : z (5 * m + 1) 4 0 = ceB m := by simpa [ceNear1, hp] using hzi
        simp only [ceNear1, hp, ↓reduceIte, Finset.sum_insert, Finset.mem_insert,
          Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, Finset.sum_singleton]
        linarith [hz0, hz1, hz2, h4, hz5]
      · have h3 : z (5 * m + 1) 3 0 = ceB m := by simpa [ceNear1, hp] using hzi
        simp only [ceNear1, hp, Nat.one_ne_zero, ↓reduceIte, Finset.sum_insert, Finset.mem_insert,
          Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, Finset.sum_singleton]
        linarith [hz0, hz1, hz2, h3, hz5]
    rw [hcard, hsum, e1_apply]; ring
  have hhull : localHull (G (5 * m + 1)) (z (5 * m + 1)) (ceNear1 m) =
      {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc 0 (ceC m)} := by
    rw [localHull_def, hnb]
    refine convexHull_finset_eq_Icc _ _ (by linarith) ?_ ⟨0, by simp, hz0⟩ ⟨5, by simp, hz5⟩
    intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · rw [hz0]; exact ⟨le_rfl, by linarith⟩
    · rw [hz1]; exact ⟨le_rfl, by linarith⟩
    · rw [hz2]; exact ⟨le_rfl, by linarith⟩
    · rw [hzi]; exact ⟨by linarith, by linarith⟩
    · rw [hz5]; exact ⟨by linarith, le_rfl⟩
  set zbar := (ceB m + ceC m) / 5
  have habs_xz : |ceB m - zbar| = ceB m - zbar := abs_of_nonneg (by dsimp [zbar]; linarith)
  have hlo_eq : max 0 (zbar - (2 / 3 : ℝ) * |ceB m - zbar|) = ceA (m + 1) := by
    rw [habs_xz, ceA_succ]
    have : zbar - (2 / 3 : ℝ) * (ceB m - zbar) = (ceC m - ceB m) / 3 := by dsimp [zbar]; ring
    rw [this, max_eq_right (by linarith)]
  rw [abs_le] at hup
  have hunc_le : ceXiUnc (ceB m) zbar (ceUPrev (5 * m + 1) (ceNear1 m) 0) ≤ ceA (m + 1) := by
    rw [ceA_succ, ceXiUnc]; dsimp [zbar]; linarith
  have hu1_one : |ceU1 (ceB m) zbar (ceUPrev (5 * m + 1) (ceNear1 m) 0) (ceA (m + 1))| ≤ 1 := by
    rw [ceU1, ceU0, ceA_succ, abs_le]; dsimp [zbar]; constructor <;> linarith
  have hres := ceStep_active_of_1d hzi hzi' hbar hhull
    (le_of_eq hlo_eq)
    (by rw [habs_xz, ceA_succ]; exact le_min (by linarith) (by dsimp [zbar]; linarith))
    (fun ξ hξ ↦ mul_nonneg (sub_nonneg.2 hunc_le) (sub_nonneg.2 (hlo_eq ▸ hξ.1)))
    (by rw [ceU0, ceA_succ, abs_le]; dsimp [zbar]; constructor <;> linarith)
    (hu1_one.trans (by norm_num))
    (by rw [ceA_succ]; linarith) (by rw [ceA_succ]; linarith)
  exact ⟨hres.1 ▸ hu1_one, hres.2⟩

private lemma ceStep_tail_active (m s : ℕ) (i : Fin 8)
    (hnb :
      let _ := Classical.decRel (theorem2CounterexampleGraph (5 * m + s)).Adj
      (theorem2CounterexampleGraph (5 * m + s)).closedInNeighbors i = {ceNear0 m, i})
    (hne : ceNear0 m ≠ i)
    (hzp : theorem2CounterexampleState (5 * m + s) (ceNear0 m) 0 = ceB (m + 1))
    (hzi : theorem2CounterexampleState (5 * m + s) i 0 = ceC m)
    (hzi' : theorem2CounterexampleState (5 * m + s + 1) i 0 = ceC (m + 1))
    (hup_lo : -ceA m ≤ ceUPrev (5 * m + s) i 0) (hup_hi : ceUPrev (5 * m + s) i 0 ≤ 0) :
    (-(ceA m / 8) ≤ ceUPrev (5 * m + s + 1) i 0 ∧ ceUPrev (5 * m + s + 1) i 0 ≤ 0) ∧
      ceStepOK (5 * m + s) i := by
  let G := theorem2CounterexampleGraph; let z := theorem2CounterexampleState
  let _ := Classical.decRel (G (5 * m + s)).Adj
  have hm := ceCycle_invariants m
  have hbar : localBarycenter (G (5 * m + s)) (z (5 * m + s)) i = e1 (ceC m - ceA m / 6) := by
    apply eq_of_coord_zero
    rw [localBarycenter_def, hnb, Finset.card_pair hne, Finset.sum_pair hne, PiLp.smul_apply,
      PiLp.add_apply, smul_eq_mul, hzp, hzi, ceB_succ, e1_apply]; ring
  have hhull : localHull (G (5 * m + s)) (z (5 * m + s)) i =
      {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (ceB (m + 1)) (ceC m)} := by
    rw [localHull_def, hnb]
    refine convexHull_finset_eq_Icc _ _ (by rw [ceB_succ]; linarith) ?_
      ⟨ceNear0 m, by simp, hzp⟩ ⟨i, by simp, hzi⟩
    intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · rw [hzp]; exact ⟨le_rfl, by rw [ceB_succ]; linarith⟩
    · rw [hzi]; exact ⟨by rw [ceB_succ]; linarith, le_rfl⟩
  set zbar := ceC m - ceA m / 6
  have habs_xz : |ceC m - zbar| = ceA m / 6 := by
    have : ceC m - zbar = ceA m / 6 := by dsimp [zbar]; ring
    rw [this, abs_of_pos (by linarith)]
  have hlo_eq : max (ceB (m + 1)) (zbar - (2 / 3 : ℝ) * |ceC m - zbar|) = ceC (m + 1) := by
    rw [habs_xz, ceB_succ, ceC_succ]
    have : zbar - (2 / 3 : ℝ) * (ceA m / 6) = ceC m - (5 / 18 : ℝ) * ceA m := by dsimp [zbar]; ring
    rw [this, max_eq_right (by linarith)]
  have hunc_le : ceXiUnc (ceC m) zbar (ceUPrev (5 * m + s) i 0) ≤ ceC (m + 1) := by
    rw [ceC_succ, ceXiUnc]; dsimp [zbar]; linarith
  have hu1_b : -(ceA m / 8) ≤ ceU1 (ceC m) zbar (ceUPrev (5 * m + s) i 0) (ceC (m + 1)) ∧
      ceU1 (ceC m) zbar (ceUPrev (5 * m + s) i 0) (ceC (m + 1)) ≤ 0 := by
    rw [ceU1, ceU0, ceC_succ]; dsimp [zbar]; constructor <;> linarith
  have hres := ceStep_active_of_1d hzi hzi' hbar hhull
    (le_of_eq hlo_eq)
    (by rw [habs_xz, ceC_succ]; exact le_min (by linarith) (by dsimp [zbar]; linarith))
    (fun ξ hξ ↦ mul_nonneg (sub_nonneg.2 hunc_le) (sub_nonneg.2 (hlo_eq ▸ hξ.1)))
    (by rw [ceU0, ceC_succ, abs_le]; dsimp [zbar]; constructor <;> linarith)
    (by rw [abs_le]; constructor <;> linarith [hu1_b.1, hu1_b.2])
    (by rw [ceB_succ, ceC_succ]; linarith) (by rw [ceC_succ]; linarith)
  exact ⟨hres.1 ▸ hu1_b, hres.2⟩

private def ceCycleUPrevInv (m : ℕ) : Prop :=
  ceUPrev (5 * m) 0 0 = 0 ∧ ceUPrev (5 * m) 1 0 = 0 ∧ ceUPrev (5 * m) 2 0 = 0 ∧
  |ceUPrev (5 * m) 3 0| ≤ 1 ∧ |ceUPrev (5 * m) 4 0| ≤ 1 ∧
  (-ceA m ≤ ceUPrev (5 * m) 5 0 ∧ ceUPrev (5 * m) 5 0 ≤ 0) ∧
  (0 ≤ ceUPrev (5 * m) 6 0 ∧ ceUPrev (5 * m) 6 0 ≤ ceA m) ∧
  (-(3 * ceA m) ≤ ceUPrev (5 * m) 7 0 ∧ ceUPrev (5 * m) 7 0 ≤ 0)

private lemma ceState_succ_four (m : ℕ) (i : Fin 8) :
    theorem2CounterexampleState (5 * m + 4 + 1) i = e1 (ceCoord (m + 1) 0 i) := by
  rw [show 5 * m + 4 + 1 = 5 * (m + 1) + 0 by omega]
  exact ceState_step (m + 1) 0 (by decide) i

private lemma ceStepOK_p0_eq {m s : ℕ} (hp : m % 2 = 0) :
    ceStepOK (5 * m + s) (ceNear0 m) ↔ ceStepOK (5 * m + s) 3 := by simp [ceNear0, hp]

private lemma ceStepOK_p0_ne {m s : ℕ} (hp : m % 2 = 1) :
    ceStepOK (5 * m + s) (ceNear0 m) ↔ ceStepOK (5 * m + s) 4 := by simp [ceNear0, hp]

private lemma ceStepOK_p1_eq {m s : ℕ} (hp : m % 2 = 0) :
    ceStepOK (5 * m + s) (ceNear1 m) ↔ ceStepOK (5 * m + s) 4 := by simp [ceNear1, hp]

private lemma ceStepOK_p1_ne {m s : ℕ} (hp : m % 2 = 1) :
    ceStepOK (5 * m + s) (ceNear1 m) ↔ ceStepOK (5 * m + s) 3 := by simp [ceNear1, hp]

private lemma ceGraph_nb_triv (m s : ℕ) (hs : s < 5) (i : Fin 8)
    (hno : ∀ k : Fin 8, ceGraphAdj m s k i → k = i) :
    let _ := Classical.decRel (theorem2CounterexampleGraph (5 * m + s)).Adj
    ∀ k ∈ (theorem2CounterexampleGraph (5 * m + s)).closedInNeighbors i,
      theorem2CounterexampleState (5 * m + s) k = theorem2CounterexampleState (5 * m + s) i := by
  intro _ k hk
  rw [_root_.Digraph.mem_closedInNeighbors_iff, ceGraph_adj_step m s hs k i] at hk
  rcases hk with rfl | hadj
  · rfl
  · rw [hno k hadj]

private lemma ceCoord_012 (m s : ℕ) {i : Fin 8} (hi : i = 0 ∨ i = 1 ∨ i = 2) :
    ceCoord m s i = 0 := by
  have hp : m % 2 = 0 ∨ m % 2 = 1 := by omega
  rcases hi with rfl | rfl | rfl <;> rcases hp with hp | hp <;>
    simp [ceCoord, ceNear0, ceNear1, hp]

private lemma ceStep_012_ok (m s : ℕ) (hs : s < 5) (i : Fin 8)
    (hi : i = 0 ∨ i = 1 ∨ i = 2) (hup0 : ceUPrev (5 * m + s) i 0 = 0) :
    ceUPrev (5 * m + s + 1) i 0 = 0 ∧ ceStepOK (5 * m + s) i := by
  have hp : m % 2 = 0 ∨ m % 2 = 1 := by omega
  have hzi : theorem2CounterexampleState (5 * m + s) i = e1 0 := by
    rw [ceState_step m s hs i, ceCoord_012 m s hi]
  have hne34 : i ≠ ceNear0 m ∧ i ≠ ceNear1 m ∧ i ≠ 5 ∧ i ≠ 6 ∧ i ≠ 7 := by
    rcases hi with rfl | rfl | rfl <;> rcases hp with hp | hp <;>
      simp [ceNear0, ceNear1, hp]
  have hnb0 :
      let _ := Classical.decRel (theorem2CounterexampleGraph (5 * m + s)).Adj
      ∀ k ∈ (theorem2CounterexampleGraph (5 * m + s)).closedInNeighbors i,
        theorem2CounterexampleState (5 * m + s) k =
          theorem2CounterexampleState (5 * m + s) i := by
    intro _ k hk
    rw [_root_.Digraph.mem_closedInNeighbors_iff, ceGraph_adj_step m s hs k i] at hk
    rcases hk with rfl | hadj
    · rfl
    · have hk0 : k = 0 := by
        interval_cases s <;> simp only [ceGraphAdj, ↓reduceIte] at hadj
        · rcases hadj with ⟨rfl, _⟩ | ⟨_, h⟩
          · rfl
          · exact absurd h hne34.1
        · exact absurd hadj.2 hne34.2.1
        · exact absurd hadj.2 hne34.2.2.1
        · exact absurd hadj.2 hne34.2.2.2.1
        · exact absurd hadj.2 hne34.2.2.2.2
      rw [hzi, hk0, ceState_step m s hs 0, ceCoord_012 m s (.inl rfl)]
  have hstay0 : theorem2CounterexampleState (5 * m + s + 1) i =
      theorem2CounterexampleState (5 * m + s) i := by
    rw [hzi]
    by_cases hs4 : s = 4
    · subst hs4
      rw [ceState_succ_four, ceCoord_012 (m + 1) 0 hi]
    · rw [show 5 * m + s + 1 = 5 * m + (s + 1) by omega,
        ceState_step m (s + 1) (by omega) i, ceCoord_012 m (s + 1) hi]
  have hres := ceStep_idle_ok (5 * m + s) i hnb0 hstay0 (by rw [hup0]; norm_num)
  exact ⟨by rw [hres.1, hup0]; ring, hres.2⟩

private lemma ceCycle_step_012 (m : ℕ) (i : Fin 8) (hi : i = 0 ∨ i = 1 ∨ i = 2)
    (h0 : ceUPrev (5 * m) i 0 = 0) :
    ceUPrev (5 * (m + 1)) i 0 = 0 ∧ ∀ s < 5, ceStepOK (5 * m + s) i := by
  have s0 := ceStep_012_ok m 0 (by decide) i hi (by simpa only [Nat.add_zero] using h0)
  have s1 := ceStep_012_ok m 1 (by decide) i hi s0.1
  have s2 := ceStep_012_ok m 2 (by decide) i hi s1.1
  have s3 := ceStep_012_ok m 3 (by decide) i hi s2.1
  have s4 := ceStep_012_ok m 4 (by decide) i hi s3.1
  refine ⟨by simpa only [show 5 * m + 4 + 1 = 5 * (m + 1) by omega] using s4.1, fun s hs ↦ ?_⟩
  interval_cases s
  exacts [s0.2, s1.2, s2.2, s3.2, s4.2]

private lemma ceStep_s0_idle (m s : ℕ) (hs1 : 1 ≤ s) (hs5 : s < 5)
    (hup : |ceUPrev (5 * m + s) (ceNear0 m) 0| ≤ 1) :
    |ceUPrev (5 * m + s + 1) (ceNear0 m) 0| ≤ 1 ∧ ceStepOK (5 * m + s) (ceNear0 m) := by
  have hp : m % 2 = 0 ∨ m % 2 = 1 := by omega
  have hne_p0 : ceNear0 m ≠ ceNear1 m ∧ ceNear0 m ≠ 5 ∧ ceNear0 m ≠ 6 ∧ ceNear0 m ≠ 7 := by
    rcases hp with hp | hp <;> simp [ceNear0, ceNear1, hp]
  have hnb0 := ceGraph_nb_triv m s hs5 (ceNear0 m) fun k hadj ↦ by
    exfalso
    interval_cases s <;> simp only [ceGraphAdj, ↓reduceIte] at hadj
    · exact hne_p0.1 hadj.2
    · exact hne_p0.2.1 hadj.2
    · exact hne_p0.2.2.1 hadj.2
    · exact hne_p0.2.2.2 hadj.2
  have hstay0 : theorem2CounterexampleState (5 * m + s + 1) (ceNear0 m) =
      theorem2CounterexampleState (5 * m + s) (ceNear0 m) := by
    rw [ceState_step m s hs5]
    by_cases hs4 : s = 4
    · subst hs4
      rw [ceState_succ_four]
      rcases hp with hp | hp
      · have hp1 : (m + 1) % 2 = 1 := by omega
        simp [ceCoord, ceNear0, ceNear1, hp, hp1]
      · have hp1 : (m + 1) % 2 = 0 := by omega
        simp [ceCoord, ceNear0, ceNear1, hp, hp1]
    · rw [show 5 * m + s + 1 = 5 * m + (s + 1) by omega, ceState_step m (s + 1) (by omega)]
      have hne0 : s ≠ 0 := by omega
      simp [ceCoord, hne0]
  have hres := ceStep_idle_ok (5 * m + s) (ceNear0 m) hnb0 hstay0 hup
  exact ⟨by rw [hres.1, abs_le]; rw [abs_le] at hup; constructor <;> linarith, hres.2⟩

private lemma ceCycle_step_near0 (m : ℕ)
    (hu3 : |ceUPrev (5 * m) 3 0| ≤ 1) (hu4 : |ceUPrev (5 * m) 4 0| ≤ 1) :
    |ceUPrev (5 * (m + 1)) (ceNear0 m) 0| ≤ 1 ∧
      ∀ s < 5, ceStepOK (5 * m + s) (ceNear0 m) := by
  have hp : m % 2 = 0 ∨ m % 2 = 1 := by omega
  have hs0 := ceStep_s0_active m (by rcases hp with hp | hp <;> simp [ceNear0, hp, hu3, hu4])
  have hs1 := ceStep_s0_idle m 1 (by decide) (by decide) hs0.1
  have hs2 := ceStep_s0_idle m 2 (by decide) (by decide) hs1.1
  have hs3 := ceStep_s0_idle m 3 (by decide) (by decide) hs2.1
  have hs4 := ceStep_s0_idle m 4 (by decide) (by decide) hs3.1
  refine ⟨by simpa only [show 5 * m + 4 + 1 = 5 * (m + 1) by omega] using hs4.1, fun s hs ↦ ?_⟩
  interval_cases s
  exacts [hs0.2, hs1.2, hs2.2, hs3.2, hs4.2]

private lemma ceStep_s1_idle (m s : ℕ) (hs5 : s < 5) (hs1 : s ≠ 1)
    (hup : |ceUPrev (5 * m + s) (ceNear1 m) 0| ≤ 1) :
    |ceUPrev (5 * m + s + 1) (ceNear1 m) 0| ≤ 1 ∧ ceStepOK (5 * m + s) (ceNear1 m) := by
  have hp : m % 2 = 0 ∨ m % 2 = 1 := by omega
  have hne_p1 : ceNear1 m ≠ ceNear0 m ∧ ceNear1 m ≠ 5 ∧ ceNear1 m ≠ 6 ∧ ceNear1 m ≠ 7 := by
    rcases hp with hp | hp <;> simp [ceNear0, ceNear1, hp]
  have hne_p1_12 : ceNear1 m ≠ 1 ∧ ceNear1 m ≠ 2 := by
    rcases hp with hp | hp <;> simp [ceNear1, hp]
  have hnb1 := ceGraph_nb_triv m s hs5 (ceNear1 m) fun k hadj ↦ by
    exfalso
    interval_cases s <;> simp only [ceGraphAdj, ↓reduceIte] at hadj
    · rcases hadj with ⟨_, h | h⟩ | ⟨_, h⟩
      · exact hne_p1_12.1 h
      · exact hne_p1_12.2 h
      · exact hne_p1.1 h
    · exact hs1 rfl
    · exact hne_p1.2.1 hadj.2
    · exact hne_p1.2.2.1 hadj.2
    · exact hne_p1.2.2.2 hadj.2
  have hstay1 : theorem2CounterexampleState (5 * m + s + 1) (ceNear1 m) =
      theorem2CounterexampleState (5 * m + s) (ceNear1 m) := by
    rw [ceState_step m s hs5]
    by_cases hs4 : s = 4
    · subst hs4
      rw [ceState_succ_four]
      rcases hp with hp | hp
      · have hp1 : (m + 1) % 2 = 1 := by omega
        simp [ceCoord, ceNear0, ceNear1, hp, hp1]
      · have hp1 : (m + 1) % 2 = 0 := by omega
        simp [ceCoord, ceNear0, ceNear1, hp, hp1]
    · rw [show 5 * m + s + 1 = 5 * m + (s + 1) by omega, ceState_step m (s + 1) (by omega)]
      rcases hp with hp | hp <;> interval_cases s
      all_goals first
        | exact absurd rfl hs1
        | exact absurd rfl hs4
        | simp [ceCoord, ceNear0, ceNear1, hp]
  have hres := ceStep_idle_ok (5 * m + s) (ceNear1 m) hnb1 hstay1 hup
  exact ⟨by rw [hres.1, abs_le]; rw [abs_le] at hup; constructor <;> linarith, hres.2⟩

private lemma ceCycle_step_near1 (m : ℕ)
    (hu3 : |ceUPrev (5 * m) 3 0| ≤ 1) (hu4 : |ceUPrev (5 * m) 4 0| ≤ 1) :
    |ceUPrev (5 * (m + 1)) (ceNear1 m) 0| ≤ 1 ∧
      ∀ s < 5, ceStepOK (5 * m + s) (ceNear1 m) := by
  have hp : m % 2 = 0 ∨ m % 2 = 1 := by omega
  have hs0 := ceStep_s1_idle m 0 (by decide) (by decide)
    (by rw [Nat.add_zero]; rcases hp with hp | hp <;> simp [ceNear1, hp, hu3, hu4])
  have hs1 := ceStep_s1_active m hs0.1
  have hs2 := ceStep_s1_idle m 2 (by decide) (by decide) hs1.1
  have hs3 := ceStep_s1_idle m 3 (by decide) (by decide) hs2.1
  have hs4 := ceStep_s1_idle m 4 (by decide) (by decide) hs3.1
  refine ⟨by simpa only [show 5 * m + 4 + 1 = 5 * (m + 1) by omega] using hs4.1, fun s hs ↦ ?_⟩
  interval_cases s
  exacts [hs0.2, hs1.2, hs2.2, hs3.2, hs4.2]

private lemma ceStep_tail_idle (m s : ℕ) (i : Fin 8) (hs5 : s < 5)
    (hcase : i = 5 ∧ s ≠ 2 ∨ i = 6 ∧ s ≠ 3 ∨ i = 7 ∧ s ≠ 4)
    (hup : |ceUPrev (5 * m + s) i 0| ≤ 1) :
    ceUPrev (5 * m + s + 1) i 0 = -ceUPrev (5 * m + s) i 0 / 1005 ∧
      ceStepOK (5 * m + s) i := by
  have hp : m % 2 = 0 ∨ m % 2 = 1 := by omega
  have hne_tail : i ≠ 1 ∧ i ≠ 2 ∧ i ≠ ceNear0 m ∧ i ≠ ceNear1 m := by
    rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases hp with hp | hp <;>
      simp [ceNear0, ceNear1, hp]
  have hnb_t := ceGraph_nb_triv m s hs5 i fun k hadj ↦ by
    exfalso
    interval_cases s <;> simp only [ceGraphAdj, ↓reduceIte] at hadj
    · rcases hadj with ⟨_, h | h⟩ | ⟨_, h⟩
      · exact hne_tail.1 h
      · exact hne_tail.2.1 h
      · exact hne_tail.2.2.1 h
    · exact hne_tail.2.2.2 hadj.2
    · rcases hcase with ⟨rfl, hne⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hne rfl
      · exact absurd hadj.2 (by decide)
      · exact absurd hadj.2 (by decide)
    · rcases hcase with ⟨rfl, _⟩ | ⟨rfl, hne⟩ | ⟨rfl, _⟩
      · exact absurd hadj.2 (by decide)
      · exact hne rfl
      · exact absurd hadj.2 (by decide)
    · rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, hne⟩
      · exact absurd hadj.2 (by decide)
      · exact absurd hadj.2 (by decide)
      · exact hne rfl
  have hstay_t : theorem2CounterexampleState (5 * m + s + 1) i =
      theorem2CounterexampleState (5 * m + s) i := by
    rw [ceState_step m s hs5]
    by_cases hs4 : s = 4
    · subst hs4
      rw [ceState_succ_four]
      rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, hne⟩
      · have hp1 : (m + 1) % 2 = 0 ∨ (m + 1) % 2 = 1 := by omega
        rcases hp with hp | hp <;> rcases hp1 with hp1 | hp1 <;>
          simp [ceCoord, ceNear0, ceNear1, hp, hp1]
      · have hp1 : (m + 1) % 2 = 0 ∨ (m + 1) % 2 = 1 := by omega
        rcases hp with hp | hp <;> rcases hp1 with hp1 | hp1 <;>
          simp [ceCoord, ceNear0, ceNear1, hp, hp1]
      · exact absurd rfl hne
    · rw [show 5 * m + s + 1 = 5 * m + (s + 1) by omega, ceState_step m (s + 1) (by omega)]
      rcases hcase with ⟨rfl, hne⟩ | ⟨rfl, hne⟩ | ⟨rfl, hne⟩ <;>
        rcases hp with hp | hp <;> interval_cases s
      all_goals first
        | exact absurd rfl hne
        | exact absurd rfl hs4
        | simp [ceCoord, ceNear0, ceNear1, hp]
  exact ceStep_idle_ok (5 * m + s) i hnb_t hstay_t hup

private lemma ceCycle_step_5 (m : ℕ)
    (hu5l : -ceA m ≤ ceUPrev (5 * m) 5 0) (hu5h : ceUPrev (5 * m) 5 0 ≤ 0) :
    (-ceA (m + 1) ≤ ceUPrev (5 * (m + 1)) 5 0 ∧ ceUPrev (5 * (m + 1)) 5 0 ≤ 0) ∧
      ∀ s < 5, ceStepOK (5 * m + s) 5 := by
  have hm := ceCycle_invariants m; have ha_ge := ceA_succ_ge m
  have hp : m % 2 = 0 ∨ m % 2 = 1 := by omega
  have h5_s0 := ceStep_tail_idle m 0 5 (by decide) (.inl ⟨rfl, by decide⟩)
    (by rw [Nat.add_zero, abs_le]; constructor <;> linarith)
  have h5_s1 := ceStep_tail_idle m 1 5 (by decide) (.inl ⟨rfl, by decide⟩)
    (by rw [h5_s0.1, Nat.add_zero, abs_le]; constructor <;> linarith)
  have h5_s2 := ceStep_tail_active m 2 5
    (let _ := Classical.decRel (theorem2CounterexampleGraph (5 * m + 2)).Adj
    by ext k; rw [_root_.Digraph.mem_closedInNeighbors_iff, ceGraph_adj_step m 2 (by decide)]
       rcases hp with hp | hp <;> fin_cases k <;> simp [ceGraphAdj, ceNear0, hp])
    (by rcases hp with hp | hp <;> simp [ceNear0, hp])
    (by rw [ceState_coord_step m 2 (by decide)]; simp [ceCoord])
    (by rw [ceState_coord_step m 2 (by decide)]
        rcases hp with hp | hp <;> simp [ceCoord, ceNear0, ceNear1, hp])
    (by rw [show 5 * m + 2 + 1 = 5 * m + 3 by omega, ceState_coord_step m 3 (by decide)]
        rcases hp with hp | hp <;> simp [ceCoord, ceNear0, ceNear1, hp])
    (by rw [h5_s1.1, h5_s0.1, Nat.add_zero]; linarith)
    (by rw [h5_s1.1, h5_s0.1, Nat.add_zero]; linarith)
  have h5_s3 := ceStep_tail_idle m 3 5 (by decide) (.inl ⟨rfl, by decide⟩)
    (by rw [abs_le]; constructor <;> linarith [h5_s2.1.1, h5_s2.1.2])
  have h5_s4 := ceStep_tail_idle m 4 5 (by decide) (.inl ⟨rfl, by decide⟩)
    (by rw [h5_s3.1, abs_le]; constructor <;> linarith [h5_s2.1.1, h5_s2.1.2])
  have h5_eq : 5 * m + 4 + 1 = 5 * (m + 1) := by omega
  refine ⟨⟨by rw [← h5_eq, h5_s4.1, h5_s3.1]; linarith [h5_s2.1.1, h5_s2.1.2],
      by rw [← h5_eq, h5_s4.1, h5_s3.1]; linarith [h5_s2.1.1, h5_s2.1.2]⟩, fun s hs ↦ ?_⟩
  interval_cases s
  exacts [h5_s0.2, h5_s1.2, h5_s2.2, h5_s3.2, h5_s4.2]

private lemma ceCycle_step_6 (m : ℕ)
    (hu6l : 0 ≤ ceUPrev (5 * m) 6 0) (hu6h : ceUPrev (5 * m) 6 0 ≤ ceA m) :
    (0 ≤ ceUPrev (5 * (m + 1)) 6 0 ∧ ceUPrev (5 * (m + 1)) 6 0 ≤ ceA (m + 1)) ∧
      ∀ s < 5, ceStepOK (5 * m + s) 6 := by
  have hm := ceCycle_invariants m; have ha_ge := ceA_succ_ge m
  have hp : m % 2 = 0 ∨ m % 2 = 1 := by omega
  have h6_s0 := ceStep_tail_idle m 0 6 (by decide) (.inr (.inl ⟨rfl, by decide⟩))
    (by rw [Nat.add_zero, abs_le]; constructor <;> linarith)
  have h6_s1 := ceStep_tail_idle m 1 6 (by decide) (.inr (.inl ⟨rfl, by decide⟩))
    (by rw [h6_s0.1, Nat.add_zero, abs_le]; constructor <;> linarith)
  have h6_s2 := ceStep_tail_idle m 2 6 (by decide) (.inr (.inl ⟨rfl, by decide⟩))
    (by rw [h6_s1.1, h6_s0.1, Nat.add_zero, abs_le]; constructor <;> linarith)
  have h6_s3 := ceStep_tail_active m 3 6
    (let _ := Classical.decRel (theorem2CounterexampleGraph (5 * m + 3)).Adj
    by ext k; rw [_root_.Digraph.mem_closedInNeighbors_iff, ceGraph_adj_step m 3 (by decide)]
       rcases hp with hp | hp <;> fin_cases k <;> simp [ceGraphAdj, ceNear0, hp])
    (by rcases hp with hp | hp <;> simp [ceNear0, hp])
    (by rw [ceState_coord_step m 3 (by decide)]; simp [ceCoord])
    (by rw [ceState_coord_step m 3 (by decide)]
        rcases hp with hp | hp <;> simp [ceCoord, ceNear0, ceNear1, hp])
    (by rw [show 5 * m + 3 + 1 = 5 * m + 4 by omega, ceState_coord_step m 4 (by decide)]
        rcases hp with hp | hp <;> simp [ceCoord, ceNear0, ceNear1, hp])
    (by rw [h6_s2.1, h6_s1.1, h6_s0.1, Nat.add_zero]; linarith)
    (by rw [h6_s2.1, h6_s1.1, h6_s0.1, Nat.add_zero]; linarith)
  have h6_s4 := ceStep_tail_idle m 4 6 (by decide) (.inr (.inl ⟨rfl, by decide⟩))
    (by rw [abs_le]; constructor <;> linarith [h6_s3.1.1, h6_s3.1.2])
  have h5_eq : 5 * m + 4 + 1 = 5 * (m + 1) := by omega
  refine ⟨⟨by rw [← h5_eq, h6_s4.1]; linarith [h6_s3.1.1, h6_s3.1.2],
      by rw [← h5_eq, h6_s4.1]; linarith [h6_s3.1.1, h6_s3.1.2]⟩, fun s hs ↦ ?_⟩
  interval_cases s
  exacts [h6_s0.2, h6_s1.2, h6_s2.2, h6_s3.2, h6_s4.2]

private lemma ceCycle_step_7 (m : ℕ)
    (hu7l : -(3 * ceA m) ≤ ceUPrev (5 * m) 7 0) (hu7h : ceUPrev (5 * m) 7 0 ≤ 0) :
    (-(3 * ceA (m + 1)) ≤ ceUPrev (5 * (m + 1)) 7 0 ∧ ceUPrev (5 * (m + 1)) 7 0 ≤ 0) ∧
      ∀ s < 5, ceStepOK (5 * m + s) 7 := by
  have hm := ceCycle_invariants m; have ha_ge := ceA_succ_ge m
  have hp : m % 2 = 0 ∨ m % 2 = 1 := by omega
  have h7_s0 := ceStep_tail_idle m 0 7 (by decide) (.inr (.inr ⟨rfl, by decide⟩))
    (by rw [Nat.add_zero, abs_le]; constructor <;> linarith)
  have h7_s1 := ceStep_tail_idle m 1 7 (by decide) (.inr (.inr ⟨rfl, by decide⟩))
    (by rw [h7_s0.1, Nat.add_zero, abs_le]; constructor <;> linarith)
  have h7_s2 := ceStep_tail_idle m 2 7 (by decide) (.inr (.inr ⟨rfl, by decide⟩))
    (by rw [h7_s1.1, h7_s0.1, Nat.add_zero, abs_le]; constructor <;> linarith)
  have h7_s3 := ceStep_tail_idle m 3 7 (by decide) (.inr (.inr ⟨rfl, by decide⟩))
    (by rw [h7_s2.1, h7_s1.1, h7_s0.1, Nat.add_zero, abs_le]; constructor <;> linarith)
  have h7_s4 := ceStep_tail_active m 4 7
    (let _ := Classical.decRel (theorem2CounterexampleGraph (5 * m + 4)).Adj
    by ext k; rw [_root_.Digraph.mem_closedInNeighbors_iff, ceGraph_adj_step m 4 (by decide)]
       rcases hp with hp | hp <;> fin_cases k <;> simp [ceGraphAdj, ceNear0, hp])
    (by rcases hp with hp | hp <;> simp [ceNear0, hp])
    (by rw [ceState_coord_step m 4 (by decide)]; simp [ceCoord])
    (by rw [ceState_coord_step m 4 (by decide)]
        rcases hp with hp | hp <;> simp [ceCoord, ceNear0, ceNear1, hp])
    (by rw [ceState_succ_four, e1_apply]
        have hp1 : (m + 1) % 2 = 0 ∨ (m + 1) % 2 = 1 := by omega
        rcases hp1 with hp1 | hp1 <;> simp [ceCoord, ceNear0, ceNear1, hp1])
    (by rw [h7_s3.1, h7_s2.1, h7_s1.1, h7_s0.1, Nat.add_zero]; linarith)
    (by rw [h7_s3.1, h7_s2.1, h7_s1.1, h7_s0.1, Nat.add_zero]; linarith)
  have h5_eq : 5 * m + 4 + 1 = 5 * (m + 1) := by omega
  refine ⟨⟨by rw [← h5_eq]; linarith [h7_s4.1.1, h7_s4.1.2],
      by rw [← h5_eq]; linarith [h7_s4.1.1, h7_s4.1.2]⟩, fun s hs ↦ ?_⟩
  interval_cases s
  exacts [h7_s0.2, h7_s1.2, h7_s2.2, h7_s3.2, h7_s4.2]

private lemma ceCycle_step (m : ℕ) (hinv : ceCycleUPrevInv m) :
    ceCycleUPrevInv (m + 1) ∧ ∀ s < 5, ∀ i : Fin 8, ceStepOK (5 * m + s) i := by
  rcases hinv with ⟨hu0, hu1, hu2, hu3, hu4, ⟨hu5l, hu5h⟩, ⟨hu6l, hu6h⟩, ⟨hu7l, hu7h⟩⟩
  have hp : m % 2 = 0 ∨ m % 2 = 1 := by omega
  have h_ag0 := ceCycle_step_012 m 0 (.inl rfl) hu0
  have h_ag1 := ceCycle_step_012 m 1 (.inr (.inl rfl)) hu1
  have h_ag2 := ceCycle_step_012 m 2 (.inr (.inr rfl)) hu2
  have hp0 := ceCycle_step_near0 m hu3 hu4
  have hp1 := ceCycle_step_near1 m hu3 hu4
  have h5 := ceCycle_step_5 m hu5l hu5h
  have h6 := ceCycle_step_6 m hu6l hu6h
  have h7 := ceCycle_step_7 m hu7l hu7h
  refine ⟨⟨h_ag0.1, h_ag1.1, h_ag2.1, ?_, ?_, h5.1, h6.1, h7.1⟩, fun s hs i ↦ ?_⟩
  · rcases hp with hp | hp
    · simpa [ceNear0, hp] using hp0.1
    · simpa [ceNear1, hp] using hp1.1
  · rcases hp with hp | hp
    · simpa [ceNear1, hp] using hp1.1
    · simpa [ceNear0, hp] using hp0.1
  · fin_cases i
    · exact h_ag0.2 s hs
    · exact h_ag1.2 s hs
    · exact h_ag2.2 s hs
    · rcases hp with hp | hp
      · exact (ceStepOK_p0_eq (s := s) hp).1 (hp0.2 s hs)
      · exact (ceStepOK_p1_ne (s := s) hp).1 (hp1.2 s hs)
    · rcases hp with hp | hp
      · exact (ceStepOK_p1_eq (s := s) hp).1 (hp1.2 s hs)
      · exact (ceStepOK_p0_ne (s := s) hp).1 (hp0.2 s hs)
    · exact h5.2 s hs
    · exact h6.2 s hs
    · exact h7.2 s hs

private lemma ceCycleUPrevInv_all (m : ℕ) : ceCycleUPrevInv m := by
  induction m with
  | zero =>
    have h0 : ceA 0 = 1 / 100 := ceA_zero
    simp only [ceCycleUPrevInv, ceUPrev, e1_apply, h0]; norm_num
  | succ m ih => exact (ceCycle_step m ih).1

private lemma ceStepOK_all (j : ℕ) (i : Fin 8) : ceStepOK j i := by
  have hj : j = 5 * (j / 5) + j % 5 := (Nat.div_add_mod j 5).symm
  rw [hj]
  exact (ceCycle_step (j / 5) (ceCycleUPrevInv_all (j / 5))).2 (j % 5) (Nat.mod_lt j (by decide)) i

end SubstepVerification

/-! ## 5. Main Public Counterexample Theorems -/

section MainTheorems

private lemma rank_controllability_one_one :
    (Matrix.controllabilityBlockMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) 2).rank = 1 := by
  let C := Matrix.controllabilityBlockMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (1 : Matrix (Fin 1) (Fin 1) ℝ) 2
  have hrange : LinearMap.range C.mulVecLin = ⊤ := by
    rw [eq_top_iff]; intro y _
    refine ⟨fun c ↦ if c.1 = 0 then y 0 else 0, ?_⟩
    ext r; fin_cases r
    simp [C, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Matrix.rank, hrange, finrank_top, Module.finrank_fin_fun]

private lemma ceU_eq : ceU = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2 := by
  ext v; simp [ceU, Metric.mem_closedBall, dist_zero_right]

private lemma ceQR_posDef : ceQ.PosDef ∧ ceR.PosDef :=
    ⟨posDef_scale_one (by norm_num : (0 : ℝ) < 1000),
  by simpa only [ceR, one_smul] using posDef_scale_one (by norm_num : (0 : ℝ) < 1)⟩

private lemma ceAlpha_spec : ODE.IsClassKInf ceAlpha ∧ ∀ r > 0, ceAlpha r < r :=
  ⟨ODE.isClassKInf_mul_left (by norm_num : (0 : ℝ) < 2 / 3),
    fun r hr ↦ by dsimp [ceAlpha]; linarith⟩

private lemma ceHull_subset_unit (j : ℕ) (i : Fin 8) :
    localHull (theorem2CounterexampleGraph j) (theorem2CounterexampleState j) i ⊆
      {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc 0 1} := by
  let _ := Classical.decRel (theorem2CounterexampleGraph j).Adj
  rw [localHull_def]; refine convexHull_min ?_ (convex_coord_Icc 0 1)
  rintro _ ⟨k, _, rfl⟩; exact ceState_in_unit j k

private lemma ceSteeringSlack {X : Set (EuclideanSpace ℝ (Fin 1))}
    (hX : {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc 0 1} ⊆ X) (j : ℕ) (i : Fin 8) (ρ : ℝ) :
    SatisfiesLTISteeringSlack (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      X ceU 2 (theorem2CounterexampleState j i)
      (localBarycenter (theorem2CounterexampleGraph j) (theorem2CounterexampleState j) i)
      (localHull (theorem2CounterexampleGraph j) (theorem2CounterexampleState j) i) ρ := by
  intro ξ hξ
  have hξu := ceHull_subset_unit j i hξ.2; have hzu := ceState_in_unit j i
  refine ⟨singleIntegratorSteering 2 (theorem2CounterexampleState j i) ξ, fun k ↦ ⟨?_, ?_⟩,
    hX ?_, ?_⟩
  · refine hX ?_; rw [ltiDynamics_one_one]
    rcases (by omega : k.val = 0 ∨ k.val = 1) with hk | hk <;> rw [hk]
    · rw [agentRollout_zero]; exact hzu
    · have h1 : agentRollout singleIntegratorDynamics (theorem2CounterexampleState j i)
          (extendControl (singleIntegratorSteering 2 (theorem2CounterexampleState j i) ξ)) 1 0 =
          (theorem2CounterexampleState j i 0 + ξ 0) / 2 := by
        simp only [agentRollout_succ, agentRollout_zero, singleIntegratorDynamics_def,
          extendControl_of_lt _ (by decide : 0 < 2), singleIntegratorSteering_def, PiLp.add_apply,
          PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; norm_num; ring
      change _ ∈ Icc 0 1; rw [h1]; constructor <;> linarith [hzu.1, hzu.2, hξu.1, hξu.2]
  · change ‖((2 : ℕ) : ℝ)⁻¹ • (ξ - theorem2CounterexampleState j i)‖ ≤ 2
    rw [norm_smul, Real.norm_eq_abs, norm_eq_abs_zero, PiLp.sub_apply]
    have hdiff : |ξ 0 - theorem2CounterexampleState j i 0| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hξu.1, hξu.2, hzu.1, hzu.2]
    norm_num; linarith
  · rw [ltiDynamics_one_one, singleIntegratorSteering_rollout_M (by decide)]; exact hξu
  · rw [ltiDynamics_one_one]
    exact singleIntegratorSteering_rollout_M (by decide) (theorem2CounterexampleState j i) ξ

/-- Explicit 8-agent 1D single-integrator (`d = 1`, `m = 1`, `M = 2`) counterexample showing that
all literal hypotheses of Theorem 2, Corollary 1, and Corollary 2 — including
joint spanning-tree connectivity (`B = 10`), full controllability rank, compact input ball,
positive definite weights `Q, R`, class `𝒦_∞` contraction `α`, explicit horizon bound, LTI steering
slack, primary-optimal OCP solutions, `SatisfiesRIExistence` on both `primaryOptimalTerminalSet`
and `feasibleTerminalSet`, `IsLexicographicDMPCTrajectory`, and `SatisfiesMoreauStrictConvexity` —
do not imply `AchievesAsymptoticConsensus`. -/
theorem exists_counterexample_theorem2_primaryOptimal_lexicographic :
    ∃ (G : ℕ → _root_.Digraph (Fin 8)) (A B : Fin 8 → Matrix (Fin 1) (Fin 1) ℝ)
      (X U : Fin 8 → Set (EuclideanSpace ℝ (Fin 1))) (Q R : Fin 8 → Matrix (Fin 1) (Fin 1) ℝ)
      (α : Fin 8 → ℝ → ℝ) (M : ℕ) (r_u : ℝ) (z₀ : AgentState 8 1)
      (u₀ : Fin 8 → EuclideanSpace ℝ (Fin 1)) (z : ℕ → AgentState 8 1)
      (u : ℕ → Fin 8 → Fin M → EuclideanSpace ℝ (Fin 1))
      (u_prev : ℕ → Fin 8 → EuclideanSpace ℝ (Fin 1)),
      0 < M ∧ 0 < r_u ∧ Digraph.HasJointSpanningTree G 10 ∧
      (∀ i, (Matrix.controllabilityBlockMatrix (A i) (B i) M).rank = 1) ∧
      (∀ i, IsClosed (X i) ∧ IsCompact (U i) ∧ Metric.closedBall 0 r_u ⊆ U i) ∧
      (∀ i, (Q i).PosDef ∧ (R i).PosDef) ∧ (∀ i, ODE.IsClassKInf (α i) ∧ ∀ r > 0, α i r < r) ∧
      singleIntegratorHorizon z₀ r_u ≤ M ∧
      (∀ j i, SatisfiesLTISteeringSlack (A i) (B i) (X i) (U i) M (z j i)
        (localBarycenter (G j) (z j) i) (localHull (G j) (z j) i)
        (Matrix.minSingularValue (Matrix.controllabilityBlockMatrix (A i) (B i) M) * r_u)) ∧
      z 0 = z₀ ∧ u_prev 0 = u₀ ∧
      (∀ j i, u_prev (j + 1) i =
        if h : 0 < M then u j i ⟨M - 1, Nat.sub_lt h Nat.zero_lt_one⟩ else u_prev j i) ∧
      IsDMPCFeasibleTrajectory G (fun i ↦ ltiDynamics (A i) (B i)) X U α M z u ∧
      (∀ j i, IsOCPPrimaryOptimal (ltiDynamics (A i) (B i)) (X i) (U i) (Q i) (R i) (α i) M
        (z j i) (localBarycenter (G j) (z j) i) (u_prev j i) (localHull (G j) (z j) i) (u j i)) ∧
      (∀ j i, SatisfiesRIExistence (localHull (G j) (z j) i)
        (primaryOptimalTerminalSet (ltiDynamics (A i) (B i)) (X i) (U i) (Q i) (R i) (α i) M
          (z j i) (localBarycenter (G j) (z j) i) (u_prev j i) (localHull (G j) (z j) i)) ∧
        SatisfiesRIExistence (localHull (G j) (z j) i)
          (feasibleTerminalSet (ltiDynamics (A i) (B i)) (X i) (U i) (α i) M
            (z j i) (localBarycenter (G j) (z j) i) (localHull (G j) (z j) i))) ∧
      IsLexicographicDMPCTrajectory G z (fun j i ↦
        primaryOptimalTerminalSet (ltiDynamics (A i) (B i)) (X i) (U i) (Q i) (R i) (α i) M
          (z j i) (localBarycenter (G j) (z j) i) (u_prev j i) (localHull (G j) (z j) i)) ∧
      SatisfiesMoreauStrictConvexity G z ∧
      (∀ j, (9 / 10 : ℝ) ≤ disagreementDiam (z j)) ∧ ¬ AchievesAsymptoticConsensus z := by
  let G := theorem2CounterexampleGraph; let z := theorem2CounterexampleState
  refine ⟨G, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ Set.univ, fun _ ↦ ceU, fun _ ↦ ceQ, fun _ ↦ ceR,
    fun _ ↦ ceAlpha, 2, 2, z 0, fun _ ↦ e1 0, z, ceCtrl, ceUPrev,
    by decide, by norm_num, ceGraph_hasJointSpanningTree, fun _ ↦ rank_controllability_one_one,
    fun _ ↦ ⟨isClosed_univ, ceU_eq ▸ isCompact_closedBall 0 2, ceU_eq ▸ Subset.rfl⟩,
    fun _ ↦ ceQR_posDef, fun _ ↦ ceAlpha_spec, ?_,
    fun j i ↦ ceSteeringSlack (fun _ _ ↦ trivial) j i _, rfl, rfl,
    fun j i ↦ by simp only [show (0 : ℕ) < 2 by decide, ↓reduceDIte]; exact ceUPrev_succ_eq j i,
    ?_, ?_, ?_, ?_, ?_, ceState_diam_ge, ceState_not_consensus⟩
  · rw [singleIntegratorHorizon_def]; refine max_le (by decide) (Nat.ceil_le.2 ?_)
    have hdiam : disagreementDiam (z 0) ≤ 1 := by
      rw [disagreementDiam_eq_sup (by decide)]
      refine Finset.sup'_le _ _ fun p _ ↦ Finset.sup'_le _ _ fun q _ ↦ ?_
      rw [norm_eq_abs_zero, PiLp.sub_apply, abs_le]
      have hp := ceState_in_unit 0 p; have hq := ceState_in_unit 0 q; constructor <;> linarith
    norm_num; linarith
  · intro j i; dsimp only; rw [ltiDynamics_one_one]
    have hroll := rollout_ceOptCtrl_two (z j i 0) (localBarycenter (G j) (z j) i 0)
      (ceUPrev j i 0) (z (j + 1) i 0)
    rw [e1_eta (z j i), e1_eta (z (j + 1) i)] at hroll; exact ⟨(ceStepOK_all j i).1.1, hroll.symm⟩
  · intro j i; dsimp only; rw [ltiDynamics_one_one]; exact (ceStepOK_all j i).1
  · intro j i; dsimp only; rw [ltiDynamics_one_one]
    have hri := (ceStepOK_all j i).2.2.1; refine ⟨hri, fun hnt ↦ ?_⟩
    obtain ⟨ξ, hξp, hξri⟩ := hri hnt
    exact ⟨ξ, primaryOptimalTerminalSet_subset_feasibleTerminalSet _ _ _ _ _ _ _ _ _ _ _ hξp, hξri⟩
  · intro j i; dsimp only; rw [ltiDynamics_one_one]
    refine ⟨primaryOptimalTerminalSet_subset_hull _ _ _ _ _ _ _ _ _ _ _, ?_⟩
    rw [(ceStepOK_all j i).2.1]; exact ⟨rfl, fun η hη ↦ (mem_singleton_iff.1 hη) ▸ le_rfl⟩
  · refine satisfiesMoreauStrictConvexity_of_lexicographicPrimaryOptimal
      (g := fun _ ↦ singleIntegratorDynamics) (X := fun _ ↦ Set.univ) (U := fun _ ↦ ceU)
      (Q := fun _ ↦ ceQ) (R := fun _ ↦ ceR) (α := fun _ ↦ ceAlpha) (M := 2) (u_prev := ceUPrev)
      (fun j i ↦ (ceStepOK_all j i).2.2.1) (fun j i ↦ ?_)
    rw [(ceStepOK_all j i).2.1]; exact ⟨rfl, fun η hη ↦ (mem_singleton_iff.1 hη) ▸ le_rfl⟩

/-- Compact convex state-constraint variant of
`exists_counterexample_theorem2_primaryOptimal_lexicographic`: the same 8-agent 1D trajectory
satisfies Problem 1, Theorem 2, and Corollary 1 with nonempty convex compact `X = [-1, 2]`,
`IsKBounded`, an
admissible finite-step control law `q`, and both outer and inner barycenter tracking. -/
theorem exists_counterexample_theorem2_compact_primaryOptimal_lexicographic :
    ∃ (G : ℕ → _root_.Digraph (Fin 8)) (A B : Fin 8 → Matrix (Fin 1) (Fin 1) ℝ)
      (X Zbar U : Fin 8 → Set (EuclideanSpace ℝ (Fin 1)))
      (Q R : Fin 8 → Matrix (Fin 1) (Fin 1) ℝ) (α : Fin 8 → ℝ → ℝ) (M : ℕ) (r_u : ℝ)
      (q : Fin 8 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        Fin M → EuclideanSpace ℝ (Fin 1)) (β : ℝ → ℝ → ℝ)
      (z₀ : AgentState 8 1) (u₀ : Fin 8 → EuclideanSpace ℝ (Fin 1)) (z : ℕ → AgentState 8 1)
      (u : ℕ → Fin 8 → Fin M → EuclideanSpace ℝ (Fin 1))
      (u_prev : ℕ → Fin 8 → EuclideanSpace ℝ (Fin 1)),
      0 < M ∧ 0 < r_u ∧ Digraph.HasJointSpanningTree G 10 ∧
      (∀ i, (Matrix.controllabilityBlockMatrix (A i) (B i) M).rank = 1) ∧
      (∀ i, IsCompact (X i) ∧ Convex ℝ (X i) ∧ (X i).Nonempty ∧
        IsCompact (U i) ∧ Convex ℝ (U i) ∧ Metric.closedBall 0 r_u ⊆ U i) ∧
      (∀ i, IsKBounded (ltiDynamics (A i) (B i)) (X i) (U i)) ∧ (∀ i, (Q i).PosDef ∧ (R i).PosDef) ∧
      (∀ i, ODE.IsClassKInf (α i) ∧ ∀ r > 0, α i r < r) ∧
      (∀ i, IsAdmissibleFiniteStepControlLaw (ltiDynamics (A i) (B i)) (X i) (Zbar i) (U i) M
        (q i) ∧ TracksBarycenterAsymptotically (ltiDynamics (A i) (B i)) (X i) (Zbar i) (U i) M
          (q i) β ∧ TracksBarycenterInnerTime (ltiDynamics (A i) (B i)) (X i) (Zbar i) (U i) M
          (q i) β) ∧ (∀ j i, localBarycenter (G j) (z j) i ∈ Zbar i) ∧
      (∀ j i, SatisfiesLTISteeringSlack (A i) (B i) (X i) (U i) M (z j i)
        (localBarycenter (G j) (z j) i) (localHull (G j) (z j) i)
        (Matrix.minSingularValue (Matrix.controllabilityBlockMatrix (A i) (B i) M) * r_u)) ∧
      z 0 = z₀ ∧ u_prev 0 = u₀ ∧
      (∀ j i, u_prev (j + 1) i =
        if h : 0 < M then u j i ⟨M - 1, Nat.sub_lt h Nat.zero_lt_one⟩ else u_prev j i) ∧
      IsDMPCFeasibleTrajectory G (fun i ↦ ltiDynamics (A i) (B i)) X U α M z u ∧
      (∀ j i, IsOCPPrimaryOptimal (ltiDynamics (A i) (B i)) (X i) (U i) (Q i) (R i) (α i) M
        (z j i) (localBarycenter (G j) (z j) i) (u_prev j i) (localHull (G j) (z j) i) (u j i)) ∧
      (∀ j i, SatisfiesRIExistence (localHull (G j) (z j) i)
        (primaryOptimalTerminalSet (ltiDynamics (A i) (B i)) (X i) (U i) (Q i) (R i) (α i) M
          (z j i) (localBarycenter (G j) (z j) i) (u_prev j i) (localHull (G j) (z j) i)) ∧
        SatisfiesRIExistence (localHull (G j) (z j) i)
          (feasibleTerminalSet (ltiDynamics (A i) (B i)) (X i) (U i) (α i) M
            (z j i) (localBarycenter (G j) (z j) i) (localHull (G j) (z j) i))) ∧
      IsLexicographicDMPCTrajectory G z (fun j i ↦
        primaryOptimalTerminalSet (ltiDynamics (A i) (B i)) (X i) (U i) (Q i) (R i) (α i) M
          (z j i) (localBarycenter (G j) (z j) i) (u_prev j i) (localHull (G j) (z j) i)) ∧
      SatisfiesMoreauStrictConvexity G z ∧
      (∀ j, (9 / 10 : ℝ) ≤ disagreementDiam (z j)) ∧ ¬ AchievesAsymptoticConsensus z := by
  let G := theorem2CounterexampleGraph; let z := theorem2CounterexampleState
  let Xc : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall (e1 (1 / 2)) (3 / 2)
  let Zc : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Icc 0 1}
  let q2 := singleIntegratorSteering (d := 1) 2; let β : ℝ → ℝ → ℝ := fun r s ↦ (2 : ℝ) ^ (-s) * r
  have hmem_Xc : ∀ x : EuclideanSpace ℝ (Fin 1), x ∈ Xc ↔ -1 ≤ x 0 ∧ x 0 ≤ 2 := fun x ↦ by
    simp only [Xc, Metric.mem_closedBall, dist_eq_norm, norm_eq_abs_zero, PiLp.sub_apply,
      e1_apply, abs_le]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hZc_Xc : Zc ⊆ Xc := fun x hx ↦ (hmem_Xc x).2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hβ_KL : IsClassKL β := by
    refine ⟨fun t _ ↦ (ODE.isClassKInf_mul_left (Real.rpow_pos_of_pos (by norm_num) (-t))).isClassK,
      fun s _ ↦ ?_⟩
    have hcomp : Tendsto (fun t : ℝ ↦ Real.exp (Real.log 2 * -t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot (Real.log_pos (by norm_num))
        tendsto_neg_atTop_atBot)
    have hfun : (fun t : ℝ ↦ (2 : ℝ) ^ (-t)) = fun t : ℝ ↦ Real.exp (Real.log 2 * -t) :=
      funext fun t ↦ Real.rpow_def_of_pos (by norm_num) (-t)
    rw [← hfun] at hcomp; simpa only [zero_mul] using hcomp.mul_const s
  have hq2_adm : IsAdmissibleFiniteStepControlLaw singleIntegratorDynamics Xc Zc ceU 2 q2 := by
    intro x hx zbar hzbar; rw [hmem_Xc] at hx
    refine ⟨fun _ ↦ ?_, fun k ↦ ?_⟩
    · change ‖((2 : ℕ) : ℝ)⁻¹ • (zbar - x)‖ ≤ 2
      rw [norm_smul, Real.norm_eq_abs, norm_eq_abs_zero, PiLp.sub_apply]
      have hdiff : |zbar 0 - x 0| ≤ 3 := by
        rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hzbar.1, hzbar.2]
      norm_num; linarith
    · rw [hmem_Xc]; rcases (by omega : k.val = 0 ∨ k.val = 1) with hk | hk <;> rw [hk]
      · have h1 : agentRollout singleIntegratorDynamics x (extendControl (q2 x zbar)) 1 0 =
            (x 0 + zbar 0) / 2 := by
          simp only [agentRollout_succ, agentRollout_zero, singleIntegratorDynamics_def,
            extendControl_of_lt _ (by decide : 0 < 2), q2, singleIntegratorSteering_def,
            PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; norm_num; ring
        rw [zero_add, h1]; constructor <;> linarith [hx.1, hx.2, hzbar.1, hzbar.2]
      · rw [singleIntegratorSteering_rollout_M (by decide) x zbar]
        exact ⟨by linarith [hzbar.1], by linarith [hzbar.2]⟩
  have hq2_dec : ∀ (f : ℕ → ℝ) (_ : f 0 = 0) x₀ c j,
      ‖closedLoopOuter singleIntegratorDynamics 2 q2 x₀ (fun _ ↦ c) j - c‖ ≤
        β ‖x₀ - c‖ (f j) := fun f hf0 x₀ c j ↦ by
    cases j with
    | zero => simp [closedLoopOuter_zero, β, hf0]
    | succ j =>
      rw [closedLoopOuter_succ, singleIntegratorSteering_rollout_M (by decide), sub_self, norm_zero]
      exact mul_nonneg (Real.rpow_pos_of_pos (by norm_num) _).le (norm_nonneg _)
  have hctrl_Xc : ∀ j i, IsOCPFeasible singleIntegratorDynamics Xc ceU ceAlpha 2
      (z j i) (localBarycenter (G j) (z j) i) (localHull (G j) (z j) i) (ceCtrl j i) := by
    intro j i; have hok := ceStepOK_all j i; have hf := hok.1.1
    refine ⟨fun k ↦ ⟨?_, (hf.1 k).2⟩, ⟨?_, hf.2.1.2⟩, hf.2.2⟩
    · rw [hmem_Xc]; rcases (by omega : k.val = 0 ∨ k.val = 1) with hk | hk <;> rw [hk]
      · rw [agentRollout_zero]; have hu := ceState_in_unit j i
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      · have h1 : agentRollout singleIntegratorDynamics (z j i) (extendControl (ceCtrl j i)) 1 0 =
            z j i 0 + ceCtrl j i 0 0 := by
          simp [agentRollout_succ, agentRollout_zero, singleIntegratorDynamics_def]
        rw [h1]; have hu := ceState_in_unit j i; have hc := abs_le.1 hok.2.2.2
        constructor <;> linarith [hu.1, hu.2, hc.1, hc.2]
    · have hroll := rollout_ceOptCtrl_two (z j i 0) (localBarycenter (G j) (z j) i 0)
        (ceUPrev j i 0) (z (j + 1) i 0)
      rw [e1_eta (z j i), e1_eta (z (j + 1) i)] at hroll
      change agentRollout singleIntegratorDynamics (z j i) (extendControl (ceCtrl j i)) 2 =
        z (j + 1) i at hroll
      rw [hroll, hmem_Xc]; have hu := ceState_in_unit (j + 1) i
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hfeas_sub : ∀ {j i u}, IsOCPFeasible singleIntegratorDynamics Xc ceU ceAlpha 2
      (z j i) (localBarycenter (G j) (z j) i) (localHull (G j) (z j) i) u →
      IsOCPFeasible singleIntegratorDynamics Set.univ ceU ceAlpha 2
        (z j i) (localBarycenter (G j) (z j) i) (localHull (G j) (z j) i) u :=
    fun hu ↦ ⟨fun k ↦ ⟨trivial, (hu.1 k).2⟩, ⟨trivial, hu.2.1.2⟩, hu.2.2⟩
  have hopt_Xc : ∀ j i, IsOCPPrimaryOptimal singleIntegratorDynamics Xc ceU ceQ ceR ceAlpha 2
      (z j i) (localBarycenter (G j) (z j) i) (ceUPrev j i) (localHull (G j) (z j) i)
      (ceCtrl j i) := fun j i ↦
    ⟨hctrl_Xc j i, fun u' hu' ↦ (ceStepOK_all j i).1.2 u' (hfeas_sub hu')⟩
  have hprim_Xc : ∀ j i, primaryOptimalTerminalSet singleIntegratorDynamics Xc ceU ceQ ceR ceAlpha 2
      (z j i) (localBarycenter (G j) (z j) i) (ceUPrev j i) (localHull (G j) (z j) i) =
      {z (j + 1) i} := fun j i ↦ by
    ext η; simp only [mem_primaryOptimalTerminalSet_iff, mem_singleton_iff]; constructor
    · rintro ⟨u', hu', rfl⟩
      have hmem : agentRollout singleIntegratorDynamics (z j i) (extendControl u') 2 ∈
          primaryOptimalTerminalSet singleIntegratorDynamics Set.univ ceU ceQ ceR ceAlpha 2
            (z j i) (localBarycenter (G j) (z j) i) (ceUPrev j i) (localHull (G j) (z j) i) :=
        ⟨u', ⟨hfeas_sub hu'.1, fun w hw ↦
          le_trans (hu'.2 (ceCtrl j i) (hctrl_Xc j i)) ((ceStepOK_all j i).1.2 w hw)⟩, rfl⟩
      rwa [(ceStepOK_all j i).2.1, mem_singleton_iff] at hmem
    · rintro rfl
      have hroll := rollout_ceOptCtrl_two (z j i 0) (localBarycenter (G j) (z j) i 0)
        (ceUPrev j i 0) (z (j + 1) i 0)
      rw [e1_eta (z j i), e1_eta (z (j + 1) i)] at hroll; exact ⟨ceCtrl j i, hopt_Xc j i, hroll⟩
  have hri_Xc : ∀ j i, SatisfiesRIExistence (localHull (G j) (z j) i)
      (primaryOptimalTerminalSet singleIntegratorDynamics Xc ceU ceQ ceR ceAlpha 2
        (z j i) (localBarycenter (G j) (z j) i) (ceUPrev j i) (localHull (G j) (z j) i)) :=
    fun j i hnt ↦ by
      rw [hprim_Xc j i]; have h := (ceStepOK_all j i).2.2.1 hnt; rwa [(ceStepOK_all j i).2.1] at h
  refine ⟨G, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ Xc, fun _ ↦ Zc, fun _ ↦ ceU, fun _ ↦ ceQ,
    fun _ ↦ ceR, fun _ ↦ ceAlpha, 2, 2, fun _ ↦ q2, β, z 0, fun _ ↦ e1 0, z, ceCtrl, ceUPrev,
    by decide, by norm_num, ceGraph_hasJointSpanningTree, fun _ ↦ rank_controllability_one_one,
    fun _ ↦ ⟨isCompact_closedBall _ _, convex_closedBall _ _, ⟨e1 0, (hmem_Xc _).2 (by norm_num)⟩,
      ceU_eq ▸ isCompact_closedBall 0 2, ceU_eq ▸ convex_closedBall 0 2, ceU_eq ▸ Subset.rfl⟩,
    fun _ ↦ by rw [ltiDynamics_one_one]; exact isKBounded_add_linear Xc ceU,
    fun _ ↦ ceQR_posDef, fun _ ↦ ceAlpha_spec,
    fun _ ↦ by rw [ltiDynamics_one_one]; exact ⟨hq2_adm,
      ⟨hq2_adm, hβ_KL, fun x₀ _ c _ j ↦ hq2_dec (fun k ↦ (k : ℝ)) Nat.cast_zero x₀ c j⟩,
      ⟨hq2_adm, hβ_KL, fun x₀ _ c _ j ↦ hq2_dec (fun k ↦ ((k * 2 : ℕ) : ℝ)) (by simp) x₀ c j⟩⟩,
    fun j i ↦ ceHull_subset_unit j i (localBarycenter_mem_localHull (G j) (z j) i),
    fun j i ↦ ceSteeringSlack hZc_Xc j i _, rfl, rfl,
    fun j i ↦ by simp only [show (0 : ℕ) < 2 by decide, ↓reduceDIte]; exact ceUPrev_succ_eq j i,
    ?_, fun j i ↦ by dsimp only; rw [ltiDynamics_one_one]; exact hopt_Xc j i, ?_, ?_, ?_,
    ceState_diam_ge, ceState_not_consensus⟩
  · intro j i; dsimp only; rw [ltiDynamics_one_one]
    have hroll := rollout_ceOptCtrl_two (z j i 0) (localBarycenter (G j) (z j) i 0)
      (ceUPrev j i 0) (z (j + 1) i 0)
    rw [e1_eta (z j i), e1_eta (z (j + 1) i)] at hroll; exact ⟨hctrl_Xc j i, hroll.symm⟩
  · intro j i; dsimp only; rw [ltiDynamics_one_one]
    refine ⟨hri_Xc j i, fun hnt ↦ ?_⟩; obtain ⟨ξ, hξp, hξri⟩ := hri_Xc j i hnt
    exact ⟨ξ, primaryOptimalTerminalSet_subset_feasibleTerminalSet _ _ _ _ _ _ _ _ _ _ _ hξp, hξri⟩
  · intro j i; dsimp only; rw [ltiDynamics_one_one]
    refine ⟨primaryOptimalTerminalSet_subset_hull _ _ _ _ _ _ _ _ _ _ _, ?_⟩
    rw [hprim_Xc j i]; exact ⟨rfl, fun η hη ↦ (mem_singleton_iff.1 hη) ▸ le_rfl⟩
  · refine satisfiesMoreauStrictConvexity_of_lexicographicPrimaryOptimal
      (g := fun _ ↦ singleIntegratorDynamics) (X := fun _ ↦ Xc) (U := fun _ ↦ ceU)
      (Q := fun _ ↦ ceQ) (R := fun _ ↦ ceR) (α := fun _ ↦ ceAlpha) (M := 2) (u_prev := ceUPrev)
      hri_Xc (fun j i ↦ ?_)
    rw [hprim_Xc j i]; exact ⟨rfl, fun η hη ↦ (mem_singleton_iff.1 hη) ▸ le_rfl⟩

/-- No uniform positive convex-combination weight floor `μ > 0`
(`SatisfiesUniformMoreauStrictConvexity`) exists for the Theorem 2 counterexample trajectory
`(theorem2CounterexampleGraph, theorem2CounterexampleState)`. -/
theorem not_uniformWeights_of_counterexample_theorem2 :
    ¬ ∃ μ : ℝ, SatisfiesUniformMoreauStrictConvexity
      theorem2CounterexampleGraph theorem2CounterexampleState μ := by
  rintro ⟨μ, hU⟩
  exact ceState_not_consensus
    (achievesAsymptoticConsensus_of_uniformMoreauStrictConvexity (by decide)
      ceGraph_hasJointSpanningTree hU)

/-- No continuous graph-dependent strict-convexity selection law `Φ` exists generating the
Theorem 2 counterexample trajectory
`(theorem2CounterexampleGraph, theorem2CounterexampleState)`. -/
theorem not_continuousSelection_of_counterexample_theorem2 :
    ¬ ∃ Φ : _root_.Digraph (Fin 8) → AgentState 8 1 → AgentState 8 1,
      (∀ H, Continuous (Φ H)) ∧
      (∀ H x i, Φ H x i ∈ localHull H x i) ∧
      (∀ H x i, (localHull H x i).Nontrivial →
        Φ H x i ∈ intrinsicInterior ℝ (localHull H x i)) ∧
      (∀ j, theorem2CounterexampleState (j + 1) =
        Φ (theorem2CounterexampleGraph j) (theorem2CounterexampleState j)) := by
  rintro ⟨Φ, hcont, hhull, hri, htraj⟩
  exact ceState_not_consensus
    (achievesAsymptoticConsensus_of_continuous_strictConvexity (by decide)
      ceGraph_hasJointSpanningTree hcont hhull hri htraj)

end MainTheorems

end Dynamics

end Papers.arxiv_2602_14714
