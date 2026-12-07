module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanmin Li, Yury Demidovich, Peter
   Richtárik, "Parallel AI Agent Collaboration as Graph-Structured Distributed Block
   Optimization", arXiv:2610.30074 (v1), https://arxiv.org/abs/2610.30074. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30074.Defs
public import Papers.arxiv_2610_30074.Integration
public import Papers.arxiv_2610_30074.Convergence
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Tactic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice

/-!
# Work and Cost Allocation

Formalization of Section 5 (`sec:allocation`) from Hanmin Li, Yury Demidovich, and Peter
Richtárik, *Parallel AI Agent Collaboration as Graph-Structured Distributed Block Optimization*
(`arXiv:2610.30074v1`), using standard Lean axioms.

## Main declarations

- **Assignment optimization LP** (`eq:lp`): `blockCoverage_eq_sum_matching_mem`,
  `IsAssignmentLPFeasible`, `assignmentSimplex`, `isClosed_assignmentSimplex`,
  `isCompact_assignmentSimplex`, `exists_assignmentLP_maximizer`.
- **Optimistic costs and expected round cost** (`eq:optimistic-cost`): `optimisticDuration`,
  `optimisticCost`, `expectedRoundCost`, `expectedRoundCost_nonneg`,
  `expectedRoundCost_optimisticCost`.
- **Round horizon and resource bounds** (`eq:horizon`, `eq:resource-bounds`): `roundHorizon`,
  `exp_decay_bound`, `roundHorizon_exp_le`, `expected_objGap_le_eps_at_roundHorizon_safe`,
  `expected_objGap_le_eps_at_roundHorizon_optimistic`,
  `expected_objGap_le_eps_at_roundHorizon_optimisticRound`, `totalTime_le_mul_roundHorizon`,
  `totalExpectedCost_le_mul_roundHorizon`.

## Source correspondence

- `main.tex` (`sec:allocation`, eqs. (22)--(26)).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_30074

open Finset
open MeasureTheory (Measure)
open scoped MeasureTheory

/-! ### 1. Assignment Optimization LP (`sec:allocation`, `eq:lp`) -/

section AssignmentLP

variable {I B : Type*} [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B]

/-- Rewriting `blockCoverage` in the double-sum form of the LP coverage constraint (`eq:lp`). -/
theorem blockCoverage_eq_sum_matching_mem (η : I → B → ℝ) (p : Matching I B → ℝ) (b : B) :
    blockCoverage η p b =
      ∑ m : Matching I B, p m * ∑ i : I, if (i, b) ∈ m.1 then η i b else 0 := by
  simp_rw [blockCoverage_def, marginalAssignProb_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp

/-- Feasibility predicate for the assignment optimization linear program (`eq:lp`). -/
def IsAssignmentLPFeasible (η : I → B → ℝ → ℝ) (C : Matching I B → ℝ → ℝ) (h b₀ : ℝ)
    (p : Matching I B → ℝ) (a : ℝ) : Prop :=
  IsProbDist p ∧ (∑ m : Matching I B, p m * C m h ≤ b₀) ∧
    ∀ b : B, a ≤ blockCoverage (fun i b' ↦ η i b' h) p b

theorem isAssignmentLPFeasible_def (η : I → B → ℝ → ℝ) (C : Matching I B → ℝ → ℝ) (h b₀ : ℝ)
    (p : Matching I B → ℝ) (a : ℝ) :
    IsAssignmentLPFeasible η C h b₀ p a ↔
      IsProbDist p ∧ (∑ m : Matching I B, p m * C m h ≤ b₀) ∧
        ∀ b : B, a ≤ blockCoverage (fun i b' ↦ η i b' h) p b :=
  Iff.rfl

/-- Budget-constrained assignment simplex `{p | IsProbDist p ∧ ∑ m, p m * C m h ≤ b₀}`
(`eq:lp`). -/
def assignmentSimplex (C : Matching I B → ℝ → ℝ) (h b₀ : ℝ) : Set (Matching I B → ℝ) :=
  {p : Matching I B → ℝ | IsProbDist p ∧ ∑ m : Matching I B, p m * C m h ≤ b₀}

theorem assignmentSimplex_def (C : Matching I B → ℝ → ℝ) (h b₀ : ℝ) :
    assignmentSimplex C h b₀ =
      {p : Matching I B → ℝ | IsProbDist p ∧ ∑ m : Matching I B, p m * C m h ≤ b₀} := by
  rfl

@[simp]
theorem mem_assignmentSimplex_iff {C : Matching I B → ℝ → ℝ} {h b₀ : ℝ}
    {p : Matching I B → ℝ} :
    p ∈ assignmentSimplex C h b₀ ↔ IsProbDist p ∧ ∑ m : Matching I B, p m * C m h ≤ b₀ :=
  Iff.rfl

theorem isAssignmentLPFeasible_iff_minCoverage [Nonempty B] (η : I → B → ℝ → ℝ)
    (C : Matching I B → ℝ → ℝ) (h b₀ : ℝ) (p : Matching I B → ℝ) (a : ℝ) :
    IsAssignmentLPFeasible η C h b₀ p a ↔
      p ∈ assignmentSimplex C h b₀ ∧ a ≤ minCoverage (fun i b' ↦ η i b' h) p := by
  rw [isAssignmentLPFeasible_def, mem_assignmentSimplex_iff, le_minCoverage_iff, and_assoc]

theorem isClosed_assignmentSimplex (C : Matching I B → ℝ → ℝ) (h b₀ : ℝ) :
    IsClosed (assignmentSimplex C h b₀) := by
  have hset : assignmentSimplex C h b₀ =
      (⋂ m : Matching I B, {p : Matching I B → ℝ | 0 ≤ p m}) ∩
        {p : Matching I B → ℝ | ∑ m : Matching I B, p m = 1} ∩
        {p : Matching I B → ℝ | ∑ m : Matching I B, p m * C m h ≤ b₀} := by
    ext p
    simp only [mem_assignmentSimplex_iff, isProbDist_def, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]
  rw [hset]
  refine ((isClosed_iInter fun m ↦ isClosed_le continuous_const (continuous_apply m)).inter
    (isClosed_eq (continuous_finsetSum _ fun m _ ↦ continuous_apply m) continuous_const)).inter
    (isClosed_le (continuous_finsetSum _ fun m _ ↦ (continuous_apply m).mul continuous_const)
      continuous_const)

/-- The budget-constrained assignment simplex is compact. -/
theorem isCompact_assignmentSimplex (C : Matching I B → ℝ → ℝ) (h b₀ : ℝ) :
    IsCompact (assignmentSimplex C h b₀) := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : Matching I B ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hbox.of_isClosed_subset (isClosed_assignmentSimplex C h b₀) fun p hp _ _ ↦ ?_
  rw [mem_assignmentSimplex_iff] at hp
  exact ⟨hp.1.nonneg _, hp.1.le_one _⟩

theorem continuous_blockCoverage (η : I → B → ℝ) (b : B) :
    Continuous (fun p : Matching I B → ℝ ↦ blockCoverage η p b) := by
  have hfun : (fun p : Matching I B → ℝ ↦ blockCoverage η p b) =
      fun p ↦ ∑ i : I, (∑ m : Matching I B, if (i, b) ∈ m.1 then p m else 0) * η i b := by
    ext p; simp_rw [blockCoverage_def, marginalAssignProb_def]
  rw [hfun]
  refine continuous_finsetSum _ fun i _ ↦ Continuous.mul (continuous_finsetSum _ fun m _ ↦ ?_)
    continuous_const
  by_cases hm : (i, b) ∈ m.1
  · simp only [hm, ↓reduceIte]; exact continuous_apply m
  · simp only [hm, ↓reduceIte]; exact continuous_const

theorem continuous_minCoverage [Nonempty B] (η : I → B → ℝ) :
    Continuous (fun p : Matching I B → ℝ ↦ minCoverage η p) := by
  have hfun : (fun p : Matching I B → ℝ ↦ minCoverage η p) =
      Finset.univ.inf' Finset.univ_nonempty (fun b p ↦ blockCoverage η p b) := by
    ext p; rw [minCoverage_def]; simp only [Finset.inf'_apply]
  rw [hfun]
  exact Continuous.finset_inf' Finset.univ_nonempty fun b _ ↦ continuous_blockCoverage η b

/-- Existence of an optimal solution `(pStar, aStar)` to the assignment optimization LP (`eq:lp`)
whenever its feasible set is nonempty. -/
theorem exists_assignmentLP_maximizer [Nonempty B] (η : I → B → ℝ → ℝ)
    (C : Matching I B → ℝ → ℝ) (h b₀ : ℝ) (hfeas : ∃ p a, IsAssignmentLPFeasible η C h b₀ p a) :
    ∃ pStar aStar, IsAssignmentLPFeasible η C h b₀ pStar aStar ∧
      ∀ p a, IsAssignmentLPFeasible η C h b₀ p a → a ≤ aStar := by
  obtain ⟨p₀, _, hp₀⟩ := hfeas
  have hne : (assignmentSimplex C h b₀).Nonempty :=
    ⟨p₀, mem_assignmentSimplex_iff.mpr ⟨hp₀.1, hp₀.2.1⟩⟩
  obtain ⟨pStar, hp_mem, hp_max⟩ :=
    (isCompact_assignmentSimplex C h b₀).exists_isMaxOn hne
      (continuous_minCoverage (fun i b' ↦ η i b' h)).continuousOn
  refine ⟨pStar, minCoverage (fun i b' ↦ η i b' h) pStar, ?_, fun p a hpa ↦ ?_⟩
  · exact (isAssignmentLPFeasible_iff_minCoverage η C h b₀ pStar _).mpr ⟨hp_mem, le_rfl⟩
  · obtain ⟨hpm, ha_le⟩ := (isAssignmentLPFeasible_iff_minCoverage η C h b₀ p a).mp hpa
    exact ha_le.trans (hp_max hpm)

end AssignmentLP

/-! ### 2. Optimistic Cost, Round Horizon, and Resource Bounds -/

section RateCostTradeoff

/-- Optimistic per-round duration $d(h) = d_\lambda(h) + \tau_{\mathrm{union}}(h)$
(`eq:optimistic-cost`). -/
def optimisticDuration (d_lam tau_union : ℝ → ℝ) (h : ℝ) : ℝ := d_lam h + tau_union h

theorem optimisticDuration_def (d_lam tau_union : ℝ → ℝ) (h : ℝ) :
    optimisticDuration d_lam tau_union h = d_lam h + tau_union h := by rfl

/-- Optimistic per-matching token cost
$C(\mathcal{M}, h) = C_\lambda(\mathcal{M}, h) + C_{\mathrm{union}}(\mathcal{M}, h)$
(`eq:optimistic-cost`). -/
def optimisticCost {I B : Type*} (C_lam C_union : Matching I B → ℝ → ℝ) (m : Matching I B)
    (h : ℝ) : ℝ := C_lam m h + C_union m h

theorem optimisticCost_def {I B : Type*} (C_lam C_union : Matching I B → ℝ → ℝ)
    (m : Matching I B) (h : ℝ) :
    optimisticCost C_lam C_union m h = C_lam m h + C_union m h := by rfl

/-- Expected per-round token cost $\overline{C}(h) = \sum_{\mathcal{M}} p_{\mathcal{M}}
C(\mathcal{M}, h)$ (`sec:allocation`). -/
def expectedRoundCost {I B : Type*} [Fintype (Matching I B)] (C : Matching I B → ℝ → ℝ)
    (p : Matching I B → ℝ) (h : ℝ) : ℝ := ∑ m : Matching I B, p m * C m h

theorem expectedRoundCost_def {I B : Type*} [Fintype (Matching I B)]
    (C : Matching I B → ℝ → ℝ) (p : Matching I B → ℝ) (h : ℝ) :
    expectedRoundCost C p h = ∑ m : Matching I B, p m * C m h := by rfl

theorem expectedRoundCost_nonneg {I B : Type*} [Fintype (Matching I B)]
    {C : Matching I B → ℝ → ℝ} {p : Matching I B → ℝ} (hp : IsProbDist p)
    {h : ℝ} (hC : ∀ m, 0 ≤ C m h) : 0 ≤ expectedRoundCost C p h := by
  rw [expectedRoundCost_def]
  exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (hp.nonneg m) (hC m)

theorem expectedRoundCost_optimisticCost {I B : Type*} [Fintype (Matching I B)]
    (C_lam C_union : Matching I B → ℝ → ℝ) (p : Matching I B → ℝ) (h : ℝ) :
    expectedRoundCost (optimisticCost C_lam C_union) p h =
      expectedRoundCost C_lam p h + expectedRoundCost C_union p h := by
  simp_rw [expectedRoundCost_def, optimisticCost_def, mul_add, Finset.sum_add_distrib]

/-- Sufficient number of rounds $K_\varepsilon = \lceil (\Lambda / (\mu a)) \log(\Delta_0 /
\varepsilon) \rceil$ (`eq:horizon`). -/
noncomputable def roundHorizon (Λ μ a Δ₀ ε : ℝ) : ℕ :=
  Nat.ceil ((Λ / (μ * a)) * Real.log (Δ₀ / ε))

theorem roundHorizon_def (Λ μ a Δ₀ ε : ℝ) :
    roundHorizon Λ μ a Δ₀ ε = Nat.ceil ((Λ / (μ * a)) * Real.log (Δ₀ / ε)) := by rfl

/-- Elementary exponential decay bound $(1 - \theta)^K \Delta_0 \le e^{-K\theta} \Delta_0$. -/
theorem exp_decay_bound {θ Δ₀ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hΔ₀ : 0 ≤ Δ₀) (K : ℕ) :
    (1 - θ) ^ K * Δ₀ ≤ Real.exp (- (K : ℝ) * θ) * Δ₀ := by
  have h1 : 1 - θ ≤ Real.exp (-θ) := by linarith [Real.add_one_le_exp (-θ)]
  have hpow : (1 - θ) ^ K ≤ (Real.exp (-θ)) ^ K := pow_le_pow_left₀ (sub_nonneg.mpr hθ.2) h1 K
  rw [← Real.exp_nsmul, nsmul_eq_mul, mul_neg, ← neg_mul] at hpow
  exact mul_le_mul_of_nonneg_right hpow hΔ₀

/-- Exponential and geometric tail bounds at and beyond `roundHorizon` (`eq:horizon`). -/
theorem roundHorizon_exp_le {Λ μ a Δ₀ ε : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) (hΛ : 1 ≤ Λ) (hε : 0 < ε) (hΔ : ε < Δ₀) {K : ℕ}
    (hK : roundHorizon Λ μ a Δ₀ ε ≤ K) :
    Real.exp (- (K : ℝ) * (μ * a / Λ)) * Δ₀ ≤ ε ∧ (1 - μ * a / Λ) ^ K * Δ₀ ≤ ε := by
  have hΔ_pos : 0 < Δ₀ := hε.trans hΔ
  have hΛ_pos : 0 < Λ := zero_lt_one.trans_le hΛ
  have hθ_pos : 0 < μ * a / Λ := div_pos (mul_pos hμ0 ha0) hΛ_pos
  have hθ_le : μ * a / Λ ≤ 1 := by
    rw [div_le_one hΛ_pos]
    exact (mul_le_mul hμ1 ha1 ha0.le zero_le_one).trans ((one_mul 1).trans_le hΛ)
  have hceil : (Λ / (μ * a)) * Real.log (Δ₀ / ε) ≤ (K : ℝ) := by
    have h1 : (Λ / (μ * a)) * Real.log (Δ₀ / ε) ≤ ((roundHorizon Λ μ a Δ₀ ε : ℕ) : ℝ) := by
      rw [roundHorizon_def]; exact Nat.le_ceil _
    exact h1.trans (by exact_mod_cast hK)
  have hmul : Real.log (Δ₀ / ε) ≤ (K : ℝ) * (μ * a / Λ) := by
    have h1 := mul_le_mul_of_nonneg_right hceil hθ_pos.le
    have hc : (Λ / (μ * a)) * Real.log (Δ₀ / ε) * (μ * a / Λ) = Real.log (Δ₀ / ε) := by
      field_simp [hΛ_pos.ne', hμ0.ne', ha0.ne']
    rwa [hc] at h1
  have hneg : - (K : ℝ) * (μ * a / Λ) ≤ Real.log (ε / Δ₀) := by
    have := Real.log_div hΔ_pos.ne' hε.ne'
    have := Real.log_div hε.ne' hΔ_pos.ne'
    linarith
  have hexp_mul : Real.exp (- (K : ℝ) * (μ * a / Λ)) * Δ₀ ≤ ε := by
    have hexp := (Real.exp_le_exp.mpr hneg).trans_eq (Real.exp_log (div_pos hε hΔ_pos))
    have h1 := mul_le_mul_of_nonneg_right hexp hΔ_pos.le
    rwa [div_mul_cancel₀ ε hΔ_pos.ne'] at h1
  exact ⟨hexp_mul, (exp_decay_bound ⟨hθ_pos.le, hθ_le⟩ hΔ_pos.le K).trans hexp_mul⟩

/-- Expected objective gap at or beyond `roundHorizon` for `safeCandidate`. -/
theorem expected_objGap_le_eps_at_roundHorizon_safe
    {I B A Ω : Type*} {X : B → Type*} [Fintype I] [Fintype B] [Nonempty B]
    [DecidableEq I] [DecidableEq B] [∀ b, Fintype (X b)] [∀ b, Nonempty (X b)] [Fintype A]
    {F : (∀ b, X b) → ℝ} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P] {ℋ : MeasureTheory.Filtration ℕ mΩ}
    {x : ℕ → Ω → ∀ b, X b} {M : ℕ → Ω → Matching I B} {p : Matching I B → ℝ}
    {η : I → B → ℝ} {μ : ℝ} (d : FactorDecomposition X A F) {G : SimpleGraph B}
    (hcert : d.IsDependencyCertificate G) {γ : Finset B → ℝ} (hγ : G.IsFractionalColoring γ)
    {Y : ℕ → Ω → I → ∀ b, X b}
    (hx_meas : ∀ k, @Measurable Ω (∀ b, X b) (ℋ k) ⊤ (x k))
    (hM_meas : ∀ k, @Measurable Ω (Matching I B) mΩ ⊤ (M k))
    (hY_meas : ∀ k, @Measurable Ω (I → ∀ b, X b) mΩ ⊤ (Y k))
    (hp : IsProbDist p) (hdist : CondAssignDist P ℋ M p)
    (hη : ∀ i b, η i b ∈ Set.Icc (0 : ℝ) 1) (horacle : CondLocalImprove P ℋ M x Y F p η)
    (herror : BlockErrorBound P x F μ)
    (hg : ∀ k ω, ∀ pair ∈ (M k ω).1, 0 ≤ singletonGain F (x k ω) pair.2 (Y k ω pair.1 pair.2))
    (hrule : ∀ k ω, x (k + 1) ω = safeCandidate G F (x k ω) (M k ω).1 (Y k ω) γ)
    {x₀ : ∀ b, X b} (hx0 : ∀ ω, x 0 ω = x₀) (ha_pos : 0 < minCoverage η p)
    {ε : ℝ} (hε : 0 < ε) (hΔ : ε < objGap F x₀)
    {K : ℕ} (hK : roundHorizon (G.totalWeight γ) μ (minCoverage η p) (objGap F x₀) ε ≤ K) :
    ∫ ω, objGap F (x K ω) ∂P ≤ ε := by
  have hconv := geometricConvergence_safe d hcert hγ hx_meas hM_meas hY_meas hp hdist hη horacle
    herror hg hrule hx0 K
  rw [contractionFactor_def] at hconv
  exact hconv.trans (roundHorizon_exp_le ha_pos (minCoverage_le_one hp hη) herror.pos
    herror.le_one (one_le_totalWeight_of_nonempty hγ) hε hΔ hK).2

/-- Expected objective gap at or beyond `roundHorizon` for `optimisticCandidate`. -/
theorem expected_objGap_le_eps_at_roundHorizon_optimistic
    {I B A Ω : Type*} {X : B → Type*} [Fintype I] [Fintype B] [Nonempty B]
    [DecidableEq I] [DecidableEq B] [∀ b, Fintype (X b)] [∀ b, Nonempty (X b)] [Fintype A]
    {F : (∀ b, X b) → ℝ} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P] {ℋ : MeasureTheory.Filtration ℕ mΩ}
    {x : ℕ → Ω → ∀ b, X b} {M : ℕ → Ω → Matching I B} {p : Matching I B → ℝ}
    {η : I → B → ℝ} {μ : ℝ} (d : FactorDecomposition X A F) {G : SimpleGraph B}
    (hcert : d.IsDependencyCertificate G) {γ : Finset B → ℝ} (hγ : G.IsFractionalColoring γ)
    {Y : ℕ → Ω → I → ∀ b, X b}
    (hx_meas : ∀ k, @Measurable Ω (∀ b, X b) (ℋ k) ⊤ (x k))
    (hM_meas : ∀ k, @Measurable Ω (Matching I B) mΩ ⊤ (M k))
    (hY_meas : ∀ k, @Measurable Ω (I → ∀ b, X b) mΩ ⊤ (Y k))
    (hp : IsProbDist p) (hdist : CondAssignDist P ℋ M p)
    (hη : ∀ i b, η i b ∈ Set.Icc (0 : ℝ) 1) (horacle : CondLocalImprove P ℋ M x Y F p η)
    (herror : BlockErrorBound P x F μ)
    (hg : ∀ k ω, ∀ pair ∈ (M k ω).1, 0 ≤ singletonGain F (x k ω) pair.2 (Y k ω pair.1 pair.2))
    {unionValid : ℕ → Ω → Prop} [∀ k ω, Decidable (unionValid k ω)]
    (hrule : ∀ k ω,
      x (k + 1) ω = optimisticCandidate G F (x k ω) (M k ω).1 (Y k ω) γ (unionValid k ω))
    {x₀ : ∀ b, X b} (hx0 : ∀ ω, x 0 ω = x₀) (ha_pos : 0 < minCoverage η p)
    {ε : ℝ} (hε : 0 < ε) (hΔ : ε < objGap F x₀)
    {K : ℕ} (hK : roundHorizon (G.totalWeight γ) μ (minCoverage η p) (objGap F x₀) ε ≤ K) :
    ∫ ω, objGap F (x K ω) ∂P ≤ ε := by
  have hconv := geometricConvergence_optimistic d hcert hγ hx_meas hM_meas hY_meas hp hdist hη
    horacle herror hg hrule hx0 K
  rw [contractionFactor_def] at hconv
  exact hconv.trans (roundHorizon_exp_le ha_pos (minCoverage_le_one hp hη) herror.pos
    herror.le_one (one_le_totalWeight_of_nonempty hγ) hε hΔ hK).2

/-- Expected objective gap at or beyond `roundHorizon` for `optimisticRound` (`alg:round`). -/
theorem expected_objGap_le_eps_at_roundHorizon_optimisticRound
    {I B A Ω : Type*} {X : B → Type*} [Fintype I] [Fintype B] [Nonempty B]
    [DecidableEq I] [DecidableEq B] [∀ b, Fintype (X b)] [∀ b, Nonempty (X b)] [Fintype A]
    {F : (∀ b, X b) → ℝ} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P] {ℋ : MeasureTheory.Filtration ℕ mΩ}
    {x : ℕ → Ω → ∀ b, X b} {M : ℕ → Ω → Matching I B} {p : Matching I B → ℝ}
    {η : I → B → ℝ} {μ : ℝ} (d : FactorDecomposition X A F) {G : SimpleGraph B}
    (hcert : d.IsDependencyCertificate G) {γ : Finset B → ℝ} (hγ : G.IsFractionalColoring γ)
    (raw : ℕ → Ω → I → ∀ b, Option (X b))
    (hx_meas : ∀ k, @Measurable Ω (∀ b, X b) (ℋ k) ⊤ (x k))
    (hM_meas : ∀ k, @Measurable Ω (Matching I B) mΩ ⊤ (M k))
    (hraw_meas : ∀ k, @Measurable Ω (I → ∀ b, Option (X b)) mΩ ⊤ (raw k))
    (hp : IsProbDist p) (hdist : CondAssignDist P ℋ M p)
    (hη : ∀ i b, η i b ∈ Set.Icc (0 : ℝ) 1)
    (horacle : CondLocalImprove P ℋ M x (fun k ω ↦ filterProposals F (x k ω) (raw k ω)) F p η)
    (herror : BlockErrorBound P x F μ)
    {unionValid : ℕ → Ω → Prop} [∀ k ω, Decidable (unionValid k ω)]
    (hrule : ∀ k ω,
      x (k + 1) ω = optimisticRound G F (x k ω) (M k ω).1 (raw k ω) γ (unionValid k ω))
    {x₀ : ∀ b, X b} (hx0 : ∀ ω, x 0 ω = x₀) (ha_pos : 0 < minCoverage η p)
    {ε : ℝ} (hε : 0 < ε) (hΔ : ε < objGap F x₀)
    {K : ℕ} (hK : roundHorizon (G.totalWeight γ) μ (minCoverage η p) (objGap F x₀) ε ≤ K) :
    ∫ ω, objGap F (x K ω) ∂P ≤ ε := by
  have hconv := geometricConvergence_optimisticRound d hcert hγ raw hx_meas hM_meas hraw_meas hp
    hdist hη horacle herror hrule hx0 K
  rw [contractionFactor_def] at hconv
  exact hconv.trans (roundHorizon_exp_le ha_pos (minCoverage_le_one hp hη) herror.pos
    herror.le_one (one_le_totalWeight_of_nonempty hγ) hε hΔ hK).2

/-- Total elapsed-time bound $T_\varepsilon \le d(h) K_\varepsilon$ (`eq:resource-bounds`). -/
theorem totalTime_le_mul_roundHorizon {d : ℝ → ℝ} {h Λ μ a Δ₀ ε : ℝ} {roundTime : ℕ → ℝ}
    (ht : ∀ k < roundHorizon Λ μ a Δ₀ ε, roundTime k ≤ d h) :
    ∑ k ∈ Finset.range (roundHorizon Λ μ a Δ₀ ε), roundTime k ≤
      d h * (roundHorizon Λ μ a Δ₀ ε : ℝ) :=
  (Finset.sum_le_sum fun k hk ↦ ht k (Finset.mem_range.mp hk)).trans_eq
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm])

/-- Total expected token-cost bound $\overline{C}_\varepsilon \le \overline{C}(h) K_\varepsilon$
(`eq:resource-bounds`). -/
theorem totalExpectedCost_le_mul_roundHorizon {I B : Type*} [Fintype (Matching I B)]
    {C : Matching I B → ℝ → ℝ} {p : Matching I B → ℝ} {h Λ μ a Δ₀ ε : ℝ} {roundCost : ℕ → ℝ}
    (hc : ∀ k < roundHorizon Λ μ a Δ₀ ε, roundCost k ≤ expectedRoundCost C p h) :
    ∑ k ∈ Finset.range (roundHorizon Λ μ a Δ₀ ε), roundCost k ≤
      expectedRoundCost C p h * (roundHorizon Λ μ a Δ₀ ε : ℝ) :=
  (Finset.sum_le_sum fun k hk ↦ hc k (Finset.mem_range.mp hk)).trans_eq
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm])

end RateCostTradeoff

end Papers.arxiv_2610_30074
