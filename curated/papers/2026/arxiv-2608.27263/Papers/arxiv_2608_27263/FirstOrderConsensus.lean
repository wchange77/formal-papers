module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Chiara Cicolani, Elisa Continelli, and Cristina Pignotti, "Asymptotic consensus and flocking under
decaying persistent excitation on rooted digraphs", arXiv:2608.27263 (v1),
https://arxiv.org/abs/2608.27263. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2608_27263.PathContraction

import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# First-Order Delayed Alignment and Consensus on Rooted Digraphs (`arXiv:2608.27263v1`)

This module formalizes Section 3 (*The first-order alignment model*) of Chiara Cicolani, Elisa
Continelli, and Cristina Pignotti, *Asymptotic consensus and flocking under decaying persistent
excitation on rooted digraphs* (`arXiv:2608.27263v1`, lines 233–539):

1. **Influence supremum, communication rates, Carathéodory solutions, and consensus**:
   the uniform supremum norm `DelayedAlignment.influenceSupNorm` (`K = ‖ψ‖_∞`), the pairwise
   Hegselmann–Krause communication rate `DelayedAlignment.firstOrderCommRate` (`b_{ij}(t)`), the
   first-order delayed alignment solution predicate `DelayedAlignment.IsFirstOrderAlignmentSol`
   together with its Volterra integral equivalence and classical-derivative bridge, and the
   asymptotic consensus predicate `DelayedAlignment.ConvergesToConsensus`.
2. **Excitation rescaling and preliminary epoch/trajectory estimates**:
   rescaling the persistent excitation constant below `1 / K`, directional scalar projection
   invariance on epochs, generalized epoch diameter monotonicity, uniform trajectory boundedness by
   the initial history norm `C₀`, and compactness positivity of the minimal influence bound
   `DelayedAlignment.minInfluenceOnBall` (`ψ₀ > 0`) on closed balls of radius `C₀`.
3. **Rooted-path epoch contraction and main asymptotic consensus theorem**:
   the first-order contraction factor `DelayedAlignment.firstOrderContractionFactor`
   (`Γ_n ∈ (0, 1)`), two-sided directional contraction across rooted epochs, one-step and iterated
   generalized diameter decay, and `DelayedAlignment.convergesToConsensus_of_isRootedAt`
   establishing asymptotic consensus whenever `0 ≤ β ≤ 1 / γ_r` on a rooted digraph without
   delay-smallness assumptions.
4. **Exponential consensus at `β = 0` and non-degenerate intended-domain witness**:
   the constant contraction factor `DelayedAlignment.firstOrderConstContraction` (`Γ`) with explicit
   exponential diameter decay under classical uniform persistent excitation, and a concrete
   non-equilibrium three-agent witness (`0 < solDiam x 0`) on `Digraph.outStarFinThree` at the
   critical decay exponent `β = 1 / γ_r`.

## Main declarations

- `DelayedAlignment.influenceSupNorm`, `DelayedAlignment.influenceSupNorm_def`,
  `DelayedAlignment.abs_le_influenceSupNorm`, `DelayedAlignment.le_influenceSupNorm`,
  `DelayedAlignment.influenceSupNorm_nonneg`, `DelayedAlignment.influenceSupNorm_pos`
- `DelayedAlignment.firstOrderCommRate`, `DelayedAlignment.firstOrderCommRate_def`,
  `DelayedAlignment.integrableOn_firstOrderCommRate`,
  `DelayedAlignment.ae_firstOrderCommRate_bounds`
- `DelayedAlignment.IsFirstOrderAlignmentSol`, `DelayedAlignment.isFirstOrderAlignmentSol_def`,
  `DelayedAlignment.isFirstOrderAlignmentSol_iff`,
  `DelayedAlignment.isFirstOrderAlignmentSol_iff_integral`,
  `DelayedAlignment.IsFirstOrderAlignmentSol.of_hasDerivAt`
- `DelayedAlignment.ConvergesToConsensus`, `DelayedAlignment.convergesToConsensus_def`,
  `DelayedAlignment.convergesToConsensus_iff`
- `DelayedAlignment.exists_le_inv_influenceSupNorm_isPersistentlyExcited`
- `DelayedAlignment.firstOrder_epochScalarMin_le_inner`,
  `DelayedAlignment.firstOrder_inner_le_epochScalarMax`,
  `DelayedAlignment.firstOrder_inner_mem_Icc_epochScalar`,
  `DelayedAlignment.firstOrder_norm_sub_le_epochGenDiam`,
  `DelayedAlignment.firstOrder_epochGenDiam_succ_le`,
  `DelayedAlignment.firstOrder_solDiam_le_epochGenDiam`,
  `DelayedAlignment.firstOrder_norm_le_initNormBound`
- `DelayedAlignment.minInfluenceOnBall`, `DelayedAlignment.minInfluenceOnBall_def`,
  `DelayedAlignment.minInfluenceOnBall_pos`, `DelayedAlignment.minInfluenceOnBall_le_apply`,
  `DelayedAlignment.minInfluenceOnBall_le_influenceSupNorm`,
  `DelayedAlignment.firstOrder_minInfluenceOnBall_le_ψ`
- `DelayedAlignment.firstOrderContractionFactor`,
  `DelayedAlignment.firstOrderContractionFactor_def`,
  `DelayedAlignment.firstOrderContractionFactor_eq`,
  `DelayedAlignment.firstOrderContractionFactor_mem_Ioo_of_alpha_tilde_le_inv`,
  `DelayedAlignment.firstOrderContractionFactor_mem_Ioo`,
  `DelayedAlignment.firstOrder_inner_mem_Icc_epochInterval`,
  `DelayedAlignment.firstOrder_epochScalarMax_sub_epochScalarMin_succ_le`,
  `DelayedAlignment.firstOrder_epochGenDiam_succ_le_one_sub_mul`,
  `DelayedAlignment.firstOrder_epochGenDiam_le_prod_one_sub_mul`,
  `DelayedAlignment.firstOrder_solDiam_le_exp_sum_log_mul`
- `DelayedAlignment.convergesToConsensus_of_isRootedAt`
- `DelayedAlignment.firstOrderConstContraction`,
  `DelayedAlignment.firstOrderConstContraction_def`,
  `DelayedAlignment.firstOrderContractionFactor_zero_beta`,
  `DelayedAlignment.firstOrderConstContraction_mem_Ioo`,
  `DelayedAlignment.firstOrder_solDiam_le_exp_decay_of_beta_zero`
- `DelayedAlignment.exists_outStarFinThree_decaying_firstOrderConsensus`

## Source correspondence

Coverage of `GeneralizedPEC_27_August_26.tex` (`arXiv:2608.27263v1`,
Section 3 `\label{timedelay}`, lines 233–539):
- System equations, communication rates, influence supremum, and consensus (`\label{onoff}`,
  lines 235–295): `DelayedAlignment.influenceSupNorm`,
  `DelayedAlignment.firstOrderCommRate`, `DelayedAlignment.IsFirstOrderAlignmentSol`,
  `DelayedAlignment.isFirstOrderAlignmentSol_iff_integral`,
  `DelayedAlignment.IsFirstOrderAlignmentSol.of_hasDerivAt`,
  `DelayedAlignment.ConvergesToConsensus`.
- Main consensus theorem (`\label{consres}`, lines 298–300):
  `DelayedAlignment.convergesToConsensus_of_isRootedAt`.
- Rescaling of the persistent excitation constant (Remark 3.2, lines 301–303):
  `DelayedAlignment.exists_le_inv_influenceSupNorm_isPersistentlyExcited`.
- Epoch directional extrema and generalized diameters (`\label{quantonoff}`, lines 307–328):
  reused from `Papers/arxiv_2608_27263/PathContraction.lean` (`DelayedAlignment.epochInterval`,
  `DelayedAlignment.epochScalarMin`, `DelayedAlignment.epochScalarMax`,
  `DelayedAlignment.epochGenDiam`).
- Preliminary directional, diameter, and trajectory-norm/influence bounds (`\label{L1}`,
  lines 331–366): `DelayedAlignment.firstOrder_epochScalarMin_le_inner`,
  `DelayedAlignment.firstOrder_inner_le_epochScalarMax`,
  `DelayedAlignment.firstOrder_inner_mem_Icc_epochScalar`,
  `DelayedAlignment.firstOrder_norm_sub_le_epochGenDiam`,
  `DelayedAlignment.firstOrder_epochGenDiam_succ_le`,
  `DelayedAlignment.firstOrder_solDiam_le_epochGenDiam`,
  `DelayedAlignment.firstOrder_norm_le_initNormBound`,
  `DelayedAlignment.minInfluenceOnBall`, `DelayedAlignment.minInfluenceOnBall_pos`,
  `DelayedAlignment.firstOrder_minInfluenceOnBall_le_ψ`.
- Rooted-path directional contraction and contraction constant bounds (`\label{lemma3onoff}`,
  Remark 3.7, lines 370–530):
  `DelayedAlignment.firstOrderContractionFactor`,
  `DelayedAlignment.firstOrderContractionFactor_eq`,
  `DelayedAlignment.firstOrderContractionFactor_mem_Ioo_of_alpha_tilde_le_inv`,
  `DelayedAlignment.firstOrderContractionFactor_mem_Ioo`,
  `DelayedAlignment.firstOrder_inner_mem_Icc_epochInterval`,
  `DelayedAlignment.firstOrder_epochScalarMax_sub_epochScalarMin_succ_le`,
  `DelayedAlignment.firstOrder_epochGenDiam_succ_le_one_sub_mul`,
  `DelayedAlignment.firstOrder_epochGenDiam_le_prod_one_sub_mul`,
  `DelayedAlignment.firstOrder_solDiam_le_exp_sum_log_mul`.
- Exponential consensus in the uniform excitation case `β = 0` (`\label{casobeta0}`, lines 531–539):
  `DelayedAlignment.firstOrderConstContraction`,
  `DelayedAlignment.firstOrderContractionFactor_zero_beta`,
  `DelayedAlignment.firstOrderConstContraction_mem_Ioo`,
  `DelayedAlignment.firstOrder_solDiam_le_exp_decay_of_beta_zero`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2608_27263

namespace DelayedAlignment
open _root_.Digraph

/-! ### 1. Influence supremum, communication rates, solutions, and consensus -/

section InfluenceSupNorm

/-- Uniform supremum norm `K = sup_{(x, y) ∈ ℝ^d × ℝ^d} |ψ x y|` of a two-point influence
function `ψ`. -/
noncomputable def influenceSupNorm {d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  sSup (Set.range fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ |ψ p.1 p.2|)

/-- Definitional unfolding of `DelayedAlignment.influenceSupNorm`. -/
lemma influenceSupNorm_def {d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    influenceSupNorm ψ =
      sSup (Set.range fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        |ψ p.1 p.2|) := by rfl

/-- If `ψ` is uniformly bounded (`∃ M, ∀ x y, |ψ x y| ≤ M`), then `|ψ x y| ≤ influenceSupNorm ψ`
for every pair of positions `x, y`. -/
theorem abs_le_influenceSupNorm {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_bdd : ∃ M, ∀ x y, |ψ x y| ≤ M) (x y : EuclideanSpace ℝ (Fin d)) :
    |ψ x y| ≤ influenceSupNorm ψ := by
  obtain ⟨M, hM⟩ := hψ_bdd
  rw [influenceSupNorm_def]
  exact le_csSup ⟨M, by rintro _ ⟨p, rfl⟩; exact hM p.1 p.2⟩ ⟨(x, y), rfl⟩

/-- If `ψ` is uniformly bounded (`∃ M, ∀ x y, |ψ x y| ≤ M`), then `ψ x y ≤ influenceSupNorm ψ`
for every pair of positions `x, y`. -/
theorem le_influenceSupNorm {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_bdd : ∃ M, ∀ x y, |ψ x y| ≤ M) (x y : EuclideanSpace ℝ (Fin d)) :
    ψ x y ≤ influenceSupNorm ψ :=
  (le_abs_self (ψ x y)).trans (abs_le_influenceSupNorm hψ_bdd x y)

/-- The uniform supremum norm `influenceSupNorm ψ` is nonnegative. -/
theorem influenceSupNorm_nonneg {d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ influenceSupNorm ψ := by
  rw [influenceSupNorm_def]
  exact Real.sSup_nonneg fun _ ⟨p, hp⟩ ↦ hp ▸ abs_nonneg _

/-- If `ψ` is everywhere strictly positive and uniformly bounded, then
`0 < influenceSupNorm ψ`. -/
theorem influenceSupNorm_pos {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ x y, 0 < ψ x y) (hψ_bdd : ∃ M, ∀ x y, |ψ x y| ≤ M) :
    0 < influenceSupNorm ψ :=
  (hψ_pos 0 0).trans_le (le_influenceSupNorm hψ_bdd 0 0)

end InfluenceSupNorm

section FirstOrderModel

private lemma card_sub_one_pos_aux {V : Type*} [Fintype V] [Nontrivial V] :
    (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
  have hcard : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have hcard_r : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
  linarith

/-- Pairwise communication rate
`b_{ij}(t) = (1 / (|V| - 1)) * α i j t * ψ (x i t) (x j (t - τ_d i j t))`
for the first-order Hegselmann–Krause alignment system. -/
noncomputable def firstOrderCommRate {V : Type*} [Fintype V] {d : ℕ}
    (α : V → V → ℝ → ℝ) (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (τ_d : V → V → ℝ → ℝ) (x : V → ℝ → EuclideanSpace ℝ (Fin d)) (i j : V) (t : ℝ) : ℝ :=
  1 / ((Fintype.card V : ℝ) - 1) * α i j t * ψ (x i t) (x j (t - τ_d i j t))

/-- Definitional unfolding of `DelayedAlignment.firstOrderCommRate`. -/
lemma firstOrderCommRate_def {V : Type*} [Fintype V] {d : ℕ}
    (α : V → V → ℝ → ℝ) (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (τ_d : V → V → ℝ → ℝ) (x : V → ℝ → EuclideanSpace ℝ (Fin d)) (i j : V) (t : ℝ) :
    firstOrderCommRate α ψ τ_d x i j t =
      1 / ((Fintype.card V : ℝ) - 1) * α i j t * ψ (x i t) (x j (t - τ_d i j t)) := by rfl

/-- Under bounded measurable weights, bounded continuous delays, a continuous influence function
`ψ`, and continuous trajectories on `[-τ, +∞)`, each communication rate
`firstOrderCommRate α ψ τ_d x i j` is integrable on `Set.Icc 0 T₁` for every `T₁ : ℝ`. -/
theorem integrableOn_firstOrderCommRate {V : Type*} [Fintype V] {d : ℕ}
    {α : V → V → ℝ → ℝ} (hα_bdd : IsBoundedWeightFamily α)
    {τ : ℝ} {τ_d : V → V → ℝ → ℝ} (hτ : IsBoundedDelayFamily τ τ_d)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_cont : Continuous (Function.uncurry ψ))
    {x : V → ℝ → EuclideanSpace ℝ (Fin d)} (hx_cont : ∀ i, ContinuousOn (x i) (Set.Ici (-τ)))
    (i j : V) (T₁ : ℝ) :
    MeasureTheory.IntegrableOn (firstOrderCommRate α ψ τ_d x i j) (Set.Icc 0 T₁) := by
  have hα_int : IntegrableOn (α i j) (Set.Icc 0 T₁) := hα_bdd.integrableOn_Icc i j le_rfl
  have hxi_c : ContinuousOn (x i) (Set.Icc 0 T₁) :=
    (hx_cont i).mono fun t ht ↦ by rw [Set.mem_Ici]; linarith [ht.1, hτ.delay_nonneg]
  have hdel_c : ContinuousOn (fun t ↦ t - τ_d i j t) (Set.Icc 0 T₁) :=
    continuousOn_id.sub ((hτ.continuousOn i j).mono fun t ht ↦ ht.1)
  have hxj_c : ContinuousOn (fun t ↦ x j (t - τ_d i j t)) (Set.Icc 0 T₁) :=
    (hx_cont j).comp hdel_c fun t ht ↦ hτ.sub_ge_neg_delay i j ht.1
  have hψ_c : ContinuousOn (fun t ↦ ψ (x i t) (x j (t - τ_d i j t))) (Set.Icc 0 T₁) :=
    hψ_cont.comp_continuousOn (hxi_c.prodMk hxj_c)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ_c
  let C : ℝ := |1 / ((Fintype.card V : ℝ) - 1)| * max M 0
  have hmeas : AEStronglyMeasurable (firstOrderCommRate α ψ τ_d x i j)
      (volume.restrict (Set.Icc 0 T₁)) := by
    have hfun : firstOrderCommRate α ψ τ_d x i j =
        fun t ↦ (1 / ((Fintype.card V : ℝ) - 1) * α i j t) *
          ψ (x i t) (x j (t - τ_d i j t)) := rfl
    rw [hfun]
    exact (hα_int.aestronglyMeasurable.const_mul _).mul
      (hψ_c.aestronglyMeasurable measurableSet_Icc)
  refine (hα_int.norm.mul_const C).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [firstOrderCommRate_def, Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
  have hψ_le : |ψ (x i t) (x j (t - τ_d i j t))| ≤ max M 0 := by
    simpa only [Real.norm_eq_abs] using (hM t ht).trans (le_max_left M 0)
  calc
    |1 / ((Fintype.card V : ℝ) - 1)| * |α i j t| * |ψ (x i t) (x j (t - τ_d i j t))|
      ≤ |1 / ((Fintype.card V : ℝ) - 1)| * |α i j t| * max M 0 :=
        mul_le_mul_of_nonneg_left hψ_le (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = |α i j t| * C := by dsimp [C]; ring

/-- On a nontrivial finite agent set with bounded `[0, 1]`-valued weights `α` and a nonnegative
uniformly bounded influence function `ψ`, the communication rate `firstOrderCommRate` satisfies
`0 ≤ firstOrderCommRate α ψ τ_d x i j t ≤ influenceSupNorm ψ / (|V| - 1)` almost everywhere on
`(0, +∞)`. -/
theorem ae_firstOrderCommRate_bounds {V : Type*} [Fintype V] [Nontrivial V] {d : ℕ}
    {α : V → V → ℝ → ℝ} (hα_bdd : IsBoundedWeightFamily α)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_nonneg : ∀ y z, 0 ≤ ψ y z) (hψ_bdd : ∃ M, ∀ y z, |ψ y z| ≤ M)
    (τ_d : V → V → ℝ → ℝ) (x : V → ℝ → EuclideanSpace ℝ (Fin d)) (i j : V) :
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi 0),
      0 ≤ firstOrderCommRate α ψ τ_d x i j t ∧
        firstOrderCommRate α ψ τ_d x i j t ≤
          influenceSupNorm ψ / ((Fintype.card V : ℝ) - 1) := by
  have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := card_sub_one_pos_aux
  have hα_ae : ∀ᵐ t ∂volume.restrict (Set.Ioi 0), α i j t ∈ Set.Icc (0 : ℝ) 1 :=
    ae_restrict_of_ae_restrict_of_subset Set.Ioi_subset_Ici_self (hα_bdd.ae_mem_Icc_Ici i j)
  filter_upwards [hα_ae] with t ht
  rw [firstOrderCommRate_def]
  have hψ_nn : 0 ≤ ψ (x i t) (x j (t - τ_d i j t)) := hψ_nonneg _ _
  have hψ_le : ψ (x i t) (x j (t - τ_d i j t)) ≤ influenceSupNorm ψ :=
    le_influenceSupNorm hψ_bdd _ _
  refine ⟨mul_nonneg (mul_nonneg (one_div_nonneg.mpr hN_pos.le) ht.1) hψ_nn, ?_⟩
  have hprod : α i j t * ψ (x i t) (x j (t - τ_d i j t)) ≤ 1 * influenceSupNorm ψ :=
    mul_le_mul ht.2 hψ_le hψ_nn zero_le_one
  calc
    1 / ((Fintype.card V : ℝ) - 1) * α i j t * ψ (x i t) (x j (t - τ_d i j t))
      = 1 / ((Fintype.card V : ℝ) - 1) * (α i j t * ψ (x i t) (x j (t - τ_d i j t))) := by ring
    _ ≤ 1 / ((Fintype.card V : ℝ) - 1) * (1 * influenceSupNorm ψ) :=
        mul_le_mul_of_nonneg_left hprod (one_div_nonneg.mpr hN_pos.le)
    _ = influenceSupNorm ψ / ((Fintype.card V : ℝ) - 1) := by ring

private lemma ae_nonneg_adjIndicator_mul_firstOrderCommRate
    {V : Type*} [Fintype V] [Nontrivial V] {d : ℕ}
    (G : Digraph V) {α : V → V → ℝ → ℝ} (hα_bdd : IsBoundedWeightFamily α)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z)
    (τ_d : V → V → ℝ → ℝ) (x : V → ℝ → EuclideanSpace ℝ (Fin d)) (i j : V) :
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi 0),
      0 ≤ Digraph.adjIndicator G i j * firstOrderCommRate α ψ τ_d x i j t := by
  have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := card_sub_one_pos_aux
  have hα_ae : ∀ᵐ t ∂volume.restrict (Set.Ioi 0), α i j t ∈ Set.Icc (0 : ℝ) 1 :=
    ae_restrict_of_ae_restrict_of_subset Set.Ioi_subset_Ici_self (hα_bdd.ae_mem_Icc_Ici i j)
  filter_upwards [hα_ae] with t ht
  rw [firstOrderCommRate_def]
  exact mul_nonneg (Digraph.adjIndicator_nonneg G i j)
    (mul_nonneg (mul_nonneg (one_div_nonneg.mpr hN_pos.le) ht.1) (hψ_pos _ _).le)

/-- A trajectory family `x : V → ℝ → EuclideanSpace ℝ (Fin d)` is a Carathéodory solution to the
first-order Hegselmann–Krause delayed alignment system on digraph `G` with weights `α`, influence
function `ψ`, maximal delay `τ`, pairwise delays `τ_d`, and initial history `x₀` if it solves the
linear delayed alignment system with weights
`Digraph.adjIndicator G i j * firstOrderCommRate α ψ τ_d x i j t`. -/
def IsFirstOrderAlignmentSol {V : Type*} [Fintype V] {d : ℕ}
    (G : Digraph V) (α : V → V → ℝ → ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (τ : ℝ) (τ_d : V → V → ℝ → ℝ) (x₀ x : V → ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsLinearDelayedAlignmentSol
    (fun i j t ↦ Digraph.adjIndicator G i j * firstOrderCommRate α ψ τ_d x i j t) τ τ_d x₀ x

/-- Definitional unfolding of `DelayedAlignment.IsFirstOrderAlignmentSol`. -/
lemma isFirstOrderAlignmentSol_def {V : Type*} [Fintype V] {d : ℕ}
    (G : Digraph V) (α : V → V → ℝ → ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (τ : ℝ) (τ_d : V → V → ℝ → ℝ) (x₀ x : V → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsFirstOrderAlignmentSol G α ψ τ τ_d x₀ x =
      IsLinearDelayedAlignmentSol
        (fun i j t ↦
          Digraph.adjIndicator G i j * firstOrderCommRate α ψ τ_d x i j t) τ τ_d x₀ x := by rfl

@[simp, grind =]
theorem isFirstOrderAlignmentSol_iff {V : Type*} [Fintype V] {d : ℕ}
    (G : Digraph V) (α : V → V → ℝ → ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (τ : ℝ) (τ_d : V → V → ℝ → ℝ) (x₀ x : V → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsFirstOrderAlignmentSol G α ψ τ τ_d x₀ x ↔
      (∀ i, ContinuousOn (x i) (Set.Ici (-τ))) ∧
        (∀ i, Set.EqOn (x i) (x₀ i) (Set.Icc (-τ) 0)) ∧
        (∀ i, ∀ T ≥ 0, AbsolutelyContinuousOnInterval (x i) 0 T) ∧
        ∀ i, ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi 0),
          HasDerivAt (x i)
            (linearDelayedRHS
              (fun i' j' s ↦ Digraph.adjIndicator G i' j' * firstOrderCommRate α ψ τ_d x i' j' s)
              τ_d x i t) t := by
  rw [isFirstOrderAlignmentSol_def, isLinearDelayedAlignmentSol_iff]

/-- Views a first-order alignment solution as a Carathéodory linear delayed alignment solution. -/
theorem IsFirstOrderAlignmentSol.isLinearDelayedAlignmentSol {V : Type*} [Fintype V] {d : ℕ}
    {G : Digraph V} {α : V → V → ℝ → ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {τ : ℝ} {τ_d : V → V → ℝ → ℝ} {x₀ x : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : IsFirstOrderAlignmentSol G α ψ τ τ_d x₀ x) :
    IsLinearDelayedAlignmentSol
      (fun i j t ↦ Digraph.adjIndicator G i j * firstOrderCommRate α ψ τ_d x i j t) τ τ_d x₀ x :=
  hx

/-- Each trajectory `x i` of a first-order alignment solution is continuous on `[-τ, +∞)`. -/
theorem IsFirstOrderAlignmentSol.continuousOn {V : Type*} [Fintype V] {d : ℕ}
    {G : Digraph V} {α : V → V → ℝ → ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {τ : ℝ} {τ_d : V → V → ℝ → ℝ} {x₀ x : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : IsFirstOrderAlignmentSol G α ψ τ τ_d x₀ x) (i : V) :
    ContinuousOn (x i) (Set.Ici (-τ)) :=
  hx.isLinearDelayedAlignmentSol.continuousOn i

/-- Each trajectory `x i` of a first-order alignment solution agrees with `x₀ i` on `[-τ, 0]`. -/
theorem IsFirstOrderAlignmentSol.eqOn_init {V : Type*} [Fintype V] {d : ℕ}
    {G : Digraph V} {α : V → V → ℝ → ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {τ : ℝ} {τ_d : V → V → ℝ → ℝ} {x₀ x : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : IsFirstOrderAlignmentSol G α ψ τ τ_d x₀ x) (i : V) :
    Set.EqOn (x i) (x₀ i) (Set.Icc (-τ) 0) :=
  hx.isLinearDelayedAlignmentSol.eqOn_init i

private lemma integrableOn_adjIndicator_firstOrderCommRate
    {V : Type*} [Fintype V] {d : ℕ}
    (G : Digraph V) {α : V → V → ℝ → ℝ} (hα_bdd : IsBoundedWeightFamily α)
    {τ : ℝ} {τ_d : V → V → ℝ → ℝ} (hτ : IsBoundedDelayFamily τ τ_d)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_cont : Continuous (Function.uncurry ψ))
    {x : V → ℝ → EuclideanSpace ℝ (Fin d)} (hx_cont : ∀ i, ContinuousOn (x i) (Set.Ici (-τ)))
    (i j : V) (T₁ : ℝ) :
    MeasureTheory.IntegrableOn
      (fun s ↦ Digraph.adjIndicator G i j * firstOrderCommRate α ψ τ_d x i j s) (Set.Icc 0 T₁) :=
  (integrableOn_firstOrderCommRate hα_bdd hτ hψ_cont hx_cont i j T₁).const_mul _

/-- Volterra integral characterization of `DelayedAlignment.IsFirstOrderAlignmentSol` under
bounded measurable weights, a continuous influence function, bounded continuous delays, and
continuous trajectories on `[-τ, +∞)`. -/
theorem isFirstOrderAlignmentSol_iff_integral {V : Type*} [Fintype V] {d : ℕ}
    {G : Digraph V} {α : V → V → ℝ → ℝ} (hα_bdd : IsBoundedWeightFamily α)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_cont : Continuous (Function.uncurry ψ))
    {τ : ℝ} {τ_d : V → V → ℝ → ℝ} (hτ : IsBoundedDelayFamily τ τ_d)
    {x₀ x : V → ℝ → EuclideanSpace ℝ (Fin d)} (hx_cont : ∀ i, ContinuousOn (x i) (Set.Ici (-τ))) :
    IsFirstOrderAlignmentSol G α ψ τ τ_d x₀ x ↔
      (∀ i, Set.EqOn (x i) (x₀ i) (Set.Icc (-τ) 0)) ∧
        ∀ i, ∀ t ≥ 0,
          x i t = x i 0 +
            ∫ s in 0..t,
              linearDelayedRHS
                (fun i' j' u ↦ Digraph.adjIndicator G i' j' * firstOrderCommRate α ψ τ_d x i' j' u)
                τ_d x i s := by
  rw [isFirstOrderAlignmentSol_def]
  exact isLinearDelayedAlignmentSol_iff_integral hτ.delay_nonneg hτ.continuousOn
    (fun i j _ ht ↦ hτ.mem_Icc i j ht) hx_cont
    (fun i j T₁ _ ↦ integrableOn_adjIndicator_firstOrderCommRate G hα_bdd hτ hψ_cont hx_cont i j T₁)

/-- Every classical everywhere-differentiable solution on `(0, +∞)` that is continuous on
`[-τ, +∞)` and agrees with `x₀` on `[-τ, 0]` satisfies
`DelayedAlignment.IsFirstOrderAlignmentSol`. -/
theorem IsFirstOrderAlignmentSol.of_hasDerivAt {V : Type*} [Fintype V] {d : ℕ}
    {G : Digraph V} {α : V → V → ℝ → ℝ} (hα_bdd : IsBoundedWeightFamily α)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_cont : Continuous (Function.uncurry ψ))
    {τ : ℝ} {τ_d : V → V → ℝ → ℝ} (hτ : IsBoundedDelayFamily τ τ_d)
    {x₀ x : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx_cont : ∀ i, ContinuousOn (x i) (Set.Ici (-τ)))
    (hx_init : ∀ i, Set.EqOn (x i) (x₀ i) (Set.Icc (-τ) 0))
    (hderiv : ∀ i, ∀ t > 0,
      HasDerivAt (x i)
        (linearDelayedRHS
          (fun i' j' s ↦ Digraph.adjIndicator G i' j' * firstOrderCommRate α ψ τ_d x i' j' s)
          τ_d x i t) t) :
    IsFirstOrderAlignmentSol G α ψ τ τ_d x₀ x := by
  rw [isFirstOrderAlignmentSol_def]
  exact IsLinearDelayedAlignmentSol.of_hasDerivAt hτ.delay_nonneg hτ.continuousOn
    (fun i j _ ht ↦ hτ.mem_Icc i j ht) hx_cont hx_init
    (fun i j T₁ _ ↦ integrableOn_adjIndicator_firstOrderCommRate G hα_bdd hτ hψ_cont hx_cont i j T₁)
    hderiv

/-- An agent configuration trajectory `x : V → ℝ → EuclideanSpace ℝ (Fin d)` converges to
consensus if its instantaneous Euclidean diameter `solDiam x t` tends to `0` as `t → +∞`. -/
def ConvergesToConsensus {V : Type*} [Fintype V] [Nonempty V] {d : ℕ}
    (x : V → ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  Filter.Tendsto (solDiam x) Filter.atTop (nhds 0)

/-- Definitional unfolding of `DelayedAlignment.ConvergesToConsensus`. -/
lemma convergesToConsensus_def {V : Type*} [Fintype V] [Nonempty V] {d : ℕ}
    (x : V → ℝ → EuclideanSpace ℝ (Fin d)) :
    ConvergesToConsensus x = Filter.Tendsto (solDiam x) Filter.atTop (nhds 0) := by rfl

@[simp, grind =]
theorem convergesToConsensus_iff {V : Type*} [Fintype V] [Nonempty V] {d : ℕ}
    (x : V → ℝ → EuclideanSpace ℝ (Fin d)) :
    ConvergesToConsensus x ↔ Filter.Tendsto (solDiam x) Filter.atTop (nhds 0) :=
  Iff.rfl

end FirstOrderModel

/-! ### 2. Excitation rescaling below `1 / K` -/

section ExcitationRescaling

/-- Whenever `IsPersistentlyExcited G α β T α_tilde` holds and `0 < influenceSupNorm ψ`, the
excitation bound `α_tilde` can be replaced by `min α_tilde (1 / influenceSupNorm ψ) > 0`, which is
at most `1 / influenceSupNorm ψ` and preserves `IsPersistentlyExcited`. -/
theorem exists_le_inv_influenceSupNorm_isPersistentlyExcited
    {V : Type*} {d : ℕ} {G : Digraph V} {α : V → V → ℝ → ℝ}
    {β T α_tilde : ℝ} (hPE : IsPersistentlyExcited G α β T α_tilde)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : 0 < influenceSupNorm ψ) :
    ∃ α_tilde' : ℝ,
      0 < α_tilde' ∧
        α_tilde' ≤ 1 / influenceSupNorm ψ ∧
        IsPersistentlyExcited G α β T α_tilde' :=
  ⟨min α_tilde (1 / influenceSupNorm ψ),
    lt_min hPE.alpha_tilde_pos (one_div_pos.mpr hK),
    min_le_right _ _,
    hPE.mono_alpha_tilde (lt_min hPE.alpha_tilde_pos (one_div_pos.mpr hK)) (min_le_left _ _)⟩

end ExcitationRescaling

/-! ### 3. Preliminary directional, diameter, trajectory-norm, and influence estimates -/

section PreliminaryEstimates

/-- Lower directional projection invariance along epochs for first-order alignment solutions: for
all `t ≥ epochLeft G r T τ n`, `epochScalarMin G r T τ n x v ≤ ⟨x i t, v⟩`. -/
theorem firstOrder_epochScalarMin_le_inner {V : Type*} [Fintype V] [Nontrivial V] {d : ℕ}
    {G : Digraph V} (r : V) {T : ℝ} (hT : 0 ≤ T)
    {τ : ℝ} {τ_d : V → V → ℝ → ℝ} (hτ : IsBoundedDelayFamily τ τ_d)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_cont : Continuous (Function.uncurry ψ))
    {α : V → V → ℝ → ℝ} (hα_bdd : IsBoundedWeightFamily α)
    {x₀ x : V → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsFirstOrderAlignmentSol G α ψ τ τ_d x₀ x)
    (n : ℕ) {t : ℝ} (ht : epochLeft G r T τ n ≤ t) (i : V) (v : EuclideanSpace ℝ (Fin d)) :
    epochScalarMin G r T τ n x v ≤ inner ℝ (x i t) v :=
  epochScalarMin_le_inner_of_ge hx.isLinearDelayedAlignmentSol hτ.delay_pos
    (fun i' j' _ hs ↦ hτ.mem_Icc i' j' hs)
    (fun i' j' T₁ _ ↦
      integrableOn_adjIndicator_firstOrderCommRate G hα_bdd hτ hψ_cont hx.continuousOn i' j' T₁)
    (ae_nonneg_adjIndicator_mul_firstOrderCommRate G hα_bdd hψ_pos τ_d x) G r hT n ht i v

/-- Upper directional projection invariance along epochs for first-order alignment solutions: for
all `t ≥ epochLeft G r T τ n`, `⟨x i t, v⟩ ≤ epochScalarMax G r T τ n x v`. -/
theorem firstOrder_inner_le_epochScalarMax {V : Type*} [Fintype V] [Nontrivial V] {d : ℕ}
    {G : Digraph V} (r : V) {T : ℝ} (hT : 0 ≤ T)
    {τ : ℝ} {τ_d : V → V → ℝ → ℝ} (hτ : IsBoundedDelayFamily τ τ_d)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_cont : Continuous (Function.uncurry ψ))
    {α : V → V → ℝ → ℝ} (hα_bdd : IsBoundedWeightFamily α)
    {x₀ x : V → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsFirstOrderAlignmentSol G α ψ τ τ_d x₀ x)
    (n : ℕ) {t : ℝ} (ht : epochLeft G r T τ n ≤ t) (i : V) (v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (x i t) v ≤ epochScalarMax G r T τ n x v :=
  inner_le_epochScalarMax_of_ge hx.isLinearDelayedAlignmentSol hτ.delay_pos
    (fun i' j' _ hs ↦ hτ.mem_Icc i' j' hs)
    (fun i' j' T₁ _ ↦
      integrableOn_adjIndicator_firstOrderCommRate G hα_bdd hτ hψ_cont hx.continuousOn i' j' T₁)
    (ae_nonneg_adjIndicator_mul_firstOrderCommRate G hα_bdd hψ_pos τ_d x) G r hT n ht i v

/-- Combined two-sided directional projection invariance on `[epochLeft G r T τ n, +∞)` for
first-order alignment solutions. -/
theorem firstOrder_inner_mem_Icc_epochScalar {V : Type*} [Fintype V] [Nontrivial V] {d : ℕ}
    {G : Digraph V} (r : V) {T : ℝ} (hT : 0 ≤ T)
    {τ : ℝ} {τ_d : V → V → ℝ → ℝ} (hτ : IsBoundedDelayFamily τ τ_d)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_cont : Continuous (Function.uncurry ψ))
    {α : V → V → ℝ → ℝ} (hα_bdd : IsBoundedWeightFamily α)
    {x₀ x : V → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsFirstOrderAlignmentSol G α ψ τ τ_d x₀ x)
    (n : ℕ) {t : ℝ} (ht : epochLeft G r T τ n ≤ t) (i : V) (v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (x i t) v ∈
      Set.Icc (epochScalarMin G r T τ n x v) (epochScalarMax G r T τ n x v) :=
  ⟨firstOrder_epochScalarMin_le_inner r hT hτ hψ_pos hψ_cont hα_bdd hx n ht i v,
    firstOrder_inner_le_epochScalarMax r hT hτ hψ_pos hψ_cont hα_bdd hx n ht i v⟩

/-- Two-time pairwise Euclidean distance bound by the `n`-th generalized epoch diameter: for all
`s, t ≥ epochLeft G r T τ n` and `i, j : V`, `‖x i s - x j t‖ ≤ epochGenDiam G r T τ n x`. -/
theorem firstOrder_norm_sub_le_epochGenDiam {V : Type*} [Fintype V] [Nontrivial V] {d : ℕ}
    {G : Digraph V} (r : V) {T : ℝ} (hT : 0 ≤ T)
    {τ : ℝ} {τ_d : V → V → ℝ → ℝ} (hτ : IsBoundedDelayFamily τ τ_d)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_cont : Continuous (Function.uncurry ψ))
    {α : V → V → ℝ → ℝ} (hα_bdd : IsBoundedWeightFamily α)
    {x₀ x : V → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsFirstOrderAlignmentSol G α ψ τ τ_d x₀ x)
    (n : ℕ) {s t : ℝ} (hs : epochLeft G r T τ n ≤ s) (ht : epochLeft G r T τ n ≤ t) (i j : V) :
    ‖x i s - x j t‖ ≤ epochGenDiam G r T τ n x :=
  norm_sub_le_epochGenDiam_of_ge hx.isLinearDelayedAlignmentSol hτ.delay_pos
    (fun i' j' _ hξ ↦ hτ.mem_Icc i' j' hξ)
    (fun i' j' T₁ _ ↦
      integrableOn_adjIndicator_firstOrderCommRate G hα_bdd hτ hψ_cont hx.continuousOn i' j' T₁)
    (ae_nonneg_adjIndicator_mul_firstOrderCommRate G hα_bdd hψ_pos τ_d x) G r hT n hs ht i j

/-- Generalized epoch diameters of a first-order alignment solution are nonincreasing:
`epochGenDiam G r T τ (n + 1) x ≤ epochGenDiam G r T τ n x`. -/
theorem firstOrder_epochGenDiam_succ_le {V : Type*} [Fintype V] [Nontrivial V] {d : ℕ}
    {G : Digraph V} (r : V) {T : ℝ} (hT : 0 ≤ T)
    {τ : ℝ} {τ_d : V → V → ℝ → ℝ} (hτ : IsBoundedDelayFamily τ τ_d)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_cont : Continuous (Function.uncurry ψ))
    {α : V → V → ℝ → ℝ} (hα_bdd : IsBoundedWeightFamily α)
    {x₀ x : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : IsFirstOrderAlignmentSol G α ψ τ τ_d x₀ x) (n : ℕ) :
    epochGenDiam G r T τ (n + 1) x ≤ epochGenDiam G r T τ n x :=
  epochGenDiam_succ_le hx.isLinearDelayedAlignmentSol hτ.delay_pos
    (fun i' j' _ hξ ↦ hτ.mem_Icc i' j' hξ)
    (fun i' j' T₁ _ ↦
      integrableOn_adjIndicator_firstOrderCommRate G hα_bdd hτ hψ_cont hx.continuousOn i' j' T₁)
    (ae_nonneg_adjIndicator_mul_firstOrderCommRate G hα_bdd hψ_pos τ_d x) G r hT n

/-- Instantaneous solution diameter bound by the `n`-th generalized epoch diameter: for all
`t ≥ epochLeft G r T τ n`, `solDiam x t ≤ epochGenDiam G r T τ n x`. -/
theorem firstOrder_solDiam_le_epochGenDiam {V : Type*} [Fintype V] [Nontrivial V] {d : ℕ}
    {G : Digraph V} (r : V) {T : ℝ} (hT : 0 ≤ T)
    {τ : ℝ} {τ_d : V → V → ℝ → ℝ} (hτ : IsBoundedDelayFamily τ τ_d)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_cont : Continuous (Function.uncurry ψ))
    {α : V → V → ℝ → ℝ} (hα_bdd : IsBoundedWeightFamily α)
    {x₀ x : V → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsFirstOrderAlignmentSol G α ψ τ τ_d x₀ x)
    (n : ℕ) {t : ℝ} (ht : epochLeft G r T τ n ≤ t) :
    solDiam x t ≤ epochGenDiam G r T τ n x :=
  solDiam_le_epochGenDiam_of_ge hx.isLinearDelayedAlignmentSol hτ.delay_pos
    (fun i' j' _ hξ ↦ hτ.mem_Icc i' j' hξ)
    (fun i' j' T₁ _ ↦
      integrableOn_adjIndicator_firstOrderCommRate G hα_bdd hτ hψ_cont hx.continuousOn i' j' T₁)
    (ae_nonneg_adjIndicator_mul_firstOrderCommRate G hα_bdd hψ_pos τ_d x) G r hT n ht

/-- Uniform trajectory norm bound for first-order alignment solutions: for every `t ≥ -τ` and
agent `i : V`, `‖x i t‖ ≤ initNormBound τ x` (which equals `initNormBound τ x₀` by
`DelayedAlignment.initNormBound_congr`). -/
theorem firstOrder_norm_le_initNormBound {V : Type*} [Fintype V] [Nontrivial V] {d : ℕ}
    {G : Digraph V} {τ : ℝ} {τ_d : V → V → ℝ → ℝ} (hτ : IsBoundedDelayFamily τ τ_d)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_cont : Continuous (Function.uncurry ψ))
    {α : V → V → ℝ → ℝ} (hα_bdd : IsBoundedWeightFamily α)
    {x₀ x : V → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsFirstOrderAlignmentSol G α ψ τ τ_d x₀ x)
    {t : ℝ} (ht : -τ ≤ t) (i : V) :
    ‖x i t‖ ≤ initNormBound τ x :=
  norm_le_initNormBound hx.isLinearDelayedAlignmentSol hτ.delay_pos
    (fun i' j' _ hξ ↦ hτ.mem_Icc i' j' hξ)
    (fun i' j' T₁ _ ↦
      integrableOn_adjIndicator_firstOrderCommRate G hα_bdd hτ hψ_cont hx.continuousOn i' j' T₁)
    (ae_nonneg_adjIndicator_mul_firstOrderCommRate G hα_bdd hψ_pos τ_d x) ht i

/-- Minimum value `ψ₀ = inf_{‖y‖ ≤ C₀, ‖z‖ ≤ C₀} ψ y z` of a two-point influence function `ψ` on
the product of closed Euclidean balls of radius `C₀` around `0`. -/
noncomputable def minInfluenceOnBall {d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (C₀ : ℝ) : ℝ :=
  sInf ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ ψ p.1 p.2) ''
    (Metric.closedBall 0 C₀ ×ˢ Metric.closedBall 0 C₀))

/-- Definitional unfolding of `DelayedAlignment.minInfluenceOnBall`. -/
lemma minInfluenceOnBall_def {d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (C₀ : ℝ) :
    minInfluenceOnBall ψ C₀ =
      sInf ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ ψ p.1 p.2) ''
        (Metric.closedBall 0 C₀ ×ˢ Metric.closedBall 0 C₀)) := by rfl

/-- When `0 ≤ C₀` and `ψ` is everywhere strictly positive and jointly continuous, the minimum
`minInfluenceOnBall ψ C₀` over `closedBall 0 C₀ ×ˢ closedBall 0 C₀` is strictly positive. -/
theorem minInfluenceOnBall_pos {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hψ_pos : ∀ y z, 0 < ψ y z)
    (hψ_cont : Continuous (Function.uncurry ψ)) :
    0 < minInfluenceOnBall ψ C₀ := by
  let B : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    Metric.closedBall 0 C₀ ×ˢ Metric.closedBall 0 C₀
  have hB_comp : IsCompact B := (isCompact_closedBall 0 C₀).prod (isCompact_closedBall 0 C₀)
  have hB_ne : B.Nonempty := ⟨(0, 0), Metric.mem_closedBall_self hC₀,
    Metric.mem_closedBall_self hC₀⟩
  obtain ⟨p₀, -, hmin⟩ := hB_comp.exists_isMinOn hB_ne hψ_cont.continuousOn
  rw [minInfluenceOnBall_def]
  exact (hψ_pos p₀.1 p₀.2).trans_le
    (le_csInf (hB_ne.image _) (forall_mem_image.mpr fun _ hq ↦ hmin hq))

/-- For any `y, z` with `‖y‖ ≤ C₀` and `‖z‖ ≤ C₀`, a jointly continuous influence function `ψ`
satisfies `minInfluenceOnBall ψ C₀ ≤ ψ y z`. -/
theorem minInfluenceOnBall_le_apply {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_cont : Continuous (Function.uncurry ψ))
    {C₀ : ℝ} {y z : EuclideanSpace ℝ (Fin d)} (hy : ‖y‖ ≤ C₀) (hz : ‖z‖ ≤ C₀) :
    minInfluenceOnBall ψ C₀ ≤ ψ y z := by
  let B : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    Metric.closedBall 0 C₀ ×ˢ Metric.closedBall 0 C₀
  have hB_comp : IsCompact B := (isCompact_closedBall 0 C₀).prod (isCompact_closedBall 0 C₀)
  have hmem : (y, z) ∈ B := ⟨by simpa using hy, by simpa using hz⟩
  rw [minInfluenceOnBall_def]
  exact csInf_le (hB_comp.image_of_continuousOn hψ_cont.continuousOn).bddBelow
    (Set.mem_image_of_mem _ hmem)

/-- For `0 ≤ C₀` and any jointly continuous uniformly bounded influence function `ψ`,
`minInfluenceOnBall ψ C₀ ≤ influenceSupNorm ψ`. -/
theorem minInfluenceOnBall_le_influenceSupNorm {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hψ_bdd : ∃ M, ∀ y z, |ψ y z| ≤ M)
    (hψ_cont : Continuous (Function.uncurry ψ)) :
    minInfluenceOnBall ψ C₀ ≤ influenceSupNorm ψ := by
  have h0 : ‖(0 : EuclideanSpace ℝ (Fin d))‖ ≤ C₀ := by simp [hC₀]
  exact (minInfluenceOnBall_le_apply hψ_cont h0 h0).trans (le_influenceSupNorm hψ_bdd 0 0)

private lemma initNormBound_nonneg_of_sol {V : Type*} [Fintype V] [Nonempty V] {d : ℕ}
    {G : Digraph V} {τ : ℝ} (hτ : 0 ≤ τ) {τ_d : V → V → ℝ → ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {α : V → V → ℝ → ℝ} {x₀ x : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : IsFirstOrderAlignmentSol G α ψ τ τ_d x₀ x) :
    0 ≤ initNormBound τ x :=
  initNormBound_nonneg hτ fun k ↦ (hx.continuousOn k).mono fun _ hs ↦ hs.1

/-- Lower bound on the delayed pairwise influence along any first-order alignment solution: for all
`t ≥ 0` and `i, j : V`, `0 < minInfluenceOnBall ψ (initNormBound τ x)` and
`minInfluenceOnBall ψ (initNormBound τ x) ≤ ψ (x i t) (x j (t - τ_d i j t))`. -/
theorem firstOrder_minInfluenceOnBall_le_ψ {V : Type*} [Fintype V] [Nontrivial V] {d : ℕ}
    {G : Digraph V} {τ : ℝ} {τ_d : V → V → ℝ → ℝ} (hτ : IsBoundedDelayFamily τ τ_d)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_cont : Continuous (Function.uncurry ψ))
    {α : V → V → ℝ → ℝ} (hα_bdd : IsBoundedWeightFamily α)
    {x₀ x : V → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsFirstOrderAlignmentSol G α ψ τ τ_d x₀ x)
    (i j : V) {t : ℝ} (ht : 0 ≤ t) :
    0 < minInfluenceOnBall ψ (initNormBound τ x) ∧
      minInfluenceOnBall ψ (initNormBound τ x) ≤ ψ (x i t) (x j (t - τ_d i j t)) := by
  have ht_ge : -τ ≤ t := by linarith [hτ.delay_nonneg]
  refine ⟨minInfluenceOnBall_pos (initNormBound_nonneg_of_sol hτ.delay_nonneg hx) hψ_pos hψ_cont,
    minInfluenceOnBall_le_apply hψ_cont
      (firstOrder_norm_le_initNormBound hτ hψ_pos hψ_cont hα_bdd hx ht_ge i)
      (firstOrder_norm_le_initNormBound hτ hψ_pos hψ_cont hα_bdd hx
        (hτ.sub_ge_neg_delay i j ht) j)⟩

end PreliminaryEstimates

/-! ### 4. First-order rooted-path contraction across epochs -/

section FirstOrderContraction

/-- Epoch contraction factor `Γ_n` for the first-order Hegselmann–Krause alignment system,
specializing `epochContractionFactor` to `K = influenceSupNorm ψ` and
`ψ_low = minInfluenceOnBall ψ (initNormBound τ x)`. -/
noncomputable def firstOrderContractionFactor {V : Type*} [Fintype V] [Nonempty V] {d : ℕ}
    (G : Digraph V) (r : V) (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (T τ β α_tilde : ℝ) (x : V → ℝ → EuclideanSpace ℝ (Fin d)) (n : ℕ) : ℝ :=
  epochContractionFactor G r (influenceSupNorm ψ) T τ β α_tilde
    (minInfluenceOnBall ψ (initNormBound τ x)) n

/-- Definitional unfolding of `DelayedAlignment.firstOrderContractionFactor`. -/
lemma firstOrderContractionFactor_def {V : Type*} [Fintype V] [Nonempty V] {d : ℕ}
    (G : Digraph V) (r : V) (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (T τ β α_tilde : ℝ) (x : V → ℝ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    firstOrderContractionFactor G r ψ T τ β α_tilde x n =
      epochContractionFactor G r (influenceSupNorm ψ) T τ β α_tilde
        (minInfluenceOnBall ψ (initNormBound τ x)) n := by rfl

/-- Explicit closed-form expression for `DelayedAlignment.firstOrderContractionFactor` in terms of
`influenceSupNorm ψ`, `minInfluenceOnBall ψ (initNormBound τ x)`, `G.ecc r`, and `|V| - 1`. -/
theorem firstOrderContractionFactor_eq {V : Type*} [Fintype V] [Nonempty V] {d : ℕ}
    (G : Digraph V) (r : V) (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (T τ β α_tilde : ℝ) (x : V → ℝ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    firstOrderContractionFactor G r ψ T τ β α_tilde x n =
      Real.exp (-influenceSupNorm ψ *
          ((1 / 2 : ℝ) * ((G.ecc r : ℝ) ^ 2 + 3 * (G.ecc r : ℝ)) * (T + τ) + τ)) *
        (minInfluenceOnBall ψ (initNormBound τ x) * α_tilde /
          (((Fintype.card V : ℝ) - 1) *
            (1 + (n : ℝ) * ((G.ecc r : ℝ) * (T + τ) + τ) +
              ((G.ecc r : ℝ) - 1) * T + (G.ecc r : ℝ) * τ) ^ β)) ^ G.ecc r := by
  rw [firstOrderContractionFactor_def, epochContractionFactor_def, epochStep_def]

/-- When `α_tilde ≤ 1 / influenceSupNorm ψ` (so `ψ₀ * α_tilde ≤ 1`), the first-order contraction
factor `firstOrderContractionFactor G r ψ T τ β α_tilde x n` lies strictly in `(0, 1)`. -/
theorem firstOrderContractionFactor_mem_Ioo_of_alpha_tilde_le_inv
    {V : Type*} [Fintype V] [Nontrivial V] {d : ℕ}
    {G : Digraph V} {r : V} (hroot : Digraph.IsRootedAt G r)
    {T τ β α_tilde : ℝ} (hT : 0 < T) (hτ : 0 < τ) (hβ : 0 ≤ β) (hα : 0 < α_tilde)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ M, ∀ y z, |ψ y z| ≤ M)
    (hψ_cont : Continuous (Function.uncurry ψ)) (hα_le : α_tilde ≤ 1 / influenceSupNorm ψ)
    {x : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx_init : ∀ i, ContinuousOn (x i) (Set.Icc (-τ) 0)) (n : ℕ) :
    firstOrderContractionFactor G r ψ T τ β α_tilde x n ∈ Set.Ioo (0 : ℝ) 1 := by
  have hC₀_nn : 0 ≤ initNormBound τ x := initNormBound_nonneg hτ.le hx_init
  rw [firstOrderContractionFactor_def]
  exact epochContractionFactor_mem_Ioo_of_alpha_tilde_le_inv hroot hT hτ hβ hα
    (minInfluenceOnBall_pos hC₀_nn hψ_pos hψ_cont)
    (minInfluenceOnBall_le_influenceSupNorm hC₀_nn hψ_bdd hψ_cont) hα_le n

/-- Unconditionally under bounded weights and `IsPersistentlyExcited G α β T α_tilde` on a rooted
nontrivial digraph, `firstOrderContractionFactor G r ψ T τ β α_tilde x n` lies strictly in
`(0, 1)`. -/
theorem firstOrderContractionFactor_mem_Ioo {V : Type*} [Fintype V] [Nontrivial V] {d : ℕ}
    {G : Digraph V} {r : V} (hroot : Digraph.IsRootedAt G r)
    {α : V → V → ℝ → ℝ} (hα_bdd : IsBoundedWeightFamily α)
    {β T α_tilde : ℝ} (hPE : IsPersistentlyExcited G α β T α_tilde) {τ : ℝ} (hτ : 0 < τ)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ M, ∀ y z, |ψ y z| ≤ M)
    (hψ_cont : Continuous (Function.uncurry ψ))
    {x : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx_init : ∀ i, ContinuousOn (x i) (Set.Icc (-τ) 0)) (n : ℕ) :
    firstOrderContractionFactor G r ψ T τ β α_tilde x n ∈ Set.Ioo (0 : ℝ) 1 := by
  have hC₀_nn : 0 ≤ initNormBound τ x := initNormBound_nonneg hτ.le hx_init
  rw [firstOrderContractionFactor_def]
  exact epochContractionFactor_mem_Ioo hroot hα_bdd hPE hτ
    (minInfluenceOnBall_pos hC₀_nn hψ_pos hψ_cont)
    (minInfluenceOnBall_le_influenceSupNorm hC₀_nn hψ_bdd hψ_cont) n

private lemma ae_firstOrderCommRate_low_on_epoch {V : Type*} [Fintype V] [Nontrivial V] {d : ℕ}
    {G : Digraph V} (r : V) {T : ℝ} (hT : 0 ≤ T)
    {τ : ℝ} {τ_d : V → V → ℝ → ℝ} (hτ : IsBoundedDelayFamily τ τ_d)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_cont : Continuous (Function.uncurry ψ))
    {α : V → V → ℝ → ℝ} (hα_bdd : IsBoundedWeightFamily α)
    {x₀ x : V → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsFirstOrderAlignmentSol G α ψ τ τ_d x₀ x)
    (n : ℕ) (i j : V) :
    ∀ᵐ s ∂MeasureTheory.volume.restrict
      (Set.Icc (epochRight G r T τ n) (epochRight G r T τ (n + 1))),
      minInfluenceOnBall ψ (initNormBound τ x) / ((Fintype.card V : ℝ) - 1) * α i j s ≤
        firstOrderCommRate α ψ τ_d x i j s := by
  have ht_n_nn : 0 ≤ epochRight G r T τ n := epochRight_nonneg G r hT hτ.delay_pos n
  have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := card_sub_one_pos_aux
  filter_upwards [hα_bdd.ae_nonneg_on_Icc i j ht_n_nn,
    ae_restrict_mem measurableSet_Icc] with s hα_nn hs
  have hψ_ge := (firstOrder_minInfluenceOnBall_le_ψ hτ hψ_pos hψ_cont hα_bdd hx i j
    (ht_n_nn.trans hs.1)).2
  rw [firstOrderCommRate_def]
  calc
    minInfluenceOnBall ψ (initNormBound τ x) / ((Fintype.card V : ℝ) - 1) * α i j s
      = 1 / ((Fintype.card V : ℝ) - 1) * α i j s *
          minInfluenceOnBall ψ (initNormBound τ x) := by ring
    _ ≤ 1 / ((Fintype.card V : ℝ) - 1) * α i j s * ψ (x i s) (x j (s - τ_d i j s)) :=
        mul_le_mul_of_nonneg_left hψ_ge (mul_nonneg (one_div_nonneg.mpr hN_pos.le) hα_nn)

private lemma firstOrder_contraction_setup
    {V : Type*} [Fintype V] [Nontrivial V] {d : ℕ}
    {G : Digraph V} {r : V} {τ : ℝ} {τ_d : V → V → ℝ → ℝ} (hτ : IsBoundedDelayFamily τ τ_d)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ M, ∀ y z, |ψ y z| ≤ M)
    (hψ_cont : Continuous (Function.uncurry ψ))
    {α : V → V → ℝ → ℝ} (hα_bdd : IsBoundedWeightFamily α)
    {β T α_tilde : ℝ} (hPE : IsPersistentlyExcited G α β T α_tilde)
    {x₀ x : V → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsFirstOrderAlignmentSol G α ψ τ τ_d x₀ x)
    (n : ℕ) :
    0 < minInfluenceOnBall ψ (initNormBound τ x) ∧
      minInfluenceOnBall ψ (initNormBound τ x) ≤ influenceSupNorm ψ ∧
      (∀ i' j', ∀ T₁ ≥ 0, MeasureTheory.IntegrableOn (firstOrderCommRate α ψ τ_d x i' j')
        (Set.Icc 0 T₁)) ∧
      (∀ i' j', ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi 0),
        0 ≤ firstOrderCommRate α ψ τ_d x i' j' t ∧
          firstOrderCommRate α ψ τ_d x i' j' t ≤
            influenceSupNorm ψ / ((Fintype.card V : ℝ) - 1)) ∧
      (∀ i' j', G.Adj j' i' →
        ∀ᵐ t ∂MeasureTheory.volume.restrict
          (Set.Icc (epochRight G r T τ n) (epochRight G r T τ (n + 1))),
          minInfluenceOnBall ψ (initNormBound τ x) / ((Fintype.card V : ℝ) - 1) * α i' j' t ≤
            firstOrderCommRate α ψ τ_d x i' j' t) := by
  have hC₀_nn := initNormBound_nonneg_of_sol hτ.delay_nonneg hx
  exact ⟨minInfluenceOnBall_pos hC₀_nn hψ_pos hψ_cont,
    minInfluenceOnBall_le_influenceSupNorm hC₀_nn hψ_bdd hψ_cont,
    fun i' j' T₁ _ ↦
      integrableOn_firstOrderCommRate hα_bdd hτ hψ_cont hx.continuousOn i' j' T₁,
    ae_firstOrderCommRate_bounds hα_bdd (fun y z ↦ (hψ_pos y z).le) hψ_bdd τ_d x,
    fun i' j' _ ↦
      ae_firstOrderCommRate_low_on_epoch r hPE.horizon_pos.le hτ hψ_pos hψ_cont hα_bdd hx n i' j'⟩

/-- **Two-sided rooted-path directional contraction for first-order alignment.**
Along any solution `x` to the first-order Hegselmann–Krause system on a finite nontrivial digraph
`G` rooted at `r` under bounded delays, a positive bounded continuous influence function `ψ`, and
generalized persistent excitation, every directional projection `⟨x i t, v⟩` on `I_{n+1}` contracts
inward toward the root anchor `⟨x r t_n, v⟩` with factor `firstOrderContractionFactor`. -/
theorem firstOrder_inner_mem_Icc_epochInterval {V : Type*} [Fintype V] [Nontrivial V] {d : ℕ}
    {G : Digraph V} {r : V} (hroot : Digraph.IsRootedAt G r)
    {τ : ℝ} {τ_d : V → V → ℝ → ℝ} (hτ : IsBoundedDelayFamily τ τ_d)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ M, ∀ y z, |ψ y z| ≤ M)
    (hψ_cont : Continuous (Function.uncurry ψ))
    {α : V → V → ℝ → ℝ} (hα_bdd : IsBoundedWeightFamily α)
    {β T α_tilde : ℝ} (hPE : IsPersistentlyExcited G α β T α_tilde)
    {x₀ x : V → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsFirstOrderAlignmentSol G α ψ τ τ_d x₀ x)
    (n : ℕ) (v : EuclideanSpace ℝ (Fin d)) (i : V)
    {t : ℝ} (ht : t ∈ epochInterval G r T τ (n + 1)) :
    inner ℝ (x i t) v ∈
      Set.Icc
        (epochScalarMin G r T τ n x v +
          firstOrderContractionFactor G r ψ T τ β α_tilde x n *
            (inner ℝ (x r (epochRight G r T τ n)) v - epochScalarMin G r T τ n x v))
        (epochScalarMax G r T τ n x v -
          firstOrderContractionFactor G r ψ T τ β α_tilde x n *
            (epochScalarMax G r T τ n x v - inner ℝ (x r (epochRight G r T τ n)) v)) := by
  obtain ⟨hpos, hle, hint, hbnd, hlow⟩ :=
    firstOrder_contraction_setup hτ hψ_pos hψ_bdd hψ_cont hα_bdd hPE hx n
  rw [firstOrderContractionFactor_def]
  exact inner_mem_Icc_epochContractionFactor hroot hα_bdd hPE hτ hpos hle n
    hx.isLinearDelayedAlignmentSol hint hbnd hlow v i ht

/-- **Directional oscillation contraction across epochs for first-order alignment.**
For every direction `v`, `M_{n+1}^v - m_{n+1}^v ≤ (1 - Γ_n) * (M_n^v - m_n^v)`. -/
theorem firstOrder_epochScalarMax_sub_epochScalarMin_succ_le
    {V : Type*} [Fintype V] [Nontrivial V] {d : ℕ}
    {G : Digraph V} {r : V} (hroot : Digraph.IsRootedAt G r)
    {τ : ℝ} {τ_d : V → V → ℝ → ℝ} (hτ : IsBoundedDelayFamily τ τ_d)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ M, ∀ y z, |ψ y z| ≤ M)
    (hψ_cont : Continuous (Function.uncurry ψ))
    {α : V → V → ℝ → ℝ} (hα_bdd : IsBoundedWeightFamily α)
    {β T α_tilde : ℝ} (hPE : IsPersistentlyExcited G α β T α_tilde)
    {x₀ x : V → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsFirstOrderAlignmentSol G α ψ τ τ_d x₀ x)
    (n : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    epochScalarMax G r T τ (n + 1) x v - epochScalarMin G r T τ (n + 1) x v ≤
      (1 - firstOrderContractionFactor G r ψ T τ β α_tilde x n) *
        (epochScalarMax G r T τ n x v - epochScalarMin G r T τ n x v) := by
  obtain ⟨hpos, hle, hint, hbnd, hlow⟩ :=
    firstOrder_contraction_setup hτ hψ_pos hψ_bdd hψ_cont hα_bdd hPE hx n
  rw [firstOrderContractionFactor_def]
  exact epochScalarMax_sub_epochScalarMin_succ_le hroot hα_bdd hPE hτ hpos hle n
    hx.isLinearDelayedAlignmentSol hint hbnd hlow v

/-- **One-step generalized epoch diameter contraction for first-order alignment.**
Across successive epochs, `D_{n+1} ≤ (1 - Γ_n) * D_n`. -/
theorem firstOrder_epochGenDiam_succ_le_one_sub_mul
    {V : Type*} [Fintype V] [Nontrivial V] {d : ℕ}
    {G : Digraph V} {r : V} (hroot : Digraph.IsRootedAt G r)
    {τ : ℝ} {τ_d : V → V → ℝ → ℝ} (hτ : IsBoundedDelayFamily τ τ_d)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ M, ∀ y z, |ψ y z| ≤ M)
    (hψ_cont : Continuous (Function.uncurry ψ))
    {α : V → V → ℝ → ℝ} (hα_bdd : IsBoundedWeightFamily α)
    {β T α_tilde : ℝ} (hPE : IsPersistentlyExcited G α β T α_tilde)
    {x₀ x : V → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsFirstOrderAlignmentSol G α ψ τ τ_d x₀ x)
    (n : ℕ) :
    epochGenDiam G r T τ (n + 1) x ≤
      (1 - firstOrderContractionFactor G r ψ T τ β α_tilde x n) *
        epochGenDiam G r T τ n x := by
  obtain ⟨hpos, hle, hint, hbnd, hlow⟩ :=
    firstOrder_contraction_setup hτ hψ_pos hψ_bdd hψ_cont hα_bdd hPE hx n
  rw [firstOrderContractionFactor_def]
  exact epochGenDiam_succ_le_one_sub_mul hroot hα_bdd hPE hτ hpos hle n
    hx.isLinearDelayedAlignmentSol hint hbnd hlow

/-- **Iterated product bound on generalized epoch diameters for first-order alignment.**
For every `n : ℕ`, `D_n ≤ (∏ k ∈ range n, (1 - Γ_k)) * D_0`. -/
theorem firstOrder_epochGenDiam_le_prod_one_sub_mul
    {V : Type*} [Fintype V] [Nontrivial V] {d : ℕ}
    {G : Digraph V} {r : V} (hroot : Digraph.IsRootedAt G r)
    {τ : ℝ} {τ_d : V → V → ℝ → ℝ} (hτ : IsBoundedDelayFamily τ τ_d)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ M, ∀ y z, |ψ y z| ≤ M)
    (hψ_cont : Continuous (Function.uncurry ψ))
    {α : V → V → ℝ → ℝ} (hα_bdd : IsBoundedWeightFamily α)
    {β T α_tilde : ℝ} (hPE : IsPersistentlyExcited G α β T α_tilde)
    {x₀ x : V → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsFirstOrderAlignmentSol G α ψ τ τ_d x₀ x)
    (n : ℕ) :
    epochGenDiam G r T τ n x ≤
      (∏ k ∈ Finset.range n, (1 - firstOrderContractionFactor G r ψ T τ β α_tilde x k)) *
        epochGenDiam G r T τ 0 x :=
  epochGenDiam_le_prod_one_sub_mul G r T τ x
    (firstOrderContractionFactor G r ψ T τ β α_tilde x) n
    (fun k _ ↦ firstOrder_epochGenDiam_succ_le_one_sub_mul hroot hτ hψ_pos hψ_bdd hψ_cont
      hα_bdd hPE hx k)
    (fun k _ ↦ (firstOrderContractionFactor_mem_Ioo hroot hα_bdd hPE hτ.delay_pos hψ_pos
      hψ_bdd hψ_cont (fun j ↦ (hx.continuousOn j).mono fun _ hs ↦ hs.1) k).2.le)

/-- **Exponential log-sum upper bound on the solution diameter for first-order alignment.**
For every `n : ℕ` and `t ≥ epochLeft G r T τ n`,
`solDiam x t ≤ exp (∑ k ∈ range n, log (1 - Γ_k)) * D_0`. -/
theorem firstOrder_solDiam_le_exp_sum_log_mul {V : Type*} [Fintype V] [Nontrivial V] {d : ℕ}
    {G : Digraph V} {r : V} (hroot : Digraph.IsRootedAt G r)
    {τ : ℝ} {τ_d : V → V → ℝ → ℝ} (hτ : IsBoundedDelayFamily τ τ_d)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ M, ∀ y z, |ψ y z| ≤ M)
    (hψ_cont : Continuous (Function.uncurry ψ))
    {α : V → V → ℝ → ℝ} (hα_bdd : IsBoundedWeightFamily α)
    {β T α_tilde : ℝ} (hPE : IsPersistentlyExcited G α β T α_tilde)
    {x₀ x : V → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsFirstOrderAlignmentSol G α ψ τ τ_d x₀ x)
    (n : ℕ) {t : ℝ} (ht : epochLeft G r T τ n ≤ t) :
    solDiam x t ≤
      Real.exp (∑ k ∈ Finset.range n,
          Real.log (1 - firstOrderContractionFactor G r ψ T τ β α_tilde x k)) *
        epochGenDiam G r T τ 0 x :=
  solDiam_le_exp_sum_log_mul hx.isLinearDelayedAlignmentSol hτ.delay_pos
    (fun i' j' _ hξ ↦ hτ.mem_Icc i' j' hξ)
    (fun i' j' T₁ _ ↦
      integrableOn_adjIndicator_firstOrderCommRate G hα_bdd hτ hψ_cont hx.continuousOn i' j' T₁)
    (ae_nonneg_adjIndicator_mul_firstOrderCommRate G hα_bdd hψ_pos τ_d x)
    G r hPE.horizon_pos.le (firstOrderContractionFactor G r ψ T τ β α_tilde x) n
    (fun k _ ↦ firstOrder_epochGenDiam_succ_le_one_sub_mul hroot hτ hψ_pos hψ_bdd hψ_cont
      hα_bdd hPE hx k)
    (fun k _ ↦ firstOrderContractionFactor_mem_Ioo hroot hα_bdd hPE hτ.delay_pos hψ_pos
      hψ_bdd hψ_cont (fun j ↦ (hx.continuousOn j).mono fun _ hs ↦ hs.1) k)
    ht

end FirstOrderContraction

/-! ### 5. Main asymptotic consensus theorem on rooted digraphs -/

section MainConsensusTheorem

/-- **Asymptotic consensus under decaying persistent excitation on rooted digraphs.**
Let `G` be a finite nontrivial digraph rooted at `r` with root eccentricity `γ_r = G.ecc r`.
Assume `τ_d` is a bounded continuous delay family (`0 ≤ τ_d i j t ≤ τ` with `τ > 0`), `ψ` is a
strictly positive, uniformly bounded, jointly continuous influence function, and `α` is a
`[0, 1]`-valued measurable weight family satisfying the Generalized Persistence Excitation
Condition with decay exponent `0 ≤ β ≤ 1 / γ_r`. Then for any continuous initial history `x₀` on
`[-τ, 0]`, every solution `x` to the first-order delayed alignment system converges to consensus
(`solDiam x t → 0` as `t → +∞`). -/
theorem convergesToConsensus_of_isRootedAt
    {V : Type*} [Fintype V] [Nontrivial V] {d : ℕ}
    {G : Digraph V} {r : V} (hroot : Digraph.IsRootedAt G r)
    {τ : ℝ} {τ_d : V → V → ℝ → ℝ} (hτ : IsBoundedDelayFamily τ τ_d)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ x y, 0 < ψ x y) (hψ_bdd : ∃ M, ∀ x y, |ψ x y| ≤ M)
    (hψ_cont : Continuous (Function.uncurry ψ))
    {α : V → V → ℝ → ℝ} (hα_bdd : IsBoundedWeightFamily α)
    {β T α_tilde : ℝ} (hPE : IsPersistentlyExcited G α β T α_tilde)
    (hβ_le : β ≤ 1 / (G.ecc r : ℝ))
    {x₀ x : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx₀ : ∀ i, ContinuousOn (x₀ i) (Set.Icc (-τ) 0))
    (hx : IsFirstOrderAlignmentSol G α ψ τ τ_d x₀ x) :
    ConvergesToConsensus x := by
  rw [convergesToConsensus_iff]
  have hC₀_eq : initNormBound τ x = initNormBound τ x₀ := initNormBound_congr hx.eqOn_init
  have hC₀_nn : 0 ≤ initNormBound τ x := hC₀_eq.symm ▸ initNormBound_nonneg hτ.delay_nonneg hx₀
  let ψ₀ : ℝ := minInfluenceOnBall ψ (initNormBound τ x)
  let K : ℝ := influenceSupNorm ψ
  have hψ₀_pos : 0 < ψ₀ := minInfluenceOnBall_pos hC₀_nn hψ_pos hψ_cont
  have hψ₀_le_K : ψ₀ ≤ K := minInfluenceOnBall_le_influenceSupNorm hC₀_nn hψ_bdd hψ_cont
  let Γ : ℕ → ℝ := firstOrderContractionFactor G r ψ T τ β α_tilde x
  have hΓ_mem : ∀ k : ℕ, Γ k ∈ Set.Ioo (0 : ℝ) 1 := fun k ↦ by
    rw [show Γ k = epochContractionFactor G r K T τ β α_tilde ψ₀ k from
      firstOrderContractionFactor_def G r ψ T τ β α_tilde x k]
    exact epochContractionFactor_mem_Ioo hroot hα_bdd hPE hτ.delay_pos hψ₀_pos hψ₀_le_K k
  let S : ℝ := epochStep G r T τ
  have hS_pos : 0 < S := epochStep_pos G r hPE.horizon_pos.le hτ.delay_pos
  have hecc_ge1 : (1 : ℝ) ≤ (G.ecc r : ℝ) := by exact_mod_cast (Digraph.IsRootedAt.one_le_ecc hroot)
  have hecc_pos : (0 : ℝ) < (G.ecc r : ℝ) := zero_lt_one.trans_le hecc_ge1
  let a : ℝ := 1 + ((G.ecc r : ℝ) - 1) * T + (G.ecc r : ℝ) * τ
  have ha_pos : 0 < a := by
    have h1 : 0 ≤ ((G.ecc r : ℝ) - 1) * T :=
      mul_nonneg (sub_nonneg.mpr hecc_ge1) hPE.horizon_pos.le
    have h2 : 0 ≤ (G.ecc r : ℝ) * τ := mul_nonneg hecc_pos.le hτ.delay_nonneg
    dsimp [a]; linarith
  let c : ℝ := baseContractionConst G r K T τ α_tilde * ψ₀ ^ G.ecc r
  have hc_pos : 0 < c :=
    mul_pos (baseContractionConst_pos G r K T τ hPE.alpha_tilde_pos) (pow_pos hψ₀_pos _)
  let p : ℝ := β * (G.ecc r : ℝ)
  have hp0 : 0 ≤ p := mul_nonneg hPE.beta_nonneg hecc_pos.le
  have hp1 : p ≤ 1 :=
    (mul_le_mul_of_nonneg_right hβ_le hecc_pos.le).trans_eq (one_div_mul_cancel hecc_pos.ne')
  have hΓ_ge : ∀ k : ℕ, c / (a + S * (k : ℝ)) ^ p ≤ Γ k := fun k ↦ by
    have hu_pos : 0 < a + S * (k : ℝ) :=
      add_pos_of_pos_of_nonneg ha_pos (mul_nonneg hS_pos.le (Nat.cast_nonneg k))
    have hu_eq : 1 + (k : ℝ) * S + ((G.ecc r : ℝ) - 1) * T + (G.ecc r : ℝ) * τ =
        a + S * (k : ℝ) := by dsimp [a]; ring
    have hrpow_pow : ((a + S * (k : ℝ)) ^ β) ^ G.ecc r = (a + S * (k : ℝ)) ^ p := by
      rw [← Real.rpow_natCast ((a + S * (k : ℝ)) ^ β) (G.ecc r),
        ← Real.rpow_mul hu_pos.le β (G.ecc r : ℝ)]
    have hEq : Γ k = c / (a + S * (k : ℝ)) ^ p := by
      dsimp [Γ]
      rw [firstOrderContractionFactor_def, epochContractionFactor_eq_baseContractionConst_mul,
        show epochStep G r T τ = S from rfl, hu_eq, div_pow, hrpow_pow]
      dsimp [c, K, ψ₀]; ring
    exact hEq.ge
  have hseq_exp := tendsto_exp_sum_log_one_sub_zero ha_pos hS_pos hc_pos hp0 hp1 hΓ_mem hΓ_ge
  let D₀ : ℝ := epochGenDiam G r T τ 0 x
  have hseq_diam :
      Tendsto (fun n : ℕ ↦ Real.exp (∑ k ∈ Finset.range n, Real.log (1 - Γ k)) * D₀)
        atTop (nhds 0) := by
    simpa only [zero_mul] using hseq_exp.mul_const D₀
  have hfloor_atTop : Tendsto (fun t : ℝ ↦ ⌊t / S⌋₊) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦
      ⟨(N : ℝ) * S, fun t ht ↦ Nat.le_floor ((le_div_iff₀ hS_pos).mpr ht)⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hseq_diam.comp hfloor_atTop) (Eventually.of_forall (solDiam_nonneg x)) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hright_le : epochRight G r T τ ⌊t / S⌋₊ ≤ t := by
    rw [epochRight_def]
    exact (le_div_iff₀ hS_pos).mp (Nat.floor_le (div_nonneg ht hS_pos.le))
  exact firstOrder_solDiam_le_exp_sum_log_mul hroot hτ hψ_pos hψ_bdd hψ_cont hα_bdd hPE hx
    ⌊t / S⌋₊ ((epochLeft_le_epochRight G r T hτ.delay_nonneg ⌊t / S⌋₊).trans hright_le)

end MainConsensusTheorem

/-! ### 6. Exponential consensus under uniform persistent excitation (`β = 0`) -/

section BetaZeroExponential

/-- Constant epoch contraction factor
`Γ = exp (-K * ((1/2) * (γ_r^2 + 3 * γ_r) * (T + τ) + τ)) * (ψ₀ * α_tilde / (|V| - 1)) ^ γ_r`
for the first-order alignment system at decay exponent `β = 0`. -/
noncomputable def firstOrderConstContraction {V : Type*} [Fintype V] [Nonempty V] {d : ℕ}
    (G : Digraph V) (r : V) (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (T τ α_tilde : ℝ) (x : V → ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-influenceSupNorm ψ *
      ((1 / 2 : ℝ) * ((G.ecc r : ℝ) ^ 2 + 3 * (G.ecc r : ℝ)) * (T + τ) + τ)) *
    (minInfluenceOnBall ψ (initNormBound τ x) * α_tilde /
      ((Fintype.card V : ℝ) - 1)) ^ G.ecc r

/-- Definitional unfolding of `DelayedAlignment.firstOrderConstContraction`. -/
lemma firstOrderConstContraction_def {V : Type*} [Fintype V] [Nonempty V] {d : ℕ}
    (G : Digraph V) (r : V) (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (T τ α_tilde : ℝ) (x : V → ℝ → EuclideanSpace ℝ (Fin d)) :
    firstOrderConstContraction G r ψ T τ α_tilde x =
      Real.exp (-influenceSupNorm ψ *
          ((1 / 2 : ℝ) * ((G.ecc r : ℝ) ^ 2 + 3 * (G.ecc r : ℝ)) * (T + τ) + τ)) *
        (minInfluenceOnBall ψ (initNormBound τ x) * α_tilde /
          ((Fintype.card V : ℝ) - 1)) ^ G.ecc r := by rfl

@[simp, grind =]
theorem firstOrderContractionFactor_zero_beta {V : Type*} [Fintype V] [Nonempty V] {d : ℕ}
    (G : Digraph V) (r : V) (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (T τ α_tilde : ℝ) (x : V → ℝ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    firstOrderContractionFactor G r ψ T τ 0 α_tilde x n =
      firstOrderConstContraction G r ψ T τ α_tilde x := by
  rw [firstOrderContractionFactor_eq, firstOrderConstContraction_def, Real.rpow_zero, mul_one]

/-- Under uniform persistent excitation (`β = 0`) on a rooted nontrivial digraph,
`firstOrderConstContraction G r ψ T τ α_tilde x` lies strictly in `(0, 1)`. -/
theorem firstOrderConstContraction_mem_Ioo {V : Type*} [Fintype V] [Nontrivial V] {d : ℕ}
    {G : Digraph V} {r : V} (hroot : Digraph.IsRootedAt G r)
    {α : V → V → ℝ → ℝ} (hα_bdd : IsBoundedWeightFamily α)
    {T α_tilde : ℝ} (hPE : IsPersistentlyExcited G α 0 T α_tilde) {τ : ℝ} (hτ : 0 < τ)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ M, ∀ y z, |ψ y z| ≤ M)
    (hψ_cont : Continuous (Function.uncurry ψ))
    {x : V → ℝ → EuclideanSpace ℝ (Fin d)} (hx_init : ∀ i, ContinuousOn (x i) (Set.Icc (-τ) 0)) :
    firstOrderConstContraction G r ψ T τ α_tilde x ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [← firstOrderContractionFactor_zero_beta G r ψ T τ α_tilde x 0]
  exact firstOrderContractionFactor_mem_Ioo hroot hα_bdd hPE hτ hψ_pos hψ_bdd hψ_cont hx_init 0

/-- **Exponential diameter decay for first-order alignment under uniform persistent excitation
(`β = 0`).**
When `IsPersistentlyExcited G α 0 T α_tilde` holds on a rooted nontrivial digraph, every solution
`x` satisfies for all `t ≥ 0`:
`solDiam x t ≤ exp (-(1 / epochStep G r T τ) * log (1 / (1 - Γ)) * (t - epochStep G r T τ)) * D_0`,
where `Γ = firstOrderConstContraction G r ψ T τ α_tilde x`. -/
theorem firstOrder_solDiam_le_exp_decay_of_beta_zero
    {V : Type*} [Fintype V] [Nontrivial V] {d : ℕ}
    {G : Digraph V} {r : V} (hroot : Digraph.IsRootedAt G r)
    {τ : ℝ} {τ_d : V → V → ℝ → ℝ} (hτ : IsBoundedDelayFamily τ τ_d)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ M, ∀ y z, |ψ y z| ≤ M)
    (hψ_cont : Continuous (Function.uncurry ψ))
    {α : V → V → ℝ → ℝ} (hα_bdd : IsBoundedWeightFamily α)
    {T α_tilde : ℝ} (hPE : IsPersistentlyExcited G α 0 T α_tilde)
    {x₀ x : V → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsFirstOrderAlignmentSol G α ψ τ τ_d x₀ x)
    {t : ℝ} (ht : 0 ≤ t) :
    solDiam x t ≤
      Real.exp (-(1 / epochStep G r T τ) *
          Real.log (1 / (1 - firstOrderConstContraction G r ψ T τ α_tilde x)) *
          (t - epochStep G r T τ)) *
        epochGenDiam G r T τ 0 x :=
  solDiam_le_exp_decay_of_const_contraction hx.isLinearDelayedAlignmentSol hτ.delay_pos
    (fun i' j' _ hξ ↦ hτ.mem_Icc i' j' hξ)
    (fun i' j' T₁ _ ↦
      integrableOn_adjIndicator_firstOrderCommRate G hα_bdd hτ hψ_cont hx.continuousOn i' j' T₁)
    (ae_nonneg_adjIndicator_mul_firstOrderCommRate G hα_bdd hψ_pos τ_d x)
    G r hPE.horizon_pos.le
    (firstOrderConstContraction_mem_Ioo hroot hα_bdd hPE hτ.delay_pos hψ_pos hψ_bdd hψ_cont
      fun k ↦ (hx.continuousOn k).mono fun _ hs ↦ hs.1)
    (fun k ↦ by
      simpa only [firstOrderContractionFactor_zero_beta] using
        firstOrder_epochGenDiam_succ_le_one_sub_mul hroot hτ hψ_pos hψ_bdd hψ_cont hα_bdd hPE hx k)
    ht

end BetaZeroExponential

/-! ### 7. Concrete non-degenerate rooted-digraph consensus witness -/

section ConcreteWitness

private lemma ecc_outStarFinThree_zero : Digraph.outStarFinThree.ecc 0 = 1 := by
  have hroot := Digraph.isRootedAt_outStarFinThree
  refine le_antisymm ((Digraph.IsRootedAt.ecc_le_iff hroot).mpr fun i ↦
    ?_) (Digraph.IsRootedAt.one_le_ecc hroot)
  fin_cases i
  · change Digraph.outStarFinThree.dist 0 0 ≤ 1
    rw [(Digraph.IsRootedAt.dist_eq_zero_iff hroot).mpr rfl]
    exact Nat.zero_le 1
  · rw [← Nat.cast_le (α := ℕ∞), (Digraph.IsRootedAt.natCast_dist_eq_edist hroot)]
    exact Digraph.edist_le_of_adj (by simp)
  · rw [← Nat.cast_le (α := ℕ∞), (Digraph.IsRootedAt.natCast_dist_eq_edist hroot)]
    exact Digraph.edist_le_of_adj (by simp)

private noncomputable def witnessUnitVec : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 1

private lemma norm_witnessUnitVec : ‖witnessUnitVec‖ = 1 := by
  simp [witnessUnitVec]

private noncomputable def witnessProfile (t : ℝ) : ℝ :=
  4 / (4 + max t 0)

private lemma witnessProfile_pos (t : ℝ) : 0 < witnessProfile t :=
  div_pos (by norm_num) (by linarith [le_max_right t 0])

private lemma witnessProfile_le_one (t : ℝ) : witnessProfile t ≤ 1 :=
  (div_le_one (by linarith [le_max_right t 0])).mpr (by linarith [le_max_right t 0])

private lemma continuous_witnessProfile : Continuous witnessProfile :=
  continuous_const.div (continuous_const.add (continuous_id.max continuous_const))
    fun t ↦ by linarith [le_max_right t 0]

private lemma hasDerivAt_witnessProfile {t : ℝ} (ht : 0 < t) :
    HasDerivAt witnessProfile (-4 / (4 + t) ^ 2) t := by
  have hderiv : HasDerivAt (fun s : ℝ ↦ 4 / (4 + s)) (-4 / (4 + t) ^ 2) t :=
    ((hasDerivAt_const t (4 : ℝ)).fun_div ((hasDerivAt_id' t).const_add 4)
      (by positivity)).congr_deriv (by ring)
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s (hs : 0 < s)
  simp only [witnessProfile, max_eq_left hs.le]

private noncomputable def witnessDelayFun (t : ℝ) : ℝ :=
  1 / (2 + max t 0)

private noncomputable def witnessInfluence (y z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 / (1 + ‖y - z‖ ^ 2)

private noncomputable def witnessTraj (i : Fin 3) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if i = 1 then witnessProfile t • witnessUnitVec else 0

private lemma continuous_witnessTraj (i : Fin 3) : Continuous (witnessTraj i) := by
  by_cases hi : i = 1
  · have h : witnessTraj i = fun t ↦ witnessProfile t • witnessUnitVec := by
      ext t; simp [witnessTraj, hi]
    rw [h]
    exact continuous_witnessProfile.smul continuous_const
  · have h : witnessTraj i = fun _ ↦ 0 := by
      ext t; simp [witnessTraj, hi]
    rw [h]
    exact continuous_const

private noncomputable def witnessWeightFun (t : ℝ) : ℝ :=
  2 * (1 + witnessProfile t ^ 2) / (4 + max t 0)

private lemma continuous_witnessWeightFun : Continuous witnessWeightFun :=
  (continuous_const.mul (continuous_const.add (continuous_witnessProfile.pow 2))).div
    (continuous_const.add (continuous_id.max continuous_const))
    fun t ↦ by linarith [le_max_right t 0]

private lemma witnessWeightFun_mem_Icc (t : ℝ) :
    witnessWeightFun t ∈ Set.Icc (0 : ℝ) 1 := by
  have hden : 4 ≤ 4 + max t 0 := by linarith [le_max_right t 0]
  have hf0 : 0 ≤ witnessProfile t := (witnessProfile_pos t).le
  have hf1 : witnessProfile t ≤ 1 := witnessProfile_le_one t
  refine ⟨div_nonneg (by positivity) (by linarith), (div_le_one (by linarith)).mpr ?_⟩
  nlinarith

private lemma isBoundedWeightFamily_witnessWeight :
    IsBoundedWeightFamily (fun _ _ : Fin 3 ↦ witnessWeightFun) :=
  IsBoundedWeightFamily.of_measurable_mem_Icc
    (fun _ _ ↦ continuous_witnessWeightFun.measurable)
    fun _ _ t _ ↦ witnessWeightFun_mem_Icc t

private lemma isPersistentlyExcited_witnessWeight :
    IsPersistentlyExcited Digraph.outStarFinThree
      (fun _ _ ↦ witnessWeightFun) 1 1 (2 / 5) := by
  rw [isPersistentlyExcited_iff]
  refine ⟨zero_le_one, zero_lt_one, by norm_num, fun i j _ t ht ↦ ?_⟩
  have hconst_le :
      ∀ s ∈ Set.Icc t (t + 1), (2 / 5 : ℝ) / (1 + t) ^ (1 : ℝ) ≤ witnessWeightFun s := by
    intro s hs
    rw [Real.rpow_one]
    have hs_nn : 0 ≤ s := ht.trans hs.1
    have h1 : (2 / 5 : ℝ) / (1 + t) ≤ 2 / (4 + s) := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [hs.2]
    have h2 : 2 / (4 + s) ≤ witnessWeightFun s := by
      rw [witnessWeightFun, max_eq_left hs_nn]
      exact div_le_div_of_nonneg_right
        (by nlinarith [sq_nonneg (witnessProfile s)]) (by positivity)
    exact h1.trans h2
  have hint_mono :
      (∫ _ in t..(t + 1), (2 / 5 : ℝ) / (1 + t) ^ (1 : ℝ)) ≤
        ∫ s in t..(t + 1), witnessWeightFun s :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (isBoundedWeightFamily_witnessWeight.intervalIntegrable i j ht (by linarith)) hconst_le
  simpa using hint_mono

private lemma hasDerivAt_witnessTraj (i : Fin 3) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (witnessTraj i)
      (linearDelayedRHS
        (fun i' j' s ↦
          Digraph.adjIndicator Digraph.outStarFinThree i' j' *
            firstOrderCommRate (fun _ _ ↦ witnessWeightFun) witnessInfluence
              (fun _ _ ↦ witnessDelayFun) witnessTraj i' j' s)
        (fun _ _ ↦ witnessDelayFun) witnessTraj i t) t := by
  let α : Fin 3 → Fin 3 → ℝ → ℝ := fun _ _ ↦ witnessWeightFun
  let τ_d : Fin 3 → Fin 3 → ℝ → ℝ := fun _ _ ↦ witnessDelayFun
  have h0 :
      HasDerivAt (witnessTraj 0)
        (linearDelayedRHS
          (fun i' j' s ↦
            Digraph.adjIndicator Digraph.outStarFinThree i' j' *
              firstOrderCommRate α witnessInfluence τ_d witnessTraj i' j' s)
          τ_d witnessTraj 0 t) t := by
    have hfilt : Finset.univ.filter (· ≠ (0 : Fin 3)) = {1, 2} := by decide
    have h01 : Digraph.adjIndicator Digraph.outStarFinThree 0 1 = 0 :=
      Digraph.adjIndicator_of_not_adj (by simp)
    have h02 : Digraph.adjIndicator Digraph.outStarFinThree 0 2 = 0 :=
      Digraph.adjIndicator_of_not_adj (by simp)
    have hrhs :
        linearDelayedRHS
          (fun i' j' s ↦
            Digraph.adjIndicator Digraph.outStarFinThree i' j' *
              firstOrderCommRate α witnessInfluence τ_d witnessTraj i' j' s)
          τ_d witnessTraj 0 t = 0 := by
      rw [linearDelayedRHS_eq_sum_filter, hfilt, Finset.sum_pair (by decide),
        h01, h02, zero_mul, zero_mul, zero_smul, zero_smul, add_zero]
    have hfun : witnessTraj 0 = fun _ ↦ 0 := by ext s; simp [witnessTraj]
    rw [hrhs, hfun]
    exact hasDerivAt_const t 0
  have h1 :
      HasDerivAt (witnessTraj 1)
        (linearDelayedRHS
          (fun i' j' s ↦
            Digraph.adjIndicator Digraph.outStarFinThree i' j' *
              firstOrderCommRate α witnessInfluence τ_d witnessTraj i' j' s)
          τ_d witnessTraj 1 t) t := by
    have hfilt : Finset.univ.filter (· ≠ (1 : Fin 3)) = {0, 2} := by decide
    have h10 : Digraph.adjIndicator Digraph.outStarFinThree 1 0 = 1 :=
      Digraph.adjIndicator_of_adj (by simp)
    have h12 : Digraph.adjIndicator Digraph.outStarFinThree 1 2 = 0 :=
      Digraph.adjIndicator_of_not_adj (by simp)
    have hx0 : witnessTraj 0 (t - τ_d 1 0 t) = 0 := by simp [witnessTraj]
    have hx1 : witnessTraj 1 t = witnessProfile t • witnessUnitVec := by simp [witnessTraj]
    have hψ_val :
        witnessInfluence (witnessTraj 1 t) (witnessTraj 0 (t - τ_d 1 0 t)) =
          1 / (1 + witnessProfile t ^ 2) := by
      rw [witnessInfluence, hx1, hx0, sub_zero, norm_smul, Real.norm_eq_abs,
        norm_witnessUnitVec, mul_one, sq_abs]
    have hrate :
        firstOrderCommRate α witnessInfluence τ_d witnessTraj 1 0 t =
          1 / (4 + t) := by
      rw [firstOrderCommRate_def, Fintype.card_fin, hψ_val]
      dsimp [α]
      rw [witnessWeightFun, max_eq_left ht.le]
      have hpos1 : 0 < 1 + witnessProfile t ^ 2 := by positivity
      have hpos2 : 0 < 4 + t := by positivity
      field_simp
      ring
    have hf_eq : witnessProfile t = 4 / (4 + t) := by
      rw [witnessProfile, max_eq_left ht.le]
    have hrhs :
        linearDelayedRHS
          (fun i' j' s ↦
            Digraph.adjIndicator Digraph.outStarFinThree i' j' *
              firstOrderCommRate α witnessInfluence τ_d witnessTraj i' j' s)
          τ_d witnessTraj 1 t = (-4 / (4 + t) ^ 2) • witnessUnitVec := by
      rw [linearDelayedRHS_eq_sum_filter, hfilt, Finset.sum_pair (by decide),
        h10, h12, one_mul, zero_mul, zero_smul, add_zero,
        hx0, hx1, zero_sub, smul_neg, smul_smul, ← neg_smul, hrate, hf_eq]
      congr 1
      rw [div_mul_div_comm, ← sq]
      ring
    have hfun : witnessTraj 1 = fun s ↦ witnessProfile s • witnessUnitVec := by
      ext s; simp [witnessTraj]
    rw [hrhs, hfun]
    exact (hasDerivAt_witnessProfile ht).smul_const witnessUnitVec
  have h2 :
      HasDerivAt (witnessTraj 2)
        (linearDelayedRHS
          (fun i' j' s ↦
            Digraph.adjIndicator Digraph.outStarFinThree i' j' *
              firstOrderCommRate α witnessInfluence τ_d witnessTraj i' j' s)
          τ_d witnessTraj 2 t) t := by
    have hfilt : Finset.univ.filter (· ≠ (2 : Fin 3)) = {0, 1} := by decide
    have h21 : Digraph.adjIndicator Digraph.outStarFinThree 2 1 = 0 :=
      Digraph.adjIndicator_of_not_adj (by simp)
    have hx0 : witnessTraj 0 (t - τ_d 2 0 t) = 0 := by simp [witnessTraj]
    have hx2 : witnessTraj 2 t = 0 := by simp [witnessTraj]
    have hrhs :
        linearDelayedRHS
          (fun i' j' s ↦
            Digraph.adjIndicator Digraph.outStarFinThree i' j' *
              firstOrderCommRate α witnessInfluence τ_d witnessTraj i' j' s)
          τ_d witnessTraj 2 t = 0 := by
      rw [linearDelayedRHS_eq_sum_filter, hfilt, Finset.sum_pair (by decide),
        hx0, hx2, h21, sub_zero, smul_zero, zero_mul, zero_smul, add_zero]
    have hfun : witnessTraj 2 = fun _ ↦ 0 := by ext s; simp [witnessTraj]
    rw [hrhs, hfun]
    exact hasDerivAt_const t 0
  fin_cases i
  exacts [h0, h1, h2]

/-- Joint inhabitation of all hypotheses of `DelayedAlignment.convergesToConsensus_of_isRootedAt`
on a concrete three-agent non-strongly-connected rooted digraph (`Digraph.outStarFinThree` in
`ℝ^2`) starting out of equilibrium (`0 < solDiam x 0`), with nonlinear distance-dependent influence
`ψ(y, z) = 1 / (1 + ‖y - z‖^2)`, non-constant delay `τ_d(t) = 1 / (2 + max t 0)`, and rational
decaying weights at the critical decay exponent `β = 1 = 1 / γ_r > 0`. -/
theorem exists_outStarFinThree_decaying_firstOrderConsensus :
    ∃ (r : Fin 3) (τ : ℝ) (τ_d : Fin 3 → Fin 3 → ℝ → ℝ)
      (ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (α : Fin 3 → Fin 3 → ℝ → ℝ) (β T α_tilde : ℝ)
      (x₀ x : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2)),
      0 < solDiam x 0 ∧
      Digraph.IsRootedAt Digraph.outStarFinThree r ∧
      ¬ Digraph.outStarFinThree.IsStronglyConnected ∧
      0 < β ∧
      β = 1 / (Digraph.outStarFinThree.ecc r : ℝ) ∧
      IsBoundedDelayFamily τ τ_d ∧
      (∀ y z, 0 < ψ y z) ∧
      (∃ M, ∀ y z, |ψ y z| ≤ M) ∧
      Continuous (Function.uncurry ψ) ∧
      IsBoundedWeightFamily α ∧
      IsPersistentlyExcited Digraph.outStarFinThree α β T α_tilde ∧
      (∀ i, ContinuousOn (x₀ i) (Set.Icc (-τ) 0)) ∧
      IsFirstOrderAlignmentSol Digraph.outStarFinThree α ψ τ τ_d x₀ x ∧
      ConvergesToConsensus x := by
  let α : Fin 3 → Fin 3 → ℝ → ℝ := fun _ _ ↦ witnessWeightFun
  let τ_d : Fin 3 → Fin 3 → ℝ → ℝ := fun _ _ ↦ witnessDelayFun
  have hroot := Digraph.isRootedAt_outStarFinThree
  have hdiam_pos : 0 < solDiam witnessTraj 0 := by
    have hf0 : witnessProfile 0 = 1 := by norm_num [witnessProfile]
    have hnorm : ‖witnessTraj 1 0 - witnessTraj 0 0‖ = 1 := by
      simp [witnessTraj, hf0, norm_witnessUnitVec]
    exact zero_lt_one.trans_le (hnorm ▸ norm_sub_le_solDiam witnessTraj 0 1 0)
  have hτ : IsBoundedDelayFamily 1 τ_d := by
    rw [isBoundedDelayFamily_iff]
    refine ⟨zero_lt_one, fun _ _ ↦ ?_, fun _ _ t _ ↦ ?_⟩
    · have hcont : Continuous witnessDelayFun :=
        continuous_const.div (continuous_const.add (continuous_id.max continuous_const))
          fun s ↦ by linarith [le_max_right s 0]
      exact hcont.continuousOn
    · have hden : 2 ≤ 2 + max t 0 := by linarith [le_max_right t 0]
      dsimp [τ_d]
      rw [witnessDelayFun]
      exact ⟨div_nonneg zero_le_one (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
  have hψ_pos : ∀ y z, 0 < witnessInfluence y z :=
    fun y z ↦ one_div_pos.mpr (by positivity)
  have hψ_bdd : ∃ M, ∀ y z, |witnessInfluence y z| ≤ M := ⟨1, fun y z ↦ by
    rw [abs_of_pos (hψ_pos y z)]
    exact (div_le_one (by positivity)).mpr (by linarith [sq_nonneg ‖y - z‖])⟩
  have hψ_cont : Continuous (Function.uncurry witnessInfluence) := by
    have hfun : Function.uncurry witnessInfluence =
        fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          1 / (1 + ‖p.1 - p.2‖ ^ 2) := rfl
    rw [hfun]
    exact continuous_const.div
      (continuous_const.add (((continuous_fst.sub continuous_snd).norm).pow 2))
      fun _ ↦ by positivity
  have hα_bdd : IsBoundedWeightFamily α := isBoundedWeightFamily_witnessWeight
  have hPE : IsPersistentlyExcited Digraph.outStarFinThree α 1 1 (2 / 5) :=
    isPersistentlyExcited_witnessWeight
  have hx₀ : ∀ i, ContinuousOn (witnessTraj i) (Set.Icc (-1) 0) :=
    fun i ↦ (continuous_witnessTraj i).continuousOn
  have hx :
      IsFirstOrderAlignmentSol Digraph.outStarFinThree α witnessInfluence 1
        τ_d witnessTraj witnessTraj :=
    IsFirstOrderAlignmentSol.of_hasDerivAt hα_bdd hψ_cont hτ
      (fun i ↦ (continuous_witnessTraj i).continuousOn) (fun _ _ _ ↦ rfl)
      fun i _ ht ↦ hasDerivAt_witnessTraj i ht
  have hβ_eq : (1 : ℝ) = 1 / (Digraph.outStarFinThree.ecc 0 : ℝ) := by
    rw [ecc_outStarFinThree_zero]
    norm_num
  exact ⟨0, 1, τ_d, witnessInfluence, α, 1, 1, 2 / 5,
    witnessTraj, witnessTraj, hdiam_pos, hroot,
    Digraph.not_isStronglyConnected_outStarFinThree, zero_lt_one, hβ_eq,
    hτ, hψ_pos, hψ_bdd, hψ_cont, hα_bdd, hPE, hx₀, hx,
    convergesToConsensus_of_isRootedAt hroot hτ hψ_pos hψ_bdd hψ_cont hα_bdd hPE hβ_eq.le hx₀ hx⟩

end ConcreteWitness

end DelayedAlignment

end Papers.arxiv_2608_27263
