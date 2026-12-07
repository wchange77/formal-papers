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

public import Papers.arxiv_2608_27263.Preliminaries
public import Papers.arxiv_2608_27263.DelayedComparison
public import Papers.arxiv_2608_27263.PathContraction
public import Papers.arxiv_2608_27263.SecondOrderEstimates

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Second-Order Asymptotic Flocking under Decaying Persistent Excitation (`arXiv:2608.27263v1`)

Main unconditional asymptotic flocking theorem for the second-order delayed Cucker–Smale model on
rooted digraphs under decaying persistent excitation, polynomial comparison contraction sequence
`Γ̂_n`, stretched-exponential velocity diameter decay, integrability of `d_V` on `[0, +∞)`, and a
non-equilibrium joint inhabitation witness from C. Cicolani, E. Continelli, and C. Pignotti
(`arXiv:2608.27263v1`, Section 4, lines 581–606 and 772–839).

## Main declarations

- `DelayedAlignment.secondOrderComparisonScaleA`, `DelayedAlignment.secondOrderComparisonScaleB`,
  `DelayedAlignment.secondOrderComparisonFactor`,
  `DelayedAlignment.secondOrderComparisonFactor_le_secondOrderContractionFactor`
- `DelayedAlignment.secondOrder_velDiam_le_stretched_exp`,
  `DelayedAlignment.secondOrder_integrableOn_velDiam_Ici`,
  `DelayedAlignment.secondOrder_posDiam_bdd`,
  `DelayedAlignment.exhibitsAsymptoticFlocking_of_isRootedAt` (main flocking theorem)
- `DelayedAlignment.exists_outStarFinThree_decaying_secondOrderFlocking`

## Source correspondence

- Equations `(4.20)`–`(4.28)`: polynomial comparison contraction sequence `Γ̂_n`,
  stretched-exponential velocity decay, and integrability of `d_V` on `[0, +∞)`.
- Theorem `4.1` (`\label{uf}`, lines 582–589, proof lines 773–839):
  `DelayedAlignment.exhibitsAsymptoticFlocking_of_isRootedAt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_27263

namespace DelayedAlignment

open Filter MeasureTheory Set

private lemma card_sub_one_pos_flock {V : Type*} [Fintype V] [Nontrivial V] :
    (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
  have h1 : (1 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.one_lt_card
  linarith

private lemma intervalIntegrable_Ici {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {c a b : ℝ} (hf : ContinuousOn f (Set.Ici c)) (hca : c ≤ a) (hab : a ≤ b) :
    IntervalIntegrable f volume a b :=
  (hf.mono fun _ (hx : _ ∈ Set.Icc a b) ↦ hca.trans hx.1).intervalIntegrable_of_Icc hab

/-! ### 1. Polynomial comparison contraction factors (`Γ̂_n`) -/

section ComparisonScale

variable {V : Type*} [Fintype V] [Nonempty V] {d : ℕ}

/-- Affine scale offset `a` in the polynomial lower bound `Γ̂_n = C^* / (a + b n)^((η + β) γ_r)`. -/
noncomputable def secondOrderComparisonScaleA (G : Digraph V) (r : V) (T τ : ℝ)
    (x v : V → ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  1 + max (((G.ecc r : ℝ) - 1) * T + (G.ecc r : ℝ) * τ)
    (τ * initNormBound τ v + initOscBound τ x + initDiamBound τ x +
      2 * initNormBound τ v * epochStep G r T τ)

lemma secondOrderComparisonScaleA_def (G : Digraph V) (r : V) (T τ : ℝ)
    (x v : V → ℝ → EuclideanSpace ℝ (Fin d)) :
    secondOrderComparisonScaleA G r T τ x v =
      1 + max (((G.ecc r : ℝ) - 1) * T + (G.ecc r : ℝ) * τ)
        (τ * initNormBound τ v + initOscBound τ x + initDiamBound τ x +
          2 * initNormBound τ v * epochStep G r T τ) := by rfl

/-- Affine slope `b = (γ_r (T + τ) + τ) max{1, 2 C_0^V}` in `Γ̂_n`. -/
noncomputable def secondOrderComparisonScaleB (G : Digraph V) (r : V) (T τ : ℝ)
    (v : V → ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  epochStep G r T τ * max 1 (2 * initNormBound τ v)

lemma secondOrderComparisonScaleB_def (G : Digraph V) (r : V) (T τ : ℝ)
    (v : V → ℝ → EuclideanSpace ℝ (Fin d)) :
    secondOrderComparisonScaleB G r T τ v =
      epochStep G r T τ * max 1 (2 * initNormBound τ v) := by rfl

/-- Polynomial comparison contraction sequence `Γ̂_n := C^* / (a + b n)^((η + β) γ_r)`. -/
noncomputable def secondOrderComparisonFactor (G : Digraph V) (r : V) (ψ_tilde : ℝ → ℝ)
    (T τ β η α_tilde : ℝ) (x v : V → ℝ → EuclideanSpace ℝ (Fin d)) (n : ℕ) : ℝ :=
  baseContractionConst G r (radialSupNorm ψ_tilde) T τ α_tilde /
    (secondOrderComparisonScaleA G r T τ x v +
      secondOrderComparisonScaleB G r T τ v * (n : ℝ)) ^ ((η + β) * (G.ecc r : ℝ))

lemma secondOrderComparisonFactor_def (G : Digraph V) (r : V) (ψ_tilde : ℝ → ℝ)
    (T τ β η α_tilde : ℝ) (x v : V → ℝ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    secondOrderComparisonFactor G r ψ_tilde T τ β η α_tilde x v n =
      baseContractionConst G r (radialSupNorm ψ_tilde) T τ α_tilde /
        (secondOrderComparisonScaleA G r T τ x v +
          secondOrderComparisonScaleB G r T τ v * (n : ℝ)) ^ ((η + β) * (G.ecc r : ℝ)) := by rfl

theorem one_le_secondOrderComparisonScaleA [Nontrivial V] {G : Digraph V} {r : V}
    (hroot : Digraph.IsRootedAt G r) {T τ : ℝ} (hT : 0 ≤ T) (hτ : 0 ≤ τ)
    (x v : V → ℝ → EuclideanSpace ℝ (Fin d)) :
    1 ≤ secondOrderComparisonScaleA G r T τ x v := by
  have hecc1 : (1 : ℝ) ≤ (G.ecc r : ℝ) := by exact_mod_cast Digraph.IsRootedAt.one_le_ecc hroot
  have h1 : 0 ≤ ((G.ecc r : ℝ) - 1) * T + (G.ecc r : ℝ) * τ := by nlinarith
  rw [secondOrderComparisonScaleA_def]
  linarith [le_max_left (((G.ecc r : ℝ) - 1) * T + (G.ecc r : ℝ) * τ)
    (τ * initNormBound τ v + initOscBound τ x + initDiamBound τ x +
      2 * initNormBound τ v * epochStep G r T τ)]

theorem secondOrderComparisonScaleA_pos [Nontrivial V] {G : Digraph V} {r : V}
    (hroot : Digraph.IsRootedAt G r) {T τ : ℝ} (hT : 0 ≤ T) (hτ : 0 ≤ τ)
    (x v : V → ℝ → EuclideanSpace ℝ (Fin d)) :
    0 < secondOrderComparisonScaleA G r T τ x v :=
  zero_lt_one.trans_le (one_le_secondOrderComparisonScaleA hroot hT hτ x v)

theorem secondOrderComparisonScaleB_pos (G : Digraph V) (r : V) {T τ : ℝ}
    (hT : 0 ≤ T) (hτ : 0 < τ) (v : V → ℝ → EuclideanSpace ℝ (Fin d)) :
    0 < secondOrderComparisonScaleB G r T τ v := by
  rw [secondOrderComparisonScaleB_def]
  exact mul_pos (epochStep_pos G r hT hτ) (zero_lt_one.trans_le (le_max_left 1 _))

theorem secondOrderComparisonFactor_pos [Nontrivial V] {G : Digraph V} {r : V}
    (hroot : Digraph.IsRootedAt G r) (ψ_tilde : ℝ → ℝ) {T τ β η α_tilde : ℝ}
    (hT : 0 ≤ T) (hτ : 0 < τ) (hα : 0 < α_tilde)
    (x v : V → ℝ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    0 < secondOrderComparisonFactor G r ψ_tilde T τ β η α_tilde x v n := by
  have ha := secondOrderComparisonScaleA_pos hroot hT hτ.le x v
  have hb := secondOrderComparisonScaleB_pos G r hT hτ v
  have hk : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [secondOrderComparisonFactor_def]
  exact div_pos (baseContractionConst_pos G r (radialSupNorm ψ_tilde) T τ hα)
    (Real.rpow_pos_of_pos (by positivity) _)

/-- Polynomial lower bound `Γ̂_n ≤ Γ̃_n` (`\eqref{Gammanhat}`). -/
theorem secondOrderComparisonFactor_le_secondOrderContractionFactor [Nontrivial V]
    {G : Digraph V} {r : V} (hroot : Digraph.IsRootedAt G r)
    {τ : ℝ} {τ_d : V → V → ℝ → ℝ} (hτ : IsBoundedDelayFamily τ τ_d)
    {ψ_tilde : ℝ → ℝ} (hψ_pos : ∀ s ≥ 0, 0 < ψ_tilde s)
    (_hψ_bdd : ∃ M, ∀ s ≥ 0, |ψ_tilde s| ≤ M) (hψ_cont : ContinuousOn ψ_tilde (Set.Ici 0))
    {η : ℝ} (hη : 0 ≤ η) (hψ_low : ∀ s ≥ 0, 1 / (1 + s) ^ η ≤ ψ_tilde s)
    {α : V → V → ℝ → ℝ} (hα_bdd : IsBoundedWeightFamily α)
    {β T α_tilde : ℝ} (hPE : IsPersistentlyExcited G α β T α_tilde)
    {x₀ v₀ x v : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsSecondOrderAlignmentSol G α ψ_tilde τ τ_d x₀ v₀ x v) (n : ℕ) :
    secondOrderComparisonFactor G r ψ_tilde T τ β η α_tilde x v n ≤
      secondOrderContractionFactor G r ψ_tilde T τ β α_tilde x v n := by
  have hT := hPE.horizon_pos
  have hτ_pos := hτ.delay_pos
  have hβ := hPE.beta_nonneg
  have hS_pos := epochStep_pos G r hT.le hτ_pos
  have ha_pos := secondOrderComparisonScaleA_pos hroot hT.le hτ_pos.le x v
  have hb_pos := secondOrderComparisonScaleB_pos G r hT.le hτ_pos v
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  let a := secondOrderComparisonScaleA G r T τ x v
  let b := secondOrderComparisonScaleB G r T τ v
  have hab_pos : 0 < a + b * (n : ℝ) := by positivity
  have hC0_nn := initNormBound_nonneg hτ_pos.le
    fun k ↦ (hsol.continuousOn_vel k).mono fun _ hs ↦ hs.1
  have hM0_nn := initOscBound_nonneg hτ_pos.le
    fun k ↦ (hsol.continuousOn_pos k).mono fun _ hs ↦ hs.1
  have hD0_nn := initDiamBound_nonneg hτ_pos.le
    fun k ↦ (hsol.continuousOn_pos k).mono fun _ hs ↦ hs.1
  have hden1_pos : 0 < 1 + (n : ℝ) * epochStep G r T τ + ((G.ecc r : ℝ) - 1) * T +
      (G.ecc r : ℝ) * τ := by
    have hecc1 : (1 : ℝ) ≤ (G.ecc r : ℝ) := by exact_mod_cast Digraph.IsRootedAt.one_le_ecc hroot
    nlinarith
  have hden1_le : 1 + (n : ℝ) * epochStep G r T τ + ((G.ecc r : ℝ) - 1) * T +
      (G.ecc r : ℝ) * τ ≤ a + b * (n : ℝ) := by
    have h1 : ((G.ecc r : ℝ) - 1) * T + (G.ecc r : ℝ) * τ ≤ a - 1 := by
      dsimp [a]
      rw [secondOrderComparisonScaleA_def]
      linarith [le_max_left (((G.ecc r : ℝ) - 1) * T + (G.ecc r : ℝ) * τ)
        (τ * initNormBound τ v + initOscBound τ x + initDiamBound τ x +
          2 * initNormBound τ v * epochStep G r T τ)]
    have h2 : (n : ℝ) * epochStep G r T τ ≤ b * (n : ℝ) := by
      dsimp [b]
      rw [secondOrderComparisonScaleB_def]
      have hm1 : (1 : ℝ) ≤ max 1 (2 * initNormBound τ v) := le_max_left 1 _
      calc
        (n : ℝ) * epochStep G r T τ = (epochStep G r T τ * 1) * (n : ℝ) := by ring
        _ ≤ (epochStep G r T τ * max 1 (2 * initNormBound τ v)) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hm1 hS_pos.le) hn_nn
    linarith
  have hψ_nn : ∀ s ≥ 0, 0 ≤ ψ_tilde s := fun s hs ↦ (hψ_pos s hs).le
  have ht1_nn : 0 ≤ epochRight G r T τ (n + 1) := epochRight_nonneg G r hT.le hτ_pos (n + 1)
  have harg_nn := secondOrderArgBound_nonneg hτ_pos.le hsol.continuousOn_pos
    hsol.continuousOn_vel (by linarith : -τ ≤ epochRight G r T τ (n + 1))
  have harg_le : 1 + secondOrderArgBound τ x v (epochRight G r T τ (n + 1)) ≤ a + b * (n : ℝ) := by
    have hmax := maxPosDiam_le_initDiamBound_add_mul hτ hψ_nn hψ_cont hα_bdd hsol ht1_nn
    have hrt : epochRight G r T τ (n + 1) = ((n : ℝ) + 1) * epochStep G r T τ := by
      rw [epochRight_def]
      push_cast
      ring
    have h1 : τ * initNormBound τ v + initOscBound τ x + initDiamBound τ x +
        2 * initNormBound τ v * epochStep G r T τ ≤ a - 1 := by
      dsimp [a]
      rw [secondOrderComparisonScaleA_def]
      linarith [le_max_right (((G.ecc r : ℝ) - 1) * T + (G.ecc r : ℝ) * τ)
        (τ * initNormBound τ v + initOscBound τ x + initDiamBound τ x +
          2 * initNormBound τ v * epochStep G r T τ)]
    have h2 : 2 * initNormBound τ v * epochStep G r T τ * (n : ℝ) ≤ b * (n : ℝ) := by
      dsimp [b]
      rw [secondOrderComparisonScaleB_def]
      have hm2 : 2 * initNormBound τ v ≤ max 1 (2 * initNormBound τ v) := le_max_right 1 _
      calc
        2 * initNormBound τ v * epochStep G r T τ * (n : ℝ)
          = (epochStep G r T τ * (2 * initNormBound τ v)) * (n : ℝ) := by ring
        _ ≤ (epochStep G r T τ * max 1 (2 * initNormBound τ v)) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hm2 hS_pos.le) hn_nn
    rw [secondOrderArgBound_def]
    have hmax' : maxPosDiam τ x (epochRight G r T τ (n + 1)) ≤
        initDiamBound τ x + 2 * initNormBound τ v * (((n : ℝ) + 1) * epochStep G r T τ) := by
      rw [← hrt]
      exact hmax
    linarith [show 2 * initNormBound τ v * (((n : ℝ) + 1) * epochStep G r T τ) =
      2 * initNormBound τ v * epochStep G r T τ +
        2 * initNormBound τ v * epochStep G r T τ * (n : ℝ) by ring]
  have hphi_low :
      1 / (a + b * (n : ℝ)) ^ η ≤
        secondOrderAuxPhi ψ_tilde τ x v (epochRight G r T τ (n + 1)) := by
    rw [secondOrderAuxPhi_def]
    refine (div_le_div_of_nonneg_left zero_le_one
      (Real.rpow_pos_of_pos (by linarith) η)
      (Real.rpow_le_rpow (by linarith) harg_le hη)).trans ?_
    exact one_div_one_add_rpow_le_minInfluencePrefix hψ_cont hη hψ_low harg_nn
  have hquot_le :
      1 / (a + b * (n : ℝ)) ^ (η + β) ≤
        secondOrderAuxPhi ψ_tilde τ x v (epochRight G r T τ (n + 1)) /
          (1 + (n : ℝ) * epochStep G r T τ + ((G.ecc r : ℝ) - 1) * T +
            (G.ecc r : ℝ) * τ) ^ β := by
    have hβ_le :
        (1 + (n : ℝ) * epochStep G r T τ + ((G.ecc r : ℝ) - 1) * T +
          (G.ecc r : ℝ) * τ) ^ β ≤ (a + b * (n : ℝ)) ^ β :=
      Real.rpow_le_rpow hden1_pos.le hden1_le hβ
    calc
      1 / (a + b * (n : ℝ)) ^ (η + β)
        = (1 / (a + b * (n : ℝ)) ^ η) / (a + b * (n : ℝ)) ^ β := by
            rw [Real.rpow_add hab_pos, div_div]
      _ ≤ secondOrderAuxPhi ψ_tilde τ x v (epochRight G r T τ (n + 1)) /
            (a + b * (n : ℝ)) ^ β :=
            div_le_div_of_nonneg_right hphi_low (Real.rpow_nonneg hab_pos.le β)
      _ ≤ secondOrderAuxPhi ψ_tilde τ x v (epochRight G r T τ (n + 1)) /
            (1 + (n : ℝ) * epochStep G r T τ + ((G.ecc r : ℝ) - 1) * T +
              (G.ecc r : ℝ) * τ) ^ β :=
            div_le_div_of_nonneg_left
              (secondOrderAuxPhi_pos hψ_pos hψ_cont hτ_pos.le hsol.continuousOn_pos
                hsol.continuousOn_vel (by linarith)).le
              (Real.rpow_pos_of_pos hden1_pos β) hβ_le
  have hpow_le :
      1 / (a + b * (n : ℝ)) ^ ((η + β) * (G.ecc r : ℝ)) ≤
        (secondOrderAuxPhi ψ_tilde τ x v (epochRight G r T τ (n + 1)) /
          (1 + (n : ℝ) * epochStep G r T τ + ((G.ecc r : ℝ) - 1) * T +
            (G.ecc r : ℝ) * τ) ^ β) ^ G.ecc r := by
    have hpow := pow_le_pow_left₀ (by positivity) hquot_le (G.ecc r)
    rw [one_div, inv_pow, ← Real.rpow_natCast ((a + b * (n : ℝ)) ^ (η + β)) (G.ecc r),
      ← Real.rpow_mul hab_pos.le, ← one_div] at hpow
    exact hpow
  rw [secondOrderComparisonFactor_def, secondOrderContractionFactor_eq_baseContractionConst_mul,
    div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left hpow_le
    (baseContractionConst_pos G r (radialSupNorm ψ_tilde) T τ hPE.alpha_tilde_pos).le

theorem secondOrderComparisonFactor_mem_Ioo [Nontrivial V]
    {G : Digraph V} {r : V} (hroot : Digraph.IsRootedAt G r)
    {τ : ℝ} {τ_d : V → V → ℝ → ℝ} (hτ : IsBoundedDelayFamily τ τ_d)
    {ψ_tilde : ℝ → ℝ} (hψ_pos : ∀ s ≥ 0, 0 < ψ_tilde s)
    (hψ_bdd : ∃ M, ∀ s ≥ 0, |ψ_tilde s| ≤ M) (hψ_cont : ContinuousOn ψ_tilde (Set.Ici 0))
    {η : ℝ} (hη : 0 ≤ η) (hψ_low : ∀ s ≥ 0, 1 / (1 + s) ^ η ≤ ψ_tilde s)
    {α : V → V → ℝ → ℝ} (hα_bdd : IsBoundedWeightFamily α)
    {β T α_tilde : ℝ} (hPE : IsPersistentlyExcited G α β T α_tilde)
    {x₀ v₀ x v : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsSecondOrderAlignmentSol G α ψ_tilde τ τ_d x₀ v₀ x v) (n : ℕ) :
    secondOrderComparisonFactor G r ψ_tilde T τ β η α_tilde x v n ∈ Set.Ioo (0 : ℝ) 1 := by
  refine ⟨secondOrderComparisonFactor_pos hroot ψ_tilde hPE.horizon_pos.le hτ.delay_pos
    hPE.alpha_tilde_pos x v n, ?_⟩
  exact (secondOrderComparisonFactor_le_secondOrderContractionFactor hroot hτ hψ_pos hψ_bdd
    hψ_cont hη hψ_low hα_bdd hPE hsol n).trans_lt
    (secondOrderContractionFactor_mem_Ioo hroot hα_bdd hPE hτ.delay_pos hψ_pos hψ_bdd hψ_cont
      hsol.continuousOn_pos hsol.continuousOn_vel n).2

/-- One-step velocity diameter contraction using `Γ̂_n` (`\eqref{F_neqnuova}`). -/
theorem secondOrder_epochGenDiam_succ_le_one_sub_comparisonFactor [Nontrivial V]
    {G : Digraph V} {r : V} (hroot : Digraph.IsRootedAt G r)
    {τ : ℝ} {τ_d : V → V → ℝ → ℝ} (hτ : IsBoundedDelayFamily τ τ_d)
    {ψ_tilde : ℝ → ℝ} (hψ_pos : ∀ s ≥ 0, 0 < ψ_tilde s)
    (hψ_bdd : ∃ M, ∀ s ≥ 0, |ψ_tilde s| ≤ M) (hψ_cont : ContinuousOn ψ_tilde (Set.Ici 0))
    {η : ℝ} (hη : 0 ≤ η) (hψ_low : ∀ s ≥ 0, 1 / (1 + s) ^ η ≤ ψ_tilde s)
    {α : V → V → ℝ → ℝ} (hα_bdd : IsBoundedWeightFamily α)
    {β T α_tilde : ℝ} (hPE : IsPersistentlyExcited G α β T α_tilde)
    {x₀ v₀ x v : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsSecondOrderAlignmentSol G α ψ_tilde τ τ_d x₀ v₀ x v) (n : ℕ) :
    epochGenDiam G r T τ (n + 1) v ≤
      (1 - secondOrderComparisonFactor G r ψ_tilde T τ β η α_tilde x v n) *
        epochGenDiam G r T τ n v := by
  have hstep := secondOrder_epochGenDiam_succ_le_one_sub_mul hroot hτ hψ_pos hψ_bdd hψ_cont
    hα_bdd hPE hsol n
  have hle := secondOrderComparisonFactor_le_secondOrderContractionFactor hroot hτ hψ_pos hψ_bdd
    hψ_cont hη hψ_low hα_bdd hPE hsol n
  have hFn_nn : 0 ≤ epochGenDiam G r T τ n v := by
    rw [epochGenDiam_def]
    exact windowGenDiam_nonneg
      (epochLeft_le_epochRight G r T hτ.delay_pos.le n)
      fun k ↦ (hsol.continuousOn_vel k).mono fun _ hs ↦ by
        rw [Set.mem_Ici]
        linarith [hs.1, epochLeft_def G r T τ n,
          epochRight_nonneg G r hPE.horizon_pos.le hτ.delay_pos n]
  exact hstep.trans (mul_le_mul_of_nonneg_right (by linarith) hFn_nn)

end ComparisonScale

/-! ### 2. Velocity decay, integrability of `d_V`, and Theorem `4.1` -/

section SecondOrderFlockingMain

variable {V : Type*} [Fintype V] [Nontrivial V] {d : ℕ}
  {G : Digraph V} {r : V} (hroot : Digraph.IsRootedAt G r)
  {τ : ℝ} {τ_d : V → V → ℝ → ℝ} (hτ : IsBoundedDelayFamily τ τ_d)
  {ψ_tilde : ℝ → ℝ} (hψ_pos : ∀ s ≥ 0, 0 < ψ_tilde s)
  (hψ_bdd : ∃ M, ∀ s ≥ 0, |ψ_tilde s| ≤ M) (hψ_cont : ContinuousOn ψ_tilde (Set.Ici 0))
  {η : ℝ} (hη : 0 ≤ η) (hψ_low : ∀ s ≥ 0, 1 / (1 + s) ^ η ≤ ψ_tilde s)
  {α : V → V → ℝ → ℝ} (hα_bdd : IsBoundedWeightFamily α)
  {β T α_tilde : ℝ} (hPE : IsPersistentlyExcited G α β T α_tilde)
  {x₀ v₀ x v : V → ℝ → EuclideanSpace ℝ (Fin d)}
  (hsol : IsSecondOrderAlignmentSol G α ψ_tilde τ τ_d x₀ v₀ x v)

include hroot hτ hψ_pos hψ_bdd hψ_cont hη hψ_low hα_bdd hPE hsol

/-- Logarithmic-product upper bound on the velocity diameter (`\eqref{decadimento}`). -/
theorem secondOrder_velDiam_le_exp_sum_log_comparison (n : ℕ) {t : ℝ}
    (ht : epochLeft G r T τ n ≤ t) :
    solDiam v t ≤
      Real.exp (∑ k ∈ Finset.range n,
        Real.log (1 - secondOrderComparisonFactor G r ψ_tilde T τ β η α_tilde x v k)) *
        epochGenDiam G r T τ 0 v := by
  have hψ_nn : ∀ s ≥ 0, 0 ≤ ψ_tilde s := fun s hs ↦ (hψ_pos s hs).le
  exact solDiam_le_exp_sum_log_mul hsol.velocitySol hτ.delay_pos
    (fun i' j' _ hξ ↦ hτ.mem_Icc i' j' hξ)
    (fun i' j' T₁ _ ↦
      (integrableOn_secondOrderCommRate hα_bdd hτ hψ_cont
        hsol.continuousOn_pos i' j' T₁).const_mul _)
    (fun i' j' ↦ by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.Ioi_subset_Ici_self
        (hα_bdd.ae_mem_Icc_Ici i' j')] with s hs
      rw [mul_nonneg_iff]
      left
      refine ⟨Digraph.adjIndicator_nonneg G i' j', ?_⟩
      rw [secondOrderCommRate_def]
      have hN : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := card_sub_one_pos_flock
      exact mul_nonneg (mul_nonneg (one_div_nonneg.mpr hN.le) hs.1)
        (hψ_nn _ (norm_nonneg _)))
    G r hPE.horizon_pos.le
    (secondOrderComparisonFactor G r ψ_tilde T τ β η α_tilde x v) n
    (fun k _ ↦ secondOrder_epochGenDiam_succ_le_one_sub_comparisonFactor hroot hτ hψ_pos hψ_bdd
      hψ_cont hη hψ_low hα_bdd hPE hsol k)
    (fun k _ ↦ secondOrderComparisonFactor_mem_Ioo hroot hτ hψ_pos hψ_bdd hψ_cont hη hψ_low
      hα_bdd hPE hsol k) ht

/-- Velocity diameter convergence `d_V(t) → 0` as `t → +∞` when `(η + β) * γ_r ≤ 1`. -/
theorem tendsto_secondOrder_velDiam_zero (h_exp : (η + β) * (G.ecc r : ℝ) ≤ 1) :
    Tendsto (solDiam v) atTop (nhds 0) := by
  have hT := hPE.horizon_pos
  have hτ_pos := hτ.delay_pos
  have hF0_nn : 0 ≤ epochGenDiam G r T τ 0 v := by
    rw [epochGenDiam_zero]
    exact windowGenDiam_nonneg (by linarith)
      fun k ↦ (hsol.continuousOn_vel k).mono fun _ hs ↦ hs.1
  have hseq :
      Tendsto (fun n : ℕ ↦
        Real.exp (∑ k ∈ Finset.range n,
          Real.log (1 - secondOrderComparisonFactor G r ψ_tilde T τ β η α_tilde x v k)) *
          epochGenDiam G r T τ 0 v) atTop (nhds 0) := by
    have hlim := tendsto_exp_sum_log_one_sub_zero
      (secondOrderComparisonScaleA_pos hroot hT.le hτ_pos.le x v)
      (secondOrderComparisonScaleB_pos G r hT.le hτ_pos v)
      (baseContractionConst_pos G r (radialSupNorm ψ_tilde) T τ hPE.alpha_tilde_pos)
      (mul_nonneg (add_nonneg hη hPE.beta_nonneg) (Nat.cast_nonneg _))
      h_exp
      (secondOrderComparisonFactor_mem_Ioo hroot hτ hψ_pos hψ_bdd hψ_cont hη hψ_low hα_bdd hPE hsol)
      (fun _ ↦ le_rfl)
    simpa using hlim.mul_const (epochGenDiam G r T τ 0 v)
  rw [Metric.tendsto_atTop] at hseq ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hseq ε hε
  refine ⟨epochLeft G r T τ N, fun t ht ↦ ?_⟩
  have hd_nn : 0 ≤ solDiam v t := solDiam_nonneg v t
  have hbound := secondOrder_velDiam_le_exp_sum_log_comparison hroot hτ hψ_pos hψ_bdd hψ_cont
    hη hψ_low hα_bdd hPE hsol N ht
  have hN_spec := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hF0_nn)] at hN_spec
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hd_nn]
  exact hbound.trans_lt hN_spec

/-- Stretched-exponential upper bound on the velocity diameter (`\eqref{decadimento2}`). -/
theorem secondOrder_velDiam_le_stretched_exp (h_exp : (η + β) * (G.ecc r : ℝ) < 1)
    (n : ℕ) {t : ℝ} (ht : epochLeft G r T τ n ≤ t) :
    solDiam v t ≤
      Real.exp (-(baseContractionConst G r (radialSupNorm ψ_tilde) T τ α_tilde /
          (secondOrderComparisonScaleB G r T τ v * (1 - (η + β) * (G.ecc r : ℝ)))) *
        (secondOrderComparisonScaleA G r T τ x v +
          secondOrderComparisonScaleB G r T τ v * (n : ℝ)) ^ (1 - (η + β) * (G.ecc r : ℝ))) *
      (Real.exp ((baseContractionConst G r (radialSupNorm ψ_tilde) T τ α_tilde /
          (secondOrderComparisonScaleB G r T τ v * (1 - (η + β) * (G.ecc r : ℝ)))) *
        (secondOrderComparisonScaleA G r T τ x v) ^ (1 - (η + β) * (G.ecc r : ℝ))) *
        epochGenDiam G r T τ 0 v) := by
  have hT := hPE.horizon_pos
  have hτ_pos := hτ.delay_pos
  have ha_pos := secondOrderComparisonScaleA_pos hroot hT.le hτ_pos.le x v
  have hb_pos := secondOrderComparisonScaleB_pos G r hT.le hτ_pos v
  have hC_pos := baseContractionConst_pos G r (radialSupNorm ψ_tilde) T τ hPE.alpha_tilde_pos
  have hq0 : 0 ≤ (η + β) * (G.ecc r : ℝ) :=
    mul_nonneg (add_nonneg hη hPE.beta_nonneg) (Nat.cast_nonneg _)
  have hF0_nn : 0 ≤ epochGenDiam G r T τ 0 v := by
    rw [epochGenDiam_zero]
    exact windowGenDiam_nonneg (by linarith)
      fun k ↦ (hsol.continuousOn_vel k).mono fun _ hs ↦ hs.1
  have hlog := secondOrder_velDiam_le_exp_sum_log_comparison hroot hτ hψ_pos hψ_bdd hψ_cont
    hη hψ_low hα_bdd hPE hsol n ht
  have hexp_neg := exp_sum_log_one_sub_le_exp_neg_sum (n := n)
    fun k _ ↦ secondOrderComparisonFactor_mem_Ioo hroot hτ hψ_pos hψ_bdd hψ_cont hη hψ_low
      hα_bdd hPE hsol k
  have hsum_ge := sum_div_affine_rpow_ge ha_pos hb_pos hC_pos.le hq0 h_exp n
  have hexp_bound :
      Real.exp (-∑ k ∈ Finset.range n,
        secondOrderComparisonFactor G r ψ_tilde T τ β η α_tilde x v k) ≤
        Real.exp (-(baseContractionConst G r (radialSupNorm ψ_tilde) T τ α_tilde /
            (secondOrderComparisonScaleB G r T τ v * (1 - (η + β) * (G.ecc r : ℝ)))) *
          (secondOrderComparisonScaleA G r T τ x v +
            secondOrderComparisonScaleB G r T τ v * (n : ℝ)) ^ (1 - (η + β) * (G.ecc r : ℝ))) *
        Real.exp ((baseContractionConst G r (radialSupNorm ψ_tilde) T τ α_tilde /
            (secondOrderComparisonScaleB G r T τ v * (1 - (η + β) * (G.ecc r : ℝ)))) *
          (secondOrderComparisonScaleA G r T τ x v) ^ (1 - (η + β) * (G.ecc r : ℝ))) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have hsum_eq :
        ∑ k ∈ Finset.range n, secondOrderComparisonFactor G r ψ_tilde T τ β η α_tilde x v k =
          ∑ k ∈ Finset.range n,
            baseContractionConst G r (radialSupNorm ψ_tilde) T τ α_tilde /
              (secondOrderComparisonScaleA G r T τ x v +
                secondOrderComparisonScaleB G r T τ v * (k : ℝ)) ^ ((η + β) * (G.ecc r : ℝ)) :=
      rfl
    rw [hsum_eq]
    linarith
  calc
    solDiam v t
      ≤ Real.exp (∑ k ∈ Finset.range n,
          Real.log (1 - secondOrderComparisonFactor G r ψ_tilde T τ β η α_tilde x v k)) *
          epochGenDiam G r T τ 0 v := hlog
    _ ≤ Real.exp (-∑ k ∈ Finset.range n,
          secondOrderComparisonFactor G r ψ_tilde T τ β η α_tilde x v k) *
          epochGenDiam G r T τ 0 v := mul_le_mul_of_nonneg_right hexp_neg hF0_nn
    _ ≤ _ := by
          have := mul_le_mul_of_nonneg_right hexp_bound hF0_nn
          linarith [show (Real.exp (-(baseContractionConst G r (radialSupNorm ψ_tilde) T τ α_tilde /
              (secondOrderComparisonScaleB G r T τ v * (1 - (η + β) * (G.ecc r : ℝ)))) *
            (secondOrderComparisonScaleA G r T τ x v +
              secondOrderComparisonScaleB G r T τ v * (n : ℝ)) ^ (1 - (η + β) * (G.ecc r : ℝ))) *
            Real.exp ((baseContractionConst G r (radialSupNorm ψ_tilde) T τ α_tilde /
              (secondOrderComparisonScaleB G r T τ v * (1 - (η + β) * (G.ecc r : ℝ)))) *
            (secondOrderComparisonScaleA G r T τ x v) ^ (1 - (η + β) * (G.ecc r : ℝ)))) *
            epochGenDiam G r T τ 0 v =
            Real.exp (-(baseContractionConst G r (radialSupNorm ψ_tilde) T τ α_tilde /
              (secondOrderComparisonScaleB G r T τ v * (1 - (η + β) * (G.ecc r : ℝ)))) *
            (secondOrderComparisonScaleA G r T τ x v +
              secondOrderComparisonScaleB G r T τ v * (n : ℝ)) ^ (1 - (η + β) * (G.ecc r : ℝ))) *
            (Real.exp ((baseContractionConst G r (radialSupNorm ψ_tilde) T τ α_tilde /
              (secondOrderComparisonScaleB G r T τ v * (1 - (η + β) * (G.ecc r : ℝ)))) *
            (secondOrderComparisonScaleA G r T τ x v) ^ (1 - (η + β) * (G.ecc r : ℝ))) *
            epochGenDiam G r T τ 0 v) by ring]

/-- Uniform finite-integral bound on `solDiam v` over `[0, T₁]` for all `T₁ ≥ 0`
(`\eqref{stimaint}`). -/
theorem secondOrder_integral_velDiam_le (h_exp : (η + β) * (G.ecc r : ℝ) < 1) :
    ∃ I_V : ℝ, 0 ≤ I_V ∧ ∀ T₁ ≥ 0, (∫ t in 0..T₁, solDiam v t) ≤ I_V := by
  have hT := hPE.horizon_pos
  have hτ_pos := hτ.delay_pos
  have hS_pos := epochStep_pos G r hT.le hτ_pos
  have ha_pos := secondOrderComparisonScaleA_pos hroot hT.le hτ_pos.le x v
  have hb_pos := secondOrderComparisonScaleB_pos G r hT.le hτ_pos v
  have hC_pos := baseContractionConst_pos G r (radialSupNorm ψ_tilde) T τ hPE.alpha_tilde_pos
  have hr_pos : 0 < 1 - (η + β) * (G.ecc r : ℝ) := sub_pos.mpr h_exp
  have hF0_nn : 0 ≤ epochGenDiam G r T τ 0 v := by
    rw [epochGenDiam_zero]
    exact windowGenDiam_nonneg (by linarith)
      fun k ↦ (hsol.continuousOn_vel k).mono fun _ hs ↦ hs.1
  let c : ℝ := baseContractionConst G r (radialSupNorm ψ_tilde) T τ α_tilde /
    (secondOrderComparisonScaleB G r T τ v * (1 - (η + β) * (G.ecc r : ℝ)))
  have hc_pos : 0 < c := div_pos hC_pos (mul_pos hb_pos hr_pos)
  let A_const : ℝ := Real.exp (c * (secondOrderComparisonScaleA G r T τ x v) ^
    (1 - (η + β) * (G.ecc r : ℝ))) * epochGenDiam G r T τ 0 v
  have hA_nn : 0 ≤ A_const := mul_nonneg (Real.exp_pos _).le hF0_nn
  have hsumm := summable_exp_neg_mul_affine_rpow ha_pos hb_pos hc_pos hr_pos
  let S_tail : ℝ := ∑' n : ℕ, Real.exp (-c * (secondOrderComparisonScaleA G r T τ x v +
    secondOrderComparisonScaleB G r T τ v * (n : ℝ)) ^ (1 - (η + β) * (G.ecc r : ℝ)))
  have hStail_nn : 0 ≤ S_tail := tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  let I_V : ℝ := epochStep G r T τ * epochGenDiam G r T τ 0 v +
    epochStep G r T τ * A_const * S_tail
  refine ⟨I_V, by positivity, fun T₁ hT₁ ↦ ?_⟩
  let M : ℕ := ⌊T₁ / epochStep G r T τ⌋₊ + 1
  have hT₁_le_M : T₁ ≤ (M : ℝ) * epochStep G r T τ := by
    have hlt : T₁ / epochStep G r T τ < (M : ℝ) := by
      dsimp [M]
      push_cast
      exact Nat.lt_floor_add_one _
    exact ((div_lt_iff₀ hS_pos).mp hlt).le
  have hleft_step : ∀ m : ℕ,
      epochLeft G r T τ (m + 1) = ((m : ℝ) + 1) * epochStep G r T τ - τ := by
    intro m
    simp only [epochLeft_def, epochRight_def, epochStep_def]
    push_cast
    ring
  have hl1_eq : epochLeft G r T τ 1 = (G.ecc r : ℝ) * (T + τ) := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, hleft_step 0, epochStep_def]
    push_cast
    ring
  have hl1_nn : 0 ≤ epochLeft G r T τ 1 := by
    rw [hl1_eq]
    positivity
  have hleft_nn : ∀ m : ℕ, 0 ≤ epochLeft G r T τ (m + 1) := by
    intro m
    have hl0 : 0 ≤ epochStep G r T τ - τ := by
      simpa [hleft_step 0] using hl1_nn
    rw [hleft_step m]
    have hmul : 0 ≤ (m : ℝ) * epochStep G r T τ := mul_nonneg (Nat.cast_nonneg m) hS_pos.le
    linarith
  have hM_le_left : (M : ℝ) * epochStep G r T τ ≤ epochLeft G r T τ (M + 1) := by
    have hdiff : epochLeft G r T τ (M + 1) - (M : ℝ) * epochStep G r T τ = epochLeft G r T τ 1 := by
      rw [hleft_step M, show (1 : ℕ) = 0 + 1 from rfl, hleft_step 0]
      ring
    linarith [hl1_nn]
  have hdV_ii : ∀ u w, 0 ≤ u → u ≤ w → IntervalIntegrable (solDiam v) volume u w :=
    fun u w hu huw ↦ intervalIntegrable_Ici (ContinuousOn.solDiam hsol.continuousOn_vel)
      (by linarith) huw
  have hint_mono : (∫ t in 0..T₁, solDiam v t) ≤
      ∫ t in 0..epochLeft G r T τ (M + 1), solDiam v t := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hdV_ii 0 T₁ le_rfl hT₁)
      (hdV_ii T₁ (epochLeft G r T τ (M + 1)) hT₁ (hT₁_le_M.trans hM_le_left))
    have htail_nn : 0 ≤ ∫ t in T₁..epochLeft G r T τ (M + 1), solDiam v t :=
      intervalIntegral.integral_nonneg (hT₁_le_M.trans hM_le_left) fun s _ ↦ solDiam_nonneg v s
    linarith
  have hsplit0 :
      (∫ t in 0..epochLeft G r T τ (M + 1), solDiam v t) =
        (∫ t in 0..epochLeft G r T τ 1, solDiam v t) +
          ∑ k ∈ Finset.range M,
            ∫ t in epochLeft G r T τ (k + 1)..epochLeft G r T τ (k + 2), solDiam v t := by
    have h1 :
        (∫ t in 0..epochLeft G r T τ (M + 1), solDiam v t) =
          (∫ t in 0..epochLeft G r T τ 1, solDiam v t) +
            ∫ t in epochLeft G r T τ 1..epochLeft G r T τ (M + 1), solDiam v t := by
      refine (intervalIntegral.integral_add_adjacent_intervals
        (hdV_ii 0 (epochLeft G r T τ 1) le_rfl hl1_nn)
        (hdV_ii (epochLeft G r T τ 1) (epochLeft G r T τ (M + 1)) hl1_nn ?_)).symm
      have hdiff : epochLeft G r T τ (M + 1) - epochLeft G r T τ 1 =
          (M : ℝ) * epochStep G r T τ := by
        rw [show (1 : ℕ) = 0 + 1 from rfl, hleft_step 0, hleft_step M]
        ring
      have hmul : 0 ≤ (M : ℝ) * epochStep G r T τ := mul_nonneg (Nat.cast_nonneg M) hS_pos.le
      linarith
    rw [h1]
    congr 1
    have hsum_adj := intervalIntegral.sum_integral_adjacent_intervals
      (f := solDiam v) (a := fun k ↦ epochLeft G r T τ (k + 1)) (n := M)
      fun k _ ↦ hdV_ii (epochLeft G r T τ (k + 1)) (epochLeft G r T τ (k + 2))
        (hleft_nn k)
        (by
          rw [hleft_step k, hleft_step (k + 1)]
          push_cast
          linarith [hS_pos])
    exact hsum_adj.symm
  have hhead : (∫ t in 0..epochLeft G r T τ 1, solDiam v t) ≤
      epochStep G r T τ * epochGenDiam G r T τ 0 v := by
    have hconst :
        (∫ _ in 0..epochLeft G r T τ 1, epochGenDiam G r T τ 0 v) =
          epochLeft G r T τ 1 * epochGenDiam G r T τ 0 v := by simp
    have hmono := intervalIntegral.integral_mono_on hl1_nn
      (hdV_ii 0 (epochLeft G r T τ 1) le_rfl hl1_nn) intervalIntegrable_const
      fun s hs ↦ secondOrder_velDiam_le_epochGenDiam hτ (fun s hs ↦ (hψ_pos s hs).le) hψ_cont
        hα_bdd hsol r hT.le 0
        (by simp only [epochLeft_def, epochRight_def]; push_cast; linarith [hs.1, hτ_pos])
    rw [hconst] at hmono
    have hl1_le : epochLeft G r T τ 1 ≤ epochStep G r T τ := by
      rw [show (1 : ℕ) = 0 + 1 from rfl, hleft_step 0]
      push_cast
      linarith [hτ_pos]
    exact hmono.trans (mul_le_mul_of_nonneg_right hl1_le hF0_nn)
  have hterm : ∀ k : ℕ,
      (∫ t in epochLeft G r T τ (k + 1)..epochLeft G r T τ (k + 2), solDiam v t) ≤
        epochStep G r T τ * A_const *
          Real.exp (-c * (secondOrderComparisonScaleA G r T τ x v +
            secondOrderComparisonScaleB G r T τ v * ((k + 1 : ℕ) : ℝ)) ^
            (1 - (η + β) * (G.ecc r : ℝ))) := by
    intro k
    have ha_nn : 0 ≤ epochLeft G r T τ (k + 1) := hleft_nn k
    have hab : epochLeft G r T τ (k + 1) ≤ epochLeft G r T τ (k + 2) := by
      rw [hleft_step k, hleft_step (k + 1)]; push_cast; linarith [hS_pos]
    have hlen : epochLeft G r T τ (k + 2) - epochLeft G r T τ (k + 1) = epochStep G r T τ := by
      rw [hleft_step k, hleft_step (k + 1)]; push_cast; ring
    have hmono := intervalIntegral.integral_mono_on hab
      (hdV_ii _ _ ha_nn hab) intervalIntegrable_const
      fun s hs ↦ secondOrder_velDiam_le_stretched_exp hroot hτ hψ_pos hψ_bdd hψ_cont hη
        hψ_low hα_bdd hPE hsol h_exp (k + 1) hs.1
    rw [intervalIntegral.integral_const, hlen, smul_eq_mul] at hmono
    exact hmono.trans_eq (by dsimp [c, A_const]; ring)
  have hsum_le :
      (∑ k ∈ Finset.range M,
        ∫ t in epochLeft G r T τ (k + 1)..epochLeft G r T τ (k + 2), solDiam v t) ≤
        epochStep G r T τ * A_const * S_tail := by
    calc
      (∑ k ∈ Finset.range M,
          ∫ t in epochLeft G r T τ (k + 1)..epochLeft G r T τ (k + 2), solDiam v t)
        ≤ ∑ k ∈ Finset.range M,
            epochStep G r T τ * A_const *
              Real.exp (-c * (secondOrderComparisonScaleA G r T τ x v +
                secondOrderComparisonScaleB G r T τ v * ((k + 1 : ℕ) : ℝ)) ^
                (1 - (η + β) * (G.ecc r : ℝ))) :=
            Finset.sum_le_sum fun k _ ↦ hterm k
      _ ≤ ∑ k ∈ Finset.range (M + 1),
            epochStep G r T τ * A_const *
              Real.exp (-c * (secondOrderComparisonScaleA G r T τ x v +
                secondOrderComparisonScaleB G r T τ v * (k : ℝ)) ^
                (1 - (η + β) * (G.ecc r : ℝ))) := by
            have h0_nn : (0 : ℝ) ≤ epochStep G r T τ * A_const *
                Real.exp (-c * (secondOrderComparisonScaleA G r T τ x v +
                  secondOrderComparisonScaleB G r T τ v * ((0 : ℕ) : ℝ)) ^
                  (1 - (η + β) * (G.ecc r : ℝ))) := by positivity
            have hsplit_sum :
                (∑ k ∈ Finset.range (M + 1),
                  epochStep G r T τ * A_const *
                    Real.exp (-c * (secondOrderComparisonScaleA G r T τ x v +
                      secondOrderComparisonScaleB G r T τ v * (k : ℝ)) ^
                      (1 - (η + β) * (G.ecc r : ℝ)))) =
                (∑ k ∈ Finset.range M,
                  epochStep G r T τ * A_const *
                    Real.exp (-c * (secondOrderComparisonScaleA G r T τ x v +
                      secondOrderComparisonScaleB G r T τ v * ((k + 1 : ℕ) : ℝ)) ^
                      (1 - (η + β) * (G.ecc r : ℝ)))) +
                epochStep G r T τ * A_const *
                  Real.exp (-c * (secondOrderComparisonScaleA G r T τ x v +
                    secondOrderComparisonScaleB G r T τ v * ((0 : ℕ) : ℝ)) ^
                    (1 - (η + β) * (G.ecc r : ℝ))) :=
              Finset.sum_range_succ' _ M
            linarith
      _ = epochStep G r T τ * A_const *
            ∑ k ∈ Finset.range (M + 1),
              Real.exp (-c * (secondOrderComparisonScaleA G r T τ x v +
                secondOrderComparisonScaleB G r T τ v * (k : ℝ)) ^
                (1 - (η + β) * (G.ecc r : ℝ))) := by rw [← Finset.mul_sum]
      _ ≤ epochStep G r T τ * A_const * S_tail :=
            mul_le_mul_of_nonneg_left
              (hsumm.sum_le_tsum (Finset.range (M + 1)) fun _ _ ↦ (Real.exp_pos _).le)
              (by positivity)
  linarith [hint_mono, hsplit0, hhead, hsum_le]

/-- Global integrability of the velocity diameter `solDiam v` on `[0, +∞)`. -/
theorem secondOrder_integrableOn_velDiam_Ici (h_exp : (η + β) * (G.ecc r : ℝ) < 1) :
    IntegrableOn (solDiam v) (Set.Ici 0) := by
  obtain ⟨I_V, _, hI_V⟩ := secondOrder_integral_velDiam_le hroot hτ hψ_pos hψ_bdd hψ_cont hη
    hψ_low hα_bdd hPE hsol h_exp
  have hIoi : IntegrableOn (solDiam v) (Set.Ioi 0) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded I_V 0
      (fun T₁ : ℝ ↦ (((ContinuousOn.solDiam hsol.continuousOn_vel).mono
        fun _ hx ↦ by rw [Set.mem_Ici]; linarith [hx.1, hτ.delay_nonneg]).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self))
      (tendsto_atTop_mono (fun x : ℝ ↦ le_max_left x 0) tendsto_id) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T₁ hT₁
    rw [max_eq_left hT₁]
    have habs :
        (∫ t in (0 : ℝ)..T₁, ‖solDiam v t‖) = ∫ t in (0 : ℝ)..T₁, solDiam v t := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (solDiam_nonneg v t)]
    rw [habs]
    exact hI_V T₁ hT₁
  exact hIoi.congr_set_ae Ioi_ae_eq_Ici.symm

/-- Uniform position diameter bound `∃ d^* > 0, ∀ t ≥ -τ, d_X(t) ≤ d^*`. -/
theorem secondOrder_posDiam_bdd (h_exp : (η + β) * (G.ecc r : ℝ) < 1) :
    ∃ d_star > 0, ∀ t ≥ -τ, solDiam x t ≤ d_star := by
  obtain ⟨I_V, hI_V_nn, hI_V⟩ := secondOrder_integral_velDiam_le hroot hτ hψ_pos hψ_bdd hψ_cont hη
    hψ_low hα_bdd hPE hsol h_exp
  have hD0_nn := initDiamBound_nonneg hτ.delay_nonneg
    fun k ↦ (hsol.continuousOn_pos k).mono fun _ hs ↦ hs.1
  refine ⟨initDiamBound τ x + I_V + 1, by linarith, fun t ht ↦ ?_⟩
  rcases le_or_gt t 0 with ht0 | ht0
  · linarith [solDiam_le_initDiamBound_of_mem
      (fun k ↦ (hsol.continuousOn_pos k).mono fun _ hs ↦ hs.1) ⟨ht, ht0⟩]
  · have hpos := secondOrder_posDiam_le_add_integral_velDiam hsol hτ.delay_nonneg le_rfl ht0.le
    have h0 := solDiam_le_initDiamBound_of_mem
      (fun k ↦ (hsol.continuousOn_pos k).mono fun _ hs ↦ hs.1)
      ⟨by linarith [hτ.delay_nonneg], le_rfl⟩
    linarith [hI_V t ht0.le]

omit hη in
/-- **Theorem 4.1 (`\label{uf}`, `arXiv:2608.27263v1`): Unconditional asymptotic flocking under
decaying persistent excitation on rooted digraphs.** -/
theorem exhibitsAsymptoticFlocking_of_isRootedAt (hη_pos : 0 < η)
    (h_exp : (η + β) * (G.ecc r : ℝ) < 1) :
    ExhibitsAsymptoticFlocking τ x v := by
  rw [exhibitsAsymptoticFlocking_iff]
  exact ⟨secondOrder_posDiam_bdd hroot hτ hψ_pos hψ_bdd hψ_cont hη_pos.le hψ_low hα_bdd hPE hsol
      h_exp,
    tendsto_secondOrder_velDiam_zero hroot hτ hψ_pos hψ_bdd hψ_cont hη_pos.le hψ_low hα_bdd hPE hsol
      h_exp.le⟩

end SecondOrderFlockingMain

/-! ### 3. Non-equilibrium joint inhabitation witness for `Theorem 4.1` -/

section ConcreteFlockingWitness

private lemma ecc_outStarFinThree_zero' : Digraph.outStarFinThree.ecc 0 = 1 := by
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

private noncomputable def flockUnitVec : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 1

private lemma norm_flockUnitVec : ‖flockUnitVec‖ = 1 := by
  simp [flockUnitVec]

private noncomputable def flockRadialPsi (r : ℝ) : ℝ :=
  1 / (1 + max r 0) ^ ((1 / 4 : ℝ))

private lemma flockRadialPsi_pos (r : ℝ) : 0 < flockRadialPsi r :=
  one_div_pos.mpr (Real.rpow_pos_of_pos (by linarith [le_max_right r 0]) _)

private lemma flockRadialPsi_le_one (r : ℝ) : flockRadialPsi r ≤ 1 := by
  rw [flockRadialPsi, div_le_one (Real.rpow_pos_of_pos (by linarith [le_max_right r 0]) _)]
  exact Real.one_le_rpow (by linarith [le_max_right r 0]) (by norm_num)

private lemma continuous_flockRadialPsi : Continuous flockRadialPsi :=
  continuous_const.div
    ((continuous_const.add (continuous_id'.max continuous_const)).rpow_const
      fun r ↦ .inl (ne_of_gt (by linarith [le_max_right r 0] : 0 < 1 + max r 0)))
    fun r ↦
      (Real.rpow_pos_of_pos (by linarith [le_max_right r 0] : 0 < 1 + max r 0) _).ne'

private noncomputable def flockPosProfile (t : ℝ) : ℝ :=
  1 - Real.exp (-2 * ((25 + max t 0) ^ ((1 / 2 : ℝ)) - 5))

private noncomputable def flockVelProfile (t : ℝ) : ℝ :=
  Real.exp (-2 * ((25 + max t 0) ^ ((1 / 2 : ℝ)) - 5)) * (25 + max t 0) ^ (-(1 / 2 : ℝ))

private lemma rpow_25_half : (25 : ℝ) ^ ((1 / 2 : ℝ)) = 5 := by
  rw [show (25 : ℝ) = (5 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num)]
  norm_num

private lemma rpow_36_half : (36 : ℝ) ^ ((1 / 2 : ℝ)) = 6 := by
  rw [show (36 : ℝ) = (6 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num)]
  norm_num

private lemma flockPosProfile_mem_Icc (t : ℝ) : flockPosProfile t ∈ Set.Icc (0 : ℝ) 1 := by
  have h25 : (25 : ℝ) ≤ 25 + max t 0 := by linarith [le_max_right t 0]
  have h5 : (5 : ℝ) ≤ (25 + max t 0) ^ ((1 / 2 : ℝ)) := by
    rw [← rpow_25_half]
    exact Real.rpow_le_rpow (by norm_num) h25 (by norm_num)
  have hexp_pos : 0 < Real.exp (-2 * ((25 + max t 0) ^ ((1 / 2 : ℝ)) - 5)) := Real.exp_pos _
  have hexp_le : Real.exp (-2 * ((25 + max t 0) ^ ((1 / 2 : ℝ)) - 5)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  rw [flockPosProfile, Set.mem_Icc]
  exact ⟨by linarith, by linarith⟩

private lemma continuous_flockPosProfile : Continuous flockPosProfile :=
  continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul
    (((continuous_const.add (continuous_id'.max continuous_const)).rpow_const
      fun t ↦ .inl (ne_of_gt (by linarith [le_max_right t 0] : 0 < 25 + max t 0))).sub
      continuous_const)))

private lemma continuous_flockVelProfile : Continuous flockVelProfile :=
  (Real.continuous_exp.comp (continuous_const.mul
    (((continuous_const.add (continuous_id'.max continuous_const)).rpow_const
      fun t ↦ .inl (ne_of_gt (by linarith [le_max_right t 0] : 0 < 25 + max t 0))).sub
      continuous_const))).mul
    ((continuous_const.add (continuous_id'.max continuous_const)).rpow_const
      fun t ↦ .inl (ne_of_gt (by linarith [le_max_right t 0] : 0 < 25 + max t 0)))

private lemma hasDerivAt_flockPosProfile {t : ℝ} (ht : 0 < t) :
    HasDerivAt flockPosProfile (flockVelProfile t) t := by
  have hbase : 0 < 25 + t := by linarith
  have hderiv :
      HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-2 * ((25 + s) ^ ((1 / 2 : ℝ)) - 5)))
        (Real.exp (-2 * ((25 + t) ^ ((1 / 2 : ℝ)) - 5)) * (25 + t) ^ (-(1 / 2 : ℝ))) t := by
    have hp := (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (.inl hbase.ne')).comp t
      ((hasDerivAt_id' t).const_add 25)
    have hu := (hp.sub_const (5 : ℝ)).const_mul (-2 : ℝ)
    have hexp := Real.hasDerivAt_exp (-2 * ((25 + t) ^ ((1 / 2 : ℝ)) - 5))
    refine ((hasDerivAt_const t (1 : ℝ)).sub (hexp.comp t hu)).congr_deriv ?_
    have hex : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
    rw [hex]
    ring
  refine (hderiv.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioi_mem_nhds ht] with s (hs : 0 < s)
    simp only [flockPosProfile, max_eq_left hs.le]
  · simp only [flockVelProfile, max_eq_left ht.le]

private lemma hasDerivAt_flockVelProfile {t : ℝ} (ht : 0 < t) :
    HasDerivAt flockVelProfile
      (-((25 + t) ^ (-(1 / 2 : ℝ)) + (1 / 2 : ℝ) * (25 + t) ^ (-(1 : ℝ))) *
        flockVelProfile t) t := by
  have hbase : 0 < 25 + t := by linarith
  have hderiv :
      HasDerivAt (fun s : ℝ ↦
          Real.exp (-2 * ((25 + s) ^ ((1 / 2 : ℝ)) - 5)) * (25 + s) ^ (-(1 / 2 : ℝ)))
        (-((25 + t) ^ (-(1 / 2 : ℝ)) + (1 / 2 : ℝ) * (25 + t) ^ (-(1 : ℝ))) *
          (Real.exp (-2 * ((25 + t) ^ ((1 / 2 : ℝ)) - 5)) * (25 + t) ^ (-(1 / 2 : ℝ)))) t := by
    have hp1 := (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (.inl hbase.ne')).comp t
      ((hasDerivAt_id' t).const_add 25)
    have hu := (hp1.sub_const (5 : ℝ)).const_mul (-2 : ℝ)
    have hexp := (Real.hasDerivAt_exp (-2 * ((25 + t) ^ ((1 / 2 : ℝ)) - 5))).comp t hu
    have hp2 := (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (.inl hbase.ne')).comp t
      ((hasDerivAt_id' t).const_add 25)
    refine (hexp.mul hp2).congr_deriv ?_
    simp only [Function.comp_apply]
    have hex1 : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
    have hex2 : -(1 / 2 : ℝ) - 1 = -(1 : ℝ) + -(1 / 2 : ℝ) := by norm_num
    rw [hex1, hex2, Real.rpow_add hbase]
    ring
  refine (hderiv.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioi_mem_nhds ht] with s (hs : 0 < s)
    simp only [flockVelProfile, max_eq_left hs.le]
  · simp only [flockVelProfile, max_eq_left ht.le]

private noncomputable def flockDelayFun (t : ℝ) : ℝ :=
  1 / (2 + max t 0)

private noncomputable def flockWeightFun (t : ℝ) : ℝ :=
  2 * ((25 + max t 0) ^ (-(1 / 2 : ℝ)) + (1 / 2 : ℝ) * (25 + max t 0) ^ (-(1 : ℝ))) *
    (1 + flockPosProfile t) ^ ((1 / 4 : ℝ))

private lemma continuous_flockWeightFun : Continuous flockWeightFun := by
  unfold flockWeightFun
  exact (continuous_const.mul
    (((continuous_const.add (continuous_id'.max continuous_const)).rpow_const
      fun t ↦ .inl (ne_of_gt (by linarith [le_max_right t 0] : 0 < 25 + max t 0))).add
      (continuous_const.mul
        ((continuous_const.add (continuous_id'.max continuous_const)).rpow_const
          fun t ↦ .inl (ne_of_gt (by linarith [le_max_right t 0] : 0 < 25 + max t 0)))))).mul
    ((continuous_const.add continuous_flockPosProfile).rpow_const
      fun t ↦ .inl (ne_of_gt
        (by linarith [(flockPosProfile_mem_Icc t).1] : 0 < 1 + flockPosProfile t)))

private lemma flockWeightFun_mem_Icc (t : ℝ) : flockWeightFun t ∈ Set.Icc (0 : ℝ) 1 := by
  have hx := flockPosProfile_mem_Icc t
  have h25 : (25 : ℝ) ≤ 25 + max t 0 := by linarith [le_max_right t 0]
  have hp1_nn : 0 ≤ (25 + max t 0) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hp2_nn : 0 ≤ (25 + max t 0) ^ (-(1 : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hrpow_nn : 0 ≤ (1 + flockPosProfile t) ^ ((1 / 4 : ℝ)) :=
    Real.rpow_nonneg (by linarith [hx.1]) _
  have hp1_le : (25 + max t 0) ^ (-(1 / 2 : ℝ)) ≤ 1 / 5 := by
    calc
      (25 + max t 0) ^ (-(1 / 2 : ℝ)) ≤ (25 : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) h25 (by norm_num)
      _ = 1 / 5 := by rw [Real.rpow_neg (by norm_num), rpow_25_half, one_div]
  have hp2_le : (25 + max t 0) ^ (-(1 : ℝ)) ≤ 1 / 25 := by
    calc
      (25 + max t 0) ^ (-(1 : ℝ)) ≤ (25 : ℝ) ^ (-(1 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) h25 (by norm_num)
      _ = 1 / 25 := by rw [Real.rpow_neg_one, one_div]
  have hrpow_le2 : (1 + flockPosProfile t) ^ ((1 / 4 : ℝ)) ≤ 2 := by
    calc
      (1 + flockPosProfile t) ^ ((1 / 4 : ℝ)) ≤ (2 : ℝ) ^ ((1 / 4 : ℝ)) :=
        Real.rpow_le_rpow (by linarith [hx.1]) (by linarith [hx.2]) (by norm_num)
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  rw [flockWeightFun, Set.mem_Icc]
  refine ⟨mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hrpow_nn, ?_⟩
  nlinarith

private lemma isBoundedWeightFamily_flockWeight :
    IsBoundedWeightFamily (fun _ _ : Fin 3 ↦ flockWeightFun) :=
  IsBoundedWeightFamily.of_measurable_mem_Icc
    (fun _ _ ↦ continuous_flockWeightFun.measurable)
    fun _ _ t _ ↦ flockWeightFun_mem_Icc t

private lemma isPersistentlyExcited_flockWeight :
    IsPersistentlyExcited Digraph.outStarFinThree
      (fun _ _ ↦ flockWeightFun) (1 / 2) 1 (1 / 3) := by
  rw [isPersistentlyExcited_iff]
  refine ⟨by norm_num, zero_lt_one, by norm_num, fun i j _ t ht ↦ ?_⟩
  have hconst_le :
      ∀ s ∈ Set.Icc t (t + 1), (1 / 3 : ℝ) / (1 + t) ^ ((1 / 2 : ℝ)) ≤ flockWeightFun s := by
    intro s hs
    have hs_nn : 0 ≤ s := ht.trans hs.1
    have hs_le : 25 + s ≤ 36 * (1 + t) := by linarith [hs.2]
    have h1 : (1 / 3 : ℝ) / (1 + t) ^ ((1 / 2 : ℝ)) ≤ 2 * (25 + s) ^ (-(1 / 2 : ℝ)) := by
      have hp_le : (25 + s) ^ ((1 / 2 : ℝ)) ≤ 6 * (1 + t) ^ ((1 / 2 : ℝ)) := by
        calc
          (25 + s) ^ ((1 / 2 : ℝ)) ≤ (36 * (1 + t)) ^ ((1 / 2 : ℝ)) :=
            Real.rpow_le_rpow (by linarith) hs_le (by norm_num)
          _ = (36 : ℝ) ^ ((1 / 2 : ℝ)) * (1 + t) ^ ((1 / 2 : ℝ)) :=
            Real.mul_rpow (by norm_num) (by linarith)
          _ = 6 * (1 + t) ^ ((1 / 2 : ℝ)) := by rw [rpow_36_half]
      have hpos_den : (0 : ℝ) < 6 * (1 + t) ^ ((1 / 2 : ℝ)) :=
        mul_pos (by norm_num) (Real.rpow_pos_of_pos (by linarith) _)
      calc
        (1 / 3 : ℝ) / (1 + t) ^ ((1 / 2 : ℝ))
          = 2 / (6 * (1 + t) ^ ((1 / 2 : ℝ))) := by ring
        _ ≤ 2 / (25 + s) ^ ((1 / 2 : ℝ)) :=
            div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos (by linarith) _) hp_le
        _ = 2 * (25 + s) ^ (-(1 / 2 : ℝ)) := by
            rw [Real.rpow_neg (by linarith), div_eq_mul_inv]
    have h2 : 2 * (25 + s) ^ (-(1 / 2 : ℝ)) ≤ flockWeightFun s := by
      rw [flockWeightFun, max_eq_left hs_nn]
      have hrpow_ge1 : (1 : ℝ) ≤ (1 + flockPosProfile s) ^ ((1 / 4 : ℝ)) :=
        Real.one_le_rpow (by linarith [(flockPosProfile_mem_Icc s).1]) (by norm_num)
      have hterm_le : 2 * (25 + s) ^ (-(1 / 2 : ℝ)) ≤
          2 * ((25 + s) ^ (-(1 / 2 : ℝ)) + (1 / 2 : ℝ) * (25 + s) ^ (-(1 : ℝ))) := by
        have : 0 ≤ (25 + s) ^ (-(1 : ℝ)) := Real.rpow_nonneg (by linarith) _
        linarith
      exact hterm_le.trans (le_mul_of_one_le_right (by positivity) hrpow_ge1)
    exact h1.trans h2
  have hint_mono :
      (∫ _ in t..(t + 1), (1 / 3 : ℝ) / (1 + t) ^ ((1 / 2 : ℝ))) ≤
        ∫ s in t..(t + 1), flockWeightFun s :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (isBoundedWeightFamily_flockWeight.intervalIntegrable i j ht (by linarith)) hconst_le
  simpa using hint_mono

private noncomputable def flockPosTraj (i : Fin 3) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if i = 1 then flockPosProfile t • flockUnitVec else 0

private noncomputable def flockVelTraj (i : Fin 3) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if i = 1 then flockVelProfile t • flockUnitVec else 0

private lemma continuous_flockPosTraj (i : Fin 3) : Continuous (flockPosTraj i) := by
  by_cases hi : i = 1
  · have h : flockPosTraj i = fun t ↦ flockPosProfile t • flockUnitVec := by
      ext t; simp [flockPosTraj, hi]
    rw [h]
    exact continuous_flockPosProfile.smul continuous_const
  · have h : flockPosTraj i = fun _ ↦ 0 := by ext t; simp [flockPosTraj, hi]
    rw [h]
    exact continuous_const

private lemma continuous_flockVelTraj (i : Fin 3) : Continuous (flockVelTraj i) := by
  by_cases hi : i = 1
  · have h : flockVelTraj i = fun t ↦ flockVelProfile t • flockUnitVec := by
      ext t; simp [flockVelTraj, hi]
    rw [h]
    exact continuous_flockVelProfile.smul continuous_const
  · have h : flockVelTraj i = fun _ ↦ 0 := by ext t; simp [flockVelTraj, hi]
    rw [h]
    exact continuous_const

private lemma hasDerivAt_flockVelTraj (i : Fin 3) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (flockVelTraj i)
      (linearDelayedRHS
        (fun i' j' s ↦
          Digraph.adjIndicator Digraph.outStarFinThree i' j' *
            secondOrderCommRate (fun _ _ ↦ flockWeightFun) flockRadialPsi
              (fun _ _ ↦ flockDelayFun) flockPosTraj i' j' s)
        (fun _ _ ↦ flockDelayFun) flockVelTraj i t) t := by
  let α : Fin 3 → Fin 3 → ℝ → ℝ := fun _ _ ↦ flockWeightFun
  let τ_d : Fin 3 → Fin 3 → ℝ → ℝ := fun _ _ ↦ flockDelayFun
  have h0 :
      HasDerivAt (flockVelTraj 0)
        (linearDelayedRHS
          (fun i' j' s ↦
            Digraph.adjIndicator Digraph.outStarFinThree i' j' *
              secondOrderCommRate α flockRadialPsi τ_d flockPosTraj i' j' s)
          τ_d flockVelTraj 0 t) t := by
    have hfilt : Finset.univ.filter (· ≠ (0 : Fin 3)) = {1, 2} := by decide
    have h01 : Digraph.adjIndicator Digraph.outStarFinThree 0 1 = 0 :=
      Digraph.adjIndicator_of_not_adj (by simp)
    have h02 : Digraph.adjIndicator Digraph.outStarFinThree 0 2 = 0 :=
      Digraph.adjIndicator_of_not_adj (by simp)
    have hrhs :
        linearDelayedRHS
          (fun i' j' s ↦
            Digraph.adjIndicator Digraph.outStarFinThree i' j' *
              secondOrderCommRate α flockRadialPsi τ_d flockPosTraj i' j' s)
          τ_d flockVelTraj 0 t = 0 := by
      rw [linearDelayedRHS_eq_sum_filter, hfilt, Finset.sum_pair (by decide),
        h01, h02, zero_mul, zero_mul, zero_smul, zero_smul, add_zero]
    have hfun : flockVelTraj 0 = fun _ ↦ 0 := by ext s; simp [flockVelTraj]
    rw [hrhs, hfun]
    exact hasDerivAt_const t 0
  have h1 :
      HasDerivAt (flockVelTraj 1)
        (linearDelayedRHS
          (fun i' j' s ↦
            Digraph.adjIndicator Digraph.outStarFinThree i' j' *
              secondOrderCommRate α flockRadialPsi τ_d flockPosTraj i' j' s)
          τ_d flockVelTraj 1 t) t := by
    have hfilt : Finset.univ.filter (· ≠ (1 : Fin 3)) = {0, 2} := by decide
    have h10 : Digraph.adjIndicator Digraph.outStarFinThree 1 0 = 1 :=
      Digraph.adjIndicator_of_adj (by simp)
    have h12 : Digraph.adjIndicator Digraph.outStarFinThree 1 2 = 0 :=
      Digraph.adjIndicator_of_not_adj (by simp)
    have hx0 : flockPosTraj 0 (t - τ_d 1 0 t) = 0 := by simp [flockPosTraj]
    have hx1 : flockPosTraj 1 t = flockPosProfile t • flockUnitVec := by simp [flockPosTraj]
    have hv0 : flockVelTraj 0 (t - τ_d 1 0 t) = 0 := by simp [flockVelTraj]
    have hv1 : flockVelTraj 1 t = flockVelProfile t • flockUnitVec := by simp [flockVelTraj]
    have hx_nn : 0 ≤ flockPosProfile t := (flockPosProfile_mem_Icc t).1
    have hψ_val :
        flockRadialPsi ‖flockPosTraj 1 t - flockPosTraj 0 (t - τ_d 1 0 t)‖ =
          1 / (1 + flockPosProfile t) ^ ((1 / 4 : ℝ)) := by
      rw [flockRadialPsi, hx1, hx0, sub_zero, norm_smul, Real.norm_eq_abs,
        norm_flockUnitVec, mul_one, abs_of_nonneg hx_nn, max_eq_left hx_nn]
    have hrate :
        secondOrderCommRate α flockRadialPsi τ_d flockPosTraj 1 0 t =
          (25 + t) ^ (-(1 / 2 : ℝ)) + (1 / 2 : ℝ) * (25 + t) ^ (-(1 : ℝ)) := by
      rw [secondOrderCommRate_def, Fintype.card_fin, hψ_val]
      dsimp [α]
      rw [flockWeightFun, max_eq_left ht.le]
      have hrpow_ne : (1 + flockPosProfile t) ^ ((1 / 4 : ℝ)) ≠ 0 :=
        (Real.rpow_pos_of_pos (by linarith) _).ne'
      field_simp
      ring
    have hrhs :
        linearDelayedRHS
          (fun i' j' s ↦
            Digraph.adjIndicator Digraph.outStarFinThree i' j' *
              secondOrderCommRate α flockRadialPsi τ_d flockPosTraj i' j' s)
          τ_d flockVelTraj 1 t =
          (-((25 + t) ^ (-(1 / 2 : ℝ)) + (1 / 2 : ℝ) * (25 + t) ^ (-(1 : ℝ))) *
            flockVelProfile t) • flockUnitVec := by
      rw [linearDelayedRHS_eq_sum_filter, hfilt, Finset.sum_pair (by decide),
        h10, h12, one_mul, zero_mul, zero_smul, add_zero,
        hv0, hv1, zero_sub, smul_neg, smul_smul, ← neg_smul, hrate]
      congr 1
      ring
    have hfun : flockVelTraj 1 = fun s ↦ flockVelProfile s • flockUnitVec := by
      ext s; simp [flockVelTraj]
    rw [hrhs, hfun]
    exact (hasDerivAt_flockVelProfile ht).smul_const flockUnitVec
  have h2 :
      HasDerivAt (flockVelTraj 2)
        (linearDelayedRHS
          (fun i' j' s ↦
            Digraph.adjIndicator Digraph.outStarFinThree i' j' *
              secondOrderCommRate α flockRadialPsi τ_d flockPosTraj i' j' s)
          τ_d flockVelTraj 2 t) t := by
    have hfilt : Finset.univ.filter (· ≠ (2 : Fin 3)) = {0, 1} := by decide
    have h21 : Digraph.adjIndicator Digraph.outStarFinThree 2 1 = 0 :=
      Digraph.adjIndicator_of_not_adj (by simp)
    have hv0 : flockVelTraj 0 (t - τ_d 2 0 t) = 0 := by simp [flockVelTraj]
    have hv2 : flockVelTraj 2 t = 0 := by simp [flockVelTraj]
    have hrhs :
        linearDelayedRHS
          (fun i' j' s ↦
            Digraph.adjIndicator Digraph.outStarFinThree i' j' *
              secondOrderCommRate α flockRadialPsi τ_d flockPosTraj i' j' s)
          τ_d flockVelTraj 2 t = 0 := by
      rw [linearDelayedRHS_eq_sum_filter, hfilt, Finset.sum_pair (by decide),
        hv0, hv2, h21, sub_zero, smul_zero, zero_mul, zero_smul, add_zero]
    have hfun : flockVelTraj 2 = fun _ ↦ 0 := by ext s; simp [flockVelTraj]
    rw [hrhs, hfun]
    exact hasDerivAt_const t 0
  fin_cases i
  exacts [h0, h1, h2]

/-- Joint inhabitation of `DelayedAlignment.exhibitsAsymptoticFlocking_of_isRootedAt` on a
concrete three-agent non-strongly-connected rooted digraph (`Digraph.outStarFinThree` in `ℝ^2`)
with non-zero initial velocity spread (`0 < solDiam v 0`), strictly positive decay exponents
`β = 1 / 2 > 0` and `η = 1 / 4 > 0` satisfying `(η + β) γ_r = 3 / 4 < 1`, non-constant
time-varying delay `τ_d(t) = 1 / (2 + max t 0)`, and nonlinear radial influence
`ψ̃(r) = 1 / (1 + max r 0)^(1/4)`. -/
theorem exists_outStarFinThree_decaying_secondOrderFlocking :
    ∃ (r : Fin 3) (τ : ℝ) (τ_d : Fin 3 → Fin 3 → ℝ → ℝ) (ψ_tilde : ℝ → ℝ)
      (α : Fin 3 → Fin 3 → ℝ → ℝ) (β T α_tilde η : ℝ)
      (x₀ v₀ x v : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2)),
      0 < solDiam v 0 ∧
      Digraph.IsRootedAt Digraph.outStarFinThree r ∧
      ¬ Digraph.outStarFinThree.IsStronglyConnected ∧
      0 < β ∧
      0 < η ∧
      (η + β) * (Digraph.outStarFinThree.ecc r : ℝ) < 1 ∧
      IsBoundedDelayFamily τ τ_d ∧
      (∀ s ≥ 0, 0 < ψ_tilde s) ∧
      (∃ M, ∀ s ≥ 0, |ψ_tilde s| ≤ M) ∧
      ContinuousOn ψ_tilde (Set.Ici 0) ∧
      (∀ s ≥ 0, 1 / (1 + s) ^ η ≤ ψ_tilde s) ∧
      IsBoundedWeightFamily α ∧
      IsPersistentlyExcited Digraph.outStarFinThree α β T α_tilde ∧
      (∀ i, ContinuousOn (x₀ i) (Set.Icc (-τ) 0)) ∧
      (∀ i, ContinuousOn (v₀ i) (Set.Icc (-τ) 0)) ∧
      IsSecondOrderAlignmentSol Digraph.outStarFinThree α ψ_tilde τ τ_d x₀ v₀ x v ∧
      ExhibitsAsymptoticFlocking τ x v := by
  let α : Fin 3 → Fin 3 → ℝ → ℝ := fun _ _ ↦ flockWeightFun
  let τ_d : Fin 3 → Fin 3 → ℝ → ℝ := fun _ _ ↦ flockDelayFun
  have hroot := Digraph.isRootedAt_outStarFinThree
  have hvel_pos : 0 < solDiam flockVelTraj 0 := by
    have hv0 : 0 < flockVelProfile 0 := by
      rw [flockVelProfile, max_eq_right le_rfl]
      positivity
    have hnorm : ‖flockVelTraj 1 0 - flockVelTraj 0 0‖ = flockVelProfile 0 := by
      have h1 : flockVelTraj 1 0 = flockVelProfile 0 • flockUnitVec := rfl
      have h0 : flockVelTraj 0 0 = 0 := rfl
      rw [h1, h0, sub_zero, norm_smul, Real.norm_eq_abs, norm_flockUnitVec, mul_one,
        abs_of_pos hv0]
    exact hv0.trans_le (hnorm ▸ norm_sub_le_solDiam flockVelTraj 0 1 0)
  have hτ : IsBoundedDelayFamily 1 τ_d := by
    rw [isBoundedDelayFamily_iff]
    refine ⟨zero_lt_one, fun _ _ ↦ ?_, fun _ _ t _ ↦ ?_⟩
    · have hdelay_cont : Continuous flockDelayFun := by
        unfold flockDelayFun
        exact continuous_const.div
          (continuous_const.add ((continuous_id' (X := ℝ)).max continuous_const))
          fun s ↦ ne_of_gt (by linarith [le_max_right s 0] : 0 < 2 + max s 0)
      exact hdelay_cont.continuousOn
    · have hden : 2 ≤ 2 + max t 0 := by linarith [le_max_right t 0]
      dsimp [τ_d]
      rw [flockDelayFun]
      exact ⟨div_nonneg zero_le_one (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
  have hψ_bdd : ∃ M, ∀ s ≥ 0, |flockRadialPsi s| ≤ M := ⟨1, fun s _ ↦ by
    rw [abs_of_pos (flockRadialPsi_pos s)]
    exact flockRadialPsi_le_one s⟩
  have hψ_low : ∀ s ≥ 0, 1 / (1 + s) ^ ((1 / 4 : ℝ)) ≤ flockRadialPsi s := fun s hs ↦ by
    rw [flockRadialPsi, max_eq_left hs]
  have hsol :
      IsSecondOrderAlignmentSol Digraph.outStarFinThree α flockRadialPsi 1 τ_d
        flockPosTraj flockVelTraj flockPosTraj flockVelTraj := by
    refine IsSecondOrderAlignmentSol.of_hasDerivAt isBoundedWeightFamily_flockWeight
      continuous_flockRadialPsi.continuousOn hτ
      (fun i ↦ (continuous_flockPosTraj i).continuousOn)
      (fun i ↦ (continuous_flockVelTraj i).continuousOn)
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun i t ht ↦ ?_)
      (fun i _ ht ↦ hasDerivAt_flockVelTraj i ht)
    by_cases hi : i = 1
    · have hpos_fun : flockPosTraj i = fun s ↦ flockPosProfile s • flockUnitVec := by
        ext s; simp [flockPosTraj, hi]
      have hvel_eq : flockVelTraj i t = flockVelProfile t • flockUnitVec := by
        simp [flockVelTraj, hi]
      rw [hpos_fun, hvel_eq]
      exact (hasDerivAt_flockPosProfile ht).smul_const flockUnitVec
    · have hpos_fun : flockPosTraj i = fun _ ↦ 0 := by ext s; simp [flockPosTraj, hi]
      have hvel_eq : flockVelTraj i t = 0 := by simp [flockVelTraj, hi]
      rw [hpos_fun, hvel_eq]
      exact hasDerivAt_const t 0
  have hexp_lt : ((1 / 4 : ℝ) + (1 / 2 : ℝ)) * (Digraph.outStarFinThree.ecc 0 : ℝ) < 1 := by
    rw [ecc_outStarFinThree_zero']
    norm_num
  exact ⟨0, 1, τ_d, flockRadialPsi, α, 1 / 2, 1, 1 / 3, 1 / 4,
    flockPosTraj, flockVelTraj, flockPosTraj, flockVelTraj,
    hvel_pos, hroot, Digraph.not_isStronglyConnected_outStarFinThree,
    by norm_num, by norm_num, hexp_lt, hτ,
    fun s _ ↦ flockRadialPsi_pos s, hψ_bdd, continuous_flockRadialPsi.continuousOn,
    hψ_low, isBoundedWeightFamily_flockWeight, isPersistentlyExcited_flockWeight,
    fun i ↦ (continuous_flockPosTraj i).continuousOn,
    fun i ↦ (continuous_flockVelTraj i).continuousOn,
    hsol,
    exhibitsAsymptoticFlocking_of_isRootedAt hroot hτ
      (fun s _ ↦ flockRadialPsi_pos s) hψ_bdd continuous_flockRadialPsi.continuousOn
      hψ_low isBoundedWeightFamily_flockWeight isPersistentlyExcited_flockWeight
      hsol (by norm_num) hexp_lt⟩

end ConcreteFlockingWitness

end DelayedAlignment

end Papers.arxiv_2608_27263
