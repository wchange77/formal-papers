module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Levent Sarioglu,
   "Observer-Quotient Security: Composable Leakage Bounds for Hidden State Continuations",
   arXiv:2607.03610 (v1), https://arxiv.org/abs/2607.03610. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2607_03610.LTISensorRelaxation
public import Papers.arxiv_2607_03610.LTISensorTemplate

import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Utility–Leakage Observer Design and LTI Observer-Row Design Audit

Formalization of utility–leakage observer design (finite observer existence on the channel
simplex, mutual-information leakage calculus, partial derivatives, KKT optimality conditions,
and dynamic Bellman monotonicity) together with the finite-horizon LTI observer-row design
audit from `main.tex` (`arXiv:2607.03610v1`) and
`anc/lti_observer_redesign_audit.py`.
-/

public section

open Bornology Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2607_03610

/-! ### Finite Channel Simplex and Optimal Observer Existence -/

section ChannelSimplex

/-- Row-stochastic channel matrix `W : α → β → ℝ` satisfying `0 ≤ W x y` and `∑ y, W x y = 1`. -/
def IsChannelMatrix {α β : Type*} [Fintype β] (W : α → β → ℝ) : Prop :=
  (∀ x y, 0 ≤ W x y) ∧ ∀ x, ∑ y, W x y = 1

/-- Definitional unfolding of `IsChannelMatrix`. -/
theorem isChannelMatrix_def {α β : Type*} [Fintype β] (W : α → β → ℝ) :
    IsChannelMatrix W = ((∀ x y, 0 ≤ W x y) ∧ ∀ x, ∑ y, W x y = 1) := by rfl

/-- Characterization of `IsChannelMatrix`. -/
@[simp, grind =] theorem isChannelMatrix_iff {α β : Type*} [Fintype β] {W : α → β → ℝ} :
    IsChannelMatrix W ↔ (∀ x y, 0 ≤ W x y) ∧ ∀ x, ∑ y, W x y = 1 := by rfl

/-- Nonnegativity of entries of a channel matrix. -/
theorem IsChannelMatrix.nonneg {α β : Type*} [Fintype β] {W : α → β → ℝ}
    (hW : IsChannelMatrix W) (x : α) (y : β) : 0 ≤ W x y := hW.1 x y

/-- Row-sum normalization of a channel matrix. -/
theorem IsChannelMatrix.sum_eq_one {α β : Type*} [Fintype β] {W : α → β → ℝ}
    (hW : IsChannelMatrix W) (x : α) : ∑ y, W x y = 1 := hW.2 x

/-- Every row of a channel matrix is a finite probability distribution. -/
theorem IsChannelMatrix.isProbDist_row {α β : Type*} [Fintype β] {W : α → β → ℝ}
    (hW : IsChannelMatrix W) (x : α) : IsProbDist (W x) :=
  isProbDist_iff.mpr ⟨fun y ↦ hW.1 x y, hW.2 x⟩

/-- Every entry of a channel matrix lies in `[0, 1]`. -/
theorem IsChannelMatrix.le_one {α β : Type*} [Fintype β] {W : α → β → ℝ}
    (hW : IsChannelMatrix W) (x : α) (y : β) : W x y ≤ 1 := (hW.isProbDist_row x).le_one y

/-- The channel simplex `{W : α → β → ℝ | IsChannelMatrix W}` of finite-output channels. -/
def channelSimplex (α β : Type*) [Fintype β] : Set (α → β → ℝ) := {W | IsChannelMatrix W}

/-- Definitional unfolding of `channelSimplex`. -/
theorem channelSimplex_def (α β : Type*) [Fintype β] :
    channelSimplex α β = {W | IsChannelMatrix W} := by rfl

/-- Membership characterization for `channelSimplex`. -/
@[simp, grind =] theorem mem_channelSimplex_iff {α β : Type*} [Fintype β] {W : α → β → ℝ} :
    W ∈ channelSimplex α β ↔ IsChannelMatrix W := by rfl

/-- Convexity of the channel simplex `channelSimplex α β`. -/
theorem convex_channelSimplex (α β : Type*) [Fintype β] : Convex ℝ (channelSimplex α β) := by
  intro W₁ hW₁ W₂ hW₂ a b ha hb hab
  rw [mem_channelSimplex_iff, isChannelMatrix_iff] at hW₁ hW₂ ⊢
  refine ⟨fun x y ↦ add_nonneg (mul_nonneg ha (hW₁.1 x y)) (mul_nonneg hb (hW₂.1 x y)),
    fun x ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hW₁.2 x, hW₂.2 x, mul_one, hab]

/-- The channel simplex `channelSimplex α β` is closed in the product topology. -/
theorem isClosed_channelSimplex (α β : Type*) [Fintype β] : IsClosed (channelSimplex α β) := by
  have heq : channelSimplex α β = (⋂ x : α, ⋂ y : β, {W : α → β → ℝ | 0 ≤ W x y}) ∩
      ⋂ x : α, {W : α → β → ℝ | ∑ y : β, W x y = 1} := by
    ext W; simp [mem_channelSimplex_iff, isChannelMatrix_iff]
  rw [heq]
  exact IsClosed.inter
    (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_le continuous_const (by fun_prop))
    (isClosed_iInter fun _ ↦ isClosed_eq (by fun_prop) continuous_const)

/-- The channel simplex `channelSimplex α β` is compact. -/
theorem isCompact_channelSimplex (α β : Type*) [Fintype β] : IsCompact (channelSimplex α β) :=
  IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ : α ↦ isCompact_univ_pi fun _ : β ↦
      isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (isClosed_channelSimplex α β) fun _ hW x _ y _ ↦
      ⟨(mem_channelSimplex_iff.mp hW).nonneg x y, (mem_channelSimplex_iff.mp hW).le_one x y⟩

/-- The channel simplex `channelSimplex α β` is bounded. -/
theorem isBounded_channelSimplex (α β : Type*) [Fintype β] : IsBounded (channelSimplex α β) :=
  IsBounded.subset
    (Bornology.isBounded_pi.mpr (.inr fun _ ↦
      Bornology.isBounded_pi.mpr (.inr fun _ ↦ Metric.isBounded_Icc (0 : ℝ) 1)))
    fun _ hW x _ y _ ↦
      ⟨(mem_channelSimplex_iff.mp hW).nonneg x y, (mem_channelSimplex_iff.mp hW).le_one x y⟩

/-- Nonemptiness of `channelSimplex α β` when `β` is nonempty. -/
theorem channelSimplex_nonempty (α β : Type*) [Fintype β] [Nonempty β] :
    (channelSimplex α β).Nonempty := by
  classical
  obtain ⟨y₀⟩ := ‹Nonempty β›
  refine ⟨fun _ y ↦ if y = y₀ then 1 else 0, ?_⟩
  rw [mem_channelSimplex_iff, isChannelMatrix_iff]
  exact ⟨fun _ _ ↦ by split_ifs <;> norm_num, fun _ ↦ by simp⟩

/-- **Existence of an optimal finite observer**: on any nonempty compact channel family
`𝒲 ⊆ channelSimplex α β`, if utility `U`, leakage `L`, and cost `C` are continuous on `𝒲`, then
`W ↦ U W - lam * L W - mu * C W` attains a maximum at a valid channel matrix `W_star ∈ 𝒲`. -/
theorem exists_optimal_finite_observer {α β : Type*} [Fintype β]
    {𝒲 : Set (α → β → ℝ)} (h𝒲_sub : 𝒲 ⊆ channelSimplex α β)
    (h𝒲_ne : 𝒲.Nonempty) (h𝒲_comp : IsCompact 𝒲)
    {U L C : (α → β → ℝ) → ℝ} (hU : ContinuousOn U 𝒲) (hL : ContinuousOn L 𝒲)
    (hC : ContinuousOn C 𝒲) (lam mu : ℝ) :
    ∃ W_star ∈ 𝒲, IsChannelMatrix W_star ∧
      IsMaxOn (fun W ↦ U W - lam * L W - mu * C W) 𝒲 W_star := by
  obtain ⟨W_star, hW_mem, hW_max⟩ := h𝒲_comp.exists_isMaxOn h𝒲_ne
    ((hU.sub (continuousOn_const.mul hL)).sub (continuousOn_const.mul hC))
  exact ⟨W_star, hW_mem, mem_channelSimplex_iff.mp (h𝒲_sub hW_mem), hW_max⟩

end ChannelSimplex

/-! ### Mutual-Information Leakage Calculus, Partial Derivatives, and KKT Conditions -/

section LeakageKKT

/-- Induced joint secret–output distribution `P_{S, Y}(s, y) = ∑ x, P_{S, X}(s, x) * W(x, y)`. -/
def channelJointOutput {σ α β : Type*} [Fintype α] (P_SX : σ → α → ℝ) (W : α → β → ℝ)
    (s : σ) (y : β) : ℝ := ∑ x, P_SX s x * W x y

/-- Definitional unfolding of `channelJointOutput`. -/
theorem channelJointOutput_def {σ α β : Type*} [Fintype α] (P_SX : σ → α → ℝ) (W : α → β → ℝ) :
    channelJointOutput P_SX W = fun s y ↦ ∑ x, P_SX s x * W x y := by rfl

/-- Pointwise evaluation of `channelJointOutput`. -/
@[simp, grind =] theorem channelJointOutput_apply {σ α β : Type*} [Fintype α]
    (P_SX : σ → α → ℝ) (W : α → β → ℝ) (s : σ) (y : β) :
    channelJointOutput P_SX W s y = ∑ x, P_SX s x * W x y := by rfl

/-- Secret marginal distribution `P_S(s) = ∑ x, P_{S, X}(s, x)`. -/
def channelMarginalS {σ α : Type*} [Fintype α] (P_SX : σ → α → ℝ) (s : σ) : ℝ := ∑ x, P_SX s x

/-- Definitional unfolding of `channelMarginalS`. -/
theorem channelMarginalS_def {σ α : Type*} [Fintype α] (P_SX : σ → α → ℝ) :
    channelMarginalS P_SX = fun s ↦ ∑ x, P_SX s x := by rfl

/-- Pointwise evaluation of `channelMarginalS`. -/
@[simp, grind =] theorem channelMarginalS_apply {σ α : Type*} [Fintype α]
    (P_SX : σ → α → ℝ) (s : σ) : channelMarginalS P_SX s = ∑ x, P_SX s x := by rfl

/-- Output marginal distribution `P_Y(y) = ∑ s, P_{S, Y}(s, y)`. -/
def channelMarginalY {σ α β : Type*} [Fintype σ] [Fintype α] (P_SX : σ → α → ℝ)
    (W : α → β → ℝ) (y : β) : ℝ := ∑ s, channelJointOutput P_SX W s y

/-- Definitional unfolding of `channelMarginalY`. -/
theorem channelMarginalY_def {σ α β : Type*} [Fintype σ] [Fintype α] (P_SX : σ → α → ℝ)
    (W : α → β → ℝ) :
    channelMarginalY P_SX W = fun y ↦ ∑ s, channelJointOutput P_SX W s y := by rfl

/-- Pointwise evaluation of `channelMarginalY`. -/
@[simp, grind =] theorem channelMarginalY_apply {σ α β : Type*} [Fintype σ] [Fintype α]
    (P_SX : σ → α → ℝ) (W : α → β → ℝ) (y : β) :
    channelMarginalY P_SX W y = ∑ s, channelJointOutput P_SX W s y := by rfl

/-- Mutual-information leakage `I(S; Y)` induced by `P_SX` and channel `W`. -/
noncomputable def channelMutualInfo {σ α β : Type*} [Fintype σ] [Fintype α] [Fintype β]
    (P_SX : σ → α → ℝ) (W : α → β → ℝ) : ℝ :=
  ∑ s, ∑ y, channelJointOutput P_SX W s y *
    Real.log (channelJointOutput P_SX W s y /
      (channelMarginalS P_SX s * channelMarginalY P_SX W y))

/-- Definitional unfolding of `channelMutualInfo`. -/
theorem channelMutualInfo_def {σ α β : Type*} [Fintype σ] [Fintype α] [Fintype β]
    (P_SX : σ → α → ℝ) :
    channelMutualInfo P_SX = fun W : α → β → ℝ ↦ ∑ s, ∑ y, channelJointOutput P_SX W s y *
      Real.log (channelJointOutput P_SX W s y /
        (channelMarginalS P_SX s * channelMarginalY P_SX W y)) := by rfl

/-- Evaluation of `channelMutualInfo` at `W`. -/
@[simp, grind =] theorem channelMutualInfo_apply {σ α β : Type*}
    [Fintype σ] [Fintype α] [Fintype β] (P_SX : σ → α → ℝ) (W : α → β → ℝ) :
    channelMutualInfo P_SX W = ∑ s, ∑ y, channelJointOutput P_SX W s y *
      Real.log (channelJointOutput P_SX W s y /
        (channelMarginalS P_SX s * channelMarginalY P_SX W y)) := by rfl

/-- Summing `channelJointOutput P_SX W s y` over `y` recovers `channelMarginalS P_SX s` when
`W` is a channel matrix. -/
theorem sum_channelJointOutput_eq_channelMarginalS {σ α β : Type*} [Fintype α] [Fintype β]
    (P_SX : σ → α → ℝ) {W : α → β → ℝ} (hW : IsChannelMatrix W) (s : σ) :
    ∑ y, channelJointOutput P_SX W s y = channelMarginalS P_SX s := by
  simp only [channelJointOutput_apply, channelMarginalS_apply]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [← Finset.mul_sum, hW.sum_eq_one x, mul_one]

/-- When `Function.uncurry P_SX` is a probability distribution and `W` is a channel matrix, the
induced joint secret–output table is a probability distribution on `σ × β`. -/
theorem isProbDist_channelJointOutput {σ α β : Type*} [Fintype σ] [Fintype α] [Fintype β]
    {P_SX : σ → α → ℝ} (hPSX : IsProbDist (Function.uncurry P_SX))
    {W : α → β → ℝ} (hW : IsChannelMatrix W) :
    IsProbDist (fun p : σ × β ↦ channelJointOutput P_SX W p.1 p.2) := by
  rw [isProbDist_iff] at hPSX ⊢
  refine ⟨fun p ↦ Finset.sum_nonneg fun x _ ↦ mul_nonneg (hPSX.1 (p.1, x)) (hW.nonneg x p.2), ?_⟩
  have hsum := hPSX.2; rw [Fintype.sum_prod_type] at hsum ⊢
  simp_rw [sum_channelJointOutput_eq_channelMarginalS P_SX hW, channelMarginalS_apply]
  exact hsum

/-- Induced joint `PMF (σ × β)` on secret and channel output. -/
noncomputable def channelJointPMF {σ α β : Type*} [Fintype σ] [Fintype α] [Fintype β]
    {P_SX : σ → α → ℝ} (hPSX : IsProbDist (Function.uncurry P_SX))
    {W : α → β → ℝ} (hW : IsChannelMatrix W) : PMF (σ × β) :=
  (isProbDist_channelJointOutput hPSX hW).toPMF

/-- Definitional unfolding of `channelJointPMF`. -/
theorem channelJointPMF_def {σ α β : Type*} [Fintype σ] [Fintype α] [Fintype β]
    {P_SX : σ → α → ℝ} (hPSX : IsProbDist (Function.uncurry P_SX))
    {W : α → β → ℝ} (hW : IsChannelMatrix W) :
    channelJointPMF hPSX hW = (isProbDist_channelJointOutput hPSX hW).toPMF := by rfl

/-- Pointwise evaluation of `channelJointPMF`. -/
@[simp, grind =] theorem channelJointPMF_apply {σ α β : Type*} [Fintype σ] [Fintype α] [Fintype β]
    {P_SX : σ → α → ℝ} (hPSX : IsProbDist (Function.uncurry P_SX))
    {W : α → β → ℝ} (hW : IsChannelMatrix W) (p : σ × β) :
    channelJointPMF hPSX hW p = ENNReal.ofReal (channelJointOutput P_SX W p.1 p.2) := by
  rw [channelJointPMF_def, IsProbDist.toPMF_apply]

/-- **Bridge to `InformationTheory.mutualInfoRV` and Shannon entropies**: on the probability
measure induced by `channelJointPMF hPSX hW`, `channelMutualInfo P_SX W` equals both
`(mutualInfoRV Prod.fst Prod.snd ρ).toReal` and the entropy decomposition
`shannonEntropyRVReal Prod.fst ρ + shannonEntropyRVReal Prod.snd ρ -
  shannonEntropyRVReal (fun ω ↦ (ω.1, ω.2)) ρ`. -/
theorem channelMutualInfo_eq_toReal_mutualInfoRV {σ α β : Type*}
    [Fintype σ] [Fintype α] [Fintype β] [MeasurableSpace σ] [MeasurableSingletonClass σ]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {P_SX : σ → α → ℝ} (hPSX : IsProbDist (Function.uncurry P_SX))
    {W : α → β → ℝ} (hW : IsChannelMatrix W) :
    let ρ : Measure (σ × β) := (channelJointPMF hPSX hW).toMeasure
    channelMutualInfo P_SX W = (InformationTheory.mutualInfoRV Prod.fst Prod.snd ρ).toReal ∧
      (InformationTheory.mutualInfoRV Prod.fst Prod.snd ρ).toReal =
        InformationTheory.shannonEntropyRVReal Prod.fst ρ +
          InformationTheory.shannonEntropyRVReal Prod.snd ρ -
          InformationTheory.shannonEntropyRVReal (fun ω ↦ (ω.1, ω.2)) ρ := by
  intro ρ
  have hdecomp := InformationTheory.toReal_mutualInfoRV_eq_add_sub_joint
    (P := ρ) measurable_fst.aemeasurable measurable_snd.aemeasurable
  refine ⟨?_, hdecomp⟩; rw [hdecomp]
  have hnn := isProbDist_channelJointOutput hPSX hW
  have hρ : ∀ s y, ρ.real {(s, y)} = channelJointOutput P_SX W s y := fun s y ↦ by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ (s, y) (measurableSet_singleton _),
      channelJointPMF_apply, ENNReal.toReal_ofReal (hnn.nonneg _)]
  have hfst : ∀ s : σ, (ρ.map Prod.fst).real {s} = channelMarginalS P_SX s := fun s ↦ by
    classical
    rw [Measure.real, Measure.map_apply measurable_fst (measurableSet_singleton s),
      ← Measure.real,
      show Prod.fst ⁻¹' ({s} : Set σ) = (↑(({s} : Finset σ) ×ˢ (Finset.univ : Finset β)) :
        Set (σ × β)) by ext ⟨_, _⟩; simp [eq_comm],
      ← sum_measureReal_singleton, Finset.sum_product, Finset.sum_singleton]
    simp_rw [hρ]; exact sum_channelJointOutput_eq_channelMarginalS P_SX hW s
  have hsnd : ∀ y : β, (ρ.map Prod.snd).real {y} = channelMarginalY P_SX W y := fun y ↦ by
    classical
    rw [Measure.real, Measure.map_apply measurable_snd (measurableSet_singleton y),
      ← Measure.real,
      show Prod.snd ⁻¹' ({y} : Set β) = (↑((Finset.univ : Finset σ) ×ˢ ({y} : Finset β)) :
        Set (σ × β)) by ext ⟨_, _⟩; simp [eq_comm],
      ← sum_measureReal_singleton, Finset.sum_product]
    simp only [Finset.sum_singleton, hρ, channelMarginalY_apply]
  have hid : ρ.map (fun ω : σ × β ↦ (ω.1, ω.2)) = ρ := by simp
  rw [InformationTheory.shannonEntropyRVReal_def, InformationTheory.shannonEntropyRVReal_def,
    InformationTheory.shannonEntropyRVReal_def, hid, InformationTheory.shannonEntropyReal_def,
    InformationTheory.shannonEntropyReal_def, InformationTheory.shannonEntropyReal_def]
  simp_rw [hfst, hsnd]; rw [Fintype.sum_prod_type]; simp_rw [hρ]
  have hS_sum : (∑ s : σ, Real.negMulLog (channelMarginalS P_SX s)) =
      ∑ s : σ, ∑ y : β, channelJointOutput P_SX W s y * (-Real.log (channelMarginalS P_SX s)) :=
    Finset.sum_congr rfl fun s _ ↦ by
      rw [← Finset.sum_mul, sum_channelJointOutput_eq_channelMarginalS P_SX hW s, Real.negMulLog]
      ring
  have hY_sum : (∑ y : β, Real.negMulLog (channelMarginalY P_SX W y)) =
      ∑ s : σ, ∑ y : β, channelJointOutput P_SX W s y *
        (-Real.log (channelMarginalY P_SX W y)) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.sum_mul, ← channelMarginalY_apply, Real.negMulLog]; ring
  rw [hS_sum, hY_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, channelMutualInfo_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases h0 : channelJointOutput P_SX W s y = 0
  · rw [channelJointOutput_apply] at h0; simp [h0]
  · have hpos : 0 < channelJointOutput P_SX W s y :=
      lt_of_le_of_ne (hnn.nonneg (s, y)) (Ne.symm h0)
    have hPS_pos : 0 < channelMarginalS P_SX s := by
      rw [← sum_channelJointOutput_eq_channelMarginalS P_SX hW s]
      exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun y' _ ↦ hnn.nonneg (s, y'))
        (Finset.mem_univ y))
    have hPY_pos : 0 < channelMarginalY P_SX W y := by
      rw [channelMarginalY_apply]
      exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun s' _ ↦ hnn.nonneg (s', y))
        (Finset.mem_univ s))
    rw [Real.log_div hpos.ne' (mul_pos hPS_pos hPY_pos).ne',
      Real.log_mul hPS_pos.ne' hPY_pos.ne', Real.negMulLog]; ring

private lemma channelMarginalS_pos_of_channelJointOutput_pos {σ α β : Type*} [Fintype α]
    {P_SX : σ → α → ℝ} {W : α → β → ℝ} (hPSX : ∀ s x, 0 ≤ P_SX s x)
    {s : σ} {y : β} (hpos : 0 < channelJointOutput P_SX W s y) :
    0 < channelMarginalS P_SX s := by
  rw [channelJointOutput_apply] at hpos
  have ⟨x₀, hx₀⟩ : ∃ x : α, 0 < P_SX s x * W x y := by
    by_contra hall; push Not at hall; exact hpos.not_ge (Finset.sum_nonpos fun x _ ↦ hall x)
  have hpx₀ : 0 < P_SX s x₀ := lt_of_le_of_ne (hPSX s x₀) fun h0 ↦ by simp [← h0] at hx₀
  rw [channelMarginalS_apply]
  exact lt_of_lt_of_le hpx₀ (Finset.single_le_sum (fun x _ ↦ hPSX s x) (Finset.mem_univ x₀))

/-- **Convexity of `channelMutualInfo` in the channel `W`**: on `{W | ∀ x y, 0 ≤ W x y}`,
`W ↦ channelMutualInfo P_SX W` is convex whenever `P_SX ≥ 0`. -/
theorem convexOn_channelMutualInfo_nonneg {σ α β : Type*} [Fintype σ] [Fintype α] [Fintype β]
    {P_SX : σ → α → ℝ} (hPSX : ∀ s x, 0 ≤ P_SX s x) :
    ConvexOn ℝ {W : α → β → ℝ | ∀ x y, 0 ≤ W x y} (channelMutualInfo P_SX) := by
  refine ⟨fun W₁ hW₁ W₂ hW₂ t₁ t₂ ht₁ ht₂ _ x y ↦
    add_nonneg (mul_nonneg ht₁ (hW₁ x y)) (mul_nonneg ht₂ (hW₂ x y)), ?_⟩
  intro W₁ hW₁ W₂ hW₂ t₁ t₂ ht₁ ht₂ ht12
  rcases eq_or_lt_of_le ht₁ with rfl | ht₁_pos
  · rw [zero_add] at ht12; subst ht12; simp
  rcases eq_or_lt_of_le ht₂ with rfl | ht₂_pos
  · rw [add_zero] at ht12; subst ht12; simp
  simp only [channelMutualInfo_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  have hPSY_comb : ∀ s' y', channelJointOutput P_SX (t₁ • W₁ + t₂ • W₂) s' y' =
      t₁ * channelJointOutput P_SX W₁ s' y' + t₂ * channelJointOutput P_SX W₂ s' y' :=
    fun s' y' ↦ by
      simp only [channelJointOutput_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hPY_comb : channelMarginalY P_SX (t₁ • W₁ + t₂ • W₂) y =
      t₁ * channelMarginalY P_SX W₁ y + t₂ * channelMarginalY P_SX W₂ y := by
    simp only [channelMarginalY_apply, hPSY_comb, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hPSY₁_nn : ∀ s', 0 ≤ channelJointOutput P_SX W₁ s' y :=
    fun s' ↦ Finset.sum_nonneg fun x _ ↦ mul_nonneg (hPSX s' x) (hW₁ x y)
  have hPSY₂_nn : ∀ s', 0 ≤ channelJointOutput P_SX W₂ s' y :=
    fun s' ↦ Finset.sum_nonneg fun x _ ↦ mul_nonneg (hPSX s' x) (hW₂ x y)
  let a₁ := t₁ * channelJointOutput P_SX W₁ s y
  let a₂ := t₂ * channelJointOutput P_SX W₂ s y
  let PS := channelMarginalS P_SX s
  let b₁ := t₁ * (PS * channelMarginalY P_SX W₁ y)
  let b₂ := t₂ * (PS * channelMarginalY P_SX W₂ y)
  have ha₁_nn : 0 ≤ a₁ := mul_nonneg ht₁ (hPSY₁_nn s)
  have ha₂_nn : 0 ≤ a₂ := mul_nonneg ht₂ (hPSY₂_nn s)
  have hPS_nn : 0 ≤ PS := Finset.sum_nonneg fun x _ ↦ hPSX s x
  have hb₁_nn : 0 ≤ b₁ :=
    mul_nonneg ht₁ (mul_nonneg hPS_nn (Finset.sum_nonneg fun s' _ ↦ hPSY₁_nn s'))
  have hb₂_nn : 0 ≤ b₂ :=
    mul_nonneg ht₂ (mul_nonneg hPS_nn (Finset.sum_nonneg fun s' _ ↦ hPSY₂_nn s'))
  rw [hPSY_comb s y, hPY_comb,
    show PS * (t₁ * channelMarginalY P_SX W₁ y + t₂ * channelMarginalY P_SX W₂ y) = b₁ + b₂ by
      dsimp [b₁, b₂]; ring]
  change (a₁ + a₂) * Real.log ((a₁ + a₂) / (b₁ + b₂)) ≤
    t₁ * (channelJointOutput P_SX W₁ s y *
      Real.log (channelJointOutput P_SX W₁ s y / (PS * channelMarginalY P_SX W₁ y))) +
    t₂ * (channelJointOutput P_SX W₂ s y *
      Real.log (channelJointOutput P_SX W₂ s y / (PS * channelMarginalY P_SX W₂ y)))
  rcases eq_or_lt_of_le (add_nonneg ha₁_nn ha₂_nn) with hsum0 | hsum_pos
  · have ha10 : a₁ = 0 := le_antisymm (by linarith) ha₁_nn
    have ha20 : a₂ = 0 := le_antisymm (by linarith) ha₂_nn
    rw [ha10, ha20, (mul_eq_zero.mp ha10).resolve_left ht₁_pos.ne',
      (mul_eq_zero.mp ha20).resolve_left ht₂_pos.ne']; simp
  · have hPS_pos : 0 < PS := channelMarginalS_pos_of_channelJointOutput_pos hPSX
      (W := t₁ • W₁ + t₂ • W₂) (by rw [hPSY_comb]; exact hsum_pos)
    rcases eq_or_lt_of_le hb₁_nn with hb10 | hb₁_pos
    · have hpy10 : channelMarginalY P_SX W₁ y = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hb10.symm).resolve_left ht₁_pos.ne')).resolve_left
          hPS_pos.ne'
      have hp10 : channelJointOutput P_SX W₁ s y = 0 := le_antisymm
        ((Finset.single_le_sum (fun s' _ ↦ hPSY₁_nn s') (Finset.mem_univ s)).trans_eq hpy10)
        (hPSY₁_nn s)
      have ha10 : a₁ = 0 := by dsimp [a₁]; rw [hp10, mul_zero]
      rw [← hb10, ha10, zero_add, zero_add, hp10]
      simp only [a₂, b₂, zero_mul, mul_zero, mul_div_mul_left _ _ ht₂_pos.ne']
      ring_nf; exact le_rfl
    · rcases eq_or_lt_of_le hb₂_nn with hb20 | hb₂_pos
      · have hpy20 : channelMarginalY P_SX W₂ y = 0 :=
          (mul_eq_zero.mp ((mul_eq_zero.mp hb20.symm).resolve_left ht₂_pos.ne')).resolve_left
            hPS_pos.ne'
        have hp20 : channelJointOutput P_SX W₂ s y = 0 := le_antisymm
          ((Finset.single_le_sum (fun s' _ ↦ hPSY₂_nn s') (Finset.mem_univ s)).trans_eq hpy20)
          (hPSY₂_nn s)
        have ha20 : a₂ = 0 := by dsimp [a₂]; rw [hp20, mul_zero]
        rw [← hb20, ha20, add_zero, add_zero, hp20]
        simp only [a₁, b₁, zero_mul, mul_zero, mul_div_mul_left _ _ ht₁_pos.ne']
        ring_nf; exact le_rfl
      · have hls := InformationTheory.sum_mul_log_div_le (s := (Finset.univ : Finset (Fin 2)))
          Finset.univ_nonempty (a := ![a₁, a₂]) (b := ![b₁, b₂])
          (fun i _ ↦ by fin_cases i <;> assumption) (fun i _ ↦ by fin_cases i <;> assumption)
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hls
        exact hls.trans_eq (by simp only [a₁, a₂, b₁, b₂, mul_div_mul_left _ _ ht₁_pos.ne',
          mul_div_mul_left _ _ ht₂_pos.ne', mul_assoc])

/-- Convexity of `channelMutualInfo P_SX` on `channelSimplex α β`. -/
theorem convexOn_channelMutualInfo {σ α β : Type*} [Fintype σ] [Fintype α] [Fintype β]
    {P_SX : σ → α → ℝ} (hPSX : ∀ s x, 0 ≤ P_SX s x) :
    ConvexOn ℝ (channelSimplex α β) (channelMutualInfo P_SX) :=
  (convexOn_channelMutualInfo_nonneg hPSX).subset
    (fun _ hW ↦ (mem_channelSimplex_iff.mp hW).nonneg) (convex_channelSimplex α β)

/-- Entry coordinate projection `d ↦ d x y` on `α → β → ℝ`. -/
noncomputable def channelEntryProj {α β : Type*} (x : α) (y : β) : StrongDual ℝ (α → β → ℝ) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : β ↦ ℝ) y).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α ↦ β → ℝ) x)

/-- Definitional unfolding of `channelEntryProj`. -/
theorem channelEntryProj_def {α β : Type*} (x : α) (y : β) :
    channelEntryProj x y = (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : β ↦ ℝ) y).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α ↦ β → ℝ) x) := by rfl

/-- Evaluation of `channelEntryProj`. -/
@[simp, grind =] theorem channelEntryProj_apply {α β : Type*} (x : α) (y : β) (d : α → β → ℝ) :
    channelEntryProj x y d = d x y := by rfl

/-- Unit single-entry matrix `E_{x, y} : α → β → ℝ` equal to `1` at `(x, y)` and `0` elsewhere. -/
noncomputable def channelSingle {α β : Type*} (x : α) (y : β) : α → β → ℝ := by
  classical exact fun x' y' ↦ if x' = x ∧ y' = y then 1 else 0

/-- Diagonal evaluation of `channelSingle`. -/
@[simp, grind =] theorem channelSingle_self {α β : Type*} (x : α) (y : β) :
    channelSingle x y x y = 1 := by classical simp [channelSingle]

/-- Off-diagonal evaluation of `channelSingle`. -/
theorem channelSingle_of_ne {α β : Type*} {x x' : α} {y y' : β} (h : x' ≠ x ∨ y' ≠ y) :
    channelSingle x y x' y' = 0 := by
  classical
  dsimp [channelSingle]
  exact ite_eq_right_iff.mpr fun hxy ↦
    h.elim (fun hx ↦ (hx hxy.1).elim) (fun hy ↦ (hy hxy.2).elim)

/-- Single-entry perturbation `W + t • channelSingle x y` adding `t` to entry `(x, y)` of `W`. -/
noncomputable def channelPerturb {α β : Type*} (W : α → β → ℝ) (x : α) (y : β) (t : ℝ) :
    α → β → ℝ := W + t • channelSingle x y

/-- Definitional unfolding of `channelPerturb`. -/
theorem channelPerturb_def {α β : Type*} (W : α → β → ℝ) (x : α) (y : β) :
    channelPerturb W x y = fun t ↦ W + t • channelSingle x y := by rfl

/-- Entrywise evaluation of `channelPerturb`. -/
@[simp, grind =] theorem channelPerturb_apply {α β : Type*} (W : α → β → ℝ) (x : α) (y : β)
    (t : ℝ) (x' : α) (y' : β) :
    channelPerturb W x y t x' y' = W x' y' + t * channelSingle x y x' y' := by rfl

/-- Partial derivative `∂F / ∂W(x, y)` of `F : (α → β → ℝ) → ℝ` at `W`. -/
noncomputable def channelPartialDeriv {α β : Type*} (F : (α → β → ℝ) → ℝ)
    (W : α → β → ℝ) (x : α) (y : β) : ℝ :=
  deriv (fun t : ℝ ↦ F (channelPerturb W x y t)) 0

/-- Definitional unfolding of `channelPartialDeriv`. -/
theorem channelPartialDeriv_def {α β : Type*} (F : (α → β → ℝ) → ℝ) :
    channelPartialDeriv F = fun W x y ↦ deriv (fun t : ℝ ↦ F (channelPerturb W x y t)) 0 := by rfl

/-- Evaluation of `channelPartialDeriv`. -/
@[simp, grind =] theorem channelPartialDeriv_apply {α β : Type*} (F : (α → β → ℝ) → ℝ)
    (W : α → β → ℝ) (x : α) (y : β) :
    channelPartialDeriv F W x y = deriv (fun t : ℝ ↦ F (channelPerturb W x y t)) 0 := by rfl

private lemma hasDerivAt_channelPerturb {α β : Type*} [Finite α] [Finite β]
    (W : α → β → ℝ) (x : α) (y : β) :
    HasDerivAt (channelPerturb W x y) (channelSingle x y) 0 := by
  cases nonempty_fintype α; cases nonempty_fintype β; rw [channelPerturb_def]
  simpa only [id_eq, one_smul, zero_smul, add_zero] using
    ((hasDerivAt_id (0 : ℝ)).smul_const (channelSingle x y)).const_add W

private lemma sum_mul_channelSingle {α β : Type*} [Fintype α] [Fintype β]
    (F : α → β → ℝ) (x : α) (y : β) :
    (∑ x', ∑ y', F x' y' * channelSingle x y x' y') = F x y := by
  classical
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single y]
    · rw [channelSingle_self, mul_one]
    · intro y' _ hy'; rw [channelSingle_of_ne (.inr hy'), mul_zero]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro x' _ hx'
    exact Finset.sum_eq_zero fun y' _ ↦ by rw [channelSingle_of_ne (.inl hx'), mul_zero]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma eq_sum_channelSingle {α β : Type*} [Fintype α] [Fintype β] (d : α → β → ℝ) :
    d = ∑ x, ∑ y, d x y • channelSingle x y := by
  ext x' y'; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine (sum_mul_channelSingle d x' y').symm.trans
    (Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_)
  classical
  by_cases hxy : x' = x ∧ y' = y
  · obtain ⟨rfl, rfl⟩ := hxy; simp
  · rw [not_and_or] at hxy
    simp [channelSingle_of_ne hxy, channelSingle_of_ne (hxy.imp Ne.symm Ne.symm)]

private lemma hasFDerivAt_eq_sum_channelPartialDeriv {α β : Type*} [Fintype α] [Fintype β]
    {F : (α → β → ℝ) → ℝ} {W : α → β → ℝ} (hF : DifferentiableAt ℝ F W) :
    HasFDerivAt F (∑ x, ∑ y, channelPartialDeriv F W x y • channelEntryProj x y) W := by
  refine hF.hasFDerivAt.congr_fderiv ?_; ext d
  have hpart : ∀ x y, channelPartialDeriv F W x y = fderiv ℝ F W (channelSingle x y) :=
    fun x y ↦ by
      rw [channelPartialDeriv_apply]
      have hW0 : channelPerturb W x y 0 = W := by ext; simp
      exact (HasFDerivAt.comp_hasDerivAt 0
        (by rw [hW0]; exact hF.hasFDerivAt) (hasDerivAt_channelPerturb W x y)).deriv
  conv_lhs => rw [eq_sum_channelSingle d]
  simp only [map_sum, map_smul, smul_eq_mul, FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, channelEntryProj_apply, hpart]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ mul_comm _ _

/-- **Fréchet derivative of `channelMutualInfo`**: when `channelMarginalS P_SX s > 0` and
`channelJointOutput P_SX W s y > 0` for all `s, y`, `channelMutualInfo P_SX` has Fréchet
derivative `∑ x, ∑ y, (∑ s, P_SX s x * Real.log (P_SY(s, y) / (P_S s * P_Y y))) • proj_{x, y}`. -/
theorem hasFDerivAt_channelMutualInfo {σ α β : Type*} [Fintype σ] [Fintype α] [Fintype β]
    {P_SX : σ → α → ℝ} {W : α → β → ℝ}
    (hPS : ∀ s, 0 < channelMarginalS P_SX s)
    (hPSY : ∀ s y, 0 < channelJointOutput P_SX W s y) :
    HasFDerivAt (channelMutualInfo P_SX)
      (∑ x, ∑ y, (∑ s, P_SX s x * Real.log (channelJointOutput P_SX W s y /
        (channelMarginalS P_SX s * channelMarginalY P_SX W y))) • channelEntryProj x y) W := by
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · have hzeroF : channelMutualInfo (β := β) P_SX = fun _ ↦ 0 := by
      ext W'; simp [channelMutualInfo_apply]
    have hzeroL : (∑ x : α, ∑ y : β, (∑ s : σ, P_SX s x * Real.log
        (channelJointOutput P_SX W s y / (channelMarginalS P_SX s * channelMarginalY P_SX W y))) •
          channelEntryProj x y) = 0 := by simp
    rw [hzeroF, hzeroL]; exact hasFDerivAt_const 0 W
  have hPY : ∀ y, 0 < channelMarginalY P_SX W y := fun y ↦ by
    rw [channelMarginalY_apply]; exact Finset.sum_pos (fun s _ ↦ hPSY s y) Finset.univ_nonempty
  let L_SY : σ → β → StrongDual ℝ (α → β → ℝ) := fun s y ↦ ∑ x, P_SX s x • channelEntryProj x y
  have hL_SY : ∀ s y W', L_SY s y W' = channelJointOutput P_SX W' s y := fun s y W' ↦ by
    simp [L_SY, channelJointOutput_apply]
  let L_Y : β → StrongDual ℝ (α → β → ℝ) := fun y ↦ ∑ s, L_SY s y
  have hL_Y : ∀ y W', L_Y y W' = channelMarginalY P_SX W' y := fun y W' ↦ by
    simp [L_Y, hL_SY, channelMarginalY_apply]
  let G_alt : (α → β → ℝ) → ℝ := fun W' ↦
    ∑ y, ((∑ s, L_SY s y W' * Real.log (L_SY s y W')) -
      (∑ s, L_SY s y W' * Real.log (channelMarginalS P_SX s)) - L_Y y W' * Real.log (L_Y y W'))
  have hev_pos : ∀ᶠ W' in 𝓝 W, ∀ s y, 0 < channelJointOutput P_SX W' s y := by
    rw [Filter.eventually_all]; intro s; rw [Filter.eventually_all]; intro y
    have hcont : Continuous (fun W' : α → β → ℝ ↦ channelJointOutput P_SX W' s y) := by
      simp_rw [← hL_SY s y]; exact (L_SY s y).continuous
    exact hcont.tendsto W (Ioi_mem_nhds (hPSY s y))
  have hev_eq : channelMutualInfo P_SX =ᶠ[𝓝 W] G_alt := by
    filter_upwards [hev_pos] with W' hW'
    have hPY' : ∀ y, 0 < channelMarginalY P_SX W' y := fun y ↦ by
      rw [channelMarginalY_apply]; exact Finset.sum_pos (fun s _ ↦ hW' s y) Finset.univ_nonempty
    simp only [channelMutualInfo_apply, G_alt, hL_SY, hL_Y]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hterm : ∀ s : σ, channelJointOutput P_SX W' s y *
          Real.log (channelJointOutput P_SX W' s y /
            (channelMarginalS P_SX s * channelMarginalY P_SX W' y)) =
        channelJointOutput P_SX W' s y * Real.log (channelJointOutput P_SX W' s y) -
          channelJointOutput P_SX W' s y * Real.log (channelMarginalS P_SX s) -
          channelJointOutput P_SX W' s y * Real.log (channelMarginalY P_SX W' y) := fun s ↦ by
      rw [Real.log_div (hW' s y).ne' (mul_pos (hPS s) (hPY' y)).ne',
        Real.log_mul (hPS s).ne' (hPY' y).ne']; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, ← channelMarginalY_apply]
  have hG_deriv : HasFDerivAt G_alt
      (∑ y : β, ((∑ s : σ, (Real.log (channelJointOutput P_SX W s y) + 1) • L_SY s y) -
        (∑ s : σ, Real.log (channelMarginalS P_SX s) • L_SY s y) -
        (Real.log (channelMarginalY P_SX W y) + 1) • L_Y y)) W := by
    refine HasFDerivAt.fun_sum fun y _ ↦ ?_
    have h1 : HasFDerivAt (fun W' ↦ ∑ s : σ, L_SY s y W' * Real.log (L_SY s y W'))
        (∑ s : σ, (Real.log (channelJointOutput P_SX W s y) + 1) • L_SY s y) W :=
      HasFDerivAt.fun_sum fun s _ ↦ by
        have hml := (Real.hasDerivAt_mul_log (x := L_SY s y W)
          (by rw [hL_SY]; exact (hPSY s y).ne')).hasFDerivAt
        exact (hml.comp W (L_SY s y).hasFDerivAt).congr_fderiv (by
          ext d; simp only [ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.toSpanSingleton_apply, smul_apply, hL_SY, smul_eq_mul, mul_comm])
    have h2 : HasFDerivAt (fun W' ↦ ∑ s : σ, L_SY s y W' * Real.log (channelMarginalS P_SX s))
        (∑ s : σ, Real.log (channelMarginalS P_SX s) • L_SY s y) W :=
      HasFDerivAt.fun_sum fun s _ ↦ by
        simpa [mul_comm] using
          (L_SY s y).hasFDerivAt.mul_const (Real.log (channelMarginalS P_SX s))
    have h3 : HasFDerivAt (fun W' ↦ L_Y y W' * Real.log (L_Y y W'))
        ((Real.log (channelMarginalY P_SX W y) + 1) • L_Y y) W := by
      have hml := (Real.hasDerivAt_mul_log (x := L_Y y W)
        (by rw [hL_Y]; exact (hPY y).ne')).hasFDerivAt
      exact (hml.comp W (L_Y y).hasFDerivAt).congr_fderiv (by
        ext d; simp only [ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.toSpanSingleton_apply, smul_apply, hL_Y, smul_eq_mul, mul_comm])
    exact (h1.sub h2).sub h3
  refine (hG_deriv.congr_of_eventuallyEq hev_eq).congr_fderiv ?_; ext d
  simp only [L_Y, L_SY, FunLike.coe_sum, sub_apply, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, channelEntryProj_apply]
  have hrhs : (∑ x : α, ∑ y : β, (∑ s : σ, P_SX s x * Real.log (channelJointOutput P_SX W s y /
        (channelMarginalS P_SX s * channelMarginalY P_SX W y))) * d x y) =
      ∑ y : β, ∑ s : σ, (Real.log (channelJointOutput P_SX W s y) -
        Real.log (channelMarginalS P_SX s) - Real.log (channelMarginalY P_SX W y)) *
        (∑ x : α, P_SX s x * d x y) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Real.log_div (hPSY s y).ne' (mul_pos (hPS s) (hPY y)).ne',
      Real.log_mul (hPS s).ne' (hPY y).ne']; ring
  rw [hrhs]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ by ring

/-- **Partial derivative of `channelMutualInfo`**: for positive marginal and joint output
probabilities, `∂I(S; Y) / ∂W(x, y) = ∑ s, P_SX s x * Real.log (P_SY(s, y) / (P_S s * P_Y y))`. -/
theorem hasDerivAt_channelMutualInfo {σ α β : Type*} [Fintype σ] [Fintype α] [Fintype β]
    {P_SX : σ → α → ℝ} {W : α → β → ℝ}
    (hPS : ∀ s, 0 < channelMarginalS P_SX s)
    (hPSY : ∀ s y, 0 < channelJointOutput P_SX W s y) (x : α) (y : β) :
    HasDerivAt (fun t : ℝ ↦ channelMutualInfo P_SX (channelPerturb W x y t))
      (∑ s, P_SX s x * Real.log (channelJointOutput P_SX W s y /
        (channelMarginalS P_SX s * channelMarginalY P_SX W y))) 0 := by
  have hW0 : channelPerturb W x y 0 = W := by ext; simp
  refine ((by rw [hW0]; exact hasFDerivAt_channelMutualInfo hPS hPSY :
    HasFDerivAt (channelMutualInfo P_SX) _ (channelPerturb W x y 0)).comp_hasDerivAt 0
      (hasDerivAt_channelPerturb W x y)).congr_deriv ?_
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    channelEntryProj_apply]
  exact sum_mul_channelSingle _ x y

/-- Evaluation of `channelPartialDeriv (channelMutualInfo P_SX)` at positive joint output
probabilities. -/
theorem channelPartialDeriv_channelMutualInfo {σ α β : Type*}
    [Fintype σ] [Fintype α] [Fintype β] {P_SX : σ → α → ℝ} {W : α → β → ℝ}
    (hPS : ∀ s, 0 < channelMarginalS P_SX s)
    (hPSY : ∀ s y, 0 < channelJointOutput P_SX W s y) (x : α) (y : β) :
    channelPartialDeriv (channelMutualInfo P_SX) W x y =
      ∑ s, P_SX s x * Real.log (channelJointOutput P_SX W s y /
        (channelMarginalS P_SX s * channelMarginalY P_SX W y)) :=
  (hasDerivAt_channelMutualInfo hPS hPSY x y).deriv

/-- Fréchet derivative of `channelMutualInfo` at any strictly positive channel `W > 0` for
arbitrary nonnegative `P_SX ≥ 0` (automatically vanishing on zero-marginal secret states). -/
theorem hasFDerivAt_channelMutualInfo_of_pos {σ α β : Type*}
    [Fintype σ] [Fintype α] [Fintype β] {P_SX : σ → α → ℝ} {W : α → β → ℝ}
    (hPSX : ∀ s x, 0 ≤ P_SX s x) (hW_pos : ∀ x y, 0 < W x y) :
    HasFDerivAt (channelMutualInfo P_SX)
      (∑ x, ∑ y, (∑ s, P_SX s x * Real.log (channelJointOutput P_SX W s y /
        (channelMarginalS P_SX s * channelMarginalY P_SX W y))) • channelEntryProj x y) W := by
  classical
  let σ' := {s : σ // 0 < channelMarginalS P_SX s}
  let P' : σ' → α → ℝ := fun s x ↦ P_SX s.1 x
  have hzero : ∀ s : σ, ¬ 0 < channelMarginalS P_SX s → ∀ x, P_SX s x = 0 := fun s hs x ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun x' _ ↦ hPSX s x').mp
      (le_antisymm (not_lt.mp hs) (Finset.sum_nonneg fun x' _ ↦ hPSX s x')) x (Finset.mem_univ x)
  have hsum_sub : ∀ f : σ → ℝ, (∀ s, ¬ 0 < channelMarginalS P_SX s → f s = 0) →
      (∑ s : σ', f s.1) = ∑ s : σ, f s := fun f hf0 ↦ by
    have h0 : (∑ s : {s : σ // ¬ 0 < channelMarginalS P_SX s}, f s.1) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ hf0 s.1 s.2
    rw [← Fintype.sum_subtype_add_sum_subtype (fun s ↦ 0 < channelMarginalS P_SX s) f, h0,
      add_zero]
  have hPY_eq : ∀ (W' : α → β → ℝ) (y : β),
      channelMarginalY P' W' y = channelMarginalY P_SX W' y := fun W' y ↦ by
    simp only [channelMarginalY_apply, channelJointOutput_apply, P']
    exact hsum_sub (fun s ↦ ∑ x, P_SX s x * W' x y) fun s hs ↦ by simp [hzero s hs]
  have hMI_eq : channelMutualInfo (β := β) P' = channelMutualInfo P_SX := by
    ext W'; simp only [channelMutualInfo_apply, channelJointOutput_apply, channelMarginalS_apply,
      hPY_eq, P']
    exact hsum_sub (fun s ↦ ∑ y, (∑ x, P_SX s x * W' x y) *
      Real.log ((∑ x, P_SX s x * W' x y) / ((∑ x, P_SX s x) * channelMarginalY P_SX W' y)))
      fun s hs ↦ by simp [hzero s hs]
  have hPS' : ∀ s : σ', 0 < channelMarginalS P' s := fun s ↦ s.2
  have hPSY' : ∀ (s : σ') (y : β), 0 < channelJointOutput P' W s y := fun s y ↦ by
    have ⟨x₀, _, hx₀⟩ : ∃ x ∈ Finset.univ, 0 < P_SX s.1 x :=
      Finset.exists_lt_of_sum_lt (by simpa using s.2)
    exact lt_of_lt_of_le (mul_pos hx₀ (hW_pos x₀ y))
      (Finset.single_le_sum (fun x _ ↦ mul_nonneg (hPSX s.1 x) (hW_pos x y).le)
        (Finset.mem_univ x₀))
  have hf := hasFDerivAt_channelMutualInfo hPS' hPSY'
  rw [hMI_eq] at hf; refine hf.congr_fderiv ?_
  ext d; simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, channelEntryProj_apply, channelJointOutput_apply, channelMarginalS_apply,
    hPY_eq, P']
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  congr 1
  exact hsum_sub (fun s ↦ P_SX s x * Real.log ((∑ x', P_SX s x' * W x' y) /
    ((∑ x', P_SX s x') * channelMarginalY P_SX W y))) fun s hs ↦ by simp [hzero s hs]

/-- Partial derivative formula for `channelMutualInfo` at any interior channel `W > 0`. -/
theorem channelPartialDeriv_channelMutualInfo_of_pos {σ α β : Type*}
    [Fintype σ] [Fintype α] [Fintype β] {P_SX : σ → α → ℝ} {W : α → β → ℝ}
    (hPSX : ∀ s x, 0 ≤ P_SX s x) (hW_pos : ∀ x y, 0 < W x y) (x : α) (y : β) :
    channelPartialDeriv (channelMutualInfo P_SX) W x y =
      ∑ s, P_SX s x * Real.log (channelJointOutput P_SX W s y /
        (channelMarginalS P_SX s * channelMarginalY P_SX W y)) := by
  rw [channelPartialDeriv_apply]
  have hW0 : channelPerturb W x y 0 = W := by ext; simp
  refine ((by rw [hW0]; exact hasFDerivAt_channelMutualInfo_of_pos hPSX hW_pos :
    HasFDerivAt (channelMutualInfo P_SX) _ (channelPerturb W x y 0)).comp_hasDerivAt 0
      (hasDerivAt_channelPerturb W x y)).deriv.trans ?_
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    channelEntryProj_apply]
  exact sum_mul_channelSingle _ x y

/-- Feasible set `{W ∈ channelSimplex α β | channelMutualInfo P_SX W ≤ ℓ}` for finite
leakage-constrained observer design. -/
def leakageFeasibleSet {σ α β : Type*} [Fintype σ] [Fintype α] [Fintype β]
    (P_SX : σ → α → ℝ) (ℓ : ℝ) : Set (α → β → ℝ) :=
  {W ∈ channelSimplex α β | channelMutualInfo P_SX W ≤ ℓ}

/-- Definitional unfolding of `leakageFeasibleSet`. -/
theorem leakageFeasibleSet_def {σ α β : Type*} [Fintype σ] [Fintype α] [Fintype β]
    (P_SX : σ → α → ℝ) (ℓ : ℝ) :
    leakageFeasibleSet P_SX ℓ = {W ∈ channelSimplex α β | channelMutualInfo P_SX W ≤ ℓ} := by rfl

/-- Membership characterization for `leakageFeasibleSet`. -/
@[simp, grind =] theorem mem_leakageFeasibleSet_iff {σ α β : Type*}
    [Fintype σ] [Fintype α] [Fintype β] (P_SX : σ → α → ℝ) (ℓ : ℝ) {W : α → β → ℝ} :
    W ∈ leakageFeasibleSet P_SX ℓ ↔ IsChannelMatrix W ∧ channelMutualInfo P_SX W ≤ ℓ := by
  simp [leakageFeasibleSet_def]

private lemma fderiv_le_sub_of_convexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {f : E → ℝ} {x y : E} {f' : StrongDual ℝ E}
    (hconv : ConvexOn ℝ S f) (hx : x ∈ S) (hy : y ∈ S) (hf : HasFDerivAt f f' x) :
    f' (y - x) ≤ f y - f x := by
  let γ : ℝ → E := fun t ↦ x + t • (y - x)
  have hγ_deriv : HasDerivAt γ (y - x) 0 := by
    simpa only [id_eq, one_smul, zero_smul, add_zero] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
  have hγ0 : γ 0 = x := by simp [γ]
  have hcomp : HasDerivAt (f ∘ γ) (f' (y - x)) 0 :=
    HasFDerivAt.comp_hasDerivAt 0 (by rw [hγ0]; exact hf) hγ_deriv
  have hslope : Tendsto (fun t : ℝ ↦ (f (γ t) - f x) / t) (𝓝[>] (0 : ℝ)) (𝓝 (f' (y - x))) := by
    refine ((hasDerivAt_iff_tendsto_slope.mp hcomp).mono_left
      (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _; simp [slope_def_field, γ]
  refine le_of_tendsto hslope ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
  have hcomb : γ t = (1 - t) • x + t • y := by simp [γ, sub_smul, smul_sub]; abel
  have hle := hconv.2 hx hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
  simp only [← hcomb, smul_eq_mul] at hle; rw [div_le_iff₀ ht.1]; linarith

/-- **KKT necessity for finite leakage-constrained observer design** at any interior local
maximizer `W_star` under Slater's strict feasibility condition `I(S; Y)(W₀) < ℓ`. -/
theorem kkt_finite_leakage_design_of_isLocalMaxOn {σ α β : Type*}
    [Fintype σ] [Fintype α] [Fintype β]
    {P_SX : σ → α → ℝ} {U : (α → β → ℝ) → ℝ} {ℓ : ℝ} {W_star : α → β → ℝ}
    (hPSX : ∀ s x, 0 ≤ P_SX s x) (hU_diff : DifferentiableAt ℝ U W_star)
    (hslater : ∃ W₀ ∈ channelSimplex α β, channelMutualInfo P_SX W₀ < ℓ)
    (hW_star : W_star ∈ leakageFeasibleSet P_SX ℓ) (hW_pos : ∀ x y, 0 < W_star x y)
    (hmax : IsLocalMaxOn U (leakageFeasibleSet P_SX ℓ) W_star) :
    ∃ (lam : ℝ) (ν : α → ℝ), 0 ≤ lam ∧
      lam * (channelMutualInfo P_SX W_star - ℓ) = 0 ∧
      (∀ x y, channelPartialDeriv U W_star x y -
        lam * channelPartialDeriv (channelMutualInfo P_SX) W_star x y - ν x = 0) ∧
      (∀ x y, channelPartialDeriv U W_star x y -
        lam * (∑ s, P_SX s x * Real.log (channelJointOutput P_SX W_star s y /
          (channelMarginalS P_SX s * channelMarginalY P_SX W_star y))) - ν x = 0) := by
  classical
  rw [mem_leakageFeasibleSet_iff] at hW_star
  let dU : StrongDual ℝ (α → β → ℝ) :=
    ∑ x, ∑ y, channelPartialDeriv U W_star x y • channelEntryProj x y
  let dI : StrongDual ℝ (α → β → ℝ) :=
    ∑ x, ∑ y, channelPartialDeriv (channelMutualInfo P_SX) W_star x y • channelEntryProj x y
  have hU_fderiv : HasFDerivAt U dU W_star := hasFDerivAt_eq_sum_channelPartialDeriv hU_diff
  have hpart_eq := channelPartialDeriv_channelMutualInfo_of_pos hPSX hW_pos
  have hI_fderiv : HasFDerivAt (channelMutualInfo P_SX) dI W_star :=
    (hasFDerivAt_channelMutualInfo_of_pos hPSX hW_pos).congr_fderiv
      (by ext d; simp_rw [← hpart_eq]; rfl)
  let rowSum : α → StrongDual ℝ (α → β → ℝ) := fun x ↦ ∑ y, channelEntryProj x y
  let I_leak := {_u : Unit // channelMutualInfo P_SX W_star = ℓ}
  let f : (α ⊕ α ⊕ I_leak) → StrongDual ℝ (α → β → ℝ) :=
    Sum.elim rowSum (Sum.elim (fun x ↦ -rowSum x) (fun _ ↦ -dI))
  have hfarkas : ∀ d : α → β → ℝ, (∀ k, 0 ≤ f k d) → 0 ≤ (-dU) d := by
    intro d hd; obtain ⟨W₀, hW₀_mem, hW₀_lt⟩ := hslater
    rw [mem_channelSimplex_iff] at hW₀_mem
    have hrow_zero : ∀ x, ∑ y, d x y = 0 := fun x ↦ le_antisymm
      (by simpa [f, rowSum] using hd (Sum.inr (Sum.inl x)))
      (by simpa [f, rowSum] using hd (Sum.inl x))
    have hleak_dir : channelMutualInfo P_SX W_star = ℓ → dI d ≤ 0 := fun hact ↦ by
      simpa [f] using hd (Sum.inr (Sum.inr ⟨(), hact⟩))
    have heps : ∀ ε : ℝ, 0 < ε → 0 ≤ (-dU) (d + ε • (W₀ - W_star)) := fun ε hε ↦ by
      let d_eps := d + ε • (W₀ - W_star)
      let γ : ℝ → α → β → ℝ := fun t ↦ W_star + t • d_eps
      have hγ0 : γ 0 = W_star := by simp [γ]
      have hγ_deriv : HasDerivAt γ d_eps 0 := by
        simpa only [id_eq, one_smul, zero_smul, add_zero] using
          ((hasDerivAt_id (0 : ℝ)).smul_const d_eps).const_add W_star
      have hγ_row : ∀ t x, ∑ y, γ t x y = 1 := fun t x ↦ by
        simp only [γ, d_eps, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        have hsub : ∑ y, (W₀ x y - W_star x y) = 0 := by
          rw [Finset.sum_sub_distrib, hW₀_mem.sum_eq_one x, hW_star.1.sum_eq_one x, sub_self]
        have heps_sum : ∑ y, (W_star x y + t * (d x y + ε * (W₀ x y - W_star x y))) =
            (∑ y, W_star x y) + t * (∑ y, d x y) + (t * ε) * ∑ y, (W₀ x y - W_star x y) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun y _ ↦ by ring
        rw [heps_sum, hW_star.1.sum_eq_one x, hrow_zero x, hsub]; ring
      have hγ_nn : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ x y, 0 ≤ γ t x y := by
        rw [Filter.eventually_all]; intro x; rw [Filter.eventually_all]; intro y
        have hcont : ContinuousAt (fun t : ℝ ↦ γ t x y) 0 := by dsimp [γ]; fun_prop
        have htend : Tendsto (fun t : ℝ ↦ γ t x y) (𝓝[>] 0) (𝓝 (W_star x y)) := by
          simpa [γ] using hcont.tendsto.mono_left nhdsWithin_le_nhds
        exact (htend.eventually (Ioi_mem_nhds (hW_pos x y))).mono fun _ ht ↦ ht.le
      have hγ_leak : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), channelMutualInfo P_SX (γ t) ≤ ℓ := by
        by_cases hact : channelMutualInfo P_SX W_star = ℓ
        · have hdI_W₀ : dI (W₀ - W_star) ≤ channelMutualInfo P_SX W₀ - ℓ := by
            rw [← hact]
            exact fderiv_le_sub_of_convexOn (convexOn_channelMutualInfo hPSX)
              (mem_channelSimplex_iff.mpr hW_star.1) (mem_channelSimplex_iff.mpr hW₀_mem)
              hI_fderiv
          have hdI_neg : dI d_eps < 0 := by
            rw [show dI d_eps = dI d + ε * dI (W₀ - W_star) by
              simp [d_eps, map_add, map_smul, smul_eq_mul]]
            nlinarith [hleak_dir hact, lt_of_le_of_lt hdI_W₀ (sub_neg.mpr hW₀_lt)]
          have hI_comp : HasDerivAt (channelMutualInfo P_SX ∘ γ) (dI d_eps) 0 :=
            HasFDerivAt.comp_hasDerivAt 0 (by rw [hγ0]; exact hI_fderiv) hγ_deriv
          have hslopeI : Tendsto (fun t : ℝ ↦ (channelMutualInfo P_SX (γ t) - ℓ) / t)
              (𝓝[>] (0 : ℝ)) (𝓝 (dI d_eps)) := by
            refine ((hasDerivAt_iff_tendsto_slope.mp hI_comp).mono_left
              (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)).congr' ?_
            filter_upwards [self_mem_nhdsWithin] with t _
            simp only [slope_def_field, Function.comp_apply, sub_zero, γ, zero_smul, add_zero,
              hact]
          filter_upwards [hslopeI.eventually (Iio_mem_nhds hdI_neg), self_mem_nhdsWithin]
            with t ht (ht0 : 0 < t)
          have hmul := mul_neg_of_neg_of_pos ht ht0
          rw [div_mul_cancel₀ _ ht0.ne'] at hmul; linarith
        · have hI_cont : ContinuousAt (channelMutualInfo P_SX ∘ γ) 0 :=
            (HasFDerivAt.comp_hasDerivAt 0 (by rw [hγ0]; exact hI_fderiv) hγ_deriv).continuousAt
          have htend : Tendsto (channelMutualInfo P_SX ∘ γ) (𝓝[>] 0)
              (𝓝 (channelMutualInfo P_SX W_star)) := by
            simpa [γ] using hI_cont.tendsto.mono_left nhdsWithin_le_nhds
          exact (htend.eventually (Iio_mem_nhds (lt_of_le_of_ne hW_star.2 hact))).mono
            fun _ ht ↦ ht.le
      have hγ_feas : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), γ t ∈ leakageFeasibleSet P_SX ℓ := by
        filter_upwards [hγ_nn, hγ_leak] with t hnn hlk
        exact (mem_leakageFeasibleSet_iff P_SX ℓ).mpr ⟨⟨hnn, hγ_row t⟩, hlk⟩
      have hU_comp : HasDerivAt (U ∘ γ) (dU d_eps) 0 :=
        HasFDerivAt.comp_hasDerivAt 0 (by rw [hγ0]; exact hU_fderiv) hγ_deriv
      have hslopeU : Tendsto (fun t : ℝ ↦ (U W_star - U (γ t)) / t)
          (𝓝[>] (0 : ℝ)) (𝓝 ((-dU) d_eps)) := by
        refine ((hasDerivAt_iff_tendsto_slope.mp hU_comp.neg).mono_left
          (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t _
        simp only [slope_def_field, Function.comp_apply, Pi.neg_apply, sub_zero,
          γ, zero_smul, add_zero]; ring
      have htend_γ : Tendsto γ (𝓝[>] 0) (𝓝[leakageFeasibleSet P_SX ℓ] W_star) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨by simpa [γ] using hγ_deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, hγ_feas⟩
      refine ge_of_tendsto hslopeU ?_
      filter_upwards [htend_γ.eventually hmax, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
      exact div_nonneg (sub_nonneg.mpr ht) ht0.le
    by_contra hlt; push Not at hlt
    let g := -dU; change g d < 0 at hlt
    let ε : ℝ := (-g d) / (2 * (|g (W₀ - W_star)| + 1))
    have hden_pos : 0 < 2 * (|g (W₀ - W_star)| + 1) := by positivity
    have hε_pos : 0 < ε := div_pos (neg_pos.mpr hlt) hden_pos
    have hge : 0 ≤ g (d + ε • (W₀ - W_star)) := heps ε hε_pos
    rw [map_add, map_smul, smul_eq_mul] at hge
    have hmul_le : ε * |g (W₀ - W_star)| ≤ (-g d) / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hden_pos zero_lt_two]
      nlinarith [abs_nonneg (g (W₀ - W_star))]
    linarith [(mul_le_mul_of_nonneg_left (le_abs_self _) hε_pos.le).trans hmul_le]
  obtain ⟨mult, hmult_nn, hmult_sum⟩ :=
    Optimization.exists_nonneg_sum_smul_eq_of_forall_nonneg f (-dU) hfarkas
  let lam : ℝ :=
    if h : channelMutualInfo P_SX W_star = ℓ then mult (Sum.inr (Sum.inr ⟨(), h⟩)) else 0
  let ν : α → ℝ := fun x ↦ mult (Sum.inr (Sum.inl x)) - mult (Sum.inl x)
  have hstat : ∀ x y, channelPartialDeriv U W_star x y -
      lam * channelPartialDeriv (channelMutualInfo P_SX) W_star x y - ν x = 0 := by
    intro x y
    have heval := DFunLike.congr_fun hmult_sum (channelSingle x y)
    simp only [f, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      add_apply, neg_apply, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] at heval
    have hdU_xy : dU (channelSingle x y) = channelPartialDeriv U W_star x y := by
      simp only [dU, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, channelEntryProj_apply]; exact sum_mul_channelSingle _ x y
    have hdI_xy : dI (channelSingle x y) =
        channelPartialDeriv (channelMutualInfo P_SX) W_star x y := by
      simp only [dI, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, channelEntryProj_apply]; exact sum_mul_channelSingle _ x y
    have hrow_xy : ∀ g : α → ℝ, (∑ x', g x' * rowSum x' (channelSingle x y)) = g x := fun g ↦ by
      simp only [rowSum, FunLike.coe_sum, Finset.sum_apply, channelEntryProj_apply,
        Finset.mul_sum]
      simpa using sum_mul_channelSingle (fun x' _ ↦ g x') x y
    have hrow_neg_xy : (∑ x', mult (Sum.inr (Sum.inl x')) * -rowSum x' (channelSingle x y)) =
        -mult (Sum.inr (Sum.inl x)) := by simp_rw [mul_neg, Finset.sum_neg_distrib, hrow_xy]
    have hleak_xy : (∑ u : I_leak, mult (Sum.inr (Sum.inr u)) * -dI (channelSingle x y)) =
        -(lam * channelPartialDeriv (channelMutualInfo P_SX) W_star x y) := by
      rw [hdI_xy]; dsimp only [lam]; split_ifs with hact
      · rw [Finset.sum_eq_single ⟨(), hact⟩]
        · ring
        · intro u _ hu; exact (hu (Subsingleton.elim u ⟨(), hact⟩)).elim
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · rw [Finset.sum_eq_zero fun u _ ↦ (hact u.2).elim, zero_mul, neg_zero]
    rw [hrow_xy, hrow_neg_xy, hleak_xy, hdU_xy] at heval; dsimp [ν]; linarith
  refine ⟨lam, ν, ?_, ?_, hstat, fun x y ↦ by rw [← hpart_eq x y]; exact hstat x y⟩
  · dsimp only [lam]; split_ifs <;> [exact hmult_nn _; exact le_rfl]
  · dsimp only [lam]; split_ifs with hact
    · rw [sub_eq_zero.mpr hact, mul_zero]
    · rw [zero_mul]

/-- **KKT form for finite leakage design**: for concave differentiable utility `U` on
`channelSimplex α β`, strictly feasible Slater channel `I(S; Y)(W₀) < ℓ`, and an interior feasible
channel `W_star`, global optimality of `W_star` is equivalent to existence of `lam ≥ 0` and row
multipliers `ν : α → ℝ` satisfying complementary slackness and the KKT stationarity equations. -/
theorem kkt_finite_leakage_design {σ α β : Type*} [Fintype σ] [Fintype α] [Fintype β]
    {P_SX : σ → α → ℝ} {U : (α → β → ℝ) → ℝ} {ℓ : ℝ} {W_star : α → β → ℝ}
    (hPSX : ∀ s x, 0 ≤ P_SX s x) (hU_conc : ConcaveOn ℝ (channelSimplex α β) U)
    (hU_diff : DifferentiableAt ℝ U W_star)
    (hslater : ∃ W₀ ∈ channelSimplex α β, channelMutualInfo P_SX W₀ < ℓ)
    (hW_star : W_star ∈ leakageFeasibleSet P_SX ℓ) (hW_pos : ∀ x y, 0 < W_star x y) :
    IsMaxOn U (leakageFeasibleSet P_SX ℓ) W_star ↔
      ∃ (lam : ℝ) (ν : α → ℝ), 0 ≤ lam ∧
        lam * (channelMutualInfo P_SX W_star - ℓ) = 0 ∧
        ∀ x y, channelPartialDeriv U W_star x y -
          lam * channelPartialDeriv (channelMutualInfo P_SX) W_star x y - ν x = 0 := by
  constructor
  · intro hmax
    obtain ⟨lam, ν, hlam, hcompl, hstat, _⟩ := kkt_finite_leakage_design_of_isLocalMaxOn
      hPSX hU_diff hslater hW_star hW_pos hmax.isLocalMaxOn
    exact ⟨lam, ν, hlam, hcompl, hstat⟩
  · rintro ⟨lam, ν, hlam, hcompl, hstat⟩ W hW
    change U W ≤ U W_star; rw [mem_leakageFeasibleSet_iff] at hW_star hW
    have hU_fderiv := hasFDerivAt_eq_sum_channelPartialDeriv hU_diff
    have hpart_eq := channelPartialDeriv_channelMutualInfo_of_pos hPSX hW_pos
    have hI_fderiv : HasFDerivAt (channelMutualInfo P_SX)
        (∑ x, ∑ y, channelPartialDeriv (channelMutualInfo P_SX) W_star x y •
          channelEntryProj x y) W_star :=
      (hasFDerivAt_channelMutualInfo_of_pos hPSX hW_pos).congr_fderiv
        (by ext d; simp_rw [← hpart_eq])
    have hU_sub := fderiv_le_sub_of_convexOn hU_conc.neg
      (mem_channelSimplex_iff.mpr hW_star.1) (mem_channelSimplex_iff.mpr hW.1) hU_fderiv.neg
    have hI_sub := fderiv_le_sub_of_convexOn (convexOn_channelMutualInfo hPSX)
      (mem_channelSimplex_iff.mpr hW_star.1) (mem_channelSimplex_iff.mpr hW.1) hI_fderiv
    have hd_sum : (∑ x, ∑ y, channelPartialDeriv U W_star x y * (W x y - W_star x y)) =
        lam * ∑ x, ∑ y, channelPartialDeriv (channelMutualInfo P_SX) W_star x y *
          (W x y - W_star x y) := by
      have h1 : ∀ x y, channelPartialDeriv U W_star x y =
          lam * channelPartialDeriv (channelMutualInfo P_SX) W_star x y + ν x :=
        fun x y ↦ by linarith [hstat x y]
      simp_rw [h1, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      have hν0 : (∑ x : α, ν x * ∑ y : β, (W x y - W_star x y)) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          rw [Finset.sum_sub_distrib, hW.1.sum_eq_one x, hW_star.1.sum_eq_one x, sub_self,
            mul_zero]
      rw [hν0, add_zero, Finset.mul_sum]
    simp only [neg_apply, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.neg_apply,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul, channelEntryProj_apply] at hU_sub hI_sub
    have hle2 := mul_le_mul_of_nonneg_left hI_sub hlam
    have hle3 : lam * (channelMutualInfo P_SX W - channelMutualInfo P_SX W_star) ≤ 0 := by
      rw [show lam * (channelMutualInfo P_SX W - channelMutualInfo P_SX W_star) =
        lam * (channelMutualInfo P_SX W - ℓ) - lam * (channelMutualInfo P_SX W_star - ℓ) by ring,
        hcompl, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos hlam (sub_nonpos.mpr hW.2)
    linarith [hU_sub, hd_sum, hle2, hle3]

/-- Non-degenerate (`σ = Bool`, `α = Bool`, `β = Bool`) joint-hypothesis witness for
`kkt_finite_leakage_design` with uniform correlated `P_SX s x = (if s = x then 1 / 2 else 0)`,
constant utility `U ≡ 0`, uniform independent channel `W_star _ _ = 1 / 2`, and leakage budget
`ℓ = 1`: verifies `channelMutualInfo P_SX W_star = 0 < 1`, Slater feasibility at `W_star`,
optimality of `W_star`, and multiplier existence via `kkt_finite_leakage_design`. -/
theorem kkt_finite_leakage_design_nondegenerate_witness :
    let P_SX : Bool → Bool → ℝ := fun s x ↦ if s = x then (1 / 2 : ℝ) else 0
    let U : (Bool → Bool → ℝ) → ℝ := fun _ ↦ 0
    let W_star : Bool → Bool → ℝ := fun _ _ ↦ (1 / 2 : ℝ)
    channelMutualInfo P_SX W_star = 0 ∧
      ∃ (lam : ℝ) (ν : Bool → ℝ), 0 ≤ lam ∧
        lam * (channelMutualInfo P_SX W_star - 1) = 0 ∧
        ∀ x y, channelPartialDeriv U W_star x y -
          lam * channelPartialDeriv (channelMutualInfo P_SX) W_star x y - ν x = 0 := by
  intro P_SX U W_star
  have hPSX : ∀ s x : Bool, 0 ≤ P_SX s x := fun s x ↦ by
    dsimp [P_SX]; split_ifs <;> norm_num
  have hjoint : ∀ s y : Bool, channelJointOutput P_SX W_star s y = 1 / 4 := fun s y ↦ by
    cases s <;> simp [channelJointOutput_apply, P_SX, W_star] <;> norm_num
  have hmargS : ∀ s : Bool, channelMarginalS P_SX s = 1 / 2 := fun s ↦ by
    cases s <;> simp [channelMarginalS_apply, P_SX]
  have hmargY : ∀ y : Bool, channelMarginalY P_SX W_star y = 1 / 2 := fun y ↦ by
    rw [channelMarginalY_apply]; simp only [hjoint, Fintype.sum_bool]; norm_num
  have hMI : channelMutualInfo P_SX W_star = 0 := by
    simp only [channelMutualInfo_apply, hjoint, hmargS, hmargY]
    norm_num
  have hW_chan : IsChannelMatrix W_star :=
    isChannelMatrix_iff.mpr ⟨fun _ _ ↦ by norm_num, fun _ ↦ by simp [W_star]⟩
  have hW_feas : W_star ∈ leakageFeasibleSet P_SX 1 :=
    (mem_leakageFeasibleSet_iff P_SX 1).mpr ⟨hW_chan, by linarith⟩
  have hU_conc : ConcaveOn ℝ (channelSimplex Bool Bool) U :=
    ⟨convex_channelSimplex Bool Bool, fun _ _ _ _ _ _ _ _ _ ↦ by simp [U]⟩
  have hmax : IsMaxOn U (leakageFeasibleSet P_SX 1) W_star := fun _ _ ↦ le_rfl
  exact ⟨hMI, (kkt_finite_leakage_design hPSX hU_conc (differentiableAt_const (0 : ℝ))
    ⟨W_star, (mem_channelSimplex_iff (α := Bool) (β := Bool)).mpr hW_chan, by linarith⟩
    hW_feas (fun _ _ ↦ by norm_num)).mp hmax⟩

end LeakageKKT

/-! ### Dynamic Robust Observer Control and Bellman Monotonicity -/

section DynamicObserverControl

/-- Single-stage robust Bellman operator
`(ℬ V)(s) = sup_{w ∈ 𝒲 s} inf_{a ∈ 𝒜 s} (r(s, w, a) - lam * ell(s, w, a) + 𝔼[V | s, w, a])`. -/
noncomputable def bellmanStep {S WAct AAct : Type*} [Fintype S]
    (r ell : S → WAct → AAct → ℝ) (lam : ℝ) (P : S → WAct → AAct → PMF S)
    (𝒲 : S → Set WAct) (𝒜 : S → Set AAct) (V_next : S → ℝ) (s : S) : ℝ :=
  sSup ((fun w ↦ sInf ((fun a ↦
    r s w a - lam * ell s w a + ∑ s', (P s w a s').toReal * V_next s') '' 𝒜 s)) '' 𝒲 s)

/-- Definitional unfolding of `bellmanStep`. -/
theorem bellmanStep_def {S WAct AAct : Type*} [Fintype S]
    (r ell : S → WAct → AAct → ℝ) (lam : ℝ) (P : S → WAct → AAct → PMF S)
    (𝒲 : S → Set WAct) (𝒜 : S → Set AAct) :
    bellmanStep r ell lam P 𝒲 𝒜 = fun V_next s ↦
      sSup ((fun w ↦ sInf ((fun a ↦
        r s w a - lam * ell s w a + ∑ s', (P s w a s').toReal * V_next s') '' 𝒜 s)) '' 𝒲 s) := by
  rfl

/-- Evaluation of `bellmanStep`. -/
@[simp, grind =] theorem bellmanStep_apply {S WAct AAct : Type*} [Fintype S]
    (r ell : S → WAct → AAct → ℝ) (lam : ℝ) (P : S → WAct → AAct → PMF S)
    (𝒲 : S → Set WAct) (𝒜 : S → Set AAct) (V_next : S → ℝ) (s : S) :
    bellmanStep r ell lam P 𝒲 𝒜 V_next s =
      sSup ((fun w ↦ sInf ((fun a ↦
        r s w a - lam * ell s w a + ∑ s', (P s w a s').toReal * V_next s') '' 𝒜 s)) '' 𝒲 s) := by
  rfl

/-- Finite-horizon robust observer-control Bellman value `V_t(s)` defined by backward iteration
over `T - t` steps from terminal value `V_T`. -/
noncomputable def bellmanValue {S WAct AAct : Type*} [Fintype S]
    (r ell : S → WAct → AAct → ℝ) (lam : ℝ) (P : S → WAct → AAct → PMF S)
    (𝒜 : S → Set AAct) (V_T : S → ℝ) (T : ℕ) (𝒲 : S → Set WAct) (t : ℕ) (s : S) : ℝ :=
  ((bellmanStep r ell lam P 𝒲 𝒜)^[T - t] V_T) s

/-- Definitional unfolding of `bellmanValue`. -/
theorem bellmanValue_def {S WAct AAct : Type*} [Fintype S]
    (r ell : S → WAct → AAct → ℝ) (lam : ℝ) (P : S → WAct → AAct → PMF S)
    (𝒜 : S → Set AAct) (V_T : S → ℝ) (T : ℕ) (𝒲 : S → Set WAct) :
    bellmanValue r ell lam P 𝒜 V_T T 𝒲 =
      fun t s ↦ ((bellmanStep r ell lam P 𝒲 𝒜)^[T - t] V_T) s := by rfl

/-- Evaluation of `bellmanValue`. -/
@[grind =] theorem bellmanValue_apply {S WAct AAct : Type*} [Fintype S]
    (r ell : S → WAct → AAct → ℝ) (lam : ℝ) (P : S → WAct → AAct → PMF S)
    (𝒜 : S → Set AAct) (V_T : S → ℝ) (T : ℕ) (𝒲 : S → Set WAct) (t : ℕ) (s : S) :
    bellmanValue r ell lam P 𝒜 V_T T 𝒲 t s =
      ((bellmanStep r ell lam P 𝒲 𝒜)^[T - t] V_T) s := by rfl

/-- Terminal boundary condition `V_T(s)` of `bellmanValue` at `t = T`. -/
@[simp, grind =] theorem bellmanValue_terminal {S WAct AAct : Type*} [Fintype S]
    (r ell : S → WAct → AAct → ℝ) (lam : ℝ) (P : S → WAct → AAct → PMF S)
    (𝒜 : S → Set AAct) (V_T : S → ℝ) (T : ℕ) (𝒲 : S → Set WAct) (s : S) :
    bellmanValue r ell lam P 𝒜 V_T T 𝒲 T s = V_T s := by simp [bellmanValue_apply]

/-- Backward recursion step `V_t(s) = bellmanStep ... (V_{t + 1}) s` for `t < T`. -/
theorem bellmanValue_step {S WAct AAct : Type*} [Fintype S]
    (r ell : S → WAct → AAct → ℝ) (lam : ℝ) (P : S → WAct → AAct → PMF S)
    (𝒜 : S → Set AAct) (V_T : S → ℝ) {T t : ℕ} (ht : t < T) (𝒲 : S → Set WAct) (s : S) :
    bellmanValue r ell lam P 𝒜 V_T T 𝒲 t s =
      bellmanStep r ell lam P 𝒲 𝒜 (bellmanValue r ell lam P 𝒜 V_T T 𝒲 (t + 1)) s := by
  have hsub : T - t = (T - (t + 1)) + 1 := by omega
  rw [bellmanValue_apply, hsub, Function.iterate_succ_apply']; rfl

private lemma bellmanStep_mono {S WAct AAct : Type*} [Fintype S] [Finite WAct] [Finite AAct]
    (r ell : S → WAct → AAct → ℝ) (lam : ℝ) (P : S → WAct → AAct → PMF S)
    {𝒲 𝒲' : S → Set WAct} {𝒜 : S → Set AAct}
    (h𝒲_ne : ∀ s, (𝒲 s).Nonempty) (h𝒜_ne : ∀ s, (𝒜 s).Nonempty)
    (hsub : ∀ s, 𝒲 s ⊆ 𝒲' s) {V₁ V₂ : S → ℝ} (hV : ∀ s, V₁ s ≤ V₂ s) (s : S) :
    bellmanStep r ell lam P 𝒲 𝒜 V₁ s ≤ bellmanStep r ell lam P 𝒲' 𝒜 V₂ s := by
  rw [bellmanStep_apply, bellmanStep_apply]
  let Q₁ : WAct → AAct → ℝ := fun w a ↦ r s w a - lam * ell s w a +
    ∑ s', (P s w a s').toReal * V₁ s'
  let Q₂ : WAct → AAct → ℝ := fun w a ↦ r s w a - lam * ell s w a +
    ∑ s', (P s w a s').toReal * V₂ s'
  have hbdd_sup : BddAbove ((fun w ↦ sInf (Q₂ w '' 𝒜 s)) '' 𝒲' s) :=
    Set.Finite.bddAbove (Set.toFinite _)
  refine csSup_le ((h𝒲_ne s).image _) ?_; rintro _ ⟨w, hw, rfl⟩
  have hmin_le : sInf (Q₁ w '' 𝒜 s) ≤ sInf (Q₂ w '' 𝒜 s) := by
    have hbdd_inf : BddBelow (Q₁ w '' 𝒜 s) := Set.Finite.bddBelow (Set.toFinite _)
    refine le_csInf ((h𝒜_ne s).image _) ?_; rintro _ ⟨a, ha, rfl⟩
    refine (csInf_le hbdd_inf ⟨a, ha, rfl⟩).trans ?_
    dsimp [Q₁, Q₂]; gcongr with s'; exact hV s'
  exact hmin_le.trans (le_csSup hbdd_sup ⟨w, hsub s hw, rfl⟩)

/-- **Monotone value under observer enrichment**: enlarging the defender's available observer
actions `𝒲 s ⊆ 𝒲' s` at every state cannot decrease `bellmanValue` at any stage `t`. -/
theorem dynamic_observer_control_monotone {S WAct AAct : Type*}
    [Fintype S] [Finite WAct] [Finite AAct]
    (r ell : S → WAct → AAct → ℝ) (lam : ℝ) (P : S → WAct → AAct → PMF S)
    {𝒜 : S → Set AAct} (V_T : S → ℝ) (T : ℕ) {𝒲 𝒲' : S → Set WAct}
    (h𝒲_ne : ∀ s, (𝒲 s).Nonempty) (h𝒜_ne : ∀ s, (𝒜 s).Nonempty)
    (hsub : ∀ s, 𝒲 s ⊆ 𝒲' s) (t : ℕ) (s : S) :
    bellmanValue r ell lam P 𝒜 V_T T 𝒲 t s ≤ bellmanValue r ell lam P 𝒜 V_T T 𝒲' t s := by
  suffices ∀ (k : ℕ) (s' : S),
      ((bellmanStep r ell lam P 𝒲 𝒜)^[k] V_T) s' ≤
        ((bellmanStep r ell lam P 𝒲' 𝒜)^[k] V_T) s' from this (T - t) s
  intro k; induction k with
  | zero => intro _; exact le_rfl
  | succ k ih =>
    intro s'; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact bellmanStep_mono r ell lam P h𝒲_ne h𝒜_ne hsub ih s'

end DynamicObserverControl

/-! ### Observer-Row Design Audit on the 3D LTI Template -/

section ObserverRowAudit

/-- Candidate velocity sensor row `[0, 1, 0]` in the 3-row audit library. -/
def velocityRow : Fin 3 → ℝ := ![0, 1, 0]

/-- Definitional unfolding of `velocityRow`. -/
theorem velocityRow_def : velocityRow = (![0, 1, 0] : Fin 3 → ℝ) := by rfl

/-- Coordinate evaluation of `velocityRow`. -/
@[simp, grind =] theorem velocityRow_apply (j : Fin 3) :
    velocityRow j = (![0, 1, 0] : Fin 3 → ℝ) j := by rfl

/-- Candidate hidden-coordinate sensor row `[0, 0, 1]` in the 3-row audit library. -/
def hiddenRow : Fin 3 → ℝ := ![0, 0, 1]

/-- Definitional unfolding of `hiddenRow`. -/
theorem hiddenRow_def : hiddenRow = (![0, 0, 1] : Fin 3 → ℝ) := by rfl

/-- Coordinate evaluation of `hiddenRow`. -/
@[simp, grind =] theorem hiddenRow_apply (j : Fin 3) :
    hiddenRow j = (![0, 0, 1] : Fin 3 → ℝ) j := by rfl

/-- Candidate mixed sensor row `[0, 1, 1]` in the 3-row audit library. -/
def mixedRow : Fin 3 → ℝ := ![0, 1, 1]

/-- Definitional unfolding of `mixedRow`. -/
theorem mixedRow_def : mixedRow = (![0, 1, 1] : Fin 3 → ℝ) := by rfl

/-- Coordinate evaluation of `mixedRow`. -/
@[simp, grind =] theorem mixedRow_apply (j : Fin 3) :
    mixedRow j = (![0, 1, 1] : Fin 3 → ℝ) j := by rfl

/-- Indexed 3-row candidate sensor library `(velocityRow, hiddenRow, mixedRow)`. -/
def sensorLibraryRow : Fin 3 → Fin 3 → ℝ := ![velocityRow, hiddenRow, mixedRow]

/-- Definitional unfolding of `sensorLibraryRow`. -/
theorem sensorLibraryRow_def : sensorLibraryRow = ![velocityRow, hiddenRow, mixedRow] := by rfl

/-- Evaluation of `sensorLibraryRow`. -/
@[simp, grind =] theorem sensorLibraryRow_apply (i j : Fin 3) :
    sensorLibraryRow i j =
      (![velocityRow, hiddenRow, mixedRow] : Fin 3 → Fin 3 → ℝ) i j := by rfl

/-- Candidate sensor costs `(2 / 5, 7 / 10, 1)` (`0.40`, `0.70`, `1.00`) for the 3-row library. -/
noncomputable def sensorLibraryCost : Fin 3 → ℝ := ![2 / 5, 7 / 10, 1]

/-- Definitional unfolding of `sensorLibraryCost`. -/
theorem sensorLibraryCost_def : sensorLibraryCost = (![2 / 5, 7 / 10, 1] : Fin 3 → ℝ) := by rfl

/-- Evaluation of `sensorLibraryCost`. -/
@[simp, grind =] theorem sensorLibraryCost_apply (i : Fin 3) :
    sensorLibraryCost i = (![2 / 5, 7 / 10, 1] : Fin 3 → ℝ) i := by rfl

/-- Appending `hiddenRow` to `ltiTemplateC0` recovers `ltiTemplateC1`. -/
theorem appendRow_ltiTemplateC0_hiddenRow :
    appendRow ltiTemplateC0 hiddenRow = ltiTemplateC1 := by
  rw [hiddenRow_def, ← ltiTemplateC1_eq_appendRow]

/-- Regularized horizon-`3` LTI audit information matrix
`𝒪_3(C)ᵀ 𝒪_3(C) + (10 ^ (-6 : ℤ)) • 1` on `ltiTemplateA`. -/
noncomputable def auditInfoMatrix {p : ℕ} (C : Matrix (Fin p) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (observabilityStackMatrix ltiTemplateA C 3)ᵀ * observabilityStackMatrix ltiTemplateA C 3 +
    ((10 : ℝ) ^ (-6 : ℤ)) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

/-- Definitional unfolding of `auditInfoMatrix`. -/
theorem auditInfoMatrix_def {p : ℕ} (C : Matrix (Fin p) (Fin 3) ℝ) :
    auditInfoMatrix C =
      (observabilityStackMatrix ltiTemplateA C 3)ᵀ * observabilityStackMatrix ltiTemplateA C 3 +
        ((10 : ℝ) ^ (-6 : ℤ)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by rfl

/-- Entrywise evaluation of `auditInfoMatrix`. -/
@[simp, grind =] theorem auditInfoMatrix_apply {p : ℕ} (C : Matrix (Fin p) (Fin 3) ℝ)
    (i j : Fin 3) : auditInfoMatrix C i j =
      ((observabilityStackMatrix ltiTemplateA C 3)ᵀ * observabilityStackMatrix ltiTemplateA C 3 +
        ((10 : ℝ) ^ (-6 : ℤ)) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) i j := by rfl

/-- Identification of `auditInfoMatrix C` with `sensorGramian ltiTemplateA C 3 + 10⁻⁶ • 1`. -/
theorem auditInfoMatrix_eq_sensorGramian_add {p : ℕ} (C : Matrix (Fin p) (Fin 3) ℝ) :
    auditInfoMatrix C = sensorGramian ltiTemplateA C 3 +
      ((10 : ℝ) ^ (-6 : ℤ)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [auditInfoMatrix_def, sensorGramian_eq_transpose_mul_observabilityStackMatrix]

/-- Every `auditInfoMatrix C` is positive definite (and hence Hermitian). -/
theorem posDef_auditInfoMatrix {p : ℕ} (C : Matrix (Fin p) (Fin 3) ℝ) :
    (auditInfoMatrix C).PosDef := by
  rw [auditInfoMatrix_eq_sensorGramian_add, add_comm]
  exact (Matrix.PosDef.one.smul (by norm_num)).add_posSemidef
    (sensorGramian_posSemidef ltiTemplateA C 3)

/-- Regularized smallest eigenvalue `λ_min(auditInfoMatrix C)` via `eigenvaluesInc`. -/
noncomputable def auditLambdaMin {p : ℕ} (C : Matrix (Fin p) (Fin 3) ℝ) : ℝ :=
  (posDef_auditInfoMatrix C).isHermitian.eigenvaluesInc ⟨0, by decide⟩

/-- Definitional unfolding of `auditLambdaMin`. -/
theorem auditLambdaMin_def {p : ℕ} (C : Matrix (Fin p) (Fin 3) ℝ) :
    auditLambdaMin C = (posDef_auditInfoMatrix C).isHermitian.eigenvaluesInc ⟨0, by decide⟩ := by
  rfl

/-- Residual floor model `r(λ_min, χ) = χ / (λ_min + χ)` used in the LTI redesign audit. -/
noncomputable def auditResidualFloor (lam_min χ : ℝ) : ℝ := χ / (lam_min + χ)

/-- Definitional unfolding of `auditResidualFloor`. -/
theorem auditResidualFloor_def : auditResidualFloor = fun lam_min χ ↦ χ / (lam_min + χ) := by rfl

/-- Evaluation of `auditResidualFloor`. -/
@[simp, grind =] theorem auditResidualFloor_apply (lam_min χ : ℝ) :
    auditResidualFloor lam_min χ = χ / (lam_min + χ) := by rfl

/-- Bounded advantage map `ρ(r) = min 1 √r` used in the LTI redesign audit. -/
noncomputable def auditRho (r : ℝ) : ℝ := min 1 (Real.sqrt r)

/-- Definitional unfolding of `auditRho`. -/
theorem auditRho_def : auditRho = fun r ↦ min 1 (Real.sqrt r) := by rfl

/-- Evaluation of `auditRho`. -/
@[simp, grind =] theorem auditRho_apply (r : ℝ) : auditRho r = min 1 (Real.sqrt r) := by rfl

private lemma ltiAuditA_mulVec (w : Fin 3 → ℝ) :
    ltiTemplateA *ᵥ w = ![w 0 + w 1, w 1, (4 / 5 : ℝ) * w 2] := by
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, ltiTemplateA_apply, mul_comm]

private lemma le_auditLambdaMin_of_quad_lb {p : ℕ} {C : Matrix (Fin p) (Fin 3) ℝ} {c : ℝ}
    (hquad : ∀ v : Fin 3 → ℝ, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (auditInfoMatrix C *ᵥ v)) :
    c ≤ auditLambdaMin C := by
  let hH := (posDef_auditInfoMatrix C).isHermitian
  let idx : Fin (Fintype.card (Fin 3)) := ⟨0, by decide⟩
  let j : Fin 3 := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 3))) idx.rev
  let u := hH.eigenvectorBasis j
  have hu_norm : (u : Fin 3 → ℝ) ⬝ᵥ (u : Fin 3 → ℝ) = 1 := by
    have h1 : ‖u‖ ^ 2 = 1 := by rw [hH.eigenvectorBasis.orthonormal.1 j, one_pow]
    rw [← h1, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
  have heig : hH.eigenvalues j = (u : Fin 3 → ℝ) ⬝ᵥ (auditInfoMatrix C *ᵥ (u : Fin 3 → ℝ)) := by
    simpa [star_trivial] using Matrix.IsHermitian.eigenvalues_eq hH j
  have hj : hH.eigenvalues j = auditLambdaMin C := by
    rw [auditLambdaMin_def, Matrix.IsHermitian.eigenvaluesInc_def]
    simp only [Matrix.IsHermitian.eigenvalues, j, Equiv.symm_apply_apply]; rfl
  have hq := hquad u; rw [hu_norm, mul_one, ← heig, hj] at hq; exact hq

private lemma audit_stats_of_ker_eq_span_e2 {p : ℕ} {C : Matrix (Fin p) (Fin 3) ℝ}
    (hker : LinearMap.ker (observabilityTrajectoryMap ltiTemplateA C 3) =
      Submodule.span ℝ ({Pi.single 2 (1 : ℝ)} : Set (Fin 3 → ℝ))) :
    let e₂ : Fin 3 → ℝ := Pi.single 2 1
    Module.finrank ℝ (LinearMap.ker (observabilityStackMatrix ltiTemplateA C 3).mulVecLin) = 1 ∧
      (observabilityStackMatrix ltiTemplateA C 3).rank = 2 ∧
      e₂ ⬝ᵥ (auditInfoMatrix C *ᵥ e₂) = (10 : ℝ) ^ (-6 : ℤ) ∧
      auditLambdaMin C = (10 : ℝ) ^ (-6 : ℤ) := by
  intro e₂
  have hv0 : e₂ ≠ 0 := fun h ↦ by simpa [e₂] using congrFun h 2
  have hker_dim : Module.finrank ℝ
      (LinearMap.ker (observabilityStackMatrix ltiTemplateA C 3).mulVecLin) = 1 := by
    rw [ker_observabilityStackMatrix_eq_ker_observabilityTrajectoryMap, hker,
      finrank_span_singleton hv0]
  have hnull := LinearMap.finrank_range_add_finrank_ker
    (observabilityStackMatrix ltiTemplateA C 3).mulVecLin
  rw [hker_dim, Module.finrank_fin_fun] at hnull
  change (observabilityStackMatrix ltiTemplateA C 3).rank + 1 = 3 at hnull
  have he₂_ker : observabilityStackMatrix ltiTemplateA C 3 *ᵥ e₂ = 0 := by
    rw [← Matrix.mulVecLin_apply, ← LinearMap.mem_ker,
      ker_observabilityStackMatrix_eq_ker_observabilityTrajectoryMap, hker]
    exact Submodule.subset_span (Set.mem_singleton e₂)
  have he₂_unit : e₂ ⬝ᵥ e₂ = 1 := by simp [e₂, dotProduct, Fin.sum_univ_three]
  have he₂_quad : e₂ ⬝ᵥ (auditInfoMatrix C *ᵥ e₂) = (10 : ℝ) ^ (-6 : ℤ) := by
    rw [auditInfoMatrix_def, Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, he₂_ker,
      Matrix.mulVec_zero, dotProduct_zero, zero_add, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, he₂_unit, mul_one]
  have hlam_le : auditLambdaMin C ≤ (10 : ℝ) ^ (-6 : ℤ) := by
    have hle := (posDef_auditInfoMatrix C).isHermitian.eigenvaluesInc_zero_le_rayleighQuotient hv0
    rwa [Matrix.rayleighQuotient_def, he₂_unit, div_one, he₂_quad] at hle
  have hlam_ge : (10 : ℝ) ^ (-6 : ℤ) ≤ auditLambdaMin C :=
    le_auditLambdaMin_of_quad_lb fun v ↦ by
      rw [auditInfoMatrix_eq_sensorGramian_add, Matrix.add_mulVec, dotProduct_add,
        Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      have hpsd := (sensorGramian_posSemidef ltiTemplateA C 3).dotProduct_mulVec_nonneg v
      rw [star_trivial] at hpsd; linarith
  exact ⟨hker_dim, Nat.add_right_cancel hnull, he₂_quad, le_antisymm hlam_le hlam_ge⟩

/-- **Public-sensor LTI audit (`ltiTemplateC0`)**: observability rank `2`, kernel dimension `1`,
quadratic value `e₂ᵀ (auditInfoMatrix ltiTemplateC0) e₂ = 10⁻⁶`, exact minimum eigenvalue
`auditLambdaMin ltiTemplateC0 = 10⁻⁶`, and residual floor `> 0.99`. -/
theorem audit_public_ltiTemplateC0 :
    let e₂ : Fin 3 → ℝ := Pi.single 2 1
    (observabilityStackMatrix ltiTemplateA ltiTemplateC0 3).rank = 2 ∧
      Module.finrank ℝ
        (LinearMap.ker (observabilityStackMatrix ltiTemplateA ltiTemplateC0 3).mulVecLin) = 1 ∧
      e₂ ⬝ᵥ (auditInfoMatrix ltiTemplateC0 *ᵥ e₂) = (10 : ℝ) ^ (-6 : ℤ) ∧
      auditLambdaMin ltiTemplateC0 = (10 : ℝ) ^ (-6 : ℤ) ∧
      99 / 100 < auditResidualFloor (auditLambdaMin ltiTemplateC0) (1 / 25) := by
  obtain ⟨hker_dim, hrank, he₂_quad, hlam_eq⟩ :=
    audit_stats_of_ker_eq_span_e2 ker_ltiTemplateC0_eq_span_e2
  refine ⟨hrank, hker_dim, he₂_quad, hlam_eq, ?_⟩
  rw [hlam_eq, auditResidualFloor_apply]; norm_num

/-- **Public + velocity-row LTI audit (`appendRow ltiTemplateC0 velocityRow`)**: `e₂` remains in
the unobservable kernel, so kernel dimension stays `1`, observability rank stays `2`, and
`auditLambdaMin` remains `10⁻⁶`. -/
theorem audit_public_add_velocityRow :
    let C_vel := appendRow ltiTemplateC0 velocityRow
    LinearMap.ker (observabilityTrajectoryMap ltiTemplateA C_vel 3) =
        Submodule.span ℝ ({Pi.single 2 (1 : ℝ)} : Set (Fin 3 → ℝ)) ∧
      Module.finrank ℝ (LinearMap.ker (observabilityStackMatrix ltiTemplateA C_vel 3).mulVecLin) =
        1 ∧
      (observabilityStackMatrix ltiTemplateA C_vel 3).rank = 2 ∧
      auditLambdaMin C_vel = (10 : ℝ) ^ (-6 : ℤ) := by
  intro C_vel
  have hC_vel : ∀ w : Fin 3 → ℝ, C_vel *ᵥ w = ![w 0, w 1] := fun w ↦ by
    ext i; fin_cases i <;>
      simp [C_vel, Matrix.mulVec, dotProduct, Fin.sum_univ_three, appendRow_apply,
        ltiTemplateC0_apply, velocityRow_apply]
  have hker : LinearMap.ker (observabilityTrajectoryMap ltiTemplateA C_vel 3) =
      Submodule.span ℝ ({Pi.single 2 (1 : ℝ)} : Set (Fin 3 → ℝ)) := by
    ext v; rw [LinearMap.mem_ker, Submodule.mem_span_singleton]; constructor
    · intro hv
      have h00 := congrFun (congrFun hv 0) 0
      have h01 := congrFun (congrFun hv 0) 1
      simp only [observabilityTrajectoryMap_apply, Fin.val_zero, pow_zero, Matrix.one_mulVec,
        hC_vel, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h00 h01
      refine ⟨v 2, ?_⟩; ext i; fin_cases i <;> simp <;> linarith
    · rintro ⟨a, rfl⟩
      ext t i; fin_cases t <;> fin_cases i <;>
        simp [observabilityTrajectoryMap_apply, pow_succ, ← Matrix.mulVec_mulVec,
          ltiAuditA_mulVec, hC_vel]
  obtain ⟨hker_dim, hrank, _, hlam_eq⟩ := audit_stats_of_ker_eq_span_e2 hker
  exact ⟨hker, hker_dim, hrank, hlam_eq⟩

/-- **Exact quadratic lower bound on `sensorGramian ltiTemplateA ltiTemplateC1 3`**: for every
state vector `v : Fin 3 → ℝ`, `(1 / 3) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (G(ltiTemplateC1) *ᵥ v)`. -/
theorem quad_lb_sensorGramian_ltiTemplateC1 (v : Fin 3 → ℝ) :
    (1 / 3 : ℝ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (sensorGramian ltiTemplateA ltiTemplateC1 3 *ᵥ v) := by
  rw [dotProduct_sensorGramian_mulVec]
  have hC1 : ∀ w : Fin 3 → ℝ, ltiTemplateC1 *ᵥ w = ![w 0, w 2] := fun w ↦ by
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, ltiTemplateC1_apply]
  have hexpand : (∑ k ∈ Finset.range (3 + 1),
      ((ltiTemplateC1 * ltiTemplateA ^ k) *ᵥ v) ⬝ᵥ ((ltiTemplateC1 * ltiTemplateA ^ k) *ᵥ v)) =
      4 * v 0 ^ 2 + 12 * v 0 * v 1 + 14 * v 1 ^ 2 + (36121 / 15625 : ℝ) * v 2 ^ 2 := by
    simp [Finset.sum_range_succ, pow_succ, ← Matrix.mulVec_mulVec, ltiAuditA_mulVec, hC1,
      dotProduct, Fin.sum_univ_two]
    ring
  have hnorm : v ⬝ᵥ v = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    simp [dotProduct, Fin.sum_univ_three, sq]
  rw [hexpand, hnorm]
  nlinarith [sq_nonneg (v 0 + 2 * v 1), sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

/-- **Public + hidden-row LTI audit (`ltiTemplateC1 = appendRow ltiTemplateC0 hiddenRow`)**:
observability rank `3`, kernel dimension `0`, cost `7 / 10`, regularized minimum eigenvalue
`≥ 1 / 3 + 10⁻⁶`, residual floor `< 0.11 < 0.99`, and strict advantage reduction
`auditRho r_new < auditRho r_old`. -/
theorem audit_public_add_hiddenRow :
    (observabilityStackMatrix ltiTemplateA ltiTemplateC1 3).rank = 3 ∧
      LinearMap.ker (observabilityTrajectoryMap ltiTemplateA ltiTemplateC1 3) = ⊥ ∧
      Module.finrank ℝ
        (LinearMap.ker (observabilityStackMatrix ltiTemplateA ltiTemplateC1 3).mulVecLin) = 0 ∧
      sensorLibraryCost 1 = 7 / 10 ∧
      1 / 3 + (10 : ℝ) ^ (-6 : ℤ) ≤ auditLambdaMin ltiTemplateC1 ∧
      auditResidualFloor (auditLambdaMin ltiTemplateC1) (1 / 25) ≤
        (1 / 25) / (1 / 3 + (10 : ℝ) ^ (-6 : ℤ) + 1 / 25) ∧
      auditResidualFloor (auditLambdaMin ltiTemplateC1) (1 / 25) < 11 / 100 ∧
      auditRho (auditResidualFloor (auditLambdaMin ltiTemplateC1) (1 / 25)) <
        auditRho (auditResidualFloor (auditLambdaMin ltiTemplateC0) (1 / 25)) := by
  obtain ⟨_, hker, hrank⟩ := ltiTemplateC1_isEqualityReflecting
  have hker_dim : Module.finrank ℝ
      (LinearMap.ker (observabilityStackMatrix ltiTemplateA ltiTemplateC1 3).mulVecLin) = 0 := by
    rw [ker_observabilityStackMatrix_eq_ker_observabilityTrajectoryMap, hker, finrank_bot]
  have hlam_lb : 1 / 3 + (10 : ℝ) ^ (-6 : ℤ) ≤ auditLambdaMin ltiTemplateC1 :=
    le_auditLambdaMin_of_quad_lb fun v ↦ by
      rw [auditInfoMatrix_eq_sensorGramian_add, Matrix.add_mulVec, dotProduct_add,
        Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      linarith [quad_lb_sensorGramian_ltiTemplateC1 v]
  have hfloor_le : auditResidualFloor (auditLambdaMin ltiTemplateC1) (1 / 25) ≤
      (1 / 25) / (1 / 3 + (10 : ℝ) ^ (-6 : ℤ) + 1 / 25) := by
    rw [auditResidualFloor_apply]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have hfloor_lt : auditResidualFloor (auditLambdaMin ltiTemplateC1) (1 / 25) < 11 / 100 :=
    hfloor_le.trans_lt (by norm_num)
  obtain ⟨_, _, _, _, hfloor_old⟩ := audit_public_ltiTemplateC0
  have hsqrt_quarter : Real.sqrt (1 / 4) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrho_lt : auditRho (auditResidualFloor (auditLambdaMin ltiTemplateC1) (1 / 25)) <
      auditRho (auditResidualFloor (auditLambdaMin ltiTemplateC0) (1 / 25)) := by
    rw [auditRho_apply, auditRho_apply]
    have hsqrt_new : Real.sqrt (auditResidualFloor (auditLambdaMin ltiTemplateC1) (1 / 25)) <
        1 / 2 :=
      (Real.sqrt_le_sqrt hfloor_lt.le).trans_lt
        ((Real.sqrt_lt_sqrt (by norm_num) (by norm_num)).trans_eq hsqrt_quarter)
    have hsqrt_old : 1 / 2 <
        Real.sqrt (auditResidualFloor (auditLambdaMin ltiTemplateC0) (1 / 25)) :=
      (hsqrt_quarter.symm.trans_lt (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))).trans_le
        (Real.sqrt_le_sqrt hfloor_old.le)
    exact ((min_le_right _ _).trans_lt hsqrt_new).trans (lt_min (by norm_num) hsqrt_old)
  exact ⟨hrank, hker, hker_dim, by simp [sensorLibraryCost_apply], hlam_lb, hfloor_le, hfloor_lt,
    hrho_lt⟩

/-- **Public + mixed-row LTI audit (`appendRow ltiTemplateC0 mixedRow`)**: achieves full
observability rank `3` and kernel dimension `0`, at strictly higher cost `1 > 7 / 10` than
`hiddenRow`. -/
theorem audit_public_add_mixedRow :
    let C_mix := appendRow ltiTemplateC0 mixedRow
    LinearMap.ker (observabilityTrajectoryMap ltiTemplateA C_mix 3) = ⊥ ∧
      Module.finrank ℝ (LinearMap.ker (observabilityStackMatrix ltiTemplateA C_mix 3).mulVecLin) =
        0 ∧
      (observabilityStackMatrix ltiTemplateA C_mix 3).rank = 3 ∧
      sensorLibraryCost 2 = 1 ∧
      sensorLibraryCost 1 < sensorLibraryCost 2 := by
  intro C_mix
  have hC_mix : ∀ w : Fin 3 → ℝ, C_mix *ᵥ w = ![w 0, w 1 + w 2] := fun w ↦ by
    ext i; fin_cases i <;>
      simp [C_mix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, appendRow_apply,
        ltiTemplateC0_apply, mixedRow_apply]
  have hker : LinearMap.ker (observabilityTrajectoryMap ltiTemplateA C_mix 3) = ⊥ := by
    rw [eq_bot_iff]; intro v hv; rw [LinearMap.mem_ker] at hv
    have h00 := congrFun (congrFun hv 0) 0
    have h01 := congrFun (congrFun hv 0) 1
    have h10 := congrFun (congrFun hv 1) 0
    simp only [observabilityTrajectoryMap_apply, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
      Matrix.one_mulVec, ltiAuditA_mulVec, hC_mix, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.zero_apply] at h00 h01 h10
    rw [Submodule.mem_bot]; ext i; fin_cases i <;> simp <;> linarith
  have hker_dim : Module.finrank ℝ
      (LinearMap.ker (observabilityStackMatrix ltiTemplateA C_mix 3).mulVecLin) = 0 := by
    rw [ker_observabilityStackMatrix_eq_ker_observabilityTrajectoryMap, hker, finrank_bot]
  have hrank : (observabilityStackMatrix ltiTemplateA C_mix 3).rank = 3 :=
    (observability_eq_equality_reflection ltiTemplateA C_mix 3).2.1.mp hker
  refine ⟨hker, hker_dim, hrank, by simp [sensorLibraryCost_apply], ?_⟩
  simp only [sensorLibraryCost_apply, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_zero]
  norm_num

end ObserverRowAudit

end Papers.arxiv_2607_03610
