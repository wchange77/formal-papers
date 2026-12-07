module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian R. Sowinski, Jonathan
   Carroll-Nellenback, Jeremy M. DeSilva, Adam Frank, Gourab Ghoshal, Marcelo Gleiser, Hari
   Seldon, "Consensus between Epistemic Agents is Difficult", arXiv:2201.04642 (v1),
   https://arxiv.org/abs/2201.04642, DOI: https://doi.org/10.3390/e24101378. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation

/-!
# Transfer Entropy and Epistemic Influence

This module formalizes the information-theoretic foundations of finite-history transfer entropy and
epistemic influence between coupled stochastic processes under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2201_04642.historyWindow`, `Papers.arxiv_2201_04642.uniformBackwardStencil`,
  `Papers.arxiv_2201_04642.uniformBackwardStencil_lt`,
  `Papers.arxiv_2201_04642.uniformBackwardStencil_strictAnti`: finite past sampling windows and
  the uniform backward temporal stencil $\{t - (k + 1)\Delta t\}_{k < N}$.
- `Papers.arxiv_2201_04642.transferEntropy`, `Papers.arxiv_2201_04642.condTransferEntropy`,
  `Papers.arxiv_2201_04642.transferEntropy_eq_condTransferEntropy`,
  `Papers.arxiv_2201_04642.condTransferEntropy_eq_condMutualInfoRVReal`: mutual-information and
  conditional-entropy formulations of transfer entropy $\mathcal{T}_{2 \to 1}$ and their exact
  equivalence on finite discrete alphabets.
- `Papers.arxiv_2201_04642.transferEntropy_nonneg`,
  `Papers.arxiv_2201_04642.transferEntropy_nonneg_of_finite`,
  `Papers.arxiv_2201_04642.transferEntropy_eq_zero_of_indepFun`: nonnegativity of transfer entropy
  via the data-processing inequality and vanishing under joint past independence.
- `Papers.arxiv_2201_04642.influence`, `Papers.arxiv_2201_04642.influence_swap`,
  `Papers.arxiv_2201_04642.influence_mem_Icc`, `Papers.arxiv_2201_04642.influence_pos_iff`,
  `Papers.arxiv_2201_04642.influence_neg_iff`, `Papers.arxiv_2201_04642.influence_eq_one_iff`,
  `Papers.arxiv_2201_04642.influence_eq_neg_one_iff`,
  `Papers.arxiv_2201_04642.abs_influence_eq_one_iff`,
  `Papers.arxiv_2201_04642.processInfluence`, `Papers.arxiv_2201_04642.processInfluence_swap`,
  `Papers.arxiv_2201_04642.processInfluence_mem_Icc`: normalized epistemic influence
  $\mathcal{I}_{ij}$, antisymmetry, $[-1, 1]$ bounds, sign characterization, and unidirectional
  saturation iff one transfer entropy vanishes.

## Source correspondence

In `main_ArXiV.tex` (`arXiv:2201.04642v1`, Section 2,
lines 122–146):
- Conditional-entropy form of transfer entropy (Eq. 1): `condTransferEntropy`,
  `condTransferEntropy_def`, `condTransferEntropy_eq_condMutualInfoRVReal`.
- Mutual-information form of transfer entropy (, Eq. 2):
  `transferEntropy`, `transferEntropy_def`, `transferEntropy_eq_condTransferEntropy`,
  `transferEntropy_nonneg`, `transferEntropy_nonneg_of_finite`,
  `transferEntropy_eq_zero_of_indepFun`, `transferEntropy_zero_steps`.
- Discrete uniform backward sampling stencil $t' \in \{t - n\Delta t\}_{n=1,\dots,N}$:
  `historyWindow`, `historyWindow_def`, `uniformBackwardStencil`, `uniformBackwardStencil_def`,
  `uniformBackwardStencil_lt`, `uniformBackwardStencil_strictAnti`.
- Normalized epistemic influence $\mathcal{I}_{ij}$ (Eq. 3): `influence`, `influence_def`,
  `influence_self`, `influence_zero_zero`, `influence_swap`, `influence_mem_Icc`,
  `influence_eq_zero_iff`, `influence_pos_iff`, `influence_neg_iff`, `influence_eq_one_iff`,
  `influence_eq_neg_one_iff`, `abs_influence_eq_one_iff`, `processInfluence`,
  `processInfluence_def`, `processInfluence_self`, `processInfluence_swap`,
  `processInfluence_mem_Icc`, `processInfluence_eq_zero_of_indepFun`,
  `processInfluence_eq_one_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_04642

open MeasureTheory ProbabilityTheory InformationTheory Set

section HistorySampling

/-- Finite sampled history window $(X(S_0), \dots, X(S_{N-1}))$ of a stochastic process
$X : T \to \Omega \to E$ along a sampling stencil $S : \mathrm{Fin}\,N \to T$. -/
@[expose] def historyWindow {T Ω E : Type*} {N : ℕ} (X : T → Ω → E) (S : Fin N → T) (ω : Ω) :
    Fin N → E :=
  fun k ↦ X (S k) ω

/-- Definitional unfolding of `historyWindow`. -/
theorem historyWindow_def {T Ω E : Type*} {N : ℕ} (X : T → Ω → E) (S : Fin N → T) :
    historyWindow X S = fun ω k ↦ X (S k) ω :=
  rfl

@[simp, grind =]
theorem historyWindow_apply {T Ω E : Type*} {N : ℕ} (X : T → Ω → E) (S : Fin N → T) (ω : Ω)
    (k : Fin N) : historyWindow X S ω k = X (S k) ω :=
  rfl

/-- Measurability of a finite history window from coordinatewise measurability at each sample time
$S_k$. -/
theorem measurable_historyWindow {T Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {N : ℕ} {X : T → Ω → E} {S : Fin N → T} (hX : ∀ k : Fin N, Measurable (X (S k))) :
    Measurable (historyWindow X S) :=
  Measurable.of_eval hX

/-- Almost-everywhere measurability of a finite history window from coordinatewise
almost-everywhere measurability at each sample time $S_k$. -/
theorem aemeasurable_historyWindow {T Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {N : ℕ} {X : T → Ω → E} {S : Fin N → T} {P : Measure Ω}
    (hX : ∀ k : Fin N, AEMeasurable (X (S k)) P) :
    AEMeasurable (historyWindow X S) P :=
  AEMeasurable.of_eval hX

/-- Uniform backward temporal stencil $t_k = t - (k + 1)\Delta t$ for $k \in \{0, \dots, N - 1\}$,
indexing the discrete past sample times $\{t - n\Delta t\}_{n=1,\dots,N}$ preceding $t$. -/
@[expose] def uniformBackwardStencil (t Δt : ℝ) (N : ℕ) : Fin N → ℝ :=
  fun k ↦ t - (k.val + 1 : ℝ) * Δt

/-- Definitional unfolding of `uniformBackwardStencil`. -/
theorem uniformBackwardStencil_def (t Δt : ℝ) (N : ℕ) :
    uniformBackwardStencil t Δt N = fun k ↦ t - (k.val + 1 : ℝ) * Δt :=
  rfl

@[simp, grind =]
theorem uniformBackwardStencil_apply (t Δt : ℝ) (N : ℕ) (k : Fin N) :
    uniformBackwardStencil t Δt N k = t - (k.val + 1 : ℝ) * Δt :=
  rfl

/-- For positive sampling step $\Delta t > 0$, every sample time in `uniformBackwardStencil t Δt N`
lies strictly in the past of $t$. -/
theorem uniformBackwardStencil_lt {t Δt : ℝ} (hΔt : 0 < Δt) {N : ℕ} (k : Fin N) :
    uniformBackwardStencil t Δt N k < t := by
  rw [uniformBackwardStencil_apply]
  have hk : (0 : ℝ) < (k.val + 1 : ℝ) := by positivity
  linarith [mul_pos hk hΔt]

/-- For positive sampling step $\Delta t > 0$, `uniformBackwardStencil t Δt N` is strictly
antitone in the lag index $k$. -/
theorem uniformBackwardStencil_strictAnti {t Δt : ℝ} (hΔt : 0 < Δt) (N : ℕ) :
    StrictAnti (uniformBackwardStencil t Δt N) := by
  intro i j hij
  rw [uniformBackwardStencil_apply, uniformBackwardStencil_apply]
  have hij' : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
  nlinarith

end HistorySampling

section TransferEntropy

/-- Transfer entropy $\mathcal{T}_{2 \to 1}$ from process $X_2$ to process $X_1$ at time $t$
over past stencil $S$, expressed in mutual-information form
$I_P(X_1(t); (X_1(S), X_2(S))) - I_P(X_1(t); X_1(S))$. -/
@[expose] noncomputable def transferEntropy {T Ω E₁ E₂ : Type*}
    [MeasurableSpace E₁] [MeasurableSpace E₂] [MeasurableSpace Ω]
    {N : ℕ} (X₁ : T → Ω → E₁) (X₂ : T → Ω → E₂) (P : Measure Ω)
    (t : T) (S : Fin N → T) : ℝ :=
  (mutualInfoRV (X₁ t)
    (fun ω ↦ (historyWindow X₁ S ω, historyWindow X₂ S ω)) P).toReal -
  (mutualInfoRV (X₁ t) (historyWindow X₁ S) P).toReal

/-- Definitional unfolding of `transferEntropy` in mutual-information form. -/
theorem transferEntropy_def {T Ω E₁ E₂ : Type*}
    [MeasurableSpace E₁] [MeasurableSpace E₂] [MeasurableSpace Ω]
    {N : ℕ} (X₁ : T → Ω → E₁) (X₂ : T → Ω → E₂) (P : Measure Ω)
    (t : T) (S : Fin N → T) :
    transferEntropy X₁ X₂ P t S =
      (mutualInfoRV (X₁ t)
        (fun ω ↦ (historyWindow X₁ S ω, historyWindow X₂ S ω)) P).toReal -
      (mutualInfoRV (X₁ t) (historyWindow X₁ S) P).toReal :=
  rfl

/-- Conditional-entropy form of transfer entropy $\mathcal{T}_{2 \to 1}$ on finite discrete
alphabets, defined as the conditional Shannon entropy drop
$H_{P,\mathbb{R}}(X_1(t) \mid X_1(S)) - H_{P,\mathbb{R}}(X_1(t) \mid (X_1(S), X_2(S)))$. -/
@[expose] noncomputable def condTransferEntropy {T Ω E₁ E₂ : Type*}
    [Fintype E₁] [Fintype E₂] [MeasurableSpace E₁] [MeasurableSpace E₂] [MeasurableSpace Ω]
    {N : ℕ} (X₁ : T → Ω → E₁) (X₂ : T → Ω → E₂) (P : Measure Ω)
    (t : T) (S : Fin N → T) : ℝ :=
  condEntropyRVReal (X₁ t) (historyWindow X₁ S) P -
  condEntropyRVReal (X₁ t)
    (fun ω ↦ (historyWindow X₁ S ω, historyWindow X₂ S ω)) P

/-- Definitional unfolding of `condTransferEntropy`. -/
theorem condTransferEntropy_def {T Ω E₁ E₂ : Type*}
    [Fintype E₁] [Fintype E₂] [MeasurableSpace E₁] [MeasurableSpace E₂] [MeasurableSpace Ω]
    {N : ℕ} (X₁ : T → Ω → E₁) (X₂ : T → Ω → E₂) (P : Measure Ω)
    (t : T) (S : Fin N → T) :
    condTransferEntropy X₁ X₂ P t S =
      condEntropyRVReal (X₁ t) (historyWindow X₁ S) P -
      condEntropyRVReal (X₁ t)
        (fun ω ↦ (historyWindow X₁ S ω, historyWindow X₂ S ω)) P :=
  rfl

/-- On finite discrete alphabets, the mutual-information form `transferEntropy` coincides with
the conditional-entropy difference `condTransferEntropy`. -/
theorem transferEntropy_eq_condTransferEntropy {T Ω E₁ E₂ : Type*}
    [Fintype E₁] [Fintype E₂] [MeasurableSpace E₁] [MeasurableSingletonClass E₁]
    [MeasurableSpace E₂] [MeasurableSingletonClass E₂] [MeasurableSpace Ω]
    {N : ℕ} {X₁ : T → Ω → E₁} {X₂ : T → Ω → E₂} {P : Measure Ω} [IsProbabilityMeasure P]
    {t : T} {S : Fin N → T}
    (hX₁t : AEMeasurable (X₁ t) P)
    (hX₁S : AEMeasurable (historyWindow X₁ S) P)
    (hX₂S : AEMeasurable (historyWindow X₂ S) P) :
    transferEntropy X₁ X₂ P t S = condTransferEntropy X₁ X₂ P t S := by
  rw [transferEntropy_def, condTransferEntropy_def,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hX₁t (hX₁S.prodMk hX₂S),
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hX₁t hX₁S]
  ring

/-- On finite discrete alphabets, `condTransferEntropy` equals the conditional mutual information
$I_{P,\mathbb{R}}(X_1(t); X_2(S) \mid X_1(S))$. -/
theorem condTransferEntropy_eq_condMutualInfoRVReal {T Ω E₁ E₂ : Type*}
    [Fintype E₁] [Fintype E₂] [MeasurableSpace E₁] [MeasurableSingletonClass E₁]
    [MeasurableSpace E₂] [MeasurableSingletonClass E₂] [MeasurableSpace Ω]
    {N : ℕ} {X₁ : T → Ω → E₁} {X₂ : T → Ω → E₂} {P : Measure Ω} [IsFiniteMeasure P]
    {t : T} {S : Fin N → T}
    (hX₁t : AEMeasurable (X₁ t) P)
    (hX₁S : AEMeasurable (historyWindow X₁ S) P)
    (hX₂S : AEMeasurable (historyWindow X₂ S) P) :
    condTransferEntropy X₁ X₂ P t S =
      condMutualInfoRVReal (X₁ t) (historyWindow X₂ S) (historyWindow X₁ S) P := by
  have hcomm :
      condEntropyRVReal (X₁ t) (fun ω ↦ (historyWindow X₂ S ω, historyWindow X₁ S ω)) P =
        condEntropyRVReal (X₁ t) (fun ω ↦ (historyWindow X₁ S ω, historyWindow X₂ S ω)) P := by
    change condEntropyRVReal (X₁ t)
      (MeasurableEquiv.prodComm ∘ fun ω ↦ (historyWindow X₁ S ω, historyWindow X₂ S ω)) P = _
    exact condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm hX₁t (hX₁S.prodMk hX₂S)
  rw [condMutualInfoRVReal_eq_cond_sub hX₁t hX₂S hX₁S, hcomm, condTransferEntropy_def]

/-- Transfer entropy is nonnegative whenever the joint past mutual information is finite, by the
data-processing inequality applied to the projection `(x₁, x₂) ↦ x₁`. -/
theorem transferEntropy_nonneg {T Ω E₁ E₂ : Type*}
    [MeasurableSpace E₁] [MeasurableSpace E₂] [MeasurableSpace Ω]
    {N : ℕ} {X₁ : T → Ω → E₁} {X₂ : T → Ω → E₂} {P : Measure Ω} [IsProbabilityMeasure P]
    {t : T} {S : Fin N → T}
    (hX₁t : AEMeasurable (X₁ t) P)
    (hX₁S : AEMeasurable (historyWindow X₁ S) P)
    (hX₂S : AEMeasurable (historyWindow X₂ S) P)
    (hfin : mutualInfoRV (X₁ t)
      (fun ω ↦ (historyWindow X₁ S ω, historyWindow X₂ S ω)) P ≠ ⊤) :
    0 ≤ transferEntropy X₁ X₂ P t S := by
  have hle :
      mutualInfoRV (X₁ t) (historyWindow X₁ S) P ≤
        mutualInfoRV (X₁ t) (fun ω ↦ (historyWindow X₁ S ω, historyWindow X₂ S ω)) P := by
    simpa [Function.comp_def] using
      mutualInfoRV_comp_le hX₁t (hX₁S.prodMk hX₂S) measurable_id measurable_fst
  rw [transferEntropy_def, sub_nonneg]
  exact ENNReal.toReal_mono hfin hle

/-- On finite discrete alphabets, transfer entropy is unconditionally nonnegative. -/
theorem transferEntropy_nonneg_of_finite {T Ω E₁ E₂ : Type*}
    [Finite E₁] [Finite E₂] [MeasurableSpace E₁] [MeasurableSingletonClass E₁]
    [MeasurableSpace E₂] [MeasurableSingletonClass E₂] [MeasurableSpace Ω]
    {N : ℕ} {X₁ : T → Ω → E₁} {X₂ : T → Ω → E₂} {P : Measure Ω} [IsProbabilityMeasure P]
    {t : T} {S : Fin N → T}
    (hX₁t : AEMeasurable (X₁ t) P)
    (hX₁S : AEMeasurable (historyWindow X₁ S) P)
    (hX₂S : AEMeasurable (historyWindow X₂ S) P) :
    0 ≤ transferEntropy X₁ X₂ P t S :=
  transferEntropy_nonneg hX₁t hX₁S hX₂S
    (mutualInfoRV_ne_top_of_fintype (X₁ t)
      (fun ω ↦ (historyWindow X₁ S ω, historyWindow X₂ S ω)) P)

/-- Transfer entropy vanishes whenever $X_1(t)$ is independent of the joint past
$(X_1(S), X_2(S))$. -/
theorem transferEntropy_eq_zero_of_indepFun {T Ω E₁ E₂ : Type*}
    [MeasurableSpace E₁] [MeasurableSpace E₂] [MeasurableSpace Ω]
    {N : ℕ} {X₁ : T → Ω → E₁} {X₂ : T → Ω → E₂} {P : Measure Ω} [IsProbabilityMeasure P]
    {t : T} {S : Fin N → T}
    (hX₁t : AEMeasurable (X₁ t) P)
    (hX₁S : AEMeasurable (historyWindow X₁ S) P)
    (hX₂S : AEMeasurable (historyWindow X₂ S) P)
    (hindep : IndepFun (X₁ t)
      (fun ω ↦ (historyWindow X₁ S ω, historyWindow X₂ S ω)) P) :
    transferEntropy X₁ X₂ P t S = 0 := by
  have hjoint :
      mutualInfoRV (X₁ t)
        (fun ω ↦ (historyWindow X₁ S ω, historyWindow X₂ S ω)) P = 0 :=
    (mutualInfoRV_eq_zero_iff_indepFun hX₁t (hX₁S.prodMk hX₂S)).mpr hindep
  have hindep₁ : IndepFun (X₁ t) (historyWindow X₁ S) P := by
    simpa [Function.comp_def] using hindep.comp measurable_id measurable_fst
  have hmarg : mutualInfoRV (X₁ t) (historyWindow X₁ S) P = 0 :=
    (mutualInfoRV_eq_zero_iff_indepFun hX₁t hX₁S).mpr hindep₁
  rw [transferEntropy_def, hjoint, hmarg, ENNReal.toReal_zero, sub_self]

/-- With zero stored past samples ($N = 0$), transfer entropy vanishes. -/
theorem transferEntropy_zero_steps {T Ω E₁ E₂ : Type*}
    [MeasurableSpace E₁] [MeasurableSpace E₂] [MeasurableSpace Ω]
    {X₁ : T → Ω → E₁} {X₂ : T → Ω → E₂} {P : Measure Ω} [IsProbabilityMeasure P]
    {t : T} (S : Fin 0 → T) (hX₁t : AEMeasurable (X₁ t) P) :
    transferEntropy X₁ X₂ P t S = 0 := by
  have hconst :
      (fun ω ↦ (historyWindow X₁ S ω, historyWindow X₂ S ω)) =
        fun _ ↦ (default, default) := by
    funext ω
    exact Subsingleton.elim _ _
  have hindep :
      IndepFun (X₁ t) (fun ω ↦ (historyWindow X₁ S ω, historyWindow X₂ S ω)) P := by
    rw [hconst]
    exact indepFun_const_right (X₁ t) (default, default)
  exact transferEntropy_eq_zero_of_indepFun hX₁t
    (aemeasurable_historyWindow fun k ↦ Fin.elim0 k)
    (aemeasurable_historyWindow fun k ↦ Fin.elim0 k) hindep

end TransferEntropy

section EpistemicInfluence

/-- Normalized epistemic influence $\mathcal{I}_{ij} = (T_{ij} - T_{ji}) / (T_{ij} + T_{ji})$
between two directed transfer entropies $T_{ij}$ and $T_{ji}$, defined to be $0$ when
$T_{ij} + T_{ji} = 0$. -/
@[expose] noncomputable def influence (T₁₂ T₂₁ : ℝ) : ℝ :=
  if T₁₂ + T₂₁ = 0 then 0 else (T₁₂ - T₂₁) / (T₁₂ + T₂₁)

/-- Definitional unfolding of `influence`. -/
theorem influence_def (T₁₂ T₂₁ : ℝ) :
    influence T₁₂ T₂₁ = if T₁₂ + T₂₁ = 0 then 0 else (T₁₂ - T₂₁) / (T₁₂ + T₂₁) :=
  rfl

@[simp, grind =]
theorem influence_self (T : ℝ) : influence T T = 0 := by
  rw [influence_def]
  split_ifs <;> simp

/-- Epistemic influence vanishes when both directional transfer entropies are zero. -/
theorem influence_zero_zero : influence 0 0 = 0 :=
  influence_self 0

/-- Epistemic influence is antisymmetric under swapping the two directions:
$\mathcal{I}_{ji} = -\mathcal{I}_{ij}$. -/
theorem influence_swap (T₁₂ T₂₁ : ℝ) : influence T₂₁ T₁₂ = -influence T₁₂ T₂₁ := by
  rw [influence_def, influence_def, add_comm T₂₁ T₁₂]
  split_ifs with h0
  · simp
  · ring

/-- For nonnegative transfer entropies $T_{12}, T_{21} \ge 0$, epistemic influence lies in the
closed unit interval $[-1, 1]$. -/
theorem influence_mem_Icc {T₁₂ T₂₁ : ℝ} (h₁₂ : 0 ≤ T₁₂) (h₂₁ : 0 ≤ T₂₁) :
    influence T₁₂ T₂₁ ∈ Set.Icc (-1) 1 := by
  rw [influence_def]
  split_ifs with h0
  · exact ⟨by norm_num, by norm_num⟩
  · have hpos : 0 < T₁₂ + T₂₁ :=
      lt_of_le_of_ne (add_nonneg h₁₂ h₂₁) (Ne.symm h0)
    refine ⟨(le_div_iff₀ hpos).mpr ?_, (div_le_iff₀ hpos).mpr ?_⟩ <;> linarith

/-- For nonnegative transfer entropies, epistemic influence vanishes if and only if the two
directional transfer entropies are equal. -/
theorem influence_eq_zero_iff {T₁₂ T₂₁ : ℝ} (h₁₂ : 0 ≤ T₁₂) (h₂₁ : 0 ≤ T₂₁) :
    influence T₁₂ T₂₁ = 0 ↔ T₁₂ = T₂₁ := by
  rw [influence_def]
  split_ifs with h0
  · obtain ⟨rfl, rfl⟩ := (add_eq_zero_iff_of_nonneg h₁₂ h₂₁).mp h0
    simp
  · rw [div_eq_zero_iff, or_iff_left h0, sub_eq_zero]

/-- For nonnegative transfer entropies, epistemic influence is strictly positive if and only if
$T_{21} < T_{12}$. -/
theorem influence_pos_iff {T₁₂ T₂₁ : ℝ} (h₁₂ : 0 ≤ T₁₂) (h₂₁ : 0 ≤ T₂₁) :
    0 < influence T₁₂ T₂₁ ↔ T₂₁ < T₁₂ := by
  rw [influence_def]
  split_ifs with h0
  · obtain ⟨rfl, rfl⟩ := (add_eq_zero_iff_of_nonneg h₁₂ h₂₁).mp h0
    simp
  · have hpos : 0 < T₁₂ + T₂₁ :=
      lt_of_le_of_ne (add_nonneg h₁₂ h₂₁) (Ne.symm h0)
    rw [div_pos_iff_of_pos_right hpos, sub_pos]

/-- For nonnegative transfer entropies, epistemic influence is strictly negative if and only if
$T_{12} < T_{21}$. -/
theorem influence_neg_iff {T₁₂ T₂₁ : ℝ} (h₁₂ : 0 ≤ T₁₂) (h₂₁ : 0 ≤ T₂₁) :
    influence T₁₂ T₂₁ < 0 ↔ T₁₂ < T₂₁ := by
  rw [← neg_pos, ← influence_swap]
  exact influence_pos_iff h₂₁ h₁₂

/-- For nonnegative transfer entropies, epistemic influence saturates at $+1$ if and only if
$T_{12} > 0$ and $T_{21} = 0$. -/
theorem influence_eq_one_iff {T₁₂ T₂₁ : ℝ} (h₁₂ : 0 ≤ T₁₂) (h₂₁ : 0 ≤ T₂₁) :
    influence T₁₂ T₂₁ = 1 ↔ 0 < T₁₂ ∧ T₂₁ = 0 := by
  rw [influence_def]
  split_ifs with h0
  · obtain ⟨rfl, rfl⟩ := (add_eq_zero_iff_of_nonneg h₁₂ h₂₁).mp h0
    norm_num
  · have hpos : 0 < T₁₂ + T₂₁ :=
      lt_of_le_of_ne (add_nonneg h₁₂ h₂₁) (Ne.symm h0)
    rw [div_eq_one_iff_eq h0]
    constructor
    · intro heq
      have hT₂₁ : T₂₁ = 0 := by linarith
      subst hT₂₁
      exact ⟨by linarith, rfl⟩
    · rintro ⟨_, rfl⟩
      ring

/-- For nonnegative transfer entropies, epistemic influence saturates at $-1$ if and only if
$T_{12} = 0$ and $T_{21} > 0$. -/
theorem influence_eq_neg_one_iff {T₁₂ T₂₁ : ℝ} (h₁₂ : 0 ≤ T₁₂) (h₂₁ : 0 ≤ T₂₁) :
    influence T₁₂ T₂₁ = -1 ↔ T₁₂ = 0 ∧ 0 < T₂₁ := by
  rw [← neg_inj, neg_neg, ← influence_swap, influence_eq_one_iff h₂₁ h₁₂, and_comm]

/-- For nonnegative transfer entropies, $|\mathcal{I}_{12}| = 1$ if and only if information flow
is strictly unidirectional: either $T_{12} > 0 = T_{21}$ or $T_{12} = 0 < T_{21}$. -/
theorem abs_influence_eq_one_iff {T₁₂ T₂₁ : ℝ} (h₁₂ : 0 ≤ T₁₂) (h₂₁ : 0 ≤ T₂₁) :
    |influence T₁₂ T₂₁| = 1 ↔ (0 < T₁₂ ∧ T₂₁ = 0) ∨ (T₁₂ = 0 ∧ 0 < T₂₁) := by
  rw [abs_eq zero_le_one, influence_eq_one_iff h₁₂ h₂₁, influence_eq_neg_one_iff h₁₂ h₂₁]

/-- Epistemic influence $\mathcal{I}_{12}$ from process $X_1$ to process $X_2$ at time $t$ over
past stencil $S$, comparing $\mathcal{T}_{1 \to 2} = \mathrm{transferEntropy}\,X_2\,X_1$ against
$\mathcal{T}_{2 \to 1} = \mathrm{transferEntropy}\,X_1\,X_2$. -/
@[expose] noncomputable def processInfluence {T Ω E₁ E₂ : Type*}
    [MeasurableSpace E₁] [MeasurableSpace E₂] [MeasurableSpace Ω]
    {N : ℕ} (X₁ : T → Ω → E₁) (X₂ : T → Ω → E₂) (P : Measure Ω)
    (t : T) (S : Fin N → T) : ℝ :=
  influence (transferEntropy X₂ X₁ P t S) (transferEntropy X₁ X₂ P t S)

/-- Definitional unfolding of `processInfluence`. -/
theorem processInfluence_def {T Ω E₁ E₂ : Type*}
    [MeasurableSpace E₁] [MeasurableSpace E₂] [MeasurableSpace Ω]
    {N : ℕ} (X₁ : T → Ω → E₁) (X₂ : T → Ω → E₂) (P : Measure Ω)
    (t : T) (S : Fin N → T) :
    processInfluence X₁ X₂ P t S =
      influence (transferEntropy X₂ X₁ P t S) (transferEntropy X₁ X₂ P t S) :=
  rfl

@[simp, grind =]
theorem processInfluence_self {T Ω E : Type*}
    [MeasurableSpace E] [MeasurableSpace Ω]
    {N : ℕ} (X : T → Ω → E) (P : Measure Ω) (t : T) (S : Fin N → T) :
    processInfluence X X P t S = 0 :=
  influence_self _

/-- Epistemic influence between two processes is antisymmetric:
$\mathcal{I}_{21} = -\mathcal{I}_{12}$. -/
theorem processInfluence_swap {T Ω E₁ E₂ : Type*}
    [MeasurableSpace E₁] [MeasurableSpace E₂] [MeasurableSpace Ω]
    {N : ℕ} (X₁ : T → Ω → E₁) (X₂ : T → Ω → E₂) (P : Measure Ω)
    (t : T) (S : Fin N → T) :
    processInfluence X₂ X₁ P t S = -processInfluence X₁ X₂ P t S :=
  influence_swap _ _

/-- Epistemic influence between two processes lies in $[-1, 1]$ whenever both directional joint
past mutual informations are finite. -/
theorem processInfluence_mem_Icc {T Ω E₁ E₂ : Type*}
    [MeasurableSpace E₁] [MeasurableSpace E₂] [MeasurableSpace Ω]
    {N : ℕ} {X₁ : T → Ω → E₁} {X₂ : T → Ω → E₂} {P : Measure Ω} [IsProbabilityMeasure P]
    {t : T} {S : Fin N → T}
    (hX₁t : AEMeasurable (X₁ t) P)
    (hX₂t : AEMeasurable (X₂ t) P)
    (hX₁S : AEMeasurable (historyWindow X₁ S) P)
    (hX₂S : AEMeasurable (historyWindow X₂ S) P)
    (hfin₁ : mutualInfoRV (X₁ t)
      (fun ω ↦ (historyWindow X₁ S ω, historyWindow X₂ S ω)) P ≠ ⊤)
    (hfin₂ : mutualInfoRV (X₂ t)
      (fun ω ↦ (historyWindow X₂ S ω, historyWindow X₁ S ω)) P ≠ ⊤) :
    processInfluence X₁ X₂ P t S ∈ Set.Icc (-1) 1 :=
  influence_mem_Icc
    (transferEntropy_nonneg hX₂t hX₂S hX₁S hfin₂)
    (transferEntropy_nonneg hX₁t hX₁S hX₂S hfin₁)

/-- Epistemic influence vanishes when each process's present value is independent of the joint
past of both processes. -/
theorem processInfluence_eq_zero_of_indepFun {T Ω E₁ E₂ : Type*}
    [MeasurableSpace E₁] [MeasurableSpace E₂] [MeasurableSpace Ω]
    {N : ℕ} {X₁ : T → Ω → E₁} {X₂ : T → Ω → E₂} {P : Measure Ω} [IsProbabilityMeasure P]
    {t : T} {S : Fin N → T}
    (hX₁t : AEMeasurable (X₁ t) P)
    (hX₂t : AEMeasurable (X₂ t) P)
    (hX₁S : AEMeasurable (historyWindow X₁ S) P)
    (hX₂S : AEMeasurable (historyWindow X₂ S) P)
    (hindep₁ : IndepFun (X₁ t)
      (fun ω ↦ (historyWindow X₁ S ω, historyWindow X₂ S ω)) P)
    (hindep₂ : IndepFun (X₂ t)
      (fun ω ↦ (historyWindow X₂ S ω, historyWindow X₁ S ω)) P) :
    processInfluence X₁ X₂ P t S = 0 := by
  rw [processInfluence_def,
    transferEntropy_eq_zero_of_indepFun hX₂t hX₂S hX₁S hindep₂,
    transferEntropy_eq_zero_of_indepFun hX₁t hX₁S hX₂S hindep₁,
    influence_zero_zero]

/-- Epistemic influence from $X_1$ to $X_2$ equals $+1$ if and only if
$\mathcal{T}_{1 \to 2} > 0$ and $\mathcal{T}_{2 \to 1} = 0$. -/
theorem processInfluence_eq_one_iff {T Ω E₁ E₂ : Type*}
    [MeasurableSpace E₁] [MeasurableSpace E₂] [MeasurableSpace Ω]
    {N : ℕ} {X₁ : T → Ω → E₁} {X₂ : T → Ω → E₂} {P : Measure Ω} [IsProbabilityMeasure P]
    {t : T} {S : Fin N → T}
    (hX₁t : AEMeasurable (X₁ t) P)
    (hX₂t : AEMeasurable (X₂ t) P)
    (hX₁S : AEMeasurable (historyWindow X₁ S) P)
    (hX₂S : AEMeasurable (historyWindow X₂ S) P)
    (hfin₁ : mutualInfoRV (X₁ t)
      (fun ω ↦ (historyWindow X₁ S ω, historyWindow X₂ S ω)) P ≠ ⊤)
    (hfin₂ : mutualInfoRV (X₂ t)
      (fun ω ↦ (historyWindow X₂ S ω, historyWindow X₁ S ω)) P ≠ ⊤) :
    processInfluence X₁ X₂ P t S = 1 ↔
      0 < transferEntropy X₂ X₁ P t S ∧ transferEntropy X₁ X₂ P t S = 0 :=
  influence_eq_one_iff
    (transferEntropy_nonneg hX₂t hX₂S hX₁S hfin₂)
    (transferEntropy_nonneg hX₁t hX₁S hX₂S hfin₁)

end EpistemicInfluence

end Papers.arxiv_2201_04642
