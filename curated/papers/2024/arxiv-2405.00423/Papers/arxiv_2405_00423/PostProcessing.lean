module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ni Ding, Mohammad Amin Zarrabian, Parastoo
   Sadeghi, "$\alpha$-leakage by R\'{e}nyi Divergence and Sibson Mutual Information",
   arXiv:2405.00423 (v1), https://arxiv.org/abs/2405.00423. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Renyi.DataProcessing
public import Papers.arxiv_2405_00423.AlphaLeakage

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Probability.ProbabilityMassFunction.Monad
import TauCeti.Probability.Kernel.PMF

/-!
# Post-Processing, Scaled Distributions, and Fixed-Channel Arimoto $\alpha$-Leakage

This module formalizes the post-processing and Arimoto $\alpha$-leakage foundations of Section IV-A
(*Existing $\alpha$-Leakage*) of Ni Ding, Mohammad Amin Zarrabian, and Parastoo Sadeghi,
*$\alpha$-leakage by Rényi Divergence and Sibson Mutual Information* (`arXiv:2405.00423v1`):

1. The discrete Rényi data processing inequality across all extended orders $\alpha \in [0, \infty]$
   via `InformationTheory.renyiDiv_comp_right_le` and `ProbabilityTheory.Kernel.ofPMF`.
2. The Markov chain model $U - X - Y - \hat{U}$ (`markovChannel`) and **Corollary 1**
   (`\label{coro:PostProcess}`, Equations (9)–(10), `\label{eq:PostProcessD}` and
   `\label{eq:PostProcessSibson}`) over **all** finite alphabets $U$ consistent with
   $(\mathbf{P}_X, \mathbf{P}_{Y|X})$ (Footnote 4), via `exists_finiteMarkovSource_of_fintype` and
   `iSup_jointFTildeInfoGainEReal_markov_le`.
3. The scaled distribution $\mathbf{P}_{U_\alpha}$ (`scaledPMF`), Arimoto $\alpha$-leakage
   $\mathcal{L}_\alpha(U \to Y)$ across all extended orders $\alpha \in [0, \infty]$
   ($I_\alpha^{\mathrm{S}}(\mathbf{P}_{U_\alpha}, \mathbf{P}_{Y|U})$ for $\alpha \in [0, \infty)$
   and multiplicative Bayes-vulnerability / min-entropy leakage at $\alpha = \infty$ as the
   $\alpha \to \infty$ limit `tendsto_arimotoAlphaLeakage_atTop`; lines 376–388), pointwise maximal
   leakage at $\alpha = \infty$ (line 392), and the fixed-channel supremum equivalences Equations
   (11)–(12) (`\label{eq:DUAlpha2DU}` in both `ℝ` and `EReal`, and `\label{eq:Arimoto2Sibson}` for
   $\alpha \in (0, \infty]$, connected to `InformationTheory.renyiCapacity`).

## Main declarations

* `Papers.arxiv_2405_00423.pmfRenyiDiv_bind_le`: discrete Rényi DPI for all
  $\alpha \in [0, \infty]$.
* `Papers.arxiv_2405_00423.markovChannel`,
  `Papers.arxiv_2405_00423.pmfRenyiDiv_markov_posterior_le`,
  `Papers.arxiv_2405_00423.channelSibsonMutualInfo_markov_le`,
  `Papers.arxiv_2405_00423.jointFTildeInfoGainEReal_markov_le`,
  `Papers.arxiv_2405_00423.iSup_jointFTildeInfoGainEReal_markov_le`,
  `Papers.arxiv_2405_00423.isGreatest_postProcess_pmfRenyiDiv`,
  `Papers.arxiv_2405_00423.csSup_postProcess_pmfRenyiDiv_eq`,
  `Papers.arxiv_2405_00423.isGreatest_postProcess_channelSibsonMutualInfo`,
  `Papers.arxiv_2405_00423.csSup_postProcess_channelSibsonMutualInfo_eq`: Corollary 1
  (`\label{coro:PostProcess}`, Equations (9)–(10)) over all finite alphabets $U$.
* `Papers.arxiv_2405_00423.scaledPMF`, `Papers.arxiv_2405_00423.scaledPMF_surjective`,
  `Papers.arxiv_2405_00423.scaledPMF_map_equiv`,
  `Papers.arxiv_2405_00423.arimotoAlphaLeakage`,
  `Papers.arxiv_2405_00423.arimotoAlphaLeakage_zero`,
  `Papers.arxiv_2405_00423.arimotoAlphaLeakage_top`,
  `Papers.arxiv_2405_00423.tendsto_arimotoAlphaLeakage_atTop`,
  `Papers.arxiv_2405_00423.arimotoAlphaLeakage_top_le_channelSibsonMutualInfo`,
  `Papers.arxiv_2405_00423.arimotoAlphaLeakage_top_uniform_eq`,
  `Papers.arxiv_2405_00423.arimotoAlphaLeakage_ofReal_eq_fTildeMean_posterior`,
  `Papers.arxiv_2405_00423.arimotoAlphaLeakage_equiv_eq`,
  `Papers.arxiv_2405_00423.exists_finiteMarkovSource_of_fintype`,
  `Papers.arxiv_2405_00423.pmfRenyiDiv_posteriorPMF_scaledPMF_eq`,
  `Papers.arxiv_2405_00423.pmfRenyiDiv_top_posteriorPMF_eq`,
  `Papers.arxiv_2405_00423.iSup_scaled_pmfRenyiDiv_eq`,
  `Papers.arxiv_2405_00423.iSup_scaled_pmfRenyiDiv_ereal_eq`,
  `Papers.arxiv_2405_00423.iSup_scaled_channelSibsonMutualInfo_eq`,
  `Papers.arxiv_2405_00423.iSup_arimotoAlphaLeakage_eq_renyiCapacity`.

## Source correspondence

* `\label{coro:PostProcess}`,
  Footnote 4 in `ITW2024.tex` (lines 360–370).
* Lines 374–389, and pointwise maximal
  leakage on line 392 in `ITW2024.tex` (fixed-channel form).
  See `Papers.arxiv_2405_00423.ExistingAlphaLeakage` and `Papers/arxiv_2405_00423/README.md`
  (`## Formalization Notes` and `## Refuted Key Results`) for the Markov-constrained claims on
  lines 390 and 392.

## Formalization notes

See `Papers/arxiv_2405_00423/README.md` (`## Formalization Notes` and `## Refuted Key Results`)
and `Papers.arxiv_2405_00423.ExistingAlphaLeakage`.
-/

public section

noncomputable section

open InformationTheory MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2405_00423

/-! ### Discrete Rényi Data Processing Inequality and Markov Chains $U - X - Y$ -/

section PostProcessing

variable {U X Y : Type*}

/-- Pushforward of support inclusion under `PMF.bind`. -/
theorem bind_support_subset {P Q : PMF X} (hPQ : P.support ⊆ Q.support) (K : DiscreteChannel X U) :
    (P.bind K).support ⊆ (Q.bind K).support := by
  intro u hu
  rw [PMF.mem_support_bind_iff] at hu ⊢
  obtain ⟨x, hxP, hxu⟩ := hu
  exact ⟨x, hPQ hxP, hxu⟩

/-- **Discrete Rényi data processing inequality across all extended orders
$\alpha \in [0, \infty]$**: derived directly from `InformationTheory.renyiDiv_comp_right_le` and
`PMF.toMeasure_bind`. -/
theorem pmfRenyiDiv_bind_le [Fintype U] [Fintype X] (α : ℝ≥0∞) (P Q : PMF X)
    (hPQ : P.support ⊆ Q.support) (K : DiscreteChannel X U) :
    pmfRenyiDiv α (P.bind K) (Q.bind K) ≤ pmfRenyiDiv α P Q := by
  have hPQ' : (P.bind K).support ⊆ (Q.bind K).support := bind_support_subset hPQ K
  let _ : MeasurableSpace X := ⊤
  let _ : DiscreteMeasurableSpace X := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace U := ⊤
  let _ : DiscreteMeasurableSpace U := ⟨fun _ ↦ trivial⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (pmfRenyiDiv_nonneg α P Q hPQ),
    ofReal_pmfRenyiDiv_eq_renyiDiv α (P.bind K) (Q.bind K) hPQ',
    ofReal_pmfRenyiDiv_eq_renyiDiv α P Q hPQ,
    PMF.toMeasure_bind, PMF.toMeasure_bind]
  exact InformationTheory.renyiDiv_comp_right_le α (Kernel.ofPMF K)

/-- In a Markov chain $U - X - Y$, given transition channels $\mathbf{P}_{X|U} : U \to \triangle_X$
and $\mathbf{P}_{Y|X} : X \to \triangle_Y$, the induced channel
$\mathbf{P}_{Y|U} : U \to \triangle_Y$ is
$P_{Y|U}(y|u) = \sum_{x \in X} P_{X|U}(x|u) P_{Y|X}(y|x)$. -/
def markovChannel (P_X_given_U : DiscreteChannel U X) (W : DiscreteChannel X Y) :
    DiscreteChannel U Y :=
  fun u ↦ (P_X_given_U u).bind W

/-- Definitional unfolding of `markovChannel`. -/
theorem markovChannel_def (P_X_given_U : DiscreteChannel U X) (W : DiscreteChannel X Y) (u : U) :
    markovChannel P_X_given_U W u = (P_X_given_U u).bind W := (rfl)

/-- If $\mathbf{P}_U.\mathrm{bind}\ \mathbf{P}_{X|U} = \mathbf{P}_X$, the output distribution
$\mathbf{P}_Y$ of $(\mathbf{P}_U, \mathbf{P}_{Y|U})$ coincides with that of
$(\mathbf{P}_X, \mathbf{P}_{Y|X})$. -/
theorem channelOutputPMF_markovChannel {P_U : PMF U} {P_X_given_U : DiscreteChannel U X}
    {P_X : PMF X} (hUX : P_U.bind P_X_given_U = P_X) (W : DiscreteChannel X Y) :
    channelOutputPMF P_U (markovChannel P_X_given_U W) = channelOutputPMF P_X W := by
  change P_U.bind (fun u ↦ (P_X_given_U u).bind W) = P_X.bind W
  rw [← hUX, PMF.bind_bind]

/-- In a Markov chain $U - X - Y$ with $\mathbf{P}_U.\mathrm{bind}\ \mathbf{P}_{X|U} =
\mathbf{P}_X$, pushing $\mathbf{P}_X$ through the backward transition kernel $\mathbf{P}_{U|X}$
recovers $\mathbf{P}_U$. -/
theorem bind_posteriorPMF_eq_prior [Fintype U] [Finite X] {P_U : PMF U}
    {P_X_given_U : DiscreteChannel U X} {P_X : PMF X} (hUX : P_U.bind P_X_given_U = P_X) :
    P_X.bind (fun x ↦ posteriorPMF P_U P_X_given_U x) = P_U := by
  let _ : Fintype X := Fintype.ofFinite X
  have hout : channelOutputPMF P_U P_X_given_U = P_X := hUX
  ext u
  rw [← ENNReal.toReal_eq_toReal_iff' ((P_X.bind _).apply_ne_top u) (P_U.apply_ne_top u)]
  change (channelOutputPMF P_X (fun x ↦ posteriorPMF P_U P_X_given_U x) u).toReal = (P_U u).toReal
  rw [toReal_channelOutputPMF_apply]
  calc
    ∑ x : X, (P_X x).toReal * (posteriorPMF P_U P_X_given_U x u).toReal
      = ∑ x : X, (channelOutputPMF P_U P_X_given_U x).toReal *
          (posteriorPMF P_U P_X_given_U x u).toReal := by
        refine Finset.sum_congr rfl fun x _ ↦ by rw [hout]
    _ = ∑ x : X, (P_X_given_U u x).toReal * (P_U u).toReal := by
        refine Finset.sum_congr rfl fun x _ ↦
          channelOutputPMF_mul_posteriorPMF_toReal P_U P_X_given_U u x
    _ = (P_U u).toReal := by
        rw [← Finset.sum_mul, (P_X_given_U u).sum_toReal_eq_one, one_mul]

/-- In a Markov chain $U - X - Y$ with
$\mathbf{P}_U.\mathrm{bind}\ \mathbf{P}_{X|U} = \mathbf{P}_X$, the posterior
$\mathbf{P}_{U|Y=y}$ equals $(\mathbf{P}_{X|Y=y}).\mathrm{bind}\ \mathbf{P}_{U|X}$
for every $y \in Y$. -/
theorem posteriorPMF_markovChannel [Fintype U] [Fintype X] {P_U : PMF U}
    {P_X_given_U : DiscreteChannel U X} {P_X : PMF X} (hUX : P_U.bind P_X_given_U = P_X)
    (W : DiscreteChannel X Y) (y : Y) :
    posteriorPMF P_U (markovChannel P_X_given_U W) y =
      (posteriorPMF P_X W y).bind (fun x ↦ posteriorPMF P_U P_X_given_U x) := by
  have hout_UX : channelOutputPMF P_U P_X_given_U = P_X := hUX
  have hout_Y : channelOutputPMF P_U (markovChannel P_X_given_U W) = channelOutputPMF P_X W :=
    channelOutputPMF_markovChannel hUX W
  by_cases hy : channelOutputPMF P_X W y ≠ 0
  · have hy' : channelOutputPMF P_U (markovChannel P_X_given_U W) y ≠ 0 := by rwa [hout_Y]
    ext u
    rw [← ENNReal.toReal_eq_toReal_iff'
      ((posteriorPMF P_U (markovChannel P_X_given_U W) y).apply_ne_top u)
      (((posteriorPMF P_X W y).bind _).apply_ne_top u),
      posteriorPMF_toReal_of_ne_zero hy', hout_Y]
    change (markovChannel P_X_given_U W u y).toReal * (P_U u).toReal /
        (channelOutputPMF P_X W y).toReal =
      (channelOutputPMF (posteriorPMF P_X W y) (fun x ↦ posteriorPMF P_U P_X_given_U x) u).toReal
    rw [toReal_channelOutputPMF_apply (posteriorPMF P_X W y)
      (fun x ↦ posteriorPMF P_U P_X_given_U x) u]
    have hmarkov_toReal : (markovChannel P_X_given_U W u y).toReal =
        ∑ x : X, (P_X_given_U u x).toReal * (W x y).toReal :=
      toReal_channelOutputPMF_apply (P_X_given_U u) W y
    rw [hmarkov_toReal, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [posteriorPMF_toReal_of_ne_zero hy x]
    have hbayes := channelOutputPMF_mul_posteriorPMF_toReal P_U P_X_given_U u x
    rw [hout_UX] at hbayes
    calc
      (P_X_given_U u x).toReal * (W x y).toReal * (P_U u).toReal /
          (channelOutputPMF P_X W y).toReal
        = (W x y).toReal * ((P_X_given_U u x).toReal * (P_U u).toReal) /
            (channelOutputPMF P_X W y).toReal := by ring
      _ = (W x y).toReal * ((P_X x).toReal * (posteriorPMF P_U P_X_given_U x u).toReal) /
            (channelOutputPMF P_X W y).toReal := by rw [← hbayes]
      _ = (W x y).toReal * (P_X x).toReal / (channelOutputPMF P_X W y).toReal *
            (posteriorPMF P_U P_X_given_U x u).toReal := by ring
  · push Not at hy
    have hy' : channelOutputPMF P_U (markovChannel P_X_given_U W) y = 0 := by rwa [hout_Y]
    rw [posteriorPMF_of_eq_zero hy, posteriorPMF_of_eq_zero hy',
      bind_posteriorPMF_eq_prior hUX]

/-- **Post-processing inequality for $Y$-elementary $\alpha$-leakage (Corollary 1,
`\label{eq:PostProcessD}` upper bound)**: in any Markov chain $U - X - Y$ with
$\mathbf{P}_U.\mathrm{bind}\ \mathbf{P}_{X|U} = \mathbf{P}_X$, for all $\alpha \in [0, \infty]$
and $y \in Y$,
$$D_\alpha(\mathbf{P}_{U|Y=y} \Vert \mathbf{P}_U) \le
  D_\alpha(\mathbf{P}_{X|Y=y} \Vert \mathbf{P}_X).$$ -/
theorem pmfRenyiDiv_markov_posterior_le [Fintype U] [Fintype X] (α : ℝ≥0∞) {P_U : PMF U}
    {P_X_given_U : DiscreteChannel U X} {P_X : PMF X} (hUX : P_U.bind P_X_given_U = P_X)
    (W : DiscreteChannel X Y) (y : Y) :
    pmfRenyiDiv α (posteriorPMF P_U (markovChannel P_X_given_U W) y) P_U ≤
      pmfRenyiDiv α (posteriorPMF P_X W y) P_X := by
  have h1 := posteriorPMF_markovChannel hUX W y
  have h2 := (bind_posteriorPMF_eq_prior hUX).symm
  have hle := pmfRenyiDiv_bind_le α (posteriorPMF P_X W y) P_X
    (posteriorPMF_support_subset P_X W y) (fun x ↦ posteriorPMF P_U P_X_given_U x)
  rwa [← h1, ← h2] at hle

/-- **Post-processing inequality for Sibson mutual information (Corollary 1,
`\label{eq:PostProcessSibson}` upper bound)**: in any Markov chain $U - X - Y$ with
$\mathbf{P}_U.\mathrm{bind}\ \mathbf{P}_{X|U} = \mathbf{P}_X$, for all $\alpha \in [0, \infty]$,
$$I_\alpha^{\mathrm{S}}(\mathbf{P}_U, \mathbf{P}_{Y|U}) \le
  I_\alpha^{\mathrm{S}}(\mathbf{P}_X, \mathbf{P}_{Y|X}).$$ -/
theorem channelSibsonMutualInfo_markov_le [Finite U] [Finite X] [Finite Y] (α : ℝ≥0∞)
    {P_U : PMF U} {P_X_given_U : DiscreteChannel U X} {P_X : PMF X}
    (hUX : P_U.bind P_X_given_U = P_X) (W : DiscreteChannel X Y) :
    channelSibsonMutualInfo α P_U (markovChannel P_X_given_U W) ≤
      channelSibsonMutualInfo α P_X W := by
  let _ : Fintype U := Fintype.ofFinite U
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  have hout : channelOutputPMF P_U (markovChannel P_X_given_U W) = channelOutputPMF P_X W :=
    channelOutputPMF_markovChannel hUX W
  have hpt : ∀ y : Y,
      pmfRenyiDiv α (posteriorPMF P_U (markovChannel P_X_given_U W) y) P_U ≤
        pmfRenyiDiv α (posteriorPMF P_X W y) P_X :=
    pmfRenyiDiv_markov_posterior_le α hUX W
  by_cases h0 : α = 0
  · subst h0
    simp only [channelSibsonMutualInfo_zero_eq_inf_posterior, hout]
    exact Finset.le_inf' _ _ fun y hy ↦ (Finset.inf'_le _ hy).trans (hpt y)
  by_cases h1 : α = 1
  · subst h1
    simp only [channelSibsonMutualInfo_one_eq_sum_posterior, hout]
    exact Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hpt y) ENNReal.toReal_nonneg
  by_cases htop : α = ∞
  · subst htop
    simp only [channelSibsonMutualInfo_top_eq_log_sum_posterior, hout]
    obtain ⟨y₀, hy₀⟩ := suppFinset_nonempty (channelOutputPMF P_X W)
    have hpos : 0 < ∑ y ∈ suppFinset (channelOutputPMF P_X W),
        (channelOutputPMF P_X W y).toReal *
          Real.exp (pmfRenyiDiv ∞ (posteriorPMF P_U (markovChannel P_X_given_U W) y) P_U) :=
      (mul_pos (toReal_pos_of_mem_suppFinset hy₀) (Real.exp_pos _)).trans_le
        (Finset.single_le_sum (fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le) hy₀)
    exact Real.log_le_log hpos (Finset.sum_le_sum fun y _ ↦
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hpt y)) ENNReal.toReal_nonneg)
  · set r : ℝ := α.toReal
    have hr₀ : 0 < r := ENNReal.toReal_pos h0 htop
    have hr₁ : r ≠ 1 := fun h ↦ h1 ((ENNReal.toReal_eq_one_iff α).1 h)
    have hα_eq : α = ENNReal.ofReal r := (ENNReal.ofReal_toReal htop).symm
    rw [hα_eq] at hpt ⊢
    rw [channelSibsonMutualInfo_ofReal_eq_fTildeMean_posterior hr₀ hr₁ P_U
        (markovChannel P_X_given_U W),
      channelSibsonMutualInfo_ofReal_eq_fTildeMean_posterior hr₀ hr₁ P_X W]
    simp only [hout]
    exact fTildeMean_suppFinset_mono hr₀ hr₁ (channelOutputPMF P_X W) fun y _ ↦ hpt y

/-- **Post-processing bound on joint $\tilde{f}$-mean information gain for the Markov chain
$U - X - Y - \hat{U}$**: for all $\alpha \in [0, \infty]$ and any soft decision
$\mathbf{P}_{\hat{U}|Y} : Y \to \triangle_U$,
$$\tilde{D}_\alpha(\mathbf{P}_{\hat{U}|Y=y} \Vert \mathbf{P}_U \mid
  \mathbf{P}_{Y|U} \otimes \mathbf{P}_U) \le I_\alpha^{\mathrm{S}}(\mathbf{P}_X,
  \mathbf{P}_{Y|X}).$$
-/
theorem jointFTildeInfoGainEReal_markov_le [Fintype U] [Finite X] [Fintype Y] (α : ℝ≥0∞)
    (P_UHat_given_Y : DiscreteChannel Y U) {P_U : PMF U} {P_X_given_U : DiscreteChannel U X}
    {P_X : PMF X} (hUX : P_U.bind P_X_given_U = P_X) (W : DiscreteChannel X Y) :
    jointFTildeInfoGainEReal α P_UHat_given_Y P_U (markovChannel P_X_given_U W) ≤
      (channelSibsonMutualInfo α P_X W : EReal) :=
  ((isGreatest_jointFTildeInfoGainEReal α P_U (markovChannel P_X_given_U W)).2
    ⟨P_UHat_given_Y, rfl⟩).trans
    (EReal.coe_le_coe_iff.2 (channelSibsonMutualInfo_markov_le α hUX W))

/-- **Post-processing supremum bound for $U - X - Y - \hat{U}$ (Corollary 1)**: for all
$\alpha \in [0, \infty]$,
$$\sup_{\mathbf{P}_{\hat{U}|Y}} \tilde{D}_\alpha(\mathbf{P}_{\hat{U}|Y=y} \Vert \mathbf{P}_U \mid
  \mathbf{P}_{Y|U} \otimes \mathbf{P}_U) \le I_\alpha^{\mathrm{S}}(\mathbf{P}_X,
  \mathbf{P}_{Y|X}).$$
-/
theorem iSup_jointFTildeInfoGainEReal_markov_le [Fintype U] [Finite X] [Fintype Y] (α : ℝ≥0∞)
    {P_U : PMF U} {P_X_given_U : DiscreteChannel U X} {P_X : PMF X}
    (hUX : P_U.bind P_X_given_U = P_X) (W : DiscreteChannel X Y) :
    (⨆ P_UHat_given_Y : DiscreteChannel Y U,
      jointFTildeInfoGainEReal α P_UHat_given_Y P_U (markovChannel P_X_given_U W)) ≤
      (channelSibsonMutualInfo α P_X W : EReal) :=
  iSup_le fun P_UHat_given_Y ↦ jointFTildeInfoGainEReal_markov_le α P_UHat_given_Y hUX W

/-! ### Corollary 1 over ALL Finite Alphabets $U$ -/

/-- A finite Markov-chain source $(U, \mathbf{P}_U, \mathbf{P}_{X|U})$ with alphabet
$U = \mathrm{Fin}\ n$, ranging over **all** finite alphabets up to bijection (Footnote 4). -/
abbrev FiniteMarkovSource (X : Type*) : Type _ :=
  Σ n : ℕ, PMF (Fin n) × DiscreteChannel (Fin n) X

private lemma markovChannel_equiv_pure (e : U ≃ X) (W : DiscreteChannel X Y) :
    markovChannel (fun u : U ↦ PMF.pure (e u)) W = fun u ↦ W (e u) := by
  ext u y
  simp [markovChannel_def]

private lemma map_symm_bind_pure (e : U ≃ X) (P_X : PMF X) :
    (P_X.map e.symm).bind (fun u : U ↦ PMF.pure (e u)) = P_X := by
  ext x
  simp [PMF.bind_map]

private lemma pmfRenyiDiv_equiv_eq [Fintype U] [Fintype X] (α : ℝ≥0∞) (e : U ≃ X) (P_X : PMF X)
    (W : DiscreteChannel X Y) (y : Y) :
    pmfRenyiDiv α (posteriorPMF (P_X.map e.symm)
      (markovChannel (fun u ↦ PMF.pure (e u)) W) y) (P_X.map e.symm) =
      pmfRenyiDiv α (posteriorPMF P_X W y) P_X := by
  have hUX : (P_X.map e.symm).bind (fun u ↦ PMF.pure (e u)) = P_X := map_symm_bind_pure e P_X
  have hXU : P_X.bind (fun x ↦ PMF.pure (e.symm x)) = P_X.map e.symm := by
    ext u; simp [PMF.map]
  have hW : markovChannel (fun x ↦ PMF.pure (e.symm x))
      (markovChannel (fun u ↦ PMF.pure (e u)) W) = W := by
    ext x y'; simp [markovChannel_def]
  refine le_antisymm (pmfRenyiDiv_markov_posterior_le α hUX W y) ?_
  simpa [hW] using pmfRenyiDiv_markov_posterior_le α hXU
    (markovChannel (fun u ↦ PMF.pure (e u)) W) y

private lemma channelSibsonMutualInfo_equiv_eq [Finite U] [Finite X] [Finite Y] (α : ℝ≥0∞)
    (e : U ≃ X) (P_X : PMF X) (W : DiscreteChannel X Y) :
    channelSibsonMutualInfo α (P_X.map e.symm) (markovChannel (fun u ↦ PMF.pure (e u)) W) =
      channelSibsonMutualInfo α P_X W := by
  have hUX : (P_X.map e.symm).bind (fun u ↦ PMF.pure (e u)) = P_X := map_symm_bind_pure e P_X
  have hXU : P_X.bind (fun x ↦ PMF.pure (e.symm x)) = P_X.map e.symm := by
    ext u; simp [PMF.map]
  have hW : markovChannel (fun x ↦ PMF.pure (e.symm x))
      (markovChannel (fun u ↦ PMF.pure (e u)) W) = W := by
    ext x y'; simp [markovChannel_def]
  refine le_antisymm (channelSibsonMutualInfo_markov_le α hUX W) ?_
  simpa [hW] using channelSibsonMutualInfo_markov_le α hXU
    (markovChannel (fun u ↦ PMF.pure (e u)) W)

/-- **Corollary 1, Equation (9) (`\label{eq:PostProcessD}`, `IsGreatest` form over all finite
alphabets $U$)**: for all $\alpha \in [0, \infty]$ and $y \in Y$,
$D_\alpha(\mathbf{P}_{X|Y=y} \Vert \mathbf{P}_X)$ is the greatest value of
$D_\alpha(\mathbf{P}_{U|Y=y} \Vert \mathbf{P}_U)$ over **all** finite Markov chains $U - X - Y$
consistent with $(\mathbf{P}_X, \mathbf{P}_{Y|X})$ (Footnote 4). -/
theorem isGreatest_postProcess_pmfRenyiDiv [Fintype X] (α : ℝ≥0∞) (P_X : PMF X)
    (W : DiscreteChannel X Y) (y : Y) :
    IsGreatest ((fun s : FiniteMarkovSource X ↦
      pmfRenyiDiv α (posteriorPMF s.2.1 (markovChannel s.2.2 W) y) s.2.1) ''
        {s : FiniteMarkovSource X | s.2.1.bind s.2.2 = P_X})
      (pmfRenyiDiv α (posteriorPMF P_X W y) P_X) := by
  let e : Fin (Fintype.card X) ≃ X := (Fintype.equivFin X).symm
  refine ⟨⟨⟨Fintype.card X, P_X.map e.symm, fun u ↦ PMF.pure (e u)⟩,
    map_symm_bind_pure e P_X, pmfRenyiDiv_equiv_eq α e P_X W y⟩, ?_⟩
  rintro _ ⟨⟨n, P_U, K⟩, hUX, rfl⟩
  exact pmfRenyiDiv_markov_posterior_le α hUX W y

/-- **Corollary 1, Equation (9) (`\label{eq:PostProcessD}`, `sSup` form over all finite alphabets
$U$)**: for all $\alpha \in [0, \infty]$ and $y \in Y$,
$$\sup_{U : U - X - Y} D_\alpha(\mathbf{P}_{U|Y=y} \Vert \mathbf{P}_U) =
  D_\alpha(\mathbf{P}_{X|Y=y} \Vert \mathbf{P}_X).$$ -/
theorem csSup_postProcess_pmfRenyiDiv_eq [Fintype X] (α : ℝ≥0∞) (P_X : PMF X)
    (W : DiscreteChannel X Y) (y : Y) :
    sSup ((fun s : FiniteMarkovSource X ↦
      pmfRenyiDiv α (posteriorPMF s.2.1 (markovChannel s.2.2 W) y) s.2.1) ''
        {s : FiniteMarkovSource X | s.2.1.bind s.2.2 = P_X}) =
      pmfRenyiDiv α (posteriorPMF P_X W y) P_X :=
  (isGreatest_postProcess_pmfRenyiDiv α P_X W y).csSup_eq

/-- **Corollary 1, Equation (10) (`\label{eq:PostProcessSibson}`, `IsGreatest` form over all finite
alphabets $U$)**: for all $\alpha \in [0, \infty]$,
$I_\alpha^{\mathrm{S}}(\mathbf{P}_X, \mathbf{P}_{Y|X})$ is the greatest value of
$I_\alpha^{\mathrm{S}}(\mathbf{P}_U, \mathbf{P}_{Y|U})$ over **all** finite Markov chains
$U - X - Y$ consistent with $(\mathbf{P}_X, \mathbf{P}_{Y|X})$ (Footnote 4). -/
theorem isGreatest_postProcess_channelSibsonMutualInfo [Finite X] [Finite Y] (α : ℝ≥0∞)
    (P_X : PMF X) (W : DiscreteChannel X Y) :
    IsGreatest ((fun s : FiniteMarkovSource X ↦
      channelSibsonMutualInfo α s.2.1 (markovChannel s.2.2 W)) ''
        {s : FiniteMarkovSource X | s.2.1.bind s.2.2 = P_X})
      (channelSibsonMutualInfo α P_X W) := by
  let _ : Fintype X := Fintype.ofFinite X
  let e : Fin (Fintype.card X) ≃ X := (Fintype.equivFin X).symm
  refine ⟨⟨⟨Fintype.card X, P_X.map e.symm, fun u ↦ PMF.pure (e u)⟩,
    map_symm_bind_pure e P_X, channelSibsonMutualInfo_equiv_eq α e P_X W⟩, ?_⟩
  rintro _ ⟨⟨n, P_U, K⟩, hUX, rfl⟩
  exact channelSibsonMutualInfo_markov_le α hUX W

/-- **Corollary 1, Equation (10) (`\label{eq:PostProcessSibson}`, `sSup` form over all finite
alphabets $U$)**: for all $\alpha \in [0, \infty]$,
$$\sup_{U : U - X - Y} I_\alpha^{\mathrm{S}}(\mathbf{P}_U, \mathbf{P}_{Y|U}) =
  I_\alpha^{\mathrm{S}}(\mathbf{P}_X, \mathbf{P}_{Y|X}).$$ -/
theorem csSup_postProcess_channelSibsonMutualInfo_eq [Finite X] [Finite Y] (α : ℝ≥0∞)
    (P_X : PMF X) (W : DiscreteChannel X Y) :
    sSup ((fun s : FiniteMarkovSource X ↦
      channelSibsonMutualInfo α s.2.1 (markovChannel s.2.2 W)) ''
        {s : FiniteMarkovSource X | s.2.1.bind s.2.2 = P_X}) =
      channelSibsonMutualInfo α P_X W :=
  (isGreatest_postProcess_channelSibsonMutualInfo α P_X W).csSup_eq

end PostProcessing

/-! ### Scaled Distributions $\mathbf{P}_{U_\alpha}$, Arimoto $\alpha$-Leakage, and Fixed-Channel
Equations (11)–(12) -/

section ScaledAndArimoto

variable {U Y : Type*}

/-- The scaled probability distribution $\mathbf{P}_{U_\alpha} \in \triangle_U$ of Section IV-A
(line 380), defined by
$$P_{U_\alpha}(u) = \frac{P_U^\alpha(u)}{\sum_{u' \in U} P_U^\alpha(u')}$$
for finite order $\alpha \in (0, \infty)$ (and supported on $\mathrm{supp}(P_U)$ for all
$\alpha \in \mathbb{R}$). -/
def scaledPMF [Fintype U] (α : ℝ) (P_U : PMF U) : PMF U :=
  mkNormalizedPMF (fun u ↦ if P_U u ≠ 0 then (P_U u).toReal ^ α else 0)
    (fun u ↦ by
      by_cases hu : P_U u ≠ 0
      · rw [ite_eq_left hu]
        exact Real.rpow_nonneg ENNReal.toReal_nonneg α
      · rw [ite_eq_right hu])
    (by
      obtain ⟨u₀, hu₀⟩ := suppFinset_nonempty P_U
      refine ⟨u₀, ?_⟩
      rw [ite_eq_left (mem_suppFinset_iff.1 hu₀)]
      exact Real.rpow_pos_of_pos (toReal_pos_of_mem_suppFinset hu₀) α)

/-- Pointwise formula for `(scaledPMF α P_U u).toReal` for $\alpha > 0$ (line 380). -/
theorem scaledPMF_toReal [Fintype U] {α : ℝ} (hα : 0 < α) (P_U : PMF U) (u : U) :
    (scaledPMF α P_U u).toReal =
      (P_U u).toReal ^ α / ∑ u' : U, (P_U u').toReal ^ α := by
  have hweight : ∀ u' : U,
      (if P_U u' ≠ 0 then (P_U u').toReal ^ α else 0) = (P_U u').toReal ^ α := fun u' ↦ by
    by_cases hu' : P_U u' ≠ 0
    · rw [ite_eq_left hu']
    · push Not at hu'
      simp [hu', Real.zero_rpow hα.ne']
  rw [scaledPMF, mkNormalizedPMF_toReal]
  simp_rw [hweight]

/-- Pointwise formula for `(scaledPMF 0 P_U u).toReal`: uniform on `suppFinset P_U`. -/
theorem scaledPMF_zero_toReal [Fintype U] (P_U : PMF U) (u : U) :
    (scaledPMF 0 P_U u).toReal =
      (if P_U u ≠ 0 then (1 : ℝ) else 0) / ((suppFinset P_U).card : ℝ) := by
  rw [scaledPMF, mkNormalizedPMF_toReal]
  simp only [Real.rpow_zero]
  congr 1
  rw [suppFinset_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun u' _ ↦ ?_
  by_cases hu' : P_U u' ≠ 0 <;> simp [hu']

/-- Scaling by $\alpha \in \mathbb{R}$ preserves the support of any probability mass function. -/
@[simp]
theorem support_scaledPMF [Fintype U] (α : ℝ) (P_U : PMF U) :
    (scaledPMF α P_U).support = P_U.support := by
  ext u
  rw [scaledPMF, mem_support_mkNormalizedPMF_iff, PMF.mem_support_iff]
  refine ⟨fun h hu0 ↦ by simp [hu0] at h, fun hu ↦ ?_⟩
  rw [ite_eq_left hu]
  exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hu (P_U.apply_ne_top u)) α

/-- Scaling by $\alpha = 1$ is the identity on $\triangle_U$. -/
@[simp]
theorem scaledPMF_one [Fintype U] (P_U : PMF U) :
    scaledPMF 1 P_U = P_U := by
  ext u
  rw [← ENNReal.toReal_eq_toReal_iff' ((scaledPMF 1 P_U).apply_ne_top u) (P_U.apply_ne_top u),
    scaledPMF_toReal zero_lt_one]
  simp [P_U.sum_toReal_eq_one]

/-- Scaling by $\alpha^{-1}$ is the exact two-sided inverse of scaling by $\alpha > 0$ on
$\triangle_U$. -/
@[simp]
theorem scaledPMF_inv_scaledPMF [Fintype U] {α : ℝ} (hα : 0 < α) (P_U : PMF U) :
    scaledPMF α⁻¹ (scaledPMF α P_U) = P_U := by
  have hα_inv : 0 < α⁻¹ := inv_pos.2 hα
  obtain ⟨u₀, hu₀⟩ := suppFinset_nonempty P_U
  have hZ_pos : 0 < ∑ u' : U, (P_U u').toReal ^ α :=
    (Real.rpow_pos_of_pos (toReal_pos_of_mem_suppFinset hu₀) α).trans_le
      (Finset.single_le_sum (fun u' _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg α)
        (Finset.mem_univ u₀))
  have hZinv_pos : 0 < (∑ u' : U, (P_U u').toReal ^ α) ^ α⁻¹ :=
    Real.rpow_pos_of_pos hZ_pos α⁻¹
  ext u
  rw [← ENNReal.toReal_eq_toReal_iff' ((scaledPMF α⁻¹ (scaledPMF α P_U)).apply_ne_top u)
    (P_U.apply_ne_top u),
    scaledPMF_toReal hα_inv (scaledPMF α P_U) u]
  have hterm : ∀ u' : U, ((scaledPMF α P_U u').toReal) ^ α⁻¹ =
      (P_U u').toReal / (∑ v : U, (P_U v).toReal ^ α) ^ α⁻¹ := fun u' ↦ by
    rw [scaledPMF_toReal hα P_U u', Real.div_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg α)
      hZ_pos.le, ← Real.rpow_mul ENNReal.toReal_nonneg, mul_inv_cancel₀ hα.ne', Real.rpow_one]
  simp_rw [hterm]
  rw [← Finset.sum_div, P_U.sum_toReal_eq_one, div_div_div_cancel_right₀ hZinv_pos.ne', div_one]

/-- For every $\alpha > 0$, `scaledPMF α : PMF U → PMF U` is a bijection on $\triangle_U$. -/
theorem scaledPMF_surjective [Fintype U] {α : ℝ} (hα : 0 < α) :
    Function.Surjective (scaledPMF α : PMF U → PMF U) :=
  fun Q ↦ ⟨scaledPMF α⁻¹ Q, by
    simpa [inv_inv] using scaledPMF_inv_scaledPMF (inv_pos.2 hα) Q⟩

/-- Genuine Arimoto $\alpha$-leakage (Arimoto mutual information / Liao et al. 2019
$\alpha$-leakage) across all extended orders $\alpha \in [0, \infty]$ (Section IV-A, lines
376–379):
- For $\alpha \in [0, \infty)$,
  $\mathcal{L}_\alpha(U \to Y) = I_\alpha^{\mathrm{S}}(\mathbf{P}_{U_\alpha}, \mathbf{P}_{Y|U})$,
  where at $\alpha = 0$ the scaled prior $\mathbf{P}_{U_0}$ is uniform on $\mathrm{supp}(P_U)$
  and at $\alpha = 1$ we have $\mathbf{P}_{U_1} = \mathbf{P}_U$.
- For $\alpha = \infty$,
  $$\mathcal{L}_\infty(U \to Y) =
    \log \frac{\sum_{y \in Y} \max_{u \in \mathrm{supp}(P_U)} P_U(u) P_{Y|U}(y|u)}
      {\max_{u \in \mathrm{supp}(P_U)} P_U(u)}
    = H_\infty(U) - H_\infty^{\mathrm{A}}(U|Y)
    = \lim_{\alpha \to \infty} I_\alpha^{\mathrm{S}}(\mathbf{P}_{U_\alpha}, \mathbf{P}_{Y|U}),$$
  i.e., multiplicative Bayes-vulnerability / min-entropy leakage. -/
def arimotoAlphaLeakage [Fintype U] [Fintype Y] (α : ℝ≥0∞) (P_U : PMF U)
    (W : DiscreteChannel U Y) : ℝ :=
  if α = ∞ then
    Real.log ((∑ y : Y, (suppFinset P_U).sup' (suppFinset_nonempty P_U)
        fun u ↦ (P_U u).toReal * (W u y).toReal) /
      ((suppFinset P_U).sup' (suppFinset_nonempty P_U) fun u ↦ (P_U u).toReal))
  else
    channelSibsonMutualInfo α (scaledPMF α.toReal P_U) W

/-- Definitional unfolding of `arimotoAlphaLeakage`. -/
theorem arimotoAlphaLeakage_def [Fintype U] [Fintype Y] (α : ℝ≥0∞) (P_U : PMF U)
    (W : DiscreteChannel U Y) :
    arimotoAlphaLeakage α P_U W =
      if α = ∞ then
        Real.log ((∑ y : Y, (suppFinset P_U).sup' (suppFinset_nonempty P_U)
            fun u ↦ (P_U u).toReal * (W u y).toReal) /
          ((suppFinset P_U).sup' (suppFinset_nonempty P_U) fun u ↦ (P_U u).toReal))
      else
        channelSibsonMutualInfo α (scaledPMF α.toReal P_U) W := (rfl)

/-- At $\alpha = 0$, Arimoto $0$-leakage equals
$I_0^{\mathrm{S}}(\mathbf{P}_{U_0}, \mathbf{P}_{Y|U})$, where $\mathbf{P}_{U_0}$ is uniform on
$\mathrm{supp}(P_U)$. -/
theorem arimotoAlphaLeakage_zero [Fintype U] [Fintype Y] (P_U : PMF U)
    (W : DiscreteChannel U Y) :
    arimotoAlphaLeakage 0 P_U W = channelSibsonMutualInfo 0 (scaledPMF 0 P_U) W := by
  simp [arimotoAlphaLeakage_def]

/-- For finite order $\alpha \in (0, \infty)$,
$\mathcal{L}_\alpha(U \to Y) = I_\alpha^{\mathrm{S}}(\mathbf{P}_{U_\alpha}, \mathbf{P}_{Y|U})$
(line 377). -/
theorem arimotoAlphaLeakage_ofReal [Fintype U] [Fintype Y] {α : ℝ} (hα₀ : 0 < α) (P_U : PMF U)
    (W : DiscreteChannel U Y) :
    arimotoAlphaLeakage (ENNReal.ofReal α) P_U W =
      channelSibsonMutualInfo (ENNReal.ofReal α) (scaledPMF α P_U) W := by
  simp [arimotoAlphaLeakage_def, ENNReal.toReal_ofReal hα₀.le]

/-- At $\alpha = 1$, Arimoto $\alpha$-leakage equals Shannon / Sibson mutual information. -/
theorem arimotoAlphaLeakage_one [Fintype U] [Fintype Y] (P_U : PMF U) (W : DiscreteChannel U Y) :
    arimotoAlphaLeakage 1 P_U W = channelSibsonMutualInfo 1 P_U W := by
  simp [arimotoAlphaLeakage_def]

/-- At $\alpha = \infty$, Arimoto $\infty$-leakage equals multiplicative Bayes-vulnerability /
min-entropy leakage. -/
theorem arimotoAlphaLeakage_top [Fintype U] [Fintype Y] (P_U : PMF U) (W : DiscreteChannel U Y) :
    arimotoAlphaLeakage ∞ P_U W =
      Real.log ((∑ y : Y, (suppFinset P_U).sup' (suppFinset_nonempty P_U)
          fun u ↦ (P_U u).toReal * (W u y).toReal) /
        ((suppFinset P_U).sup' (suppFinset_nonempty P_U) fun u ↦ (P_U u).toReal)) := by
  simp [arimotoAlphaLeakage_def]

/-- At $\alpha = \infty$, Arimoto $\infty$-leakage (min-entropy leakage) is bounded above by
order-$\infty$ Sibson mutual information (maximal leakage):
$\mathcal{L}_\infty(U \to Y) \le I_\infty^{\mathrm{S}}(\mathbf{P}_U, \mathbf{P}_{Y|U})$. -/
theorem arimotoAlphaLeakage_top_le_channelSibsonMutualInfo [Fintype U] [Fintype Y] (P_U : PMF U)
    (W : DiscreteChannel U Y) :
    arimotoAlphaLeakage ∞ P_U W ≤ channelSibsonMutualInfo ∞ P_U W := by
  rw [arimotoAlphaLeakage_top, show (∞ : ℝ≥0∞) = ⊤ from rfl, channelSibsonMutualInfo_top_eq_sup']
  set M_U : ℝ := (suppFinset P_U).sup' (suppFinset_nonempty P_U) fun u ↦ (P_U u).toReal
  obtain ⟨u₁, hu₁, hM_eq⟩ := Finset.exists_mem_eq_sup' (suppFinset_nonempty P_U)
    fun u ↦ (P_U u).toReal
  have hMU_eq : M_U = (P_U u₁).toReal := hM_eq
  have hMU_pos : 0 < M_U := hMU_eq.symm ▸ toReal_pos_of_mem_suppFinset hu₁
  have hnum_ge : M_U ≤ ∑ y : Y, (suppFinset P_U).sup' (suppFinset_nonempty P_U)
      fun u ↦ (P_U u).toReal * (W u y).toReal := by
    calc M_U = (P_U u₁).toReal * 1 := by rw [hMU_eq, mul_one]
      _ = (P_U u₁).toReal * ∑ y : Y, (W u₁ y).toReal := by rw [(W u₁).sum_toReal_eq_one]
      _ = ∑ y : Y, (P_U u₁).toReal * (W u₁ y).toReal := Finset.mul_sum _ _ _
      _ ≤ ∑ y : Y, (suppFinset P_U).sup' (suppFinset_nonempty P_U)
            fun u ↦ (P_U u).toReal * (W u y).toReal :=
          Finset.sum_le_sum fun y _ ↦
            Finset.le_sup' (fun u ↦ (P_U u).toReal * (W u y).toReal) hu₁
  have hquot_pos : 0 < (∑ y : Y, (suppFinset P_U).sup' (suppFinset_nonempty P_U)
      fun u ↦ (P_U u).toReal * (W u y).toReal) / M_U :=
    div_pos (hMU_pos.trans_le hnum_ge) hMU_pos
  refine Real.log_le_log hquot_pos ?_
  rw [div_le_iff₀' hMU_pos, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ ↦ Finset.sup'_le _ _ fun u hu ↦ ?_
  have hu_mem : u ∈ (Set.toFinite P_U.support).toFinset :=
    (Set.toFinite P_U.support).mem_toFinset.2
      ((PMF.mem_support_iff P_U u).2 (mem_suppFinset_iff.1 hu))
  exact mul_le_mul (Finset.le_sup' (fun u' ↦ (P_U u').toReal) hu)
    (Finset.le_sup' (fun u' ↦ (W u' y).toReal) hu_mem)
    ENNReal.toReal_nonneg hMU_pos.le

/-- For any uniform prior $\mathbf{P}_U \in \triangle_U$ (constant on $U$), Arimoto
$\infty$-leakage attains the order-$\infty$ Rényi capacity $C_\infty(W)$. -/
theorem arimotoAlphaLeakage_top_uniform_eq [Fintype U] [Fintype Y] {P_U : PMF U}
    (hunif : ∀ u u' : U, P_U u = P_U u') (W : DiscreteChannel U Y) :
    arimotoAlphaLeakage ∞ P_U W = renyiCapacity ∞ W := by
  obtain ⟨u₀, hu₀⟩ := suppFinset_nonempty P_U
  let _ : Nonempty U := ⟨u₀⟩
  set c : ℝ := (P_U u₀).toReal
  have hc_pos : 0 < c := toReal_pos_of_mem_suppFinset hu₀
  have htoReal : ∀ u : U, (P_U u).toReal = c := fun u ↦ congrArg ENNReal.toReal (hunif u u₀)
  have hsupp : ∀ u : U, u ∈ suppFinset P_U := fun u ↦
    mem_suppFinset_iff.2 ((hunif u u₀).symm ▸ mem_suppFinset_iff.1 hu₀)
  have hden : (suppFinset P_U).sup' (suppFinset_nonempty P_U) (fun u ↦ (P_U u).toReal) = c :=
    le_antisymm (Finset.sup'_le _ _ fun u _ ↦ (htoReal u).le)
      (Finset.le_sup' (fun u ↦ (P_U u).toReal) hu₀)
  have hnum : ∀ y : Y, (suppFinset P_U).sup' (suppFinset_nonempty P_U)
      (fun u ↦ (P_U u).toReal * (W u y).toReal) =
      c * Finset.univ.sup' Finset.univ_nonempty (fun u : U ↦ (W u y).toReal) := fun y ↦ by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun u _ ↦ ?_
      rw [htoReal u]
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun u' : U ↦ (W u' y).toReal) (Finset.mem_univ u)) hc_pos.le
    · rw [← le_div_iff₀' hc_pos]
      refine Finset.sup'_le _ _ fun u _ ↦ ?_
      rw [le_div_iff₀' hc_pos, ← htoReal u]
      exact Finset.le_sup' (fun u' ↦ (P_U u').toReal * (W u' y).toReal) (hsupp u)
  rw [arimotoAlphaLeakage_top, show (∞ : ℝ≥0∞) = ⊤ from rfl, renyiCapacity_top_eq_log_sum_sup',
    hden]
  congr 1
  simp_rw [hnum]
  rw [← Finset.mul_sum, mul_div_cancel_left₀ _ hc_pos.ne']

/-- **Representation of Arimoto $\alpha$-leakage as an $\tilde{f}$-mean (lines 377–379)**: for
$\alpha \in (0, 1) \cup (1, \infty)$,
$$\mathcal{L}_\alpha(U \to Y) =
  \frac{\alpha}{\alpha - 1} \log \sum_{y \in \mathrm{supp}(P_{Y_\alpha})} P_{Y_\alpha}(y)
    \exp\Big(\frac{\alpha - 1}{\alpha} D_\alpha(\mathbf{P}_{U_\alpha | Y=y} \Vert
      \mathbf{P}_{U_\alpha})\Big).$$ -/
theorem arimotoAlphaLeakage_ofReal_eq_fTildeMean_posterior [Fintype U] [Fintype Y] {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≠ 1) (P_U : PMF U) (W : DiscreteChannel U Y) :
    arimotoAlphaLeakage (ENNReal.ofReal α) P_U W =
      (α / (α - 1)) * Real.log (∑ y ∈ suppFinset (channelOutputPMF (scaledPMF α P_U) W),
        (channelOutputPMF (scaledPMF α P_U) W y).toReal *
          Real.exp (((α - 1) / α) *
            pmfRenyiDiv (ENNReal.ofReal α)
              (posteriorPMF (scaledPMF α P_U) W y) (scaledPMF α P_U))) := by
  rw [arimotoAlphaLeakage_ofReal hα₀,
    channelSibsonMutualInfo_ofReal_eq_fTildeMean_posterior hα₀ hα₁ (scaledPMF α P_U) W]

/-- **Line 388 identity for $D_\alpha(\mathbf{P}_{U_\alpha | Y=y} \Vert \mathbf{P}_{U_\alpha})$**:
for $\alpha \in (0, 1) \cup (1, \infty)$ and $y \in \mathrm{supp}(P_{Y_\alpha})$,
$$D_\alpha(\mathbf{P}_{U_\alpha | Y=y} \Vert \mathbf{P}_{U_\alpha}) =
  \frac{1}{\alpha - 1} \log \frac{\sum_{u \in U} P_{U_\alpha}(u) P_{Y|U}^\alpha(y|u)}
    {P_{Y_\alpha}^\alpha(y)}.$$ -/
theorem pmfRenyiDiv_posteriorPMF_scaledPMF_eq [Fintype U] [Fintype Y] {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α ≠ 1) (P_U : PMF U) (W : DiscreteChannel U Y) {y : Y}
    (hy : y ∈ suppFinset (channelOutputPMF (scaledPMF α P_U) W)) :
    pmfRenyiDiv (ENNReal.ofReal α)
      (posteriorPMF (scaledPMF α P_U) W y) (scaledPMF α P_U) =
      (α - 1)⁻¹ * Real.log
        ((∑ u : U, (scaledPMF α P_U u).toReal * (W u y).toReal ^ α) /
          (channelOutputPMF (scaledPMF α P_U) W y).toReal ^ α) := by
  have hy_pos : 0 < (channelOutputPMF (scaledPMF α P_U) W y).toReal :=
    toReal_pos_of_mem_suppFinset hy
  rw [pmfRenyiDiv_ofReal_eq_log_sum_rpow hα₀ hα₁
    (posteriorPMF (scaledPMF α P_U) W y) (scaledPMF α P_U)
    (posteriorPMF_support_subset (scaledPMF α P_U) W y),
    sum_posterior_rpow_eq hα₀ (scaledPMF α P_U) W hy,
    Real.rpow_neg hy_pos.le,
    inv_mul_eq_div ((channelOutputPMF (scaledPMF α P_U) W y).toReal ^ α)]

/-- **Pointwise maximal leakage formula at $\alpha = \infty$ (Section IV-A, line 392)**: for any
prior $\mathbf{P}_U \in \triangle_U$, channel $\mathbf{P}_{Y|U} : U \to \triangle_Y$, and output
$y \in \mathrm{supp}(P_Y)$,
$$D_\infty(\mathbf{P}_{U|Y=y} \Vert \mathbf{P}_U) =
  \log \frac{\max_{u \in \mathrm{supp}(P_{U|Y=y})} P_{Y|U}(y|u)}{P_Y(y)}.$$ -/
theorem pmfRenyiDiv_top_posteriorPMF_eq [Fintype U] [Fintype Y] (P_U : PMF U)
    (W : DiscreteChannel U Y) {y : Y} (hy : y ∈ suppFinset (channelOutputPMF P_U W)) :
    pmfRenyiDiv ∞ (posteriorPMF P_U W y) P_U =
      Real.log ((suppFinset (posteriorPMF P_U W y)).sup'
        (suppFinset_nonempty (posteriorPMF P_U W y))
        fun u ↦ (W u y).toReal / (channelOutputPMF P_U W y).toReal) := by
  have hy_ne : channelOutputPMF P_U W y ≠ 0 := mem_suppFinset_iff.1 hy
  rw [pmfRenyiDiv_top]
  congr 1
  refine Finset.sup'_congr (suppFinset_nonempty _) rfl fun u hu ↦ ?_
  have hu_pos : 0 < (P_U u).toReal :=
    toReal_pos_of_support_subset (posteriorPMF_support_subset P_U W y) hu
  rw [posteriorPMF_toReal_of_ne_zero hy_ne u, div_right_comm, mul_div_cancel_right₀ _ hu_pos.ne']

/-- Exact range equality for $Y$-elementary scaled Rényi divergence as
$\mathbf{P}_U$ ranges over the unconstrained input simplex $\triangle_U$ for a fixed channel
$\mathbf{P}_{Y|U}$ and any $\alpha > 0$. -/
theorem range_scaled_pmfRenyiDiv_eq [Fintype U] {α : ℝ} (hα : 0 < α) (β : ℝ≥0∞)
    (W : DiscreteChannel U Y) (y : Y) :
    (Set.range fun P_U : PMF U ↦
      pmfRenyiDiv β (posteriorPMF (scaledPMF α P_U) W y) (scaledPMF α P_U)) =
      Set.range fun P_U : PMF U ↦ pmfRenyiDiv β (posteriorPMF P_U W y) P_U := by
  change Set.range ((fun P_U : PMF U ↦ pmfRenyiDiv β (posteriorPMF P_U W y) P_U) ∘ scaledPMF α) =
    Set.range fun P_U : PMF U ↦ pmfRenyiDiv β (posteriorPMF P_U W y) P_U
  exact (scaledPMF_surjective hα).range_comp _

/-- **Equation (11) (`\label{eq:DUAlpha2DU}`, fixed-channel form)**: for a fixed channel
$\mathbf{P}_{Y|U}$, maximizing $D_\beta(\mathbf{P}_{U_\alpha | Y=y} \Vert \mathbf{P}_{U_\alpha})$
over $\mathbf{P}_U \in \triangle_U$ equals maximizing $D_\beta(\mathbf{P}_{U | Y=y} \Vert
\mathbf{P}_U)$ over $\mathbf{P}_U \in \triangle_U$. -/
theorem iSup_scaled_pmfRenyiDiv_eq [Fintype U] {α : ℝ} (hα : 0 < α) (β : ℝ≥0∞)
    (W : DiscreteChannel U Y) (y : Y) :
    (⨆ P_U : PMF U, pmfRenyiDiv β (posteriorPMF (scaledPMF α P_U) W y) (scaledPMF α P_U)) =
      ⨆ P_U : PMF U, pmfRenyiDiv β (posteriorPMF P_U W y) P_U := by
  simp only [iSup, range_scaled_pmfRenyiDiv_eq hα β W y]

/-- **Equation (11) (`\label{eq:DUAlpha2DU}`, fixed-channel `EReal` form)**: for a fixed channel
$\mathbf{P}_{Y|U}$ and any $\alpha > 0$, the extended-real supremum of
$D_\beta(\mathbf{P}_{U_\alpha | Y=y} \Vert \mathbf{P}_{U_\alpha})$ over $\mathbf{P}_U \in
\triangle_U$ equals the extended-real supremum of
$D_\beta(\mathbf{P}_{U | Y=y} \Vert \mathbf{P}_U)$ over $\mathbf{P}_U \in \triangle_U$. -/
theorem iSup_scaled_pmfRenyiDiv_ereal_eq [Fintype U] {α : ℝ} (hα : 0 < α) (β : ℝ≥0∞)
    (W : DiscreteChannel U Y) (y : Y) :
    (⨆ P_U : PMF U, (pmfRenyiDiv β (posteriorPMF (scaledPMF α P_U) W y)
        (scaledPMF α P_U) : EReal)) =
      ⨆ P_U : PMF U, (pmfRenyiDiv β (posteriorPMF P_U W y) P_U : EReal) := by
  simp only [iSup]
  congr 1
  exact (scaledPMF_surjective hα).range_comp
    (fun P_U : PMF U ↦ (pmfRenyiDiv β (posteriorPMF P_U W y) P_U : EReal))

/-- Exact range equality for scaled Sibson mutual information as
$\mathbf{P}_U$ ranges over the unconstrained input simplex $\triangle_U$ for a fixed channel
$\mathbf{P}_{Y|U}$ and any $\alpha > 0$. -/
theorem range_scaled_channelSibsonMutualInfo_eq [Fintype U] {α : ℝ} (hα : 0 < α)
    (β : ℝ≥0∞) (W : DiscreteChannel U Y) :
    (Set.range fun P_U : PMF U ↦ channelSibsonMutualInfo β (scaledPMF α P_U) W) =
      Set.range fun P_U : PMF U ↦ channelSibsonMutualInfo β P_U W := by
  change Set.range ((fun P_U : PMF U ↦ channelSibsonMutualInfo β P_U W) ∘ scaledPMF α) =
    Set.range fun P_U : PMF U ↦ channelSibsonMutualInfo β P_U W
  exact (scaledPMF_surjective hα).range_comp _

/-- **Equation (12) (`\label{eq:Arimoto2Sibson}`, fixed-channel form, Verdú 2015 Th. 5 /
Csiszár 1995)**: for a fixed channel $\mathbf{P}_{Y|U}$ and any $\alpha > 0$,
$$\sup_{\mathbf{P}_U \in \triangle_U} I_\beta^{\mathrm{S}}(\mathbf{P}_{U_\alpha}, \mathbf{P}_{Y|U})
  = \sup_{\mathbf{P}_U \in \triangle_U} I_\beta^{\mathrm{S}}(\mathbf{P}_U, \mathbf{P}_{Y|U}).$$ -/
theorem iSup_scaled_channelSibsonMutualInfo_eq [Fintype U] {α : ℝ} (hα : 0 < α)
    (β : ℝ≥0∞) (W : DiscreteChannel U Y) :
    (⨆ P_U : PMF U, channelSibsonMutualInfo β (scaledPMF α P_U) W) =
      ⨆ P_U : PMF U, channelSibsonMutualInfo β P_U W := by
  simp only [iSup, range_scaled_channelSibsonMutualInfo_eq hα β W]

/-- **Equation (12) equals Rényi capacity (Verdú 2015, Theorem 5)**:
for every positive extended order $\alpha \in (0, \infty]$ and fixed channel $W : U \to
\triangle_Y$,
$$\sup_{\mathbf{P}_U \in \triangle_U} \mathcal{L}_\alpha(U \to Y) = C_\alpha(W).$$ -/
theorem iSup_arimotoAlphaLeakage_eq_renyiCapacity [Fintype U] [Fintype Y] {α : ℝ≥0∞}
    (hα₀ : α ≠ 0) (W : DiscreteChannel U Y) :
    (⨆ P_U : PMF U, arimotoAlphaLeakage α P_U W) = renyiCapacity α W := by
  by_cases htop : α = ∞
  · subst htop
    rcases isEmpty_or_nonempty U with _ | _
    · have : IsEmpty (PMF U) := ⟨fun p ↦ IsEmpty.false p.support_nonempty.choose⟩
      rw [renyiCapacity_eq_zero_of_isEmpty, iSup, Set.range_eq_empty, Real.sSup_empty]
    · have hle : ∀ P_U : PMF U, arimotoAlphaLeakage ∞ P_U W ≤ renyiCapacity ∞ W := fun P_U ↦
        (arimotoAlphaLeakage_top_le_channelSibsonMutualInfo P_U W).trans
          (channelSibsonMutualInfo_le_renyiCapacity ∞ P_U W)
      have hbdd : BddAbove (Set.range fun P_U : PMF U ↦ arimotoAlphaLeakage ∞ P_U W) :=
        ⟨renyiCapacity ∞ W, by rintro _ ⟨P_U, rfl⟩; exact hle P_U⟩
      refine le_antisymm (ciSup_le hle) ?_
      calc renyiCapacity ∞ W
          = arimotoAlphaLeakage ∞ (PMF.uniformFintype U) W :=
              (arimotoAlphaLeakage_top_uniform_eq
                (fun _ _ ↦ by simp [PMF.uniformFintype_apply]) W).symm
        _ ≤ ⨆ P_U : PMF U, arimotoAlphaLeakage ∞ P_U W :=
              le_ciSup hbdd (PMF.uniformFintype U)
  · have hr₀ : 0 < α.toReal := ENNReal.toReal_pos hα₀ htop
    have hfn : (fun P_U : PMF U ↦ arimotoAlphaLeakage α P_U W) =
        fun P_U : PMF U ↦ channelSibsonMutualInfo α (scaledPMF α.toReal P_U) W := by
      ext P_U
      simp [arimotoAlphaLeakage_def, htop]
    rw [renyiCapacity_def, hfn, iSup_scaled_channelSibsonMutualInfo_eq hr₀ α W, iSup]

private lemma pmf_map_equiv_apply {α β : Type*} (e : α ≃ β) (p : PMF α) (b : β) :
    (p.map e) b = p (e.symm b) := by
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · simp
  · intro a ha
    have hne : b ≠ e a := fun h ↦ ha (by subst h; simp)
    simp [hne]

/-- Scaling a pushforward distribution along an equivalence `e : V ≃ U` commutes with `PMF.map e`.
-/
theorem scaledPMF_map_equiv {V : Type*} [Fintype V] [Fintype U] (α : ℝ) (e : V ≃ U) (P_U : PMF U) :
    (scaledPMF α (P_U.map e.symm)).map e = scaledPMF α P_U := by
  have hmap : ∀ v : V, (P_U.map e.symm) v = P_U (e v) := fun v ↦ by
    rw [pmf_map_equiv_apply, Equiv.symm_symm]
  have hsum : (∑ v : V, if (P_U.map e.symm) v ≠ 0 then ((P_U.map e.symm) v).toReal ^ α else 0) =
      ∑ u : U, if P_U u ≠ 0 then (P_U u).toReal ^ α else 0 := by
    simp_rw [hmap]
    exact Equiv.sum_comp e (fun u ↦ if P_U u ≠ 0 then (P_U u).toReal ^ α else 0)
  ext u
  rw [← ENNReal.toReal_eq_toReal_iff'
    (((scaledPMF α (P_U.map e.symm)).map e).apply_ne_top u) ((scaledPMF α P_U).apply_ne_top u),
    pmf_map_equiv_apply, scaledPMF, mkNormalizedPMF_toReal, scaledPMF, mkNormalizedPMF_toReal,
    hsum, hmap, Equiv.apply_symm_apply]

private lemma scaledPMF_map_symm_eq {V : Type*} [Fintype V] [Fintype U] (α : ℝ) (e : V ≃ U)
    (P_U : PMF U) :
    scaledPMF α (P_U.map e.symm) = (scaledPMF α P_U).map e.symm := by
  ext v
  rw [pmf_map_equiv_apply, ← scaledPMF_map_equiv α e P_U, pmf_map_equiv_apply, Equiv.symm_symm,
    Equiv.symm_apply_apply]

/-- Invariance of Arimoto $\alpha$-leakage under reindexing the input alphabet by an equivalence
`e : V ≃ U`. -/
theorem arimotoAlphaLeakage_equiv_eq {V : Type*} [Fintype V] [Fintype U] [Fintype Y]
    (β : ℝ≥0∞) (e : V ≃ U) (P_U : PMF U) (W : DiscreteChannel U Y) :
    arimotoAlphaLeakage β (P_U.map e.symm) (markovChannel (fun v ↦ PMF.pure (e v)) W) =
      arimotoAlphaLeakage β P_U W := by
  by_cases htop : β = ∞
  · subst htop
    rw [arimotoAlphaLeakage_top, arimotoAlphaLeakage_top]
    have hmap : ∀ v : V, (P_U.map e.symm) v = P_U (e v) := fun v ↦ by
      rw [pmf_map_equiv_apply, Equiv.symm_symm]
    have hmem : ∀ v : V, v ∈ suppFinset (P_U.map e.symm) ↔ e v ∈ suppFinset P_U := fun v ↦ by
      simp [mem_suppFinset_iff, hmap]
    have hsup_eq : ∀ g : U → ℝ,
        (suppFinset (P_U.map e.symm)).sup' (suppFinset_nonempty (P_U.map e.symm))
          (fun v ↦ g (e v)) =
          (suppFinset P_U).sup' (suppFinset_nonempty P_U) g := fun g ↦ by
      refine le_antisymm (Finset.sup'_le _ _ fun v hv ↦ Finset.le_sup' g ((hmem v).1 hv))
        (Finset.sup'_le _ _ fun u hu ↦ ?_)
      have hv : e.symm u ∈ suppFinset (P_U.map e.symm) :=
        (hmem (e.symm u)).2 (by simpa using hu)
      have hle := Finset.le_sup' (fun v ↦ g (e v)) hv
      rwa [Equiv.apply_symm_apply] at hle
    have hden : (suppFinset (P_U.map e.symm)).sup' (suppFinset_nonempty (P_U.map e.symm))
        (fun v ↦ ((P_U.map e.symm) v).toReal) =
        (suppFinset P_U).sup' (suppFinset_nonempty P_U) (fun u ↦ (P_U u).toReal) := by
      simp_rw [hmap]
      exact hsup_eq (fun u ↦ (P_U u).toReal)
    have hnum : ∀ y : Y,
        (suppFinset (P_U.map e.symm)).sup' (suppFinset_nonempty (P_U.map e.symm))
          (fun v ↦ ((P_U.map e.symm) v).toReal *
            (markovChannel (fun v' ↦ PMF.pure (e v')) W v y).toReal) =
          (suppFinset P_U).sup' (suppFinset_nonempty P_U)
            (fun u ↦ (P_U u).toReal * (W u y).toReal) := fun y ↦ by
      simp_rw [hmap, markovChannel_equiv_pure]
      exact hsup_eq (fun u ↦ (P_U u).toReal * (W u y).toReal)
    simp_rw [hden, hnum]
  · rw [arimotoAlphaLeakage_def, arimotoAlphaLeakage_def, ite_eq_right htop, ite_eq_right htop,
      scaledPMF_map_symm_eq, channelSibsonMutualInfo_equiv_eq]

/-- Every finite Markov chain $U - X - Y$ over an arbitrary `[Fintype U]` is equivalent to a
canonical `FiniteMarkovSource X` on `Fin (Fintype.card U)`, preserving `P_U.bind K`,
$Y$-elementary Rényi divergences (both unscaled and scaled), Sibson mutual information, and Arimoto
$\alpha$-leakage. -/
theorem exists_finiteMarkovSource_of_fintype {X : Type*} [Fintype Y]
    [Fintype U] (P_U : PMF U) (K : DiscreteChannel U X) :
    ∃ s : FiniteMarkovSource X,
      s.2.1.bind s.2.2 = P_U.bind K ∧
      (∀ (β : ℝ≥0∞) (W : DiscreteChannel X Y) (y : Y),
        pmfRenyiDiv β (posteriorPMF s.2.1 (markovChannel s.2.2 W) y) s.2.1 =
          pmfRenyiDiv β (posteriorPMF P_U (markovChannel K W) y) P_U) ∧
      (∀ (α : ℝ) (β : ℝ≥0∞) (W : DiscreteChannel X Y) (y : Y),
        pmfRenyiDiv β (posteriorPMF (scaledPMF α s.2.1) (markovChannel s.2.2 W) y)
          (scaledPMF α s.2.1) =
          pmfRenyiDiv β (posteriorPMF (scaledPMF α P_U) (markovChannel K W) y)
            (scaledPMF α P_U)) ∧
      (∀ (β : ℝ≥0∞) (W : DiscreteChannel X Y),
        channelSibsonMutualInfo β s.2.1 (markovChannel s.2.2 W) =
          channelSibsonMutualInfo β P_U (markovChannel K W)) ∧
      (∀ (β : ℝ≥0∞) (W : DiscreteChannel X Y),
        arimotoAlphaLeakage β s.2.1 (markovChannel s.2.2 W) =
          arimotoAlphaLeakage β P_U (markovChannel K W)) := by
  let e : Fin (Fintype.card U) ≃ U := (Fintype.equivFin U).symm
  refine ⟨⟨Fintype.card U, P_U.map e.symm, fun i ↦ K (e i)⟩, ?_, ?_, ?_, ?_, ?_⟩
  · ext x; simp [PMF.bind_map]
  · intro β W y
    have hmc : markovChannel (fun i ↦ K (e i)) W =
        markovChannel (fun i ↦ PMF.pure (e i)) (markovChannel K W) := by
      ext i y'; simp [markovChannel_def]
    rw [hmc]
    exact pmfRenyiDiv_equiv_eq β e P_U (markovChannel K W) y
  · intro α β W y
    have hmc : markovChannel (fun i ↦ K (e i)) W =
        markovChannel (fun i ↦ PMF.pure (e i)) (markovChannel K W) := by
      ext i y'; simp [markovChannel_def]
    dsimp only
    rw [hmc, scaledPMF_map_symm_eq]
    exact pmfRenyiDiv_equiv_eq β e (scaledPMF α P_U) (markovChannel K W) y
  · intro β W
    have hmc : markovChannel (fun i ↦ K (e i)) W =
        markovChannel (fun i ↦ PMF.pure (e i)) (markovChannel K W) := by
      ext i y'; simp [markovChannel_def]
    rw [hmc]
    exact channelSibsonMutualInfo_equiv_eq β e P_U (markovChannel K W)
  · intro β W
    have hmc : markovChannel (fun i ↦ K (e i)) W =
        markovChannel (fun i ↦ PMF.pure (e i)) (markovChannel K W) := by
      ext i y'; simp [markovChannel_def]
    rw [hmc]
    exact arimotoAlphaLeakage_equiv_eq β e P_U (markovChannel K W)

private lemma tendsto_finset_rpow_sum_inv_atTop (S : Finset U) (hS : S.Nonempty)
    (a : U → ℝ) (ha : ∀ u ∈ S, 0 ≤ a u) :
    Tendsto (fun α : ℝ ↦ (∑ u ∈ S, a u ^ α) ^ α⁻¹) atTop (𝓝 (S.sup' hS a)) := by
  set M : ℝ := S.sup' hS a
  obtain ⟨uₘ, huₘ, hM_eq⟩ := Finset.exists_mem_eq_sup' hS a
  have hM_val : M = a uₘ := hM_eq
  have hM_nn : 0 ≤ M := hM_val.symm ▸ ha uₘ huₘ
  have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.2 (Finset.card_pos.2 hS)
  have hlower : ∀ᶠ α : ℝ in atTop, M ≤ (∑ u ∈ S, a u ^ α) ^ α⁻¹ := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with α hα
    have hα_pos : 0 < α := zero_lt_one.trans_le hα
    have hle : M ^ α ≤ ∑ u ∈ S, a u ^ α := by
      rw [hM_val]
      exact Finset.single_le_sum (fun u hu ↦ Real.rpow_nonneg (ha u hu) α) huₘ
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hM_nn α) hle (inv_pos.2 hα_pos).le
    rwa [← Real.rpow_mul hM_nn, mul_inv_cancel₀ hα_pos.ne', Real.rpow_one] at hrpow
  have hupper : ∀ᶠ α : ℝ in atTop, (∑ u ∈ S, a u ^ α) ^ α⁻¹ ≤ (S.card : ℝ) ^ α⁻¹ * M := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with α hα
    have hα_pos : 0 < α := zero_lt_one.trans_le hα
    have hle : ∑ u ∈ S, a u ^ α ≤ (S.card : ℝ) * M ^ α := by
      calc ∑ u ∈ S, a u ^ α
          ≤ ∑ _u ∈ S, M ^ α := Finset.sum_le_sum fun u hu ↦
              Real.rpow_le_rpow (ha u hu) (Finset.le_sup' a hu) hα_pos.le
        _ = (S.card : ℝ) * M ^ α := by rw [Finset.sum_const, nsmul_eq_mul]
    have hrpow := Real.rpow_le_rpow
      (Finset.sum_nonneg fun u hu ↦ Real.rpow_nonneg (ha u hu) α) hle (inv_pos.2 hα_pos).le
    rwa [Real.mul_rpow hcard_pos.le (Real.rpow_nonneg hM_nn α),
      ← Real.rpow_mul hM_nn, mul_inv_cancel₀ hα_pos.ne', Real.rpow_one] at hrpow
  have hlim_upper : Tendsto (fun α : ℝ ↦ (S.card : ℝ) ^ α⁻¹ * M) atTop (𝓝 M) := by
    have hpow : Tendsto (fun α : ℝ ↦ (S.card : ℝ) ^ α⁻¹) atTop (𝓝 ((S.card : ℝ) ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow hcard_pos.ne').tendsto.comp tendsto_inv_atTop_zero
    rw [Real.rpow_zero] at hpow
    simpa using hpow.mul_const M
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_upper hlower hupper

private lemma tendsto_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfn : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert hi
    rw [hfn, Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- **Order-$\infty$ limit of Arimoto $\alpha$-leakage (Section IV-A, line 378)**:
$$\lim_{\alpha \to \infty} \mathcal{L}_\alpha(U \to Y) = \mathcal{L}_\infty(U \to Y).$$ -/
theorem tendsto_arimotoAlphaLeakage_atTop [Fintype U] [Fintype Y] (P_U : PMF U)
    (W : DiscreteChannel U Y) :
    Tendsto (fun α : ℝ ↦ arimotoAlphaLeakage (ENNReal.ofReal α) P_U W) atTop
      (𝓝 (arimotoAlphaLeakage ∞ P_U W)) := by
  let S := suppFinset P_U
  have hS := suppFinset_nonempty P_U
  let num : ℝ → ℝ := fun α ↦
    ∑ y : Y, (∑ u ∈ S, ((P_U u).toReal * (W u y).toReal) ^ α) ^ α⁻¹
  let den : ℝ → ℝ := fun α ↦ (∑ u ∈ S, (P_U u).toReal ^ α) ^ α⁻¹
  have hev : ∀ᶠ α : ℝ in atTop,
      arimotoAlphaLeakage (ENNReal.ofReal α) P_U W =
        (α / (α - 1)) * Real.log (num α / den α) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
    have hα₀ : 0 < α := zero_lt_one.trans hα
    rw [arimotoAlphaLeakage_ofReal hα₀, channelSibsonMutualInfo_ofReal_eq hα₀ hα.ne',
      sibsonPartitionSum_def]
    congr 2
    set Z : ℝ := ∑ u : U, (P_U u).toReal ^ α
    have hZ_eq : Z = ∑ u ∈ S, (P_U u).toReal ^ α := by
      dsimp only [Z]
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      intro u _ hu
      rw [toReal_eq_zero_of_notMem_suppFinset hu, Real.zero_rpow hα₀.ne']
    obtain ⟨u₀, hu₀⟩ := hS
    have hZ_pos : 0 < Z :=
      (Real.rpow_pos_of_pos (toReal_pos_of_mem_suppFinset hu₀) α).trans_le
        (Finset.single_le_sum (fun u _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg α)
          (Finset.mem_univ u₀))
    have hden_eq : den α = Z ^ α⁻¹ := by
      dsimp only [den]
      rw [← hZ_eq]
    rw [hden_eq, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hinner_eq : (∑ u : U, (scaledPMF α P_U u).toReal * (W u y).toReal ^ α) =
        (∑ u ∈ S, ((P_U u).toReal * (W u y).toReal) ^ α) / Z := by
      have hterm : ∀ u : U, (scaledPMF α P_U u).toReal * (W u y).toReal ^ α =
          ((P_U u).toReal * (W u y).toReal) ^ α / Z := fun u ↦ by
        rw [scaledPMF_toReal hα₀, div_mul_eq_mul_div,
          Real.mul_rpow ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
      simp_rw [hterm, ← Finset.sum_div]
      congr 1
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      intro u _ hu
      rw [toReal_eq_zero_of_notMem_suppFinset hu, zero_mul, Real.zero_rpow hα₀.ne']
    rw [hinner_eq, Real.div_rpow
      (Finset.sum_nonneg fun u _ ↦ Real.rpow_nonneg
        (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) α) hZ_pos.le]
  let M_y : Y → ℝ := fun y ↦ S.sup' hS fun u ↦ (P_U u).toReal * (W u y).toReal
  let M_U : ℝ := S.sup' hS fun u ↦ (P_U u).toReal
  have hden_lim : Tendsto den atTop (𝓝 M_U) :=
    tendsto_finset_rpow_sum_inv_atTop S hS (fun u ↦ (P_U u).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg)
  have hnum_lim : Tendsto num atTop (𝓝 (∑ y : Y, M_y y)) :=
    tendsto_finset_sum' Finset.univ fun y _ ↦
      tendsto_finset_rpow_sum_inv_atTop S hS (fun u ↦ (P_U u).toReal * (W u y).toReal)
        (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  obtain ⟨u₁, hu₁, hMU_eq⟩ := Finset.exists_mem_eq_sup' hS fun u ↦ (P_U u).toReal
  have hMU_val : M_U = (P_U u₁).toReal := hMU_eq
  have hMU_pos : 0 < M_U := hMU_val.symm ▸ toReal_pos_of_mem_suppFinset hu₁
  have hsum_ge : M_U ≤ ∑ y : Y, M_y y := by
    calc M_U = (P_U u₁).toReal * ∑ y : Y, (W u₁ y).toReal := by
          rw [hMU_val, (W u₁).sum_toReal_eq_one, mul_one]
      _ = ∑ y : Y, (P_U u₁).toReal * (W u₁ y).toReal := Finset.mul_sum _ _ _
      _ ≤ ∑ y : Y, M_y y := Finset.sum_le_sum fun y _ ↦
          Finset.le_sup' (fun u ↦ (P_U u).toReal * (W u y).toReal) hu₁
  have hquot_pos : 0 < (∑ y : Y, M_y y) / M_U :=
    div_pos (hMU_pos.trans_le hsum_ge) hMU_pos
  have hlog_lim : Tendsto (fun α ↦ Real.log (num α / den α)) atTop
      (𝓝 (arimotoAlphaLeakage ∞ P_U W)) := by
    rw [arimotoAlphaLeakage_top]
    exact (Real.continuousAt_log hquot_pos.ne').tendsto.comp (hnum_lim.div hden_lim hMU_pos.ne')
  have hcoeff_lim : Tendsto (fun α : ℝ ↦ α / (α - 1)) atTop (𝓝 1) := by
    have hsub : Tendsto (fun α : ℝ ↦ α - 1) atTop atTop :=
      tendsto_id.atTop_add tendsto_const_nhds
    have hinv : Tendsto (fun α : ℝ ↦ 1 + (α - 1)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp hsub)
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
    have hα1 : α - 1 ≠ 0 := (sub_pos.2 hα).ne'
    field_simp [hα1]
    ring
  exact Tendsto.congr' (hev.mono fun _ h ↦ h.symm)
    (by simpa using hcoeff_lim.mul hlog_lim)

end ScaledAndArimoto

end Papers.arxiv_2405_00423
