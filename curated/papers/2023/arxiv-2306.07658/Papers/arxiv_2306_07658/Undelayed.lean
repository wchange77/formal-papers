module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Continelli, Cristina Pignotti,
   "Convergence to consensus results for Hegselmann-Krause type models with attractive-lacking
   interaction", arXiv:2306.07658v1, https://arxiv.org/abs/2306.07658, DOI:
   https://doi.org/10.3934/mcrf.2024029. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_07658.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Exponential Convergence to Consensus for the Undelayed Hegselmann-Krause Model

Formalization of Section 2 of *Convergence to consensus results for Hegselmann-Krause type models
with attractive-lacking interaction* (`arXiv:2306.07658v1`), establishing envelope preservation,
uniform solution bounds, exponential contraction of opinion diameters over weight-activity
intervals, uniform-in-`N` exponential consensus decay, and a concrete non-degenerate two-dimensional
three-agent witness via global Cauchy-Lipschitz-Picard theory.

## Main declarations

* Initial maximum norm: `Papers.«arxiv-2306.07658».initMax`,
  `Papers.«arxiv-2306.07658».initMax_def`,
  `Papers.«arxiv-2306.07658».initMax_nonneg`, `Papers.«arxiv-2306.07658».norm_le_initMax`,
  `Papers.«arxiv-2306.07658».initMax_le`, `Papers.«arxiv-2306.07658».exists_norm_eq_initMax`.
* Scalar projection envelope (`Lemma \ref{L1nd}`, `\eqref{scalprnd}`):
  `Papers.«arxiv-2306.07658».le_max_inner_of_isUndelayedSol`,
  `Papers.«arxiv-2306.07658».min_inner_le_of_isUndelayedSol`,
  `Papers.«arxiv-2306.07658».min_inner_le_inner_and_le_max_inner_of_isUndelayedSol`.
* Diameter propagation and uniform trajectory bound (`\eqref{distgennd}`, `\eqref{dxnd}`,
  `\eqref{decgennd}`, `Lemma \ref{L3nd}`, `\eqref{4gennd}`):
  `Papers.«arxiv-2306.07658».norm_sub_le_agentDiameter_of_isUndelayedSol`,
  `Papers.«arxiv-2306.07658».norm_sub_le_agentDiameter_zero_of_isUndelayedSol`,
  `Papers.«arxiv-2306.07658».agentDiameter_tseq_succ_le`,
  `Papers.«arxiv-2306.07658».norm_le_initMax_of_isUndelayedSol`,
  `Papers.«arxiv-2306.07658».inner_sub_le_of_isUndelayedSol`.
* Step contraction (`Lemma \ref{L5gennd}`, `\eqref{n-2gennd}`):
  `Papers.«arxiv-2306.07658».undelayedContractConst`,
  `Papers.«arxiv-2306.07658».undelayedContractConst_def`,
  `Papers.«arxiv-2306.07658».undelayedContractConst_mem_Ioo`,
  `Papers.«arxiv-2306.07658».undelayedContractConst_mono`,
  `Papers.«arxiv-2306.07658».alphaBar_le_of_isWFWeight`,
  `Papers.«arxiv-2306.07658».agentDiameter_tseq_succ_le_mul_of_isUndelayedSol`.
* Exponential consensus (`Theorem \ref{consnd}`, `\eqref{estgennd}`, Definition `\ref{consensus}`):
  `Papers.«arxiv-2306.07658».undelayedExpDecayRate`,
  `Papers.«arxiv-2306.07658».undelayedExpDecayRate_def`,
  `Papers.«arxiv-2306.07658».undelayedExpDecayRate_pos`,
  `Papers.«arxiv-2306.07658».undelayedExpDecayRate_antitone`,
  `Papers.«arxiv-2306.07658».agentDiameter_le_exp_decay_of_isUndelayedSol`,
  `Papers.«arxiv-2306.07658».undelayed_exp_decay`,
  `Papers.«arxiv-2306.07658».undelayed_exp_decay_uniform`,
  `Papers.«arxiv-2306.07658».convergesToConsensus_of_isUndelayedSol`.
* Non-degenerate witness: `Papers.«arxiv-2306.07658».exists_nondegenerate_isUndelayedSol`.

## Source correspondence

* Section 2 (`\eqref{onoffnd}`–`\eqref{incondnd}`, `\eqref{maxincond}`,
  Definition `\ref{consensus}`, Theorem `\ref{consnd}`, Lemma `\ref{L1nd}`, `\eqref{distgennd}`,
  `\eqref{dxnd}`, `\eqref{decgennd}`, Lemma `\ref{L3nd}`, `\eqref{4gennd}`, Lemma `\ref{L5gennd}`)
  in `main.tex` (`arXiv:2306.07658v1`).

## Implementation notes

* In Theorem `\ref{consnd}`, the decay constant `\gamma` depends on `\psi_0` (and hence on the
  initial radius bound `M^0`), so both the fixed-`N` bound (`undelayed_exp_decay`) and the
  uniform-in-`N` bound over any fixed initial radius `M ≥ 0` (`undelayed_exp_decay_uniform`) are
  provided.
* Minor notational slips inside the Section 2 proofs (`M_T` for `M_S`, `S^\epsilon > T` for
  `S^\epsilon > S` in Lemma `\ref{L1nd}`, `\psi(x_i(t), x_l(t))` in Lemma `\ref{L5gennd}`,
  `\tilde{\alpha}` for `\bar{\alpha}`, and `\tilde{C}` for `C`) are resolved directly inside the
  formal proofs.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2306_07658

section InitialBound

/-- Initial maximum norm `M^0 = max_i ‖x_i(0)‖` of an opinion configuration (`\eqref{maxincond}`).
-/
noncomputable def initMax {d N : ℕ} (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup ((fun i ↦ ‖x₀ i‖) '' univ)

/-- Definitional unfolding of `Papers.«arxiv-2306.07658».initMax`. -/
lemma initMax_def {d N : ℕ} (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) :
    initMax x₀ = sSup ((fun i ↦ ‖x₀ i‖) '' univ) := rfl

/-- Nonnegativity of `Papers.«arxiv-2306.07658».initMax`. -/
theorem initMax_nonneg {d N : ℕ} (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) : 0 ≤ initMax x₀ :=
  Real.sSup_nonneg <| forall_mem_image.2 fun _ _ ↦ norm_nonneg _

/-- Pointwise norm bound `‖x₀ i‖ ≤ initMax x₀`. -/
theorem norm_le_initMax {d N : ℕ} (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    ‖x₀ i‖ ≤ initMax x₀ :=
  le_csSup (finite_univ.image _).bddAbove ⟨i, mem_univ _, rfl⟩

/-- Upper bound `initMax x₀ ≤ M` from pointwise norm bounds when `0 ≤ M`. -/
theorem initMax_le {d N : ℕ} {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i, ‖x₀ i‖ ≤ M) : initMax x₀ ≤ M :=
  Real.sSup_le (forall_mem_image.2 fun i _ ↦ h i) hM

/-- For `1 ≤ N`, `initMax x₀` is attained by some agent `i : Fin N`. -/
theorem exists_norm_eq_initMax {d N : ℕ} (hN : 1 ≤ N) (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) :
    ∃ i : Fin N, ‖x₀ i‖ = initMax x₀ := by
  have hne : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin N))
    (fun j ↦ ‖x₀ j‖) Finset.univ_nonempty
  refine ⟨i, le_antisymm (norm_le_initMax x₀ i) ?_⟩
  exact Real.sSup_le (forall_mem_image.2 fun j _ ↦ hi j (Finset.mem_univ j)) (norm_nonneg _)

end InitialBound

section PrivateHelpers

private lemma sup_neg_eq_neg_inf {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) :
    s.sup' hs (fun j ↦ -f j) = -s.inf' hs f := by
  refine le_antisymm ?_ ?_
  · exact Finset.sup'_le hs _ fun j hj ↦ neg_le_neg (Finset.inf'_le f hj)
  · exact neg_le.mp (Finset.le_inf' hs _ fun j hj ↦ neg_le.mp (Finset.le_sup' (fun k ↦ -f k) hj))

private lemma sup_sub_inf_le_agentDiameter {d N : ℕ} (hN : 2 ≤ N)
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (S : ℝ) (v : EuclideanSpace ℝ (Fin d))
    (hv : ‖v‖ = 1) :
    Finset.univ.sup' ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hN⟩, Finset.mem_univ _⟩
        (fun j ↦ ⟪x j S, v⟫) -
      Finset.univ.inf' ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hN⟩, Finset.mem_univ _⟩
        (fun j ↦ ⟪x j S, v⟫) ≤ agentDiameter x S := by
  let hne : (Finset.univ : Finset (Fin N)).Nonempty :=
    ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hN⟩, Finset.mem_univ _⟩
  obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_sup' hne (fun j ↦ ⟪x j S, v⟫)
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_inf' hne (fun j ↦ ⟪x j S, v⟫)
  rw [hl, hk, ← inner_sub_left]
  calc ⟪x l S - x k S, v⟫
    _ ≤ ‖x l S - x k S‖ * ‖v‖ := real_inner_le_norm _ _
    _ = ‖x l S - x k S‖ := by rw [hv, mul_one]
    _ ≤ agentDiameter x S := norm_sub_le_agentDiameter x S l k

private lemma hasDerivAt_inner_of_isUndelayedSol {d N : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {α : ℝ → ℝ} {x₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : IsUndelayedSol ψ α x₀ x) (i : Fin N) (v : EuclideanSpace ℝ (Fin d))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ ⟪x i s, v⟫)
      (((N : ℝ) - 1)⁻¹ * ∑ j : Fin N, α t * ψ (x i t) (x j t) * ⟪x j t - x i t, v⟫) t := by
  have hd := (hx.hasDerivAt i ht).inner ℝ (hasDerivAt_const t v)
  refine hd.congr_deriv ?_
  rw [inner_zero_right, zero_add, real_inner_smul_left, sum_inner]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left, mul_assoc]

private lemma sum_univ_eq_sum_erase_inner {d N : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (α : ℝ → ℝ) (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (i : Fin N) (t : ℝ) :
    (∑ j : Fin N, α t * ψ (x i t) (x j t) * ⟪x j t - x i t, v⟫) =
      ∑ j ∈ Finset.univ.erase i, α t * ψ (x i t) (x j t) * ⟪x j t - x i t, v⟫ := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [sub_self, inner_zero_left, mul_zero, zero_add]

private lemma card_erase_fin_cast {N : ℕ} (hN : 1 ≤ N) (i : Fin N) :
    ((Finset.univ.erase i).card : ℝ) = (N : ℝ) - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, Nat.cast_sub hN, Nat.cast_one]

private lemma inner_deriv_le_of_le {d N : ℕ} (hN : 2 ≤ N)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    {α : ℝ → ℝ} (hα_mem : ∀ t ∈ Ici 0, α t ∈ Icc 0 1)
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {v : EuclideanSpace ℝ (Fin d)}
    {t M : ℝ} (ht : 0 ≤ t) (i : Fin N) (hi : ⟪x i t, v⟫ ≤ M) (hj : ∀ j, ⟪x j t, v⟫ ≤ M) :
    ((N : ℝ) - 1)⁻¹ * ∑ j : Fin N, α t * ψ (x i t) (x j t) * ⟪x j t - x i t, v⟫ ≤
      influenceSupNorm ψ * (M - ⟪x i t, v⟫) := by
  rw [sum_univ_eq_sum_erase_inner]
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hα0 : 0 ≤ α t := (hα_mem t ht).1
  have hα1 : α t ≤ 1 := (hα_mem t ht).2
  have hM_nonneg : 0 ≤ M - ⟪x i t, v⟫ := sub_nonneg.mpr hi
  have hterm : ∀ j ∈ Finset.univ.erase i,
      α t * ψ (x i t) (x j t) * ⟪x j t - x i t, v⟫ ≤
        influenceSupNorm ψ * (M - ⟪x i t, v⟫) := fun j _ ↦ by
    have hψ0 : 0 ≤ ψ (x i t) (x j t) := (hψ_pos _ _).le
    have hψK : ψ (x i t) (x j t) ≤ influenceSupNorm ψ := psi_le_influenceSupNorm hψ_bdd _ _
    have hcoef_le : α t * ψ (x i t) (x j t) ≤ influenceSupNorm ψ :=
      (mul_le_of_le_one_left hψ0 hα1).trans hψK
    have hinn : ⟪x j t - x i t, v⟫ ≤ M - ⟪x i t, v⟫ := by
      rw [inner_sub_left]; linarith [hj j]
    rcases le_or_gt 0 ⟪x j t - x i t, v⟫ with h0 | h0
    · exact mul_le_mul hcoef_le hinn h0 (influenceSupNorm_pos hψ_pos hψ_bdd).le
    · calc α t * ψ (x i t) (x j t) * ⟪x j t - x i t, v⟫
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hα0 hψ0) h0.le
        _ ≤ influenceSupNorm ψ * (M - ⟪x i t, v⟫) :=
          mul_nonneg (influenceSupNorm_pos hψ_pos hψ_bdd).le hM_nonneg
  have hsum : (∑ j ∈ Finset.univ.erase i, α t * ψ (x i t) (x j t) * ⟪x j t - x i t, v⟫) ≤
      ((N : ℝ) - 1) * (influenceSupNorm ψ * (M - ⟪x i t, v⟫)) := by
    calc (∑ j ∈ Finset.univ.erase i, α t * ψ (x i t) (x j t) * ⟪x j t - x i t, v⟫)
      _ ≤ ∑ _j ∈ Finset.univ.erase i, influenceSupNorm ψ * (M - ⟪x i t, v⟫) :=
        Finset.sum_le_sum hterm
      _ = ((Finset.univ.erase i).card : ℝ) * (influenceSupNorm ψ * (M - ⟪x i t, v⟫)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((N : ℝ) - 1) * (influenceSupNorm ψ * (M - ⟪x i t, v⟫)) := by
        rw [card_erase_fin_cast (by omega) i]
  calc ((N : ℝ) - 1)⁻¹ * (∑ j ∈ Finset.univ.erase i, α t * ψ (x i t) (x j t) * ⟪x j t - x i t, v⟫)
    _ ≤ ((N : ℝ) - 1)⁻¹ * (((N : ℝ) - 1) * (influenceSupNorm ψ * (M - ⟪x i t, v⟫))) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN1.le)
    _ = influenceSupNorm ψ * (M - ⟪x i t, v⟫) := by
      rw [← mul_assoc, inv_mul_cancel₀ hN1.ne', one_mul]

end PrivateHelpers

section ScalarEnvelope

/-- Upper bound of Lemma `\ref{L1nd}` (`\eqref{scalprnd}`): for `2 ≤ N`, positive bounded `ψ`,
and `[0, 1]`-valued `α`, every inner product `⟪x i t, v⟫` for `t ≥ S ≥ 0` stays at most
`max_j ⟪x j S, v⟫`. -/
theorem le_max_inner_of_isUndelayedSol {d N : ℕ} (hN : 2 ≤ N)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    {α : ℝ → ℝ} (hα_mem : ∀ t ∈ Ici 0, α t ∈ Icc 0 1)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : IsUndelayedSol ψ α x₀ x) {S t : ℝ} (hS : 0 ≤ S) (ht : S ≤ t)
    (i : Fin N) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪x i t, v⟫ ≤
      Finset.univ.sup' ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hN⟩, Finset.mem_univ _⟩
        (fun j ↦ ⟪x j S, v⟫) := by
  let hne : (Finset.univ : Finset (Fin N)).Nonempty :=
    ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hN⟩, Finset.mem_univ _⟩
  let M : ℝ := Finset.univ.sup' hne (fun j ↦ ⟪x j S, v⟫)
  refine forall_le_of_deriv_le_strict (N := N) (by omega)
    (f := fun k s ↦ ⟪x k s, v⟫)
    (f' := fun k s ↦ ((N : ℝ) - 1)⁻¹ * ∑ j : Fin N, α s * ψ (x k s) (x j s) * ⟪x j s - x k s, v⟫)
    (S := S) (K := influenceSupNorm ψ) (M := M)
    (influenceSupNorm_pos hψ_pos hψ_bdd).le
    (fun k ↦ ((hx.continuousOn k).mono (Ici_subset_Ici.mpr hS)).inner continuousOn_const)
    (fun k s hs ↦ hasDerivAt_inner_of_isUndelayedSol hx k v (hS.trans_lt hs))
    (fun k ↦ Finset.le_sup' (fun j ↦ ⟪x j S, v⟫) (Finset.mem_univ k))
    (fun ε _ b _ hb_strict k s hs ↦ ?_) i t ht
  have hs0 : 0 ≤ s := hS.trans hs.1.le
  have hIco : s ∈ Ico S b := ⟨hs.1.le, hs.2⟩
  exact inner_deriv_le_of_le hN hψ_pos hψ_bdd hα_mem hs0 k
    (hb_strict k s hIco).le fun j ↦ (hb_strict j s hIco).le

/-- Lower bound of Lemma `\ref{L1nd}` (`\eqref{scalprnd}`): for `2 ≤ N`, positive bounded `ψ`,
and `[0, 1]`-valued `α`, every inner product `⟪x i t, v⟫` for `t ≥ S ≥ 0` stays at least
`min_j ⟪x j S, v⟫`. -/
theorem min_inner_le_of_isUndelayedSol {d N : ℕ} (hN : 2 ≤ N)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    {α : ℝ → ℝ} (hα_mem : ∀ t ∈ Ici 0, α t ∈ Icc 0 1)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : IsUndelayedSol ψ α x₀ x) {S t : ℝ} (hS : 0 ≤ S) (ht : S ≤ t)
    (i : Fin N) (v : EuclideanSpace ℝ (Fin d)) :
    Finset.univ.inf' ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hN⟩, Finset.mem_univ _⟩
        (fun j ↦ ⟪x j S, v⟫) ≤ ⟪x i t, v⟫ := by
  let hne : (Finset.univ : Finset (Fin N)).Nonempty :=
    ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hN⟩, Finset.mem_univ _⟩
  have hup := le_max_inner_of_isUndelayedSol hN hψ_pos hψ_bdd hα_mem hx hS ht i (-v)
  simp only [inner_neg_right] at hup
  rw [sup_neg_eq_neg_inf Finset.univ hne (fun j ↦ ⟪x j S, v⟫)] at hup
  linarith

/-- Two-sided scalar projection bound of Lemma `\ref{L1nd}` (`\eqref{scalprnd}`). -/
theorem min_inner_le_inner_and_le_max_inner_of_isUndelayedSol {d N : ℕ} (hN : 2 ≤ N)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    {α : ℝ → ℝ} (hα_mem : ∀ t ∈ Ici 0, α t ∈ Icc 0 1)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : IsUndelayedSol ψ α x₀ x) {S t : ℝ} (hS : 0 ≤ S) (ht : S ≤ t)
    (i : Fin N) (v : EuclideanSpace ℝ (Fin d)) :
    Finset.univ.inf' ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hN⟩, Finset.mem_univ _⟩
        (fun j ↦ ⟪x j S, v⟫) ≤ ⟪x i t, v⟫ ∧
      ⟪x i t, v⟫ ≤
        Finset.univ.sup' ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hN⟩, Finset.mem_univ _⟩
          (fun j ↦ ⟪x j S, v⟫) :=
  ⟨min_inner_le_of_isUndelayedSol hN hψ_pos hψ_bdd hα_mem hx hS ht i v,
    le_max_inner_of_isUndelayedSol hN hψ_pos hψ_bdd hα_mem hx hS ht i v⟩

end ScalarEnvelope

section DiameterAndTrajectoryBounds

/-- Pairwise distance bound `\eqref{distgennd}` generalized to any base time `S ≥ 0`:
for all `s, t ≥ S`, `‖x i s - x j t‖ ≤ agentDiameter x S`. -/
theorem norm_sub_le_agentDiameter_of_isUndelayedSol {d N : ℕ} (hN : 2 ≤ N)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    {α : ℝ → ℝ} (hα_mem : ∀ t ∈ Ici 0, α t ∈ Icc 0 1)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : IsUndelayedSol ψ α x₀ x) {S s t : ℝ} (hS : 0 ≤ S) (hs : S ≤ s) (ht : S ≤ t)
    (i j : Fin N) : ‖x i s - x j t‖ ≤ agentDiameter x S := by
  by_cases hzero : x i s - x j t = 0
  · rw [hzero, norm_zero]
    exact agentDiameter_nonneg x S
  · obtain ⟨v, hv, hinner⟩ := exists_unit_inner_eq_norm hzero
    have hhi := le_max_inner_of_isUndelayedSol hN hψ_pos hψ_bdd hα_mem hx hS hs i v
    have hlo := min_inner_le_of_isUndelayedSol hN hψ_pos hψ_bdd hα_mem hx hS ht j v
    calc ‖x i s - x j t‖
      _ = ⟪x i s - x j t, v⟫ := hinner.symm
      _ = ⟪x i s, v⟫ - ⟪x j t, v⟫ := inner_sub_left _ _ _
      _ ≤ Finset.univ.sup' _ (fun l ↦ ⟪x l S, v⟫) -
          Finset.univ.inf' _ (fun l ↦ ⟪x l S, v⟫) := sub_le_sub hhi hlo
      _ ≤ agentDiameter x S := sup_sub_inf_le_agentDiameter hN x S v hv

/-- Initial-time pairwise distance bound `\eqref{dxnd}`: for all `s, t ≥ 0`,
`‖x i s - x j t‖ ≤ agentDiameter x 0`. -/
theorem norm_sub_le_agentDiameter_zero_of_isUndelayedSol {d N : ℕ} (hN : 2 ≤ N)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    {α : ℝ → ℝ} (hα_mem : ∀ t ∈ Ici 0, α t ∈ Icc 0 1)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : IsUndelayedSol ψ α x₀ x) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (i j : Fin N) :
    ‖x i s - x j t‖ ≤ agentDiameter x 0 :=
  norm_sub_le_agentDiameter_of_isUndelayedSol hN hψ_pos hψ_bdd hα_mem hx le_rfl hs ht i j

/-- Nonincreasing opinion diameter along `tseq` (`\eqref{decgennd}`):
`agentDiameter x (tseq (n + 1)) ≤ agentDiameter x (tseq n)`. -/
theorem agentDiameter_tseq_succ_le {d N : ℕ} (hN : 2 ≤ N)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    {α : ℝ → ℝ} {T : ℝ} {tseq : ℕ → ℝ} {αbar : ℝ}
    (hα : IsWFWeight α T tseq αbar)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : IsUndelayedSol ψ α x₀ x) (n : ℕ) :
    agentDiameter x (tseq (n + 1)) ≤ agentDiameter x (tseq n) := by
  refine agentDiameter_le (agentDiameter_nonneg x (tseq n)) fun i j ↦ ?_
  have hle : tseq n ≤ tseq (n + 1) := hα.strictMono.monotone (Nat.le_succ n)
  exact norm_sub_le_agentDiameter_of_isUndelayedSol hN hψ_pos hψ_bdd
    (fun t ht ↦ ⟨hα.nonneg ht, hα.le_one ht⟩) hx (hα.tseq_nonneg n) hle hle i j

/-- Uniform trajectory norm bound (`Lemma \ref{L3nd}`, `\eqref{boundsolnd}`):
`‖x i t‖ ≤ initMax x₀` for every `i` and `t ≥ 0`. -/
theorem norm_le_initMax_of_isUndelayedSol {d N : ℕ} (hN : 2 ≤ N)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    {α : ℝ → ℝ} (hα_mem : ∀ t ∈ Ici 0, α t ∈ Icc 0 1)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : IsUndelayedSol ψ α x₀ x) (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    ‖x i t‖ ≤ initMax x₀ := by
  by_cases hzero : x i t = 0
  · rw [hzero, norm_zero]
    exact initMax_nonneg x₀
  · obtain ⟨v, hv, hinner⟩ := exists_unit_inner_eq_norm hzero
    have hhi := le_max_inner_of_isUndelayedSol hN hψ_pos hψ_bdd hα_mem hx le_rfl ht i v
    have hmax : Finset.univ.sup' ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hN⟩, Finset.mem_univ _⟩
        (fun j ↦ ⟪x j 0, v⟫) ≤ initMax x₀ := by
      refine Finset.sup'_le _ _ fun j _ ↦ ?_
      calc ⟪x j 0, v⟫
        _ ≤ ‖x j 0‖ * ‖v‖ := real_inner_le_norm _ _
        _ = ‖x₀ j‖ := by rw [hv, mul_one, hx.init j]
        _ ≤ initMax x₀ := norm_le_initMax x₀ j
    linarith

/-- Exponential inner-product difference bound (`\eqref{4gennd}`), stated for any base time
`S ≥ 0` and times `t ≥ tbar ≥ S` with unit direction `‖v‖ = 1`. -/
theorem inner_sub_le_of_isUndelayedSol {d N : ℕ} (hN : 2 ≤ N)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    {α : ℝ → ℝ} (hα_mem : ∀ t ∈ Ici 0, α t ∈ Icc 0 1)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : IsUndelayedSol ψ α x₀ x) {S tbar t : ℝ} (hS : 0 ≤ S) (htbar : S ≤ tbar) (ht : tbar ≤ t)
    (i j : Fin N) {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    ⟪x i t - x j t, v⟫ ≤
      Real.exp (-(influenceSupNorm ψ * (t - tbar))) * ⟪x i tbar - x j tbar, v⟫ +
        (1 - Real.exp (-(influenceSupNorm ψ * (t - tbar)))) * agentDiameter x S := by
  let hne : (Finset.univ : Finset (Fin N)).Nonempty :=
    ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hN⟩, Finset.mem_univ _⟩
  let M : ℝ := Finset.univ.sup' hne (fun l ↦ ⟪x l S, v⟫)
  let m : ℝ := Finset.univ.inf' hne (fun l ↦ ⟪x l S, v⟫)
  let K : ℝ := influenceSupNorm ψ
  have hK : 0 ≤ K := (influenceSupNorm_pos hψ_pos hψ_bdd).le
  let f' : Fin N → ℝ → ℝ :=
    fun k r ↦ ((N : ℝ) - 1)⁻¹ * ∑ l : Fin N, α r * ψ (x k r) (x l r) * ⟪x l r - x k r, v⟫
  have hcont : ∀ k, ContinuousOn (fun r ↦ ⟪x k r, v⟫) (Icc tbar t) := fun k ↦
    ((hx.continuousOn k).mono
      (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (hS.trans htbar)))).inner
      continuousOn_const
  have hderiv : ∀ k, ∀ r ∈ Ioo tbar t, HasDerivAt (fun s ↦ ⟪x k s, v⟫) (f' k r) r :=
    fun k r hr ↦ hasDerivAt_inner_of_isUndelayedSol hx k v ((hS.trans htbar).trans_lt hr.1)
  have hup_i : ⟪x i t, v⟫ ≤
      Real.exp (-(K * (t - tbar))) * ⟪x i tbar, v⟫ + (1 - Real.exp (-(K * (t - tbar)))) * M := by
    refine le_mul_exp_add_const_of_hasDerivAt_le ht (hcont i) (hderiv i) (fun r hr ↦ ?_)
      t ⟨ht, le_rfl⟩
    have hrS : S ≤ r := htbar.trans hr.1.le
    exact inner_deriv_le_of_le hN hψ_pos hψ_bdd hα_mem (hS.trans hrS) i
      (le_max_inner_of_isUndelayedSol hN hψ_pos hψ_bdd hα_mem hx hS hrS i v)
      (fun l ↦ le_max_inner_of_isUndelayedSol hN hψ_pos hψ_bdd hα_mem hx hS hrS l v)
  have hlo_j : Real.exp (-(K * (t - tbar))) * ⟪x j tbar, v⟫ +
      (1 - Real.exp (-(K * (t - tbar)))) * m ≤ ⟪x j t, v⟫ := by
    refine ge_mul_exp_add_const_of_hasDerivAt_ge ht (hcont j) (hderiv j) (fun r hr ↦ ?_)
      t ⟨ht, le_rfl⟩
    have hrS : S ≤ r := htbar.trans hr.1.le
    have hneg := inner_deriv_le_of_le hN hψ_pos hψ_bdd hα_mem (hS.trans hrS) (v := -v) (M := -m)
      j (by
        rw [inner_neg_right]
        exact neg_le_neg (min_inner_le_of_isUndelayedSol hN hψ_pos hψ_bdd hα_mem hx hS hrS j v))
      (fun l ↦ by
        rw [inner_neg_right]
        exact neg_le_neg (min_inner_le_of_isUndelayedSol hN hψ_pos hψ_bdd hα_mem hx hS hrS l v))
    have hsum_neg : f' j r = -(((N : ℝ) - 1)⁻¹ *
        ∑ l : Fin N, α r * ψ (x j r) (x l r) * ⟪x l r - x j r, -v⟫) := by
      dsimp only [f']
      rw [← mul_neg]
      congr 1
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [inner_neg_right, mul_neg, neg_neg]
    rw [hsum_neg]
    rw [inner_neg_right] at hneg
    linarith
  have hcoef : 0 ≤ 1 - Real.exp (-(K * (t - tbar))) := by
    rw [sub_nonneg, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg hK (sub_nonneg.mpr ht))
  have hMm : M - m ≤ agentDiameter x S := sup_sub_inf_le_agentDiameter hN x S v hv
  calc ⟪x i t - x j t, v⟫
    _ = ⟪x i t, v⟫ - ⟪x j t, v⟫ := inner_sub_left _ _ _
    _ ≤ Real.exp (-(K * (t - tbar))) * (⟪x i tbar, v⟫ - ⟪x j tbar, v⟫) +
        (1 - Real.exp (-(K * (t - tbar)))) * (M - m) := by linarith
    _ ≤ Real.exp (-(K * (t - tbar))) * ⟪x i tbar - x j tbar, v⟫ +
        (1 - Real.exp (-(K * (t - tbar)))) * agentDiameter x S := by
      rw [inner_sub_left]
      gcongr

end DiameterAndTrajectoryBounds

section Contraction

/-- Contraction constant `C = max(1 - exp(-K T), 1 - ψ₀ exp(-K T) αbar)` for the undelayed
Hegselmann-Krause diameter decay (`Lemma \ref{L5gennd}`). -/
noncomputable def undelayedContractConst {d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (T αbar M₀ : ℝ) : ℝ :=
  max (1 - Real.exp (-(influenceSupNorm ψ * T)))
    (1 - psiMinOnBall ψ M₀ * Real.exp (-(influenceSupNorm ψ * T)) * αbar)

/-- Definitional unfolding of `Papers.«arxiv-2306.07658».undelayedContractConst`. -/
lemma undelayedContractConst_def {d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (T αbar M₀ : ℝ) :
    undelayedContractConst ψ T αbar M₀ =
      max (1 - Real.exp (-(influenceSupNorm ψ * T)))
        (1 - psiMinOnBall ψ M₀ * Real.exp (-(influenceSupNorm ψ * T)) * αbar) := rfl

private lemma psiMinOnBall_mul_exp_neg_mul_mem_Ioo {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_cont : Continuous (Function.uncurry ψ))
    {T αbar M₀ : ℝ} (hαbar_pos : 0 < αbar) (hαbar_le : αbar ≤ T) (hM₀ : 0 ≤ M₀) :
    psiMinOnBall ψ M₀ * Real.exp (-(influenceSupNorm ψ * T)) * αbar ∈ Ioo 0 1 := by
  let K : ℝ := influenceSupNorm ψ
  let ψ₀ : ℝ := psiMinOnBall ψ M₀
  have hψ₀_pos : 0 < ψ₀ := psiMinOnBall_pos hψ_pos hψ_cont hM₀
  have hψ₀_le : ψ₀ ≤ K :=
    (psiMinOnBall_le hψ_cont (by simpa using hM₀) (by simpa using hM₀)).trans
      (psi_le_influenceSupNorm hψ_bdd 0 0)
  have hexp_pos : 0 < Real.exp (K * T) := Real.exp_pos (K * T)
  have hprod_pos : 0 < ψ₀ * Real.exp (-(K * T)) * αbar :=
    mul_pos (mul_pos hψ₀_pos (Real.exp_pos _)) hαbar_pos
  have hKT_lt_exp : K * T < Real.exp (K * T) :=
    lt_of_lt_of_le (by linarith) (Real.add_one_le_exp (K * T))
  have hprod_lt : ψ₀ * Real.exp (-(K * T)) * αbar < 1 := by
    calc ψ₀ * Real.exp (-(K * T)) * αbar
      _ = ψ₀ * αbar * (Real.exp (K * T))⁻¹ := by rw [Real.exp_neg]; ring
      _ ≤ (K * T) * (Real.exp (K * T))⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul hψ₀_le hαbar_le hαbar_pos.le
          ((hψ₀_pos.le).trans hψ₀_le)) (inv_nonneg.mpr hexp_pos.le)
      _ < Real.exp (K * T) * (Real.exp (K * T))⁻¹ :=
        mul_lt_mul_of_pos_right hKT_lt_exp (inv_pos.mpr hexp_pos)
      _ = 1 := mul_inv_cancel₀ hexp_pos.ne'
  exact ⟨hprod_pos, hprod_lt⟩

/-- Strict interval membership `undelayedContractConst ψ T αbar M₀ ∈ (0, 1)`, proved via
`0 < ψ₀ * exp (-(K * T)) * αbar < 1` from `αbar ≤ T` and `1 + K * T ≤ exp (K * T)`. -/
theorem undelayedContractConst_mem_Ioo {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_cont : Continuous (Function.uncurry ψ))
    {T αbar M₀ : ℝ} (hαbar_pos : 0 < αbar) (hαbar_le : αbar ≤ T) (hM₀ : 0 ≤ M₀) :
    undelayedContractConst ψ T αbar M₀ ∈ Ioo 0 1 := by
  have hmem := psiMinOnBall_mul_exp_neg_mul_mem_Ioo hψ_pos hψ_bdd hψ_cont hαbar_pos hαbar_le hM₀
  have hexp_pos : 0 < Real.exp (-(influenceSupNorm ψ * T)) := Real.exp_pos _
  rw [undelayedContractConst_def]
  refine ⟨lt_max_of_lt_right (sub_pos.mpr hmem.2), max_lt ?_ ?_⟩
  · linarith
  · linarith [hmem.1]

/-- Monotonicity of `Papers.«arxiv-2306.07658».undelayedContractConst` in the ball radius `M₀`. -/
theorem undelayedContractConst_mono {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_cont : Continuous (Function.uncurry ψ))
    {T αbar M₁ M₂ : ℝ} (hαbar : 0 ≤ αbar) (hM₁ : 0 ≤ M₁) (hM : M₁ ≤ M₂) :
    undelayedContractConst ψ T αbar M₁ ≤ undelayedContractConst ψ T αbar M₂ := by
  simp only [undelayedContractConst_def]
  refine max_le_max le_rfl ?_
  have hanti := psiMinOnBall_antitone hψ_cont hM₁ hM
  gcongr

/-- From `(WF)`, the integral lower bound satisfies `αbar ≤ T`. -/
theorem alphaBar_le_of_isWFWeight {α : ℝ → ℝ} {T : ℝ} {tseq : ℕ → ℝ} {αbar : ℝ}
    (hα : IsWFWeight α T tseq αbar) : αbar ≤ T := by
  have hint_le : ∫ t in tseq 0..tseq 1, α t ≤ ∫ _t in tseq 0..tseq 1, (1 : ℝ) := by
    refine intervalIntegral.integral_mono_on (hα.strictMono.monotone (Nat.zero_le 1)) ?_
      intervalIntegrable_const fun t ht ↦ hα.le_one ((hα.tseq_nonneg 0).trans ht.1)
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le
      (hα.strictMono.monotone (Nat.zero_le 1))]
    exact (hα.continuousOn.mono (Icc_subset_Ici_self.trans
      (Ici_subset_Ici.mpr (hα.tseq_nonneg 0)))).integrableOn_Icc
  have hge := hα.integral_ge (n := 1) le_rfl
  have hstep := hα.step_le (n := 1) le_rfl
  simp only [Nat.sub_self, intervalIntegral.integral_const, smul_eq_mul,
    mul_one] at hint_le hge hstep
  linarith

private lemma integral_exp_neg_mul_sub (K a b : ℝ) :
    ∫ s in a..b, Real.exp (-(K * (b - s))) * K = 1 - Real.exp (-(K * (b - a))) := by
  have hF : ∀ s ∈ uIcc a b,
      HasDerivAt (fun r ↦ Real.exp (K * r - K * b)) (Real.exp (-(K * (b - s))) * K) s :=
    fun s _ ↦ by
      have hd : HasDerivAt (fun r ↦ K * r - K * b) K s := by
        simpa using ((hasDerivAt_id s).const_mul K).sub_const (K * b)
      refine hd.exp.congr_deriv ?_
      rw [show K * s - K * b = -(K * (b - s)) by ring]
  have hint : IntervalIntegrable (fun s ↦ Real.exp (-(K * (b - s))) * K) volume a b :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  have hcongr : ∫ s in a..b, Real.exp (-(K * (b - s))) * K =
      Real.exp (K * b - K * b) - Real.exp (K * a - K * b) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint
  rw [hcongr, sub_self, Real.exp_zero]
  congr 2
  ring

private lemma sum_erase_sub_add_erase_sub {N : ℕ} (f : Fin N → ℝ) (i j : Fin N) (m M : ℝ) :
    (∑ l ∈ Finset.univ.erase i, (f l - M)) + (∑ l ∈ Finset.univ.erase j, (m - f l)) =
      ((N : ℝ) - 1) * (m - M) - (f i - f j) := by
  have hi := Finset.sum_erase_add Finset.univ (fun l ↦ f l - M) (Finset.mem_univ i)
  have hj := Finset.sum_erase_add Finset.univ (fun l ↦ m - f l) (Finset.mem_univ j)
  have htot : (∑ l : Fin N, (f l - M)) + (∑ l : Fin N, (m - f l)) = (N : ℝ) * (m - M) := by
    rw [← Finset.sum_add_distrib]
    simp only [sub_add_sub_cancel', Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  linarith

private lemma deriv_inner_sub_le_caseII {d N : ℕ} (hN : 2 ≤ N)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {α : ℝ → ℝ} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {v : EuclideanSpace ℝ (Fin d)}
    (i j : Fin N) {t m M ψ₀ K : ℝ} (hψ₀_nonneg : 0 ≤ ψ₀)
    (hα0 : 0 ≤ α t) (hα1 : α t ≤ 1)
    (hψi : ∀ l, ψ₀ ≤ ψ (x i t) (x l t) ∧ ψ (x i t) (x l t) ≤ K)
    (hψj : ∀ l, ψ₀ ≤ ψ (x j t) (x l t) ∧ ψ (x j t) (x l t) ≤ K)
    (hbound : ∀ l, m ≤ ⟪x l t, v⟫ ∧ ⟪x l t, v⟫ ≤ M)
    (hpos : 0 ≤ ⟪x i t - x j t, v⟫) :
    ((N : ℝ) - 1)⁻¹ * (∑ l : Fin N, α t * ψ (x i t) (x l t) * ⟪x l t - x i t, v⟫) -
      ((N : ℝ) - 1)⁻¹ * (∑ l : Fin N, α t * ψ (x j t) (x l t) * ⟪x l t - x j t, v⟫) ≤
      -K * ⟪x i t - x j t, v⟫ + (K - ψ₀ * α t) * (M - m) := by
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  rw [sum_univ_eq_sum_erase_inner, sum_univ_eq_sum_erase_inner]
  have hS1 : (∑ l ∈ Finset.univ.erase i, α t * ψ (x i t) (x l t) * ⟪x l t - x i t, v⟫) ≤
      α t * ψ₀ * (∑ l ∈ Finset.univ.erase i, (⟪x l t, v⟫ - M)) +
        ((N : ℝ) - 1) * K * (M - ⟪x i t, v⟫) := by
    calc (∑ l ∈ Finset.univ.erase i, α t * ψ (x i t) (x l t) * ⟪x l t - x i t, v⟫)
      _ ≤ ∑ l ∈ Finset.univ.erase i,
          (α t * ψ₀ * (⟪x l t, v⟫ - M) + K * (M - ⟪x i t, v⟫)) := by
        refine Finset.sum_le_sum fun l _ ↦ ?_
        have hsplit : ⟪x l t - x i t, v⟫ = (⟪x l t, v⟫ - M) + (M - ⟪x i t, v⟫) := by
          rw [inner_sub_left]; ring
        rw [hsplit, mul_add]
        refine add_le_add ?_ ?_
        · have hle : ⟪x l t, v⟫ - M ≤ 0 := sub_nonpos.mpr (hbound l).2
          have hcoef : α t * ψ₀ ≤ α t * ψ (x i t) (x l t) :=
            mul_le_mul_of_nonneg_left (hψi l).1 hα0
          nlinarith [hcoef, hle]
        · have hge : 0 ≤ M - ⟪x i t, v⟫ := sub_nonneg.mpr (hbound i).2
          have hcoef : α t * ψ (x i t) (x l t) ≤ K :=
            (mul_le_of_le_one_left (hψ₀_nonneg.trans (hψi l).1) hα1).trans (hψi l).2
          exact mul_le_mul_of_nonneg_right hcoef hge
      _ = α t * ψ₀ * (∑ l ∈ Finset.univ.erase i, (⟪x l t, v⟫ - M)) +
          ((N : ℝ) - 1) * K * (M - ⟪x i t, v⟫) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
          card_erase_fin_cast (by omega) i]
        ring
  have hS2 : -(∑ l ∈ Finset.univ.erase j, α t * ψ (x j t) (x l t) * ⟪x l t - x j t, v⟫) ≤
      α t * ψ₀ * (∑ l ∈ Finset.univ.erase j, (m - ⟪x l t, v⟫)) +
        ((N : ℝ) - 1) * K * (⟪x j t, v⟫ - m) := by
    rw [← Finset.sum_neg_distrib]
    calc (∑ l ∈ Finset.univ.erase j, -(α t * ψ (x j t) (x l t) * ⟪x l t - x j t, v⟫))
      _ ≤ ∑ l ∈ Finset.univ.erase j,
          (α t * ψ₀ * (m - ⟪x l t, v⟫) + K * (⟪x j t, v⟫ - m)) := by
        refine Finset.sum_le_sum fun l _ ↦ ?_
        have hsplit : -⟪x l t - x j t, v⟫ = (m - ⟪x l t, v⟫) + (⟪x j t, v⟫ - m) := by
          rw [inner_sub_left]; ring
        rw [← mul_neg, hsplit, mul_add]
        refine add_le_add ?_ ?_
        · have hle : m - ⟪x l t, v⟫ ≤ 0 := sub_nonpos.mpr (hbound l).1
          have hcoef : α t * ψ₀ ≤ α t * ψ (x j t) (x l t) :=
            mul_le_mul_of_nonneg_left (hψj l).1 hα0
          nlinarith [hcoef, hle]
        · have hge : 0 ≤ ⟪x j t, v⟫ - m := sub_nonneg.mpr (hbound j).1
          have hcoef : α t * ψ (x j t) (x l t) ≤ K :=
            (mul_le_of_le_one_left (hψ₀_nonneg.trans (hψj l).1) hα1).trans (hψj l).2
          exact mul_le_mul_of_nonneg_right hcoef hge
      _ = α t * ψ₀ * (∑ l ∈ Finset.univ.erase j, (m - ⟪x l t, v⟫)) +
          ((N : ℝ) - 1) * K * (⟪x j t, v⟫ - m) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
          card_erase_fin_cast (by omega) j]
        ring
  have hcomb : (∑ l ∈ Finset.univ.erase i, α t * ψ (x i t) (x l t) * ⟪x l t - x i t, v⟫) -
      (∑ l ∈ Finset.univ.erase j, α t * ψ (x j t) (x l t) * ⟪x l t - x j t, v⟫) ≤
      ((N : ℝ) - 1) * (-K * ⟪x i t - x j t, v⟫ + (K - ψ₀ * α t) * (M - m)) := by
    have herase := sum_erase_sub_add_erase_sub (fun l ↦ ⟪x l t, v⟫) i j m M
    have hnonneg : 0 ≤ α t * ψ₀ := mul_nonneg hα0 hψ₀_nonneg
    have hdrop : α t * ψ₀ * (((N : ℝ) - 1) * (m - M) - (⟪x i t, v⟫ - ⟪x j t, v⟫)) ≤
        α t * ψ₀ * (((N : ℝ) - 1) * (m - M)) := by
      rw [← inner_sub_left]
      nlinarith [hnonneg, hpos]
    have hadd := add_le_add hS1 hS2
    rw [← sub_eq_add_neg] at hadd
    have hinner_diff : ⟪x i t - x j t, v⟫ = ⟪x i t, v⟫ - ⟪x j t, v⟫ := inner_sub_left _ _ _
    calc (∑ l ∈ Finset.univ.erase i, α t * ψ (x i t) (x l t) * ⟪x l t - x i t, v⟫) -
          (∑ l ∈ Finset.univ.erase j, α t * ψ (x j t) (x l t) * ⟪x l t - x j t, v⟫)
      _ ≤ α t * ψ₀ * ((∑ l ∈ Finset.univ.erase i, (⟪x l t, v⟫ - M)) +
            (∑ l ∈ Finset.univ.erase j, (m - ⟪x l t, v⟫))) +
          (((N : ℝ) - 1) * K * (M - ⟪x i t, v⟫) + ((N : ℝ) - 1) * K * (⟪x j t, v⟫ - m)) := by
        linarith
      _ ≤ α t * ψ₀ * (((N : ℝ) - 1) * (m - M)) +
          (((N : ℝ) - 1) * K * (M - ⟪x i t, v⟫) + ((N : ℝ) - 1) * K * (⟪x j t, v⟫ - m)) := by
        rw [herase]
        exact add_le_add hdrop le_rfl
      _ = ((N : ℝ) - 1) * (-K * ⟪x i t - x j t, v⟫ + (K - ψ₀ * α t) * (M - m)) := by
        rw [hinner_diff]; ring
  rw [← mul_sub]
  calc ((N : ℝ) - 1)⁻¹ *
        ((∑ l ∈ Finset.univ.erase i, α t * ψ (x i t) (x l t) * ⟪x l t - x i t, v⟫) -
          (∑ l ∈ Finset.univ.erase j, α t * ψ (x j t) (x l t) * ⟪x l t - x j t, v⟫))
    _ ≤ ((N : ℝ) - 1)⁻¹ *
        (((N : ℝ) - 1) * (-K * ⟪x i t - x j t, v⟫ + (K - ψ₀ * α t) * (M - m))) :=
      mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hN1.le)
    _ = -K * ⟪x i t - x j t, v⟫ + (K - ψ₀ * α t) * (M - m) := by
      rw [← mul_assoc, inv_mul_cancel₀ hN1.ne', one_mul]

private lemma agentDiameter_tseq_succ_le_caseII {d N : ℕ} (hN : 2 ≤ N)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_cont : Continuous (Function.uncurry ψ))
    {α : ℝ → ℝ} {T : ℝ} {tseq : ℕ → ℝ} {αbar : ℝ}
    (hα : IsWFWeight α T tseq αbar)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : IsUndelayedSol ψ α x₀ x) {n : ℕ} (hn : 1 ≤ n)
    {i j : Fin N} {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    (hsign : ∀ t ∈ Icc (tseq (n - 1)) (tseq n), 0 ≤ ⟪x i t - x j t, v⟫) :
    ⟪x i (tseq n) - x j (tseq n), v⟫ ≤
      undelayedContractConst ψ T αbar (initMax x₀) * agentDiameter x (tseq (n - 1)) := by
  let a : ℝ := tseq (n - 1)
  let b : ℝ := tseq n
  have ha0 : 0 ≤ a := hα.tseq_nonneg (n - 1)
  have hab : a < b := hα.strictMono (Nat.sub_lt hn Nat.one_pos)
  have hba_T : b - a ≤ T := hα.step_le hn
  let K : ℝ := influenceSupNorm ψ
  let ψ₀ : ℝ := psiMinOnBall ψ (initMax x₀)
  let C : ℝ := undelayedContractConst ψ T αbar (initMax x₀)
  have hα_mem : ∀ t ∈ Ici 0, α t ∈ Icc 0 1 := fun t ht ↦ ⟨hα.nonneg ht, hα.le_one ht⟩
  let g : ℝ → ℝ := fun t ↦ ⟪x i t - x j t, v⟫
  let hne : (Finset.univ : Finset (Fin N)).Nonempty :=
    ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hN⟩, Finset.mem_univ _⟩
  let M : ℝ := Finset.univ.sup' hne (fun l ↦ ⟪x l a, v⟫)
  let m : ℝ := Finset.univ.inf' hne (fun l ↦ ⟪x l a, v⟫)
  have hMm : M - m ≤ agentDiameter x a := sup_sub_inf_le_agentDiameter hN x a v hv
  let g' : ℝ → ℝ := fun t ↦
    ((N : ℝ) - 1)⁻¹ * (∑ l : Fin N, α t * ψ (x i t) (x l t) * ⟪x l t - x i t, v⟫) -
    ((N : ℝ) - 1)⁻¹ * (∑ l : Fin N, α t * ψ (x j t) (x l t) * ⟪x l t - x j t, v⟫)
  have hg_cont : ContinuousOn g (Icc a b) :=
    (((hx.continuousOn i).sub (hx.continuousOn j)).mono
      (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha0))).inner continuousOn_const
  have hg_deriv : ∀ t ∈ Ioo a b, HasDerivAt g (g' t) t := fun t ht ↦ by
    have hd := (hasDerivAt_inner_of_isUndelayedSol hx i v (ha0.trans_lt ht.1)).sub
      (hasDerivAt_inner_of_isUndelayedSol hx j v (ha0.trans_lt ht.1))
    refine hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    dsimp only [g]
    rw [inner_sub_left]
    rfl
  have hh_cont : ContinuousOn (fun t ↦ (K - ψ₀ * α t) * (M - m)) (Icc a b) :=
    (continuousOn_const.sub (continuousOn_const.mul
      (hα.continuousOn.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha0))))).mul
      continuousOn_const
  have hle_deriv : ∀ t ∈ Ioo a b, g' t ≤ -K * g t + (K - ψ₀ * α t) * (M - m) := fun t ht ↦ by
    have ht0 : 0 ≤ t := (ha0.trans_lt ht.1).le
    have hψ₀_nonneg : 0 ≤ ψ₀ := (psiMinOnBall_pos hψ_pos hψ_cont (initMax_nonneg x₀)).le
    have hbd_norm : ∀ l, ‖x l t‖ ≤ initMax x₀ :=
      fun l ↦ norm_le_initMax_of_isUndelayedSol hN hψ_pos hψ_bdd hα_mem hx l ht0
    refine deriv_inner_sub_le_caseII hN i j hψ₀_nonneg (hα.nonneg ht0) (hα.le_one ht0)
      (fun l ↦ ⟨psiMinOnBall_le hψ_cont (hbd_norm i) (hbd_norm l),
        psi_le_influenceSupNorm hψ_bdd _ _⟩)
      (fun l ↦ ⟨psiMinOnBall_le hψ_cont (hbd_norm j) (hbd_norm l),
        psi_le_influenceSupNorm hψ_bdd _ _⟩)
      (fun l ↦ min_inner_le_inner_and_le_max_inner_of_isUndelayedSol hN hψ_pos hψ_bdd hα_mem
        hx ha0 ht.1.le l v)
      (hsign t (Ioo_subset_Icc_self ht))
  have hgr := le_mul_exp_add_integral_of_hasDerivAt_le hab.le hg_cont hg_deriv hh_cont hle_deriv
    b ⟨hab.le, le_rfl⟩
  have hga : g a ≤ agentDiameter x a := by
    calc ⟪x i a - x j a, v⟫
      _ ≤ ‖x i a - x j a‖ * ‖v‖ := real_inner_le_norm _ _
      _ = ‖x i a - x j a‖ := by rw [hv, mul_one]
      _ ≤ agentDiameter x a := norm_sub_le_agentDiameter x a i j
  let I : ℝ := ∫ s in a..b, Real.exp (-(K * (b - s))) * (K - ψ₀ * α s)
  have hψ₀_pos : 0 < ψ₀ := psiMinOnBall_pos hψ_pos hψ_cont (initMax_nonneg x₀)
  have hI_nonneg : 0 ≤ I := by
    refine intervalIntegral.integral_nonneg hab.le fun s hs ↦ ?_
    have hψ₀_le : ψ₀ ≤ K :=
      (psiMinOnBall_le hψ_cont (by simpa using initMax_nonneg x₀)
        (by simpa using initMax_nonneg x₀)).trans (psi_le_influenceSupNorm hψ_bdd 0 0)
    have hsub : 0 ≤ K - ψ₀ * α s := by
      nlinarith [mul_le_of_le_one_right hψ₀_pos.le (hα.le_one (ha0.trans hs.1))]
    exact mul_nonneg (Real.exp_pos _).le hsub
  have hint_eq : (∫ s in a..b, Real.exp (-(K * (b - s))) * ((K - ψ₀ * α s) * (M - m))) =
      I * (M - m) := by
    rw [← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_congr fun s _ ↦ by ring
  have hα_cont : ContinuousOn α (Icc a b) :=
    hα.continuousOn.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha0))
  have hα_uIcc : ContinuousOn α (uIcc a b) := by rwa [uIcc_of_le hab.le]
  have hI_eval : I = 1 - Real.exp (-(K * (b - a))) -
      ψ₀ * ∫ s in a..b, Real.exp (-(K * (b - s))) * α s := by
    have hint1 : IntervalIntegrable (fun s ↦ Real.exp (-(K * (b - s))) * K) volume a b :=
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable
    have hint2 : IntervalIntegrable (fun s ↦ ψ₀ * (Real.exp (-(K * (b - s))) * α s))
        volume a b :=
      (continuousOn_const.mul ((Continuous.continuousOn (by fun_prop :
        Continuous fun s ↦ Real.exp (-(K * (b - s))))).mul hα_uIcc)).intervalIntegrable
    have hcongr : I = ∫ s in a..b,
        (Real.exp (-(K * (b - s))) * K - ψ₀ * (Real.exp (-(K * (b - s))) * α s)) :=
      intervalIntegral.integral_congr fun s _ ↦ by ring
    rw [hcongr, intervalIntegral.integral_sub hint1 hint2, integral_exp_neg_mul_sub,
      intervalIntegral.integral_const_mul]
  have htail : Real.exp (-(K * T)) * αbar ≤ ∫ s in a..b, Real.exp (-(K * (b - s))) * α s := by
    have hint_lhs : IntervalIntegrable (fun s ↦ Real.exp (-(K * T)) * α s) volume a b :=
      ((continuousOn_const (c := Real.exp (-(K * T)))).mul hα_uIcc).intervalIntegrable
    have hint_rhs : IntervalIntegrable (fun s ↦ Real.exp (-(K * (b - s))) * α s) volume a b :=
      ((Continuous.continuousOn (by fun_prop :
        Continuous fun s ↦ Real.exp (-(K * (b - s))))).mul hα_uIcc).intervalIntegrable
    have hmono : ∫ s in a..b, Real.exp (-(K * T)) * α s ≤
        ∫ s in a..b, Real.exp (-(K * (b - s))) * α s := by
      refine intervalIntegral.integral_mono_on hab.le hint_lhs hint_rhs fun s hs ↦ ?_
      have hexp_le : Real.exp (-(K * T)) ≤ Real.exp (-(K * (b - s))) := by
        rw [Real.exp_le_exp]
        nlinarith [hs.1, hba_T, (influenceSupNorm_pos hψ_pos hψ_bdd).le]
      exact mul_le_mul_of_nonneg_right hexp_le (hα.nonneg (ha0.trans hs.1))
    have hge := hα.integral_ge (n := n) hn
    rw [intervalIntegral.integral_const_mul] at hmono
    calc Real.exp (-(K * T)) * αbar
      _ ≤ Real.exp (-(K * T)) * ∫ s in a..b, α s :=
        mul_le_mul_of_nonneg_left hge (Real.exp_pos _).le
      _ ≤ ∫ s in a..b, Real.exp (-(K * (b - s))) * α s := hmono
  have hcoef_le : Real.exp (-(K * (b - a))) + I ≤ C := by
    rw [hI_eval]
    have h1 : 1 - ψ₀ * (Real.exp (-(K * T)) * αbar) ≤ C := by
      dsimp only [C, undelayedContractConst, K, ψ₀]
      rw [← mul_assoc]
      exact le_max_right _ _
    nlinarith
  calc g b
    _ ≤ Real.exp (-(K * (b - a))) * g a + I * (M - m) := by rwa [hint_eq] at hgr
    _ ≤ Real.exp (-(K * (b - a))) * agentDiameter x a + I * agentDiameter x a :=
      add_le_add (mul_le_mul_of_nonneg_left hga (Real.exp_pos _).le)
        (mul_le_mul_of_nonneg_left hMm hI_nonneg)
    _ = (Real.exp (-(K * (b - a))) + I) * agentDiameter x a := by ring
    _ ≤ C * agentDiameter x (tseq (n - 1)) :=
      mul_le_mul_of_nonneg_right hcoef_le (agentDiameter_nonneg x a)

/-- Stepwise diameter contraction (`Lemma \ref{L5gennd}`, `\eqref{n-2gennd}`):
for every `n ≥ 1`, `agentDiameter x (tseq n) ≤ C * agentDiameter x (tseq (n - 1))`. -/
theorem agentDiameter_tseq_succ_le_mul_of_isUndelayedSol {d N : ℕ} (hN : 2 ≤ N)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_cont : Continuous (Function.uncurry ψ))
    {α : ℝ → ℝ} {T : ℝ} {tseq : ℕ → ℝ} {αbar : ℝ}
    (hα : IsWFWeight α T tseq αbar)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : IsUndelayedSol ψ α x₀ x) {n : ℕ} (hn : 1 ≤ n) :
    agentDiameter x (tseq n) ≤
      undelayedContractConst ψ T αbar (initMax x₀) * agentDiameter x (tseq (n - 1)) := by
  let C : ℝ := undelayedContractConst ψ T αbar (initMax x₀)
  have hC_mem := undelayedContractConst_mem_Ioo hψ_pos hψ_bdd hψ_cont hα.alphaBar_pos
    (alphaBar_le_of_isWFWeight hα) (initMax_nonneg x₀)
  by_cases hzero : agentDiameter x (tseq n) = 0
  · rw [hzero]
    exact mul_nonneg hC_mem.1.le (agentDiameter_nonneg x (tseq (n - 1)))
  have hpos : 0 < agentDiameter x (tseq n) :=
    lt_of_le_of_ne (agentDiameter_nonneg _ _) (Ne.symm hzero)
  obtain ⟨i, j, hij⟩ := exists_pair_norm_sub_eq_agentDiameter (by omega) x (tseq n)
  have hdiff_ne : x i (tseq n) - x j (tseq n) ≠ 0 := by
    intro heq
    rw [heq, norm_zero] at hij
    linarith
  obtain ⟨v, hv, hinner⟩ := exists_unit_inner_eq_norm hdiff_ne
  let a : ℝ := tseq (n - 1)
  let b : ℝ := tseq n
  have ha0 : 0 ≤ a := hα.tseq_nonneg (n - 1)
  have hba_T : b - a ≤ T := hα.step_le hn
  let K : ℝ := influenceSupNorm ψ
  have hK : 0 ≤ K := (influenceSupNorm_pos hψ_pos hψ_bdd).le
  have hα_mem : ∀ t ∈ Ici 0, α t ∈ Icc 0 1 := fun t ht ↦ ⟨hα.nonneg ht, hα.le_one ht⟩
  have hg_b : ⟪x i b - x j b, v⟫ = agentDiameter x b := by rw [← hij, ← hinner]
  by_cases hsign : ∀ t ∈ Icc a b, 0 ≤ ⟪x i t - x j t, v⟫
  · rw [← hg_b]
    exact agentDiameter_tseq_succ_le_caseII hN hψ_pos hψ_bdd hψ_cont hα hx hn hv hsign
  · push Not at hsign
    obtain ⟨tbar, htbar, hg_neg⟩ := hsign
    have h4 := inner_sub_le_of_isUndelayedSol hN hψ_pos hψ_bdd hα_mem hx ha0 htbar.1 htbar.2 i j hv
    have hexp_nonneg : 0 ≤ Real.exp (-(K * (b - tbar))) := (Real.exp_pos _).le
    have hfirst : Real.exp (-(K * (b - tbar))) * ⟪x i tbar - x j tbar, v⟫ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hexp_nonneg hg_neg.le
    have hcoef : 1 - Real.exp (-(K * (b - tbar))) ≤ C := by
      have hle : Real.exp (-(K * T)) ≤ Real.exp (-(K * (b - tbar))) := by
        rw [Real.exp_le_exp]
        nlinarith [htbar.1, hba_T, hK]
      have h1 : 1 - Real.exp (-(K * T)) ≤ C := le_max_left _ _
      linarith
    calc agentDiameter x (tseq n)
      _ = ⟪x i b - x j b, v⟫ := hg_b.symm
      _ ≤ Real.exp (-(K * (b - tbar))) * ⟪x i tbar - x j tbar, v⟫ +
          (1 - Real.exp (-(K * (b - tbar)))) * agentDiameter x a := h4
      _ ≤ 0 + C * agentDiameter x a :=
        add_le_add hfirst (mul_le_mul_of_nonneg_right hcoef (agentDiameter_nonneg x a))
      _ = C * agentDiameter x (tseq (n - 1)) := zero_add _

end Contraction

section ConsensusTheorem

/-- Exponential decay rate `γ = T⁻¹ * log(C⁻¹)` for the undelayed Hegselmann-Krause model. -/
noncomputable def undelayedExpDecayRate {d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (T αbar M₀ : ℝ) : ℝ :=
  T⁻¹ * Real.log (undelayedContractConst ψ T αbar M₀)⁻¹

/-- Definitional unfolding of `Papers.«arxiv-2306.07658».undelayedExpDecayRate`. -/
lemma undelayedExpDecayRate_def {d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (T αbar M₀ : ℝ) :
    undelayedExpDecayRate ψ T αbar M₀ =
      T⁻¹ * Real.log (undelayedContractConst ψ T αbar M₀)⁻¹ := rfl

/-- Positivity of `Papers.«arxiv-2306.07658».undelayedExpDecayRate`. -/
theorem undelayedExpDecayRate_pos {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_cont : Continuous (Function.uncurry ψ))
    {T αbar M₀ : ℝ} (hT : 0 < T) (hαbar_pos : 0 < αbar) (hαbar_le : αbar ≤ T) (hM₀ : 0 ≤ M₀) :
    0 < undelayedExpDecayRate ψ T αbar M₀ := by
  have hC := undelayedContractConst_mem_Ioo hψ_pos hψ_bdd hψ_cont hαbar_pos hαbar_le hM₀
  have hinv : 1 < (undelayedContractConst ψ T αbar M₀)⁻¹ := (one_lt_inv₀ hC.1).mpr hC.2
  rw [undelayedExpDecayRate_def]
  exact mul_pos (inv_pos.mpr hT) (Real.log_pos hinv)

/-- Antitonicity of `Papers.«arxiv-2306.07658».undelayedExpDecayRate` in the ball radius `M₀`. -/
theorem undelayedExpDecayRate_antitone {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_cont : Continuous (Function.uncurry ψ))
    {T αbar M₁ M₂ : ℝ} (hT : 0 < T) (hαbar_pos : 0 < αbar) (hM₁ : 0 ≤ M₁) (hM : M₁ ≤ M₂) :
    undelayedExpDecayRate ψ T αbar M₂ ≤ undelayedExpDecayRate ψ T αbar M₁ := by
  have hC_pos₁ : 0 < undelayedContractConst ψ T αbar M₁ := by
    have hK_pos : 0 < influenceSupNorm ψ := influenceSupNorm_pos hψ_pos hψ_bdd
    have hexp_lt : Real.exp (-(influenceSupNorm ψ * T)) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hK_pos hT))
    exact lt_max_of_lt_left (sub_pos.mpr hexp_lt)
  have hC_le : undelayedContractConst ψ T αbar M₁ ≤ undelayedContractConst ψ T αbar M₂ :=
    undelayedContractConst_mono hψ_cont hαbar_pos.le hM₁ hM
  have hC_pos₂ : 0 < undelayedContractConst ψ T αbar M₂ := hC_pos₁.trans_le hC_le
  have hinv_le : (undelayedContractConst ψ T αbar M₂)⁻¹ ≤
      (undelayedContractConst ψ T αbar M₁)⁻¹ := by
    gcongr
  have hlog_le : Real.log (undelayedContractConst ψ T αbar M₂)⁻¹ ≤
      Real.log (undelayedContractConst ψ T αbar M₁)⁻¹ :=
    Real.log_le_log (inv_pos.mpr hC_pos₂) hinv_le
  rw [undelayedExpDecayRate_def, undelayedExpDecayRate_def]
  exact mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hT.le)

private lemma agentDiameter_le_exp_decay_of_ball {d N : ℕ} (hN : 2 ≤ N)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_cont : Continuous (Function.uncurry ψ))
    {α : ℝ → ℝ} {T : ℝ} {tseq : ℕ → ℝ} {αbar : ℝ}
    (hα : IsWFWeight α T tseq αbar)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : IsUndelayedSol ψ α x₀ x) {M : ℝ} (hM : initMax x₀ ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    agentDiameter x t ≤
      agentDiameter x 0 * Real.exp (-(undelayedExpDecayRate ψ T αbar M * (t - T))) := by
  have hM0 : 0 ≤ M := (initMax_nonneg x₀).trans hM
  let C : ℝ := undelayedContractConst ψ T αbar M
  let γ : ℝ := undelayedExpDecayRate ψ T αbar M
  have hC_mem := undelayedContractConst_mem_Ioo hψ_pos hψ_bdd hψ_cont hα.alphaBar_pos
    (alphaBar_le_of_isWFWeight hα) hM0
  have hγ_pos : 0 < γ := undelayedExpDecayRate_pos hψ_pos hψ_bdd hψ_cont hα.T_pos hα.alphaBar_pos
    (alphaBar_le_of_isWFWeight hα) hM0
  have hC_mono : undelayedContractConst ψ T αbar (initMax x₀) ≤ C :=
    undelayedContractConst_mono hψ_cont hα.alphaBar_pos.le (initMax_nonneg x₀) hM
  have hd_tseq : ∀ n : ℕ, agentDiameter x (tseq n) ≤ C ^ n * agentDiameter x 0 := by
    intro n
    induction n with
    | zero => simp [hα.tseq_zero]
    | succ k ih =>
      have hstep := agentDiameter_tseq_succ_le_mul_of_isUndelayedSol hN hψ_pos hψ_bdd hψ_cont
        hα hx (n := k + 1) (Nat.succ_pos k)
      simp only [Nat.add_sub_cancel] at hstep
      calc agentDiameter x (tseq (k + 1))
        _ ≤ undelayedContractConst ψ T αbar (initMax x₀) * agentDiameter x (tseq k) := hstep
        _ ≤ C * agentDiameter x (tseq k) :=
          mul_le_mul_of_nonneg_right hC_mono (agentDiameter_nonneg x (tseq k))
        _ ≤ C * (C ^ k * agentDiameter x 0) :=
          mul_le_mul_of_nonneg_left ih hC_mem.1.le
        _ = C ^ (k + 1) * agentDiameter x 0 := by rw [pow_succ']; ring
  let n : ℕ := Nat.floor (t / T)
  have hn_le : (n : ℝ) * T ≤ t := by
    have hfl : (n : ℝ) ≤ t / T := Nat.floor_le (div_nonneg ht hα.T_pos.le)
    exact (le_div_iff₀ hα.T_pos).mp hfl
  have hlt_succ : t < ((n : ℝ) + 1) * T := by
    have hfl : t / T < (n : ℝ) + 1 := Nat.lt_floor_add_one (t / T)
    exact (div_lt_iff₀ hα.T_pos).mp hfl
  have htseq_le : tseq n ≤ t := (hα.tseq_le_mul n).trans hn_le
  have hdt_le : agentDiameter x t ≤ agentDiameter x (tseq n) := by
    refine agentDiameter_le (agentDiameter_nonneg x (tseq n)) fun i j ↦ ?_
    exact norm_sub_le_agentDiameter_of_isUndelayedSol hN hψ_pos hψ_bdd
      (fun s hs ↦ ⟨hα.nonneg hs, hα.le_one hs⟩) hx (hα.tseq_nonneg n) htseq_le htseq_le i j
  have hpow_eq : C ^ n = Real.exp (-((n : ℝ) * T * γ)) := by
    have hlog : -((n : ℝ) * T * γ) = (n : ℝ) * Real.log C := by
      dsimp only [γ, C]
      rw [undelayedExpDecayRate_def, Real.log_inv]
      field_simp [hα.T_pos.ne']
    rw [hlog, Real.exp_nat_mul, Real.exp_log hC_mem.1]
  have hexp_le : Real.exp (-((n : ℝ) * T * γ)) ≤ Real.exp (-(γ * (t - T))) := by
    rw [Real.exp_le_exp]
    nlinarith [hlt_succ, hγ_pos]
  calc agentDiameter x t
    _ ≤ agentDiameter x (tseq n) := hdt_le
    _ ≤ C ^ n * agentDiameter x 0 := hd_tseq n
    _ = Real.exp (-((n : ℝ) * T * γ)) * agentDiameter x 0 := by rw [hpow_eq]
    _ ≤ Real.exp (-(γ * (t - T))) * agentDiameter x 0 :=
      mul_le_mul_of_nonneg_right hexp_le (agentDiameter_nonneg x 0)
    _ = agentDiameter x 0 * Real.exp (-(γ * (t - T))) := mul_comm _ _

/-- Explicit exponential decay estimate `\eqref{estgennd}` for the undelayed Hegselmann-Krause
model with explicit decay rate `undelayedExpDecayRate ψ T αbar (initMax x₀)`. -/
theorem agentDiameter_le_exp_decay_of_isUndelayedSol {d N : ℕ} (hN : 2 ≤ N)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_cont : Continuous (Function.uncurry ψ))
    {α : ℝ → ℝ} {T : ℝ} {tseq : ℕ → ℝ} {αbar : ℝ}
    (hα : IsWFWeight α T tseq αbar)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : IsUndelayedSol ψ α x₀ x) {t : ℝ} (ht : 0 ≤ t) :
    agentDiameter x t ≤
      agentDiameter x 0 * Real.exp (-(undelayedExpDecayRate ψ T αbar (initMax x₀) * (t - T))) :=
  agentDiameter_le_exp_decay_of_ball hN hψ_pos hψ_bdd hψ_cont hα hx le_rfl ht

/-- Fixed-`N` Theorem `\ref{consnd}`: every solution to the undelayed Hegselmann-Krause model
satisfies `agentDiameter x t ≤ agentDiameter x 0 * exp (-(γ * (t - T)))` for some `γ > 0`. -/
theorem undelayed_exp_decay {d N : ℕ} (hN : 2 ≤ N)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_cont : Continuous (Function.uncurry ψ))
    {α : ℝ → ℝ} {T : ℝ} {tseq : ℕ → ℝ} {αbar : ℝ}
    (hα : IsWFWeight α T tseq αbar)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : IsUndelayedSol ψ α x₀ x) :
    ∃ γ > 0, ∀ t ≥ 0, agentDiameter x t ≤ agentDiameter x 0 * Real.exp (-(γ * (t - T))) :=
  ⟨undelayedExpDecayRate ψ T αbar (initMax x₀),
    undelayedExpDecayRate_pos hψ_pos hψ_bdd hψ_cont hα.T_pos hα.alphaBar_pos
      (alphaBar_le_of_isWFWeight hα) (initMax_nonneg x₀),
    fun _ ht ↦ agentDiameter_le_exp_decay_of_isUndelayedSol hN hψ_pos hψ_bdd hψ_cont hα hx ht⟩

/-- Uniform-in-`N` Theorem `\ref{consnd}`: for every initial radius bound `M ≥ 0`, there exists a
rate `γ > 0` independent of the number of agents `N ≥ 2` such that every solution with initial
norms `‖x₀ i‖ ≤ M` satisfies `agentDiameter x t ≤ agentDiameter x 0 * exp (-(γ * (t - T)))`. -/
theorem undelayed_exp_decay_uniform {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_cont : Continuous (Function.uncurry ψ))
    {α : ℝ → ℝ} {T : ℝ} {tseq : ℕ → ℝ} {αbar : ℝ}
    (hα : IsWFWeight α T tseq αbar) :
    ∀ M ≥ 0, ∃ γ > 0, ∀ N ≥ 2,
      ∀ (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)),
        (∀ i, ‖x₀ i‖ ≤ M) → IsUndelayedSol ψ α x₀ x →
        ∀ t ≥ 0, agentDiameter x t ≤ agentDiameter x 0 * Real.exp (-(γ * (t - T))) :=
  fun M hM ↦ ⟨undelayedExpDecayRate ψ T αbar M,
    undelayedExpDecayRate_pos hψ_pos hψ_bdd hψ_cont hα.T_pos hα.alphaBar_pos
      (alphaBar_le_of_isWFWeight hα) hM,
    fun _ hN x₀ x hx₀ hx _ ht ↦
      agentDiameter_le_exp_decay_of_ball (x₀ := x₀) (x := x) hN hψ_pos hψ_bdd hψ_cont hα hx
        (initMax_le hM hx₀) ht⟩

/-- Asymptotic consensus (Definition `\ref{consensus}`) for every solution of the undelayed
Hegselmann-Krause model under `(WF)`. -/
theorem convergesToConsensus_of_isUndelayedSol {d N : ℕ} (hN : 2 ≤ N)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_cont : Continuous (Function.uncurry ψ))
    {α : ℝ → ℝ} {T : ℝ} {tseq : ℕ → ℝ} {αbar : ℝ}
    (hα : IsWFWeight α T tseq αbar)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : IsUndelayedSol ψ α x₀ x) : ConvergesToConsensus x := by
  obtain ⟨γ, hγ, hdec⟩ := undelayed_exp_decay hN hψ_pos hψ_bdd hψ_cont hα hx
  exact convergesToConsensus_of_exp_decay hγ hdec

end ConsensusTheorem

section NondegenerateWitness

private lemma lipschitz_inv_one_add_norm_smul {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] (w₁ w₂ : H) :
    ‖(1 + ‖w₁‖)⁻¹ • w₁ - (1 + ‖w₂‖)⁻¹ • w₂‖ ≤ 2 * ‖w₁ - w₂‖ := by
  have h1 : 0 < 1 + ‖w₁‖ := by positivity
  have h2 : 0 < 1 + ‖w₂‖ := by positivity
  have hsplit : (1 + ‖w₁‖)⁻¹ • w₁ - (1 + ‖w₂‖)⁻¹ • w₂ =
      (1 + ‖w₁‖)⁻¹ • (w₁ - w₂) + ((1 + ‖w₁‖)⁻¹ - (1 + ‖w₂‖)⁻¹) • w₂ := by
    rw [smul_sub, sub_smul]
    abel
  have hdiff : (1 + ‖w₁‖)⁻¹ - (1 + ‖w₂‖)⁻¹ = (‖w₂‖ - ‖w₁‖) / ((1 + ‖w₁‖) * (1 + ‖w₂‖)) := by
    field_simp
    ring
  have hterm1 : ‖(1 + ‖w₁‖)⁻¹ • (w₁ - w₂)‖ ≤ ‖w₁ - w₂‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1.le)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (inv_le_one_of_one_le₀ (by linarith [norm_nonneg w₁]))
  have hterm2 : ‖((1 + ‖w₁‖)⁻¹ - (1 + ‖w₂‖)⁻¹) • w₂‖ ≤ ‖w₁ - w₂‖ := by
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_div,
      abs_of_pos (mul_pos h1 h2)]
    have habs : |‖w₂‖ - ‖w₁‖| ≤ ‖w₁ - w₂‖ := by
      rw [← norm_sub_rev w₂ w₁]
      exact abs_norm_sub_norm_le w₂ w₁
    have hfrac : ‖w₂‖ / ((1 + ‖w₁‖) * (1 + ‖w₂‖)) ≤ 1 := by
      rw [div_le_one (mul_pos h1 h2)]
      nlinarith [norm_nonneg w₁, norm_nonneg w₂]
    calc |‖w₂‖ - ‖w₁‖| / ((1 + ‖w₁‖) * (1 + ‖w₂‖)) * ‖w₂‖
      _ = |‖w₂‖ - ‖w₁‖| * (‖w₂‖ / ((1 + ‖w₁‖) * (1 + ‖w₂‖))) := by ring
      _ ≤ ‖w₁ - w₂‖ * 1 :=
        mul_le_mul habs hfrac (div_nonneg (norm_nonneg _) (mul_pos h1 h2).le) (norm_nonneg _)
      _ = ‖w₁ - w₂‖ := mul_one _
  calc ‖(1 + ‖w₁‖)⁻¹ • w₁ - (1 + ‖w₂‖)⁻¹ • w₂‖
    _ ≤ ‖(1 + ‖w₁‖)⁻¹ • (w₁ - w₂)‖ + ‖((1 + ‖w₁‖)⁻¹ - (1 + ‖w₂‖)⁻¹) • w₂‖ := by
      rw [hsplit]; exact norm_add_le _ _
    _ ≤ ‖w₁ - w₂‖ + ‖w₁ - w₂‖ := add_le_add hterm1 hterm2
    _ = 2 * ‖w₁ - w₂‖ := by ring

private lemma witness_isWFWeight :
    IsWFWeight (fun t ↦ (1 + Real.cos (Real.pi * t)) / 2) 2 (fun n ↦ 2 * (n : ℝ)) 1 := by
  let α : ℝ → ℝ := fun t ↦ (1 + Real.cos (Real.pi * t)) / 2
  let tseq : ℕ → ℝ := fun n ↦ 2 * (n : ℝ)
  rw [isWFWeight_iff]
  refine ⟨Continuous.continuousOn (by fun_prop), fun t _ ↦ ⟨?_, ?_⟩, by norm_num, by norm_num,
    by simp, ?_, fun n ↦ by positivity, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · linarith [Real.neg_one_le_cos (Real.pi * t)]
  · linarith [Real.cos_le_one (Real.pi * t)]
  · simpa [tseq, Function.comp_def] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  · have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn, Nat.cast_one]
    rw [hcast]
    linarith
  · have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn, Nat.cast_one]
    have hsplit : ∫ t in tseq (n - 1)..tseq n, α t =
        (∫ _t in tseq (n - 1)..tseq n, (1 / 2 : ℝ)) +
          (1 / 2 : ℝ) * ∫ t in tseq (n - 1)..tseq n, Real.cos (Real.pi * t) := by
      have hint1 : IntervalIntegrable (fun _ ↦ (1 / 2 : ℝ)) volume (tseq (n - 1)) (tseq n) :=
        intervalIntegrable_const
      have hint2 : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * Real.cos (Real.pi * t)) volume
          (tseq (n - 1)) (tseq n) :=
        (Continuous.continuousOn (by fun_prop)).intervalIntegrable
      have hcongr : ∫ t in tseq (n - 1)..tseq n, α t =
          ∫ t in tseq (n - 1)..tseq n, ((1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos (Real.pi * t)) :=
        intervalIntegral.integral_congr fun t _ ↦ by ring
      rw [hcongr, intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul]
    have hcos_int : ∫ t in tseq (n - 1)..tseq n, Real.cos (Real.pi * t) = 0 := by
      have hF : ∀ t ∈ uIcc (tseq (n - 1)) (tseq n),
          HasDerivAt (fun s ↦ Real.pi⁻¹ * Real.sin (Real.pi * s)) (Real.cos (Real.pi * t)) t :=
        fun t _ ↦ by
          have hd : HasDerivAt (fun s ↦ Real.pi * s) Real.pi t := by
            simpa using (hasDerivAt_id t).const_mul Real.pi
          convert hd.sin.const_mul Real.pi⁻¹ using 1
          rw [mul_comm (Real.cos _), ← mul_assoc, inv_mul_cancel₀ Real.pi_ne_zero, one_mul]
      have hint : IntervalIntegrable (fun t ↦ Real.cos (Real.pi * t)) volume
          (tseq (n - 1)) (tseq n) :=
        (Continuous.continuousOn (by fun_prop)).intervalIntegrable
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
      have hsin_n : Real.sin (Real.pi * tseq n) = 0 := by
        dsimp only [tseq]
        rw [show Real.pi * (2 * (n : ℝ)) = ((2 * n : ℕ) : ℝ) * Real.pi by push_cast; ring]
        exact Real.sin_nat_mul_pi (2 * n)
      have hsin_prev : Real.sin (Real.pi * tseq (n - 1)) = 0 := by
        dsimp only [tseq]
        rw [show Real.pi * (2 * ((n - 1 : ℕ) : ℝ)) = ((2 * (n - 1) : ℕ) : ℝ) * Real.pi by
          push_cast; ring]
        exact Real.sin_nat_mul_pi (2 * (n - 1))
      rw [hsin_n, hsin_prev, mul_zero, sub_self]
    rw [hsplit, hcos_int, mul_zero, add_zero, intervalIntegral.integral_const, smul_eq_mul]
    dsimp only [tseq]
    rw [hcast]
    linarith

private noncomputable def witnessVecField
    (p : ℝ × (Fin 3 → EuclideanSpace ℝ (Fin 2))) :
    ℝ × (Fin 3 → EuclideanSpace ℝ (Fin 2)) :=
  let α : ℝ → ℝ := fun t ↦ (1 + Real.cos (Real.pi * t)) / 2
  (1, fun i ↦ ((3 : ℝ) - 1)⁻¹ •
    (α p.1 • ∑ j : Fin 3, (1 + ‖p.2 j - p.2 i‖)⁻¹ • (p.2 j - p.2 i)))

private lemma lipschitzWith_witnessVecField : LipschitzWith 9 witnessVecField := by
  let α : ℝ → ℝ := fun t ↦ (1 + Real.cos (Real.pi * t)) / 2
  let E := Fin 3 → EuclideanSpace ℝ (Fin 2)
  let S : E → Fin 3 → EuclideanSpace ℝ (Fin 2) := fun u i ↦
    ∑ j : Fin 3, (1 + ‖u j - u i‖)⁻¹ • (u j - u i)
  have hS_bound : ∀ u i, ‖S u i‖ ≤ 3 := fun u i ↦ by
    calc ‖∑ j : Fin 3, (1 + ‖u j - u i‖)⁻¹ • (u j - u i)‖
      _ ≤ ∑ j : Fin 3, ‖(1 + ‖u j - u i‖)⁻¹ • (u j - u i)‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin 3, (1 : ℝ) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hpos : 0 < 1 + ‖u j - u i‖ := by positivity
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_le_one₀ hpos]
        linarith
      _ = 3 := by simp
  have hS_lip : ∀ u₁ u₂ i, ‖S u₁ i - S u₂ i‖ ≤ 12 * ‖u₁ - u₂‖ := fun u₁ u₂ i ↦ by
    dsimp only [S]
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ j : Fin 3,
        ‖(1 + ‖u₁ j - u₁ i‖)⁻¹ • (u₁ j - u₁ i) - (1 + ‖u₂ j - u₂ i‖)⁻¹ • (u₂ j - u₂ i)‖ ≤
          4 * ‖u₁ - u₂‖ := fun j ↦ by
      have h1 := lipschitz_inv_one_add_norm_smul (u₁ j - u₁ i) (u₂ j - u₂ i)
      have h2 : ‖(u₁ j - u₁ i) - (u₂ j - u₂ i)‖ ≤ 2 * ‖u₁ - u₂‖ := by
        rw [show (u₁ j - u₁ i) - (u₂ j - u₂ i) = (u₁ j - u₂ j) - (u₁ i - u₂ i) by abel]
        calc ‖(u₁ j - u₂ j) - (u₁ i - u₂ i)‖
          _ ≤ ‖u₁ j - u₂ j‖ + ‖u₁ i - u₂ i‖ := norm_sub_le _ _
          _ ≤ ‖u₁ - u₂‖ + ‖u₁ - u₂‖ :=
            add_le_add (norm_le_pi_norm (u₁ - u₂) j) (norm_le_pi_norm (u₁ - u₂) i)
          _ = 2 * ‖u₁ - u₂‖ := by ring
      linarith
    calc ‖∑ j : Fin 3,
          ((1 + ‖u₁ j - u₁ i‖)⁻¹ • (u₁ j - u₁ i) - (1 + ‖u₂ j - u₂ i‖)⁻¹ • (u₂ j - u₂ i))‖
      _ ≤ ∑ j : Fin 3,
          ‖(1 + ‖u₁ j - u₁ i‖)⁻¹ • (u₁ j - u₁ i) - (1 + ‖u₂ j - u₂ i‖)⁻¹ • (u₂ j - u₂ i)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _j : Fin 3, 4 * ‖u₁ - u₂‖ := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = 12 * ‖u₁ - u₂‖ := by simp; ring
  have hα_lip : ∀ t₁ t₂ : ℝ, |α t₁ - α t₂| ≤ 2 * |t₁ - t₂| := fun t₁ t₂ ↦ by
    have hdiff : α t₁ - α t₂ = (Real.cos (Real.pi * t₁) - Real.cos (Real.pi * t₂)) / 2 := by
      dsimp only [α]; ring
    have hcos : |Real.cos (Real.pi * t₁) - Real.cos (Real.pi * t₂)| ≤
        |Real.pi * t₁ - Real.pi * t₂| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul (Real.pi * t₁) (Real.pi * t₂)
    rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hpi : |Real.pi * t₁ - Real.pi * t₂| = Real.pi * |t₁ - t₂| := by
      rw [← mul_sub, abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_lt_four, abs_nonneg (t₁ - t₂)]
  refine LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ ?_
  rw [Prod.dist_eq, max_le_iff]
  refine ⟨by simp [witnessVecField], ?_⟩
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have hsplit : (witnessVecField p₁).2 i - (witnessVecField p₂).2 i =
      ((3 : ℝ) - 1)⁻¹ • ((α p₁.1 - α p₂.1) • S p₁.2 i + α p₂.1 • (S p₁.2 i - S p₂.2 i)) := by
    dsimp only [witnessVecField, S, α]
    rw [← smul_sub]
    congr 1
    rw [sub_smul, smul_sub]
    abel
  have hα_abs : |α p₂.1| ≤ 1 := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · dsimp only [α]; linarith [Real.neg_one_le_cos (Real.pi * p₂.1)]
    · dsimp only [α]; linarith [Real.cos_le_one (Real.pi * p₂.1)]
  have hfst : |p₁.1 - p₂.1| ≤ dist p₁ p₂ := by
    rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _
  have hsnd : ‖p₁.2 - p₂.2‖ ≤ dist p₁ p₂ := by
    rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_right _ _
  have hbound1 : ‖(α p₁.1 - α p₂.1) • S p₁.2 i‖ ≤ 6 * dist p₁ p₂ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |α p₁.1 - α p₂.1| * ‖S p₁.2 i‖
      _ ≤ (2 * |p₁.1 - p₂.1|) * 3 :=
        mul_le_mul (hα_lip p₁.1 p₂.1) (hS_bound p₁.2 i) (norm_nonneg _) (by positivity)
      _ ≤ (2 * dist p₁ p₂) * 3 := by gcongr
      _ = 6 * dist p₁ p₂ := by ring
  have hbound2 : ‖α p₂.1 • (S p₁.2 i - S p₂.2 i)‖ ≤ 12 * dist p₁ p₂ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |α p₂.1| * ‖S p₁.2 i - S p₂.2 i‖
      _ ≤ 1 * (12 * ‖p₁.2 - p₂.2‖) :=
        mul_le_mul hα_abs (hS_lip p₁.2 p₂.2 i) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (12 * dist p₁ p₂) := by gcongr
      _ = 12 * dist p₁ p₂ := by ring
  rw [Pi.sub_apply, hsplit, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hadd := (norm_add_le _ _).trans (add_le_add hbound1 hbound2)
  have hcoe : ((9 : ℝ≥0) : ℝ) = 9 := by norm_num
  rw [hcoe]
  linarith

/-- Non-degenerate witness on `d = 2, N = 3`: the influence kernel `ψ(y, z) = (1 + ‖y - z‖)⁻¹`,
periodic on-off weight `α(t) = (1 + cos(π t)) / 2` (`IsWFWeight α 2 (fun n ↦ 2 * n) 1`), and
non-collinear triangle initial configuration possess a global classical solution `x` with strictly
positive initial diameter `0 < agentDiameter x 0` that converges exponentially to consensus. -/
theorem exists_nondegenerate_isUndelayedSol :
    ∃ (ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (α : ℝ → ℝ) (T αbar : ℝ) (tseq : ℕ → ℝ)
      (x₀ : Fin 3 → EuclideanSpace ℝ (Fin 2))
      (x : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2)),
      (∀ y z, 0 < ψ y z) ∧ (∃ K, ∀ y z, ψ y z ≤ K) ∧
        Continuous (Function.uncurry ψ) ∧
        IsWFWeight α T tseq αbar ∧
        0 < agentDiameter x 0 ∧
        IsUndelayedSol ψ α x₀ x ∧
        ConvergesToConsensus x := by
  let ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun y z ↦ (1 + ‖y - z‖)⁻¹
  let α : ℝ → ℝ := fun t ↦ (1 + Real.cos (Real.pi * t)) / 2
  let tseq : ℕ → ℝ := fun n ↦ 2 * (n : ℝ)
  let x₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦ match i with
    | 0 => 0
    | 1 => EuclideanSpace.single 0 (1 : ℝ)
    | 2 => EuclideanSpace.single 1 (1 : ℝ)
  have hψ_pos : ∀ y z, 0 < ψ y z := fun y z ↦ by
    dsimp only [ψ]
    positivity
  have hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K := ⟨1, fun y z ↦ by
    dsimp only [ψ]
    exact inv_le_one_of_one_le₀ (by linarith [norm_nonneg (y - z)])⟩
  have hψ_cont : Continuous (Function.uncurry ψ) := by
    refine Continuous.inv₀ (by fun_prop) fun p ↦ ?_
    linarith [norm_nonneg (p.1 - p.2)]
  have hα : IsWFWeight α 2 tseq 1 := witness_isWFWeight
  let E := Fin 3 → EuclideanSpace ℝ (Fin 2)
  let γ : ℝ → ℝ × E := ODE.globalSolution witnessVecField lipschitzWith_witnessVecField (0, x₀)
  have hγ_cont : Continuous γ :=
    ODE.continuous_globalSolution_apply witnessVecField lipschitzWith_witnessVecField (0, x₀)
  have hγ_zero : γ 0 = (0, x₀) :=
    ODE.globalSolution_zero witnessVecField lipschitzWith_witnessVecField (0, x₀)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (witnessVecField (γ t)) t :=
    ODE.hasDerivAt_globalSolution witnessVecField lipschitzWith_witnessVecField (0, x₀)
  have hfst_eq : ∀ t : ℝ, (γ t).1 = t := fun t ↦ by
    change (ContinuousLinearMap.fst ℝ ℝ E) (γ t) = t
    dsimp only [γ]
    have hint : IntervalIntegrable
        (fun s ↦ witnessVecField
          (ODE.globalSolution witnessVecField lipschitzWith_witnessVecField (0, x₀) s))
        volume 0 t :=
      (lipschitzWith_witnessVecField.continuous.comp hγ_cont).intervalIntegrable 0 t
    rw [ODE.globalSolution_eq_integral, map_add,
      ← (ContinuousLinearMap.fst ℝ ℝ E).intervalIntegral_comp_comm hint]
    simp [witnessVecField]
  let x : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2) := fun i t ↦ (γ t).2 i
  have hx : IsUndelayedSol ψ α x₀ x := by
    rw [isUndelayedSol_iff]
    refine ⟨fun i ↦ by simp [x, hγ_zero],
      fun i ↦ ((continuous_apply i).comp hγ_cont.snd).continuousOn, fun i t _ ↦ ?_⟩
    have hpi := hasDerivAt_pi.mp (hγ_deriv t).snd i
    refine hpi.congr_deriv ?_
    dsimp only [witnessVecField, ψ]
    rw [hfst_eq t, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [norm_sub_rev ((γ t).2 i) ((γ t).2 j), mul_smul]
  have hdiam0 : 0 < agentDiameter x 0 := by
    have h10 : ‖x 1 0 - x 0 0‖ = 1 := by
      rw [hx.init 1, hx.init 0, sub_zero]
      exact (PiLp.norm_single 2 (fun _ : Fin 2 ↦ ℝ) 0 (1 : ℝ)).trans (by norm_num)
    have hle := norm_sub_le_agentDiameter x 0 1 0
    linarith
  exact ⟨ψ, α, 2, 1, tseq, x₀, x, hψ_pos, hψ_bdd, hψ_cont, hα, hdiam0, hx,
    convergesToConsensus_of_isUndelayedSol (by norm_num) hψ_pos hψ_bdd hψ_cont hα hx⟩

end NondegenerateWitness

end Papers.arxiv_2306_07658
