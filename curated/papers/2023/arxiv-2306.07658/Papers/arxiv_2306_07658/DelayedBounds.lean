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

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2306_07658.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Envelope Preservation and Grönwall Bounds for the Delayed Hegselmann-Krause Model

Formalization of the scalar projection envelope (`Lemma \ref{L1}`), uniform trajectory bounds
(`Lemma \ref{L3}`, `Remark \ref{R1}`), and Grönwall comparison inequalities (`\eqref{4gen}`,
`\eqref{n+1gen}`) from Section 3 of Continelli and Pignotti, *Convergence to consensus results for
Hegselmann-Krause type models with attractive-lacking interaction* (`arXiv:2306.07658v1`).

## Main declarations

* History norms and inner-product envelopes: `Papers.«arxiv-2306.07658».initHistoryMax`,
  `Papers.«arxiv-2306.07658».maxInnerHistory`, `Papers.«arxiv-2306.07658».minInnerHistory`,
  `Papers.«arxiv-2306.07658».minInnerHistory_le_maxInnerHistory`,
  `Papers.«arxiv-2306.07658».maxInnerHistory_sub_minInnerHistory_le_historyDiameter`.
* Envelope preservation (`\ref{L1}`, `\eqref{scalpr}`) and uniform bounds (`\eqref{distgen}`,
  `\eqref{dx}`, `\eqref{decgen}`, `\ref{L3}`, `\ref{R1}`):
  `Papers.«arxiv-2306.07658».inner_bounds_of_isDelayedSol`,
  `Papers.«arxiv-2306.07658».norm_sub_le_historyDiameter_of_isDelayedSol`,
  `Papers.«arxiv-2306.07658».norm_sub_le_historyDiameter_zero_of_isDelayedSol`,
  `Papers.«arxiv-2306.07658».historyDiameter_tseq_succ_le`,
  `Papers.«arxiv-2306.07658».norm_le_initHistoryMax_of_isDelayedSol`,
  `Papers.«arxiv-2306.07658».psiMinOnBall_le_of_isDelayedSol`.
* Grönwall comparison (`\eqref{4gen}`) and repaired one-step diameter bound (`\eqref{n+1gen}`):
  `Papers.«arxiv-2306.07658».inner_sub_le_of_isDelayedSol`,
  `Papers.«arxiv-2306.07658».historyDiameter_tseq_succ_le_weighted_sum`.

## Source correspondence

* Section 3 (`\eqref{onoff}`–`\eqref{n+1gen}`, Lemma `\ref{L1}`, Lemma `\ref{L3}`,
  Remark `\ref{R1}`) in `main.tex` (`arXiv:2306.07658v1`).

## Implementation notes

* `\eqref{n+1gen}` requires `τ ≤ t_{n+1} - t_n` so `s, t ∈ [t_{n+1} - τ, t_{n+1}]` satisfy
  `s, t ≥ t_n`; `historyDiameter_tseq_succ_le_weighted_sum` states this hypothesis explicitly.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2306_07658

section HistoryBounds

private lemma continuousOn_fin_prod_Icc {E : Type*} [TopologicalSpace E] {N : ℕ}
    {x : Fin N → ℝ → E} {a b : ℝ} (hx : ∀ i, ContinuousOn (x i) (Icc a b)) :
    ContinuousOn (fun p : Fin N × ℝ ↦ x p.1 p.2) (univ ×ˢ Icc a b) := by
  intro ⟨i, s⟩ hs
  have hcont : ContinuousWithinAt (fun p : Fin N × ℝ ↦ x i p.2) (univ ×ˢ Icc a b) (i, s) :=
    (hx i s hs.2).comp continuousWithinAt_snd fun _ hq ↦ hq.2
  refine hcont.congr_of_eventuallyEq ?_ rfl
  have hev : Prod.fst ⁻¹' ({i} : Set (Fin N)) ∈ 𝓝[univ ×ˢ Icc a b] (i, s) :=
    nhdsWithin_le_nhds (continuousAt_fst.preimage_mem_nhds ((isOpen_discrete _).mem_nhds rfl))
  filter_upwards [hev] with q hq
  simp only [mem_preimage, mem_singleton_iff] at hq
  simp [hq]

/-- Initial history maximum norm `M̃⁰ = max_{i, s ∈ [-τ, 0]} ‖x_i⁰(s)‖`. -/
noncomputable def initHistoryMax {d N : ℕ}
    (x₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (τ : ℝ) : ℝ :=
  sSup ((fun p : Fin N × ℝ ↦ ‖x₀ p.1 p.2‖) '' (univ ×ˢ Icc (-τ) 0))

/-- Definitional unfolding of `Papers.«arxiv-2306.07658».initHistoryMax`. -/
lemma initHistoryMax_def {d N : ℕ} (x₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    initHistoryMax x₀ τ =
      sSup ((fun p : Fin N × ℝ ↦ ‖x₀ p.1 p.2‖) '' (univ ×ˢ Icc (-τ) 0)) := rfl

/-- Nonnegativity of `Papers.«arxiv-2306.07658».initHistoryMax`. -/
theorem initHistoryMax_nonneg {d N : ℕ}
    (x₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (τ : ℝ) : 0 ≤ initHistoryMax x₀ τ :=
  Real.sSup_nonneg <| forall_mem_image.2 fun _ _ ↦ norm_nonneg _

/-- Pointwise bound `‖x₀ i s‖ ≤ initHistoryMax x₀ τ` on `[-τ, 0]`. -/
theorem norm_le_initHistoryMax {d N : ℕ}
    {x₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {τ : ℝ}
    (hx₀ : ∀ i, ContinuousOn (x₀ i) (Icc (-τ) 0)) (i : Fin N) {s : ℝ} (hs : s ∈ Icc (-τ) 0) :
    ‖x₀ i s‖ ≤ initHistoryMax x₀ τ := by
  have hcomp := (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
    (continuousOn_fin_prod_Icc hx₀).norm
  exact le_csSup hcomp.bddAbove ⟨(i, s), ⟨mem_univ i, hs⟩, rfl⟩

/-- Upper bound `initHistoryMax x₀ τ ≤ M` from pointwise bounds on `[-τ, 0]` when `0 ≤ M`. -/
theorem initHistoryMax_le {d N : ℕ}
    {x₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {τ M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i : Fin N, ∀ s ∈ Icc (-τ) 0, ‖x₀ i s‖ ≤ M) : initHistoryMax x₀ τ ≤ M :=
  Real.sSup_le (forall_mem_image.2 fun p hp ↦ h p.1 p.2 hp.2) hM

/-- Specialization of `initHistoryMax` at zero delay `τ = 0`. -/
@[simp, grind =] theorem initHistoryMax_zero_delay {d N : ℕ}
    (x₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    initHistoryMax x₀ 0 = sSup ((fun i : Fin N ↦ ‖x₀ i 0‖) '' univ) := by
  simp only [initHistoryMax, neg_zero, Icc_self]
  refine congrArg sSup (Set.ext fun r ↦ ?_)
  simp only [mem_image, mem_prod, mem_univ, true_and, mem_singleton_iff, Prod.exists]
  exact ⟨fun ⟨i, _, hs, hr⟩ ↦ ⟨i, hs ▸ hr⟩, fun ⟨i, hr⟩ ↦ ⟨i, 0, rfl, hr⟩⟩

/-- Maximum scalar projection `max_{i, s ∈ [S - τ, S]} ⟪x_i(s), v⟫` over `[S - τ, S]`. -/
noncomputable def maxInnerHistory {d N : ℕ}
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (S τ : ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup ((fun p : Fin N × ℝ ↦ ⟪x p.1 p.2, v⟫) '' (univ ×ˢ Icc (S - τ) S))

/-- Definitional unfolding of `Papers.«arxiv-2306.07658».maxInnerHistory`. -/
lemma maxInnerHistory_def {d N : ℕ}
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (S τ : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    maxInnerHistory x S τ v =
      sSup ((fun p : Fin N × ℝ ↦ ⟪x p.1 p.2, v⟫) '' (univ ×ˢ Icc (S - τ) S)) := rfl

/-- Minimum scalar projection `min_{i, s ∈ [S - τ, S]} ⟪x_i(s), v⟫` over `[S - τ, S]`. -/
noncomputable def minInnerHistory {d N : ℕ}
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (S τ : ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf ((fun p : Fin N × ℝ ↦ ⟪x p.1 p.2, v⟫) '' (univ ×ˢ Icc (S - τ) S))

/-- Definitional unfolding of `Papers.«arxiv-2306.07658».minInnerHistory`. -/
lemma minInnerHistory_def {d N : ℕ}
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (S τ : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    minInnerHistory x S τ v =
      sInf ((fun p : Fin N × ℝ ↦ ⟪x p.1 p.2, v⟫) '' (univ ×ˢ Icc (S - τ) S)) := rfl

/-- Negating the direction flips `maxInnerHistory` into `-minInnerHistory`. -/
lemma maxInnerHistory_neg {d N : ℕ}
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (S τ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    maxInnerHistory x S τ (-v) = -minInnerHistory x S τ v := by
  rw [maxInnerHistory, minInnerHistory, Real.sInf_def, neg_neg]
  refine congrArg sSup (Set.ext fun r ↦ ?_)
  simp only [mem_image, Set.mem_neg, Prod.exists, inner_neg_right]
  exact ⟨fun ⟨i, s, hs, hr⟩ ↦ ⟨i, s, hs, by linarith⟩,
    fun ⟨i, s, hs, hr⟩ ↦ ⟨i, s, hs, by linarith⟩⟩

/-- Upper bound `⟪x i s, v⟫ ≤ maxInnerHistory x S τ v` for `s ∈ [S - τ, S]`. -/
theorem inner_le_maxInnerHistory {d N : ℕ}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {S τ : ℝ}
    (hx : ∀ i, ContinuousOn (x i) (Icc (S - τ) S)) (v : EuclideanSpace ℝ (Fin d))
    (i : Fin N) {s : ℝ} (hs : s ∈ Icc (S - τ) S) :
    ⟪x i s, v⟫ ≤ maxInnerHistory x S τ v := by
  have hcont : ContinuousOn (fun p : Fin N × ℝ ↦ ⟪x p.1 p.2, v⟫) (univ ×ˢ Icc (S - τ) S) :=
    (continuousOn_fin_prod_Icc hx).inner continuousOn_const
  have hcomp := (isCompact_univ.prod isCompact_Icc).image_of_continuousOn hcont
  exact le_csSup hcomp.bddAbove ⟨(i, s), ⟨mem_univ i, hs⟩, rfl⟩

/-- Lower bound `minInnerHistory x S τ v ≤ ⟪x i s, v⟫` for `s ∈ [S - τ, S]`. -/
theorem minInnerHistory_le_inner {d N : ℕ}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {S τ : ℝ}
    (hx : ∀ i, ContinuousOn (x i) (Icc (S - τ) S)) (v : EuclideanSpace ℝ (Fin d))
    (i : Fin N) {s : ℝ} (hs : s ∈ Icc (S - τ) S) :
    minInnerHistory x S τ v ≤ ⟪x i s, v⟫ := by
  have hle := inner_le_maxInnerHistory hx (-v) i hs
  rw [maxInnerHistory_neg, inner_neg_right] at hle
  linarith

/-- Ordering `minInnerHistory x S τ v ≤ maxInnerHistory x S τ v` for `1 ≤ N` and `0 ≤ τ`. -/
theorem minInnerHistory_le_maxInnerHistory {d N : ℕ} (hN : 1 ≤ N)
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {S τ : ℝ} (hτ : 0 ≤ τ)
    (hx : ∀ i, ContinuousOn (x i) (Icc (S - τ) S)) (v : EuclideanSpace ℝ (Fin d)) :
    minInnerHistory x S τ v ≤ maxInnerHistory x S τ v := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  let i₀ := Classical.arbitrary (Fin N)
  have hS : S ∈ Icc (S - τ) S := ⟨sub_le_self S hτ, le_rfl⟩
  exact (minInnerHistory_le_inner hx v i₀ hS).trans (inner_le_maxInnerHistory hx v i₀ hS)

/-- Oscillation bound `maxInnerHistory x S τ v - minInnerHistory x S τ v ≤ historyDiameter x S τ`
for `1 ≤ N`, `0 ≤ τ`, and `‖v‖ ≤ 1`. -/
theorem maxInnerHistory_sub_minInnerHistory_le_historyDiameter {d N : ℕ} (hN : 1 ≤ N)
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {S τ : ℝ} (hτ : 0 ≤ τ)
    (hx : ∀ i, ContinuousOn (x i) (Icc (S - τ) S)) {v : EuclideanSpace ℝ (Fin d)}
    (hv : ‖v‖ ≤ 1) :
    maxInnerHistory x S τ v - minInnerHistory x S τ v ≤ historyDiameter x S τ := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  let i₀ := Classical.arbitrary (Fin N)
  have hne : ((fun p : Fin N × ℝ ↦ ⟪x p.1 p.2, v⟫) '' (univ ×ˢ Icc (S - τ) S)).Nonempty :=
    ⟨⟪x i₀ S, v⟫, (i₀, S), ⟨mem_univ i₀, sub_le_self S hτ, le_rfl⟩, rfl⟩
  rw [sub_le_iff_le_add]
  refine csSup_le hne ?_
  rintro _ ⟨⟨i, s⟩, ⟨_, hs⟩, rfl⟩
  dsimp only
  rw [← sub_le_iff_le_add']
  refine le_csInf hne ?_
  rintro _ ⟨⟨j, r⟩, ⟨_, hr⟩, rfl⟩
  have hcs : ⟪x i s - x j r, v⟫ ≤ ‖x i s - x j r‖ * ‖v‖ := real_inner_le_norm _ _
  have hmul : ‖x i s - x j r‖ * ‖v‖ ≤ historyDiameter x S τ :=
    (mul_le_mul_of_nonneg_right (norm_sub_le_historyDiameter hx hs hr) (norm_nonneg v)).trans
      (mul_le_of_le_one_right (historyDiameter_nonneg x S τ) hv)
  rw [inner_sub_left] at hcs
  linarith

end HistoryBounds

section EnvelopeAndDiameters

/-- Derivative of the scalar projection `⟪x i s, v⟫` along a delayed solution. -/
lemma inner_hasDerivAt_of_isDelayedSol {d N : ℕ} {τ : ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {α : ℝ → ℝ} {x₀ x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : IsDelayedSol τ ψ α x₀ x) (v : EuclideanSpace ℝ (Fin d)) (i : Fin N)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ ⟪x i s, v⟫)
      (((N : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.univ.erase i,
        α t * ψ (x i t) (x j (t - τ)) * ⟪x j (t - τ) - x i t, v⟫) t := by
  refine ((hx.hasDerivAt i ht).inner ℝ (hasDerivAt_const t v)).congr_deriv ?_
  simp only [inner_zero_right, zero_add, real_inner_smul_left, sum_inner, mul_assoc]

private lemma inner_deriv_le_of_upper {d N : ℕ} (hN : 2 ≤ N) {τ : ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    {α : ℝ → ℝ} (hα_range : ∀ r ∈ Ici 0, α r ∈ Icc 0 1)
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (v : EuclideanSpace ℝ (Fin d))
    (i : Fin N) {t M : ℝ} (ht : 0 ≤ t) (hi : ⟪x i t, v⟫ ≤ M)
    (hj : ∀ j, ⟪x j (t - τ), v⟫ ≤ M) :
    ((N : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.univ.erase i,
        α t * ψ (x i t) (x j (t - τ)) * ⟪x j (t - τ) - x i t, v⟫ ≤
      influenceSupNorm ψ * (M - ⟪x i t, v⟫) := by
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have h2N : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hterm : ∀ j ∈ Finset.univ.erase i,
      α t * ψ (x i t) (x j (t - τ)) * ⟪x j (t - τ) - x i t, v⟫ ≤
        influenceSupNorm ψ * (M - ⟪x i t, v⟫) := fun j _ ↦ by
    have hα_mem := hα_range t ht
    have hcoeff_nonneg : 0 ≤ α t * ψ (x i t) (x j (t - τ)) := mul_nonneg hα_mem.1 (hψ_pos _ _).le
    have hcoeff_le : α t * ψ (x i t) (x j (t - τ)) ≤ influenceSupNorm ψ :=
      (mul_le_of_le_one_left (hψ_pos _ _).le hα_mem.2).trans
        (psi_le_influenceSupNorm hψ_bdd _ _)
    have hdiff_le : ⟪x j (t - τ) - x i t, v⟫ ≤ M - ⟪x i t, v⟫ := by
      rw [inner_sub_left]; linarith [hj j]
    exact (mul_le_mul_of_nonneg_left hdiff_le hcoeff_nonneg).trans
      (mul_le_mul_of_nonneg_right hcoeff_le (by linarith))
  have hsum : ∑ j ∈ Finset.univ.erase i,
        α t * ψ (x i t) (x j (t - τ)) * ⟪x j (t - τ) - x i t, v⟫ ≤
      ((N : ℝ) - 1) * (influenceSupNorm ψ * (M - ⟪x i t, v⟫)) := by
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  calc ((N : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.univ.erase i,
        α t * ψ (x i t) (x j (t - τ)) * ⟪x j (t - τ) - x i t, v⟫
    _ ≤ ((N : ℝ) - 1)⁻¹ * (((N : ℝ) - 1) * (influenceSupNorm ψ * (M - ⟪x i t, v⟫))) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN1_pos.le)
    _ = influenceSupNorm ψ * (M - ⟪x i t, v⟫) := by
        rw [← mul_assoc, inv_mul_cancel₀ hN1_pos.ne', one_mul]

private lemma inner_le_maxInnerHistory_of_isDelayedSol {d N : ℕ} (hN : 2 ≤ N) {τ : ℝ}
    (hτ : 0 ≤ τ) {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    {α : ℝ → ℝ} (hα_range : ∀ t ∈ Ici 0, α t ∈ Icc 0 1)
    {x₀ x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsDelayedSol τ ψ α x₀ x)
    {S : ℝ} (hS : 0 ≤ S) (v : EuclideanSpace ℝ (Fin d)) :
    ∀ i, ∀ t ≥ S - τ, ⟪x i t, v⟫ ≤ maxInnerHistory x S τ v := by
  have hx_Icc : ∀ i, ContinuousOn (x i) (Icc (S - τ) S) :=
    fun i ↦ (hx.continuousOn i).mono fun s hs ↦ by simp only [mem_Ici]; linarith [hs.1]
  have hgeS : ∀ i, ∀ t ≥ S, ⟪x i t, v⟫ ≤ maxInnerHistory x S τ v := by
    refine forall_le_of_deriv_le_strict (by omega)
      (influenceSupNorm_pos hψ_pos hψ_bdd).le
      (fun i ↦ ((hx.continuousOn i).mono (Ici_subset_Ici.mpr (by linarith))).inner
        continuousOn_const)
      (fun i t ht ↦ inner_hasDerivAt_of_isDelayedSol hx v i (hS.trans_lt ht))
      (fun i ↦ inner_le_maxInnerHistory hx_Icc v i ⟨sub_le_self S hτ, le_rfl⟩)
      (fun ε hε b _ hlt i t ht ↦ ?_)
    refine inner_deriv_le_of_upper hN hψ_pos hψ_bdd hα_range v i (hS.trans ht.1.le)
      (hlt i t ⟨ht.1.le, ht.2⟩).le fun j ↦ ?_
    rcases lt_or_ge (t - τ) S with hlt_S | hge_S
    · exact (inner_le_maxInnerHistory hx_Icc v j ⟨by linarith [ht.1], hlt_S.le⟩).trans
        (le_add_of_nonneg_right hε.le)
    · exact (hlt j (t - τ) ⟨hge_S, by linarith [ht.2]⟩).le
  intro i t ht
  rcases le_or_gt t S with htS | htS
  · exact inner_le_maxInnerHistory hx_Icc v i ⟨ht, htS⟩
  · exact hgeS i t htS.le

/-- Envelope invariance for scalar projections of a delayed Hegselmann-Krause solution: for
`S ≥ 0`, `minInnerHistory x S τ v ≤ ⟪x_i(t), v⟫ ≤ maxInnerHistory x S τ v` for all `t ≥ S - τ`. -/
theorem inner_bounds_of_isDelayedSol {d N : ℕ} (hN : 2 ≤ N) {τ : ℝ} (hτ : 0 ≤ τ)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    {α : ℝ → ℝ} (hα_range : ∀ t ∈ Ici 0, α t ∈ Icc 0 1)
    {x₀ x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsDelayedSol τ ψ α x₀ x)
    {S : ℝ} (hS : 0 ≤ S) (v : EuclideanSpace ℝ (Fin d)) (i : Fin N)
    {t : ℝ} (ht : S - τ ≤ t) :
    minInnerHistory x S τ v ≤ ⟪x i t, v⟫ ∧ ⟪x i t, v⟫ ≤ maxInnerHistory x S τ v := by
  refine ⟨?_, inner_le_maxInnerHistory_of_isDelayedSol hN hτ hψ_pos hψ_bdd hα_range hx hS v i t ht⟩
  have hneg := inner_le_maxInnerHistory_of_isDelayedSol hN hτ hψ_pos hψ_bdd hα_range hx hS (-v) i
    t ht
  rw [maxInnerHistory_neg, inner_neg_right] at hneg
  linarith

private lemma norm_sub_le_historyDiameter_of_isDelayedSol_at {d N : ℕ} (hN : 2 ≤ N) {τ : ℝ}
    (hτ : 0 ≤ τ) {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    {α : ℝ → ℝ} (hα_range : ∀ r ∈ Ici 0, α r ∈ Icc 0 1)
    {x₀ x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsDelayedSol τ ψ α x₀ x)
    {S : ℝ} (hS : 0 ≤ S) (i j : Fin N) {s t : ℝ} (hs : S - τ ≤ s) (ht : S - τ ≤ t) :
    ‖x i s - x j t‖ ≤ historyDiameter x S τ := by
  by_cases hzero : x i s - x j t = 0
  · rw [hzero, norm_zero]; exact historyDiameter_nonneg x S τ
  obtain ⟨v, hv_norm, hv_eq⟩ := exists_unit_inner_eq_norm hzero
  have hb1 := inner_bounds_of_isDelayedSol hN hτ hψ_pos hψ_bdd hα_range hx hS v i hs
  have hb2 := inner_bounds_of_isDelayedSol hN hτ hψ_pos hψ_bdd hα_range hx hS v j ht
  have hx_Icc : ∀ k, ContinuousOn (x k) (Icc (S - τ) S) :=
    fun k ↦ (hx.continuousOn k).mono fun r hr ↦ by simp only [mem_Ici]; linarith [hr.1]
  have hosc :=
    maxInnerHistory_sub_minInnerHistory_le_historyDiameter (by omega) hτ hx_Icc hv_norm.le
  rw [← hv_eq, inner_sub_left]
  linarith

/-- Uniform pairwise difference bound `‖x_i(s) - x_j(t)‖ ≤ D_n` for all `s, t ≥ t_n - τ`. -/
theorem norm_sub_le_historyDiameter_of_isDelayedSol {d N : ℕ} (hN : 2 ≤ N) {τ : ℝ}
    (hτ : 0 ≤ τ) {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    {α : ℝ → ℝ} {T : ℝ} {tseq : ℕ → ℝ} {αbar : ℝ} (hWF : IsWFWeight α T tseq αbar)
    {x₀ x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsDelayedSol τ ψ α x₀ x)
    (n : ℕ) (i j : Fin N) {s t : ℝ} (hs : tseq n - τ ≤ s) (ht : tseq n - τ ≤ t) :
    ‖x i s - x j t‖ ≤ historyDiameter x (tseq n) τ :=
  norm_sub_le_historyDiameter_of_isDelayedSol_at hN hτ hψ_pos hψ_bdd
    (fun _ hr ↦ ⟨hWF.nonneg hr, hWF.le_one hr⟩) hx (hWF.tseq_nonneg n) i j hs ht

/-- Global pairwise difference bound `‖x_i(s) - x_j(t)‖ ≤ D_0` for all `s, t ≥ -τ`. -/
theorem norm_sub_le_historyDiameter_zero_of_isDelayedSol {d N : ℕ} (hN : 2 ≤ N) {τ : ℝ}
    (hτ : 0 ≤ τ) {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    {α : ℝ → ℝ} (hα_range : ∀ r ∈ Ici 0, α r ∈ Icc 0 1)
    {x₀ x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsDelayedSol τ ψ α x₀ x)
    (i j : Fin N) {s t : ℝ} (hs : -τ ≤ s) (ht : -τ ≤ t) :
    ‖x i s - x j t‖ ≤ historyDiameter x 0 τ :=
  norm_sub_le_historyDiameter_of_isDelayedSol_at hN hτ hψ_pos hψ_bdd hα_range hx le_rfl i j
    (by linarith) (by linarith)

/-- Monotonicity `D_{n+1} ≤ D_n` of the history-diameter sequence along `tseq`. -/
theorem historyDiameter_tseq_succ_le {d N : ℕ} (hN : 2 ≤ N) {τ : ℝ} (hτ : 0 ≤ τ)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    {α : ℝ → ℝ} {T : ℝ} {tseq : ℕ → ℝ} {αbar : ℝ} (hWF : IsWFWeight α T tseq αbar)
    {x₀ x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsDelayedSol τ ψ α x₀ x) (n : ℕ) :
    historyDiameter x (tseq (n + 1)) τ ≤ historyDiameter x (tseq n) τ := by
  refine historyDiameter_le (historyDiameter_nonneg x (tseq n) τ) fun i j s hs r hr ↦ ?_
  have hlt := hWF.strictMono (Nat.lt_succ_self n)
  exact norm_sub_le_historyDiameter_of_isDelayedSol hN hτ hψ_pos hψ_bdd hWF hx n i j
    (by linarith [hs.1]) (by linarith [hr.1])

/-- Monotonicity `D_n ≤ D_m` of history diameters along `tseq` for `m ≤ n`. -/
lemma historyDiameter_tseq_le_of_le {d N : ℕ} (hN : 2 ≤ N) {τ : ℝ} (hτ : 0 ≤ τ)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    {α : ℝ → ℝ} {T : ℝ} {tseq : ℕ → ℝ} {αbar : ℝ} (hWF : IsWFWeight α T tseq αbar)
    {x₀ x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsDelayedSol τ ψ α x₀ x)
    {m n : ℕ} (hmn : m ≤ n) :
    historyDiameter x (tseq n) τ ≤ historyDiameter x (tseq m) τ := by
  induction hmn with
  | refl => exact le_rfl
  | step _ ih => exact (historyDiameter_tseq_succ_le hN hτ hψ_pos hψ_bdd hWF hx _).trans ih

/-- Uniform norm bound `‖x_i(t)‖ ≤ M̃⁰` for all `t ≥ -τ` along a delayed solution. -/
theorem norm_le_initHistoryMax_of_isDelayedSol {d N : ℕ} (hN : 2 ≤ N) {τ : ℝ} (hτ : 0 ≤ τ)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    {α : ℝ → ℝ} (hα_range : ∀ r ∈ Ici 0, α r ∈ Icc 0 1)
    {x₀ x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsDelayedSol τ ψ α x₀ x)
    (i : Fin N) {t : ℝ} (ht : -τ ≤ t) : ‖x i t‖ ≤ initHistoryMax x₀ τ := by
  by_cases hzero : x i t = 0
  · rw [hzero, norm_zero]; exact initHistoryMax_nonneg x₀ τ
  obtain ⟨v, hv_norm, hv_eq⟩ := exists_unit_inner_eq_norm hzero
  have hb := (inner_bounds_of_isDelayedSol hN hτ hψ_pos hψ_bdd hα_range hx (S := 0) le_rfl v i
    (t := t) (by linarith)).2
  have hx₀_cont : ∀ j, ContinuousOn (x₀ j) (Icc (-τ) 0) := fun j ↦
    ((hx.continuousOn j).mono Icc_subset_Ici_self).congr fun s hs ↦ (hx.eqOn j hs).symm
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (by omega : 0 < N)
  let j₀ := Classical.arbitrary (Fin N)
  have hne : ((fun p : Fin N × ℝ ↦ ⟪x p.1 p.2, v⟫) '' (univ ×ˢ Icc (0 - τ) 0)).Nonempty :=
    ⟨⟪x j₀ 0, v⟫, (j₀, 0), ⟨mem_univ j₀, by linarith, le_rfl⟩, rfl⟩
  have hmax_le : maxInnerHistory x 0 τ v ≤ initHistoryMax x₀ τ := by
    refine csSup_le hne ?_
    rintro _ ⟨⟨j, s⟩, ⟨_, hs⟩, rfl⟩
    dsimp only
    rw [zero_sub] at hs
    have hcs : ⟪x j s, v⟫ ≤ ‖x j s‖ :=
      (real_inner_le_norm (x j s) v).trans_eq (by rw [hv_norm, mul_one])
    rw [hx.eqOn j hs] at hcs ⊢
    exact hcs.trans (norm_le_initHistoryMax hx₀_cont j hs)
  rw [← hv_eq]
  exact hb.trans hmax_le

/-- Uniform lower bound `ψ₀ ≤ ψ(x_i(t), x_j(t - τ))` for all `t ≥ 0`. -/
theorem psiMinOnBall_le_of_isDelayedSol {d N : ℕ} (hN : 2 ≤ N) {τ : ℝ} (hτ : 0 ≤ τ)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_cont : Continuous (Function.uncurry ψ))
    {α : ℝ → ℝ} (hα_range : ∀ r ∈ Ici 0, α r ∈ Icc 0 1)
    {x₀ x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsDelayedSol τ ψ α x₀ x)
    (i j : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    psiMinOnBall ψ (initHistoryMax x₀ τ) ≤ ψ (x i t) (x j (t - τ)) :=
  psiMinOnBall_le hψ_cont
    (norm_le_initHistoryMax_of_isDelayedSol hN hτ hψ_pos hψ_bdd hα_range hx i (by linarith))
    (norm_le_initHistoryMax_of_isDelayedSol hN hτ hψ_pos hψ_bdd hα_range hx j (by linarith))

end EnvelopeAndDiameters

section GronwallComparison

private lemma inner_le_mul_exp_maxInnerHistory {d N : ℕ} (hN : 2 ≤ N) {τ : ℝ} (hτ : 0 ≤ τ)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    {α : ℝ → ℝ} (hα_range : ∀ r ∈ Ici 0, α r ∈ Icc 0 1)
    {x₀ x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsDelayedSol τ ψ α x₀ x)
    (v : EuclideanSpace ℝ (Fin d)) {S tbar t : ℝ} (hS : 0 ≤ S) (htbar : S ≤ tbar) (ht : tbar ≤ t)
    (i : Fin N) :
    ⟪x i t, v⟫ ≤ Real.exp (-(influenceSupNorm ψ * (t - tbar))) * ⟪x i tbar, v⟫ +
      (1 - Real.exp (-(influenceSupNorm ψ * (t - tbar)))) * maxInnerHistory x S τ v := by
  have hcont : ContinuousOn (fun s ↦ ⟪x i s, v⟫) (Icc tbar t) :=
    ((hx.continuousOn i).mono fun s hs ↦ by simp only [mem_Ici]; linarith [hs.1]).inner
      continuousOn_const
  refine le_mul_exp_add_const_of_hasDerivAt_le ht hcont
    (fun s hs ↦ inner_hasDerivAt_of_isDelayedSol hx v i (by linarith [hs.1]))
    (fun s hs ↦ inner_deriv_le_of_upper hN hψ_pos hψ_bdd hα_range v i (by linarith [hs.1])
      (inner_bounds_of_isDelayedSol hN hτ hψ_pos hψ_bdd hα_range hx hS v i
        (by linarith [hs.1])).2
      fun l ↦ (inner_bounds_of_isDelayedSol hN hτ hψ_pos hψ_bdd hα_range hx hS v l
        (by linarith [hs.1])).2)
    t ⟨ht, le_rfl⟩

private lemma ge_mul_exp_minInnerHistory {d N : ℕ} (hN : 2 ≤ N) {τ : ℝ} (hτ : 0 ≤ τ)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    {α : ℝ → ℝ} (hα_range : ∀ r ∈ Ici 0, α r ∈ Icc 0 1)
    {x₀ x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsDelayedSol τ ψ α x₀ x)
    (v : EuclideanSpace ℝ (Fin d)) {S tbar t : ℝ} (hS : 0 ≤ S) (htbar : S ≤ tbar) (ht : tbar ≤ t)
    (j : Fin N) :
    Real.exp (-(influenceSupNorm ψ * (t - tbar))) * ⟪x j tbar, v⟫ +
      (1 - Real.exp (-(influenceSupNorm ψ * (t - tbar)))) * minInnerHistory x S τ v ≤
        ⟪x j t, v⟫ := by
  have hup := inner_le_mul_exp_maxInnerHistory hN hτ hψ_pos hψ_bdd hα_range hx (-v) hS htbar ht j
  rw [maxInnerHistory_neg, inner_neg_right, inner_neg_right] at hup
  linarith

/-- Exponentially weighted comparison estimate `\eqref{4gen}` for unit-direction inner products:
`⟪x_i(t) - x_j(t), v⟫ ≤ exp(-K(t - t̄)) ⟪x_i(t̄) - x_j(t̄), v⟫ + (1 - exp(-K(t - t̄))) D_n`
for all `t ≥ t̄ ≥ t_n`. -/
theorem inner_sub_le_of_isDelayedSol {d N : ℕ} (hN : 2 ≤ N) {τ : ℝ} (hτ : 0 ≤ τ)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    {α : ℝ → ℝ} {T : ℝ} {tseq : ℕ → ℝ} {αbar : ℝ} (hWF : IsWFWeight α T tseq αbar)
    {x₀ x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsDelayedSol τ ψ α x₀ x)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (n : ℕ) (i j : Fin N)
    {tbar t : ℝ} (htbar : tseq n ≤ tbar) (ht : tbar ≤ t) :
    ⟪x i t - x j t, v⟫ ≤
      Real.exp (-(influenceSupNorm ψ * (t - tbar))) * ⟪x i tbar - x j tbar, v⟫ +
        (1 - Real.exp (-(influenceSupNorm ψ * (t - tbar)))) * historyDiameter x (tseq n) τ := by
  have hα_range : ∀ r ∈ Ici 0, α r ∈ Icc 0 1 := fun _ hr ↦ ⟨hWF.nonneg hr, hWF.le_one hr⟩
  have h1 := inner_le_mul_exp_maxInnerHistory hN hτ hψ_pos hψ_bdd hα_range hx v
    (hWF.tseq_nonneg n) htbar ht i
  have h2 := ge_mul_exp_minInnerHistory hN hτ hψ_pos hψ_bdd hα_range hx v
    (hWF.tseq_nonneg n) htbar ht j
  have hx_Icc : ∀ k, ContinuousOn (x k) (Icc (tseq n - τ) (tseq n)) :=
    fun k ↦ (hx.continuousOn k).mono fun r hr ↦ by
      simp only [mem_Ici]; linarith [hr.1, hWF.tseq_nonneg n]
  have hosc := maxInnerHistory_sub_minInnerHistory_le_historyDiameter (by omega) hτ hx_Icc hv.le
  have hcoef : 0 ≤ 1 - Real.exp (-(influenceSupNorm ψ * (t - tbar))) := by
    rw [sub_nonneg, Real.exp_le_one_iff]
    nlinarith [(influenceSupNorm_pos hψ_pos hψ_bdd).le, ht]
  have hmul := mul_le_mul_of_nonneg_left hosc hcoef
  rw [inner_sub_left, inner_sub_left]
  linarith

/-- One-step history-diameter inequality `\eqref{n+1gen}`: assuming `τ ≤ t_{n+1} - t_n`,
`D_{n+1} ≤ exp(-KT) d(t_n) + (1 - exp(-KT)) D_n`. -/
theorem historyDiameter_tseq_succ_le_weighted_sum {d N : ℕ} (hN : 2 ≤ N) {τ : ℝ} (hτ : 0 ≤ τ)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    {α : ℝ → ℝ} {T : ℝ} {tseq : ℕ → ℝ} {αbar : ℝ} (hWF : IsWFWeight α T tseq αbar)
    {x₀ x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsDelayedSol τ ψ α x₀ x)
    (n : ℕ) (hstep_lb : τ ≤ tseq (n + 1) - tseq n) :
    historyDiameter x (tseq (n + 1)) τ ≤
      Real.exp (-(influenceSupNorm ψ * T)) * agentDiameter x (tseq n) +
        (1 - Real.exp (-(influenceSupNorm ψ * T))) * historyDiameter x (tseq n) τ := by
  have hK_pos : 0 < influenceSupNorm ψ := influenceSupNorm_pos hψ_pos hψ_bdd
  have h1m_nonneg : 0 ≤ 1 - Real.exp (-(influenceSupNorm ψ * T)) := by
    rw [sub_nonneg, Real.exp_le_one_iff]; nlinarith [hK_pos, hWF.T_pos]
  have hrhs_nonneg : 0 ≤ Real.exp (-(influenceSupNorm ψ * T)) * agentDiameter x (tseq n) +
      (1 - Real.exp (-(influenceSupNorm ψ * T))) * historyDiameter x (tseq n) τ :=
    add_nonneg (mul_nonneg (Real.exp_pos _).le (agentDiameter_nonneg _ _))
      (mul_nonneg h1m_nonneg (historyDiameter_nonneg _ _ _))
  refine historyDiameter_le hrhs_nonneg fun i j s hs r hr ↦ ?_
  by_cases hzero : x i s - x j r = 0
  · rw [hzero, norm_zero]; exact hrhs_nonneg
  obtain ⟨v, hv_norm, hv_eq⟩ := exists_unit_inner_eq_norm hzero
  have hα_range : ∀ t ∈ Ici 0, α t ∈ Icc 0 1 := fun _ ht ↦ ⟨hWF.nonneg ht, hWF.le_one ht⟩
  have hstep_ub : tseq (n + 1) - tseq n ≤ T := by
    simpa only [Nat.add_sub_cancel] using hWF.step_le (n := n + 1) (Nat.succ_pos n)
  have hx_Icc : ∀ k, ContinuousOn (x k) (Icc (tseq n - τ) (tseq n)) :=
    fun k ↦ (hx.continuousOn k).mono fun u hu ↦ by
      simp only [mem_Ici]; linarith [hu.1, hWF.tseq_nonneg n]
  have hi_le := inner_le_mul_exp_maxInnerHistory hN hτ hψ_pos hψ_bdd hα_range hx v
    (S := tseq n) (hWF.tseq_nonneg n) le_rfl (t := s) (by linarith [hs.1]) i
  have hj_ge := ge_mul_exp_minInnerHistory hN hτ hψ_pos hψ_bdd hα_range hx v
    (S := tseq n) (hWF.tseq_nonneg n) le_rfl (t := r) (by linarith [hr.1]) j
  have hi_tn_le : ⟪x i (tseq n), v⟫ - maxInnerHistory x (tseq n) τ v ≤ 0 := by
    linarith [inner_le_maxInnerHistory hx_Icc v i ⟨sub_le_self _ hτ, le_rfl⟩]
  have hj_tn_ge : 0 ≤ ⟪x j (tseq n), v⟫ - minInnerHistory x (tseq n) τ v := by
    linarith [minInnerHistory_le_inner hx_Icc v j ⟨sub_le_self _ hτ, le_rfl⟩]
  have hexp_s : Real.exp (-(influenceSupNorm ψ * T)) ≤
      Real.exp (-(influenceSupNorm ψ * (s - tseq n))) :=
    Real.exp_le_exp.mpr (by nlinarith [hK_pos, hs.2, hstep_ub])
  have hexp_r : Real.exp (-(influenceSupNorm ψ * T)) ≤
      Real.exp (-(influenceSupNorm ψ * (r - tseq n))) :=
    Real.exp_le_exp.mpr (by nlinarith [hK_pos, hr.2, hstep_ub])
  have hi_T : ⟪x i s, v⟫ ≤ Real.exp (-(influenceSupNorm ψ * T)) * ⟪x i (tseq n), v⟫ +
      (1 - Real.exp (-(influenceSupNorm ψ * T))) * maxInnerHistory x (tseq n) τ v := by
    have hmul := mul_le_mul_of_nonpos_right hexp_s hi_tn_le
    linarith
  have hj_T : Real.exp (-(influenceSupNorm ψ * T)) * ⟪x j (tseq n), v⟫ +
      (1 - Real.exp (-(influenceSupNorm ψ * T))) * minInnerHistory x (tseq n) τ v ≤
      ⟪x j r, v⟫ := by
    have hmul := mul_le_mul_of_nonneg_right hexp_r hj_tn_ge
    linarith
  have hinner_tn : ⟪x i (tseq n) - x j (tseq n), v⟫ ≤ agentDiameter x (tseq n) :=
    ((real_inner_le_norm _ v).trans_eq (by rw [hv_norm, mul_one])).trans
      (norm_sub_le_agentDiameter x (tseq n) i j)
  have hosc :=
    maxInnerHistory_sub_minInnerHistory_le_historyDiameter (by omega) hτ hx_Icc hv_norm.le
  rw [← hv_eq, inner_sub_left]
  rw [inner_sub_left] at hinner_tn
  have hm1 := mul_le_mul_of_nonneg_left hinner_tn (Real.exp_pos (-(influenceSupNorm ψ * T))).le
  have hm2 := mul_le_mul_of_nonneg_left hosc h1m_nonneg
  linarith

end GronwallComparison


end Papers.arxiv_2306_07658
