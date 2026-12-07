module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Becker, Konstantinos Panagiotou,
   "Limit Laws for Consensus Protocols on the Complete Graph", arXiv:2605.19131 (v2),
   https://arxiv.org/abs/2605.19131v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19131.Defs

import PaperLib.Probability.Concentration.BoundedDifferences
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Consensus Protocol Markov Chain API and One-Step Binomial Concentration

This module establishes the discrete-time Markov chain API, conditional transition formulas,
binomial moment identities, and one-step Hoeffding concentration bounds for consensus protocols on
the complete graph from Julian Becker and Konstantinos Panagiotou,
*Limit Laws for Consensus Protocols on the Complete Graph* (`arXiv:2605.19131v2`).

## Main declarations

* `Papers.arxiv_2605_19131.consensusLaw_natCast`: identification of `consensusLaw f n (k₀ : ℝ)`
  with the real cast of `markovChainLaw (Measure.dirac k₀) (natConsensusKernel f n)`.
* `Papers.arxiv_2605_19131.IsConsensusProcess.measureReal_inter_shift_of_prefix_eq_natCast` and
  `IsConsensusProcess.measureReal_shift_eq_sum`: Markov shift property at deterministic and
  `X_{t₁}`-measurable rounds `t₀ ≥ 1`.
* `Papers.arxiv_2605_19131.measureReal_abs_sub_ge_map_cast_binomial` and
  `IsConsensusProcess.measureReal_prefix_inter_abs_sub_ge_le`: two-sided binomial Hoeffding tail
  inequality.

## Source correspondence

* Section 1.1 (`\label{ssec:model}`, `main.tex:131–151`): `consensusLaw_natCast`,
  `IsConsensusProcess.hasLaw_eval_one`, and `IsConsensusProcess.exists_nat_eq_ae`.
* Section 1.2 (`\label{sec: proof overview}`, `main.tex:435–486`): Markov shift identities
  `IsConsensusProcess.measureReal_eval_eq_inter_shift_tau` and
  `IsConsensusProcess.measureReal_eval_eq_and_tau_eq_inter_shift`.
* Section 2.2 (`\label{subsec: Proof of Middle Phases}`, `main.tex:828–845`):
  `integral_map_cast_binomial_clampedUpdateProb`, `measureReal_abs_sub_ge_map_cast_binomial`, and
  `IsConsensusProcess.measureReal_prefix_inter_abs_sub_ge_le`.

## Formalization notes

None in this module; see `Papers/arxiv_2605_19131/README.md`.
-/

public section

namespace Papers.arxiv_2605_19131

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped Asymptotics ENNReal NNReal ProbabilityTheory Topology unitInterval

/-! ### Path Space, Initial/Step Marginals, and `consensusLaw_natCast` -/

private def natCastPath (w : ℕ → ℕ) (t : ℕ) : ℝ := (w t : ℝ)

private lemma measurable_natCastPath : Measurable natCastPath := by
  rw [measurable_pi_iff]
  intro t
  change Measurable fun w : ℕ → ℕ ↦ (w t : ℝ)
  fun_prop

private lemma binomial_measure_gt_eq_zero (n : ℕ) (p : unitInterval) :
    Bin(n, p) {k : ℕ | n < k} = 0 := by
  have hae : ∀ᵐ k ∂Bin(n, p), k ≤ n := ae_le_of_hasLaw_binomial HasLaw.id
  rw [ae_iff] at hae
  convert hae using 2
  ext k; simp

private lemma markovChainLaw_natConsensusKernel_ae_le (f : ℝ → ℝ) (n : ℕ)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (hν : ν {k : ℕ | n < k} = 0) (s : ℕ) :
    ∀ᵐ w ∂markovChainLaw ν (natConsensusKernel f n), w s ≤ n := by
  have hmeas : MeasurableSet {k : ℕ | n < k} := MeasurableSet.of_discrete
  suffices h : ((markovChainLaw ν (natConsensusKernel f n)).map fun w ↦ w s) {k | n < k} = 0 by
    rw [Measure.map_apply (measurable_pi_apply s) hmeas] at h
    rw [ae_iff]
    convert h using 2
    ext w; simp
  induction s with
  | zero => rw [markovChainLaw_map_eval_zero]; exact hν
  | succ s _ =>
    rw [markovChainLaw_map_eval_succ,
      Measure.bind_apply hmeas (natConsensusKernel f n).aemeasurable]
    simp [natConsensusKernel_apply, binomial_measure_gt_eq_zero]

/-- Underlying path `HasLaw` witness of `IsConsensusProcess`. -/
theorem IsConsensusProcess.hasLaw {f : ℝ → ℝ} {n : ℕ} {x₀ : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsConsensusProcess f n x₀ X P) : HasLaw (fun ω t ↦ X t ω) (consensusLaw f n x₀) P :=
  isConsensusProcess_iff.1 hX

/-- Any probability space supporting a consensus process is a probability measure space. -/
theorem IsConsensusProcess.isProbabilityMeasure {f : ℝ → ℝ} {n : ℕ} {x₀ : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsConsensusProcess f n x₀ X P) : IsProbabilityMeasure P := by
  refine ⟨?_⟩
  have h := Measure.map_apply_of_aemeasurable hX.hasLaw.aemeasurable MeasurableSet.univ
  rw [hX.hasLaw.map_eq, measure_univ, preimage_univ] at h
  exact h.symm

/-- Almost-everywhere measurability of the sample-path map `ω ↦ (t ↦ X t ω)`. -/
theorem IsConsensusProcess.aemeasurable_path {f : ℝ → ℝ} {n : ℕ} {x₀ : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsConsensusProcess f n x₀ X P) : AEMeasurable (fun ω t ↦ X t ω) P :=
  hX.hasLaw.aemeasurable

/-- Almost-everywhere measurability of each single-round count `X t`. -/
theorem IsConsensusProcess.aemeasurable_eval {f : ℝ → ℝ} {n : ℕ} {x₀ : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsConsensusProcess f n x₀ X P) (t : ℕ) : AEMeasurable (X t) P :=
  (measurable_pi_apply t).comp_aemeasurable hX.aemeasurable_path

/-- Preimage probability identity transferring measurable path events to `consensusLaw f n x₀`. -/
theorem IsConsensusProcess.measure_path_preimage {f : ℝ → ℝ} {n : ℕ} {x₀ : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsConsensusProcess f n x₀ X P) {S : Set (ℕ → ℝ)} (hS : MeasurableSet S) :
    P ((fun ω t ↦ X t ω) ⁻¹' S) = consensusLaw f n x₀ S := by
  rw [← Measure.map_apply_of_aemeasurable hX.aemeasurable_path hS, hX.hasLaw.map_eq]

/-- Real-valued preimage probability identity for measurable path events. -/
theorem IsConsensusProcess.measureReal_path_preimage {f : ℝ → ℝ} {n : ℕ} {x₀ : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsConsensusProcess f n x₀ X P) {S : Set (ℕ → ℝ)} (hS : MeasurableSet S) :
    P.real ((fun ω t ↦ X t ω) ⁻¹' S) = (consensusLaw f n x₀).real S := by
  simp only [measureReal_def, hX.measure_path_preimage hS]

/-- At round `0`, `X 0` has law `Measure.dirac x₀`. -/
theorem IsConsensusProcess.hasLaw_eval_zero {f : ℝ → ℝ} {n : ℕ} {x₀ : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsConsensusProcess f n x₀ X P) : HasLaw (X 0) (Measure.dirac x₀) P := by
  refine ⟨hX.aemeasurable_eval 0, ?_⟩
  have hcomp : X 0 = (fun w : ℕ → ℝ ↦ w 0) ∘ fun ω t ↦ X t ω := rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply 0).aemeasurable
    hX.aemeasurable_path, hX.hasLaw.map_eq, consensusLaw_def,
    Measure.map_map (measurable_pi_apply 0) (measurable_prependInit x₀)]
  have hconst : ((fun w : ℕ → ℝ ↦ w 0) ∘ prependInit x₀) = fun _ : ℕ → ℕ ↦ x₀ := by
    funext u; simp
  rw [hconst, Measure.map_const, measure_univ, one_smul]

/-- At round `0`, `X 0 = x₀` holds almost surely. -/
theorem IsConsensusProcess.eval_zero_ae {f : ℝ → ℝ} {n : ℕ} {x₀ : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsConsensusProcess f n x₀ X P) : ∀ᵐ ω ∂P, X 0 ω = x₀ :=
  hX.hasLaw_eval_zero.ae_eq_of_dirac

/-- At round `1`, `X 1` has binomial law `Bin(ℝ, n, clampedUpdateProb f n x₀)`. -/
theorem IsConsensusProcess.hasLaw_eval_one {f : ℝ → ℝ} {n : ℕ} {x₀ : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsConsensusProcess f n x₀ X P) :
    HasLaw (X 1) Bin(ℝ, n, clampedUpdateProb f n x₀) P := by
  refine ⟨hX.aemeasurable_eval 1, ?_⟩
  have hcomp : X 1 = (fun w : ℕ → ℝ ↦ w 1) ∘ fun ω t ↦ X t ω := rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply 1).aemeasurable
    hX.aemeasurable_path, hX.hasLaw.map_eq, consensusLaw_def,
    Measure.map_map (measurable_pi_apply 1) (measurable_prependInit x₀)]
  have h1 : ((fun w : ℕ → ℝ ↦ w 1) ∘ prependInit x₀) =
      (Nat.cast : ℕ → ℝ) ∘ fun u : ℕ → ℕ ↦ u 0 := by
    funext u; simp
  rw [h1, ← Measure.map_map (g := (Nat.cast : ℕ → ℝ)) (f := fun u : ℕ → ℕ ↦ u 0)
    Measurable.of_discrete (measurable_pi_apply 0), markovChainLaw_map_eval_zero]

/-- For every `t : ℕ`, `X (t + 1)` almost surely takes an integer value `k ∈ {0, …, n}`. -/
theorem IsConsensusProcess.exists_nat_le_eval_succ_ae {f : ℝ → ℝ} {n : ℕ} {x₀ : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsConsensusProcess f n x₀ X P) (t : ℕ) :
    ∀ᵐ ω ∂P, ∃ k ≤ n, X (t + 1) ω = (k : ℝ) := by
  have hmeas_set : MeasurableSet {r : ℝ | ∃ k ≤ n, r = (k : ℝ)} := by
    have hfin : ({r : ℝ | ∃ k ≤ n, r = (k : ℝ)} : Set ℝ) =
        ⋃ k ∈ Finset.Iic n, {(k : ℝ)} := by ext r; simp
    rw [hfin]
    exact Finset.measurableSet_biUnion _ fun k _ ↦ measurableSet_singleton _
  have hmeas_path : MeasurableSet {w : ℕ → ℝ | ∃ k ≤ n, w (t + 1) = (k : ℝ)} :=
    hmeas_set.preimage (measurable_pi_apply (t + 1))
  rw [← ae_map_iff hX.aemeasurable_path hmeas_path, hX.hasLaw.map_eq, consensusLaw_def,
    ae_map_iff (measurable_prependInit x₀).aemeasurable hmeas_path]
  filter_upwards [markovChainLaw_natConsensusKernel_ae_le f n
    (binomial n (clampedUpdateProb f n x₀)) (binomial_measure_gt_eq_zero n _) t] with u hu
  exact ⟨u t, hu, by simp⟩

/-- For every round `t ≥ 1`, `X t` almost surely takes an integer value `k ∈ {0, …, n}`. -/
theorem IsConsensusProcess.exists_nat_eq_ae {f : ℝ → ℝ} {n : ℕ} {x₀ : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsConsensusProcess f n x₀ X P) {t : ℕ} (ht : 1 ≤ t) :
    ∀ᵐ ω ∂P, ∃ k ≤ n, X t ω = (k : ℝ) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
  simpa only [Nat.add_comm 1 s] using hX.exists_nat_le_eval_succ_ae s

/-- For every `t : ℕ`, `X (t + 1)` almost surely lies in `[0, n]`. -/
theorem IsConsensusProcess.eval_succ_mem_Icc_ae {f : ℝ → ℝ} {n : ℕ} {x₀ : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsConsensusProcess f n x₀ X P) (t : ℕ) :
    ∀ᵐ ω ∂P, X (t + 1) ω ∈ Icc (0 : ℝ) (n : ℝ) := by
  filter_upwards [hX.exists_nat_le_eval_succ_ae t] with ω ⟨k, hk, hEq⟩
  rw [hEq]
  exact ⟨Nat.cast_nonneg k, Nat.cast_le.2 hk⟩

/-- When `x₀ ∈ [0, n]`, every coordinate `X t` lies in `[0, n]` almost surely. -/
theorem IsConsensusProcess.eval_mem_Icc_ae {f : ℝ → ℝ} {n : ℕ} {x₀ : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsConsensusProcess f n x₀ X P) (hx₀ : x₀ ∈ Icc (0 : ℝ) (n : ℝ)) (t : ℕ) :
    ∀ᵐ ω ∂P, X t ω ∈ Icc (0 : ℝ) (n : ℝ) := by
  cases t with
  | zero => filter_upwards [hX.eval_zero_ae] with ω h0; rwa [h0]
  | succ t => exact hX.eval_succ_mem_Icc_ae t

/-- When `x₀ ∈ [0, n]`, the entire trajectory `(X t)_{t ≥ 0}` stays in `[0, n]` almost surely. -/
theorem IsConsensusProcess.all_eval_mem_Icc_ae {f : ℝ → ℝ} {n : ℕ} {x₀ : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsConsensusProcess f n x₀ X P) (hx₀ : x₀ ∈ Icc (0 : ℝ) (n : ℝ)) :
    ∀ᵐ ω ∂P, ∀ t : ℕ, X t ω ∈ Icc (0 : ℝ) (n : ℝ) :=
  ae_all_iff.2 (hX.eval_mem_Icc_ae hx₀)

/-- For an integer initial count `k₀ : ℕ`, `consensusLaw f n (k₀ : ℝ)` coincides with the real cast
of the discrete homogeneous Markov chain on `ℕ` with kernel `natConsensusKernel f n` started at
`Measure.dirac k₀`. -/
theorem consensusLaw_natCast (f : ℝ → ℝ) (n k₀ : ℕ) :
    consensusLaw f n (k₀ : ℝ) =
      (markovChainLaw (Measure.dirac k₀) (natConsensusKernel f n)).map (fun w t ↦ (w t : ℝ)) := by
  set M := markovChainLaw (Measure.dirac k₀) (natConsensusKernel f n)
  have hshift : M.map (shift ℕ)^[1] =
      markovChainLaw (binomial n (clampedUpdateProb f n (k₀ : ℝ))) (natConsensusKernel f n) := by
    rw [Measure.markovChainLaw_map_shift_iterate]
    congr 1
    rw [pow_one, Measure.dirac_bind (Kernel.measurable _), natConsensusKernel_apply]
  rw [consensusLaw_def, ← hshift,
    Measure.map_map (measurable_prependInit (k₀ : ℝ)) (measurable_shift_iterate 1)]
  refine Measure.map_congr ?_
  filter_upwards [markovChainLaw_dirac_ae_apply_zero (natConsensusKernel f n) k₀] with w hw0
  funext t
  cases t with
  | zero => simp [hw0]
  | succ t => simp

/-! ### Markov Shift Property, One-Step Transitions, Moments, and Binomial Hoeffding Bound -/

/-- Path-space shift operator `(shiftPath t₀ w) s = w (t₀ + s)`. -/
def shiftPath (t₀ : ℕ) (w : ℕ → ℝ) (s : ℕ) : ℝ := w (t₀ + s)

@[simp]
theorem shiftPath_apply (t₀ : ℕ) (w : ℕ → ℝ) (s : ℕ) : shiftPath t₀ w s = w (t₀ + s) := by rfl

/-- Product-space measurability of `shiftPath t₀`. -/
@[fun_prop]
theorem measurable_shiftPath (t₀ : ℕ) : Measurable (shiftPath t₀) := by
  rw [measurable_pi_iff]
  intro s
  exact measurable_pi_apply (t₀ + s)

/-- Markov shift identity at round `t₀ ≥ 1`: for any measurable prefix event `A` of
`(X 0, …, X t₀)` on which `X t₀ = k`, and any measurable path event `B : Set (ℕ → ℝ)`, the joint
probability that `(X 0, …, X t₀) ∈ A` and the post-`t₀` path lies in `B` factors as the prefix
probability times `consensusLaw f n k B`. -/
theorem IsConsensusProcess.measure_inter_shift_of_prefix_eq_natCast {f : ℝ → ℝ} {n : ℕ} {x₀ : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsConsensusProcess f n x₀ X P) {t₀ : ℕ} (ht₀ : 1 ≤ t₀) (k : ℕ)
    {A : Set (Fin (t₀ + 1) → ℝ)} (hA : MeasurableSet A)
    (hAk : ∀ ω, (fun i : Fin (t₀ + 1) ↦ X i.1 ω) ∈ A → X t₀ ω = (k : ℝ))
    {B : Set (ℕ → ℝ)} (hB : MeasurableSet B) :
    P (((fun ω (i : Fin (t₀ + 1)) ↦ X i.1 ω) ⁻¹' A) ∩
        {ω | (fun s ↦ X (t₀ + s) ω) ∈ B}) =
      P ((fun ω (i : Fin (t₀ + 1)) ↦ X i.1 ω) ⁻¹' A) * consensusLaw f n (k : ℝ) B := by
  cases t₀ with
  | zero => omega
  | succ s =>
    set A' : Set (Fin (s + 2) → ℝ) := A ∩ {v | v (Fin.last (s + 1)) = (k : ℝ)}
    have hA'_meas : MeasurableSet A' :=
      hA.inter ((measurableSet_singleton _).preimage (measurable_pi_apply _))
    have hpre_eq : ((fun ω (i : Fin (s + 2)) ↦ X i.1 ω) ⁻¹' A) =
        ((fun ω (i : Fin (s + 2)) ↦ X i.1 ω) ⁻¹' A') := by
      ext ω
      simp only [A', mem_preimage, mem_inter_iff, mem_ofPred_eq, Fin.val_last]
      exact ⟨fun h ↦ ⟨h, hAk ω h⟩, fun h ↦ h.1⟩
    rw [hpre_eq]
    set Q := markovChainLaw (binomial n (clampedUpdateProb f n x₀)) (natConsensusKernel f n)
    let prefR : (ℕ → ℝ) → (Fin (s + 2) → ℝ) := fun w i ↦ w i.1
    have hprefR : Measurable prefR := measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1
    let embedPref : (Fin (s + 1) → ℕ) → (Fin (s + 2) → ℝ) :=
      Fin.cons x₀ ∘ fun v j ↦ (v j : ℝ)
    have hembed : Measurable embedPref := by
      rw [measurable_pi_iff]
      intro i
      refine Fin.cases measurable_const (fun j ↦ ?_) i
      change Measurable fun v : Fin (s + 1) → ℕ ↦ (v j : ℝ)
      fun_prop
    set A_nat : Set (Fin (s + 1) → ℕ) := embedPref ⁻¹' A'
    have hA_nat : MeasurableSet A_nat := hA'_meas.preimage hembed
    have hproj_nat : Measurable fun (u : ℕ → ℕ) (j : Fin (s + 1)) ↦ u j.1 :=
      measurable_pi_iff.2 fun j ↦ measurable_pi_apply j.1
    set H : Set (ℕ → ℕ) := (fun u (j : Fin (s + 1)) ↦ u j.1) ⁻¹' A_nat
    have hH_meas : MeasurableSet H := hA_nat.preimage hproj_nat
    have hH_eq : prependInit x₀ ⁻¹' (prefR ⁻¹' A') = H := by
      ext u
      suffices prefR (prependInit x₀ u) = embedPref (fun j : Fin (s + 1) ↦ u j.1) by
        simp [H, A_nat, this]
      funext i
      refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [prefR, embedPref]
    have hshift_eq : prependInit x₀ ⁻¹' (shiftPath (s + 1) ⁻¹' B) =
        (shift ℕ)^[s] ⁻¹' (natCastPath ⁻¹' B) := by
      ext u
      suffices shiftPath (s + 1) (prependInit x₀ u) = natCastPath ((shift ℕ)^[s] u) by
        simp [this]
      funext r
      change prependInit x₀ u (s + 1 + r) = ((shift ℕ)^[s] u r : ℝ)
      rw [show s + 1 + r = (s + r) + 1 by omega, prependInit_succ, shift_iterate_apply,
        Nat.add_comm]
    have hLHS : P (((fun ω (i : Fin (s + 2)) ↦ X i.1 ω) ⁻¹' A') ∩
          {ω | (fun r ↦ X (s + 1 + r) ω) ∈ B}) =
        Q (H ∩ ((shift ℕ)^[s] ⁻¹' (natCastPath ⁻¹' B))) := by
      have hm1 : MeasurableSet (prefR ⁻¹' A') := hA'_meas.preimage hprefR
      have hm2 : MeasurableSet (shiftPath (s + 1) ⁻¹' B) := hB.preimage (measurable_shiftPath _)
      have hmap := hX.measure_path_preimage (hm1.inter hm2)
      rw [consensusLaw_def, Measure.map_apply (measurable_prependInit x₀) (hm1.inter hm2)] at hmap
      have hrhs : prependInit x₀ ⁻¹' (prefR ⁻¹' A' ∩ shiftPath (s + 1) ⁻¹' B) =
          H ∩ ((shift ℕ)^[s] ⁻¹' (natCastPath ⁻¹' B)) := by
        rw [Set.preimage_inter, hH_eq, hshift_eq]
      rw [hrhs] at hmap
      exact hmap
    have hPE : P ((fun ω (i : Fin (s + 2)) ↦ X i.1 ω) ⁻¹' A') = Q H := by
      have hm1 : MeasurableSet (prefR ⁻¹' A') := hA'_meas.preimage hprefR
      have hmap := hX.measure_path_preimage hm1
      rw [consensusLaw_def, Measure.map_apply (measurable_prependInit x₀) hm1, hH_eq] at hmap
      exact hmap
    rw [hLHS, hPE]
    have hB_nat : MeasurableSet (natCastPath ⁻¹' B) := hB.preimage measurable_natCastPath
    have hrest : Q (H ∩ ((shift ℕ)^[s] ⁻¹' (natCastPath ⁻¹' B))) =
        (((Q.restrict H).map (shift ℕ)^[s]).map natCastPath) B := by
      rw [Measure.map_apply measurable_natCastPath hB,
        Measure.map_apply (measurable_shift_iterate s) hB_nat,
        Measure.restrict_apply (hB_nat.preimage (measurable_shift_iterate s)), inter_comm]
    rw [hrest, Measure.markovChainLaw_restrict_map_shift_iterate _ _ s hA_nat]
    have hinit : (Q.restrict H).map (fun u : ℕ → ℕ ↦ u s) = Q H • Measure.dirac k := by
      have hae : (fun u : ℕ → ℕ ↦ u s) =ᵐ[Q.restrict H] fun _ ↦ k := by
        refine (ae_restrict_iff' hH_meas).2 (ae_of_all _ fun u hu ↦ ?_)
        have hu' : embedPref (fun j : Fin (s + 1) ↦ u j.1) (Fin.last (s + 1)) = (k : ℝ) := hu.2
        have hlast : Fin.last (s + 1) = (Fin.last s).succ := rfl
        rw [hlast] at hu'
        simp only [embedPref, Function.comp_apply, Fin.cons_succ, Fin.val_last,
          Nat.cast_inj] at hu'
        exact hu'
      rw [Measure.map_congr hae, Measure.map_const, Measure.restrict_apply_univ]
    rw [hinit, Measure.map_apply measurable_natCastPath hB, Measure.markovChainLaw_eq_comp,
      Measure.bind_apply hB_nat (Kernel.aemeasurable _), lintegral_smul_measure,
      lintegral_dirac' _ (Kernel.measurable_coe _ hB_nat), Kernel.markovChainKernel_apply,
      smul_eq_mul, ← Measure.map_apply measurable_natCastPath hB]
    change Q H * ((markovChainLaw (Measure.dirac k) (natConsensusKernel f n)).map
      fun w t ↦ (w t : ℝ)) B = _
    rw [← consensusLaw_natCast]

/-- Real-valued version of `measure_inter_shift_of_prefix_eq_natCast`. -/
theorem IsConsensusProcess.measureReal_inter_shift_of_prefix_eq_natCast {f : ℝ → ℝ} {n : ℕ}
    {x₀ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsConsensusProcess f n x₀ X P) {t₀ : ℕ} (ht₀ : 1 ≤ t₀) (k : ℕ)
    {A : Set (Fin (t₀ + 1) → ℝ)} (hA : MeasurableSet A)
    (hAk : ∀ ω, (fun i : Fin (t₀ + 1) ↦ X i.1 ω) ∈ A → X t₀ ω = (k : ℝ))
    {B : Set (ℕ → ℝ)} (hB : MeasurableSet B) :
    P.real (((fun ω (i : Fin (t₀ + 1)) ↦ X i.1 ω) ⁻¹' A) ∩
        {ω | (fun s ↦ X (t₀ + s) ω) ∈ B}) =
      P.real ((fun ω (i : Fin (t₀ + 1)) ↦ X i.1 ω) ⁻¹' A) *
        (consensusLaw f n (k : ℝ)).real B := by
  let _ := hX.isProbabilityMeasure
  simp only [measureReal_def, hX.measure_inter_shift_of_prefix_eq_natCast ht₀ k hA hAk hB,
    ENNReal.toReal_mul]

/-- Markov shift identity at round `t₀ ≥ 1` conditioned on `{X t₀ = k}`. -/
theorem IsConsensusProcess.measure_eval_eq_inter_shift {f : ℝ → ℝ} {n : ℕ} {x₀ : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsConsensusProcess f n x₀ X P) {t₀ : ℕ} (ht₀ : 1 ≤ t₀) (k : ℕ)
    {B : Set (ℕ → ℝ)} (hB : MeasurableSet B) :
    P ({ω | X t₀ ω = (k : ℝ)} ∩ {ω | (fun s ↦ X (t₀ + s) ω) ∈ B}) =
      P {ω | X t₀ ω = (k : ℝ)} * consensusLaw f n (k : ℝ) B := by
  let A : Set (Fin (t₀ + 1) → ℝ) := {v | v (Fin.last t₀) = (k : ℝ)}
  have hA : MeasurableSet A := (measurableSet_singleton _).preimage (measurable_pi_apply _)
  exact hX.measure_inter_shift_of_prefix_eq_natCast ht₀ k hA (fun _ h ↦ h) hB

/-- Real-valued Markov shift identity at round `t₀ ≥ 1` conditioned on `{X t₀ = k}`. -/
theorem IsConsensusProcess.measureReal_eval_eq_inter_shift {f : ℝ → ℝ} {n : ℕ} {x₀ : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsConsensusProcess f n x₀ X P) {t₀ : ℕ} (ht₀ : 1 ≤ t₀) (k : ℕ)
    {B : Set (ℕ → ℝ)} (hB : MeasurableSet B) :
    P.real ({ω | X t₀ ω = (k : ℝ)} ∩ {ω | (fun s ↦ X (t₀ + s) ω) ∈ B}) =
      P.real {ω | X t₀ ω = (k : ℝ)} * (consensusLaw f n (k : ℝ)).real B := by
  let _ := hX.isProbabilityMeasure
  simp only [measureReal_def, hX.measure_eval_eq_inter_shift ht₀ k hB, ENNReal.toReal_mul]

/-- Law of total probability for the post-`t₀` shifted trajectory at any deterministic round
`t₀ ≥ 1`. -/
theorem IsConsensusProcess.measureReal_shift_eq_sum {f : ℝ → ℝ} {n : ℕ} {x₀ : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsConsensusProcess f n x₀ X P) {t₀ : ℕ} (ht₀ : 1 ≤ t₀)
    {B : Set (ℕ → ℝ)} (hB : MeasurableSet B) :
    P.real {ω | (fun s ↦ X (t₀ + s) ω) ∈ B} =
      ∑ k ∈ Finset.Iic n, P.real {ω | X t₀ ω = (k : ℝ)} * (consensusLaw f n (k : ℝ)).real B := by
  have hcoord := isConsensusProcess_coordProcess f n x₀
  rw [show ({ω : Ω | (fun s ↦ X (t₀ + s) ω) ∈ B}) =
      (fun ω t ↦ X t ω) ⁻¹' (shiftPath t₀ ⁻¹' B) from rfl,
    hX.measureReal_path_preimage (hB.preimage (measurable_shiftPath t₀))]
  have hae : (shiftPath t₀ ⁻¹' B : Set (ℕ → ℝ)) =ᵐ[consensusLaw f n x₀]
      ⋃ k ∈ Finset.Iic n, ({w | w t₀ = (k : ℝ)} ∩ shiftPath t₀ ⁻¹' B) := by
    filter_upwards [hcoord.exists_nat_eq_ae ht₀] with w ⟨k, hk, hEq⟩
    simp only [coordProcess_apply] at hEq
    simp only [mem_preimage, mem_iUnion, Finset.mem_Iic, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun hBw ↦ ⟨k, hk, hEq, hBw⟩, fun ⟨_, _, _, hBw⟩ ↦ hBw⟩
  rw [measureReal_congr hae, measureReal_biUnion_finset]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_eq : P.real {ω | X t₀ ω = (k : ℝ)} =
        (consensusLaw f n x₀).real {w | w t₀ = (k : ℝ)} :=
      hX.measureReal_path_preimage ((measurableSet_singleton _).preimage (measurable_pi_apply t₀))
    rw [hk_eq]
    have hstep := hcoord.measureReal_eval_eq_inter_shift ht₀ k hB
    simp only [coordProcess_apply] at hstep
    exact hstep
  · intro i _ j _ hij
    exact Set.disjoint_left.2 fun w h₁ h₂ ↦ hij (Nat.cast_injective (h₁.1.symm.trans h₂.1))
  · intro k _
    exact ((measurableSet_singleton _).preimage (measurable_pi_apply t₀)).inter
      (hB.preimage (measurable_shiftPath t₀))

/-- Markov shift at an `X_{t₁}`-measurable round `τ k ≥ t₁ ≥ 1`: on `{X t₁ = k}`, the post-`τ k`
trajectory has conditional law `(consensusLaw f n k)` shifted by `τ k - t₁` rounds. -/
theorem IsConsensusProcess.measureReal_eval_eq_inter_shift_tau {f : ℝ → ℝ} {n : ℕ} {x₀ : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsConsensusProcess f n x₀ X P) {t₁ : ℕ} (ht₁ : 1 ≤ t₁) (k : ℕ) {τ : ℕ → ℕ}
    (hτ : t₁ ≤ τ k) {B : Set (ℕ → ℝ)} (hB : MeasurableSet B) :
    P.real ({ω | X t₁ ω = (k : ℝ)} ∩ {ω | (fun s ↦ X (τ k + s) ω) ∈ B}) =
      P.real {ω | X t₁ ω = (k : ℝ)} *
        (consensusLaw f n (k : ℝ)).real {w | (fun s ↦ w (τ k - t₁ + s)) ∈ B} := by
  have hB' : MeasurableSet {w : ℕ → ℝ | (fun s ↦ w (τ k - t₁ + s)) ∈ B} :=
    hB.preimage (measurable_shiftPath (τ k - t₁))
  have hset : ({ω : Ω | (fun s ↦ X (τ k + s) ω) ∈ B} : Set Ω) =
      {ω | (fun s ↦ X (t₁ + (τ k - t₁ + s)) ω) ∈ B} := by
    ext ω
    simp only [mem_ofPred_eq, show ∀ s, τ k + s = t₁ + (τ k - t₁ + s) by omega]
  rw [hset]
  exact hX.measureReal_eval_eq_inter_shift ht₁ k hB'

/-- Markov shift at an `X_{t₁}`-measurable round `τ k ≥ t₁ ≥ 1` conditioned further on
`X (τ k) = j`: the post-`τ k` trajectory has conditional law `consensusLaw f n j`. -/
theorem IsConsensusProcess.measureReal_eval_eq_and_tau_eq_inter_shift {f : ℝ → ℝ} {n : ℕ}
    {x₀ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsConsensusProcess f n x₀ X P) {t₁ : ℕ} (ht₁ : 1 ≤ t₁) (k j : ℕ) {τ : ℕ → ℕ}
    (hτ : t₁ ≤ τ k) {B : Set (ℕ → ℝ)} (hB : MeasurableSet B) :
    P.real ({ω | X t₁ ω = (k : ℝ) ∧ X (τ k) ω = (j : ℝ)} ∩
        {ω | (fun s ↦ X (τ k + s) ω) ∈ B}) =
      P.real {ω | X t₁ ω = (k : ℝ) ∧ X (τ k) ω = (j : ℝ)} *
        (consensusLaw f n (j : ℝ)).real B := by
  let A : Set (Fin (τ k + 1) → ℝ) :=
    {v | v ⟨t₁, by omega⟩ = (k : ℝ) ∧ v (Fin.last (τ k)) = (j : ℝ)}
  have hA : MeasurableSet A :=
    ((measurableSet_singleton _).preimage (measurable_pi_apply _)).inter
      ((measurableSet_singleton _).preimage (measurable_pi_apply _))
  exact hX.measureReal_inter_shift_of_prefix_eq_natCast (ht₁.trans hτ) j hA (fun _ h ↦ h.2) hB

private lemma consensusLaw_eval_one (f : ℝ → ℝ) (n : ℕ) (x₀ : ℝ) {S : Set ℝ}
    (hS : MeasurableSet S) :
    consensusLaw f n x₀ {w | w 1 ∈ S} = Bin(ℝ, n, clampedUpdateProb f n x₀) S := by
  have h := (isConsensusProcess_coordProcess f n x₀).hasLaw_eval_one.map_eq
  rw [← h, Measure.map_apply (measurable_coordProcess 1) hS]
  congr 1
  ext w; simp

/-- One-step transition law conditioned on any measurable prefix event `A` of `(X 0, …, X t₀)`
(`t₀ ≥ 1`) fixing `X t₀ = k`. -/
theorem IsConsensusProcess.measure_prefix_inter_eval_succ {f : ℝ → ℝ} {n : ℕ} {x₀ : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsConsensusProcess f n x₀ X P) {t₀ : ℕ} (ht₀ : 1 ≤ t₀) (k : ℕ)
    {A : Set (Fin (t₀ + 1) → ℝ)} (hA : MeasurableSet A)
    (hAk : ∀ ω, (fun i : Fin (t₀ + 1) ↦ X i.1 ω) ∈ A → X t₀ ω = (k : ℝ))
    {S : Set ℝ} (hS : MeasurableSet S) :
    P (((fun ω (i : Fin (t₀ + 1)) ↦ X i.1 ω) ⁻¹' A) ∩ X (t₀ + 1) ⁻¹' S) =
      P ((fun ω (i : Fin (t₀ + 1)) ↦ X i.1 ω) ⁻¹' A) *
        Bin(ℝ, n, clampedUpdateProb f n (k : ℝ)) S := by
  have hB : MeasurableSet {w : ℕ → ℝ | w 1 ∈ S} := hS.preimage (measurable_pi_apply 1)
  have h := hX.measure_inter_shift_of_prefix_eq_natCast ht₀ k hA hAk hB
  rw [consensusLaw_eval_one f n (k : ℝ) hS] at h
  exact h

/-- Real-valued version of `measure_prefix_inter_eval_succ`. -/
theorem IsConsensusProcess.measureReal_prefix_inter_eval_succ {f : ℝ → ℝ} {n : ℕ} {x₀ : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsConsensusProcess f n x₀ X P) {t₀ : ℕ} (ht₀ : 1 ≤ t₀) (k : ℕ)
    {A : Set (Fin (t₀ + 1) → ℝ)} (hA : MeasurableSet A)
    (hAk : ∀ ω, (fun i : Fin (t₀ + 1) ↦ X i.1 ω) ∈ A → X t₀ ω = (k : ℝ))
    {S : Set ℝ} (hS : MeasurableSet S) :
    P.real (((fun ω (i : Fin (t₀ + 1)) ↦ X i.1 ω) ⁻¹' A) ∩ X (t₀ + 1) ⁻¹' S) =
      P.real ((fun ω (i : Fin (t₀ + 1)) ↦ X i.1 ω) ⁻¹' A) *
        Bin(ℝ, n, clampedUpdateProb f n (k : ℝ)).real S := by
  let _ := hX.isProbabilityMeasure
  simp only [measureReal_def, hX.measure_prefix_inter_eval_succ ht₀ k hA hAk hS, ENNReal.toReal_mul]

/-- Joint one-step probability `P(X t = k, X (t + 1) ∈ S) = P(X t = k) · Bin(ℝ, n, p_k)(S)` for
`t ≥ 1`. -/
theorem IsConsensusProcess.measure_eval_eq_inter_succ {f : ℝ → ℝ} {n : ℕ} {x₀ : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsConsensusProcess f n x₀ X P) {t : ℕ} (ht : 1 ≤ t) (k : ℕ)
    {S : Set ℝ} (hS : MeasurableSet S) :
    P (X t ⁻¹' {(k : ℝ)} ∩ X (t + 1) ⁻¹' S) =
      P (X t ⁻¹' {(k : ℝ)}) * Bin(ℝ, n, clampedUpdateProb f n (k : ℝ)) S := by
  let A : Set (Fin (t + 1) → ℝ) := {v | v (Fin.last t) = (k : ℝ)}
  have hA : MeasurableSet A := (measurableSet_singleton _).preimage (measurable_pi_apply _)
  exact hX.measure_prefix_inter_eval_succ ht k hA (fun _ h ↦ h) hS

/-- Real-valued joint one-step probability at round `t ≥ 1`. -/
theorem IsConsensusProcess.measureReal_eval_eq_inter_succ {f : ℝ → ℝ} {n : ℕ} {x₀ : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsConsensusProcess f n x₀ X P) {t : ℕ} (ht : 1 ≤ t) (k : ℕ)
    {S : Set ℝ} (hS : MeasurableSet S) :
    P.real (X t ⁻¹' {(k : ℝ)} ∩ X (t + 1) ⁻¹' S) =
      P.real (X t ⁻¹' {(k : ℝ)}) * Bin(ℝ, n, clampedUpdateProb f n (k : ℝ)).real S := by
  let _ := hX.isProbabilityMeasure
  simp only [measureReal_def, hX.measure_eval_eq_inter_succ ht k hS, ENNReal.toReal_mul]

/-- Joint probability at `t = 0`:
`P(X 0 = x₀, X 1 ∈ S) = Bin(ℝ, n, clampedUpdateProb f n x₀)(S)`. -/
theorem IsConsensusProcess.measure_eval_zero_inter_one {f : ℝ → ℝ} {n : ℕ} {x₀ : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsConsensusProcess f n x₀ X P) {S : Set ℝ} (hS : MeasurableSet S) :
    P (X 0 ⁻¹' {x₀} ∩ X 1 ⁻¹' S) = Bin(ℝ, n, clampedUpdateProb f n x₀) S := by
  have hae : (X 0 ⁻¹' {x₀} ∩ X 1 ⁻¹' S : Set Ω) =ᵐ[P] X 1 ⁻¹' S := by
    filter_upwards [hX.eval_zero_ae] with ω h0
    simp [h0]
  rw [measure_congr hae, ← Measure.map_apply_of_aemeasurable hX.hasLaw_eval_one.aemeasurable hS,
    hX.hasLaw_eval_one.map_eq]

/-- Real-valued joint probability at `t = 0`. -/
theorem IsConsensusProcess.measureReal_eval_zero_inter_one {f : ℝ → ℝ} {n : ℕ} {x₀ : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsConsensusProcess f n x₀ X P) {S : Set ℝ} (hS : MeasurableSet S) :
    P.real (X 0 ⁻¹' {x₀} ∩ X 1 ⁻¹' S) = Bin(ℝ, n, clampedUpdateProb f n x₀).real S := by
  simp only [measureReal_def, hX.measure_eval_zero_inter_one hS]

/-- Conditional expectation `n · f(z / n)` of the one-step binomial transition from `z ∈ [0, n]`. -/
theorem integral_map_cast_binomial_clampedUpdateProb {f : ℝ → ℝ}
    (hf : MapsTo f (Icc (0 : ℝ) 1) (Icc 0 1)) {n : ℕ} (hn : 1 ≤ n) {z : ℝ}
    (hz : z ∈ Icc (0 : ℝ) (n : ℝ)) :
    ∫ y : ℝ, y ∂Bin(ℝ, n, clampedUpdateProb f n z) = (n : ℝ) * f (z / (n : ℝ)) := by
  have h := integral_of_hasLaw_binomial (HasLaw.id (μ := Bin(ℝ, n, clampedUpdateProb f n z)))
  simpa [coe_clampedUpdateProb_of_mem_Icc hf hn hz, mul_comm] using h

/-- Conditional variance `n · f(z / n) · (1 - f(z / n))` of the one-step binomial transition from
`z ∈ [0, n]`. -/
theorem variance_map_cast_binomial_clampedUpdateProb {f : ℝ → ℝ}
    (hf : MapsTo f (Icc (0 : ℝ) 1) (Icc 0 1)) {n : ℕ} (hn : 1 ≤ n) {z : ℝ}
    (hz : z ∈ Icc (0 : ℝ) (n : ℝ)) :
    Var[id; Bin(ℝ, n, clampedUpdateProb f n z)] =
      (n : ℝ) * f (z / (n : ℝ)) * (1 - f (z / (n : ℝ))) := by
  rw [variance_id_map_cast_binomial, coe_clampedUpdateProb_of_mem_Icc hf hn hz]
  ring

/-- Two-sided Hoeffding tail inequality for `Bin(ℝ, n, p)`: for
`1 ≤ n`, `p ∈ [0, 1]`, and `x ≥ 0`,
`Bin(ℝ, n, p).real {y | x ≤ |y - n p|} ≤ 2 exp(-2 x^2 / n)`. -/
theorem measureReal_abs_sub_ge_map_cast_binomial {n : ℕ} (hn : 1 ≤ n) (p : unitInterval)
    {x : ℝ} (hx : 0 ≤ x) :
    Bin(ℝ, n, p).real {y : ℝ | x ≤ |y - (n : ℝ) * (p : ℝ)|} ≤
      2 * Real.exp (-2 * x ^ 2 / (n : ℝ)) := by
  let μ : Fin n → Measure ℕ := fun _ ↦ Ber((1 : ℕ), 0, p)
  let bitVal : ℕ → ℝ := fun k ↦ if k = 0 then 0 else 1
  let S : (Fin n → ℕ) → ℝ := fun ω ↦ ∑ i : Fin n, bitVal (ω i)
  have hS_meas : Measurable S :=
    Finset.measurable_sum _ fun i _ ↦
      (Measurable.of_discrete : Measurable bitVal).comp (measurable_pi_apply i)
  have hS_bd : HasBoundedDifferences S (fun _ : Fin n ↦ (1 : ℝ)) :=
    hasBoundedDifferences_sum_coord fun _ y y' ↦ by
      dsimp only [bitVal]; split_ifs <;> norm_num
  have hcoord (i : Fin n) : HasLaw (fun ω : Fin n → ℕ ↦ ω i) (μ i) (Measure.pi μ) :=
    (measurePreserving_eval μ i).hasLaw
  have hsum : HasLaw (fun ω : Fin n → ℕ ↦ ∑ i, ω i) Bin(n, p) (Measure.pi μ) := by
    simpa only [Fintype.card_fin, id_eq] using
      iIndepFun.hasLaw_sum_bernoulli
        (iIndepFun_pi (μ := μ) (fun _ ↦ aemeasurable_id)) hcoord
  have hcast : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, n, p) Bin(n, p) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  have hsumCast : HasLaw (fun ω : Fin n → ℕ ↦ ∑ i : Fin n, (ω i : ℝ))
      Bin(ℝ, n, p) (Measure.pi μ) := by
    simpa only [Function.comp_def, Nat.cast_sum] using hcast.comp hsum
  have hae_le : ∀ i : Fin n, ∀ᵐ ω ∂Measure.pi μ, ω i ≤ 1 := fun i ↦ by
    have hi : HasLaw (fun ω : Fin n → ℕ ↦ ω i) Bin(1, p) (Measure.pi μ) := by
      simpa only [μ, binomial_one_eq_bernoulliMeasure] using hcoord i
    exact ae_le_of_hasLaw_binomial hi
  have hS_ae : S =ᵐ[Measure.pi μ] fun ω ↦ ∑ i : Fin n, (ω i : ℝ) := by
    filter_upwards [ae_all_iff.2 hae_le] with ω hω
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := hω i
    interval_cases (ω i) <;> simp [bitVal]
  have hS_law : HasLaw S Bin(ℝ, n, p) (Measure.pi μ) := hsumCast.congr hS_ae
  have hmean : ∫ y, S y ∂Measure.pi μ = (n : ℝ) * (p : ℝ) := by
    simpa only [mul_comm] using integral_of_hasLaw_binomial hS_law
  have htail := hS_bd.measureReal_abs_sub_integral_ge_le μ hS_meas hx
  have hset_meas : MeasurableSet {y : ℝ | x ≤ |y - (n : ℝ) * (p : ℝ)|} :=
    measurableSet_Ici.preimage ((measurable_id.sub measurable_const).norm)
  have hprob : (Measure.pi μ).real {ω | x ≤ |S ω - ∫ y, S y ∂Measure.pi μ|} =
      Bin(ℝ, n, p).real {y : ℝ | x ≤ |y - (n : ℝ) * (p : ℝ)|} := by
    rw [hmean, ← hS_law.map_eq, map_measureReal_apply hS_meas hset_meas]
    rfl
  have hnpos : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn).ne'
  have hsum : (∑ _i : Fin n, (1 : ℝ) ^ 2) = (n : ℝ) := by simp
  have hdiv : -2 * x ^ 2 / (∑ _i : Fin n, (1 : ℝ) ^ 2) = -2 * x ^ 2 / (n : ℝ) := by
    rw [div_eq_div_iff (hsum ▸ hnpos) hnpos, hsum]
  rwa [hprob, hdiv] at htail

/-- Conditional one-step Hoeffding bound on any measurable prefix event `A` of `(X 0, …, X t₀)`
(`t₀ ≥ 1`): `P((X 0, …, X t₀) ∈ A ∧ |X_{t₀+1} - n f(X_{t₀}/n)| ≥ x) ≤ 2 exp(-2 x^2 / n) P(...)`. -/
theorem IsConsensusProcess.measureReal_prefix_inter_abs_sub_ge_le {f : ℝ → ℝ}
    (hf : MapsTo f (Icc (0 : ℝ) 1) (Icc 0 1)) {n : ℕ} (hn : 1 ≤ n) {x₀ : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsConsensusProcess f n x₀ X P) {t₀ : ℕ} (ht₀ : 1 ≤ t₀)
    {A : Set (Fin (t₀ + 1) → ℝ)} (hA : MeasurableSet A) {x : ℝ} (hx : 0 ≤ x) :
    P.real (((fun ω (i : Fin (t₀ + 1)) ↦ X i.1 ω) ⁻¹' A) ∩
        {ω | x ≤ |X (t₀ + 1) ω - (n : ℝ) * f (X t₀ ω / (n : ℝ))|}) ≤
      2 * Real.exp (-2 * x ^ 2 / (n : ℝ)) *
        P.real ((fun ω (i : Fin (t₀ + 1)) ↦ X i.1 ω) ⁻¹' A) := by
  have hcoord := isConsensusProcess_coordProcess f n x₀
  let prefR : (ℕ → ℝ) → (Fin (t₀ + 1) → ℝ) := fun w i ↦ w i.1
  have hprefR : Measurable prefR := measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1
  let S_k (k : ℕ) : Set ℝ := {y | x ≤ |y - (n : ℝ) * f ((k : ℝ) / (n : ℝ))|}
  have hS_meas (k : ℕ) : MeasurableSet (S_k k) :=
    measurableSet_Ici.preimage ((measurable_id.sub measurable_const).norm)
  set E₀ : Set (ℕ → ℝ) := prefR ⁻¹' A
  set D₀ : Set (ℕ → ℝ) := {w | x ≤ |w (t₀ + 1) - (n : ℝ) * f (w t₀ / (n : ℝ))|}
  have hae_ED : (E₀ ∩ D₀ : Set (ℕ → ℝ)) =ᵐ[consensusLaw f n x₀]
      ⋃ k ∈ Finset.Iic n, ((E₀ ∩ {w | w t₀ = (k : ℝ)}) ∩ (fun w ↦ w (t₀ + 1)) ⁻¹' S_k k) := by
    filter_upwards [hcoord.exists_nat_eq_ae ht₀] with w ⟨k, hk, hEq⟩
    simp only [coordProcess_apply] at hEq
    simp only [D₀, S_k, mem_inter_iff, mem_ofPred_eq, mem_iUnion, Finset.mem_Iic,
      mem_preimage]
    refine ⟨fun ⟨hE, hD⟩ ↦ ⟨k, hk, ⟨hE, hEq⟩, by rwa [hEq] at hD⟩, ?_⟩
    rintro ⟨j, _, ⟨hE, hEj⟩, hSj⟩
    exact ⟨hE, by rwa [hEj]⟩
  have hae_E : E₀ =ᵐ[consensusLaw f n x₀]
      ⋃ k ∈ Finset.Iic n, (E₀ ∩ {w | w t₀ = (k : ℝ)}) := by
    filter_upwards [hcoord.exists_nat_eq_ae ht₀] with w ⟨k, hk, hEq⟩
    simp only [coordProcess_apply] at hEq
    simp only [mem_iUnion, Finset.mem_Iic, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun hE ↦ ⟨k, hk, hE, hEq⟩, fun ⟨_, _, hE, _⟩ ↦ hE⟩
  have hE_eq : P.real ((fun ω (i : Fin (t₀ + 1)) ↦ X i.1 ω) ⁻¹' A) =
      (consensusLaw f n x₀).real E₀ := hX.measureReal_path_preimage (hA.preimage hprefR)
  have hED_eq : P.real (((fun ω (i : Fin (t₀ + 1)) ↦ X i.1 ω) ⁻¹' A) ∩
        {ω | x ≤ |X (t₀ + 1) ω - (n : ℝ) * f (X t₀ ω / (n : ℝ))|}) =
      (consensusLaw f n x₀).real (E₀ ∩ D₀) := by
    let _ := hX.isProbabilityMeasure
    have hU_meas : MeasurableSet (⋃ k ∈ Finset.Iic n,
        ((E₀ ∩ {w | w t₀ = (k : ℝ)}) ∩ (fun w ↦ w (t₀ + 1)) ⁻¹' S_k k)) :=
      Finset.measurableSet_biUnion _ fun k _ ↦
        ((hA.preimage hprefR).inter ((measurableSet_singleton _).preimage
          (measurable_pi_apply t₀))).inter ((hS_meas k).preimage (measurable_pi_apply (t₀ + 1)))
    have hae_pull : (((fun ω (i : Fin (t₀ + 1)) ↦ X i.1 ω) ⁻¹' A) ∩
        {ω | x ≤ |X (t₀ + 1) ω - (n : ℝ) * f (X t₀ ω / (n : ℝ))|} : Set Ω) =ᵐ[P]
        (fun ω t ↦ X t ω) ⁻¹' (⋃ k ∈ Finset.Iic n,
          ((E₀ ∩ {w | w t₀ = (k : ℝ)}) ∩ (fun w ↦ w (t₀ + 1)) ⁻¹' S_k k)) := by
      filter_upwards [hX.exists_nat_eq_ae ht₀] with ω ⟨k, hk, hEq⟩
      simp only [E₀, prefR, S_k, mem_inter_iff, mem_preimage, mem_ofPred_eq,
        mem_iUnion, Finset.mem_Iic]
      refine ⟨fun ⟨hE, hD⟩ ↦ ⟨k, hk, ⟨hE, hEq⟩, by rwa [hEq] at hD⟩, ?_⟩
      rintro ⟨j, _, ⟨hE, hEj⟩, hSj⟩
      exact ⟨hE, by rwa [hEj]⟩
    rw [measureReal_congr hae_pull, hX.measureReal_path_preimage hU_meas,
      ← measureReal_congr hae_ED]
  rw [hED_eq, hE_eq, measureReal_congr hae_ED, measureReal_congr hae_E,
    measureReal_biUnion_finset, measureReal_biUnion_finset, Finset.mul_sum]
  · refine Finset.sum_le_sum fun k hk ↦ ?_
    let A_k : Set (Fin (t₀ + 1) → ℝ) := A ∩ {v | v (Fin.last t₀) = (k : ℝ)}
    have hA_k : MeasurableSet A_k :=
      hA.inter ((measurableSet_singleton _).preimage (measurable_pi_apply _))
    have hstep := hcoord.measureReal_prefix_inter_eval_succ ht₀ k hA_k (fun _ h ↦ h.2) (hS_meas k)
    have hc : coordProcess (t₀ + 1) = fun w ↦ w (t₀ + 1) := funext (coordProcess_apply (t₀ + 1))
    simp only [coordProcess_apply, hc] at hstep
    have hk_mem : (k : ℝ) ∈ Icc (0 : ℝ) (n : ℝ) :=
      ⟨Nat.cast_nonneg k, Nat.cast_le.2 (Finset.mem_Iic.1 hk)⟩
    have hhoeff := measureReal_abs_sub_ge_map_cast_binomial hn (clampedUpdateProb f n (k : ℝ)) hx
    rw [coe_clampedUpdateProb_of_mem_Icc hf hn hk_mem] at hhoeff
    calc (consensusLaw f n x₀).real
          ((E₀ ∩ {w | w t₀ = (k : ℝ)}) ∩ (fun w ↦ w (t₀ + 1)) ⁻¹' S_k k)
        = (consensusLaw f n x₀).real (E₀ ∩ {w | w t₀ = (k : ℝ)}) *
            Bin(ℝ, n, clampedUpdateProb f n (k : ℝ)).real (S_k k) := hstep
      _ ≤ (consensusLaw f n x₀).real (E₀ ∩ {w | w t₀ = (k : ℝ)}) *
            (2 * Real.exp (-2 * x ^ 2 / (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hhoeff measureReal_nonneg
      _ = 2 * Real.exp (-2 * x ^ 2 / (n : ℝ)) *
            (consensusLaw f n x₀).real (E₀ ∩ {w | w t₀ = (k : ℝ)}) := mul_comm _ _
  · intro i _ j _ hij
    exact Set.disjoint_left.2 fun w h₁ h₂ ↦ hij (Nat.cast_injective (h₁.2.symm.trans h₂.2))
  · intro k _
    exact (hA.preimage hprefR).inter ((measurableSet_singleton _).preimage (measurable_pi_apply t₀))
  · intro i _ j _ hij
    exact Set.disjoint_left.2 fun w h₁ h₂ ↦ hij (Nat.cast_injective (h₁.1.2.symm.trans h₂.1.2))
  · intro k _
    exact ((hA.preimage hprefR).inter ((measurableSet_singleton _).preimage
      (measurable_pi_apply t₀))).inter ((hS_meas k).preimage (measurable_pi_apply (t₀ + 1)))

/-- Unconditional one-step Hoeffding concentration bound (`\label{inequ:middlephase1}`, line 834):
for `t : ℕ`, `1 ≤ n`, `x₀ ∈ [0, n]`, and `x ≥ 0`,
`P(|X_{t+1} - n f(X_t / n)| ≥ x) ≤ 2 exp(-2 x^2 / n)`. -/
theorem IsConsensusProcess.measureReal_abs_sub_ge_le {f : ℝ → ℝ}
    (hf : MapsTo f (Icc (0 : ℝ) 1) (Icc 0 1)) {n : ℕ} (hn : 1 ≤ n) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Icc (0 : ℝ) (n : ℝ)) {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    {P : Measure Ω} (hX : IsConsensusProcess f n x₀ X P) (t : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | x ≤ |X (t + 1) ω - (n : ℝ) * f (X t ω / (n : ℝ))|} ≤
      2 * Real.exp (-2 * x ^ 2 / (n : ℝ)) := by
  let _ := hX.isProbabilityMeasure
  cases t with
  | zero =>
    set S : Set ℝ := {y | x ≤ |y - (n : ℝ) * f (x₀ / (n : ℝ))|}
    have hS : MeasurableSet S :=
      measurableSet_Ici.preimage ((measurable_id.sub measurable_const).norm)
    have hae : ({ω | x ≤ |X 1 ω - (n : ℝ) * f (X 0 ω / (n : ℝ))|} : Set Ω) =ᵐ[P] X 1 ⁻¹' S := by
      filter_upwards [hX.eval_zero_ae] with ω h0; simp [S, h0]
    rw [measureReal_congr hae, measureReal_def,
      ← Measure.map_apply_of_aemeasurable hX.hasLaw_eval_one.aemeasurable hS,
      hX.hasLaw_eval_one.map_eq, ← measureReal_def]
    have hhoeff := measureReal_abs_sub_ge_map_cast_binomial hn (clampedUpdateProb f n x₀) hx
    rwa [coe_clampedUpdateProb_of_mem_Icc hf hn hx₀] at hhoeff
  | succ s =>
    have h := hX.measureReal_prefix_inter_abs_sub_ge_le hf hn (Nat.succ_pos s)
      (A := Set.univ) MeasurableSet.univ hx
    simpa only [preimage_univ, univ_inter, probReal_univ, mul_one] using h

end Papers.arxiv_2605_19131
