module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Continelli, Jan Haskovec, Cristina
   Pignotti, "Consensus and flocking with transmission and reaction delays", arXiv:2604.18848,
   https://arxiv.org/abs/2604.18848, DOI: https://doi.org/10.1016/j.nonrwa.2026.104776. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.RetardedEquation
public import Papers.arxiv_2604_18848.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global Well-Posedness and Cucker--Smale Influence Weight

Global existence and uniqueness of solutions by the method of steps for the first-order delayed
Hegselmann--Krause system (`\eqref{hkp}`--`\eqref{incond}`, TeX line 182) and the second-order
delayed Cucker--Smale system (`\eqref{CS1}`--`\eqref{CS:incomp}`), together with the retarded
functional differential equation bridge (`PaperLib.Analysis.ODE.RetardedEquation`) and
verification of the Cucker--Smale power-law influence weight `\psi(s) = (1 + s)^{-\alpha}`.

## Main declarations

* `Papers.arxiv_2604_18848.exists_firstOrderDelaySol`,
  `Papers.arxiv_2604_18848.eqOn_firstOrderDelaySol`: global existence and uniqueness on
  $[-\tau, \infty)$ for the delayed Hegselmann--Krause system with $0 < \sigma \le \tau$.
* `Papers.arxiv_2604_18848.firstOrderDelayField`,
  `Papers.arxiv_2604_18848.isFirstOrderDelaySol_of_isGlobalRetardedSol`,
  `Papers.arxiv_2604_18848.isRetardedLipschitz_firstOrderDelayField_const`,
  `Papers.arxiv_2604_18848.exists_firstOrderDelaySol_const`,
  `Papers.arxiv_2604_18848.eqOn_firstOrderDelaySol_const`: connection to
  `ODE.IsGlobalRetardedSol` and `ODE.IsRetardedLipschitz` giving global existence and uniqueness
  for $\psi \equiv 1$ across $0 \le \sigma \le \tau$ (including $\sigma = 0$).
* `Papers.arxiv_2604_18848.exists_secondOrderDelaySol`,
  `Papers.arxiv_2604_18848.eqOn_secondOrderDelaySol`: global existence and uniqueness on
  $[-\tau, \infty)$ for the delayed Cucker--Smale system with $0 < \sigma \le \tau$.
* `Papers.arxiv_2604_18848.isInfluenceFn_one_add_rpow_neg`: admissibility of the Cucker--Smale
  power-law weight $\psi(s) = (1 + s)^{-\alpha}$ for $\alpha \ge 0$.

## Source correspondence

* `TransReactDelay_April_20_2026.tex`: Section 1 (`\eqref{hkp}`--`\eqref{incond}`, line 182;
  `\eqref{CS1}`--`\eqref{CS:incomp}`; power-law weight $\psi(s) = (1 + s)^{-\alpha}$, line 332).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2604_18848

open Filter MeasureTheory Set Topology

/-! ### 1. Method-of-Steps Helpers and First-Order Well-Posedness -/

section FirstOrderWellPosedness

private lemma continuousOn_sum_finset {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) (f : ι → ℝ → E) (S : Set ℝ) (hf : ∀ j ∈ s, ContinuousOn (f j) S) :
    ContinuousOn (fun t ↦ ∑ j ∈ s, f j t) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma Icc_mem_nhdsWithin_Ici_of_lt {a b t : ℝ} (hb : t < b) :
    Set.Icc a b ∈ 𝓝[Set.Ici a] t :=
  mem_nhdsWithin.mpr ⟨Set.Iio b, isOpen_Iio, mem_Iio.mpr hb, fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1.le⟩⟩

private lemma continuousOn_shift_Icc {E : Type*} [TopologicalSpace E] {f : ℝ → E}
    {σ δ τ a b : ℝ} (ha : 0 ≤ a) (hδτ : δ ≤ τ) (hσδ : σ ≤ δ)
    (hf : ContinuousOn f (Set.Icc (-τ) (b - σ))) :
    ContinuousOn (fun t : ℝ ↦ f (t - δ)) (Set.Icc a b) :=
  hf.comp (continuousOn_id.sub continuousOn_const)
    fun _ ht ↦ ⟨by linarith [ha, ht.1, hδτ], by linarith [ht.2, hσδ]⟩

private lemma continuousOn_commRate_Icc {N : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {ψ : ℝ → ℝ} (hcont : ContinuousOn ψ (Set.Ici 0)) {σ τ a b : ℝ} (hστ : σ ≤ τ)
    (ha : 0 ≤ a) {x : Fin N → ℝ → E}
    (hx : ∀ i : Fin N, ContinuousOn (x i) (Set.Icc (-τ) (b - σ))) (i j : Fin N) :
    ContinuousOn (commRate N ψ x σ τ i j) (Set.Icc a b) := by
  have hx_sig := continuousOn_shift_Icc ha hστ le_rfl (hx i)
  have hx_tau := continuousOn_shift_Icc ha le_rfl hστ (hx j)
  have hcomm_eq : commRate N ψ x σ τ i j =
      fun t ↦ (1 / ((N : ℝ) - 1)) * ψ ‖x i (t - σ) - x j (t - τ)‖ := by
    ext t; exact commRate_def N ψ x σ τ i j t
  rw [hcomm_eq]
  exact continuousOn_const.mul (hcont.comp (hx_sig.sub hx_tau).norm fun _ _ ↦ norm_nonneg _)

private noncomputable def firstOrderRhs (N : ℕ) (ψ : ℝ → ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (x : Fin N → ℝ → E) (σ τ : ℝ)
    (i : Fin N) (t : ℝ) : E :=
  ∑ j ∈ Finset.univ.erase i, commRate N ψ x σ τ i j t • (x j (t - τ) - x i (t - σ))

private lemma continuousOn_firstOrderRhs_Icc {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ψ : ℝ → ℝ}
    (hcont : ContinuousOn ψ (Set.Ici 0)) {σ τ a b : ℝ} (hστ : σ ≤ τ) (ha : 0 ≤ a)
    {x : Fin N → ℝ → E} (hx : ∀ i : Fin N, ContinuousOn (x i) (Set.Icc (-τ) (b - σ)))
    (i : Fin N) : ContinuousOn (firstOrderRhs N ψ x σ τ i) (Set.Icc a b) :=
  continuousOn_sum_finset _ _ _ fun j _ ↦
    (continuousOn_commRate_Icc hcont hστ ha hx i j).smul
      ((continuousOn_shift_Icc ha le_rfl hστ (hx j)).sub
        (continuousOn_shift_Icc ha hστ le_rfl (hx i)))

private lemma continuousOn_firstOrderRhs_Ici {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ψ : ℝ → ℝ}
    (hcont : ContinuousOn ψ (Set.Ici 0)) {σ τ : ℝ} (hστ : σ ≤ τ)
    {x : Fin N → ℝ → E} (hx : ∀ i : Fin N, ContinuousOn (x i) (Set.Ici (-τ))) (i : Fin N) :
    ContinuousOn (firstOrderRhs N ψ x σ τ i) (Set.Ici 0) := fun t ht ↦ by
  have ht0 : 0 ≤ t := ht
  have hc := continuousOn_firstOrderRhs_Icc (a := 0) (b := t + 1) hcont hστ le_rfl
    (fun j ↦ (hx j).mono Set.Icc_subset_Ici_self) i
  exact (hc t ⟨ht0,
    by linarith⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsWithin_Ici_of_lt (by linarith))

private noncomputable def extendStep {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (σ : ℝ) (k : ℕ)
    (prev rhs : Fin N → ℝ → E) : Fin N → ℝ → E :=
  fun i t ↦ if t ≤ (k : ℝ) * σ then prev i t
    else prev i ((k : ℝ) * σ) + ∫ r in ((k : ℝ) * σ)..t, rhs i r

private lemma extendStep_of_le {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {σ : ℝ} {k : ℕ}
    {prev rhs : Fin N → ℝ → E} {i : Fin N} {t : ℝ} (ht : t ≤ (k : ℝ) * σ) :
    extendStep σ k prev rhs i t = prev i t := by simp [extendStep, ht]

private lemma extendStep_of_ge {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {σ : ℝ} {k : ℕ}
    {prev rhs : Fin N → ℝ → E} {i : Fin N} {t : ℝ} (ht : (k : ℝ) * σ ≤ t) :
    extendStep σ k prev rhs i t =
      prev i ((k : ℝ) * σ) + ∫ r in ((k : ℝ) * σ)..t, rhs i r := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp [extendStep]
  · simp [extendStep, not_le.mpr hlt]

private lemma continuousOn_extendStep {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {σ τ : ℝ} (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) {k : ℕ}
    {prev rhs : Fin N → ℝ → E} {i : Fin N}
    (hprev : ContinuousOn (prev i) (Set.Icc (-τ) ((k : ℝ) * σ)))
    (hrhs : ContinuousOn (rhs i) (Set.Icc ((k : ℝ) * σ) (((k + 1 : ℕ) : ℝ) * σ))) :
    ContinuousOn (extendStep σ k prev rhs i) (Set.Icc (-τ) (((k + 1 : ℕ) : ℝ) * σ)) := by
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) * σ := mul_nonneg (Nat.cast_nonneg k) hσ
  have hk_le : (k : ℝ) * σ ≤ ((k + 1 : ℕ) : ℝ) * σ := by push_cast; nlinarith
  have h1 : ContinuousOn (extendStep σ k prev rhs i) (Set.Icc (-τ) ((k : ℝ) * σ)) :=
    hprev.congr fun t ht ↦ extendStep_of_le ht.2
  have hp := intervalIntegral.continuousOn_primitive_interval
    (by rw [Set.uIcc_of_le hk_le]; exact hrhs.integrableOn_Icc (μ := volume))
  rw [Set.uIcc_of_le hk_le] at hp
  have h2 : ContinuousOn (extendStep σ k prev rhs i)
      (Set.Icc ((k : ℝ) * σ) (((k + 1 : ℕ) : ℝ) * σ)) :=
    (continuousOn_const.add hp).congr fun t ht ↦ extendStep_of_ge ht.1
  rw [← Set.Icc_union_Icc_eq_Icc (by linarith) hk_le]
  exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc

private lemma integral_extendStep {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : ℝ} (hσ : 0 ≤ σ) {k : ℕ} {prev rhs : Fin N → ℝ → E}
    {rhsFull : ℝ → E} {i : Fin N} {init : E}
    (hprev : ∀ t ∈ Set.Icc 0 ((k : ℝ) * σ), prev i t = init + ∫ r in (0 : ℝ)..t, rhsFull r)
    (hfull : ContinuousOn rhsFull (Set.Icc 0 (((k + 1 : ℕ) : ℝ) * σ)))
    (heq : Set.EqOn (rhs i) rhsFull (Set.Icc ((k : ℝ) * σ) (((k + 1 : ℕ) : ℝ) * σ))) :
    ∀ t ∈ Set.Icc 0 (((k + 1 : ℕ) : ℝ) * σ),
      extendStep σ k prev rhs i t = init + ∫ r in (0 : ℝ)..t, rhsFull r := by
  intro t ht
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) * σ := mul_nonneg (Nat.cast_nonneg k) hσ
  rcases le_total t ((k : ℝ) * σ) with htk | hkt
  · rw [extendStep_of_le htk]; exact hprev t ⟨ht.1, htk⟩
  · rw [extendStep_of_ge hkt, hprev ((k : ℝ) * σ) ⟨hk_nonneg, le_rfl⟩]
    have hcongr : ∫ r in ((k : ℝ) * σ)..t, rhs i r = ∫ r in ((k : ℝ) * σ)..t, rhsFull r :=
      intervalIntegral.integral_congr fun r hr ↦ by
        rw [Set.uIcc_of_le hkt] at hr; exact heq ⟨hr.1, hr.2.trans ht.2⟩
    have hint1 : IntervalIntegrable rhsFull volume 0 ((k : ℝ) * σ) :=
      (hfull.mono (Set.uIcc_of_le hk_nonneg ▸
        Set.Icc_subset_Icc_right (by push_cast; nlinarith))).intervalIntegrable
    have hint2 : IntervalIntegrable rhsFull volume ((k : ℝ) * σ) t :=
      (hfull.mono (Set.uIcc_of_le hkt ▸ Set.Icc_subset_Icc hk_nonneg ht.2)).intervalIntegrable
    rw [hcongr, add_assoc, intervalIntegral.integral_add_adjacent_intervals hint1 hint2]

private noncomputable def assembleSteps {N : ℕ} {E : Type*}
    (σ : ℝ) (seq : ℕ → Fin N → ℝ → E) (i : Fin N) (t : ℝ) : E :=
  if t ≤ 0 then seq 0 i t else seq (Nat.floor (t / σ) + 1) i t

private lemma assembleSteps_eq_of_le {N : ℕ} {E : Type*} {σ : ℝ} (hσ : 0 < σ)
    (seq : ℕ → Fin N → ℝ → E)
    (hstab : ∀ m n : ℕ, m ≤ n → ∀ i : Fin N, ∀ t ≤ (m : ℝ) * σ, seq n i t = seq m i t)
    (m : ℕ) {i : Fin N} {t : ℝ} (ht : t ≤ (m : ℝ) * σ) :
    assembleSteps σ seq i t = seq m i t := by
  by_cases ht0 : t ≤ 0
  · simp only [assembleSteps, ht0, ↓reduceIte]
    exact (hstab 0 m (Nat.zero_le m) i t (by simpa using ht0)).symm
  · simp only [assembleSteps, ht0, ↓reduceIte]
    set k := Nat.floor (t / σ) + 1
    have hk_gt : t < (k : ℝ) * σ :=
      (div_lt_iff₀ hσ).mp (by push_cast [k]; exact Nat.lt_floor_add_one (t / σ))
    rcases le_total k m with hkm | hmk
    · exact (hstab k m hkm i t hk_gt.le).symm
    · exact hstab m k hmk i t ht

private lemma continuousOn_assembleSteps {N : ℕ} {E : Type*} [TopologicalSpace E]
    {σ : ℝ} (hσ : 0 < σ) (τ : ℝ) (seq : ℕ → Fin N → ℝ → E)
    (hstab : ∀ m n : ℕ, m ≤ n → ∀ i : Fin N, ∀ t ≤ (m : ℝ) * σ, seq n i t = seq m i t)
    (i : Fin N) (hcont : ∀ k : ℕ, ContinuousOn (seq k i) (Set.Icc (-τ) ((k : ℝ) * σ))) :
    ContinuousOn (assembleSteps σ seq i) (Set.Ici (-τ)) := by
  intro t ht
  obtain ⟨m, hm⟩ := exists_nat_gt (max t 0 / σ)
  have htm : t < (m : ℝ) * σ := (le_max_left t 0).trans_lt ((div_lt_iff₀ hσ).mp hm)
  exact ((hcont m).congr (fun _ hs ↦ assembleSteps_eq_of_le hσ seq hstab m hs.2)
    t ⟨ht, htm.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsWithin_Ici_of_lt htm)

private lemma integral_assembleSteps_of_step {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : ℝ} (hσ : 0 < σ) (seq : ℕ → Fin N → ℝ → E)
    (hstab : ∀ m n : ℕ, m ≤ n → ∀ i : Fin N, ∀ t ≤ (m : ℝ) * σ, seq n i t = seq m i t)
    {g : ℝ → E} {init : E} {i : Fin N}
    (hstep : ∀ k : ℕ, ∀ t ∈ Set.Icc 0 ((k : ℝ) * σ),
      seq k i t = init + ∫ r in (0 : ℝ)..t, g r)
    {t : ℝ} (ht : 0 ≤ t) :
    assembleSteps σ seq i t = init + ∫ r in (0 : ℝ)..t, g r := by
  obtain ⟨k, hk⟩ := exists_nat_gt (t / σ)
  have htk : t < (k : ℝ) * σ := (div_lt_iff₀ hσ).mp hk
  rw [assembleSteps_eq_of_le hσ seq hstab k htk.le]
  exact hstep k t ⟨ht, htk.le⟩

private lemma hasDerivAt_of_eq_integral_Ici {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f g : ℝ → E} {init : E} (hg : ContinuousOn g (Set.Ici 0))
    (hint : ∀ t ≥ 0, f t = init + ∫ r in (0 : ℝ)..t, g r) {t : ℝ} (ht : 0 < t) :
    HasDerivAt f (g t) t := by
  have hint_ab : IntervalIntegrable g volume 0 t :=
    (hg.mono (Set.uIcc_of_le ht.le ▸ Set.Icc_subset_Ici_self)).intervalIntegrable
  have hg_Icc : ContinuousOn g (Set.Icc 0 (t + 1)) := hg.mono Set.Icc_subset_Ici_self
  have hmeas : StronglyMeasurableAtFilter g (𝓝 t) :=
    (hg_Icc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t).filter_mono
      (le_inf le_rfl (Filter.le_principal_iff.mpr (Icc_mem_nhds ht (by linarith))))
  have hd : HasDerivAt (fun u ↦ init + ∫ r in (0 : ℝ)..u, g r) (g t) t :=
    (intervalIntegral.integral_hasDerivAt_right hint_ab hmeas
      ((hg t ht.le).continuousAt (Ici_mem_nhds ht))).const_add init
  exact hd.congr_of_eventuallyEq (Filter.eventually_of_mem (Ici_mem_nhds ht) fun u hu ↦ hint u hu)

private lemma integral_eq_init_add_of_hasDerivAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f g : ℝ → E} {init : E} {τ : ℝ} (hτ : 0 ≤ τ)
    (hf : ContinuousOn f (Set.Ici (-τ))) (hg : ContinuousOn g (Set.Ici 0))
    (hf0 : f 0 = init) (hderiv : ∀ r > 0, HasDerivAt f (g r) r) {t : ℝ} (ht : 0 ≤ t) :
    f t = init + ∫ r in (0 : ℝ)..t, g r := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (hf.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr (neg_nonpos.mpr hτ))))
    (fun r hr ↦ hderiv r hr.1)
    (hg.mono (Set.uIcc_of_le ht ▸ Set.Icc_subset_Ici_self)).intervalIntegrable
  rw [hftc, hf0]; abel

private lemma eqOn_Ici_of_eqOn_step {E : Type*} {f₁ f₂ : ℝ → E} {σ τ : ℝ} (hσ : 0 < σ)
    (hstep : ∀ k : ℕ, Set.EqOn f₁ f₂ (Set.Icc (-τ) ((k : ℝ) * σ))) :
    Set.EqOn f₁ f₂ (Set.Ici (-τ)) := fun t ht ↦ by
  obtain ⟨k, hk⟩ := exists_nat_gt (max t 0 / σ)
  have htk : t < (k : ℝ) * σ := (le_max_left t 0).trans_lt ((div_lt_iff₀ hσ).mp hk)
  exact hstep k ⟨ht, htk.le⟩

private noncomputable def firstOrderStepSeq (N : ℕ) (ψ : ℝ → ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (σ τ : ℝ) (x0 : Fin N → ℝ → E) :
    ℕ → Fin N → ℝ → E
  | 0 => fun i t ↦ if t ≤ 0 then x0 i t else x0 i 0
  | k + 1 =>
      let prev := firstOrderStepSeq N ψ σ τ x0 k
      extendStep σ k prev (firstOrderRhs N ψ prev σ τ)

private lemma firstOrderStepSeq_stab {N : ℕ} (ψ : ℝ → ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {σ : ℝ} (hσ : 0 ≤ σ) (τ : ℝ)
    (x0 : Fin N → ℝ → E) {m n : ℕ} (hmn : m ≤ n) {i : Fin N} {t : ℝ}
    (ht : t ≤ (m : ℝ) * σ) :
    firstOrderStepSeq N ψ σ τ x0 n i t = firstOrderStepSeq N ψ σ τ x0 m i t := by
  induction hmn with
  | refl => rfl
  | @step n hmn ih =>
      have hle : t ≤ (n : ℝ) * σ := ht.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) hσ)
      rw [firstOrderStepSeq, extendStep_of_le hle, ih]

private lemma continuousOn_firstOrderStepSeq {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ψ : ℝ → ℝ}
    (hcont : ContinuousOn ψ (Set.Ici 0)) {σ τ : ℝ} (hσ : 0 ≤ σ) (hστ : σ ≤ τ)
    {x0 : Fin N → ℝ → E} (hx0 : ∀ i : Fin N, ContinuousOn (x0 i) (Set.Icc (-τ) 0)) :
    ∀ k : ℕ, ∀ i : Fin N,
      ContinuousOn (firstOrderStepSeq N ψ σ τ x0 k i) (Set.Icc (-τ) ((k : ℝ) * σ)) := by
  intro k
  induction k with
  | zero =>
      intro i
      simpa only [Nat.cast_zero, zero_mul] using
        (hx0 i).congr fun t (ht : t ∈ Set.Icc (-τ) 0) ↦ by simp [firstOrderStepSeq, ht.2]
  | @succ k ih =>
      intro i
      have hb : ((k + 1 : ℕ) : ℝ) * σ - σ = (k : ℝ) * σ := by push_cast; ring
      exact continuousOn_extendStep hσ (hσ.trans hστ) (ih i)
        (continuousOn_firstOrderRhs_Icc hcont hστ (mul_nonneg (Nat.cast_nonneg k) hσ)
          (fun j ↦ hb ▸ ih j) i)

/-- Global existence of solutions for the first-order delayed Hegselmann--Krause system
`\eqref{hkp}`--`\eqref{incond}` (`TransReactDelay_April_20_2026.tex`, line 182) via the method of
steps for `0 < σ ≤ τ` and continuous influence weight `ψ`. -/
theorem exists_firstOrderDelaySol {N : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ψ : ℝ → ℝ} (hcont : ContinuousOn ψ (Set.Ici 0))
    {σ τ : ℝ} (hσ : 0 < σ) (hστ : σ ≤ τ)
    {x0 : Fin N → ℝ → E} (hx0 : ∀ i : Fin N, ContinuousOn (x0 i) (Set.Icc (-τ) 0)) :
    ∃ x : Fin N → ℝ → E, IsFirstOrderDelaySol N ψ σ τ x0 x := by
  let seq := firstOrderStepSeq N ψ σ τ x0
  let x : Fin N → ℝ → E := assembleSteps σ seq
  have hstab : ∀ m n : ℕ, m ≤ n → ∀ i : Fin N, ∀ t ≤ (m : ℝ) * σ, seq n i t = seq m i t :=
    fun _ _ hmn _ _ ht ↦ firstOrderStepSeq_stab ψ hσ.le τ x0 hmn ht
  have hcont_seq := continuousOn_firstOrderStepSeq hcont hσ.le hστ hx0
  have hx_cont : ∀ i : Fin N, ContinuousOn (x i) (Set.Ici (-τ)) := fun i ↦
    continuousOn_assembleSteps hσ τ seq hstab i (fun k ↦ hcont_seq k i)
  have hrhs_cont : ∀ i : Fin N, ContinuousOn (firstOrderRhs N ψ x σ τ i) (Set.Ici 0) :=
    continuousOn_firstOrderRhs_Ici hcont hστ hx_cont
  have hx_int : ∀ (k : ℕ) (i : Fin N), ∀ t ∈ Set.Icc 0 ((k : ℝ) * σ),
      seq k i t = x0 i 0 + ∫ r in (0 : ℝ)..t, firstOrderRhs N ψ x σ τ i r := by
    intro k
    induction k with
    | zero =>
        intro i t ht
        have ht0 : t = 0 := le_antisymm (by simpa using ht.2) ht.1
        subst ht0; simp [seq, firstOrderStepSeq]
    | @succ k ih =>
        intro i t ht
        refine integral_extendStep hσ.le (ih i)
          ((hrhs_cont i).mono Set.Icc_subset_Ici_self) (fun r hr ↦ ?_) t ht
        dsimp only [firstOrderRhs]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h_sig : seq k i (r - σ) = x i (r - σ) :=
          (assembleSteps_eq_of_le hσ seq hstab k (by push_cast at hr; linarith [hr.2])).symm
        have h_tau : seq k j (r - τ) = x j (r - τ) :=
          (assembleSteps_eq_of_le hσ seq hstab k (by push_cast at hr; linarith [hr.2, hστ])).symm
        change commRate N ψ (seq k) σ τ i j r • (seq k j (r - τ) - seq k i (r - σ)) =
          commRate N ψ x σ τ i j r • (x j (r - τ) - x i (r - σ))
        simp only [commRate_def, h_sig, h_tau]
  refine ⟨x, ?_⟩
  rw [isFirstOrderDelaySol_iff]
  refine ⟨hσ.le, hστ, hx0, hx_cont,
    fun i t ht ↦ by simp [x, assembleSteps, seq, firstOrderStepSeq, ht.2],
    fun i t ht ↦ hasDerivAt_of_eq_integral_Ici (hrhs_cont i)
      (fun _ hs ↦ integral_assembleSteps_of_step hσ seq hstab (fun k ↦ hx_int k i) hs) ht⟩

/-- Global uniqueness of solutions for the first-order delayed Hegselmann--Krause system
`\eqref{hkp}`--`\eqref{incond}` on $[-\tau, \infty)$ when `0 < σ` and `ψ` is continuous on
`[0, ∞)`. -/
theorem eqOn_firstOrderDelaySol {N : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ψ : ℝ → ℝ} (hcont : ContinuousOn ψ (Set.Ici 0))
    {σ τ : ℝ} (hσ : 0 < σ)
    {x0 x₁ x₂ : Fin N → ℝ → E}
    (hx₁ : IsFirstOrderDelaySol N ψ σ τ x0 x₁)
    (hx₂ : IsFirstOrderDelaySol N ψ σ τ x0 x₂) :
    ∀ i : Fin N, Set.EqOn (x₁ i) (x₂ i) (Set.Ici (-τ)) := by
  have hστ : σ ≤ τ := hx₁.sigma_le_tau
  have hτ : 0 ≤ τ := hσ.le.trans hστ
  have h_int : ∀ {x : Fin N → ℝ → E}, IsFirstOrderDelaySol N ψ σ τ x0 x →
      ∀ (i : Fin N) (t : ℝ), 0 ≤ t →
      x i t = x0 i 0 + ∫ r in (0 : ℝ)..t, firstOrderRhs N ψ x σ τ i r := fun hx i _ ht ↦
    integral_eq_init_add_of_hasDerivAt hτ (hx.continuousOn_traj i)
      (continuousOn_firstOrderRhs_Ici hcont hστ hx.continuousOn_traj i)
      (hx.eqOn_init i ⟨neg_nonpos.mpr hτ, le_rfl⟩) (fun r hr ↦ hx.hasDerivAt i hr) ht
  have h_step : ∀ k : ℕ, ∀ i : Fin N, Set.EqOn (x₁ i) (x₂ i) (Set.Icc (-τ) ((k : ℝ) * σ)) := by
    intro k
    induction k with
    | zero =>
        intro i t ht
        have ht0 : t ∈ Set.Icc (-τ) 0 := by simpa using ht
        exact (hx₁.eqOn_init i ht0).trans (hx₂.eqOn_init i ht0).symm
    | @succ k ih =>
        intro i t ht
        rcases le_total t ((k : ℝ) * σ) with htk | hkt
        · exact ih i ⟨ht.1, htk⟩
        · have ht0 : 0 ≤ t := (mul_nonneg (Nat.cast_nonneg k) hσ.le).trans hkt
          rw [h_int hx₁ i t ht0, h_int hx₂ i t ht0]
          congr 1
          refine intervalIntegral.integral_congr fun r hr ↦ ?_
          rw [Set.uIcc_of_le ht0] at hr
          have hr_sig : r - σ ∈ Set.Icc (-τ) ((k : ℝ) * σ) :=
            ⟨by linarith [hr.1, hστ], by push_cast at ht; linarith [hr.2, ht.2]⟩
          have hr_tau : r - τ ∈ Set.Icc (-τ) ((k : ℝ) * σ) :=
            ⟨by linarith [hr.1], by push_cast at ht; linarith [hr.2, ht.2, hστ]⟩
          dsimp only [firstOrderRhs]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [commRate_def, ih i hr_sig, ih j hr_tau]
  exact fun i ↦ eqOn_Ici_of_eqOn_step hσ fun k ↦ h_step k i

end FirstOrderWellPosedness

/-! ### 2. Retarded Functional Differential Equation Bridge -/

section RetardedBridge

/-- Vector field on `Fin N → E` associated with the first-order delayed Hegselmann--Krause
system `\eqref{hkp}`, taking a history segment `Φ : ℝ → Fin N → E` to
`i ↦ ∑ j ≠ i, (1 / (N - 1)) * ψ ‖Φ (-σ) i - Φ (-τ) j‖ • (Φ (-τ) j - Φ (-σ) i)`. -/
noncomputable def firstOrderDelayField (N : ℕ) (ψ : ℝ → ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (σ τ : ℝ)
    (Φ : ℝ → Fin N → E) (i : Fin N) : E :=
  ∑ j ∈ Finset.univ.erase i,
    ((1 / ((N : ℝ) - 1)) * ψ ‖Φ (-σ) i - Φ (-τ) j‖) • (Φ (-τ) j - Φ (-σ) i)

/-- Definitional unfolding of `firstOrderDelayField`. -/
theorem firstOrderDelayField_def (N : ℕ) (ψ : ℝ → ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (σ τ : ℝ) :
    firstOrderDelayField (E := E) N ψ σ τ = fun Φ i ↦
      ∑ j ∈ Finset.univ.erase i,
        ((1 / ((N : ℝ) - 1)) * ψ ‖Φ (-σ) i - Φ (-τ) j‖) • (Φ (-τ) j - Φ (-σ) i) := by
  rfl

/-- Pointwise evaluation of `firstOrderDelayField`. -/
@[simp]
theorem firstOrderDelayField_apply (N : ℕ) (ψ : ℝ → ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (σ τ : ℝ)
    (Φ : ℝ → Fin N → E) (i : Fin N) :
    firstOrderDelayField N ψ σ τ Φ i =
      ∑ j ∈ Finset.univ.erase i,
        ((1 / ((N : ℝ) - 1)) * ψ ‖Φ (-σ) i - Φ (-τ) j‖) • (Φ (-τ) j - Φ (-σ) i) := by
  rfl

/-- Any global retarded solution `X : ℝ → Fin N → E` of `firstOrderDelayField N ψ σ τ` for
`0 ≤ σ ≤ τ` (including the zero-reaction-delay case `σ = 0`) yields a global first-order delayed
Hegselmann--Krause solution `fun i t ↦ X t i`. -/
theorem isFirstOrderDelaySol_of_isGlobalRetardedSol {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ψ : ℝ → ℝ} {σ τ : ℝ}
    (hσ : 0 ≤ σ) (hστ : σ ≤ τ) {x0 : Fin N → ℝ → E}
    (hx0 : ∀ i : Fin N, ContinuousOn (x0 i) (Set.Icc (-τ) 0))
    {X : ℝ → Fin N → E}
    (hX : ODE.IsGlobalRetardedSol τ (firstOrderDelayField N ψ σ τ) (fun t i ↦ x0 i t) X) :
    IsFirstOrderDelaySol N ψ σ τ x0 (fun i t ↦ X t i) := by
  rw [isFirstOrderDelaySol_iff]
  refine ⟨hσ, hστ, hx0, fun i ↦ (continuous_apply i).comp_continuousOn hX.continuousOn,
    fun i t ht ↦ congr_fun (hX.eqOn ht) i, fun i t ht ↦ ?_⟩
  refine ((hasDerivAt_pi.mp (hX.hasDerivAt ht)) i).congr_deriv ?_
  simp only [firstOrderDelayField_apply, ODE.historySegment_apply, sub_eq_add_neg, commRate_def]

/-- For the linear consensus weight `ψ ≡ 1` and `0 ≤ σ ≤ τ`, `firstOrderDelayField N (fun _ ↦ 1)
σ τ` is `2`-history-Lipschitz on `Fin N → E`. -/
theorem isRetardedLipschitz_firstOrderDelayField_const (N : ℕ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {σ τ : ℝ} (hσ : 0 ≤ σ) (hστ : σ ≤ τ) :
    ODE.IsRetardedLipschitz (firstOrderDelayField (E := E) N (fun _ ↦ 1) σ τ) τ 2 := by
  refine ⟨by norm_num, fun Φ₁ Φ₂ hΦ₁ hΦ₂ ↦ ?_⟩
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (ODE.historySupNorm_nonneg _ _))]
  intro i
  rw [Pi.sub_apply]
  have h_sig_le : ‖Φ₁ (-σ) i - Φ₂ (-σ) i‖ ≤ ODE.historySupNorm τ (Φ₁ - Φ₂) :=
    (norm_le_pi_norm (Φ₁ (-σ) - Φ₂ (-σ)) i).trans
      (ODE.norm_apply_le_historySupNorm (hΦ₁.sub hΦ₂) ⟨neg_le_neg hστ, neg_nonpos.mpr hσ⟩)
  have h_tau_le : ∀ j : Fin N, ‖Φ₁ (-τ) j - Φ₂ (-τ) j‖ ≤ ODE.historySupNorm τ (Φ₁ - Φ₂) :=
    fun j ↦ (norm_le_pi_norm (Φ₁ (-τ) - Φ₂ (-τ)) j).trans
      (ODE.norm_apply_le_historySupNorm (hΦ₁.sub hΦ₂) ⟨le_rfl, neg_nonpos.mpr (hσ.trans hστ)⟩)
  have hdiff_eq : firstOrderDelayField N (fun _ ↦ 1) σ τ Φ₁ i -
      firstOrderDelayField N (fun _ ↦ 1) σ τ Φ₂ i =
      ∑ j ∈ Finset.univ.erase i,
        (1 / ((N : ℝ) - 1)) • ((Φ₁ (-τ) j - Φ₂ (-τ) j) - (Φ₁ (-σ) i - Φ₂ (-σ) i)) := by
    simp only [firstOrderDelayField_apply, mul_one, ← Finset.sum_sub_distrib, ← smul_sub]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1; abel
  rw [hdiff_eq]
  rcases le_or_gt N 1 with hN1 | hN2
  · have herase : (Finset.univ.erase i : Finset (Fin N)) = ∅ := by
      ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty, iff_false,
        not_ne_iff]
      omega
    rw [herase, Finset.sum_empty, norm_zero]
    exact mul_nonneg (by norm_num) (ODE.historySupNorm_nonneg _ _)
  · have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      linarith
    have hcard : ((Finset.univ.erase i : Finset (Fin N)).card : ℝ) = (N : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, Nat.cast_sub (by omega),
        Nat.cast_one]
    calc
      ‖∑ j ∈ Finset.univ.erase i,
          (1 / ((N : ℝ) - 1)) • ((Φ₁ (-τ) j - Φ₂ (-τ) j) - (Φ₁ (-σ) i - Φ₂ (-σ) i))‖
        ≤ ∑ j ∈ Finset.univ.erase i,
            ‖(1 / ((N : ℝ) - 1)) • ((Φ₁ (-τ) j - Φ₂ (-τ) j) - (Φ₁ (-σ) i - Φ₂ (-σ) i))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.univ.erase i,
            (1 / ((N : ℝ) - 1)) * (2 * ODE.historySupNorm τ (Φ₁ - Φ₂)) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hN1_pos.le)]
          exact mul_le_mul_of_nonneg_left
            ((norm_sub_le _ _).trans (by linarith [h_tau_le j, h_sig_le]))
            (one_div_nonneg.mpr hN1_pos.le)
      _ = ((Finset.univ.erase i : Finset (Fin N)).card : ℝ) *
            ((1 / ((N : ℝ) - 1)) * (2 * ODE.historySupNorm τ (Φ₁ - Φ₂))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = 2 * ODE.historySupNorm τ (Φ₁ - Φ₂) := by rw [hcard]; field_simp [hN1_pos.ne']

/-- Global existence for the linear first-order delayed consensus system (`ψ ≡ 1`) for all
`0 ≤ σ ≤ τ` (including `σ = 0`), via `ODE.exists_isGlobalRetardedSol_of_isRetardedLipschitz`. -/
theorem exists_firstOrderDelaySol_const {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {σ τ : ℝ} (hσ : 0 ≤ σ) (hστ : σ ≤ τ) {x0 : Fin N → ℝ → E}
    (hx0 : ∀ i : Fin N, ContinuousOn (x0 i) (Set.Icc (-τ) 0)) :
    ∃ x : Fin N → ℝ → E, IsFirstOrderDelaySol N (fun _ ↦ 1) σ τ x0 x := by
  obtain ⟨X, hX⟩ := ODE.exists_isGlobalRetardedSol_of_isRetardedLipschitz (hσ.trans hστ)
    (isRetardedLipschitz_firstOrderDelayField_const N hσ hστ) (continuousOn_pi.mpr hx0)
  exact ⟨fun i t ↦ X t i, isFirstOrderDelaySol_of_isGlobalRetardedSol hσ hστ hx0 hX⟩

private lemma isGlobalRetardedSol_of_isFirstOrderDelaySol_const {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {σ τ : ℝ} {x0 x : Fin N → ℝ → E}
    (hx : IsFirstOrderDelaySol N (fun _ ↦ 1) σ τ x0 x) :
    ODE.IsGlobalRetardedSol τ (firstOrderDelayField N (fun _ ↦ 1) σ τ)
      (fun t i ↦ x0 i t) (fun t i ↦ x i t) := by
  have hτ : 0 ≤ τ := hx.sigma_nonneg.trans hx.sigma_le_tau
  refine ⟨fun t ht ↦ funext fun i ↦ hx.eqOn_init i ht,
    continuousOn_pi.mpr hx.continuousOn_traj, fun t ht ↦ hasDerivWithinAt_pi.mpr fun i ↦ ?_⟩
  have hrhs_eq : firstOrderDelayField N (fun _ ↦ 1) σ τ
      (ODE.historySegment (fun s j ↦ x j s) t) i =
      firstOrderRhs N (fun _ ↦ 1) x σ τ i t := by
    simp [firstOrderDelayField_apply, firstOrderRhs, ODE.historySegment_apply, commRate_def,
      sub_eq_add_neg]
  rw [hrhs_eq]
  rcases (show 0 ≤ t from ht).eq_or_lt with rfl | ht_pos
  · have hg : ContinuousOn (firstOrderRhs N (fun _ ↦ 1) x σ τ i) (Set.Ici 0) :=
      continuousOn_firstOrderRhs_Ici continuousOn_const hx.sigma_le_tau hx.continuousOn_traj i
    have hint_eq : ∀ u ≥ 0, x i u = x0 i 0 +
        ∫ r in (0 : ℝ)..u, firstOrderRhs N (fun _ ↦ 1) x σ τ i r := fun u hu ↦
      integral_eq_init_add_of_hasDerivAt hτ (hx.continuousOn_traj i) hg
        (hx.eqOn_init i ⟨neg_nonpos.mpr hτ, le_rfl⟩) (fun r hr ↦ hx.hasDerivAt i hr) hu
    have hsm : StronglyMeasurableAtFilter (firstOrderRhs N (fun _ ↦ 1) x σ τ i) (𝓝[>] 0) :=
      (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ici 0).filter_mono
        (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hd0 := ((intervalIntegral.integral_hasDerivWithinAt_right (a := (0 : ℝ)) (b := 0)
      IntervalIntegrable.refl hsm ((hg 0 le_rfl).mono Ioi_subset_Ici_self)).const_add
      (x0 i 0)).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun u (hu : u ∈ Set.Ici (0 : ℝ)) ↦ hint_eq u hu)
      (by simp [hx.eqOn_init i ⟨neg_nonpos.mpr hτ, le_rfl⟩])
    simpa using hd0
  · exact (hx.hasDerivAt i ht_pos).hasDerivWithinAt

/-- Global uniqueness for the linear first-order delayed consensus system (`ψ ≡ 1`) for all
`0 ≤ σ ≤ τ` (including `σ = 0`), via `ODE.eqOn_of_isGlobalRetardedSol`. -/
theorem eqOn_firstOrderDelaySol_const {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {σ τ : ℝ} (hσ : 0 ≤ σ) (hστ : σ ≤ τ) {x0 x₁ x₂ : Fin N → ℝ → E}
    (hx₁ : IsFirstOrderDelaySol N (fun _ ↦ 1) σ τ x0 x₁)
    (hx₂ : IsFirstOrderDelaySol N (fun _ ↦ 1) σ τ x0 x₂) :
    ∀ i : Fin N, Set.EqOn (x₁ i) (x₂ i) (Set.Ici (-τ)) := by
  have heq := ODE.eqOn_of_isGlobalRetardedSol (hσ.trans hστ)
    (isRetardedLipschitz_firstOrderDelayField_const N hσ hστ)
    (isGlobalRetardedSol_of_isFirstOrderDelaySol_const hx₁)
    (isGlobalRetardedSol_of_isFirstOrderDelaySol_const hx₂)
    (fun _ _ ↦ rfl)
  exact fun i t ht ↦ congr_fun (heq ht) i

end RetardedBridge

/-! ### 3. Second-Order Delayed Cucker--Smale Well-Posedness -/

section SecondOrderWellPosedness

private noncomputable def secondOrderRhs (N : ℕ) (ψ : ℝ → ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (x v : Fin N → ℝ → E) (σ τ : ℝ)
    (i : Fin N) (t : ℝ) : E :=
  ∑ j ∈ Finset.univ.erase i, commRate N ψ x σ τ i j t • (v j (t - τ) - v i (t - σ))

private lemma continuousOn_secondOrderRhs_Icc {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ψ : ℝ → ℝ}
    (hcont : ContinuousOn ψ (Set.Ici 0)) {σ τ a b : ℝ} (hστ : σ ≤ τ) (ha : 0 ≤ a)
    {x v : Fin N → ℝ → E}
    (hx : ∀ i : Fin N, ContinuousOn (x i) (Set.Icc (-τ) (b - σ)))
    (hv : ∀ i : Fin N, ContinuousOn (v i) (Set.Icc (-τ) (b - σ))) (i : Fin N) :
    ContinuousOn (secondOrderRhs N ψ x v σ τ i) (Set.Icc a b) :=
  continuousOn_sum_finset _ _ _ fun j _ ↦
    (continuousOn_commRate_Icc hcont hστ ha hx i j).smul
      ((continuousOn_shift_Icc ha le_rfl hστ (hv j)).sub
        (continuousOn_shift_Icc ha hστ le_rfl (hv i)))

private lemma continuousOn_secondOrderRhs_Ici {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ψ : ℝ → ℝ}
    (hcont : ContinuousOn ψ (Set.Ici 0)) {σ τ : ℝ} (hστ : σ ≤ τ)
    {x v : Fin N → ℝ → E}
    (hx : ∀ i : Fin N, ContinuousOn (x i) (Set.Ici (-τ)))
    (hv : ∀ i : Fin N, ContinuousOn (v i) (Set.Ici (-τ))) (i : Fin N) :
    ContinuousOn (secondOrderRhs N ψ x v σ τ i) (Set.Ici 0) := fun t ht ↦ by
  have ht0 : 0 ≤ t := ht
  have hc := continuousOn_secondOrderRhs_Icc (a := 0) (b := t + 1) hcont hστ le_rfl
    (fun j ↦ (hx j).mono Set.Icc_subset_Ici_self)
    (fun j ↦ (hv j).mono Set.Icc_subset_Ici_self) i
  exact (hc t ⟨ht0,
    by linarith⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsWithin_Ici_of_lt (by linarith))

private noncomputable def csStepPair (N : ℕ) (ψ : ℝ → ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (σ τ : ℝ) (x0 v0 : Fin N → ℝ → E) :
    ℕ → (Fin N → ℝ → E) × (Fin N → ℝ → E)
  | 0 => (fun i t ↦ if t ≤ 0 then x0 i t else x0 i 0, fun i t ↦ if t ≤ 0 then v0 i t else v0 i 0)
  | k + 1 =>
      let prev := csStepPair N ψ σ τ x0 v0 k
      let vNext := extendStep σ k prev.2 (secondOrderRhs N ψ prev.1 prev.2 σ τ)
      (extendStep σ k prev.1 vNext, vNext)

private lemma csStepPair_stab {N : ℕ} (ψ : ℝ → ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {σ : ℝ} (hσ : 0 ≤ σ) (τ : ℝ)
    (x0 v0 : Fin N → ℝ → E) {m n : ℕ} (hmn : m ≤ n) {i : Fin N} {t : ℝ}
    (ht : t ≤ (m : ℝ) * σ) :
    (csStepPair N ψ σ τ x0 v0 n).1 i t = (csStepPair N ψ σ τ x0 v0 m).1 i t ∧
      (csStepPair N ψ σ τ x0 v0 n).2 i t = (csStepPair N ψ σ τ x0 v0 m).2 i t := by
  induction hmn with
  | refl => exact ⟨rfl, rfl⟩
  | @step n hmn ih =>
      have hle : t ≤ (n : ℝ) * σ := ht.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) hσ)
      simp only [csStepPair]
      exact ⟨by rw [extendStep_of_le hle, ih.1], by rw [extendStep_of_le hle, ih.2]⟩

private lemma continuousOn_csStepPair {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ψ : ℝ → ℝ}
    (hcont : ContinuousOn ψ (Set.Ici 0)) {σ τ : ℝ} (hσ : 0 ≤ σ) (hστ : σ ≤ τ)
    {x0 v0 : Fin N → ℝ → E}
    (hx0 : ∀ i : Fin N, ContinuousOn (x0 i) (Set.Icc (-τ) 0))
    (hv0 : ∀ i : Fin N, ContinuousOn (v0 i) (Set.Icc (-τ) 0)) :
    ∀ k : ℕ, ∀ i : Fin N,
      ContinuousOn ((csStepPair N ψ σ τ x0 v0 k).1 i) (Set.Icc (-τ) ((k : ℝ) * σ)) ∧
        ContinuousOn ((csStepPair N ψ σ τ x0 v0 k).2 i) (Set.Icc (-τ) ((k : ℝ) * σ)) := by
  intro k
  induction k with
  | zero =>
      intro i
      refine ⟨?_, ?_⟩
      · simpa only [Nat.cast_zero, zero_mul] using
          (hx0 i).congr fun t (ht : t ∈ Set.Icc (-τ) 0) ↦ by simp [csStepPair, ht.2]
      · simpa only [Nat.cast_zero, zero_mul] using
          (hv0 i).congr fun t (ht : t ∈ Set.Icc (-τ) 0) ↦ by simp [csStepPair, ht.2]
  | @succ k ih =>
      have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) * σ := mul_nonneg (Nat.cast_nonneg k) hσ
      have hb : ((k + 1 : ℕ) : ℝ) * σ - σ = (k : ℝ) * σ := by push_cast; ring
      have hv_next : ∀ i : Fin N,
          ContinuousOn ((csStepPair N ψ σ τ x0 v0 (k + 1)).2 i)
            (Set.Icc (-τ) (((k + 1 : ℕ) : ℝ) * σ)) := fun i ↦
        continuousOn_extendStep hσ (hσ.trans hστ) (ih i).2
          (continuousOn_secondOrderRhs_Icc hcont hστ hk_nonneg
            (fun j ↦ hb ▸ (ih j).1) (fun j ↦ hb ▸ (ih j).2) i)
      intro i
      exact ⟨continuousOn_extendStep hσ (hσ.trans hστ) (ih i).1
        ((hv_next i).mono (Set.Icc_subset_Icc_left (by linarith [hσ.trans hστ]))), hv_next i⟩

/-- Global existence of solutions for the second-order delayed Cucker--Smale system
`\eqref{CS1}`--`\eqref{CS:incomp}` by the method of steps for `0 < σ ≤ τ` and continuous influence
weight `ψ`. -/
theorem exists_secondOrderDelaySol {N : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ψ : ℝ → ℝ} (hcont : ContinuousOn ψ (Set.Ici 0))
    {σ τ : ℝ} (hσ : 0 < σ) (hστ : σ ≤ τ)
    {x0 v0 : Fin N → ℝ → E}
    (hx0 : ∀ i : Fin N, ContinuousOn (x0 i) (Set.Icc (-τ) 0))
    (hv0 : ∀ i : Fin N, ContinuousOn (v0 i) (Set.Icc (-τ) 0))
    (hx0_deriv : ∀ i : Fin N, ∀ t ∈ Set.Icc (-τ) 0,
      HasDerivWithinAt (x0 i) (v0 i t) (Set.Icc (-τ) 0) t) :
    ∃ x v : Fin N → ℝ → E, IsSecondOrderDelaySol N ψ σ τ x0 v0 x v := by
  let seq := csStepPair N ψ σ τ x0 v0
  let x : Fin N → ℝ → E := assembleSteps σ (fun k ↦ (seq k).1)
  let v : Fin N → ℝ → E := assembleSteps σ (fun k ↦ (seq k).2)
  have hstab_x : ∀ m n : ℕ, m ≤ n → ∀ i : Fin N, ∀ t ≤ (m : ℝ) * σ,
      (seq n).1 i t = (seq m).1 i t :=
    fun _ _ hmn _ _ ht ↦ (csStepPair_stab ψ hσ.le τ x0 v0 hmn ht).1
  have hstab_v : ∀ m n : ℕ, m ≤ n → ∀ i : Fin N, ∀ t ≤ (m : ℝ) * σ,
      (seq n).2 i t = (seq m).2 i t :=
    fun _ _ hmn _ _ ht ↦ (csStepPair_stab ψ hσ.le τ x0 v0 hmn ht).2
  have hcont_seq := continuousOn_csStepPair hcont hσ.le hστ hx0 hv0
  have hx_cont : ∀ i : Fin N, ContinuousOn (x i) (Set.Ici (-τ)) := fun i ↦
    continuousOn_assembleSteps hσ τ (fun k ↦ (seq k).1) hstab_x i (fun k ↦ (hcont_seq k i).1)
  have hv_cont : ∀ i : Fin N, ContinuousOn (v i) (Set.Ici (-τ)) := fun i ↦
    continuousOn_assembleSteps hσ τ (fun k ↦ (seq k).2) hstab_v i (fun k ↦ (hcont_seq k i).2)
  have hrhs_cont : ∀ i : Fin N, ContinuousOn (secondOrderRhs N ψ x v σ τ i) (Set.Ici 0) :=
    continuousOn_secondOrderRhs_Ici hcont hστ hx_cont hv_cont
  have h_int_step : ∀ (k : ℕ) (i : Fin N),
      (∀ t ∈ Set.Icc 0 ((k : ℝ) * σ),
        (seq k).2 i t = v0 i 0 + ∫ r in (0 : ℝ)..t, secondOrderRhs N ψ x v σ τ i r) ∧
      (∀ t ∈ Set.Icc 0 ((k : ℝ) * σ),
        (seq k).1 i t = x0 i 0 + ∫ r in (0 : ℝ)..t, v i r) := by
    intro k
    induction k with
    | zero =>
        intro i
        refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
        · have ht0 : t = 0 := le_antisymm (by simpa using ht.2) ht.1
          subst ht0; simp [seq, csStepPair]
        · have ht0 : t = 0 := le_antisymm (by simpa using ht.2) ht.1
          subst ht0; simp [seq, csStepPair]
    | @succ k ih =>
        intro i
        have hv_eq : ∀ t ∈ Set.Icc 0 (((k + 1 : ℕ) : ℝ) * σ),
            (seq (k + 1)).2 i t =
              v0 i 0 + ∫ r in (0 : ℝ)..t, secondOrderRhs N ψ x v σ τ i r := by
          refine integral_extendStep hσ.le (ih i).1
            ((hrhs_cont i).mono Set.Icc_subset_Ici_self) fun r hr ↦ ?_
          dsimp only [secondOrderRhs]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hx_sig : (seq k).1 i (r - σ) = x i (r - σ) :=
            (assembleSteps_eq_of_le hσ (fun m ↦ (seq m).1) hstab_x k
              (by push_cast at hr; linarith [hr.2])).symm
          have hx_tau : (seq k).1 j (r - τ) = x j (r - τ) :=
            (assembleSteps_eq_of_le hσ (fun m ↦ (seq m).1) hstab_x k
              (by push_cast at hr; linarith [hr.2, hστ])).symm
          have hv_sig : (seq k).2 i (r - σ) = v i (r - σ) :=
            (assembleSteps_eq_of_le hσ (fun m ↦ (seq m).2) hstab_v k
              (by push_cast at hr; linarith [hr.2])).symm
          have hv_tau : (seq k).2 j (r - τ) = v j (r - τ) :=
            (assembleSteps_eq_of_le hσ (fun m ↦ (seq m).2) hstab_v k
              (by push_cast at hr; linarith [hr.2, hστ])).symm
          change (commRate N ψ (seq k).1 σ τ i j r) • ((seq k).2 j (r - τ) - (seq k).2 i (r - σ)) =
            (commRate N ψ x σ τ i j r) • (v j (r - τ) - v i (r - σ))
          simp only [commRate_def, hx_sig, hx_tau, hv_sig, hv_tau]
        refine ⟨hv_eq, integral_extendStep hσ.le (ih i).2
          ((hv_cont i).mono (Set.Icc_subset_Ici_self.trans
            (Set.Ici_subset_Ici.mpr (neg_nonpos.mpr (hσ.le.trans hστ))))) fun r hr ↦ ?_⟩
        exact (assembleSteps_eq_of_le hσ (fun m ↦ (seq m).2) hstab_v (k + 1) hr.2).symm
  refine ⟨x, v, ?_⟩
  rw [isSecondOrderDelaySol_iff]
  refine ⟨hσ.le, hστ, hx0, hv0, hx0_deriv, hx_cont, hv_cont,
    fun i t ht ↦ by simp [x, v, assembleSteps, seq, csStepPair, ht.2],
    fun i t ht ↦ hasDerivAt_of_eq_integral_Ici
      ((hv_cont i).mono (Set.Ici_subset_Ici.mpr (neg_nonpos.mpr (hσ.le.trans hστ))))
      (fun _ hs ↦ integral_assembleSteps_of_step hσ (fun k ↦ (seq k).1) hstab_x
        (fun k ↦ (h_int_step k i).2) hs) ht,
    fun i t ht ↦ hasDerivAt_of_eq_integral_Ici (hrhs_cont i)
      (fun _ hs ↦ integral_assembleSteps_of_step hσ (fun k ↦ (seq k).2) hstab_v
        (fun k ↦ (h_int_step k i).1) hs) ht⟩

/-- Global uniqueness of solutions for the second-order delayed Cucker--Smale system
`\eqref{CS1}`--`\eqref{CS:incomp}` on $[-\tau, \infty)$ when `0 < σ` and `ψ` is continuous on
`[0, ∞)`. -/
theorem eqOn_secondOrderDelaySol {N : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ψ : ℝ → ℝ} (hcont : ContinuousOn ψ (Set.Ici 0))
    {σ τ : ℝ} (hσ : 0 < σ)
    {x0 v0 x₁ v₁ x₂ v₂ : Fin N → ℝ → E}
    (hcs₁ : IsSecondOrderDelaySol N ψ σ τ x0 v0 x₁ v₁)
    (hcs₂ : IsSecondOrderDelaySol N ψ σ τ x0 v0 x₂ v₂) :
    ∀ i : Fin N, Set.EqOn (x₁ i) (x₂ i) (Set.Ici (-τ)) ∧
      Set.EqOn (v₁ i) (v₂ i) (Set.Ici (-τ)) := by
  have hστ : σ ≤ τ := hcs₁.sigma_le_tau
  have hτ : 0 ≤ τ := hσ.le.trans hστ
  have hx_int : ∀ {x v : Fin N → ℝ → E}, IsSecondOrderDelaySol N ψ σ τ x0 v0 x v →
      ∀ (i : Fin N) (t : ℝ), 0 ≤ t → x i t = x0 i 0 + ∫ r in (0 : ℝ)..t, v i r := fun hcs i _ ht ↦
    integral_eq_init_add_of_hasDerivAt hτ (hcs.continuousOn_pos i)
      ((hcs.continuousOn_vel i).mono (Set.Ici_subset_Ici.mpr (neg_nonpos.mpr hτ)))
      (hcs.eqOn_init i ⟨neg_nonpos.mpr hτ, le_rfl⟩).1 (fun r hr ↦ hcs.hasDerivAt_pos i hr) ht
  have hv_int : ∀ {x v : Fin N → ℝ → E}, IsSecondOrderDelaySol N ψ σ τ x0 v0 x v →
      ∀ (i : Fin N) (t : ℝ), 0 ≤ t →
      v i t = v0 i 0 + ∫ r in (0 : ℝ)..t, secondOrderRhs N ψ x v σ τ i r := fun hcs i _ ht ↦
    integral_eq_init_add_of_hasDerivAt hτ (hcs.continuousOn_vel i)
      (continuousOn_secondOrderRhs_Ici hcont hστ hcs.continuousOn_pos hcs.continuousOn_vel i)
      (hcs.eqOn_init i ⟨neg_nonpos.mpr hτ, le_rfl⟩).2 (fun r hr ↦ hcs.hasDerivAt_vel i hr) ht
  have h_step : ∀ k : ℕ, ∀ i : Fin N,
      Set.EqOn (x₁ i) (x₂ i) (Set.Icc (-τ) ((k : ℝ) * σ)) ∧
        Set.EqOn (v₁ i) (v₂ i) (Set.Icc (-τ) ((k : ℝ) * σ)) := by
    intro k
    induction k with
    | zero =>
        intro i
        refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
        · have ht0 : t ∈ Set.Icc (-τ) 0 := by simpa using ht
          exact (hcs₁.eqOn_init i ht0).1.trans (hcs₂.eqOn_init i ht0).1.symm
        · have ht0 : t ∈ Set.Icc (-τ) 0 := by simpa using ht
          exact (hcs₁.eqOn_init i ht0).2.trans (hcs₂.eqOn_init i ht0).2.symm
    | @succ k ih =>
        have hv_next : ∀ i : Fin N,
            Set.EqOn (v₁ i) (v₂ i) (Set.Icc (-τ) (((k + 1 : ℕ) : ℝ) * σ)) := by
          intro i t ht
          rcases le_total t ((k : ℝ) * σ) with htk | hkt
          · exact (ih i).2 ⟨ht.1, htk⟩
          · have ht0 : 0 ≤ t := (mul_nonneg (Nat.cast_nonneg k) hσ.le).trans hkt
            rw [hv_int hcs₁ i t ht0, hv_int hcs₂ i t ht0]
            congr 1
            refine intervalIntegral.integral_congr fun r hr ↦ ?_
            rw [Set.uIcc_of_le ht0] at hr
            have hr_sig : r - σ ∈ Set.Icc (-τ) ((k : ℝ) * σ) :=
              ⟨by linarith [hr.1, hστ], by push_cast at ht; linarith [hr.2, ht.2]⟩
            have hr_tau : r - τ ∈ Set.Icc (-τ) ((k : ℝ) * σ) :=
              ⟨by linarith [hr.1], by push_cast at ht; linarith [hr.2, ht.2, hστ]⟩
            dsimp only [secondOrderRhs]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [commRate_def, (ih i).1 hr_sig, (ih j).1 hr_tau,
              (ih i).2 hr_sig, (ih j).2 hr_tau]
        intro i
        refine ⟨fun t ht ↦ ?_, hv_next i⟩
        rcases le_total t ((k : ℝ) * σ) with htk | hkt
        · exact (ih i).1 ⟨ht.1, htk⟩
        · have ht0 : 0 ≤ t := (mul_nonneg (Nat.cast_nonneg k) hσ.le).trans hkt
          rw [hx_int hcs₁ i t ht0, hx_int hcs₂ i t ht0]
          congr 1
          refine intervalIntegral.integral_congr fun r hr ↦ ?_
          rw [Set.uIcc_of_le ht0] at hr
          exact hv_next i ⟨(neg_nonpos.mpr hτ).trans hr.1, hr.2.trans ht.2⟩
  exact fun i ↦ ⟨eqOn_Ici_of_eqOn_step hσ fun k ↦ (h_step k i).1,
    eqOn_Ici_of_eqOn_step hσ fun k ↦ (h_step k i).2⟩

end SecondOrderWellPosedness

/-! ### 4. Cucker--Smale Power-Law Influence Weight -/

section PowerLawWeight

/-- Verification that the Cucker--Smale power-law weight $\psi(s) = (1 + s)^{-\alpha}$ is an
admissible normalized influence function (`IsInfluenceFn`) for every $\alpha \ge 0$
(`TransReactDelay_April_20_2026.tex`, line 332). -/
theorem isInfluenceFn_one_add_rpow_neg {α : ℝ} (hα : 0 ≤ α) :
    IsInfluenceFn (fun s : ℝ ↦ (1 + s) ^ (-α)) := by
  rw [isInfluenceFn_iff]
  have hanti : AntitoneOn (fun s : ℝ ↦ (1 + s) ^ (-α)) (Set.Ici 0) := fun u hu v hv huv ↦
    Real.rpow_le_rpow_of_nonpos (by linarith [show (0 : ℝ) ≤ u from hu])
      (by linarith) (neg_nonpos.mpr hα)
  refine ⟨?_, fun u hu ↦ Real.rpow_pos_of_pos (by linarith) (-α), hanti, fun u hu ↦ ?_⟩
  · exact (continuousOn_const.add continuousOn_id).rpow_const
      fun s hs ↦ Or.inl (by simp; linarith [show (0 : ℝ) ≤ s from hs])
  · calc
      (1 + u) ^ (-α) ≤ (1 + (0 : ℝ)) ^ (-α) := hanti le_rfl hu hu
      _ = 1 := by simp

end PowerLawWeight

end Papers.arxiv_2604_18848
