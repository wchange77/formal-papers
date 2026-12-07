module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pumiao Yan, Jiwon Jeong, Naomi Sagan,
   Tsachy Weissman, "Universal Discrete Filtering With Lookahead or Delay", arXiv:2501.10609,
   https://arxiv.org/abs/2501.10609, DOI: https://doi.org/10.1109/tit.2025.3633236. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10609.ChannelDefs

/-!
# Discrete Memoryless Channel Posteriors, Bayes Optimality, and Single-Letter Perturbation

Formalizes the marginal and conditional posterior formulas over an invertible discrete memoryless
channel (DMC) $\Pi$, the optimality of the Bayes estimator given side observations, and the
single-letter excess-loss $\ell_1$ perturbation bounds from Section II, Section III, and Appendix A
of `main.tex`.

## Main declarations

- **Single-letter & sequence DMC posteriors**:
  - `Papers.arxiv_2501_10609.probVec_Z_eq_transpose_mulVec` ($P_Z = \Pi^\top P_X$),
  - `Papers.arxiv_2501_10609.probVec_X_eq_invTranspose_mulVec` ($P_X = \Pi^{-\top} P_Z$),
  - `Papers.arxiv_2501_10609.condProbVec_eq_channelPosterior` ($P_{X \mid Z=z} = F(P_Z, \Pi, z)$),
  - `Papers.arxiv_2501_10609.IsDMCSeq.cond_other_isDMCPair`,
  - `Papers.arxiv_2501_10609.IsDMCSeq.isDMCPair`,
  - `Papers.arxiv_2501_10609.condProbVec_pair_other_eq_channelPosterior`,
  - `Papers.arxiv_2501_10609.condProbVec_causal_eq_channelPosterior` (Lemma II.1, causal),
  - `Papers.arxiv_2501_10609.condProbVec_full_eq_channelPosterior` (Lemma II.1, full sequence),
  - `Papers.arxiv_2501_10609.condProbVec_lookahead_eq_channelPosterior` (lookahead posterior),
  - `Papers.arxiv_2501_10609.condProbVec_other_eq_invTranspose_mulVec`,
  - `Papers.arxiv_2501_10609.condProbVec_delay_eq_invTranspose_mulVec` (Lemma III.5).
- **Bayes optimality & single-letter excess-loss perturbation**:
  - `Papers.arxiv_2501_10609.integral_bayesEstimator_condProbVec_le` (Lemma III.2),
  - `Papers.arxiv_2501_10609.integral_channelBayesEstimator_eq_opt`,
  - `Papers.arxiv_2501_10609.integral_channelBayesEstimator_sub_le` (Lemma A.2),
  - `Papers.arxiv_2501_10609.integral_bayesEstimator_invTranspose_sub_le` (Lemma A.3),
  - `Papers.arxiv_2501_10609.abs_integral_bayesEstimator_invTranspose_sub_le` (Lemma A.4).

## Source correspondence

Corresponds to `main.tex` Section II (`conditional_probability`,
`conditionalcausal` / Lemma II.1), Section III (`lem:optimal_estimator` / Lemma III.2,
`lem:conditionaldelay` / Lemma III.5), and Appendix A (`lem:loss_bound` / Lemma A.2,
`lem:loss_bound_2` / Lemma A.3, `lem:loss_bound_arbitrary` / Lemma A.4).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Matrix
open InformationTheory MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2501_10609

/-! ### 1. Marginal and conditional posteriors over a discrete memoryless channel -/

section DMCPosteriors

/-- Marginal output identity $P_Z = \Pi^\top P_X$ for a single-letter DMC pair. -/
theorem probVec_Z_eq_transpose_mulVec {Ω AX AZ : Type*} [MeasurableSpace Ω]
    [Fintype AX] [MeasurableSpace AX] [MeasurableSingletonClass AX]
    [MeasurableSpace AZ] [MeasurableSingletonClass AZ]
    {μ : Measure Ω} [IsFiniteMeasure μ] {M : Matrix AX AZ ℝ}
    {X : Ω → AX} {Z : Ω → AZ} (hpair : IsDMCPair μ M X Z) :
    probVec μ Z = Mᵀ.mulVec (probVec μ X) := by
  ext z
  have hX := hpair.aemeasurable_X
  have hZ := hpair.aemeasurable_Z
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset AX)
      (fun x ↦ {ω | X ω = x ∧ Z ω = z}) := fun x₁ _ x₂ _ hx ↦ by
    rw [Function.onFun, Set.disjoint_left]
    intro ω h₁ h₂
    exact hx (h₁.1.symm.trans h₂.1)
  rw [probVec_apply, show {ω | Z ω = z} = ⋃ x ∈ Finset.univ, {ω | X ω = x ∧ Z ω = z} by
    ext ω; simp, measureReal_biUnion_finset₀ hdisj.aedisjoint fun x _ ↦
    (hX.nullMeasurable (measurableSet_singleton x)).inter
      (hZ.nullMeasurable (measurableSet_singleton z))]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, probVec_apply]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [hpair.joint_prob x z, mul_comm]

/-- Input marginal recovery $P_X = \Pi^{-\top} P_Z$ for an invertible DMC pair. -/
theorem probVec_X_eq_invTranspose_mulVec {Ω AX AZ : Type*} [MeasurableSpace Ω]
    [Fintype AX] [MeasurableSpace AX] [MeasurableSingletonClass AX]
    [Fintype AZ] [MeasurableSpace AZ] [MeasurableSingletonClass AZ]
    {μ : Measure Ω} [IsFiniteMeasure μ] {M : Matrix AX AZ ℝ} [IsInvertibleChannel M]
    {X : Ω → AX} {Z : Ω → AZ} (hpair : IsDMCPair μ M X Z) :
    probVec μ X = (invTranspose M).mulVec (probVec μ Z) := by
  rw [← mulVec_transpose_eq_iff]
  exact (probVec_Z_eq_transpose_mulVec hpair).symm

/-- Single-letter Bayes posterior identity $P_{X \mid Z=z} = F(P_Z, \Pi, z)$. -/
theorem condProbVec_eq_channelPosterior {Ω AX AZ : Type*} [MeasurableSpace Ω]
    [Fintype AX] [MeasurableSpace AX] [MeasurableSingletonClass AX]
    [Fintype AZ] [MeasurableSpace AZ] [MeasurableSingletonClass AZ]
    {μ : Measure Ω} [IsFiniteMeasure μ] {M : Matrix AX AZ ℝ} [IsInvertibleChannel M]
    {X : Ω → AX} {Z : Ω → AZ} (hpair : IsDMCPair μ M X Z) (z : AZ) :
    condProbVec μ X Z z = channelPosterior (probVec μ Z) M z := by
  ext x
  rw [condProbVec_apply, channelPosterior_apply, hpair.joint_prob x z]
  have hX := congrFun (probVec_X_eq_invTranspose_mulVec hpair) x
  rw [probVec_apply] at hX
  rw [hX, probVec_apply, mul_comm]

private lemma prod_piSplitAt {n : ℕ} {AX AZ : Type*}
    (M : Matrix AX AZ ℝ) (t : Fin n) (x : Fin n → AX) (a : AZ)
    (u : ∀ _ : {s : Fin n // s ≠ t}, AZ) :
    (∏ i : Fin n, M (x i) ((Equiv.piSplitAt t (fun _ ↦ AZ)).symm (a, u) i)) =
      M (x t) a * ∏ s : {s : Fin n // s ≠ t}, M (x s.1) (u s) := by
  classical
  let z := (Equiv.piSplitAt t (fun _ ↦ AZ)).symm (a, u)
  rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ M (x i) (z i)) (Finset.mem_univ t),
    show z t = a by simp [z, Equiv.piSplitAt]]
  congr 1
  symm
  refine Finset.prod_bij (fun s _ ↦ s.1)
    (fun s _ ↦ Finset.mem_erase.mpr ⟨s.2, Finset.mem_univ _⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun i hi ↦ ⟨⟨i, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, rfl⟩)
    (fun s _ ↦ by simp [z, Equiv.piSplitAt, s.2])

private lemma cond_other_cell_sum {Ω AX AZ β : Type*} {n : ℕ} [MeasurableSpace Ω]
    [Fintype AX] [DecidableEq AX] [MeasurableSpace AX] [MeasurableSingletonClass AX]
    [Fintype AZ] [MeasurableSpace AZ] [MeasurableSingletonClass AZ] [DecidableEq β]
    {μ : Measure Ω} [IsFiniteMeasure μ] {M : Matrix AX AZ ℝ}
    {X : Fin n → Ω → AX} {Z : Fin n → Ω → AZ} (hseq : IsDMCSeq μ M X Z)
    (t : Fin n) (g : ({s : Fin n // s ≠ t} → AZ) → β) (y : β)
    (x₀ : AX) (FA : Finset AZ) :
    μ.real ({ω | g (fun s ↦ Z s.1 ω) = y} ∩ {ω | X t ω = x₀ ∧ Z t ω ∈ FA}) =
      (∑ x' ∈ Finset.univ.filter (fun x' : Fin n → AX ↦ x' t = x₀),
        ∑ u ∈ Finset.univ.filter (fun u : {s : Fin n // s ≠ t} → AZ ↦ g u = y),
          μ.real {ω | ∀ i, X i ω = x' i} * ∏ s : {s : Fin n // s ≠ t}, M (x' s.1) (u s)) *
        ∑ a ∈ FA, M x₀ a := by
  classical
  let cell : (Fin n → AX) × (Fin n → AZ) → Set Ω :=
    fun p ↦ {ω | (∀ i, X i ω = p.1 i) ∧ (∀ i, Z i ω = p.2 i)}
  let S := Finset.univ.filter fun p : (Fin n → AX) × (Fin n → AZ) ↦
    p.1 t = x₀ ∧ p.2 t ∈ FA ∧ g (fun s ↦ p.2 s.1) = y
  have hE : {ω | g (fun s ↦ Z s.1 ω) = y} ∩ {ω | X t ω = x₀ ∧ Z t ω ∈ FA} =
      ⋃ p ∈ S, cell p := by
    ext ω
    simp only [S, cell, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion,
      Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
    refine ⟨fun ⟨hg, hx, hp⟩ ↦ ⟨(fun i ↦ X i ω, fun i ↦ Z i ω), ⟨hx, hp, hg⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩, fun ⟨⟨x', z'⟩, ⟨hx, hp, hg⟩, h1, h2⟩ ↦ ⟨?_, ?_, ?_⟩⟩
    · rwa [show (fun s : {s : Fin n // s ≠ t} ↦ Z s.1 ω) = fun s ↦ z' s.1 from
        funext fun s ↦ h2 s.1]
    · rw [h1 t, hx]
    · rwa [h2 t]
  have hdisj : Set.PairwiseDisjoint (Set.univ : Set ((Fin n → AX) × (Fin n → AZ))) cell := by
    intro p _ q _ hpq
    rw [Function.onFun, Set.disjoint_left]
    intro ω hp hq
    exact hpq (Prod.ext (funext fun i ↦ (hp.1 i).symm.trans (hq.1 i))
      (funext fun i ↦ (hp.2 i).symm.trans (hq.2 i)))
  have hcell_null : ∀ p, NullMeasurableSet (cell p) μ := fun p ↦ by
    have h1 : NullMeasurableSet {ω | ∀ i, X i ω = p.1 i} μ := by
      simpa [funext_iff] using nullMeasurable_pi_eq hseq.aemeasurable_X p.1
    have h2 : NullMeasurableSet {ω | ∀ i, Z i ω = p.2 i} μ := by
      simpa [funext_iff] using nullMeasurable_pi_eq hseq.aemeasurable_Z p.2
    exact h1.inter h2
  rw [hE, measureReal_biUnion_finset₀ (hdisj.subset (Set.subset_univ _)).aedisjoint
    fun p _ ↦ hcell_null p]
  let e := Equiv.piSplitAt t (fun _ : Fin n ↦ AZ)
  let FX := Finset.univ.filter fun x' : Fin n → AX ↦ x' t = x₀
  let FU := Finset.univ.filter fun u : ({s : Fin n // s ≠ t} → AZ) ↦ g u = y
  have hsum_eq : ∑ p ∈ S, μ.real (cell p) =
      ∑ x' ∈ FX, ∑ a ∈ FA, ∑ u ∈ FU, μ.real (cell (x', e.symm (a, u))) := by
    simp_rw [← Finset.sum_product']
    refine Finset.sum_nbij' (fun p ↦ (p.1, p.2 t, fun s : {s : Fin n // s ≠ t} ↦ p.2 s.1))
      (fun q ↦ (q.1, e.symm (q.2.1, q.2.2)))
      (fun p hp ↦ by
        simp only [S, FX, FU, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_product] at hp ⊢
        exact ⟨hp.1, hp.2.1, hp.2.2⟩)
      (fun q hq ↦ by
        simp only [S, FX, FU, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_product] at hq ⊢
        have hq_eq : (fun s : {s : Fin n // s ≠ t} ↦ e.symm (q.2.1, q.2.2) s.1) = q.2.2 :=
          funext fun s ↦ by simp [e, Equiv.piSplitAt, s.2]
        exact ⟨hq.1, by simpa [e, Equiv.piSplitAt] using hq.2.1, by rw [hq_eq]; exact hq.2.2⟩)
      (fun p _ ↦ Prod.ext rfl (by ext i; by_cases hi : i = t <;> simp [e, Equiv.piSplitAt, hi]))
      (fun q _ ↦ Prod.ext rfl (Prod.ext (by simp [e, Equiv.piSplitAt])
        (by ext s; simp [e, Equiv.piSplitAt, s.2])))
      (fun p _ ↦ congrArg (fun q ↦ μ.real (cell q))
        (Prod.ext rfl (by ext i; by_cases hi : i = t <;> simp [e, Equiv.piSplitAt, hi])))
  rw [hsum_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x' hx' ↦ ?_
  have hinner : ∀ (a : AZ) (u : {s : Fin n // s ≠ t} → AZ), μ.real (cell (x', e.symm (a, u))) =
      (μ.real {ω | ∀ i, X i ω = x' i} * ∏ s : {s : Fin n // s ≠ t}, M (x' s.1) (u s)) *
        M x₀ a := fun a u ↦ by
    dsimp only [cell]
    rw [hseq.joint_prob x' (e.symm (a, u)), prod_piSplitAt M t x' a u,
      (Finset.mem_filter.mp hx').2]
    ring
  simp_rw [hinner, ← Finset.sum_mul]
  rw [← Finset.mul_sum]

/-- Conditioning coordinate `(X t, Z t)` of a DMC sequence on any function `g` of the remaining
noisy outputs `s ≠ t` yields a single-letter `IsDMCPair`. -/
theorem IsDMCSeq.cond_other_isDMCPair {Ω AX AZ β : Type*} {n : ℕ} [MeasurableSpace Ω]
    [Finite AX] [MeasurableSpace AX] [MeasurableSingletonClass AX]
    [Fintype AZ] [MeasurableSpace AZ] [MeasurableSingletonClass AZ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : Matrix AX AZ ℝ} [IsChannelMatrix M]
    {X : Fin n → Ω → AX} {Z : Fin n → Ω → AZ} (hseq : IsDMCSeq μ M X Z)
    (t : Fin n) (g : ({s : Fin n // s ≠ t} → AZ) → β) (y : β) :
    IsDMCPair (μ[|{ω | g (fun s ↦ Z s.1 ω) = y}]) M (X t) (Z t) where
  aemeasurable_X := (hseq.aemeasurable_X t).mono_ac cond_absolutelyContinuous
  aemeasurable_Z := (hseq.aemeasurable_Z t).mono_ac cond_absolutelyContinuous
  joint_prob x₀ z₀ := by
    classical
    let _ := Fintype.ofFinite AX
    let E : Set Ω := {ω | g (fun s ↦ Z s.1 ω) = y}
    rcases eq_or_ne (μ E) 0 with hE0 | hE0
    · change (μ[|E]).real {ω | X t ω = x₀ ∧ Z t ω = z₀} = (μ[|E]).real {ω | X t ω = x₀} * M x₀ z₀
      rw [ProbabilityTheory.cond_eq_zero_of_meas_eq_zero hE0]
      simp
    · have hX_null : NullMeasurableSet {ω | X t ω = x₀} μ :=
        (hseq.aemeasurable_X t).nullMeasurable (measurableSet_singleton x₀)
      have hXZ_null : NullMeasurableSet {ω | X t ω = x₀ ∧ Z t ω = z₀} μ :=
        hX_null.inter ((hseq.aemeasurable_Z t).nullMeasurable (measurableSet_singleton z₀))
      change (μ[|E]).real {ω | X t ω = x₀ ∧ Z t ω = z₀} = (μ[|E]).real {ω | X t ω = x₀} * M x₀ z₀
      rw [cond_real_of_nullMeasurable μ hXZ_null, cond_real_of_nullMeasurable μ hX_null,
        div_mul_eq_mul_div]
      congr 1
      have h1 := cond_other_cell_sum hseq t g y x₀ {z₀}
      have h2 := cond_other_cell_sum hseq t g y x₀ Finset.univ
      simp only [Finset.mem_singleton, Finset.sum_singleton] at h1
      simp only [Finset.mem_univ, and_true, IsChannelMatrix.row_sum_eq_one (M := M) x₀,
        mul_one] at h2
      rw [h1, h2]

/-- Every coordinate `(X t, Z t)` of a DMC sequence is a single-letter `IsDMCPair`. -/
theorem IsDMCSeq.isDMCPair {Ω AX AZ : Type*} {n : ℕ} [MeasurableSpace Ω]
    [Finite AX] [MeasurableSpace AX] [MeasurableSingletonClass AX]
    [Fintype AZ] [MeasurableSpace AZ] [MeasurableSingletonClass AZ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : Matrix AX AZ ℝ} [IsChannelMatrix M]
    {X : Fin n → Ω → AX} {Z : Fin n → Ω → AZ} (hseq : IsDMCSeq μ M X Z) (t : Fin n) :
    IsDMCPair μ M (X t) (Z t) := by
  simpa [ProbabilityTheory.cond_univ] using hseq.cond_other_isDMCPair t (fun _ ↦ ()) ()

/-- Conditioning $X_t$ on $(Z_t, g(Z_{\ne t}))$ equals applying `channelPosterior` to the
conditional distribution of $Z_t$ given $g(Z_{\ne t})$. -/
theorem condProbVec_pair_other_eq_channelPosterior {Ω AX AZ β : Type*} {n : ℕ} [MeasurableSpace Ω]
    [Fintype AX] [MeasurableSpace AX] [MeasurableSingletonClass AX]
    [Fintype AZ] [MeasurableSpace AZ] [MeasurableSingletonClass AZ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : Matrix AX AZ ℝ} [IsInvertibleChannel M]
    {X : Fin n → Ω → AX} {Z : Fin n → Ω → AZ} (hseq : IsDMCSeq μ M X Z)
    (t : Fin n) (g : ({s : Fin n // s ≠ t} → AZ) → β) (y : β) (z : AZ)
    (hpos : μ.real {ω | Z t ω = z ∧ g (fun s ↦ Z s.1 ω) = y} ≠ 0) :
    condProbVec μ (X t) (fun ω ↦ (Z t ω, g (fun s ↦ Z s.1 ω))) (z, y) =
      channelPosterior (condProbVec μ (Z t) (fun ω ↦ g (fun s ↦ Z s.1 ω)) y) M z := by
  let G : Ω → β := fun ω ↦ g (fun s ↦ Z s.1 ω)
  let E : Set Ω := {ω | G ω = y}
  have hE0 : μ E ≠ 0 := fun h0 ↦ hpos (by
    rw [Measure.real, measure_mono_null (show {ω | Z t ω = z ∧ g (fun s ↦ Z s.1 ω) = y} ⊆ E
      from fun _ h ↦ h.2) h0, ENNReal.toReal_zero])
  have hE_real : μ.real E ≠ 0 := by
    rw [Measure.real]
    exact ENNReal.toReal_ne_zero.mpr ⟨hE0, measure_ne_top μ E⟩
  have hP : IsProbabilityMeasure (μ[|E]) := ProbabilityTheory.cond_isProbabilityMeasure hE0
  have hD : IsDMCPair (μ[|E]) M (X t) (Z t) := hseq.cond_other_isDMCPair t g y
  have hpost := condProbVec_eq_channelPosterior hD z
  rw [probVec_cond_eq_condProbVec (hseq.aemeasurable_Z t) G y] at hpost
  ext x
  have hZ_null : NullMeasurableSet {ω | Z t ω = z} μ :=
    (hseq.aemeasurable_Z t).nullMeasurable (measurableSet_singleton z)
  have hXZ_null : NullMeasurableSet {ω | X t ω = x ∧ Z t ω = z} μ :=
    ((hseq.aemeasurable_X t).nullMeasurable (measurableSet_singleton x)).inter hZ_null
  rw [← congrFun hpost x, condProbVec_apply, condProbVec_apply,
    cond_real_of_nullMeasurable μ hXZ_null, cond_real_of_nullMeasurable μ hZ_null,
    div_div_div_cancel_right₀ hE_real]
  congr 1 <;> congr 1 <;> ext ω <;> simp [E, G, and_assoc, and_comm]

/-- Causal posterior identity $P_{X_t \mid Z^t = (z, h)} = F(P_{Z_t \mid Z^{t-1} = h}, \Pi, z)$. -/
theorem condProbVec_causal_eq_channelPosterior {Ω AX AZ : Type*} {n : ℕ} [MeasurableSpace Ω]
    [Fintype AX] [MeasurableSpace AX] [MeasurableSingletonClass AX]
    [Fintype AZ] [MeasurableSpace AZ] [MeasurableSingletonClass AZ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : Matrix AX AZ ℝ} [IsInvertibleChannel M]
    {X : Fin n → Ω → AX} {Z : Fin n → Ω → AZ} (hseq : IsDMCSeq μ M X Z)
    (t : Fin n) (h : Fin t.1 → AZ) (z : AZ)
    (hpos : μ.real {ω | Z t ω = z ∧ ∀ i : Fin t.1, Z ⟨i.1, lt_trans i.2 t.2⟩ ω = h i} ≠ 0) :
    condProbVec μ (X t)
      (fun ω ↦ (Z t ω, fun i : Fin t.1 ↦ Z ⟨i.1, lt_trans i.2 t.2⟩ ω)) (z, h) =
      channelPosterior
        (condProbVec μ (Z t) (fun ω (i : Fin t.1) ↦ Z ⟨i.1, lt_trans i.2 t.2⟩ ω) h) M z :=
  condProbVec_pair_other_eq_channelPosterior hseq t
    (fun u i ↦ u ⟨⟨i.1, lt_trans i.2 t.2⟩, fun heq ↦ Nat.ne_of_lt i.2 (congrArg Fin.val heq)⟩)
    h z (by simpa [funext_iff] using hpos)

/-- Full-sequence posterior identity
$P_{X_t \mid Z^n = z} = F(P_{Z_t \mid Z_{\ne t}}, \Pi, z_t)$. -/
theorem condProbVec_full_eq_channelPosterior {Ω AX AZ : Type*} {n : ℕ} [MeasurableSpace Ω]
    [Fintype AX] [MeasurableSpace AX] [MeasurableSingletonClass AX]
    [Fintype AZ] [MeasurableSpace AZ] [MeasurableSingletonClass AZ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : Matrix AX AZ ℝ} [IsInvertibleChannel M]
    {X : Fin n → Ω → AX} {Z : Fin n → Ω → AZ} (hseq : IsDMCSeq μ M X Z)
    (t : Fin n) (zFull : Fin n → AZ)
    (hpos : μ.real {ω | ∀ i : Fin n, Z i ω = zFull i} ≠ 0) :
    condProbVec μ (X t) (fun ω i ↦ Z i ω) zFull =
      channelPosterior
        (condProbVec μ (Z t) (fun ω (s : {s : Fin n // s ≠ t}) ↦ Z s.1 ω)
          (fun s ↦ zFull s.1)) M (zFull t) := by
  let u : {s : Fin n // s ≠ t} → AZ := fun s ↦ zFull s.1
  have hiff : ∀ ω, (fun i : Fin n ↦ Z i ω) = zFull ↔
      Z t ω = zFull t ∧ (fun s : {s : Fin n // s ≠ t} ↦ Z s.1 ω) = u := fun ω ↦ by
    simp only [u, funext_iff, Subtype.forall]
    exact ⟨fun h ↦ ⟨h t, fun i _ ↦ h i⟩, fun ⟨ht, hs⟩ i ↦ if hi : i = t then hi ▸ ht else hs i hi⟩
  have hmain := condProbVec_pair_other_eq_channelPosterior hseq
    t id u (zFull t) (by
      convert hpos using 2; ext ω; simp only [Set.mem_ofPred_eq]; dsimp only [id_eq]
      rw [← hiff ω, funext_iff])
  dsimp only [id_eq] at hmain
  ext x
  rw [← congrFun hmain x]
  simp only [condProbVec_apply]
  congr 1 <;> congr 1 <;> ext ω <;> simp [hiff ω]

/-- Lookahead posterior identity: for `t + l < N`, conditioning $X_t$ on $Z^{t+l}$ equals
applying `channelPosterior` to $P_{Z_t \mid (Z^{t-1}, Z_{t+1}^{t+l})}$ at $Z_t$. -/
theorem condProbVec_lookahead_eq_channelPosterior {Ω AX AZ : Type*} {N : ℕ} [MeasurableSpace Ω]
    [Fintype AX] [MeasurableSpace AX] [MeasurableSingletonClass AX]
    [Fintype AZ] [MeasurableSpace AZ] [MeasurableSingletonClass AZ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : Matrix AX AZ ℝ} [IsInvertibleChannel M]
    {X : Fin N → Ω → AX} {Z : Fin N → Ω → AZ} (hseq : IsDMCSeq μ M X Z)
    (t l : ℕ) (htl : t + l < N) (w : Fin (t + l + 1) → AZ)
    (hpos : μ.real {ω | ∀ i : Fin (t + l + 1), Z ⟨i.1, by omega⟩ ω = w i} ≠ 0) :
    condProbVec μ (X ⟨t, by omega⟩)
        (fun ω (i : Fin (t + l + 1)) ↦ Z ⟨i.1, by omega⟩ ω) w =
      channelPosterior
        (condProbVec μ (Z ⟨t, by omega⟩)
          (fun ω ↦ (fun i : Fin t ↦ Z ⟨i.1, by omega⟩ ω,
            fun j : Fin l ↦ Z ⟨t + 1 + j.1, by omega⟩ ω))
          (fun i ↦ w ⟨i.1, by omega⟩, fun j ↦ w ⟨t + 1 + j.1, by omega⟩))
        M (w ⟨t, by omega⟩) := by
  let tFin : Fin N := ⟨t, by omega⟩
  let g : ({s : Fin N // s ≠ tFin} → AZ) → (Fin t → AZ) × (Fin l → AZ) :=
    fun u ↦
      (fun i ↦ u ⟨⟨i.1, by omega⟩, by
        intro heq; have := congrArg Fin.val heq; dsimp [tFin] at this; omega⟩,
      fun j ↦ u ⟨⟨t + 1 + j.1, by omega⟩, by
        intro heq; have := congrArg Fin.val heq; dsimp [tFin] at this; omega⟩)
  let y : (Fin t → AZ) × (Fin l → AZ) :=
    (fun i ↦ w ⟨i.1, by omega⟩, fun j ↦ w ⟨t + 1 + j.1, by omega⟩)
  have hiff : ∀ ω, (fun i : Fin (t + l + 1) ↦ Z ⟨i.1, by omega⟩ ω) = w ↔
      Z tFin ω = w ⟨t, by omega⟩ ∧ g (fun s ↦ Z s.1 ω) = y := fun ω ↦ by
    simp only [g, y, tFin, funext_iff, Prod.ext_iff]
    refine ⟨fun hw ↦ ⟨hw ⟨t, by omega⟩, fun i ↦ hw ⟨i.1, by omega⟩,
      fun j ↦ hw ⟨t + 1 + j.1, by omega⟩⟩, fun ⟨ht, hh, hf⟩ k ↦ ?_⟩
    rcases lt_trichotomy k.1 t with hlt | heq | hgt
    · simpa using hh ⟨k.1, hlt⟩
    · convert ht using 2 <;> exact Fin.ext heq
    · have hj : k.1 - (t + 1) < l := by omega
      have hk_eq : (⟨t + 1 + (k.1 - (t + 1)), by omega⟩ : Fin (t + l + 1)) = k :=
        Fin.ext (by dsimp; omega)
      have hk_eq' : (⟨t + 1 + (k.1 - (t + 1)), by omega⟩ : Fin N) = ⟨k.1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      simpa [hk_eq, hk_eq'] using hf ⟨k.1 - (t + 1), hj⟩
  have hmain := condProbVec_pair_other_eq_channelPosterior hseq
    tFin g y (w ⟨t, by omega⟩) (by
      convert hpos using 2
      ext ω
      simp only [Set.mem_ofPred_eq, ← hiff ω, funext_iff])
  rw [← hmain]
  ext x
  simp only [condProbVec_apply]
  congr 1 <;> congr 1 <;> ext ω <;> simp only [Set.mem_ofPred_eq, Prod.ext_iff, hiff ω]
  simp [tFin]

/-- Conditioning $X_t$ on any function $g(Z_{\ne t})$ of the remaining channel outputs satisfies
$P_{X_t \mid g(Z_{\ne t}) = y} = \Pi^{-\top} P_{Z_t \mid g(Z_{\ne t}) = y}$. -/
theorem condProbVec_other_eq_invTranspose_mulVec {Ω AX AZ β : Type*} {n : ℕ} [MeasurableSpace Ω]
    [Fintype AX] [MeasurableSpace AX] [MeasurableSingletonClass AX]
    [Fintype AZ] [MeasurableSpace AZ] [MeasurableSingletonClass AZ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : Matrix AX AZ ℝ} [IsInvertibleChannel M]
    {X : Fin n → Ω → AX} {Z : Fin n → Ω → AZ} (hseq : IsDMCSeq μ M X Z)
    (t : Fin n) (g : ({s : Fin n // s ≠ t} → AZ) → β) (y : β) :
    condProbVec μ (X t) (fun ω ↦ g (fun s ↦ Z s.1 ω)) y =
      (invTranspose M).mulVec (condProbVec μ (Z t) (fun ω ↦ g (fun s ↦ Z s.1 ω)) y) := by
  let G : Ω → β := fun ω ↦ g (fun s ↦ Z s.1 ω)
  let E : Set Ω := {ω | G ω = y}
  rcases eq_or_ne (μ E) 0 with hE0 | hE0
  · have hEr : μ.real E = 0 := by simp [Measure.real, hE0]
    rw [show condProbVec μ (X t) G y = 0 by ext x; simp [condProbVec_apply, G, E, hEr],
      show condProbVec μ (Z t) G y = 0 by ext z; simp [condProbVec_apply, G, E, hEr],
      Matrix.mulVec_zero]
  · have hP : IsProbabilityMeasure (μ[|E]) := ProbabilityTheory.cond_isProbabilityMeasure hE0
    have hD : IsDMCPair (μ[|E]) M (X t) (Z t) := hseq.cond_other_isDMCPair t g y
    have hinv := probVec_X_eq_invTranspose_mulVec hD
    rwa [probVec_cond_eq_condProbVec (hseq.aemeasurable_X t) G y,
      probVec_cond_eq_condProbVec (hseq.aemeasurable_Z t) G y] at hinv

/-- Delayed posterior identity $P_{X_t \mid Z^{t-d} = h} = \Pi^{-\top} P_{Z_t \mid Z^{t-d} = h}$
for delay `1 ≤ d` (where 0-indexed step `t : Fin n` observes prefix length `(t.1 + 1) - d`). -/
theorem condProbVec_delay_eq_invTranspose_mulVec {Ω AX AZ : Type*} {n : ℕ} [MeasurableSpace Ω]
    [Fintype AX] [MeasurableSpace AX] [MeasurableSingletonClass AX]
    [Fintype AZ] [MeasurableSpace AZ] [MeasurableSingletonClass AZ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : Matrix AX AZ ℝ} [IsInvertibleChannel M]
    {X : Fin n → Ω → AX} {Z : Fin n → Ω → AZ} (hseq : IsDMCSeq μ M X Z)
    {d : ℕ} (hd : 1 ≤ d) (t : Fin n) (h : Fin ((t.1 + 1) - d) → AZ) :
    condProbVec μ (X t)
        (fun ω (i : Fin ((t.1 + 1) - d)) ↦ Z ⟨i.1, by have := t.2; omega⟩ ω) h =
      (invTranspose M).mulVec
        (condProbVec μ (Z t)
          (fun ω (i : Fin ((t.1 + 1) - d)) ↦ Z ⟨i.1, by have := t.2; omega⟩ ω) h) :=
  condProbVec_other_eq_invTranspose_mulVec hseq t
    (fun u (i : Fin ((t.1 + 1) - d)) ↦
      u ⟨⟨i.1, by have := t.2; omega⟩, by
        intro heq
        have hval : i.1 = t.1 := congrArg Fin.val heq
        have hi := i.2
        omega⟩) h

end DMCPosteriors

/-! ### 2. Bayes optimality and single-letter excess-loss perturbation bounds -/

section BayesOptimalityAndPerturbation

/-- Optimal estimator characterization: for any discrete observation `W` and estimator `f(W)`,
the Bayes estimator $\hat{X}_B(P_{X \mid W})$ minimizes expected loss. -/
theorem integral_bayesEstimator_condProbVec_le {Ω AX AHat WType : Type*} [MeasurableSpace Ω]
    [Fintype AX] [MeasurableSpace AX] [MeasurableSingletonClass AX]
    [Fintype AHat] [Nonempty AHat]
    [Finite WType] [MeasurableSpace WType] [MeasurableSingletonClass WType]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Λ : AX → AHat → ℝ} {X : Ω → AX} {W : Ω → WType}
    (hX : AEMeasurable X μ) (hW : AEMeasurable W μ) (f : WType → AHat) :
    ∫ ω, Λ (X ω) (bayesEstimator Λ (condProbVec μ X W (W ω))) ∂μ ≤
      ∫ ω, Λ (X ω) (f (W ω)) ∂μ := by
  let _ := Fintype.ofFinite WType
  let φ : Ω → AX × WType := fun ω ↦ (X ω, W ω)
  have hφ : AEMeasurable φ μ := hX.prodMk hW
  rw [integral_comp_eq_sum hφ (fun p ↦ Λ p.1 (bayesEstimator Λ (condProbVec μ X W p.2))),
    integral_comp_eq_sum hφ (fun p ↦ Λ p.1 (f p.2)),
    Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine Finset.sum_le_sum fun w _ ↦ ?_
  rcases eq_or_ne (μ.real {ω | W ω = w}) 0 with hw0 | hw0
  · have h0 : ∀ x, probVec μ φ (x, w) = 0 := fun x ↦ probVec_pair_eq_zero_of_snd X W hw0 x
    simp_rw [h0]
    simp
  · have hprob : ∀ x : AX, probVec μ φ (x, w) =
        μ.real {ω | W ω = w} * condProbVec μ X W w x := fun x ↦ by
      rw [probVec_apply, condProbVec_apply, mul_div_cancel₀ _ hw0]
      congr 1; ext ω; simp [φ, Prod.ext_iff]
    simp_rw [hprob, mul_assoc, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (by simpa [mul_comm] using bayesEstimator_le Λ (condProbVec μ X W w) (f w))
      measureReal_nonneg

/-- For a single-letter invertible DMC pair `(X, Z)`, `channelBayesEstimator Λ M (probVec μ Z)`
attains the Bayes-optimal expected loss. -/
theorem integral_channelBayesEstimator_eq_opt {Ω AX AZ AHat : Type*} [MeasurableSpace Ω]
    [Fintype AX] [MeasurableSpace AX] [MeasurableSingletonClass AX]
    [Fintype AZ] [MeasurableSpace AZ] [MeasurableSingletonClass AZ]
    [Fintype AHat] [Nonempty AHat]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : Matrix AX AZ ℝ} [IsInvertibleChannel M]
    (Λ : AX → AHat → ℝ) {X : Ω → AX} {Z : Ω → AZ} [hpair : IsDMCPair μ M X Z] :
    ∫ ω, Λ (X ω) (channelBayesEstimator Λ M (probVec μ Z) (Z ω)) ∂μ =
      ∫ ω, Λ (X ω) (bayesEstimator Λ (condProbVec μ X Z (Z ω))) ∂μ := by
  let φ : Ω → AX × AZ := fun ω ↦ (X ω, Z ω)
  have hφ : AEMeasurable φ μ := hpair.aemeasurable_X.prodMk hpair.aemeasurable_Z
  rw [integral_comp_eq_sum hφ (fun p ↦ Λ p.1 (channelBayesEstimator Λ M (probVec μ Z) p.2)),
    integral_comp_eq_sum hφ (fun p ↦ Λ p.1 (bayesEstimator Λ (condProbVec μ X Z p.2))),
    Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  rw [channelBayesEstimator_apply, condProbVec_eq_channelPosterior hpair z]

private lemma channelBayesEstimator_sub_term {Ω AX AZ AHat : Type*} [MeasurableSpace Ω]
    [Fintype AX] [MeasurableSpace AX] [MeasurableSingletonClass AX]
    [Fintype AZ] [MeasurableSpace AZ] [MeasurableSingletonClass AZ]
    [Fintype AHat] [Nonempty AHat]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : Matrix AX AZ ℝ} [IsInvertibleChannel M]
    {Λ : AX → AHat → ℝ} (hΛ : ∀ x xHat, 0 ≤ Λ x xHat)
    {X : Ω → AX} {Z : Ω → AZ} [hpair : IsDMCPair μ M X Z]
    {qZ : AZ → ℝ} (hqZ : ∀ z, 0 ≤ qZ z) (z : AZ) :
    (∑ x : AX, probVec μ (fun ω ↦ (X ω, Z ω)) (x, z) * Λ x (channelBayesEstimator Λ M qZ z)) -
      (∑ x : AX, probVec μ (fun ω ↦ (X ω, Z ω)) (x, z) *
        Λ x (channelBayesEstimator Λ M (probVec μ Z) z)) ≤
      lossMax Λ * (∑ x : AX, |M x z|) * invTransposeMax M *
        ∑ z' : AZ, |probVec μ Z z' - qZ z'| := by
  let φ : Ω → AX × AZ := fun ω ↦ (X ω, Z ω)
  have hφ : AEMeasurable φ μ := hpair.aemeasurable_X.prodMk hpair.aemeasurable_Z
  rcases eq_or_ne (probVec μ Z z) 0 with hz0 | hz0
  · have h0 : ∀ x, probVec μ (fun ω ↦ (X ω, Z ω)) (x, z) = 0 :=
      fun x ↦ probVec_pair_eq_zero_of_snd X Z (by simpa [probVec_apply] using hz0) x
    simp_rw [h0]
    simp only [zero_mul, Finset.sum_const_zero, sub_self]
    positivity [lossMax_nonneg hΛ, invTransposeMax_nonneg M]
  · have hz_pos : 0 < probVec μ Z z := lt_of_le_of_ne (probVec_nonneg μ Z z) hz0.symm
    rcases eq_or_lt_of_le (hqZ z) with hqz0 | hqz_pos
    · have hsum_phi : ∑ x : AX, probVec μ φ (x, z) = probVec μ Z z := by
        have hdisj :
            Set.PairwiseDisjoint (Finset.univ : Finset AX) (fun x ↦ {ω | φ ω = (x, z)}) :=
          fun _ _ _ _ hx ↦ Set.disjoint_left.mpr fun ω h₁ h₂ ↦ by
            simp only [Set.mem_ofPred_eq, Prod.ext_iff, φ] at h₁ h₂
            exact hx (h₁.1.symm.trans h₂.1)
        rw [probVec_apply, show {ω | Z ω = z} = ⋃ x ∈ Finset.univ, {ω | φ ω = (x, z)} by
          ext ω; simp [φ, Prod.ext_iff], measureReal_biUnion_finset₀ hdisj.aedisjoint
          fun x _ ↦ hφ.nullMeasurable (measurableSet_singleton (x, z))]
        simp_rw [probVec_apply]
      have hsing : probVec μ Z z ≤ ∑ z' : AZ, |probVec μ Z z' - qZ z'| := by
        rw [← abs_of_nonneg (probVec_nonneg μ Z z), show probVec μ Z z = probVec μ Z z - qZ z by
          rw [← hqz0, sub_zero]]
        exact Finset.single_le_sum (f := fun z' ↦ |probVec μ Z z' - qZ z'|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ z)
      calc (∑ x : AX, probVec μ φ (x, z) * Λ x (channelBayesEstimator Λ M qZ z)) -
            (∑ x : AX, probVec μ φ (x, z) * Λ x (channelBayesEstimator Λ M (probVec μ Z) z))
          = ∑ x : AX, probVec μ φ (x, z) * (Λ x (channelBayesEstimator Λ M qZ z) -
              Λ x (channelBayesEstimator Λ M (probVec μ Z) z)) := by
            simp_rw [mul_sub, Finset.sum_sub_distrib]
        _ ≤ ∑ x : AX, probVec μ φ (x, z) * lossMax Λ := Finset.sum_le_sum fun x _ ↦
            mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr
              ((le_lossMax Λ x _).trans (le_add_of_nonneg_right (hΛ x _)))) (probVec_nonneg μ φ _)
        _ = lossMax Λ * 1 * probVec μ Z z := by rw [← Finset.sum_mul, hsum_phi]; ring
        _ ≤ lossMax Λ * (invTransposeMax M * ∑ x : AX, |M x z|) *
              ∑ z' : AZ, |probVec μ Z z' - qZ z'| :=
            mul_le_mul (mul_le_mul_of_nonneg_left (one_le_invTransposeMax_mul_col_sum (M := M) z)
              (lossMax_nonneg hΛ)) hsing (probVec_nonneg μ Z z)
              (by positivity [lossMax_nonneg hΛ, invTransposeMax_nonneg M])
        _ = _ := by ring
    · have hprob_eq : ∀ x : AX,
          probVec μ φ (x, z) = M x z * (invTranspose M).mulVec (probVec μ Z) x := fun x ↦ by
        rw [probVec_apply, show {ω | φ ω = (x, z)} = {ω | X ω = x ∧ Z ω = z} by
            ext ω; simp [φ, Prod.ext_iff], hpair.joint_prob x z]
        have hx := congrFun (probVec_X_eq_invTranspose_mulVec hpair) x
        rw [probVec_apply] at hx
        rw [hx, mul_comm]
      rw [channelBayesEstimator_eq_bayesEstimator_mul Λ M hqz_pos,
        channelBayesEstimator_eq_bayesEstimator_mul Λ M hz_pos]
      let v₁ : AX → ℝ := fun x ↦ M x z * (invTranspose M).mulVec (probVec μ Z) x
      let v₂ : AX → ℝ := fun x ↦ M x z * (invTranspose M).mulVec qZ x
      rw [show (∑ x : AX, probVec μ φ (x, z) * Λ x (bayesEstimator Λ v₂)) -
            (∑ x : AX, probVec μ φ (x, z) * Λ x (bayesEstimator Λ v₁)) =
            ∑ x : AX, Λ x (bayesEstimator Λ v₂) * v₁ x -
              ∑ x : AX, Λ x (bayesEstimator Λ v₁) * v₁ x by
          congr 1 <;> refine Finset.sum_congr rfl fun x _ ↦ ?_ <;> rw [hprob_eq x] <;> ring]
      refine (bayes_score_sub_le_lossMax_mul_l1 hΛ v₁ v₂).trans ?_
      have hl1 : ∑ x : AX, |v₁ x - v₂ x| ≤
          (∑ x : AX, |M x z|) * invTransposeMax M * ∑ z' : AZ, |probVec μ Z z' - qZ z'| := by
        calc ∑ x : AX, |v₁ x - v₂ x|
            ≤ ∑ x : AX, |M x z| * (invTransposeMax M * ∑ z' : AZ, |probVec μ Z z' - qZ z'|) :=
              Finset.sum_le_sum fun x _ ↦ by
                rw [show v₁ x - v₂ x = M x z * ∑ z' : AZ,
                  invTranspose M x z' * (probVec μ Z z' - qZ z') by
                  simp only [v₁, v₂, Matrix.mulVec, dotProduct]
                  rw [← mul_sub, ← Finset.sum_sub_distrib]
                  simp_rw [← mul_sub], abs_mul]
                exact mul_le_mul_of_nonneg_left (abs_sum_invTranspose_mul_le M x _) (abs_nonneg _)
          _ = _ := by rw [← Finset.sum_mul, mul_assoc]
      calc lossMax Λ * ∑ x : AX, |v₁ x - v₂ x|
          ≤ lossMax Λ * ((∑ x : AX, |M x z|) * invTransposeMax M *
              ∑ z' : AZ, |probVec μ Z z' - qZ z'|) :=
            mul_le_mul_of_nonneg_left hl1 (lossMax_nonneg hΛ)
        _ = _ := by ring

/-- Single-letter excess risk of using a mismatched nonnegative vector `qZ` inside
`channelBayesEstimator` instead of `probVec μ Z`:
$\mathbb{E}[\Lambda(X, \hat{X}_B^{q_Z}(Z)) - \Lambda(X, \hat{X}_B^{P_Z}(Z))] \le
C_1(\Pi)\,\Lambda_{\max}\,\|P_Z - q_Z\|_1$. -/
theorem integral_channelBayesEstimator_sub_le {Ω AX AZ AHat : Type*} [MeasurableSpace Ω]
    [Fintype AX] [MeasurableSpace AX] [MeasurableSingletonClass AX]
    [Fintype AZ] [MeasurableSpace AZ] [MeasurableSingletonClass AZ]
    [Fintype AHat] [Nonempty AHat]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : Matrix AX AZ ℝ} [IsInvertibleChannel M]
    {Λ : AX → AHat → ℝ} (hΛ : ∀ x xHat, 0 ≤ Λ x xHat)
    {X : Ω → AX} {Z : Ω → AZ} [hpair : IsDMCPair μ M X Z]
    {qZ : AZ → ℝ} (hqZ : ∀ z, 0 ≤ qZ z) :
    ∫ ω, Λ (X ω) (channelBayesEstimator Λ M qZ (Z ω)) ∂μ -
      ∫ ω, Λ (X ω) (channelBayesEstimator Λ M (probVec μ Z) (Z ω)) ∂μ ≤
      channelConstC1 M * lossMax Λ * ∑ z : AZ, |probVec μ Z z - qZ z| := by
  let φ : Ω → AX × AZ := fun ω ↦ (X ω, Z ω)
  have hφ : AEMeasurable φ μ := hpair.aemeasurable_X.prodMk hpair.aemeasurable_Z
  rw [integral_comp_eq_sum hφ (fun p ↦ Λ p.1 (channelBayesEstimator Λ M qZ p.2)),
    integral_comp_eq_sum hφ (fun p ↦ Λ p.1 (channelBayesEstimator Λ M (probVec μ Z) p.2)),
    Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, ← Finset.sum_sub_distrib]
  calc ∑ z : AZ, ((∑ x : AX, probVec μ φ (x, z) * Λ x (channelBayesEstimator Λ M qZ z)) -
          (∑ x : AX, probVec μ φ (x, z) * Λ x (channelBayesEstimator Λ M (probVec μ Z) z)))
      ≤ ∑ z : AZ, lossMax Λ * (∑ x : AX, |M x z|) * invTransposeMax M *
          ∑ z' : AZ, |probVec μ Z z' - qZ z'| :=
        Finset.sum_le_sum fun z _ ↦ channelBayesEstimator_sub_term hΛ hqZ z
    _ = channelConstC1 M * lossMax Λ * ∑ z' : AZ, |probVec μ Z z' - qZ z'| := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
        rw [sum_col_l1_eq_card M, channelConstC1_def]
        ring

/-- Excess risk of using the marginal Bayes estimator $\hat{X}_B(\Pi^{-\top} q_Z)$ over
$\hat{X}_B(\Pi^{-\top} P_Z)$:
$\mathbb{E}[\Lambda(X, \hat{X}_B(\Pi^{-\top} q_Z))] -
\mathbb{E}[\Lambda(X, \hat{X}_B(\Pi^{-\top} P_Z))] \le
C_1(\Pi)\,\Lambda_{\max}\,\|P_Z - q_Z\|_1$. -/
theorem integral_bayesEstimator_invTranspose_sub_le {Ω AX AZ AHat : Type*} [MeasurableSpace Ω]
    [Fintype AX] [MeasurableSpace AX] [MeasurableSingletonClass AX]
    [Fintype AZ] [MeasurableSpace AZ] [MeasurableSingletonClass AZ]
    [Fintype AHat] [Nonempty AHat]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : Matrix AX AZ ℝ} [IsInvertibleChannel M]
    {Λ : AX → AHat → ℝ} (hΛ : ∀ x xHat, 0 ≤ Λ x xHat)
    {X : Ω → AX} {Z : Ω → AZ} [hpair : IsDMCPair μ M X Z] (qZ : AZ → ℝ) :
    ∫ ω, Λ (X ω) (bayesEstimator Λ ((invTranspose M).mulVec qZ)) ∂μ -
      ∫ ω, Λ (X ω) (bayesEstimator Λ ((invTranspose M).mulVec (probVec μ Z))) ∂μ ≤
      channelConstC1 M * lossMax Λ * ∑ z : AZ, |probVec μ Z z - qZ z| := by
  have hX := hpair.aemeasurable_X
  have hPX := probVec_X_eq_invTranspose_mulVec hpair
  rw [integral_comp_eq_sum hX (fun x ↦ Λ x (bayesEstimator Λ ((invTranspose M).mulVec qZ))),
    integral_comp_eq_sum hX
      (fun x ↦ Λ x (bayesEstimator Λ ((invTranspose M).mulVec (probVec μ Z)))),
    show (∑ x : AX, probVec μ X x * Λ x (bayesEstimator Λ ((invTranspose M).mulVec qZ))) -
        (∑ x : AX, probVec μ X x *
          Λ x (bayesEstimator Λ ((invTranspose M).mulVec (probVec μ Z)))) =
        ∑ x : AX, Λ x (bayesEstimator Λ ((invTranspose M).mulVec qZ)) * probVec μ X x -
          ∑ x : AX, Λ x (bayesEstimator Λ (probVec μ X)) * probVec μ X x by
      rw [← hPX]
      congr 1 <;> refine Finset.sum_congr rfl fun x _ ↦ mul_comm _ _]
  refine (bayes_score_sub_le_lossMax_mul_l1 hΛ (probVec μ X) ((invTranspose M).mulVec qZ)).trans ?_
  rw [hPX]
  calc lossMax Λ *
        ∑ x : AX, |(invTranspose M).mulVec (probVec μ Z) x - (invTranspose M).mulVec qZ x|
      ≤ lossMax Λ * (channelConstC1 M * ∑ z : AZ, |probVec μ Z z - qZ z|) :=
        mul_le_mul_of_nonneg_left (l1_invTranspose_mulVec_sub_le M (probVec μ Z) qZ)
          (lossMax_nonneg hΛ)
    _ = _ := by ring

/-- Symmetric risk difference bound between two candidate vectors `qZ₁` and `qZ₂`:
$|\mathbb{E}[\Lambda(X, \hat{X}_B(\Pi^{-\top} q_{Z,1}))] -
\mathbb{E}[\Lambda(X, \hat{X}_B(\Pi^{-\top} q_{Z,2}))]| \le
C_1(\Pi)\,\Lambda_{\max}\,(\|P_Z - q_{Z,1}\|_1 + \|P_Z - q_{Z,2}\|_1)$. -/
theorem abs_integral_bayesEstimator_invTranspose_sub_le {Ω AX AZ AHat : Type*} [MeasurableSpace Ω]
    [Fintype AX] [MeasurableSpace AX] [MeasurableSingletonClass AX]
    [Fintype AZ] [MeasurableSpace AZ] [MeasurableSingletonClass AZ]
    [Fintype AHat] [Nonempty AHat]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : Matrix AX AZ ℝ} [IsInvertibleChannel M]
    {Λ : AX → AHat → ℝ} (hΛ : ∀ x xHat, 0 ≤ Λ x xHat)
    {X : Ω → AX} {Z : Ω → AZ} [hpair : IsDMCPair μ M X Z] (qZ₁ qZ₂ : AZ → ℝ) :
    |∫ ω, Λ (X ω) (bayesEstimator Λ ((invTranspose M).mulVec qZ₁)) ∂μ -
      ∫ ω, Λ (X ω) (bayesEstimator Λ ((invTranspose M).mulVec qZ₂)) ∂μ| ≤
      channelConstC1 M * lossMax Λ *
        (∑ z : AZ, |probVec μ Z z - qZ₁ z| + ∑ z : AZ, |probVec μ Z z - qZ₂ z|) := by
  let I₁ := ∫ ω, Λ (X ω) (bayesEstimator Λ ((invTranspose M).mulVec qZ₁)) ∂μ
  let I₂ := ∫ ω, Λ (X ω) (bayesEstimator Λ ((invTranspose M).mulVec qZ₂)) ∂μ
  let I₀ := ∫ ω, Λ (X ω) (bayesEstimator Λ ((invTranspose M).mulVec (probVec μ Z))) ∂μ
  have hnonneg : ∀ q : AZ → ℝ,
      0 ≤ ∫ ω, Λ (X ω) (bayesEstimator Λ ((invTranspose M).mulVec q)) ∂μ - I₀ := fun q ↦ by
    have hX := hpair.aemeasurable_X
    have hPX := probVec_X_eq_invTranspose_mulVec hpair
    rw [integral_comp_eq_sum hX (fun x ↦ Λ x (bayesEstimator Λ ((invTranspose M).mulVec q))),
      show I₀ = ∑ x : AX, probVec μ X x * Λ x (bayesEstimator Λ (probVec μ X)) by
        simpa [hPX] using integral_comp_eq_sum hX
          (fun x ↦ Λ x (bayesEstimator Λ ((invTranspose M).mulVec (probVec μ Z)))), sub_nonneg]
    simpa [mul_comm] using
      bayesEstimator_le Λ (probVec μ X) (bayesEstimator Λ ((invTranspose M).mulVec q))
  calc |I₁ - I₂| = |(I₁ - I₀) - (I₂ - I₀)| := by ring_nf
    _ ≤ |I₁ - I₀| + |I₂ - I₀| := abs_sub _ _
    _ = (I₁ - I₀) + (I₂ - I₀) := by rw [abs_of_nonneg (hnonneg qZ₁), abs_of_nonneg (hnonneg qZ₂)]
    _ ≤ channelConstC1 M * lossMax Λ * ∑ z : AZ, |probVec μ Z z - qZ₁ z| +
        channelConstC1 M * lossMax Λ * ∑ z : AZ, |probVec μ Z z - qZ₂ z| :=
      add_le_add (integral_bayesEstimator_invTranspose_sub_le hΛ qZ₁)
        (integral_bayesEstimator_invTranspose_sub_le hΛ qZ₂)
    _ = _ := by ring

end BayesOptimalityAndPerturbation

end Papers.arxiv_2501_10609
