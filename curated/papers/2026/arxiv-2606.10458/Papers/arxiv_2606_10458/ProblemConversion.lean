module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aolin Xu, "Minimum Distortion Quantization
   with Specified Output Distribution", arXiv:2606.10458 (v1), https://arxiv.org/abs/2606.10458v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_10458.Defs

/-!
# MMSE Decomposition and Quantizer-to-Partition Problem Conversion

This module formalizes Section II and Section III.A (`\label{eq:mmse_decomp}` and
`\label{lm:convert_f_S}`) of Aolin Xu, *Minimum Distortion Quantization with Specified Output
Distribution* (`arXiv:2606.10458v1`), under standard Lean axioms:

1. **Alphabet-bijection invariance of MMSE (`mmse_comp_equiv`)**: relabeling discrete quantizer
   outputs by an equivalence `e : α ≃ β` leaves `mmse P W X` unchanged.
2. **Orthogonal conditional-mean decomposition (`integral_sq_sub_eq_add_condMean`,
   `mmse_eq_integral_sub_condMean`, `mmse_eq_secondMoment_sub`, `lawMmse_eq_secondMoment_sub`)**:
   for a square-integrable real random variable `W` and finite discrete observation `X`,
   $\mathbb{E}[(W - g(X))^2] = \mathbb{E}[(W - \mathbb{E}[W \mid X])^2] +
   \mathbb{E}[(\mathbb{E}[W \mid X] - g(X))^2]$, yielding
   $\mathrm{mmse}(W \mid X) = \mathbb{E}[W^2] - \mathbb{E}[\mathbb{E}[W \mid X]^2]$.
3. **Quantizer-to-partition correspondence (`inducedPartition`, `quantizerOfPartition`,
   `sSup_lawCondMeanSq_eq_sSup_partitionObjective`, `quantizerOfPartition_isMin_lawMmse`)**:
   for an atomless source law `μ` on `ℝ`, feasible quantizers `f : ℝ → Fin k` with `f(W) ~ p`
   correspond via the quantile function `μ.quantile` and cumulative distribution function
   `ProbabilityTheory.cdf μ` to admissible unit-interval partitions `S : Fin k → Set ℝ`, preserving
   the conditional-mean second-moment objective and reducing MMSE minimization to maximizing
   `partitionObjective μ p S`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Function MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2606_10458

/-! ### MMSE invariance under output relabeling and orthogonal decomposition -/

section MmseDecomposition

variable {Ω α β : Type*}

/-- Relabeling the output of a discrete observation `X : Ω → α` by an equivalence `e : α ≃ β`
does not change the minimum mean squared error `mmse P W X`. -/
theorem mmse_comp_equiv [MeasurableSpace Ω] (P : Measure Ω) (W : Ω → ℝ) (X : Ω → α)
    (e : α ≃ β) :
    mmse P W (e ∘ X) = mmse P W X := by
  rw [mmse_def, mmse_def]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g ∘ e, rfl⟩
  · rintro ⟨g, rfl⟩
    refine ⟨g ∘ e.symm, ?_⟩
    simp

private lemma integrable_sub_const_sq [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {W : Ω → ℝ} (hW : MemLp W 2 P) (c : ℝ) :
    Integrable (fun ω ↦ (W ω - c) ^ 2) P := by
  have h1 : Integrable W P := hW.integrable one_le_two
  have h2 : Integrable (fun ω ↦ W ω ^ 2) P := hW.integrable_sq
  have hEq : (fun ω ↦ (W ω - c) ^ 2) =
      fun ω ↦ W ω ^ 2 - 2 * c * W ω + c ^ 2 := by
    ext ω
    ring
  rw [hEq]
  exact (h2.sub (h1.const_mul (2 * c))).add (integrable_const (c ^ 2))

private lemma integrable_sq_sub_discrete [MeasurableSpace Ω] [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : Measure Ω) [IsProbabilityMeasure P] {W : Ω → ℝ}
    (hW : MemLp W 2 P) {X : Ω → α} (hX : Measurable X) (g : α → ℝ) :
    Integrable (fun ω ↦ (W ω - g (X ω)) ^ 2) P := by
  have _ := Fintype.ofFinite α
  have huniv : (⋃ i ∈ (Finset.univ : Finset α), X ⁻¹' {i}) = Set.univ := by
    ext ω
    simp
  rw [← integrableOn_univ, ← huniv, integrableOn_finset_iUnion]
  intro i _
  refine (integrable_sub_const_sq P hW (g i)).integrableOn.congr_fun (fun ω hω ↦ ?_)
    (hX (measurableSet_singleton i))
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
  simp [hω]

private lemma integrable_sq_discrete_sub [MeasurableSpace Ω] [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → α}
    (hX : Measurable X) (g₁ g₂ : α → ℝ) :
    Integrable (fun ω ↦ (g₁ (X ω) - g₂ (X ω)) ^ 2) P := by
  have _ := Fintype.ofFinite α
  have huniv : (⋃ i ∈ (Finset.univ : Finset α), X ⁻¹' {i}) = Set.univ := by
    ext ω
    simp
  rw [← integrableOn_univ, ← huniv, integrableOn_finset_iUnion]
  intro i _
  refine (integrable_const ((g₁ i - g₂ i) ^ 2)).integrableOn.congr_fun (fun ω hω ↦ ?_)
    (hX (measurableSet_singleton i))
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
  simp [hω]

private lemma setIntegral_fiber_cross_zero [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {W : Ω → ℝ}
    (hW : MemLp W 2 P) (X : Ω → α) (g : α → ℝ) (i : α) :
    ∫ ω in X ⁻¹' {i}, 2 * (condMean P W X i - g i) * (W ω - condMean P W X i) ∂P = 0 := by
  set m := condMean P W X i
  have hW1 : IntegrableOn W (X ⁻¹' {i}) P := (hW.integrable one_le_two).integrableOn
  have hm1 : IntegrableOn (fun _ : Ω ↦ m) (X ⁻¹' {i}) P := integrableOn_const
  rw [integral_const_mul, integral_sub hW1 hm1, setIntegral_const, smul_eq_mul]
  suffices hdiff : (∫ ω in X ⁻¹' {i}, W ω ∂P) - P.real (X ⁻¹' {i}) * m = 0 by
    rw [hdiff, mul_zero]
  by_cases hp : P.real (X ⁻¹' {i}) = 0
  · have hP0 : P (X ⁻¹' {i}) = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top P (X ⁻¹' {i}))).mp hp
    simp [hp, Measure.restrict_eq_zero.mpr hP0]
  · rw [measureReal_mul_condMean P W X hp, sub_self]

/-- **Orthogonal projection identity for finite discrete conditioning**: for any square-integrable
`W : Ω → ℝ`, measurable `X : Ω → α` into a finite discrete space, and estimator `g : α → ℝ`,
the mean squared error splits into the irreducible conditional variance plus the squared bias
from `condMean P W X`. -/
theorem integral_sq_sub_eq_add_condMean [MeasurableSpace Ω] [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : Measure Ω) [IsProbabilityMeasure P] {W : Ω → ℝ}
    (hW : MemLp W 2 P) {X : Ω → α} (hX : Measurable X) (g : α → ℝ) :
    ∫ ω, (W ω - g (X ω)) ^ 2 ∂P =
      (∫ ω, (W ω - condMean P W X (X ω)) ^ 2 ∂P) +
        ∫ ω, (condMean P W X (X ω) - g (X ω)) ^ 2 ∂P := by
  have _ := Fintype.ofFinite α
  have hm : ∀ i : α, MeasurableSet (X ⁻¹' {i}) := fun i ↦ hX (measurableSet_singleton i)
  have hdisj : Pairwise (Disjoint on fun i : α ↦ X ⁻¹' {i}) :=
    fun i j hij ↦ Set.disjoint_left.mpr fun ω hi hj ↦ hij (hi.symm.trans hj)
  have huniv : (⋃ i : α, X ⁻¹' {i}) = Set.univ := by
    ext ω
    simp
  have hint_g := integrable_sq_sub_discrete P hW hX g
  have hint_m := integrable_sq_sub_discrete P hW hX (condMean P W X)
  have hint_d := integrable_sq_discrete_sub P hX (condMean P W X) g
  rw [← setIntegral_univ, ← huniv,
    integral_iUnion_fintype hm hdisj (fun i ↦ hint_g.integrableOn),
    ← setIntegral_univ, ← huniv,
    integral_iUnion_fintype hm hdisj (fun i ↦ hint_m.integrableOn),
    ← setIntegral_univ, ← huniv,
    integral_iUnion_fintype hm hdisj (fun i ↦ hint_d.integrableOn),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set m := condMean P W X i
  have h1 : ∫ ω in X ⁻¹' {i}, (W ω - g (X ω)) ^ 2 ∂P =
      ∫ ω in X ⁻¹' {i}, (W ω - g i) ^ 2 ∂P := by
    refine setIntegral_congr_fun (hm i) fun ω hω ↦ ?_
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
    simp [hω]
  have h2 : ∫ ω in X ⁻¹' {i}, (W ω - condMean P W X (X ω)) ^ 2 ∂P =
      ∫ ω in X ⁻¹' {i}, (W ω - m) ^ 2 ∂P := by
    refine setIntegral_congr_fun (hm i) fun ω hω ↦ ?_
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
    simp [hω, m]
  have h3 : ∫ ω in X ⁻¹' {i}, (condMean P W X (X ω) - g (X ω)) ^ 2 ∂P =
      ∫ ω in X ⁻¹' {i}, (m - g i) ^ 2 ∂P := by
    refine setIntegral_congr_fun (hm i) fun ω hω ↦ ?_
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
    simp [hω, m]
  rw [h1, h2, h3]
  have halg : (fun ω ↦ (W ω - g i) ^ 2) =
      fun ω ↦ ((W ω - m) ^ 2 + (m - g i) ^ 2) + 2 * (m - g i) * (W ω - m) := by
    ext ω
    ring
  have hi_m : IntegrableOn (fun ω ↦ (W ω - m) ^ 2) (X ⁻¹' {i}) P :=
    (integrable_sub_const_sq P hW m).integrableOn
  have hi_d : IntegrableOn (fun _ : Ω ↦ (m - g i) ^ 2) (X ⁻¹' {i}) P := integrableOn_const
  have hi_c : IntegrableOn (fun ω ↦ 2 * (m - g i) * (W ω - m)) (X ⁻¹' {i}) P :=
    ((hW.integrable one_le_two).sub (integrable_const m)).const_mul (2 * (m - g i))
      |>.integrableOn
  have hadd1 := integral_add (hi_m.add hi_d) hi_c
  simp only [Pi.add_apply] at hadd1
  have hadd2 := integral_add hi_m hi_d
  rw [halg, hadd1, hadd2, setIntegral_fiber_cross_zero P hW X g i, add_zero]

/-- The fiberwise conditional expectation `condMean P W X` achieves `mmse P W X`. -/
theorem mmse_eq_integral_sub_condMean [MeasurableSpace Ω] [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : Measure Ω) [IsProbabilityMeasure P] {W : Ω → ℝ}
    (hW : MemLp W 2 P) {X : Ω → α} (hX : Measurable X) :
    mmse P W X = ∫ ω, (W ω - condMean P W X (X ω)) ^ 2 ∂P := by
  refine mmse_eq_of_forall_le P W X (condMean P W X) fun g ↦ ?_
  rw [integral_sq_sub_eq_add_condMean P hW hX g]
  linarith [integral_nonneg (μ := P) fun ω ↦ sq_nonneg (condMean P W X (X ω) - g (X ω))]

/-- The second moment of the conditional expectation `condMean P W X (X ω)` expands as the
probability-weighted sum of squared fiberwise conditional means. -/
theorem integral_condMean_sq_eq_sum [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : Measure Ω) [IsProbabilityMeasure P] (W : Ω → ℝ)
    {X : Ω → α} (hX : Measurable X) :
    ∫ ω, condMean P W X (X ω) ^ 2 ∂P =
      ∑ i : α, P.real (X ⁻¹' {i}) * condMean P W X i ^ 2 := by
  have hm : ∀ i : α, MeasurableSet (X ⁻¹' {i}) := fun i ↦ hX (measurableSet_singleton i)
  have hdisj : Pairwise (Disjoint on fun i : α ↦ X ⁻¹' {i}) :=
    fun i j hij ↦ Set.disjoint_left.mpr fun ω hi hj ↦ hij (hi.symm.trans hj)
  have huniv : (⋃ i : α, X ⁻¹' {i}) = Set.univ := by
    ext ω
    simp
  have hint : Integrable (fun ω ↦ condMean P W X (X ω) ^ 2) P := by
    simpa using integrable_sq_discrete_sub P hX (condMean P W X) (fun _ ↦ 0)
  rw [← setIntegral_univ, ← huniv,
    integral_iUnion_fintype hm hdisj (fun i ↦ hint.integrableOn)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcongr : ∫ ω in X ⁻¹' {i}, condMean P W X (X ω) ^ 2 ∂P =
      ∫ _ in X ⁻¹' {i}, condMean P W X i ^ 2 ∂P := by
    refine setIntegral_congr_fun (hm i) fun ω hω ↦ ?_
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
    simp [hω]
  rw [hcongr, setIntegral_const, smul_eq_mul]

/-- **MMSE decomposition**: $\mathrm{mmse}(W \mid X) = \mathbb{E}[W^2] -
\mathbb{E}[\mathbb{E}[W \mid X]^2]$ for any square-integrable `W` and finite discrete `X`. -/
theorem mmse_eq_secondMoment_sub [MeasurableSpace Ω] [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : Measure Ω) [IsProbabilityMeasure P] {W : Ω → ℝ}
    (hW : MemLp W 2 P) {X : Ω → α} (hX : Measurable X) :
    mmse P W X = (∫ ω, W ω ^ 2 ∂P) - ∫ ω, condMean P W X (X ω) ^ 2 ∂P := by
  have h0 := integral_sq_sub_eq_add_condMean P hW hX (fun _ : α ↦ (0 : ℝ))
  simp only [sub_zero] at h0
  rw [mmse_eq_integral_sub_condMean P hW hX]
  linarith

/-- Law-level MMSE decomposition $\mathrm{mmse}(W \mid f(W)) = \mathbb{E}[W^2] -
\sum_i P(f(W) = i) \mathbb{E}[W \mid f(W) = i]^2$. -/
theorem lawMmse_eq_secondMoment_sub (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {f : ℝ → α} (hf : Measurable f) :
    lawMmse μ f = (∫ w, w ^ 2 ∂μ) - ∑ i : α, μ.real (f ⁻¹' {i}) * lawCondMean μ f i ^ 2 := by
  rw [lawMmse_def, mmse_eq_secondMoment_sub μ hμ hf, integral_condMean_sq_eq_sum μ id hf]
  simp only [id_eq, lawCondMean_def]

end MmseDecomposition

/-! ### Quantizer-to-partition conversion on the unit interval -/

section ProblemConversion

/-- Unit-interval partition `S_i = {u ∈ (0, 1) : f(Q_μ(u)) = i}` induced by a quantizer
`f : ℝ → Fin k` and source law `μ` on `ℝ`. -/
@[expose] def inducedPartition {k : ℕ} (μ : Measure ℝ) (f : ℝ → Fin k) (i : Fin k) : Set ℝ :=
  Set.Ioo (0 : ℝ) 1 ∩ μ.quantile ⁻¹' (f ⁻¹' {i})

/-- Definitional unfolding of `inducedPartition`. -/
theorem inducedPartition_def {k : ℕ} (μ : Measure ℝ) (f : ℝ → Fin k) (i : Fin k) :
    inducedPartition μ f i = Set.Ioo (0 : ℝ) 1 ∩ μ.quantile ⁻¹' (f ⁻¹' {i}) :=
  rfl

/-- Pointwise evaluation of `inducedPartition`. -/
@[simp, grind =]
theorem inducedPartition_apply {k : ℕ} (μ : Measure ℝ) (f : ℝ → Fin k) (i : Fin k) :
    inducedPartition μ f i = Set.Ioo (0 : ℝ) 1 ∩ μ.quantile ⁻¹' (f ⁻¹' {i}) :=
  rfl

private lemma uniformUnitMeasure_real_inducedPartition {k : ℕ} (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {f : ℝ → Fin k} (hf : Measurable f) (i : Fin k) :
    uniformUnitMeasure.real (inducedPartition μ f i) = μ.real (f ⁻¹' {i}) := by
  have hm_pre : MeasurableSet (μ.quantile ⁻¹' (f ⁻¹' {i})) :=
    (hf.comp (Measure.measurable_quantile μ)) (measurableSet_singleton i)
  have hm_fi : MeasurableSet (f ⁻¹' {i}) := hf (measurableSet_singleton i)
  rw [uniformUnitMeasure_def, inducedPartition_def, Measure.real, Measure.real,
    Set.inter_comm (Set.Ioo (0 : ℝ) 1), ← Measure.restrict_apply hm_pre,
    ← Measure.map_apply (Measure.measurable_quantile μ) hm_fi,
    Measure.restrict_restrict measurableSet_Ioo, Set.inter_self,
    Measure.map_quantile_volume_Ioo μ]

/-- Any measurable quantizer `f : ℝ → Fin k` pushing `μ` forward to `p.toMeasure` induces an
admissible unit-interval partition `inducedPartition μ f`. -/
theorem isAdmissiblePartition_inducedPartition {k : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (p : PMF (Fin k)) {f : ℝ → Fin k} (hf : Measurable f) (hmap : μ.map f = p.toMeasure) :
    IsAdmissiblePartition p (inducedPartition μ f) := by
  refine ⟨fun i ↦ measurableSet_Ioo.inter
      ((hf.comp (Measure.measurable_quantile μ)) (measurableSet_singleton i)),
    fun _ ↦ Set.inter_subset_left, ?_, ?_, ?_⟩
  · intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro u hui huj
    exact hij (hui.2.symm.trans huj.2)
  · ext u
    simp only [Set.mem_iUnion, inducedPartition_def, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨_, hu, _⟩ ↦ hu, fun hu ↦ ⟨f (μ.quantile u), hu, rfl⟩⟩
  · intro i
    rw [uniformUnitMeasure_real_inducedPartition μ hf i, Measure.real,
      ← Measure.map_apply hf (measurableSet_singleton i), hmap,
      PMF.toMeasure_apply_singleton p i (measurableSet_singleton i)]

/-- For any measurable quantizer `f : ℝ → Fin k` with `μ.map f = p.toMeasure`, the partition
objective of `inducedPartition μ f` equals the conditional-mean second-moment objective of `f`. -/
theorem partitionObjective_inducedPartition_eq {k : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (p : PMF (Fin k)) {f : ℝ → Fin k} (hf : Measurable f) (hmap : μ.map f = p.toMeasure) :
    partitionObjective μ p (inducedPartition μ f) =
      ∑ i : Fin k, μ.real (f ⁻¹' {i}) * lawCondMean μ f i ^ 2 := by
  rw [partitionObjective_eq_sum_inv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hp_eq : μ.real (f ⁻¹' {i}) = (p i).toReal := by
    rw [Measure.real, ← Measure.map_apply hf (measurableSet_singleton i), hmap,
      PMF.toMeasure_apply_singleton p i (measurableSet_singleton i)]
  have hint_eq : ∫ u in inducedPartition μ f i, μ.quantile u = ∫ w in f ⁻¹' {i}, w ∂μ := by
    have hm_pre : MeasurableSet (μ.quantile ⁻¹' (f ⁻¹' {i})) :=
      (hf.comp (Measure.measurable_quantile μ)) (measurableSet_singleton i)
    have hm_fi : MeasurableSet (f ⁻¹' {i}) := hf (measurableSet_singleton i)
    rw [inducedPartition_def, Set.inter_comm, ← Measure.restrict_restrict hm_pre]
    have hmap_int := setIntegral_map (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))
      hm_fi aestronglyMeasurable_id (Measure.measurable_quantile μ).aemeasurable
    rw [Measure.map_quantile_volume_Ioo μ] at hmap_int
    simpa [id_eq] using hmap_int.symm
  rw [hp_eq, hint_eq, lawCondMean_def, condMean_def, hp_eq]
  by_cases hp : (p i).toReal = 0
  · simp [hp]
  · simp only [id_eq]
    field_simp [hp]

/-- Quantizer `f*(w) = i` if `F_μ(w) ∈ S_i` (defaulting to `0` outside `⋃_i S_i`) induced by a
unit-interval partition `S : Fin k → Set ℝ`. -/
@[expose] def quantizerOfPartition {k : ℕ} [NeZero k] (μ : Measure ℝ) (S : Fin k → Set ℝ)
    (w : ℝ) : Fin k :=
  @dite _ (∃ i : Fin k, ProbabilityTheory.cdf μ w ∈ S i) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ ⟨0, NeZero.pos k⟩)

/-- Definitional unfolding of `quantizerOfPartition`. -/
theorem quantizerOfPartition_def {k : ℕ} [NeZero k] (μ : Measure ℝ) (S : Fin k → Set ℝ)
    (w : ℝ) :
    quantizerOfPartition μ S w =
      @dite _ (∃ i : Fin k, ProbabilityTheory.cdf μ w ∈ S i) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ ⟨0, NeZero.pos k⟩) :=
  rfl

/-- Pointwise evaluation of `quantizerOfPartition`. -/
@[simp, grind =]
theorem quantizerOfPartition_apply {k : ℕ} [NeZero k] (μ : Measure ℝ) (S : Fin k → Set ℝ)
    (w : ℝ) :
    quantizerOfPartition μ S w =
      @dite _ (∃ i : Fin k, ProbabilityTheory.cdf μ w ∈ S i) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ ⟨0, NeZero.pos k⟩) :=
  rfl

private lemma quantizerOfPartition_eq_of_cdf_mem {k : ℕ} [NeZero k] (μ : Measure ℝ)
    {p : PMF (Fin k)} {S : Fin k → Set ℝ} (hS : IsAdmissiblePartition p S) {w : ℝ} {i : Fin k}
    (hw : ProbabilityTheory.cdf μ w ∈ S i) :
    quantizerOfPartition μ S w = i := by
  classical
  have hex : ∃ j : Fin k, ProbabilityTheory.cdf μ w ∈ S j := ⟨i, hw⟩
  rw [quantizerOfPartition_def]
  split_ifs
  by_contra hne
  exact Set.disjoint_left.mp (hS.pairwise_disjoint hne) (Classical.choose_spec hex) hw

private lemma quantizerOfPartition_eq_iff_of_cdf_mem_Ioo {k : ℕ} [NeZero k] (μ : Measure ℝ)
    {p : PMF (Fin k)} {S : Fin k → Set ℝ} (hS : IsAdmissiblePartition p S) {w : ℝ}
    (hw : ProbabilityTheory.cdf μ w ∈ Set.Ioo (0 : ℝ) 1) (i : Fin k) :
    quantizerOfPartition μ S w = i ↔ ProbabilityTheory.cdf μ w ∈ S i := by
  constructor
  · intro hq
    have hw_union : ProbabilityTheory.cdf μ w ∈ ⋃ j : Fin k, S j := by
      rwa [hS.iUnion_eq]
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hw_union
    have hj_eq : quantizerOfPartition μ S w = j := quantizerOfPartition_eq_of_cdf_mem μ hS hj
    rwa [← hq, hj_eq]
  · exact quantizerOfPartition_eq_of_cdf_mem μ hS

/-- For any admissible partition `S : Fin k → Set ℝ`, `quantizerOfPartition μ S` is measurable. -/
theorem measurable_quantizerOfPartition {k : ℕ} [NeZero k] (μ : Measure ℝ)
    {p : PMF (Fin k)} {S : Fin k → Set ℝ} (hS : IsAdmissiblePartition p S) :
    Measurable (quantizerOfPartition μ S) := by
  classical
  have hcdf : Measurable (ProbabilityTheory.cdf μ) := (ProbabilityTheory.cdf μ).mono.measurable
  have hsing : ∀ i : Fin k, MeasurableSet (quantizerOfPartition μ S ⁻¹' {i}) := by
    intro i
    by_cases hi0 : i = ⟨0, NeZero.pos k⟩
    · have hpre : quantizerOfPartition μ S ⁻¹' {i} =
          (ProbabilityTheory.cdf μ) ⁻¹' (S i) ∪
            (ProbabilityTheory.cdf μ) ⁻¹' (Set.Ioo (0 : ℝ) 1)ᶜ := by
        ext w
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_compl_iff]
        constructor
        · intro hq
          by_cases hw_ioo : ProbabilityTheory.cdf μ w ∈ Set.Ioo (0 : ℝ) 1
          · exact Or.inl ((quantizerOfPartition_eq_iff_of_cdf_mem_Ioo μ hS hw_ioo i).mp hq)
          · exact Or.inr hw_ioo
        · rintro (hwS | hw_not)
          · exact quantizerOfPartition_eq_of_cdf_mem μ hS hwS
          · have hno : ¬ ∃ j : Fin k, ProbabilityTheory.cdf μ w ∈ S j := by
              rintro ⟨j, hj⟩
              exact hw_not (hS.subset_Ioo j hj)
            rw [quantizerOfPartition_def]
            split_ifs
            exact hi0.symm
      rw [hpre]
      exact (hcdf (hS.measurableSet i)).union (hcdf measurableSet_Ioo.compl)
    · have hpre : quantizerOfPartition μ S ⁻¹' {i} =
          (ProbabilityTheory.cdf μ) ⁻¹' (S i) := by
        ext w
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        constructor
        · intro hq
          by_cases hw_ioo : ProbabilityTheory.cdf μ w ∈ Set.Ioo (0 : ℝ) 1
          · exact (quantizerOfPartition_eq_iff_of_cdf_mem_Ioo μ hS hw_ioo i).mp hq
          · have hno : ¬ ∃ j : Fin k, ProbabilityTheory.cdf μ w ∈ S j := by
              rintro ⟨j, hj⟩
              exact hw_ioo (hS.subset_Ioo j hj)
            rw [quantizerOfPartition_def] at hq
            split_ifs at hq
            exact absurd hq.symm hi0
        · exact quantizerOfPartition_eq_of_cdf_mem μ hS
      rw [hpre]
      exact hcdf (hS.measurableSet i)
  intro s _
  have hs_eq : s = ⋃ i ∈ s, {i} := (Set.biUnion_of_singleton s).symm
  rw [hs_eq, Set.preimage_iUnion₂]
  exact s.toFinite.measurableSet_biUnion fun i _ ↦ hsing i

/-- For an atomless probability measure `μ`, the unit-interval partition induced by
`quantizerOfPartition μ S` recovers `S` identically. -/
theorem inducedPartition_quantizerOfPartition_eq {k : ℕ} [NeZero k] (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] {p : PMF (Fin k)} {S : Fin k → Set ℝ}
    (hS : IsAdmissiblePartition p S) :
    inducedPartition μ (quantizerOfPartition μ S) = S := by
  ext i u
  simp only [inducedPartition_def, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hu, hq⟩
    have hcdf_eq : ProbabilityTheory.cdf μ (μ.quantile u) = u :=
      Measure.cdf_quantile_of_noAtoms μ hu.1 hu.2
    have hcdf_mem : ProbabilityTheory.cdf μ (μ.quantile u) ∈ Set.Ioo (0 : ℝ) 1 := by
      rwa [hcdf_eq]
    have hmemS := (quantizerOfPartition_eq_iff_of_cdf_mem_Ioo μ hS hcdf_mem i).mp hq
    rwa [hcdf_eq] at hmemS
  · intro huS
    have hu_ioo : u ∈ Set.Ioo (0 : ℝ) 1 := hS.subset_Ioo i huS
    have hcdf_eq : ProbabilityTheory.cdf μ (μ.quantile u) = u :=
      Measure.cdf_quantile_of_noAtoms μ hu_ioo.1 hu_ioo.2
    refine ⟨hu_ioo, quantizerOfPartition_eq_of_cdf_mem μ hS ?_⟩
    rwa [hcdf_eq]

/-- For an atomless probability measure `μ` and admissible partition `S`, the induced quantizer
`quantizerOfPartition μ S` has output distribution `p.toMeasure`. -/
theorem map_quantizerOfPartition_eq {k : ℕ} [NeZero k] (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] {p : PMF (Fin k)} {S : Fin k → Set ℝ}
    (hS : IsAdmissiblePartition p S) :
    μ.map (quantizerOfPartition μ S) = p.toMeasure := by
  have hf : Measurable (quantizerOfPartition μ S) := measurable_quantizerOfPartition μ hS
  refine Measure.ext_of_singleton fun i ↦ ?_
  rw [Measure.map_apply hf (measurableSet_singleton i),
    PMF.toMeasure_apply_singleton p i (measurableSet_singleton i)]
  have hreal : μ.real (quantizerOfPartition μ S ⁻¹' {i}) = (p i).toReal := by
    rw [← uniformUnitMeasure_real_inducedPartition μ hf i,
      inducedPartition_quantizerOfPartition_eq μ hS, hS.measureReal_eq i]
  rw [Measure.real, ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (p.apply_ne_top i)] at hreal
  exact hreal

/-- For an atomless probability measure `μ` and admissible partition `S`, the conditional-mean
second-moment objective of `quantizerOfPartition μ S` equals `partitionObjective μ p S`. -/
theorem lawCondMeanSq_quantizerOfPartition_eq {k : ℕ} [NeZero k] (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] {p : PMF (Fin k)}
    {S : Fin k → Set ℝ} (hS : IsAdmissiblePartition p S) :
    ∑ i : Fin k, μ.real (quantizerOfPartition μ S ⁻¹' {i}) *
      lawCondMean μ (quantizerOfPartition μ S) i ^ 2 = partitionObjective μ p S := by
  have hf : Measurable (quantizerOfPartition μ S) := measurable_quantizerOfPartition μ hS
  have hmap : μ.map (quantizerOfPartition μ S) = p.toMeasure :=
    map_quantizerOfPartition_eq μ hS
  rw [← partitionObjective_inducedPartition_eq μ p hf hmap,
    inducedPartition_quantizerOfPartition_eq μ hS]

/-- **Quantizer-to-partition supremum equivalence**: the supremum of
$\mathbb{E}[\mathbb{E}[W \mid f(W)]^2]$ over feasible quantizers `f : ℝ → Fin k` with `f(W) ~ p`
equals the supremum of `partitionObjective μ p S` over admissible unit-interval partitions `S`. -/
theorem sSup_lawCondMeanSq_eq_sSup_partitionObjective
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {k : ℕ} [NeZero k] (p : PMF (Fin k)) :
    sSup {v : ℝ | ∃ f : ℝ → Fin k, Measurable f ∧ μ.map f = p.toMeasure ∧
      v = ∑ i : Fin k, μ.real (f ⁻¹' {i}) * lawCondMean μ f i ^ 2} =
    sSup {v : ℝ | ∃ S : Fin k → Set ℝ, IsAdmissiblePartition p S ∧
      v = partitionObjective μ p S} := by
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨f, hf, hmap, rfl⟩
    exact ⟨inducedPartition μ f, isAdmissiblePartition_inducedPartition μ p hf hmap,
      (partitionObjective_inducedPartition_eq μ p hf hmap).symm⟩
  · rintro ⟨S, hS, rfl⟩
    exact ⟨quantizerOfPartition μ S, measurable_quantizerOfPartition μ hS,
      map_quantizerOfPartition_eq μ hS, (lawCondMeanSq_quantizerOfPartition_eq μ hS).symm⟩

/-- **Optimality transfer from partitions to quantizers**: if `S_star` maximizes
`partitionObjective μ p` among admissible unit-interval partitions, then
`quantizerOfPartition μ S_star` is feasible and minimizes `lawMmse μ` among all measurable
quantizers with output distribution `p.toMeasure`. -/
theorem quantizerOfPartition_isMin_lawMmse
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hμ : MemLp id 2 μ) {k : ℕ} [NeZero k] (p : PMF (Fin k))
    {S_star : Fin k → Set ℝ} (hS_star : IsAdmissiblePartition p S_star)
    (hmax : ∀ S : Fin k → Set ℝ, IsAdmissiblePartition p S →
      partitionObjective μ p S ≤ partitionObjective μ p S_star) :
    Measurable (quantizerOfPartition μ S_star) ∧
      μ.map (quantizerOfPartition μ S_star) = p.toMeasure ∧
      ∀ f : ℝ → Fin k, Measurable f → μ.map f = p.toMeasure →
        lawMmse μ (quantizerOfPartition μ S_star) ≤ lawMmse μ f := by
  have hf_star : Measurable (quantizerOfPartition μ S_star) :=
    measurable_quantizerOfPartition μ hS_star
  have hmap_star : μ.map (quantizerOfPartition μ S_star) = p.toMeasure :=
    map_quantizerOfPartition_eq μ hS_star
  refine ⟨hf_star, hmap_star, fun f hf hmap ↦ ?_⟩
  rw [lawMmse_eq_secondMoment_sub μ hμ hf_star, lawCondMeanSq_quantizerOfPartition_eq μ hS_star,
    lawMmse_eq_secondMoment_sub μ hμ hf,
    ← partitionObjective_inducedPartition_eq μ p hf hmap]
  linarith [hmax (inducedPartition μ f) (isAdmissiblePartition_inducedPartition μ p hf hmap)]

end ProblemConversion

end Papers.arxiv_2606_10458
