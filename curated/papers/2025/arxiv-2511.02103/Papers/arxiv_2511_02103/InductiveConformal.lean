module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boyu Pang, Kostas Margellos, "Efficient
   Quantification of Time-Series Prediction Error: Optimal Selection Conformal Prediction",
   arXiv:2511.02103, https://arxiv.org/abs/2511.02103. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Conformal.Split
public import Papers.arxiv_2511_02103.Defs

/-!
# Inductive Conformal Prediction, Split Calibration, and Minimal-Radius Motivation

This module formalizes under standard Lean axioms the inductive conformal prediction (ICP)
framework, strict separation between finite-sample exchangeability and mutual independence,
split-calibration score exchangeability preservation, finite-sample marginal validity guarantees,
and the single-stage and multi-step minimal-radius calibration counting characterizations from
Boyu Pang and Kostas Margellos, *"Efficient Quantification of Time-Series Prediction Error: Optimal
Selection Conformal Prediction"* (`arXiv:2511.02103`).

Building on the trajectory residual, order-statistic, exchangeability, and validity interfaces in
`Papers.arxiv_2511_02103.Defs` and `PaperLib.Statistics.Conformal.Split`, we prove:
- that exchangeability is strictly weaker than the i.i.d. assumption;
- the tie-safe augmented-tuple rank equivalence for $1$-indexed order statistics;
- preservation of exchangeability under two-way and three-way split-calibration score maps;
- exact $p / (N + 1)$ and $(1 - \varepsilon)$ distribution-free coverage lower bounds for
  inductive conformal prediction, canonical bridges to `ProbabilityTheory.conformalQuantile` and
  `ProbabilityTheory.splitConformalSet`, extended validity across all $\varepsilon \in (0, 1)$, and
  automatic nonnegativity of norm-ball step radii;
- the minimal-radius characterization of the $p$-th smallest residual norm $R^{[p]}$ and exact
  empirical calibration counts under tie-free scores.

## Main declarations

- `Papers.arxiv_2511_02103.exists_isExchangeableCollection_not_iIndepFun`: existence of a Borel
  identically distributed exchangeable pair of real random variables on a probability space that
  fails to be mutually independent.
- `Papers.arxiv_2511_02103.le_kthSmallest_iff_le_kthSmallest_snoc`: tie-safe equivalence between
  comparing a new scalar score against the $p$-th smallest calibration score and against the $p$-th
  smallest score of the augmented $(n + 1)$-tuple.
- `Papers.arxiv_2511_02103.IsExchangeableCollection.splitScore`,
  `Papers.arxiv_2511_02103.IsExchangeableCollection.splitCalTestScore`: two-way and three-way
  split-calibration exchangeability preservation under measurable parameter-dependent score maps.
- `Papers.arxiv_2511_02103.measureReal_le_kthSmallest_ge`,
  `Papers.arxiv_2511_02103.icp_score_validity_tight`,
  `Papers.arxiv_2511_02103.icp_score_validity`: finite-sample coverage bounds $p / (N + 1)$,
  $\lceil (1 - \varepsilon)(N + 1) \rceil / (N + 1)$, and $1 - \varepsilon$ for exchangeable scores.
- `Papers.arxiv_2511_02103.coe_kthSmallest_eq_conformalQuantile`,
  `Papers.arxiv_2511_02103.icpRegion`,
  `Papers.arxiv_2511_02103.icpRegion_eq_splitConformalSet`,
  `Papers.arxiv_2511_02103.icp_extended_validity`,
  `Papers.arxiv_2511_02103.icpRegion_normBall_radius_nonneg`: canonical bridges to
  `ProbabilityTheory.conformalQuantile` and `ProbabilityTheory.splitConformalSet`, extended
  inductive conformal prediction region, validity over all $\varepsilon \in (0, 1)$, and
  nonnegativity of step radii whenever `icpRegion` coincides with a `normBallProduct`.
- `Papers.arxiv_2511_02103.isLeast_radius_card_mem_closedBall_ge`,
  `Papers.arxiv_2511_02103.card_mem_closedBall_eq_of_injective_norm`,
  `Papers.arxiv_2511_02103.isLeast_radius_card_mem_closedBall_eq_of_injective_norm`,
  `Papers.arxiv_2511_02103.card_cal_mem_icpRegion_ge`,
  `Papers.arxiv_2511_02103.card_cal_mem_icpRegion_eq_of_injective`,
  `Papers.arxiv_2511_02103.exists_valid_icp_timeSeries`: minimal-radius norm-ball motivation,
  empirical calibration counts, and continuous multi-step non-vacuity witness.

## Source correspondence

- `ArXiv_version.tex` (`arXiv:2511.02103`):
  - Section II-A, Definition 1,
    Footnote 1 (exchangeability strictly weaker than i.i.d.):
    `exists_isExchangeableCollection_not_iIndepFun`.
  - Section II-B and Section III-B:
    `le_kthSmallest_iff_le_kthSmallest_snoc`, `IsExchangeableCollection.splitScore`,
    `IsExchangeableCollection.splitCalTestScore`, `measureReal_le_kthSmallest_ge`,
    `icp_score_validity_tight`, `icp_score_validity`, `coe_kthSmallest_eq_conformalQuantile`,
    `icpRegion`, `icpRegion_eq_splitConformalSet`, `icp_extended_validity`,
    `icpRegion_normBall_radius_nonneg`.
  - Section III-A:
    `isLeast_radius_card_mem_closedBall_ge`, `card_mem_closedBall_eq_of_injective_norm`,
    `isLeast_radius_card_mem_closedBall_eq_of_injective_norm`, `card_cal_mem_icpRegion_ge`,
    `card_cal_mem_icpRegion_eq_of_injective`, `exists_valid_icp_timeSeries`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_02103

open MeasureTheory

/-! ### Strictness of Exchangeability Relative to Mutual Independence -/

section ExchangeabilityVsIID

/-- Exchangeability is strictly weaker than being independent and identically distributed: there
exists a probability space carrying a Borel-measurable, identically distributed, exchangeable
$2$-element real random collection whose coordinates are not mutually independent. -/
theorem exists_isExchangeableCollection_not_iIndepFun :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → Fin 2 → ℝ),
      Measurable X ∧
      (∀ i j : Fin 2, ProbabilityTheory.IdentDistrib (fun ω ↦ X ω i) (fun ω ↦ X ω j) P P) ∧
      IsExchangeableCollection X P ∧
      ¬ ProbabilityTheory.iIndepFun (fun i ω ↦ X ω i) P := by
  let Ω := Fin 1 → ℝ
  let P : Measure Ω := ProbabilityTheory.unitCubeMeasure (Fin 1)
  let X : Ω → Fin 2 → ℝ := fun ω _ ↦ ω 0
  have hX_meas : Measurable X := Measurable.of_eval fun _ ↦ measurable_pi_apply 0
  have hX_ident :
      ∀ i j : Fin 2, ProbabilityTheory.IdentDistrib (fun ω ↦ X ω i) (fun ω ↦ X ω j) P P :=
    fun _ _ ↦ ProbabilityTheory.IdentDistrib.refl (measurable_pi_apply 0).aemeasurable
  have hX_exch : IsExchangeableCollection X P := by
    rw [isExchangeableCollection_iff]
    intro _
    rfl
  have hX_not_indep : ¬ ProbabilityTheory.iIndepFun (fun i ω ↦ X ω i) P := by
    intro hIndep
    have h01 : ProbabilityTheory.IndepFun (fun ω : Ω ↦ ω 0) (fun ω : Ω ↦ ω 0) P :=
      hIndep.indepFun (by decide : (0 : Fin 2) ≠ 1)
    let S : Set ℝ := Set.Icc 0 (1 / 2)
    have hS : MeasurableSet S := isClosed_Icc.measurableSet
    have hmul :=
      (ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mp h01) S S hS hS
    have hpre : ((fun ω : Ω ↦ ω 0) ⁻¹' S) = Set.univ.pi (fun _ : Fin 1 ↦ S) := by
      ext ω
      exact ⟨fun h i _ ↦ Subsingleton.elim i 0 ▸ h, fun h ↦ h 0 (Set.mem_univ 0)⟩
    have hval : P ((fun ω : Ω ↦ ω 0) ⁻¹' S) = ENNReal.ofReal (1 / 2) := by
      rw [hpre, ProbabilityTheory.unitCubeMeasure_univ_pi, Fin.prod_univ_one]
      have hinter : S ∩ Set.Icc (0 : ℝ) 1 = S :=
        Set.inter_eq_left.mpr (Set.Icc_subset_Icc_right (by norm_num))
      rw [hinter]
      simp [S, Real.volume_Icc]
    rw [Set.inter_self, hval] at hmul
    have hreal := congrArg ENNReal.toReal hmul
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hreal
    norm_num at hreal
  exact ⟨Ω, inferInstance, P, inferInstance, X, hX_meas, hX_ident, hX_exch, hX_not_indep⟩

end ExchangeabilityVsIID

/-! ### Augmented Rank Equivalence, Split Calibration, and Inductive Conformal Validity -/

section SplitAndValidity

/-- Tie-safe rank-comparison identity: for $1 \le p \le n$, a test score `xNew` is at most the
$p$-th smallest entry of `x` if and only if `xNew` is at most the $p$-th smallest entry of the
augmented tuple `Fin.snoc x xNew`. -/
theorem le_kthSmallest_iff_le_kthSmallest_snoc {n : ℕ} (p : ℕ) (hp₁ : 1 ≤ p) (hpn : p ≤ n)
    (x : Fin n → ℝ) (xNew : ℝ) :
    xNew ≤ kthSmallest p hp₁ hpn x ↔
      xNew ≤ kthSmallest p hp₁ (by omega) (Fin.snoc x xNew) := by
  rw [← not_lt, ← not_lt, kthSmallest_lt_iff, kthSmallest_lt_iff]
  have hcard :
      (Finset.univ.filter fun j : Fin (n + 1) ↦
        Fin.snoc (α := fun _ ↦ ℝ) x xNew j < xNew).card =
        (Finset.univ.filter fun i : Fin n ↦ x i < xNew).card := by
    refine (Finset.card_bij (fun (i : Fin n) _ ↦ i.castSucc) ?_ ?_ ?_).symm
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.snoc_castSucc] at hi ⊢
      exact hi
    · intro i₁ _ i₂ _ h
      exact Fin.castSucc_injective n h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      induction j using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last] at hj
        exact False.elim ((lt_irrefl xNew) hj)
      | cast i =>
        rw [Fin.snoc_castSucc] at hj
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hj⟩, rfl⟩
  rw [hcard]

private lemma aemeasurable_fin_append {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {n₁ m : ℕ} {Z : Ω → Fin n₁ → α} {W : Ω → Fin m → α} {P : Measure Ω}
    (hZ : AEMeasurable Z P) (hW : AEMeasurable W P) :
    AEMeasurable (fun ω ↦ Fin.append (Z ω) (W ω)) P := by
  refine AEMeasurable.of_eval fun k ↦ ?_
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · have hi : (fun ω ↦ Fin.append (Z ω) (W ω) (Fin.castAdd m i)) = (fun f ↦ f i) ∘ Z := by
      ext ω
      simp
    rw [hi]
    exact (measurable_pi_apply i).comp_aemeasurable hZ
  · have hj : (fun ω ↦ Fin.append (Z ω) (W ω) (Fin.natAdd n₁ j)) = (fun f ↦ f j) ∘ W := by
      ext ω
      simp
    rw [hj]
    exact (measurable_pi_apply j).comp_aemeasurable hW

private lemma aemeasurable_fin_snoc {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {N : ℕ} {S : Ω → Fin N → α} {Snew : Ω → α} {P : Measure Ω}
    (hS : AEMeasurable S P) (hSnew : AEMeasurable Snew P) :
    AEMeasurable (fun ω ↦ Fin.snoc (α := fun _ ↦ α) (S ω) (Snew ω)) P := by
  refine AEMeasurable.of_eval fun k ↦ ?_
  refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · have hlast :
        (fun ω ↦ Fin.snoc (α := fun _ ↦ α) (S ω) (Snew ω) (Fin.last N)) = Snew := by
      ext ω
      simp
    rwa [hlast]
  · have hcast :
        (fun ω ↦ Fin.snoc (α := fun _ ↦ α) (S ω) (Snew ω) i.castSucc) =
          (fun f ↦ f i) ∘ S := by
      ext ω
      simp
    rw [hcast]
    exact (measurable_pi_apply i).comp_aemeasurable hS

/-- Split-calibration exchangeability preservation: if the concatenated $(n_1 + m)$-collection
`fun ω ↦ Fin.append (Z ω) (W ω)` is exchangeable and `Z`, `W` are $P$-almost everywhere
measurable, then for any measurable score map `Φ : (Fin n₁ → α) × α → β` depending on the first
split `Z ω` and pointwise on `W ω j`, the induced scores `fun ω j ↦ Φ (Z ω, W ω j)` form an
exchangeable $m$-collection under `P`. -/
theorem IsExchangeableCollection.splitScore {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] {n₁ m : ℕ}
    {Z : Ω → Fin n₁ → α} {W : Ω → Fin m → α} {P : Measure Ω}
    (hZ : AEMeasurable Z P) (hW : AEMeasurable W P)
    (hExch : IsExchangeableCollection (fun ω ↦ Fin.append (Z ω) (W ω)) P)
    {Φ : (Fin n₁ → α) × α → β} (hΦ : Measurable Φ) :
    IsExchangeableCollection (fun ω (j : Fin m) ↦ Φ (Z ω, W ω j)) P := by
  rw [isExchangeableCollection_iff]
  intro σ
  let e : Fin n₁ ⊕ Fin m ≃ Fin (n₁ + m) :=
    { toFun := Sum.elim (Fin.castAdd m) (Fin.natAdd n₁)
      invFun := fun k ↦ @Fin.addCases n₁ m (fun _ ↦ Fin n₁ ⊕ Fin m) Sum.inl Sum.inr k
      left_inv := fun s ↦ by rcases s with i | j <;> simp
      right_inv := fun k ↦ by refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) k <;> simp }
  let τ : Equiv.Perm (Fin (n₁ + m)) :=
    e.symm.trans ((Equiv.sumCongr (Equiv.refl (Fin n₁)) σ).trans e)
  have hτ_left (i : Fin n₁) : τ (Fin.castAdd m i) = Fin.castAdd m i := by
    simp [τ, e]
  have hτ_right (j : Fin m) : τ (Fin.natAdd n₁ j) = Fin.natAdd n₁ (σ j) := by
    simp [τ, e]
  let U : Ω → Fin (n₁ + m) → α := fun ω ↦ Fin.append (Z ω) (W ω)
  have hU_meas : AEMeasurable U P := aemeasurable_fin_append hZ hW
  let Ψ : (Fin (n₁ + m) → α) → (Fin m → β) :=
    fun u j ↦ Φ (fun i ↦ u (Fin.castAdd m i), u (Fin.natAdd n₁ j))
  have hΨ : Measurable Ψ :=
    Measurable.of_eval fun j ↦
      hΦ.comp ((Measurable.of_eval fun i ↦ measurable_pi_apply (Fin.castAdd m i)).prodMk
        (measurable_pi_apply (Fin.natAdd n₁ j)))
  have h_lhs : (fun ω (j : Fin m) ↦ Φ (Z ω, W ω (σ j))) = Ψ ∘ fun ω k ↦ U ω (τ k) := by
    ext ω j
    simp [Ψ, U, hτ_left, hτ_right]
  have h_rhs : (fun ω (j : Fin m) ↦ Φ (Z ω, W ω j)) = Ψ ∘ U := by
    ext ω j
    simp [Ψ, U]
  rw [h_lhs, h_rhs,
    ← AEMeasurable.map_map_of_aemeasurable hΨ.aemeasurable
      (ProbabilityTheory.aemeasurable_comp_perm hU_meas τ),
    isExchangeableCollection_iff.mp hExch τ,
    AEMeasurable.map_map_of_aemeasurable hΨ.aemeasurable hU_meas]

/-- Three-way parameter-learning, recalibration, and test exchangeability preservation: if
`Z₁ : Ω → Fin n₁ → α`, `Z₂ : Ω → Fin n₂ → α`, and `Y : Ω → α` are $P$-almost everywhere
measurable and `fun ω ↦ Fin.append (Z₁ ω) (Fin.snoc (Z₂ ω) (Y ω))` is exchangeable under `P`, then
for any measurable map `Φ : (Fin n₁ → α) × α → β`, the recalibration and test score tuple
`fun ω ↦ Fin.snoc (fun j ↦ Φ (Z₁ ω, Z₂ ω j)) (Φ (Z₁ ω, Y ω))` is exchangeable under `P`. -/
theorem IsExchangeableCollection.splitCalTestScore {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] {n₁ n₂ : ℕ}
    {Z₁ : Ω → Fin n₁ → α} {Z₂ : Ω → Fin n₂ → α} {Y : Ω → α} {P : Measure Ω}
    (hZ₁ : AEMeasurable Z₁ P) (hZ₂ : AEMeasurable Z₂ P) (hY : AEMeasurable Y P)
    (hExch : IsExchangeableCollection
      (fun ω ↦ Fin.append (Z₁ ω) (Fin.snoc (Z₂ ω) (Y ω))) P)
    {Φ : (Fin n₁ → α) × α → β} (hΦ : Measurable Φ) :
    IsExchangeableCollection
      (fun ω ↦ Fin.snoc (fun j ↦ Φ (Z₁ ω, Z₂ ω j)) (Φ (Z₁ ω, Y ω))) P := by
  have hSplit :=
    IsExchangeableCollection.splitScore hZ₁ (aemeasurable_fin_snoc hZ₂ hY) hExch hΦ
  have h_eq :
      (fun ω ↦ Fin.snoc (α := fun _ ↦ β) (fun j ↦ Φ (Z₁ ω, Z₂ ω j)) (Φ (Z₁ ω, Y ω))) =
        fun ω (k : Fin (n₂ + 1)) ↦ Φ (Z₁ ω, Fin.snoc (α := fun _ ↦ α) (Z₂ ω) (Y ω) k) := by
    ext ω k
    refine Fin.lastCases ?_ (fun j ↦ ?_) k <;> simp
  rwa [h_eq]

/-- Exact rank coverage lower bound for exchangeable scalar scores: if `Fin.snoc (S ω) (Snew ω)` is
exchangeable on a probability space $(\Omega, P)$ and $1 \le p \le N$, then
$\mathbb{P}(S_{\mathrm{new}} \le R^{[p]}) \ge p / (N + 1)$. -/
theorem measureReal_le_kthSmallest_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} {S : Ω → Fin N → ℝ} {Snew : Ω → ℝ}
    (hS : AEMeasurable S P) (hSnew : AEMeasurable Snew P)
    (hExch : IsExchangeableCollection (fun ω ↦ Fin.snoc (S ω) (Snew ω)) P)
    (p : ℕ) (hp₁ : 1 ≤ p) (hpN : p ≤ N) :
    (p : ℝ) / ((N : ℝ) + 1) ≤
      P.real {ω | Snew ω ≤ kthSmallest p hp₁ hpN (S ω)} := by
  classical
  let U : Ω → Fin (N + 1) → ℝ := fun ω ↦ Fin.snoc (S ω) (Snew ω)
  have hU_meas : AEMeasurable U P := aemeasurable_fin_snoc hS hSnew
  have hU_exch : ProbabilityTheory.IsExchangeable U P :=
    isExchangeableCollection_def U P ▸ hExch
  let U' : Ω → Fin (N + 1) → ℝ := hU_meas.mk U
  let E : Set (Fin (N + 1) → ℝ) :=
    {u | u (Fin.last N) ≤ kthSmallest p hp₁ (by omega) u}
  have hE : MeasurableSet E :=
    measurableSet_le (measurable_pi_apply (Fin.last N)) (measurable_kthSmallest p hp₁ (by omega))
  have h_event : {ω | Snew ω ≤ kthSmallest p hp₁ hpN (S ω)} = {ω | U ω ∈ E} := by
    ext ω
    simpa only [Set.mem_ofPred_eq, E, U, Fin.snoc_last] using
      le_kthSmallest_iff_le_kthSmallest_snoc p hp₁ hpN (S ω) (Snew ω)
  rw [h_event]
  let σ : Fin (N + 1) → Equiv.Perm (Fin (N + 1)) := fun k ↦ Equiv.swap k (Fin.last N)
  let A : Fin (N + 1) → Set Ω := fun k ↦ {ω | (fun j ↦ U' ω (σ k j)) ∈ E}
  have hA_meas (k : Fin (N + 1)) : MeasurableSet (A k) :=
    hE.preimage (ProbabilityTheory.measurable_comp_perm hU_meas.measurable_mk (σ k))
  have hA_prob (k : Fin (N + 1)) : P.real (A k) = P.real {ω | U ω ∈ E} := by
    have h_ae : A k =ᵐ[P] {ω | (fun j ↦ U ω (σ k j)) ∈ E} := by
      filter_upwards [hU_meas.ae_eq_mk] with ω hω
      simp [A, U', hω]
    exact (measureReal_congr h_ae).trans
      (ProbabilityTheory.IsExchangeable.measureReal_preimage_comp_perm hU_exch hU_meas (σ k) hE)
  let indA : Fin (N + 1) → Ω → ℝ := fun k ↦ (A k).indicator (fun _ ↦ (1 : ℝ))
  have h_ind_int (k : Fin (N + 1)) : Integrable (indA k) P :=
    (integrable_const (1 : ℝ)).indicator (hA_meas k)
  have h_sum_int :
      ((N : ℝ) + 1) * P.real {ω | U ω ∈ E} =
        ∫ ω, (∑ k : Fin (N + 1), indA k ω) ∂P := by
    rw [integral_finsetSum Finset.univ fun k _ ↦ h_ind_int k]
    have h_each (k : Fin (N + 1)) : (∫ ω, indA k ω ∂P) = P.real {ω | U ω ∈ E} :=
      (integral_indicator_one (hA_meas k)).trans (hA_prob k)
    simp_rw [h_each, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
  have h_ptwise (ω : Ω) :
      (p : ℝ) ≤ ∑ k : Fin (N + 1), indA k ω := by
    let q : ℝ := kthSmallest p hp₁ (by omega) (U' ω)
    have hmem (k : Fin (N + 1)) : ω ∈ A k ↔ U' ω k ≤ q := by
      change U' ω (σ k (Fin.last N)) ≤ kthSmallest p hp₁ (by omega) (U' ω ∘ σ k) ↔ U' ω k ≤ q
      rw [kthSmallest_comp_perm, Equiv.swap_apply_right]
    have hsum_eq :
        (∑ k : Fin (N + 1), indA k ω) =
          ((Finset.univ.filter fun k : Fin (N + 1) ↦ U' ω k ≤ q).card : ℝ) := by
      have h_ite :
          (∑ k : Fin (N + 1), indA k ω) =
            ∑ k : Fin (N + 1), (if U' ω k ≤ q then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [indA]
        rw [Set.indicator_apply]
        by_cases hk : U' ω k ≤ q
        · simp [(hmem k).mpr hk, hk]
        · simp [mt (hmem k).mp hk, hk]
      rw [h_ite, Finset.sum_boole]
    rw [hsum_eq]
    exact_mod_cast card_le_kthSmallest_ge p hp₁ (by omega) (U' ω)
  have h_int_le :
      (p : ℝ) ≤ ((N : ℝ) + 1) * P.real {ω | U ω ∈ E} := by
    rw [h_sum_int]
    have h_const : (p : ℝ) = ∫ _ : Ω, (p : ℝ) ∂P := by simp
    rw [h_const]
    exact integral_mono (integrable_const (p : ℝ))
      (integrable_finsetSum Finset.univ fun k _ ↦ h_ind_int k) h_ptwise
  exact (div_le_iff₀ (by positivity)).mpr (mul_comm ((N : ℝ) + 1) _ ▸ h_int_le)

/-- Tight conformal rank coverage bound: under exchangeability of `Fin.snoc (S ω) (Snew ω)`, the
coverage probability is at least $\lceil (1 - \varepsilon)(N + 1) \rceil / (N + 1)$. -/
theorem icp_score_validity_tight {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} {S : Ω → Fin N → ℝ} {Snew : Ω → ℝ}
    (hS : AEMeasurable S P) (hSnew : AEMeasurable Snew P)
    (hExch : IsExchangeableCollection (fun ω ↦ Fin.snoc (S ω) (Snew ω)) P)
    {ε : ℝ} (hε : ε < 1) (hpN : conformalRank ε N ≤ N) :
    (conformalRank ε N : ℝ) / ((N : ℝ) + 1) ≤
      P.real {ω | Snew ω ≤
        kthSmallest (conformalRank ε N) (one_le_conformalRank hε) hpN (S ω)} :=
  measureReal_le_kthSmallest_ge hS hSnew hExch
    (conformalRank ε N) (one_le_conformalRank hε) hpN

/-- General split/inductive conformal score validity: on a probability space $(\Omega, P)$, if
calibration scores `S` and test score `Snew` are $P$-almost everywhere measurable with
`Fin.snoc (S ω) (Snew ω)` exchangeable, $\varepsilon < 1$, and
$\mathrm{conformalRank}(\varepsilon, N) \le N$, then
$\mathbb{P}(S_{\mathrm{new}} \le R^{[\mathrm{conformalRank}(\varepsilon, N)]}) \ge
1 - \varepsilon$. -/
theorem icp_score_validity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} {S : Ω → Fin N → ℝ} {Snew : Ω → ℝ}
    (hS : AEMeasurable S P) (hSnew : AEMeasurable Snew P)
    (hExch : IsExchangeableCollection (fun ω ↦ Fin.snoc (S ω) (Snew ω)) P)
    {ε : ℝ} (hε : ε < 1) (hpN : conformalRank ε N ≤ N) :
    1 - ε ≤
      P.real {ω | Snew ω ≤
        kthSmallest (conformalRank ε N) (one_le_conformalRank hε) hpN (S ω)} := by
  refine le_trans ?_ (icp_score_validity_tight hS hSnew hExch hε hpN)
  exact (le_div_iff₀ (by positivity)).mpr (le_cast_conformalRank ε N)

/-- Extended inductive conformal prediction region for arbitrary error level `ε`, score function `A`
on residual trajectories, calibration residual dataset `tildeYcal`, and nominal trajectory `hatY`:
the sublevel set $\{y \mid A(y - \hat{Y}) \le R^{[p]}\}$ when $1 \le p \le N$ (with
$p = \mathrm{conformalRank}(\varepsilon, N)$), and `Set.univ` when $p > N$ (or $p = 0$). -/
noncomputable def icpRegion {T N : ℕ} {E : Type*} [Sub E]
    (ε : ℝ) (A : (Fin T → E) → ℝ) (tildeYcal : Fin N → Fin T → E)
    (hatY : Fin T → E) : Set (Fin T → E) :=
  if h : 1 ≤ conformalRank ε N ∧ conformalRank ε N ≤ N then
    {y | A (residualSeq y hatY) ≤
      kthSmallest (conformalRank ε N) h.1 h.2 (fun i ↦ A (tildeYcal i))}
  else
    Set.univ

/-- Definitional expansion of `icpRegion`. -/
lemma icpRegion_def {T N : ℕ} {E : Type*} [Sub E]
    (ε : ℝ) (A : (Fin T → E) → ℝ) (tildeYcal : Fin N → Fin T → E)
    (hatY : Fin T → E) :
    icpRegion ε A tildeYcal hatY =
      if h : 1 ≤ conformalRank ε N ∧ conformalRank ε N ≤ N then
        {y | A (residualSeq y hatY) ≤
          kthSmallest (conformalRank ε N) h.1 h.2 (fun i ↦ A (tildeYcal i))}
      else
        Set.univ := by
  rfl

/-- Reduction of `icpRegion` to the score quantile sublevel set when $\varepsilon < 1$ and
$\mathrm{conformalRank}(\varepsilon, N) \le N$. -/
@[simp]
lemma icpRegion_of_le {T N : ℕ} {E : Type*} [Sub E]
    {ε : ℝ} (hε : ε < 1) (hpN : conformalRank ε N ≤ N)
    (A : (Fin T → E) → ℝ) (tildeYcal : Fin N → Fin T → E) (hatY : Fin T → E) :
    icpRegion ε A tildeYcal hatY =
      {y | A (residualSeq y hatY) ≤
        kthSmallest (conformalRank ε N) (one_le_conformalRank hε) hpN
          (fun i ↦ A (tildeYcal i))} := by
  rw [icpRegion_def]
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨one_le_conformalRank hε, hpN⟩)

/-- Reduction of `icpRegion` to `Set.univ` in the extreme small-$\varepsilon$ regime
$N < \mathrm{conformalRank}(\varepsilon, N)$. -/
@[simp]
lemma icpRegion_of_lt {T N : ℕ} {E : Type*} [Sub E]
    {ε : ℝ} (hpN : N < conformalRank ε N)
    (A : (Fin T → E) → ℝ) (tildeYcal : Fin N → Fin T → E) (hatY : Fin T → E) :
    icpRegion ε A tildeYcal hatY = Set.univ := by
  rw [icpRegion_def]
  split_ifs with h
  · omega
  · rfl

/-- Extended inductive conformal validity across the entire interval $\varepsilon \in (0, 1)$,
without assuming $\mathrm{conformalRank}(\varepsilon, N) \le N$. -/
theorem icp_extended_validity
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [Sub E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {T N : ℕ} {Dcal : Ω → Fin N → Fin T → E}
    {Ynew hatYnew : Ω → Fin T → E}
    (hDcal : AEMeasurable Dcal P)
    (hRes : AEMeasurable (fun ω ↦ residualSeq (Ynew ω) (hatYnew ω)) P)
    (hExch : IsExchangeableCollection
      (fun ω ↦ Fin.snoc (Dcal ω) (residualSeq (Ynew ω) (hatYnew ω))) P)
    {A : (Fin T → E) → ℝ} (hA : Measurable A)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    IsValidPredictor P ε (fun ω hatY ↦ icpRegion ε A (Dcal ω) hatY) Ynew hatYnew := by
  rw [isValidPredictor_iff]
  by_cases hpN : conformalRank ε N ≤ N
  · simp only [icpRegion_of_le hε.2 hpN, Set.mem_ofPred_eq]
    have hS_meas : AEMeasurable (fun ω (i : Fin N) ↦ A (Dcal ω i)) P :=
      AEMeasurable.of_eval fun i ↦
        hA.comp_aemeasurable ((measurable_pi_apply i).comp_aemeasurable hDcal)
    have hSnew_meas : AEMeasurable (fun ω ↦ A (residualSeq (Ynew ω) (hatYnew ω))) P :=
      hA.comp_aemeasurable hRes
    have h_map_exch :=
      hExch.map (aemeasurable_fin_snoc hDcal hRes) hA
    have h_snoc_eq :
        (fun ω ↦ Fin.snoc (α := fun _ ↦ ℝ)
          (fun i ↦ A (Dcal ω i)) (A (residualSeq (Ynew ω) (hatYnew ω)))) =
          fun ω j ↦ A (Fin.snoc (α := fun _ ↦ Fin T → E)
            (Dcal ω) (residualSeq (Ynew ω) (hatYnew ω)) j) := by
      ext ω j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
    rw [← h_snoc_eq] at h_map_exch
    exact icp_score_validity hS_meas hSnew_meas h_map_exch hε.2 hpN
  · have hlt : N < conformalRank ε N := Nat.lt_of_not_ge hpN
    simp only [icpRegion_of_lt hlt, Set.mem_univ, Set.ofPred_true, probReal_univ]
    linarith [hε.1]

/-- Automatic step-radius nonnegativity for norm-ball inductive conformal regions: in the quantile
regime $\varepsilon < 1$ and $\mathrm{conformalRank}(\varepsilon, N) \le N$, whenever
`icpRegion ε A tildeYcal hatY` coincides with `normBallProduct hatY r`, every step radius `r t` is
nonnegative because `icpRegion` contains at least one shifted calibration residual trajectory. -/
theorem icpRegion_normBall_radius_nonneg {T N : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {ε : ℝ} (hε : ε < 1) (hpN : conformalRank ε N ≤ N)
    {A : (Fin T → E) → ℝ} {tildeYcal : Fin N → Fin T → E}
    {hatY : Fin T → E} {r : Fin T → ℝ}
    (h_eq : icpRegion ε A tildeYcal hatY = normBallProduct hatY r) :
    ∀ t, 0 ≤ r t := by
  obtain ⟨i₀, hi₀⟩ :=
    exists_eq_kthSmallest (conformalRank ε N) (one_le_conformalRank hε) hpN
      (fun i ↦ A (tildeYcal i))
  let y : Fin T → E := fun t ↦ tildeYcal i₀ t + hatY t
  have hres : residualSeq y hatY = tildeYcal i₀ := by
    ext t
    simp [y]
  have hy_icp : y ∈ icpRegion ε A tildeYcal hatY := by
    rw [icpRegion_of_le hε hpN, Set.mem_ofPred_eq, hres, hi₀]
  rw [h_eq, mem_normBallProduct_iff_norm] at hy_icp
  intro t
  exact (norm_nonneg _).trans (hy_icp t)

/-- Canonical bridge identifying the guarded $1$-indexed conformal order statistic `kthSmallest`
(coerced to `EReal`) with `ProbabilityTheory.conformalQuantile` in the non-degenerate quantile
regime $\varepsilon < 1$ and $\mathrm{conformalRank}(\varepsilon, N) \le N$. -/
theorem coe_kthSmallest_eq_conformalQuantile {N : ℕ} {ε : ℝ}
    (hε : ε < 1) (hpN : conformalRank ε N ≤ N) (s : Fin N → ℝ) :
    ((kthSmallest (conformalRank ε N) (one_le_conformalRank hε) hpN s : ℝ) : EReal) =
      ProbabilityTheory.conformalQuantile ε s := by
  have hn1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hmul : (1 - ε) * ((N : ℝ) + 1) ≤ (N : ℝ) := conformalRank_le_self_iff.mp hpN
  have hlo : 1 / ((N : ℝ) + 1) ≤ ε := (div_le_iff₀ hn1).mpr (by linarith)
  simp only [kthSmallest_def, conformalRank_def]
  exact (ProbabilityTheory.conformalQuantile_eq_coe_of_mem_Ico s hlo hε).symm

/-- Canonical bridge identifying the extended inductive conformal prediction region `icpRegion`
with `ProbabilityTheory.splitConformalSet` across all $\varepsilon < 1$ (covering both the finite
quantile regime $\mathrm{conformalRank}(\varepsilon, N) \le N$ and the extreme small-$\varepsilon$
regime $\varepsilon < 1 / (N + 1)$ where both regions equal `Set.univ`). -/
theorem icpRegion_eq_splitConformalSet {T N : ℕ} {E : Type*} [SubNegZeroMonoid E]
    {ε : ℝ} (hε : ε < 1) (A : (Fin T → E) → ℝ)
    (tildeYcal : Fin N → Fin T → E) (hatY : Fin T → E) :
    icpRegion ε A tildeYcal hatY =
      ProbabilityTheory.splitConformalSet
        (fun hatY' y' ↦ A (residualSeq y' hatY'))
        (fun i ↦ ((0 : Fin T → E), tildeYcal i)) hatY ε := by
  have hcal :
      (fun i : Fin N ↦ A (residualSeq (tildeYcal i) (0 : Fin T → E))) =
        fun i : Fin N ↦ A (tildeYcal i) := by
    ext i
    have hres : residualSeq (tildeYcal i) (0 : Fin T → E) = tildeYcal i := by
      ext t
      simp [sub_zero]
    rw [hres]
  by_cases hpN : conformalRank ε N ≤ N
  · rw [icpRegion_of_le hε hpN, ProbabilityTheory.splitConformalSet_def]
    dsimp only
    rw [hcal, ← coe_kthSmallest_eq_conformalQuantile hε hpN (fun i ↦ A (tildeYcal i))]
    ext y
    simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff]
  · have hlt : N < conformalRank ε N := Nat.lt_of_not_ge hpN
    have hn1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hmul : (N : ℝ) < (1 - ε) * ((N : ℝ) + 1) := Nat.lt_ceil.mp (conformalRank_def ε N ▸ hlt)
    have hε_lt : ε < 1 / ((N : ℝ) + 1) := (lt_div_iff₀ hn1).mpr (by linarith)
    rw [icpRegion_of_lt hlt, ProbabilityTheory.splitConformalSet_of_lt_inv_succ _ _ _ hε_lt]

end SplitAndValidity

/-! ### Minimal-Radius Norm-Ball Motivation and Calibration Coverage Counts -/

section MotivationAndCounts

/-- Single-stage norm-ball minimal-radius characterization: for residuals `tildeY : Fin N → E` in a
seminormed additive commutative group and $1 \le p \le N$, the $p$-th smallest residual norm
$R^{[p]}$ is the least nonnegative radius $r$ whose closed ball $\overline{B}(0, r)$ contains at
least $p$ residuals. -/
theorem isLeast_radius_card_mem_closedBall_ge {N : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (tildeY : Fin N → E) (p : ℕ) (hp₁ : 1 ≤ p) (hpN : p ≤ N) :
    IsLeast
      {r : ℝ | 0 ≤ r ∧ p ≤ (@Finset.filter (Fin N)
        (fun i ↦ tildeY i ∈ Metric.closedBall (0 : E) r)
        (Classical.decPred _) Finset.univ).card}
      (kthSmallest p hp₁ hpN (fun i ↦ ‖tildeY i‖)) := by
  classical
  have hfilter (r : ℝ) :
      (Finset.univ.filter fun i : Fin N ↦ tildeY i ∈ Metric.closedBall (0 : E) r) =
        Finset.univ.filter fun i : Fin N ↦ ‖tildeY i‖ ≤ r := by
    ext i
    simp
  refine ⟨⟨kthSmallest_nonneg p hp₁ hpN fun i ↦ norm_nonneg (tildeY i), ?_⟩, ?_⟩
  · rw [hfilter]
    exact card_le_kthSmallest_ge p hp₁ hpN (fun i ↦ ‖tildeY i‖)
  · rintro r ⟨-, hr⟩
    rw [hfilter] at hr
    exact (kthSmallest_le_iff p hp₁ hpN (fun i ↦ ‖tildeY i‖) r).mpr hr

/-- When the residual norms `i ↦ ‖tildeY i‖` have no ties (`Function.Injective`), the closed ball of
radius $R^{[p]}$ around the origin contains *exactly* $p$ calibration residuals. -/
theorem card_mem_closedBall_eq_of_injective_norm {N : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (tildeY : Fin N → E) (p : ℕ) (hp₁ : 1 ≤ p) (hpN : p ≤ N)
    (hinj : Function.Injective fun i : Fin N ↦ ‖tildeY i‖) :
    (@Finset.filter (Fin N)
      (fun i ↦ tildeY i ∈ Metric.closedBall (0 : E)
        (kthSmallest p hp₁ hpN (fun i ↦ ‖tildeY i‖)))
      (Classical.decPred _) Finset.univ).card = p := by
  classical
  have hfilter :
      (Finset.univ.filter fun i : Fin N ↦
        tildeY i ∈ Metric.closedBall (0 : E)
          (kthSmallest p hp₁ hpN (fun i ↦ ‖tildeY i‖))) =
        Finset.univ.filter fun i : Fin N ↦
          ‖tildeY i‖ ≤ kthSmallest p hp₁ hpN (fun i ↦ ‖tildeY i‖) := by
    ext i
    simp
  rw [hfilter]
  exact card_le_kthSmallest_eq_of_injective p hp₁ hpN hinj

/-- Tie-free minimal-radius characterization: when the residual norms `i ↦ ‖tildeY i‖` are pairwise
distinct, the $p$-th smallest residual norm $R^{[p]}$ is the least nonnegative radius $r$ whose
origin-centered closed ball $\overline{B}(0, r)$ contains *exactly* $p$ calibration residuals. -/
theorem isLeast_radius_card_mem_closedBall_eq_of_injective_norm
    {N : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (tildeY : Fin N → E) (p : ℕ) (hp₁ : 1 ≤ p) (hpN : p ≤ N)
    (hinj : Function.Injective fun i : Fin N ↦ ‖tildeY i‖) :
    IsLeast
      {r : ℝ | 0 ≤ r ∧ (@Finset.filter (Fin N)
        (fun i ↦ tildeY i ∈ Metric.closedBall (0 : E) r)
        (Classical.decPred _) Finset.univ).card = p}
      (kthSmallest p hp₁ hpN (fun i ↦ ‖tildeY i‖)) := by
  refine ⟨⟨kthSmallest_nonneg p hp₁ hpN fun i ↦ norm_nonneg (tildeY i),
    card_mem_closedBall_eq_of_injective_norm tildeY p hp₁ hpN hinj⟩, ?_⟩
  rintro r ⟨hr₀, hr_eq⟩
  exact (isLeast_radius_card_mem_closedBall_ge tildeY p hp₁ hpN).2 ⟨hr₀, hr_eq.ge⟩

/-- Empirical calibration coverage of `icpRegion`: when $\varepsilon < 1$ and
$p = \mathrm{conformalRank}(\varepsilon, N) \le N$, at least $p$ calibration trajectories lie in
their respective conformal prediction regions. -/
theorem card_cal_mem_icpRegion_ge {T N : ℕ} {E : Type*} [Sub E]
    {ε : ℝ} (hε : ε < 1) (hpN : conformalRank ε N ≤ N)
    (A : (Fin T → E) → ℝ) (Ycal hatYcal : Fin N → Fin T → E) :
    conformalRank ε N ≤
      (@Finset.filter (Fin N)
        (fun i ↦ Ycal i ∈ icpRegion ε A (fun j ↦ residualSeq (Ycal j) (hatYcal j)) (hatYcal i))
        (Classical.decPred _) Finset.univ).card := by
  classical
  have hfilter :
      (Finset.univ.filter fun i : Fin N ↦
        Ycal i ∈ icpRegion ε A (fun j ↦ residualSeq (Ycal j) (hatYcal j)) (hatYcal i)) =
        Finset.univ.filter fun i : Fin N ↦
          A (residualSeq (Ycal i) (hatYcal i)) ≤
            kthSmallest (conformalRank ε N) (one_le_conformalRank hε) hpN
              (fun j ↦ A (residualSeq (Ycal j) (hatYcal j))) := by
    ext i
    simp [icpRegion_of_le hε hpN]
  rw [hfilter]
  exact card_le_kthSmallest_ge (conformalRank ε N) (one_le_conformalRank hε) hpN
    (fun j ↦ A (residualSeq (Ycal j) (hatYcal j)))

/-- Exact empirical calibration count without score ties: when the calibration non-conformity
scores are pairwise distinct, `icpRegion` contains *exactly*
$\mathrm{conformalRank}(\varepsilon, N)$ calibration trajectories. -/
theorem card_cal_mem_icpRegion_eq_of_injective {T N : ℕ} {E : Type*} [Sub E]
    {ε : ℝ} (hε : ε < 1) (hpN : conformalRank ε N ≤ N)
    (A : (Fin T → E) → ℝ) (Ycal hatYcal : Fin N → Fin T → E)
    (hinj : Function.Injective fun j : Fin N ↦ A (residualSeq (Ycal j) (hatYcal j))) :
    (@Finset.filter (Fin N)
      (fun i ↦ Ycal i ∈ icpRegion ε A (fun j ↦ residualSeq (Ycal j) (hatYcal j)) (hatYcal i))
      (Classical.decPred _) Finset.univ).card =
      conformalRank ε N := by
  classical
  have hfilter :
      (Finset.univ.filter fun i : Fin N ↦
        Ycal i ∈ icpRegion ε A (fun j ↦ residualSeq (Ycal j) (hatYcal j)) (hatYcal i)) =
        Finset.univ.filter fun i : Fin N ↦
          A (residualSeq (Ycal i) (hatYcal i)) ≤
            kthSmallest (conformalRank ε N) (one_le_conformalRank hε) hpN
              (fun j ↦ A (residualSeq (Ycal j) (hatYcal j))) := by
    ext i
    simp [icpRegion_of_le hε hpN]
  rw [hfilter]
  exact card_le_kthSmallest_eq_of_injective (conformalRank ε N) (one_le_conformalRank hε) hpN hinj

/-- Intended-domain non-vacuity witness: on a continuous $2$-dimensional, $2$-step trajectory space
($d = 2, T = 2$) with $N = 2$ calibration trajectories and error level $\varepsilon = 1/2$, there
exists a probability space carrying exchangeable calibration and test residual trajectories whose
predictor `icpRegion` lies in the non-degenerate quantile regime
$\mathrm{conformalRank}(\varepsilon, N) \le N$ and satisfies `IsValidPredictor`. -/
theorem exists_valid_icp_timeSeries :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Dcal : Ω → Fin 2 → Fin 2 → Fin 2 → ℝ)
      (Ynew hatYnew : Ω → Fin 2 → Fin 2 → ℝ),
      conformalRank (1 / 2 : ℝ) 2 ≤ 2 ∧
      IsExchangeableCollection
        (fun ω ↦ Fin.snoc (Dcal ω) (residualSeq (Ynew ω) (hatYnew ω))) P ∧
      IsValidPredictor P (1 / 2 : ℝ)
        (fun ω hatY ↦ icpRegion (1 / 2 : ℝ) (fun e ↦ ‖e 0‖ + ‖e 1‖) (Dcal ω) hatY)
        Ynew hatYnew := by
  let Ω := Fin 3 → ℝ
  let P : Measure Ω := ProbabilityTheory.unitCubeMeasure (Fin 3)
  let liftTraj : ℝ → Fin 2 → Fin 2 → ℝ := fun s _ _ ↦ s
  have hlift_meas : Measurable liftTraj :=
    Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦ measurable_id
  let Dcal : Ω → Fin 2 → Fin 2 → Fin 2 → ℝ := fun ω i ↦ liftTraj (ω i.castSucc)
  let Ynew : Ω → Fin 2 → Fin 2 → ℝ := fun ω ↦ liftTraj (ω (Fin.last 2))
  let hatYnew : Ω → Fin 2 → Fin 2 → ℝ := fun _ _ _ ↦ 0
  have hDcal : AEMeasurable Dcal P :=
    (Measurable.of_eval fun i ↦
      hlift_meas.comp (measurable_pi_apply i.castSucc)).aemeasurable
  have hRes_eq : (fun ω ↦ residualSeq (Ynew ω) (hatYnew ω)) = Ynew := by
    ext ω t k
    simp [Ynew, hatYnew, liftTraj]
  have hRes : AEMeasurable (fun ω ↦ residualSeq (Ynew ω) (hatYnew ω)) P := by
    rw [hRes_eq]
    exact (hlift_meas.comp (measurable_pi_apply (Fin.last 2))).aemeasurable
  have hIdExch : IsExchangeableCollection (id : Ω → Fin 3 → ℝ) P := by
    rw [isExchangeableCollection_def]
    exact ProbabilityTheory.isExchangeable_id_unitCubeMeasure (Fin 3)
  have hMapExch : IsExchangeableCollection (fun ω (j : Fin 3) ↦ liftTraj (ω j)) P :=
    hIdExch.map measurable_id.aemeasurable hlift_meas
  have hSnocEq :
      (fun ω ↦ Fin.snoc (α := fun _ ↦ Fin 2 → Fin 2 → ℝ)
        (Dcal ω) (residualSeq (Ynew ω) (hatYnew ω))) =
        fun ω (j : Fin 3) ↦ liftTraj (ω j) := by
    ext ω j t k
    rw [congr_fun hRes_eq ω]
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [Fin.snoc_last, Ynew]
    · simp only [Fin.snoc_castSucc, Dcal]
  have hExch : IsExchangeableCollection
      (fun ω ↦ Fin.snoc (Dcal ω) (residualSeq (Ynew ω) (hatYnew ω))) P := by
    rwa [hSnocEq]
  have hpN : conformalRank (1 / 2 : ℝ) 2 ≤ 2 := by
    rw [conformalRank_le_self_iff]
    norm_num
  have hA : Measurable (fun e : Fin 2 → Fin 2 → ℝ ↦ ‖e 0‖ + ‖e 1‖) :=
    ((measurable_pi_apply (0 : Fin 2)).norm).add ((measurable_pi_apply (1 : Fin 2)).norm)
  refine ⟨Ω, inferInstance, P, inferInstance, Dcal, Ynew, hatYnew, hpN, hExch, ?_⟩
  exact icp_extended_validity hDcal hRes hExch hA ⟨by norm_num, by norm_num⟩

end MotivationAndCounts

end Papers.arxiv_2511_02103
