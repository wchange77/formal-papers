module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Jin, Zhimei Ren, "Confidence on the
   Focal: Conformal Prediction with Selection-Conditional Coverage", arXiv:2403.03868 (v3),
   https://arxiv.org/abs/2403.03868. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_03868.ReferenceSet

/-!
# Covariate-Dependent Selection Rules and Closed-Form Reference Sets

Formalization of Section 4.1 (`implementation.tex:25-136`), Appendix B (`appendix.tex:175-267`),
and Appendices D.7–D.8 (`appendix.tex:2206-2331`) of Jin and Ren, *Confidence on the Focal:
Conformal Prediction with Selection-Conditional Coverage* (`arXiv:2403.03868v3`), under standard
Lean axioms: covariate-dependent selection rules and covariate JOMI,
budget-constrained selection (`budgetSelection`), the combined score pool `covScorePool`, and
closed-form JOMI reference sets for top-`K` (**Proposition 6**),
joint-quantile, and calibration-quantile (**Proposition 7**) selection rules.

## Main declarations
- `Papers.arxiv_2403_03868.IsCovariateDependent`, `Papers.arxiv_2403_03868.liftCovSelection`,
  `Papers.arxiv_2403_03868.refSet_congr_y_of_isCovariateDependent`
- `Papers.arxiv_2403_03868.covRefSet`, `Papers.arxiv_2403_03868.covJomiPredictionSet`,
  `Papers.arxiv_2403_03868.covJomiRandPredictionSet`
- `Papers.arxiv_2403_03868.budgetSelection`, `Papers.arxiv_2403_03868.covScorePool`,
  `Papers.arxiv_2403_03868.covScorePool_swap`
- `Papers.arxiv_2403_03868.topKThreshold`, `Papers.arxiv_2403_03868.topKSelection`,
  `Papers.arxiv_2403_03868.topKRefSet`, `Papers.arxiv_2403_03868.refSet_topKSelection_eq`,
  `Papers.arxiv_2403_03868.card_topKSelection_eq`
- `Papers.arxiv_2403_03868.jqThreshold`, `Papers.arxiv_2403_03868.jqSelection`,
  `Papers.arxiv_2403_03868.jqRefSet`, `Papers.arxiv_2403_03868.refSet_jqSelection_eq`
- `Papers.arxiv_2403_03868.cqThreshold`, `Papers.arxiv_2403_03868.cqSelection`,
  `Papers.arxiv_2403_03868.cqRefSet`, `Papers.arxiv_2403_03868.refSet_cqSelection_eq`

## Source correspondence
- `\label{sec:covariate}`, `\label{alg:PI_cond_cov}` (`implementation.tex:25-136`):
  `IsCovariateDependent`, `liftCovSelection`, `covRefSet`, `covJomiPredictionSet`,
  `covJomiRandPredictionSet`, `budgetSelection`.
- `appendix.tex:180`: `covScorePool`, `covScorePool_swap`.
- **Proposition 6** (`\label{eq:topK_ref_set}`, `appendix.tex:184-213`,
  `appendix.tex:2206-2280`): `topKThreshold`, `topKSelection`, `topKRefSet`,
  `refSet_topKSelection_eq`, `card_topKSelection_eq`.
- `appendix.tex:215-233`: `jqThreshold`, `jqSelection`, `jqRefSet`, `refSet_jqSelection_eq`.
- **Proposition 7** (`\label{eq:cq_selection}`, `appendix.tex:235-267`,
  `appendix.tex:2283-2331`): `cqThreshold`, `cqSelection`, `cqRefSet`, `refSet_cqSelection_eq`.
-/

public section

open Set
open scoped Finset

namespace Papers.arxiv_2403_03868

variable {𝒳 𝒴 : Type*} {n m : ℕ}

/-! ### Covariate-dependent selection rules, covariate JOMI, and budget constraints -/

/-- **Covariate-dependent selection rule** (`implementation.tex:27-30`): `S(D_calib, D_test)`
depends on `D_calib` solely through its covariates `{X_i}_{i=1}^n`. -/
def IsCovariateDependent (S : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m)) : Prop :=
  ∀ (dc₁ dc₂ : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳), (∀ i, (dc₁ i).1 = (dc₂ i).1) → S dc₁ dt = S dc₂ dt

theorem isCovariateDependent_def (S : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m)) :
    IsCovariateDependent S = (∀ (dc₁ dc₂ : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳),
      (∀ i, (dc₁ i).1 = (dc₂ i).1) → S dc₁ dt = S dc₂ dt) := by rfl

@[simp, grind =]
theorem isCovariateDependent_iff (S : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m)) :
    IsCovariateDependent S ↔ ∀ (dc₁ dc₂ : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳),
      (∀ i, (dc₁ i).1 = (dc₂ i).1) → S dc₁ dt = S dc₂ dt := by rfl

/-- Lift a covariate-only selection rule `Scov(X_calib, D_test)` to `D_calib : Fin n → 𝒳 × 𝒴`
(`implementation.tex:27-30`). -/
def liftCovSelection (Scov : (Fin n → 𝒳) → (Fin m → 𝒳) → Finset (Fin m)) :
    (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m) :=
  fun dc dt ↦ Scov (fun i ↦ (dc i).1) dt

theorem liftCovSelection_def (Scov : (Fin n → 𝒳) → (Fin m → 𝒳) → Finset (Fin m)) :
    (liftCovSelection Scov : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m)) =
      fun dc dt ↦ Scov (fun i ↦ (dc i).1) dt := by rfl

@[simp, grind =]
theorem liftCovSelection_apply (Scov : (Fin n → 𝒳) → (Fin m → 𝒳) → Finset (Fin m))
    (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳) :
    liftCovSelection Scov dc dt = Scov (fun i ↦ (dc i).1) dt := by rfl

/-- Every lifted covariate selection rule satisfies `IsCovariateDependent`. -/
theorem isCovariateDependent_liftCovSelection
    (Scov : (Fin n → 𝒳) → (Fin m → 𝒳) → Finset (Fin m)) :
    IsCovariateDependent (liftCovSelection (𝒴 := 𝒴) Scov) := by
  intro dc₁ dc₂ dt h; simp only [liftCovSelection_apply]; exact congrArg (Scov · dt) (funext h)

private lemma isCalibPermInvariant_liftCovSelection
    {Scov : (Fin n → 𝒳) → (Fin m → 𝒳) → Finset (Fin m)}
    (hPerm : ∀ (σ : Equiv.Perm (Fin n)) (xc : Fin n → 𝒳) (dt : Fin m → 𝒳),
      Scov (xc ∘ σ) dt = Scov xc dt) :
    IsCalibPermInvariant (liftCovSelection (𝒴 := 𝒴) Scov) :=
  fun σ dc dt ↦ hPerm σ (fun i ↦ (dc i).1) dt

/-- When `𝒴` is nonempty, `liftCovSelection Scov` is calibration-permutation invariant iff `Scov`
is invariant under permutations of its calibration-covariate vector. -/
theorem isCalibPermInvariant_liftCovSelection_iff [Nonempty 𝒴]
    (Scov : (Fin n → 𝒳) → (Fin m → 𝒳) → Finset (Fin m)) :
    IsCalibPermInvariant (liftCovSelection (𝒴 := 𝒴) Scov) ↔
      ∀ (σ : Equiv.Perm (Fin n)) (xc : Fin n → 𝒳) (dt : Fin m → 𝒳),
        Scov (xc ∘ σ) dt = Scov xc dt := by
  refine ⟨fun h σ xc dt ↦ ?_, isCalibPermInvariant_liftCovSelection⟩
  obtain ⟨y₀⟩ := ‹Nonempty 𝒴›
  simpa [liftCovSelection_apply, Function.comp_def] using h σ (fun i ↦ (xc i, y₀)) dt

/-- Under `IsCovariateDependent S`, `swapSelection` is independent of `y`
(`implementation.tex:31-35`). -/
theorem swapSelection_congr_y_of_isCovariateDependent
    {S : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m)} (hS : IsCovariateDependent S)
    (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳) (i : Fin n) (j : Fin m) (y₁ y₂ : 𝒴) :
    swapSelection S dc dt i j y₁ = swapSelection S dc dt i j y₂ := by
  rw [swapSelection_def, swapSelection_def]; refine hS _ _ _ fun k ↦ ?_
  by_cases hk : k = i
  · subst hk; simp [swapCalib_self]
  · simp [swapCalib_of_ne dc dt j y₁ hk, swapCalib_of_ne dc dt j y₂ hk]

/-- Under `IsCovariateDependent S`, `refSet` is `y`-invariant (`implementation.tex:31-35`). -/
theorem refSet_congr_y_of_isCovariateDependent
    {S : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m)} (hS : IsCovariateDependent S)
    (𝔖 : Set (Finset (Fin m))) (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳) (j : Fin m) (y₁ y₂ : 𝒴) :
    refSet S 𝔖 dc dt j y₁ = refSet S 𝔖 dc dt j y₂ := by
  ext i; simp [mem_refSet_iff, swapSelection_congr_y_of_isCovariateDependent hS dc dt i j y₁ y₂]

private lemma swapSelection_liftCovSelection (Scov : (Fin n → 𝒳) → (Fin m → 𝒳) → Finset (Fin m))
    (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳) (i : Fin n) (j : Fin m) (y : 𝒴) :
    swapSelection (liftCovSelection Scov) dc dt i j y =
      Scov (Function.update (fun k ↦ (dc k).1) i (dt j)) (Function.update dt j (dc i).1) := by
  rw [swapSelection_def, liftCovSelection_apply, swapTest_def]
  refine congrArg (Scov · _) (funext fun k ↦ ?_)
  by_cases hk : k = i
  · subst hk; simp [swapCalib_self]
  · simp [swapCalib_of_ne dc dt j y hk, hk]

/-- **Outcome-independent covariate JOMI reference set** (`\label{alg:PI_cond_cov}`,
`implementation.tex:57-61`). -/
noncomputable def covRefSet (Scov : (Fin n → 𝒳) → (Fin m → 𝒳) → Finset (Fin m))
    (𝔖 : Set (Finset (Fin m))) (xc : Fin n → 𝒳) (dt : Fin m → 𝒳) (j : Fin m) : Finset (Fin n) :=
  @Finset.filter (Fin n)
    (fun i ↦ j ∈ Scov (Function.update xc i (dt j)) (Function.update dt j (xc i)) ∧
      Scov (Function.update xc i (dt j)) (Function.update dt j (xc i)) ∈ 𝔖)
    (Classical.decPred _) Finset.univ

@[simp, grind =]
theorem mem_covRefSet_iff (Scov : (Fin n → 𝒳) → (Fin m → 𝒳) → Finset (Fin m))
    (𝔖 : Set (Finset (Fin m))) (xc : Fin n → 𝒳) (dt : Fin m → 𝒳) (j : Fin m) (i : Fin n) :
    i ∈ covRefSet Scov 𝔖 xc dt j ↔
      j ∈ Scov (Function.update xc i (dt j)) (Function.update dt j (xc i)) ∧
        Scov (Function.update xc i (dt j)) (Function.update dt j (xc i)) ∈ 𝔖 := by
  simp [covRefSet]

/-- **Deterministic covariate JOMI prediction set** (`\label{alg:PI_cond_cov}`,
`implementation.tex:64-69`). -/
def covJomiPredictionSet (V : 𝒳 → 𝒴 → ℝ) (Scov : (Fin n → 𝒳) → (Fin m → 𝒳) → Finset (Fin m))
    (𝔖 : Set (Finset (Fin m))) (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳) (α : ℝ) (j : Fin m) :
    Set 𝒴 :=
  {y : 𝒴 | (V (dt j) y : EReal) ≤
    augmentedQuantile (1 - α) (covRefSet Scov 𝔖 (fun i ↦ (dc i).1) dt j)
      (fun i : Fin n ↦ V (dc i).1 (dc i).2)}

@[simp, grind =]
theorem mem_covJomiPredictionSet_iff (V : 𝒳 → 𝒴 → ℝ)
    (Scov : (Fin n → 𝒳) → (Fin m → 𝒳) → Finset (Fin m)) (𝔖 : Set (Finset (Fin m)))
    (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳) (α : ℝ) (j : Fin m) (y : 𝒴) :
    y ∈ covJomiPredictionSet V Scov 𝔖 dc dt α j ↔
      (V (dt j) y : EReal) ≤
        augmentedQuantile (1 - α) (covRefSet Scov 𝔖 (fun i ↦ (dc i).1) dt j)
          (fun i : Fin n ↦ V (dc i).1 (dc i).2) := by rfl

/-- **Randomized covariate JOMI prediction set** (`\label{alg:PI_cond_cov}`,
`implementation.tex:70-76`). -/
def covJomiRandPredictionSet (V : 𝒳 → 𝒴 → ℝ) (Scov : (Fin n → 𝒳) → (Fin m → 𝒳) → Finset (Fin m))
    (𝔖 : Set (Finset (Fin m))) (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳)
    (α : ℝ) (j : Fin m) (u : ℝ) : Set 𝒴 :=
  {y : 𝒴 |
    let R := covRefSet Scov 𝔖 (fun i ↦ (dc i).1) dt j
    (((#(@Finset.filter (Fin n) (fun i ↦ V (dt j) y < V (dc i).1 (dc i).2)
        (Classical.decPred _) R) : ℝ) +
      u * (1 + (#(@Finset.filter (Fin n) (fun i ↦ V (dt j) y = V (dc i).1 (dc i).2)
        (Classical.decPred _) R) : ℝ))) / (1 + (#R : ℝ))) ≤ 1 - α}

/-- `refSet` for `liftCovSelection Scov` coincides with `covRefSet` (`\label{alg:PI_cond_cov}`,
`implementation.tex:28-30, 57-61`). -/
theorem refSet_liftCovSelection_eq (Scov : (Fin n → 𝒳) → (Fin m → 𝒳) → Finset (Fin m))
    (𝔖 : Set (Finset (Fin m))) (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳) (j : Fin m) (y : 𝒴) :
    refSet (liftCovSelection Scov) 𝔖 dc dt j y = covRefSet Scov 𝔖 (fun i ↦ (dc i).1) dt j := by
  ext i; simp only [mem_refSet_iff, mem_covRefSet_iff, swapSelection_liftCovSelection]

/-- `jomiPredictionSet` for `liftCovSelection Scov` coincides with `covJomiPredictionSet`
(`\label{alg:PI_cond_cov}`, `implementation.tex:64-69`). -/
theorem jomiPredictionSet_liftCovSelection_eq (V : 𝒳 → 𝒴 → ℝ)
    (Scov : (Fin n → 𝒳) → (Fin m → 𝒳) → Finset (Fin m))
    (𝔖 : Set (Finset (Fin m))) (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳) (α : ℝ) (j : Fin m) :
    jomiPredictionSet V (liftCovSelection Scov) 𝔖 dc dt α j =
      covJomiPredictionSet V Scov 𝔖 dc dt α j := by
  ext y; simp [mem_jomiPredictionSet_iff, refSet_liftCovSelection_eq]

/-- `jomiRandPredictionSet` for `liftCovSelection Scov` coincides with `covJomiRandPredictionSet`
(`\label{alg:PI_cond_cov}`, `implementation.tex:70-76`). -/
theorem jomiRandPredictionSet_liftCovSelection_eq (V : 𝒳 → 𝒴 → ℝ)
    (Scov : (Fin n → 𝒳) → (Fin m → 𝒳) → Finset (Fin m)) (𝔖 : Set (Finset (Fin m)))
    (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳) (α : ℝ) (j : Fin m) (u : ℝ) :
    jomiRandPredictionSet V (liftCovSelection Scov) 𝔖 dc dt α j u =
      covJomiRandPredictionSet V Scov 𝔖 dc dt α j u := by
  ext y; simp only [mem_jomiRandPredictionSet_iff, covJomiRandPredictionSet, Set.mem_ofPred_eq,
    jomiRandStat_def, refSet_liftCovSelection_eq]

/-- Any test-only selection rule `fun _ dt ↦ Stest dt` is both covariate-dependent and
calibration-permutation invariant (`implementation.tex:113-120`). -/
theorem isCovariateDependent_and_calibPermInvariant_of_testOnly
    (Stest : (Fin m → 𝒳) → Finset (Fin m)) :
    IsCovariateDependent (liftCovSelection (𝒴 := 𝒴) (fun _ : Fin n → 𝒳 ↦ Stest)) ∧
      IsCalibPermInvariant (liftCovSelection (𝒴 := 𝒴) (fun _ : Fin n → 𝒳 ↦ Stest)) :=
  ⟨isCovariateDependent_liftCovSelection _, isCalibPermInvariant_liftCovSelection fun _ _ _ ↦ rfl⟩

/-- Finite family of budget-feasible test subsets `{A ⊆ [m] : ∑ j ∈ A, cost j ≤ budget}`
(`implementation.tex:113-120`). -/
noncomputable def budgetFeasibleSets (cost : Fin m → ℝ) (budget : ℝ) : Finset (Finset (Fin m)) :=
  @Finset.filter (Finset (Fin m)) (fun A ↦ ∑ j ∈ A, cost j ≤ budget)
    (Classical.decPred _) Finset.univ

@[simp, grind =]
theorem mem_budgetFeasibleSets_iff (cost : Fin m → ℝ) (budget : ℝ) (A : Finset (Fin m)) :
    A ∈ budgetFeasibleSets cost budget ↔ ∑ j ∈ A, cost j ≤ budget := by simp [budgetFeasibleSets]

/-- When `0 ≤ budget`, `∅` has cost `0` so `budgetFeasibleSets cost budget` is nonempty. -/
theorem budgetFeasibleSets_nonempty (cost : Fin m → ℝ) {budget : ℝ} (hbudget : 0 ≤ budget) :
    (budgetFeasibleSets cost budget).Nonempty :=
  ⟨∅, by simpa [mem_budgetFeasibleSets_iff] using hbudget⟩

/-- **Budget-constrained selection rule** (`implementation.tex:113-120`): tie-broken argmax of
`∑ j ∈ A, score (dt j)` over `budgetFeasibleSets cost budget`. -/
noncomputable def budgetSelection (score : 𝒳 → ℝ) (cost : Fin m → ℝ) (budget : ℝ) :
    (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m) :=
  liftCovSelection fun _ dt ↦
    if h : (budgetFeasibleSets cost budget).Nonempty then
      ((budgetFeasibleSets cost budget).exists_max_image (fun A ↦ ∑ j ∈ A, score (dt j)) h).choose
    else ∅

/-- Whenever `0 ≤ budget`, `budgetSelection` selects a budget-feasible subset maximizing total
test score (`implementation.tex:113-120`). -/
theorem budgetSelection_spec (score : 𝒳 → ℝ) (cost : Fin m → ℝ) {budget : ℝ}
    (hbudget : 0 ≤ budget) (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳) :
    budgetSelection score cost budget dc dt ∈ budgetFeasibleSets cost budget ∧
      ∀ B ∈ budgetFeasibleSets cost budget,
        ∑ j ∈ B, score (dt j) ≤ ∑ j ∈ budgetSelection score cost budget dc dt, score (dt j) := by
  have hne := budgetFeasibleSets_nonempty cost hbudget
  simp only [budgetSelection, liftCovSelection_apply, hne, ↓reduceDIte]
  exact ((budgetFeasibleSets cost budget).exists_max_image
    (fun A ↦ ∑ j ∈ A, score (dt j)) hne).choose_spec

/-- `budgetSelection` is covariate-dependent (`implementation.tex:113-120`). -/
theorem isCovariateDependent_budgetSelection (score : 𝒳 → ℝ) (cost : Fin m → ℝ) (budget : ℝ) :
    IsCovariateDependent (budgetSelection (𝒴 := 𝒴) (n := n) score cost budget) :=
  (isCovariateDependent_and_calibPermInvariant_of_testOnly _).1

/-- `budgetSelection` is calibration-permutation invariant (`implementation.tex:113-120`). -/
theorem isCalibPermInvariant_budgetSelection (score : 𝒳 → ℝ) (cost : Fin m → ℝ) (budget : ℝ) :
    IsCalibPermInvariant (budgetSelection (𝒴 := 𝒴) (n := n) score cost budget) :=
  (isCovariateDependent_and_calibPermInvariant_of_testOnly _).2

/-! ### Combined covariate score pool `\mathcal{T}` and shared threshold helpers -/

/-- **Combined covariate score pool** `\mathcal{T} = \{S(X_i) : i ∈ [n + m]\}`
(`implementation.tex:126-128`). -/
noncomputable def covScorePool (score : 𝒳 → ℝ) (xc : Fin n → 𝒳) (dt : Fin m → 𝒳) : Finset ℝ :=
  @Finset.image (Fin n ⊕ Fin m) ℝ (Classical.decEq ℝ)
    (Sum.elim (fun i : Fin n ↦ score (xc i)) (fun ℓ : Fin m ↦ score (dt ℓ))) Finset.univ

@[simp, grind =]
theorem mem_covScorePool_iff (score : 𝒳 → ℝ) (xc : Fin n → 𝒳) (dt : Fin m → 𝒳) (t : ℝ) :
    t ∈ covScorePool score xc dt ↔
      (∃ i : Fin n, score (xc i) = t) ∨ (∃ ℓ : Fin m, score (dt ℓ) = t) := by
  rw [covScorePool, @Finset.mem_image _ _ (Classical.decEq ℝ)]
  constructor
  · rintro ⟨i | ℓ, -, rfl⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨ℓ, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨ℓ, rfl⟩)
    · exact ⟨Sum.inl i, Finset.mem_univ _, rfl⟩
    · exact ⟨Sum.inr ℓ, Finset.mem_univ _, rfl⟩

/-- Every calibration score `score (xc i)` belongs to `covScorePool score xc dt`. -/
theorem score_calib_mem_covScorePool (score : 𝒳 → ℝ) (xc : Fin n → 𝒳) (dt : Fin m → 𝒳)
    (i : Fin n) : score (xc i) ∈ covScorePool score xc dt :=
  (mem_covScorePool_iff score xc dt _).mpr (Or.inl ⟨i, rfl⟩)

/-- Every test score `score (dt ℓ)` belongs to `covScorePool score xc dt`. -/
theorem score_test_mem_covScorePool (score : 𝒳 → ℝ) (xc : Fin n → 𝒳) (dt : Fin m → 𝒳)
    (ℓ : Fin m) : score (dt ℓ) ∈ covScorePool score xc dt :=
  (mem_covScorePool_iff score xc dt _).mpr (Or.inr ⟨ℓ, rfl⟩)

/-- `covScorePool` is invariant under permutations of the calibration covariates `xc`. -/
theorem covScorePool_comp_perm (score : 𝒳 → ℝ) (σ : Equiv.Perm (Fin n)) (xc : Fin n → 𝒳)
    (dt : Fin m → 𝒳) : covScorePool score (xc ∘ σ) dt = covScorePool score xc dt := by
  ext t; simp only [mem_covScorePool_iff, Function.comp_apply]
  exact or_congr ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨σ.symm i, by simpa using hi⟩⟩ Iff.rfl

private lemma sumElim_score_swap (score : 𝒳 → ℝ) (xc : Fin n → 𝒳) (dt : Fin m → 𝒳)
    (i : Fin n) (j : Fin m) :
    Sum.elim (fun k : Fin n ↦ score (Function.update xc i (dt j) k))
        (fun ℓ : Fin m ↦ score (Function.update dt j (xc i) ℓ)) =
      Sum.elim (fun k : Fin n ↦ score (xc k)) (fun ℓ : Fin m ↦ score (dt ℓ)) ∘
        Equiv.swap (Sum.inl i) (Sum.inr j) := by
  classical
  funext x; rcases x with k | ℓ
  · by_cases hki : k = i
    · subst hki; simp
    · simp [Equiv.swap_apply_of_ne_of_ne (Sum.inl_injective.ne hki) Sum.inl_ne_inr, hki]
  · by_cases hℓj : ℓ = j
    · subst hℓj; simp
    · simp [Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne hℓj), hℓj]

/-- Swapping calibration covariate `xc i` with test covariate `dt j` preserves `covScorePool`. -/
theorem covScorePool_swap (score : 𝒳 → ℝ) (xc : Fin n → 𝒳) (dt : Fin m → 𝒳)
    (i : Fin n) (j : Fin m) :
    covScorePool score (Function.update xc i (dt j)) (Function.update dt j (xc i)) =
      covScorePool score xc dt := by
  classical
  ext t
  rw [covScorePool, covScorePool, sumElim_score_swap,
    @Finset.mem_image _ _ (Classical.decEq ℝ), @Finset.mem_image _ _ (Classical.decEq ℝ)]
  simp only [Finset.mem_univ, true_and, Function.comp_apply]
  let e := Equiv.swap (Sum.inl i : Fin n ⊕ Fin m) (Sum.inr j)
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨e a, ha⟩, fun ⟨b, hb⟩ ↦ ⟨e.symm b, by simpa [e] using hb⟩⟩

private noncomputable def aboveThreshold {ι : Type*} [Fintype ι] (score : 𝒳 → ℝ)
    (T : WithTop ℝ) (x : ι → 𝒳) : Finset ι :=
  @Finset.filter ι (fun k ↦ T < (score (x k) : WithTop ℝ)) (Classical.decPred _) Finset.univ

@[simp]
private lemma mem_aboveThreshold {ι : Type*} [Fintype ι] (score : 𝒳 → ℝ) (T : WithTop ℝ)
    (x : ι → 𝒳) (k : ι) :
    k ∈ aboveThreshold score T x ↔ T < (score (x k) : WithTop ℝ) := by simp [aboveThreshold]

private lemma finiteThresholdInf_mono_pred {calT : Finset ℝ} {P Q : ℝ → Prop}
    (hPQ : ∀ t ∈ calT, P t → Q t) :
    finiteThresholdInf calT Q ≤ finiteThresholdInf calT P := by
  rw [finiteThresholdInf_def, finiteThresholdInf_def]
  refine Finset.inf_mono fun t ht ↦ ?_
  rcases (@Finset.mem_filter ℝ P (Classical.decPred _) calT t).mp ht with ⟨htT, hPt⟩
  exact (@Finset.mem_filter ℝ Q (Classical.decPred _) calT t).mpr ⟨htT, hPQ t htT hPt⟩

private lemma card_filter_comp_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (P : β → Prop) :
    #(@Finset.filter α (fun a ↦ P (e a)) (Classical.decPred _) Finset.univ) =
      #(@Finset.filter β P (Classical.decPred _) Finset.univ) := by
  refine Finset.card_bij (fun a _ ↦ e a) (fun a ha ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
    fun b hb ↦ ?_
  · have hPa := (@Finset.mem_filter α _ (Classical.decPred _) Finset.univ a).mp ha |>.2
    exact (@Finset.mem_filter β P (Classical.decPred _) Finset.univ (e a)).mpr
      ⟨Finset.mem_univ _, hPa⟩
  · have hPb := (@Finset.mem_filter β P (Classical.decPred _) Finset.univ b).mp hb |>.2
    refine ⟨e.symm b, (@Finset.mem_filter α _ (Classical.decPred _) Finset.univ _).mpr
      ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply b⟩
    simpa [e.apply_symm_apply] using hPb

private lemma covRefSet_aboveThreshold_eq (score : 𝒳 → ℝ)
    (T : (Fin n → 𝒳) → (Fin m → 𝒳) → WithTop ℝ)
    (𝔖 : Set (Finset (Fin m))) (xc : Fin n → 𝒳) (dt : Fin m → 𝒳) {j : Fin m}
    (hj : j ∈ aboveThreshold score (T xc dt) dt) (h𝔖 : aboveThreshold score (T xc dt) dt ∈ 𝔖)
    (hSwapEq : ∀ i : Fin n,
      (T xc dt < (score (xc i) : WithTop ℝ) ∨
        T (Function.update xc i (dt j)) (Function.update dt j (xc i)) <
          (score (xc i) : WithTop ℝ)) →
      T (Function.update xc i (dt j)) (Function.update dt j (xc i)) = T xc dt) :
    covRefSet (fun xc dt ↦ aboveThreshold score (T xc dt) dt) 𝔖 xc dt j =
      aboveThreshold score (T xc dt) xc := by
  ext i; rw [mem_covRefSet_iff, mem_aboveThreshold score (T xc dt) xc]
  refine ⟨fun ⟨hj', _⟩ ↦ ?_, fun hi ↦ ?_⟩
  · have hlt' : T (Function.update xc i (dt j)) (Function.update dt j (xc i)) <
        (score (xc i) : WithTop ℝ) := by simpa using hj'
    rwa [hSwapEq i (Or.inr hlt')] at hlt'
  · have hj_lt : T xc dt < (score (dt j) : WithTop ℝ) := (mem_aboveThreshold score _ dt j).mp hj
    have hSeq : aboveThreshold score
        (T (Function.update xc i (dt j)) (Function.update dt j (xc i)))
        (Function.update dt j (xc i)) = aboveThreshold score (T xc dt) dt := by
      ext ℓ; rw [mem_aboveThreshold, mem_aboveThreshold, hSwapEq i (Or.inl hi)]
      by_cases hℓ : ℓ = j
      · subst hℓ; simpa [hj_lt] using hi
      · simp [hℓ]
    exact hSeq ▸ ⟨hj, h𝔖⟩

/-! ### Top-`K` selection and closed-form reference set -/

/-- **Top-`K` threshold** `T_{\mathrm{topk}}` (`appendix.tex:188-189`). -/
noncomputable def topKThreshold (score : 𝒳 → ℝ) (K : ℕ) (xc : Fin n → 𝒳) (dt : Fin m → 𝒳) :
    WithTop ℝ :=
  finiteThresholdInf (covScorePool score xc dt) fun t ↦ (m : ℝ) - (K : ℝ) ≤
    (#(@Finset.filter (Fin m) (fun ℓ ↦ score (dt ℓ) ≤ t) (Classical.decPred _) Finset.univ) : ℝ)

/-- **Leave-`j`-out top-`K` proxy threshold** `\widetilde{T}_{\mathrm{topk}}`
(`appendix.tex:2208-2215`). -/
noncomputable def topKProxyThreshold (score : 𝒳 → ℝ) (K : ℕ) (xc : Fin n → 𝒳)
    (dt : Fin m → 𝒳) (j : Fin m) : WithTop ℝ :=
  finiteThresholdInf (covScorePool score xc dt) fun t ↦ (m : ℝ) - (K : ℝ) ≤
    (#(@Finset.filter (Fin m) (fun ℓ ↦ score (dt ℓ) ≤ t)
      (Classical.decPred _) (Finset.univ.erase j)) : ℝ)

/-- **Top-`K` selection set** (`appendix.tex:188-189`). -/
noncomputable def topKSelection (score : 𝒳 → ℝ) (K : ℕ) (xc : Fin n → 𝒳) (dt : Fin m → 𝒳) :
    Finset (Fin m) := aboveThreshold score (topKThreshold score K xc dt) dt

@[simp, grind =]
theorem mem_topKSelection_iff (score : 𝒳 → ℝ) (K : ℕ) (xc : Fin n → 𝒳)
    (dt : Fin m → 𝒳) (j : Fin m) :
    j ∈ topKSelection score K xc dt ↔
      topKThreshold score K xc dt < (score (dt j) : WithTop ℝ) := by simp [topKSelection]

/-- **Universal top-`K` reference set** `\widehat{\mathcal{R}}_{\mathrm{topk}}`
(`\label{eq:topK_ref_set}`, `appendix.tex:193`). -/
noncomputable def topKRefSet (score : 𝒳 → ℝ) (K : ℕ) (xc : Fin n → 𝒳) (dt : Fin m → 𝒳) :
    Finset (Fin n) := aboveThreshold score (topKThreshold score K xc dt) xc

@[simp, grind =]
theorem mem_topKRefSet_iff (score : 𝒳 → ℝ) (K : ℕ) (xc : Fin n → 𝒳)
    (dt : Fin m → 𝒳) (i : Fin n) :
    i ∈ topKRefSet score K xc dt ↔
      topKThreshold score K xc dt < (score (xc i) : WithTop ℝ) := by simp [topKRefSet]

/-- `topKSelection` is invariant under permutations of the calibration dataset
(`implementation.tex:92-98`). -/
theorem isCalibPermInvariant_topKSelection (score : 𝒳 → ℝ) (K : ℕ) :
    IsCalibPermInvariant (liftCovSelection (𝒴 := 𝒴) (topKSelection (n := n) (m := m) score K)) :=
  isCalibPermInvariant_liftCovSelection fun _ _ _ ↦ by
    ext j; simp only [mem_topKSelection_iff, topKThreshold, covScorePool_comp_perm]

/-- Swapping `xc i` with `dt j` leaves `topKProxyThreshold` unchanged (`appendix.tex:2215-2222`). -/
theorem topKProxyThreshold_swap (score : 𝒳 → ℝ) (K : ℕ) (xc : Fin n → 𝒳)
    (dt : Fin m → 𝒳) (i : Fin n) (j : Fin m) :
    topKProxyThreshold score K (Function.update xc i (dt j))
      (Function.update dt j (xc i)) j = topKProxyThreshold score K xc dt j := by
  rw [topKProxyThreshold, topKProxyThreshold, covScorePool_swap]
  congr 1; funext t; congr 3; ext ℓ
  simp only [(@Finset.mem_filter (Fin m) _ (Classical.decPred _) (Finset.univ.erase j) ℓ),
    Finset.mem_erase]
  exact and_congr_right fun ⟨hℓj, _⟩ ↦ by simp [hℓj]

private lemma topKThreshold_le_proxy (score : 𝒳 → ℝ) (K : ℕ) (xc : Fin n → 𝒳)
    (dt : Fin m → 𝒳) (j : Fin m) :
    topKThreshold score K xc dt ≤ topKProxyThreshold score K xc dt j := by
  refine finiteThresholdInf_mono_pred fun _ _ hPt ↦ hPt.trans ?_
  exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset j _))

/-- Whenever `topKThreshold < score (dt j)`, `topKThreshold` equals `topKProxyThreshold`
(`\label{eq:topk_ttj}`, `appendix.tex:2225-2240`). -/
theorem topKThreshold_eq_proxy_of_lt (score : 𝒳 → ℝ) (K : ℕ) (xc : Fin n → 𝒳) (dt : Fin m → 𝒳)
    {j : Fin m} (hj : topKThreshold score K xc dt < (score (dt j) : WithTop ℝ)) :
    topKThreshold score K xc dt = topKProxyThreshold score K xc dt j := by
  refine le_antisymm (topKThreshold_le_proxy score K xc dt j) ?_
  rw [topKThreshold] at hj ⊢
  obtain ⟨t₀, ht₀_mem, hPt₀, ht₀_eq⟩ :=
    exists_mem_eq_finiteThresholdInf_of_lt_top (hj.trans (WithTop.coe_lt_top _))
  have ht₀_lt : t₀ < score (dt j) := WithTop.coe_lt_coe.mp (ht₀_eq.trans_lt hj)
  have hfilter :
      @Finset.filter (Fin m) (fun ℓ ↦ score (dt ℓ) ≤ t₀)
        (Classical.decPred _) (Finset.univ.erase j) =
      @Finset.filter (Fin m) (fun ℓ ↦ score (dt ℓ) ≤ t₀) (Classical.decPred _) Finset.univ := by
    ext ℓ; simp only [(@Finset.mem_filter (Fin m) _ (Classical.decPred _) _ ℓ),
      Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    exact ⟨And.right, fun hle ↦ ⟨fun h ↦ ht₀_lt.not_ge (h ▸ hle), hle⟩⟩
  rw [← ht₀_eq, topKProxyThreshold]
  exact finiteThresholdInf_le_coe_of_mem ht₀_mem (hfilter ▸ hPt₀)

/-- **Closed-form JOMI reference set for top-`K` selection** (`\label{prop:topK}`,
`appendix.tex:203-209`, `appendix.tex:2206-2280`). -/
theorem refSet_topKSelection_eq (score : 𝒳 → ℝ) (K : ℕ) (𝔖 : Set (Finset (Fin m)))
    (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳) {j : Fin m}
    (hj : j ∈ topKSelection score K (fun i ↦ (dc i).1) dt)
    (h𝔖 : topKSelection score K (fun i ↦ (dc i).1) dt ∈ 𝔖) (y : 𝒴) :
    refSet (liftCovSelection (topKSelection score K)) 𝔖 dc dt j y =
      topKRefSet score K (fun i ↦ (dc i).1) dt := by
  let xc : Fin n → 𝒳 := fun i ↦ (dc i).1
  rw [refSet_liftCovSelection_eq]
  have hproxy :=
    topKThreshold_eq_proxy_of_lt score K xc dt ((mem_topKSelection_iff _ _ _ _ _).mp hj)
  refine covRefSet_aboveThreshold_eq score (topKThreshold score K) 𝔖 xc dt hj h𝔖 fun i hlt ↦ ?_
  let xc' := Function.update xc i (dt j); let dt' := Function.update dt j (xc i)
  have hswap_lt : topKThreshold score K xc' dt' < (score (dt' j) : WithTop ℝ) := by
    rcases hlt with hi | hi'
    · refine (topKThreshold_le_proxy score K xc' dt' j).trans_lt ?_
      simpa [xc', dt', topKProxyThreshold_swap, ← hproxy] using hi
    · simpa [dt'] using hi'
  rw [topKThreshold_eq_proxy_of_lt score K xc' dt' hswap_lt, topKProxyThreshold_swap, ← hproxy]

private lemma topKThreshold_eq_orderStatistic (score : 𝒳 → ℝ) {K : ℕ} (hK : K < m)
    (xc : Fin n → 𝒳) (dt : Fin m → 𝒳) :
    topKThreshold score K xc dt =
      ((Fintype.orderStatistic ⟨m - K - 1, by rw [Fintype.card_fin]; omega⟩
        (fun ℓ : Fin m ↦ score (dt ℓ)) : ℝ) : WithTop ℝ) := by
  classical
  let idx : Fin (Fintype.card (Fin m)) := ⟨m - K - 1, by rw [Fintype.card_fin]; omega⟩
  let w : Fin m → ℝ := fun ℓ ↦ score (dt ℓ)
  have hpred : ∀ t : ℝ,
      ((m : ℝ) - (K : ℝ) ≤
        (#(@Finset.filter (Fin m) (fun ℓ ↦ score (dt ℓ) ≤ t)
          (Classical.decPred _) Finset.univ) : ℝ)) ↔ Fintype.orderStatistic idx w ≤ t := by
    intro t
    have hcard :
        #(@Finset.filter (Fin m) (fun ℓ ↦ score (dt ℓ) ≤ t) (Classical.decPred _) Finset.univ) =
          #(Finset.univ.filter fun ℓ : Fin m ↦ w ℓ ≤ t) := by congr!
    rw [← Nat.cast_sub hK.le, hcard, Nat.cast_le, Fintype.orderStatistic_le_iff]
    change m - K ≤ _ ↔ (m - K - 1) + 1 ≤ _; omega
  obtain ⟨ℓ₀, hℓ₀⟩ := Fintype.exists_eq_orderStatistic idx w
  have htStar_mem : Fintype.orderStatistic idx w ∈ covScorePool score xc dt := by
    rw [← hℓ₀]; exact score_test_mem_covScorePool score xc dt ℓ₀
  refine le_antisymm (finiteThresholdInf_le_coe_of_mem htStar_mem ((hpred _).mpr le_rfl)) ?_
  rw [topKThreshold, finiteThresholdInf_def]
  exact Finset.le_inf fun t ht ↦ WithTop.coe_le_coe.mpr
    ((hpred t).mp ((@Finset.mem_filter ℝ _ (Classical.decPred _) _ t).mp ht |>.2))

/-- Every selected unit in `topKSelection` has a strictly larger score than every unselected test
unit (`implementation.tex:92-98`, `appendix.tex:184-195`). -/
theorem score_lt_of_notMem_of_mem_topKSelection (score : 𝒳 → ℝ) (K : ℕ) (xc : Fin n → 𝒳)
    (dt : Fin m → 𝒳) {ℓ₁ ℓ₂ : Fin m}
    (h₂ : ℓ₂ ∉ topKSelection score K xc dt) (h₁ : ℓ₁ ∈ topKSelection score K xc dt) :
    score (dt ℓ₂) < score (dt ℓ₁) := by
  rw [mem_topKSelection_iff] at h₁ h₂
  exact WithTop.coe_lt_coe.mp ((not_lt.mp h₂).trans_lt h₁)

/-- When `K < m` and test scores are distinct, `topKSelection` selects exactly `K` test units
(`implementation.tex:92-98`, `appendix.tex:184-195`). -/
theorem card_topKSelection_eq (score : 𝒳 → ℝ) {K : ℕ} (hK : K < m) (xc : Fin n → 𝒳)
    {dt : Fin m → 𝒳} (hinj : Function.Injective (fun ℓ : Fin m ↦ score (dt ℓ))) :
    #(topKSelection score K xc dt) = K := by
  classical
  let idx : Fin (Fintype.card (Fin m)) := ⟨m - K - 1, by rw [Fintype.card_fin]; omega⟩
  have hidx : (idx : ℕ) = m - K - 1 := rfl
  let w : Fin m → ℝ := fun ℓ ↦ score (dt ℓ)
  have hT := topKThreshold_eq_orderStatistic score hK xc dt
  have hsel : topKSelection score K xc dt =
      (Finset.univ.filter fun ℓ : Fin m ↦ w ℓ ≤ Fintype.orderStatistic idx w)ᶜ := by
    ext ℓ; simp [mem_topKSelection_iff, hT, w, idx]
  obtain ⟨ℓ₀, hℓ₀⟩ := Fintype.exists_eq_orderStatistic idx w
  have hge := Fintype.card_filter_le_orderStatistic idx w; rw [hidx] at hge
  have hlt_le : #(Finset.univ.filter fun ℓ : Fin m ↦ w ℓ < Fintype.orderStatistic idx w) ≤
      m - K - 1 := hidx ▸ (Fintype.orderStatistic_eq_iff idx w _).mp rfl |>.2
  have hle_eq : (Finset.univ.filter fun ℓ : Fin m ↦ w ℓ ≤ Fintype.orderStatistic idx w) =
      insert ℓ₀ (Finset.univ.filter fun ℓ : Fin m ↦ w ℓ < Fintype.orderStatistic idx w) := by
    ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    rw [le_iff_eq_or_lt, ← hℓ₀, hinj.eq_iff]
  have hnot_mem : ℓ₀ ∉ Finset.univ.filter fun ℓ : Fin m ↦ w ℓ < Fintype.orderStatistic idx w := by
    simp [hℓ₀]
  rw [hsel, Finset.card_compl, Fintype.card_fin]
  rw [hle_eq, Finset.card_insert_of_notMem hnot_mem] at hge ⊢; omega

/-- When `K < m` and test scores are distinct, `topKSelection` is the unique `K`-element subset
of test units with the largest scores (`implementation.tex:92-98`, `appendix.tex:184-195`). -/
theorem eq_topKSelection_of_card_eq_of_lt (score : 𝒳 → ℝ) {K : ℕ} (hK : K < m)
    (xc : Fin n → 𝒳) {dt : Fin m → 𝒳}
    (hinj : Function.Injective (fun ℓ : Fin m ↦ score (dt ℓ))) {A : Finset (Fin m)}
    (hcard : #A = K) (hmax : ∀ ℓ₁ ∈ A, ∀ ℓ₂ ∉ A, score (dt ℓ₂) < score (dt ℓ₁)) :
    A = topKSelection score K xc dt := by
  have hcardS := card_topKSelection_eq score hK xc hinj; by_contra hne
  obtain ⟨ℓ₁, hℓ₁A, hℓ₁S⟩ := Finset.not_subset.mp fun hsub ↦
    hne (Finset.eq_of_subset_of_card_le hsub (hcardS.trans_le hcard.ge))
  obtain ⟨ℓ₂, hℓ₂S, hℓ₂A⟩ := Finset.not_subset.mp fun hsub ↦
    hne (Finset.eq_of_subset_of_card_le hsub (hcard.trans_le hcardS.ge)).symm
  exact lt_asymm (hmax ℓ₁ hℓ₁A ℓ₂ hℓ₂A)
    (score_lt_of_notMem_of_mem_topKSelection score K xc dt hℓ₁S hℓ₂S)

/-! ### Selection based on joint quantiles -/

/-- **Joint-quantile threshold** `T_{\mathrm{jq}}` (`appendix.tex:221-222`). -/
noncomputable def jqThreshold (score : 𝒳 → ℝ) (q : ℝ) (xc : Fin n → 𝒳) (dt : Fin m → 𝒳) :
    WithTop ℝ :=
  finiteThresholdInf (covScorePool score xc dt) fun t ↦ q * ((n : ℝ) + (m : ℝ)) ≤
    (#(@Finset.filter (Fin n ⊕ Fin m)
      (fun x ↦ Sum.elim (fun i : Fin n ↦ score (xc i)) (fun ℓ : Fin m ↦ score (dt ℓ)) x ≤ t)
      (Classical.decPred _) Finset.univ) : ℝ)

/-- **Joint-quantile selection set** `\widehat{\mathcal{S}}_{\mathrm{jq}}`
(`appendix.tex:220-221`). -/
noncomputable def jqSelection (score : 𝒳 → ℝ) (q : ℝ) (xc : Fin n → 𝒳) (dt : Fin m → 𝒳) :
    Finset (Fin m) := aboveThreshold score (jqThreshold score q xc dt) dt

@[simp, grind =]
theorem mem_jqSelection_iff (score : 𝒳 → ℝ) (q : ℝ) (xc : Fin n → 𝒳)
    (dt : Fin m → 𝒳) (j : Fin m) :
    j ∈ jqSelection score q xc dt ↔
      jqThreshold score q xc dt < (score (dt j) : WithTop ℝ) := by simp [jqSelection]

/-- **Universal joint-quantile reference set** `\widehat{\mathcal{R}}_{\mathrm{jq}}`
(`appendix.tex:227-228`). -/
noncomputable def jqRefSet (score : 𝒳 → ℝ) (q : ℝ) (xc : Fin n → 𝒳) (dt : Fin m → 𝒳) :
    Finset (Fin n) := aboveThreshold score (jqThreshold score q xc dt) xc

@[simp, grind =]
theorem mem_jqRefSet_iff (score : 𝒳 → ℝ) (q : ℝ) (xc : Fin n → 𝒳)
    (dt : Fin m → 𝒳) (i : Fin n) :
    i ∈ jqRefSet score q xc dt ↔
      jqThreshold score q xc dt < (score (xc i) : WithTop ℝ) := by simp [jqRefSet]

private lemma jqThreshold_comp_perm (score : 𝒳 → ℝ) (q : ℝ) (σ : Equiv.Perm (Fin n))
    (xc : Fin n → 𝒳) (dt : Fin m → 𝒳) :
    jqThreshold score q (xc ∘ σ) dt = jqThreshold score q xc dt := by
  rw [jqThreshold, jqThreshold, covScorePool_comp_perm]
  congr 1; funext t
  let e : Fin n ⊕ Fin m ≃ Fin n ⊕ Fin m := Equiv.sumCongr σ (Equiv.refl (Fin m))
  let g : Fin n ⊕ Fin m → ℝ := Sum.elim (fun i ↦ score (xc i)) (fun ℓ ↦ score (dt ℓ))
  have hfun : (fun x : Fin n ⊕ Fin m ↦
      Sum.elim (fun i ↦ score ((xc ∘ σ) i)) (fun ℓ : Fin m ↦ score (dt ℓ)) x ≤ t) =
      fun x : Fin n ⊕ Fin m ↦ g (e x) ≤ t := by funext x; cases x <;> rfl
  have hcard := card_filter_comp_equiv e (fun y ↦ g y ≤ t)
  simp only [hfun, g] at hcard ⊢; rw [hcard]

/-- `jqSelection` is invariant under permutations of the calibration dataset
(`implementation.tex:99-106`). -/
theorem isCalibPermInvariant_jqSelection (score : 𝒳 → ℝ) (q : ℝ) :
    IsCalibPermInvariant (liftCovSelection (𝒴 := 𝒴) (jqSelection (n := n) (m := m) score q)) :=
  isCalibPermInvariant_liftCovSelection fun _ _ _ ↦ by
    ext j; simp only [mem_jqSelection_iff, jqThreshold_comp_perm]

/-- Swapping `xc i` with `dt j` leaves `jqThreshold` invariant (`appendix.tex:224-226`). -/
theorem jqThreshold_swap (score : 𝒳 → ℝ) (q : ℝ) (xc : Fin n → 𝒳) (dt : Fin m → 𝒳)
    (i : Fin n) (j : Fin m) :
    jqThreshold score q (Function.update xc i (dt j)) (Function.update dt j (xc i)) =
      jqThreshold score q xc dt := by
  classical
  rw [jqThreshold, jqThreshold, covScorePool_swap]; congr 1; funext t
  let e : Fin n ⊕ Fin m ≃ Fin n ⊕ Fin m := Equiv.swap (Sum.inl i) (Sum.inr j)
  let g : Fin n ⊕ Fin m → ℝ := Sum.elim (fun k ↦ score (xc k)) (fun ℓ ↦ score (dt ℓ))
  have hcard := card_filter_comp_equiv e (fun y ↦ g y ≤ t)
  rw [sumElim_score_swap]; simp only [Function.comp_apply, e, g] at hcard ⊢; rw [hcard]

/-- **Closed-form JOMI reference set for joint-quantile selection**
(`appendix.tex:224-230`). -/
theorem refSet_jqSelection_eq (score : 𝒳 → ℝ) (q : ℝ) (𝔖 : Set (Finset (Fin m)))
    (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳) {j : Fin m}
    (hj : j ∈ jqSelection score q (fun i ↦ (dc i).1) dt)
    (h𝔖 : jqSelection score q (fun i ↦ (dc i).1) dt ∈ 𝔖) (y : 𝒴) :
    refSet (liftCovSelection (jqSelection score q)) 𝔖 dc dt j y =
      jqRefSet score q (fun i ↦ (dc i).1) dt := by
  rw [refSet_liftCovSelection_eq]
  exact covRefSet_aboveThreshold_eq score (jqThreshold score q) 𝔖 (fun i ↦ (dc i).1) dt hj h𝔖
    fun i _ ↦ jqThreshold_swap score q (fun k ↦ (dc k).1) dt i j

/-! ### Selection based on calibration quantiles and closed-form reference set -/

/-- **Calibration-quantile threshold** `T_{\mathrm{cq}}` (`\label{eq:cq_selection}`,
`appendix.tex:241`). -/
noncomputable def cqThreshold (score : 𝒳 → ℝ) (q : ℝ) (xc : Fin n → 𝒳) (dt : Fin m → 𝒳) :
    WithTop ℝ :=
  finiteThresholdInf (covScorePool score xc dt) fun t ↦ q * (n : ℝ) ≤
    (#(@Finset.filter (Fin n) (fun i ↦ score (xc i) ≤ t) (Classical.decPred _) Finset.univ) : ℝ)

/-- **Augmented calibration-plus-`j` proxy threshold** `\widetilde{T}_{\mathrm{cq}}`
(`appendix.tex:2286-2291`). -/
noncomputable def cqProxyThreshold (score : 𝒳 → ℝ) (q : ℝ) (xc : Fin n → 𝒳)
    (dt : Fin m → 𝒳) (j : Fin m) : WithTop ℝ :=
  finiteThresholdInf (covScorePool score xc dt) fun t ↦ q * (n : ℝ) ≤
    (#(@Finset.filter (Fin (n + 1))
      (fun k ↦ score ((Fin.snoc xc (dt j) : Fin (n + 1) → 𝒳) k) ≤ t)
      (Classical.decPred _) Finset.univ) : ℝ)

/-- **Calibration-quantile selection set** `\widehat{\mathcal{S}}_{\mathrm{cq}}`
(`\label{eq:cq_selection}`, `appendix.tex:240`). -/
noncomputable def cqSelection (score : 𝒳 → ℝ) (q : ℝ) (xc : Fin n → 𝒳) (dt : Fin m → 𝒳) :
    Finset (Fin m) := aboveThreshold score (cqThreshold score q xc dt) dt

@[simp, grind =]
theorem mem_cqSelection_iff (score : 𝒳 → ℝ) (q : ℝ) (xc : Fin n → 𝒳)
    (dt : Fin m → 𝒳) (j : Fin m) :
    j ∈ cqSelection score q xc dt ↔
      cqThreshold score q xc dt < (score (dt j) : WithTop ℝ) := by simp [cqSelection]

/-- **Universal calibration-quantile reference set** `\widehat{\mathcal{R}}_{\mathrm{cq}}`
(`appendix.tex:245`). -/
noncomputable def cqRefSet (score : 𝒳 → ℝ) (q : ℝ) (xc : Fin n → 𝒳) (dt : Fin m → 𝒳) :
    Finset (Fin n) := aboveThreshold score (cqThreshold score q xc dt) xc

@[simp, grind =]
theorem mem_cqRefSet_iff (score : 𝒳 → ℝ) (q : ℝ) (xc : Fin n → 𝒳)
    (dt : Fin m → 𝒳) (i : Fin n) :
    i ∈ cqRefSet score q xc dt ↔
      cqThreshold score q xc dt < (score (xc i) : WithTop ℝ) := by simp [cqRefSet]

private lemma cqThreshold_comp_perm (score : 𝒳 → ℝ) (q : ℝ) (σ : Equiv.Perm (Fin n))
    (xc : Fin n → 𝒳) (dt : Fin m → 𝒳) :
    cqThreshold score q (xc ∘ σ) dt = cqThreshold score q xc dt := by
  rw [cqThreshold, cqThreshold, covScorePool_comp_perm]; congr 1; funext t
  have hcard := card_filter_comp_equiv σ (fun i : Fin n ↦ score (xc i) ≤ t)
  simp only [Function.comp_apply] at hcard ⊢; rw [hcard]

/-- `cqSelection` is invariant under permutations of the calibration dataset
(`implementation.tex:107-112`). -/
theorem isCalibPermInvariant_cqSelection (score : 𝒳 → ℝ) (q : ℝ) :
    IsCalibPermInvariant (liftCovSelection (𝒴 := 𝒴) (cqSelection (n := n) (m := m) score q)) :=
  isCalibPermInvariant_liftCovSelection fun _ _ _ ↦ by
    ext j; simp only [mem_cqSelection_iff, cqThreshold_comp_perm]

/-- Swapping `xc i` with `dt j` leaves `cqProxyThreshold` unchanged (`appendix.tex:2286-2291`). -/
theorem cqProxyThreshold_swap (score : 𝒳 → ℝ) (q : ℝ) (xc : Fin n → 𝒳)
    (dt : Fin m → 𝒳) (i : Fin n) (j : Fin m) :
    cqProxyThreshold score q (Function.update xc i (dt j))
      (Function.update dt j (xc i)) j = cqProxyThreshold score q xc dt j := by
  rw [cqProxyThreshold, cqProxyThreshold, covScorePool_swap]; congr 1; funext t
  let π : Equiv.Perm (Fin (n + 1)) := Equiv.swap (Fin.castSucc i) (Fin.last n)
  have hsnoc : (Fin.snoc (Function.update xc i (dt j)) (Function.update dt j (xc i) j) :
      Fin (n + 1) → 𝒳) = (Fin.snoc xc (dt j) : Fin (n + 1) → 𝒳) ∘ π := by
    funext k; refine Fin.lastCases (by simp [π]) (fun r ↦ ?_) k
    by_cases hri : r = i
    · subst hri; simp [π]
    · simp [π, Equiv.swap_apply_of_ne_of_ne ((Fin.castSucc_injective n).ne hri)
        (Fin.castSucc_ne_last r), hri]
  have hcard := card_filter_comp_equiv π
    (fun k : Fin (n + 1) ↦ score ((Fin.snoc xc (dt j) : Fin (n + 1) → 𝒳) k) ≤ t)
  simp only [hsnoc, Function.comp_apply] at hcard ⊢; rw [hcard]

private lemma map_castSucc_filter_subset (score : 𝒳 → ℝ) (xc : Fin n → 𝒳) (x : 𝒳) (t : ℝ) :
    (@Finset.filter (Fin n) (fun i ↦ score (xc i) ≤ t)
        (Classical.decPred _) Finset.univ).map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ ⊆
      @Finset.filter (Fin (n + 1)) (fun k ↦ score ((Fin.snoc xc x : Fin (n + 1) → 𝒳) k) ≤ t)
        (Classical.decPred _) Finset.univ := by
  intro k hk; rcases Finset.mem_map.mp hk with ⟨i, hi, rfl⟩
  have hsi := (@Finset.mem_filter (Fin n) _ (Classical.decPred _) Finset.univ i).mp hi |>.2
  exact (@Finset.mem_filter (Fin (n + 1)) _ (Classical.decPred _) Finset.univ _).mpr
    ⟨Finset.mem_univ _, by simpa using hsi⟩

private lemma cqProxyThreshold_le_cqThreshold (score : 𝒳 → ℝ) (q : ℝ) (xc : Fin n → 𝒳)
    (dt : Fin m → 𝒳) (j : Fin m) :
    cqProxyThreshold score q xc dt j ≤ cqThreshold score q xc dt := by
  refine finiteThresholdInf_mono_pred fun t _ hPt ↦ hPt.trans ?_
  have hle := Finset.card_le_card (map_castSucc_filter_subset score xc (dt j) t)
  rw [Finset.card_map] at hle; exact_mod_cast hle

private lemma cqThreshold_eq_proxy_of_proxy_lt (score : 𝒳 → ℝ) (q : ℝ) (xc : Fin n → 𝒳)
    (dt : Fin m → 𝒳) {j : Fin m}
    (hj : cqProxyThreshold score q xc dt j < (score (dt j) : WithTop ℝ)) :
    cqThreshold score q xc dt = cqProxyThreshold score q xc dt j := by
  refine le_antisymm ?_ (cqProxyThreshold_le_cqThreshold score q xc dt j)
  rw [cqProxyThreshold] at hj ⊢
  obtain ⟨t₀, ht₀_mem, hPt₀, ht₀_eq⟩ :=
    exists_mem_eq_finiteThresholdInf_of_lt_top (hj.trans (WithTop.coe_lt_top _))
  have ht₀_lt : t₀ < score (dt j) := WithTop.coe_lt_coe.mp (ht₀_eq.trans_lt hj)
  have heq :
      @Finset.filter (Fin (n + 1)) (fun k ↦ score ((Fin.snoc xc (dt j) : Fin (n + 1) → 𝒳) k) ≤ t₀)
        (Classical.decPred _) Finset.univ =
      (@Finset.filter (Fin n) (fun i ↦ score (xc i) ≤ t₀)
        (Classical.decPred _) Finset.univ).map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by
    refine Finset.Subset.antisymm (fun k hk ↦ ?_) (map_castSucc_filter_subset score xc (dt j) t₀)
    have hsk :=
      (@Finset.mem_filter (Fin (n + 1)) _ (Classical.decPred _) Finset.univ k).mp hk |>.2
    revert hsk; refine Fin.lastCases ?_ (fun i hsk ↦ Finset.mem_map.mpr ?_) k
    · intro hsk; simp only [Fin.snoc_last] at hsk; exact False.elim (ht₀_lt.not_ge hsk)
    · exact ⟨i, (@Finset.mem_filter (Fin n) _ (Classical.decPred _) Finset.univ i).mpr
        ⟨Finset.mem_univ _, by simpa using hsk⟩, rfl⟩
  rw [← ht₀_eq, cqThreshold]
  exact finiteThresholdInf_le_coe_of_mem ht₀_mem (by rwa [heq, Finset.card_map] at hPt₀)

/-- Whenever `cqThreshold < score (dt j)`, `cqThreshold` equals `cqProxyThreshold`
(`\label{eq:cq_ttj}`, `appendix.tex:2293-2305, 2320`). -/
theorem cqThreshold_eq_proxy_of_lt (score : 𝒳 → ℝ) (q : ℝ) (xc : Fin n → 𝒳) (dt : Fin m → 𝒳)
    {j : Fin m} (hj : cqThreshold score q xc dt < (score (dt j) : WithTop ℝ)) :
    cqThreshold score q xc dt = cqProxyThreshold score q xc dt j :=
  cqThreshold_eq_proxy_of_proxy_lt score q xc dt
    ((cqProxyThreshold_le_cqThreshold score q xc dt j).trans_lt hj)

/-- **Closed-form JOMI reference set for calibration-quantile selection** (`\label{prop:cq}`,
`appendix.tex:251-258`, `appendix.tex:2283-2331`). -/
theorem refSet_cqSelection_eq (score : 𝒳 → ℝ) (q : ℝ) (𝔖 : Set (Finset (Fin m)))
    (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳) {j : Fin m}
    (hj : j ∈ cqSelection score q (fun i ↦ (dc i).1) dt)
    (h𝔖 : cqSelection score q (fun i ↦ (dc i).1) dt ∈ 𝔖) (y : 𝒴) :
    refSet (liftCovSelection (cqSelection score q)) 𝔖 dc dt j y =
      cqRefSet score q (fun i ↦ (dc i).1) dt := by
  let xc : Fin n → 𝒳 := fun i ↦ (dc i).1
  rw [refSet_liftCovSelection_eq]
  have hproxy := cqThreshold_eq_proxy_of_lt score q xc dt ((mem_cqSelection_iff _ _ _ _ _).mp hj)
  refine covRefSet_aboveThreshold_eq score (cqThreshold score q) 𝔖 xc dt hj h𝔖 fun i hlt ↦ ?_
  let xc' := Function.update xc i (dt j); let dt' := Function.update dt j (xc i)
  have hproxy_lt : cqProxyThreshold score q xc' dt' j < (score (dt' j) : WithTop ℝ) := by
    rcases hlt with hi | hi'
    · simpa [xc', dt', cqProxyThreshold_swap, ← hproxy] using hi
    · exact (cqProxyThreshold_le_cqThreshold score q xc' dt' j).trans_lt
        (by simpa [dt'] using hi')
  rw [cqThreshold_eq_proxy_of_proxy_lt score q xc' dt' hproxy_lt, cqProxyThreshold_swap, ← hproxy]

end Papers.arxiv_2403_03868
