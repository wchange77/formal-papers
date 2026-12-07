module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunjie Fan, Matteo Sesia, "Interpretable
   Multivariate Conformal Prediction with Fast Transductive Standardization", arXiv:2512.15383
   (v1), https://arxiv.org/abs/2512.15383v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_15383.ConformalCoverage
public import Papers.arxiv_2512_15383.LinkAndGlobalWorstCase
public import Papers.arxiv_2512_15383.LocalRescaling

/-!
# Global-Worst-Case Coverage, Local Approximation, and LWC Prediction Sets

Finite-sample marginal coverage for the global-worst-case (GWC) prediction set, abstract local
approximation and rectangular enclosure guarantees, Step 2 local-worst-case (LWC) prediction sets
with local oracle containment, Step 3 cell-wise upper bounds and coordinatewise LWC boundaries,
and finite-sample marginal coverage of the resulting LWC rectangular prediction set for
`arXiv:2512.15383v1` under standard Lean axioms.

## Main declarations
- `tscp_gwc_coverage_ge`: finite-sample marginal coverage bound $1 - \alpha$ for `gwcPredSet`
  (Theorem 2).
- `lwcResidualRectEnclosure`, `subset_lwcResidualRectEnclosure`,
  `lwcResidualRectEnclosure_subset`, `lwc_approximation_union_coverage_ge`,
  `lwc_approximation_rect_coverage_ge`: residual-space rectangular enclosure and abstract
  local-approximation coverage guarantees (Proposition 3).
- `lwcScore`, `lwcLocalQuantile`, `lwcLocalThresholds`, `lwcLocalPredSet`,
  `lwcLocalPredSet_subset_outcomeRegion`, `lwcLocalPredSet_subset_gwcPredSet`,
  `oracleQuantile_le_lwcLocalQuantile`, `oracleLinkPredSet_inter_subset_lwcLocalPredSet`: Step 2
  local prediction sets and local oracle containment.
- `rectWiseBound`, `lwcBoundary`, `lwcPredSet`, `lwcPredSet_subset_gwcPredSet`,
  `lwcLocalPredSet_subset_lwcPredSet_of_lt`, `oracleLinkPredSet_mem_imp_lwcPredSet_ae`,
  `lwcPredSet_coverage_ge`: cell-wise bounds $B^h_j$, coordinatewise boundary $\mathcal{L}_j$,
  LWC rectangular prediction set $\hat{C}^{\mathrm{lwc}}$, and marginal coverage guarantee.

## Source correspondence
- `body.tex:386-392`,
  `supplementary.tex:92-103`: `tscp_gwc_coverage_ge`.
- `body.tex:404-441`, `supplementary.tex:441-467`: `lwcResidualRectEnclosure`,
  `subset_lwcResidualRectEnclosure`, `lwcResidualRectEnclosure_subset`,
  `lwc_approximation_union_coverage_ge`, `lwc_approximation_rect_coverage_ge`.
- `body.tex:476-556`,
  `supplementary.tex:570`: `lwcScore`, `lwcLocalQuantile`, `lwcLocalThresholds`,
  `lwcLocalPredSet`, `lwcLocalPredSet_subset_outcomeRegion`, `oracleQuantile_le_lwcLocalQuantile`,
  `oracleLinkPredSet_inter_subset_lwcLocalPredSet`.
- `body.tex:562-586`: `rectWiseBound`,
  `lwcBoundary`, `lwcPredSet`, `lwcPredSet_subset_gwcPredSet`,
  `lwcLocalPredSet_subset_lwcPredSet_of_lt`, `oracleLinkPredSet_mem_imp_lwcPredSet_ae`,
  `lwcPredSet_coverage_ge`.

## Formalization Notes
None.
-/

public section
open Finset MeasureTheory ProbabilityTheory Set
namespace Papers.arxiv_2512_15383

/-! ### Theorem 2: Finite-Sample Marginal Coverage of TSCP-GWC -/

section GlobalWorstCaseCoverage
variable {Ω X : Type*} [MeasurableSpace Ω] {d n : ℕ}

/-- Finite-sample marginal coverage at least $1 - \alpha$ for `gwcPredSet` when $n > 1$,
$\alpha \in (0, 1)$, residuals are exchangeable, and `ScoreAssumption` holds. -/
theorem tscp_gwc_coverage_ge [NeZero d] {P : Measure Ω} [IsProbabilityMeasure P] (hn : 1 < n)
    {EFn : X → (Fin d → ℝ) → (Fin d → ℝ)} {XObs : Fin (n + 1) → Ω → X}
    {YObs : Fin (n + 1) → Ω → Fin d → ℝ} {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hexch : TauCeti.Probability.ExchangeableFamily P (fun i ω ↦ EFn (XObs i ω) (YObs i ω)))
    (hassump : ScoreAssumption P (fun i ω ↦ EFn (XObs i ω) (YObs i ω))) :
    1 - α ≤ P.real {ω | YObs (Fin.last n) ω ∈ gwcPredSet EFn
      (fun i : Fin n ↦ EFn (XObs i.castSucc ω) (YObs i.castSucc ω)) α
      (XObs (Fin.last n) ω)} := by
  refine (oraclePredSet_coverage_ge hn hα hexch hassump).trans (prob_real_mono_ae ?_)
  filter_upwards [mem_oraclePredSet_iff_mem_oracleLinkPredSet_ae hn hα hassump,
    oracleLinkPredSet_subset_gwcPredSet_ae hn α hassump] with _ hiff hsub hmem
  exact hsub (hiff.mp hmem)
end GlobalWorstCaseCoverage

/-! ### Proposition 3: Abstract Local Approximation and Residual Rectangular Enclosure -/

section LwcApproximation
variable {Ω X : Type*} [MeasurableSpace Ω] {d n : ℕ}

/-- Residual-space rectangular enclosure $\mathrm{Rect}(A; \mathcal{P})$ clipped to coordinatewise
partition thresholds `wPart`. -/
noncomputable def lwcResidualRectEnclosure (EFn : X → (Fin d → ℝ) → (Fin d → ℝ))
    (wPart : Fin d → EReal) (A : Set (Fin d → ℝ)) (x : X) : Set (Fin d → ℝ) :=
  thresholdPredSet EFn
    (fun j ↦ min (wPart j) (sSup ((fun y : Fin d → ℝ ↦ (EFn x y j : EReal)) '' A))) x
theorem lwcResidualRectEnclosure_def (EFn : X → (Fin d → ℝ) → (Fin d → ℝ))
    (wPart : Fin d → EReal) (A : Set (Fin d → ℝ)) (x : X) :
    lwcResidualRectEnclosure EFn wPart A x = thresholdPredSet EFn
      (fun j ↦ min (wPart j) (sSup ((fun y : Fin d → ℝ ↦ (EFn x y j : EReal)) '' A))) x := by rfl
@[simp, grind =] theorem mem_lwcResidualRectEnclosure_iff
    {EFn : X → (Fin d → ℝ) → (Fin d → ℝ)} {wPart : Fin d → EReal} {A : Set (Fin d → ℝ)}
    {x : X} {y : Fin d → ℝ} :
    y ∈ lwcResidualRectEnclosure EFn wPart A x ↔
      ∀ j, 0 ≤ EFn x y j ∧ (EFn x y j : EReal) ≤
        min (wPart j) (sSup ((fun y' : Fin d → ℝ ↦ (EFn x y' j : EReal)) '' A)) := by
  rw [lwcResidualRectEnclosure_def, mem_thresholdPredSet_iff]

/-- Any subset `A` contained in `thresholdPredSet EFn wPart x` is contained in its rectangular
enclosure `lwcResidualRectEnclosure EFn wPart A x`. -/
theorem subset_lwcResidualRectEnclosure {EFn : X → (Fin d → ℝ) → (Fin d → ℝ)}
    {wPart : Fin d → EReal} {A : Set (Fin d → ℝ)} {x : X}
    (hA : A ⊆ thresholdPredSet EFn wPart x) :
    A ⊆ lwcResidualRectEnclosure EFn wPart A x := fun y hy ↦ by
  rw [mem_lwcResidualRectEnclosure_iff]; intro j
  have hy_w := (mem_thresholdPredSet_iff.mp (hA hy)) j
  exact ⟨hy_w.1, le_min hy_w.2 (le_sSup ⟨y, hy, rfl⟩)⟩

/-- Unconditional upper containment of `lwcResidualRectEnclosure` in `thresholdPredSet`. -/
theorem lwcResidualRectEnclosure_subset (EFn : X → (Fin d → ℝ) → (Fin d → ℝ))
    (wPart : Fin d → EReal) (A : Set (Fin d → ℝ)) (x : X) :
    lwcResidualRectEnclosure EFn wPart A x ⊆ thresholdPredSet EFn wPart x := by
  rw [lwcResidualRectEnclosure_def]; exact thresholdPredSet_mono (fun _ ↦ min_le_left _ _) x

/-- Abstract local approximation guarantee for the union of local prediction sets: under
almost-sure partition coverage of `gwcPredSet` and local containment `eq:lwc-local-containment`,
the union is almost surely contained in `gwcPredSet` with coverage at least $1 - \alpha$. -/
theorem lwc_approximation_union_coverage_ge [NeZero d] {P : Measure Ω} [IsProbabilityMeasure P]
    (hn : 1 < n) {EFn : X → (Fin d → ℝ) → (Fin d → ℝ)} {XObs : Fin (n + 1) → Ω → X}
    {YObs : Fin (n + 1) → Ω → Fin d → ℝ} {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hexch : TauCeti.Probability.ExchangeableFamily P (fun i ω ↦ EFn (XObs i ω) (YObs i ω)))
    (hassump : ScoreAssumption P (fun i ω ↦ EFn (XObs i ω) (YObs i ω)))
    {ι : Type*} (R CLoc : Ω → ι → Set (Fin d → ℝ))
    (hdisj : ∀ᵐ ω ∂P, Pairwise fun i₁ i₂ : ι ↦ Disjoint (R ω i₁) (R ω i₂))
    (hunion : ∀ᵐ ω ∂P, (⋃ i : ι, R ω i) = gwcPredSet EFn
      (fun i : Fin n ↦ EFn (XObs i.castSucc ω) (YObs i.castSucc ω)) α (XObs (Fin.last n) ω))
    (hsub : ∀ᵐ ω ∂P, ∀ i : ι, CLoc ω i ⊆ R ω i)
    (hloc : ∀ᵐ ω ∂P, ∀ i : ι, YObs (Fin.last n) ω ∈ R ω i →
      oracleLinkPredSet EFn (fun k ↦ EFn (XObs k ω) (YObs k ω)) α (XObs (Fin.last n) ω) ∩
        R ω i ⊆ CLoc ω i) :
    (∀ᵐ ω ∂P, (⋃ i : ι, CLoc ω i) ⊆ gwcPredSet EFn
      (fun i : Fin n ↦ EFn (XObs i.castSucc ω) (YObs i.castSucc ω)) α (XObs (Fin.last n) ω)) ∧
    1 - α ≤ P.real {ω | YObs (Fin.last n) ω ∈ ⋃ i : ι, CLoc ω i} := by
  have hsub_gwc_ae : ∀ᵐ ω ∂P, (⋃ i : ι, CLoc ω i) ⊆ gwcPredSet EFn
      (fun i : Fin n ↦ EFn (XObs i.castSucc ω) (YObs i.castSucc ω)) α (XObs (Fin.last n) ω) := by
    filter_upwards [hunion, hsub] with _ hU hC
    exact Set.iUnion_subset fun i ↦ (hC i).trans (hU ▸ Set.subset_iUnion _ i)
  refine ⟨hsub_gwc_ae, (oraclePredSet_coverage_ge hn hα hexch hassump).trans
    (prob_real_mono_ae ?_)⟩
  filter_upwards [mem_oraclePredSet_iff_mem_oracleLinkPredSet_ae hn hα hassump,
    oracleLinkPredSet_subset_gwcPredSet_ae hn α hassump, hdisj, hunion, hloc] with
    ω hiff hsub_gwc hpw hU hloc_ω hmem
  have hmem_link := hiff.mp hmem
  obtain ⟨i, hi, -⟩ : ∃! i : ι, YObs (Fin.last n) ω ∈ R ω i := by
    rcases Set.mem_iUnion.mp (hU.symm ▸ hsub_gwc hmem_link) with ⟨i, hi⟩
    exact ⟨i, hi, fun j hj ↦ by_contra fun hne ↦ Set.disjoint_left.mp (hpw hne) hj hi⟩
  exact Set.mem_iUnion.mpr ⟨i, hloc_ω i hi ⟨hmem_link, hi⟩⟩

/-- Abstract local approximation guarantee for the rectangular enclosure
`lwcResidualRectEnclosure` of the union of local prediction sets (Proposition 3). -/
theorem lwc_approximation_rect_coverage_ge [NeZero d] {P : Measure Ω} [IsProbabilityMeasure P]
    (hn : 1 < n) {EFn : X → (Fin d → ℝ) → (Fin d → ℝ)} {XObs : Fin (n + 1) → Ω → X}
    {YObs : Fin (n + 1) → Ω → Fin d → ℝ} {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hexch : TauCeti.Probability.ExchangeableFamily P (fun i ω ↦ EFn (XObs i ω) (YObs i ω)))
    (hassump : ScoreAssumption P (fun i ω ↦ EFn (XObs i ω) (YObs i ω)))
    {ι : Type*} (R CLoc : Ω → ι → Set (Fin d → ℝ))
    (hdisj : ∀ᵐ ω ∂P, Pairwise fun i₁ i₂ : ι ↦ Disjoint (R ω i₁) (R ω i₂))
    (hunion : ∀ᵐ ω ∂P, (⋃ i : ι, R ω i) = gwcPredSet EFn
      (fun i : Fin n ↦ EFn (XObs i.castSucc ω) (YObs i.castSucc ω)) α (XObs (Fin.last n) ω))
    (hsub : ∀ᵐ ω ∂P, ∀ i : ι, CLoc ω i ⊆ R ω i)
    (hloc : ∀ᵐ ω ∂P, ∀ i : ι, YObs (Fin.last n) ω ∈ R ω i →
      oracleLinkPredSet EFn (fun k ↦ EFn (XObs k ω) (YObs k ω)) α (XObs (Fin.last n) ω) ∩
        R ω i ⊆ CLoc ω i) :
    (∀ᵐ ω ∂P, lwcResidualRectEnclosure EFn
      (gwcThresholds (fun i : Fin n ↦ EFn (XObs i.castSucc ω) (YObs i.castSucc ω)) α)
      (⋃ i : ι, CLoc ω i) (XObs (Fin.last n) ω) ⊆ gwcPredSet EFn
        (fun i : Fin n ↦ EFn (XObs i.castSucc ω) (YObs i.castSucc ω)) α
        (XObs (Fin.last n) ω)) ∧
    1 - α ≤ P.real {ω | YObs (Fin.last n) ω ∈ lwcResidualRectEnclosure EFn
      (gwcThresholds (fun i : Fin n ↦ EFn (XObs i.castSucc ω) (YObs i.castSucc ω)) α)
      (⋃ i : ι, CLoc ω i) (XObs (Fin.last n) ω)} := by
  obtain ⟨hunion_sub, hunion_cov⟩ := lwc_approximation_union_coverage_ge hn hα hexch hassump
    R CLoc hdisj hunion hsub hloc
  refine ⟨Filter.Eventually.of_forall fun _ ↦ ?_, hunion_cov.trans (prob_real_mono_ae ?_)⟩
  · rw [gwcPredSet_def]; exact lwcResidualRectEnclosure_subset _ _ _ _
  · filter_upwards [hunion_sub] with _ hsub_ω hmem
    rw [gwcPredSet_def] at hsub_ω; exact subset_lwcResidualRectEnclosure hsub_ω hmem
end LwcApproximation

/-! ### Step 2: Local-Worst-Case Prediction Sets and Local Containment -/

section LocalPredictionSets
variable {X : Type*} {d n : ℕ}

/-- Local-worst-case calibration non-conformity score $S^i_{\mathrm{lwc}}(h) =
\hat{\Phi}^{\mathrm{lwc}}(E^i; h)$ specialized at `gwcThresholds eCal α`. -/
noncomputable def lwcScore [NeZero d] (eCal : Fin n → Fin d → ℝ) (α : ℝ)
    (h : Fin d → Fin (n + 1)) (i : Fin n) : ℝ :=
  lwcPhiClosed eCal (gwcThresholds eCal α) h (eCal i)
theorem lwcScore_def [NeZero d] (eCal : Fin n → Fin d → ℝ) (α : ℝ)
    (h : Fin d → Fin (n + 1)) (i : Fin n) :
    lwcScore eCal α h i = lwcPhiClosed eCal (gwcThresholds eCal α) h (eCal i) := by rfl

/-- Local-worst-case empirical $(1 - \alpha)$ quantile $\hat{Q}^{\mathrm{lwc}}_{1-\alpha}(h)$
constructed in Algorithm 1. -/
noncomputable def lwcLocalQuantile [NeZero d] (eCal : Fin n → Fin d → ℝ) (α : ℝ)
    (h : Fin d → Fin (n + 1)) : EReal := conformalQuantile α (lwcScore eCal α h)
theorem lwcLocalQuantile_def [NeZero d] (eCal : Fin n → Fin d → ℝ) (α : ℝ)
    (h : Fin d → Fin (n + 1)) :
    lwcLocalQuantile eCal α h = conformalQuantile α (lwcScore eCal α h) := by rfl

/-- Coordinatewise local-worst-case residual thresholds
$\omega_j(\hat{Q}^{\mathrm{lwc}}_{1-\alpha}(h))$ returned by Algorithm 1 when
$\mathcal{Y}^h \neq \emptyset$. -/
noncomputable def lwcLocalThresholds [NeZero d] (eCal : Fin n → Fin d → ℝ) (α : ℝ)
    (h : Fin d → Fin (n + 1)) : Fin d → EReal :=
  fun j ↦ linkFun n (calibMean eCal j) (calibStd eCal j) (lwcLocalQuantile eCal α h)
theorem lwcLocalThresholds_def [NeZero d] (eCal : Fin n → Fin d → ℝ) (α : ℝ)
    (h : Fin d → Fin (n + 1)) : lwcLocalThresholds eCal α h = fun j ↦
      linkFun n (calibMean eCal j) (calibStd eCal j) (lwcLocalQuantile eCal α h) := by rfl
@[simp, grind =] theorem lwcLocalThresholds_apply [NeZero d] (eCal : Fin n → Fin d → ℝ) (α : ℝ)
    (h : Fin d → Fin (n + 1)) (j : Fin d) : lwcLocalThresholds eCal α h j =
      linkFun n (calibMean eCal j) (calibStd eCal j) (lwcLocalQuantile eCal α h) := by rfl

private lemma calibMean_coord_nonneg {eCal : Fin n → Fin d → ℝ} {j : Fin d}
    (hnonneg : ∀ i, 0 ≤ eCal i j) : 0 ≤ calibMean eCal j := by
  rw [calibMean_apply, ProbabilityTheory.sampleMean_apply]
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ hnonneg i) (Nat.cast_nonneg _)

/-- Non-negativity of `lwcLocalThresholds` for non-negative coordinate calibration residuals. -/
theorem lwcLocalThresholds_nonneg [NeZero d] {eCal : Fin n → Fin d → ℝ} {α : ℝ}
    {h : Fin d → Fin (n + 1)} {j : Fin d} (hnonneg : ∀ i, 0 ≤ eCal i j) :
    (0 : EReal) ≤ lwcLocalThresholds eCal α h j := by
  rw [lwcLocalThresholds_apply]
  exact linkFun_nonneg (calibMean_coord_nonneg hnonneg) (calibStd_nonneg eCal j) _

/-- Local-worst-case prediction set $\hat{C}^{\mathrm{lwc}}(x; h)$ restricted to `outcomeRegion`
and bounded by `lwcLocalThresholds`. -/
noncomputable def lwcLocalPredSet [NeZero d] (EFn : X → (Fin d → ℝ) → (Fin d → ℝ))
    (eCal : Fin n → Fin d → ℝ) (α : ℝ) (x : X) (h : Fin d → Fin (n + 1)) : Set (Fin d → ℝ) :=
  outcomeRegion EFn eCal (gwcThresholds eCal α) x h ∩
    thresholdPredSet EFn (lwcLocalThresholds eCal α h) x
theorem lwcLocalPredSet_def [NeZero d] (EFn : X → (Fin d → ℝ) → (Fin d → ℝ))
    (eCal : Fin n → Fin d → ℝ) (α : ℝ) (x : X) (h : Fin d → Fin (n + 1)) :
    lwcLocalPredSet EFn eCal α x h = outcomeRegion EFn eCal (gwcThresholds eCal α) x h ∩
      thresholdPredSet EFn (lwcLocalThresholds eCal α h) x := by rfl
@[simp, grind =] theorem mem_lwcLocalPredSet_iff [NeZero d]
    {EFn : X → (Fin d → ℝ) → (Fin d → ℝ)} {eCal : Fin n → Fin d → ℝ} {α : ℝ} {x : X}
    {h : Fin d → Fin (n + 1)} {y : Fin d → ℝ} :
    y ∈ lwcLocalPredSet EFn eCal α x h ↔
      (∀ j, cellLowerBound eCal j (h j) ≤ EFn x y j ∧
        (EFn x y j : EReal) < cellUpperBound eCal (gwcThresholds eCal α) j (h j)) ∧
      (∀ j, 0 ≤ EFn x y j ∧ (EFn x y j : EReal) ≤ lwcLocalThresholds eCal α h j) := by
  rw [lwcLocalPredSet_def, Set.mem_inter_iff, mem_outcomeRegion_iff, mem_residualCell_iff,
    mem_thresholdPredSet_iff]

/-- Every local prediction set `lwcLocalPredSet` is contained in its `outcomeRegion`. -/
theorem lwcLocalPredSet_subset_outcomeRegion [NeZero d]
    (EFn : X → (Fin d → ℝ) → (Fin d → ℝ)) (eCal : Fin n → Fin d → ℝ) (α : ℝ)
    (x : X) (h : Fin d → Fin (n + 1)) :
    lwcLocalPredSet EFn eCal α x h ⊆ outcomeRegion EFn eCal (gwcThresholds eCal α) x h := by
  rw [lwcLocalPredSet_def]; exact Set.inter_subset_left

/-- Containment of `outcomeRegion` in `gwcPredSet` for non-negative calibration residuals. -/
theorem outcomeRegion_subset_gwcPredSet [NeZero d] (EFn : X → (Fin d → ℝ) → (Fin d → ℝ))
    {eCal : Fin n → Fin d → ℝ} (hnonneg : ∀ i j, 0 ≤ eCal i j) (α : ℝ) (x : X)
    (h : Fin d → Fin (n + 1)) :
    outcomeRegion EFn eCal (gwcThresholds eCal α) x h ⊆ gwcPredSet EFn eCal α x := fun _ hy ↦ by
  rw [mem_outcomeRegion_iff, mem_residualCell_iff] at hy; rw [mem_gwcPredSet_iff]; intro j
  exact ⟨(cellLowerBound_nonneg (fun i ↦ hnonneg i j) (h j)).trans (hy j).1,
    ((hy j).2.trans_le (cellUpperBound_def _ _ _ _ ▸ min_le_right _ _)).le⟩

/-- Containment of every local prediction set `lwcLocalPredSet` in `gwcPredSet`. -/
theorem lwcLocalPredSet_subset_gwcPredSet [NeZero d] (EFn : X → (Fin d → ℝ) → (Fin d → ℝ))
    {eCal : Fin n → Fin d → ℝ} (hnonneg : ∀ i j, 0 ≤ eCal i j) (α : ℝ) (x : X)
    (h : Fin d → Fin (n + 1)) : lwcLocalPredSet EFn eCal α x h ⊆ gwcPredSet EFn eCal α x :=
  (lwcLocalPredSet_subset_outcomeRegion EFn eCal α x h).trans
    (outcomeRegion_subset_gwcPredSet EFn hnonneg α x h)

/-- Local quantile dominance: whenever the unobserved test residual $E^{n+1}$ belongs to $R^h$,
$\hat{Q}^{\mathrm{oracle}}_{1-\alpha} \le \hat{Q}^{\mathrm{lwc}}_{1-\alpha}(h)$. -/
theorem oracleQuantile_le_lwcLocalQuantile [NeZero d] (hn : 0 < n)
    {eCal : Fin n → Fin d → ℝ} {eTest : Fin d → ℝ} {α : ℝ} {h : Fin d → Fin (n + 1)}
    (hnonneg : ∀ i j, 0 ≤ eCal i j) (hσ : ∀ j, 0 < calibStd eCal j)
    (heTest : eTest ∈ residualCell eCal (gwcThresholds eCal α) h) :
    oracleQuantile α (Fin.snoc eCal eTest) ≤ lwcLocalQuantile eCal α h := by
  let eFull : Fin (n + 1) → Fin d → ℝ := Fin.snoc eCal eTest
  have hcal : (fun k : Fin n ↦ eFull k.castSucc) = eCal := by ext k j; simp [eFull]
  have hlast : eFull (Fin.last n) = eTest := by simp [eFull]
  have hcl : ∀ j, cellLowerBound eCal j (h j) ≤ eTest j ∧
      (eTest j : EReal) ≤ cellUpperBound eCal (gwcThresholds eCal α) j (h j) := fun j ↦
    ⟨((mem_residualCell_iff.mp heTest) j).1, ((mem_residualCell_iff.mp heTest) j).2.le⟩
  have hbox : eTest ∈ gwcResidualBox (gwcThresholds eCal α) := mem_gwcResidualBox_iff.mpr fun j ↦
    ⟨(cellLowerBound_nonneg (fun i ↦ hnonneg i j) (h j)).trans (hcl j).1,
      (hcl j).2.trans (cellUpperBound_def _ _ _ _ ▸ min_le_right _ _)⟩
  rw [oracleQuantile_def, lwcLocalQuantile_def]; refine conformalQuantile_mono fun i ↦ ?_
  rw [oracleScore_def, lwcScore_def]
  have hμ_eq : oracleMean eFull = fun j ↦ placeholderMean eCal j (eTest j) := by
    ext j; rw [← placeholderMean_eval_last eFull j, hcal, hlast]
  have hσ_eq : oracleStd eFull = fun j ↦ placeholderStd eCal j (eTest j) := by
    ext j; rw [← placeholderStd_eval_last eFull j, hcal, hlast]
  rw [hμ_eq, hσ_eq, Fin.snoc_castSucc]
  exact stdMaxScore_le_lwcPhiClosed_of_mem_closure hn hnonneg hσ ⟨eTest, heTest⟩ hbox hcl
    (hnonneg i)

/-- Local containment property `eq:lwc-local-containment`: whenever the unobserved test residual
belongs to $R^h$, $\tilde{C}(x) \cap \mathcal{Y}^h \subseteq \hat{C}^{\mathrm{lwc}}(x; h)$. -/
theorem oracleLinkPredSet_inter_subset_lwcLocalPredSet [NeZero d] (hn : 0 < n)
    (EFn : X → (Fin d → ℝ) → (Fin d → ℝ)) {eCal : Fin n → Fin d → ℝ} {eTest : Fin d → ℝ}
    {α : ℝ} {x : X} {h : Fin d → Fin (n + 1)} (hnonneg : ∀ i j, 0 ≤ eCal i j)
    (hσ : ∀ j, 0 < calibStd eCal j)
    (heTest : eTest ∈ residualCell eCal (gwcThresholds eCal α) h) :
    oracleLinkPredSet EFn (Fin.snoc eCal eTest) α x ∩
        outcomeRegion EFn eCal (gwcThresholds eCal α) x h ⊆
      lwcLocalPredSet EFn eCal α x h := by
  let eFull : Fin (n + 1) → Fin d → ℝ := Fin.snoc eCal eTest
  have hcal : (fun k : Fin n ↦ eFull k.castSucc) = eCal := by ext k j; simp [eFull]
  have hsub := oracleLinkPredSet_subset_of_quantile_le (EFn := EFn) (eFull := eFull) hn
    (fun j ↦ hcal ▸ calibMean_nonneg (fun i l ↦ hnonneg i l) j)
    (oracleQuantile_le_lwcLocalQuantile hn hnonneg hσ heTest) x
  rw [hcal] at hsub
  rintro y ⟨hy_or, hy_reg⟩; rw [lwcLocalPredSet_def]; exact ⟨hy_reg, hsub hy_or⟩
end LocalPredictionSets

/-! ### Step 3: Cell-Wise Rectangular Bounds, LWC Boundary, and Marginal Coverage -/

section RectangularEnclosureAndCoverage
variable {Ω X : Type*} [MeasurableSpace Ω] {d n : ℕ}

/-- Cell-wise rectangular upper bound $B^h_j$ combining `cellUpperBound`, `lwcLocalThresholds`,
and the non-empty cell and strict lower-endpoint guard. -/
noncomputable def rectWiseBound [NeZero d] (eCal : Fin n → Fin d → ℝ) (α : ℝ)
    (h : Fin d → Fin (n + 1)) (j : Fin d) : EReal := by
  classical
  exact if (residualCell eCal (gwcThresholds eCal α) h).Nonempty ∧
      (cellLowerBound eCal j (h j) : EReal) < lwcLocalThresholds eCal α h j then
    min (cellUpperBound eCal (gwcThresholds eCal α) j (h j)) (lwcLocalThresholds eCal α h j)
  else (0 : EReal)
theorem rectWiseBound_def [NeZero d] (eCal : Fin n → Fin d → ℝ) (α : ℝ)
    (h : Fin d → Fin (n + 1)) (j : Fin d) :
    rectWiseBound eCal α h j = by
      classical
      exact if (residualCell eCal (gwcThresholds eCal α) h).Nonempty ∧
          (cellLowerBound eCal j (h j) : EReal) < lwcLocalThresholds eCal α h j then
        min (cellUpperBound eCal (gwcThresholds eCal α) j (h j)) (lwcLocalThresholds eCal α h j)
      else (0 : EReal) := by rfl

/-- Explicit simplification of `rectWiseBound` when the cell is non-empty and
$E^{(h_j-1)}_j < \omega_j(\hat{Q}^{\mathrm{lwc}}_{1-\alpha}(h))$. -/
theorem rectWiseBound_eq_min [NeZero d] {eCal : Fin n → Fin d → ℝ} {α : ℝ}
    {h : Fin d → Fin (n + 1)} {j : Fin d}
    (hne : (residualCell eCal (gwcThresholds eCal α) h).Nonempty)
    (hlt : (cellLowerBound eCal j (h j) : EReal) < lwcLocalThresholds eCal α h j) :
    rectWiseBound eCal α h j = min (cellUpperBound eCal (gwcThresholds eCal α) j (h j))
      (lwcLocalThresholds eCal α h j) := by
  classical
  rw [rectWiseBound_def, ite_eq_left_iff.mpr fun hc ↦ (hc ⟨hne, hlt⟩).elim]

/-- Vanishing of `rectWiseBound` on empty cells $R^h = \emptyset$. -/
theorem rectWiseBound_eq_zero_of_empty [NeZero d] {eCal : Fin n → Fin d → ℝ} {α : ℝ}
    {h : Fin d → Fin (n + 1)} (hemp : residualCell eCal (gwcThresholds eCal α) h = ∅)
    (j : Fin d) : rectWiseBound eCal α h j = 0 := by
  classical
  rw [rectWiseBound_def,
    ite_eq_right_iff.mpr fun hc ↦ (Set.not_nonempty_iff_eq_empty.mpr hemp hc.1).elim]

/-- Non-negativity of `rectWiseBound` for non-negative calibration residuals. -/
theorem rectWiseBound_nonneg [NeZero d] {eCal : Fin n → Fin d → ℝ} {j : Fin d}
    (hnonneg : ∀ i, 0 ≤ eCal i j) (α : ℝ) (h : Fin d → Fin (n + 1)) :
    (0 : EReal) ≤ rectWiseBound eCal α h j := by
  classical
  rw [rectWiseBound_def]; split_ifs with hc
  · have hlo0 : (0 : EReal) ≤ (cellLowerBound eCal j (h j) : EReal) :=
      EReal.coe_nonneg.mpr (cellLowerBound_nonneg hnonneg (h j))
    exact le_min (hlo0.trans_lt (residualCell_nonempty_iff.mp hc.1 j)).le (hlo0.trans_lt hc.2).le
  · exact le_rfl

/-- Upper bound `rectWiseBound ≤ cellUpperBound` for non-negative calibration residuals. -/
theorem rectWiseBound_le_cellUpperBound [NeZero d] {eCal : Fin n → Fin d → ℝ} {j : Fin d}
    (hnonneg : ∀ i, 0 ≤ eCal i j) (α : ℝ) (h : Fin d → Fin (n + 1)) :
    rectWiseBound eCal α h j ≤ cellUpperBound eCal (gwcThresholds eCal α) j (h j) := by
  classical
  rw [rectWiseBound_def]; split_ifs with hc
  · exact min_le_left _ _
  · rw [cellUpperBound_def]
    refine le_min (extOrderStat_zero eCal j ▸ extOrderStat_mono hnonneg (Fin.zero_le _)) ?_
    rw [gwcThresholds_apply]
    exact linkFun_nonneg (calibMean_coord_nonneg hnonneg) (calibStd_nonneg eCal j) _

/-- Upper bound `rectWiseBound ≤ gwcThresholds` for non-negative calibration residuals. -/
theorem rectWiseBound_le_gwcThresholds [NeZero d] {eCal : Fin n → Fin d → ℝ} {j : Fin d}
    (hnonneg : ∀ i, 0 ≤ eCal i j) (α : ℝ) (h : Fin d → Fin (n + 1)) :
    rectWiseBound eCal α h j ≤ gwcThresholds eCal α j :=
  (rectWiseBound_le_cellUpperBound hnonneg α h).trans
    (cellUpperBound_def _ _ _ _ ▸ min_le_right _ _)

/-- Upper bound `rectWiseBound ≤ lwcLocalThresholds` for non-negative calibration residuals. -/
theorem rectWiseBound_le_lwcLocalThresholds [NeZero d] {eCal : Fin n → Fin d → ℝ} {j : Fin d}
    (hnonneg : ∀ i, 0 ≤ eCal i j) (α : ℝ) (h : Fin d → Fin (n + 1)) :
    rectWiseBound eCal α h j ≤ lwcLocalThresholds eCal α h j := by
  classical
  rw [rectWiseBound_def]; split_ifs
  · exact min_le_right _ _
  · exact lwcLocalThresholds_nonneg hnonneg

/-- Strict positivity of `rectWiseBound` implies the cell is non-empty and its lower bound lies
strictly below `lwcLocalThresholds`. -/
theorem rectWiseBound_pos_imp [NeZero d] {eCal : Fin n → Fin d → ℝ} {α : ℝ}
    {h : Fin d → Fin (n + 1)} {j : Fin d} (hpos : (0 : EReal) < rectWiseBound eCal α h j) :
    (residualCell eCal (gwcThresholds eCal α) h).Nonempty ∧
      (cellLowerBound eCal j (h j) : EReal) < lwcLocalThresholds eCal α h j := by
  classical
  by_contra hc
  rw [rectWiseBound_def, ite_eq_right_iff.mpr fun h' ↦ (hc h').elim] at hpos
  exact lt_irrefl 0 hpos

/-- Monotonicity of `rectWiseBound` across cells with the same $j$-th coordinate when the local
threshold dominates and non-emptiness transfers. -/
theorem rectWiseBound_mono_of_thresholds_le [NeZero d] {eCal : Fin n → Fin d → ℝ} {α : ℝ}
    {h₁ h₂ : Fin d → Fin (n + 1)} {j : Fin d} (hj : h₁ j = h₂ j)
    (hne : (residualCell eCal (gwcThresholds eCal α) h₁).Nonempty →
      (residualCell eCal (gwcThresholds eCal α) h₂).Nonempty)
    (hth : lwcLocalThresholds eCal α h₁ j ≤ lwcLocalThresholds eCal α h₂ j)
    (hnonneg : ∀ i, 0 ≤ eCal i j) :
    rectWiseBound eCal α h₁ j ≤ rectWiseBound eCal α h₂ j := by
  classical
  by_cases hc₁ : (residualCell eCal (gwcThresholds eCal α) h₁).Nonempty ∧
      (cellLowerBound eCal j (h₁ j) : EReal) < lwcLocalThresholds eCal α h₁ j
  · have hc₂ : (residualCell eCal (gwcThresholds eCal α) h₂).Nonempty ∧
        (cellLowerBound eCal j (h₂ j) : EReal) < lwcLocalThresholds eCal α h₂ j :=
      ⟨hne hc₁.1, hj ▸ hc₁.2.trans_le hth⟩
    rw [rectWiseBound_eq_min hc₁.1 hc₁.2, rectWiseBound_eq_min hc₂.1 hc₂.2, hj]
    exact min_le_min_left _ hth
  · rw [rectWiseBound_def, ite_eq_right_iff.mpr fun h ↦ (hc₁ h).elim]
    exact rectWiseBound_nonneg hnonneg α h₂

/-- Coordinatewise local-worst-case boundary $\mathcal{L}_j := \max_{h \in [n+1]^d} B^h_j$. -/
noncomputable def lwcBoundary [NeZero d] (eCal : Fin n → Fin d → ℝ) (α : ℝ) (j : Fin d) : EReal :=
  Finset.univ.sup' Finset.univ_nonempty fun h : Fin d → Fin (n + 1) ↦ rectWiseBound eCal α h j
theorem lwcBoundary_def [NeZero d] (eCal : Fin n → Fin d → ℝ) (α : ℝ) (j : Fin d) :
    lwcBoundary eCal α j = Finset.univ.sup' Finset.univ_nonempty
      fun h : Fin d → Fin (n + 1) ↦ rectWiseBound eCal α h j := by rfl

/-- Every cell-wise upper bound $B^h_j$ is bounded above by $\mathcal{L}_j$. -/
theorem rectWiseBound_le_lwcBoundary [NeZero d] (eCal : Fin n → Fin d → ℝ) (α : ℝ)
    (h : Fin d → Fin (n + 1)) (j : Fin d) :
    rectWiseBound eCal α h j ≤ lwcBoundary eCal α j := by
  rw [lwcBoundary_def]
  exact Finset.le_sup' (fun h' : Fin d → Fin (n + 1) ↦ rectWiseBound eCal α h' j)
    (Finset.mem_univ h)

/-- Non-negativity of `lwcBoundary` for non-negative calibration residuals. -/
theorem lwcBoundary_nonneg [NeZero d] {eCal : Fin n → Fin d → ℝ} {j : Fin d}
    (hnonneg : ∀ i, 0 ≤ eCal i j) (α : ℝ) : (0 : EReal) ≤ lwcBoundary eCal α j :=
  (rectWiseBound_nonneg hnonneg α (fun _ ↦ 0)).trans (rectWiseBound_le_lwcBoundary eCal α _ j)

/-- Upper bound $\mathcal{L}_j \le \omega_j(\hat{Q}^{\mathrm{gwc}}_{1-\alpha})$ for non-negative
calibration residuals. -/
theorem lwcBoundary_le_gwcThresholds [NeZero d] {eCal : Fin n → Fin d → ℝ} {j : Fin d}
    (hnonneg : ∀ i, 0 ≤ eCal i j) (α : ℝ) :
    lwcBoundary eCal α j ≤ gwcThresholds eCal α j := by
  rw [lwcBoundary_def]
  exact Finset.sup'_le _ _ fun h _ ↦ rectWiseBound_le_gwcThresholds hnonneg α h

/-- Local-worst-case rectangular prediction set $\hat{C}^{\mathrm{lwc}}(x) = \{y \in \mathbb{R}^d
: \forall j,\; 0 \le E_j(x, y) \le \mathcal{L}_j\}$. -/
noncomputable def lwcPredSet [NeZero d] (EFn : X → (Fin d → ℝ) → (Fin d → ℝ))
    (eCal : Fin n → Fin d → ℝ) (α : ℝ) (x : X) : Set (Fin d → ℝ) :=
  thresholdPredSet EFn (lwcBoundary eCal α) x
theorem lwcPredSet_def [NeZero d] (EFn : X → (Fin d → ℝ) → (Fin d → ℝ))
    (eCal : Fin n → Fin d → ℝ) (α : ℝ) (x : X) :
    lwcPredSet EFn eCal α x = thresholdPredSet EFn (lwcBoundary eCal α) x := by rfl
@[simp, grind =] theorem mem_lwcPredSet_iff [NeZero d] {EFn : X → (Fin d → ℝ) → (Fin d → ℝ)}
    {eCal : Fin n → Fin d → ℝ} {α : ℝ} {x : X} {y : Fin d → ℝ} :
    y ∈ lwcPredSet EFn eCal α x ↔
      ∀ j, 0 ≤ EFn x y j ∧ (EFn x y j : EReal) ≤ lwcBoundary eCal α j := by
  rw [lwcPredSet_def, mem_thresholdPredSet_iff]

/-- Tightness relative to GWC: $\hat{C}^{\mathrm{lwc}}(x) \subseteq \hat{C}^{\mathrm{gwc}}(x)$
whenever calibration residuals are non-negative. -/
theorem lwcPredSet_subset_gwcPredSet [NeZero d] (EFn : X → (Fin d → ℝ) → (Fin d → ℝ))
    {eCal : Fin n → Fin d → ℝ} (hnonneg : ∀ i j, 0 ≤ eCal i j) (α : ℝ) (x : X) :
    lwcPredSet EFn eCal α x ⊆ gwcPredSet EFn eCal α x := by
  rw [lwcPredSet_def, gwcPredSet_def]
  exact thresholdPredSet_mono (fun j ↦ lwcBoundary_le_gwcThresholds (fun i ↦ hnonneg i j) α) x

/-- Containment of a local prediction set `lwcLocalPredSet EFn eCal α x h` inside `lwcPredSet`
whenever every coordinate satisfies
$E^{(h_j-1)}_j < \omega_j(\hat{Q}^{\mathrm{lwc}}_{1-\alpha}(h))$. -/
theorem lwcLocalPredSet_subset_lwcPredSet_of_lt [NeZero d]
    {EFn : X → (Fin d → ℝ) → (Fin d → ℝ)} {eCal : Fin n → Fin d → ℝ} {α : ℝ} {x : X}
    {h : Fin d → Fin (n + 1)}
    (hlt : ∀ j, (cellLowerBound eCal j (h j) : EReal) < lwcLocalThresholds eCal α h j) :
    lwcLocalPredSet EFn eCal α x h ⊆ lwcPredSet EFn eCal α x := fun y hy ↦ by
  rw [mem_lwcLocalPredSet_iff] at hy; rw [mem_lwcPredSet_iff]
  have hne : (residualCell eCal (gwcThresholds eCal α) h).Nonempty :=
    ⟨EFn x y, mem_residualCell_iff.mpr hy.1⟩
  intro j
  have hrb := rectWiseBound_eq_min hne (hlt j)
  exact ⟨(hy.2 j).1, (le_min (hy.1 j).2.le (hy.2 j).2).trans
    (hrb ▸ rectWiseBound_le_lwcBoundary eCal α h j)⟩

/-- Almost-sure test-point implication
$\tilde{C}(X^{n+1}) \subseteq \hat{C}^{\mathrm{lwc}}(X^{n+1})$ at $Y^{n+1}$ under
`ScoreAssumption` for $n > 1$, covering both interior and upper-boundary residuals via
`exists_cell_closure_of_mem_gwcBox` and `stdMaxScore_le_lwcPhiClosed_of_mem_closure`. -/
theorem oracleLinkPredSet_mem_imp_lwcPredSet_ae [NeZero d] {P : Measure Ω}
    {EFn : X → (Fin d → ℝ) → (Fin d → ℝ)} {XObs : Fin (n + 1) → Ω → X}
    {YObs : Fin (n + 1) → Ω → Fin d → ℝ} (hn : 1 < n) (α : ℝ)
    (hassump : ScoreAssumption P (fun i ω ↦ EFn (XObs i ω) (YObs i ω))) :
    ∀ᵐ ω ∂P,
      YObs (Fin.last n) ω ∈ oracleLinkPredSet EFn
        (fun i ↦ EFn (XObs i ω) (YObs i ω)) α (XObs (Fin.last n) ω) →
      YObs (Fin.last n) ω ∈ lwcPredSet EFn
        (fun i : Fin n ↦ EFn (XObs i.castSucc ω) (YObs i.castSucc ω)) α
        (XObs (Fin.last n) ω) := by
  filter_upwards [hassump.all_pos_and_distinct_ae,
    oracleLinkPredSet_subset_gwcPredSet_ae hn α hassump] with ω ⟨hpos, hdist⟩ hsub_gwc hmem
  let eFull : Fin (n + 1) → Fin d → ℝ := fun i ↦ EFn (XObs i ω) (YObs i ω)
  let eCal : Fin n → Fin d → ℝ := fun i ↦ eFull i.castSucc
  let z : Fin d → ℝ := eFull (Fin.last n)
  let wGwc : Fin d → EReal := gwcThresholds eCal α
  have hnonneg : ∀ i j, 0 ≤ eCal i j := fun i j ↦ (hpos i.castSucc j).le
  have hσ : ∀ j, 0 < calibStd eCal j := fun j ↦ calibStd_pos_of_distinct hn
    fun i₁ i₂ hne ↦ hdist j ((Fin.castSucc_injective n).ne hne)
  have hz_pos : ∀ j, 0 < z j := fun j ↦ hpos (Fin.last n) j
  have hz_ne : ∀ i j, z j ≠ eCal i j := fun i j ↦ hdist j (Fin.castSucc_ne_last i).symm
  have hz_le : ∀ j, (z j : EReal) ≤ wGwc j := fun j ↦ (mem_gwcPredSet_iff.mp (hsub_gwc hmem) j).2
  obtain ⟨h, hne, hcell⟩ := exists_cell_closure_of_mem_gwcBox hz_pos hz_ne hz_le
  have hbox : z ∈ gwcResidualBox wGwc :=
    mem_gwcResidualBox_iff.mpr fun j ↦ ⟨(hz_pos j).le, hz_le j⟩
  have hcl : ∀ j, cellLowerBound eCal j (h j) ≤ z j ∧
      (z j : EReal) ≤ cellUpperBound eCal wGwc j (h j) := fun j ↦ ⟨(hcell j).1.le, (hcell j).2⟩
  have hscore_le : ∀ i : Fin n, oracleScore eFull i.castSucc ≤ lwcScore eCal α h i := fun i ↦ by
    rw [oracleScore_def, lwcScore_def]
    have hμ_eq : oracleMean eFull = fun j ↦ placeholderMean eCal j (z j) := by
      ext j; exact (placeholderMean_eval_last eFull j).symm
    have hσ_eq : oracleStd eFull = fun j ↦ placeholderStd eCal j (z j) := by
      ext j; exact (placeholderStd_eval_last eFull j).symm
    rw [hμ_eq, hσ_eq]
    exact stdMaxScore_le_lwcPhiClosed_of_mem_closure (by omega) hnonneg hσ hne hbox hcl
      (hnonneg i)
  have hq_le : oracleQuantile α eFull ≤ lwcLocalQuantile eCal α h := by
    rw [oracleQuantile_def, lwcLocalQuantile_def]; exact conformalQuantile_mono hscore_le
  have hmem_link := mem_oracleLinkPredSet_iff.mp hmem
  rw [mem_lwcPredSet_iff]; intro j
  have hz_lwc : (z j : EReal) ≤ lwcLocalThresholds eCal α h j := by
    refine (hmem_link j).2.trans ?_
    rw [lwcLocalThresholds_apply]
    exact linkFun_mono (by omega) (calibMean_coord_nonneg fun i ↦ hnonneg i j)
      (calibStd_nonneg eCal j) hq_le
  have hlt_j : (cellLowerBound eCal j (h j) : EReal) < lwcLocalThresholds eCal α h j :=
    (EReal.coe_lt_coe_iff.mpr (hcell j).1).trans_le hz_lwc
  have hrb := rectWiseBound_eq_min hne hlt_j
  exact ⟨(hz_pos j).le, (le_min (hcell j).2 hz_lwc).trans
    (hrb ▸ rectWiseBound_le_lwcBoundary eCal α h j)⟩

/-- Finite-sample marginal coverage at least $1 - \alpha$ for `lwcPredSet` when $n > 1$,
$\alpha \in (0, 1)$, residuals are exchangeable, and `ScoreAssumption` holds. -/
theorem lwcPredSet_coverage_ge [NeZero d] {P : Measure Ω} [IsProbabilityMeasure P] (hn : 1 < n)
    {EFn : X → (Fin d → ℝ) → (Fin d → ℝ)} {XObs : Fin (n + 1) → Ω → X}
    {YObs : Fin (n + 1) → Ω → Fin d → ℝ} {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hexch : TauCeti.Probability.ExchangeableFamily P (fun i ω ↦ EFn (XObs i ω) (YObs i ω)))
    (hassump : ScoreAssumption P (fun i ω ↦ EFn (XObs i ω) (YObs i ω))) :
    1 - α ≤ P.real {ω | YObs (Fin.last n) ω ∈ lwcPredSet EFn
      (fun i : Fin n ↦ EFn (XObs i.castSucc ω) (YObs i.castSucc ω)) α
      (XObs (Fin.last n) ω)} := by
  refine (oraclePredSet_coverage_ge hn hα hexch hassump).trans (prob_real_mono_ae ?_)
  filter_upwards [mem_oraclePredSet_iff_mem_oracleLinkPredSet_ae hn hα hassump,
    oracleLinkPredSet_mem_imp_lwcPredSet_ae hn α hassump] with _ hiff himp hmem
  exact himp (hiff.mp hmem)
end RectangularEnclosureAndCoverage
end Papers.arxiv_2512_15383
