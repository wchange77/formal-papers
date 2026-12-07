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

public import Papers.arxiv_2511_02103.Optimization

/-!
# Accelerated Mixed-Integer Program `(MILP-fast)`, Equivalence, and Fast Algorithm

This module formalizes under standard Lean axioms the redundant constraint sets `S₁` and `S₂`, the
active set `S`, the accelerated program `(MILP-fast)`, the exact solution-set equivalence between
`(MILP)` and `(MILP-fast)` (and closed-form order-statistic optimum when `|S₁| ≥ p₁`), the fast
procedure (`oscpFastAlgo`) with global optimality and Borel measurability, and a concrete
non-vacuity benchmark from Boyu Pang and Kostas Margellos, *"Efficient Quantification of
Time-Series Prediction Error: Optimal Selection Conformal Prediction"* (`arXiv:2511.02103`).

## Main declarations

- `Papers.arxiv_2511_02103.redundantSetS1`, `Papers.arxiv_2511_02103.redundantSetS2`,
  `Papers.arxiv_2511_02103.activeSetS`,
  `Papers.arxiv_2511_02103.eq_zero_on_redundantSetS2_of_isMilpOptimal`.
- `Papers.arxiv_2511_02103.IsMilpFastFeasibleOn`, `Papers.arxiv_2511_02103.IsMilpFastFeasible`,
  `Papers.arxiv_2511_02103.IsMilpFastOptimalOn`, `Papers.arxiv_2511_02103.IsMilpFastOptimal`,
  `Papers.arxiv_2511_02103.isMilpFastFeasibleOn_iff_s1MaxLowerBound`.
- `Papers.arxiv_2511_02103.milpFast_optimal_radii_eq_milp_optimal_radii`,
  `Papers.arxiv_2511_02103.milp_optimal_radii_eq_singleton_kthSmallest_of_card_ge`,
  `Papers.arxiv_2511_02103.equivalence_milp_and_milpFast`.
- `Papers.arxiv_2511_02103.oscpFastAlgo`,
  `Papers.arxiv_2511_02103.exists_isMilpOptimal_oscpFastAlgo`,
  `Papers.arxiv_2511_02103.measurable_oscpFastAlgo`,
  `Papers.arxiv_2511_02103.milpFastBench_sets_eq`.

## Source correspondence

- `ArXiv_version.tex` (`arXiv:2511.02103`): Section III-B
  (`\label{subsec: Compute r_t}`, Theorem 3
  `\label{thm: equivalence property for optimization-fast}`), Appendix B, and Appendix C
  (`\label{Appendix: algorithm}`, Algorithm 1 `\label{algo: Faster program for r_t}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_02103

open MeasureTheory

/-! ### Redundant Constraint Sets `S₁`, `S₂` and Active Set `S` -/

/-- First redundant constraint set `S₁ = {i | ∀ t, e i t ≤ e_t^[p₁]}` bounded step-wise by the
`p₁`-th smallest order statistic. -/
noncomputable def redundantSetS1 {n₁ T : ℕ} (p₁ : ℕ) (hp₁ : 1 ≤ p₁) (hpn₁ : p₁ ≤ n₁)
    (e : Fin n₁ → Fin T → ℝ) : Finset (Fin n₁) :=
  @Finset.filter (Fin n₁) (fun i ↦ ∀ t, e i t ≤ kthSmallest p₁ hp₁ hpn₁ (fun j ↦ e j t))
    (Classical.decPred _) Finset.univ
@[simp, grind =] lemma mem_redundantSetS1_iff {n₁ T p₁ : ℕ} {hp₁ : 1 ≤ p₁} {hpn₁ : p₁ ≤ n₁}
    {e : Fin n₁ → Fin T → ℝ} {i : Fin n₁} :
    i ∈ redundantSetS1 p₁ hp₁ hpn₁ e ↔ ∀ t, e i t ≤ kthSmallest p₁ hp₁ hpn₁ (fun j ↦ e j t) := by
  simp [redundantSetS1]

/-- Second redundant constraint set `S₂ = {i | ∀ t, rFeas t < e i t}` strictly exceeding `rFeas`. -/
noncomputable def redundantSetS2 {n₁ T : ℕ} (e : Fin n₁ → Fin T → ℝ)
    (rFeas : Fin T → ℝ) : Finset (Fin n₁) :=
  @Finset.filter (Fin n₁) (fun i ↦ ∀ t : Fin T, rFeas t < e i t) (Classical.decPred _) Finset.univ
@[simp, grind =] lemma mem_redundantSetS2_iff {n₁ T : ℕ} {e : Fin n₁ → Fin T → ℝ}
    {rFeas : Fin T → ℝ} {i : Fin n₁} :
    i ∈ redundantSetS2 e rFeas ↔ ∀ t : Fin T, rFeas t < e i t := by simp [redundantSetS2]

/-- Active index set `S = Finset.univ \ (S₁ ∪ S₂)` retained in `(MILP-fast)`. -/
noncomputable def activeSetS {n₁ T : ℕ} (p₁ : ℕ) (hp₁ : 1 ≤ p₁) (hpn₁ : p₁ ≤ n₁)
    (e : Fin n₁ → Fin T → ℝ) (rFeas : Fin T → ℝ) : Finset (Fin n₁) :=
  Finset.univ \ (redundantSetS1 p₁ hp₁ hpn₁ e ∪ redundantSetS2 e rFeas)
lemma activeSetS_def {n₁ T : ℕ} (p₁ : ℕ) (hp₁ : 1 ≤ p₁) (hpn₁ : p₁ ≤ n₁)
    (e : Fin n₁ → Fin T → ℝ) (rFeas : Fin T → ℝ) : activeSetS p₁ hp₁ hpn₁ e rFeas =
      Finset.univ \ (redundantSetS1 p₁ hp₁ hpn₁ e ∪ redundantSetS2 e rFeas) := by rfl
@[simp, grind =] lemma mem_activeSetS_iff {n₁ T p₁ : ℕ} {hp₁ : 1 ≤ p₁} {hpn₁ : p₁ ≤ n₁}
    {e : Fin n₁ → Fin T → ℝ} {rFeas : Fin T → ℝ} {i : Fin n₁} :
    i ∈ activeSetS p₁ hp₁ hpn₁ e rFeas ↔
      i ∉ redundantSetS1 p₁ hp₁ hpn₁ e ∧ i ∉ redundantSetS2 e rFeas := by simp [activeSetS, not_or]
lemma disjoint_redundantSetS1_activeSetS {n₁ T : ℕ} (p₁ : ℕ) (hp₁ : 1 ≤ p₁) (hpn₁ : p₁ ≤ n₁)
    (e : Fin n₁ → Fin T → ℝ) (rFeas : Fin T → ℝ) :
    Disjoint (redundantSetS1 p₁ hp₁ hpn₁ e) (activeSetS p₁ hp₁ hpn₁ e rFeas) :=
  Finset.disjoint_left.mpr fun _ hi₁ hiS ↦ (mem_activeSetS_iff.mp hiS).1 hi₁

/-- Over `T ≥ 1`, if `rFeas` is `(MILP)`-feasible then `S₁` and `S₂` are disjoint. -/
theorem disjoint_redundantSetS1_redundantSetS2 {n₁ T p₁ : ℕ} [NeZero T] (hp₁ : 1 ≤ p₁)
    (hpn₁ : p₁ ≤ n₁) {e : Fin n₁ → Fin T → ℝ} {rFeas : Fin T → ℝ}
    (hFeas : ∃ bFeas : Fin n₁ → ℝ, IsMilpFeasible e p₁ rFeas bFeas) :
    Disjoint (redundantSetS1 p₁ hp₁ hpn₁ e) (redundantSetS2 e rFeas) := by
  obtain ⟨bFeas, hbFeas⟩ := hFeas; refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
  let t₀ : Fin T := ⟨0, NeZero.pos T⟩
  linarith [kthSmallest_le_of_isMilpFeasible hp₁ hpn₁ hbFeas t₀,
    (mem_redundantSetS1_iff.mp hi₁) t₀, (mem_redundantSetS2_iff.mp hi₂) t₀]

/-- Over `T ≥ 1`, any `(MILP)`-optimal binary vector `bStar` assigns `0` on `redundantSetS2`. -/
theorem eq_zero_on_redundantSetS2_of_isMilpOptimal {n₁ T p₁ : ℕ} [NeZero T]
    {e : Fin n₁ → Fin T → ℝ} {rFeas rStar : Fin T → ℝ} {bStar : Fin n₁ → ℝ}
    (hFeas : ∃ bFeas : Fin n₁ → ℝ, IsMilpFeasible e p₁ rFeas bFeas)
    (hOpt : IsMilpOptimal e p₁ rStar bStar) {i : Fin n₁} (hi : i ∈ redundantSetS2 e rFeas) :
    bStar i = 0 := by
  obtain ⟨bFeas, hbFeas⟩ := hFeas; obtain ⟨hbStarFeas, hleObj⟩ := isMilpOptimal_iff.mp hOpt
  obtain ⟨hconstr, _, hbin⟩ := isMilpFeasible_iff.mp hbStarFeas
  obtain ⟨tHat, htHat⟩ : ∃ tHat : Fin T, rStar tHat ≤ rFeas tHat := by
    by_contra! hgt
    have hle : ∑ t : Fin T, rStar t ≤ ∑ t : Fin T, rFeas t := by
      simpa only [milpObjective_apply] using hleObj rFeas bFeas hbFeas
    linarith [Finset.sum_lt_sum_of_nonempty ⟨⟨0, NeZero.pos T⟩, Finset.mem_univ _⟩ fun t _ ↦ hgt t]
  have hmul := hconstr tHat i
  rcases isBinaryVec_iff.mp hbin i with h0 | h1
  · exact h0
  · rw [h1, one_mul, sub_nonpos] at hmul; linarith [(mem_redundantSetS2_iff.mp hi) tHat]

/-- Over `T ≥ 1`, whenever `rFeas` is `(MILP)`-feasible, `p₁ - |S₁| ≤ |activeSetS|`. -/
lemma sub_card_le_card_activeSetS {n₁ T p₁ : ℕ} [NeZero T] (hp₁ : 1 ≤ p₁) (hpn₁ : p₁ ≤ n₁)
    {e : Fin n₁ → Fin T → ℝ} {rFeas : Fin T → ℝ}
    (hFeas : ∃ bFeas : Fin n₁ → ℝ, IsMilpFeasible e p₁ rFeas bFeas) :
    p₁ - (redundantSetS1 p₁ hp₁ hpn₁ e).card ≤ (activeSetS p₁ hp₁ hpn₁ e rFeas).card := by
  obtain ⟨bFeas, hbFeas⟩ := hFeas; obtain ⟨_, hsum, hbin⟩ := isMilpFeasible_iff.mp hbFeas
  have hsub : supportFinset bFeas \ redundantSetS1 p₁ hp₁ hpn₁ e ⊆
      activeSetS p₁ hp₁ hpn₁ e rFeas := fun i hi ↦
    mem_activeSetS_iff.mpr ⟨(Finset.mem_sdiff.mp hi).2, fun hi₂ ↦ by
      let t₀ : Fin T := ⟨0, NeZero.pos T⟩
      linarith [le_of_isMilpFeasible_of_mem_supportFinset hbFeas (Finset.mem_sdiff.mp hi).1 t₀,
        (mem_redundantSetS2_iff.mp hi₂) t₀]⟩
  calc p₁ - (redundantSetS1 p₁ hp₁ hpn₁ e).card
      = (supportFinset bFeas).card - (redundantSetS1 p₁ hp₁ hpn₁ e).card := by
        rw [card_supportFinset_of_sum_eq hbin hsum]
    _ ≤ (activeSetS p₁ hp₁ hpn₁ e rFeas).card :=
        (Finset.le_card_sdiff _ _).trans (Finset.card_le_card hsub)

/-! ### Reduced `(MILP-fast)` Program and Augmented Binary Lifting -/

/-- Feasibility of `(r, b)` for `(MILP-fast)` parameterized by inactive set `S₁` and active `S`. -/
def IsMilpFastFeasibleOn {n₁ T : ℕ} (e : Fin n₁ → Fin T → ℝ) (S₁ S : Finset (Fin n₁))
    (p₁ : ℕ) (r : Fin T → ℝ) (b : ↥S → ℝ) : Prop :=
  (∀ (t : Fin T) (i : ↥S), b i * (e i.1 t - r t) ≤ 0) ∧ (∀ (t : Fin T), ∀ i ∈ S₁, e i t ≤ r t) ∧
    (∑ i : ↥S, b i = (p₁ : ℝ) - (S₁.card : ℝ)) ∧ (∀ i : ↥S, b i = 0 ∨ b i = 1)
lemma isMilpFastFeasibleOn_def {n₁ T : ℕ} (e : Fin n₁ → Fin T → ℝ) (S₁ S : Finset (Fin n₁))
    (p₁ : ℕ) (r : Fin T → ℝ) (b : ↥S → ℝ) : IsMilpFastFeasibleOn e S₁ S p₁ r b =
      ((∀ t (i : ↥S), b i * (e i.1 t - r t) ≤ 0) ∧ (∀ t, ∀ i ∈ S₁, e i t ≤ r t) ∧
        (∑ i : ↥S, b i = (p₁ : ℝ) - (S₁.card : ℝ)) ∧ (∀ i : ↥S, b i = 0 ∨ b i = 1)) := by rfl
@[simp, grind =] lemma isMilpFastFeasibleOn_iff {n₁ T p₁ : ℕ} {e : Fin n₁ → Fin T → ℝ}
    {S₁ S : Finset (Fin n₁)} {r : Fin T → ℝ} {b : ↥S → ℝ} : IsMilpFastFeasibleOn e S₁ S p₁ r b ↔
      (∀ t (i : ↥S), b i * (e i.1 t - r t) ≤ 0) ∧ (∀ t, ∀ i ∈ S₁, e i t ≤ r t) ∧
        (∑ i : ↥S, b i = (p₁ : ℝ) - (S₁.card : ℝ)) ∧ (∀ i : ↥S, b i = 0 ∨ b i = 1) := by
  exact Iff.rfl

/-- Global optimality of `(r, b)` for `(MILP-fast)` parameterized by `S₁` and `S`. -/
def IsMilpFastOptimalOn {n₁ T : ℕ} (e : Fin n₁ → Fin T → ℝ) (S₁ S : Finset (Fin n₁))
    (p₁ : ℕ) (r : Fin T → ℝ) (b : ↥S → ℝ) : Prop :=
  IsMilpFastFeasibleOn e S₁ S p₁ r b ∧
    ∀ r' b', IsMilpFastFeasibleOn e S₁ S p₁ r' b' → milpObjective r ≤ milpObjective r'
lemma isMilpFastOptimalOn_def {n₁ T : ℕ} (e : Fin n₁ → Fin T → ℝ) (S₁ S : Finset (Fin n₁))
    (p₁ : ℕ) (r : Fin T → ℝ) (b : ↥S → ℝ) : IsMilpFastOptimalOn e S₁ S p₁ r b =
      (IsMilpFastFeasibleOn e S₁ S p₁ r b ∧
        ∀ r' b', IsMilpFastFeasibleOn e S₁ S p₁ r' b' → milpObjective r ≤ milpObjective r') := by
  rfl
@[simp, grind =] lemma isMilpFastOptimalOn_iff {n₁ T p₁ : ℕ} {e : Fin n₁ → Fin T → ℝ}
    {S₁ S : Finset (Fin n₁)} {r : Fin T → ℝ} {b : ↥S → ℝ} : IsMilpFastOptimalOn e S₁ S p₁ r b ↔
      IsMilpFastFeasibleOn e S₁ S p₁ r b ∧
        ∀ r' b', IsMilpFastFeasibleOn e S₁ S p₁ r' b' → milpObjective r ≤ milpObjective r' := by
  exact Iff.rfl

/-- Feasibility for `(MILP-fast)` instantiated on `redundantSetS1` and `activeSetS`. -/
def IsMilpFastFeasible {n₁ T : ℕ} (e : Fin n₁ → Fin T → ℝ) (p₁ : ℕ) (hp₁ : 1 ≤ p₁) (hpn₁ : p₁ ≤ n₁)
    (rFeas r : Fin T → ℝ) (b : ↥(activeSetS p₁ hp₁ hpn₁ e rFeas) → ℝ) : Prop :=
  IsMilpFastFeasibleOn e (redundantSetS1 p₁ hp₁ hpn₁ e) (activeSetS p₁ hp₁ hpn₁ e rFeas) p₁ r b
lemma isMilpFastFeasible_def {n₁ T : ℕ} (e : Fin n₁ → Fin T → ℝ) (p₁ : ℕ) (hp₁ : 1 ≤ p₁)
    (hpn₁ : p₁ ≤ n₁) (rFeas r : Fin T → ℝ) (b : ↥(activeSetS p₁ hp₁ hpn₁ e rFeas) → ℝ) :
    IsMilpFastFeasible e p₁ hp₁ hpn₁ rFeas r b = IsMilpFastFeasibleOn e
      (redundantSetS1 p₁ hp₁ hpn₁ e) (activeSetS p₁ hp₁ hpn₁ e rFeas) p₁ r b := by rfl
@[simp, grind =] lemma isMilpFastFeasible_iff {n₁ T p₁ : ℕ} {e : Fin n₁ → Fin T → ℝ}
    {hp₁ : 1 ≤ p₁} {hpn₁ : p₁ ≤ n₁} {rFeas r : Fin T → ℝ}
    {b : ↥(activeSetS p₁ hp₁ hpn₁ e rFeas) → ℝ} : IsMilpFastFeasible e p₁ hp₁ hpn₁ rFeas r b ↔
      IsMilpFastFeasibleOn e (redundantSetS1 p₁ hp₁ hpn₁ e) (activeSetS p₁ hp₁ hpn₁ e rFeas) p₁ r
        b := by exact Iff.rfl

/-- Global optimality for `(MILP-fast)` instantiated on `redundantSetS1` and `activeSetS`. -/
def IsMilpFastOptimal {n₁ T : ℕ} (e : Fin n₁ → Fin T → ℝ) (p₁ : ℕ) (hp₁ : 1 ≤ p₁) (hpn₁ : p₁ ≤ n₁)
    (rFeas r : Fin T → ℝ) (b : ↥(activeSetS p₁ hp₁ hpn₁ e rFeas) → ℝ) : Prop :=
  IsMilpFastOptimalOn e (redundantSetS1 p₁ hp₁ hpn₁ e) (activeSetS p₁ hp₁ hpn₁ e rFeas) p₁ r b
lemma isMilpFastOptimal_def {n₁ T : ℕ} (e : Fin n₁ → Fin T → ℝ) (p₁ : ℕ) (hp₁ : 1 ≤ p₁)
    (hpn₁ : p₁ ≤ n₁) (rFeas r : Fin T → ℝ) (b : ↥(activeSetS p₁ hp₁ hpn₁ e rFeas) → ℝ) :
    IsMilpFastOptimal e p₁ hp₁ hpn₁ rFeas r b = IsMilpFastOptimalOn e
      (redundantSetS1 p₁ hp₁ hpn₁ e) (activeSetS p₁ hp₁ hpn₁ e rFeas) p₁ r b := by rfl
@[simp, grind =] lemma isMilpFastOptimal_iff {n₁ T p₁ : ℕ} {e : Fin n₁ → Fin T → ℝ}
    {hp₁ : 1 ≤ p₁} {hpn₁ : p₁ ≤ n₁} {rFeas r : Fin T → ℝ}
    {b : ↥(activeSetS p₁ hp₁ hpn₁ e rFeas) → ℝ} : IsMilpFastOptimal e p₁ hp₁ hpn₁ rFeas r b ↔
      IsMilpFastOptimalOn e (redundantSetS1 p₁ hp₁ hpn₁ e) (activeSetS p₁ hp₁ hpn₁ e rFeas) p₁ r
        b := by exact Iff.rfl

/-- Totalized step-wise maximum `max_{i ∈ S₁} e i t`, defaulting to `0` when `S₁ = ∅`. -/
def s1MaxLowerBound {n₁ T : ℕ} (S₁ : Finset (Fin n₁)) (e : Fin n₁ → Fin T → ℝ) (t : Fin T) : ℝ :=
  if h : S₁.Nonempty then S₁.sup' h fun i ↦ e i t else 0
lemma s1MaxLowerBound_le_iff_of_nonempty {n₁ T : ℕ} {S₁ : Finset (Fin n₁)} (h : S₁.Nonempty)
    {e : Fin n₁ → Fin T → ℝ} {r : Fin T → ℝ} {t : Fin T} :
    s1MaxLowerBound S₁ e t ≤ r t ↔ ∀ i ∈ S₁, e i t ≤ r t := by
  simp [s1MaxLowerBound, h, Finset.sup'_le_iff]

/-- For nonnegative residuals `e i t ≥ 0` and `|S₁| < p₁`, `IsMilpFastFeasibleOn` is equivalent to
the scalar `s1MaxLowerBound S₁ e t ≤ r t` formulation even when `S₁ = ∅`. -/
theorem isMilpFastFeasibleOn_iff_s1MaxLowerBound {n₁ T p₁ : ℕ} {e : Fin n₁ → Fin T → ℝ}
    {S₁ S : Finset (Fin n₁)} (he : ∀ i t, 0 ≤ e i t) (hlt : S₁.card < p₁)
    {r : Fin T → ℝ} {b : ↥S → ℝ} : IsMilpFastFeasibleOn e S₁ S p₁ r b ↔
      (∀ t (i : ↥S), b i * (e i.1 t - r t) ≤ 0) ∧ (∀ t, s1MaxLowerBound S₁ e t ≤ r t) ∧
        (∑ i : ↥S, b i = (p₁ : ℝ) - (S₁.card : ℝ)) ∧ (∀ i : ↥S, b i = 0 ∨ b i = 1) := by
  rw [isMilpFastFeasibleOn_iff]; by_cases hne : S₁.Nonempty
  · simp only [s1MaxLowerBound_le_iff_of_nonempty hne]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, true_and, s1MaxLowerBound,
      Finset.not_nonempty_empty, ↓reduceDIte, Finset.card_empty, Nat.cast_zero, sub_zero]
    refine ⟨fun ⟨hc, hsum, hbin⟩ ↦ ⟨hc, fun t ↦ ?_, hsum, hbin⟩,
      fun ⟨hc, _, hsum, hbin⟩ ↦ ⟨hc, hsum, hbin⟩⟩
    obtain ⟨i₀, hi₀⟩ : ∃ i : ↥S, b i = 1 := by
      by_contra! hnot1; have hpos : (0 : ℝ) < ∑ i : ↥S, b i := hsum ▸ Nat.cast_pos.mpr hlt
      simp [fun i ↦ (hbin i).resolve_right (hnot1 i)] at hpos
    have hmul := hc t i₀; rw [hi₀, one_mul, sub_nonpos] at hmul; exact (he i₀.1 t).trans hmul

/-- Augmented binary vector on `Fin n₁` extending `b : ↥S → ℝ` by `1` on `S₁` and `0` elsewhere. -/
def extendFastBinary {n₁ : ℕ} (S₁ S : Finset (Fin n₁)) (b : ↥S → ℝ) : Fin n₁ → ℝ :=
  fun i ↦ if hi : i ∈ S then b ⟨i, hi⟩ else if i ∈ S₁ then 1 else 0

/-- Lifting a feasible solution of `(MILP-fast)` on disjoint `(S₁, S)` to `(MILP)`. -/
theorem isMilpFeasible_extendFastBinary {n₁ T p₁ : ℕ} {e : Fin n₁ → Fin T → ℝ}
    {S₁ S : Finset (Fin n₁)} (hdisj : Disjoint S₁ S) {r : Fin T → ℝ} {b : ↥S → ℝ}
    (hFast : IsMilpFastFeasibleOn e S₁ S p₁ r b) :
    IsMilpFeasible e p₁ r (extendFastBinary S₁ S b) := by
  obtain ⟨hcS, hcS1, hsum, hbin⟩ := isMilpFastFeasibleOn_iff.mp hFast
  refine isMilpFeasible_iff.mpr ⟨fun t i ↦ ?_, ?_, isBinaryVec_iff.mpr fun i ↦ ?_⟩
  · by_cases hiS : i ∈ S
    · simpa only [extendFastBinary, hiS, ↓reduceDIte] using hcS t ⟨i, hiS⟩
    · by_cases hi1 : i ∈ S₁
      · simpa only [extendFastBinary, hiS, ↓reduceDIte, hi1, ↓reduceIte, one_mul, sub_nonpos]
          using hcS1 t i hi1
      · simp [extendFastBinary, hiS, hi1]
  · have hsplit : ∀ i : Fin n₁, extendFastBinary S₁ S b i =
        (if hi : i ∈ S then b ⟨i, hi⟩ else 0) + indicatorBinaryVec S₁ i := fun i ↦ by
      by_cases hiS : i ∈ S <;>
        simp [extendFastBinary, indicatorBinaryVec_apply, hiS, Finset.disjoint_right.mp hdisj]
    simp_rw [hsplit]; rw [Finset.sum_add_distrib, sum_indicatorBinaryVec]
    rw [show (∑ i : Fin n₁, if hi : i ∈ S then b ⟨i, hi⟩ else 0) = ∑ x : ↥S, b x by
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi ↦ by simp [hi]),
        ← Finset.sum_attach S]
      exact Finset.sum_congr rfl fun x _ ↦ by simp [x.2], hsum, sub_add_cancel]
  · by_cases hiS : i ∈ S
    · simpa only [extendFastBinary, hiS, ↓reduceDIte] using hbin ⟨i, hiS⟩
    · by_cases hi1 : i ∈ S₁ <;> simp [extendFastBinary, hiS, hi1]

/-- Reduced binary indicator on `↥S` of a subset `J : Finset (Fin n₁)`. -/
def subIndicatorOn {n₁ : ℕ} (S J : Finset (Fin n₁)) : ↥S → ℝ := fun i ↦ if i.1 ∈ J then 1 else 0
lemma sum_subIndicatorOn_of_subset {n₁ : ℕ} {S J : Finset (Fin n₁)} (hJS : J ⊆ S) :
    ∑ i : ↥S, subIndicatorOn S J i = (J.card : ℝ) := by
  change S.attach.sum (fun i : ↥S ↦ if i.1 ∈ J then (1 : ℝ) else 0) = (J.card : ℝ)
  rw [Finset.sum_attach S (fun i ↦ if i ∈ J then (1 : ℝ) else 0), Finset.sum_boole,
    show S.filter (· ∈ J) = J from Finset.ext fun _ ↦
      ⟨fun h ↦ (Finset.mem_filter.mp h).2, fun h ↦ Finset.mem_filter.mpr ⟨hJS h, h⟩⟩]
lemma isMilpFastFeasibleOn_of_subset {n₁ T p₁ : ℕ} {e : Fin n₁ → Fin T → ℝ}
    {S₁ S J : Finset (Fin n₁)} (hle : S₁.card ≤ p₁) (hJS : J ⊆ S) (hJcard : J.card = p₁ - S₁.card)
    {r : Fin T → ℝ} (hrJ : ∀ i ∈ J, ∀ t : Fin T, e i t ≤ r t)
    (hrS1 : ∀ i ∈ S₁, ∀ t : Fin T, e i t ≤ r t) :
    IsMilpFastFeasibleOn e S₁ S p₁ r (subIndicatorOn S J) := by
  refine isMilpFastFeasibleOn_iff.mpr ⟨fun t i ↦ ?_, fun t i hi ↦ hrS1 i hi t,
    by rw [sum_subIndicatorOn_of_subset hJS, hJcard, Nat.cast_sub hle],
    fun i ↦ by by_cases hiJ : i.1 ∈ J <;> simp [subIndicatorOn, hiJ]⟩
  by_cases hiJ : i.1 ∈ J
  · simpa only [subIndicatorOn, hiJ, ↓reduceIte, one_mul, sub_nonpos] using hrJ i.1 hiJ t
  · simp [subIndicatorOn, hiJ]

/-! ### Exact Equivalence Between `(MILP)` and `(MILP-fast)` -/

/-- When `|S₁| < p₁`, `(MILP-fast)` is feasible given any `(MILP)`-feasible `rFeas` over `T ≥ 1`. -/
theorem exists_isMilpFastFeasible_of_card_lt {n₁ T p₁ : ℕ} [NeZero T] (hp₁ : 1 ≤ p₁)
    (hpn₁ : p₁ ≤ n₁) {e : Fin n₁ → Fin T → ℝ} {rFeas : Fin T → ℝ}
    (hFeas : ∃ bFeas : Fin n₁ → ℝ, IsMilpFeasible e p₁ rFeas bFeas)
    (hlt : (redundantSetS1 p₁ hp₁ hpn₁ e).card < p₁) :
    ∃ r b, IsMilpFastFeasible e p₁ hp₁ hpn₁ rFeas r b := by
  obtain ⟨J, hJS, hJcard⟩ :=
    Finset.exists_subset_card_eq (sub_card_le_card_activeSetS hp₁ hpn₁ hFeas)
  have hne : (redundantSetS1 p₁ hp₁ hpn₁ e ∪ J).Nonempty :=
    Finset.Nonempty.inr (Finset.card_pos.mp (by omega))
  exact ⟨subsetEnvelopeRadii e (redundantSetS1 p₁ hp₁ hpn₁ e ∪ J) hne,
    subIndicatorOn (activeSetS p₁ hp₁ hpn₁ e rFeas) J,
    isMilpFastFeasible_iff.mpr (isMilpFastFeasibleOn_of_subset hlt.le hJS hJcard
      (fun i hi t ↦ le_subsetEnvelopeRadii e hne (Finset.mem_union_right _ hi) t)
      (fun i hi t ↦ le_subsetEnvelopeRadii e hne (Finset.mem_union_left _ hi) t))⟩

/-- Forward direction (`|S₁| < p₁`): every `(MILP)`-optimal `rStar` is `(MILP-fast)`-optimal. -/
theorem exists_isMilpFastOptimal_of_isMilpOptimal {n₁ T p₁ : ℕ} [NeZero T] (hp₁ : 1 ≤ p₁)
    (hpn₁ : p₁ ≤ n₁) {e : Fin n₁ → Fin T → ℝ} {rFeas rStar : Fin T → ℝ} {bStar : Fin n₁ → ℝ}
    (hFeas : ∃ bFeas : Fin n₁ → ℝ, IsMilpFeasible e p₁ rFeas bFeas)
    (hlt : (redundantSetS1 p₁ hp₁ hpn₁ e).card < p₁) (hOpt : IsMilpOptimal e p₁ rStar bStar) :
    ∃ b', IsMilpFastOptimal e p₁ hp₁ hpn₁ rFeas rStar b' := by
  obtain ⟨hbStarFeas, hOptLe⟩ := isMilpOptimal_iff.mp hOpt
  obtain ⟨_, hsumStar, hbinStar⟩ := isMilpFeasible_iff.mp hbStarFeas
  let S₁ := redundantSetS1 p₁ hp₁ hpn₁ e; let S := activeSetS p₁ hp₁ hpn₁ e rFeas
  have hIsubS : supportFinset bStar \ S₁ ⊆ S := fun i hi ↦ by
    obtain ⟨hiI, hiNotS1⟩ := Finset.mem_sdiff.mp hi
    refine mem_activeSetS_iff.mpr ⟨hiNotS1, fun hiS2 ↦ ?_⟩
    linarith [eq_zero_on_redundantSetS2_of_isMilpOptimal hFeas hOpt hiS2,
      mem_supportFinset_iff.mp hiI]
  have hle_sdiff : p₁ - S₁.card ≤ (supportFinset bStar \ S₁).card := by
    simpa only [card_supportFinset_of_sum_eq hbinStar hsumStar] using
      Finset.le_card_sdiff S₁ (supportFinset bStar)
  obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq hle_sdiff
  exact ⟨subIndicatorOn S J, isMilpFastOptimal_iff.mpr (isMilpFastOptimalOn_iff.mpr
    ⟨isMilpFastFeasibleOn_of_subset hlt.le (hJsub.trans hIsubS) hJcard
      (fun i hi t ↦ le_of_isMilpFeasible_of_mem_supportFinset hbStarFeas
        (Finset.mem_sdiff.mp (hJsub hi)).1 t)
      (fun i hi t ↦ ((mem_redundantSetS1_iff.mp hi) t).trans
        (kthSmallest_le_of_isMilpFeasible hp₁ hpn₁ hbStarFeas t)),
      fun r' b'' hFast' ↦ hOptLe r' (extendFastBinary S₁ S b'')
        (isMilpFeasible_extendFastBinary (disjoint_redundantSetS1_activeSetS p₁ hp₁ hpn₁ e rFeas)
          hFast')⟩)⟩

/-- Backward direction (`|S₁| < p₁`): every `(MILP-fast)`-optimal `rStar` is `(MILP)`-optimal. -/
theorem exists_isMilpOptimal_of_isMilpFastOptimal {n₁ T p₁ : ℕ} [NeZero T] (hp₁ : 1 ≤ p₁)
    (hpn₁ : p₁ ≤ n₁) {e : Fin n₁ → Fin T → ℝ} {rFeas rStar : Fin T → ℝ}
    {bStar : ↥(activeSetS p₁ hp₁ hpn₁ e rFeas) → ℝ}
    (hFeas : ∃ bFeas : Fin n₁ → ℝ, IsMilpFeasible e p₁ rFeas bFeas)
    (hlt : (redundantSetS1 p₁ hp₁ hpn₁ e).card < p₁)
    (hFastOpt : IsMilpFastOptimal e p₁ hp₁ hpn₁ rFeas rStar bStar) :
    ∃ b' : Fin n₁ → ℝ, IsMilpOptimal e p₁ rStar b' := by
  obtain ⟨hFastFeas, hFastLe⟩ := isMilpFastOptimalOn_iff.mp (isMilpFastOptimal_iff.mp hFastOpt)
  obtain ⟨rCan, bCan, hCanOpt⟩ := exists_isMilpOptimal p₁ hp₁ hpn₁ e
  obtain ⟨bCanFast, hCanFastOpt⟩ :=
    exists_isMilpFastOptimal_of_isMilpOptimal hp₁ hpn₁ hFeas hlt hCanOpt
  have hCanFastFeas := (isMilpFastOptimalOn_iff.mp (isMilpFastOptimal_iff.mp hCanFastOpt)).1
  exact ⟨extendFastBinary (redundantSetS1 p₁ hp₁ hpn₁ e) (activeSetS p₁ hp₁ hpn₁ e rFeas) bStar,
    isMilpOptimal_iff.mpr
      ⟨isMilpFeasible_extendFastBinary (disjoint_redundantSetS1_activeSetS p₁ hp₁ hpn₁ e rFeas)
        hFastFeas, fun r' b'' hFeas' ↦ (hFastLe rCan bCanFast hCanFastFeas).trans
        ((isMilpOptimal_iff.mp hCanOpt).2 r' b'' hFeas')⟩⟩

/-- When `|S₁| < p₁`, the `(MILP-fast)`-optimal and `(MILP)`-optimal radius sets coincide. -/
theorem milpFast_optimal_radii_eq_milp_optimal_radii {n₁ T p₁ : ℕ} [NeZero T] (hp₁ : 1 ≤ p₁)
    (hpn₁ : p₁ ≤ n₁) {e : Fin n₁ → Fin T → ℝ} {rFeas : Fin T → ℝ}
    (hFeas : ∃ bFeas : Fin n₁ → ℝ, IsMilpFeasible e p₁ rFeas bFeas)
    (hlt : (redundantSetS1 p₁ hp₁ hpn₁ e).card < p₁) :
    {r : Fin T → ℝ | ∃ b, IsMilpFastOptimal e p₁ hp₁ hpn₁ rFeas r b} =
      {r : Fin T → ℝ | ∃ b, IsMilpOptimal e p₁ r b} := by
  ext r; simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, hb⟩ ↦ exists_isMilpOptimal_of_isMilpFastOptimal hp₁ hpn₁ hFeas hlt hb,
    fun ⟨_, hb⟩ ↦ exists_isMilpFastOptimal_of_isMilpOptimal hp₁ hpn₁ hFeas hlt hb⟩

/-- When `|S₁| ≥ p₁`, the step-wise `p₁`-th smallest order statistic is `(MILP)`-optimal. -/
theorem isMilpOptimal_kthSmallest_of_card_ge {n₁ T p₁ : ℕ} (hp₁ : 1 ≤ p₁) (hpn₁ : p₁ ≤ n₁)
    {e : Fin n₁ → Fin T → ℝ} (hge : p₁ ≤ (redundantSetS1 p₁ hp₁ hpn₁ e).card) :
    ∃ b : Fin n₁ → ℝ,
      IsMilpOptimal e p₁ (fun t ↦ kthSmallest p₁ hp₁ hpn₁ (fun i ↦ e i t)) b := by
  obtain ⟨I, hIS1, hIcard⟩ := Finset.exists_subset_card_eq hge
  refine ⟨indicatorBinaryVec I, isMilpOptimal_iff.mpr ⟨isMilpFeasible_iff.mpr
    ⟨fun t i ↦ ?_, by simp [hIcard], isBinaryVec_indicatorBinaryVec I⟩, fun r' b' hFeas' ↦ ?_⟩⟩
  · by_cases hi : i ∈ I
    · simpa only [indicatorBinaryVec_apply, hi, ↓reduceIte, one_mul, sub_nonpos]
        using (mem_redundantSetS1_iff.mp (hIS1 hi)) t
    · simp [hi]
  · rw [milpObjective_apply, milpObjective_apply]
    exact Finset.sum_le_sum fun t _ ↦ kthSmallest_le_of_isMilpFeasible hp₁ hpn₁ hFeas' t

/-- When `|S₁| ≥ p₁`, the step-wise `p₁`-th smallest order statistic is the unique `(MILP)`-optimal
radius vector. -/
theorem milp_optimal_radii_eq_singleton_kthSmallest_of_card_ge {n₁ T p₁ : ℕ} (hp₁ : 1 ≤ p₁)
    (hpn₁ : p₁ ≤ n₁) {e : Fin n₁ → Fin T → ℝ} (hge : p₁ ≤ (redundantSetS1 p₁ hp₁ hpn₁ e).card) :
    {r : Fin T → ℝ | ∃ b, IsMilpOptimal e p₁ r b} =
      {fun t ↦ kthSmallest p₁ hp₁ hpn₁ (fun i ↦ e i t)} := by
  let rq : Fin T → ℝ := fun t ↦ kthSmallest p₁ hp₁ hpn₁ (fun i ↦ e i t)
  obtain ⟨bq, hqOpt⟩ := isMilpOptimal_kthSmallest_of_card_ge hp₁ hpn₁ hge
  ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, hrOpt⟩ ↦ ?_, fun hr ↦ hr ▸ ⟨bq, hqOpt⟩⟩
  obtain ⟨hrFeas, hrLe⟩ := isMilpOptimal_iff.mp hrOpt
  have hpt : ∀ t : Fin T, rq t ≤ r t := kthSmallest_le_of_isMilpFeasible hp₁ hpn₁ hrFeas
  have hrle_sum : ∑ t : Fin T, r t ≤ ∑ t : Fin T, rq t := by
    simpa only [milpObjective_apply] using hrLe rq bq (isMilpOptimal_iff.mp hqOpt).1
  have heq_all := (Finset.sum_eq_sum_iff_of_le fun t _ ↦ hpt t).mp
    (le_antisymm (Finset.sum_le_sum fun t _ ↦ hpt t) hrle_sum)
  ext t; exact (heq_all t (Finset.mem_univ t)).symm

/-- Unified equivalence between `(MILP)` and `(MILP-fast)` for `|S₁| < p₁` and `|S₁| ≥ p₁`. -/
theorem equivalence_milp_and_milpFast {n₁ T p₁ : ℕ} [NeZero T] (hp₁ : 1 ≤ p₁) (hpn₁ : p₁ ≤ n₁)
    {e : Fin n₁ → Fin T → ℝ} {rFeas : Fin T → ℝ}
    (hFeas : ∃ bFeas : Fin n₁ → ℝ, IsMilpFeasible e p₁ rFeas bFeas) :
    ((redundantSetS1 p₁ hp₁ hpn₁ e).card < p₁ →
        (∃ r b, IsMilpFastFeasible e p₁ hp₁ hpn₁ rFeas r b) ∧
          {r : Fin T → ℝ | ∃ b, IsMilpFastOptimal e p₁ hp₁ hpn₁ rFeas r b} =
            {r : Fin T → ℝ | ∃ b, IsMilpOptimal e p₁ r b}) ∧
      (p₁ ≤ (redundantSetS1 p₁ hp₁ hpn₁ e).card →
        {r : Fin T → ℝ | ∃ b, IsMilpOptimal e p₁ r b} =
          {fun t ↦ kthSmallest p₁ hp₁ hpn₁ (fun i ↦ e i t)}) :=
  ⟨fun hlt ↦ ⟨exists_isMilpFastFeasible_of_card_lt hp₁ hpn₁ hFeas hlt,
      milpFast_optimal_radii_eq_milp_optimal_radii hp₁ hpn₁ hFeas hlt⟩,
    milp_optimal_radii_eq_singleton_kthSmallest_of_card_ge hp₁ hpn₁⟩

/-! ### Deterministic `(MILP-fast)` Solver and Fast Algorithm -/

private lemma measurable_of_finite_fibers {X Y F : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [Finite F] {g : X → F} {H : F → X → Y}
    (hg : ∀ c : F, MeasurableSet {x : X | g x = c}) (hH : ∀ c : F, Measurable (H c)) :
    Measurable fun x ↦ H (g x) x := by
  have _ : Countable F := Finite.to_countable; intro s hs
  rw [show (fun x ↦ H (g x) x) ⁻¹' s = ⋃ c : F, ({x : X | g x = c} ∩ H c ⁻¹' s) by
    ext x; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun hx ↦ ⟨g x, rfl, hx⟩, fun ⟨c, hc, hx⟩ ↦ hc.symm ▸ hx⟩]
  exact MeasurableSet.iUnion fun c ↦ (hg c).inter (hH c hs)

private def subfinsetsOfCardList {n : ℕ} (S : Finset (Fin n)) (k : ℕ) : List (Finset (Fin n)) :=
  ((List.finRange n).sublists.map List.toFinset).filter fun J ↦ J.card = k ∧ J ⊆ S
private lemma mem_subfinsetsOfCardList_iff {n k : ℕ} {S J : Finset (Fin n)} :
    J ∈ subfinsetsOfCardList S k ↔ J.card = k ∧ J ⊆ S := by
  simp only [subfinsetsOfCardList, List.mem_filter, List.mem_map, List.mem_sublists,
    decide_eq_true_eq]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨(List.finRange n).filter (· ∈ J), List.filter_sublist,
    by ext x; simp⟩, h⟩⟩

/-- Deterministic Borel-measurable solver for `(MILP-fast)` on subsets `(S₁, S)`, selecting the
`(p₁ - |S₁|)`-element subset `J ⊆ S` whose envelope on `S₁ ∪ J` minimizes `milpObjective`. -/
noncomputable def canonicalMilpFastRadiiOn {n₁ T : ℕ}
    (S₁ S : Finset (Fin n₁)) (p₁ : ℕ) (e : Fin n₁ → Fin T → ℝ) : Fin T → ℝ :=
  match (subfinsetsOfCardList S (p₁ - S₁.card)).map (S₁ ∪ ·) with
  | [] => 0
  | U₀ :: Us =>
      let U := selectMinEnvelopeSubset e U₀ Us
      if hU : U.Nonempty then subsetEnvelopeRadii e U hU else 0

@[fun_prop] lemma measurable_canonicalMilpFastRadiiOn {n₁ T : ℕ} (S₁ S : Finset (Fin n₁)) (p₁ : ℕ) :
    Measurable (canonicalMilpFastRadiiOn (T := T) S₁ S p₁) := by
  have heq : canonicalMilpFastRadiiOn (T := T) S₁ S p₁ = fun e ↦
      match (subfinsetsOfCardList S (p₁ - S₁.card)).map (S₁ ∪ ·) with
      | [] => 0
      | U₀ :: Us => if hU : (selectMinEnvelopeSubset e U₀ Us).Nonempty then
          subsetEnvelopeRadii e (selectMinEnvelopeSubset e U₀ Us) hU else 0 := rfl
  rw [heq]; cases (subfinsetsOfCardList S (p₁ - S₁.card)).map (S₁ ∪ ·) with
  | nil => exact measurable_const
  | cons U₀ Us =>
      let H : Finset (Fin n₁) → (Fin n₁ → Fin T → ℝ) → (Fin T → ℝ) :=
        fun c e ↦ if hc : c.Nonempty then subsetEnvelopeRadii e c hc else 0
      have hH : ∀ c : Finset (Fin n₁), Measurable (H c) := fun c ↦ by
        by_cases hc : c.Nonempty <;> simp only [H, hc, ↓reduceDIte] <;>
          [exact measurable_subsetEnvelopeRadii c hc; exact measurable_const]
      exact measurable_of_finite_fibers (measurableSet_selectMinEnvelopeSubset_eq U₀ Us) hH

/-- Global optimality of `canonicalMilpFastRadiiOn` for `IsMilpFastOptimalOn` whenever `1 ≤ p₁`,
`Disjoint S₁ S`, `|S₁| ≤ p₁`, and `p₁ - |S₁| ≤ |S|`. -/
theorem exists_isMilpFastOptimalOn_canonicalMilpFastRadiiOn {n₁ T p₁ : ℕ} (hp₁ : 1 ≤ p₁)
    {S₁ S : Finset (Fin n₁)} (hdisj : Disjoint S₁ S) (hle : S₁.card ≤ p₁)
    (hcardS : p₁ - S₁.card ≤ S.card) (e : Fin n₁ → Fin T → ℝ) :
    ∃ b : ↥S → ℝ, IsMilpFastOptimalOn e S₁ S p₁ (canonicalMilpFastRadiiOn S₁ S p₁ e) b := by
  obtain ⟨J₀, hJ₀S, hJ₀card⟩ := Finset.exists_subset_card_eq hcardS
  have hJ₀mem : S₁ ∪ J₀ ∈ (subfinsetsOfCardList S (p₁ - S₁.card)).map (S₁ ∪ ·) :=
    List.mem_map.mpr ⟨J₀, mem_subfinsetsOfCardList_iff.mpr ⟨hJ₀card, hJ₀S⟩, rfl⟩
  cases hlist : (subfinsetsOfCardList S (p₁ - S₁.card)).map (S₁ ∪ ·) with
  | nil => rw [hlist] at hJ₀mem; cases hJ₀mem
  | cons U₀ Us =>
      obtain ⟨J, hJmem, hUJ⟩ := List.mem_map.mp (hlist ▸ selectMinEnvelopeSubset_mem e U₀ Us)
      obtain ⟨hJcard, hJS⟩ := mem_subfinsetsOfCardList_iff.mp hJmem
      have hdijJ := hdisj.mono_right hJS
      have hUne : (selectMinEnvelopeSubset e U₀ Us).Nonempty := by
        rw [← hUJ, ← Finset.card_pos, Finset.card_union_of_disjoint hdijJ, hJcard]; omega
      rw [show canonicalMilpFastRadiiOn S₁ S p₁ e =
          subsetEnvelopeRadii e (selectMinEnvelopeSubset e U₀ Us) hUne by
        simp [canonicalMilpFastRadiiOn, hlist, hUne]]
      refine ⟨subIndicatorOn S J, isMilpFastOptimalOn_iff.mpr
        ⟨isMilpFastFeasibleOn_of_subset hle hJS hJcard
          (fun i hi t ↦ le_subsetEnvelopeRadii e hUne (hUJ ▸ Finset.mem_union_right S₁ hi) t)
          (fun i hi t ↦ le_subsetEnvelopeRadii e hUne (hUJ ▸ Finset.mem_union_left J hi) t),
        fun r' b' hFast' ↦ ?_⟩⟩
      obtain ⟨hcS', hcS1', hsum', hbin'⟩ := isMilpFastFeasibleOn_iff.mp hFast'
      let F : Finset ↥S := @Finset.filter ↥S (fun i ↦ b' i = 1) (Classical.decPred _) Finset.univ
      let J' : Finset (Fin n₁) := F.map ⟨Subtype.val, Subtype.val_injective⟩
      have hJ'S : J' ⊆ S := fun x hx ↦ by obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp hx; exact y.2
      have hsumF : ∑ i : ↥S, b' i = (J'.card : ℝ) := by
        have hb_eq : ∀ i : ↥S, b' i = if i ∈ F then 1 else 0 := fun i ↦ by
          rcases hbin' i with h0 | h1 <;> [simp [F, h0]; simp [F, h1]]
        simp_rw [hb_eq]; rw [Finset.sum_boole, Finset.filter_univ_mem]; simp [J']
      have hJ'card : J'.card = p₁ - S₁.card :=
        Nat.cast_injective (R := ℝ) (by rw [← hsumF, hsum', Nat.cast_sub hle])
      have hU'mem : S₁ ∪ J' ∈ U₀ :: Us :=
        hlist ▸ List.mem_map.mpr ⟨J', mem_subfinsetsOfCardList_iff.mpr ⟨hJ'card, hJ'S⟩, rfl⟩
      have hdijJ' := hdisj.mono_right hJ'S
      have hU'ne : (S₁ ∪ J').Nonempty := by
        rw [← Finset.card_pos, Finset.card_union_of_disjoint hdijJ', hJ'card]; omega
      have hmin := envelopeObjective_selectMinEnvelopeSubset_le e U₀ Us (S₁ ∪ J') hU'mem
      rw [envelopeObjective_of_nonempty e hUne, envelopeObjective_of_nonempty e hU'ne] at hmin
      refine hmin.trans ?_; rw [milpObjective_apply, milpObjective_apply]
      refine Finset.sum_le_sum fun t _ ↦ ?_; rw [subsetEnvelopeRadii_apply, Finset.sup'_le_iff]
      intro x hx; rcases Finset.mem_union.mp hx with hx1 | hxJ'
      · exact hcS1' t x hx1
      · obtain ⟨y, hyF, rfl⟩ := Finset.mem_map.mp hxJ'
        have hmul := hcS' t y; rw [(Finset.mem_filter.mp hyF).2, one_mul, sub_nonpos] at hmul
        exact hmul

/-- Single iteration of the set-identification loop in the fast radius-computation algorithm. -/
noncomputable def algo1Step {n₁ T : ℕ} (p₁ : ℕ) (hp₁ : 1 ≤ p₁) (hpn₁ : p₁ ≤ n₁)
    (e : Fin n₁ → Fin T → ℝ) (i : Fin n₁) (st : Finset (Fin n₁) × Finset (Fin n₁) × Bool) :
    Finset (Fin n₁) × Finset (Fin n₁) × Bool :=
  if st.2.2 then st else if st.1.card = p₁ then (st.1, st.2.1, true)
  else if i ∈ redundantSetS1 p₁ hp₁ hpn₁ e then (insert i st.1, st.2.1, false)
  else if i ∈ redundantSetS2 e (heuristicFeasRadii p₁ hp₁ hpn₁ e) then
    (st.1, insert i st.2.1, false) else st
private noncomputable def algo1Loop {n₁ T : ℕ} (p₁ : ℕ) (hp₁ : 1 ≤ p₁) (hpn₁ : p₁ ≤ n₁)
    (e : Fin n₁ → Fin T → ℝ) : (k : ℕ) → k ≤ n₁ → Finset (Fin n₁) × Finset (Fin n₁) × Bool
  | 0, _ => (∅, ∅, false)
  | k + 1, hk =>
      algo1Step p₁ hp₁ hpn₁ e ⟨k, hk⟩ (algo1Loop p₁ hp₁ hpn₁ e k (Nat.le_of_succ_le hk))
/-- Complete constraint-screening scan over `i = 0, …, n₁ - 1`. -/
noncomputable def algo1Scan {n₁ T : ℕ} (p₁ : ℕ) (hp₁ : 1 ≤ p₁) (hpn₁ : p₁ ≤ n₁)
    (e : Fin n₁ → Fin T → ℝ) : Finset (Fin n₁) × Finset (Fin n₁) × Bool :=
  algo1Loop p₁ hp₁ hpn₁ e n₁ le_rfl
private lemma filter_lt_succ_eq {n₁ k : ℕ} (hk : k + 1 ≤ n₁) (A : Finset (Fin n₁)) :
    A.filter (fun j : Fin n₁ ↦ j.val < k + 1) =
      if (⟨k, hk⟩ : Fin n₁) ∈ A then insert ⟨k, hk⟩ (A.filter fun j ↦ j.val < k)
      else A.filter fun j ↦ j.val < k := by
  ext j; by_cases hjk : j = ⟨k, hk⟩
  · subst hjk; by_cases hmem : (⟨k, hk⟩ : Fin n₁) ∈ A <;> simp [hmem]
  · have hne : j.val ≠ k := fun heq ↦ hjk (Fin.ext heq)
    by_cases hmem : (⟨k, hk⟩ : Fin n₁) ∈ A <;> simp [hmem, hjk] <;> omega
private def Algo1Inv {n₁ T : ℕ} (p₁ : ℕ) (hp₁ : 1 ≤ p₁) (hpn₁ : p₁ ≤ n₁)
    (e : Fin n₁ → Fin T → ℝ) (k : ℕ) (st : Finset (Fin n₁) × Finset (Fin n₁) × Bool) : Prop :=
  (st.1 ⊆ redundantSetS1 p₁ hp₁ hpn₁ e ∧ st.1.card ≤ p₁) ∧ (st.2.2 = true → st.1.card = p₁) ∧
    (st.2.2 = false → st.1 = (redundantSetS1 p₁ hp₁ hpn₁ e).filter (fun j ↦ j.val < k) ∧
      st.2.1 = (redundantSetS2 e (heuristicFeasRadii p₁ hp₁ hpn₁ e) \
        redundantSetS1 p₁ hp₁ hpn₁ e).filter (fun j ↦ j.val < k))

private lemma algo1Loop_spec {n₁ T : ℕ} (p₁ : ℕ) (hp₁ : 1 ≤ p₁) (hpn₁ : p₁ ≤ n₁)
    (e : Fin n₁ → Fin T → ℝ) (k : ℕ) (hk : k ≤ n₁) :
    Algo1Inv p₁ hp₁ hpn₁ e k (algo1Loop p₁ hp₁ hpn₁ e k hk) := by
  induction k with
  | zero => simp [Algo1Inv, algo1Loop]
  | succ k ih =>
      have hprev := ih (Nat.le_of_succ_le hk); dsimp only [algo1Loop]
      rcases hloop : algo1Loop p₁ hp₁ hpn₁ e k (Nat.le_of_succ_le hk) with ⟨A, B, _ | _⟩
      · rw [hloop] at hprev; dsimp only [Algo1Inv] at hprev
        obtain ⟨⟨hsub1, hle⟩, _, hfull⟩ := hprev; obtain ⟨hA, hB⟩ := hfull rfl
        by_cases hcard : A.card = p₁
        · dsimp only [algo1Step]; simp only [Bool.false_eq_true, ↓reduceIte, hcard]
          exact ⟨⟨hsub1, hle⟩, fun _ ↦ hcard, Bool.noConfusion⟩
        · dsimp only [algo1Step]; simp only [Bool.false_eq_true, ↓reduceIte, hcard]
          let S₁ := redundantSetS1 p₁ hp₁ hpn₁ e
          let S₂ := redundantSetS2 e (heuristicFeasRadii p₁ hp₁ hpn₁ e)
          by_cases hi1 : (⟨k, hk⟩ : Fin n₁) ∈ S₁
          · simp only [S₁, hi1, ↓reduceIte]
            have hcard_ins := Finset.card_insert_of_notMem (by rw [hA]; simp : ⟨k, hk⟩ ∉ A)
            have hn2 : (⟨k, hk⟩ : Fin n₁) ∉ S₂ \ S₁ := fun h ↦ (Finset.mem_sdiff.mp h).2 hi1
            exact ⟨⟨Finset.insert_subset hi1 hsub1, by dsimp only; omega⟩, Bool.noConfusion,
              fun _ ↦ ⟨by simp only [filter_lt_succ_eq hk, S₁, hi1, ↓reduceIte, hA],
                by simp only [filter_lt_succ_eq hk, S₁, S₂, hn2, ↓reduceIte, hB]⟩⟩
          · by_cases hi2 : (⟨k, hk⟩ : Fin n₁) ∈ S₂
            · simp only [S₁, S₂, hi1, hi2, ↓reduceIte]
              have hs : (⟨k, hk⟩ : Fin n₁) ∈ S₂ \ S₁ := Finset.mem_sdiff.mpr ⟨hi2, hi1⟩
              exact ⟨⟨hsub1, hle⟩, Bool.noConfusion,
                fun _ ↦ ⟨by simp only [filter_lt_succ_eq hk, S₁, hi1, ↓reduceIte, hA],
                  by simp only [filter_lt_succ_eq hk, S₁, S₂, hs, ↓reduceIte, hB]⟩⟩
            · simp only [S₁, S₂, hi1, hi2, ↓reduceIte]
              have hn2 : (⟨k, hk⟩ : Fin n₁) ∉ S₂ \ S₁ := fun h ↦ hi2 (Finset.mem_sdiff.mp h).1
              exact ⟨⟨hsub1, hle⟩, Bool.noConfusion,
                fun _ ↦ ⟨by simp only [filter_lt_succ_eq hk, S₁, hi1, ↓reduceIte, hA],
                  by simp only [filter_lt_succ_eq hk, S₁, S₂, hn2, ↓reduceIte, hB]⟩⟩
      · rw [hloop] at hprev; exact ⟨hprev.1, hprev.2.1, Bool.noConfusion⟩

/-- Fast optimal parameter computation procedure: runs the `TotalRes` heuristic and `algo1Scan`,
returning the order-statistic vector on early exit and solving `(MILP-fast)` otherwise. -/
noncomputable def oscpFastAlgo {n₁ T : ℕ} (p₁ : ℕ) (hp₁ : 1 ≤ p₁) (hpn₁ : p₁ ≤ n₁)
    (e : Fin n₁ → Fin T → ℝ) : Fin T → ℝ :=
  let scan := algo1Scan p₁ hp₁ hpn₁ e
  if scan.2.2 then fun t ↦ kthSmallest p₁ hp₁ hpn₁ (fun i ↦ e i t)
  else canonicalMilpFastRadiiOn scan.1 (Finset.univ \ (scan.1 ∪ scan.2.1)) p₁ e

/-- Over `T ≥ 1` with `1 ≤ p₁ ≤ n₁`, `oscpFastAlgo` returns a globally `(MILP)`-optimal radius
vector. -/
theorem exists_isMilpOptimal_oscpFastAlgo {n₁ T : ℕ} [NeZero T]
    (p₁ : ℕ) (hp₁ : 1 ≤ p₁) (hpn₁ : p₁ ≤ n₁) (e : Fin n₁ → Fin T → ℝ) :
    ∃ b : Fin n₁ → ℝ, IsMilpOptimal e p₁ (oscpFastAlgo p₁ hp₁ hpn₁ e) b := by
  obtain ⟨⟨hsub1, hle⟩, hexit, hfull⟩ := algo1Loop_spec p₁ hp₁ hpn₁ e n₁ le_rfl
  let st := algo1Scan p₁ hp₁ hpn₁ e
  change st.1 ⊆ _ at hsub1; change st.1.card ≤ p₁ at hle
  change st.2.2 = true → st.1.card = p₁ at hexit
  let rFeas := heuristicFeasRadii p₁ hp₁ hpn₁ e
  have hFeas : ∃ bFeas, IsMilpFeasible e p₁ rFeas bFeas :=
    ⟨heuristicFeasBinary p₁ hpn₁ e, isMilpFeasible_heuristicFeasRadii p₁ hp₁ hpn₁ e⟩
  simp only [oscpFastAlgo]; by_cases hb : st.2.2 = true
  · simp only [st, hb, ↓reduceIte]
    exact isMilpOptimal_kthSmallest_of_card_ge hp₁ hpn₁
      ((hexit hb).symm.le.trans (Finset.card_le_card hsub1))
  · have hbf : st.2.2 = false := Bool.eq_false_iff.mpr hb
    simp only [st, hbf, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hst1_f, hst2_f⟩ := hfull hbf
    have hst1 : st.1 = redundantSetS1 p₁ hp₁ hpn₁ e := by ext j; simp [st, algo1Scan, hst1_f]
    have hst_union : st.1 ∪ st.2.1 = redundantSetS1 p₁ hp₁ hpn₁ e ∪ redundantSetS2 e rFeas := by
      have hst2 : st.2.1 = redundantSetS2 e rFeas \ redundantSetS1 p₁ hp₁ hpn₁ e := by
        ext j; simp [st, algo1Scan, rFeas, hst2_f]
      rw [hst1, hst2, Finset.union_sdiff_self_eq_union]
    let S_out := Finset.univ \ (st.1 ∪ st.2.1)
    have hS_out : S_out = activeSetS p₁ hp₁ hpn₁ e rFeas := by rw [activeSetS_def, ← hst_union]
    have hdisj_out : Disjoint st.1 S_out := by
      rw [hst1, hS_out]; exact disjoint_redundantSetS1_activeSetS p₁ hp₁ hpn₁ e rFeas
    rcases Nat.eq_or_lt_of_le hle with heq_p1 | hlt_p1
    · obtain ⟨bFast, hFastOpt⟩ := exists_isMilpFastOptimalOn_canonicalMilpFastRadiiOn hp₁
        hdisj_out hle (by simp [heq_p1] : p₁ - st.1.card ≤ S_out.card) e
      obtain ⟨hFastFeas, hFastLe⟩ := isMilpFastOptimalOn_iff.mp hFastOpt
      let rq : Fin T → ℝ := fun t ↦ kthSmallest p₁ hp₁ hpn₁ (fun i ↦ e i t)
      have hrq_fast : IsMilpFastFeasibleOn e st.1 S_out p₁ rq (fun _ ↦ 0) :=
        isMilpFastFeasibleOn_iff.mpr ⟨by simp,
          fun t i hi ↦ (mem_redundantSetS1_iff.mp (hsub1 hi)) t,
          by simp [heq_p1], fun _ ↦ Or.inl rfl⟩
      refine ⟨extendFastBinary st.1 S_out bFast, isMilpOptimal_iff.mpr
        ⟨isMilpFeasible_extendFastBinary hdisj_out hFastFeas, fun r' b' hFeas' ↦ ?_⟩⟩
      refine (hFastLe rq (fun _ ↦ 0) hrq_fast).trans ?_
      rw [milpObjective_apply, milpObjective_apply]
      exact Finset.sum_le_sum fun t _ ↦ kthSmallest_le_of_isMilpFeasible hp₁ hpn₁ hFeas' t
    · have hlt_S1 : (redundantSetS1 p₁ hp₁ hpn₁ e).card < p₁ := hst1 ▸ hlt_p1
      change ∃ b, IsMilpOptimal e p₁ (canonicalMilpFastRadiiOn st.1 S_out p₁ e) b
      rw [hst1, hS_out]
      obtain ⟨bFast, hFastOpt⟩ := exists_isMilpFastOptimalOn_canonicalMilpFastRadiiOn hp₁
        (disjoint_redundantSetS1_activeSetS p₁ hp₁ hpn₁ e rFeas) hlt_S1.le
        (sub_card_le_card_activeSetS hp₁ hpn₁ hFeas) e
      exact exists_isMilpOptimal_of_isMilpFastOptimal hp₁ hpn₁ hFeas hlt_S1
        (isMilpFastOptimal_iff.mpr hFastOpt)

private lemma measurableSet_ite_eq {X α : Type*} [MeasurableSpace X] {P : X → Prop}
    [DecidablePred P] {f g : X → α} {c : α} (hP : MeasurableSet {x | P x})
    (hf : MeasurableSet {x | f x = c}) (hg : MeasurableSet {x | g x = c}) :
    MeasurableSet {x | (if P x then f x else g x) = c} := by
  convert (hP.inter hf).union (hP.compl.inter hg) using 1; ext x; by_cases hx : P x <;> simp [hx]
private lemma measurableSet_algo1Step_eq {n₁ T : ℕ} (p₁ : ℕ) (hp₁ : 1 ≤ p₁) (hpn₁ : p₁ ≤ n₁)
    (i : Fin n₁) (st c : Finset (Fin n₁) × Finset (Fin n₁) × Bool) :
    MeasurableSet {e : Fin n₁ → Fin T → ℝ | algo1Step p₁ hp₁ hpn₁ e i st = c} := by
  rcases st with ⟨A, B, _ | _⟩
  · by_cases hcard : A.card = p₁
    · simp [algo1Step, hcard]
    · have hmS1 : MeasurableSet {e : Fin n₁ → Fin T → ℝ | i ∈ redundantSetS1 p₁ hp₁ hpn₁ e} := by
        rw [show {e : Fin n₁ → Fin T → ℝ | i ∈ redundantSetS1 p₁ hp₁ hpn₁ e} =
          ⋂ t : Fin T, {e | e i t ≤ kthSmallest p₁ hp₁ hpn₁ (fun j ↦ e j t)} by ext e; simp]
        exact MeasurableSet.iInter fun t ↦ measurableSet_le
          ((measurable_pi_apply t).comp (measurable_pi_apply i)) ((measurable_kthSmallest p₁ hp₁
            hpn₁).comp (Measurable.of_eval fun j ↦ (measurable_pi_apply t).comp
              (measurable_pi_apply j)))
      have hmS2 : MeasurableSet {e : Fin n₁ → Fin T → ℝ |
          i ∈ redundantSetS2 e (heuristicFeasRadii p₁ hp₁ hpn₁ e)} := by
        rw [show {e : Fin n₁ → Fin T → ℝ |
            i ∈ redundantSetS2 e (heuristicFeasRadii p₁ hp₁ hpn₁ e)} =
          ⋂ t : Fin T, {e | heuristicFeasRadii p₁ hp₁ hpn₁ e t < e i t} by ext e; simp]
        exact MeasurableSet.iInter fun t ↦ measurableSet_lt
          ((measurable_pi_apply t).comp (measurable_heuristicFeasRadii p₁ hp₁ hpn₁))
          ((measurable_pi_apply t).comp (measurable_pi_apply i))
      simp only [algo1Step, Bool.false_eq_true, ↓reduceIte, hcard]
      exact measurableSet_ite_eq hmS1 (MeasurableSet.const _)
        (measurableSet_ite_eq hmS2 (MeasurableSet.const _) (MeasurableSet.const _))
  · exact MeasurableSet.const ((A, B, true) = c)
private lemma measurableSet_algo1Loop_eq {n₁ T : ℕ} (p₁ : ℕ) (hp₁ : 1 ≤ p₁) (hpn₁ : p₁ ≤ n₁)
    (k : ℕ) (hk : k ≤ n₁) (c : Finset (Fin n₁) × Finset (Fin n₁) × Bool) :
    MeasurableSet {e : Fin n₁ → Fin T → ℝ | algo1Loop p₁ hp₁ hpn₁ e k hk = c} := by
  induction k generalizing c with
  | zero => exact MeasurableSet.const ((∅, ∅, false) = c)
  | succ k ih =>
      let State := Finset (Fin n₁) × Finset (Fin n₁) × Bool
      have _ : Countable State := Finite.to_countable
      rw [show {e : Fin n₁ → Fin T → ℝ | algo1Loop p₁ hp₁ hpn₁ e (k + 1) hk = c} =
          ⋃ st : State, ({e | algo1Loop p₁ hp₁ hpn₁ e k (Nat.le_of_succ_le hk) = st} ∩
            {e | algo1Step p₁ hp₁ hpn₁ e ⟨k, hk⟩ st = c}) by
        ext e; simp only [algo1Loop, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
        exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨st, hst, hstep⟩ ↦ hst.symm ▸ hstep⟩]
      exact MeasurableSet.iUnion fun st ↦
        (ih (Nat.le_of_succ_le hk) st).inter (measurableSet_algo1Step_eq p₁ hp₁ hpn₁ ⟨k, hk⟩ st c)

/-- Borel measurability of the fast algorithm `oscpFastAlgo`. -/
@[fun_prop] theorem measurable_oscpFastAlgo {n₁ T : ℕ} (p₁ : ℕ) (hp₁ : 1 ≤ p₁) (hpn₁ : p₁ ≤ n₁) :
    Measurable (oscpFastAlgo (n₁ := n₁) (T := T) p₁ hp₁ hpn₁) := by
  let H : (Finset (Fin n₁) × Finset (Fin n₁) × Bool) → (Fin n₁ → Fin T → ℝ) → (Fin T → ℝ) :=
    fun st e ↦ if st.2.2 then fun t ↦ kthSmallest p₁ hp₁ hpn₁ (fun i ↦ e i t)
      else canonicalMilpFastRadiiOn st.1 (Finset.univ \ (st.1 ∪ st.2.1)) p₁ e
  have hH : ∀ st, Measurable (H st) := fun ⟨A, B, b⟩ ↦ by
    cases b <;> [exact measurable_canonicalMilpFastRadiiOn A (Finset.univ \ (A ∪ B)) p₁;
      exact Measurable.of_eval fun t ↦ (measurable_kthSmallest p₁ hp₁ hpn₁).comp
        (Measurable.of_eval fun i ↦ (measurable_pi_apply t).comp (measurable_pi_apply i))]
  have heq : oscpFastAlgo (n₁ := n₁) (T := T) p₁ hp₁ hpn₁ =
      fun e ↦ H (algo1Scan p₁ hp₁ hpn₁ e) e := rfl
  rw [heq]; exact measurable_of_finite_fibers (measurableSet_algo1Loop_eq p₁ hp₁ hpn₁ n₁ le_rfl) hH

/-! ### Concrete Non-Vacuity Benchmark (`T = 2`, `n₁ = 4`, `p₁ = 2`) -/

/-- Four-trajectory, two-step nonnegative residual benchmark `(0, 0)`, `(1, 3)`, `(3, 2)`,
`(5, 5)` on which `S₁ = {0}`, `S₂ = {3}`, and `S = {1, 2}` are simultaneously nonempty. -/
def milpFastBenchResiduals (i : Fin 4) (t : Fin 2) : ℝ :=
  if i = 0 then 0 else if i = 1 then (if t = 0 then 1 else 3)
  else if i = 2 then (if t = 0 then 3 else 2) else 5
private lemma kthSmallest_milpFastBench :
    kthSmallest 2 (by decide) (by decide) (fun i ↦ milpFastBenchResiduals i 0) = 1 ∧
      kthSmallest 2 (by decide) (by decide) (fun i ↦ milpFastBenchResiduals i 1) = 2 := by
  have hchk (P : Fin 4 → Prop) [DecidablePred P] (S : Finset (Fin 4))
      (h : (P 0 ↔ 0 ∈ S) ∧ (P 1 ↔ 1 ∈ S) ∧ (P 2 ↔ 2 ∈ S) ∧ (P 3 ↔ 3 ∈ S)) :
      Finset.univ.filter P = S := by
    rw [Finset.ext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ,
      Fin.forall_fin_succ]; simp [h.1, h.2.1, h.2.2.1, h.2.2.2]
  have h0le := hchk (milpFastBenchResiduals · 0 ≤ 1) {0, 1} (by norm_num [milpFastBenchResiduals])
  have h0lt := hchk (milpFastBenchResiduals · 0 < 1) {0} (by norm_num [milpFastBenchResiduals])
  have h1le := hchk (milpFastBenchResiduals · 1 ≤ 2) {0, 2} (by norm_num [milpFastBenchResiduals])
  have h1lt := hchk (milpFastBenchResiduals · 1 < 2) {0} (by norm_num [milpFastBenchResiduals])
  exact ⟨le_antisymm (by rw [kthSmallest_le_iff, h0le]; decide)
      (by rw [← not_lt, kthSmallest_lt_iff, h0lt]; decide),
    le_antisymm (by rw [kthSmallest_le_iff, h1le]; decide)
      (by rw [← not_lt, kthSmallest_lt_iff, h1lt]; decide)⟩
private lemma heuristicFeasRadii_milpFastBench :
    heuristicFeasRadii 2 (by decide) (by decide) milpFastBenchResiduals 0 = 1 ∧
      heuristicFeasRadii 2 (by decide) (by decide) milpFastBenchResiduals 1 = 3 := by
  have hmono : Monotone (totalRes milpFastBenchResiduals) := by
    intro i j hij; revert i j
    simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, totalRes_apply, Fin.sum_univ_two]
    norm_num [milpFastBenchResiduals, Fin.le_def]
  have hsub : heuristicFeasSubset 2 (by decide) milpFastBenchResiduals = {0, 1} := by
    rw [heuristicFeasSubset_eq_image_filter, Tuple.sort_eq_refl_iff_monotone.mpr hmono,
      Finset.ext_iff]; simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]; decide
  have heq (t : Fin 2) : heuristicFeasRadii 2 (by decide) (by decide) milpFastBenchResiduals t =
      ({0, 1} : Finset (Fin 4)).sup' (by simp) (milpFastBenchResiduals · t) := by
    rw [heuristicFeasRadii_def, subsetEnvelopeRadii_apply]; congr 1
  rw [heq 0, heq 1]; norm_num [milpFastBenchResiduals]

/-- Non-vacuity benchmark for `(MILP-fast)` at `T = 2, n₁ = 4, p₁ = 2`: `redundantSetS1 = {0}`,
`redundantSetS2 = {3}`, and `activeSetS = {1, 2}` are all nonempty with `|S₁| = 1 < 2 = p₁`. -/
theorem milpFastBench_sets_eq :
    let hp₁ : 1 ≤ 2 := (by decide); let hpn₁ : 2 ≤ 4 := (by decide)
    let rFeas := heuristicFeasRadii 2 hp₁ hpn₁ milpFastBenchResiduals
    redundantSetS1 2 hp₁ hpn₁ milpFastBenchResiduals = {0} ∧
      redundantSetS2 milpFastBenchResiduals rFeas = {3} ∧
      activeSetS 2 hp₁ hpn₁ milpFastBenchResiduals rFeas = {1, 2} := by
  obtain ⟨hq0, hq1⟩ := kthSmallest_milpFastBench
  obtain ⟨hr0, hr1⟩ := heuristicFeasRadii_milpFastBench
  have hS1 : redundantSetS1 2 (by decide) (by decide) milpFastBenchResiduals = {0} := by
    ext i; rw [mem_redundantSetS1_iff, Fin.forall_fin_two, hq0, hq1]; revert i
    simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]; norm_num [milpFastBenchResiduals]
  have hS2 : redundantSetS2 milpFastBenchResiduals
      (heuristicFeasRadii 2 (by decide) (by decide) milpFastBenchResiduals) = {3} := by
    ext i; rw [mem_redundantSetS2_iff, Fin.forall_fin_two, hr0, hr1]; revert i
    simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]; norm_num [milpFastBenchResiduals]
  exact ⟨hS1, hS2, by rw [activeSetS_def, hS1, hS2]; decide⟩

end Papers.arxiv_2511_02103
