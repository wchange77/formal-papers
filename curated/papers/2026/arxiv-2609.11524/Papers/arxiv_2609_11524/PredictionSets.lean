module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirmohammad Farzaneh, Osvaldo Simeone,
   "Risk-Averse Decision Making with Multi-Level Reliability Guarantees", arXiv:2609.11524 (v1),
   https://arxiv.org/abs/2609.11524. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_11524.Formulation

/-!
# Prediction-Set Formulation and Nested Conformal Equivalence

This file formalizes Section 4 and Appendix A of `arXiv:2609.11524v1`: the nested prediction-set
optimization problem ($\mathrm{RA\text{-}CPO}$) and its exact optimal-value and optimal-solution
equivalence with the multi-level risk-averse decision policy optimization problem
($\mathrm{RA\text{-}DPO}$).

## Main declarations

* `Papers.arxiv_2609_11524.worstCaseUtility`: Worst-case utility $\inf_{y \in S} u(a, y)$ of an
  action $a$ over a prediction set $S \subseteq \mathcal{Y}$, taking the convention $u_{\max}$ when
  $S = \emptyset$.
* `Papers.arxiv_2609_11524.IsRACPOFeasible`: Outage-guarded (inner-measure) feasibility of a
  $K$-level family of nested prediction sets $C_1(x) \subseteq \cdots \subseteq C_K(x) \subseteq
  \mathcal{Y}$ satisfying $P\{(x, y) : y \notin C_k(x)\} \le \alpha_k$.
* `Papers.arxiv_2609_11524.racpoActionVal`, `Papers.arxiv_2609_11524.racpoPointwiseSup`,
  `Papers.arxiv_2609_11524.racpoObj`, `Papers.arxiv_2609_11524.racpoOpt`: Weighted worst-case
  action value $\sum_{k=1}^K w_k \inf_{y \in C_k(x)} u(a, y)$, pointwise supremum over
  $a \in \mathcal{A}$, expected objective, and optimal value of
  $\mathrm{RA\text{-}CPO}(\boldsymbol{\alpha})$.
* `Papers.arxiv_2609_11524.inducedPredSet`: Utility superlevel prediction sets
  $C_k^*(x) = \{y \in \mathcal{Y} : u(a^*(x), y) \ge \nu_k^*(x)\}$ induced by an action policy and
  certificate tuple.
* `Papers.arxiv_2609_11524.inducedCert`: Worst-case utility certificates
  $\nu_k^*(x) = \inf_{y \in C_k^*(x)} u(a^*(x), y)$ induced by a nested family of prediction sets
  and an action policy.
* `Papers.arxiv_2609_11524.radpoOpt_eq_racpoOpt`: Equality of the optimal values of
  $\mathrm{RA\text{-}DPO}(\boldsymbol{\alpha})$ and $\mathrm{RA\text{-}CPO}(\boldsymbol{\alpha})$.
* `Papers.arxiv_2609_11524.isRACPOOptimal_inducedPredSet`,
  `Papers.arxiv_2609_11524.isRADPOOptimal_inducedCert_of_isMax`,
  `Papers.arxiv_2609_11524.proposition_one_equivalence`: Bidirectional correspondence between
  optimal solutions of $\mathrm{RA\text{-}DPO}(\boldsymbol{\alpha})$ and
  $\mathrm{RA\text{-}CPO}(\boldsymbol{\alpha})$.

## Source correspondence

* `main.tex` (`arXiv:2609.11524v1`):
  * Section 4, Eq. (11): `IsRACPOFeasible.nested`,
    `IsRACPOFeasible.monotone`
  * Section 4, Proposition 1, Eq. (12):
    `worstCaseUtility`, `IsRACPOFeasible`, `isRACPOFeasible_iff_of_measurableSet`,
    `racpoActionVal`, `racpoPointwiseSup`, `racpoObj`, `racpoFeasibleValSet`, `racpoOpt`,
    `radpoOpt_eq_racpoOpt`, `proposition_one_equivalence`
  * Section 4, Eq. (13) and Appendix A:
    `inducedPredSet`, `isRACPOFeasible_inducedPredSet`,
    `cert_le_worstCaseUtility_inducedPredSet`, `radpoObj_le_racpoObj_inducedPredSet`,
    `radpoOpt_le_racpoOpt`, `isRACPOOptimal_inducedPredSet`
  * Section 4, Eqs. (14)–(15) and Appendix A: `inducedCert`, `isRADPOFeasible_inducedCert`,
    `racpoObj_le_radpoOpt`, `racpoOpt_le_radpoOpt`, `isRADPOOptimal_inducedCert_of_isMax`

## Formalization Notes

None.
-/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace Papers.arxiv_2609_11524

/-! ### Worst-case utility over a prediction set -/

/-- Worst-case utility $\inf_{y \in S} u(a, y)$ of an action $a \in \mathcal{A}$ over a prediction
set $S \subseteq \mathcal{Y}$, taking the upper bound $u_{\max}$ when $S$ is empty in accordance
with the bounded-utility convention $u(a, y) \in [0, u_{\max}]$. -/
noncomputable def worstCaseUtility {A Y : Type*} (u : A → Y → ℝ) (umax : ℝ) (a : A)
    (S : Set Y) : ℝ := by
  classical
  exact if S.Nonempty then sInf (u a '' S) else umax

theorem worstCaseUtility_def {A Y : Type*} (u : A → Y → ℝ) (umax : ℝ) (a : A)
    (S : Set Y) :
    worstCaseUtility u umax a S =
      by classical exact if S.Nonempty then sInf (u a '' S) else umax := by
  rfl

/-- On any nonempty prediction set $S \subseteq \mathcal{Y}$, `worstCaseUtility` is the infimum
$\inf_{y \in S} u(a, y)$. -/
theorem worstCaseUtility_of_nonempty {A Y : Type*} (u : A → Y → ℝ) (umax : ℝ) (a : A)
    {S : Set Y} (hS : S.Nonempty) :
    worstCaseUtility u umax a S = sInf (u a '' S) := by
  simp [worstCaseUtility, hS]

/-- On the empty prediction set $\emptyset \subseteq \mathcal{Y}$, `worstCaseUtility` evaluates to
$u_{\max}$. -/
@[simp, grind =]
theorem worstCaseUtility_empty {A Y : Type*} (u : A → Y → ℝ) (umax : ℝ) (a : A) :
    worstCaseUtility u umax a (∅ : Set Y) = umax := by
  simp [worstCaseUtility]

/-- On a singleton prediction set $\{y\}$, `worstCaseUtility` evaluates to $u(a, y)$. -/
@[simp, grind =]
theorem worstCaseUtility_singleton {A Y : Type*} (u : A → Y → ℝ) (umax : ℝ) (a : A) (y : Y) :
    worstCaseUtility u umax a ({y} : Set Y) = u a y := by
  rw [worstCaseUtility_of_nonempty u umax a (Set.singleton_nonempty y), Set.image_singleton,
    csInf_singleton]

/-- On the full state space $\mathcal{Y}$ (when nonempty), `worstCaseUtility` is the global infimum
$\inf_{y \in \mathcal{Y}} u(a, y)$. -/
theorem worstCaseUtility_univ {A Y : Type*} [Nonempty Y] (u : A → Y → ℝ) (umax : ℝ) (a : A) :
    worstCaseUtility u umax a (Set.univ : Set Y) = sInf (Set.range (u a)) := by
  rw [worstCaseUtility_of_nonempty u umax a Set.univ_nonempty, Set.image_univ]

/-- Under a bounded utility $u \in [0, u_{\max}]$, the image $u(a, \cdot)(S)$ of any subset
$S \subseteq \mathcal{Y}$ is bounded below by $0$. -/
theorem bddBelow_image_utility {A Y : Type*} {u : A → Y → ℝ} {umax : ℝ}
    (hu : IsBoundedUtility u umax) (a : A) (S : Set Y) :
    BddBelow (u a '' S) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨y, _, rfl⟩
  exact hu.nonneg a y

/-- Nonnegativity of `worstCaseUtility` whenever $u \in [0, u_{\max}]$ and $0 \le u_{\max}$. -/
theorem worstCaseUtility_nonneg {A Y : Type*} {u : A → Y → ℝ} {umax : ℝ}
    (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax) (a : A) (S : Set Y) :
    0 ≤ worstCaseUtility u umax a S := by
  classical
  rw [worstCaseUtility]
  split_ifs with hS
  · apply le_csInf (hS.image (u a))
    rintro _ ⟨y, _, rfl⟩
    exact hu.nonneg a y
  · exact humax

/-- Upper bound $\mathrm{worstCaseUtility}(u, u_{\max}, a, S) \le u_{\max}$ whenever
$u \in [0, u_{\max}]$. -/
theorem worstCaseUtility_le_umax {A Y : Type*} {u : A → Y → ℝ} {umax : ℝ}
    (hu : IsBoundedUtility u umax) (a : A) (S : Set Y) :
    worstCaseUtility u umax a S ≤ umax := by
  classical
  rw [worstCaseUtility]
  split_ifs with hS
  · rcases hS with ⟨y, hy⟩
    exact le_trans (csInf_le (bddBelow_image_utility hu a S) ⟨y, hy, rfl⟩) (hu.le_umax a y)
  · exact le_rfl

/-- For every state $y \in S$, the worst-case utility over $S$ is at most $u(a, y)$. -/
theorem worstCaseUtility_le_of_mem {A Y : Type*} {u : A → Y → ℝ} {umax : ℝ}
    (hu : IsBoundedUtility u umax) (a : A) {S : Set Y} {y : Y} (hy : y ∈ S) :
    worstCaseUtility u umax a S ≤ u a y := by
  rw [worstCaseUtility_of_nonempty u umax a ⟨y, hy⟩]
  exact csInf_le (bddBelow_image_utility hu a S) ⟨y, hy, rfl⟩

/-- Universal lower-bound characterization of `worstCaseUtility`: for any threshold
$v \in [0, u_{\max}]$, $v \le \mathrm{worstCaseUtility}(u, u_{\max}, a, S)$ if and only if
$v \le u(a, y)$ for all $y \in S$. -/
theorem le_worstCaseUtility_iff {A Y : Type*} {u : A → Y → ℝ} {umax : ℝ}
    (hu : IsBoundedUtility u umax) (a : A) (S : Set Y) {v : ℝ}
    (hv : 0 ≤ v ∧ v ≤ umax) :
    v ≤ worstCaseUtility u umax a S ↔ ∀ y ∈ S, v ≤ u a y := by
  classical
  constructor
  · intro h y hy
    exact le_trans h (worstCaseUtility_le_of_mem hu a hy)
  · intro h
    rw [worstCaseUtility]
    split_ifs with hS
    · apply le_csInf (hS.image (u a))
      rintro _ ⟨y, hy, rfl⟩
      exact h y hy
    · exact hv.2

/-- Enlarging a prediction set $S_1 \subseteq S_2$ can only decrease or preserve the worst-case
utility: $\mathrm{worstCaseUtility}(u, u_{\max}, a, S_2) \le
\mathrm{worstCaseUtility}(u, u_{\max}, a, S_1)$. -/
theorem worstCaseUtility_antitone {A Y : Type*} {u : A → Y → ℝ} {umax : ℝ}
    (hu : IsBoundedUtility u umax) (a : A) {S₁ S₂ : Set Y} (hsub : S₁ ⊆ S₂) :
    worstCaseUtility u umax a S₂ ≤ worstCaseUtility u umax a S₁ := by
  classical
  by_cases hS₁ : S₁.Nonempty
  · have hS₂ : S₂.Nonempty := hS₁.mono hsub
    rw [worstCaseUtility_of_nonempty u umax a hS₁, worstCaseUtility_of_nonempty u umax a hS₂]
    exact csInf_le_csInf (bddBelow_image_utility hu a S₂) (hS₁.image (u a))
      (Set.image_mono hsub)
  · have hS₁_empty : S₁ = ∅ := Set.not_nonempty_iff_eq_empty.mp hS₁
    rw [hS₁_empty, worstCaseUtility_empty]
    exact worstCaseUtility_le_umax hu a S₂

/-! ### Nested Prediction-Set Optimization ($\mathrm{RA\text{-}CPO}(\boldsymbol{\alpha})$) -/

/-- Outage-guarded (inner-measure) feasibility of a $K$-level family of prediction sets
$C : \mathrm{Fin}\,K \to \mathcal{X} \to \mathcal{P}(\mathcal{Y})$ for
$\mathrm{RA\text{-}CPO}(\boldsymbol{\alpha})$:
1. Pointwise nestedness: $C_1(x) \subseteq \cdots \subseteq C_K(x)$ for all $x \in \mathcal{X}$;
2. Marginal miscoverage bound: $P\{(x, y) : y \notin C_k(x)\} \le \alpha_k$ for all
   $k = 1, \dots, K$ (equivalent to $\Pr[Y \in C_k(X)] \ge 1 - \alpha_k$ on measurable sets and
   to inner measure $\ge 1 - \alpha_k$ in general). -/
def IsRACPOFeasible {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) {K : ℕ} (α : Fin K → ℝ) (C : Fin K → X → Set Y) : Prop :=
  (∀ x : X, Monotone (fun k : Fin K ↦ C k x)) ∧
    (∀ k : Fin K, P.real {p : X × Y | p.2 ∉ C k p.1} ≤ α k)

theorem isRACPOFeasible_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) {K : ℕ} (α : Fin K → ℝ) (C : Fin K → X → Set Y) :
    IsRACPOFeasible P α C =
      ((∀ x : X, Monotone (fun k : Fin K ↦ C k x)) ∧
        (∀ k : Fin K, P.real {p : X × Y | p.2 ∉ C k p.1} ≤ α k)) := by
  rfl

@[simp, grind =]
theorem isRACPOFeasible_iff {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure (X × Y)} {K : ℕ} {α : Fin K → ℝ} {C : Fin K → X → Set Y} :
    IsRACPOFeasible P α C ↔
      (∀ x : X, Monotone (fun k : Fin K ↦ C k x)) ∧
        (∀ k : Fin K, P.real {p : X × Y | p.2 ∉ C k p.1} ≤ α k) :=
  Iff.rfl

/-- Whenever the membership events $\{(x, y) : y \in C_k(x)\}$ are measurable, `IsRACPOFeasible`
is equivalent to the coverage lower bound $1 - \alpha_k \le P(\{(x, y) : y \in C_k(x)\})$. -/
theorem isRACPOFeasible_iff_of_measurableSet {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure (X × Y)} [IsProbabilityMeasure P] {K : ℕ}
    {α : Fin K → ℝ} {C : Fin K → X → Set Y}
    (hm : ∀ k : Fin K, MeasurableSet {p : X × Y | p.2 ∈ C k p.1}) :
    IsRACPOFeasible P α C ↔
      (∀ x : X, Monotone (fun k : Fin K ↦ C k x)) ∧
        (∀ k : Fin K, 1 - α k ≤ P.real {p : X × Y | p.2 ∈ C k p.1}) := by
  rw [isRACPOFeasible_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun k ↦ ?_
  exact outage_measureReal_compl_le_iff_of_measurableSet (hm k)

theorem IsRACPOFeasible.monotone {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure (X × Y)} {K : ℕ} {α : Fin K → ℝ} {C : Fin K → X → Set Y}
    (h : IsRACPOFeasible P α C) (x : X) :
    Monotone (fun k : Fin K ↦ C k x) :=
  h.1 x

theorem IsRACPOFeasible.nested {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure (X × Y)} {K : ℕ} {α : Fin K → ℝ} {C : Fin K → X → Set Y}
    (h : IsRACPOFeasible P α C) (x : X) {i j : Fin K} (hij : i ≤ j) :
    C i x ⊆ C j x :=
  h.1 x hij

theorem IsRACPOFeasible.outage_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure (X × Y)} {K : ℕ} {α : Fin K → ℝ} {C : Fin K → X → Set Y}
    (h : IsRACPOFeasible P α C) (k : Fin K) :
    P.real {p : X × Y | p.2 ∉ C k p.1} ≤ α k :=
  h.2 k

theorem IsRACPOFeasible.coverage_of_measurableSet {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure (X × Y)} [IsProbabilityMeasure P] {K : ℕ}
    {α : Fin K → ℝ} {C : Fin K → X → Set Y}
    (h : IsRACPOFeasible P α C) (k : Fin K)
    (hm : MeasurableSet {p : X × Y | p.2 ∈ C k p.1}) :
    1 - α k ≤ P.real {p : X × Y | p.2 ∈ C k p.1} :=
  (outage_measureReal_compl_le_iff_of_measurableSet hm).mp (h.outage_le k)

/-- The trivial full-space prediction set family $C_k(x) = \mathcal{Y}$ is always feasible for
$\mathrm{RA\text{-}CPO}(\boldsymbol{\alpha})$ whenever $\alpha_k \ge 0$. -/
theorem isRACPOFeasible_univ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y))
    {K : ℕ} {α : Fin K → ℝ} (hα : ∀ k : Fin K, 0 ≤ α k) :
    IsRACPOFeasible P α (fun _ _ ↦ (Set.univ : Set Y)) := by
  refine ⟨fun _ _ _ _ ↦ Set.Subset.rfl, fun k ↦ ?_⟩
  have heq : {p : X × Y | p.2 ∉ (Set.univ : Set Y)} = ∅ := by ext p; simp
  rw [heq, measureReal_empty]
  exact hα k

/-- Pointwise weighted worst-case utility $\sum_{k=1}^K w_k \inf_{y \in C_k(x)} u(a, y)$ of a
candidate action $a \in \mathcal{A}$ at input $x \in \mathcal{X}$ for prediction sets
$C_1(x), \dots, C_K(x)$. -/
noncomputable def racpoActionVal {X Y A : Type*} (u : A → Y → ℝ) (umax : ℝ)
    {K : ℕ} (w : Fin K → ℝ) (C : Fin K → X → Set Y) (x : X) (a : A) : ℝ :=
  ∑ k : Fin K, w k * worstCaseUtility u umax a (C k x)

theorem racpoActionVal_def {X Y A : Type*} (u : A → Y → ℝ) (umax : ℝ)
    {K : ℕ} (w : Fin K → ℝ) (C : Fin K → X → Set Y) (x : X) (a : A) :
    racpoActionVal u umax w C x a =
      ∑ k : Fin K, w k * worstCaseUtility u umax a (C k x) := by
  rfl

theorem racpoActionVal_nonneg {X Y A : Type*} {u : A → Y → ℝ} {umax : ℝ}
    (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    {K : ℕ} {w : Fin K → ℝ} (hw : ∀ k : Fin K, 0 ≤ w k)
    (C : Fin K → X → Set Y) (x : X) (a : A) :
    0 ≤ racpoActionVal u umax w C x a :=
  Finset.sum_nonneg (fun k _ ↦ mul_nonneg (hw k) (worstCaseUtility_nonneg hu humax a (C k x)))

theorem racpoActionVal_le_sum_mul_umax {X Y A : Type*} {u : A → Y → ℝ} {umax : ℝ}
    (hu : IsBoundedUtility u umax)
    {K : ℕ} {w : Fin K → ℝ} (hw : ∀ k : Fin K, 0 ≤ w k)
    (C : Fin K → X → Set Y) (x : X) (a : A) :
    racpoActionVal u umax w C x a ≤ ∑ k : Fin K, w k * umax :=
  Finset.sum_le_sum (fun k _ ↦
    mul_le_mul_of_nonneg_left (worstCaseUtility_le_umax hu a (C k x)) (hw k))

theorem racpoActionVal_le_umax {X Y A : Type*} {u : A → Y → ℝ} {umax : ℝ}
    (hu : IsBoundedUtility u umax)
    {K : ℕ} {w : Fin K → ℝ} (hw : IsSimplexWeight w)
    (C : Fin K → X → Set Y) (x : X) (a : A) :
    racpoActionVal u umax w C x a ≤ umax := by
  calc racpoActionVal u umax w C x a ≤ ∑ k : Fin K, w k * umax :=
        racpoActionVal_le_sum_mul_umax hu hw.nonneg C x a
    _ = (∑ k : Fin K, w k) * umax := (Finset.sum_mul _ _ _).symm
    _ = umax := by rw [hw.sum_eq_one, one_mul]

/-- Pointwise supremum $\sup_{a \in \mathcal{A}} \sum_{k=1}^K w_k \inf_{y \in C_k(x)} u(a, y)$ of
the weighted worst-case utility over all actions $a \in \mathcal{A}$ at input $x$. -/
noncomputable def racpoPointwiseSup {X Y A : Type*} (u : A → Y → ℝ) (umax : ℝ)
    {K : ℕ} (w : Fin K → ℝ) (C : Fin K → X → Set Y) (x : X) : ℝ :=
  sSup (Set.range (racpoActionVal u umax w C x))

theorem racpoPointwiseSup_def {X Y A : Type*} (u : A → Y → ℝ) (umax : ℝ)
    {K : ℕ} (w : Fin K → ℝ) (C : Fin K → X → Set Y) (x : X) :
    racpoPointwiseSup u umax w C x = sSup (Set.range (racpoActionVal u umax w C x)) := by
  rfl

theorem bddAbove_range_racpoActionVal {X Y A : Type*} {u : A → Y → ℝ} {umax : ℝ}
    (hu : IsBoundedUtility u umax)
    {K : ℕ} {w : Fin K → ℝ} (hw : ∀ k : Fin K, 0 ≤ w k)
    (C : Fin K → X → Set Y) (x : X) :
    BddAbove (Set.range (racpoActionVal u umax w C x)) := by
  refine ⟨∑ k : Fin K, w k * umax, ?_⟩
  rintro _ ⟨a, rfl⟩
  exact racpoActionVal_le_sum_mul_umax hu hw C x a

theorem racpoActionVal_le_racpoPointwiseSup {X Y A : Type*} {u : A → Y → ℝ} {umax : ℝ}
    (hu : IsBoundedUtility u umax)
    {K : ℕ} {w : Fin K → ℝ} (hw : ∀ k : Fin K, 0 ≤ w k)
    (C : Fin K → X → Set Y) (x : X) (a : A) :
    racpoActionVal u umax w C x a ≤ racpoPointwiseSup u umax w C x :=
  le_csSup (bddAbove_range_racpoActionVal hu hw C x) (Set.mem_range_self a)

theorem racpoPointwiseSup_nonneg {X Y A : Type*} [Nonempty A] {u : A → Y → ℝ} {umax : ℝ}
    (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    {K : ℕ} {w : Fin K → ℝ} (hw : ∀ k : Fin K, 0 ≤ w k)
    (C : Fin K → X → Set Y) (x : X) :
    0 ≤ racpoPointwiseSup u umax w C x := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  exact le_trans (racpoActionVal_nonneg hu humax hw C x a₀)
    (racpoActionVal_le_racpoPointwiseSup hu hw C x a₀)

theorem racpoPointwiseSup_le_sum_mul_umax {X Y A : Type*} [Nonempty A] {u : A → Y → ℝ} {umax : ℝ}
    (hu : IsBoundedUtility u umax)
    {K : ℕ} {w : Fin K → ℝ} (hw : ∀ k : Fin K, 0 ≤ w k)
    (C : Fin K → X → Set Y) (x : X) :
    racpoPointwiseSup u umax w C x ≤ ∑ k : Fin K, w k * umax := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨a, rfl⟩
  exact racpoActionVal_le_sum_mul_umax hu hw C x a

theorem racpoPointwiseSup_le_umax {X Y A : Type*} [Nonempty A] {u : A → Y → ℝ} {umax : ℝ}
    (hu : IsBoundedUtility u umax)
    {K : ℕ} {w : Fin K → ℝ} (hw : IsSimplexWeight w)
    (C : Fin K → X → Set Y) (x : X) :
    racpoPointwiseSup u umax w C x ≤ umax := by
  calc racpoPointwiseSup u umax w C x ≤ ∑ k : Fin K, w k * umax :=
        racpoPointwiseSup_le_sum_mul_umax hu hw.nonneg C x
    _ = (∑ k : Fin K, w k) * umax := (Finset.sum_mul _ _ _).symm
    _ = umax := by rw [hw.sum_eq_one, one_mul]

/-- When an action $a^*(x) \in \mathcal{A}$ maximizes `racpoActionVal` at input $x$, the pointwise
supremum `racpoPointwiseSup` equals `racpoActionVal` at $a^*(x)$. -/
theorem racpoPointwiseSup_eq_of_isMax {X Y A : Type*} {u : A → Y → ℝ} {umax : ℝ}
    (hu : IsBoundedUtility u umax)
    {K : ℕ} {w : Fin K → ℝ} (hw : ∀ k : Fin K, 0 ≤ w k)
    (C : Fin K → X → Set Y) (x : X) {a₀ : A}
    (hmax : ∀ a : A, racpoActionVal u umax w C x a ≤ racpoActionVal u umax w C x a₀) :
    racpoPointwiseSup u umax w C x = racpoActionVal u umax w C x a₀ := by
  have : Nonempty A := ⟨a₀⟩
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨a, rfl⟩
    exact hmax a
  · exact racpoActionVal_le_racpoPointwiseSup hu hw C x a₀

/-- For every $\varepsilon > 0$ and every input $x \in \mathcal{X}$, there exists an
$\varepsilon$-optimal action $a_\varepsilon \in \mathcal{A}$ achieving within $\varepsilon$ of
`racpoPointwiseSup`. -/
theorem exists_racpoActionVal_ge_sub_eps {X Y A : Type*} [Nonempty A]
    (u : A → Y → ℝ) (umax : ℝ) {K : ℕ} (w : Fin K → ℝ)
    (C : Fin K → X → Set Y) {ε : ℝ} (hε : 0 < ε) (x : X) :
    ∃ a : A, racpoPointwiseSup u umax w C x - ε ≤ racpoActionVal u umax w C x a := by
  have hlt : racpoPointwiseSup u umax w C x - ε < sSup (Set.range (racpoActionVal u umax w C x)) :=
    sub_lt_self _ hε
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) hlt
  exact ⟨a, le_of_lt ha⟩

/-- Expected objective $\mathbb{E}_X[\sup_{a \in \mathcal{A}} \sum_{k=1}^K w_k \inf_{y \in C_k(X)}
u(a, y)]$ of the prediction-set optimization problem $\mathrm{RA\text{-}CPO}(\boldsymbol{\alpha})$.
-/
noncomputable def racpoObj {X Y A : Type*} [MeasurableSpace X]
    (P_X : Measure X) (u : A → Y → ℝ) (umax : ℝ)
    {K : ℕ} (w : Fin K → ℝ) (C : Fin K → X → Set Y) : ℝ :=
  rieszIntegralExt P_X (racpoPointwiseSup u umax w C)

theorem racpoObj_def {X Y A : Type*} [MeasurableSpace X]
    (P_X : Measure X) (u : A → Y → ℝ) (umax : ℝ)
    {K : ℕ} (w : Fin K → ℝ) (C : Fin K → X → Set Y) :
    racpoObj P_X u umax w C = rieszIntegralExt P_X (racpoPointwiseSup u umax w C) := by
  rfl

/-- When the pointwise supremum $x \mapsto \mathrm{racpoPointwiseSup}(x)$ is $P_X$-integrable,
`racpoObj` coincides with the standard Bochner integral. -/
@[simp, grind =]
theorem racpoObj_eq_integral {X Y A : Type*} [MeasurableSpace X]
    {P_X : Measure X} {u : A → Y → ℝ} {umax : ℝ}
    {K : ℕ} {w : Fin K → ℝ} {C : Fin K → X → Set Y}
    (hint : Integrable (racpoPointwiseSup u umax w C) P_X) :
    racpoObj P_X u umax w C = ∫ x, racpoPointwiseSup u umax w C x ∂P_X :=
  rieszIntegralExt_eq_integral hint

theorem racpoObj_nonneg {X Y A : Type*} [MeasurableSpace X]
    (P_X : Measure X) [IsFiniteMeasure P_X] [Nonempty A]
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    {K : ℕ} {w : Fin K → ℝ} (hw : ∀ k : Fin K, 0 ≤ w k) (C : Fin K → X → Set Y) :
    0 ≤ racpoObj P_X u umax w C :=
  rieszIntegralExt_nonneg_of_bdd (racpoPointwiseSup_nonneg hu humax hw C)
    ⟨∑ k : Fin K, w k * umax, racpoPointwiseSup_le_sum_mul_umax hu hw C⟩

theorem racpoObj_le_sum_mul_umax {X Y A : Type*} [MeasurableSpace X]
    (P_X : Measure X) [IsProbabilityMeasure P_X] [Nonempty A]
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    {K : ℕ} {w : Fin K → ℝ} (hw : ∀ k : Fin K, 0 ≤ w k) (C : Fin K → X → Set Y) :
    racpoObj P_X u umax w C ≤ ∑ k : Fin K, w k * umax :=
  rieszIntegralExt_le_const (racpoPointwiseSup_nonneg hu humax hw C)
    (racpoPointwiseSup_le_sum_mul_umax hu hw C)

theorem racpoObj_le_umax {X Y A : Type*} [MeasurableSpace X]
    (P_X : Measure X) [IsProbabilityMeasure P_X] [Nonempty A]
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    {K : ℕ} {w : Fin K → ℝ} (hw : IsSimplexWeight w) (C : Fin K → X → Set Y) :
    racpoObj P_X u umax w C ≤ umax :=
  rieszIntegralExt_le_const (racpoPointwiseSup_nonneg hu humax hw.nonneg C)
    (racpoPointwiseSup_le_umax hu hw C)

/-- Set of achievable objective values for the nested prediction-set problem
$\mathrm{RA\text{-}CPO}(\boldsymbol{\alpha})$. -/
def racpoFeasibleValSet {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) (u : A → Y → ℝ) (umax : ℝ)
    {K : ℕ} (α w : Fin K → ℝ) : Set ℝ :=
  {v : ℝ | ∃ C : Fin K → X → Set Y,
    IsRACPOFeasible P α C ∧ v = racpoObj P.fst u umax w C}

theorem racpoFeasibleValSet_def {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) (u : A → Y → ℝ) (umax : ℝ)
    {K : ℕ} (α w : Fin K → ℝ) :
    racpoFeasibleValSet P u umax α w =
      {v : ℝ | ∃ C : Fin K → X → Set Y,
        IsRACPOFeasible P α C ∧ v = racpoObj P.fst u umax w C} := by
  rfl

@[simp, grind =]
theorem mem_racpoFeasibleValSet_iff {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure (X × Y)} {u : A → Y → ℝ} {umax : ℝ}
    {K : ℕ} {α w : Fin K → ℝ} {v : ℝ} :
    v ∈ racpoFeasibleValSet P u umax α w ↔
      ∃ C : Fin K → X → Set Y,
        IsRACPOFeasible P α C ∧ v = racpoObj P.fst u umax w C :=
  Iff.rfl

theorem racpoFeasibleValSet_nonempty {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y))
    (u : A → Y → ℝ) (umax : ℝ)
    {K : ℕ} {α : Fin K → ℝ} (hα : ∀ k : Fin K, 0 ≤ α k) (w : Fin K → ℝ) :
    (racpoFeasibleValSet P u umax α w).Nonempty :=
  ⟨racpoObj P.fst u umax w (fun _ _ ↦ Set.univ),
    fun _ _ ↦ Set.univ, isRACPOFeasible_univ P hα, rfl⟩

theorem racpoFeasibleValSet_bddAbove {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) [IsProbabilityMeasure P] [Nonempty A]
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    {K : ℕ} (α : Fin K → ℝ) {w : Fin K → ℝ} (hw : ∀ k : Fin K, 0 ≤ w k) :
    BddAbove (racpoFeasibleValSet P u umax α w) := by
  refine ⟨∑ k : Fin K, w k * umax, ?_⟩
  rintro _ ⟨C, _, rfl⟩
  exact racpoObj_le_sum_mul_umax P.fst hu humax hw C

/-- Optimal value of the nested prediction-set problem
$\mathrm{RA\text{-}CPO}(\boldsymbol{\alpha})$. -/
noncomputable def racpoOpt {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) (u : A → Y → ℝ) (umax : ℝ)
    {K : ℕ} (α w : Fin K → ℝ) : ℝ :=
  sSup (racpoFeasibleValSet P u umax α w)

theorem racpoOpt_def {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) (u : A → Y → ℝ) (umax : ℝ)
    {K : ℕ} (α w : Fin K → ℝ) :
    racpoOpt P u umax α w = sSup (racpoFeasibleValSet P u umax α w) := by
  rfl

theorem le_racpoOpt_of_isRACPOFeasible {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure (X × Y)} [IsProbabilityMeasure P] [Nonempty A]
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    {K : ℕ} {α w : Fin K → ℝ} (hw : ∀ k : Fin K, 0 ≤ w k)
    {C : Fin K → X → Set Y} (hfeas : IsRACPOFeasible P α C) :
    racpoObj P.fst u umax w C ≤ racpoOpt P u umax α w :=
  le_csSup (racpoFeasibleValSet_bddAbove P hu humax α hw) ⟨C, hfeas, rfl⟩

theorem racpoOpt_le_iff {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure (X × Y)} [IsProbabilityMeasure P] [Nonempty A]
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    {K : ℕ} {α w : Fin K → ℝ} (hα : ∀ k : Fin K, 0 ≤ α k) (hw : ∀ k : Fin K, 0 ≤ w k)
    {B : ℝ} :
    racpoOpt P u umax α w ≤ B ↔
      ∀ C : Fin K → X → Set Y, IsRACPOFeasible P α C → racpoObj P.fst u umax w C ≤ B := by
  rw [racpoOpt, csSup_le_iff (racpoFeasibleValSet_bddAbove P hu humax α hw)
    (racpoFeasibleValSet_nonempty P u umax hα w)]
  constructor
  · intro h C hfeas
    exact h (racpoObj P.fst u umax w C) ⟨C, hfeas, rfl⟩
  · rintro h _ ⟨C, hfeas, rfl⟩
    exact h C hfeas

theorem racpoOpt_nonneg {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) [IsProbabilityMeasure P] [Nonempty A]
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    {K : ℕ} {α w : Fin K → ℝ} (hα : ∀ k : Fin K, 0 ≤ α k) (hw : ∀ k : Fin K, 0 ≤ w k) :
    0 ≤ racpoOpt P u umax α w :=
  le_trans (racpoObj_nonneg P.fst hu humax hw (fun _ _ ↦ Set.univ))
    (le_racpoOpt_of_isRACPOFeasible hu humax hw (isRACPOFeasible_univ P hα))

theorem racpoOpt_le_umax {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) [IsProbabilityMeasure P] [Nonempty A]
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    {K : ℕ} {α w : Fin K → ℝ} (hα : ∀ k : Fin K, 0 ≤ α k) (hw : IsSimplexWeight w) :
    racpoOpt P u umax α w ≤ umax := by
  rw [racpoOpt_le_iff hu humax hα hw.nonneg]
  intro C _
  exact racpoObj_le_umax P.fst hu humax hw C

/-! ### Forward Reduction: Utility Superlevel Sets Induced by Certificates -/

/-- Utility superlevel prediction sets $C_k(x) = \{y \in \mathcal{Y} : u(a(x), y) \ge \nu_k(x)\}$
induced by an action policy $a : \mathcal{X} \to \mathcal{A}$ and utility certificates
$\nu_1, \dots, \nu_K : \mathcal{X} \to \mathbb{R}$. -/
def inducedPredSet {X Y A : Type*} (u : A → Y → ℝ) (a : X → A)
    {K : ℕ} (ν : Fin K → X → ℝ) (k : Fin K) (x : X) : Set Y :=
  {y : Y | ν k x ≤ u (a x) y}

theorem inducedPredSet_def {X Y A : Type*} (u : A → Y → ℝ) (a : X → A)
    {K : ℕ} (ν : Fin K → X → ℝ) (k : Fin K) (x : X) :
    inducedPredSet u a ν k x = {y : Y | ν k x ≤ u (a x) y} := by
  rfl

@[simp, grind =]
theorem mem_inducedPredSet_iff {X Y A : Type*} {u : A → Y → ℝ} {a : X → A}
    {K : ℕ} {ν : Fin K → X → ℝ} {k : Fin K} {x : X} {y : Y} :
    y ∈ inducedPredSet u a ν k x ↔ ν k x ≤ u (a x) y :=
  Iff.rfl

/-- Antitone certificate ordering $\nu_1(x) \ge \cdots \ge \nu_K(x)$ implies nested superlevel
prediction sets $C_1(x) \subseteq \cdots \subseteq C_K(x)$. -/
theorem inducedPredSet_monotone {X Y A : Type*} (u : A → Y → ℝ) (a : X → A)
    {K : ℕ} {ν : Fin K → X → ℝ} {x : X} (hν : Antitone (fun k : Fin K ↦ ν k x)) :
    Monotone (fun k : Fin K ↦ inducedPredSet u a ν k x) :=
  fun _ _ hij _ hy ↦ le_trans (hν hij) hy

/-- Every feasible $\mathrm{RA\text{-}DPO}(\boldsymbol{\alpha})$ solution $(a, \nu)$ induces a
feasible nested prediction-set family $C_k(x) = \{y \in \mathcal{Y} : u(a(x), y) \ge \nu_k(x)\}$ for
$\mathrm{RA\text{-}CPO}(\boldsymbol{\alpha})$. -/
theorem isRACPOFeasible_inducedPredSet {X Y A : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure (X × Y)} {u : A → Y → ℝ} {umax : ℝ}
    {K : ℕ} {α : Fin K → ℝ} {a : X → A} {ν : Fin K → X → ℝ}
    (hfeas : IsRADPOFeasible P u umax α a ν) :
    IsRACPOFeasible P α (inducedPredSet u a ν) := by
  refine ⟨fun x ↦ inducedPredSet_monotone u a (hfeas.antitone x), fun k ↦ ?_⟩
  have heq : {p : X × Y | p.2 ∉ inducedPredSet u a ν k p.1} =
      {p : X × Y | u (a p.1) p.2 < ν k p.1} := by ext p; simp [inducedPredSet]
  rw [heq]
  exact hfeas.outage_le k

/-- For every feasible $\mathrm{RA\text{-}DPO}(\boldsymbol{\alpha})$ solution $(a, \nu)$, the
worst-case utility of $a(x)$ over the induced superlevel set $C_k(x)$ is at least $\nu_k(x)$
(whether $C_k(x)$ is nonempty or empty). -/
theorem cert_le_worstCaseUtility_inducedPredSet {X Y A : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure (X × Y)} {u : A → Y → ℝ} {umax : ℝ}
    (hu : IsBoundedUtility u umax)
    {K : ℕ} {α : Fin K → ℝ} {a : X → A} {ν : Fin K → X → ℝ}
    (hfeas : IsRADPOFeasible P u umax α a ν) (k : Fin K) (x : X) :
    ν k x ≤ worstCaseUtility u umax (a x) (inducedPredSet u a ν k x) := by
  rw [le_worstCaseUtility_iff hu (a x) (inducedPredSet u a ν k x)
    ⟨hfeas.cert_nonneg k x, hfeas.cert_le_umax k x⟩]
  intro y hy
  exact hy

/-- Evaluating the weighted worst-case utility of the induced prediction sets at the original
action $a(x)$ bounds the weighted certificate sum $\sum_{k=1}^K w_k \nu_k(x)$ from above. -/
theorem sum_mul_cert_le_racpoActionVal_inducedPredSet {X Y A : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure (X × Y)} {u : A → Y → ℝ} {umax : ℝ}
    (hu : IsBoundedUtility u umax)
    {K : ℕ} {α w : Fin K → ℝ} (hw : ∀ k : Fin K, 0 ≤ w k)
    {a : X → A} {ν : Fin K → X → ℝ}
    (hfeas : IsRADPOFeasible P u umax α a ν) (x : X) :
    ∑ k : Fin K, w k * ν k x ≤
      racpoActionVal u umax w (inducedPredSet u a ν) x (a x) :=
  Finset.sum_le_sum (fun k _ ↦
    mul_le_mul_of_nonneg_left (cert_le_worstCaseUtility_inducedPredSet hu hfeas k x) (hw k))

/-- Pointwise bound $\sum_{k=1}^K w_k \nu_k(x) \le \mathrm{racpoPointwiseSup}(x)$ for the
prediction sets induced by any feasible $\mathrm{RA\text{-}DPO}$ solution $(a, \nu)$. -/
theorem sum_mul_cert_le_racpoPointwiseSup_inducedPredSet {X Y A : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure (X × Y)} {u : A → Y → ℝ} {umax : ℝ}
    (hu : IsBoundedUtility u umax)
    {K : ℕ} {α w : Fin K → ℝ} (hw : ∀ k : Fin K, 0 ≤ w k)
    {a : X → A} {ν : Fin K → X → ℝ}
    (hfeas : IsRADPOFeasible P u umax α a ν) (x : X) :
    ∑ k : Fin K, w k * ν k x ≤
      racpoPointwiseSup u umax w (inducedPredSet u a ν) x :=
  le_trans (sum_mul_cert_le_racpoActionVal_inducedPredSet hu hw hfeas x)
    (racpoActionVal_le_racpoPointwiseSup hu hw (inducedPredSet u a ν) x (a x))

/-- The $\mathrm{RA\text{-}CPO}$ objective of the superlevel prediction sets induced by any
feasible $\mathrm{RA\text{-}DPO}$ solution $(a, \nu)$ is at least the $\mathrm{RA\text{-}DPO}$
objective of $(a, \nu)$. -/
theorem radpoObj_le_racpoObj_inducedPredSet {X Y A : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure (X × Y)} [IsProbabilityMeasure P] [Nonempty A]
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax)
    {K : ℕ} {α w : Fin K → ℝ} (hw : ∀ k : Fin K, 0 ≤ w k)
    {a : X → A} {ν : Fin K → X → ℝ}
    (hfeas : IsRADPOFeasible P u umax α a ν) :
    radpoObj P.fst w ν ≤ racpoObj P.fst u umax w (inducedPredSet u a ν) := by
  rw [radpoObj_eq_rieszIntegralExt_sum P.fst hw hfeas.cert_nonneg hfeas.cert_le_umax, racpoObj_def]
  exact rieszIntegralExt_mono_of_nonneg
    (fun x ↦ Finset.sum_nonneg (fun k _ ↦ mul_nonneg (hw k) (hfeas.cert_nonneg k x)))
    (sum_mul_cert_le_racpoPointwiseSup_inducedPredSet hu hw hfeas)
    ⟨∑ k : Fin K, w k * umax, racpoPointwiseSup_le_sum_mul_umax hu hw (inducedPredSet u a ν)⟩

/-- Forward optimal-value inequality: the $\mathrm{RA\text{-}DPO}(\boldsymbol{\alpha})$ optimal
value is at most the $\mathrm{RA\text{-}CPO}(\boldsymbol{\alpha})$ optimal value. -/
theorem radpoOpt_le_racpoOpt {X Y A : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) [IsProbabilityMeasure P] [Nonempty A]
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    {K : ℕ} {α w : Fin K → ℝ} (hα : ∀ k : Fin K, 0 ≤ α k) (hw : ∀ k : Fin K, 0 ≤ w k) :
    radpoOpt P u umax α w ≤ racpoOpt P u umax α w := by
  rw [radpoOpt_le_iff hu humax hα hw]
  intro a ν hfeas
  exact le_trans (radpoObj_le_racpoObj_inducedPredSet hu hw hfeas)
    (le_racpoOpt_of_isRACPOFeasible hu humax hw (isRACPOFeasible_inducedPredSet hfeas))

/-! ### Reverse Reduction: Worst-Case Certificates Induced by Nested Prediction Sets -/

/-- Worst-case utility certificates $\nu_k^*(x) = \inf_{y \in C_k(x)} u(a(x), y)$ induced by a
prediction-set family $C : \mathrm{Fin}\,K \to \mathcal{X} \to \mathcal{P}(\mathcal{Y})$ and an
action policy $a : \mathcal{X} \to \mathcal{A}$. -/
noncomputable def inducedCert {X Y A : Type*} (u : A → Y → ℝ) (umax : ℝ)
    {K : ℕ} (C : Fin K → X → Set Y) (a : X → A) (k : Fin K) (x : X) : ℝ :=
  worstCaseUtility u umax (a x) (C k x)

theorem inducedCert_def {X Y A : Type*} (u : A → Y → ℝ) (umax : ℝ)
    {K : ℕ} (C : Fin K → X → Set Y) (a : X → A) (k : Fin K) (x : X) :
    inducedCert u umax C a k x = worstCaseUtility u umax (a x) (C k x) := by
  rfl

@[simp, grind =]
theorem inducedCert_apply {X Y A : Type*} (u : A → Y → ℝ) (umax : ℝ)
    {K : ℕ} (C : Fin K → X → Set Y) (a : X → A) (k : Fin K) (x : X) :
    inducedCert u umax C a k x = worstCaseUtility u umax (a x) (C k x) := by
  rfl

theorem inducedCert_nonneg {X Y A : Type*} {u : A → Y → ℝ} {umax : ℝ}
    (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    {K : ℕ} (C : Fin K → X → Set Y) (a : X → A) (k : Fin K) (x : X) :
    0 ≤ inducedCert u umax C a k x :=
  worstCaseUtility_nonneg hu humax (a x) (C k x)

theorem inducedCert_le_umax {X Y A : Type*} {u : A → Y → ℝ} {umax : ℝ}
    (hu : IsBoundedUtility u umax)
    {K : ℕ} (C : Fin K → X → Set Y) (a : X → A) (k : Fin K) (x : X) :
    inducedCert u umax C a k x ≤ umax :=
  worstCaseUtility_le_umax hu (a x) (C k x)

/-- Nested prediction sets $C_1(x) \subseteq \cdots \subseteq C_K(x)$ induce antitone utility
certificates $\nu_1^*(x) \ge \cdots \ge \nu_K^*(x)$. -/
theorem inducedCert_antitone {X Y A : Type*} {u : A → Y → ℝ} {umax : ℝ}
    (hu : IsBoundedUtility u umax)
    {K : ℕ} {C : Fin K → X → Set Y} (a : X → A) {x : X}
    (hC : Monotone (fun k : Fin K ↦ C k x)) :
    Antitone (fun k : Fin K ↦ inducedCert u umax C a k x) :=
  fun _ _ hij ↦ worstCaseUtility_antitone hu (a x) (hC hij)

/-- Event inclusion $\{Y \in C_k(X)\} \subseteq \{u(a(X), Y) \ge \nu_k^*(X)\}$ for the induced
worst-case utility certificates. -/
theorem mem_predSet_subset_superlevel_inducedCert {X Y A : Type*}
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax)
    {K : ℕ} (C : Fin K → X → Set Y) (a : X → A) (k : Fin K) :
    {p : X × Y | p.2 ∈ C k p.1} ⊆
      {p : X × Y | inducedCert u umax C a k p.1 ≤ u (a p.1) p.2} :=
  fun p hp ↦ worstCaseUtility_le_of_mem hu (a p.1) hp

/-- For any feasible nested prediction-set family $C$ of
$\mathrm{RA\text{-}CPO}(\boldsymbol{\alpha})$ and any action policy $a : \mathcal{X} \to
\mathcal{A}$, the pair $(a, \mathrm{inducedCert}(C, a))$ is feasible for
$\mathrm{RA\text{-}DPO}(\boldsymbol{\alpha})$. -/
theorem isRADPOFeasible_inducedCert {X Y A : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure (X × Y)} [IsFiniteMeasure P]
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    {K : ℕ} {α : Fin K → ℝ} {C : Fin K → X → Set Y}
    (hfeas : IsRACPOFeasible P α C) (a : X → A) :
    IsRADPOFeasible P u umax α a (inducedCert u umax C a) := by
  rw [isRADPOFeasible_iff]
  refine ⟨fun k x ↦ ⟨inducedCert_nonneg hu humax C a k x, inducedCert_le_umax hu C a k x⟩,
    fun k ↦ ?_, fun x ↦ inducedCert_antitone hu a (hfeas.monotone x)⟩
  have hsub : {p : X × Y | u (a p.1) p.2 < inducedCert u umax C a k p.1} ⊆
      {p : X × Y | p.2 ∉ C k p.1} :=
    fun p hp hmem ↦ not_le_of_gt hp (worstCaseUtility_le_of_mem hu (a p.1) hmem)
  exact le_trans (measureReal_mono hsub) (hfeas.outage_le k)

/-- The $\mathrm{RA\text{-}DPO}$ objective of the certificates induced by $(C, a)$ equals
`rieszIntegralExt` of $x \mapsto \mathrm{racpoActionVal}(u, u_{\max}, w, C, x, a(x))$. -/
theorem radpoObj_inducedCert_eq_rieszIntegralExt_racpoActionVal {X Y A : Type*}
    [MeasurableSpace X] (P_X : Measure X) [IsFiniteMeasure P_X]
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    {K : ℕ} {w : Fin K → ℝ} (hw : ∀ k : Fin K, 0 ≤ w k)
    (C : Fin K → X → Set Y) (a : X → A) :
    radpoObj P_X w (inducedCert u umax C a) =
      rieszIntegralExt P_X (fun x ↦ racpoActionVal u umax w C x (a x)) :=
  radpoObj_eq_rieszIntegralExt_sum P_X hw (inducedCert_nonneg hu humax C a)
    (inducedCert_le_umax hu C a)

/-- When an action policy $a^* : \mathcal{X} \to \mathcal{A}$ maximizes `racpoActionVal` pointwise
at every input $x \in \mathcal{X}$, the $\mathrm{RA\text{-}DPO}$ objective of the induced
certificates $\nu_k^*(x) = \inf_{y \in C_k(x)} u(a^*(x), y)$ equals the $\mathrm{RA\text{-}CPO}$
objective of $C$. -/
theorem radpoObj_inducedCert_eq_racpoObj_of_isMax {X Y A : Type*}
    [MeasurableSpace X] (P_X : Measure X) [IsFiniteMeasure P_X]
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    {K : ℕ} {w : Fin K → ℝ} (hw : ∀ k : Fin K, 0 ≤ w k)
    (C : Fin K → X → Set Y) {a : X → A}
    (hmax : ∀ (x : X) (a' : A),
      racpoActionVal u umax w C x a' ≤ racpoActionVal u umax w C x (a x)) :
    radpoObj P_X w (inducedCert u umax C a) = racpoObj P_X u umax w C := by
  rw [radpoObj_inducedCert_eq_rieszIntegralExt_racpoActionVal P_X hu humax hw C a, racpoObj_def]
  congr 1
  ext x
  exact (racpoPointwiseSup_eq_of_isMax hu hw C x (hmax x)).symm

/-- For every feasible nested prediction-set family $C$ and every $\varepsilon > 0$,
$\mathrm{racpoObj}(C) - \varepsilon \le \mathrm{radpoOpt}$. -/
theorem racpoObj_sub_eps_le_radpoOpt {X Y A : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure (X × Y)} [IsProbabilityMeasure P] [Nonempty A]
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    {K : ℕ} {α w : Fin K → ℝ} (hw : ∀ k : Fin K, 0 ≤ w k)
    {C : Fin K → X → Set Y} (hfeas : IsRACPOFeasible P α C)
    {ε : ℝ} (hε : 0 < ε) :
    racpoObj P.fst u umax w C - ε ≤ radpoOpt P u umax α w := by
  choose a_eps ha_eps using exists_racpoActionVal_ge_sub_eps u umax w C hε
  have hfeas_radpo : IsRADPOFeasible P u umax α a_eps (inducedCert u umax C a_eps) :=
    isRADPOFeasible_inducedCert hu humax hfeas a_eps
  calc racpoObj P.fst u umax w C - ε
      ≤ rieszIntegralExt P.fst (fun x ↦ racpoPointwiseSup u umax w C x - ε) :=
        rieszIntegralExt_sub_const_ge ε
          ⟨fun _ ↦ 0, integrable_zero X ℝ P.fst, racpoPointwiseSup_nonneg hu humax hw C⟩
          ⟨fun _ ↦ ∑ k : Fin K, w k * umax, integrable_const _,
            racpoPointwiseSup_le_sum_mul_umax hu hw C⟩
    _ ≤ rieszIntegralExt P.fst (fun x ↦ racpoActionVal u umax w C x (a_eps x)) :=
        rieszIntegralExt_mono ha_eps
          ⟨fun _ ↦ -ε, integrable_const (-ε), fun x ↦ by
            linarith [racpoPointwiseSup_nonneg hu humax hw C x]⟩
          ⟨fun _ ↦ ∑ k : Fin K, w k * umax, integrable_const _,
            fun x ↦ racpoActionVal_le_sum_mul_umax hu hw C x (a_eps x)⟩
    _ = radpoObj P.fst w (inducedCert u umax C a_eps) :=
        (radpoObj_inducedCert_eq_rieszIntegralExt_racpoActionVal P.fst hu humax hw C a_eps).symm
    _ ≤ radpoOpt P u umax α w :=
        le_radpoOpt_of_isRADPOFeasible hw hfeas_radpo

/-- The $\mathrm{RA\text{-}CPO}$ objective of any feasible nested prediction-set family $C$ is at
most $\mathrm{radpoOpt}$. -/
theorem racpoObj_le_radpoOpt {X Y A : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure (X × Y)} [IsProbabilityMeasure P] [Nonempty A]
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    {K : ℕ} {α w : Fin K → ℝ} (hw : ∀ k : Fin K, 0 ≤ w k)
    {C : Fin K → X → Set Y} (hfeas : IsRACPOFeasible P α C) :
    racpoObj P.fst u umax w C ≤ radpoOpt P u umax α w := by
  by_contra hlt
  push Not at hlt
  have hε : 0 < (racpoObj P.fst u umax w C - radpoOpt P u umax α w) / 2 := by
    linarith
  have hle := racpoObj_sub_eps_le_radpoOpt hu humax hw hfeas hε
  linarith

/-- Reverse optimal-value inequality: the $\mathrm{RA\text{-}CPO}(\boldsymbol{\alpha})$ optimal
value is at most the $\mathrm{RA\text{-}DPO}(\boldsymbol{\alpha})$ optimal value. -/
theorem racpoOpt_le_radpoOpt {X Y A : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) [IsProbabilityMeasure P] [Nonempty A]
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    {K : ℕ} {α w : Fin K → ℝ} (hα : ∀ k : Fin K, 0 ≤ α k) (hw : ∀ k : Fin K, 0 ≤ w k) :
    racpoOpt P u umax α w ≤ radpoOpt P u umax α w := by
  rw [racpoOpt_le_iff hu humax hα hw]
  intro C hfeas
  exact racpoObj_le_radpoOpt hu humax hw hfeas

/-! ### Optimal-Value Equivalence and Optimal Solution Correspondences -/

/-- Exact optimal-value equivalence between multi-level risk-averse decision policy optimization
$\mathrm{RA\text{-}DPO}(\boldsymbol{\alpha})$ and nested prediction-set optimization
$\mathrm{RA\text{-}CPO}(\boldsymbol{\alpha})$. -/
theorem radpoOpt_eq_racpoOpt {X Y A : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) [IsProbabilityMeasure P] [Nonempty A]
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    {K : ℕ} {α w : Fin K → ℝ} (hα : ∀ k : Fin K, 0 ≤ α k) (hw : ∀ k : Fin K, 0 ≤ w k) :
    radpoOpt P u umax α w = racpoOpt P u umax α w :=
  le_antisymm (radpoOpt_le_racpoOpt P hu humax hα hw) (racpoOpt_le_radpoOpt P hu humax hα hw)

/-- Optimality of a nested prediction-set family $C_1^*, \dots, C_K^*$ for
$\mathrm{RA\text{-}CPO}(\boldsymbol{\alpha})$. -/
def IsRACPOOptimal {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) (u : A → Y → ℝ) (umax : ℝ)
    {K : ℕ} (α w : Fin K → ℝ) (C : Fin K → X → Set Y) : Prop :=
  IsRACPOFeasible P α C ∧ racpoObj P.fst u umax w C = racpoOpt P u umax α w

theorem isRACPOOptimal_def {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) (u : A → Y → ℝ) (umax : ℝ)
    {K : ℕ} (α w : Fin K → ℝ) (C : Fin K → X → Set Y) :
    IsRACPOOptimal P u umax α w C =
      (IsRACPOFeasible P α C ∧ racpoObj P.fst u umax w C = racpoOpt P u umax α w) := by
  rfl

@[simp, grind =]
theorem isRACPOOptimal_iff {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure (X × Y)} {u : A → Y → ℝ} {umax : ℝ}
    {K : ℕ} {α w : Fin K → ℝ} {C : Fin K → X → Set Y} :
    IsRACPOOptimal P u umax α w C ↔
      IsRACPOFeasible P α C ∧ racpoObj P.fst u umax w C = racpoOpt P u umax α w :=
  Iff.rfl

/-- Forward optimal-solution correspondence: if $(a^*, \nu_1^*, \dots, \nu_K^*)$ solves
$\mathrm{RA\text{-}DPO}(\boldsymbol{\alpha})$, then the utility superlevel sets
$C_k^*(x) = \{y \in \mathcal{Y} : u(a^*(x), y) \ge \nu_k^*(x)\}$ solve
$\mathrm{RA\text{-}CPO}(\boldsymbol{\alpha})$ and achieve the exact same objective value. -/
theorem isRACPOOptimal_inducedPredSet {X Y A : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure (X × Y)} [IsProbabilityMeasure P]
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    {K : ℕ} {α w : Fin K → ℝ} (hα : ∀ k : Fin K, 0 ≤ α k) (hw : ∀ k : Fin K, 0 ≤ w k)
    {a : X → A} {ν : Fin K → X → ℝ}
    (hopt : IsRADPOOptimal P u umax α w a ν) :
    IsRACPOOptimal P u umax α w (inducedPredSet u a ν) ∧
      racpoObj P.fst u umax w (inducedPredSet u a ν) = radpoObj P.fst w ν := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure P.fst
  have : Nonempty A := ⟨a (Classical.arbitrary X)⟩
  rcases isRADPOOptimal_iff.mp hopt with ⟨hfeas, hval⟩
  have hfeas_cpo : IsRACPOFeasible P α (inducedPredSet u a ν) :=
    isRACPOFeasible_inducedPredSet hfeas
  have hle₁ : radpoObj P.fst w ν ≤ racpoObj P.fst u umax w (inducedPredSet u a ν) :=
    radpoObj_le_racpoObj_inducedPredSet hu hw hfeas
  have hle₂ : racpoObj P.fst u umax w (inducedPredSet u a ν) ≤ racpoOpt P u umax α w :=
    le_racpoOpt_of_isRACPOFeasible hu humax hw hfeas_cpo
  have heq_opt : radpoOpt P u umax α w = racpoOpt P u umax α w :=
    radpoOpt_eq_racpoOpt P hu humax hα hw
  have hval_cpo : racpoObj P.fst u umax w (inducedPredSet u a ν) = racpoOpt P u umax α w := by
    linarith
  exact ⟨⟨hfeas_cpo, hval_cpo⟩, by linarith⟩

/-- Reverse optimal-solution correspondence: if $(C_1^*, \dots, C_K^*)$ solves
$\mathrm{RA\text{-}CPO}(\boldsymbol{\alpha})$ and $a^* : \mathcal{X} \to \mathcal{A}$ is a
pointwise worst-case utility maximizer
$a^*(x) \in \arg\max_{a \in \mathcal{A}} \sum_{k=1}^K w_k \inf_{y \in C_k^*(x)} u(a, y)$, then
$(a^*, \nu_1^*, \dots, \nu_K^*)$ with $\nu_k^*(x) = \inf_{y \in C_k^*(x)} u(a^*(x), y)$ solves
$\mathrm{RA\text{-}DPO}(\boldsymbol{\alpha})$ and achieves the exact same objective value. -/
theorem isRADPOOptimal_inducedCert_of_isMax {X Y A : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure (X × Y)} [IsProbabilityMeasure P]
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    {K : ℕ} {α w : Fin K → ℝ} (hα : ∀ k : Fin K, 0 ≤ α k) (hw : ∀ k : Fin K, 0 ≤ w k)
    {C : Fin K → X → Set Y} (hopt : IsRACPOOptimal P u umax α w C)
    {a : X → A}
    (hmax : ∀ (x : X) (a' : A),
      racpoActionVal u umax w C x a' ≤ racpoActionVal u umax w C x (a x)) :
    IsRADPOOptimal P u umax α w a (inducedCert u umax C a) ∧
      radpoObj P.fst w (inducedCert u umax C a) = racpoObj P.fst u umax w C := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure P.fst
  have : Nonempty A := ⟨a (Classical.arbitrary X)⟩
  rcases hopt with ⟨hfeas_cpo, hval_cpo⟩
  have hfeas_dpo : IsRADPOFeasible P u umax α a (inducedCert u umax C a) :=
    isRADPOFeasible_inducedCert hu humax hfeas_cpo a
  have hobj_eq : radpoObj P.fst w (inducedCert u umax C a) = racpoObj P.fst u umax w C :=
    radpoObj_inducedCert_eq_racpoObj_of_isMax P.fst hu humax hw C hmax
  have heq_opt : radpoOpt P u umax α w = racpoOpt P u umax α w :=
    radpoOpt_eq_racpoOpt P hu humax hα hw
  exact ⟨isRADPOOptimal_iff.mpr ⟨hfeas_dpo, by rw [hobj_eq, hval_cpo, heq_opt]⟩, hobj_eq⟩

/-- Specialization of the reverse optimal-solution correspondence when the induced certificates are
$P_X$-integrable, expressing the shared optimal value directly as the weighted sum of Bochner
integrals $\sum_{k=1}^K w_k \int \nu_k^*(x)\,dP_X(x)$. -/
theorem isRADPOOptimal_inducedCert_of_isMax_of_integrable {X Y A : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure (X × Y)} [IsProbabilityMeasure P]
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    {K : ℕ} {α w : Fin K → ℝ} (hα : ∀ k : Fin K, 0 ≤ α k) (hw : ∀ k : Fin K, 0 ≤ w k)
    {C : Fin K → X → Set Y} (hopt : IsRACPOOptimal P u umax α w C)
    {a : X → A}
    (hmax : ∀ (x : X) (a' : A),
      racpoActionVal u umax w C x a' ≤ racpoActionVal u umax w C x (a x))
    (hint : ∀ k : Fin K, Integrable (inducedCert u umax C a k) P.fst) :
    IsRADPOOptimal P u umax α w a (inducedCert u umax C a) ∧
      ∑ k : Fin K, w k * ∫ x, inducedCert u umax C a k x ∂P.fst =
        racpoObj P.fst u umax w C := by
  obtain ⟨hopt_dpo, hobj⟩ := isRADPOOptimal_inducedCert_of_isMax hu humax hα hw hopt hmax
  rw [radpoObj_eq_sum_mul_integral w hint] at hobj
  exact ⟨hopt_dpo, hobj⟩

/-- Single-level ($K = 1$) specialization of the reverse optimal-solution correspondence. -/
theorem isRADPOOptimal_inducedCert_of_isMax_fin_one {X Y A : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure (X × Y)} [IsProbabilityMeasure P]
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    {α w : Fin 1 → ℝ} (hα : ∀ k : Fin 1, 0 ≤ α k) (hw : ∀ k : Fin 1, 0 ≤ w k)
    {C : Fin 1 → X → Set Y} (hopt : IsRACPOOptimal P u umax α w C)
    {a : X → A}
    (hmax : ∀ (x : X) (a' : A),
      racpoActionVal u umax w C x a' ≤ racpoActionVal u umax w C x (a x)) :
    IsRADPOOptimal P u umax α w a (inducedCert u umax C a) :=
  (isRADPOOptimal_inducedCert_of_isMax hu humax hα hw hopt hmax).1

/-- Full equivalence of $\mathrm{RA\text{-}DPO}(\boldsymbol{\alpha})$ and
$\mathrm{RA\text{-}CPO}(\boldsymbol{\alpha})$: the two problems share the same optimal value, any
optimal solution $(a^*, \nu^*)$ of $\mathrm{RA\text{-}DPO}(\boldsymbol{\alpha})$ induces an optimal
nested prediction-set family $C_k^*(x) = \{y \in \mathcal{Y} : u(a^*(x), y) \ge \nu_k^*(x)\}$ of
$\mathrm{RA\text{-}CPO}(\boldsymbol{\alpha})$, and any optimal nested prediction-set family $C^*$
of $\mathrm{RA\text{-}CPO}(\boldsymbol{\alpha})$ together with a pointwise worst-case utility
maximizer $a^*(x)$ induces an optimal solution $(a^*, \nu^*)$ of
$\mathrm{RA\text{-}DPO}(\boldsymbol{\alpha})$. -/
theorem proposition_one_equivalence {X Y A : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) [IsProbabilityMeasure P] [Nonempty A]
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    {K : ℕ} {α w : Fin K → ℝ} (hα : IsOutageLevelSeq α) (hw : IsSimplexWeight w) :
    radpoOpt P u umax α w = racpoOpt P u umax α w ∧
      (∀ (a : X → A) (ν : Fin K → X → ℝ),
        IsRADPOOptimal P u umax α w a ν →
          IsRACPOOptimal P u umax α w (inducedPredSet u a ν)) ∧
      (∀ (C : Fin K → X → Set Y) (a : X → A),
        IsRACPOOptimal P u umax α w C →
        (∀ (x : X) (a' : A),
          racpoActionVal u umax w C x a' ≤ racpoActionVal u umax w C x (a x)) →
          IsRADPOOptimal P u umax α w a (inducedCert u umax C a)) :=
  ⟨radpoOpt_eq_racpoOpt P hu humax hα.nonneg hw.nonneg,
    fun _ _ hopt ↦ (isRACPOOptimal_inducedPredSet hu humax hα.nonneg hw.nonneg hopt).1,
    fun _ _ hopt hmax ↦
      (isRADPOOptimal_inducedCert_of_isMax hu humax hα.nonneg hw.nonneg hopt hmax).1⟩

end Papers.arxiv_2609_11524
