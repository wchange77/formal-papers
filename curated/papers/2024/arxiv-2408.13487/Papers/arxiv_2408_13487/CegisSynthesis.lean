module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Cao, Liyong Lin, Lele Li, "Towards
   Automatic Linearization via SMT Solving", arXiv:2408.13487 (v1),
   https://arxiv.org/abs/2408.13487v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_13487.LinearizablePredicate
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi

import Mathlib.Tactic.Linarith

/-!
# Counterexample Refutation and CEGIS Synthesis for Linearizable Predicates

Formalization of the counterexample refutation characterization and Counter-Example Guided Inductive
Synthesis (CEGIS) framework from Section 2.2 ("Methodology") of Jian Cao, Liyong Lin, and Lele Li,
*"Towards Automatic Linearization via SMT Solving"*, `arXiv:2408.13487v1`
(`ijcai19-multiauthor.tex`, lines 256–279).

Given a domain box $D = D_0 \times \dots \times D_{m-1} \subseteq \mathbb{R}^m$, a predicate
$\Phi : \mathbb{R}^m \to \mathrm{Prop}$, and a finite sample set $S \subseteq D$, each CEGIS
iteration synthesizes a candidate $(l, k)$-reduction
$\mathbf{X} \in \mathbb{R}^{l \times (m + k + 1)}$ on $S$ and checks for a counterexample
$\mathbf{y} \in D$ refuting $\mathbf{X}$. When no counterexample exists, $\mathbf{X}$ is verified
on all of $D$; when a counterexample $\mathbf{y}$ is found, $\mathbf{y} \notin S$, so adding
$\mathbf{y}$ strictly enlarges $S$ (terminating on finite domains). If no candidate exists on $S$,
incrementing $(l, k)$ diagonally eventually reaches a feasible pair whenever $\Phi$ is
linearizable, and minimizing any coordinate-monotone cost yields a Pareto-minimal reduction.

## Main declarations

- **Finite-sample reduction finding**: `SolvesReductionFinding`, `solvesReductionFinding_def`,
  `solvesReductionFinding_iff`, `solvesReductionFinding_mono`,
  `IsLKReduction.solvesReductionFinding`.
- **Counterexamples and refutation equivalences**: `IsCounterexampleOn`, `isCounterexampleOn_def`,
  `isCounterexampleOn_iff`, `IsCounterexample`, `isCounterexample_def`, `isCounterexample_iff`,
  `IsLiteralCounterexample`, `isLiteralCounterexample_def`, `isLiteralCounterexample_iff`,
  `isReductionOn_iff_not_exists_isCounterexampleOn`,
  `isLKReduction_iff_not_exists_isCounterexample`,
  `isLiteralLKReduction_iff_not_exists_isLiteralCounterexample`,
  `IsLiteralCounterexample.isCounterexample`, `isLiteralCounterexample_zero_iff`.
- **CEGIS progress, soundness, and infeasibility certificates**:
  `not_mem_of_solvesReductionFinding_of_isCounterexampleOn`,
  `not_mem_of_solvesReductionFinding_of_isCounterexample`,
  `card_insert_lt_of_isCounterexample`, `cegis_verified_of_no_counterexample`,
  `not_isLKLinearizable_of_no_reductionFinding`.
- **Finite-domain CEGIS termination and completeness**: `cegisSolve`, `cegisSolve_sound`,
  `cegisSolve_complete_none`, `cegisSolve_isSome_iff`, `domainBox_finset`,
  `domainBox_finset_def`, `mem_domainBox_finset_iff`, `coe_domainBox_finset`, `cegisSolveBox`,
  `cegisSolveBox_def`, `cegisSolveBox_sound`, `cegisSolveBox_complete_none`,
  `cegisSolveBox_isSome_iff`.
- **Diagonal incrementation and optimal reduction synthesis**:
  `exists_diagonal_lkLinearizable_of_isLinearizable`, `IsStrictCoordMonotone`,
  `isStrictCoordMonotone_def`, `isStrictCoordMonotone_iff`, `isStrictCoordMonotone_add`,
  `exists_optimal_lkLinearizable_of_isLinearizable`,
  `pareto_minimal_of_optimal_lkLinearizable`, `exists_totalSize_optimal_lkLinearizable`.

## Source correspondence

Corresponds to Section 2.2 ("Methodology", lines 256–279) of
`ijcai19-multiauthor.tex` (`arXiv:2408.13487v1`):

- **Counterexample condition** (lines 256–260): `IsCounterexampleOn`, `IsCounterexample`, and the
  literal formula `IsLiteralCounterexample`.
- **Formula 1 (Reduction Finding)** (lines 263–269): `SolvesReductionFinding`,
  `solvesReductionFinding_mono`, `IsLKReduction.solvesReductionFinding`,
  `not_isLKLinearizable_of_no_reductionFinding`.
- **Formula 2 (Reduction Refutation)** (lines 270–276):
  `isReductionOn_iff_not_exists_isCounterexampleOn`,
  `isLKReduction_iff_not_exists_isCounterexample`,
  `isLiteralLKReduction_iff_not_exists_isLiteralCounterexample`,
  `not_mem_of_solvesReductionFinding_of_isCounterexample`, `card_insert_lt_of_isCounterexample`,
  `cegis_verified_of_no_counterexample`.
- **Finite-domain CEGIS loop and diagonal incrementation** (lines 269, 275–276): `cegisSolve`,
  `cegisSolve_sound`, `cegisSolve_complete_none`, `cegisSolve_isSome_iff`, `cegisSolveBox`,
  `exists_diagonal_lkLinearizable_of_isLinearizable`.
- **Remark 4 (Optimal reduction synthesis)** (lines 277–279): `IsStrictCoordMonotone`,
  `exists_optimal_lkLinearizable_of_isLinearizable`,
  `pareto_minimal_of_optimal_lkLinearizable`, `exists_totalSize_optimal_lkLinearizable`.

## Formalization Notes

1. **Quantifier placement in Formula 2 (lines 258 and 273)**: Matching Definition 1, the
   compiled preprint places $\bigwedge_{\mathbf{u} \in \{0,1\}^k}$ outside the disjunction
   $(\Phi(\mathbf{y}) \wedge \bigvee_{i=1}^l \mathbf{X}[i:][\mathbf{y}, \mathbf{u}, 1]^T > 0)
   \vee (\neg \Phi(\mathbf{y}) \wedge \mathbf{X}[\mathbf{y}, \mathbf{u}, 1]^T \le \mathbf{0})$
   (`IsLiteralCounterexample`), which negates `IsLiteralLKReduction`
   (`isLiteralLKReduction_iff_not_exists_isLiteralCounterexample`). For `IsLKReduction`, the
   exact negation (`isLKReduction_iff_not_exists_isCounterexample`) has
   $\forall \mathbf{u} \in \{0,1\}^k$ in the $\Phi(\mathbf{y})$ branch and
   $\exists \mathbf{u} \in \{0,1\}^k$ in the $\neg \Phi(\mathbf{y})$ branch (`IsCounterexample`).
   Because $\{0,1\}^k$ is inhabited by $\mathbf{0}$, every `IsLiteralCounterexample` is an
   `IsCounterexample` (`IsLiteralCounterexample.isCounterexample`), and both coincide when $k = 0$
   (`isLiteralCounterexample_zero_iff`).
-/

@[expose] public section

namespace Papers.arxiv_2408_13487

open scoped Matrix

/-! ### Finite-sample reduction finding -/

section ReductionFinding

/-- A matrix `X : Matrix (Fin l) (Fin (m + k + 1)) ℝ` solves the finite-sample reduction-finding
problem on `S : Finset (Fin m → ℝ)` for predicate `Φ` if `X` is an `(l, k)`-reduction of `Φ` on
`(S : Set (Fin m → ℝ))`. -/
def SolvesReductionFinding {m l k : ℕ} (S : Finset (Fin m → ℝ)) (Φ : (Fin m → ℝ) → Prop)
    (X : Matrix (Fin l) (Fin (m + k + 1)) ℝ) : Prop :=
  IsReductionOn (S : Set (Fin m → ℝ)) Φ l k X

/-- Definitional equality for `SolvesReductionFinding`. -/
lemma solvesReductionFinding_def {m l k : ℕ} (S : Finset (Fin m → ℝ))
    (Φ : (Fin m → ℝ) → Prop) (X : Matrix (Fin l) (Fin (m + k + 1)) ℝ) :
    SolvesReductionFinding S Φ X = IsReductionOn (S : Set (Fin m → ℝ)) Φ l k X :=
  rfl

/-- Unfolding lemma for `SolvesReductionFinding`. -/
@[simp, grind =]
lemma solvesReductionFinding_iff {m l k : ℕ} {S : Finset (Fin m → ℝ)}
    {Φ : (Fin m → ℝ) → Prop} {X : Matrix (Fin l) (Fin (m + k + 1)) ℝ} :
    SolvesReductionFinding S Φ X ↔
      ∀ y ∈ S, Φ y ↔ ∃ u : Fin k → ℝ, IsBinaryTuple u ∧ SatisfiesMatrixIneq X y u := by
  simp only [solvesReductionFinding_def, isReductionOn_iff, Finset.mem_coe]

/-- Antitonicity of `SolvesReductionFinding` in the sample set `S`: any candidate reduction on
`S₂` also works on every subset `S₁ ⊆ S₂`. -/
theorem solvesReductionFinding_mono {m l k : ℕ} {S₁ S₂ : Finset (Fin m → ℝ)}
    {Φ : (Fin m → ℝ) → Prop} {X : Matrix (Fin l) (Fin (m + k + 1)) ℝ}
    (hS : S₁ ⊆ S₂) :
    SolvesReductionFinding S₂ Φ X → SolvesReductionFinding S₁ Φ X := by
  rw [solvesReductionFinding_iff, solvesReductionFinding_iff]
  intro h y hy
  exact h y (hS hy)

/-- Every `(l, k)`-reduction `X` of `Φ` on domain box `D` solves the reduction-finding problem on
every finite sample set `S ⊆ domainBox D`. -/
theorem IsLKReduction.solvesReductionFinding {m l k : ℕ} {D : Fin m → Set ℝ}
    {Φ : (Fin m → ℝ) → Prop} {X : Matrix (Fin l) (Fin (m + k + 1)) ℝ}
    {S : Finset (Fin m → ℝ)} (hSD : (S : Set (Fin m → ℝ)) ⊆ domainBox D)
    (h : IsLKReduction D Φ l k X) :
    SolvesReductionFinding S Φ X := by
  rw [solvesReductionFinding_iff]
  rw [isLKReduction_iff] at h
  intro y hy
  exact h y (hSD hy)

end ReductionFinding

/-! ### Counterexamples and refutation equivalences -/

section Counterexamples

/-- A point `y : Fin m → ℝ` is a counterexample to candidate reduction `X` for predicate `Φ` on
set `U` if `y ∈ U` and either `Φ y` holds while every binary tuple `u ∈ {0, 1}^k` violates at
least one row of `X *ᵥ augVec y u ≤ 0`, or `¬ Φ y` holds while some `u ∈ {0, 1}^k` satisfies
`X *ᵥ augVec y u ≤ 0`. -/
def IsCounterexampleOn {m l k : ℕ} (U : Set (Fin m → ℝ)) (Φ : (Fin m → ℝ) → Prop)
    (X : Matrix (Fin l) (Fin (m + k + 1)) ℝ) (y : Fin m → ℝ) : Prop :=
  y ∈ U ∧
    ((Φ y ∧ ∀ u : Fin k → ℝ, IsBinaryTuple u → ∃ i : Fin l, 0 < (X *ᵥ augVec y u) i) ∨
      (¬ Φ y ∧ ∃ u : Fin k → ℝ, IsBinaryTuple u ∧ SatisfiesMatrixIneq X y u))

/-- Definitional equality for `IsCounterexampleOn`. -/
lemma isCounterexampleOn_def {m l k : ℕ} (U : Set (Fin m → ℝ)) (Φ : (Fin m → ℝ) → Prop)
    (X : Matrix (Fin l) (Fin (m + k + 1)) ℝ) (y : Fin m → ℝ) :
    IsCounterexampleOn U Φ X y =
      (y ∈ U ∧
        ((Φ y ∧ ∀ u : Fin k → ℝ, IsBinaryTuple u → ∃ i : Fin l, 0 < (X *ᵥ augVec y u) i) ∨
          (¬ Φ y ∧ ∃ u : Fin k → ℝ, IsBinaryTuple u ∧ SatisfiesMatrixIneq X y u))) :=
  rfl

/-- Unfolding lemma for `IsCounterexampleOn`. -/
@[simp, grind =]
lemma isCounterexampleOn_iff {m l k : ℕ} {U : Set (Fin m → ℝ)} {Φ : (Fin m → ℝ) → Prop}
    {X : Matrix (Fin l) (Fin (m + k + 1)) ℝ} {y : Fin m → ℝ} :
    IsCounterexampleOn U Φ X y ↔
      y ∈ U ∧
        ((Φ y ∧ ∀ u : Fin k → ℝ, IsBinaryTuple u → ∃ i : Fin l, 0 < (X *ᵥ augVec y u) i) ∨
          (¬ Φ y ∧ ∃ u : Fin k → ℝ, IsBinaryTuple u ∧ SatisfiesMatrixIneq X y u)) :=
  Iff.rfl

/-- A point `y : Fin m → ℝ` is a counterexample to candidate reduction `X` for predicate `Φ` on
domain box `D` if `IsCounterexampleOn (domainBox D) Φ X y` holds. -/
def IsCounterexample {m l k : ℕ} (D : Fin m → Set ℝ) (Φ : (Fin m → ℝ) → Prop)
    (X : Matrix (Fin l) (Fin (m + k + 1)) ℝ) (y : Fin m → ℝ) : Prop :=
  IsCounterexampleOn (domainBox D) Φ X y

/-- Definitional equality for `IsCounterexample`. -/
lemma isCounterexample_def {m l k : ℕ} (D : Fin m → Set ℝ) (Φ : (Fin m → ℝ) → Prop)
    (X : Matrix (Fin l) (Fin (m + k + 1)) ℝ) (y : Fin m → ℝ) :
    IsCounterexample D Φ X y = IsCounterexampleOn (domainBox D) Φ X y :=
  rfl

/-- Unfolding lemma for `IsCounterexample`. -/
@[simp, grind =]
lemma isCounterexample_iff {m l k : ℕ} {D : Fin m → Set ℝ} {Φ : (Fin m → ℝ) → Prop}
    {X : Matrix (Fin l) (Fin (m + k + 1)) ℝ} {y : Fin m → ℝ} :
    IsCounterexample D Φ X y ↔
      y ∈ domainBox D ∧
        ((Φ y ∧ ∀ u : Fin k → ℝ, IsBinaryTuple u → ∃ i : Fin l, 0 < (X *ᵥ augVec y u) i) ∨
          (¬ Φ y ∧ ∃ u : Fin k → ℝ, IsBinaryTuple u ∧ SatisfiesMatrixIneq X y u)) :=
  Iff.rfl

/-- The literal counterexample condition with the universal quantifier over binary tuples
`u ∈ {0, 1}^k` placed outside the disjunction. -/
def IsLiteralCounterexample {m l k : ℕ} (D : Fin m → Set ℝ) (Φ : (Fin m → ℝ) → Prop)
    (X : Matrix (Fin l) (Fin (m + k + 1)) ℝ) (y : Fin m → ℝ) : Prop :=
  y ∈ domainBox D ∧
    ∀ u : Fin k → ℝ, IsBinaryTuple u →
      (Φ y ∧ ∃ i : Fin l, 0 < (X *ᵥ augVec y u) i) ∨
        (¬ Φ y ∧ SatisfiesMatrixIneq X y u)

/-- Definitional equality for `IsLiteralCounterexample`. -/
lemma isLiteralCounterexample_def {m l k : ℕ} (D : Fin m → Set ℝ) (Φ : (Fin m → ℝ) → Prop)
    (X : Matrix (Fin l) (Fin (m + k + 1)) ℝ) (y : Fin m → ℝ) :
    IsLiteralCounterexample D Φ X y =
      (y ∈ domainBox D ∧
        ∀ u : Fin k → ℝ, IsBinaryTuple u →
          (Φ y ∧ ∃ i : Fin l, 0 < (X *ᵥ augVec y u) i) ∨
            (¬ Φ y ∧ SatisfiesMatrixIneq X y u)) :=
  rfl

/-- Unfolding lemma for `IsLiteralCounterexample`. -/
@[simp, grind =]
lemma isLiteralCounterexample_iff {m l k : ℕ} {D : Fin m → Set ℝ} {Φ : (Fin m → ℝ) → Prop}
    {X : Matrix (Fin l) (Fin (m + k + 1)) ℝ} {y : Fin m → ℝ} :
    IsLiteralCounterexample D Φ X y ↔
      y ∈ domainBox D ∧
        ∀ u : Fin k → ℝ, IsBinaryTuple u →
          (Φ y ∧ ∃ i : Fin l, 0 < (X *ᵥ augVec y u) i) ∨
            (¬ Φ y ∧ SatisfiesMatrixIneq X y u) :=
  Iff.rfl

/-- A matrix `X` is an `(l, k)`-reduction of `Φ` on `U` iff no counterexample `y` exists on
`U`. -/
theorem isReductionOn_iff_not_exists_isCounterexampleOn {m l k : ℕ}
    {U : Set (Fin m → ℝ)} {Φ : (Fin m → ℝ) → Prop}
    {X : Matrix (Fin l) (Fin (m + k + 1)) ℝ} :
    IsReductionOn U Φ l k X ↔ ¬ ∃ y, IsCounterexampleOn U Φ X y := by
  classical
  rw [isReductionOn_iff]
  simp only [isCounterexampleOn_iff, not_exists, not_and]
  refine forall₂_congr fun y _ ↦ ?_
  by_cases hΦ : Φ y <;> simp [hΦ]

/-- A matrix `X` is an `(l, k)`-reduction of `Φ` on domain box `D` iff no counterexample `y`
exists on `D`. -/
theorem isLKReduction_iff_not_exists_isCounterexample {m l k : ℕ}
    {D : Fin m → Set ℝ} {Φ : (Fin m → ℝ) → Prop}
    {X : Matrix (Fin l) (Fin (m + k + 1)) ℝ} :
    IsLKReduction D Φ l k X ↔ ¬ ∃ y, IsCounterexample D Φ X y := by
  rw [isLKReduction_def]
  simp only [isCounterexample_def]
  exact isReductionOn_iff_not_exists_isCounterexampleOn

/-- A matrix `X` satisfies the literal reduction condition on `D` iff no literal counterexample
`y` exists on `D`. -/
theorem isLiteralLKReduction_iff_not_exists_isLiteralCounterexample {m l k : ℕ}
    {D : Fin m → Set ℝ} {Φ : (Fin m → ℝ) → Prop}
    {X : Matrix (Fin l) (Fin (m + k + 1)) ℝ} :
    IsLiteralLKReduction D Φ l k X ↔ ¬ ∃ y, IsLiteralCounterexample D Φ X y := by
  classical
  rw [isLiteralLKReduction_def]
  simp only [isLiteralCounterexample_iff, not_exists, not_and]
  refine forall₂_congr fun y _ ↦ ?_
  by_cases hΦ : Φ y <;> simp [hΦ]

/-- Every literal counterexample is a counterexample in the intended sense, because `0` is a
binary tuple. -/
theorem IsLiteralCounterexample.isCounterexample {m l k : ℕ}
    {D : Fin m → Set ℝ} {Φ : (Fin m → ℝ) → Prop}
    {X : Matrix (Fin l) (Fin (m + k + 1)) ℝ} {y : Fin m → ℝ}
    (h : IsLiteralCounterexample D Φ X y) :
    IsCounterexample D Φ X y := by
  classical
  rw [isLiteralCounterexample_iff] at h
  rw [isCounterexample_iff]
  refine ⟨h.1, ?_⟩
  by_cases hΦ : Φ y
  · left
    refine ⟨hΦ, fun u hu ↦ ?_⟩
    rcases h.2 u hu with ⟨_, hi⟩ | ⟨hnΦ, _⟩
    · exact hi
    · exact False.elim (hnΦ hΦ)
  · right
    refine ⟨hΦ, 0, isBinaryTuple_zero, ?_⟩
    rcases h.2 0 isBinaryTuple_zero with ⟨hΦ', _⟩ | ⟨_, hsat⟩
    · exact False.elim (hΦ hΦ')
    · exact hsat

/-- When `k = 0`, `IsLiteralCounterexample` coincides with `IsCounterexample`. -/
theorem isLiteralCounterexample_zero_iff {m l : ℕ}
    {D : Fin m → Set ℝ} {Φ : (Fin m → ℝ) → Prop}
    {X : Matrix (Fin l) (Fin (m + 0 + 1)) ℝ} {y : Fin m → ℝ} :
    IsLiteralCounterexample D Φ X y ↔ IsCounterexample D Φ X y := by
  constructor
  · exact IsLiteralCounterexample.isCounterexample
  · intro h
    rw [isCounterexample_iff] at h
    rw [isLiteralCounterexample_iff]
    refine ⟨h.1, fun u _ ↦ ?_⟩
    have hu0 : u = 0 := Subsingleton.elim u 0
    subst hu0
    rcases h.2 with ⟨hΦ, hpos⟩ | ⟨hnΦ, v, _, hsat⟩
    · exact Or.inl ⟨hΦ, hpos 0 isBinaryTuple_zero⟩
    · exact Or.inr ⟨hnΦ, Subsingleton.elim v 0 ▸ hsat⟩

end Counterexamples

/-! ### CEGIS progress, soundness, and infeasibility certificates -/

section CegisProgress

private lemma not_iff_of_isCounterexampleOn {m l k : ℕ} {U : Set (Fin m → ℝ)}
    {Φ : (Fin m → ℝ) → Prop} {X : Matrix (Fin l) (Fin (m + k + 1)) ℝ} {y : Fin m → ℝ}
    (hy : IsCounterexampleOn U Φ X y) :
    ¬ (Φ y ↔ ∃ u : Fin k → ℝ, IsBinaryTuple u ∧ SatisfiesMatrixIneq X y u) := by
  rw [isCounterexampleOn_iff] at hy
  rcases hy.2 with ⟨hΦ, hpos⟩ | ⟨hnΦ, u, hu, hsat⟩
  · intro hiff
    obtain ⟨u, hu, hsat⟩ := hiff.mp hΦ
    obtain ⟨i, hi⟩ := hpos u hu
    rw [satisfiesMatrixIneq_iff] at hsat
    linarith [hsat i]
  · intro hiff
    exact hnΦ (hiff.mpr ⟨u, hu, hsat⟩)

/-- Any counterexample `y` refuting a candidate reduction `X` that works on `S` satisfies
`y ∉ S`. -/
theorem not_mem_of_solvesReductionFinding_of_isCounterexampleOn {m l k : ℕ}
    {S : Finset (Fin m → ℝ)} {U : Set (Fin m → ℝ)} {Φ : (Fin m → ℝ) → Prop}
    {X : Matrix (Fin l) (Fin (m + k + 1)) ℝ} {y : Fin m → ℝ}
    (hS : SolvesReductionFinding S Φ X) (hy : IsCounterexampleOn U Φ X y) :
    y ∉ S := by
  rw [solvesReductionFinding_iff] at hS
  intro hyS
  exact not_iff_of_isCounterexampleOn hy (hS y hyS)

/-- Any domain-box counterexample `y` refuting a candidate reduction `X` that works on `S`
satisfies `y ∉ S`. -/
theorem not_mem_of_solvesReductionFinding_of_isCounterexample {m l k : ℕ}
    {S : Finset (Fin m → ℝ)} {D : Fin m → Set ℝ} {Φ : (Fin m → ℝ) → Prop}
    {X : Matrix (Fin l) (Fin (m + k + 1)) ℝ} {y : Fin m → ℝ}
    (hS : SolvesReductionFinding S Φ X) (hy : IsCounterexample D Φ X y) :
    y ∉ S :=
  not_mem_of_solvesReductionFinding_of_isCounterexampleOn hS hy

/-- Inserting a counterexample `y` into `S` strictly increases the cardinality of `S`. -/
theorem card_insert_lt_of_isCounterexample {m l k : ℕ}
    {S : Finset (Fin m → ℝ)} {D : Fin m → Set ℝ} {Φ : (Fin m → ℝ) → Prop}
    {X : Matrix (Fin l) (Fin (m + k + 1)) ℝ} {y : Fin m → ℝ}
    (hS : SolvesReductionFinding S Φ X) (hy : IsCounterexample D Φ X y) :
    S.card < (insert y S).card := by
  classical
  have hyS : y ∉ S := not_mem_of_solvesReductionFinding_of_isCounterexample hS hy
  rw [Finset.card_insert_of_notMem hyS]
  exact Nat.lt_succ_self S.card

/-- When a candidate reduction `X` on `S` admits no counterexample on `D`, `X` is verified to be
an `(l, k)`-reduction of `Φ` on `D`. -/
theorem cegis_verified_of_no_counterexample {m l k : ℕ}
    {S : Finset (Fin m → ℝ)} {D : Fin m → Set ℝ} {Φ : (Fin m → ℝ) → Prop}
    {X : Matrix (Fin l) (Fin (m + k + 1)) ℝ} :
    SolvesReductionFinding S Φ X → (¬ ∃ y, IsCounterexample D Φ X y) →
      IsLKReduction D Φ l k X :=
  fun _ hno ↦ isLKReduction_iff_not_exists_isCounterexample.mpr hno

/-- If `S ⊆ domainBox D` admits no candidate `(l, k)`-reduction, then `Φ` is not
`(l, k)`-linearizable on `D`. -/
theorem not_isLKLinearizable_of_no_reductionFinding {m l k : ℕ}
    {S : Finset (Fin m → ℝ)} {D : Fin m → Set ℝ} {Φ : (Fin m → ℝ) → Prop}
    (hSD : (S : Set (Fin m → ℝ)) ⊆ domainBox D)
    (hno : ¬ ∃ X : Matrix (Fin l) (Fin (m + k + 1)) ℝ, SolvesReductionFinding S Φ X) :
    ¬ IsLKLinearizable D Φ l k := by
  rw [isLKLinearizable_iff]
  rintro ⟨X, hX⟩
  exact hno ⟨X, hX.solvesReductionFinding hSD⟩

end CegisProgress

/-! ### Finite-domain CEGIS termination and completeness -/

section FiniteDomainCegis

private lemma card_sdiff_insert_lt {α : Type*} [DecidableEq α] {U S : Finset α} {y : α}
    (hyU : y ∈ U) (hyS : y ∉ S) :
    (U \ insert y S).card < (U \ S).card := by
  refine Finset.card_lt_card
    ⟨Finset.sdiff_subset_sdiff (Finset.Subset.refl U) (Finset.subset_insert y S), ?_⟩
  intro hsub
  have hy_in : y ∈ U \ S := Finset.mem_sdiff.mpr ⟨hyU, hyS⟩
  have hy_out : y ∈ U \ insert y S := hsub hy_in
  exact (Finset.mem_sdiff.mp hy_out).2 (Finset.mem_insert_self y S)

/-- Noncomputable CEGIS loop over a finite universe `U : Finset (Fin m → ℝ)` starting from
sample subset `S ⊆ U`. At each step it searches for a candidate `(l, k)`-reduction `X` on `S`;
if none exists it returns `none`, and otherwise it searches for a counterexample `y ∈ U` to `X`,
returning `some X` if none exists or recursing on `insert y S`. -/
noncomputable def cegisSolve {m : ℕ} (U : Finset (Fin m → ℝ)) (Φ : (Fin m → ℝ) → Prop)
    (l k : ℕ) (S : Finset (Fin m → ℝ)) (hSU : S ⊆ U) :
    Option (Matrix (Fin l) (Fin (m + k + 1)) ℝ) := by
  classical
  exact
    if hcand : ∃ X : Matrix (Fin l) (Fin (m + k + 1)) ℝ, SolvesReductionFinding S Φ X then
      let X := Classical.choose hcand
      if hcex : ∃ y : Fin m → ℝ, IsCounterexampleOn (U : Set (Fin m → ℝ)) Φ X y then
        let y := Classical.choose hcex
        cegisSolve U Φ l k (insert y S)
          (Finset.insert_subset_iff.mpr ⟨(Classical.choose_spec hcex).1, hSU⟩)
      else
        some X
    else
      none
termination_by (U \ S).card
decreasing_by
  exact card_sdiff_insert_lt (Classical.choose_spec hcex).1
    (not_mem_of_solvesReductionFinding_of_isCounterexampleOn
      (Classical.choose_spec hcand) (Classical.choose_spec hcex))

private lemma cegisSolve_sound_aux {m : ℕ} (U : Finset (Fin m → ℝ)) (Φ : (Fin m → ℝ) → Prop)
    (l k : ℕ) :
    ∀ (n : ℕ) (S : Finset (Fin m → ℝ)) (hSU : S ⊆ U),
      (U \ S).card = n →
      ∀ {X : Matrix (Fin l) (Fin (m + k + 1)) ℝ},
        cegisSolve U Φ l k S hSU = some X → IsReductionOn (U : Set (Fin m → ℝ)) Φ l k X := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hSU hn X hsome
    rw [cegisSolve] at hsome
    split_ifs at hsome with hcand
    dsimp only at hsome
    split_ifs at hsome with hcex
    · refine ih (U \ insert (Classical.choose hcex) S).card ?_
        (insert (Classical.choose hcex) S) _ rfl hsome
      rw [← hn]
      exact card_sdiff_insert_lt (Classical.choose_spec hcex).1
        (not_mem_of_solvesReductionFinding_of_isCounterexampleOn
          (Classical.choose_spec hcand) (Classical.choose_spec hcex))
    · injection hsome with hX
      subst hX
      exact isReductionOn_iff_not_exists_isCounterexampleOn.mpr hcex

/-- Soundness of `cegisSolve`: whenever `cegisSolve U Φ l k S hSU = some X`, `X` is an
`(l, k)`-reduction of `Φ` on `(U : Set (Fin m → ℝ))`. -/
theorem cegisSolve_sound {m : ℕ} {U : Finset (Fin m → ℝ)} {Φ : (Fin m → ℝ) → Prop}
    {l k : ℕ} {S : Finset (Fin m → ℝ)} {hSU : S ⊆ U}
    {X : Matrix (Fin l) (Fin (m + k + 1)) ℝ}
    (h : cegisSolve U Φ l k S hSU = some X) :
    IsReductionOn (U : Set (Fin m → ℝ)) Φ l k X :=
  cegisSolve_sound_aux U Φ l k (U \ S).card S hSU rfl h

private lemma isReductionOn_subset {m l k : ℕ} {U₁ U₂ : Set (Fin m → ℝ)}
    {Φ : (Fin m → ℝ) → Prop} {X : Matrix (Fin l) (Fin (m + k + 1)) ℝ}
    (hU : U₁ ⊆ U₂) (h : IsReductionOn U₂ Φ l k X) :
    IsReductionOn U₁ Φ l k X := by
  rw [isReductionOn_iff] at h ⊢
  intro y hy
  exact h y (hU hy)

private lemma cegisSolve_complete_none_aux {m : ℕ} (U : Finset (Fin m → ℝ))
    (Φ : (Fin m → ℝ) → Prop) (l k : ℕ) :
    ∀ (n : ℕ) (S : Finset (Fin m → ℝ)) (hSU : S ⊆ U),
      (U \ S).card = n →
      cegisSolve U Φ l k S hSU = none →
      ¬ ∃ X : Matrix (Fin l) (Fin (m + k + 1)) ℝ, IsReductionOn (U : Set (Fin m → ℝ)) Φ l k X := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hSU hn hnone
    rw [cegisSolve] at hnone
    split_ifs at hnone with hcand
    · dsimp only at hnone
      split_ifs at hnone with hcex
      refine ih (U \ insert (Classical.choose hcex) S).card ?_
        (insert (Classical.choose hcex) S) _ rfl hnone
      rw [← hn]
      exact card_sdiff_insert_lt (Classical.choose_spec hcex).1
        (not_mem_of_solvesReductionFinding_of_isCounterexampleOn
          (Classical.choose_spec hcand) (Classical.choose_spec hcex))
    · rintro ⟨X, hX⟩
      simp only [solvesReductionFinding_def] at hcand
      exact hcand ⟨X, isReductionOn_subset (Finset.coe_subset.mpr hSU) hX⟩

/-- Completeness of `cegisSolve`: whenever `cegisSolve U Φ l k S hSU = none`, no
`(l, k)`-reduction of `Φ` exists on `(U : Set (Fin m → ℝ))`. -/
theorem cegisSolve_complete_none {m : ℕ} {U : Finset (Fin m → ℝ)}
    {Φ : (Fin m → ℝ) → Prop} {l k : ℕ} {S : Finset (Fin m → ℝ)} {hSU : S ⊆ U}
    (h : cegisSolve U Φ l k S hSU = none) :
    ¬ ∃ X : Matrix (Fin l) (Fin (m + k + 1)) ℝ, IsReductionOn (U : Set (Fin m → ℝ)) Φ l k X :=
  cegisSolve_complete_none_aux U Φ l k (U \ S).card S hSU rfl h

/-- Decision characterization of `cegisSolve`: `(cegisSolve U Φ l k S hSU).isSome` holds iff an
`(l, k)`-reduction of `Φ` exists on `(U : Set (Fin m → ℝ))`. -/
theorem cegisSolve_isSome_iff {m : ℕ} {U : Finset (Fin m → ℝ)}
    {Φ : (Fin m → ℝ) → Prop} {l k : ℕ} {S : Finset (Fin m → ℝ)} {hSU : S ⊆ U} :
    (cegisSolve U Φ l k S hSU).isSome ↔
      ∃ X : Matrix (Fin l) (Fin (m + k + 1)) ℝ, IsReductionOn (U : Set (Fin m → ℝ)) Φ l k X := by
  cases h : cegisSolve U Φ l k S hSU with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    exact cegisSolve_complete_none h
  | some X =>
    simp only [Option.isSome_some, true_iff]
    exact ⟨X, cegisSolve_sound h⟩

/-- Finite Cartesian product box `D 0 × ... × D (m - 1)` as a `Finset (Fin m → ℝ)`. -/
def domainBox_finset {m : ℕ} (D : Fin m → Finset ℝ) : Finset (Fin m → ℝ) :=
  Fintype.piFinset D

/-- Definitional equality for `domainBox_finset`. -/
lemma domainBox_finset_def {m : ℕ} (D : Fin m → Finset ℝ) :
    domainBox_finset D = Fintype.piFinset D :=
  rfl

/-- Membership in `domainBox_finset D` holds iff every coordinate `y j` belongs to `D j`. -/
@[simp, grind =]
lemma mem_domainBox_finset_iff {m : ℕ} {D : Fin m → Finset ℝ} {y : Fin m → ℝ} :
    y ∈ domainBox_finset D ↔ ∀ j : Fin m, y j ∈ D j := by
  simp [domainBox_finset]

/-- Coercion of `domainBox_finset D` to `Set (Fin m → ℝ)` equals
`domainBox (fun j ↦ (D j : Set ℝ))`. -/
@[simp]
lemma coe_domainBox_finset {m : ℕ} (D : Fin m → Finset ℝ) :
    (domainBox_finset D : Set (Fin m → ℝ)) = domainBox (fun j ↦ (D j : Set ℝ)) := by
  ext y
  simp only [Finset.mem_coe, mem_domainBox_finset_iff, mem_domainBox_iff]

/-- CEGIS solver specialized to a finite box `D : Fin m → Finset ℝ`. -/
noncomputable def cegisSolveBox {m : ℕ} (D : Fin m → Finset ℝ) (Φ : (Fin m → ℝ) → Prop)
    (l k : ℕ) (S : Finset (Fin m → ℝ)) (hSD : S ⊆ domainBox_finset D) :
    Option (Matrix (Fin l) (Fin (m + k + 1)) ℝ) :=
  cegisSolve (domainBox_finset D) Φ l k S hSD

/-- Definitional equality for `cegisSolveBox`. -/
lemma cegisSolveBox_def {m : ℕ} (D : Fin m → Finset ℝ) (Φ : (Fin m → ℝ) → Prop)
    (l k : ℕ) (S : Finset (Fin m → ℝ)) (hSD : S ⊆ domainBox_finset D) :
    cegisSolveBox D Φ l k S hSD = cegisSolve (domainBox_finset D) Φ l k S hSD :=
  rfl

/-- Soundness of `cegisSolveBox`: whenever `cegisSolveBox D Φ l k S hSD = some X`, `X` is an
`(l, k)`-reduction of `Φ` on the finite box `fun j ↦ (D j : Set ℝ)`. -/
theorem cegisSolveBox_sound {m : ℕ} {D : Fin m → Finset ℝ} {Φ : (Fin m → ℝ) → Prop}
    {l k : ℕ} {S : Finset (Fin m → ℝ)} {hSD : S ⊆ domainBox_finset D}
    {X : Matrix (Fin l) (Fin (m + k + 1)) ℝ}
    (h : cegisSolveBox D Φ l k S hSD = some X) :
    IsLKReduction (fun j ↦ (D j : Set ℝ)) Φ l k X := by
  rw [isLKReduction_def, ← coe_domainBox_finset]
  exact cegisSolve_sound h

/-- Completeness of `cegisSolveBox`: whenever `cegisSolveBox D Φ l k S hSD = none`, `Φ` is not
`(l, k)`-linearizable on the finite box `fun j ↦ (D j : Set ℝ)`. -/
theorem cegisSolveBox_complete_none {m : ℕ} {D : Fin m → Finset ℝ} {Φ : (Fin m → ℝ) → Prop}
    {l k : ℕ} {S : Finset (Fin m → ℝ)} {hSD : S ⊆ domainBox_finset D}
    (h : cegisSolveBox D Φ l k S hSD = none) :
    ¬ IsLKLinearizable (fun j ↦ (D j : Set ℝ)) Φ l k := by
  rw [isLKLinearizable_iff]
  rintro ⟨X, hX⟩
  rw [isLKReduction_def, ← coe_domainBox_finset] at hX
  exact cegisSolve_complete_none h ⟨X, hX⟩

/-- Decision characterization of `cegisSolveBox`: `(cegisSolveBox D Φ l k S hSD).isSome` holds
iff `Φ` is `(l, k)`-linearizable on `fun j ↦ (D j : Set ℝ)`. -/
theorem cegisSolveBox_isSome_iff {m : ℕ} {D : Fin m → Finset ℝ} {Φ : (Fin m → ℝ) → Prop}
    {l k : ℕ} {S : Finset (Fin m → ℝ)} {hSD : S ⊆ domainBox_finset D} :
    (cegisSolveBox D Φ l k S hSD).isSome ↔
      IsLKLinearizable (fun j ↦ (D j : Set ℝ)) Φ l k := by
  rw [cegisSolveBox_def, cegisSolve_isSome_iff, coe_domainBox_finset, isLKLinearizable_iff]
  simp only [isLKReduction_def]

end FiniteDomainCegis

/-! ### Diagonal incrementation and optimal reduction synthesis -/

section OptimalSynthesis

/-- If `Φ` is linearizable on `D`, then starting from any `(l₀, k₀)` and incrementing both
dimensions diagonally (`l₀ + t`, `k₀ + t`) eventually reaches an `(l₀ + t, k₀ + t)`-linearizable
pair. -/
theorem exists_diagonal_lkLinearizable_of_isLinearizable {m : ℕ}
    {D : Fin m → Set ℝ} {Φ : (Fin m → ℝ) → Prop} (h : IsLinearizable D Φ) :
    ∀ l₀ k₀ : ℕ, ∃ t : ℕ, IsLKLinearizable D Φ (l₀ + t) (k₀ + t) := by
  rw [isLinearizable_iff] at h
  obtain ⟨l, _, k, hlk⟩ := h
  intro l₀ k₀
  exact ⟨l + k, hlk.mono (by omega) (by omega)⟩

/-- A weight function `w : ℕ × ℕ → ℕ` on `(l, k)` dimensions is strictly coordinate-monotone if
increasing either coordinate while keeping the other nondecreasing strictly increases `w`. -/
def IsStrictCoordMonotone (w : ℕ × ℕ → ℕ) : Prop :=
  ∀ l₁ l₂ k₁ k₂, l₁ ≤ l₂ → k₁ ≤ k₂ → (l₁, k₁) ≠ (l₂, k₂) → w (l₁, k₁) < w (l₂, k₂)

/-- Definitional equality for `IsStrictCoordMonotone`. -/
lemma isStrictCoordMonotone_def (w : ℕ × ℕ → ℕ) :
    IsStrictCoordMonotone w =
      ∀ l₁ l₂ k₁ k₂, l₁ ≤ l₂ → k₁ ≤ k₂ → (l₁, k₁) ≠ (l₂, k₂) → w (l₁, k₁) < w (l₂, k₂) :=
  rfl

/-- Unfolding lemma for `IsStrictCoordMonotone`. -/
@[simp, grind =]
lemma isStrictCoordMonotone_iff {w : ℕ × ℕ → ℕ} :
    IsStrictCoordMonotone w ↔
      ∀ l₁ l₂ k₁ k₂, l₁ ≤ l₂ → k₁ ≤ k₂ → (l₁, k₁) ≠ (l₂, k₂) → w (l₁, k₁) < w (l₂, k₂) :=
  Iff.rfl

/-- The total-size weight `(l, k) ↦ l + k` is strictly coordinate-monotone. -/
theorem isStrictCoordMonotone_add : IsStrictCoordMonotone (fun p ↦ p.1 + p.2) := by
  intro l₁ l₂ k₁ k₂ hl hk hne
  dsimp
  rcases lt_or_eq_of_le hl with hlt | rfl <;> rcases lt_or_eq_of_le hk with hkt | rfl
  · omega
  · omega
  · omega
  · exact False.elim (hne rfl)

/-- Existence of a `w`-optimal `(lStar, kStar)`-linearizable pair whenever `Φ` is linearizable on
`D`. -/
theorem exists_optimal_lkLinearizable_of_isLinearizable {m : ℕ}
    {D : Fin m → Set ℝ} {Φ : (Fin m → ℝ) → Prop} (w : ℕ × ℕ → ℕ)
    (h : IsLinearizable D Φ) :
    ∃ lStar ≥ 1, ∃ kStar : ℕ,
      IsLKLinearizable D Φ lStar kStar ∧
      ∀ l ≥ 1, ∀ k : ℕ, IsLKLinearizable D Φ l k → w (lStar, kStar) ≤ w (l, k) := by
  classical
  rw [isLinearizable_iff] at h
  obtain ⟨l₀, hl₀, k₀, hlk₀⟩ := h
  have hex : ∃ n : ℕ, ∃ l ≥ 1, ∃ k : ℕ, IsLKLinearizable D Φ l k ∧ w (l, k) = n :=
    ⟨w (l₀, k₀), l₀, hl₀, k₀, hlk₀, rfl⟩
  obtain ⟨lStar, hlStar, kStar, hlkStar, hwStar⟩ := Nat.find_spec hex
  refine ⟨lStar, hlStar, kStar, hlkStar, fun l hl k hlk ↦ ?_⟩
  rw [hwStar]
  exact Nat.find_min' hex ⟨l, hl, k, hlk, rfl⟩

/-- Any `(lStar, kStar)` pair minimizing a strictly coordinate-monotone weight `w` among
linearizable pairs is Pareto-minimal: no strictly smaller pair `(l, k)` with `l ≥ 1` admits a
reduction. -/
theorem pareto_minimal_of_optimal_lkLinearizable {m : ℕ}
    {D : Fin m → Set ℝ} {Φ : (Fin m → ℝ) → Prop} {w : ℕ × ℕ → ℕ} {lStar kStar : ℕ}
    (hw : IsStrictCoordMonotone w) :
    IsLKLinearizable D Φ lStar kStar →
    (∀ l ≥ 1, ∀ k : ℕ, IsLKLinearizable D Φ l k → w (lStar, kStar) ≤ w (l, k)) →
    ∀ l ≥ 1, ∀ k : ℕ, l ≤ lStar → k ≤ kStar → (l, k) ≠ (lStar, kStar) →
      ¬ IsLKLinearizable D Φ l k := by
  intro _ hmin l hl k hll hkk hne hlk
  have hlt : w (l, k) < w (lStar, kStar) := hw l lStar k kStar hll hkk hne
  have hle : w (lStar, kStar) ≤ w (l, k) := hmin l hl k hlk
  omega

/-- Every linearizable predicate admits an `(lStar, kStar)`-linearization minimizing the total
size `l + k` that is simultaneously Pareto-minimal in `(l, k)`. -/
theorem exists_totalSize_optimal_lkLinearizable {m : ℕ}
    {D : Fin m → Set ℝ} {Φ : (Fin m → ℝ) → Prop} (h : IsLinearizable D Φ) :
    ∃ lStar ≥ 1, ∃ kStar : ℕ,
      IsLKLinearizable D Φ lStar kStar ∧
      (∀ l ≥ 1, ∀ k : ℕ, IsLKLinearizable D Φ l k → lStar + kStar ≤ l + k) ∧
      (∀ l ≥ 1, ∀ k : ℕ, l ≤ lStar → k ≤ kStar → (l, k) ≠ (lStar, kStar) →
        ¬ IsLKLinearizable D Φ l k) := by
  obtain ⟨lStar, hlStar, kStar, hopt, hmin⟩ :=
    exists_optimal_lkLinearizable_of_isLinearizable (fun p ↦ p.1 + p.2) h
  exact ⟨lStar, hlStar, kStar, hopt, hmin,
    pareto_minimal_of_optimal_lkLinearizable isStrictCoordMonotone_add hopt hmin⟩

end OptimalSynthesis

end Papers.arxiv_2408_13487
