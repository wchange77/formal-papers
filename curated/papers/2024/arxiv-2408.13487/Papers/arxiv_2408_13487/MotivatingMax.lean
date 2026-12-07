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

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.Filter.Extr

import Mathlib.Tactic.Linarith

/-!
# Motivating Examples: Big-$M$ Linearization of `max` and Epigraph Reformulation

Formalization of the motivating nonlinear constraint and nonlinear objective reductions from
Jian Cao, Liyong Lin, and Lele Li, *"Towards Automatic Linearization via SMT Solving"*
(`arXiv:2408.13487v1`, Section 2.1).

## Main declarations

- **Big-$M$ linearization of `c = max a b`**:
  - `Papers.arxiv_2408_13487.MaxBigMSystem`: five-inequality mixed-integer linear system with two
    binary variables `u₁, u₂ ∈ {0, 1}` and constant `M`.
  - `Papers.arxiv_2408_13487.max_eq_iff_exists_maxBigMSystem`: exact equivalence under the strict
    bound `|a| + |b| + |c| + 1 < M`.
  - `Papers.arxiv_2408_13487.max_eq_iff_exists_maxBigMSystem_of_abs_sub_le`: sharp threshold
    equivalence under `|a - b| ≤ M`, paired with the implication
    `Papers.arxiv_2408_13487.abs_sub_le_of_add_abs_add_one_lt` and the sharpness witness
    `Papers.arxiv_2408_13487.not_exists_maxBigMSystem_of_lt_abs_sub`.
  - `Papers.arxiv_2408_13487.max_eq_iff_exists_maxBigMSystem_of_box`: uniform box-bound Big-$M$
    equivalence under `|a| ≤ B`, `|b| ≤ B`, `|c| ≤ B`, and `3 * B + 1 < M`.
- **Epigraph reformulation of nonlinear objectives**:
  - `Papers.arxiv_2408_13487.EpigraphFeasible`: feasible graph set `{(x, z) | x ∈ D ∧ z = f x}`
    for replacing a nonlinear objective `f` with an auxiliary variable `z`.
  - `Papers.arxiv_2408_13487.epigraph_image_eq`,
    `Papers.arxiv_2408_13487.epigraph_isMinOn_iff`,
    `Papers.arxiv_2408_13487.epigraph_isMinOn_snd_iff`,
    `Papers.arxiv_2408_13487.epigraph_feasible_and_isMinOn_iff`,
    `Papers.arxiv_2408_13487.epigraph_sInf_eq`, and
    `Papers.arxiv_2408_13487.epigraph_iInf_ereal_eq`: objective image, minimizer, real infimum,
    and extended-real infimum equivalences.
  - `Papers.arxiv_2408_13487.maxObj_epigraph_isMinOn_iff`,
    `Papers.arxiv_2408_13487.maxObj_epigraph_sInf_eq`,
    `Papers.arxiv_2408_13487.maxObj_epigraph_iInf_ereal_eq`,
    `Papers.arxiv_2408_13487.MaxBigMEpigraphFeasible`,
    `Papers.arxiv_2408_13487.maxObj_bigM_epigraph_isMinOn_iff`,
    `Papers.arxiv_2408_13487.maxObj_bigM_epigraph_sInf_eq`, and
    `Papers.arxiv_2408_13487.maxObj_bigM_epigraph_iInf_ereal_eq`: specializations to minimizing
    `max a b` over `D ⊆ ℝ × ℝ` and combined MILP epigraph reduction over bounded boxes.

## Source correspondence

Corresponds to `ijcai19-multiauthor.tex`, Section 2.1
("Motivating Examples"): the nonlinear constraint system and Big-$M$ equivalence for
`c = max{a, b}`, and the epigraph reduction of `min max{a, b}` subject to `(a, b) ∈ D`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_13487

/-! ### Big-$M$ linearization of `c = max a b` -/

section MaxBigM

/-- Five-inequality Big-$M$ mixed-integer linear constraint system encoding `c = max a b` via
binary indicator scalars `u₁, u₂` and constant `M`:
`c ≥ a`, `c ≥ b`, `c ≤ a + (1 - u₁) * M`, `c ≤ b + (1 - u₂) * M`, and `u₁ + u₂ ≥ 1`. -/
def MaxBigMSystem (a b c M u₁ u₂ : ℝ) : Prop :=
  c ≥ a ∧ c ≥ b ∧ c ≤ a + (1 - u₁) * M ∧ c ≤ b + (1 - u₂) * M ∧ u₁ + u₂ ≥ 1

lemma maxBigMSystem_def (a b c M u₁ u₂ : ℝ) :
    MaxBigMSystem a b c M u₁ u₂ =
      (c ≥ a ∧ c ≥ b ∧ c ≤ a + (1 - u₁) * M ∧ c ≤ b + (1 - u₂) * M ∧ u₁ + u₂ ≥ 1) := rfl

@[simp, grind =]
lemma maxBigMSystem_iff (a b c M u₁ u₂ : ℝ) :
    MaxBigMSystem a b c M u₁ u₂ ↔
      c ≥ a ∧ c ≥ b ∧ c ≤ a + (1 - u₁) * M ∧ c ≤ b + (1 - u₂) * M ∧ u₁ + u₂ ≥ 1 := Iff.rfl

/-- The strict bound `|a| + |b| + |c| + 1 < M` implies the sharp threshold `|a - b| ≤ M`. -/
lemma abs_sub_le_of_add_abs_add_one_lt {a b c M : ℝ} (hM : |a| + |b| + |c| + 1 < M) :
    |a - b| ≤ M := by
  have h1 : |a - b| ≤ |a| + |b| := abs_sub a b
  have h2 : 0 ≤ |c| := abs_nonneg c
  linarith

/-- Sharp threshold equivalence for the Big-$M$ linearization of `c = max a b`: whenever
`|a - b| ≤ M`, `c = max a b` holds if and only if there exist binary scalars `u₁, u₂`
satisfying `MaxBigMSystem a b c M u₁ u₂`. -/
theorem max_eq_iff_exists_maxBigMSystem_of_abs_sub_le {a b c M : ℝ} (hM : |a - b| ≤ M) :
    c = max a b ↔
      ∃ u₁ u₂ : ℝ, Optimization.IsBinary u₁ ∧ Optimization.IsBinary u₂ ∧
        MaxBigMSystem a b c M u₁ u₂ := by
  constructor
  · intro hc
    rcases le_total a b with hab | hba
    · refine ⟨0, 1, Optimization.isBinary_zero, Optimization.isBinary_one, ?_⟩
      rw [hc, max_eq_right hab]
      have hsub : b - a ≤ M := (le_abs_self (b - a)).trans (by simpa [abs_sub_comm] using hM)
      refine ⟨hab, le_rfl, ?_, ?_, ?_⟩ <;> linarith
    · refine ⟨1, 0, Optimization.isBinary_one, Optimization.isBinary_zero, ?_⟩
      rw [hc, max_eq_left hba]
      have hsub : a - b ≤ M := (le_abs_self (a - b)).trans hM
      refine ⟨le_rfl, hba, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨u₁, u₂, hu₁, hu₂, hca, hcb, hcau, hcbu, hu⟩
    rcases hu₁ with rfl | rfl <;> rcases hu₂ with rfl | rfl
    · linarith
    · have hcb' : c ≤ b := by linarith
      exact le_antisymm (hcb'.trans (le_max_right a b)) (max_le hca hcb)
    · have hca' : c ≤ a := by linarith
      exact le_antisymm (hca'.trans (le_max_left a b)) (max_le hca hcb)
    · have hca' : c ≤ a := by linarith
      exact le_antisymm (hca'.trans (le_max_left a b)) (max_le hca hcb)

/-- Big-$M$ linearization correctness for `c = max a b`: under the strict bound
`|a| + |b| + |c| + 1 < M`, `c = max a b` holds if and only if there exist binary indicators
`u₁, u₂` satisfying `MaxBigMSystem a b c M u₁ u₂`. -/
theorem max_eq_iff_exists_maxBigMSystem {a b c M : ℝ} (hM : |a| + |b| + |c| + 1 < M) :
    c = max a b ↔
      ∃ u₁ u₂ : ℝ, Optimization.IsBinary u₁ ∧ Optimization.IsBinary u₂ ∧
        MaxBigMSystem a b c M u₁ u₂ :=
  max_eq_iff_exists_maxBigMSystem_of_abs_sub_le (abs_sub_le_of_add_abs_add_one_lt hM)

/-- Uniform box-bound Big-$M$ linearization for `c = max a b`: if `|a| ≤ B`, `|b| ≤ B`,
`|c| ≤ B`, and `3 * B + 1 < M`, then `c = max a b` holds if and only if there exist binary
indicators `u₁, u₂` satisfying `MaxBigMSystem a b c M u₁ u₂`. -/
theorem max_eq_iff_exists_maxBigMSystem_of_box {a b c B M : ℝ}
    (ha : |a| ≤ B) (hb : |b| ≤ B) (hc : |c| ≤ B) (hM : 3 * B + 1 < M) :
    c = max a b ↔
      ∃ u₁ u₂ : ℝ, Optimization.IsBinary u₁ ∧ Optimization.IsBinary u₂ ∧
        MaxBigMSystem a b c M u₁ u₂ :=
  max_eq_iff_exists_maxBigMSystem (by linarith)

/-- General sharpness of the threshold `|a - b| ≤ M`: when `c = max a b` and `0 ≤ M < |a - b|`,
no binary pair `(u₁, u₂)` satisfies `MaxBigMSystem a b c M u₁ u₂`. -/
theorem not_exists_maxBigMSystem_of_nonneg_of_lt_abs_sub {a b c M : ℝ}
    (hM0 : 0 ≤ M) (hM : M < |a - b|) (hc : c = max a b) :
    ¬ ∃ u₁ u₂ : ℝ, Optimization.IsBinary u₁ ∧ Optimization.IsBinary u₂ ∧
      MaxBigMSystem a b c M u₁ u₂ := by
  rintro ⟨u₁, u₂, hu₁, hu₂, _, _, hcau, hcbu, hu⟩
  subst hc
  rcases hu₁ with rfl | rfl <;> rcases hu₂ with rfl | rfl
  · linarith
  · have h1 : max a b ≤ a + M := by linarith
    have h2 : max a b ≤ b := by linarith
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab] at h1
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)] at hM
      linarith
    · rw [max_eq_left hba] at h2
      rw [abs_of_nonneg (sub_nonneg.mpr hba)] at hM
      linarith
  · have h1 : max a b ≤ a := by linarith
    have h2 : max a b ≤ b + M := by linarith
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab] at h1
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)] at hM
      linarith
    · rw [max_eq_left hba] at h2
      rw [abs_of_nonneg (sub_nonneg.mpr hba)] at hM
      linarith
  · have h1 : max a b ≤ a := by linarith
    have h2 : max a b ≤ b := by linarith
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab] at h1
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)] at hM
      linarith
    · rw [max_eq_left hba] at h2
      rw [abs_of_nonneg (sub_nonneg.mpr hba)] at hM
      linarith

/-- Sharpness counterexample for `MaxBigMSystem`: for `a = 2`, `b = 0`, `c = 2`, and `M = 1`
(where `M = 1 < 2 = |a - b|`), `c = max a b` holds yet no binary indicators `u₁, u₂` satisfy
`MaxBigMSystem 2 0 2 1 u₁ u₂`. -/
theorem not_exists_maxBigMSystem_of_lt_abs_sub :
    (2 : ℝ) = max 2 0 ∧
      ¬ ∃ u₁ u₂ : ℝ, Optimization.IsBinary u₁ ∧ Optimization.IsBinary u₂ ∧
        MaxBigMSystem 2 0 2 1 u₁ u₂ := by
  refine ⟨by norm_num, not_exists_maxBigMSystem_of_nonneg_of_lt_abs_sub (by norm_num) ?_ ?_⟩ <;>
    norm_num

end MaxBigM

/-! ### Epigraph reformulation of nonlinear objectives -/

section Epigraph

/-- Feasible set of the equality-constrained epigraph reformulation for minimizing `f` over `D`:
a pair `q = (x, z)` is feasible iff `x ∈ D` and `z = f x`. -/
def EpigraphFeasible {α : Type*} (D : Set α) (f : α → ℝ) (q : α × ℝ) : Prop :=
  q.1 ∈ D ∧ q.2 = f q.1

lemma epigraphFeasible_def {α : Type*} (D : Set α) (f : α → ℝ) (q : α × ℝ) :
    EpigraphFeasible D f q = (q.1 ∈ D ∧ q.2 = f q.1) := rfl

@[simp, grind =]
lemma epigraphFeasible_iff {α : Type*} (D : Set α) (f : α → ℝ) (q : α × ℝ) :
    EpigraphFeasible D f q ↔ q.1 ∈ D ∧ q.2 = f q.1 := Iff.rfl

/-- The projection of the epigraph feasible set onto the auxiliary objective variable equals
the objective image `f '' D`. -/
theorem epigraph_image_eq {α : Type*} (D : Set α) (f : α → ℝ) :
    Prod.snd '' {q : α × ℝ | EpigraphFeasible D f q} = f '' D := by
  ext z
  simp only [Set.mem_image, Set.mem_ofPred_eq, epigraphFeasible_iff, Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨hx, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, f x, ⟨hx, rfl⟩, rfl⟩

/-- Minimizer equivalence for the epigraph reformulation: `x` minimizes `f` on `D` if and only
if `(x, f x)` minimizes `Prod.snd` on the epigraph feasible set. -/
theorem epigraph_isMinOn_iff {α : Type*} {D : Set α} {f : α → ℝ} {x : α} :
    IsMinOn f D x ↔ IsMinOn Prod.snd {q : α × ℝ | EpigraphFeasible D f q} (x, f x) := by
  simp only [isMinOn_iff, Set.mem_ofPred_eq, epigraphFeasible_iff, Prod.forall]
  constructor
  · intro h y z ⟨hy, hzy⟩
    change z = f y at hzy
    rw [hzy]
    exact h y hy
  · intro h y hy
    exact h y (f y) ⟨hy, rfl⟩

/-- Minimizer equivalence for an epigraph-feasible pair `q`: when `EpigraphFeasible D f q`, `q`
minimizes `Prod.snd` on the epigraph feasible set if and only if `q.1` minimizes `f` on `D`. -/
theorem epigraph_isMinOn_snd_iff {α : Type*} {D : Set α} {f : α → ℝ} {q : α × ℝ}
    (hq : EpigraphFeasible D f q) :
    IsMinOn Prod.snd {q' : α × ℝ | EpigraphFeasible D f q'} q ↔ IsMinOn f D q.1 := by
  have hpair : q = (q.1, f q.1) := Prod.ext rfl hq.2
  rw [hpair, ← epigraph_isMinOn_iff]

/-- Joint feasibility and optimality equivalence for the epigraph reformulation: `q` is feasible
for the epigraph problem and minimizes `Prod.snd` if and only if `q.1 ∈ D`, `q.1` minimizes `f`
on `D`, and `q.2 = f q.1`. -/
theorem epigraph_feasible_and_isMinOn_iff {α : Type*} {D : Set α} {f : α → ℝ} {q : α × ℝ} :
    EpigraphFeasible D f q ∧ IsMinOn Prod.snd {q' : α × ℝ | EpigraphFeasible D f q'} q ↔
      (q.1 ∈ D ∧ IsMinOn f D q.1) ∧ q.2 = f q.1 := by
  constructor
  · rintro ⟨hq, hmin⟩
    exact ⟨⟨hq.1, (epigraph_isMinOn_snd_iff hq).mp hmin⟩, hq.2⟩
  · rintro ⟨⟨hx, hmin⟩, hz⟩
    have hq : EpigraphFeasible D f q := ⟨hx, hz⟩
    exact ⟨hq, (epigraph_isMinOn_snd_iff hq).mpr hmin⟩

/-- Real infimum equality for the epigraph reformulation: `sInf (f '' D)` equals the infimum
of `Prod.snd` over the epigraph feasible set. -/
theorem epigraph_sInf_eq {α : Type*} (D : Set α) (f : α → ℝ) :
    sInf (f '' D) = sInf (Prod.snd '' {q : α × ℝ | EpigraphFeasible D f q}) :=
  congrArg sInf (epigraph_image_eq D f).symm

/-- Extended-real infimum equality for the epigraph reformulation in `EReal`, holding without
any boundedness or nonemptiness assumptions on `D` or `f`. -/
theorem epigraph_iInf_ereal_eq {α : Type*} (D : Set α) (f : α → ℝ) :
    ⨅ x : D, (f x : EReal) =
      ⨅ q : {q : α × ℝ // EpigraphFeasible D f q}, (q.1.2 : EReal) := by
  let e : D ≃ {q : α × ℝ // EpigraphFeasible D f q} :=
    { toFun := fun x ↦ ⟨(x.1, f x.1), x.2, rfl⟩
      invFun := fun q ↦ ⟨q.1.1, q.2.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun q ↦ Subtype.ext (Prod.ext rfl q.2.2.symm) }
  exact Equiv.iInf_congr e (fun _ ↦ rfl)

end Epigraph

/-! ### Specialization to `max` objectives and combined Big-$M$ MILP reduction -/

section MaxObjective

/-- Epigraph minimizer equivalence for minimizing `max a b` over `(a, b) ∈ D`. -/
theorem maxObj_epigraph_isMinOn_iff {D : Set (ℝ × ℝ)} {p : ℝ × ℝ} :
    IsMinOn (fun x : ℝ × ℝ ↦ max x.1 x.2) D p ↔
      IsMinOn Prod.snd
        {q : (ℝ × ℝ) × ℝ | EpigraphFeasible D (fun x : ℝ × ℝ ↦ max x.1 x.2) q}
        (p, max p.1 p.2) :=
  epigraph_isMinOn_iff

/-- Epigraph real infimum equality for minimizing `max a b` over `(a, b) ∈ D`. -/
theorem maxObj_epigraph_sInf_eq (D : Set (ℝ × ℝ)) :
    sInf ((fun x : ℝ × ℝ ↦ max x.1 x.2) '' D) =
      sInf (Prod.snd ''
        {q : (ℝ × ℝ) × ℝ | EpigraphFeasible D (fun x : ℝ × ℝ ↦ max x.1 x.2) q}) :=
  epigraph_sInf_eq D (fun x : ℝ × ℝ ↦ max x.1 x.2)

/-- Epigraph extended-real infimum equality for minimizing `max a b` over `(a, b) ∈ D`. -/
theorem maxObj_epigraph_iInf_ereal_eq (D : Set (ℝ × ℝ)) :
    ⨅ x : D, (max x.1.1 x.1.2 : EReal) =
      ⨅ q : {q : (ℝ × ℝ) × ℝ // EpigraphFeasible D (fun x : ℝ × ℝ ↦ max x.1 x.2) q},
        (q.1.2 : EReal) :=
  epigraph_iInf_ereal_eq D (fun x : ℝ × ℝ ↦ max x.1 x.2)

/-- Combined MILP epigraph feasible set for minimizing `max a b` over `(a, b) ∈ D` using
auxiliary continuous variable `z` and binary indicators `u₁, u₂` with Big-$M$ constant `M`. -/
def MaxBigMEpigraphFeasible (D : Set (ℝ × ℝ)) (M : ℝ)
    (r : (ℝ × ℝ) × ℝ × ℝ × ℝ) : Prop :=
  r.1 ∈ D ∧ Optimization.IsBinary r.2.2.1 ∧ Optimization.IsBinary r.2.2.2 ∧
    MaxBigMSystem r.1.1 r.1.2 r.2.1 M r.2.2.1 r.2.2.2

lemma maxBigMEpigraphFeasible_def (D : Set (ℝ × ℝ)) (M : ℝ)
    (r : (ℝ × ℝ) × ℝ × ℝ × ℝ) :
    MaxBigMEpigraphFeasible D M r =
      (r.1 ∈ D ∧ Optimization.IsBinary r.2.2.1 ∧ Optimization.IsBinary r.2.2.2 ∧
        MaxBigMSystem r.1.1 r.1.2 r.2.1 M r.2.2.1 r.2.2.2) := rfl

@[simp, grind =]
lemma maxBigMEpigraphFeasible_iff (D : Set (ℝ × ℝ)) (M : ℝ)
    (r : (ℝ × ℝ) × ℝ × ℝ × ℝ) :
    MaxBigMEpigraphFeasible D M r ↔
      r.1 ∈ D ∧ Optimization.IsBinary r.2.2.1 ∧ Optimization.IsBinary r.2.2.2 ∧
        MaxBigMSystem r.1.1 r.1.2 r.2.1 M r.2.2.1 r.2.2.2 := Iff.rfl

private lemma abs_max_le_of_box {a b B : ℝ} (ha : |a| ≤ B) (hb : |b| ≤ B) :
    |max a b| ≤ B := by
  rcases le_total a b with hab | hba
  · rwa [max_eq_right hab]
  · rwa [max_eq_left hba]

/-- Projection equivalence between the Big-$M$ MILP epigraph feasible set and the exact
epigraph feasible set when `D` lies in the `[-B, B]²` box and `3 * B + 1 < M`. -/
theorem exists_maxBigMEpigraphFeasible_iff {D : Set (ℝ × ℝ)} {B M : ℝ}
    (hD : D ⊆ {p : ℝ × ℝ | |p.1| ≤ B ∧ |p.2| ≤ B}) (hM : 3 * B + 1 < M)
    (p : ℝ × ℝ) (z : ℝ) :
    (∃ u₁ u₂ : ℝ, MaxBigMEpigraphFeasible D M (p, z, u₁, u₂)) ↔
      EpigraphFeasible D (fun x : ℝ × ℝ ↦ max x.1 x.2) (p, z) := by
  constructor
  · rintro ⟨u₁, u₂, hp, hu₁, hu₂, hsys⟩
    obtain ⟨ha, hb⟩ := hD hp
    have hB : 0 ≤ B := (abs_nonneg p.1).trans ha
    have hab : |p.1 - p.2| ≤ M := by
      have hsub : |p.1 - p.2| ≤ |p.1| + |p.2| := abs_sub p.1 p.2
      linarith
    have hz : z = max p.1 p.2 :=
      (max_eq_iff_exists_maxBigMSystem_of_abs_sub_le hab).mpr ⟨u₁, u₂, hu₁, hu₂, hsys⟩
    exact ⟨hp, hz⟩
  · rintro ⟨hp, hz⟩
    change p ∈ D at hp
    change z = max p.1 p.2 at hz
    rw [hz]
    obtain ⟨ha, hb⟩ := hD hp
    have hmax : |max p.1 p.2| ≤ B := abs_max_le_of_box ha hb
    obtain ⟨u₁, u₂, hu₁, hu₂, hsys⟩ :=
      (max_eq_iff_exists_maxBigMSystem_of_box ha hb hmax hM).mp rfl
    exact ⟨u₁, u₂, hp, hu₁, hu₂, hsys⟩

/-- Objective image equality between minimizing `max a b` over `D` and minimizing the linear
epigraph variable `z` over the Big-$M$ MILP feasible set. -/
theorem maxObj_bigM_epigraph_image_eq {D : Set (ℝ × ℝ)} {B M : ℝ}
    (hD : D ⊆ {p : ℝ × ℝ | |p.1| ≤ B ∧ |p.2| ≤ B}) (hM : 3 * B + 1 < M) :
    (fun r : (ℝ × ℝ) × ℝ × ℝ × ℝ ↦ r.2.1) ''
      {r | MaxBigMEpigraphFeasible D M r} =
      (fun p : ℝ × ℝ ↦ max p.1 p.2) '' D := by
  ext z
  simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists]
  constructor
  · rintro ⟨a, b, z', u₁, u₂, hr, rfl⟩
    obtain ⟨hp, hz⟩ :=
      (exists_maxBigMEpigraphFeasible_iff hD hM (a, b) z').mp ⟨u₁, u₂, hr⟩
    exact ⟨a, b, hp, hz.symm⟩
  · rintro ⟨a, b, hp, rfl⟩
    obtain ⟨u₁, u₂, hr⟩ :=
      (exists_maxBigMEpigraphFeasible_iff hD hM (a, b) (max a b)).mpr ⟨hp, rfl⟩
    exact ⟨a, b, max a b, u₁, u₂, hr, rfl⟩

/-- Real infimum equality between minimizing `max a b` over `D` and minimizing `z` over the
Big-$M$ MILP epigraph feasible set. -/
theorem maxObj_bigM_epigraph_sInf_eq {D : Set (ℝ × ℝ)} {B M : ℝ}
    (hD : D ⊆ {p : ℝ × ℝ | |p.1| ≤ B ∧ |p.2| ≤ B}) (hM : 3 * B + 1 < M) :
    sInf ((fun p : ℝ × ℝ ↦ max p.1 p.2) '' D) =
      sInf ((fun r : (ℝ × ℝ) × ℝ × ℝ × ℝ ↦ r.2.1) ''
        {r | MaxBigMEpigraphFeasible D M r}) :=
  congrArg sInf (maxObj_bigM_epigraph_image_eq hD hM).symm

/-- Extended-real infimum equality between minimizing `max a b` over `D` and minimizing `z` over
the Big-$M$ MILP epigraph feasible set. -/
theorem maxObj_bigM_epigraph_iInf_ereal_eq {D : Set (ℝ × ℝ)} {B M : ℝ}
    (hD : D ⊆ {p : ℝ × ℝ | |p.1| ≤ B ∧ |p.2| ≤ B}) (hM : 3 * B + 1 < M) :
    ⨅ p : D, (max p.1.1 p.1.2 : EReal) =
      ⨅ r : {r : (ℝ × ℝ) × ℝ × ℝ × ℝ // MaxBigMEpigraphFeasible D M r},
        (r.1.2.1 : EReal) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun r ↦ ?_
    obtain ⟨hp, hz⟩ :=
      (exists_maxBigMEpigraphFeasible_iff hD hM r.1.1 r.1.2.1).mp
        ⟨r.1.2.2.1, r.1.2.2.2, r.2⟩
    change r.1.2.1 = max r.1.1.1 r.1.1.2 at hz
    have hle : ⨅ p : D, (max p.1.1 p.1.2 : EReal) ≤ (max r.1.1.1 r.1.1.2 : EReal) :=
      iInf_le (fun p : D ↦ (max p.1.1 p.1.2 : EReal)) ⟨r.1.1, hp⟩
    have hmax : (max r.1.1.1 r.1.1.2 : EReal) ≤ (r.1.2.1 : EReal) :=
      max_le (EReal.coe_le_coe_iff.mpr (hz ▸ le_max_left r.1.1.1 r.1.1.2))
        (EReal.coe_le_coe_iff.mpr (hz ▸ le_max_right r.1.1.1 r.1.1.2))
    exact hle.trans hmax
  · refine le_iInf fun p ↦ ?_
    obtain ⟨u₁, u₂, hr⟩ :=
      (exists_maxBigMEpigraphFeasible_iff hD hM p.1 (max p.1.1 p.1.2)).mpr ⟨p.2, rfl⟩
    exact iInf_le
      (fun r : {r : (ℝ × ℝ) × ℝ × ℝ × ℝ // MaxBigMEpigraphFeasible D M r} ↦
        (r.1.2.1 : EReal))
      ⟨(p.1, max p.1.1 p.1.2, u₁, u₂), hr⟩

/-- Minimizer equivalence between minimizing `max a b` over `D` and minimizing `z` over the
Big-$M$ MILP epigraph feasible set for any feasible pair `p ∈ D`. -/
theorem maxObj_bigM_epigraph_isMinOn_iff {D : Set (ℝ × ℝ)} {B M : ℝ}
    (hD : D ⊆ {p : ℝ × ℝ | |p.1| ≤ B ∧ |p.2| ≤ B}) (hM : 3 * B + 1 < M)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    IsMinOn (fun x : ℝ × ℝ ↦ max x.1 x.2) D p ↔
      ∃ u₁ u₂ : ℝ, MaxBigMEpigraphFeasible D M (p, max p.1 p.2, u₁, u₂) ∧
        IsMinOn (fun r : (ℝ × ℝ) × ℝ × ℝ × ℝ ↦ r.2.1)
          {r | MaxBigMEpigraphFeasible D M r} (p, max p.1 p.2, u₁, u₂) := by
  constructor
  · intro hmin
    obtain ⟨u₁, u₂, hr⟩ :=
      (exists_maxBigMEpigraphFeasible_iff hD hM p (max p.1 p.2)).mpr ⟨hp, rfl⟩
    refine ⟨u₁, u₂, hr, ?_⟩
    intro r' hr'
    obtain ⟨hp', hz'⟩ :=
      (exists_maxBigMEpigraphFeasible_iff hD hM r'.1 r'.2.1).mp
        ⟨r'.2.2.1, r'.2.2.2, hr'⟩
    calc
      (p, max p.1 p.2, u₁, u₂).2.1 = max p.1 p.2 := rfl
      _ ≤ max r'.1.1 r'.1.2 := hmin hp'
      _ = r'.2.1 := hz'.symm
  · rintro ⟨u₁, u₂, _, hmin⟩ x hx
    obtain ⟨v₁, v₂, hrx⟩ :=
      (exists_maxBigMEpigraphFeasible_iff hD hM x (max x.1 x.2)).mpr ⟨hx, rfl⟩
    exact hmin hrx

/-- Joint feasibility and optimality equivalence between `min max{a, b}` over `(a, b) ∈ D` and
its Big-$M$ MILP epigraph formulation. -/
theorem maxObj_bigM_epigraph_mem_isMinOn_iff {D : Set (ℝ × ℝ)} {B M : ℝ}
    (hD : D ⊆ {p : ℝ × ℝ | |p.1| ≤ B ∧ |p.2| ≤ B}) (hM : 3 * B + 1 < M)
    (p : ℝ × ℝ) :
    p ∈ D ∧ IsMinOn (fun x : ℝ × ℝ ↦ max x.1 x.2) D p ↔
      ∃ u₁ u₂ : ℝ, MaxBigMEpigraphFeasible D M (p, max p.1 p.2, u₁, u₂) ∧
        IsMinOn (fun r : (ℝ × ℝ) × ℝ × ℝ × ℝ ↦ r.2.1)
          {r | MaxBigMEpigraphFeasible D M r} (p, max p.1 p.2, u₁, u₂) := by
  constructor
  · rintro ⟨hp, hmin⟩
    exact (maxObj_bigM_epigraph_isMinOn_iff hD hM hp).mp hmin
  · rintro ⟨u₁, u₂, hr, hmin⟩
    have hp : p ∈ D := hr.1
    exact ⟨hp, (maxObj_bigM_epigraph_isMinOn_iff hD hM hp).mpr ⟨u₁, u₂, hr, hmin⟩⟩

/-- Minimizer equivalence for a feasible Big-$M$ MILP epigraph tuple `r`: `r` minimizes the
linear objective `r.2.1` on the MILP feasible set if and only if `r.1` minimizes `max a b` on
`D`. -/
theorem maxObj_bigM_epigraph_feasible_isMinOn_iff {D : Set (ℝ × ℝ)} {B M : ℝ}
    (hD : D ⊆ {p : ℝ × ℝ | |p.1| ≤ B ∧ |p.2| ≤ B}) (hM : 3 * B + 1 < M)
    {r : (ℝ × ℝ) × ℝ × ℝ × ℝ} (hr : MaxBigMEpigraphFeasible D M r) :
    IsMinOn (fun r' : (ℝ × ℝ) × ℝ × ℝ × ℝ ↦ r'.2.1)
      {r' | MaxBigMEpigraphFeasible D M r'} r ↔
      IsMinOn (fun x : ℝ × ℝ ↦ max x.1 x.2) D r.1 := by
  obtain ⟨hp, hz⟩ :=
    (exists_maxBigMEpigraphFeasible_iff hD hM r.1 r.2.1).mp ⟨r.2.2.1, r.2.2.2, hr⟩
  constructor
  · intro hmin x hx
    obtain ⟨v₁, v₂, hrx⟩ :=
      (exists_maxBigMEpigraphFeasible_iff hD hM x (max x.1 x.2)).mpr ⟨hx, rfl⟩
    calc
      max r.1.1 r.1.2 = r.2.1 := hz.symm
      _ ≤ (x, max x.1 x.2, v₁, v₂).2.1 := hmin hrx
      _ = max x.1 x.2 := rfl
  · intro hmin r' hr'
    obtain ⟨hp', hz'⟩ :=
      (exists_maxBigMEpigraphFeasible_iff hD hM r'.1 r'.2.1).mp
        ⟨r'.2.2.1, r'.2.2.2, hr'⟩
    calc
      r.2.1 = max r.1.1 r.1.2 := hz
      _ ≤ max r'.1.1 r'.1.2 := hmin hp'
      _ = r'.2.1 := hz'.symm

/-- Non-vacuity benchmark witness on a bounded two-dimensional polytope `D`: `(1, 1)` minimizes
`max a b` over `{p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 2 ∧ 0 ≤ p.2 ∧ p.2 ≤ 2 ∧ 2 ≤ p.1 + p.2}` with
box bound `B = 2` and Big-$M$ constant `M = 8`, matched by the MILP epigraph solution
`((1, 1), 1, 1, 0)`. -/
theorem maxObj_bigM_epigraph_benchmark_witness :
    let D : Set (ℝ × ℝ) :=
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 2 ∧ 0 ≤ p.2 ∧ p.2 ≤ 2 ∧ 2 ≤ p.1 + p.2}
    (1, 1) ∈ D ∧
      IsMinOn (fun x : ℝ × ℝ ↦ max x.1 x.2) D (1, 1) ∧
      MaxBigMEpigraphFeasible D 8 ((1, 1), 1, 1, 0) ∧
      IsMinOn (fun r : (ℝ × ℝ) × ℝ × ℝ × ℝ ↦ r.2.1)
        {r | MaxBigMEpigraphFeasible D 8 r} ((1, 1), 1, 1, 0) := by
  intro D
  have hD : D ⊆ {p : ℝ × ℝ | |p.1| ≤ 2 ∧ |p.2| ≤ 2} := by
    intro p ⟨ha0, ha2, hb0, hb2, _⟩
    exact ⟨abs_le.mpr ⟨by linarith, ha2⟩, abs_le.mpr ⟨by linarith, hb2⟩⟩
  have hM : (3 : ℝ) * 2 + 1 < 8 := by norm_num
  have hp : (1, 1) ∈ D := by
    simp only [D, Set.mem_ofPred_eq]
    norm_num
  have hmin : IsMinOn (fun x : ℝ × ℝ ↦ max x.1 x.2) D (1, 1) := by
    rw [isMinOn_iff]
    intro p ⟨_, _, _, _, hab⟩
    have h11 : max (1 : ℝ) 1 = 1 := by norm_num
    rw [h11]
    rcases le_total p.1 p.2 with h12 | h21
    · rw [max_eq_right h12]
      linarith
    · rw [max_eq_left h21]
      linarith
  have hr : MaxBigMEpigraphFeasible D 8 ((1, 1), 1, 1, 0) := by
    refine ⟨hp, Optimization.isBinary_one, Optimization.isBinary_zero, ?_⟩
    simp only [maxBigMSystem_iff]
    norm_num
  have hrmin :
      IsMinOn (fun r : (ℝ × ℝ) × ℝ × ℝ × ℝ ↦ r.2.1)
        {r | MaxBigMEpigraphFeasible D 8 r} ((1, 1), 1, 1, 0) :=
    (maxObj_bigM_epigraph_feasible_isMinOn_iff hD hM hr).mpr hmin
  exact ⟨hp, hmin, hr, hrmin⟩

end MaxObjective

end Papers.arxiv_2408_13487
