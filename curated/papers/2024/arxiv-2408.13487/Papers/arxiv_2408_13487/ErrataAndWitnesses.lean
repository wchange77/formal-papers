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

public import Papers.arxiv_2408_13487.MotivatingMax
public import Papers.arxiv_2408_13487.LinearizablePredicate

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Errata Counterexamples, Matrix Realizations, Non-Convexity Lower Bounds, and CEGIS Traces

Formalization of source-errata counterexamples, matrix realizations of Big-$M$ linearizations,
binary-variable necessity lower bounds, multi-constraint non-vacuity witnesses, and a concrete
CEGIS execution trace for Jian Cao, Liyong Lin, and Lele Li, *"Towards Automatic Linearization
via SMT Solving"* (`arXiv:2408.13487v1`).

## Main declarations

- **Unit circle erratum counterexample**:
  - `Papers.arxiv_2408_13487.unitCirclePred` and `Papers.arxiv_2408_13487.realPlaneBox`:
    the unit circle predicate `y 0 ^ 2 + y 1 ^ 2 = 1` on `ℝ²`.
  - `Papers.arxiv_2408_13487.literalLKLinearizable_unitCirclePred`: witness that the literal
    quantifier placement (`IsLiteralLKLinearizable`) holds at `(1, 1)`.
  - `Papers.arxiv_2408_13487.circleRatPoint`,
    `Papers.arxiv_2408_13487.not_isLKLinearizable_unitCirclePred`, and
    `Papers.arxiv_2408_13487.not_isLinearizable_unitCirclePred`: proof via rational
    parameterization, pigeonhole over `{0, 1}^k`, and midpoint convexity of slice polyhedra that
    the unit circle is not linearizable for any `(l, k)`.
- **Projection target and refutation quantifier errata**:
  - `Papers.arxiv_2408_13487.proj_liftedFeasibleSet_ne_domainBox` and
    `Papers.arxiv_2408_13487.remark1_projection_erratum_witness`: proof that the `y`-projection
    of the lifted feasible set equals `{y ∈ domainBox D | Φ y}` rather than `domainBox D`.
  - `Papers.arxiv_2408_13487.LiteralRefutationWitness` and
    `Papers.arxiv_2408_13487.formula2_refutation_erratum_witness`: proof that for `k = 1` the
    literal refutation formula can have no solutions on a non-reduction matrix.
- **Big-$M$ matrix realization for `max` and necessity of binary variables**:
  - `Papers.arxiv_2408_13487.maxBigMMatrix`: explicit `5 × 6` coefficient matrix realizing the
    five-inequality Big-$M$ system for `c = max a b`.
  - `Papers.arxiv_2408_13487.satisfiesMatrixIneq_maxBigMMatrix_iff`,
    `Papers.arxiv_2408_13487.isLKReduction_maxBigMMatrix_of_box`,
    `Papers.arxiv_2408_13487.isLKLinearizable_max_on_box`, and
    `Papers.arxiv_2408_13487.isLinearizable_max_on_box`: matrix equivalence and box-bounded
    `(5, 2)`-linearizability of `c = max a b` on `[-B, B]³`.
  - `Papers.arxiv_2408_13487.not_isLKLinearizable_max_zero_bools_of_pos` and
    `Papers.arxiv_2408_13487.not_isLKLinearizable_max_zero_bools`: impossibility of
    linearizing `c = max a b` without auxiliary binary variables.
- **Intended-domain non-vacuity witnesses and concrete CEGIS execution trace**:
  - `Papers.arxiv_2408_13487.maxBigMMatrix_concrete_witness` and
    `Papers.arxiv_2408_13487.conjEqOne_witness`: concrete non-vacuity witnesses for `max` on
    `[-2, 2]³` (`M = 8`) and multi-constraint conjunction `y 0 = 1 ∧ y 1 = 1` on `[0, 1]²`.
  - `Papers.arxiv_2408_13487.cegisTrace_execution_witness`: complete machine-checked multi-step
    CEGIS synthesis, counterexample refutation, dimension increment, and verification trace on
    `y 0 ≤ 1 ∧ y 1 ≤ 1` over `[0, 2]²`.

## Source correspondence

Corresponds to `ijcai19-multiauthor.tex`, Section 2.1 ("Motivating
Examples", lines 172–205) and Section 2.2 ("Methodology", lines 230–279).

## Formalization Notes

1. **Quantifier placement in Definition 1 (`ijcai19-multiauthor.tex`, lines 234–242)**: Placing
   $\bigvee_{\mathbf{u} \in \{0,1\}^k}$ outside $(\Phi(\mathbf{y}) \iff \mathbf{X}[\mathbf{y},
   \mathbf{u}, 1]^T \le \mathbf{0})$ makes every predicate `(1, 1)`-linearizable under the literal
   formula (`literalLKLinearizable_unitCirclePred`), whereas under the intended existential
   MILP-projection semantics the unit circle `y 0 ^ 2 + y 1 ^ 2 = 1` on `ℝ²` has no `(l, k)`-
   reduction for any `l, k` (`not_isLinearizable_unitCirclePred`).
2. **Projection target in Remark 1 (`ijcai19-multiauthor.tex`, lines 243–245)**: The `y`-projection
   of the lifted feasible set spans `{y ∈ domainBox D | Φ y}` rather than `domainBox D` whenever
   `Φ` is not identically true on `domainBox D` (`remark1_projection_erratum_witness`).
3. **Quantifier placement in Formula 2 (`ijcai19-multiauthor.tex`, lines 256–260 and 271–275)**:
   Negating the literal formula yields $\bigwedge_{\mathbf{u} \in \{0,1\}^k}$ on both branches,
   requiring $\mathbf{X}[\mathbf{y}, \mathbf{u}, 1]^T \le \mathbf{0}$ for *all* binary tuples
   $\mathbf{u}$ when $\neg\Phi(\mathbf{y})$ instead of *some* binary tuple $\mathbf{u}$. For
   `k = 1`, a non-reduction matrix can therefore possess zero literal refutation witnesses
   (`formula2_refutation_erratum_witness`).
-/

@[expose] public section

namespace Papers.arxiv_2408_13487

open scoped Matrix

/-! ### Unit circle erratum counterexample for literal quantifier placement -/

section UnitCircleErratum

/-- Predicate defining the unit circle `y 0 ^ 2 + y 1 ^ 2 = 1` in `ℝ²`. -/
def unitCirclePred (y : Fin 2 → ℝ) : Prop :=
  (y 0) ^ 2 + (y 1) ^ 2 = 1

/-- Definitional equality for `unitCirclePred`. -/
lemma unitCirclePred_def (y : Fin 2 → ℝ) :
    unitCirclePred y = ((y 0) ^ 2 + (y 1) ^ 2 = 1) :=
  rfl

/-- Unfolding equivalence for `unitCirclePred`. -/
@[simp, grind =]
lemma unitCirclePred_iff (y : Fin 2 → ℝ) :
    unitCirclePred y ↔ (y 0) ^ 2 + (y 1) ^ 2 = 1 :=
  Iff.rfl

/-- Unbounded two-dimensional Euclidean plane `ℝ²` represented as a box of `Set.univ`. -/
def realPlaneBox : Fin 2 → Set ℝ :=
  fun _ ↦ Set.univ

/-- Definitional equality for `realPlaneBox`. -/
lemma realPlaneBox_def :
    realPlaneBox = (fun _ : Fin 2 ↦ Set.univ) :=
  rfl

/-- Coordinate evaluation of `realPlaneBox`. -/
@[simp, grind =]
lemma realPlaneBox_apply (j : Fin 2) :
    realPlaneBox j = Set.univ :=
  rfl

private lemma mem_domainBox_realPlaneBox (y : Fin 2 → ℝ) :
    y ∈ domainBox realPlaneBox := by
  rw [mem_domainBox_iff]
  intro j
  simp

/-- Under the literal outer-disjunction quantifier placement, `unitCirclePred` on `ℝ²` satisfies
`IsLiteralLKLinearizable realPlaneBox unitCirclePred 1 1`. -/
theorem literalLKLinearizable_unitCirclePred :
    IsLiteralLKLinearizable realPlaneBox unitCirclePred 1 1 :=
  isLiteralLKLinearizable_one_one realPlaneBox unitCirclePred

/-- Stereographic rational parameterization of points on the unit circle indexed by `n : ℕ`. -/
noncomputable def circleRatPoint (n : ℕ) : Fin 2 → ℝ :=
  fun i ↦
    if i = 0 then (1 - (n : ℝ) ^ 2) / (1 + (n : ℝ) ^ 2)
    else 2 * (n : ℝ) / (1 + (n : ℝ) ^ 2)

/-- Definitional equality for `circleRatPoint`. -/
lemma circleRatPoint_def (n : ℕ) :
    circleRatPoint n =
      fun i ↦
        if i = 0 then (1 - (n : ℝ) ^ 2) / (1 + (n : ℝ) ^ 2)
        else 2 * (n : ℝ) / (1 + (n : ℝ) ^ 2) :=
  rfl

/-- First coordinate of `circleRatPoint n`. -/
@[simp]
lemma circleRatPoint_zero (n : ℕ) :
    circleRatPoint n 0 = (1 - (n : ℝ) ^ 2) / (1 + (n : ℝ) ^ 2) :=
  rfl

/-- Second coordinate of `circleRatPoint n`. -/
@[simp]
lemma circleRatPoint_one (n : ℕ) :
    circleRatPoint n 1 = 2 * (n : ℝ) / (1 + (n : ℝ) ^ 2) :=
  rfl

/-- Every rational point `circleRatPoint n` lies on the unit circle `unitCirclePred`. -/
theorem unitCirclePred_circleRatPoint (n : ℕ) :
    unitCirclePred (circleRatPoint n) := by
  rw [unitCirclePred_iff, circleRatPoint_zero, circleRatPoint_one]
  have hden : (1 : ℝ) + (n : ℝ) ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- The rational parameterization `circleRatPoint : ℕ → (Fin 2 → ℝ)` is injective. -/
theorem injective_circleRatPoint :
    Function.Injective circleRatPoint := by
  intro n m hnm
  have h0 : circleRatPoint n 0 = circleRatPoint m 0 := congrArg (fun f ↦ f 0) hnm
  rw [circleRatPoint_zero, circleRatPoint_zero] at h0
  have hn : (1 : ℝ) + (n : ℝ) ^ 2 ≠ 0 := by positivity
  have hm : (1 : ℝ) + (m : ℝ) ^ 2 ≠ 0 := by positivity
  have hcross : (1 - (n : ℝ) ^ 2) * (1 + (m : ℝ) ^ 2) =
      (1 - (m : ℝ) ^ 2) * (1 + (n : ℝ) ^ 2) :=
    (div_eq_div_iff hn hm).mp h0
  have hsq : (n : ℝ) ^ 2 = (m : ℝ) ^ 2 := by linarith
  have hcast : (n : ℝ) = (m : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]
  exact Nat.cast_injective hcast

/-- Under the existential MILP-projection semantics, the unit circle `unitCirclePred` on `ℝ²` is
not `(l, k)`-linearizable for any row count `l` and binary variable count `k`. -/
theorem not_isLKLinearizable_unitCirclePred (l k : ℕ) :
    ¬ IsLKLinearizable realPlaneBox unitCirclePred l k := by
  rw [isLKLinearizable_iff]
  rintro ⟨X, hX⟩
  have hpoly := isLKReduction_iff_eq_biUnion_polyhedra.mp hX
  have hex : ∀ n : ℕ, ∃ u : {u : Fin k → ℝ // IsBinaryTuple u},
      circleRatPoint n ∈ slicePolyhedron X u.1 := by
    intro n
    have hmem : circleRatPoint n ∈ {y ∈ domainBox realPlaneBox | unitCirclePred y} :=
      ⟨mem_domainBox_realPlaneBox _, unitCirclePred_circleRatPoint n⟩
    rw [hpoly] at hmem
    rcases hmem with ⟨_, hU⟩
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hU
    obtain ⟨u, hu, hslice⟩ := hU
    exact ⟨⟨u, hu⟩, hslice⟩
  choose f hf using hex
  let _ : Finite {u : Fin k → ℝ // IsBinaryTuple u} := finite_isBinaryTuple.to_subtype
  obtain ⟨n₁, n₂, hne, hfeq⟩ := Finite.exists_ne_map_eq_of_infinite f
  let u : Fin k → ℝ := (f n₁).1
  have hu : IsBinaryTuple u := (f n₁).2
  let p : Fin 2 → ℝ := circleRatPoint n₁
  let q : Fin 2 → ℝ := circleRatPoint n₂
  have hp : p ∈ slicePolyhedron X u := hf n₁
  have hq : q ∈ slicePolyhedron X u := by
    dsimp [q, u]
    rw [hfeq]
    exact hf n₂
  let mid : Fin 2 → ℝ := (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q
  have hmid_slice : mid ∈ slicePolyhedron X u :=
    (convex_slicePolyhedron X u) hp hq
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmid_mem : mid ∈ {y ∈ domainBox realPlaneBox | unitCirclePred y} := by
    rw [hpoly]
    refine ⟨mem_domainBox_realPlaneBox mid, ?_⟩
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    exact ⟨u, hu, hmid_slice⟩
  have hp_eq : (p 0) ^ 2 + (p 1) ^ 2 = 1 :=
    (unitCirclePred_iff p).mp (unitCirclePred_circleRatPoint n₁)
  have hq_eq : (q 0) ^ 2 + (q 1) ^ 2 = 1 :=
    (unitCirclePred_iff q).mp (unitCirclePred_circleRatPoint n₂)
  have hm_eq : (mid 0) ^ 2 + (mid 1) ^ 2 = 1 :=
    (unitCirclePred_iff mid).mp hmid_mem.2
  have hm0 : mid 0 = (1 / 2 : ℝ) * p 0 + (1 / 2 : ℝ) * q 0 := rfl
  have hm1 : mid 1 = (1 / 2 : ℝ) * p 1 + (1 / 2 : ℝ) * q 1 := rfl
  have hpar : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 =
      2 * ((p 0) ^ 2 + (p 1) ^ 2) + 2 * ((q 0) ^ 2 + (q 1) ^ 2) -
        4 * ((mid 0) ^ 2 + (mid 1) ^ 2) := by
    rw [hm0, hm1]
    ring
  have hsum0 : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 = 0 := by linarith
  have hsq0 : (p 0 - q 0) ^ 2 = 0 := by
    linarith [sq_nonneg (p 0 - q 0), sq_nonneg (p 1 - q 1)]
  have hsq1 : (p 1 - q 1) ^ 2 = 0 := by
    linarith [sq_nonneg (p 0 - q 0), sq_nonneg (p 1 - q 1)]
  have h0 : p 0 = q 0 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have h1 : p 1 = q 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq1)
  have hpq : p = q := by
    ext i
    fin_cases i <;> assumption
  exact hne (injective_circleRatPoint hpq)

/-- The unit circle `unitCirclePred` on `ℝ²` is not linearizable (`¬ IsLinearizable`). -/
theorem not_isLinearizable_unitCirclePred :
    ¬ IsLinearizable realPlaneBox unitCirclePred := by
  rw [isLinearizable_iff]
  rintro ⟨l, _, k, hlk⟩
  exact not_isLKLinearizable_unitCirclePred l k hlk

end UnitCircleErratum

/-! ### Projection target and literal refutation errata -/

section ProjectionAndRefutationErrata

/-- Whenever `Φ` fails at some point `y₀ ∈ domainBox D`, the `y`-projection of
`liftedFeasibleSet D X` for any `(l, k)`-reduction `X` is strictly smaller than `domainBox D`. -/
theorem proj_liftedFeasibleSet_ne_domainBox {m l k : ℕ} {D : Fin m → Set ℝ}
    {Φ : (Fin m → ℝ) → Prop} {X : Matrix (Fin l) (Fin (m + k + 1)) ℝ}
    (hX : IsLKReduction D Φ l k X) {y₀ : Fin m → ℝ}
    (hy₀ : y₀ ∈ domainBox D) (hnΦ : ¬ Φ y₀) :
    Prod.fst '' liftedFeasibleSet D X ≠ domainBox D := by
  rw [isLKReduction_iff_proj_eq.mp hX]
  intro heq
  have hmem : y₀ ∈ {y ∈ domainBox D | Φ y} := by
    rw [heq]
    exact hy₀
  exact hnΦ hmem.2

/-- Concrete witness for the projection-target erratum: for any `(l, k)`-reduction `X` of
`y 2 = max (y 0) (y 1)` on `[-1, 1]³`, the `y`-projection of `liftedFeasibleSet` does not span
`[-1, 1]³` because `(0, 0, 1) ∈ [-1, 1]³` is infeasible. -/
theorem remark1_projection_erratum_witness {l k : ℕ}
    {X : Matrix (Fin l) (Fin (3 + k + 1)) ℝ}
    (hX : IsLKReduction (fun _ : Fin 3 ↦ Set.Icc (-1 : ℝ) 1)
      (fun y ↦ y 2 = max (y 0) (y 1)) l k X) :
    Prod.fst '' liftedFeasibleSet (fun _ : Fin 3 ↦ Set.Icc (-1 : ℝ) 1) X ≠
      domainBox (fun _ : Fin 3 ↦ Set.Icc (-1 : ℝ) 1) := by
  let y₀ : Fin 3 → ℝ := fun i ↦ if i = 2 then 1 else 0
  have hy₀ : y₀ ∈ domainBox (fun _ : Fin 3 ↦ Set.Icc (-1 : ℝ) 1) := by
    rw [mem_domainBox_iff]
    intro j
    fin_cases j <;> simp [y₀]
  have hnΦ : ¬ (y₀ 2 = max (y₀ 0) (y₀ 1)) := by
    simp [y₀]
  exact proj_liftedFeasibleSet_ne_domainBox hX hy₀ hnΦ

/-- The literal counterexample predicate obtained by negating the outer-disjunction formula:
`y ∈ domainBox D` satisfies `(Φ y ∧ ∃ i, 0 < (X *ᵥ augVec y u) i) ∨ (¬ Φ y ∧ X *ᵥ augVec y u ≤ 0)`
for every binary tuple `u ∈ {0, 1}^k`. -/
def LiteralRefutationWitness {m l k : ℕ} (D : Fin m → Set ℝ)
    (Φ : (Fin m → ℝ) → Prop) (X : Matrix (Fin l) (Fin (m + k + 1)) ℝ)
    (y : Fin m → ℝ) : Prop :=
  y ∈ domainBox D ∧
    ∀ u : Fin k → ℝ, IsBinaryTuple u →
      (Φ y ∧ ∃ i : Fin l, 0 < (X *ᵥ augVec y u) i) ∨
        (¬ Φ y ∧ SatisfiesMatrixIneq X y u)

/-- Definitional equality for `LiteralRefutationWitness`. -/
lemma literalRefutationWitness_def {m l k : ℕ} (D : Fin m → Set ℝ)
    (Φ : (Fin m → ℝ) → Prop) (X : Matrix (Fin l) (Fin (m + k + 1)) ℝ)
    (y : Fin m → ℝ) :
    LiteralRefutationWitness D Φ X y =
      (y ∈ domainBox D ∧
        ∀ u : Fin k → ℝ, IsBinaryTuple u →
          (Φ y ∧ ∃ i : Fin l, 0 < (X *ᵥ augVec y u) i) ∨
            (¬ Φ y ∧ SatisfiesMatrixIneq X y u)) :=
  rfl

/-- Unfolding equivalence for `LiteralRefutationWitness`. -/
@[simp, grind =]
lemma literalRefutationWitness_iff {m l k : ℕ} {D : Fin m → Set ℝ}
    {Φ : (Fin m → ℝ) → Prop} {X : Matrix (Fin l) (Fin (m + k + 1)) ℝ}
    {y : Fin m → ℝ} :
    LiteralRefutationWitness D Φ X y ↔
      y ∈ domainBox D ∧
        ∀ u : Fin k → ℝ, IsBinaryTuple u →
          (Φ y ∧ ∃ i : Fin l, 0 < (X *ᵥ augVec y u) i) ∨
            (¬ Φ y ∧ SatisfiesMatrixIneq X y u) :=
  Iff.rfl

/-- When `k = 0`, existence of a `LiteralRefutationWitness` is equivalent to `¬ IsLKReduction`. -/
theorem exists_literalRefutationWitness_zero_iff {m l : ℕ} {D : Fin m → Set ℝ}
    {Φ : (Fin m → ℝ) → Prop} {X : Matrix (Fin l) (Fin (m + 0 + 1)) ℝ} :
    (∃ y : Fin m → ℝ, LiteralRefutationWitness D Φ X y) ↔ ¬ IsLKReduction D Φ l 0 X := by
  classical
  simp only [literalRefutationWitness_iff, isLKReduction_iff, not_forall, exists_prop]
  refine exists_congr fun y ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro hall hiff
    rcases hall 0 isBinaryTuple_zero with ⟨hΦ, i, hi⟩ | ⟨hnΦ, hsat⟩
    · obtain ⟨u, _, hu⟩ := hiff.mp hΦ
      have hu0 : u = 0 := Subsingleton.elim u 0
      subst hu0
      exact not_le_of_gt hi (satisfiesMatrixIneq_iff.mp hu i)
    · exact hnΦ (hiff.mpr ⟨0, isBinaryTuple_zero, hsat⟩)
  · intro hniff u _
    have hu0 : u = 0 := Subsingleton.elim u 0
    subst hu0
    rcases Classical.em (Φ y) with hΦ | hnΦ
    · refine Or.inl ⟨hΦ, ?_⟩
      by_contra hno
      push Not at hno
      exact hniff (iff_of_true hΦ ⟨0, isBinaryTuple_zero, satisfiesMatrixIneq_iff.mpr hno⟩)
    · refine Or.inr ⟨hnΦ, ?_⟩
      by_contra hnsat
      exact hniff (iff_of_false hnΦ fun ⟨v, _, hv⟩ ↦ hnsat (Subsingleton.elim v 0 ▸ hv))

/-- Candidate `1 × 3` matrix encoding `y 0 + 2 * u 0 - 1 ≤ 0` for `m = 1, l = 1, k = 1`. -/
def formula2ErratumMatrix : Matrix (Fin 1) (Fin 3) ℝ :=
  Matrix.of fun _ j ↦
    match j.1 with
    | 0 => 1
    | 1 => 2
    | _ => -1

/-- Definitional equality for `formula2ErratumMatrix`. -/
lemma formula2ErratumMatrix_def :
    formula2ErratumMatrix =
      Matrix.of (fun (_ : Fin 1) (j : Fin 3) ↦
        match j.1 with
        | 0 => 1
        | 1 => 2
        | _ => -1) :=
  rfl

/-- Entry evaluation of `formula2ErratumMatrix`. -/
@[simp]
lemma formula2ErratumMatrix_apply (i : Fin 1) (j : Fin 3) :
    formula2ErratumMatrix i j =
      match j.1 with
      | 0 => 1
      | 1 => 2
      | _ => -1 :=
  rfl

private lemma formula2ErratumMatrix_mulVec (y u : Fin 1 → ℝ) :
    (formula2ErratumMatrix *ᵥ augVec y u) 0 = y 0 + 2 * u 0 - 1 := by
  have hy0 : augVec y u 0 = y 0 := augVec_castAdd_castAdd y u 0
  have hu0 : augVec y u 1 = u 0 := augVec_castAdd_natAdd y u 0
  have h1 : augVec y u 2 = 1 := augVec_natAdd y u 0
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_one]
  change formula2ErratumMatrix 0 0 * augVec y u 0 +
      formula2ErratumMatrix 0 1 * augVec y u 1 +
      formula2ErratumMatrix 0 2 * augVec y u 2 = y 0 + 2 * u 0 - 1
  rw [hy0, hu0, h1]
  simp [formula2ErratumMatrix_apply]
  ring

/-- Counterexample witnessing the refutation quantifier erratum for `k = 1`: on `[-1, 1]`,
`formula2ErratumMatrix` (`y 0 + 2 * u 0 - 1 ≤ 0`) is not a `(1, 1)`-reduction of `y 0 ≤ 0`
(refuted at `y 0 = 1` via `u 0 = 0`), yet no `y ∈ [-1, 1]` satisfies `LiteralRefutationWitness`. -/
theorem formula2_refutation_erratum_witness :
    ¬ IsLKReduction (fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1) (fun y ↦ y 0 ≤ 0)
        1 1 formula2ErratumMatrix ∧
      ¬ ∃ y : Fin 1 → ℝ,
        LiteralRefutationWitness (m := 1) (l := 1) (k := 1)
          (fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1) (fun y ↦ y 0 ≤ 0)
          formula2ErratumMatrix y := by
  constructor
  · rw [isLKReduction_iff]
    intro hred
    let y₁ : Fin 1 → ℝ := fun _ ↦ 1
    have hy₁ : y₁ ∈ domainBox (fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1) := by
      rw [mem_domainBox_iff]
      intro j
      fin_cases j
      simp [y₁]
    have hsat : SatisfiesMatrixIneq (m := 1) (l := 1) (k := 1)
        formula2ErratumMatrix y₁ 0 := by
      rw [satisfiesMatrixIneq_iff]
      intro i
      fin_cases i
      change (formula2ErratumMatrix *ᵥ augVec y₁ (0 : Fin 1 → ℝ)) 0 ≤ 0
      rw [formula2ErratumMatrix_mulVec]
      simp [y₁]
    have hle : y₁ 0 ≤ 0 := (hred y₁ hy₁).mpr ⟨0, isBinaryTuple_zero, hsat⟩
    simp [y₁] at hle
    norm_num at hle
  · rintro ⟨y, hy, hall⟩
    rw [mem_domainBox_iff] at hy
    have hy0 : -1 ≤ y 0 ∧ y 0 ≤ 1 := hy 0
    rcases le_or_gt (y 0) 0 with hle | hgt
    · rcases hall 0 isBinaryTuple_zero with ⟨_, i, hi⟩ | ⟨hnle, _⟩
      · fin_cases i
        change 0 < (formula2ErratumMatrix *ᵥ augVec y (0 : Fin 1 → ℝ)) 0 at hi
        rw [formula2ErratumMatrix_mulVec] at hi
        simp only [Pi.zero_apply] at hi
        linarith
      · exact hnle hle
    · let u₁ : Fin 1 → ℝ := fun _ ↦ 1
      have hu₁ : IsBinaryTuple u₁ := by
        rw [isBinaryTuple_iff]
        intro r
        exact Optimization.isBinary_one
      rcases hall u₁ hu₁ with ⟨hle, _⟩ | ⟨_, hsat⟩
      · linarith
      · have h0 := satisfiesMatrixIneq_iff.mp hsat 0
        rw [formula2ErratumMatrix_mulVec] at h0
        simp [u₁] at h0
        linarith

end ProjectionAndRefutationErrata

/-! ### Matrix realization of Big-$M$ `max` linearization and binary-variable necessity -/

section MaxBigMMatrixSection

/-- Explicit `5 × 6` coefficient matrix realizing the five-inequality Big-$M$ system for
`y 2 = max (y 0) (y 1)` with binary variables `u 0, u 1` and constant `M`:
row 0 is `y 0 - y 2 ≤ 0`, row 1 is `y 1 - y 2 ≤ 0`, row 2 is `-y 0 + y 2 + M * u 0 - M ≤ 0`,
row 3 is `-y 1 + y 2 + M * u 1 - M ≤ 0`, and row 4 is `-u 0 - u 1 + 1 ≤ 0`. -/
def maxBigMMatrix (M : ℝ) : Matrix (Fin 5) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1
    | 0, 2 => -1
    | 1, 1 => 1
    | 1, 2 => -1
    | 2, 0 => -1
    | 2, 2 => 1
    | 2, 3 => M
    | 2, 5 => -M
    | 3, 1 => -1
    | 3, 2 => 1
    | 3, 4 => M
    | 3, 5 => -M
    | 4, 3 => -1
    | 4, 4 => -1
    | 4, 5 => 1
    | _, _ => 0

/-- Definitional equality for `maxBigMMatrix`. -/
lemma maxBigMMatrix_def (M : ℝ) :
    maxBigMMatrix M =
      Matrix.of (fun (i : Fin 5) (j : Fin 6) ↦
        match i.1, j.1 with
        | 0, 0 => 1
        | 0, 2 => -1
        | 1, 1 => 1
        | 1, 2 => -1
        | 2, 0 => -1
        | 2, 2 => 1
        | 2, 3 => M
        | 2, 5 => -M
        | 3, 1 => -1
        | 3, 2 => 1
        | 3, 4 => M
        | 3, 5 => -M
        | 4, 3 => -1
        | 4, 4 => -1
        | 4, 5 => 1
        | _, _ => 0) :=
  rfl

/-- Entry evaluation of `maxBigMMatrix M`. -/
@[simp]
lemma maxBigMMatrix_apply (M : ℝ) (i : Fin 5) (j : Fin 6) :
    maxBigMMatrix M i j =
      match i.1, j.1 with
      | 0, 0 => 1
      | 0, 2 => -1
      | 1, 1 => 1
      | 1, 2 => -1
      | 2, 0 => -1
      | 2, 2 => 1
      | 2, 3 => M
      | 2, 5 => -M
      | 3, 1 => -1
      | 3, 2 => 1
      | 3, 4 => M
      | 3, 5 => -M
      | 4, 3 => -1
      | 4, 4 => -1
      | 4, 5 => 1
      | _, _ => 0 :=
  rfl

private lemma maxBigMMatrix_mulVec_rows (M : ℝ) (y : Fin 3 → ℝ) (u : Fin 2 → ℝ) :
    (maxBigMMatrix M *ᵥ augVec y u) 0 = y 0 - y 2 ∧
      (maxBigMMatrix M *ᵥ augVec y u) 1 = y 1 - y 2 ∧
      (maxBigMMatrix M *ᵥ augVec y u) 2 = -y 0 + y 2 + M * u 0 - M ∧
      (maxBigMMatrix M *ᵥ augVec y u) 3 = -y 1 + y 2 + M * u 1 - M ∧
      (maxBigMMatrix M *ᵥ augVec y u) 4 = -u 0 - u 1 + 1 := by
  have hy0 : augVec y u 0 = y 0 := augVec_castAdd_castAdd y u 0
  have hy1 : augVec y u 1 = y 1 := augVec_castAdd_castAdd y u 1
  have hy2 : augVec y u 2 = y 2 := augVec_castAdd_castAdd y u 2
  have hu0 : augVec y u 3 = u 0 := augVec_castAdd_natAdd y u 0
  have hu1 : augVec y u 4 = u 1 := augVec_castAdd_natAdd y u 1
  have h1 : augVec y u 5 = 1 := augVec_natAdd y u 0
  have hexpand : ∀ i : Fin 5, (maxBigMMatrix M *ᵥ augVec y u) i =
      maxBigMMatrix M i 0 * y 0 + maxBigMMatrix M i 1 * y 1 +
        maxBigMMatrix M i 2 * y 2 + maxBigMMatrix M i 3 * u 0 +
        maxBigMMatrix M i 4 * u 1 + maxBigMMatrix M i 5 * 1 := by
    intro i
    rw [Matrix.mulVec, dotProduct,
      Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_one]
    change maxBigMMatrix M i 0 * augVec y u 0 + maxBigMMatrix M i 1 * augVec y u 1 +
        maxBigMMatrix M i 2 * augVec y u 2 + maxBigMMatrix M i 3 * augVec y u 3 +
        maxBigMMatrix M i 4 * augVec y u 4 + maxBigMMatrix M i 5 * augVec y u 5 = _
    rw [hy0, hy1, hy2, hu0, hu1, h1]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [hexpand _]
      simp [maxBigMMatrix_apply]
      ring

/-- The matrix inequality system `SatisfiesMatrixIneq (maxBigMMatrix M) y u` holds if and only
if `MaxBigMSystem (y 0) (y 1) (y 2) M (u 0) (u 1)` holds. -/
theorem satisfiesMatrixIneq_maxBigMMatrix_iff (M : ℝ) (y : Fin 3 → ℝ) (u : Fin 2 → ℝ) :
    SatisfiesMatrixIneq (maxBigMMatrix M) y u ↔
      MaxBigMSystem (y 0) (y 1) (y 2) M (u 0) (u 1) := by
  obtain ⟨hr0, hr1, hr2, hr3, hr4⟩ := maxBigMMatrix_mulVec_rows M y u
  rw [satisfiesMatrixIneq_iff, maxBigMSystem_iff,
    Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ,
    Fin.forall_fin_succ, Fin.forall_fin_one]
  change (maxBigMMatrix M *ᵥ augVec y u) 0 ≤ 0 ∧
      (maxBigMMatrix M *ᵥ augVec y u) 1 ≤ 0 ∧
      (maxBigMMatrix M *ᵥ augVec y u) 2 ≤ 0 ∧
      (maxBigMMatrix M *ᵥ augVec y u) 3 ≤ 0 ∧
      (maxBigMMatrix M *ᵥ augVec y u) 4 ≤ 0 ↔ _
  rw [hr0, hr1, hr2, hr3, hr4]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Whenever `3 * B + 1 < M`, `maxBigMMatrix M` is a `(5, 2)`-reduction of `y 2 = max (y 0) (y 1)`
on the symmetric box `[-B, B]³`. -/
theorem isLKReduction_maxBigMMatrix_of_box {B M : ℝ} (hM : 3 * B + 1 < M) :
    IsLKReduction (fun _ : Fin 3 ↦ Set.Icc (-B) B)
      (fun y ↦ y 2 = max (y 0) (y 1)) 5 2 (maxBigMMatrix M) := by
  rw [isLKReduction_iff]
  intro y hy
  rw [mem_domainBox_iff] at hy
  have hbox := max_eq_iff_exists_maxBigMSystem_of_box
    (abs_le.mpr (hy 0)) (abs_le.mpr (hy 1)) (abs_le.mpr (hy 2)) hM
  rw [hbox]
  constructor
  · rintro ⟨u₁, u₂, hu₁, hu₂, hsys⟩
    refine ⟨fun r ↦ if r = 0 then u₁ else u₂, ?_, ?_⟩
    · rw [isBinaryTuple_iff, Fin.forall_fin_two]
      exact ⟨hu₁, hu₂⟩
    · rw [satisfiesMatrixIneq_maxBigMMatrix_iff]
      exact hsys
  · rintro ⟨u, hu, hsat⟩
    rw [isBinaryTuple_iff] at hu
    rw [satisfiesMatrixIneq_maxBigMMatrix_iff] at hsat
    exact ⟨u 0, u 1, hu 0, hu 1, hsat⟩

/-- For every `B ≥ 0`, the constraint `y 2 = max (y 0) (y 1)` is `(5, 2)`-linearizable on
`[-B, B]³`. -/
theorem isLKLinearizable_max_on_box {B : ℝ} (hB : 0 ≤ B) :
    IsLKLinearizable (fun _ : Fin 3 ↦ Set.Icc (-B) B)
      (fun y ↦ y 2 = max (y 0) (y 1)) 5 2 := by
  rw [isLKLinearizable_iff]
  exact ⟨maxBigMMatrix (4 * B + 2), isLKReduction_maxBigMMatrix_of_box (by linarith)⟩

/-- For every `B ≥ 0`, the constraint `y 2 = max (y 0) (y 1)` is linearizable on `[-B, B]³`. -/
theorem isLinearizable_max_on_box {B : ℝ} (hB : 0 ≤ B) :
    IsLinearizable (fun _ : Fin 3 ↦ Set.Icc (-B) B)
      (fun y ↦ y 2 = max (y 0) (y 1)) := by
  rw [isLinearizable_iff]
  exact ⟨5, by norm_num, 2, isLKLinearizable_max_on_box hB⟩

/-- For any positive box radius `B > 0`, the constraint `y 2 = max (y 0) (y 1)` on `[-B, B]³`
is not `(l, 0)`-linearizable without auxiliary binary variables (`k = 0`). -/
theorem not_isLKLinearizable_max_zero_bools_of_pos {B : ℝ} (hB : 0 < B) (l : ℕ) :
    ¬ IsLKLinearizable (fun _ : Fin 3 ↦ Set.Icc (-B) B)
        (fun y ↦ y 2 = max (y 0) (y 1)) l 0 := by
  rw [isLKLinearizable_iff]
  rintro ⟨X, hX⟩
  obtain ⟨p, hp0, hp1, hp2⟩ : ∃ p : Fin 3 → ℝ, p 0 = B ∧ p 1 = 0 ∧ p 2 = B :=
    ⟨fun i ↦ match i.1 with | 0 => B | 1 => 0 | _ => B, rfl, rfl, rfl⟩
  obtain ⟨q, hq0, hq1, hq2⟩ : ∃ q : Fin 3 → ℝ, q 0 = 0 ∧ q 1 = B ∧ q 2 = B :=
    ⟨fun i ↦ match i.1 with | 0 => 0 | _ => B, rfl, rfl, rfl⟩
  have hp_dom : p ∈ domainBox (fun _ : Fin 3 ↦ Set.Icc (-B) B) := by
    rw [mem_domainBox_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
    change p 0 ∈ Set.Icc (-B) B ∧ p 1 ∈ Set.Icc (-B) B ∧ p 2 ∈ Set.Icc (-B) B
    rw [hp0, hp1, hp2]
    exact ⟨⟨by linarith only [hB], le_rfl⟩, ⟨by linarith only [hB], hB.le⟩,
      ⟨by linarith only [hB], le_rfl⟩⟩
  have hq_dom : q ∈ domainBox (fun _ : Fin 3 ↦ Set.Icc (-B) B) := by
    rw [mem_domainBox_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
    change q 0 ∈ Set.Icc (-B) B ∧ q 1 ∈ Set.Icc (-B) B ∧ q 2 ∈ Set.Icc (-B) B
    rw [hq0, hq1, hq2]
    exact ⟨⟨by linarith only [hB], hB.le⟩, ⟨by linarith only [hB], le_rfl⟩,
      ⟨by linarith only [hB], le_rfl⟩⟩
  have hp_max : p 2 = max (p 0) (p 1) := by
    rw [hp0, hp1, hp2, max_eq_left hB.le]
  have hq_max : q 2 = max (q 0) (q 1) := by
    rw [hq0, hq1, hq2, max_eq_right hB.le]
  obtain ⟨up, _, hpsat⟩ := (isLKReduction_iff.mp hX p hp_dom).mp hp_max
  obtain ⟨uq, _, hqsat⟩ := (isLKReduction_iff.mp hX q hq_dom).mp hq_max
  have hup0 : up = 0 := Subsingleton.elim up 0
  have huq0 : uq = 0 := Subsingleton.elim uq 0
  rw [hup0] at hpsat
  rw [huq0] at hqsat
  have hp_slice : p ∈ slicePolyhedron X 0 :=
    (satisfiesMatrixIneq_iff_mem_slicePolyhedron (m := 3) (l := l) (k := 0)).mp hpsat
  have hq_slice : q ∈ slicePolyhedron X 0 :=
    (satisfiesMatrixIneq_iff_mem_slicePolyhedron (m := 3) (l := l) (k := 0)).mp hqsat
  obtain ⟨mid, hmid_eq⟩ : ∃ mid : Fin 3 → ℝ, mid = (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q :=
    ⟨_, rfl⟩
  have hmid_slice : mid ∈ slicePolyhedron (m := 3) (l := l) (k := 0) X 0 := by
    rw [hmid_eq]
    exact (convex_slicePolyhedron (m := 3) (l := l) (k := 0) X 0) hp_slice hq_slice
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hm0 : mid 0 = B / 2 := by
    rw [hmid_eq]
    change (1 / 2 : ℝ) * p 0 + (1 / 2 : ℝ) * q 0 = B / 2
    rw [hp0, hq0]
    ring
  have hm1 : mid 1 = B / 2 := by
    rw [hmid_eq]
    change (1 / 2 : ℝ) * p 1 + (1 / 2 : ℝ) * q 1 = B / 2
    rw [hp1, hq1]
    ring
  have hm2 : mid 2 = B := by
    rw [hmid_eq]
    change (1 / 2 : ℝ) * p 2 + (1 / 2 : ℝ) * q 2 = B
    rw [hp2, hq2]
    ring
  have hmid_dom : mid ∈ domainBox (fun _ : Fin 3 ↦ Set.Icc (-B) B) := by
    rw [mem_domainBox_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
    change mid 0 ∈ Set.Icc (-B) B ∧ mid 1 ∈ Set.Icc (-B) B ∧ mid 2 ∈ Set.Icc (-B) B
    rw [hm0, hm1, hm2]
    exact ⟨⟨by linarith only [hB], by linarith only [hB]⟩,
      ⟨by linarith only [hB], by linarith only [hB]⟩,
      ⟨by linarith only [hB], le_rfl⟩⟩
  have hmid_sat : SatisfiesMatrixIneq (m := 3) (l := l) (k := 0) X mid 0 :=
    (satisfiesMatrixIneq_iff_mem_slicePolyhedron (m := 3) (l := l) (k := 0)).mpr hmid_slice
  have hmid_max : mid 2 = max (mid 0) (mid 1) :=
    (isLKReduction_iff.mp hX mid hmid_dom).mpr ⟨0, isBinaryTuple_zero, hmid_sat⟩
  rw [hm0, hm1, hm2, max_self] at hmid_max
  linarith only [hB, hmid_max]

/-- On `[-1, 1]³`, the constraint `y 2 = max (y 0) (y 1)` is not `(l, 0)`-linearizable for any
row count `l` without auxiliary binary variables (`k = 0`). -/
theorem not_isLKLinearizable_max_zero_bools (l : ℕ) :
    ¬ IsLKLinearizable (fun _ : Fin 3 ↦ Set.Icc (-1 : ℝ) 1)
        (fun y ↦ y 2 = max (y 0) (y 1)) l 0 :=
  not_isLKLinearizable_max_zero_bools_of_pos zero_lt_one l

end MaxBigMMatrixSection

/-! ### Intended-domain non-vacuity witnesses and concrete CEGIS execution trace -/

section NonVacuityAndCegisTrace

/-- Concrete non-vacuity witness for `maxBigMMatrix 8` on `[-2, 2]³` (`B = 2`, `M = 8`):
`maxBigMMatrix 8` is a `(5, 2)`-reduction of `y 2 = max (y 0) (y 1)`, `y 2 = max (y 0) (y 1)` is
linearizable on `[-2, 2]³`, `(1, -2, 1)` is feasible with binary witness `(1, 0)`, and
`(1, -2, 0)` is infeasible for all binary pairs. -/
theorem maxBigMMatrix_concrete_witness :
    let D : Fin 3 → Set ℝ := fun _ ↦ Set.Icc (-2 : ℝ) 2
    let Φ : (Fin 3 → ℝ) → Prop := fun y ↦ y 2 = max (y 0) (y 1)
    let yPos : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else if i = 1 then -2 else 1
    let uPos : Fin 2 → ℝ := fun r ↦ if r = 0 then 1 else 0
    let yNeg : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else if i = 1 then -2 else 0
    IsLKReduction D Φ 5 2 (maxBigMMatrix 8) ∧
      IsLinearizable D Φ ∧
      (yPos ∈ domainBox D ∧ Φ yPos ∧
        IsBinaryTuple uPos ∧ SatisfiesMatrixIneq (maxBigMMatrix 8) yPos uPos) ∧
      (yNeg ∈ domainBox D ∧ ¬ Φ yNeg ∧
        ∀ u : Fin 2 → ℝ, IsBinaryTuple u → ¬ SatisfiesMatrixIneq (maxBigMMatrix 8) yNeg u) := by
  intro D Φ yPos uPos yNeg
  have hred : IsLKReduction D Φ 5 2 (maxBigMMatrix 8) :=
    isLKReduction_maxBigMMatrix_of_box (B := 2) (M := 8) (by norm_num)
  have hlin : IsLinearizable D Φ :=
    isLinearizable_max_on_box (B := 2) (by norm_num)
  have hyPos_dom : yPos ∈ domainBox D := by
    rw [mem_domainBox_iff]
    intro j
    fin_cases j <;> simp [D, yPos] <;> norm_num
  have hyPos_Φ : Φ yPos := by
    simp [Φ, yPos]
    norm_num
  have huPos : IsBinaryTuple uPos := by
    rw [isBinaryTuple_iff, Fin.forall_fin_two]
    exact ⟨Optimization.isBinary_one, Optimization.isBinary_zero⟩
  have hyPos_sat : SatisfiesMatrixIneq (maxBigMMatrix 8) yPos uPos := by
    rw [satisfiesMatrixIneq_maxBigMMatrix_iff, maxBigMSystem_iff]
    simp [yPos, uPos]
    norm_num
  have hyNeg_dom : yNeg ∈ domainBox D := by
    rw [mem_domainBox_iff]
    intro j
    fin_cases j
    · simp [D, yNeg]; norm_num
    · simp [D, yNeg]
    · simp [D, yNeg]
  have hyNeg_Φ : ¬ Φ yNeg := by
    simp [Φ, yNeg]
    norm_num
  have hyNeg_nsat :
      ∀ u : Fin 2 → ℝ, IsBinaryTuple u → ¬ SatisfiesMatrixIneq (maxBigMMatrix 8) yNeg u := by
    intro u hu hsat
    exact hyNeg_Φ ((isLKReduction_iff.mp hred yNeg hyNeg_dom).mpr ⟨u, hu, hsat⟩)
  exact ⟨hred, hlin, ⟨hyPos_dom, hyPos_Φ, huPos, hyPos_sat⟩,
    ⟨hyNeg_dom, hyNeg_Φ, hyNeg_nsat⟩⟩

/-- Compact `1 × 3` matrix `-y 0 - y 1 + 2 ≤ 0` realizing the conjunction `y 0 = 1 ∧ y 1 = 1`
on the unit square `[0, 1]²`. -/
def conjEqOneUnitBoxMatrix : Matrix (Fin 1) (Fin 3) ℝ :=
  Matrix.of fun _ j ↦
    match j.1 with
    | 0 => -1
    | 1 => -1
    | _ => 2

/-- Definitional equality for `conjEqOneUnitBoxMatrix`. -/
lemma conjEqOneUnitBoxMatrix_def :
    conjEqOneUnitBoxMatrix =
      Matrix.of (fun (_ : Fin 1) (j : Fin 3) ↦
        match j.1 with
        | 0 => -1
        | 1 => -1
        | _ => 2) :=
  rfl

/-- Entry evaluation of `conjEqOneUnitBoxMatrix`. -/
@[simp]
lemma conjEqOneUnitBoxMatrix_apply (i : Fin 1) (j : Fin 3) :
    conjEqOneUnitBoxMatrix i j =
      match j.1 with
      | 0 => -1
      | 1 => -1
      | _ => 2 :=
  rfl

private lemma conjEqOneUnitBoxMatrix_mulVec (y : Fin 2 → ℝ) (u : Fin 0 → ℝ) :
    (conjEqOneUnitBoxMatrix *ᵥ augVec y u) 0 = -y 0 - y 1 + 2 := by
  have hy0 : augVec y u 0 = y 0 := augVec_castAdd_castAdd y u 0
  have hy1 : augVec y u 1 = y 1 := augVec_castAdd_castAdd y u 1
  have h1 : augVec y u 2 = 1 := augVec_natAdd y u 0
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_one]
  change conjEqOneUnitBoxMatrix 0 0 * augVec y u 0 +
      conjEqOneUnitBoxMatrix 0 1 * augVec y u 1 +
      conjEqOneUnitBoxMatrix 0 2 * augVec y u 2 = -y 0 - y 1 + 2
  rw [hy0, hy1, h1]
  simp [conjEqOneUnitBoxMatrix_apply]
  ring

/-- Intended-domain non-vacuity witness for multi-constraint conjunction over `Fin 2 → ℝ`: on
`[0, 1]²`, `y 0 = 1 ∧ y 1 = 1` has both the compact `(1, 0)`-reduction `conjEqOneUnitBoxMatrix`
and the general `(4, 0)`-conjunction linearization (`IsLKLinearizable.and`), with positive witness
`(1, 1)` and negative witness `(1, 0)`. -/
theorem conjEqOne_witness :
    let D : Fin 2 → Set ℝ := fun _ ↦ Set.Icc (0 : ℝ) 1
    let Φ : (Fin 2 → ℝ) → Prop := fun y ↦ y 0 = 1 ∧ y 1 = 1
    let yPos : Fin 2 → ℝ := fun _ ↦ 1
    let yNeg : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    IsLKReduction D Φ 1 0 conjEqOneUnitBoxMatrix ∧
      IsLKLinearizable D Φ 4 0 ∧
      IsLinearizable D Φ ∧
      (yPos ∈ domainBox D ∧ Φ yPos ∧
        SatisfiesMatrixIneq (m := 2) (l := 1) (k := 0) conjEqOneUnitBoxMatrix yPos 0) ∧
      (yNeg ∈ domainBox D ∧ ¬ Φ yNeg ∧
        ¬ SatisfiesMatrixIneq (m := 2) (l := 1) (k := 0) conjEqOneUnitBoxMatrix yNeg 0) := by
  intro D Φ yPos yNeg
  have hred : IsLKReduction D Φ 1 0 conjEqOneUnitBoxMatrix := by
    rw [isLKReduction_iff]
    intro y hy
    rw [mem_domainBox_iff] at hy
    have hy0 : 0 ≤ y 0 ∧ y 0 ≤ 1 := hy 0
    have hy1 : 0 ≤ y 1 ∧ y 1 ≤ 1 := hy 1
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨0, isBinaryTuple_zero, ?_⟩
      rw [satisfiesMatrixIneq_iff]
      intro i
      fin_cases i
      change (conjEqOneUnitBoxMatrix *ᵥ augVec y (0 : Fin 0 → ℝ)) 0 ≤ 0
      rw [conjEqOneUnitBoxMatrix_mulVec]
      linarith
    · rintro ⟨u, _, hsat⟩
      have h0 := satisfiesMatrixIneq_iff.mp hsat 0
      rw [conjEqOneUnitBoxMatrix_mulVec] at h0
      exact ⟨by linarith, by linarith⟩
  have hlin40 : IsLKLinearizable D Φ 4 0 := by
    let e₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let e₁ : Fin 2 → ℝ := fun i ↦ if i = 1 then 1 else 0
    have h₁ : IsLKLinearizable D (fun y : Fin 2 → ℝ ↦ e₀ ⬝ᵥ y = 1) 2 0 :=
      isLKLinearizable_affine_eq D e₀ 1
    have h₂ : IsLKLinearizable D (fun y : Fin 2 → ℝ ↦ e₁ ⬝ᵥ y = 1) 2 0 :=
      isLKLinearizable_affine_eq D e₁ 1
    have he₀ : ∀ y : Fin 2 → ℝ, e₀ ⬝ᵥ y = y 0 := fun y ↦ by
      rw [dotProduct, Fin.sum_univ_two]
      simp [e₀]
    have he₁ : ∀ y : Fin 2 → ℝ, e₁ ⬝ᵥ y = y 1 := fun y ↦ by
      rw [dotProduct, Fin.sum_univ_two]
      simp [e₁]
    have h1' : IsLKLinearizable D (fun y : Fin 2 → ℝ ↦ y 0 = 1) 2 0 := by
      simpa only [he₀] using h₁
    have h2' : IsLKLinearizable D (fun y : Fin 2 → ℝ ↦ y 1 = 1) 2 0 := by
      simpa only [he₁] using h₂
    exact h1'.and h2'
  have hlin : IsLinearizable D Φ := by
    rw [isLinearizable_iff]
    exact ⟨1, le_rfl, 0, ⟨conjEqOneUnitBoxMatrix, hred⟩⟩
  have hyPos_dom : yPos ∈ domainBox D := by
    rw [mem_domainBox_iff]
    intro j
    fin_cases j <;> simp [D, yPos]
  have hyPos_Φ : Φ yPos := ⟨rfl, rfl⟩
  have hyPos_sat :
      SatisfiesMatrixIneq (m := 2) (l := 1) (k := 0) conjEqOneUnitBoxMatrix yPos 0 := by
    obtain ⟨u, _, hsat⟩ := (isLKReduction_iff.mp hred yPos hyPos_dom).mp hyPos_Φ
    exact Subsingleton.elim u 0 ▸ hsat
  have hyNeg_dom : yNeg ∈ domainBox D := by
    rw [mem_domainBox_iff]
    intro j
    fin_cases j <;> simp [D, yNeg]
  have hyNeg_Φ : ¬ Φ yNeg := by
    simp [Φ, yNeg]
  have hyNeg_nsat :
      ¬ SatisfiesMatrixIneq (m := 2) (l := 1) (k := 0) conjEqOneUnitBoxMatrix yNeg 0 := by
    intro hsat
    exact hyNeg_Φ ((isLKReduction_iff.mp hred yNeg hyNeg_dom).mpr ⟨0, isBinaryTuple_zero, hsat⟩)
  exact ⟨hred, hlin40, hlin, ⟨hyPos_dom, hyPos_Φ, hyPos_sat⟩,
    ⟨hyNeg_dom, hyNeg_Φ, hyNeg_nsat⟩⟩

/-- Domain box `[0, 2]²` in `Fin 2 → ℝ` for the concrete CEGIS execution trace. -/
def cegisTraceDomain : Fin 2 → Set ℝ :=
  fun _ ↦ Set.Icc 0 2

/-- Definitional equality for `cegisTraceDomain`. -/
lemma cegisTraceDomain_def :
    cegisTraceDomain = (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 2) :=
  rfl

/-- Coordinate evaluation of `cegisTraceDomain`. -/
@[simp, grind =]
lemma cegisTraceDomain_apply (j : Fin 2) :
    cegisTraceDomain j = Set.Icc (0 : ℝ) 2 :=
  rfl

/-- Target two-constraint predicate `y 0 ≤ 1 ∧ y 1 ≤ 1` for the concrete CEGIS execution trace. -/
def cegisTracePred (y : Fin 2 → ℝ) : Prop :=
  y 0 ≤ 1 ∧ y 1 ≤ 1

/-- Definitional equality for `cegisTracePred`. -/
lemma cegisTracePred_def (y : Fin 2 → ℝ) :
    cegisTracePred y = (y 0 ≤ 1 ∧ y 1 ≤ 1) :=
  rfl

/-- Unfolding equivalence for `cegisTracePred`. -/
@[simp, grind =]
lemma cegisTracePred_iff (y : Fin 2 → ℝ) :
    cegisTracePred y ↔ y 0 ≤ 1 ∧ y 1 ≤ 1 :=
  Iff.rfl

/-- Initial `(1, 0)` CEGIS candidate matrix encoding `y 0 + y 1 - 1 ≤ 0`. -/
def cegisTraceCand1 : Matrix (Fin 1) (Fin 3) ℝ :=
  Matrix.of fun _ j ↦
    match j.1 with
    | 0 => 1
    | 1 => 1
    | _ => -1

/-- Definitional equality for `cegisTraceCand1`. -/
lemma cegisTraceCand1_def :
    cegisTraceCand1 =
      Matrix.of (fun (_ : Fin 1) (j : Fin 3) ↦
        match j.1 with
        | 0 => 1
        | 1 => 1
        | _ => -1) :=
  rfl

/-- Entry evaluation of `cegisTraceCand1`. -/
@[simp]
lemma cegisTraceCand1_apply (i : Fin 1) (j : Fin 3) :
    cegisTraceCand1 i j =
      match j.1 with
      | 0 => 1
      | 1 => 1
      | _ => -1 :=
  rfl

private lemma cegisTraceCand1_mulVec (y : Fin 2 → ℝ) (u : Fin 0 → ℝ) :
    (cegisTraceCand1 *ᵥ augVec y u) 0 = y 0 + y 1 - 1 := by
  have hy0 : augVec y u 0 = y 0 := augVec_castAdd_castAdd y u 0
  have hy1 : augVec y u 1 = y 1 := augVec_castAdd_castAdd y u 1
  have h1 : augVec y u 2 = 1 := augVec_natAdd y u 0
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_one]
  change cegisTraceCand1 0 0 * augVec y u 0 +
      cegisTraceCand1 0 1 * augVec y u 1 +
      cegisTraceCand1 0 2 * augVec y u 2 = y 0 + y 1 - 1
  rw [hy0, hy1, h1]
  simp [cegisTraceCand1_apply]
  ring

/-- Second-stage `(2, 1)` CEGIS candidate matrix encoding `y 0 - 1 ≤ 0` and
`2 * y 1 - 3 ≤ 0` with unused auxiliary binary column. -/
def cegisTraceCand2 : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1
    | 0, 3 => -1
    | 1, 1 => 2
    | 1, 3 => -3
    | _, _ => 0

/-- Definitional equality for `cegisTraceCand2`. -/
lemma cegisTraceCand2_def :
    cegisTraceCand2 =
      Matrix.of (fun (i : Fin 2) (j : Fin 4) ↦
        match i.1, j.1 with
        | 0, 0 => 1
        | 0, 3 => -1
        | 1, 1 => 2
        | 1, 3 => -3
        | _, _ => 0) :=
  rfl

/-- Entry evaluation of `cegisTraceCand2`. -/
@[simp]
lemma cegisTraceCand2_apply (i : Fin 2) (j : Fin 4) :
    cegisTraceCand2 i j =
      match i.1, j.1 with
      | 0, 0 => 1
      | 0, 3 => -1
      | 1, 1 => 2
      | 1, 3 => -3
      | _, _ => 0 :=
  rfl

private lemma cegisTraceCand2_mulVec (y : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    (cegisTraceCand2 *ᵥ augVec y u) 0 = y 0 - 1 ∧
      (cegisTraceCand2 *ᵥ augVec y u) 1 = 2 * y 1 - 3 := by
  have hy0 : augVec y u 0 = y 0 := augVec_castAdd_castAdd y u 0
  have hy1 : augVec y u 1 = y 1 := augVec_castAdd_castAdd y u 1
  have hu0 : augVec y u 2 = u 0 := augVec_castAdd_natAdd y u 0
  have h1 : augVec y u 3 = 1 := augVec_natAdd y u 0
  have hexpand : ∀ i : Fin 2, (cegisTraceCand2 *ᵥ augVec y u) i =
      cegisTraceCand2 i 0 * y 0 + cegisTraceCand2 i 1 * y 1 +
        cegisTraceCand2 i 2 * u 0 + cegisTraceCand2 i 3 * 1 := by
    intro i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc, Fin.sum_univ_one]
    change cegisTraceCand2 i 0 * augVec y u 0 + cegisTraceCand2 i 1 * augVec y u 1 +
        cegisTraceCand2 i 2 * augVec y u 2 + cegisTraceCand2 i 3 * augVec y u 3 = _
    rw [hy0, hy1, hu0, h1]
  refine ⟨?_, ?_⟩ <;>
    · rw [hexpand _]
      simp [cegisTraceCand2_apply]
      ring

/-- Verified `(2, 1)` CEGIS output matrix encoding `y 0 - 1 ≤ 0` and `y 1 - 1 ≤ 0` with unused
auxiliary binary column. -/
def cegisTraceOptMatrix : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1
    | 0, 3 => -1
    | 1, 1 => 1
    | 1, 3 => -1
    | _, _ => 0

/-- Definitional equality for `cegisTraceOptMatrix`. -/
lemma cegisTraceOptMatrix_def :
    cegisTraceOptMatrix =
      Matrix.of (fun (i : Fin 2) (j : Fin 4) ↦
        match i.1, j.1 with
        | 0, 0 => 1
        | 0, 3 => -1
        | 1, 1 => 1
        | 1, 3 => -1
        | _, _ => 0) :=
  rfl

/-- Entry evaluation of `cegisTraceOptMatrix`. -/
@[simp]
lemma cegisTraceOptMatrix_apply (i : Fin 2) (j : Fin 4) :
    cegisTraceOptMatrix i j =
      match i.1, j.1 with
      | 0, 0 => 1
      | 0, 3 => -1
      | 1, 1 => 1
      | 1, 3 => -1
      | _, _ => 0 :=
  rfl

private lemma cegisTraceOptMatrix_mulVec (y : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    (cegisTraceOptMatrix *ᵥ augVec y u) 0 = y 0 - 1 ∧
      (cegisTraceOptMatrix *ᵥ augVec y u) 1 = y 1 - 1 := by
  have hy0 : augVec y u 0 = y 0 := augVec_castAdd_castAdd y u 0
  have hy1 : augVec y u 1 = y 1 := augVec_castAdd_castAdd y u 1
  have hu0 : augVec y u 2 = u 0 := augVec_castAdd_natAdd y u 0
  have h1 : augVec y u 3 = 1 := augVec_natAdd y u 0
  have hexpand : ∀ i : Fin 2, (cegisTraceOptMatrix *ᵥ augVec y u) i =
      cegisTraceOptMatrix i 0 * y 0 + cegisTraceOptMatrix i 1 * y 1 +
        cegisTraceOptMatrix i 2 * u 0 + cegisTraceOptMatrix i 3 * 1 := by
    intro i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc, Fin.sum_univ_one]
    change cegisTraceOptMatrix i 0 * augVec y u 0 + cegisTraceOptMatrix i 1 * augVec y u 1 +
        cegisTraceOptMatrix i 2 * augVec y u 2 + cegisTraceOptMatrix i 3 * augVec y u 3 = _
    rw [hy0, hy1, hu0, h1]
  refine ⟨?_, ?_⟩ <;>
    · rw [hexpand _]
      simp [cegisTraceOptMatrix_apply]
      ring

/-- Complete machine-checked CEGIS execution trace on `cegisTracePred` (`y 0 ≤ 1 ∧ y 1 ≤ 1`) over
`cegisTraceDomain` (`[0, 2]²`):
1. At `(l, k) = (1, 0)`, `cegisTraceCand1` (`y 0 + y 1 - 1 ≤ 0`) solves synthesis on `S₀`.
2. Refutation on `[0, 2]²` discovers counterexample `c₁ = (1, 1) ∉ S₀`.
3. Synthesis at `(1, 0)` on `S₁ = S₀ ∪ {c₁}` is infeasible, triggering `(l, k) := (2, 1)`.
4. At `(2, 1)`, `cegisTraceCand2` solves synthesis on `S₁`, and refutation discovers
   `c₂ = (1, 3/2) ∉ S₁`.
5. At `(2, 1)` on `S₂ = S₁ ∪ {c₂}`, `cegisTraceOptMatrix` solves synthesis, has zero refutation
   witnesses on `[0, 2]²`, and realizes a verified `(2, 1)`-reduction of `cegisTracePred`. -/
theorem cegisTrace_execution_witness :
    let p00 : Fin 2 → ℝ := fun _ ↦ 0
    let p20 : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 0
    let p02 : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 2
    let c1 : Fin 2 → ℝ := fun _ ↦ 1
    let c2 : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 3 / 2
    let S0 : Set (Fin 2 → ℝ) := {p00, p20, p02}
    let S1 : Set (Fin 2 → ℝ) := insert c1 S0
    let S2 : Set (Fin 2 → ℝ) := insert c2 S1
    IsReductionOn S0 cegisTracePred 1 0 cegisTraceCand1 ∧
      (c1 ∈ domainBox cegisTraceDomain ∧ c1 ∉ S0 ∧
        LiteralRefutationWitness (m := 2) (l := 1) (k := 0)
          cegisTraceDomain cegisTracePred cegisTraceCand1 c1) ∧
      (¬ ∃ X : Matrix (Fin 1) (Fin 3) ℝ, IsReductionOn S1 cegisTracePred 1 0 X) ∧
      IsReductionOn S1 cegisTracePred 2 1 cegisTraceCand2 ∧
      (c2 ∈ domainBox cegisTraceDomain ∧ c2 ∉ S1 ∧
        LiteralRefutationWitness (m := 2) (l := 2) (k := 1)
          cegisTraceDomain cegisTracePred cegisTraceCand2 c2) ∧
      IsReductionOn S2 cegisTracePred 2 1 cegisTraceOptMatrix ∧
      (¬ ∃ y : Fin 2 → ℝ,
        LiteralRefutationWitness (m := 2) (l := 2) (k := 1)
          cegisTraceDomain cegisTracePred cegisTraceOptMatrix y) ∧
      IsLKReduction cegisTraceDomain cegisTracePred 2 1 cegisTraceOptMatrix ∧
      IsLinearizable cegisTraceDomain cegisTracePred := by
  intro p00 p20 p02 c1 c2 S0 S1 S2
  have hstep1 : IsReductionOn S0 cegisTracePred 1 0 cegisTraceCand1 := by
    rw [isReductionOn_iff]
    intro y hy
    rcases hy with rfl | rfl | rfl
    · constructor
      · intro _
        refine ⟨0, isBinaryTuple_zero, ?_⟩
        rw [satisfiesMatrixIneq_iff]
        intro i
        fin_cases i
        change (cegisTraceCand1 *ᵥ augVec p00 (0 : Fin 0 → ℝ)) 0 ≤ 0
        rw [cegisTraceCand1_mulVec]
        simp [p00]
      · intro _
        simp [cegisTracePred_iff, p00]
    · constructor
      · intro hΦ
        rw [cegisTracePred_iff] at hΦ
        simp [p20] at hΦ
      · rintro ⟨u, _, hsat⟩
        have h0 := satisfiesMatrixIneq_iff.mp hsat 0
        rw [cegisTraceCand1_mulVec] at h0
        simp [p20] at h0
    · constructor
      · intro hΦ
        rw [cegisTracePred_iff] at hΦ
        simp [p02] at hΦ
      · rintro ⟨u, _, hsat⟩
        have h0 := satisfiesMatrixIneq_iff.mp hsat 0
        rw [cegisTraceCand1_mulVec] at h0
        simp [p02] at h0
  have hc1_dom : c1 ∈ domainBox cegisTraceDomain := by
    rw [mem_domainBox_iff]
    intro j
    fin_cases j <;> simp [c1]
  have hc1_notMem : c1 ∉ S0 := by
    rintro (h | h | h)
    · have h0 := congrArg (fun f ↦ f 0) h
      simp [c1, p00] at h0
    · have h0 := congrArg (fun f ↦ f 0) h
      simp [c1, p20] at h0
    · have h0 := congrArg (fun f ↦ f 0) h
      simp [c1, p02] at h0
  have hc1_ref : LiteralRefutationWitness (m := 2) (l := 1) (k := 0)
      cegisTraceDomain cegisTracePred cegisTraceCand1 c1 := by
    rw [literalRefutationWitness_iff]
    refine ⟨hc1_dom, fun u _ ↦ Or.inl ⟨?_, 0, ?_⟩⟩
    · simp [cegisTracePred_iff, c1]
    · rw [cegisTraceCand1_mulVec]
      simp [c1]
  have hstep3 : ¬ ∃ X : Matrix (Fin 1) (Fin 3) ℝ,
      IsReductionOn S1 cegisTracePred 1 0 X := by
    rintro ⟨X, hX⟩
    rw [isReductionOn_iff] at hX
    have hp11_sat : SatisfiesMatrixIneq (m := 2) (l := 1) (k := 0) X c1 0 := by
      obtain ⟨u, _, hu⟩ := (hX c1 (Set.mem_insert _ _)).mp
        (by simp [cegisTracePred_iff, c1])
      exact Subsingleton.elim u 0 ▸ hu
    have hp20_nsat : ¬ SatisfiesMatrixIneq (m := 2) (l := 1) (k := 0) X p20 0 := by
      intro hsat
      have hΦ := (hX p20 (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_insert _ _)))).mpr ⟨0, isBinaryTuple_zero, hsat⟩
      rw [cegisTracePred_iff] at hΦ
      simp [p20] at hΦ
    have hp02_nsat : ¬ SatisfiesMatrixIneq (m := 2) (l := 1) (k := 0) X p02 0 := by
      intro hsat
      have hΦ := (hX p02 (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_singleton _))))).mpr ⟨0, isBinaryTuple_zero, hsat⟩
      rw [cegisTracePred_iff] at hΦ
      simp [p02] at hΦ
    have hmul : ∀ y : Fin 2 → ℝ,
        (X *ᵥ augVec y (0 : Fin 0 → ℝ)) 0 = X 0 0 * y 0 + X 0 1 * y 1 + X 0 2 := by
      intro y
      have hy0 : augVec y (0 : Fin 0 → ℝ) 0 = y 0 := augVec_castAdd_castAdd y 0 0
      have hy1 : augVec y (0 : Fin 0 → ℝ) 1 = y 1 := augVec_castAdd_castAdd y 0 1
      have h1 : augVec y (0 : Fin 0 → ℝ) 2 = 1 := augVec_natAdd y 0 0
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
        Fin.sum_univ_one]
      change X 0 0 * augVec y (0 : Fin 0 → ℝ) 0 +
          X 0 1 * augVec y (0 : Fin 0 → ℝ) 1 +
          X 0 2 * augVec y (0 : Fin 0 → ℝ) 2 = _
      rw [hy0, hy1, h1, mul_one]
    have h11 : X 0 0 + X 0 1 + X 0 2 ≤ 0 := by
      have h0 := satisfiesMatrixIneq_iff.mp hp11_sat 0
      rw [hmul] at h0
      simpa [c1] using h0
    have h20 : 0 < 2 * X 0 0 + X 0 2 := by
      rw [satisfiesMatrixIneq_iff, Fin.forall_fin_one, not_le, hmul] at hp20_nsat
      simp [p20] at hp20_nsat
      linarith
    have h02 : 0 < 2 * X 0 1 + X 0 2 := by
      rw [satisfiesMatrixIneq_iff, Fin.forall_fin_one, not_le, hmul] at hp02_nsat
      simp [p02] at hp02_nsat
      linarith
    linarith
  have hc2_dom : c2 ∈ domainBox cegisTraceDomain := by
    rw [mem_domainBox_iff]
    intro j
    fin_cases j
    · simp [c2]
    · simp [c2]
      norm_num
  have hc2_notMem : c2 ∉ S1 := by
    rintro (h | h | h | h)
    · have h1 := congrArg (fun f ↦ f 1) h
      simp [c2, c1] at h1
      norm_num at h1
    · have h1 := congrArg (fun f ↦ f 1) h
      simp [c2, p00] at h1
    · have h1 := congrArg (fun f ↦ f 1) h
      simp [c2, p20] at h1
    · have h1 := congrArg (fun f ↦ f 1) h
      simp [c2, p02] at h1
      norm_num at h1
  have hc2_ref : LiteralRefutationWitness (m := 2) (l := 2) (k := 1)
      cegisTraceDomain cegisTracePred cegisTraceCand2 c2 := by
    rw [literalRefutationWitness_iff]
    refine ⟨hc2_dom, fun u _ ↦ Or.inr ⟨?_, ?_⟩⟩
    · simp [cegisTracePred_iff, c2]
      norm_num
    · rw [satisfiesMatrixIneq_iff, Fin.forall_fin_two]
      obtain ⟨hr0, hr1⟩ := cegisTraceCand2_mulVec c2 u
      rw [hr0, hr1]
      simp [c2]
      norm_num
  have hstep4 : IsReductionOn S1 cegisTracePred 2 1 cegisTraceCand2 := by
    rw [isReductionOn_iff]
    intro y hy
    rcases hy with rfl | rfl | rfl | rfl
    · constructor
      · intro _
        refine ⟨0, isBinaryTuple_zero, ?_⟩
        rw [satisfiesMatrixIneq_iff, Fin.forall_fin_two]
        obtain ⟨hr0, hr1⟩ := cegisTraceCand2_mulVec c1 0
        rw [hr0, hr1]
        simp [c1]
        norm_num
      · intro _
        simp [cegisTracePred_iff, c1]
    · constructor
      · intro _
        refine ⟨0, isBinaryTuple_zero, ?_⟩
        rw [satisfiesMatrixIneq_iff, Fin.forall_fin_two]
        obtain ⟨hr0, hr1⟩ := cegisTraceCand2_mulVec p00 0
        rw [hr0, hr1]
        simp [p00]
      · intro _
        simp [cegisTracePred_iff, p00]
    · constructor
      · intro hΦ
        rw [cegisTracePred_iff] at hΦ
        simp [p20] at hΦ
      · rintro ⟨u, _, hsat⟩
        have h0 := satisfiesMatrixIneq_iff.mp hsat 0
        rw [(cegisTraceCand2_mulVec p20 u).1] at h0
        simp [p20] at h0
    · constructor
      · intro hΦ
        rw [cegisTracePred_iff] at hΦ
        simp [p02] at hΦ
      · rintro ⟨u, _, hsat⟩
        have h1 := satisfiesMatrixIneq_iff.mp hsat 1
        rw [(cegisTraceCand2_mulVec p02 u).2] at h1
        simp [p02] at h1
        norm_num at h1
  have hopt_red : IsLKReduction cegisTraceDomain cegisTracePred 2 1 cegisTraceOptMatrix := by
    rw [isLKReduction_iff]
    intro y _
    rw [cegisTracePred_iff]
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨0, isBinaryTuple_zero, ?_⟩
      rw [satisfiesMatrixIneq_iff, Fin.forall_fin_two]
      obtain ⟨hr0, hr1⟩ := cegisTraceOptMatrix_mulVec y 0
      rw [hr0, hr1]
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨u, _, hsat⟩
      rw [satisfiesMatrixIneq_iff, Fin.forall_fin_two] at hsat
      obtain ⟨hr0, hr1⟩ := cegisTraceOptMatrix_mulVec y u
      rw [hr0, hr1] at hsat
      exact ⟨by linarith, by linarith⟩
  have hopt_s2 : IsReductionOn S2 cegisTracePred 2 1 cegisTraceOptMatrix := by
    rw [isReductionOn_iff]
    intro y hy
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · exact isLKReduction_iff.mp hopt_red c2 hc2_dom
    · exact isLKReduction_iff.mp hopt_red c1 hc1_dom
    · exact isLKReduction_iff.mp hopt_red p00 (by
        rw [mem_domainBox_iff]; intro j; fin_cases j <;> simp [p00])
    · exact isLKReduction_iff.mp hopt_red p20 (by
        rw [mem_domainBox_iff]; intro j; fin_cases j <;> simp [p20])
    · exact isLKReduction_iff.mp hopt_red p02 (by
        rw [mem_domainBox_iff]; intro j; fin_cases j <;> simp [p02])
  have hopt_no_ref : ¬ ∃ y : Fin 2 → ℝ,
      LiteralRefutationWitness (m := 2) (l := 2) (k := 1)
        cegisTraceDomain cegisTracePred cegisTraceOptMatrix y := by
    rintro ⟨y, hy, hall⟩
    rcases hall 0 isBinaryTuple_zero with ⟨hΦ, i, hi⟩ | ⟨hnΦ, hsat⟩
    · have h0 := (isLKReduction_iff.mp hopt_red y hy).mp hΦ
      obtain ⟨u, _, hu⟩ := h0
      fin_cases i
      · have hu0 := satisfiesMatrixIneq_iff.mp hu 0
        change 0 < (cegisTraceOptMatrix *ᵥ augVec y (0 : Fin 1 → ℝ)) 0 at hi
        rw [(cegisTraceOptMatrix_mulVec y u).1] at hu0
        rw [(cegisTraceOptMatrix_mulVec y (0 : Fin 1 → ℝ)).1] at hi
        linarith
      · have hu1 := satisfiesMatrixIneq_iff.mp hu 1
        change 0 < (cegisTraceOptMatrix *ᵥ augVec y (0 : Fin 1 → ℝ)) 1 at hi
        rw [(cegisTraceOptMatrix_mulVec y u).2] at hu1
        rw [(cegisTraceOptMatrix_mulVec y (0 : Fin 1 → ℝ)).2] at hi
        linarith
    · exact hnΦ ((isLKReduction_iff.mp hopt_red y hy).mpr ⟨0, isBinaryTuple_zero, hsat⟩)
  have hopt_lin : IsLinearizable cegisTraceDomain cegisTracePred := by
    rw [isLinearizable_iff]
    exact ⟨2, by norm_num, 1, ⟨cegisTraceOptMatrix, hopt_red⟩⟩
  exact ⟨hstep1, ⟨hc1_dom, hc1_notMem, hc1_ref⟩, hstep3, hstep4,
    ⟨hc2_dom, hc2_notMem, hc2_ref⟩, hopt_s2, hopt_no_ref, hopt_red, hopt_lin⟩

end NonVacuityAndCegisTrace

end Papers.arxiv_2408_13487
