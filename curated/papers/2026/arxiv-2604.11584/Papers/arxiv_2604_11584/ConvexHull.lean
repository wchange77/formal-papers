module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Meng, Andrés Gómez, Rahul Mazumder,
   "Computation of Least Trimmed Squares: A Branch-and-Bound framework with Hyperplane
   Arrangement Enhancements", arXiv:2604.11584 (v1), https://arxiv.org/abs/2604.11584. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2604_11584.PerspectiveMatrix

import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Hyperplane-Arrangement MIO Formulation and Closed Convex Hull Characterization

This module formalizes the hyperplane-arrangement logical constraints, Big-$M$ optimality cuts,
Big-$M$-free perspective formulation, integer epigraph sets $Z_{\mathrm{persp}}$ and
$Z_{\mathrm{HA}}(b)$, and the exact closed convex hull theorem
$\overline{\mathrm{conv}}(Z_{\mathrm{HA}}(b)) = \mathrm{proj}_{(z,w,r,t)}\bar{Z}(b)$
for penalized Least Trimmed Squares (LTS) regression under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_11584.IsHALogical`,
  `Papers.arxiv_2604_11584.IsHABigMCutFeasible`,
  `Papers.arxiv_2604_11584.isLTSOptimal_implies_isHALogical`,
  `Papers.arxiv_2604_11584.isHABigMCutFeasible_iff_band`: logical hyperplane-arrangement
  implications and Big-$M$ optimality cuts.
* `Papers.arxiv_2604_11584.perspHAObj`, `Papers.arxiv_2604_11584.IsPerspHAOptimal`,
  `Papers.arxiv_2604_11584.isPerspHAOptimal_iff_isLTSOptimal`,
  `Papers.arxiv_2604_11584.IsPerspHARelaxFeasible`: repaired Big-$M$-free perspective
  hyperplane-arrangement formulation, exact equivalence with LTS, and continuous interval
  relaxation.
* `Papers.arxiv_2604_11584.ZPersp`, `Papers.arxiv_2604_11584.ZHA`,
  `Papers.arxiv_2604_11584.IsLTSIPFeasible`, `Papers.arxiv_2604_11584.ltsIPObj`,
  `Papers.arxiv_2604_11584.isLTSIPOptimal_iff_isLTSOptimal`: integer epigraph sets and
  mixed-integer epigraph reformulation equivalent to LTS.
* `Papers.arxiv_2604_11584.barZ`, `Papers.arxiv_2604_11584.projBarZ`,
  `Papers.arxiv_2604_11584.convexHull_ZHA_eq_projBarZ`,
  `Papers.arxiv_2604_11584.prop_hull`,
  `Papers.arxiv_2604_11584.perspHA_relax_eq_clConv_LTSIP`: extended-space lifted polyhedral-
  perspective representation $\bar{Z}(b)$, proof that $\mathrm{conv}(Z_{\mathrm{HA}}(b)) =
  \mathrm{proj}\bar{Z}(b)$ is already closed and equals
  $\overline{\mathrm{conv}}(Z_{\mathrm{HA}}(b))$, and correspondence between the continuous
  relaxations of the perspective HA formulation and the convex-hull epigraph relaxation.

## Source correspondence

Read against `Sections/Mathemetical_Formulation.tex` (lines
125–213) and `Sections/appendix.tex` (lines 5–42):
* `Mathemetical_Formulation.tex`, Eq. `(7)` (`eq:logicalConstraints`, lines 126–131) and
  Eq. `(8)` (`eq:HA_BigM`, lines 134–139): `IsHALogical`, `IsHABigMCutFeasible`,
  `isLTSOptimal_implies_isHALogical`, `isHABigMCutFeasible_iff_band`.
* `Mathemetical_Formulation.tex`, Eq. `(9)` (`eq:LTS_perspHA`, lines 145–153): `perspHAObj`,
  `IsPerspHAOptimal`, `isPerspHAOptimal_iff_isLTSOptimal`, `IsPerspHARelaxFeasible`.
* `Mathemetical_Formulation.tex`, Eq. `(10)` (`eq:LTS_IP`, lines 178–188): `ZPersp`, `ZHA`,
  `IsLTSIPFeasible`, `ltsIPObj`, `isLTSIPOptimal_iff_isLTSOptimal`.
* `Mathemetical_Formulation.tex`, Proposition 3 (`prop:hull`, lines 201–212) and
  `appendix.tex`, Section A.1 (`sec:proofPropHull`, lines 5–42): `barZ`, `projBarZ`,
  `convex_projBarZ`, `isClosed_projBarZ`, `convexHull_ZHA_eq_projBarZ`, `prop_hull`,
  `perspHA_relax_eq_clConv_LTSIP`.

## Formalization Notes

* `perspHAObj` and `ltsIPObj` use the repaired quadratic off-diagonal sign convention established
  in `PerspectiveMatrix.lean` (`README.md#formalization-notes` §1) with signed $w \in \mathbb{R}^n$
  (`README.md#formalization-notes` §2).
-/

public section
noncomputable section

open Filter Set Topology
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2604_11584

private lemma ereal_coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma ereal_coe_mul_add {c : ℝ} (hc : 0 ≤ c) (a b : EReal) :
    (c : EReal) * (a + b) = (c : EReal) * a + (c : EReal) * b :=
  EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hc) (EReal.coe_ne_top c) a b

/-! ### Logical constraints, Big-$M$ cuts, and repaired perspective HA formulation -/

/-- Hyperplane-arrangement logical threshold conditions on inliers and outliers. -/
@[expose]
def IsHALogical {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (μ : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (z : Fin n → ℝ) : Prop :=
  ∀ i, (z i = 0 → β ∈ bandEq X y μ i) ∧ (z i = 1 → β ∈ bandLe X y μ i ∪ bandGe X y μ i)

theorem isHALogical_iff {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ} {μ : ℝ}
    {β : EuclideanSpace ℝ (Fin p)} {z : Fin n → ℝ} :
    IsHALogical X y μ β z ↔
      ∀ i, (z i = 0 → β ∈ bandEq X y μ i) ∧ (z i = 1 → β ∈ bandLe X y μ i ∪ bandGe X y μ i) :=
  Iff.rfl

theorem isLTSOptimal_implies_isHALogical {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ}
    {lam μ : ℝ} (hμ : 0 ≤ μ) {β : EuclideanSpace ℝ (Fin p)} {z : Fin n → ℝ}
    (hopt : IsLTSOptimal X y lam μ β z) : IsHALogical X y μ β z :=
  prop_optimal_bands hμ hopt

/-- Big-$M$ hyperplane-arrangement optimality cuts. -/
@[expose]
def IsHABigMCutFeasible {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (μ M : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (zMinus zPlus : Fin n → ℝ) : Prop :=
  IsBinaryVec zMinus ∧ IsBinaryVec zPlus ∧ (∀ i, zMinus i + zPlus i ≤ 1) ∧
    (∀ i, y i + Real.sqrt (2 * μ) - M * (1 - zPlus i) ≤ ⟪rowVec X i, β⟫_ℝ ∧
          ⟪rowVec X i, β⟫_ℝ ≤ y i - Real.sqrt (2 * μ) + M * (1 - zMinus i)) ∧
    (∀ i, y i - Real.sqrt (2 * μ) - M * (zMinus i + zPlus i) ≤ ⟪rowVec X i, β⟫_ℝ ∧
          ⟪rowVec X i, β⟫_ℝ ≤ y i + Real.sqrt (2 * μ) + M * (zMinus i + zPlus i))

theorem isHABigMCutFeasible_iff {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ}
    {μ M : ℝ} {β : EuclideanSpace ℝ (Fin p)} {zMinus zPlus : Fin n → ℝ} :
    IsHABigMCutFeasible X y μ M β zMinus zPlus ↔
      IsBinaryVec zMinus ∧ IsBinaryVec zPlus ∧ (∀ i, zMinus i + zPlus i ≤ 1) ∧
        (∀ i, y i + Real.sqrt (2 * μ) - M * (1 - zPlus i) ≤ ⟪rowVec X i, β⟫_ℝ ∧
              ⟪rowVec X i, β⟫_ℝ ≤ y i - Real.sqrt (2 * μ) + M * (1 - zMinus i)) ∧
        (∀ i, y i - Real.sqrt (2 * μ) - M * (zMinus i + zPlus i) ≤ ⟪rowVec X i, β⟫_ℝ ∧
              ⟪rowVec X i, β⟫_ℝ ≤ y i + Real.sqrt (2 * μ) + M * (zMinus i + zPlus i)) :=
  Iff.rfl

/-- For `M` dominating `|yᵢ - ⟨xᵢ, β⟩| + √(2μ)`, the Big-$M$ HA cuts hold iff `(zMinus, zPlus)`
encodes the exact threshold band membership of `β`. -/
theorem isHABigMCutFeasible_iff_band {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ}
    {μ M : ℝ} {β : EuclideanSpace ℝ (Fin p)}
    (hM : ∀ i, |residual X y β i| + Real.sqrt (2 * μ) ≤ M) (zMinus zPlus : Fin n → ℝ) :
    IsHABigMCutFeasible X y μ M β zMinus zPlus ↔
      IsBinaryVec zMinus ∧ IsBinaryVec zPlus ∧ (∀ i, zMinus i + zPlus i ≤ 1) ∧
        (∀ i, (zPlus i = 1 → β ∈ bandGe X y μ i) ∧
              (zMinus i = 1 → β ∈ bandLe X y μ i) ∧
              (zMinus i = 0 → zPlus i = 0 → β ∈ bandEq X y μ i)) := by
  have habs_b : ∀ i, -M ≤ residual X y β i - Real.sqrt (2 * μ) ∧
      residual X y β i + Real.sqrt (2 * μ) ≤ M := fun i ↦ by
    have h1 := abs_le.mp (le_trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (hM i))
    have h2 : Real.sqrt (2 * μ) ≤ M - |residual X y β i| := by linarith [hM i]
    exact ⟨by linarith [h1.1, neg_le_abs (residual X y β i)],
      by linarith [h1.2, le_abs_self (residual X y β i)]⟩
  constructor
  · rintro ⟨hm, hp, hsum, h1, h2⟩
    refine ⟨hm, hp, hsum, fun i ↦ ⟨fun hpi ↦ ?_, fun hmi ↦ ?_, fun hmi hpi ↦ ?_⟩⟩
    · have := (h1 i).1; rw [hpi, sub_self, mul_zero, sub_zero] at this
      exact mem_bandGe_iff.mpr this
    · have := (h1 i).2; rw [hmi, sub_self, mul_zero, add_zero] at this
      exact mem_bandLe_iff.mpr this
    · have h2i := h2 i; rw [hmi, hpi, add_zero, mul_zero, sub_zero, add_zero] at h2i
      exact mem_bandEq_iff.mpr h2i
  · rintro ⟨hm, hp, hsum, hbands⟩
    refine ⟨hm, hp, hsum, fun i ↦ ?_, fun i ↦ ?_⟩
    · rcases hp i with hp0 | hp1 <;> rcases hm i with hm0 | hm1
      · have hb := (hbands i).2.2 hm0 hp0
        rw [mem_bandEq_iff] at hb
        simp only [hp0, hm0, sub_zero, mul_one]
        have hres := habs_b i; rw [residual_def] at hres
        exact ⟨by linarith [hres.2], by linarith [hres.1]⟩
      · have hb := (hbands i).2.1 hm1
        rw [mem_bandLe_iff] at hb
        simp only [hp0, hm1, sub_zero, sub_self, mul_one, mul_zero, add_zero]
        have hres := habs_b i; rw [residual_def] at hres
        exact ⟨by linarith [hres.2], hb⟩
      · have hb := (hbands i).1 hp1
        rw [mem_bandGe_iff] at hb
        simp only [hp1, hm0, sub_self, sub_zero, mul_zero, mul_one, sub_zero]
        have hres := habs_b i; rw [residual_def] at hres
        exact ⟨hb, by linarith [hres.1]⟩
      · exfalso; linarith [hsum i]
    · rcases hp i with hp0 | hp1 <;> rcases hm i with hm0 | hm1
      · have hb := (hbands i).2.2 hm0 hp0
        rw [mem_bandEq_iff] at hb
        simpa [hp0, hm0] using hb
      · simp only [hp0, hm1]
        have hres := habs_b i; rw [residual_def] at hres
        have hsqrt := Real.sqrt_nonneg (2 * μ)
        exact ⟨by linarith [hres.2, hsqrt], by linarith [hres.1, hsqrt]⟩
      · simp only [hp1, hm0]
        have hres := habs_b i; rw [residual_def] at hres
        have hsqrt := Real.sqrt_nonneg (2 * μ)
        exact ⟨by linarith [hres.2, hsqrt], by linarith [hres.1, hsqrt]⟩
      · exfalso; linarith [hsum i]

/-- Repaired Big-$M$-free perspective hyperplane-arrangement objective. -/
def perspHAObj {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam μ : ℝ)
    (d : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p))
    (w z wMinus wPlus zMinus zPlus : Fin n → ℝ) : EReal :=
  (tildeQuadPart X y lam d β w : EReal) +
    ∑ i, (((μ * z i : ℝ) : EReal) + (d i : EReal) * perspSq (wPlus i) (zPlus i) +
      (d i : EReal) * perspSq (wMinus i) (zMinus i))

theorem perspHAObj_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam μ : ℝ)
    (d : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p))
    (w z wMinus wPlus zMinus zPlus : Fin n → ℝ) :
    perspHAObj X y lam μ d β w z wMinus wPlus zMinus zPlus =
      (tildeQuadPart X y lam d β w : EReal) +
        ∑ i, (((μ * z i : ℝ) : EReal) + (d i : EReal) * perspSq (wPlus i) (zPlus i) +
          (d i : EReal) * perspSq (wMinus i) (zMinus i)) := by rfl

/-- Continuous interval relaxation feasibility with `z, zMinus, zPlus ∈ [0, 1]`,
`w ∈ ℝⁿ`, and `wMinus, wPlus ∈ ℝ₊ⁿ`. -/
@[expose]
def IsPerspHARelaxFeasible {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (μ : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (w z wMinus wPlus zMinus zPlus : Fin n → ℝ) : Prop :=
  (∀ i, z i ∈ Set.Icc (0 : ℝ) 1 ∧ zMinus i ∈ Set.Icc (0 : ℝ) 1 ∧ zPlus i ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ i, 0 ≤ wMinus i ∧ 0 ≤ wPlus i) ∧
    (∀ i, Real.sqrt (2 * μ) * zMinus i ≤ wMinus i ∧ Real.sqrt (2 * μ) * zPlus i ≤ wPlus i) ∧
    (∀ i, |residual X y β i - w i| ≤ Real.sqrt (2 * μ) * (1 - zMinus i - zPlus i)) ∧
    (∀ i, z i = zPlus i + zMinus i ∧ w i = wPlus i - wMinus i)

theorem isPerspHARelaxFeasible_iff {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ}
    {μ : ℝ} {β : EuclideanSpace ℝ (Fin p)} {w z wMinus wPlus zMinus zPlus : Fin n → ℝ} :
    IsPerspHARelaxFeasible X y μ β w z wMinus wPlus zMinus zPlus ↔
      (∀ i, z i ∈ Set.Icc (0 : ℝ) 1 ∧ zMinus i ∈ Set.Icc (0 : ℝ) 1 ∧
            zPlus i ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ i, 0 ≤ wMinus i ∧ 0 ≤ wPlus i) ∧
        (∀ i, Real.sqrt (2 * μ) * zMinus i ≤ wMinus i ∧ Real.sqrt (2 * μ) * zPlus i ≤ wPlus i) ∧
        (∀ i, |residual X y β i - w i| ≤ Real.sqrt (2 * μ) * (1 - zMinus i - zPlus i)) ∧
        (∀ i, z i = zPlus i + zMinus i ∧ w i = wPlus i - wMinus i) := Iff.rfl

theorem IsPerspHAIntFeasible.isPerspHARelaxFeasible {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    {y : Fin n → ℝ} {μ : ℝ} {β : EuclideanSpace ℝ (Fin p)}
    {w z wMinus wPlus zMinus zPlus : Fin n → ℝ}
    (h : IsPerspHAIntFeasible X y μ β w z wMinus wPlus zMinus zPlus) :
    IsPerspHARelaxFeasible X y μ β w z wMinus wPlus zMinus zPlus :=
  ⟨fun i ↦ ⟨h.1.mem_Icc i, h.2.1.mem_Icc i, h.2.2.1.mem_Icc i⟩, h.2.2.2⟩

/-- Optimality predicate for the integer perspective hyperplane-arrangement formulation. -/
@[expose]
def IsPerspHAOptimal {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam μ : ℝ)
    (d : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p))
    (w z wMinus wPlus zMinus zPlus : Fin n → ℝ) : Prop :=
  IsPerspHAIntFeasible X y μ β w z wMinus wPlus zMinus zPlus ∧
    perspHAObj X y lam μ d β w z wMinus wPlus zMinus zPlus ≠ ⊤ ∧
    ∀ β' w' z' wM' wP' zM' zP',
      IsPerspHAIntFeasible X y μ β' w' z' wM' wP' zM' zP' →
        perspHAObj X y lam μ d β w z wMinus wPlus zMinus zPlus ≤
          perspHAObj X y lam μ d β' w' z' wM' wP' zM' zP'

theorem isPerspHAOptimal_iff {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ}
    {lam μ : ℝ} {d : Fin n → ℝ} {β : EuclideanSpace ℝ (Fin p)}
    {w z wMinus wPlus zMinus zPlus : Fin n → ℝ} :
    IsPerspHAOptimal X y lam μ d β w z wMinus wPlus zMinus zPlus ↔
      IsPerspHAIntFeasible X y μ β w z wMinus wPlus zMinus zPlus ∧
        perspHAObj X y lam μ d β w z wMinus wPlus zMinus zPlus ≠ ⊤ ∧
        ∀ β' w' z' wM' wP' zM' zP',
          IsPerspHAIntFeasible X y μ β' w' z' wM' wP' zM' zP' →
            perspHAObj X y lam μ d β w z wMinus wPlus zMinus zPlus ≤
              perspHAObj X y lam μ d β' w' z' wM' wP' zM' zP' := Iff.rfl

private lemma perspHA_split_of_binary {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam μ : ℝ) (d : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p))
    {w z wMinus wPlus zMinus zPlus : Fin n → ℝ}
    (hfeas : IsPerspHAIntFeasible X y μ β w z wMinus wPlus zMinus zPlus)
    (hfin : (∀ i, zPlus i = 0 → wPlus i = 0) ∧ (∀ i, zMinus i = 0 → wMinus i = 0)) :
    perspHAObj X y lam μ d β w z wMinus wPlus zMinus zPlus = (bigMObj X y lam μ β w z : EReal) ∧
      (∀ i, z i = 0 → w i = 0) := by
  rcases hfeas with ⟨hz, hzM, hzP, _, _, _, heq⟩
  have hzw : ∀ i, z i = 0 → w i = 0 := fun i hzi ↦ by
    have hzp0 : zPlus i = 0 := by linarith [hzP.nonneg i, hzM.nonneg i, (heq i).1]
    have hzm0 : zMinus i = 0 := by linarith [hzP.nonneg i, hzM.nonneg i, (heq i).1]
    rw [(heq i).2, hfin.1 i hzp0, hfin.2 i hzm0, sub_zero]
  have hterm : ∀ i, (((μ * z i : ℝ) : EReal) + (d i : EReal) * perspSq (wPlus i) (zPlus i) +
        (d i : EReal) * perspSq (wMinus i) (zMinus i)) =
      (((μ * z i + d i * (w i) ^ 2 : ℝ) : EReal)) := fun i ↦ by
    rcases hzP i with hp0 | hp1 <;> rcases hzM i with hm0 | hm1
    · have hzi : z i = 0 := by linarith [(heq i).1]
      simp [hp0, hm0, hfin.1 i hp0, hfin.2 i hm0, hzw i hzi, hzi]
    · have hzi : z i = 1 := by linarith [(heq i).1]
      have hwi : w i = -wMinus i := by linarith [(heq i).2, hfin.1 i hp0]
      simp [hp0, hm1, hfin.1 i hp0, hwi, hzi]
    · have hzi : z i = 1 := by linarith [(heq i).1]
      have hwi : w i = wPlus i := by linarith [(heq i).2, hfin.2 i hm0]
      simp [hp1, hm0, hfin.2 i hm0, hwi, hzi]
    · exfalso; rcases hz i with hz0 | hz1 <;> linarith [(heq i).1]
  refine ⟨?_, hzw⟩
  rw [perspHAObj_def]; simp_rw [hterm, ← ereal_coe_sum, ← EReal.coe_add]
  congr 1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← add_assoc,
    add_right_comm (tildeQuadPart X y lam d β w), tildeQuadPart_add_sum_sq, bigMObj_def]

private lemma perspHAObj_eq_top_of_inlier_ne {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam μ : ℝ) {d : Fin n → ℝ} (hd : ∀ i, 0 < d i)
    (β : EuclideanSpace ℝ (Fin p)) {w z wMinus wPlus zMinus zPlus : Fin n → ℝ}
    (hfin : ¬ ((∀ i, zPlus i = 0 → wPlus i = 0) ∧ (∀ i, zMinus i = 0 → wMinus i = 0))) :
    perspHAObj X y lam μ d β w z wMinus wPlus zMinus zPlus = ⊤ := by
  classical
  have hex : ∃ i₀ : Fin n, (((μ * z i₀ : ℝ) : EReal) +
      (d i₀ : EReal) * perspSq (wPlus i₀) (zPlus i₀) +
      (d i₀ : EReal) * perspSq (wMinus i₀) (zMinus i₀)) = ⊤ := by
    by_cases h1 : ∀ i, zPlus i = 0 → wPlus i = 0
    · have h2 : ¬ ∀ i, zMinus i = 0 → wMinus i = 0 := fun h2 ↦ hfin ⟨h1, h2⟩
      push Not at h2; obtain ⟨i₀, hzi₀, hwi₀⟩ := h2
      refine ⟨i₀, ?_⟩
      rw [hzi₀, perspSq_zero_right_of_ne hwi₀, EReal.coe_mul_top_of_pos (hd i₀)]
      have hnb : ((μ * z i₀ : ℝ) : EReal) + (d i₀ : EReal) * perspSq (wPlus i₀) (zPlus i₀) ≠ ⊥ := by
        have h0 : ((μ * z i₀ : ℝ) : EReal) ≤ ((μ * z i₀ : ℝ) : EReal) +
            (d i₀ : EReal) * perspSq (wPlus i₀) (zPlus i₀) :=
          le_add_of_nonneg_right (mul_nonneg (EReal.coe_nonneg.mpr (hd i₀).le) (perspSq_nonneg _ _))
        intro hb; rw [hb] at h0; exact EReal.coe_ne_bot _ (le_bot_iff.mp h0)
      exact EReal.add_top_of_ne_bot hnb
    · push Not at h1; obtain ⟨i₀, hzi₀, hwi₀⟩ := h1
      refine ⟨i₀, ?_⟩
      rw [hzi₀, perspSq_zero_right_of_ne hwi₀, EReal.coe_mul_top_of_pos (hd i₀), EReal.coe_add_top]
      have hnb : (d i₀ : EReal) * perspSq (wMinus i₀) (zMinus i₀) ≠ ⊥ := by
        have h0 : (0 : EReal) ≤ (d i₀ : EReal) * perspSq (wMinus i₀) (zMinus i₀) :=
          mul_nonneg (EReal.coe_nonneg.mpr (hd i₀).le) (perspSq_nonneg _ _)
        intro hb; rw [hb] at h0; exact absurd h0 (by decide)
      exact EReal.top_add_of_ne_bot hnb
  obtain ⟨i₀, hi₀⟩ := hex
  have hsum_top : (∑ i, (((μ * z i : ℝ) : EReal) + (d i : EReal) * perspSq (wPlus i) (zPlus i) +
      (d i : EReal) * perspSq (wMinus i) (zMinus i))) = ⊤ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₀]
    refine EReal.top_add_of_ne_bot ?_
    intro hbot
    have hlb : ∑ i ∈ Finset.univ.erase i₀, ((μ * z i : ℝ) : EReal) ≤
        ∑ i ∈ Finset.univ.erase i₀, (((μ * z i : ℝ) : EReal) +
          (d i : EReal) * perspSq (wPlus i) (zPlus i) +
          (d i : EReal) * perspSq (wMinus i) (zMinus i)) :=
      Finset.sum_le_sum fun i _ ↦ by
        have hp := mul_nonneg (EReal.coe_nonneg.mpr (hd i).le) (perspSq_nonneg (wPlus i) (zPlus i))
        have hm :=
          mul_nonneg (EReal.coe_nonneg.mpr (hd i).le) (perspSq_nonneg (wMinus i) (zMinus i))
        simpa [add_assoc] using le_add_of_nonneg_right (add_nonneg hp hm)
    rw [← ereal_coe_sum, hbot] at hlb
    exact EReal.coe_ne_bot _ (le_bot_iff.mp hlb)
  rw [perspHAObj_def, hsum_top, EReal.coe_add_top]

private lemma isPerspHAIntFeasible_of_threshold {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    {y : Fin n → ℝ} {lam μ : ℝ} (d : Fin n → ℝ)
    {β : EuclideanSpace ℝ (Fin p)} {z : Fin n → ℝ} (hz : IsBinaryVec z)
    (hthr : ∀ i, (z i = 0 → |residual X y β i| ≤ Real.sqrt (2 * μ)) ∧
      (z i = 1 → Real.sqrt (2 * μ) ≤ |residual X y β i|)) :
    let w : Fin n → ℝ := fun i ↦ z i * residual X y β i
    let zPlus : Fin n → ℝ := fun i ↦ if z i = 1 ∧ 0 ≤ residual X y β i then 1 else 0
    let zMinus : Fin n → ℝ := fun i ↦ if z i = 1 ∧ residual X y β i < 0 then 1 else 0
    let wPlus : Fin n → ℝ := fun i ↦ zPlus i * residual X y β i
    let wMinus : Fin n → ℝ := fun i ↦ zMinus i * (-residual X y β i)
    IsPerspHAIntFeasible X y μ β w z wMinus wPlus zMinus zPlus ∧
      perspHAObj X y lam μ d β w z wMinus wPlus zMinus zPlus = (ltsObj X y lam μ β z : EReal) := by
  intro w zPlus zMinus wPlus wMinus
  have hzM : IsBinaryVec zMinus := fun i ↦ by dsimp only [zMinus]; split_ifs <;> simp
  have hzP : IsBinaryVec zPlus := fun i ↦ by dsimp only [zPlus]; split_ifs <;> simp
  have hw_nn : ∀ i, 0 ≤ wMinus i ∧ 0 ≤ wPlus i := fun i ↦ by
    dsimp only [wMinus, wPlus, zMinus, zPlus]; split_ifs with h1 h2 <;> simp_all <;> linarith
  have hlin : ∀ i, Real.sqrt (2 * μ) * zMinus i ≤ wMinus i ∧
      Real.sqrt (2 * μ) * zPlus i ≤ wPlus i := fun i ↦ by
    dsimp only [wMinus, wPlus, zMinus, zPlus]; constructor <;> split_ifs with h
    · have hge := (hthr i).2 h.1; rw [abs_of_neg h.2] at hge; rw [mul_one, one_mul]; exact hge
    · simp
    · have hge := (hthr i).2 h.1; rw [abs_of_nonneg h.2] at hge; rw [mul_one, one_mul]; exact hge
    · simp
  have habs : ∀ i, |residual X y β i - w i| ≤ Real.sqrt (2 * μ) * (1 - zMinus i - zPlus i) := by
    intro i; rcases hz i with hi | hi
    · simpa [w, zMinus, zPlus, hi] using (hthr i).1 hi
    · by_cases hr : 0 ≤ residual X y β i
      · have hnot : ¬ (z i = 1 ∧ residual X y β i < 0) := by intro h; linarith [h.2]
        simp only [w, zMinus, zPlus, hi, hr, and_self, ↓reduceIte, one_mul, sub_self, abs_zero]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_lt.mpr hr)]; norm_num
      · have hlt : residual X y β i < 0 := lt_of_not_ge hr
        simp [w, zMinus, zPlus, hi, hr, hlt]
  have heq : ∀ i, z i = zPlus i + zMinus i ∧ w i = wPlus i - wMinus i := fun i ↦ by
    rcases hz i with hi | hi
    · simp [w, wPlus, wMinus, zPlus, zMinus, hi]
    · by_cases hr : 0 ≤ residual X y β i
      · simp [w, wPlus, wMinus, zPlus, zMinus, hi, hr, not_lt.mpr hr]
      · have hlt : residual X y β i < 0 := lt_of_not_ge hr
        simp [w, wPlus, wMinus, zPlus, zMinus, hi, hr, hlt]
  have hfeas : IsPerspHAIntFeasible X y μ β w z wMinus wPlus zMinus zPlus :=
    ⟨hz, hzM, hzP, hw_nn, hlin, habs, heq⟩
  refine ⟨hfeas, ?_⟩
  have hfin : (∀ i, zPlus i = 0 → wPlus i = 0) ∧ (∀ i, zMinus i = 0 → wMinus i = 0) :=
    ⟨fun i hi ↦ by simp [wPlus, hi], fun i hi ↦ by simp [wMinus, hi]⟩
  obtain ⟨hobj, _⟩ := perspHA_split_of_binary X y lam μ d β hfeas hfin
  rw [hobj, bigMObj_mul_residual X y lam μ β hz]

private lemma optOutlierInd_threshold {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    {μ : ℝ} (hμ : 0 ≤ μ) (β : EuclideanSpace ℝ (Fin p)) (i : Fin n) :
    (optOutlierInd X y μ β i = 0 → |residual X y β i| ≤ Real.sqrt (2 * μ)) ∧
      (optOutlierInd X y μ β i = 1 → Real.sqrt (2 * μ) ≤ |residual X y β i|) := by
  have hrt : (Real.sqrt (2 * μ)) ^ 2 = 2 * μ := Real.sq_sqrt (mul_nonneg zero_le_two hμ)
  simp only [optOutlierInd_apply]; split_ifs with h
  · refine ⟨fun h0 ↦ by norm_num at h0, fun _ ↦ ?_⟩
    exact (sq_le_sq₀ (Real.sqrt_nonneg _) (abs_nonneg _)).mp (by rw [hrt, sq_abs]; linarith)
  · refine ⟨fun _ ↦ ?_, fun h1 ↦ by norm_num at h1⟩
    exact abs_le.mpr (abs_le_of_sq_le_sq' (by linarith [not_lt.mp h]) (Real.sqrt_nonneg _))

/-- Construction of the canonical positive/negative outlier witness `(w, wMinus, wPlus, zMinus,
zPlus)` for any optimal LTS solution `(β, z)`. -/
theorem isPerspHAIntFeasible_of_isLTSOptimal {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    {y : Fin n → ℝ} {lam μ : ℝ} (hμ : 0 ≤ μ) (d : Fin n → ℝ)
    {β : EuclideanSpace ℝ (Fin p)} {z : Fin n → ℝ}
    (hopt : IsLTSOptimal X y lam μ β z) :
    let w : Fin n → ℝ := fun i ↦ z i * residual X y β i
    let zPlus : Fin n → ℝ := fun i ↦ if z i = 1 ∧ 0 ≤ residual X y β i then 1 else 0
    let zMinus : Fin n → ℝ := fun i ↦ if z i = 1 ∧ residual X y β i < 0 then 1 else 0
    let wPlus : Fin n → ℝ := fun i ↦ zPlus i * residual X y β i
    let wMinus : Fin n → ℝ := fun i ↦ zMinus i * (-residual X y β i)
    IsPerspHAIntFeasible X y μ β w z wMinus wPlus zMinus zPlus ∧
      perspHAObj X y lam μ d β w z wMinus wPlus zMinus zPlus = (ltsObj X y lam μ β z : EReal) :=
  isPerspHAIntFeasible_of_threshold d hopt.1 (prop_optimal hμ hopt)

/-- Exact equivalence between optimal solutions of the perspective hyperplane-arrangement
formulation and optimal solutions of penalized LTS when `0 ≤ μ` and `∀ i, 0 < d i`. -/
theorem isPerspHAOptimal_iff_isLTSOptimal {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) {d : Fin n → ℝ} (hd : ∀ i, 0 < d i)
    (β : EuclideanSpace ℝ (Fin p)) (w z wMinus wPlus zMinus zPlus : Fin n → ℝ) :
    IsPerspHAOptimal X y lam μ d β w z wMinus wPlus zMinus zPlus ↔
      IsPerspHAIntFeasible X y μ β w z wMinus wPlus zMinus zPlus ∧
      IsLTSOptimal X y lam μ β z ∧
      w = (fun i ↦ z i * residual X y β i) ∧
      (∀ i, zPlus i = 0 → wPlus i = 0) ∧
      (∀ i, zMinus i = 0 → wMinus i = 0) := by
  constructor
  · rintro ⟨hfeas, hne_top, hopt⟩
    have hfin : (∀ i, zPlus i = 0 → wPlus i = 0) ∧ (∀ i, zMinus i = 0 → wMinus i = 0) := by
      by_contra hnf
      exact hne_top (perspHAObj_eq_top_of_inlier_ne X y lam μ hd β hnf)
    obtain ⟨hobj_eq, hzw⟩ := perspHA_split_of_binary X y lam μ d β hfeas hfin
    have hle_lts_self : bigMObj X y lam μ β w z ≤ ltsObj X y lam μ β z := by
      obtain ⟨hfeas_self, hobj_self⟩ := isPerspHAIntFeasible_of_threshold d hfeas.1
        (fun i ↦ by
          rcases hfeas with ⟨hz, hzM, hzP, _, hlin, habs, heq⟩
          constructor
          · intro hzi
            have hzp0 : zPlus i = 0 := by linarith [hzP.nonneg i, hzM.nonneg i, (heq i).1]
            have hzm0 : zMinus i = 0 := by linarith [hzP.nonneg i, hzM.nonneg i, (heq i).1]
            have hwi0 : w i = 0 := hzw i hzi
            simpa [hzp0, hzm0, hwi0] using habs i
          · intro hzi
            have hsum1 : zPlus i + zMinus i = 1 := by linarith [(heq i).1]
            have h1sub : 1 - zMinus i - zPlus i = 0 := by linarith
            have habs0 := habs i
            rw [h1sub, mul_zero, abs_nonpos_iff, sub_eq_zero] at habs0
            rcases hzP i with hp0 | hp1 <;> rcases hzM i with hm0 | hm1
            · linarith
            · have hw_eq : w i = -wMinus i := by linarith [(heq i).2, hfin.1 i hp0]
              have hge : Real.sqrt (2 * μ) ≤ wMinus i := by simpa [hm1] using (hlin i).1
              have hr_le : residual X y β i ≤ -Real.sqrt (2 * μ) := by linarith
              rw [abs_of_nonpos (hr_le.trans (neg_nonpos.mpr (Real.sqrt_nonneg _)))]; linarith
            · have hw_eq : w i = wPlus i := by linarith [(heq i).2, hfin.2 i hm0]
              have hge : Real.sqrt (2 * μ) ≤ wPlus i := by simpa [hp1] using (hlin i).2
              have hr_ge : Real.sqrt (2 * μ) ≤ residual X y β i := by linarith
              rw [abs_of_nonneg ((Real.sqrt_nonneg _).trans hr_ge)]; exact hr_ge
            · linarith)
      have hcmp := hopt β _ z _ _ _ _ hfeas_self
      rwa [hobj_eq, hobj_self, EReal.coe_le_coe_iff] at hcmp
    have heq_lts : bigMObj X y lam μ β w z = ltsObj X y lam μ β z :=
      le_antisymm hle_lts_self (ltsObj_le_bigMObj_of_zero_on_inliers X y lam μ β hfeas.1 hzw)
    have hlts_opt : IsLTSOptimal X y lam μ β z := by
      refine ⟨hfeas.1, fun β' z' hz' ↦ ?_⟩
      obtain ⟨hfeas', hobj'⟩ := isPerspHAIntFeasible_of_threshold d
        (isBinaryVec_optOutlierInd X y μ β') (optOutlierInd_threshold X y hμ β')
      have hcmp := hopt β' _ (optOutlierInd X y μ β') _ _ _ _ hfeas'
      rw [hobj_eq, heq_lts, hobj', EReal.coe_le_coe_iff] at hcmp
      have hcap := cappedLTSObj_le_ltsObj X y lam μ β' hz'
      rw [← ltsObj_optOutlierInd X y lam μ β'] at hcap
      exact hcmp.trans hcap
    have hw_eq : w = fun i ↦ z i * residual X y β i := by
      ext i; rcases hfeas.1 i with hi | hi
      · simp [hi, hzw i hi]
      · have hsum : ∑ j, ((residual X y β j - w j) ^ 2 -
            (residual X y β j) ^ 2 * (1 - z j)) = 0 := by
          rw [Finset.sum_sub_distrib, bigMObj_def, ltsObj_def] at *; linarith
        have hnonneg : ∀ j ∈ Finset.univ,
            0 ≤ (residual X y β j - w j) ^ 2 - (residual X y β j) ^ 2 * (1 - z j) := fun j _ ↦ by
          rcases hfeas.1 j with hj | hj
          · simp [hj, hzw j hj]
          · rw [hj, sub_self, mul_zero, sub_zero]; positivity
        have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum i (Finset.mem_univ i)
        simp only [hi, sub_self, mul_zero, sub_zero, sq_eq_zero_iff, one_mul] at hi0 ⊢
        linarith
    exact ⟨hfeas, hlts_opt, hw_eq, hfin.1, hfin.2⟩
  · rintro ⟨hfeas, hlts, hw_eq, hfinP, hfinM⟩
    obtain ⟨hobj_eq, _⟩ := perspHA_split_of_binary X y lam μ d β hfeas ⟨hfinP, hfinM⟩
    have hbigM : bigMObj X y lam μ β w z = ltsObj X y lam μ β z := by
      rw [hw_eq, bigMObj_mul_residual X y lam μ β hlts.1]
    refine ⟨hfeas, by rw [hobj_eq]; exact EReal.coe_ne_top _,
        fun β' w' z' wM' wP' zM' zP' hfeas' ↦ ?_⟩
    rw [hobj_eq, hbigM]
    by_cases hfin' : (∀ i, zP' i = 0 → wP' i = 0) ∧ (∀ i, zM' i = 0 → wM' i = 0)
    · obtain ⟨hobj', hzw'⟩ := perspHA_split_of_binary X y lam μ d β' hfeas' hfin'
      rw [hobj', EReal.coe_le_coe_iff]
      exact (hlts.2 β' z' hfeas'.1).trans
        (ltsObj_le_bigMObj_of_zero_on_inliers X y lam μ β' hfeas'.1 hzw')
    · rw [perspHAObj_eq_top_of_inlier_ne X y lam μ hd β' hfin']; exact le_top

/-! ### Integer epigraph sets `ZPersp`, `ZHA`, and Proposition 3 (`prop:hull`) -/

/-- The perspective mixed-integer quadratic set `Z_persp = {(z, w, t) ∈ {0,1} × ℝ² : t ≥ w²,
w(1 - z) = 0}`. -/
def ZPersp : Set (ℝ × ℝ × ℝ) :=
  {p | (p.1 = 0 ∨ p.1 = 1) ∧ p.2.1 ^ 2 ≤ p.2.2 ∧ p.2.1 * (1 - p.1) = 0}

theorem mem_ZPersp_iff {z w t : ℝ} :
    (z, w, t) ∈ ZPersp ↔ (z = 0 ∨ z = 1) ∧ w ^ 2 ≤ t ∧ w * (1 - z) = 0 := Iff.rfl

/-- The hyperplane-arrangement mixed-integer quadratic set `Z_HA(b) = {(z, w, r, t) ∈ {0,1} × ℝ³ :
t ≥ w², w(1 - z) = 0, |r|(1 - z) ≤ b(1 - z), |r|z ≥ bz, w = rz}`. -/
def ZHA (b : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p | (p.1 = 0 ∨ p.1 = 1) ∧ p.2.1 ^ 2 ≤ p.2.2.2 ∧ p.2.1 * (1 - p.1) = 0 ∧
    |p.2.2.1| * (1 - p.1) ≤ b * (1 - p.1) ∧ b * p.1 ≤ |p.2.2.1| * p.1 ∧ p.2.1 = p.2.2.1 * p.1}

theorem mem_ZHA_iff {b z w r t : ℝ} :
    (z, w, r, t) ∈ ZHA b ↔
      (z = 0 ∨ z = 1) ∧ w ^ 2 ≤ t ∧ w * (1 - z) = 0 ∧
        |r| * (1 - z) ≤ b * (1 - z) ∧ b * z ≤ |r| * z ∧ w = r * z := Iff.rfl

theorem mem_ZPersp_of_mem_ZHA {b z w r t : ℝ} (h : (z, w, r, t) ∈ ZHA b) :
    (z, w, t) ∈ ZPersp :=
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- Mixed-integer epigraph formulation feasibility. -/
@[expose]
def IsLTSIPFeasible {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (μ : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (w z t : Fin n → ℝ) : Prop :=
  ∀ i, (z i, w i, residual X y β i, t i) ∈ ZHA (Real.sqrt (2 * μ))

theorem isLTSIPFeasible_iff {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ} {μ : ℝ}
    {β : EuclideanSpace ℝ (Fin p)} {w z t : Fin n → ℝ} :
    IsLTSIPFeasible X y μ β w z t ↔
      ∀ i, (z i, w i, residual X y β i, t i) ∈ ZHA (Real.sqrt (2 * μ)) := Iff.rfl

/-- Objective of the mixed-integer epigraph formulation. -/
def ltsIPObj {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam μ : ℝ)
    (d : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p)) (w z t : Fin n → ℝ) : ℝ :=
  tildeQuadPart X y lam d β w + ∑ i, (μ * z i + d i * t i)

theorem ltsIPObj_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam μ : ℝ)
    (d : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p)) (w z t : Fin n → ℝ) :
    ltsIPObj X y lam μ d β w z t = tildeQuadPart X y lam d β w + ∑ i, (μ * z i + d i * t i) :=
  by rfl

/-- Global optimality predicate for the mixed-integer epigraph formulation `(10)`. -/
@[expose]
def IsLTSIPOptimal {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam μ : ℝ)
    (d : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p)) (w z t : Fin n → ℝ) : Prop :=
  IsLTSIPFeasible X y μ β w z t ∧
    ∀ β' w' z' t', IsLTSIPFeasible X y μ β' w' z' t' →
      ltsIPObj X y lam μ d β w z t ≤ ltsIPObj X y lam μ d β' w' z' t'

theorem isLTSIPOptimal_iff_isLTSOptimal {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) {d : Fin n → ℝ} (hd : ∀ i, 0 < d i)
    (β : EuclideanSpace ℝ (Fin p)) (w z t : Fin n → ℝ) :
    IsLTSIPOptimal X y lam μ d β w z t ↔
      IsLTSIPFeasible X y μ β w z t ∧ IsLTSOptimal X y lam μ β z ∧
        (∀ i, t i = (w i) ^ 2) := by
  have hobj_ge : ∀ {β' w' z' t'}, IsLTSIPFeasible X y μ β' w' z' t' →
      ltsObj X y lam μ β' z' ≤ ltsIPObj X y lam μ d β' w' z' t' ∧
        (ltsIPObj X y lam μ d β' w' z' t' = ltsObj X y lam μ β' z' ↔
          ∀ i, t' i = (w' i) ^ 2) := by
    intro β' w' z' t' hfeas'
    have hz' : IsBinaryVec z' := fun i ↦ (hfeas' i).1
    have hw' : ∀ i, w' i = z' i * residual X y β' i := fun i ↦ by
      rw [mul_comm]; exact (hfeas' i).2.2.2.2.2
    have heq_w : w' = fun i ↦ z' i * residual X y β' i := funext hw'
    have hdiff : ltsIPObj X y lam μ d β' w' z' t' - ltsObj X y lam μ β' z' =
        ∑ i, d i * (t' i - (w' i) ^ 2) := by
      rw [ltsIPObj_def, ← bigMObj_mul_residual X y lam μ β' hz', ← heq_w, bigMObj_def,
        ← tildeQuadPart_add_sum_sq X y lam d β' w']
      have h1 : tildeQuadPart X y lam d β' w' + ∑ i, d i * (w' i) ^ 2 + μ * ∑ i, z' i =
          tildeQuadPart X y lam d β' w' + ∑ i, (μ * z' i + d i * (w' i) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      rw [h1, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hnn : ∀ i ∈ Finset.univ, 0 ≤ d i * (t' i - (w' i) ^ 2) := fun i _ ↦
      mul_nonneg (hd i).le (sub_nonneg.mpr (hfeas' i).2.1)
    have hsum_nn : 0 ≤ ∑ i, d i * (t' i - (w' i) ^ 2) := Finset.sum_nonneg hnn
    refine ⟨by linarith, ?_⟩
    rw [← sub_eq_zero, hdiff, Finset.sum_eq_zero_iff_of_nonneg hnn]
    constructor
    · intro h i; have hi0 := h i (Finset.mem_univ i)
      rcases mul_eq_zero.mp hi0 with hdi | hti
      · exact absurd hdi (hd i).ne'
      · linarith
    · intro h i _; rw [h i, sub_self, mul_zero]
  constructor
  · rintro ⟨hfeas, hopt⟩
    have ht_eq : ∀ i, t i = (w i) ^ 2 := by
      have hfeas_sq : IsLTSIPFeasible X y μ β w z (fun i ↦ (w i) ^ 2) := fun i ↦
        ⟨(hfeas i).1, le_rfl, (hfeas i).2.2.1, (hfeas i).2.2.2.1,
          (hfeas i).2.2.2.2.1, (hfeas i).2.2.2.2.2⟩
      have hle := hopt β w z (fun i ↦ (w i) ^ 2) hfeas_sq
      have hge := (hobj_ge hfeas).1
      have heq_sub : ltsIPObj X y lam μ d β w z (fun i ↦ (w i) ^ 2) = ltsObj X y lam μ β z :=
        (hobj_ge hfeas_sq).2.mpr fun _ ↦ rfl
      exact (hobj_ge hfeas).2.mp (by linarith)
    refine ⟨hfeas, ⟨fun i ↦ (hfeas i).1, fun β' z' hz' ↦ ?_⟩, ht_eq⟩
    let zO := optOutlierInd X y μ β'
    have hthr := optOutlierInd_threshold X y hμ β'
    have hfeasO : IsLTSIPFeasible X y μ β' (fun i ↦ zO i * residual X y β' i) zO
        (fun i ↦ (zO i * residual X y β' i) ^ 2) := fun i ↦ by
      refine ⟨isBinaryVec_optOutlierInd X y μ β' i, le_rfl, ?_, ?_, ?_, by rw [mul_comm]⟩
      · rcases isBinaryVec_optOutlierInd X y μ β' i with hi | hi
        · have hi' : zO i = 0 := hi
          dsimp only; rw [hi']; ring
        · have hi' : zO i = 1 := hi
          dsimp only; rw [hi']; ring
      · rcases isBinaryVec_optOutlierInd X y μ β' i with hi | hi
        · have hi' : zO i = 0 := hi
          rw [hi', sub_zero, mul_one, mul_one]; exact (hthr i).1 hi
        · have hi' : zO i = 1 := hi
          rw [hi', sub_self, mul_zero, mul_zero]
      · rcases isBinaryVec_optOutlierInd X y μ β' i with hi | hi
        · have hi' : zO i = 0 := hi
          rw [hi', mul_zero, mul_zero]
        · have hi' : zO i = 1 := hi
          rw [hi', mul_one, mul_one]; exact (hthr i).2 hi
    have hcmp := hopt β' _ zO _ hfeasO
    have heq0 : ltsIPObj X y lam μ d β w z t = ltsObj X y lam μ β z := (hobj_ge hfeas).2.mpr ht_eq
    have heqO : ltsIPObj X y lam μ d β' (fun i ↦ zO i * residual X y β' i) zO
        (fun i ↦ (zO i * residual X y β' i) ^ 2) = ltsObj X y lam μ β' zO :=
      (hobj_ge hfeasO).2.mpr fun _ ↦ rfl
    have hcap := cappedLTSObj_le_ltsObj X y lam μ β' hz'
    rw [← ltsObj_optOutlierInd X y lam μ β'] at hcap
    linarith
  · rintro ⟨hfeas, hlts, ht_eq⟩
    refine ⟨hfeas, fun β' w' z' t' hfeas' ↦ ?_⟩
    have heq0 : ltsIPObj X y lam μ d β w z t = ltsObj X y lam μ β z := (hobj_ge hfeas).2.mpr ht_eq
    have hle' := (hobj_ge hfeas').1
    have hmin := hlts.2 β' z' (fun i ↦ (hfeas' i).1)
    linarith

/-- Extended lifted convex-hull set `barZ(b)`. -/
def barZ (b : ℝ) : Set (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) :=
  {q | let (z, w, r, t, wM, wP, zM, zP) := q
    0 ≤ zM ∧ 0 ≤ zP ∧ zM + zP = z ∧ z ≤ 1 ∧ 0 ≤ wM ∧ 0 ≤ wP ∧ w = wP - wM ∧
      b * zM ≤ wM ∧ b * zP ≤ wP ∧ |r - w| ≤ b * (1 - zM - zP) ∧
      perspSq wP zP + perspSq wM zM ≤ (t : EReal)}

/-- Projection `proj_{(z, w, r, t)} barZ(b)`. -/
def projBarZ (b : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p | ∃ wM wP zM zP, (p.1, p.2.1, p.2.2.1, p.2.2.2, wM, wP, zM, zP) ∈ barZ b}

lemma mem_projBarZ_iff_exists_epi {b z w r t : ℝ} :
    (z, w, r, t) ∈ projBarZ b ↔
      ∃ wM wP zM zP tM tP : ℝ,
        0 ≤ zM ∧ 0 ≤ zP ∧ zM + zP = z ∧ z ≤ 1 ∧ 0 ≤ wM ∧ 0 ≤ wP ∧ w = wP - wM ∧
          b * zM ≤ wM ∧ b * zP ≤ wP ∧ |r - w| ≤ b * (1 - zM - zP) ∧
          0 ≤ tM ∧ 0 ≤ tP ∧ tM + tP ≤ t ∧ wM ^ 2 ≤ tM * zM ∧ wP ^ 2 ≤ tP * zP := by
  constructor
  · rintro ⟨wM, wP, zM, zP, hzM, hzP, hsum, hz1, hwM, hwP, hweq, hbm, hbp, hrw, hpersp⟩
    have hP_ne_top : perspSq wP zP ≠ ⊤ := by
      intro htop
      have hle : perspSq wP zP ≤ (t : EReal) :=
        (le_add_of_nonneg_right (perspSq_nonneg wM zM)).trans hpersp
      rw [htop] at hle
      exact EReal.coe_ne_top t (top_le_iff.mp hle)
    have hM_ne_top : perspSq wM zM ≠ ⊤ := by
      intro htop
      have hle : perspSq wM zM ≤ (t : EReal) :=
        (le_add_of_nonneg_left (perspSq_nonneg wP zP)).trans hpersp
      rw [htop] at hle
      exact EReal.coe_ne_top t (top_le_iff.mp hle)
    let tP : ℝ := if zP = 0 then 0 else wP ^ 2 / zP
    let tM : ℝ := if zM = 0 then 0 else wM ^ 2 / zM
    have hP_eq : perspSq wP zP = (tP : EReal) := by
      rcases eq_or_lt_of_le hzP with rfl | hzP_pos
      · have hwP0 : wP = 0 := by
          by_contra hne; exact hP_ne_top (perspSq_zero_right_of_ne hne)
        simp [tP, hwP0]
      · simp [tP, hzP_pos.ne', perspSq_of_pos hzP_pos]
    have hM_eq : perspSq wM zM = (tM : EReal) := by
      rcases eq_or_lt_of_le hzM with rfl | hzM_pos
      · have hwM0 : wM = 0 := by
          by_contra hne; exact hM_ne_top (perspSq_zero_right_of_ne hne)
        simp [tM, hwM0]
      · simp [tM, hzM_pos.ne', perspSq_of_pos hzM_pos]
    have htP_nn : 0 ≤ tP := by dsimp only [tP]; split_ifs <;> first | exact le_rfl | positivity
    have htM_nn : 0 ≤ tM := by dsimp only [tM]; split_ifs <;> first | exact le_rfl | positivity
    have ht_sum : tM + tP ≤ t := by
      rw [hP_eq, hM_eq, ← EReal.coe_add, EReal.coe_le_coe_iff] at hpersp; linarith
    have hwM_sq : wM ^ 2 ≤ tM * zM :=
      (perspSq_le_coe_iff hzM).mp (hM_eq.le) |>.2
    have hwP_sq : wP ^ 2 ≤ tP * zP :=
      (perspSq_le_coe_iff hzP).mp (hP_eq.le) |>.2
    exact ⟨wM, wP, zM, zP, tM, tP, hzM, hzP, hsum, hz1, hwM, hwP, hweq, hbm, hbp, hrw,
      htM_nn, htP_nn, ht_sum, hwM_sq, hwP_sq⟩
  · rintro ⟨wM, wP, zM, zP, tM, tP, hzM, hzP, hsum, hz1, hwM, hwP, hweq, hbm, hbp, hrw,
      htM, htP, htsum, hsqM, hsqP⟩
    refine ⟨wM, wP, zM, zP, hzM, hzP, hsum, hz1, hwM, hwP, hweq, hbm, hbp, hrw, ?_⟩
    have hP_le : perspSq wP zP ≤ (tP : EReal) := (perspSq_le_coe_iff hzP).mpr ⟨htP, hsqP⟩
    have hM_le : perspSq wM zM ≤ (tM : EReal) := (perspSq_le_coe_iff hzM).mpr ⟨htM, hsqM⟩
    calc perspSq wP zP + perspSq wM zM ≤ (tP : EReal) + (tM : EReal) := add_le_add hP_le hM_le
      _ = ((tP + tM : ℝ) : EReal) := (EReal.coe_add tP tM).symm
      _ ≤ (t : EReal) := EReal.coe_le_coe_iff.mpr (by linarith)

private lemma quad_le_mul_convex {w₁ w₂ t₁ t₂ z₁ z₂ a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht₁ : 0 ≤ t₁) (hz₁ : 0 ≤ z₁) (ht₂ : 0 ≤ t₂) (hz₂ : 0 ≤ z₂)
    (h1 : w₁ ^ 2 ≤ t₁ * z₁) (h2 : w₂ ^ 2 ≤ t₂ * z₂) :
    (a * w₁ + b * w₂) ^ 2 ≤ (a * t₁ + b * t₂) * (a * z₁ + b * z₂) := by
  have hprod : (w₁ * w₂) ^ 2 ≤ (t₁ * z₂) * (t₂ * z₁) := by
    calc (w₁ * w₂) ^ 2 = w₁ ^ 2 * w₂ ^ 2 := by ring
      _ ≤ (t₁ * z₁) * (t₂ * z₂) := mul_le_mul h1 h2 (sq_nonneg _) (mul_nonneg ht₁ hz₁)
      _ = (t₁ * z₂) * (t₂ * z₁) := by ring
  have hcs : 2 * (w₁ * w₂) ≤ t₁ * z₂ + t₂ * z₁ := by
    have hsq : (t₁ * z₂ - t₂ * z₁) ^ 2 ≥ 0 := sq_nonneg _
    have h4 : 4 * (w₁ * w₂) ^ 2 ≤ (t₁ * z₂ + t₂ * z₁) ^ 2 := by linarith
    have h2' : (2 * (w₁ * w₂)) ^ 2 ≤ (t₁ * z₂ + t₂ * z₁) ^ 2 := by linarith
    exact le_of_sq_le_sq h2' (add_nonneg (mul_nonneg ht₁ hz₂) (mul_nonneg ht₂ hz₁))
  have hcross : 2 * (a * b) * (w₁ * w₂) ≤ a * b * (t₁ * z₂ + t₂ * z₁) := by
    have := mul_le_mul_of_nonneg_left hcs (mul_nonneg ha hb); linarith
  have h1' := mul_le_mul_of_nonneg_left h1 (sq_nonneg a)
  have h2' := mul_le_mul_of_nonneg_left h2 (sq_nonneg b)
  linarith [show (a * w₁ + b * w₂) ^ 2 = a ^ 2 * w₁ ^ 2 + 2 * (a * b) * (w₁ * w₂) + b ^ 2 * w₂ ^ 2
    by ring, show (a * t₁ + b * t₂) * (a * z₁ + b * z₂) =
      a ^ 2 * (t₁ * z₁) + a * b * (t₁ * z₂ + t₂ * z₁) + b ^ 2 * (t₂ * z₂) by ring]

/-- `projBarZ b` is convex for every `b`. -/
theorem convex_projBarZ {b : ℝ} : Convex ℝ (projBarZ b) := by
  intro p₁ hp₁ p₂ hp₂ a b' ha hb' hab
  rcases p₁ with ⟨z₁, w₁, r₁, t₁⟩; rcases p₂ with ⟨z₂, w₂, r₂, t₂⟩
  rw [mem_projBarZ_iff_exists_epi] at hp₁ hp₂ ⊢
  obtain ⟨wM₁, wP₁, zM₁, zP₁, tM₁, tP₁, hzM₁, hzP₁, hsum₁, hz₁, hwM₁, hwP₁, hweq₁, hbm₁, hbp₁,
    hrw₁, htM₁, htP₁, htsum₁, hsqM₁, hsqP₁⟩ := hp₁
  obtain ⟨wM₂, wP₂, zM₂, zP₂, tM₂, tP₂, hzM₂, hzP₂, hsum₂, hz₂, hwM₂, hwP₂, hweq₂, hbm₂, hbp₂,
    hrw₂, htM₂, htP₂, htsum₂, hsqM₂, hsqP₂⟩ := hp₂
  refine ⟨a * wM₁ + b' * wM₂, a * wP₁ + b' * wP₂, a * zM₁ + b' * zM₂, a * zP₁ + b' * zP₂,
    a * tM₁ + b' * tM₂, a * tP₁ + b' * tP₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, quad_le_mul_convex ha hb' htM₁ hzM₁ htM₂ hzM₂ hsqM₁ hsqM₂,
    quad_le_mul_convex ha hb' htP₁ hzP₁ htP₂ hzP₂ hsqP₁ hsqP₂⟩
  · positivity
  · positivity
  · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]; rw [← hsum₁, ← hsum₂]; ring
  · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]; nlinarith
  · positivity
  · positivity
  · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]; rw [hweq₁, hweq₂]; ring
  · nlinarith
  · nlinarith
  · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    calc |(a * r₁ + b' * r₂) - (a * w₁ + b' * w₂)|
        = |a * (r₁ - w₁) + b' * (r₂ - w₂)| := by ring_nf
      _ ≤ |a * (r₁ - w₁)| + |b' * (r₂ - w₂)| := abs_add_le _ _
      _ = a * |r₁ - w₁| + b' * |r₂ - w₂| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb']
      _ ≤ a * (b * (1 - zM₁ - zP₁)) + b' * (b * (1 - zM₂ - zP₂)) :=
          add_le_add (mul_le_mul_of_nonneg_left hrw₁ ha) (mul_le_mul_of_nonneg_left hrw₂ hb')
      _ = b * (1 - (a * zM₁ + b' * zM₂) - (a * zP₁ + b' * zP₂)) := by
          calc a * (b * (1 - zM₁ - zP₁)) + b' * (b * (1 - zM₂ - zP₂))
              = b * ((a + b') - (a * zM₁ + b' * zM₂) - (a * zP₁ + b' * zP₂)) := by ring
            _ = b * (1 - (a * zM₁ + b' * zM₂) - (a * zP₁ + b' * zP₂)) := by rw [hab]
  · positivity
  · positivity
  · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]; nlinarith

/-- `projBarZ b` is closed for every `b`. -/
theorem isClosed_projBarZ {b : ℝ} : IsClosed (projBarZ b) := by
  rw [← closure_subset_iff_isClosed]
  intro p hp
  obtain ⟨u, hu, hp_lim⟩ := mem_closure_iff_seq_limit.mp hp
  rcases p with ⟨z, w, r, t⟩
  have ht_tend : Tendsto (fun k ↦ (u k).2.2.2) atTop (𝓝 t) :=
    (continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp hp_lim
  have hz_tend : Tendsto (fun k ↦ (u k).1) atTop (𝓝 z) :=
    continuous_fst.continuousAt.tendsto.comp hp_lim
  have hw_tend : Tendsto (fun k ↦ (u k).2.1) atTop (𝓝 w) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hp_lim
  have hr_tend : Tendsto (fun k ↦ (u k).2.2.1) atTop (𝓝 r) :=
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp hp_lim
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht_tend 1 zero_lt_one
  let S : Finset ℝ :=
    insert (|t| + 1) (Finset.image (fun k ↦ (u k).2.2.2) (Finset.range (N + 1)))
  let K : ℝ := max 0 (S.sup' (Finset.insert_nonempty _ _) id)
  have hK_pos : 0 ≤ K := le_max_left _ _
  have hK_bdd : ∀ k, (u k).2.2.2 ≤ K := fun k ↦ by
    by_cases hk : k ≤ N
    · exact le_trans (Finset.le_sup' id (Finset.mem_insert_of_mem (Finset.mem_image_of_mem
        (fun k ↦ (u k).2.2.2) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))))
        (le_max_right _ _)
    · have hlt := hN k (Nat.le_of_not_le hk)
      rw [Real.dist_eq] at hlt
      have h1 : (u k).2.2.2 ≤ |t| + 1 := by linarith [(abs_lt.mp hlt).2, le_abs_self t]
      exact le_trans (h1.trans (Finset.le_sup' id (Finset.mem_insert_self _ _)))
        (le_max_right _ _)
  have hwit : ∀ k, ∃ y : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ,
      let (wM, wP, zM, zP, tM, tP) := y
      0 ≤ zM ∧ 0 ≤ zP ∧ zM + zP = (u k).1 ∧ (u k).1 ≤ 1 ∧ 0 ≤ wM ∧ 0 ≤ wP ∧
        (u k).2.1 = wP - wM ∧ b * zM ≤ wM ∧ b * zP ≤ wP ∧
        |(u k).2.2.1 - (u k).2.1| ≤ b * (1 - zM - zP) ∧
        0 ≤ tM ∧ 0 ≤ tP ∧ tM + tP ≤ (u k).2.2.2 ∧ wM ^ 2 ≤ tM * zM ∧ wP ^ 2 ≤ tP * zP :=
    fun k ↦ by
      have hk := hu k
      rcases eq : u k with ⟨zk, wk, rk, tk⟩
      rw [eq] at hk
      rw [mem_projBarZ_iff_exists_epi] at hk
      obtain ⟨wM, wP, zM, zP, tM, tP, rest⟩ := hk
      exact ⟨(wM, wP, zM, zP, tM, tP), by simpa [eq] using rest⟩
  choose seq hseq using hwit
  let B := Set.Icc (0 : ℝ) (Real.sqrt K) ×ˢ Set.Icc (0 : ℝ) (Real.sqrt K) ×ˢ
    Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) K ×ˢ Set.Icc (0 : ℝ) K
  have hB_compact : IsCompact B :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))))
  have hseq_mem : ∀ k, seq k ∈ B := fun k ↦ by
    obtain ⟨hzM, hzP, hsum, hz1, hwM, hwP, _, _, _, _, htM, htP, htsum, hsqM, hsqP⟩ := hseq k
    have hzM1 : (seq k).2.2.1 ≤ 1 := by linarith
    have hzP1 : (seq k).2.2.2.1 ≤ 1 := by linarith
    have htM_K : (seq k).2.2.2.2.1 ≤ K := by linarith [hK_bdd k]
    have htP_K : (seq k).2.2.2.2.2 ≤ K := by linarith [hK_bdd k]
    have hwM_sq : (seq k).1 ^ 2 ≤ K :=
      hsqM.trans (by nlinarith [mul_le_mul htM_K hzM1 hzM (hK_pos)])
    have hwP_sq : (seq k).2.1 ^ 2 ≤ K :=
      hsqP.trans (by nlinarith [mul_le_mul htP_K hzP1 hzP (hK_pos)])
    have hwM_B : (seq k).1 ≤ Real.sqrt K := by
      rw [← Real.sqrt_sq hwM]; exact Real.sqrt_le_sqrt hwM_sq
    have hwP_B : (seq k).2.1 ≤ Real.sqrt K := by
      rw [← Real.sqrt_sq hwP]; exact Real.sqrt_le_sqrt hwP_sq
    exact ⟨⟨hwM, hwM_B⟩, ⟨hwP, hwP_B⟩, ⟨hzM, hzM1⟩, ⟨hzP, hzP1⟩,
      ⟨htM, htM_K⟩, ⟨htP, htP_K⟩⟩
  obtain ⟨y, _, φ, hφ_mono, hφ_tend⟩ := hB_compact.tendsto_subseq hseq_mem
  rcases y with ⟨wM, wP, zM, zP, tM, tP⟩
  have hwM_t : Tendsto (fun k ↦ (seq (φ k)).1) atTop (𝓝 wM) :=
    continuous_fst.continuousAt.tendsto.comp hφ_tend
  have hwP_t : Tendsto (fun k ↦ (seq (φ k)).2.1) atTop (𝓝 wP) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hφ_tend
  have hzM_t : Tendsto (fun k ↦ (seq (φ k)).2.2.1) atTop (𝓝 zM) :=
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp hφ_tend
  have hzP_t : Tendsto (fun k ↦ (seq (φ k)).2.2.2.1) atTop (𝓝 zP) :=
    (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
      continuous_snd))).continuousAt.tendsto.comp hφ_tend
  have htM_t : Tendsto (fun k ↦ (seq (φ k)).2.2.2.2.1) atTop (𝓝 tM) :=
    (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp continuous_snd)))).continuousAt.tendsto.comp hφ_tend
  have htP_t : Tendsto (fun k ↦ (seq (φ k)).2.2.2.2.2) atTop (𝓝 tP) :=
    (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp continuous_snd)))).continuousAt.tendsto.comp hφ_tend
  have hz_t := hz_tend.comp hφ_mono.tendsto_atTop
  have hw_t := hw_tend.comp hφ_mono.tendsto_atTop
  have hr_t := hr_tend.comp hφ_mono.tendsto_atTop
  have ht_t := ht_tend.comp hφ_mono.tendsto_atTop
  rw [mem_projBarZ_iff_exists_epi]
  refine ⟨wM, wP, zM, zP, tM, tP, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ge_of_tendsto hzM_t (Eventually.of_forall fun k ↦ (hseq (φ k)).1)
  · exact ge_of_tendsto hzP_t (Eventually.of_forall fun k ↦ (hseq (φ k)).2.1)
  · exact tendsto_nhds_unique (hzM_t.add hzP_t)
      (hz_t.congr fun k ↦ (hseq (φ k)).2.2.1.symm)
  · exact le_of_tendsto hz_t (Eventually.of_forall fun k ↦ (hseq (φ k)).2.2.2.1)
  · exact ge_of_tendsto hwM_t (Eventually.of_forall fun k ↦ (hseq (φ k)).2.2.2.2.1)
  · exact ge_of_tendsto hwP_t (Eventually.of_forall fun k ↦ (hseq (φ k)).2.2.2.2.2.1)
  · exact tendsto_nhds_unique hw_t
      ((hwP_t.sub hwM_t).congr fun k ↦ (hseq (φ k)).2.2.2.2.2.2.1.symm)
  · exact le_of_tendsto_of_tendsto (tendsto_const_nhds.mul hzM_t) hwM_t
      (Eventually.of_forall fun k ↦ (hseq (φ k)).2.2.2.2.2.2.2.1)
  · exact le_of_tendsto_of_tendsto (tendsto_const_nhds.mul hzP_t) hwP_t
      (Eventually.of_forall fun k ↦ (hseq (φ k)).2.2.2.2.2.2.2.2.1)
  · exact le_of_tendsto_of_tendsto (hr_t.sub hw_t).abs
      (tendsto_const_nhds.mul ((tendsto_const_nhds.sub hzM_t).sub hzP_t))
      (Eventually.of_forall fun k ↦ (hseq (φ k)).2.2.2.2.2.2.2.2.2.1)
  · exact ge_of_tendsto htM_t (Eventually.of_forall fun k ↦ (hseq (φ k)).2.2.2.2.2.2.2.2.2.2.1)
  · exact ge_of_tendsto htP_t (Eventually.of_forall fun k ↦ (hseq (φ k)).2.2.2.2.2.2.2.2.2.2.2.1)
  · exact le_of_tendsto_of_tendsto (htM_t.add htP_t) ht_t
      (Eventually.of_forall fun k ↦ (hseq (φ k)).2.2.2.2.2.2.2.2.2.2.2.2.1)
  · exact le_of_tendsto_of_tendsto (hwM_t.pow 2) (htM_t.mul hzM_t)
      (Eventually.of_forall fun k ↦ (hseq (φ k)).2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  · exact le_of_tendsto_of_tendsto (hwP_t.pow 2) (htP_t.mul hzP_t)
      (Eventually.of_forall fun k ↦ (hseq (φ k)).2.2.2.2.2.2.2.2.2.2.2.2.2.2)

theorem ZHA_subset_projBarZ {b : ℝ} : ZHA b ⊆ projBarZ b := by
  rintro ⟨z, w, r, t⟩ ⟨hz, hsq, hw0, hle, hge, hwr⟩
  rw [mem_projBarZ_iff_exists_epi]
  rcases hz with rfl | rfl
  · simp only [sub_zero, mul_one, mul_zero] at hw0 hle hwr
    refine ⟨0, 0, 0, 0, 0, 0, le_rfl, le_rfl, by ring, by norm_num, le_rfl, le_rfl,
      by linarith, by norm_num, by norm_num, by simpa [hw0] using hle, le_rfl, le_rfl,
      by linarith [sq_nonneg w], by norm_num, by norm_num⟩
  · simp only [mul_one] at hge hwr
    by_cases hr : 0 ≤ r
    · refine ⟨0, w, 0, 1, 0, t, le_rfl, by norm_num, by ring, le_rfl, le_rfl, by linarith,
        by ring, by norm_num, by rw [abs_of_nonneg hr] at hge; linarith, by norm_num [hwr],
        le_rfl, by linarith [sq_nonneg w], by linarith, by norm_num, by linarith⟩
    · have hr_neg : r < 0 := lt_of_not_ge hr
      refine ⟨-w, 0, 1, 0, t, 0, by norm_num, le_rfl, by ring, le_rfl, by linarith, le_rfl,
        by ring, by rw [abs_of_neg hr_neg] at hge; linarith, by norm_num, by norm_num [hwr],
        by linarith [sq_nonneg w], le_rfl, by linarith, by linarith, by norm_num⟩

theorem projBarZ_subset_convexHull_ZHA {b : ℝ} (hb : 0 ≤ b) :
    projBarZ b ⊆ convexHull ℝ (ZHA b) := by
  rintro ⟨z, w, r, t⟩ hp
  rw [mem_projBarZ_iff_exists_epi] at hp
  obtain ⟨wM, wP, zM, zP, tM, tP, hzM, hzP, hsum, hz1, hwM, hwP, hweq, hbm, hbp, hrw,
    htM, htP, htsum, hsqM, hsqP⟩ := hp
  let tM' : ℝ := if zM = 0 then 0 else tM
  let tP' : ℝ := if zP = 0 then 0 else tP
  have htM' : 0 ≤ tM' := by dsimp only [tM']; split_ifs <;> linarith
  have htP' : 0 ≤ tP' := by dsimp only [tP']; split_ifs <;> linarith
  have htM'_le : tM' ≤ tM := by dsimp only [tM']; split_ifs <;> linarith
  have htP'_le : tP' ≤ tP := by dsimp only [tP']; split_ifs <;> linarith
  have hzM_w : zM = 0 → wM = 0 := fun h ↦ by
    rw [h, mul_zero] at hsqM; nlinarith [sq_nonneg wM]
  have hzP_w : zP = 0 → wP = 0 := fun h ↦ by
    rw [h, mul_zero] at hsqP; nlinarith [sq_nonneg wP]
  have hsqM' : wM ^ 2 ≤ tM' * zM := by
    dsimp only [tM']; split_ifs with h
    · simp [h, hzM_w h]
    · exact hsqM
  have hsqP' : wP ^ 2 ≤ tP' * zP := by
    dsimp only [tP']; split_ifs with h
    · simp [h, hzP_w h]
    · exact hsqP
  let zEq : ℝ := 1 - zM - zP
  have hzEq : 0 ≤ zEq := by linarith
  let c : ℝ := t - (tM' + tP')
  have hc : 0 ≤ c := by linarith
  let pM : ℝ × ℝ × ℝ × ℝ :=
    if 0 < zM then (1, -(wM / zM), -(wM / zM), tM' / zM + c) else (0, 0, 0, c)
  let pP : ℝ × ℝ × ℝ × ℝ :=
    if 0 < zP then (1, wP / zP, wP / zP, tP' / zP + c) else (0, 0, 0, c)
  let pEq : ℝ × ℝ × ℝ × ℝ :=
    if 0 < zEq then (0, 0, (r - w) / zEq, c) else (0, 0, 0, c)
  have hpM_mem : pM ∈ ZHA b := by
    dsimp only [pM]; split_ifs with hzMp
    · refine ⟨.inr rfl, ?_, by ring, by simp, ?_, by ring⟩
      · have h1 : (wM / zM) ^ 2 ≤ tM' / zM := by
          rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hzMp) hzMp]
          nlinarith
        linarith
      · rw [abs_neg, abs_of_nonneg (div_nonneg hwM hzMp.le), mul_one, mul_one]
        exact (le_div_iff₀ hzMp).mpr (by linarith)
    · exact ⟨.inl rfl, by simpa using hc, by ring, by simpa using hb, by simp, by ring⟩
  have hpP_mem : pP ∈ ZHA b := by
    dsimp only [pP]; split_ifs with hzPp
    · refine ⟨.inr rfl, ?_, by ring, by simp, ?_, by ring⟩
      · have h1 : (wP / zP) ^ 2 ≤ tP' / zP := by
          rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hzPp) hzPp]
          nlinarith
        linarith
      · rw [abs_of_nonneg (div_nonneg hwP hzPp.le), mul_one, mul_one]
        exact (le_div_iff₀ hzPp).mpr (by linarith)
    · exact ⟨.inl rfl, by simpa using hc, by ring, by simpa using hb, by simp, by ring⟩
  have hpEq_mem : pEq ∈ ZHA b := by
    dsimp only [pEq]; split_ifs with hzEqp
    · refine ⟨.inl rfl, by simpa using hc, by ring, ?_, by simp, by ring⟩
      rw [sub_zero, mul_one, mul_one, abs_div, abs_of_pos hzEqp]
      exact (div_le_iff₀ hzEqp).mpr hrw
    · exact ⟨.inl rfl, by simpa using hc, by ring, by simpa using hb, by simp, by ring⟩
  have hcomb : zM • pM + zP • pP + zEq • pEq = (z, w, r, t) := by
    have hzEq_r : zEq = 0 → r - w = 0 := fun h ↦ by
      rw [show 1 - zM - zP = zEq from rfl, h, mul_zero] at hrw
      exact abs_nonpos_iff.mp hrw
    have hz_eq : zM * pM.1 + zP * pP.1 + zEq * pEq.1 = z := by
      have hpM1 : zM * pM.1 = zM := by
        dsimp only [pM]; rcases eq_or_lt_of_le hzM with h | h
        · rw [← h]; simp
        · simp [h]
      have hpP1 : zP * pP.1 = zP := by
        dsimp only [pP]; rcases eq_or_lt_of_le hzP with h | h
        · rw [← h]; simp
        · simp [h]
      have hpE1 : zEq * pEq.1 = 0 := by dsimp only [pEq]; split_ifs <;> simp
      linarith
    have hw_eq : zM * pM.2.1 + zP * pP.2.1 + zEq * pEq.2.1 = w := by
      have hpM2 : zM * pM.2.1 = -wM := by
        dsimp only [pM]; rcases eq_or_lt_of_le hzM with h | h
        · rw [← h, hzM_w h.symm]; simp
        · simp [h]; field_simp [h.ne']
      have hpP2 : zP * pP.2.1 = wP := by
        dsimp only [pP]; rcases eq_or_lt_of_le hzP with h | h
        · rw [← h, hzP_w h.symm]; simp
        · simp [h]; field_simp [h.ne']
      have hpE2 : zEq * pEq.2.1 = 0 := by dsimp only [pEq]; split_ifs <;> simp
      linarith
    have hr_eq : zM * pM.2.2.1 + zP * pP.2.2.1 + zEq * pEq.2.2.1 = r := by
      have hpM3 : zM * pM.2.2.1 = -wM := by
        dsimp only [pM]; rcases eq_or_lt_of_le hzM with h | h
        · rw [← h, hzM_w h.symm]; simp
        · simp [h]; field_simp [h.ne']
      have hpP3 : zP * pP.2.2.1 = wP := by
        dsimp only [pP]; rcases eq_or_lt_of_le hzP with h | h
        · rw [← h, hzP_w h.symm]; simp
        · simp [h]; field_simp [h.ne']
      have hpE3 : zEq * pEq.2.2.1 = r - w := by
        dsimp only [pEq]; rcases eq_or_lt_of_le hzEq with h | h
        · have := hzEq_r h.symm; rw [← h, this]; simp
        · simp [h]; field_simp [h.ne']
      linarith
    have ht_eq : zM * pM.2.2.2 + zP * pP.2.2.2 + zEq * pEq.2.2.2 = t := by
      have h1' : zM * pM.2.2.2 = tM' + zM * c := by
        dsimp only [pM]; rcases eq_or_lt_of_le hzM with h | h
        · simp [← h, tM']
        · simp [h]; field_simp [h.ne']
      have h2' : zP * pP.2.2.2 = tP' + zP * c := by
        dsimp only [pP]; rcases eq_or_lt_of_le hzP with h | h
        · simp [← h, tP']
        · simp [h]; field_simp [h.ne']
      have h3' : zEq * pEq.2.2.2 = zEq * c := by
        dsimp only [pEq]; split_ifs <;> ring
      linarith [h1', h2', h3', show zM + zP + zEq = 1 by ring]
    ext <;> simp [hz_eq, hw_eq, hr_eq, ht_eq]
  rw [← hcomb]
  have hpM_c : pM ∈ convexHull ℝ (ZHA b) := subset_convexHull ℝ (ZHA b) hpM_mem
  have hpP_c : pP ∈ convexHull ℝ (ZHA b) := subset_convexHull ℝ (ZHA b) hpP_mem
  have hpEq_c : pEq ∈ convexHull ℝ (ZHA b) := subset_convexHull ℝ (ZHA b) hpEq_mem
  have hconv := convex_convexHull ℝ (ZHA b)
  by_cases hz12 : zM + zP = 0
  · have hM0 : zM = 0 := by linarith
    have hP0 : zP = 0 := by linarith
    have hE1 : zEq = 1 := by linarith
    simpa [hM0, hP0, hE1] using hpEq_c
  · have hz12_pos : 0 < zM + zP := lt_of_le_of_ne (add_nonneg hzM hzP) (Ne.symm hz12)
    let p12 : ℝ × ℝ × ℝ × ℝ := (zM / (zM + zP)) • pM + (zP / (zM + zP)) • pP
    have hp12 : p12 ∈ convexHull ℝ (ZHA b) :=
      hconv hpM_c hpP_c (div_nonneg hzM hz12_pos.le) (div_nonneg hzP hz12_pos.le)
        (by rw [← add_div, div_self hz12_pos.ne'])
    have hcomb2 : (zM + zP) • p12 + zEq • pEq = zM • pM + zP • pP + zEq • pEq := by
      dsimp only [p12]; rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hz12_pos.ne',
        mul_div_cancel₀ _ hz12_pos.ne']
    rw [← hcomb2]
    exact hconv hp12 hpEq_c hz12_pos.le hzEq (by ring)

/-- Exact convex hull characterization: `convexHull ℝ (ZHA b) = projBarZ b` for all `b ≥ 0`. -/
theorem convexHull_ZHA_eq_projBarZ {b : ℝ} (hb : 0 ≤ b) :
    convexHull ℝ (ZHA b) = projBarZ b := by
  refine subset_antisymm ?_ (projBarZ_subset_convexHull_ZHA hb)
  exact convexHull_min ZHA_subset_projBarZ convex_projBarZ

/-- Closed convex hull characterization: for all `b ≥ 0`, the closure of the convex hull of
`ZHA b` equals `projBarZ b`. -/
theorem prop_hull {b : ℝ} (hb : 0 ≤ b) :
    closure (convexHull ℝ (ZHA b)) = projBarZ b := by
  rw [convexHull_ZHA_eq_projBarZ hb, isClosed_projBarZ.closure_eq]

/-- For `d > 0`, a tuple `(β, w, z)` admits a finite-objective continuous relaxation extension
`(wMinus, wPlus, zMinus, zPlus)` with value `≤ (v : EReal)` if and only if there exists
`t : Fin n → ℝ` such that `(z i, w i, residual X y β i, t i) ∈ closure (convexHull ℝ
(ZHA (Real.sqrt (2 * μ))))` for all `i` and `ltsIPObj X y lam μ d β w z t ≤ v`. -/
theorem perspHA_relax_eq_clConv_LTSIP {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam μ : ℝ) {d : Fin n → ℝ} (hd : ∀ i, 0 < d i)
    (β : EuclideanSpace ℝ (Fin p)) (w z : Fin n → ℝ) (v : ℝ) :
    (∃ wMinus wPlus zMinus zPlus : Fin n → ℝ,
      IsPerspHARelaxFeasible X y μ β w z wMinus wPlus zMinus zPlus ∧
        perspHAObj X y lam μ d β w z wMinus wPlus zMinus zPlus ≤ (v : EReal)) ↔
      ∃ t : Fin n → ℝ,
        (∀ i, (z i, w i, residual X y β i, t i) ∈
          closure (convexHull ℝ (ZHA (Real.sqrt (2 * μ))))) ∧
        ltsIPObj X y lam μ d β w z t ≤ v := by
  have hb : 0 ≤ Real.sqrt (2 * μ) := Real.sqrt_nonneg _
  constructor
  · rintro ⟨wM, wP, zM, zP, ⟨hz_rng, hw_nn, hlin, habs, heq⟩, hobj⟩
    have hsum_ne_top : ∀ i, perspSq (wP i) (zP i) + perspSq (wM i) (zM i) ≠ ⊤ := by
      intro i htop
      have hterm_top : (((μ * z i : ℝ) : EReal) + (d i : EReal) * perspSq (wP i) (zP i) +
          (d i : EReal) * perspSq (wM i) (zM i)) = ⊤ := by
        have hsum_d : (d i : EReal) * perspSq (wP i) (zP i) +
            (d i : EReal) * perspSq (wM i) (zM i) = ⊤ := by
          rw [← ereal_coe_mul_add (hd i).le, htop, EReal.coe_mul_top_of_pos (hd i)]
        rw [add_assoc, hsum_d, EReal.coe_add_top]
      have hbig_top : (∑ j, (((μ * z j : ℝ) : EReal) + (d j : EReal) * perspSq (wP j) (zP j) +
          (d j : EReal) * perspSq (wM j) (zM j))) = ⊤ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hterm_top]
        refine EReal.top_add_of_ne_bot fun hbot ↦ ?_
        have hlb : ∑ j ∈ Finset.univ.erase i, ((μ * z j : ℝ) : EReal) ≤
            ∑ j ∈ Finset.univ.erase i, (((μ * z j : ℝ) : EReal) +
              (d j : EReal) * perspSq (wP j) (zP j) +
              (d j : EReal) * perspSq (wM j) (zM j)) :=
          Finset.sum_le_sum fun j _ ↦ by
            have hp := mul_nonneg (EReal.coe_nonneg.mpr (hd j).le) (perspSq_nonneg (wP j) (zP j))
            have hm :=
              mul_nonneg (EReal.coe_nonneg.mpr (hd j).le) (perspSq_nonneg (wM j) (zM j))
            simpa [add_assoc] using le_add_of_nonneg_right (add_nonneg hp hm)
        rw [← ereal_coe_sum, hbot] at hlb
        exact EReal.coe_ne_bot _ (le_bot_iff.mp hlb)
      rw [perspHAObj_def, hbig_top, EReal.coe_add_top] at hobj
      exact EReal.coe_ne_top v (top_le_iff.mp hobj)
    let t : Fin n → ℝ := fun i ↦
      (if zP i = 0 then 0 else (wP i) ^ 2 / zP i) +
        (if zM i = 0 then 0 else (wM i) ^ 2 / zM i)
    have ht_eq : ∀ i, perspSq (wP i) (zP i) + perspSq (wM i) (zM i) = (t i : EReal) := fun i ↦ by
      have hP_ne : perspSq (wP i) (zP i) ≠ ⊤ := fun h ↦ hsum_ne_top i (by
        rw [h, EReal.top_add_of_ne_bot (perspSq_ne_bot _ _)])
      have hM_ne : perspSq (wM i) (zM i) ≠ ⊤ := fun h ↦ hsum_ne_top i (by
        rw [h, EReal.add_top_of_ne_bot (perspSq_ne_bot _ _)])
      have hP_eq : perspSq (wP i) (zP i) =
          ((if zP i = 0 then 0 else (wP i) ^ 2 / zP i : ℝ) : EReal) := by
        rcases eq_or_lt_of_le (hz_rng i).2.2.1 with h0 | hpos
        · have hw0 : wP i = 0 := by
            by_contra hne; exact hP_ne (by rw [← h0]; exact perspSq_zero_right_of_ne hne)
          simp [← h0, hw0]
        · simp [hpos.ne', perspSq_of_pos hpos]
      have hM_eq : perspSq (wM i) (zM i) =
          ((if zM i = 0 then 0 else (wM i) ^ 2 / zM i : ℝ) : EReal) := by
        rcases eq_or_lt_of_le (hz_rng i).2.1.1 with h0 | hpos
        · have hw0 : wM i = 0 := by
            by_contra hne; exact hM_ne (by rw [← h0]; exact perspSq_zero_right_of_ne hne)
          simp [← h0, hw0]
        · simp [hpos.ne', perspSq_of_pos hpos]
      rw [hP_eq, hM_eq, ← EReal.coe_add]
    refine ⟨t, fun i ↦ ?_, ?_⟩
    · rw [prop_hull hb]
      refine ⟨wM i, wP i, zM i, zP i, (hz_rng i).2.1.1, (hz_rng i).2.2.1, ?_,
        (hz_rng i).1.2, (hw_nn i).1, (hw_nn i).2, (heq i).2, (hlin i).1, (hlin i).2,
        habs i, (ht_eq i).le⟩
      linarith [(heq i).1]
    · have hterm_coe : ∀ i, (((μ * z i : ℝ) : EReal) + (d i : EReal) * perspSq (wP i) (zP i) +
          (d i : EReal) * perspSq (wM i) (zM i)) = (((μ * z i + d i * t i : ℝ) : EReal)) :=
        fun i ↦ by rw [add_assoc, ← ereal_coe_mul_add (hd i).le, ht_eq i]; norm_cast
      rw [perspHAObj_def] at hobj
      simp_rw [hterm_coe, ← ereal_coe_sum, ← EReal.coe_add, EReal.coe_le_coe_iff] at hobj
      rwa [ltsIPObj_def]
  · rintro ⟨t, hcl, hobj⟩
    have hproj : ∀ i, ∃ wM wP zM zP,
        (z i, w i, residual X y β i, t i, wM, wP, zM, zP) ∈ barZ (Real.sqrt (2 * μ)) :=
      fun i ↦ by have hi := hcl i; rw [prop_hull hb] at hi; exact hi
    choose wM wP zM zP hbar using hproj
    refine ⟨wM, wP, zM, zP, ⟨fun i ↦ ?_, fun i ↦ ⟨(hbar i).2.2.2.2.1, (hbar i).2.2.2.2.2.1⟩,
      fun i ↦ ⟨(hbar i).2.2.2.2.2.2.2.1, (hbar i).2.2.2.2.2.2.2.2.1⟩,
      fun i ↦ (hbar i).2.2.2.2.2.2.2.2.2.1, fun i ↦ ?_⟩, ?_⟩
    · have h1 := hbar i
      refine ⟨⟨by linarith [h1.1, h1.2.1, h1.2.2.1], h1.2.2.2.1⟩,
        ⟨h1.1, by linarith [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1]⟩,
        ⟨h1.2.1, by linarith [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1]⟩⟩
    · exact ⟨by linarith [(hbar i).2.2.1], (hbar i).2.2.2.2.2.2.1⟩
    · have hsum_le : ∑ i, (((μ * z i : ℝ) : EReal) + (d i : EReal) * perspSq (wP i) (zP i) +
          (d i : EReal) * perspSq (wM i) (zM i)) ≤
          ((∑ i, (μ * z i + d i * t i) : ℝ) : EReal) := by
        rw [ereal_coe_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hp := (hbar i).2.2.2.2.2.2.2.2.2.2
        rw [add_assoc, ← ereal_coe_mul_add (hd i).le, EReal.coe_add, EReal.coe_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hp (EReal.coe_nonneg.mpr (hd i).le))
      rw [perspHAObj_def]
      calc (tildeQuadPart X y lam d β w : EReal) +
            ∑ i, (((μ * z i : ℝ) : EReal) + (d i : EReal) * perspSq (wP i) (zP i) +
              (d i : EReal) * perspSq (wM i) (zM i))
          ≤ (tildeQuadPart X y lam d β w : EReal) +
              ((∑ i, (μ * z i + d i * t i) : ℝ) : EReal) := add_le_add le_rfl hsum_le
        _ = (ltsIPObj X y lam μ d β w z t : EReal) := by rw [← EReal.coe_add, ltsIPObj_def]
        _ ≤ (v : EReal) := EReal.coe_le_coe_iff.mpr hobj

attribute [nolint defsWithUnderscore] IsHABigMCutFeasible IsHALogical IsLTSIPFeasible
  IsLTSIPOptimal IsPerspHAOptimal IsPerspHARelaxFeasible ZHA ZPersp barZ ltsIPObj perspHAObj
  projBarZ

end Papers.arxiv_2604_11584

