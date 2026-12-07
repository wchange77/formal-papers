module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathaniel Gorski, Xin Liang, Hanqi Guo, Bei
   Wang, "FeatureZ: A General Framework for Feature-Preserving Compression via Pointwise Bounds
   and Star Classification", arXiv:2610.12371 (v1), https://arxiv.org/abs/2610.12371. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2610_12371.Quantization
public import Papers.arxiv_2610_12371.SimplicialField

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Pairing
import Mathlib.Logic.Equiv.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Iterative Star Correction, Main Pipeline Correctness, and Complexity Bounds

Formalizes FeatureZ's quantization state, precision-refinement re-quantization, nondegenerate
star classifiers, iterative star correction with dirty-set propagation, multi-feature
combinators, pipeline termination and correctness, and work bounds from Sections 3.2, 4.1–4.3,
5.3, and A.4.1–A.4.2 of Gorski, Liang, Guo, and Wang (`arXiv:2610.12371v1`).

## Main declarations

- `Papers.arxiv_2610_12371.QuantState`, `Papers.arxiv_2610_12371.IsAdmissibleState`,
  `Papers.arxiv_2610_12371.initQuantState`, `Papers.arxiv_2610_12371.requantizeVertex`:
  vertexwise reconstructed field and precision state, admissibility invariant, initial
  logarithmic-scaling quantization, and tightened-bound re-quantization.
- `Papers.arxiv_2610_12371.StarClassifier`, `Papers.arxiv_2610_12371.combineLowerBound`,
  `Papers.arxiv_2610_12371.combineUpperBound`,
  `Papers.arxiv_2610_12371.combineStarClassifier`,
  `Papers.arxiv_2610_12371.finStarClassifier`: star classification interface and simultaneous
  multi-feature bound and classifier combinators.
- `Papers.arxiv_2610_12371.correctStar`, `Papers.arxiv_2610_12371.correctStar_spec`:
  inner iterative star correction loop and termination/classification correctness (Lemma 2).
- `Papers.arxiv_2610_12371.correctPass`, `Papers.arxiv_2610_12371.nextDirtySet`,
  `Papers.arxiv_2610_12371.correctPass_dirty_invariant`: outer pass sweep and dirty-set
  invariant (Lemma 3).
- `Papers.arxiv_2610_12371.starCorrectionRun`,
  `Papers.arxiv_2610_12371.starCorrection_passes_le`,
  `Papers.arxiv_2610_12371.featureZPipeline`,
  `Papers.arxiv_2610_12371.featureZPipeline_spec`: finite pass termination (Lemma 4) and full
  pipeline termination, pointwise error bound, and feature consistency (Theorem 1).
- `Papers.arxiv_2610_12371.totalPrecisionIncrements_le`,
  `Papers.arxiv_2610_12371.totalStarVisits_le`,
  `Papers.arxiv_2610_12371.totalInnerIterations_le`: exact operation and star-visit upper
  bounds for asymptotic runtime analysis.
-/

@[expose] public section

open AbstractSimplicialComplex

namespace Papers.arxiv_2610_12371

section QuantizationState

variable {V : Type*}

/-- Compression state storing each vertex's reconstructed scalar value `val` and quantization
precision level `prec`. -/
@[ext]
structure QuantState (V : Type*) where
  /-- Current reconstructed scalar value at each vertex. -/
  val : V → ℝ
  /-- Current logarithmic-scaling quantization precision level at each vertex. -/
  prec : V → ℕ

/-- A quantization state `st` is admissible for bounds `(L, U)`, ground truth `f`, and maximum
precision `P` if every vertex is in-bounds, has precision `≤ P + 1`, and is lossless whenever its
precision equals `P + 1`. -/
def IsAdmissibleState (L U f : V → ℝ) (P : ℕ) (st : QuantState V) : Prop :=
  (∀ x, IsInBounds L U f st.val x) ∧
    (∀ x, st.prec x ≤ P + 1) ∧
    (∀ x, st.prec x = P + 1 → st.val x = f x)

/-- Definitional equation for `IsAdmissibleState`. -/
theorem isAdmissibleState_def (L U f : V → ℝ) (P : ℕ) (st : QuantState V) :
    IsAdmissibleState L U f P st ↔
      (∀ x, IsInBounds L U f st.val x) ∧
      (∀ x, st.prec x ≤ P + 1) ∧
      (∀ x, st.prec x = P + 1 → st.val x = f x) :=
  Iff.rfl

/-- Characterization of `IsAdmissibleState`. -/
@[simp, grind =]
theorem isAdmissibleState_iff {L U f : V → ℝ} {P : ℕ} {st : QuantState V} :
    IsAdmissibleState L U f P st ↔
      (∀ x, IsInBounds L U f st.val x) ∧
      (∀ x, st.prec x ≤ P + 1) ∧
      (∀ x, st.prec x = P + 1 → st.val x = f x) :=
  Iff.rfl

/-- Initial quantization state produced by applying multiscale logarithmic-scaling quantization
pointwise across all vertices. -/
noncomputable def initQuantState (L U f g : V → ℝ) (ξ : ℝ) (P : ℕ) : QuantState V where
  val x := (logQuantizeWithPrec (L x) (U x) (f x) (g x) ξ P).2
  prec x := (logQuantizeWithPrec (L x) (U x) (f x) (g x) ξ P).1

/-- Value component of `initQuantState`. -/
@[simp]
theorem initQuantState_val (L U f g : V → ℝ) (ξ : ℝ) (P : ℕ) (x : V) :
    (initQuantState L U f g ξ P).val x = logQuantize (L x) (U x) (f x) (g x) ξ P :=
  rfl

/-- Precision component of `initQuantState`. -/
@[simp]
theorem initQuantState_prec (L U f g : V → ℝ) (ξ : ℝ) (P : ℕ) (x : V) :
    (initQuantState L U f g ξ P).prec x =
      (logQuantizeWithPrec (L x) (U x) (f x) (g x) ξ P).1 :=
  rfl

/-- Initial logarithmic-scaling quantization produces an admissible state (Lemma 1). -/
theorem isAdmissibleState_initQuantState (L U f g : V → ℝ) (ξ : ℝ) (P : ℕ) :
    IsAdmissibleState L U f P (initQuantState L U f g ξ P) := by
  refine ⟨fun x ↦ isInBounds_logQuantize L U f g ξ P x, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · exact fst_le_logQuantizeLoop (L x) (U x) (f x) (g x) ξ P 0
  · rw [initQuantState_val, logQuantize_def]
    rw [initQuantState_prec] at hx
    exact logQuantizeWithPrec_lossless P (by omega)

/-- Re-quantizes a single vertex `y` starting from incremented precision `p + 1` under the
tightened bounds `max (L y) (f y - ξ / 2^(p + 1))` and `min (U y) (f y + ξ / 2^(p + 1))`,
selecting the admissible interval minimizing reconstruction error `|v - f y|` (with minimal index
magnitude tie-breaking). -/
noncomputable def requantizeVertex (L U f g : V → ℝ) (ξ : ℝ) (P p : ℕ) (y : V) : ℕ × ℝ :=
  logQuantizeLoopBy (accuracyIndexLe (f y) (g y) ξ) (tightenLowerBound L f ξ (p + 1) y)
    (tightenUpperBound U f ξ (p + 1) y) (f y) (g y) ξ P (p + 1)

/-- Definitional equation for `requantizeVertex`. -/
theorem requantizeVertex_def (L U f g : V → ℝ) (ξ : ℝ) (P p : ℕ) (y : V) :
    requantizeVertex L U f g ξ P p y =
      logQuantizeLoopBy (accuracyIndexLe (f y) (g y) ξ) (tightenLowerBound L f ξ (p + 1) y)
        (tightenUpperBound U f ξ (p + 1) y) (f y) (g y) ξ P (p + 1) :=
  rfl

/-- Re-quantization returns a value in-bounds for `(L, U)`. -/
theorem requantizeVertex_inBounds (L U f g : V → ℝ) (ξ : ℝ) (P p : ℕ) (y : V) :
    IsInBounds L U f (fun z ↦ (requantizeVertex L U f g ξ P p z).2) y := by
  simp only [requantizeVertex_def]
  exact isInBounds_of_isInBounds_tightenBounds
    (isInBounds_logQuantizeLoopBy (accuracyIndexLe (f y) (g y) ξ) _ _ _ _ ξ P (p + 1))

/-- Re-quantization from precision `p ≤ P` strictly increases precision (`p + 1 ≤ p'`). -/
theorem le_fst_requantizeVertex (L U f g : V → ℝ) (ξ : ℝ) {P p : ℕ} (hp : p ≤ P) (y : V) :
    p + 1 ≤ (requantizeVertex L U f g ξ P p y).1 := by
  rw [requantizeVertex_def]
  exact le_fst_logQuantizeLoopBy (by omega)

/-- Re-quantization never returns precision exceeding `P + 1`. -/
theorem fst_le_requantizeVertex (L U f g : V → ℝ) (ξ : ℝ) (P p : ℕ) (y : V) :
    (requantizeVertex L U f g ξ P p y).1 ≤ P + 1 := by
  rw [requantizeVertex_def]
  exact fst_le_logQuantizeLoopBy (accuracyIndexLe (f y) (g y) ξ) _ _ _ _ ξ P (p + 1)

/-- Re-quantization stores `f y` losslessly whenever its returned precision equals `P + 1`. -/
theorem requantizeVertex_lossless (L U f g : V → ℝ) (ξ : ℝ) (P p : ℕ) (y : V)
    (heq : (requantizeVertex L U f g ξ P p y).1 = P + 1) :
    (requantizeVertex L U f g ξ P p y).2 = f y := by
  rw [requantizeVertex_def] at heq ⊢
  exact (logQuantizeLoopBy_eq_of_gt (by omega)).2

/-- When re-quantization succeeds at precision `p' ≤ P` with `0 < ξ`, `requantizeVertex` selects
an admissible quantization index minimizing reconstruction error `|v - f y|` under the tightened
bounds. -/
theorem requantizeVertex_accuracy_optimal (L U f g : V → ℝ) {ξ : ℝ} (hξ : 0 < ξ) (P p : ℕ)
    (y : V) (hle : (requantizeVertex L U f g ξ P p y).1 ≤ P) :
    let res := requantizeVertex L U f g ξ P p y
    let L' := tightenLowerBound L f ξ (p + 1) y
    let U' := tightenUpperBound U f ξ (p + 1) y
    ∃ n : ℤ,
      res.2 = logQuantReconstruct (g y) ξ res.1 n ∧
      L' < res.2 ∧ res.2 < U' ∧ |res.2 - f y| ≤ ξ ∧
      ∀ m : ℤ, L' < logQuantReconstruct (g y) ξ res.1 m →
        logQuantReconstruct (g y) ξ res.1 m < U' →
        |logQuantReconstruct (g y) ξ res.1 m - f y| ≤ ξ →
        |res.2 - f y| ≤ |logQuantReconstruct (g y) ξ res.1 m - f y| := by
  rw [requantizeVertex_def] at hle ⊢
  exact logQuantizeLoopBy_accuracy_optimal hξ P (p + 1) hle

/-- Updates all vertices in `S` whose precision is `≤ P` by incrementing precision and
re-quantizing. -/
noncomputable def updateVertices [DecidableEq V] (L U f g : V → ℝ) (ξ : ℝ) (P : ℕ)
    (S : Finset V) (st : QuantState V) : QuantState V where
  val y := if y ∈ S ∧ st.prec y ≤ P then
    (requantizeVertex L U f g ξ P (st.prec y) y).2 else st.val y
  prec y := if y ∈ S ∧ st.prec y ≤ P then
    (requantizeVertex L U f g ξ P (st.prec y) y).1 else st.prec y

/-- Definitional equation for `updateVertices`. -/
theorem updateVertices_def [DecidableEq V] (L U f g : V → ℝ) (ξ : ℝ) (P : ℕ)
    (S : Finset V) (st : QuantState V) :
    updateVertices L U f g ξ P S st =
      ⟨fun y ↦ if y ∈ S ∧ st.prec y ≤ P then
        (requantizeVertex L U f g ξ P (st.prec y) y).2 else st.val y,
       fun y ↦ if y ∈ S ∧ st.prec y ≤ P then
        (requantizeVertex L U f g ξ P (st.prec y) y).1 else st.prec y⟩ :=
  rfl

private lemma updateVertices_prec_ge [DecidableEq V] (L U f g : V → ℝ) (ξ : ℝ) (P : ℕ)
    (S : Finset V) (st : QuantState V) (y : V) :
    st.prec y ≤ (updateVertices L U f g ξ P S st).prec y := by
  dsimp [updateVertices]
  split_ifs with h
  · exact le_trans (Nat.le_succ _) (le_fst_requantizeVertex L U f g ξ h.2 y)
  · exact le_rfl

private lemma updateVertices_prec_lt [DecidableEq V] (L U f g : V → ℝ) (ξ : ℝ) (P : ℕ)
    (S : Finset V) (st : QuantState V) {y : V} (hy : y ∈ S) (hp : st.prec y ≤ P) :
    st.prec y < (updateVertices L U f g ξ P S st).prec y := by
  dsimp [updateVertices]
  split_ifs with h
  · exact Nat.lt_of_succ_le (le_fst_requantizeVertex L U f g ξ hp y)
  · exact absurd ⟨hy, hp⟩ h

private lemma updateVertices_prec_lt_of_val_ne [DecidableEq V] (L U f g : V → ℝ) (ξ : ℝ) (P : ℕ)
    (S : Finset V) (st : QuantState V) {y : V}
    (hne : (updateVertices L U f g ξ P S st).val y ≠ st.val y) :
    y ∈ S ∧ st.prec y ≤ P ∧ st.prec y < (updateVertices L U f g ξ P S st).prec y := by
  dsimp [updateVertices] at hne
  split_ifs at hne with h
  · exact ⟨h.1, h.2, updateVertices_prec_lt L U f g ξ P S st h.1 h.2⟩
  · exact absurd rfl hne

private lemma isAdmissibleState_updateVertices [DecidableEq V] {L U f : V → ℝ} (g : V → ℝ)
    (ξ : ℝ) {P : ℕ} (S : Finset V) {st : QuantState V} (hadm : IsAdmissibleState L U f P st) :
    IsAdmissibleState L U f P (updateVertices L U f g ξ P S st) := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · dsimp only [updateVertices]
    by_cases h : x ∈ S ∧ st.prec x ≤ P
    · rw [isInBounds_iff]; simp only [h]
      exact (isInBounds_iff).mp (requantizeVertex_inBounds L U f g ξ P (st.prec x) x)
    · rw [isInBounds_iff]; simp only [h]
      exact (isInBounds_iff).mp (hadm.1 x)
  · dsimp only [updateVertices]
    split_ifs
    · exact fst_le_requantizeVertex L U f g ξ P (st.prec x) x
    · exact hadm.2.1 x
  · dsimp only [updateVertices] at hx ⊢
    split_ifs at hx ⊢ with h
    · exact requantizeVertex_lossless L U f g ξ P (st.prec x) x hx
    · exact hadm.2.2 x hx

/-- Remaining precision budget `P + 1 - st.prec y` at vertex `y`. -/
def precDeficit (P : ℕ) (st : QuantState V) (y : V) : ℕ :=
  P + 1 - st.prec y

/-- Total remaining precision budget across a finite vertex set `V`. -/
def totalDeficit [Fintype V] (P : ℕ) (st : QuantState V) : ℕ :=
  ∑ y : V, precDeficit P st y

/-- Remaining precision budget across the closed star of `x`. -/
noncomputable def starDeficit (K : AbstractSimplicialComplex V) [DecidableEq V] [Fintype V]
    (P : ℕ) (st : QuantState V) (x : V) : ℕ :=
  ∑ y ∈ closedStarVertices K x, precDeficit P st y

private lemma precDeficit_updateVertices_le [DecidableEq V] (L U f g : V → ℝ) (ξ : ℝ) (P : ℕ)
    (S : Finset V) (st : QuantState V) (y : V) :
    precDeficit P (updateVertices L U f g ξ P S st) y ≤ precDeficit P st y := by
  simp only [precDeficit]
  have h := updateVertices_prec_ge L U f g ξ P S st y
  omega

private lemma precDeficit_updateVertices_lt [DecidableEq V] (L U f g : V → ℝ) (ξ : ℝ) (P : ℕ)
    (S : Finset V) (st : QuantState V) {y : V} (hy : y ∈ S) (hp : st.prec y ≤ P) :
    precDeficit P (updateVertices L U f g ξ P S st) y < precDeficit P st y := by
  simp only [precDeficit]
  have hlt := updateVertices_prec_lt L U f g ξ P S st hy hp
  have hle : (updateVertices L U f g ξ P S st).prec y ≤ P + 1 := by
    dsimp [updateVertices]
    split_ifs with h
    · exact fst_le_requantizeVertex L U f g ξ P (st.prec y) y
    · exact absurd ⟨hy, hp⟩ h
  omega

private lemma starDeficit_updateVertices_lt (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] (L U f g : V → ℝ) (ξ : ℝ) (P : ℕ)
    (S : Finset V) {x : V} (hS : S ⊆ closedStarVertices K x) (st : QuantState V)
    {y₀ : V} (hy₀ : y₀ ∈ S) (hp₀ : st.prec y₀ ≤ P) :
    starDeficit K P (updateVertices L U f g ξ P S st) x < starDeficit K P st x := by
  refine Finset.sum_lt_sum (fun y _ ↦ precDeficit_updateVertices_le L U f g ξ P S st y)
    ⟨y₀, hS hy₀, precDeficit_updateVertices_lt L U f g ξ P S st hy₀ hp₀⟩

private lemma totalDeficit_updateVertices_lt [DecidableEq V] [Fintype V]
    (L U f g : V → ℝ) (ξ : ℝ) (P : ℕ) (S : Finset V) (st : QuantState V)
    {y₀ : V} (hy₀ : y₀ ∈ S) (hp₀ : st.prec y₀ ≤ P) :
    totalDeficit P (updateVertices L U f g ξ P S st) < totalDeficit P st :=
  Finset.sum_lt_sum (fun y _ ↦ precDeficit_updateVertices_le L U f g ξ P S st y)
    ⟨y₀, Finset.mem_univ y₀, precDeficit_updateVertices_lt L U f g ξ P S st hy₀ hp₀⟩

end QuantizationState

section StarClassifiers

/-- Star classification function `C_{Φ, f} : V → ℤ` and bad-point detector on stars
(Definitions 2 and 3 of `arXiv:2610.12371v1`). -/
structure StarClassifier {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] where
  /-- Categorical integer star label `C_{Φ, f}(x)`. -/
  label : (V → ℝ) → V → ℤ
  /-- Predicate `isBad f f' x y` indicating that `y ∈ St(x)` is marked bad when inspecting `x`. -/
  isBad : (V → ℝ) → (V → ℝ) → V → V → Prop
  /-- `x` has no bad vertices in its closed star iff `C_{Φ, f}(x) = C_{Φ, f'}(x)`. -/
  correctlyClassified_iff : ∀ (f f' : V → ℝ) (x : V),
    (∀ y ∈ closedStarVertices K x, ¬ isBad f f' x y) ↔ label f x = label f' x
  /-- Nondegeneracy: whenever some vertex in `St(x)` is marked bad, at least one bad vertex in
  `St(x)` has a modified scalar value `f'(y) ≠ f(y)`. -/
  nondegenerate : ∀ (f f' : V → ℝ) (x : V),
    (∃ y ∈ closedStarVertices K x, isBad f f' x y) →
    ∃ y ∈ closedStarVertices K x, isBad f f' x y ∧ f' y ≠ f y
  /-- Locality: `isBad f f' x y` depends only on values of `f'` within `St(x)`. -/
  isBad_congr : ∀ (f f₁ f₂ : V → ℝ) (x : V),
    (∀ z ∈ closedStarVertices K x, f₁ z = f₂ z) →
    ∀ y ∈ closedStarVertices K x, isBad f f₁ x y ↔ isBad f f₂ x y

/-- Pointwise tightened lower bound `max (L₁ x) (L₂ x)` for simultaneous feature preservation. -/
def combineLowerBound {V : Type*} (L₁ L₂ : V → ℝ) (x : V) : ℝ :=
  max (L₁ x) (L₂ x)

/-- Pointwise tightened upper bound `min (U₁ x) (U₂ x)` for simultaneous feature preservation. -/
def combineUpperBound {V : Type*} (U₁ U₂ : V → ℝ) (x : V) : ℝ :=
  min (U₁ x) (U₂ x)

/-- A reconstructed field satisfies the combined bounds `(combineLowerBound L₁ L₂,
combineUpperBound U₁ U₂)` iff it satisfies both `(L₁, U₁)` and `(L₂, U₂)` (Section 3.2). -/
@[grind =]
theorem isInBounds_combineBounds_iff {V : Type*} {L₁ L₂ U₁ U₂ f f' : V → ℝ} {x : V} :
    IsInBounds (combineLowerBound L₁ L₂) (combineUpperBound U₁ U₂) f f' x ↔
      IsInBounds L₁ U₁ f f' x ∧ IsInBounds L₂ U₂ f f' x := by
  simp only [isInBounds_iff, combineLowerBound, combineUpperBound]
  constructor
  · rintro (⟨h1, h2⟩ | heq)
    · rw [max_lt_iff] at h1
      rw [lt_min_iff] at h2
      exact ⟨Or.inl ⟨h1.1, h2.1⟩, Or.inl ⟨h1.2, h2.2⟩⟩
    · exact ⟨Or.inr heq, Or.inr heq⟩
  · rintro ⟨h1, h2⟩
    by_cases heq : f' x = f x
    · exact Or.inr heq
    · rcases h1 with ⟨hl1, hu1⟩ | heq1
      · rcases h2 with ⟨hl2, hu2⟩ | heq2
        · exact Or.inl ⟨max_lt hl1 hl2, lt_min hu1 hu2⟩
        · exact False.elim (heq heq2)
      · exact False.elim (heq heq1)

/-- Combines two nondegenerate star classifiers `C₁` and `C₂` into a single nondegenerate star
classifier preserving both simultaneously (Section 3.2). -/
def combineStarClassifier {V : Type*} {K : AbstractSimplicialComplex V}
    [DecidableEq V] [Fintype V] (C₁ C₂ : StarClassifier K) : StarClassifier K where
  label f x :=
    ((Nat.pair (Equiv.intEquivNat (C₁.label f x))
      (Equiv.intEquivNat (C₂.label f x)) : ℕ) : ℤ)
  isBad f f' x y := C₁.isBad f f' x y ∨ C₂.isBad f f' x y
  correctlyClassified_iff f f' x := by
    simp only [not_or, forall_and, C₁.correctlyClassified_iff, C₂.correctlyClassified_iff,
      Nat.cast_inj, Nat.pair_eq_pair, Equiv.apply_eq_iff_eq]
  nondegenerate f f' x := by
    rintro ⟨y, hy, h1 | h2⟩
    · obtain ⟨z, hz, hbz, hne⟩ := C₁.nondegenerate f f' x ⟨y, hy, h1⟩
      exact ⟨z, hz, Or.inl hbz, hne⟩
    · obtain ⟨z, hz, hbz, hne⟩ := C₂.nondegenerate f f' x ⟨y, hy, h2⟩
      exact ⟨z, hz, Or.inr hbz, hne⟩
  isBad_congr f f₁ f₂ x hcongr y hy :=
    or_congr (C₁.isBad_congr f f₁ f₂ x hcongr y hy)
      (C₂.isBad_congr f f₁ f₂ x hcongr y hy)

/-- Combines a finite family of nondegenerate star classifiers `C : Fin m → StarClassifier K`
into a single nondegenerate star classifier preserving all `m` features simultaneously. -/
def finStarClassifier {V : Type*} {K : AbstractSimplicialComplex V}
    [DecidableEq V] [Fintype V] :
    ∀ {m : ℕ}, (Fin m → StarClassifier K) → StarClassifier K
  | 0, _ =>
    { label := fun _ _ ↦ 0
      isBad := fun _ _ _ _ ↦ False
      correctlyClassified_iff := fun _ _ _ ↦ by simp
      nondegenerate := fun _ _ _ ⟨_, _, h⟩ ↦ False.elim h
      isBad_congr := fun _ _ _ _ _ _ _ ↦ Iff.rfl }
  | m + 1, C =>
    combineStarClassifier (C 0) (finStarClassifier (fun i : Fin m ↦ C i.succ))

/-- A point is correctly classified by `finStarClassifier C` iff it is correctly classified by
every classifier `C i` in the family. -/
theorem finStarClassifier_label_eq_iff {V : Type*} {K : AbstractSimplicialComplex V}
    [DecidableEq V] [Fintype V] {m : ℕ} (C : Fin m → StarClassifier K) (f f' : V → ℝ) (x : V) :
    (finStarClassifier C).label f x = (finStarClassifier C).label f' x ↔
      ∀ i : Fin m, (C i).label f x = (C i).label f' x := by
  induction m with
  | zero =>
    simp [finStarClassifier]
  | succ m ih =>
    simp only [finStarClassifier, combineStarClassifier, Nat.cast_inj, Nat.pair_eq_pair,
      Equiv.apply_eq_iff_eq, ih, Fin.forall_fin_succ]

end StarClassifiers

section IterativeStarCorrection

/-- Maximum number of vertices in the closed star of any vertex in `K` (denoted `S` in Section
5.3). -/
noncomputable def maxStarSize {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] : ℕ :=
  Finset.univ.sup fun x : V ↦ (closedStarVertices K x).card

/-- Next-pass dirty set `D_{t+1}` formed by all vertices updated in pass `t` together with their
star neighbors (`sec-method.tex` line 32). -/
noncomputable def nextDirtySet {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] (updated : Finset V) : Finset V :=
  updated.biUnion (closedStarVertices K)

private lemma totalDeficit_le_card_mul_succ {V : Type*} [Fintype V] (P : ℕ) (st : QuantState V) :
    totalDeficit P st ≤ Fintype.card V * (P + 1) := by
  calc
    totalDeficit P st = ∑ y : V, (P + 1 - st.prec y) := rfl
    _ ≤ ∑ _y : V, (P + 1) := Finset.sum_le_sum fun _ _ ↦ Nat.sub_le _ _
    _ = Fintype.card V * (P + 1) := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

private lemma card_nextDirtySet_le {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] (updated : Finset V) :
    (nextDirtySet K updated).card ≤ updated.card * maxStarSize K := by
  calc
    (updated.biUnion (closedStarVertices K)).card
      ≤ ∑ z ∈ updated, (closedStarVertices K z).card := Finset.card_biUnion_le
    _ ≤ ∑ _z ∈ updated, maxStarSize K :=
        Finset.sum_le_sum fun z _ ↦ Finset.le_sup (f := fun x : V ↦ (closedStarVertices K x).card)
          (Finset.mem_univ z)
    _ = updated.card * maxStarSize K := by
        rw [Finset.sum_const, smul_eq_mul]

/-- Active bad vertices in `St(x)` attaining the minimum precision `≤ P`. -/
noncomputable def starStepTargets {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] (C : StarClassifier K) (f : V → ℝ) (P : ℕ)
    (x : V) (st : QuantState V) : Finset V := by
  classical
  let badActive := (closedStarVertices K x).filter
    (fun y ↦ C.isBad f st.val x y ∧ st.prec y ≤ P)
  exact if hne : badActive.Nonempty then
    let m := badActive.inf' hne st.prec
    badActive.filter (fun y ↦ st.prec y = m)
  else ∅

private lemma starStepTargets_subset {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] (C : StarClassifier K) (f : V → ℝ) (P : ℕ)
    (x : V) (st : QuantState V) :
    starStepTargets K C f P x st ⊆ closedStarVertices K x := by
  classical
  dsimp [starStepTargets]
  split_ifs
  · exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  · exact Finset.empty_subset _

private lemma starStepTargets_nonempty_of_bad {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] (C : StarClassifier K) {L U f : V → ℝ} {P : ℕ}
    (x : V) {st : QuantState V} (hadm : IsAdmissibleState L U f P st)
    (hbad : ∃ y ∈ closedStarVertices K x, C.isBad f st.val x y) :
    ∃ y₀ ∈ starStepTargets K C f P x st, st.prec y₀ ≤ P := by
  classical
  obtain ⟨y, hy, hby, hne⟩ := C.nondegenerate f st.val x hbad
  have hy_le : st.prec y ≤ P := by
    have hle := hadm.2.1 y
    by_contra hgt
    have heq : st.prec y = P + 1 := by omega
    exact hne (hadm.2.2 y heq)
  let badActive := (closedStarVertices K x).filter
    (fun z ↦ C.isBad f st.val x z ∧ st.prec z ≤ P)
  have hne_act : badActive.Nonempty := ⟨y, Finset.mem_filter.mpr ⟨hy, hby, hy_le⟩⟩
  obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := badActive.exists_mem_eq_inf' hne_act st.prec
  have hy₀_mem' := Finset.mem_filter.mp hy₀_mem
  refine ⟨y₀, ?_, hy₀_mem'.2.2⟩
  dsimp [starStepTargets]
  split_ifs with hne2
  · exact Finset.mem_filter.mpr ⟨hy₀_mem, hy₀_min.symm⟩
  · exact absurd hne_act hne2

private lemma starStepTargets_active_iff {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] (C : StarClassifier K) (f : V → ℝ) (P : ℕ)
    (x : V) (st : QuantState V) :
    (∃ y₀ ∈ starStepTargets K C f P x st, st.prec y₀ ≤ P) ↔
      ∃ y ∈ closedStarVertices K x, C.isBad f st.val x y ∧ st.prec y ≤ P := by
  classical
  let badActive := (closedStarVertices K x).filter
    (fun z ↦ C.isBad f st.val x z ∧ st.prec z ≤ P)
  constructor
  · rintro ⟨y₀, hy₀, _⟩
    dsimp [starStepTargets] at hy₀
    split_ifs at hy₀ with hne
    · have hmem := Finset.mem_filter.mp (Finset.mem_filter.mp hy₀).1
      exact ⟨y₀, hmem.1, hmem.2⟩
    · simp at hy₀
  · rintro ⟨y, hy, hby, hp⟩
    have hne : badActive.Nonempty := ⟨y, Finset.mem_filter.mpr ⟨hy, hby, hp⟩⟩
    obtain ⟨y₀, hy₀, hmin⟩ := badActive.exists_mem_eq_inf' hne st.prec
    have hy₀' := Finset.mem_filter.mp hy₀
    refine ⟨y₀, ?_, hy₀'.2.2⟩
    dsimp [starStepTargets]
    split_ifs with hne2
    · exact Finset.mem_filter.mpr ⟨hy₀, hmin.symm⟩
    · exact absurd hne hne2

/-- Inner iterative star correction at vertex `x`: repeatedly increments precision and re-quantizes
the minimum-precision bad vertices in `St(x)` until no bad vertices with precision `≤ P` remain. -/
noncomputable def correctStar {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] (C : StarClassifier K)
    (L U f g : V → ℝ) (ξ : ℝ) (P : ℕ) (x : V) (st : QuantState V) : QuantState V := by
  classical
  exact if h : ∃ y ∈ closedStarVertices K x, C.isBad f st.val x y ∧ st.prec y ≤ P then
    correctStar K C L U f g ξ P x
      (updateVertices L U f g ξ P (starStepTargets K C f P x st) st)
  else
    st
termination_by starDeficit K P st x
decreasing_by
  obtain ⟨y₀, hy₀, hp₀⟩ := (starStepTargets_active_iff K C f P x st).mpr h
  exact starDeficit_updateVertices_lt K L U f g ξ P
    (starStepTargets K C f P x st) (starStepTargets_subset K C f P x st) st hy₀ hp₀

/-- Counts the number of inner star-refinement iterations executed by `correctStar` at `x`. -/
noncomputable def correctStarSteps {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] (C : StarClassifier K)
    (L U f g : V → ℝ) (ξ : ℝ) (P : ℕ) (x : V) (st : QuantState V) : ℕ := by
  classical
  exact if h : ∃ y ∈ closedStarVertices K x, C.isBad f st.val x y ∧ st.prec y ≤ P then
    1 + correctStarSteps K C L U f g ξ P x
      (updateVertices L U f g ξ P (starStepTargets K C f P x st) st)
  else
    0
termination_by starDeficit K P st x
decreasing_by
  obtain ⟨y₀, hy₀, hp₀⟩ := (starStepTargets_active_iff K C f P x st).mpr h
  exact starDeficit_updateVertices_lt K L U f g ξ P
    (starStepTargets K C f P x st) (starStepTargets_subset K C f P x st) st hy₀ hp₀

private lemma correctStar_properties {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] (C : StarClassifier K)
    (L U f g : V → ℝ) (ξ : ℝ) (P : ℕ) (x : V) (st : QuantState V) :
    let st' := correctStar K C L U f g ξ P x st
    (IsAdmissibleState L U f P st →
      IsAdmissibleState L U f P st' ∧ C.label f x = C.label st'.val x) ∧
    (∀ z, st.prec z ≤ st'.prec z) ∧
    (∀ z, st'.val z ≠ st.val z →
      z ∈ closedStarVertices K x ∧ st.prec z ≤ P ∧ st.prec z < st'.prec z) ∧
    totalDeficit P st' + correctStarSteps K C L U f g ξ P x st ≤ totalDeficit P st := by
  classical
  rw [correctStar.eq_1, correctStarSteps.eq_1]
  split_ifs with h
  · let T := starStepTargets K C f P x st
    let st₁ := updateVertices L U f g ξ P T st
    have ih := correctStar_properties K C L U f g ξ P x st₁
    obtain ⟨y₀, hy₀, hp₀⟩ := (starStepTargets_active_iff K C f P x st).mpr h
    have hdef_step : totalDeficit P st₁ + 1 ≤ totalDeficit P st :=
      totalDeficit_updateVertices_lt L U f g ξ P T st hy₀ hp₀
    have hsteps_le : totalDeficit P (correctStar K C L U f g ξ P x st₁) +
        (1 + correctStarSteps K C L U f g ξ P x st₁) ≤ totalDeficit P st := by
      have h1 : totalDeficit P (correctStar K C L U f g ξ P x st₁) +
          (1 + correctStarSteps K C L U f g ξ P x st₁) =
          (totalDeficit P (correctStar K C L U f g ξ P x st₁) +
            correctStarSteps K C L U f g ξ P x st₁) + 1 := by ring
      rw [h1]
      exact Nat.le_trans (Nat.add_le_add_right ih.2.2.2 1) hdef_step
    refine ⟨fun hadm ↦ ih.1 (isAdmissibleState_updateVertices g ξ T hadm),
      fun z ↦ le_trans (updateVertices_prec_ge L U f g ξ P T st z) (ih.2.1 z),
      fun z hne ↦ ?_,
      hsteps_le⟩
    by_cases hne1 : st₁.val z = st.val z
    · have hne2 : (correctStar K C L U f g ξ P x st₁).val z ≠ st₁.val z := hne1 ▸ hne
      obtain ⟨hz_star, hz_le, hz_lt⟩ := ih.2.2.1 z hne2
      have hge0 := updateVertices_prec_ge L U f g ξ P T st z
      exact ⟨hz_star, le_trans hge0 hz_le, lt_of_le_of_lt hge0 hz_lt⟩
    · obtain ⟨hzT, hz_le, hz_lt⟩ := updateVertices_prec_lt_of_val_ne L U f g ξ P T st hne1
      exact ⟨starStepTargets_subset K C f P x st hzT, hz_le,
        lt_of_lt_of_le hz_lt (ih.2.1 z)⟩
  · refine ⟨fun hadm ↦ ⟨hadm, (C.correctlyClassified_iff f st.val x).mp fun y hy hby ↦ ?_⟩,
      fun _ ↦ le_rfl, fun _ hne ↦ False.elim (hne rfl), by simp⟩
    obtain ⟨y₀, hy₀, hp₀⟩ := starStepTargets_nonempty_of_bad K C x hadm ⟨y, hy, hby⟩
    exact h ((starStepTargets_active_iff K C f P x st).mp ⟨y₀, hy₀, hp₀⟩)
termination_by starDeficit K P st x
decreasing_by
  obtain ⟨y₀, hy₀, hp₀⟩ := (starStepTargets_active_iff K C f P x st).mpr h
  exact starDeficit_updateVertices_lt K L U f g ξ P
    (starStepTargets K C f P x st) (starStepTargets_subset K C f P x st) st hy₀ hp₀

/-- **Lemma 2 (`lemma:pipeline-point-correction`)**: Assuming `C` is nondegenerate, iterative star
correction at `x` terminates from any admissible state, preserves admissibility, and leaves `x`
correctly classified (`C.label f x = C.label st'.val x`). -/
theorem correctStar_spec {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] (C : StarClassifier K)
    (L U f g : V → ℝ) (ξ : ℝ) (P : ℕ) (x : V) {st : QuantState V}
    (hadm : IsAdmissibleState L U f P st) :
    let st' := correctStar K C L U f g ξ P x st
    IsAdmissibleState L U f P st' ∧ C.label f x = C.label st'.val x :=
  (correctStar_properties K C L U f g ξ P x st).1 hadm

/-- Executes one pass of star correction over a list of dirty vertices, returning the updated
state, the set of vertices whose values changed, and the total inner iterations executed. -/
noncomputable def correctPassList {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] (C : StarClassifier K)
    (L U f g : V → ℝ) (ξ : ℝ) (P : ℕ) :
    List V → QuantState V → Finset V → ℕ → QuantState V × Finset V × ℕ
  | [], st, updated, steps => (st, updated, steps)
  | x :: xs, st, updated, steps =>
    let st' := correctStar K C L U f g ξ P x st
    let newlyUpdated := (closedStarVertices K x).filter (fun z ↦ st'.val z ≠ st.val z)
    let k := correctStarSteps K C L U f g ξ P x st
    correctPassList K C L U f g ξ P xs st' (updated ∪ newlyUpdated) (steps + k)

/-- Executes one pass of star correction over a dirty vertex set `D`, returning `(st', updated)`. -/
noncomputable def correctPass {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] (C : StarClassifier K)
    (L U f g : V → ℝ) (ξ : ℝ) (P : ℕ) (D : Finset V) (st : QuantState V) :
    QuantState V × Finset V :=
  let res := correctPassList K C L U f g ξ P D.toList st ∅ 0
  (res.1, res.2.1)

/-- Number of inner star-refinement steps executed during `correctPass`. -/
noncomputable def correctPassSteps {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] (C : StarClassifier K)
    (L U f g : V → ℝ) (ξ : ℝ) (P : ℕ) (D : Finset V) (st : QuantState V) : ℕ :=
  (correctPassList K C L U f g ξ P D.toList st ∅ 0).2.2

private lemma label_eq_of_star_congr {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] (C : StarClassifier K) {f f₁ f₂ : V → ℝ} {x : V}
    (hcongr : ∀ z ∈ closedStarVertices K x, f₁ z = f₂ z) :
    C.label f x = C.label f₁ x ↔ C.label f x = C.label f₂ x := by
  rw [← C.correctlyClassified_iff f f₁ x, ← C.correctlyClassified_iff f f₂ x]
  exact forall₂_congr fun y hy ↦ not_congr (C.isBad_congr f f₁ f₂ x hcongr y hy)

private lemma correctPassList_properties {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] (C : StarClassifier K)
    (L U f g : V → ℝ) (ξ : ℝ) (P : ℕ)
    (xs : List V) (st : QuantState V) (updated : Finset V) (steps : ℕ) :
    let res := correctPassList K C L U f g ξ P xs st updated steps
    (IsAdmissibleState L U f P st → IsAdmissibleState L U f P res.1) ∧
    (∀ z, st.prec z ≤ res.1.prec z) ∧
    updated ⊆ res.2.1 ∧
    (∀ z, res.1.val z ≠ st.val z → z ∈ res.2.1) ∧
    (∀ z ∈ res.2.1, z ∈ updated ∨ (st.prec z ≤ P ∧ st.prec z < res.1.prec z)) ∧
    totalDeficit P res.1 + res.2.2 ≤ totalDeficit P st + steps ∧
    (∀ x : V, (∀ z ∈ closedStarVertices K x, z ∉ res.2.1) →
      IsAdmissibleState L U f P st →
      (x ∈ xs ∨ C.label f x = C.label st.val x) →
      C.label f x = C.label res.1.val x) := by
  induction xs generalizing st updated steps with
  | nil =>
    refine ⟨fun h ↦ h, fun _ ↦ le_rfl, Finset.Subset.rfl,
      fun _ hne ↦ False.elim (hne rfl), fun _ hz ↦ Or.inl hz, le_rfl, fun x _ _ hx ↦ ?_⟩
    rcases hx with hx | hx
    · simp at hx
    · exact hx
  | cons a xs ih =>
    dsimp [correctPassList]
    let st₁ := correctStar K C L U f g ξ P a st
    let newlyUpdated := (closedStarVertices K a).filter (fun z ↦ st₁.val z ≠ st.val z)
    let k := correctStarSteps K C L U f g ξ P a st
    have hp1 := correctStar_properties K C L U f g ξ P a st
    obtain ⟨hp2_adm, hp2_prec, hp2_sub, hp2_ne, hp2_upd, hp2_steps, hp2_lbl⟩ :=
      ih st₁ (updated ∪ newlyUpdated) (steps + k)
    have hadm_fn : IsAdmissibleState L U f P st →
        IsAdmissibleState L U f P
          (correctPassList K C L U f g ξ P xs st₁ (updated ∪ newlyUpdated) (steps + k)).1 :=
      fun hadm ↦ hp2_adm (hp1.1 hadm).1
    have hprec_fn : ∀ z, st.prec z ≤
        (correctPassList K C L U f g ξ P xs st₁ (updated ∪ newlyUpdated) (steps + k)).1.prec z :=
      fun z ↦ le_trans (hp1.2.1 z) (hp2_prec z)
    have hsub_fn : updated ⊆
        (correctPassList K C L U f g ξ P xs st₁ (updated ∪ newlyUpdated) (steps + k)).2.1 :=
      Finset.Subset.trans Finset.subset_union_left hp2_sub
    have hsteps_fn : totalDeficit P
        (correctPassList K C L U f g ξ P xs st₁ (updated ∪ newlyUpdated) (steps + k)).1 +
        (correctPassList K C L U f g ξ P xs st₁ (updated ∪ newlyUpdated) (steps + k)).2.2 ≤
        totalDeficit P st + steps := by
      have h1 : totalDeficit P st₁ + k ≤ totalDeficit P st := hp1.2.2.2
      omega
    refine ⟨hadm_fn, hprec_fn, hsub_fn, fun z hne ↦ ?_, fun z hz ↦ ?_, hsteps_fn,
      fun x hnot hadm hx ↦ ?_⟩
    · by_cases hne1 : st₁.val z = st.val z
      · exact hp2_ne z (hne1 ▸ hne)
      · have hz_star := (hp1.2.2.1 z hne1).1
        have hz_new : z ∈ newlyUpdated := Finset.mem_filter.mpr ⟨hz_star, hne1⟩
        exact hp2_sub (Finset.mem_union_right updated hz_new)
    · rcases hp2_upd z hz with hz_u | ⟨hz_le, hz_lt⟩
      · rcases Finset.mem_union.mp hz_u with hz0 | hz_new
        · exact Or.inl hz0
        · have hne1 : st₁.val z ≠ st.val z := (Finset.mem_filter.mp hz_new).2
          obtain ⟨_, hz_le0, hz_lt0⟩ := hp1.2.2.1 z hne1
          exact Or.inr ⟨hz_le0, lt_of_lt_of_le hz_lt0 (hp2_prec z)⟩
      · have hle0 := hp1.2.1 z
        exact Or.inr ⟨le_trans hle0 hz_le, lt_of_le_of_lt hle0 hz_lt⟩
    · have hnot1 : ∀ z ∈ closedStarVertices K x, st₁.val z = st.val z := by
        intro z hz
        by_contra hne1
        have hz_a : z ∈ closedStarVertices K a := (hp1.2.2.1 z hne1).1
        have hz_new : z ∈ newlyUpdated := Finset.mem_filter.mpr ⟨hz_a, hne1⟩
        exact hnot z hz (hp2_sub (Finset.mem_union_right updated hz_new))
      have hnot2 : ∀ z ∈ closedStarVertices K x,
          (correctPassList K C L U f g ξ P xs st₁ (updated ∪ newlyUpdated) (steps + k)).1.val z =
            st₁.val z := by
        intro z hz
        by_contra hne2
        exact hnot z hz (hp2_ne z hne2)
      have hadm1 : IsAdmissibleState L U f P st₁ := (hp1.1 hadm).1
      rcases hx with hx_mem | hx_lbl
      · rcases List.mem_cons.mp hx_mem with rfl | hx_tail
        · exact (label_eq_of_star_congr K C (f := f) hnot2).mpr (hp1.1 hadm).2
        · exact hp2_lbl x hnot hadm1 (Or.inl hx_tail)
      · have hlbl1 : C.label f x = C.label st₁.val x :=
          (label_eq_of_star_congr K C (f := f) hnot1).mpr hx_lbl
        exact hp2_lbl x hnot hadm1 (Or.inr hlbl1)

/-- **Lemma 3 (`lemma:pipeline-all-dirty`)**: Assuming `C` is nondegenerate, if every incorrectly
classified vertex belongs to `D` at the start of a pass, then after `correctPass` every
incorrectly classified vertex belongs to `nextDirtySet K updated`, and admissibility holds. -/
theorem correctPass_dirty_invariant {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] (C : StarClassifier K)
    {L U f : V → ℝ} (g : V → ℝ) (ξ : ℝ) {P : ℕ}
    {D : Finset V} {st : QuantState V}
    (hadm : IsAdmissibleState L U f P st)
    (hdirty : ∀ x : V, C.label f x ≠ C.label st.val x → x ∈ D) :
    let res := correctPass K C L U f g ξ P D st
    IsAdmissibleState L U f P res.1 ∧
    (∀ x : V, C.label f x ≠ C.label res.1.val x → x ∈ nextDirtySet K res.2) := by
  dsimp only [correctPass]
  obtain ⟨hp_adm, _, _, hp_ne, _, _, hp_lbl⟩ :=
    correctPassList_properties K C L U f g ξ P D.toList st ∅ 0
  refine ⟨hp_adm hadm, fun x hne ↦ ?_⟩
  by_contra hx
  have hnot : ∀ z ∈ closedStarVertices K x,
      z ∉ (correctPassList K C L U f g ξ P D.toList st ∅ 0).2.1 := by
    intro z hz hzu
    exact hx (Finset.mem_biUnion.mpr ⟨z, hzu, (closedStarVertices_symm K).mp hz⟩)
  have hpre : x ∈ D.toList ∨ C.label f x = C.label st.val x := by
    by_cases heq : C.label f x = C.label st.val x
    · exact Or.inr heq
    · exact Or.inl (Finset.mem_toList.mpr (hdirty x heq))
  exact hne (hp_lbl x hnot hadm hpre)

private lemma totalDeficit_pass_le_and_lt {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] (C : StarClassifier K)
    {L U f : V → ℝ} (g : V → ℝ) (ξ : ℝ) {P : ℕ}
    {D : Finset V} {st : QuantState V} (hadm : IsAdmissibleState L U f P st) :
    totalDeficit P (correctPass K C L U f g ξ P D st).1 +
        correctPassSteps K C L U f g ξ P D st ≤ totalDeficit P st ∧
      (∀ z ∈ (correctPass K C L U f g ξ P D st).2,
        precDeficit P (correctPass K C L U f g ξ P D st).1 z + 1 ≤ precDeficit P st z) ∧
      totalDeficit P (correctPass K C L U f g ξ P D st).1 +
        (correctPass K C L U f g ξ P D st).2.card ≤ totalDeficit P st := by
  dsimp only [correctPass, correctPassSteps]
  obtain ⟨hp_adm, hp_prec, _, _, hp_upd, hp_steps, _⟩ :=
    correctPassList_properties K C L U f g ξ P D.toList st ∅ 0
  have hadm' := hp_adm hadm
  have hdrop : ∀ z ∈ (correctPassList K C L U f g ξ P D.toList st ∅ 0).2.1,
      precDeficit P (correctPassList K C L U f g ξ P D.toList st ∅ 0).1 z + 1 ≤
        precDeficit P st z := by
    intro z hz
    rcases hp_upd z hz with hz_empty | ⟨hz_le, hz_lt⟩
    · simp at hz_empty
    · simp only [precDeficit]
      have hle' := hadm'.2.1 z
      omega
  have hcard : totalDeficit P (correctPassList K C L U f g ξ P D.toList st ∅ 0).1 +
      (correctPassList K C L U f g ξ P D.toList st ∅ 0).2.1.card ≤ totalDeficit P st := by
    let upd := (correctPassList K C L U f g ξ P D.toList st ∅ 0).2.1
    let st1 := (correctPassList K C L U f g ξ P D.toList st ∅ 0).1
    have hle_all : ∀ z : V, precDeficit P st1 z ≤ precDeficit P st z := by
      intro z
      dsimp only [st1, precDeficit]
      have h1 := hp_prec z
      omega
    have hsplit_res : totalDeficit P st1 =
        (∑ z ∈ upd, precDeficit P st1 z) +
          ∑ z ∈ Finset.univ.filter (fun w ↦ w ∉ upd), precDeficit P st1 z := by
      simpa [totalDeficit] using
        (Finset.sum_filter_add_sum_filter_not Finset.univ (fun w ↦ w ∈ upd)
          (precDeficit P st1)).symm
    have hsplit_st : totalDeficit P st =
        (∑ z ∈ upd, precDeficit P st z) +
          ∑ z ∈ Finset.univ.filter (fun w ↦ w ∉ upd), precDeficit P st z := by
      simpa [totalDeficit] using
        (Finset.sum_filter_add_sum_filter_not Finset.univ (fun w ↦ w ∈ upd)
          (precDeficit P st)).symm
    have hsum1 : (∑ z ∈ upd, precDeficit P st1 z) + upd.card ≤
        ∑ z ∈ upd, precDeficit P st z := by
      calc
        (∑ z ∈ upd, precDeficit P st1 z) + upd.card
          = ∑ z ∈ upd, (precDeficit P st1 z + 1) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ z ∈ upd, precDeficit P st z := Finset.sum_le_sum hdrop
    have hsum2 : ∑ z ∈ Finset.univ.filter (fun w ↦ w ∉ upd), precDeficit P st1 z ≤
        ∑ z ∈ Finset.univ.filter (fun w ↦ w ∉ upd), precDeficit P st z :=
      Finset.sum_le_sum fun z _ ↦ hle_all z
    calc
      totalDeficit P st1 + upd.card
        = ((∑ z ∈ upd, precDeficit P st1 z) + upd.card) +
            ∑ z ∈ Finset.univ.filter (fun w ↦ w ∉ upd), precDeficit P st1 z := by
            rw [hsplit_res]; ring
      _ ≤ (∑ z ∈ upd, precDeficit P st z) +
            ∑ z ∈ Finset.univ.filter (fun w ↦ w ∉ upd), precDeficit P st z :=
            Nat.add_le_add hsum1 hsum2
      _ = totalDeficit P st := hsplit_st.symm
  exact ⟨by simpa using hp_steps, hdrop, hcard⟩

private lemma totalDeficit_pass_strict_lt {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] (C : StarClassifier K)
    (L U f g : V → ℝ) (ξ : ℝ) (P : ℕ) (D : Finset V) (st : QuantState V)
    (hne : (correctPass K C L U f g ξ P D st).2.Nonempty) :
    totalDeficit P (correctPass K C L U f g ξ P D st).1 < totalDeficit P st := by
  dsimp only [correctPass] at hne ⊢
  obtain ⟨_, hp_prec, _, _, hp_upd, _, _⟩ :=
    correctPassList_properties K C L U f g ξ P D.toList st ∅ 0
  obtain ⟨z₀, hz₀⟩ := hne
  rcases hp_upd z₀ hz₀ with hz_empty | ⟨hz_le, hz_lt⟩
  · simp at hz_empty
  · refine Finset.sum_lt_sum (fun z _ ↦ ?_) ⟨z₀, Finset.mem_univ z₀, ?_⟩
    · simp only [precDeficit]
      have h1 := hp_prec z
      omega
    · simp only [precDeficit]
      omega

/-- Runs iterative star correction passes until the dirty set becomes empty, tracking
`(finalState, passCount, totalStarVisits, totalInnerSteps)`. -/
noncomputable def starCorrectionRun {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] (C : StarClassifier K)
    (L U f g : V → ℝ) (ξ : ℝ) (P : ℕ) (D : Finset V) (st : QuantState V)
    (passes visits steps : ℕ) : QuantState V × ℕ × ℕ × ℕ :=
  if D.Nonempty then
    let res := correctPass K C L U f g ξ P D st
    let D' := nextDirtySet K res.2
    starCorrectionRun K C L U f g ξ P D' res.1 (passes + 1) (visits + D.card)
      (steps + correctPassSteps K C L U f g ξ P D st)
  else
    (st, passes, visits, steps)
termination_by 2 * totalDeficit P st + (if D.Nonempty then 1 else 0)
decreasing_by
  by_cases hne : (correctPass K C L U f g ξ P D st).2.Nonempty
  · have hlt := totalDeficit_pass_strict_lt K C L U f g ξ P D st hne
    split_ifs <;> omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hD' : ¬ (nextDirtySet K (correctPass K C L U f g ξ P D st).2).Nonempty := by
      simp [nextDirtySet, hne]
    have hp := (correctPassList_properties K C L U f g ξ P D.toList st ∅ 0).2.2.2.2.2.1
    change totalDeficit P (correctPass K C L U f g ξ P D st).1 +
      correctPassSteps K C L U f g ξ P D st ≤ totalDeficit P st + 0 at hp
    split_ifs; omega

private lemma starCorrectionRun_decreases {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] (C : StarClassifier K) (L U f g : V → ℝ) (ξ : ℝ) (P : ℕ)
    (D : Finset V) (st : QuantState V) (hD : D.Nonempty) :
    2 * totalDeficit P (correctPass K C L U f g ξ P D st).1 +
        (if (nextDirtySet K (correctPass K C L U f g ξ P D st).2).Nonempty then 1 else 0) <
      2 * totalDeficit P st + (if D.Nonempty then 1 else 0) := by
  by_cases hne : (correctPass K C L U f g ξ P D st).2.Nonempty
  · have hlt := totalDeficit_pass_strict_lt K C L U f g ξ P D st hne
    split_ifs <;> omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hD' : ¬ (nextDirtySet K (correctPass K C L U f g ξ P D st).2).Nonempty := by
      simp [nextDirtySet, hne]
    have hp := (correctPassList_properties K C L U f g ξ P D.toList st ∅ 0).2.2.2.2.2.1
    change totalDeficit P (correctPass K C L U f g ξ P D st).1 +
      correctPassSteps K C L U f g ξ P D st ≤ totalDeficit P st + 0 at hp
    split_ifs; omega

private lemma starCorrectionRun_spec {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] (C : StarClassifier K)
    {L U f : V → ℝ} (g : V → ℝ) (ξ : ℝ) {P : ℕ}
    (D : Finset V) (st : QuantState V) (passes visits steps : ℕ)
    (hadm : IsAdmissibleState L U f P st)
    (hdirty : ∀ x : V, C.label f x ≠ C.label st.val x → x ∈ D) :
    let out := starCorrectionRun K C L U f g ξ P D st passes visits steps
    IsAdmissibleState L U f P out.1 ∧
    (∀ x : V, C.label f x = C.label out.1.val x) ∧
    (∀ z, st.prec z ≤ out.1.prec z) ∧
    out.2.1 ≤ passes + totalDeficit P st + (if D.Nonempty then 1 else 0) ∧
    out.2.2.1 ≤ visits + D.card + totalDeficit P st * maxStarSize K ∧
    out.2.2.2 ≤ steps + totalDeficit P st := by
  rw [starCorrectionRun.eq_1]
  split_ifs with hD
  · have hinv := correctPass_dirty_invariant K C g ξ hadm hdirty
    have hdef := totalDeficit_pass_le_and_lt K C g ξ (D := D) hadm
    have hprec_pass := (correctPassList_properties K C L U f g ξ P D.toList st ∅ 0).2.1
    have ih := starCorrectionRun_spec K C g ξ
      (nextDirtySet K (correctPass K C L U f g ξ P D st).2)
      (correctPass K C L U f g ξ P D st).1 (passes + 1) (visits + D.card)
      (steps + correctPassSteps K C L U f g ξ P D st) hinv.1 hinv.2
    have hD'card : (nextDirtySet K (correctPass K C L U f g ξ P D st).2).card ≤
        (correctPass K C L U f g ξ P D st).2.card * maxStarSize K :=
      card_nextDirtySet_le K (correctPass K C L U f g ξ P D st).2
    have hp_bound : (starCorrectionRun K C L U f g ξ P
        (nextDirtySet K (correctPass K C L U f g ξ P D st).2)
        (correctPass K C L U f g ξ P D st).1 (passes + 1) (visits + D.card)
        (steps + correctPassSteps K C L U f g ξ P D st)).2.1 ≤
        passes + totalDeficit P st + 1 := by
      by_cases hne : (correctPass K C L U f g ξ P D st).2.Nonempty
      · have hlt := totalDeficit_pass_strict_lt K C L U f g ξ P D st hne
        split_ifs at ih <;> omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hD'empty : ¬ (nextDirtySet K (correctPass K C L U f g ξ P D st).2).Nonempty := by
          simp [nextDirtySet, hne]
        have hle_def : totalDeficit P (correctPass K C L U f g ξ P D st).1 ≤ totalDeficit P st := by
          omega
        split_ifs at ih; omega
    have hv_bound : (starCorrectionRun K C L U f g ξ P
        (nextDirtySet K (correctPass K C L U f g ξ P D st).2)
        (correctPass K C L U f g ξ P D st).1 (passes + 1) (visits + D.card)
        (steps + correctPassSteps K C L U f g ξ P D st)).2.2.1 ≤
        visits + D.card + totalDeficit P st * maxStarSize K := by
      have hmul : (totalDeficit P (correctPass K C L U f g ξ P D st).1 +
          (correctPass K C L U f g ξ P D st).2.card) * maxStarSize K ≤
          totalDeficit P st * maxStarSize K :=
        Nat.mul_le_mul_right (maxStarSize K) hdef.2.2
      rw [Nat.add_mul] at hmul
      omega
    have hs_bound : (starCorrectionRun K C L U f g ξ P
        (nextDirtySet K (correctPass K C L U f g ξ P D st).2)
        (correctPass K C L U f g ξ P D st).1 (passes + 1) (visits + D.card)
        (steps + correctPassSteps K C L U f g ξ P D st)).2.2.2 ≤
        steps + totalDeficit P st := by
      have h1 : totalDeficit P (correctPass K C L U f g ξ P D st).1 +
          correctPassSteps K C L U f g ξ P D st ≤ totalDeficit P st := hdef.1
      omega
    exact ⟨ih.1, ih.2.1, fun z ↦ le_trans (hprec_pass z) (ih.2.2.1 z),
      hp_bound, hv_bound, hs_bound⟩
  · refine ⟨hadm, fun x ↦ ?_, fun _ ↦ le_rfl, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
    by_contra hne
    exact hD ⟨x, hdirty x hne⟩
termination_by 2 * totalDeficit P st + (if D.Nonempty then 1 else 0)
decreasing_by exact starCorrectionRun_decreases K C L U f g ξ P D st hD

/-- Full FeatureZ compression pipeline state: initializes with logarithmic-scaling quantization
and runs iterative star correction from all vertices dirty (`D₀ = Finset.univ`). -/
noncomputable def featureZPipeline {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] (C : StarClassifier K)
    (L U f g : V → ℝ) (ξ : ℝ) (P : ℕ) : QuantState V :=
  (starCorrectionRun K C L U f g ξ P Finset.univ (initQuantState L U f g ξ P) 0 0 0).1

/-- Total outer passes executed by `featureZPipeline`. -/
noncomputable def featureZPasses {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] (C : StarClassifier K)
    (L U f g : V → ℝ) (ξ : ℝ) (P : ℕ) : ℕ :=
  (starCorrectionRun K C L U f g ξ P Finset.univ (initQuantState L U f g ξ P) 0 0 0).2.1

/-- Total star visits executed across all passes of `featureZPipeline`. -/
noncomputable def featureZStarVisits {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] (C : StarClassifier K)
    (L U f g : V → ℝ) (ξ : ℝ) (P : ℕ) : ℕ :=
  (starCorrectionRun K C L U f g ξ P Finset.univ (initQuantState L U f g ξ P) 0 0 0).2.2.1

/-- Total inner star-refinement iterations executed across all passes of `featureZPipeline`. -/
noncomputable def featureZInnerSteps {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] (C : StarClassifier K)
    (L U f g : V → ℝ) (ξ : ℝ) (P : ℕ) : ℕ :=
  (starCorrectionRun K C L U f g ξ P Finset.univ (initQuantState L U f g ξ P) 0 0 0).2.2.2

/-- **Lemma 4 (`lemma:pipeline-finite-passes`)**: Iterative star correction terminates in at most
`|V| * (P + 1) + 1` passes. -/
theorem starCorrection_passes_le {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] (C : StarClassifier K)
    (L U f g : V → ℝ) (ξ : ℝ) (P : ℕ) :
    featureZPasses K C L U f g ξ P ≤ Fintype.card V * (P + 1) + 1 := by
  have hspec := starCorrectionRun_spec K C g ξ Finset.univ
    (initQuantState L U f g ξ P) 0 0 0 (isAdmissibleState_initQuantState L U f g ξ P)
    fun x _ ↦ Finset.mem_univ x
  have hdef := totalDeficit_le_card_mul_succ P (initQuantState L U f g ξ P)
  have hif : (if (Finset.univ : Finset V).Nonempty then 1 else 0) ≤ 1 := by
    split_ifs <;> omega
  dsimp [featureZPasses]
  omega

/-- **Theorem 1 (Main Pipeline Correctness)**: If `C` is nondegenerate, `featureZPipeline`
terminates with an admissible state in which every vertex `x` is both in-bounds (`IsInBounds L U f
f' x`) and correctly classified (`C.label f x = C.label f' x`); moreover, when `0 ≤ ξ` and `f x - ξ
≤ L x` and `U x ≤ f x + ξ`, `f'` satisfies the global pointwise error bound `|f' x - f x| ≤ ξ`
(and `|plExtension K f' p - plExtension K f p| ≤ ξ` on `Realization K`). -/
theorem featureZPipeline_spec {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] (C : StarClassifier K)
    {L U f : V → ℝ} (g : V → ℝ) {ξ : ℝ} (P : ℕ) (hξ : 0 ≤ ξ)
    (hL : ∀ x, f x - ξ ≤ L x) (hU : ∀ x, U x ≤ f x + ξ) :
    let st := featureZPipeline K C L U f g ξ P
    IsAdmissibleState L U f P st ∧
    (∀ x : V, IsInBounds L U f st.val x) ∧
    (∀ x : V, C.label f x = C.label st.val x) ∧
    (∀ x : V, |st.val x - f x| ≤ ξ) ∧
    (∀ p : Realization K, |plExtension K st.val p - plExtension K f p| ≤ ξ) := by
  have hspec := starCorrectionRun_spec K C g ξ Finset.univ
    (initQuantState L U f g ξ P) 0 0 0 (isAdmissibleState_initQuantState L U f g ξ P)
    fun x _ ↦ Finset.mem_univ x
  refine ⟨hspec.1, hspec.1.1, hspec.2.1, fun x ↦ ?_, ?_⟩
  · exact abs_sub_le_of_isInBounds hξ (hL x) (hU x) (hspec.1.1 x)
  · rw [abs_plExtension_sub_le_iff]
    exact fun x ↦ abs_sub_le_of_isInBounds hξ (hL x) (hU x) (hspec.1.1 x)

/-- Total number of precision increments across all vertices is at most `|V| * (P + 1)`
(Section 5.3). -/
theorem totalPrecisionIncrements_le {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] (C : StarClassifier K)
    (L U f g : V → ℝ) (ξ : ℝ) (P : ℕ) :
    ∑ x : V, ((featureZPipeline K C L U f g ξ P).prec x -
      (initQuantState L U f g ξ P).prec x) ≤ Fintype.card V * (P + 1) := by
  have hspec := starCorrectionRun_spec K C g ξ Finset.univ
    (initQuantState L U f g ξ P) 0 0 0 (isAdmissibleState_initQuantState L U f g ξ P)
    fun x _ ↦ Finset.mem_univ x
  calc
    ∑ x : V, ((featureZPipeline K C L U f g ξ P).prec x - (initQuantState L U f g ξ P).prec x)
      ≤ ∑ x : V, (P + 1 - (initQuantState L U f g ξ P).prec x) :=
        Finset.sum_le_sum fun x _ ↦ Nat.sub_le_sub_right (hspec.1.2.1 x) _
    _ = totalDeficit P (initQuantState L U f g ξ P) := rfl
    _ ≤ Fintype.card V * (P + 1) := totalDeficit_le_card_mul_succ P _

/-- Total star visits across all passes of star correction is at most
`|V| + |V| * (P + 1) * maxStarSize K` (Section 5.3). -/
theorem totalStarVisits_le {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] (C : StarClassifier K)
    (L U f g : V → ℝ) (ξ : ℝ) (P : ℕ) :
    featureZStarVisits K C L U f g ξ P ≤
      Fintype.card V + Fintype.card V * (P + 1) * maxStarSize K := by
  have hspec := starCorrectionRun_spec K C g ξ Finset.univ
    (initQuantState L U f g ξ P) 0 0 0 (isAdmissibleState_initQuantState L U f g ξ P)
    fun x _ ↦ Finset.mem_univ x
  have hmul : totalDeficit P (initQuantState L U f g ξ P) * maxStarSize K ≤
      Fintype.card V * (P + 1) * maxStarSize K :=
    Nat.mul_le_mul_right (maxStarSize K) (totalDeficit_le_card_mul_succ P _)
  dsimp [featureZStarVisits]
  rw [Finset.card_univ] at hspec
  omega

/-- Total inner refinement iterations across all passes of star correction is at most
`|V| * (P + 1)` (Section 5.3). -/
theorem totalInnerIterations_le {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] (C : StarClassifier K)
    (L U f g : V → ℝ) (ξ : ℝ) (P : ℕ) :
    featureZInnerSteps K C L U f g ξ P ≤ Fintype.card V * (P + 1) := by
  have hspec := starCorrectionRun_spec K C g ξ Finset.univ
    (initQuantState L U f g ξ P) 0 0 0 (isAdmissibleState_initQuantState L U f g ξ P)
    fun x _ ↦ Finset.mem_univ x
  have hdef := totalDeficit_le_card_mul_succ P (initQuantState L U f g ξ P)
  dsimp [featureZInnerSteps]
  omega

/-- Combined star-loop work (`featureZStarVisits + featureZInnerSteps`) is at most
`|V| * (maxStarSize K + 2) * (P + 1)` (Section 5.3). -/
theorem totalStarWork_le {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] (C : StarClassifier K)
    (L U f g : V → ℝ) (ξ : ℝ) (P : ℕ) :
    featureZStarVisits K C L U f g ξ P + featureZInnerSteps K C L U f g ξ P ≤
      Fintype.card V * (maxStarSize K + 2) * (P + 1) := by
  have hv := totalStarVisits_le K C L U f g ξ P
  have hs := totalInnerIterations_le K C L U f g ξ P
  have hcard : Fintype.card V ≤ Fintype.card V * (P + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos P)
  calc
    featureZStarVisits K C L U f g ξ P + featureZInnerSteps K C L U f g ξ P
      ≤ (Fintype.card V + Fintype.card V * (P + 1) * maxStarSize K) +
          Fintype.card V * (P + 1) := Nat.add_le_add hv hs
    _ ≤ Fintype.card V * (P + 1) + Fintype.card V * (P + 1) * maxStarSize K +
          Fintype.card V * (P + 1) := by omega
    _ = Fintype.card V * (maxStarSize K + 2) * (P + 1) := by ring

private lemma correctStar_eq_of_not_bad {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] (C : StarClassifier K)
    {L U f : V → ℝ} (g : V → ℝ) (ξ : ℝ) {P : ℕ} (y₀ : V)
    (hnb : ∀ f' : V → ℝ, (∀ z : V, IsInBounds L U f f' z) →
      ∀ x ∈ closedStarVertices K y₀, ¬ C.isBad f f' x y₀)
    (x : V) {st : QuantState V} (hadm : IsAdmissibleState L U f P st) :
    (correctStar K C L U f g ξ P x st).val y₀ = st.val y₀ ∧
      (correctStar K C L U f g ξ P x st).prec y₀ = st.prec y₀ := by
  classical
  rw [correctStar.eq_1]
  split_ifs with h
  · let T := starStepTargets K C f P x st
    let st₁ := updateVertices L U f g ξ P T st
    have hy₀ : y₀ ∉ T := by
      intro hyT
      have hy_star : y₀ ∈ closedStarVertices K x := starStepTargets_subset K C f P x st hyT
      have hx_star : x ∈ closedStarVertices K y₀ := (closedStarVertices_symm K).mp hy_star
      have hy_bad : C.isBad f st.val x y₀ := by
        dsimp only [T, starStepTargets] at hyT
        split_ifs at hyT with hne
        · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hyT).1).2.1
        · simp at hyT
      exact hnb st.val hadm.1 x hx_star hy_bad
    have hst1 : st₁.val y₀ = st.val y₀ ∧ st₁.prec y₀ = st.prec y₀ := by
      dsimp only [st₁, updateVertices]
      simp [hy₀]
    have ih := correctStar_eq_of_not_bad K C g ξ y₀ hnb x
      (isAdmissibleState_updateVertices g ξ T hadm)
    exact ⟨ih.1.trans hst1.1, ih.2.trans hst1.2⟩
  · exact ⟨rfl, rfl⟩
termination_by starDeficit K P st x
decreasing_by
  obtain ⟨y₁, hy₁, hp₁⟩ := (starStepTargets_active_iff K C f P x st).mpr h
  exact starDeficit_updateVertices_lt K L U f g ξ P
    (starStepTargets K C f P x st) (starStepTargets_subset K C f P x st) st hy₁ hp₁

private lemma correctPassList_eq_of_not_bad {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] (C : StarClassifier K)
    {L U f : V → ℝ} (g : V → ℝ) (ξ : ℝ) {P : ℕ} (y₀ : V)
    (hnb : ∀ f' : V → ℝ, (∀ z : V, IsInBounds L U f f' z) →
      ∀ x ∈ closedStarVertices K y₀, ¬ C.isBad f f' x y₀)
    (xs : List V) {st : QuantState V} (updated : Finset V) (steps : ℕ)
    (hadm : IsAdmissibleState L U f P st) :
    (correctPassList K C L U f g ξ P xs st updated steps).1.val y₀ = st.val y₀ ∧
      (correctPassList K C L U f g ξ P xs st updated steps).1.prec y₀ = st.prec y₀ := by
  induction xs generalizing st updated steps with
  | nil => exact ⟨rfl, rfl⟩
  | cons a xs ih =>
    dsimp [correctPassList]
    have hcs := correctStar_eq_of_not_bad K C g ξ y₀ hnb a hadm
    have hadm1 : IsAdmissibleState L U f P (correctStar K C L U f g ξ P a st) :=
      (correctStar_spec K C L U f g ξ P a hadm).1
    exact ⟨(ih _ _ hadm1).1.trans hcs.1, (ih _ _ hadm1).2.trans hcs.2⟩

private lemma starCorrectionRun_eq_of_not_bad {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] (C : StarClassifier K)
    {L U f : V → ℝ} (g : V → ℝ) (ξ : ℝ) {P : ℕ} (y₀ : V)
    (hnb : ∀ f' : V → ℝ, (∀ z : V, IsInBounds L U f f' z) →
      ∀ x ∈ closedStarVertices K y₀, ¬ C.isBad f f' x y₀)
    (D : Finset V) {st : QuantState V} (passes visits steps : ℕ)
    (hadm : IsAdmissibleState L U f P st) :
    (starCorrectionRun K C L U f g ξ P D st passes visits steps).1.val y₀ = st.val y₀ ∧
      (starCorrectionRun K C L U f g ξ P D st passes visits steps).1.prec y₀ = st.prec y₀ := by
  rw [starCorrectionRun.eq_1]
  split_ifs with hD
  · have hcp := correctPassList_eq_of_not_bad K C g ξ y₀ hnb D.toList ∅ 0 hadm
    have hadm1 : IsAdmissibleState L U f P (correctPass K C L U f g ξ P D st).1 :=
      (correctPassList_properties K C L U f g ξ P D.toList st ∅ 0).1 hadm
    have ih := starCorrectionRun_eq_of_not_bad K C g ξ y₀ hnb
      (nextDirtySet K (correctPass K C L U f g ξ P D st).2)
      (passes + 1) (visits + D.card) (steps + correctPassSteps K C L U f g ξ P D st) hadm1
    exact ⟨ih.1.trans hcp.1, ih.2.trans hcp.2⟩
  · exact ⟨rfl, rfl⟩
termination_by 2 * totalDeficit P st + (if D.Nonempty then 1 else 0)
decreasing_by exact starCorrectionRun_decreases K C L U f g ξ P D st hD

/-- If vertex `y₀` is never marked bad in any star of its closed star for any in-bounds field `f'`,
`featureZPipeline` leaves `y₀` at its initial quantization state `(initQuantState ...)`. -/
theorem featureZPipeline_eq_init_of_not_bad {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] (C : StarClassifier K)
    {L U f : V → ℝ} (g : V → ℝ) (ξ : ℝ) {P : ℕ} (y₀ : V)
    (hnb : ∀ f' : V → ℝ, (∀ z : V, IsInBounds L U f f' z) →
      ∀ x ∈ closedStarVertices K y₀, ¬ C.isBad f f' x y₀) :
    (featureZPipeline K C L U f g ξ P).val y₀ = (initQuantState L U f g ξ P).val y₀ ∧
      (featureZPipeline K C L U f g ξ P).prec y₀ = (initQuantState L U f g ξ P).prec y₀ :=
  starCorrectionRun_eq_of_not_bad K C g ξ y₀ hnb Finset.univ 0 0 0
    (isAdmissibleState_initQuantState L U f g ξ P)

private lemma correctStar_steps_pos_of_val_ne {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] (C : StarClassifier K)
    (L U f g : V → ℝ) (ξ : ℝ) (P : ℕ) (x : V) (st : QuantState V) {z : V}
    (hne : (correctStar K C L U f g ξ P x st).val z ≠ st.val z) :
    0 < correctStarSteps K C L U f g ξ P x st := by
  classical
  rw [correctStarSteps.eq_1]
  rw [correctStar.eq_1] at hne
  by_cases h : ∃ y ∈ closedStarVertices K x, C.isBad f st.val x y ∧ st.prec y ≤ P
  · rw [dite_eq_left h]
    omega
  · rw [dite_eq_right h] at hne
    exact absurd rfl hne

private lemma correctPassList_steps_mono {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] (C : StarClassifier K)
    (L U f g : V → ℝ) (ξ : ℝ) (P : ℕ) (xs : List V) (st : QuantState V)
    (updated : Finset V) (steps : ℕ) :
    steps ≤ (correctPassList K C L U f g ξ P xs st updated steps).2.2 := by
  induction xs generalizing st updated steps with
  | nil => exact le_rfl
  | cons a xs ih =>
    dsimp [correctPassList]
    exact le_trans (Nat.le_add_right _ _) (ih _ _ _)

private lemma correctPassList_steps_lt_of_new {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] (C : StarClassifier K)
    (L U f g : V → ℝ) (ξ : ℝ) (P : ℕ) (xs : List V) (st : QuantState V)
    (updated : Finset V) (steps : ℕ)
    (hnew : ∃ z ∈ (correctPassList K C L U f g ξ P xs st updated steps).2.1, z ∉ updated) :
    steps < (correctPassList K C L U f g ξ P xs st updated steps).2.2 := by
  induction xs generalizing st updated steps with
  | nil =>
    obtain ⟨z, hz, hnot⟩ := hnew
    exact absurd hz hnot
  | cons a xs ih =>
    dsimp [correctPassList] at hnew ⊢
    obtain ⟨z, hz, hnot⟩ := hnew
    let st₁ := correctStar K C L U f g ξ P a st
    let newlyUpdated := (closedStarVertices K a).filter (fun w ↦ st₁.val w ≠ st.val w)
    let k := correctStarSteps K C L U f g ξ P a st
    by_cases hmem : z ∈ updated ∪ newlyUpdated
    · rcases Finset.mem_union.mp hmem with hup | hnu
      · exact absurd hup hnot
      · have hne : st₁.val z ≠ st.val z := (Finset.mem_filter.mp hnu).2
        have hk : 0 < k := correctStar_steps_pos_of_val_ne K C L U f g ξ P a st hne
        have hmono := correctPassList_steps_mono K C L U f g ξ P xs st₁
          (updated ∪ newlyUpdated) (steps + k)
        change steps < (correctPassList K C L U f g ξ P xs st₁
          (updated ∪ newlyUpdated) (steps + k)).2.2
        omega
    · exact lt_of_le_of_lt (Nat.le_add_right _ _) (ih _ _ _ ⟨z, hz, hmem⟩)

private lemma starCorrectionRun_counters_le {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] (C : StarClassifier K)
    (L U f g : V → ℝ) (ξ : ℝ) (P : ℕ) (D : Finset V) (st : QuantState V)
    (passes visits steps : ℕ) :
    passes ≤ (starCorrectionRun K C L U f g ξ P D st passes visits steps).2.1 ∧
      visits ≤ (starCorrectionRun K C L U f g ξ P D st passes visits steps).2.2.1 ∧
      steps ≤ (starCorrectionRun K C L U f g ξ P D st passes visits steps).2.2.2 ∧
      (D.Nonempty →
        passes + 1 ≤ (starCorrectionRun K C L U f g ξ P D st passes visits steps).2.1 ∧
        visits + D.card ≤ (starCorrectionRun K C L U f g ξ P D st passes visits steps).2.2.1) := by
  rw [starCorrectionRun.eq_1]
  split_ifs with hD
  · dsimp only
    have ih := starCorrectionRun_counters_le K C L U f g ξ P
      (nextDirtySet K (correctPass K C L U f g ξ P D st).2)
      (correctPass K C L U f g ξ P D st).1 (passes + 1) (visits + D.card)
      (steps + correctPassSteps K C L U f g ξ P D st)
    refine ⟨by omega, by omega, by omega, fun _ ↦ ⟨ih.1, ih.2.1⟩⟩
  · refine ⟨le_rfl, le_rfl, le_rfl, fun hne ↦ absurd hne hD⟩
termination_by 2 * totalDeficit P st + (if D.Nonempty then 1 else 0)
decreasing_by exact starCorrectionRun_decreases K C L U f g ξ P D st hD

/-- Whenever the initial quantized state misclassifies at least one vertex `x₀`, `featureZPipeline`
necessarily updates at least one vertex value, strictly increments precision at some vertex, runs
at least two passes, executes at least one inner star-refinement step, and visits more than `|V|`
stars. -/
theorem featureZPipeline_nontrivial_of_init_misclassified {V : Type*}
    (K : AbstractSimplicialComplex V) [DecidableEq V] [Fintype V] [Nonempty V]
    (C : StarClassifier K) {L U f : V → ℝ} (g : V → ℝ) (ξ : ℝ) {P : ℕ} {x₀ : V}
    (hmis : C.label f x₀ ≠ C.label (initQuantState L U f g ξ P).val x₀) :
    (∃ z : V, (featureZPipeline K C L U f g ξ P).val z ≠ (initQuantState L U f g ξ P).val z) ∧
      (∃ z : V, (initQuantState L U f g ξ P).prec z <
        (featureZPipeline K C L U f g ξ P).prec z) ∧
      2 ≤ featureZPasses K C L U f g ξ P ∧
      1 ≤ featureZInnerSteps K C L U f g ξ P ∧
      Fintype.card V < featureZStarVisits K C L U f g ξ P := by
  let init := initQuantState L U f g ξ P
  have hadm : IsAdmissibleState L U f P init := isAdmissibleState_initQuantState L U f g ξ P
  have huniv : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty
  let res := correctPass K C L U f g ξ P Finset.univ init
  let D' := nextDirtySet K res.2
  let k₁ := correctPassSteps K C L U f g ξ P Finset.univ init
  have hrun_eq :
      starCorrectionRun K C L U f g ξ P Finset.univ init 0 0 0 =
        starCorrectionRun K C L U f g ξ P D' res.1 1 (0 + (Finset.univ : Finset V).card)
          (0 + k₁) := by
    rw [starCorrectionRun.eq_1]; exact dite_eq_left huniv
  have hres_ne : res.2.Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    have hinv := correctPass_dirty_invariant K C g ξ hadm (D := Finset.univ)
      (fun x _ ↦ Finset.mem_univ x)
    have hD'_empty : nextDirtySet K res.2 = ∅ := by simp [nextDirtySet, hem]
    have hlbl : C.label f x₀ = C.label res.1.val x₀ := by
      by_contra hne
      have hx := hinv.2 x₀ hne
      rw [hD'_empty] at hx
      exact Finset.notMem_empty x₀ hx
    have hval : res.1.val = init.val := funext fun z ↦ by
      by_contra hne
      have hz := (correctPassList_properties K C L U f g ξ P (Finset.univ : Finset V).toList
        init ∅ 0).2.2.2.1 z hne
      change z ∈ res.2 at hz
      rw [hem] at hz
      exact Finset.notMem_empty z hz
    exact hmis (hlbl.trans (by rw [hval]))
  obtain ⟨z₀, hz₀⟩ := hres_ne
  have hcp := correctPassList_properties K C L U f g ξ P (Finset.univ : Finset V).toList
    init ∅ 0
  have hz₀_prec : init.prec z₀ < res.1.prec z₀ := by
    rcases hcp.2.2.2.2.1 z₀ hz₀ with h_empty | ⟨_, hlt⟩
    · simp at h_empty
    · exact hlt
  have hk1 : 0 < k₁ :=
    correctPassList_steps_lt_of_new K C L U f g ξ P (Finset.univ : Finset V).toList
      init ∅ 0 ⟨z₀, hz₀, Finset.notMem_empty z₀⟩
  have hD'_ne : D'.Nonempty :=
    ⟨z₀, Finset.mem_biUnion.mpr ⟨z₀, hz₀, self_mem_closedStarVertices K z₀⟩⟩
  have hdirty_D' : ∀ x : V, C.label f x ≠ C.label res.1.val x → x ∈ D' :=
    (correctPass_dirty_invariant K C g ξ hadm (D := Finset.univ)
      (fun x _ ↦ Finset.mem_univ x)).2
  have hrun_spec := starCorrectionRun_spec K C g ξ D' res.1 1
    (0 + (Finset.univ : Finset V).card) (0 + k₁) (hcp.1 hadm) hdirty_D'
  have hrun_cnt := starCorrectionRun_counters_le K C L U f g ξ P D' res.1 1
    (0 + (Finset.univ : Finset V).card) (0 + k₁)
  have hD'_card : 1 ≤ D'.card := Finset.Nonempty.card_pos hD'_ne
  have hval_ne :
      ∃ z : V, (featureZPipeline K C L U f g ξ P).val z ≠ init.val z := by
    by_contra hnone
    push Not at hnone
    have hlbl_eq : (featureZPipeline K C L U f g ξ P).val = init.val := funext hnone
    have hfin := hrun_spec.2.1 x₀
    have hpipe_eq : (featureZPipeline K C L U f g ξ P).val =
        (starCorrectionRun K C L U f g ξ P D' res.1 1
          (0 + (Finset.univ : Finset V).card) (0 + k₁)).1.val :=
      congrArg (fun x ↦ x.1.val) hrun_eq
    rw [← hpipe_eq, hlbl_eq] at hfin
    exact hmis hfin
  have hprec_lt :
      ∃ z : V, init.prec z < (featureZPipeline K C L U f g ξ P).prec z := by
    refine ⟨z₀, ?_⟩
    have hpipe_eq : (featureZPipeline K C L U f g ξ P).prec z₀ =
        (starCorrectionRun K C L U f g ξ P D' res.1 1
          (0 + (Finset.univ : Finset V).card) (0 + k₁)).1.prec z₀ :=
      congrArg (fun x ↦ x.1.prec z₀) hrun_eq
    rw [hpipe_eq]
    exact lt_of_lt_of_le hz₀_prec (hrun_spec.2.2.1 z₀)
  have hpasses : 2 ≤ featureZPasses K C L U f g ξ P := by
    have hpipe_eq : featureZPasses K C L U f g ξ P =
        (starCorrectionRun K C L U f g ξ P D' res.1 1
          (0 + (Finset.univ : Finset V).card) (0 + k₁)).2.1 :=
      congrArg (fun x ↦ x.2.1) hrun_eq
    rw [hpipe_eq]
    exact (hrun_cnt.2.2.2 hD'_ne).1
  have hsteps : 1 ≤ featureZInnerSteps K C L U f g ξ P := by
    have hpipe_eq : featureZInnerSteps K C L U f g ξ P =
        (starCorrectionRun K C L U f g ξ P D' res.1 1
          (0 + (Finset.univ : Finset V).card) (0 + k₁)).2.2.2 :=
      congrArg (fun x ↦ x.2.2.2) hrun_eq
    rw [hpipe_eq]
    exact lt_of_lt_of_le hk1 (by simpa using hrun_cnt.2.2.1)
  have hvisits : Fintype.card V < featureZStarVisits K C L U f g ξ P := by
    have hpipe_eq : featureZStarVisits K C L U f g ξ P =
        (starCorrectionRun K C L U f g ξ P D' res.1 1
          (0 + (Finset.univ : Finset V).card) (0 + k₁)).2.2.1 :=
      congrArg (fun x ↦ x.2.2.1) hrun_eq
    rw [hpipe_eq, Finset.card_univ, Nat.zero_add]
    have hv := (hrun_cnt.2.2.2 hD'_ne).2
    rw [Finset.card_univ, Nat.zero_add] at hv
    omega
  exact ⟨hval_ne, hprec_lt, hpasses, hsteps, hvisits⟩

private lemma correctPassList_eq_init_of_label_eq {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] (C : StarClassifier K) (L U f g : V → ℝ) (ξ : ℝ) (P : ℕ)
    {st : QuantState V} (hlbl : ∀ x : V, C.label f x = C.label st.val x)
    (xs : List V) (steps : ℕ) :
    (correctPassList K C L U f g ξ P xs st ∅ steps).1 = st ∧
      (correctPassList K C L U f g ξ P xs st ∅ steps).2.1 = ∅ := by
  induction xs generalizing steps with
  | nil => exact ⟨rfl, rfl⟩
  | cons a xs ih =>
    have hcs : correctStar K C L U f g ξ P a st = st := by
      classical
      rw [correctStar.eq_1]
      refine dite_eq_right fun ⟨y, hy, hbad, _⟩ ↦
        (C.correctlyClassified_iff f st.val a).mpr (hlbl a) y hy hbad
    have hnew : (closedStarVertices K a).filter (fun z ↦ st.val z ≠ st.val z) = ∅ := by
      ext z; simp
    change (correctPassList K C L U f g ξ P xs (correctStar K C L U f g ξ P a st)
        (∅ ∪ (closedStarVertices K a).filter
          (fun z ↦ (correctStar K C L U f g ξ P a st).val z ≠ st.val z))
        (steps + correctStarSteps K C L U f g ξ P a st)).1 = st ∧
      (correctPassList K C L U f g ξ P xs (correctStar K C L U f g ξ P a st)
        (∅ ∪ (closedStarVertices K a).filter
          (fun z ↦ (correctStar K C L U f g ξ P a st).val z ≠ st.val z))
        (steps + correctStarSteps K C L U f g ξ P a st)).2.1 = ∅
    rw [hcs, hnew, Finset.empty_union]
    exact ih (steps + correctStarSteps K C L U f g ξ P a st)

/-- When all initial quantized vertices preserve `C.label`, `featureZPipeline` leaves values
unchanged from `initQuantState`. -/
theorem featureZPipeline_val_eq_init_of_label_eq {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] [Nonempty V] (C : StarClassifier K) (L U f g : V → ℝ) (ξ : ℝ)
    (P : ℕ) (hlbl : ∀ x : V, C.label f x = C.label (initQuantState L U f g ξ P).val x) :
    (featureZPipeline K C L U f g ξ P).val = (initQuantState L U f g ξ P).val := by
  let init := initQuantState L U f g ξ P
  have hcp := correctPassList_eq_init_of_label_eq K C L U f g ξ P hlbl
    (Finset.univ : Finset V).toList 0
  have hpass1 : (correctPass K C L U f g ξ P Finset.univ init).1 = init ∧
      (correctPass K C L U f g ξ P Finset.univ init).2 = ∅ := hcp
  have hdirty : nextDirtySet K (correctPass K C L U f g ξ P Finset.univ init).2 = ∅ := by
    rw [nextDirtySet, hpass1.2, Finset.biUnion_empty]
  have hrun1 : starCorrectionRun K C L U f g ξ P Finset.univ init 0 0 0 =
      starCorrectionRun K C L U f g ξ P ∅ init 1 (Finset.univ : Finset V).card
        (correctPassSteps K C L U f g ξ P Finset.univ init) := by
    rw [starCorrectionRun.eq_1]
    simp only [Finset.univ_nonempty, ↓reduceIte, hpass1.1, hdirty, Nat.zero_add]
  have hrun2 : starCorrectionRun K C L U f g ξ P ∅ init 1 (Finset.univ : Finset V).card
      (correctPassSteps K C L U f g ξ P Finset.univ init) =
      (init, 1, (Finset.univ : Finset V).card,
        correctPassSteps K C L U f g ξ P Finset.univ init) := by
    rw [starCorrectionRun.eq_1]
    simp only [Finset.not_nonempty_empty, ↓reduceIte]
  exact congrArg (fun x ↦ x.1.val) (hrun1.trans hrun2)

end IterativeStarCorrection

end Papers.arxiv_2610_12371
