module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Ilin, Peter Richtárik, "Local Work,
   Global Progress: A Convergence Theory of AI Agent Collaboration", arXiv:2610.28286 (v1),
   https://arxiv.org/abs/2610.28286v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28286.Convergence
public import PaperLib.NumericalAnalysis.LinearAlgebra.Kaczmarz
public import PaperLib.NumericalAnalysis.LinearAlgebra.KaczmarzSequence.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Learning Reusable Corrections via Kaczmarz Calibration

This module formalizes the parametric correction-learning theory of Ilin and Richtárik,
*"Local Work, Global Progress: A Convergence Theory of AI Agent Collaboration"*
(`arXiv:2610.28286v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- Static identifiable residual `StaticResidual` (`dev:ass:features`), feature differences
  `featDiff`, measurement residuals `residualDiff` (`dev:eq:measurement`), Kaczmarz calibration
  updates `kaczmarzUpdate` (`dev:eq:project`), rank-one measurement projectors `projMat`, and the
  orthogonal projection / Pythagorean identities (`eq:pythagoras`).
- Learned correction `learnedCorrection` (`eq:learnedcorrection`), anchoring, algebraic local-term
  cancellation (`dev:eq:implemented-score`), and the uniform correction-error bound
  (`eq:learnederror`).
- Conditional projector `condProjMat`, exciting calibration `ExcitingCalibration`
  (`dev:ass:excitation`), the trace upper bound `σ ≤ 1 / r`, and Lemma 8 (`lem:learning`,
  `eq:squarecontract`, `eq:learncontract`).
- Joint task--correction constants (`dev:eq:jointconstants`), Theorem 9 (`dev:thm:joint`), and
  Proposition 10 (`prop:reuse`) on safely reusing already-evaluated proposals.
- The unstructured-objective indistinguishability lower bound (`dev:sec:structure`).
-/

public section

namespace Papers.arxiv_2610_28286

open MeasureTheory
open scoped InnerProductSpace Matrix

/-! ### Static Identifiable Residual & Kaczmarz Calibration Update -/

section StaticResidualAndKaczmarz

/-- Assumption (`dev:ass:features`): the unknown residual `F(x) - G(x) - c₀` is linear in known
features `φ : X → ℝʳ`, with block-wise Lipschitz feature changes bounded by `Λ b`. -/
def StaticResidual {B : Type*} {X : B → Type*} {r : ℕ} (F G : (∀ b, X b) → ℝ)
    (φ : (∀ b, X b) → EuclideanSpace ℝ (Fin r)) (ϑ : EuclideanSpace ℝ (Fin r))
    (c₀ : ℝ) (Λ : B → ℝ) : Prop :=
  (∀ x, F x = G x + ⟪ϑ, φ x⟫_ℝ + c₀) ∧ (∀ b x u, ‖φ (blockUpdate x b u) - φ x‖ ≤ Λ b)

/-- Characterization of `StaticResidual`. -/
theorem staticResidual_iff {B : Type*} {X : B → Type*} {r : ℕ} (F G : (∀ b, X b) → ℝ)
    (φ : (∀ b, X b) → EuclideanSpace ℝ (Fin r)) (ϑ : EuclideanSpace ℝ (Fin r))
    (c₀ : ℝ) (Λ : B → ℝ) :
    StaticResidual F G φ ϑ c₀ Λ ↔
      (∀ x, F x = G x + ⟪ϑ, φ x⟫_ℝ + c₀) ∧
        (∀ b x u, ‖φ (blockUpdate x b u) - φ x‖ ≤ Λ b) := by
  rfl

/-- Under `StaticResidual`, any base point `x` witnesses `0 ≤ Λ b`. -/
theorem staticResidual_bound_nonneg {B : Type*} {X : B → Type*} {r : ℕ}
    {F G : (∀ b, X b) → ℝ} {φ : (∀ b, X b) → EuclideanSpace ℝ (Fin r)}
    {ϑ : EuclideanSpace ℝ (Fin r)} {c₀ : ℝ} {Λ : B → ℝ}
    (hres : StaticResidual F G φ ϑ c₀ Λ) (x : ∀ b, X b) (b : B) : 0 ≤ Λ b := by
  have h := ((staticResidual_iff F G φ ϑ c₀ Λ).mp hres).2 b x (x b)
  rw [blockUpdate_same_eq, sub_self, norm_zero] at h
  exact h

/-- Feature difference `a := φ(z) - φ(x)` (`dev:eq:measurement`). -/
noncomputable def featDiff {B : Type*} {X : B → Type*} {r : ℕ}
    (φ : (∀ b, X b) → EuclideanSpace ℝ (Fin r)) (z x : ∀ b, X b) :
    EuclideanSpace ℝ (Fin r) :=
  φ z - φ x

/-- Definitional expansion of `featDiff`. -/
theorem featDiff_def {B : Type*} {X : B → Type*} {r : ℕ}
    (φ : (∀ b, X b) → EuclideanSpace ℝ (Fin r)) (z x : ∀ b, X b) :
    featDiff φ z x = φ z - φ x := by
  rfl

/-- Feature difference at identical points vanishes. -/
@[simp]
theorem featDiff_self {B : Type*} {X : B → Type*} {r : ℕ}
    (φ : (∀ b, X b) → EuclideanSpace ℝ (Fin r)) (x : ∀ b, X b) :
    featDiff φ x x = 0 := by
  simp [featDiff_def]

/-- Observed residual difference `y := (F(z) - F(x)) - (G(z) - G(x))` (`dev:eq:measurement`). -/
noncomputable def residualDiff {B : Type*} {X : B → Type*}
    (F G : (∀ b, X b) → ℝ) (z x : ∀ b, X b) : ℝ :=
  F z - F x - (G z - G x)

/-- Definitional expansion of `residualDiff`. -/
theorem residualDiff_def {B : Type*} {X : B → Type*} (F G : (∀ b, X b) → ℝ) (z x : ∀ b, X b) :
    residualDiff F G z x = F z - F x - (G z - G x) := by
  rfl

/-- Residual difference at identical points vanishes. -/
@[simp]
theorem residualDiff_self {B : Type*} {X : B → Type*} (F G : (∀ b, X b) → ℝ) (x : ∀ b, X b) :
    residualDiff F G x x = 0 := by
  simp [residualDiff_def]

/-- Under `StaticResidual`, `residualDiff F G z x = ⟪ϑ, featDiff φ z x⟫_ℝ`
(`dev:eq:measurement`). -/
theorem residualDiff_eq_inner {B : Type*} {X : B → Type*} {r : ℕ}
    {F G : (∀ b, X b) → ℝ} {φ : (∀ b, X b) → EuclideanSpace ℝ (Fin r)}
    {ϑ : EuclideanSpace ℝ (Fin r)} {c₀ : ℝ} {Λ : B → ℝ}
    (hres : StaticResidual F G φ ϑ c₀ Λ) (z x : ∀ b, X b) :
    residualDiff F G z x = ⟪ϑ, featDiff φ z x⟫_ℝ := by
  have h1 := ((staticResidual_iff F G φ ϑ c₀ Λ).mp hres).1
  rw [residualDiff_def, featDiff_def, h1 z, h1 x, inner_sub_right]
  ring

/-- Kaczmarz calibration update `θhat⁺ := θhat + ((y - ⟨a, θhat⟩) / ‖a‖²) a` (`dev:eq:project`),
skipping when `a = 0` via Lean's `0 / 0 = 0` convention. -/
noncomputable def kaczmarzUpdate {r : ℕ} (θhat a : EuclideanSpace ℝ (Fin r)) (y : ℝ) :
    EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 (Matrix.kaczmarzStep a.ofLp y θhat.ofLp)

/-- Definitional expansion of `kaczmarzUpdate`. -/
theorem kaczmarzUpdate_def {r : ℕ} (θhat a : EuclideanSpace ℝ (Fin r)) (y : ℝ) :
    kaczmarzUpdate θhat a y = WithLp.toLp 2 (Matrix.kaczmarzStep a.ofLp y θhat.ofLp) := by
  rfl

/-- Zero-feature calibration measurements leave the parameter estimate unchanged. -/
@[simp]
theorem kaczmarzUpdate_zero {r : ℕ} (θhat : EuclideanSpace ℝ (Fin r)) (y : ℝ) :
    kaczmarzUpdate θhat 0 y = θhat := by
  rw [kaczmarzUpdate_def]
  simp

private lemma inner_eq_dotProduct {r : ℕ} (u v : EuclideanSpace ℝ (Fin r)) :
    ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma norm_sq_eq_dotProduct {r : ℕ} (u : EuclideanSpace ℝ (Fin r)) :
    ‖u‖ ^ 2 = u.ofLp ⬝ᵥ u.ofLp := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_dotProduct]

/-- Explicit Euclidean-space formula `θhat + ((y - ⟪a, θhat⟫_ℝ) / ‖a‖ ^ 2) • a` for
`kaczmarzUpdate`. -/
theorem kaczmarzUpdate_eq_add {r : ℕ} (θhat a : EuclideanSpace ℝ (Fin r)) (y : ℝ) :
    kaczmarzUpdate θhat a y = θhat + ((y - ⟪a, θhat⟫_ℝ) / ‖a‖ ^ 2) • a := by
  apply WithLp.ofLp_injective 2
  rw [kaczmarzUpdate_def, WithLp.ofLp_toLp, Matrix.kaczmarzStep_def, WithLp.ofLp_add,
    WithLp.ofLp_smul, inner_eq_dotProduct, norm_sq_eq_dotProduct]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Rank-one orthogonal projector matrix `P := a aᵀ / ‖a‖²`, with `projMat 0 = 0`
(`dev:ass:excitation`). -/
noncomputable def projMat {r : ℕ} (a : EuclideanSpace ℝ (Fin r)) : Matrix (Fin r) (Fin r) ℝ :=
  (1 / (a.ofLp ⬝ᵥ a.ofLp)) • Matrix.of fun i j ↦ a.ofLp i * a.ofLp j

/-- Definitional expansion of `projMat`. -/
theorem projMat_def {r : ℕ} (a : EuclideanSpace ℝ (Fin r)) :
    projMat a = (1 / (a.ofLp ⬝ᵥ a.ofLp)) • Matrix.of fun i j ↦ a.ofLp i * a.ofLp j := by
  rfl

/-- At `a = 0`, `projMat 0 = 0`. -/
@[simp]
theorem projMat_zero {r : ℕ} : projMat (0 : EuclideanSpace ℝ (Fin r)) = 0 := by
  ext i j
  simp [projMat_def]

/-- Entry formula for `projMat`. -/
theorem projMat_apply {r : ℕ} (a : EuclideanSpace ℝ (Fin r)) (i j : Fin r) :
    projMat a i j = (a.ofLp i * a.ofLp j) / (a.ofLp ⬝ᵥ a.ofLp) := by
  rw [projMat_def, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, one_div, div_eq_inv_mul]

private lemma quadForm_rankOne_vec {r : ℕ} (a x : Fin r → ℝ) :
    x ⬝ᵥ ((Matrix.of fun i j ↦ a i * a j) *ᵥ x) = (a ⬝ᵥ x) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
  have h1 : ∀ i : Fin r, x i * ∑ j : Fin r, a i * a j * x j =
      (x i * a i) * ∑ j : Fin r, a j * x j := fun i ↦ by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [h1, ← Finset.sum_mul, sq]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- `projMat a` is positive semidefinite for every `a`. -/
theorem projMat_posSemidef {r : ℕ} (a : EuclideanSpace ℝ (Fin r)) : (projMat a).PosSemidef := by
  have hherm : (projMat a).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, projMat_apply, star_trivial]
    ring
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x ↦ ?_
  rw [star_trivial, projMat_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    quadForm_rankOne_vec]
  have haa : 0 ≤ a.ofLp ⬝ᵥ a.ofLp := by simpa using dotProduct_star_self_nonneg a.ofLp
  exact mul_nonneg (one_div_nonneg.mpr haa) (sq_nonneg _)

/-- Every entry of `projMat a` has absolute value at most `1`. -/
theorem abs_projMat_apply_le_one {r : ℕ} (a : EuclideanSpace ℝ (Fin r)) (i j : Fin r) :
    |projMat a i j| ≤ 1 := by
  rw [projMat_apply, abs_div]
  have haa : 0 ≤ a.ofLp ⬝ᵥ a.ofLp := by simpa using dotProduct_star_self_nonneg a.ofLp
  rw [abs_of_nonneg haa]
  by_cases ha : a.ofLp ⬝ᵥ a.ofLp = 0
  · simp [ha]
  · have hpos : 0 < a.ofLp ⬝ᵥ a.ofLp := lt_of_le_of_ne haa (Ne.symm ha)
    refine (div_le_one hpos).mpr ?_
    have hi : a.ofLp i ^ 2 ≤ a.ofLp ⬝ᵥ a.ofLp := by
      simpa [dotProduct, sq] using
        Finset.single_le_sum (fun k _ ↦ sq_nonneg (a.ofLp k)) (Finset.mem_univ i)
    have hj : a.ofLp j ^ 2 ≤ a.ofLp ⬝ᵥ a.ofLp := by
      simpa [dotProduct, sq] using
        Finset.single_le_sum (fun k _ ↦ sq_nonneg (a.ofLp k)) (Finset.mem_univ j)
    have h2 : 2 * |a.ofLp i * a.ofLp j| ≤ a.ofLp i ^ 2 + a.ofLp j ^ 2 := by
      rw [abs_mul, ← sq_abs (a.ofLp i), ← sq_abs (a.ofLp j)]
      nlinarith [sq_nonneg (|a.ofLp i| - |a.ofLp j|)]
    linarith

/-- For nonzero `a`, `(projMat a).trace = 1`. -/
theorem trace_projMat_of_ne_zero {r : ℕ} {a : EuclideanSpace ℝ (Fin r)} (ha : a ≠ 0) :
    (projMat a).trace = 1 := by
  have ha_lp : a.ofLp ≠ 0 := fun h0 ↦ ha (WithLp.ofLp_injective 2 h0)
  have haa : a.ofLp ⬝ᵥ a.ofLp ≠ 0 := Matrix.dotProduct_self_ne_zero_iff.mpr ha_lp
  simp only [Matrix.trace, Matrix.diag, projMat_apply, ← Finset.sum_div]
  change (a.ofLp ⬝ᵥ a.ofLp) / (a.ofLp ⬝ᵥ a.ofLp) = 1
  exact div_self haa

/-- `(projMat a).trace ≤ 1` for every `a`. -/
theorem trace_projMat_le_one {r : ℕ} (a : EuclideanSpace ℝ (Fin r)) :
    (projMat a).trace ≤ 1 := by
  by_cases ha : a = 0
  · subst ha; simp
  · exact (trace_projMat_of_ne_zero ha).le

/-- Part 1 of (`eq:pythagoras`): `θhat⁺ - ϑ = Matrix.kaczmarzProjLin a.ofLp (θhat - ϑ)`. -/
theorem kaczmarzUpdate_sub_eq_proj {r : ℕ} (θhat a ϑ : EuclideanSpace ℝ (Fin r)) :
    kaczmarzUpdate θhat a ⟪ϑ, a⟫_ℝ - ϑ = Matrix.kaczmarzProjLin a.ofLp (θhat - ϑ) := by
  rw [kaczmarzUpdate_def, Matrix.kaczmarzStep_toLp, map_sub, Matrix.kaczmarzProjLin_def a.ofLp ϑ,
    Matrix.kaczmarzAffineOffset_def, WithLp.toLp_ofLp, inner_eq_dotProduct,
    dotProduct_comm ϑ.ofLp]
  abel

/-- Part 2 of (`eq:pythagoras`):
`‖kaczmarzUpdate θhat a ⟪ϑ, a⟫_ℝ - ϑ‖ ^ 2 = ‖θhat - ϑ‖ ^ 2 - v ⬝ᵥ (projMat a *ᵥ v)` where
`v = (θhat - ϑ).ofLp`. -/
theorem kaczmarzUpdate_norm_sq_eq {r : ℕ} (θhat a ϑ : EuclideanSpace ℝ (Fin r)) :
    ‖kaczmarzUpdate θhat a ⟪ϑ, a⟫_ℝ - ϑ‖ ^ 2 =
      ‖θhat - ϑ‖ ^ 2 - (θhat - ϑ).ofLp ⬝ᵥ (projMat a *ᵥ (θhat - ϑ).ofLp) := by
  rw [kaczmarzUpdate_sub_eq_proj]
  by_cases ha : a.ofLp = 0
  · have ha0 : a = 0 := WithLp.ofLp_injective 2 ha
    subst ha0
    simp
  · rw [Matrix.norm_kaczmarzProjLin_sq_eq ha, projMat_def, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, quadForm_rankOne_vec, one_div, inv_mul_eq_div]

/-- Pathwise non-expansion of an exact Kaczmarz calibration step:
`‖kaczmarzUpdate θhat a ⟪ϑ, a⟫_ℝ - ϑ‖ ≤ ‖θhat - ϑ‖`. -/
theorem kaczmarzUpdate_norm_le {r : ℕ} (θhat a ϑ : EuclideanSpace ℝ (Fin r)) :
    ‖kaczmarzUpdate θhat a ⟪ϑ, a⟫_ℝ - ϑ‖ ≤ ‖θhat - ϑ‖ := by
  rw [kaczmarzUpdate_sub_eq_proj]
  exact Matrix.norm_kaczmarzProjLin_le a.ofLp (θhat - ϑ)

end StaticResidualAndKaczmarz

/-! ### Learned Correction & Implemented Surrogate -/

section LearnedCorrection

/-- Parametric learned correction (`eq:learnedcorrection`):
`R̂_b(u; x) := G(x_{-b}, u) - G(x) - (L_b(u) - L_b(x_b)) + ⟨θhat, φ(x_{-b}, u) - φ(x)⟩`. -/
noncomputable def learnedCorrection {B : Type*} {X : B → Type*} {r : ℕ}
    (G : (∀ b, X b) → ℝ) (φ : (∀ b, X b) → EuclideanSpace ℝ (Fin r))
    (θhat : EuclideanSpace ℝ (Fin r)) (L : ∀ b, X b → ℝ)
    (b : B) (u : X b) (x : ∀ b, X b) : ℝ :=
  G (blockUpdate x b u) - G x - (L b u - L b (x b)) + ⟪θhat, φ (blockUpdate x b u) - φ x⟫_ℝ

/-- Definitional expansion of `learnedCorrection`. -/
theorem learnedCorrection_def {B : Type*} {X : B → Type*} {r : ℕ}
    (G : (∀ b, X b) → ℝ) (φ : (∀ b, X b) → EuclideanSpace ℝ (Fin r))
    (θhat : EuclideanSpace ℝ (Fin r)) (L : ∀ b, X b → ℝ)
    (b : B) (u : X b) (x : ∀ b, X b) :
    learnedCorrection G φ θhat L b u x =
      G (blockUpdate x b u) - G x - (L b u - L b (x b)) +
        ⟪θhat, φ (blockUpdate x b u) - φ x⟫_ℝ := by
  rfl

/-- Keeping the current block incurs zero learned correction. -/
@[simp]
theorem learnedCorrection_self {B : Type*} {X : B → Type*} {r : ℕ}
    (G : (∀ b, X b) → ℝ) (φ : (∀ b, X b) → EuclideanSpace ℝ (Fin r))
    (θhat : EuclideanSpace ℝ (Fin r)) (L : ∀ b, X b → ℝ) (b : B) (x : ∀ b, X b) :
    learnedCorrection G φ θhat L b (x b) x = 0 := by
  simp [learnedCorrection_def]

/-- `learnedCorrection` is always anchored (`IsAnchored`). -/
theorem isAnchored_learnedCorrection {B : Type*} {X : B → Type*} {r : ℕ}
    (G : (∀ b, X b) → ℝ) (φ : (∀ b, X b) → EuclideanSpace ℝ (Fin r))
    (θhat : EuclideanSpace ℝ (Fin r)) (L : ∀ b, X b → ℝ) :
    IsAnchored (learnedCorrection G φ θhat L) :=
  (isAnchored_iff _).mpr fun b x ↦ learnedCorrection_self G φ θhat L b x

/-- Algebraic cancellation of `L_b` in the implemented surrogate (`dev:eq:implemented-score`):
`f̂_b(u; x) = G(x_{-b}, u) - G(x) + ⟨θhat, φ(x_{-b}, u) - φ(x)⟩`. -/
theorem surrogateChange_learnedCorrection {B : Type*} {X : B → Type*} {r : ℕ}
    (G : (∀ b, X b) → ℝ) (φ : (∀ b, X b) → EuclideanSpace ℝ (Fin r))
    (θhat : EuclideanSpace ℝ (Fin r)) (L : ∀ b, X b → ℝ) (b : B) (u : X b) (x : ∀ b, X b) :
    surrogateChange L (learnedCorrection G φ θhat L) b u x =
      G (blockUpdate x b u) - G x + ⟪θhat, φ (blockUpdate x b u) - φ x⟫_ℝ := by
  rw [surrogateChange_def, learnedCorrection_def]
  ring

/-- Uniform error bound (`eq:learnederror`): under `StaticResidual`,
`|R̂_b(u; x) - R_b(u; x)| ≤ Λ_b * ‖θhat - ϑ‖`. -/
theorem learnedCorrection_uniform_error {B : Type*} {X : B → Type*} {r : ℕ}
    {F G : (∀ b, X b) → ℝ} {φ : (∀ b, X b) → EuclideanSpace ℝ (Fin r)}
    {ϑ : EuclideanSpace ℝ (Fin r)} {c₀ : ℝ} {Λ : B → ℝ}
    (hres : StaticResidual F G φ ϑ c₀ Λ)
    (θhat : EuclideanSpace ℝ (Fin r)) (L : ∀ b, X b → ℝ) (b : B) (u : X b) (x : ∀ b, X b) :
    |learnedCorrection G φ θhat L b u x - exactCorrection F L b u x| ≤
      Λ b * ‖θhat - ϑ‖ := by
  have h1 := ((staticResidual_iff F G φ ϑ c₀ Λ).mp hres).1
  have h2 := ((staticResidual_iff F G φ ϑ c₀ Λ).mp hres).2 b x u
  have hdiff : learnedCorrection G φ θhat L b u x - exactCorrection F L b u x =
      ⟪θhat - ϑ, φ (blockUpdate x b u) - φ x⟫_ℝ := by
    rw [learnedCorrection_def, exactCorrection_def, condChange_def, h1 (blockUpdate x b u), h1 x,
      inner_sub_left, inner_sub_right, inner_sub_right]
    ring
  rw [hdiff]
  have hcs := abs_real_inner_le_norm (θhat - ϑ) (φ (blockUpdate x b u) - φ x)
  calc
    |⟪θhat - ϑ, φ (blockUpdate x b u) - φ x⟫_ℝ|
        ≤ ‖θhat - ϑ‖ * ‖φ (blockUpdate x b u) - φ x‖ := hcs
    _ ≤ ‖θhat - ϑ‖ * Λ b := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = Λ b * ‖θhat - ϑ‖ := mul_comm _ _

end LearnedCorrection

/-! ### Exciting Calibration & Lemma 8 (`lem:learning`) -/

section ExcitingCalibrationAndLemma8

/-- Entrywise conditional expectation of the measurement projector matrix `𝔼[P | m]`. -/
noncomputable def condProjMat {Ω : Type*} {r : ℕ} (m : MeasurableSpace Ω)
    {mΩ : MeasurableSpace Ω} (ℙ : Measure[mΩ] Ω) (a : Ω → EuclideanSpace ℝ (Fin r)) (ω : Ω) :
    Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j ↦ ℙ[(fun ω' ↦ projMat (a ω') i j) | m] ω

/-- Definitional expansion of `condProjMat`. -/
theorem condProjMat_def {Ω : Type*} {r : ℕ} (m : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω}
    (ℙ : Measure[mΩ] Ω) (a : Ω → EuclideanSpace ℝ (Fin r)) (ω : Ω) :
    condProjMat m ℙ a ω = Matrix.of fun i j ↦ ℙ[(fun ω' ↦ projMat (a ω') i j) | m] ω := by
  rfl

/-- Entry formula for `condProjMat`. -/
@[simp]
theorem condProjMat_apply {Ω : Type*} {r : ℕ} (m : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω}
    (ℙ : Measure[mΩ] Ω) (a : Ω → EuclideanSpace ℝ (Fin r)) (ω : Ω) (i j : Fin r) :
    condProjMat m ℙ a ω i j = ℙ[(fun ω' ↦ projMat (a ω') i j) | m] ω := by
  rfl

/-- Assumption (`dev:ass:excitation`): `σ > 0` and `𝔼[P | m] ⪰ σ I` a.s. -/
def ExcitingCalibration {Ω : Type*} {r : ℕ} {m mΩ : MeasurableSpace Ω}
    (ℙ : Measure[mΩ] Ω) (a : Ω → EuclideanSpace ℝ (Fin r)) (σ : ℝ) : Prop :=
  0 < σ ∧ ∀ᵐ ω ∂ℙ, (condProjMat m ℙ a ω - σ • (1 : Matrix (Fin r) (Fin r) ℝ)).PosSemidef

/-- Characterization of `ExcitingCalibration`. -/
theorem excitingCalibration_iff {Ω : Type*} {r : ℕ} {m mΩ : MeasurableSpace Ω}
    (ℙ : Measure[mΩ] Ω) (a : Ω → EuclideanSpace ℝ (Fin r)) (σ : ℝ) :
    ExcitingCalibration (m := m) ℙ a σ ↔
      0 < σ ∧ ∀ᵐ ω ∂ℙ, (condProjMat m ℙ a ω - σ • (1 : Matrix (Fin r) (Fin r) ℝ)).PosSemidef := by
  rfl

private lemma measurable_projMat_apply {Ω : Type*} {r : ℕ} {mΩ : MeasurableSpace Ω}
    {a : Ω → EuclideanSpace ℝ (Fin r)} (ha : Measurable[mΩ] a) (i j : Fin r) :
    Measurable[mΩ] (fun ω ↦ projMat (a ω) i j) := by
  have hcoord : ∀ k : Fin r, Measurable[mΩ] (fun ω ↦ (a ω).ofLp k) := fun k ↦
    (PiLp.continuous_apply 2 (fun _ : Fin r ↦ ℝ) k).measurable.comp ha
  have hnum : Measurable[mΩ] (fun ω ↦ (a ω).ofLp i * (a ω).ofLp j) :=
    (hcoord i).mul (hcoord j)
  have hden : Measurable[mΩ] (fun ω ↦ (a ω).ofLp ⬝ᵥ (a ω).ofLp) := by
    change Measurable[mΩ] (fun ω ↦ ∑ k : Fin r, (a ω).ofLp k * (a ω).ofLp k)
    exact Finset.measurable_sum Finset.univ fun k _ ↦ (hcoord k).mul (hcoord k)
  simp_rw [projMat_apply]
  exact hnum.div hden

/-- Any `mΩ`-measurable feature-difference vector yields integrable projector entries under a
finite measure. -/
theorem integrable_projMat_apply {Ω : Type*} {r : ℕ} {mΩ : MeasurableSpace Ω}
    {ℙ : Measure[mΩ] Ω} [IsFiniteMeasure ℙ] {a : Ω → EuclideanSpace ℝ (Fin r)}
    (ha : Measurable[mΩ] a) (i j : Fin r) :
    Integrable (fun ω ↦ projMat (a ω) i j) ℙ := by
  refine Integrable.of_bound
    (measurable_projMat_apply ha i j).stronglyMeasurable.aestronglyMeasurable 1 ?_
  filter_upwards with ω
  simpa [Real.norm_eq_abs] using abs_projMat_apply_le_one (a ω) i j

/-- Taking traces in `𝔼[P | m] ⪰ σ I` proves `σ ≤ 1 / r` (`dev:ass:excitation`), assuming
integrable diagonal projector entries. -/
theorem excitation_sigma_le_inv_rank_of_integrable {Ω : Type*} {r : ℕ}
    {m mΩ : MeasurableSpace Ω} (hr : 0 < r) (hm : m ≤ mΩ) {ℙ : Measure[mΩ] Ω}
    [IsProbabilityMeasure ℙ] {a : Ω → EuclideanSpace ℝ (Fin r)} {σ : ℝ}
    (hint : ∀ i : Fin r, Integrable (fun ω ↦ projMat (a ω) i i) ℙ)
    (hexc : ExcitingCalibration (m := m) ℙ a σ) :
    σ ≤ 1 / (r : ℝ) := by
  have hae : ∀ᵐ ω ∂ℙ, σ * (r : ℝ) ≤ ∑ i : Fin r, ℙ[(fun ω' ↦ projMat (a ω') i i) | m] ω := by
    filter_upwards [(excitingCalibration_iff (m := m) ℙ a σ).mp hexc |>.2] with ω hω
    have htr := hω.trace_nonneg
    simp only [Matrix.trace, Matrix.diag, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, condProjMat_apply, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at htr
    linarith
  have hsum_int : Integrable
      (fun ω ↦ ∑ i : Fin r, ℙ[(fun ω' ↦ projMat (a ω') i i) | m] ω) ℙ :=
    integrable_finsetSum Finset.univ fun _ _ ↦ integrable_condExp
  have hint_mono := integral_mono_ae (integrable_const (σ * (r : ℝ))) hsum_int hae
  rw [integral_const, probReal_univ, one_smul] at hint_mono
  have hsum_eq :
      ∫ ω, (∑ i : Fin r, ℙ[(fun ω' ↦ projMat (a ω') i i) | m] ω) ∂ℙ =
        ∫ ω, (projMat (a ω)).trace ∂ℙ := by
    rw [integral_finsetSum Finset.univ fun _ _ ↦ integrable_condExp]
    simp_rw [integral_condExp hm]
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hint i]
    rfl
  have htrace_int : Integrable (fun ω ↦ (projMat (a ω)).trace) ℙ :=
    integrable_finsetSum Finset.univ fun i _ ↦ hint i
  have hle_one : ∫ ω, (projMat (a ω)).trace ∂ℙ ≤ 1 := by
    calc
      ∫ ω, (projMat (a ω)).trace ∂ℙ ≤ ∫ _ : Ω, (1 : ℝ) ∂ℙ :=
        integral_mono htrace_int (integrable_const 1) fun ω ↦ trace_projMat_le_one (a ω)
      _ = 1 := by simp
  have hsr : σ * (r : ℝ) ≤ 1 := hint_mono.trans (hsum_eq.symm ▸ hle_one)
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  exact (le_div_iff₀ hrpos).mpr hsr

/-- Taking traces in `𝔼[P | m] ⪰ σ I` proves `σ ≤ 1 / r` (`dev:ass:excitation`). -/
theorem excitation_sigma_le_inv_rank {Ω : Type*} {r : ℕ} {m mΩ : MeasurableSpace Ω}
    (hr : 0 < r) (hm : m ≤ mΩ) {ℙ : Measure[mΩ] Ω} [IsProbabilityMeasure ℙ]
    {a : Ω → EuclideanSpace ℝ (Fin r)} {σ : ℝ} (ha : Measurable[mΩ] a)
    (hexc : ExcitingCalibration (m := m) ℙ a σ) :
    σ ≤ 1 / (r : ℝ) :=
  excitation_sigma_le_inv_rank_of_integrable hr hm
    (fun i ↦ integrable_projMat_apply ha i i) hexc

/-- Under `ExcitingCalibration` with `0 < r`, `σ ≤ 1`. -/
theorem excitation_sigma_le_one {Ω : Type*} {r : ℕ} {m mΩ : MeasurableSpace Ω}
    (hr : 0 < r) (hm : m ≤ mΩ) {ℙ : Measure[mΩ] Ω} [IsProbabilityMeasure ℙ]
    {a : Ω → EuclideanSpace ℝ (Fin r)} {σ : ℝ} (ha : Measurable[mΩ] a)
    (hexc : ExcitingCalibration (m := m) ℙ a σ) :
    σ ≤ 1 := by
  have hinv := excitation_sigma_le_inv_rank hr hm ha hexc
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  exact hinv.trans (div_le_self zero_le_one hr1)

private lemma stronglyMeasurable_kaczmarzUpdate_inner {Ω : Type*} {r : ℕ}
    {m : MeasurableSpace Ω} {θ a : Ω → EuclideanSpace ℝ (Fin r)}
    (hθ : StronglyMeasurable[m] θ) (ha : StronglyMeasurable[m] a)
    (ϑ : EuclideanSpace ℝ (Fin r)) :
    StronglyMeasurable[m] (fun ω ↦ kaczmarzUpdate (θ ω) (a ω) ⟪ϑ, a ω⟫_ℝ) := by
  have hnum : StronglyMeasurable[m] (fun ω ↦ ⟪ϑ, a ω⟫_ℝ - ⟪a ω, θ ω⟫_ℝ) :=
    (stronglyMeasurable_const.inner ha).sub (ha.inner hθ)
  have hden : StronglyMeasurable[m] (fun ω ↦ ‖a ω‖ ^ 2) := ha.norm.pow 2
  have hsm : StronglyMeasurable[m]
      (fun ω ↦ θ ω + ((⟪ϑ, a ω⟫_ℝ - ⟪a ω, θ ω⟫_ℝ) / ‖a ω‖ ^ 2) • a ω) :=
    hθ.add ((hnum.div hden).smul ha)
  simpa only [← kaczmarzUpdate_eq_add] using hsm

/-- Squared parameter-error contraction (`eq:squarecontract`):
`𝔼[‖θhat⁺ - ϑ‖² | m] ≤ (1 - σ) * ‖θhat - ϑ‖²` a.s. -/
theorem condExp_paramError_sq_le {Ω B : Type*} {X : B → Type*} {r : ℕ}
    {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ) {ℙ : Measure[mΩ] Ω}
    [IsProbabilityMeasure ℙ] {F G : (∀ b, X b) → ℝ}
    {φ : (∀ b, X b) → EuclideanSpace ℝ (Fin r)} {ϑ : EuclideanSpace ℝ (Fin r)}
    {c₀ : ℝ} {Λ : B → ℝ} (hres : StaticResidual F G φ ϑ c₀ Λ)
    {a θhat θhatNext : Ω → EuclideanSpace ℝ (Fin r)} {z x : Ω → ∀ b, X b} {σ : ℝ}
    (ha_meas : Measurable[mΩ] a) (ha_eq : ∀ᵐ ω ∂ℙ, a ω = featDiff φ (z ω) (x ω))
    (hθhat_sm : StronglyMeasurable[m] θhat)
    (hθhat_sq : Integrable (fun ω ↦ ‖θhat ω - ϑ‖ ^ 2) ℙ)
    (hθhatNext_eq : ∀ᵐ ω ∂ℙ,
      θhatNext ω = kaczmarzUpdate (θhat ω) (a ω) (residualDiff F G (z ω) (x ω)))
    (hexc : ExcitingCalibration (m := m) ℙ a σ) :
    ℙ[(fun ω ↦ ‖θhatNext ω - ϑ‖ ^ 2) | m] ≤ᵐ[ℙ]
      fun ω ↦ (1 - σ) * ‖θhat ω - ϑ‖ ^ 2 := by
  let v : Ω → EuclideanSpace ℝ (Fin r) := fun ω ↦ θhat ω - ϑ
  have hv_sm : StronglyMeasurable[m] v := hθhat_sm.sub stronglyMeasurable_const
  have hv_coord_sm : ∀ i : Fin r, StronglyMeasurable[m] (fun ω ↦ (v ω).ofLp i) := fun i ↦
    (PiLp.continuous_apply 2 (fun _ : Fin r ↦ ℝ) i).comp_stronglyMeasurable hv_sm
  have hc_sm : ∀ i j : Fin r,
      StronglyMeasurable[m] (fun ω ↦ (v ω).ofLp i * (v ω).ofLp j) :=
    fun i j ↦ (hv_coord_sm i).mul (hv_coord_sm j)
  have hterm_le : ∀ (i j : Fin r) (ω : Ω),
      ‖(v ω).ofLp i * (v ω).ofLp j * projMat (a ω) i j‖ ≤ ‖v ω‖ ^ 2 := fun i j ω ↦ by
    have hi : |(v ω).ofLp i| ≤ ‖v ω‖ := by simpa using PiLp.norm_apply_le (v ω) i
    have hj : |(v ω).ofLp j| ≤ ‖v ω‖ := by simpa using PiLp.norm_apply_le (v ω) j
    have hij : |(v ω).ofLp i * (v ω).ofLp j| ≤ ‖v ω‖ ^ 2 := by
      rw [abs_mul, sq]; exact mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)
    calc
      ‖(v ω).ofLp i * (v ω).ofLp j * projMat (a ω) i j‖
          = |(v ω).ofLp i * (v ω).ofLp j| * |projMat (a ω) i j| := by
            rw [Real.norm_eq_abs, abs_mul]
      _ ≤ ‖v ω‖ ^ 2 * 1 :=
        mul_le_mul hij (abs_projMat_apply_le_one (a ω) i j) (abs_nonneg _) (sq_nonneg _)
      _ = ‖v ω‖ ^ 2 := mul_one _
  have hnext_ae : ∀ᵐ ω ∂ℙ,
      θhatNext ω = kaczmarzUpdate (θhat ω) (a ω) ⟪ϑ, a ω⟫_ℝ := by
    filter_upwards [ha_eq, hθhatNext_eq] with ω ha hnext
    rw [hnext, residualDiff_eq_inner hres, ha]
  let f1 : Ω → ℝ := fun ω ↦ ‖v ω‖ ^ 2
  let f2 : Ω → ℝ := fun ω ↦
    ∑ i : Fin r, ∑ j : Fin r, ((v ω).ofLp i * (v ω).ofLp j) * projMat (a ω) i j
  have hnext_sq_ae : (fun ω ↦ ‖θhatNext ω - ϑ‖ ^ 2) =ᵐ[ℙ] f1 - f2 := by
    filter_upwards [hnext_ae] with ω hnext
    rw [hnext, kaczmarzUpdate_norm_sq_eq]
    have hqf : (v ω).ofLp ⬝ᵥ (projMat (a ω) *ᵥ (v ω).ofLp) =
        ∑ i : Fin r, ∑ j : Fin r, ((v ω).ofLp i * (v ω).ofLp j) * projMat (a ω) i j := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    exact congrArg (‖v ω‖ ^ 2 - ·) hqf
  have hP_sm : ∀ i j : Fin r, StronglyMeasurable[mΩ] (fun ω ↦ projMat (a ω) i j) :=
    fun i j ↦ (measurable_projMat_apply ha_meas i j).stronglyMeasurable
  have hterm_int : ∀ i j : Fin r,
      Integrable (fun ω ↦ ((v ω).ofLp i * (v ω).ofLp j) * projMat (a ω) i j) ℙ :=
    fun i j ↦ hθhat_sq.mono'
      (((hc_sm i j).mono hm).mul (hP_sm i j)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ hterm_le i j ω)
  have hpull : ∀ i j : Fin r,
      ℙ[(fun ω ↦ ((v ω).ofLp i * (v ω).ofLp j) * projMat (a ω) i j) | m] =ᵐ[ℙ]
        fun ω ↦ ((v ω).ofLp i * (v ω).ofLp j) * ℙ[(fun ω' ↦ projMat (a ω') i j) | m] ω :=
    fun i j ↦ condExp_mul_of_stronglyMeasurable_left (hc_sm i j) (hterm_int i j)
      (integrable_projMat_apply ha_meas i j)
  have hinner_sum_int : ∀ i : Fin r,
      Integrable (fun ω ↦ ∑ j : Fin r, ((v ω).ofLp i * (v ω).ofLp j) * projMat (a ω) i j) ℙ :=
    fun i ↦ integrable_finsetSum Finset.univ fun j _ ↦ hterm_int i j
  have hsum_int : Integrable f2 ℙ :=
    integrable_finsetSum Finset.univ fun i _ ↦ hinner_sum_int i
  have hce_congr := condExp_congr_ae (m := m) (μ := ℙ) hnext_sq_ae
  have hce_sub := condExp_sub hθhat_sq hsum_int m
  have hf1_sm : StronglyMeasurable[m] f1 := hv_sm.norm.pow 2
  have hce_v : ℙ[f1 | m] = f1 := condExp_of_stronglyMeasurable hm hf1_sm hθhat_sq
  have hfun_sum_i :
      f2 = ∑ i : Fin r,
        fun ω ↦ ∑ j : Fin r, ((v ω).ofLp i * (v ω).ofLp j) * projMat (a ω) i j := by
    ext ω; simp [f2]
  have hce_sum_i :
      ℙ[f2 | m] =ᵐ[ℙ]
        ∑ i : Fin r,
          ℙ[(fun ω ↦ ∑ j : Fin r, ((v ω).ofLp i * (v ω).ofLp j) * projMat (a ω) i j) | m] := by
    rw [hfun_sum_i]; exact condExp_finsetSum (fun i _ ↦ hinner_sum_int i) m
  have hce_sum_j : ∀ i : Fin r,
      ℙ[(fun ω ↦ ∑ j : Fin r, ((v ω).ofLp i * (v ω).ofLp j) * projMat (a ω) i j) | m] =ᵐ[ℙ]
        ∑ j : Fin r, ℙ[(fun ω ↦ ((v ω).ofLp i * (v ω).ofLp j) * projMat (a ω) i j) | m] := by
    intro i
    have hfun :
        (fun ω ↦ ∑ j : Fin r, ((v ω).ofLp i * (v ω).ofLp j) * projMat (a ω) i j) =
          ∑ j : Fin r, fun ω ↦ ((v ω).ofLp i * (v ω).ofLp j) * projMat (a ω) i j := by
      ext ω; simp
    rw [hfun]; exact condExp_finsetSum (fun j _ ↦ hterm_int i j) m
  have hce_sum_j_all := ae_all_iff.mpr hce_sum_j
  have hpull_all := ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hpull i j
  filter_upwards [hce_congr, hce_sub, hce_sum_i, hce_sum_j_all, hpull_all,
    ((excitingCalibration_iff (m := m) ℙ a σ).mp hexc).2] with ω h1 h2 h3 h4 h5 hpsd
  simp only [Pi.sub_apply, Finset.sum_apply] at h2 h3 h4 h5
  have hcond_qf : ℙ[f2 | m] ω = (v ω).ofLp ⬝ᵥ (condProjMat m ℙ a ω *ᵥ (v ω).ofLp) := by
    rw [h3]
    calc
      ∑ i : Fin r,
          ℙ[(fun ω' ↦ ∑ j : Fin r, ((v ω').ofLp i * (v ω').ofLp j) * projMat (a ω') i j) | m] ω
          = ∑ i : Fin r, ∑ j : Fin r,
              ℙ[(fun ω' ↦ ((v ω').ofLp i * (v ω').ofLp j) * projMat (a ω') i j) | m] ω :=
            Finset.sum_congr rfl fun i _ ↦ h4 i
      _ = ∑ i : Fin r, ∑ j : Fin r,
            ((v ω).ofLp i * (v ω).ofLp j) * ℙ[(fun ω' ↦ projMat (a ω') i j) | m] ω :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ h5 i j
      _ = (v ω).ofLp ⬝ᵥ (condProjMat m ℙ a ω *ᵥ (v ω).ofLp) := by
          simp only [dotProduct, Matrix.mulVec, condProjMat_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          ring
  have hpsd_nn := hpsd.dotProduct_mulVec_nonneg (v ω).ofLp
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, ← norm_sq_eq_dotProduct] at hpsd_nn
  change ℙ[(fun ω' ↦ ‖θhatNext ω' - ϑ‖ ^ 2) | m] ω ≤ (1 - σ) * ‖θhat ω - ϑ‖ ^ 2
  rw [h1, h2, hce_v, hcond_qf]
  change ‖v ω‖ ^ 2 - (v ω).ofLp ⬝ᵥ (condProjMat m ℙ a ω *ᵥ (v ω).ofLp) ≤ (1 - σ) * ‖v ω‖ ^ 2
  linarith

/-- Lemma 8 (`lem:learning`, `eq:learncontract`):
`𝔼[‖θhat⁺ - ϑ‖ | m] ≤ √(1 - σ) * ‖θhat - ϑ‖` a.s. -/
theorem condExp_paramError_le {Ω B : Type*} {X : B → Type*} {r : ℕ}
    {m mΩ : MeasurableSpace Ω} (hr : 0 < r) (hm : m ≤ mΩ) {ℙ : Measure[mΩ] Ω}
    [IsProbabilityMeasure ℙ] {F G : (∀ b, X b) → ℝ}
    {φ : (∀ b, X b) → EuclideanSpace ℝ (Fin r)} {ϑ : EuclideanSpace ℝ (Fin r)}
    {c₀ : ℝ} {Λ : B → ℝ} (hres : StaticResidual F G φ ϑ c₀ Λ)
    {a θhat θhatNext : Ω → EuclideanSpace ℝ (Fin r)} {z x : Ω → ∀ b, X b} {σ : ℝ}
    (ha_meas : Measurable[mΩ] a) (ha_eq : ∀ᵐ ω ∂ℙ, a ω = featDiff φ (z ω) (x ω))
    (hθhat_sm : StronglyMeasurable[m] θhat)
    (hθhat_sq : Integrable (fun ω ↦ ‖θhat ω - ϑ‖ ^ 2) ℙ)
    (hθhatNext_eq : ∀ᵐ ω ∂ℙ,
      θhatNext ω = kaczmarzUpdate (θhat ω) (a ω) (residualDiff F G (z ω) (x ω)))
    (hexc : ExcitingCalibration (m := m) ℙ a σ) :
    ℙ[(fun ω ↦ ‖θhatNext ω - ϑ‖) | m] ≤ᵐ[ℙ]
      fun ω ↦ Real.sqrt (1 - σ) * ‖θhat ω - ϑ‖ := by
  have hnext_ae : ∀ᵐ ω ∂ℙ,
      θhatNext ω = kaczmarzUpdate (θhat ω) (a ω) ⟪ϑ, a ω⟫_ℝ := by
    filter_upwards [ha_eq, hθhatNext_eq] with ω ha hnext
    rw [hnext, residualDiff_eq_inner hres, ha]
  have hnext_sm : AEStronglyMeasurable (fun ω ↦ θhatNext ω - ϑ) ℙ := by
    have h1 : AEStronglyMeasurable (fun ω ↦ kaczmarzUpdate (θhat ω) (a ω) ⟪ϑ, a ω⟫_ℝ - ϑ) ℙ :=
      ((stronglyMeasurable_kaczmarzUpdate_inner (hθhat_sm.mono hm)
        ha_meas.stronglyMeasurable ϑ).sub
          (stronglyMeasurable_const (b := ϑ))).aestronglyMeasurable (μ := ℙ)
    exact h1.congr (hnext_ae.mono fun ω h ↦ by simp [h])
  have hnorm_le : ∀ᵐ ω ∂ℙ, ‖θhatNext ω - ϑ‖ ≤ ‖θhat ω - ϑ‖ :=
    hnext_ae.mono fun ω h ↦ by rw [h]; exact kaczmarzUpdate_norm_le (θhat ω) (a ω) ϑ
  have hsq_int_nat : Integrable (fun ω ↦ ‖θhatNext ω - ϑ‖ ^ 2) ℙ := by
    refine hθhat_sq.mono' (hnext_sm.norm.pow 2) ?_
    filter_upwards [hnorm_le] with ω hω
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using
      sq_le_sq' (by linarith [norm_nonneg (θhatNext ω - ϑ)]) hω
  have hrpow_eq : (fun ω ↦ ‖‖θhatNext ω - ϑ‖‖ ^ (2 : ℝ)) = fun ω ↦ ‖θhatNext ω - ϑ‖ ^ 2 := by
    ext ω; rw [Real.norm_of_nonneg (norm_nonneg _), Real.rpow_two]
  have hsq_int : Integrable (fun ω ↦ ‖‖θhatNext ω - ϑ‖‖ ^ (2 : ℝ)) ℙ := by
    rw [hrpow_eq]; exact hsq_int_nat
  have hjensen := Integrable.norm_condExp_rpow_le (m := m) (μ := ℙ)
    (f := fun ω ↦ ‖θhatNext ω - ϑ‖) (p := 2) (by norm_num) hsq_int
  have hsq_contract := condExp_paramError_sq_le hm hres ha_meas ha_eq hθhat_sm hθhat_sq
    hθhatNext_eq hexc
  have hce_nn : 0 ≤ᵐ[ℙ] ℙ[(fun ω ↦ ‖θhatNext ω - ϑ‖) | m] :=
    condExp_nonneg (Filter.Eventually.of_forall fun ω ↦ norm_nonneg _)
  have hσ_le : σ ≤ 1 := excitation_sigma_le_one hr hm ha_meas hexc
  have hce_sq_congr :
      ℙ[(fun ω ↦ ‖‖θhatNext ω - ϑ‖‖ ^ (2 : ℝ)) | m] =ᵐ[ℙ]
        ℙ[(fun ω ↦ ‖θhatNext ω - ϑ‖ ^ 2) | m] := by
    rw [hrpow_eq]
  filter_upwards [hjensen, hsq_contract, hce_nn, hce_sq_congr] with ω hj hsq hnn hcongr
  change 0 ≤ ℙ[(fun ω' ↦ ‖θhatNext ω' - ϑ‖) | m] ω at hnn
  have hpow : (ℙ[(fun ω' ↦ ‖θhatNext ω' - ϑ‖) | m] ω) ^ 2 ≤ (1 - σ) * ‖θhat ω - ϑ‖ ^ 2 := by
    have hj' : ‖ℙ[(fun ω' ↦ ‖θhatNext ω' - ϑ‖) | m] ω‖ ^ (2 : ℝ) ≤
        ℙ[(fun ω' ↦ ‖‖θhatNext ω' - ϑ‖‖ ^ (2 : ℝ)) | m] ω := hj
    rw [Real.norm_of_nonneg hnn, Real.rpow_two, hcongr] at hj'
    exact hj'.trans hsq
  have hsqrt := Real.sqrt_le_sqrt hpow
  rw [Real.sqrt_sq hnn, Real.sqrt_mul (sub_nonneg.mpr hσ_le),
    Real.sqrt_sq (norm_nonneg _)] at hsqrt
  exact hsqrt

end ExcitingCalibrationAndLemma8

/-! ### Joint Task–Correction Contraction (`dev:thm:joint`) & Proposal Reuse (`prop:reuse`) -/

section JointContractionAndReuse

/-- Parameter-error contraction factor `η := √(1 - σ)` (`lem:learning`). -/
noncomputable def learnContraction (σ : ℝ) : ℝ := Real.sqrt (1 - σ)

/-- Definitional expansion of `learnContraction`. -/
theorem learnContraction_def (σ : ℝ) : learnContraction σ = Real.sqrt (1 - σ) := by rfl

/-- `learnContraction σ` is always nonnegative. -/
theorem learnContraction_nonneg (σ : ℝ) : 0 ≤ learnContraction σ :=
  Real.sqrt_nonneg _

/-- When `0 < σ`, `learnContraction σ < 1`. -/
theorem learnContraction_lt_one {σ : ℝ} (hσ0 : 0 < σ) :
    learnContraction σ < 1 := by
  rw [learnContraction_def, Real.sqrt_lt' zero_lt_one]
  linarith

/-- Objective-unit conversion coefficient `β := κ⁻¹ ∑ b (1 + q_b(H)) Λ_b`
(`dev:eq:jointconstants`). -/
noncomputable def jointBeta {B : Type*} [Fintype B] (ρ Λ : B → ℝ) (H κ : ℕ) : ℝ :=
  (∑ b : B, (1 + localRate (ρ b) H) * Λ b) / (κ : ℝ)

/-- Definitional expansion of `jointBeta`. -/
theorem jointBeta_def {B : Type*} [Fintype B] (ρ Λ : B → ℝ) (H κ : ℕ) :
    jointBeta ρ Λ H κ = (∑ b : B, (1 + localRate (ρ b) H) * Λ b) / (κ : ℝ) := by rfl

/-- `jointBeta` is nonnegative when `0 ≤ ρ b ≤ 1` and `0 ≤ Λ b`. -/
theorem jointBeta_nonneg {B : Type*} [Fintype B] {ρ Λ : B → ℝ} (H κ : ℕ)
    (hρ : ∀ b, 0 ≤ ρ b ∧ ρ b ≤ 1) (hΛ : ∀ b, 0 ≤ Λ b) :
    0 ≤ jointBeta ρ Λ H κ := by
  rw [jointBeta_def]
  exact div_nonneg (Finset.sum_nonneg fun b _ ↦
    mul_nonneg (by linarith [localRate_nonneg H (hρ b).1 (hρ b).2]) (hΛ b)) (Nat.cast_nonneg κ)

/-- Potential weight `ω := 2 β / (1 - η)` (`dev:eq:jointconstants`). -/
noncomputable def jointOmega {B : Type*} [Fintype B] (σ : ℝ) (ρ Λ : B → ℝ) (H κ : ℕ) : ℝ :=
  2 * jointBeta ρ Λ H κ / (1 - learnContraction σ)

/-- Definitional expansion of `jointOmega`. -/
theorem jointOmega_def {B : Type*} [Fintype B] (σ : ℝ) (ρ Λ : B → ℝ) (H κ : ℕ) :
    jointOmega σ ρ Λ H κ = 2 * jointBeta ρ Λ H κ / (1 - learnContraction σ) := by rfl

/-- `jointOmega` is nonnegative under `0 < σ`, `0 ≤ ρ b ≤ 1`, `0 ≤ Λ b`. -/
theorem jointOmega_nonneg {B : Type*} [Fintype B] {σ : ℝ} {ρ Λ : B → ℝ} (H κ : ℕ)
    (hσ0 : 0 < σ) (hρ : ∀ b, 0 ≤ ρ b ∧ ρ b ≤ 1) (hΛ : ∀ b, 0 ≤ Λ b) :
    0 ≤ jointOmega σ ρ Λ H κ := by
  rw [jointOmega_def]
  exact div_nonneg (mul_nonneg (by norm_num) (jointBeta_nonneg H κ hρ hΛ))
    (sub_nonneg.mpr (learnContraction_lt_one hσ0).le)

/-- Joint contraction rate `τ := min { α, (1 - η) / 2 }` (`dev:eq:jointconstants`). -/
noncomputable def jointTau {B : Type*} [Fintype B] [Nonempty B]
    (μ σ : ℝ) (ρ : B → ℝ) (H κ : ℕ) : ℝ :=
  min (descentRate μ ρ H κ) ((1 - learnContraction σ) / 2)

/-- Definitional expansion of `jointTau`. -/
theorem jointTau_def {B : Type*} [Fintype B] [Nonempty B] (μ σ : ℝ) (ρ : B → ℝ) (H κ : ℕ) :
    jointTau μ σ ρ H κ = min (descentRate μ ρ H κ) ((1 - learnContraction σ) / 2) := by rfl

/-- `jointTau` is strictly positive when `0 < μ`, `0 < σ`, `0 < ρ b < 1`, `0 < H`,
and `0 < κ`. -/
theorem jointTau_pos {B : Type*} [Fintype B] [Nonempty B] {μ σ : ℝ} {ρ : B → ℝ} {H κ : ℕ}
    (hμ0 : 0 < μ) (hσ0 : 0 < σ) (hρ : ∀ b, 0 < ρ b ∧ ρ b < 1)
    (hH : 0 < H) (hκ : 0 < κ) :
    0 < jointTau μ σ ρ H κ := by
  rw [jointTau_def]
  exact lt_min (descentRate_pos hμ0 hρ hH hκ)
    (div_pos (sub_pos.mpr (learnContraction_lt_one hσ0)) (by norm_num))

/-- `jointTau` is strictly less than `1` when `μ ≤ 1`, `0 < ρ b < 1`, `0 < H`, and `0 < κ`. -/
theorem jointTau_lt_one {B : Type*} [Fintype B] [Nonempty B] {μ σ : ℝ} {ρ : B → ℝ} {H κ : ℕ}
    (hμ1 : μ ≤ 1) (hρ : ∀ b, 0 < ρ b ∧ ρ b < 1) (hH : 0 < H) (hκ : 0 < κ) :
    jointTau μ σ ρ H κ < 1 := by
  rw [jointTau_def]
  exact lt_of_le_of_lt (min_le_left _ _) (descentRate_lt_one hμ1 hρ hH hκ)

/-- Joint task--correction Lyapunov potential `𝒱(x, θhat) := Δ(x) + ω ‖θhat - ϑ‖`
(`dev:eq:jointconstants`). -/
noncomputable def jointPotential {B : Type*} {X : B → Type*} [Fintype B] {r : ℕ}
    (F : (∀ b, X b) → ℝ) (ϑ : EuclideanSpace ℝ (Fin r))
    (σ : ℝ) (ρ Λ : B → ℝ) (H κ : ℕ)
    (x : ∀ b, X b) (θhat : EuclideanSpace ℝ (Fin r)) : ℝ :=
  gap F x + jointOmega σ ρ Λ H κ * ‖θhat - ϑ‖

/-- Definitional expansion of `jointPotential`. -/
theorem jointPotential_def {B : Type*} {X : B → Type*} [Fintype B] {r : ℕ}
    (F : (∀ b, X b) → ℝ) (ϑ : EuclideanSpace ℝ (Fin r))
    (σ : ℝ) (ρ Λ : B → ℝ) (H κ : ℕ)
    (x : ∀ b, X b) (θhat : EuclideanSpace ℝ (Fin r)) :
    jointPotential F ϑ σ ρ Λ H κ x θhat =
      gap F x + jointOmega σ ρ Λ H κ * ‖θhat - ϑ‖ := by
  rfl

/-- On a finite product domain, `jointPotential` is nonnegative under standard parameter
ranges. -/
theorem jointPotential_nonneg {B : Type*} {X : B → Type*} [Fintype B] [∀ b, Finite (X b)] {r : ℕ}
    (F : (∀ b, X b) → ℝ) (ϑ : EuclideanSpace ℝ (Fin r))
    {σ : ℝ} {ρ Λ : B → ℝ} {H κ : ℕ}
    (hσ0 : 0 < σ) (hρ : ∀ b, 0 ≤ ρ b ∧ ρ b ≤ 1) (hΛ : ∀ b, 0 ≤ Λ b)
    (x : ∀ b, X b) (θhat : EuclideanSpace ℝ (Fin r)) :
    0 ≤ jointPotential F ϑ σ ρ Λ H κ x θhat := by
  rw [jointPotential_def]
  exact add_nonneg (gap_nonneg F x)
    (mul_nonneg (jointOmega_nonneg H κ hσ0 hρ hΛ) (norm_nonneg _))

/-- Reuse non-expansion (`eq:reuse-norm`): processing any finite list of already-evaluated probes
with exact Kaczmarz projections cannot increase the parameter error norm. -/
theorem reuse_norm_le {B : Type*} {X : B → Type*} {r : ℕ}
    {F G : (∀ b, X b) → ℝ} {φ : (∀ b, X b) → EuclideanSpace ℝ (Fin r)}
    {ϑ : EuclideanSpace ℝ (Fin r)} {c₀ : ℝ} {Λ : B → ℝ}
    (hres : StaticResidual F G φ ϑ c₀ Λ) (x : ∀ b, X b)
    (θhat_cal : EuclideanSpace ℝ (Fin r)) (probes : List (∀ b, X b)) :
    ‖probes.foldl (fun est probe ↦
        kaczmarzUpdate est (featDiff φ probe x) (residualDiff F G probe x))
      θhat_cal - ϑ‖ ≤ ‖θhat_cal - ϑ‖ := by
  induction probes generalizing θhat_cal with
  | nil => exact le_rfl
  | cons probe rest ih =>
    simp only [List.foldl_cons]
    refine (ih _).trans ?_
    rw [residualDiff_eq_inner hres probe x]
    exact kaczmarzUpdate_norm_le θhat_cal (featDiff φ probe x) ϑ

private lemma stronglyMeasurable_learnedCorrection {Ω B : Type*} {X : B → Type*} {r : ℕ}
    {m : MeasurableSpace Ω} (G : (∀ b, X b) → ℝ)
    (φ : (∀ b, X b) → EuclideanSpace ℝ (Fin r))
    {θhat : Ω → EuclideanSpace ℝ (Fin r)} (hθ : StronglyMeasurable[m] θhat)
    (L : ∀ b, X b → ℝ) (b : B) (u : X b) (y : ∀ b', X b') :
    StronglyMeasurable[m] (fun ω ↦ learnedCorrection G φ (θhat ω) L b u y) := by
  simp_rw [learnedCorrection_def]
  exact stronglyMeasurable_const.add (hθ.inner stronglyMeasurable_const)

private lemma integrable_learnedCorrection {Ω B : Type*} {X : B → Type*} {r : ℕ}
    {mΩ : MeasurableSpace Ω} {ℙ : Measure[mΩ] Ω} [IsProbabilityMeasure ℙ]
    (G : (∀ b, X b) → ℝ) (φ : (∀ b, X b) → EuclideanSpace ℝ (Fin r))
    {θhat : Ω → EuclideanSpace ℝ (Fin r)} (hθ_sm : StronglyMeasurable[mΩ] θhat)
    {ϑ : EuclideanSpace ℝ (Fin r)} (hθ_int : Integrable (fun ω ↦ ‖θhat ω - ϑ‖) ℙ)
    (L : ∀ b, X b → ℝ) (b : B) (u : X b) (y : ∀ b', X b') :
    Integrable (fun ω ↦ learnedCorrection G φ (θhat ω) L b u y) ℙ := by
  have hsm := (stronglyMeasurable_learnedCorrection G φ hθ_sm L b u y).aestronglyMeasurable
    (μ := ℙ)
  let c₀ : ℝ := |G (blockUpdate y b u) - G y - (L b u - L b (y b))|
  let d : ℝ := ‖φ (blockUpdate y b u) - φ y‖
  have hdom : Integrable (fun ω ↦ c₀ + d * (‖θhat ω - ϑ‖ + ‖ϑ‖)) ℙ :=
    (integrable_const c₀).add ((hθ_int.add (integrable_const ‖ϑ‖)).const_mul d)
  refine hdom.mono' hsm (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, learnedCorrection_def]
  have hnorm_θ : ‖θhat ω‖ ≤ ‖θhat ω - ϑ‖ + ‖ϑ‖ := by
    simpa [sub_add_cancel] using norm_add_le (θhat ω - ϑ) ϑ
  have hcs := abs_real_inner_le_norm (θhat ω) (φ (blockUpdate y b u) - φ y)
  have hmul : ‖θhat ω‖ * d ≤ d * (‖θhat ω - ϑ‖ + ‖ϑ‖) := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hnorm_θ (norm_nonneg _)
  exact (abs_add_le _ _).trans (add_le_add le_rfl (hcs.trans hmul))

/-- Single-epoch conditional contraction of `jointPotential` with arbitrary extra proposal reuse
(`prop:reuse` / `dev:thm:joint` one-step recurrence). -/
theorem joint_potential_step_reuse {Ω B : Type*} {X : B → Type*} [Fintype B] [Nonempty B]
    [∀ b, Finite (X b)] {r : ℕ} {m_pre m_cal mΩ : MeasurableSpace Ω}
    (hr : 0 < r) (hm1 : m_pre ≤ m_cal) (hm2 : m_cal ≤ mΩ)
    {ℙ : Measure[mΩ] Ω} [IsProbabilityMeasure ℙ]
    {F G : (∀ b, X b) → ℝ} {L : ∀ b, X b → ℝ}
    {φ : (∀ b, X b) → EuclideanSpace ℝ (Fin r)} {ϑ : EuclideanSpace ℝ (Fin r)}
    {c₀ : ℝ} {Λ : B → ℝ} (hres : StaticResidual F G φ ϑ c₀ Λ)
    {x xNext U z : Ω → ∀ b, X b}
    {a θhat θhat_cal θhat_next : Ω → EuclideanSpace ℝ (Fin r)}
    {extraProbes : Ω → List (∀ b, X b)}
    {σ μ : ℝ} {ρ : B → ℝ} {H κ : ℕ} (hκ : 0 < κ)
    (hx : DiscreteMeasurable m_pre x) (hxNext : DiscreteMeasurable mΩ xNext)
    (hU : DiscreteMeasurable mΩ U)
    (ha_meas : Measurable[mΩ] a) (ha_eq : ∀ᵐ ω ∂ℙ, a ω = featDiff φ (z ω) (x ω))
    (hθhat_sm : StronglyMeasurable[m_pre] θhat)
    (hθhat_sq : Integrable (fun ω ↦ ‖θhat ω - ϑ‖ ^ 2) ℙ)
    (hθhat_cal_sm : StronglyMeasurable[m_cal] θhat_cal)
    (hθhat_cal_eq : ∀ᵐ ω ∂ℙ,
      θhat_cal ω = kaczmarzUpdate (θhat ω) (a ω) (residualDiff F G (z ω) (x ω)))
    (hθhat_next_sm : AEStronglyMeasurable θhat_next ℙ)
    (hθhat_next_eq : ∀ᵐ ω ∂ℙ,
      θhat_next ω = (extraProbes ω).foldl
        (fun est probe ↦
          kaczmarzUpdate est (featDiff φ probe (x ω)) (residualDiff F G probe (x ω)))
        (θhat_cal ω))
    (hexc : ExcitingCalibration (m := m_pre) ℙ a σ)
    (hloc : CondLocalContraction (m := m_cal) ℙ L x U
      (fun ω ↦ learnedCorrection G φ (θhat_cal ω) L) ρ H)
    (heb : ∀ᵐ ω ∂ℙ, BlockErrorBound F μ (x ω))
    (hmerge : ∀ᵐ ω ∂ℙ, (∑ b : B, verifiedGain F (x ω) b (U ω b)) / (κ : ℝ) ≤
      F (x ω) - F (xNext ω)) :
    ℙ[(fun ω ↦ jointPotential F ϑ σ ρ Λ H κ (xNext ω) (θhat_next ω)) | m_pre] ≤ᵐ[ℙ]
      fun ω ↦ (1 - jointTau μ σ ρ H κ) *
        jointPotential F ϑ σ ρ Λ H κ (x ω) (θhat ω) := by
  have hm_pre_mΩ : m_pre ≤ mΩ := hm1.trans hm2
  have hσ_le : σ ≤ 1 := excitation_sigma_le_one hr hm_pre_mΩ ha_meas hexc
  have hσ0 : 0 < σ := ((excitingCalibration_iff (m := m_pre) ℙ a σ).mp hexc).1
  have hη_lt : learnContraction σ < 1 := learnContraction_lt_one hσ0
  obtain ⟨ω₀, _⟩ := heb.exists
  have hΛ : ∀ b, 0 ≤ Λ b := fun b ↦ staticResidual_bound_nonneg hres (x ω₀) b
  have hloc_iff := (condLocalContraction_iff (m := m_cal) ℙ L x U
    (fun ω ↦ learnedCorrection G φ (θhat_cal ω) L) ρ H).mp hloc
  have hρ : ∀ b, 0 ≤ ρ b ∧ ρ b ≤ 1 := fun b ↦ ⟨(hloc_iff.1 b).1.le, (hloc_iff.1 b).2.le⟩
  have hω_nn : 0 ≤ jointOmega σ ρ Λ H κ := jointOmega_nonneg H κ hσ0 hρ hΛ
  have hcal_norm_le : ∀ᵐ ω ∂ℙ, ‖θhat_cal ω - ϑ‖ ≤ ‖θhat ω - ϑ‖ := by
    filter_upwards [ha_eq, hθhat_cal_eq] with ω ha hcal
    rw [hcal, residualDiff_eq_inner hres, ← ha]
    exact kaczmarzUpdate_norm_le (θhat ω) (a ω) ϑ
  have hθhat_norm_int : Integrable (fun ω ↦ ‖θhat ω - ϑ‖) ℙ := by
    refine ((integrable_const (1 : ℝ)).add hθhat_sq).mono'
      ((hθhat_sm.mono hm_pre_mΩ).sub stronglyMeasurable_const).norm.aestronglyMeasurable ?_
    filter_upwards with ω
    simp only [Pi.add_apply, Real.norm_of_nonneg (norm_nonneg _)]
    nlinarith [norm_nonneg (θhat ω - ϑ), sq_nonneg (‖θhat ω - ϑ‖ - 1)]
  have hcal_norm_int : Integrable (fun ω ↦ ‖θhat_cal ω - ϑ‖) ℙ := by
    refine hθhat_norm_int.mono'
      ((hθhat_cal_sm.mono hm2).sub stronglyMeasurable_const).norm.aestronglyMeasurable ?_
    filter_upwards [hcal_norm_le] with ω hω
    simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hω
  have hnext_norm_le : ∀ᵐ ω ∂ℙ, ‖θhat_next ω - ϑ‖ ≤ ‖θhat_cal ω - ϑ‖ := by
    filter_upwards [hθhat_next_eq] with ω hnext
    rw [hnext]
    exact reuse_norm_le hres (x ω) (θhat_cal ω) (extraProbes ω)
  have hnext_norm_int : Integrable (fun ω ↦ ‖θhat_next ω - ϑ‖) ℙ := by
    refine hcal_norm_int.mono' (hθhat_next_sm.sub aestronglyMeasurable_const).norm ?_
    filter_upwards [hnext_norm_le] with ω hω
    simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hω
  have hRhat_prop : ∀ b u y,
      StronglyMeasurable[m_cal] (fun ω ↦ learnedCorrection G φ (θhat_cal ω) L b u y) ∧
        Integrable (fun ω ↦ learnedCorrection G φ (θhat_cal ω) L b u y) ℙ := fun b u y ↦
    ⟨stronglyMeasurable_learnedCorrection G φ hθhat_cal_sm L b u y,
      integrable_learnedCorrection G φ (hθhat_cal_sm.mono hm2) hcal_norm_int L b u y⟩
  let δ : Ω → B → ℝ := fun ω b ↦ Λ b * ‖θhat_cal ω - ϑ‖
  have hδ_prop : ∀ b,
      StronglyMeasurable[m_cal] (fun ω ↦ δ ω b) ∧ Integrable (fun ω ↦ δ ω b) ℙ := fun b ↦
    ⟨((hθhat_cal_sm.sub stronglyMeasurable_const).norm).const_mul (Λ b),
      hcal_norm_int.const_mul (Λ b)⟩
  have hunif : ∀ᵐ ω ∂ℙ, ∀ b u,
      |learnedCorrection G φ (θhat_cal ω) L b u (x ω) - exactCorrection F L b u (x ω)| ≤
        δ ω b :=
    Filter.Eventually.of_forall fun ω b u ↦
      learnedCorrection_uniform_error hres (θhat_cal ω) L b u (x ω)
  have hκpos : (0 : ℝ) < (κ : ℝ) := Nat.cast_pos.mpr hκ
  have hdrift_cal := expected_drift_of_uniform_random hm2
    (discreteMeasurable_mono hm1 hx) hxNext hU hRhat_prop hδ_prop hunif hloc heb hκpos hmerge
  have hdrift_cal' :
      ℙ[(fun ω ↦ gap F (xNext ω)) | m_cal] ≤ᵐ[ℙ]
        fun ω ↦ (1 - descentRate μ ρ H κ) * gap F (x ω) +
          jointBeta ρ Λ H κ * ‖θhat_cal ω - ϑ‖ := by
    filter_upwards [hdrift_cal] with ω hω
    refine hω.trans_eq ?_
    have hsum : (∑ b : B, (1 + localRate (ρ b) H) * (Λ b * ‖θhat_cal ω - ϑ‖)) =
        (∑ b : B, (1 + localRate (ρ b) H) * Λ b) * ‖θhat_cal ω - ϑ‖ := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    rw [descentRate_def, jointBeta_def, hsum]
    ring
  have hgap_x_sm : StronglyMeasurable[m_pre] (fun ω ↦ gap F (x ω)) :=
    hx.stronglyMeasurable_comp (gap F)
  have hgap_x_int : Integrable (fun ω ↦ gap F (x ω)) ℙ :=
    hx.integrable_comp hm_pre_mΩ (gap F)
  have hgap_next_int : Integrable (fun ω ↦ gap F (xNext ω)) ℙ :=
    hxNext.integrable_comp le_rfl (gap F)
  have hrhs_cal_int :
      Integrable (fun ω ↦ (1 - descentRate μ ρ H κ) * gap F (x ω) +
        jointBeta ρ Λ H κ * ‖θhat_cal ω - ϑ‖) ℙ :=
    (hgap_x_int.const_mul _).add (hcal_norm_int.const_mul _)
  have hcond_gap_mono := condExp_mono (m := m_pre) integrable_condExp hrhs_cal_int hdrift_cal'
  have htower : ℙ[ℙ[(fun ω ↦ gap F (xNext ω)) | m_cal] | m_pre] =ᵐ[ℙ]
      ℙ[(fun ω ↦ gap F (xNext ω)) | m_pre] :=
    condExp_condExp_of_le hm1 hm2
  have hce_rhs_add := condExp_add (hgap_x_int.const_mul (1 - descentRate μ ρ H κ))
    (hcal_norm_int.const_mul (jointBeta ρ Λ H κ)) m_pre
  have hce_rhs_smul1 := condExp_smul (μ := ℙ)
    (1 - descentRate μ ρ H κ) (fun ω ↦ gap F (x ω)) m_pre
  have hce_rhs_smul2 := condExp_smul (μ := ℙ)
    (jointBeta ρ Λ H κ) (fun ω ↦ ‖θhat_cal ω - ϑ‖) m_pre
  have hce_gap_x := condExp_of_stronglyMeasurable hm_pre_mΩ hgap_x_sm hgap_x_int
  have hparam_cal := condExp_paramError_le hr hm_pre_mΩ hres ha_meas ha_eq hθhat_sm hθhat_sq
    hθhat_cal_eq hexc
  have hparam_reuse := condExp_mono (m := m_pre) hnext_norm_int hcal_norm_int hnext_norm_le
  have hce_pot_add := condExp_add hgap_next_int (hnext_norm_int.const_mul (jointOmega σ ρ Λ H κ))
    m_pre
  have hce_pot_smul := condExp_smul (μ := ℙ)
    (jointOmega σ ρ Λ H κ) (fun ω ↦ ‖θhat_next ω - ϑ‖) m_pre
  have hβ_nn : 0 ≤ jointBeta ρ Λ H κ := jointBeta_nonneg H κ hρ hΛ
  filter_upwards [hcond_gap_mono, htower, hce_rhs_add, hce_rhs_smul1, hce_rhs_smul2,
    hparam_cal, hparam_reuse, hce_pot_add, hce_pot_smul]
    with ω hgm htw hadd1 hsm1 hsm2 hpc hpr haddp hsmp
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hgm htw hadd1 hsm1 hsm2 haddp hsmp
  have hgap_pre :
      ℙ[(fun ω' ↦ gap F (xNext ω')) | m_pre] ω ≤
        (1 - descentRate μ ρ H κ) * gap F (x ω) +
          jointBeta ρ Λ H κ * learnContraction σ * ‖θhat ω - ϑ‖ := by
    have h1 : ℙ[(fun ω' ↦ gap F (xNext ω')) | m_pre] ω ≤
        (1 - descentRate μ ρ H κ) * gap F (x ω) +
          jointBeta ρ Λ H κ * ℙ[(fun ω' ↦ ‖θhat_cal ω' - ϑ‖) | m_pre] ω := by
      rw [← htw]
      refine hgm.trans_eq ?_
      calc
        ℙ[(fun ω' ↦ (1 - descentRate μ ρ H κ) * gap F (x ω') +
            jointBeta ρ Λ H κ * ‖θhat_cal ω' - ϑ‖) | m_pre] ω
            = ℙ[(fun ω' ↦ (1 - descentRate μ ρ H κ) * gap F (x ω')) | m_pre] ω +
                ℙ[(fun ω' ↦ jointBeta ρ Λ H κ * ‖θhat_cal ω' - ϑ‖) | m_pre] ω := hadd1
        _ = (1 - descentRate μ ρ H κ) * ℙ[(fun ω' ↦ gap F (x ω')) | m_pre] ω +
              jointBeta ρ Λ H κ * ℙ[(fun ω' ↦ ‖θhat_cal ω' - ϑ‖) | m_pre] ω :=
            congrArg₂ (· + ·) hsm1 hsm2
        _ = (1 - descentRate μ ρ H κ) * gap F (x ω) +
              jointBeta ρ Λ H κ * ℙ[(fun ω' ↦ ‖θhat_cal ω' - ϑ‖) | m_pre] ω := by
            rw [hce_gap_x]
    have h2 : jointBeta ρ Λ H κ * ℙ[(fun ω' ↦ ‖θhat_cal ω' - ϑ‖) | m_pre] ω ≤
        jointBeta ρ Λ H κ * (learnContraction σ * ‖θhat ω - ϑ‖) :=
      mul_le_mul_of_nonneg_left hpc hβ_nn
    linarith [learnContraction_def σ]
  have hnorm_pre :
      ℙ[(fun ω' ↦ ‖θhat_next ω' - ϑ‖) | m_pre] ω ≤ learnContraction σ * ‖θhat ω - ϑ‖ :=
    hpr.trans (by simpa only [← learnContraction_def σ] using hpc)
  have hpot_pre :
      ℙ[(fun ω' ↦ jointPotential F ϑ σ ρ Λ H κ (xNext ω') (θhat_next ω')) | m_pre] ω ≤
        (1 - descentRate μ ρ H κ) * gap F (x ω) +
          (jointBeta ρ Λ H κ + jointOmega σ ρ Λ H κ) * learnContraction σ * ‖θhat ω - ϑ‖ := by
    have hpot_eq :
        ℙ[(fun ω' ↦ jointPotential F ϑ σ ρ Λ H κ (xNext ω') (θhat_next ω')) | m_pre] ω =
          ℙ[(fun ω' ↦ gap F (xNext ω')) | m_pre] ω +
            jointOmega σ ρ Λ H κ * ℙ[(fun ω' ↦ ‖θhat_next ω' - ϑ‖) | m_pre] ω := by
      simp_rw [jointPotential_def]
      calc
        ℙ[(fun ω' ↦ gap F (xNext ω') +
            jointOmega σ ρ Λ H κ * ‖θhat_next ω' - ϑ‖) | m_pre] ω
            = ℙ[(fun ω' ↦ gap F (xNext ω')) | m_pre] ω +
                ℙ[(fun ω' ↦ jointOmega σ ρ Λ H κ * ‖θhat_next ω' - ϑ‖) | m_pre] ω := haddp
        _ = ℙ[(fun ω' ↦ gap F (xNext ω')) | m_pre] ω +
              jointOmega σ ρ Λ H κ * ℙ[(fun ω' ↦ ‖θhat_next ω' - ϑ‖) | m_pre] ω :=
            congrArg (ℙ[(fun ω' ↦ gap F (xNext ω')) | m_pre] ω + ·) hsmp
    have hmul : jointOmega σ ρ Λ H κ * ℙ[(fun ω' ↦ ‖θhat_next ω' - ϑ‖) | m_pre] ω ≤
        jointOmega σ ρ Λ H κ * (learnContraction σ * ‖θhat ω - ϑ‖) :=
      mul_le_mul_of_nonneg_left hnorm_pre hω_nn
    linarith
  have hτ_le_α : jointTau μ σ ρ H κ ≤ descentRate μ ρ H κ := min_le_left _ _
  have hτ_le_η : jointTau μ σ ρ H κ ≤ (1 - learnContraction σ) / 2 := min_le_right _ _
  have hterm1 : (1 - descentRate μ ρ H κ) * gap F (x ω) ≤
      (1 - jointTau μ σ ρ H κ) * gap F (x ω) :=
    mul_le_mul_of_nonneg_right (sub_le_sub_left hτ_le_α 1) (gap_nonneg F (x ω))
  have hη_ne : 1 - learnContraction σ ≠ 0 := (sub_pos.mpr hη_lt).ne'
  have hmargin :
      (jointBeta ρ Λ H κ + jointOmega σ ρ Λ H κ) * learnContraction σ ≤
        jointOmega σ ρ Λ H κ * (1 - (1 - learnContraction σ) / 2) := by
    have hdiff :
        jointOmega σ ρ Λ H κ * (1 - (1 - learnContraction σ) / 2) -
          (jointBeta ρ Λ H κ + jointOmega σ ρ Λ H κ) * learnContraction σ =
          jointBeta ρ Λ H κ * (1 - learnContraction σ) := by
      rw [jointOmega_def]
      field_simp [hη_ne]
      ring
    have hnonneg : 0 ≤ jointBeta ρ Λ H κ * (1 - learnContraction σ) :=
      mul_nonneg hβ_nn (sub_pos.mpr hη_lt).le
    linarith
  have hmargin2 :
      jointOmega σ ρ Λ H κ * (1 - (1 - learnContraction σ) / 2) ≤
        (1 - jointTau μ σ ρ H κ) * jointOmega σ ρ Λ H κ := by
    rw [mul_comm (1 - jointTau μ σ ρ H κ)]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hτ_le_η 1) hω_nn
  have hterm2 :
      (jointBeta ρ Λ H κ + jointOmega σ ρ Λ H κ) * learnContraction σ * ‖θhat ω - ϑ‖ ≤
        (1 - jointTau μ σ ρ H κ) * (jointOmega σ ρ Λ H κ * ‖θhat ω - ϑ‖) := by
    have hle := mul_le_mul_of_nonneg_right (hmargin.trans hmargin2) (norm_nonneg (θhat ω - ϑ))
    linarith
  rw [jointPotential_def, mul_add]
  exact hpot_pre.trans (add_le_add hterm1 hterm2)

private lemma discreteMeasurable_next_of_lt {Ω Y : Type*} {mΩ : MeasurableSpace Ω}
    {ℋ : Filtration ℕ mΩ} {x : ℕ → Ω → Y} {K k : ℕ}
    (hx : ∀ j < K, DiscreteMeasurable (ℋ j) (x j)) (hxK : DiscreteMeasurable mΩ (x K))
    (hk : k < K) : DiscreteMeasurable mΩ (x (k + 1)) := by
  by_cases hk1 : k + 1 < K
  · exact discreteMeasurable_mono (ℋ.le (k + 1)) (hx (k + 1) hk1)
  · exact (by omega : k + 1 = K) ▸ hxK

private lemma stronglyMeasurable_next_of_lt {Ω E : Type*} [TopologicalSpace E]
    {mΩ : MeasurableSpace Ω} {ℋ : Filtration ℕ mΩ} {θ : ℕ → Ω → E} {K k : ℕ}
    (hθ : ∀ j < K, StronglyMeasurable[ℋ j] (θ j)) (hθK : StronglyMeasurable[mΩ] (θ K))
    (hk : k < K) : StronglyMeasurable[mΩ] (θ (k + 1)) := by
  by_cases hk1 : k + 1 < K
  · exact (hθ (k + 1) hk1).mono (ℋ.le (k + 1))
  · exact (by omega : k + 1 = K) ▸ hθK

/-- Proposition 10 (`prop:reuse`): joint geometric convergence of task error and parameter error
under deliberate exciting calibration plus any finite sequence of extra proposal projections. -/
theorem joint_potential_rate_reuse {Ω B : Type*} {X : B → Type*} [Fintype B] [Nonempty B]
    [∀ b, Finite (X b)] {r : ℕ} (hr : 0 < r) {mΩ : MeasurableSpace Ω}
    {ℙ : Measure[mΩ] Ω} [IsProbabilityMeasure ℙ]
    (ℋ : Filtration ℕ mΩ) (ℋ_cal : ℕ → MeasurableSpace Ω)
    {F G : (∀ b, X b) → ℝ} {L : ∀ b, X b → ℝ}
    {φ : (∀ b, X b) → EuclideanSpace ℝ (Fin r)} {ϑ : EuclideanSpace ℝ (Fin r)}
    {c₀ : ℝ} {Λ : B → ℝ} (hres : StaticResidual F G φ ϑ c₀ Λ)
    {x U z : ℕ → Ω → ∀ b, X b}
    {a θhat θhat_cal : ℕ → Ω → EuclideanSpace ℝ (Fin r)}
    {extraProbes : ℕ → Ω → List (∀ b, X b)}
    {σ μ : ℝ} {ρ : B → ℝ} {H κ K : ℕ} (hκ : 0 < κ)
    (hcal_le : ∀ k < K, ℋ k ≤ ℋ_cal k ∧ ℋ_cal k ≤ ℋ (k + 1))
    (hx : ∀ k < K, DiscreteMeasurable (ℋ k) (x k)) (hxK : DiscreteMeasurable mΩ (x K))
    (hU : ∀ k < K, DiscreteMeasurable mΩ (U k))
    (ha_meas : ∀ k < K, Measurable[mΩ] (a k))
    (ha_eq : ∀ k < K, ∀ᵐ ω ∂ℙ, a k ω = featDiff φ (z k ω) (x k ω))
    (hθhat : ∀ k < K, StronglyMeasurable[ℋ k] (θhat k))
    (hθhatK : StronglyMeasurable[mΩ] (θhat K))
    (hθhat0_sq : Integrable (fun ω ↦ ‖θhat 0 ω - ϑ‖ ^ 2) ℙ)
    (hθhat_cal_sm : ∀ k < K, StronglyMeasurable[ℋ_cal k] (θhat_cal k))
    (hθhat_cal_eq : ∀ k < K, ∀ᵐ ω ∂ℙ,
      θhat_cal k ω = kaczmarzUpdate (θhat k ω) (a k ω) (residualDiff F G (z k ω) (x k ω)))
    (hθhat_next_eq : ∀ k < K, ∀ᵐ ω ∂ℙ,
      θhat (k + 1) ω = (extraProbes k ω).foldl
        (fun est probe ↦
          kaczmarzUpdate est (featDiff φ probe (x k ω)) (residualDiff F G probe (x k ω)))
        (θhat_cal k ω))
    (hexc : ∀ k < K, ExcitingCalibration (m := ℋ k) ℙ (a k) σ)
    (hloc : ∀ k < K, CondLocalContraction (m := ℋ_cal k) ℙ L (x k) (U k)
      (fun ω ↦ learnedCorrection G φ (θhat_cal k ω) L) ρ H)
    (heb : ∀ k < K, ∀ᵐ ω ∂ℙ, BlockErrorBound F μ (x k ω))
    (hmerge : ∀ k < K, ∀ᵐ ω ∂ℙ,
      (∑ b : B, verifiedGain F (x k ω) b (U k ω b)) / (κ : ℝ) ≤
        F (x k ω) - F (x (k + 1) ω)) :
    ∫ ω, jointPotential F ϑ σ ρ Λ H κ (x K ω) (θhat K ω) ∂ℙ ≤
      (1 - jointTau μ σ ρ H κ) ^ K *
        ∫ ω, jointPotential F ϑ σ ρ Λ H κ (x 0 ω) (θhat 0 ω) ∂ℙ := by
  have hθ_sq : ∀ k ≤ K, Integrable (fun ω ↦ ‖θhat k ω - ϑ‖ ^ 2) ℙ := by
    intro k hk
    induction k with
    | zero => exact hθhat0_sq
    | succ k ih =>
      have hkK : k < K := hk
      have hsm_next : StronglyMeasurable[mΩ] (θhat (k + 1)) :=
        stronglyMeasurable_next_of_lt hθhat hθhatK hkK
      have hnorm_le : ∀ᵐ ω ∂ℙ, ‖θhat (k + 1) ω - ϑ‖ ≤ ‖θhat k ω - ϑ‖ := by
        filter_upwards [ha_eq k hkK, hθhat_cal_eq k hkK, hθhat_next_eq k hkK]
          with ω ha hcal hnext
        have h1 : ‖θhat (k + 1) ω - ϑ‖ ≤ ‖θhat_cal k ω - ϑ‖ := by
          rw [hnext]; exact reuse_norm_le hres (x k ω) (θhat_cal k ω) (extraProbes k ω)
        have h2 : ‖θhat_cal k ω - ϑ‖ ≤ ‖θhat k ω - ϑ‖ := by
          rw [hcal, residualDiff_eq_inner hres, ← ha]
          exact kaczmarzUpdate_norm_le (θhat k ω) (a k ω) ϑ
        exact h1.trans h2
      have hsm_sq : AEStronglyMeasurable (fun ω ↦ ‖θhat (k + 1) ω - ϑ‖ ^ 2) ℙ :=
        ((hsm_next.sub stronglyMeasurable_const).norm.pow 2).aestronglyMeasurable
      refine (ih hkK.le).mono' hsm_sq ?_
      filter_upwards [hnorm_le] with ω hω
      simpa only [Real.norm_of_nonneg (sq_nonneg _)] using
        sq_le_sq' (by linarith [norm_nonneg (θhat (k + 1) ω - ϑ)]) hω
  have hθ_sm : ∀ k ≤ K, StronglyMeasurable[mΩ] (θhat k) := fun k hk ↦ by
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact hθhatK
    · exact (hθhat k hlt).mono (ℋ.le k)
  have hx_dm : ∀ k ≤ K, DiscreteMeasurable mΩ (x k) := fun k hk ↦ by
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact hxK
    · exact discreteMeasurable_mono (ℋ.le k) (hx k hlt)
  have h𝒱_int : ∀ k ≤ K,
      Integrable (fun ω ↦ jointPotential F ϑ σ ρ Λ H κ (x k ω) (θhat k ω)) ℙ := by
    intro k hk
    have hgap_int := (hx_dm k hk).integrable_comp (ℙ := ℙ) le_rfl (gap F)
    have hnorm_int : Integrable (fun ω ↦ ‖θhat k ω - ϑ‖) ℙ := by
      refine ((integrable_const (1 : ℝ)).add (hθ_sq k hk)).mono'
        ((hθ_sm k hk).sub stronglyMeasurable_const).norm.aestronglyMeasurable ?_
      filter_upwards with ω
      simp only [Pi.add_apply, Real.norm_of_nonneg (norm_nonneg _)]
      nlinarith [norm_nonneg (θhat k ω - ϑ), sq_nonneg (‖θhat k ω - ϑ‖ - 1)]
    simp_rw [jointPotential_def]
    exact hgap_int.add (hnorm_int.const_mul _)
  have hmain : ∀ k ≤ K,
      ∫ ω, jointPotential F ϑ σ ρ Λ H κ (x k ω) (θhat k ω) ∂ℙ ≤
        (1 - jointTau μ σ ρ H κ) ^ k *
          ∫ ω, jointPotential F ϑ σ ρ Λ H κ (x 0 ω) (θhat 0 ω) ∂ℙ := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hkK : k < K := hk
      have hstep := joint_potential_step_reuse hr (hcal_le k hkK).1
        ((hcal_le k hkK).2.trans (ℋ.le (k + 1))) hres hκ (hx k hkK)
        (discreteMeasurable_next_of_lt hx hxK hkK) (hU k hkK) (ha_meas k hkK) (ha_eq k hkK)
        (hθhat k hkK) (hθ_sq k hkK.le) (hθhat_cal_sm k hkK) (hθhat_cal_eq k hkK)
        (hθ_sm (k + 1) hk).aestronglyMeasurable (hθhat_next_eq k hkK)
        (hexc k hkK) (hloc k hkK) (heb k hkK) (hmerge k hkK)
      have hint_mono := integral_mono_ae integrable_condExp
        ((h𝒱_int k hkK.le).const_mul (1 - jointTau μ σ ρ H κ)) hstep
      rw [integral_condExp (ℋ.le k), integral_const_mul] at hint_mono
      obtain ⟨ω, hω⟩ := (heb 0 (Nat.zero_lt_of_ne_zero (by omega))).exists
      have heb0 := (blockErrorBound_iff F μ (x 0 ω)).mp hω
      have hloc0 := (condLocalContraction_iff (m := ℋ_cal 0) ℙ L (x 0) (U 0)
        (fun ω' ↦ learnedCorrection G φ (θhat_cal 0 ω') L) ρ H).mp
        (hloc 0 (Nat.zero_lt_of_ne_zero (by omega)))
      have hτ_nn : 0 ≤ 1 - jointTau μ σ ρ H κ :=
        sub_nonneg.mpr (jointTau_lt_one heb0.2.1 hloc0.1 hloc0.2.1 hκ).le
      have hmul := mul_le_mul_of_nonneg_left (ih hkK.le) hτ_nn
      rw [← mul_assoc, ← pow_succ'] at hmul
      exact hint_mono.trans hmul
  exact hmain K le_rfl

/-- Theorem 9 (`dev:thm:joint`): joint geometric contraction of task error and parameter error
under Algorithm 1 (`bestColorMerge`) and Assumptions 2, 3, `dev:ass:features`, and
`dev:ass:excitation` (without extra proposal reuse). -/
theorem joint_potential_rate {Ω B : Type*} {X : B → Type*} [Fintype B] [Nonempty B]
    [∀ b, Finite (X b)] {r : ℕ} (hr : 0 < r) {mΩ : MeasurableSpace Ω}
    {ℙ : Measure[mΩ] Ω} [IsProbabilityMeasure ℙ]
    (ℋ : Filtration ℕ mΩ) (ℋ_cal : ℕ → MeasurableSpace Ω)
    {A : Type*} [Fintype A] {F G : (∀ b, X b) → ℝ} {L : ∀ b, X b → ℝ}
    {N : A → Set B} {ℓ : A → (∀ b, X b) → ℝ} {κ : ℕ}
    (hF : IsFactorDecomp F N ℓ) (χ : (depGraph N).Coloring (Fin κ))
    {φ : (∀ b, X b) → EuclideanSpace ℝ (Fin r)} {ϑ : EuclideanSpace ℝ (Fin r)}
    {c₀ : ℝ} {Λ : B → ℝ} (hres : StaticResidual F G φ ϑ c₀ Λ)
    {x U z : ℕ → Ω → ∀ b, X b} {a θhat : ℕ → Ω → EuclideanSpace ℝ (Fin r)}
    {σ μ : ℝ} {ρ : B → ℝ} {H K : ℕ}
    (hcal_le : ∀ k < K, ℋ k ≤ ℋ_cal k ∧ ℋ_cal k ≤ ℋ (k + 1))
    (hx : ∀ k < K, DiscreteMeasurable (ℋ k) (x k)) (hxK : DiscreteMeasurable mΩ (x K))
    (hU : ∀ k < K, DiscreteMeasurable mΩ (U k))
    (ha_meas : ∀ k < K, Measurable[mΩ] (a k))
    (ha_eq : ∀ k < K, ∀ᵐ ω ∂ℙ, a k ω = featDiff φ (z k ω) (x k ω))
    (hθhat0 : StronglyMeasurable[ℋ 0] (θhat 0))
    (hθhat_succ : ∀ k < K, StronglyMeasurable[ℋ_cal k] (θhat (k + 1)))
    (hθhat0_sq : Integrable (fun ω ↦ ‖θhat 0 ω - ϑ‖ ^ 2) ℙ)
    (hθhat_succ_eq : ∀ k < K, ∀ᵐ ω ∂ℙ,
      θhat (k + 1) ω = kaczmarzUpdate (θhat k ω) (a k ω) (residualDiff F G (z k ω) (x k ω)))
    (hexc : ∀ k < K, ExcitingCalibration (m := ℋ k) ℙ (a k) σ)
    (hloc : ∀ k < K, CondLocalContraction (m := ℋ_cal k) ℙ L (x k) (U k)
      (fun ω ↦ learnedCorrection G φ (θhat (k + 1) ω) L) ρ H)
    (heb : ∀ k < K, ∀ᵐ ω ∂ℙ, BlockErrorBound F μ (x k ω))
    (hnext : ∀ k < K, ∀ᵐ ω ∂ℙ, x (k + 1) ω = bestColorMerge F χ (x k ω) (U k ω)) :
    ∫ ω, jointPotential F ϑ σ ρ Λ H κ (x K ω) (θhat K ω) ∂ℙ ≤
      (1 - jointTau μ σ ρ H κ) ^ K *
        ∫ ω, jointPotential F ϑ σ ρ Λ H κ (x 0 ω) (θhat 0 ω) ∂ℙ := by
  have hκ : 0 < κ := Fin.pos (χ (Classical.arbitrary B))
  have hθhat : ∀ k < K, StronglyMeasurable[ℋ k] (θhat k) := fun k hk ↦ by
    cases k with
    | zero => exact hθhat0
    | succ j => exact (hθhat_succ j (by omega)).mono (hcal_le j (by omega)).2
  have hθhatK : StronglyMeasurable[mΩ] (θhat K) := by
    cases K with
    | zero => exact hθhat0.mono (ℋ.le 0)
    | succ j =>
      exact (hθhat_succ j (Nat.lt_succ_self j)).mono
        ((hcal_le j (Nat.lt_succ_self j)).2.trans (ℋ.le (j + 1)))
  have hmerge : ∀ k < K, ∀ᵐ ω ∂ℙ,
      (∑ b : B, verifiedGain F (x k ω) b (U k ω b)) / (κ : ℝ) ≤
        F (x k ω) - F (x (k + 1) ω) := fun k hk ↦
    (hnext k hk).mono fun ω hω ↦ by rw [hω]; exact bestColorMerge_gain_ge_avg hF χ (x k ω) (U k ω)
  exact joint_potential_rate_reuse (extraProbes := fun _ _ ↦ []) hr ℋ ℋ_cal hres hκ hcal_le hx hxK
    hU ha_meas ha_eq hθhat hθhatK hθhat0_sq (fun k hk ↦ hθhat_succ k hk) hθhat_succ_eq
    (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ rfl) hexc hloc heb hmerge

/-- Deterministic-initialization specialization of Theorem 9 (`dev:thm:joint`, `dev:eq:joint`). -/
theorem joint_potential_rate_det {Ω B : Type*} {X : B → Type*} [Fintype B] [Nonempty B]
    [∀ b, Finite (X b)] {r : ℕ} (hr : 0 < r) {mΩ : MeasurableSpace Ω}
    {ℙ : Measure[mΩ] Ω} [IsProbabilityMeasure ℙ]
    (ℋ : Filtration ℕ mΩ) (ℋ_cal : ℕ → MeasurableSpace Ω)
    {A : Type*} [Fintype A] {F G : (∀ b, X b) → ℝ} {L : ∀ b, X b → ℝ}
    {N : A → Set B} {ℓ : A → (∀ b, X b) → ℝ} {κ : ℕ}
    (hF : IsFactorDecomp F N ℓ) (χ : (depGraph N).Coloring (Fin κ))
    {φ : (∀ b, X b) → EuclideanSpace ℝ (Fin r)} {ϑ : EuclideanSpace ℝ (Fin r)}
    {c₀ : ℝ} {Λ : B → ℝ} (hres : StaticResidual F G φ ϑ c₀ Λ)
    {x U z : ℕ → Ω → ∀ b, X b} {a θhat : ℕ → Ω → EuclideanSpace ℝ (Fin r)}
    {σ μ : ℝ} {ρ : B → ℝ} {H K : ℕ}
    (x₀ : ∀ b, X b) (θhat₀ : EuclideanSpace ℝ (Fin r))
    (hx0 : ∀ ω, x 0 ω = x₀) (hθ0 : ∀ ω, θhat 0 ω = θhat₀)
    (hcal_le : ∀ k < K, ℋ k ≤ ℋ_cal k ∧ ℋ_cal k ≤ ℋ (k + 1))
    (hx : ∀ k < K, DiscreteMeasurable (ℋ k) (x k)) (hxK : DiscreteMeasurable mΩ (x K))
    (hU : ∀ k < K, DiscreteMeasurable mΩ (U k))
    (ha_meas : ∀ k < K, Measurable[mΩ] (a k))
    (ha_eq : ∀ k < K, ∀ᵐ ω ∂ℙ, a k ω = featDiff φ (z k ω) (x k ω))
    (hθhat_succ : ∀ k < K, StronglyMeasurable[ℋ_cal k] (θhat (k + 1)))
    (hθhat_succ_eq : ∀ k < K, ∀ᵐ ω ∂ℙ,
      θhat (k + 1) ω = kaczmarzUpdate (θhat k ω) (a k ω) (residualDiff F G (z k ω) (x k ω)))
    (hexc : ∀ k < K, ExcitingCalibration (m := ℋ k) ℙ (a k) σ)
    (hloc : ∀ k < K, CondLocalContraction (m := ℋ_cal k) ℙ L (x k) (U k)
      (fun ω ↦ learnedCorrection G φ (θhat (k + 1) ω) L) ρ H)
    (heb : ∀ k < K, ∀ᵐ ω ∂ℙ, BlockErrorBound F μ (x k ω))
    (hnext : ∀ k < K, ∀ᵐ ω ∂ℙ, x (k + 1) ω = bestColorMerge F χ (x k ω) (U k ω)) :
    ∫ ω, jointPotential F ϑ σ ρ Λ H κ (x K ω) (θhat K ω) ∂ℙ ≤
      (1 - jointTau μ σ ρ H κ) ^ K * jointPotential F ϑ σ ρ Λ H κ x₀ θhat₀ := by
  have hθ0_eq : θhat 0 = fun _ ↦ θhat₀ := funext hθ0
  have hθhat0 : StronglyMeasurable[ℋ 0] (θhat 0) := by
    rw [hθ0_eq]; exact stronglyMeasurable_const
  have hθhat0_sq : Integrable (fun ω ↦ ‖θhat 0 ω - ϑ‖ ^ 2) ℙ := by
    simp_rw [hθ0]; exact integrable_const _
  have hrate := joint_potential_rate hr ℋ ℋ_cal hF χ hres hcal_le hx hxK hU ha_meas ha_eq
    hθhat0 hθhat_succ hθhat0_sq hθhat_succ_eq hexc hloc heb hnext
  have hint0 : ∫ ω, jointPotential F ϑ σ ρ Λ H κ (x 0 ω) (θhat 0 ω) ∂ℙ =
      jointPotential F ϑ σ ρ Λ H κ x₀ θhat₀ := by
    simp_rw [hx0, hθ0, integral_const, probReal_univ, one_smul]
  rwa [hint0] at hrate

end JointContractionAndReuse

/-! ### Unstructured-Objective Indistinguishability (`dev:sec:structure`) -/

section UnstructuredImpossibility

/-- Unstructured-objective impossibility (`dev:sec:structure`): on an arbitrary objective taking
values in `[lo, lo + M]`, any finite transcript `Q` omitting `blockUpdate x b₀ u₀` admits two
objectives `F₁, F₂` in `[lo, lo + M]` that agree identically on all queried states `Q` (hence
induce the same transcript and surrogate `Rhat`), yet differ by `M` at `blockUpdate x b₀ u₀`,
forcing worst-case correction error at least `M / 2` whenever `x ∈ Q`. -/
theorem unstructured_indistinguishable_error {B : Type*} {X : B → Type*}
    (x : ∀ b, X b) (b₀ : B) (u₀ : X b₀)
    (Q : Finset (∀ b, X b)) (hz₀ : blockUpdate x b₀ u₀ ∉ Q)
    {lo M : ℝ} (hM : 0 ≤ M) :
    ∃ F₁ F₂ : (∀ b, X b) → ℝ,
      (∀ z, F₁ z ∈ Set.Icc lo (lo + M)) ∧
      (∀ z, F₂ z ∈ Set.Icc lo (lo + M)) ∧
      (∀ z ∈ Q, F₁ z = F₂ z) ∧
      F₂ (blockUpdate x b₀ u₀) - F₁ (blockUpdate x b₀ u₀) = M ∧
      (x ∈ Q → ∀ (L : ∀ b, X b → ℝ) (Rhat : ∀ b, X b → (∀ b', X b') → ℝ),
        exactCorrection F₂ L b₀ u₀ x - exactCorrection F₁ L b₀ u₀ x = M ∧
        M / 2 ≤ max |Rhat b₀ u₀ x - exactCorrection F₁ L b₀ u₀ x|
          |Rhat b₀ u₀ x - exactCorrection F₂ L b₀ u₀ x|) := by
  classical
  let z₀ := blockUpdate x b₀ u₀
  let F₁ : (∀ b, X b) → ℝ := fun _ ↦ lo
  let F₂ : (∀ b, X b) → ℝ := fun z ↦ if z = z₀ then lo + M else lo
  refine ⟨F₁, F₂, fun _ ↦ ⟨le_rfl, by linarith⟩, fun z ↦ ?_, fun z hz ↦ ?_, ?_, ?_⟩
  · dsimp only [F₂]; split_ifs <;> exact ⟨by linarith, by linarith⟩
  · have hne : z ≠ z₀ := fun h ↦ hz₀ (by change z₀ ∈ Q; rw [← h]; exact hz)
    simp [F₁, F₂, hne]
  · simp [F₁, F₂, z₀]
  · intro hxQ L Rhat
    have hxne : x ≠ z₀ := fun h ↦ hz₀ (by change z₀ ∈ Q; rw [← h]; exact hxQ)
    have hdiff : exactCorrection F₂ L b₀ u₀ x - exactCorrection F₁ L b₀ u₀ x = M := by
      simp [exactCorrection_def, condChange_def, F₁, F₂, z₀, hxne]; ring
    refine ⟨hdiff, ?_⟩
    have h1 : exactCorrection F₂ L b₀ u₀ x - Rhat b₀ u₀ x ≤
        |Rhat b₀ u₀ x - exactCorrection F₂ L b₀ u₀ x| := by
      rw [abs_sub_comm]; exact le_abs_self _
    have h2 : Rhat b₀ u₀ x - exactCorrection F₁ L b₀ u₀ x ≤
        |Rhat b₀ u₀ x - exactCorrection F₁ L b₀ u₀ x| :=
      le_abs_self _
    have hle1 : |Rhat b₀ u₀ x - exactCorrection F₁ L b₀ u₀ x| ≤
        max |Rhat b₀ u₀ x - exactCorrection F₁ L b₀ u₀ x|
          |Rhat b₀ u₀ x - exactCorrection F₂ L b₀ u₀ x| := le_max_left _ _
    have hle2 : |Rhat b₀ u₀ x - exactCorrection F₂ L b₀ u₀ x| ≤
        max |Rhat b₀ u₀ x - exactCorrection F₁ L b₀ u₀ x|
          |Rhat b₀ u₀ x - exactCorrection F₂ L b₀ u₀ x| := le_max_right _ _
    linarith

end UnstructuredImpossibility

end Papers.arxiv_2610_28286

end
