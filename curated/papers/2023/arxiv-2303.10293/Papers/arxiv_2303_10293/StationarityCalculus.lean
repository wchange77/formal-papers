module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Knaup, Panagiotis Tsiotras,
   "Covariance Steering for Systems Subject to Unknown Parameters", arXiv:2303.10293 (v1),
   https://arxiv.org/abs/2303.10293. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2303_10293.Linearization

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Unified Decision Space, Continuous-Affine Calculus, and First-Order Agreement

Constructs the unified finite-dimensional Euclidean decision space `DecisionVec N nx nu np`
for `(pol, pyr)`, develops continuous-affine and first-order Fréchet agreement (`FirstOrderAgree`)
calculus, and proves entrywise and coordinate-level affinity and first-order tangency rules for
bilinear, trilinear, square-root, and quadratic-form operations.

## Main declarations

- `Papers.arxiv_2303_10293.DecisionCoord`,
  `Papers.arxiv_2303_10293.DecisionVec`,
  `Papers.arxiv_2303_10293.unpackPolicy`,
  `Papers.arxiv_2303_10293.unpackPyramid`,
  `Papers.arxiv_2303_10293.packDecision`,
  `Papers.arxiv_2303_10293.decisionEquivEuclidean`: unified Euclidean space for `(pol, pyr)`.
- `Papers.arxiv_2303_10293.IsContinuousAffine`,
  `Papers.arxiv_2303_10293.FirstOrderAgree`: continuous-affine and first-order Taylor agreement
  predicates and calculus rules.

## Source correspondence

Supports the differentiability, convexity, and linearization-point tangency proofs of Section 3.2
(Problem (16), Theorem 1) in
`single_column.tex` (`arXiv:2303.10293v1`).

## Formalization Notes

None in this module.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2303_10293

/-! ### 1. Unified Euclidean Decision Space for `(pol, pyr)` -/

/-- Flat coordinate index type for the joint decision vector `(pol, pyr)`. -/
abbrev DecisionCoord (N nx nu np : ℕ) : Type :=
  PolicyCoord N nx nu ⊕ PyramidCoord N nx np

/-- Canonical finite-dimensional real Hilbert space carrying `(pol, pyr)`. -/
abbrev DecisionVec (N nx nu np : ℕ) : Type :=
  EuclideanSpace ℝ (DecisionCoord N nx nu np)

/-- Extracts the affine feedback policy `pol` from `z : DecisionVec N nx nu np`. -/
def unpackPolicy {N nx nu np : ℕ} (z : DecisionVec N nx nu np) :
    AffineFeedbackPolicy N nx nu where
  gain k i j := z (Sum.inl (k, Sum.inl (i, j)))
  feedforward k i := z (Sum.inl (k, Sum.inr i))

/-- Extracts the moment pyramid `pyr` from `z : DecisionVec N nx nu np`. -/
def unpackPyramid {N nx nu np : ℕ} (z : DecisionVec N nx nu np) :
    MomentPyramid N nx np where
  mean t α i := z (Sum.inr ⟨t, Sum.inl (α, i)⟩)
  stateCov t α β i j := z (Sum.inr ⟨t, Sum.inr (Sum.inl (α, β, i, j))⟩)
  paramCov t α β i := z (Sum.inr ⟨t, Sum.inr (Sum.inr (α, β, i))⟩)

/-- Packs `(pol, pyr)` into `DecisionVec N nx nu np`. -/
def packDecision {N nx nu np : ℕ} (pol : AffineFeedbackPolicy N nx nu)
    (pyr : MomentPyramid N nx np) : DecisionVec N nx nu np :=
  (WithLp.equiv 2 (DecisionCoord N nx nu np → ℝ)).symm fun idx ↦
    match idx with
    | Sum.inl (k, Sum.inl (i, j)) => pol.gain k i j
    | Sum.inl (k, Sum.inr i) => pol.feedforward k i
    | Sum.inr ⟨t, Sum.inl (α, i)⟩ => pyr.mean t α i
    | Sum.inr ⟨t, Sum.inr (Sum.inl (α, β, i, j))⟩ => pyr.stateCov t α β i j
    | Sum.inr ⟨t, Sum.inr (Sum.inr (α, β, i))⟩ => pyr.paramCov t α β i

/-- Linear equivalence identifying `AffineFeedbackPolicy N nx nu × MomentPyramid N nx np` with
`DecisionVec N nx nu np`. -/
def decisionEquivEuclidean (N nx nu np : ℕ) :
    (AffineFeedbackPolicy N nx nu × MomentPyramid N nx np) ≃ₗ[ℝ] DecisionVec N nx nu np where
  toFun p := packDecision p.1 p.2
  invFun z := (unpackPolicy z, unpackPyramid z)
  left_inv p := by
    rcases p with ⟨pol, pyr⟩
    ext <;> rfl
  right_inv z := by
    ext idx
    rcases idx with ⟨k, ⟨i, j⟩ | i⟩ | ⟨t, ⟨α, i⟩ | ⟨α, β, i, j⟩ | ⟨α, β, i⟩⟩ <;> rfl
  map_add' p q := by
    ext idx
    rcases idx with ⟨k, ⟨i, j⟩ | i⟩ | ⟨t, ⟨α, i⟩ | ⟨α, β, i, j⟩ | ⟨α, β, i⟩⟩ <;>
      simp [packDecision]
  map_smul' c p := by
    ext idx
    rcases idx with ⟨k, ⟨i, j⟩ | i⟩ | ⟨t, ⟨α, i⟩ | ⟨α, β, i, j⟩ | ⟨α, β, i⟩⟩ <;>
      simp [packDecision]

@[simp, grind =]
theorem unpackPolicy_gain {N nx nu np : ℕ} (z : DecisionVec N nx nu np)
    (k : Fin N) (i : Fin nu) (j : Fin nx) :
    (unpackPolicy z).gain k i j = z (Sum.inl (k, Sum.inl (i, j))) := by rfl

@[simp, grind =]
theorem unpackPolicy_feedforward {N nx nu np : ℕ} (z : DecisionVec N nx nu np)
    (k : Fin N) (i : Fin nu) :
    (unpackPolicy z).feedforward k i = z (Sum.inl (k, Sum.inr i)) := by rfl

@[simp, grind =]
theorem unpackPyramid_mean {N nx nu np : ℕ} (z : DecisionVec N nx nu np)
    (t : Fin (N + 1)) (α : WordUpTo np (N - t.val)) (i : Fin nx) :
    (unpackPyramid z).mean t α i = z (Sum.inr ⟨t, Sum.inl (α, i)⟩) := by rfl

@[simp, grind =]
theorem unpackPyramid_stateCov {N nx nu np : ℕ} (z : DecisionVec N nx nu np)
    (t : Fin (N + 1)) (α β : WordUpTo np (N - t.val)) (i j : Fin nx) :
    (unpackPyramid z).stateCov t α β i j =
      z (Sum.inr ⟨t, Sum.inr (Sum.inl (α, β, i, j))⟩) := by rfl

@[simp, grind =]
theorem unpackPyramid_paramCov {N nx nu np : ℕ} (z : DecisionVec N nx nu np)
    (t : Fin (N + 1)) (α β : WordUpTo np (N - t.val)) (i : Fin nx) :
    (unpackPyramid z).paramCov t α β i =
      z (Sum.inr ⟨t, Sum.inr (Sum.inr (α, β, i))⟩) := by rfl

@[simp, grind =]
theorem unpackPolicy_packDecision {N nx nu np : ℕ} (pol : AffineFeedbackPolicy N nx nu)
    (pyr : MomentPyramid N nx np) : unpackPolicy (packDecision pol pyr) = pol :=
  AffineFeedbackPolicy.ext_fields
    (show (unpackPolicy (packDecision pol pyr)).gain = pol.gain by ext; rfl)
    (show (unpackPolicy (packDecision pol pyr)).feedforward = pol.feedforward by ext; rfl)

@[simp, grind =]
theorem unpackPyramid_packDecision {N nx nu np : ℕ} (pol : AffineFeedbackPolicy N nx nu)
    (pyr : MomentPyramid N nx np) : unpackPyramid (packDecision pol pyr) = pyr :=
  MomentPyramid.ext
    (fun t α ↦ show (unpackPyramid (packDecision pol pyr)).mean t α = pyr.mean t α by rfl)
    (fun t α β ↦
      show (unpackPyramid (packDecision pol pyr)).stateCov t α β = pyr.stateCov t α β by rfl)
    (fun t α β ↦
      show (unpackPyramid (packDecision pol pyr)).paramCov t α β = pyr.paramCov t α β by rfl)

@[simp, grind =]
theorem packDecision_unpack {N nx nu np : ℕ} (z : DecisionVec N nx nu np) :
    packDecision (unpackPolicy z) (unpackPyramid z) = z :=
  (decisionEquivEuclidean N nx nu np).right_inv z

@[simp, grind =]
theorem packDecision_zero {N nx nu np : ℕ} :
    packDecision (0 : AffineFeedbackPolicy N nx nu) (0 : MomentPyramid N nx np) = 0 :=
  show packDecision (0 : AffineFeedbackPolicy N nx nu) (0 : MomentPyramid N nx np) = 0 from
    (decisionEquivEuclidean N nx nu np).map_zero

@[simp, grind =]
theorem packDecision_add {N nx nu np : ℕ} (p₁ p₂ : AffineFeedbackPolicy N nx nu)
    (q₁ q₂ : MomentPyramid N nx np) :
    packDecision (p₁ + p₂) (q₁ + q₂) = packDecision p₁ q₁ + packDecision p₂ q₂ :=
  (decisionEquivEuclidean N nx nu np).map_add (p₁, q₁) (p₂, q₂)

@[simp, grind =]
theorem packDecision_smul {N nx nu np : ℕ} (c : ℝ) (p : AffineFeedbackPolicy N nx nu)
    (q : MomentPyramid N nx np) :
    packDecision (c • p) (c • q) = c • packDecision p q :=
  (decisionEquivEuclidean N nx nu np).map_smul c (p, q)

@[simp, grind =]
theorem unpackPolicy_zero {N nx nu np : ℕ} :
    unpackPolicy (0 : DecisionVec N nx nu np) = 0 :=
  congr_arg Prod.fst (decisionEquivEuclidean N nx nu np).symm.map_zero

@[simp, grind =]
theorem unpackPolicy_add {N nx nu np : ℕ} (z₁ z₂ : DecisionVec N nx nu np) :
    unpackPolicy (z₁ + z₂) = unpackPolicy z₁ + unpackPolicy z₂ :=
  congr_arg Prod.fst ((decisionEquivEuclidean N nx nu np).symm.map_add z₁ z₂)

@[simp, grind =]
theorem unpackPolicy_smul {N nx nu np : ℕ} (c : ℝ) (z : DecisionVec N nx nu np) :
    unpackPolicy (c • z) = c • unpackPolicy z :=
  congr_arg Prod.fst ((decisionEquivEuclidean N nx nu np).symm.map_smul c z)

@[simp, grind =]
theorem unpackPyramid_zero {N nx nu np : ℕ} :
    unpackPyramid (0 : DecisionVec N nx nu np) = 0 :=
  congr_arg Prod.snd (decisionEquivEuclidean N nx nu np).symm.map_zero

@[simp, grind =]
theorem unpackPyramid_add {N nx nu np : ℕ} (z₁ z₂ : DecisionVec N nx nu np) :
    unpackPyramid (z₁ + z₂) = unpackPyramid z₁ + unpackPyramid z₂ :=
  congr_arg Prod.snd ((decisionEquivEuclidean N nx nu np).symm.map_add z₁ z₂)

@[simp, grind =]
theorem unpackPyramid_smul {N nx nu np : ℕ} (c : ℝ) (z : DecisionVec N nx nu np) :
    unpackPyramid (c • z) = c • unpackPyramid z :=
  congr_arg Prod.snd ((decisionEquivEuclidean N nx nu np).symm.map_smul c z)

/-! ### 2. Continuous-Affine and First-Order Agreement Calculus -/

/-- Predicate asserting that `f : E → ℝ` is continuous affine: `f z = ℓ z + c` for some
`ℓ : E →L[ℝ] ℝ` and `c : ℝ`. -/
@[expose] def IsContinuousAffine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) : Prop :=
  ∃ (ℓ : E →L[ℝ] ℝ) (c : ℝ), ∀ z, f z = ℓ z + c

namespace IsContinuousAffine

section Basic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem const (c : ℝ) : IsContinuousAffine (fun _ : E ↦ c) :=
  ⟨0, c, fun _ ↦ by simp⟩

theorem add {f g : E → ℝ} (hf : IsContinuousAffine f) (hg : IsContinuousAffine g) :
    IsContinuousAffine (fun z ↦ f z + g z) := by
  rcases hf with ⟨ℓ₁, c₁, hf⟩
  rcases hg with ⟨ℓ₂, c₂, hg⟩
  exact ⟨ℓ₁ + ℓ₂, c₁ + c₂, fun z ↦ by simp [hf z, hg z]; ring⟩

theorem sub {f g : E → ℝ} (hf : IsContinuousAffine f) (hg : IsContinuousAffine g) :
    IsContinuousAffine (fun z ↦ f z - g z) := by
  rcases hf with ⟨ℓ₁, c₁, hf⟩
  rcases hg with ⟨ℓ₂, c₂, hg⟩
  exact ⟨ℓ₁ - ℓ₂, c₁ - c₂, fun z ↦ by simp [hf z, hg z]; ring⟩

theorem neg {f : E → ℝ} (hf : IsContinuousAffine f) :
    IsContinuousAffine (fun z ↦ -f z) := by
  rcases hf with ⟨ℓ, c, hf⟩
  exact ⟨-ℓ, -c, fun z ↦ by simp [hf z]; ring⟩

theorem const_mul {f : E → ℝ} (a : ℝ) (hf : IsContinuousAffine f) :
    IsContinuousAffine (fun z ↦ a * f z) := by
  rcases hf with ⟨ℓ, c, hf⟩
  exact ⟨a • ℓ, a * c, fun z ↦ by simp [hf z]; ring⟩

theorem mul_const {f : E → ℝ} (a : ℝ) (hf : IsContinuousAffine f) :
    IsContinuousAffine (fun z ↦ f z * a) := by
  simpa [mul_comm] using hf.const_mul a

theorem sum {ι : Type*} (s : Finset ι) (f : ι → E → ℝ)
    (hf : ∀ i ∈ s, IsContinuousAffine (f i)) :
    IsContinuousAffine (fun z ↦ ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simpa [Finset.sum_insert hi] using h1.add h2

theorem linBilinear_mul {f g : E → ℝ} (xHat yHat : ℝ)
    (hf : IsContinuousAffine f) (hg : IsContinuousAffine g) :
    IsContinuousAffine (fun z ↦ linBilinear (· * ·) xHat yHat (f z) (g z)) := by
  have heq : (fun z ↦ linBilinear (· * ·) xHat yHat (f z) (g z)) =
      fun z ↦ yHat * f z + xHat * g z - xHat * yHat := by
    ext z; simp [linBilinear_def]; ring
  rw [heq]
  exact ((hf.const_mul yHat).add (hg.const_mul xHat)).sub (const _)

theorem linTrilinear_mul {f g h : E → ℝ} (xHat yHat zHat : ℝ)
    (hf : IsContinuousAffine f) (hg : IsContinuousAffine g) (hh : IsContinuousAffine h) :
    IsContinuousAffine (fun z ↦ linTrilinear (fun a b c ↦ a * b * c)
      xHat yHat zHat (f z) (g z) (h z)) := by
  have heq : (fun z ↦ linTrilinear (fun a b c ↦ a * b * c) xHat yHat zHat (f z) (g z) (h z)) =
      fun z ↦ (yHat * zHat) * f z + (xHat * zHat) * g z + (xHat * yHat) * h z -
        2 * (xHat * yHat * zHat) := by
    ext z; simp [linTrilinear_def]; ring
  rw [heq]
  exact (((hf.const_mul _).add (hg.const_mul _)).add (hh.const_mul _)).sub (const _)

theorem differentiableAt {f : E → ℝ} (hf : IsContinuousAffine f) (x₀ : E) :
    DifferentiableAt ℝ f x₀ := by
  rcases hf with ⟨ℓ, c, h⟩
  rw [show f = fun z ↦ ℓ z + c from funext h]
  exact ℓ.differentiableAt.add_const c

theorem hasFDerivAt {f : E → ℝ} (hf : IsContinuousAffine f) (x₀ : E) :
    HasFDerivAt f hf.choose x₀ := by
  obtain ⟨c, h⟩ := hf.choose_spec
  exact (hf.choose.hasFDerivAt.add_const c).congr_of_eventuallyEq (Filter.Eventually.of_forall h)

theorem sub_eq_fderiv {f : E → ℝ} (hf : IsContinuousAffine f) (x₀ y : E) :
    f y - f x₀ = fderiv ℝ f x₀ (y - x₀) := by
  rcases hf with ⟨ℓ, c, h⟩
  have hfd : HasFDerivAt f ℓ x₀ :=
    (ℓ.hasFDerivAt.add_const c).congr_of_eventuallyEq (Filter.Eventually.of_forall h)
  rw [hfd.fderiv, h y, h x₀, map_sub]
  ring

theorem convexOn {f : E → ℝ} (hf : IsContinuousAffine f) :
    ConvexOn ℝ Set.univ f := by
  rcases hf with ⟨ℓ, c, h⟩
  rw [show f = fun z ↦ ℓ z + c from funext h]
  exact (ℓ.toLinearMap.convexOn convex_univ).add (convexOn_const c convex_univ)

theorem quadForm_convexOn {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosSemidef)
    (f : Fin d → E → ℝ) (hf : ∀ i, IsContinuousAffine (f i)) :
    ConvexOn ℝ Set.univ (fun z ↦ (fun i ↦ f i z) ⬝ᵥ (Q *ᵥ fun i ↦ f i z)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have haff : ∀ i, f i (a • x + b • y) = a * f i x + b * f i y := fun i ↦ by
    rcases hf i with ⟨ℓ, c, h⟩
    rw [h, h x, h y, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    calc a * ℓ x + b * ℓ y + c
        = a * ℓ x + b * ℓ y + (a + b) * c := by rw [hab, one_mul]
      _ = a * (ℓ x + c) + b * (ℓ y + c) := by ring
  let u : Fin d → ℝ := fun i ↦ f i x
  let v : Fin d → ℝ := fun i ↦ f i y
  have huv_symm : u ⬝ᵥ (Q *ᵥ v) = v ⬝ᵥ (Q *ᵥ u) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : Q i j = Q j i := by simpa using hQ.isHermitian.apply j i
    rw [hij]
    ring
  have hid : a * (u ⬝ᵥ (Q *ᵥ u)) + b * (v ⬝ᵥ (Q *ᵥ v)) -
      ((fun i ↦ f i (a • x + b • y)) ⬝ᵥ (Q *ᵥ fun i ↦ f i (a • x + b • y))) =
      a * b * ((u - v) ⬝ᵥ (Q *ᵥ (u - v))) := by
    have hvec : (fun i ↦ f i (a • x + b • y)) = a • u + b • v := funext haff
    rw [hvec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, huv_symm, smul_eq_mul]
    calc a * (u ⬝ᵥ (Q *ᵥ u)) + b * (v ⬝ᵥ (Q *ᵥ v)) -
          (a * (a * (u ⬝ᵥ (Q *ᵥ u)) + b * (v ⬝ᵥ (Q *ᵥ u))) +
            b * (a * (v ⬝ᵥ (Q *ᵥ u)) + b * (v ⬝ᵥ (Q *ᵥ v))))
        = a * (1 - a) * (u ⬝ᵥ (Q *ᵥ u)) - 2 * a * b * (v ⬝ᵥ (Q *ᵥ u)) +
            b * (1 - b) * (v ⬝ᵥ (Q *ᵥ v)) := by ring
      _ = a * b * (u ⬝ᵥ (Q *ᵥ u)) - 2 * a * b * (v ⬝ᵥ (Q *ᵥ u)) +
            b * a * (v ⬝ᵥ (Q *ᵥ v)) := by
          rw [show (1 - a) = b by linarith, show (1 - b) = a by linarith]
      _ = a * b * (u ⬝ᵥ (Q *ᵥ u) - v ⬝ᵥ (Q *ᵥ u) -
            (v ⬝ᵥ (Q *ᵥ u) - v ⬝ᵥ (Q *ᵥ v))) := by ring
  have hnonneg : 0 ≤ a * b * ((u - v) ⬝ᵥ (Q *ᵥ (u - v))) :=
    mul_nonneg (mul_nonneg ha hb) (hQ.dotProduct_mulVec_nonneg (u - v))
  dsimp only [smul_eq_mul]
  linarith

end Basic

theorem coord {N nx nu np : ℕ} (idx : DecisionCoord N nx nu np) :
    IsContinuousAffine (fun z : DecisionVec N nx nu np ↦ z idx) :=
  ⟨EuclideanSpace.proj (𝕜 := ℝ) idx, 0, fun z ↦ by simp⟩

end IsContinuousAffine

/-- Finite sum of convex functions on `Set.univ` is convex on `Set.univ`. -/
theorem convexOn_finset_sum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → E → ℝ)
    (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun z ↦ ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) convex_univ
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum : (fun z ↦ ∑ j ∈ insert i s, f j z) = f i + fun z ↦ ∑ j ∈ s, f j z := by
      ext z; exact Finset.sum_insert hi
    rw [hsum]
    exact h1.add h2

/-- Predicate asserting that `f, g : E → ℝ` are differentiable at `z₀` and agree to first order:
`f z₀ = g z₀` and `fderiv ℝ f z₀ = fderiv ℝ g z₀`. -/
@[expose] def FirstOrderAgree {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E → ℝ) (z₀ : E) : Prop :=
  DifferentiableAt ℝ f z₀ ∧ DifferentiableAt ℝ g z₀ ∧
    f z₀ = g z₀ ∧ fderiv ℝ f z₀ = fderiv ℝ g z₀

namespace FirstOrderAgree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {z₀ : E}

theorem refl_of_differentiableAt {f : E → ℝ} (hf : DifferentiableAt ℝ f z₀) :
    FirstOrderAgree f f z₀ :=
  ⟨hf, hf, rfl, rfl⟩

theorem const (c : ℝ) : FirstOrderAgree (fun _ : E ↦ c) (fun _ ↦ c) z₀ :=
  refl_of_differentiableAt (differentiableAt_const c)

theorem of_isContinuousAffine {f : E → ℝ} (hf : IsContinuousAffine f) :
    FirstOrderAgree f f z₀ :=
  refl_of_differentiableAt (hf.differentiableAt z₀)

theorem add {f₁ g₁ f₂ g₂ : E → ℝ}
    (h₁ : FirstOrderAgree f₁ g₁ z₀) (h₂ : FirstOrderAgree f₂ g₂ z₀) :
    FirstOrderAgree (fun z ↦ f₁ z + f₂ z) (fun z ↦ g₁ z + g₂ z) z₀ :=
  ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, by simp [h₁.2.2.1, h₂.2.2.1],
    by rw [(h₁.1.hasFDerivAt.fun_add h₂.1.hasFDerivAt).fderiv,
      (h₁.2.1.hasFDerivAt.fun_add h₂.2.1.hasFDerivAt).fderiv, h₁.2.2.2, h₂.2.2.2]⟩

theorem sub {f₁ g₁ f₂ g₂ : E → ℝ}
    (h₁ : FirstOrderAgree f₁ g₁ z₀) (h₂ : FirstOrderAgree f₂ g₂ z₀) :
    FirstOrderAgree (fun z ↦ f₁ z - f₂ z) (fun z ↦ g₁ z - g₂ z) z₀ :=
  ⟨h₁.1.sub h₂.1, h₁.2.1.sub h₂.2.1, by simp [h₁.2.2.1, h₂.2.2.1],
    by rw [(h₁.1.hasFDerivAt.fun_sub h₂.1.hasFDerivAt).fderiv,
      (h₁.2.1.hasFDerivAt.fun_sub h₂.2.1.hasFDerivAt).fderiv, h₁.2.2.2, h₂.2.2.2]⟩

theorem neg {f g : E → ℝ} (h : FirstOrderAgree f g z₀) :
    FirstOrderAgree (fun z ↦ -f z) (fun z ↦ -g z) z₀ :=
  ⟨h.1.neg, h.2.1.neg, by simp [h.2.2.1],
    by rw [h.1.hasFDerivAt.fun_neg.fderiv, h.2.1.hasFDerivAt.fun_neg.fderiv, h.2.2.2]⟩

theorem const_mul {f g : E → ℝ} (a : ℝ) (h : FirstOrderAgree f g z₀) :
    FirstOrderAgree (fun z ↦ a * f z) (fun z ↦ a * g z) z₀ :=
  ⟨h.1.const_mul a, h.2.1.const_mul a, by simp [h.2.2.1],
    by rw [(h.1.hasFDerivAt.const_mul a).fderiv,
      (h.2.1.hasFDerivAt.const_mul a).fderiv, h.2.2.2]⟩

theorem mul_const {f g : E → ℝ} (a : ℝ) (h : FirstOrderAgree f g z₀) :
    FirstOrderAgree (fun z ↦ f z * a) (fun z ↦ g z * a) z₀ := by
  simpa [mul_comm] using h.const_mul a

theorem sum {ι : Type*} (s : Finset ι) (f g : ι → E → ℝ)
    (h : ∀ i ∈ s, FirstOrderAgree (f i) (g i) z₀) :
    FirstOrderAgree (fun z ↦ ∑ i ∈ s, f i z) (fun z ↦ ∑ i ∈ s, g i z) z₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | insert i s hi ih =>
    have h1 := h i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
    simpa [Finset.sum_insert hi] using h1.add h2

theorem mul {f₁ g₁ f₂ g₂ : E → ℝ}
    (h₁ : FirstOrderAgree f₁ g₁ z₀) (h₂ : FirstOrderAgree f₂ g₂ z₀) :
    FirstOrderAgree (fun z ↦ f₁ z * f₂ z) (fun z ↦ g₁ z * g₂ z) z₀ :=
  ⟨h₁.1.mul h₂.1, h₁.2.1.mul h₂.2.1, by simp [h₁.2.2.1, h₂.2.2.1],
    by rw [(h₁.1.hasFDerivAt.fun_mul h₂.1.hasFDerivAt).fderiv,
      (h₁.2.1.hasFDerivAt.fun_mul h₂.2.1.hasFDerivAt).fderiv,
      h₁.2.2.1, h₂.2.2.1, h₁.2.2.2, h₂.2.2.2]⟩

theorem linBilinear_mul {f₁ g₁ f₂ g₂ : E → ℝ}
    (h₁ : FirstOrderAgree f₁ g₁ z₀) (h₂ : FirstOrderAgree f₂ g₂ z₀) :
    FirstOrderAgree
      (fun z ↦ linBilinear (· * ·) (g₁ z₀) (g₂ z₀) (f₁ z) (f₂ z))
      (fun z ↦ g₁ z * g₂ z) z₀ := by
  have heq : (fun z ↦ linBilinear (· * ·) (g₁ z₀) (g₂ z₀) (f₁ z) (f₂ z)) =
      fun z ↦ g₂ z₀ * f₁ z + g₁ z₀ * f₂ z - g₁ z₀ * g₂ z₀ := by
    ext z; simp [linBilinear_def]; ring
  rw [heq]
  have hdiff : DifferentiableAt ℝ (fun z ↦ g₂ z₀ * f₁ z + g₁ z₀ * f₂ z - g₁ z₀ * g₂ z₀) z₀ :=
    ((h₁.1.const_mul _).add (h₂.1.const_mul _)).sub_const _
  refine ⟨hdiff, h₁.2.1.mul h₂.2.1, by simp [h₁.2.2.1, h₂.2.2.1]; ring, ?_⟩
  have hfd1 : HasFDerivAt (fun z ↦ g₂ z₀ * f₁ z + g₁ z₀ * f₂ z - g₁ z₀ * g₂ z₀)
      (g₂ z₀ • fderiv ℝ f₁ z₀ + g₁ z₀ • fderiv ℝ f₂ z₀) z₀ :=
    (((h₁.1.hasFDerivAt.const_mul _).add (h₂.1.hasFDerivAt.const_mul _)).sub_const _)
  rw [hfd1.fderiv, (h₁.2.1.hasFDerivAt.fun_mul h₂.2.1.hasFDerivAt).fderiv,
    h₁.2.2.2, h₂.2.2.2, add_comm]

theorem linTrilinear_mul {f₁ g₁ f₂ g₂ f₃ g₃ : E → ℝ}
    (h₁ : FirstOrderAgree f₁ g₁ z₀) (h₂ : FirstOrderAgree f₂ g₂ z₀)
    (h₃ : FirstOrderAgree f₃ g₃ z₀) :
    FirstOrderAgree
      (fun z ↦ linTrilinear (fun a b c ↦ a * b * c)
        (g₁ z₀) (g₂ z₀) (g₃ z₀) (f₁ z) (f₂ z) (f₃ z))
      (fun z ↦ g₁ z * g₂ z * g₃ z) z₀ := by
  have heq : (fun z ↦ linTrilinear (fun a b c ↦ a * b * c)
      (g₁ z₀) (g₂ z₀) (g₃ z₀) (f₁ z) (f₂ z) (f₃ z)) =
      fun z ↦ linBilinear (· * ·) (g₁ z₀ * g₂ z₀) (g₃ z₀)
        (linBilinear (· * ·) (g₁ z₀) (g₂ z₀) (f₁ z) (f₂ z)) (f₃ z) := by
    ext z; simp [linBilinear_def, linTrilinear_def]; ring
  rw [heq]
  exact linBilinear_mul (linBilinear_mul h₁ h₂) h₃

theorem sqrtLin {f g : E → ℝ} (h : FirstOrderAgree f g z₀) (hpos : 0 < g z₀) :
    FirstOrderAgree
      (fun z ↦ √(g z₀) / 2 + 1 / (2 * √(g z₀)) * f z)
      (fun z ↦ √(g z)) z₀ := by
  have hsqrt : HasFDerivAt (fun z ↦ √(g z)) ((1 / (2 * √(g z₀))) • fderiv ℝ g z₀) z₀ :=
    (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt z₀ h.2.1.hasFDerivAt
  have hlin : HasFDerivAt (fun z ↦ √(g z₀) / 2 + 1 / (2 * √(g z₀)) * f z)
      ((1 / (2 * √(g z₀))) • fderiv ℝ f z₀) z₀ := by
    simpa using (h.1.hasFDerivAt.const_mul (1 / (2 * √(g z₀)))).const_add (√(g z₀) / 2)
  refine ⟨hlin.differentiableAt, hsqrt.differentiableAt, ?_, ?_⟩
  · dsimp only
    rw [h.2.2.1]
    have hs : √(g z₀) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
    calc √(g z₀) / 2 + 1 / (2 * √(g z₀)) * g z₀
        = √(g z₀) / 2 + (√(g z₀) * √(g z₀)) / (2 * √(g z₀)) := by
            rw [Real.mul_self_sqrt hpos.le]; ring
      _ = √(g z₀) / 2 + √(g z₀) / 2 := by field_simp [hs]
      _ = √(g z₀) := by ring
  · rw [hlin.fderiv, hsqrt.fderiv, h.2.2.2]

theorem sq_sub_const {f : E → ℝ} (hf : DifferentiableAt ℝ f z₀) :
    FirstOrderAgree (fun z ↦ (f z - f z₀) ^ 2) (fun _ ↦ (0 : ℝ)) z₀ := by
  have hfd : HasFDerivAt (fun z ↦ (f z - f z₀) ^ 2) (0 : E →L[ℝ] ℝ) z₀ := by
    have hpow := (hf.hasFDerivAt.sub_const (f z₀)).pow 2
    simpa using hpow
  exact ⟨hfd.differentiableAt, differentiableAt_const 0, by simp, by simp [hfd.fderiv]⟩

end FirstOrderAgree

/-! ### 3. Entrywise Expansions and Coordinate Affinity / Agreement Helpers -/

section EntrywiseExpansions

theorem linBilinear_matrix_mul_apply {m n r : ℕ}
    (AHat A : Matrix (Fin m) (Fin r) ℝ) (BHat B : Matrix (Fin r) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) :
    linBilinear (· * ·) AHat BHat A B i j =
      ∑ s : Fin r, linBilinear (· * ·) (AHat i s) (BHat s j) (A i s) (B s j) := by
  simp only [linBilinear_def, Matrix.add_apply, Matrix.mul_apply, Matrix.sub_apply,
    ← Finset.sum_add_distrib]

theorem linBilinear_mulVec_apply {m n : ℕ}
    (LHat L : Matrix (Fin m) (Fin n) ℝ) (xHat x : Fin n → ℝ) (i : Fin m) :
    linBilinear (· *ᵥ ·) LHat xHat L x i =
      ∑ s : Fin n, linBilinear (· * ·) (LHat i s) (xHat s) (L i s) (x s) := by
  simp only [linBilinear_def, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.sub_apply,
    Pi.sub_apply, ← Finset.sum_add_distrib]

theorem linBilinear_vecMulVec_apply {m n : ℕ}
    (uHat u : Fin m → ℝ) (vHat v : Fin n → ℝ) (i : Fin m) (j : Fin n) :
    linBilinear Matrix.vecMulVec uHat vHat u v i j =
      linBilinear (· * ·) (uHat i) (vHat j) (u i) (v j) := by
  simp [linBilinear_def, Matrix.vecMulVec_apply]

theorem linTrilinear_matrix_mul_apply {m n r p : ℕ}
    (LHat L : Matrix (Fin m) (Fin n) ℝ) (sigHat sig : Matrix (Fin n) (Fin r) ℝ)
    (MHat M : Matrix (Fin r) (Fin p) ℝ) (i : Fin m) (j : Fin p) :
    linTrilinear (fun X Y Z ↦ X * Y * Z) LHat sigHat MHat L sig M i j =
      ∑ a : Fin n, ∑ b : Fin r,
        linTrilinear (fun x y z ↦ x * y * z)
          (LHat i a) (sigHat a b) (MHat b j) (L i a) (sig a b) (M b j) := by
  simp only [linTrilinear_def, Matrix.add_apply, Matrix.mul_apply, Matrix.sub_apply,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]

theorem linTrilinear_mul_vecMulVec_apply {m n r : ℕ}
    (LHat L : Matrix (Fin m) (Fin n) ℝ) (sHat s : Fin n → ℝ)
    (vHat v : Fin r → ℝ) (i : Fin m) (j : Fin r) :
    linTrilinear (fun L' s' v' ↦ L' * Matrix.vecMulVec s' v')
        LHat sHat vHat L s v i j =
      ∑ a : Fin n, linTrilinear (fun x y z ↦ x * y * z)
        (LHat i a) (sHat a) (vHat j) (L i a) (s a) (v j) := by
  simp only [linTrilinear_def, Matrix.add_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Matrix.sub_apply, Pi.sub_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

theorem linTrilinear_vecMulVec_mul_apply {m n r : ℕ}
    (vHat v : Fin m → ℝ) (sHat s : Fin n → ℝ)
    (LTHat LT : Matrix (Fin n) (Fin r) ℝ) (i : Fin m) (j : Fin r) :
    linTrilinear (fun v' s' LT' ↦ Matrix.vecMulVec v' s' * LT')
        vHat sHat LTHat v s LT i j =
      ∑ a : Fin n, linTrilinear (fun x y z ↦ x * y * z)
        (vHat i) (sHat a) (LTHat a j) (v i) (s a) (LT a j) := by
  simp only [linTrilinear_def, Matrix.add_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Matrix.sub_apply, Pi.sub_apply, ← Finset.sum_add_distrib]

end EntrywiseExpansions

section CoordinateAffineAndAgree

theorem isContinuousAffine_gain {N nx nu np : ℕ} (k : Fin N) (i : Fin nu) (j : Fin nx) :
    IsContinuousAffine (fun z : DecisionVec N nx nu np ↦ (unpackPolicy z).gain k i j) :=
  IsContinuousAffine.coord (Sum.inl (k, Sum.inl (i, j)))

theorem isContinuousAffine_feedforward {N nx nu np : ℕ} (k : Fin N) (i : Fin nu) :
    IsContinuousAffine (fun z : DecisionVec N nx nu np ↦ (unpackPolicy z).feedforward k i) :=
  IsContinuousAffine.coord (Sum.inl (k, Sum.inr i))

theorem isContinuousAffine_mean {N nx nu np : ℕ} (t : Fin (N + 1))
    (α : WordUpTo np (N - t.val)) (i : Fin nx) :
    IsContinuousAffine (fun z : DecisionVec N nx nu np ↦ (unpackPyramid z).mean t α i) :=
  IsContinuousAffine.coord (Sum.inr ⟨t, Sum.inl (α, i)⟩)

theorem isContinuousAffine_stateCov {N nx nu np : ℕ} (t : Fin (N + 1))
    (α β : WordUpTo np (N - t.val)) (i j : Fin nx) :
    IsContinuousAffine
      (fun z : DecisionVec N nx nu np ↦ (unpackPyramid z).stateCov t α β i j) :=
  IsContinuousAffine.coord (Sum.inr ⟨t, Sum.inr (Sum.inl (α, β, i, j))⟩)

theorem isContinuousAffine_paramCov {N nx nu np : ℕ} (t : Fin (N + 1))
    (α β : WordUpTo np (N - t.val)) (i : Fin nx) :
    IsContinuousAffine
      (fun z : DecisionVec N nx nu np ↦ (unpackPyramid z).paramCov t α β i) :=
  IsContinuousAffine.coord (Sum.inr ⟨t, Sum.inr (Sum.inr (α, β, i))⟩)

theorem isContinuousAffine_matrix_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n r : ℕ} (A : Matrix (Fin m) (Fin r) ℝ) (B : E → Matrix (Fin r) (Fin n) ℝ)
    (hB : ∀ a b, IsContinuousAffine (fun z ↦ B z a b)) (i : Fin m) (j : Fin n) :
    IsContinuousAffine (fun z ↦ (A * B z) i j) := by
  simp only [Matrix.mul_apply]
  exact IsContinuousAffine.sum Finset.univ _ fun s _ ↦ (hB s j).const_mul (A i s)

theorem isContinuousAffine_mul_matrix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n r : ℕ} (A : E → Matrix (Fin m) (Fin r) ℝ) (B : Matrix (Fin r) (Fin n) ℝ)
    (hA : ∀ a b, IsContinuousAffine (fun z ↦ A z a b)) (i : Fin m) (j : Fin n) :
    IsContinuousAffine (fun z ↦ (A z * B) i j) := by
  simp only [Matrix.mul_apply]
  exact IsContinuousAffine.sum Finset.univ _ fun s _ ↦ (hA i s).mul_const (B s j)

theorem isContinuousAffine_mulVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : E → Fin n → ℝ)
    (hx : ∀ s, IsContinuousAffine (fun z ↦ x z s)) (i : Fin m) :
    IsContinuousAffine (fun z ↦ (A *ᵥ x z) i) := by
  simp only [Matrix.mulVec, dotProduct]
  exact IsContinuousAffine.sum Finset.univ _ fun s _ ↦ (hx s).const_mul (A i s)

theorem isContinuousAffine_linMulVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} (LHat : Matrix (Fin m) (Fin n) ℝ) (xHat : Fin n → ℝ)
    (L : E → Matrix (Fin m) (Fin n) ℝ) (x : E → Fin n → ℝ)
    (hL : ∀ a b, IsContinuousAffine (fun z ↦ L z a b))
    (hx : ∀ b, IsContinuousAffine (fun z ↦ x z b)) (i : Fin m) :
    IsContinuousAffine (fun z ↦ linBilinear (· *ᵥ ·) LHat xHat (L z) (x z) i) := by
  simp_rw [linBilinear_mulVec_apply]
  exact IsContinuousAffine.sum Finset.univ _ fun s _ ↦
    IsContinuousAffine.linBilinear_mul (LHat i s) (xHat s) (hL i s) (hx s)

theorem firstOrderAgree_matrix_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z₀ : E) {m n r : ℕ} (A : Matrix (Fin m) (Fin r) ℝ) (B₁ B₂ : E → Matrix (Fin r) (Fin n) ℝ)
    (hB : ∀ a b, FirstOrderAgree (fun z ↦ B₁ z a b) (fun z ↦ B₂ z a b) z₀)
    (i : Fin m) (j : Fin n) :
    FirstOrderAgree (fun z ↦ (A * B₁ z) i j) (fun z ↦ (A * B₂ z) i j) z₀ := by
  simp only [Matrix.mul_apply]
  exact FirstOrderAgree.sum Finset.univ _ _ fun s _ ↦ (hB s j).const_mul (A i s)

theorem firstOrderAgree_mul_matrix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z₀ : E) {m n r : ℕ} (A₁ A₂ : E → Matrix (Fin m) (Fin r) ℝ) (B : Matrix (Fin r) (Fin n) ℝ)
    (hA : ∀ a b, FirstOrderAgree (fun z ↦ A₁ z a b) (fun z ↦ A₂ z a b) z₀)
    (i : Fin m) (j : Fin n) :
    FirstOrderAgree (fun z ↦ (A₁ z * B) i j) (fun z ↦ (A₂ z * B) i j) z₀ := by
  simp only [Matrix.mul_apply]
  exact FirstOrderAgree.sum Finset.univ _ _ fun s _ ↦ (hA i s).mul_const (B s j)

theorem firstOrderAgree_mulVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z₀ : E) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x₁ x₂ : E → Fin n → ℝ)
    (hx : ∀ s, FirstOrderAgree (fun z ↦ x₁ z s) (fun z ↦ x₂ z s) z₀) (i : Fin m) :
    FirstOrderAgree (fun z ↦ (A *ᵥ x₁ z) i) (fun z ↦ (A *ᵥ x₂ z) i) z₀ := by
  simp only [Matrix.mulVec, dotProduct]
  exact FirstOrderAgree.sum Finset.univ _ _ fun s _ ↦ (hx s).const_mul (A i s)

theorem firstOrderAgree_linMulVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z₀ : E) {m n : ℕ} (L₁ L₂ : E → Matrix (Fin m) (Fin n) ℝ) (x₁ x₂ : E → Fin n → ℝ)
    (hL : ∀ a b, FirstOrderAgree (fun z ↦ L₁ z a b) (fun z ↦ L₂ z a b) z₀)
    (hx : ∀ b, FirstOrderAgree (fun z ↦ x₁ z b) (fun z ↦ x₂ z b) z₀) (i : Fin m) :
    FirstOrderAgree
      (fun z ↦ linBilinear (· *ᵥ ·) (L₂ z₀) (x₂ z₀) (L₁ z) (x₁ z) i)
      (fun z ↦ (L₂ z *ᵥ x₂ z) i) z₀ := by
  simp_rw [linBilinear_mulVec_apply, Matrix.mulVec, dotProduct]
  exact FirstOrderAgree.sum Finset.univ _ _ fun s _ ↦
    FirstOrderAgree.linBilinear_mul (hL i s) (hx s)

end CoordinateAffineAndAgree

end Papers.arxiv_2303_10293
