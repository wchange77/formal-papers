module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Wolf, Jalal Fadili, Jin Guo, Roy Y.
   He, "Physics Matters in PnP: Recovery Guarantees with the MMSE and NN Denoisers",
   arXiv:2607.29525, https://arxiv.org/abs/2607.29525. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Papers.arxiv_2607_29525.Defs
public import Papers.arxiv_2607_29525.NeuralNetworkExistence
public import Papers.arxiv_2607_29525.NeuralNetworkRecovery

import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import all Papers.arxiv_2607_29525.Defs
import all Papers.arxiv_2607_29525.NeuralNetworkRecovery

/-!
# Erratum E6 Counterexample: Feasible ReLU NN Denoiser Leaving the Tangent Cone

This module formalizes the standard-Lean-axioms counterexample witnessing Erratum E6
(`main.tex:534-537, 565-581, 1347-1350`) in Wolf, Fadili, Guo, and He (`arXiv:2607.29525`):

* `counterexample_nn_iterate_leaves_tangent_cone`: a `1`-dimensional circle manifold
  `S = μ.support ⊆ ℝ³` (`diam(S) = 1 = 2 M`), a tight cube `Q = [-1/2, 1/2]³` of sidelength
  `diam(S)`, and an empirical-risk-minimizing `(21 / 20)`-Lipschitz denoiser family `D_N`
  realized in `InNNFeasibleSet 3 13 4 (21 / 20) Q` achieving `0` empirical loss over ALL
  networks in `InNNFeasibleSet 3 13 4 (21 / 20) Q` for every noise sample `υs`, with
  `κ(BA; K) = κ_RE(BA; K) = 2 < (1 - (21 / 20)^{-2})^{-1/2}`, yet on an event `good` of noise
  probability `≥ 1 - 2^{-2}` the PnP iterates starting from `x₀ ∈ μ.support` escape
  `T_{conv(supp(μ))}(x)` for every `k ≥ 1`, converge into `ker(BA) \ T_{conv(supp(μ))}(x)`,
  violate the one-step conical contraction inequality, and violate Theorem 3.11's probability
  bound for both `singVal` and `rayleigh`.
-/

public section

namespace Papers.arxiv_2607_29525

open Filter MeasureTheory Matrix ProbabilityTheory Set Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

section E6Helpers

private lemma toEuclideanLin_one_apply {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin u = u := by
  simp [Matrix.toEuclideanLin_eq_toLin_orthonormal]

private lemma toEuclideanLin_mul_apply {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toLin_mul _ (EuclideanSpace.basisFun (Fin m) ℝ).toBasis _,
    LinearMap.comp_apply, ← Matrix.toEuclideanLin_eq_toLin_orthonormal,
    ← Matrix.toEuclideanLin_eq_toLin_orthonormal]

private lemma norm_sq_fin3 (u : EuclideanSpace ℝ (Fin 3)) :
    ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma relu_sub_add_eq_max (a b : ℝ) :
    NeuralNetwork.relu (a - b) + b = max a b := by
  simp only [NeuralNetwork.relu_def]
  rcases le_total a b with hab | hab
  · rw [max_eq_right (sub_nonpos.mpr hab), max_eq_right hab, zero_add]
  · rw [max_eq_left (sub_nonneg.mpr hab), max_eq_left hab]; ring

private lemma half_sub_relu_half_sub_eq_min (t : ℝ) :
    (1 / 2 : ℝ) - NeuralNetwork.relu ((1 / 2 : ℝ) - t) = min (1 / 2 : ℝ) t := by
  simp only [NeuralNetwork.relu_def]
  rcases le_total t (1 / 2 : ℝ) with ht | ht
  · rw [max_eq_left (by linarith), min_eq_right ht]; ring
  · rw [max_eq_right (by linarith), min_eq_left ht]; ring

private lemma max_lipschitz_two (a b c d : ℝ) :
    |max a b - max c d| ≤ max |a - c| |b - d| := by
  rw [abs_sub_le_iff]
  constructor
  · rcases le_total a b with hab | hab
    · rw [max_eq_right hab]
      exact le_trans (sub_le_sub_left (le_max_right c d) b)
        (le_trans (le_abs_self (b - d)) (le_max_right _ _))
    · rw [max_eq_left hab]
      exact le_trans (sub_le_sub_left (le_max_left c d) a)
        (le_trans (le_abs_self (a - c)) (le_max_left _ _))
  · rcases le_total c d with hcd | hcd
    · rw [max_eq_right hcd]
      exact le_trans (sub_le_sub_left (le_max_right a b) d)
        (le_trans (le_abs_self (d - b))
          (by rw [abs_sub_comm d b]; exact le_max_right |a - c| |b - d|))
    · rw [max_eq_left hcd]
      exact le_trans (sub_le_sub_left (le_max_left a b) c)
        (le_trans (le_abs_self (c - a))
          (by rw [abs_sub_comm c a]; exact le_max_left |a - c| |b - d|))

private lemma min_const_abs_sub_le (c a b : ℝ) :
    |min c a - min c b| ≤ |a - b| := by
  rcases le_total a c with ha | ha <;> rcases le_total b c with hb | hb
  · rw [min_eq_right ha, min_eq_right hb]
  · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]
    linarith
  · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    linarith
  · rw [min_eq_left ha, min_eq_left hb, sub_self, abs_zero]
    exact abs_nonneg _

private lemma relu_sub_abs_le (x y : ℝ) :
    |NeuralNetwork.relu x - NeuralNetwork.relu y| ≤ |x - y| := by
  simpa [Real.dist_eq] using NeuralNetwork.lipschitzWith_relu.dist_le_mul x y

private lemma card_subtype_le_finset {α : Type*} [Finite α]
    (p : α → Prop) (s : Finset α) (hp : ∀ a, p a → a ∈ s) :
    Nat.card {a : α // p a} ≤ s.card := by
  classical
  rw [@Nat.card_eq_fintype_card _ (Fintype.ofFinite _),
    @Fintype.card_subtype _ (Fintype.ofFinite α) p (Fintype.ofFinite _) (Classical.decPred p)]
  exact Finset.card_le_card fun a ha ↦ hp a (Finset.mem_filter.mp ha).2

private lemma fold_max_le {α : Type*} (s : Finset α) (f : α → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ x ∈ s, f x ≤ b) : s.fold max 0 f ≤ b := by
  induction s using Finset.cons_induction with
  | empty => simpa using hb
  | cons a s _ ih =>
    rw [Finset.fold_cons]
    exact max_le (hf a (Finset.mem_cons_self a s))
      (ih fun x hx ↦ hf x (Finset.mem_cons_of_mem hx))

private def ceBadLayer1 : NeuralNetwork.AffineLayer 3 2 where
  weight := Matrix.of ![![0, 1, 0], ![0, 0, 1]]
  bias := ![49 / 100, -(1 / 100)]

private def ceBadLayer2 : NeuralNetwork.AffineLayer 2 2 where
  weight := Matrix.of ![![1, -1], ![0, 1]]
  bias := 0

private def ceBadLayer3 : NeuralNetwork.AffineLayer 2 1 where
  weight := Matrix.of ![![-(21 / 20), -(21 / 20)]]
  bias := ![1 / 2]

private def ceBadLayer4 : NeuralNetwork.AffineLayer 1 3 where
  weight := Matrix.of ![![0], ![0], ![-1]]
  bias := ![0, -(1 / 2), 1 / 2]

private def ceBadANN : NeuralNetwork.ANN :=
  NeuralNetwork.ANN.mk 3 3
    (NeuralNetwork.ANNChain.cons ceBadLayer1
      (NeuralNetwork.ANNChain.cons ceBadLayer2
        (NeuralNetwork.ANNChain.cons ceBadLayer3
          (NeuralNetwork.ANNChain.single ceBadLayer4))))

private lemma ceBadANN_inDim : ceBadANN.inDim = 3 := rfl
private lemma ceBadANN_outDim : ceBadANN.outDim = 3 := rfl
private lemma ceBadANN_length : ceBadANN.length = 4 := rfl

private def ceD_bad (z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![0, -(1 / 2 : ℝ),
      min (1 / 2 : ℝ) ((21 / 20 : ℝ) *
        max (NeuralNetwork.relu (z 1 + 49 / 100)) (NeuralNetwork.relu (z 2 - 1 / 100)))]

private lemma ceBadANN_realize (z : EuclideanSpace ℝ (Fin 3)) :
    ceBadANN.realizeEuclidVec NeuralNetwork.relu ceBadANN_inDim ceBadANN_outDim z = ceD_bad z := by
  ext i
  change (ceBadLayer4.eval (NeuralNetwork.multidimAct NeuralNetwork.relu
    (ceBadLayer3.eval (NeuralNetwork.multidimAct NeuralNetwork.relu
      (ceBadLayer2.eval (NeuralNetwork.multidimAct NeuralNetwork.relu
        (ceBadLayer1.eval z.ofLp))))))) i = (ceD_bad z) i
  set a : ℝ := NeuralNetwork.relu (z 1 + 49 / 100)
  set b : ℝ := NeuralNetwork.relu (z 2 - 1 / 100)
  have hl1 : ∀ k : Fin 2,
      NeuralNetwork.multidimAct NeuralNetwork.relu (ceBadLayer1.eval z.ofLp) k = ![a, b] k := by
    intro k
    simp only [NeuralNetwork.multidimAct_apply, NeuralNetwork.AffineLayer.eval_apply, ceBadLayer1,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    fin_cases k <;> simp [a, b, sub_eq_add_neg]
  have hb_eq : NeuralNetwork.relu b = b :=
    NeuralNetwork.relu_eq_self_of_nonneg (NeuralNetwork.relu_nonneg _)
  have hl2 : ∀ k : Fin 2,
      NeuralNetwork.multidimAct NeuralNetwork.relu (ceBadLayer2.eval
        (NeuralNetwork.multidimAct NeuralNetwork.relu (ceBadLayer1.eval z.ofLp))) k =
        ![NeuralNetwork.relu (a - b), b] k := by
    intro k
    rw [NeuralNetwork.multidimAct_apply, NeuralNetwork.AffineLayer.eval_apply]
    simp only [ceBadLayer2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply, add_zero,
      hl1]
    fin_cases k
    · simp [sub_eq_add_neg]
    · simp [hb_eq]
  have hl3 : ∀ k : Fin 1,
      NeuralNetwork.multidimAct NeuralNetwork.relu (ceBadLayer3.eval
        (NeuralNetwork.multidimAct NeuralNetwork.relu (ceBadLayer2.eval
          (NeuralNetwork.multidimAct NeuralNetwork.relu (ceBadLayer1.eval z.ofLp))))) k =
        ![NeuralNetwork.relu ((1 / 2 : ℝ) - (21 / 20 : ℝ) * max a b)] k := by
    intro k
    fin_cases k
    rw [NeuralNetwork.multidimAct_apply, NeuralNetwork.AffineLayer.eval_apply]
    simp only [ceBadLayer3, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hl2,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hmax : max a b = NeuralNetwork.relu (a - b) + b := (relu_sub_add_eq_max a b).symm
    rw [hmax]
    congr 1; ring
  rw [NeuralNetwork.AffineLayer.eval_apply]
  simp only [ceBadLayer4, Matrix.mulVec, dotProduct, Fin.sum_univ_one, hl3, ceD_bad]
  fin_cases i
  · simp
  · simp
  · change (-1 : ℝ) * NeuralNetwork.relu ((1 / 2 : ℝ) - (21 / 20 : ℝ) * max a b) + (1 / 2 : ℝ) =
      min (1 / 2 : ℝ) ((21 / 20 : ℝ) * max a b)
    rw [neg_mul, one_mul, add_comm, ← sub_eq_add_neg, half_sub_relu_half_sub_eq_min]

private lemma ceBadANN_nnNonzeroWeights_le : nnNonzeroWeights ceBadANN ≤ 13 := by
  change (Nat.card {p : Fin 2 × Fin 3 // ceBadLayer1.weight p.1 p.2 ≠ 0} +
        Nat.card {i : Fin 2 // ceBadLayer1.bias i ≠ 0}) +
      ((Nat.card {p : Fin 2 × Fin 2 // ceBadLayer2.weight p.1 p.2 ≠ 0} +
        Nat.card {i : Fin 2 // ceBadLayer2.bias i ≠ 0}) +
      ((Nat.card {p : Fin 1 × Fin 2 // ceBadLayer3.weight p.1 p.2 ≠ 0} +
        Nat.card {i : Fin 1 // ceBadLayer3.bias i ≠ 0}) +
      (Nat.card {p : Fin 3 × Fin 1 // ceBadLayer4.weight p.1 p.2 ≠ 0} +
        Nat.card {i : Fin 3 // ceBadLayer4.bias i ≠ 0}))) ≤ 13
  have h1w : Nat.card {p : Fin 2 × Fin 3 // ceBadLayer1.weight p.1 p.2 ≠ 0} ≤ 2 :=
    card_subtype_le_finset _ {(0, 1), (1, 2)} fun ⟨i, j⟩ h ↦ by
      fin_cases i <;> fin_cases j <;> simp [ceBadLayer1] at h ⊢
  have h1b : Nat.card {i : Fin 2 // ceBadLayer1.bias i ≠ 0} ≤ 2 :=
    card_subtype_le_finset _ {0, 1} fun i h ↦ by fin_cases i <;> simp [ceBadLayer1] at h ⊢
  have h2w : Nat.card {p : Fin 2 × Fin 2 // ceBadLayer2.weight p.1 p.2 ≠ 0} ≤ 3 :=
    card_subtype_le_finset _ {(0, 0), (0, 1), (1, 1)} fun ⟨i, j⟩ h ↦ by
      fin_cases i <;> fin_cases j <;> simp [ceBadLayer2] at h ⊢
  have h2b : Nat.card {i : Fin 2 // ceBadLayer2.bias i ≠ 0} = 0 := by
    have : IsEmpty {i : Fin 2 // ceBadLayer2.bias i ≠ 0} := ⟨fun ⟨_, h⟩ ↦ h rfl⟩
    exact Nat.card_of_isEmpty
  have h3w : Nat.card {p : Fin 1 × Fin 2 // ceBadLayer3.weight p.1 p.2 ≠ 0} ≤ 2 :=
    card_subtype_le_finset _ {(0, 0), (0, 1)} fun ⟨i, j⟩ h ↦ by
      fin_cases i; fin_cases j <;> simp [ceBadLayer3] at h ⊢
  have h3b : Nat.card {i : Fin 1 // ceBadLayer3.bias i ≠ 0} ≤ 1 :=
    card_subtype_le_finset _ {0} fun i h ↦ by fin_cases i; simp [ceBadLayer3] at h ⊢
  have h4w : Nat.card {p : Fin 3 × Fin 1 // ceBadLayer4.weight p.1 p.2 ≠ 0} ≤ 1 :=
    card_subtype_le_finset _ {(2, 0)} fun ⟨i, j⟩ h ↦ by
      fin_cases i <;> fin_cases j <;> simp [ceBadLayer4] at h ⊢
  have h4b : Nat.card {i : Fin 3 // ceBadLayer4.bias i ≠ 0} ≤ 2 :=
    card_subtype_le_finset _ {1, 2} fun i h ↦ by fin_cases i <;> simp [ceBadLayer4] at h ⊢
  omega

private lemma ceBadANN_nnMaxWeightAbs_le : nnMaxWeightAbs ceBadANN ≤ 21 / 20 := by
  have hβ : (0 : ℝ) ≤ 21 / 20 := by norm_num
  change max (max ((Finset.univ : Finset (Fin 2 × Fin 3)).fold max 0 fun p ↦
        |ceBadLayer1.weight p.1 p.2|)
      ((Finset.univ : Finset (Fin 2)).fold max 0 fun i ↦ |ceBadLayer1.bias i|))
    (max (max ((Finset.univ : Finset (Fin 2 × Fin 2)).fold max 0 fun p ↦
        |ceBadLayer2.weight p.1 p.2|)
      ((Finset.univ : Finset (Fin 2)).fold max 0 fun i ↦ |ceBadLayer2.bias i|))
    (max (max ((Finset.univ : Finset (Fin 1 × Fin 2)).fold max 0 fun p ↦
        |ceBadLayer3.weight p.1 p.2|)
      ((Finset.univ : Finset (Fin 1)).fold max 0 fun i ↦ |ceBadLayer3.bias i|))
    (max ((Finset.univ : Finset (Fin 3 × Fin 1)).fold max 0 fun p ↦
        |ceBadLayer4.weight p.1 p.2|)
      ((Finset.univ : Finset (Fin 3)).fold max 0 fun i ↦ |ceBadLayer4.bias i|)))) ≤ 21 / 20
  refine max_le (max_le (fold_max_le _ _ hβ fun ⟨i, j⟩ _ ↦ ?_) (fold_max_le _ _ hβ fun i _ ↦ ?_))
    (max_le (max_le (fold_max_le _ _ hβ fun ⟨i, j⟩ _ ↦ ?_) (fold_max_le _ _ hβ fun i _ ↦ ?_))
      (max_le (max_le (fold_max_le _ _ hβ fun ⟨i, j⟩ _ ↦ ?_) (fold_max_le _ _ hβ fun i _ ↦ ?_))
        (max_le (fold_max_le _ _ hβ fun ⟨i, j⟩ _ ↦ ?_) (fold_max_le _ _ hβ fun i _ ↦ ?_))))
  · fin_cases i <;> fin_cases j <;> simp [ceBadLayer1] <;> norm_num
  · fin_cases i <;> simp [ceBadLayer1] <;> norm_num
  · fin_cases i <;> fin_cases j <;> simp [ceBadLayer2] <;> norm_num
  · simp [ceBadLayer2]; norm_num
  · fin_cases i; fin_cases j <;> simp [ceBadLayer3] <;> norm_num
  · fin_cases i; simp [ceBadLayer3]; norm_num
  · fin_cases i <;> fin_cases j <;> simp [ceBadLayer4] <;> norm_num
  · fin_cases i <;> simp [ceBadLayer4] <;> norm_num

private lemma ceBadANN_preserves_cube (z : EuclideanSpace ℝ (Fin 3))
    (_hz : z ∈ {w : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, w i ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)}) :
    ceBadANN.realizeEuclidVec NeuralNetwork.relu ceBadANN_inDim ceBadANN_outDim z ∈
      {w : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, w i ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)} := by
  rw [ceBadANN_realize]
  intro i
  fin_cases i
  · change (0 : ℝ) ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2); norm_num
  · change -(1 / 2 : ℝ) ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2); norm_num
  · have hnn : 0 ≤ (21 / 20 : ℝ) *
        max (NeuralNetwork.relu (z 1 + 49 / 100)) (NeuralNetwork.relu (z 2 - 1 / 100)) :=
      mul_nonneg (by norm_num) (le_max_of_le_left (NeuralNetwork.relu_nonneg _))
    change min (1 / 2 : ℝ) ((21 / 20 : ℝ) *
        max (NeuralNetwork.relu (z 1 + 49 / 100)) (NeuralNetwork.relu (z 2 - 1 / 100))) ∈
      Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
    exact ⟨le_min (by norm_num) (by linarith), min_le_left _ _⟩

private lemma ceBadANN_inNNFeasibleSet :
    InNNFeasibleSet 3 13 4 (21 / 20)
      {w : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, w i ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)}
      ceBadANN :=
  (inNNFeasibleSet_iff _ _ _ _ _ _).mpr ⟨ceBadANN_inDim, ceBadANN_outDim,
    ceBadANN_nnNonzeroWeights_le, le_of_eq ceBadANN_length, ceBadANN_nnMaxWeightAbs_le,
    ceBadANN_preserves_cube⟩

private lemma ceD_bad_lipschitz (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖ceD_bad u - ceD_bad v‖ ≤ (21 / 20 : ℝ) * ‖u - v‖ := by
  set f : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦
    min (1 / 2 : ℝ) ((21 / 20 : ℝ) *
      max (NeuralNetwork.relu (z 1 + 49 / 100)) (NeuralNetwork.relu (z 2 - 1 / 100)))
  have hnorm_eq : ‖ceD_bad u - ceD_bad v‖ = |f u - f v| := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), norm_sq_fin3, sq_abs]
    simp [ceD_bad, f]
  have h1 : |f u - f v| ≤ (21 / 20 : ℝ) *
      |max (NeuralNetwork.relu (u 1 + 49 / 100)) (NeuralNetwork.relu (u 2 - 1 / 100)) -
       max (NeuralNetwork.relu (v 1 + 49 / 100)) (NeuralNetwork.relu (v 2 - 1 / 100))| := by
    refine le_trans (min_const_abs_sub_le _ _ _) ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 21 / 20)]
  have h2 : |max (NeuralNetwork.relu (u 1 + 49 / 100)) (NeuralNetwork.relu (u 2 - 1 / 100)) -
        max (NeuralNetwork.relu (v 1 + 49 / 100)) (NeuralNetwork.relu (v 2 - 1 / 100))| ≤
      max |u 1 - v 1| |u 2 - v 2| := by
    refine le_trans (max_lipschitz_two _ _ _ _) (max_le_max ?_ ?_)
    · simpa [add_sub_add_right_eq_sub] using relu_sub_abs_le (u 1 + 49 / 100) (v 1 + 49 / 100)
    · simpa [sub_sub_sub_cancel_right] using relu_sub_abs_le (u 2 - 1 / 100) (v 2 - 1 / 100)
  have h3 : max |u 1 - v 1| |u 2 - v 2| ≤ ‖u - v‖ :=
    max_le (by simpa [PiLp.sub_apply] using PiLp.norm_apply_le (u - v) 1)
      (by simpa [PiLp.sub_apply] using PiLp.norm_apply_le (u - v) 2)
  rw [hnorm_eq]
  exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
    (mul_le_mul_of_nonneg_left h3 (by norm_num)))

private lemma ceD_bad_at_ball (υ : EuclideanSpace ℝ (Fin 3)) (hυ : ‖υ‖ ≤ 1 / 100) :
    ceD_bad (WithLp.toLp 2 ![0, -(1 / 2 : ℝ), 0] + υ) =
      WithLp.toLp 2 ![0, -(1 / 2 : ℝ), 0] := by
  have h1le : (WithLp.toLp 2 ![0, -(1 / 2 : ℝ), 0] + υ) 1 + 49 / 100 ≤ 0 := by
    change -(1 / 2 : ℝ) + υ 1 + 49 / 100 ≤ 0
    linarith [(abs_le.mp (le_trans (PiLp.norm_apply_le υ 1) hυ)).2]
  have h2le : (WithLp.toLp 2 ![0, -(1 / 2 : ℝ), 0] + υ) 2 - 1 / 100 ≤ 0 := by
    change (0 : ℝ) + υ 2 - 1 / 100 ≤ 0
    linarith [(abs_le.mp (le_trans (PiLp.norm_apply_le υ 2) hυ)).2]
  rw [ceD_bad, NeuralNetwork.relu_def, NeuralNetwork.relu_def, max_eq_right h1le, max_eq_right h2le,
    max_self, mul_zero, min_eq_right (by norm_num)]

private lemma ceD_bad_trigger {a b c : ℝ} (ha : -(1 / 100 : ℝ) ≤ a) :
    ceD_bad (WithLp.toLp 2 ![c, a, b]) = WithLp.toLp 2 ![0, -(1 / 2 : ℝ), 1 / 2] := by
  have h1 : 48 / 100 ≤ NeuralNetwork.relu
      ((WithLp.toLp 2 ![c, a, b] : EuclideanSpace ℝ (Fin 3)) 1 + 49 / 100) := by
    change 48 / 100 ≤ NeuralNetwork.relu (a + 49 / 100)
    rw [NeuralNetwork.relu_def, max_eq_left (by linarith)]; linarith
  have hge : 48 / 100 ≤ max
      (NeuralNetwork.relu ((WithLp.toLp 2 ![c, a, b] : EuclideanSpace ℝ (Fin 3)) 1 + 49 / 100))
      (NeuralNetwork.relu ((WithLp.toLp 2 ![c, a, b] : EuclideanSpace ℝ (Fin 3)) 2 - 1 / 100)) :=
    le_max_of_le_left h1
  rw [ceD_bad, min_eq_left (by linarith)]

private lemma ceD_bad_latch :
    ceD_bad (WithLp.toLp 2 ![0, -(1 / 2 : ℝ), 1 / 2]) =
      WithLp.toLp 2 ![0, -(1 / 2 : ℝ), 1 / 2] := by
  ext i
  fin_cases i
  · simp [ceD_bad]
  · simp [ceD_bad]
  · simp [ceD_bad, NeuralNetwork.relu_def]; norm_num

private def ceConstLayer : NeuralNetwork.AffineLayer 3 3 where
  weight := 0
  bias := ![0, -(1 / 2), 0]

private def ceConstANN : NeuralNetwork.ANN :=
  NeuralNetwork.ANN.single ceConstLayer

private lemma ceConstANN_inDim : ceConstANN.inDim = 3 := rfl
private lemma ceConstANN_outDim : ceConstANN.outDim = 3 := rfl

private lemma ceConstANN_realize (z : EuclideanSpace ℝ (Fin 3)) :
    ceConstANN.realizeEuclidVec NeuralNetwork.relu ceConstANN_inDim ceConstANN_outDim z =
      WithLp.toLp 2 ![0, -(1 / 2 : ℝ), 0] := by
  ext i
  change ceConstLayer.eval z.ofLp i = _
  simp only [NeuralNetwork.AffineLayer.eval_apply, ceConstLayer, Matrix.zero_mulVec,
    Pi.zero_apply, zero_add]

private lemma ceConstANN_inNNFeasibleSet :
    InNNFeasibleSet 3 13 4 (21 / 20)
      {w : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, w i ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)}
      ceConstANN := by
  rw [inNNFeasibleSet_iff]
  refine ⟨ceConstANN_inDim, ceConstANN_outDim, ?_, by decide, ?_, fun z _ i ↦ ?_⟩
  · rw [ceConstANN, nnNonzeroWeights_single]
    have hw : IsEmpty {p : Fin 3 × Fin 3 // ceConstLayer.weight p.1 p.2 ≠ 0} := ⟨fun ⟨_, h⟩ ↦ h rfl⟩
    have hb : Nat.card {i : Fin 3 // ceConstLayer.bias i ≠ 0} ≤ 1 :=
      card_subtype_le_finset _ {1} fun i h ↦ by fin_cases i <;> simp_all [ceConstLayer]
    rw [Nat.card_of_isEmpty, zero_add]; omega
  · change max ((Finset.univ : Finset (Fin 3 × Fin 3)).fold max 0
        fun p ↦ |ceConstLayer.weight p.1 p.2|)
      ((Finset.univ : Finset (Fin 3)).fold max 0 fun i ↦ |ceConstLayer.bias i|) ≤ 21 / 20
    have hβ : (0 : ℝ) ≤ 21 / 20 := by norm_num
    refine max_le (fold_max_le _ _ hβ fun _ _ ↦ by simp [ceConstLayer]; norm_num)
      (fold_max_le _ _ hβ fun i _ ↦ ?_)
    fin_cases i <;> simp [ceConstLayer] <;> norm_num
  · rw [ceConstANN_realize]; fin_cases i <;> norm_num

private def ceCircleMap (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.cos θ / 2, Real.sin θ / 2, 0]

private lemma ceCircleMap_continuous : Continuous ceCircleMap := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact Real.continuous_cos.div_const 2
  · exact Real.continuous_sin.div_const 2
  · exact continuous_const

private lemma ceCircleMap_mem_S (θ : ℝ) :
    ceCircleMap θ ∈
      {z : EuclideanSpace ℝ (Fin 3) | z 0 ^ 2 + z 1 ^ 2 = (1 / 2 : ℝ) ^ 2 ∧ z 2 = 0} := by
  refine ⟨?_, rfl⟩
  change (Real.cos θ / 2) ^ 2 + (Real.sin θ / 2) ^ 2 = (1 / 2 : ℝ) ^ 2
  have htrig := Real.sin_sq_add_cos_sq θ
  linarith

private lemma ceCircleMap_surj_Icc
    {z : EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ {z : EuclideanSpace ℝ (Fin 3) | z 0 ^ 2 + z 1 ^ 2 = (1 / 2 : ℝ) ^ 2 ∧ z 2 = 0}) :
    ∃ θ ∈ Set.Icc 0 (2 * Real.pi), ceCircleMap θ = z := by
  have hz01 : (2 * z 0) ^ 2 + (2 * z 1) ^ 2 = 1 := by linarith [hz.1]
  have h2z0_sq : (2 * z 0) ^ 2 ≤ 1 := by linarith [sq_nonneg (2 * z 1)]
  have h2z0_le : 2 * z 0 ≤ 1 := by nlinarith [sq_nonneg (2 * z 0 - 1)]
  have h2z0_ge : -1 ≤ 2 * z 0 := by nlinarith [sq_nonneg (2 * z 0 + 1)]
  set α : ℝ := Real.arccos (2 * z 0)
  have hα0 : 0 ≤ α := Real.arccos_nonneg _
  have hαpi : α ≤ Real.pi := Real.arccos_le_pi _
  have hcos : Real.cos α = 2 * z 0 := Real.cos_arccos h2z0_ge h2z0_le
  have hsin_sq : Real.sin α ^ 2 = (2 * z 1) ^ 2 := by
    rw [Real.sin_arccos, Real.sq_sqrt (by linarith)]
    linarith
  have hsin_nn : 0 ≤ Real.sin α := by
    rw [Real.sin_arccos]; exact Real.sqrt_nonneg _
  rcases le_total 0 (z 1) with hz1 | hz1
  · refine ⟨α, ⟨hα0, le_trans hαpi (by linarith [Real.pi_pos])⟩, ?_⟩
    have hsin : Real.sin α = 2 * z 1 := by nlinarith
    ext i; fin_cases i
    · change Real.cos α / 2 = z 0; linarith
    · change Real.sin α / 2 = z 1; linarith
    · exact hz.2.symm
  · refine ⟨2 * Real.pi - α, ⟨by linarith, by linarith⟩, ?_⟩
    have hcos' : Real.cos (2 * Real.pi - α) = 2 * z 0 := by
      rw [Real.cos_two_pi_sub, hcos]
    have hsin' : Real.sin (2 * Real.pi - α) = 2 * z 1 := by
      rw [Real.sin_two_pi_sub]
      have hsin : Real.sin α = -(2 * z 1) := by nlinarith
      linarith
    ext i; fin_cases i
    · change Real.cos (2 * Real.pi - α) / 2 = z 0; linarith
    · change Real.sin (2 * Real.pi - α) / 2 = z 1; linarith
    · exact hz.2.symm

private def ceCircleHomeomorphS :
    Circle ≃ₜ
      ({z : EuclideanSpace ℝ (Fin 3) |
        z 0 ^ 2 + z 1 ^ 2 = (1 / 2 : ℝ) ^ 2 ∧ z 2 = 0} : Set _) where
  toFun c :=
    ⟨WithLp.toLp 2 ![((c : ℂ).re) / 2, ((c : ℂ).im) / 2, 0], by
      have hnorm : ((c : ℂ).re) ^ 2 + ((c : ℂ).im) ^ 2 = 1 := by
        have hc : ‖(c : ℂ)‖ = 1 := Circle.norm_coe c
        rw [Complex.norm_eq_sqrt_sq_add_sq] at hc
        have hsq := congrArg (· ^ 2) hc
        rwa [Real.sq_sqrt (by positivity), one_pow] at hsq
      exact ⟨by change ((c : ℂ).re / 2) ^ 2 + ((c : ℂ).im / 2) ^ 2 = (1 / 2 : ℝ) ^ 2; linarith,
        rfl⟩⟩
  invFun w :=
    ⟨((2 * (w.1 0) : ℝ) : ℂ) + ((2 * (w.1 1) : ℝ) : ℂ) * Complex.I, by
      change dist (((2 * (w.1 0) : ℝ) : ℂ) + ((2 * (w.1 1) : ℝ) : ℂ) * Complex.I) 0 = 1
      rw [dist_zero_right, Complex.norm_eq_sqrt_sq_add_sq]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
        Complex.mul_im, zero_add]
      have hw : (2 * w.1 0) ^ 2 + (2 * w.1 1) ^ 2 = 1 := by linarith [w.2.1]
      rw [hw, Real.sqrt_one]⟩
  left_inv c := by
    apply Circle.ext
    apply Complex.ext <;>
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
        Complex.mul_im, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
  right_inv w := by
    apply Subtype.ext
    ext i; fin_cases i
    · simp
    · simp
    · simpa using w.2.2.symm
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact (Complex.continuous_re.comp continuous_subtype_val).div_const 2
    · exact (Complex.continuous_im.comp continuous_subtype_val).div_const 2
    · exact continuous_const
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have h0 : Continuous fun w :
        ({z : EuclideanSpace ℝ (Fin 3) |
          z 0 ^ 2 + z 1 ^ 2 = (1 / 2 : ℝ) ^ 2 ∧ z 2 = 0} : Set _) ↦ (2 * w.1 0 : ℝ) :=
      continuous_const.mul ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)
    have h1 : Continuous fun w :
        ({z : EuclideanSpace ℝ (Fin 3) |
          z 0 ^ 2 + z 1 ^ 2 = (1 / 2 : ℝ) ^ 2 ∧ z 2 = 0} : Set _) ↦ (2 * w.1 1 : ℝ) :=
      continuous_const.mul ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val)
    exact (Complex.continuous_ofReal.comp h0).add
      ((Complex.continuous_ofReal.comp h1).mul continuous_const)

private lemma ce_measure_isProb_and_support :
    let S : Set (EuclideanSpace ℝ (Fin 3)) :=
      {z | z 0 ^ 2 + z 1 ^ 2 = (1 / 2 : ℝ) ^ 2 ∧ z 2 = 0}
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, -(1 / 2 : ℝ), 0]
    let ν : Measure (EuclideanSpace ℝ (Fin 3)) :=
      (ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Set.Icc 0 (2 * Real.pi))).map ceCircleMap
    let μ : Measure (EuclideanSpace ℝ (Fin 3)) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac x + (1 / 2 : ℝ≥0∞) • ν
    IsProbabilityMeasure μ ∧ SupportsInCompact S (1 / 2) μ ∧ μ.support = S ∧
      Metric.diam S = 1 := by
  intro S x ν μ
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hν_univ : ν Set.univ = 1 := by
    dsimp [ν]
    rw [Measure.map_apply ceCircleMap_continuous.measurable MeasurableSet.univ, Set.preimage_univ]
    simp only [smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, Real.volume_Icc, sub_zero]
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (ne_of_gt hpi_pos),
      ENNReal.ofReal_one]
  have hprob : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one, hν_univ]
    rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
          rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one]
    congr 1; norm_num
  have hS_closed : IsClosed S :=
    (isClosed_eq (((PiLp.continuous_apply 2 _ 0).pow 2).add
      ((PiLp.continuous_apply 2 _ 1).pow 2)) continuous_const).inter
      (isClosed_eq (PiLp.continuous_apply 2 _ 2) continuous_const)
  have hS_bound : ∀ z ∈ S, ‖z‖ ≤ (1 / 2 : ℝ) := fun z hz ↦ by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), norm_sq_fin3, hz.2, zero_pow two_ne_zero,
      add_zero, hz.1]
  have hS_comp : IsCompact S :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2)).of_isClosed_subset hS_closed
      fun z hz ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hS_bound z hz
  have hx_mem : x ∈ S :=
    ⟨by change (0 : ℝ) ^ 2 + (-(1 / 2 : ℝ)) ^ 2 = (1 / 2 : ℝ) ^ 2; norm_num, rfl⟩
  have hμSc : μ Sᶜ = 0 := by
    have hνSc : ν Sᶜ = 0 := by
      dsimp [ν]
      rw [Measure.map_apply ceCircleMap_continuous.measurable hS_closed.isOpen_compl.measurableSet]
      have hpre : ceCircleMap ⁻¹' Sᶜ = ∅ := by
        ext θ
        simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false,
          not_not]
        exact ceCircleMap_mem_S θ
      rw [hpre, measure_empty]
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hS_closed.isOpen_compl.measurableSet,
      Set.indicator_of_notMem (show x ∉ Sᶜ from not_not.mpr hx_mem), mul_zero, zero_add, hνSc]
  have hSupp : SupportsInCompact S (1 / 2) μ :=
    (supportsInCompact_iff _ _ _).mpr ⟨hS_comp, by norm_num, hS_bound, hμSc⟩
  have hsupp_eq : μ.support = S := by
    refine Set.Subset.antisymm hSupp.support_subset fun z hz ↦ ?_
    by_contra hz'
    obtain ⟨U, hU_nhds, hU_zero⟩ := Measure.notMem_support_iff_exists.mp hz'
    obtain ⟨V, hVU, hV_open, hzV⟩ := mem_nhds_iff.mp hU_nhds
    have hμV : μ V = 0 := measure_mono_null hVU hU_zero
    obtain ⟨θ, hθ_mem, rfl⟩ := ceCircleMap_surj_Icc hz
    have hpre_open : IsOpen (ceCircleMap ⁻¹' V) := hV_open.preimage ceCircleMap_continuous
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hpre_open θ hzV
    set r : ℝ := min (δ / 2) Real.pi
    have hr_pos : 0 < r := lt_min (by linarith) Real.pi_pos
    have hvol_pos : 0 < (volume.restrict (Set.Icc 0 (2 * Real.pi))) (ceCircleMap ⁻¹' V) := by
      rw [Measure.restrict_apply hpre_open.measurableSet]
      rcases le_total θ Real.pi with hθpi | hθpi
      · have hsub : Set.Ioo θ (θ + r) ⊆ ceCircleMap ⁻¹' V ∩ Set.Icc 0 (2 * Real.pi) := fun t ht ↦
          ⟨hball (by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith [ht.1])]
            have : r ≤ δ / 2 := min_le_left _ _; linarith [ht.2]),
          ⟨by linarith [hθ_mem.1, ht.1], by linarith [ht.2, min_le_right (δ / 2) Real.pi]⟩⟩
        have hv : 0 < volume (Set.Ioo θ (θ + r)) := by
          rw [Real.volume_Ioo, add_sub_cancel_left, ENNReal.ofReal_pos]; exact hr_pos
        exact lt_of_lt_of_le hv (measure_mono hsub)
      · have hsub : Set.Ioo (θ - r) θ ⊆ ceCircleMap ⁻¹' V ∩ Set.Icc 0 (2 * Real.pi) := fun t ht ↦
          ⟨hball (by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith [ht.2])]
            have : r ≤ δ / 2 := min_le_left _ _; linarith [ht.1]),
          ⟨by linarith [ht.1, min_le_right (δ / 2) Real.pi], by linarith [hθ_mem.2, ht.2]⟩⟩
        have hv : 0 < volume (Set.Ioo (θ - r) θ) := by
          rw [Real.volume_Ioo, sub_sub_cancel, ENNReal.ofReal_pos]; exact hr_pos
        exact lt_of_lt_of_le hv (measure_mono hsub)
    have hνV_pos : 0 < ν V := by
      dsimp [ν]
      rw [Measure.map_apply ceCircleMap_continuous.measurable hV_open.measurableSet, smul_apply,
        smul_eq_mul]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr hpi_pos)).ne' hvol_pos.ne'
    exact (lt_of_lt_of_le (ENNReal.mul_pos (by norm_num) hνV_pos.ne') le_add_self).ne' hμV
  have hdiam : Metric.diam S = 1 := by
    have hx₀_mem : WithLp.toLp 2 ![0, (1 / 2 : ℝ), 0] ∈ S :=
      ⟨by change (0 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 = (1 / 2 : ℝ) ^ 2; norm_num, rfl⟩
    have hdist : dist x (WithLp.toLp 2 ![0, (1 / 2 : ℝ), 0]) = 1 := by
      rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_sq_fin3]
      simp [x]; norm_num
    refine le_antisymm (Metric.diam_le_of_forall_dist_le zero_le_one fun a ha b hb ↦ ?_)
      (le_trans (le_of_eq hdist.symm)
        (Metric.dist_le_diam_of_mem hS_comp.isBounded hx_mem hx₀_mem))
    rw [dist_eq_norm]
    calc ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le a b
      _ ≤ 1 / 2 + 1 / 2 := add_le_add (hS_bound a ha) (hS_bound b hb)
      _ = 1 := by norm_num
  exact ⟨hprob, hSupp, hsupp_eq, hdiam⟩

private lemma ce_convexTangentCone_eq :
    let S : Set (EuclideanSpace ℝ (Fin 3)) :=
      {z | z 0 ^ 2 + z 1 ^ 2 = (1 / 2 : ℝ) ^ 2 ∧ z 2 = 0}
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, -(1 / 2 : ℝ), 0]
    convexTangentCone (convexHull ℝ S) x =
      {z : EuclideanSpace ℝ (Fin 3) | 0 ≤ z 1 ∧ z 2 = 0} := by
  intro S x
  set C : Set (EuclideanSpace ℝ (Fin 3)) := {z | 0 ≤ z 1 ∧ z 2 = 0}
  refine Set.Subset.antisymm ?_ ?_
  · set H : Set (EuclideanSpace ℝ (Fin 3)) := {w | -(1 / 2 : ℝ) ≤ w 1 ∧ w 2 = 0}
    have hH_conv : Convex ℝ H := fun a ha b hb s t hs ht hst ↦
      ⟨by change -(1 / 2 : ℝ) ≤ s * a 1 + t * b 1; nlinarith [ha.1, hb.1],
       by change s * a 2 + t * b 2 = 0; rw [ha.2, hb.2, mul_zero, mul_zero, add_zero]⟩
    have hconv_sub_H : convexHull ℝ S ⊆ H :=
      convexHull_min (fun w hw ↦ ⟨by nlinarith [hw.1, sq_nonneg (w 0)], hw.2⟩) hH_conv
    have hC_closed : IsClosed C :=
      (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 1)).inter
        (isClosed_eq (PiLp.continuous_apply 2 _ 2) continuous_const)
    rw [convexTangentCone_def]
    refine closure_minimal (fun _ ⟨t, ht, y, hy, hyeq⟩ ↦ ?_) hC_closed
    rw [hyeq]
    have hyH := hconv_sub_H hy
    refine ⟨?_, ?_⟩
    · change 0 ≤ t * (y 1 - x 1); rw [show x 1 = -(1 / 2 : ℝ) from rfl]
      exact mul_nonneg ht (by linarith [hyH.1])
    · change t * (y 2 - x 2) = 0; rw [hyH.2, show x 2 = 0 from rfl, sub_zero, mul_zero]
  · set D_disk : Set (EuclideanSpace ℝ (Fin 3)) :=
      {w | w 0 ^ 2 + w 1 ^ 2 ≤ (1 / 2 : ℝ) ^ 2 ∧ w 2 = 0}
    have hx_mem : x ∈ S := ⟨by change (0 : ℝ) ^ 2 + (-(1 / 2 : ℝ)) ^ 2 = (1 / 2) ^ 2; norm_num, rfl⟩
    have hx₀_mem : WithLp.toLp 2 ![0, (1 / 2 : ℝ), 0] ∈ S :=
      ⟨by change (0 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 = (1 / 2) ^ 2; norm_num, rfl⟩
    have hdisk_sub : D_disk ⊆ convexHull ℝ S := by
      intro w hw
      set r : ℝ := Real.sqrt (w 0 ^ 2 + w 1 ^ 2)
      have hr_sq : r ^ 2 = w 0 ^ 2 + w 1 ^ 2 := Real.sq_sqrt (by positivity)
      rcases eq_or_lt_of_le (Real.sqrt_nonneg (w 0 ^ 2 + w 1 ^ 2)) with hr0 | hr_pos
      · have hw0 : w 0 = 0 := by nlinarith [hr0.symm, sq_nonneg (w 0), sq_nonneg (w 1)]
        have hw1 : w 1 = 0 := by nlinarith [hr0.symm, sq_nonneg (w 0), sq_nonneg (w 1)]
        have hw_eq : w = (1 / 2 : ℝ) • WithLp.toLp 2 ![0, (1 / 2 : ℝ), 0] + (1 / 2 : ℝ) • x := by
          ext i; fin_cases i <;> simp [hw0, hw1, hw.2, x]
        rw [hw_eq]
        exact (convex_convexHull ℝ S) (subset_convexHull ℝ S hx₀_mem)
          (subset_convexHull ℝ S hx_mem) (by norm_num) (by norm_num) (by norm_num)
      · have hr_ne : r ≠ 0 := ne_of_gt hr_pos
        have hr_le : r ≤ 1 / 2 := by nlinarith [hw.1, hr_sq]
        let u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![w 0 / (2 * r), w 1 / (2 * r), 0]
        have hu_mem : u ∈ S := by
          refine ⟨?_, rfl⟩
          change (w 0 / (2 * r)) ^ 2 + (w 1 / (2 * r)) ^ 2 = (1 / 2 : ℝ) ^ 2
          rw [div_pow, div_pow, mul_pow, ← add_div, ← hr_sq]
          field_simp [hr_ne]
        have hneg_u_mem : -u ∈ S :=
          ⟨by change (-u 0) ^ 2 + (-u 1) ^ 2 = (1 / 2 : ℝ) ^ 2; rw [neg_sq, neg_sq]; exact hu_mem.1,
           by change -u 2 = 0; simp [u]⟩
        have hw_eq : w = (1 / 2 + r) • u + (1 / 2 - r) • (-u) := by
          ext i; fin_cases i
          · change w 0 = (1 / 2 + r) * (w 0 / (2 * r)) + (1 / 2 - r) * (-(w 0 / (2 * r)))
            field_simp [hr_ne]; ring
          · change w 1 = (1 / 2 + r) * (w 1 / (2 * r)) + (1 / 2 - r) * (-(w 1 / (2 * r)))
            field_simp [hr_ne]; ring
          · simp [u, hw.2]
        rw [hw_eq]
        exact (convex_convexHull ℝ S) (subset_convexHull ℝ S hu_mem)
          (subset_convexHull ℝ S hneg_u_mem) (by linarith) (by linarith) (by ring)
    have hpos_mem : ∀ z : EuclideanSpace ℝ (Fin 3), 0 < z 1 → z 2 = 0 →
        z ∈ convexTangentCone (convexHull ℝ S) x := by
      intro z hz1 hz2
      let t : ℝ := (z 0 ^ 2 + z 1 ^ 2) / z 1 + 1
      have ht_pos : 0 < t := by positivity
      let y : EuclideanSpace ℝ (Fin 3) := x + t⁻¹ • z
      have hy_disk : y ∈ D_disk := by
        refine ⟨?_, by change x 2 + t⁻¹ * z 2 = 0; rw [hz2, mul_zero, add_zero]; rfl⟩
        change (0 + t⁻¹ * z 0) ^ 2 + (-(1 / 2 : ℝ) + t⁻¹ * z 1) ^ 2 ≤ (1 / 2 : ℝ) ^ 2
        have ht_eq : t * z 1 = (z 0 ^ 2 + z 1 ^ 2) + z 1 := by
          dsimp [t]; field_simp [ne_of_gt hz1]
        have hkey : t⁻¹ * (z 0 ^ 2 + z 1 ^ 2) ≤ z 1 := by rw [inv_mul_le_iff₀ ht_pos]; linarith
        have hid : (0 + t⁻¹ * z 0) ^ 2 + (-(1 / 2 : ℝ) + t⁻¹ * z 1) ^ 2 =
            (1 / 2 : ℝ) ^ 2 + t⁻¹ * (t⁻¹ * (z 0 ^ 2 + z 1 ^ 2) - z 1) := by ring
        rw [hid]; nlinarith [inv_nonneg.mpr (le_of_lt ht_pos)]
      rw [convexTangentCone_def]
      exact subset_closure ⟨t, le_of_lt ht_pos, y, hdisk_sub hy_disk, by
        simp [y, smul_smul, mul_inv_cancel₀ (ne_of_gt ht_pos)]⟩
    rintro z ⟨hz1, hz2⟩
    rcases eq_or_lt_of_le hz1 with hz1_eq | hz1_pos
    · let seq : ℕ → EuclideanSpace ℝ (Fin 3) := fun k ↦ WithLp.toLp 2 ![z 0, 1 / ((k : ℝ) + 1), 0]
      have hseq_mem : ∀ k : ℕ, seq k ∈ convexTangentCone (convexHull ℝ S) x := fun k ↦
        hpos_mem (seq k) (by change 0 < 1 / ((k : ℝ) + 1); positivity) rfl
      have hseq_tend : Tendsto seq atTop (𝓝 z) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have heq : (fun k : ℕ ↦ ‖seq k - z‖) = fun k : ℕ ↦ 1 / ((k : ℝ) + 1) := by
          funext k
          rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), norm_sq_fin3]
          simp [seq, ← hz1_eq, hz2]
        rw [heq]; exact tendsto_one_div_add_atTop_nhds_zero_nat
      rw [convexTangentCone_def] at hseq_mem ⊢
      exact isClosed_closure.mem_of_tendsto hseq_tend (Eventually.of_forall hseq_mem)
    · exact hpos_mem z hz1_pos hz2

private lemma ce_lambdaMax_BA :
    lambdaMax ((!![(1 : ℝ), 0; 0, 1; 0, 0] : Matrix (Fin 3) (Fin 2) ℝ) *
      (!![(2 : ℝ), 0, 0; 0, 1, 0] : Matrix (Fin 2) (Fin 3) ℝ)) = 2 := by
  set B : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 0, 0]
  set A : Matrix (Fin 2) (Fin 3) ℝ := !![2, 0, 0; 0, 1, 0]
  have hBA : B * A = !![(2 : ℝ), 0, 0; 0, 1, 0; 0, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, A, Matrix.mul_apply, Fin.sum_univ_two]
  have hquad : ∀ u : EuclideanSpace ℝ (Fin 3),
      ⟪(B * A).toEuclideanLin u, u⟫ = 2 * (u 0) ^ 2 + (u 1) ^ 2 := fun u ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    have h0 : ((B * A).toEuclideanLin u) 0 = 2 * u 0 := by
      change ((B * A).mulVec u.ofLp) 0 =
        _; rw [hBA]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have h1 : ((B * A).toEuclideanLin u) 1 = u 1 := by
      change ((B * A).mulVec u.ofLp) 1 =
        _; rw [hBA]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have h2 : ((B * A).toEuclideanLin u) 2 = 0 := by
      change ((B * A).mulVec u.ofLp) 2 =
        _; rw [hBA]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, h0, h1, h2]; ring
  let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_sq_fin3]; simp [e₀]
  have he₀_quad : ⟪(B * A).toEuclideanLin e₀, e₀⟫ = 2 := by rw [hquad]; simp [e₀]
  have hub : ∀ r ∈ {⟪(B * A).toEuclideanLin u, u⟫ |
      (u : EuclideanSpace ℝ (Fin 3)) (_ : ‖u‖ = 1)}, r ≤ 2 := by
    rintro _ ⟨u, hu, rfl⟩
    rw [hquad]
    have hsq : (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 = 1 := by rw [← norm_sq_fin3, hu, one_pow]
    nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)]
  rw [lambdaMax_def]
  exact le_antisymm (csSup_le ⟨2, e₀, he₀_norm, he₀_quad⟩ hub)
    (le_csSup ⟨2, hub⟩ ⟨e₀, he₀_norm, he₀_quad⟩)

private lemma ce_lambdaMax_S_tilde (c : ℝ) :
    lambdaMax (c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = c := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_sq_fin3]; simp [e₀]
  have hquad : ∀ u : EuclideanSpace ℝ (Fin 3),
      ⟪(c • (1 : Matrix (Fin 3) (Fin 3) ℝ)).toEuclideanLin u, u⟫ = c * ‖u‖ ^ 2 := fun u ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_three, norm_sq_fin3]
    have hi : ∀ i : Fin 3,
        ((c • (1 : Matrix (Fin 3) (Fin 3) ℝ)).toEuclideanLin u) i = c * u i := fun i ↦ by
      change ((c • (1 : Matrix (Fin 3) (Fin 3) ℝ)).mulVec u.ofLp) i = c * u i
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
    simp only [RCLike.inner_apply, conj_trivial, hi]; ring
  have he₀_quad : ⟪(c • (1 : Matrix (Fin 3) (Fin 3) ℝ)).toEuclideanLin e₀, e₀⟫ = c := by
    rw [hquad, he₀_norm, one_pow, mul_one]
  have hub : ∀ r ∈ {⟪(c • (1 : Matrix (Fin 3) (Fin 3) ℝ)).toEuclideanLin u, u⟫ |
      (u : EuclideanSpace ℝ (Fin 3)) (_ : ‖u‖ = 1)}, r ≤ c := by
    rintro _ ⟨u, hu, rfl⟩; rw [hquad, hu, one_pow, mul_one]
  rw [lambdaMax_def]
  exact le_antisymm (csSup_le ⟨c, e₀, he₀_norm, he₀_quad⟩ hub)
    (le_csSup ⟨c, hub⟩ ⟨e₀, he₀_norm, he₀_quad⟩)

private lemma ce_good_prob_and_bounds
    {P S_Υ : Matrix (Fin 3) (Fin 3) ℝ}
    (hP : IsOrthonormalCols P)
    (hS_tilde : reducedCov P S_Υ = (1 / 100000000 : ℝ) • 1) :
    let S_tilde := reducedCov P S_Υ
    let good : Set (Fin 2 → EuclideanSpace ℝ (Fin 3)) :=
      {υs | ∀ j : Fin 2, ‖υs j‖ ≤ 1 / 100}
    (1 + Real.sqrt (4 * Real.log 2 / ((2 : ℝ) * 3))) *
        Real.sqrt (lambdaMax S_tilde * (2 : ℝ) * 3) ≤ 1 / 100 ∧
      ((21 / 20 : ℝ) + Real.sqrt 2 * 1) *
        (1 + Real.sqrt (4 * Real.log 2 / ((2 : ℝ) * 3))) *
        Real.sqrt (lambdaMax S_tilde * (2 : ℝ) * 3) ≤ 3 / 1250 ∧
      1 - (2 : ℝ) ^ (-2 : ℝ) ≤
        (Measure.pi fun _ : Fin 2 ↦ noiseMeasure P S_tilde).real good := by
  intro S_tilde good
  have : IsProbabilityMeasure (noiseMeasure P S_tilde) := by
    rw [noiseMeasure_def]
    exact (Measure.isProbabilityMeasure_map_iff
      (LinearMap.continuous_of_finiteDimensional _).measurable.aemeasurable).mpr inferInstance
  have hS_pd : S_tilde.PosDef := by
    simpa [S_tilde, hS_tilde] using
      (Matrix.PosDef.one (n := Fin 3) (R := ℝ)).smul (by norm_num : (0 : ℝ) < 1 / 100000000)
  have hlam : lambdaMax S_tilde = 1 / 100000000 := by
    dsimp [S_tilde]; rw [hS_tilde]; exact ce_lambdaMax_S_tilde _
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog_sqrt : Real.sqrt (4 * Real.log 2 / ((2 : ℝ) * 3)) ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hlam_sqrt : Real.sqrt (lambdaMax S_tilde * (2 : ℝ) * 3) ≤ 3 / 10000 := by
    rw [hlam]; exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h1 : (21 / 20 : ℝ) + Real.sqrt 2 * 1 ≤ 4 := by linarith
  have h2 : 1 + Real.sqrt (4 * Real.log 2 / ((2 : ℝ) * 3)) ≤ 2 := by linarith
  have h3_nn : 0 ≤ Real.sqrt (lambdaMax S_tilde * (2 : ℝ) * 3) := Real.sqrt_nonneg _
  have hb1 : (1 + Real.sqrt (4 * Real.log 2 / ((2 : ℝ) * 3))) *
      Real.sqrt (lambdaMax S_tilde * (2 : ℝ) * 3) ≤ 1 / 100 :=
    le_trans (mul_le_mul h2 hlam_sqrt h3_nn (by norm_num)) (by norm_num)
  have hb2 : ((21 / 20 : ℝ) + Real.sqrt 2 * 1) *
      (1 + Real.sqrt (4 * Real.log 2 / ((2 : ℝ) * 3))) *
      Real.sqrt (lambdaMax S_tilde * (2 : ℝ) * 3) ≤ 3 / 1250 :=
    le_trans (mul_le_mul (mul_le_mul h1 h2 (by positivity) (by norm_num))
      hlam_sqrt h3_nn (by norm_num)) (by norm_num)
  have hgood_prob : 1 - (2 : ℝ) ^ (-2 : ℝ) ≤
      (Measure.pi fun _ : Fin 2 ↦ noiseMeasure P S_tilde).real good := by
    have hprob_ev := noise_good_event_prob (n := 3) (r := 3) (N := 2) (by norm_num) hP hS_pd
    refine le_trans hprob_ev (measureReal_mono ?_ (measure_ne_top _ _))
    intro υs hυs j
    have hnorm_j : ‖υs j‖ ≤ Real.sqrt (∑ i : Fin 2, ‖υs i‖ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg (υs j))]
      exact Real.sqrt_le_sqrt
        (Finset.single_le_sum (f := fun i : Fin 2 ↦ ‖υs i‖ ^ 2) (fun i _ ↦ sq_nonneg _)
          (Finset.mem_univ j))
    exact le_trans hnorm_j (le_trans hυs (by simpa [Nat.cast_ofNat] using hb1))
  exact ⟨hb1, hb2, hgood_prob⟩

private lemma ce_fail_prob_bound
    {P S_Υ : Matrix (Fin 3) (Fin 3) ℝ} {A : Matrix (Fin 2) (Fin 3) ℝ}
    {B : Matrix (Fin 3) (Fin 2) ℝ}
    {D_N : (Fin 2 → EuclideanSpace ℝ (Fin 3)) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {y : EuclideanSpace ℝ (Fin 2)} {x x₀ : EuclideanSpace ℝ (Fin 3)}
    {xs : Fin 2 → EuclideanSpace ℝ (Fin 3)}
    {e : EuclideanSpace ℝ (Fin 2)} {γ q : ℝ}
    (hgood_prob : 1 - (2 : ℝ) ^ (-2 : ℝ) ≤
      (Measure.pi fun _ : Fin 2 ↦ noiseMeasure P (reducedCov P S_Υ)).real
        {υs | ∀ j : Fin 2, ‖υs j‖ ≤ 1 / 100})
    (hiter30 : ∀ υs ∈ ({υs : Fin 2 → EuclideanSpace ℝ (Fin 3) | ∀ j : Fin 2, ‖υs j‖ ≤ 1 / 100}),
      pnpIterate (D_N υs) A B γ y x₀ 30 - x = WithLp.toLp 2 ![0, 0, (1 / 2 : ℝ)])
    (hq_eq : q = (21 / 20 : ℝ) * Real.sqrt (1 - (2 : ℝ)⁻¹ ^ 2))
    (he0 : ‖e‖ = 0) (hnorm_x₀ : ‖x₀ - x‖ = 1)
    (hinfDist0 : Metric.infDist x (Set.range xs) = 0)
    (hnoise_err_le :
      ((21 / 20 : ℝ) + Real.sqrt 2 * 1) *
        (1 + Real.sqrt (4 * Real.log 2 / ((2 : ℝ) * 3))) *
        Real.sqrt (lambdaMax (reducedCov P S_Υ) * (2 : ℝ) * 3) ≤ 3 / 1250) :
    ¬ (1 - (2 : ℝ) ^ (-2 : ℝ) ≤
      (Measure.pi fun _ : Fin 2 ↦ noiseMeasure P (reducedCov P S_Υ)).real
        {υs : Fin 2 → EuclideanSpace ℝ (Fin 3) | ∀ k : ℕ,
          ‖pnpIterate (D_N υs) A B γ y x₀ k - x‖ ≤
            q ^ k * ‖x₀ - x‖ + (1 - q ^ k) / (1 - q) *
              ((21 / 20 : ℝ) * γ * ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ * ‖e‖ +
                ((21 / 20 : ℝ) + Real.sqrt 2 * 1) *
                  (1 + Real.sqrt (4 * Real.log 2 / ((2 : ℝ) * 3))) *
                  Real.sqrt (lambdaMax (reducedCov P S_Υ) * (2 : ℝ) * 3) +
                (1 + (21 / 20 : ℝ)) * Metric.infDist x (Set.range xs) +
                Real.sqrt (2 * (2 : ℝ)) * (0 : ℝ))}) := by
  set S_tilde := reducedCov P S_Υ
  set μ_N := Measure.pi fun _ : Fin 2 ↦ noiseMeasure P S_tilde
  have : IsProbabilityMeasure (noiseMeasure P S_tilde) := by
    rw [noiseMeasure_def]
    exact (Measure.isProbabilityMeasure_map_iff
      (LinearMap.continuous_of_finiteDimensional _).measurable.aemeasurable).mpr inferInstance
  set good : Set (Fin 2 → EuclideanSpace ℝ (Fin 3)) := {υs | ∀ j : Fin 2, ‖υs j‖ ≤ 1 / 100}
  set recov : Set (Fin 2 → EuclideanSpace ℝ (Fin 3)) :=
    {υs : Fin 2 → EuclideanSpace ℝ (Fin 3) | ∀ k : ℕ,
      ‖pnpIterate (D_N υs) A B γ y x₀ k - x‖ ≤
        q ^ k * ‖x₀ - x‖ + (1 - q ^ k) / (1 - q) *
          ((21 / 20 : ℝ) * γ * ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ * ‖e‖ +
            ((21 / 20 : ℝ) + Real.sqrt 2 * 1) *
              (1 + Real.sqrt (4 * Real.log 2 / ((2 : ℝ) * 3))) *
              Real.sqrt (lambdaMax S_tilde * (2 : ℝ) * 3) +
            (1 + (21 / 20 : ℝ)) * Metric.infDist x (Set.range xs) +
            Real.sqrt (2 * (2 : ℝ)) * (0 : ℝ))}
  have hgood_meas : MeasurableSet good := by
    have hgood_eq : good = ⋂ j : Fin 2,
        {υs : Fin 2 → EuclideanSpace ℝ (Fin 3) | ‖υs j‖ ≤ 1 / 100} := by ext υs; simp [good]
    rw [hgood_eq]
    exact (isClosed_iInter fun j ↦
      isClosed_le (continuous_norm.comp (continuous_apply j)) continuous_const).measurableSet
  have hdisj : Disjoint good recov := by
    rw [Set.disjoint_left]
    intro υs hυs_good hυs_recov
    have h30 := hυs_recov 30
    rw [hnorm_x₀, he0, hinfDist0] at h30
    have hlhs : ‖pnpIterate (D_N υs) A B γ y x₀ 30 - x‖ = 1 / 2 := by
      rw [hiter30 υs hυs_good, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num), norm_sq_fin3]; simp
    have hq_nn : 0 ≤ q := by rw [hq_eq]; positivity
    have hq_sq : q ^ 2 = 1323 / 1600 := by
      rw [hq_eq, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hq_le : q ≤ 23 / 25 := by rw [← sq_le_sq₀ hq_nn (by norm_num), hq_sq]; norm_num
    have hq30_le : q ^ 30 ≤ (17 / 20 : ℝ) ^ 15 := by
      rw [show (30 : ℕ) = 2 * 15 by norm_num, pow_mul, hq_sq]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) 15
    have hcoef : (1 - q ^ 30) / (1 - q) ≤ 25 / 2 := by
      have h1q : 0 ≤ 1 - q ^ 30 := sub_nonneg.mpr (pow_le_one₀ hq_nn (le_trans hq_le (by norm_num)))
      rw [div_le_iff₀ (by linarith)]; nlinarith [pow_nonneg hq_nn 30]
    have hconst_nn : 0 ≤ ((21 / 20 : ℝ) + Real.sqrt 2 * 1) *
        (1 + Real.sqrt (4 * Real.log 2 / ((2 : ℝ) * 3))) *
        Real.sqrt (lambdaMax S_tilde * (2 : ℝ) * 3) := by positivity
    set c_err : ℝ :=
      (21 / 20 : ℝ) * γ * ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ * 0 +
        ((21 / 20 : ℝ) + Real.sqrt 2 * 1) *
          (1 + Real.sqrt (4 * Real.log 2 / ((2 : ℝ) * 3))) *
          Real.sqrt (lambdaMax S_tilde * (2 : ℝ) * 3) +
        (1 + (21 / 20 : ℝ)) * 0 + Real.sqrt (2 * (2 : ℝ)) * 0
    have hc_eq : c_err = ((21 / 20 : ℝ) + Real.sqrt 2 * 1) *
        (1 + Real.sqrt (4 * Real.log 2 / ((2 : ℝ) * 3))) *
        Real.sqrt (lambdaMax S_tilde * (2 : ℝ) * 3) := by dsimp [c_err]; ring
    have hmul : (1 - q ^ 30) / (1 - q) * c_err ≤ (25 / 2) * (3 / 1250) := by
      rw [hc_eq]; exact mul_le_mul hcoef hnoise_err_le hconst_nn (by norm_num)
    have hnum : (17 / 20 : ℝ) ^ 15 * 1 + (25 / 2) * (3 / 1250) < 1 / 2 := by norm_num
    linarith
  have h2neg2 : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by norm_num
  rw [h2neg2] at hgood_prob
  have hrecov_le : μ_N.real recov ≤ 1 / 4 := by
    have hcompl := measureReal_compl (μ := μ_N) hgood_meas
    rw [show μ_N.real Set.univ = 1 by simp [Measure.real]] at hcompl
    have hmono := measureReal_mono hdisj.subset_compl_left (measure_ne_top μ_N _)
    linarith
  intro hge; rw [h2neg2] at hge; linarith

end E6Helpers

/-! ### Erratum E6 Counterexample (`counterexample_nn_iterate_leaves_tangent_cone`) -/

section E6Counterexample

/-- **Erratum E6 (`main.tex:534-537, 565-581, 1347-1350`)**: the feasible neural-network
constraint `D(Q) ⊂ Q` on a tight cube `Q ⊇ supp(μ)` of sidelength `diam(supp(μ)) ≤ 2 M` does not
keep PnP iterates `x_k - x` inside `T_{conv(supp(μ))}(x)` even when `supp(μ)` is a positive-
dimensional (`d_S = 1`) compact manifold and `D_N` is a true global empirical-risk minimizer over
the entire feasible network class `InNNFeasibleSet`. Here `S = μ.support` is a `1`-dimensional
circle in `ℝ³`, `Q = [-1/2, 1/2]³`, `D_N υs ∈ InNNFeasibleSet 3 13 4 (21 / 20) Q` achieves zero
empirical denoising loss for every `υs`, and `κ(BA; K) = κ_RE(BA; K) = 2 < (1 - L_DN^{-2})^{-1/2}`,
yet on an event `good` of noise probability `≥ 1 - 2^{-2}` the PnP iterates starting from
`x₀ ∈ μ.support` escape `T_{conv(supp(μ))}(x)` for every `k ≥ 1`, converge into
`ker(BA) \ T_{conv(supp(μ))}(x)`, violate the one-step conical contraction inequality, and
violate Theorem 3.11's probability bound for both `singVal` and `rayleigh`. -/
theorem counterexample_nn_iterate_leaves_tangent_cone :
    let P : Matrix (Fin 3) (Fin 3) ℝ := 1
    let S_Υ : Matrix (Fin 3) (Fin 3) ℝ := (1 / 100000000 : ℝ) • 1
    let A : Matrix (Fin 2) (Fin 3) ℝ := !![(2 : ℝ), 0, 0; 0, 1, 0]
    let B : Matrix (Fin 3) (Fin 2) ℝ := !![(1 : ℝ), 0; 0, 1; 0, 0]
    let S : Set (EuclideanSpace ℝ (Fin 3)) :=
      {z | z 0 ^ 2 + z 1 ^ 2 = (1 / 2 : ℝ) ^ 2 ∧ z 2 = 0}
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, -(1 / 2 : ℝ), 0]
    let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, (1 / 2 : ℝ), 0]
    let μ : Measure (EuclideanSpace ℝ (Fin 3)) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac x +
        (1 / 2 : ℝ≥0∞) • ((ENNReal.ofReal (2 * Real.pi)⁻¹ •
          volume.restrict (Set.Icc 0 (2 * Real.pi))).map
            (fun θ ↦ WithLp.toLp 2 ![Real.cos θ / 2, Real.sin θ / 2, 0]))
    let Q : Set (EuclideanSpace ℝ (Fin 3)) :=
      {w | ∀ i : Fin 3, w i ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)}
    let xs : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![x, x]
    let e : EuclideanSpace ℝ (Fin 2) := 0
    let y : EuclideanSpace ℝ (Fin 2) := A.toEuclideanLin x + e
    let K := convexTangentCone (convexHull ℝ μ.support) x
    let S_tilde := reducedCov P S_Υ
    let γ_s := (lambdaMax (B * A))⁻¹
    let q_s := (21 / 20 : ℝ) * Real.sqrt (1 - (conicalCondNum (B * A) K)⁻¹ ^ 2)
    let γ_r := (conicalCondNumRE (B * A) K * lambdaMax (B * A))⁻¹
    let q_r := (21 / 20 : ℝ) * Real.sqrt (1 - (conicalCondNumRE (B * A) K)⁻¹ ^ 2)
    let good : Set (Fin 2 → EuclideanSpace ℝ (Fin 3)) := {υs | ∀ j : Fin 2, ‖υs j‖ ≤ 1 / 100}
    ∃ D_N : (Fin 2 → EuclideanSpace ℝ (Fin 3)) →
        EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      let D_ε := (reluIdANN 3).realizeEuclidVec NeuralNetwork.relu
        (reluIdANN_inDim 3) (reluIdANN_outDim 3)
      IsProbabilityMeasure μ ∧
        SupportsInCompact S (1 / 2) μ ∧
        μ.support = S ∧
        Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 1)) μ.support) ∧
        Metric.diam μ.support = 1 ∧
        NoiseCovModel P S_Υ ∧
        SupportedInV P μ ∧
        RangeBInV P B ∧
        (B * A).PosSemidef ∧
        μ.support ⊆ Q ∧
        x ∈ μ.support ∧
        x₀ ∈ μ.support ∧
        (∀ i, xs i ∈ μ.support) ∧
        (K ∩ Metric.sphere 0 1).Nonempty ∧
        (∀ z ∈ K, (B * A).toEuclideanLin z = 0 → z = 0) ∧
        conicalCondNum (B * A) K < (1 - (21 / 20 : ℝ) ^ (-(2 : ℝ))) ^ (-(1 / 2 : ℝ)) ∧
        conicalCondNumRE (B * A) K < (1 - (21 / 20 : ℝ) ^ (-(2 : ℝ))) ^ (-(1 / 2 : ℝ)) ∧
        (0 ≤ q_s ∧ q_s < 1) ∧
        (0 ≤ q_r ∧ q_r < 1) ∧
        (∀ υs, ∃ Φ, InNNFeasibleSet 3 13 4 (21 / 20) Q Φ ∧ Φ.length ≤ 4 ∧
          ∃ hin hout, D_N υs = Φ.realizeEuclidVec NeuralNetwork.relu hin hout) ∧
        (∀ υs u v, ‖D_N υs u - D_N υs v‖ ≤ (21 / 20 : ℝ) * ‖u - v‖) ∧
        InNNFeasibleSet 3 13 4 (21 / 20) Q (reluIdANN 3) ∧
        (∀ i, ‖D_ε (xs i) - xs i‖ ≤ (0 : ℝ)) ∧
        (∀ υs (Φ : NeuralNetwork.ANN), InNNFeasibleSet 3 13 4 (21 / 20) Q Φ →
          ∀ (hin : Φ.inDim = 3) (hout : Φ.outDim = 3),
            ∑ j : Fin 2, ‖D_N υs (xs j + υs j) - xs j‖ ^ 2 ≤
              ∑ j : Fin 2, ‖Φ.realizeEuclidVec NeuralNetwork.relu hin hout (xs j +
                υs j) - xs j‖ ^ 2) ∧
        x₀ - x ∈ K ∧
        1 - (2 : ℝ) ^ (-2 : ℝ) ≤ (Measure.pi fun _ : Fin 2 ↦ noiseMeasure P S_tilde).real good ∧
        (∀ υs ∈ good,
          (∀ k : ℕ, 1 ≤ k → pnpIterate (D_N υs) A B γ_s y x₀ k - x ∉ K) ∧
          (∀ k : ℕ, 1 ≤ k → pnpIterate (D_N υs) A B γ_r y x₀ k - x ∉ K) ∧
          (∃ z_lim_s ∈ (LinearMap.ker (B * A).toEuclideanLin : Set (EuclideanSpace ℝ (Fin 3))) \ K,
            Tendsto (fun k ↦ pnpIterate (D_N υs) A B γ_s y x₀ k - x) atTop (𝓝 z_lim_s)) ∧
          (∃ z_lim_r ∈ (LinearMap.ker (B * A).toEuclideanLin : Set (EuclideanSpace ℝ (Fin 3))) \ K,
            Tendsto (fun k ↦ pnpIterate (D_N υs) A B γ_r y x₀ k - x) atTop (𝓝 z_lim_r)) ∧
          ¬ (‖(pnpIterate (D_N υs) A B γ_s y x₀ 1 - x) -
              γ_s • (B * A).toEuclideanLin (pnpIterate (D_N υs) A B γ_s y x₀ 1 - x)‖ ≤
            Real.sqrt (1 - (conicalCondNum (B * A) K)⁻¹ ^ 2) *
              ‖pnpIterate (D_N υs) A B γ_s y x₀ 1 - x‖) ∧
          ¬ (‖(pnpIterate (D_N υs) A B γ_r y x₀ 1 - x) -
              γ_r • (B * A).toEuclideanLin (pnpIterate (D_N υs) A B γ_r y x₀ 1 - x)‖ ≤
            Real.sqrt (1 - (conicalCondNumRE (B * A) K)⁻¹ ^ 2) *
              ‖pnpIterate (D_N υs) A B γ_r y x₀ 1 - x‖)) ∧
        ¬ (1 - (2 : ℝ) ^ (-2 : ℝ) ≤
          (Measure.pi fun _ : Fin 2 ↦ noiseMeasure P S_tilde).real
            {υs : Fin 2 → EuclideanSpace ℝ (Fin 3) | ∀ k : ℕ,
              ‖pnpIterate (D_N υs) A B γ_s y x₀ k - x‖ ≤
                q_s ^ k * ‖x₀ - x‖ + (1 - q_s ^ k) / (1 - q_s) *
                  ((21 / 20 : ℝ) * γ_s * ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ * ‖e‖ +
                    ((21 / 20 : ℝ) + Real.sqrt 2 * 1) *
                      (1 + Real.sqrt (4 * Real.log 2 / ((2 : ℝ) * 3))) *
                      Real.sqrt (lambdaMax S_tilde * (2 : ℝ) * 3) +
                    (1 + (21 / 20 : ℝ)) * Metric.infDist x (Set.range xs) +
                    Real.sqrt (2 * (2 : ℝ)) * (0 : ℝ))}) ∧
        ¬ (1 - (2 : ℝ) ^ (-2 : ℝ) ≤
          (Measure.pi fun _ : Fin 2 ↦ noiseMeasure P S_tilde).real
            {υs : Fin 2 → EuclideanSpace ℝ (Fin 3) | ∀ k : ℕ,
              ‖pnpIterate (D_N υs) A B γ_r y x₀ k - x‖ ≤
                q_r ^ k * ‖x₀ - x‖ + (1 - q_r ^ k) / (1 - q_r) *
                  ((21 / 20 : ℝ) * γ_r * ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ * ‖e‖ +
                    ((21 / 20 : ℝ) + Real.sqrt 2 * 1) *
                      (1 + Real.sqrt (4 * Real.log 2 / ((2 : ℝ) * 3))) *
                      Real.sqrt (lambdaMax S_tilde * (2 : ℝ) * 3) +
                    (1 + (21 / 20 : ℝ)) * Metric.infDist x (Set.range xs) +
                    Real.sqrt (2 * (2 : ℝ)) * (0 : ℝ))}) := by
  dsimp only
  set P : Matrix (Fin 3) (Fin 3) ℝ := 1
  set S_Υ : Matrix (Fin 3) (Fin 3) ℝ := (1 / 100000000 : ℝ) • 1
  set A : Matrix (Fin 2) (Fin 3) ℝ := !![(2 : ℝ), 0, 0; 0, 1, 0]
  set B : Matrix (Fin 3) (Fin 2) ℝ := !![(1 : ℝ), 0; 0, 1; 0, 0]
  set S : Set (EuclideanSpace ℝ (Fin 3)) :=
    {z | z 0 ^ 2 + z 1 ^ 2 = (1 / 2 : ℝ) ^ 2 ∧ z 2 = 0}
  set x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, -(1 / 2 : ℝ), 0]
  set x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, (1 / 2 : ℝ), 0]
  set μ : Measure (EuclideanSpace ℝ (Fin 3)) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac x +
      (1 / 2 : ℝ≥0∞) • ((ENNReal.ofReal (2 * Real.pi)⁻¹ •
        volume.restrict (Set.Icc 0 (2 * Real.pi))).map ceCircleMap)
  set Q : Set (EuclideanSpace ℝ (Fin 3)) :=
    {w | ∀ i : Fin 3, w i ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)}
  set xs : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![x, x]
  set e : EuclideanSpace ℝ (Fin 2) := 0
  set y : EuclideanSpace ℝ (Fin 2) := A.toEuclideanLin x + e
  set K := convexTangentCone (convexHull ℝ μ.support) x
  set good : Set (Fin 2 → EuclideanSpace ℝ (Fin 3)) := {υs | ∀ j : Fin 2, ‖υs j‖ ≤ 1 / 100}
  obtain ⟨hprob, hSuppX, hsupp_eq, hdiamS⟩ := ce_measure_isProb_and_support
  have hdiam : Metric.diam μ.support = 1 := by rw [hsupp_eq]; exact hdiamS
  have hChart : Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 1)) μ.support) := by
    let eHomeo : Circle ≃ₜ μ.support :=
      ceCircleHomeomorphS.trans (Homeomorph.setCongr hsupp_eq.symm)
    exact ⟨Homeomorph.chartedSpace eHomeo⟩
  have hP_orth : IsOrthonormalCols P := by simp [P]
  have hsubV : subspaceV P = ⊤ := by
    rw [subspaceV_def, eq_top_iff]; exact fun z _ ↦ ⟨z, toEuclideanLin_one_apply z⟩
  have hS_tilde_eq : reducedCov P S_Υ = S_Υ := by simp [reducedCov_def, P]
  have hS_Υ_pd : S_Υ.PosDef := by
    simpa [S_Υ] using
      (Matrix.PosDef.one (n := Fin 3) (R := ℝ)).smul (by norm_num : (0 : ℝ) < 1 / 100000000)
  have hNoise : NoiseCovModel P S_Υ := by
    refine (noiseCovModel_iff P S_Υ).mpr ⟨by norm_num, hP_orth, hS_Υ_pd.posSemidef, ?_, ?_⟩
    · rw [hsubV, eq_top_iff]
      intro z _
      refine ⟨(100000000 : ℝ) • z, ?_⟩
      change ((1 / 100000000 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).toEuclideanLin
        ((100000000 : ℝ) • z) = z
      rw [map_smul Matrix.toEuclideanLin, LinearMap.smul_apply, map_smul,
        toEuclideanLin_one_apply, smul_smul]
      norm_num
    · rw [hS_tilde_eq]; exact hS_Υ_pd
  have hV : SupportedInV P μ := by rw [supportedInV_iff, hsubV]; exact Set.subset_univ _
  have hRangeB : RangeBInV P B := by rw [rangeBInV_iff, hsubV]; exact le_top
  have hBA_eq : B * A = !![(2 : ℝ), 0, 0; 0, 1, 0; 0, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, A, Matrix.mul_apply, Fin.sum_univ_two]
  have hBA_psd : (B * A).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [hBA_eq], fun u ↦ ?_⟩
    simp only [star_trivial, hBA_eq, dotProduct, Matrix.mulVec, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
    nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  have hx_mem : x ∈ μ.support := by
    rw [hsupp_eq]; refine ⟨?_, rfl⟩
    change (0 : ℝ) ^ 2 + (-(1 / 2 : ℝ)) ^ 2 = (1 / 2 : ℝ) ^ 2; norm_num
  have hx₀_mem : x₀ ∈ μ.support := by
    rw [hsupp_eq]; refine ⟨?_, rfl⟩
    change (0 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 = (1 / 2 : ℝ) ^ 2; norm_num
  have hsupp_sub_Q : μ.support ⊆ Q := by
    rw [hsupp_eq]
    intro z hz i
    have h0sq : z 0 ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by linarith [hz.1, sq_nonneg (z 1)]
    have h1sq : z 1 ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by linarith [hz.1, sq_nonneg (z 0)]
    fin_cases i
    · change z 0 ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
      exact ⟨by nlinarith [sq_nonneg (z 0 + 1 / 2)], by nlinarith [sq_nonneg (z 0 - 1 / 2)]⟩
    · change z 1 ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
      exact ⟨by nlinarith [sq_nonneg (z 1 + 1 / 2)], by nlinarith [sq_nonneg (z 1 - 1 / 2)]⟩
    · change z 2 ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
      rw [hz.2]; norm_num
  have hxs_mem : ∀ i, xs i ∈ μ.support := fun i ↦ by fin_cases i <;> simp [xs, hx_mem]
  have hK_eq : K = {z : EuclideanSpace ℝ (Fin 3) | 0 ≤ z 1 ∧ z 2 = 0} := by
    change convexTangentCone (convexHull ℝ μ.support) x = _
    rw [hsupp_eq]
    exact ce_convexTangentCone_eq
  let e₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
  have he₁_mem : e₁ ∈ K ∩ Metric.sphere 0 1 := by
    refine ⟨by rw [hK_eq]; exact ⟨by change (0 : ℝ) ≤ 1; norm_num, rfl⟩, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      norm_sq_fin3]
    simp [e₁]
  have hK_ne : (K ∩ Metric.sphere 0 1).Nonempty := ⟨e₁, he₁_mem⟩
  have hBA_apply : ∀ z : EuclideanSpace ℝ (Fin 3),
      (B * A).toEuclideanLin z = WithLp.toLp 2 ![2 * z 0, z 1, 0] := fun z ↦ by
    ext i
    change ((B * A).mulVec z.ofLp) i = _
    rw [hBA_eq]
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have h_inj : ∀ z ∈ K, (B * A).toEuclideanLin z = 0 → z = 0 := by
    intro z hz hBz
    rw [hK_eq] at hz
    rw [hBA_apply] at hBz
    have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) hBz
    have h1 := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 1) hBz
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply] at h0 h1
    ext i; fin_cases i <;> simp [hz.2] <;> linarith
  have hKsphere_val : ∀ z ∈ K ∩ Metric.sphere 0 1,
      (z 0) ^ 2 + (z 1) ^ 2 = 1 ∧ 0 ≤ z 1 ∧ z 2 = 0 := by
    intro z ⟨hzK, hzS⟩
    rw [hK_eq] at hzK
    rw [Metric.mem_sphere, dist_zero_right] at hzS
    have hsq := norm_sq_fin3 z
    rw [hzS, one_pow, hzK.2, zero_pow two_ne_zero, add_zero] at hsq
    exact ⟨hsq.symm, hzK.1, hzK.2⟩
  have hsing : conicalMinSingVal (B * A) K = 1 := by
    have h1_mem : (1 : ℝ) ∈ {‖(B * A).toEuclideanLin z‖ | z ∈ K ∩ Metric.sphere 0 1} := by
      refine ⟨e₁, he₁_mem, ?_⟩
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, hBA_apply, norm_sq_fin3]
      simp [e₁]
    have hlb : ∀ r ∈ {‖(B * A).toEuclideanLin z‖ | z ∈ K ∩ Metric.sphere 0 1}, 1 ≤ r := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨hz01, _, _⟩ := hKsphere_val z hz
      rw [← sq_le_sq₀ zero_le_one (norm_nonneg _), one_pow, hBA_apply, norm_sq_fin3]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
      nlinarith [sq_nonneg (z 0)]
    rw [conicalMinSingVal_def]
    exact le_antisymm (csInf_le ⟨1, hlb⟩ h1_mem) (le_csInf ⟨1, h1_mem⟩ hlb)
  have hray : conicalMinRayleigh (B * A) K = 1 := by
    have h1_mem : (1 : ℝ) ∈ {⟪(B * A).toEuclideanLin z, z⟫ | z ∈ K ∩ Metric.sphere 0 1} := by
      refine ⟨e₁, he₁_mem, ?_⟩
      rw [hBA_apply, PiLp.inner_apply, Fin.sum_univ_three]
      simp [e₁]
    have hlb : ∀ r ∈ {⟪(B * A).toEuclideanLin z, z⟫ | z ∈ K ∩ Metric.sphere 0 1}, 1 ≤ r := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨hz01, _, hz2⟩ := hKsphere_val z hz
      rw [hBA_apply, PiLp.inner_apply, Fin.sum_univ_three]
      simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, hz2]
      nlinarith [sq_nonneg (z 0)]
    rw [conicalMinRayleigh_def]
    exact le_antisymm (csInf_le ⟨1, hlb⟩ h1_mem) (le_csInf ⟨1, h1_mem⟩ hlb)
  have hBA_max : lambdaMax (B * A) = 2 := ce_lambdaMax_BA
  have hκ : conicalCondNum (B * A) K = 2 := by
    rw [conicalCondNum_def, hBA_max, hsing, div_one]
  have hκRE : conicalCondNumRE (B * A) K = 2 := by
    rw [conicalCondNumRE_def, hBA_max, hray, div_one]
  have hκ_lt : conicalCondNum (B * A) K < (1 - (21 / 20 : ℝ) ^ (-(2 : ℝ))) ^ (-(1 / 2 : ℝ)) := by
    rw [hκ]
    have hbase : (1 - (21 / 20 : ℝ) ^ (-(2 : ℝ))) = 41 / 441 := by
      rw [Real.rpow_neg (by norm_num), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    rw [hbase, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, inv_eq_one_div,
      lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have hsq : (Real.sqrt (41 / 441)) ^ 2 = 41 / 441 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg (41 / 441)]
  have hκRE_lt :
      conicalCondNumRE (B * A) K < (1 - (21 / 20 : ℝ) ^ (-(2 : ℝ))) ^ (-(1 / 2 : ℝ)) := by
    nth_rw 1 [hκRE, ← hκ]; exact hκ_lt
  have hq_s_eq :
      (21 / 20 : ℝ) * Real.sqrt (1 - (conicalCondNum (B * A) K)⁻¹ ^ 2) =
        (21 / 20 : ℝ) * Real.sqrt (1 - (2 : ℝ)⁻¹ ^ 2) := by rw [hκ]
  have hq_r_eq :
      (21 / 20 : ℝ) * Real.sqrt (1 - (conicalCondNumRE (B * A) K)⁻¹ ^ 2) =
        (21 / 20 : ℝ) * Real.sqrt (1 - (2 : ℝ)⁻¹ ^ 2) := by rw [hκRE]
  have hq_bounds :
      0 ≤ (21 / 20 : ℝ) * Real.sqrt (1 - (2 : ℝ)⁻¹ ^ 2) ∧
        (21 / 20 : ℝ) * Real.sqrt (1 - (2 : ℝ)⁻¹ ^ 2) < 1 := by
    refine ⟨by positivity, ?_⟩
    rw [← sq_lt_sq₀ (by positivity) zero_le_one, mul_pow, Real.sq_sqrt (by norm_num), one_pow]
    norm_num
  have hq_s_bounds :
      0 ≤ (21 / 20 : ℝ) * Real.sqrt (1 - (conicalCondNum (B * A) K)⁻¹ ^ 2) ∧
        (21 / 20 : ℝ) * Real.sqrt (1 - (conicalCondNum (B * A) K)⁻¹ ^ 2) < 1 := by
    rw [hq_s_eq]; exact hq_bounds
  have hq_r_bounds :
      0 ≤ (21 / 20 : ℝ) * Real.sqrt (1 - (conicalCondNumRE (B * A) K)⁻¹ ^ 2) ∧
        (21 / 20 : ℝ) * Real.sqrt (1 - (conicalCondNumRE (B * A) K)⁻¹ ^ 2) < 1 := by
    rw [hq_r_eq]; exact hq_bounds
  classical
  let D_N : (Fin 2 → EuclideanSpace ℝ (Fin 3)) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun υs ↦ if υs ∈ good then ceD_bad else fun _ ↦ x
  refine ⟨D_N, ?_⟩
  have hDN_realize : ∀ υs, ∃ Φ, InNNFeasibleSet 3 13 4 (21 / 20) Q Φ ∧ Φ.length ≤ 4 ∧
      ∃ hin hout, D_N υs = Φ.realizeEuclidVec NeuralNetwork.relu hin hout := by
    intro υs
    dsimp [D_N]
    split_ifs
    · refine ⟨ceBadANN, ceBadANN_inNNFeasibleSet, le_of_eq ceBadANN_length,
        ceBadANN_inDim, ceBadANN_outDim, funext fun z ↦ (ceBadANN_realize z).symm⟩
    · refine ⟨ceConstANN, ceConstANN_inNNFeasibleSet, by decide,
        ceConstANN_inDim, ceConstANN_outDim, funext fun z ↦ (ceConstANN_realize z).symm⟩
  have hDN_lip : ∀ υs u v, ‖D_N υs u - D_N υs v‖ ≤ (21 / 20 : ℝ) * ‖u - v‖ := by
    intro υs u v
    dsimp [D_N]
    split_ifs
    · exact ceD_bad_lipschitz u v
    · simp
  have hId_feas : InNNFeasibleSet 3 13 4 (21 / 20) Q (reluIdANN 3) :=
    reluIdANN_inNNFeasibleSet 3 13 4 (21 / 20) Q (by norm_num) (by norm_num) (by norm_num)
  have hDε_approx : ∀ i, ‖(reluIdANN 3).realizeEuclidVec NeuralNetwork.relu
      (reluIdANN_inDim 3) (reluIdANN_outDim 3) (xs i) - xs i‖ ≤ (0 : ℝ) := by
    intro i; rw [reluIdANN_realizeEuclidVec, sub_self, norm_zero]
  have hDN_argmin : ∀ υs (Φ : NeuralNetwork.ANN), InNNFeasibleSet 3 13 4 (21 / 20) Q Φ →
      ∀ (hin : Φ.inDim = 3) (hout : Φ.outDim = 3),
        ∑ j : Fin 2, ‖D_N υs (xs j + υs j) - xs j‖ ^ 2 ≤
          ∑ j : Fin 2, ‖Φ.realizeEuclidVec NeuralNetwork.relu hin hout (xs j +
            υs j) - xs j‖ ^ 2 := by
    intro υs Φ _ hin hout
    have hzero : ∑ j : Fin 2, ‖D_N υs (xs j + υs j) - xs j‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hxs_j : xs j = x := by fin_cases j <;> rfl
      rw [hxs_j]
      dsimp [D_N]
      split_ifs with hgood
      · rw [ceD_bad_at_ball (υs j) (hgood j), sub_self, norm_zero, zero_pow two_ne_zero]
      · rw [sub_self, norm_zero, zero_pow two_ne_zero]
    rw [hzero]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hx₀_K : x₀ - x ∈ K := by
    rw [hK_eq]
    exact ⟨by change (0 : ℝ) ≤ (1 / 2 : ℝ) - -(1 / 2 : ℝ); norm_num,
      by change (0 : ℝ) - 0 = 0; ring⟩
  have hy_eq : y = WithLp.toLp 2 ![0, -(1 / 2 : ℝ)] := by
    ext i
    change (A.mulVec x.ofLp) i + 0 = _
    fin_cases i <;> simp [A, x, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hγ_s : (lambdaMax (B * A))⁻¹ = 1 / 2 := by rw [hBA_max]; norm_num
  have hγ_r : (conicalCondNumRE (B * A) K * lambdaMax (B * A))⁻¹ = 1 / 4 := by
    rw [hκRE, hBA_max]; norm_num
  have hstep_bad : ∀ (γ : ℝ) (z : EuclideanSpace ℝ (Fin 3)),
      pnpStep ceD_bad A B γ y z =
        ceD_bad (WithLp.toLp 2 ![(1 - 2 * γ) * z 0, (1 - γ) * z 1 - γ / 2, z 2]) := by
    intro γ z
    rw [pnpStep_apply]
    congr 1
    ext i
    have hAz : A.toEuclideanLin z = WithLp.toLp 2 ![2 * z 0, z 1] := by
      ext j; change (A.mulVec z.ofLp) j = _
      fin_cases j <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hB_apply : ∀ w : EuclideanSpace ℝ (Fin 2),
        B.toEuclideanLin w = WithLp.toLp 2 ![w 0, w 1, 0] := fun w ↦ by
      ext j; change (B.mulVec w.ofLp) j = _
      fin_cases j <;> simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hy_eq, hAz, hB_apply]
    fin_cases i <;> simp <;> ring
  have hiter_bad : ∀ (γ : ℝ), (γ = 1 / 2 ∨ γ = 1 / 4) → ∀ k : ℕ, 1 ≤ k →
      pnpIterate ceD_bad A B γ y x₀ k = WithLp.toLp 2 ![0, -(1 / 2 : ℝ), 1 / 2] := by
    intro γ hγ k hk
    induction k, hk using Nat.le_induction with
    | base =>
      rw [pnpIterate_succ, pnpIterate_zero, hstep_bad]
      rcases hγ with rfl | rfl
      · exact ceD_bad_trigger (by change -(1 / 100 : ℝ) ≤
        (1 - 1 / 2) * (1 / 2) - 1 / 2 / 2; norm_num)
      · exact ceD_bad_trigger (by change -(1 / 100 : ℝ) ≤
        (1 - 1 / 4) * (1 / 2) - 1 / 4 / 2; norm_num)
    | succ k _ ih =>
      rw [pnpIterate_succ, ih, hstep_bad]
      have hmid :
          (WithLp.toLp 2 ![(1 - 2 * γ) * (WithLp.toLp 2 ![0, -(1 / 2 : ℝ), 1 / 2] :
              EuclideanSpace ℝ (Fin 3)) 0,
            (1 - γ) * (WithLp.toLp 2 ![0, -(1 / 2 : ℝ), 1 / 2] :
              EuclideanSpace ℝ (Fin 3)) 1 - γ / 2,
            (WithLp.toLp 2 ![0, -(1 / 2 : ℝ), 1 / 2] :
              EuclideanSpace ℝ (Fin 3)) 2] : EuclideanSpace ℝ (Fin 3)) =
            WithLp.toLp 2 ![0, -(1 / 2 : ℝ), 1 / 2] := by
        ext i; fin_cases i <;> simp; ring
      rw [hmid, ceD_bad_latch]
  obtain ⟨_, hnoise_err_le, hgood_prob⟩ := ce_good_prob_and_bounds hP_orth hS_tilde_eq
  have hgood_beh : ∀ υs ∈ good,
      (∀ k : ℕ, 1 ≤ k → pnpIterate (D_N υs) A B (lambdaMax (B * A))⁻¹ y x₀ k - x ∉ K) ∧
      (∀ k : ℕ, 1 ≤ k → pnpIterate (D_N υs) A B
        (conicalCondNumRE (B * A) K * lambdaMax (B * A))⁻¹ y x₀ k - x ∉ K) ∧
      (∃ z_lim_s ∈ (LinearMap.ker (B * A).toEuclideanLin : Set (EuclideanSpace ℝ (Fin 3))) \ K,
        Tendsto (fun k ↦ pnpIterate (D_N υs) A B (lambdaMax (B * A))⁻¹ y x₀ k - x)
          atTop (𝓝 z_lim_s)) ∧
      (∃ z_lim_r ∈ (LinearMap.ker (B * A).toEuclideanLin : Set (EuclideanSpace ℝ (Fin 3))) \ K,
        Tendsto (fun k ↦ pnpIterate (D_N υs) A B
          (conicalCondNumRE (B * A) K * lambdaMax (B * A))⁻¹ y x₀ k - x)
          atTop (𝓝 z_lim_r)) ∧
      ¬ (‖(pnpIterate (D_N υs) A B (lambdaMax (B * A))⁻¹ y x₀ 1 - x) -
          (lambdaMax (B * A))⁻¹ • (B * A).toEuclideanLin
            (pnpIterate (D_N υs) A B (lambdaMax (B * A))⁻¹ y x₀ 1 - x)‖ ≤
        Real.sqrt (1 - (conicalCondNum (B * A) K)⁻¹ ^ 2) *
          ‖pnpIterate (D_N υs) A B (lambdaMax (B * A))⁻¹ y x₀ 1 - x‖) ∧
      ¬ (‖(pnpIterate (D_N υs) A B
          (conicalCondNumRE (B * A) K * lambdaMax (B * A))⁻¹ y x₀ 1 - x) -
          (conicalCondNumRE (B * A) K * lambdaMax (B * A))⁻¹ • (B * A).toEuclideanLin
            (pnpIterate (D_N υs) A B
              (conicalCondNumRE (B * A) K * lambdaMax (B * A))⁻¹ y x₀ 1 - x)‖ ≤
        Real.sqrt (1 - (conicalCondNumRE (B * A) K)⁻¹ ^ 2) *
          ‖pnpIterate (D_N υs) A B
            (conicalCondNumRE (B * A) K * lambdaMax (B * A))⁻¹ y x₀ 1 - x‖) := by
    intro υs hυs
    have hDN_eq : D_N υs = ceD_bad := by simp only [D_N, hυs, ↓reduceIte]
    have hdiff_s : ∀ k : ℕ, 1 ≤ k →
        pnpIterate (D_N υs) A B (lambdaMax (B * A))⁻¹ y x₀ k - x =
          WithLp.toLp 2 ![0, 0, (1 / 2 : ℝ)] := fun k hk ↦ by
      rw [hDN_eq, hγ_s, hiter_bad (1 / 2) (Or.inl rfl) k hk]
      ext i; fin_cases i <;> simp [x]
    have hdiff_r : ∀ k : ℕ, 1 ≤ k →
        pnpIterate (D_N υs) A B
          (conicalCondNumRE (B * A) K * lambdaMax (B * A))⁻¹ y x₀ k - x =
          WithLp.toLp 2 ![0, 0, (1 / 2 : ℝ)] := fun k hk ↦ by
      rw [hDN_eq, hγ_r, hiter_bad (1 / 4) (Or.inr rfl) k hk]
      ext i; fin_cases i <;> simp [x]
    let z_lim : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, (1 / 2 : ℝ)]
    have hz_ker : z_lim ∈ (LinearMap.ker (B * A).toEuclideanLin : Set (EuclideanSpace ℝ (Fin 3)))
      := by
      rw [SetLike.mem_coe, LinearMap.mem_ker, hBA_apply]
      ext i; fin_cases i <;> simp [z_lim]
    have hz_notK : z_lim ∉ K := by
      rw [hK_eq]; intro hmem; have h2 := hmem.2; simp [z_lim] at h2
    have hnot1 : ∀ γ : ℝ, ¬ (‖z_lim - γ • (B * A).toEuclideanLin z_lim‖ ≤
        Real.sqrt (1 - (2 : ℝ)⁻¹ ^ 2) * ‖z_lim‖) := fun γ hle ↦ by
      rw [hBA_apply] at hle
      have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hle
      rw [mul_pow, Real.sq_sqrt (by norm_num), norm_sq_fin3, norm_sq_fin3] at hsq
      simp only [z_lim, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two] at hsq
      norm_num at hsq
    refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, ⟨z_lim, ⟨hz_ker, hz_notK⟩, ?_⟩,
      ⟨z_lim, ⟨hz_ker, hz_notK⟩, ?_⟩, ?_, ?_⟩
    · rw [hdiff_s k hk]; exact hz_notK
    · rw [hdiff_r k hk]; exact hz_notK
    · exact tendsto_const_nhds.congr'
        ((eventually_ge_atTop 1).mono fun k hk ↦ (hdiff_s k hk).symm)
    · exact tendsto_const_nhds.congr'
        ((eventually_ge_atTop 1).mono fun k hk ↦ (hdiff_r k hk).symm)
    · rw [hdiff_s 1 le_rfl, hκ]; exact hnot1 _
    · rw [hdiff_r 1 le_rfl, hκRE]; exact hnot1 _
  have hnorm_x₀ : ‖x₀ - x‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_sq_fin3]
    simp [x₀, x]; norm_num
  have hinfDist0 : Metric.infDist x (Set.range xs) = 0 :=
    Metric.infDist_zero_of_mem ⟨0, by simp [xs]⟩
  have hiter30_s : ∀ υs ∈ good,
      pnpIterate (D_N υs) A B (lambdaMax (B * A))⁻¹ y x₀ 30 - x =
        WithLp.toLp 2 ![0, 0, (1 / 2 : ℝ)] := fun υs hυs ↦ by
    rw [show D_N υs = ceD_bad by simp only [D_N, hυs, ↓reduceIte], hγ_s,
      hiter_bad (1 / 2) (Or.inl rfl) 30 (by norm_num)]
    ext i; fin_cases i <;> simp [x]
  have hiter30_r : ∀ υs ∈ good,
      pnpIterate (D_N υs) A B (conicalCondNumRE (B * A) K * lambdaMax (B * A))⁻¹ y x₀ 30 - x =
        WithLp.toLp 2 ![0, 0, (1 / 2 : ℝ)] := fun υs hυs ↦ by
    rw [show D_N υs = ceD_bad by simp only [D_N, hυs, ↓reduceIte], hγ_r,
      hiter_bad (1 / 4) (Or.inr rfl) 30 (by norm_num)]
    ext i; fin_cases i <;> simp [x]
  have hfail_s := ce_fail_prob_bound hgood_prob hiter30_s hq_s_eq (norm_zero : ‖e‖ = 0)
    hnorm_x₀ hinfDist0 hnoise_err_le
  have hfail_r := ce_fail_prob_bound hgood_prob hiter30_r hq_r_eq (norm_zero : ‖e‖ = 0)
    hnorm_x₀ hinfDist0 hnoise_err_le
  exact ⟨hprob, hSuppX, hsupp_eq, hChart, hdiam, hNoise, hV, hRangeB, hBA_psd, hsupp_sub_Q,
    hx_mem, hx₀_mem, hxs_mem, hK_ne, h_inj, hκ_lt, hκRE_lt, hq_s_bounds, hq_r_bounds,
    hDN_realize, hDN_lip, hId_feas, hDε_approx, hDN_argmin, hx₀_K, hgood_prob, hgood_beh,
    hfail_s, hfail_r⟩

end E6Counterexample

end

end Papers.arxiv_2607_29525

end
