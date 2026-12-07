module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Knaup, Panagiotis Tsiotras,
   "Covariance Steering for Systems Subject to Unknown Parameters", arXiv:2303.10293 (v1),
   https://arxiv.org/abs/2303.10293. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2303_10293.StationarityCalculus

/-!
# Affinity, Convexity, and First-Order Agreement of the SCP Subproblem

Proves:
1. Joint continuous affinity of the linearized moment propagation operator `stepStageMomentsLin`
   (`isContinuousAffine_stepStageMomentsLin`) and exact first-order Fréchet agreement with
   `stepStageMoments` at the reference point (`firstOrderAgree_stepStageMomentsLin`).
2. Joint continuous affinity of the linearized chance constraints
   (`isContinuousAffine_stateChanceConLin`, `isContinuousAffine_inputChanceConLin`) and convexity
   of the smooth proximalized objective (`convexOn_convexCost`).
3. Exact first-order Fréchet agreement of the linearized chance constraints and objective with
   the deterministic nonconvex NLP maps (`firstOrderAgree_stateChanceConLin`,
   `firstOrderAgree_inputChanceConLin`, `firstOrderAgree_convexCost`).

## Main declarations

- `Papers.arxiv_2303_10293.isContinuousAffine_stepStageMomentsLin`,
  `Papers.arxiv_2303_10293.firstOrderAgree_stepStageMomentsLin`.
- `Papers.arxiv_2303_10293.isContinuousAffine_stateChanceConLin`,
  `Papers.arxiv_2303_10293.isContinuousAffine_inputChanceConLin`,
  `Papers.arxiv_2303_10293.convexOn_convexCost`.
- `Papers.arxiv_2303_10293.firstOrderAgree_stateChanceConLin`,
  `Papers.arxiv_2303_10293.firstOrderAgree_inputChanceConLin`,
  `Papers.arxiv_2303_10293.firstOrderAgree_convexCost`.

## Source correspondence

Formalizes the differentiability, convexity, and linearization-point tangency properties of
Section 3.2 (Problem (16), Theorem 1) in
`single_column.tex` (`arXiv:2303.10293v1`).

## Formalization Notes

None in this module.
-/

public section

open PaperLib
open scoped BigOperators Matrix

namespace Papers.arxiv_2303_10293

/-! ### 1. Affinity & First-Order Agreement of `stepStageMomentsLin` -/

section StepLinProperties

private lemma isContinuousAffine_quadCovBlockLin
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {nx nu : ℕ}
    (A₀ A₁ : Matrix (Fin nx) (Fin nx) ℝ) (B₀ B₁ : Matrix (Fin nx) (Fin nu) ℝ)
    (LHat : Matrix (Fin nu) (Fin nx) ℝ) (vHat : Fin nu → ℝ)
    (sigHat : Matrix (Fin nx) (Fin nx) ℝ) (sigXPHat sigPXHat : Fin nx → ℝ)
    (L : E → Matrix (Fin nu) (Fin nx) ℝ) (v : E → Fin nu → ℝ)
    (sig : E → Matrix (Fin nx) (Fin nx) ℝ) (sigXP sigPX : E → Fin nx → ℝ) (pCov : ℝ)
    (hL : ∀ a b, IsContinuousAffine (fun z ↦ L z a b))
    (hv : ∀ a, IsContinuousAffine (fun z ↦ v z a))
    (hsig : ∀ a b, IsContinuousAffine (fun z ↦ sig z a b))
    (hXP : ∀ a, IsContinuousAffine (fun z ↦ sigXP z a))
    (hPX : ∀ a, IsContinuousAffine (fun z ↦ sigPX z a)) (i j : Fin nx) :
    IsContinuousAffine (fun z ↦ quadCovBlockLin A₀ A₁ B₀ B₁
      LHat vHat sigHat sigXPHat sigPXHat (L z) (v z) (sig z) (sigXP z) (sigPX z) pCov i j) := by
  have hLT : ∀ a b, IsContinuousAffine (fun z ↦ (L z)ᵀ a b) := fun a b ↦ hL b a
  have h1 : IsContinuousAffine (fun z ↦ (A₀ * sig z * A₁ᵀ) i j) :=
    isContinuousAffine_mul_matrix _ A₁ᵀ
      (fun a b ↦ isContinuousAffine_matrix_mul A₀ sig hsig a b) i j
  have h2 : IsContinuousAffine
      (fun z ↦ (A₀ * linBilinear (· * ·) sigHat LHatᵀ (sig z) (L z)ᵀ * B₁ᵀ) i j) :=
    isContinuousAffine_mul_matrix _ B₁ᵀ
      (fun a b ↦ isContinuousAffine_matrix_mul A₀ _ (fun c d ↦ by
        simp_rw [linBilinear_matrix_mul_apply]
        exact IsContinuousAffine.sum Finset.univ _ fun s _ ↦
          IsContinuousAffine.linBilinear_mul (sigHat c s) (LHatᵀ s d) (hsig c s) (hLT s d)) a b)
      i j
  have h3 : IsContinuousAffine
      (fun z ↦ (B₀ * linBilinear (· * ·) LHat sigHat (L z) (sig z) * A₁ᵀ) i j) :=
    isContinuousAffine_mul_matrix _ A₁ᵀ
      (fun a b ↦ isContinuousAffine_matrix_mul B₀ _ (fun c d ↦ by
        simp_rw [linBilinear_matrix_mul_apply]
        exact IsContinuousAffine.sum Finset.univ _ fun s _ ↦
          IsContinuousAffine.linBilinear_mul (LHat c s) (sigHat s d) (hL c s) (hsig s d)) a b)
      i j
  have h4 : IsContinuousAffine (fun z ↦ (B₀ * linTrilinear (fun X Y Z ↦ X * Y * Z)
      LHat sigHat LHatᵀ (L z) (sig z) (L z)ᵀ * B₁ᵀ) i j) :=
    isContinuousAffine_mul_matrix _ B₁ᵀ
      (fun a b ↦ isContinuousAffine_matrix_mul B₀ _ (fun c d ↦ by
        simp_rw [linTrilinear_matrix_mul_apply]
        exact IsContinuousAffine.sum Finset.univ _ fun r _ ↦
          IsContinuousAffine.sum Finset.univ _ fun s _ ↦
            IsContinuousAffine.linTrilinear_mul (LHat c r) (sigHat r s) (LHatᵀ s d)
              (hL c r) (hsig r s) (hLT s d)) a b) i j
  have h5 : IsContinuousAffine
      (fun z ↦ (A₀ * linBilinear Matrix.vecMulVec sigXPHat vHat (sigXP z) (v z) * B₁ᵀ) i j) :=
    isContinuousAffine_mul_matrix _ B₁ᵀ
      (fun a b ↦ isContinuousAffine_matrix_mul A₀ _ (fun c d ↦ by
        simp_rw [linBilinear_vecMulVec_apply]
        exact IsContinuousAffine.linBilinear_mul (sigXPHat c) (vHat d) (hXP c) (hv d)) a b) i j
  have h6 : IsContinuousAffine (fun z ↦ (B₀ * linTrilinear (fun L' s' v' ↦
      L' * Matrix.vecMulVec s' v') LHat sigXPHat vHat (L z) (sigXP z) (v z) * B₁ᵀ) i j) :=
    isContinuousAffine_mul_matrix _ B₁ᵀ
      (fun a b ↦ isContinuousAffine_matrix_mul B₀ _ (fun c d ↦ by
        simp_rw [linTrilinear_mul_vecMulVec_apply]
        exact IsContinuousAffine.sum Finset.univ _ fun s _ ↦
          IsContinuousAffine.linTrilinear_mul (LHat c s) (sigXPHat s) (vHat d)
            (hL c s) (hXP s) (hv d)) a b) i j
  have h7 : IsContinuousAffine
      (fun z ↦ (B₀ * linBilinear Matrix.vecMulVec vHat sigPXHat (v z) (sigPX z) * A₁ᵀ) i j) :=
    isContinuousAffine_mul_matrix _ A₁ᵀ
      (fun a b ↦ isContinuousAffine_matrix_mul B₀ _ (fun c d ↦ by
        simp_rw [linBilinear_vecMulVec_apply]
        exact IsContinuousAffine.linBilinear_mul (vHat c) (sigPXHat d) (hv c) (hPX d)) a b) i j
  have h8 : IsContinuousAffine (fun z ↦ (B₀ * linTrilinear (fun v' s' LT' ↦
      Matrix.vecMulVec v' s' * LT') vHat sigPXHat LHatᵀ (v z) (sigPX z) (L z)ᵀ * B₁ᵀ) i j) :=
    isContinuousAffine_mul_matrix _ B₁ᵀ
      (fun a b ↦ isContinuousAffine_matrix_mul B₀ _ (fun c d ↦ by
        simp_rw [linTrilinear_vecMulVec_mul_apply]
        exact IsContinuousAffine.sum Finset.univ _ fun s _ ↦
          IsContinuousAffine.linTrilinear_mul (vHat c) (sigPXHat s) (LHatᵀ s d)
            (hv c) (hPX s) (hLT s d)) a b) i j
  have h9 : IsContinuousAffine
      (fun z ↦ (pCov • (B₀ * linBilinear Matrix.vecMulVec vHat vHat (v z) (v z) * B₁ᵀ)) i j) :=
    (isContinuousAffine_mul_matrix _ B₁ᵀ
      (fun a b ↦ isContinuousAffine_matrix_mul B₀ _ (fun c d ↦ by
        simp_rw [linBilinear_vecMulVec_apply]
        exact IsContinuousAffine.linBilinear_mul (vHat c) (vHat d) (hv c) (hv d)) a b)
      i j).const_mul pCov
  simp_rw [quadCovBlockLin_def, Matrix.add_apply]
  exact (((((((h1.add h2).add h3).add h4).add h5).add h6).add h7).add h8).add h9

private lemma firstOrderAgree_quadCovBlockLin
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {z₀ : E} {nx nu : ℕ}
    (A₀ A₁ : Matrix (Fin nx) (Fin nx) ℝ) (B₀ B₁ : Matrix (Fin nx) (Fin nu) ℝ)
    (L₁ L₂ : E → Matrix (Fin nu) (Fin nx) ℝ) (v₁ v₂ : E → Fin nu → ℝ)
    (sig₁ sig₂ : E → Matrix (Fin nx) (Fin nx) ℝ) (sigXP₁ sigXP₂ sigPX₁ sigPX₂ : E → Fin nx → ℝ)
    (pCov : ℝ)
    (hL : ∀ a b, FirstOrderAgree (fun z ↦ L₁ z a b) (fun z ↦ L₂ z a b) z₀)
    (hv : ∀ a, FirstOrderAgree (fun z ↦ v₁ z a) (fun z ↦ v₂ z a) z₀)
    (hsig : ∀ a b, FirstOrderAgree (fun z ↦ sig₁ z a b) (fun z ↦ sig₂ z a b) z₀)
    (hXP : ∀ a, FirstOrderAgree (fun z ↦ sigXP₁ z a) (fun z ↦ sigXP₂ z a) z₀)
    (hPX : ∀ a, FirstOrderAgree (fun z ↦ sigPX₁ z a) (fun z ↦ sigPX₂ z a) z₀)
    (i j : Fin nx) :
    FirstOrderAgree
      (fun z ↦ quadCovBlockLin A₀ A₁ B₀ B₁
        (L₂ z₀) (v₂ z₀) (sig₂ z₀) (sigXP₂ z₀) (sigPX₂ z₀)
        (L₁ z) (v₁ z) (sig₁ z) (sigXP₁ z) (sigPX₁ z) pCov i j)
      (fun z ↦ quadCovBlock A₀ A₁ B₀ B₁ (L₂ z) (v₂ z) (sig₂ z) (sigXP₂ z) (sigPX₂ z) pCov i j)
      z₀ := by
  have hLT : ∀ a b, FirstOrderAgree (fun z ↦ (L₁ z)ᵀ a b) (fun z ↦ (L₂ z)ᵀ a b) z₀ :=
    fun a b ↦ hL b a
  have h1 : FirstOrderAgree (fun z ↦ (A₀ * sig₁ z * A₁ᵀ) i j)
      (fun z ↦ (A₀ * sig₂ z * A₁ᵀ) i j) z₀ :=
    firstOrderAgree_mul_matrix z₀ _ _ A₁ᵀ
      (fun a b ↦ firstOrderAgree_matrix_mul z₀ A₀ sig₁ sig₂ hsig a b) i j
  have h2 : FirstOrderAgree
      (fun z ↦ (A₀ * linBilinear (· * ·) (sig₂ z₀) (L₂ z₀)ᵀ (sig₁ z) (L₁ z)ᵀ * B₁ᵀ) i j)
      (fun z ↦ (A₀ * (sig₂ z * (L₂ z)ᵀ) * B₁ᵀ) i j) z₀ :=
    firstOrderAgree_mul_matrix z₀ _ _ B₁ᵀ (fun a b ↦ firstOrderAgree_matrix_mul z₀ A₀ _ _
      (fun c d ↦ by
        simp_rw [linBilinear_matrix_mul_apply, Matrix.mul_apply]
        exact FirstOrderAgree.sum Finset.univ _ _ fun s _ ↦
          FirstOrderAgree.linBilinear_mul (hsig c s) (hLT s d)) a b) i j
  have h3 : FirstOrderAgree
      (fun z ↦ (B₀ * linBilinear (· * ·) (L₂ z₀) (sig₂ z₀) (L₁ z) (sig₁ z) * A₁ᵀ) i j)
      (fun z ↦ (B₀ * (L₂ z * sig₂ z) * A₁ᵀ) i j) z₀ :=
    firstOrderAgree_mul_matrix z₀ _ _ A₁ᵀ (fun a b ↦ firstOrderAgree_matrix_mul z₀ B₀ _ _
      (fun c d ↦ by
        simp_rw [linBilinear_matrix_mul_apply, Matrix.mul_apply]
        exact FirstOrderAgree.sum Finset.univ _ _ fun s _ ↦
          FirstOrderAgree.linBilinear_mul (hL c s) (hsig s d)) a b) i j
  have h4 : FirstOrderAgree
      (fun z ↦ (B₀ * linTrilinear (fun X Y Z ↦ X * Y * Z)
        (L₂ z₀) (sig₂ z₀) (L₂ z₀)ᵀ (L₁ z) (sig₁ z) (L₁ z)ᵀ * B₁ᵀ) i j)
      (fun z ↦ (B₀ * (L₂ z * sig₂ z * (L₂ z)ᵀ) * B₁ᵀ) i j) z₀ :=
    firstOrderAgree_mul_matrix z₀ _ _ B₁ᵀ (fun a b ↦ firstOrderAgree_matrix_mul z₀ B₀ _ _
      (fun c d ↦ by
        have hLHS : (fun z ↦ linTrilinear (fun X Y Z ↦ X * Y * Z)
            (L₂ z₀) (sig₂ z₀) (L₂ z₀)ᵀ (L₁ z) (sig₁ z) (L₁ z)ᵀ c d) = fun z ↦
            ∑ r : Fin nx, ∑ s : Fin nx, linTrilinear (fun x y z ↦ x * y * z)
              (L₂ z₀ c r) (sig₂ z₀ r s) ((L₂ z₀)ᵀ s d)
              (L₁ z c r) (sig₁ z r s) ((L₁ z)ᵀ s d) := by
          ext z
          exact linTrilinear_matrix_mul_apply (L₂ z₀) (L₁ z) (sig₂ z₀) (sig₁ z)
            (L₂ z₀)ᵀ (L₁ z)ᵀ c d
        have hRHS : (fun z ↦ (L₂ z * sig₂ z * (L₂ z)ᵀ) c d) = fun z ↦
            ∑ r : Fin nx, ∑ s : Fin nx, L₂ z c r * sig₂ z r s * (L₂ z)ᵀ s d := by
          ext z; simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
        rw [hLHS, hRHS]
        exact FirstOrderAgree.sum Finset.univ _ _ fun r _ ↦
          FirstOrderAgree.sum Finset.univ _ _ fun s _ ↦
            FirstOrderAgree.linTrilinear_mul (hL c r) (hsig r s) (hLT s d)) a b) i j
  have h5 : FirstOrderAgree
      (fun z ↦ (A₀ * linBilinear Matrix.vecMulVec (sigXP₂ z₀) (v₂ z₀)
        (sigXP₁ z) (v₁ z) * B₁ᵀ) i j)
      (fun z ↦ (A₀ * Matrix.vecMulVec (sigXP₂ z) (v₂ z) * B₁ᵀ) i j) z₀ :=
    firstOrderAgree_mul_matrix z₀ _ _ B₁ᵀ (fun a b ↦ firstOrderAgree_matrix_mul z₀ A₀ _ _
      (fun c d ↦ by
        simp_rw [linBilinear_vecMulVec_apply, Matrix.vecMulVec_apply]
        exact FirstOrderAgree.linBilinear_mul (hXP c) (hv d)) a b) i j
  have h6 : FirstOrderAgree
      (fun z ↦ (B₀ * linTrilinear (fun L' s' v' ↦ L' * Matrix.vecMulVec s' v')
        (L₂ z₀) (sigXP₂ z₀) (v₂ z₀) (L₁ z) (sigXP₁ z) (v₁ z) * B₁ᵀ) i j)
      (fun z ↦ (B₀ * (L₂ z * Matrix.vecMulVec (sigXP₂ z) (v₂ z)) * B₁ᵀ) i j) z₀ :=
    firstOrderAgree_mul_matrix z₀ _ _ B₁ᵀ (fun a b ↦ firstOrderAgree_matrix_mul z₀ B₀ _ _
      (fun c d ↦ by
        simp_rw [linTrilinear_mul_vecMulVec_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
          ← mul_assoc]
        exact FirstOrderAgree.sum Finset.univ _ _ fun s _ ↦
          FirstOrderAgree.linTrilinear_mul (hL c s) (hXP s) (hv d)) a b) i j
  have h7 : FirstOrderAgree
      (fun z ↦ (B₀ * linBilinear Matrix.vecMulVec (v₂ z₀) (sigPX₂ z₀)
        (v₁ z) (sigPX₁ z) * A₁ᵀ) i j)
      (fun z ↦ (B₀ * Matrix.vecMulVec (v₂ z) (sigPX₂ z) * A₁ᵀ) i j) z₀ :=
    firstOrderAgree_mul_matrix z₀ _ _ A₁ᵀ (fun a b ↦ firstOrderAgree_matrix_mul z₀ B₀ _ _
      (fun c d ↦ by
        simp_rw [linBilinear_vecMulVec_apply, Matrix.vecMulVec_apply]
        exact FirstOrderAgree.linBilinear_mul (hv c) (hPX d)) a b) i j
  have h8 : FirstOrderAgree
      (fun z ↦ (B₀ * linTrilinear (fun v' s' LT' ↦ Matrix.vecMulVec v' s' * LT')
        (v₂ z₀) (sigPX₂ z₀) (L₂ z₀)ᵀ (v₁ z) (sigPX₁ z) (L₁ z)ᵀ * B₁ᵀ) i j)
      (fun z ↦ (B₀ * (Matrix.vecMulVec (v₂ z) (sigPX₂ z) * (L₂ z)ᵀ) * B₁ᵀ) i j) z₀ :=
    firstOrderAgree_mul_matrix z₀ _ _ B₁ᵀ (fun a b ↦ firstOrderAgree_matrix_mul z₀ B₀ _ _
      (fun c d ↦ by
        simp_rw [linTrilinear_vecMulVec_mul_apply, Matrix.mul_apply, Matrix.vecMulVec_apply]
        exact FirstOrderAgree.sum Finset.univ _ _ fun s _ ↦
          FirstOrderAgree.linTrilinear_mul (hv c) (hPX s) (hLT s d)) a b) i j
  have h9 : FirstOrderAgree
      (fun z ↦ (pCov • (B₀ * linBilinear Matrix.vecMulVec (v₂ z₀) (v₂ z₀)
        (v₁ z) (v₁ z) * B₁ᵀ)) i j)
      (fun z ↦ (pCov • (B₀ * Matrix.vecMulVec (v₂ z) (v₂ z) * B₁ᵀ)) i j) z₀ :=
    (firstOrderAgree_mul_matrix z₀ _ _ B₁ᵀ (fun a b ↦ firstOrderAgree_matrix_mul z₀ B₀ _ _
      (fun c d ↦ by
        simp_rw [linBilinear_vecMulVec_apply, Matrix.vecMulVec_apply]
        exact FirstOrderAgree.linBilinear_mul (hv c) (hv d)) a b) i j).const_mul pCov
  simp_rw [quadCovBlock_eq_expanded, quadCovBlockLin_def, Matrix.add_apply]
  exact (((((((h1.add h2).add h3).add h4).add h5).add h6).add h7).add h8).add h9

/-- Every coordinate of `stepStageMomentsLin` is continuous affine in `z : DecisionVec`. -/
theorem isContinuousAffine_stepStageMomentsLin {Ω : Type*} [MeasurableSpace Ω]
    {N nx nu nw np : ℕ} (dyn : LinearParametricDynamics nx nu nw np)
    (ens : StochasticSteeringEnsemble Ω N nx nw np)
    (polHat : AffineFeedbackPolicy N nx nu) (pyrHat : MomentPyramid N nx np) (k : Fin N) :
    (∀ α i, IsContinuousAffine (fun z : DecisionVec N nx nu np ↦
      (stepStageMomentsLin dyn ens (polHat.gain k) (polHat.feedforward k) k
        (pyrHat.stage k.castSucc) ((unpackPyramid z).stage k.castSucc)
        ((unpackPolicy z).gain k) ((unpackPolicy z).feedforward k)).mean α i)) ∧
    (∀ α β i j, IsContinuousAffine (fun z : DecisionVec N nx nu np ↦
      (stepStageMomentsLin dyn ens (polHat.gain k) (polHat.feedforward k) k
        (pyrHat.stage k.castSucc) ((unpackPyramid z).stage k.castSucc)
        ((unpackPolicy z).gain k) ((unpackPolicy z).feedforward k)).stateCov α β i j)) ∧
    (∀ α β i, IsContinuousAffine (fun z : DecisionVec N nx nu np ↦
      (stepStageMomentsLin dyn ens (polHat.gain k) (polHat.feedforward k) k
        (pyrHat.stage k.castSucc) ((unpackPyramid z).stage k.castSucc)
        ((unpackPolicy z).gain k) ((unpackPolicy z).feedforward k)).paramCov α β i)) := by
  have hL : ∀ a b, IsContinuousAffine (fun z : DecisionVec N nx nu np ↦
      (unpackPolicy z).gain k a b) := isContinuousAffine_gain k
  have hv : ∀ a, IsContinuousAffine (fun z : DecisionVec N nx nu np ↦
      (unpackPolicy z).feedforward k a) := isContinuousAffine_feedforward k
  have hm : ∀ γ a, IsContinuousAffine (fun z : DecisionVec N nx nu np ↦
      ((unpackPyramid z).stage k.castSucc).mean γ a) := fun γ a ↦ by
    simpa only [MomentPyramid.stage_mean] using isContinuousAffine_mean k.castSucc γ a
  have hs : ∀ γ δ a b, IsContinuousAffine (fun z : DecisionVec N nx nu np ↦
      ((unpackPyramid z).stage k.castSucc).stateCov γ δ a b) := fun γ δ a b ↦ by
    simpa only [MomentPyramid.stage_stateCov] using isContinuousAffine_stateCov k.castSucc γ δ a b
  have hp : ∀ γ δ a, IsContinuousAffine (fun z : DecisionVec N nx nu np ↦
      ((unpackPyramid z).stage k.castSucc).paramCov γ δ a) := fun γ δ a ↦ by
    simpa only [MomentPyramid.stage_paramCov] using isContinuousAffine_paramCov k.castSucc γ δ a
  refine ⟨fun α i ↦ ?_, fun α β i j ↦ ?_, fun α β i ↦ ?_⟩
  · simp only [stepStageMomentsLin_mean, meanStepLin_def, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    refine (((isContinuousAffine_mulVec dyn.aBar _ (hm _) i).add
      (isContinuousAffine_mulVec dyn.bBar _
        (isContinuousAffine_linMulVec _ _ _ _ hL (hm _)) i)).add
      ((isContinuousAffine_mulVec dyn.bBar _ hv i).const_mul _)).add
      (IsContinuousAffine.sum Finset.univ _ fun j' _ ↦
        ((isContinuousAffine_mulVec (dyn.aTilde j') _ (hm _) i).add
          (isContinuousAffine_mulVec (dyn.bTilde j') _
            (isContinuousAffine_linMulVec _ _ _ _ hL (hm _)) i)).add
          ((isContinuousAffine_mulVec (dyn.bTilde j') _ hv i).const_mul _))
  · simp only [stepStageMomentsLin_stateCov, stateCovStepLin_def, Matrix.add_apply,
      Matrix.sum_apply]
    have hq0 := isContinuousAffine_quadCovBlockLin dyn.aBar dyn.aBar dyn.bBar dyn.bBar
      (polHat.gain k) (polHat.feedforward k)
      ((pyrHat.stage k.castSucc).stateCov (castSuccWord k α) (castSuccWord k β))
      ((pyrHat.stage k.castSucc).paramCov (castSuccWord k α) (castSuccWord k β))
      ((pyrHat.stage k.castSucc).paramCov (castSuccWord k β) (castSuccWord k α))
      (fun z ↦ (unpackPolicy z).gain k) (fun z ↦ (unpackPolicy z).feedforward k)
      (fun z ↦ ((unpackPyramid z).stage k.castSucc).stateCov (castSuccWord k α) (castSuccWord k β))
      (fun z ↦ ((unpackPyramid z).stage k.castSucc).paramCov (castSuccWord k α) (castSuccWord k β))
      (fun z ↦ ((unpackPyramid z).stage k.castSucc).paramCov (castSuccWord k β) (castSuccWord k α))
      (paramCrossCov ens α.1 β.1) hL hv (hs _ _) (hp _ _) (hp _ _) i j
    have hq1 : IsContinuousAffine (fun z : DecisionVec N nx nu np ↦ ∑ j' : Fin np,
        quadCovBlockLin dyn.aBar (dyn.aTilde j') dyn.bBar (dyn.bTilde j')
          (polHat.gain k) (polHat.feedforward k)
          ((pyrHat.stage k.castSucc).stateCov (castSuccWord k α) (snocWord k β j'))
          ((pyrHat.stage k.castSucc).paramCov (castSuccWord k α) (snocWord k β j'))
          ((pyrHat.stage k.castSucc).paramCov (snocWord k β j') (castSuccWord k α))
          ((unpackPolicy z).gain k) ((unpackPolicy z).feedforward k)
          (((unpackPyramid z).stage k.castSucc).stateCov (castSuccWord k α) (snocWord k β j'))
          (((unpackPyramid z).stage k.castSucc).paramCov (castSuccWord k α) (snocWord k β j'))
          (((unpackPyramid z).stage k.castSucc).paramCov (snocWord k β j') (castSuccWord k α))
          (paramCrossCov ens α.1 (β.1 ++ [j'])) i j) :=
      IsContinuousAffine.sum Finset.univ _ fun j' _ ↦
        isContinuousAffine_quadCovBlockLin dyn.aBar (dyn.aTilde j') dyn.bBar (dyn.bTilde j')
          (polHat.gain k) (polHat.feedforward k)
          ((pyrHat.stage k.castSucc).stateCov (castSuccWord k α) (snocWord k β j'))
          ((pyrHat.stage k.castSucc).paramCov (castSuccWord k α) (snocWord k β j'))
          ((pyrHat.stage k.castSucc).paramCov (snocWord k β j') (castSuccWord k α))
          (fun z ↦ (unpackPolicy z).gain k) (fun z ↦ (unpackPolicy z).feedforward k)
          (fun z ↦ ((unpackPyramid z).stage k.castSucc).stateCov
            (castSuccWord k α) (snocWord k β j'))
          (fun z ↦ ((unpackPyramid z).stage k.castSucc).paramCov
            (castSuccWord k α) (snocWord k β j'))
          (fun z ↦ ((unpackPyramid z).stage k.castSucc).paramCov
            (snocWord k β j') (castSuccWord k α))
          (paramCrossCov ens α.1 (β.1 ++ [j'])) hL hv (hs _ _) (hp _ _) (hp _ _) i j
    have hq2 : IsContinuousAffine (fun z : DecisionVec N nx nu np ↦ ∑ i' : Fin np,
        quadCovBlockLin (dyn.aTilde i') dyn.aBar (dyn.bTilde i') dyn.bBar
          (polHat.gain k) (polHat.feedforward k)
          ((pyrHat.stage k.castSucc).stateCov (snocWord k α i') (castSuccWord k β))
          ((pyrHat.stage k.castSucc).paramCov (snocWord k α i') (castSuccWord k β))
          ((pyrHat.stage k.castSucc).paramCov (castSuccWord k β) (snocWord k α i'))
          ((unpackPolicy z).gain k) ((unpackPolicy z).feedforward k)
          (((unpackPyramid z).stage k.castSucc).stateCov (snocWord k α i') (castSuccWord k β))
          (((unpackPyramid z).stage k.castSucc).paramCov (snocWord k α i') (castSuccWord k β))
          (((unpackPyramid z).stage k.castSucc).paramCov (castSuccWord k β) (snocWord k α i'))
          (paramCrossCov ens (α.1 ++ [i']) β.1) i j) :=
      IsContinuousAffine.sum Finset.univ _ fun i' _ ↦
        isContinuousAffine_quadCovBlockLin (dyn.aTilde i') dyn.aBar (dyn.bTilde i') dyn.bBar
          (polHat.gain k) (polHat.feedforward k)
          ((pyrHat.stage k.castSucc).stateCov (snocWord k α i') (castSuccWord k β))
          ((pyrHat.stage k.castSucc).paramCov (snocWord k α i') (castSuccWord k β))
          ((pyrHat.stage k.castSucc).paramCov (castSuccWord k β) (snocWord k α i'))
          (fun z ↦ (unpackPolicy z).gain k) (fun z ↦ (unpackPolicy z).feedforward k)
          (fun z ↦ ((unpackPyramid z).stage k.castSucc).stateCov
            (snocWord k α i') (castSuccWord k β))
          (fun z ↦ ((unpackPyramid z).stage k.castSucc).paramCov
            (snocWord k α i') (castSuccWord k β))
          (fun z ↦ ((unpackPyramid z).stage k.castSucc).paramCov
            (castSuccWord k β) (snocWord k α i'))
          (paramCrossCov ens (α.1 ++ [i']) β.1) hL hv (hs _ _) (hp _ _) (hp _ _) i j
    have hq3 : IsContinuousAffine (fun z : DecisionVec N nx nu np ↦
        ∑ i' : Fin np, ∑ j' : Fin np,
          quadCovBlockLin (dyn.aTilde i') (dyn.aTilde j') (dyn.bTilde i') (dyn.bTilde j')
            (polHat.gain k) (polHat.feedforward k)
            ((pyrHat.stage k.castSucc).stateCov (snocWord k α i') (snocWord k β j'))
            ((pyrHat.stage k.castSucc).paramCov (snocWord k α i') (snocWord k β j'))
            ((pyrHat.stage k.castSucc).paramCov (snocWord k β j') (snocWord k α i'))
            ((unpackPolicy z).gain k) ((unpackPolicy z).feedforward k)
            (((unpackPyramid z).stage k.castSucc).stateCov (snocWord k α i') (snocWord k β j'))
            (((unpackPyramid z).stage k.castSucc).paramCov (snocWord k α i') (snocWord k β j'))
            (((unpackPyramid z).stage k.castSucc).paramCov (snocWord k β j') (snocWord k α i'))
            (paramCrossCov ens (α.1 ++ [i']) (β.1 ++ [j'])) i j) :=
      IsContinuousAffine.sum Finset.univ _ fun i' _ ↦
        IsContinuousAffine.sum Finset.univ _ fun j' _ ↦
          isContinuousAffine_quadCovBlockLin (dyn.aTilde i') (dyn.aTilde j')
            (dyn.bTilde i') (dyn.bTilde j')
            (polHat.gain k) (polHat.feedforward k)
            ((pyrHat.stage k.castSucc).stateCov (snocWord k α i') (snocWord k β j'))
            ((pyrHat.stage k.castSucc).paramCov (snocWord k α i') (snocWord k β j'))
            ((pyrHat.stage k.castSucc).paramCov (snocWord k β j') (snocWord k α i'))
            (fun z ↦ (unpackPolicy z).gain k) (fun z ↦ (unpackPolicy z).feedforward k)
            (fun z ↦ ((unpackPyramid z).stage k.castSucc).stateCov
              (snocWord k α i') (snocWord k β j'))
            (fun z ↦ ((unpackPyramid z).stage k.castSucc).paramCov
              (snocWord k α i') (snocWord k β j'))
            (fun z ↦ ((unpackPyramid z).stage k.castSucc).paramCov
              (snocWord k β j') (snocWord k α i'))
            (paramCrossCov ens (α.1 ++ [i']) (β.1 ++ [j'])) hL hv (hs _ _) (hp _ _) (hp _ _) i j
    exact (((hq0.add hq1).add hq2).add hq3).add (IsContinuousAffine.const _)
  · simp only [stepStageMomentsLin_paramCov, paramCovStepLin_def, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    refine (((isContinuousAffine_mulVec dyn.aBar _ (hp _ _) i).add
      (isContinuousAffine_mulVec dyn.bBar _
        (isContinuousAffine_linMulVec _ _ _ _ hL (hp _ _)) i)).add
      ((isContinuousAffine_mulVec dyn.bBar _ hv i).const_mul _)).add
      (IsContinuousAffine.sum Finset.univ _ fun i' _ ↦
        ((isContinuousAffine_mulVec (dyn.aTilde i') _ (hp _ _) i).add
          (isContinuousAffine_mulVec (dyn.bTilde i') _
            (isContinuousAffine_linMulVec _ _ _ _ hL (hp _ _)) i)).add
          ((isContinuousAffine_mulVec (dyn.bTilde i') _ hv i).const_mul _))

/-- At `z₀ = packDecision polHat pyrHat`, every coordinate of `stepStageMomentsLin` agrees to
first order (`FirstOrderAgree`) with the corresponding coordinate of `stepStageMoments`. -/
theorem firstOrderAgree_stepStageMomentsLin {Ω : Type*} [MeasurableSpace Ω]
    {N nx nu nw np : ℕ} (dyn : LinearParametricDynamics nx nu nw np)
    (ens : StochasticSteeringEnsemble Ω N nx nw np)
    (polHat : AffineFeedbackPolicy N nx nu) (pyrHat : MomentPyramid N nx np) (k : Fin N) :
    let z₀ := packDecision polHat pyrHat
    (∀ α i, FirstOrderAgree
      (fun z ↦ (stepStageMomentsLin dyn ens (polHat.gain k) (polHat.feedforward k) k
        (pyrHat.stage k.castSucc) ((unpackPyramid z).stage k.castSucc)
        ((unpackPolicy z).gain k) ((unpackPolicy z).feedforward k)).mean α i)
      (fun z ↦ (stepStageMoments dyn ens ((unpackPolicy z).gain k)
        ((unpackPolicy z).feedforward k) k ((unpackPyramid z).stage k.castSucc)).mean α i) z₀) ∧
    (∀ α β i j, FirstOrderAgree
      (fun z ↦ (stepStageMomentsLin dyn ens (polHat.gain k) (polHat.feedforward k) k
        (pyrHat.stage k.castSucc) ((unpackPyramid z).stage k.castSucc)
        ((unpackPolicy z).gain k) ((unpackPolicy z).feedforward k)).stateCov α β i j)
      (fun z ↦ (stepStageMoments dyn ens ((unpackPolicy z).gain k)
        ((unpackPolicy z).feedforward k) k
        ((unpackPyramid z).stage k.castSucc)).stateCov α β i j) z₀) ∧
    (∀ α β i, FirstOrderAgree
      (fun z ↦ (stepStageMomentsLin dyn ens (polHat.gain k) (polHat.feedforward k) k
        (pyrHat.stage k.castSucc) ((unpackPyramid z).stage k.castSucc)
        ((unpackPolicy z).gain k) ((unpackPolicy z).feedforward k)).paramCov α β i)
      (fun z ↦ (stepStageMoments dyn ens ((unpackPolicy z).gain k)
        ((unpackPolicy z).feedforward k) k
        ((unpackPyramid z).stage k.castSucc)).paramCov α β i) z₀) := by
  intro z₀
  have hL : ∀ a b, FirstOrderAgree
      (fun z ↦ (unpackPolicy z).gain k a b) (fun z ↦ (unpackPolicy z).gain k a b) z₀ :=
    fun a b ↦ FirstOrderAgree.of_isContinuousAffine (isContinuousAffine_gain k a b)
  have hv : ∀ a, FirstOrderAgree
      (fun z ↦ (unpackPolicy z).feedforward k a)
      (fun z ↦ (unpackPolicy z).feedforward k a) z₀ :=
    fun a ↦ FirstOrderAgree.of_isContinuousAffine (isContinuousAffine_feedforward k a)
  have hm : ∀ γ a, FirstOrderAgree
      (fun z ↦ ((unpackPyramid z).stage k.castSucc).mean γ a)
      (fun z ↦ ((unpackPyramid z).stage k.castSucc).mean γ a) z₀ := fun γ a ↦ by
    simpa only [MomentPyramid.stage_mean] using
      FirstOrderAgree.of_isContinuousAffine (isContinuousAffine_mean k.castSucc γ a)
  have hs : ∀ γ δ a b, FirstOrderAgree
      (fun z ↦ ((unpackPyramid z).stage k.castSucc).stateCov γ δ a b)
      (fun z ↦ ((unpackPyramid z).stage k.castSucc).stateCov γ δ a b) z₀ := fun γ δ a b ↦ by
    simpa only [MomentPyramid.stage_stateCov] using
      FirstOrderAgree.of_isContinuousAffine (isContinuousAffine_stateCov k.castSucc γ δ a b)
  have hp : ∀ γ δ a, FirstOrderAgree
      (fun z ↦ ((unpackPyramid z).stage k.castSucc).paramCov γ δ a)
      (fun z ↦ ((unpackPyramid z).stage k.castSucc).paramCov γ δ a) z₀ := fun γ δ a ↦ by
    simpa only [MomentPyramid.stage_paramCov] using
      FirstOrderAgree.of_isContinuousAffine (isContinuousAffine_paramCov k.castSucc γ δ a)
  have hL0 : (unpackPolicy z₀).gain k = polHat.gain k := by simp [z₀]
  have hv0 : (unpackPolicy z₀).feedforward k = polHat.feedforward k := by simp [z₀]
  have hpyr0 : (unpackPyramid z₀).stage k.castSucc = pyrHat.stage k.castSucc := by simp [z₀]
  refine ⟨fun α i ↦ ?_, fun α β i j ↦ ?_, fun α β i ↦ ?_⟩
  · have hmean_eq : (fun z ↦ (stepStageMoments dyn ens ((unpackPolicy z).gain k)
        ((unpackPolicy z).feedforward k) k ((unpackPyramid z).stage k.castSucc)).mean α i) =
        fun z ↦ (dyn.aBar *ᵥ ((unpackPyramid z).stage k.castSucc).mean (castSuccWord k α) +
          dyn.bBar *ᵥ ((unpackPolicy z).gain k *ᵥ
            ((unpackPyramid z).stage k.castSucc).mean (castSuccWord k α)) +
          paramRawMoment ens α.1 • (dyn.bBar *ᵥ (unpackPolicy z).feedforward k) +
          ∑ j' : Fin np, (dyn.aTilde j' *ᵥ ((unpackPyramid z).stage k.castSucc).mean
              (snocWord k α j') +
            dyn.bTilde j' *ᵥ ((unpackPolicy z).gain k *ᵥ
              ((unpackPyramid z).stage k.castSucc).mean (snocWord k α j')) +
            paramRawMoment ens (α.1 ++ [j']) •
              (dyn.bTilde j' *ᵥ (unpackPolicy z).feedforward k))) i := by
      ext z; simp only [stepStageMoments_mean, meanStep_def]
      simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
    rw [hmean_eq]
    simp only [stepStageMomentsLin_mean, meanStepLin_def, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [← hL0, ← hpyr0]
    refine (((firstOrderAgree_mulVec z₀ dyn.aBar _ _ (hm _) i).add
      (firstOrderAgree_mulVec z₀ dyn.bBar _ _
        (firstOrderAgree_linMulVec z₀ _ _ _ _ hL (hm _)) i)).add
      ((firstOrderAgree_mulVec z₀ dyn.bBar _ _ hv i).const_mul _)).add
      (FirstOrderAgree.sum Finset.univ _ _ fun j' _ ↦
        ((firstOrderAgree_mulVec z₀ (dyn.aTilde j') _ _ (hm _) i).add
          (firstOrderAgree_mulVec z₀ (dyn.bTilde j') _ _
            (firstOrderAgree_linMulVec z₀ _ _ _ _ hL (hm _)) i)).add
          ((firstOrderAgree_mulVec z₀ (dyn.bTilde j') _ _ hv i).const_mul _))
  · simp_rw [stepStageMomentsLin_stateCov, stepStageMoments_stateCov]
    simp only [stateCovStepLin_def, stateCovStep_eq_blocks, Matrix.add_apply, Matrix.sum_apply]
    rw [← hL0, ← hv0, ← hpyr0]
    have hq0 := firstOrderAgree_quadCovBlockLin dyn.aBar dyn.aBar dyn.bBar dyn.bBar
      (fun z ↦ (unpackPolicy z).gain k) (fun z ↦ (unpackPolicy z).gain k)
      (fun z ↦ (unpackPolicy z).feedforward k) (fun z ↦ (unpackPolicy z).feedforward k)
      (fun z ↦ ((unpackPyramid z).stage k.castSucc).stateCov (castSuccWord k α) (castSuccWord k β))
      (fun z ↦ ((unpackPyramid z).stage k.castSucc).stateCov (castSuccWord k α) (castSuccWord k β))
      (fun z ↦ ((unpackPyramid z).stage k.castSucc).paramCov (castSuccWord k α) (castSuccWord k β))
      (fun z ↦ ((unpackPyramid z).stage k.castSucc).paramCov (castSuccWord k α) (castSuccWord k β))
      (fun z ↦ ((unpackPyramid z).stage k.castSucc).paramCov (castSuccWord k β) (castSuccWord k α))
      (fun z ↦ ((unpackPyramid z).stage k.castSucc).paramCov (castSuccWord k β) (castSuccWord k α))
      (paramCrossCov ens α.1 β.1) hL hv (hs _ _) (hp _ _) (hp _ _) i j
    have hq1 := FirstOrderAgree.sum (Finset.univ : Finset (Fin np))
      (fun j' z ↦ quadCovBlockLin dyn.aBar (dyn.aTilde j') dyn.bBar (dyn.bTilde j')
        ((unpackPolicy z₀).gain k) ((unpackPolicy z₀).feedforward k)
        (((unpackPyramid z₀).stage k.castSucc).stateCov (castSuccWord k α) (snocWord k β j'))
        (((unpackPyramid z₀).stage k.castSucc).paramCov (castSuccWord k α) (snocWord k β j'))
        (((unpackPyramid z₀).stage k.castSucc).paramCov (snocWord k β j') (castSuccWord k α))
        ((unpackPolicy z).gain k) ((unpackPolicy z).feedforward k)
        (((unpackPyramid z).stage k.castSucc).stateCov (castSuccWord k α) (snocWord k β j'))
        (((unpackPyramid z).stage k.castSucc).paramCov (castSuccWord k α) (snocWord k β j'))
        (((unpackPyramid z).stage k.castSucc).paramCov (snocWord k β j') (castSuccWord k α))
        (paramCrossCov ens α.1 (β.1 ++ [j'])) i j)
      (fun j' z ↦ quadCovBlock dyn.aBar (dyn.aTilde j') dyn.bBar (dyn.bTilde j')
        ((unpackPolicy z).gain k) ((unpackPolicy z).feedforward k)
        (((unpackPyramid z).stage k.castSucc).stateCov (castSuccWord k α) (snocWord k β j'))
        (((unpackPyramid z).stage k.castSucc).paramCov (castSuccWord k α) (snocWord k β j'))
        (((unpackPyramid z).stage k.castSucc).paramCov (snocWord k β j') (castSuccWord k α))
        (paramCrossCov ens α.1 (β.1 ++ [j'])) i j)
      fun j' _ ↦ firstOrderAgree_quadCovBlockLin dyn.aBar (dyn.aTilde j') dyn.bBar
        (dyn.bTilde j') (fun z ↦ (unpackPolicy z).gain k) (fun z ↦ (unpackPolicy z).gain k)
        (fun z ↦ (unpackPolicy z).feedforward k) (fun z ↦ (unpackPolicy z).feedforward k)
        (fun z ↦ ((unpackPyramid z).stage k.castSucc).stateCov
          (castSuccWord k α) (snocWord k β j'))
        (fun z ↦ ((unpackPyramid z).stage k.castSucc).stateCov
          (castSuccWord k α) (snocWord k β j'))
        (fun z ↦ ((unpackPyramid z).stage k.castSucc).paramCov
          (castSuccWord k α) (snocWord k β j'))
        (fun z ↦ ((unpackPyramid z).stage k.castSucc).paramCov
          (castSuccWord k α) (snocWord k β j'))
        (fun z ↦ ((unpackPyramid z).stage k.castSucc).paramCov
          (snocWord k β j') (castSuccWord k α))
        (fun z ↦ ((unpackPyramid z).stage k.castSucc).paramCov
          (snocWord k β j') (castSuccWord k α))
        (paramCrossCov ens α.1 (β.1 ++ [j'])) hL hv (hs _ _) (hp _ _) (hp _ _) i j
    have hq2 := FirstOrderAgree.sum (Finset.univ : Finset (Fin np))
      (fun i' z ↦ quadCovBlockLin (dyn.aTilde i') dyn.aBar (dyn.bTilde i') dyn.bBar
        ((unpackPolicy z₀).gain k) ((unpackPolicy z₀).feedforward k)
        (((unpackPyramid z₀).stage k.castSucc).stateCov (snocWord k α i') (castSuccWord k β))
        (((unpackPyramid z₀).stage k.castSucc).paramCov (snocWord k α i') (castSuccWord k β))
        (((unpackPyramid z₀).stage k.castSucc).paramCov (castSuccWord k β) (snocWord k α i'))
        ((unpackPolicy z).gain k) ((unpackPolicy z).feedforward k)
        (((unpackPyramid z).stage k.castSucc).stateCov (snocWord k α i') (castSuccWord k β))
        (((unpackPyramid z).stage k.castSucc).paramCov (snocWord k α i') (castSuccWord k β))
        (((unpackPyramid z).stage k.castSucc).paramCov (castSuccWord k β) (snocWord k α i'))
        (paramCrossCov ens (α.1 ++ [i']) β.1) i j)
      (fun i' z ↦ quadCovBlock (dyn.aTilde i') dyn.aBar (dyn.bTilde i') dyn.bBar
        ((unpackPolicy z).gain k) ((unpackPolicy z).feedforward k)
        (((unpackPyramid z).stage k.castSucc).stateCov (snocWord k α i') (castSuccWord k β))
        (((unpackPyramid z).stage k.castSucc).paramCov (snocWord k α i') (castSuccWord k β))
        (((unpackPyramid z).stage k.castSucc).paramCov (castSuccWord k β) (snocWord k α i'))
        (paramCrossCov ens (α.1 ++ [i']) β.1) i j)
      fun i' _ ↦ firstOrderAgree_quadCovBlockLin (dyn.aTilde i') dyn.aBar (dyn.bTilde i') dyn.bBar
        (fun z ↦ (unpackPolicy z).gain k) (fun z ↦ (unpackPolicy z).gain k)
        (fun z ↦ (unpackPolicy z).feedforward k) (fun z ↦ (unpackPolicy z).feedforward k)
        (fun z ↦ ((unpackPyramid z).stage k.castSucc).stateCov
          (snocWord k α i') (castSuccWord k β))
        (fun z ↦ ((unpackPyramid z).stage k.castSucc).stateCov
          (snocWord k α i') (castSuccWord k β))
        (fun z ↦ ((unpackPyramid z).stage k.castSucc).paramCov
          (snocWord k α i') (castSuccWord k β))
        (fun z ↦ ((unpackPyramid z).stage k.castSucc).paramCov
          (snocWord k α i') (castSuccWord k β))
        (fun z ↦ ((unpackPyramid z).stage k.castSucc).paramCov
          (castSuccWord k β) (snocWord k α i'))
        (fun z ↦ ((unpackPyramid z).stage k.castSucc).paramCov
          (castSuccWord k β) (snocWord k α i'))
        (paramCrossCov ens (α.1 ++ [i']) β.1) hL hv (hs _ _) (hp _ _) (hp _ _) i j
    have hq3 := FirstOrderAgree.sum (Finset.univ : Finset (Fin np))
      (fun i' z ↦ ∑ j' : Fin np,
        quadCovBlockLin (dyn.aTilde i') (dyn.aTilde j') (dyn.bTilde i') (dyn.bTilde j')
          ((unpackPolicy z₀).gain k) ((unpackPolicy z₀).feedforward k)
          (((unpackPyramid z₀).stage k.castSucc).stateCov (snocWord k α i') (snocWord k β j'))
          (((unpackPyramid z₀).stage k.castSucc).paramCov (snocWord k α i') (snocWord k β j'))
          (((unpackPyramid z₀).stage k.castSucc).paramCov (snocWord k β j') (snocWord k α i'))
          ((unpackPolicy z).gain k) ((unpackPolicy z).feedforward k)
          (((unpackPyramid z).stage k.castSucc).stateCov (snocWord k α i') (snocWord k β j'))
          (((unpackPyramid z).stage k.castSucc).paramCov (snocWord k α i') (snocWord k β j'))
          (((unpackPyramid z).stage k.castSucc).paramCov (snocWord k β j') (snocWord k α i'))
          (paramCrossCov ens (α.1 ++ [i']) (β.1 ++ [j'])) i j)
      (fun i' z ↦ ∑ j' : Fin np,
        quadCovBlock (dyn.aTilde i') (dyn.aTilde j') (dyn.bTilde i') (dyn.bTilde j')
          ((unpackPolicy z).gain k) ((unpackPolicy z).feedforward k)
          (((unpackPyramid z).stage k.castSucc).stateCov (snocWord k α i') (snocWord k β j'))
          (((unpackPyramid z).stage k.castSucc).paramCov (snocWord k α i') (snocWord k β j'))
          (((unpackPyramid z).stage k.castSucc).paramCov (snocWord k β j') (snocWord k α i'))
          (paramCrossCov ens (α.1 ++ [i']) (β.1 ++ [j'])) i j)
      fun i' _ ↦ FirstOrderAgree.sum Finset.univ _ _ fun j' _ ↦
        firstOrderAgree_quadCovBlockLin (dyn.aTilde i') (dyn.aTilde j')
          (dyn.bTilde i') (dyn.bTilde j')
          (fun z ↦ (unpackPolicy z).gain k) (fun z ↦ (unpackPolicy z).gain k)
          (fun z ↦ (unpackPolicy z).feedforward k) (fun z ↦ (unpackPolicy z).feedforward k)
          (fun z ↦ ((unpackPyramid z).stage k.castSucc).stateCov
            (snocWord k α i') (snocWord k β j'))
          (fun z ↦ ((unpackPyramid z).stage k.castSucc).stateCov
            (snocWord k α i') (snocWord k β j'))
          (fun z ↦ ((unpackPyramid z).stage k.castSucc).paramCov
            (snocWord k α i') (snocWord k β j'))
          (fun z ↦ ((unpackPyramid z).stage k.castSucc).paramCov
            (snocWord k α i') (snocWord k β j'))
          (fun z ↦ ((unpackPyramid z).stage k.castSucc).paramCov
            (snocWord k β j') (snocWord k α i'))
          (fun z ↦ ((unpackPyramid z).stage k.castSucc).paramCov
            (snocWord k β j') (snocWord k α i'))
          (paramCrossCov ens (α.1 ++ [i']) (β.1 ++ [j'])) hL hv (hs _ _) (hp _ _) (hp _ _) i j
    exact (((hq0.add hq1).add hq2).add hq3).add (FirstOrderAgree.const _)
  · have hpc_eq : (fun z ↦ (stepStageMoments dyn ens ((unpackPolicy z).gain k)
        ((unpackPolicy z).feedforward k) k
        ((unpackPyramid z).stage k.castSucc)).paramCov α β i) =
        fun z ↦ (dyn.aBar *ᵥ ((unpackPyramid z).stage k.castSucc).paramCov
            (castSuccWord k α) (castSuccWord k β) +
          dyn.bBar *ᵥ ((unpackPolicy z).gain k *ᵥ
            ((unpackPyramid z).stage k.castSucc).paramCov
              (castSuccWord k α) (castSuccWord k β)) +
          paramCrossCov ens α.1 β.1 • (dyn.bBar *ᵥ (unpackPolicy z).feedforward k) +
          ∑ i' : Fin np, (dyn.aTilde i' *ᵥ ((unpackPyramid z).stage k.castSucc).paramCov
              (snocWord k α i') (castSuccWord k β) +
            dyn.bTilde i' *ᵥ ((unpackPolicy z).gain k *ᵥ
              ((unpackPyramid z).stage k.castSucc).paramCov
                (snocWord k α i') (castSuccWord k β)) +
            paramCrossCov ens (α.1 ++ [i']) β.1 •
              (dyn.bTilde i' *ᵥ (unpackPolicy z).feedforward k))) i := by
      ext z; simp only [stepStageMoments_paramCov, paramCovStep_def]
      simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
    rw [hpc_eq]
    simp only [stepStageMomentsLin_paramCov, paramCovStepLin_def, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [← hL0, ← hpyr0]
    refine (((firstOrderAgree_mulVec z₀ dyn.aBar _ _ (hp _ _) i).add
      (firstOrderAgree_mulVec z₀ dyn.bBar _ _
        (firstOrderAgree_linMulVec z₀ _ _ _ _ hL (hp _ _)) i)).add
      ((firstOrderAgree_mulVec z₀ dyn.bBar _ _ hv i).const_mul _)).add
      (FirstOrderAgree.sum Finset.univ _ _ fun i' _ ↦
        ((firstOrderAgree_mulVec z₀ (dyn.aTilde i') _ _ (hp _ _) i).add
          (firstOrderAgree_mulVec z₀ (dyn.bTilde i') _ _
            (firstOrderAgree_linMulVec z₀ _ _ _ _ hL (hp _ _)) i)).add
          ((firstOrderAgree_mulVec z₀ (dyn.bTilde i') _ _ hv i).const_mul _))

end StepLinProperties

/-! ### 2. Convexity & First-Order Agreement of Chance Constraints and Objectives -/

section ChanceAndObjectiveProperties

private lemma isContinuousAffine_stageMean {N nx nu np : ℕ} (k : Fin N) (i : Fin nx) :
    IsContinuousAffine
      (fun z : DecisionVec N nx nu np ↦ (unpackPyramid z).stageMean k i) := by
  simpa only [MomentPyramid.stageMean_def] using
    isContinuousAffine_mean k.castSucc (nilWordUpTo np (N - k.val)) i

private lemma isContinuousAffine_stageCov {N nx nu np : ℕ} (k : Fin N) (i j : Fin nx) :
    IsContinuousAffine
      (fun z : DecisionVec N nx nu np ↦ (unpackPyramid z).stageCov k i j) := by
  simpa only [MomentPyramid.stageCov_def] using
    isContinuousAffine_stateCov k.castSucc (nilWordUpTo np (N - k.val))
      (nilWordUpTo np (N - k.val)) i j

/-- `stateChanceConLin` is continuous affine (and hence convex) in `z : DecisionVec`. -/
theorem isContinuousAffine_stateChanceConLin {N nx nu np Nx Nu : ℕ}
    (chance : LinearChanceConstraints nx nu Nx Nu) (pyrHat : MomentPyramid N nx np)
    (ix : Fin Nx) (k : Fin N) :
    IsContinuousAffine (fun z : DecisionVec N nx nu np ↦
      stateChanceConLin chance pyrHat (unpackPyramid z) ix k) := by
  have hquad : IsContinuousAffine (fun z : DecisionVec N nx nu np ↦
      ∑ i : Fin nx, chance.alphaX ix i *
        ∑ j : Fin nx, (unpackPyramid z).stageCov k i j * chance.alphaX ix j) :=
    IsContinuousAffine.sum Finset.univ _ fun i _ ↦
      (IsContinuousAffine.sum Finset.univ _ fun j _ ↦
        (isContinuousAffine_stageCov k i j).mul_const (chance.alphaX ix j)).const_mul
        (chance.alphaX ix i)
  have hmean : IsContinuousAffine (fun z : DecisionVec N nx nu np ↦
      ∑ i : Fin nx, chance.alphaX ix i * (unpackPyramid z).stageMean k i) :=
    IsContinuousAffine.sum Finset.univ _ fun i _ ↦
      (isContinuousAffine_stageMean k i).const_mul (chance.alphaX ix i)
  have hcomb : (fun z : DecisionVec N nx nu np ↦
      stateChanceConLin chance pyrHat (unpackPyramid z) ix k) = fun z ↦
      ((1 / (2 * √(stateChanceRefVar chance pyrHat ix k)) *
        (∑ i : Fin nx, chance.alphaX ix i *
          ∑ j : Fin nx, (unpackPyramid z).stageCov k i j * chance.alphaX ix j) +
        √(stateChanceRefVar chance pyrHat ix k) / 2) *
        ChanceConstrained.cantelliReliabilityIndex (chance.deltaX ix) +
      (∑ i : Fin nx, chance.alphaX ix i * (unpackPyramid z).stageMean k i)) -
      chance.betaX ix := by
    ext z; simp only [stateChanceConLin_def, dotProduct, Matrix.mulVec]; ring
  rw [hcomb]
  exact (((hquad.const_mul _).add (IsContinuousAffine.const _)).mul_const _).add hmean |>.sub
    (IsContinuousAffine.const _)

/-- `inputChanceConLin` is continuous affine (and hence convex) in `z : DecisionVec`. -/
theorem isContinuousAffine_inputChanceConLin {N nx nu np Nx Nu : ℕ}
    (chance : LinearChanceConstraints nx nu Nx Nu)
    (polHat : AffineFeedbackPolicy N nx nu) (pyrHat : MomentPyramid N nx np)
    (iu : Fin Nu) (k : Fin N) :
    IsContinuousAffine (fun z : DecisionVec N nx nu np ↦
      inputChanceConLin chance polHat pyrHat (unpackPolicy z) (unpackPyramid z) iu k) := by
  have hquadMat : ∀ a b, IsContinuousAffine (fun z : DecisionVec N nx nu np ↦
      linTrilinear (fun X Y Z ↦ X * Y * Z)
        (polHat.gain k) (pyrHat.stageCov k) (polHat.gain k)ᵀ
        ((unpackPolicy z).gain k) ((unpackPyramid z).stageCov k)
        ((unpackPolicy z).gain k)ᵀ a b) := fun a b ↦ by
    simp_rw [linTrilinear_matrix_mul_apply]
    exact IsContinuousAffine.sum Finset.univ _ fun r _ ↦
      IsContinuousAffine.sum Finset.univ _ fun s _ ↦
        IsContinuousAffine.linTrilinear_mul
          (polHat.gain k a r) (pyrHat.stageCov k r s) ((polHat.gain k)ᵀ s b)
          (isContinuousAffine_gain k a r) (isContinuousAffine_stageCov k r s)
          (isContinuousAffine_gain k b s)
  have hquad : IsContinuousAffine (fun z : DecisionVec N nx nu np ↦
      ∑ i : Fin nu, chance.alphaU iu i * ∑ j : Fin nu,
        linTrilinear (fun X Y Z ↦ X * Y * Z)
          (polHat.gain k) (pyrHat.stageCov k) (polHat.gain k)ᵀ
          ((unpackPolicy z).gain k) ((unpackPyramid z).stageCov k)
          ((unpackPolicy z).gain k)ᵀ i j * chance.alphaU iu j) :=
    IsContinuousAffine.sum Finset.univ _ fun i _ ↦
      (IsContinuousAffine.sum Finset.univ _ fun j _ ↦
        (hquadMat i j).mul_const (chance.alphaU iu j)).const_mul (chance.alphaU iu i)
  have hlinMu : IsContinuousAffine (fun z : DecisionVec N nx nu np ↦
      ∑ i : Fin nu, chance.alphaU iu i * ((unpackPolicy z).feedforward k +
        linBilinear (· *ᵥ ·) (polHat.gain k) (pyrHat.stageMean k)
          ((unpackPolicy z).gain k) ((unpackPyramid z).stageMean k)) i) :=
    IsContinuousAffine.sum Finset.univ _ fun i _ ↦
      ((isContinuousAffine_feedforward k i).add
        (isContinuousAffine_linMulVec _ _ _ _
          (isContinuousAffine_gain k) (isContinuousAffine_stageMean k) i)).const_mul
        (chance.alphaU iu i)
  have hcomb : (fun z : DecisionVec N nx nu np ↦
      inputChanceConLin chance polHat pyrHat (unpackPolicy z) (unpackPyramid z) iu k) = fun z ↦
      ((1 / (2 * √(inputChanceRefVar chance polHat pyrHat iu k)) *
        (∑ i : Fin nu, chance.alphaU iu i * ∑ j : Fin nu,
          linTrilinear (fun X Y Z ↦ X * Y * Z)
            (polHat.gain k) (pyrHat.stageCov k) (polHat.gain k)ᵀ
            ((unpackPolicy z).gain k) ((unpackPyramid z).stageCov k)
            ((unpackPolicy z).gain k)ᵀ i j * chance.alphaU iu j) +
        √(inputChanceRefVar chance polHat pyrHat iu k) / 2) *
        ChanceConstrained.cantelliReliabilityIndex (chance.deltaU iu) +
      (∑ i : Fin nu, chance.alphaU iu i * ((unpackPolicy z).feedforward k +
        linBilinear (· *ᵥ ·) (polHat.gain k) (pyrHat.stageMean k)
          ((unpackPolicy z).gain k) ((unpackPyramid z).stageMean k)) i)) -
      chance.betaU iu := by
    ext z; simp only [inputChanceConLin_def, dotProduct, Matrix.mulVec]; ring
  rw [hcomb]
  exact (((hquad.const_mul _).add (IsContinuousAffine.const _)).mul_const _).add hlinMu |>.sub
    (IsContinuousAffine.const _)

/-- Smooth convexified objective `convexCost` is convex on `DecisionVec` whenever
`Q.PosSemidef`, `R.PosSemidef` (in particular `R.PosDef`), and `0 ≤ ΔR`. -/
theorem convexOn_convexCost {N nx nu np : ℕ} (cost : QuadraticStageCost nx nu)
    (hQ : cost.stateWeight.PosSemidef) (hR : cost.controlWeight.PosSemidef)
    {ΔR : ℝ} (hΔ : 0 ≤ ΔR)
    (polHat : AffineFeedbackPolicy N nx nu) (pyrHat : MomentPyramid N nx np) :
    ConvexOn ℝ Set.univ (fun z : DecisionVec N nx nu np ↦
      convexCost cost ΔR polHat pyrHat (unpackPolicy z) (unpackPyramid z)) := by
  simp only [convexCost_def]
  refine convexOn_finset_sum Finset.univ _ fun k _ ↦ ?_
  have h1 : ConvexOn ℝ Set.univ (fun z : DecisionVec N nx nu np ↦
      (unpackPyramid z).stageMean k ⬝ᵥ
        (cost.stateWeight *ᵥ (unpackPyramid z).stageMean k)) :=
    IsContinuousAffine.quadForm_convexOn hQ _ (isContinuousAffine_stageMean k)
  have huAff : ∀ i, IsContinuousAffine (fun z : DecisionVec N nx nu np ↦
      ((unpackPolicy z).feedforward k + linBilinear (· *ᵥ ·)
        (polHat.gain k) (pyrHat.stageMean k)
        ((unpackPolicy z).gain k) ((unpackPyramid z).stageMean k)) i) := fun i ↦
    (isContinuousAffine_feedforward k i).add
      (isContinuousAffine_linMulVec _ _ _ _
        (isContinuousAffine_gain k) (isContinuousAffine_stageMean k) i)
  have h2 : ConvexOn ℝ Set.univ (fun z : DecisionVec N nx nu np ↦
      ((unpackPolicy z).feedforward k + linBilinear (· *ᵥ ·)
        (polHat.gain k) (pyrHat.stageMean k)
        ((unpackPolicy z).gain k) ((unpackPyramid z).stageMean k)) ⬝ᵥ
      (cost.controlWeight *ᵥ ((unpackPolicy z).feedforward k + linBilinear (· *ᵥ ·)
        (polHat.gain k) (pyrHat.stageMean k)
        ((unpackPolicy z).gain k) ((unpackPyramid z).stageMean k)))) :=
    IsContinuousAffine.quadForm_convexOn hR _ huAff
  have h3 : IsContinuousAffine (fun z : DecisionVec N nx nu np ↦
      ((unpackPyramid z).stageCov k * cost.stateWeight).trace) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact IsContinuousAffine.sum Finset.univ _ fun i _ ↦
      IsContinuousAffine.sum Finset.univ _ fun j _ ↦
        (isContinuousAffine_stageCov k i j).mul_const (cost.stateWeight j i)
  have h4 : IsContinuousAffine (fun z : DecisionVec N nx nu np ↦
      (linTrilinear (fun X Y Z ↦ X * Y * Z)
        (polHat.gain k) (pyrHat.stageCov k) (polHat.gain k)ᵀ
        ((unpackPolicy z).gain k) ((unpackPyramid z).stageCov k)
        ((unpackPolicy z).gain k)ᵀ * cost.controlWeight).trace) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine IsContinuousAffine.sum Finset.univ _ fun i _ ↦
      IsContinuousAffine.sum Finset.univ _ fun j _ ↦ ?_
    have hij : IsContinuousAffine (fun z : DecisionVec N nx nu np ↦
        linTrilinear (fun X Y Z ↦ X * Y * Z)
          (polHat.gain k) (pyrHat.stageCov k) (polHat.gain k)ᵀ
          ((unpackPolicy z).gain k) ((unpackPyramid z).stageCov k)
          ((unpackPolicy z).gain k)ᵀ i j) := by
      simp_rw [linTrilinear_matrix_mul_apply]
      exact IsContinuousAffine.sum Finset.univ _ fun r _ ↦
        IsContinuousAffine.sum Finset.univ _ fun s _ ↦
          IsContinuousAffine.linTrilinear_mul
            (polHat.gain k i r) (pyrHat.stageCov k r s) ((polHat.gain k)ᵀ s j)
            (isContinuousAffine_gain k i r) (isContinuousAffine_stageCov k r s)
            (isContinuousAffine_gain k j s)
    exact hij.mul_const (cost.controlWeight j i)
  have h5 : ConvexOn ℝ Set.univ (fun z : DecisionVec N nx nu np ↦
      stageProxPenaltySq ΔR polHat (unpackPolicy z) k) := by
    have hsq : ∀ (g : DecisionVec N nx nu np → ℝ), IsContinuousAffine g →
        ConvexOn ℝ Set.univ (fun z ↦ (g z) ^ 2) := fun g hg ↦ by
      have heq : (fun z : DecisionVec N nx nu np ↦ (g z) ^ 2) =
          fun z ↦ (fun _ : Fin 1 ↦ g z) ⬝ᵥ
            ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (fun _ : Fin 1 ↦ g z)) := by
        ext z; simp [sq, dotProduct]
      rw [heq]
      exact IsContinuousAffine.quadForm_convexOn (Matrix.PosSemidef.one (n := Fin 1) (R := ℝ))
        _ (fun _ ↦ hg)
    simp only [stageProxPenaltySq_def]
    refine ConvexOn.smul hΔ ?_
    refine (convexOn_finset_sum Finset.univ _ fun i _ ↦ ?_).add
      (convexOn_finset_sum Finset.univ _ fun i _ ↦
        convexOn_finset_sum Finset.univ _ fun j _ ↦ ?_)
    · exact hsq _ ((isContinuousAffine_feedforward k i).sub (IsContinuousAffine.const _))
    · exact hsq _ ((isContinuousAffine_gain k i j).sub (IsContinuousAffine.const _))
  exact (((h1.add h2).add h3.convexOn).add h4.convexOn).add h5

/-- First-order agreement between `stateChanceConLin` and `stateChanceCon` at `packDecision
polHat pyrHat` when `0 < stateChanceRefVar chance pyrHat ix k`. -/
theorem firstOrderAgree_stateChanceConLin {N nx nu np Nx Nu : ℕ}
    (chance : LinearChanceConstraints nx nu Nx Nu)
    (polHat : AffineFeedbackPolicy N nx nu) (pyrHat : MomentPyramid N nx np)
    (ix : Fin Nx) (k : Fin N) (hlam : 0 < stateChanceRefVar chance pyrHat ix k) :
    FirstOrderAgree
      (fun z : DecisionVec N nx nu np ↦
        stateChanceConLin chance pyrHat (unpackPyramid z) ix k)
      (fun z : DecisionVec N nx nu np ↦
        stateChanceCon chance (unpackPyramid z) ix k)
      (packDecision polHat pyrHat) := by
  set z₀ := packDecision polHat pyrHat
  have hquad : FirstOrderAgree
      (fun z : DecisionVec N nx nu np ↦
        chance.alphaX ix ⬝ᵥ ((unpackPyramid z).stageCov k *ᵥ chance.alphaX ix))
      (fun z : DecisionVec N nx nu np ↦
        chance.alphaX ix ⬝ᵥ ((unpackPyramid z).stageCov k *ᵥ chance.alphaX ix)) z₀ := by
    simp only [dotProduct, Matrix.mulVec]
    exact FirstOrderAgree.sum Finset.univ _ _ fun i _ ↦
      (FirstOrderAgree.sum Finset.univ _ _ fun j _ ↦
        (FirstOrderAgree.of_isContinuousAffine
          (isContinuousAffine_stageCov k i j)).mul_const _).const_mul _
  have hsqrt : FirstOrderAgree
      (fun z : DecisionVec N nx nu np ↦
        √(stateChanceRefVar chance pyrHat ix k) / 2 +
          1 / (2 * √(stateChanceRefVar chance pyrHat ix k)) *
            (chance.alphaX ix ⬝ᵥ ((unpackPyramid z).stageCov k *ᵥ chance.alphaX ix)))
      (fun z : DecisionVec N nx nu np ↦
        √(chance.alphaX ix ⬝ᵥ ((unpackPyramid z).stageCov k *ᵥ chance.alphaX ix))) z₀ := by
    have hval : (chance.alphaX ix ⬝ᵥ ((unpackPyramid z₀).stageCov k *ᵥ chance.alphaX ix)) =
        stateChanceRefVar chance pyrHat ix k := by
      simp [z₀, stateChanceRefVar_def]
    simpa [hval] using FirstOrderAgree.sqrtLin hquad (by simpa [hval] using hlam)
  have hmean : FirstOrderAgree
      (fun z : DecisionVec N nx nu np ↦ chance.alphaX ix ⬝ᵥ (unpackPyramid z).stageMean k)
      (fun z : DecisionVec N nx nu np ↦ chance.alphaX ix ⬝ᵥ (unpackPyramid z).stageMean k) z₀ := by
    simp only [dotProduct]
    exact FirstOrderAgree.sum Finset.univ _ _ fun i _ ↦
      (FirstOrderAgree.of_isContinuousAffine (isContinuousAffine_stageMean k i)).const_mul _
  have hrhs : (fun z : DecisionVec N nx nu np ↦
      chance.alphaX ix ⬝ᵥ (unpackPyramid z).stageMean k +
        √(chance.alphaX ix ⬝ᵥ ((unpackPyramid z).stageCov k *ᵥ chance.alphaX ix)) *
          ChanceConstrained.cantelliReliabilityIndex (chance.deltaX ix) - chance.betaX ix) =
      fun z ↦ √(chance.alphaX ix ⬝ᵥ ((unpackPyramid z).stageCov k *ᵥ chance.alphaX ix)) *
        ChanceConstrained.cantelliReliabilityIndex (chance.deltaX ix) +
        chance.alphaX ix ⬝ᵥ (unpackPyramid z).stageMean k - chance.betaX ix := by
    ext z; ring
  simp only [stateChanceConLin_def, stateChanceCon_def]
  rw [hrhs]
  exact ((hsqrt.mul_const _).add hmean).sub (FirstOrderAgree.const _)

/-- First-order agreement between `inputChanceConLin` and `inputChanceCon` at `packDecision
polHat pyrHat` when `0 < inputChanceRefVar chance polHat pyrHat iu k`. -/
theorem firstOrderAgree_inputChanceConLin {N nx nu np Nx Nu : ℕ}
    (chance : LinearChanceConstraints nx nu Nx Nu)
    (polHat : AffineFeedbackPolicy N nx nu) (pyrHat : MomentPyramid N nx np)
    (iu : Fin Nu) (k : Fin N) (hlam : 0 < inputChanceRefVar chance polHat pyrHat iu k) :
    FirstOrderAgree
      (fun z : DecisionVec N nx nu np ↦
        inputChanceConLin chance polHat pyrHat (unpackPolicy z) (unpackPyramid z) iu k)
      (fun z : DecisionVec N nx nu np ↦
        inputChanceCon chance (unpackPolicy z) (unpackPyramid z) iu k)
      (packDecision polHat pyrHat) := by
  set z₀ := packDecision polHat pyrHat
  have hL : ∀ a b, FirstOrderAgree
      (fun z ↦ (unpackPolicy z).gain k a b) (fun z ↦ (unpackPolicy z).gain k a b) z₀ :=
    fun a b ↦ FirstOrderAgree.of_isContinuousAffine (isContinuousAffine_gain k a b)
  have hv : ∀ a, FirstOrderAgree
      (fun z ↦ (unpackPolicy z).feedforward k a)
      (fun z ↦ (unpackPolicy z).feedforward k a) z₀ :=
    fun a ↦ FirstOrderAgree.of_isContinuousAffine (isContinuousAffine_feedforward k a)
  have hm : ∀ a, FirstOrderAgree
      (fun z ↦ (unpackPyramid z).stageMean k a)
      (fun z ↦ (unpackPyramid z).stageMean k a) z₀ :=
    fun a ↦ FirstOrderAgree.of_isContinuousAffine (isContinuousAffine_stageMean k a)
  have hs : ∀ a b, FirstOrderAgree
      (fun z ↦ (unpackPyramid z).stageCov k a b)
      (fun z ↦ (unpackPyramid z).stageCov k a b) z₀ :=
    fun a b ↦ FirstOrderAgree.of_isContinuousAffine (isContinuousAffine_stageCov k a b)
  have hL0 : (unpackPolicy z₀).gain k = polHat.gain k := by simp [z₀]
  have hm0 : (unpackPyramid z₀).stageMean k = pyrHat.stageMean k := by simp [z₀]
  have hs0 : (unpackPyramid z₀).stageCov k = pyrHat.stageCov k := by simp [z₀]
  have hquad : FirstOrderAgree
      (fun z : DecisionVec N nx nu np ↦
        chance.alphaU iu ⬝ᵥ (linTrilinear (fun X Y Z ↦ X * Y * Z)
          (polHat.gain k) (pyrHat.stageCov k) (polHat.gain k)ᵀ
          ((unpackPolicy z).gain k) ((unpackPyramid z).stageCov k)
          ((unpackPolicy z).gain k)ᵀ *ᵥ chance.alphaU iu))
      (fun z : DecisionVec N nx nu np ↦
        chance.alphaU iu ⬝ᵥ (((unpackPolicy z).gain k * (unpackPyramid z).stageCov k *
          ((unpackPolicy z).gain k)ᵀ) *ᵥ chance.alphaU iu)) z₀ := by
    simp only [dotProduct, Matrix.mulVec]
    refine FirstOrderAgree.sum Finset.univ _ _ fun i _ ↦
      (FirstOrderAgree.sum Finset.univ _ _ fun j _ ↦ ?_).const_mul _
    have hLHS : (fun z : DecisionVec N nx nu np ↦
        linTrilinear (fun X Y Z ↦ X * Y * Z)
          (polHat.gain k) (pyrHat.stageCov k) (polHat.gain k)ᵀ
          ((unpackPolicy z).gain k) ((unpackPyramid z).stageCov k)
          ((unpackPolicy z).gain k)ᵀ i j * chance.alphaU iu j) = fun z ↦
        (∑ a : Fin nx, ∑ b : Fin nx, linTrilinear (fun x y z ↦ x * y * z)
          (polHat.gain k i a) (pyrHat.stageCov k a b) (polHat.gain k j b)
          ((unpackPolicy z).gain k i a) ((unpackPyramid z).stageCov k a b)
          ((unpackPolicy z).gain k j b)) * chance.alphaU iu j := by
      ext z
      rw [linTrilinear_matrix_mul_apply (polHat.gain k) ((unpackPolicy z).gain k)
        (pyrHat.stageCov k) ((unpackPyramid z).stageCov k) (polHat.gain k)ᵀ
        ((unpackPolicy z).gain k)ᵀ i j]
      rfl
    have hRHS : (fun z : DecisionVec N nx nu np ↦
        ((unpackPolicy z).gain k * (unpackPyramid z).stageCov k *
          ((unpackPolicy z).gain k)ᵀ) i j * chance.alphaU iu j) = fun z ↦
        (∑ a : Fin nx, ∑ b : Fin nx,
          (unpackPolicy z).gain k i a * (unpackPyramid z).stageCov k a b *
            (unpackPolicy z).gain k j b) * chance.alphaU iu j := by
      ext z; simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hLHS, hRHS, ← hL0, ← hs0]
    exact (FirstOrderAgree.sum Finset.univ _ _ fun a _ ↦
      FirstOrderAgree.sum Finset.univ _ _ fun b _ ↦
        FirstOrderAgree.linTrilinear_mul (hL i a) (hs a b) (hL j b)).mul_const _
  have hsqrt : FirstOrderAgree
      (fun z : DecisionVec N nx nu np ↦
        √(inputChanceRefVar chance polHat pyrHat iu k) / 2 +
          1 / (2 * √(inputChanceRefVar chance polHat pyrHat iu k)) *
            (chance.alphaU iu ⬝ᵥ (linTrilinear (fun X Y Z ↦ X * Y * Z)
              (polHat.gain k) (pyrHat.stageCov k) (polHat.gain k)ᵀ
              ((unpackPolicy z).gain k) ((unpackPyramid z).stageCov k)
              ((unpackPolicy z).gain k)ᵀ *ᵥ chance.alphaU iu)))
      (fun z : DecisionVec N nx nu np ↦
        √(chance.alphaU iu ⬝ᵥ (((unpackPolicy z).gain k * (unpackPyramid z).stageCov k *
          ((unpackPolicy z).gain k)ᵀ) *ᵥ chance.alphaU iu))) z₀ := by
    have hval : (chance.alphaU iu ⬝ᵥ (((unpackPolicy z₀).gain k *
        (unpackPyramid z₀).stageCov k * ((unpackPolicy z₀).gain k)ᵀ) *ᵥ chance.alphaU iu)) =
        inputChanceRefVar chance polHat pyrHat iu k := by
      simp [z₀, inputChanceRefVar_def]
    simpa [hval] using FirstOrderAgree.sqrtLin hquad (by simpa [hval] using hlam)
  have hu : FirstOrderAgree
      (fun z : DecisionVec N nx nu np ↦
        chance.alphaU iu ⬝ᵥ ((unpackPolicy z).feedforward k +
          linBilinear (· *ᵥ ·) (polHat.gain k) (pyrHat.stageMean k)
            ((unpackPolicy z).gain k) ((unpackPyramid z).stageMean k)))
      (fun z : DecisionVec N nx nu np ↦
        chance.alphaU iu ⬝ᵥ ((unpackPolicy z).feedforward k +
          (unpackPolicy z).gain k *ᵥ (unpackPyramid z).stageMean k)) z₀ := by
    simp only [dotProduct, Pi.add_apply]
    refine FirstOrderAgree.sum Finset.univ _ _ fun i _ ↦ ((hv i).add ?_).const_mul _
    rw [← hL0, ← hm0]
    exact firstOrderAgree_linMulVec z₀ _ _ _ _ hL hm i
  have hrhs : (fun z : DecisionVec N nx nu np ↦
      chance.alphaU iu ⬝ᵥ ((unpackPolicy z).feedforward k +
        (unpackPolicy z).gain k *ᵥ (unpackPyramid z).stageMean k) +
        √(chance.alphaU iu ⬝ᵥ (((unpackPolicy z).gain k * (unpackPyramid z).stageCov k *
          ((unpackPolicy z).gain k)ᵀ) *ᵥ chance.alphaU iu)) *
          ChanceConstrained.cantelliReliabilityIndex (chance.deltaU iu) - chance.betaU iu) =
      fun z ↦ √(chance.alphaU iu ⬝ᵥ (((unpackPolicy z).gain k * (unpackPyramid z).stageCov k *
        ((unpackPolicy z).gain k)ᵀ) *ᵥ chance.alphaU iu)) *
        ChanceConstrained.cantelliReliabilityIndex (chance.deltaU iu) +
        chance.alphaU iu ⬝ᵥ ((unpackPolicy z).feedforward k +
          (unpackPolicy z).gain k *ᵥ (unpackPyramid z).stageMean k) - chance.betaU iu := by
    ext z; ring
  simp only [inputChanceConLin_def, inputChanceCon_def]
  rw [hrhs]
  exact ((hsqrt.mul_const _).add hu).sub (FirstOrderAgree.const _)

/-- First-order agreement between `convexCost` and `deterministicCost` at
`packDecision polHat pyrHat` for any proximal weight `ΔR : ℝ`. -/
theorem firstOrderAgree_convexCost {N nx nu np : ℕ} (cost : QuadraticStageCost nx nu)
    (ΔR : ℝ) (polHat : AffineFeedbackPolicy N nx nu) (pyrHat : MomentPyramid N nx np) :
    FirstOrderAgree
      (fun z : DecisionVec N nx nu np ↦
        convexCost cost ΔR polHat pyrHat (unpackPolicy z) (unpackPyramid z))
      (fun z : DecisionVec N nx nu np ↦
        deterministicCost cost (unpackPolicy z) (unpackPyramid z))
      (packDecision polHat pyrHat) := by
  set z₀ := packDecision polHat pyrHat
  have hL : ∀ k a b, FirstOrderAgree
      (fun z ↦ (unpackPolicy z).gain k a b) (fun z ↦ (unpackPolicy z).gain k a b) z₀ :=
    fun k a b ↦ FirstOrderAgree.of_isContinuousAffine (isContinuousAffine_gain k a b)
  have hv : ∀ k a, FirstOrderAgree
      (fun z ↦ (unpackPolicy z).feedforward k a)
      (fun z ↦ (unpackPolicy z).feedforward k a) z₀ :=
    fun k a ↦ FirstOrderAgree.of_isContinuousAffine (isContinuousAffine_feedforward k a)
  have hm : ∀ k a, FirstOrderAgree
      (fun z ↦ (unpackPyramid z).stageMean k a)
      (fun z ↦ (unpackPyramid z).stageMean k a) z₀ :=
    fun k a ↦ FirstOrderAgree.of_isContinuousAffine (isContinuousAffine_stageMean k a)
  have hs : ∀ k a b, FirstOrderAgree
      (fun z ↦ (unpackPyramid z).stageCov k a b)
      (fun z ↦ (unpackPyramid z).stageCov k a b) z₀ :=
    fun k a b ↦ FirstOrderAgree.of_isContinuousAffine (isContinuousAffine_stageCov k a b)
  simp only [convexCost_def, deterministicCost_def]
  refine FirstOrderAgree.sum Finset.univ _ _ fun k _ ↦ ?_
  have hL0 : (unpackPolicy z₀).gain k = polHat.gain k := by simp [z₀]
  have hm0 : (unpackPyramid z₀).stageMean k = pyrHat.stageMean k := by simp [z₀]
  have hs0 : (unpackPyramid z₀).stageCov k = pyrHat.stageCov k := by simp [z₀]
  have h1 : FirstOrderAgree
      (fun z : DecisionVec N nx nu np ↦
        (unpackPyramid z).stageMean k ⬝ᵥ
          (cost.stateWeight *ᵥ (unpackPyramid z).stageMean k))
      (fun z : DecisionVec N nx nu np ↦
        (unpackPyramid z).stageMean k ⬝ᵥ
          (cost.stateWeight *ᵥ (unpackPyramid z).stageMean k)) z₀ := by
    simp only [dotProduct, Matrix.mulVec]
    exact FirstOrderAgree.sum Finset.univ _ _ fun i _ ↦
      (hm k i).mul (FirstOrderAgree.sum Finset.univ _ _ fun j _ ↦
        (hm k j).const_mul _)
  have hu : ∀ i, FirstOrderAgree
      (fun z : DecisionVec N nx nu np ↦
        ((unpackPolicy z).feedforward k + linBilinear (· *ᵥ ·)
          (polHat.gain k) (pyrHat.stageMean k)
          ((unpackPolicy z).gain k) ((unpackPyramid z).stageMean k)) i)
      (fun z : DecisionVec N nx nu np ↦
        ((unpackPolicy z).feedforward k +
          (unpackPolicy z).gain k *ᵥ (unpackPyramid z).stageMean k) i) z₀ := fun i ↦ by
    simp only [Pi.add_apply]
    rw [← hL0, ← hm0]
    exact (hv k i).add (firstOrderAgree_linMulVec z₀ _ _ _ _ (hL k) (hm k) i)
  have h2 : FirstOrderAgree
      (fun z : DecisionVec N nx nu np ↦
        ((unpackPolicy z).feedforward k + linBilinear (· *ᵥ ·)
          (polHat.gain k) (pyrHat.stageMean k)
          ((unpackPolicy z).gain k) ((unpackPyramid z).stageMean k)) ⬝ᵥ
        (cost.controlWeight *ᵥ ((unpackPolicy z).feedforward k + linBilinear (· *ᵥ ·)
          (polHat.gain k) (pyrHat.stageMean k)
          ((unpackPolicy z).gain k) ((unpackPyramid z).stageMean k))))
      (fun z : DecisionVec N nx nu np ↦
        ((unpackPolicy z).feedforward k +
          (unpackPolicy z).gain k *ᵥ (unpackPyramid z).stageMean k) ⬝ᵥ
        (cost.controlWeight *ᵥ ((unpackPolicy z).feedforward k +
          (unpackPolicy z).gain k *ᵥ (unpackPyramid z).stageMean k))) z₀ := by
    simp only [dotProduct, Matrix.mulVec]
    exact FirstOrderAgree.sum Finset.univ _ _ fun i _ ↦
      (hu i).mul (FirstOrderAgree.sum Finset.univ _ _ fun j _ ↦
        (hu j).const_mul _)
  have h3 : FirstOrderAgree
      (fun z : DecisionVec N nx nu np ↦
        ((unpackPyramid z).stageCov k * cost.stateWeight).trace)
      (fun z : DecisionVec N nx nu np ↦
        ((unpackPyramid z).stageCov k * cost.stateWeight).trace) z₀ := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact FirstOrderAgree.sum Finset.univ _ _ fun i _ ↦
      FirstOrderAgree.sum Finset.univ _ _ fun j _ ↦
        (hs k i j).mul (FirstOrderAgree.const _)
  have h4 : FirstOrderAgree
      (fun z : DecisionVec N nx nu np ↦
        (linTrilinear (fun X Y Z ↦ X * Y * Z)
          (polHat.gain k) (pyrHat.stageCov k) (polHat.gain k)ᵀ
          ((unpackPolicy z).gain k) ((unpackPyramid z).stageCov k)
          ((unpackPolicy z).gain k)ᵀ * cost.controlWeight).trace)
      (fun z : DecisionVec N nx nu np ↦
        ((unpackPolicy z).gain k * (unpackPyramid z).stageCov k *
          ((unpackPolicy z).gain k)ᵀ * cost.controlWeight).trace) z₀ := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine FirstOrderAgree.sum Finset.univ _ _ fun i _ ↦
      FirstOrderAgree.sum Finset.univ _ _ fun j _ ↦ ?_
    have hLHS : (fun z : DecisionVec N nx nu np ↦
        linTrilinear (fun X Y Z ↦ X * Y * Z)
          (polHat.gain k) (pyrHat.stageCov k) (polHat.gain k)ᵀ
          ((unpackPolicy z).gain k) ((unpackPyramid z).stageCov k)
          ((unpackPolicy z).gain k)ᵀ i j * cost.controlWeight j i) = fun z ↦
        (∑ a : Fin nx, ∑ b : Fin nx, linTrilinear (fun x y z ↦ x * y * z)
          ((unpackPolicy z₀).gain k i a) ((unpackPyramid z₀).stageCov k a b)
          ((unpackPolicy z₀).gain k j b)
          ((unpackPolicy z).gain k i a) ((unpackPyramid z).stageCov k a b)
          ((unpackPolicy z).gain k j b)) * cost.controlWeight j i := by
      ext z
      rw [hL0, hs0, linTrilinear_matrix_mul_apply (polHat.gain k) ((unpackPolicy z).gain k)
        (pyrHat.stageCov k) ((unpackPyramid z).stageCov k) (polHat.gain k)ᵀ
        ((unpackPolicy z).gain k)ᵀ i j]
      rfl
    have hRHS : (fun z : DecisionVec N nx nu np ↦
        (∑ j_1 : Fin nx, (∑ i_1 : Fin nx,
          (unpackPolicy z).gain k i i_1 * (unpackPyramid z).stageCov k i_1 j_1) *
            ((unpackPolicy z).gain k)ᵀ j_1 j) * cost.controlWeight j i) = fun z ↦
        (∑ a : Fin nx, ∑ b : Fin nx,
          (unpackPolicy z).gain k i a * (unpackPyramid z).stageCov k a b *
            (unpackPolicy z).gain k j b) * cost.controlWeight j i := by
      ext z; simp only [Matrix.transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    rw [hLHS, hRHS]
    exact (FirstOrderAgree.sum Finset.univ _ _ fun a _ ↦
      FirstOrderAgree.sum Finset.univ _ _ fun b _ ↦
        FirstOrderAgree.linTrilinear_mul (hL k i a) (hs k a b) (hL k j b)).mul_const
      (cost.controlWeight j i)
  have h5 : FirstOrderAgree
      (fun z : DecisionVec N nx nu np ↦ stageProxPenaltySq ΔR polHat (unpackPolicy z) k)
      (fun _ ↦ (0 : ℝ)) z₀ := by
    rw [funext fun z ↦ stageProxPenaltySq_def ΔR polHat (unpackPolicy z) k]
    have hzero : (fun z : DecisionVec N nx nu np ↦
        ΔR * ((∑ i : Fin nu, (0 : ℝ)) + ∑ i : Fin nu, ∑ j : Fin nx, (0 : ℝ))) =
        fun _ ↦ (0 : ℝ) := by
      ext z; simp
    rw [← hzero]
    refine ((FirstOrderAgree.sum Finset.univ _ _ fun i _ ↦ ?_).add
      (FirstOrderAgree.sum Finset.univ _ _ fun i _ ↦
        FirstOrderAgree.sum Finset.univ _ _ fun j _ ↦ ?_)).const_mul ΔR
    · have hsub : (fun z : DecisionVec N nx nu np ↦
          ((unpackPolicy z).feedforward k i - polHat.feedforward k i) ^ 2) =
          fun z ↦ ((unpackPolicy z).feedforward k i - (unpackPolicy z₀).feedforward k i) ^ 2 := by
        ext z; simp [z₀]
      rw [hsub]
      exact FirstOrderAgree.sq_sub_const (hv k i).1
    · have hsub : (fun z : DecisionVec N nx nu np ↦
          ((unpackPolicy z).gain k i j - polHat.gain k i j) ^ 2) =
          fun z ↦ ((unpackPolicy z).gain k i j - (unpackPolicy z₀).gain k i j) ^ 2 := by
        ext z; simp [z₀]
      rw [hsub]
      exact FirstOrderAgree.sq_sub_const (hL k i j).1
  simpa only [add_zero] using (((h1.add h2).add h3).add h4).add h5

/-- `convexCost` is everywhere Fréchet differentiable on `DecisionVec N nx nu np` for any
reference `(polHat, pyrHat)` and proximal weight `ΔR : ℝ`. -/
theorem differentiableAt_convexCost {N nx nu np : ℕ} (cost : QuadraticStageCost nx nu)
    (ΔR : ℝ) (polHat : AffineFeedbackPolicy N nx nu) (pyrHat : MomentPyramid N nx np)
    (z : DecisionVec N nx nu np) :
    DifferentiableAt ℝ
      (fun y : DecisionVec N nx nu np ↦
        convexCost cost ΔR polHat pyrHat (unpackPolicy y) (unpackPyramid y)) z := by
  have hL : ∀ k a b, DifferentiableAt ℝ (fun y : DecisionVec N nx nu np ↦
      (unpackPolicy y).gain k a b) z := fun k a b ↦
    (isContinuousAffine_gain k a b).differentiableAt z
  have hv : ∀ k a, DifferentiableAt ℝ (fun y : DecisionVec N nx nu np ↦
      (unpackPolicy y).feedforward k a) z := fun k a ↦
    (isContinuousAffine_feedforward k a).differentiableAt z
  have hm : ∀ k a, DifferentiableAt ℝ (fun y : DecisionVec N nx nu np ↦
      (unpackPyramid y).stageMean k a) z := fun k a ↦
    (isContinuousAffine_stageMean k a).differentiableAt z
  have hs : ∀ k a b, DifferentiableAt ℝ (fun y : DecisionVec N nx nu np ↦
      (unpackPyramid y).stageCov k a b) z := fun k a b ↦
    (isContinuousAffine_stageCov k a b).differentiableAt z
  simp only [convexCost_def]
  refine DifferentiableAt.fun_sum fun k _ ↦ ?_
  have h1 : DifferentiableAt ℝ (fun y : DecisionVec N nx nu np ↦
      (unpackPyramid y).stageMean k ⬝ᵥ (cost.stateWeight *ᵥ (unpackPyramid y).stageMean k)) z := by
    simp only [dotProduct, Matrix.mulVec]
    exact DifferentiableAt.fun_sum fun i _ ↦ (hm k i).mul
      (DifferentiableAt.fun_sum fun j _ ↦ (hm k j).const_mul _)
  have huAff : ∀ i, IsContinuousAffine (fun y : DecisionVec N nx nu np ↦
      ((unpackPolicy y).feedforward k + linBilinear (· *ᵥ ·)
        (polHat.gain k) (pyrHat.stageMean k)
        ((unpackPolicy y).gain k) ((unpackPyramid y).stageMean k)) i) := fun i ↦
    (isContinuousAffine_feedforward k i).add
      (isContinuousAffine_linMulVec _ _ _ _ (isContinuousAffine_gain k)
        (isContinuousAffine_stageMean k) i)
  have hu : ∀ i, DifferentiableAt ℝ (fun y : DecisionVec N nx nu np ↦
      ((unpackPolicy y).feedforward k + linBilinear (· *ᵥ ·)
        (polHat.gain k) (pyrHat.stageMean k)
        ((unpackPolicy y).gain k) ((unpackPyramid y).stageMean k)) i) z := fun i ↦
    (huAff i).differentiableAt z
  have h2 : DifferentiableAt ℝ (fun y : DecisionVec N nx nu np ↦
      ((unpackPolicy y).feedforward k + linBilinear (· *ᵥ ·)
        (polHat.gain k) (pyrHat.stageMean k)
        ((unpackPolicy y).gain k) ((unpackPyramid y).stageMean k)) ⬝ᵥ
      (cost.controlWeight *ᵥ ((unpackPolicy y).feedforward k + linBilinear (· *ᵥ ·)
        (polHat.gain k) (pyrHat.stageMean k)
        ((unpackPolicy y).gain k) ((unpackPyramid y).stageMean k)))) z := by
    simp only [dotProduct, Matrix.mulVec]
    exact DifferentiableAt.fun_sum fun i _ ↦ (hu i).mul
      (DifferentiableAt.fun_sum fun j _ ↦ (hu j).const_mul _)
  have h3 : DifferentiableAt ℝ (fun y : DecisionVec N nx nu np ↦
      ((unpackPyramid y).stageCov k * cost.stateWeight).trace) z := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact DifferentiableAt.fun_sum fun i _ ↦
      DifferentiableAt.fun_sum fun j _ ↦ (hs k i j).mul_const _
  have h4 : DifferentiableAt ℝ (fun y : DecisionVec N nx nu np ↦
      (linTrilinear (fun X Y Z ↦ X * Y * Z)
        (polHat.gain k) (pyrHat.stageCov k) (polHat.gain k)ᵀ
        ((unpackPolicy y).gain k) ((unpackPyramid y).stageCov k)
        ((unpackPolicy y).gain k)ᵀ * cost.controlWeight).trace) z := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦ ?_
    have hij : IsContinuousAffine (fun y : DecisionVec N nx nu np ↦
        linTrilinear (fun X Y Z ↦ X * Y * Z)
          (polHat.gain k) (pyrHat.stageCov k) (polHat.gain k)ᵀ
          ((unpackPolicy y).gain k) ((unpackPyramid y).stageCov k)
          ((unpackPolicy y).gain k)ᵀ i j) := by
      simp_rw [linTrilinear_matrix_mul_apply]
      exact IsContinuousAffine.sum Finset.univ _ fun r _ ↦
        IsContinuousAffine.sum Finset.univ _ fun s _ ↦
          IsContinuousAffine.linTrilinear_mul
            (polHat.gain k i r) (pyrHat.stageCov k r s) ((polHat.gain k)ᵀ s j)
            (isContinuousAffine_gain k i r) (isContinuousAffine_stageCov k r s)
            (isContinuousAffine_gain k j s)
    exact (hij.mul_const (cost.controlWeight j i)).differentiableAt z
  have h5 : DifferentiableAt ℝ (fun y : DecisionVec N nx nu np ↦
      stageProxPenaltySq ΔR polHat (unpackPolicy y) k) z := by
    rw [funext fun y ↦ stageProxPenaltySq_def ΔR polHat (unpackPolicy y) k]
    refine DifferentiableAt.const_mul ?_ ΔR
    refine (DifferentiableAt.fun_sum fun i _ ↦
      (((hv k i).sub_const _).pow 2)).add
      (DifferentiableAt.fun_sum fun i _ ↦
        DifferentiableAt.fun_sum fun j _ ↦ (((hL k i j).sub_const _).pow 2))
  exact (((h1.add h2).add h3).add h4).add h5

end ChanceAndObjectiveProperties

end Papers.arxiv_2303_10293
