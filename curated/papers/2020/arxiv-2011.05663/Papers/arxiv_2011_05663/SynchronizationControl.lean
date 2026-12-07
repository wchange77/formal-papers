module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanqiang Zhou, Dewei Li, Furong Gao,
   "Optimal Synchronization Control for Heterogeneous Multi-Agent Systems: Online Adaptive
   Learning Solutions", arXiv:2011.05663 (v1), https://arxiv.org/abs/2011.05663. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_05663.Defs
public import Papers.arxiv_2011_05663.GraphLaplacian

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Output Regulator Equations, Compensator Stability, and Synchronization Control

This module proves existence and uniqueness of solutions to the output regulator equations,
Hurwitz stability of the augmented closed-loop dynamics, exponential convergence of forced Hurwitz
linear differential equations, and asymptotic output synchronization for heterogeneous
leader-follower multi-agent systems under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2011_05663.regulatorSolution_unique_of_assumption4`: uniqueness of output
  regulator matrix pairs `(Π_i, Γ_i)` under the Rosenbrock full-column-rank condition.
- `Papers.arxiv_2011_05663.existsUnique_regulatorSolution_of_assumption4_of_eq`: existence and
  uniqueness of `(Π_i, Γ_i)` for square plants (`p = m`).
- `Papers.arxiv_2011_05663.auxiliaryDynamicsMatrix_isHurwitzStable`: Hurwitz stability of the
  shifted exosystem matrix `S - (λ_M(S) + r) I_q` for `r > 0`.
- `Papers.arxiv_2011_05663.augmentedClosedLoop_isHurwitzStable`: Hurwitz stability of the
  block lower-triangular augmented closed-loop matrix `A_{ic} - B_{ic} K_{ic}`.
- `Papers.arxiv_2011_05663.tendsto_zero_of_hasDerivAt_hurwitz_forced`: asymptotic convergence to
  zero for solutions of forced Hurwitz linear ODEs with exponentially decaying forcing.
- `Papers.arxiv_2011_05663.theorem1_output_synchronization`: asymptotic output tracking error
  convergence `lim_{t → ∞} e_i(t) = 0` for all follower agents.

## Source correspondence

Corresponds to `template.tex` (`arXiv:2011.05663v1`), Section 3 and Section 4:
- Lemma 1 (`template.tex` lines 246–279, Eqs. (12)–(14)):
  `compensatorMatrix_isHurwitzStable` (from `GraphLaplacian.lean`) and the compensator error
  decay in `theorem1_output_synchronization`.
- Output regulator equations (`template.tex` lines 324–335, Eqs. (21)–(22)):
  `regulatorSolution_unique_of_assumption4` and
  `existsUnique_regulatorSolution_of_assumption4_of_eq`.
- Auxiliary and augmented closed-loop Hurwitz stability (`template.tex` lines 292, 444–450):
  `auxiliaryDynamicsMatrix_isHurwitzStable` and `augmentedClosedLoop_isHurwitzStable`.
- Theorem 1 (`template.tex` lines 317–455, Eqs. (1)–(33)):
  `theorem1_output_synchronization`.

## Formalization notes

In `template.tex` lines 339–348, the proof of Theorem 1 attempts to factor
`I_N ⊗ S + Λ H ⊗ I_q = (I_N ⊗ (S - (λ_M(S) + r) I_q))(U ⊗ I_q)`, which cannot hold for general
`S` and `H`. Here `theorem1_output_synchronization` is proved directly via the Hurwitz cascade
for `ς = ξ - 1 ⊗ w`, `ζ_i`, and `x̃_i = x_i - Π_i ξ_i`, requiring neither `U` nor the auxiliary
initial-condition restriction Eq. (24).
-/

public section

noncomputable section

open Filter Matrix Polynomial Topology
open scoped Kronecker

namespace Papers.arxiv_2011_05663

/-! ### 1. Spectral and Full-Rank Helper Lemmas -/

section LinearAlgebraHelpers

private lemma aeval_charpoly_eq_zero_of_transpose_mulVec {q : ℕ}
    {S : Matrix (Fin q) (Fin q) ℝ} {μ : ℂ} {v : Fin q → ℂ} (hv : v ≠ 0)
    (heig : (S.map (algebraMap ℝ ℂ))ᵀ *ᵥ v = μ • v) :
    Polynomial.aeval μ S.charpoly = 0 := by
  let Sℂ : Matrix (Fin q) (Fin q) ℂ := S.map (algebraMap ℝ ℂ)
  have hker : (Matrix.scalar (Fin q) μ - Sℂᵀ) *ᵥ v = 0 := by
    ext i
    have hi := congr_fun heig i
    simp only [Matrix.sub_mulVec, Matrix.scalar_apply, Matrix.mulVec_diagonal,
      Pi.sub_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    exact sub_eq_zero.mpr hi.symm
  have hdet : (Matrix.scalar (Fin q) μ - Sℂᵀ).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, hker⟩
  have heval : Sℂᵀ.charpoly.eval μ = 0 := by
    rw [Matrix.eval_charpoly]
    exact hdet
  rw [Matrix.charpoly_transpose, Matrix.charpoly_map] at heval
  simpa [Polynomial.aeval_def, Polynomial.eval_map] using heval

private lemma aeval_charpoly_eq_zero_of_mulVec {q : ℕ}
    {S : Matrix (Fin q) (Fin q) ℝ} {μ : ℂ} {v : Fin q → ℂ} (hv : v ≠ 0)
    (heig : (S.map (algebraMap ℝ ℂ)) *ᵥ v = μ • v) :
    Polynomial.aeval μ S.charpoly = 0 := by
  have hS : ((Sᵀ).map (algebraMap ℝ ℂ))ᵀ = S.map (algebraMap ℝ ℂ) := by
    ext i j; simp
  have heig' : ((Sᵀ).map (algebraMap ℝ ℂ))ᵀ *ᵥ v = μ • v := by
    rwa [hS]
  have hroot := aeval_charpoly_eq_zero_of_transpose_mulVec hv heig'
  rwa [Matrix.charpoly_transpose] at hroot

private lemma mulVec_eq_zero_of_rank_eq_card {m n : Type*} [Finite m] [Fintype n]
    {M : Matrix m n ℂ} (hrank : M.rank = Fintype.card n) {v : n → ℂ} (hv : M *ᵥ v = 0) :
    v = 0 := by
  classical
  cases nonempty_fintype m
  have hsurj : M.vecMul.Surjective := Matrix.vecMul_surjective_iff_rank_eq_card.mpr hrank
  ext j
  obtain ⟨w, hw⟩ := hsurj (Pi.single j 1)
  have hdot : (Pi.single j (1 : ℂ)) ⬝ᵥ v = 0 := by
    calc (Pi.single j (1 : ℂ)) ⬝ᵥ v = (w ᵥ* M) ⬝ᵥ v := by rw [← hw]
      _ = w ⬝ᵥ (M *ᵥ v) := (Matrix.dotProduct_mulVec w M v).symm
      _ = 0 := by rw [hv, dotProduct_zero]
  simpa using hdot

end LinearAlgebraHelpers

/-! ### 2. Output Regulator Equations -/

section RegulatorEquations

/-- Uniqueness of solutions `(Π, Γ)` to the output regulator equations under the Rosenbrock
full-column-rank condition at every complex eigenvalue of `S`. -/
theorem regulatorSolution_unique_of_assumption4 {n m p q : ℕ}
    {plant : FollowerPlant n m p q} {S : Matrix (Fin q) (Fin q) ℝ}
    (h4 : Assumption4 plant S)
    {Pi₁ Pi₂ : Matrix (Fin n) (Fin q) ℝ} {Gamma₁ Gamma₂ : Matrix (Fin m) (Fin q) ℝ}
    (hsol₁ : IsRegulatorSolution plant S Pi₁ Gamma₁)
    (hsol₂ : IsRegulatorSolution plant S Pi₂ Gamma₂) :
    Pi₁ = Pi₂ ∧ Gamma₁ = Gamma₂ := by
  by_cases hq : q = 0
  · subst hq
    exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  by_contra hne
  let φ : ℝ →+* ℂ := algebraMap ℝ ℂ
  let Aℂ : Matrix (Fin n) (Fin n) ℂ := plant.A.map φ
  let Bℂ : Matrix (Fin n) (Fin m) ℂ := plant.B.map φ
  let Cℂ : Matrix (Fin p) (Fin n) ℂ := plant.C.map φ
  let Dℂ : Matrix (Fin p) (Fin m) ℂ := plant.D.map φ
  let Sℂ : Matrix (Fin q) (Fin q) ℂ := S.map φ
  let X₁ : Matrix (Fin n) (Fin q) ℂ := (Pi₁ - Pi₂).map φ
  let Y₁ : Matrix (Fin m) (Fin q) ℂ := (Gamma₁ - Gamma₂).map φ
  have hX₁_eq : X₁ * Sℂ = Aℂ * X₁ + Bℂ * Y₁ := by
    have hsub : (Pi₁ - Pi₂) * S = plant.A * (Pi₁ - Pi₂) + plant.B * (Gamma₁ - Gamma₂) := by
      rw [Matrix.sub_mul, hsol₁.1, hsol₂.1, Matrix.mul_sub, Matrix.mul_sub]
      abel
    have hmap := congr_arg (Matrix.map · φ) hsub
    simpa [X₁, Y₁, Aℂ, Bℂ, Sℂ, Matrix.map_mul, Matrix.map_add] using hmap
  have hY₁_eq : Cℂ * X₁ + Dℂ * Y₁ = 0 := by
    have hsub : plant.C * (Pi₁ - Pi₂) + plant.D * (Gamma₁ - Gamma₂) = 0 := by
      have h1 := hsol₁.2
      have h2 := hsol₂.2
      rw [Matrix.mul_sub, Matrix.mul_sub]
      calc plant.C * Pi₁ - plant.C * Pi₂ + (plant.D * Gamma₁ - plant.D * Gamma₂)
          = (plant.C * Pi₁ + plant.D * Gamma₁ - plant.F) -
              (plant.C * Pi₂ + plant.D * Gamma₂ - plant.F) := by abel
        _ = 0 - 0 := by rw [← h1, ← h2]
        _ = 0 := sub_self 0
    have hmap := congr_arg (Matrix.map · φ) hsub
    simpa [X₁, Y₁, Cℂ, Dℂ, Matrix.map_mul, Matrix.map_add, Matrix.map_zero] using hmap
  let W : Submodule ℂ (Matrix (Fin n) (Fin q) ℂ × Matrix (Fin m) (Fin q) ℂ) :=
    { carrier := { pair | pair.1 * Sℂ = Aℂ * pair.1 + Bℂ * pair.2 ∧
        Cℂ * pair.1 + Dℂ * pair.2 = 0 }
      zero_mem' := by simp
      add_mem' := fun {u v} hu hv ↦ by
        refine ⟨?_, ?_⟩
        · simp only [Prod.fst_add, Prod.snd_add, Matrix.add_mul, Matrix.mul_add, hu.1, hv.1]
          abel
        · simp only [Prod.fst_add, Prod.snd_add, Matrix.mul_add]
          calc Cℂ * u.1 + Cℂ * v.1 + (Dℂ * u.2 + Dℂ * v.2)
              = (Cℂ * u.1 + Dℂ * u.2) + (Cℂ * v.1 + Dℂ * v.2) := by abel
            _ = 0 := by rw [hu.2, hv.2, add_zero]
      smul_mem' := fun c {u} hu ↦ by
        refine ⟨?_, ?_⟩
        · simp only [Prod.smul_fst, Prod.smul_snd, Matrix.smul_mul, Matrix.mul_smul, hu.1,
            smul_add]
        · simp only [Prod.smul_fst, Prod.smul_snd, Matrix.mul_smul, ← smul_add, hu.2,
            smul_zero] }
  have hXY₁_ne : (X₁, Y₁) ≠ 0 := by
    intro hzero
    apply hne
    have hX0 : Pi₁ - Pi₂ = 0 := by
      ext i j
      exact RingHom.injective φ
        (by simpa [X₁] using congr_fun (congr_fun (congr_arg Prod.fst hzero) i) j)
    have hY0 : Gamma₁ - Gamma₂ = 0 := by
      ext i j
      exact RingHom.injective φ
        (by simpa [Y₁] using congr_fun (congr_fun (congr_arg Prod.snd hzero) i) j)
    exact ⟨sub_eq_zero.mp hX0, sub_eq_zero.mp hY0⟩
  have : Nontrivial W := ⟨⟨⟨(X₁, Y₁), ⟨hX₁_eq, hY₁_eq⟩⟩, 0, by
    intro h
    exact hXY₁_ne (congr_arg Subtype.val h)⟩⟩
  let T : (Matrix (Fin n) (Fin q) ℂ × Matrix (Fin m) (Fin q) ℂ) →ₗ[ℂ]
      (Matrix (Fin n) (Fin q) ℂ × Matrix (Fin m) (Fin q) ℂ) :=
    { toFun := fun pair ↦ (pair.1 * Sℂ, pair.2 * Sℂ)
      map_add' := fun u v ↦ by
        ext <;> simp [Matrix.add_mul]
      map_smul' := fun c u ↦ by
        ext <;> simp [Matrix.smul_mul] }
  have hW_inv : ∀ x ∈ W, T x ∈ W := by
    rintro ⟨X, Y⟩ ⟨hX, hY⟩
    refine ⟨?_, ?_⟩
    · simp only [T, LinearMap.coe_mk, AddHom.coe_mk] at hX ⊢
      calc (X * Sℂ) * Sℂ = (Aℂ * X + Bℂ * Y) * Sℂ := by rw [hX]
        _ = Aℂ * (X * Sℂ) + Bℂ * (Y * Sℂ) := by
            rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    · simp only [T, LinearMap.coe_mk, AddHom.coe_mk] at hY ⊢
      calc Cℂ * (X * Sℂ) + Dℂ * (Y * Sℂ) = (Cℂ * X + Dℂ * Y) * Sℂ := by
            rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = 0 := by rw [hY, Matrix.zero_mul]
  obtain ⟨μ, hμ_eig⟩ := Module.End.exists_eigenvalue (T.restrict hW_inv)
  obtain ⟨⟨⟨X₀, Y₀⟩, ⟨hX₀, hY₀⟩⟩, hv_eig⟩ := hμ_eig.exists_hasEigenvector
  have hv_ne : (X₀, Y₀) ≠ 0 := fun h ↦ hv_eig.2 (Subtype.ext h)
  have hv_apply : (X₀ * Sℂ, Y₀ * Sℂ) = (μ • X₀, μ • Y₀) := by
    have hsmul := Module.End.mem_eigenspace_iff.mp
      (Module.End.hasEigenvector_iff.mp hv_eig).1
    have h := congr_arg Subtype.val hsmul
    simpa [T] using h
  have hXS : X₀ * Sℂ = μ • X₀ := congr_arg Prod.fst hv_apply
  have hYS : Y₀ * Sℂ = μ • Y₀ := congr_arg Prod.snd hv_apply
  have hμ_root : Polynomial.aeval μ S.charpoly = 0 := by
    by_cases hX0 : X₀ = 0
    · have hY0 : Y₀ ≠ 0 := fun h ↦ hv_ne (Prod.ext hX0 h)
      obtain ⟨i₀, j₀, hij₀⟩ : ∃ i₀ j₀, Y₀ i₀ j₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hY0 (Matrix.ext hall)
      let w : Fin q → ℂ := fun k ↦ Y₀ i₀ k
      have hw_ne : w ≠ 0 := fun h ↦ hij₀ (congr_fun h j₀)
      have hSw : Sℂᵀ *ᵥ w = μ • w := by
        ext k
        have hk := congr_fun (congr_fun hYS i₀) k
        simpa [w, Sℂ, Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm] using hk
      exact aeval_charpoly_eq_zero_of_transpose_mulVec hw_ne hSw
    · obtain ⟨i₀, j₀, hij₀⟩ : ∃ i₀ j₀, X₀ i₀ j₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hX0 (Matrix.ext hall)
      let w : Fin q → ℂ := fun k ↦ X₀ i₀ k
      have hw_ne : w ≠ 0 := fun h ↦ hij₀ (congr_fun h j₀)
      have hSw : Sℂᵀ *ᵥ w = μ • w := by
        ext k
        have hk := congr_fun (congr_fun hXS i₀) k
        simpa [w, Sℂ, Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm] using hk
      exact aeval_charpoly_eq_zero_of_transpose_mulVec hw_ne hSw
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin q, (∃ i, X₀ i j₀ ≠ 0) ∨ (∃ i, Y₀ i j₀ ≠ 0) := by
    by_contra hall
    push Not at hall
    apply hv_ne
    ext i j
    · exact (hall j).1 i
    · exact (hall j).2 i
  let z : Fin n ⊕ Fin m → ℂ := Sum.elim (fun i ↦ X₀ i j₀) (fun i ↦ Y₀ i j₀)
  have hz_ne : z ≠ 0 := by
    intro hz0
    rcases hj₀ with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact hi (congr_fun hz0 (Sum.inl i))
    · exact hi (congr_fun hz0 (Sum.inr i))
  have hros_z : rosenbrockMatrix plant.A plant.B plant.C plant.D μ *ᵥ z = 0 := by
    ext r
    rcases r with i | i
    · have hi := congr_fun (congr_fun (hX₀.symm.trans hXS) i) j₀
      simp only [rosenbrockMatrix_def, z, Aℂ, Bℂ, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Sum.elim_inl, Sum.elim_inr, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Matrix.add_apply, Matrix.mul_apply] at hi ⊢
      have hrow : ∑ x : Fin n, (plant.A.map φ i x - μ * if i = x then 1 else 0) * X₀ x j₀ =
          (∑ x : Fin n, plant.A.map φ i x * X₀ x j₀) - μ * X₀ i j₀ := by
        simp [sub_mul, Finset.sum_sub_distrib]
      rw [hrow, sub_add_eq_add_sub]
      exact sub_eq_zero.mpr hi
    · have hi := congr_fun (congr_fun hY₀ i) j₀
      dsimp only [Cℂ, Dℂ] at hi
      simpa [rosenbrockMatrix_def, z, φ, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Sum.elim_inl, Sum.elim_inr, Matrix.add_apply, Matrix.mul_apply] using hi
  have hrank : (rosenbrockMatrix plant.A plant.B plant.C plant.D μ).rank =
      Fintype.card (Fin n ⊕ Fin m) := by
    simpa [Fintype.card_sum] using h4 μ hμ_root
  exact hz_ne (mulVec_eq_zero_of_rank_eq_card hrank hros_z)

/-- Existence and uniqueness of solutions `(Π, Γ)` to the output regulator equations for square
plants (`p = m`) under the Rosenbrock full-rank condition. -/
theorem existsUnique_regulatorSolution_of_assumption4_of_eq {n m p q : ℕ}
    {plant : FollowerPlant n m p q} {S : Matrix (Fin q) (Fin q) ℝ}
    (hp : p = m) (h4 : Assumption4 plant S) :
    ∃! pair : Matrix (Fin n) (Fin q) ℝ × Matrix (Fin m) (Fin q) ℝ,
      IsRegulatorSolution plant S pair.1 pair.2 := by
  subst p
  let L : (Matrix (Fin n) (Fin q) ℝ × Matrix (Fin m) (Fin q) ℝ) →ₗ[ℝ]
      (Matrix (Fin n) (Fin q) ℝ × Matrix (Fin m) (Fin q) ℝ) :=
    { toFun := fun pair ↦
        (pair.1 * S - plant.A * pair.1 - plant.B * pair.2, plant.C * pair.1 + plant.D * pair.2)
      map_add' := fun u v ↦ by
        ext <;> simp [Matrix.add_mul, Matrix.mul_add, sub_eq_add_neg] <;> abel
      map_smul' := fun c u ↦ by
        ext <;> simp [Matrix.smul_mul, Matrix.mul_smul, sub_eq_add_neg] }
  let plant₀ : FollowerPlant n m m q := { plant with E := 0, F := 0 }
  have h4₀ : Assumption4 plant₀ S := h4
  have hinj : Function.Injective L := by
    intro u v huv
    have hdiff : L (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have hsol_diff : IsRegulatorSolution plant₀ S (u.1 - v.1) (u.2 - v.2) := by
      have h1 : (u.1 - v.1) * S - plant.A * (u.1 - v.1) - plant.B * (u.2 - v.2) = 0 :=
        congr_arg Prod.fst hdiff
      have h2 : plant.C * (u.1 - v.1) + plant.D * (u.2 - v.2) = 0 :=
        congr_arg Prod.snd hdiff
      refine ⟨?_, ?_⟩
      · simp only [plant₀]
        exact sub_eq_zero.mp (by simpa [sub_sub] using h1)
      · simp only [plant₀]
        rw [sub_zero]
        exact h2.symm
    have hsol_zero : IsRegulatorSolution plant₀ S 0 0 :=
      ⟨by simp [plant₀], by simp [plant₀]⟩
    obtain ⟨h1, h2⟩ := regulatorSolution_unique_of_assumption4 h4₀ hsol_diff hsol_zero
    exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)
  obtain ⟨pair, hpair⟩ := LinearMap.injective_iff_surjective.mp hinj (plant.E, plant.F)
  have hpair_sol : IsRegulatorSolution plant S pair.1 pair.2 := by
    have h1 : pair.1 * S - plant.A * pair.1 - plant.B * pair.2 = plant.E :=
      congr_arg Prod.fst hpair
    have h2 : plant.C * pair.1 + plant.D * pair.2 = plant.F :=
      congr_arg Prod.snd hpair
    refine ⟨?_, ?_⟩
    · calc pair.1 * S = (pair.1 * S - plant.A * pair.1 - plant.B * pair.2) +
            plant.B * pair.2 + plant.A * pair.1 := by
              rw [sub_add_cancel, sub_add_cancel]
        _ = plant.A * pair.1 + plant.B * pair.2 + plant.E := by rw [h1]; abel
    · rw [← h2, sub_self]
  refine ⟨pair, hpair_sol, fun other hother ↦ ?_⟩
  obtain ⟨h1, h2⟩ := regulatorSolution_unique_of_assumption4 h4 hother hpair_sol
  exact Prod.ext h1 h2

end RegulatorEquations

/-! ### 3. Hurwitz Stability of Auxiliary, Compensator, and Augmented Matrices -/

section HurwitzStability

private lemma re_le_maxEigenvalueRe_of_aeval_charpoly_eq_zero {q : ℕ}
    {S : Matrix (Fin q) (Fin q) ℝ} {μ : ℂ} (hμ : Polynomial.aeval μ S.charpoly = 0) :
    μ.re ≤ maxEigenvalueRe S := by
  have hroot : (S.charpoly.map (algebraMap ℝ ℂ)).IsRoot μ := by
    simpa [Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval_map] using hμ
  have hne : S.charpoly.map (algebraMap ℝ ℂ) ≠ 0 :=
    (Matrix.charpoly_monic S).map (algebraMap ℝ ℂ) |>.ne_zero
  have hmem : μ ∈ (S.charpoly.map (algebraMap ℝ ℂ)).roots.toFinset :=
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hroot)
  have hnonempty : (S.charpoly.map (algebraMap ℝ ℂ)).roots.toFinset.Nonempty := ⟨μ, hmem⟩
  rw [maxEigenvalueRe_def]
  split_ifs
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hmem)

/-- For any `r > 0`, the shifted exosystem matrix `S - (λ_M(S) + r) I_q` is Hurwitz stable. -/
theorem auxiliaryDynamicsMatrix_isHurwitzStable {q : ℕ} (S : Matrix (Fin q) (Fin q) ℝ)
    {r : ℝ} (hr : 0 < r) :
    (auxiliaryDynamicsMatrix S r).IsHurwitzStable := by
  have heq : auxiliaryDynamicsMatrix S r = S + (-(maxEigenvalueRe S + r)) • 1 := by
    rw [auxiliaryDynamicsMatrix_def, sub_eq_add_neg, neg_smul]
  rw [heq]
  refine Matrix.isHurwitzStable_add_smul_one_of_lt (r := maxEigenvalueRe S) ?_ (by linarith)
  intro μ v hv hSv
  exact re_le_maxEigenvalueRe_of_aeval_charpoly_eq_zero (aeval_charpoly_eq_zero_of_mulVec hv hSv)

/-- Hurwitz stability of the block lower-triangular augmented closed-loop matrix
`A_{ic} - B_{ic} K_{ic}` whenever `r > 0` and `A_i - B_i K_{i,1}` is Hurwitz stable. -/
theorem augmentedClosedLoop_isHurwitzStable {n m p q : ℕ}
    (plant : FollowerPlant n m p q) (S : Matrix (Fin q) (Fin q) ℝ)
    {r : ℝ} (hr : 0 < r) (PhiMat : Matrix (Fin n) (Fin q) ℝ)
    (K₁ : Matrix (Fin m) (Fin n) ℝ) (K₃ : Matrix (Fin m) (Fin q) ℝ)
    (hK₁ : (plant.A - plant.B * K₁).IsHurwitzStable) :
    (augmentedA plant S r PhiMat - augmentedB plant * augmentedGain K₁ K₃).IsHurwitzStable := by
  have hblock : augmentedA plant S r PhiMat - augmentedB plant * augmentedGain K₁ K₃ =
      Matrix.fromBlocks (auxiliaryDynamicsMatrix S r) 0
        (-PhiMat - plant.B * K₃) (plant.A - plant.B * K₁) := by
    ext i j
    cases i <;> cases j <;>
      simp [augmentedA_def, augmentedB_def, augmentedGain_def, Matrix.mul_apply, sub_eq_add_neg]
  rw [hblock, Matrix.isHurwitzStable_iff]
  intro z hz
  rw [Matrix.charpoly_fromBlocks_zero₁₂, map_mul, mul_eq_zero] at hz
  rcases hz with hz1 | hz2
  · exact Matrix.isHurwitzStable_iff.mp (auxiliaryDynamicsMatrix_isHurwitzStable S hr) z hz1
  · exact Matrix.isHurwitzStable_iff.mp hK₁ z hz2

end HurwitzStability

/-! ### 4. Forced Hurwitz Linear ODE Decay -/

section ForcedHurwitzODE

open scoped Matrix.Norms.L2Operator

private lemma norm_mulVec_le_card_mul_l2_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    ‖A *ᵥ v‖ ≤ (Fintype.card ι : ℝ) * ‖A‖ * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  calc ‖(A *ᵥ v) i‖ = ‖∑ j : ι, A i j * v j‖ := rfl
    _ ≤ ∑ j : ι, ‖A i j * v j‖ := norm_sum_le _ _
    _ = ∑ j : ι, ‖A i j‖ * ‖v j‖ := by simp [norm_mul]
    _ ≤ ∑ _j : ι, ‖A‖ * ‖v‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact mul_le_mul (Matrix.norm_apply_le_l2_opNorm A i j) (norm_le_pi_norm v j)
          (norm_nonneg _) (norm_nonneg _)
    _ = (Fintype.card ι : ℝ) * ‖A‖ * ‖v‖ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

private lemma variation_of_constants_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) {z f : ℝ → ι → ℝ}
    (hz : ∀ t : ℝ, HasDerivAt z (M *ᵥ z t + f t) t)
    (hf_cont : Continuous f) (t : ℝ) :
    z t = NormedSpace.exp (t • M) *ᵥ z 0 +
      ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • M) *ᵥ f s := by
  let g : ℝ → ι → ℝ := fun s ↦ NormedSpace.exp ((t - s) • M) *ᵥ z s
  have hexp_deriv : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((t - u) • M))
      (-(NormedSpace.exp ((t - s) • M) * M)) s := by
    intro s
    let : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
    have h1 : HasDerivAt (fun u : ℝ ↦ t - u) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub t
    have h2 := (hasDerivAt_exp_smul_const M (t - s)).scomp s h1
    refine h2.congr_deriv ?_
    simp
  have hg_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt g (NormedSpace.exp ((t - s) • M) *ᵥ f s) s := by
    intro s _
    rw [hasDerivAt_pi]
    intro i
    have hterm : ∀ j ∈ (Finset.univ : Finset ι),
        HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((t - u) • M) i j * z u j)
          ((-(NormedSpace.exp ((t - s) • M) * M)) i j * z s j +
            NormedSpace.exp ((t - s) • M) i j * (M *ᵥ z s + f s) j) s := by
      intro j _
      have heij : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((t - u) • M) i j)
          ((-(NormedSpace.exp ((t - s) • M) * M)) i j) s := by
        have hrow := hasDerivAt_pi.mp (hexp_deriv s) i
        exact hasDerivAt_pi.mp hrow j
      have hzj : HasDerivAt (fun u : ℝ ↦ z u j) ((M *ᵥ z s + f s) j) s :=
        hasDerivAt_pi.mp (hz s) j
      exact heij.mul hzj
    have hsum := HasDerivAt.sum hterm
    have hfn : (∑ j : ι, fun u : ℝ ↦ NormedSpace.exp ((t - u) • M) i j * z u j) =
        fun u : ℝ ↦ g u i := by
      ext u
      simp [g, Matrix.mulVec, dotProduct]
    rw [hfn] at hsum
    refine hsum.congr_deriv ?_
    have halg : (-(NormedSpace.exp ((t - s) • M) * M)) *ᵥ z s +
        NormedSpace.exp ((t - s) • M) *ᵥ (M *ᵥ z s + f s) =
        NormedSpace.exp ((t - s) • M) *ᵥ f s := by
      rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_add, neg_add_cancel_left]
    simpa [Matrix.mulVec, dotProduct, Finset.sum_add_distrib] using congr_fun halg i
  have hint_cont : Continuous fun s : ℝ ↦ NormedSpace.exp ((t - s) • M) *ᵥ f s := by
    let : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
    have hexp_c : Continuous fun s : ℝ ↦ NormedSpace.exp ((t - s) • M) :=
      NormedSpace.exp_continuous.comp ((continuous_const.sub continuous_id).smul continuous_const)
    exact hexp_c.matrix_mulVec hf_cont
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv (hint_cont.intervalIntegrable 0 t)
  have hgt : g t = z t := by simp [g]
  have hg0 : g 0 = NormedSpace.exp (t • M) *ᵥ z 0 := by simp [g]
  rw [hftc, hgt, hg0]
  exact (add_sub_cancel _ _).symm

/-- Every solution of a forced Hurwitz linear ODE `z'(t) = M z(t) + f(t)` with continuous,
exponentially decaying forcing `f` converges to `0` as `t → +∞`. -/
theorem tendsto_zero_of_hasDerivAt_hurwitz_forced {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHurwitzStable)
    {z f : ℝ → Fin d → ℝ}
    (hz : ∀ t : ℝ, HasDerivAt z (M *ᵥ z t + f t) t)
    (hf_cont : Continuous f)
    (hf_decay : ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ C * Real.exp (-γ * t)) :
    Filter.Tendsto z Filter.atTop (nhds 0) := by
  obtain ⟨K, α, hK, hα, hexp⟩ := hM.exists_l2_opNorm_exp_smul_le
  obtain ⟨C, γ, hC, hγ, hf⟩ := hf_decay
  let β : ℝ := min (α / 2) γ
  have hβ_pos : 0 < β := lt_min (half_pos hα) hγ
  have hβ_lt_α : β < α := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hα)
  have hβ_le_γ : β ≤ γ := min_le_right _ _
  have hαβ_pos : 0 < α - β := sub_pos.mpr hβ_lt_α
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero_norm'
    (a := fun t : ℝ ↦ (d : ℝ) * K * ‖z 0‖ * Real.exp (-α * t) +
      ((d : ℝ) * K * C * (α - β)⁻¹) * Real.exp (-β * t)) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Real.norm_of_nonneg (norm_nonneg _), variation_of_constants_matrix M hz hf_cont t]
    have h1 : ‖NormedSpace.exp (t • M) *ᵥ z 0‖ ≤ (d : ℝ) * K * ‖z 0‖ * Real.exp (-α * t) := by
      calc ‖NormedSpace.exp (t • M) *ᵥ z 0‖
          ≤ (Fintype.card (Fin d) : ℝ) * ‖NormedSpace.exp (t • M)‖ * ‖z 0‖ :=
            norm_mulVec_le_card_mul_l2_opNorm _ _
        _ = (d : ℝ) * ‖NormedSpace.exp (t • M)‖ * ‖z 0‖ := by simp
        _ ≤ (d : ℝ) * (K * Real.exp (-α * t)) * ‖z 0‖ := by
            gcongr
            exact hexp t ht
        _ = (d : ℝ) * K * ‖z 0‖ * Real.exp (-α * t) := by ring
    have h2 : ‖∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • M) *ᵥ f s‖ ≤
        ((d : ℝ) * K * C * (α - β)⁻¹) * Real.exp (-β * t) := by
      have hint_bound : ∀ s ∈ Set.Icc (0 : ℝ) t,
          ‖NormedSpace.exp ((t - s) • M) *ᵥ f s‖ ≤
            ((d : ℝ) * K * C * Real.exp (-α * t)) * Real.exp ((α - β) * s) := by
        intro s hs
        have hs0 : 0 ≤ s := hs.1
        have hts0 : 0 ≤ t - s := sub_nonneg.mpr hs.2
        have hf_s : ‖f s‖ ≤ C * Real.exp (-β * s) := by
          calc ‖f s‖ ≤ C * Real.exp (-γ * s) := hf s hs0
            _ ≤ C * Real.exp (-β * s) := by gcongr
        calc ‖NormedSpace.exp ((t - s) • M) *ᵥ f s‖
            ≤ (Fintype.card (Fin d) : ℝ) * ‖NormedSpace.exp ((t - s) • M)‖ * ‖f s‖ :=
              norm_mulVec_le_card_mul_l2_opNorm _ _
          _ = (d : ℝ) * ‖NormedSpace.exp ((t - s) • M)‖ * ‖f s‖ := by simp
          _ ≤ (d : ℝ) * (K * Real.exp (-α * (t - s))) * (C * Real.exp (-β * s)) := by
              gcongr
              exact hexp (t - s) hts0
          _ = ((d : ℝ) * K * C * Real.exp (-α * t)) * Real.exp ((α - β) * s) := by
              have hexp_eq : Real.exp (-α * (t - s)) * Real.exp (-β * s) =
                  Real.exp (-α * t) * Real.exp ((α - β) * s) := by
                rw [← Real.exp_add, ← Real.exp_add]
                congr 1
                ring
              calc (d : ℝ) * (K * Real.exp (-α * (t - s))) * (C * Real.exp (-β * s))
                  = (d : ℝ) * K * C * (Real.exp (-α * (t - s)) * Real.exp (-β * s)) := by ring
                _ = ((d : ℝ) * K * C * Real.exp (-α * t)) * Real.exp ((α - β) * s) := by
                    rw [hexp_eq]; ring
      have hint_val : ∫ s in (0 : ℝ)..t, Real.exp ((α - β) * s) =
          (α - β)⁻¹ * (Real.exp ((α - β) * t) - 1) := by
        have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t,
            HasDerivAt (fun u : ℝ ↦ (α - β)⁻¹ * Real.exp ((α - β) * u))
              (Real.exp ((α - β) * s)) s := by
          intro s _
          have hlin : HasDerivAt (fun u : ℝ ↦ (α - β) * u) (α - β) s := by
            simpa using (hasDerivAt_id s).const_mul (α - β)
          have h := ((Real.hasDerivAt_exp ((α - β) * s)).comp s hlin).const_mul (α - β)⁻¹
          refine h.congr_deriv ?_
          field_simp [ne_of_gt hαβ_pos]
        have hcont_e : Continuous fun s : ℝ ↦ Real.exp ((α - β) * s) :=
          Real.continuous_exp.comp (continuous_const.mul continuous_id)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont_e.intervalIntegrable 0 t)]
        simp [mul_sub]
      have hcont_norm : Continuous fun s : ℝ ↦ ‖NormedSpace.exp ((t - s) • M) *ᵥ f s‖ := by
        let : NormedAlgebra ℚ (Matrix (Fin d) (Fin d) ℝ) := .restrictScalars ℚ ℝ _
        have hexp_c : Continuous fun s : ℝ ↦ NormedSpace.exp ((t - s) • M) :=
          NormedSpace.exp_continuous.comp
            ((continuous_const.sub continuous_id).smul continuous_const)
        exact (hexp_c.matrix_mulVec hf_cont).norm
      have hcont_dom : Continuous fun s : ℝ ↦
          ((d : ℝ) * K * C * Real.exp (-α * t)) * Real.exp ((α - β) * s) :=
        continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
      calc ‖∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • M) *ᵥ f s‖
          ≤ ∫ s in (0 : ℝ)..t, ‖NormedSpace.exp ((t - s) • M) *ᵥ f s‖ :=
            intervalIntegral.norm_integral_le_integral_norm ht
        _ ≤ ∫ s in (0 : ℝ)..t,
              ((d : ℝ) * K * C * Real.exp (-α * t)) * Real.exp ((α - β) * s) :=
            intervalIntegral.integral_mono_on ht (hcont_norm.intervalIntegrable 0 t)
              (hcont_dom.intervalIntegrable 0 t) hint_bound
        _ = ((d : ℝ) * K * C * Real.exp (-α * t)) *
              ∫ s in (0 : ℝ)..t, Real.exp ((α - β) * s) :=
            intervalIntegral.integral_const_mul _ _
        _ = ((d : ℝ) * K * C * Real.exp (-α * t)) *
              ((α - β)⁻¹ * (Real.exp ((α - β) * t) - 1)) := by rw [hint_val]
        _ ≤ ((d : ℝ) * K * C * Real.exp (-α * t)) *
              ((α - β)⁻¹ * Real.exp ((α - β) * t)) := by
            gcongr
            linarith
        _ = ((d : ℝ) * K * C * (α - β)⁻¹) * Real.exp (-β * t) := by
            have hexp_eq : Real.exp (-α * t) * Real.exp ((α - β) * t) = Real.exp (-β * t) := by
              rw [← Real.exp_add]
              congr 1
              ring
            calc ((d : ℝ) * K * C * Real.exp (-α * t)) * ((α - β)⁻¹ * Real.exp ((α - β) * t))
                = ((d : ℝ) * K * C * (α - β)⁻¹) *
                    (Real.exp (-α * t) * Real.exp ((α - β) * t)) := by ring
              _ = ((d : ℝ) * K * C * (α - β)⁻¹) * Real.exp (-β * t) := by rw [hexp_eq]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  · have harg1 : Tendsto (fun t : ℝ ↦ -α * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα)
    have harg2 : Tendsto (fun t : ℝ ↦ -β * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hβ_pos)
    have ht1 : Tendsto (fun t : ℝ ↦ (d : ℝ) * K * ‖z 0‖ * Real.exp (-α * t)) atTop (nhds 0) := by
      simpa [mul_zero] using (Real.tendsto_exp_atBot.comp harg1).const_mul ((d : ℝ) * K * ‖z 0‖)
    have ht2 : Tendsto (fun t : ℝ ↦ ((d : ℝ) * K * C * (α - β)⁻¹) * Real.exp (-β * t))
        atTop (nhds 0) := by
      simpa [mul_zero] using
        (Real.tendsto_exp_atBot.comp harg2).const_mul ((d : ℝ) * K * C * (α - β)⁻¹)
    simpa [add_zero] using ht1.add ht2

end ForcedHurwitzODE

/-! ### 5. Output Synchronization for Heterogeneous Multi-Agent Systems -/

section OutputSynchronization

open scoped Matrix.Norms.L2Operator

/-- Asymptotic output synchronization for heterogeneous leader-follower multi-agent systems
under the distributed compensator and state-feedback protocol: for every follower agent `i`,
the output tracking error `e_i(t)` converges to `0` as `t → +∞`. -/
theorem theorem1_output_synchronization {N q : ℕ} {n m p : Fin N → ℕ}
    {G : Digraph (Fin (N + 1))} [DecidableRel G.Adj]
    {plant : ∀ i : Fin N, FollowerPlant (n i) (m i) (p i) q}
    {S : Matrix (Fin q) (Fin q) ℝ}
    (_h1 : ∀ i : Fin N, Assumption1 (plant i))
    (_h2 : ∀ i : Fin N, Assumption2 (plant i))
    (_h3 : Assumption3 S)
    (_h4 : ∀ i : Fin N, Assumption4 (plant i) S)
    (h5 : Assumption5 G)
    {r : ℝ} (hr : 0 < r)
    {α : Fin N → ℝ}
    {K₁ : ∀ i : Fin N, Matrix (Fin (m i)) (Fin (n i)) ℝ}
    {K₂ : ∀ i : Fin N, Matrix (Fin (m i)) (Fin q) ℝ}
    {K₃ : ∀ i : Fin N, Matrix (Fin (m i)) (Fin q) ℝ}
    {PiMat : ∀ i : Fin N, Matrix (Fin (n i)) (Fin q) ℝ}
    {GammaMat : ∀ i : Fin N, Matrix (Fin (m i)) (Fin q) ℝ}
    (hα : ∀ i : Fin N, α i * nodeInDegree G i.succ + maxEigenvalueRe S = -r)
    (hK₁ : ∀ i : Fin N, ((plant i).A - (plant i).B * K₁ i).IsHurwitzStable)
    (hK₂ : ∀ i : Fin N, K₁ i * PiMat i + K₂ i + GammaMat i = 0)
    (hreg : ∀ i : Fin N, IsRegulatorSolution (plant i) S (PiMat i) (GammaMat i))
    {w : ℝ → Fin q → ℝ}
    {ξ : ℝ → Fin (N + 1) → Fin q → ℝ}
    {ζ : Fin N → ℝ → Fin q → ℝ}
    {x : ∀ i : Fin N, ℝ → Fin (n i) → ℝ}
    {u : ∀ i : Fin N, ℝ → Fin (m i) → ℝ}
    {e : ∀ i : Fin N, ℝ → Fin (p i) → ℝ}
    (hw : ∀ t : ℝ, HasDerivAt w (S *ᵥ w t) t)
    (hx : ∀ (i : Fin N) (t : ℝ),
      HasDerivAt (x i) ((plant i).A *ᵥ x i t + (plant i).B *ᵥ u i t + (plant i).E *ᵥ w t) t)
    (he : ∀ (i : Fin N) (t : ℝ),
      e i t = (plant i).C *ᵥ x i t + (plant i).D *ᵥ u i t - (plant i).F *ᵥ w t)
    (hξ0 : ∀ t : ℝ, ξ t 0 = w t)
    (hξ : ∀ (i : Fin N) (t : ℝ),
      HasDerivAt (fun s ↦ ξ s i.succ)
        (S *ᵥ ξ t i.succ +
          α i • ∑ j : Fin (N + 1), edgeWeight G i.succ j • (ξ t i.succ - ξ t j)) t)
    (hζ : ∀ (i : Fin N) (t : ℝ), HasDerivAt (ζ i) (auxiliaryDynamicsMatrix S r *ᵥ ζ i t) t)
    (hu : ∀ (i : Fin N) (t : ℝ),
      u i t = -K₁ i *ᵥ x i t - K₂ i *ᵥ ξ t i.succ - K₃ i *ᵥ ζ i t) :
    ∀ i : Fin N, Filter.Tendsto (e i) Filter.atTop (nhds 0) := by
  let compErr : ℝ → Fin N × Fin q → ℝ := fun t ik ↦ ξ t ik.1.succ ik.2 - w t ik.2
  have hcompErr_deriv : ∀ t : ℝ, HasDerivAt compErr ((compensatorMatrix G S α) *ᵥ compErr t) t := by
    intro t
    rw [hasDerivAt_pi]
    intro ⟨i, k⟩
    have h1 : HasDerivAt (fun s ↦ ξ s i.succ k)
        ((S *ᵥ ξ t i.succ) k +
          α i * ∑ j : Fin (N + 1), edgeWeight G i.succ j * (ξ t i.succ k - ξ t j k)) t := by
      simpa using hasDerivAt_pi.mp (hξ i t) k
    have h2 : HasDerivAt (fun s ↦ w s k) ((S *ᵥ w t) k) t :=
      hasDerivAt_pi.mp (hw t) k
    refine (h1.sub h2).congr_deriv ?_
    have hS_diff : (S *ᵥ ξ t i.succ) k - (S *ᵥ w t) k =
        ∑ l : Fin q, S k l * compErr t (i, l) := by
      simp [compErr, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
    have hgraph_diff : ∑ j : Fin (N + 1), edgeWeight G i.succ j * (ξ t i.succ k - ξ t j k) =
        ∑ m : Fin N, followerHMatrix G i m * compErr t (m, k) := by
      rw [Fin.sum_univ_succ]
      have h0 : edgeWeight G i.succ 0 * (ξ t i.succ k - ξ t 0 k) =
          edgeWeight G i.succ 0 * compErr t (i, k) := by
        rw [hξ0 t]
      have htail : (∑ m : Fin N, edgeWeight G i.succ m.succ * (ξ t i.succ k - ξ t m.succ k)) =
          (∑ m : Fin N, edgeWeight G i.succ m.succ) * compErr t (i, k) -
            ∑ m : Fin N, edgeWeight G i.succ m.succ * compErr t (m, k) := by
        have hterm : ∀ m : Fin N, edgeWeight G i.succ m.succ * (ξ t i.succ k - ξ t m.succ k) =
            edgeWeight G i.succ m.succ * compErr t (i, k) -
              edgeWeight G i.succ m.succ * compErr t (m, k) := fun m ↦ by
          simp only [compErr]
          ring
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_mul]
      have hH_sum : ∑ m : Fin N, followerHMatrix G i m * compErr t (m, k) =
          nodeInDegree G i.succ * compErr t (i, k) -
            ∑ m : Fin N, edgeWeight G i.succ m.succ * compErr t (m, k) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have herase : ∑ m ∈ Finset.univ.erase i, followerHMatrix G i m * compErr t (m, k) =
            -(∑ m ∈ Finset.univ.erase i, edgeWeight G i.succ m.succ * compErr t (m, k)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hne : m ≠ i := (Finset.mem_erase.mp hm).1
          simp [followerHMatrix_apply, laplacianMatrix_apply, hne.symm]
        rw [herase]
        simp only [followerHMatrix_apply, laplacianMatrix_apply, ↓reduceIte]
        ring
      rw [h0, htail, hH_sum, nodeInDegree_def, Fin.sum_univ_succ]
      ring
    rw [add_sub_right_comm, hS_diff, hgraph_diff]
    simp only [compensatorMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Matrix.kroneckerSum_apply, Matrix.diagonal_mul, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  have hcomp_hurw : (compensatorMatrix G S α).IsHurwitzStable :=
    compensatorMatrix_isHurwitzStable h5 fun i ↦ by linarith [hα i]
  obtain ⟨K_c, γ_c, hKc, hγc, hcomp_op⟩ := hcomp_hurw.exists_l2_opNorm_exp_smul_le
  have hcomp_decay : ∃ C₁ γ₁ : ℝ, 0 < C₁ ∧ 0 < γ₁ ∧
      ∀ t : ℝ, 0 ≤ t → ‖compErr t‖ ≤ C₁ * Real.exp (-γ₁ * t) := by
    have hsol : ∀ t : ℝ,
        compErr t = NormedSpace.exp (t • compensatorMatrix G S α) *ᵥ compErr 0 := by
      intro t
      have hvoc := variation_of_constants_matrix (compensatorMatrix G S α) (f := fun _ ↦ 0)
        (fun s ↦ (hcompErr_deriv s).congr_deriv (add_zero _).symm)
        continuous_const t
      simpa only [Matrix.mulVec_zero, intervalIntegral.integral_zero, add_zero] using hvoc
    refine ⟨((N * q : ℕ) : ℝ) * K_c * ‖compErr 0‖ + 1, γ_c, by positivity, hγc, fun t ht ↦ ?_⟩
    rw [hsol t]
    calc ‖NormedSpace.exp (t • compensatorMatrix G S α) *ᵥ compErr 0‖
        ≤ (Fintype.card (Fin N × Fin q) : ℝ) *
            ‖NormedSpace.exp (t • compensatorMatrix G S α)‖ * ‖compErr 0‖ :=
          norm_mulVec_le_card_mul_l2_opNorm _ _
      _ = ((N * q : ℕ) : ℝ) * ‖NormedSpace.exp (t • compensatorMatrix G S α)‖ * ‖compErr 0‖ := by
          simp
      _ ≤ ((N * q : ℕ) : ℝ) * (K_c * Real.exp (-γ_c * t)) * ‖compErr 0‖ := by
          gcongr
          exact hcomp_op t ht
      _ ≤ (((N * q : ℕ) : ℝ) * K_c * ‖compErr 0‖ + 1) * Real.exp (-γ_c * t) := by
          have hexp_pos : 0 < Real.exp (-γ_c * t) := Real.exp_pos _
          nlinarith
  obtain ⟨C₁, γ₁, hC₁, hγ₁, hcomp_bound⟩ := hcomp_decay
  have hcomp_tendsto : Tendsto compErr atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ C₁ * Real.exp (-γ₁ * t)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hcomp_bound t ht
    · have harg : Tendsto (fun t : ℝ ↦ -γ₁ * t) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ₁)
      simpa [mul_zero] using (Real.tendsto_exp_atBot.comp harg).const_mul C₁
  intro i
  obtain ⟨K_z, γ_z, hKz, hγz, hζ_op⟩ :=
    (auxiliaryDynamicsMatrix_isHurwitzStable S hr).exists_l2_opNorm_exp_smul_le
  have hζ_bound : ∀ t : ℝ, 0 ≤ t →
      ‖ζ i t‖ ≤ ((q : ℝ) * K_z * ‖ζ i 0‖ + 1) * Real.exp (-γ_z * t) := by
    intro t ht
    have hsol : ζ i t = NormedSpace.exp (t • auxiliaryDynamicsMatrix S r) *ᵥ ζ i 0 := by
      have hvoc := variation_of_constants_matrix (auxiliaryDynamicsMatrix S r) (f := fun _ ↦ 0)
        (fun s ↦ (hζ i s).congr_deriv (add_zero _).symm)
        continuous_const t
      simpa only [Matrix.mulVec_zero, intervalIntegral.integral_zero, add_zero] using hvoc
    rw [hsol]
    calc ‖NormedSpace.exp (t • auxiliaryDynamicsMatrix S r) *ᵥ ζ i 0‖
        ≤ (Fintype.card (Fin q) : ℝ) *
            ‖NormedSpace.exp (t • auxiliaryDynamicsMatrix S r)‖ * ‖ζ i 0‖ :=
          norm_mulVec_le_card_mul_l2_opNorm _ _
      _ = (q : ℝ) * ‖NormedSpace.exp (t • auxiliaryDynamicsMatrix S r)‖ * ‖ζ i 0‖ := by simp
      _ ≤ (q : ℝ) * (K_z * Real.exp (-γ_z * t)) * ‖ζ i 0‖ := by
          gcongr
          exact hζ_op t ht
      _ ≤ ((q : ℝ) * K_z * ‖ζ i 0‖ + 1) * Real.exp (-γ_z * t) := by
          have hexp_pos : 0 < Real.exp (-γ_z * t) := Real.exp_pos _
          nlinarith
  have hζ_tendsto : Tendsto (ζ i) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm'
      (a := fun t : ℝ ↦ ((q : ℝ) * K_z * ‖ζ i 0‖ + 1) * Real.exp (-γ_z * t)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hζ_bound t ht
    · have harg : Tendsto (fun t : ℝ ↦ -γ_z * t) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hγz)
      simpa [mul_zero] using
        (Real.tendsto_exp_atBot.comp harg).const_mul ((q : ℝ) * K_z * ‖ζ i 0‖ + 1)
  let xTilde : ℝ → Fin (n i) → ℝ := fun t ↦ x i t - PiMat i *ᵥ ξ t i.succ
  let forcing : ℝ → Fin (n i) → ℝ := fun t ↦
    -((plant i).B * K₃ i) *ᵥ ζ i t - (plant i).E *ᵥ (fun k ↦ compErr t (i, k)) -
      (α i • PiMat i) *ᵥ (∑ m : Fin N, followerHMatrix G i m • (fun k ↦ compErr t (m, k)))
  have hxTilde_deriv : ∀ t : ℝ,
      HasDerivAt xTilde (((plant i).A - (plant i).B * K₁ i) *ᵥ xTilde t + forcing t) t := by
    intro t
    have hξ_lin : HasDerivAt (fun s ↦ PiMat i *ᵥ ξ s i.succ)
        ((PiMat i * S) *ᵥ ξ t i.succ +
          (α i • PiMat i) *ᵥ
            (∑ m : Fin N, followerHMatrix G i m • (fun k ↦ compErr t (m, k)))) t := by
      rw [hasDerivAt_pi]
      intro r_idx
      have hterm : ∀ k ∈ (Finset.univ : Finset (Fin q)),
          HasDerivAt (fun s ↦ PiMat i r_idx k * ξ s i.succ k)
            (PiMat i r_idx k * ((S *ᵥ ξ t i.succ) k +
              α i * ∑ j : Fin (N + 1), edgeWeight G i.succ j * (ξ t i.succ k - ξ t j k))) t := by
        intro k _
        have hk_d := hasDerivAt_pi.mp (hξ i t) k
        simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul] at hk_d
        exact hk_d.const_mul (PiMat i r_idx k)
      have hsum := HasDerivAt.sum hterm
      have hfn : (∑ k : Fin q, fun s : ℝ ↦ PiMat i r_idx k * ξ s i.succ k) =
          fun s : ℝ ↦ (PiMat i *ᵥ ξ s i.succ) r_idx := by
        ext s
        simp [Matrix.mulVec, dotProduct]
      rw [hfn] at hsum
      refine hsum.congr_deriv ?_
      have hgraph_k : ∀ k : Fin q,
          (∑ j : Fin (N + 1), edgeWeight G i.succ j * (ξ t i.succ k - ξ t j k)) =
            (∑ m : Fin N, followerHMatrix G i m • (fun l ↦ compErr t (m, l))) k := by
        intro k
        rw [Fin.sum_univ_succ]
        have h0 : edgeWeight G i.succ 0 * (ξ t i.succ k - ξ t 0 k) =
            edgeWeight G i.succ 0 * compErr t (i, k) := by rw [hξ0 t]
        have htail : (∑ m : Fin N, edgeWeight G i.succ m.succ * (ξ t i.succ k - ξ t m.succ k)) =
            (∑ m : Fin N, edgeWeight G i.succ m.succ) * compErr t (i, k) -
              ∑ m : Fin N, edgeWeight G i.succ m.succ * compErr t (m, k) := by
          have hsub : ∀ m : Fin N, edgeWeight G i.succ m.succ * (ξ t i.succ k - ξ t m.succ k) =
              edgeWeight G i.succ m.succ * compErr t (i, k) -
                edgeWeight G i.succ m.succ * compErr t (m, k) := fun m ↦ by
            simp only [compErr]; ring
          simp_rw [hsub, Finset.sum_sub_distrib, Finset.sum_mul]
        have hH_sum : (∑ m : Fin N, followerHMatrix G i m • (fun l ↦ compErr t (m, l))) k =
            nodeInDegree G i.succ * compErr t (i, k) -
              ∑ m : Fin N, edgeWeight G i.succ m.succ * compErr t (m, k) := by
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          have herase : ∑ m ∈ Finset.univ.erase i, followerHMatrix G i m * compErr t (m, k) =
              -(∑ m ∈ Finset.univ.erase i, edgeWeight G i.succ m.succ * compErr t (m, k)) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            have hne : m ≠ i := (Finset.mem_erase.mp hm).1
            simp [followerHMatrix_apply, laplacianMatrix_apply, hne.symm]
          rw [herase]
          simp only [followerHMatrix_apply, laplacianMatrix_apply, ↓reduceIte]
          ring
        rw [h0, htail, hH_sum, nodeInDegree_def, Fin.sum_univ_succ]
        ring
      simp_rw [hgraph_k]
      simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Matrix.mul_apply, Matrix.smul_apply,
        smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      · refine Finset.sum_congr rfl fun k _ ↦ by ring
    refine ((hx i t).sub hξ_lin).congr_deriv ?_
    ext r_idx
    have hx_eq : x i t = xTilde t + PiMat i *ᵥ ξ t i.succ := by simp [xTilde]
    have hw_eq : w t = ξ t i.succ - (fun k ↦ compErr t (i, k)) := by
      ext k; simp [compErr]
    have hK₂_eq : -K₂ i = K₁ i * PiMat i + GammaMat i := by
      have h := hK₂ i
      calc -K₂ i = (K₁ i * PiMat i + K₂ i + GammaMat i) - K₂ i := by rw [h, zero_sub]
        _ = K₁ i * PiMat i + GammaMat i := by abel
    have hreg1 : (plant i).A * PiMat i + (plant i).B * GammaMat i + (plant i).E = PiMat i * S :=
      (hreg i).1.symm
    have hB_term : (plant i).B *ᵥ (-K₁ i *ᵥ x i t - K₂ i *ᵥ ξ t i.succ - K₃ i *ᵥ ζ i t) =
        -((plant i).B * K₁ i) *ᵥ xTilde t +
          ((plant i).B * GammaMat i) *ᵥ ξ t i.succ -
          ((plant i).B * K₃ i) *ᵥ ζ i t := by
      have h1 : -K₁ i *ᵥ x i t - K₂ i *ᵥ ξ t i.succ - K₃ i *ᵥ ζ i t =
          -(K₁ i *ᵥ xTilde t) + (-K₂ i - K₁ i * PiMat i) *ᵥ ξ t i.succ - K₃ i *ᵥ ζ i t := by
        simp only [hx_eq, sub_eq_add_neg, Matrix.mulVec_add, Matrix.add_mulVec,
          Matrix.neg_mulVec, Matrix.mulVec_mulVec]
        rw [Matrix.neg_mul, Matrix.neg_mulVec]
        abel
      rw [h1, hK₂_eq, add_sub_cancel_left]
      simp only [sub_eq_add_neg, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
        Matrix.neg_mulVec]
    have hPiS : ((plant i).A * PiMat i) *ᵥ ξ t i.succ +
        ((plant i).B * GammaMat i) *ᵥ ξ t i.succ + (plant i).E *ᵥ ξ t i.succ =
        (PiMat i * S) *ᵥ ξ t i.succ := by
      rw [← Matrix.add_mulVec, ← Matrix.add_mulVec, hreg1]
    have hvec : (plant i).A *ᵥ x i t + (plant i).B *ᵥ u i t + (plant i).E *ᵥ w t -
        ((PiMat i * S) *ᵥ ξ t i.succ +
          (α i • PiMat i) *ᵥ
            (∑ m : Fin N, followerHMatrix G i m • (fun k ↦ compErr t (m, k)))) =
        ((plant i).A - (plant i).B * K₁ i) *ᵥ xTilde t + forcing t := by
      rw [hu i t, hB_term, hx_eq, hw_eq]
      simp only [forcing, Matrix.sub_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub,
        Matrix.neg_mulVec, Matrix.mulVec_mulVec]
      have hsplit : (plant i).A *ᵥ xTilde t + ((plant i).A * PiMat i) *ᵥ ξ t i.succ +
            (-(((plant i).B * K₁ i) *ᵥ xTilde t) + ((plant i).B * GammaMat i) *ᵥ ξ t i.succ -
              ((plant i).B * K₃ i) *ᵥ ζ i t) +
            ((plant i).E *ᵥ ξ t i.succ - (plant i).E *ᵥ fun k ↦ compErr t (i, k)) -
            ((PiMat i * S) *ᵥ ξ t i.succ +
              (α i • PiMat i) *ᵥ
                ∑ m : Fin N, followerHMatrix G i m • fun k ↦ compErr t (m, k)) =
          ((plant i).A *ᵥ xTilde t - ((plant i).B * K₁ i) *ᵥ xTilde t) +
            (((plant i).A * PiMat i) *ᵥ ξ t i.succ +
              ((plant i).B * GammaMat i) *ᵥ ξ t i.succ + (plant i).E *ᵥ ξ t i.succ -
              (PiMat i * S) *ᵥ ξ t i.succ) +
            (-(((plant i).B * K₃ i) *ᵥ ζ i t) - (plant i).E *ᵥ (fun k ↦ compErr t (i, k)) -
              (α i • PiMat i) *ᵥ
                ∑ m : Fin N, followerHMatrix G i m • fun k ↦ compErr t (m, k)) := by abel
      rw [hsplit, hPiS, sub_self, add_zero]
    exact congr_fun hvec r_idx
  have hforcing_cont : Continuous forcing := by
    have hζ_cont : Continuous (ζ i) := continuous_iff_continuousAt.mpr fun t ↦ (hζ i t).continuousAt
    have hcomp_cont : Continuous compErr :=
      continuous_iff_continuousAt.mpr fun t ↦ (hcompErr_deriv t).continuousAt
    have h1 : Continuous fun t ↦ -((plant i).B * K₃ i) *ᵥ ζ i t :=
      continuous_const.matrix_mulVec hζ_cont
    have h2 : Continuous fun t ↦ (plant i).E *ᵥ (fun k ↦ compErr t (i, k)) :=
      continuous_const.matrix_mulVec
        (continuous_pi fun k ↦ (continuous_apply (i, k)).comp hcomp_cont)
    have h3 : Continuous fun t ↦ (α i • PiMat i) *ᵥ
        (∑ m : Fin N, followerHMatrix G i m • (fun k ↦ compErr t (m, k))) := by
      refine continuous_const.matrix_mulVec (continuous_pi fun k ↦ ?_)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hterm_c : ∀ a : Fin N, Continuous fun t ↦ followerHMatrix G i a * compErr t (a, k) :=
        fun a ↦ continuous_const.mul ((continuous_apply (a, k)).comp hcomp_cont)
      refine Finset.induction_on Finset.univ (by simpa using continuous_const) fun a s ha ih ↦ ?_
      simp only [Finset.sum_insert ha]
      exact (hterm_c a).add ih
    exact (h1.sub h2).sub h3
  have hforcing_decay : ∃ C_f γ_f : ℝ, 0 < C_f ∧ 0 < γ_f ∧
      ∀ t : ℝ, 0 ≤ t → ‖forcing t‖ ≤ C_f * Real.exp (-γ_f * t) := by
    let C_ζ := (q : ℝ) * K_z * ‖ζ i 0‖ + 1
    let M₁ := -((plant i).B * K₃ i)
    let M₂ := (plant i).E
    let M₃ := α i • PiMat i
    let B_m : ℝ :=
      (∑ k : Fin q, ‖M₁‖) * C_ζ +
      ((∑ k : Fin q, ‖M₂‖) + (∑ k : Fin q, ‖M₃‖) * (∑ m : Fin N, |followerHMatrix G i m|)) * C₁ + 1
    let γ_f : ℝ := min γ_z γ₁
    have hBf_pos : 0 < B_m := by
      have : 0 ≤ (∑ k : Fin q, ‖M₁‖) * C_ζ := by positivity
      have : 0 ≤ ((∑ k : Fin q, ‖M₂‖) +
          (∑ k : Fin q, ‖M₃‖) * (∑ m : Fin N, |followerHMatrix G i m|)) * C₁ := by positivity
      linarith
    refine ⟨B_m, γ_f, hBf_pos, lt_min hγz hγ₁, fun t ht ↦ ?_⟩
    have hexp_z : Real.exp (-γ_z * t) ≤ Real.exp (-γ_f * t) := by
      gcongr
      exact min_le_left _ _
    have hexp_1 : Real.exp (-γ₁ * t) ≤ Real.exp (-γ_f * t) := by
      gcongr
      exact min_le_right _ _
    have hmul_rect : ∀ {r_dim c_dim : ℕ} (A : Matrix (Fin r_dim) (Fin c_dim) ℝ) (v : Fin c_dim → ℝ),
        ‖A *ᵥ v‖ ≤ (∑ k : Fin c_dim, ‖A‖) * ‖v‖ := by
      intro r_dim c_dim A v
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro r_idx
      calc ‖(A *ᵥ v) r_idx‖ = ‖∑ k : Fin c_dim, A r_idx k * v k‖ := rfl
        _ ≤ ∑ k : Fin c_dim, ‖A r_idx k‖ * ‖v k‖ := by
            simpa [norm_mul] using norm_sum_le Finset.univ (fun k ↦ A r_idx k * v k)
        _ ≤ ∑ _k : Fin c_dim, ‖A‖ * ‖v‖ := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            exact mul_le_mul (Matrix.norm_apply_le_l2_opNorm A r_idx k) (norm_le_pi_norm v k)
              (norm_nonneg _) (norm_nonneg _)
        _ = (∑ k : Fin c_dim, ‖A‖) * ‖v‖ := by rw [Finset.sum_mul]
    have hb1 : ‖M₁ *ᵥ ζ i t‖ ≤ (∑ k : Fin q, ‖M₁‖) * C_ζ * Real.exp (-γ_f * t) := by
      calc ‖M₁ *ᵥ ζ i t‖ ≤ (∑ k : Fin q, ‖M₁‖) * ‖ζ i t‖ := hmul_rect M₁ (ζ i t)
        _ ≤ (∑ k : Fin q, ‖M₁‖) * (C_ζ * Real.exp (-γ_z * t)) := by
            gcongr; exact hζ_bound t ht
        _ ≤ (∑ k : Fin q, ‖M₁‖) * (C_ζ * Real.exp (-γ_f * t)) := by gcongr
        _ = (∑ k : Fin q, ‖M₁‖) * C_ζ * Real.exp (-γ_f * t) := by ring
    have hcomp_m : ∀ m : Fin N, ‖(fun k ↦ compErr t (m, k))‖ ≤ C₁ * Real.exp (-γ_f * t) := by
      intro m
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro k
      exact (norm_le_pi_norm (compErr t) (m, k)).trans
        ((hcomp_bound t ht).trans (mul_le_mul_of_nonneg_left hexp_1 (le_of_lt hC₁)))
    have hb2 : ‖M₂ *ᵥ (fun k ↦ compErr t (i, k))‖ ≤
        (∑ k : Fin q, ‖M₂‖) * C₁ * Real.exp (-γ_f * t) := by
      calc ‖M₂ *ᵥ (fun k ↦ compErr t (i, k))‖
          ≤ (∑ k : Fin q, ‖M₂‖) * ‖(fun k ↦ compErr t (i, k))‖ := hmul_rect M₂ _
        _ ≤ (∑ k : Fin q, ‖M₂‖) * (C₁ * Real.exp (-γ_f * t)) := by
            gcongr; exact hcomp_m i
        _ = (∑ k : Fin q, ‖M₂‖) * C₁ * Real.exp (-γ_f * t) := by ring
    have hb3 : ‖M₃ *ᵥ (∑ m : Fin N, followerHMatrix G i m • (fun k ↦ compErr t (m, k)))‖ ≤
        (∑ k : Fin q, ‖M₃‖) * (∑ m : Fin N, |followerHMatrix G i m|) *
          C₁ * Real.exp (-γ_f * t) := by
      have hsum_m : ‖∑ m : Fin N, followerHMatrix G i m • (fun k ↦ compErr t (m, k))‖ ≤
          (∑ m : Fin N, |followerHMatrix G i m|) * (C₁ * Real.exp (-γ_f * t)) := by
        calc ‖∑ m : Fin N, followerHMatrix G i m • (fun k ↦ compErr t (m, k))‖
            ≤ ∑ m : Fin N, ‖followerHMatrix G i m • (fun k ↦ compErr t (m, k))‖ :=
              norm_sum_le _ _
          _ ≤ ∑ m : Fin N, |followerHMatrix G i m| * (C₁ * Real.exp (-γ_f * t)) := by
              refine Finset.sum_le_sum fun m _ ↦ ?_
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left (hcomp_m m) (abs_nonneg _)
          _ = (∑ m : Fin N, |followerHMatrix G i m|) * (C₁ * Real.exp (-γ_f * t)) := by
              rw [Finset.sum_mul]
      calc ‖M₃ *ᵥ (∑ m : Fin N, followerHMatrix G i m • (fun k ↦ compErr t (m, k)))‖
          ≤ (∑ k : Fin q, ‖M₃‖) *
              ‖∑ m : Fin N, followerHMatrix G i m • (fun k ↦ compErr t (m, k))‖ :=
            hmul_rect M₃ _
        _ ≤ (∑ k : Fin q, ‖M₃‖) *
              ((∑ m : Fin N, |followerHMatrix G i m|) * (C₁ * Real.exp (-γ_f * t))) := by
            gcongr
        _ = (∑ k : Fin q, ‖M₃‖) * (∑ m : Fin N, |followerHMatrix G i m|) * C₁ *
              Real.exp (-γ_f * t) := by ring
    calc ‖forcing t‖
        ≤ ‖M₁ *ᵥ ζ i t - M₂ *ᵥ (fun k ↦ compErr t (i, k))‖ +
            ‖M₃ *ᵥ (∑ m : Fin N, followerHMatrix G i m • (fun k ↦ compErr t (m, k)))‖ :=
          norm_sub_le _ _
      _ ≤ (‖M₁ *ᵥ ζ i t‖ + ‖M₂ *ᵥ (fun k ↦ compErr t (i, k))‖) +
            ‖M₃ *ᵥ (∑ m : Fin N, followerHMatrix G i m • (fun k ↦ compErr t (m, k)))‖ :=
          add_le_add_left (norm_sub_le _ _) _
      _ ≤ (∑ k : Fin q, ‖M₁‖) * C_ζ * Real.exp (-γ_f * t) +
            (∑ k : Fin q, ‖M₂‖) * C₁ * Real.exp (-γ_f * t) +
            (∑ k : Fin q, ‖M₃‖) * (∑ m : Fin N, |followerHMatrix G i m|) * C₁ *
              Real.exp (-γ_f * t) := by gcongr
      _ ≤ B_m * Real.exp (-γ_f * t) := by
          have hexp_pos : 0 < Real.exp (-γ_f * t) := Real.exp_pos _
          dsimp [B_m]
          nlinarith
  have hxTilde_tendsto : Tendsto xTilde atTop (nhds 0) :=
    tendsto_zero_of_hasDerivAt_hurwitz_forced (hK₁ i) hxTilde_deriv hforcing_cont hforcing_decay
  have he_eq : ∀ t : ℝ, e i t =
      ((plant i).C - (plant i).D * K₁ i) *ᵥ xTilde t -
        ((plant i).D * K₃ i) *ᵥ ζ i t + (plant i).F *ᵥ (fun k ↦ compErr t (i, k)) := by
    intro t
    have hx_eq : x i t = xTilde t + PiMat i *ᵥ ξ t i.succ := by simp [xTilde]
    have hw_eq : w t = ξ t i.succ - (fun k ↦ compErr t (i, k)) := by
      ext k; simp [compErr]
    have hK₂_eq : -K₂ i = K₁ i * PiMat i + GammaMat i := by
      have h := hK₂ i
      calc -K₂ i = (K₁ i * PiMat i + K₂ i + GammaMat i) - K₂ i := by rw [h, zero_sub]
        _ = K₁ i * PiMat i + GammaMat i := by abel
    have hreg2 : (plant i).C * PiMat i + (plant i).D * GammaMat i - (plant i).F = 0 :=
      (hreg i).2.symm
    have hD_term : (plant i).D *ᵥ (-K₁ i *ᵥ x i t - K₂ i *ᵥ ξ t i.succ - K₃ i *ᵥ ζ i t) =
        -((plant i).D * K₁ i) *ᵥ xTilde t +
          ((plant i).D * GammaMat i) *ᵥ ξ t i.succ -
          ((plant i).D * K₃ i) *ᵥ ζ i t := by
      have h1 : -K₁ i *ᵥ x i t - K₂ i *ᵥ ξ t i.succ - K₃ i *ᵥ ζ i t =
          -(K₁ i *ᵥ xTilde t) + (-K₂ i - K₁ i * PiMat i) *ᵥ ξ t i.succ - K₃ i *ᵥ ζ i t := by
        simp only [hx_eq, sub_eq_add_neg, Matrix.mulVec_add, Matrix.add_mulVec,
          Matrix.neg_mulVec, Matrix.mulVec_mulVec]
        rw [Matrix.neg_mul, Matrix.neg_mulVec]
        abel
      rw [h1, hK₂_eq, add_sub_cancel_left]
      simp only [sub_eq_add_neg, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
        Matrix.neg_mulVec]
    have hF_zero : ((plant i).C * PiMat i) *ᵥ ξ t i.succ +
        ((plant i).D * GammaMat i) *ᵥ ξ t i.succ - (plant i).F *ᵥ ξ t i.succ = 0 := by
      rw [← Matrix.add_mulVec, ← Matrix.sub_mulVec, hreg2, Matrix.zero_mulVec]
    rw [he i t, hu i t, hD_term, hx_eq, hw_eq]
    simp only [Matrix.sub_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.neg_mulVec,
      Matrix.mulVec_mulVec]
    have hsplit : (plant i).C *ᵥ xTilde t + ((plant i).C * PiMat i) *ᵥ ξ t i.succ +
          (-(((plant i).D * K₁ i) *ᵥ xTilde t) + ((plant i).D * GammaMat i) *ᵥ ξ t i.succ -
            ((plant i).D * K₃ i) *ᵥ ζ i t) -
          ((plant i).F *ᵥ ξ t i.succ - (plant i).F *ᵥ fun k ↦ compErr t (i, k)) =
        ((plant i).C *ᵥ xTilde t - ((plant i).D * K₁ i) *ᵥ xTilde t) +
          (((plant i).C * PiMat i) *ᵥ ξ t i.succ +
            ((plant i).D * GammaMat i) *ᵥ ξ t i.succ - (plant i).F *ᵥ ξ t i.succ) -
          ((plant i).D * K₃ i) *ᵥ ζ i t + (plant i).F *ᵥ fun k ↦ compErr t (i, k) := by abel
    rw [hsplit, hF_zero, add_zero]
  have hcomp_i_tendsto : Tendsto (fun t k ↦ compErr t (i, k)) atTop (nhds 0) := by
    rw [tendsto_pi_nhds]
    intro k
    exact (tendsto_pi_nhds.mp hcomp_tendsto) (i, k)
  have ht_x : Tendsto (fun t ↦ ((plant i).C - (plant i).D * K₁ i) *ᵥ xTilde t) atTop (nhds 0) := by
    have hcont : Continuous fun v : Fin (n i) → ℝ ↦ ((plant i).C - (plant i).D * K₁ i) *ᵥ v :=
      continuous_const.matrix_mulVec continuous_id
    have h0 : ((plant i).C - (plant i).D * K₁ i) *ᵥ (0 : Fin (n i) → ℝ) = 0 := Matrix.mulVec_zero _
    rw [← h0]
    exact hcont.continuousAt.tendsto.comp hxTilde_tendsto
  have ht_z : Tendsto (fun t ↦ ((plant i).D * K₃ i) *ᵥ ζ i t) atTop (nhds 0) := by
    have hcont : Continuous fun v : Fin q → ℝ ↦ ((plant i).D * K₃ i) *ᵥ v :=
      continuous_const.matrix_mulVec continuous_id
    have h0 : ((plant i).D * K₃ i) *ᵥ (0 : Fin q → ℝ) = 0 := Matrix.mulVec_zero _
    rw [← h0]
    exact hcont.continuousAt.tendsto.comp hζ_tendsto
  have ht_c : Tendsto (fun t ↦ (plant i).F *ᵥ (fun k ↦ compErr t (i, k))) atTop (nhds 0) := by
    have hcont : Continuous fun v : Fin q → ℝ ↦ (plant i).F *ᵥ v :=
      continuous_const.matrix_mulVec continuous_id
    have h0 : (plant i).F *ᵥ (0 : Fin q → ℝ) = 0 := Matrix.mulVec_zero _
    rw [← h0]
    exact hcont.continuousAt.tendsto.comp hcomp_i_tendsto
  have htot : Tendsto (fun t ↦ ((plant i).C - (plant i).D * K₁ i) *ᵥ xTilde t -
      ((plant i).D * K₃ i) *ᵥ ζ i t + (plant i).F *ᵥ (fun k ↦ compErr t (i, k)))
      atTop (nhds (0 - 0 + 0)) :=
    (ht_x.sub ht_z).add ht_c
  have he_fn : e i = fun t ↦ ((plant i).C - (plant i).D * K₁ i) *ᵥ xTilde t -
      ((plant i).D * K₃ i) *ᵥ ζ i t + (plant i).F *ᵥ (fun k ↦ compErr t (i, k)) :=
    funext he_eq
  rw [he_fn]
  simpa using htot

end OutputSynchronization

end Papers.arxiv_2011_05663
