module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clauson Carvalho da Silva, Christian
   Lessig, "Variational symplectic diagonally implicit Runge-Kutta methods for isospectral
   systems", arXiv:2112.13721v1, https://arxiv.org/abs/2112.13721v1, DOI:
   https://doi.org/10.1007/s10543-022-00932-0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_13721.CayleySDIRK
public import Papers.arxiv_2112_13721.ErrataVariational
public import Papers.arxiv_2112_13721.RigidBody
public import Papers.arxiv_2112_13721.VariationalSDIRK

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

/-!
# Section 4 Coadjoint Agreement, Similarity Invariants & Gawlik Comparison (`arXiv:2112.13721`)

Continuation of Section 4 (`variational.tex`, lines 42--48 and
199--234) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

1. **Quadratic Lie group full-step coadjoint update & Section 3 agreement**: equivalence of the
   discrete Euler--Poincar\'e equations with `IsStaggeredCayleyStep` (`CayleySDIRK`), and full-step
   coadjoint formula `eq:rk:variational:full_points`.
2. **Continuous vs. discrete similarity invariants**: global constancy of `(g_nᴴ)⁻¹ μ_n g_nᴴ`
   (specializing to `g_n μ_n g_n⁻¹` on unitary/orthogonal groups) and continuous similarity
   invariance along Lie--Poisson / Euler--Poincar\'e flows.
3. **Gawlik et al. half-step comparison**: equivalence of the 1-stage midpoint discrete
   Euler--Poincar\'e scheme with `eq:gawlik:update`, and a concrete positive-definite 3D rigid-body
   counterexample proving non-isospectrality of the half-step trajectory.

## Main declarations
* Quadratic full-step update & Section 3 agreement: `staggeredIntermMomenta`,
  `quadratic_projected_cayley_ep_iff`, `unprojectedCayleyDiscreteEP_iff_staggeredAlgorithm`,
  `unprojectedCayleyDiscreteEP_iff_isStaggeredCayleyStep`,
  `staggeredIntermMomenta_last_eq_coadjointAction`.
* Similarity invariants: `discrete_coadjoint_similarity_step_iff`,
  `discrete_coadjoint_similarity_invariant`, `continuous_similarity_invariant_of_liePoisson`.
* Gawlik comparison: `IsGawlikHalfStepUpdate`, `gawlikHalfStep_eq_midpoint_discreteEP`,
  `gawlikHalfStep_iff_matrix_eq`, `gawlikInertiaInv`, `gawlikInertiaInv_posDef`,
  `gawlik_rigidBody_not_isospectral`.

## Source correspondence
* `variational.tex`: lines 42--48 (`eq:rk:variational:full_points`
  and equivalence with Section 3), lines 199--216 (continuous vs. discrete similarity remark),
  lines 218--234 (`\label{remark:connection:gawlik}` and `eq:gawlik:update`).

## Formalization notes
* `variational.tex:212`: general coadjoint invariant `(g_nᴴ)⁻¹ μ_n g_nᴴ` repaired per Erratum 4c
  (`Papers.«arxiv-2112.13721».ErrataVariational`), specializing to `g_n μ_n g_n⁻¹` on unitary
  groups (`discrete_coadjoint_similarity_invariant`).
* `variational.tex:202-209`: Euler--Poincar\'e sign `μ' = -⁅ξ, μ⁆` repaired per Erratum 5
  (`continuous_similarity_invariant_of_liePoisson`).
-/

public section

namespace Papers.arxiv_2112_13721

open Filter Matrix Topology
open scoped Matrix Matrix.Norms.Frobenius

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Quadratic Lie Group Full-Step Update & Section 3 Agreement -/

section QuadraticFullStep

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] {N s : ℕ}

/-- Reconstructed staggered intermediate momentum sequence `μ_{m, r_k}`. -/
noncomputable def staggeredIntermMomenta (h : ℝ) (b : Fin s → ℝ) (hs : 0 < s)
    (B : Matrix n n 𝕜 → Matrix n n 𝕜) (μ : Fin N → Fin s → Matrix n n 𝕜)
    (m : Fin N) (r : Fin (s + 1)) : Matrix n n 𝕜 :=
  Fin.cases (dScaledCayleyInv ((h * b ⟨0, hs⟩) • B (μ m ⟨0, hs⟩)) (μ m ⟨0, hs⟩))
    (fun i ↦ dScaledCayleyInv (-(h * b i) • B (μ m i)) (μ m i)) r

/-- Definitional unfolding of `staggeredIntermMomenta`. -/
theorem staggeredIntermMomenta_def (h : ℝ) (b : Fin s → ℝ) (hs : 0 < s)
    (B : Matrix n n 𝕜 → Matrix n n 𝕜) (μ : Fin N → Fin s → Matrix n n 𝕜)
    (m : Fin N) (r : Fin (s + 1)) :
    staggeredIntermMomenta h b hs B μ m r =
      Fin.cases (dScaledCayleyInv ((h * b ⟨0, hs⟩) • B (μ m ⟨0, hs⟩)) (μ m ⟨0, hs⟩))
        (fun i ↦ dScaledCayleyInv (-(h * b i) • B (μ m i)) (μ m i)) r := by rfl

/-- Initial value of `staggeredIntermMomenta` at stage `0`. -/
@[simp, grind =]
theorem staggeredIntermMomenta_zero (h : ℝ) (b : Fin s → ℝ) (hs : 0 < s)
    (B : Matrix n n 𝕜 → Matrix n n 𝕜) (μ : Fin N → Fin s → Matrix n n 𝕜) (m : Fin N) :
    staggeredIntermMomenta h b hs B μ m 0 =
      dScaledCayleyInv ((h * b ⟨0, hs⟩) • B (μ m ⟨0, hs⟩)) (μ m ⟨0, hs⟩) := by rfl

/-- Successor value of `staggeredIntermMomenta` at stage `i.succ`. -/
@[simp, grind =]
theorem staggeredIntermMomenta_succ (h : ℝ) (b : Fin s → ℝ) (hs : 0 < s)
    (B : Matrix n n 𝕜 → Matrix n n 𝕜) (μ : Fin N → Fin s → Matrix n n 𝕜)
    (m : Fin N) (i : Fin s) :
    staggeredIntermMomenta h b hs B μ m i.succ =
      dScaledCayleyInv (-(h * b i) • B (μ m i)) (μ m i) := by rfl

/-- On `quadraticLieSubalgebra J`, projected and unprojected Cayley discrete Euler--Poincar\'e
equations coincide. -/
theorem quadratic_projected_cayley_ep_iff (hs : 0 < s) (J : Matrix n n 𝕜) (h : ℝ)
    (b : Fin s → ℝ) (B : Matrix n n 𝕜 → Matrix n n 𝕜) (μ : Fin N → Fin s → Matrix n n 𝕜)
    (hμ_mem : ∀ m i, μ m i ∈ quadraticLieSubalgebra J)
    (hB_mem : ∀ m i, B (μ m i) ∈ quadraticLieSubalgebra J) :
    ((∀ (m : Fin N) (i : Fin s) (hi : i.1 + 1 < s),
      frobeniusProj (quadraticLieSubalgebra J)
          (dScaledCayleyInv ((h * b ⟨i.1 + 1, hi⟩) • B (μ m ⟨i.1 + 1, hi⟩)) (μ m ⟨i.1 + 1, hi⟩)) =
        frobeniusProj (quadraticLieSubalgebra J)
          (dScaledCayleyInv (-(h * b i) • B (μ m i)) (μ m i))) ∧
    (∀ (m : Fin N) (hm : m.1 + 1 < N),
      frobeniusProj (quadraticLieSubalgebra J)
          (dScaledCayleyInv ((h * b ⟨0, hs⟩) • B (μ ⟨m.1 + 1, hm⟩ ⟨0, hs⟩))
            (μ ⟨m.1 + 1, hm⟩ ⟨0, hs⟩)) =
        frobeniusProj (quadraticLieSubalgebra J)
          (dScaledCayleyInv (-(h * b ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩) •
            B (μ m ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩))
            (μ m ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩)))) ↔
    (∀ (m : Fin N) (i : Fin s) (hi : i.1 + 1 < s),
      dScaledCayleyInv ((h * b ⟨i.1 + 1, hi⟩) • B (μ m ⟨i.1 + 1, hi⟩)) (μ m ⟨i.1 + 1, hi⟩) =
        dScaledCayleyInv (-(h * b i) • B (μ m i)) (μ m i)) ∧
    (∀ (m : Fin N) (hm : m.1 + 1 < N),
      dScaledCayleyInv ((h * b ⟨0, hs⟩) • B (μ ⟨m.1 + 1, hm⟩ ⟨0, hs⟩))
          (μ ⟨m.1 + 1, hm⟩ ⟨0, hs⟩) =
        dScaledCayleyInv (-(h * b ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩) •
          B (μ m ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩))
          (μ m ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩)) := by
  have hp (m) (i) (c : ℝ) :
      frobeniusProj (quadraticLieSubalgebra J) (dScaledCayleyInv (c • B (μ m i)) (μ m i)) =
        dScaledCayleyInv (c • B (μ m i)) (μ m i) :=
    (Matrix.frobeniusProj_eq_self_iff _).mpr (Matrix.dScaledCayleyInv_mem_quadraticLieSubalgebra
      ((quadraticLieSubalgebra J).smul_mem _ (hB_mem m i)) (hμ_mem m i))
  simp_rw [hp]

/-- Equivalence between unprojected Cayley discrete Euler--Poincar\'e equations and the staggered
SDIRK algorithm. -/
theorem unprojectedCayleyDiscreteEP_iff_staggeredAlgorithm (hs : 0 < s)
    (h : ℝ) (b : Fin s → ℝ) (B : Matrix n n 𝕜 → Matrix n n 𝕜) (μ : Fin N → Fin s → Matrix n n 𝕜) :
    ((∀ (m : Fin N) (i : Fin s) (hi : i.1 + 1 < s),
      dScaledCayleyInv ((h * b ⟨i.1 + 1, hi⟩) • B (μ m ⟨i.1 + 1, hi⟩)) (μ m ⟨i.1 + 1, hi⟩) =
        dScaledCayleyInv (-(h * b i) • B (μ m i)) (μ m i)) ∧
    (∀ (m : Fin N) (hm : m.1 + 1 < N),
      dScaledCayleyInv ((h * b ⟨0, hs⟩) • B (μ ⟨m.1 + 1, hm⟩ ⟨0, hs⟩)) (μ ⟨m.1 + 1, hm⟩ ⟨0, hs⟩) =
        dScaledCayleyInv (-(h * b ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩) •
          B (μ m ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩)) (μ m ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩))) ↔
    let μ_r := staggeredIntermMomenta h b hs B μ
    (∀ (m : Fin N) (i : Fin s),
      μ_r m i.castSucc = dScaledCayleyInv ((h * b i) • B (μ m i)) (μ m i) ∧
      μ_r m i.succ = dScaledCayleyInv (-(h * b i) • B (μ m i)) (μ m i)) ∧
    IsMacroContinuous μ_r := by
  dsimp only
  rw [isMacroContinuous_iff]
  have hlast : (Fin.last s : Fin (s + 1)) = (⟨s - 1, Nat.sub_lt hs zero_lt_one⟩ : Fin s).succ :=
    Fin.ext (by simp; omega)
  refine ⟨fun ⟨hwithin, hcross⟩ ↦ ⟨fun m i ↦ ⟨?_, staggeredIntermMomenta_succ h b hs B μ m i⟩,
      fun m hm ↦ ?_⟩,
    fun ⟨halg, hcont⟩ ↦ ⟨fun m i hi ↦ ?_, fun m hm ↦ ?_⟩⟩
  · by_cases hi0 : i.1 = 0
    · rw [show i.castSucc = 0 from Fin.ext hi0, staggeredIntermMomenta_zero,
        show i = ⟨0, hs⟩ from Fin.ext hi0]
    · have hi' : (i.1 - 1) + 1 < s := by omega
      rw [show i.castSucc = (⟨i.1 - 1, by omega⟩ : Fin s).succ from Fin.ext (by simp; omega),
        staggeredIntermMomenta_succ, ← hwithin m ⟨i.1 - 1, by omega⟩ hi',
        show (⟨(⟨i.1 - 1, by omega⟩ : Fin s).1 + 1, hi'⟩ : Fin s) = i from Fin.ext (by simp; omega)]
  · rw [staggeredIntermMomenta_zero, hlast, staggeredIntermMomenta_succ]; exact hcross m hm
  · rw [← (halg m ⟨i.1 + 1, hi⟩).1,
      show (⟨i.1 + 1, hi⟩ : Fin s).castSucc = i.succ from Fin.ext rfl, (halg m i).2]
  · rw [← staggeredIntermMomenta_zero, ← staggeredIntermMomenta_succ, ← hlast]; exact hcont m hm

/-- Direct bridge between the unprojected Cayley discrete Euler--Poincar\'e equations of Section 4
and Section 3's `IsStaggeredCayleyStep` on every macro-step `m : Fin N`. -/
theorem unprojectedCayleyDiscreteEP_iff_isStaggeredCayleyStep (hs : 0 < s)
    (h : ℝ) (b : Fin s → ℝ) (B : Matrix n n 𝕜 → Matrix n n 𝕜) (μ : Fin N → Fin s → Matrix n n 𝕜) :
    ((∀ (m : Fin N) (i : Fin s) (hi : i.1 + 1 < s),
      dScaledCayleyInv ((h * b ⟨i.1 + 1, hi⟩) • B (μ m ⟨i.1 + 1, hi⟩)) (μ m ⟨i.1 + 1, hi⟩) =
        dScaledCayleyInv (-(h * b i) • B (μ m i)) (μ m i)) ∧
    (∀ (m : Fin N) (hm : m.1 + 1 < N),
      dScaledCayleyInv ((h * b ⟨0, hs⟩) • B (μ ⟨m.1 + 1, hm⟩ ⟨0, hs⟩)) (μ ⟨m.1 + 1, hm⟩ ⟨0, hs⟩) =
        dScaledCayleyInv (-(h * b ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩) •
          B (μ m ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩)) (μ m ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩))) ↔
    let μ_r := staggeredIntermMomenta h b hs B μ
    (∀ m : Fin N, IsStaggeredCayleyStep b B h (μ_r m 0) (μ_r m) (μ m)) ∧
    IsMacroContinuous μ_r := by
  rw [unprojectedCayleyDiscreteEP_iff_staggeredAlgorithm hs h b B μ]
  dsimp only
  refine and_congr_left fun _ ↦ forall_congr' fun m ↦ ?_
  rw [isStaggeredCayleyStep_iff]
  exact ⟨fun h ↦ ⟨rfl, h⟩, fun h ↦ h.2⟩

private lemma scaledCayley_conj_dScaledCayleyInv_eq {X w : Matrix n n 𝕜}
    (hsub : IsUnit (1 - (1 / 2 : ℝ) • X)) (hadd : IsUnit (1 + (1 / 2 : ℝ) • X)) :
    scaledCayley X * dScaledCayleyInv X w * (scaledCayley X)⁻¹ = dScaledCayleyInv (-X) w := by
  have hdsub := (Matrix.isUnit_iff_isUnit_det _).mp hsub
  have hdadd := (Matrix.isUnit_iff_isUnit_det _).mp hadd
  have hinv : (scaledCayley X)⁻¹ = (1 + (1 / 2 : ℝ) • X)⁻¹ * (1 - (1 / 2 : ℝ) • X) := by
    rw [← Matrix.scaledCayley_neg hsub hadd, Matrix.scaledCayley_def, smul_neg,
      sub_neg_eq_add, ← sub_eq_add_neg]
  have hcomm : (1 + (1 / 2 : ℝ) • X) * (1 - (1 / 2 : ℝ) • X) =
      (1 - (1 / 2 : ℝ) • X) * (1 + (1 / 2 : ℝ) • X) := by
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub, smul_smul]; abel
  rw [hinv, Matrix.scaledCayley_def, Matrix.dScaledCayleyInv_def, Matrix.dScaledCayleyInv_def,
    smul_neg, sub_neg_eq_add, ← sub_eq_add_neg]
  calc (1 - (1 / 2 : ℝ) • X)⁻¹ * (1 + (1 / 2 : ℝ) • X) *
        ((1 - (1 / 2 : ℝ) • X) * w * (1 + (1 / 2 : ℝ) • X)) *
        ((1 + (1 / 2 : ℝ) • X)⁻¹ * (1 - (1 / 2 : ℝ) • X))
      = (1 - (1 / 2 : ℝ) • X)⁻¹ * ((1 + (1 / 2 : ℝ) • X) * (1 - (1 / 2 : ℝ) • X)) * w *
          ((1 + (1 / 2 : ℝ) • X) * (1 + (1 / 2 : ℝ) • X)⁻¹) * (1 - (1 / 2 : ℝ) • X) := by
          simp only [Matrix.mul_assoc]
    _ = ((1 - (1 / 2 : ℝ) • X)⁻¹ * (1 - (1 / 2 : ℝ) • X)) *
          (1 + (1 / 2 : ℝ) • X) * w * (1 - (1 / 2 : ℝ) • X) := by
          rw [mul_nonsing_inv _ hdadd, Matrix.mul_one, hcomm]; simp only [Matrix.mul_assoc]
    _ = (1 + (1 / 2 : ℝ) • X) * w * (1 - (1 / 2 : ℝ) • X) := by
          rw [nonsing_inv_mul _ hdsub, Matrix.one_mul]

/-- Full-step coadjoint update and isospectrality for staggered quadratic Lie group SDIRK steps. -/
theorem staggeredIntermMomenta_last_eq_coadjointAction (hs : 0 < s)
    (J : Matrix n n 𝕜) (h : ℝ) (b : Fin s → ℝ)
    (B : Matrix n n 𝕜 → Matrix n n 𝕜) (μ : Fin N → Fin s → Matrix n n 𝕜)
    (hB_mem : ∀ m i, B (μ m i) ∈ quadraticLieSubalgebra J)
    (hsub : ∀ m i, IsUnit (1 - (1 / 2 : ℝ) • ((h * b i) • B (μ m i))))
    (hadd : ∀ m i, IsUnit (1 + (1 / 2 : ℝ) • ((h * b i) • B (μ m i))))
    (m : Fin N)
    (halg : ∀ i : Fin s,
      staggeredIntermMomenta h b hs B μ m i.castSucc =
        dScaledCayleyInv ((h * b i) • B (μ m i)) (μ m i) ∧
      staggeredIntermMomenta h b hs B μ m i.succ =
        dScaledCayleyInv (-(h * b i) • B (μ m i)) (μ m i))
    (hμ0_mem : staggeredIntermMomenta h b hs B μ m 0 ∈ quadraticLieSubalgebra J) :
    let Q_m : Matrix n n 𝕜 := stageProd (fun i ↦ scaledCayley ((h * b i) • (B (μ m i))ᴴ))
    let C_m : Fin s → Matrix n n 𝕜 := fun i ↦ scaledCayley ((h * b i) • B (μ m i))
    Q_mᴴ = stageProdRev C_m ∧
    staggeredIntermMomenta h b hs B μ m (Fin.last s) =
      Q_mᴴ * staggeredIntermMomenta h b hs B μ m 0 * (Q_mᴴ)⁻¹ ∧
    staggeredIntermMomenta h b hs B μ m (Fin.last s) =
      stageProdRev C_m * staggeredIntermMomenta h b hs B μ m 0 * stageProd (fun i ↦ (C_m i)⁻¹) ∧
    IsSimilarTo (staggeredIntermMomenta h b hs B μ m (Fin.last s))
      (staggeredIntermMomenta h b hs B μ m 0) ∧
    staggeredIntermMomenta h b hs B μ m (Fin.last s) ∈ quadraticLieSubalgebra J := by
  intro Q_m C_m
  have hQ_conj : Q_mᴴ = stageProdRev C_m := by
    dsimp only [Q_m, C_m]; rw [stageProd_conjTranspose]; congr 1; ext i
    rw [Matrix.scaledCayley_conjTranspose]; congr 1; ext a b'; simp [star_smul]
  have hstep_conj (i : Fin s) : staggeredIntermMomenta h b hs B μ m i.succ =
      C_m i * staggeredIntermMomenta h b hs B μ m i.castSucc * (C_m i)⁻¹ := by
    rw [(halg i).2, (halg i).1, neg_smul]
    exact (scaledCayley_conj_dScaledCayleyInv_eq (hsub m i) (hadd m i)).symm
  have hprod_ind (k : Fin (s + 1)) : staggeredIntermMomenta h b hs B μ m k =
      stageProdRev (fun i : Fin k.1 ↦
          C_m ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_lt_succ k.2)⟩) *
        staggeredIntermMomenta h b hs B μ m 0 *
        (stageProdRev (fun i : Fin k.1 ↦
          C_m ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_lt_succ k.2)⟩))⁻¹ := by
    induction k using Fin.induction with
    | zero => simp
    | succ i ih =>
        rw [hstep_conj i, ih]; dsimp only [Fin.val_succ]
        have hrev := stageProdRev_castSucc (fun j : Fin (i.1 + 1) ↦
          C_m ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_lt_succ i.succ.2)⟩)
        rw [show (⟨(Fin.last i.1).1,
            Nat.lt_of_lt_of_le (Fin.last i.1).2 (Nat.le_of_lt_succ i.succ.2)⟩ : Fin s) = i from
          Fin.ext (Fin.val_last i.1)] at hrev
        rw [hrev, Matrix.mul_inv_rev]; simp only [Matrix.mul_assoc]; rfl
  have hlast_rev : staggeredIntermMomenta h b hs B μ m (Fin.last s) =
      stageProdRev C_m * staggeredIntermMomenta h b hs B μ m 0 * (stageProdRev C_m)⁻¹ :=
    hprod_ind (Fin.last s)
  have huC (i : Fin s) : IsUnit (C_m i) := isUnit_scaledCayley (hsub m i) (hadd m i)
  have huRev : IsUnit (stageProdRev C_m) := isUnit_stageProdRev huC
  have hG_mem : huRev.unit ∈ quadraticSubgroup J := stageProdRev_mem_quadraticSubgroup huC fun i ↦
    Matrix.scaledCayley_mem_quadraticSubgroup
      ((quadraticLieSubalgebra J).smul_mem _ (hB_mem m i)) (hsub m i) (hadd m i)
  have hlie_mem := Matrix.mem_quadraticLieSubalgebra_ad_conj hG_mem hμ0_mem
  rw [IsUnit.unit_spec, show ((huRev.unit⁻¹ : GL n 𝕜) : Matrix n n 𝕜) = (stageProdRev C_m)⁻¹ from
    by rw [Matrix.coe_units_inv]; rfl, ← hlast_rev] at hlie_mem
  exact ⟨hQ_conj, by rw [hQ_conj]; exact hlast_rev,
    by rw [hlast_rev, stageProd_inv_eq_stageProdRev_inv huC],
    (isSimilarTo_iff _ _).mpr ⟨stageProdRev C_m, huRev, hlast_rev⟩, hlie_mem⟩

end QuadraticFullStep

/-! ### 2. Continuous vs. Discrete Similarity Invariants -/

section SimilarityInvariants

attribute [local instance 1050] Matrix.frobeniusTopologicalSpace

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- One-step equivalence between `μ_{n+1} = Q_nᴴ * μ_n * (Q_nᴴ)⁻¹` and the coadjoint invariant. -/
theorem discrete_coadjoint_similarity_step_iff {g₀ g₁ Q μ₀ μ₁ : Matrix n n 𝕜}
    (hg₀ : IsUnit g₀) (hQ : IsUnit Q) (hg₁ : g₁ = g₀ * Q) :
    μ₁ = Qᴴ * μ₀ * (Qᴴ)⁻¹ ↔ (g₁ᴴ)⁻¹ * μ₁ * g₁ᴴ = (g₀ᴴ)⁻¹ * μ₀ * g₀ᴴ := by
  have hd_g₀ : IsUnit (g₀ᴴ).det := by
    rw [Matrix.det_conjTranspose]; exact ((Matrix.isUnit_iff_isUnit_det _).mp hg₀).star
  have hd_Q : IsUnit (Qᴴ).det := by
    rw [Matrix.det_conjTranspose]; exact ((Matrix.isUnit_iff_isUnit_det _).mp hQ).star
  refine ⟨fun h ↦ by subst h hg₁; exact erratum4_conjTranspose_similarity_repaired hQ,
    fun hinv ↦ ?_⟩
  subst hg₁
  have hconj := congrArg (fun M ↦ Qᴴ * g₀ᴴ * M * ((g₀ᴴ)⁻¹ * (Qᴴ)⁻¹)) hinv
  have hL : Qᴴ * g₀ᴴ * (((g₀ * Q)ᴴ)⁻¹ * μ₁ * (g₀ * Q)ᴴ) * ((g₀ᴴ)⁻¹ * (Qᴴ)⁻¹) = μ₁ := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_inv_rev]
    calc Qᴴ * g₀ᴴ * ((g₀ᴴ)⁻¹ * (Qᴴ)⁻¹ * μ₁ * (Qᴴ * g₀ᴴ)) * ((g₀ᴴ)⁻¹ * (Qᴴ)⁻¹)
        = Qᴴ * (g₀ᴴ * (g₀ᴴ)⁻¹) * (Qᴴ)⁻¹ * μ₁ * Qᴴ * (g₀ᴴ * (g₀ᴴ)⁻¹) * (Qᴴ)⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = (Qᴴ * (Qᴴ)⁻¹) * μ₁ * (Qᴴ * (Qᴴ)⁻¹) := by
            rw [mul_nonsing_inv _ hd_g₀, Matrix.mul_one, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = μ₁ := by rw [mul_nonsing_inv _ hd_Q, Matrix.one_mul, Matrix.mul_one]
  have hR : Qᴴ * g₀ᴴ * ((g₀ᴴ)⁻¹ * μ₀ * g₀ᴴ) * ((g₀ᴴ)⁻¹ * (Qᴴ)⁻¹) = Qᴴ * μ₀ * (Qᴴ)⁻¹ := by
    calc Qᴴ * g₀ᴴ * ((g₀ᴴ)⁻¹ * μ₀ * g₀ᴴ) * ((g₀ᴴ)⁻¹ * (Qᴴ)⁻¹)
        = Qᴴ * (g₀ᴴ * (g₀ᴴ)⁻¹) * μ₀ * (g₀ᴴ * (g₀ᴴ)⁻¹) * (Qᴴ)⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = Qᴴ * μ₀ * (Qᴴ)⁻¹ := by rw [mul_nonsing_inv _ hd_g₀, Matrix.mul_one, Matrix.mul_one]
  rwa [hL, hR] at hconj

/-- Multi-step discrete coadjoint similarity invariant and its unitary specialization. -/
theorem discrete_coadjoint_similarity_invariant (g μ Q : ℕ → Matrix n n 𝕜)
    (hg0 : IsUnit (g 0)) (hQ : ∀ m, IsUnit (Q m))
    (hg_step : ∀ m, g (m + 1) = g m * Q m)
    (hμ_step : ∀ m, μ (m + 1) = (Q m)ᴴ * μ m * ((Q m)ᴴ)⁻¹) (m : ℕ) :
    ((g m)ᴴ)⁻¹ * μ m * (g m)ᴴ = ((g 0)ᴴ)⁻¹ * μ 0 * (g 0)ᴴ ∧
      IsSimilarTo (μ m) (μ 0) ∧
      (g 0 ∈ Matrix.unitaryGroup n 𝕜 → (∀ k, Q k ∈ Matrix.unitaryGroup n 𝕜) →
        g m * μ m * (g m)⁻¹ = g 0 * μ 0 * (g 0)⁻¹) := by
  have hgu (k : ℕ) : IsUnit (g k) := by
    induction k with | zero => exact hg0 | succ k ih => rw [hg_step k]; exact ih.mul (hQ k)
  have hinv : ((g m)ᴴ)⁻¹ * μ m * (g m)ᴴ = ((g 0)ᴴ)⁻¹ * μ 0 * (g 0)ᴴ := by
    induction m with
    | zero => rfl
    | succ k ih =>
        exact ((discrete_coadjoint_similarity_step_iff (hgu k) (hQ k) (hg_step k)).mp
          (hμ_step k)).trans ih
  have hsim : IsSimilarTo (μ m) (μ 0) := by
    clear hinv; induction m with
    | zero => exact isSimilarTo_refl _
    | succ k ih =>
        have hd_Q : IsUnit (Q k)ᴴ.det := by
          rw [Matrix.det_conjTranspose]; exact ((Matrix.isUnit_iff_isUnit_det _).mp (hQ k)).star
        exact isSimilarTo_trans ((isSimilarTo_iff _ _).mpr
          ⟨(Q k)ᴴ, (Matrix.isUnit_iff_isUnit_det _).mpr hd_Q, hμ_step k⟩) ih
  refine ⟨hinv, hsim, fun hg0_u hQ_u ↦ ?_⟩
  have hgu_mem (k : ℕ) : g k ∈ Matrix.unitaryGroup n 𝕜 := by
    induction k with
    | zero => exact hg0_u
    | succ k ih => rw [hg_step k]; exact Submonoid.mul_mem _ ih (hQ_u k)
  have hct_inv {U : Matrix n n 𝕜} (hU : U ∈ Matrix.unitaryGroup n 𝕜) : (Uᴴ)⁻¹ = U :=
    Matrix.inv_eq_left_inv (Matrix.mem_unitaryGroup_iff.mp hU)
  have hct {U : Matrix n n 𝕜} (hU : U ∈ Matrix.unitaryGroup n 𝕜) : Uᴴ = U⁻¹ :=
    (Matrix.inv_eq_right_inv (Matrix.mem_unitaryGroup_iff.mp hU)).symm
  rwa [hct_inv (hgu_mem m), hct_inv hg0_u, hct (hgu_mem m), hct hg0_u] at hinv

/-- Global continuous similarity invariance of Lie--Poisson / Euler--Poincar\'e flows. -/
theorem continuous_similarity_invariant_of_liePoisson {g μ ξ : ℝ → Matrix n n 𝕜}
    (hg : ∀ t : ℝ, HasDerivAt g (g t * ξ t) t) (hμ : ∀ t : ℝ, HasDerivAt μ (-⁅ξ t, μ t⁆) t)
    (hu : ∀ t : ℝ, IsUnit (g t)) (t : ℝ) :
    g t * μ t * (g t)⁻¹ = g 0 * μ 0 * (g 0)⁻¹ ∧ IsSimilarTo (μ t) (μ 0) := by
  have h0 (s : ℝ) : HasDerivAt (fun r ↦ g r * μ r * (g r)⁻¹) 0 s :=
    Matrix.hasDerivAt_conj_eq_zero_of_hasDerivAt_bracket (hg s) (hμ s) (hu s)
  have hconst := is_const_of_deriv_eq_zero
    (fun s ↦ (h0 s).differentiableAt) (fun s ↦ (h0 s).deriv) t 0
  have hd_gt := (Matrix.isUnit_iff_isUnit_det _).mp (hu t)
  have hgt_inv : IsUnit (g t)⁻¹ :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [det_nonsing_inv]; exact hd_gt.ringInverse)
  refine ⟨hconst, isSimilarTo_trans ((isSimilarTo_iff _ _).mpr ⟨(g t)⁻¹, hgt_inv, ?_⟩)
    ((isSimilarTo_iff _ _).mpr ⟨g 0, hu 0, hconst⟩)⟩
  rw [Matrix.nonsing_inv_nonsing_inv (g t) hd_gt]
  calc μ t = ((g t)⁻¹ * g t) * μ t * ((g t)⁻¹ * g t) := by
          rw [nonsing_inv_mul _ hd_gt, Matrix.one_mul, Matrix.mul_one]
    _ = (g t)⁻¹ * (g t * μ t * (g t)⁻¹) * g t := by simp only [Matrix.mul_assoc]

end SimilarityInvariants

/-! ### 3. Gawlik et al. Comparison & Rigid-Body Non-Isospectrality -/

section GawlikComparison

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- Gawlik et al.'s implicit half-step midpoint update rule. -/
noncomputable def IsGawlikHalfStepUpdate (B : Matrix n n 𝕜 → Matrix n n 𝕜) (h : ℝ)
    (μt₀ μt₁ : Matrix n n 𝕜) : Prop :=
  dScaledCayleyInv (h • B μt₁) μt₁ = dScaledCayleyInv (-h • B μt₀) μt₀

/-- Definitional unfolding of `IsGawlikHalfStepUpdate`. -/
theorem isGawlikHalfStepUpdate_def (B : Matrix n n 𝕜 → Matrix n n 𝕜) (h : ℝ)
    (μt₀ μt₁ : Matrix n n 𝕜) :
    IsGawlikHalfStepUpdate B h μt₀ μt₁ =
      (dScaledCayleyInv (h • B μt₁) μt₁ = dScaledCayleyInv (-h • B μt₀) μt₀) := by rfl

/-- Characterization of `IsGawlikHalfStepUpdate`. -/
@[simp, grind =]
theorem isGawlikHalfStepUpdate_iff {B : Matrix n n 𝕜 → Matrix n n 𝕜} {h : ℝ}
    {μt₀ μt₁ : Matrix n n 𝕜} :
    IsGawlikHalfStepUpdate B h μt₀ μt₁ ↔
      dScaledCayleyInv (h • B μt₁) μt₁ = dScaledCayleyInv (-h • B μt₀) μt₀ := by rfl

/-- Eliminating the full-step momentum in the one-stage midpoint discrete Euler--Poincar\'e
scheme yields `IsGawlikHalfStepUpdate`. -/
theorem gawlikHalfStep_eq_midpoint_discreteEP (B : Matrix n n 𝕜 → Matrix n n 𝕜) (h : ℝ)
    (μt : Fin 2 → Fin 1 → Matrix n n 𝕜) :
    ButcherTableau.symplecticDIRK (fun _ : Fin 1 ↦ (1 : ℝ)) = implicitMidpointTableau ∧
      (IsMacroContinuous (staggeredIntermMomenta h (fun _ : Fin 1 ↦ 1) zero_lt_one B μt) ↔
        IsGawlikHalfStepUpdate B h (μt 0 0) (μt 1 0)) := by
  have hlast1 : (Fin.last 1 : Fin 2) = (0 : Fin 1).succ := rfl
  rw [isMacroContinuous_iff]
  refine ⟨ButcherTableau.symplecticDIRK_one_eq_implicitMidpoint, ⟨fun hcont ↦ ?_, fun hgaw ↦ ?_⟩⟩
  · have h01 := hcont 0 (by omega)
    rw [hlast1, staggeredIntermMomenta_zero, staggeredIntermMomenta_succ] at h01
    simpa [isGawlikHalfStepUpdate_iff] using h01
  · intro m hm; have hm0 : m = 0 := Fin.ext (by omega); subst hm0
    rw [hlast1, staggeredIntermMomenta_zero, staggeredIntermMomenta_succ]
    simpa [isGawlikHalfStepUpdate_iff] using hgaw

/-- Equivalence between `IsGawlikHalfStepUpdate` and its explicit matrix product form. -/
theorem gawlikHalfStep_iff_matrix_eq (B : Matrix n n 𝕜 → Matrix n n 𝕜) (h : ℝ)
    (μt₀ μt₁ : Matrix n n 𝕜) :
    IsGawlikHalfStepUpdate B h μt₀ μt₁ ↔
      (1 - (h / 2 : ℝ) • B μt₁) * μt₁ * (1 + (h / 2 : ℝ) • B μt₁) =
        (1 + (h / 2 : ℝ) • B μt₀) * μt₀ * (1 - (h / 2 : ℝ) • B μt₀) := by
  have h1 : (1 / 2 : ℝ) • (h • B μt₁) = (h / 2 : ℝ) • B μt₁ := by rw [smul_smul]; congr 1; ring
  have h2 : (1 / 2 : ℝ) • (-h • B μt₀) = -((h / 2 : ℝ) • B μt₀) := by
    rw [smul_smul, ← neg_smul]; congr 2; ring
  rw [isGawlikHalfStepUpdate_iff, Matrix.dScaledCayleyInv_def, Matrix.dScaledCayleyInv_def,
    h1, h2, sub_neg_eq_add, ← sub_eq_add_neg]

/-- Rank-one coupling vector `v = (-1, -5, 1)` for a positive-definite 3D rigid-body inverse
inertia tensor. -/
def gawlikInertiaVec : Fin 3 → ℝ := ![-1, -5, 1]

/-- Symmetric positive-definite inverse inertia tensor `I⁻¹ = diag(1, 10, 0) + v vᵀ` on `ℝ³`. -/
noncomputable def gawlikInertiaInv : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![1, 10, 0] + Matrix.vecMulVec gawlikInertiaVec gawlikInertiaVec

/-- Definitional unfolding of `gawlikInertiaInv`. -/
theorem gawlikInertiaInv_def :
    gawlikInertiaInv =
      Matrix.diagonal ![1, 10, 0] + Matrix.vecMulVec gawlikInertiaVec gawlikInertiaVec := by rfl

/-- `gawlikInertiaInv` is symmetric. -/
theorem gawlikInertiaInv_transpose : gawlikInertiaInvᵀ = gawlikInertiaInv := by
  rw [gawlikInertiaInv_def, Matrix.transpose_add, Matrix.diagonal_transpose,
    Matrix.transpose_vecMulVec]

/-- `gawlikInertiaInv` is positive definite. -/
theorem gawlikInertiaInv_posDef : gawlikInertiaInv.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr gawlikInertiaInv_transpose) fun x hx ↦ ?_
  have hx_ne : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
    by_contra h0; push Not at h0; exact hx (funext fun i ↦ by fin_cases i <;> tauto)
  have hquad : star x ⬝ᵥ (gawlikInertiaInv *ᵥ x) =
      x 0 ^ 2 + 10 * x 1 ^ 2 + (-x 0 - 5 * x 1 + x 2) ^ 2 := by
    simp only [star_trivial, gawlikInertiaInv_def, gawlikInertiaVec, dotProduct, Matrix.mulVec,
      Matrix.add_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply, Fin.sum_univ_three,
      Fin.isValue, Fin.ext_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num; ring
  rw [hquad]
  have hsq_lin : (-x 0 - 5 * x 1 + x 2 = 0) → x 0 = 0 → x 1 = 0 → x 2 = 0 := fun _ _ _ ↦ by linarith
  rcases hx_ne with h0 | h1 | h2
  · nlinarith [sq_pos_iff.mpr h0, sq_nonneg (x 1), sq_nonneg (-x 0 - 5 * x 1 + x 2)]
  · nlinarith [sq_pos_iff.mpr h1, sq_nonneg (x 0), sq_nonneg (-x 0 - 5 * x 1 + x 2)]
  · by_cases hlin : -x 0 - 5 * x 1 + x 2 = 0
    · by_cases h0 : x 0 = 0
      · nlinarith [sq_pos_iff.mpr (fun h1 ↦ h2 (hsq_lin hlin h0 h1)),
          sq_nonneg (x 0), sq_nonneg (-x 0 - 5 * x 1 + x 2)]
      · nlinarith [sq_pos_iff.mpr h0, sq_nonneg (x 1), sq_nonneg (-x 0 - 5 * x 1 + x 2)]
    · nlinarith [sq_pos_iff.mpr hlin, sq_nonneg (x 0), sq_nonneg (x 1)]

/-- Initial half-step angular momentum matrix `μt₀ = (1, 0, 1)^ ∈ so(3, ℝ)`. -/
def gawlikHalfStepMu0 : Matrix (Fin 3) (Fin 3) ℝ :=
  TauCeti.crossProductMatrix ℝ ![1, 0, 1]

/-- Next half-step angular momentum matrix `μt₁ = (0, 1/5, 1)^ ∈ so(3, ℝ)` solving Gawlik's
half-step midpoint update at step size `h = 2`. -/
noncomputable def gawlikHalfStepMu1 : Matrix (Fin 3) (Fin 3) ℝ :=
  TauCeti.crossProductMatrix ℝ ![0, 1 / 5, 1]

/-- Concrete 3D rigid-body counterexample proving that Gawlik et al.'s half-step midpoint
integrator is not isospectral (while the staggered full-step momenta remain similar). -/
theorem gawlik_rigidBody_not_isospectral :
    let B := rigidBodyB gawlikInertiaInv;
    let μ₀ := dScaledCayleyInv ((2 : ℝ) • B gawlikHalfStepMu0) gawlikHalfStepMu0;
    let μ₁ := dScaledCayleyInv (-(2 : ℝ) • B gawlikHalfStepMu0) gawlikHalfStepMu0;
    gawlikHalfStepMu0 ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ ∧
    gawlikHalfStepMu1 ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ ∧
    IsGawlikHalfStepUpdate B 2 gawlikHalfStepMu0 gawlikHalfStepMu1 ∧
    IsSimilarTo μ₁ μ₀ ∧ (gawlikHalfStepMu0 ^ 2).trace = -4 ∧
    (gawlikHalfStepMu1 ^ 2).trace = -52 / 25 ∧
    gawlikHalfStepMu1.charpoly ≠ gawlikHalfStepMu0.charpoly ∧
    ¬ IsSimilarTo gawlikHalfStepMu1 gawlikHalfStepMu0 ∧
    rigidBodyHamiltonian gawlikInertiaInv gawlikHalfStepMu1 ≠
      rigidBodyHamiltonian gawlikInertiaInv gawlikHalfStepMu0 := by
  intro B μ₀ μ₁
  have hB0 : B gawlikHalfStepMu0 = TauCeti.crossProductMatrix ℝ ![-1, 0, 0] := by
    dsimp only [B]; rw [rigidBodyB_eq_neg, rigidBodyInvCLM_apply]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [gawlikHalfStepMu0, gawlikInertiaInv_def, gawlikInertiaVec,
        TauCeti.crossProductMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hB1 : B gawlikHalfStepMu1 = TauCeti.crossProductMatrix ℝ ![0, -2, 0] := by
    dsimp only [B]; rw [rigidBodyB_eq_neg, rigidBodyInvCLM_apply]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [gawlikHalfStepMu1, gawlikInertiaInv_def, gawlikInertiaVec,
        TauCeti.crossProductMatrix_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three] <;> norm_num
  have hgaw : IsGawlikHalfStepUpdate B 2 gawlikHalfStepMu0 gawlikHalfStepMu1 := by
    rw [gawlikHalfStep_iff_matrix_eq, hB0, hB1]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [gawlikHalfStepMu0, gawlikHalfStepMu1, TauCeti.crossProductMatrix_apply,
        Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have h2B0_so : (2 : ℝ) • B gawlikHalfStepMu0 ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ :=
    (LieAlgebra.Orthogonal.so (Fin 3) ℝ).smul_mem 2
      (rigidBodyB_mem_so gawlikInertiaInv gawlikHalfStepMu0)
  have hsub0 := isUnit_one_sub_real_smul_of_mem_so h2B0_so (1 / 2)
  have hadd0 := isUnit_one_add_real_smul_of_mem_so h2B0_so (1 / 2)
  have hμ₁_conj : μ₁ = scaledCayley ((2 : ℝ) • B gawlikHalfStepMu0) * μ₀ *
      (scaledCayley ((2 : ℝ) • B gawlikHalfStepMu0))⁻¹ := by
    dsimp only [μ₀, μ₁]; rw [neg_smul]
    exact (scaledCayley_conj_dScaledCayleyInv_eq hsub0 hadd0).symm
  have hcp : gawlikHalfStepMu1.charpoly ≠ gawlikHalfStepMu0.charpoly := fun hcp_eq ↦ by
    have hev := congrArg (fun p : Polynomial ℝ ↦ p.eval 1) hcp_eq
    rw [Matrix.eval_charpoly, Matrix.eval_charpoly, Matrix.det_fin_three,
      Matrix.det_fin_three] at hev
    simp [gawlikHalfStepMu0, gawlikHalfStepMu1, TauCeti.crossProductMatrix_apply] at hev
    norm_num at hev
  refine ⟨TauCeti.crossProductMatrix_mem_so _, TauCeti.crossProductMatrix_mem_so _, hgaw,
    (isSimilarTo_iff _ _).mpr ⟨scaledCayley ((2 : ℝ) • B gawlikHalfStepMu0),
      isUnit_scaledCayley hsub0 hadd0, hμ₁_conj⟩,
    by rw [pow_two, Matrix.trace]; simp [gawlikHalfStepMu0, TauCeti.crossProductMatrix_apply,
      Fin.sum_univ_three]; norm_num,
    by rw [pow_two, Matrix.trace]; simp [gawlikHalfStepMu1, TauCeti.crossProductMatrix_apply,
      Fin.sum_univ_three]; norm_num,
    hcp, fun hsim ↦ hcp hsim.charpoly_eq, fun hham ↦ ?_⟩
  simp only [rigidBodyHamiltonian_def, Matrix.frobenius_real_inner_eq_sum_mul,
    rigidBodyInvCLM_apply, gawlikHalfStepMu0, gawlikHalfStepMu1, gawlikInertiaInv_def,
    gawlikInertiaVec, TauCeti.crossProductMatrix_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three] at hham
  norm_num at hham

end GawlikComparison

end Papers.arxiv_2112_13721

end
