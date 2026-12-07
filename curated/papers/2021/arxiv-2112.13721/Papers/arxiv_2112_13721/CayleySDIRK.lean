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

public import PaperLib.NumericalAnalysis.TimeIntegration.SymplecticDIRK
public import Papers.arxiv_2112_13721.Preliminaries
public import Papers.arxiv_2112_13721.LiePoisson

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# The Cayley Transform and Symplectic DIRK Methods (`arXiv:2112.13721`, Section 3)

Complete formalization of Section 3 (`rk_cayley.tex`) under
standard Lean axioms: cotangent-bundle SDIRK stage equations and implicit midpoint composition,
half-step linear identities, `scaledCayley` products and quadratic/unitary/special-orthogonal
group invariance, the reduced staggered Cayley integrator `IsStaggeredCayleyStep`, cotangent
reconstruction, single-step and multi-step similarity (`IsSimilarTo`) with Casimir/spectral
conservation, and quadratic deviation from Lie-algebra midpoint averaging.

## Main declarations

* **Cotangent stages & Cayley products**: `isStageSolution_symplecticDIRK_hamLeftVecField_iff`,
  `isStageSolution_symplecticDIRK_hamLeftVecField_iff_implicitMidpoint`,
  `stage_slope_hamLeftVecField_eq_interm_half`, `stage_eq_cotangent_midpoint_avg`,
  `interm_fst_half_step_linear`, `interm_snd_half_step_linear`,
  `stageOut_fst_eq_mul_stageProd_scaledCayley`, `stageOut_snd_eq_mul_stageProd_scaledCayley_inv`,
  `stageOut_fst_mem_quadraticSubgroup`, `stageOut_fst_mem_unitaryGroup_of_skewHermitian`,
  `stageOut_fst_mem_specialOrthogonalGroup_of_mem_so`.
* **Reduced staggered Cayley integrator**: `IsStaggeredCayleyStep`,
  `isStaggeredCayleyStep_of_isStageSolution`, `exists_isStageSolution_of_isStaggeredCayleyStep`,
  `IsStaggeredCayleyStep.stage_eq_dScaledCayley`, `IsStaggeredCayleyStep.isSimilarTo_last`,
  `IsStaggeredCayleyStep.interm_succ_eq_conj_scaledCayley`,
  `IsStaggeredCayleyStep.last_eq_stageProdRev_mul_stageProd_inv`,
  `IsStaggeredCayleyStep.isospectral_invariants_last`,
  `IsStaggeredCayleyStep.mem_quadraticLieSubalgebra`,
  `isSimilarTo_momentum_stageOut_of_isSymplecticDIRK`,
  `isSimilarTo_trajectory_of_staggeredCayleySteps`,
  `isStaggeredCayleyStep_iff_implicitMidpoint_chain`,
  `IsStaggeredCayleyStep.interm_midpoint_avg_eq`,
  `exists_staggeredCayleyStep_stage_ne_interm_midpoint_avg`,
  `erratum_rem_averaging_cotangent_typo`.

## Source correspondence & formalization notes

* `rk_cayley.tex`: lines 4--5 & 148 (midpoint composition),
  lines 15--40 (`eq:cayley:der`), lines 52--102 (Cayley products & quadratic groups),
  lines 103--149 (`eq:isospectral_property`, `eq:update_intermediate_half`, `eq:algorithm`, and
  Section 3 Main Theorem), lines 157--169 (`rem:averaging_cotangent_bundle`).
* **Errata**: (1) `rk_cayley.tex:12` claims unconditional group preservation for quadratic Lie
  groups, whereas on non-compact groups such as $\mathrm{Sp}(2, \mathbb{R})$ stage Cayley
  denominators can vanish (`ErrataAlgebraic.erratum3_sp_two_cayley_not_unit`); invariance holds
  under stage Cayley invertibility (`stageOut_fst_mem_quadraticSubgroup`) and unconditionally on
  skew-Hermitian subalgebras. (2) `rk_cayley.tex:164-166` shifts $(r_{i-1}, r_i)$ to
  $(r_i, r_{i+1})$ and writes $g_{n,r_i}$ for $p_{n,r_{i-1}}$ in the momentum formula
  (`erratum_rem_averaging_cotangent_typo`; repaired in `stage_eq_cotangent_midpoint_avg`).
-/

public section

namespace Papers.arxiv_2112_13721

open ButcherTableau Matrix
open scoped Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Linear SDIRK Stage Equations and Cotangent-Bundle Midpoint Averaging -/

section CotangentStageEquations
variable {s : ℕ} {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]

/-- Equivalence with `symplecticDIRK T.weights` for any nonzero-weight symplectic DIRK tableau. -/
theorem isStageSolution_hamLeftVecField_iff_symplecticDIRK {T : ButcherTableau s}
    (hnode : T.IsNodeConsistent) (hdirk : T.IsDiagonallyImplicit) (hsymp : T.IsSymplecticTableau)
    (hb : T.HasNonzeroWeights) (B : Matrix n n 𝕜 → Matrix n n 𝕜) (h : ℝ) (g₀ p₀ : Matrix n n 𝕜)
    (Y : Fin s → Matrix n n 𝕜 × Matrix n n 𝕜) :
    (T.IsStageSolution (hamLeftVecField B) h (g₀, p₀) Y ↔
      (symplecticDIRK T.weights).IsStageSolution (hamLeftVecField B) h (g₀, p₀) Y) ∧
    T.stageOut (hamLeftVecField B) h (g₀, p₀) Y =
      (symplecticDIRK T.weights).stageOut (hamLeftVecField B) h (g₀, p₀) Y := by
  have hT := eq_symplecticDIRK_of_isDiagonallyImplicit_isSymplecticTableau hnode hdirk hsymp hb
  exact ⟨by conv_lhs => rw [hT], by conv_lhs => rw [hT]⟩

section Explicit
variable (b : Fin s → ℝ) (B : Matrix n n 𝕜 → Matrix n n 𝕜) (h : ℝ) (g₀ p₀ : Matrix n n 𝕜)
  (Y : Fin s → Matrix n n 𝕜 × Matrix n n 𝕜)

/-- Componentwise intermediate recurrence along `symplecticDIRKInterm` for `hamLeftVecField B`. -/
theorem symplecticDIRKInterm_hamLeftVecField_succ (i : Fin s) :
    let gp_r := symplecticDIRKInterm b (hamLeftVecField B) h (g₀, p₀) Y
    (gp_r i.succ).1 = (gp_r i.castSucc).1 +
      (h * b i) • ((Y i).1 * (B (leftMomentumMap (Y i).1 (Y i).2))ᴴ) ∧
    (gp_r i.succ).2 = (gp_r i.castSucc).2 -
      (h * b i) • ((Y i).2 * B (leftMomentumMap (Y i).1 (Y i).2)) := by
  dsimp only; rw [symplecticDIRKInterm_succ]
  simp [hamLeftVecField_fst, hamLeftVecField_snd, sub_eq_add_neg]

/-- Componentwise half-step characterization of `(symplecticDIRK b).IsStageSolution` on $T^*G$. -/
theorem isStageSolution_symplecticDIRK_hamLeftVecField_iff :
    (symplecticDIRK b).IsStageSolution (hamLeftVecField B) h (g₀, p₀) Y ↔ ∀ i : Fin s,
      (Y i).1 = (symplecticDIRKInterm b (hamLeftVecField B) h (g₀, p₀) Y i.castSucc).1 +
        ((h * b i) / 2) • ((Y i).1 * (B (leftMomentumMap (Y i).1 (Y i).2))ᴴ) ∧
      (Y i).2 = (symplecticDIRKInterm b (hamLeftVecField B) h (g₀, p₀) Y i.castSucc).2 -
        ((h * b i) / 2) • ((Y i).2 * B (leftMomentumMap (Y i).1 (Y i).2)) := by
  rw [isStageSolution_symplecticDIRK_iff_interm_half]; refine forall_congr' fun i ↦ ?_
  rw [Prod.ext_iff]; simp [hamLeftVecField_fst, hamLeftVecField_snd, sub_eq_add_neg]

/-- Decomposition of an $s$-stage cotangent-bundle SDIRK step into $s$ implicit midpoint steps. -/
theorem isStageSolution_symplecticDIRK_hamLeftVecField_iff_implicitMidpoint :
    (symplecticDIRK b).IsStageSolution (hamLeftVecField B) h (g₀, p₀) Y ↔
      ∃ gp_r : Fin (s + 1) → Matrix n n 𝕜 × Matrix n n 𝕜, gp_r 0 = (g₀, p₀) ∧ ∀ i : Fin s,
        implicitMidpointTableau.IsStageSolution (hamLeftVecField B) (h * b i)
          (gp_r i.castSucc) (fun _ ↦ Y i) ∧
        gp_r i.succ = implicitMidpointTableau.stageOut (hamLeftVecField B) (h * b i)
          (gp_r i.castSucc) (fun _ ↦ Y i) :=
  isStageSolution_symplecticDIRK_iff_implicitMidpoint_chain b (hamLeftVecField B) h (g₀, p₀) Y

end Explicit

variable {b : Fin s → ℝ} {B : Matrix n n 𝕜 → Matrix n n 𝕜} {h : ℝ} {g₀ p₀ : Matrix n n 𝕜}
  {Y : Fin s → Matrix n n 𝕜 × Matrix n n 𝕜}

/-- Stage-slope form of the cotangent-bundle SDIRK equations via `hamLeftVecField B (Y i)`. -/
theorem stage_slope_hamLeftVecField_eq_interm_half
    (hY : (symplecticDIRK b).IsStageSolution (hamLeftVecField B) h (g₀, p₀) Y) (i : Fin s) :
    let gp_r := symplecticDIRKInterm b (hamLeftVecField B) h (g₀, p₀) Y
    let k := hamLeftVecField B (Y i); let μ_c := leftMomentumMap (Y i).1 (Y i).2
    k.1 = ((gp_r i.castSucc).1 + ((h * b i) / 2) • k.1) * (B μ_c)ᴴ ∧
      k.2 = -(((gp_r i.castSucc).2 + ((h * b i) / 2) • k.2) * B μ_c) ∧
      μ_c = leftMomentumMap ((gp_r i.castSucc).1 + ((h * b i) / 2) • k.1)
        ((gp_r i.castSucc).2 + ((h * b i) / 2) • k.2) := by
  have hi := (isStageSolution_symplecticDIRK_iff_interm_half _ _ _ _ _).mp hY i
  have h1 : (Y i).1 = (symplecticDIRKInterm b (hamLeftVecField B) h (g₀, p₀) Y i.castSucc).1 +
      ((h * b i) / 2) • (hamLeftVecField B (Y i)).1 := congrArg Prod.fst hi
  have h2 : (Y i).2 = (symplecticDIRKInterm b (hamLeftVecField B) h (g₀, p₀) Y i.castSucc).2 +
      ((h * b i) / 2) • (hamLeftVecField B (Y i)).2 := congrArg Prod.snd hi
  dsimp only; rw [← h1, ← h2]
  exact ⟨hamLeftVecField_fst B (Y i), hamLeftVecField_snd B (Y i), rfl⟩

/-- Stage points equal both half-step updates and arithmetic averages of intermediate points. -/
theorem stage_eq_cotangent_midpoint_avg
    (hY : (symplecticDIRK b).IsStageSolution (hamLeftVecField B) h (g₀, p₀) Y) (i : Fin s) :
    let gp_r := symplecticDIRKInterm b (hamLeftVecField B) h (g₀, p₀) Y
    ((Y i).1 = (gp_r i.castSucc).1 + ((h * b i) / 2) • (hamLeftVecField B (Y i)).1 ∧
      (Y i).1 = (1 / 2 : ℝ) • ((gp_r i.castSucc).1 + (gp_r i.succ).1)) ∧
    ((Y i).2 = (gp_r i.castSucc).2 + ((h * b i) / 2) • (hamLeftVecField B (Y i)).2 ∧
      (Y i).2 = (1 / 2 : ℝ) • ((gp_r i.castSucc).2 + (gp_r i.succ).2)) := by
  have h1 := (isStageSolution_symplecticDIRK_iff_interm_half _ _ _ _ _).mp hY i
  have h2 := (isStageSolution_symplecticDIRK_iff_midpoint_avg _ _ _ _ _).mp hY i
  exact ⟨⟨congrArg Prod.fst h1, congrArg Prod.fst h2⟩,
    ⟨congrArg Prod.snd h1, congrArg Prod.snd h2⟩⟩

/-- Stage reduced momentum equals `leftMomentumMap` at the cotangent-bundle midpoint average. -/
theorem stage_momentum_eq_cotangent_midpoint_avg
    (hY : (symplecticDIRK b).IsStageSolution (hamLeftVecField B) h (g₀, p₀) Y) (i : Fin s) :
    let gp_r := symplecticDIRKInterm b (hamLeftVecField B) h (g₀, p₀) Y
    leftMomentumMap (Y i).1 (Y i).2 = leftMomentumMap
      ((1 / 2 : ℝ) • ((gp_r i.castSucc).1 + (gp_r i.succ).1))
      ((1 / 2 : ℝ) • ((gp_r i.castSucc).2 + (gp_r i.succ).2)) := by
  have h := stage_eq_cotangent_midpoint_avg hY i; dsimp only at h ⊢; rw [← h.1.2, ← h.2.2]

end CotangentStageEquations

/-! ### Half-Step Linear Identities, Cayley Factorization, and Group Preservation -/

private lemma conjTranspose_real_smul {n 𝕜 : Type*} [RCLike 𝕜] {A : Matrix n n 𝕜} (r : ℝ) :
    (r • A)ᴴ = r • Aᴴ := by
  ext i j; simp only [Matrix.conjTranspose_apply, Matrix.smul_apply]; exact star_smul r (A j i)

private lemma half_mul_smul_eq {n 𝕜 : Type*} [RCLike 𝕜] (h b_i : ℝ) (X : Matrix n n 𝕜) :
    ((h * b_i) / 2) • X = (1 / 2 : ℝ) • ((h * b_i) • X) := by rw [smul_smul]; congr 1; ring

section CayleyFactorization
variable {s : ℕ} {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

private lemma isUnit_conjTranspose_iff {A : Matrix n n 𝕜} : IsUnit Aᴴ ↔ IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, det_conjTranspose, isUnit_star]

private lemma isUnit_one_sub_half_conj {A : Matrix n n 𝕜} {r : ℝ}
    (h : IsUnit (1 - (1 / 2 : ℝ) • (r • A))) : IsUnit (1 - (1 / 2 : ℝ) • (r • Aᴴ)) := by
  rwa [← isUnit_conjTranspose_iff, conjTranspose_sub, conjTranspose_one, conjTranspose_real_smul,
    conjTranspose_real_smul, conjTranspose_conjTranspose]

private lemma isUnit_one_add_half_conj {A : Matrix n n 𝕜} {r : ℝ}
    (h : IsUnit (1 + (1 / 2 : ℝ) • (r • A))) : IsUnit (1 + (1 / 2 : ℝ) • (r • Aᴴ)) := by
  rwa [← isUnit_conjTranspose_iff, conjTranspose_add, conjTranspose_one, conjTranspose_real_smul,
    conjTranspose_real_smul, conjTranspose_conjTranspose]

private lemma one_add_mul_one_sub_comm (r : ℝ) (M : Matrix n n 𝕜) :
    (1 + r • M) * (1 - r • M) = (1 - r • M) * (1 + r • M) := by
  simp only [add_mul, sub_mul, mul_add, mul_sub, one_mul, mul_one, smul_mul, Matrix.mul_smul]
  module

private lemma rec_last_eq_mul_stageProd :
    ∀ {m : ℕ} {z : Fin (m + 1) → Matrix n n 𝕜} {z₀ : Matrix n n 𝕜} {A : Fin m → Matrix n n 𝕜},
      z 0 = z₀ → (∀ i : Fin m, z i.succ = z i.castSucc * A i) → z (Fin.last m) = z₀ * stageProd A
  | 0, z, z₀, A, hz0, _ => by change z 0 = z₀ * stageProd A; rw [hz0, stageProd_zero, mul_one]
  | m + 1, z, z₀, A, hz0, hz => by
      have hih := rec_last_eq_mul_stageProd (m := m) (z := fun k ↦ z k.castSucc) (z₀ := z₀)
        (A := A ∘ Fin.castSucc) hz0 (fun i ↦ by rw [← Fin.succ_castSucc]; exact hz i.castSucc)
      rw [← Fin.succ_last m, hz (Fin.last m), hih, Matrix.mul_assoc, ← stageProd_castSucc]

private lemma rec_last_eq_stageProdRev_mul_stageProd :
    ∀ {m : ℕ} {μ : Fin (m + 1) → Matrix n n 𝕜} {μ₀ : Matrix n n 𝕜} {A B : Fin m → Matrix n n 𝕜},
      μ 0 = μ₀ → (∀ i : Fin m, μ i.succ = A i * μ i.castSucc * B i) →
      μ (Fin.last m) = stageProdRev A * μ₀ * stageProd B
  | 0, μ, μ₀, A, B, hμ0, _ => by
      change μ 0 = stageProdRev A * μ₀ * stageProd B
      rw [hμ0, stageProdRev_zero, stageProd_zero, Matrix.one_mul, Matrix.mul_one]
  | m + 1, μ, μ₀, A, B, hμ0, hμ => by
      have hih := rec_last_eq_stageProdRev_mul_stageProd (m := m) (μ := fun k ↦ μ k.castSucc)
        (μ₀ := μ₀) (A := A ∘ Fin.castSucc) (B := B ∘ Fin.castSucc) hμ0
        (fun i ↦ by rw [← Fin.succ_castSucc]; exact hμ i.castSucc)
      rw [← Fin.succ_last m, hμ (Fin.last m), hih, stageProdRev_castSucc, stageProd_castSucc]
      simp only [Matrix.mul_assoc]

section StageIdentities
variable {b : Fin s → ℝ} {B : Matrix n n 𝕜 → Matrix n n 𝕜} {h : ℝ} {g₀ p₀ : Matrix n n 𝕜}
  {Y : Fin s → Matrix n n 𝕜 × Matrix n n 𝕜}

private lemma interm_fst_castSucc_eq_mul
    (hY : (symplecticDIRK b).IsStageSolution (hamLeftVecField B) h (g₀, p₀) Y) (i : Fin s) :
    (symplecticDIRKInterm b (hamLeftVecField B) h (g₀, p₀) Y i.castSucc).1 =
      (Y i).1 * (1 - ((h * b i) / 2) • (B (leftMomentumMap (Y i).1 (Y i).2))ᴴ) := by
  have hi := ((isStageSolution_symplecticDIRK_hamLeftVecField_iff b B h g₀ p₀ Y).mp hY i).1
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]; exact eq_sub_of_add_eq hi.symm

private lemma interm_fst_succ_eq_mul
    (hY : (symplecticDIRK b).IsStageSolution (hamLeftVecField B) h (g₀, p₀) Y) (i : Fin s) :
    (symplecticDIRKInterm b (hamLeftVecField B) h (g₀, p₀) Y i.succ).1 =
      (Y i).1 * (1 + ((h * b i) / 2) • (B (leftMomentumMap (Y i).1 (Y i).2))ᴴ) := by
  have hcast := interm_fst_castSucc_eq_mul hY i
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul] at hcast
  rw [(symplecticDIRKInterm_hamLeftVecField_succ b B h g₀ p₀ Y i).1, hcast, Matrix.mul_add,
    Matrix.mul_one, Matrix.mul_smul]; module

private lemma interm_snd_castSucc_eq_mul
    (hY : (symplecticDIRK b).IsStageSolution (hamLeftVecField B) h (g₀, p₀) Y) (i : Fin s) :
    (symplecticDIRKInterm b (hamLeftVecField B) h (g₀, p₀) Y i.castSucc).2 =
      (Y i).2 * (1 + ((h * b i) / 2) • B (leftMomentumMap (Y i).1 (Y i).2)) := by
  have hi := ((isStageSolution_symplecticDIRK_hamLeftVecField_iff b B h g₀ p₀ Y).mp hY i).2
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]; exact eq_add_of_sub_eq hi.symm

private lemma interm_snd_succ_eq_mul
    (hY : (symplecticDIRK b).IsStageSolution (hamLeftVecField B) h (g₀, p₀) Y) (i : Fin s) :
    (symplecticDIRKInterm b (hamLeftVecField B) h (g₀, p₀) Y i.succ).2 =
      (Y i).2 * (1 - ((h * b i) / 2) • B (leftMomentumMap (Y i).1 (Y i).2)) := by
  have hcast := interm_snd_castSucc_eq_mul hY i
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul] at hcast
  rw [(symplecticDIRKInterm_hamLeftVecField_succ b B h g₀ p₀ Y i).2, hcast, Matrix.mul_sub,
    Matrix.mul_one, Matrix.mul_smul]; module

/-- Unconditional linear half-step matching identity for intermediate configuration points. -/
theorem interm_fst_half_step_linear
    (hY : (symplecticDIRK b).IsStageSolution (hamLeftVecField B) h (g₀, p₀) Y) (i : Fin s) :
    let gp_r := symplecticDIRKInterm b (hamLeftVecField B) h (g₀, p₀) Y
    (gp_r i.succ).1 * (1 - ((h * b i) / 2) • (B (leftMomentumMap (Y i).1 (Y i).2))ᴴ) =
      (gp_r i.castSucc).1 * (1 + ((h * b i) / 2) • (B (leftMomentumMap (Y i).1 (Y i).2))ᴴ) := by
  dsimp only; rw [interm_fst_succ_eq_mul hY i, interm_fst_castSucc_eq_mul hY i, Matrix.mul_assoc,
    Matrix.mul_assoc, one_add_mul_one_sub_comm]

/-- Unconditional linear half-step matching identity for intermediate momentum points. -/
theorem interm_snd_half_step_linear
    (hY : (symplecticDIRK b).IsStageSolution (hamLeftVecField B) h (g₀, p₀) Y) (i : Fin s) :
    let gp_r := symplecticDIRKInterm b (hamLeftVecField B) h (g₀, p₀) Y
    (gp_r i.succ).2 * (1 + ((h * b i) / 2) • B (leftMomentumMap (Y i).1 (Y i).2)) =
      (gp_r i.castSucc).2 * (1 - ((h * b i) / 2) • B (leftMomentumMap (Y i).1 (Y i).2)) := by
  dsimp only; rw [interm_snd_succ_eq_mul hY i, interm_snd_castSucc_eq_mul hY i, Matrix.mul_assoc,
    Matrix.mul_assoc, ← one_add_mul_one_sub_comm]

/-- Stagewise `scaledCayley` configuration update under Cayley denominator invertibility. -/
theorem interm_fst_succ_eq_mul_scaledCayley
    (hY : (symplecticDIRK b).IsStageSolution (hamLeftVecField B) h (g₀, p₀) Y) (i : Fin s)
    (hsub : IsUnit (1 - (1 / 2 : ℝ) • ((h * b i) • B (leftMomentumMap (Y i).1 (Y i).2)))) :
    let gp_r := symplecticDIRKInterm b (hamLeftVecField B) h (g₀, p₀) Y
    (gp_r i.succ).1 = (gp_r i.castSucc).1 *
      scaledCayley ((h * b i) • (B (leftMomentumMap (Y i).1 (Y i).2))ᴴ) := by
  dsimp only; have hd := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_half_conj hsub)
  rw [interm_fst_succ_eq_mul hY i, interm_fst_castSucc_eq_mul hY i, half_mul_smul_eq h (b i),
    scaledCayley_def, ← Matrix.mul_assoc, Matrix.mul_assoc (Y i).1, mul_nonsing_inv _ hd, mul_one]

/-- Stagewise `scaledCayley` inverse momentum update under stage Cayley invertibility. -/
theorem interm_snd_succ_eq_mul_scaledCayley_inv
    (hY : (symplecticDIRK b).IsStageSolution (hamLeftVecField B) h (g₀, p₀) Y) (i : Fin s)
    (hsub : IsUnit (1 - (1 / 2 : ℝ) • ((h * b i) • B (leftMomentumMap (Y i).1 (Y i).2))))
    (hadd : IsUnit (1 + (1 / 2 : ℝ) • ((h * b i) • B (leftMomentumMap (Y i).1 (Y i).2)))) :
    let gp_r := symplecticDIRKInterm b (hamLeftVecField B) h (g₀, p₀) Y
    (gp_r i.succ).2 = (gp_r i.castSucc).2 *
      (scaledCayley ((h * b i) • B (leftMomentumMap (Y i).1 (Y i).2)))⁻¹ := by
  dsimp only; have hd := (Matrix.isUnit_iff_isUnit_det _).mp hadd
  rw [interm_snd_succ_eq_mul hY i, interm_snd_castSucc_eq_mul hY i, half_mul_smul_eq h (b i),
    ← scaledCayley_neg hsub hadd, scaledCayley_def, smul_neg, sub_neg_eq_add, ← sub_eq_add_neg,
    ← Matrix.mul_assoc, Matrix.mul_assoc (Y i).2, mul_nonsing_inv _ hd, Matrix.mul_one]

/-- Full-step ordered `scaledCayley` product formula for configuration output `g₁` on $T^*G$. -/
theorem stageOut_fst_eq_mul_stageProd_scaledCayley
    (hY : (symplecticDIRK b).IsStageSolution (hamLeftVecField B) h (g₀, p₀) Y)
    (hsub : ∀ i, IsUnit (1 - (1 / 2 : ℝ) • ((h * b i) • B (leftMomentumMap (Y i).1 (Y i).2)))) :
    ((symplecticDIRK b).stageOut (hamLeftVecField B) h (g₀, p₀) Y).1 = g₀ * stageProd fun i ↦
      scaledCayley ((h * b i) • (B (leftMomentumMap (Y i).1 (Y i).2))ᴴ) := by
  rw [← symplecticDIRKInterm_last]
  exact rec_last_eq_mul_stageProd
    (z := fun k ↦ (symplecticDIRKInterm b (hamLeftVecField B) h (g₀, p₀) Y k).1)
    (by simp [symplecticDIRKInterm_zero])
    fun i ↦ interm_fst_succ_eq_mul_scaledCayley hY i (hsub i)

/-- Full-step ordered `scaledCayley` inverse product formula for momentum output `p₁`. -/
theorem stageOut_snd_eq_mul_stageProd_scaledCayley_inv
    (hY : (symplecticDIRK b).IsStageSolution (hamLeftVecField B) h (g₀, p₀) Y)
    (hsub : ∀ i, IsUnit (1 - (1 / 2 : ℝ) • ((h * b i) • B (leftMomentumMap (Y i).1 (Y i).2))))
    (hadd : ∀ i, IsUnit (1 + (1 / 2 : ℝ) • ((h * b i) • B (leftMomentumMap (Y i).1 (Y i).2)))) :
    ((symplecticDIRK b).stageOut (hamLeftVecField B) h (g₀, p₀) Y).2 = p₀ * stageProd fun i ↦
      (scaledCayley ((h * b i) • B (leftMomentumMap (Y i).1 (Y i).2)))⁻¹ := by
  rw [← symplecticDIRKInterm_last]
  exact rec_last_eq_mul_stageProd
    (z := fun k ↦ (symplecticDIRKInterm b (hamLeftVecField B) h (g₀, p₀) Y k).2)
    (by simp [symplecticDIRKInterm_zero])
    fun i ↦ interm_snd_succ_eq_mul_scaledCayley_inv hY i (hsub i) (hadd i)

end StageIdentities

section QuadraticPreservation
variable {J : Matrix n n 𝕜} {b : Fin s → ℝ} {B : Matrix n n 𝕜 → Matrix n n 𝕜} {h : ℝ}
  {g₀ : GL n 𝕜} {p₀ : Matrix n n 𝕜} {Y : Fin s → Matrix n n 𝕜 × Matrix n n 𝕜}

/-- Preservation of `Matrix.quadraticSubgroup J` at every intermediate configuration point. -/
theorem interm_fst_mem_quadraticSubgroup (hg₀ : g₀ ∈ quadraticSubgroup J)
    (hY : (symplecticDIRK b).IsStageSolution (hamLeftVecField B) h ((g₀ : Matrix n n 𝕜), p₀) Y)
    (hB : ∀ i, (B (leftMomentumMap (Y i).1 (Y i).2))ᴴ ∈ quadraticLieSubalgebra J)
    (hsub : ∀ i, IsUnit (1 - (1 / 2 : ℝ) • ((h * b i) • B (leftMomentumMap (Y i).1 (Y i).2))))
    (hadd : ∀ i, IsUnit (1 + (1 / 2 : ℝ) • ((h * b i) • B (leftMomentumMap (Y i).1 (Y i).2))))
    (k : Fin (s + 1)) :
    ∃ u : GL n 𝕜, (u : Matrix n n 𝕜) =
      (symplecticDIRKInterm b (hamLeftVecField B) h ((g₀ : Matrix n n 𝕜), p₀) Y k).1 ∧
      u ∈ quadraticSubgroup J := by
  induction k using Fin.induction with
  | zero => exact ⟨g₀, by simp [symplecticDIRKInterm_zero], hg₀⟩
  | succ i ih =>
      obtain ⟨u, hu_eq, hu_mem⟩ := ih
      have h1 := isUnit_one_sub_half_conj (hsub i); have h2 := isUnit_one_add_half_conj (hadd i)
      refine ⟨u * (isUnit_scaledCayley h1 h2).unit, ?_, (quadraticSubgroup J).mul_mem hu_mem
        (scaledCayley_mem_quadraticSubgroup ((quadraticLieSubalgebra J).smul_mem (h * b i) (hB i))
          h1 h2)⟩
      rw [interm_fst_succ_eq_mul_scaledCayley hY i (hsub i), ← hu_eq]; rfl

/-- Full-step preservation of `Matrix.quadraticSubgroup J` under stage Cayley invertibility. -/
theorem stageOut_fst_mem_quadraticSubgroup (hg₀ : g₀ ∈ quadraticSubgroup J)
    (hY : (symplecticDIRK b).IsStageSolution (hamLeftVecField B) h ((g₀ : Matrix n n 𝕜), p₀) Y)
    (hB : ∀ i, (B (leftMomentumMap (Y i).1 (Y i).2))ᴴ ∈ quadraticLieSubalgebra J)
    (hsub : ∀ i, IsUnit (1 - (1 / 2 : ℝ) • ((h * b i) • B (leftMomentumMap (Y i).1 (Y i).2))))
    (hadd : ∀ i, IsUnit (1 + (1 / 2 : ℝ) • ((h * b i) • B (leftMomentumMap (Y i).1 (Y i).2)))) :
    ∃ u₁ : GL n 𝕜, (u₁ : Matrix n n 𝕜) =
      ((symplecticDIRK b).stageOut (hamLeftVecField B) h ((g₀ : Matrix n n 𝕜), p₀) Y).1 ∧
      u₁ ∈ quadraticSubgroup J := by
  rw [← symplecticDIRKInterm_last]
  exact interm_fst_mem_quadraticSubgroup hg₀ hY hB hsub hadd (Fin.last s)

end QuadraticPreservation

private lemma stageProd_mem_submonoid {M : Submonoid (Matrix n n 𝕜)} :
    ∀ {m : ℕ} {A : Fin m → Matrix n n 𝕜}, (∀ i, A i ∈ M) → stageProd A ∈ M
  | 0, _, _ => by rw [stageProd_zero]; exact M.one_mem
  | _ + 1, _, hA => by
      rw [stageProd_succ]; exact M.mul_mem (hA 0) (stageProd_mem_submonoid fun i ↦ hA i.succ)

/-- Unconditional preservation of `Matrix.unitaryGroup n 𝕜` for skew-Hermitian generators. -/
theorem stageOut_fst_mem_unitaryGroup_of_skewHermitian {b : Fin s → ℝ}
    {B : Matrix n n 𝕜 → Matrix n n 𝕜} {h : ℝ} {g₀ p₀ : Matrix n n 𝕜}
    {Y : Fin s → Matrix n n 𝕜 × Matrix n n 𝕜} (hg₀ : g₀ ∈ unitaryGroup n 𝕜)
    (hY : (symplecticDIRK b).IsStageSolution (hamLeftVecField B) h (g₀, p₀) Y)
    (hB : ∀ i, (B (leftMomentumMap (Y i).1 (Y i).2))ᴴ = -B (leftMomentumMap (Y i).1 (Y i).2)) :
    ((symplecticDIRK b).stageOut (hamLeftVecField B) h (g₀, p₀) Y).1 ∈ unitaryGroup n 𝕜 := by
  rw [stageOut_fst_eq_mul_stageProd_scaledCayley hY fun i ↦ by
    rw [smul_smul]; exact isUnit_one_sub_real_smul_of_skewHermitian (hB i) ((1 / 2) * (h * b i))]
  refine Submonoid.mul_mem _ hg₀ (stageProd_mem_submonoid fun i ↦ ?_)
  have hskew : ((h * b i) • (B (leftMomentumMap (Y i).1 (Y i).2))ᴴ)ᴴ =
      -((h * b i) • (B (leftMomentumMap (Y i).1 (Y i).2))ᴴ) := by
    rw [conjTranspose_real_smul, conjTranspose_conjTranspose, hB i, smul_neg, neg_neg]
  simpa only [IsUnit.unit_spec] using mem_quadraticSubgroup_one_iff_unitaryGroup.mp
    (scaledCayley_mem_quadraticSubgroup_one_of_skewHermitian hskew)

/-- Unconditional preservation of `Matrix.specialOrthogonalGroup n ℝ` on `so(n, ℝ)`. -/
theorem stageOut_fst_mem_specialOrthogonalGroup_of_mem_so {b : Fin s → ℝ}
    {B : Matrix n n ℝ → Matrix n n ℝ} {h : ℝ} {g₀ p₀ : Matrix n n ℝ}
    {Y : Fin s → Matrix n n ℝ × Matrix n n ℝ} (hg₀ : g₀ ∈ specialOrthogonalGroup n ℝ)
    (hY : (symplecticDIRK b).IsStageSolution (hamLeftVecField B) h (g₀, p₀) Y)
    (hB : ∀ i, B (leftMomentumMap (Y i).1 (Y i).2) ∈ LieAlgebra.Orthogonal.so n ℝ) :
    ((symplecticDIRK b).stageOut (hamLeftVecField B) h (g₀, p₀) Y).1 ∈
      specialOrthogonalGroup n ℝ := by
  rw [stageOut_fst_eq_mul_stageProd_scaledCayley hY fun i ↦ by
    rw [smul_smul]; exact isUnit_one_sub_real_smul_of_mem_so (hB i) ((1 / 2 : ℝ) * (h * b i))]
  refine Submonoid.mul_mem _ hg₀ (stageProd_mem_submonoid fun i ↦
    scaledCayley_mem_specialOrthogonalGroup_of_mem_so ?_)
  rw [conjTranspose_eq_transpose_of_trivial, (LieAlgebra.Orthogonal.mem_so n ℝ _).mp (hB i)]
  exact (LieAlgebra.Orthogonal.so n ℝ).smul_mem (h * b i)
    ((LieAlgebra.Orthogonal.so n ℝ).neg_mem (hB i))

/-- Non-compact quadratic Lie algebra counterexample (`O(1, 1)` on `Fin 2`) at `h = 2`. -/
theorem exists_quadraticLieSubalgebra_not_isUnit_cayley_denom :
    ∃ (J ξ : Matrix (Fin 2) (Fin 2) ℝ), IsUnit J ∧ ξ ∈ quadraticLieSubalgebra J ∧
      ¬ IsUnit (1 - (1 / 2 : ℝ) • ((2 : ℝ) • ξ)) ∧
      ¬ ∃ Y : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ,
          (symplecticDIRK (fun _ : Fin 1 ↦ (1 : ℝ))).IsStageSolution
            (hamLeftVecField (fun _ ↦ ξᴴ)) 2 (1, 1) Y := by
  have hmat : ∀ c : ℝ, c = 1 → (1 : Matrix (Fin 2) (Fin 2) ℝ) - c • !![0, 1; 1, 0] =
      !![1, -1; -1, 1] := fun c hc ↦ by
    subst hc; ext i j; fin_cases i <;> fin_cases j <;> norm_num
  refine ⟨!![1, 0; 0, -1], !![0, 1; 1, 0], ?_, ?_, ?_, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]; norm_num
  · rw [mem_quadraticLieSubalgebra]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rw [Matrix.isUnit_iff_isUnit_det, smul_smul, hmat _ (by norm_num), Matrix.det_fin_two_of]
    norm_num
  · rintro ⟨Y, hY⟩; have h0 := interm_fst_castSucc_eq_mul hY 0
    simp only [Fin.castSucc_zero, symplecticDIRKInterm_zero, conjTranspose_conjTranspose] at h0
    rw [hmat _ (by norm_num)] at h0; have hdet := congrArg Matrix.det h0
    rw [Matrix.det_one, Matrix.det_mul, Matrix.det_fin_two_of] at hdet; norm_num at hdet

end CayleyFactorization

/-! ### Reduced Staggered Cayley SDIRK Integrator and Section 3 Main Theorem -/

section ReducedStaggeredCayley
variable {s : ℕ} {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

section Defs
variable (b : Fin s → ℝ) (B : Matrix n n 𝕜 → Matrix n n 𝕜) (h : ℝ) (μ₀ : Matrix n n 𝕜)
  (μ_r : Fin (s + 1) → Matrix n n 𝕜) (μ_c : Fin s → Matrix n n 𝕜)

/-- Reduced staggered Cayley SDIRK step on the Lie algebra dual via `dScaledCayleyInv`. -/
def IsStaggeredCayleyStep : Prop :=
  μ_r 0 = μ₀ ∧ ∀ i : Fin s,
    μ_r i.castSucc = dScaledCayleyInv ((h * b i) • B (μ_c i)) (μ_c i) ∧
      μ_r i.succ = dScaledCayleyInv (-(h * b i) • B (μ_c i)) (μ_c i)

/-- Definitional unfolding of `IsStaggeredCayleyStep`. -/
theorem isStaggeredCayleyStep_def : IsStaggeredCayleyStep b B h μ₀ μ_r μ_c =
    (μ_r 0 = μ₀ ∧ ∀ i : Fin s, μ_r i.castSucc = dScaledCayleyInv ((h * b i) • B (μ_c i)) (μ_c i) ∧
      μ_r i.succ = dScaledCayleyInv (-(h * b i) • B (μ_c i)) (μ_c i)) := by rfl

/-- Characterization of `IsStaggeredCayleyStep`. -/
@[grind =]
theorem isStaggeredCayleyStep_iff : IsStaggeredCayleyStep b B h μ₀ μ_r μ_c ↔
    μ_r 0 = μ₀ ∧ ∀ i : Fin s, μ_r i.castSucc = dScaledCayleyInv ((h * b i) • B (μ_c i)) (μ_c i) ∧
      μ_r i.succ = dScaledCayleyInv (-(h * b i) • B (μ_c i)) (μ_c i) := by rfl

/-- Reduced composition equivalence into $s$ sequential `implicitMidpointTableau` steps. -/
theorem isStaggeredCayleyStep_iff_implicitMidpoint_chain :
    IsStaggeredCayleyStep b B h μ₀ μ_r μ_c ↔ μ_r 0 = μ₀ ∧ ∀ i : Fin s,
      IsStaggeredCayleyStep implicitMidpointTableau.weights B (h * b i) (μ_r i.castSucc)
        ![μ_r i.castSucc, μ_r i.succ] ![μ_c i] := by
  have hw : implicitMidpointTableau.weights 0 = 1 := by
    rw [← symplecticDIRK_one_eq_implicitMidpoint, symplecticDIRK_weights]
  rw [isStaggeredCayleyStep_iff]; refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  rw [isStaggeredCayleyStep_iff]; refine ⟨fun hi ↦ ⟨rfl, fun j ↦ ?_⟩, fun hi ↦ ?_⟩
  · rw [Subsingleton.elim j 0]; simpa only [Fin.castSucc_zero, Fin.succ_zero_eq_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, hw, mul_one] using hi
  · simpa only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, hw, mul_one] using hi.2 0

end Defs

/-- Unconditional momentum reduction: every cotangent-bundle SDIRK stage solution `Y` induces a
reduced `IsStaggeredCayleyStep` via `leftMomentumMap` without any invertibility hypothesis. -/
theorem isStaggeredCayleyStep_of_isStageSolution {b : Fin s → ℝ} {B : Matrix n n 𝕜 → Matrix n n 𝕜}
    {h : ℝ} {g₀ p₀ : Matrix n n 𝕜} {Y : Fin s → Matrix n n 𝕜 × Matrix n n 𝕜}
    (hY : (symplecticDIRK b).IsStageSolution (hamLeftVecField B) h (g₀, p₀) Y) :
    let gp_r := symplecticDIRKInterm b (hamLeftVecField B) h (g₀, p₀) Y
    let gp₁ := (symplecticDIRK b).stageOut (hamLeftVecField B) h (g₀, p₀) Y
    IsStaggeredCayleyStep b B h (leftMomentumMap g₀ p₀)
      (fun k ↦ leftMomentumMap (gp_r k).1 (gp_r k).2) (fun i ↦ leftMomentumMap (Y i).1 (Y i).2) ∧
    leftMomentumMap (gp_r (Fin.last s)).1 (gp_r (Fin.last s)).2 =
      leftMomentumMap gp₁.1 gp₁.2 := by
  dsimp only; refine ⟨?_, by rw [symplecticDIRKInterm_last]⟩
  rw [isStaggeredCayleyStep_iff]; refine ⟨by simp [symplecticDIRKInterm_zero], fun i ↦ ⟨?_, ?_⟩⟩
  · rw [interm_fst_castSucc_eq_mul hY i, interm_snd_castSucc_eq_mul hY i, leftMomentumMap_def,
      leftMomentumMap_def, dScaledCayleyInv_def, conjTranspose_mul, conjTranspose_sub,
      conjTranspose_one, conjTranspose_real_smul, conjTranspose_conjTranspose,
      half_mul_smul_eq h (b i)]; simp only [Matrix.mul_assoc]
  · rw [interm_fst_succ_eq_mul hY i, interm_snd_succ_eq_mul hY i, leftMomentumMap_def,
      leftMomentumMap_def, dScaledCayleyInv_def, conjTranspose_mul, conjTranspose_add,
      conjTranspose_one, conjTranspose_real_smul, conjTranspose_conjTranspose,
      half_mul_smul_eq h (b i), neg_smul, smul_neg, sub_neg_eq_add, ← sub_eq_add_neg]
    simp only [Matrix.mul_assoc]

/-- Exact symmetric average identity for `dScaledCayleyInv`. -/
theorem dScaledCayleyInv_midpoint_avg (ξ μ : Matrix n n 𝕜) :
    (1 / 2 : ℝ) • (dScaledCayleyInv ξ μ + dScaledCayleyInv (-ξ) μ) =
      μ - (1 / 4 : ℝ) • (ξ * μ * ξ) := by
  rw [dScaledCayleyInv_def, dScaledCayleyInv_def, smul_neg, sub_neg_eq_add, ← sub_eq_add_neg]
  simp only [sub_mul, add_mul, mul_sub, mul_add, one_mul, mul_one, smul_mul, Matrix.mul_smul]
  module

section StepProperties
variable {b : Fin s → ℝ} {B : Matrix n n 𝕜 → Matrix n n 𝕜} {h : ℝ} {μ₀ : Matrix n n 𝕜}
  {μ_r : Fin (s + 1) → Matrix n n 𝕜} {μ_c : Fin s → Matrix n n 𝕜}

section InvertibleStages
variable (hstep : IsStaggeredCayleyStep b B h μ₀ μ_r μ_c)
  (hsub : ∀ i, IsUnit (1 - (1 / 2 : ℝ) • ((h * b i) • B (μ_c i))))
  (hadd : ∀ i, IsUnit (1 + (1 / 2 : ℝ) • ((h * b i) • B (μ_c i))))
include hstep hsub hadd

/-- Stage reconstruction formula via `dScaledCayley ((h * b i) • B (μ_c i))`. -/
theorem IsStaggeredCayleyStep.stage_eq_dScaledCayley (i : Fin s) :
    μ_c i = dScaledCayley ((h * b i) • B (μ_c i)) (μ_r i.castSucc) := by
  rw [(((isStaggeredCayleyStep_iff _ _ _ _ _ _).mp hstep).2 i).1,
    dScaledCayley_dScaledCayleyInv (hsub i) (hadd i)]

/-- Intermediate momentum update as composite differential Cayley operator. -/
theorem IsStaggeredCayleyStep.interm_succ_eq_dScaledCayleyInv_comp (i : Fin s) :
    μ_r i.succ = dScaledCayleyInv (-(h * b i) • B (μ_c i))
      (dScaledCayley ((h * b i) • B (μ_c i)) (μ_r i.castSucc)) := by
  rw [← hstep.stage_eq_dScaledCayley hsub hadd i,
    (((isStaggeredCayleyStep_iff _ _ _ _ _ _).mp hstep).2 i).2]

/-- Single-stage coadjoint similarity update via `scaledCayley ((h * b i) • B (μ_c i))`. -/
theorem IsStaggeredCayleyStep.interm_succ_eq_conj_scaledCayley (i : Fin s) :
    μ_r i.succ = scaledCayley ((h * b i) • B (μ_c i)) * μ_r i.castSucc *
      (scaledCayley ((h * b i) • B (μ_c i)))⁻¹ := by
  have hi := ((isStaggeredCayleyStep_iff _ _ _ _ _ _).mp hstep).2 i
  set ξ := (h * b i) • B (μ_c i)
  have hleft : scaledCayley ξ * (1 - (1 / 2 : ℝ) • ξ) = 1 + (1 / 2 : ℝ) • ξ := by
    rw [scaledCayley_eq_mul_inv, Matrix.mul_assoc,
      nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hsub i)), Matrix.mul_one]
  have hright : (1 + (1 / 2 : ℝ) • ξ) * (scaledCayley ξ)⁻¹ = 1 - (1 / 2 : ℝ) • ξ := by
    rw [← scaledCayley_neg (hsub i) (hadd i), scaledCayley_def, smul_neg, sub_neg_eq_add,
      ← sub_eq_add_neg, ← Matrix.mul_assoc,
      mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hadd i)), Matrix.one_mul]
  rw [hi.1, hi.2, neg_smul, dScaledCayleyInv_def, dScaledCayleyInv_def, smul_neg, sub_neg_eq_add,
    ← sub_eq_add_neg]
  symm; simp only [← Matrix.mul_assoc, hleft]; simp only [Matrix.mul_assoc, hright]; rfl

/-- Full-step ordered product representation via `stageProdRev` and `stageProd`. -/
theorem IsStaggeredCayleyStep.last_eq_stageProdRev_mul_stageProd_inv :
    μ_r (Fin.last s) = stageProdRev (fun i ↦ scaledCayley ((h * b i) • B (μ_c i))) * μ₀ *
      stageProd (fun i ↦ (scaledCayley ((h * b i) • B (μ_c i)))⁻¹) :=
  rec_last_eq_stageProdRev_mul_stageProd (((isStaggeredCayleyStep_iff _ _ _ _ _ _).mp hstep).1)
    fun i ↦ hstep.interm_succ_eq_conj_scaledCayley hsub hadd i

/-- Single-unit conjugation formula `μ_r (Fin.last s) = P * μ₀ * P⁻¹` via `stageProdRev`. -/
theorem IsStaggeredCayleyStep.last_eq_conj_stageProdRev :
    let P := stageProdRev (fun i ↦ scaledCayley ((h * b i) • B (μ_c i)))
    IsUnit P ∧ μ_r (Fin.last s) = P * μ₀ * P⁻¹ := by
  have hu := fun i ↦ isUnit_scaledCayley (hsub i) (hadd i)
  exact ⟨isUnit_stageProdRev hu, by rw [hstep.last_eq_stageProdRev_mul_stageProd_inv hsub hadd,
    stageProd_inv_eq_stageProdRev_inv hu]⟩

/-- Every intermediate reduced momentum `μ_r k` (`k : Fin (s + 1)`) is similar to `μ₀`. -/
theorem IsStaggeredCayleyStep.isSimilarTo_interm (k : Fin (s + 1)) : IsSimilarTo (μ_r k) μ₀ := by
  induction k using Fin.induction with
  | zero => rw [((isStaggeredCayleyStep_iff _ _ _ _ _ _).mp hstep).1]
  | succ i ih =>
      refine isSimilarTo_trans ?_ ih; rw [isSimilarTo_iff]
      exact ⟨scaledCayley ((h * b i) • B (μ_c i)), isUnit_scaledCayley (hsub i) (hadd i),
        hstep.interm_succ_eq_conj_scaledCayley hsub hadd i⟩

/-- **Main Isospectrality Theorem**: the reduced staggered Cayley SDIRK integrator preserves
matrix similarity across a full `s`-stage step whenever stage Cayley factors are invertible. -/
theorem IsStaggeredCayleyStep.isSimilarTo_last : IsSimilarTo (μ_r (Fin.last s)) μ₀ :=
  hstep.isSimilarTo_interm hsub hadd (Fin.last s)

/-- Conservation of `charpoly`, `det`, `trace`, Casimir trace powers `tr(μ^m)`, and spectra. -/
theorem IsStaggeredCayleyStep.isospectral_invariants_last :
    (μ_r (Fin.last s)).charpoly = μ₀.charpoly ∧ (μ_r (Fin.last s)).det = μ₀.det ∧
      (μ_r (Fin.last s)).trace = μ₀.trace ∧
      (∀ m : ℕ, ((μ_r (Fin.last s)) ^ m).trace = (μ₀ ^ m).trace) ∧
      spectrum 𝕜 (μ_r (Fin.last s)) = spectrum 𝕜 μ₀ ∧
      spectrum 𝕜 (μ_r (Fin.last s)).toLin' = spectrum 𝕜 μ₀.toLin' := by
  have hsim := hstep.isSimilarTo_last hsub hadd
  exact ⟨hsim.charpoly_eq, hsim.det_eq, hsim.trace_eq, hsim.trace_pow_eq, hsim.spectrum_eq,
    hsim.spectrum_toLin'_eq⟩

/-- Preservation of eigenvalues of `Matrix.toLin'` across a staggered Cayley SDIRK step. -/
theorem IsStaggeredCayleyStep.hasEigenvalue_toLin'_last_iff (ν : 𝕜) :
    Module.End.HasEigenvalue (μ_r (Fin.last s)).toLin' ν ↔ Module.End.HasEigenvalue μ₀.toLin' ν :=
  (hstep.isSimilarTo_last hsub hadd).hasEigenvalue_toLin'_iff ν

/-- Quadratic Lie algebra invariance of `IsStaggeredCayleyStep` on `quadraticLieSubalgebra J`. -/
theorem IsStaggeredCayleyStep.mem_quadraticLieSubalgebra {J : Matrix n n 𝕜}
    (hμ₀ : μ₀ ∈ quadraticLieSubalgebra J) (hB : ∀ i, B (μ_c i) ∈ quadraticLieSubalgebra J) :
    (∀ i : Fin s, μ_c i ∈ quadraticLieSubalgebra J) ∧
      (∀ k : Fin (s + 1), μ_r k ∈ quadraticLieSubalgebra J) := by
  have hmr : ∀ k : Fin (s + 1), μ_r k ∈ quadraticLieSubalgebra J := fun k ↦ by
    induction k using Fin.induction with
    | zero => rw [((isStaggeredCayleyStep_iff _ _ _ _ _ _).mp hstep).1]; exact hμ₀
    | succ i ih =>
        have hξ := (quadraticLieSubalgebra J).smul_mem (h * b i) (hB i)
        have hmc : μ_c i ∈ quadraticLieSubalgebra J := by
          rw [hstep.stage_eq_dScaledCayley hsub hadd i]
          exact dScaledCayley_mem_quadraticLieSubalgebra hξ ih (hsub i) (hadd i)
        rw [(((isStaggeredCayleyStep_iff _ _ _ _ _ _).mp hstep).2 i).2, neg_smul]
        exact dScaledCayleyInv_mem_quadraticLieSubalgebra
          ((quadraticLieSubalgebra J).neg_mem hξ) hmc
  refine ⟨fun i ↦ ?_, hmr⟩; rw [hstep.stage_eq_dScaledCayley hsub hadd i]
  exact dScaledCayley_mem_quadraticLieSubalgebra
    ((quadraticLieSubalgebra J).smul_mem (h * b i) (hB i)) (hmr i.castSucc) (hsub i) (hadd i)

end InvertibleStages

/-- Unconditional isospectrality of `IsStaggeredCayleyStep` for skew-Hermitian generators. -/
theorem IsStaggeredCayleyStep.isSimilarTo_last_of_skewHermitian
    (hstep : IsStaggeredCayleyStep b B h μ₀ μ_r μ_c) (hB : ∀ i, (B (μ_c i))ᴴ = -B (μ_c i)) :
    IsSimilarTo (μ_r (Fin.last s)) μ₀ :=
  hstep.isSimilarTo_last
    (fun i ↦ by
      rw [smul_smul]; exact isUnit_one_sub_real_smul_of_skewHermitian (hB i) (1 / 2 * (h * b i)))
    (fun i ↦ by
      rw [smul_smul]; exact isUnit_one_add_real_smul_of_skewHermitian (hB i) (1 / 2 * (h * b i)))

/-- Quadratic deviation between `μ_c i` and the Lie-algebra midpoint average. -/
theorem IsStaggeredCayleyStep.interm_midpoint_avg_eq
    (hstep : IsStaggeredCayleyStep b B h μ₀ μ_r μ_c) (i : Fin s) :
    (1 / 2 : ℝ) • (μ_r i.castSucc + μ_r i.succ) =
      μ_c i - ((h * b i) ^ 2 / 4) • (B (μ_c i) * μ_c i * B (μ_c i)) := by
  have hi := ((isStaggeredCayleyStep_iff _ _ _ _ _ _).mp hstep).2 i
  rw [hi.1, hi.2, neg_smul, dScaledCayleyInv_midpoint_avg]
  congr 1; simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; ring

/-- Cotangent-bundle reconstruction from a reduced staggered Cayley step: given `(g₀, p₀)` with
`leftMomentumMap g₀ p₀ = μ₀` and invertible stage Cayley factors, there exists a cotangent-bundle
stage solution `Y` of `symplecticDIRK b` projecting back to `(μ_r, μ_c)`. -/
theorem exists_isStageSolution_of_isStaggeredCayleyStep {g₀ p₀ : Matrix n n 𝕜}
    (hstep : IsStaggeredCayleyStep b B h μ₀ μ_r μ_c) (hgp₀ : leftMomentumMap g₀ p₀ = μ₀)
    (hsub : ∀ i, IsUnit (1 - (1 / 2 : ℝ) • ((h * b i) • B (μ_c i))))
    (hadd : ∀ i, IsUnit (1 + (1 / 2 : ℝ) • ((h * b i) • B (μ_c i)))) :
    ∃ Y : Fin s → Matrix n n 𝕜 × Matrix n n 𝕜,
      (symplecticDIRK b).IsStageSolution (hamLeftVecField B) h (g₀, p₀) Y ∧
      (∀ i : Fin s, leftMomentumMap (Y i).1 (Y i).2 = μ_c i) ∧
      (∀ k : Fin (s + 1),
        leftMomentumMap (symplecticDIRKInterm b (hamLeftVecField B) h (g₀, p₀) Y k).1
          (symplecticDIRKInterm b (hamLeftVecField B) h (g₀, p₀) Y k).2 = μ_r k) := by
  let g_r : Fin (s + 1) → Matrix n n 𝕜 :=
    Fin.induction g₀ (fun i g_prev ↦ g_prev * scaledCayley ((h * b i) • (B (μ_c i))ᴴ))
  let p_r : Fin (s + 1) → Matrix n n 𝕜 :=
    Fin.induction p₀ (fun i p_prev ↦ p_prev * (scaledCayley ((h * b i) • B (μ_c i)))⁻¹)
  let Y : Fin s → Matrix n n 𝕜 × Matrix n n 𝕜 := fun i ↦
    (g_r i.castSucc * (1 - (1 / 2 : ℝ) • ((h * b i) • (B (μ_c i))ᴴ))⁻¹,
      p_r i.castSucc * (1 + (1 / 2 : ℝ) • ((h * b i) • B (μ_c i)))⁻¹)
  have hmul_inv {X M : Matrix n n 𝕜} (hu : IsUnit M) : X * M⁻¹ * M = X := by
    rw [Matrix.mul_assoc, nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu), mul_one]
  have hY_g_cast (i : Fin s) : (Y i).1 * (1 - (1 / 2 : ℝ) • ((h * b i) • (B (μ_c i))ᴴ)) =
      g_r i.castSucc := hmul_inv (isUnit_one_sub_half_conj (hsub i))
  have hY_g_succ (i : Fin s) : (Y i).1 * (1 + (1 / 2 : ℝ) • ((h * b i) • (B (μ_c i))ᴴ)) =
      g_r i.succ := by dsimp only [Y, g_r]; rw [Fin.induction_succ, scaledCayley_def, mul_assoc]
  have hY_p_cast (i : Fin s) : (Y i).2 * (1 + (1 / 2 : ℝ) • ((h * b i) • B (μ_c i))) =
      p_r i.castSucc := hmul_inv (hadd i)
  have hY_p_succ (i : Fin s) : (Y i).2 * (1 - (1 / 2 : ℝ) • ((h * b i) • B (μ_c i))) =
      p_r i.succ := by
    dsimp only [Y, p_r]; rw [Fin.induction_succ, ← scaledCayley_neg (hsub i) (hadd i),
      scaledCayley_def, smul_neg, sub_neg_eq_add, ← sub_eq_add_neg, Matrix.mul_assoc]
  have hmom_r (k : Fin (s + 1)) : leftMomentumMap (g_r k) (p_r k) = μ_r k := by
    induction k using Fin.induction with
    | zero => exact hgp₀.trans (((isStaggeredCayleyStep_iff _ _ _ _ _ _).mp hstep).1).symm
    | succ i ih =>
        have hc : (scaledCayley ((h * b i) • (B (μ_c i))ᴴ))ᴴ =
            scaledCayley ((h * b i) • B (μ_c i)) := by
          rw [scaledCayley_conjTranspose, conjTranspose_real_smul, conjTranspose_conjTranspose]
        dsimp only [g_r, p_r]; rw [Fin.induction_succ, Fin.induction_succ, ← hc,
          leftMomentumMap_rightAction, ih, hc,
          (hstep.interm_succ_eq_conj_scaledCayley hsub hadd i).symm]
  have hmom_c (i : Fin s) : leftMomentumMap (Y i).1 (Y i).2 = μ_c i := by
    have hc : (1 - (1 / 2 : ℝ) • ((h * b i) • (B (μ_c i))ᴴ))ᴴ =
        1 - (1 / 2 : ℝ) • ((h * b i) • B (μ_c i)) := by
      rw [conjTranspose_sub, conjTranspose_one, conjTranspose_real_smul, conjTranspose_real_smul,
        conjTranspose_conjTranspose]
    dsimp only [Y]; rw [leftMomentumMap_def, conjTranspose_mul, conjTranspose_nonsing_inv, hc]
    conv_rhs => rw [hstep.stage_eq_dScaledCayley hsub hadd i]
    rw [dScaledCayley_def, ← hmom_r i.castSucc, leftMomentumMap_def]; simp only [Matrix.mul_assoc]
  have hrec (i : Fin s) : (g_r i.succ, p_r i.succ) =
      (g_r i.castSucc, p_r i.castSucc) + (h * b i) • hamLeftVecField B (Y i) :=
    Prod.ext
      (by simp only [Prod.fst_add, Prod.smul_fst, hamLeftVecField_fst, hmom_c i]
          rw [← hY_g_succ i, ← hY_g_cast i, mul_add, mul_sub, mul_one, Matrix.mul_smul,
            Matrix.mul_smul]; module)
      (by simp only [Prod.snd_add, Prod.smul_snd, hamLeftVecField_snd, hmom_c i]
          rw [← hY_p_succ i, ← hY_p_cast i, mul_sub, mul_add, mul_one, Matrix.mul_smul,
            Matrix.mul_smul]; module)
  have hinterm := eq_symplecticDIRKInterm_of_rec (y₀ := (g₀, p₀)) (z := fun k ↦ (g_r k, p_r k))
    rfl hrec
  refine ⟨Y, ?_, hmom_c, fun k ↦ by rw [← hinterm]; exact hmom_r k⟩
  rw [isStageSolution_symplecticDIRK_iff_midpoint_avg]; intro i; rw [← hinterm]
  exact Prod.ext
    (by simp only [Prod.fst_add, Prod.smul_fst]
        rw [← hY_g_cast i, ← hY_g_succ i, mul_sub, mul_add, mul_one]; module)
    (by simp only [Prod.snd_add, Prod.smul_snd]
        rw [← hY_p_cast i, ← hY_p_succ i, mul_add, mul_sub, mul_one]; module)

/-- Cotangent fiber lift over any invertible initial element `g₀` via `p₀ = (g₀ᴴ)⁻¹ * μ₀`. -/
theorem exists_isStageSolution_over_group_of_isStaggeredCayleyStep {g₀ : Matrix n n 𝕜}
    (hstep : IsStaggeredCayleyStep b B h μ₀ μ_r μ_c) (hu₀ : IsUnit g₀)
    (hsub : ∀ i, IsUnit (1 - (1 / 2 : ℝ) • ((h * b i) • B (μ_c i))))
    (hadd : ∀ i, IsUnit (1 + (1 / 2 : ℝ) • ((h * b i) • B (μ_c i)))) :
    ∃ Y : Fin s → Matrix n n 𝕜 × Matrix n n 𝕜,
      (symplecticDIRK b).IsStageSolution (hamLeftVecField B) h (g₀, (g₀ᴴ)⁻¹ * μ₀) Y ∧
      (∀ i : Fin s, leftMomentumMap (Y i).1 (Y i).2 = μ_c i) ∧
      (∀ k : Fin (s + 1),
        leftMomentumMap (symplecticDIRKInterm b (hamLeftVecField B) h (g₀, (g₀ᴴ)⁻¹ * μ₀) Y k).1
          (symplecticDIRKInterm b (hamLeftVecField B) h (g₀, (g₀ᴴ)⁻¹ * μ₀) Y k).2 = μ_r k) := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_conjTranspose_iff.mpr hu₀)
  refine exists_isStageSolution_of_isStaggeredCayleyStep hstep ?_ hsub hadd
  rw [leftMomentumMap_def, ← Matrix.mul_assoc, mul_nonsing_inv _ hd, Matrix.one_mul]

end StepProperties

/-- Isospectrality of the cotangent-bundle momentum readout for any node-consistent, diagonally
implicit, symplectic Butcher tableau `T` with nonzero weights and invertible stage Cayley factors.
-/
theorem isSimilarTo_momentum_stageOut_of_isSymplecticDIRK {T : ButcherTableau s}
    (hnode : T.IsNodeConsistent) (hdirk : T.IsDiagonallyImplicit) (hsymp : T.IsSymplecticTableau)
    (hb : T.HasNonzeroWeights) {B : Matrix n n 𝕜 → Matrix n n 𝕜} {h : ℝ} {g₀ p₀ : Matrix n n 𝕜}
    {Y : Fin s → Matrix n n 𝕜 × Matrix n n 𝕜}
    (hY : T.IsStageSolution (hamLeftVecField B) h (g₀, p₀) Y)
    (hsub : ∀ i,
      IsUnit (1 - (1 / 2 : ℝ) • ((h * T.weights i) • B (leftMomentumMap (Y i).1 (Y i).2))))
    (hadd : ∀ i,
      IsUnit (1 + (1 / 2 : ℝ) • ((h * T.weights i) • B (leftMomentumMap (Y i).1 (Y i).2)))) :
    let gp₁ := T.stageOut (hamLeftVecField B) h (g₀, p₀) Y
    IsSimilarTo (leftMomentumMap gp₁.1 gp₁.2) (leftMomentumMap g₀ p₀) := by
  obtain ⟨hiff, hout⟩ :=
    isStageSolution_hamLeftVecField_iff_symplecticDIRK hnode hdirk hsymp hb B h g₀ p₀ Y
  obtain ⟨hstep, hlast⟩ := isStaggeredCayleyStep_of_isStageSolution (hiff.mp hY)
  dsimp only; rw [hout, ← hlast]; exact hstep.isSimilarTo_last hsub hadd

/-- Multi-step trajectory isospectrality across `N` staggered Cayley SDIRK steps. -/
theorem isSimilarTo_trajectory_of_staggeredCayleySteps {B : Matrix n n 𝕜 → Matrix n n 𝕜}
    {b : ℕ → Fin s → ℝ} {h : ℕ → ℝ} {μ_traj : ℕ → Matrix n n 𝕜}
    {μ_r : ℕ → Fin (s + 1) → Matrix n n 𝕜} {μ_c : ℕ → Fin s → Matrix n n 𝕜} (N : ℕ)
    (hsteps : ∀ m < N, IsStaggeredCayleyStep (b m) B (h m) (μ_traj m) (μ_r m) (μ_c m) ∧
      μ_traj (m + 1) = μ_r m (Fin.last s) ∧
      (∀ i, IsUnit (1 - (1 / 2 : ℝ) • ((h m * b m i) • B (μ_c m i)))) ∧
      (∀ i, IsUnit (1 + (1 / 2 : ℝ) • ((h m * b m i) • B (μ_c m i))))) :
    IsSimilarTo (μ_traj N) (μ_traj 0) ∧
      (∀ k : ℕ, ((μ_traj N) ^ k).trace = ((μ_traj 0) ^ k).trace) ∧
      spectrum 𝕜 (μ_traj N).toLin' = spectrum 𝕜 (μ_traj 0).toLin' := by
  have hsim : IsSimilarTo (μ_traj N) (μ_traj 0) := by
    induction N with
    | zero => exact isSimilarTo_refl (μ_traj 0)
    | succ N ih =>
        have hN := hsteps N (Nat.lt_succ_self N)
        refine isSimilarTo_trans ?_ (ih fun m hm ↦ hsteps m (Nat.lt_succ_of_lt hm))
        rw [hN.2.1]; exact hN.1.isSimilarTo_last hN.2.2.1 hN.2.2.2
  exact ⟨hsim, hsim.trace_pow_eq, hsim.spectrum_toLin'_eq⟩

/-- Concrete non-vacuity and sharpness witness on `so(2, ℝ)`: there exist a cotangent-bundle
SDIRK stage solution on `SO(2)` and its reduced `IsStaggeredCayleyStep` whose stage momentum
`μ_c 0` is strictly distinct from the Lie-algebra midpoint average `(1 / 2) • (μ_r 0 + μ_r 1)`. -/
theorem exists_staggeredCayleyStep_stage_ne_interm_midpoint_avg :
    ∃ (μ₀ : Matrix (Fin 2) (Fin 2) ℝ) (μ_r : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (μ_c : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ)
      (Y : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ),
      μ_c 0 ∈ LieAlgebra.Orthogonal.so (Fin 2) ℝ ∧
      IsStaggeredCayleyStep implicitMidpointTableau.weights id 1 μ₀ μ_r μ_c ∧
      implicitMidpointTableau.IsStageSolution (hamLeftVecField id) 1 (1, μ₀) Y ∧
      leftMomentumMap (Y 0).1 (Y 0).2 = μ_c 0 ∧ μ_c 0 ≠ (1 / 2 : ℝ) • (μ_r 0 + μ_r 1) := by
  let J₂ : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
  let μ₀ : Matrix (Fin 2) (Fin 2) ℝ := dScaledCayleyInv J₂ J₂
  have hJ₂ : J₂ ∈ LieAlgebra.Orthogonal.so (Fin 2) ℝ := by
    rw [LieAlgebra.Orthogonal.mem_so]; ext i j; fin_cases i <;> fin_cases j <;> simp [J₂]
  have hw : implicitMidpointTableau.weights 0 = 1 := by
    rw [← symplecticDIRK_one_eq_implicitMidpoint, symplecticDIRK_weights]
  have hstep : IsStaggeredCayleyStep implicitMidpointTableau.weights id 1 μ₀
      ![μ₀, dScaledCayleyInv (-J₂) J₂] ![J₂] := by
    rw [isStaggeredCayleyStep_iff]; refine ⟨rfl, fun i ↦ ?_⟩
    rw [Subsingleton.elim i 0, Fin.castSucc_zero, Fin.succ_zero_eq_one, hw, mul_one, one_smul,
      neg_one_smul]; exact ⟨rfl, rfl⟩
  obtain ⟨Y, hY, hmom_c, _⟩ := exists_isStageSolution_of_isStaggeredCayleyStep hstep
    (leftMomentumMap_one_left μ₀)
    (fun i ↦ by
      rw [Subsingleton.elim i 0, hw, mul_one, one_smul]
      exact isUnit_one_sub_real_smul_of_mem_so hJ₂ (1 / 2))
    (fun i ↦ by
      rw [Subsingleton.elim i 0, hw, mul_one, one_smul]
      exact isUnit_one_add_real_smul_of_mem_so hJ₂ (1 / 2))
  have hw_fn : implicitMidpointTableau.weights = fun _ : Fin 1 ↦ (1 : ℝ) :=
    funext fun i ↦ by rw [Subsingleton.elim i 0, hw]
  rw [hw_fn, symplecticDIRK_one_eq_implicitMidpoint] at hY
  refine ⟨μ₀, _, _, Y, hJ₂, hstep, hY, hmom_c 0, fun heq ↦ ?_⟩
  have havg := hstep.interm_midpoint_avg_eq 0
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, hw, mul_one, one_pow, id_eq, ← heq] at havg
  have h01 := congrFun (congrFun havg 0) 1; simp [J₂] at h01; norm_num at h01

/-- **Disproof of the `g` vs. `p` typo in `rk_cayley.tex:165` (`rem:averaging_cotangent_bundle`)**:
On $T^*\mathrm{SO}(2)$ with 1-stage implicit midpoint (`g₀ = 1 ∈ SO(2)`, `p₀ = [[0, 1], [-1, 0]]`,
`B = id`, `h = 1`), the cotangent-bundle SDIRK stage `Y 0` satisfies the true midpoint average
`(Y 0).2 = (gp_r 0).2 + (h / 2) • k^p = (1 / 2) • ((gp_r 0).2 + (gp_r 1).2)`, whereas the
printed formula `(gp_r 0).1 + (h / 2) • k^p` (using `g` instead of `p`) is strictly unequal to
both `(Y 0).2` and `(1 / 2) • ((gp_r 0).2 + (gp_r 1).2)`. -/
theorem erratum_rem_averaging_cotangent_typo :
    let J₂ : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
    let p₀ : Matrix (Fin 2) (Fin 2) ℝ := dScaledCayleyInv J₂ J₂
    let b : Fin 1 → ℝ := implicitMidpointTableau.weights
    ∃ Y : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ,
      let gp_r := symplecticDIRKInterm b (hamLeftVecField id) 1 (1, p₀) Y
      let kp := (hamLeftVecField id (Y 0)).2
      (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ ∧
      (symplecticDIRK b).IsStageSolution (hamLeftVecField id) 1 (1, p₀) Y ∧
      (Y 0).2 = (gp_r 0).2 + ((1 * b 0) / 2) • kp ∧
      (Y 0).2 = (1 / 2 : ℝ) • ((gp_r 0).2 + (gp_r 1).2) ∧
      (gp_r 0).1 + ((1 * b 0) / 2) • kp ≠ (Y 0).2 ∧
      (gp_r 0).1 + ((1 * b 0) / 2) • kp ≠ (1 / 2 : ℝ) • ((gp_r 0).2 + (gp_r 1).2) := by
  intro J₂ p₀ b
  have hJ₂ : J₂ ∈ LieAlgebra.Orthogonal.so (Fin 2) ℝ := by
    rw [LieAlgebra.Orthogonal.mem_so]; ext i j; fin_cases i <;> fin_cases j <;> simp [J₂]
  have hw : b 0 = 1 := by
    change implicitMidpointTableau.weights 0 = 1
    rw [← symplecticDIRK_one_eq_implicitMidpoint, symplecticDIRK_weights]
  have hstep : IsStaggeredCayleyStep b id 1 p₀ ![p₀, dScaledCayleyInv (-J₂) J₂] ![J₂] := by
    rw [isStaggeredCayleyStep_iff]; refine ⟨rfl, fun i ↦ ?_⟩
    rw [Subsingleton.elim i 0, Fin.castSucc_zero, Fin.succ_zero_eq_one, hw, mul_one, one_smul,
      neg_one_smul]; exact ⟨rfl, rfl⟩
  obtain ⟨Y, hY, hmom_c, _⟩ := exists_isStageSolution_of_isStaggeredCayleyStep hstep
    (leftMomentumMap_one_left p₀)
    (fun i ↦ by
      rw [Subsingleton.elim i 0, hw, mul_one, one_smul]
      exact isUnit_one_sub_real_smul_of_mem_so hJ₂ (1 / 2))
    (fun i ↦ by
      rw [Subsingleton.elim i 0, hw, mul_one, one_smul]
      exact isUnit_one_add_real_smul_of_mem_so hJ₂ (1 / 2))
  have havg := stage_eq_cotangent_midpoint_avg hY 0
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one] at havg
  let gp_r := symplecticDIRKInterm b (hamLeftVecField id) 1 (1, p₀) Y
  let kp := (hamLeftVecField id (Y 0)).2
  have h1_so : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
    Submonoid.one_mem _
  have hneq1 : (gp_r 0).1 + ((1 * b 0) / 2) • kp ≠ (Y 0).2 := by
    intro heq
    have hgpr0 : gp_r 0 = (1, p₀) :=
      symplecticDIRKInterm_zero b (hamLeftVecField id) 1 (1, p₀) Y
    have hgp_eq : (gp_r 0).1 = (gp_r 0).2 := by
      have h1 := heq.trans havg.2.1
      dsimp only [gp_r, kp] at h1 ⊢
      exact add_right_cancel h1
    rw [hgpr0] at hgp_eq
    have h00 := congrFun (congrFun hgp_eq 0) 0
    simp only [Matrix.one_apply, ↓reduceIte, p₀, dScaledCayleyInv_def, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      J₂] at h00
    norm_num at h00
  exact ⟨Y, h1_so, hY, havg.2.1, havg.2.2, hneq1, fun heq ↦ hneq1 (heq.trans havg.2.2.symm)⟩

end ReducedStaggeredCayley

end Papers.arxiv_2112_13721

end
