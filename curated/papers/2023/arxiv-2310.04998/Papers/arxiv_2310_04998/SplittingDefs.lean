module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anand Srinivasan, Jose E. Castillo, "High
   Order Mimetic Symplectic Methods For Hamiltonian Systems", arXiv:2310.04998 (v1),
   https://arxiv.org/abs/2310.04998. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.SeparableSplitting
public import PaperLib.NumericalAnalysis.TimeIntegration.SymmetricComposition

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.NumericalAnalysis.TimeIntegration.AutonomousTaylor

/-!
# Block-Shear Linear Generators, Nonlinear Lie-Series Jets, and Fourth-Order Splitting

Defines the block-off-diagonal linear generators (`blockLinOp`, `blockVelOp`, `blockForceOp`),
the second- and fourth-order truncated exponential polynomials (`blockTaylor2`, `blockTaylor4`),
the eight-word linear splitting jet `SplittingJet4`, and the full 30-word degree-4 nonlinear
Lie-series splitting jet `FullSplittingJet4` used in Section 3 of Srinivasan and Castillo,
*High Order Mimetic Symplectic Methods For Hamiltonian Systems* (`arXiv:2310.04998v1`), to certify
fourth-order local accuracy of separable splitting integrators on both linear systems and general
smooth nonlinear separable Hamiltonian systems under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2310.04998».blockLinOp`, `Papers.«arxiv-2310.04998».blockVelOp`,
  `Papers.«arxiv-2310.04998».blockForceOp`
- `Papers.«arxiv-2310.04998».blockTaylor2`, `Papers.«arxiv-2310.04998».blockTaylor4`
- `Papers.«arxiv-2310.04998».SplittingJet4`, `Papers.«arxiv-2310.04998».splittingJet4`
- `Papers.«arxiv-2310.04998».algebraSplittingProd_sub_taylor4`,
  `Papers.«arxiv-2310.04998».splittingStep_eq_jet4`,
  `Papers.«arxiv-2310.04998».splittingStep_sub_blockTaylor4_of_jet4`
- `Papers.«arxiv-2310.04998».lieVelOp`, `Papers.«arxiv-2310.04998».lieForceOp`,
  `Papers.«arxiv-2310.04998».evalSplittingWord`,
  `Papers.«arxiv-2310.04998».splittingSeriesCoeff`,
  `Papers.«arxiv-2310.04998».iteratedDeriv_splittingStep`,
  `Papers.«arxiv-2310.04998».splittingStep_hasSmoothLocalOrder_of_series`,
  `Papers.«arxiv-2310.04998».FullSplittingJet4`, `Papers.«arxiv-2310.04998».fullSplittingJet4`,
  `Papers.«arxiv-2310.04998».splittingStep_hasSmoothLocalOrder_four_of_fullJet4`

## Source correspondence

- `SymplecticMethods_Report.tex`, Section 3.2–3.3 (lines 263–299).
-/

public section

namespace Papers.arxiv_2310_04998

/-! ### 1. Block-Shear Linear Generators and Truncated Exponentials -/

section BlockLinearGenerator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Block-off-diagonal continuous linear generator `(u, v) ↦ (L_v v, L_u u)` of `u_t = L_v v`,
`v_t = L_u u` on `E × E`. -/
def blockLinOp (L_v L_u : E →L[ℝ] E) : (E × E) →L[ℝ] (E × E) :=
  (L_v.comp (ContinuousLinearMap.snd ℝ E E)).prod (L_u.comp (ContinuousLinearMap.fst ℝ E E))

lemma blockLinOp_def (L_v L_u : E →L[ℝ] E) : blockLinOp L_v L_u =
    (L_v.comp (ContinuousLinearMap.snd ℝ E E)).prod
      (L_u.comp (ContinuousLinearMap.fst ℝ E E)) := by rfl

@[simp, grind =] lemma blockLinOp_apply (L_v L_u : E →L[ℝ] E) (z : E × E) :
    blockLinOp L_v L_u z = (L_v z.2, L_u z.1) := by rfl
@[grind =] lemma blockLinOp_fst (L_v L_u : E →L[ℝ] E) (z : E × E) :
    (blockLinOp L_v L_u z).1 = L_v z.2 := by rfl
@[grind =] lemma blockLinOp_snd (L_v L_u : E →L[ℝ] E) (z : E × E) :
    (blockLinOp L_v L_u z).2 = L_u z.1 := by rfl

/-- Velocity-only shear continuous linear generator `(u, v) ↦ (L_v v, 0)` on `E × E`. -/
def blockVelOp (L_v : E →L[ℝ] E) : (E × E) →L[ℝ] (E × E) := blockLinOp L_v 0
lemma blockVelOp_def (L_v : E →L[ℝ] E) : blockVelOp L_v = blockLinOp L_v 0 := by rfl
@[simp, grind =] lemma blockVelOp_apply (L_v : E →L[ℝ] E) (z : E × E) :
    blockVelOp L_v z = (L_v z.2, 0) := by rfl

/-- Force-only shear continuous linear generator `(u, v) ↦ (0, L_u u)` on `E × E`. -/
def blockForceOp (L_u : E →L[ℝ] E) : (E × E) →L[ℝ] (E × E) := blockLinOp 0 L_u
lemma blockForceOp_def (L_u : E →L[ℝ] E) : blockForceOp L_u = blockLinOp 0 L_u := by rfl
@[simp, grind =] lemma blockForceOp_apply (L_u : E →L[ℝ] E) (z : E × E) :
    blockForceOp L_u z = (0, L_u z.1) := by rfl

/-- Decomposition `blockLinOp L_v L_u = blockVelOp L_v + blockForceOp L_u`. -/
theorem blockLinOp_eq_add (L_v L_u : E →L[ℝ] E) :
    blockLinOp L_v L_u = blockVelOp L_v + blockForceOp L_u := by ext z <;> simp

/-- Square-zero nilpotency `(blockVelOp L_v) ^ 2 = 0`. -/
theorem blockVelOp_sq_zero (L_v : E →L[ℝ] E) : (blockVelOp L_v) ^ 2 = 0 := by ext z <;> simp [sq]

/-- Square-zero nilpotency `(blockForceOp L_u) ^ 2 = 0`. -/
theorem blockForceOp_sq_zero (L_u : E →L[ℝ] E) : (blockForceOp L_u) ^ 2 = 0 := by
  ext z <;> simp [sq]

/-- Second-order truncated exponential polynomial
`∑ m ∈ Finset.range 3, (dt ^ m / m!) • (blockLinOp L_v L_u) ^ m z` on `E × E`. -/
noncomputable def blockTaylor2 (L_v L_u : E →L[ℝ] E) (dt : ℝ) (z : E × E) : E × E :=
  ∑ m ∈ Finset.range 3, (dt ^ m / (m.factorial : ℝ)) • (((blockLinOp L_v L_u) ^ m) z)

lemma blockTaylor2_def (L_v L_u : E →L[ℝ] E) (dt : ℝ) (z : E × E) : blockTaylor2 L_v L_u dt z =
    ∑ m ∈ Finset.range 3, (dt ^ m / (m.factorial : ℝ)) • (((blockLinOp L_v L_u) ^ m) z) := by rfl

/-- Fourth-order truncated exponential polynomial
`∑ m ∈ Finset.range 5, (dt ^ m / m!) • (blockLinOp L_v L_u) ^ m z` on `E × E`. -/
noncomputable def blockTaylor4 (L_v L_u : E →L[ℝ] E) (dt : ℝ) (z : E × E) : E × E :=
  ∑ m ∈ Finset.range 5, (dt ^ m / (m.factorial : ℝ)) • (((blockLinOp L_v L_u) ^ m) z)

lemma blockTaylor4_def (L_v L_u : E →L[ℝ] E) (dt : ℝ) (z : E × E) : blockTaylor4 L_v L_u dt z =
    ∑ m ∈ Finset.range 5, (dt ^ m / (m.factorial : ℝ)) • (((blockLinOp L_v L_u) ^ m) z) := by rfl

/-- Explicit componentwise expansion of `blockTaylor2`. -/
theorem blockTaylor2_eq (L_v L_u : E →L[ℝ] E) (dt : ℝ) (z : E × E) :
    blockTaylor2 L_v L_u dt z = (z.1 + dt • L_v z.2 + (dt ^ 2 / 2) • L_v (L_u z.1),
        z.2 + dt • L_u z.1 + (dt ^ 2 / 2) • L_u (L_v z.2)) := by
  rw [blockTaylor2_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
    pow_zero, pow_one, one_smul, div_one]
  have h2 : ((blockLinOp L_v L_u) ^ 2) z = (L_v (L_u z.1), L_u (L_v z.2)) := by
    change blockLinOp L_v L_u (blockLinOp L_v L_u z) = _; simp
  rw [h2]; ext <;> simp [add_assoc]

/-- Explicit componentwise expansion of `blockTaylor4`. -/
theorem blockTaylor4_eq (L_v L_u : E →L[ℝ] E) (dt : ℝ) (z : E × E) :
    blockTaylor4 L_v L_u dt z =
      (z.1 + dt • L_v z.2 + (dt ^ 2 / 2) • L_v (L_u z.1) +
         (dt ^ 3 / 6) • L_v (L_u (L_v z.2)) + (dt ^ 4 / 24) • L_v (L_u (L_v (L_u z.1))),
       z.2 + dt • L_u z.1 + (dt ^ 2 / 2) • L_u (L_v z.2) +
         (dt ^ 3 / 6) • L_u (L_v (L_u z.1)) + (dt ^ 4 / 24) • L_u (L_v (L_u (L_v z.2)))) := by
  rw [blockTaylor4_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hf : (0 : ℕ).factorial = 1 ∧ (1 : ℕ).factorial = 1 ∧ (2 : ℕ).factorial = 2 ∧
      (3 : ℕ).factorial = 6 ∧ (4 : ℕ).factorial = 24 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2]
  have hp0 : ((blockLinOp L_v L_u) ^ 0) z = z := by rfl
  have hp1 : ((blockLinOp L_v L_u) ^ 1) z = (L_v z.2, L_u z.1) := by simp
  have hp2 : ((blockLinOp L_v L_u) ^ 2) z = (L_v (L_u z.1), L_u (L_v z.2)) := by
    change blockLinOp L_v L_u (((blockLinOp L_v L_u) ^ 1) z) = _; rw [hp1]; simp
  have hp3 : ((blockLinOp L_v L_u) ^ 3) z = (L_v (L_u (L_v z.2)), L_u (L_v (L_u z.1))) := by
    change blockLinOp L_v L_u (((blockLinOp L_v L_u) ^ 2) z) = _; rw [hp2]; simp
  have hp4 : ((blockLinOp L_v L_u) ^ 4) z =
      (L_v (L_u (L_v (L_u z.1))), L_u (L_v (L_u (L_v z.2)))) := by
    change blockLinOp L_v L_u (((blockLinOp L_v L_u) ^ 3) z) = _; rw [hp3]; simp
  rw [hp0, hp1, hp2, hp3, hp4]; norm_num; ext <;> simp [add_assoc]
end BlockLinearGenerator

/-! ### 2. Eight-Word Degree-4 Free-Algebra Splitting Jet -/

section SplittingJet
/-- Eight-word degree-`≤ 4` free-algebra coefficient tuple `(wA, wB, wAB, wBA, wABA, wBAB, wABAB,
wBABA)` of an alternating shear splitting scheme (`Sum.inr c`: `u` from `v`; `Sum.inl d`: `v`
from `u`). -/
structure SplittingJet4 where
  /-- First-order velocity word `A`. -/
  wA : ℝ
  /-- First-order force word `B`. -/
  wB : ℝ
  /-- Second-order word `A B`. -/
  wAB : ℝ
  /-- Second-order word `B A`. -/
  wBA : ℝ
  /-- Third-order word `A B A`. -/
  wABA : ℝ
  /-- Third-order word `B A B`. -/
  wBAB : ℝ
  /-- Fourth-order word `A B A B`. -/
  wABAB : ℝ
  /-- Fourth-order word `B A B A`. -/
  wBABA : ℝ

/-- Step transition of `SplittingJet4` under a single stage `st : ℝ ⊕ ℝ`. -/
def SplittingJet4.step (j : SplittingJet4) : ℝ ⊕ ℝ → SplittingJet4
  | Sum.inl d => { j with wB := j.wB + d, wBA := j.wBA + d * j.wA,
                          wBAB := j.wBAB + d * j.wAB, wBABA := j.wBABA + d * j.wABA }
  | Sum.inr c => { j with wA := j.wA + c, wAB := j.wAB + c * j.wB,
                          wABA := j.wABA + c * j.wBA, wABAB := j.wABAB + c * j.wBAB }

lemma SplittingJet4.step_def (j : SplittingJet4) (st : ℝ ⊕ ℝ) : j.step st = match st with
    | Sum.inl d => { j with wB := j.wB + d, wBA := j.wBA + d * j.wA,
                            wBAB := j.wBAB + d * j.wAB, wBABA := j.wBABA + d * j.wABA }
    | Sum.inr c => { j with wA := j.wA + c, wAB := j.wAB + c * j.wB,
                            wABA := j.wABA + c * j.wBA, wABAB := j.wABAB + c * j.wBAB } := by rfl
@[simp, grind =] lemma SplittingJet4.step_inl (j : SplittingJet4) (d : ℝ) :
    j.step (Sum.inl d) =
      { wA := j.wA, wB := j.wB + d, wAB := j.wAB, wBA := j.wBA + d * j.wA,
        wABA := j.wABA, wBAB := j.wBAB + d * j.wAB, wABAB := j.wABAB,
        wBABA := j.wBABA + d * j.wABA } := by rfl
@[simp, grind =] lemma SplittingJet4.step_inr (j : SplittingJet4) (c : ℝ) :
    j.step (Sum.inr c) =
      { wA := j.wA + c, wB := j.wB, wAB := j.wAB + c * j.wB, wBA := j.wBA,
        wABA := j.wABA + c * j.wBA, wBAB := j.wBAB, wABAB := j.wABAB + c * j.wBAB,
        wBABA := j.wBABA } := by rfl

/-- Accumulated degree-`≤ 4` word coefficients of a stage list `stages : List (ℝ ⊕ ℝ)`. -/
def splittingJet4 (stages : List (ℝ ⊕ ℝ)) : SplittingJet4 :=
  stages.foldl SplittingJet4.step ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
lemma splittingJet4_def (stages : List (ℝ ⊕ ℝ)) :
    splittingJet4 stages = stages.foldl SplittingJet4.step ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ := by rfl
@[simp, grind =] lemma splittingJet4_nil : splittingJet4 [] = ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ := by rfl

section AlgebraJet4
variable {ℛ : Type*} [Ring ℛ] [Algebra ℝ ℛ]

/-- Elementary affine shear factor `1 + (c * dt) • A` or `1 + (d * dt) • B` in `ℛ`. -/
def algebraStageFactor (A B : ℛ) (dt : ℝ) : ℝ ⊕ ℝ → ℛ
  | Sum.inl d => 1 + (d * dt) • B
  | Sum.inr c => 1 + (c * dt) • A
lemma algebraStageFactor_def (A B : ℛ) (dt : ℝ) (st : ℝ ⊕ ℝ) :
    algebraStageFactor A B dt st = match st with
      | Sum.inl d => 1 + (d * dt) • B | Sum.inr c => 1 + (c * dt) • A := by rfl
@[simp, grind =] lemma algebraStageFactor_inl (A B : ℛ) (dt d : ℝ) :
    algebraStageFactor A B dt (Sum.inl d) = 1 + (d * dt) • B := by rfl
@[simp, grind =] lemma algebraStageFactor_inr (A B : ℛ) (dt c : ℝ) :
    algebraStageFactor A B dt (Sum.inr c) = 1 + (c * dt) • A := by rfl

/-- Ordered left-product of affine shear factors along `stages : List (ℝ ⊕ ℝ)` in `ℛ`. -/
def algebraSplittingProd (A B : ℛ) (stages : List (ℝ ⊕ ℝ)) (dt : ℝ) : ℛ :=
  stages.foldl (fun acc st ↦ algebraStageFactor A B dt st * acc) 1
lemma algebraSplittingProd_def (A B : ℛ) (stages : List (ℝ ⊕ ℝ)) (dt : ℝ) :
    algebraSplittingProd A B stages dt =
      stages.foldl (fun acc st ↦ algebraStageFactor A B dt st * acc) 1 := by rfl
@[simp, grind =] lemma algebraSplittingProd_nil (A B : ℛ) (dt : ℝ) :
    algebraSplittingProd A B [] dt = 1 := by rfl

/-- Fourth-order truncated exponential `∑ m ∈ Finset.range 5, (dt ^ m / m!) • (A + B) ^ m` in
`ℛ`. -/
noncomputable def algebraTaylor4 (A B : ℛ) (dt : ℝ) : ℛ :=
  ∑ m ∈ Finset.range 5, (dt ^ m / (m.factorial : ℝ)) • (A + B) ^ m
lemma algebraTaylor4_def (A B : ℛ) (dt : ℝ) : algebraTaylor4 A B dt =
    ∑ m ∈ Finset.range 5, (dt ^ m / (m.factorial : ℝ)) • (A + B) ^ m := by rfl

/-- Recursive degree-`≥ 5` algebra remainder pair `(remA, remB)` in `ℛ × ℛ`. -/
def algebraRem4Aux (A B : ℛ) (dt : ℝ) : List (ℝ ⊕ ℝ) → SplittingJet4 → ℛ × ℛ → ℛ × ℛ
  | [], _, rem => rem
  | Sum.inl d :: rest, j, rem => algebraRem4Aux A B dt rest (j.step (Sum.inl d))
      (rem.1, rem.2 + d • (B * (j.wABAB • (A * B * A * B) + dt • rem.1)))
  | Sum.inr c :: rest, j, rem => algebraRem4Aux A B dt rest (j.step (Sum.inr c))
      (rem.1 + c • (A * (j.wBABA • (B * A * B * A) + dt • rem.2)), rem.2)
lemma algebraRem4Aux_def (A B : ℛ) (dt : ℝ) (stages : List (ℝ ⊕ ℝ)) (j : SplittingJet4)
    (rem : ℛ × ℛ) : algebraRem4Aux A B dt stages j rem = match stages with
      | [] => rem
      | Sum.inl d :: rest => algebraRem4Aux A B dt rest (j.step (Sum.inl d))
          (rem.1, rem.2 + d • (B * (j.wABAB • (A * B * A * B) + dt • rem.1)))
      | Sum.inr c :: rest => algebraRem4Aux A B dt rest (j.step (Sum.inr c))
          (rem.1 + c • (A * (j.wBABA • (B * A * B * A) + dt • rem.2)), rem.2) := by
  cases stages with | nil => cases j; rfl | cons st _ => cases st <;> rfl
@[simp, grind =] lemma algebraRem4Aux_nil (A B : ℛ) (dt : ℝ) (j : SplittingJet4) (rem : ℛ × ℛ) :
    algebraRem4Aux A B dt [] j rem = rem := by rfl

/-- Exact degree-`≥ 5` algebra remainder of `algebraSplittingProd` for `A^2 = 0`, `B^2 = 0`. -/
def algebraRem4 (A B : ℛ) (stages : List (ℝ ⊕ ℝ)) (dt : ℝ) : ℛ :=
  let r := algebraRem4Aux A B dt stages ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ (0, 0); r.1 + r.2
lemma algebraRem4_def (A B : ℛ) (stages : List (ℝ ⊕ ℝ)) (dt : ℝ) : algebraRem4 A B stages dt =
    (algebraRem4Aux A B dt stages ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ (0, 0)).1 +
      (algebraRem4Aux A B dt stages ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ (0, 0)).2 := by rfl

omit [Algebra ℝ ℛ] in
private lemma mul_zero_of_sq_zero {X Y : ℛ} (hX : X ^ 2 = 0) : X * (X * Y) = 0 := by
  rw [← mul_assoc, ← sq, hX, zero_mul]

private theorem algebraSplittingProd_aux {A B : ℛ} (hA : A ^ 2 = 0) (hB : B ^ 2 = 0)
    (dt : ℝ) (stages : List (ℝ ⊕ ℝ)) (j : SplittingJet4) (rem : ℛ × ℛ)
    (hrem1 : ∃ u : ℛ, rem.1 = A * u) (hrem2 : ∃ v : ℛ, rem.2 = B * v) :
    stages.foldl (fun acc st ↦ algebraStageFactor A B dt st * acc)
      (1 + ((dt * j.wA) • A + (dt ^ 2 * j.wAB) • (A * B) + (dt ^ 3 * j.wABA) • (A * (B * A)) +
              (dt ^ 4 * j.wABAB) • (A * (B * (A * B))) + dt ^ 5 • rem.1) +
           ((dt * j.wB) • B + (dt ^ 2 * j.wBA) • (B * A) + (dt ^ 3 * j.wBAB) • (B * (A * B)) +
              (dt ^ 4 * j.wBABA) • (B * (A * (B * A))) + dt ^ 5 • rem.2)) =
    let jF := stages.foldl SplittingJet4.step j; let rF := algebraRem4Aux A B dt stages j rem
    1 + ((dt * jF.wA) • A + (dt ^ 2 * jF.wAB) • (A * B) + (dt ^ 3 * jF.wABA) • (A * (B * A)) +
           (dt ^ 4 * jF.wABAB) • (A * (B * (A * B))) + dt ^ 5 • rF.1) +
        ((dt * jF.wB) • B + (dt ^ 2 * jF.wBA) • (B * A) + (dt ^ 3 * jF.wBAB) • (B * (A * B)) +
           (dt ^ 4 * jF.wBABA) • (B * (A * (B * A))) + dt ^ 5 • rF.2) := by
  induction stages generalizing j rem with
  | nil => rfl
  | cons st rest ih =>
    rcases hrem1 with ⟨u0, hu0⟩; rcases hrem2 with ⟨v0, hv0⟩
    cases st with
    | inl d =>
      simp only [List.foldl_cons, algebraStageFactor_inl, algebraRem4Aux]
      rw [← ih (j.step (Sum.inl d))
        (rem.1, rem.2 + d • (B * (j.wABAB • (A * B * A * B) + dt • rem.1))) ⟨u0, hu0⟩
        ⟨v0 + d • (j.wABAB • (A * B * A * B) + dt • rem.1), by
          change rem.2 + d • (B * (j.wABAB • (A * B * A * B) + dt • rem.1)) = _
          rw [hv0, ← mul_smul_comm, ← mul_add]⟩]
      congr 1
      have hB2 : B * B = 0 := by simpa [sq] using hB
      have hB_Z : ∀ y : ℛ, B * (B * y) = 0 := fun _ ↦ mul_zero_of_sq_zero hB
      have hB_rem2 : B * rem.2 = 0 := by rw [hv0, mul_zero_of_sq_zero hB]
      simp only [SplittingJet4.step_inl, add_mul, one_mul, smul_mul_assoc, mul_add, mul_one,
        mul_smul_comm, mul_assoc, hB2, hB_Z, hB_rem2, smul_zero, add_zero, smul_add,
        smul_smul, add_smul]
      have e2 : dt * (j.wA * (d * dt)) = dt ^ 2 * (d * j.wA) := by ring
      have e3 : dt ^ 2 * (j.wAB * (d * dt)) = dt ^ 3 * (d * j.wAB) := by ring
      have e4 : dt ^ 3 * (j.wABA * (d * dt)) = dt ^ 4 * (d * j.wABA) := by ring
      have e5 : dt ^ 4 * (j.wABAB * (d * dt)) = dt ^ 5 * (d * j.wABAB) := by ring
      have e6 : dt * d = d * dt := by ring
      rw [e2, e3, e4, e5, e6]; abel
    | inr c =>
      simp only [List.foldl_cons, algebraStageFactor_inr, algebraRem4Aux]
      rw [← ih (j.step (Sum.inr c))
        (rem.1 + c • (A * (j.wBABA • (B * A * B * A) + dt • rem.2)), rem.2)
        ⟨u0 + c • (j.wBABA • (B * A * B * A) + dt • rem.2), by
          change rem.1 + c • (A * (j.wBABA • (B * A * B * A) + dt • rem.2)) = _
          rw [hu0, ← mul_smul_comm, ← mul_add]⟩ ⟨v0, hv0⟩]
      congr 1
      have hA2 : A * A = 0 := by simpa [sq] using hA
      have hA_Z : ∀ y : ℛ, A * (A * y) = 0 := fun _ ↦ mul_zero_of_sq_zero hA
      have hA_rem1 : A * rem.1 = 0 := by rw [hu0, mul_zero_of_sq_zero hA]
      simp only [SplittingJet4.step_inr, add_mul, one_mul, smul_mul_assoc, mul_add, mul_one,
        mul_smul_comm, mul_assoc, hA2, hA_Z, hA_rem1, smul_zero, add_zero, smul_add,
        smul_smul, add_smul]
      have e2 : dt * (j.wB * (c * dt)) = dt ^ 2 * (c * j.wB) := by ring
      have e3 : dt ^ 2 * (j.wBA * (c * dt)) = dt ^ 3 * (c * j.wBA) := by ring
      have e4 : dt ^ 3 * (j.wBAB * (c * dt)) = dt ^ 4 * (c * j.wBAB) := by ring
      have e5 : dt ^ 4 * (j.wBABA * (c * dt)) = dt ^ 5 * (c * j.wBABA) := by ring
      have e6 : dt * c = c * dt := by ring
      rw [e2, e3, e4, e5, e6]; abel

/-- Universal fourth-order jet expansion of `algebraSplittingProd A B stages dt` in any associative
`ℝ`-algebra `ℛ` generated by square-zero elements `A ^ 2 = 0`, `B ^ 2 = 0`. -/
theorem algebraSplittingProd_eq_jet4 {A B : ℛ} (hA : A ^ 2 = 0) (hB : B ^ 2 = 0)
    (stages : List (ℝ ⊕ ℝ)) (dt : ℝ) : algebraSplittingProd A B stages dt =
      let j := splittingJet4 stages
      1 + ((dt * j.wA) • A + (dt ^ 2 * j.wAB) • (A * B) + (dt ^ 3 * j.wABA) • (A * B * A) +
             (dt ^ 4 * j.wABAB) • (A * B * A * B)) +
          ((dt * j.wB) • B + (dt ^ 2 * j.wBA) • (B * A) + (dt ^ 3 * j.wBAB) • (B * A * B) +
             (dt ^ 4 * j.wBABA) • (B * A * B * A)) + dt ^ 5 • algebraRem4 A B stages dt := by
  have h := algebraSplittingProd_aux hA hB dt stages ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ (0, 0)
    ⟨0, by simp⟩ ⟨0, by simp⟩
  simp only [mul_zero, zero_smul, add_zero, smul_zero] at h
  rw [algebraSplittingProd_def, h, ← splittingJet4_def, algebraRem4_def]
  simp only [smul_add, mul_assoc]; abel

private theorem algebraTaylor4_of_sq_zero {A B : ℛ} (hA : A ^ 2 = 0) (hB : B ^ 2 = 0) (dt : ℝ) :
    algebraTaylor4 A B dt = 1 + dt • A + dt • B + (dt ^ 2 * (1 / 2)) • (A * B) +
      (dt ^ 2 * (1 / 2)) • (B * A) + (dt ^ 3 * (1 / 6)) • (A * B * A) +
      (dt ^ 3 * (1 / 6)) • (B * A * B) + (dt ^ 4 * (1 / 24)) • (A * B * A * B) +
      (dt ^ 4 * (1 / 24)) • (B * A * B * A) := by
  rw [algebraTaylor4_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hf : (0 : ℕ).factorial = 1 ∧ (1 : ℕ).factorial = 1 ∧ (2 : ℕ).factorial = 2 ∧
      (3 : ℕ).factorial = 6 ∧ (4 : ℕ).factorial = 24 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2]
  have hA2 : A * A = 0 := by simpa [sq] using hA
  have hB2 : B * B = 0 := by simpa [sq] using hB
  have hp2 : (A + B) ^ 2 = A * B + B * A := by
    rw [sq, add_mul, mul_add, mul_add, hA2, hB2, zero_add, add_zero]
  have hp3 : (A + B) ^ 3 = A * B * A + B * A * B := by
    calc (A + B) ^ 3 = (A + B) ^ 2 * (A + B) := pow_succ (A + B) 2
      _ = A * B * A + A * (B * B) + B * (A * A) + B * A * B := by
            rw [hp2]; simp only [add_mul, mul_add, mul_assoc]; abel
      _ = A * B * A + B * A * B := by rw [hA2, hB2, mul_zero, mul_zero, add_zero, add_zero]
  have hp4 : (A + B) ^ 4 = A * B * A * B + B * A * B * A := by
    calc (A + B) ^ 4 = (A + B) ^ 3 * (A + B) := pow_succ (A + B) 3
      _ = A * B * (A * A) + A * B * A * B + B * A * B * A + B * A * (B * B) := by
            rw [hp3]; simp only [add_mul, mul_add, mul_assoc]; abel
      _ = A * B * A * B + B * A * B * A := by
            rw [hA2, hB2, mul_zero, mul_zero, zero_add, add_zero]
  rw [pow_zero, pow_one, hp2, hp3, hp4]
  simp only [Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, div_one, one_smul, smul_add,
    ← div_eq_mul_one_div]; abel

/-- Universal fourth-order accuracy in any associative `ℝ`-algebra `ℛ` generated by square-zero
elements `A, B`: whenever `splittingJet4 stages` matches the exponential weights through degree 4,
`algebraSplittingProd A B stages dt - algebraTaylor4 A B dt` equals
`dt ^ 5 • algebraRem4 A B stages dt`. -/
theorem algebraSplittingProd_sub_taylor4 {A B : ℛ} (hA : A ^ 2 = 0) (hB : B ^ 2 = 0)
    (stages : List (ℝ ⊕ ℝ))
    (hj : splittingJet4 stages = ⟨1, 1, 1 / 2, 1 / 2, 1 / 6, 1 / 6, 1 / 24, 1 / 24⟩)
    (dt : ℝ) : algebraSplittingProd A B stages dt - algebraTaylor4 A B dt =
      dt ^ 5 • algebraRem4 A B stages dt := by
  rw [algebraSplittingProd_eq_jet4 hA hB stages dt, hj, algebraTaylor4_of_sq_zero hA hB dt]
  simp only [mul_one, mul_assoc]; abel
end AlgebraJet4

section LinearJet4
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exact degree-`≥ 5` remainder vector `(remU, remV)` of `splittingStep L_u L_v stages dt z`,
realized via `algebraRem4 (blockVelOp L_v) (blockForceOp L_u)`. -/
def splittingRem4 (L_v L_u : E →L[ℝ] E) (stages : List (ℝ ⊕ ℝ)) (dt : ℝ) (z : E × E) : E × E :=
  algebraRem4 (blockVelOp L_v) (blockForceOp L_u) stages dt z
lemma splittingRem4_def (L_v L_u : E →L[ℝ] E) (stages : List (ℝ ⊕ ℝ)) (dt : ℝ) (z : E × E) :
    splittingRem4 L_v L_u stages dt z =
      algebraRem4 (blockVelOp L_v) (blockForceOp L_u) stages dt z := by rfl
@[simp, grind =] lemma splittingRem4_apply (L_v L_u : E →L[ℝ] E) (stages : List (ℝ ⊕ ℝ))
    (dt : ℝ) (z : E × E) : splittingRem4 L_v L_u stages dt z =
      algebraRem4 (blockVelOp L_v) (blockForceOp L_u) stages dt z := by rfl

private lemma algebraSplittingProd_block_apply (L_v L_u : E →L[ℝ] E)
    (stages : List (ℝ ⊕ ℝ)) (dt : ℝ) (z : E × E) :
    algebraSplittingProd (blockVelOp L_v) (blockForceOp L_u) stages dt z =
      SeparableSplitting.splittingStep L_u L_v stages dt z := by
  have haux : ∀ (s : List (ℝ ⊕ ℝ)) (M : (E × E) →L[ℝ] (E × E)),
      (s.foldl (fun acc st ↦ algebraStageFactor (blockVelOp L_v) (blockForceOp L_u) dt st * acc)
        M) z = SeparableSplitting.splittingStep L_u L_v s dt (M z) := by
    intro s; induction s with
    | nil => intro M; rfl
    | cons st rest ih =>
      intro M; simp only [List.foldl_cons, SeparableSplitting.splittingStep_cons]; rw [ih]
      congr 1; cases st with
      | inl d => ext <;> simp [SeparableSplitting.driftStep_def]
      | inr c => ext <;> simp [SeparableSplitting.kickStep_def]
  exact haux stages 1

/-- Universal fourth-order jet expansion of `SeparableSplitting.splittingStep L_u L_v stages dt z`
for any continuous linear operators `L_v, L_u : E →L[ℝ] E`. -/
theorem splittingStep_eq_jet4 (L_v L_u : E →L[ℝ] E) (stages : List (ℝ ⊕ ℝ)) (dt : ℝ) (z : E × E) :
    SeparableSplitting.splittingStep L_u L_v stages dt z =
      let j := splittingJet4 stages
      (z.1 + (dt * j.wA) • L_v z.2 + (dt ^ 2 * j.wAB) • L_v (L_u z.1) +
         (dt ^ 3 * j.wABA) • L_v (L_u (L_v z.2)) +
         (dt ^ 4 * j.wABAB) • L_v (L_u (L_v (L_u z.1))),
       z.2 + (dt * j.wB) • L_u z.1 + (dt ^ 2 * j.wBA) • L_u (L_v z.2) +
         (dt ^ 3 * j.wBAB) • L_u (L_v (L_u z.1)) +
         (dt ^ 4 * j.wBABA) • L_u (L_v (L_u (L_v z.2)))) +
        dt ^ 5 • splittingRem4 L_v L_u stages dt z := by
  rw [← algebraSplittingProd_block_apply,
    algebraSplittingProd_eq_jet4 (blockVelOp_sq_zero L_v) (blockForceOp_sq_zero L_u)]
  change _ = _ + dt ^ 5 • algebraRem4 (blockVelOp L_v) (blockForceOp L_u) stages dt z
  ext <;> simp [ContinuousLinearMap.mul_def, add_assoc]

/-- Whenever `splittingJet4 stages` matches the exponential Taylor weights `(1, 1, 1/2, 1/2, 1/6,
1/6, 1/24, 1/24)`, `splittingStep L_u L_v stages dt z` agrees with `blockTaylor4 L_v L_u dt z` up
to `dt ^ 5 • splittingRem4 L_v L_u stages dt z`. -/
theorem splittingStep_sub_blockTaylor4_of_jet4 (L_v L_u : E →L[ℝ] E) (stages : List (ℝ ⊕ ℝ))
    (hj : splittingJet4 stages = ⟨1, 1, 1 / 2, 1 / 2, 1 / 6, 1 / 6, 1 / 24, 1 / 24⟩)
    (dt : ℝ) (z : E × E) :
    SeparableSplitting.splittingStep L_u L_v stages dt z - blockTaylor4 L_v L_u dt z =
      dt ^ 5 • splittingRem4 L_v L_u stages dt z := by
  rw [splittingStep_eq_jet4, hj, blockTaylor4_eq]
  simp only [mul_one, ← div_eq_mul_one_div]; abel
end LinearJet4
end SplittingJet

/-! ### 3. General Nonlinear Lie-Series Local Order for Separable Splitting -/

section NonlinearSplittingOrder
open scoped ContDiff Topology

/-- Binary generator alphabet for separable splitting Lie series (`A` = velocity `vel`,
`B` = force `force`). -/
inductive SplittingLetter where
  | A : SplittingLetter
  | B : SplittingLetter
  deriving DecidableEq, Repr

/-- Complete duplicate-free list of all `2 ^ n` words of length `n` over `SplittingLetter`. -/
def wordsOfLen : ℕ → List (List SplittingLetter)
  | 0 => [[]]
  | n + 1 => (wordsOfLen n).map (.A :: ·) ++ (wordsOfLen n).map (.B :: ·)

lemma wordsOfLen_zero : wordsOfLen 0 = [[]] := by rfl
lemma wordsOfLen_succ (n : ℕ) :
    wordsOfLen (n + 1) = (wordsOfLen n).map (.A :: ·) ++ (wordsOfLen n).map (.B :: ·) := by rfl

lemma mem_wordsOfLen_iff {n : ℕ} {w : List SplittingLetter} :
    w ∈ wordsOfLen n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [wordsOfLen_zero]
  | succ n ih =>
    rw [wordsOfLen_succ, List.mem_append, List.mem_map, List.mem_map]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;> simp [(ih.mp hu)]
    · intro hw
      cases w with
      | nil => simp at hw
      | cons l u =>
        have hu : u ∈ wordsOfLen n := ih.mpr (by simpa using hw)
        cases l
        · exact Or.inl ⟨u, hu, rfl⟩
        · exact Or.inr ⟨u, hu, rfl⟩

lemma nodup_wordsOfLen (n : ℕ) : (wordsOfLen n).Nodup := by
  induction n with
  | zero => simp [wordsOfLen_zero]
  | succ n ih =>
    rw [wordsOfLen_succ, List.nodup_append]
    refine ⟨ih.map List.cons_injective, ih.map List.cons_injective, fun a ha b hb hab ↦ ?_⟩
    subst hab; simp only [List.mem_map] at ha hb
    rcases ha with ⟨_, _, rfl⟩; rcases hb with ⟨_, _, h⟩; cases h

/-- Formal Lie-series word coefficient of `stages : List (ℝ ⊕ ℝ)` at `w : List SplittingLetter`. -/
noncomputable def splittingSeriesCoeff : List (ℝ ⊕ ℝ) → List SplittingLetter → ℝ
  | [], [] => 1
  | [], _ :: _ => 0
  | st :: rest, w =>
    let p := match st with | Sum.inl d => (SplittingLetter.B, d) | Sum.inr c => (.A, c)
    ∑ k ∈ Finset.range (w.length + 1),
      if w.take k = List.replicate k p.1 then
        (p.2 ^ k / (k.factorial : ℝ)) * splittingSeriesCoeff rest (w.drop k)
      else 0

lemma splittingSeriesCoeff_nil (w : List SplittingLetter) :
    splittingSeriesCoeff [] w = if w = [] then 1 else 0 := by
  cases w <;> simp [splittingSeriesCoeff]

lemma splittingSeriesCoeff_cons (st : ℝ ⊕ ℝ) (rest : List (ℝ ⊕ ℝ)) (w : List SplittingLetter) :
    splittingSeriesCoeff (st :: rest) w =
      let p := match st with | Sum.inl d => (SplittingLetter.B, d) | Sum.inr c => (.A, c)
      ∑ k ∈ Finset.range (w.length + 1),
        if w.take k = List.replicate k p.1 then
          (p.2 ^ k / (k.factorial : ℝ)) * splittingSeriesCoeff rest (w.drop k)
        else 0 := by rfl

section LieEval
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- First-order velocity Lie derivative `(L_A F)(u, v) = D F(u, v)(vel v, 0)`. -/
noncomputable def lieVelOp (vel : E → E) (F : E × E → G) (z : E × E) : G :=
  fderiv ℝ F z (vel z.2, 0)

lemma lieVelOp_def (vel : E → E) (F : E × E → G) (z : E × E) :
    lieVelOp vel F z = fderiv ℝ F z (vel z.2, 0) := by rfl

/-- First-order force Lie derivative `(L_B F)(u, v) = D F(u, v)(0, force u)`. -/
noncomputable def lieForceOp (force : E → E) (F : E × E → G) (z : E × E) : G :=
  fderiv ℝ F z (0, force z.1)

lemma lieForceOp_def (force : E → E) (F : E × E → G) (z : E × E) :
    lieForceOp force F z = fderiv ℝ F z (0, force z.1) := by rfl

/-- Elementary Lie derivative associated with `SplittingLetter`. -/
noncomputable def lieLetterOp (vel force : E → E) :
    SplittingLetter → (E × E → G) → (E × E → G)
  | .A => lieVelOp vel
  | .B => lieForceOp force

/-- Word evaluation `evalSplittingWord vel force w F` acting on `F : E × E → G` from right to
left (`[]` is identity, `l :: w` applies `lieLetterOp vel force l`). -/
noncomputable def evalSplittingWord (vel force : E → E) :
    List SplittingLetter → (E × E → G) → (E × E → G)
  | [], F => F
  | l :: w, F => lieLetterOp vel force l (evalSplittingWord vel force w F)

lemma evalSplittingWord_nil (vel force : E → E) (F : E × E → G) :
    evalSplittingWord vel force [] F = F := by rfl
lemma evalSplittingWord_cons (vel force : E → E) (l : SplittingLetter) (w : List SplittingLetter)
    (F : E × E → G) : evalSplittingWord vel force (l :: w) F =
      lieLetterOp vel force l (evalSplittingWord vel force w F) := by rfl

lemma contDiff_lieVelOp {vel : E → E} (hvel : ContDiff ℝ ∞ vel) {F : E × E → G}
    (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (lieVelOp vel F) := by
  change ContDiff ℝ ∞ (fun z : E × E ↦ fderiv ℝ F z (vel z.2, 0))
  exact (hF.fderiv_right (by simp)).clm_apply ((hvel.comp contDiff_snd).prodMk contDiff_const)

lemma contDiff_lieForceOp {force : E → E} (hforce : ContDiff ℝ ∞ force) {F : E × E → G}
    (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (lieForceOp force F) := by
  change ContDiff ℝ ∞ (fun z : E × E ↦ fderiv ℝ F z (0, force z.1))
  exact (hF.fderiv_right (by simp)).clm_apply (contDiff_const.prodMk (hforce.comp contDiff_fst))

lemma contDiff_evalSplittingWord {vel force : E → E} (hvel : ContDiff ℝ ∞ vel)
    (hforce : ContDiff ℝ ∞ force) (w : List SplittingLetter) {F : E × E → G}
    (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (evalSplittingWord vel force w F) := by
  induction w with
  | nil => exact hF
  | cons l w ih =>
    cases l
    · exact contDiff_lieVelOp hvel ih
    · exact contDiff_lieForceOp hforce ih

private lemma contDiff_elemStage {vel force : E → E} (hvel : ContDiff ℝ ∞ vel)
    (hforce : ContDiff ℝ ∞ force) (st : ℝ ⊕ ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × (E × E) ↦ SeparableSplitting.elemStage force vel p.1 st p.2) := by
  cases st with
  | inl d =>
    change ContDiff ℝ ∞ (fun p : ℝ × (E × E) ↦
      (p.2.1, p.2.2 + (d * p.1) • force p.2.1))
    exact (contDiff_fst.comp contDiff_snd).prodMk
      ((contDiff_snd.comp contDiff_snd).add
        ((contDiff_const.mul contDiff_fst).smul (hforce.comp (contDiff_fst.comp contDiff_snd))))
  | inr c =>
    change ContDiff ℝ ∞ (fun p : ℝ × (E × E) ↦
      (p.2.1 + (c * p.1) • vel p.2.2, p.2.2))
    exact ((contDiff_fst.comp contDiff_snd).add
      ((contDiff_const.mul contDiff_fst).smul
        (hvel.comp (contDiff_snd.comp contDiff_snd)))).prodMk
      (contDiff_snd.comp contDiff_snd)

lemma contDiff_splittingStep {vel force : E → E} (hvel : ContDiff ℝ ∞ vel)
    (hforce : ContDiff ℝ ∞ force) (stages : List (ℝ ⊕ ℝ)) :
    ContDiff ℝ ∞ (fun p : ℝ × (E × E) ↦
      SeparableSplitting.splittingStep force vel stages p.1 p.2) := by
  induction stages with
  | nil => simpa [SeparableSplitting.splittingStep_nil] using contDiff_snd
  | cons st rest ih =>
    have hcomp :
        (fun p : ℝ × (E × E) ↦
          SeparableSplitting.splittingStep force vel (st :: rest) p.1 p.2) =
        (fun p : ℝ × (E × E) ↦
          SeparableSplitting.splittingStep force vel rest p.1 p.2) ∘
          (fun p : ℝ × (E × E) ↦
            (p.1, SeparableSplitting.elemStage force vel p.1 st p.2)) := by
      ext p <;> simp [SeparableSplitting.splittingStep_cons]
    rw [hcomp]
    exact ih.comp (contDiff_fst.prodMk (contDiff_elemStage hvel hforce st))

private lemma hasDerivAt_kickStep {vel : E → E} {F : E × E → G} (hF : ContDiff ℝ ∞ F)
    (c : ℝ) (z : E × E) (τ : ℝ) :
    HasDerivAt (fun t ↦ F (SeparableSplitting.kickStep vel (c * t) z))
      (c • lieVelOp vel F (SeparableSplitting.kickStep vel (c * τ) z)) τ := by
  have hline : HasDerivAt (fun t : ℝ ↦ (z.1 + (c * t) • vel z.2, z.2)) (c • vel z.2, 0) τ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ c * t) c τ := by
      simpa using (hasDerivAt_id τ).const_mul c
    have h2 : HasDerivAt (fun t : ℝ ↦ z.1 + (c * t) • vel z.2) (c • vel z.2) τ := by
      simpa using (h1.smul_const (vel z.2)).const_add z.1
    exact h2.prodMk (hasDerivAt_const τ z.2)
  have hFd := ((hF.differentiable (by simp)).differentiableAt (x :=
    (z.1 + (c * τ) • vel z.2, z.2))).hasFDerivAt
  have hcomp := hFd.comp_hasDerivAt τ hline
  have hsm : fderiv ℝ F (z.1 + (c * τ) • vel z.2, z.2) (c • vel z.2, (0 : E)) =
      c • lieVelOp vel F (SeparableSplitting.kickStep vel (c * τ) z) := by
    rw [show (c • vel z.2, (0 : E)) = c • (vel z.2, (0 : E)) by simp, map_smul]; rfl
  rwa [hsm] at hcomp

private lemma hasDerivAt_driftStep {force : E → E} {F : E × E → G} (hF : ContDiff ℝ ∞ F)
    (d : ℝ) (z : E × E) (τ : ℝ) :
    HasDerivAt (fun t ↦ F (SeparableSplitting.driftStep force (d * t) z))
      (d • lieForceOp force F (SeparableSplitting.driftStep force (d * τ) z)) τ := by
  have hline : HasDerivAt (fun t : ℝ ↦ (z.1, z.2 + (d * t) • force z.1)) (0, d • force z.1) τ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ d * t) d τ := by
      simpa using (hasDerivAt_id τ).const_mul d
    have h2 : HasDerivAt (fun t : ℝ ↦ z.2 + (d * t) • force z.1) (d • force z.1) τ := by
      simpa using (h1.smul_const (force z.1)).const_add z.2
    exact (hasDerivAt_const τ z.1).prodMk h2
  have hFd := ((hF.differentiable (by simp)).differentiableAt (x :=
    (z.1, z.2 + (d * τ) • force z.1))).hasFDerivAt
  have hcomp := hFd.comp_hasDerivAt τ hline
  have hsm : fderiv ℝ F (z.1, z.2 + (d * τ) • force z.1) ((0 : E), d • force z.1) =
      d • lieForceOp force F (SeparableSplitting.driftStep force (d * τ) z) := by
    rw [show ((0 : E), d • force z.1) = d • ((0 : E), force z.1) by simp, map_smul]; rfl
  rwa [hsm] at hcomp

private lemma iteratedDeriv_const_smul_of_contDiff {c : ℝ} {φ : ℝ → G} (hφ : ContDiff ℝ ∞ φ)
    (k : ℕ) (τ : ℝ) :
    iteratedDeriv k (fun t ↦ c • φ t) τ = c • iteratedDeriv k φ τ := by
  induction k generalizing φ τ with
  | zero => simp
  | succ k ih =>
    have hderiv : deriv (fun t ↦ c • φ t) = fun t ↦ c • deriv φ t := by
      ext t
      exact ((hφ.differentiable (by simp)).differentiableAt.hasDerivAt.const_smul c).deriv
    rw [iteratedDeriv_succ', iteratedDeriv_succ', hderiv]
    refine ih (by
      have hder : deriv φ = fun t ↦ fderiv ℝ φ t 1 := by
        ext t; exact ((hφ.differentiable (by simp)).differentiableAt.hasFDerivAt.hasDerivAt).deriv
      rw [hder]
      exact ((ContinuousLinearMap.apply ℝ G (1 : ℝ)).contDiff).comp (hφ.fderiv_right (by simp))) τ

private lemma iteratedDeriv_kickStep {vel force : E → E} (hvel : ContDiff ℝ ∞ vel)
    (k : ℕ) (c : ℝ) {F : E × E → G} (hF : ContDiff ℝ ∞ F) (z : E × E) (τ : ℝ) :
    iteratedDeriv k (fun t ↦ F (SeparableSplitting.kickStep vel (c * t) z)) τ =
      c ^ k • evalSplittingWord vel force (List.replicate k .A) F
        (SeparableSplitting.kickStep vel (c * τ) z) := by
  induction k generalizing F τ with
  | zero => simp [evalSplittingWord]
  | succ k ih =>
    have hderiv : deriv (fun t ↦ F (SeparableSplitting.kickStep vel (c * t) z)) =
        fun t ↦ c • lieVelOp vel F (SeparableSplitting.kickStep vel (c * t) z) := by
      ext t; exact (hasDerivAt_kickStep hF c z t).deriv
    have hcd : ContDiff ℝ ∞ (fun t ↦ lieVelOp vel F (SeparableSplitting.kickStep vel (c * t) z)) :=
      (contDiff_lieVelOp hvel hF).comp
        ((contDiff_const.add ((contDiff_const.mul contDiff_id).smul contDiff_const)).prodMk
          contDiff_const)
    rw [iteratedDeriv_succ', hderiv, iteratedDeriv_const_smul_of_contDiff hcd k τ,
      ih (contDiff_lieVelOp hvel hF) τ, smul_smul, pow_succ']
    clear hderiv hcd ih
    have heval : ∀ (w : List SplittingLetter) (F' : E × E → G),
        evalSplittingWord vel force (w ++ [.A]) F' =
          evalSplittingWord vel force w (lieVelOp vel F') := by
      intro w F'; induction w with
      | nil => rfl
      | cons l w' ihw => simp [evalSplittingWord_cons, ihw]
    rw [List.replicate_succ', heval]

private lemma iteratedDeriv_driftStep {vel force : E → E} (hforce : ContDiff ℝ ∞ force)
    (k : ℕ) (d : ℝ) {F : E × E → G} (hF : ContDiff ℝ ∞ F) (z : E × E) (τ : ℝ) :
    iteratedDeriv k (fun t ↦ F (SeparableSplitting.driftStep force (d * t) z)) τ =
      d ^ k • evalSplittingWord vel force (List.replicate k .B) F
        (SeparableSplitting.driftStep force (d * τ) z) := by
  induction k generalizing F τ with
  | zero => simp [evalSplittingWord]
  | succ k ih =>
    have hderiv : deriv (fun t ↦ F (SeparableSplitting.driftStep force (d * t) z)) =
        fun t ↦ d • lieForceOp force F (SeparableSplitting.driftStep force (d * t) z) := by
      ext t; exact (hasDerivAt_driftStep hF d z t).deriv
    have hcd : ContDiff ℝ ∞ (fun t ↦
        lieForceOp force F (SeparableSplitting.driftStep force (d * t) z)) :=
      (contDiff_lieForceOp hforce hF).comp
        (contDiff_const.prodMk
          (contDiff_const.add ((contDiff_const.mul contDiff_id).smul contDiff_const)))
    rw [iteratedDeriv_succ', hderiv, iteratedDeriv_const_smul_of_contDiff hcd k τ,
      ih (contDiff_lieForceOp hforce hF) τ, smul_smul, pow_succ']
    have heval : ∀ (w : List SplittingLetter) (F' : E × E → G),
        evalSplittingWord vel force (w ++ [.B]) F' =
          evalSplittingWord vel force w (lieForceOp force F') := by
      intro w F'; induction w with
      | nil => rfl
      | cons l w' ihw => simp [evalSplittingWord_cons, ihw]
    rw [List.replicate_succ', heval]

private noncomputable def partDeriv1 (Φ : ℝ → ℝ → G) (s₁ s₂ : ℝ) : G := deriv (fun u ↦ Φ u s₂) s₁
private noncomputable def partDeriv2 (Φ : ℝ → ℝ → G) (s₁ s₂ : ℝ) : G := deriv (fun v ↦ Φ s₁ v) s₂

private lemma partDeriv1_eq_fderiv {Φ : ℝ → ℝ → G} (hΦ : ContDiff ℝ ∞ (Function.uncurry Φ))
    (s₁ s₂ : ℝ) : partDeriv1 Φ s₁ s₂ = fderiv ℝ (Function.uncurry Φ) (s₁, s₂) (1, 0) := by
  have hline : HasFDerivAt (fun u : ℝ ↦ (u, s₂))
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) s₁ :=
    (hasFDerivAt_id s₁).prodMk (hasFDerivAt_const (𝕜 := ℝ) s₂ s₁)
  exact (((hΦ.differentiable (by simp)).differentiableAt.hasFDerivAt.comp s₁
    hline).hasDerivAt).deriv

private lemma partDeriv2_eq_fderiv {Φ : ℝ → ℝ → G} (hΦ : ContDiff ℝ ∞ (Function.uncurry Φ))
    (s₁ s₂ : ℝ) : partDeriv2 Φ s₁ s₂ = fderiv ℝ (Function.uncurry Φ) (s₁, s₂) (0, 1) := by
  have hline : HasFDerivAt (fun v : ℝ ↦ (s₁, v))
      ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) s₂ :=
    (hasFDerivAt_const (𝕜 := ℝ) s₁ s₂).prodMk (hasFDerivAt_id s₂)
  exact (((hΦ.differentiable (by simp)).differentiableAt.hasFDerivAt.comp s₂
    hline).hasDerivAt).deriv

private lemma contDiff_partDeriv1 {Φ : ℝ → ℝ → G} (hΦ : ContDiff ℝ ∞ (Function.uncurry Φ)) :
    ContDiff ℝ ∞ (Function.uncurry (partDeriv1 Φ)) := by
  rw [show Function.uncurry (partDeriv1 Φ) = fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry Φ) p (1, 0)
    from funext fun ⟨s₁, s₂⟩ ↦ partDeriv1_eq_fderiv hΦ s₁ s₂]
  exact ((ContinuousLinearMap.apply ℝ G ((1, 0) : ℝ × ℝ)).contDiff).comp (hΦ.fderiv_right (by simp))

private lemma contDiff_partDeriv2 {Φ : ℝ → ℝ → G} (hΦ : ContDiff ℝ ∞ (Function.uncurry Φ)) :
    ContDiff ℝ ∞ (Function.uncurry (partDeriv2 Φ)) := by
  rw [show Function.uncurry (partDeriv2 Φ) = fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry Φ) p (0, 1)
    from funext fun ⟨s₁, s₂⟩ ↦ partDeriv2_eq_fderiv hΦ s₁ s₂]
  exact ((ContinuousLinearMap.apply ℝ G ((0, 1) : ℝ × ℝ)).contDiff).comp (hΦ.fderiv_right (by simp))

private lemma partDeriv1_comm_partDeriv2 {Φ : ℝ → ℝ → G}
    (hΦ : ContDiff ℝ ∞ (Function.uncurry Φ)) :
    partDeriv1 (partDeriv2 Φ) = partDeriv2 (partDeriv1 Φ) := by
  ext s₁ s₂
  have h12 : partDeriv1 (partDeriv2 Φ) s₁ s₂ =
      fderiv ℝ (fderiv ℝ (Function.uncurry Φ)) (s₁, s₂) (1, 0) (0, 1) := by
    rw [partDeriv1_eq_fderiv (contDiff_partDeriv2 hΦ)]
    have heq : Function.uncurry (partDeriv2 Φ) =
        fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry Φ) p (0, 1) := by
      ext ⟨a, b⟩; exact partDeriv2_eq_fderiv hΦ a b
    have hdiff := ((hΦ.fderiv_right (m := 1) (by simp)).differentiable (by simp)).differentiableAt
      (x := (s₁, s₂))
    have hcomp := (ContinuousLinearMap.apply ℝ G ((0, 1) : ℝ × ℝ)).hasFDerivAt.comp (s₁, s₂)
      hdiff.hasFDerivAt
    rw [heq]
    exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] G ↦ L (1, 0)) hcomp.fderiv
  have h21 : partDeriv2 (partDeriv1 Φ) s₁ s₂ =
      fderiv ℝ (fderiv ℝ (Function.uncurry Φ)) (s₁, s₂) (0, 1) (1, 0) := by
    rw [partDeriv2_eq_fderiv (contDiff_partDeriv1 hΦ)]
    have heq : Function.uncurry (partDeriv1 Φ) =
        fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry Φ) p (1, 0) := by
      ext ⟨a, b⟩; exact partDeriv1_eq_fderiv hΦ a b
    have hdiff := ((hΦ.fderiv_right (m := 1) (by simp)).differentiable (by simp)).differentiableAt
      (x := (s₁, s₂))
    have hcomp := (ContinuousLinearMap.apply ℝ G ((1, 0) : ℝ × ℝ)).hasFDerivAt.comp (s₁, s₂)
      hdiff.hasFDerivAt
    rw [heq]
    exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] G ↦ L (0, 1)) hcomp.fderiv
  rw [h12, h21]
  exact (hΦ.contDiffAt.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)

private lemma contDiff_partDeriv2_iter {Φ : ℝ → ℝ → G} (hΦ : ContDiff ℝ ∞ (Function.uncurry Φ))
    (k : ℕ) : ContDiff ℝ ∞ (Function.uncurry ((partDeriv2 : (ℝ → ℝ → G) → _) ^[k] Φ)) := by
  induction k generalizing Φ with
  | zero => exact hΦ
  | succ k ih => simpa [Function.iterate_succ_apply'] using contDiff_partDeriv2 (ih hΦ)

private lemma partDeriv2_comm_partDeriv1_iter {Φ : ℝ → ℝ → G}
    (hΦ : ContDiff ℝ ∞ (Function.uncurry Φ)) (k : ℕ) :
    (partDeriv2 : (ℝ → ℝ → G) → _) ^[k] (partDeriv1 Φ) = partDeriv1 (partDeriv2 ^[k] Φ) := by
  induction k generalizing Φ with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih hΦ, Function.iterate_succ_apply',
      partDeriv1_comm_partDeriv2 (contDiff_partDeriv2_iter hΦ k)]

private lemma partDeriv1_comm_partDeriv2_iter {Φ : ℝ → ℝ → G}
    (hΦ : ContDiff ℝ ∞ (Function.uncurry Φ)) (k₁ k₂ : ℕ) :
    (partDeriv1 ^[k₁]) ((partDeriv2 ^[k₂]) (partDeriv1 Φ)) =
      (partDeriv1 ^[k₁ + 1]) ((partDeriv2 ^[k₂]) Φ) := by
  rw [partDeriv2_comm_partDeriv1_iter hΦ k₂, ← Function.iterate_succ_apply partDeriv1 k₁]

private lemma partDeriv1_iter_eq_iteratedDeriv (Ψ : ℝ → ℝ → G) (k : ℕ) (s₁ s₂ : ℝ) :
    (partDeriv1 ^[k] Ψ) s₁ s₂ = iteratedDeriv k (fun u ↦ Ψ u s₂) s₁ := by
  induction k generalizing s₁ with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', partDeriv1, iteratedDeriv_succ]
    congr 1; ext u; exact ih u

private lemma partDeriv2_iter_eq_iteratedDeriv (Φ : ℝ → ℝ → G) (m : ℕ) (s₁ s₂ : ℝ) :
    (partDeriv2 ^[m] Φ) s₁ s₂ = iteratedDeriv m (fun v ↦ Φ s₁ v) s₂ := by
  induction m generalizing s₂ with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', partDeriv2, iteratedDeriv_succ]
    congr 1; ext v; exact ih v

private lemma deriv_diag {Φ : ℝ → ℝ → G} (hΦ : ContDiff ℝ ∞ (Function.uncurry Φ)) (t : ℝ) :
    deriv (fun s ↦ Φ s s) t = partDeriv1 Φ t t + partDeriv2 Φ t t := by
  have hline : HasDerivAt (fun s : ℝ ↦ (s, s)) ((1 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_id t)
  have hcomp := (((hΦ.differentiable (by simp)).differentiableAt).hasFDerivAt.comp_hasDerivAt
    t hline)
  change HasDerivAt (fun s ↦ Φ s s) (fderiv ℝ (Function.uncurry Φ) (t, t) (1, 1)) t at hcomp
  rw [hcomp.deriv, partDeriv1_eq_fderiv hΦ, partDeriv2_eq_fderiv hΦ, ← map_add]
  congr 1; simp

private lemma iteratedDeriv_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → G)
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun x ↦ ∑ i ∈ s, f i x) t = ∑ i ∈ s, iteratedDeriv n (f i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : ContDiff ℝ ∞ (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ContDiff ℝ ∞ (fun x ↦ ∑ i ∈ s, f i x) :=
      ContDiff.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun, iteratedDeriv_add (hfa.contDiffAt.of_le (by simp)) (hfs.contDiffAt.of_le (by simp)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma iteratedDeriv_diag {Φ : ℝ → ℝ → G} (hΦ : ContDiff ℝ ∞ (Function.uncurry Φ))
    (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun s ↦ Φ s s) t =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k) • (partDeriv1 ^[k]) (partDeriv2 ^[n - k] Φ) t t := by
  induction n generalizing Φ t with
  | zero => simp
  | succ n ih =>
    have hderiv : deriv (fun s ↦ Φ s s) = fun s ↦ partDeriv1 Φ s s + partDeriv2 Φ s s := by
      ext s; exact deriv_diag hΦ s
    have hcd1 : ContDiff ℝ ∞ (fun s ↦ partDeriv1 Φ s s) :=
      (contDiff_partDeriv1 hΦ).comp (contDiff_id.prodMk contDiff_id)
    have hcd2 : ContDiff ℝ ∞ (fun s ↦ partDeriv2 Φ s s) :=
      (contDiff_partDeriv2 hΦ).comp (contDiff_id.prodMk contDiff_id)
    rw [iteratedDeriv_succ', hderiv]
    change iteratedDeriv n ((fun s ↦ partDeriv1 Φ s s) + fun s ↦ partDeriv2 Φ s s) t = _
    rw [iteratedDeriv_add (hcd1.contDiffAt.of_le (by simp)) (hcd2.contDiffAt.of_le (by simp)),
      ih (contDiff_partDeriv1 hΦ) t, ih (contDiff_partDeriv2 hΦ) t]
    let T : ℕ → G := fun k ↦ (partDeriv1 ^[k]) (partDeriv2 ^[n + 1 - k] Φ) t t
    have hS1 :
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k) • (partDeriv1 ^[k]) (partDeriv2 ^[n - k] (partDeriv1 Φ)) t t =
        ∑ k ∈ Finset.range (n + 1), (n.choose k) • T (k + 1) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [partDeriv1_comm_partDeriv2_iter hΦ k (n - k)]
      simp only [T, Nat.succ_sub_succ_eq_sub]
    have hS2 :
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k) • (partDeriv1 ^[k]) (partDeriv2 ^[n - k] (partDeriv2 Φ)) t t =
        ∑ k ∈ Finset.range (n + 1), (n.choose k) • T k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      dsimp only [T]
      rw [← Function.iterate_succ_apply partDeriv2 (n - k), Nat.succ_eq_add_one,
        show n - k + 1 = n + 1 - k by omega]
    rw [hS1, hS2, Finset.sum_range_succ (fun k ↦ (n.choose k) • T (k + 1)) n,
      Finset.sum_range_succ' (fun k ↦ (n.choose k) • T k) n, Nat.choose_self, Nat.choose_zero_right]
    calc
      (∑ k ∈ Finset.range n, n.choose k • T (k + 1) + 1 • T (n + 1)) +
          (∑ k ∈ Finset.range n, n.choose (k + 1) • T (k + 1) + 1 • T 0)
        = 1 • T 0 + ∑ k ∈ Finset.range n, (n.choose k + n.choose (k + 1)) • T (k + 1) +
            1 • T (n + 1) := by
          rw [add_add_add_comm, ← Finset.sum_add_distrib]
          simp only [add_smul]; abel
      _ = (n + 1).choose 0 • T 0 +
            ∑ k ∈ Finset.range n, (n + 1).choose (k + 1) • T (k + 1) +
            (n + 1).choose (n + 1) • T (n + 1) := by
          simp only [Nat.choose_zero_right, Nat.choose_self, Nat.choose_succ_succ]
      _ = ∑ k ∈ Finset.range (n + 2), (n + 1).choose k • T k := by
          rw [Finset.sum_range_succ (fun k ↦ (n + 1).choose k • T k) (n + 1),
            Finset.sum_range_succ' (fun k ↦ (n + 1).choose k • T k) n]; abel

omit [NormedSpace ℝ G] in
private lemma sum_nbij_cons_words (l : SplittingLetter) (n : ℕ)
    (g : ℕ → List SplittingLetter → G) :
    ∑ k ∈ Finset.range (n + 1),
        ∑ u ∈ (wordsOfLen (n - k)).toFinset, g k u =
      ∑ w ∈ (wordsOfLen n).toFinset,
        ∑ k ∈ Finset.range (n + 1),
          if w.take k = List.replicate k l then g k (w.drop k) else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun u ↦ List.replicate k l ++ u) (fun w ↦ w.drop k)
    (fun u hu ↦ ?_) (fun w hw ↦ ?_) (fun u _ ↦ ?_) (fun w hw ↦ ?_) (fun u _ ↦ ?_)
  · rw [Finset.mem_filter, List.mem_toFinset, mem_wordsOfLen_iff]
    rw [List.mem_toFinset, mem_wordsOfLen_iff] at hu
    refine ⟨by simp [hu, hkn], ?_⟩
    rw [List.take_append_of_le_length (by simp)]
    simp
  · rw [Finset.mem_filter, List.mem_toFinset, mem_wordsOfLen_iff] at hw
    rw [List.mem_toFinset, mem_wordsOfLen_iff]
    simp [hw.1]
  · rw [List.drop_append_of_le_length (by simp)]
    simp
  · rw [Finset.mem_filter] at hw
    rw [← hw.2, List.take_append_drop]
  · simp

/-- Exact Lie-series expansion of all `n`-th derivatives of `F (splittingStep force vel stages t z)`
at `t = 0`, for arbitrary $C^\infty$ nonlinear `vel, force : E → E` and observable `F : E × E → G`.
-/
theorem iteratedDeriv_splittingStep {vel force : E → E} (hvel : ContDiff ℝ ∞ vel)
    (hforce : ContDiff ℝ ∞ force) {F : E × E → G} (hF : ContDiff ℝ ∞ F)
    (stages : List (ℝ ⊕ ℝ)) (n : ℕ) (z : E × E) :
    iteratedDeriv n (fun t ↦ F (SeparableSplitting.splittingStep force vel stages t z)) 0 =
      ∑ w ∈ (wordsOfLen n).toFinset,
        ((n.factorial : ℝ) * splittingSeriesCoeff stages w) •
          evalSplittingWord vel force w F z := by
  induction stages generalizing n z with
  | nil =>
    cases n with
    | zero =>
      simp [wordsOfLen_zero, splittingSeriesCoeff_nil, evalSplittingWord]
    | succ n =>
      have h0 : iteratedDeriv (n + 1) (fun _ : ℝ ↦ F z) 0 = 0 := by
        simp [iteratedDeriv_succ']
      simp only [SeparableSplitting.splittingStep_nil, h0]
      symm; refine Finset.sum_eq_zero fun w hw ↦ ?_
      rw [List.mem_toFinset, mem_wordsOfLen_iff] at hw
      have hne : w ≠ [] := by intro h; subst h; simp at hw
      simp [splittingSeriesCoeff_nil, hne]
  | cons st rest ih =>
    let Φ : ℝ → ℝ → G := fun s₁ s₂ ↦
      F (SeparableSplitting.splittingStep force vel rest s₂
        (SeparableSplitting.elemStage force vel s₁ st z))
    have hΦ : ContDiff ℝ ∞ (Function.uncurry Φ) := by
      change ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦
        F (SeparableSplitting.splittingStep force vel rest p.2
          (SeparableSplitting.elemStage force vel p.1 st z)))
      exact hF.comp ((contDiff_splittingStep hvel hforce rest).comp
        (contDiff_snd.prodMk ((contDiff_elemStage hvel hforce st).comp
          (contDiff_fst.prodMk contDiff_const))))
    have hdiag :
        (fun t ↦ F (SeparableSplitting.splittingStep force vel (st :: rest) t z)) =
          fun t ↦ Φ t t := by
      ext t; simp [Φ, SeparableSplitting.splittingStep_cons]
    rw [hdiag, iteratedDeriv_diag hΦ n 0]
    let p := match st with | Sum.inl d => (SplittingLetter.B, d) | Sum.inr c => (.A, c)
    have hstep_k : ∀ k ∈ Finset.range (n + 1),
        (n.choose k) • (partDeriv1 ^[k]) (partDeriv2 ^[n - k] Φ) 0 0 =
          ∑ u ∈ (wordsOfLen (n - k)).toFinset,
            ((n.factorial : ℝ) * ((p.2 ^ k / (k.factorial : ℝ)) *
              splittingSeriesCoeff rest u)) •
              evalSplittingWord vel force (List.replicate k p.1 ++ u) F z := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [partDeriv1_iter_eq_iteratedDeriv,
        show (fun s₁ ↦ (partDeriv2 ^[n - k] Φ) s₁ 0) =
          fun s₁ ↦ ∑ u ∈ (wordsOfLen (n - k)).toFinset,
            (((n - k).factorial : ℝ) * splittingSeriesCoeff rest u) •
              evalSplittingWord vel force u F
                (SeparableSplitting.elemStage force vel s₁ st z) by
          ext s₁; rw [partDeriv2_iter_eq_iteratedDeriv]; exact ih (n - k) _]
      rw [iteratedDeriv_finset_sum _ _ (fun u _ ↦ ?_), Finset.smul_sum]
      · refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hcd_u : ContDiff ℝ ∞ (fun s₁ ↦ evalSplittingWord vel force u F
            (SeparableSplitting.elemStage force vel s₁ st z)) :=
          (contDiff_evalSplittingWord hvel hforce u hF).comp
            ((contDiff_elemStage hvel hforce st).comp (contDiff_id.prodMk contDiff_const))
        rw [iteratedDeriv_const_smul_of_contDiff hcd_u]
        have h_elem :
            iteratedDeriv k (fun s₁ ↦ evalSplittingWord vel force u F
                (SeparableSplitting.elemStage force vel s₁ st z)) 0 =
              p.2 ^ k • evalSplittingWord vel force (List.replicate k p.1 ++ u) F z := by
          have heval_app : ∀ (w₁ w₂ : List SplittingLetter) (F' : E × E → G),
              evalSplittingWord vel force (w₁ ++ w₂) F' =
                evalSplittingWord vel force w₁ (evalSplittingWord vel force w₂ F') := by
            intro w₁ w₂ F'; induction w₁ with
            | nil => rfl
            | cons l w₁' ihw => simp [evalSplittingWord_cons, ihw]
          rw [heval_app]
          cases st with
          | inl d =>
            simpa [p, mul_zero] using iteratedDeriv_driftStep (vel := vel) hforce k d
              (contDiff_evalSplittingWord hvel hforce u hF) z 0
          | inr c =>
            simpa [p, mul_zero] using iteratedDeriv_kickStep (force := force) hvel k c
              (contDiff_evalSplittingWord hvel hforce u hF) z 0
        rw [h_elem, smul_smul, ← Nat.cast_smul_eq_nsmul ℝ (n.choose k), smul_smul]
        congr 1
        have hfac : ((n.choose k : ℝ) * ((n - k).factorial : ℝ)) * (k.factorial : ℝ) =
            (n.factorial : ℝ) := by
          norm_cast
          calc n.choose k * (n - k).factorial * k.factorial
              = n.choose k * k.factorial * (n - k).factorial := by ring
            _ = n.factorial := Nat.choose_mul_factorial_mul_factorial hkn
        have hkpos : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
        field_simp [hkpos]
        linear_combination (p.2 ^ k * splittingSeriesCoeff rest u) * hfac
      · exact ((contDiff_evalSplittingWord hvel hforce u hF).comp
          ((contDiff_elemStage hvel hforce st).comp
            (contDiff_id.prodMk contDiff_const))).const_smul _
    rw [Finset.sum_congr rfl hstep_k]
    rw [sum_nbij_cons_words p.1 n (fun k u ↦
      ((n.factorial : ℝ) * ((p.2 ^ k / (k.factorial : ℝ)) * splittingSeriesCoeff rest u)) •
        evalSplittingWord vel force (List.replicate k p.1 ++ u) F z)]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [List.mem_toFinset, mem_wordsOfLen_iff] at hw
    simp only [splittingSeriesCoeff_cons, p]
    rw [hw, Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases st with d | c <;> dsimp only
    · by_cases htake : w.take k = List.replicate k .B
      · have hrec : List.replicate k .B ++ w.drop k = w := by
          rw [← htake, List.take_append_drop]
        simp only [eq_true htake, ↓reduceIte, hrec]
      · simp only [eq_false htake, ↓reduceIte, mul_zero, zero_smul]
    · by_cases htake : w.take k = List.replicate k .A
      · have hrec : List.replicate k .A ++ w.drop k = w := by
          rw [← htake, List.take_append_drop]
        simp only [eq_true htake, ↓reduceIte, hrec]
      · simp only [eq_false htake, ↓reduceIte, mul_zero, zero_smul]

/-- Exact Lie-series expansion along any local $C^\infty$ solution `y` of the separable ODE
`y' = (vel y.2, force y.1)` near `0`: `iteratedDeriv n (F ∘ y) 0` is the unweighted sum over all
length-`n` words `evalSplittingWord vel force w F (y 0)`. -/
theorem iteratedDeriv_ode_splitting {vel force : E → E} (hvel : ContDiff ℝ ∞ vel)
    (hforce : ContDiff ℝ ∞ force) {F : E × E → G} (hF : ContDiff ℝ ∞ F)
    {y : ℝ → E × E} (hy_cd : ∃ u ∈ 𝓝 (0 : ℝ), ContDiffOn ℝ ∞ y u)
    (hy_ode : ∀ᶠ t in 𝓝 (0 : ℝ), deriv y t = (vel (y t).2, force (y t).1)) (n : ℕ) :
    iteratedDeriv n (fun t ↦ F (y t)) 0 =
      ∑ w ∈ (wordsOfLen n).toFinset, evalSplittingWord vel force w F (y 0) := by
  rcases hy_cd with ⟨u, hu_nhds, hu_cd⟩
  have hdiff_ev : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ y t := by
    have hu_int : (0 : ℝ) ∈ interior u := mem_interior_iff_mem_nhds.mpr hu_nhds
    filter_upwards [isOpen_interior.mem_nhds hu_int] with t ht
    exact ((hu_cd.contDiffWithinAt (interior_subset ht)).contDiffAt
      (mem_nhds_iff.mpr ⟨interior u, interior_subset, isOpen_interior, ht⟩)).differentiableAt
      (by simp)
  have hmain : ∀ (m : ℕ), ∀ᶠ t in 𝓝 (0 : ℝ),
      iteratedDeriv m (fun s ↦ F (y s)) t =
        ∑ w ∈ (wordsOfLen m).toFinset, evalSplittingWord vel force w F (y t) := by
    intro m; induction m with
    | zero =>
      filter_upwards with t
      simp [wordsOfLen_zero, evalSplittingWord]
    | succ m ih =>
      have ih_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ᶠ s in 𝓝 t,
          iteratedDeriv m (fun r ↦ F (y r)) s =
            ∑ w ∈ (wordsOfLen m).toFinset, evalSplittingWord vel force w F (y s) :=
        eventually_eventually_nhds.mpr ih
      filter_upwards [ih_nhds, hdiff_ev, hy_ode] with t ht_eq ht_diff ht_ode
      have hderiv_eq :
          deriv (iteratedDeriv m (fun s ↦ F (y s))) t =
            deriv (fun s ↦ ∑ w ∈ (wordsOfLen m).toFinset,
              evalSplittingWord vel force w F (y s)) t :=
        Filter.EventuallyEq.deriv_eq ht_eq
      rw [iteratedDeriv_succ, hderiv_eq]
      have hhas : ∀ w ∈ (wordsOfLen m).toFinset,
          HasDerivAt (fun s ↦ evalSplittingWord vel force w F (y s))
            (lieVelOp vel (evalSplittingWord vel force w F) (y t) +
              lieForceOp force (evalSplittingWord vel force w F) (y t)) t := by
        intro w _
        have hFw : ContDiff ℝ ∞ (evalSplittingWord vel force w F) :=
          contDiff_evalSplittingWord hvel hforce w hF
        have hFy := ((hFw.differentiable (by simp)).differentiableAt (x := y t)).hasFDerivAt
        have hy_has : HasDerivAt y (vel (y t).2, force (y t).1) t := by
          rw [← ht_ode]; exact ht_diff.hasDerivAt
        have hcomp := hFy.comp_hasDerivAt t hy_has
        have hadd : fderiv ℝ (evalSplittingWord vel force w F) (y t) (vel (y t).2, force (y t).1) =
            lieVelOp vel (evalSplittingWord vel force w F) (y t) +
              lieForceOp force (evalSplittingWord vel force w F) (y t) := by
          rw [show (vel (y t).2, force (y t).1) = (vel (y t).2, (0 : E)) + ((0 : E), force (y t).1)
            by simp, map_add]; rfl
        rwa [hadd] at hcomp
      have hsum_has : HasDerivAt
          (fun s ↦ ∑ w ∈ (wordsOfLen m).toFinset, evalSplittingWord vel force w F (y s))
          (∑ w ∈ (wordsOfLen m).toFinset,
            (lieVelOp vel (evalSplittingWord vel force w F) (y t) +
              lieForceOp force (evalSplittingWord vel force w F) (y t))) t := by
        simpa using HasDerivAt.fun_sum fun w hw ↦ hhas w hw
      have hA : ((wordsOfLen m).map (SplittingLetter.A :: ·)).toFinset =
          (wordsOfLen m).toFinset.image (SplittingLetter.A :: ·) := by ext; simp
      have hB : ((wordsOfLen m).map (SplittingLetter.B :: ·)).toFinset =
          (wordsOfLen m).toFinset.image (SplittingLetter.B :: ·) := by ext; simp
      rw [hsum_has.deriv, Finset.sum_add_distrib, wordsOfLen_succ, List.toFinset_append,
        Finset.sum_union, hA, hB]
      · rw [Finset.sum_image (g := (SplittingLetter.A :: ·))
            (fun _ _ _ _ h ↦ List.cons_injective h),
          Finset.sum_image (g := (SplittingLetter.B :: ·))
            (fun _ _ _ _ h ↦ List.cons_injective h)]
        rfl
      · rw [Finset.disjoint_left]; intro w h1 h2
        simp only [List.mem_toFinset, List.mem_map] at h1 h2
        rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; cases h
  exact (hmain n).self_of_nhds

/-- **Universal Nonlinear Local Order Theorem for Separable Splitting**: if `vel, force : E → E`
are $C^\infty$ and every non-empty Lie-series word `w` of length `1 ≤ w.length ≤ p` has exact
exponential coefficient `splittingSeriesCoeff stages w = 1 / w.length!`, then
`SeparableSplitting.splittingStep force vel stages` has global smooth local order `p` for
`fun z ↦ (vel z.2, force z.1)` on `E × E`. -/
theorem splittingStep_hasSmoothLocalOrder_of_series {vel force : E → E}
    (hvel : ContDiff ℝ ∞ vel) (hforce : ContDiff ℝ ∞ force) (stages : List (ℝ ⊕ ℝ)) (p : ℕ)
    (hcoeff : ∀ w : List SplittingLetter, 1 ≤ w.length → w.length ≤ p →
      splittingSeriesCoeff stages w = 1 / (w.length.factorial : ℝ)) :
    SymmetricComposition.HasSmoothLocalOrderFor (fun z : E × E ↦ (vel z.2, force z.1)) p
      (fun dt z ↦ SeparableSplitting.splittingStep force vel stages dt z) := by
  intro z₀ y hy_cd hy0 hy_ode
  let g : ℝ → E × E := fun h ↦ SeparableSplitting.splittingStep force vel stages h z₀ - y h
  have hg0 : g 0 = 0 := by simp [g, hy0]
  have hg_cd : ContDiffAt ℝ (p + 1) g 0 := by
    have hs : ContDiffAt ℝ (p + 1) (fun h ↦
        SeparableSplitting.splittingStep force vel stages h z₀) 0 :=
      (((contDiff_splittingStep hvel hforce stages).comp
        (contDiff_id.prodMk contDiff_const)).contDiffAt).of_le (by simp)
    rcases hy_cd with ⟨u, hu_nhds, hu_cd⟩
    have hy_at : ContDiffAt ℝ (p + 1) y 0 :=
      ((hu_cd.contDiffWithinAt (mem_of_mem_nhds hu_nhds)).contDiffAt hu_nhds).of_le (by simp)
    exact hs.sub hy_at
  refine (NumericalAnalysis.forall_iteratedDeriv_zero_iff_isBigO_pow hg0 hg_cd).mp ?_
  intro i hi; rw [Finset.mem_Icc] at hi
  have hs_cd : ContDiffAt ℝ ∞ (fun h ↦ SeparableSplitting.splittingStep force vel stages h z₀) 0 :=
    ((contDiff_splittingStep hvel hforce stages).comp
      (contDiff_id.prodMk contDiff_const)).contDiffAt
  rcases hy_cd with ⟨u, hu_nhds, hu_cd⟩
  have hy_at : ContDiffAt ℝ ∞ y 0 :=
    (hu_cd.contDiffWithinAt (mem_of_mem_nhds hu_nhds)).contDiffAt hu_nhds
  rw [show g = (fun h ↦ SeparableSplitting.splittingStep force vel stages h z₀) - y from rfl,
    iteratedDeriv_sub (hs_cd.of_le (by simp)) (hy_at.of_le (by simp))]
  have h1 := iteratedDeriv_splittingStep hvel hforce
    (contDiff_id : ContDiff ℝ ∞ (id : E × E → E × E)) stages i z₀
  have h2 := iteratedDeriv_ode_splitting hvel hforce
    (contDiff_id : ContDiff ℝ ∞ (id : E × E → E × E)) ⟨u, hu_nhds, hu_cd⟩ hy_ode i
  simp only [id_eq] at h1 h2; rw [h1, h2, hy0, sub_eq_zero]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [List.mem_toFinset, mem_wordsOfLen_iff] at hw
  have hcw : splittingSeriesCoeff stages w = 1 / (w.length.factorial : ℝ) :=
    hcoeff w (by omega) (by omega)
  rw [hcw, hw]
  have hfac : (i.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos i).ne'
  rw [mul_one_div_cancel hfac, one_smul]
end LieEval
end NonlinearSplittingOrder

/-! ### 4. Full 30-Word Degree-4 Nonlinear Splitting Jet -/

section FullSplittingJet4Section

/-- Full 30-word degree-`≤ 4` Lie-series coefficient tuple over a commutative ring `R`, tracking
all words of length 1 through 4 over `{A, B}` (`cA` through `cBBBB`). -/
@[ext]
structure FullSplittingJet4 (R : Type*) where
  /-- Degree-1 word `A`. -/
  cA : R
  /-- Degree-1 word `B`. -/
  cB : R
  /-- Degree-2 word `A A`. -/
  cAA : R
  /-- Degree-2 word `A B`. -/
  cAB : R
  /-- Degree-2 word `B A`. -/
  cBA : R
  /-- Degree-2 word `B B`. -/
  cBB : R
  /-- Degree-3 word `A A A`. -/
  cAAA : R
  /-- Degree-3 word `A A B`. -/
  cAAB : R
  /-- Degree-3 word `A B A`. -/
  cABA : R
  /-- Degree-3 word `A B B`. -/
  cABB : R
  /-- Degree-3 word `B A A`. -/
  cBAA : R
  /-- Degree-3 word `B A B`. -/
  cBAB : R
  /-- Degree-3 word `B B A`. -/
  cBBA : R
  /-- Degree-3 word `B B B`. -/
  cBBB : R
  /-- Degree-4 word `A A A A`. -/
  cAAAA : R
  /-- Degree-4 word `A A A B`. -/
  cAAAB : R
  /-- Degree-4 word `A A B A`. -/
  cAABA : R
  /-- Degree-4 word `A A B B`. -/
  cAABB : R
  /-- Degree-4 word `A B A A`. -/
  cABAA : R
  /-- Degree-4 word `A B A B`. -/
  cABAB : R
  /-- Degree-4 word `A B B A`. -/
  cABBA : R
  /-- Degree-4 word `A B B B`. -/
  cABBB : R
  /-- Degree-4 word `B A A A`. -/
  cBAAA : R
  /-- Degree-4 word `B A A B`. -/
  cBAAB : R
  /-- Degree-4 word `B A B A`. -/
  cBABA : R
  /-- Degree-4 word `B A B B`. -/
  cBABB : R
  /-- Degree-4 word `B B A A`. -/
  cBBAA : R
  /-- Degree-4 word `B B A B`. -/
  cBBAB : R
  /-- Degree-4 word `B B B A`. -/
  cBBBA : R
  /-- Degree-4 word `B B B B`. -/
  cBBBB : R
  deriving DecidableEq

/-- Zero `FullSplittingJet4` corresponding to the identity `[]`. -/
def FullSplittingJet4.zero (R : Type*) [Zero R] : FullSplittingJet4 R :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Exact degree-`≤ 4` exponential target `1 / |w|!` in `[CommRing R] [Algebra ℚ R]`. -/
def fullSplittingJet4Target (R : Type*) [CommRing R] [Algebra ℚ R] : FullSplittingJet4 R :=
  let h2 := algebraMap ℚ R (1 / 2)
  let h6 := algebraMap ℚ R (1 / 6); let h24 := algebraMap ℚ R (1 / 24)
  ⟨1, 1, h2, h2, h2, h2, h6, h6, h6, h6, h6, h6, h6, h6,
   h24, h24, h24, h24, h24, h24, h24, h24, h24, h24, h24, h24, h24, h24, h24, h24⟩

/-- Left-multiplication of `j` by `exp(c A)` through degree 4. -/
def FullSplittingJet4.consA {R : Type*} [CommRing R] [Algebra ℚ R]
    (c : R) (j : FullSplittingJet4 R) : FullSplittingJet4 R :=
  let c2 := algebraMap ℚ R (1 / 2) * c ^ 2
  let c3 := algebraMap ℚ R (1 / 6) * c ^ 3; let c4 := algebraMap ℚ R (1 / 24) * c ^ 4
  ⟨j.cA + c, j.cB, j.cAA + c * j.cA + c2, j.cAB + c * j.cB, j.cBA, j.cBB,
   j.cAAA + c * j.cAA + c2 * j.cA + c3, j.cAAB + c * j.cAB + c2 * j.cB,
   j.cABA + c * j.cBA, j.cABB + c * j.cBB, j.cBAA, j.cBAB, j.cBBA, j.cBBB,
   j.cAAAA + c * j.cAAA + c2 * j.cAA + c3 * j.cA + c4,
   j.cAAAB + c * j.cAAB + c2 * j.cAB + c3 * j.cB,
   j.cAABA + c * j.cABA + c2 * j.cBA, j.cAABB + c * j.cABB + c2 * j.cBB,
   j.cABAA + c * j.cBAA, j.cABAB + c * j.cBAB, j.cABBA + c * j.cBBA, j.cABBB + c * j.cBBB,
   j.cBAAA, j.cBAAB, j.cBABA, j.cBABB, j.cBBAA, j.cBBAB, j.cBBBA, j.cBBBB⟩

lemma FullSplittingJet4.zero_def (R : Type*) [Zero R] : FullSplittingJet4.zero R =
    ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ :=
  by rfl

lemma FullSplittingJet4.consA_def {R : Type*} [CommRing R] [Algebra ℚ R] (c : R)
    (j : FullSplittingJet4 R) : FullSplittingJet4.consA c j =
      let c2 := algebraMap ℚ R (1 / 2) * c ^ 2
      let c3 := algebraMap ℚ R (1 / 6) * c ^ 3; let c4 := algebraMap ℚ R (1 / 24) * c ^ 4
      ⟨j.cA + c, j.cB, j.cAA + c * j.cA + c2, j.cAB + c * j.cB, j.cBA, j.cBB,
       j.cAAA + c * j.cAA + c2 * j.cA + c3, j.cAAB + c * j.cAB + c2 * j.cB,
       j.cABA + c * j.cBA, j.cABB + c * j.cBB, j.cBAA, j.cBAB, j.cBBA, j.cBBB,
       j.cAAAA + c * j.cAAA + c2 * j.cAA + c3 * j.cA + c4,
       j.cAAAB + c * j.cAAB + c2 * j.cAB + c3 * j.cB,
       j.cAABA + c * j.cABA + c2 * j.cBA, j.cAABB + c * j.cABB + c2 * j.cBB,
       j.cABAA + c * j.cBAA, j.cABAB + c * j.cBAB, j.cABBA + c * j.cBBA, j.cABBB + c * j.cBBB,
       j.cBAAA, j.cBAAB, j.cBABA, j.cBABB, j.cBBAA, j.cBBAB, j.cBBBA, j.cBBBB⟩ := by rfl

/-- Left-multiplication of `j` by `exp(d B)` through degree 4. -/
def FullSplittingJet4.consB {R : Type*} [CommRing R] [Algebra ℚ R]
    (d : R) (j : FullSplittingJet4 R) : FullSplittingJet4 R :=
  let d2 := algebraMap ℚ R (1 / 2) * d ^ 2
  let d3 := algebraMap ℚ R (1 / 6) * d ^ 3; let d4 := algebraMap ℚ R (1 / 24) * d ^ 4
  ⟨j.cA, j.cB + d, j.cAA, j.cAB, j.cBA + d * j.cA, j.cBB + d * j.cB + d2, j.cAAA, j.cAAB,
   j.cABA, j.cABB, j.cBAA + d * j.cAA, j.cBAB + d * j.cAB, j.cBBA + d * j.cBA + d2 * j.cA,
   j.cBBB + d * j.cBB + d2 * j.cB + d3, j.cAAAA, j.cAAAB, j.cAABA, j.cAABB, j.cABAA, j.cABAB,
   j.cABBA, j.cABBB, j.cBAAA + d * j.cAAA, j.cBAAB + d * j.cAAB, j.cBABA + d * j.cABA,
   j.cBABB + d * j.cABB, j.cBBAA + d * j.cBAA + d2 * j.cAA, j.cBBAB + d * j.cBAB + d2 * j.cAB,
   j.cBBBA + d * j.cBBA + d2 * j.cBA + d3 * j.cA,
   j.cBBBB + d * j.cBBB + d2 * j.cBB + d3 * j.cB + d4⟩

lemma FullSplittingJet4.consB_def {R : Type*} [CommRing R] [Algebra ℚ R] (d : R)
    (j : FullSplittingJet4 R) : FullSplittingJet4.consB d j =
      let d2 := algebraMap ℚ R (1 / 2) * d ^ 2
      let d3 := algebraMap ℚ R (1 / 6) * d ^ 3; let d4 := algebraMap ℚ R (1 / 24) * d ^ 4
      ⟨j.cA, j.cB + d, j.cAA, j.cAB, j.cBA + d * j.cA, j.cBB + d * j.cB + d2, j.cAAA, j.cAAB,
       j.cABA, j.cABB, j.cBAA + d * j.cAA, j.cBAB + d * j.cAB, j.cBBA + d * j.cBA + d2 * j.cA,
       j.cBBB + d * j.cBB + d2 * j.cB + d3, j.cAAAA, j.cAAAB, j.cAABA, j.cAABB, j.cABAA, j.cABAB,
       j.cABBA, j.cABBB, j.cBAAA + d * j.cAAA, j.cBAAB + d * j.cAAB, j.cBABA + d * j.cABA,
       j.cBABB + d * j.cABB, j.cBBAA + d * j.cBAA + d2 * j.cAA, j.cBBAB + d * j.cBAB + d2 * j.cAB,
       j.cBBBA + d * j.cBBA + d2 * j.cBA + d3 * j.cA,
       j.cBBBB + d * j.cBBB + d2 * j.cBB + d3 * j.cB + d4⟩ := by rfl

/-- Full 30-word degree-4 jet accumulated via `foldr` over `stages : List (R ⊕ R)`. -/
def fullSplittingJet4 {R : Type*} [CommRing R] [Algebra ℚ R]
    (stages : List (R ⊕ R)) : FullSplittingJet4 R :=
  stages.foldr (fun st j ↦ match st with | Sum.inl d => j.consB d | Sum.inr c => j.consA c)
    (FullSplittingJet4.zero R)

@[simp] lemma fullSplittingJet4_nil {R : Type*} [CommRing R] [Algebra ℚ R] :
    fullSplittingJet4 ([] : List (R ⊕ R)) = FullSplittingJet4.zero R := by rfl
@[simp] lemma fullSplittingJet4_inl {R : Type*} [CommRing R] [Algebra ℚ R]
    (d : R) (rest : List (R ⊕ R)) :
    fullSplittingJet4 (Sum.inl d :: rest) = (fullSplittingJet4 rest).consB d := by rfl
@[simp] lemma fullSplittingJet4_inr {R : Type*} [CommRing R] [Algebra ℚ R]
    (c : R) (rest : List (R ⊕ R)) :
    fullSplittingJet4 (Sum.inr c :: rest) = (fullSplittingJet4 rest).consA c := by rfl

/-- Pushforward of `FullSplittingJet4 R` along a `ℚ`-algebra homomorphism `f : R →ₐ[ℚ] S`. -/
def FullSplittingJet4.map {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (f : R →ₐ[ℚ] S) (j : FullSplittingJet4 R) : FullSplittingJet4 S :=
  ⟨f j.cA, f j.cB, f j.cAA, f j.cAB, f j.cBA, f j.cBB, f j.cAAA, f j.cAAB, f j.cABA, f j.cABB,
   f j.cBAA, f j.cBAB, f j.cBBA, f j.cBBB, f j.cAAAA, f j.cAAAB, f j.cAABA, f j.cAABB, f j.cABAA,
   f j.cABAB, f j.cABBA, f j.cABBB, f j.cBAAA, f j.cBAAB, f j.cBABA, f j.cBABB, f j.cBBAA,
   f j.cBBAB, f j.cBBBA, f j.cBBBB⟩

theorem fullSplittingJet4_map {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (f : R →ₐ[ℚ] S) (stages : List (R ⊕ R)) :
    fullSplittingJet4 (stages.map (Sum.map f f)) = (fullSplittingJet4 stages).map f := by
  induction stages with
  | nil => simp [fullSplittingJet4_nil, FullSplittingJet4.map, FullSplittingJet4.zero]
  | cons st rest ih =>
    cases st with
    | inl d => simp only [List.map_cons, Sum.map_inl, fullSplittingJet4_inl, ih]
               simp [FullSplittingJet4.consB, FullSplittingJet4.map, f.commutes]
    | inr c => simp only [List.map_cons, Sum.map_inr, fullSplittingJet4_inr, ih]
               simp [FullSplittingJet4.consA, FullSplittingJet4.map, f.commutes]

/-- Word lookup on `FullSplittingJet4 R` for `w : List SplittingLetter`. -/
def FullSplittingJet4.eval {R : Type*} [Zero R] (j : FullSplittingJet4 R) :
    List SplittingLetter → R
  | [.A] => j.cA | [.B] => j.cB | [.A, .A] => j.cAA | [.A, .B] => j.cAB
  | [.B, .A] => j.cBA | [.B, .B] => j.cBB | [.A, .A, .A] => j.cAAA | [.A, .A, .B] => j.cAAB
  | [.A, .B, .A] => j.cABA | [.A, .B, .B] => j.cABB | [.B, .A, .A] => j.cBAA
  | [.B, .A, .B] => j.cBAB | [.B, .B, .A] => j.cBBA | [.B, .B, .B] => j.cBBB
  | [.A, .A, .A, .A] => j.cAAAA | [.A, .A, .A, .B] => j.cAAAB | [.A, .A, .B, .A] => j.cAABA
  | [.A, .A, .B, .B] => j.cAABB | [.A, .B, .A, .A] => j.cABAA | [.A, .B, .A, .B] => j.cABAB
  | [.A, .B, .B, .A] => j.cABBA | [.A, .B, .B, .B] => j.cABBB | [.B, .A, .A, .A] => j.cBAAA
  | [.B, .A, .A, .B] => j.cBAAB | [.B, .A, .B, .A] => j.cBABA | [.B, .A, .B, .B] => j.cBABB
  | [.B, .B, .A, .A] => j.cBBAA | [.B, .B, .A, .B] => j.cBBAB | [.B, .B, .B, .A] => j.cBBBA
  | [.B, .B, .B, .B] => j.cBBBB | _ => 0

theorem fullSplittingJet4Target_eval (w : List SplittingLetter) (h1 : 1 ≤ w.length)
    (h4 : w.length ≤ 4) : (fullSplittingJet4Target ℝ).eval w = 1 / (w.length.factorial : ℝ) := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩
  · simp at h1
  · cases a <;> simp [fullSplittingJet4Target, FullSplittingJet4.eval]
  · cases a <;> cases b <;> simp [fullSplittingJet4Target, FullSplittingJet4.eval]
  · cases a <;> cases b <;> cases c <;>
      simp [fullSplittingJet4Target, FullSplittingJet4.eval, Nat.factorial]
  · cases a <;> cases b <;> cases c <;> cases d <;>
      simp [fullSplittingJet4Target, FullSplittingJet4.eval, Nat.factorial]
  · exfalso; simp only [List.length_cons] at h4; omega

theorem fullSplittingJet4Target_map {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S]
    [Algebra ℚ S] (f : R →ₐ[ℚ] S) :
    (fullSplittingJet4Target R).map f = fullSplittingJet4Target S := by
  simp [fullSplittingJet4Target, FullSplittingJet4.map, f.commutes]

theorem fullSplittingJet4Target_real_eq : fullSplittingJet4Target ℝ =
    ⟨1, 1, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 6, 1 / 6, 1 / 6, 1 / 6, 1 / 6, 1 / 6, 1 / 6, 1 / 6,
     1 / 24, 1 / 24, 1 / 24, 1 / 24, 1 / 24, 1 / 24, 1 / 24, 1 / 24, 1 / 24, 1 / 24, 1 / 24,
     1 / 24, 1 / 24, 1 / 24, 1 / 24, 1 / 24⟩ := by simp [fullSplittingJet4Target]

theorem fullSplittingJet4_leapfrogKDK_eval2 (w : List SplittingLetter) (hw1 : 1 ≤ w.length)
    (hw2 : w.length ≤ 2) :
    (fullSplittingJet4 SeparableSplitting.leapfrogKDKWeights).eval w =
      1 / (w.length.factorial : ℝ) := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · simp at hw1
  · cases a <;> simp [SeparableSplitting.leapfrogKDKWeights_def, FullSplittingJet4.consB,
      FullSplittingJet4.consA, FullSplittingJet4.zero, FullSplittingJet4.eval]; norm_num
  · cases a <;> cases b <;> simp [SeparableSplitting.leapfrogKDKWeights_def,
      FullSplittingJet4.consB, FullSplittingJet4.consA, FullSplittingJet4.zero,
      FullSplittingJet4.eval]; norm_num
  · exfalso; simp only [List.length_cons] at hw2; omega

theorem FullSplittingJet4.eval_eq_of_deg2 {j : FullSplittingJet4 ℝ} (hcA : j.cA = 1)
    (hcB : j.cB = 1) (hcAA : j.cAA = 1 / 2) (hcAB : j.cAB = 1 / 2) (hcBA : j.cBA = 1 / 2)
    (hcBB : j.cBB = 1 / 2) (w : List SplittingLetter) (hw1 : 1 ≤ w.length)
    (hw2 : w.length ≤ 2) : j.eval w = 1 / (w.length.factorial : ℝ) := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · simp at hw1
  · cases a <;> simp [FullSplittingJet4.eval, hcA, hcB]
  · cases a <;> cases b <;> simp [FullSplittingJet4.eval, hcAA, hcAB, hcBA, hcBB]
  · exfalso; simp only [List.length_cons] at hw2; omega

theorem FullSplittingJet4.eval_sub_inv_fact_lt {j : FullSplittingJet4 ℝ} {ε : ℝ}
    (h : |j.cA - 1| < ε ∧ |j.cB - 1| < ε ∧ |j.cAA - 1 / 2| < ε ∧ |j.cAB - 1 / 2| < ε ∧
      |j.cBA - 1 / 2| < ε ∧ |j.cBB - 1 / 2| < ε ∧ |j.cAAA - 1 / 6| < ε ∧ |j.cAAB - 1 / 6| < ε ∧
      |j.cABA - 1 / 6| < ε ∧ |j.cABB - 1 / 6| < ε ∧ |j.cBAA - 1 / 6| < ε ∧ |j.cBAB - 1 / 6| < ε ∧
      |j.cBBA - 1 / 6| < ε ∧ |j.cBBB - 1 / 6| < ε ∧ |j.cAAAA - 1 / 24| < ε ∧
      |j.cAAAB - 1 / 24| < ε ∧ |j.cAABA - 1 / 24| < ε ∧ |j.cAABB - 1 / 24| < ε ∧
      |j.cABAA - 1 / 24| < ε ∧ |j.cABAB - 1 / 24| < ε ∧ |j.cABBA - 1 / 24| < ε ∧
      |j.cABBB - 1 / 24| < ε ∧ |j.cBAAA - 1 / 24| < ε ∧ |j.cBAAB - 1 / 24| < ε ∧
      |j.cBABA - 1 / 24| < ε ∧ |j.cBABB - 1 / 24| < ε ∧ |j.cBBAA - 1 / 24| < ε ∧
      |j.cBBAB - 1 / 24| < ε ∧ |j.cBBBA - 1 / 24| < ε ∧ |j.cBBBB - 1 / 24| < ε)
    (w : List SplittingLetter) (hw1 : 1 ≤ w.length) (hw4 : w.length ≤ 4) :
    |j.eval w - 1 / (w.length.factorial : ℝ)| < ε := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;>
    first | (simp at hw1; done) | (exfalso; simp only [List.length_cons] at hw4; omega) |
      first | (cases a <;> cases b <;> cases c <;> cases d) |
        (cases a <;> cases b <;> cases c) | (cases a <;> cases b) | cases a
  all_goals
    simp only [FullSplittingJet4.eval, List.length_cons, List.length_nil]
    norm_num [Nat.factorial_succ, Nat.factorial_zero]; tauto

private lemma splittingSeriesCoeff_empty (stages : List (ℝ ⊕ ℝ)) :
    splittingSeriesCoeff stages [] = 1 := by
  induction stages with | nil => rfl | cons _ _ ih => simp [splittingSeriesCoeff_cons, ih]

private lemma splittingSeriesCoeff_zero_sum {stages : List (ℝ ⊕ ℝ)} (w : List SplittingLetter)
    (hw1 : 1 ≤ w.length) (hw4 : w.length ≤ 4)
    (ih : ∀ u : List SplittingLetter, 1 ≤ u.length → u.length ≤ 4 →
      splittingSeriesCoeff stages u = (fullSplittingJet4 stages).eval u) :
    ∀ st : ℝ ⊕ ℝ, splittingSeriesCoeff (st :: stages) w =
      (fullSplittingJet4 (st :: stages)).eval w := by
  intro st
  have ⟨h2, h6, h24⟩ : algebraMap ℚ ℝ (1 / 2) = 1 / 2 ∧
      algebraMap ℚ ℝ (1 / 6) = 1 / 6 ∧ algebraMap ℚ ℝ (1 / 24) = 1 / 24 := by norm_num
  have ⟨hf1, hf2, hf3, hf4⟩ : ((Nat.factorial 1 : ℕ) : ℝ) = 1 ∧ ((Nat.factorial 2 : ℕ) : ℝ) = 2 ∧
      ((Nat.factorial 3 : ℕ) : ℝ) = 6 ∧ ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;>
    first | (simp at hw1; done) | (exfalso; simp only [List.length_cons] at hw4; omega) |
      (cases st <;> first | (cases a <;> cases b <;> cases c <;> cases d) |
        (cases a <;> cases b <;> cases c) | (cases a <;> cases b) | cases a)
  all_goals
    simp only [splittingSeriesCoeff_cons, List.length_cons, List.length_nil,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      List.drop_zero, List.drop_succ_cons]
    repeat rw [ih _ (by decide) (by decide)]
    rw [splittingSeriesCoeff_empty]
    (try rw [fullSplittingJet4_inl]); (try rw [fullSplittingJet4_inr])
    (try unfold FullSplittingJet4.consB); (try unfold FullSplittingJet4.consA)
    unfold FullSplittingJet4.eval
    simp only [h2, h6, h24, hf1, hf2, hf3, hf4, Nat.factorial_zero, Nat.cast_one]
    simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, div_eq_inv_mul, mul_assoc]

/-- Equivalence between `splittingSeriesCoeff stages w` and `(fullSplittingJet4 stages).eval w`
for every word `w` of length `1 ≤ w.length ≤ 4`. -/
theorem splittingSeriesCoeff_eq_fullSplittingJet4 (stages : List (ℝ ⊕ ℝ))
    (w : List SplittingLetter) (hw1 : 1 ≤ w.length) (hw4 : w.length ≤ 4) :
    splittingSeriesCoeff stages w = (fullSplittingJet4 stages).eval w := by
  induction stages generalizing w with
  | nil =>
    rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩
    · simp at hw1
    · cases a <;> rfl
    · cases a <;> cases b <;> rfl
    · cases a <;> cases b <;> cases c <;> rfl
    · cases a <;> cases b <;> cases c <;> cases d <;> rfl
    · exfalso; simp only [List.length_cons] at hw4; omega
  | cons st rest ih => exact splittingSeriesCoeff_zero_sum w hw1 hw4 ih st

section SmoothOrderJet4
open scoped ContDiff

/-- **Fourth-Order Nonlinear Accuracy Criterion**: if `vel, force : E → E` are $C^\infty$ and
`fullSplittingJet4 stages = fullSplittingJet4Target ℝ`, then
`SeparableSplitting.splittingStep force vel stages` has global smooth local order `4` for
`fun z ↦ (vel z.2, force z.1)` on `E × E`. -/
theorem splittingStep_hasSmoothLocalOrder_four_of_fullJet4
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {vel force : E → E} (hvel : ContDiff ℝ ∞ vel) (hforce : ContDiff ℝ ∞ force)
    (stages : List (ℝ ⊕ ℝ))
    (hjet : fullSplittingJet4 stages = fullSplittingJet4Target ℝ) :
    SymmetricComposition.HasSmoothLocalOrderFor (fun z : E × E ↦ (vel z.2, force z.1)) 4
      (fun dt z ↦ SeparableSplitting.splittingStep force vel stages dt z) := by
  refine splittingStep_hasSmoothLocalOrder_of_series hvel hforce stages 4 ?_
  intro w hw1 hw4
  rw [splittingSeriesCoeff_eq_fullSplittingJet4 stages w hw1 hw4, hjet]
  exact fullSplittingJet4Target_eval w hw1 hw4
end SmoothOrderJet4
end FullSplittingJet4Section

attribute [nolint defsWithUnderscore] blockLinOp blockVelOp blockForceOp blockTaylor2 blockTaylor4
  SplittingJet4.wA SplittingJet4.wB SplittingJet4.wAB SplittingJet4.wBA SplittingJet4.wABA
  SplittingJet4.wBAB SplittingJet4.wABAB SplittingJet4.wBABA SplittingJet4.step splittingJet4
  algebraStageFactor algebraSplittingProd algebraTaylor4 algebraRem4Aux algebraRem4 splittingRem4
  wordsOfLen instDecidableEqSplittingLetter instReprSplittingLetter instReprSplittingLetter.repr
  splittingSeriesCoeff lieVelOp lieForceOp lieLetterOp evalSplittingWord FullSplittingJet4.cA
  FullSplittingJet4.cB FullSplittingJet4.cAA FullSplittingJet4.cAB FullSplittingJet4.cBA
  FullSplittingJet4.cBB FullSplittingJet4.cAAA FullSplittingJet4.cAAB FullSplittingJet4.cABA
  FullSplittingJet4.cABB FullSplittingJet4.cBAA FullSplittingJet4.cBAB FullSplittingJet4.cBBA
  FullSplittingJet4.cBBB FullSplittingJet4.cAAAA FullSplittingJet4.cAAAB FullSplittingJet4.cAABA
  FullSplittingJet4.cAABB FullSplittingJet4.cABAA FullSplittingJet4.cABAB FullSplittingJet4.cABBA
  FullSplittingJet4.cABBB FullSplittingJet4.cBAAA FullSplittingJet4.cBAAB FullSplittingJet4.cBABA
  FullSplittingJet4.cBABB FullSplittingJet4.cBBAA FullSplittingJet4.cBBAB FullSplittingJet4.cBBBA
  FullSplittingJet4.cBBBB instDecidableEqFullSplittingJet4
  instDecidableEqFullSplittingJet4.decEq FullSplittingJet4.zero fullSplittingJet4Target
  FullSplittingJet4.consA FullSplittingJet4.consB fullSplittingJet4 FullSplittingJet4.map
  FullSplittingJet4.eval

end Papers.arxiv_2310_04998
