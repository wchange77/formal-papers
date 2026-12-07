module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Kullberg, Martin A. Skoglund,
   Isaac Skog, and Gustaf Hendeby, "Dynamically Iterated Filters: A unified framework for
   improved iterated filtering via smoothing", arXiv:2404.15359 (2024-04-17),
   https://arxiv.org/abs/2404.15359v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_15359.GaussNewtonDamped

/-!
# Damped Dynamically Iterated Filters and Doubly-Iterated DIPLF

Formalization of Section IV (`damped.tex` lines 41–48) and Algorithm 2 (,
`damped_algorithm.tex`) of Kullberg, Skoglund, Skog, and Hendeby, *Dynamically Iterated Filters:
A unified framework for improved iterated filtering via smoothing* (`arXiv:2404.15359`):

1. **Bounded geometric backtracking (`alg:dampeddif`, lines 13–16)**:
   `backtrackStep`, positivity `backtrackStep_pos`, and bounded decrease `backtrackStep_le`.
2. **Damped DIF and doubly-iterated DIPLF (, `damped.tex` lines 41–48)**:
   `dampedDIFInnerStep`, `dampedDIFInnerLoop`, outer-loop `dampedDIPLF`, loss monotonicity
   `dampedDIFInnerStep_loss_le`, covariance positive definiteness (`dampedDIFInnerLoop_cov_posDef`,
   `dampedDIPLF_cov_posDef`), and affine fixed-point invariance
   (`dampedDIFInnerLoop_fixedPoint_of_const_affine`, `dampedDIPLF_fixedPoint_of_const_affine`).
3. **Algorithm 2 errata witnesses (`damped_algorithm.tex`)**:
   non-termination witness `exists_damped_alg_while_leq_nonterminating` for the `≤` loop typo
   (line 14), and frozen- vs. updated-covariance inequality
   `exists_damped_alg_frozen_cov_ne_updated_cov` (line 25).

## Main declarations

* `Papers.arxiv_2404_15359.backtrackStep`,
  `Papers.arxiv_2404_15359.backtrackStep_pos`,
  `Papers.arxiv_2404_15359.backtrackStep_le`.
* `Papers.arxiv_2404_15359.dampedDIFInnerStep`,
  `Papers.arxiv_2404_15359.dampedDIFInnerLoop`,
  `Papers.arxiv_2404_15359.dampedDIPLF`,
  `Papers.arxiv_2404_15359.dampedDIFInnerStep_loss_le`,
  `Papers.arxiv_2404_15359.dampedDIFInnerLoop_cov_posDef`,
  `Papers.arxiv_2404_15359.dampedDIPLF_cov_posDef`,
  `Papers.arxiv_2404_15359.dampedDIFInnerLoop_fixedPoint_of_const_affine`,
  `Papers.arxiv_2404_15359.dampedDIPLF_fixedPoint_of_const_affine`.
* `Papers.arxiv_2404_15359.exists_damped_alg_while_leq_nonterminating`,
  `Papers.arxiv_2404_15359.exists_damped_alg_frozen_cov_ne_updated_cov`.

## Source correspondence

* `sections/damped.tex`: lines 41–48 (outer-loop damped DIPLF).
* `sections/damped_algorithm.tex`: .

## Formalization Notes

* `damped_algorithm.tex` (line 14): the backtracking `while` loop tests `L(x^i + α p^i) ≤ L(x^i)`
  instead of `>` (`exists_damped_alg_while_leq_nonterminating`).
* `damped_algorithm.tex` (line 25): returns the frozen covariances `\bar{P}_{k-1}, \bar{P}_k`
  assigned on line 23 (`P^0_{k-1|k}, P^0_{k|k}`) instead of the updated covariances
  `P^i_{k-1|k}, P^i_{k|k}` computed on line 24 (`exists_damped_alg_frozen_cov_ne_updated_cov`).
-/

@[expose] public section

namespace Papers.arxiv_2404_15359

open Matrix ProbabilityTheory Real

section Backtracking

variable {nx : Type*}

/-- Bounded geometric backtracking (`alg:dampeddif` lines 13–16, repaired from `≤` to `>`):
repeatedly divides `α` by `η` up to `maxBacktrack` times while `loss (s + α • p) > loss s`. -/
noncomputable def backtrackStep
    (loss : EuclideanSpace ℝ (nx ⊕ nx) → ℝ)
    (s p : EuclideanSpace ℝ (nx ⊕ nx)) (η : ℝ) : ℕ → ℝ → ℝ
  | 0, α => α
  | k + 1, α =>
    if loss (s + α • p) > loss s then backtrackStep loss s p η k (α / η)
    else α

/-- Positivity preservation for `backtrackStep` when `0 < α₀` and `0 < η`. -/
theorem backtrackStep_pos
    (loss : EuclideanSpace ℝ (nx ⊕ nx) → ℝ)
    (s p : EuclideanSpace ℝ (nx ⊕ nx)) {η : ℝ} (hη : 0 < η) :
    ∀ (k : ℕ) {α₀ : ℝ}, 0 < α₀ → 0 < backtrackStep loss s p η k α₀
  | 0, _, hα => hα
  | k + 1, α₀, hα => by
    dsimp only [backtrackStep]
    split_ifs
    · exact backtrackStep_pos loss s p hη k (div_pos hα hη)
    · exact hα

/-- Bounded backtracking decrease guarantee: if some halving index `j ≤ k` satisfies
`loss (s + (α₀ / η ^ j) • p) ≤ loss s`, then `backtrackStep` terminates at a step length
achieving `loss (s + α • p) ≤ loss s`. -/
theorem backtrackStep_le
    (loss : EuclideanSpace ℝ (nx ⊕ nx) → ℝ)
    (s p : EuclideanSpace ℝ (nx ⊕ nx)) {η : ℝ} (hη : 0 < η) :
    ∀ (k : ℕ) {α₀ : ℝ},
      (∃ j ≤ k, loss (s + (α₀ / η ^ j) • p) ≤ loss s) →
        loss (s + (backtrackStep loss s p η k α₀) • p) ≤ loss s
  | 0, α₀, ⟨j, hj, hle⟩ => by
    have hj0 : j = 0 := Nat.le_zero.mp hj
    subst hj0
    simpa [backtrackStep] using hle
  | k + 1, α₀, ⟨j, hj, hle⟩ => by
    dsimp only [backtrackStep]
    split_ifs with hgt
    · have hj_pos : 0 < j := by
        by_contra hj0
        have hj0' : j = 0 := Nat.eq_zero_of_not_pos hj0
        subst hj0'
        simp only [pow_zero, div_one] at hle
        linarith
      have hrec := backtrackStep_le loss s p hη k (α₀ := α₀ / η)
        ⟨j - 1, Nat.sub_le_of_le_add hj, by
          have hj1 : j = (j - 1) + 1 := (Nat.sub_add_cancel hj_pos).symm
          have heq : α₀ / η / η ^ (j - 1) = α₀ / η ^ j := by
            rw [div_div, ← pow_succ', ← hj1]
          rwa [heq]⟩
      exact hrec
    · exact not_lt.mp hgt

end Backtracking

section DampedAlgorithmsAndErrata

variable {nx ny : Type*} [Fintype nx] [DecidableEq nx] [Fintype ny] [DecidableEq ny]

/-- One mean-update inner step of `alg:dampeddif` (`damped_algorithm.tex`, lines 8–20) with frozen
linearization covariances `(PbarPrev, PbarCurr)` and dynamic loss `eq:lossfunction_omega`. -/
noncomputable def dampedDIFInnerStep
    (linF : EuclideanSpace ℝ nx → Matrix nx nx ℝ →
      Matrix nx nx ℝ × EuclideanSpace ℝ nx × Matrix nx nx ℝ)
    (linH : EuclideanSpace ℝ nx → Matrix nx nx ℝ →
      Matrix ny nx ℝ × EuclideanSpace ℝ ny × Matrix ny ny ℝ)
    (f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx)
    (h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny)
    (Q : Matrix nx nx ℝ) (R : Matrix ny ny ℝ)
    (x₀ : EuclideanSpace ℝ nx) (P₀ : Matrix nx nx ℝ) (y : EuclideanSpace ℝ ny)
    (PbarPrev PbarCurr : Matrix nx nx ℝ)
    (η : ℝ) (maxBacktrack : ℕ)
    (xMeans : EuclideanSpace ℝ nx × EuclideanSpace ℝ nx) :
    EuclideanSpace ℝ nx × EuclideanSpace ℝ nx :=
  let out := difSingleStep linF linH Q R x₀ P₀ y xMeans.1 PbarPrev xMeans.2 PbarCurr
  let Ω_f := (linF xMeans.1 PbarPrev).2.2
  let Ω_h := (linH xMeans.2 PbarCurr).2.2
  let loss := twoStepJointLoss f h P₀ (Q + Ω_f) (R + Ω_h) x₀ y
  let s := EuclideanSpace.sumEquivProd.symm xMeans
  let ξ := EuclideanSpace.sumEquivProd.symm (out.1, out.2.2.1)
  let p := ξ - s
  let α := backtrackStep loss s p η maxBacktrack 1
  EuclideanSpace.sumEquivProd (s + α • p)

/-- Inner loop of the damped DIF, iterating `dampedDIFInnerStep` `n`
times with frozen covariances from `init`, then computing and returning the updated covariances
`P^i_{k-1|k}, P^i_{k|k}` (repairing `damped_algorithm.tex` lines 23–25). -/
noncomputable def dampedDIFInnerLoop
    (linF : EuclideanSpace ℝ nx → Matrix nx nx ℝ →
      Matrix nx nx ℝ × EuclideanSpace ℝ nx × Matrix nx nx ℝ)
    (linH : EuclideanSpace ℝ nx → Matrix nx nx ℝ →
      Matrix ny nx ℝ × EuclideanSpace ℝ ny × Matrix ny ny ℝ)
    (f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx)
    (h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny)
    (Q : Matrix nx nx ℝ) (R : Matrix ny ny ℝ)
    (x₀ : EuclideanSpace ℝ nx) (P₀ : Matrix nx nx ℝ) (y : EuclideanSpace ℝ ny)
    (η : ℝ) (maxBacktrack nInner : ℕ)
    (init : EuclideanSpace ℝ nx × Matrix nx nx ℝ × EuclideanSpace ℝ nx × Matrix nx nx ℝ) :
    EuclideanSpace ℝ nx × Matrix nx nx ℝ × EuclideanSpace ℝ nx × Matrix nx nx ℝ :=
  let PbarPrev := init.2.1
  let PbarCurr := init.2.2.2
  let xFin := (dampedDIFInnerStep linF linH f h Q R x₀ P₀ y PbarPrev PbarCurr
    η maxBacktrack)^[nInner] (init.1, init.2.2.1)
  let covOut := difSingleStep linF linH Q R x₀ P₀ y xFin.1 PbarPrev xFin.2 PbarCurr
  (xFin.1, covOut.2.1, xFin.2, covOut.2.2.2)

/-- Complete doubly-iterated damped DIPLF (`damped.tex`, lines 41–48): initializes via `difInit`
and reruns `dampedDIFInnerLoop` `nOuter` times, updating `P^0_{k-1|k}, P^0_{k|k}` between outer
rounds. -/
noncomputable def dampedDIPLF
    (linF : EuclideanSpace ℝ nx → Matrix nx nx ℝ →
      Matrix nx nx ℝ × EuclideanSpace ℝ nx × Matrix nx nx ℝ)
    (linH : EuclideanSpace ℝ nx → Matrix nx nx ℝ →
      Matrix ny nx ℝ × EuclideanSpace ℝ ny × Matrix ny ny ℝ)
    (f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx)
    (h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny)
    (Q : Matrix nx nx ℝ) (R : Matrix ny ny ℝ)
    (x₀ : EuclideanSpace ℝ nx) (P₀ : Matrix nx nx ℝ) (y : EuclideanSpace ℝ ny)
    (η : ℝ) (maxBacktrack nInner nOuter : ℕ) :
    EuclideanSpace ℝ nx × Matrix nx nx ℝ × EuclideanSpace ℝ nx × Matrix nx nx ℝ :=
  (dampedDIFInnerLoop linF linH f h Q R x₀ P₀ y η maxBacktrack nInner)^[nOuter]
    (difInit linF linH Q R x₀ P₀ y)

/-- Monotonicity of the iteration loss across `dampedDIFInnerStep` whenever a halving step within
`maxBacktrack` achieves non-increasing `twoStepJointLoss`. -/
theorem dampedDIFInnerStep_loss_le
    (linF : EuclideanSpace ℝ nx → Matrix nx nx ℝ →
      Matrix nx nx ℝ × EuclideanSpace ℝ nx × Matrix nx nx ℝ)
    (linH : EuclideanSpace ℝ nx → Matrix nx nx ℝ →
      Matrix ny nx ℝ × EuclideanSpace ℝ ny × Matrix ny ny ℝ)
    (f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx)
    (h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny)
    (Q : Matrix nx nx ℝ) (R : Matrix ny ny ℝ)
    (x₀ : EuclideanSpace ℝ nx) (P₀ : Matrix nx nx ℝ) (y : EuclideanSpace ℝ ny)
    (PbarPrev PbarCurr : Matrix nx nx ℝ) {η : ℝ} (hη : 0 < η) (maxBacktrack : ℕ)
    (xMeans : EuclideanSpace ℝ nx × EuclideanSpace ℝ nx)
    (hbt : ∃ j ≤ maxBacktrack,
      let out := difSingleStep linF linH Q R x₀ P₀ y xMeans.1 PbarPrev xMeans.2 PbarCurr
      let Ω_f := (linF xMeans.1 PbarPrev).2.2
      let Ω_h := (linH xMeans.2 PbarCurr).2.2
      let loss := twoStepJointLoss f h P₀ (Q + Ω_f) (R + Ω_h) x₀ y
      let s := EuclideanSpace.sumEquivProd.symm xMeans
      let p := EuclideanSpace.sumEquivProd.symm (out.1, out.2.2.1) - s
      loss (s + (1 / η ^ j) • p) ≤ loss s) :
    let Ω_f := (linF xMeans.1 PbarPrev).2.2
    let Ω_h := (linH xMeans.2 PbarCurr).2.2
    let xNext := dampedDIFInnerStep linF linH f h Q R x₀ P₀ y PbarPrev PbarCurr
      η maxBacktrack xMeans
    twoStepLoss f h P₀ (Q + Ω_f) (R + Ω_h) x₀ y xNext.1 xNext.2 ≤
      twoStepLoss f h P₀ (Q + Ω_f) (R + Ω_h) x₀ y xMeans.1 xMeans.2 := by
  dsimp only [dampedDIFInnerStep]
  set out := difSingleStep linF linH Q R x₀ P₀ y xMeans.1 PbarPrev xMeans.2 PbarCurr
  set Ω_f := (linF xMeans.1 PbarPrev).2.2
  set Ω_h := (linH xMeans.2 PbarCurr).2.2
  set loss := twoStepJointLoss f h P₀ (Q + Ω_f) (R + Ω_h) x₀ y
  set s := EuclideanSpace.sumEquivProd.symm xMeans
  set p := EuclideanSpace.sumEquivProd.symm (out.1, out.2.2.1) - s
  have hle := backtrackStep_le loss s p hη maxBacktrack hbt
  simpa only [loss, twoStepJointLoss_def, ContinuousLinearEquiv.apply_symm_apply, s] using hle

/-- Positive definiteness of both returned covariances from `dampedDIFInnerLoop`. -/
theorem dampedDIFInnerLoop_cov_posDef
    (linF : EuclideanSpace ℝ nx → Matrix nx nx ℝ →
      Matrix nx nx ℝ × EuclideanSpace ℝ nx × Matrix nx nx ℝ)
    (linH : EuclideanSpace ℝ nx → Matrix nx nx ℝ →
      Matrix ny nx ℝ × EuclideanSpace ℝ ny × Matrix ny ny ℝ)
    (f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx)
    (h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny)
    (Q : Matrix nx nx ℝ) (R : Matrix ny ny ℝ)
    (x₀ : EuclideanSpace ℝ nx) {P₀ : Matrix nx nx ℝ} (y : EuclideanSpace ℝ ny)
    (η : ℝ) (maxBacktrack nInner : ℕ)
    (init : EuclideanSpace ℝ nx × Matrix nx nx ℝ × EuclideanSpace ℝ nx × Matrix nx nx ℝ)
    (hP₀ : P₀.PosDef)
    (hQ : ∀ x P, (Q + (linF x P).2.2).PosDef)
    (hR : ∀ x P, (R + (linH x P).2.2).PosDef) :
    let out := dampedDIFInnerLoop linF linH f h Q R x₀ P₀ y η maxBacktrack nInner init
    out.2.1.PosDef ∧ out.2.2.2.PosDef := by
  dsimp only [dampedDIFInnerLoop]
  exact difSingleStep_cov_posDef linF linH Q R x₀ y _ _ _ _ hP₀ (hQ _ _) (hR _ _)

/-- Positive definiteness of both returned covariances from `dampedDIPLF`. -/
theorem dampedDIPLF_cov_posDef
    (linF : EuclideanSpace ℝ nx → Matrix nx nx ℝ →
      Matrix nx nx ℝ × EuclideanSpace ℝ nx × Matrix nx nx ℝ)
    (linH : EuclideanSpace ℝ nx → Matrix nx nx ℝ →
      Matrix ny nx ℝ × EuclideanSpace ℝ ny × Matrix ny ny ℝ)
    (f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx)
    (h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny)
    (Q : Matrix nx nx ℝ) (R : Matrix ny ny ℝ)
    (x₀ : EuclideanSpace ℝ nx) {P₀ : Matrix nx nx ℝ} (y : EuclideanSpace ℝ ny)
    (η : ℝ) (maxBacktrack nInner nOuter : ℕ)
    (hP₀ : P₀.PosDef)
    (hQ : ∀ x P, (Q + (linF x P).2.2).PosDef)
    (hR : ∀ x P, (R + (linH x P).2.2).PosDef) :
    let out := dampedDIPLF linF linH f h Q R x₀ P₀ y η maxBacktrack nInner nOuter
    out.2.1.PosDef ∧ out.2.2.2.PosDef := by
  dsimp only [dampedDIPLF]
  induction nOuter with
  | zero =>
    rw [Function.iterate_zero_apply, difInit_def]
    exact difSingleStep_cov_posDef linF linH Q R x₀ y _ _ _ _ hP₀ (hQ _ _) (hR _ _)
  | succ k _ =>
    rw [Function.iterate_succ_apply']
    exact dampedDIFInnerLoop_cov_posDef linF linH f h Q R x₀ y η maxBacktrack nInner _ hP₀ hQ hR

/-- Fixed-point invariance of `dampedDIFInnerLoop` on constant-affine models starting at
`difInit`. -/
theorem dampedDIFInnerLoop_fixedPoint_of_const_affine
    (linF : EuclideanSpace ℝ nx → Matrix nx nx ℝ →
      Matrix nx nx ℝ × EuclideanSpace ℝ nx × Matrix nx nx ℝ)
    (linH : EuclideanSpace ℝ nx → Matrix nx nx ℝ →
      Matrix ny nx ℝ × EuclideanSpace ℝ ny × Matrix ny ny ℝ)
    (f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx)
    (h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny)
    (A_f : Matrix nx nx ℝ) (b_f : EuclideanSpace ℝ nx) (Ω_f : Matrix nx nx ℝ)
    (A_h : Matrix ny nx ℝ) (b_h : EuclideanSpace ℝ ny) (Ω_h : Matrix ny ny ℝ)
    (hlinF : ∀ x P, linF x P = (A_f, b_f, Ω_f))
    (hlinH : ∀ x P, linH x P = (A_h, b_h, Ω_h))
    (Q : Matrix nx nx ℝ) (R : Matrix ny ny ℝ)
    (x₀ : EuclideanSpace ℝ nx) (P₀ : Matrix nx nx ℝ) (y : EuclideanSpace ℝ ny)
    (η : ℝ) (maxBacktrack nInner : ℕ) :
    dampedDIFInnerLoop linF linH f h Q R x₀ P₀ y η maxBacktrack nInner
        (difInit linF linH Q R x₀ P₀ y) =
      difInit linF linH Q R x₀ P₀ y := by
  set init := difInit linF linH Q R x₀ P₀ y
  have hfixed_step :
      difSingleStep linF linH Q R x₀ P₀ y init.1 init.2.1 init.2.2.1 init.2.2.2 = init := by
    simp [init, difInit_def, difSingleStep_def, hlinF, hlinH]
  have hstep : dampedDIFInnerStep linF linH f h Q R x₀ P₀ y init.2.1 init.2.2.2
      η maxBacktrack (init.1, init.2.2.1) = (init.1, init.2.2.1) := by
    dsimp only [dampedDIFInnerStep]
    rw [hfixed_step]
    simp only [sub_self, smul_zero, add_zero, ContinuousLinearEquiv.apply_symm_apply]
  have hiter : (dampedDIFInnerStep linF linH f h Q R x₀ P₀ y init.2.1 init.2.2.2
      η maxBacktrack)^[nInner] (init.1, init.2.2.1) = (init.1, init.2.2.1) :=
    Function.iterate_fixed hstep nInner
  dsimp only [dampedDIFInnerLoop]
  rw [hiter]
  dsimp only
  rw [hfixed_step]

/-- Fixed-point invariance of `dampedDIPLF` on constant-affine models: `difInit` is preserved
across all outer and inner iterations. -/
theorem dampedDIPLF_fixedPoint_of_const_affine
    (linF : EuclideanSpace ℝ nx → Matrix nx nx ℝ →
      Matrix nx nx ℝ × EuclideanSpace ℝ nx × Matrix nx nx ℝ)
    (linH : EuclideanSpace ℝ nx → Matrix nx nx ℝ →
      Matrix ny nx ℝ × EuclideanSpace ℝ ny × Matrix ny ny ℝ)
    (f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx)
    (h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny)
    (A_f : Matrix nx nx ℝ) (b_f : EuclideanSpace ℝ nx) (Ω_f : Matrix nx nx ℝ)
    (A_h : Matrix ny nx ℝ) (b_h : EuclideanSpace ℝ ny) (Ω_h : Matrix ny ny ℝ)
    (hlinF : ∀ x P, linF x P = (A_f, b_f, Ω_f))
    (hlinH : ∀ x P, linH x P = (A_h, b_h, Ω_h))
    (Q : Matrix nx nx ℝ) (R : Matrix ny ny ℝ)
    (x₀ : EuclideanSpace ℝ nx) (P₀ : Matrix nx nx ℝ) (y : EuclideanSpace ℝ ny)
    (η : ℝ) (maxBacktrack nInner nOuter : ℕ) :
    dampedDIPLF linF linH f h Q R x₀ P₀ y η maxBacktrack nInner nOuter =
      difInit linF linH Q R x₀ P₀ y := by
  dsimp only [dampedDIPLF]
  exact Function.iterate_fixed
    (dampedDIFInnerLoop_fixedPoint_of_const_affine linF linH f h A_f b_f Ω_f A_h b_h Ω_h
      hlinF hlinH Q R x₀ P₀ y η maxBacktrack nInner) nOuter

/-- Erratum witness (`damped_algorithm.tex`, line 14): on a non-degenerate 1D linear-Gaussian
model (`f = id, h = id, x₀ = 0, P₀ = 1, Q = 1, R = 1, y = 2`) starting at `s⁰ = (0, 0)`, the
step `p⁰ = ξ - s⁰` strictly decreases `twoStepJointLoss` for every `α_k = η⁻¹ ^ k` (`η > 1`),
so the printed `while L(x^i + α p^i) ≤ L(x^i)` condition never terminates. -/
theorem exists_damped_alg_while_leq_nonterminating :
    let x₀ : EuclideanSpace ℝ (Fin 1) := 0
    let P₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (2 : ℝ)
    let out := difSingleStep (analyticalAffine (id : EuclideanSpace ℝ (Fin 1) → _))
      (analyticalAffine id) Q R x₀ P₀ y 0 1 0 1
    let p : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := EuclideanSpace.sumEquivProd.symm (out.1, out.2.2.1)
    let loss := twoStepJointLoss (id : EuclideanSpace ℝ (Fin 1) → _) id P₀ Q R x₀ y
    p ≠ 0 ∧ ∀ (η : ℝ), 1 < η → ∀ (k : ℕ), loss ((η⁻¹ ^ k) • p) < loss 0 := by
  dsimp only
  set x₀ : EuclideanSpace ℝ (Fin 1) := 0
  set P₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
  set Q : Matrix (Fin 1) (Fin 1) ℝ := 1
  set R : Matrix (Fin 1) (Fin 1) ℝ := 1
  set y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (2 : ℝ)
  have hid : ∀ x P, analyticalAffine
      (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) x P = (1, 0, 0) :=
    fun x P ↦ by
      have hax := analyticalLinearization_eq_of_affine (1 : Matrix (Fin 1) (Fin 1) ℝ) 0
        (g := id) (fun z ↦ by simp) x
      simp [analyticalAffine_def, hax.1, hax.2]
  have inv_fin1 : ∀ c : ℝ, ((c • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ 0 0) = c⁻¹ := by
    intro c
    by_cases hc : c = 0
    · subst hc; simp
    · have hinv : (c • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
          c⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        apply Matrix.inv_eq_right_inv
        ext i j; fin_cases i; fin_cases j; simp [hc]
      rw [hinv]; simp
  have hout_coords :
      let out := difSingleStep (analyticalAffine (id : EuclideanSpace ℝ (Fin 1) → _))
        (analyticalAffine id) Q R x₀ P₀ y 0 1 0 1
      out.1 0 = 2 / 3 ∧ out.2.2.1 0 = 4 / 3 := by
    dsimp only
    rw [difSingleStep_def]
    dsimp only
    rw [hid]
    have h2 : (1 * (1 : Matrix (Fin 1) (Fin 1) ℝ) * 1ᵀ + (1 + 0)) =
        (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp; norm_num
    have h3 : (1 * ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * 1ᵀ + (1 + 0)) =
        (3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp; norm_num
    simp only [kfTimeUpdateMean_def, kfTimeUpdateCov_def, kalmanFilterGain_def,
      kfMeasUpdateMean_def, rtsSmoothingGain_def, rtsSmoothMean_def, P₀, Q, R, x₀, y]
    rw [h2, h3]
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_add, WithLp.ofLp_sub, Matrix.one_mulVec,
      add_zero, sub_zero, Matrix.transpose_one, Matrix.mul_one,
      Matrix.one_mul, Matrix.smul_mul, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, inv_fin1, Matrix.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Pi.add_apply, Pi.sub_apply, PiLp.add_apply, PiLp.zero_apply]
    constructor <;> norm_num
  set out := difSingleStep (analyticalAffine (id : EuclideanSpace ℝ (Fin 1) → _))
    (analyticalAffine id) Q R x₀ P₀ y 0 1 0 1
  set p : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := EuclideanSpace.sumEquivProd.symm (out.1, out.2.2.1)
  refine ⟨?_, ?_⟩
  · intro hp0
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ v (Sum.inl 0)) hp0
    change out.1 0 = 0 at h0
    linarith [hout_coords.1]
  · intro η hη k
    set α := η⁻¹ ^ k
    have hα_pos : 0 < α := pow_pos (inv_pos.mpr (lt_trans zero_lt_one hη)) k
    have hα_le : α ≤ 1 := pow_le_one₀ (inv_nonneg.mpr (by linarith)) (inv_le_one_of_one_le₀ hη.le)
    have hval : twoStepJointLoss (id : EuclideanSpace ℝ (Fin 1) → _) id P₀ Q R x₀ y (α • p) =
        2 - 4 / 3 * α * (2 - α) := by
      rw [twoStepJointLoss_def, twoStepLoss_def]
      simp only [weightedNormSq_eq_dotProduct, P₀, Q, R, inv_one, Matrix.one_mulVec]
      have h1 : (EuclideanSpace.sumEquivProd (α • p)).1 0 = α * (2 / 3) := by
        change α * out.1 0 = _
        rw [hout_coords.1]
      have h2 : (EuclideanSpace.sumEquivProd (α • p)).2 0 = α * (4 / 3) := by
        change α * out.2.2.1 0 = _
        rw [hout_coords.2]
      simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        WithLp.ofLp_sub, Pi.sub_apply, id_eq, h1, h2]
      change 2⁻¹ * ((α * (2 / 3) - (0 : ℝ)) * (α * (2 / 3) - 0) +
          (2 - α * (4 / 3)) * (2 - α * (4 / 3)) +
          (α * (4 / 3) - α * (2 / 3)) * (α * (4 / 3) - α * (2 / 3))) =
        2 - 4 / 3 * α * (2 - α)
      ring
    have hzero : twoStepJointLoss (id : EuclideanSpace ℝ (Fin 1) → _) id P₀ Q R x₀ y 0 = 2 := by
      rw [twoStepJointLoss_def, twoStepLoss_def]
      simp only [weightedNormSq_eq_dotProduct, P₀, Q, R, inv_one, Matrix.one_mulVec,
        dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        WithLp.ofLp_sub, Pi.sub_apply, id_eq]
      change 2⁻¹ * (((0 : ℝ) - 0) * (0 - 0) + (2 - 0) * (2 - 0) + (0 - 0) * (0 - 0)) = 2
      norm_num
    rw [hval, hzero]
    nlinarith

/-- Erratum witness (`damped_algorithm.tex`, line 25): returning the frozen covariances assigned
on line 23 (`PbarPrev, PbarCurr = init.2.1, init.2.2.2`) discards the updated covariances
computed on line 24 (`covOut.2.1, covOut.2.2.2`) whenever `f` is nonlinear (here
`cubicIllustrationF` from Section III-C). -/
theorem exists_damped_alg_frozen_cov_ne_updated_cov :
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (3 : ℝ)
    let P₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (4 : ℝ)
    let Q : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 / 10 : ℝ)
    let R : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 / 10 : ℝ)
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (0 : ℝ)
    let init := difInit (analyticalAffine cubicIllustrationF) (analyticalAffine id) Q R x₀ P₀ y
    let dampedOut := dampedDIFInnerLoop (analyticalAffine cubicIllustrationF)
      (analyticalAffine id) cubicIllustrationF id Q R x₀ P₀ y 2 10 1 init
    dampedOut.2.1 0 0 ≠ init.2.1 0 0 ∧ dampedOut.2.2.2 0 0 ≠ init.2.2.2 0 0 := by
  dsimp only
  set x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (3 : ℝ)
  set P₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (4 : ℝ)
  set Q : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 / 10 : ℝ)
  set R : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 / 10 : ℝ)
  set y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (0 : ℝ)
  set init := difInit (analyticalAffine cubicIllustrationF) (analyticalAffine id) Q R x₀ P₀ y
  have hid : ∀ x P, analyticalAffine
      (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) x P = (1, 0, 0) :=
    fun x P ↦ by
      have hax := analyticalLinearization_eq_of_affine (1 : Matrix (Fin 1) (Fin 1) ℝ) 0
        (g := id) (fun z ↦ by simp) x
      simp [analyticalAffine_def, hax.1, hax.2]
  have hinv_fin1 : ∀ M : Matrix (Fin 1) (Fin 1) ℝ, M⁻¹ = Matrix.of fun _ _ ↦ (M 0 0)⁻¹ := by
    intro M
    by_cases h0 : M 0 0 = 0
    · have hM : M = 0 := by ext i j; fin_cases i; fin_cases j; exact h0
      subst hM; ext i j; simp
    · apply Matrix.inv_eq_right_inv
      ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, h0]
  have hstep_formula : ∀ (u : ℝ) (PbarPrev : Matrix (Fin 1) (Fin 1) ℝ)
      (xbarCurr : EuclideanSpace ℝ (Fin 1)) (PbarCurr : Matrix (Fin 1) (Fin 1) ℝ),
      let xbar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ u
      let out := difSingleStep (analyticalAffine cubicIllustrationF) (analyticalAffine id)
        Q R x₀ P₀ y xbar PbarPrev xbarCurr PbarCurr
      let a := (3 / 100 : ℝ) * u ^ 2
      let xPred := (9 / 100 : ℝ) * u ^ 2 - (1 / 50 : ℝ) * u ^ 3
      let pPred := 4 * a ^ 2 + 1 / 10
      let xFilt := xPred / (10 * pPred + 1)
      let pFilt := pPred / (10 * pPred + 1)
      let g := (4 * a) / pPred
      out.1 0 = 3 + g * (xFilt - xPred) ∧
        out.2.1 0 0 = (4 / 5 : ℝ) / (pPred + 1 / 10) ∧
        out.2.2.1 0 = xFilt ∧
        out.2.2.2 0 0 = pFilt := by
    intro u PbarPrev xbarCurr PbarCurr
    dsimp only
    rw [difSingleStep_def]
    dsimp only
    rw [hid]
    simp only [analyticalAffine_def, analyticalLinearizationMatrix_cubicIllustrationF,
      analyticalLinearizationOffset_cubicIllustrationF, kfTimeUpdateMean_def, kfTimeUpdateCov_def,
      kalmanFilterGain_def, kfMeasUpdateMean_def, kalmanMeasUpdateCov_def,
      rtsSmoothingGain_def, rtsSmoothMean_def, rtsSmoothCov_def, add_zero, P₀, Q, R, x₀, y]
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_add, WithLp.ofLp_sub, Matrix.one_mulVec,
      Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.of_apply, Matrix.transpose_one, Matrix.transpose_apply, Matrix.one_mul,
      Matrix.mul_one, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply_eq,
      Pi.add_apply, Pi.sub_apply, PiLp.add_apply, sub_zero, hinv_fin1]
    have hp1 : (0 : ℝ) < 3 / 100 * u ^ 2 * 4 * (3 / 100 * u ^ 2) + 1 / 10 := by positivity
    have hp2 : (0 : ℝ) < 3 / 100 * u ^ 2 * 4 * (3 / 100 * u ^ 2) + 1 / 10 + 1 / 10 := by
      positivity
    refine ⟨?_, ?_, ?_, ?_⟩ <;> · field_simp [hp1.ne', hp2.ne']; ring
  have hinit0 := hstep_formula 3 P₀
    (kfTimeUpdateMean (analyticalAffine cubicIllustrationF x₀ P₀).1
      (analyticalAffine cubicIllustrationF x₀ P₀).2.1 x₀)
    (kfTimeUpdateCov (analyticalAffine cubicIllustrationF x₀ P₀).1
      (Q + (analyticalAffine cubicIllustrationF x₀ P₀).2.2) P₀)
  have hinit_s : init.1 0 = 2958 / 1229 := by
    dsimp only [init]
    rw [difInit_def]
    dsimp only at hinit0 ⊢
    rw [hinit0.1]
    norm_num
  have hinit_ps : init.2.1 0 0 = 2000 / 1229 := by
    dsimp only [init]
    rw [difInit_def]
    dsimp only at hinit0 ⊢
    rw [hinit0.2.1]
    norm_num
  have hinit_f : init.2.2.1 0 = 135 / 2458 := by
    dsimp only [init]
    rw [difInit_def]
    dsimp only at hinit0 ⊢
    rw [hinit0.2.2.1]
    norm_num
  have hinit_pf : init.2.2.2 0 0 = 979 / 12290 := by
    dsimp only [init]
    rw [difInit_def]
    dsimp only at hinit0 ⊢
    rw [hinit0.2.2.2]
    norm_num
  have hinit_fst : init.1 = WithLp.toLp 2 fun _ ↦ (2958 / 1229 : ℝ) := by
    ext i; fin_cases i; exact hinit_s
  have hinit_snd : init.2.2.1 = WithLp.toLp 2 fun _ ↦ (135 / 2458 : ℝ) := by
    ext i; fin_cases i; exact hinit_f
  have hxi := hstep_formula (2958 / 1229 : ℝ) init.2.1 init.2.2.1 init.2.2.2
  set xbar₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (2958 / 1229 : ℝ)
  set xi := difSingleStep (analyticalAffine cubicIllustrationF) (analyticalAffine id)
    Q R x₀ P₀ y xbar₀ init.2.1 init.2.2.1 init.2.2.2
  have hloss_eval : ∀ (u v : ℝ),
      twoStepJointLoss cubicIllustrationF id P₀ (Q + 0) (R + 0) x₀ y
        (EuclideanSpace.sumEquivProd.symm
          (WithLp.toLp 2 fun _ ↦ u, WithLp.toLp 2 fun _ ↦ v)) =
      2⁻¹ * ((u - 3) ^ 2 / 4 + 10 * v ^ 2 + 10 * (v - (1 / 100 : ℝ) * u ^ 3) ^ 2) := by
    intro u v
    rw [twoStepJointLoss_def, twoStepLoss_def]
    simp only [weightedNormSq_eq_dotProduct, ContinuousLinearEquiv.apply_symm_apply, add_zero]
    have hPinv : P₀⁻¹ 0 0 = 1 / 4 := by
      rw [hinv_fin1]; norm_num [P₀]
    have hQinv : Q⁻¹ 0 0 = 10 := by
      rw [hinv_fin1]; norm_num [Q]
    have hRinv : R⁻¹ 0 0 = 10 := by
      rw [hinv_fin1]; norm_num [R]
    simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.mulVec, WithLp.ofLp_sub, Pi.sub_apply, id_eq, cubicIllustrationF_apply,
      hPinv, hQinv, hRinv]
    change 2⁻¹ * ((u - 3) * (1 / 4 * (u - 3)) + (0 - v) * (10 * (0 - v)) +
        (v - 1 / 100 * u ^ 3) * (10 * (v - 1 / 100 * u ^ 3))) = _
    ring
  have hL0 : twoStepJointLoss cubicIllustrationF id P₀ (Q + 0) (R + 0) x₀ y
      (EuclideanSpace.sumEquivProd.symm (xbar₀, init.2.2.1)) =
      2⁻¹ * (((2958 / 1229 : ℝ) - 3) ^ 2 / 4 + 10 * (135 / 2458 : ℝ) ^ 2 +
        10 * ((135 / 2458 : ℝ) - (1 / 100 : ℝ) * (2958 / 1229 : ℝ) ^ 3) ^ 2) := by
    rw [hinit_snd]
    exact hloss_eval (2958 / 1229) (135 / 2458)
  have hxi1 : xi.1 = WithLp.toLp 2 fun _ ↦ xi.1 0 := by ext i; fin_cases i; rfl
  have hxi2 : xi.2.2.1 = WithLp.toLp 2 fun _ ↦ xi.2.2.1 0 := by ext i; fin_cases i; rfl
  have hL1 : twoStepJointLoss cubicIllustrationF id P₀ (Q + 0) (R + 0) x₀ y
      (EuclideanSpace.sumEquivProd.symm (xi.1, xi.2.2.1)) =
      2⁻¹ * ((xi.1 0 - 3) ^ 2 / 4 + 10 * (xi.2.2.1 0) ^ 2 +
        10 * (xi.2.2.1 0 - (1 / 100 : ℝ) * (xi.1 0) ^ 3) ^ 2) := by
    nth_rw 1 [hxi1, hxi2]
    exact hloss_eval (xi.1 0) (xi.2.2.1 0)
  have hle_loss : twoStepJointLoss cubicIllustrationF id P₀ (Q + 0) (R + 0) x₀ y
        (EuclideanSpace.sumEquivProd.symm (xi.1, xi.2.2.1)) ≤
      twoStepJointLoss cubicIllustrationF id P₀ (Q + 0) (R + 0) x₀ y
        (EuclideanSpace.sumEquivProd.symm (xbar₀, init.2.2.1)) := by
    rw [hL1, hL0, hxi.1, hxi.2.2.1]
    norm_num
  have hu1_pos : 0 < xi.1 0 := by
    rw [hxi.1]
    norm_num
  have hu1_lt : xi.1 0 < 3 := by
    rw [hxi.1]
    norm_num
  have hx1_eq : (dampedDIFInnerStep (analyticalAffine cubicIllustrationF) (analyticalAffine id)
      cubicIllustrationF id Q R x₀ P₀ y init.2.1 init.2.2.2 2 10 (init.1, init.2.2.1)).1 =
      WithLp.toLp 2 fun _ ↦ xi.1 0 := by
    dsimp only [dampedDIFInnerStep]
    have hωf : (analyticalAffine cubicIllustrationF init.1 init.2.1).2.2 = 0 := rfl
    have hωh : (analyticalAffine id init.2.2.1 init.2.2.2).2.2 = 0 := rfl
    rw [hωf, hωh]
    have hs_eq : EuclideanSpace.sumEquivProd.symm (init.1, init.2.2.1) =
        EuclideanSpace.sumEquivProd.symm (xbar₀, init.2.2.1) := by
      rw [hinit_fst]
    have hxi_eq : difSingleStep (analyticalAffine cubicIllustrationF) (analyticalAffine id) Q R
        x₀ P₀ y init.1 init.2.1 init.2.2.1 init.2.2.2 = xi := by
      rw [hinit_fst]
    rw [hxi_eq, hs_eq]
    set s := EuclideanSpace.sumEquivProd.symm (xbar₀, init.2.2.1)
    set ξ := EuclideanSpace.sumEquivProd.symm (xi.1, xi.2.2.1)
    set loss := twoStepJointLoss cubicIllustrationF id P₀ (Q + 0) (R + 0) x₀ y
    have hadd : s + (1 : ℝ) • (ξ - s) = ξ := by simp
    have hbt : backtrackStep loss s (ξ - s) 2 10 1 = 1 := by
      rw [backtrackStep]
      split_ifs with hlt
      · exact absurd hlt (by rw [hadd]; exact not_lt.mpr hle_loss)
      · rfl
    rw [hbt, hadd]
    exact hxi1
  set xFin := dampedDIFInnerStep (analyticalAffine cubicIllustrationF) (analyticalAffine id)
    cubicIllustrationF id Q R x₀ P₀ y init.2.1 init.2.2.2 2 10 (init.1, init.2.2.1)
  have hfin := hstep_formula (xi.1 0) init.2.1 xFin.2 init.2.2.2
  have hpow4 : (xi.1 0) ^ 4 < (3 : ℝ) ^ 4 :=
    pow_lt_pow_left₀ hu1_lt hu1_pos.le (by norm_num)
  have hpPred_lt :
      4 * ((3 / 100 : ℝ) * (xi.1 0) ^ 2) ^ 2 + 1 / 10 < (979 / 2500 : ℝ) := by
    linarith
  have hpPred_pos : 0 < 4 * ((3 / 100 : ℝ) * (xi.1 0) ^ 2) ^ 2 + 1 / 10 := by positivity
  dsimp only [dampedDIFInnerLoop]
  rw [Function.iterate_one]
  change (difSingleStep (analyticalAffine cubicIllustrationF) (analyticalAffine id) Q R x₀ P₀ y
      xFin.1 init.2.1 xFin.2 init.2.2.2).2.1 0 0 ≠ init.2.1 0 0 ∧
    (difSingleStep (analyticalAffine cubicIllustrationF) (analyticalAffine id) Q R x₀ P₀ y
      xFin.1 init.2.1 xFin.2 init.2.2.2).2.2.2 0 0 ≠ init.2.2.2 0 0
  rw [hx1_eq, hfin.2.1, hfin.2.2.2, hinit_ps, hinit_pf]
  constructor
  · apply ne_of_gt
    rw [lt_div_iff₀ (by positivity)]
    linarith
  · apply ne_of_lt
    rw [div_lt_iff₀ (by positivity)]
    linarith

end DampedAlgorithmsAndErrata

end Papers.arxiv_2404_15359
