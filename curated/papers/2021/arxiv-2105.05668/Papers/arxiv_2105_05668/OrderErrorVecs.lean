module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Jalilian, A. Abdi, G. Hojjati, "Variable
   stepsize SDIMSIMs for ordinary differential equations", arXiv:2105.05668,
   https://arxiv.org/abs/2105.05668. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05668.TaylorMatrices

import Mathlib.Tactic.Ring

/-!
# Order Error Vectors, Preconsistency, Matrix Equivalence, and LTE Coefficient

Formalization of the stage and output order error vectors $C_\mu(\sigma)$ and
$\widehat{C}_\mu(\sigma)$ (`\eqref{OC.C.formula}`, `\eqref{OC.Ch.formula}`), preconsistency and
consistency definitions (`main.tex:438-446`), the matrix equivalence `Corollary `,
and the principal local truncation error coefficient $\phi_p(\sigma)$ (`\eqref{LTE}`) from Section 2
of Jalilian, Abdi, and Hojjati (`arXiv:2105.05668`).

## Main declarations

- `stageOrderErrorVec`, `outputOrderErrorVec`: order error vectors $C_\mu(\sigma)$ and
  $\widehat{C}_\mu(\sigma)$ (`\eqref{OC.C.formula}`, `\eqref{OC.Ch.formula}`).
- `VSSDIMSIM.IsPreconsistent`, `VSSDIMSIM.IsConsistent`,
  `VSSDIMSIM.sum_beta_eq_one_imp_isPreconsistent`, `VSSDIMSIM.isPreconsistent_iff_sum_beta_eq_one`,
  `VSSDIMSIM.isPreconsistent_iff_sum_beta_eq_one_of_hasRankOneV`:
  preconsistency and consistency criteria (`main.tex:438-446`).
- `VSSDIMSIM.cor_OC_Matrix`: equivalence between matrix order conditions `\eqref{OC.Matrix}` and
  vanishing of $C_\mu(\sigma), \widehat{C}_\mu(\sigma)$ for $\mu = 0, \dots, p$
  (`Corollary `, `main.tex:501-520`).
- `VSSDIMSIM.lteCoeff`, `VSSDIMSIM.lteCoeff_eq_outputOrderErrorVec_succ`: principal local
  truncation error coefficient $\phi_p(\sigma) = \widehat{C}_{p+1}(\sigma)$ (`\eqref{LTE}`).

## Source correspondence

- `main.tex` (``, `arXiv:2105.05668`):
  - `\eqref{OC.C.formula}`, `\eqref{OC.Ch.formula}` (`main.tex:398-436`): `stageOrderErrorVec`,
    `outputOrderErrorVec`.
  - Definition (`main.tex:438-446`): `VSSDIMSIM.IsPreconsistent`, `VSSDIMSIM.IsConsistent`,
    `VSSDIMSIM.sum_beta_eq_one_imp_isPreconsistent`,
    `VSSDIMSIM.isPreconsistent_iff_sum_beta_eq_one`,
    `VSSDIMSIM.isPreconsistent_iff_sum_beta_eq_one_of_hasRankOneV`.
  - `Corollary ` (`main.tex:501-520`): `VSSDIMSIM.cor_OC_Matrix`.
  - `\eqref{LTE}` (`main.tex:534-551`): `VSSDIMSIM.lteCoeff`,
    `VSSDIMSIM.lteCoeff_eq_outputOrderErrorVec_succ`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2105_05668

/-! ### Order Error Vectors $C_\mu(\sigma)$ and $\widehat{C}_\mu(\sigma)$ -/

/-- Stage order error vector $C_\mu(\sigma) \in \mathbb{R}^s$ (`\eqref{OC.C.formula}`,
`main.tex:398-413`) for $\mu \in \mathbb{N}$. -/
noncomputable def stageOrderErrorVec {s r ρ : ℕ} (M : VSSDIMSIM s r ρ)
    (β : Matrix (Fin r) (Fin (ρ + 1)) ℝ) (σ : Fin ρ → ℝ) (μ : ℕ) : Fin s → ℝ :=
  match μ with
  | 0 => fun i ↦ 1 - ∑ j : Fin r, M.U σ i j * ∑ l : Fin (ρ + 1), β j l
  | 1 => fun i ↦
      M.c σ i - (∑ j : Fin s, M.A σ i j) +
        ∑ j : Fin r, M.U σ i j *
          ∑ l : Fin (ρ + 1),
            (∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ)) Finset.univ, σ ν) * β j l
  | μ + 2 => fun i ↦
      (M.c σ i) ^ (μ + 2) / ((μ + 2).factorial : ℝ) -
        (∑ j : Fin s, M.A σ i j * ((M.c σ j) ^ (μ + 1) / ((μ + 1).factorial : ℝ))) -
        (∑ j : Fin s, M.Abar σ i j * ((M.c σ j) ^ μ / (μ.factorial : ℝ))) -
        ((-1 : ℝ) ^ (μ + 2) / ((μ + 2).factorial : ℝ)) *
          ∑ j : Fin r, M.U σ i j *
            ∑ l : Fin (ρ + 1),
              (∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ)) Finset.univ, σ ν) ^
                (μ + 2) * β j l

/-- Definitional unfolding of `stageOrderErrorVec`. -/
lemma stageOrderErrorVec_def {s r ρ : ℕ} (M : VSSDIMSIM s r ρ)
    (β : Matrix (Fin r) (Fin (ρ + 1)) ℝ) (σ : Fin ρ → ℝ) (μ : ℕ) :
    stageOrderErrorVec M β σ μ =
      match μ with
      | 0 => fun i ↦ 1 - ∑ j : Fin r, M.U σ i j * ∑ l : Fin (ρ + 1), β j l
      | 1 => fun i ↦
          M.c σ i - (∑ j : Fin s, M.A σ i j) +
            ∑ j : Fin r, M.U σ i j *
              ∑ l : Fin (ρ + 1),
                (∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ)) Finset.univ, σ ν) *
                  β j l
      | μ + 2 => fun i ↦
          (M.c σ i) ^ (μ + 2) / ((μ + 2).factorial : ℝ) -
            (∑ j : Fin s, M.A σ i j * ((M.c σ j) ^ (μ + 1) / ((μ + 1).factorial : ℝ))) -
            (∑ j : Fin s, M.Abar σ i j * ((M.c σ j) ^ μ / (μ.factorial : ℝ))) -
            ((-1 : ℝ) ^ (μ + 2) / ((μ + 2).factorial : ℝ)) *
              ∑ j : Fin r, M.U σ i j *
                ∑ l : Fin (ρ + 1),
                  (∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ)) Finset.univ, σ ν) ^
                    (μ + 2) * β j l := by
  cases μ with | zero => rfl | succ μ => cases μ <;> rfl

/-- Evaluation of `stageOrderErrorVec` at $\mu = 0$. -/
@[simp, grind =] lemma stageOrderErrorVec_zero_apply {s r ρ : ℕ} (M : VSSDIMSIM s r ρ)
    (β : Matrix (Fin r) (Fin (ρ + 1)) ℝ) (σ : Fin ρ → ℝ) (i : Fin s) :
    stageOrderErrorVec M β σ 0 i =
      1 - ∑ j : Fin r, M.U σ i j * ∑ l : Fin (ρ + 1), β j l := by rfl

/-- Evaluation of `stageOrderErrorVec` at $\mu = 1$. -/
@[simp, grind =] lemma stageOrderErrorVec_one_apply {s r ρ : ℕ} (M : VSSDIMSIM s r ρ)
    (β : Matrix (Fin r) (Fin (ρ + 1)) ℝ) (σ : Fin ρ → ℝ) (i : Fin s) :
    stageOrderErrorVec M β σ 1 i =
      M.c σ i - (∑ j : Fin s, M.A σ i j) +
        ∑ j : Fin r, M.U σ i j *
          ∑ l : Fin (ρ + 1),
            (∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ)) Finset.univ, σ ν) *
              β j l := by rfl

/-- Evaluation of `stageOrderErrorVec` at $\mu + 2$. -/
@[simp, grind =] lemma stageOrderErrorVec_add_two_apply {s r ρ : ℕ} (M : VSSDIMSIM s r ρ)
    (β : Matrix (Fin r) (Fin (ρ + 1)) ℝ) (σ : Fin ρ → ℝ) (μ : ℕ) (i : Fin s) :
    stageOrderErrorVec M β σ (μ + 2) i =
      (M.c σ i) ^ (μ + 2) / ((μ + 2).factorial : ℝ) -
        (∑ j : Fin s, M.A σ i j * ((M.c σ j) ^ (μ + 1) / ((μ + 1).factorial : ℝ))) -
        (∑ j : Fin s, M.Abar σ i j * ((M.c σ j) ^ μ / (μ.factorial : ℝ))) -
        ((-1 : ℝ) ^ (μ + 2) / ((μ + 2).factorial : ℝ)) *
          ∑ j : Fin r, M.U σ i j *
            ∑ l : Fin (ρ + 1),
              (∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ)) Finset.univ, σ ν) ^
                (μ + 2) * β j l := by rfl

/-- Output order error vector $\widehat{C}_\mu(\sigma) \in \mathbb{R}^r$ (`\eqref{OC.Ch.formula}`,
`main.tex:415-436`) for $\mu \in \mathbb{N}$. -/
noncomputable def outputOrderErrorVec {s r ρ : ℕ} (M : VSSDIMSIM s r ρ)
    (β : Matrix (Fin r) (Fin (ρ + 1)) ℝ) (σ : Fin ρ → ℝ) (μ : ℕ) : Fin r → ℝ :=
  match μ with
  | 0 => fun i ↦
      (∑ l : Fin (ρ + 1), β i l) - ∑ j : Fin r, M.V σ i j * ∑ l : Fin (ρ + 1), β j l
  | 1 => fun i ↦
      β i 0 - (∑ j : Fin s, M.B σ i j) -
        (∑ l ∈ Finset.filter (fun l : Fin (ρ + 1) ↦ 2 ≤ (l : ℕ)) Finset.univ,
          (∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ) - 1) Finset.univ, σ ν) *
            β i l) +
        ∑ j : Fin r, M.V σ i j *
          ∑ l : Fin (ρ + 1),
            (∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ)) Finset.univ, σ ν) * β j l
  | μ + 2 => fun i ↦
      β i 0 / ((μ + 2).factorial : ℝ) -
        (∑ j : Fin s, M.B σ i j * ((M.c σ j) ^ (μ + 1) / ((μ + 1).factorial : ℝ))) -
        (∑ j : Fin s, M.Bbar σ i j * ((M.c σ j) ^ μ / (μ.factorial : ℝ))) +
        ((-1 : ℝ) ^ (μ + 2) / ((μ + 2).factorial : ℝ)) *
          ((∑ l ∈ Finset.filter (fun l : Fin (ρ + 1) ↦ 2 ≤ (l : ℕ)) Finset.univ,
              (∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ) - 1) Finset.univ, σ ν) ^
                (μ + 2) * β i l) -
            ∑ j : Fin r, M.V σ i j *
              ∑ l ∈ Finset.filter (fun l : Fin (ρ + 1) ↦ 1 ≤ (l : ℕ)) Finset.univ,
                (∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ)) Finset.univ, σ ν) ^
                  (μ + 2) * β j l)

/-- Definitional unfolding of `outputOrderErrorVec`. -/
lemma outputOrderErrorVec_def {s r ρ : ℕ} (M : VSSDIMSIM s r ρ)
    (β : Matrix (Fin r) (Fin (ρ + 1)) ℝ) (σ : Fin ρ → ℝ) (μ : ℕ) :
    outputOrderErrorVec M β σ μ =
      match μ with
      | 0 => fun i ↦
          (∑ l : Fin (ρ + 1), β i l) - ∑ j : Fin r, M.V σ i j * ∑ l : Fin (ρ + 1), β j l
      | 1 => fun i ↦
          β i 0 - (∑ j : Fin s, M.B σ i j) -
            (∑ l ∈ Finset.filter (fun l : Fin (ρ + 1) ↦ 2 ≤ (l : ℕ)) Finset.univ,
              (∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ) - 1) Finset.univ, σ ν) *
                β i l) +
            ∑ j : Fin r, M.V σ i j *
              ∑ l : Fin (ρ + 1),
                (∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ)) Finset.univ, σ ν) *
                  β j l
      | μ + 2 => fun i ↦
          β i 0 / ((μ + 2).factorial : ℝ) -
            (∑ j : Fin s, M.B σ i j * ((M.c σ j) ^ (μ + 1) / ((μ + 1).factorial : ℝ))) -
            (∑ j : Fin s, M.Bbar σ i j * ((M.c σ j) ^ μ / (μ.factorial : ℝ))) +
            ((-1 : ℝ) ^ (μ + 2) / ((μ + 2).factorial : ℝ)) *
              ((∑ l ∈ Finset.filter (fun l : Fin (ρ + 1) ↦ 2 ≤ (l : ℕ)) Finset.univ,
                  (∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ) - 1) Finset.univ,
                    σ ν) ^ (μ + 2) * β i l) -
                ∑ j : Fin r, M.V σ i j *
                  ∑ l ∈ Finset.filter (fun l : Fin (ρ + 1) ↦ 1 ≤ (l : ℕ)) Finset.univ,
                    (∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ)) Finset.univ, σ ν) ^
                      (μ + 2) * β j l) := by
  cases μ with | zero => rfl | succ μ => cases μ <;> rfl

/-- Evaluation of `outputOrderErrorVec` at $\mu = 0$. -/
@[simp, grind =] lemma outputOrderErrorVec_zero_apply {s r ρ : ℕ} (M : VSSDIMSIM s r ρ)
    (β : Matrix (Fin r) (Fin (ρ + 1)) ℝ) (σ : Fin ρ → ℝ) (i : Fin r) :
    outputOrderErrorVec M β σ 0 i =
      (∑ l : Fin (ρ + 1), β i l) - ∑ j : Fin r, M.V σ i j * ∑ l : Fin (ρ + 1), β j l := by rfl

/-- Evaluation of `outputOrderErrorVec` at $\mu = 1$. -/
@[simp, grind =] lemma outputOrderErrorVec_one_apply {s r ρ : ℕ} (M : VSSDIMSIM s r ρ)
    (β : Matrix (Fin r) (Fin (ρ + 1)) ℝ) (σ : Fin ρ → ℝ) (i : Fin r) :
    outputOrderErrorVec M β σ 1 i =
      β i 0 - (∑ j : Fin s, M.B σ i j) -
        (∑ l ∈ Finset.filter (fun l : Fin (ρ + 1) ↦ 2 ≤ (l : ℕ)) Finset.univ,
          (∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ) - 1) Finset.univ, σ ν) *
            β i l) +
        ∑ j : Fin r, M.V σ i j *
          ∑ l : Fin (ρ + 1),
            (∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ)) Finset.univ, σ ν) *
              β j l := by rfl

/-- Evaluation of `outputOrderErrorVec` at $\mu + 2$. -/
@[simp, grind =] lemma outputOrderErrorVec_add_two_apply {s r ρ : ℕ} (M : VSSDIMSIM s r ρ)
    (β : Matrix (Fin r) (Fin (ρ + 1)) ℝ) (σ : Fin ρ → ℝ) (μ : ℕ) (i : Fin r) :
    outputOrderErrorVec M β σ (μ + 2) i =
      β i 0 / ((μ + 2).factorial : ℝ) -
        (∑ j : Fin s, M.B σ i j * ((M.c σ j) ^ (μ + 1) / ((μ + 1).factorial : ℝ))) -
        (∑ j : Fin s, M.Bbar σ i j * ((M.c σ j) ^ μ / (μ.factorial : ℝ))) +
        ((-1 : ℝ) ^ (μ + 2) / ((μ + 2).factorial : ℝ)) *
          ((∑ l ∈ Finset.filter (fun l : Fin (ρ + 1) ↦ 2 ≤ (l : ℕ)) Finset.univ,
              (∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ) - 1) Finset.univ, σ ν) ^
                (μ + 2) * β i l) -
            ∑ j : Fin r, M.V σ i j *
              ∑ l ∈ Finset.filter (fun l : Fin (ρ + 1) ↦ 1 ≤ (l : ℕ)) Finset.univ,
                (∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ)) Finset.univ, σ ν) ^
                  (μ + 2) * β j l) := by rfl

/-! ### Preconsistency and Consistency (`Definition`, `main.tex:438-446`) -/

namespace VSSDIMSIM

/-- A VS SDIMSIM is preconsistent at $(\beta, \sigma)$ if $C_0(\sigma) = \widehat{C}_0(\sigma) = 0$
(`Definition`, `main.tex:439-440`). -/
def IsPreconsistent {s r ρ : ℕ} (M : VSSDIMSIM s r ρ)
    (β : Matrix (Fin r) (Fin (ρ + 1)) ℝ) (σ : Fin ρ → ℝ) : Prop :=
  stageOrderErrorVec M β σ 0 = 0 ∧ outputOrderErrorVec M β σ 0 = 0

/-- Definitional unfolding of `VSSDIMSIM.IsPreconsistent`. -/
lemma isPreconsistent_def {s r ρ : ℕ} (M : VSSDIMSIM s r ρ)
    (β : Matrix (Fin r) (Fin (ρ + 1)) ℝ) (σ : Fin ρ → ℝ) :
    M.IsPreconsistent β σ =
      (stageOrderErrorVec M β σ 0 = 0 ∧ outputOrderErrorVec M β σ 0 = 0) := by rfl

/-- A VS SDIMSIM is consistent at $(\beta, \sigma)$ if it is preconsistent and
$C_1(\sigma) = \widehat{C}_1(\sigma) = 0$ (`Definition`, `main.tex:440-442`). -/
def IsConsistent {s r ρ : ℕ} (M : VSSDIMSIM s r ρ)
    (β : Matrix (Fin r) (Fin (ρ + 1)) ℝ) (σ : Fin ρ → ℝ) : Prop :=
  M.IsPreconsistent β σ ∧ stageOrderErrorVec M β σ 1 = 0 ∧ outputOrderErrorVec M β σ 1 = 0

/-- Definitional unfolding of `VSSDIMSIM.IsConsistent`. -/
lemma isConsistent_def {s r ρ : ℕ} (M : VSSDIMSIM s r ρ)
    (β : Matrix (Fin r) (Fin (ρ + 1)) ℝ) (σ : Fin ρ → ℝ) :
    M.IsConsistent β σ =
      (M.IsPreconsistent β σ ∧
        stageOrderErrorVec M β σ 1 = 0 ∧ outputOrderErrorVec M β σ 1 = 0) := by rfl

/-- If $U(\sigma) e = e$, $V(\sigma) e = e$, and $\sum_{l=0}^\rho \beta_l = e$, then the method is
preconsistent (`main.tex:445-446`). -/
theorem sum_beta_eq_one_imp_isPreconsistent {s r ρ : ℕ} (M : VSSDIMSIM s r ρ)
    (β : Matrix (Fin r) (Fin (ρ + 1)) ℝ) (σ : Fin ρ → ℝ)
    (hUe : ∀ i : Fin s, ∑ j : Fin r, M.U σ i j = 1)
    (hVe : ∀ i : Fin r, ∑ j : Fin r, M.V σ i j = 1)
    (hβ : ∀ j : Fin r, ∑ l : Fin (ρ + 1), β j l = 1) :
    M.IsPreconsistent β σ := by
  rw [isPreconsistent_def]
  refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
  · simp [hβ, hUe i]
  · simp [hβ, hVe i]

/-- Under $U(\sigma) e = e$, $V(\sigma) e = e$, and injectivity of $U(\sigma)$, preconsistency is
equivalent to $\sum_{l=0}^\rho \beta_l = e$ (`main.tex:445-446`). -/
theorem isPreconsistent_iff_sum_beta_eq_one {s r ρ : ℕ} (M : VSSDIMSIM s r ρ)
    (β : Matrix (Fin r) (Fin (ρ + 1)) ℝ) (σ : Fin ρ → ℝ)
    (hUe : ∀ i : Fin s, ∑ j : Fin r, M.U σ i j = 1)
    (hVe : ∀ i : Fin r, ∑ j : Fin r, M.V σ i j = 1)
    (hUinj : Function.Injective (M.U σ).mulVec) :
    M.IsPreconsistent β σ ↔ ∀ j : Fin r, ∑ l : Fin (ρ + 1), β j l = 1 := by
  refine ⟨fun hpre ↦ ?_, M.sum_beta_eq_one_imp_isPreconsistent β σ hUe hVe⟩
  rw [isPreconsistent_def] at hpre
  have h0 : (M.U σ) *ᵥ (fun j : Fin r ↦ ∑ l : Fin (ρ + 1), β j l) =
      (M.U σ) *ᵥ (fun _ : Fin r ↦ 1) := by
    ext i
    have hi := congr_fun hpre.1 i
    simp only [stageOrderErrorVec_zero_apply, Pi.zero_apply, sub_eq_zero] at hi
    simp only [Matrix.mulVec, dotProduct, mul_one, hUe i, ← hi]
  intro j
  exact congr_fun (hUinj h0) j

/-- Under the standing rank-one assumption $V(\sigma) = e v(\sigma)^T$ with $v(\sigma)^T e = 1$
(`main.tex:297-300`), unit stage-input row sums $U(\sigma) e = e$, and $s \ge 1$, preconsistency
is equivalent to $\sum_{l=0}^\rho \beta_l = e$ (`main.tex:445-446`), without requiring injectivity
of $U(\sigma)$. -/
theorem isPreconsistent_iff_sum_beta_eq_one_of_hasRankOneV {s r ρ : ℕ} (M : VSSDIMSIM s r ρ)
    (β : Matrix (Fin r) (Fin (ρ + 1)) ℝ) (σ : Fin ρ → ℝ) {v : (Fin ρ → ℝ) → (Fin r → ℝ)}
    (hs : 0 < s) (hV : M.HasRankOneV v)
    (hUe : ∀ i : Fin s, ∑ j : Fin r, M.U σ i j = 1) :
    M.IsPreconsistent β σ ↔ ∀ j : Fin r, ∑ l : Fin (ρ + 1), β j l = 1 := by
  refine ⟨fun hpre ↦ ?_, M.sum_beta_eq_one_imp_isPreconsistent β σ hUe (hV.row_sum_eq_one σ)⟩
  rw [isPreconsistent_def] at hpre
  rw [hasRankOneV_def] at hV
  let α : ℝ := ∑ j : Fin r, v σ j * ∑ l : Fin (ρ + 1), β j l
  have hrow : ∀ j : Fin r, ∑ l : Fin (ρ + 1), β j l = α := by
    intro i
    have hi := congr_fun hpre.2 i
    simp only [outputOrderErrorVec_zero_apply, Pi.zero_apply, sub_eq_zero] at hi
    rw [hi, (hV σ).1]
    simp only [Matrix.vecMulVec_apply, one_mul]
    rfl
  have h0 := congr_fun hpre.1 ⟨0, hs⟩
  simp only [stageOrderErrorVec_zero_apply, Pi.zero_apply, sub_eq_zero] at h0
  have hα : α = 1 := by
    calc
      α = 1 * α := (one_mul α).symm
      _ = (∑ j : Fin r, M.U σ ⟨0, hs⟩ j) * α := by rw [hUe ⟨0, hs⟩]
      _ = ∑ j : Fin r, M.U σ ⟨0, hs⟩ j * α := by rw [Finset.sum_mul]
      _ = ∑ j : Fin r, M.U σ ⟨0, hs⟩ j * ∑ l : Fin (ρ + 1), β j l := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hrow j]
      _ = 1 := h0.symm
  intro j
  rw [hrow j, hα]

end VSSDIMSIM

/-! ### Shared History Summation Identities -/

/-- Convert a sum of `G.stepRatioVec` over indices `< l` in `Fin ρ` into an `Icc 1 l` sum of
`G.stepRatio`. -/
lemma sum_filter_lt_eq_Icc (G : NonuniformGrid) (ρ : ℕ) (n : ℤ) {l : ℕ} (hl : l ≤ ρ) :
    (∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < l) Finset.univ, G.stepRatioVec ρ n ν) =
      ∑ ν ∈ Finset.Icc 1 l, G.stepRatio n ν := by
  refine Finset.sum_nbij (fun i : Fin ρ ↦ (i : ℕ) + 1) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_Icc]; omega
  · intro i₁ _ i₂ _ h; dsimp only at h; exact Fin.ext (by omega)
  · intro ν hν
    simp only [Finset.mem_coe, Finset.mem_Icc] at hν
    refine ⟨⟨ν - 1, by omega⟩, ?_, by dsimp only; omega⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · intro i _; exact G.stepRatioVec_apply ρ n i

/-- Restrict a sum over `Fin (ρ + 1)` to indices `1 ≤ l` when the factor vanishes at `0`. -/
lemma sum_fin_succ_eq_filter_one {ρ : ℕ} (f : ℕ → ℝ) (hf0 : f 0 = 0)
    (g : Fin (ρ + 1) → ℝ) :
    (∑ l : Fin (ρ + 1), g l * f (l : ℕ)) =
      ∑ l ∈ Finset.filter (fun l : Fin (ρ + 1) ↦ 1 ≤ (l : ℕ)) Finset.univ,
        g l * f (l : ℕ) := by
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun l _ hl ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, Nat.lt_one_iff] at hl
  rw [hl, hf0, mul_zero]

/-- Split a sum over `Fin (ρ + 1)` into the `l = 0` term and `2 ≤ l` when the factor vanishes
at `1`. -/
lemma sum_fin_succ_eq_zero_add_filter_two {ρ : ℕ} (f : ℕ → ℝ) (hf1 : f 1 = 0)
    (g : Fin (ρ + 1) → ℝ) :
    (∑ l : Fin (ρ + 1), g l * f (l : ℕ)) =
      g 0 * f 0 +
        ∑ l ∈ Finset.filter (fun l : Fin (ρ + 1) ↦ 2 ≤ (l : ℕ)) Finset.univ,
          g l * f (l : ℕ) := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (ρ + 1)))]
  congr 1
  symm
  refine Finset.sum_subset ?_ fun l hl hnot ↦ ?_
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    exact Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by rw [Fin.val_zero]; omega), Finset.mem_univ _⟩
  · simp only [Finset.mem_erase, Finset.mem_univ, true_and, and_true, Finset.mem_filter] at hl hnot
    have hne : (l : ℕ) ≠ 0 := fun h ↦ hl (Fin.ext (by rw [Fin.val_zero]; exact h))
    have hl1 : (l : ℕ) = 1 := by omega
    rw [hl1, hf1, mul_zero]

/-- Degree-1 future-history sum identity matching `futureHistoryTaylorMatrix` column $1$. -/
lemma futureHistory_sum_one {ρ : ℕ} (σ : Fin ρ → ℝ) (w : Fin (ρ + 1) → ℝ) :
    (∑ l : Fin (ρ + 1), w l *
      if (l : ℕ) = 0 then (1 : ℝ)
      else -(∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ) - 1) Finset.univ, σ ν)) =
    w 0 -
      ∑ l ∈ Finset.filter (fun l : Fin (ρ + 1) ↦ 2 ≤ (l : ℕ)) Finset.univ,
        (∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ) - 1) Finset.univ, σ ν) * w l := by
  rw [sum_fin_succ_eq_zero_add_filter_two
    (fun m ↦ if m = 0 then (1 : ℝ)
      else -(∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < m - 1) Finset.univ, σ ν))
    (by simp)]
  simp only [↓reduceIte, mul_one]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega))]; ring

/-- Degree $\ge 2$ future-history sum identity matching `futureHistoryTaylorMatrix` and
`futureHistoryTaylorCol`. -/
lemma futureHistory_sum_ge2 {ρ : ℕ} (σ : Fin ρ → ℝ) (m : ℕ) (w : Fin (ρ + 1) → ℝ) :
    (∑ l : Fin (ρ + 1), w l *
      if (l : ℕ) = 0 then (1 : ℝ) / (((m + 2).factorial : ℝ))
      else (-(∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ) - 1) Finset.univ, σ ν)) ^
        (m + 2) / (((m + 2).factorial : ℝ))) =
    w 0 / (((m + 2).factorial : ℝ)) +
      ((-1 : ℝ) ^ (m + 2) / (((m + 2).factorial : ℝ))) *
        ∑ l ∈ Finset.filter (fun l : Fin (ρ + 1) ↦ 2 ≤ (l : ℕ)) Finset.univ,
          (∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ) - 1) Finset.univ, σ ν) ^
            (m + 2) * w l := by
  rw [sum_fin_succ_eq_zero_add_filter_two
    (fun k ↦ if k = 0 then (1 : ℝ) / (((m + 2).factorial : ℝ))
      else (-(∑ ν ∈ Finset.filter (fun r' : Fin ρ ↦ (r' : ℕ) < k - 1) Finset.univ, σ ν)) ^
        (m + 2) / (((m + 2).factorial : ℝ)))
    (by simp [zero_pow (Nat.succ_ne_zero _)])]
  simp only [↓reduceIte, Finset.mul_sum]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun l hl ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)), neg_pow]; ring

/-- Degree $\ge 2$ past-history sum identity matching `pastHistoryTaylorMatrix` and
`pastHistoryTaylorCol`. -/
lemma pastHistory_sum_ge2 {ρ : ℕ} (σ : Fin ρ → ℝ) (m : ℕ) (w : Fin (ρ + 1) → ℝ) :
    (∑ l : Fin (ρ + 1), w l *
      ((-(∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ)) Finset.univ, σ ν)) ^
        (m + 2) / (((m + 2).factorial : ℝ)))) =
    ((-1 : ℝ) ^ (m + 2) / (((m + 2).factorial : ℝ))) *
      ∑ l ∈ Finset.filter (fun l : Fin (ρ + 1) ↦ 1 ≤ (l : ℕ)) Finset.univ,
        (∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ)) Finset.univ, σ ν) ^
          (m + 2) * w l := by
  rw [sum_fin_succ_eq_filter_one
    (fun k ↦ (-(∑ ν ∈ Finset.filter (fun r' : Fin ρ ↦ (r' : ℕ) < k) Finset.univ, σ ν)) ^
      (m + 2) / (((m + 2).factorial : ℝ)))
    (by simp [zero_pow (Nat.succ_ne_zero _)])]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [neg_pow]; ring

/-! ### Matrix Order Conditions Equivalence and Principal LTE Coefficient -/

namespace VSSDIMSIM

private lemma stageOrderErrorVec_eq_matrix_sub {s r ρ : ℕ} (M : VSSDIMSIM s r ρ) (p : ℕ)
    (β : Matrix (Fin r) (Fin (ρ + 1)) ℝ) (σ : Fin ρ → ℝ) (i : Fin s) (μ : Fin (p + 1)) :
    stageOrderErrorVec M β σ (μ : ℕ) i =
      ((stageTaylorMatrix p (M.c σ) -
        (M.A σ * stageTaylorMatrix p (M.c σ) * nilpotentShiftMatrix p +
          M.Abar σ * stageTaylorMatrix p (M.c σ) * (nilpotentShiftMatrix p ^ 2) +
          M.U σ * β * pastHistoryTaylorMatrix ρ p σ) :
          Matrix (Fin s) (Fin (p + 1)) ℝ)) i μ := by
  have hA : (M.A σ * (stageTaylorMatrix p (M.c σ) * nilpotentShiftMatrix p)) i μ =
      ∑ j : Fin s, M.A σ i j *
        if (μ : ℕ) = 0 then 0 else M.c σ j ^ ((μ : ℕ) - 1) / (((μ : ℕ) - 1).factorial : ℝ) := by
    rw [Matrix.mul_apply]
    simp_rw [stageTaylorMatrix_mul_nilpotentShiftMatrix]
  have hAbar :
      (M.Abar σ * ((stageTaylorMatrix p (M.c σ) * (nilpotentShiftMatrix p ^ 2)) :
        Matrix (Fin s) (Fin (p + 1)) ℝ)) i μ =
      ∑ j : Fin s, M.Abar σ i j *
        if (μ : ℕ) < 2 then 0 else M.c σ j ^ ((μ : ℕ) - 2) / (((μ : ℕ) - 2).factorial : ℝ) := by
    rw [Matrix.mul_apply]
    simp_rw [stageTaylorMatrix_mul_nilpotentShiftMatrix_sq]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_assoc, hA, hAbar,
    stageTaylorMatrix_apply]
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, pastHistoryTaylorMatrix_apply]
  cases hμ : (μ : ℕ) with
  | zero =>
    simp [stageOrderErrorVec_zero_apply]
  | succ μ' =>
    cases μ' with
    | zero =>
      simp only [stageOrderErrorVec_one_apply, zero_add, pow_one, Nat.factorial_one, Nat.cast_one,
        div_one, one_ne_zero, ↓reduceIte, Nat.sub_self, pow_zero, Nat.factorial_zero, mul_one,
        (by omega : 1 < 2), mul_zero, Finset.sum_const_zero, add_zero]
      have hcomm :
          (∑ j : Fin r, M.U σ i j * ∑ l : Fin (ρ + 1),
            (∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ)) Finset.univ, σ ν) *
              β j l) =
          -(∑ j : Fin r, M.U σ i j * ∑ l : Fin (ρ + 1),
            -(β j l *
              (∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ)) Finset.univ, σ ν))) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← mul_neg, ← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        ring
      rw [hcomm]; ring
    | succ m =>
      have hm2 : m + 1 + 1 = m + 2 := rfl
      have hsub1 : m + 2 - 1 = m + 1 := rfl
      have hsub2 : m + 2 - 2 = m := rfl
      rw [hm2, hsub1, hsub2, stageOrderErrorVec_add_two_apply]
      simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
        not_lt.mpr (by omega : 2 ≤ m + 2)]
      have hU :
          (((-1 : ℝ) ^ (m + 2) / (((m + 2).factorial : ℝ))) *
            ∑ j : Fin r, M.U σ i j * ∑ l : Fin (ρ + 1),
              (∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ)) Finset.univ, σ ν) ^
                (m + 2) * β j l) =
          ∑ j : Fin r, M.U σ i j * ∑ l : Fin (ρ + 1), β j l *
            ((-(∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ)) Finset.univ, σ ν)) ^
              (m + 2) / (((m + 2).factorial : ℝ))) := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        rw [neg_pow]; ring
      rw [hU]; ring

private lemma outputOrderErrorVec_eq_matrix_sub {s r ρ : ℕ} (M : VSSDIMSIM s r ρ) (p : ℕ)
    (β : Matrix (Fin r) (Fin (ρ + 1)) ℝ) (σ : Fin ρ → ℝ) (i : Fin r) (μ : Fin (p + 1)) :
    outputOrderErrorVec M β σ (μ : ℕ) i =
      ((β * futureHistoryTaylorMatrix ρ p σ -
        (M.B σ * stageTaylorMatrix p (M.c σ) * nilpotentShiftMatrix p +
          M.Bbar σ * stageTaylorMatrix p (M.c σ) * (nilpotentShiftMatrix p ^ 2) +
          M.V σ * β * pastHistoryTaylorMatrix ρ p σ) :
          Matrix (Fin r) (Fin (p + 1)) ℝ)) i μ := by
  have hB : (M.B σ * (stageTaylorMatrix p (M.c σ) * nilpotentShiftMatrix p)) i μ =
      ∑ j : Fin s, M.B σ i j *
        if (μ : ℕ) = 0 then 0 else M.c σ j ^ ((μ : ℕ) - 1) / (((μ : ℕ) - 1).factorial : ℝ) := by
    rw [Matrix.mul_apply]
    simp_rw [stageTaylorMatrix_mul_nilpotentShiftMatrix]
  have hBbar :
      (M.Bbar σ * ((stageTaylorMatrix p (M.c σ) * (nilpotentShiftMatrix p ^ 2)) :
        Matrix (Fin s) (Fin (p + 1)) ℝ)) i μ =
      ∑ j : Fin s, M.Bbar σ i j *
        if (μ : ℕ) < 2 then 0 else M.c σ j ^ ((μ : ℕ) - 2) / (((μ : ℕ) - 2).factorial : ℝ) := by
    rw [Matrix.mul_apply]
    simp_rw [stageTaylorMatrix_mul_nilpotentShiftMatrix_sq]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_assoc, hB, hBbar]
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, futureHistoryTaylorMatrix_apply, pastHistoryTaylorMatrix_apply]
  cases hμ : (μ : ℕ) with
  | zero =>
    simp only [outputOrderErrorVec_zero_apply, Nat.factorial_zero, Nat.cast_one, div_one,
      ↓reduceIte, pow_zero, mul_one, Nat.ofNat_pos, mul_zero, Finset.sum_const_zero, zero_add]
    have h1 : (∑ l : Fin (ρ + 1), β i l * if (l : ℕ) = 0 then (1 : ℝ) else 1) =
        ∑ l : Fin (ρ + 1), β i l := Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> ring
    rw [h1]
  | succ μ' =>
    cases μ' with
    | zero =>
      simp only [zero_add, outputOrderErrorVec_one_apply, Nat.factorial_one, Nat.cast_one, div_one,
        one_ne_zero, ↓reduceIte, (by omega : 1 < 2), mul_zero, Finset.sum_const_zero, add_zero,
        Nat.sub_self, pow_zero, Nat.factorial_zero, mul_one, pow_one]
      rw [futureHistory_sum_one]
      have hpast1 :
          (∑ j : Fin r, M.V σ i j * ∑ l : Fin (ρ + 1), β j l *
            -(∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ)) Finset.univ, σ ν)) =
          -(∑ j : Fin r, M.V σ i j * ∑ l : Fin (ρ + 1),
            (∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ)) Finset.univ, σ ν) *
              β j l) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← mul_neg, ← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        ring
      rw [hpast1]; ring
    | succ m =>
      have hm2 : m + 1 + 1 = m + 2 := rfl
      have hsub1 : m + 2 - 1 = m + 1 := rfl
      have hsub2 : m + 2 - 2 = m := rfl
      rw [hm2, hsub1, hsub2, outputOrderErrorVec_add_two_apply]
      simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
        not_lt.mpr (by omega : 2 ≤ m + 2)]
      rw [futureHistory_sum_ge2]; simp_rw [pastHistory_sum_ge2]
      have hV :
          (((-1 : ℝ) ^ (m + 2) / (((m + 2).factorial : ℝ))) *
            ∑ j : Fin r, M.V σ i j *
              ∑ l ∈ Finset.filter (fun l : Fin (ρ + 1) ↦ 1 ≤ (l : ℕ)) Finset.univ,
                (∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ)) Finset.univ, σ ν) ^
                  (m + 2) * β j l) =
          ∑ j : Fin r, M.V σ i j *
            (((-1 : ℝ) ^ (m + 2) / (((m + 2).factorial : ℝ))) *
              ∑ l ∈ Finset.filter (fun l : Fin (ρ + 1) ↦ 1 ≤ (l : ℕ)) Finset.univ,
                (∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ)) Finset.univ, σ ν) ^
                  (m + 2) * β j l) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [mul_sub, hV]; ring

/-- `Corollary ` (`main.tex:501-520`): the matrix order conditions
`\eqref{OC.Matrix}` hold at $(\beta, \sigma)$ if and only if
$C_\mu(\sigma) = \widehat{C}_\mu(\sigma) = 0$ for all $\mu = 0, 1, \dots, p$. -/
theorem cor_OC_Matrix {s r ρ : ℕ} (M : VSSDIMSIM s r ρ) (p : ℕ)
    (β : Matrix (Fin r) (Fin (ρ + 1)) ℝ) (σ : Fin ρ → ℝ) :
    M.SatisfiesOrderConditions p β σ ↔
      ∀ μ : Fin (p + 1),
        stageOrderErrorVec M β σ μ = 0 ∧ outputOrderErrorVec M β σ μ = 0 := by
  rw [satisfiesOrderConditions_def]; dsimp only
  constructor
  · rintro ⟨hC, hT⟩ μ
    refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
    · rw [stageOrderErrorVec_eq_matrix_sub, ← hC, sub_self, Matrix.zero_apply, Pi.zero_apply]
    · rw [outputOrderErrorVec_eq_matrix_sub, ← hT, sub_self, Matrix.zero_apply, Pi.zero_apply]
  · intro hoc
    refine ⟨?_, ?_⟩
    · ext i μ
      have hi := congr_fun (hoc μ).1 i
      rw [stageOrderErrorVec_eq_matrix_sub, Matrix.sub_apply, Pi.zero_apply, sub_eq_zero] at hi
      exact hi
    · ext i μ
      have hi := congr_fun (hoc μ).2 i
      rw [outputOrderErrorVec_eq_matrix_sub, Matrix.sub_apply, Pi.zero_apply, sub_eq_zero] at hi
      exact hi

/-- Principal local truncation error coefficient vector $\phi_p(\sigma) \in \mathbb{R}^r$
(`\eqref{LTE}`, `main.tex:534-537`):
$\phi_p(\sigma) = \beta \widehat{T}_{p+1}(\sigma) - B(\sigma) C_p(\sigma) -
\overline{B}(\sigma) C_{p-1}(\sigma) - V(\sigma) \beta T_{p+1}(\sigma)$ (with the $\overline{B}$
term vanishing when $p = 0$). -/
noncomputable def lteCoeff {s r ρ : ℕ} (M : VSSDIMSIM s r ρ) (p : ℕ)
    (β : Matrix (Fin r) (Fin (ρ + 1)) ℝ) (σ : Fin ρ → ℝ) : Fin r → ℝ :=
  β *ᵥ futureHistoryTaylorCol ρ p σ -
    M.B σ *ᵥ stageTaylorCol p (M.c σ) -
    (if p = 0 then 0 else M.Bbar σ *ᵥ stageTaylorCol (p - 1) (M.c σ)) -
    M.V σ *ᵥ (β *ᵥ pastHistoryTaylorCol ρ p σ)

/-- Definitional unfolding of `VSSDIMSIM.lteCoeff`. -/
lemma lteCoeff_def {s r ρ : ℕ} (M : VSSDIMSIM s r ρ) (p : ℕ)
    (β : Matrix (Fin r) (Fin (ρ + 1)) ℝ) (σ : Fin ρ → ℝ) :
    M.lteCoeff p β σ =
      β *ᵥ futureHistoryTaylorCol ρ p σ -
        M.B σ *ᵥ stageTaylorCol p (M.c σ) -
        (if p = 0 then 0 else M.Bbar σ *ᵥ stageTaylorCol (p - 1) (M.c σ)) -
        M.V σ *ᵥ (β *ᵥ pastHistoryTaylorCol ρ p σ) := by rfl

/-- Componentwise evaluation of `VSSDIMSIM.lteCoeff`. -/
@[simp, grind =] lemma lteCoeff_apply {s r ρ : ℕ} (M : VSSDIMSIM s r ρ) (p : ℕ)
    (β : Matrix (Fin r) (Fin (ρ + 1)) ℝ) (σ : Fin ρ → ℝ) (i : Fin r) :
    M.lteCoeff p β σ i =
      (∑ l : Fin (ρ + 1), β i l * futureHistoryTaylorCol ρ p σ l) -
        (∑ j : Fin s, M.B σ i j * stageTaylorCol p (M.c σ) j) -
        (if p = 0 then 0 else ∑ j : Fin s, M.Bbar σ i j * stageTaylorCol (p - 1) (M.c σ) j) -
        ∑ j : Fin r, M.V σ i j * ∑ l : Fin (ρ + 1), β j l * pastHistoryTaylorCol ρ p σ l := by
  simp only [lteCoeff, Pi.sub_apply]
  split_ifs <;> simp [Matrix.mulVec, dotProduct]

/-- Identity $\phi_p(\sigma) = \widehat{C}_{p+1}(\sigma)$ equating the principal local truncation
error vector in `\eqref{LTE}` with the $(p+1)$-st output order error vector in
`\eqref{OC.Ch.formula}`. -/
theorem lteCoeff_eq_outputOrderErrorVec_succ {s r ρ : ℕ} (M : VSSDIMSIM s r ρ) (p : ℕ)
    (β : Matrix (Fin r) (Fin (ρ + 1)) ℝ) (σ : Fin ρ → ℝ) :
    M.lteCoeff p β σ = outputOrderErrorVec M β σ (p + 1) := by
  ext i
  rw [lteCoeff_apply]
  cases p with
  | zero =>
    simp only [↓reduceIte, stageTaylorCol_apply, futureHistoryTaylorCol_apply,
      pastHistoryTaylorCol_apply, zero_add, pow_one, pow_zero, Nat.factorial_one,
      Nat.factorial_zero, Nat.cast_one, div_one, mul_one, sub_zero, outputOrderErrorVec_one_apply]
    rw [futureHistory_sum_one]
    have hpast1 :
        (∑ j : Fin r, M.V σ i j * ∑ l : Fin (ρ + 1), β j l *
          -(∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ)) Finset.univ, σ ν)) =
        -(∑ j : Fin r, M.V σ i j * ∑ l : Fin (ρ + 1),
          (∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ)) Finset.univ, σ ν) *
            β j l) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    rw [hpast1]; ring
  | succ m =>
    have hsucc : m + 1 + 1 = m + 2 := rfl
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, stageTaylorCol_apply,
      futureHistoryTaylorCol_apply, pastHistoryTaylorCol_apply, Nat.add_sub_cancel]
    simp_rw [hsucc]
    rw [outputOrderErrorVec_add_two_apply, futureHistory_sum_ge2]
    simp_rw [pastHistory_sum_ge2]
    have hV :
        (((-1 : ℝ) ^ (m + 2) / (((m + 2).factorial : ℝ))) *
          ∑ j : Fin r, M.V σ i j *
            ∑ l ∈ Finset.filter (fun l : Fin (ρ + 1) ↦ 1 ≤ (l : ℕ)) Finset.univ,
              (∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ)) Finset.univ, σ ν) ^
                (m + 2) * β j l) =
        ∑ j : Fin r, M.V σ i j *
          (((-1 : ℝ) ^ (m + 2) / (((m + 2).factorial : ℝ))) *
            ∑ l ∈ Finset.filter (fun l : Fin (ρ + 1) ↦ 1 ≤ (l : ℕ)) Finset.univ,
              (∑ ν ∈ Finset.filter (fun k : Fin ρ ↦ (k : ℕ) < (l : ℕ)) Finset.univ, σ ν) ^
                (m + 2) * β j l) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [mul_sub, hV]; ring

end VSSDIMSIM

end Papers.arxiv_2105_05668
