module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liping Zhang, Juanjuan Xu, Huanshui Zhang,
   Lihua Xie, "Distributed Optimal Control and Application to Consensus of Multi-Agent Systems",
   arXiv:2309.12577, https://arxiv.org/abs/2309.12577. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12577.ErrorCostDifference
public import Papers.arxiv_2309_12577.StateConsensus
public import Papers.arxiv_2309_12577.ErrataCounterexamples

import PaperLib.Analysis.Complex.UnitDiskStability
import Mathlib.Analysis.Matrix.Order

/-!
# Joint Non-Vacuity Witnesses for Lemmas 1–2 and Theorems 1–4

Constructs two explicit, strongly connected, non-degenerate two-agent systems over
`completeDigraph2` simultaneously instantiating every hypothesis of Lemma 1, Theorem 1 (both via
`neighborErrorMeas` and via the observer-gain LMI), and Theorem 2 (Witness 1), as well as Lemma 2,
Theorem 3 (with `neighborStateMeas`), and Theorem 4 on `completeLaplacianCost` from an unstable
open-loop plant `A = 6 / 5` (Witness 2), all under standard Lean axioms.

## Main declarations

- Witness 1: `witnessErrA`, `witnessErrB`, `witnessErrQ`, `witnessErrR`, `witnessErrPe`,
  `witnessErrUpsilon`, `witnessErrX0`, `witnessErrPe_posDef`, `witnessErrPe_dare`,
  `witnessErrPe_unique`, `witnessErrLMI`, `witnessErr_nondegenerate`, `witnessErr_lemma1`,
  `witnessErr_theorem1_neighborErrorMeas`, `witnessErr_theorem1_lmi`,
  `witnessErr_theorem2_unique_posDef`, `witnessErr_theorem2_lmi`.
- Witness 2: `witnessStateA`, `witnessStateB`, `witnessStateQ`, `witnessStateR`, `witnessStateP`,
  `witnessStateL`, `witnessStateX0`, `not_isSchurStable_witnessStateA`, `witnessStateP_posDef`,
  `witnessStateP_dare`, `witnessStateP_unique`, `witnessStateLMI`,
  `witnessState_tildeA_c_isSchurStable`, `witnessState_nondegenerate`,
  `witnessState_lemma2_completeLaplacian`, `witnessState_theorem3_completeLaplacian`,
  `witnessState_theorem4_completeLaplacian`.

## Source correspondence

- `Optimal-Consensus0922.tex` (`arXiv:2309.12577`v1): Section 2.2 Lemma 1, Section 3.1 Theorem 1,
  LMIs (22)–(23), Theorem 2, Section 3.3 Lemma 2, Theorem 3, and Theorem 4.
-/

public section

open Filter Matrix
open scoped Matrix Topology

namespace Papers.arxiv_2309_12577

/-! ### Private shared algebraic and LMI helpers -/

section PrivateHelpers

private def completeDigraph2ErrorEquiv : Fin 2 ≃ ErrorEdge completeDigraph2 where
  toFun | 0 => ⟨(0, 1), by decide⟩ | 1 => ⟨(1, 0), by decide⟩
  invFun e := if e.1.1 = 0 then 0 else 1
  left_inv k := by fin_cases k <;> rfl
  right_inv e := by rcases e with ⟨⟨a, b⟩, hab⟩; fin_cases a <;> fin_cases b <;> simp at hab ⊢

private lemma sum_errorEdge_completeDigraph2 {α : Type*} [AddCommMonoid α]
    (f : ErrorEdge completeDigraph2 → α) :
    (∑ e : ErrorEdge completeDigraph2, f e) = f ⟨(0, 1), by decide⟩ + f ⟨(1, 0), by decide⟩ :=
  (Fintype.sum_equiv completeDigraph2ErrorEquiv _ _ fun _ ↦ rfl).symm.trans (Fin.sum_univ_two _)

private lemma completeDigraph2_errorEdge_cases (e : ErrorEdge completeDigraph2) :
    e = ⟨(0, 1), by decide⟩ ∨ e = ⟨(1, 0), by decide⟩ := by
  rcases e with ⟨⟨a, b⟩, hab⟩; fin_cases a <;> fin_cases b <;> simp at hab ⊢

private lemma r_diag_fin2_smul (c : ℝ) :
    rDiag (fun _ : Fin 2 ↦ c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = c • 1 := by
  ext ⟨i, α⟩ ⟨j, β⟩; fin_cases α; fin_cases β
  by_cases hij : i = j <;> simp [R_diag_apply, Matrix.blockDiagonal'_apply, hij]

private lemma inv_symm2x2_sigma {a b p q : ℝ} (hp : a * p + b * q = 1) (hq : a * q + b * p = 0) :
    (Matrix.of fun (r c : Σ _ : Fin 2, Fin 1) ↦ if r.1 = c.1 then a else b)⁻¹ =
      Matrix.of fun (r c : Σ _ : Fin 2, Fin 1) ↦ if r.1 = c.1 then p else q := by
  refine Matrix.inv_eq_right_inv ?_; ext ⟨i, α⟩ ⟨j, β⟩; fin_cases α; fin_cases β
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_two] <;> linarith

private lemma quad2_pos {a b u v : ℝ} (h1 : 0 < a + b) (h2 : 0 < a - b) (huv : u ≠ 0 ∨ v ≠ 0) :
    0 < ((a + b) / 2) * (u + v) ^ 2 + ((a - b) / 2) * (u - v) ^ 2 := by
  by_cases h0 : u + v = 0
  · nlinarith [sq_nonneg (u + v), sq_pos_iff.mpr (show u - v ≠ 0 from fun h ↦
      huv.elim (fun hu ↦ hu (by linarith)) (fun hv ↦ hv (by linarith)))]
  · nlinarith [sq_pos_iff.mpr h0, sq_nonneg (u - v)]

private lemma posDef_symm2x2_fin2 {a b : ℝ} (hab1 : 0 < a + b) (hab2 : 0 < a - b) :
    (Matrix.of fun r c : Fin 2 × Fin 1 ↦ if r.1 = c.1 then a else b).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr <| by
    ext ⟨i, α⟩ ⟨j, β⟩; fin_cases i <;> fin_cases j <;> simp [eq_comm]) fun x hx ↦ ?_
  rw [star_trivial, show x ⬝ᵥ ((Matrix.of fun r c : Fin 2 × Fin 1 ↦
      if r.1 = c.1 then a else b) *ᵥ x) = ((a + b) / 2) * (x (0, 0) + x (1, 0)) ^ 2 +
      ((a - b) / 2) * (x (0, 0) - x (1, 0)) ^ 2 from by
    simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two]; ring]
  exact quad2_pos hab1 hab2 (by
    by_contra h; push Not at h; apply hx
    ext ⟨i, α⟩; fin_cases α; fin_cases i <;> simp [h.1, h.2])

private lemma posDef_symm2x2_errorEdge {a b : ℝ} (hab1 : 0 < a + b) (hab2 : 0 < a - b) :
    (Matrix.of fun r c : ErrorEdge completeDigraph2 × Fin 1 ↦
      if r = c then a else b).PosDef := by
  let e₀ : ErrorEdge completeDigraph2 := ⟨(0, 1), by decide⟩
  let e₁ : ErrorEdge completeDigraph2 := ⟨(1, 0), by decide⟩
  have he01 : e₀ ≠ e₁ := by decide
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr <| by
    ext ⟨r, α⟩ ⟨c, β⟩; rcases completeDigraph2_errorEdge_cases r with rfl | rfl <;>
      rcases completeDigraph2_errorEdge_cases c with rfl | rfl <;>
      fin_cases α <;> fin_cases β <;> simp [eq_comm]) fun x hx ↦ ?_
  rw [star_trivial, show x ⬝ᵥ ((Matrix.of fun r c : ErrorEdge completeDigraph2 × Fin 1 ↦
      if r = c then a else b) *ᵥ x) = ((a + b) / 2) * (x (e₀, 0) + x (e₁, 0)) ^ 2 +
      ((a - b) / 2) * (x (e₀, 0) - x (e₁, 0)) ^ 2 from by
    simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, sum_errorEdge_completeDigraph2,
      e₀, e₁, he01, he01.symm]; ring]
  exact quad2_pos hab1 hab2 (by
    by_contra h; push Not at h; apply hx; ext ⟨e, α⟩; fin_cases α
    rcases completeDigraph2_errorEdge_cases e with rfl | rfl <;> simp [e₀, e₁, h.1, h.2])

private lemma posSemidef_neg_observerGainLMI_of_frobenius_sq_le {ι : Type*} [Fintype ι]
    [DecidableEq ι] {M : Matrix ι ι ℝ} {ρ : ℝ} (hfrob : (∑ r : ι, ∑ c : ι, (M r c) ^ 2) ≤ ρ) :
    (-observerGainLMI M ρ).PosSemidef := by
  rw [posSemidef_neg_observerGainLMI_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr <| by
    simp [Matrix.IsSymm]) fun x ↦ ?_
  have hcs : (M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ (∑ r : ι, ∑ c : ι, (M r c) ^ 2) * (x ⬝ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec]; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    simpa only [sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun c ↦ M r c) x
  have hle : (M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ ρ * (x ⬝ᵥ x) := hcs.trans
    (mul_le_mul_of_nonneg_right hfrob
      (by simpa only [star_trivial] using dotProduct_self_star_nonneg x))
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul,
    show x ⬝ᵥ ((Mᵀ * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (M *ᵥ x) from by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]]
  linarith

private lemma neighborStateMeas_completeDigraph2_transpose_mul_self (i : Fin 2) :
    (neighborStateMeas (n := Fin 1) completeDigraph2 i)ᵀ *
      neighborStateMeas (n := Fin 1) completeDigraph2 i = 1 := by
  have hmeas (r : { j : Fin 2 // j = i ∨ completeDigraph2.Adj j i } × Fin 1)
      (c : Fin 2 × Fin 1) : neighborStateMeas (n := Fin 1) completeDigraph2 i r c =
        if r.1.1 = c.1 ∧ r.2 = c.2 then 1 else 0 := by
    have hv := neighborStateMeas_mulVec_apply (n := Fin 1) completeDigraph2 i
      (fun p ↦ if p = c then (1 : ℝ) else 0) r.1 r.2
    simp only [Matrix.mulVec, dotProduct, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hv; simpa [Prod.ext_iff] using hv
  ext ⟨j₁, α₁⟩ ⟨j₂, α₂⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Prod.mk.injEq, hmeas]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem
      ⟨j₁, if h : j₁ = i then Or.inl h else Or.inr ((completeDigraph2_adj j₁ i).mpr h)⟩
      (Finset.mem_univ _),
    Finset.sum_eq_single_of_mem α₁ (Finset.mem_univ _)]
  · by_cases h12 : j₁ = j₂ <;> by_cases ha : α₁ = α₂ <;> simp [h12, ha]
  · intro α _ hα; simp [hα]
  · intro ⟨j, _⟩ _ hne; exact Finset.sum_eq_zero fun α _ ↦ by
      fin_cases α; fin_cases α₁; fin_cases j <;> fin_cases j₁ <;> simp_all [Subtype.ext_iff]

end PrivateHelpers

/-! ### Witness 1: Relative-error LQR, Lemma 1, Theorem 1, and Theorem 2 -/

section Witness1ErrorLQR

/-- Scalar open-loop state matrix `A = 1 / 2` for Witness 1. -/
@[nolint defsWithUnderscore]
noncomputable def witnessErrA : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
theorem witnessErrA_def : witnessErrA = (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by rfl
@[simp] lemma witnessErrA_apply (r c : Fin 1) : witnessErrA r c = (1 / 2 : ℝ) := by
  fin_cases r; fin_cases c; simp [witnessErrA]

/-- Scalar input matrices `B_i = 1` for both agents in Witness 1. -/
@[nolint defsWithUnderscore]
def witnessErrB : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
theorem witnessErrB_def : witnessErrB = fun _ : Fin 2 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) := by rfl
@[simp] lemma witnessErrB_apply (i : Fin 2) : witnessErrB i = 1 := by rfl

/-- Positive definite state-error penalty `Q = 7 / 8` for Witness 1. -/
@[nolint defsWithUnderscore]
noncomputable def witnessErrQ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (7 / 8 : ℝ)
theorem witnessErrQ_def : witnessErrQ = Matrix.of fun _ _ ↦ (7 / 8 : ℝ) := by rfl
@[simp] lemma witnessErrQ_apply (r c : Fin 1) : witnessErrQ r c = (7 / 8 : ℝ) := by rfl

/-- Scalar control penalties `R_i = 4` for both agents in Witness 1. -/
@[nolint defsWithUnderscore]
def witnessErrR : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ (4 : ℝ) • 1
theorem witnessErrR_def :
    witnessErrR = fun _ : Fin 2 ↦ (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by rfl
@[simp] lemma witnessErrR_apply (i : Fin 2) : witnessErrR i = (4 : ℝ) • 1 := by rfl

/-- Explicit rational error-DARE solution `P_e` with diagonal `13 / 12` and off-diagonal `1 / 12`.
-/
@[nolint defsWithUnderscore]
noncomputable def witnessErrPe :
    Matrix (ErrorEdge completeDigraph2 × Fin 1) (ErrorEdge completeDigraph2 × Fin 1) ℝ :=
  Matrix.of fun r c ↦ if r = c then (13 / 12 : ℝ) else (1 / 12 : ℝ)
theorem witnessErrPe_def : witnessErrPe =
    Matrix.of fun r c : ErrorEdge completeDigraph2 × Fin 1 ↦
      if r = c then (13 / 12 : ℝ) else (1 / 12 : ℝ) := by rfl
@[simp] lemma witnessErrPe_apply (r c : ErrorEdge completeDigraph2 × Fin 1) :
    witnessErrPe r c = if r = c then (13 / 12 : ℝ) else (1 / 12 : ℝ) := by rfl

/-- Distributed observer gains `Upsilon_i` canceling agent `i`'s measured neighbor error column in
`tildeAEc` for Witness 1. -/
@[nolint defsWithUnderscore]
noncomputable def witnessErrUpsilon (i : Fin 2) : Matrix (ErrorEdge completeDigraph2 × Fin 1)
    ({ j : Fin 2 // completeDigraph2.Adj j i } × Fin 1) ℝ :=
  let Ke := centralizedErrorGain completeDigraph2 witnessErrA witnessErrB witnessErrR witnessErrPe
  Matrix.of fun r (c : { j : Fin 2 // completeDigraph2.Adj j i } × Fin 1) ↦
    (tildeAErr completeDigraph2 witnessErrA + barB completeDigraph2 witnessErrB * Ke -
      barBAgent completeDigraph2 witnessErrB i * errFeedbackBlock Ke i) r
      (⟨(i, c.1.1), c.1.2⟩, c.2)
theorem witnessErrUpsilon_def (i : Fin 2) : witnessErrUpsilon i =
    let Ke := centralizedErrorGain completeDigraph2 witnessErrA witnessErrB witnessErrR witnessErrPe
    Matrix.of fun r (c : { j : Fin 2 // completeDigraph2.Adj j i } × Fin 1) ↦
      (tildeAErr completeDigraph2 witnessErrA + barB completeDigraph2 witnessErrB * Ke -
        barBAgent completeDigraph2 witnessErrB i * errFeedbackBlock Ke i) r
        (⟨(i, c.1.1), c.1.2⟩, c.2) := by rfl
@[simp] lemma witnessErrUpsilon_apply (i : Fin 2) (r : ErrorEdge completeDigraph2 × Fin 1)
    (c : { j : Fin 2 // completeDigraph2.Adj j i } × Fin 1) : witnessErrUpsilon i r c =
    let Ke := centralizedErrorGain completeDigraph2 witnessErrA witnessErrB witnessErrR witnessErrPe
    (tildeAErr completeDigraph2 witnessErrA + barB completeDigraph2 witnessErrB * Ke -
      barBAgent completeDigraph2 witnessErrB i * errFeedbackBlock Ke i) r
      (⟨(i, c.1.1), c.1.2⟩, c.2) := by rfl

/-- Non-degenerate initial state `x₀(0) = 1`, `x₀(1) = -1` for Witness 1. -/
@[nolint defsWithUnderscore]
def witnessErrX0 : Fin 2 → Fin 1 → ℝ := fun i _ ↦ if i = 0 then 1 else -1
theorem witnessErrX0_def :
    witnessErrX0 = fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then (1 : ℝ) else -1 := by rfl
@[simp] lemma witnessErrX0_apply (i : Fin 2) (α : Fin 1) :
    witnessErrX0 i α = if i = 0 then 1 else -1 := by rfl

/-- Positive definiteness of `witnessErrQ`. -/
theorem witnessErrQ_posDef : witnessErrQ.PosDef := by
  rw [show witnessErrQ = (7 / 8 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) from by
    ext α β; fin_cases α; fin_cases β; simp]
  exact Matrix.PosDef.one.smul (by norm_num)

/-- Positive definiteness of `witnessErrR i` for every agent `i`. -/
theorem witnessErrR_posDef (i : Fin 2) : (witnessErrR i).PosDef := by
  rw [witnessErrR_apply]; exact Matrix.PosDef.one.smul (by norm_num)

/-- Positive definiteness of `witnessErrPe`. -/
theorem witnessErrPe_posDef : witnessErrPe.PosDef :=
  witnessErrPe_def ▸ posDef_symm2x2_errorEdge (by norm_num) (by norm_num)

private lemma witnessErr_HinvBtPA :
    ((barB completeDigraph2 witnessErrB)ᵀ * witnessErrPe *
        tildeAErr completeDigraph2 witnessErrA =
      Matrix.of fun (r : Σ _ : Fin 2, Fin 1) (c : ErrorEdge completeDigraph2 × Fin 1) ↦
        if c.1.1.1 = r.1 then (1 / 2 : ℝ) else (-1 / 2 : ℝ)) ∧
    ((Matrix.lqrControlHessian (barB completeDigraph2 witnessErrB) (rDiag witnessErrR)
        witnessErrPe)⁻¹ *
      ((barB completeDigraph2 witnessErrB)ᵀ * witnessErrPe *
        tildeAErr completeDigraph2 witnessErrA) =
      Matrix.of fun (r : Σ _ : Fin 2, Fin 1) (c : ErrorEdge completeDigraph2 × Fin 1) ↦
        if c.1.1.1 = r.1 then (1 / 16 : ℝ) else (-1 / 16 : ℝ)) := by
  have hHinv : (Matrix.lqrControlHessian (barB completeDigraph2 witnessErrB)
      (rDiag witnessErrR) witnessErrPe)⁻¹ =
      Matrix.of fun (r c : Σ _ : Fin 2, Fin 1) ↦
        if r.1 = c.1 then (3 / 16 : ℝ) else 1 / 16 := by
    rw [show Matrix.lqrControlHessian (barB completeDigraph2 witnessErrB) (rDiag witnessErrR)
        witnessErrPe = Matrix.of fun (r c : Σ _ : Fin 2, Fin 1) ↦
        if r.1 = c.1 then (6 : ℝ) else -2 from by
      rw [Matrix.lqrControlHessian_def, show rDiag witnessErrR = (4 : ℝ) • 1 from by
        rw [witnessErrR_def]; exact r_diag_fin2_smul 4]
      ext ⟨i, α⟩ ⟨j, β⟩; fin_cases α; fin_cases β; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fintype.sum_prod_type, sum_errorEdge_completeDigraph2] <;> norm_num]
    exact inv_symm2x2_sigma (by norm_num) (by norm_num)
  have hBtPA : (barB completeDigraph2 witnessErrB)ᵀ * witnessErrPe *
      tildeAErr completeDigraph2 witnessErrA =
      Matrix.of fun (r : Σ _ : Fin 2, Fin 1) (c : ErrorEdge completeDigraph2 × Fin 1) ↦
        if c.1.1.1 = r.1 then (1 / 2 : ℝ) else (-1 / 2 : ℝ) := by
    ext ⟨i, β⟩ ⟨e, α⟩; fin_cases β; fin_cases α
    rcases completeDigraph2_errorEdge_cases e with rfl | rfl <;> fin_cases i <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, sum_errorEdge_completeDigraph2,
        tildeA_err_def] <;> norm_num
  refine ⟨hBtPA, ?_⟩
  rw [hHinv, hBtPA]; ext ⟨i, β⟩ ⟨e, α⟩; fin_cases β; fin_cases α
  rcases completeDigraph2_errorEdge_cases e with rfl | rfl <;> fin_cases i <;>
    simp [Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_two] <;> norm_num

private lemma witnessErrKe_apply (i : Fin 2) (β : Fin 1) (e : ErrorEdge completeDigraph2)
    (α : Fin 1) :
    centralizedErrorGain completeDigraph2 witnessErrA witnessErrB witnessErrR witnessErrPe
      ⟨i, β⟩ (e, α) = if i = e.1.1 then (-1 / 16 : ℝ) else (1 / 16 : ℝ) := by
  fin_cases β; fin_cases α
  rw [centralizedErrorGain_def, dareFeedbackGain_def, Matrix.lqrGain_def, witnessErr_HinvBtPA.2]
  rcases completeDigraph2_errorEdge_cases e with rfl | rfl <;> fin_cases i <;> simp <;> norm_num

/-- `witnessErrPe` solves the discrete-time algebraic Riccati equation for Witness 1. -/
theorem witnessErrPe_dare :
    Matrix.riccatiStep (tildeAErr completeDigraph2 witnessErrA) (barB completeDigraph2 witnessErrB)
      (tildeQErr completeDigraph2 witnessErrQ) (rDiag witnessErrR) witnessErrPe =
      witnessErrPe := by
  obtain ⟨hBtPA, hHinvBtPA⟩ := witnessErr_HinvBtPA
  have hPesymm : witnessErrPe.IsSymm := by
    ext ⟨e₁, α⟩ ⟨e₂, β⟩; fin_cases α; fin_cases β
    rcases completeDigraph2_errorEdge_cases e₁ with rfl | rfl <;>
      rcases completeDigraph2_errorEdge_cases e₂ with rfl | rfl <;> simp [eq_comm]
  have hgain : (tildeAErr completeDigraph2 witnessErrA)ᵀ * witnessErrPe *
      barB completeDigraph2 witnessErrB * ((Matrix.lqrControlHessian
        (barB completeDigraph2 witnessErrB) (rDiag witnessErrR) witnessErrPe)⁻¹ *
        ((barB completeDigraph2 witnessErrB)ᵀ * witnessErrPe *
          tildeAErr completeDigraph2 witnessErrA)) =
      Matrix.of fun r c : ErrorEdge completeDigraph2 × Fin 1 ↦
        if r = c then (1 / 16 : ℝ) else (-1 / 16 : ℝ) := by
    rw [show (tildeAErr completeDigraph2 witnessErrA)ᵀ * witnessErrPe *
        barB completeDigraph2 witnessErrB = ((barB completeDigraph2 witnessErrB)ᵀ * witnessErrPe *
          tildeAErr completeDigraph2 witnessErrA)ᵀ from by
      simp [Matrix.transpose_mul, hPesymm.eq, Matrix.mul_assoc], hHinvBtPA, hBtPA]
    ext ⟨e₁, α⟩ ⟨e₂, β⟩; fin_cases α; fin_cases β
    rcases completeDigraph2_errorEdge_cases e₁ with rfl | rfl <;>
      rcases completeDigraph2_errorEdge_cases e₂ with rfl | rfl <;>
      simp [Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_two] <;> norm_num
  have hAtPA : (tildeAErr completeDigraph2 witnessErrA)ᵀ * witnessErrPe *
      tildeAErr completeDigraph2 witnessErrA =
      Matrix.of fun r c : ErrorEdge completeDigraph2 × Fin 1 ↦
        if r = c then (13 / 48 : ℝ) else (1 / 48 : ℝ) := by
    ext ⟨e₁, α⟩ ⟨e₂, β⟩; fin_cases α; fin_cases β
    rcases completeDigraph2_errorEdge_cases e₁ with rfl | rfl <;>
      rcases completeDigraph2_errorEdge_cases e₂ with rfl | rfl <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, sum_errorEdge_completeDigraph2,
        tildeA_err_def] <;> norm_num
  rw [Matrix.riccatiStep_def, Matrix.mul_assoc ((tildeAErr completeDigraph2 witnessErrA)ᵀ *
      witnessErrPe * barB completeDigraph2 witnessErrB) _ _, hgain, hAtPA]
  ext ⟨e₁, α⟩ ⟨e₂, β⟩; fin_cases α; fin_cases β
  rcases completeDigraph2_errorEdge_cases e₁ with rfl | rfl <;>
    rcases completeDigraph2_errorEdge_cases e₂ with rfl | rfl <;>
    simp [tildeQ_err_def] <;> norm_num

/-- `witnessErrPe` is a stabilizing DARE solution for Witness 1. -/
theorem witnessErr_isStabilizingDARE :
    Matrix.IsStabilizingDARE (tildeAErr completeDigraph2 witnessErrA)
      (barB completeDigraph2 witnessErrB) (tildeQErr completeDigraph2 witnessErrQ)
      (rDiag witnessErrR) witnessErrPe :=
  isStabilizingDARE_of_posDef_of_posDef_Q (posDef_tildeQ_err completeDigraph2 witnessErrQ_posDef)
    (posDef_R_diag witnessErrR_posDef) witnessErrPe_posDef witnessErrPe_dare

/-- Uniqueness of `witnessErrPe` among positive definite DARE solutions for Witness 1. -/
theorem witnessErrPe_unique
    (P' : Matrix (ErrorEdge completeDigraph2 × Fin 1) (ErrorEdge completeDigraph2 × Fin 1) ℝ)
    (hP' : P'.PosDef) (hdare : Matrix.riccatiStep (tildeAErr completeDigraph2 witnessErrA)
      (barB completeDigraph2 witnessErrB) (tildeQErr completeDigraph2 witnessErrQ)
      (rDiag witnessErrR) P' = P') : P' = witnessErrPe :=
  Matrix.eq_of_isStabilizingDARE (posSemidef_tildeQ_err completeDigraph2
      witnessErrQ_posDef.posSemidef) (posDef_R_diag witnessErrR_posDef)
    (isStabilizingDARE_of_posDef_of_posDef_Q (posDef_tildeQ_err completeDigraph2 witnessErrQ_posDef)
      (posDef_R_diag witnessErrR_posDef) hP' hdare)
    witnessErr_isStabilizingDARE

/-- Observer-gain LMI feasibility `(-observerGainLMI Aec (1 / 2)).PosSemidef` for Witness 1,
proved from the Frobenius sum of squares `(3 + 51 + 51 + 3) / 256 = 27 / 64 ≤ 1 / 2`. -/
theorem witnessErrLMI :
    let Ke := centralizedErrorGain completeDigraph2 witnessErrA witnessErrB witnessErrR witnessErrPe
    (-observerGainLMI (tildeAEc completeDigraph2 witnessErrA witnessErrB Ke
      (neighborErrorMeas completeDigraph2) witnessErrUpsilon) (1 / 2 : ℝ)).PosSemidef := by
  intro Ke
  let Aec := tildeAEc completeDigraph2 witnessErrA witnessErrB Ke
    (neighborErrorMeas completeDigraph2) witnessErrUpsilon
  have hM : ∀ (i : Fin 2) (e₁ e₂ : ErrorEdge completeDigraph2) (α β : Fin 1),
      (tildeAErr completeDigraph2 witnessErrA + barB completeDigraph2 witnessErrB * Ke -
        barBAgent completeDigraph2 witnessErrB i * errFeedbackBlock Ke i) (e₁, α) (e₂, β) =
      if e₁ = e₂ then (7 / 16 : ℝ) else (1 / 16 : ℝ) := by
    intro i e₁ e₂ α β; fin_cases α; fin_cases β; dsimp only [Ke]
    rcases completeDigraph2_errorEdge_cases e₁ with rfl | rfl <;>
      rcases completeDigraph2_errorEdge_cases e₂ with rfl | rfl <;> fin_cases i <;>
      simp [Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_two, tildeA_err_def,
        witnessErrKe_apply] <;> norm_num
  have hAec_entry : ∀ (i j : Fin 2) (e₁ e₂ : ErrorEdge completeDigraph2) (α β : Fin 1),
      Aec (i, (e₁, α)) (j, (e₂, β)) = if i = j then
        if e₂.1.1 = i then 0 else if e₁ = e₂ then (7 / 16 : ℝ) else (1 / 16 : ℝ)
      else if e₁ = e₂ then (1 / 16 : ℝ) else (-1 / 16 : ℝ) := by
    intro i j e₁ e₂ α β; fin_cases α; fin_cases β; dsimp only [Aec]; rw [tildeA_ec_apply]
    by_cases hij : i = j
    · subst hij
      have hmeas (r : { j : Fin 2 // completeDigraph2.Adj j i } × Fin 1)
          (c : ErrorEdge completeDigraph2 × Fin 1) :
          neighborErrorMeas completeDigraph2 i r c =
            if c = (⟨(i, r.1.1), r.1.2⟩, r.2) then 1 else 0 := by
        have hv := neighborErrorMeas_mulVec_apply completeDigraph2 i
          (fun p ↦ if p = c then (1 : ℝ) else 0) r.1 r.2
        simp only [Matrix.mulVec, dotProduct, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte] at hv; simpa [eq_comm] using hv
      simp only [↓reduceIte, Fin.zero_eta]
      rw [Matrix.sub_apply, hM i e₁ e₂ 0 0, Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_one, witnessErrUpsilon_apply, hmeas]; dsimp only [Ke] at hM
      simp_rw [hM i e₁ _ 0 0]
      rcases completeDigraph2_errorEdge_cases e₁ with rfl | rfl <;>
        rcases completeDigraph2_errorEdge_cases e₂ with rfl | rfl <;> fin_cases i <;>
        first
        | (simp; done)
        | ((first
            | rw [Finset.sum_eq_single_of_mem ⟨1, by decide⟩ (Finset.mem_univ _)]
            | rw [Finset.sum_eq_single_of_mem ⟨0, by decide⟩ (Finset.mem_univ _)]) <;>
           [simp; (rintro ⟨y, hy⟩ _ hne; fin_cases y <;>
             simp_all [Subtype.ext_iff, completeDigraph2_adj])])
    · simp only [hij, ↓reduceIte, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_one]
      dsimp only [Ke]
      rcases completeDigraph2_errorEdge_cases e₁ with rfl | rfl <;>
        rcases completeDigraph2_errorEdge_cases e₂ with rfl | rfl <;> fin_cases j <;>
        simp [witnessErrKe_apply] <;> norm_num
  refine posSemidef_neg_observerGainLMI_of_frobenius_sq_le ?_
  change (∑ r : Fin 2 × (ErrorEdge completeDigraph2 × Fin 1),
      ∑ c : Fin 2 × (ErrorEdge completeDigraph2 × Fin 1), (Aec r c) ^ 2) ≤ (1 / 2 : ℝ)
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one,
    sum_errorEdge_completeDigraph2, hAec_entry]
  norm_num

/-- Non-degeneracy of the initial error on `witnessErrX0`: `errorVector ≠ 0` and optimal cost `8`.
-/
theorem witnessErr_nondegenerate :
    errorVector completeDigraph2 witnessErrX0 ≠ 0 ∧
      errorVector completeDigraph2 witnessErrX0 ⬝ᵥ
        (witnessErrPe *ᵥ errorVector completeDigraph2 witnessErrX0) = 8 := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have h := congrFun h0 (⟨(0, 1), by decide⟩, 0); simp at h
  · simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, sum_errorEdge_completeDigraph2]
    norm_num

/-- Simultaneous instantiation of Lemma 1 on Witness 1. -/
theorem witnessErr_lemma1 :
    let Ke := centralizedErrorGain completeDigraph2 witnessErrA witnessErrB witnessErrR witnessErrPe
    let K_vec : (Fin 2 → Fin 1 → ℝ) → Fin 2 → Fin 1 → ℝ :=
      fun x ↦ unstackInput (Ke *ᵥ errorVector completeDigraph2 x)
    Matrix.IsStabilizingDARE (tildeAErr completeDigraph2 witnessErrA)
        (barB completeDigraph2 witnessErrB) (tildeQErr completeDigraph2 witnessErrQ)
        (rDiag witnessErrR) witnessErrPe ∧
      (tildeAErr completeDigraph2 witnessErrA +
        barB completeDigraph2 witnessErrB * Ke).IsSchurStable ∧
      consensusCost completeDigraph2 witnessErrQ witnessErrR
          (closedLoopAgentTrajectory witnessErrA witnessErrB K_vec witnessErrX0)
          (fun k ↦ K_vec (closedLoopAgentTrajectory witnessErrA witnessErrB K_vec witnessErrX0 k))
          0 = 8 ∧
      AchievesConsensus
        (closedLoopAgentTrajectory witnessErrA witnessErrB K_vec witnessErrX0) := by
  intro Ke K_vec
  have h1 := lemma1_centralizedErrorControl completeDigraph2 witnessErrA witnessErrB
    witnessErrQ_posDef.posSemidef witnessErrR_posDef witnessErrPe_posDef witnessErrPe_dare
    witnessErrPe_unique
  refine ⟨h1.1, h1.2.1, ?_, h1.2.2.2.1 isStronglyConnected_completeDigraph2 witnessErrX0⟩
  simpa [witnessErr_nondegenerate.2] using (h1.2.2.1 witnessErrX0 0).2

/-- Simultaneous instantiation of `theorem1_errorConsensus_neighborErrorMeas` on Witness 1. -/
theorem witnessErr_theorem1_neighborErrorMeas :
    let Ke := centralizedErrorGain completeDigraph2 witnessErrA witnessErrB witnessErrR witnessErrPe
    (barAEc completeDigraph2 witnessErrA witnessErrB Ke (neighborErrorMeas completeDigraph2)
      witnessErrUpsilon).IsSchurStable ∧
      (∀ x₀ eHat₀, AchievesConsensus (distributedErrorAgentTraj completeDigraph2 witnessErrA
        witnessErrB Ke (neighborErrorMeas completeDigraph2) witnessErrUpsilon x₀ eHat₀)) :=
  theorem1_errorConsensus_neighborErrorMeas completeDigraph2 isStronglyConnected_completeDigraph2
    witnessErrQ_posDef.posSemidef witnessErrR_posDef witnessErrPe_posDef witnessErrPe_dare
    witnessErrPe_unique rfl
    (isSchurStable_of_observerGainLMI (by norm_num : (1 / 2 : ℝ) < 1) witnessErrLMI)

/-- Instantiation of `theorem1_errorConsensus_of_observerGainLMI` and observer convergence on
`witnessErrX0` and `eHat₀ = 0`. -/
theorem witnessErr_theorem1_lmi :
    let Ke := centralizedErrorGain completeDigraph2 witnessErrA witnessErrB witnessErrR witnessErrPe
    (barAEc completeDigraph2 witnessErrA witnessErrB Ke (neighborErrorMeas completeDigraph2)
      witnessErrUpsilon).IsSchurStable ∧
      AchievesConsensus (distributedErrorAgentTraj completeDigraph2 witnessErrA witnessErrB Ke
        (neighborErrorMeas completeDigraph2) witnessErrUpsilon witnessErrX0 0) ∧
      ∀ i : Fin 2, Tendsto (fun k ↦ distributedErrorObsTraj completeDigraph2 witnessErrA witnessErrB
          Ke (neighborErrorMeas completeDigraph2) witnessErrUpsilon witnessErrX0 0 k i -
        errorVector completeDigraph2 (distributedErrorAgentTraj completeDigraph2 witnessErrA
          witnessErrB Ke (neighborErrorMeas completeDigraph2) witnessErrUpsilon witnessErrX0 0 k))
        atTop (𝓝 0) := by
  intro Ke
  have h1 := theorem1_errorConsensus_of_observerGainLMI completeDigraph2
    witnessErr_isStabilizingDARE rfl (by norm_num : (1 / 2 : ℝ) < 1) witnessErrLMI
  have hAec := isSchurStable_of_observerGainLMI (by norm_num : (1 / 2 : ℝ) < 1) witnessErrLMI
  exact ⟨h1.1, h1.2 isStronglyConnected_completeDigraph2 witnessErrX0 0,
    fun i ↦ (theorem1_errorObserver_tendsto completeDigraph2 hAec witnessErrX0 0 i).1⟩

/-- Instantiation of `theorem2_errorCostDifference_unique_posDef` on `witnessErrX0` and `0`. -/
theorem witnessErr_theorem2_unique_posDef :
    let Ke := centralizedErrorGain completeDigraph2 witnessErrA witnessErrB witnessErrR witnessErrPe
    let D := costDiffBlockErr completeDigraph2 witnessErrA witnessErrB witnessErrR Ke witnessErrPe
    let x := distributedErrorAgentTraj completeDigraph2 witnessErrA witnessErrB Ke
      (neighborErrorMeas completeDigraph2) witnessErrUpsilon witnessErrX0 0
    let ustar := fun k ↦ distributedErrorControl Ke (distributedErrorObsTraj completeDigraph2
      witnessErrA witnessErrB Ke (neighborErrorMeas completeDigraph2) witnessErrUpsilon
      witnessErrX0 0 k)
    let z := augErrorVec completeDigraph2 witnessErrA witnessErrB Ke
      (neighborErrorMeas completeDigraph2) witnessErrUpsilon witnessErrX0 0
    let ΔJ (s : ℕ) := consensusCost completeDigraph2 witnessErrQ witnessErrR x ustar s -
      errorVector completeDigraph2 (x s) ⬝ᵥ (witnessErrPe *ᵥ errorVector completeDigraph2 (x s))
    (∀ s : ℕ, consensusCost completeDigraph2 witnessErrQ witnessErrR x ustar s =
        errorVector completeDigraph2 (x s) ⬝ᵥ (witnessErrPe *ᵥ errorVector completeDigraph2 (x s)) +
          ∑' k, z (s + k) ⬝ᵥ (D *ᵥ z (s + k)) ∧ 0 ≤ ΔJ s) ∧
      Tendsto ΔJ atTop (𝓝 0) := by
  have h2 := theorem2_errorCostDifference_unique_posDef completeDigraph2
    witnessErrQ_posDef.posSemidef witnessErrR_posDef witnessErrPe_posDef witnessErrPe_dare
    witnessErrPe_unique
    (isSchurStable_of_observerGainLMI (by norm_num : (1 / 2 : ℝ) < 1) witnessErrLMI)
    witnessErrX0 0
  exact ⟨h2.2.1, h2.2.2.2⟩

/-- Instantiation of `theorem2_errorCostDifference_of_observerGainLMI` on `witnessErrX0` and `0`.
-/
theorem witnessErr_theorem2_lmi :
    let Ke := centralizedErrorGain completeDigraph2 witnessErrA witnessErrB witnessErrR witnessErrPe
    let K_vec : (Fin 2 → Fin 1 → ℝ) → Fin 2 → Fin 1 → ℝ :=
      fun y ↦ unstackInput (Ke *ᵥ errorVector completeDigraph2 y)
    let x := distributedErrorAgentTraj completeDigraph2 witnessErrA witnessErrB Ke
      (neighborErrorMeas completeDigraph2) witnessErrUpsilon witnessErrX0 0
    let ustar (k : ℕ) := distributedErrorControl Ke (distributedErrorObsTraj completeDigraph2
      witnessErrA witnessErrB Ke (neighborErrorMeas completeDigraph2) witnessErrUpsilon
      witnessErrX0 0 k)
    let z := augErrorVec completeDigraph2 witnessErrA witnessErrB Ke
      (neighborErrorMeas completeDigraph2) witnessErrUpsilon witnessErrX0 0
    let D := costDiffBlockErr completeDigraph2 witnessErrA witnessErrB witnessErrR Ke witnessErrPe
    (∀ s : ℕ, consensusCost completeDigraph2 witnessErrQ witnessErrR x ustar s -
        consensusCost completeDigraph2 witnessErrQ witnessErrR
          (closedLoopAgentTrajectory witnessErrA witnessErrB K_vec (x s))
          (fun k ↦ K_vec (closedLoopAgentTrajectory witnessErrA witnessErrB K_vec (x s) k)) 0 =
        ∑' k, z (s + k) ⬝ᵥ (D *ᵥ z (s + k)) ∧
      0 ≤ consensusCost completeDigraph2 witnessErrQ witnessErrR x ustar s -
        errorVector completeDigraph2 (x s) ⬝ᵥ
          (witnessErrPe *ᵥ errorVector completeDigraph2 (x s))) ∧
      Tendsto (fun s ↦ consensusCost completeDigraph2 witnessErrQ witnessErrR x ustar s -
        errorVector completeDigraph2 (x s) ⬝ᵥ
          (witnessErrPe *ᵥ errorVector completeDigraph2 (x s))) atTop (𝓝 0) := by
  have h2 := theorem2_errorCostDifference_of_observerGainLMI completeDigraph2
    witnessErrQ_posDef.posSemidef witnessErrR_posDef witnessErr_isStabilizingDARE
    (by norm_num : (1 / 2 : ℝ) < 1) witnessErrLMI witnessErrX0 0
  exact ⟨h2.2.1, h2.2.2.2⟩

end Witness1ErrorLQR

/-! ### Witness 2: Unstable plant state-feedback LQR, Lemma 2, Theorem 3, and Theorem 4 -/

section Witness2StateLQR

/-- Unstable scalar open-loop state matrix `A = 6 / 5` for Witness 2. -/
@[nolint defsWithUnderscore]
noncomputable def witnessStateA : Matrix (Fin 1) (Fin 1) ℝ := (6 / 5 : ℝ) • 1
theorem witnessStateA_def :
    witnessStateA = (6 / 5 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by rfl
@[simp] lemma witnessStateA_apply (r c : Fin 1) : witnessStateA r c = (6 / 5 : ℝ) := by
  fin_cases r; fin_cases c; simp [witnessStateA]

/-- Scalar input matrices `B_i = 1` for both agents in Witness 2. -/
@[nolint defsWithUnderscore]
def witnessStateB : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
theorem witnessStateB_def : witnessStateB = fun _ : Fin 2 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) := by rfl
@[simp] lemma witnessStateB_apply (i : Fin 2) : witnessStateB i = 1 := by rfl

/-- Scalar state weight `Q = 7 / 50` forming `completeLaplacianCost witnessStateQ` in Witness 2.
-/
@[nolint defsWithUnderscore]
noncomputable def witnessStateQ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (7 / 50 : ℝ)
theorem witnessStateQ_def : witnessStateQ = Matrix.of fun _ _ ↦ (7 / 50 : ℝ) := by rfl
@[simp] lemma witnessStateQ_apply (r c : Fin 1) : witnessStateQ r c = (7 / 50 : ℝ) := by rfl

/-- Unit scalar input weights `R_i = 1` for both agents in Witness 2. -/
@[nolint defsWithUnderscore]
def witnessStateR : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
theorem witnessStateR_def : witnessStateR = fun _ : Fin 2 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) := by rfl
@[simp] lemma witnessStateR_apply (i : Fin 2) : witnessStateR i = 1 := by rfl

/-- Exact rational solution `P` of the `completeLaplacianCost` DARE (`18 / 25` on diagonal,
`-7 / 25` off diagonal). -/
@[nolint defsWithUnderscore]
noncomputable def witnessStateP : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ :=
  Matrix.of fun r c ↦ if r.1 = c.1 then (18 / 25 : ℝ) else (-7 / 25 : ℝ)
theorem witnessStateP_def : witnessStateP =
    Matrix.of fun r c : Fin 2 × Fin 1 ↦ if r.1 = c.1 then (18 / 25 : ℝ) else (-7 / 25 : ℝ) := by
  rfl
@[simp] lemma witnessStateP_apply (r c : Fin 2 × Fin 1) :
    witnessStateP r c = if r.1 = c.1 then (18 / 25 : ℝ) else (-7 / 25 : ℝ) := by rfl

/-- Observer gain matrices `L_i = (\tilde{A} + \tilde{B} K - \tilde{B}_i K_i) C_iᵀ` making
`W_i = 0` for `C = neighborStateMeas completeDigraph2`. -/
@[nolint defsWithUnderscore]
noncomputable def witnessStateL (i : Fin 2) : Matrix (Fin 2 × Fin 1)
    ({ j : Fin 2 // j = i ∨ completeDigraph2.Adj j i } × Fin 1) ℝ :=
  let K := centralizedStateGain witnessStateA witnessStateB witnessStateR witnessStateP
  (tildeAState witnessStateA + tildeB witnessStateB * K -
    tildeBAgent witnessStateB i * errFeedbackBlock K i) * (neighborStateMeas completeDigraph2 i)ᵀ
theorem witnessStateL_def (i : Fin 2) : witnessStateL i =
    let K := centralizedStateGain witnessStateA witnessStateB witnessStateR witnessStateP
    (tildeAState witnessStateA + tildeB witnessStateB * K -
      tildeBAgent witnessStateB i * errFeedbackBlock K i) *
      (neighborStateMeas completeDigraph2 i)ᵀ := by rfl

/-- Nonzero initial state `x₀(0) = 1`, `x₀(1) = -1` for Witness 2. -/
@[nolint defsWithUnderscore]
def witnessStateX0 : Fin 2 → Fin 1 → ℝ := fun i _ ↦ if i = 0 then 1 else -1
theorem witnessStateX0_def :
    witnessStateX0 = fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then (1 : ℝ) else -1 := by rfl
@[simp] lemma witnessStateX0_apply (i : Fin 2) (α : Fin 1) :
    witnessStateX0 i α = if i = 0 then 1 else -1 := by rfl

/-- The open-loop dynamics `witnessStateA = 6 / 5` are strictly unstable. -/
theorem not_isSchurStable_witnessStateA : ¬ witnessStateA.IsSchurStable := by
  rw [Matrix.isSchurStable_fin_one_iff, witnessStateA_apply]; norm_num

/-- Positive definiteness of `witnessStateQ`. -/
theorem witnessStateQ_posDef : witnessStateQ.PosDef := by
  rw [show witnessStateQ = (7 / 50 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) from by
    ext α β; fin_cases α; fin_cases β; simp]
  exact Matrix.PosDef.one.smul (by norm_num)

/-- Positive semidefiniteness of `witnessStateQ`. -/
theorem witnessStateQ_posSemidef : witnessStateQ.PosSemidef := witnessStateQ_posDef.posSemidef

/-- Positive definiteness of `witnessStateR i` for every agent `i`. -/
theorem witnessStateR_posDef (i : Fin 2) : (witnessStateR i).PosDef := by
  rw [witnessStateR_apply]; exact Matrix.PosDef.one

/-- Positive definiteness of `witnessStateP`. -/
theorem witnessStateP_posDef : witnessStateP.PosDef :=
  witnessStateP_def ▸ posDef_symm2x2_fin2 (by norm_num) (by norm_num)

private lemma witnessState_Hinv :
    (Matrix.lqrControlHessian (tildeB witnessStateB) (rDiag witnessStateR) witnessStateP)⁻¹ =
      Matrix.of fun (r c : Σ _ : Fin 2, Fin 1) ↦
        if r.1 = c.1 then (43 / 72 : ℝ) else (7 / 72 : ℝ) := by
  rw [show Matrix.lqrControlHessian (tildeB witnessStateB) (rDiag witnessStateR) witnessStateP =
      Matrix.of fun (r c : Σ _ : Fin 2, Fin 1) ↦
        if r.1 = c.1 then (43 / 25 : ℝ) else (-7 / 25 : ℝ) from by
    rw [Matrix.lqrControlHessian_def, show rDiag witnessStateR = 1 from by
      simpa [witnessStateR_def] using r_diag_fin2_smul 1]
    ext ⟨i, α⟩ ⟨j, β⟩; fin_cases α; fin_cases β; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type] <;> norm_num]
  exact inv_symm2x2_sigma (by norm_num) (by norm_num)

private lemma witnessStateK_apply (i j : Fin 2) (β α : Fin 1) :
    centralizedStateGain witnessStateA witnessStateB witnessStateR witnessStateP ⟨i, β⟩ (j, α) =
      if i = j then (-29 / 60 : ℝ) else (7 / 60 : ℝ) := by
  fin_cases α; fin_cases β
  rw [centralizedStateGain_def, dareFeedbackGain_def, Matrix.lqrGain_def, witnessState_Hinv]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_prod_type, tildeA_state_def] <;> norm_num

/-- `witnessStateP` solves the `completeLaplacianCost` DARE for Witness 2. -/
theorem witnessStateP_dare :
    Matrix.riccatiStep (tildeAState witnessStateA) (tildeB witnessStateB)
      (completeLaplacianCost (V := Fin 2) witnessStateQ) (rDiag witnessStateR) witnessStateP =
      witnessStateP := by
  rw [Matrix.riccatiStep_def, witnessState_Hinv]
  ext ⟨i, α⟩ ⟨j, β⟩; fin_cases α; fin_cases β; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_prod_type, tildeA_state_def,
      completeLaplacianCost_apply] <;> norm_num

/-- Uniqueness of `witnessStateP` among positive definite solutions of the
`completeLaplacianCost` DARE for Witness 2. -/
theorem witnessStateP_unique (P' : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ) (hP' : P'.PosDef)
    (hdare : Matrix.riccatiStep (tildeAState witnessStateA) (tildeB witnessStateB)
      (completeLaplacianCost (V := Fin 2) witnessStateQ) (rDiag witnessStateR) P' = P') :
    P' = witnessStateP := by
  let A₂ := tildeAState (V := Fin 2) witnessStateA; let U := tildeB witnessStateB
  let Q_c := completeLaplacianCost (V := Fin 2) witnessStateQ; let R₂ := rDiag witnessStateR
  let S : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ := 1 + P'
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp
    (Matrix.PosDef.one.add_posSemidef hP'.posSemidef).isUnit
  have hS_mul : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_det
  have hS_mul' : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS_det
  have hUU : U * Uᵀ = 1 := by ext ⟨i, α⟩ ⟨j, β⟩; fin_cases α; fin_cases β; fin_cases i <;>
    fin_cases j <;> simp [U, Matrix.mul_apply, Fintype.sum_sigma]
  have hUtU : Uᵀ * U = 1 := by ext ⟨i, α⟩ ⟨j, β⟩; fin_cases α; fin_cases β; fin_cases i <;>
    fin_cases j <;> simp [U, Matrix.mul_apply, Fintype.sum_prod_type]
  have hA2 : A₂ = (6 / 5 : ℝ) • 1 := by
    ext ⟨i, α⟩ ⟨j, β⟩; fin_cases α; fin_cases β
    by_cases hij : i = j <;> simp [A₂, tildeA_state_def, hij]
  let H := Matrix.lqrControlHessian U R₂ P'
  have hUHinvUt : U * H⁻¹ * Uᵀ = S⁻¹ := by
    have hHinv : H⁻¹ = Uᵀ * S⁻¹ * U := Matrix.inv_eq_right_inv (by
      rw [show H = Uᵀ * S * U from by
        dsimp only [H]
        rw [Matrix.lqrControlHessian_def, show R₂ = 1 from by
          ext ⟨i, α⟩ ⟨j, β⟩; fin_cases α; fin_cases β; by_cases hij : i = j <;>
            simp [R₂, R_diag_apply, Matrix.blockDiagonal'_apply, Matrix.one_apply, hij], ← hUtU]
        simp only [S, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]]
      calc (Uᵀ * S * U) * (Uᵀ * S⁻¹ * U) = Uᵀ * (S * ((U * Uᵀ) * S⁻¹)) * U := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hUU, Matrix.one_mul, hS_mul, Matrix.mul_one, hUtU])
    calc U * H⁻¹ * Uᵀ = (U * Uᵀ) * S⁻¹ * (U * Uᵀ) := by rw [hHinv]; simp only [Matrix.mul_assoc]
      _ = S⁻¹ := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
  have hpoly : P' * (1 + P') = Q_c * (1 + P') + (36 / 25 : ℝ) • P' := by
    have hr := hdare.symm; rw [Matrix.riccatiStep_def] at hr
    change P' = Q_c + A₂ᵀ * P' * A₂ - A₂ᵀ * P' * U * H⁻¹ * (Uᵀ * P' * A₂) at hr
    rw [show A₂ᵀ * P' * A₂ = (36 / 25 : ℝ) • P' from by simp [hA2, smul_smul]; norm_num,
      show A₂ᵀ * P' * U * H⁻¹ * (Uᵀ * P' * A₂) = (36 / 25 : ℝ) • (P' * S⁻¹ * P') from by
        rw [show A₂ᵀ * P' * U * H⁻¹ * (Uᵀ * P' * A₂) =
            A₂ᵀ * P' * (U * H⁻¹ * Uᵀ) * P' * A₂ from by simp only [Matrix.mul_assoc],
          hUHinvUt, hA2]
        simp [smul_smul, Matrix.mul_assoc]; norm_num,
      add_sub_assoc, ← smul_sub, show P' - P' * S⁻¹ * P' = P' * S⁻¹ from by
        rw [show P' - P' * S⁻¹ * P' = P' * (1 - S⁻¹ * P') from by
            rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc],
          show S⁻¹ * P' = 1 - S⁻¹ from by
            rw [show P' = S - 1 from by dsimp [S]; abel, Matrix.mul_sub, hS_mul',
              Matrix.mul_one], sub_sub_cancel]] at hr
    simpa [Matrix.add_mul, smul_mul_assoc, Matrix.mul_assoc, hS_mul', S] using congrArg (· * S) hr
  set a := P' (0, 0) (0, 0); set b := P' (0, 0) (1, 0); set d := P' (1, 0) (1, 0)
  have hb' : P' (1, 0) (0, 0) = b := (congrFun (congrFun
    (Matrix.isHermitian_iff_isSymm.mp hP'.isHermitian).eq (1, 0)) (0, 0)).symm
  have he (i j : Fin 2) := congrFun (congrFun hpoly (i, 0)) (j, 0)
  have he00 := he 0 0; have he11 := he 1 1; have he01 := he 0 1; have he10 := he 1 0
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one, completeLaplacianCost_apply, Q_c,
    witnessStateQ_apply, Fin.isValue, ↓reduceIte, Prod.mk.injEq, one_ne_zero, and_true, hb',
    zero_add, Fintype.card_fin, Nat.cast_ofNat, zero_ne_one, neg_mul] at he00 he11 he01 he10
  have hda : d = a := by linarith
  have hpos : ∀ s : ℝ, s = 1 ∨ s = -1 → 0 < a + s * b := fun s hs ↦ by
    have hv := hP'.dotProduct_mulVec_pos
      (x := fun p : Fin 2 × Fin 1 ↦ if p.1 = 0 then (1 : ℝ) else s)
      (fun h ↦ by simpa using congrFun h (0, 0))
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_one, ↓reduceIte, one_ne_zero, hb'] at hv; rcases hs with rfl | rfl <;> linarith
  have hs_pos := hpos 1 (Or.inl rfl); have ht_pos := hpos (-1) (Or.inr rfl)
  have hs_val : a + b = 11 / 25 := sub_eq_zero.mp ((mul_eq_zero.mp (by nlinarith :
    (a + b) * (a + b - 11 / 25) = 0)).resolve_left (by linarith))
  have ht_val : a - b = 1 := sub_eq_zero.mp ((mul_eq_zero.mp (by nlinarith :
    (25 * (a - b) + 7) * (a - b - 1) = 0)).resolve_left (by linarith))
  obtain ⟨ha, hb, hd⟩ : a = 18 / 25 ∧ b = -7 / 25 ∧ d = 18 / 25 :=
    ⟨by linarith, by linarith, by linarith⟩
  ext ⟨i, α⟩ ⟨j, β⟩; fin_cases α; fin_cases β; fin_cases i <;> fin_cases j <;>
    simp only [witnessStateP_apply, ↓reduceIte]
  exacts [ha, hb, hb'.trans hb, hd]

/-- Observer-gain LMI feasibility `(-observerGainLMI (tildeAc ...) (1 / 2)).PosSemidef` for
Witness 2 via `2 * ((29 / 60)^2 + (7 / 60)^2) = 89 / 180 ≤ 1 / 2`. -/
theorem witnessStateLMI :
    let K := centralizedStateGain witnessStateA witnessStateB witnessStateR witnessStateP
    (-observerGainLMI (tildeAc witnessStateA witnessStateB K
      (neighborStateMeas completeDigraph2) witnessStateL) (1 / 2 : ℝ)).PosSemidef := by
  intro K
  let Ac := tildeAc witnessStateA witnessStateB K
    (neighborStateMeas completeDigraph2) witnessStateL
  have hAc_entry : ∀ i j k l : Fin 2, Ac (i, (k, (0 : Fin 1))) (j, (l, (0 : Fin 1))) =
      if i ≠ j ∧ k = j then (if l = j then (29 / 60 : ℝ) else (-7 / 60 : ℝ)) else 0 := by
    intro i j k l; dsimp only [Ac]; rw [tildeA_c_apply]
    by_cases hij : i = j
    · subst hij
      rw [show tildeAState witnessStateA + tildeB witnessStateB * K -
          tildeBAgent witnessStateB i * errFeedbackBlock K i -
          witnessStateL i * neighborStateMeas completeDigraph2 i = 0 from by
        rw [witnessStateL_def, Matrix.mul_assoc,
          neighborStateMeas_completeDigraph2_transpose_mul_self, Matrix.mul_one, sub_self]]; simp
    · simp only [hij, ↓reduceIte, ne_eq, not_false_eq_true, true_and, Matrix.neg_apply,
        Matrix.mul_apply, Fin.sum_univ_one]; dsimp only [K]
      fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [witnessStateK_apply] <;> norm_num
  refine posSemidef_neg_observerGainLMI_of_frobenius_sq_le ?_
  change (∑ r : Fin 2 × (Fin 2 × Fin 1),
      ∑ c : Fin 2 × (Fin 2 × Fin 1), (Ac r c) ^ 2) ≤ (1 / 2 : ℝ)
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one]
  have h01 := hAc_entry 0 1; have h10 := hAc_entry 1 0
  have h00 := hAc_entry 0 0; have h11 := hAc_entry 1 1
  simp only [ne_eq, not_true_eq_false, false_and] at h00 h11
  simp only [h00, h01, h10, h11, ↓reduceIte, ne_eq, zero_ne_one, one_ne_zero,
    not_false_eq_true, true_and]; norm_num

/-- Schur stability of `tildeAc` for Witness 2 deduced from `witnessStateLMI`. -/
theorem witnessState_tildeA_c_isSchurStable :
    (tildeAc witnessStateA witnessStateB (centralizedStateGain witnessStateA witnessStateB
      witnessStateR witnessStateP) (neighborStateMeas completeDigraph2)
      witnessStateL).IsSchurStable :=
  isSchurStable_of_observerGainLMI (by norm_num : (1 / 2 : ℝ) < 1) witnessStateLMI

/-- Non-degeneracy of `witnessStateX0`: `stackState witnessStateX0 ≠ 0` and optimal cost `2`. -/
theorem witnessState_nondegenerate :
    stackState witnessStateX0 ≠ 0 ∧
      stackState witnessStateX0 ⬝ᵥ (witnessStateP *ᵥ stackState witnessStateX0) = 2 := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have h := congrFun h0 (0, 0); simp at h
  · simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two]; norm_num

/-- Simultaneous instantiation of Lemma 2 on `completeLaplacianCost witnessStateQ` for Witness 2.
-/
theorem witnessState_lemma2_completeLaplacian :
    let K := centralizedStateGain witnessStateA witnessStateB witnessStateR witnessStateP
    let K_vec : (Fin 2 → Fin 1 → ℝ) → Fin 2 → Fin 1 → ℝ :=
      fun x ↦ unstackInput (K *ᵥ stackState x)
    Matrix.IsStabilizingDARE (tildeAState witnessStateA) (tildeB witnessStateB)
        (completeLaplacianCost (V := Fin 2) witnessStateQ) (rDiag witnessStateR) witnessStateP ∧
      (tildeAState witnessStateA + tildeB witnessStateB * K).IsSchurStable ∧
      stateCost (completeLaplacianCost (V := Fin 2) witnessStateQ) witnessStateR
          (closedLoopAgentTrajectory witnessStateA witnessStateB K_vec witnessStateX0)
          (fun k ↦ K_vec (closedLoopAgentTrajectory witnessStateA witnessStateB
            K_vec witnessStateX0 k)) 0 = 2 ∧
      AchievesConsensus
        (closedLoopAgentTrajectory witnessStateA witnessStateB K_vec witnessStateX0) := by
  intro K K_vec
  have h2 := lemma2_centralizedStateControl_completeLaplacian witnessStateA witnessStateB
    witnessStateQ_posSemidef witnessStateR_posDef witnessStateP_posDef witnessStateP_dare
    witnessStateP_unique
  refine ⟨h2.1, h2.2.1, ?_, h2.2.2.2 witnessStateX0⟩
  simpa [witnessState_nondegenerate.2] using h2.2.2.1 witnessStateX0 0

/-- Simultaneous instantiation of `theorem3_stateConsensus_completeLaplacian` and observer
convergence on `witnessStateX0` and `XHat₀ = 0`, establishing stabilization and consensus from
the unstable plant `witnessStateA = 6 / 5`. -/
theorem witnessState_theorem3_completeLaplacian :
    let K := centralizedStateGain witnessStateA witnessStateB witnessStateR witnessStateP
    let x := distributedStateAgentTraj witnessStateA witnessStateB K
      (neighborStateMeas completeDigraph2) witnessStateL witnessStateX0 0
    ¬ witnessStateA.IsSchurStable ∧
      (barAc witnessStateA witnessStateB K
        (neighborStateMeas completeDigraph2) witnessStateL).IsSchurStable ∧
      (∀ i : Fin 2, Tendsto (fun k ↦ x k i) atTop (𝓝 0)) ∧
      AchievesConsensus x ∧
      ∀ i : Fin 2, Tendsto (fun k ↦ distributedStateObsTraj witnessStateA witnessStateB K
        (neighborStateMeas completeDigraph2) witnessStateL witnessStateX0 0 k i - stackState (x k))
        atTop (𝓝 0) := by
  intro K x
  have h3 := theorem3_stateConsensus_completeLaplacian (A := witnessStateA) (B := witnessStateB)
    (C := neighborStateMeas completeDigraph2) (L := witnessStateL)
    witnessStateQ_posSemidef witnessStateR_posDef witnessStateP_posDef witnessStateP_dare
    witnessStateP_unique witnessState_tildeA_c_isSchurStable
  exact ⟨not_isSchurStable_witnessStateA, h3.1, h3.2.1 witnessStateX0 0,
    h3.2.2 witnessStateX0 0,
    fun i ↦ (theorem3_stateObserver_tendsto witnessState_tildeA_c_isSchurStable
      witnessStateX0 0 i).1⟩

/-- Instantiation of `theorem4_stateCostDifference_completeLaplacian` on `witnessStateX0` and
`XHat₀ = 0`, deducing explicit cost perturbation and asymptotic optimality. -/
theorem witnessState_theorem4_completeLaplacian :
    let Qc := completeLaplacianCost (V := Fin 2) witnessStateQ
    let K := centralizedStateGain witnessStateA witnessStateB witnessStateR witnessStateP
    let x := distributedStateAgentTraj witnessStateA witnessStateB K
      (neighborStateMeas completeDigraph2) witnessStateL witnessStateX0 0
    let ustar (k : ℕ) := distributedStateControl K (distributedStateObsTraj witnessStateA
      witnessStateB K (neighborStateMeas completeDigraph2) witnessStateL witnessStateX0 0 k)
    let z := augStateVec witnessStateA witnessStateB K
      (neighborStateMeas completeDigraph2) witnessStateL witnessStateX0 0
    let D := costDiffBlockState witnessStateA witnessStateB witnessStateR K witnessStateP
    (∀ s : ℕ, stateCost Qc witnessStateR x ustar s =
        stackState (x s) ⬝ᵥ (witnessStateP *ᵥ stackState (x s)) +
          ∑' k, z (s + k) ⬝ᵥ (D *ᵥ z (s + k)) ∧
      0 ≤ stateCost Qc witnessStateR x ustar s -
        stackState (x s) ⬝ᵥ (witnessStateP *ᵥ stackState (x s))) ∧
      Tendsto (fun s ↦ stateCost Qc witnessStateR x ustar s -
        stackState (x s) ⬝ᵥ (witnessStateP *ᵥ stackState (x s))) atTop (𝓝 0) := by
  have h4 := theorem4_stateCostDifference_completeLaplacian witnessStateA witnessStateB
    (neighborStateMeas completeDigraph2) witnessStateL witnessStateQ_posSemidef
    witnessStateR_posDef witnessStateP_posDef witnessStateP_dare witnessStateP_unique
    witnessState_tildeA_c_isSchurStable witnessStateX0 0
  exact ⟨fun s ↦ ⟨(h4.1 s).2.2.1, (h4.1 s).2.2.2.2⟩, h4.2.2.1⟩

end Witness2StateLQR

end Papers.arxiv_2309_12577
