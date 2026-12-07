module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nurbek Tastan, Stefanos Laskaridis, Martin
   Takac, Karthik Nandakumar, Samuel Horvath, "LoFT: Low-Rank Adaptation That Behaves Like Full
   Fine-Tuning", arXiv:2505.21289 (v1), https://arxiv.org/abs/2505.21289. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_21289.LoFTMuon
public import Papers.arxiv_2505_21289.MatrixFactorization

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Compiled-Source Discrepancies and Counterexamples (`arXiv:2505.21289v1`)

Formalizes concrete counterexamples on canonical matrix carriers (all proved under standard Lean
axioms) documenting six discrepancies in `arXiv:2505.21289v1` (`iclr2026_conference.tex`),
alongside pointers to the repaired statements proved in `MatrixFactorization`, `LoFTAdamW`, and
`LoFTMuon`:

1. **Appendix B, Lemma 1 (omitted `rank A ≤ r` assumption)**: without `rank A ≤ r` (so that
   `A = Ũ_r Σ_r Ṽ_rᵀ`), the residual identity `W₀ - A = Ũ_r (X₀ Y₀ᵀ - Σ_r) Ṽ_rᵀ` fails for the
   leading rank-`1` slice of `A = I₂`, and no rank-`1` pair `(U₁, V₁)` can match the rank-`2`
   full-GD iterate `W₁ = I₂`.
2. **Appendix B, Lemma 1 (omitted full-rank preservation along iterates)**: even when `A = I₁`
   has `rank A = 1 ≤ r` and `(X₀, Y₀)` are invertible, `loftGDMomRollout` can collapse to `U₁ = 0`
   at step `1` (both without momentum at `β₁ = 0, η = 2` and with momentum at `β₁ = 1 / 2, η = 4`)
   and diverge from `fullGDMomRollout` at step `2`. Adding `D.IsCompactSVD A` and full column rank
   along `j < k` (`lemma1_compactSVD_recovery`) yields unconditional recovery.
3. **Appendix B, Lemma 1 proof and 1-step optimality remark (`iclr2026_conference.tex:584, 593`)**:
   line `584` drops `(1 - β₁)` from `m₀ = (1 - β₁) ∇_W f(W₀)` (contrary to `eq:mom_ft` and line
   `589`), and under the consistent momentum update, `η = 1` fails to reach `A` in one step
   whenever `β₁ ≠ 0` (requiring `(1 - β₁) * η = 1` as in `loft_gd_one_step_optimal_of_mul_eq_one`).
4. **Section 2.3 and Algorithm 1 (un-transposed Khatri–Rao product and `nr × r` shape)**: on an
   invertible `2 × 2` pair `(U₀, V₀)`, step `1` of `loftAdamWRollout` satisfies
   `st₁.pU * (V₀ᵀ.khatriRao V₀ᵀ) = fst₁.v` while `st₁.pU * (V₀.khatriRao V₀) ≠ fst₁.v`; moreover,
   for `(m, n, r) = (2, 3, 1)`, `p_k^U : Matrix (Fin m) (Fin r × Fin r) ℝ` has `m * r ^ 2 = 2`
   entries rather than `(n * r) * r = 3`.
5. **Section 2.4 and Algorithm 1 (`W₀ ≠ 0`, `λ ≠ 0` weight-decay mismatch)**: Algorithm 1 scales
   only `U_k` or `V_k` by `1 - λ η_k`, leaving pretrained `W₀` untouched, whereas standard
   decoupled AdamW decays the full matrix `W = W₀ + U Vᵀ`. Thus full-rank recovery against
   `fullAdamWRollout` requires `W₀ = 0 ∨ λ = 0` (while offset-decayed AdamW
   `fullAdamWDeltaRolloutWith` is recovered unconditionally).
6. **Appendix D.1, Algorithm 5 (omitted step-size factor `η_k`)**: with `U₀ = V₀ = I₂`, `W₀ = 0`,
   `μ = 0`, `λ = 0`, `η_k = 1 / 10`, and `g = fun _ ↦ !![1, 0; 0, 0]`, literal `scaleUpdate = 1`
   differs from `muonRollout` at `k = 1` for every `nSteps : ℕ`, whereas `scaleUpdate = η`
   recovers `muonRollout` identically.

## Main declarations

- `Papers.«arxiv-2505.21289».erratum_lemma1_missing_rank_le_r`
- `Papers.«arxiv-2505.21289».erratum_lemma1_rank_collapse_no_mom`
- `Papers.«arxiv-2505.21289».erratum_lemma1_rank_collapse_with_mom`
- `Papers.«arxiv-2505.21289».erratum_lemma1_one_step_nonzero_momentum`
- `Papers.«arxiv-2505.21289».erratum_secondMoment_khatriRao_transpose`
- `Papers.«arxiv-2505.21289».erratum_secondMoment_shape_mismatch`
- `Papers.«arxiv-2505.21289».erratum_alg1_weightDecay_pretrained`
- `Papers.«arxiv-2505.21289».erratum_alg5_missing_stepsize_fin_two`

## Source correspondence

- Appendix B, Lemma 1 & one-step remark: `erratum_lemma1_missing_rank_le_r`,
  `erratum_lemma1_rank_collapse_no_mom`, `erratum_lemma1_rank_collapse_with_mom`,
  `erratum_lemma1_one_step_nonzero_momentum` (repaired theorems: `lemma1_compactSVD_recovery`,
  `loft_gd_one_step_optimal_of_mul_eq_one`, `loft_gd_one_step_optimal`).
- Section 2.3 and Algorithm 1: `erratum_secondMoment_khatriRao_transpose`,
  `erratum_secondMoment_shape_mismatch`
  (repaired theorems: `loftSecondMom_mul_khatriRao_transpose`,
  `loftAdamWRollout_recovers_fullAdamWRollout`).
- Section 2.4 and Algorithm 1: `erratum_alg1_weightDecay_pretrained`
  (repaired theorems: `loftAdamWRolloutWith_recovers_fullAdamWDeltaRolloutWith`,
  `loftAdamWRollout_recovers_fullAdamWRollout`).
- Appendix D.1, Algorithm 5: `erratum_alg5_missing_stepsize_fin_two`
  (repaired theorem: `loftMuonRollout_eq_muonRollout_of_vecMul_injective`).
-/

@[expose] public section

namespace Papers.arxiv_2505_21289

open scoped Matrix

/-! ### 1. Appendix B, Lemma 1: Missing `rank A ≤ r` Assumption -/

section Erratum1a

private lemma det_mul_transpose_fin_two_one (U V : Matrix (Fin 2) (Fin 1) ℝ) :
    (U * Vᵀ).det = 0 := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply]
  ring

/-- **Erratum 1a (Appendix B, Lemma 1)**: without assuming `rank A ≤ r` so that
`A = Ũ_r * diagonal s_r * Ṽ_rᵀ`, Lemma 1 fails on `A = (1 : Matrix (Fin 2) (Fin 2) ℝ)` with
rank-`1` slice `D` of the full SVD `F` and invertible `X₀ = Y₀ = 1`. In particular,
`U₀ * V₀ᵀ - A ≠ D.U * (X₀ * Y₀ᵀ - Matrix.diagonal D.s) * D.Vᵀ`, step `1` of
`loftGDMomRollout 0 1` differs from `fullGDMomRollout 0 1`, and in fact no rank-`1` product
`U₁ * V₁ᵀ` equals `(fullGDMomRollout 0 1 A (U₀ * V₀ᵀ) 1).W = 1`. -/
theorem erratum_lemma1_missing_rank_le_r :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let F : Matrix.FullSVD 2 2 := ⟨1, fun _ ↦ 1, 1⟩
    let D : Matrix.CompactSVD 2 2 1 :=
      ⟨Matrix.of ![![1], ![0]], fun _ ↦ 1, Matrix.of ![![1], ![0]]⟩
    let X₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Y₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let U₀ := D.U * X₀
    let V₀ := D.V * Y₀
    F.IsFullSVD A ∧
      ((∀ i : Fin 2, D.U i 0 = F.U i 0) ∧ D.s 0 = F.s ⟨0, by decide⟩ ∧
        (∀ j : Fin 2, D.V j 0 = F.V j 0)) ∧
      IsUnit X₀ ∧ IsUnit Y₀ ∧
      D.Uᵀ * D.U = 1 ∧ D.Vᵀ * D.V = 1 ∧
      U₀ * V₀ᵀ - A ≠ D.U * (X₀ * Y₀ᵀ - Matrix.diagonal D.s) * D.Vᵀ ∧
      (loftGDMomRollout 0 1 A U₀ V₀ true 1).U *
        (loftGDMomRollout 0 1 A U₀ V₀ true 1).Vᵀ ≠
        (fullGDMomRollout 0 1 A (U₀ * V₀ᵀ) 1).W ∧
      (∀ U₁ V₁ : Matrix (Fin 2) (Fin 1) ℝ,
        U₁ * V₁ᵀ ≠ (fullGDMomRollout 0 1 A (U₀ * V₀ᵀ) 1).W) := by
  intro A F D X₀ Y₀ U₀ V₀
  have hF : F.IsFullSVD A := by
    rw [Matrix.FullSVD.isFullSVD_iff]
    refine ⟨OneMemClass.one_mem _, OneMemClass.one_mem _, fun _ ↦ zero_le_one, antitone_const, ?_⟩
    rw [Matrix.FullSVD.eval_def, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, F, Matrix.FullSVD.sigmaMatrix_apply]
  have hslice : (∀ i : Fin 2, D.U i 0 = F.U i 0) ∧ D.s 0 = F.s ⟨0, by decide⟩ ∧
      (∀ j : Fin 2, D.V j 0 = F.V j 0) := by
    refine ⟨fun i ↦ ?_, rfl, fun j ↦ ?_⟩
    · fin_cases i <;> simp [D, F, Matrix.one_apply]
    · fin_cases j <;> simp [D, F, Matrix.one_apply]
  have hDU : D.Uᵀ * D.U = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [D, Matrix.mul_apply, Fin.sum_univ_two]
  have hDV : D.Vᵀ * D.V = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [D, Matrix.mul_apply, Fin.sum_univ_two]
  have hres : U₀ * V₀ᵀ - A ≠ D.U * (X₀ * Y₀ᵀ - Matrix.diagonal D.s) * D.Vᵀ := by
    intro h
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) h
    have hrhs : D.U * (X₀ * Y₀ᵀ - Matrix.diagonal D.s) * D.Vᵀ = 0 := by
      have hmid : X₀ * Y₀ᵀ - Matrix.diagonal D.s = 0 := by
        ext i j
        fin_cases i
        fin_cases j
        simp [X₀, Y₀, D]
      rw [hmid, Matrix.mul_zero, Matrix.zero_mul]
    rw [hrhs] at h11
    simp only [U₀, V₀, X₀, Y₀, A, Matrix.mul_one, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_one, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.one_apply_eq, Matrix.zero_apply, D] at h11
    norm_num at h11
  have hW1 : (fullGDMomRollout 0 1 A (U₀ * V₀ᵀ) 1).W = 1 := by
    rw [fullGDMomRollout_succ, fullGDMomRollout_zero]
    change (U₀ * V₀ᵀ) - (1 : ℝ) • ((0 : ℝ) • (0 : Matrix (Fin 2) (Fin 2) ℝ) +
      (1 - (0 : ℝ)) • (U₀ * V₀ᵀ - A)) = 1
    simp [A]
  have hforall : ∀ U₁ V₁ : Matrix (Fin 2) (Fin 1) ℝ,
      U₁ * V₁ᵀ ≠ (fullGDMomRollout 0 1 A (U₀ * V₀ᵀ) 1).W := by
    intro U₁ V₁ heq
    have hdet := congrArg Matrix.det heq
    rw [hW1, det_mul_transpose_fin_two_one, Matrix.det_one] at hdet
    exact zero_ne_one hdet
  exact ⟨hF, hslice, isUnit_one, isUnit_one, hDU, hDV, hres, hforall _ _, hforall⟩

end Erratum1a

/-! ### 2. Appendix B, Lemma 1: Rank Collapse Along Iterates -/

section Erratum1b

private lemma unit_fin_one_of_ne_zero {M : Matrix (Fin 1) (Fin 1) ℝ} (h : M 0 0 ≠ 0) :
    IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one]
  exact isUnit_iff_ne_zero.mpr h

private lemma not_mulVec_injective_zero_fin_one :
    ¬ Function.Injective (0 : Matrix (Fin 1) (Fin 1) ℝ).mulVec := by
  intro hinj
  have h01 : (fun _ : Fin 1 ↦ (1 : ℝ)) = 0 := hinj (by simp)
  have h0 := congrFun h01 0
  exact one_ne_zero h0

private lemma compactSVD_one_fin_one :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let D : Matrix.CompactSVD 1 1 1 := ⟨1, fun _ ↦ 1, 1⟩
    D.IsCompactSVD A := by
  intro A D
  rw [Matrix.CompactSVD.isCompactSVD_iff]
  refine ⟨by simp [D], by simp [D], fun _ ↦ zero_le_one, ?_⟩
  rw [Matrix.CompactSVD.eval_def]
  simp [A, D]

private lemma fin_one_collapse_common (β₁ η : ℝ) (hβ₁ : β₁ < 1) (hstep : (1 - β₁) * η = 2)
    (A : Matrix (Fin 1) (Fin 1) ℝ) (D : Matrix.CompactSVD 1 1 1)
    (X₀ Y₀ : Matrix (Fin 1) (Fin 1) ℝ) (hA : A = 1) (hD_eq : D = ⟨1, fun _ ↦ 1, 1⟩)
    (hX₀_eq : X₀ = Matrix.of ![![2]]) (hY₀_eq : Y₀ = Matrix.of ![![1]]) :
    D.IsCompactSVD A ∧
      IsUnit X₀ ∧ IsUnit Y₀ ∧
      (loftGDMomRollout β₁ η A (D.U * X₀) (D.V * Y₀) true 1).U *
        (loftGDMomRollout β₁ η A (D.U * X₀) (D.V * Y₀) true 1).Vᵀ =
        (fullGDMomRollout β₁ η A ((D.U * X₀) * (D.V * Y₀)ᵀ) 1).W ∧
      (loftGDMomRollout β₁ η A (D.U * X₀) (D.V * Y₀) true 1).U = 0 ∧
      ¬ Function.Injective
        (loftGDMomRollout β₁ η A (D.U * X₀) (D.V * Y₀) true 1).U.mulVec ∧
      (loftGDMomRollout β₁ η A (D.U * X₀) (D.V * Y₀) true 2).U *
        (loftGDMomRollout β₁ η A (D.U * X₀) (D.V * Y₀) true 2).Vᵀ ≠
        (fullGDMomRollout β₁ η A ((D.U * X₀) * (D.V * Y₀)ᵀ) 2).W := by
  subst hA hD_eq hX₀_eq hY₀_eq
  let U₀ := (1 : Matrix (Fin 1) (Fin 1) ℝ) * Matrix.of ![![2]]
  let V₀ := (1 : Matrix (Fin 1) (Fin 1) ℝ) * Matrix.of ![![1]]
  let st := loftGDMomRollout β₁ η 1 U₀ V₀ true
  let fst := fullGDMomRollout β₁ η 1 (U₀ * V₀ᵀ)
  have hD : ({ U := 1, s := fun _ ↦ 1, V := 1 } : Matrix.CompactSVD 1 1 1).IsCompactSVD
      (1 : Matrix (Fin 1) (Fin 1) ℝ) := compactSVD_one_fin_one
  have hUsvd : ({ U := 1, s := fun _ ↦ 1, V := 1 } : Matrix.CompactSVD 1 1 1).Uᵀ *
      ({ U := 1, s := fun _ ↦ 1, V := 1 } : Matrix.CompactSVD 1 1 1).U = 1 := by simp
  have hVsvd : ({ U := 1, s := fun _ ↦ 1, V := 1 } : Matrix.CompactSVD 1 1 1).Vᵀ *
      ({ U := 1, s := fun _ ↦ 1, V := 1 } : Matrix.CompactSVD 1 1 1).V = 1 := by simp
  have hX₀ : IsUnit (Matrix.of ![![2]] : Matrix (Fin 1) (Fin 1) ℝ) :=
    unit_fin_one_of_ne_zero (by simp)
  have hY₀ : IsUnit (Matrix.of ![![1]] : Matrix (Fin 1) (Fin 1) ℝ) :=
    unit_fin_one_of_ne_zero (by simp)
  have hrank : ∀ j < 1,
      Function.Injective (st j).U.mulVec ∧ Function.Injective (st j).V.mulVec := by
    intro j hj
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    dsimp only [st]
    rw [loftGDMomRollout_zero]
    change Function.Injective U₀.mulVec ∧ Function.Injective V₀.mulVec
    exact ⟨(mulVec_injective_mul_iff_isUnit hUsvd _).mpr hX₀,
      (mulVec_injective_mul_iff_isUnit hVsvd _).mpr hY₀⟩
  have hrec1 : (st 1).U * (st 1).Vᵀ = (fst 1).W :=
    (lemma1_compactSVD_recovery β₁ η _ hD (Matrix.of ![![2]]) (Matrix.of ![![1]])
      U₀ V₀ rfl rfl true 1 hrank).2.2.2.2
  have hV₀ : V₀ = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [V₀]
  have hU₀ : U₀ = Matrix.of ![![2]] := by simp [U₀]
  have hU₀V₀ : U₀ * V₀ᵀ = Matrix.of ![![2]] := by
    rw [hU₀, hV₀, Matrix.transpose_one, Matrix.mul_one]
  have hU₀V₀_sub : U₀ * V₀ᵀ - 1 = 1 := by
    rw [hU₀V₀]
    ext i j; fin_cases i; fin_cases j; simp; norm_num
  have hU1 : (st 1).U = 0 := by
    dsimp only [st]
    rw [loftGDMomRollout_succ, loftGDMomRollout_zero]
    change U₀ - η • loftFirstMomStep β₁ 0 V₀ V₀ (U₀ * V₀ᵀ - 1) = 0
    rw [loftFirstMomStep_def, scaledGradU_def, Matrix.zero_mul, smul_zero, zero_add,
      hU₀V₀_sub, hV₀, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul,
      Matrix.IsUnit.pinv_eq_inv isUnit_one, inv_one, hU₀]
    ext i j
    fin_cases i
    fin_cases j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val_fin_one, Matrix.one_apply_eq, mul_one, Matrix.zero_apply]
    linarith
  have hU1_sing : ¬ Function.Injective (st 1).U.mulVec := by
    rw [hU1]
    exact not_mulVec_injective_zero_fin_one
  have hU2 : (st 2).U = 0 := by
    change (loftGDMomRollout β₁ η 1 U₀ V₀ true 2).U = 0
    rw [loftGDMomRollout_succ]
    exact hU1
  have hW2 : (fst 2).W 0 0 = 2 * (1 - β₁) := by
    dsimp only [fst]
    rw [fullGDMomRollout_succ, fullGDMomRollout_succ, fullGDMomRollout_zero]
    change (((U₀ * V₀ᵀ) - η • (β₁ • (0 : Matrix (Fin 1) (Fin 1) ℝ) +
        (1 - β₁) • (U₀ * V₀ᵀ - 1))) -
      η • (β₁ • (β₁ • (0 : Matrix (Fin 1) (Fin 1) ℝ) +
          (1 - β₁) • (U₀ * V₀ᵀ - 1)) +
        (1 - β₁) • (((U₀ * V₀ᵀ) - η • (β₁ • (0 : Matrix (Fin 1) (Fin 1) ℝ) +
          (1 - β₁) • (U₀ * V₀ᵀ - 1))) - 1))) 0 0 = 2 * (1 - β₁)
    rw [hU₀V₀_sub, hU₀V₀]
    simp only [smul_zero, zero_add, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.of_apply, Matrix.cons_val_fin_one, Matrix.one_apply_eq, mul_one]
    nlinarith
  have hne : (st 2).U * (st 2).Vᵀ ≠ (fst 2).W := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) h
    rw [hU2, Matrix.zero_mul, hW2, Matrix.zero_apply] at h00
    linarith
  exact ⟨hD, hX₀, hY₀, hrec1, hU1, hU1_sing, hne⟩

/-- **Erratum 1b (Appendix B, Lemma 1, without momentum)**: even when `A = (1 : Matrix (Fin 1)
(Fin 1) ℝ)` satisfies `rank A = 1 ≤ r` with `D.IsCompactSVD A` and invertible `X₀ = !![2]`,
`Y₀ = !![1]`, taking `β₁ = 0` and `η = 2` matches full GD at step `1` (by
`lemma1_compactSVD_recovery`) yet collapses to `(st 1).U = 0` (losing full column rank) and
diverges from `(fst 2).W = !![2]` at step `2`. -/
theorem erratum_lemma1_rank_collapse_no_mom :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let D : Matrix.CompactSVD 1 1 1 := ⟨1, fun _ ↦ 1, 1⟩
    let X₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
    let Y₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
    let U₀ := D.U * X₀
    let V₀ := D.V * Y₀
    let st := loftGDMomRollout 0 2 A U₀ V₀ true
    let fst := fullGDMomRollout 0 2 A (U₀ * V₀ᵀ)
    D.IsCompactSVD A ∧
      IsUnit X₀ ∧ IsUnit Y₀ ∧
      U₀ = D.U * X₀ ∧ V₀ = D.V * Y₀ ∧
      (st 1).U * (st 1).Vᵀ = (fst 1).W ∧
      (st 1).U = 0 ∧
      ¬ Function.Injective (st 1).U.mulVec ∧
      (st 2).U * (st 2).Vᵀ ≠ (fst 2).W := by
  intro A D X₀ Y₀ U₀ V₀ st fst
  have hc := fin_one_collapse_common 0 2 (by norm_num) (by norm_num) A D X₀ Y₀ rfl rfl rfl rfl
  exact ⟨hc.1, hc.2.1, hc.2.2.1, rfl, rfl, hc.2.2.2⟩

/-- **Erratum 1b (Appendix B, Lemma 1, with momentum `β₁ = 1 / 2 ∈ [0, 1)`)**: with `β₁ = 1 / 2`
and `η = 4` on the same rank-`1` `Fin 1 × Fin 1` system, step `1` matches `fullGDMomRollout` (by
`lemma1_compactSVD_recovery`) yet collapses to `(st 1).U = 0`, so `(st 2).U * (st 2).Vᵀ = 0`
differs from `(fst 2).W = !![1]` at step `2`. -/
theorem erratum_lemma1_rank_collapse_with_mom :
    let β₁ : ℝ := 1 / 2
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let D : Matrix.CompactSVD 1 1 1 := ⟨1, fun _ ↦ 1, 1⟩
    let X₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
    let Y₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
    let U₀ := D.U * X₀
    let V₀ := D.V * Y₀
    let st := loftGDMomRollout β₁ 4 A U₀ V₀ true
    let fst := fullGDMomRollout β₁ 4 A (U₀ * V₀ᵀ)
    (0 ≤ β₁ ∧ β₁ < 1) ∧
      D.IsCompactSVD A ∧
      IsUnit X₀ ∧ IsUnit Y₀ ∧
      U₀ = D.U * X₀ ∧ V₀ = D.V * Y₀ ∧
      (st 1).U * (st 1).Vᵀ = (fst 1).W ∧
      (st 1).U = 0 ∧
      ¬ Function.Injective (st 1).U.mulVec ∧
      (st 2).U * (st 2).Vᵀ ≠ (fst 2).W := by
  intro β₁ A D X₀ Y₀ U₀ V₀ st fst
  have hβ₁ : 0 ≤ β₁ ∧ β₁ < 1 := by constructor <;> norm_num [β₁]
  have hc := fin_one_collapse_common β₁ 4 hβ₁.2 (by norm_num [β₁]) A D X₀ Y₀ rfl rfl rfl rfl
  exact ⟨hβ₁, hc.1, hc.2.1, hc.2.2.1, rfl, rfl, hc.2.2.2⟩

end Erratum1b

/-! ### 3. Appendix B, Lemma 1 Proof & 1-Step Optimality Remark: Nonzero Momentum -/

section Erratum1c

/-- **Erratum 1c (Appendix B, Lemma 1 proof and 1-step optimality remark)**: line `584` omits the
`(1 - β₁)` factor (`m₀ = ∇_W f(W₀)` vs `(1 - β₁) ∇_W f(W₀)` in `eq:mom_ft` and line `589`), and
line `593` asserts one-step exactness at `η = 1` for LoFT-GD with momentum. On the rank-one
compact SVD target `A = !![3, 0; 0, 0]` (`D.IsCompactSVD A`) with invertible `X₀ = !![2]`,
`Y₀ = !![1]` and `β₁ = 1 / 2 ∈ [0, 1)`, step `1` under Eq. (5) / line `589` produces
`fst₁.m ≠ U₀ * V₀ᵀ - A`, `(st₁.U * st₁.Vᵀ) 0 0 = 5 / 2 ≠ 3`, and nonzero loss
`mfObj A st₁.U st₁.V ≠ 0`. -/
theorem erratum_lemma1_one_step_nonzero_momentum :
    let β₁ : ℝ := 1 / 2
    let D : Matrix.CompactSVD 2 2 1 :=
      { U := Matrix.of ![![1], ![0]]
        s := fun _ ↦ 3
        V := Matrix.of ![![1], ![0]] }
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3, 0], ![0, 0]]
    let X₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
    let Y₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
    let U₀ := D.U * X₀
    let V₀ := D.V * Y₀
    let st₁ := loftGDMomRollout β₁ 1 A U₀ V₀ true 1
    let fst₁ := fullGDMomRollout β₁ 1 A (U₀ * V₀ᵀ) 1
    (0 ≤ β₁ ∧ β₁ < 1) ∧
      D.IsCompactSVD A ∧ IsUnit X₀ ∧ IsUnit Y₀ ∧
      U₀ = D.U * X₀ ∧ V₀ = D.V * Y₀ ∧
      fst₁.m ≠ U₀ * V₀ᵀ - A ∧
      (st₁.U * st₁.Vᵀ) 0 0 = 5 / 2 ∧
      st₁.U * st₁.Vᵀ ≠ A ∧
      mfObj A st₁.U st₁.V ≠ 0 := by
  intro β₁ D A X₀ Y₀ U₀ V₀ st₁ fst₁
  have hβ₁ : 0 ≤ β₁ ∧ β₁ < 1 := by constructor <;> norm_num [β₁]
  have hUsvd : D.Uᵀ * D.U = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [D, Matrix.mul_apply]
  have hVsvd : D.Vᵀ * D.V = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [D, Matrix.mul_apply]
  have hDeval : A = D.eval := by
    rw [Matrix.CompactSVD.eval_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, D, Matrix.mul_apply]
  have hD : D.IsCompactSVD A :=
    (Matrix.CompactSVD.isCompactSVD_iff D A).mpr ⟨hUsvd, hVsvd, fun _ ↦ by norm_num, hDeval⟩
  have hX₀ : IsUnit X₀ := unit_fin_one_of_ne_zero (by simp [X₀])
  have hY₀ : IsUnit Y₀ := unit_fin_one_of_ne_zero (by simp [Y₀])
  have h0_rank : ∀ j < 1,
      let sj := loftGDMomRollout β₁ 1 A U₀ V₀ true j
      Function.Injective sj.U.mulVec ∧ Function.Injective sj.V.mulVec := by
    intro j hj
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    rw [loftGDMomRollout_zero, LoFTGDMomState.init_def]
    exact ⟨(mulVec_injective_mul_iff_isUnit hUsvd X₀).mpr hX₀,
      (mulVec_injective_mul_iff_isUnit hVsvd Y₀).mpr hY₀⟩
  have hrec := lemma1_compactSVD_recovery β₁ 1 D hD X₀ Y₀ U₀ V₀ rfl rfl true 1 h0_rank
  have hU₀V₀_00 : (U₀ * V₀ᵀ) 0 0 = 2 := by
    simp [U₀, V₀, D, X₀, Y₀, Matrix.mul_apply]
  have hm_ne : fst₁.m ≠ U₀ * V₀ᵀ - A := by
    intro hm
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hm
    dsimp only [fst₁] at h00
    rw [fullGDMomRollout_succ, fullGDMomRollout_zero, fullGDMomStep_def,
      FullGDMomState.init_def] at h00
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
      Matrix.sub_apply, mul_zero, zero_add] at h00
    have hA00 : A 0 0 = 3 := by simp [A]
    rw [hU₀V₀_00, hA00] at h00
    norm_num [β₁] at h00
  have hW_00 : (st₁.U * st₁.Vᵀ) 0 0 = 5 / 2 := by
    rw [hrec.2.2.2.2, fullGDMomRollout_succ, fullGDMomRollout_zero, fullGDMomStep_def,
      FullGDMomState.init_def]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply, mul_zero, zero_add]
    have hA00 : A 0 0 = 3 := by simp [A]
    rw [hU₀V₀_00, hA00]
    norm_num [β₁]
  have hW_ne : st₁.U * st₁.Vᵀ ≠ A := by
    intro hW
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hW
    have hA00 : A 0 0 = 3 := by simp [A]
    rw [hW_00, hA00] at h00
    norm_num at h00
  have hloss_ne : mfObj A st₁.U st₁.V ≠ 0 := by
    rwa [ne_eq, mfObj_eq_zero_iff]
  exact ⟨hβ₁, hD, hX₀, hY₀, rfl, rfl, hm_ne, hW_00, hW_ne, hloss_ne⟩

end Erratum1c

/-! ### 4. Section 2.3 and Algorithm 1: Khatri–Rao Transpose and Second-Moment Shape -/

section Erratum2

private lemma loftAdamWRollout_eq {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (cfg : Optimization.AdamParams) (lam : ℝ) (η : ℕ → ℝ)
    (grad : ℕ → Matrix m n ℝ → Matrix m n ℝ) (k : ℕ) (st : LoFTAdamWState m n r) :
    loftAdamWRollout cfg lam η grad k st =
      loftAdamWRolloutWith (fun a b ↦ a / Real.sqrt (b + cfg.eps)) cfg lam η grad k st := rfl

private lemma fullAdamWRollout_eq {m n : Type*} (cfg : Optimization.AdamParams) (lam : ℝ)
    (η : ℕ → ℝ) (grad : ℕ → Matrix m n ℝ → Matrix m n ℝ) (k : ℕ) (st : FullAdamWState m n) :
    fullAdamWRollout cfg lam η grad k st =
      fullAdamWRolloutWith (fun a b ↦ a / Real.sqrt (b + cfg.eps)) cfg lam η grad k st := rfl

/-- **Erratum 2a (Section 2.3 and Algorithm 1)**: for `Optimization.adamDefaultParams`, `W₀ = 0`,
invertible `U₀ = 1` and `V₀ = !![1, 1; 0, 1]`, and gradient `g = !![1, 2; 3, 4]`, step `1` of
`loftAdamWRollout` (`updateU = false`) satisfies `st₁.pU * (V₀ᵀ.khatriRao V₀ᵀ) = fst₁.v`,
whereas the un-transposed product `st₁.pU * (V₀.khatriRao V₀)` disagrees with `fst₁.v` (for
instance at entry `(0, 1)`). -/
theorem erratum_secondMoment_khatriRao_transpose :
    let cfg := Optimization.adamDefaultParams
    let lam : ℝ := 0
    let η : ℕ → ℝ := fun _ ↦ cfg.lr
    let W₀ : Matrix (Fin 2) (Fin 2) ℝ := 0
    let U₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let V₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
    let g : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![3, 4]]
    let grad : ℕ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ g
    let st₁ := loftAdamWRollout cfg lam η grad 1 (LoFTAdamWState.init W₀ U₀ V₀ false)
    let fst₁ := fullAdamWRollout cfg lam η grad 1 (FullAdamWState.init (W₀ + U₀ * V₀ᵀ))
    IsUnit U₀ ∧ IsUnit V₀ ∧
      st₁.Vprev = V₀ ∧
      st₁.pU * (V₀.khatriRao V₀) ≠ fst₁.v ∧
      st₁.pU * (V₀ᵀ.khatriRao V₀ᵀ) = fst₁.v := by
  intro cfg lam η W₀ U₀ V₀ g grad st₁ fst₁
  let V₀inv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1], ![0, 1]]
  have hV₀_R : V₀ * V₀inv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [V₀, V₀inv, Matrix.mul_apply, Fin.sum_univ_two]
  have hV₀_L : V₀inv * V₀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [V₀, V₀inv, Matrix.mul_apply, Fin.sum_univ_two]
  have hV₀_unit : IsUnit V₀ := ⟨⟨V₀, V₀inv, hV₀_R, hV₀_L⟩, rfl⟩
  have hV₀_inj : Function.Injective V₀.vecMul := by
    intro x y hxy
    have hmul := congrArg (fun v ↦ v ᵥ* V₀inv) hxy
    simpa only [Matrix.vecMul_vecMul, hV₀_R, Matrix.vecMul_one] using hmul
  have hV₀T_R : V₀ᵀ * V₀invᵀ = 1 := by
    rw [← Matrix.transpose_mul, hV₀_L, Matrix.transpose_one]
  have hsg : scaledGradU g V₀ = Matrix.of ![![-1, 2], ![-1, 4]] := by
    have hmul : scaledGradU g V₀ * V₀ᵀ = g := by
      rw [scaledGradU_mul_transpose, projCol_eq_one_of_vecMul_injective hV₀_inj, Matrix.mul_one]
    calc scaledGradU g V₀
        = scaledGradU g V₀ * (V₀ᵀ * V₀invᵀ) := by rw [hV₀T_R, Matrix.mul_one]
      _ = g * V₀invᵀ := by rw [← Matrix.mul_assoc, hmul]
      _ = Matrix.of ![![-1, 2], ![-1, 4]] := by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [g, V₀inv, Matrix.mul_apply, Fin.sum_univ_two] <;>
            norm_num
  have hpU_eq : st₁.pU = (1 - cfg.beta2) • faceSplit (scaledGradU g V₀) (scaledGradU g V₀) := by
    dsimp only [st₁]
    rw [loftAdamWRollout_eq, loftAdamWRolloutWith_succ, loftAdamWRolloutWith_zero]
    change loftSecondMomStep cfg.beta2 0 V₀ V₀ g = _
    rw [loftSecondMomStep_def, Matrix.zero_mul, smul_zero, zero_add]
  have hv_eq : fst₁.v = (1 - cfg.beta2) • (g ⊙ g) := by
    dsimp only [fst₁]
    rw [fullAdamWRollout_eq, fullAdamWRolloutWith_succ, fullAdamWRolloutWith_zero]
    change cfg.beta2 • (0 : Matrix (Fin 2) (Fin 2) ℝ) + (1 - cfg.beta2) • (g ⊙ g) = _
    rw [smul_zero, zero_add]
  have hok : st₁.pU * (V₀ᵀ.khatriRao V₀ᵀ) = fst₁.v := by
    rw [hpU_eq, hv_eq, Matrix.smul_mul, ← hadamard_mul_transpose_self, scaledGradU_mul_transpose,
      projCol_eq_one_of_vecMul_injective hV₀_inj, Matrix.mul_one]
  have hne : st₁.pU * (V₀.khatriRao V₀) ≠ fst₁.v := by
    intro heq
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) heq
    rw [hpU_eq, hv_eq, hsg] at h01
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type,
      Fin.sum_univ_two, faceSplit_apply, Matrix.khatriRao_apply, Matrix.hadamard_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, g, V₀, cfg,
      Optimization.adamDefaultParams_beta2] at h01
    norm_num at h01
  exact ⟨isUnit_one, hV₀_unit, rfl, hne, hok⟩

/-- **Erratum 2b (Section 2.3)**: for `m = 2, n = 3, r = 1`, `p_k^U : Matrix (Fin m) (Fin r ×
Fin r) ℝ` has entry cardinality `m * r ^ 2 = 2`, whereas `(n * r) * r = 3`, and its column index
cardinality `r ^ 2 = 1` differs from the row cardinality `n ^ 2 = 9` of `V.khatriRao V`. -/
theorem erratum_secondMoment_shape_mismatch :
    let m : ℕ := 2
    let n : ℕ := 3
    let r : ℕ := 1
    Fintype.card (Fin m × (Fin r × Fin r)) = m * r ^ 2 ∧
      Fintype.card (Fin (n * r) × Fin r) = (n * r) * r ∧
      Fintype.card (Fin m × (Fin r × Fin r)) ≠ Fintype.card (Fin (n * r) × Fin r) ∧
      m * r ^ 2 ≠ (n * r) * r ∧
      Fintype.card (Fin r × Fin r) = r ^ 2 ∧
      Fintype.card (Fin n × Fin n) = n ^ 2 ∧
      Fintype.card (Fin r × Fin r) ≠ Fintype.card (Fin n × Fin n) := by
  intro m n r
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [m, n, r]

end Erratum2

/-! ### 5. Section 2.4 and Algorithm 1: Weight Decay on Pretrained Base `W₀` -/

section Erratum4

/-- **Erratum 4 (Section 2.4 and Algorithm 1)**: for `Optimization.adamDefaultParams`, nonzero
pretrained weight `W₀ = 1`, full-rank factors `U₀ = V₀ = 1` over `Fin 2 × Fin 2` (`r = max 2 2`),
weight decay `lam = 1 / 100`, learning rate `η _ = 1 / 10`, and zero gradients `grad _ _ = 0`,
step `1` of Algorithm 1 (`loftAdamWRollout`) leaves `W₀` undecayed (`(st₁.W₀ + st₁.U * st₁.Vᵀ) 0 0
= 1999 / 1000`), whereas standard decoupled AdamW (`fullAdamWRollout`) decays the full weight
`W₀ + U₀ * V₀ᵀ` (`fst₁.W 0 0 = 1998 / 1000`). Meanwhile `st₁` agrees identically with
offset-decayed AdamW (`fullAdamWDeltaRolloutWith`). -/
theorem erratum_alg1_weightDecay_pretrained :
    let cfg := Optimization.adamDefaultParams
    let lam : ℝ := 1 / 100
    let η : ℕ → ℝ := fun _ ↦ 1 / 10
    let W₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let U₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let V₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let grad : ℕ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 0
    let st₁ := loftAdamWRollout cfg lam η grad 1 (LoFTAdamWState.init W₀ U₀ V₀)
    let fst₁ := fullAdamWRollout cfg lam η grad 1 (FullAdamWState.init (W₀ + U₀ * V₀ᵀ))
    let dfst₁ := fullAdamWDeltaRolloutWith (fun a b ↦ a / Real.sqrt (b + cfg.eps))
      cfg lam η grad W₀ 1 (FullAdamWState.init (W₀ + U₀ * V₀ᵀ))
    IsUnit U₀ ∧ IsUnit V₀ ∧ W₀ ≠ 0 ∧ lam ≠ 0 ∧ η 1 ≠ 0 ∧
      (st₁.W₀ + st₁.U * st₁.Vᵀ) 0 0 = 1999 / 1000 ∧
      fst₁.W 0 0 = 1998 / 1000 ∧
      st₁.W₀ + st₁.U * st₁.Vᵀ ≠ fst₁.W ∧
      st₁.W₀ + st₁.U * st₁.Vᵀ = dfst₁.W := by
  intro cfg lam η W₀ U₀ V₀ grad st₁ fst₁ dfst₁
  have hW₀_ne : W₀ ≠ 0 := one_ne_zero
  have hlam_ne : lam ≠ 0 := by norm_num [lam]
  have hη_ne : η 1 ≠ 0 := by norm_num [η]
  have hst_00 : (st₁.W₀ + st₁.U * st₁.Vᵀ) 0 0 = 1999 / 1000 := by
    dsimp only [st₁]
    rw [loftAdamWRollout_eq, loftAdamWRolloutWith_succ, loftAdamWRolloutWith_zero]
    dsimp only [grad]
    rw [loftAdamWStepWith_def, LoFTAdamWState.init_def]
    simp only [Bool.false_eq_true, ite_false, loftFirstMomStep_def, scaledGradU_def,
      Matrix.transpose_zero, Matrix.zero_mul, smul_zero, zero_add, Matrix.zero_apply,
      Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two, W₀, U₀, V₀, Matrix.one_apply]
    norm_num [lam, η]
  have hfst_00 : fst₁.W 0 0 = 1998 / 1000 := by
    dsimp only [fst₁]
    rw [fullAdamWRollout_eq, fullAdamWRolloutWith_succ, fullAdamWRolloutWith_zero]
    dsimp only [grad]
    rw [fullAdamWStepWith_def, FullAdamWState.init_def]
    simp only [Matrix.zero_hadamard, smul_zero, zero_add, Matrix.zero_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, W₀, U₀, V₀, Matrix.one_apply]
    norm_num [lam, η]
  have hne : st₁.W₀ + st₁.U * st₁.Vᵀ ≠ fst₁.W := by
    intro heq
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) heq
    rw [hst_00, hfst_00] at h00
    norm_num at h00
  have h1_inj : Function.Injective (1 : Matrix (Fin 2) (Fin 2) ℝ).vecMul := by
    intro x y hxy
    simpa only [Matrix.vecMul_one] using hxy
  have hdelta : st₁.W₀ + st₁.U * st₁.Vᵀ = dfst₁.W := by
    have hrec := loftAdamWRolloutWith_recovers_fullAdamWDeltaRolloutWith
      (fun a b ↦ a / Real.sqrt (b + cfg.eps)) cfg lam η grad W₀ U₀ V₀ false 1 (fun j hj ↦ by
        obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
        rw [loftAdamWRolloutWith_zero]
        exact ⟨h1_inj, h1_inj⟩)
    exact hrec.2.2.1
  exact ⟨isUnit_one, isUnit_one, hW₀_ne, hlam_ne, hη_ne, hst_00, hfst_00, hne, hdelta⟩

end Erratum4

/-! ### 6. Appendix D.1, Algorithm 5: Omitted Step-Size Factor `η_k` -/

section Erratum3

private lemma nsDefaultA_eq : nsDefaultA = 34445 / 10000 := rfl
private lemma nsDefaultB_eq : nsDefaultB = -4775 / 1000 := rfl
private lemma nsDefaultC_eq : nsDefaultC = 20315 / 10000 := rfl
private lemma nsDefaultEps_eq : nsDefaultEps = 1 / 10000000 := rfl

private lemma diag00_transpose (x : ℝ) :
    (!![x, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = !![x, 0; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma diag00_mul_diag00 (x y : ℝ) :
    (!![x, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![y, 0; 0, 0] = !![x * y, 0; 0, 0] := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp

private lemma newtonSchulzPolyStep_diag00 (a b c x : ℝ) :
    newtonSchulzPolyStep a b c (!![x, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) =
      !![(a + b * x ^ 2 + c * x ^ 4) * x, 0; 0, 0] := by
  rw [newtonSchulzPolyStep_def, diag00_transpose, diag00_mul_diag00, diag00_mul_diag00]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  ring

private lemma newtonSchulzIter_diag00_pos (nSteps : ℕ) {x : ℝ} (hx : 0 < x) :
    0 < (newtonSchulzIter nsDefaultA nsDefaultB nsDefaultC nSteps
      (!![x, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 := by
  induction nSteps generalizing x with
  | zero =>
    rw [newtonSchulzIter_zero]
    simpa using hx
  | succ k ih =>
    rw [newtonSchulzIter_succ, newtonSchulzPolyStep_diag00]
    refine ih ?_
    have hpoly : 0 < nsDefaultA + nsDefaultB * x ^ 2 + nsDefaultC * x ^ 4 := by
      rw [nsDefaultA_eq, nsDefaultB_eq, nsDefaultC_eq]
      nlinarith [sq_nonneg (40630 * x ^ 2 - 47750)]
    exact mul_pos hpoly hx

private lemma muonStep_W {m n : Type*} [Fintype m] [Fintype n]
    (a b c eps μ η : ℝ) (nSteps : ℕ) (st : MuonState m n) (gW : Matrix m n ℝ) :
    (muonStep a b c eps μ η nSteps st gW).W =
      st.W - η • newtonSchulz5 a b c eps nSteps (μ • st.mMom + gW) := rfl

private lemma muonState_init_W {m n : Type*} (W₀ : Matrix m n ℝ) :
    (MuonState.init W₀).W = W₀ := rfl

private lemma muonState_init_mMom {m n : Type*} (W₀ : Matrix m n ℝ) :
    (MuonState.init W₀).mMom = 0 := rfl

/-- **Erratum 3 (Appendix D.1, Algorithm 5)**: on `Fin 2 × Fin 2` with `U₀ = V₀ = 1`, `W₀ = 0`,
`μ = 0`, `λ = 0`, `η = fun _ ↦ 1 / 10`, and `g = fun _ ↦ !![1, 0; 0, 0]`, running
`loftMuonRollout` with literal unscaled `scaleUpdate = fun _ ↦ 1` differs from `muonRollout` at
step `k = 1` for every `nSteps : ℕ`, whereas `scaleUpdate = η` agrees identically with
`muonRollout`. -/
theorem erratum_alg5_missing_stepsize_fin_two (nSteps : ℕ) :
    let U₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let V₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let W₀ : Matrix (Fin 2) (Fin 2) ℝ := 0
    let η : ℕ → ℝ := fun _ ↦ 1 / 10
    let g : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ !![1, 0; 0, 0]
    let stLit := loftMuonRollout
      nsDefaultA nsDefaultB nsDefaultC nsDefaultEps 0 0 η (fun _ ↦ 1) nSteps U₀ V₀ g 1
    let stScaled := loftMuonRollout
      nsDefaultA nsDefaultB nsDefaultC nsDefaultEps 0 0 η η nSteps U₀ V₀ g 1
    let mst := muonRollout
      nsDefaultA nsDefaultB nsDefaultC nsDefaultEps 0 η nSteps (W₀ + U₀ * V₀ᵀ) g 1
    W₀ + stLit.U * stLit.Vᵀ ≠ mst.W ∧
      (stScaled.mU * stScaled.Vprevᵀ = mst.mMom ∧
        stScaled.Uprev * stScaled.mVᵀ = mst.mMom ∧
        W₀ + stScaled.U * stScaled.Vᵀ = mst.W) := by
  intro U₀ V₀ W₀ η g stLit stScaled mst
  have h1_inj : Function.Injective (1 : Matrix (Fin 2) (Fin 2) ℝ).vecMul := by
    intro x y hxy
    simpa only [Matrix.vecMul_one] using hxy
  have hok := loftMuonRollout_eq_muonRollout_of_vecMul_injective
    nsDefaultA nsDefaultB nsDefaultC nsDefaultEps 0 η η nSteps W₀ U₀ V₀ g 1
    (fun _ _ ↦ rfl) (fun j hj ↦ by
      obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
      rw [loftMuonRollout_zero]
      exact ⟨h1_inj, h1_inj⟩)
  have hfalse : (LoFTMuonState.init U₀ V₀).updateU = false := rfl
  have hmV : (LoFTMuonState.init U₀ V₀).mV = 0 := rfl
  have hU : (LoFTMuonState.init U₀ V₀).U = 1 := rfl
  have hV : (LoFTMuonState.init U₀ V₀).V = 1 := rfl
  have hlit_rec := loftMuonStep_reconstruct_of_vecMul_injective
    nsDefaultA nsDefaultB nsDefaultC nsDefaultEps 0 0 (η 1) 1 nSteps W₀
    (LoFTMuonState.init U₀ V₀) (g 1)
    (fun _ ↦ by rw [hV]; exact h1_inj)
    (fun _ ↦ by rw [hU]; exact h1_inj)
  have hlit_W : W₀ + stLit.U * stLit.Vᵀ =
      1 - (1 : ℝ) • newtonSchulz5 nsDefaultA nsDefaultB nsDefaultC nsDefaultEps nSteps (g 1) := by
    change W₀ + (loftMuonStep nsDefaultA nsDefaultB nsDefaultC nsDefaultEps 0 0 (η 1) 1 nSteps
      (LoFTMuonState.init U₀ V₀) (g 1)).U *
      (loftMuonStep nsDefaultA nsDefaultB nsDefaultC nsDefaultEps 0 0 (η 1) 1 nSteps
      (LoFTMuonState.init U₀ V₀) (g 1)).Vᵀ = _
    rw [ite_eq_right_iff.mpr fun hp ↦ by simp [hfalse] at hp] at hlit_rec
    simpa [W₀, hmV, hU, hV] using hlit_rec.2
  have hmst_W : mst.W =
      1 - (1 / 10 : ℝ) •
        newtonSchulz5 nsDefaultA nsDefaultB nsDefaultC nsDefaultEps nSteps (g 1) := by
    dsimp only [mst]
    rw [muonRollout_succ, muonRollout_zero, muonStep_W, muonState_init_W, muonState_init_mMom]
    simp [W₀, U₀, V₀, η]
  have hfrob : Matrix.matrixFrobNorm (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    simp [Matrix.matrixFrobNorm_def, Fin.sum_univ_two]
  have hns_pos : 0 < (newtonSchulz5
      nsDefaultA nsDefaultB nsDefaultC nsDefaultEps nSteps (g 1)) 0 0 := by
    rw [newtonSchulz5_eq_iter]
    have hg1 : g 1 = !![1, 0; 0, 0] := rfl
    rw [hg1, hfrob]
    have hsmul : ((1 + nsDefaultEps)⁻¹ • (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ)) =
        !![(1 + nsDefaultEps)⁻¹, 0; 0, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [hsmul]
    refine newtonSchulzIter_diag00_pos nSteps ?_
    rw [nsDefaultEps_eq]
    norm_num
  have hne : W₀ + stLit.U * stLit.Vᵀ ≠ mst.W := by
    intro heq
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) heq
    rw [hlit_W, hmst_W] at h00
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, one_mul] at h00
    linarith
  exact ⟨hne, hok⟩

end Erratum3

end Papers.arxiv_2505_21289
