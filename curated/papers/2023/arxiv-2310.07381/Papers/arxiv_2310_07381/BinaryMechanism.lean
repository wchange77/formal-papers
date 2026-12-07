module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonhard Grosse, Sara Saeidian, Tobias
   Oechtering, "Extremal Mechanisms for Pointwise Maximal Leakage", arXiv:2310.07381 (v1),
   https://arxiv.org/abs/2310.07381v1, DOI: https://doi.org/10.1109/TIFS.2024.3449556. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_07381.PolytopeAndCardinality

import Mathlib.Data.Fin.VecNotation

/-!
# Extremal Mechanisms for Pointwise Maximal Leakage: Optimal Binary Mechanism

Closed-form optimal binary privacy mechanism $P^*_{Y|X}$ for binary input alphabets
$\mathcal{X} = \{x_1, x_2\}$ across all privacy levels
$0 \le \varepsilon \le \varepsilon_{\max}(P_X)$ and all sub-convex utility functions (Theorem 2,
`thrm:binarymechanism`), for `arXiv:2310.07381v1` ("Extremal Mechanisms for Pointwise Maximal
Leakage", Leonhard Grosse, Sara Saeidian, Tobias Oechtering, 2023; IEEE TIFS 2024, DOI
`10.1109/TIFS.2024.3449556`).

## Main declarations

- `Papers.arxiv_2310_07381.binaryOptimalMechanism`,
  `Papers.arxiv_2310_07381.binaryOptimalMechanismAlt`: the closed-form optimal $2 \times 2$
  mechanism $P^*_{Y|X}$ in Eq. (10) (`eq:binarymech`) and its column-swapped partner
  $\bm P_1^{(*,2)}$ in the regions $S_1 = \{p_{11} \ge p_{21}\}$ and $S_2 = \{p_{11} \le p_{21}\}$.
- `Papers.arxiv_2310_07381.binaryOptimalMechanism_mem_feasibleMechanismsN`: feasibility of
  `binaryOptimalMechanism pX ε` in $\mathcal{M}_2(\varepsilon)$ for all
  $0 \le \varepsilon \le \varepsilon_{\max}(P_X)$.
- `Papers.arxiv_2310_07381.binaryOptimalMechanism_optimal`,
  `Papers.arxiv_2310_07381.binaryOptimalMechanism_optimal_general`: **Theorem 2**
  (`thrm:binarymechanism`), proving that `binaryOptimalMechanism pX ε` maximizes every sub-convex
  utility over $\mathcal{M}_2(\varepsilon)$ and over all finite output alphabets
  $\mathcal{M}_{2,M}(\varepsilon)$.

## Source correspondence

From `conference_101719.tex` (`arXiv:2310.07381v1`):

- `sections/binary.tex`: `\label{thrm:binarymechanism}` and `\label{eq:binarymech}`
  (`binaryOptimalMechanism`, `binaryOptimalMechanism_mem_feasibleMechanismsN`,
  `binaryOptimalMechanism_optimal`, `binaryOptimalMechanism_optimal_general`).
- `sections/appendix.tex`: `\label{app:binaryproof}` (`S_1` / `S_2` decomposition, extremal
  vertices $\bm P_1^{(*,1)}$ and $\bm P_1^{(*,2)}$, and column-permutation equivalence).

## Formalization Notes

None for the declarations in this module.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2310_07381

open InformationTheory ProbabilityTheory Real

section BinaryMechanism

/-- Closed-form optimal binary privacy mechanism $P^*_{Y|X}$ (Eq. (10), `eq:binarymech`) for a
binary ordered prior `pX : Fin 2 → ℝ` ($p_X(0) \ge p_X(1)$) and privacy parameter `ε`. -/
noncomputable def binaryOptimalMechanism (pX : Fin 2 → ℝ) (ε : ℝ) (i j : Fin 2) : ℝ :=
  if pX 0 < Real.exp (-ε) then
    if i = 0 then
      if j = 0 then Real.exp ε * pX 1 else 1 - Real.exp ε * pX 1
    else
      if j = 0 then 1 - Real.exp ε * pX 0 else Real.exp ε * pX 0
  else
    if i = 0 then
      if j = 0 then (Real.exp ε - 1) / (Real.exp ε * pX 0)
      else (1 - Real.exp ε * pX 1) / (Real.exp ε * pX 0)
    else
      if j = 0 then 0 else 1

/-- Unfolding formula for `binaryOptimalMechanism`. -/
lemma binaryOptimalMechanism_def (pX : Fin 2 → ℝ) (ε : ℝ) :
    binaryOptimalMechanism pX ε = fun i j ↦
      if pX 0 < Real.exp (-ε) then
        if i = 0 then
          if j = 0 then Real.exp ε * pX 1 else 1 - Real.exp ε * pX 1
        else
          if j = 0 then 1 - Real.exp ε * pX 0 else Real.exp ε * pX 0
      else
        if i = 0 then
          if j = 0 then (Real.exp ε - 1) / (Real.exp ε * pX 0)
          else (1 - Real.exp ε * pX 1) / (Real.exp ε * pX 0)
        else
          if j = 0 then 0 else 1 := by
  ext i j
  rw [binaryOptimalMechanism]

/-- Coordinatewise evaluation of `binaryOptimalMechanism`. -/
@[simp, grind =]
lemma binaryOptimalMechanism_apply (pX : Fin 2 → ℝ) (ε : ℝ) (i j : Fin 2) :
    binaryOptimalMechanism pX ε i j =
      if pX 0 < Real.exp (-ε) then
        if i = 0 then
          if j = 0 then Real.exp ε * pX 1 else 1 - Real.exp ε * pX 1
        else
          if j = 0 then 1 - Real.exp ε * pX 0 else Real.exp ε * pX 0
      else
        if i = 0 then
          if j = 0 then (Real.exp ε - 1) / (Real.exp ε * pX 0)
          else (1 - Real.exp ε * pX 1) / (Real.exp ε * pX 0)
        else
          if j = 0 then 0 else 1 := by
  rw [binaryOptimalMechanism]

/-- The symmetric optimal binary mechanism $\bm P_1^{(*,2)}$ in $S_2 = \{p_{11} \le p_{21}\}$
obtained by swapping the two output columns of `binaryOptimalMechanism pX ε`. -/
noncomputable def binaryOptimalMechanismAlt (pX : Fin 2 → ℝ) (ε : ℝ) (i j : Fin 2) : ℝ :=
  binaryOptimalMechanism pX ε i (Equiv.swap (0 : Fin 2) 1 j)

/-- Unfolding formula for `binaryOptimalMechanismAlt`. -/
lemma binaryOptimalMechanismAlt_def (pX : Fin 2 → ℝ) (ε : ℝ) :
    binaryOptimalMechanismAlt pX ε =
      fun i j ↦ binaryOptimalMechanism pX ε i (Equiv.swap (0 : Fin 2) 1 j) := by
  ext i j
  rw [binaryOptimalMechanismAlt]

/-- Coordinatewise evaluation of `binaryOptimalMechanismAlt`. -/
@[simp, grind =]
lemma binaryOptimalMechanismAlt_apply (pX : Fin 2 → ℝ) (ε : ℝ) (i j : Fin 2) :
    binaryOptimalMechanismAlt pX ε i j =
      binaryOptimalMechanism pX ε i (Equiv.swap (0 : Fin 2) 1 j) := by
  rw [binaryOptimalMechanismAlt]

/-- `binaryOptimalMechanism` and `binaryOptimalMechanismAlt` are column-permutation equivalent
(Remark 1 / Appendix D). -/
lemma binaryOptimalMechanism_areColumnEquiv (pX : Fin 2 → ℝ) (ε : ℝ) :
    AreColumnEquiv (binaryOptimalMechanism pX ε) (binaryOptimalMechanismAlt pX ε) :=
  areColumnEquiv_iff.mpr
    ⟨Equiv.swap (0 : Fin 2) 1, fun i j ↦ binaryOptimalMechanismAlt_apply pX ε i j⟩

private lemma binary_prior_sum {pX : Fin 2 → ℝ} (hpX : IsFullSupportOrderedPrior pX) :
    pX 0 + pX 1 = 1 := by
  have h := hpX.isProbDist.sum_eq_one
  rwa [Fin.sum_univ_two] at h

private lemma binary_exp_mul_snd_le_one {pX : Fin 2 → ℝ} (hpX : IsFullSupportOrderedPrior pX)
    {ε : ℝ} (hε_max : ε ≤ maxPMLLeakage pX) :
    pX 1 * Real.exp ε ≤ 1 := by
  have hpmin : minPriorProb pX = pX 1 := hpX.minPriorProb_eq
  have hexp : Real.exp ε ≤ (pX 1)⁻¹ := by
    rw [← hpmin, ← exp_maxPMLLeakage hpX.isProbDist]
    exact Real.exp_le_exp.mpr hε_max
  have hmul := mul_le_mul_of_nonneg_left hexp (hpX.pos 1).le
  rwa [mul_inv_cancel₀ (hpX.pos 1).ne'] at hmul

private lemma binary_exp_mul_fst_lt_one_iff (pX : Fin 2 → ℝ) (ε : ℝ) :
    pX 0 < Real.exp (-ε) ↔ pX 0 * Real.exp ε < 1 := by
  rw [Real.exp_neg]
  constructor
  · intro h
    have hmul := mul_lt_mul_of_pos_right h (Real.exp_pos ε)
    rwa [inv_mul_cancel₀ (Real.exp_pos ε).ne'] at hmul
  · intro h
    have hmul := mul_lt_mul_of_pos_right h (inv_pos.mpr (Real.exp_pos ε))
    rwa [mul_assoc, mul_inv_cancel₀ (Real.exp_pos ε).ne', mul_one, one_mul] at hmul

/-- **Feasibility of the optimal binary mechanism**: for every full-support ordered binary prior
`pX : Fin 2 → ℝ` and every $0 \le \varepsilon \le \varepsilon_{\max}(P_X)$,
`binaryOptimalMechanism pX ε ∈ feasibleMechanismsN 2 pX ε`. -/
theorem binaryOptimalMechanism_mem_feasibleMechanismsN {pX : Fin 2 → ℝ}
    (hpX : IsFullSupportOrderedPrior pX) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε_max : ε ≤ maxPMLLeakage pX) :
    binaryOptimalMechanism pX ε ∈ feasibleMechanismsN 2 pX ε := by
  have hsum : pX 0 + pX 1 = 1 := binary_prior_sum hpX
  have hp0_pos : 0 < pX 0 := hpX.pos 0
  have hp1_pos : 0 < pX 1 := hpX.pos 1
  have hp10 : pX 1 ≤ pX 0 := hpX.antitone (Fin.zero_le 1)
  have hexp_ge : 1 ≤ Real.exp ε := Real.one_le_exp hε0
  have hp1_exp : pX 1 * Real.exp ε ≤ 1 := binary_exp_mul_snd_le_one hpX hε_max
  rw [feasibleMechanismsN_eq_setOf_linear hpX hε0]
  by_cases hbranch : pX 0 < Real.exp (-ε)
  · have hp0_exp : pX 0 * Real.exp ε < 1 := (binary_exp_mul_fst_lt_one_iff pX ε).mp hbranch
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.sum_univ_two, binaryOptimalMechanism_apply,
          eq_true hbranch, ↓reduceIte, one_ne_zero]
      · nlinarith
      · nlinarith
      · nlinarith
      · nlinarith
    · fin_cases i <;>
        simp [Fin.zero_eta, Fin.mk_one, Fin.sum_univ_two, binaryOptimalMechanism_apply,
          eq_true hbranch]
    · fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, binaryOptimalMechanism_apply, eq_true hbranch,
          ↓reduceIte, one_ne_zero]
      · exact mul_nonneg (Real.exp_pos ε).le hp1_pos.le
      · linarith
      · linarith
      · exact mul_nonneg (Real.exp_pos ε).le hp0_pos.le
  · have hp0_exp : 1 ≤ pX 0 * Real.exp ε :=
      not_lt.mp (mt (binary_exp_mul_fst_lt_one_iff pX ε).mpr hbranch)
    have hden_pos : 0 < Real.exp ε * pX 0 := mul_pos (Real.exp_pos ε) hp0_pos
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.sum_univ_two, binaryOptimalMechanism_apply,
          eq_false hbranch, ↓reduceIte, one_ne_zero]
      · field_simp [hden_pos.ne']
        nlinarith
      · field_simp [hden_pos.ne']
        nlinarith
      · field_simp [hden_pos.ne']
        linarith
      · field_simp [hden_pos.ne']
        nlinarith
    · fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.sum_univ_two, binaryOptimalMechanism_apply,
          eq_false hbranch, ↓reduceIte, one_ne_zero]
      · field_simp [hden_pos.ne']
        nlinarith
      · ring
    · fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, binaryOptimalMechanism_apply, eq_false hbranch,
          ↓reduceIte, one_ne_zero]
      · exact div_nonneg (sub_nonneg.mpr hexp_ge) hden_pos.le
      · exact div_nonneg (by linarith) hden_pos.le
      · exact le_rfl
      · exact zero_le_one

private lemma utility_trivial_le_binaryOptimal {pX : Fin 2 → ℝ} (hpX : IsFullSupportOrderedPrior pX)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε_max : ε ≤ maxPMLLeakage pX) (μ : (Fin 2 → ℝ) → ℝ)
    (hμ : IsSublinear μ) :
    μ (fun _ : Fin 2 ↦ (1 : ℝ)) ≤ subconvexUtility μ (binaryOptimalMechanism pX ε) := by
  have hfeas := binaryOptimalMechanism_mem_feasibleMechanismsN hpX hε0 hε_max
  obtain ⟨hK, _⟩ := mem_feasibleMechanismsN_iff.mp hfeas
  have hcol_sum : (fun _ : Fin 2 ↦ (1 : ℝ)) =
      (fun x : Fin 2 ↦ binaryOptimalMechanism pX ε x 0) +
        (fun x : Fin 2 ↦ binaryOptimalMechanism pX ε x 1) := by
    ext x
    have h := hK.sum_eq_one x
    rw [Fin.sum_univ_two] at h
    exact h.symm
  rw [hcol_sum, subconvexUtility_apply, Fin.sum_univ_two]
  exact hμ.add_le (fun x ↦ hK.nonneg x 0) (fun x ↦ hK.nonneg x 1)

private lemma subconvexUtility_le_binaryOptimal_of_ge {pX : Fin 2 → ℝ}
    (hpX : IsFullSupportOrderedPrior pX) {ε : ℝ} (hε0 : 0 ≤ ε) (hε_max : ε ≤ maxPMLLeakage pX)
    {Q : Fin 2 → Fin 2 → ℝ} (hQ : Q ∈ feasibleMechanismsN 2 pX ε)
    (hS1 : Q 1 0 ≤ Q 0 0) (μ : (Fin 2 → ℝ) → ℝ) (hμ : IsSublinear μ) :
    subconvexUtility μ Q ≤ subconvexUtility μ (binaryOptimalMechanism pX ε) := by
  have hsum : pX 0 + pX 1 = 1 := binary_prior_sum hpX
  have hp0_pos : 0 < pX 0 := hpX.pos 0
  have hp1_pos : 0 < pX 1 := hpX.pos 1
  have hp1_exp : pX 1 * Real.exp ε ≤ 1 := binary_exp_mul_snd_le_one hpX hε_max
  have hQ_lin := hQ
  rw [feasibleMechanismsN_eq_setOf_linear hpX hε0] at hQ_lin
  obtain ⟨hpml, hrow, hnn⟩ := hQ_lin
  set a : ℝ := Q 0 0
  set b : ℝ := Q 1 0
  have ha0 : 0 ≤ a := hnn 0 0
  have hb0 : 0 ≤ b := hnn 1 0
  have ha1 : a ≤ 1 := by
    have hr := hrow 0; rw [Fin.sum_univ_two] at hr; linarith [hnn 0 1]
  have hb1 : b ≤ 1 := by
    have hr := hrow 1; rw [Fin.sum_univ_two] at hr; linarith [hnn 1 1]
  have hQ01 : Q 0 1 = 1 - a := by
    have hr := hrow 0; rw [Fin.sum_univ_two] at hr; linarith
  have hQ11 : Q 1 1 = 1 - b := by
    have hr := hrow 1; rw [Fin.sum_univ_two] at hr; linarith
  have hpml00 : a - (pX 0 * a + pX 1 * b) * Real.exp ε ≤ 0 := by
    have h := hpml 0 0; rwa [Fin.sum_univ_two] at h
  have hpml11 : (1 - b) - (pX 0 * (1 - a) + pX 1 * (1 - b)) * Real.exp ε ≤ 0 := by
    have h := hpml 1 1; rw [Fin.sum_univ_two, hQ01, hQ11] at h; exact h
  let P₀ : Fin 2 → Fin 2 → ℝ := fun _ j ↦ if j = 0 then 0 else 1
  let P₁ : Fin 2 → Fin 2 → ℝ := fun _ j ↦ if j = 0 then 1 else 0
  let P_star : Fin 2 → Fin 2 → ℝ := binaryOptimalMechanism pX ε
  have hU_P₀ : subconvexUtility μ P₀ = μ (fun _ : Fin 2 ↦ (1 : ℝ)) := by
    simp only [subconvexUtility_apply, Fin.sum_univ_two, P₀, ↓reduceIte, one_ne_zero]
    change μ 0 + μ (fun _ : Fin 2 ↦ (1 : ℝ)) = μ (fun _ : Fin 2 ↦ (1 : ℝ))
    rw [hμ.map_zero, zero_add]
  have hU_P₁ : subconvexUtility μ P₁ = μ (fun _ : Fin 2 ↦ (1 : ℝ)) := by
    simp only [subconvexUtility_apply, Fin.sum_univ_two, P₁, ↓reduceIte, one_ne_zero]
    change μ (fun _ : Fin 2 ↦ (1 : ℝ)) + μ 0 = μ (fun _ : Fin 2 ↦ (1 : ℝ))
    rw [hμ.map_zero, add_zero]
  have htriv_le := utility_trivial_le_binaryOptimal hpX hε0 hε_max μ hμ
  have hP₀_nn : ∀ x y, 0 ≤ P₀ x y := fun x y ↦ by dsimp only [P₀]; split_ifs <;> norm_num
  have hP₁_nn : ∀ x y, 0 ≤ P₁ x y := fun x y ↦ by dsimp only [P₁]; split_ifs <;> norm_num
  have hPstar_feas := binaryOptimalMechanism_mem_feasibleMechanismsN hpX hε0 hε_max
  rw [mem_feasibleMechanismsN_iff] at hPstar_feas
  have hPstar_nn : ∀ x y, 0 ≤ P_star x y := fun x y ↦ hPstar_feas.1.nonneg x y
  by_cases hε_zero : ε = 0
  · subst hε_zero
    simp only [Real.exp_zero, mul_one] at hpml00 hpml11
    have hab : a = b := by nlinarith
    have hQ_eq : Q = (1 - a) • P₀ + a • P₁ := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [P₀, P₁, a, b, hQ01, hQ11, hab]
    have hconv := hμ.convexOn_subconvexUtility (Y := Fin 2)
    calc
      subconvexUtility μ Q = subconvexUtility μ ((1 - a) • P₀ + a • P₁) := by rw [hQ_eq]
      _ ≤ (1 - a) * subconvexUtility μ P₀ + a * subconvexUtility μ P₁ :=
            hconv.2 hP₀_nn hP₁_nn (sub_nonneg.mpr ha1) ha0 (by ring)
      _ = μ (fun _ : Fin 2 ↦ (1 : ℝ)) := by rw [hU_P₀, hU_P₁]; ring
      _ ≤ subconvexUtility μ P_star := htriv_le
  · have hε_pos : 0 < ε := lt_of_le_of_ne hε0 (Ne.symm hε_zero)
    set D : ℝ := Real.exp ε - 1
    have hD_pos : 0 < D := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε_pos)
    have hconv := hμ.convexOn_subconvexUtility (Y := Fin 2)
    by_cases hbranch : pX 0 < Real.exp (-ε)
    · -- No active box constraint: `Q = α₀ • P₀ + α₁ • P₁ + α_star • P_star`.
      set u₁ : ℝ := pX 1 * Real.exp ε * b - (1 - pX 0 * Real.exp ε) * a
      set w₂ : ℝ := pX 0 * Real.exp ε * (1 - a) - (1 - pX 1 * Real.exp ε) * (1 - b)
      set α₀ : ℝ := w₂ / D
      set α₁ : ℝ := u₁ / D
      set α_star : ℝ := (a - b) / D
      have hu₁_nn : 0 ≤ u₁ := by dsimp only [u₁]; linarith
      have hw₂_nn : 0 ≤ w₂ := by dsimp only [w₂]; linarith
      have hα₀_nn : 0 ≤ α₀ := div_nonneg hw₂_nn hD_pos.le
      have hα₁_nn : 0 ≤ α₁ := div_nonneg hu₁_nn hD_pos.le
      have hαs_nn : 0 ≤ α_star := div_nonneg (sub_nonneg.mpr hS1) hD_pos.le
      have hsum_w : w₂ + u₁ + (a - b) = D := by
        dsimp only [w₂, u₁, D]
        linear_combination (Real.exp ε) * hsum
      have hα_sum : α₀ + α₁ + α_star = 1 := by
        dsimp only [α₀, α₁, α_star]
        rw [← add_div, ← add_div, hsum_w, div_self hD_pos.ne']
      have hQ_eq : Q = α₀ • P₀ + α₁ • P₁ + α_star • P_star := by
        ext i j
        have ha_id : u₁ + (a - b) * (Real.exp ε * pX 1) = D * a := by
          dsimp only [u₁, D]
          linear_combination (a * Real.exp ε) * hsum
        have hb_id : u₁ + (a - b) * (1 - Real.exp ε * pX 0) = D * b := by
          dsimp only [u₁, D]
          linear_combination (b * Real.exp ε) * hsum
        fin_cases i <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            P₀, P₁, P_star, binaryOptimalMechanism_apply, eq_true hbranch, ↓reduceIte,
            one_ne_zero, mul_zero, mul_one, zero_add, add_zero, hQ01, hQ11]
        · dsimp only [α₁, α_star]
          rw [div_mul_eq_mul_div, ← add_div, ha_id, mul_div_cancel_left₀ _ hD_pos.ne']
        · have h1 : α₀ + α_star * (1 - Real.exp ε * pX 1) = 1 - a := by
            have hid : w₂ + (a - b) * (1 - Real.exp ε * pX 1) = D * (1 - a) := by
              linear_combination hsum_w - ha_id
            dsimp only [α₀, α_star]
            rw [div_mul_eq_mul_div, ← add_div, hid, mul_div_cancel_left₀ _ hD_pos.ne']
          exact h1.symm
        · dsimp only [α₁, α_star]
          rw [div_mul_eq_mul_div, ← add_div, hb_id, mul_div_cancel_left₀ _ hD_pos.ne']
        · have h2 : α₀ + α_star * (Real.exp ε * pX 0) = 1 - b := by
            have hid : w₂ + (a - b) * (Real.exp ε * pX 0) = D * (1 - b) := by
              linear_combination hsum_w - hb_id
            dsimp only [α₀, α_star]
            rw [div_mul_eq_mul_div, ← add_div, hid, mul_div_cancel_left₀ _ hD_pos.ne']
          exact h2.symm
      by_cases hαs_one : α_star = 1
      · have hα₀_0 : α₀ = 0 := by linarith
        have hα₁_0 : α₁ = 0 := by linarith
        rw [hQ_eq, hα₀_0, hα₁_0, hαs_one, zero_smul, zero_smul, one_smul, zero_add, zero_add]
      · have hrem_pos : 0 < 1 - α_star := sub_pos.mpr (lt_of_le_of_ne (by linarith) hαs_one)
        let t : ℝ := α₁ / (1 - α_star)
        have ht0 : 0 ≤ t := div_nonneg hα₁_nn hrem_pos.le
        have ht1 : t ≤ 1 := by
          rw [div_le_one hrem_pos]; linarith
        have hmid_nn : ∀ x y, 0 ≤ ((1 - t) • P₀ + t • P₁) x y := fun x y ↦
          add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (hP₀_nn x y))
            (mul_nonneg ht0 (hP₁_nn x y))
        have hdecomp : α₀ • P₀ + α₁ • P₁ + α_star • P_star =
            (1 - α_star) • ((1 - t) • P₀ + t • P₁) + α_star • P_star := by
          ext i j
          have h1 : (1 - α_star) * (1 - t) = α₀ := by
            dsimp only [t]; field_simp [hrem_pos.ne']; linarith
          have h2 : (1 - α_star) * t = α₁ := by
            dsimp only [t]; exact mul_div_cancel₀ _ hrem_pos.ne'
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          calc
            α₀ * P₀ i j + α₁ * P₁ i j + α_star * P_star i j
                = ((1 - α_star) * (1 - t)) * P₀ i j + ((1 - α_star) * t) * P₁ i j +
                    α_star * P_star i j := by rw [h1, h2]
            _ = (1 - α_star) * ((1 - t) * P₀ i j + t * P₁ i j) + α_star * P_star i j := by ring
        calc
          subconvexUtility μ Q
              = subconvexUtility μ ((1 - α_star) • ((1 - t) • P₀ + t • P₁) + α_star • P_star) := by
                  rw [hQ_eq, hdecomp]
          _ ≤ (1 - α_star) * subconvexUtility μ ((1 - t) • P₀ + t • P₁) +
                α_star * subconvexUtility μ P_star :=
                  hconv.2 hmid_nn hPstar_nn hrem_pos.le hαs_nn (sub_add_cancel 1 α_star)
          _ ≤ (1 - α_star) * ((1 - t) * subconvexUtility μ P₀ + t * subconvexUtility μ P₁) +
                α_star * subconvexUtility μ P_star := by
                  gcongr
                  exact hconv.2 hP₀_nn hP₁_nn (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
          _ = (1 - α_star) * μ (fun _ : Fin 2 ↦ (1 : ℝ)) + α_star * subconvexUtility μ P_star := by
                rw [hU_P₀, hU_P₁]; ring
          _ ≤ (1 - α_star) * subconvexUtility μ P_star + α_star * subconvexUtility μ P_star := by
                gcongr
          _ = subconvexUtility μ P_star := by ring
    · -- Active box constraint (`pX 0 ≥ Real.exp (-ε)`): `Q = α₀ • P₀ + b • P₁ + α_star • P_star`.
      have hden_pos : 0 < Real.exp ε * pX 0 := mul_pos (Real.exp_pos ε) hp0_pos
      set w₂ : ℝ := D - (pX 0 * Real.exp ε * a - (1 - pX 1 * Real.exp ε) * b)
      set w_star : ℝ := pX 0 * Real.exp ε * (a - b)
      set α₀ : ℝ := w₂ / D
      set α_star : ℝ := w_star / D
      have hw₂_nn : 0 ≤ w₂ := by dsimp only [w₂, D]; nlinarith [hpml11, hsum]
      have hws_nn : 0 ≤ w_star :=
        mul_nonneg (mul_nonneg hp0_pos.le (Real.exp_pos ε).le) (sub_nonneg.mpr hS1)
      have hα₀_nn : 0 ≤ α₀ := div_nonneg hw₂_nn hD_pos.le
      have hαs_nn : 0 ≤ α_star := div_nonneg hws_nn hD_pos.le
      have hsum_w : w₂ + D * b + w_star = D := by
        dsimp only [w₂, w_star, D]
        nlinarith
      have hα_sum : α₀ + b + α_star = 1 := by
        dsimp only [α₀, α_star]
        rw [div_add' _ _ _ hD_pos.ne', ← add_div,
          show w₂ + b * D + w_star = D by linarith [hsum_w], div_self hD_pos.ne']
      have hQ_eq : Q = α₀ • P₀ + b • P₁ + α_star • P_star := by
        ext i j
        have ha_part : α_star * ((Real.exp ε - 1) / (Real.exp ε * pX 0)) = a - b := by
          dsimp only [α_star, w_star, D]
          rw [div_mul_div_cancel₀ hD_pos.ne',
            show pX 0 * Real.exp ε * (a - b) = (Real.exp ε * pX 0) * (a - b) by ring,
            mul_div_cancel_left₀ _ hden_pos.ne']
        have hrow_pstar :
            (Real.exp ε - 1) / (Real.exp ε * pX 0) +
              (1 - Real.exp ε * pX 1) / (Real.exp ε * pX 0) = 1 := by
          field_simp [hden_pos.ne']
          nlinarith
        have h1 : α₀ + α_star * ((1 - Real.exp ε * pX 1) / (Real.exp ε * pX 0)) = 1 - a := by
          have hsum_parts :
              α_star * ((Real.exp ε - 1) / (Real.exp ε * pX 0)) +
                α_star * ((1 - Real.exp ε * pX 1) / (Real.exp ε * pX 0)) = α_star := by
            rw [← mul_add, hrow_pstar, mul_one]
          linarith
        have h2 : α₀ + α_star = 1 - b := by linarith
        fin_cases i <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            P₀, P₁, P_star, binaryOptimalMechanism_apply, eq_false hbranch, ↓reduceIte,
            one_ne_zero, mul_zero, mul_one, zero_add, add_zero, hQ01, hQ11]
        · linarith
        · exact h1.symm
        · rfl
        · exact h2.symm
      by_cases hαs_one : α_star = 1
      · have hα₀_0 : α₀ = 0 := by linarith
        have hb_0 : b = 0 := by linarith
        rw [hQ_eq, hα₀_0, hb_0, hαs_one, zero_smul, zero_smul, one_smul, zero_add, zero_add]
      · have hrem_pos : 0 < 1 - α_star := sub_pos.mpr (lt_of_le_of_ne (by linarith) hαs_one)
        let t : ℝ := b / (1 - α_star)
        have ht0 : 0 ≤ t := div_nonneg hb0 hrem_pos.le
        have ht1 : t ≤ 1 := by
          rw [div_le_one hrem_pos]; linarith
        have hmid_nn : ∀ x y, 0 ≤ ((1 - t) • P₀ + t • P₁) x y := fun x y ↦
          add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (hP₀_nn x y))
            (mul_nonneg ht0 (hP₁_nn x y))
        have hdecomp : α₀ • P₀ + b • P₁ + α_star • P_star =
            (1 - α_star) • ((1 - t) • P₀ + t • P₁) + α_star • P_star := by
          ext i j
          have h1 : (1 - α_star) * (1 - t) = α₀ := by
            dsimp only [t]; field_simp [hrem_pos.ne']; linarith
          have h2 : (1 - α_star) * t = b := by
            dsimp only [t]; exact mul_div_cancel₀ _ hrem_pos.ne'
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          calc
            α₀ * P₀ i j + b * P₁ i j + α_star * P_star i j
                = ((1 - α_star) * (1 - t)) * P₀ i j + ((1 - α_star) * t) * P₁ i j +
                    α_star * P_star i j := by rw [h1, h2]
            _ = (1 - α_star) * ((1 - t) * P₀ i j + t * P₁ i j) + α_star * P_star i j := by ring
        calc
          subconvexUtility μ Q
              = subconvexUtility μ ((1 - α_star) • ((1 - t) • P₀ + t • P₁) + α_star • P_star) := by
                  rw [hQ_eq, hdecomp]
          _ ≤ (1 - α_star) * subconvexUtility μ ((1 - t) • P₀ + t • P₁) +
                α_star * subconvexUtility μ P_star :=
                  hconv.2 hmid_nn hPstar_nn hrem_pos.le hαs_nn (sub_add_cancel 1 α_star)
          _ ≤ (1 - α_star) * ((1 - t) * subconvexUtility μ P₀ + t * subconvexUtility μ P₁) +
                α_star * subconvexUtility μ P_star := by
                  gcongr
                  exact hconv.2 hP₀_nn hP₁_nn (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
          _ = (1 - α_star) * μ (fun _ : Fin 2 ↦ (1 : ℝ)) + α_star * subconvexUtility μ P_star := by
                rw [hU_P₀, hU_P₁]; ring
          _ ≤ (1 - α_star) * subconvexUtility μ P_star + α_star * subconvexUtility μ P_star := by
                gcongr
          _ = subconvexUtility μ P_star := by ring

/-- **Theorem 2 (`thrm:binarymechanism`, optimality over $\mathcal{M}_2(\varepsilon)$)**:
for every full-support ordered binary prior `pX : Fin 2 → ℝ`, every privacy level
$0 \le \varepsilon \le \varepsilon_{\max}(P_X)$, and every sub-linear column functional `μ`,
`binaryOptimalMechanism pX ε` maximizes `subconvexUtility μ` over $\mathcal{M}_2(\varepsilon)$. -/
theorem binaryOptimalMechanism_optimal {pX : Fin 2 → ℝ} (hpX : IsFullSupportOrderedPrior pX)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε_max : ε ≤ maxPMLLeakage pX)
    {Q : Fin 2 → Fin 2 → ℝ} (hQ : Q ∈ feasibleMechanismsN 2 pX ε)
    (μ : (Fin 2 → ℝ) → ℝ) (hμ : IsSublinear μ) :
    subconvexUtility μ Q ≤ subconvexUtility μ (binaryOptimalMechanism pX ε) := by
  by_cases hS1 : Q 1 0 ≤ Q 0 0
  · exact subconvexUtility_le_binaryOptimal_of_ge hpX hε0 hε_max hQ hS1 μ hμ
  · push Not at hS1
    let σ : Equiv.Perm (Fin 2) := Equiv.swap (0 : Fin 2) 1
    let Q' : Fin 2 → Fin 2 → ℝ := fun i j ↦ Q i (σ j)
    have hQ'K : IsDiscreteMarkovKernel Q' := by
      obtain ⟨hQK, _⟩ := mem_feasibleMechanismsN_iff.mp hQ
      rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
      refine ⟨fun i j ↦ hQK.nonneg i (σ j), fun i ↦ ?_⟩
      simpa only [Q'] using (Equiv.sum_comp σ (fun j ↦ Q i j)).trans (hQK.sum_eq_one i)
    have hQ'PML : IsEpsPML pX Q' ε := by
      obtain ⟨hQK, hQPML⟩ := mem_feasibleMechanismsN_iff.mp hQ
      rw [isEpsPML_iff_linear hpX.isProbDist.nonneg hQ'K.nonneg hε0]
      have hlin := (isEpsPML_iff_linear hpX.isProbDist.nonneg hQK.nonneg hε0).mp hQPML
      intro x hx j
      have hm : outputMarginal pX Q' j = outputMarginal pX Q (σ j) := by
        simp only [outputMarginal_apply, Q']
      dsimp only [Q']
      rw [hm]
      exact hlin x hx (σ j)
    have hQ'_mem : Q' ∈ feasibleMechanismsN 2 pX ε :=
      mem_feasibleMechanismsN_iff.mpr ⟨hQ'K, hQ'PML⟩
    have hQ'_S1 : Q' 1 0 ≤ Q' 0 0 := by
      obtain ⟨hQK, _⟩ := mem_feasibleMechanismsN_iff.mp hQ
      have hr0 := hQK.sum_eq_one 0
      have hr1 := hQK.sum_eq_one 1
      rw [Fin.sum_univ_two] at hr0 hr1
      simp only [Q', σ, Equiv.swap_apply_left]
      linarith
    have hutil_eq : subconvexUtility μ Q' = subconvexUtility μ Q :=
      subconvexUtility_eq_of_areColumnEquiv μ (areColumnEquiv_iff.mpr ⟨σ, fun _ _ ↦ rfl⟩)
    rw [← hutil_eq]
    exact subconvexUtility_le_binaryOptimal_of_ge hpX hε0 hε_max hQ'_mem hQ'_S1 μ hμ

/-- **Theorem 2 (`thrm:binarymechanism`, optimality across all output alphabet sizes $M$)**:
combined with Theorem 1 (`exists_mem_feasibleMechanismsN_ge`), `binaryOptimalMechanism pX ε`
dominates every feasible binary-input mechanism `Q ∈ feasibleMechanismsNM 2 M pX ε` for any
finite output alphabet size `M`. -/
theorem binaryOptimalMechanism_optimal_general {M : ℕ} {pX : Fin 2 → ℝ}
    (hpX : IsFullSupportOrderedPrior pX) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε_max : ε ≤ maxPMLLeakage pX) {Q : Fin 2 → Fin M → ℝ}
    (hQ : Q ∈ feasibleMechanismsNM 2 M pX ε) (μ : (Fin 2 → ℝ) → ℝ) (hμ : IsSublinear μ) :
    subconvexUtility μ Q ≤ subconvexUtility μ (binaryOptimalMechanism pX ε) := by
  obtain ⟨Q₀, hQ₀, hle⟩ := exists_mem_feasibleMechanismsN_ge hpX.isProbDist hε0 hQ μ hμ
  exact hle.trans (binaryOptimalMechanism_optimal hpX hε0 hε_max hQ₀ μ hμ)

end BinaryMechanism

end Papers.arxiv_2310_07381

end
