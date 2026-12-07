module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Budzinskiy, Marian Gloser,
   Tolunay Yilmaz, Ying Hong Tham, Yuanyi Lin, Wenyi Fang, Fan Wu, Philipp Petersen,
   "LampAttention: Look-Ahead Mixed-Precision FlashAttention for Dedicated Accelerators",
   arXiv:2609.39361 (v1), https://arxiv.org/abs/2609.39361. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_39361.NormalizationError

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Floating-Point Input Rounding and Running-Maximum Error Bounds

This module formalizes Subsection 2.2 of Budzinskiy et al., *LampAttention: Look-Ahead
Mixed-Precision FlashAttention for Dedicated Accelerators* (`arXiv:2609.39361v1`), in Lean with
standard axioms:

1. **Relative input rounding error bounds (`alphaScaledRelBound`, `alphaScaledRelBound_zero`,
   `newExpRelBound`, `newExpRelBound_zero`)**: worst-case relative error multipliers $w_0$ for
   $\hat{\alpha} s_i$ and $w_j$ for $\hat{e}_j = \exp(y_j - \hat{\mu})$, together with their
   exact-arithmetic limits (`u = 0, Δ = 0`).
2. **Step-by-step IEEE rounding bounds (`abs_fl_alpha_mul_s_sub_le`, `abs_fl_newExp_sub_le`)**:
   explicit forward rounding bounds under `FloatingPoint.IsFloatRound` steps for subtraction,
   exponentiation, and multiplication.
3. **Perturbation and running-maximum error bounds (`eta_fl_perturbation_bound`,
   `eta_fl_perturbation_isBigO`, `abs_fl_muHat_sub_le`, `abs_fl_sup'_muHat_sub_le`)**:
   first-order plus quadratic remainder bounds for
   $\eta(\mathsf{fl}(\mathbf{z})) - \eta(\mathbf{z})$ (Equation `\eqref{eq:second_term_bound}`),
   asymptotic $O(W)$ and $O(W^2)$ rates, and $\Delta\hat{\mu} \le \mathbf{1}_{\mu < \max\{y_c,
   \mathsf{fl}(y_c)\}} \Delta y_c$.

## Main declarations

- `Papers.«arxiv-2609.39361».alphaScaledRelBound` (`_def`, `_zero`),
  `Papers.«arxiv-2609.39361».newExpRelBound` (`_def`, `_zero`).
- `Papers.«arxiv-2609.39361».abs_fl_alpha_mul_s_sub_le`,
  `Papers.«arxiv-2609.39361».abs_fl_newExp_sub_le`.
- `Papers.«arxiv-2609.39361».eta_fl_perturbation_bound`,
  `Papers.«arxiv-2609.39361».eta_fl_perturbation_isBigO`,
  `Papers.«arxiv-2609.39361».abs_fl_muHat_sub_le`,
  `Papers.«arxiv-2609.39361».abs_fl_sup'_muHat_sub_le`.

## Source correspondence

- `main.tex` (`arXiv:2609.39361v1`), Subsection 2.2, including
  Equation `\eqref{eq:second_term_bound}`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_39361

open Filter Topology

section FloatingPointInputRounding

/-- Worst-case relative rounding error bound for evaluating $\hat{\alpha} s_i$ in precision `u_α`,
incorporating subtraction $\mu - \hat{\mu}$, exponentiation, multiplication by $\omega$, and
multiplication by $s_i$. -/
noncomputable def alphaScaledRelBound (u_α μ μHat ΔμHat : ℝ) : ℝ :=
  (1 + gammaFactor 3 u_α) * Real.exp (u_α * (μHat - μ + ΔμHat) + ΔμHat) - 1

/-- Definitional expansion of `alphaScaledRelBound`. -/
theorem alphaScaledRelBound_def (u_α μ μHat ΔμHat : ℝ) :
    alphaScaledRelBound u_α μ μHat ΔμHat =
      (1 + gammaFactor 3 u_α) * Real.exp (u_α * (μHat - μ + ΔμHat) + ΔμHat) - 1 := rfl

/-- High-precision limit of `alphaScaledRelBound`: when `u_α = 0`,
`alphaScaledRelBound 0 μ μHat ΔμHat = Real.exp ΔμHat - 1`. -/
@[simp, grind =]
theorem alphaScaledRelBound_zero (μ μHat ΔμHat : ℝ) :
    alphaScaledRelBound 0 μ μHat ΔμHat = Real.exp ΔμHat - 1 := by
  rw [alphaScaledRelBound_def, gammaFactor_def]
  norm_num

/-- Worst-case relative rounding error bound for evaluating $\hat{e}_j = \exp(y_j - \hat{\mu})$
in precision `u_e`, incorporating subtraction $y_j - \hat{\mu}$ and exponentiation. -/
noncomputable def newExpRelBound (u_e μHat y_j ΔμHat Δy_j : ℝ) : ℝ :=
  (1 + u_e) * Real.exp (u_e * (μHat - y_j + ΔμHat + Δy_j) + ΔμHat + Δy_j) - 1

/-- Definitional expansion of `newExpRelBound`. -/
theorem newExpRelBound_def (u_e μHat y_j ΔμHat Δy_j : ℝ) :
    newExpRelBound u_e μHat y_j ΔμHat Δy_j =
      (1 + u_e) * Real.exp (u_e * (μHat - y_j + ΔμHat + Δy_j) + ΔμHat + Δy_j) - 1 := rfl

/-- Exact-arithmetic limit of `newExpRelBound`: when `u_e = 0`, `ΔμHat = 0`, and `Δy_j = 0`,
`newExpRelBound 0 μHat y_j 0 0 = 0`. -/
@[simp, grind =]
theorem newExpRelBound_zero (μHat y_j : ℝ) :
    newExpRelBound 0 μHat y_j 0 0 = 0 := by
  rw [newExpRelBound_def]
  norm_num

private lemma abs_exp_mul_sub_one_le (γ E δExp P : ℝ)
    (hγ : 0 ≤ γ) (hE : 0 ≤ E) (hδ : |δExp| ≤ E) (hPlo : 1 - γ ≤ P) (hPhi : P ≤ 1 + γ) :
    |Real.exp δExp * P - 1| ≤ (1 + γ) * Real.exp E - 1 := by
  have hexp_pos : 0 < Real.exp δExp := Real.exp_pos δExp
  have hexp_hi : Real.exp δExp ≤ Real.exp E := Real.exp_le_exp.mpr (le_trans (le_abs_self δExp) hδ)
  have hexp_E_ge : 1 ≤ Real.exp E := Real.one_le_exp hE
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · by_cases hP : 0 ≤ P
    · have hmul : Real.exp δExp * P ≤ Real.exp E * (1 + γ) :=
        mul_le_mul hexp_hi hPhi hP (by positivity)
      linarith
    · have hneg : Real.exp δExp * P ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hexp_pos.le (le_of_not_ge hP)
      have hge : 1 ≤ (1 + γ) * Real.exp E := by nlinarith
      linarith
  · have hP_mul : Real.exp δExp * (1 - γ) ≤ Real.exp δExp * P :=
      mul_le_mul_of_nonneg_left hPlo hexp_pos.le
    by_cases h1γ : 0 ≤ 1 - γ
    · have hexp_lo : Real.exp (-E) ≤ Real.exp δExp :=
        Real.exp_le_exp.mpr (neg_le_of_abs_le hδ)
      have hmul_lo : Real.exp (-E) * (1 - γ) ≤ Real.exp δExp * (1 - γ) :=
        mul_le_mul_of_nonneg_right hexp_lo h1γ
      have hadd1 : 1 + E ≤ Real.exp E := by linarith [Real.add_one_le_exp E]
      have hadd2 : 1 - E ≤ Real.exp (-E) := by linarith [Real.add_one_le_exp (-E)]
      have hexp_diff : 0 ≤ Real.exp E - Real.exp (-E) :=
        sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
      have hγ_mul : 0 ≤ γ * (Real.exp E - Real.exp (-E)) := mul_nonneg hγ hexp_diff
      linarith
    · have h1γ_lt : 1 - γ ≤ 0 := le_of_not_ge h1γ
      have hmul_lo : Real.exp E * (1 - γ) ≤ Real.exp δExp * (1 - γ) :=
        mul_le_mul_of_nonpos_right hexp_hi h1γ_lt
      linarith

/-- Forward rounding error bound for computing $\hat{\alpha} s_i$ in precision `u_α`: under
`FloatingPoint.IsFloatRound u_α` steps for `μ - μFl`, `Real.exp dFl`, `eFl * ω`, and `αFl * s_i`,
with `0 ≤ μHat - μ`, `|μFl - μHat| ≤ ΔμHat`, `0 ≤ u_α`, `3 * u_α < 1`, `0 ≤ αHat`, `0 ≤ s_i`,
and `αHat = Real.exp (μ - μHat) * ω`, we have
`|zFl - αHat * s_i| ≤ (αHat * s_i) * alphaScaledRelBound u_α μ μHat ΔμHat`. -/
theorem abs_fl_alpha_mul_s_sub_le {u_α μ μHat μFl ΔμHat ω αHat s_i dFl eFl αFl zFl : ℝ}
    (hμ : 0 ≤ μHat - μ) (hΔμ : |μFl - μHat| ≤ ΔμHat)
    (hu : 0 ≤ u_α) (h3u : 3 * u_α < 1)
    (hα_nn : 0 ≤ αHat) (hs_nn : 0 ≤ s_i)
    (hα_eq : αHat = Real.exp (μ - μHat) * ω)
    (hd : FloatingPoint.IsFloatRound u_α (μ - μFl) dFl)
    (he : FloatingPoint.IsFloatRound u_α (Real.exp dFl) eFl)
    (hα : FloatingPoint.IsFloatRound u_α (eFl * ω) αFl)
    (hz : FloatingPoint.IsFloatRound u_α (αFl * s_i) zFl) :
    |zFl - αHat * s_i| ≤ (αHat * s_i) * alphaScaledRelBound u_α μ μHat ΔμHat := by
  rcases (FloatingPoint.isFloatRound_iff _ _ _).mp hd with ⟨δ₁, hδ₁, rfl⟩
  rcases (FloatingPoint.isFloatRound_iff _ _ _).mp he with ⟨δ₂, hδ₂, rfl⟩
  rcases (FloatingPoint.isFloatRound_iff _ _ _).mp hα with ⟨δ₃, hδ₃, rfl⟩
  rcases (FloatingPoint.isFloatRound_iff _ _ _).mp hz with ⟨δ₄, hδ₄, rfl⟩
  have hΔμ_nn : 0 ≤ ΔμHat := le_trans (abs_nonneg _) hΔμ
  set E : ℝ := u_α * (μHat - μ + ΔμHat) + ΔμHat
  have hE_nn : 0 ≤ E := by positivity
  set δExp : ℝ := (μ - μFl) * (1 + δ₁) - (μ - μHat)
  have hδExp_eq : δExp = (μ - μHat) * δ₁ + (μHat - μFl) * (1 + δ₁) := by dsimp [δExp]; ring
  have h1δ₁ : |1 + δ₁| ≤ 1 + u_α := by
    calc |1 + δ₁| ≤ |1| + |δ₁| := abs_add_le 1 δ₁
      _ = 1 + |δ₁| := by simp
      _ ≤ 1 + u_α := by linarith
  have h1 : |μ - μHat| = μHat - μ := by rw [abs_sub_comm, abs_of_nonneg hμ]
  have h2 : |μHat - μFl| ≤ ΔμHat := by rwa [abs_sub_comm]
  have hδExp_le : |δExp| ≤ E := by
    rw [hδExp_eq]
    calc |(μ - μHat) * δ₁ + (μHat - μFl) * (1 + δ₁)|
        ≤ |(μ - μHat) * δ₁| + |(μHat - μFl) * (1 + δ₁)| := abs_add_le _ _
      _ = |μ - μHat| * |δ₁| + |μHat - μFl| * |1 + δ₁| := by rw [abs_mul, abs_mul]
      _ ≤ (μHat - μ) * u_α + ΔμHat * (1 + u_α) := by rw [h1]; gcongr
      _ = E := by dsimp [E]; ring
  let δVec : Fin 3 → ℝ := ![δ₂, δ₃, δ₄]
  have hδVec : ∀ k ∈ (Finset.univ : Finset (Fin 3)), |δVec k| ≤ u_α := by
    intro k _
    fin_cases k <;> simpa [δVec] using ‹_›
  have hprod_sub := FloatingPoint.abs_prod_one_add_sub_one_le Finset.univ δVec hu hδVec
  have hprod_eq : ∏ k : Fin 3, (1 + δVec k) = (1 + δ₂) * (1 + δ₃) * (1 + δ₄) := by
    rw [Fin.prod_univ_three]; simp [δVec, mul_assoc]
  have hgamma_le := one_add_pow_sub_one_le_gammaFactor hu h3u
  simp only [Finset.card_fin] at hprod_sub
  rw [hprod_eq] at hprod_sub
  have hP_abs : |(1 + δ₂) * (1 + δ₃) * (1 + δ₄) - 1| ≤ gammaFactor 3 u_α :=
    le_trans hprod_sub hgamma_le
  obtain ⟨hPhi, hPlo⟩ := abs_sub_le_iff.mp hP_abs
  have hcore := abs_exp_mul_sub_one_le (gammaFactor 3 u_α) E δExp
    ((1 + δ₂) * (1 + δ₃) * (1 + δ₄)) (gammaFactor_nonneg hu h3u) hE_nn hδExp_le
    (by linarith) (by linarith)
  have hzFl_eq : (Real.exp ((μ - μFl) * (1 + δ₁)) * (1 + δ₂) * ω * (1 + δ₃)) * s_i * (1 + δ₄) -
      αHat * s_i =
      (αHat * s_i) * (Real.exp δExp * ((1 + δ₂) * (1 + δ₃) * (1 + δ₄)) - 1) := by
    have hexp_split : Real.exp ((μ - μFl) * (1 + δ₁)) = Real.exp (μ - μHat) * Real.exp δExp := by
      rw [← Real.exp_add]; congr 1; dsimp [δExp]; ring
    rw [hα_eq, hexp_split]; ring
  rw [hzFl_eq, abs_mul, abs_of_nonneg (mul_nonneg hα_nn hs_nn)]
  exact mul_le_mul_of_nonneg_left hcore (mul_nonneg hα_nn hs_nn)

/-- Forward rounding error bound for computing $\hat{e}_j = \exp(y_j - \hat{\mu})$ in precision
`u_e`: under `FloatingPoint.IsFloatRound u_e` steps for `yFl_j - μFl` and `Real.exp dFl`, with
`0 ≤ μHat - y_j`, `|yFl_j - y_j| ≤ Δy_j`, `|μFl - μHat| ≤ ΔμHat`, `0 ≤ u_e`, and `u_e < 1`,
we have
`|eFl - Real.exp (y_j - μHat)| ≤ Real.exp (y_j - μHat) * newExpRelBound u_e μHat y_j ΔμHat Δy_j`.
-/
theorem abs_fl_newExp_sub_le {u_e μHat y_j yFl_j μFl ΔμHat Δy_j dFl eFl : ℝ}
    (hy : 0 ≤ μHat - y_j) (hΔy : |yFl_j - y_j| ≤ Δy_j) (hΔμ : |μFl - μHat| ≤ ΔμHat)
    (hu : 0 ≤ u_e) (hu1 : u_e < 1)
    (hd : FloatingPoint.IsFloatRound u_e (yFl_j - μFl) dFl)
    (he : FloatingPoint.IsFloatRound u_e (Real.exp dFl) eFl) :
    |eFl - Real.exp (y_j - μHat)| ≤
      Real.exp (y_j - μHat) * newExpRelBound u_e μHat y_j ΔμHat Δy_j := by
  rcases (FloatingPoint.isFloatRound_iff _ _ _).mp hd with ⟨δ₁, hδ₁, rfl⟩
  rcases (FloatingPoint.isFloatRound_iff _ _ _).mp he with ⟨δ₂, hδ₂, rfl⟩
  have hΔy_nn : 0 ≤ Δy_j := le_trans (abs_nonneg _) hΔy
  have hΔμ_nn : 0 ≤ ΔμHat := le_trans (abs_nonneg _) hΔμ
  set E : ℝ := u_e * (μHat - y_j + ΔμHat + Δy_j) + ΔμHat + Δy_j
  have hE_nn : 0 ≤ E := by positivity
  set δExp : ℝ := (yFl_j - μFl) * (1 + δ₁) - (y_j - μHat)
  have hδExp_eq : δExp = (y_j - μHat) * δ₁ + ((yFl_j - y_j) - (μFl - μHat)) * (1 + δ₁) := by
    dsimp [δExp]; ring
  have h1δ₁ : |1 + δ₁| ≤ 1 + u_e := by
    calc |1 + δ₁| ≤ |1| + |δ₁| := abs_add_le 1 δ₁
      _ = 1 + |δ₁| := by simp
      _ ≤ 1 + u_e := by linarith
  have hdiff_le : |(yFl_j - y_j) - (μFl - μHat)| ≤ Δy_j + ΔμHat :=
    le_trans (abs_sub _ _) (add_le_add hΔy hΔμ)
  have h1 : |y_j - μHat| = μHat - y_j := by rw [abs_sub_comm, abs_of_nonneg hy]
  have hδExp_le : |δExp| ≤ E := by
    rw [hδExp_eq]
    calc |(y_j - μHat) * δ₁ + ((yFl_j - y_j) - (μFl - μHat)) * (1 + δ₁)|
        ≤ |(y_j - μHat) * δ₁| + |((yFl_j - y_j) - (μFl - μHat)) * (1 + δ₁)| := abs_add_le _ _
      _ = |y_j - μHat| * |δ₁| + |(yFl_j - y_j) - (μFl - μHat)| * |1 + δ₁| := by
          rw [abs_mul, abs_mul]
      _ ≤ (μHat - y_j) * u_e + (Δy_j + ΔμHat) * (1 + u_e) := by rw [h1]; gcongr
      _ = E := by dsimp [E]; ring
  have h1u_nn : 0 ≤ 1 - u_e := (sub_pos.mpr hu1).le
  obtain ⟨hδ₂_lo, hδ₂_hi⟩ := abs_le.mp hδ₂
  have hP_nn : 0 ≤ 1 + δ₂ := by linarith
  have hexp_pos : 0 < Real.exp δExp := Real.exp_pos δExp
  have hexp_hi : Real.exp δExp ≤ Real.exp E :=
    Real.exp_le_exp.mpr (le_trans (le_abs_self δExp) hδExp_le)
  have hexp_lo : Real.exp (-E) ≤ Real.exp δExp :=
    Real.exp_le_exp.mpr (neg_le_of_abs_le hδExp_le)
  have hadd1 : 1 + E ≤ Real.exp E := by linarith [Real.add_one_le_exp E]
  have hadd2 : 1 - E ≤ Real.exp (-E) := by linarith [Real.add_one_le_exp (-E)]
  have hexp_diff : 0 ≤ Real.exp E - Real.exp (-E) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
  have hu_diff : 0 ≤ u_e * (Real.exp E - Real.exp (-E)) := mul_nonneg hu hexp_diff
  have hmul_hi : Real.exp δExp * (1 + δ₂) ≤ Real.exp E * (1 + u_e) :=
    mul_le_mul hexp_hi (by linarith) hP_nn (by positivity)
  have hmul_lo : Real.exp (-E) * (1 - u_e) ≤ Real.exp δExp * (1 + δ₂) :=
    mul_le_mul hexp_lo (by linarith) h1u_nn hexp_pos.le
  have hcore : |Real.exp δExp * (1 + δ₂) - 1| ≤ newExpRelBound u_e μHat y_j ΔμHat Δy_j := by
    rw [newExpRelBound_def, abs_sub_le_iff]; constructor <;> linarith
  have heFl_eq : Real.exp ((yFl_j - μFl) * (1 + δ₁)) * (1 + δ₂) - Real.exp (y_j - μHat) =
      Real.exp (y_j - μHat) * (Real.exp δExp * (1 + δ₂) - 1) := by
    have hexp_split : Real.exp ((yFl_j - μFl) * (1 + δ₁)) =
        Real.exp (y_j - μHat) * Real.exp δExp := by
      rw [← Real.exp_add]; congr 1; dsimp [δExp]; ring
    rw [hexp_split]; ring
  rw [heFl_eq, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left hcore (Real.exp_pos _).le

/-- Non-asymptotic first-order plus quadratic remainder perturbation bound for `l1Normalize`
under block-structured relative input errors `wHat = Fin.append (fun _ ↦ w₀) w`. -/
theorem eta_fl_perturbation_bound {n m : ℕ} {z zFl : Fin (n + m) → ℝ}
    {w₀ : ℝ} {w : Fin m → ℝ} {W : ℝ}
    (hz : ∀ k, 0 < z k)
    (hw : ∀ k, |zFl k - z k| ≤ z k * Fin.append (fun _ : Fin n ↦ w₀) w k)
    (hW : ∀ k, Fin.append (fun _ : Fin n ↦ w₀) w k ≤ W)
    (hW1 : W < 1) (l : Fin (n + m)) :
    |l1Normalize zFl l - l1Normalize z l| ≤
      ∑ k : Fin (n + m),
        |l1NormalizeJacobian z l k * z k| * Fin.append (fun _ : Fin n ↦ w₀) w k +
        (W / (1 - W)) *
          ∑ k : Fin (n + m),
            |((if l = k then (1 : ℝ) else 0) - l1Normalize z l) * l1Normalize z k| *
              Fin.append (fun _ : Fin n ↦ w₀) w k := by
  let wHat : Fin (n + m) → ℝ := Fin.append (fun _ : Fin n ↦ w₀) w
  have hbase := abs_l1Normalize_sub_le_first_order_add_sq hz hw hW hW1 l
  have hfirst : |∑ k : Fin (n + m), l1NormalizeJacobian z l k * (zFl k - z k)| ≤
      ∑ k : Fin (n + m), |l1NormalizeJacobian z l k * z k| * wHat k := by
    calc |∑ k : Fin (n + m), l1NormalizeJacobian z l k * (zFl k - z k)|
        ≤ ∑ k : Fin (n + m), |l1NormalizeJacobian z l k * (zFl k - z k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin (n + m), |l1NormalizeJacobian z l k| * |zFl k - z k| :=
          Finset.sum_congr rfl fun k _ ↦ abs_mul _ _
      _ ≤ ∑ k : Fin (n + m), |l1NormalizeJacobian z l k| * (z k * wHat k) :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hw k) (abs_nonneg _)
      _ = ∑ k : Fin (n + m), |l1NormalizeJacobian z l k * z k| * wHat k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [abs_mul, abs_of_pos (hz k), mul_assoc]
  exact le_trans hbase (add_le_add hfirst le_rfl)

/-- Asymptotic $O(W)$ and $O(W^2)$ perturbation rates for `l1Normalize` under relative
perturbation bounds `|zFl W k - z k| ≤ z k * W` as $W \to 0^+$. -/
theorem eta_fl_perturbation_isBigO {n m : ℕ} {z : Fin (n + m) → ℝ}
    (hz : ∀ k, 0 < z k) {zFl : ℝ → Fin (n + m) → ℝ}
    (hzFl : ∀ᶠ W in 𝓝[>] (0 : ℝ), ∀ k, |zFl W k - z k| ≤ z k * W)
    (l : Fin (n + m)) :
    (fun W ↦ l1Normalize (zFl W) l - l1Normalize z l) =O[𝓝[>] 0] id ∧
    (fun W ↦ l1Normalize (zFl W) l - l1Normalize z l -
      ∑ k : Fin (n + m), l1NormalizeJacobian z l k * (zFl W k - z k))
      =O[𝓝[>] 0] (fun W ↦ W ^ 2) :=
  ⟨isBigO_l1Normalize_sub hz hzFl l, isBigO_l1Normalize_sub_first_order hz hzFl l⟩

/-- Running-maximum rounding error bound: when `μHat = max μ y_c`, `μFlHat = max μ yFl_c`,
`|yFl_c - y_c| ≤ Δy_c`, and `0 ≤ Δy_c`, we have
`|μFlHat - μHat| ≤ if μ ≥ max y_c yFl_c then 0 else Δy_c`. -/
theorem abs_fl_muHat_sub_le {μ y_c yFl_c Δy_c : ℝ}
    (hΔy : |yFl_c - y_c| ≤ Δy_c) (hΔy_nn : 0 ≤ Δy_c) :
    |max μ yFl_c - max μ y_c| ≤ if μ ≥ max y_c yFl_c then 0 else Δy_c := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hΔy
  split_ifs with h
  · have hy : y_c ≤ μ := le_trans (le_max_left _ _) h
    have hyFl : yFl_c ≤ μ := le_trans (le_max_right _ _) h
    rw [max_eq_left hyFl, max_eq_left hy, sub_self, abs_zero]
  · rcases le_total μ yFl_c with h1 | h1 <;> rcases le_total μ y_c with h2 | h2
    · rw [max_eq_right h1, max_eq_right h2, abs_le]; exact ⟨hlo, hhi⟩
    · rw [max_eq_right h1, max_eq_left h2, abs_le]; constructor <;> linarith
    · rw [max_eq_left h1, max_eq_right h2, abs_le]; constructor <;> linarith
    · rw [max_eq_left h1, max_eq_left h2, sub_self, abs_zero]; exact hΔy_nn

/-- Vector-supremum form of the running-maximum rounding error bound: when `c : Fin m` attains both
`max_j y_j` and `max_j yFl_j` (`hm : 0 < m`),
`|max μ (Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ yFl) -
  max μ (Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ y)| ≤
  if μ ≥ max (y c) (yFl c) then 0 else Δy_c`. -/
theorem abs_fl_sup'_muHat_sub_le {m : ℕ} (hm : 0 < m) (μ : ℝ) (y yFl : Fin m → ℝ) (c : Fin m)
    (hy_max : ∀ j, y j ≤ y c) (hyFl_max : ∀ j, yFl j ≤ yFl c)
    {Δy_c : ℝ} (hΔy : |yFl c - y c| ≤ Δy_c) (hΔy_nn : 0 ≤ Δy_c) :
    |max μ (Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ yFl) -
      max μ (Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ y)| ≤
      if μ ≥ max (y c) (yFl c) then 0 else Δy_c := by
  have hy_eq : Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ y = y c :=
    le_antisymm (Finset.sup'_le _ _ fun j _ ↦ hy_max j) (Finset.le_sup' y (Finset.mem_univ c))
  have hyFl_eq : Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ yFl = yFl c :=
    le_antisymm (Finset.sup'_le _ _ fun j _ ↦ hyFl_max j)
      (Finset.le_sup' yFl (Finset.mem_univ c))
  rw [hy_eq, hyFl_eq]
  exact abs_fl_muHat_sub_le hΔy hΔy_nn

end FloatingPointInputRounding

end Papers.arxiv_2609_39361
