module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aadyot Bhatnagar, Huan Wang, Caiming Xiong,
   Yu Bai, "Improved Online Conformal Prediction via Strongly Adaptive Online Learning",
   arXiv:2302.07869 (v1), https://arxiv.org/abs/2302.07869. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07869.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Scale-Free OGD Regret, Grouping Lemma, Coverage, and Trivial Algorithm (`arXiv:2302.07869v1`)

Formalizes all SF-OGD (`alg:ogd`) results and the trivial coverage example from `basics.tex`,
`theory.tex`, and `proofs.tex`:

1. **`lem:bounded_iterates_ogd`** (`basics.tex:7-30`):
   Bounded iterates `ŝ_t ∈ [-η, D + η]` for all `t ≥ 1` whenever `S_t ∈ [0, D]` and
   `ŝ_1 ∈ [-η, D + η]`.
2. **`prop:ogd_regret`** (`basics.tex:35-58`):
   Anytime regret bound proved from scratch (extending Orabona–Pál 2018 Theorem 2 cleanly to all
   `ŝ_1 ∈ [-η, D + η]` as needed by SAOCP experts, not only `ŝ_1 ∈ [0, D]`):
   `Reg(T) ≤ (η + (D + η)^2 / (2η)) * √(∑_{t=1}^T (∇ℓ^{(t)}(ŝ_t))^2)`, specializing at
   `η = D / √3` to `(√3 + 1) * D * √(∑_{t=1}^T (∇ℓ^{(t)}(ŝ_t))^2) ≤ (√3 + 1) * D * √T`.
3. **`lem:sqrt_sum`** (`proofs.tex:91-146`):
   Sharp grouping lemma for normalized gradient sequences, stated both in the paper's `c ≤ |a_t|
   ≤ 1` generality (note: for `pinballGrad` we have `c = min α (1 - α)`, repairing `|err_t - α|
   ≥ α` for `α > 1/2`) and specialized to `thm:ogd_coverage`.
4. **`thm:ogd_coverage`** (`theory.tex:59-62`, `proofs.tex:69-88`):
   `Err(T) ≤ 2 * ((D + 3η) / η + (min α (1 - α))⁻¹ ^ 2 * log T) * T^(-1/4)` (repaired from
   `α⁻²`, matching the exact bound `α⁻²` whenever `α ≤ 1/2`).
5. **`appendix:trivial_alg`** (`basics.tex:62-99`):
   Block-constant trivial algorithm achieving `Err(T) ≤ 1 / T` (for `0 < S_t ≤ D`) while
   suffering `Reg(T) ≥ min α (1 - α) * (D / 2) * T` on `S_t = D / 2` (equals `α (1 - α) D T`
   up to floor rounding, which can dip below `α (1 - α) D T` when `α > 1 / 2` at `basics.tex:97`).

All declarations live strictly in `namespace Papers.arxiv_2302_07869`.
-/

namespace Papers.arxiv_2302_07869

public section

open scoped BigOperators

/-! ### 1. Bounded Iterates for SF-OGD (`lem:bounded_iterates_ogd`) -/

section BoundedIterates

private lemma sfogdPredRel_step_le (α η sInit : ℝ) (hη : 0 < η)
    (S : ℕ → ℝ) (t₀ n : ℕ) :
    |sfogdPredRel α η sInit S t₀ (n + 1) - sfogdPredRel α η sInit S t₀ n| ≤ η := by
  rw [sfogdPredRel_succ]
  dsimp only
  split_ifs with hgsq
  · rw [sub_self, abs_zero]; exact hη.le
  · have hpos : 0 < sfogdGradSqRel α η sInit S t₀ (n + 1) :=
      lt_of_le_of_ne (sfogdGradSqRel_nonneg _ _ _ _ _ _) (Ne.symm hgsq)
    set g := pinballGrad α (S (t₀ + n)) (sfogdPredRel α η sInit S t₀ n)
    have hg_sq_le : g ^ 2 ≤ sfogdGradSqRel α η sInit S t₀ (n + 1) := by
      rw [sfogdGradSqRel_succ]
      linarith [sfogdGradSqRel_nonneg α η sInit S t₀ n]
    have hratio : |g| / Real.sqrt (sfogdGradSqRel α η sInit S t₀ (n + 1)) ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.mpr hpos)]
      exact Real.abs_le_sqrt hg_sq_le
    rw [show sfogdPredRel α η sInit S t₀ n - η * g /
        Real.sqrt (sfogdGradSqRel α η sInit S t₀ (n + 1)) -
        sfogdPredRel α η sInit S t₀ n = -(η * (g / Real.sqrt _)) by ring]
    rw [abs_neg, abs_mul, abs_of_pos hη, abs_div,
      abs_of_pos (Real.sqrt_pos.mpr hpos)]
    exact mul_le_of_le_one_right hη.le hratio

/-- **Lemma (`lem:bounded_iterates_ogd`)**: If `S_{t₀ + j} ∈ [0, D]` for all `j < n`,
`α ∈ [0, 1]`, `η > 0`, and `sInit ∈ [-η, D + η]`,
then `sfogdPredRel α η sInit S t₀ n ∈ [-η, D + η]`. -/
theorem sfogdPredRel_mem_Icc {α D η sInit : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hη : 0 < η)
    {S : ℕ → ℝ} {t₀ n : ℕ} (hS : ∀ j < n, S (t₀ + j) ∈ Set.Icc 0 D)
    (hInit : sInit ∈ Set.Icc (-η) (D + η)) :
    sfogdPredRel α η sInit S t₀ n ∈ Set.Icc (-η) (D + η) := by
  induction n with
  | zero => simpa using hInit
  | succ k ih =>
    have hSk : ∀ j < k, S (t₀ + j) ∈ Set.Icc 0 D := fun j hj ↦ hS j (Nat.lt_succ_of_lt hj)
    have hk := ih hSk
    have hSk_curr := hS k (Nat.lt_succ_self k)
    have hstep := sfogdPredRel_step_le α η sInit hη S t₀ k
    set x := sfogdPredRel α η sInit S t₀ k
    set y := sfogdPredRel α η sInit S t₀ (k + 1)
    have hdiff : -η ≤ y - x ∧ y - x ≤ η := abs_le.mp hstep
    constructor
    · by_cases hx0 : x < 0
      · have hlt : x < S (t₀ + k) := lt_of_lt_of_le hx0 hSk_curr.1
        have hg : pinballGrad α (S (t₀ + k)) x = -(1 - α) := pinballGrad_of_lt hlt
        rw [show y = sfogdPredRel α η sInit S t₀ (k + 1) from rfl, sfogdPredRel_succ]
        dsimp only
        split_ifs with hgsq
        · exact hk.1
        · have hsqrt_nn : 0 ≤ Real.sqrt (sfogdGradSqRel α η sInit S t₀ (k + 1)) :=
            Real.sqrt_nonneg _
          have hsub_nn : 0 ≤ -(η * pinballGrad α (S (t₀ + k)) x /
              Real.sqrt (sfogdGradSqRel α η sInit S t₀ (k + 1))) := by
            rw [hg, show -(η * -(1 - α) /
                Real.sqrt (sfogdGradSqRel α η sInit S t₀ (k + 1))) =
                η * (1 - α) /
                Real.sqrt (sfogdGradSqRel α η sInit S t₀ (k + 1)) by ring]
            exact div_nonneg (mul_nonneg hη.le (sub_nonneg.mpr hα1)) hsqrt_nn
          linarith [hk.1]
      · linarith [not_lt.mp hx0, hdiff.1]
    · by_cases hxD : D < x
      · have hle : S (t₀ + k) ≤ x := hSk_curr.2.trans hxD.le
        have hg : pinballGrad α (S (t₀ + k)) x = α := pinballGrad_of_le hle
        rw [show y = sfogdPredRel α η sInit S t₀ (k + 1) from rfl, sfogdPredRel_succ]
        dsimp only
        split_ifs with hgsq
        · exact hk.2
        · have hsqrt_nn : 0 ≤ Real.sqrt (sfogdGradSqRel α η sInit S t₀ (k + 1)) :=
            Real.sqrt_nonneg _
          have hterm_nn : 0 ≤ η * pinballGrad α (S (t₀ + k)) x /
              Real.sqrt (sfogdGradSqRel α η sInit S t₀ (k + 1)) := by
            rw [hg]
            exact div_nonneg (mul_nonneg hη.le hα0) hsqrt_nn
          linarith [hk.2]
      · linarith [not_lt.mp hxD, hdiff.2]

/-- Standalone `lem:bounded_iterates_ogd`: for `S_t ∈ [0, D]` (`1 ≤ t ≤ T`) and
`ŝ_1 ∈ [-η, D + η]`, `sfogdPred α η sInit S t ∈ [-η, D + η]` for `1 ≤ t ≤ T`. -/
theorem lem_bounded_iterates_ogd {α D η sInit : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hη : 0 < η)
    {S : ℕ → ℝ} {T : ℕ} (hS : ∀ t ∈ Finset.Icc 1 T, S t ∈ Set.Icc 0 D)
    (hInit : sInit ∈ Set.Icc (-η) (D + η)) {t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    sfogdPred α η sInit S t ∈ Set.Icc (-η) (D + η) := by
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
  refine sfogdPredRel_mem_Icc hα0 hα1 hη (fun j hj ↦ hS (1 + j) ?_) hInit
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

end BoundedIterates

/-! ### 2. Anytime Regret Bound for SF-OGD (`prop:ogd_regret`, Orabona–Pál 2018 Thm 2) -/

section OGDRegret

/-- AdaGrad-Norm step sum bound allowing arbitrary nonnegative terms (including initial zero
denominators): `∑_{j < n} a j / √(∑_{i ≤ j} a i) ≤ 2 * √(∑_{j < n} a j)` where `0 / √0 = 0`. -/
theorem sum_range_div_sqrt_partialSum_le {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) (n : ℕ) :
    ∑ j ∈ Finset.range n,
      (if ∑ i ∈ Finset.range (j + 1), a i = 0 then 0
       else a j / Real.sqrt (∑ i ∈ Finset.range (j + 1), a i)) ≤
      2 * Real.sqrt (∑ j ∈ Finset.range n, a j) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    set Sprev : ℝ := ∑ j ∈ Finset.range k, a j
    set Scurr : ℝ := ∑ j ∈ Finset.range (k + 1), a j
    have hSprev : 0 ≤ Sprev := Finset.sum_nonneg fun j _ ↦ ha j
    have hScurr_eq : Scurr = Sprev + a k := Finset.sum_range_succ a k
    have hScurr : 0 ≤ Scurr := by linarith [ha k]
    split_ifs with h0
    · have hle : Real.sqrt Sprev ≤ Real.sqrt Scurr := Real.sqrt_le_sqrt (by linarith [ha k])
      linarith
    · have hpos : 0 < Scurr := lt_of_le_of_ne hScurr (Ne.symm h0)
      have hsqrt_pos : 0 < Real.sqrt Scurr := Real.sqrt_pos.mpr hpos
      have hdiff : Scurr - Sprev = a k := by linarith [hScurr_eq]
      have hstep : a k / Real.sqrt Scurr ≤ 2 * (Real.sqrt Scurr - Real.sqrt Sprev) := by
        rw [div_le_iff₀ hsqrt_pos]
        have hsq : Scurr - Sprev = (Real.sqrt Scurr - Real.sqrt Sprev) *
            (Real.sqrt Scurr + Real.sqrt Sprev) := by
          nlinarith [Real.sq_sqrt hSprev, Real.sq_sqrt hScurr]
        have hsub_nn : 0 ≤ Real.sqrt Scurr - Real.sqrt Sprev :=
          sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith [ha k]))
        nlinarith [Real.sqrt_nonneg Sprev]
      linarith

/-- One-step OGD quadratic potential identity for `ŝ_{n+1} = ŝ_n - step * g` with `step > 0`. -/
private lemma sq_sub_step_eq {x xNext s g step : ℝ} (hstep : 0 < step)
    (hx : xNext = x - step * g) :
    g * (x - s) = (1 / (2 * step)) * ((x - s) ^ 2 - (xNext - s) ^ 2) + (step / 2) * g ^ 2 := by
  subst hx
  have hne : step ≠ 0 := hstep.ne'
  field_simp [hne]
  ring

/-- Core Orabona–Pál (2018 Theorem 2) regret bound for SF-OGD over `n` rounds `[t₀, t₀ + n - 1]`
starting at any `sInit ∈ [-η, D + η]`:
`∑_{j < n} (ℓ^{(t₀+j)}(ŝ_{t₀+j}) - ℓ^{(t₀+j)}(sStar)) ≤ (η + (D + η)^2 / (2η)) * √(∑ g_j^2)`
for every `sStar ∈ [0, D]`. -/
theorem sfogdPredRel_regret_bound {α D η sInit : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hη : 0 < η) {S : ℕ → ℝ} {t₀ n : ℕ}
    (hS : ∀ j < n, S (t₀ + j) ∈ Set.Icc 0 D)
    (hInit : sInit ∈ Set.Icc (-η) (D + η)) {sStar : ℝ} (hsStar : sStar ∈ Set.Icc 0 D) :
    ∑ j ∈ Finset.range n,
      (pinballLoss α (S (t₀ + j)) (sfogdPredRel α η sInit S t₀ j) -
        pinballLoss α (S (t₀ + j)) sStar) ≤
      (η + (D + η) ^ 2 / (2 * η)) *
        Real.sqrt (sfogdGradSqRel α η sInit S t₀ n) := by
  let x : ℕ → ℝ := sfogdPredRel α η sInit S t₀
  let Gsq : ℕ → ℝ := sfogdGradSqRel α η sInit S t₀
  let g : ℕ → ℝ := fun j ↦ pinballGrad α (S (t₀ + j)) (x j)
  have hx_mem : ∀ j ≤ n, x j ∈ Set.Icc (-η) (D + η) := fun j hj ↦
    sfogdPredRel_mem_Icc hα0 hα1 hη (fun i hi ↦ hS i (lt_of_lt_of_le hi hj)) hInit
  have hdist_sq : ∀ j ≤ n, (x j - sStar) ^ 2 ≤ (D + η) ^ 2 := fun j hj ↦ by
    have hxj := hx_mem j hj
    have hlo : -(D + η) ≤ x j - sStar := by linarith [hxj.1, hsStar.2]
    have hhi : x j - sStar ≤ D + η := by linarith [hxj.2, hsStar.1]
    have habs : |x j - sStar| ≤ D + η := abs_le.mpr ⟨hlo, hhi⟩
    rw [← sq_abs (x j - sStar)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  -- First, handle the subgradient sum bound via telescoping √Gsq_{j+1} - √Gsq_j:
  -- ∑_{j < n} g_j (x_j - s*) ≤ (D+η)^2 / (2η) * √Gsq_n + (η/2) * ∑ g_j^2 / √Gsq_{j+1}.
  have hGsq_eq : ∀ j, Gsq j = ∑ i ∈ Finset.range j, (g i) ^ 2 :=
    fun j ↦ sfogdGradSqRel_eq_sum α η sInit S t₀ j
  have hGsq_nn : ∀ j, 0 ≤ Gsq j := fun j ↦ sfogdGradSqRel_nonneg α η sInit S t₀ j
  have hGsq_mono : Monotone Gsq := fun i j hij ↦ by
    rw [hGsq_eq, hGsq_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij) fun _ _ _ ↦ sq_nonneg _
  -- Prove by induction on m ≤ n that
  -- ∑_{j < m} g_j (x_j - s*) ≤
  --   (1 / (2η)) * (√Gsq_m * ((D+η)^2 - (x_m - s*)^2)) + (η/2) * ∑ (g_j^2 / √Gsq_{j+1}).
  have htel : ∀ m ≤ n,
      ∑ j ∈ Finset.range m, g j * (x j - sStar) ≤
        (1 / (2 * η)) * (Real.sqrt (Gsq m) * ((D + η) ^ 2 - (x m - sStar) ^ 2)) +
          (η / 2) * ∑ j ∈ Finset.range m,
            (if Gsq (j + 1) = 0 then 0 else (g j) ^ 2 / Real.sqrt (Gsq (j + 1))) := by
    intro m hm
    induction m with
    | zero => simp [Gsq]
    | succ k ih =>
      have hk_le : k ≤ n := Nat.le_of_succ_le hm
      have ih' := ih hk_le
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hnonneg_k : 0 ≤ (D + η) ^ 2 - (x k - sStar) ^ 2 := sub_nonneg.mpr (hdist_sq k hk_le)
      have hsqrt_mono : Real.sqrt (Gsq k) ≤ Real.sqrt (Gsq (k + 1)) :=
        Real.sqrt_le_sqrt (hGsq_mono (Nat.le_succ k))
      by_cases h0 : Gsq (k + 1) = 0
      · have hgk0 : g k = 0 := by
          have h1 : Gsq (k + 1) = Gsq k + (g k) ^ 2 := sfogdGradSqRel_succ _ _ _ _ _ _
          have h2 : (g k) ^ 2 = 0 := by nlinarith [hGsq_nn k, sq_nonneg (g k)]
          exact sq_eq_zero_iff.mp h2
        have hxk_eq : x (k + 1) = x k := by
          dsimp only [x]
          rw [sfogdPredRel_succ]
          dsimp only
          rw [ite_eq_left h0]
        have hGsqk0 : Gsq k = 0 := by
          have := hGsq_mono (Nat.le_succ k)
          linarith [hGsq_nn k]
        rw [ite_eq_left h0, hgk0, zero_mul, add_zero, h0, hxk_eq]
        simpa [Gsq, hGsqk0] using ih'
      · rw [ite_eq_right h0]
        have hpos : 0 < Gsq (k + 1) := lt_of_le_of_ne (hGsq_nn (k + 1)) (Ne.symm h0)
        have hsqrt_pos : 0 < Real.sqrt (Gsq (k + 1)) := Real.sqrt_pos.mpr hpos
        have hstep_pos : 0 < η / Real.sqrt (Gsq (k + 1)) := div_pos hη hsqrt_pos
        have hstep_eq : x (k + 1) = x k - (η / Real.sqrt (Gsq (k + 1))) * g k := by
          dsimp only [x]
          rw [sfogdPredRel_succ]
          dsimp only
          rw [ite_eq_right h0]
          ring
        have hident := sq_sub_step_eq (s := sStar) hstep_pos hstep_eq
        have h1_div : 1 / (2 * (η / Real.sqrt (Gsq (k + 1)))) =
            Real.sqrt (Gsq (k + 1)) / (2 * η) := by
          field_simp [hη.ne', hsqrt_pos.ne']
        have h2_div : (η / Real.sqrt (Gsq (k + 1))) / 2 * (g k) ^ 2 =
            (η / 2) * ((g k) ^ 2 / Real.sqrt (Gsq (k + 1))) := by
          ring
        rw [h1_div, h2_div] at hident
        have hmono_k :
            Real.sqrt (Gsq k) * ((D + η) ^ 2 - (x k - sStar) ^ 2) ≤
              Real.sqrt (Gsq (k + 1)) * ((D + η) ^ 2 - (x k - sStar) ^ 2) :=
          mul_le_mul_of_nonneg_right hsqrt_mono hnonneg_k
        have hdiff_id : (x k - sStar) ^ 2 - (x (k + 1) - sStar) ^ 2 =
            ((D + η) ^ 2 - (x (k + 1) - sStar) ^ 2) - ((D + η) ^ 2 - (x k - sStar) ^ 2) := by
          ring
        have hstep_ineq :
            g k * (x k - sStar) ≤
              (1 / (2 * η)) * (Real.sqrt (Gsq (k + 1)) * ((D + η) ^ 2 - (x (k + 1) - sStar) ^ 2)) -
              (1 / (2 * η)) * (Real.sqrt (Gsq k) * ((D + η) ^ 2 - (x k - sStar) ^ 2)) +
              (η / 2) * ((g k) ^ 2 / Real.sqrt (Gsq (k + 1))) := by
          rw [hident, hdiff_id, show Real.sqrt (Gsq (k + 1)) / (2 * η) *
              (((D + η) ^ 2 - (x (k + 1) - sStar) ^ 2) - ((D + η) ^ 2 - (x k - sStar) ^ 2)) =
              (1 / (2 * η)) * (Real.sqrt (Gsq (k + 1)) * ((D + η) ^ 2 - (x (k + 1) - sStar) ^ 2)) -
              (1 / (2 * η)) * (Real.sqrt (Gsq (k + 1)) * ((D + η) ^ 2 - (x k - sStar) ^ 2)) by ring]
          have hinv_nn : 0 ≤ 1 / (2 * η) := by positivity
          have h1 := mul_le_mul_of_nonneg_left hmono_k hinv_nn
          linarith
        linarith
  have htel_n := htel n le_rfl
  have hnonneg_n : 0 ≤ Real.sqrt (Gsq n) * (x n - sStar) ^ 2 :=
    mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  have hsum_step :
      ∑ j ∈ Finset.range n,
        (if ∑ i ∈ Finset.range (j + 1), (g i) ^ 2 = 0 then 0
         else (g j) ^ 2 / Real.sqrt (∑ i ∈ Finset.range (j + 1), (g i) ^ 2)) ≤
        2 * Real.sqrt (∑ j ∈ Finset.range n, (g j) ^ 2) :=
    sum_range_div_sqrt_partialSum_le (fun j ↦ sq_nonneg (g j)) n
  have hsum_step' :
      ∑ j ∈ Finset.range n,
        (if Gsq (j + 1) = 0 then 0 else (g j) ^ 2 / Real.sqrt (Gsq (j + 1))) ≤
        2 * Real.sqrt (Gsq n) := by
    rw [hGsq_eq n]
    refine hsum_step.trans_eq' (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [hGsq_eq (j + 1)]
  calc ∑ j ∈ Finset.range n,
        (pinballLoss α (S (t₀ + j)) (x j) - pinballLoss α (S (t₀ + j)) sStar)
      ≤ ∑ j ∈ Finset.range n, g j * (x j - sStar) :=
        Finset.sum_le_sum fun j _ ↦ pinballLoss_sub_le_pinballGrad_mul α (S (t₀ + j)) (x j) sStar
    _ ≤ (1 / (2 * η)) * (Real.sqrt (Gsq n) * ((D + η) ^ 2 - (x n - sStar) ^ 2)) +
          (η / 2) * (2 * Real.sqrt (Gsq n)) := by
        have := mul_le_mul_of_nonneg_left hsum_step' (by positivity : 0 ≤ η / 2)
        linarith
    _ ≤ (1 / (2 * η)) * (Real.sqrt (Gsq n) * (D + η) ^ 2) + η * Real.sqrt (Gsq n) := by
        have h1 : Real.sqrt (Gsq n) * ((D + η) ^ 2 - (x n - sStar) ^ 2) ≤
            Real.sqrt (Gsq n) * (D + η) ^ 2 := by linarith [hnonneg_n]
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / (2 * η))
        linarith
    _ = (η + (D + η) ^ 2 / (2 * η)) * Real.sqrt (Gsq n) := by ring

private lemma pinballLoss_clamp_le {α D S sStar : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hS : S ∈ Set.Icc 0 D) :
    pinballLoss α S (min (max sStar 0) D) ≤ pinballLoss α S sStar := by
  have hD : 0 ≤ D := le_trans hS.1 hS.2
  by_cases hs0 : sStar < 0
  · have hcl : min (max sStar 0) D = 0 := by
      rw [max_eq_right hs0.le, min_eq_left hD]
    rw [hcl, pinballLoss_of_lt (lt_of_lt_of_le hs0 hS.1)]
    rcases eq_or_lt_of_le hS.1 with rfl | hSpos
    · simp only [pinballLoss_self, zero_sub]
      nlinarith [sub_nonneg.mpr hα1, hs0.le]
    · rw [pinballLoss_of_lt hSpos]
      have h1 : 0 ≤ 1 - α := sub_nonneg.mpr hα1
      nlinarith
  · have hs0' : 0 ≤ sStar := not_lt.mp hs0
    by_cases hsD : D < sStar
    · have hcl : min (max sStar 0) D = D := by
        rw [max_eq_left hs0', min_eq_right hsD.le]
      rw [hcl, pinballLoss_of_le (hS.2.trans hsD.le), pinballLoss_of_le hS.2]
      exact mul_le_mul_of_nonneg_left (by linarith) hα0
    · have hcl : min (max sStar 0) D = sStar := by
        rw [max_eq_left hs0', min_eq_left (not_lt.mp hsD)]
      rw [hcl]

theorem pinballLoss_sum_ge_min_on_Icc {α D : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hD : 0 ≤ D) {S : ℕ → ℝ} {t₀ n : ℕ} (hS : ∀ j < n, S (t₀ + j) ∈ Set.Icc 0 D)
    (sStar : ℝ) :
    ∃ sComp ∈ Set.Icc 0 D,
      ∑ j ∈ Finset.range n, pinballLoss α (S (t₀ + j)) sComp ≤
        ∑ j ∈ Finset.range n, pinballLoss α (S (t₀ + j)) sStar := by
  refine ⟨min (max sStar 0) D, ⟨le_min (le_max_right _ _) hD, min_le_right _ _⟩, ?_⟩
  exact Finset.sum_le_sum fun j hj ↦ pinballLoss_clamp_le hα0 hα1 (hS j (Finset.mem_range.mp hj))

/-- **Proposition (`prop:ogd_regret`, range form)**: for any `sInit ∈ [-η, D + η]`, `η = D / √3`
with `D > 0`, and `S_{t₀ + j} ∈ [0, D]`, the interval regret over `n` steps against ANY `sStar : ℝ`
is at most `(√3 + 1) * D * √(∑ g_j^2) ≤ (√3 + 1) * D * √n`. -/
theorem prop_ogd_regret_rel {α D sInit : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hD : 0 < D)
    {S : ℕ → ℝ} {t₀ n : ℕ} (hS : ∀ j < n, S (t₀ + j) ∈ Set.Icc 0 D)
    (hInit : sInit ∈ Set.Icc (-(D / Real.sqrt 3)) (D + D / Real.sqrt 3)) (sStar : ℝ) :
    ∑ j ∈ Finset.range n,
      (pinballLoss α (S (t₀ + j)) (sfogdPredRel α (D / Real.sqrt 3) sInit S t₀ j) -
        pinballLoss α (S (t₀ + j)) sStar) ≤
      (Real.sqrt 3 + 1) * D *
        Real.sqrt (sfogdGradSqRel α (D / Real.sqrt 3) sInit S t₀ n) := by
  have hη : 0 < D / Real.sqrt 3 := div_pos hD (Real.sqrt_pos.mpr (by norm_num))
  obtain ⟨sComp, hsComp, hle⟩ := pinballLoss_sum_ge_min_on_Icc hα0 hα1 hD.le hS sStar
  have h1 := sfogdPredRel_regret_bound hα0 hα1 hη hS hInit hsComp
  have hcoef : D / Real.sqrt 3 + (D + D / Real.sqrt 3) ^ 2 / (2 * (D / Real.sqrt 3)) =
      (Real.sqrt 3 + 1) * D := by
    have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    field_simp [hs3, hD.ne']
    nlinarith [hsq3]
  rw [hcoef] at h1
  have hsum_split :
      ∑ j ∈ Finset.range n,
        (pinballLoss α (S (t₀ + j)) (sfogdPredRel α (D / Real.sqrt 3) sInit S t₀ j) -
          pinballLoss α (S (t₀ + j)) sStar) ≤
      ∑ j ∈ Finset.range n,
        (pinballLoss α (S (t₀ + j)) (sfogdPredRel α (D / Real.sqrt 3) sInit S t₀ j) -
          pinballLoss α (S (t₀ + j)) sComp) := by
    simp_rw [Finset.sum_sub_distrib]
    linarith
  exact hsum_split.trans h1

/-- Standalone `prop:ogd_regret` (`basics.tex:35-41`): anytime regret bound for SF-OGD (`alg:ogd`)
with `η = D / √3` and any initialization `ŝ_1 ∈ [-η, D + η]` (including `[0, D]`). -/
theorem prop_ogd_regret {α D sInit : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hD : 0 < D)
    {S : ℕ → ℝ} {T : ℕ} (hS : ∀ t ∈ Finset.Icc 1 T, S t ∈ Set.Icc 0 D)
    (hInit : sInit ∈ Set.Icc (-(D / Real.sqrt 3)) (D + D / Real.sqrt 3)) :
    regret α S (sfogdPred α (D / Real.sqrt 3) sInit S) T ≤
      (Real.sqrt 3 + 1) * D *
        Real.sqrt (sfogdGradSqRel α (D / Real.sqrt 3) sInit S 1 T) ∧
      (Real.sqrt 3 + 1) * D *
        Real.sqrt (sfogdGradSqRel α (D / Real.sqrt 3) sInit S 1 T) ≤
      (Real.sqrt 3 + 1) * D * Real.sqrt T := by
  have hGsq_le : sfogdGradSqRel α (D / Real.sqrt 3) sInit S 1 T ≤ (T : ℝ) := by
    rw [sfogdGradSqRel_eq_sum]
    calc ∑ j ∈ Finset.range T,
          (pinballGrad α (S (1 + j)) (sfogdPredRel α (D / Real.sqrt 3) sInit S 1 j)) ^ 2
        ≤ ∑ _j ∈ Finset.range T, (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hab := abs_pinballGrad_le_one hα0 hα1 (S (1 + j))
            (sfogdPredRel α (D / Real.sqrt 3) sInit S 1 j)
          have hsq1 : |pinballGrad α (S (1 + j))
              (sfogdPredRel α (D / Real.sqrt 3) sInit S 1 j)| ^ 2 ≤ (1 : ℝ) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hab 2
          rw [sq_abs] at hsq1
          linarith
      _ = (T : ℝ) := by simp
  have hsecond :
      (Real.sqrt 3 + 1) * D *
        Real.sqrt (sfogdGradSqRel α (D / Real.sqrt 3) sInit S 1 T) ≤
      (Real.sqrt 3 + 1) * D * Real.sqrt T := by
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hGsq_le) (by positivity)
  refine ⟨?_, hsecond⟩
  rw [regret_def]
  refine ciSup_le fun sStar ↦ ?_
  have hSrel : ∀ j < T, S (1 + j) ∈ Set.Icc 0 D := fun j hj ↦
    hS (1 + j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hrel := prop_ogd_regret_rel hα0 hα1 hD hSrel hInit sStar
  have hidx : intervalRegret α S (sfogdPred α (D / Real.sqrt 3) sInit S) 1 T sStar =
      ∑ j ∈ Finset.range T,
        (pinballLoss α (S (1 + j)) (sfogdPredRel α (D / Real.sqrt 3) sInit S 1 j) -
          pinballLoss α (S (1 + j)) sStar) := by
    rw [intervalRegret_def]
    by_cases hT : T = 0
    · subst hT; simp
    · have hIcc : Finset.Icc 1 (1 + T - 1) =
          (Finset.range T).map ⟨(1 + ·), add_right_injective 1⟩ := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨hx1, hx2⟩
          exact ⟨x - 1, by omega, by omega⟩
        · rintro ⟨j, hj, rfl⟩
          exact ⟨by omega, by omega⟩
      rw [hIcc, Finset.sum_map]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [sfogdPred_def]
  rwa [hidx]

end OGDRegret

/-! ### 3. Grouping Lemma (`lem:sqrt_sum`) and SF-OGD Coverage (`thm:ogd_coverage`) -/

section OGDCoverage

private lemma inv_sqrt_sub_inv_sqrt_le {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    1 / Real.sqrt x - 1 / Real.sqrt (x + y) ≤ y / (2 * x * Real.sqrt x) := by
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsy : 0 < Real.sqrt (x + y) := Real.sqrt_pos.mpr (by linarith)
  have hsq : Real.sqrt x ≤ Real.sqrt (x + y) := Real.sqrt_le_sqrt (by linarith)
  have hdiff : (Real.sqrt (x + y) - Real.sqrt x) * (Real.sqrt (x + y) + Real.sqrt x) = y := by
    nlinarith [Real.sq_sqrt hx.le, Real.sq_sqrt (by linarith : 0 ≤ x + y)]
  have hstep1 : 1 / Real.sqrt x - 1 / Real.sqrt (x + y) =
      (Real.sqrt (x + y) - Real.sqrt x) / (Real.sqrt x * Real.sqrt (x + y)) := by
    field_simp [hsx.ne', hsy.ne']
  have hstep2 : Real.sqrt (x + y) - Real.sqrt x ≤ y / (2 * Real.sqrt x) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [hsq, hdiff]
  calc 1 / Real.sqrt x - 1 / Real.sqrt (x + y)
      = (Real.sqrt (x + y) - Real.sqrt x) / (Real.sqrt x * Real.sqrt (x + y)) := hstep1
    _ ≤ (Real.sqrt (x + y) - Real.sqrt x) / (Real.sqrt x * Real.sqrt x) := by
        refine div_le_div_of_nonneg_left (sub_nonneg.mpr hsq) (by positivity) ?_
        exact mul_le_mul_of_nonneg_left hsq hsx.le
    _ ≤ (y / (2 * Real.sqrt x)) / (Real.sqrt x * Real.sqrt x) :=
        div_le_div_of_nonneg_right hstep2 (by positivity)
    _ = y / (2 * x * Real.sqrt x) := by
        have hxs : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
        field_simp [hsx.ne', hx.ne']
        nlinarith [hxs]

private lemma rpow_three_halves_eq_sqrt_cube {n : ℕ} :
    (n : ℝ) ^ (3 / 2 : ℝ) = Real.sqrt (n : ℝ) ^ 3 := by
  have hnn : (0 : ℝ) ≤ n := by positivity
  have h1 : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
  rw [h1, Real.rpow_add' hnn (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hnn
  calc (n : ℝ) * Real.sqrt (n : ℝ) = Real.sqrt (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) := by rw [hsq]
    _ = Real.sqrt (n : ℝ) ^ 3 := by ring

private lemma sum_sqrt_range_le (n : ℕ) :
    ∑ k ∈ Finset.range n, Real.sqrt k ≤ (2 / 3 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    set u := Real.sqrt (m : ℝ)
    set v := Real.sqrt ((m + 1 : ℕ) : ℝ)
    have hu : 0 ≤ u := Real.sqrt_nonneg _
    have hv : 0 < v := Real.sqrt_pos.mpr (by positivity)
    have huv : u ≤ v := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m)
    have hu2 : u ^ 2 = (m : ℝ) := Real.sq_sqrt (by positivity)
    have hv2 : v ^ 2 = ((m + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
    have hdiff_sq : v ^ 2 - u ^ 2 = 1 := by rw [hu2, hv2]; push_cast; ring
    have hstep : u ≤ (2 / 3 : ℝ) * (v ^ 3 - u ^ 3) := by
      have hdiff : v ^ 3 - u ^ 3 = (v - u) * (v ^ 2 + v * u + u ^ 2) := by ring
      have hdiff1 : (v - u) * (v + u) = 1 := by nlinarith [hdiff_sq]
      nlinarith [mul_nonneg (sub_nonneg.mpr huv) (by nlinarith [hu, hv, huv] :
        0 ≤ 2 * v ^ 2 - u * v - u ^ 2), hdiff, hdiff1]
    have h32_m : (m : ℝ) ^ (3 / 2 : ℝ) = u ^ 3 := rpow_three_halves_eq_sqrt_cube
    have h32_s : ((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) = v ^ 3 := rpow_three_halves_eq_sqrt_cube
    rw [h32_m] at ih
    rw [h32_s]
    linarith

private lemma sum_inv_succ_le_one_add_log (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (1 / (k : ℝ)) ≤ 1 + Real.log (max n 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
        ext x; simp [Finset.mem_Icc]; omega]
      rw [Finset.sum_insert (by simp)]
      have hmax1 : max (m : ℝ) 1 = (m : ℝ) := max_eq_left (by exact_mod_cast hm1)
      have hmax2 : max ((m + 1 : ℕ) : ℝ) 1 = ((m + 1 : ℕ) : ℝ) :=
        max_eq_left (by exact_mod_cast Nat.le_add_left 1 m)
      have hstep : 1 / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
        have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have h := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
        rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at h
        push_cast
        have heq : 1 - (m : ℝ) / ((m : ℝ) + 1) = 1 / ((m : ℝ) + 1) := by
          field_simp [hm1_pos.ne']; ring
        linarith
      rw [hmax1] at ih
      rw [hmax2]
      linarith

/-- **Lemma (`lem:sqrt_sum`)** (`proofs.tex:91-146`), generalized from `α` to an arbitrary lower
bound `c > 0` (`c ≤ |a_t| ≤ 1`). When applied to `a_t = err_t - α`, the tight lower bound is
`c = min α (1 - α)` (`α` only works when `α ≤ 1/2`).
Also proves the exact `proofs.tex:99` form `2 * (M + 1 + c⁻² * log T) * T^(-1/4)` for `T ≥ 1`. -/
theorem lem_sqrt_sum {c M : ℝ} (hc : 0 < c) (_hc1 : c ≤ 1) (hM : 0 ≤ M)
    {a : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T)
    (ha : ∀ t ∈ Finset.Icc 1 T, c ≤ |a t| ∧ |a t| ≤ 1)
    (hsum : ∀ t₀ t_f, t₀ < t_f → t_f ≤ T →
      |∑ t ∈ Finset.Icc (t₀ + 1) t_f,
        a t / Real.sqrt (∑ s ∈ Finset.Icc 1 t, (a s) ^ 2)| ≤ M) :
    |∑ t ∈ Finset.Icc 1 T, a t| / (T : ℝ) ≤
      2 * (M + 1 + c⁻¹ ^ 2 * Real.log T) * (T : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  have hT_ge1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  let L : ℕ := Nat.ceil ((T : ℝ) ^ (3 / 4 : ℝ))
  have hL_pos : 1 ≤ L := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hT_pos _)
  have hL_ge : (T : ℝ) ^ (3 / 4 : ℝ) ≤ L := Nat.le_ceil _
  have hL_lt : (L : ℝ) < (T : ℝ) ^ (3 / 4 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hL_le_2T34 : (L : ℝ) ≤ 2 * (T : ℝ) ^ (3 / 4 : ℝ) := by
    have h1 : (1 : ℝ) ≤ (T : ℝ) ^ (3 / 4 : ℝ) := Real.one_le_rpow hT_ge1 (by norm_num)
    linarith
  let K : ℕ := Nat.ceil ((T : ℝ) / (L : ℝ))
  have hK_pos : 1 ≤ K := Nat.ceil_pos.mpr (div_pos hT_pos (by exact_mod_cast hL_pos))
  have hK_le : (K : ℝ) ≤ (T : ℝ) / (L : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hTK : T ≤ K * L := by
    have h1 : (T : ℝ) / (L : ℝ) ≤ (K : ℝ) := Nat.le_ceil _
    have h2 : (T : ℝ) ≤ (K : ℝ) * (L : ℝ) := (div_le_iff₀ (by exact_mod_cast hL_pos)).mp h1
    exact_mod_cast h2
  have hpart :
      ∑ t ∈ Finset.Icc 1 T, a t =
        ∑ k ∈ Finset.Icc 1 K,
          ∑ t ∈ Finset.Icc ((k - 1) * L + 1) (min (k * L) T), a t := by
    have hdisj : ∀ k₁ ∈ Finset.Icc 1 K, ∀ k₂ ∈ Finset.Icc 1 K, k₁ ≠ k₂ →
        Disjoint (Finset.Icc ((k₁ - 1) * L + 1) (min (k₁ * L) T))
          (Finset.Icc ((k₂ - 1) * L + 1) (min (k₂ * L) T)) := by
      intro k₁ _ k₂ _ hne
      rw [Finset.disjoint_iff_ne]
      intro x hx1 y hy2
      simp only [Finset.mem_Icc] at hx1 hy2
      rcases lt_or_gt_of_ne hne with h12 | h21
      · have hle : k₁ * L ≤ (k₂ - 1) * L := Nat.mul_le_mul_right L (by omega)
        omega
      · have hle : k₂ * L ≤ (k₁ - 1) * L := Nat.mul_le_mul_right L (by omega)
        omega
    have hunion : (Finset.Icc 1 K).biUnion
        (fun k ↦ Finset.Icc ((k - 1) * L + 1) (min (k * L) T)) = Finset.Icc 1 T := by
      ext t
      simp only [Finset.mem_biUnion, Finset.mem_Icc]
      constructor
      · rintro ⟨k, hk, ht1, ht2⟩
        exact ⟨by omega, by omega⟩
      · intro ⟨ht1, htT⟩
        refine ⟨(t - 1) / L + 1, ⟨Nat.succ_pos _, ?_⟩, ?_, ?_⟩
        · have hdiv : (t - 1) / L < K := by
            rw [Nat.div_lt_iff_lt_mul hL_pos]
            omega
          omega
        · have hle := Nat.div_mul_le_self (t - 1) L
          rw [Nat.add_sub_cancel]
          omega
        · have hm := Nat.mod_lt (t - 1) hL_pos
          have hdm := Nat.div_add_mod (t - 1) L
          have hmul : ((t - 1) / L + 1) * L = L * ((t - 1) / L) + L := by ring
          have h1 : t ≤ ((t - 1) / L + 1) * L := by omega
          exact le_min h1 htT
    rw [← hunion, Finset.sum_biUnion hdisj]
  have hG1 :
      |∑ t ∈ Finset.Icc ((1 - 1) * L + 1) (min (1 * L) T), a t| ≤ (L : ℝ) := by
    calc |∑ t ∈ Finset.Icc ((1 - 1) * L + 1) (min (1 * L) T), a t|
        ≤ ∑ t ∈ Finset.Icc ((1 - 1) * L + 1) (min (1 * L) T), |a t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ Finset.Icc ((1 - 1) * L + 1) (min (1 * L) T), (1 : ℝ) := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          simp only [Finset.mem_Icc] at ht
          exact (ha t (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2
      _ ≤ (L : ℝ) := by
          simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
          exact_mod_cast (by omega : min (1 * L) T + 1 - ((1 - 1) * L + 1) ≤ L)
  have hGk : ∀ k ∈ Finset.Icc 2 K,
      |∑ t ∈ Finset.Icc ((k - 1) * L + 1) (min (k * L) T), a t| ≤
        M * Real.sqrt (((k - 1) * L : ℕ) : ℝ) +
          (L : ℝ) / (2 * c ^ 2 * ((k - 1 : ℕ) : ℝ)) := by
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
    set tPrev := (k - 1) * L
    set tCurr := min (k * L) T
    by_cases hEmpty : tCurr ≤ tPrev
    · have hIcc : Finset.Icc (tPrev + 1) tCurr = ∅ := by
        ext x; simp [Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_empty, abs_zero]
      positivity
    have htLt : tPrev < tCurr := Nat.lt_of_not_le hEmpty
    have htCurr_le : tCurr ≤ T := min_le_right _ _
    have htPrev_pos : 1 ≤ tPrev := Nat.mul_pos (by omega) hL_pos
    have hDprev_ge : c ^ 2 * (tPrev : ℝ) ≤ ∑ s ∈ Finset.Icc 1 tPrev, (a s) ^ 2 := by
      calc c ^ 2 * (tPrev : ℝ)
          = ∑ _s ∈ Finset.Icc 1 tPrev, c ^ 2 := by
            simp [Finset.sum_const, Nat.card_Icc, mul_comm]
        _ ≤ ∑ s ∈ Finset.Icc 1 tPrev, (a s) ^ 2 := by
            refine Finset.sum_le_sum fun s hs ↦ ?_
            simp only [Finset.mem_Icc] at hs
            have hcs := (ha s (Finset.mem_Icc.mpr ⟨hs.1, by omega⟩)).1
            rw [← sq_abs (a s)]
            exact pow_le_pow_left₀ hc.le hcs 2
    have hDprev_le : ∑ s ∈ Finset.Icc 1 tPrev, (a s) ^ 2 ≤ (tPrev : ℝ) := by
      calc ∑ s ∈ Finset.Icc 1 tPrev, (a s) ^ 2
          ≤ ∑ _s ∈ Finset.Icc 1 tPrev, (1 : ℝ) := by
            refine Finset.sum_le_sum fun s hs ↦ ?_
            simp only [Finset.mem_Icc] at hs
            have has := (ha s (Finset.mem_Icc.mpr ⟨hs.1, by omega⟩)).2
            have hsq1 : |a s| ^ 2 ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) has 2
            rw [sq_abs] at hsq1
            linarith
        _ = (tPrev : ℝ) := by simp [Finset.sum_const, Nat.card_Icc]
    set Dprev := ∑ s ∈ Finset.Icc 1 tPrev, (a s) ^ 2
    have hDprev_pos : 0 < Dprev := by
      have : 0 < c ^ 2 * (tPrev : ℝ) := mul_pos (sq_pos_of_pos hc) (by exact_mod_cast htPrev_pos)
      linarith
    have hsqrt_prev_pos : 0 < Real.sqrt Dprev := Real.sqrt_pos.mpr hDprev_pos
    set Sk : ℝ := ∑ t ∈ Finset.Icc (tPrev + 1) tCurr,
        a t / Real.sqrt (∑ s ∈ Finset.Icc 1 t, (a s) ^ 2)
    set SkTilde : ℝ := ∑ t ∈ Finset.Icc (tPrev + 1) tCurr, a t / Real.sqrt Dprev
    have hSk_le : |Sk| ≤ M := hsum tPrev tCurr htLt htCurr_le
    have hcard_nat : tCurr + 1 - (tPrev + 1) ≤ L := by
      have h1 : tCurr ≤ k * L := min_le_left _ _
      have h2 : k * L = (k - 1) * L + L := by
        calc k * L = (k - 1 + 1) * L := by rw [Nat.sub_add_cancel (by omega)]
          _ = (k - 1) * L + L := by ring
      omega
    have hdiff_Sk :
        |Sk - SkTilde| ≤ (L : ℝ) / (2 * c ^ 2 * ((k - 1 : ℕ) : ℝ) * Real.sqrt Dprev) := by
      have hsub_eq : Sk - SkTilde =
          ∑ t ∈ Finset.Icc (tPrev + 1) tCurr,
            a t * (1 / Real.sqrt (∑ s ∈ Finset.Icc 1 t, (a s) ^ 2) - 1 / Real.sqrt Dprev) := by
        simp only [Sk, SkTilde, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ by ring
      have hcard : ((Finset.Icc (tPrev + 1) tCurr).card : ℝ) ≤ (L : ℝ) := by
        simp only [Nat.card_Icc]
        exact_mod_cast hcard_nat
      have htail_sq : ∑ s ∈ Finset.Icc (tPrev + 1) tCurr, (a s) ^ 2 ≤ (L : ℝ) := by
        calc ∑ s ∈ Finset.Icc (tPrev + 1) tCurr, (a s) ^ 2
            ≤ ∑ _s ∈ Finset.Icc (tPrev + 1) tCurr, (1 : ℝ) := by
              refine Finset.sum_le_sum fun s hs ↦ ?_
              simp only [Finset.mem_Icc] at hs
              have has := (ha s (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2
              have hsq1 : |a s| ^ 2 ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) has 2
              rw [sq_abs] at hsq1
              linarith
          _ ≤ (L : ℝ) := by simpa using hcard
      have hterm_le : ∀ t ∈ Finset.Icc (tPrev + 1) tCurr,
          |a t * (1 / Real.sqrt (∑ s ∈ Finset.Icc 1 t, (a s) ^ 2) - 1 / Real.sqrt Dprev)| ≤
            1 / Real.sqrt Dprev - 1 / Real.sqrt (∑ s ∈ Finset.Icc 1 tCurr, (a s) ^ 2) := by
        intro t ht
        have ht_mem := Finset.mem_Icc.mp ht
        have ht_sub_prev : Finset.Icc 1 tPrev ⊆ Finset.Icc 1 t :=
          Finset.Icc_subset_Icc_right (by omega)
        have ht_sub_curr : Finset.Icc 1 t ⊆ Finset.Icc 1 tCurr :=
          Finset.Icc_subset_Icc_right ht_mem.2
        have hDt_ge : Dprev ≤ ∑ s ∈ Finset.Icc 1 t, (a s) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg ht_sub_prev fun _ _ _ ↦ sq_nonneg _
        have hDt_le : ∑ s ∈ Finset.Icc 1 t, (a s) ^ 2 ≤ ∑ s ∈ Finset.Icc 1 tCurr, (a s) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg ht_sub_curr fun _ _ _ ↦ sq_nonneg _
        have hsqrt_ge : Real.sqrt Dprev ≤ Real.sqrt (∑ s ∈ Finset.Icc 1 t, (a s) ^ 2) :=
          Real.sqrt_le_sqrt hDt_ge
        have hsqrt_le : Real.sqrt (∑ s ∈ Finset.Icc 1 t, (a s) ^ 2) ≤
            Real.sqrt (∑ s ∈ Finset.Icc 1 tCurr, (a s) ^ 2) := Real.sqrt_le_sqrt hDt_le
        have hinv1 : 1 / Real.sqrt (∑ s ∈ Finset.Icc 1 t, (a s) ^ 2) ≤ 1 / Real.sqrt Dprev :=
          one_div_le_one_div_of_le hsqrt_prev_pos hsqrt_ge
        have hinv2 : 1 / Real.sqrt (∑ s ∈ Finset.Icc 1 tCurr, (a s) ^ 2) ≤
            1 / Real.sqrt (∑ s ∈ Finset.Icc 1 t, (a s) ^ 2) :=
          one_div_le_one_div_of_le (lt_of_lt_of_le hsqrt_prev_pos hsqrt_ge) hsqrt_le
        have hat := (ha t (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2
        rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr hinv1)]
        have h1 : |a t| * (1 / Real.sqrt Dprev - 1 / Real.sqrt (∑ s ∈ Finset.Icc 1 t, (a s) ^ 2)) ≤
            1 * (1 / Real.sqrt Dprev - 1 / Real.sqrt (∑ s ∈ Finset.Icc 1 t, (a s) ^ 2)) :=
          mul_le_mul_of_nonneg_right hat (sub_nonneg.mpr hinv1)
        linarith
      have hDcurr_eq : ∑ s ∈ Finset.Icc 1 tCurr, (a s) ^ 2 =
          Dprev + ∑ s ∈ Finset.Icc (tPrev + 1) tCurr, (a s) ^ 2 := by
        have hsplit : Finset.Icc 1 tCurr = Finset.Icc 1 tPrev ∪ Finset.Icc (tPrev + 1) tCurr := by
          ext s; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        rw [hsplit, Finset.sum_union]
        rw [Finset.disjoint_iff_ne]
        intro x hx y hy
        simp only [Finset.mem_Icc] at hx hy
        omega
      have hinv_diff :
          1 / Real.sqrt Dprev - 1 / Real.sqrt (∑ s ∈ Finset.Icc 1 tCurr, (a s) ^ 2) ≤
            (L : ℝ) / (2 * Dprev * Real.sqrt Dprev) := by
        rw [hDcurr_eq]
        have h1 := inv_sqrt_sub_inv_sqrt_le hDprev_pos
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _ :
            0 ≤ ∑ s ∈ Finset.Icc (tPrev + 1) tCurr, (a s) ^ 2)
        have h2 : (∑ s ∈ Finset.Icc (tPrev + 1) tCurr, (a s) ^ 2) / (2 * Dprev * Real.sqrt Dprev) ≤
            (L : ℝ) / (2 * Dprev * Real.sqrt Dprev) :=
          div_le_div_of_nonneg_right htail_sq (by positivity)
        exact h1.trans h2
      calc |Sk - SkTilde|
          ≤ ∑ t ∈ Finset.Icc (tPrev + 1) tCurr,
              |a t * (1 / Real.sqrt (∑ s ∈ Finset.Icc 1 t, (a s) ^ 2) - 1 / Real.sqrt Dprev)| := by
            rw [hsub_eq]; exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _t ∈ Finset.Icc (tPrev + 1) tCurr,
              (1 / Real.sqrt Dprev - 1 / Real.sqrt (∑ s ∈ Finset.Icc 1 tCurr, (a s) ^ 2)) :=
            Finset.sum_le_sum hterm_le
        _ = ((Finset.Icc (tPrev + 1) tCurr).card : ℝ) *
              (1 / Real.sqrt Dprev - 1 / Real.sqrt (∑ s ∈ Finset.Icc 1 tCurr, (a s) ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (L : ℝ) * ((L : ℝ) / (2 * Dprev * Real.sqrt Dprev)) := by
            refine mul_le_mul hcard hinv_diff ?_ (by positivity)
            refine sub_nonneg.mpr (one_div_le_one_div_of_le hsqrt_prev_pos (Real.sqrt_le_sqrt ?_))
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Icc_subset_Icc_right htLt.le) fun _ _ _ ↦ sq_nonneg _
        _ ≤ (L : ℝ) * ((L : ℝ) / (2 * (c ^ 2 * (tPrev : ℝ)) * Real.sqrt Dprev)) := by
            refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
              (by positivity) ?_) (by positivity)
            nlinarith [hDprev_ge, hsqrt_prev_pos]
        _ = (L : ℝ) / (2 * c ^ 2 * ((k - 1 : ℕ) : ℝ) * Real.sqrt Dprev) := by
            have hk_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
            have htPrev_eq : (tPrev : ℝ) = ((k - 1 : ℕ) : ℝ) * (L : ℝ) := by
              simp only [tPrev, Nat.cast_mul]
            rw [htPrev_eq]
            have hL_ne : (L : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hL_pos)
            field_simp [hc.ne', hk_pos.ne', hL_ne, hsqrt_prev_pos.ne']
    have hSkTilde :
        |SkTilde| ≤ M + (L : ℝ) / (2 * c ^ 2 * ((k - 1 : ℕ) : ℝ) * Real.sqrt Dprev) := by
      calc |SkTilde| = |Sk - (Sk - SkTilde)| := by ring_nf
        _ ≤ |Sk| + |Sk - SkTilde| := abs_sub _ _
        _ ≤ M + (L : ℝ) / (2 * c ^ 2 * ((k - 1 : ℕ) : ℝ) * Real.sqrt Dprev) :=
            add_le_add hSk_le hdiff_Sk
    have hsum_eq : ∑ t ∈ Finset.Icc (tPrev + 1) tCurr, a t = SkTilde * Real.sqrt Dprev := by
      simp only [SkTilde, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      field_simp [hsqrt_prev_pos.ne']
    rw [hsum_eq, abs_mul, abs_of_pos hsqrt_prev_pos]
    calc |SkTilde| * Real.sqrt Dprev
        ≤ (M + (L : ℝ) / (2 * c ^ 2 * ((k - 1 : ℕ) : ℝ) * Real.sqrt Dprev)) *
            Real.sqrt Dprev :=
          mul_le_mul_of_nonneg_right hSkTilde hsqrt_prev_pos.le
      _ = M * Real.sqrt Dprev + (L : ℝ) / (2 * c ^ 2 * ((k - 1 : ℕ) : ℝ)) := by
          field_simp [hsqrt_prev_pos.ne']
      _ ≤ M * Real.sqrt (tPrev : ℝ) + (L : ℝ) / (2 * c ^ 2 * ((k - 1 : ℕ) : ℝ)) := by
          have := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hDprev_le) hM
          linarith
  have hK1 : ∑ t ∈ Finset.Icc 1 T, a t =
      (∑ t ∈ Finset.Icc ((1 - 1) * L + 1) (min (1 * L) T), a t) +
      ∑ k ∈ Finset.Icc 2 K, ∑ t ∈ Finset.Icc ((k - 1) * L + 1) (min (k * L) T), a t := by
    have hsplit : Finset.Icc 1 K = insert 1 (Finset.Icc 2 K) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hpart, hsplit, Finset.sum_insert (by simp)]
  have hsum_abs :
      |∑ t ∈ Finset.Icc 1 T, a t| ≤
        (L : ℝ) + M * Real.sqrt (L : ℝ) * (∑ k ∈ Finset.Icc 2 K, Real.sqrt ((k - 1 : ℕ) : ℝ)) +
          ((L : ℝ) / (2 * c ^ 2)) * ∑ k ∈ Finset.Icc 2 K, (1 / ((k - 1 : ℕ) : ℝ)) := by
    calc |∑ t ∈ Finset.Icc 1 T, a t|
        ≤ |∑ t ∈ Finset.Icc ((1 - 1) * L + 1) (min (1 * L) T), a t| +
          |∑ k ∈ Finset.Icc 2 K, ∑ t ∈ Finset.Icc ((k - 1) * L + 1) (min (k * L) T), a t| := by
            rw [hK1]; exact abs_add_le _ _
      _ ≤ (L : ℝ) + ∑ k ∈ Finset.Icc 2 K,
            |∑ t ∈ Finset.Icc ((k - 1) * L + 1) (min (k * L) T), a t| :=
            add_le_add hG1 (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ (L : ℝ) + ∑ k ∈ Finset.Icc 2 K,
            (M * Real.sqrt (((k - 1) * L : ℕ) : ℝ) + (L : ℝ) / (2 * c ^ 2 * ((k - 1 : ℕ) : ℝ))) :=
            add_le_add le_rfl (Finset.sum_le_sum hGk)
      _ = (L : ℝ) + M * Real.sqrt (L : ℝ) * (∑ k ∈ Finset.Icc 2 K, Real.sqrt ((k - 1 : ℕ) : ℝ)) +
            ((L : ℝ) / (2 * c ^ 2)) * ∑ k ∈ Finset.Icc 2 K, (1 / ((k - 1 : ℕ) : ℝ)) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
            have h1 : ∑ k ∈ Finset.Icc 2 K, M * Real.sqrt (((k - 1) * L : ℕ) : ℝ) =
                ∑ k ∈ Finset.Icc 2 K, M * Real.sqrt (L : ℝ) * Real.sqrt ((k - 1 : ℕ) : ℝ) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Nat.cast_mul, Real.sqrt_mul (by positivity), mul_comm (Real.sqrt _), mul_assoc]
            have h2 : ∑ k ∈ Finset.Icc 2 K, (L : ℝ) / (2 * c ^ 2 * ((k - 1 : ℕ) : ℝ)) =
                ∑ k ∈ Finset.Icc 2 K, ((L : ℝ) / (2 * c ^ 2)) * (1 / ((k - 1 : ℕ) : ℝ)) := by
              refine Finset.sum_congr rfl fun k _ ↦ by ring
            rw [h1, h2]; ring
  have hsqrt_sum :
      ∑ k ∈ Finset.Icc 2 K, Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ (2 / 3 : ℝ) * (K : ℝ) ^ (3 / 2 : ℝ) := by
    have hreind : ∑ k ∈ Finset.Icc 2 K, Real.sqrt ((k - 1 : ℕ) : ℝ) =
        ∑ m ∈ Finset.Icc 1 (K - 1), Real.sqrt (m : ℝ) := by
      refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro m hm; simp only [Finset.mem_Icc] at hm ⊢
        exact ⟨m + 1, ⟨by omega, by omega⟩, by omega⟩
      · intro k _; rfl
    have hsub : Finset.Icc 1 (K - 1) ⊆ Finset.range K := by
      intro m hm; simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega
    calc ∑ k ∈ Finset.Icc 2 K, Real.sqrt ((k - 1 : ℕ) : ℝ)
        = ∑ m ∈ Finset.Icc 1 (K - 1), Real.sqrt (m : ℝ) := hreind
      _ ≤ ∑ m ∈ Finset.range K, Real.sqrt (m : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Real.sqrt_nonneg _
      _ ≤ (2 / 3 : ℝ) * (K : ℝ) ^ (3 / 2 : ℝ) := sum_sqrt_range_le K
  have hharm_sum :
      ∑ k ∈ Finset.Icc 2 K, (1 / ((k - 1 : ℕ) : ℝ)) ≤ 1 + Real.log (max (K - 1 : ℕ) 1) := by
    have hreind : ∑ k ∈ Finset.Icc 2 K, (1 / ((k - 1 : ℕ) : ℝ)) =
        ∑ m ∈ Finset.Icc 1 (K - 1), (1 / (m : ℝ)) := by
      refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro m hm; simp only [Finset.mem_Icc] at hm ⊢
        exact ⟨m + 1, ⟨by omega, by omega⟩, by omega⟩
      · intro k _; rfl
    rw [hreind]
    exact sum_inv_succ_le_one_add_log (K - 1)
  by_cases hK1 : K = 1
  · have hK_le1 : T ≤ L := by simpa [hK1] using hTK
    have hsum1 : |∑ t ∈ Finset.Icc 1 T, a t| ≤ (L : ℝ) := by
      calc |∑ t ∈ Finset.Icc 1 T, a t|
          ≤ ∑ t ∈ Finset.Icc 1 T, |a t| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _t ∈ Finset.Icc 1 T, (1 : ℝ) := Finset.sum_le_sum fun t ht ↦ (ha t ht).2
        _ = (T : ℝ) := by simp
        _ ≤ (L : ℝ) := by exact_mod_cast hK_le1
    have hrhs1 : (L : ℝ) ≤ 2 * (M + 1 + c⁻¹ ^ 2 * Real.log T) * (T : ℝ) ^ (3 / 4 : ℝ) := by
      have hlog_nn : 0 ≤ c⁻¹ ^ 2 * Real.log T :=
        mul_nonneg (sq_nonneg _) (Real.log_nonneg hT_ge1)
      have hcoef : 1 ≤ M + 1 + c⁻¹ ^ 2 * Real.log T := by linarith
      calc (L : ℝ)
          ≤ 2 * (T : ℝ) ^ (3 / 4 : ℝ) := hL_le_2T34
        _ = 2 * 1 * (T : ℝ) ^ (3 / 4 : ℝ) := by ring
        _ ≤ 2 * (M + 1 + c⁻¹ ^ 2 * Real.log T) * (T : ℝ) ^ (3 / 4 : ℝ) := by gcongr
    have hdiv := div_le_div_of_nonneg_right (hsum1.trans hrhs1) hT_pos.le
    calc |∑ t ∈ Finset.Icc 1 T, a t| / (T : ℝ)
        ≤ (2 * (M + 1 + c⁻¹ ^ 2 * Real.log T) * (T : ℝ) ^ (3 / 4 : ℝ)) / (T : ℝ) := hdiv
      _ = 2 * (M + 1 + c⁻¹ ^ 2 * Real.log T) * (T : ℝ) ^ (-(1 / 4 : ℝ)) := by
          rw [mul_div_assoc, show (T : ℝ) ^ (3 / 4 : ℝ) / (T : ℝ) =
              (T : ℝ) ^ (3 / 4 : ℝ) / (T : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
            ← Real.rpow_sub hT_pos]
          norm_num
  have hK_ge2 : 2 ≤ K := by omega
  have hL_lt_T : L < T := by
    by_contra hle
    have hTL : (T : ℝ) / (L : ℝ) ≤ 1 := (div_le_one (by exact_mod_cast hL_pos)).mpr (by
      exact_mod_cast (not_lt.mp hle))
    have hKle : K ≤ 1 := Nat.ceil_le.mpr (by simpa using hTL)
    omega
  have hT_ge4 : 4 ≤ T := by
    by_contra hlt
    have hT123 : T = 1 ∨ T = 2 ∨ T = 3 := by omega
    rcases hT123 with rfl | rfl | rfl
    · omega
    · have h1lt : (1 : ℝ) < (2 : ℝ) ^ (3 / 4 : ℝ) := Real.one_lt_rpow one_lt_two (by norm_num)
      have hL2 : (1 : ℝ) < (L : ℝ) := h1lt.trans_le hL_ge
      have : 2 ≤ L := by exact_mod_cast (show (1 : ℕ) < L by exact_mod_cast hL2)
      omega
    · have h2lt : (2 : ℝ) < (3 : ℝ) ^ (3 / 4 : ℝ) := by
        by_contra hle
        have hle' : (3 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 := not_lt.mp hle
        have hpow : ((3 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) ≤ (2 : ℝ) ^ (4 : ℕ) :=
          pow_le_pow_left₀ (by positivity) hle' 4
        have h33 : ((3 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) = (3 : ℝ) ^ (3 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
        rw [h33] at hpow
        norm_num at hpow
      have hL3 : (2 : ℝ) < (L : ℝ) := h2lt.trans_le hL_ge
      have : 3 ≤ L := by exact_mod_cast (show (2 : ℕ) < L by exact_mod_cast hL3)
      omega
  have hterm_M :
      M * Real.sqrt (L : ℝ) * (∑ k ∈ Finset.Icc 2 K, Real.sqrt ((k - 1 : ℕ) : ℝ)) ≤
        2 * M * (T : ℝ) ^ (3 / 4 : ℝ) := by
    have h1 : Real.sqrt (L : ℝ) * (∑ k ∈ Finset.Icc 2 K, Real.sqrt ((k - 1 : ℕ) : ℝ)) ≤
        2 * (T : ℝ) ^ (3 / 4 : ℝ) := by
      calc Real.sqrt (L : ℝ) * (∑ k ∈ Finset.Icc 2 K, Real.sqrt ((k - 1 : ℕ) : ℝ))
          ≤ Real.sqrt (L : ℝ) * ((2 / 3 : ℝ) * (K : ℝ) ^ (3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hsqrt_sum (Real.sqrt_nonneg _)
        _ ≤ 2 * (T : ℝ) ^ (3 / 4 : ℝ) := by
            by_cases hK2 : K = 2
            · rw [hK2]
              have hL_le_T : (L : ℝ) ≤ (T : ℝ) := by exact_mod_cast hL_lt_T.le
              have hsqrt_T : Real.sqrt (L : ℝ) ≤ Real.sqrt (T : ℝ) := Real.sqrt_le_sqrt hL_le_T
              have hT_half_le : Real.sqrt (T : ℝ) ≤ (T : ℝ) ^ (3 / 4 : ℝ) := by
                rw [Real.sqrt_eq_rpow]
                exact Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num)
              have h232 : ((2 : ℕ) : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
                rw [Nat.cast_ofNat, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
                  Real.rpow_add (by positivity), Real.rpow_one, Real.sqrt_eq_rpow]
              rw [h232]
              have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by
                rw [Real.sqrt_lt' (by norm_num)]; norm_num
              calc Real.sqrt (L : ℝ) * ((2 / 3 : ℝ) * (2 * Real.sqrt 2))
                  ≤ (T : ℝ) ^ (3 / 4 : ℝ) * ((2 / 3 : ℝ) * (2 * (3 / 2 : ℝ))) := by
                    gcongr
                    exact hsqrt_T.trans hT_half_le
                _ = 2 * (T : ℝ) ^ (3 / 4 : ℝ) := by ring
            · have hK_ge3 : 3 ≤ K := by omega
              have hTL_ge2 : (2 : ℝ) < (T : ℝ) / (L : ℝ) := by
                by_contra hle
                have hKle2 : K ≤ 2 := Nat.ceil_le.mpr (by simpa using not_lt.mp hle)
                omega
              have hK_bound : (K : ℝ) ≤ (3 / 2 : ℝ) * ((T : ℝ) / (L : ℝ)) := by linarith
              have hK32 : (K : ℝ) ^ (3 / 2 : ℝ) ≤
                  ((3 / 2 : ℝ) * ((T : ℝ) / (L : ℝ))) ^ (3 / 2 : ℝ) :=
                Real.rpow_le_rpow (by positivity) hK_bound (by norm_num)
              have hpow_mul : ((3 / 2 : ℝ) * ((T : ℝ) / (L : ℝ))) ^ (3 / 2 : ℝ) =
                  (3 / 2 : ℝ) ^ (3 / 2 : ℝ) *
                    ((T : ℝ) ^ (3 / 2 : ℝ) / (L : ℝ) ^ (3 / 2 : ℝ)) := by
                rw [Real.mul_rpow (by positivity) (by positivity),
                  Real.div_rpow hT_pos.le (by positivity)]
              have hL_split : Real.sqrt (L : ℝ) / (L : ℝ) ^ (3 / 2 : ℝ) = 1 / (L : ℝ) := by
                have hL_pos' : (0 : ℝ) < L := by exact_mod_cast hL_pos
                rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
                  Real.rpow_add hL_pos', Real.rpow_one]
                field_simp [(Real.rpow_pos_of_pos hL_pos' _).ne', hL_pos'.ne']
              have hT32_div : (T : ℝ) ^ (3 / 2 : ℝ) / (L : ℝ) ≤ (T : ℝ) ^ (3 / 4 : ℝ) := by
                rw [div_le_iff₀ (by exact_mod_cast hL_pos)]
                calc (T : ℝ) ^ (3 / 2 : ℝ)
                    = (T : ℝ) ^ (3 / 4 : ℝ) * (T : ℝ) ^ (3 / 4 : ℝ) := by
                      rw [← Real.rpow_add hT_pos]; norm_num
                  _ ≤ (T : ℝ) ^ (3 / 4 : ℝ) * (L : ℝ) :=
                      mul_le_mul_of_nonneg_left hL_ge (by positivity)
              have hconst : (2 / 3 : ℝ) * (3 / 2 : ℝ) ^ (3 / 2 : ℝ) ≤ 2 := by
                have h32 : (3 / 2 : ℝ) ^ (3 / 2 : ℝ) = (3 / 2 : ℝ) * Real.sqrt (3 / 2) := by
                  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
                    Real.rpow_one, Real.sqrt_eq_rpow]
                rw [h32]
                have hs : Real.sqrt (3 / 2 : ℝ) ≤ 2 := by
                  rw [Real.sqrt_le_left (by norm_num)]; norm_num
                nlinarith
              calc Real.sqrt (L : ℝ) * ((2 / 3 : ℝ) * (K : ℝ) ^ (3 / 2 : ℝ))
                  ≤ Real.sqrt (L : ℝ) * ((2 / 3 : ℝ) * ((3 / 2 : ℝ) ^ (3 / 2 : ℝ) *
                      ((T : ℝ) ^ (3 / 2 : ℝ) / (L : ℝ) ^ (3 / 2 : ℝ)))) := by
                    gcongr; exact hK32.trans_eq hpow_mul
                _ = ((2 / 3 : ℝ) * (3 / 2 : ℝ) ^ (3 / 2 : ℝ)) *
                      ((Real.sqrt (L : ℝ) / (L : ℝ) ^ (3 / 2 : ℝ)) *
                        (T : ℝ) ^ (3 / 2 : ℝ)) := by ring
                _ = ((2 / 3 : ℝ) * (3 / 2 : ℝ) ^ (3 / 2 : ℝ)) *
                      ((T : ℝ) ^ (3 / 2 : ℝ) / (L : ℝ)) := by rw [hL_split]; ring
                _ ≤ 2 * (T : ℝ) ^ (3 / 4 : ℝ) := by gcongr
    calc M * Real.sqrt (L : ℝ) * (∑ k ∈ Finset.Icc 2 K, Real.sqrt ((k - 1 : ℕ) : ℝ))
        = M * (Real.sqrt (L : ℝ) * (∑ k ∈ Finset.Icc 2 K, Real.sqrt ((k - 1 : ℕ) : ℝ))) := by ring
      _ ≤ M * (2 * (T : ℝ) ^ (3 / 4 : ℝ)) := mul_le_mul_of_nonneg_left h1 hM
      _ = 2 * M * (T : ℝ) ^ (3 / 4 : ℝ) := by ring
  have hterm_log :
      ((L : ℝ) / (2 * c ^ 2)) * ∑ k ∈ Finset.Icc 2 K, (1 / ((k - 1 : ℕ) : ℝ)) ≤
        2 * c⁻¹ ^ 2 * Real.log T * (T : ℝ) ^ (3 / 4 : ℝ) := by
    have hK1_lt : ((max (K - 1 : ℕ) 1 : ℕ) : ℝ) ≤ (T : ℝ) ^ (1 / 4 : ℝ) := by
      have hK_lt_TL1 : (K : ℝ) - 1 < (T : ℝ) / (L : ℝ) := by
        have := Nat.ceil_lt_add_one (by positivity : 0 ≤ (T : ℝ) / (L : ℝ))
        linarith
      have hTL_le : (T : ℝ) / (L : ℝ) ≤ (T : ℝ) ^ (1 / 4 : ℝ) := by
        rw [div_le_iff₀ (by exact_mod_cast hL_pos)]
        calc (T : ℝ)
            = (T : ℝ) ^ (1 / 4 : ℝ) * (T : ℝ) ^ (3 / 4 : ℝ) := by
              rw [← Real.rpow_add hT_pos]; norm_num
          _ ≤ (T : ℝ) ^ (1 / 4 : ℝ) * (L : ℝ) := mul_le_mul_of_nonneg_left hL_ge (by positivity)
      have hK_sub : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
        simp only [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
      have h1_le_T14 : (1 : ℝ) ≤ (T : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hT_ge1 (by norm_num)
      push_cast
      exact max_le (by linarith) h1_le_T14
    have hlog_K : 1 + Real.log (max (K - 1 : ℕ) 1) ≤ 1 + (1 / 4 : ℝ) * Real.log T := by
      have hpos_m : (0 : ℝ) < ((max (K - 1 : ℕ) 1 : ℕ) : ℝ) := by positivity
      have h1 := Real.log_le_log hpos_m hK1_lt
      rw [Real.log_rpow hT_pos] at h1
      push_cast at h1 ⊢
      linarith
    have hlog_T_gt1 : 1 < Real.log (T : ℝ) := by
      have h_half : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
        linarith [Real.add_one_lt_exp (by norm_num : (-(1 / 2 : ℝ)) ≠ 0)]
      have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
        have hmul := mul_lt_mul_of_pos_right (by linarith : (1 : ℝ) < 2 * Real.exp (-(1 / 2 : ℝ)))
          (Real.exp_pos (1 / 2 : ℝ))
        rw [one_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
        exact hmul
      have hT_ge_exp : Real.exp 1 < (T : ℝ) := by
        have hsq : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
          rw [← Real.exp_add]; norm_num
        have hlt4 : Real.exp 1 < 4 := by
          rw [hsq]
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        have hT4 : (4 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_ge4
        linarith
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ < Real.log (T : ℝ) := Real.log_lt_log (Real.exp_pos 1) hT_ge_exp
    have hlog_mul : 1 + (1 / 4 : ℝ) * Real.log T ≤ 2 * Real.log T := by linarith
    have hc_inv : 1 / (2 * c ^ 2) = (1 / 2 : ℝ) * c⁻¹ ^ 2 := by
      rw [inv_pow]; ring
    calc ((L : ℝ) / (2 * c ^ 2)) * ∑ k ∈ Finset.Icc 2 K, (1 / ((k - 1 : ℕ) : ℝ))
        ≤ ((L : ℝ) / (2 * c ^ 2)) * (2 * Real.log T) := by
          refine mul_le_mul_of_nonneg_left (hharm_sum.trans (hlog_K.trans hlog_mul)) (by positivity)
      _ = (L : ℝ) * c⁻¹ ^ 2 * Real.log T := by
          rw [div_eq_mul_one_div, hc_inv]; ring
      _ ≤ (2 * (T : ℝ) ^ (3 / 4 : ℝ)) * c⁻¹ ^ 2 * Real.log T := by gcongr
      _ = 2 * c⁻¹ ^ 2 * Real.log T * (T : ℝ) ^ (3 / 4 : ℝ) := by ring
  have hsum_final :
      |∑ t ∈ Finset.Icc 1 T, a t| ≤
        2 * (M + 1 + c⁻¹ ^ 2 * Real.log T) * (T : ℝ) ^ (3 / 4 : ℝ) := by
    calc |∑ t ∈ Finset.Icc 1 T, a t|
        ≤ (L : ℝ) + M * Real.sqrt (L : ℝ) * (∑ k ∈ Finset.Icc 2 K, Real.sqrt ((k - 1 : ℕ) : ℝ)) +
            ((L : ℝ) / (2 * c ^ 2)) * ∑ k ∈ Finset.Icc 2 K, (1 / ((k - 1 : ℕ) : ℝ)) := hsum_abs
      _ ≤ 2 * (T : ℝ) ^ (3 / 4 : ℝ) + 2 * M * (T : ℝ) ^ (3 / 4 : ℝ) +
            2 * c⁻¹ ^ 2 * Real.log T * (T : ℝ) ^ (3 / 4 : ℝ) := by
          linarith [hL_le_2T34, hterm_M, hterm_log]
      _ = 2 * (M + 1 + c⁻¹ ^ 2 * Real.log T) * (T : ℝ) ^ (3 / 4 : ℝ) := by ring
  have hdiv := div_le_div_of_nonneg_right hsum_final hT_pos.le
  calc |∑ t ∈ Finset.Icc 1 T, a t| / (T : ℝ)
      ≤ (2 * (M + 1 + c⁻¹ ^ 2 * Real.log T) * (T : ℝ) ^ (3 / 4 : ℝ)) / (T : ℝ) := hdiv
    _ = 2 * (M + 1 + c⁻¹ ^ 2 * Real.log T) * (T : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [mul_div_assoc, show (T : ℝ) ^ (3 / 4 : ℝ) / (T : ℝ) =
            (T : ℝ) ^ (3 / 4 : ℝ) / (T : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_sub hT_pos]
        norm_num

/-- **Theorem (`thm:ogd_coverage`, repaired sharp version for all `α ∈ (0, 1)`)**:
SF-OGD (`alg:ogd`) with any learning rate `η > 0` and any initialization `ŝ_1 ∈ [-η, D + η]`
(including `[0, D]`) achieves
`Err(T) ≤ 2 * ((D + 3 * η) / η + (min α (1 - α))⁻¹ ^ 2 * log T) * T^(-1/4)`
for all `T ≥ 1`. (When `α ≤ 1/2`, `min α (1 - α) = α`, matching `proofs.tex:84` verbatim.) -/
theorem thm_ogd_coverage {α D η sInit : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hη : 0 < η)
    {S : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hS : ∀ t ∈ Finset.Icc 1 T, S t ∈ Set.Icc 0 D)
    (hInit : sInit ∈ Set.Icc (-η) (D + η)) :
    empiricalCoverageError α S (sfogdPred α η sInit S) T ≤
      2 * ((D + 3 * η) / η + (min α (1 - α))⁻¹ ^ 2 * Real.log T) * (T : ℝ) ^ (-(1 / 4 : ℝ)) := by
  let a : ℕ → ℝ := fun t ↦ miscoverage (S t) (sfogdPred α η sInit S t) - α
  have hc_pos : 0 < min α (1 - α) := lt_min hα0 (sub_pos.mpr hα1)
  have hc_le1 : min α (1 - α) ≤ 1 := (min_le_left _ _).trans hα1.le
  have ha_bnd : ∀ t ∈ Finset.Icc 1 T, min α (1 - α) ≤ |a t| ∧ |a t| ≤ 1 := by
    intro t _
    have heq : a t = -pinballGrad α (S t) (sfogdPred α η sInit S t) := by
      simp [a, pinballGrad_def]
    rw [heq, abs_neg]
    exact ⟨min_le_abs_pinballGrad hα0.le hα1.le _ _, abs_pinballGrad_le_one hα0.le hα1.le _ _⟩
  have hM_nn : 0 ≤ (D + 2 * η) / η := by
    have hD : 0 ≤ D := le_trans (hS 1 (Finset.mem_Icc.mpr ⟨le_rfl, hT⟩)).1
      (hS 1 (Finset.mem_Icc.mpr ⟨le_rfl, hT⟩)).2
    positivity
  have hstep : ∀ t, 1 ≤ t →
      sfogdPred α η sInit S (t + 1) - sfogdPred α η sInit S t =
        η * (a t / Real.sqrt (∑ s ∈ Finset.Icc 1 t, (a s) ^ 2)) := by
    intro t ht
    have hgrad_sum :
        sfogdGradSqRel α η sInit S 1 t = ∑ s ∈ Finset.Icc 1 t, (a s) ^ 2 := by
      rw [sfogdGradSqRel_eq_sum]
      have hIcc : Finset.Icc 1 t = (Finset.range t).map ⟨(1 + ·), add_right_injective 1⟩ := by
        ext s; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨hs1, hs2⟩; exact ⟨s - 1, by omega, by omega⟩
        · rintro ⟨j, hj, rfl⟩; exact ⟨by omega, by omega⟩
      rw [hIcc, Finset.sum_map]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Function.Embedding.coeFn_mk, a, pinballGrad_def, sfogdPred_def,
        Nat.add_sub_cancel_left]
      ring
    have hpos_sum : 0 < ∑ s ∈ Finset.Icc 1 t, (a s) ^ 2 := by
      have ha1 : min α (1 - α) ≤ |a t| := by
        have heq : a t = -pinballGrad α (S t) (sfogdPred α η sInit S t) := by
          simp [a, pinballGrad_def]
        rw [heq, abs_neg]
        exact min_le_abs_pinballGrad hα0.le hα1.le _ _
      have hterm : (min α (1 - α)) ^ 2 ≤ (a t) ^ 2 := by
        rw [← sq_abs (a t)]; exact pow_le_pow_left₀ hc_pos.le ha1 2
      have hle : (a t) ^ 2 ≤ ∑ s ∈ Finset.Icc 1 t, (a s) ^ 2 :=
        Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_Icc.mpr ⟨ht, le_rfl⟩)
      linarith [sq_pos_of_pos hc_pos]
    rw [sfogdPred_succ ht, hgrad_sum, ite_eq_right hpos_sum.ne']
    have hga : pinballGrad α (S t) (sfogdPred α η sInit S t) = -a t := by
      simp [a, pinballGrad_def]
    rw [hga]
    ring
  have hsum_step : ∀ t₀ t_f, t₀ < t_f → t_f ≤ T →
      |∑ t ∈ Finset.Icc (t₀ + 1) t_f,
        a t / Real.sqrt (∑ s ∈ Finset.Icc 1 t, (a s) ^ 2)| ≤ (D + 2 * η) / η := by
    intro t₀ t_f hlt ht_f
    have htel :
        ∑ t ∈ Finset.Icc (t₀ + 1) t_f,
          a t / Real.sqrt (∑ s ∈ Finset.Icc 1 t, (a s) ^ 2) =
          (sfogdPred α η sInit S (t_f + 1) - sfogdPred α η sInit S (t₀ + 1)) / η := by
      rw [eq_div_iff hη.ne', Finset.sum_mul]
      have hcong :
          ∑ t ∈ Finset.Icc (t₀ + 1) t_f,
            (a t / Real.sqrt (∑ s ∈ Finset.Icc 1 t, (a s) ^ 2)) * η =
            ∑ t ∈ Finset.Icc (t₀ + 1) t_f,
              (sfogdPred α η sInit S (t + 1) - sfogdPred α η sInit S t) := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have ht1 : 1 ≤ t := by simp only [Finset.mem_Icc] at ht; omega
        rw [hstep t ht1]; ring
      rw [hcong]
      clear hcong
      induction t_f, hlt using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        have hk_le : k ≤ T := Nat.le_of_succ_le ht_f
        rw [show Finset.Icc (t₀ + 1) (k + 1) = insert (k + 1) (Finset.Icc (t₀ + 1) k) by
          ext x; simp [Finset.mem_Icc]; omega]
        rw [Finset.sum_insert (by simp)]
        rw [ih hk_le]
        ring
    have hx_curr : sfogdPred α η sInit S (t_f + 1) ∈ Set.Icc (-η) (D + η) := by
      refine sfogdPredRel_mem_Icc hα0.le hα1.le hη (fun j hj ↦ hS (1 + j) ?_) hInit
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hx_prev : sfogdPred α η sInit S (t₀ + 1) ∈ Set.Icc (-η) (D + η) := by
      refine sfogdPredRel_mem_Icc hα0.le hα1.le hη (fun j hj ↦ hS (1 + j) ?_) hInit
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [htel, abs_div, abs_of_pos hη, div_le_div_iff_of_pos_right hη, abs_sub_le_iff]
    constructor <;> linarith [hx_curr.1, hx_curr.2, hx_prev.1, hx_prev.2]
  have hmain := lem_sqrt_sum hc_pos hc_le1 hM_nn hT ha_bnd hsum_step
  have hErr_eq : empiricalCoverageError α S (sfogdPred α η sInit S) T =
      |∑ t ∈ Finset.Icc 1 T, a t| / (T : ℝ) := by
    rw [empiricalCoverageError_def]
    have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
    have ha_sum : ∑ t ∈ Finset.Icc 1 T, a t =
        (∑ t ∈ Finset.Icc 1 T, miscoverage (S t) (sfogdPred α η sInit S t)) - α * (T : ℝ) := by
      simp [a, Finset.sum_sub_distrib, Nat.card_Icc, mul_comm]
    rw [ha_sum, ← abs_of_pos hT_pos, ← abs_div, abs_of_pos hT_pos]
    congr 1
    field_simp [hT_pos.ne']
  rw [hErr_eq]
  have heqM : (D + 2 * η) / η + 1 = (D + 3 * η) / η := by
    field_simp [hη.ne']; ring
  rwa [heqM] at hmain

theorem thm_ogd_coverage_half {α D η sInit : ℝ} (hα0 : 0 < α) (hα_half : α ≤ 1 / 2)
    (hη : 0 < η) {S : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hS : ∀ t ∈ Finset.Icc 1 T, S t ∈ Set.Icc 0 D)
    (hInit : sInit ∈ Set.Icc (-η) (D + η)) :
    empiricalCoverageError α S (sfogdPred α η sInit S) T ≤
      2 * ((D + 3 * η) / η + α⁻¹ ^ 2 * Real.log T) * (T : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hmin : min α (1 - α) = α := min_eq_left (by linarith)
  simpa [hmin] using thm_ogd_coverage hα0 (by linarith) hη hT hS hInit

end OGDCoverage

/-! ### 4. Trivial Algorithm with Coverage Guarantee (`appendix:trivial_alg`) -/

section TrivialAlgorithm

/-- Block-constant trivial prediction sequence (`eq:trivial_alg`):
`ŝ_t = D` for `1 ≤ t ≤ ⌊(1 - α) * T⌋`, and `ŝ_t = 0` for `⌊(1 - α) * T⌋ + 1 ≤ t ≤ T`. -/
@[expose] noncomputable def trivialPred (α D : ℝ) (T t : ℕ) : ℝ :=
  if t ≤ Nat.floor ((1 - α) * (T : ℝ)) then D else 0

/-- Unfolding lemma for `trivialPred`. -/
theorem trivialPred_def (α D : ℝ) (T t : ℕ) :
    trivialPred α D T t = if t ≤ Nat.floor ((1 - α) * (T : ℝ)) then D else 0 :=
  rfl

/-- **Coverage bound (`basics.tex:76-78`)**: whenever `0 < S_t ≤ D` (note: at `t > ⌊(1-α)T⌋`
where `ŝ_t = 0`, `err_t = 1{0 < S_t}`, so `0 < S_t` is the exact condition under which `ŝ_t = 0`
misses; see `README.md#formalization-notes` for `S_t = 0`), `Err(T) ≤ 1 / T`. -/
theorem trivialPred_coverage_error {α D : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {S : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T) (hS : ∀ t ∈ Finset.Icc 1 T, 0 < S t ∧ S t ≤ D) :
    empiricalCoverageError α S (trivialPred α D T) T ≤ 1 / (T : ℝ) := by
  set k := Nat.floor ((1 - α) * (T : ℝ))
  have h1α_nn : 0 ≤ (1 - α) * (T : ℝ) := mul_nonneg (sub_nonneg.mpr hα1) (by positivity)
  have hk_le_real : (k : ℝ) ≤ (1 - α) * (T : ℝ) := Nat.floor_le h1α_nn
  have hk_lt_real : (1 - α) * (T : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk_le_T : k ≤ T := by
    have h1T : (1 - α) * (T : ℝ) ≤ (T : ℝ) := by nlinarith [show (0 : ℝ) ≤ T by positivity]
    have hk1 : (k : ℝ) ≤ (T : ℝ) := le_trans hk_le_real h1T
    exact_mod_cast hk1
  have herr_sum :
      ∑ t ∈ Finset.Icc 1 T, miscoverage (S t) (trivialPred α D T t) = ((T - k : ℕ) : ℝ) := by
    have hsplit : Finset.Icc 1 T = Finset.Icc 1 k ∪ Finset.Icc (k + 1) T := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 k) (Finset.Icc (k + 1) T) :=
      Finset.disjoint_left.mpr fun _ hx hy ↦ by
        simp only [Finset.mem_Icc] at hx hy
        omega
    rw [hsplit, Finset.sum_union hdisj]
    have h1 : ∑ t ∈ Finset.Icc 1 k, miscoverage (S t) (trivialPred α D T t) = 0 := by
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      have hmem := Finset.mem_Icc.mp ht
      have hSt : S t ≤ D := (hS t (Finset.mem_Icc.mpr ⟨hmem.1, by omega⟩)).2
      rw [trivialPred, ite_eq_left hmem.2, miscoverage_of_le hSt]
    have h2 : ∑ t ∈ Finset.Icc (k + 1) T, miscoverage (S t) (trivialPred α D T t) =
        ((T - k : ℕ) : ℝ) := by
      calc ∑ t ∈ Finset.Icc (k + 1) T, miscoverage (S t) (trivialPred α D T t)
          = ∑ _t ∈ Finset.Icc (k + 1) T, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun t ht ↦ ?_
            have hmem := Finset.mem_Icc.mp ht
            rw [trivialPred, ite_eq_right (by omega),
              miscoverage_of_lt (hS t (Finset.mem_Icc.mpr ⟨by omega, hmem.2⟩)).1]
        _ = ((T - k : ℕ) : ℝ) := by
            simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
            exact_mod_cast (by omega : T + 1 - (k + 1) = T - k)
    rw [h1, h2, zero_add]
  rw [empiricalCoverageError_def, herr_sum]
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  have hk_sub : ((T - k : ℕ) : ℝ) = (T : ℝ) - (k : ℝ) := Nat.cast_sub hk_le_T
  rw [hk_sub, show ((T : ℝ) - (k : ℝ)) / (T : ℝ) - α =
      ((1 - α) * (T : ℝ) - (k : ℝ)) / (T : ℝ) by field_simp [hT_pos.ne']; ring,
    abs_div, abs_of_pos hT_pos]
  exact div_le_div_of_nonneg_right
    (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩) hT_pos.le

/-- **Linear regret of trivial algorithm (`basics.tex:81-99`)**: when `S_t = D / 2` for all `t`,
the comparator `s* = D / 2` achieves total loss `0`, while `trivialPred` suffers loss
`α * (D / 2) * ⌊(1-α)T⌋ + (1-α) * (D / 2) * (T - ⌊(1-α)T⌋) ≥ min α (1-α) * (D / 2) * T`
(matching `α * (1 - α) * D * T` up to floor rounding, which holds as `≥ α (1 - α) D T` when
`α ≤ 1 / 2` and can dip by at most `(2 α - 1) * (D / 2)` when `α > 1 / 2`). -/
theorem trivialPred_const_half_regret {α D : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hD : 0 ≤ D)
    {T : ℕ} (_hT : 1 ≤ T) :
    min α (1 - α) * (D / 2) * (T : ℝ) ≤
      regret α (fun _ ↦ D / 2) (trivialPred α D T) T := by
  have hbound :
      min α (1 - α) * (D / 2) * (T : ℝ) ≤
        intervalRegret α (fun _ ↦ D / 2) (trivialPred α D T) 1 T (D / 2) := by
    rw [intervalRegret_def, Nat.add_sub_cancel_left]
    simp_rw [pinballLoss_self, sub_zero]
    have hterm : ∀ t ∈ Finset.Icc 1 T,
        min α (1 - α) * (D / 2) ≤ pinballLoss α (D / 2) (trivialPred α D T t) := by
      intro t _
      dsimp only [trivialPred]
      by_cases ht : t ≤ Nat.floor ((1 - α) * (T : ℝ))
      · rw [ite_eq_left ht, pinballLoss_of_le (by linarith)]
        have : D - D / 2 = D / 2 := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      · rw [ite_eq_right ht]
        rcases eq_or_lt_of_le hD with rfl | hDpos
        · simp [pinballLoss_self]
        · rw [pinballLoss_of_lt (by positivity : (0 : ℝ) < D / 2)]
          rw [sub_zero]
          exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    calc min α (1 - α) * (D / 2) * (T : ℝ)
        = ∑ _t ∈ Finset.Icc 1 T, min α (1 - α) * (D / 2) := by
          simp [Finset.sum_const, Nat.card_Icc, mul_comm]
      _ ≤ ∑ t ∈ Finset.Icc 1 T, pinballLoss α (D / 2) (trivialPred α D T t) :=
          Finset.sum_le_sum hterm
  have hbdd : BddAbove (Set.range (intervalRegret α (fun _ ↦ D / 2) (trivialPred α D T) 1 T)) := by
    refine ⟨∑ t ∈ Finset.Icc 1 T, pinballLoss α (D / 2) (trivialPred α D T t), ?_⟩
    rintro _ ⟨sStar, rfl⟩
    rw [intervalRegret_def]
    have hsub : Finset.Icc 1 (1 + T - 1) = Finset.Icc 1 T := by rw [Nat.add_sub_cancel_left]
    rw [hsub]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    linarith [pinballLoss_nonneg hα0 hα1 (D / 2) sStar]
  exact hbound.trans (le_ciSup hbdd (D / 2))

end TrivialAlgorithm

end

end Papers.arxiv_2302_07869
