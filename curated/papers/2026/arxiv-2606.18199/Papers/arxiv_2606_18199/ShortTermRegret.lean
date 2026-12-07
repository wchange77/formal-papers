module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Simone Cuonzo and Nina Deliu, "Conformal Prediction Intervals with Tail-Specific Guarantees",
arXiv:2606.18199v1 (2026-06-16), https://arxiv.org/abs/2606.18199v1. Original paper copyright
(c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2606_18199.Adaptive

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Short-Term DtACI Dynamic Regret and Total Quadratic-Excess Bounds

Formalization of unit-interval clipping for conformal miscoverage levels, dynamic regret bounds
for one-sided `DtACI`, pointwise total quadratic-excess bounds, deterministic fixed-point
learning-rate existence on probability spaces, and concrete counterexamples and repairs for two
statement discrepancies in `arXiv:2606.18199` (2026-06-16).

## Main declarations

- **Unit-interval clipping and `DtACI` level bounds**:
  `Papers.«arxiv-2606.18199».clipUnitLevel`, `Papers.«arxiv-2606.18199».clipUnitLevel_def`,
  `Papers.«arxiv-2606.18199».clipUnitLevel_apply`,
  `Papers.«arxiv-2606.18199».clipUnitLevel_mem_Icc`,
  `Papers.«arxiv-2606.18199».clipUnitLevel_eq_self`,
  `Papers.«arxiv-2606.18199».pinballLoss_clipUnitLevel_le`,
  `Papers.«arxiv-2606.18199».conformalQuantile_clipUnitLevel_eq`,
  `Papers.«arxiv-2606.18199».dtaciMeanLevel_mem_Icc`.
- **One-sided `DtACI` dynamic regret**:
  `Papers.«arxiv-2606.18199».prop4_vacuous_grid_ratio_counterexample`,
  `Papers.«arxiv-2606.18199».dtaci_onesided_dynamic_regret_le`,
  `Papers.«arxiv-2606.18199».dtaci_onesided_dynamic_regret_log_le`,
  `Papers.«arxiv-2606.18199».dtaciMeanLevel_dynamic_regret_le`.
- **Total quadratic excess**:
  `Papers.«arxiv-2606.18199».thm4_4_unclipped_pinball_counterexample`,
  `Papers.«arxiv-2606.18199».pinball_to_total_alpha_sq_le_clipped`,
  `Papers.«arxiv-2606.18199».pinball_to_total_alpha_sq_le_unclipped`.
- **Filtration measurability, bounds, and optimal deterministic step size**:
  `Papers.«arxiv-2606.18199».measurable_pinballLoss_comp`,
  `Papers.«arxiv-2606.18199».dtaciProb_measurable`,
  `Papers.«arxiv-2606.18199».dtaciExpectedLossSq_measurable`,
  `Papers.«arxiv-2606.18199».dtaciExpectedLoss_measurable`,
  `Papers.«arxiv-2606.18199».pinballLoss_mem_bound`,
  `Papers.«arxiv-2606.18199».dtaciExpectedLoss_bound`,
  `Papers.«arxiv-2606.18199».dtaciExpectedLossSq_bound`,
  `Papers.«arxiv-2606.18199».exists_dtaci_optimal_eta_integral`.

## Source correspondence

From `main.tex` (Section 4.2, Appendix B, and Appendix C,
`arXiv:2606.18199` (2026-06-16)):

- `\label{prop:dtaci_onesided_regret}` / `\label{_prop:dtaci_onesided_regret}` Part (1):
  `Papers.«arxiv-2606.18199».prop4_vacuous_grid_ratio_counterexample`,
  `Papers.«arxiv-2606.18199».dtaci_onesided_dynamic_regret_le`,
  `Papers.«arxiv-2606.18199».dtaci_onesided_dynamic_regret_log_le`,
  `Papers.«arxiv-2606.18199».dtaciMeanLevel_dynamic_regret_le`.
- `\label{thr:pinball_to_alpha_total_improved}` / `\label{_thr:pinball_to_alpha_total_improved}`
  (`\label{eq:prop_total_improved}`, `\label{eq:prop_total_improved_simpler}`):
  `Papers.«arxiv-2606.18199».thm4_4_unclipped_pinball_counterexample`,
  `Papers.«arxiv-2606.18199».pinball_to_total_alpha_sq_le_clipped`,
  `Papers.«arxiv-2606.18199».pinball_to_total_alpha_sq_le_unclipped`.
- Fixed-point existence for the optimal non-clairvoyant parameter `\eta^\pm`:
  `Papers.«arxiv-2606.18199».exists_dtaci_optimal_eta_integral`.

-/

@[expose] public section

namespace Papers.arxiv_2606_18199

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Unit-interval clipping and aggregated DtACI level range -/

/-- Projection of a miscoverage level `τ : ℝ` onto `[0, 1]`. -/
def clipUnitLevel (τ : ℝ) : ℝ := min (max τ 0) 1

/-- Definitional expansion of `Papers.«arxiv-2606.18199».clipUnitLevel`. -/
theorem clipUnitLevel_def (τ : ℝ) : clipUnitLevel τ = min (max τ 0) 1 := rfl

@[simp, grind =]
theorem clipUnitLevel_apply (τ : ℝ) : clipUnitLevel τ = min (max τ 0) 1 := rfl

/-- The clipped level `clipUnitLevel τ` always lies in `[0, 1]`. -/
theorem clipUnitLevel_mem_Icc (τ : ℝ) : clipUnitLevel τ ∈ Icc (0 : ℝ) 1 := by
  rw [clipUnitLevel_apply]
  exact ⟨le_min (le_max_right τ 0) zero_le_one, min_le_right _ _⟩

/-- For `τ ∈ [0, 1]`, `clipUnitLevel τ = τ`. -/
theorem clipUnitLevel_eq_self {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) : clipUnitLevel τ = τ := by
  rw [clipUnitLevel_apply, max_eq_left hτ.1, min_eq_left hτ.2]

/-- Clipping to `[0, 1]` does not increase `pinballLoss` when `α, β ∈ [0, 1]`. -/
theorem pinballLoss_clipUnitLevel_le {α β : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    (hβ : β ∈ Icc (0 : ℝ) 1) (τ : ℝ) :
    pinballLoss α β (clipUnitLevel τ) ≤ pinballLoss α β τ := by
  rcases lt_or_ge τ 0 with hlt | hge
  · have hclip : clipUnitLevel τ = 0 := by
      rw [clipUnitLevel_apply, max_eq_right hlt.le, min_eq_left zero_le_one]
    rw [hclip, pinballLoss_eq_ite, pinballLoss_eq_ite]
    have hnb1 : ¬ β < 0 := not_lt.mpr hβ.1
    have hnb2 : ¬ β < τ := not_lt.mpr (hlt.le.trans hβ.1)
    simp only [hnb1, hnb2, ↓reduceIte, sub_zero]
    exact mul_le_mul_of_nonneg_left (by linarith) hα.1
  · rcases le_or_gt τ 1 with hle | hgt
    · rw [clipUnitLevel_eq_self ⟨hge, hle⟩]
    · have hclip : clipUnitLevel τ = 1 := by
        rw [clipUnitLevel_apply, max_eq_left (zero_le_one.trans hgt.le), min_eq_right hgt.le]
      rw [hclip, pinballLoss_eq_ite, pinballLoss_eq_ite]
      have hlt2 : β < τ := hβ.2.trans_lt hgt
      simp only [hlt2, ↓reduceIte]
      rcases lt_or_ge β 1 with hb1 | hb1
      · simp only [hb1, ↓reduceIte]
        exact mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hα.2)
      · have hbeq : β = 1 := le_antisymm hβ.2 hb1
        subst hbeq
        simp only [lt_irrefl, ↓reduceIte, sub_self, mul_zero]
        exact mul_nonneg (sub_nonneg.mpr hα.2) (sub_nonneg.mpr hgt.le)

/-- Clipping a miscoverage level to `[0, 1]` leaves `conformalQuantile` unchanged. -/
theorem conformalQuantile_clipUnitLevel_eq (τ : ℝ) {n : ℕ} (calScores : Fin n → ℝ) :
    conformalQuantile (clipUnitLevel τ) calScores = conformalQuantile τ calScores := by
  rcases lt_or_ge τ 0 with hlt | hge
  · have hclip : clipUnitLevel τ = 0 := by
      rw [clipUnitLevel_apply, max_eq_right hlt.le, min_eq_left zero_le_one]
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    rw [hclip, conformalQuantile_of_lt_inv_succ hpos,
      conformalQuantile_of_lt_inv_succ (hlt.trans hpos)]
  · rcases le_or_gt τ 1 with hle | hgt
    · rw [clipUnitLevel_eq_self ⟨hge, hle⟩]
    · have hclip : clipUnitLevel τ = 1 := by
        rw [clipUnitLevel_apply, max_eq_left (zero_le_one.trans hgt.le), min_eq_right hgt.le]
      rw [hclip, conformalQuantile_of_one_le le_rfl, conformalQuantile_of_one_le hgt.le]

/-- The deterministic aggregated level `dtaciMeanLevel` stays within `[-γ_max, 1 + γ_max]`. -/
theorem dtaciMeanLevel_mem_Icc {k : ℕ} [NeZero k] {α : ℝ} {γ α₀ w₀ : Fin k → ℝ}
    {η σ : ℕ → ℝ} {Q : ℕ → ℝ → EReal} {s : ℕ → ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    (hγ : ∀ j, 0 ≤ γ j) (hα₀ : ∀ j, α₀ j ∈ Icc (-γ j) (1 + γ j)) (hw₀ : ∀ j, 0 < w₀ j)
    (hσ : ∀ t, σ t ∈ Icc (0 : ℝ) 1) (hQ_bot : ∀ t, ∀ x < 0, Q t x = ⊥)
    (hQ_top : ∀ t, ∀ x > 1, Q t x = ⊤) (t : ℕ) :
    let γ_max := Finset.univ.sup' Finset.univ_nonempty γ
    dtaciMeanLevel α γ α₀ w₀ η σ Q s t ∈ Icc (-γ_max) (1 + γ_max) := by
  intro γ_max
  have hm : ∀ j : Fin k, dtaciExpertLevel α γ α₀ Q s t j ∈ Icc (-γ_max) (1 + γ_max) := fun j ↦
    let hj := dtaciExpertLevel_mem_Icc (s := s) hα hγ hα₀ hQ_bot hQ_top t j
    have hle : γ j ≤ γ_max := Finset.le_sup' γ (Finset.mem_univ j)
    ⟨by linarith [hj.1], by linarith [hj.2]⟩
  have hsum1 := sum_dtaciProb_eq_one (α := α) (γ := γ) (α₀ := α₀) (η := η) (Q := Q) (s := s)
    hw₀ hσ t
  rw [dtaciMeanLevel_apply]
  refine ⟨?_, ?_⟩
  · calc
      -γ_max = ∑ j : Fin k, dtaciProb α γ α₀ w₀ η σ Q s t j * (-γ_max) := by
        rw [← Finset.sum_mul, hsum1, one_mul]
      _ ≤ ∑ j : Fin k, dtaciProb α γ α₀ w₀ η σ Q s t j * dtaciExpertLevel α γ α₀ Q s t j :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hm j).1 (dtaciProb_nonneg hw₀ hσ t j)
  · calc
      ∑ j : Fin k, dtaciProb α γ α₀ w₀ η σ Q s t j * dtaciExpertLevel α γ α₀ Q s t j
          ≤ ∑ j : Fin k, dtaciProb α γ α₀ w₀ η σ Q s t j * (1 + γ_max) :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hm j).2 (dtaciProb_nonneg hw₀ hσ t j)
      _ = 1 + γ_max := by rw [← Finset.sum_mul, hsum1, one_mul]

/-! ### 2. One-sided DtACI dynamic regret: counterexample and repairs -/

private lemma unitClamp_apply_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    (if x < 0 then (⊥ : EReal) else if 1 < x then ⊤ else (x : EReal)) = (x : EReal) := by
  have hn0 : ¬ x < 0 := not_lt.mpr h0
  have hn1 : ¬ 1 < x := not_lt.mpr h1
  simp only [hn0, hn1, ↓reduceIte]

private lemma unitClamp_apply_of_one_lt {x : ℝ} (h1 : 1 < x) :
    (if x < 0 then (⊥ : EReal) else if 1 < x then ⊤ else (x : EReal)) = (⊤ : EReal) := by
  have hn0 : ¬ x < 0 := not_lt.mpr (zero_le_one.trans h1.le)
  simp only [hn0, h1, ↓reduceIte]

private lemma unitClamp_props :
    let Q : ℕ → ℝ → EReal := fun _ x ↦ if x < 0 then ⊥ else if 1 < x then ⊤ else (x : EReal)
    ∀ t, Monotone (Q t) ∧ (∀ x < 0, Q t x = ⊥) ∧ (∀ x > 1, Q t x = ⊤) := by
  intro Q t
  refine ⟨fun x y hxy ↦ ?_, fun x hx ↦ by simp [Q, hx], fun x hx ↦ unitClamp_apply_of_one_lt hx⟩
  dsimp only [Q]
  split_ifs
  all_goals first | exact le_rfl | exact bot_le | exact le_top |
    exact EReal.coe_le_coe_iff.mpr hxy | linarith

private lemma unitClamp_pinnedBeta_one :
    let Q : ℝ → EReal := fun x ↦ if x < 0 then ⊥ else if 1 < x then ⊤ else (x : EReal)
    dtaciPinnedBeta Q 1 = 0 := by
  intro Q
  rw [dtaciPinnedBeta_def]
  have hS : {β ∈ Icc (0 : ℝ) 1 | ((1 : ℝ) : EReal) ≤ Q (1 - β)} = {0} := by
    ext β
    simp only [mem_ofPred_eq, mem_Icc, mem_singleton_iff]
    constructor
    · rintro ⟨⟨h0, h1⟩, hQ⟩
      by_contra hne
      have hpos : 0 < β := lt_of_le_of_ne h0 (Ne.symm hne)
      have hQeq : Q (1 - β) = ((1 - β : ℝ) : EReal) :=
        unitClamp_apply_of_mem (by linarith) (by linarith)
      rw [hQeq, EReal.coe_le_coe_iff] at hQ
      linarith
    · rintro rfl
      refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
      rw [sub_zero, show Q 1 = ((1 : ℝ) : EReal) from unitClamp_apply_of_mem zero_le_one le_rfl]
  rw [hS, csSup_singleton]

/-- Counterexample showing that replacing `1 ≤ j < k` with `1 < j < k` in the DtACI grid-ratio
assumption breaks the dynamic regret bound already for `k = 2`. -/
theorem prop4_vacuous_grid_ratio_counterexample :
    ∃ (α : ℝ) (γ α₀ w₀ : Fin 2 → ℝ) (η σ : ℕ → ℝ) (Q : ℕ → ℝ → EReal)
      (s αStar : ℕ → ℝ) (η₀ : ℝ),
      let r : ℕ := 0; let s_end : ℕ := 1000000; let len : ℝ := ((s_end - r : ℕ) : ℝ)
      let V : ℝ := ∑ t ∈ Finset.Ico (r + 1) s_end, |αStar t - αStar (t - 1)|
      let γ_max : ℝ := Finset.univ.sup' Finset.univ_nonempty γ
      α = 1 / 2 ∧ α ∈ Icc (0 : ℝ) 1 ∧ γ = ![1 / 2000000, 2] ∧
      α₀ = ![1 / 2, 1 / 2] ∧ w₀ = ![1, 1] ∧ σ = (fun _ ↦ 1 / (2 * len)) ∧
      η = (fun _ ↦ η₀) ∧ 0 ≤ η₀ ∧
      η₀ = Real.sqrt ((Real.log (2 * len) + 2) /
        ∑ t ∈ Finset.Ico r s_end, dtaciExpectedLossSq α γ α₀ w₀ η σ Q s t) ∧
      (∀ j, 0 < γ j) ∧ γ 0 < γ 1 ∧
      (∀ (j : ℕ) (_h1 : 1 < j + 1) (hj : j + 1 < 2),
        γ ⟨j + 1, hj⟩ / γ ⟨j, by omega⟩ ≤ 2) ∧
      Real.sqrt (1 + 1 / len) ≤ γ 1 ∧ γ 0 ≤ Real.sqrt ((V + 1) / len) ∧
      (∀ t, Monotone (Q t) ∧ (∀ x < 0, Q t x = ⊥) ∧ (∀ x > 1, Q t x = ⊤)) ∧
      (∀ t, dtaciPinnedBeta (Q t) (s t) = 0) ∧
      (∀ t ∈ Finset.Ico r s_end, αStar t ∈ Icc (0 : ℝ) 1) ∧ γ_max = 2 ∧
      2 * Real.sqrt ((Real.log (2 * len) + 2) / len) *
          Real.sqrt (len⁻¹ * ∑ t ∈ Finset.Ico r s_end,
            dtaciExpectedLossSq α γ α₀ w₀ η σ Q s t) +
        4 * (1 + γ_max) ^ 2 * Real.sqrt ((V + 1) / len) <
      len⁻¹ * ∑ t ∈ Finset.Ico r s_end, dtaciExpectedLoss α γ α₀ w₀ η σ Q s t -
        len⁻¹ * ∑ t ∈ Finset.Ico r s_end,
          pinballLoss α (dtaciPinnedBeta (Q t) (s t)) (αStar t) := by
  let α : ℝ := 1 / 2; let γ : Fin 2 → ℝ := ![1 / 2000000, 2]
  let α₀ : Fin 2 → ℝ := ![1 / 2, 1 / 2]; let w₀ : Fin 2 → ℝ := ![1, 1]
  let Q : ℕ → ℝ → EReal := fun _ x ↦ if x < 0 then ⊥ else if 1 < x then ⊤ else (x : EReal)
  let s : ℕ → ℝ := fun _ ↦ 1; let αStar : ℕ → ℝ := fun _ ↦ 0
  let σ : ℕ → ℝ := fun _ ↦ 1 / (2 * ((1000000 - 0 : ℕ) : ℝ))
  have hw₀ : ∀ j : Fin 2, 0 < w₀ j := fun j ↦ by fin_cases j <;> norm_num [w₀]
  obtain ⟨η₀, hη₀_nn, hη₀_eq⟩ := exists_dtaci_optimal_eta (α := α) (γ := γ) (α₀ := α₀) (w₀ := w₀)
    (Q := Q) (s_seq := s) (r := 0) (s := 1000000) (by norm_num) hw₀
  let η : ℕ → ℝ := fun _ ↦ η₀
  have hγ_pos : ∀ j : Fin 2, 0 < γ j := fun j ↦ by fin_cases j <;> norm_num [γ]
  have hβ : ∀ t, dtaciPinnedBeta (Q t) (s t) = 0 := fun _ ↦ unitClamp_pinnedBeta_one
  have hexp0 : ∀ t ≤ 1000000, dtaciExpertLevel α γ α₀ Q s t 0 = 1 / 2 - (t : ℝ) / 4000000 := by
    intro t ht
    induction t with
    | zero => simp [dtaciExpertLevel_apply, α₀]
    | succ t ih =>
      have ha := ih (Nat.le_of_succ_le ht)
      have hpos : 0 < dtaciExpertLevel α γ α₀ Q s t 0 := by
        rw [ha]; have : (t : ℝ) < 1000000 := by exact_mod_cast (by omega : t < 1000000)
        linarith
      have hlt1 : dtaciExpertLevel α γ α₀ Q s t 0 < 1 := by
        rw [ha]; linarith [Nat.cast_nonneg (α := ℝ) t]
      have herr : aciErr (Q t) (s t) (dtaciExpertLevel α γ α₀ Q s t 0) = 1 := by
        have hnot : ¬ ((s t : EReal) ≤ Q t (1 - dtaciExpertLevel α γ α₀ Q s t 0)) := by
          dsimp only [Q]
          rw [unitClamp_apply_of_mem (by linarith) (by linarith), EReal.coe_le_coe_iff]
          dsimp only [s]; linarith
        rw [aciErr_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      rw [dtaciExpertLevel_apply, aciLevel_succ, ← dtaciExpertLevel_apply, herr, ha,
        show γ 0 = 1 / 2000000 by norm_num [γ]]
      push_cast; dsimp only [α]; ring
  have hexp1 : ∀ t, dtaciExpertLevel α γ α₀ Q s t 1 = if Even t then 1 / 2 else -1 / 2 := by
    intro t
    induction t with
    | zero => simp [dtaciExpertLevel_apply, α₀]
    | succ t ih =>
      rw [dtaciExpertLevel_apply, aciLevel_succ, ← dtaciExpertLevel_apply, ih]
      have hγ1 : γ 1 = 2 := by norm_num [γ]
      by_cases he : Even t
      · have he1 : ¬ Even (t + 1) := by simpa [Nat.even_add_one] using he
        have hnot : ¬ ((s t : EReal) ≤ Q t (1 - (1 / 2 : ℝ))) := by
          dsimp only [Q]
          rw [unitClamp_apply_of_mem (x := 1 - (1 / 2 : ℝ)) (by norm_num) (by norm_num),
            EReal.coe_le_coe_iff]
          dsimp only [s]; norm_num
        have herr : aciErr (Q t) (s t) (1 / 2) = 1 :=
          by rw [aciErr_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
        simp only [he, he1, ↓reduceIte, herr, hγ1]; dsimp only [α]; norm_num
      · have he1 : Even (t + 1) := by simpa [Nat.even_add_one] using he
        have hle : (s t : EReal) ≤ Q t (1 - (-1 / 2 : ℝ)) := by
          dsimp only [Q]; rw [unitClamp_apply_of_one_lt (by norm_num)]; exact le_top
        have herr : aciErr (Q t) (s t) (-1 / 2) = 0 :=
          by rw [aciErr_apply, ite_eq_left_iff.mpr fun h ↦ absurd hle h]
        simp only [he, he1, ↓reduceIte, herr, hγ1]; dsimp only [α]; norm_num
  have hloss : ∀ t ∈ Finset.Ico 0 1000000,
      1 / 8 ≤ dtaciExpectedLoss α γ α₀ w₀ η σ Q s t ∧
      dtaciExpectedLossSq α γ α₀ w₀ η σ Q s t ≤ 1 / 16 := fun t ht ↦ by
    have htm := Finset.mem_Ico.mp ht
    have hσ_all : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun _ ↦ by dsimp only [σ]; constructor <;> norm_num
    have h0_mem : dtaciExpertLevel α γ α₀ Q s t 0 ∈ Icc (1 / 4 : ℝ) (1 / 2) := by
      rw [hexp0 t htm.2.le]
      have ht_le : (t : ℝ) ≤ 1000000 := by exact_mod_cast htm.2.le
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) t]
    have hl0 : pinballLoss α (dtaciPinnedBeta (Q t) (s t))
        (dtaciExpertLevel α γ α₀ Q s t 0) ∈ Icc (1 / 8 : ℝ) (1 / 4) := by
      rw [hβ t, pinballLoss_eq_ite, ite_eq_left_iff.mpr fun h ↦ absurd (by linarith [h0_mem.1]) h]
      dsimp only [α]; constructor <;> linarith [h0_mem.1, h0_mem.2]
    have hl1 : pinballLoss α (dtaciPinnedBeta (Q t) (s t))
        (dtaciExpertLevel α γ α₀ Q s t 1) = 1 / 4 := by
      rw [hβ t, hexp1 t]; by_cases he : Even t <;>
        simp only [he, ↓reduceIte, pinballLoss_eq_ite] <;> dsimp only [α] <;> norm_num
    have hp0 := dtaciProb_nonneg (α := α) (γ := γ) (α₀ := α₀) (η := η) (Q := Q) (s := s)
      hw₀ hσ_all t 0
    have hp1 := dtaciProb_nonneg (α := α) (γ := γ) (α₀ := α₀) (η := η) (Q := Q) (s := s)
      hw₀ hσ_all t 1
    have hpsum : dtaciProb α γ α₀ w₀ η σ Q s t 0 + dtaciProb α γ α₀ w₀ η σ Q s t 1 = 1 := by
      simpa [Fin.sum_univ_two] using
        sum_dtaciProb_eq_one (α := α) (γ := γ) (α₀ := α₀) (η := η) (Q := Q) (s := s) hw₀ hσ_all t
    rw [dtaciExpectedLoss_apply, dtaciExpectedLossSq_apply, Fin.sum_univ_two, Fin.sum_univ_two, hl1]
    have hsq0 : pinballLoss α (dtaciPinnedBeta (Q t) (s t))
        (dtaciExpertLevel α γ α₀ Q s t 0) ^ 2 ≤ 1 / 16 := by nlinarith [hl0.1, hl0.2]
    exact ⟨by nlinarith [hl0.1], by nlinarith [sq_nonneg (1 / 4 : ℝ)]⟩
  have hLHS : (1 / 8 : ℝ) ≤ ((1000000 - 0 : ℕ) : ℝ)⁻¹ *
      ∑ t ∈ Finset.Ico 0 1000000, dtaciExpectedLoss α γ α₀ w₀ η σ Q s t -
      ((1000000 - 0 : ℕ) : ℝ)⁻¹ *
      ∑ t ∈ Finset.Ico 0 1000000, pinballLoss α (dtaciPinnedBeta (Q t) (s t)) (αStar t) := by
    have hzero : ∑ t ∈ Finset.Ico 0 1000000,
        pinballLoss α (dtaciPinnedBeta (Q t) (s t)) (αStar t) = 0 :=
      Finset.sum_eq_zero fun t _ ↦ by dsimp only [αStar]; rw [hβ t, pinballLoss_self]
    have hsum_ge : (1000000 : ℝ) * (1 / 8) ≤
        ∑ t ∈ Finset.Ico 0 1000000, dtaciExpectedLoss α γ α₀ w₀ η σ Q s t :=
      (by simp : (1000000 : ℝ) * (1 / 8) = ∑ _t ∈ Finset.Ico 0 1000000, (1 / 8 : ℝ)).trans_le
        (Finset.sum_le_sum fun t ht ↦ (hloss t ht).1)
    rw [hzero, mul_zero, sub_zero]; norm_num at hsum_ge ⊢; linarith
  have hSq_le : ((1000000 - 0 : ℕ) : ℝ)⁻¹ *
      ∑ t ∈ Finset.Ico 0 1000000, dtaciExpectedLossSq α γ α₀ w₀ η σ Q s t ≤ 1 / 16 := by
    have hsum_le : ∑ t ∈ Finset.Ico 0 1000000, dtaciExpectedLossSq α γ α₀ w₀ η σ Q s t ≤
        (1000000 : ℝ) * (1 / 16) :=
      (Finset.sum_le_sum fun t ht ↦ (hloss t ht).2).trans_eq (by simp)
    norm_num at hsum_le ⊢; linarith
  have hlog_lt : Real.log (2 * ((1000000 - 0 : ℕ) : ℝ)) < 16 := by
    refine (Real.log_lt_iff_lt_exp (by norm_num)).mpr ?_
    have h7 : (7 : ℝ) < Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [lt_trans (by norm_num : (2.7 : ℝ) < 2.7182818283) Real.exp_one_gt_d9]
    have h7_8 : (7 : ℝ) ^ 8 < Real.exp 16 := by
      rw [show (16 : ℝ) = (8 : ℕ) * (2 : ℝ) by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ h7 (by positivity) (by norm_num)
    norm_num at h7_8 ⊢; linarith
  have hsqrt_log : Real.sqrt ((Real.log (2 * ((1000000 - 0 : ℕ) : ℝ)) + 2) /
      ((1000000 - 0 : ℕ) : ℝ)) < 1 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num at hlog_lt ⊢; linarith
  have hsqrt_sq : Real.sqrt (((1000000 - 0 : ℕ) : ℝ)⁻¹ *
      ∑ t ∈ Finset.Ico 0 1000000, dtaciExpectedLossSq α γ α₀ w₀ η σ Q s t) ≤ 1 / 4 :=
    (Real.sqrt_le_sqrt hSq_le).trans_eq (by
      rw [show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  have hγmax : Finset.univ.sup' Finset.univ_nonempty γ = 2 :=
    le_antisymm (Finset.sup'_le _ _ fun j _ ↦ by fin_cases j <;> norm_num [γ])
      (Finset.le_sup' γ (Finset.mem_univ (1 : Fin 2)))
  have hV : ∑ t ∈ Finset.Ico (0 + 1) 1000000, |αStar t - αStar (t - 1)| = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ by simp [αStar]
  refine ⟨α, γ, α₀, w₀, η, σ, Q, s, αStar, η₀, rfl, ⟨by norm_num, by norm_num⟩, rfl, rfl, rfl,
    rfl, rfl, hη₀_nn, hη₀_eq, hγ_pos, by norm_num [γ], fun j h1 hj ↦ by omega, ?_, ?_,
    unitClamp_props, hβ, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, hγmax, ?_⟩
  · rw [show γ 1 = 2 by norm_num [γ], Real.sqrt_le_iff]; norm_num
  · rw [show γ 0 = 1 / 2000000 by norm_num [γ], hV, Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  · rw [hγmax, hV]
    have h1 : 2 * Real.sqrt ((Real.log (2 * ((1000000 - 0 : ℕ) : ℝ)) + 2) /
          ((1000000 - 0 : ℕ) : ℝ)) *
        Real.sqrt (((1000000 - 0 : ℕ) : ℝ)⁻¹ *
          ∑ t ∈ Finset.Ico 0 1000000, dtaciExpectedLossSq α γ α₀ w₀ η σ Q s t) < 1 / 200 := by
      have hnn := Real.sqrt_nonneg ((Real.log (2 * ((1000000 - 0 : ℕ) : ℝ)) + 2) /
        ((1000000 - 0 : ℕ) : ℝ))
      nlinarith
    have h2 : 4 * (1 + (2 : ℝ)) ^ 2 *
        Real.sqrt ((0 + 1) / ((1000000 - 0 : ℕ) : ℝ)) = 36 / 1000 := by
      rw [show ((0 + 1) / ((1000000 - 0 : ℕ) : ℝ)) = (1 / 1000 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
      norm_num
    linarith

section RepairedProp4

variable {k : ℕ} [NeZero k]

/-- Repaired one-sided DtACI dynamic regret bound with the full adjacent grid-ratio condition
`1 ≤ j < k` (i.e. `γ_{j+1} / γ_j ≤ 2` for all `j + 1 < k`). -/
theorem dtaci_onesided_dynamic_regret_le {α : ℝ} {γ α₀ w₀ : Fin k → ℝ} {η σ : ℕ → ℝ}
    {Q : ℕ → ℝ → EReal} {s_seq αStar : ℕ → ℝ} {r s : ℕ} (hrs : r < s)
    (hα : α ∈ Icc (0 : ℝ) 1) (hw₀ : ∀ j, 0 < w₀ j) (hw₀_eq : r = 0 → ∀ i j, w₀ i = w₀ j)
    (hα₀ : ∀ j, α₀ j ∈ Icc (-γ j) (1 + γ j)) (hγ_pos : ∀ j, 0 < γ j)
    (hγ_ratio : ∀ (j : ℕ) (hj : j + 1 < k), γ ⟨j + 1, hj⟩ / γ ⟨j, by omega⟩ ≤ 2)
    (hγ_top : Real.sqrt (1 + 1 / ((s - r : ℕ) : ℝ)) ≤
      γ ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩)
    (hγ_bot : γ 0 ≤ Real.sqrt ((∑ t ∈ Finset.Ico (r + 1) s,
      |αStar t - αStar (t - 1)| + 1) / ((s - r : ℕ) : ℝ)))
    (hσ : ∀ t, σ t = 1 / (2 * ((s - r : ℕ) : ℝ)))
    (hη : ∀ t, η t = Real.sqrt ((Real.log ((k : ℝ) * ((s - r : ℕ) : ℝ)) + 2) /
      ∑ t' ∈ Finset.Ico r s, dtaciExpectedLossSq α γ α₀ w₀ η σ Q s_seq t'))
    (hQ_mono : ∀ t, Monotone (Q t)) (hQ_bot : ∀ t, ∀ x < 0, Q t x = ⊥)
    (hQ_top : ∀ t, ∀ x > 1, Q t x = ⊤)
    (hαStar : ∀ t ∈ Finset.Ico r s, αStar t ∈ Icc (0 : ℝ) 1) :
    let len : ℝ := ((s - r : ℕ) : ℝ)
    let V : ℝ := ∑ t ∈ Finset.Ico (r + 1) s, |αStar t - αStar (t - 1)|
    let γ_max := Finset.univ.sup' Finset.univ_nonempty γ
    len⁻¹ * ∑ t ∈ Finset.Ico r s, dtaciExpectedLoss α γ α₀ w₀ η σ Q s_seq t -
        len⁻¹ * ∑ t ∈ Finset.Ico r s, pinballLoss α (dtaciPinnedBeta (Q t) (s_seq t)) (αStar t) ≤
      2 * Real.sqrt ((Real.log ((k : ℝ) * len) + 2) / len) *
          Real.sqrt (len⁻¹ * ∑ t ∈ Finset.Ico r s, dtaciExpectedLossSq α γ α₀ w₀ η σ Q s_seq t) +
        4 * (1 + γ_max) ^ 2 * Real.sqrt ((V + 1) / len) := by
  have h1_le : (1 : ℝ) ≤ ((s - r : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hrs
  have hσ_all : ∀ t, σ t ∈ Icc (0 : ℝ) 1 := fun t ↦ by
    rw [hσ t]; exact ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have h_init : (0 < r ∧ 1 / (2 * ((s - r : ℕ) : ℝ)) ≤ σ (r - 1)) ∨
      (r = 0 ∧ ∀ i j, w₀ i = w₀ j) := by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · exact Or.inr ⟨rfl, hw₀_eq rfl⟩
    · exact Or.inl ⟨hr, le_of_eq (hσ (r - 1)).symm⟩
  exact dtaci_dynamic_regret_le hrs hα hw₀ hα₀ hγ_pos hγ_ratio hγ_top hγ_bot hσ hη
    (dtaciProb_ge_inv_two_mul hrs hw₀ hσ_all h_init) hQ_mono hQ_bot hQ_top hαStar

private lemma two_div_three_lt_log_two : (2 / 3 : ℝ) < Real.log 2 := by
  rw [← Real.exp_lt_exp, Real.exp_log two_pos]
  have h272 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp2 : Real.exp 2 < 2 ^ 3 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos (1 : ℝ)]
  have hpow : (Real.exp (2 / 3)) ^ 3 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  by_contra hle; push Not at hle
  linarith [pow_le_pow_left₀ (by norm_num) hle 3]

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

/-- Log-absorbed form of the repaired one-sided DtACI dynamic regret bound for `2 ≤ |I|`. -/
theorem dtaci_onesided_dynamic_regret_log_le {α : ℝ} {γ α₀ w₀ : Fin k → ℝ} {η σ : ℕ → ℝ}
    {Q : ℕ → ℝ → EReal} {s_seq αStar : ℕ → ℝ} {r s : ℕ} (hI : 2 ≤ s - r)
    (hα : α ∈ Icc (0 : ℝ) 1) (hw₀ : ∀ j, 0 < w₀ j) (hw₀_eq : r = 0 → ∀ i j, w₀ i = w₀ j)
    (hα₀ : ∀ j, α₀ j ∈ Icc (-γ j) (1 + γ j)) (hγ_pos : ∀ j, 0 < γ j)
    (hγ_ratio : ∀ (j : ℕ) (hj : j + 1 < k), γ ⟨j + 1, hj⟩ / γ ⟨j, by omega⟩ ≤ 2)
    (hγ_top : Real.sqrt (1 + 1 / ((s - r : ℕ) : ℝ)) ≤
      γ ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩)
    (hγ_bot : γ 0 ≤ Real.sqrt ((∑ t ∈ Finset.Ico (r + 1) s,
      |αStar t - αStar (t - 1)| + 1) / ((s - r : ℕ) : ℝ)))
    (hσ : ∀ t, σ t = 1 / (2 * ((s - r : ℕ) : ℝ)))
    (hη : ∀ t, η t = Real.sqrt ((Real.log ((k : ℝ) * ((s - r : ℕ) : ℝ)) + 2) /
      ∑ t' ∈ Finset.Ico r s, dtaciExpectedLossSq α γ α₀ w₀ η σ Q s_seq t'))
    (hQ_mono : ∀ t, Monotone (Q t)) (hQ_bot : ∀ t, ∀ x < 0, Q t x = ⊥)
    (hQ_top : ∀ t, ∀ x > 1, Q t x = ⊤)
    (hαStar : ∀ t ∈ Finset.Ico r s, αStar t ∈ Icc (0 : ℝ) 1) :
    let len : ℝ := ((s - r : ℕ) : ℝ)
    let V : ℝ := ∑ t ∈ Finset.Ico (r + 1) s, |αStar t - αStar (t - 1)|
    let γ_max := Finset.univ.sup' Finset.univ_nonempty γ
    len⁻¹ * ∑ t ∈ Finset.Ico r s, dtaciExpectedLoss α γ α₀ w₀ η σ Q s_seq t -
        len⁻¹ * ∑ t ∈ Finset.Ico r s, pinballLoss α (dtaciPinnedBeta (Q t) (s_seq t)) (αStar t) ≤
      12 * (1 + γ_max) ^ 2 * Real.sqrt (Real.log ((k : ℝ) * len) / len) +
        4 * (1 + γ_max) ^ 2 * Real.sqrt (V / len) := by
  intro len V γ_max
  have hrs : r < s := by omega
  have hbase := dtaci_onesided_dynamic_regret_le hrs hα hw₀ hw₀_eq hα₀ hγ_pos hγ_ratio
    hγ_top hγ_bot hσ hη hQ_mono hQ_bot hQ_top hαStar
  dsimp only at hbase
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (NeZero.pos k)
  have hlen2 : (2 : ℝ) ≤ len := by change (2 : ℝ) ≤ ((s - r : ℕ) : ℝ); exact_mod_cast hI
  have hlp : 0 < len := by linarith
  have hlog_ge : (2 / 3 : ℝ) < Real.log ((k : ℝ) * len) :=
    lt_of_lt_of_le two_div_three_lt_log_two (Real.log_le_log (by norm_num) (by nlinarith))
  have hγmax_pos : 0 < γ_max :=
    (Finset.lt_sup'_iff Finset.univ_nonempty).mpr ⟨0, Finset.mem_univ _, hγ_pos 0⟩
  have hσ_all : ∀ t, σ t ∈ Icc (0 : ℝ) 1 := fun t ↦ by
    rw [hσ t]; exact ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have hloss_sq_le : ∀ t, dtaciExpectedLossSq α γ α₀ w₀ η σ Q s_seq t ≤ (1 + γ_max) ^ 2 := by
    intro t; rw [dtaciExpectedLossSq_apply]
    calc ∑ j : Fin k, dtaciProb α γ α₀ w₀ η σ Q s_seq t j *
          pinballLoss α (dtaciPinnedBeta (Q t) (s_seq t)) (dtaciExpertLevel α γ α₀ Q s_seq t j) ^ 2
        ≤ ∑ j : Fin k, dtaciProb α γ α₀ w₀ η σ Q s_seq t j * (1 + γ_max) ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_
            (dtaciProb_nonneg hw₀ hσ_all t j)
          have hβ := dtaciPinnedBeta_mem_Icc (Q t) (s_seq t)
          have ha := dtaciExpertLevel_mem_Icc (s := s_seq) hα (fun i ↦ (hγ_pos i).le) hα₀
            hQ_bot hQ_top t j
          have hleγ : γ j ≤ γ_max := Finset.le_sup' γ (Finset.mem_univ j)
          have hl_nn := pinballLoss_nonneg hα (dtaciPinnedBeta (Q t) (s_seq t))
            (dtaciExpertLevel α γ α₀ Q s_seq t j)
          have hl_le : pinballLoss α (dtaciPinnedBeta (Q t) (s_seq t))
              (dtaciExpertLevel α γ α₀ Q s_seq t j) ≤ 1 + γ_max := by
            rw [pinballLoss_eq_ite]; split_ifs <;> nlinarith [hα.1, hα.2, hβ.1, hβ.2, ha.1, ha.2]
          nlinarith
      _ = (1 + γ_max) ^ 2 := by rw [← Finset.sum_mul, sum_dtaciProb_eq_one hw₀ hσ_all t, one_mul]
  have hsqrt_sq : Real.sqrt (len⁻¹ * ∑ t ∈ Finset.Ico r s,
      dtaciExpectedLossSq α γ α₀ w₀ η σ Q s_seq t) ≤ 1 + γ_max := by
    refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by linarith))
    calc len⁻¹ * ∑ t ∈ Finset.Ico r s, dtaciExpectedLossSq α γ α₀ w₀ η σ Q s_seq t
        ≤ len⁻¹ * ∑ _t ∈ Finset.Ico r s, (1 + γ_max) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ hloss_sq_le t)
            (inv_nonneg.mpr hlp.le)
      _ = (1 + γ_max) ^ 2 := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          change len⁻¹ * (len * (1 + γ_max) ^ 2) = _; field_simp [hlp.ne']
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_log2 : Real.sqrt ((Real.log ((k : ℝ) * len) + 2) / len) ≤
      2 * Real.sqrt (Real.log ((k : ℝ) * len) / len) := by
    rw [show (2 : ℝ) * Real.sqrt (Real.log ((k : ℝ) * len) / len) =
        Real.sqrt ((4 * Real.log ((k : ℝ) * len)) / len) by
      rw [show (4 * Real.log ((k : ℝ) * len)) / len =
        4 * (Real.log ((k : ℝ) * len) / len) by ring, Real.sqrt_mul (by norm_num), hsqrt4]]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hlp.le)
  have hsqrt_V1 : Real.sqrt ((V + 1) / len) ≤ Real.sqrt (V / len) + Real.sqrt (1 / len) := by
    rw [add_div]; exact sqrt_add_le_sqrt_add_sqrt
      (div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hlp.le) (div_nonneg zero_le_one hlp.le)
  have hsqrt_one : Real.sqrt (1 / len) ≤ 2 * Real.sqrt (Real.log ((k : ℝ) * len) / len) := by
    rw [show (2 : ℝ) * Real.sqrt (Real.log ((k : ℝ) * len) / len) =
        Real.sqrt ((4 * Real.log ((k : ℝ) * len)) / len) by
      rw [show (4 * Real.log ((k : ℝ) * len)) / len =
        4 * (Real.log ((k : ℝ) * len) / len) by ring, Real.sqrt_mul (by norm_num), hsqrt4]]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hlp.le)
  have h1γ_le : 1 + γ_max ≤ (1 + γ_max) ^ 2 := by nlinarith
  have hterm1 : 2 * Real.sqrt ((Real.log ((k : ℝ) * len) + 2) / len) *
      Real.sqrt (len⁻¹ * ∑ t ∈ Finset.Ico r s, dtaciExpectedLossSq α γ α₀ w₀ η σ Q s_seq t) ≤
      4 * (1 + γ_max) ^ 2 * Real.sqrt (Real.log ((k : ℝ) * len) / len) := by
    have h : 2 * Real.sqrt ((Real.log ((k : ℝ) * len) + 2) / len) *
          Real.sqrt (len⁻¹ * ∑ t ∈ Finset.Ico r s, dtaciExpectedLossSq α γ α₀ w₀ η σ Q s_seq t) ≤
        2 * (2 * Real.sqrt (Real.log ((k : ℝ) * len) / len)) * (1 + γ_max) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_log2 (by norm_num)) hsqrt_sq
        (by positivity) (by positivity)
    have h' : 2 * (2 * Real.sqrt (Real.log ((k : ℝ) * len) / len)) * (1 + γ_max) ≤
        4 * (1 + γ_max) ^ 2 * Real.sqrt (Real.log ((k : ℝ) * len) / len) := by
      rw [show 2 * (2 * Real.sqrt (Real.log ((k : ℝ) * len) / len)) * (1 + γ_max) =
        4 * (1 + γ_max) * Real.sqrt (Real.log ((k : ℝ) * len) / len) by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    exact h.trans h'
  have hterm2 : 4 * (1 + γ_max) ^ 2 * Real.sqrt ((V + 1) / len) ≤
      4 * (1 + γ_max) ^ 2 * Real.sqrt (V / len) +
        8 * (1 + γ_max) ^ 2 * Real.sqrt (Real.log ((k : ℝ) * len) / len) := by
    have h := mul_le_mul_of_nonneg_left (hsqrt_V1.trans (add_le_add le_rfl hsqrt_one))
      (show (0 : ℝ) ≤ 4 * (1 + γ_max) ^ 2 by positivity)
    linarith
  linarith

/-- Deterministic-aggregation version of the repaired one-sided DtACI dynamic regret bound. -/
theorem dtaciMeanLevel_dynamic_regret_le {α : ℝ} {γ α₀ w₀ : Fin k → ℝ} {η σ : ℕ → ℝ}
    {Q : ℕ → ℝ → EReal} {s_seq αStar : ℕ → ℝ} {r s : ℕ} (hrs : r < s)
    (hα : α ∈ Icc (0 : ℝ) 1) (hw₀ : ∀ j, 0 < w₀ j) (hw₀_eq : r = 0 → ∀ i j, w₀ i = w₀ j)
    (hα₀ : ∀ j, α₀ j ∈ Icc (-γ j) (1 + γ j)) (hγ_pos : ∀ j, 0 < γ j)
    (hγ_ratio : ∀ (j : ℕ) (hj : j + 1 < k), γ ⟨j + 1, hj⟩ / γ ⟨j, by omega⟩ ≤ 2)
    (hγ_top : Real.sqrt (1 + 1 / ((s - r : ℕ) : ℝ)) ≤
      γ ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩)
    (hγ_bot : γ 0 ≤ Real.sqrt ((∑ t ∈ Finset.Ico (r + 1) s,
      |αStar t - αStar (t - 1)| + 1) / ((s - r : ℕ) : ℝ)))
    (hσ : ∀ t, σ t = 1 / (2 * ((s - r : ℕ) : ℝ)))
    (hη : ∀ t, η t = Real.sqrt ((Real.log ((k : ℝ) * ((s - r : ℕ) : ℝ)) + 2) /
      ∑ t' ∈ Finset.Ico r s, dtaciExpectedLossSq α γ α₀ w₀ η σ Q s_seq t'))
    (hQ_mono : ∀ t, Monotone (Q t)) (hQ_bot : ∀ t, ∀ x < 0, Q t x = ⊥)
    (hQ_top : ∀ t, ∀ x > 1, Q t x = ⊤)
    (hαStar : ∀ t ∈ Finset.Ico r s, αStar t ∈ Icc (0 : ℝ) 1) :
    let len : ℝ := ((s - r : ℕ) : ℝ)
    let V : ℝ := ∑ t ∈ Finset.Ico (r + 1) s, |αStar t - αStar (t - 1)|
    let γ_max := Finset.univ.sup' Finset.univ_nonempty γ
    len⁻¹ * ∑ t ∈ Finset.Ico r s,
        pinballLoss α (dtaciPinnedBeta (Q t) (s_seq t)) (dtaciMeanLevel α γ α₀ w₀ η σ Q s_seq t) -
        len⁻¹ * ∑ t ∈ Finset.Ico r s, pinballLoss α (dtaciPinnedBeta (Q t) (s_seq t)) (αStar t) ≤
      2 * Real.sqrt ((Real.log ((k : ℝ) * len) + 2) / len) *
          Real.sqrt (len⁻¹ * ∑ t ∈ Finset.Ico r s, dtaciExpectedLossSq α γ α₀ w₀ η σ Q s_seq t) +
        4 * (1 + γ_max) ^ 2 * Real.sqrt ((V + 1) / len) := by
  intro len V γ_max
  have h1_le : (1 : ℝ) ≤ len := by
    change (1 : ℝ) ≤ ((s - r : ℕ) : ℝ); exact_mod_cast Nat.sub_pos_of_lt hrs
  have hσ_all : ∀ t, σ t ∈ Icc (0 : ℝ) 1 := fun t ↦ by
    rw [hσ t]; exact ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have hconv : len⁻¹ * ∑ t ∈ Finset.Ico r s,
      pinballLoss α (dtaciPinnedBeta (Q t) (s_seq t)) (dtaciMeanLevel α γ α₀ w₀ η σ Q s_seq t) ≤
      len⁻¹ * ∑ t ∈ Finset.Ico r s, dtaciExpectedLoss α γ α₀ w₀ η σ Q s_seq t :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦
      pinballLoss_dtaciMeanLevel_le_expectedLoss α Q s_seq hw₀ hσ_all t)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact (sub_le_sub_right hconv _).trans (dtaci_onesided_dynamic_regret_le hrs hα hw₀ hw₀_eq
    hα₀ hγ_pos hγ_ratio hγ_top hγ_bot hσ hη hQ_mono hQ_bot hQ_top hαStar)

end RepairedProp4

/-! ### 3. Total-level quadratic excess bound: counterexample and two repairs -/

private lemma unitVolume_props :
    let P : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    IsProbabilityMeasure P ∧ P (Icc (0 : ℝ) 1)ᶜ = 0 ∧
      (∀ u, MeasurableSet u → u ⊆ Icc (0 : ℝ) 1 → 1 * volume.real u ≤ P.real u) ∧
      P.real (Iio (1 / 10 : ℝ)) = 1 / 10 := by
  intro P
  have hIcc : volume (Icc (0 : ℝ) 1) = 1 := by simp [Real.volume_Icc]
  have hprob : IsProbabilityMeasure P := ⟨by
    change volume.restrict (Icc (0 : ℝ) 1) Set.univ = 1
    rw [Measure.restrict_apply_univ]; exact hIcc⟩
  have hsupp : P (Icc (0 : ℝ) 1)ᶜ = 0 := by
    dsimp only [P]
    rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]
  have hdens : ∀ u, MeasurableSet u → u ⊆ Icc (0 : ℝ) 1 → 1 * volume.real u ≤ P.real u := by
    intro u hu hsub
    dsimp only [P]
    rw [one_mul, Measure.real, Measure.real, Measure.restrict_apply hu, inter_eq_left.mpr hsub]
  have hquant : P.real (Iio (1 / 10 : ℝ)) = 1 / 10 := by
    dsimp only [P]
    rw [Measure.real, Measure.restrict_apply measurableSet_Iio]
    have hinter : Iio (1 / 10 : ℝ) ∩ Icc (0 : ℝ) 1 = Ico (0 : ℝ) (1 / 10) := by
      ext x; simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
      constructor
      · rintro ⟨h1, h20, _⟩; exact ⟨h20, h1⟩
      · rintro ⟨h0, h1⟩; exact ⟨h1, h0, by linarith⟩
    rw [hinter, Real.volume_Ico]
    norm_num
  exact ⟨hprob, hsupp, hdens, hquant⟩

private lemma unitVolume_pinball_excess_neg {τ : ℝ} (hτ : τ < 0) :
    let P : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    (∫ x, pinballLoss (1 / 10) x τ ∂P) - ∫ x, pinballLoss (1 / 10) x (1 / 10) ∂P =
      1 / 200 - (1 / 10) * τ := by
  intro P
  have ⟨_, hsupp, _, hquant⟩ := unitVolume_props
  rw [integral_pinballLoss_sub_eq hsupp hquant τ,
    ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith)]
  have hcongr : (Ico τ (1 / 10) : Set ℝ) =ᵐ[P] Ico (0 : ℝ) (1 / 10) := by
    have hae : ∀ᵐ x ∂P, x ∈ Icc (0 : ℝ) 1 := ae_iff.mpr hsupp
    filter_upwards [hae] with x hx
    simp only [mem_Ico]
    exact ⟨fun h ↦ ⟨hx.1, h.2⟩, fun h ↦ ⟨hτ.le.trans h.1, h.2⟩⟩
  rw [setIntegral_congr_set hcongr]
  have hinter : Ico (0 : ℝ) (1 / 10) ∩ Icc (0 : ℝ) 1 = Ico (0 : ℝ) (1 / 10) :=
    inter_eq_left.mpr fun x hx ↦ ⟨hx.1, hx.2.le.trans (by norm_num)⟩
  have hset : ∫ x in Ico (0 : ℝ) (1 / 10), (x - τ) ∂P =
      ∫ x in Ico (0 : ℝ) (1 / 10), (x - τ) ∂volume := by
    dsimp only [P]
    rw [Measure.restrict_restrict measurableSet_Ico, hinter]
  rw [hset, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  have hd : ∀ x ∈ uIcc (0 : ℝ) (1 / 10),
      HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 - τ * t) (x - τ) x := fun x _ ↦
    (((hasDerivAt_pow 2 x).div_const 2).sub ((hasDerivAt_id x).const_mul τ)).congr_deriv
      (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_id.sub continuous_const).intervalIntegrable 0 (1 / 10))]
  ring

/-- Counterexample showing that the unclipped total quadratic-excess inequality with constant
`4 / p_min` fails at `t = 1` for a genuine 3-expert DtACI trajectory. -/
theorem thm4_4_unclipped_pinball_counterexample :
    ∃ (α : ℝ) (γ α₀ w₀ : Fin 3 → ℝ) (η σ : ℕ → ℝ) (Q : ℕ → ℝ → EReal)
      (s : ℕ → ℝ) (P : Measure ℝ) (αStar : ℝ),
      let α₁ : Fin 3 → ℝ := fun j ↦ dtaciExpertLevel α γ α₀ Q s 1 j
      let αMean₁ : ℝ := dtaciMeanLevel α γ α₀ w₀ η σ Q s 1
      let G_mean : ℝ := (∫ x, pinballLoss α x αMean₁ ∂P) - ∫ x, pinballLoss α x αStar ∂P
      let G_exp : Fin 3 → ℝ := fun j ↦
        (∫ x, pinballLoss α x (α₁ j) ∂P) - ∫ x, pinballLoss α x αStar ∂P
      IsProbabilityMeasure P ∧
      P (Icc (0 : ℝ) 1)ᶜ = 0 ∧
      (∀ u, MeasurableSet u → u ⊆ Icc (0 : ℝ) 1 → 1 * volume.real u ≤ P.real u) ∧
      P.real (Iio αStar) = α ∧
      α = 1 / 10 ∧ αStar = 1 / 10 ∧
      γ = ![1 / 2, 1, 2] ∧
      α₀ = ![1 / 10, 1 / 10, 1 / 10] ∧
      w₀ = ![1, 1, 1] ∧
      σ = (fun _ ↦ 1 / 4) ∧
      η = (fun _ ↦ 1) ∧
      (∀ (j : ℕ) (hj : j + 1 < 3), γ ⟨j + 1, hj⟩ / γ ⟨j, by omega⟩ ≤ 2) ∧
      Real.sqrt (1 + 1 / 2) ≤ γ 2 ∧
      γ 0 ≤ Real.sqrt (1 / 2) ∧
      (∀ j, α₁ j ≤ -(7 / 20)) ∧
      αMean₁ ≤ -(7 / 20) ∧
      (4 / (1 : ℝ)) * (G_mean + G_mean) < ((αMean₁ + αMean₁) - (αStar + αStar)) ^ 2 ∧
      (∀ jL jU : Fin 3,
        (4 / (1 : ℝ)) * (G_exp jL + G_exp jU) < ((α₁ jL + α₁ jU) - (αStar + αStar)) ^ 2) := by
  let α : ℝ := 1 / 10
  let γ : Fin 3 → ℝ := ![1 / 2, 1, 2]
  let α₀ : Fin 3 → ℝ := ![1 / 10, 1 / 10, 1 / 10]
  let w₀ : Fin 3 → ℝ := ![1, 1, 1]
  let σ : ℕ → ℝ := fun _ ↦ 1 / 4
  let η : ℕ → ℝ := fun _ ↦ 1
  let Q : ℕ → ℝ → EReal := fun _ x ↦ if x < 0 then ⊥ else if 1 < x then ⊤ else (x : EReal)
  let s : ℕ → ℝ := fun _ ↦ 1
  let P : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  let αStar : ℝ := 1 / 10
  have ⟨hprob, hsupp, hdens, hquant⟩ := unitVolume_props
  have hw₀ : ∀ j : Fin 3, 0 < w₀ j := fun j ↦ by fin_cases j <;> norm_num [w₀]
  have hσ_all : ∀ t, σ t ∈ Icc (0 : ℝ) 1 := fun _ ↦ by dsimp only [σ]; constructor <;> norm_num
  have herr0 : ∀ j : Fin 3, aciErr (Q 0) (s 0) (α₀ j) = 1 := fun j ↦ by
    have hα0j : α₀ j = 1 / 10 := by fin_cases j <;> norm_num [α₀]
    have hnot : ¬ ((s 0 : EReal) ≤ Q 0 (1 - α₀ j)) := by
      rw [hα0j]
      have hQval : Q 0 (1 - (1 / 10 : ℝ)) = ((9 / 10 : ℝ) : EReal) := by
        rw [show (1 : ℝ) - 1 / 10 = 9 / 10 by norm_num]
        exact unitClamp_apply_of_mem (by norm_num) (by norm_num)
      rw [hQval, EReal.coe_le_coe_iff]; dsimp only [s]; norm_num
    rw [aciErr_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
  have hα₁ : ∀ j : Fin 3, dtaciExpertLevel α γ α₀ Q s 1 j = α₀ j + γ j * (1 / 10 - 1) := by
    intro j
    rw [dtaciExpertLevel_apply, aciLevel_succ, aciLevel_zero, herr0 j]
  have hα₁_le : ∀ j : Fin 3, dtaciExpertLevel α γ α₀ Q s 1 j ≤ -(7 / 20) := fun j ↦ by
    rw [hα₁ j]; fin_cases j <;> norm_num [α₀, γ]
  have hMean_le : dtaciMeanLevel α γ α₀ w₀ η σ Q s 1 ≤ -(7 / 20) := by
    rw [dtaciMeanLevel_apply]
    calc
      ∑ j : Fin 3, dtaciProb α γ α₀ w₀ η σ Q s 1 j * dtaciExpertLevel α γ α₀ Q s 1 j
          ≤ ∑ j : Fin 3, dtaciProb α γ α₀ w₀ η σ Q s 1 j * (-(7 / 20)) :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hα₁_le j) (dtaciProb_nonneg hw₀ hσ_all 1 j)
      _ = -(7 / 20) := by
        rw [← Finset.sum_mul, sum_dtaciProb_eq_one hw₀ hσ_all 1, one_mul]
  refine ⟨α, γ, α₀, w₀, η, σ, Q, s, P, αStar, hprob, hsupp, hdens, hquant, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, fun j hj ↦ ?_, ?_, ?_, hα₁_le, hMean_le, ?_, fun jL jU ↦ ?_⟩
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> norm_num [γ]
  · rw [show γ 2 = 2 by norm_num [γ], Real.sqrt_le_iff]; norm_num
  · rw [show γ 0 = 1 / 2 by norm_num [γ], Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  · have hm_neg : dtaciMeanLevel α γ α₀ w₀ η σ Q s 1 < 0 := by linarith
    have hG := unitVolume_pinball_excess_neg hm_neg
    dsimp only at hG ⊢
    rw [hG]
    nlinarith [sq_pos_of_ne_zero (show dtaciMeanLevel α γ α₀ w₀ η σ Q s 1 +
      dtaciMeanLevel α γ α₀ w₀ η σ Q s 1 ≠ 0 by linarith)]
  · have hneg1 : dtaciExpertLevel α γ α₀ Q s 1 jL < 0 := by linarith [hα₁_le jL]
    have hneg2 : dtaciExpertLevel α γ α₀ Q s 1 jU < 0 := by linarith [hα₁_le jU]
    have hG1 := unitVolume_pinball_excess_neg hneg1
    have hG2 := unitVolume_pinball_excess_neg hneg2
    dsimp only at hG1 hG2 ⊢
    rw [hG1, hG2]
    nlinarith [sq_pos_of_ne_zero (show dtaciExpertLevel α γ α₀ Q s 1 jL +
      dtaciExpertLevel α γ α₀ Q s 1 jU ≠ 0 by linarith)]

private lemma sq_add_sub_add_le_of_sq_sub_le {τL τU aL aU exL exU cL cU c_min : ℝ}
    (hcL : 0 < cL) (hcU : 0 < cU) (hc_min : 0 < c_min)
    (hc_leL : c_min ≤ cL) (hc_leU : c_min ≤ cU)
    (hL : cL * (τL - aL) ^ 2 ≤ exL) (hU : cU * (τU - aU) ^ 2 ≤ exU) :
    (τL + τU - (aL + aU)) ^ 2 ≤ (Real.sqrt (exL / cL) + Real.sqrt (exU / cU)) ^ 2 ∧
      (τL + τU - (aL + aU)) ^ 2 ≤ (2 / c_min) * (exL + exU) := by
  have hsqL : (τL - aL) ^ 2 ≤ exL / cL := (le_div_iff₀ hcL).mpr (by linarith)
  have hsqU : (τU - aU) ^ 2 ≤ exU / cU := (le_div_iff₀ hcU).mpr (by linarith)
  have hexL_nn : 0 ≤ exL := le_trans (mul_nonneg hcL.le (sq_nonneg _)) hL
  have hexU_nn : 0 ≤ exU := le_trans (mul_nonneg hcU.le (sq_nonneg _)) hU
  have habsL : |τL - aL| ≤ Real.sqrt (exL / cL) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsqL
  have habsU : |τU - aU| ≤ Real.sqrt (exU / cU) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsqU
  have htot_abs : |τL + τU - (aL + aU)| ≤ Real.sqrt (exL / cL) + Real.sqrt (exU / cU) :=
    (show |τL + τU - (aL + aU)| = |(τL - aL) + (τU - aU)| by ring_nf) ▸
      (abs_add_le _ _).trans (add_le_add habsL habsU)
  have h1 : (τL + τU - (aL + aU)) ^ 2 ≤ (Real.sqrt (exL / cL) + Real.sqrt (exU / cU)) ^ 2 := by
    rw [← sq_abs (τL + τU - (aL + aU))]; exact pow_le_pow_left₀ (abs_nonneg _) htot_abs 2
  have hsq2 : (Real.sqrt (exL / cL) + Real.sqrt (exU / cU)) ^ 2 ≤ 2 * (exL / cL + exU / cU) := by
    have h0 : 0 ≤ (Real.sqrt (exL / cL) - Real.sqrt (exU / cU)) ^ 2 := sq_nonneg _
    rw [sub_sq] at h0; rw [add_sq]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h0 ⊢; linarith
  have hc1 : exL / cL ≤ exL / c_min := div_le_div_of_nonneg_left hexL_nn hc_min hc_leL
  have hc2 : exU / cU ≤ exU / c_min := div_le_div_of_nonneg_left hexU_nn hc_min hc_leU
  exact ⟨h1, h1.trans (hsq2.trans (by
    linarith [show 2 * (exL / c_min + exU / c_min) = (2 / c_min) * (exL + exU) by ring]))⟩

/-- Repaired total quadratic-excess bound (Version A) for levels `τL, τU ∈ [0, 1]`. -/
theorem pinball_to_total_alpha_sq_le_clipped {PL PU : Measure ℝ}
    [IsProbabilityMeasure PL] [IsProbabilityMeasure PU]
    (h_suppL : PL (Icc (0 : ℝ) 1)ᶜ = 0) (h_suppU : PU (Icc (0 : ℝ) 1)ᶜ = 0)
    {αL αU αStarL αStarU pL pU τL τU : ℝ}
    (h_quantL : PL.real (Iio αStarL) = αL) (h_quantU : PU.real (Iio αStarU) = αU)
    (hαStarL : αStarL ∈ Icc (0 : ℝ) 1) (hαStarU : αStarU ∈ Icc (0 : ℝ) 1)
    (hpL : 0 < pL) (hpU : 0 < pU)
    (h_densL : ∀ u, MeasurableSet u → u ⊆ Icc (0 : ℝ) 1 → pL * volume.real u ≤ PL.real u)
    (h_densU : ∀ u, MeasurableSet u → u ⊆ Icc (0 : ℝ) 1 → pU * volume.real u ≤ PU.real u)
    (hτL : τL ∈ Icc (0 : ℝ) 1) (hτU : τU ∈ Icc (0 : ℝ) 1) :
    let exL : ℝ := (∫ x, pinballLoss αL x τL ∂PL) - ∫ x, pinballLoss αL x αStarL ∂PL
    let exU : ℝ := (∫ x, pinballLoss αU x τU ∂PU) - ∫ x, pinballLoss αU x αStarU ∂PU
    (τL + τU - (αStarL + αStarU)) ^ 2 ≤
        (Real.sqrt (2 * exL / pL) + Real.sqrt (2 * exU / pU)) ^ 2 ∧
      (τL + τU - (αStarL + αStarU)) ^ 2 ≤ (4 / min pL pU) * (exL + exU) := by
  intro exL exU
  have h := sq_add_sub_add_le_of_sq_sub_le (div_pos hpL zero_lt_two) (div_pos hpU zero_lt_two)
    (div_pos (lt_min hpL hpU) zero_lt_two) (div_le_div_of_nonneg_right (min_le_left _ _)
    zero_le_two) (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
    (integral_pinballLoss_sub_ge_of_density h_suppL h_quantL hαStarL h_densL hτL)
    (integral_pinballLoss_sub_ge_of_density h_suppU h_quantU hαStarU h_densU hτU)
  rw [show 2 * exL / pL = exL / (pL / 2) by ring, show 2 * exU / pU = exU / (pU / 2) by ring,
    show 4 / min pL pU = 2 / (min pL pU / 2) by ring]
  exact h

/-- Repaired total quadratic-excess bound (Version B) for unclipped levels in `[-gL, 1 + gL]` and
`[-gU, 1 + gU]`. -/
theorem pinball_to_total_alpha_sq_le_unclipped {PL PU : Measure ℝ}
    [IsProbabilityMeasure PL] [IsProbabilityMeasure PU]
    (h_suppL : PL (Icc (0 : ℝ) 1)ᶜ = 0) (h_suppU : PU (Icc (0 : ℝ) 1)ᶜ = 0)
    {αL αU αStarL αStarU pL pU gL gU τL τU : ℝ}
    (hαL : αL ∈ Ioo (0 : ℝ) 1) (hαU : αU ∈ Ioo (0 : ℝ) 1)
    (h_quantL : PL.real (Iio αStarL) = αL) (h_quantU : PU.real (Iio αStarU) = αU)
    (hαStarL : αStarL ∈ Icc (0 : ℝ) 1) (hαStarU : αStarU ∈ Icc (0 : ℝ) 1)
    (hpL : 0 < pL) (hpU : 0 < pU)
    (h_densL : ∀ u, MeasurableSet u → u ⊆ Icc (0 : ℝ) 1 → pL * volume.real u ≤ PL.real u)
    (h_densU : ∀ u, MeasurableSet u → u ⊆ Icc (0 : ℝ) 1 → pU * volume.real u ≤ PU.real u)
    (hτL : τL ∈ Icc (-gL) (1 + gL)) (hτU : τU ∈ Icc (-gU) (1 + gU)) :
    let cL : ℝ := min (pL / 4) (min αL (1 - αL) / (2 * max gL 1))
    let cU : ℝ := min (pU / 4) (min αU (1 - αU) / (2 * max gU 1))
    let c_min : ℝ := min cL cU
    let exL : ℝ := (∫ x, pinballLoss αL x τL ∂PL) - ∫ x, pinballLoss αL x αStarL ∂PL
    let exU : ℝ := (∫ x, pinballLoss αU x τU ∂PU) - ∫ x, pinballLoss αU x αStarU ∂PU
    (τL + τU - (αStarL + αStarU)) ^ 2 ≤ (Real.sqrt (exL / cL) + Real.sqrt (exU / cU)) ^ 2 ∧
      (τL + τU - (αStarL + αStarU)) ^ 2 ≤ (2 / c_min) * (exL + exU) := by
  intro cL cU c_min exL exU
  have hcL : 0 < cL := lt_min (by positivity)
    (div_pos (lt_min hαL.1 (sub_pos.mpr hαL.2)) (by positivity))
  have hcU : 0 < cU := lt_min (by positivity)
    (div_pos (lt_min hαU.1 (sub_pos.mpr hαU.2)) (by positivity))
  exact sq_add_sub_add_le_of_sq_sub_le hcL hcU (lt_min hcL hcU) (min_le_left _ _)
    (min_le_right _ _) (integral_pinballLoss_sub_ge_of_density_Icc h_suppL h_quantL
    ⟨hαL.1.le, hαL.2.le⟩ hαStarL h_densL hτL) (integral_pinballLoss_sub_ge_of_density_Icc h_suppU
    h_quantU ⟨hαU.1.le, hαU.2.le⟩ hαStarU h_densU hτU)

/-! ### 4. Filtration measurability, uniform bounds, and fixed-point step size -/

/-- Measurability of `ω ↦ pinballLoss α (β ω) (τ ω)` with respect to any `σ`-algebra `m`. -/
theorem measurable_pinballLoss_comp {Ω : Type*} {m : MeasurableSpace Ω} (α : ℝ)
    {β τ : Ω → ℝ} (hβ : Measurable[m] β) (hτ : Measurable[m] τ) :
    Measurable[m] (fun ω ↦ pinballLoss α (β ω) (τ ω)) := by
  simp_rw [pinballLoss_apply]
  exact (measurable_const.mul (hβ.sub hτ)).sub (measurable_const.min (hβ.sub hτ))

private lemma dtaciWeight_measurable {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m₀) {k : ℕ} {α : ℝ} {γ α₀ w₀ : Fin k → ℝ} {η σ : ℕ → ℝ}
    {Q : ℕ → Ω → ℝ → EReal} {s_seq : ℕ → Ω → ℝ}
    (hβ_meas : ∀ t, Measurable[ℱ (t + 1)] (fun ω ↦ dtaciPinnedBeta (Q t ω) (s_seq t ω)))
    (hα_meas : ∀ t j, Measurable[ℱ t]
      (fun ω ↦ dtaciExpertLevel α γ α₀ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t j)) :
    ∀ t j, Measurable[ℱ t]
      (fun ω ↦ dtaciWeight α γ α₀ w₀ η σ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t j) := by
  intro t
  induction t with
  | zero => intro j; simp_rw [dtaciWeight_zero]; exact measurable_const
  | succ t ih =>
    intro j; simp_rw [dtaciWeight_succ, dtaciTildeWeight_apply]
    have htw : ∀ i : Fin k, Measurable[ℱ (t + 1)] (fun ω ↦
        dtaciWeight α γ α₀ w₀ η σ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t i *
          Real.exp (-η t * pinballLoss α (dtaciPinnedBeta (Q t ω) (s_seq t ω))
            (dtaciExpertLevel α γ α₀ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t i))) := fun i ↦
      ((ih i).mono (ℱ.mono t.le_succ) le_rfl).mul
        (Real.measurable_exp.comp (measurable_const.mul (measurable_pinballLoss_comp α
          (hβ_meas t) ((hα_meas t i).mono (ℱ.mono t.le_succ) le_rfl))))
    exact (measurable_const.mul (htw j)).add
      (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ htw i))

/-- `ℱ t`-measurability of the `DtACI` aggregation probability `dtaciProb` at step `t`. -/
theorem dtaciProb_measurable {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m₀) {k : ℕ} {α : ℝ} {γ α₀ w₀ : Fin k → ℝ} {η σ : ℕ → ℝ}
    {Q : ℕ → Ω → ℝ → EReal} {s_seq : ℕ → Ω → ℝ}
    (hβ_meas : ∀ t, Measurable[ℱ (t + 1)] (fun ω ↦ dtaciPinnedBeta (Q t ω) (s_seq t ω)))
    (hα_meas : ∀ t j, Measurable[ℱ t]
      (fun ω ↦ dtaciExpertLevel α γ α₀ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t j)) :
    ∀ t j, Measurable[ℱ t]
      (fun ω ↦ dtaciProb α γ α₀ w₀ η σ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t j) := fun t j ↦ by
  simp_rw [dtaciProb_apply]
  exact (dtaciWeight_measurable ℱ hβ_meas hα_meas t j).div
    (Finset.measurable_sum _ fun i _ ↦ dtaciWeight_measurable ℱ hβ_meas hα_meas t i)

/-- `ℱ (t + 1)`-measurability of the expected squared pinball loss `dtaciExpectedLossSq`. -/
theorem dtaciExpectedLossSq_measurable {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m₀) {k : ℕ} {α : ℝ} {γ α₀ w₀ : Fin k → ℝ} {η σ : ℕ → ℝ}
    {Q : ℕ → Ω → ℝ → EReal} {s_seq : ℕ → Ω → ℝ}
    (hβ_meas : ∀ t, Measurable[ℱ (t + 1)] (fun ω ↦ dtaciPinnedBeta (Q t ω) (s_seq t ω)))
    (hα_meas : ∀ t j, Measurable[ℱ t]
      (fun ω ↦ dtaciExpertLevel α γ α₀ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t j)) :
    ∀ t, Measurable[ℱ (t + 1)]
      (fun ω ↦ dtaciExpectedLossSq α γ α₀ w₀ η σ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t) :=
  fun t ↦ by
    simp_rw [dtaciExpectedLossSq_apply]
    exact Finset.measurable_sum _ fun j _ ↦
      ((dtaciProb_measurable ℱ hβ_meas hα_meas t j).mono (ℱ.mono t.le_succ) le_rfl).mul
        ((measurable_pinballLoss_comp α (hβ_meas t)
          ((hα_meas t j).mono (ℱ.mono t.le_succ) le_rfl)).pow_const 2)

/-- `ℱ (t + 1)`-measurability of the expected pinball loss `dtaciExpectedLoss`. -/
theorem dtaciExpectedLoss_measurable {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m₀) {k : ℕ} {α : ℝ} {γ α₀ w₀ : Fin k → ℝ} {η σ : ℕ → ℝ}
    {Q : ℕ → Ω → ℝ → EReal} {s_seq : ℕ → Ω → ℝ}
    (hβ_meas : ∀ t, Measurable[ℱ (t + 1)] (fun ω ↦ dtaciPinnedBeta (Q t ω) (s_seq t ω)))
    (hα_meas : ∀ t j, Measurable[ℱ t]
      (fun ω ↦ dtaciExpertLevel α γ α₀ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t j)) :
    ∀ t, Measurable[ℱ (t + 1)]
      (fun ω ↦ dtaciExpectedLoss α γ α₀ w₀ η σ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t) :=
  fun t ↦ by
    simp_rw [dtaciExpectedLoss_apply]
    exact Finset.measurable_sum _ fun j _ ↦
      ((dtaciProb_measurable ℱ hβ_meas hα_meas t j).mono (ℱ.mono t.le_succ) le_rfl).mul
        (measurable_pinballLoss_comp α (hβ_meas t)
          ((hα_meas t j).mono (ℱ.mono t.le_succ) le_rfl))

/-- Uniform bound `0 ≤ pinballLoss α β τ ≤ 1 + B` for `α, β ∈ [0, 1]` and `τ ∈ [-B, 1 + B]`. -/
theorem pinballLoss_mem_bound {α β τ B : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    (hβ : β ∈ Icc (0 : ℝ) 1) (hτ : τ ∈ Icc (-B) (1 + B)) :
    0 ≤ pinballLoss α β τ ∧ pinballLoss α β τ ≤ 1 + B := by
  refine ⟨pinballLoss_nonneg hα _ _, ?_⟩
  rw [pinballLoss_eq_ite]; split_ifs <;> nlinarith [hα.1, hα.2, hβ.1, hβ.2, hτ.1, hτ.2]

/-- Uniform bound `0 ≤ dtaciExpectedLoss ... t ≤ 1 + γ_max`. -/
theorem dtaciExpectedLoss_bound {k : ℕ} [NeZero k] {α : ℝ} {γ α₀ w₀ : Fin k → ℝ}
    {η σ : ℕ → ℝ} {Q : ℕ → ℝ → EReal} {s_seq : ℕ → ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    (hγ : ∀ j, 0 ≤ γ j) (hα₀ : ∀ j, α₀ j ∈ Icc (-γ j) (1 + γ j)) (hw₀ : ∀ j, 0 < w₀ j)
    (hσ : ∀ t, σ t ∈ Icc (0 : ℝ) 1) (hQ_bot : ∀ t, ∀ x < 0, Q t x = ⊥)
    (hQ_top : ∀ t, ∀ x > 1, Q t x = ⊤) (t : ℕ) :
    let γ_max := Finset.univ.sup' Finset.univ_nonempty γ
    0 ≤ dtaciExpectedLoss α γ α₀ w₀ η σ Q s_seq t ∧
      dtaciExpectedLoss α γ α₀ w₀ η σ Q s_seq t ≤ 1 + γ_max := by
  intro γ_max; rw [dtaciExpectedLoss_apply]
  refine ⟨Finset.sum_nonneg fun j _ ↦ mul_nonneg (dtaciProb_nonneg hw₀ hσ t j)
    (pinballLoss_nonneg hα _ _), ?_⟩
  calc ∑ j : Fin k, dtaciProb α γ α₀ w₀ η σ Q s_seq t j *
        pinballLoss α (dtaciPinnedBeta (Q t) (s_seq t)) (dtaciExpertLevel α γ α₀ Q s_seq t j)
      ≤ ∑ j : Fin k, dtaciProb α γ α₀ w₀ η σ Q s_seq t j * (1 + γ_max) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (by
          have ha := dtaciExpertLevel_mem_Icc (s := s_seq) hα hγ hα₀ hQ_bot hQ_top t j
          have hle := Finset.le_sup' γ (Finset.mem_univ j)
          exact (pinballLoss_mem_bound hα (dtaciPinnedBeta_mem_Icc (Q t) (s_seq t))
            (τ := dtaciExpertLevel α γ α₀ Q s_seq t j) (B := γ_max)
            ⟨by linarith [ha.1], by linarith [ha.2]⟩).2) (dtaciProb_nonneg hw₀ hσ t j)
    _ = 1 + γ_max := by rw [← Finset.sum_mul, sum_dtaciProb_eq_one hw₀ hσ t, one_mul]

/-- Uniform bound `0 ≤ dtaciExpectedLossSq ... t ≤ (1 + γ_max)^2`. -/
theorem dtaciExpectedLossSq_bound {k : ℕ} [NeZero k] {α : ℝ} {γ α₀ w₀ : Fin k → ℝ}
    {η σ : ℕ → ℝ} {Q : ℕ → ℝ → EReal} {s_seq : ℕ → ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    (hγ : ∀ j, 0 ≤ γ j) (hα₀ : ∀ j, α₀ j ∈ Icc (-γ j) (1 + γ j)) (hw₀ : ∀ j, 0 < w₀ j)
    (hσ : ∀ t, σ t ∈ Icc (0 : ℝ) 1) (hQ_bot : ∀ t, ∀ x < 0, Q t x = ⊥)
    (hQ_top : ∀ t, ∀ x > 1, Q t x = ⊤) (t : ℕ) :
    let γ_max := Finset.univ.sup' Finset.univ_nonempty γ
    0 ≤ dtaciExpectedLossSq α γ α₀ w₀ η σ Q s_seq t ∧
      dtaciExpectedLossSq α γ α₀ w₀ η σ Q s_seq t ≤ (1 + γ_max) ^ 2 := by
  intro γ_max; rw [dtaciExpectedLossSq_apply]
  refine ⟨Finset.sum_nonneg fun j _ ↦ mul_nonneg (dtaciProb_nonneg hw₀ hσ t j) (sq_nonneg _), ?_⟩
  calc ∑ j : Fin k, dtaciProb α γ α₀ w₀ η σ Q s_seq t j *
        pinballLoss α (dtaciPinnedBeta (Q t) (s_seq t)) (dtaciExpertLevel α γ α₀ Q s_seq t j) ^ 2
      ≤ ∑ j : Fin k, dtaciProb α γ α₀ w₀ η σ Q s_seq t j * (1 + γ_max) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (by
          have ha := dtaciExpertLevel_mem_Icc (s := s_seq) hα hγ hα₀ hQ_bot hQ_top t j
          have hle := Finset.le_sup' γ (Finset.mem_univ j)
          have hl := pinballLoss_mem_bound hα (dtaciPinnedBeta_mem_Icc (Q t) (s_seq t))
            (τ := dtaciExpertLevel α γ α₀ Q s_seq t j) (B := γ_max)
            ⟨by linarith [ha.1], by linarith [ha.2]⟩
          nlinarith) (dtaciProb_nonneg hw₀ hσ t j)
    _ = (1 + γ_max) ^ 2 := by rw [← Finset.sum_mul, sum_dtaciProb_eq_one hw₀ hσ t, one_mul]

/-- Existence of a deterministic fixed-point learning rate `η₀ ≥ 0` solving
`η₀ = √((log(k * |I|) + 2) / ∫ ω, ∑ t ∈ I, dtaciExpectedLossSq ... ∂P)`. -/
theorem exists_dtaci_optimal_eta_integral {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} [NeZero k] {α : ℝ} {γ α₀ w₀ : Fin k → ℝ}
    {Q : ℕ → Ω → ℝ → EReal} {s_seq : ℕ → Ω → ℝ} {r s : ℕ} (hrs : r < s)
    (hα : α ∈ Icc (0 : ℝ) 1) (hγ : ∀ j, 0 ≤ γ j) (hα₀ : ∀ j, α₀ j ∈ Icc (-γ j) (1 + γ j))
    (hw₀ : ∀ j, 0 < w₀ j) (hQ_bot : ∀ t ω, ∀ x < 0, Q t ω x = ⊥)
    (hQ_top : ∀ t ω, ∀ x > 1, Q t ω x = ⊤)
    (hβ_meas : ∀ t, Measurable (fun ω ↦ dtaciPinnedBeta (Q t ω) (s_seq t ω)))
    (hα_meas : ∀ t j, Measurable
      (fun ω ↦ dtaciExpertLevel α γ α₀ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t j)) :
    let σ : ℕ → ℝ := fun _ ↦ 1 / (2 * ((s - r : ℕ) : ℝ))
    ∃ η₀ : ℝ, 0 ≤ η₀ ∧
      η₀ = Real.sqrt ((Real.log ((k : ℝ) * ((s - r : ℕ) : ℝ)) + 2) /
        ∫ ω, ∑ t ∈ Finset.Ico r s, dtaciExpectedLossSq α γ α₀ w₀ (fun _ ↦ η₀) σ
          (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t ∂P) := by
  intro σ; let len : ℝ := ((s - r : ℕ) : ℝ)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (NeZero.pos k)
  have hl1 : (1 : ℝ) ≤ len := by
    change (1 : ℝ) ≤ ((s - r : ℕ) : ℝ); exact_mod_cast Nat.sub_pos_of_lt hrs
  have hσ_all : ∀ t, σ t ∈ Icc (0 : ℝ) 1 := fun _ ↦
    ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  let ℱ₀ : Filtration ℕ m₀ := ⟨fun _ ↦ m₀, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  let S_fun : ℝ → Ω → ℝ := fun x ω ↦ ∑ t ∈ Finset.Ico r s,
    dtaciExpectedLossSq α γ α₀ w₀ (fun _ ↦ x) σ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t
  let S : ℝ → ℝ := fun x ↦ ∫ ω, S_fun x ω ∂P
  let C : ℝ := Real.log ((k : ℝ) * len) + 2
  have hC : 0 < C := by linarith [Real.log_nonneg (one_le_mul_of_one_le_of_one_le hk1 hl1)]
  let γ_max : ℝ := Finset.univ.sup' Finset.univ_nonempty γ
  have hS_meas : ∀ x, Measurable (S_fun x) := fun _ ↦
    Finset.measurable_sum _ fun t _ ↦ dtaciExpectedLossSq_measurable ℱ₀ hβ_meas hα_meas t
  have hS_nn : ∀ x ω, 0 ≤ S_fun x ω := fun _ ω ↦ Finset.sum_nonneg fun t _ ↦
    (dtaciExpectedLossSq_bound hα hγ hα₀ hw₀ hσ_all (fun t ↦ hQ_bot t ω)
      (fun t ↦ hQ_top t ω) t).1
  have hS_le : ∀ x ω, S_fun x ω ≤ len * (1 + γ_max) ^ 2 := fun _ ω ↦
    (Finset.sum_le_sum fun t _ ↦ (dtaciExpectedLossSq_bound hα hγ hα₀ hw₀ hσ_all
      (fun t ↦ hQ_bot t ω) (fun t ↦ hQ_top t ω) t).2).trans_eq (by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul])
  have hS_int : ∀ x, Integrable (S_fun x) P := fun x ↦ Integrable.of_bound
    (hS_meas x).aestronglyMeasurable (len * (1 + γ_max) ^ 2) (ae_of_all P fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hS_nn x ω)]; exact hS_le x ω)
  by_cases hS0 : S 0 = 0
  · refine ⟨0, le_rfl, ?_⟩; change 0 = Real.sqrt (C / S 0); rw [hS0, div_zero, Real.sqrt_zero]
  · have hS0_pos : 0 < S 0 := lt_of_le_of_ne (integral_nonneg fun ω ↦ hS_nn 0 ω) (Ne.symm hS0)
    let ℓ : Ω → ℕ → Fin k → ℝ := fun ω t j ↦
      pinballLoss α (dtaciPinnedBeta (Q t ω) (s_seq t ω))
        (dtaciExpertLevel α γ α₀ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t j)
    let L2 : Ω → ℝ := fun ω ↦ ∑ t ∈ Finset.Ico r s, ∑ j : Fin k, ℓ ω t j ^ 2
    have hL2_meas : Measurable L2 := Finset.measurable_sum _ fun t _ ↦
      Finset.measurable_sum _ fun j _ ↦
        (measurable_pinballLoss_comp α (hβ_meas t) (hα_meas t j)).pow_const 2
    have hS0_le_L2 : ∀ ω, S_fun 0 ω ≤ L2 ω := fun ω ↦ Finset.sum_le_sum fun t _ ↦ by
      rw [dtaciExpectedLossSq_apply]; exact Finset.sum_le_sum fun j _ ↦
        mul_le_of_le_one_left (sq_nonneg _) (dtaciProb_le_one hw₀ hσ_all t j)
    have hL2_le : ∀ ω, L2 ω ≤ (k : ℝ) * len * (1 + γ_max) ^ 2 := fun ω ↦ by
      calc L2 ω ≤ ∑ _t ∈ Finset.Ico r s, ∑ _j : Fin k, (1 + γ_max) ^ 2 :=
            Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun j _ ↦ by
              have ha := dtaciExpertLevel_mem_Icc (s := fun n ↦ s_seq n ω) hα hγ hα₀
                (fun t ↦ hQ_bot t ω) (fun t ↦ hQ_top t ω) t j
              have hle := Finset.le_sup' γ (Finset.mem_univ j)
              have hl := pinballLoss_mem_bound hα (dtaciPinnedBeta_mem_Icc (Q t ω) (s_seq t ω))
                (τ := dtaciExpertLevel α γ α₀ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t j)
                (B := γ_max) ⟨by linarith [ha.1], by linarith [ha.2]⟩
              nlinarith
        _ = (k : ℝ) * len * (1 + γ_max) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.card_Ico,
            nsmul_eq_mul]; change len * ((k : ℝ) * (1 + γ_max) ^ 2) = _; ring
    have hL2_int : Integrable L2 P := Integrable.of_bound hL2_meas.aestronglyMeasurable
      ((k : ℝ) * len * (1 + γ_max) ^ 2) (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; exact hL2_le ω)
    have hIL2_pos : 0 < ∫ ω, L2 ω ∂P :=
      lt_of_lt_of_le hS0_pos (integral_mono (hS_int 0) hL2_int hS0_le_L2)
    let p_min : ℝ := min (1 / (2 * (k : ℝ) * len))
      (Finset.univ.inf' Finset.univ_nonempty (fun j ↦ w₀ j / ∑ i : Fin k, w₀ i))
    have hpm : 0 < p_min := lt_min (by positivity) ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr
      fun j _ ↦ div_pos (hw₀ j) (Finset.sum_pos (fun i _ ↦ hw₀ i) Finset.univ_nonempty))
    have hS_ge_pt : ∀ x ω, p_min * L2 ω ≤ S_fun x ω := fun x ω ↦ by
      rw [show p_min * L2 ω = ∑ t ∈ Finset.Ico r s, ∑ j : Fin k, p_min * ℓ ω t j ^ 2 by
        dsimp only [L2]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦
          Finset.mul_sum _ _ _]
      refine Finset.sum_le_sum fun t _ ↦ ?_; rw [dtaciExpectedLossSq_apply]
      refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      cases t with
      | zero => rw [dtaciProb_apply, dtaciWeight_zero]
                exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ j))
      | succ m =>
        have heq : 1 / (2 * (k : ℝ) * len) = σ m / (k : ℝ) := by dsimp only [σ]; ring
        exact (min_le_left _ _).trans (heq.le.trans (dtaciProb_ge_sigma_div hw₀ hσ_all m j))
    have hS_ge : ∀ x, p_min * ∫ ω, L2 ω ∂P ≤ S x := fun x ↦ by
      rw [← integral_const_mul]
      exact integral_mono (hL2_int.const_mul p_min) (hS_int x) (hS_ge_pt x)
    have hcw : ∀ ω t j, Continuous (fun x : ℝ ↦
        dtaciWeight α γ α₀ w₀ (fun _ ↦ x) σ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t j) :=
      fun ω t ↦ by
        induction t with
        | zero => intro j; simp only [dtaciWeight_zero]; exact continuous_const
        | succ t ih =>
          intro j; simp only [dtaciWeight_succ, dtaciTildeWeight_apply]
          have htw : ∀ i, Continuous (fun x : ℝ ↦
              dtaciWeight α γ α₀ w₀ (fun _ ↦ x) σ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t i *
                Real.exp (-x * ℓ ω t i)) := fun i ↦
            (ih i).mul (Real.continuous_exp.comp ((continuous_neg).mul continuous_const))
          exact (continuous_const.mul (htw j)).add (continuous_const.mul (by fun_prop))
    have hcS : Continuous S := continuous_of_dominated
      (fun x ↦ (hS_meas x).aestronglyMeasurable)
      (fun x ↦ ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hS_nn x ω)]; exact hS_le x ω)
      (integrable_const (len * (1 + γ_max) ^ 2)) (ae_of_all P fun ω ↦ by
        have hcp : ∀ t j, Continuous (fun x : ℝ ↦
            dtaciProb α γ α₀ w₀ (fun _ ↦ x) σ (fun n ↦ Q n ω) (fun n ↦ s_seq n ω) t j) :=
          fun t j ↦ (hcw ω t j).div (by fun_prop)
            (fun _ ↦ (sum_dtaciWeight_pos hw₀ hσ_all t).ne')
        dsimp only [S_fun]; simp_rw [dtaciExpectedLossSq_apply]; fun_prop)
    have hm_pos : 0 < p_min * ∫ ω, L2 ω ∂P := mul_pos hpm hIL2_pos
    let M : ℝ := Real.sqrt (C / (p_min * ∫ ω, L2 ω ∂P))
    have hgc : ContinuousOn (fun x ↦ Real.sqrt (C / S x) - x) (Icc 0 M) :=
      (Real.continuous_sqrt.comp (continuous_const.div hcS
        (fun x ↦ (lt_of_lt_of_le hm_pos (hS_ge x)).ne'))).continuousOn.sub continuousOn_id
    have hgM : Real.sqrt (C / S M) - M ≤ 0 := by
      linarith [Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hC.le hm_pos (hS_ge M))]
    obtain ⟨η₀, hm, he⟩ := intermediate_value_Icc' (Real.sqrt_nonneg _) hgc ⟨hgM, by simp⟩
    exact ⟨η₀, hm.1, by linarith⟩

end Papers.arxiv_2606_18199
