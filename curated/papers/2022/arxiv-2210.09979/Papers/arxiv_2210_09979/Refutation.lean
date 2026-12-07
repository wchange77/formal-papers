module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakytzhan Kurmanbek, Elina Robeva,
   "Multivariate Super-Resolution without Separation", arXiv:2210.09979,
   https://arxiv.org/abs/2210.09979. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09979.NoisyErrorBounds
public import PaperLib.Analysis.Approximation.TchebychevSystem.TStarSystem

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Refutation of Near-Support Dual Certificate Proposition (`arXiv:2210.09979`, Proposition `prop:2`)

Formalizes the step functions `F^+_{t'}` and `F^-_{t'}`, proves that the `T^*`-system hypotheses
of `prop:2` (`main.tex:507-514`) and `theo:2` (`main.tex:414-415`) are jointly and individually
vacuous (`F^+_{t'}` and `F^-_{t'}` cannot both form `T^*`-systems, and `F^+_{t'}` alone cannot
form a `T^*`-system for any `φ` when `ε < 1 / 4`), refutes `prop:2` even with all `T^*` conditions
dropped using a positive continuous `T`-system with a cusp weight, refutes the Appendix F product
formula for `d = 3`, and records a shifted-Gaussian non-vacuity witness for the sound standing
hypotheses.

## Main declarations

* `Papers.arxiv_2210_09979.stepPlus`, `Papers.arxiv_2210_09979.stepMinus`: step functions
  `F^+_{t'}` and `F^-_{t'}` from `main.tex:427-436`.
* `Papers.arxiv_2210_09979.prop_2_tstar_plus_minus_contradiction`: `{F^+_{t'}} ∪ φ` and
  `{F^-_{t'}} ∪ φ` cannot both be `T^*_{K, ε}`-systems.
* `Papers.arxiv_2210_09979.prop_2_tstar_plus_impossible`: `{F^+_{t'}} ∪ φ` cannot be a
  `T^*_{K, ε}`-system for `0 < ε < 1 / 4` and `t' ∈ (ε, 1 - ε)`.
* `Papers.arxiv_2210_09979.prop_2_hypotheses_vacuous`: vacuity of both the `F^±` and `F^+`
  conditions in `prop:2` (`main.tex:510-511`) and `theo:2` (`main.tex:414-415`).
* `Papers.arxiv_2210_09979.prop_2_of_tsystem_refuted`: refutation of `prop:2` under all sound
  standing hypotheses (positive `T`-systems, `Even M`, `2K + 2 ≤ M`, `2ε < sep`).
* `Papers.arxiv_2210_09979.prop_2_apx_F_refuted`: refutation of the `apx:F` `(-1)^(d-1)`
  product construction at `d = 3`.
* `Papers.arxiv_2210_09979.prop_2_standing_hypotheses_nonvacuous`: shifted-Gaussian witness
  satisfying the sound standing hypotheses of `prop:2` at `d = 3, K = 1, M = 4`.

## Source correspondence

* `main.tex` (`prop:2`, `theo:2`, `apx:F`, `main.tex:414-436`,
  `507-514`, `717-752`).

## Formalization Notes

* `prop:2` (`main.tex:507-514`) and `apx:F` (`main.tex:717-752`) are irreparably false: the `T^*`
  assumptions on `F^±` and `F^+` are unsatisfiable, dropping the vacuous `T^*` conditions fails to
  yield `Q⁰` for positive continuous `T`-systems (`prop_2_of_tsystem_refuted`), and the Appendix F
  product construction yields `α > 1` for odd `d ≥ 3`, mismatches `-1 + α`, and violates `Q⁰ ≥ -1`.
-/

public section

namespace Papers.arxiv_2210_09979

open Filter MeasureTheory Set Topology
open scoped BigOperators Matrix

/-! ### 1. Step Functions `F^+_{t'}` and `F^-_{t'}` -/

section StepFunctions

/-- Positive step function `F^+_{t'}` (`main.tex:432-435`): `1` on `[t' - ε, t' + ε]` and `0`
elsewhere. -/
@[expose]
noncomputable def stepPlus (t' ε t : ℝ) : ℝ :=
  Set.indicator {x : ℝ | |x - t'| ≤ ε} (fun _ ↦ 1) t

/-- Definitional characterization of `stepPlus`. -/
theorem stepPlus_def (t' ε t : ℝ) :
    stepPlus t' ε t = Set.indicator {x : ℝ | |x - t'| ≤ ε} (fun _ ↦ 1) t := rfl

/-- Evaluation of `stepPlus` on `|t - t'| ≤ ε` is `1`. -/
@[simp]
theorem stepPlus_eq_one_of_le {t' ε t : ℝ} (h : |t - t'| ≤ ε) : stepPlus t' ε t = 1 := by
  rw [stepPlus_def, Set.indicator_of_mem h]

/-- Evaluation of `stepPlus` strictly outside `|t - t'| ≤ ε` is `0`. -/
@[simp]
theorem stepPlus_eq_zero_of_lt {t' ε t : ℝ} (h : ε < |t - t'|) : stepPlus t' ε t = 0 := by
  rw [stepPlus_def, Set.indicator_of_notMem (not_le.mpr h)]

/-- Nonnegativity of `stepPlus`. -/
theorem stepPlus_nonneg (t' ε t : ℝ) : 0 ≤ stepPlus t' ε t := by
  rw [stepPlus_def, Set.indicator_apply]; split_ifs <;> norm_num

/-- Upper bound `stepPlus ≤ 1`. -/
theorem stepPlus_le_one (t' ε t : ℝ) : stepPlus t' ε t ≤ 1 := by
  rw [stepPlus_def, Set.indicator_apply]; split_ifs <;> norm_num

/-- Negative step function `F^-_{t'}` (`main.tex:429-431`): `-1` on `[t' - ε, t' + ε]` and `0`
elsewhere. -/
@[expose]
noncomputable def stepMinus (t' ε t : ℝ) : ℝ :=
  Set.indicator {x : ℝ | |x - t'| ≤ ε} (fun _ ↦ -1) t

/-- Definitional characterization of `stepMinus`. -/
theorem stepMinus_def (t' ε t : ℝ) :
    stepMinus t' ε t = Set.indicator {x : ℝ | |x - t'| ≤ ε} (fun _ ↦ -1) t := rfl

/-- Evaluation of `stepMinus` on `|t - t'| ≤ ε` is `-1`. -/
@[simp]
theorem stepMinus_eq_neg_one_of_le {t' ε t : ℝ} (h : |t - t'| ≤ ε) : stepMinus t' ε t = -1 := by
  rw [stepMinus_def, Set.indicator_of_mem h]

/-- Evaluation of `stepMinus` strictly outside `|t - t'| ≤ ε` is `0`. -/
@[simp]
theorem stepMinus_eq_zero_of_lt {t' ε t : ℝ} (h : ε < |t - t'|) : stepMinus t' ε t = 0 := by
  rw [stepMinus_def, Set.indicator_of_notMem (not_le.mpr h)]

/-- Pointwise negation relation `stepMinus t' ε t = -stepPlus t' ε t`. -/
theorem stepMinus_eq_neg_stepPlus (t' ε t : ℝ) : stepMinus t' ε t = -stepPlus t' ε t := by
  rw [stepMinus_def, stepPlus_def, Set.indicator_apply, Set.indicator_apply]
  split_ifs <;> norm_num

end StepFunctions

/-! ### 2. Vacuity of `T^*` Hypotheses on `F^±` and `F^+` -/

section TStarVacuity

private lemma matrix_det_cons_neg {M : ℕ} (f : ℝ → ℝ) (φ : Fin M → ℝ → ℝ)
    (nodes : Fin (M + 1) → ℝ) :
    (Matrix.of fun j k : Fin (M + 1) ↦
      (Fin.cons (fun x ↦ -f x) φ : Fin (M + 1) → ℝ → ℝ) k (nodes j)).det =
      -(Matrix.of fun j k : Fin (M + 1) ↦
        (Fin.cons f φ : Fin (M + 1) → ℝ → ℝ) k (nodes j)).det := by
  let d : Fin (M + 1) → ℝ := Fin.cons (-1) (fun _ ↦ 1)
  have hmat : (Matrix.of fun j k : Fin (M + 1) ↦
      (Fin.cons (fun x ↦ -f x) φ : Fin (M + 1) → ℝ → ℝ) k (nodes j)) =
      Matrix.of fun j k ↦ d k * (Matrix.of fun j' k' : Fin (M + 1) ↦
        (Fin.cons f φ : Fin (M + 1) → ℝ → ℝ) k' (nodes j')) j k := by
    ext j k; cases k using Fin.cases <;> simp [d]
  rw [hmat, Matrix.det_mul_row, Fin.prod_univ_succ]
  simp [d]

/-- Neither `{F^+_{t'}} ∪ φ` nor `{F^-_{t'}} ∪ φ` can jointly form `T^*_{K, ε}`-systems for any
`φ : Fin M → ℝ → ℝ`, `K ≥ 1`, even `M ≥ 2 * K + 2`, `0 < ε < 1 / 2`, and `t' : ℝ`. -/
theorem prop_2_tstar_plus_minus_contradiction {K M : ℕ} (hK : 1 ≤ K) (hM_ge : 2 * K + 2 ≤ M)
    (hM_even : Even M) {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε < 1 / 2) (t' : ℝ)
    (φ : Fin M → ℝ → ℝ) :
    ¬ (Real.IsTStarSystemOn K M 0 1 ε (stepPlus t' ε) φ ∧
       Real.IsTStarSystemOn K M 0 1 ε (stepMinus t' ε) φ) := by
  rintro ⟨hplus, hminus⟩
  have hM4 : 4 ≤ M := by omega
  let T' : Finset ℝ := {1 / 2}
  let l : Fin (M + 1) := ⟨1, by omega⟩
  let t₀ : ℝ := 1 / 4
  let lam : Fin (M + 1) → ℝ := fun j ↦
    if j.1 = 0 then 0 else if j.1 = M then 1 else if j.1 = 1 then 1 / 4 else 1 / 2
  let δ : ℕ → ℝ := fun n ↦ 1 / (8 * ((M : ℝ) + 1) * ((n : ℝ) + 1))
  let τ : ℕ → Fin (M + 1) → ℝ := fun n j ↦
    if j.1 = 0 then 0 else if j.1 = M then 1 else if j.1 = 1 then 1 / 4
    else 1 / 2 + ((j.1 : ℝ) - (M : ℝ)) * δ n
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ by dsimp [δ]; positivity
  have hδ_bound : ∀ n, ((M : ℝ) + 1) * δ n ≤ 1 / 8 := fun n ↦ by
    have h1 : 1 ≤ (n : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    have hMpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    dsimp [δ]
    calc ((M : ℝ) + 1) * (1 / (8 * ((M : ℝ) + 1) * ((n : ℝ) + 1)))
        = 1 / (8 * ((n : ℝ) + 1)) := by field_simp
      _ ≤ 1 / (8 * 1) := by gcongr
      _ = 1 / 8 := by norm_num
  have hδ_tendsto : Tendsto δ atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
      (1 / (8 * ((M : ℝ) + 1)))
    simpa [δ, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
  have hsep : Real.IsEpsSeparated T' 0 1 ε := Real.isEpsSeparated_iff.mpr
    ⟨fun t ht ↦ by rw [Finset.mem_singleton.mp ht]; constructor <;> linarith,
      fun s hs t ht hne ↦ absurd ((Finset.mem_singleton.mp hs).trans
        (Finset.mem_singleton.mp ht).symm) hne⟩
  have hτ_mono : ∀ n, StrictMono (τ n) := fun n i j hij ↦ by
    have hi_le := hδ_bound n
    have hδ0 := hδ_pos n
    have hMδ : (M : ℝ) * δ n ≤ 1 / 8 := by linarith [hδ_pos n]
    have hlt : i.1 < j.1 := hij
    have hiM : i.1 ≤ M := Nat.lt_succ_iff.mp i.isLt
    have hjM : j.1 ≤ M := Nat.lt_succ_iff.mp j.isLt
    have hj_lo : -1 / 8 ≤ ((j.1 : ℝ) - (M : ℝ)) * δ n := by
      rw [sub_mul]
      have hnn : 0 ≤ (j.1 : ℝ) * δ n := mul_nonneg (Nat.cast_nonneg _) hδ0.le
      linarith
    have hi_le0 : ((i.1 : ℝ) - (M : ℝ)) * δ n ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Nat.cast_le.mpr hiM)) hδ0.le
    have htail : ((i.1 : ℝ) - (M : ℝ)) * δ n < ((j.1 : ℝ) - (M : ℝ)) * δ n :=
      mul_lt_mul_of_pos_right (sub_lt_sub_right (Nat.cast_lt.mpr hlt) _) hδ0
    dsimp [τ]
    split_ifs <;> first | omega | linarith
  have hw : Real.IsAdmissibleWitness K M 0 1 ε τ T' l t₀ lam := by
    refine Real.isAdmissibleWitness_iff.mpr ⟨fun n ↦ ⟨?_, ?_, hτ_mono n⟩, hsep, by simp [T', hK],
      by dsimp [l]; omega, by dsimp [l]; omega, by simp only [t₀, Set.mem_Icc]; norm_num,
      by simp only [T', t₀, Finset.mem_singleton]; norm_num, ?_, ?_, ?_, ?_⟩
    · simp [τ]
    · dsimp [τ]; simp [show M ≠ 0 by omega]
    · intro k hk0 hkM hkl
      have hk1 : k.1 ≠ 1 := fun h ↦ hkl (Fin.ext h)
      dsimp [lam]; simp [hk0.ne', hkM.ne, hk1, T']
    · have hτl : (fun n ↦ τ n l) = fun _ ↦ t₀ := funext fun n ↦ by
        dsimp [τ, l, t₀]; simp [show (1 : ℕ) ≠ M by omega]
      rw [hτl]; exact tendsto_const_nhds
    · intro k hk0 hkM hkl
      have hk1 : k.1 ≠ 1 := fun h ↦ hkl (Fin.ext h)
      have hτk : (fun n ↦ τ n k) = fun n ↦ 1 / 2 + ((k.1 : ℝ) - (M : ℝ)) * δ n := funext fun n ↦ by
        dsimp [τ]; simp [hk0.ne', hkM.ne, hk1]
      have hlamk : lam k = 1 / 2 := by dsimp [lam]; simp [hk0.ne', hkM.ne, hk1]
      rw [hτk, hlamk]
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hδ_tendsto)
    · intro t ht
      rw [Finset.mem_singleton.mp ht]
      obtain ⟨m, rfl⟩ := hM_even
      refine ⟨m - 1, by omega, ?_⟩
      have hfilt : (Finset.univ.filter fun k : Fin (m + m + 1) ↦
          0 < k.1 ∧ k.1 < m + m ∧ k ≠ l ∧ lam k = 1 / 2) =
          Finset.univ.filter fun k : Fin (m + m + 1) ↦ 1 < k.1 ∧ k.1 < m + m := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hk0, hkm, hkl, _⟩
          have hk1 : k.1 ≠ 1 := fun h ↦ hkl (Fin.ext h)
          omega
        · rintro ⟨hk1, hkm⟩
          refine ⟨by omega, hkm, ?_, ?_⟩
          · intro h; have := congrArg Fin.val h; dsimp [l] at this; omega
          · dsimp [lam]
            simp [show k.1 ≠ 0 by omega, show k.1 ≠ m + m by omega, show k.1 ≠ 1 by omega]
      have hcard : (Finset.univ.filter fun k : Fin (m + m + 1) ↦ 1 < k.1 ∧ k.1 < m + m).card =
          2 * (m - 1) := by
        have hbij : (Finset.univ.filter fun k : Fin (m + m + 1) ↦ 1 < k.1 ∧ k.1 < m + m).card =
            (Finset.Ioo 1 (m + m)).card :=
          Finset.card_bij (fun k _ ↦ k.1)
            (fun _ hk ↦ Finset.mem_Ioo.mpr (Finset.mem_filter.mp hk).2)
            (fun _ _ _ _ h ↦ Fin.ext h) fun r hr ↦ let ⟨h1, hm⟩ := Finset.mem_Ioo.mp hr
            ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hm⟩, rfl⟩
        rw [hbij, Nat.card_Ioo]; omega
      rw [hfilt, hcard]
  obtain ⟨hp, _, _⟩ := (Real.isTStarSystemOn_iff.mp hplus) τ T' l t₀ lam hw
  obtain ⟨hm, _, _⟩ := (Real.isTStarSystemOn_iff.mp hminus) τ T' l t₀ lam hw
  obtain ⟨n, hpn, hmn⟩ := (hp.and hm).exists
  have hstep_eq : stepMinus t' ε = fun x ↦ -stepPlus t' ε x :=
    funext fun x ↦ stepMinus_eq_neg_stepPlus t' ε x
  rw [hstep_eq, matrix_det_cons_neg] at hmn
  linarith

/-- `{F^+_{t'}} ∪ φ` alone cannot be a `T^*_{K, ε}`-system whenever `K ≥ 1`, `Even M` with
`2 * K + 2 ≤ M`, `0 < ε < 1 / 4`, and `t' ∈ (ε, 1 - ε)`. -/
theorem prop_2_tstar_plus_impossible {K M : ℕ} (hK : 1 ≤ K) (hM_ge : 2 * K + 2 ≤ M)
    (hM_even : Even M) {ε t' : ℝ} (hε0 : 0 < ε) (hε_lt : ε < 1 / 4)
    (ht' : t' ∈ Set.Ioo ε (1 - ε)) (φ : Fin M → ℝ → ℝ) :
    ¬ Real.IsTStarSystemOn K M 0 1 ε (stepPlus t' ε) φ := by
  intro hstar
  have hM4 : 4 ≤ M := by omega
  let Δ : ℝ := min (1 / 2 - 2 * ε) ε
  have hΔ_pos : 0 < Δ := lt_min (by linarith) hε0
  let δ : ℕ → ℝ := fun n ↦ Δ / (2 * ((M : ℝ) + 1) * ((n : ℝ) + 1))
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ by dsimp [δ]; positivity
  have hδ_bound : ∀ n, ((M : ℝ) + 1) * δ n ≤ Δ / 2 := fun n ↦ by
    have h1 : 1 ≤ (n : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    have hMpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    dsimp [δ]
    calc ((M : ℝ) + 1) * (Δ / (2 * ((M : ℝ) + 1) * ((n : ℝ) + 1)))
        = Δ / (2 * ((n : ℝ) + 1)) := by field_simp
      _ ≤ Δ / (2 * 1) := by gcongr
      _ = Δ / 2 := by norm_num
  have hδ_tendsto : Tendsto δ atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
      (Δ / (2 * ((M : ℝ) + 1)))
    simpa [δ, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
  have hcontra : ∀ (T' : Finset ℝ) (l : Fin (M + 1)) (t₀ : ℝ) (lam : Fin (M + 1) → ℝ)
      (τ : ℕ → Fin (M + 1) → ℝ), Real.IsAdmissibleWitness K M 0 1 ε τ T' l t₀ lam →
      (∀ n (j : Fin (M + 1)), ε < |τ n j - t'|) → False := by
    intro T' l t₀ lam τ hw hfar
    obtain ⟨n, hn⟩ := ((Real.isTStarSystemOn_iff.mp hstar) τ T' l t₀ lam hw).1.exists
    have hdet0 : (Matrix.of fun j k : Fin (M + 1) ↦
        (Fin.cons (stepPlus t' ε) φ : Fin (M + 1) → ℝ → ℝ) k (τ n j)).det = 0 := by
      rw [Matrix.det_apply]
      refine Finset.sum_eq_zero fun σ _ ↦ ?_
      rw [Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (M + 1)))
        (by simp [stepPlus_eq_zero_of_lt (hfar n (σ 0))]), smul_zero]
    linarith
  by_cases ht'_half : t' ≤ 1 / 2
  · let T' : Finset ℝ := {1 - ε}
    let l : Fin (M + 1) := ⟨M - 1, by omega⟩
    let t₀ : ℝ := 1 - ε / 2
    let lam : Fin (M + 1) → ℝ := fun j ↦
      if j.1 = 0 then 0 else if j.1 = M then 1 else if j.1 = M - 1 then 1 - ε / 2 else 1 - ε
    let τ : ℕ → Fin (M + 1) → ℝ := fun n j ↦
      if j.1 = 0 then 0 else if j.1 = M then 1 else if j.1 = M - 1 then 1 - ε / 2
      else (1 - ε) + ((j.1 : ℝ) - (M : ℝ)) * δ n
    have hsep : Real.IsEpsSeparated T' 0 1 ε := Real.isEpsSeparated_iff.mpr
      ⟨fun t ht ↦ by rw [Finset.mem_singleton.mp ht]; constructor <;> linarith,
        fun s hs t ht hne ↦ absurd ((Finset.mem_singleton.mp hs).trans
          (Finset.mem_singleton.mp ht).symm) hne⟩
    have hMδ : ∀ n, (M : ℝ) * δ n < Δ / 2 := fun n ↦ by
      nlinarith [hδ_bound n, hδ_pos n]
    have hMΔ_le1 : Δ ≤ 1 / 2 - 2 * ε := min_le_left _ _
    have hMΔ_le2 : Δ ≤ ε := min_le_right _ _
    have hτ_mono : ∀ n, StrictMono (τ n) := fun n i j hij ↦ by
      have hδ0 := hδ_pos n; have hb := hMδ n; have hlt : i.1 < j.1 := hij
      have hiM : i.1 ≤ M := Nat.lt_succ_iff.mp i.isLt
      have hjM : j.1 ≤ M := Nat.lt_succ_iff.mp j.isLt
      have hj_lo : -(M : ℝ) * δ n ≤ ((j.1 : ℝ) - (M : ℝ)) * δ n := by
        rw [sub_mul]
        have hnn : 0 ≤ (j.1 : ℝ) * δ n := mul_nonneg (Nat.cast_nonneg _) hδ0.le
        linarith
      have hi_le0 : ((i.1 : ℝ) - (M : ℝ)) * δ n ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Nat.cast_le.mpr hiM)) hδ0.le
      have htail : ((i.1 : ℝ) - (M : ℝ)) * δ n < ((j.1 : ℝ) - (M : ℝ)) * δ n :=
        mul_lt_mul_of_pos_right (sub_lt_sub_right (Nat.cast_lt.mpr hlt) _) hδ0
      dsimp [τ]
      split_ifs <;> first | omega | linarith
    have hw : Real.IsAdmissibleWitness K M 0 1 ε τ T' l t₀ lam := by
      refine Real.isAdmissibleWitness_iff.mpr ⟨fun n ↦ ⟨?_, ?_, hτ_mono n⟩, hsep, by simp [T', hK],
        by dsimp [l]; omega, by dsimp [l]; omega, by
          simp only [t₀, Set.mem_Icc]; constructor <;> linarith [hε0, hε_lt],
        fun h ↦ by simp only [T', t₀, Finset.mem_singleton] at h; linarith [hε0], ?_, ?_, ?_, ?_⟩
      · simp [τ]
      · dsimp [τ]; simp [show M ≠ 0 by omega]
      · intro k hk0 hkM hkl
        have hk_last : k.1 ≠ M - 1 := fun h ↦ hkl (Fin.ext h)
        dsimp [lam]; simp [hk0.ne', hkM.ne, hk_last, T']
      · have hτl : (fun n ↦ τ n l) = fun _ ↦ t₀ := funext fun n ↦ by
          dsimp [τ, l, t₀]; simp [show M - 1 ≠ 0 by omega, show M - 1 ≠ M by omega]
        rw [hτl]; exact tendsto_const_nhds
      · intro k hk0 hkM hkl
        have hk_last : k.1 ≠ M - 1 := fun h ↦ hkl (Fin.ext h)
        have hτk : (fun n ↦ τ n k) = fun n ↦ (1 - ε) + ((k.1 : ℝ) - (M : ℝ)) * δ n :=
          funext fun n ↦ by dsimp [τ]; simp [hk0.ne', hkM.ne, hk_last]
        have hlamk : lam k = 1 - ε := by dsimp [lam]; simp [hk0.ne', hkM.ne, hk_last]
        rw [hτk, hlamk]
        simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hδ_tendsto)
      · intro t ht
        rw [Finset.mem_singleton.mp ht]
        obtain ⟨m, rfl⟩ := hM_even
        refine ⟨m - 1, by omega, ?_⟩
        have hfilt : (Finset.univ.filter fun k : Fin (m + m + 1) ↦
            0 < k.1 ∧ k.1 < m + m ∧ k ≠ l ∧ lam k = 1 - ε) =
            Finset.univ.filter fun k : Fin (m + m + 1) ↦ 0 < k.1 ∧ k.1 < m + m - 1 := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hk0, hkm, hkl, _⟩
            have hk_last : k.1 ≠ m + m - 1 := fun h ↦ hkl (Fin.ext h)
            omega
          · rintro ⟨hk0, hkm⟩
            refine ⟨hk0, by omega, fun h ↦ by have := congrArg Fin.val h; dsimp [l] at this; omega,
              ?_⟩
            dsimp [lam]
            simp [show k.1 ≠ 0 by omega, show k.1 ≠ m + m by omega,
              show k.1 ≠ m + m - 1 by omega]
        have hcard : (Finset.univ.filter fun k : Fin (m + m + 1) ↦
            0 < k.1 ∧ k.1 < m + m - 1).card = 2 * (m - 1) := by
          have hbij : (Finset.univ.filter fun k : Fin (m + m + 1) ↦
              0 < k.1 ∧ k.1 < m + m - 1).card = (Finset.Ioo 0 (m + m - 1)).card :=
            Finset.card_bij (fun k _ ↦ k.1)
              (fun _ hk ↦ Finset.mem_Ioo.mpr (Finset.mem_filter.mp hk).2)
              (fun _ _ _ _ h ↦ Fin.ext h) fun r hr ↦ let ⟨h0, hm⟩ := Finset.mem_Ioo.mp hr
              ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, hm⟩, rfl⟩
          rw [hbij, Nat.card_Ioo]; omega
        rw [hfilt, hcard]
    refine hcontra T' l t₀ lam τ hw fun n j ↦ ?_
    have hb := hMδ n; have hδ0 := hδ_pos n
    have ht'1 := ht'.1; have ht'2 := ht'.2
    dsimp [τ]; split_ifs with h0 hM hlast
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
    · have hj_ge : -(M : ℝ) * δ n ≤ ((j.1 : ℝ) - (M : ℝ)) * δ n := by
        have : (0 : ℝ) ≤ j.1 := Nat.cast_nonneg _; nlinarith
      rw [abs_of_pos (by linarith)]; linarith
  · have ht'_gt : 1 / 2 < t' := lt_of_not_ge ht'_half
    let T' : Finset ℝ := {ε}
    let l : Fin (M + 1) := ⟨1, by omega⟩
    let t₀ : ℝ := ε / 2
    let lam : Fin (M + 1) → ℝ := fun j ↦
      if j.1 = 0 then 0 else if j.1 = M then 1 else if j.1 = 1 then ε / 2 else ε
    let τ : ℕ → Fin (M + 1) → ℝ := fun n j ↦
      if j.1 = 0 then 0 else if j.1 = M then 1 else if j.1 = 1 then ε / 2
      else ε + (j.1 : ℝ) * δ n
    have hsep : Real.IsEpsSeparated T' 0 1 ε := Real.isEpsSeparated_iff.mpr
      ⟨fun t ht ↦ by rw [Finset.mem_singleton.mp ht]; constructor <;> linarith,
        fun s hs t ht hne ↦ absurd ((Finset.mem_singleton.mp hs).trans
          (Finset.mem_singleton.mp ht).symm) hne⟩
    have hMδ : ∀ n, (M : ℝ) * δ n < Δ / 2 := fun n ↦ by
      nlinarith [hδ_bound n, hδ_pos n]
    have hMΔ_le1 : Δ ≤ 1 / 2 - 2 * ε := min_le_left _ _
    have hMΔ_le2 : Δ ≤ ε := min_le_right _ _
    have hτ_mono : ∀ n, StrictMono (τ n) := fun n i j hij ↦ by
      have hδ0 := hδ_pos n; have hb := hMδ n; have hlt : i.1 < j.1 := hij
      have hiM : i.1 ≤ M := Nat.lt_succ_iff.mp i.isLt
      have hjM : j.1 ≤ M := Nat.lt_succ_iff.mp j.isLt
      have hj_nn : 0 ≤ (j.1 : ℝ) * δ n := mul_nonneg (Nat.cast_nonneg _) hδ0.le
      have hi_le : (i.1 : ℝ) * δ n ≤ (M : ℝ) * δ n :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hiM) hδ0.le
      have htail : (i.1 : ℝ) * δ n < (j.1 : ℝ) * δ n :=
        mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hlt) hδ0
      dsimp [τ]
      split_ifs <;> first | omega | linarith
    have hw : Real.IsAdmissibleWitness K M 0 1 ε τ T' l t₀ lam := by
      refine Real.isAdmissibleWitness_iff.mpr ⟨fun n ↦ ⟨?_, ?_, hτ_mono n⟩, hsep, by simp [T', hK],
        by dsimp [l]; omega, by dsimp [l]; omega, by
          simp only [t₀, Set.mem_Icc]; constructor <;> linarith [hε0, hε_lt],
        fun h ↦ by simp only [T', t₀, Finset.mem_singleton] at h; linarith [hε0], ?_, ?_, ?_, ?_⟩
      · simp [τ]
      · dsimp [τ]; simp [show M ≠ 0 by omega]
      · intro k hk0 hkM hkl
        have hk1 : k.1 ≠ 1 := fun h ↦ hkl (Fin.ext h)
        dsimp [lam]; simp [hk0.ne', hkM.ne, hk1, T']
      · have hτl : (fun n ↦ τ n l) = fun _ ↦ t₀ := funext fun n ↦ by
          dsimp [τ, l, t₀]; simp [show (1 : ℕ) ≠ M by omega]
        rw [hτl]; exact tendsto_const_nhds
      · intro k hk0 hkM hkl
        have hk1 : k.1 ≠ 1 := fun h ↦ hkl (Fin.ext h)
        have hτk : (fun n ↦ τ n k) = fun n ↦ ε + (k.1 : ℝ) * δ n := funext fun n ↦ by
          dsimp [τ]; simp [hk0.ne', hkM.ne, hk1]
        have hlamk : lam k = ε := by dsimp [lam]; simp [hk0.ne', hkM.ne, hk1]
        rw [hτk, hlamk]
        simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hδ_tendsto)
      · intro t ht
        rw [Finset.mem_singleton.mp ht]
        obtain ⟨m, rfl⟩ := hM_even
        refine ⟨m - 1, by omega, ?_⟩
        have hfilt : (Finset.univ.filter fun k : Fin (m + m + 1) ↦
            0 < k.1 ∧ k.1 < m + m ∧ k ≠ l ∧ lam k = ε) =
            Finset.univ.filter fun k : Fin (m + m + 1) ↦ 1 < k.1 ∧ k.1 < m + m := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hk0, hkm, hkl, _⟩
            have hk1 : k.1 ≠ 1 := fun h ↦ hkl (Fin.ext h)
            omega
          · rintro ⟨hk1, hkm⟩
            refine ⟨by omega, hkm, fun h ↦ by have := congrArg Fin.val h; dsimp [l] at this; omega,
              ?_⟩
            dsimp [lam]
            simp [show k.1 ≠ 0 by omega, show k.1 ≠ m + m by omega, show k.1 ≠ 1 by omega]
        have hcard : (Finset.univ.filter fun k : Fin (m + m + 1) ↦ 1 < k.1 ∧ k.1 < m + m).card =
            2 * (m - 1) := by
          have hbij : (Finset.univ.filter fun k : Fin (m + m + 1) ↦ 1 < k.1 ∧ k.1 < m + m).card =
              (Finset.Ioo 1 (m + m)).card :=
            Finset.card_bij (fun k _ ↦ k.1)
              (fun _ hk ↦ Finset.mem_Ioo.mpr (Finset.mem_filter.mp hk).2)
              (fun _ _ _ _ h ↦ Fin.ext h) fun r hr ↦ let ⟨h1, hm⟩ := Finset.mem_Ioo.mp hr
              ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hm⟩, rfl⟩
          rw [hbij, Nat.card_Ioo]; omega
        rw [hfilt, hcard]
    refine hcontra T' l t₀ lam τ hw fun n j ↦ ?_
    have hb := hMδ n; have hδ0 := hδ_pos n
    have ht'1 := ht'.1; have ht'2 := ht'.2
    dsimp [τ]; split_ifs with h0 hM h1
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
    · rw [abs_of_neg (by linarith)]; linarith
    · have hj_le : (j.1 : ℝ) * δ n ≤ (M : ℝ) * δ n :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.lt_succ_iff.mp j.isLt)) hδ0.le
      rw [abs_of_neg (by linarith)]; linarith

/-- Under `d ≥ 2`, `K ≥ 1`, `Even M` with `2 * K + 2 ≤ M`, `0 < ε`, `IsEpsSeparatedTuple θ sep`,
and `2 * ε < sep`, both the `F^±` hypothesis (`main.tex:510`, `414`) and the `F^+` hypothesis
(`main.tex:511`, `415`) in `prop:2` and `theo:2` are unsatisfiable for every `ψ`. -/
theorem prop_2_hypotheses_vacuous {d M K : ℕ} (hd : 2 ≤ d) (hK : 1 ≤ K) (hM_ge : 2 * K + 2 ≤ M)
    (hM_even : Even M) {θ : Fin K → CubePoint d} {ε sep : ℝ} (hε0 : 0 < ε)
    (hsep : IsEpsSeparatedTuple θ sep) (hsep_lt : 2 * ε < sep)
    (ψ : Fin d → Fin M → ℝ → ℝ) :
    (¬ ∀ (j : Fin (d - 1)) (k : Fin K),
      Real.IsTStarSystemOn K M 0 1 ε (stepPlus (θ k ⟨j.1, by omega⟩) ε) (ψ ⟨j.1, by omega⟩) ∧
      Real.IsTStarSystemOn K M 0 1 ε (stepMinus (θ k ⟨j.1, by omega⟩) ε) (ψ ⟨j.1, by omega⟩)) ∧
    (¬ ∀ (k : Fin K) (i : Fin d),
      Real.IsTStarSystemOn K M 0 1 ε (stepPlus (θ k ⟨d - 1, by omega⟩) ε) (ψ i)) := by
  let k₀ : Fin K := ⟨0, hK⟩
  let i₀ : Fin d := ⟨0, by omega⟩
  have hsep_half : sep ≤ 1 / 2 := by
    have hb := (isEpsSeparatedTuple_iff.mp hsep).1 k₀ i₀
    linarith
  have hε_lt : ε < 1 / 4 := by linarith
  have hε_half : ε < 1 / 2 := by linarith
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact prop_2_tstar_plus_minus_contradiction hK hM_ge hM_even hε0 hε_half
      (θ k₀ ⟨0, by omega⟩) (ψ ⟨0, by omega⟩) (h ⟨0, by omega⟩ k₀)
  · have ht'_mem : θ k₀ ⟨d - 1, by omega⟩ ∈ Set.Ioo ε (1 - ε) := by
      have hbd := (isEpsSeparatedTuple_iff.mp hsep).1 k₀ ⟨d - 1, by omega⟩
      exact ⟨by linarith, by linarith⟩
    exact prop_2_tstar_plus_impossible hK hM_ge hM_even hε0 hε_lt ht'_mem (ψ i₀) (h k₀ i₀)

end TStarVacuity

/-! ### 3. Refutation of `prop:2` Beyond `T^*` Vacuity and of Appendix F -/

section Prop2Refutation

private lemma differentiable_ge_abs_sub_half_absurd {f : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hf_diff : DifferentiableAt ℝ f (1 / 2))
    (hf_ge : ∀ t ∈ Set.Icc (1 / 2 - δ) (1 / 2 + δ), |t - 1 / 2| ≤ f t)
    (hf0 : f (1 / 2) = 0) : False := by
  have hslope : Tendsto (slope f (1 / 2)) (𝓝[≠] (1 / 2)) (𝓝 (deriv f (1 / 2))) :=
    hasDerivAt_iff_tendsto_slope.mp hf_diff.hasDerivAt
  have hR_tend : Tendsto (slope f (1 / 2)) (𝓝[>] (1 / 2)) (𝓝 (deriv f (1 / 2))) :=
    hslope.mono_left (nhdsWithin_mono (1 / 2) fun _ ht ↦ ne_of_gt ht)
  have hR_ev : ∀ᶠ t in 𝓝[>] (1 / 2), (1 : ℝ) ≤ slope f (1 / 2) t := by
    refine eventually_nhdsWithin_iff.mpr
      (Filter.eventually_of_mem (Metric.ball_mem_nhds (1 / 2 : ℝ) hδ)
        fun t ht (hgt : 1 / 2 < t) ↦ ?_)
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at ht
    have hle := hf_ge t ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [abs_of_pos (sub_pos.mpr hgt)] at hle
    rw [slope_def_field, hf0, sub_zero]
    exact (one_le_div (sub_pos.mpr hgt)).mpr hle
  have hL_tend : Tendsto (slope f (1 / 2)) (𝓝[<] (1 / 2)) (𝓝 (deriv f (1 / 2))) :=
    hslope.mono_left (nhdsWithin_mono (1 / 2) fun _ ht ↦ ne_of_lt ht)
  have hL_ev : ∀ᶠ t in 𝓝[<] (1 / 2), slope f (1 / 2) t ≤ -1 := by
    refine eventually_nhdsWithin_iff.mpr
      (Filter.eventually_of_mem (Metric.ball_mem_nhds (1 / 2 : ℝ) hδ)
        fun t ht (hlt : t < 1 / 2) ↦ ?_)
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at ht
    have hle := hf_ge t ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [abs_of_neg (sub_neg.mpr hlt)] at hle
    rw [slope_def_field, hf0, sub_zero, div_le_iff_of_neg (sub_neg.mpr hlt)]
    linarith
  have h1 : (1 : ℝ) ≤ deriv f (1 / 2) := ge_of_tendsto hR_tend hR_ev
  have h2 : deriv f (1 / 2) ≤ -1 := le_of_tendsto hL_tend hL_ev
  linarith

/-- Even after dropping the vacuous `T^*`-system hypotheses, `prop:2` remains false under its
remaining standing hypotheses (`d = 3`, `K = 1`, `Even M = 4`, `2 * K + 2 ≤ M`, `0 < ε`,
`2 * ε < sep`, `IsEpsSeparatedTuple θ sep`, and positively oriented continuous `T`-systems
`ψ i` on `[0, 1]`): the cusp-weighted system `(1 - |t - 1/2| / 2) * t ^ m` admits no dual
certificate `Q⁰` for sign pattern `s = 1` and any `α ∈ [0, 1]`. -/
theorem prop_2_of_tsystem_refuted :
    ∃ (ψ : Fin 3 → Fin 4 → ℝ → ℝ) (θ : Fin 1 → CubePoint 3) (ε sep : ℝ),
      2 * 1 + 2 ≤ 4 ∧ Even 4 ∧ 0 < ε ∧ 2 * ε < sep ∧ IsEpsSeparatedTuple θ sep ∧
      (∀ i : Fin 3, Real.IsPosTchebychevSystemOn (ψ i) (Set.Icc 0 1)) ∧
      ¬ ∃ (α : ℝ) (b0 : TensorSpace 3 4), IsDualCertQ0 ψ θ ε α (fun _ ↦ 1) b0 := by
  let w : ℝ → ℝ := fun t ↦ 1 - |t - 1 / 2| / 2
  let ψ : Fin 3 → Fin 4 → ℝ → ℝ := fun _ m t ↦ w t * t ^ (m : ℕ)
  let θ : Fin 1 → CubePoint 3 := fun _ ↦ mkCubePoint ![1 / 2, 1 / 2, 1 / 2]
  let ε : ℝ := 1 / 8
  let sep : ℝ := 3 / 8
  have hw_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < w t := fun t ht ↦ by
    have habs : |t - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    dsimp [w]; linarith
  have hpos : ∀ i : Fin 3, Real.IsPosTchebychevSystemOn (ψ i) (Set.Icc 0 1) := fun i ↦ by
    refine Real.isPosTchebychevSystemOn_iff.mpr ⟨fun m ↦ ?_, fun t ht hmem ↦ ?_⟩
    · have hw_cont : Continuous w :=
        continuous_const.sub ((continuous_id.sub continuous_const).abs.div_const 2)
      exact (hw_cont.mul (continuous_pow (m : ℕ))).continuousOn
    · let V : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun j m : Fin 4 ↦ (t j) ^ (m : ℕ)
      have hmat : (Matrix.of fun j m : Fin 4 ↦ ψ i m (t j)) =
          Matrix.of fun j m : Fin 4 ↦ w (t j) * V j m := by
        ext j m; simp [ψ, V]
      rw [hmat, Matrix.det_mul_column]
      have hvan : 0 < V.det :=
        (Real.isPosTchebychevSystemOn_iff.mp
          (Real.isPosTchebychevSystemOn_monomial 4 (Set.Icc 0 1))).2 t ht hmem
      exact mul_pos (Finset.prod_pos fun j _ ↦ hw_pos (t j) (hmem j)) hvan
  have hsep : IsEpsSeparatedTuple θ sep := isEpsSeparatedTuple_iff.mpr
    ⟨fun k i ↦ by fin_cases k; fin_cases i <;> simp [θ, sep] <;> norm_num,
      fun k l hkl _ ↦ absurd (Subsingleton.elim k l) hkl⟩
  refine ⟨ψ, θ, ε, sep, by decide, ⟨2, rfl⟩, by norm_num [ε], by norm_num [ε, sep], hsep, hpos,
    ?_⟩
  rintro ⟨α, b0, hQ0⟩
  obtain ⟨_, _, _, _, hbox, heq1, _⟩ := isDualCertQ0_iff.mp hQ0
  let η : ℝ → CubePoint 3 := fun t ↦ mkCubePoint ![t, 1 / 2, 1 / 2]
  let C : Fin 4 → ℝ := fun m₀ ↦
    ∑ α : Fin 3 → Fin 4, if α 0 = m₀ then b0 α * (ψ 1 (α 1) (1 / 2) * ψ 2 (α 2) (1 / 2)) else 0
  let P : ℝ → ℝ := fun t ↦ ∑ m₀ : Fin 4, C m₀ * t ^ (m₀ : ℕ)
  have hpoly_eq : ∀ t : ℝ, tensorPoly ψ b0 (η t) = w t * P t := fun t ↦ by
    rw [tensorPoly_apply]
    have hsplit : (∑ α : Fin 3 → Fin 4, b0 α * tensorKernel ψ α (η t)) =
        ∑ m₀ : Fin 4, ∑ α ∈ Finset.univ.filter (fun α : Fin 3 → Fin 4 ↦ α 0 = m₀),
          b0 α * tensorKernel ψ α (η t) := by
      simpa using (Finset.sum_fiberwise (Finset.univ : Finset (Fin 3 → Fin 4))
        (fun α : Fin 3 → Fin 4 ↦ α 0) fun α ↦ b0 α * tensorKernel ψ α (η t)).symm
    rw [hsplit]
    dsimp [P]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₀ _ ↦ ?_
    dsimp [C]; rw [← Finset.sum_filter, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hm₀ : α 0 = m₀ := (Finset.mem_filter.mp hα).2
    rw [tensorKernel_apply, Fin.prod_univ_three]
    simp only [η, mkCubePoint_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    dsimp [ψ]; rw [← hm₀]; ring
  have hP_half : P (1 / 2) = 1 := by
    have hη_half : η (1 / 2) = θ 0 := by
      ext i; fin_cases i <;> simp [η, θ]
    have hq1 := heq1 0 rfl
    rw [← hη_half, hpoly_eq (1 / 2)] at hq1
    have hw_half : w (1 / 2) = 1 := by simp [w]
    linarith
  have hge_abs : ∀ t ∈ Set.Icc (1 / 2 - ε) (1 / 2 + ε),
      |t - 1 / 2| ≤ 2 * (P t - 1) := fun t ht ↦ by
    have hη_box : η t ∈ atomBox θ 0 ε := by
      refine mem_atomBox.mpr ⟨mem_cubeSet.mpr fun i ↦ ?_, fun i ↦ ?_⟩
      · fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, η, mkCubePoint_apply, Matrix.cons_val_zero,
            Set.mem_Icc]
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
        · simp only [Fin.mk_one, Fin.isValue, η, mkCubePoint_apply, Matrix.cons_val_one,
            Matrix.cons_val_zero, Set.mem_Icc]
          norm_num
        · simp only [Fin.reduceFinMk, Fin.isValue, η, mkCubePoint_apply, Matrix.cons_val,
            Set.mem_Icc]
          norm_num
      · fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, η, θ, ε, mkCubePoint_apply, Matrix.cons_val_zero]
          exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        · simp [η, θ, ε]
        · simp [η, θ, ε]
    have h1 := hbox 0 rfl (η t) hη_box
    rw [hpoly_eq t] at h1
    have hw_t : 0 < w t := hw_pos t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hmul : w t * (1 + |t - 1 / 2| / 2) ≤ w t * P t := by
      have hid : w t * (1 + |t - 1 / 2| / 2) = 1 - |t - 1 / 2| ^ 2 / 4 := by
        dsimp [w]; ring
      nlinarith [sq_nonneg |t - 1 / 2|]
    have hP_ge : 1 + |t - 1 / 2| / 2 ≤ P t := (mul_le_mul_iff_right₀ hw_t).mp hmul
    linarith
  have hf_diff : DifferentiableAt ℝ (fun t ↦ 2 * (P t - 1)) (1 / 2) := by
    dsimp [P]; fun_prop
  exact differentiable_ge_abs_sub_half_absurd (by norm_num [ε]) hf_diff hge_abs
    (by norm_num; rw [hP_half]; ring)

/-- Refutation of Appendix F's product construction (`main.tex:512`, `717-752`) at `d = 3, K = 1,
M = 4` on monomials `t ^ m` for `s = fun _ ↦ -1`: explicit univariate polynomials satisfying all
Appendix F lower/equality bounds and normalized maximum `qMax = 2` produce `α = 3 / 2 > 1`,
evaluate at `θ 0` to `1 / 4 ≠ -1 + α`, drop to `-15 / 4 < -1` on `[0, 1]^3`, and fail
`IsDualCertQ0`. -/
theorem prop_2_apx_F_refuted :
    ∃ (ψ : Fin 3 → Fin 4 → ℝ → ℝ) (θ : Fin 1 → CubePoint 3) (ε qMax : ℝ)
      (c : Fin 3 → Fin 4 → ℝ),
      1 ≤ qMax ∧
      (∀ i : Fin 3, Real.IsPosTchebychevSystemOn (ψ i) (Set.Icc 0 1)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        (∑ m : Fin 4, c 2 m * ψ 2 m t) ≥ ε ^ 2 * stepPlus (θ 0 2) ε t) ∧
      (∑ m : Fin 4, c 2 m * ψ 2 m (θ 0 2)) = ε ^ 2 * stepPlus (θ 0 2) ε (θ 0 2) ∧
      IsMaxOn (fun t ↦ ∑ m : Fin 4, c 2 m * ψ 2 m t) (Set.Icc 0 1) 0 ∧
      (∑ m : Fin 4, c 2 m * ψ 2 m 0) = ε ^ 2 * qMax ∧
      (∀ j : Fin 2, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (∑ m : Fin 4, c ⟨j.1, by omega⟩ m * ψ ⟨j.1, by omega⟩ m t) ≥
          stepMinus (θ 0 ⟨j.1, by omega⟩) ε t / (ε * qMax)) ∧
      (∀ j : Fin 2,
        (∑ m : Fin 4, c ⟨j.1, by omega⟩ m * ψ ⟨j.1, by omega⟩ m (θ 0 ⟨j.1, by omega⟩)) =
          stepMinus (θ 0 ⟨j.1, by omega⟩) ε (θ 0 ⟨j.1, by omega⟩) / (ε * qMax)) ∧
      let α : ℝ := 1 + (-1 : ℝ) ^ (3 - 1) / qMax
      let b : TensorSpace 3 4 := tensorProdCoeffs c
      1 < α ∧ tensorPoly ψ b (θ 0) ≠ -1 + α ∧
        (∃ η ∈ cubeSet 3, tensorPoly ψ b η < -1) ∧
        ¬ IsDualCertQ0 ψ θ ε α (fun _ ↦ -1) b := by
  let ψ : Fin 3 → Fin 4 → ℝ → ℝ := fun _ m t ↦ t ^ (m : ℕ)
  let θ : Fin 1 → CubePoint 3 := fun _ ↦ mkCubePoint ![1 / 2, 1 / 2, 1 / 2]
  let ε : ℝ := 1 / 8
  let qMax : ℝ := 2
  let cMinus : Fin 4 → ℝ := ![60, -256, 256, 0]
  let cPlus : Fin 4 → ℝ := ![1 / 32, -1 / 16, 1 / 16, 0]
  let c : Fin 3 → Fin 4 → ℝ := ![cMinus, cMinus, cPlus]
  have hcMinus : ∀ t : ℝ, (∑ m : Fin 4, cMinus m * t ^ (m : ℕ)) =
      4 * (64 * (t - 1 / 2) ^ 2 - 1) := fun t ↦ by
    simp [cMinus, Fin.sum_univ_four]; ring
  have hcPlus : ∀ t : ℝ, (∑ m : Fin 4, cPlus m * t ^ (m : ℕ)) =
      (1 / 64) * (1 + 4 * (t - 1 / 2) ^ 2) := fun t ↦ by
    simp [cPlus, Fin.sum_univ_four]; ring
  have hθ0 : ∀ i : Fin 3, θ 0 i = 1 / 2 := fun i ↦ by fin_cases i <;> simp [θ]
  refine ⟨ψ, θ, ε, qMax, c, by norm_num [qMax],
    fun _ ↦ Real.isPosTchebychevSystemOn_monomial 4 (Set.Icc 0 1), ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · intro t _
    dsimp [c, ψ]; rw [hcPlus, hθ0 2]
    calc ε ^ 2 * stepPlus (1 / 2) ε t
        ≤ ε ^ 2 * 1 := mul_le_mul_of_nonneg_left (stepPlus_le_one _ _ _) (sq_nonneg _)
      _ = 1 / 64 := by norm_num [ε]
      _ ≤ (1 / 64) * (1 + 4 * (t - 1 / 2) ^ 2) := by
          nlinarith [sq_nonneg (t - 1 / 2)]
  · dsimp [c, ψ]; rw [hcPlus, hθ0 2]
    rw [stepPlus_eq_one_of_le (by norm_num [ε])]
    norm_num [ε]
  · intro t ht
    dsimp [c, ψ]; rw [hcPlus, hcPlus]
    have hsq : (t - 1 / 2) ^ 2 ≤ ((0 : ℝ) - 1 / 2) ^ 2 := by
      have : |t - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [← sq_abs (t - 1 / 2)]; nlinarith [abs_nonneg (t - 1 / 2)]
    linarith
  · dsimp [c, ψ]; rw [hcPlus]; norm_num [ε, qMax]
  · intro j t _
    fin_cases j <;>
    · dsimp [c, ψ]; rw [hcMinus, hθ0 _]
      by_cases h : |t - 1 / 2| ≤ ε
      · rw [stepMinus_eq_neg_one_of_le h]
        have hnn : 0 ≤ (t - 1 / 2) ^ 2 := sq_nonneg _
        norm_num [ε, qMax] at *; linarith
      · rw [stepMinus_eq_zero_of_lt (lt_of_not_ge h)]
        have hlt : 1 / 8 < |t - 1 / 2| := by simpa [ε] using lt_of_not_ge h
        have hsq : (1 / 64 : ℝ) < (t - 1 / 2) ^ 2 := by
          rw [← sq_abs (t - 1 / 2)]; nlinarith
        norm_num [ε, qMax]; linarith
  · intro j
    fin_cases j <;>
    · dsimp [c, ψ]; rw [hcMinus, hθ0 _, stepMinus_eq_neg_one_of_le (by norm_num [ε])]
      norm_num [ε, qMax]
  · dsimp only
    let η : CubePoint 3 := mkCubePoint ![1 / 2, 0, 1 / 2]
    have hη_cube : η ∈ cubeSet 3 := mem_cubeSet.mpr fun i ↦ by
      fin_cases i <;> simp [η, Set.mem_Icc] <;> norm_num
    have hval_θ : tensorPoly ψ (tensorProdCoeffs c) (θ 0) = 1 / 4 := by
      rw [tensorPoly_tensorProdCoeffs, Fin.prod_univ_three]
      simp only [c, ψ, hθ0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hcMinus, hcPlus]; norm_num
    have hval_η : tensorPoly ψ (tensorProdCoeffs c) η = -15 / 4 := by
      rw [tensorPoly_tensorProdCoeffs, Fin.prod_univ_three]
      simp only [c, ψ, η, mkCubePoint_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      rw [hcMinus, hcMinus, hcPlus]; norm_num
    refine ⟨by norm_num [qMax], by rw [hval_θ]; norm_num [qMax], ⟨η, hη_cube, by linarith⟩, ?_⟩
    intro hQ0; have hα1 := (isDualCertQ0_iff.mp hQ0).2.1; norm_num [qMax] at hα1

/-- Non-vacuity witness for all sound standing hypotheses of `prop:2` (`Even M`, `2 * K + 2 ≤ M`,
`0 < ε`, `2 * ε < sep`, `IsEpsSeparatedTuple θ sep`, and positively oriented continuous `T`-systems
on `[0, 1]`) at `d = 3, K = 1, M = 4` using shifted Gaussians. -/
theorem prop_2_standing_hypotheses_nonvacuous :
    ∃ (ψ : Fin 3 → Fin 4 → ℝ → ℝ) (θ : Fin 1 → CubePoint 3) (ε sep : ℝ),
      2 * 1 + 2 ≤ 4 ∧ Even 4 ∧ 0 < ε ∧ 2 * ε < sep ∧ IsEpsSeparatedTuple θ sep ∧
      (∀ i : Fin 3, Real.IsPosTchebychevSystemOn (ψ i) (Set.Icc 0 1)) := by
  let grid : Fin 3 → Fin 4 → ℝ := fun _ m ↦ (m : ℝ) / 3
  let ψ : Fin 3 → Fin 4 → ℝ → ℝ := shiftedPsf (fun _ x ↦ Real.exp (-1 * x ^ 2)) grid
  let θ : Fin 1 → CubePoint 3 := fun _ ↦ mkCubePoint ![1 / 2, 1 / 2, 1 / 2]
  let ε : ℝ := 1 / 8
  let sep : ℝ := 3 / 8
  have hpos : ∀ i : Fin 3, Real.IsPosTchebychevSystemOn (ψ i) (Set.Icc 0 1) := fun i ↦ by
    have hgrid : StrictMono (grid i) := fun j k hjk ↦
      div_lt_div_of_pos_right (Nat.cast_lt.mpr hjk) (by norm_num)
    have hgauss := Real.isPosTchebychevSystemOn_gaussian zero_lt_one hgrid (Set.Icc 0 1)
    have hψ_eq : ψ i = fun m t ↦ Real.exp (-1 * (t - grid i m) ^ 2) := by
      ext m t; simp only [ψ, shiftedPsf_apply]; congr 1; ring
    rwa [hψ_eq]
  have hsep : IsEpsSeparatedTuple θ sep := isEpsSeparatedTuple_iff.mpr
    ⟨fun k i ↦ by fin_cases k; fin_cases i <;> simp [θ, sep] <;> norm_num,
      fun k l hkl _ ↦ absurd (Subsingleton.elim k l) hkl⟩
  exact ⟨ψ, θ, ε, sep, by decide, ⟨2, rfl⟩, by norm_num [ε], by norm_num [ε, sep], hsep, hpos⟩

end Prop2Refutation

end Papers.arxiv_2210_09979
