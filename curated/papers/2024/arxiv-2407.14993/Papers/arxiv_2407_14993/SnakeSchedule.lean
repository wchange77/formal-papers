module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Schötz, Maximilian Siebel, "Lower
   Bounds for Nonparametric Estimation of Ordinary Differential Equations", arXiv:2407.14993 (v1),
   https://arxiv.org/abs/2407.14993v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_14993.MasterTheorem
public import Papers.arxiv_2407_14993.OdeFlow
public import Papers.arxiv_2407_14993.StubbleProbabilistic
public import Papers.arxiv_2407_14993.TubeCovering

import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Snake Observation Schedules, Uniform Witness, and Pulse-Master Bridge

Formalizes under standard Lean axioms the snake-model observation schedule (`HasSnakeSchedule`,
`snakeObs`), the uniform-time schedule witness `uniformSnakeSchedule` satisfying `HasCoverTime`
with constant `2` (and `3` for Remark 4.6(i)), nonemptiness of `snakeParamClass` under the
covering-time lower bound, and the multi-pulse covering and master-theorem bridge lemmas for
Section 4 / Appendix D.2 (`arXiv:2407.14993v1`).

## Main declarations

* `HasSnakeSchedule`, `snakeObs`, `snakeObs_congr_of_flow`: observation-schedule admissibility
  and noiseless observation map `k ↦ U(θ.f, θ.xInit j_k, t_{j_k, i_k})`.
* `uniformSnakeNObs`, `uniformSnakeTime`, `hasSnakeSchedule_uniformSnakeSchedule`,
  `hasSnakeSchedule_uniformSnakeSchedule_three`: explicit uniform midpoint schedule proving joint
  non-vacuity of `HasSnakeSchedule` with `C_cvrtm = 2` and `3`.
* `snakeC_rmax`, `snakeC_Tsum`, `snakeRhoPlus`, `snakeK_a`, `snakePulseRefVec`: scale-invariant
  covering and pulse constants depending only on `(d, β)`.
* `exists_snakeParamClass_null`, `snake_pulse_master_hyps`: nonemptiness of `snakeParamClass` and
  verification of Assumption B.5 / `MasterTheorem` hypotheses for multi-pulse snake perturbations.

## Source correspondence

* Section 4.1–4.2 (`\label{eq:snake:lower:data}`,
  `sec_snake.tex`) — `HasSnakeSchedule`, `snakeObs`, `uniformSnakeNObs`, `uniformSnakeTime`.
* Section D.2 (`sec_app_snake.tex`, lines 235–412) — `snake_pulse_master_hyps`.

## Formalization Notes

In `sec_app_snake.tex` (line 361), the proof bounds the projected-ball count by `m * r^d` for all
`r ∈ [ρ_n^-, ρ_n^+]`; when `r < δ`, a ball around a grid trajectory still contains `1` point.
Restricting `ρMinus := max δ ((1 / 2) * C_cvrtm⁻¹ * L_0 * T_sum / n)` restores `r ≥ δ` on
`[ρMinus, ρPlus]` for `B ≤ δ^(-γ)`, leaving `δ^(-γ) < B` to deterministic separation.
-/

public section

namespace Papers.arxiv_2407_14993

noncomputable section

open MeasureTheory Real Set
open scoped ContDiff ENNReal NNReal BigOperators Topology

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev VF (d : ℕ) := Euc d → Euc d

/-! ### 1. Snake observation schedules and noiseless observations -/

/-- Admissibility of a trajectory-time observation schedule `(nObs, t)` with `n` total samples,
total horizon `Tsum`, and `HasCoverTime` constant `Ccvrtm` (`\assuRef{CoverTime}`). -/
def HasSnakeSchedule (n : ℕ) (Tsum Ccvrtm : ℝ)
    (nObs : ∀ {m : ℕ}, (Fin m → ℝ) → Fin m → ℕ)
    (t : ∀ {m : ℕ}, (T : Fin m → ℝ) → (j : Fin m) → Fin (nObs T j) → ℝ) : Prop :=
  0 < Ccvrtm ∧ ∀ {m : ℕ}, 0 < m → ∀ {T : Fin m → ℝ}, (∀ j, 0 < T j) → (∑ j, T j = Tsum) →
    (∑ j : Fin m, nObs T j = n) ∧
    (∀ j i, t T j i ∈ Set.Icc 0 (T j)) ∧
    HasCoverTime T (t T) Ccvrtm

lemma hasSnakeSchedule_def (n : ℕ) (Tsum Ccvrtm : ℝ)
    (nObs : ∀ {m : ℕ}, (Fin m → ℝ) → Fin m → ℕ)
    (t : ∀ {m : ℕ}, (T : Fin m → ℝ) → (j : Fin m) → Fin (nObs T j) → ℝ) :
    HasSnakeSchedule n Tsum Ccvrtm nObs t =
      (0 < Ccvrtm ∧ ∀ {m : ℕ}, 0 < m → ∀ {T : Fin m → ℝ}, (∀ j, 0 < T j) → (∑ j, T j = Tsum) →
        (∑ j : Fin m, nObs T j = n) ∧
        (∀ j i, t T j i ∈ Set.Icc 0 (T j)) ∧
        HasCoverTime T (t T) Ccvrtm) := by rfl

@[simp, grind =]
lemma hasSnakeSchedule_iff {n : ℕ} {Tsum Ccvrtm : ℝ}
    {nObs : ∀ {m : ℕ}, (Fin m → ℝ) → Fin m → ℕ}
    {t : ∀ {m : ℕ}, (T : Fin m → ℝ) → (j : Fin m) → Fin (nObs T j) → ℝ} :
    HasSnakeSchedule n Tsum Ccvrtm nObs t ↔
      0 < Ccvrtm ∧ ∀ {m : ℕ}, 0 < m → ∀ {T : Fin m → ℝ}, (∀ j, 0 < T j) → (∑ j, T j = Tsum) →
        (∑ j : Fin m, nObs T j = n) ∧
        (∀ j i, t T j i ∈ Set.Icc 0 (T j)) ∧
        HasCoverTime T (t T) Ccvrtm := by rfl

lemma HasSnakeSchedule.pos {n : ℕ} {Tsum Ccvrtm : ℝ}
    {nObs : ∀ {m : ℕ}, (Fin m → ℝ) → Fin m → ℕ}
    {t : ∀ {m : ℕ}, (T : Fin m → ℝ) → (j : Fin m) → Fin (nObs T j) → ℝ}
    (h : HasSnakeSchedule n Tsum Ccvrtm nObs t) : 0 < Ccvrtm := h.1

lemma HasSnakeSchedule.mono {n : ℕ} {Tsum C₁ C₂ : ℝ}
    {nObs : ∀ {m : ℕ}, (Fin m → ℝ) → Fin m → ℕ}
    {t : ∀ {m : ℕ}, (T : Fin m → ℝ) → (j : Fin m) → Fin (nObs T j) → ℝ}
    (h : HasSnakeSchedule n Tsum C₁ nObs t) (hC : C₁ ≤ C₂) :
    HasSnakeSchedule n Tsum C₂ nObs t := by
  refine ⟨lt_of_lt_of_le h.1 hC, fun {m} hm {T} hT hsum ↦ ?_⟩
  obtain ⟨hn, ht_mem, hcov⟩ := h.2 hm hT hsum
  refine ⟨hn, ht_mem, ?_⟩
  rw [hasCoverTime_def] at hcov ⊢
  refine ⟨lt_of_lt_of_le h.1 hC, fun j {a b} ha hab hb ↦ ?_⟩
  refine (hcov.2 j ha hab hb).trans (max_le_max le_rfl ?_)
  have hTsum_nn : 0 ≤ ∑ k, T k := hsum ▸ (Finset.sum_nonneg fun k _ ↦ (hT k).le)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (sub_nonneg.mpr hab.le)) (Nat.cast_nonneg _)) hTsum_nn

/-- Noiseless observation vector `k ↦ U(θ.f, θ.xInit j_k, t_{j_k, i_k})` in `Fin n → ℝ^d` for a
trajectory family `θ`, defaulting to `0` if `∑ j, nObs θ.T j ≠ n`. -/
def snakeObs {d : ℕ} (n : ℕ) (nObs : ∀ {m : ℕ}, (Fin m → ℝ) → Fin m → ℕ)
    (t : ∀ {m : ℕ}, (T : Fin m → ℝ) → (j : Fin m) → Fin (nObs T j) → ℝ)
    (θ : TrajectoryFamily d) : Fin n → EuclideanSpace ℝ (Fin d) :=
  if h : ∑ j : Fin θ.m, nObs θ.T j = n then
    fun k ↦
      let p := obsIndexEquiv (nObs θ.T) (Fin.cast h.symm k)
      odeFlow θ.f (θ.xInit p.1) (t θ.T p.1 p.2)
  else fun _ ↦ 0

lemma snakeObs_def {d : ℕ} (n : ℕ) (nObs : ∀ {m : ℕ}, (Fin m → ℝ) → Fin m → ℕ)
    (t : ∀ {m : ℕ}, (T : Fin m → ℝ) → (j : Fin m) → Fin (nObs T j) → ℝ)
    (θ : TrajectoryFamily d) :
    snakeObs n nObs t θ =
      if h : ∑ j : Fin θ.m, nObs θ.T j = n then
        fun k ↦
          let p := obsIndexEquiv (nObs θ.T) (Fin.cast h.symm k)
          odeFlow θ.f (θ.xInit p.1) (t θ.T p.1 p.2)
      else fun _ ↦ 0 := by rfl

lemma snakeObs_apply_of_sum_eq {d : ℕ} {n : ℕ} {nObs : ∀ {m : ℕ}, (Fin m → ℝ) → Fin m → ℕ}
    {t : ∀ {m : ℕ}, (T : Fin m → ℝ) → (j : Fin m) → Fin (nObs T j) → ℝ}
    {θ : TrajectoryFamily d} (h : ∑ j : Fin θ.m, nObs θ.T j = n) (k : Fin n) :
    snakeObs n nObs t θ k =
      let p := obsIndexEquiv (nObs θ.T) (Fin.cast h.symm k)
      odeFlow θ.f (θ.xInit p.1) (t θ.T p.1 p.2) := by
  rw [snakeObs_def, dite_eq_left_of_eq_true (eq_true h)]

lemma snakeObs_congr_of_flow {d m n : ℕ} {nObs : ∀ {m' : ℕ}, (Fin m' → ℝ) → Fin m' → ℕ}
    {t : ∀ {m' : ℕ}, (T : Fin m' → ℝ) → (j : Fin m') → Fin (nObs T j) → ℝ}
    {f₀ f₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xInit : Fin m → EuclideanSpace ℝ (Fin d)} {T : Fin m → ℝ}
    (hflow : ∀ (j : Fin m) (s : ℝ), odeFlow f₀ (xInit j) s = odeFlow f₁ (xInit j) s)
    (k : Fin n) :
    snakeObs n nObs t ⟨m, f₀, xInit, T⟩ k = snakeObs n nObs t ⟨m, f₁, xInit, T⟩ k := by
  by_cases h : ∑ j : Fin m, nObs T j = n
  · rw [snakeObs_apply_of_sum_eq (θ := ⟨m, f₀, xInit, T⟩) h k,
      snakeObs_apply_of_sum_eq (θ := ⟨m, f₁, xInit, T⟩) h k]
    exact hflow _ _
  · rw [snakeObs_def, dite_eq_right_of_eq_false (eq_false h),
      snakeObs_def, dite_eq_right_of_eq_false (eq_false h)]

/-! ### 2. Uniform midpoint schedule witness -/

private def uniformGridTime (n : ℕ) (Tsum : ℝ) (k : Fin n) : ℝ :=
  ((k.1 : ℝ) + 1 / 2) * (Tsum / (n : ℝ))

private def trajPrefSum {m : ℕ} (T : Fin m → ℝ) (r : ℕ) : ℝ :=
  ∑ j : Fin m, if j.1 < r then T j else 0

private lemma trajPrefSum_zero {m : ℕ} (T : Fin m → ℝ) : trajPrefSum T 0 = 0 := by
  simp [trajPrefSum]

private lemma trajPrefSum_self {m : ℕ} (T : Fin m → ℝ) :
    trajPrefSum T m = ∑ j : Fin m, T j := by
  refine Finset.sum_congr rfl fun j _ ↦ by simp [j.2]

private lemma trajPrefSum_succ {m : ℕ} (T : Fin m → ℝ) (j : Fin m) :
    trajPrefSum T (j.1 + 1) = trajPrefSum T j.1 + T j := by
  rw [trajPrefSum, trajPrefSum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase Finset.univ (fun i : Fin m ↦ if i.1 < j.1 then T i else 0)
      (Finset.mem_univ j)]
  simp only [Nat.lt_add_one, ↓reduceIte, lt_self_iff_false]
  have hcongr : ∑ i ∈ Finset.univ.erase j, (if i.1 < j.1 + 1 then T i else 0) =
      ∑ i ∈ Finset.univ.erase j, if i.1 < j.1 then T i else 0 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hi)
    by_cases hlt : i.1 < j.1
    · simp [hlt, lt_trans hlt (Nat.lt_succ_self _)]
    · have hgt : ¬ i.1 < j.1 + 1 := by omega
      simp [hlt, hgt]
  rw [hcongr]; ring

private def uniformTrajAssign (n : ℕ) (Tsum : ℝ) {m : ℕ} (hm : 0 < m)
    (T : Fin m → ℝ) (k : Fin n) : Fin m := by
  classical
  let S := Finset.univ.filter fun j : Fin m ↦ trajPrefSum T j.1 ≤ uniformGridTime n Tsum k
  exact if hS : S.Nonempty then S.max' hS else ⟨0, hm⟩

/-- Uniform midpoint schedule sample counts `uniformSnakeNObs n Tsum T j`. -/
def uniformSnakeNObs (n : ℕ) (Tsum : ℝ) {m : ℕ} (T : Fin m → ℝ) (j : Fin m) : ℕ :=
  if hm : 0 < m then
    (Finset.univ.filter fun k : Fin n ↦ uniformTrajAssign n Tsum hm T k = j).card
  else 0

/-- Uniform midpoint schedule observation times `uniformSnakeTime n Tsum T j i`. -/
def uniformSnakeTime (n : ℕ) (Tsum : ℝ) {m : ℕ} (T : Fin m → ℝ) (j : Fin m)
    (i : Fin (uniformSnakeNObs n Tsum T j)) : ℝ :=
  if hm : 0 < m then
    let I := Finset.univ.filter fun k : Fin n ↦ uniformTrajAssign n Tsum hm T k = j
    have hcard : I.card = uniformSnakeNObs n Tsum T j := by
      dsimp only [uniformSnakeNObs]; rw [dite_eq_left_of_eq_true (eq_true hm)]
    uniformGridTime n Tsum ((I.orderIsoOfFin hcard i).1) - trajPrefSum T j.1
  else 0

/-- Joint non-vacuity of `HasSnakeSchedule` with `Ccvrtm = 2`: for any `0 < n` and `0 < Tsum`,
the uniform midpoint schedule satisfies `HasSnakeSchedule n Tsum 2`. -/
theorem hasSnakeSchedule_uniformSnakeSchedule {n : ℕ} (hn : 0 < n) {Tsum : ℝ} (hTsum : 0 < Tsum) :
    HasSnakeSchedule n Tsum 2 (uniformSnakeNObs n Tsum) (uniformSnakeTime n Tsum) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hg_bounds : ∀ k : Fin n, 0 < uniformGridTime n Tsum k ∧ uniformGridTime n Tsum k < Tsum :=
    fun k ↦ by
      have hk_nn : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg _
      have hk_le : (k.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k.2
      refine ⟨mul_pos (by linarith) (div_pos hTsum hn_pos), ?_⟩
      dsimp [uniformGridTime]
      calc ((k.1 : ℝ) + 1 / 2) * (Tsum / (n : ℝ)) < (n : ℝ) * (Tsum / (n : ℝ)) :=
            mul_lt_mul_of_pos_right (by linarith) (div_pos hTsum hn_pos)
        _ = Tsum := mul_div_cancel₀ Tsum hn_pos.ne'
  refine ⟨by norm_num, fun {m} hm {T} hT hsum ↦ ?_⟩
  have hsum_n : ∑ j : Fin m, uniformSnakeNObs n Tsum T j = n := by
    have hcongr : ∀ j : Fin m, uniformSnakeNObs n Tsum T j =
        (Finset.univ.filter fun k : Fin n ↦ uniformTrajAssign n Tsum hm T k = j).card :=
      fun j ↦ by dsimp only [uniformSnakeNObs]; rw [dite_eq_left_of_eq_true (eq_true hm)]
    simp_rw [hcongr]
    rw [← Finset.card_eq_sum_card_fiberwise (f := uniformTrajAssign n Tsum hm T)
      (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin m)))
      fun k _ ↦ Finset.mem_univ _]
    simp
  have hinterval : ∀ k : Fin n,
      let j := uniformTrajAssign n Tsum hm T k
      trajPrefSum T j.1 ≤ uniformGridTime n Tsum k ∧
        uniformGridTime n Tsum k < trajPrefSum T j.1 + T j := fun k ↦ by
    classical
    let S := Finset.univ.filter fun j : Fin m ↦ trajPrefSum T j.1 ≤ uniformGridTime n Tsum k
    have hS0 : ⟨0, hm⟩ ∈ S := by
      simp [S, trajPrefSum_zero, (hg_bounds k).1.le]
    have hS_ne : S.Nonempty := ⟨⟨0, hm⟩, hS0⟩
    have hj_def : uniformTrajAssign n Tsum hm T k = S.max' hS_ne := by
      simp [uniformTrajAssign, S, hS_ne]
    set j := uniformTrajAssign n Tsum hm T k
    have hj_mem : j ∈ S := by rw [hj_def]; exact Finset.max'_mem S hS_ne
    refine ⟨(Finset.mem_filter.mp hj_mem).2, ?_⟩
    by_contra hnot; push Not at hnot
    rw [← trajPrefSum_succ T j] at hnot
    by_cases hjm : j.1 + 1 < m
    · have hj1_mem : ⟨j.1 + 1, hjm⟩ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
      have hmax : (⟨j.1 + 1, hjm⟩ : Fin m) ≤ S.max' hS_ne :=
        Finset.le_max' S ⟨j.1 + 1, hjm⟩ hj1_mem
      rw [← hj_def] at hmax
      have hle : j.1 + 1 ≤ j.1 := Fin.le_def.mp hmax
      omega
    · have hjeq : j.1 + 1 = m := by have := j.2; omega
      rw [hjeq, trajPrefSum_self, hsum] at hnot
      exact absurd (lt_of_lt_of_le (hg_bounds k).2 hnot) (lt_irrefl _)
  have ht_mem : ∀ j i, uniformSnakeTime n Tsum T j i ∈ Set.Icc 0 (T j) := fun j i ↦ by
    let I := Finset.univ.filter fun k : Fin n ↦ uniformTrajAssign n Tsum hm T k = j
    have hcard : I.card = uniformSnakeNObs n Tsum T j := by
      dsimp only [uniformSnakeNObs]; rw [dite_eq_left_of_eq_true (eq_true hm)]
    let k : Fin n := (I.orderIsoOfFin hcard i).1
    have hk_mem : k ∈ I := (I.orderIsoOfFin hcard i).2
    have hassign : uniformTrajAssign n Tsum hm T k = j := (Finset.mem_filter.mp hk_mem).2
    have hi_k := hinterval k; rw [hassign] at hi_k
    have ht_eq : uniformSnakeTime n Tsum T j i = uniformGridTime n Tsum k - trajPrefSum T j.1 := by
      dsimp only [uniformSnakeTime]; rw [dite_eq_left_of_eq_true (eq_true hm)]
    rw [ht_eq]
    exact ⟨sub_nonneg.mpr hi_k.1, (sub_lt_iff_lt_add'.mpr hi_k.2).le⟩
  refine ⟨hsum_n, ht_mem, ?_⟩
  rw [hasCoverTime_def]; refine ⟨by norm_num, fun j a b _ hab _ ↦ ?_⟩
  rw [hsum_n, hsum]
  let I := Finset.univ.filter fun k : Fin n ↦ uniformTrajAssign n Tsum hm T k = j
  have hcard : I.card = uniformSnakeNObs n Tsum T j := by
    dsimp only [uniformSnakeNObs]; rw [dite_eq_left_of_eq_true (eq_true hm)]
  let F := Finset.univ.filter fun i : Fin (uniformSnakeNObs n Tsum T j) ↦
    uniformSnakeTime n Tsum T j i ∈ Set.Icc a b
  let G := Finset.univ.filter fun k : Fin n ↦
    uniformGridTime n Tsum k ∈ Set.Icc (trajPrefSum T j.1 + a) (trajPrefSum T j.1 + b)
  let φ : Fin (uniformSnakeNObs n Tsum T j) ↪ Fin n :=
    ⟨fun i ↦ (I.orderIsoOfFin hcard i).1, fun i₁ i₂ h ↦
      (I.orderIsoOfFin hcard).injective (Subtype.ext h)⟩
  have hFG : F.map φ ⊆ G := fun k hk ↦ by
    rcases Finset.mem_map.mp hk with ⟨i, hi, rfl⟩
    have hi_mem := (Finset.mem_filter.mp hi).2
    have ht_eq : uniformSnakeTime n Tsum T j i =
        uniformGridTime n Tsum (φ i) - trajPrefSum T j.1 := by
      dsimp only [uniformSnakeTime]; rw [dite_eq_left_of_eq_true (eq_true hm)]; rfl
    rw [ht_eq] at hi_mem
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ⟨by linarith [hi_mem.1], by linarith [hi_mem.2]⟩⟩
  have hF_le_G : F.card ≤ G.card := (Finset.card_map φ).symm.trans_le (Finset.card_le_card hFG)
  by_cases hG1 : G.card ≤ 1
  · exact (by exact_mod_cast hF_le_G.trans hG1 : (F.card : ℝ) ≤ 1).trans (le_max_left _ _)
  · have hG2 : 2 ≤ G.card := by omega
    have hG_ne : G.Nonempty := Finset.card_pos.mp (by omega)
    let kmin := G.min' hG_ne; let kmax := G.max' hG_ne
    have hkmin_lt : kmin < kmax := by
      by_contra hge
      have hle : kmax ≤ kmin := not_lt.mp hge
      have hsub1 : G ⊆ {kmin} := fun k hk ↦ Finset.mem_singleton.mpr
        (le_antisymm ((G.le_max' k hk).trans hle) (G.min'_le k hk))
      have hc := Finset.card_le_card hsub1; rw [Finset.card_singleton] at hc; omega
    have hmapG : G.map ⟨Fin.val, Fin.val_injective⟩ ⊆ Finset.Icc kmin.1 kmax.1 := fun x hx ↦ by
      rcases Finset.mem_map.mp hx with ⟨k, hk, rfl⟩
      exact Finset.mem_Icc.mpr ⟨Fin.le_def.mp (G.min'_le k hk), Fin.le_def.mp (G.le_max' k hk)⟩
    have hG_le_span : G.card ≤ kmax.1 + 1 - kmin.1 := by
      have hc := Finset.card_le_card hmapG; rwa [Finset.card_map, Nat.card_Icc] at hc
    have hk_diff_pos : 1 ≤ kmax.1 - kmin.1 := Nat.sub_pos_of_lt hkmin_lt
    have hk_nat_le : G.card ≤ 2 * (kmax.1 - kmin.1) := by omega
    have hmin_mem := (Finset.mem_filter.mp (G.min'_mem hG_ne)).2
    have hmax_mem := (Finset.mem_filter.mp (G.max'_mem hG_ne)).2
    have hgrid_span : ((kmax.1 - kmin.1 : ℕ) : ℝ) * (Tsum / (n : ℝ)) ≤ b - a := by
      have hcast : ((kmax.1 - kmin.1 : ℕ) : ℝ) = (kmax.1 : ℝ) - (kmin.1 : ℝ) :=
        Nat.cast_sub (Fin.le_def.mp hkmin_lt.le)
      rw [hcast]
      calc ((kmax.1 : ℝ) - (kmin.1 : ℝ)) * (Tsum / (n : ℝ))
          = uniformGridTime n Tsum kmax - uniformGridTime n Tsum kmin := by
            dsimp [uniformGridTime]; ring
        _ ≤ (trajPrefSum T j.1 + b) - (trajPrefSum T j.1 + a) :=
            sub_le_sub hmax_mem.2 hmin_mem.1
        _ = b - a := by ring
    refine le_trans ?_ (le_max_right _ _)
    calc (F.card : ℝ) ≤ (G.card : ℝ) := by exact_mod_cast hF_le_G
      _ ≤ 2 * ((kmax.1 - kmin.1 : ℕ) : ℝ) := by exact_mod_cast hk_nat_le
      _ = 2 * (((kmax.1 - kmin.1 : ℕ) : ℝ) * (Tsum / (n : ℝ))) * (n : ℝ) / Tsum := by
          field_simp [hTsum.ne', hn_pos.ne']
      _ ≤ 2 * (b - a) * (n : ℝ) / Tsum :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hgrid_span zero_le_two) hn_pos.le) hTsum.le

/-- **Remark 4.6(i)**: the uniform midpoint schedule also satisfies `HasSnakeSchedule n Tsum 3`. -/
theorem hasSnakeSchedule_uniformSnakeSchedule_three {n : ℕ} (hn : 0 < n) {Tsum : ℝ}
    (hTsum : 0 < Tsum) :
    HasSnakeSchedule n Tsum 3 (uniformSnakeNObs n Tsum) (uniformSnakeTime n Tsum) :=
  (hasSnakeSchedule_uniformSnakeSchedule hn hTsum).mono (by norm_num)

/-! ### 3. Pulse reference vector, tube-covering constants, and nonemptiness -/

/-- Minimum lower-order Lipschitz ratio `c_{rmax}(β) = 2 * 3 ^ (strictFloorNat β + 1)` ensuring
unit scaling radius `1 ≤ rmaxScale` in multi-pulse constructions. -/
def snakeC_rmax (β : ℝ) : ℝ := 2 * (3 : ℝ) ^ (strictFloorNat β + 1)

lemma snakeC_rmax_def (β : ℝ) : snakeC_rmax β = 2 * (3 : ℝ) ^ (strictFloorNat β + 1) := by rfl

lemma snakeC_rmax_ge_six (β : ℝ) : 6 ≤ snakeC_rmax β := by
  have h3 : (3 : ℝ) ≤ (3 : ℝ) ^ (strictFloorNat β + 1) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (Nat.succ_pos _)
  rw [snakeC_rmax_def]; linarith

lemma snakeC_rmax_pos (β : ℝ) : 0 < snakeC_rmax β :=
  lt_of_lt_of_le (by norm_num) (snakeC_rmax_ge_six β)

/-- Direction-`1` reference pulse field `g(w) = (Lβ * pulseProto d β w) • e_2` on `ℝ^d`
(`2 ≤ d`). -/
def snakePulseRefVec {d : ℕ} (hd : 2 ≤ d) (β Lβ : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (Lβ * pulseProto d β w) • basisVec ⟨1, hd⟩

lemma snakePulseRefVec_def {d : ℕ} (hd : 2 ≤ d) (β Lβ : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    snakePulseRefVec hd β Lβ w = (Lβ * pulseProto d β w) • basisVec ⟨1, hd⟩ := by rfl

lemma continuous_snakePulseRefVec {d : ℕ} (hd : 2 ≤ d) (β Lβ : ℝ) :
    Continuous (snakePulseRefVec hd β Lβ) :=
  (continuous_const.mul (contDiff_pulseProto d β).continuous).smul continuous_const

lemma support_snakePulseRefVec_subset {d : ℕ} (hd : 2 ≤ d) (β Lβ : ℝ) :
    Function.support (snakePulseRefVec hd β Lβ) ⊆ Metric.ball 0 1 := fun _ hw ↦ by
  refine support_pulseProto_subset_ball d β (Function.mem_support.mpr fun h0 ↦ hw ?_)
  simp [snakePulseRefVec_def, h0]

lemma supNorm_pulseProto_pos {d : ℕ} (hd : 0 < d) (β : ℝ) : 0 < supNorm (pulseProto d β) := by
  obtain ⟨x, _, hx_ne⟩ := exists_mem_ball_pulseProto_ne_zero hd β
  have hbdd : ∃ M : ℝ, ∀ y, ‖pulseProto d β y‖ ≤ M :=
    ⟨pulseProtoBound d β, fun y ↦ by rw [Real.norm_eq_abs]; exact abs_pulseProto_le_bound d β y⟩
  have hpos : 0 < ‖pulseProto d β x‖ := norm_pos_iff.mpr hx_ne
  exact lt_of_lt_of_le hpos (norm_le_supNorm hbdd x)

lemma supNorm_snakePulseRefVec_eq {d : ℕ} (hd : 2 ≤ d) (β : ℝ) {Lβ : ℝ} (hLβ : 0 < Lβ) :
    supNorm (snakePulseRefVec hd β Lβ) = Lβ * supNorm (pulseProto d β) := by
  have hbdd : ∃ M : ℝ, ∀ y, ‖pulseProto d β y‖ ≤ M :=
    ⟨pulseProtoBound d β, fun y ↦ by rw [Real.norm_eq_abs]; exact abs_pulseProto_le_bound d β y⟩
  have hnorm_eq : ∀ y, ‖snakePulseRefVec hd β Lβ y‖ = Lβ * ‖pulseProto d β y‖ := fun y ↦ by
    rw [snakePulseRefVec_def, norm_smul, norm_basisVec, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_pos hLβ, Real.norm_eq_abs]
  refine le_antisymm (supNorm_le_of_forall_le (mul_pos hLβ (supNorm_pulseProto_pos (by omega) β)).le
    fun y ↦ (hnorm_eq y).symm ▸ mul_le_mul_of_nonneg_left (norm_le_supNorm hbdd y) hLβ.le) ?_
  obtain ⟨w₀, _, hmax, hsup⟩ := exists_norm_eq_supNorm_of_support_ball
    (contDiff_pulseProto d β).continuous (support_pulseProto_subset_ball d β)
  have hbdd_ref : ∃ M : ℝ, ∀ y, ‖snakePulseRefVec hd β Lβ y‖ ≤ M :=
    ⟨Lβ * pulseProtoBound d β, fun y ↦ (hnorm_eq y).symm ▸
      mul_le_mul_of_nonneg_left (by rw [Real.norm_eq_abs]; exact abs_pulseProto_le_bound d β y)
        hLβ.le⟩
  calc Lβ * supNorm (pulseProto d β) = ‖snakePulseRefVec hd β Lβ w₀‖ := by rw [hsup, hnorm_eq]
    _ ≤ supNorm (snakePulseRefVec hd β Lβ) := norm_le_supNorm hbdd_ref w₀

lemma lpNorm_snakePulseRefVec_eq {d : ℕ} (hd : 2 ≤ d) (β : ℝ) {Lβ : ℝ} (hLβ : 0 < Lβ) (p : ℝ) :
    lpNorm (snakePulseRefVec hd β Lβ) (ENNReal.ofReal p) volume =
      Lβ * lpNorm (snakePulseRefVec hd β 1) (ENNReal.ofReal p) volume := by
  have heq : snakePulseRefVec hd β Lβ = Lβ • snakePulseRefVec hd β 1 := by
    ext w; simp [snakePulseRefVec_def, smul_smul]
  rw [heq, lpNorm_const_smul, coe_nnNorm, Real.norm_eq_abs, abs_of_pos hLβ]

lemma lpNorm_snakeUnitRef_pos {d : ℕ} (hd : 2 ≤ d) (β : ℝ) {p : ℝ} (hp : 1 ≤ p) :
    0 < lpNorm (snakePulseRefVec hd β 1) (ENNReal.ofReal p) volume := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  let g₀ := snakePulseRefVec hd β 1
  have hg₀_memLp : MemLp g₀ (ENNReal.ofReal p) volume :=
    (continuous_snakePulseRefVec hd β 1).memLp_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1)
        ((support_snakePulseRefVec_subset hd β 1).trans Metric.ball_subset_closedBall))
  obtain ⟨w₀, _, hw₀_ne⟩ := exists_mem_ball_pulseProto_ne_zero (by omega : 0 < d) β
  have hcont_at := ((contDiff_pulseProto d β).continuous).continuousAt (x := w₀)
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.continuousAt_iff.mp hcont_at (|pulseProto d β w₀| / 2)
    (half_pos (abs_pos.mpr hw₀_ne))
  have hval_ge : ∀ x ∈ Metric.ball w₀ r₀, |pulseProto d β w₀| / 2 ≤ ‖g₀ x‖ := fun x hx ↦ by
    have hd_lt := hr₀_ball hx
    rw [Real.dist_eq, abs_sub_lt_iff] at hd_lt
    have hnorm : ‖g₀ x‖ = |pulseProto d β x| := by
      simp [g₀, snakePulseRefVec_def, norm_smul, norm_basisVec]
    rw [hnorm]
    rcases le_total 0 (pulseProto d β w₀) with hw | hw
    · rw [abs_of_nonneg hw] at hd_lt ⊢
      exact (le_abs_self _).trans' (by linarith [hd_lt.1])
    · rw [abs_of_nonpos hw] at hd_lt ⊢
      exact (neg_le_abs _).trans' (by linarith [hd_lt.2])
  have hc_pos : 0 < |pulseProto d β w₀| / 2 := half_pos (abs_pos.mpr hw₀_ne)
  have hlint_pos : 0 < ∫⁻ x, ‖g₀ x‖ₑ ^ p ∂volume := by
    refine lt_of_lt_of_le ?_ (setLIntegral_le_lintegral (Metric.ball w₀ r₀) _)
    calc (0 : ℝ≥0∞) < ENNReal.ofReal ((|pulseProto d β w₀| / 2) ^ p) *
            volume (Metric.ball w₀ r₀) :=
          ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hc_pos p)).ne'
            (Metric.measure_ball_pos volume w₀ hr₀_pos).ne'
      _ = ∫⁻ (_ : Euc d) in Metric.ball w₀ r₀,
            ENNReal.ofReal ((|pulseProto d β w₀| / 2) ^ p) ∂volume := by rw [setLIntegral_const]
      _ ≤ ∫⁻ x in Metric.ball w₀ r₀, ‖g₀ x‖ₑ ^ p ∂volume :=
          setLIntegral_mono' Metric.isOpen_ball.measurableSet fun x hx ↦ by
            rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
            exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hc_pos.le (hval_ge x hx) hp_pos.le)
  have hfin : eLpNorm g₀ (ENNReal.ofReal p) volume ≠ ⊤ := hg₀_memLp.eLpNorm_lt_top.ne
  have heq := eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
    hg₀_memLp.aestronglyMeasurable
  rw [ENNReal.toReal_ofReal hp_pos.le, eLpNorm'_eq_lintegral_eNorm] at heq
  rw [lpNorm]; refine ENNReal.toReal_pos ?_ hfin
  rw [heq]; exact (ENNReal.rpow_pos hlint_pos fun htop ↦ hfin (by
    rw [heq, htop, ENNReal.top_rpow_of_pos (by positivity)])).ne'

/-- Tube-covering constant from `exists_grid_tube_covering_pulseSum` for `(d, β)` (`2 ≤ d`,
`1 ≤ β`). -/
def snakeCovConst {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 1 ≤ β) : ℝ :=
  Classical.choose (exists_grid_tube_covering_pulseSum hd (zero_lt_one.trans_le hβ))

lemma snakeCovConst_pos {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 1 ≤ β) :
    0 < snakeCovConst hd hβ :=
  (Classical.choose_spec (exists_grid_tube_covering_pulseSum hd (zero_lt_one.trans_le hβ))).1

/-- Effective upper radius threshold `ρ_n^+` satisfying `ρPlus ≤ 1 / 2`, `ρPlus ≤ snakeCovConst⁻¹`,
and `ρPlus ≤ pulseBallInvConst d β`. -/
def snakeRhoPlus {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 1 ≤ β) : ℝ :=
  (max (2 : ℝ) (max (snakeCovConst hd hβ) (pulseBallInvConst d β)⁻¹))⁻¹

lemma snakeRhoPlus_pos {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 1 ≤ β) : 0 < snakeRhoPlus hd hβ := by
  have hcov := snakeCovConst_pos hd hβ
  have hinv := pulseBallInvConst_pos d β
  rw [snakeRhoPlus]; positivity

lemma snakeRhoPlus_le_half {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 1 ≤ β) :
    snakeRhoPlus hd hβ ≤ 1 / 2 := by
  rw [snakeRhoPlus]
  exact (inv_anti₀ (by norm_num : (0 : ℝ) < 2)
    (le_max_left (2 : ℝ) (max (snakeCovConst hd hβ) (pulseBallInvConst d β)⁻¹))).trans_eq
    (by norm_num)

lemma snakeRhoPlus_le_covInv {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 1 ≤ β) :
    snakeRhoPlus hd hβ ≤ (snakeCovConst hd hβ)⁻¹ := by
  rw [snakeRhoPlus]
  have hle : snakeCovConst hd hβ ≤
      max (2 : ℝ) (max (snakeCovConst hd hβ) (pulseBallInvConst d β)⁻¹) :=
    (le_max_left (snakeCovConst hd hβ) _).trans (le_max_right (2 : ℝ) _)
  exact inv_anti₀ (snakeCovConst_pos hd hβ) hle

lemma snakeRhoPlus_le_ballInvConst {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 1 ≤ β) :
    snakeRhoPlus hd hβ ≤ pulseBallInvConst d β := by
  rw [snakeRhoPlus]
  have hle : (pulseBallInvConst d β)⁻¹ ≤
      max (2 : ℝ) (max (snakeCovConst hd hβ) (pulseBallInvConst d β)⁻¹) :=
    (le_max_right (snakeCovConst hd hβ) _).trans (le_max_right (2 : ℝ) _)
  have h1 : (max (2 : ℝ) (max (snakeCovConst hd hβ) (pulseBallInvConst d β)⁻¹))⁻¹ ≤
      ((pulseBallInvConst d β)⁻¹)⁻¹ :=
    inv_anti₀ (inv_pos.mpr (pulseBallInvConst_pos d β)) hle
  rwa [inv_inv] at h1

/-- Minimum total-time constant `c_{Tsum}(d, β)` ensuring both `m_cov * C_cov / L_0 ≤ Tsum` and
`m_det(δ / 4) / L_0 ≤ Tsum` for `δ ≤ √d`. -/
def snakeC_Tsum {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 1 ≤ β) : ℝ :=
  max (snakeCovConst hd hβ * (snakeCovConst hd hβ + 2 * Real.sqrt d) ^ (d - 1))
    ((4 * Real.sqrt d) ^ (d - 1))

lemma snakeC_Tsum_pos {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 1 ≤ β) : 0 < snakeC_Tsum hd hβ := by
  have hcov := snakeCovConst_pos hd hβ
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  exact lt_of_lt_of_le (mul_pos hcov (pow_pos (by positivity) _)) (le_max_left _ _)

/-- Dimension- and smoothness-dependent quadratic observation constant `K_a(d, β)` in
`psiMaxOn^2 * chiCountOn ≤ ofReal (a_n * r^γ)`. -/
def snakeK_a {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 1 ≤ β) : ℝ :=
  (2 * pulseProtoBound d β) ^ 2 *
    (4 * (4 * (snakeCovConst hd hβ + Real.sqrt d) / 5 + 2) ^ (d - 1))

lemma snakeK_a_pos {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 1 ≤ β) : 0 < snakeK_a hd hβ := by
  have hcov := snakeCovConst_pos hd hβ
  have hpb := pulseProtoBound_pos d β
  rw [snakeK_a]; positivity

private lemma rmaxScale_ge_one_of_le {β : ℝ} (hβ : 0 < β) {L : Fin (strictFloorNat β + 1) → ℝ}
    {Lβ : ℝ} (hLβ : 0 < Lβ) (hL_ge : ∀ k, snakeC_rmax β * Lβ ≤ L k) :
    1 ≤ rmaxScale β L Lβ 0 (fun _ ↦ snakeC_rmax β) := by
  rw [rmaxScale_def, Finset.le_inf'_iff]; intro k _
  have hden : 0 < Lβ * snakeC_rmax β := mul_pos hLβ (snakeC_rmax_pos β)
  by_cases hk : k = 0
  · subst hk; simp only [↓reduceIte, abs_zero, sub_zero]
    exact Real.one_le_rpow ((one_le_div hden).mpr (by linarith [hL_ge 0]))
      (one_div_nonneg.mpr hβ.le)
  · simp only [hk, ↓reduceIte]
    have hk_lt : (k.1 : ℝ) < β :=
      lt_of_le_of_lt (by exact_mod_cast Nat.lt_succ_iff.mp k.2) (strictFloorNat_lt_self hβ)
    exact Real.one_le_rpow ((one_le_div hden).mpr (by linarith [hL_ge k]))
      (one_div_nonneg.mpr (sub_pos.mpr hk_lt).le)

private lemma snake_grid_count_time_le {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 1 ≤ β) {L0 Tsum δ : ℝ}
    (hL0 : 0 < L0) (hδ : 0 < δ) (hδ_sq : δ ≤ Real.sqrt d)
    (hTsum_ge : snakeC_Tsum hd hβ * δ ^ (-((d - 1 : ℕ) : ℝ)) * L0⁻¹ ≤ Tsum) :
    let C_cov := snakeCovConst hd hβ
    let N := ⌈C_cov * δ⁻¹⌉₊
    let m := (N + 1) ^ (d - 1)
    let hm_pos : 0 < m := pow_pos (Nat.add_pos_right N zero_lt_one) (d - 1)
    let T : Fin m → ℝ := fun j ↦
      if j = ⟨0, hm_pos⟩ then Tsum - ((m - 1 : ℕ) : ℝ) * (C_cov / L0) else C_cov / L0
    0 < m ∧ (∀ j : Fin m, C_cov / L0 ≤ T j) ∧ (∀ j : Fin m, 0 < T j) ∧
      (∑ j : Fin m, T j = Tsum) ∧ (m : ℝ) ≤ (snakeCovConst hd hβ + 2 * Real.sqrt d) ^ (d - 1) *
        δ ^ (-((d - 1 : ℕ) : ℝ)) := by
  have hcov_pos := snakeCovConst_pos hd hβ
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  let C_cov := snakeCovConst hd hβ
  let N := ⌈C_cov * δ⁻¹⌉₊
  let m := (N + 1) ^ (d - 1)
  have hm_pos : 0 < m := pow_pos (Nat.add_pos_right N zero_lt_one) (d - 1)
  have h1_le : 1 ≤ Real.sqrt d * δ⁻¹ := by rw [← div_eq_mul_inv]; exact (one_le_div hδ).mpr hδ_sq
  have hm_le : (m : ℝ) ≤ (C_cov + 2 * Real.sqrt d) ^ (d - 1) * δ ^ (-((d - 1 : ℕ) : ℝ)) := by
    have hN1 : (N : ℝ) + 1 ≤ (C_cov + 2 * Real.sqrt d) * δ⁻¹ := by
      have hceil := (Nat.ceil_lt_add_one (by positivity : 0 ≤ C_cov * δ⁻¹)).le
      nlinarith
    calc (m : ℝ) = ((N : ℝ) + 1) ^ (d - 1) := by push_cast [m]; rfl
      _ ≤ ((C_cov + 2 * Real.sqrt d) * δ⁻¹) ^ (d - 1) :=
          pow_le_pow_left₀ (by positivity) hN1 (d - 1)
      _ = (C_cov + 2 * Real.sqrt d) ^ (d - 1) * δ ^ (-((d - 1 : ℕ) : ℝ)) := by
          rw [mul_pow, inv_pow, ← Real.rpow_natCast δ (d - 1), ← Real.rpow_neg hδ.le]
  have hm_Tsum : (m : ℝ) * (C_cov / L0) ≤ Tsum := by
    have h1 : C_cov * (C_cov + 2 * Real.sqrt d) ^ (d - 1) ≤ snakeC_Tsum hd hβ := le_max_left _ _
    calc (m : ℝ) * (C_cov / L0)
        ≤ ((C_cov + 2 * Real.sqrt d) ^ (d - 1) * δ ^ (-((d - 1 : ℕ) : ℝ))) * (C_cov / L0) :=
          mul_le_mul_of_nonneg_right hm_le (by positivity)
      _ = (C_cov * (C_cov + 2 * Real.sqrt d) ^ (d - 1)) * δ ^ (-((d - 1 : ℕ) : ℝ)) * L0⁻¹ := by
          rw [div_eq_mul_inv]; ring
      _ ≤ snakeC_Tsum hd hβ * δ ^ (-((d - 1 : ℕ) : ℝ)) * L0⁻¹ := by gcongr
      _ ≤ Tsum := hTsum_ge
  let j₀ : Fin m := ⟨0, hm_pos⟩
  let T : Fin m → ℝ := fun j ↦
    if j = j₀ then Tsum - ((m - 1 : ℕ) : ℝ) * (C_cov / L0) else C_cov / L0
  have hT_ge : ∀ j : Fin m, C_cov / L0 ≤ T j := fun j ↦ by
    dsimp only [T]; split_ifs
    · have hm1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm_pos
      linarith [show ((m - 1 : ℕ) : ℝ) * (C_cov / L0) + C_cov / L0 = (m : ℝ) * (C_cov / L0) by
        rw [← hm1]; ring]
    · exact le_rfl
  have hT_pos : ∀ j : Fin m, 0 < T j := fun j ↦ (div_pos hcov_pos hL0).trans_le (hT_ge j)
  have hT_sum : ∑ j : Fin m, T j = Tsum := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
    have herase : ∑ j ∈ Finset.univ.erase j₀, T j = ((m - 1 : ℕ) : ℝ) * (C_cov / L0) := by
      have hcongr : ∑ j ∈ Finset.univ.erase j₀, T j = ∑ _ ∈ Finset.univ.erase j₀, (C_cov / L0) :=
        Finset.sum_congr rfl fun j hj ↦ by simp [T, Finset.ne_of_mem_erase hj]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
        nsmul_eq_mul]
    have hj₀_val : T j₀ = Tsum - ((m - 1 : ℕ) : ℝ) * (C_cov / L0) := by simp [T]
    rw [hj₀_val, herase]; ring
  exact ⟨hm_pos, hT_ge, hT_pos, hT_sum, hm_le⟩

/-- Null-family nonemptiness of `snakeParamClass` whenever `δ ≤ √d` and
`snakeC_Tsum hd hβ * δ ^ (-((d - 1 : ℕ) : ℝ)) * (L 0)⁻¹ ≤ Tsum`. -/
theorem exists_snakeParamClass_null {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 1 ≤ β)
    {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ δ Tsum : ℝ}
    (hL : ∀ k, 0 < L k) (hLβ : 0 < Lβ) (hδ : 0 < δ) (hδ_sq : δ ≤ Real.sqrt d)
    (hTsum_ge : snakeC_Tsum hd hβ * δ ^ (-((d - 1 : ℕ) : ℝ)) * (L 0)⁻¹ ≤ Tsum) :
    (snakeParamClass d β L Lβ δ Tsum).Nonempty := by
  have hd0 : 0 < d := by omega
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ
  have hspec := Classical.choose_spec (exists_grid_tube_covering_pulseSum hd hβ_pos)
  let C_cov := snakeCovConst hd hβ
  obtain ⟨hm_pos, hT_ge, hT_pos, hT_sum, _⟩ :=
    snake_grid_count_time_le hd hβ (hL 0) hδ hδ_sq hTsum_ge
  let N := ⌈C_cov * δ⁻¹⌉₊
  let m := (N + 1) ^ (d - 1)
  let xInit := pulseCoveringGrid d N
  let T : Fin m → ℝ := fun j ↦
    if j = ⟨0, hm_pos⟩ then Tsum - ((m - 1 : ℕ) : ℝ) * (C_cov / L 0) else C_cov / L 0
  let f₀ : VF d := fun _ ↦ L 0 • basisVec ⟨0, hd0⟩
  have hf₀_mem : f₀ ∈ odeSmoothClass d β L Lβ := by
    refine const_mem_odeSmoothClass hβ_pos (fun j ↦ ?_) (fun k ↦ (hL k).le) hLβ.le
    by_cases hj : j = ⟨0, hd0⟩
    · subst hj; simp [basisVec_ofLp, abs_of_pos (hL 0)]
    · simp [basisVec_ofLp, hj, (hL 0).le]
  have hT_unit : 0 < C_cov / L 0 := div_pos (snakeCovConst_pos hd hβ) (hL 0)
  have hL0_unit : C_cov ≤ L 0 * (C_cov / L 0) := by
    rw [mul_div_cancel₀ _ (hL 0).ne']
  obtain ⟨_, _, hcov0⟩ := hspec.2 hLβ (hL 0) hT_unit hδ hL0_unit
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 (C_cov⁻¹ * min 1 ((L 0 / Lβ) ^ (1 / β))) :=
    ⟨le_rfl, mul_nonneg (inv_nonneg.mpr (snakeCovConst_pos hd hβ).le)
      (le_min zero_le_one (Real.rpow_nonneg (div_pos (hL 0) hLβ).le _))⟩
  have hcov_f0 : unitCube d ⊆ ⋃ j : Fin m, trajectoryTube (odeFlow f₀ (xInit j)) (T j) δ := by
    have h1 := (hcov0 h0_mem).1 0
    rw [show pulseField hd β Lβ 0 (L 0) 0 = f₀ from
      funext (pulseField_zero_radius hd hβ_pos Lβ (L 0) 0)] at h1
    exact h1.trans (Set.iUnion_mono fun j ↦ trajectoryTube_mono_time (hT_ge j))
  exact ⟨⟨m, f₀, xInit, T⟩, mem_snakeParamClass_iff.mpr
    ⟨hm_pos, hf₀_mem, hT_pos, hT_sum, tubeDist_le_ofReal_of_subset hδ hcov_f0⟩⟩

/-! ### 4. Multi-pulse master-theorem verification for the snake model -/

/-- Verification of all hypotheses of `MasterTheorem` (`master_pointwise_lower_bound`,
`master_sup_lower_bound`, `master_lp_lower_bound`) for the multi-pulse construction in
`snakeParamClass d β L Lβ δ Tsum` on `[ρMinus, ρPlus]` with
`ρMinus = max δ ((1 / 2) * Ccvrtm⁻¹ * L 0 * Tsum / n)` and `ρPlus = snakeRhoPlus hd hβ`. -/
theorem snake_pulse_master_hyps {d n : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 1 ≤ β) (hn : 0 < n)
    {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ Ccvrtm δ Tsum : ℝ} (hLβ : 0 < Lβ)
    (hL_ge : ∀ k, snakeC_rmax β * Lβ ≤ L k) (hδ : 0 < δ) (hδ_sq : δ ≤ Real.sqrt d)
    (hTsum_ge : snakeC_Tsum hd hβ * δ ^ (-((d - 1 : ℕ) : ℝ)) * (L 0)⁻¹ ≤ Tsum)
    {nObs : ∀ {m : ℕ}, (Fin m → ℝ) → Fin m → ℕ}
    {t : ∀ {m : ℕ}, (T : Fin m → ℝ) → (j : Fin m) → Fin (nObs T j) → ℝ}
    (hSched : HasSnakeSchedule n Tsum Ccvrtm nObs t) :
    let C_cov := snakeCovConst hd hβ
    let N := ⌈C_cov * δ⁻¹⌉₊
    let m := (N + 1) ^ (d - 1)
    let hm_pos : 0 < m := pow_pos (Nat.add_pos_right N zero_lt_one) (d - 1)
    let xInit := pulseCoveringGrid d N
    let T : Fin m → ℝ := fun j ↦
      if j = ⟨0, hm_pos⟩ then Tsum - ((m - 1 : ℕ) : ℝ) * (C_cov / L 0) else C_cov / L 0
    let f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun _ ↦ L 0 • basisVec ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩
    let θ₀ : TrajectoryFamily d := ⟨m, f₀, xInit, T⟩
    let θAlt : EuclideanSpace ℝ (Fin d) → ℝ → TrajectoryFamily d :=
      fun z r ↦ ⟨m, pulseField hd β Lβ r (L 0) z, xInit, T⟩
    let ρMinus : ℝ := max δ ((1 / 2 : ℝ) * Ccvrtm⁻¹ * L 0 * Tsum / (n : ℝ))
    let ρPlus : ℝ := snakeRhoPlus hd hβ
    let a_n : ℝ :=
      snakeK_a hd hβ * Ccvrtm * Lβ ^ 2 * (L 0)⁻¹ ^ 3 * Tsum⁻¹ * δ ^ (-((d - 1 : ℕ) : ℝ)) * (n : ℝ)
    0 < ρMinus ∧ 0 < ρPlus ∧ ρPlus ≤ 1 / 2 ∧ 0 < a_n ∧
    θ₀ ∈ snakeParamClass d β L Lβ δ Tsum ∧
    (∀ r ∈ Set.Icc ρMinus ρPlus, ∀ z, (Metric.ball z r ∩ unitCube d).Nonempty →
      θAlt z r ∈ snakeParamClass d β L Lβ δ Tsum) ∧
    (∀ r ∈ Set.Icc ρMinus ρPlus, ∀ z, (Metric.ball z r ∩ unitCube d).Nonempty →
      ∀ x ∈ unitCube d, (θAlt z r).f x =
        r ^ β • snakePulseRefVec hd β Lβ (r⁻¹ • (x - z)) + f₀ x) ∧
    (∀ r ∈ Set.Icc ρMinus ρPlus, ∀ z, (Metric.ball z r ∩ unitCube d).Nonempty →
      ∀ k : Fin n, snakeObs n nObs t θ₀ k ∉ Metric.ball z r →
        snakeObs n nObs t (θAlt z r) k = snakeObs n nObs t θ₀ k) ∧
    (∀ r ∈ Set.Icc ρMinus ρPlus,
      psiMaxOn (unitCube d) (snakeObs n nObs t) θ₀ θAlt r ^ 2 *
        chiCountOn (unitCube d) (snakeObs n nObs t) θ₀ r ≤
        ENNReal.ofReal (a_n * r ^ (2 * (β + 1) + (d : ℝ)))) ∧
    (∀ r ∈ Set.Icc ρMinus ρPlus, ∀ (J : ℕ) (z : Fin J → EuclideanSpace ℝ (Fin d)),
      (∀ j, Metric.ball (z j) r ⊆ unitCube d) → (Pairwise fun i j ↦ 2 * r ≤ ‖z i - z j‖) →
      ∃ θ ∈ snakeParamClass d β L Lβ δ Tsum,
        (∀ x ∈ unitCube d, θ.f x - θ₀.f x =
          ∑ j : Fin J, ((θAlt (z j) r).f x - θ₀.f x)) ∧
        (∀ k : Fin n, snakeObs n nObs t θ k - snakeObs n nObs t θ₀ k =
          ∑ j : Fin J, (snakeObs n nObs t (θAlt (z j) r) k - snakeObs n nObs t θ₀ k))) := by
  intro C_cov N m hm_pos xInit T f₀ θ₀ θAlt ρMinus ρPlus a_n
  have hd0 : 0 < d := by omega
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ
  have hCcvrtm : 0 < Ccvrtm := hSched.pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hL_pos : ∀ k, 0 < L k := fun k ↦ lt_of_lt_of_le (mul_pos (snakeC_rmax_pos β) hLβ) (hL_ge k)
  have hL0 : 0 < L 0 := hL_pos 0
  have hL_nn : ∀ k, 0 ≤ L k := fun k ↦ (hL_pos k).le
  have hLk_ne : ∀ k : Fin (strictFloorNat β + 1), k ≠ 0 → 0 ≤ L k := fun k _ ↦ hL_nn k
  have hTsum_pos : 0 < Tsum := lt_of_lt_of_le (by
    have := snakeC_Tsum_pos hd hβ; positivity) hTsum_ge
  have hρMinus_pos : 0 < ρMinus := lt_of_lt_of_le hδ (le_max_left _ _)
  have hρPlus_pos : 0 < ρPlus := snakeRhoPlus_pos hd hβ
  have hρPlus_half : ρPlus ≤ 1 / 2 := snakeRhoPlus_le_half hd hβ
  have ha_n_pos : 0 < a_n := by have := snakeK_a_pos hd hβ; dsimp [a_n]; positivity
  obtain ⟨_, hT_ge, hT_pos, hT_sum, hm_le⟩ :=
    snake_grid_count_time_le hd hβ hL0 hδ hδ_sq hTsum_ge
  have hspec := Classical.choose_spec (exists_grid_tube_covering_pulseSum hd hβ_pos)
  have hT_unit : 0 < C_cov / L 0 := div_pos (snakeCovConst_pos hd hβ) hL0
  have hL0_unit : C_cov ≤ L 0 * (C_cov / L 0) := by rw [mul_div_cancel₀ _ hL0.ne']
  obtain ⟨_, _, hcov0⟩ := hspec.2 hLβ hL0 hT_unit hδ hL0_unit
  have hLβ_le_L0 : 1 ≤ L 0 / Lβ :=
    (one_le_div hLβ).mpr (by nlinarith [snakeC_rmax_ge_six β, hL_ge 0])
  have hr_cov_bound : ∀ {r : ℝ}, r ∈ Set.Icc ρMinus ρPlus →
      r ≤ C_cov⁻¹ * min 1 ((L 0 / Lβ) ^ (1 / β)) := fun {r} hr ↦ by
    rw [min_eq_left (Real.one_le_rpow hLβ_le_L0 (one_div_nonneg.mpr hβ_pos.le)), mul_one]
    exact hr.2.trans (snakeRhoPlus_le_covInv hd hβ)
  have hr_ball_bound : ∀ {r : ℝ}, r ∈ Set.Icc ρMinus ρPlus →
      r ≤ pulseBallInvConst d β * (L 0 / Lβ) ^ (1 / β) := fun {r} hr ↦
    (hr.2.trans (snakeRhoPlus_le_ballInvConst hd hβ)).trans
      (le_mul_of_one_le_right (pulseBallInvConst_pos d β).le
        (Real.one_le_rpow hLβ_le_L0 (one_div_nonneg.mpr hβ_pos.le)))
  have hr_rmax_bound : ∀ {r : ℝ}, r ∈ Set.Icc ρMinus ρPlus →
      r ≤ rmaxScale β L Lβ 0 (fun _ ↦ snakeC_rmax β) := fun {r} hr ↦
    (hr.2.trans (hρPlus_half.trans (by norm_num : (1 / 2 : ℝ) ≤ 1))).trans
      (rmaxScale_ge_one_of_le hβ_pos hLβ hL_ge)
  have hf₀_mem : f₀ ∈ odeSmoothClass d β L Lβ := by
    refine const_mem_odeSmoothClass hβ_pos (fun j ↦ ?_) hL_nn hLβ.le
    by_cases hj : j = ⟨0, hd0⟩
    · subst hj; simp [basisVec_ofLp, abs_of_pos hL0]
    · simp [basisVec_ofLp, hj, hL0.le]
  have hθ₀_mem : θ₀ ∈ snakeParamClass d β L Lβ δ Tsum := by
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 (C_cov⁻¹ * min 1 ((L 0 / Lβ) ^ (1 / β))) :=
      ⟨le_rfl, mul_nonneg (inv_nonneg.mpr (snakeCovConst_pos hd hβ).le)
        (le_min zero_le_one (Real.rpow_nonneg (div_pos hL0 hLβ).le _))⟩
    have hcov_f0 : unitCube d ⊆ ⋃ j : Fin m, trajectoryTube (odeFlow f₀ (xInit j)) (T j) δ := by
      have h1 := (hcov0 h0_mem).1 0
      rw [show pulseField hd β Lβ 0 (L 0) 0 = f₀ from
        funext (pulseField_zero_radius hd hβ_pos Lβ (L 0) 0)] at h1
      exact h1.trans (Set.iUnion_mono fun j ↦ trajectoryTube_mono_time (hT_ge j))
    exact mem_snakeParamClass_iff.mpr
      ⟨hm_pos, hf₀_mem, hT_pos, hT_sum, tubeDist_le_ofReal_of_subset hδ hcov_f0⟩
  obtain ⟨hn_sum, ht_Icc, hcov_time⟩ := hSched.2 hm_pos hT_pos hT_sum
  have hx0_neg2 : ∀ j : Fin m, (xInit j).ofLp ⟨0, hd0⟩ = -2 := pulseCoveringGrid_ofLp_zero hd0 N
  have hnot_ball_of_nonempty : ∀ {r : ℝ}, r ∈ Set.Icc ρMinus ρPlus →
      ∀ {z : Euc d}, (Metric.ball z r ∩ unitCube d).Nonempty →
      ∀ j : Fin m, xInit j ∉ Metric.ball z r := fun {r} hr {z} ⟨y, hy_b, hy_c⟩ j hj_in ↦ by
    have hr_half : r ≤ 1 / 2 := hr.2.trans hρPlus_half
    have h1 := (abs_coordProj_le ⟨0, hd0⟩ (y - z)).trans_lt
      (by simpa [Metric.mem_ball, dist_eq_norm] using hy_b)
    have h2 := (abs_coordProj_le ⟨0, hd0⟩ (xInit j - z)).trans_lt
      (by simpa [Metric.mem_ball, dist_eq_norm] using hj_in)
    rw [coordProj_apply, PiLp.sub_apply, abs_lt] at h1 h2
    rw [hx0_neg2 j] at h2
    linarith [(mem_unitCube_iff.mp hy_c ⟨0, hd0⟩).1, h1.1, h1.2, h2.1, h2.2, hr_half]
  refine ⟨hρMinus_pos, hρPlus_pos, hρPlus_half, ha_n_pos, hθ₀_mem, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr z _
    have hr_pos : 0 < r := hρMinus_pos.trans_le hr.1
    have hf_mem : pulseField hd β Lβ r (L 0) z ∈ odeSmoothClass d β L Lβ := by
      rw [← pulseSumField_fin_one hd β Lβ r (L 0) (fun _ : Fin 1 ↦ z)]
      exact pulseSumField_mem_odeSmoothClass hd hβ_pos hL0 hLk_ne hLβ hr_pos.le
        (by rw [abs_of_pos hL0]) (fun i j h ↦ absurd (Subsingleton.elim i j) h)
        (hr_rmax_bound hr)
    have hcov_f := ((hcov0 ⟨hr_pos.le, hr_cov_bound hr⟩).1 z).trans
      (Set.iUnion_mono fun j ↦ trajectoryTube_mono_time (hT_ge j))
    exact mem_snakeParamClass_iff.mpr
      ⟨hm_pos, hf_mem, hT_pos, hT_sum, tubeDist_le_ofReal_of_subset hδ hcov_f⟩
  · intro r hr z _ x _
    simp only [θAlt, pulseField_apply, snakePulseRefVec_def, f₀]
    congr 1; rw [smul_smul]; congr 1; ring
  · intro r hr z hz_ne k hk_not
    have hr_pos : 0 < r := hρMinus_pos.trans_le hr.1
    rw [snakeObs_apply_of_sum_eq (θ := θ₀) hn_sum k] at hk_not
    rw [snakeObs_apply_of_sum_eq (θ := θAlt z r) hn_sum k,
      snakeObs_apply_of_sum_eq (θ := θ₀) hn_sum k]
    let p := obsIndexEquiv (nObs T) (Fin.cast hn_sum.symm k)
    change odeFlow (pulseField hd β Lβ r (L 0) z) (xInit p.1) (t T p.1 p.2) =
      odeFlow f₀ (xInit p.1) (t T p.1 p.2)
    have hlin : odeFlow f₀ (xInit p.1) (t T p.1 p.2) =
        xInit p.1 + (t T p.1 p.2) • (L 0 • basisVec ⟨0, hd0⟩) := by
      dsimp [f₀]; rw [odeFlow_const]
    rw [hlin]
    exact odeFlow_pulse_eq_linear_of_notMem_ball hd β Lβ hr_pos hL0
      (hnot_ball_of_nonempty hr hz_ne p.1) (by rwa [← hlin])
  · intro r hr
    have hr_pos : 0 < r := hρMinus_pos.trans_le hr.1
    have hpsi : psiMaxOn (unitCube d) (snakeObs n nObs t) θ₀ θAlt r ≤
        ENNReal.ofReal (2 * pulseProtoBound d β * Lβ * (L 0)⁻¹ * r ^ (β + 1)) := by
      refine psiMaxOn_le_of_forall fun z _ k ↦ ?_
      rw [snakeObs_apply_of_sum_eq (θ := θAlt z r) hn_sum k,
        snakeObs_apply_of_sum_eq (θ := θ₀) hn_sum k]
      let p := obsIndexEquiv (nObs T) (Fin.cast hn_sum.symm k)
      let τ := t T p.1 p.2
      change ‖odeFlow (pulseField hd β Lβ r (L 0) z) (xInit p.1) τ -
        odeFlow f₀ (xInit p.1) τ‖ ≤ _
      have hdiff_eq : odeFlow (pulseField hd β Lβ r (L 0) z) (xInit p.1) τ -
          odeFlow f₀ (xInit p.1) τ =
          (∫ s in (0 : ℝ)..τ, Lβ * r ^ β * pulseProto d β
            (r⁻¹ • (odeFlow (pulseField hd β Lβ r (L 0) z) (xInit p.1) s - z))) •
            basisVec ⟨1, hd⟩ := by
        ext i; by_cases hi0 : i = ⟨0, hd0⟩
        · subst hi0
          have hne : (⟨0, hd0⟩ : Fin d) ≠ ⟨1, hd⟩ := fun h ↦ by cases Fin.mk.inj h
          simp only [f₀, odeFlow_const, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
            odeFlow_pulseField_ofLp_zero, basisVec_ofLp, ↓reduceIte, hne, smul_eq_mul, mul_one,
            mul_zero]
          ring
        · by_cases hi1 : i = ⟨1, hd⟩
          · subst hi1
            have hne : (⟨1, hd⟩ : Fin d) ≠ ⟨0, hd0⟩ := fun h ↦ by cases Fin.mk.inj h
            simp only [f₀, odeFlow_const, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
              odeFlow_pulseField_ofLp_one, basisVec_ofLp, ↓reduceIte, hne, smul_eq_mul, mul_one,
              mul_zero, add_zero, add_sub_cancel_left]
          · have hi2 : 2 ≤ i.1 := by
              by_contra hlt; exact (by omega : i.1 = 0 ∨ i.1 = 1).elim
                (fun h ↦ hi0 (Fin.ext h)) (fun h ↦ hi1 (Fin.ext h))
            simp only [f₀, odeFlow_const, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
              odeFlow_pulseField_ofLp_ge_two hd β Lβ r (L 0) z (xInit p.1) τ hi2,
              basisVec_ofLp, hi0, hi1, ↓reduceIte, smul_zero, add_zero, sub_self]
      rw [hdiff_eq, norm_smul, norm_basisVec, mul_one, Real.norm_eq_abs,
        intervalIntegral.integral_const_mul, abs_mul,
        abs_of_pos (mul_pos hLβ (Real.rpow_pos_of_pos hr_pos β))]
      calc Lβ * r ^ β * |∫ s in (0 : ℝ)..τ,
              pulseProto d β (r⁻¹ • (odeFlow (pulseField hd β Lβ r (L 0) z) (xInit p.1) s - z))|
          ≤ Lβ * r ^ β * (pulseProtoBound d β * (2 * r / L 0)) :=
            mul_le_mul_of_nonneg_left
              (abs_integral_pulseProto_trajectory_le hd β Lβ hr_pos hL0 z (xInit p.1) τ)
              (by positivity)
        _ = 2 * pulseProtoBound d β * Lβ * (L 0)⁻¹ * r ^ (β + 1) := by
            rw [Real.rpow_add hr_pos, Real.rpow_one, div_eq_mul_inv]; ring
    have hchi : chiCountOn (unitCube d) (snakeObs n nObs t) θ₀ r ≤
        ENNReal.ofReal ((4 * (4 * (C_cov + Real.sqrt d) / 5 + 2) ^ (d - 1)) *
          Ccvrtm * (L 0)⁻¹ * Tsum⁻¹ * δ ^ (-((d - 1 : ℕ) : ℝ)) * (n : ℝ) * r ^ d) := by
      refine chiCountOn_le_of_ball_two_mul fun y _ ↦ ?_
      have hdel_basis : deleteCoordProj ⟨0, hd0⟩ (basisVec ⟨0, hd0⟩) = 0 := by
        ext i; rw [deleteCoordProj_ofLp, PiLp.zero_apply, basisVec_ofLp, ite_eq_right_iff]
        intro heq; have hval := congrArg Fin.val heq; simp only [Fin.val_cast] at hval
        exact False.elim ((Fin.succAbove_ne _ i) (Fin.ext hval))
      let J_ball := Finset.univ.filter fun j : Fin m ↦
        ‖deleteCoordProj ⟨0, hd0⟩ (xInit j - y)‖ < 2 * r
      let a_t : Fin m → ℝ := fun j ↦ (y.ofLp ⟨0, hd0⟩ - (xInit j).ofLp ⟨0, hd0⟩ - 2 * r) / L 0
      let b_t : Fin m → ℝ := fun j ↦ (y.ofLp ⟨0, hd0⟩ - (xInit j).ofLp ⟨0, hd0⟩ + 2 * r) / L 0
      let S_sig := J_ball.sigma fun j ↦
        Finset.univ.filter fun i : Fin (nObs T j) ↦ t T j i ∈ Set.Icc (a_t j) (b_t j)
      have hcard_le : (Finset.univ.filter fun k : Fin n ↦
          dist (snakeObs n nObs t θ₀ k) y < 2 * r).card ≤ S_sig.card := by
        refine Finset.card_le_card_of_injOn
          (fun k ↦ obsIndexEquiv (nObs T) (Fin.cast hn_sum.symm k)) (fun k hk ↦ ?_)
          (fun _ _ _ _ h ↦ Fin.cast_injective _ ((obsIndexEquiv (nObs T)).injective h))
        have hdist : ‖snakeObs n nObs t θ₀ k - y‖ < 2 * r := by
          simpa [dist_eq_norm] using (Finset.mem_filter.mp hk).2
        rw [snakeObs_apply_of_sum_eq (θ := θ₀) hn_sum k] at hdist
        let p := obsIndexEquiv (nObs T) (Fin.cast hn_sum.symm k)
        change ‖odeFlow f₀ (xInit p.1) (t T p.1 p.2) - y‖ < 2 * r at hdist
        have hlin : odeFlow f₀ (xInit p.1) (t T p.1 p.2) - y =
            (xInit p.1 - y) + (t T p.1 p.2 * L 0) • basisVec ⟨0, hd0⟩ := by
          dsimp [f₀]; rw [odeFlow_const, smul_smul]; abel
        have hp_del : ‖deleteCoordProj ⟨0, hd0⟩ (xInit p.1 - y)‖ < 2 * r := by
          have hdel_eq : deleteCoordProj ⟨0, hd0⟩ (xInit p.1 - y) =
              deleteCoordProj ⟨0, hd0⟩ (odeFlow f₀ (xInit p.1) (t T p.1 p.2) - y) := by
            rw [hlin, deleteCoordProj_add, deleteCoordProj_smul, hdel_basis, smul_zero, add_zero]
          rw [hdel_eq]; exact (norm_deleteCoordProj_le ⟨0, hd0⟩ _).trans_lt hdist
        have hp_coord : |((xInit p.1).ofLp ⟨0, hd0⟩ + t T p.1 p.2 * L 0) - y.ofLp ⟨0, hd0⟩| <
            2 * r := by
          have h1 := (abs_coordProj_le ⟨0, hd0⟩
            (odeFlow f₀ (xInit p.1) (t T p.1 p.2) - y)).trans_lt hdist
          rw [coordProj_apply, hlin] at h1
          simp only [basisVec_ofLp, ↓reduceIte, smul_eq_mul, mul_one, PiLp.add_apply,
            PiLp.sub_apply, PiLp.smul_apply] at h1
          rwa [sub_add_eq_add_sub] at h1
        rw [abs_lt] at hp_coord
        refine Finset.mem_coe.mpr (Finset.mem_sigma.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_del⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩)
        exact ⟨(div_le_iff₀ hL0).mpr (by linarith [hp_coord.1]),
          (le_div_iff₀ hL0).mpr (by linarith [hp_coord.2])⟩
      have htime_bound : ∀ j : Fin m,
          ((Finset.univ.filter fun i : Fin (nObs T j) ↦
            t T j i ∈ Set.Icc (a_t j) (b_t j)).card : ℝ) ≤
            4 * Ccvrtm * (L 0)⁻¹ * Tsum⁻¹ * (n : ℝ) * r := fun j ↦ by
        have hcov_j := hcov_time.card_filter_mem_Icc_le (hT_pos j)
          (Finset.sum_nonneg fun k _ ↦ (hT_pos k).le) (ht_Icc j) (a_t j) (b_t j)
        have hrhs_eq : Ccvrtm * (b_t j - a_t j) * ((∑ k : Fin m, nObs T k : ℕ) : ℝ) /
            (∑ k : Fin m, T k) = 4 * Ccvrtm * (L 0)⁻¹ * Tsum⁻¹ * (n : ℝ) * r := by
          rw [hn_sum, hT_sum]
          have hdiff : b_t j - a_t j = 4 * r / L 0 := by dsimp [a_t, b_t]; ring
          rw [hdiff, div_eq_mul_inv, div_eq_mul_inv]; ring
        have h1_le : 1 ≤ 4 * Ccvrtm * (L 0)⁻¹ * Tsum⁻¹ * (n : ℝ) * r := by
          have hr_lo : (1 / 2 : ℝ) * Ccvrtm⁻¹ * L 0 * Tsum / (n : ℝ) ≤ r :=
            (le_max_right _ _).trans hr.1
          have hmul := mul_le_mul_of_nonneg_left hr_lo
            (by positivity : 0 ≤ 4 * Ccvrtm * (L 0)⁻¹ * Tsum⁻¹ * (n : ℝ))
          have hlhs : 4 * Ccvrtm * (L 0)⁻¹ * Tsum⁻¹ * (n : ℝ) *
              ((1 / 2 : ℝ) * Ccvrtm⁻¹ * L 0 * Tsum / (n : ℝ)) = 2 := by
            field_simp [hCcvrtm.ne', hL0.ne', hTsum_pos.ne', hn_pos.ne']; norm_num
          linarith
        exact hcov_j.trans (by rw [hrhs_eq, max_eq_right h1_le])
      have hJ_card : (J_ball.card : ℝ) ≤
          (4 * (C_cov + Real.sqrt d) / 5 + 2) ^ (d - 1) * r ^ (d - 1) *
            δ ^ (-((d - 1 : ℕ) : ℝ)) := by
        have h1 := card_pulseCoveringGrid_proj_ball_le hd N y (by positivity : 0 < 2 * r)
        have hδ_r : δ ≤ r := (le_max_left _ _).trans hr.1
        have h1_sq : 1 ≤ Real.sqrt d * δ⁻¹ := by
          rw [← div_eq_mul_inv]; exact (one_le_div hδ).mpr hδ_sq
        have h1_r : 1 ≤ r * δ⁻¹ := by
          rw [← div_eq_mul_inv]; exact (one_le_div hδ).mpr hδ_r
        have hN_le : (N : ℝ) ≤ (C_cov + Real.sqrt d) * δ⁻¹ := by
          have hC_cov_pos : 0 < C_cov := snakeCovConst_pos hd hβ
          have hceil := (Nat.ceil_lt_add_one (by positivity : 0 ≤ C_cov * δ⁻¹)).le
          nlinarith
        have hbase : 2 * (2 * r) * (N : ℝ) / 5 + 2 ≤
            (4 * (C_cov + Real.sqrt d) / 5 + 2) * (r * δ⁻¹) := by
          have hmul := mul_le_mul_of_nonneg_left hN_le (by positivity : 0 ≤ 4 * r / 5)
          linarith [show 2 * (2 * r) * (N : ℝ) / 5 = (4 * r / 5) * (N : ℝ) by ring,
            show (4 * r / 5) * ((C_cov + Real.sqrt d) * δ⁻¹) + 2 * (r * δ⁻¹) =
              (4 * (C_cov + Real.sqrt d) / 5 + 2) * (r * δ⁻¹) by ring]
        calc (J_ball.card : ℝ) ≤ (2 * (2 * r) * (N : ℝ) / 5 + 2) ^ (d - 1) := h1
          _ ≤ ((4 * (C_cov + Real.sqrt d) / 5 + 2) * (r * δ⁻¹)) ^ (d - 1) :=
              pow_le_pow_left₀ (by positivity) hbase (d - 1)
          _ = (4 * (C_cov + Real.sqrt d) / 5 + 2) ^ (d - 1) * r ^ (d - 1) *
                δ ^ (-((d - 1 : ℕ) : ℝ)) := by
              rw [mul_pow, mul_pow, inv_pow, ← Real.rpow_natCast δ (d - 1), ← Real.rpow_neg hδ.le]
              ring
      have hS_sig : (S_sig.card : ℝ) ≤
          (J_ball.card : ℝ) * (4 * Ccvrtm * (L 0)⁻¹ * Tsum⁻¹ * (n : ℝ) * r) := by
        rw [Finset.card_sigma, Nat.cast_sum]
        exact (Finset.sum_le_sum fun j _ ↦ htime_bound j).trans_eq (by simp)
      have hr_pow : r ^ (d - 1) * r = r ^ d := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
      calc ((Finset.univ.filter fun k : Fin n ↦
              dist (snakeObs n nObs t θ₀ k) y < 2 * r).card : ℝ)
          ≤ (S_sig.card : ℝ) := by exact_mod_cast hcard_le
        _ ≤ (J_ball.card : ℝ) * (4 * Ccvrtm * (L 0)⁻¹ * Tsum⁻¹ * (n : ℝ) * r) := hS_sig
        _ ≤ ((4 * (C_cov + Real.sqrt d) / 5 + 2) ^ (d - 1) * r ^ (d - 1) *
              δ ^ (-((d - 1 : ℕ) : ℝ))) *
              (4 * Ccvrtm * (L 0)⁻¹ * Tsum⁻¹ * (n : ℝ) * r) :=
            mul_le_mul_of_nonneg_right hJ_card (by positivity)
        _ = (4 * (4 * (C_cov + Real.sqrt d) / 5 + 2) ^ (d - 1)) *
              Ccvrtm * (L 0)⁻¹ * Tsum⁻¹ * δ ^ (-((d - 1 : ℕ) : ℝ)) * (n : ℝ) *
                (r ^ (d - 1) * r) := by
            ring
        _ = (4 * (4 * (C_cov + Real.sqrt d) / 5 + 2) ^ (d - 1)) *
              Ccvrtm * (L 0)⁻¹ * Tsum⁻¹ * δ ^ (-((d - 1 : ℕ) : ℝ)) * (n : ℝ) * r ^ d := by
            rw [hr_pow]
    refine (mul_le_mul (pow_le_pow_left' hpsi 2) hchi bot_le bot_le).trans_eq ?_
    have hpb_nn : 0 ≤ 2 * pulseProtoBound d β * Lβ * (L 0)⁻¹ * r ^ (β + 1) := by
      have := (pulseProtoBound_pos d β).le; positivity
    rw [← ENNReal.ofReal_pow hpb_nn, ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    have hr_comb : (r ^ (β + 1)) ^ 2 * r ^ d = r ^ (2 * (β + 1) + (d : ℝ)) := by
      rw [← Real.rpow_natCast (r ^ (β + 1)) 2, ← Real.rpow_mul hr_pos.le, ← Real.rpow_natCast r d,
        ← Real.rpow_add hr_pos]
      congr 1; push_cast; ring
    dsimp [a_n, snakeK_a]
    linear_combination ((2 * pulseProtoBound d β) ^ 2 *
      (4 * (4 * (C_cov + Real.sqrt d) / 5 + 2) ^ (d - 1)) *
      Ccvrtm * Lβ ^ 2 * (L 0)⁻¹ ^ 3 * Tsum⁻¹ * δ ^ (-((d - 1 : ℕ) : ℝ)) * (n : ℝ)) * hr_comb
  · intro r hr J z hz_sub hz_sep
    have hr_pos : 0 < r := hρMinus_pos.trans_le hr.1
    have hz_sep_dist : Pairwise fun i j ↦ 2 * r ≤ dist (z i) (z j) := fun i j hij ↦ by
      simpa [dist_eq_norm] using hz_sep hij
    let θ : TrajectoryFamily d := ⟨m, pulseSumField hd β Lβ r (L 0) z, xInit, T⟩
    have hf_mem : θ.f ∈ odeSmoothClass d β L Lβ :=
      pulseSumField_mem_odeSmoothClass hd hβ_pos hL0 hLk_ne hLβ hr_pos.le
        (by rw [abs_of_pos hL0]) hz_sep_dist (hr_rmax_bound hr)
    have hcov_f := ((hcov0 ⟨hr_pos.le, hr_cov_bound hr⟩).2 J z hz_sub hz_sep).trans
      (Set.iUnion_mono fun j ↦ trajectoryTube_mono_time (hT_ge j))
    refine ⟨θ, mem_snakeParamClass_iff.mpr
      ⟨hm_pos, hf_mem, hT_pos, hT_sum, tubeDist_le_ofReal_of_subset hδ hcov_f⟩,
      fun x _ ↦ ?_, fun k ↦ ?_⟩
    · simp only [θ, θAlt, θ₀, pulseSumField_apply, pulseField_apply, f₀, add_sub_cancel_right]
      rw [Finset.sum_smul]
    · rw [snakeObs_apply_of_sum_eq (θ := θ) hn_sum k]
      let p := obsIndexEquiv (nObs T) (Fin.cast hn_sum.symm k)
      let τ := t T p.1 p.2
      have hlin_f₀ : odeFlow f₀ (xInit p.1) τ = xInit p.1 + τ • (L 0 • basisVec ⟨0, hd0⟩) := by
        dsimp [f₀]; rw [odeFlow_const]
      have hx_not : ∀ j : Fin J, xInit p.1 ∉ Metric.ball (z j) r := fun j hj_in ↦ by
        have hj0 := (mem_unitCube_iff.mp (hz_sub j hj_in) ⟨0, hd0⟩).1
        linarith [hj0, hx0_neg2 p.1]
      have hobs₀ : snakeObs n nObs t θ₀ k = xInit p.1 + τ • (L 0 • basisVec ⟨0, hd0⟩) := by
        rw [snakeObs_apply_of_sum_eq (θ := θ₀) hn_sum k]; exact hlin_f₀
      rw [hobs₀]
      change odeFlow (pulseSumField hd β Lβ r (L 0) z) (xInit p.1) τ -
          (xInit p.1 + τ • (L 0 • basisVec ⟨0, hd0⟩)) =
        ∑ j : Fin J, (snakeObs n nObs t (θAlt (z j) r) k -
          (xInit p.1 + τ • (L 0 • basisVec ⟨0, hd0⟩)))
      rw [odeFlow_pulseSum_sub_eq_sum hd hβ_pos hLβ hr_pos hL0 hz_sep_dist hx_not
        (hr_ball_bound hr) τ]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [snakeObs_apply_of_sum_eq (θ := θAlt (z j) r) hn_sum k]

end

end Papers.arxiv_2407_14993

end
