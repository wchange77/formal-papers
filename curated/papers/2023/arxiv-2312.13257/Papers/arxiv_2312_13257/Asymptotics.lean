module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre C. Bellec, Takuya Koriyama, "Error
   estimation and adaptive tuning for unregularized robust M-estimator", arXiv:2312.13257,
   https://arxiv.org/abs/2312.13257. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Convergence in Probability and Stochastic Order (`o_P`, `O_P`)

Defines convergence in probability (`TendstoInProbability`), little-`o_P` (`IsLittleOP`), and
stochastic Big-`O_P` (`IsBigOP`) on sequences of probability/measure spaces, together with uniform
tail-bound upgrades (`isBigOP_forall_ge_one`), Markov moment bridges, and algebraic closure laws.

## Main declarations

- `Papers.arxiv_2312_13257.TendstoInProbability` (`main.tex:500-501`).
- `Papers.arxiv_2312_13257.IsLittleOP` (`main.tex:502`).
- `Papers.arxiv_2312_13257.IsBigOP`, `Papers.arxiv_2312_13257.isBigOP_forall_ge_one`
  (`main.tex:503-505`).

## Source correspondence

`main.tex` (`arXiv:2312.13257`): lines 500–506.

## Formalization notes

None in this module.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2312_13257

section Asymptotics

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}

/-- Convergence in probability `X_n - L_n →^p 0` (`main.tex:500-502`). -/
def TendstoInProbability (μ : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → ℝ) (L : ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ ↦ (μ n).real {ω | δ < |X n ω - L n|}) atTop (𝓝 0)

theorem tendstoInProbability_def (μ : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → ℝ) (L : ℕ → ℝ) :
    TendstoInProbability μ X L ↔
      ∀ δ : ℝ, 0 < δ →
        Tendsto (fun n : ℕ ↦ (μ n).real {ω | δ < |X n ω - L n|}) atTop (𝓝 0) :=
  Iff.rfl

/-- Little-`o_P` rate `X_n = o_P(r_n)` (`main.tex:502`). -/
def IsLittleOP (μ : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → ℝ) (r : ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ ↦ (μ n).real {ω | δ * |r n| < |X n ω|}) atTop (𝓝 0)

theorem isLittleOP_def (μ : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → ℝ) (r : ℕ → ℝ) :
    IsLittleOP μ X r ↔
      ∀ δ : ℝ, 0 < δ →
        Tendsto (fun n : ℕ ↦ (μ n).real {ω | δ * |r n| < |X n ω|}) atTop (𝓝 0) :=
  Iff.rfl

/-- `X = o_P(1)` agrees with `TendstoInProbability μ X 0`. -/
theorem isLittleOP_one_iff_tendstoInProbability (μ : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → ℝ) :
    IsLittleOP μ X (fun _ ↦ 1) ↔ TendstoInProbability μ X (fun _ ↦ 0) := by
  simp [IsLittleOP, TendstoInProbability]

/-- Asymptotic stochastic Big-`O`: `∀ ε > 0, ∃ M > 0, ∀ᶠ n, P(|X_n| > M |r_n|) ≤ ε`. -/
def IsBigOP (μ : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → ℝ) (r : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, (μ n).real {ω | M * |r n| < |X n ω|} ≤ ε

theorem isBigOP_def (μ : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → ℝ) (r : ℕ → ℝ) :
    IsBigOP μ X r ↔
      ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
        ∀ᶠ n in atTop, (μ n).real {ω | M * |r n| < |X n ω|} ≤ ε :=
  Iff.rfl

/-- Upgrading `IsBigOP` to a uniform-over-`n ≥ 1` tail bound (`main.tex:503-505`) on finite
measure spaces with measurable `X n` and `r n ≠ 0` for `n ≥ 1`. -/
theorem isBigOP_forall_ge_one [∀ n, IsFiniteMeasure (μ n)] {X : ∀ n, Ω n → ℝ}
    (hX : ∀ n, AEMeasurable (X n) (μ n)) {r : ℕ → ℝ} (hr : ∀ n ≥ 1, r n ≠ 0)
    (h : IsBigOP μ X r) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ n ≥ 1, (μ n).real {ω | K * |r n| < |X n ω|} ≤ ε := by
  obtain ⟨M₀, hM₀, hev⟩ := h ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  let N₁ := max N₀ 1
  have hsingle : ∀ n : ℕ, 1 ≤ n → ∃ M : ℝ, 0 < M ∧
      (μ n).real {ω | M * |r n| < |X n ω|} ≤ ε := fun n hn ↦ by
    let Y := (hX n).mk (X n)
    have hY_meas : Measurable Y := (hX n).measurable_mk
    have hXY : X n =ᵐ[μ n] Y := (hX n).ae_eq_mk
    let S : ℕ → Set (Ω n) := fun k ↦ {ω | (k : ℝ) * |r n| < |Y ω|}
    have hanti : Antitone S := fun a b hab ω hω ↦ by
      simp only [S, mem_ofPred_eq] at hω ⊢
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) hω
      exact_mod_cast hab
    have hmeas : ∀ k, NullMeasurableSet (S k) (μ n) := fun k ↦
      (measurableSet_lt measurable_const hY_meas.norm).nullMeasurableSet
    have hinter : (⋂ k : ℕ, S k) = ∅ := by
      ext ω; simp only [mem_iInter, mem_empty_iff_false, iff_false]; push Not
      obtain ⟨k, hk⟩ := exists_nat_gt (|Y ω| / |r n|)
      refine ⟨k, ?_⟩
      have hrn : 0 < |r n| := abs_pos.mpr (hr n hn)
      simp only [S, mem_ofPred_eq, not_lt]
      exact ((div_lt_iff₀ hrn).mp hk).le
    have ht0 : Tendsto (fun k : ℕ ↦ (μ n).real (S k)) atTop (𝓝 0) := by
      have hm := tendsto_measure_iInter_atTop hmeas hanti ⟨0, measure_ne_top (μ n) _⟩
      rw [hinter, measure_empty] at hm
      have hcomp : Tendsto (fun k : ℕ ↦ ((μ n) (S k)).toReal) atTop (𝓝 (0 : ℝ≥0∞).toReal) :=
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hm
      simpa [Measure.real, ENNReal.toReal_zero] using hcomp
    obtain ⟨k, hk⟩ := (ht0.eventually (Iic_mem_nhds hε)).exists
    refine ⟨(k : ℝ) + 1, by positivity, ?_⟩
    have hcongr : μ n {ω | ((k : ℝ) + 1) * |r n| < |X n ω|} ≤ μ n (S k) := by
      have hae : {ω | ((k : ℝ) + 1) * |r n| < |X n ω|} =ᵐ[μ n]
          ({ω | ((k : ℝ) + 1) * |r n| < |Y ω|} : Set (Ω n)) :=
        hXY.mono fun ω hω ↦ by simp [hω]
      rw [measure_congr hae]
      exact measure_mono fun ω hω ↦ by
        simp only [S, mem_ofPred_eq] at hω ⊢
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
          (by linarith : (k : ℝ) ≤ (k : ℝ) + 1) (abs_nonneg _)) hω
    exact (ENNReal.toReal_mono (measure_ne_top (μ n) _) hcongr).trans hk
  have hsingle' : ∀ n : Fin N₁, ∃ M : ℝ, 0 < M ∧
      (1 ≤ (n : ℕ) → (μ n).real {ω | M * |r n| < |X n ω|} ≤ ε) := fun n ↦ by
    by_cases hn1 : 1 ≤ (n : ℕ)
    · obtain ⟨M, hM, htail⟩ := hsingle n hn1
      exact ⟨M, hM, fun _ ↦ htail⟩
    · exact ⟨1, one_pos, fun h ↦ absurd h hn1⟩
  choose M_fn hM_pos hM_tail using hsingle'
  let M_pos : Fin N₁ → ℝ := fun n ↦ if 1 ≤ (n : ℕ) then M_fn n else 1
  have hN₁ : 0 < N₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let K := max M₀ (Finset.univ.sup' ⟨⟨0, hN₁⟩, Finset.mem_univ _⟩ M_pos)
  have hK0 : 0 < K := lt_of_lt_of_le hM₀ (le_max_left _ _)
  refine ⟨K, hK0, fun n hn ↦ ?_⟩
  by_cases hnN : n < N₁
  · have hle : M_fn ⟨n, hnN⟩ ≤ K := by
      have hsup := Finset.le_sup' M_pos (Finset.mem_univ ⟨n, hnN⟩)
      simp only [M_pos, hn, ↓reduceIte] at hsup
      exact hsup.trans (le_max_right _ _)
    refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)).trans (hM_tail ⟨n, hnN⟩ hn)
    simp only [mem_ofPred_eq] at hω ⊢
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle (abs_nonneg _)) hω
  · push Not at hnN
    have hnN₀ : N₀ ≤ n := (le_max_left N₀ 1).trans hnN
    refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)).trans (hN₀ n hnN₀)
    simp only [mem_ofPred_eq] at hω ⊢
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)) hω

/-- Eventual second-moment Markov bound implies `IsBigOP`. -/
theorem isBigOP_of_eventually_second_moment_le [∀ n, IsFiniteMeasure (μ n)]
    {X : ∀ n, Ω n → ℝ} {r : ℕ → ℝ} {C : ℝ}
    (h_int : ∀ᶠ n in atTop, Integrable (fun ω ↦ (X n ω) ^ 2) (μ n))
    (h_bound : ∀ᶠ n in atTop, ∫ ω, (X n ω) ^ 2 ∂(μ n) ≤ C * (r n) ^ 2) :
    IsBigOP μ X r := fun ε hε ↦ by
  let C₀ : ℝ := max C 0
  let M : ℝ := Real.sqrt (C₀ / ε) + 1
  refine ⟨M, by positivity, ?_⟩
  filter_upwards [h_int, h_bound] with n hn_int hn_bd
  rcases eq_or_ne (r n) 0 with hr0 | hr_ne
  · have hae := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
        hn_int).mp (le_antisymm (by simpa [hr0] using hn_bd)
          (integral_nonneg fun _ ↦ sq_nonneg _))
    have hnull : (μ n) {ω | M * |r n| < |X n ω|} = 0 :=
      measure_mono_null (fun ω hω ↦ pow_ne_zero 2 <| abs_pos.mp <| by
        simpa [hr0] using (show M * |r n| < |X n ω| from hω)) (ae_iff.mp hae)
    simp [Measure.real, hnull, hε.le]
  · set c : ℝ := (M * |r n|) ^ 2
    have hc : 0 < c := by positivity
    have hfin : (μ n) {ω | c ≤ (X n ω) ^ 2} ≠ ∞ := measure_ne_top _ _
    have hsub : {ω | M * |r n| < |X n ω|} ⊆ {ω | c ≤ (X n ω) ^ 2} := fun ω hω ↦ by
      simpa [c, sq_abs] using pow_le_pow_left₀ (by positivity)
        (le_of_lt (show M * |r n| < |X n ω| from hω)) 2
    have h1 : c * (μ n).real {ω | M * |r n| < |X n ω|} ≤ C₀ * (r n) ^ 2 :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hsub hfin) hc.le).trans
        ((mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
          hn_int c).trans (hn_bd.trans (by gcongr; exact le_max_left C 0)))
    have hM2 : C₀ ≤ M ^ 2 * ε := (div_le_iff₀ hε).mp <|
      (Real.sq_sqrt (div_nonneg (le_max_right C 0) hε.le)).symm.le.trans
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_right zero_le_one) 2)
    have hC₀_le : C₀ * (r n) ^ 2 ≤ ε * c :=
      (mul_le_mul_of_nonneg_right hM2 (sq_nonneg _)).trans_eq (by simp [c, mul_pow, sq_abs]; ring)
    exact le_of_mul_le_mul_left (by linarith) hc

/-- Eventual `L¹` Markov bound implies `IsBigOP`. -/
theorem isBigOP_of_eventually_first_moment_le [∀ n, IsFiniteMeasure (μ n)]
    {X : ∀ n, Ω n → ℝ} {r : ℕ → ℝ} {C : ℝ}
    (h_int : ∀ᶠ n in atTop, Integrable (X n) (μ n))
    (h_bound : ∀ᶠ n in atTop, ∫ ω, |X n ω| ∂(μ n) ≤ C * |r n|) :
    IsBigOP μ X r := fun ε hε ↦ by
  let C₀ : ℝ := max C 0
  let M : ℝ := C₀ / ε + 1
  refine ⟨M, by positivity, ?_⟩
  filter_upwards [h_int, h_bound] with n hn_int hn_bd
  rcases eq_or_ne (r n) 0 with hr0 | hr_ne
  · have hae := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _)
        hn_int.abs).mp (le_antisymm (by simpa [hr0] using hn_bd)
          (integral_nonneg fun _ ↦ abs_nonneg _))
    have hnull : (μ n) {ω | M * |r n| < |X n ω|} = 0 :=
      measure_mono_null (fun ω hω ↦ abs_pos.mp <| by
        simpa [hr0] using (show M * |r n| < |X n ω| from hω)) (ae_iff.mp hae)
    simp [Measure.real, hnull, hε.le]
  · set c : ℝ := M * |r n|
    have hc : 0 < c := by positivity
    have hfin : (μ n) {ω | c ≤ |X n ω|} ≠ ∞ := measure_ne_top _ _
    have hsub : {ω | M * |r n| < |X n ω|} ⊆ {ω | c ≤ |X n ω|} := fun ω hω ↦
      le_of_lt (show c < |X n ω| from hω)
    have h1 : c * (μ n).real {ω | M * |r n| < |X n ω|} ≤ C₀ * |r n| :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hsub hfin) hc.le).trans
        ((mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
          hn_int.abs c).trans (hn_bd.trans (by gcongr; exact le_max_left C 0)))
    have hM1 : C₀ ≤ M * ε := (div_le_iff₀ hε).mp (le_add_of_nonneg_right zero_le_one)
    have hC₀_le : C₀ * |r n| ≤ ε * c :=
      (mul_le_mul_of_nonneg_right hM1 (abs_nonneg _)).trans_eq (by dsimp [c]; ring)
    exact le_of_mul_le_mul_left (by linarith) hc

/-- Eventual deterministic domination `|X n ω| ≤ C * |r n|` implies `IsBigOP`. -/
theorem isBigOP_of_eventually_ae_le {X : ∀ n, Ω n → ℝ} {r : ℕ → ℝ}
    {C : ℝ} (h : ∀ᶠ n in atTop, ∀ᵐ ω ∂(μ n), |X n ω| ≤ C * |r n|) :
    IsBigOP μ X r := fun ε hε ↦ by
  refine ⟨max C 0 + 1, by positivity, ?_⟩
  filter_upwards [h] with n hn
  have hnull : (μ n) {ω | (max C 0 + 1) * |r n| < |X n ω|} = 0 :=
    measure_mono_null (fun ω hω ↦ not_le_of_gt <| lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right ((le_max_left C 0).trans (by linarith)) (abs_nonneg _))
      (show (max C 0 + 1) * |r n| < |X n ω| from hω)) (ae_iff.mp hn)
  simp [Measure.real, hnull, hε.le]

/-- `TendstoInProbability μ X L` with bounded `L` implies `X = O_P(1)`. -/
theorem isBigOP_one_of_tendstoInProbability [∀ n, IsFiniteMeasure (μ n)]
    {X : ∀ n, Ω n → ℝ} {L : ℕ → ℝ} {B : ℝ}
    (hL : ∀ᶠ n in atTop, |L n| ≤ B) (hX : TendstoInProbability μ X L) :
    IsBigOP μ X (fun _ ↦ 1) := fun ε hε ↦ by
  refine ⟨max B 0 + 2, by positivity, ?_⟩
  have hprob := (hX 1 one_pos).eventually (Iic_mem_nhds hε)
  filter_upwards [hL, hprob] with n hnL hnp
  refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)).trans hnp
  have h1 : (max B 0 + 2) * |(1 : ℝ)| < |X n ω| := hω
  rw [abs_one, mul_one] at h1
  change 1 < |X n ω - L n|
  linarith [abs_sub_abs_le_abs_sub (X n ω) (L n), le_max_left B 0]

/-- Additive closure of `IsBigOP`. -/
theorem IsBigOP.add [∀ n, IsFiniteMeasure (μ n)] {X Y : ∀ n, Ω n → ℝ} {r : ℕ → ℝ}
    (hX : IsBigOP μ X r) (hY : IsBigOP μ Y r) :
    IsBigOP μ (fun n ω ↦ X n ω + Y n ω) r := fun ε hε ↦ by
  obtain ⟨M₁, hM₁, h1⟩ := hX (ε / 2) (half_pos hε)
  obtain ⟨M₂, hM₂, h2⟩ := hY (ε / 2) (half_pos hε)
  refine ⟨M₁ + M₂, add_pos hM₁ hM₂, ?_⟩
  filter_upwards [h1, h2] with n hn1 hn2
  have hsub : {ω | (M₁ + M₂) * |r n| < |X n ω + Y n ω|} ⊆
      {ω | M₁ * |r n| < |X n ω|} ∪ {ω | M₂ * |r n| < |Y n ω|} := fun ω hω ↦ by
    by_contra hmem; simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hmem
    linarith [abs_add_le (X n ω) (Y n ω), show (M₁ + M₂) * |r n| < |X n ω + Y n ω| from hω]
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    ((add_le_add hn1 hn2).trans_eq (add_halves ε)))

/-- Subtraction closure of `IsBigOP`. -/
theorem IsBigOP.sub [∀ n, IsFiniteMeasure (μ n)] {X Y : ∀ n, Ω n → ℝ} {r : ℕ → ℝ}
    (hX : IsBigOP μ X r) (hY : IsBigOP μ Y r) :
    IsBigOP μ (fun n ω ↦ X n ω - Y n ω) r := by
  have hYn : IsBigOP μ (fun n ω ↦ -Y n ω) r := by simpa [IsBigOP] using hY
  simpa [sub_eq_add_neg] using hX.add hYn

/-- Product closure of `IsBigOP`: `O_P(r) * O_P(s) = O_P(r * s)`. -/
theorem IsBigOP.mul [∀ n, IsFiniteMeasure (μ n)] {X Y : ∀ n, Ω n → ℝ} {r s : ℕ → ℝ}
    (hX : IsBigOP μ X r) (hY : IsBigOP μ Y s) :
    IsBigOP μ (fun n ω ↦ X n ω * Y n ω) (fun n ↦ r n * s n) := fun ε hε ↦ by
  obtain ⟨M₁, hM₁, h1⟩ := hX (ε / 2) (half_pos hε)
  obtain ⟨M₂, hM₂, h2⟩ := hY (ε / 2) (half_pos hε)
  refine ⟨M₁ * M₂, mul_pos hM₁ hM₂, ?_⟩
  filter_upwards [h1, h2] with n hn1 hn2
  have hsub : {ω | M₁ * M₂ * |r n * s n| < |X n ω * Y n ω|} ⊆
      {ω | M₁ * |r n| < |X n ω|} ∪ {ω | M₂ * |s n| < |Y n ω|} := fun ω hω ↦ by
    by_contra hmem; simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hmem
    have hprod := mul_le_mul hmem.1 hmem.2 (abs_nonneg _) (mul_nonneg hM₁.le (abs_nonneg _))
    have hlt : (M₁ * |r n|) * (M₂ * |s n|) < |X n ω| * |Y n ω| := by
      simpa only [abs_mul, mul_assoc, mul_left_comm] using
        (show M₁ * M₂ * |r n * s n| < |X n ω * Y n ω| from hω)
    linarith
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    ((add_le_add hn1 hn2).trans_eq (add_halves ε)))

/-- Rate monotonicity for `IsBigOP`: if `X = O_P(r)` and `|r n| ≤ C * |s n|` eventually, then
`X = O_P(s)`. -/
theorem IsBigOP.mono [∀ n, IsFiniteMeasure (μ n)] {X : ∀ n, Ω n → ℝ} {r s : ℕ → ℝ} {C : ℝ}
    (hX : IsBigOP μ X r) (hrs : ∀ᶠ n in atTop, |r n| ≤ C * |s n|) : IsBigOP μ X s := fun ε hε ↦ by
  obtain ⟨M, hM, h1⟩ := hX ε hε
  refine ⟨M * max C 1, mul_pos hM (lt_of_lt_of_le zero_lt_one (le_max_right C 1)), ?_⟩
  filter_upwards [h1, hrs] with n hn hns
  refine (measureReal_mono (fun ω hω ↦ lt_of_le_of_lt ?_
    (show M * max C 1 * |s n| < |X n ω| from hω)) (measure_ne_top _ _)).trans hn
  calc M * |r n| ≤ M * (C * |s n|) := by gcongr
    _ ≤ M * (max C 1 * |s n|) := by gcongr; exact le_max_left C 1
    _ = M * max C 1 * |s n| := by ring

/-- Product of `IsBigOP μ X r` and `IsLittleOP μ Y s` is `IsLittleOP μ (X * Y) (r * s)`. -/
theorem IsBigOP.mul_isLittleOP [∀ n, IsFiniteMeasure (μ n)] {X Y : ∀ n, Ω n → ℝ} {r s : ℕ → ℝ}
    (hX : IsBigOP μ X r) (hY : IsLittleOP μ Y s) :
    IsLittleOP μ (fun n ω ↦ X n ω * Y n ω) (fun n ↦ r n * s n) := by
  intro δ hδ
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM, hevX⟩ := hX (ε / 2) (half_pos hε)
  have hevY := (hY (δ / M) (div_pos hδ hM)).eventually (Iio_mem_nhds (half_pos hε))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hevX.and hevY)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hnn : 0 ≤ (μ n).real {ω | δ * |r n * s n| < |X n ω * Y n ω|} := measureReal_nonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hsub : {ω | δ * |r n * s n| < |X n ω * Y n ω|} ⊆
      {ω | M * |r n| < |X n ω|} ∪ {ω | (δ / M) * |s n| < |Y n ω|} := fun ω hω ↦ by
    by_contra hmem; simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hmem
    have hprod := mul_le_mul hmem.1 hmem.2 (abs_nonneg _) (mul_nonneg hM.le (abs_nonneg _))
    have hmul : (M * |r n|) * ((δ / M) * |s n|) = δ * |r n * s n| := by
      rw [abs_mul]; field_simp [hM.ne']
    have hlt : δ * |r n * s n| < |X n ω| * |Y n ω| := by simpa [abs_mul] using hω
    linarith
  have hle : (μ n).real {ω | δ * |r n * s n| < |X n ω * Y n ω|} < ε :=
    (measureReal_mono hsub (measure_ne_top _ _)).trans_lt
      ((measureReal_union_le _ _).trans_lt (add_lt_add_of_le_of_lt (hN n hn).1 (hN n hn).2
        |>.trans_eq (add_halves ε)))
  exact hle

/-- Product of `IsLittleOP μ X r` and `IsBigOP μ Y s` is `IsLittleOP μ (X * Y) (r * s)`. -/
theorem IsLittleOP.mul_isBigOP [∀ n, IsFiniteMeasure (μ n)] {X Y : ∀ n, Ω n → ℝ} {r s : ℕ → ℝ}
    (hX : IsLittleOP μ X r) (hY : IsBigOP μ Y s) :
    IsLittleOP μ (fun n ω ↦ X n ω * Y n ω) (fun n ↦ r n * s n) := by
  simpa [mul_comm] using hY.mul_isLittleOP hX

/-- Eventual domination `|X n ω| ≤ |Y n ω|` transfers `IsLittleOP` from `Y` to `X`. -/
theorem IsLittleOP.of_eventually_ae_le [∀ n, IsFiniteMeasure (μ n)] {X Y : ∀ n, Ω n → ℝ}
    {r : ℕ → ℝ} (hle : ∀ᶠ n in atTop, ∀ᵐ ω ∂(μ n), |X n ω| ≤ |Y n ω|)
    (hY : IsLittleOP μ Y r) : IsLittleOP μ X r := by
  intro δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hY δ hδ)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hle] with n hn
  have hnull : μ n ({ω | δ * |r n| < |X n ω|} \ {ω | δ * |r n| < |Y n ω|}) = 0 :=
    measure_mono_null (fun ω hω ↦ not_le.2 (lt_of_le_of_lt (not_lt.1 hω.2) hω.1)) (ae_iff.1 hn)
  have hle_m : μ n {ω | δ * |r n| < |X n ω|} ≤ μ n {ω | δ * |r n| < |Y n ω|} := by
    have hcov : {ω | δ * |r n| < |X n ω|} ⊆ {ω | δ * |r n| < |Y n ω|} ∪
        ({ω | δ * |r n| < |X n ω|} \ {ω | δ * |r n| < |Y n ω|}) := fun ω hω ↦ by
      by_cases hωy : δ * |r n| < |Y n ω|
      · exact Or.inl hωy
      · exact Or.inr ⟨hω, hωy⟩
    exact (measure_mono hcov).trans ((measure_union_le _ _).trans (by rw [hnull, add_zero]))
  exact ENNReal.toReal_mono (measure_ne_top _ _) hle_m

/-- Eventual deterministic convergence `r n → 0` combined with `X = O_P(r)` implies
`X = o_P(1)`. -/
theorem IsBigOP.isLittleOP_one_of_tendsto [∀ n, IsFiniteMeasure (μ n)]
    {X : ∀ n, Ω n → ℝ} {r : ℕ → ℝ} (hX : IsBigOP μ X r) (hr : Tendsto r atTop (𝓝 0)) :
    IsLittleOP μ X (fun _ ↦ 1) := by
  intro δ hδ
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM, hev⟩ := hX (ε / 2) (half_pos hε)
  have hr_ev : ∀ᶠ n in atTop, M * |r n| ≤ δ := by
    have ht : Tendsto (fun n ↦ M * |r n|) atTop (𝓝 0) := by
      simpa using (continuous_abs.continuousAt.tendsto.comp hr).const_mul M
    exact ht.eventually (Iic_mem_nhds hδ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev.and hr_ev)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hsub : {ω | δ * |(1 : ℝ)| < |X n ω|} ⊆ {ω | M * |r n| < |X n ω|} := fun ω hω ↦ by
    rw [abs_one, mul_one] at hω
    exact lt_of_le_of_lt (hN n hn).2 hω
  exact lt_of_le_of_lt ((measureReal_mono hsub (measure_ne_top _ _)).trans (hN n hn).1)
    (half_lt_self hε)

/-- `IsLittleOP` additive closure. -/
theorem IsLittleOP.add [∀ n, IsFiniteMeasure (μ n)] {X Y : ∀ n, Ω n → ℝ} {r : ℕ → ℝ}
    (hX : IsLittleOP μ X r) (hY : IsLittleOP μ Y r) :
    IsLittleOP μ (fun n ω ↦ X n ω + Y n ω) r := by
  intro δ hδ
  have hsum : Tendsto (fun n ↦ (μ n).real {ω | (δ / 2) * |r n| < |X n ω|} +
      (μ n).real {ω | (δ / 2) * |r n| < |Y n ω|}) atTop (𝓝 (0 + 0)) :=
    (hX (δ / 2) (half_pos hδ)).add (hY (δ / 2) (half_pos hδ))
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
  have hsub : {ω | δ * |r n| < |X n ω + Y n ω|} ⊆
      {ω | (δ / 2) * |r n| < |X n ω|} ∪ {ω | (δ / 2) * |r n| < |Y n ω|} := fun ω hω ↦ by
    by_contra hmem; simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hmem
    linarith [abs_add_le (X n ω) (Y n ω), show δ * |r n| < |X n ω + Y n ω| from hω]
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)

/-- `IsLittleOP` subtraction closure. -/
theorem IsLittleOP.sub [∀ n, IsFiniteMeasure (μ n)] {X Y : ∀ n, Ω n → ℝ} {r : ℕ → ℝ}
    (hX : IsLittleOP μ X r) (hY : IsLittleOP μ Y r) :
    IsLittleOP μ (fun n ω ↦ X n ω - Y n ω) r := by
  have hYn : IsLittleOP μ (fun n ω ↦ -Y n ω) r := by simpa [IsLittleOP] using hY
  simpa [sub_eq_add_neg] using hX.add hYn

end Asymptotics

end Papers.arxiv_2312_13257

end
