module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Klooster, Bent Nielsen, "On
   (in)consistency of M-estimators under contamination", arXiv:2502.09145,
   https://arxiv.org/abs/2502.09145. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import TauCeti.MeasureTheory.MeasurableSpace.Selection

/-!
# Measurable Selection of Real Minimizers and M-Estimator Sample Losses

Carathéodory measurable selection of global real minimizers via Kuratowski–Ryll-Nardzewski
selection (`TauCeti.exists_measurable_forall_mem`), together with its application to finite-sample
M-estimation location losses with either coercive or bounded redescending loss tails.

## Main declarations

- `Papers.arxiv_2502_09145.exists_measurable_isMinOn_real`: Carathéodory measurable selection of
  global
  minimizers on `ℝ` for functions measurable in the sample parameter and continuous in location.
- `exists_measurable_isMinOn_sampleLoss_of_nonneg`: existence of a measurable
  minimizer for the finite-sample M-estimator objective `μ ↦ ∑ i : Fin n, ρ ((y ω i - μ) / σHat ω)`
  under a nonnegativity/positivity and coercive-or-bounded-tail specification on `ρ`.

## Source correspondence

Supports the measurable minimizer selection claims for M-estimators under `\label{assumption-rho}`
in `\label{theorem-bounded}`, and `\label{theorem-distribution}`
of `main.tex`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2502_09145

private lemma rat_dense_in_Icc {a b : ℚ} (hab : a ≤ b) {μ δ : ℝ}
    (hμ : μ ∈ Set.Icc (a : ℝ) (b : ℝ)) (hδ : 0 < δ) :
    ∃ q : {q : ℚ // a ≤ q ∧ q ≤ b}, dist (q : ℝ) μ < δ := by
  rcases eq_or_lt_of_le hμ.1 with rfl | haμ
  · exact ⟨⟨a, le_rfl, hab⟩, by simpa using hδ⟩
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt haμ (sub_lt_self μ hδ))
    have hqa : a ≤ q := Rat.cast_le.1 ((le_max_left _ _).trans hq1.le)
    have hqb : q ≤ b := Rat.cast_le.1 (hq2.le.trans hμ.2)
    have hdist : dist (q : ℝ) μ < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor
      · linarith [(le_max_right (a : ℝ) (μ - δ)).trans_lt hq1]
      · linarith
    exact ⟨⟨q, hqa, hqb⟩, hdist⟩

private lemma mem_minimizers_inter_Icc_iff {f : ℝ → ℝ} (hf : Continuous f)
    (hmin : ∃ μ, IsMinOn f Set.univ μ) {a b : ℚ} (hab : a ≤ b) :
    ({μ | IsMinOn f Set.univ μ} ∩ Set.Icc (a : ℝ) (b : ℝ)).Nonempty ↔
      ∀ n : ℕ, ∀ r : ℚ, ∃ q : {q : ℚ // a ≤ q ∧ q ≤ b},
        f (q : ℝ) < f (r : ℝ) + (n + 1 : ℝ)⁻¹ := by
  classical
  constructor
  · rintro ⟨μ, hμ_min, hμ_mem⟩ n r
    have hpos : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.1 hf.continuousAt (n + 1 : ℝ)⁻¹ hpos
    obtain ⟨q, hq⟩ := rat_dense_in_Icc hab hμ_mem hδ
    have hfq : f (q : ℝ) < f μ + (n + 1 : ℝ)⁻¹ := by
      have h1 := hcont hq
      rw [Real.dist_eq, abs_lt] at h1
      linarith
    exact ⟨q, hfq.trans_le (add_le_add (hμ_min (Set.mem_univ _)) le_rfl)⟩
  · intro h
    obtain ⟨μ₀, hμ₀⟩ := hmin
    have hseq : ∀ n : ℕ, ∃ q : {q : ℚ // a ≤ q ∧ q ≤ b},
        f (q : ℝ) < f μ₀ + 2 * (n + 1 : ℝ)⁻¹ := by
      intro n
      have hpos : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
      obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.1 hf.continuousAt (n + 1 : ℝ)⁻¹ hpos
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (lt_add_of_pos_right μ₀ hδ)
      have hfr : f (r : ℝ) < f μ₀ + (n + 1 : ℝ)⁻¹ := by
        have hdist : dist (r : ℝ) μ₀ < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.2 hr1)]
          linarith
        have h1 := hcont hdist
        rw [Real.dist_eq, abs_lt] at h1
        linarith
      obtain ⟨q, hq⟩ := h n r
      exact ⟨q, by linarith⟩
    choose q hq using hseq
    have hmem : ∀ n : ℕ, ((q n : ℚ) : ℝ) ∈ Set.Icc (a : ℝ) (b : ℝ) := fun n ↦
      ⟨Rat.cast_le.2 (q n).2.1, Rat.cast_le.2 (q n).2.2⟩
    obtain ⟨μ, hμ_Icc, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hmem
    have hf_lim : Tendsto (fun k ↦ f ((q (φ k) : ℚ) : ℝ)) atTop (𝓝 (f μ)) :=
      hf.continuousAt.tendsto.comp hφ_lim
    have hrhs_lim : Tendsto (fun k ↦ f μ₀ + 2 * (↑(φ k) + 1 : ℝ)⁻¹) atTop (𝓝 (f μ₀)) := by
      have hinv : Tendsto (fun k : ℕ ↦ (↑(φ k) + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
        (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1
          (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)))
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
    have hf_le : f μ ≤ f μ₀ :=
      le_of_tendsto_of_tendsto' hf_lim hrhs_lim fun k ↦ (hq (φ k)).le
    exact ⟨μ, fun μ' _ ↦ hf_le.trans (hμ₀ (Set.mem_univ μ')), hμ_Icc⟩

private lemma isOpen_eq_biUnion_rat_Icc {U : Set ℝ} (hU : IsOpen U) :
    U = ⋃ p ∈ {p : ℚ × ℚ | p.1 ≤ p.2 ∧ Set.Icc (p.1 : ℝ) (p.2 : ℝ) ⊆ U},
      Set.Icc (p.1 : ℝ) (p.2 : ℝ) := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  constructor
  · intro hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hx
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (sub_lt_self x hε)
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (lt_add_of_pos_right x hε)
    have hab : a ≤ b := Rat.cast_le.1 (ha2.le.trans hb1.le)
    refine ⟨(a, b), ⟨hab, fun z hz ↦ hball ?_⟩, ha2.le, hb1.le⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hz.1, hz.2]
  · rintro ⟨p, ⟨_, hsub⟩, hx⟩
    exact hsub hx

/-- Carathéodory measurable selection of global real minimizers: if `F ω μ` is measurable in `ω`
for each `μ : ℝ`, continuous in `μ` for each `ω : Ω`, and attains a global minimum on `ℝ` for
each `ω : Ω`, then there exists a measurable selector `T : Ω → ℝ` such that `T ω` minimizes `F ω`
over `Set.univ` for every `ω : Ω`. -/
theorem exists_measurable_isMinOn_real {Ω : Type*} [MeasurableSpace Ω] (F : Ω → ℝ → ℝ)
    (hω : ∀ μ : ℝ, Measurable (fun ω ↦ F ω μ))
    (hμ : ∀ ω : Ω, Continuous (F ω))
    (hmin : ∀ ω : Ω, ∃ μ : ℝ, IsMinOn (F ω) Set.univ μ) :
    ∃ T : Ω → ℝ, Measurable T ∧ ∀ ω, IsMinOn (F ω) Set.univ (T ω) := by
  let M : Ω → Set ℝ := fun ω ↦ {μ : ℝ | IsMinOn (F ω) Set.univ μ}
  have hclosed : ∀ ω, IsClosed (M ω) := by
    intro ω
    have hM_eq : M ω = ⋂ μ' : ℝ, {μ : ℝ | F ω μ ≤ F ω μ'} := by
      ext μ
      simp [M, isMinOn_univ_iff]
    rw [hM_eq]
    exact isClosed_iInter fun μ' ↦ isClosed_le (hμ ω) continuous_const
  have hM : ∀ U : Set ℝ, IsOpen U → MeasurableSet {ω | (M ω ∩ U).Nonempty} := by
    intro U hU
    let P : Set (ℚ × ℚ) := {p : ℚ × ℚ | p.1 ≤ p.2 ∧ Set.Icc (p.1 : ℝ) (p.2 : ℝ) ⊆ U}
    have hset : {ω | (M ω ∩ U).Nonempty} =
        ⋃ p ∈ P, {ω | (M ω ∩ Set.Icc (p.1 : ℝ) (p.2 : ℝ)).Nonempty} := by
      ext ω
      conv_lhs => rw [isOpen_eq_biUnion_rat_Icc hU]
      simp only [Set.inter_iUnion, Set.nonempty_iUnion, Set.mem_ofPred_eq, Set.mem_iUnion,
        exists_prop]
      rfl
    rw [hset]
    refine MeasurableSet.biUnion (Set.to_countable P) fun p hp ↦ ?_
    have hIcc : {ω | (M ω ∩ Set.Icc (p.1 : ℝ) (p.2 : ℝ)).Nonempty} =
        ⋂ n : ℕ, ⋂ r : ℚ, ⋃ q : {q : ℚ // p.1 ≤ q ∧ q ≤ p.2},
          {ω | F ω (q : ℝ) < F ω (r : ℝ) + (n + 1 : ℝ)⁻¹} := by
      ext ω
      simpa [M] using mem_minimizers_inter_Icc_iff (hμ ω) (hmin ω) hp.1
    rw [hIcc]
    refine MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun r ↦
      MeasurableSet.iUnion fun q ↦ ?_
    exact measurableSet_lt (hω (q : ℝ)) ((hω (r : ℝ)).add_const _)
  exact TauCeti.exists_measurable_forall_mem hclosed hmin hM

private lemma continuous_exists_isMinOn_of_tendsto {f : ℝ → ℝ} (hf : Continuous f)
    (hTop : Tendsto f atTop atTop) (hBot : Tendsto f atBot atTop) :
    ∃ μ : ℝ, IsMinOn f Set.univ μ := by
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 (hTop.eventually (eventually_ge_atTop (f 0)))
  obtain ⟨R₂, hR₂⟩ := eventually_atBot.1 (hBot.eventually (eventually_ge_atTop (f 0)))
  let a : ℝ := min 0 R₂
  let b : ℝ := max 0 R₁
  have h0 : (0 : ℝ) ∈ Set.Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
  obtain ⟨μ₀, hμ₀_mem, hμ₀⟩ := isCompact_Icc.exists_isMinOn ⟨0, h0⟩ hf.continuousOn
  refine ⟨μ₀, fun μ _ ↦ ?_⟩
  have hμ₀_le0 : f μ₀ ≤ f 0 := hμ₀ h0
  by_cases h1 : R₁ ≤ μ
  · exact hμ₀_le0.trans (hR₁ μ h1)
  · by_cases h2 : μ ≤ R₂
    · exact hμ₀_le0.trans (hR₂ μ h2)
    · exact hμ₀ ⟨(min_le_right 0 R₂).trans (not_le.1 h2).le,
        (not_le.1 h1).le.trans (le_max_right 0 R₁)⟩

/-- Existence of a measurable global minimizer for the finite-sample M-estimator objective
`μ ↦ ∑ i : Fin n, ρ ((y ω i - μ) / σHat ω)` when `1 ≤ n`, `y` and `σHat` are measurable, `ρ`
is continuous, vanishes at `0`, is nonnegative everywhere and positive away from `0`, and either
diverges at `±∞` or eventually equals a constant positive plateau `ρStar` for `|x| ≥ xStar`. -/
theorem exists_measurable_isMinOn_sampleLoss_of_nonneg
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {y : Ω → Fin n → ℝ} {σHat : Ω → ℝ} {ρ : ℝ → ℝ}
    (hn : 1 ≤ n) (hy : Measurable y) (hσ : Measurable σHat)
    (hρ : Continuous ρ) (hρ₀ : ρ 0 = 0) (hρ_nonneg : ∀ x : ℝ, 0 ≤ ρ x)
    (hρ_pos : ∀ x : ℝ, x ≠ 0 → 0 < ρ x)
    (hρ_tail : (Tendsto ρ atTop atTop ∧ Tendsto ρ atBot atTop) ∨
      (∃ xStar ρStar : ℝ, 0 < xStar ∧ 0 < ρStar ∧ (∀ x : ℝ, ρ x ≤ ρStar) ∧
        ∀ x : ℝ, xStar ≤ |x| → ρ x = ρStar)) :
    ∃ T : Ω → ℝ, Measurable T ∧
      ∀ ω, IsMinOn (fun μ ↦ ∑ i : Fin n, ρ ((y ω i - μ) / σHat ω)) Set.univ (T ω) := by
  let F : Ω → ℝ → ℝ := fun ω μ ↦ ∑ i : Fin n, ρ ((y ω i - μ) / σHat ω)
  have hω : ∀ μ : ℝ, Measurable (fun ω ↦ F ω μ) := fun μ ↦
    Finset.measurable_sum Finset.univ fun i _ ↦
      hρ.measurable.comp ((((measurable_pi_apply i).comp hy).sub_const μ).div hσ)
  have hμ : ∀ ω : Ω, Continuous (F ω) := fun ω ↦
    continuous_finsetSum Finset.univ fun _ _ ↦
      hρ.comp ((continuous_const.sub continuous_id).div_const (σHat ω))
  refine exists_measurable_isMinOn_real F hω hμ fun ω ↦ ?_
  by_cases hs0 : σHat ω = 0
  · refine ⟨0, fun μ _ ↦ ?_⟩
    simp [F, hs0, hρ₀]
  · let i₀ : Fin n := ⟨0, hn⟩
    rcases hρ_tail with ⟨hTop, hBot⟩ | ⟨xStar, ρStar, hxStar, _, hρ_le, hρ_eq⟩
    · have hle : ∀ μ : ℝ, ρ ((y ω i₀ - μ) / σHat ω) ≤ F ω μ := fun μ ↦
        Finset.single_le_sum (f := fun i ↦ ρ ((y ω i - μ) / σHat ω))
          (fun _ _ ↦ hρ_nonneg _) (Finset.mem_univ i₀)
      have hF_top : Tendsto (F ω) atTop atTop := by
        refine tendsto_atTop_mono hle ?_
        rcases lt_or_gt_of_ne hs0 with hs_neg | hs_pos
        · refine hTop.comp (tendsto_atTop.2 fun b ↦ ?_)
          exact eventually_atTop.2 ⟨y ω i₀ - b * σHat ω, fun μ hμ ↦
            (le_div_iff_of_neg hs_neg).2 (by linarith)⟩
        · refine hBot.comp (tendsto_atBot.2 fun b ↦ ?_)
          exact eventually_atTop.2 ⟨y ω i₀ - b * σHat ω, fun μ hμ ↦
            (div_le_iff₀ hs_pos).2 (by linarith)⟩
      have hF_bot : Tendsto (F ω) atBot atTop := by
        refine tendsto_atTop_mono hle ?_
        rcases lt_or_gt_of_ne hs0 with hs_neg | hs_pos
        · refine hBot.comp (tendsto_atBot.2 fun b ↦ ?_)
          exact eventually_atBot.2 ⟨y ω i₀ - b * σHat ω, fun μ hμ ↦
            (div_le_iff_of_neg hs_neg).2 (by linarith)⟩
        · refine hTop.comp (tendsto_atTop.2 fun b ↦ ?_)
          exact eventually_atBot.2 ⟨y ω i₀ - b * σHat ω, fun μ hμ ↦
            (le_div_iff₀ hs_pos).2 (by linarith)⟩
      exact continuous_exists_isMinOn_of_tendsto (hμ ω) hF_top hF_bot
    · have hρStar_pos : 0 < ρStar := by
        rw [← hρ_eq xStar (by simp [abs_of_pos hxStar])]
        exact hρ_pos xStar hxStar.ne'
      let M : ℝ := (∑ i : Fin n, |y ω i|) + |σHat ω| * xStar
      have hy_le : |y ω i₀| ≤ M := by
        have h1 : |y ω i₀| ≤ ∑ i : Fin n, |y ω i| :=
          Finset.single_le_sum (f := fun i ↦ |y ω i|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i₀)
        have h2 : 0 ≤ |σHat ω| * xStar := mul_nonneg (abs_nonneg _) hxStar.le
        linarith
      have hy_mem : y ω i₀ ∈ Set.Icc (-M) M := abs_le.1 hy_le
      obtain ⟨μ₀, _, hμ₀⟩ := isCompact_Icc.exists_isMinOn ⟨y ω i₀, hy_mem⟩ (hμ ω).continuousOn
      have hμ₀_lt : F ω μ₀ < ∑ _i : Fin n, ρStar := by
        refine (hμ₀ hy_mem).trans_lt ?_
        refine Finset.sum_lt_sum (fun i _ ↦ hρ_le _) ⟨i₀, Finset.mem_univ i₀, ?_⟩
        simpa [sub_self, zero_div, hρ₀] using hρStar_pos
      refine ⟨μ₀, fun μ _ ↦ ?_⟩
      by_cases hmem : μ ∈ Set.Icc (-M) M
      · exact hμ₀ hmem
      · have hM_lt : M < |μ| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
          rcases hmem with h1 | h2
          · exact lt_abs.2 (Or.inr (by linarith))
          · exact lt_abs.2 (Or.inl h2)
        have hF_eq : F ω μ = ∑ _i : Fin n, ρStar := by
          refine Finset.sum_congr rfl fun i _ ↦ hρ_eq _ ?_
          have hi_le : |y ω i| ≤ ∑ j : Fin n, |y ω j| :=
            Finset.single_le_sum (f := fun j ↦ |y ω j|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
          have hs_pos : 0 < |σHat ω| := abs_pos.2 hs0
          rw [abs_div, le_div_iff₀ hs_pos]
          have htri : |μ| - |y ω i| ≤ |y ω i - μ| := by
            simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub μ (y ω i)
          nlinarith
        exact hμ₀_lt.le.trans_eq hF_eq.symm

end Papers.arxiv_2502_09145
