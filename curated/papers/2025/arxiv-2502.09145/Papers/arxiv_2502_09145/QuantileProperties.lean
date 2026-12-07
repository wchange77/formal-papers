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

public import Papers.arxiv_2502_09145.Assumptions

import PaperLib.Probability.GaussianCorrelation.Anderson

/-!
# Finite-Sample Quantile Bounds, Contaminated Quantile Convergence, and Scale Factors

Finite-sample deterministic quantile comparison inequalities between the full sample and the
uncontaminated subset, uniform convergence in probability of the subset empirical distribution
function, convergence in probability of contaminated sample quantiles, characterization of the
asymptotic MAD equation, and strict overestimation bounds (`> 1`) for IQR and MAD consistency
factors under normal uncontaminated errors (`arXiv:2502.09145`).

## Main declarations

- **Deterministic finite-sample quantile inequalities**:
  `Papers.arxiv_2502_09145.subsetQuantile_mono_level`,
  `Papers.arxiv_2502_09145.subsetQuantile_le_sampleQuantile`,
  `Papers.arxiv_2502_09145.sampleQuantile_le_subsetQuantile`,
  `Papers.arxiv_2502_09145.subsetQuantile_abs_nonneg`,
  `Papers.arxiv_2502_09145.subsetQuantile_abs_le`,
  `Papers.arxiv_2502_09145.IsAssumpIQRBounded.boundedInProb_abs`,
  `Papers.arxiv_2502_09145.IsAssumpIQRBounded.boundedInProb_sampleQuantile`.
- **Subset empirical CDF and uniform convergence in probability**:
  `Papers.arxiv_2502_09145.subsetCdf`,
  `Papers.arxiv_2502_09145.subsetCdf_eq_empiricalCdfOfFintype`,
  `Papers.arxiv_2502_09145.isCdf_subsetCdf`,
  `Papers.arxiv_2502_09145.subsetQuantile_le_iff_subsetCdf`,
  `Papers.arxiv_2502_09145.tendstoInProb_subsetCdf_pointwise`,
  `Papers.arxiv_2502_09145.tendstoInProb_kolmogorovCdfDist_subsetCdf`,
  `Papers.arxiv_2502_09145.tendstoInProb_sup_subsetCdf_sub_cdf`.
- **Contaminated quantile convergence and MAD equation**:
  `Papers.arxiv_2502_09145.tendstoInProb_sampleQuantile_of_contaminated`,
  `Papers.arxiv_2502_09145.IsAssumpScaleInconsistencySharp.tendstoInProb_sampleQuantile`,
  `Papers.arxiv_2502_09145.foldedAbsCdf`, `ProbabilityTheory.IsCdf.foldedAbsCdf`,
  `Papers.arxiv_2502_09145.strictMonoOn_foldedAbsCdf`,
  `Papers.arxiv_2502_09145.existsUnique_mad_solution`,
  `Papers.arxiv_2502_09145.consistencyFactorMAD_eq_div_of_mad_eq`,
  `Papers.arxiv_2502_09145.consistencyFactorMAD_eq_genInvCdf_foldedAbsCdf`,
  `Papers.arxiv_2502_09145.tendstoInProb_sampleQuantile_abs_sub`.
- **Gaussian scale consistency factor lower bounds**:
  `Papers.arxiv_2502_09145.one_lt_consistencyFactorIQR_gaussianReal`,
  `Papers.arxiv_2502_09145.one_lt_consistencyFactorMAD_gaussianReal`.

## Source correspondence

- `\label{theorem-iqr}` (proof reductions) in `main.tex`:
  `Papers.arxiv_2502_09145.subsetQuantile_le_sampleQuantile`,
  `Papers.arxiv_2502_09145.sampleQuantile_le_subsetQuantile`,
  `Papers.arxiv_2502_09145.subsetQuantile_abs_le`,
  `Papers.arxiv_2502_09145.IsAssumpIQRBounded.boundedInProb_abs`,
  `Papers.arxiv_2502_09145.IsAssumpIQRBounded.boundedInProb_sampleQuantile`.
- `\label{scale-consistency-factors}` and `\label{prop-inconsistent-scale}` (quantile and MAD
  convergence ingredients) in `main.tex`:
  `Papers.arxiv_2502_09145.subsetCdf`,
  `Papers.arxiv_2502_09145.tendstoInProb_sup_subsetCdf_sub_cdf`,
  `Papers.arxiv_2502_09145.tendstoInProb_sampleQuantile_of_contaminated`,
  `Papers.arxiv_2502_09145.IsAssumpScaleInconsistencySharp.tendstoInProb_sampleQuantile`,
  `Papers.arxiv_2502_09145.existsUnique_mad_solution`,
  `Papers.arxiv_2502_09145.tendstoInProb_sampleQuantile_abs_sub`.
- `\label{rem:consistency_IQR}` in `main.tex`:
  `Papers.arxiv_2502_09145.one_lt_consistencyFactorIQR_gaussianReal`.
- `\label{rem:consistency_MAD}` in `main.tex`:
  `Papers.arxiv_2502_09145.one_lt_consistencyFactorMAD_gaussianReal`.

## Formalization Notes

None. (See `Papers.arxiv_2502_09145.Defs` for the repaired assumption predicate
`Papers.arxiv_2502_09145.IsAssumpScaleInconsistencySharp`.)
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2502_09145

/-! ### Deterministic finite-sample quantile inequalities -/

section DeterministicQuantileInequalities

/-- Monotonicity of `Papers.arxiv_2502_09145.subsetQuantile s ε` in the quantile level `p ∈ (0,
1)`. -/
theorem subsetQuantile_mono_level {n : ℕ} {s : Finset (Fin n)} (hs : s.Nonempty) (ε : Fin n → ℝ)
    {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q) (hq1 : q < 1) :
    subsetQuantile s ε p ≤ subsetQuantile s ε q := by
  have hp1 : p < 1 := hpq.trans_lt hq1
  have hq0 : 0 < q := hp0.trans_le hpq
  refine (subsetQuantile_le_iff hs ε hp0 hp1).mpr ?_
  have hle : q * (s.card : ℝ) ≤ ((s.filter fun i ↦ ε i ≤ subsetQuantile s ε q).card : ℝ) :=
    (subsetQuantile_le_iff hs ε hq0 hq1).mp le_rfl
  exact (mul_le_mul_of_nonneg_right hpq (Nat.cast_nonneg _)).trans hle

/-- Lower bound on `sampleQuantile ε p` in terms of `subsetQuantile s ε q` when
`q ≤ 1 - (1 - p) * n / |s|`. -/
theorem subsetQuantile_le_sampleQuantile {n : ℕ} {s : Finset (Fin n)} (hs : s.Nonempty)
    (ε : Fin n → ℝ) {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q)
    (hq : q ≤ 1 - (1 - p) * (n : ℝ) / (s.card : ℝ)) :
    subsetQuantile s ε q ≤ sampleQuantile ε p := by
  have hn_pos : 0 < n := by
    obtain ⟨i, _⟩ := hs
    exact Fin.pos i
  have hs_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hcard_le : s.card ≤ n := (Finset.card_le_univ s).trans_eq (Fintype.card_fin n)
  have hdiv_ge : (1 : ℝ) ≤ (n : ℝ) / (s.card : ℝ) :=
    (one_le_div hs_pos).mpr (Nat.cast_le.mpr hcard_le)
  have hq1 : q < 1 := by
    have h1 : 1 - (1 - p) * (n : ℝ) / (s.card : ℝ) ≤ p := by
      have hmul : (1 - p) ≤ (1 - p) * ((n : ℝ) / (s.card : ℝ)) :=
        le_mul_of_one_le_right (sub_pos.mpr hp1).le hdiv_ge
      linarith [show (1 - p) * (n : ℝ) / (s.card : ℝ) = (1 - p) * ((n : ℝ) / (s.card : ℝ)) by
        ring]
    exact hq.trans_lt (h1.trans_lt hp1)
  rw [subsetQuantile_le_iff hs ε hq0 hq1]
  let t : ℝ := sampleQuantile ε p
  have hfull : p * (n : ℝ) ≤ ((Finset.univ.filter fun i ↦ ε i ≤ t).card : ℝ) :=
    (sampleQuantile_le_iff hn_pos ε hp0 hp1).mp le_rfl
  have hsplit : (Finset.univ.filter fun i ↦ ε i ≤ t).card ≤
      (s.filter fun i ↦ ε i ≤ t).card + (Finset.univ \ s).card := by
    have hsub : (Finset.univ.filter fun i ↦ ε i ≤ t) ⊆
        (s.filter fun i ↦ ε i ≤ t) ∪ (Finset.univ \ s) := by
      intro i hi
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_sdiff] at hi ⊢
      by_cases his : i ∈ s
      · exact Or.inl ⟨his, hi⟩
      · exact Or.inr his
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hcompl : (Finset.univ \ s).card = n - s.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, Fintype.card_fin]
  have hsplitR : ((Finset.univ.filter fun i ↦ ε i ≤ t).card : ℝ) ≤
      ((s.filter fun i ↦ ε i ≤ t).card : ℝ) + ((n : ℝ) - (s.card : ℝ)) := by
    have hnat : ((Finset.univ.filter fun i ↦ ε i ≤ t).card : ℝ) ≤
        ((s.filter fun i ↦ ε i ≤ t).card + (n - s.card) : ℕ) := by
      exact_mod_cast (hcompl ▸ hsplit)
    push_cast [Nat.cast_sub hcard_le] at hnat
    exact hnat
  have hqmul : q * (s.card : ℝ) ≤ (s.card : ℝ) - (1 - p) * (n : ℝ) := by
    have hm := mul_le_mul_of_nonneg_right hq hs_pos.le
    rwa [sub_mul, one_mul, div_mul_cancel₀ _ hs_pos.ne'] at hm
  linarith

/-- Upper bound on `sampleQuantile ε p` in terms of `subsetQuantile s ε q` when
`p * n / |s| ≤ q`. -/
theorem sampleQuantile_le_subsetQuantile {n : ℕ} {s : Finset (Fin n)} (hs : s.Nonempty)
    (ε : Fin n → ℝ) {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq1 : q < 1)
    (hq : p * (n : ℝ) / (s.card : ℝ) ≤ q) :
    sampleQuantile ε p ≤ subsetQuantile s ε q := by
  have hn_pos : 0 < n := by
    obtain ⟨i, _⟩ := hs
    exact Fin.pos i
  have hs_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hq0 : 0 < q := (div_pos (mul_pos hp0 (Nat.cast_pos.mpr hn_pos)) hs_pos).trans_le hq
  rw [sampleQuantile_le_iff hn_pos ε hp0 hp1]
  let t : ℝ := subsetQuantile s ε q
  have hsub : q * (s.card : ℝ) ≤ ((s.filter fun i ↦ ε i ≤ t).card : ℝ) :=
    (subsetQuantile_le_iff hs ε hq0 hq1).mp le_rfl
  have hcard : ((s.filter fun i ↦ ε i ≤ t).card : ℝ) ≤
      ((Finset.univ.filter fun i ↦ ε i ≤ t).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.2)
  have hpmul : p * (n : ℝ) ≤ q * (s.card : ℝ) := by
    have hm := mul_le_mul_of_nonneg_right hq hs_pos.le
    rwa [div_mul_cancel₀ _ hs_pos.ne'] at hm
  exact hpmul.trans (hsub.trans hcard)

/-- Nonnegativity of `subsetQuantile s (fun i ↦ |ε i|) p` for nonempty `s` and `p ∈ (0, 1)`. -/
theorem subsetQuantile_abs_nonneg {n : ℕ} {s : Finset (Fin n)} (hs : s.Nonempty)
    (ε : Fin n → ℝ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 ≤ subsetQuantile s (fun i ↦ |ε i|) p := by
  by_contra! hlt
  have hcount : p * (s.card : ℝ) ≤
      ((s.filter fun i ↦ |ε i| ≤ subsetQuantile s (fun i ↦ |ε i|) p).card : ℝ) :=
    (subsetQuantile_le_iff hs (fun i ↦ |ε i|) hp0 hp1).mp le_rfl
  have hemp : (s.filter fun i ↦ |ε i| ≤ subsetQuantile s (fun i ↦ |ε i|) p) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i _
    exact not_le.mpr (hlt.trans_le (abs_nonneg (ε i)))
  rw [hemp, Finset.card_empty, Nat.cast_zero] at hcount
  have hs_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  linarith [mul_pos hp0 hs_pos]

/-- Deterministic bound on the `p`-quantile of `|ε|` on `s` via two-sided quantiles of `ε` at
levels `δ` and `1 - δ` whenever `0 < δ` and `2 * δ ≤ 1 - p`. -/
theorem subsetQuantile_abs_le {n : ℕ} {s : Finset (Fin n)} (hs : s.Nonempty) (ε : Fin n → ℝ)
    {p δ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hδ0 : 0 < δ) (hδ : 2 * δ ≤ 1 - p) :
    subsetQuantile s (fun i ↦ |ε i|) p ≤
      max (-subsetQuantile s ε δ) (subsetQuantile s ε (1 - δ)) := by
  have hδ_half : δ < 1 / 2 := by linarith
  have hδ1 : δ < 1 := by linarith
  have h1δ0 : 0 < 1 - δ := by linarith
  have h1δ1 : 1 - δ < 1 := by linarith
  have hs_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  let M : ℝ := max (-subsetQuantile s ε δ) (subsetQuantile s ε (1 - δ))
  rw [subsetQuantile_le_iff hs (fun i ↦ |ε i|) hp0 hp1]
  have hlt_left : ((s.filter fun i ↦ ε i < -M).card : ℝ) < δ * (s.card : ℝ) := by
    by_contra! hge
    have hcard_pos : 0 < (s.filter fun i ↦ ε i < -M).card := by
      have hpos : (0 : ℝ) < δ * (s.card : ℝ) := mul_pos hδ0 hs_pos
      exact Nat.cast_pos.mp (hpos.trans_le hge)
    have hne : (s.filter fun i ↦ ε i < -M).Nonempty := Finset.card_pos.mp hcard_pos
    let m : ℝ := (s.filter fun i ↦ ε i < -M).sup' hne ε
    have hm_lt : m < -M := (Finset.sup'_lt_iff hne).mpr fun i hi ↦ (Finset.mem_filter.mp hi).2
    have hsub : s.filter (fun i ↦ ε i < -M) ⊆ s.filter (fun i ↦ ε i ≤ m) := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, Finset.le_sup' ε (Finset.mem_filter.mpr hi)⟩
    have hm_count : δ * (s.card : ℝ) ≤ ((s.filter fun i ↦ ε i ≤ m).card : ℝ) :=
      hge.trans (Nat.cast_le.mpr (Finset.card_le_card hsub))
    have hq_le : subsetQuantile s ε δ ≤ m := (subsetQuantile_le_iff hs ε hδ0 hδ1).mpr hm_count
    have hM_le : -M ≤ subsetQuantile s ε δ := neg_le.mp (le_max_left _ _)
    linarith
  have hgt_right : ((s.filter fun i ↦ M < ε i).card : ℝ) ≤ δ * (s.card : ℝ) := by
    have hq_le : subsetQuantile s ε (1 - δ) ≤ M := le_max_right _ _
    have hcount : (1 - δ) * (s.card : ℝ) ≤ ((s.filter fun i ↦ ε i ≤ M).card : ℝ) :=
      (subsetQuantile_le_iff hs ε h1δ0 h1δ1).mp hq_le
    have hsum : (s.filter fun i ↦ ε i ≤ M).card + (s.filter fun i ↦ M < ε i).card = s.card := by
      simpa only [not_le] using Finset.card_filter_add_card_filter_not (s := s)
        (p := fun i ↦ ε i ≤ M)
    have hsumR : ((s.filter fun i ↦ ε i ≤ M).card : ℝ) +
        ((s.filter fun i ↦ M < ε i).card : ℝ) = (s.card : ℝ) := by
      exact_mod_cast hsum
    linarith
  have hbad_sub : (s.filter fun i ↦ ¬ (|ε i| ≤ M)) ⊆
      (s.filter fun i ↦ ε i < -M) ∪ (s.filter fun i ↦ M < ε i) := by
    intro i hi
    simp only [Finset.mem_union, Finset.mem_filter, not_le] at hi ⊢
    rcases lt_abs.mp hi.2 with hpos | hneg
    · exact Or.inr ⟨hi.1, hpos⟩
    · exact Or.inl ⟨hi.1, by linarith⟩
  have hbad_card : ((s.filter fun i ↦ ¬ (|ε i| ≤ M)).card : ℝ) < 2 * δ * (s.card : ℝ) := by
    have hle_nat : (s.filter fun i ↦ ¬ (|ε i| ≤ M)).card ≤
        (s.filter fun i ↦ ε i < -M).card + (s.filter fun i ↦ M < ε i).card :=
      (Finset.card_le_card hbad_sub).trans (Finset.card_union_le _ _)
    have hleR : ((s.filter fun i ↦ ¬ (|ε i| ≤ M)).card : ℝ) ≤
        ((s.filter fun i ↦ ε i < -M).card : ℝ) + ((s.filter fun i ↦ M < ε i).card : ℝ) := by
      exact_mod_cast hle_nat
    linarith
  have hgood_sum : (s.filter fun i ↦ |ε i| ≤ M).card +
      (s.filter fun i ↦ ¬ (|ε i| ≤ M)).card = s.card :=
    Finset.card_filter_add_card_filter_not (s := s) (p := fun i ↦ |ε i| ≤ M)
  have hgoodR : ((s.filter fun i ↦ |ε i| ≤ M).card : ℝ) +
      ((s.filter fun i ↦ ¬ (|ε i| ≤ M)).card : ℝ) = (s.card : ℝ) := by
    exact_mod_cast hgood_sum
  have hp_le : p * (s.card : ℝ) ≤ (1 - 2 * δ) * (s.card : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) hs_pos.le
  linarith

/-- Under `IsAssumpIQRBounded`, every interior `p`-quantile of the absolute good errors `|ε_i|`
(`i ∈ ζ n`) is bounded in probability. -/
theorem IsAssumpIQRBounded.boundedInProb_abs {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} {ε : (n : ℕ) → Ω n → Fin n → ℝ} {ζ : (n : ℕ) → Finset (Fin n)}
    (h : IsAssumpIQRBounded P ε ζ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    BoundedInProb P (fun n ω ↦ subsetQuantile (ζ n) (fun i ↦ |ε n ω i|) p) := by
  let δ : ℝ := (1 - p) / 2
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by dsimp [δ]; linarith
  have h1δ0 : 0 < 1 - δ := by dsimp [δ]; linarith
  have h1δ1 : 1 - δ < 1 := by linarith
  have hsum : BoundedInProb P (fun n ω ↦
      |subsetQuantile (ζ n) (ε n ω) δ| + |subsetQuantile (ζ n) (ε n ω) (1 - δ)|) := by
    have hL : BoundedInProb P (fun n ω ↦ |subsetQuantile (ζ n) (ε n ω) δ|) :=
      (h δ hδ0 hδ1).mono_abs (fun _ _ ↦ by rw [abs_abs])
    have hR : BoundedInProb P (fun n ω ↦ |subsetQuantile (ζ n) (ε n ω) (1 - δ)|) :=
      (h (1 - δ) h1δ0 h1δ1).mono_abs (fun _ _ ↦ by rw [abs_abs])
    exact hL.add hR
  refine hsum.mono_abs fun n ω ↦ ?_
  by_cases hζ : (ζ n).Nonempty
  · have hnn := subsetQuantile_abs_nonneg hζ (ε n ω) hp0 hp1
    have hle := subsetQuantile_abs_le hζ (ε n ω) hp0 hp1 hδ0 (by dsimp [δ]; linarith)
    rw [abs_of_nonneg hnn]
    have hmax : max (-subsetQuantile (ζ n) (ε n ω) δ) (subsetQuantile (ζ n) (ε n ω) (1 - δ)) ≤
        |subsetQuantile (ζ n) (ε n ω) δ| + |subsetQuantile (ζ n) (ε n ω) (1 - δ)| := by
      refine max_le ?_ ?_
      · linarith [neg_le_abs (subsetQuantile (ζ n) (ε n ω) δ),
          abs_nonneg (subsetQuantile (ζ n) (ε n ω) (1 - δ))]
      · linarith [le_abs_self (subsetQuantile (ζ n) (ε n ω) (1 - δ)),
          abs_nonneg (subsetQuantile (ζ n) (ε n ω) δ)]
    exact hle.trans (hmax.trans (le_abs_self _))
  · simp [subsetQuantile_apply, hζ]

/-- Under `IsAssumpIQRBounded` and `IsContaminationIndexSeq ζ lam`, the full-sample `p`-quantile
`sampleQuantile (ε n ω) p` is bounded in probability whenever `1 - lam < p < lam`. -/
theorem IsAssumpIQRBounded.boundedInProb_sampleQuantile {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    {ε : (n : ℕ) → Ω n → Fin n → ℝ} {ζ : (n : ℕ) → Finset (Fin n)} {lam p : ℝ}
    (h : IsAssumpIQRBounded P ε ζ) (hζ : IsContaminationIndexSeq ζ lam)
    (hp_lo : 1 - lam < p) (hp_hi : p < lam) :
    BoundedInProb P (fun n ω ↦ sampleQuantile (ε n ω) p) := by
  have hp0 : 0 < p := by linarith [hζ.lam_le_one]
  have hp1 : p < 1 := by linarith [hζ.lam_le_one]
  let lam' : ℝ := (max (1 - p) p + lam) / 2
  have h1p_lt : 1 - p < lam := by linarith
  have hlam'_lo : max (1 - p) p < lam' := by dsimp [lam']; linarith [max_lt h1p_lt hp_hi]
  have hlam'_hi : lam' < lam := by dsimp [lam']; linarith [max_lt h1p_lt hp_hi]
  have hlam'_pos : 0 < lam' := (lt_of_le_of_lt (le_max_right _ _) hlam'_lo).trans' hp0
  let qL : ℝ := 1 - (1 - p) / lam'
  let qU : ℝ := p / lam'
  have hqL0 : 0 < qL := by
    dsimp [qL]
    rw [sub_pos, div_lt_one hlam'_pos]
    exact (le_max_left _ _).trans_lt hlam'_lo
  have hqL1 : qL < 1 := by
    dsimp [qL]
    linarith [div_pos (sub_pos.mpr hp1) hlam'_pos]
  have hqU0 : 0 < qU := div_pos hp0 hlam'_pos
  have hqU1 : qU < 1 := by
    dsimp [qU]
    rw [div_lt_one hlam'_pos]
    exact (le_max_right _ _).trans_lt hlam'_lo
  have hB_L := h qL hqL0 hqL1
  have hB_U := h qU hqU0 hqU1
  have hev_ratio : ∀ᶠ n in atTop, lam' ≤ ((ζ n).card : ℝ) / (n : ℝ) :=
    hζ.tendsto_ratio.eventually (le_mem_nhds hlam'_hi)
  have hev_ne := hζ.eventually_nonempty
  intro r hr
  obtain ⟨M₁, hM₁, hev₁⟩ := hB_L (r / 2) (half_pos hr)
  obtain ⟨M₂, hM₂, hev₂⟩ := hB_U (r / 2) (half_pos hr)
  refine ⟨M₁ + M₂, add_pos hM₁ hM₂, ?_⟩
  filter_upwards [hev_ne, hev_ratio, hev₁, hev₂] with n hn_ne hn_rat hn₁ hn₂
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    obtain ⟨i, _⟩ := hn_ne
    exact Nat.cast_pos.mpr (Fin.pos i)
  have hs_pos : (0 : ℝ) < ((ζ n).card : ℝ) := Nat.cast_pos.mpr hn_ne.card_pos
  have hdiv : (n : ℝ) / ((ζ n).card : ℝ) ≤ lam'⁻¹ := by
    rw [← one_div, div_le_div_iff₀ hs_pos hlam'_pos, one_mul, mul_comm]
    exact (le_div_iff₀ hn_pos).mp hn_rat
  have hqL_le : qL ≤ 1 - (1 - p) * (n : ℝ) / ((ζ n).card : ℝ) := by
    dsimp [qL]
    have hm : (1 - p) * ((n : ℝ) / ((ζ n).card : ℝ)) ≤ (1 - p) * lam'⁻¹ :=
      mul_le_mul_of_nonneg_left hdiv (sub_pos.mpr hp1).le
    linarith [show (1 - p) * (n : ℝ) / ((ζ n).card : ℝ) =
        (1 - p) * ((n : ℝ) / ((ζ n).card : ℝ)) by ring,
      show (1 - p) / lam' = (1 - p) * lam'⁻¹ by ring]
  have hqU_ge : p * (n : ℝ) / ((ζ n).card : ℝ) ≤ qU := by
    dsimp [qU]
    have hm : p * ((n : ℝ) / ((ζ n).card : ℝ)) ≤ p * lam'⁻¹ :=
      mul_le_mul_of_nonneg_left hdiv hp0.le
    linarith [show p * (n : ℝ) / ((ζ n).card : ℝ) = p * ((n : ℝ) / ((ζ n).card : ℝ)) by ring,
      show p / lam' = p * lam'⁻¹ by ring]
  have hlo (ω : Ω n) := subsetQuantile_le_sampleQuantile hn_ne (ε n ω) hp0 hp1 hqL0 hqL_le
  have hhi (ω : Ω n) := sampleQuantile_le_subsetQuantile hn_ne (ε n ω) hp0 hp1 hqU1 hqU_ge
  refine (measure_mono fun ω hω ↦ ?_).trans
    ((measure_union_le _ _).trans ((add_le_add hn₁ hn₂).trans_eq ?_))
  · rw [mem_ofPred_eq] at hω
    by_contra hmem
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hmem
    have hL' := (abs_le.mp hmem.1).1
    have hU' := (abs_le.mp hmem.2).2
    have hloω := hlo ω
    have hhiω := hhi ω
    have habs : |sampleQuantile (ε n ω) p| ≤ M₁ + M₂ :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  · rw [← ENNReal.ofReal_add (half_pos hr).le (half_pos hr).le, add_halves]

end DeterministicQuantileInequalities

/-! ### Subset empirical CDF and uniform convergence in probability -/

section SubsetCdfConvergence

/-- Empirical cumulative distribution function restricted to `s : Finset (Fin n)`, guarded at
empty `s` by `0`. -/
def subsetCdf {n : ℕ} (s : Finset (Fin n)) (ε : Fin n → ℝ) (t : ℝ) : ℝ :=
  (s.card : ℝ)⁻¹ * ∑ i ∈ s, if ε i ≤ t then 1 else 0

/-- Function-level unfolding of `Papers.arxiv_2502_09145.subsetCdf`. -/
theorem subsetCdf_def {n : ℕ} (s : Finset (Fin n)) (ε : Fin n → ℝ) :
    subsetCdf s ε = fun t ↦ (s.card : ℝ)⁻¹ * ∑ i ∈ s, if ε i ≤ t then 1 else 0 := rfl

/-- Pointwise evaluation of `Papers.arxiv_2502_09145.subsetCdf`. -/
@[simp, grind =]
theorem subsetCdf_apply {n : ℕ} (s : Finset (Fin n)) (ε : Fin n → ℝ) (t : ℝ) :
    subsetCdf s ε t = (s.card : ℝ)⁻¹ * ∑ i ∈ s, if ε i ≤ t then 1 else 0 := rfl

/-- Filtered-cardinality ratio form of `Papers.arxiv_2502_09145.subsetCdf`. -/
theorem subsetCdf_eq_div_card {n : ℕ} (s : Finset (Fin n)) (ε : Fin n → ℝ) (t : ℝ) :
    subsetCdf s ε t = ((s.filter fun i ↦ ε i ≤ t).card : ℝ) / (s.card : ℝ) := by
  rw [subsetCdf_apply, Finset.sum_boole, mul_comm, ← div_eq_mul_inv]

/-- Bridge between `Papers.arxiv_2502_09145.subsetCdf` and
`ProbabilityTheory.empiricalCdfOfFintype` on
a nonempty subset `s`. -/
theorem subsetCdf_eq_empiricalCdfOfFintype {n : ℕ} (s : Finset (Fin n)) [Nonempty s]
    (ε : Fin n → ℝ) (t : ℝ) :
    subsetCdf s ε t = empiricalCdfOfFintype (fun i : s ↦ ε i.1) t := by
  classical
  rw [subsetCdf_apply, empiricalCdfOfFintype_apply, Fintype.card_coe]
  congr 1
  rw [← Finset.sum_coe_sort s (fun i ↦ if ε i ≤ t then (1 : ℝ) else 0)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : ε i.1 ≤ t <;> simp [hi]

/-- Monotonicity of `Papers.arxiv_2502_09145.subsetCdf s ε`. -/
theorem subsetCdf_monotone {n : ℕ} (s : Finset (Fin n)) (ε : Fin n → ℝ) :
    Monotone (subsetCdf s ε) := by
  intro a b hab
  rw [subsetCdf_apply, subsetCdf_apply]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg _))
  by_cases ha : ε i ≤ a
  · simp [ha, ha.trans hab]
  · by_cases hb : ε i ≤ b <;> simp [ha, hb]

/-- Nonnegativity of `Papers.arxiv_2502_09145.subsetCdf s ε t`. -/
theorem subsetCdf_nonneg {n : ℕ} (s : Finset (Fin n)) (ε : Fin n → ℝ) (t : ℝ) :
    0 ≤ subsetCdf s ε t := by
  rw [subsetCdf_apply]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun i _ ↦ ?_)
  split_ifs <;> norm_num

/-- Upper bound `subsetCdf s ε t ≤ 1`. -/
theorem subsetCdf_le_one {n : ℕ} (s : Finset (Fin n)) (ε : Fin n → ℝ) (t : ℝ) :
    subsetCdf s ε t ≤ 1 := by
  rw [subsetCdf_eq_div_card]
  rcases eq_or_ne s.card 0 with h0 | hne
  · simp [h0]
  · exact div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (Nat.cast_nonneg _)

/-- Range `[0, 1]` membership of `Papers.arxiv_2502_09145.subsetCdf s ε t`. -/
theorem subsetCdf_mem_Icc {n : ℕ} (s : Finset (Fin n)) (ε : Fin n → ℝ) (t : ℝ) :
    subsetCdf s ε t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨subsetCdf_nonneg s ε t, subsetCdf_le_one s ε t⟩

/-- For nonempty `s`, `Papers.arxiv_2502_09145.subsetCdf s ε` satisfies `ProbabilityTheory.IsCdf`.
For nonempty `s`, `Papers.arxiv_2502_09145.subsetCdf s ε` satisfies `ProbabilityTheory.IsCdf`. -/
theorem isCdf_subsetCdf {n : ℕ} {s : Finset (Fin n)} (hs : s.Nonempty) (ε : Fin n → ℝ) :
    IsCdf (subsetCdf s ε) := by
  have : Nonempty s := Finset.Nonempty.coe_sort hs
  have heq : subsetCdf s ε = (empiricalCdfOfFintype (fun i : s ↦ ε i.1) : ℝ → ℝ) :=
    funext (subsetCdf_eq_empiricalCdfOfFintype s ε)
  rw [heq]
  exact isCdf_cdf _

/-- Equivalence `subsetQuantile s ε p ≤ x ↔ p ≤ subsetCdf s ε x` for nonempty `s` and
`p ∈ (0, 1)`. -/
theorem subsetQuantile_le_iff_subsetCdf {n : ℕ} {s : Finset (Fin n)} (hs : s.Nonempty)
    (ε : Fin n → ℝ) {p x : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    subsetQuantile s ε p ≤ x ↔ p ≤ subsetCdf s ε x := by
  have hs_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  rw [subsetQuantile_le_iff hs ε hp0 hp1, subsetCdf_eq_div_card, le_div_iff₀ hs_pos]

/-- Pointwise convergence in probability of `subsetCdf (ζ n) (ε n ω) t` to `cdf Q t` for
pairwise-independent identically distributed good errors with `(ζ n).card → ∞`. -/
theorem tendstoInProb_subsetCdf_pointwise {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ε : (n : ℕ) → Ω n → Fin n → ℝ} {ζ : (n : ℕ) → Finset (Fin n)} {Q : Measure ℝ}
    [IsProbabilityMeasure Q]
    (hζ_card : Tendsto (fun n ↦ (ζ n).card) atTop atTop)
    (hindep : ∀ n, iIndepFun (fun (i : ζ n) ω ↦ ε n ω i.1) (P n))
    (hLaw : ∀ n (i : ζ n), HasLaw (fun ω ↦ ε n ω i.1) Q (P n)) (t : ℝ) :
    TendstoInProb P (fun n ω ↦ subsetCdf (ζ n) (ε n ω) t) (cdf Q t) := by
  intro η hη
  have hbound : ∀ᶠ n in atTop,
      P n {ω | η ≤ |subsetCdf (ζ n) (ε n ω) t - cdf Q t|} ≤
        ENNReal.ofReal ((4 * ((ζ n).card : ℝ) * η ^ 2)⁻¹) := by
    filter_upwards [hζ_card.eventually (eventually_ge_atTop 1)] with n hn1
    have hs : (ζ n).Nonempty := Finset.card_pos.mp hn1
    have : Nonempty (ζ n) := Finset.Nonempty.coe_sort hs
    let X' : ζ n → Ω n → ℝ := fun i ↦ (hLaw n i).aemeasurable.mk (fun ω ↦ ε n ω i.1)
    have hX'_meas : ∀ i : ζ n, Measurable (X' i) := fun i ↦ (hLaw n i).aemeasurable.measurable_mk
    have hX'_ae : ∀ i : ζ n, (fun ω ↦ ε n ω i.1) =ᵐ[P n] X' i :=
      fun i ↦ (hLaw n i).aemeasurable.ae_eq_mk
    have hX'_map : ∀ i : ζ n, (P n).map (X' i) = Q := fun i ↦
      (Measure.map_congr (hX'_ae i).symm).trans (hLaw n i).map_eq
    have hX'_indep : Pairwise fun i j : ζ n ↦ IndepFun (X' i) (X' j) (P n) :=
      fun _ _ hij ↦ ((hindep n).congr hX'_ae).indepFun hij
    have hcdf_ae : (fun ω ↦ subsetCdf (ζ n) (ε n ω) t) =ᵐ[P n]
        (fun ω ↦ empiricalCdfOfFintype (fun i : ζ n ↦ X' i ω) t) := by
      have hall : ∀ᵐ ω ∂(P n), ∀ i : ζ n, ε n ω i.1 = X' i ω :=
        ae_all_iff.mpr hX'_ae
      filter_upwards [hall] with ω hω
      rw [subsetCdf_eq_empiricalCdfOfFintype (ζ n),
        show (fun i : ζ n ↦ ε n ω i.1) = fun i : ζ n ↦ X' i ω from funext hω]
    let E' : Ω n → ℝ := fun ω ↦ empiricalCdfOfFintype (fun i : ζ n ↦ X' i ω) t
    have hE'_memLp : MemLp E' 2 (P n) := memLp_empiricalCdfOfFintype hX'_meas t
    have hE'_mean : (P n)[E'] = cdf Q t := integral_empiricalCdfOfFintype hX'_meas hX'_map t
    have hE'_var : Var[E'; P n] ≤ 1 / (4 * ((ζ n).card : ℝ)) := by
      simpa only [Fintype.card_coe] using
        variance_empiricalCdfOfFintype_le hX'_meas hX'_map hX'_indep t
    have hcheb := meas_ge_le_variance_div_sq hE'_memLp hη
    rw [hE'_mean] at hcheb
    have hmeas_eq : P n {ω | η ≤ |subsetCdf (ζ n) (ε n ω) t - cdf Q t|} =
        P n {ω | η ≤ |E' ω - cdf Q t|} := by
      refine measure_congr ?_
      filter_upwards [hcdf_ae] with ω hω
      simp only [E', hω]
    rw [hmeas_eq]
    refine hcheb.trans (ENNReal.ofReal_le_ofReal ?_)
    have hdiv_le : Var[E'; P n] / η ^ 2 ≤ (1 / (4 * ((ζ n).card : ℝ))) / η ^ 2 :=
      div_le_div_of_nonneg_right hE'_var (sq_nonneg η)
    exact hdiv_le.trans_eq (by ring)
  have hlim_real : Tendsto (fun n ↦ (4 * ((ζ n).card : ℝ) * η ^ 2)⁻¹) atTop (𝓝 0) := by
    have hcard_real : Tendsto (fun n ↦ ((ζ n).card : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hζ_card
    have hmul : Tendsto (fun n ↦ 4 * ((ζ n).card : ℝ) * η ^ 2) atTop atTop :=
      (hcard_real.const_mul_atTop (by positivity : (0 : ℝ) < 4)).atTop_mul_const (sq_pos_of_pos hη)
    exact tendsto_inv_atTop_zero.comp hmul
  have hlim_enn : Tendsto (fun n ↦ ENNReal.ofReal ((4 * ((ζ n).card : ℝ) * η ^ 2)⁻¹))
      atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hlim_real
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_enn
    (Eventually.of_forall fun _ ↦ bot_le) hbound

/-- Uniform Pólya convergence in probability of `kolmogorovCdfDist (subsetCdf (ζ n) (ε n ω)) F`
to `0`. -/
theorem tendstoInProb_kolmogorovCdfDist_subsetCdf {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ε : (n : ℕ) → Ω n → Fin n → ℝ} {ζ : (n : ℕ) → Finset (Fin n)} {F : ℝ → ℝ}
    {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hF : IsCdf F) (hF_cont : Continuous F) (hQF : ∀ x, cdf Q x = F x)
    (hζ_card : Tendsto (fun n ↦ (ζ n).card) atTop atTop)
    (hindep : ∀ n, iIndepFun (fun (i : ζ n) ω ↦ ε n ω i.1) (P n))
    (hLaw : ∀ n (i : ζ n), HasLaw (fun ω ↦ ε n ω i.1) Q (P n)) :
    TendstoInProb P (fun n ω ↦ kolmogorovCdfDist (subsetCdf (ζ n) (ε n ω)) F) 0 := by
  intro r hr
  let η : ℝ := r / 3
  have hη : 0 < η := by positivity
  obtain ⟨m, t, hgrid⟩ := exists_kolmogorovCdfDist_grid_bound hF.monotone hF_cont
    hF.tendsto_atBot hF.tendsto_atTop hη
  have hpt : ∀ k : Fin (m + 2),
      Tendsto (fun n ↦ P n {ω | η ≤ |subsetCdf (ζ n) (ε n ω) (t k) - F (t k)|})
        atTop (𝓝 0) := fun k ↦ by
    simpa only [hQF] using tendstoInProb_subsetCdf_pointwise hζ_card hindep hLaw (t k) η hη
  have hsum : Tendsto
      (fun n ↦ ∑ k : Fin (m + 2), P n {ω | η ≤ |subsetCdf (ζ n) (ε n ω) (t k) - F (t k)|})
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun k _ ↦ hpt k
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ bot_le)
    fun n ↦ (measure_mono fun ω hω ↦ ?_).trans (measure_biUnion_finset_le Finset.univ _)
  simp only [mem_ofPred_eq, sub_zero, mem_iUnion, Finset.mem_univ, exists_true_left] at hω ⊢
  have hnonneg : 0 ≤ kolmogorovCdfDist (subsetCdf (ζ n) (ε n ω)) F := by
    rw [kolmogorovCdfDist_def]
    exact Real.sSup_nonneg (by rintro _ ⟨x, rfl⟩; exact abs_nonneg _)
  rw [abs_of_nonneg hnonneg] at hω
  by_contra! hlt
  have hsup := hgrid (subsetCdf (ζ n) (ε n ω)) (subsetCdf_monotone (ζ n) (ε n ω))
    (subsetCdf_mem_Icc (ζ n) (ε n ω)) fun k ↦ (hlt k).le
  dsimp [η] at hsup
  linarith

/-- Uniform supremum convergence in probability `sup_t |subsetCdf (ζ n) (ε n ω) t - F t| → 0`. -/
theorem tendstoInProb_sup_subsetCdf_sub_cdf {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ε : (n : ℕ) → Ω n → Fin n → ℝ} {ζ : (n : ℕ) → Finset (Fin n)} {F : ℝ → ℝ}
    {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hF : IsCdf F) (hF_cont : Continuous F) (hQF : ∀ x, cdf Q x = F x)
    (hζ_card : Tendsto (fun n ↦ (ζ n).card) atTop atTop)
    (hindep : ∀ n, iIndepFun (fun (i : ζ n) ω ↦ ε n ω i.1) (P n))
    (hLaw : ∀ n (i : ζ n), HasLaw (fun ω ↦ ε n ω i.1) Q (P n)) :
    TendstoInProb P (fun n ω ↦ sSup (Set.range fun t : ℝ ↦ |subsetCdf (ζ n) (ε n ω) t - F t|))
      0 := by
  simp_rw [← kolmogorovCdfDist_def]
  exact tendstoInProb_kolmogorovCdfDist_subsetCdf hF hF_cont hQF hζ_card hindep hLaw

end SubsetCdfConvergence

/-! ### Contaminated quantile convergence and MAD consistency equation -/

section ContaminatedQuantileConvergence

private lemma tendstoInProb_const_seq {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) {a : ℕ → ℝ} {c : ℝ} (ha : Tendsto a atTop (𝓝 c)) :
    TendstoInProb P (fun n _ ↦ a n) c := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_const_nhds
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [ha.eventually (Metric.ball_mem_nhds c hε)] with n hn
  have hemp : {ω : Ω n | ε ≤ |a n - c|} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    simpa [Real.dist_eq] using hn
  rw [hemp, measure_empty]

private lemma tendstoInProb_subsetCdf_add_outliers {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} {ε : (n : ℕ) → Ω n → Fin n → ℝ}
    {ζ : (n : ℕ) → Finset (Fin n)} {F : ℝ → ℝ} {lam ϱ : ℝ}
    (hζ : IsContaminationIndexSeq ζ lam)
    (h_cdf : ∀ x : ℝ, TendstoInProb P (fun n ω ↦ subsetCdf (ζ n) (ε n ω) x) (F x))
    (h_out : ∀ M : ℝ, Tendsto (fun n ↦ P n {ω | ∃ j ∉ ζ n, |ε n ω j| ≤ M}) atTop (𝓝 0))
    (h_left : TendstoInProb P (fun n ω ↦
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ \ ζ n, if ε n ω j < 0 then (1 : ℝ) else 0) ϱ)
    (x : ℝ) :
    TendstoInProb P (fun n ω ↦
      ((Finset.univ.filter fun i ↦ ε n ω i ≤ x).card : ℝ) / (n : ℝ)) (lam * F x + ϱ) := by
  let L : (n : ℕ) → Ω n → ℝ := fun n ω ↦
    (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ \ ζ n, if ε n ω j < 0 then (1 : ℝ) else 0
  let O : (n : ℕ) → Ω n → ℝ := fun n ω ↦
    (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ \ ζ n, if ε n ω j ≤ x then (1 : ℝ) else 0
  have hO : TendstoInProb P O ϱ := by
    intro η hη
    have hsum : Tendsto (fun n ↦
        P n {ω | ∃ j ∉ ζ n, |ε n ω j| ≤ |x|} + P n {ω | η ≤ |L n ω - ϱ|}) atTop (𝓝 0) := by
      simpa only [add_zero] using (h_out |x|).add (h_left η hη)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ bot_le)
      fun n ↦ (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
    rw [mem_ofPred_eq] at hω
    by_contra hmem
    simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_le] at hmem
    have hOL : O n ω = L n ω := by
      dsimp [O, L]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_not : j ∉ ζ n := (Finset.mem_sdiff.mp hj).2
      have hgt := hmem.1 j hj_not
      have hiff : ε n ω j ≤ x ↔ ε n ω j < 0 := by
        constructor
        · intro hle
          by_contra! hnn
          rw [abs_of_nonneg hnn] at hgt
          linarith [le_abs_self x]
        · intro hneg
          rw [abs_of_neg hneg] at hgt
          linarith [neg_le_abs x]
      simp [hiff]
    rw [hOL] at hω
    exact hmem.2.not_ge hω
  have hratio : TendstoInProb P (fun n _ ↦ ((ζ n).card : ℝ) / (n : ℝ)) lam :=
    tendstoInProb_const_seq P hζ.tendsto_ratio
  have hcomb : TendstoInProb P (fun n ω ↦
      ((ζ n).card : ℝ) / (n : ℝ) * subsetCdf (ζ n) (ε n ω) x + O n ω) (lam * F x + ϱ) :=
    (hratio.mul (h_cdf x)).add hO
  refine hcomb.congr' ?_
  filter_upwards [hζ.eventually_nonempty] with n hn_ne
  refine ae_of_all _ fun ω ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    obtain ⟨i, _⟩ := hn_ne
    exact Nat.cast_pos.mpr (Fin.pos i)
  have hs_pos : (0 : ℝ) < ((ζ n).card : ℝ) := Nat.cast_pos.mpr hn_ne.card_pos
  have hdisj : Disjoint (ζ n) (Finset.univ \ ζ n) := Finset.disjoint_sdiff
  have huniv : Finset.univ = ζ n ∪ (Finset.univ \ ζ n) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]
    exact em (i ∈ ζ n)
  have hcard_eq : (Finset.univ.filter fun i ↦ ε n ω i ≤ x).card =
      ((ζ n).filter fun i ↦ ε n ω i ≤ x).card +
        ((Finset.univ \ ζ n).filter fun i ↦ ε n ω i ≤ x).card := by
    conv_lhs => rw [huniv, Finset.filter_union]
    exact Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hcard_eqR : ((Finset.univ.filter fun i ↦ ε n ω i ≤ x).card : ℝ) =
      (((ζ n).filter fun i ↦ ε n ω i ≤ x).card : ℝ) +
        (((Finset.univ \ ζ n).filter fun i ↦ ε n ω i ≤ x).card : ℝ) := by
    exact_mod_cast hcard_eq
  dsimp only
  rw [subsetCdf_eq_div_card]
  dsimp [O]
  rw [Finset.sum_boole, inv_mul_eq_div]
  rw [div_mul_div_comm, mul_comm ((ζ n).card : ℝ) _, mul_div_mul_right _ _ hs_pos.ne']
  rw [← add_div, hcard_eqR]

/-- Convergence in probability of the contaminated `p`-quantile `sampleQuantile (ε n ω) p` to
`genInvCdf F ((p - ϱ) / lam)` under pointwise convergence of `subsetCdf`, diverging outliers,
and left-outlier proportion convergence. -/
theorem tendstoInProb_sampleQuantile_of_contaminated {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    {ε : (n : ℕ) → Ω n → Fin n → ℝ} {ζ : (n : ℕ) → Finset (Fin n)} {F : ℝ → ℝ}
    {lam ϱ p : ℝ}
    (hF : IsCdf F) (hF_cont : Continuous F) (hF_strict : StrictMonoOn F (F ⁻¹' Set.Ioo 0 1))
    (hζ : IsContaminationIndexSeq ζ lam)
    (h_cdf : ∀ x : ℝ, TendstoInProb P (fun n ω ↦ subsetCdf (ζ n) (ε n ω) x) (F x))
    (h_out : ∀ M : ℝ, Tendsto (fun n ↦ P n {ω | ∃ j ∉ ζ n, |ε n ω j| ≤ M}) atTop (𝓝 0))
    (h_left : TendstoInProb P (fun n ω ↦
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ \ ζ n, if ε n ω j < 0 then (1 : ℝ) else 0) ϱ)
    (hp0 : 0 < p) (hp1 : p < 1) (hu0 : 0 < (p - ϱ) / lam) (hu1 : (p - ϱ) / lam < 1) :
    TendstoInProb P (fun n ω ↦ sampleQuantile (ε n ω) p) (genInvCdf F ((p - ϱ) / lam)) := by
  let u : ℝ := (p - ϱ) / lam
  let q₀ : ℝ := genInvCdf F u
  have hFu : F q₀ = u := hF.apply_genInvCdf hF_cont hu0 hu1
  have hp_eq : lam * u + ϱ = p := by
    dsimp [u]; field_simp [hζ.lam_pos.ne']; ring
  intro δ hδ
  let x₁ : ℝ := q₀ - δ
  let x₂ : ℝ := q₀ + δ / 2
  have hx₁_lt : F x₁ < u := (hF.lt_genInvCdf_iff hu0 hu1).mp (by dsimp [x₁]; linarith)
  have hx₂_gt : u < F x₂ := by
    rcases eq_or_lt_of_le (hF.le_one x₂) with htop | hlt1
    · rw [htop]; exact hu1
    · have hu0' : 0 < u := hu0
      rw [← hFu] at hu0'
      have hx₂_pos : 0 < F x₂ := hu0'.trans_le (hF.monotone (by dsimp [x₂]; linarith))
      rw [← hFu]
      exact hF_strict ⟨by rw [hFu]; exact hu0, by rw [hFu]; exact hu1⟩ ⟨hx₂_pos, hlt1⟩
        (by dsimp [x₂]; linarith)
  let η₁ : ℝ := lam * (u - F x₁)
  let η₂ : ℝ := lam * (F x₂ - u)
  have hη₁ : 0 < η₁ := mul_pos hζ.lam_pos (sub_pos.mpr hx₁_lt)
  have hη₂ : 0 < η₂ := mul_pos hζ.lam_pos (sub_pos.mpr hx₂_gt)
  have hconv₁ := tendstoInProb_subsetCdf_add_outliers hζ h_cdf h_out h_left x₁ η₁ hη₁
  have hconv₂ := tendstoInProb_subsetCdf_add_outliers hζ h_cdf h_out h_left x₂ η₂ hη₂
  have hcomb : Tendsto (fun n ↦
      P n {ω | η₁ ≤ |((Finset.univ.filter fun i ↦ ε n ω i ≤ x₁).card : ℝ) / (n : ℝ) -
        (lam * F x₁ + ϱ)|} +
      P n {ω | η₂ ≤ |((Finset.univ.filter fun i ↦ ε n ω i ≤ x₂).card : ℝ) / (n : ℝ) -
        (lam * F x₂ + ϱ)|}) atTop (𝓝 0) := by
    simpa only [add_zero] using hconv₁.add hconv₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcomb
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hζ.eventually_nonempty] with n hn_ne
  have hn_nat : 0 < n := by
    obtain ⟨i, _⟩ := hn_ne
    exact Fin.pos i
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_nat
  refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
  rw [mem_ofPred_eq] at hω
  by_contra hmem
  simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hmem
  have hlo : q₀ - δ < sampleQuantile (ε n ω) p := by
    by_contra! hle
    have hcnt := (sampleQuantile_le_iff hn_nat (ε n ω) hp0 hp1).mp hle
    have hdiv : p ≤ ((Finset.univ.filter fun i ↦ ε n ω i ≤ x₁).card : ℝ) / (n : ℝ) :=
      (le_div_iff₀ hn_pos).mpr hcnt
    have hdiff := (abs_lt.mp hmem.1).2
    dsimp [η₁] at hdiff
    linarith
  have hhi : sampleQuantile (ε n ω) p ≤ x₂ := by
    rw [sampleQuantile_le_iff hn_nat (ε n ω) hp0 hp1, ← le_div_iff₀ hn_pos]
    have hdiff := (abs_lt.mp hmem.2).1
    dsimp [η₂] at hdiff
    linarith
  have hsub : |sampleQuantile (ε n ω) p - q₀| < δ := by
    rw [abs_lt]; constructor <;> [linarith; linarith [show x₂ < q₀ + δ by dsimp [x₂]; linarith]]
  exact hsub.not_ge hω

/-- Specialization of `tendstoInProb_sampleQuantile_of_contaminated` under
`IsAssumpScaleInconsistencySharp`. -/
theorem IsAssumpScaleInconsistencySharp.tendstoInProb_sampleQuantile {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ε : (n : ℕ) → Ω n → Fin n → ℝ} {ζ : (n : ℕ) → Finset (Fin n)} {F : ℝ → ℝ}
    {lam ϱ p : ℝ}
    (hζ : IsContaminationIndexSeq ζ lam)
    (h : IsAssumpScaleInconsistencySharp P ε ζ F lam ϱ)
    (hp0 : 0 < p) (hp1 : p < 1) (hu0 : 0 < (p - ϱ) / lam) (hu1 : (p - ϱ) / lam < 1) :
    TendstoInProb P (fun n ω ↦ sampleQuantile (ε n ω) p) (genInvCdf F ((p - ϱ) / lam)) := by
  rcases h with ⟨hF, hF_cont, hF_strict, ⟨Q, hQ, hQF, hindep, hLaw⟩, _, h_out, _, _, h_left⟩
  exact tendstoInProb_sampleQuantile_of_contaminated hF hF_cont hF_strict hζ
    (fun x ↦ by
      simpa only [hQF x] using tendstoInProb_subsetCdf_pointwise hζ.tendsto_card hindep hLaw x)
    h_out h_left hp0 hp1 hu0 hu1

/-- Folded cumulative distribution function `d ↦ F (c + d) - F (c - d)` for `d ≥ 0` and `0` for
`d < 0`, representing the distribution of `|X - c|` when `X ~ F`. -/
def foldedAbsCdf (F : ℝ → ℝ) (c d : ℝ) : ℝ :=
  if d < 0 then 0 else F (c + d) - F (c - d)

/-- Function-level unfolding of `Papers.arxiv_2502_09145.foldedAbsCdf`. -/
theorem foldedAbsCdf_def (F : ℝ → ℝ) (c : ℝ) :
    foldedAbsCdf F c = fun d ↦ if d < 0 then 0 else F (c + d) - F (c - d) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2502_09145.foldedAbsCdf`. -/
@[simp, grind =]
theorem foldedAbsCdf_apply (F : ℝ → ℝ) (c d : ℝ) :
    foldedAbsCdf F c d = if d < 0 then 0 else F (c + d) - F (c - d) := rfl

private lemma foldedAbsCdf_eq_max {F : ℝ → ℝ} (hF : Monotone F) (c d : ℝ) :
    foldedAbsCdf F c d = max (F (c + d) - F (c - d)) 0 := by
  rw [foldedAbsCdf_apply]
  split_ifs with hd
  · rw [max_eq_right (sub_nonpos.mpr (hF (by linarith)))]
  · rw [max_eq_left (sub_nonneg.mpr (hF (by linarith [not_lt.mp hd])))]

/-- Continuity of `Papers.arxiv_2502_09145.foldedAbsCdf F c` when `F` is continuous and monotone.
Continuity of `Papers.arxiv_2502_09145.foldedAbsCdf F c` when `F` is continuous and monotone. -/
theorem continuous_foldedAbsCdf {F : ℝ → ℝ} (hF_mono : Monotone F) (hF_cont : Continuous F)
    (c : ℝ) : Continuous (foldedAbsCdf F c) := by
  simp_rw [funext (foldedAbsCdf_eq_max hF_mono c)]
  fun_prop

/-- When `F` is a continuous cumulative distribution function,
`Papers.arxiv_2502_09145.foldedAbsCdf F c`
is a cumulative distribution function. -/
theorem IsCdf.foldedAbsCdf {F : ℝ → ℝ} (hF : IsCdf F) (hF_cont : Continuous F) (c : ℝ) :
    IsCdf (Papers.arxiv_2502_09145.foldedAbsCdf F c) := by
  have hmono : Monotone (Papers.arxiv_2502_09145.foldedAbsCdf F c) := by
    intro d₁ d₂ hd
    rw [foldedAbsCdf_eq_max hF.monotone, foldedAbsCdf_eq_max hF.monotone]
    exact max_le_max_right 0 (sub_le_sub (hF.monotone (by linarith)) (hF.monotone (by linarith)))
  have hcont : Continuous (Papers.arxiv_2502_09145.foldedAbsCdf F c) :=
    continuous_foldedAbsCdf hF.monotone hF_cont c
  refine ⟨hmono, fun d ↦ hcont.continuousWithinAt, ?_, ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with d hd
    rw [foldedAbsCdf_apply, ite_eq_left hd]
  · have htop : Tendsto (fun d : ℝ ↦ c + d) atTop atTop :=
      tendsto_const_nhds.add_atTop tendsto_id
    have hbot : Tendsto (fun d : ℝ ↦ c - d) atTop atBot := by
      simpa only [sub_eq_add_neg] using tendsto_const_nhds.add_atBot tendsto_neg_atTop_atBot
    have hlim : Tendsto (fun d : ℝ ↦ F (c + d) - F (c - d)) atTop (𝓝 (1 - 0)) :=
      (hF.tendsto_atTop.comp htop).sub (hF.tendsto_atBot.comp hbot)
    rw [sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with d hd
    rw [foldedAbsCdf_apply, ite_eq_right (not_lt.mpr hd)]

private lemma foldedAbsCdf_lt_of_lt {F : ℝ → ℝ} (hF : IsCdf F)
    (hF_strict : StrictMonoOn F (F ⁻¹' Set.Ioo 0 1)) {c d₁ d₂ : ℝ}
    (hc0 : 0 < F c) (hc1 : F c < 1) (hd₁ : 0 ≤ d₁) (hd : d₁ < d₂)
    (hd₂_lt : foldedAbsCdf F c d₂ < 1) :
    foldedAbsCdf F c d₁ < foldedAbsCdf F c d₂ := by
  have hd₂ : 0 ≤ d₂ := hd₁.trans hd.le
  rw [foldedAbsCdf_apply, ite_eq_right (not_lt.mpr hd₁),
    foldedAbsCdf_apply, ite_eq_right (not_lt.mpr hd₂)]
  rw [foldedAbsCdf_apply, ite_eq_right (not_lt.mpr hd₂)] at hd₂_lt
  by_cases htop : F (c + d₂) < 1
  · have h1_pos : 0 < F (c + d₁) := hc0.trans_le (hF.monotone (by linarith))
    have h1_lt : F (c + d₁) < 1 := (hF.monotone (by linarith)).trans_lt htop
    have h2_pos : 0 < F (c + d₂) := h1_pos.trans_le (hF.monotone (by linarith))
    have hF_lt : F (c + d₁) < F (c + d₂) :=
      hF_strict ⟨h1_pos, h1_lt⟩ ⟨h2_pos, htop⟩ (by linarith)
    linarith [hF.monotone (by linarith : c - d₂ ≤ c - d₁)]
  · have hpos_lo : 0 < F (c - d₂) := by
      by_contra! hle0
      have heq0 : F (c - d₂) = 0 := le_antisymm hle0 (hF.nonneg _)
      have heq1 : F (c + d₂) = 1 := le_antisymm (hF.le_one _) (not_lt.mp htop)
      linarith
    have h1_lt : F (c - d₁) < 1 := (hF.monotone (by linarith : c - d₁ ≤ c)).trans_lt hc1
    have h2_lt : F (c - d₂) < 1 := (hF.monotone (by linarith : c - d₂ ≤ c - d₁)).trans_lt h1_lt
    have h1_pos : 0 < F (c - d₁) := hpos_lo.trans_le (hF.monotone (by linarith : c - d₂ ≤ c - d₁))
    have hF_lt : F (c - d₂) < F (c - d₁) :=
      hF_strict ⟨hpos_lo, h2_lt⟩ ⟨h1_pos, h1_lt⟩ (by linarith)
    linarith [hF.monotone (by linarith : c + d₁ ≤ c + d₂)]

/-- Strict monotonicity of `foldedAbsCdf F c` on its interior range `(0, 1)` whenever `0 < F c < 1`
and `F` is strictly increasing on its interior range. -/
theorem strictMonoOn_foldedAbsCdf {F : ℝ → ℝ} (hF : IsCdf F)
    (hF_strict : StrictMonoOn F (F ⁻¹' Set.Ioo 0 1)) {c : ℝ}
    (hc0 : 0 < F c) (hc1 : F c < 1) :
    StrictMonoOn (foldedAbsCdf F c) (foldedAbsCdf F c ⁻¹' Set.Ioo 0 1) := by
  intro d₁ hd₁ d₂ hd₂ hd
  have hd₁_nn : 0 ≤ d₁ := by
    by_contra! hneg
    have h0 : foldedAbsCdf F c d₁ = 0 := by rw [foldedAbsCdf_apply, ite_eq_left hneg]
    exact hd₁.1.ne' h0
  exact foldedAbsCdf_lt_of_lt hF hF_strict hc0 hc1 hd₁_nn hd hd₂.2

/-- Existence and uniqueness of the positive MAD asymptotic solution `d > 0` to
`F (c + d) - F (c - d) = 1 / (2 * lam)` where `c = genInvCdf F ((1 / 2 - ϱ) / lam)`. -/
theorem existsUnique_mad_solution {F : ℝ → ℝ} (hF : IsCdf F) (hF_cont : Continuous F)
    (hF_strict : StrictMonoOn F (F ⁻¹' Set.Ioo 0 1)) {lam ϱ : ℝ}
    (hlam0 : 1 / 2 < lam) (hϱ0 : 0 ≤ ϱ) (hϱ1 : ϱ ≤ 1 - lam) :
    let c := genInvCdf F ((1 / 2 - ϱ) / lam)
    ∃! d : ℝ, 0 < d ∧ F (c + d) - F (c - d) = 1 / (2 * lam) := by
  intro c
  have hlam_pos : 0 < lam := by linarith
  have hu0 : 0 < (1 / 2 - ϱ) / lam := div_pos (by linarith) hlam_pos
  have hu1 : (1 / 2 - ϱ) / lam < 1 := (div_lt_one hlam_pos).mpr (by linarith)
  have hFc : F c = (1 / 2 - ϱ) / lam := hF.apply_genInvCdf hF_cont hu0 hu1
  have hc0 : 0 < F c := hFc ▸ hu0
  have hc1 : F c < 1 := hFc ▸ hu1
  have hv0 : 0 < 1 / (2 * lam) := by positivity
  have hv1 : 1 / (2 * lam) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hG : IsCdf (foldedAbsCdf F c) := IsCdf.foldedAbsCdf hF hF_cont c
  have hG_cont : Continuous (foldedAbsCdf F c) := continuous_foldedAbsCdf hF.monotone hF_cont c
  have hG_strict : StrictMonoOn (foldedAbsCdf F c) (foldedAbsCdf F c ⁻¹' Set.Ioo 0 1) :=
    strictMonoOn_foldedAbsCdf hF hF_strict hc0 hc1
  let d : ℝ := genInvCdf (foldedAbsCdf F c) (1 / (2 * lam))
  have hGd : foldedAbsCdf F c d = 1 / (2 * lam) := hG.apply_genInvCdf hG_cont hv0 hv1
  have hd_pos : 0 < d := by
    by_contra! hle
    rcases lt_or_eq_of_le hle with hneg | hd0
    · rw [foldedAbsCdf_apply, ite_eq_left hneg] at hGd; linarith
    · rw [hd0, foldedAbsCdf_apply, ite_eq_right (not_lt.mpr le_rfl), add_zero, sub_zero,
        sub_self] at hGd
      linarith
  have hd_eq : F (c + d) - F (c - d) = 1 / (2 * lam) := by
    rwa [foldedAbsCdf_apply, ite_eq_right (not_lt.mpr hd_pos.le)] at hGd
  refine ⟨d, ⟨hd_pos, hd_eq⟩, ?_⟩
  rintro d' ⟨hd'_pos, hd'_eq⟩
  have hGd' : foldedAbsCdf F c d' = 1 / (2 * lam) := by
    rw [foldedAbsCdf_apply, ite_eq_right (not_lt.mpr hd'_pos.le)]; exact hd'_eq
  exact hG_strict.injOn ⟨by rw [hGd']; exact hv0, by rw [hGd']; exact hv1⟩
    ⟨by rw [hGd]; exact hv0, by rw [hGd]; exact hv1⟩ (hGd'.trans hGd.symm)

/-- Identification of the `sInf` defining `consistencyFactorMAD` and `consistencyFactorMAD F lam ϱ`
with the unique positive solution `d` to `F (c + d) - F (c - d) = 1 / (2 * lam)`. -/
theorem consistencyFactorMAD_eq_div_of_mad_eq {F : ℝ → ℝ} (hF : IsCdf F) (hF_cont : Continuous F)
    (hF_strict : StrictMonoOn F (F ⁻¹' Set.Ioo 0 1)) {lam ϱ d : ℝ}
    (hlam0 : 1 / 2 < lam) (hϱ0 : 0 ≤ ϱ) (hϱ1 : ϱ ≤ 1 - lam)
    (hd_pos : 0 < d)
    (hd_eq : F (genInvCdf F ((1 / 2 - ϱ) / lam) + d) -
      F (genInvCdf F ((1 / 2 - ϱ) / lam) - d) = 1 / (2 * lam)) :
    let c := genInvCdf F ((1 / 2 - ϱ) / lam)
    sInf {d' : ℝ | 0 ≤ d' ∧ 1 / (2 * lam) ≤ F (c + d') - F (c - d')} = d ∧
      consistencyFactorMAD F lam ϱ = d / stdNormalQuantile (3 / 4) := by
  intro c
  have hlam_pos : 0 < lam := by linarith
  have hu0 : 0 < (1 / 2 - ϱ) / lam := div_pos (by linarith) hlam_pos
  have hu1 : (1 / 2 - ϱ) / lam < 1 := (div_lt_one hlam_pos).mpr (by linarith)
  have hFc : F c = (1 / 2 - ϱ) / lam := hF.apply_genInvCdf hF_cont hu0 hu1
  have hc0 : 0 < F c := hFc ▸ hu0
  have hc1 : F c < 1 := hFc ▸ hu1
  have hv0 : 0 < 1 / (2 * lam) := by positivity
  have hv1 : 1 / (2 * lam) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hG : IsCdf (foldedAbsCdf F c) := IsCdf.foldedAbsCdf hF hF_cont c
  have hG_strict : StrictMonoOn (foldedAbsCdf F c) (foldedAbsCdf F c ⁻¹' Set.Ioo 0 1) :=
    strictMonoOn_foldedAbsCdf hF hF_strict hc0 hc1
  have hGd : foldedAbsCdf F c d = 1 / (2 * lam) := by
    rw [foldedAbsCdf_apply, ite_eq_right (not_lt.mpr hd_pos.le)]; exact hd_eq
  have hd_gen : genInvCdf (foldedAbsCdf F c) (1 / (2 * lam)) = d := by
    have hcont := continuous_foldedAbsCdf hF.monotone hF_cont c
    have hG_eq := hG.apply_genInvCdf hcont hv0 hv1
    exact hG_strict.injOn ⟨by rw [hG_eq]; exact hv0, by rw [hG_eq]; exact hv1⟩
      ⟨by rw [hGd]; exact hv0, by rw [hGd]; exact hv1⟩ (hG_eq.trans hGd.symm)
  have hset : {d' : ℝ | 0 ≤ d' ∧ 1 / (2 * lam) ≤ F (c + d') - F (c - d')} = Set.Ici d := by
    ext d'
    simp only [mem_ofPred_eq, mem_Ici]
    constructor
    · rintro ⟨hd'_nn, hd'_le⟩
      have hGd' : 1 / (2 * lam) ≤ foldedAbsCdf F c d' := by
        rwa [foldedAbsCdf_apply, ite_eq_right (not_lt.mpr hd'_nn)]
      rw [← hd_gen]
      exact (hG.genInvCdf_le_iff hv0 hv1).mpr hGd'
    · intro hle
      refine ⟨hd_pos.le.trans hle, ?_⟩
      rw [← hd_eq]
      exact sub_le_sub (hF.monotone (by linarith)) (hF.monotone (by linarith))
  have hsInf : sInf {d' : ℝ | 0 ≤ d' ∧ 1 / (2 * lam) ≤ F (c + d') - F (c - d')} = d := by
    rw [hset, csInf_Ici]
  refine ⟨hsInf, ?_⟩
  rw [consistencyFactorMAD_def]
  change normMADConst * sInf {d' : ℝ | 0 ≤ d' ∧ 1 / (2 * lam) ≤ F (c + d') - F (c - d')} =
    d / stdNormalQuantile (3 / 4)
  rw [hsInf, normMADConst_def, inv_mul_eq_div]

/-- Expression of `consistencyFactorMAD F lam ϱ` via `genInvCdf (foldedAbsCdf F c) (1 / (2 * lam))`
where `c = genInvCdf F ((1 / 2 - ϱ) / lam)`. -/
theorem consistencyFactorMAD_eq_genInvCdf_foldedAbsCdf {F : ℝ → ℝ} (hF : IsCdf F)
    (hF_cont : Continuous F) (hF_strict : StrictMonoOn F (F ⁻¹' Set.Ioo 0 1)) {lam ϱ : ℝ}
    (hlam0 : 1 / 2 < lam) (hϱ0 : 0 ≤ ϱ) (hϱ1 : ϱ ≤ 1 - lam) :
    consistencyFactorMAD F lam ϱ =
      genInvCdf (foldedAbsCdf F (genInvCdf F ((1 / 2 - ϱ) / lam))) (1 / (2 * lam)) /
        stdNormalQuantile (3 / 4) := by
  obtain ⟨d, ⟨hd_pos, hd_eq⟩, _⟩ :=
    existsUnique_mad_solution hF hF_cont hF_strict hlam0 hϱ0 hϱ1
  have hdiv := (consistencyFactorMAD_eq_div_of_mad_eq hF hF_cont hF_strict hlam0 hϱ0 hϱ1
    hd_pos hd_eq).2
  have hlam_pos : 0 < lam := by linarith
  have hu0 : 0 < (1 / 2 - ϱ) / lam := div_pos (by linarith) hlam_pos
  have hu1 : (1 / 2 - ϱ) / lam < 1 := (div_lt_one hlam_pos).mpr (by linarith)
  have hFc : F (genInvCdf F ((1 / 2 - ϱ) / lam)) = (1 / 2 - ϱ) / lam :=
    hF.apply_genInvCdf hF_cont hu0 hu1
  have hG := IsCdf.foldedAbsCdf hF hF_cont (genInvCdf F ((1 / 2 - ϱ) / lam))
  have hG_cont := continuous_foldedAbsCdf hF.monotone hF_cont (genInvCdf F ((1 / 2 - ϱ) / lam))
  have hG_strict := strictMonoOn_foldedAbsCdf hF hF_strict
    (by rw [hFc]; exact hu0) (by rw [hFc]; exact hu1)
  have hv0 : 0 < 1 / (2 * lam) := by positivity
  have hv1 : 1 / (2 * lam) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hGd : foldedAbsCdf F (genInvCdf F ((1 / 2 - ϱ) / lam)) d = 1 / (2 * lam) := by
    rw [foldedAbsCdf_apply, ite_eq_right (not_lt.mpr hd_pos.le)]; exact hd_eq
  have hGq := hG.apply_genInvCdf hG_cont hv0 hv1
  have hd_gen : genInvCdf (foldedAbsCdf F (genInvCdf F ((1 / 2 - ϱ) / lam))) (1 / (2 * lam)) = d :=
    hG_strict.injOn ⟨by rw [hGq]; exact hv0, by rw [hGq]; exact hv1⟩
      ⟨by rw [hGd]; exact hv0, by rw [hGd]; exact hv1⟩ (hGq.trans hGd.symm)
  rw [hd_gen, hdiv]

private lemma tendstoInProb_subsetCdf_abs_sub {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} {ε : (n : ℕ) → Ω n → Fin n → ℝ}
    {ζ : (n : ℕ) → Finset (Fin n)} {F : ℝ → ℝ} {c lam : ℝ}
    {cHat : (n : ℕ) → Ω n → ℝ}
    (hF : IsCdf F) (hF_cont : Continuous F)
    (hζ : IsContaminationIndexSeq ζ lam)
    (hcHat : TendstoInProb P cHat c)
    (h_unif : TendstoInProb P (fun n ω ↦ kolmogorovCdfDist (subsetCdf (ζ n) (ε n ω)) F) 0)
    (t : ℝ) :
    TendstoInProb P (fun n ω ↦ subsetCdf (ζ n) (fun i ↦ |ε n ω i - cHat n ω|) t)
      (foldedAbsCdf F c t) := by
  classical
  rcases lt_or_ge t 0 with ht_neg | ht_nn
  · have heq : ∀ (n : ℕ) (ω : Ω n), subsetCdf (ζ n) (fun i ↦ |ε n ω i - cHat n ω|) t = 0 :=
        fun n ω ↦ by
      rw [subsetCdf_apply]
      have hzero : (∑ i ∈ ζ n, if |ε n ω i - cHat n ω| ≤ t then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ ite_eq_right (not_le.mpr (ht_neg.trans_le (abs_nonneg _)))
      rw [hzero, mul_zero]
    have hF0 : foldedAbsCdf F c t = 0 := by rw [foldedAbsCdf_apply, ite_eq_left ht_neg]
    simpa only [heq, hF0] using tendstoInProb_const P 0
  · intro η hη
    obtain ⟨δ₁, hδ₁, hcont₁⟩ := Metric.continuousAt_iff.mp (hF_cont.continuousAt (x := c + t))
      (η / 4) (by positivity)
    obtain ⟨δ₂, hδ₂, hcont₂⟩ := Metric.continuousAt_iff.mp (hF_cont.continuousAt (x := c - t))
      (η / 4) (by positivity)
    let δ : ℝ := min δ₁ δ₂ / 2
    have hδ : 0 < δ := by positivity
    have hsum : Tendsto (fun n ↦ P n {ω | δ ≤ |cHat n ω - c|} +
        P n {ω | η / 4 ≤ |kolmogorovCdfDist (subsetCdf (ζ n) (ε n ω)) F - 0|})
        atTop (𝓝 0) := by
      simpa only [add_zero] using (hcHat δ hδ).add (h_unif (η / 4) (by positivity))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [hζ.eventually_nonempty] with n hn_ne
    have hs_pos : (0 : ℝ) < ((ζ n).card : ℝ) := Nat.cast_pos.mpr hn_ne.card_pos
    refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
    rw [mem_ofPred_eq] at hω
    by_contra hmem
    simp only [mem_union, mem_ofPred_eq, not_or, not_le, sub_zero] at hmem
    have hkol_nonneg : 0 ≤ kolmogorovCdfDist (subsetCdf (ζ n) (ε n ω)) F := by
      rw [kolmogorovCdfDist_def]
      exact Real.sSup_nonneg (by rintro _ ⟨x, rfl⟩; exact abs_nonneg _)
    rw [abs_of_nonneg hkol_nonneg] at hmem
    have hbdd := bddAbove_range_abs_sub_of_Icc (subsetCdf_mem_Icc (ζ n) (ε n ω)) hF.mem_Icc
    have hpt (y : ℝ) : |subsetCdf (ζ n) (ε n ω) y - F y| < η / 4 :=
      (abs_sub_le_kolmogorovCdfDist hbdd y).trans_lt hmem.2
    let A := (ζ n).filter fun i ↦ ε n ω i ≤ cHat n ω + t
    let B := (ζ n).filter fun i ↦ ε n ω i < cHat n ω - t
    have hBA : B ⊆ A := fun i hi ↦ by
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, by linarith⟩
    have hfilt_eq : ((ζ n).filter fun i ↦ |ε n ω i - cHat n ω| ≤ t) = A \ B := by
      ext i
      simp only [A, B, Finset.mem_sdiff, Finset.mem_filter, abs_sub_le_iff]
      constructor
      · rintro ⟨hi, h1, h2⟩
        exact ⟨⟨hi, by linarith⟩, fun hlt ↦ by linarith [hlt.2]⟩
      · rintro ⟨⟨hi, hup⟩, hnot⟩
        refine ⟨hi, by linarith, ?_⟩
        by_contra! hlt
        exact hnot ⟨hi, by linarith⟩
    have hcard_abs : ((ζ n).filter fun i ↦ |ε n ω i - cHat n ω| ≤ t).card = A.card - B.card := by
      rw [hfilt_eq, Finset.card_sdiff_of_subset hBA]
    have hcard_absR : (((ζ n).filter fun i ↦ |ε n ω i - cHat n ω| ≤ t).card : ℝ) =
        (A.card : ℝ) - (B.card : ℝ) := by
      rw [hcard_abs, Nat.cast_sub (Finset.card_le_card hBA)]
    let L : ℝ := (B.card : ℝ) / ((ζ n).card : ℝ)
    have hsub_eq : subsetCdf (ζ n) (fun i ↦ |ε n ω i - cHat n ω|) t =
        subsetCdf (ζ n) (ε n ω) (cHat n ω + t) - L := by
      rw [subsetCdf_eq_div_card, hcard_absR, sub_div]
      congr 1
      rw [subsetCdf_eq_div_card]
    have hup_dist : dist (cHat n ω + t) (c + t) < δ₁ := by
      rw [Real.dist_eq, add_sub_add_right_eq_sub]
      exact hmem.1.trans_le ((div_le_self hδ₁.le (by norm_num)).trans'
        (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)))
    have hF_up := Real.dist_eq (F (cHat n ω + t)) (F (c + t)) ▸ hcont₁ hup_dist
    have hG_up := hpt (cHat n ω + t)
    have hup_bound : |subsetCdf (ζ n) (ε n ω) (cHat n ω + t) - F (c + t)| < η / 2 := by
      linarith [abs_sub_le (subsetCdf (ζ n) (ε n ω) (cHat n ω + t)) (F (cHat n ω + t)) (F (c + t))]
    have hL_lo_sub : (ζ n).filter (fun i ↦ ε n ω i ≤ c - t - δ) ⊆ B := fun i hi ↦ by
      rw [Finset.mem_filter] at hi ⊢
      have hc_lo : c - δ < cHat n ω := by linarith [(abs_lt.mp hmem.1).1]
      exact ⟨hi.1, by linarith⟩
    have hL_hi_sub : B ⊆ (ζ n).filter (fun i ↦ ε n ω i ≤ c - t + δ) := fun i hi ↦ by
      rw [Finset.mem_filter] at hi ⊢
      have hc_hi : cHat n ω < c + δ := by linarith [(abs_lt.mp hmem.1).2]
      exact ⟨hi.1, by linarith⟩
    have hL_lo : subsetCdf (ζ n) (ε n ω) (c - t - δ) ≤ L := by
      rw [subsetCdf_eq_div_card]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hL_lo_sub)) hs_pos.le
    have hL_hi : L ≤ subsetCdf (ζ n) (ε n ω) (c - t + δ) := by
      rw [subsetCdf_eq_div_card]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hL_hi_sub)) hs_pos.le
    have hd_lt₂ : δ < δ₂ := by
      dsimp [δ]
      linarith [min_le_right δ₁ δ₂]
    have hF_lo_dist : dist (c - t - δ) (c - t) < δ₂ := by
      rw [Real.dist_eq, show c - t - δ - (c - t) = -δ by ring, abs_neg, abs_of_pos hδ]
      exact hd_lt₂
    have hF_hi_dist : dist (c - t + δ) (c - t) < δ₂ := by
      rw [Real.dist_eq, show c - t + δ - (c - t) = δ by ring, abs_of_pos hδ]
      exact hd_lt₂
    have hF_lo := (abs_lt.mp (Real.dist_eq (F (c - t - δ)) (F (c - t)) ▸ hcont₂ hF_lo_dist)).1
    have hF_hi := (abs_lt.mp (Real.dist_eq (F (c - t + δ)) (F (c - t)) ▸ hcont₂ hF_hi_dist)).2
    have hG_lo := (abs_lt.mp (hpt (c - t - δ))).1
    have hG_hi := (abs_lt.mp (hpt (c - t + δ))).2
    have hL_bound : |L - F (c - t)| < η / 2 := by
      rw [abs_lt]; constructor <;> linarith
    have hfold : foldedAbsCdf F c t = F (c + t) - F (c - t) := by
      rw [foldedAbsCdf_apply, ite_eq_right (not_lt.mpr ht_nn)]
    rw [hsub_eq, hfold] at hω
    have htot : |(subsetCdf (ζ n) (ε n ω) (cHat n ω + t) - L) - (F (c + t) - F (c - t))| < η := by
      rw [show (subsetCdf (ζ n) (ε n ω) (cHat n ω + t) - L) - (F (c + t) - F (c - t)) =
          (subsetCdf (ζ n) (ε n ω) (cHat n ω + t) - F (c + t)) - (L - F (c - t)) by ring]
      exact (abs_sub _ _).trans_lt (by linarith [hup_bound, hL_bound])
    exact htot.not_ge hω

/-- Convergence in probability of the contaminated `p`-quantile of `|ε_i - cHat|` to
`genInvCdf (foldedAbsCdf F c) (p / lam)` when `cHat → c` in probability, `subsetCdf` converges
uniformly in probability to `F`, and outliers diverge in absolute value. -/
theorem tendstoInProb_sampleQuantile_abs_sub {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} {ε : (n : ℕ) → Ω n → Fin n → ℝ}
    {ζ : (n : ℕ) → Finset (Fin n)} {F : ℝ → ℝ} {c lam p : ℝ}
    {cHat : (n : ℕ) → Ω n → ℝ}
    (hF : IsCdf F) (hF_cont : Continuous F) (hF_strict : StrictMonoOn F (F ⁻¹' Set.Ioo 0 1))
    (hζ : IsContaminationIndexSeq ζ lam) (hc0 : 0 < F c) (hc1 : F c < 1)
    (hcHat : TendstoInProb P cHat c)
    (h_unif : TendstoInProb P (fun n ω ↦ kolmogorovCdfDist (subsetCdf (ζ n) (ε n ω)) F) 0)
    (h_out : ∀ M : ℝ, Tendsto (fun n ↦ P n {ω | ∃ j ∉ ζ n, |ε n ω j| ≤ M}) atTop (𝓝 0))
    (hp0 : 0 < p) (hp_lt : p < lam) :
    TendstoInProb P (fun n ω ↦ sampleQuantile (fun i ↦ |ε n ω i - cHat n ω|) p)
      (genInvCdf (foldedAbsCdf F c) (p / lam)) := by
  have hp1 : p < 1 := hp_lt.trans_le hζ.lam_le_one
  have hG : IsCdf (foldedAbsCdf F c) := IsCdf.foldedAbsCdf hF hF_cont c
  have hG_cont : Continuous (foldedAbsCdf F c) := continuous_foldedAbsCdf hF.monotone hF_cont c
  have hG_strict : StrictMonoOn (foldedAbsCdf F c) (foldedAbsCdf F c ⁻¹' Set.Ioo 0 1) :=
    strictMonoOn_foldedAbsCdf hF hF_strict hc0 hc1
  have h_out' : ∀ M : ℝ,
      Tendsto (fun n ↦ P n {ω | ∃ j ∉ ζ n, |(|ε n ω j - cHat n ω|)| ≤ M}) atTop (𝓝 0) := by
    intro M
    have hsum : Tendsto (fun n ↦ P n {ω | 1 ≤ |cHat n ω - c|} +
        P n {ω | ∃ j ∉ ζ n, |ε n ω j| ≤ |M| + |c| + 1}) atTop (𝓝 0) := by
      simpa only [add_zero] using (hcHat 1 zero_lt_one).add (h_out (|M| + |c| + 1))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ bot_le)
      fun n ↦ (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
    rw [mem_ofPred_eq] at hω
    rcases hω with ⟨j, hj, hjM⟩
    by_contra hmem
    simp only [mem_union, mem_ofPred_eq, not_or, not_le, not_exists, not_and] at hmem
    have hgt := hmem.2 j hj
    have hc_le : |cHat n ω| ≤ |c| + 1 := by
      linarith [abs_sub_abs_le_abs_sub (cHat n ω) c]
    have htri : |ε n ω j| - |cHat n ω| ≤ |ε n ω j - cHat n ω| :=
      abs_sub_abs_le_abs_sub (ε n ω j) (cHat n ω)
    rw [abs_abs] at hjM
    linarith [le_abs_self M]
  have h_left' : TendstoInProb P (fun n ω ↦
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ \ ζ n,
        if |ε n ω j - cHat n ω| < 0 then (1 : ℝ) else 0) 0 := by
    have heq : ∀ (n : ℕ) (ω : Ω n), (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ \ ζ n,
        (if |ε n ω j - cHat n ω| < 0 then (1 : ℝ) else 0) = 0 := fun n ω ↦ by
      have hz : (∑ j ∈ Finset.univ \ ζ n, if |ε n ω j - cHat n ω| < 0 then (1 : ℝ) else 0) =
          0 := Finset.sum_eq_zero fun j _ ↦ ite_eq_right (not_lt.mpr (abs_nonneg _))
      rw [hz, mul_zero]
    simpa only [heq] using tendstoInProb_const P 0
  have hu0 : 0 < (p - 0) / lam := by rw [sub_zero]; exact div_pos hp0 hζ.lam_pos
  have hu1 : (p - 0) / lam < 1 := by rw [sub_zero, div_lt_one hζ.lam_pos]; exact hp_lt
  simpa only [sub_zero] using tendstoInProb_sampleQuantile_of_contaminated hG hG_cont hG_strict hζ
    (tendstoInProb_subsetCdf_abs_sub hF hF_cont hζ hcHat h_unif) h_out' h_left' hp0 hp1 hu0 hu1

end ContaminatedQuantileConvergence

/-! ### Gaussian scale consistency factor lower bounds -/

section GaussianConsistencyBounds

private lemma cdf_gaussianReal_add_sub_le (c : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    cdf (gaussianReal 0 1) (c + d) - cdf (gaussianReal 0 1) (c - d) ≤
      2 * cdf (gaussianReal 0 1) d - 1 := by
  let K : Set ℝ := Set.Icc (-d) d
  have hK_meas : MeasurableSet K := measurableSet_Icc
  have hK_conv : Convex ℝ K := convex_Icc (-d) d
  have hK_sym : ∀ x ∈ K, -x ∈ K := fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hand := gaussianReal_vadd_le_of_convex_symmetric 1 hK_meas hK_conv hK_sym c
  have hand_real : (gaussianReal 0 1).real (c +ᵥ K) ≤ (gaussianReal 0 1).real K := by
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) hand
  have hvadd : c +ᵥ K = Set.Icc (c - d) (c + d) := by
    ext x
    simp only [K, mem_vadd_set, vadd_eq_add, mem_Icc]
    exact ⟨fun ⟨z, hz, hzx⟩ ↦ ⟨by linarith [hz.1], by linarith [hz.2]⟩,
      fun hx ↦ ⟨x - c, ⟨by linarith [hx.1], by linarith [hx.2]⟩, by ring⟩⟩
  rw [hvadd,
    TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero
      (by linarith : c - d ≤ c + d) Ioo_subset_Icc_self Subset.rfl,
    TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero
      (by linarith : -d ≤ d) Ioo_subset_Icc_self Subset.rfl] at hand_real
  simp only [NNReal.coe_one, Real.sqrt_one, sub_zero, div_one,
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg] at hand_real
  linarith

/-- Under normal uncontaminated errors with `3 / 4 < lam < 1` and `0 ≤ ϱ ≤ 1 - lam`, the IQR
asymptotic consistency factor strictly exceeds `1`. -/
theorem one_lt_consistencyFactorIQR_gaussianReal {lam ϱ : ℝ}
    (hlam0 : 3 / 4 < lam) (hlam1 : lam < 1) (hϱ0 : 0 ≤ ϱ) (hϱ1 : ϱ ≤ 1 - lam) :
    1 < consistencyFactorIQR (cdf (gaussianReal 0 1)) lam ϱ := by
  let p₁ : ℝ := (1 / 4 - ϱ) / lam
  let p₂ : ℝ := (3 / 4 - ϱ) / lam
  have hlam_pos : 0 < lam := by linarith
  have hp₁0 : 0 < p₁ := div_pos (by linarith) hlam_pos
  have hp₁₂ : p₁ < p₂ := div_lt_div_of_pos_right (by norm_num) hlam_pos
  have hp₂1 : p₂ < 1 := (div_lt_one hlam_pos).mpr (by linarith)
  have hp₁1 : p₁ < 1 := hp₁₂.trans hp₂1
  let a : ℝ := stdNormalQuantile p₁
  let b : ℝ := stdNormalQuantile p₂
  have hab : a < b := strictMonoOn_stdNormalQuantile ⟨hp₁0, hp₁1⟩ ⟨hp₁0.trans hp₁₂, hp₂1⟩ hp₁₂
  let c : ℝ := (a + b) / 2
  let d : ℝ := (b - a) / 2
  have hd_pos : 0 < d := by dsimp [d]; linarith
  have hand := cdf_gaussianReal_add_sub_le c hd_pos.le
  rw [show c + d = b by dsimp [c, d]; ring, show c - d = a by dsimp [c, d]; ring,
    cdf_gaussianReal_stdNormalQuantile (hp₁0.trans hp₁₂) hp₂1,
    cdf_gaussianReal_stdNormalQuantile hp₁0 hp₁1] at hand
  have hdiff : p₂ - p₁ = 1 / (2 * lam) := by
    dsimp [p₁, p₂]; field_simp [hlam_pos.ne']; ring
  have hhalf_lt : 1 / 2 < 1 / (2 * lam) := by
    rw [one_div_lt_one_div (by positivity) (by positivity)]
    linarith
  have hcdf_gt : cdf (gaussianReal 0 1) (stdNormalQuantile (3 / 4)) < cdf (gaussianReal 0 1) d := by
    rw [cdf_gaussianReal_stdNormalQuantile (by norm_num) (by norm_num)]
    linarith
  have hq_lt_d : stdNormalQuantile (3 / 4) < d :=
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt.mp hcdf_gt
  have hq14 : stdNormalQuantile (1 / 4) = -stdNormalQuantile (3 / 4) := by
    simpa [show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num] using
      stdNormalQuantile_one_sub (α := 3 / 4) (by norm_num) (by norm_num)
  have hnorm_pos : 0 < stdNormalQuantile (3 / 4) - stdNormalQuantile (1 / 4) := by
    rw [hq14, sub_neg_eq_add]
    have hq34_pos : 0 < stdNormalQuantile (3 / 4) := by
      rw [← stdNormalQuantile_one_half]
      exact strictMonoOn_stdNormalQuantile ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
        (by norm_num)
    linarith
  rw [consistencyFactorIQR_apply, ← stdNormalQuantile_def, ← stdNormalQuantile_def,
    normIQRConst_def, inv_mul_eq_div, one_lt_div hnorm_pos]
  change stdNormalQuantile (3 / 4) - stdNormalQuantile (1 / 4) < b - a
  rw [hq14, sub_neg_eq_add]
  dsimp [d] at hq_lt_d
  linarith

/-- Under normal uncontaminated errors with `1 / 2 < lam < 1` and `0 ≤ ϱ ≤ 1 - lam`, the MAD
asymptotic consistency factor strictly exceeds `1`. -/
theorem one_lt_consistencyFactorMAD_gaussianReal {lam ϱ : ℝ}
    (hlam0 : 1 / 2 < lam) (hlam1 : lam < 1) (hϱ0 : 0 ≤ ϱ) (hϱ1 : ϱ ≤ 1 - lam) :
    1 < consistencyFactorMAD (cdf (gaussianReal 0 1)) lam ϱ := by
  have hΦ : IsCdf (cdf (gaussianReal 0 1)) := isCdf_cdf (gaussianReal 0 1)
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hΦ_cont : Continuous (cdf (gaussianReal 0 1)) := Measure.continuous_cdf_of_noAtoms _
  have hΦ_strict : StrictMonoOn (cdf (gaussianReal 0 1))
      (cdf (gaussianReal 0 1) ⁻¹' Set.Ioo 0 1) :=
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn _
  obtain ⟨d, ⟨hd_pos, hd_eq⟩, _⟩ :=
    existsUnique_mad_solution hΦ hΦ_cont hΦ_strict hlam0 hϱ0 hϱ1
  have hmad_eq := (consistencyFactorMAD_eq_div_of_mad_eq hΦ hΦ_cont hΦ_strict hlam0
    hϱ0 hϱ1 hd_pos hd_eq).2
  let c : ℝ := genInvCdf (cdf (gaussianReal 0 1)) ((1 / 2 - ϱ) / lam)
  have hand := cdf_gaussianReal_add_sub_le c hd_pos.le
  change cdf (gaussianReal 0 1) (c + d) - cdf (gaussianReal 0 1) (c - d) ≤ _ at hand
  rw [hd_eq] at hand
  have hhalf_lt : 1 / 2 < 1 / (2 * lam) := by
    rw [one_div_lt_one_div (by positivity) (by positivity)]
    linarith
  have hcdf_gt : cdf (gaussianReal 0 1) (stdNormalQuantile (3 / 4)) < cdf (gaussianReal 0 1) d := by
    rw [cdf_gaussianReal_stdNormalQuantile (by norm_num) (by norm_num)]
    linarith
  have hq_lt_d : stdNormalQuantile (3 / 4) < d :=
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt.mp hcdf_gt
  have hq34_pos : 0 < stdNormalQuantile (3 / 4) := by
    rw [← stdNormalQuantile_one_half]
    exact strictMonoOn_stdNormalQuantile ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num)
  rw [hmad_eq, one_lt_div hq34_pos]
  exact hq_lt_d

end GaussianConsistencyBounds

end Papers.arxiv_2502_09145
