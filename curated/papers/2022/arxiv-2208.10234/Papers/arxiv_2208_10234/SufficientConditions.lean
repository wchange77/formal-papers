module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorian Florescu, Ayush Bhandari, "Time
   Encoding via Unlimited Sampling: Theory, Algorithms and Hardware Validation",
   arXiv:2208.10234 (v1), https://arxiv.org/abs/2208.10234, DOI:
   https://doi.org/10.1109/TSP.2022.3210748. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_10234.NonuniformDiff
public import Papers.arxiv_2208_10234.ASDMEncoder
public import PaperLib.Analysis.Fourier.BandLimitedSinc

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Multi-Fold Bin Indexing and Sufficient Recovery Conditions (`arXiv:2208.10234v1`)

This module formalizes fold-bin indexing on separated sampling grids, multi-fold stencil support
bounds for `nonuniformDiff t N (primFoldResidual ...)`, Lemma 3 (`lem:sufficient_conditions`) in
both directions (Item 1 and Item 2, including the strengthened `(N + 1)`-separation variant
`S2PlusOneCond`), and the Erratum 3 counterexample to the unguarded Item 2 bound when `N ≥ 3`
and `lambdaH lam h > Real.exp 1 * N * supNorm g`, from Dorian Florescu and Ayush Bhandari, *Time
Encoding via Unlimited Sampling: Theory, Algorithms and Hardware Validation*
(`arXiv:2208.10234v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- **Multi-fold bin indexing and separation**:
  `Papers.arxiv_2208_10234.exists_unique_foldBin`, `Papers.arxiv_2208_10234.foldBin`,
  `Papers.arxiv_2208_10234.foldBin_def`, `Papers.arxiv_2208_10234.foldBin_mem_Ico`,
  `Papers.arxiv_2208_10234.foldBin_eq_iff`,
  `Papers.arxiv_2208_10234.foldBin_sub_ge_of_sub_ge`,
  `Papers.arxiv_2208_10234.supp_nonuniformDiff_primFoldResidual`.
- **Lemma 3 (`lem:sufficient_conditions`) — Item 1**:
  `Papers.arxiv_2208_10234.S1Cond_implies_abs_nonuniformDiff_primG_lt`,
  `Papers.arxiv_2208_10234.S2Cond_implies_fold_separation`,
  `Papers.arxiv_2208_10234.S2PlusOneCond_implies_fold_separation`,
  `Papers.arxiv_2208_10234.S2Cond_implies_nyquist_of_folds_ne_nil`.
- **Lemma 3 (`lem:sufficient_conditions`) — Item 2 and Erratum 3**:
  `Papers.arxiv_2208_10234.sufficient_conditions_item2`,
  `Papers.arxiv_2208_10234.sufficient_conditions_item2_of_lam_le`,
  `Papers.arxiv_2208_10234.sufficient_conditions_item2_plusOne`,
  `Papers.arxiv_2208_10234.sufficient_conditions_item2_counterexample`.

## Source correspondence

In `main_new_AB_Arxiv.tex`:
- Section IV-C (`subsect:MultipleFolds`, `eq:bound_separation`, `lem:sufficient_conditions`,
  `eq:th1`, `eq:ISIbounds`): multi-fold stencil disjointness, Item 1 consequences of `S_1` and
  `S_2` (plus Nyquist contraction `2δΩ < π(b - λ)` when folds occur), and Item 2 threshold
  `δ < (b - λ) h^* κ / (2 N Ω g_∞)`.

## Formalization Notes

- In `lem:sufficient_conditions` Item 2, the bound `B_1(N) * (e^2 h^* C^{2 + 1/(N-1)} / λ_h) ≥
  B_2(N)` holds whenever `N = 2` or `λ_h ≤ e * N * g_∞` (in particular whenever `λ ≤ g_∞`),
  whereas for `N ≥ 3` and `λ_h > e * N * g_∞` (`sufficient_conditions_item2_counterexample`),
  `B_1(N) / 2 < (b - λ) h^* κ / (2 N Ω g_∞)` and intermediate `δ` violate `S_1`.
- Both `S2Cond` (`N`-step separation) and `S2PlusOneCond` (`(N + 1)`-step separation needed for
  sequential greedy clustering) are formalized here.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_10234

open MeasureTheory Set Filter Topology

/-! ### Section 1: Multi-Fold Bin Indexing, Separation, and Support -/

/-- Every real time `τ : ℝ` lies in a unique half-open inter-spike bin `[t k, t (k + 1))` for
any `(Tmin, Tmax)`-separated sampling grid `t`. -/
theorem exists_unique_foldBin {Tmin Tmax : ℝ} {t : ℤ → ℝ}
    (ht : MeasureTheory.IsSeparatedSamplingGrid Tmin Tmax t) (τ : ℝ) :
    ∃! k : ℤ, τ ∈ Set.Ico (t k) (t (k + 1)) := by
  obtain ⟨k₀, hk₀⟩ := (ht.tendsto_atBot.eventually (eventually_le_atBot τ)).exists
  obtain ⟨k₁, hk₁⟩ := (ht.tendsto_atTop.eventually (eventually_gt_atTop τ)).exists
  have hk₀₁ : k₀ < k₁ := ht.strictMono.lt_iff_lt.mp (hk₀.trans_lt hk₁)
  obtain ⟨n, hn⟩ := Int.le.dest hk₀₁.le
  have hex : ∀ m : ℕ, t k₀ ≤ τ → τ < t (k₀ + (m : ℤ)) →
      ∃ k : ℤ, τ ∈ Set.Ico (t k) (t (k + 1)) := by
    intro m
    induction m with
    | zero => intro h1 h2; simp at h2; linarith
    | succ m ih =>
      intro h1 h2
      by_cases hmid : τ < t (k₀ + (m : ℤ))
      · exact ih h1 hmid
      · refine ⟨k₀ + (m : ℤ), le_of_not_gt hmid, ?_⟩
        rwa [show k₀ + ((m + 1 : ℕ) : ℤ) = k₀ + (m : ℤ) + 1 by omega] at h2
  obtain ⟨k, hk⟩ := hex n hk₀ (hn ▸ hk₁)
  refine ⟨k, hk, fun j hj ↦ ?_⟩
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · have hle : t (j + 1) ≤ t k := ht.strictMono.monotone (by omega)
    linarith [hj.2, hk.1]
  · rfl
  · have hle : t (k + 1) ≤ t j := ht.strictMono.monotone (by omega)
    linarith [hk.2, hj.1]

/-- Bin index `k : ℤ` such that `τ ∈ [t k, t (k + 1))` when such a bin exists (and `0`
otherwise). -/
def foldBin (t : ℤ → ℝ) (τ : ℝ) : ℤ := by
  classical
  exact if h : ∃ k : ℤ, τ ∈ Set.Ico (t k) (t (k + 1)) then Classical.choose h else 0

/-- Definitional unfolding of `foldBin`. -/
theorem foldBin_def (t : ℤ → ℝ) (τ : ℝ) :
    foldBin t τ = by
      classical
      exact if h : ∃ k : ℤ, τ ∈ Set.Ico (t k) (t (k + 1)) then Classical.choose h else 0 := by
  rfl

/-- For any separated sampling grid `t`, `τ` belongs to `[t (foldBin t τ), t (foldBin t τ + 1))`.
-/
theorem foldBin_mem_Ico {Tmin Tmax : ℝ} {t : ℤ → ℝ}
    (ht : MeasureTheory.IsSeparatedSamplingGrid Tmin Tmax t) (τ : ℝ) :
    τ ∈ Set.Ico (t (foldBin t τ)) (t (foldBin t τ + 1)) := by
  classical
  obtain ⟨k, hk, _⟩ := exists_unique_foldBin ht τ
  have hex : ∃ k : ℤ, τ ∈ Set.Ico (t k) (t (k + 1)) := ⟨k, hk⟩
  have heq : foldBin t τ = Classical.choose hex := by
    rw [foldBin_def]
    split_ifs
    rfl
  rw [heq]
  exact Classical.choose_spec hex

/-- Characterization of `foldBin t τ = k` on any separated sampling grid `t`. -/
theorem foldBin_eq_iff {Tmin Tmax : ℝ} {t : ℤ → ℝ}
    (ht : MeasureTheory.IsSeparatedSamplingGrid Tmin Tmax t) (τ : ℝ) (k : ℤ) :
    foldBin t τ = k ↔ τ ∈ Set.Ico (t k) (t (k + 1)) := by
  constructor
  · intro heq
    rw [← heq]
    exact foldBin_mem_Ico ht τ
  · intro hk
    obtain ⟨_, _, huniq⟩ := exists_unique_foldBin ht τ
    exact (huniq _ (foldBin_mem_Ico ht τ)).trans (huniq k hk).symm

private lemma grid_add_nat_sub_le {Tmin Tmax : ℝ} {t : ℤ → ℝ}
    (ht : MeasureTheory.IsSeparatedSamplingGrid Tmin Tmax t) (j : ℤ) (m : ℕ) :
    t (j + (m : ℤ)) - t j ≤ (m : ℝ) * Tmax := by
  obtain ⟨_, _, hstep⟩ := MeasureTheory.isSeparatedSamplingGrid_iff.mp ht
  induction m with
  | zero => simp
  | succ n ih =>
    have hu := (hstep (j + (n : ℤ))).2
    have hidx : j + ((n + 1 : ℕ) : ℤ) = j + (n : ℤ) + 1 := by omega
    rw [hidx, Nat.cast_succ]
    linarith

/-- If `τ₁ ∈ [t K₁, t (K₁ + 1))`, `τ₂ ∈ [t K₂, t (K₂ + 1))` on a `(Tmin, Tmax)`-separated grid
`t`, and `M * Tmax ≤ τ₂ - τ₁` (`M : ℕ`), then the bin indices satisfy `K₁ + M ≤ K₂`. -/
theorem foldBin_sub_ge_of_sub_ge {Tmin Tmax : ℝ} {t : ℤ → ℝ}
    (ht : MeasureTheory.IsSeparatedSamplingGrid Tmin Tmax t) {K₁ K₂ : ℤ} {τ₁ τ₂ : ℝ}
    (hτ₁ : τ₁ ∈ Set.Ico (t K₁) (t (K₁ + 1))) (hτ₂ : τ₂ ∈ Set.Ico (t K₂) (t (K₂ + 1)))
    {M : ℕ} (hsep : (M : ℝ) * Tmax ≤ τ₂ - τ₁) :
    K₁ + (M : ℤ) ≤ K₂ := by
  by_contra hnot
  push Not at hnot
  have hle : K₂ + 1 ≤ K₁ + (M : ℤ) := by omega
  have htle : t (K₂ + 1) ≤ t (K₁ + (M : ℤ)) := ht.strictMono.monotone hle
  have hspan := grid_add_nat_sub_le ht K₁ M
  linarith [hτ₁.1, hτ₂.2]

/-- Multi-fold stencil support inclusion: if `folds` and `ks` have equal length and each fold
time `(folds[i]).1` lies in `[t ks[i], t (ks[i] + 1)]`, then every index in the support of
`nonuniformDiff t N (fun m ↦ primFoldResidual lam h folds (t m))` (`2 ≤ N`) lies in
`[ks[i] - N + 1, ks[i]]` for some `i < folds.length`. -/
theorem supp_nonuniformDiff_primFoldResidual {t : ℤ → ℝ} (ht : StrictMono t)
    {N : ℕ} (hN : 2 ≤ N) (lam h : ℝ) {folds : List (ℝ × ℝ)} {ks : List ℤ}
    (hlen : folds.length = ks.length)
    (hmem : ∀ (i : ℕ) (hi : i < folds.length),
      (folds[i]).1 ∈ Set.Icc (t (ks[i]'(hlen ▸ hi))) (t (ks[i]'(hlen ▸ hi) + 1)))
    {k : ℤ}
    (hk : k ∈ Function.support (nonuniformDiff t N (fun m ↦ primFoldResidual lam h folds (t m)))) :
    ∃ (i : ℕ) (hi : i < folds.length),
      k ∈ Set.Icc (ks[i]'(hlen ▸ hi) - (N : ℤ) + 1) (ks[i]'(hlen ▸ hi)) := by
  rw [Function.mem_support, nonuniformDiff_primFoldResidual_eq_sum] at hk
  have hex : ∃ x ∈ folds.map (fun q ↦
      nonuniformDiff t N (fun m ↦ primFoldResidual lam h [q] (t m)) k), x ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hk (List.sum_eq_zero hnone)
  obtain ⟨_, hq_mem, hq_ne⟩ := hex
  rw [List.mem_map] at hq_mem
  obtain ⟨q, hq_in, hq_eq⟩ := hq_mem
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq_in
  have hsupp := supp_nonuniformDiff_primFoldResidual_singleton ht (hmem i hi)
    (folds[i]).2 lam h hN
  refine ⟨i, hi, hsupp ?_⟩
  rw [Function.mem_support]
  have hpair : (folds[i].1, folds[i].2) = folds[i] := rfl
  rwa [hpair, hq_eq]

/-! ### Section 2: Lemma 3 (`lem:sufficient_conditions`) — Item 1 -/

private lemma asdmRatioC_pos {lam b : ℝ} (hlam : 0 < lam) (hlamb : lam < b) :
    0 < asdmRatioC lam b := by
  rw [asdmRatioC_def]
  exact div_pos (by linarith) (by linarith)

/-- **Lemma 3 (`lem:sufficient_conditions`), Item 1 (`S₁`)**: under
`S1Cond lam h δ b Ω N (supNorm g)`, every `N`-th nonuniform finite difference of `primG g` on the
MEDS-ASDM trigger sequence `t = asdmTriggerSeq δ b (moduloHysteresisOut lam h g τ₀)` lies strictly
below `psiThreshold`. -/
theorem S1Cond_implies_abs_nonuniformDiff_primG_lt {Ω lam h δ b : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ}
    {N : ℕ} (hΩ : 0 < Ω) (hlam : 0 < lam) (hh : 0 < h) (hh_lt : h < lam) (hδ : 0 < δ)
    (hlamb : lam < b) (hN : 2 ≤ N) (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g)
    (hτ₀ : |g τ₀| < lam) (hpre : ∀ u ≤ τ₀, |g u| ≤ lam)
    (hs1 : S1Cond lam h δ b Ω N (supNorm g)) (k : ℤ) :
    let t := asdmTriggerSeq δ b (moduloHysteresisOut lam h g τ₀)
    |nonuniformDiff t N (fun m ↦ primG g (t m)) k| < psiThreshold lam h t N k := by
  intro t
  have hmod_le := abs_moduloHysteresisOut_le hΩ hlam hh hh_lt hg_cont hg hτ₀ hpre
  have ht_asdm : IsASDMTriggerSeq δ b (moduloHysteresisOut lam h g τ₀) t :=
    isASDMTriggerSeq_asdmTriggerSeq hδ hlamb
      (intervalIntegrable_moduloHysteresisOut lam h hg_cont τ₀) hmod_le
  have ht_grid : MeasureTheory.IsSeparatedSamplingGrid
      (2 * δ / (b + lam)) (2 * δ / (b - lam)) t :=
    ht_asdm.isSeparatedSamplingGrid hδ hlamb hmod_le
  let Tmin : ℝ := 2 * δ / (b + lam)
  let Tmax : ℝ := 2 * δ / (b - lam)
  let C : ℝ := asdmRatioC lam b
  have hbc_pos : 0 < b - lam := sub_pos.mpr hlamb
  have hba_pos : 0 < b + lam := by linarith
  have hC_pos : 0 < C := asdmRatioC_pos hlam hlamb
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have hlamh_nn : 0 ≤ lambdaH lam h := (lambdaH_pos hh.le hh_lt).le
  have hdg := prop_boundDG hΩ (by omega : 1 ≤ N) ht_grid hg_cont hg k
  have hpsi := psiThreshold_ge_uniform hlamh_nn ht_grid hN k
  have hratio : Tmax / Tmin = C := by
    dsimp only [Tmax, Tmin, C]
    rw [asdmRatioC_def]
    field_simp [hδ.ne', hbc_pos.ne', hba_pos.ne']
  rw [hratio] at hdg
  let P : ℝ := (b - lam) / (2 * δ * C)
  have hP_pos : 0 < P := by positivity
  have hT_pow : Tmin ^ (N - 1) / Tmax ^ (2 * N - 2) = P ^ (N - 1) := by
    have h2n : 2 * N - 2 = 2 * (N - 1) := by omega
    rw [h2n, pow_mul, ← div_pow]
    congr 1
    dsimp only [Tmin, Tmax, P, C]
    rw [asdmRatioC_def]
    field_simp [hδ.ne', hbc_pos.ne', hba_pos.ne']
  have hscale_pos : 0 < P ^ (N - 1) * (C * Real.exp 1) / (N.factorial : ℝ) := by positivity
  rw [S1Cond_iff] at hs1
  have hlt := mul_lt_mul_of_pos_right hs1 hscale_pos
  have hN_split : N = (N - 1) + 1 := by omega
  have hpow_succ : (C * Ω * Real.exp 1) ^ N =
      (C * Ω * Real.exp 1) ^ (N - 1) * (C * Ω * Real.exp 1) := by
    conv_lhs => rw [hN_split, pow_succ]
  have hLHS :
      ((C ^ 2 / (b - lam) * (2 * δ * Ω * Real.exp 1)) ^ (N - 1) * supNorm g) *
          (P ^ (N - 1) * (C * Real.exp 1) / (N.factorial : ℝ)) =
        1 / (Ω * (N.factorial : ℝ)) * (C * Ω * Real.exp 1) ^ N * supNorm g := by
    have hmulP : (C ^ 2 / (b - lam) * (2 * δ * Ω * Real.exp 1)) * P = C * Ω * Real.exp 1 := by
      dsimp only [P]
      field_simp [hbc_pos.ne', hδ.ne', hC_pos.ne']
    calc ((C ^ 2 / (b - lam) * (2 * δ * Ω * Real.exp 1)) ^ (N - 1) * supNorm g) *
          (P ^ (N - 1) * (C * Real.exp 1) / (N.factorial : ℝ))
        = ((C ^ 2 / (b - lam) * (2 * δ * Ω * Real.exp 1) * P) ^ (N - 1) *
            (C * Real.exp 1)) / (N.factorial : ℝ) * supNorm g := by
          rw [mul_pow (C ^ 2 / (b - lam) * (2 * δ * Ω * Real.exp 1)) P]; ring
      _ = ((C * Ω * Real.exp 1) ^ (N - 1) * (C * Real.exp 1)) / (N.factorial : ℝ) *
            supNorm g := by
          rw [hmulP]
      _ = 1 / (Ω * (N.factorial : ℝ)) * (C * Ω * Real.exp 1) ^ N * supNorm g := by
          rw [hpow_succ]
          field_simp [hΩ.ne', hfac_pos.ne']
  have hRHS :
      (lambdaH lam h / (C * (N : ℝ) * Real.exp 1)) *
          (P ^ (N - 1) * (C * Real.exp 1) / (N.factorial : ℝ)) =
        lambdaH lam h * (Tmin ^ (N - 1) / ((N : ℝ) * (N.factorial : ℝ) * Tmax ^ (2 * N - 2))) := by
    have hT_rearr : Tmin ^ (N - 1) / ((N : ℝ) * (N.factorial : ℝ) * Tmax ^ (2 * N - 2)) =
        (Tmin ^ (N - 1) / Tmax ^ (2 * N - 2)) / ((N : ℝ) * (N.factorial : ℝ)) := by ring
    rw [hT_rearr, hT_pow]
    field_simp [hC_pos.ne', hN_pos.ne', he_pos.ne', hfac_pos.ne']
  rw [hLHS, hRHS] at hlt
  exact (hdg.trans_lt hlt).trans_le hpsi

private lemma fold_separation_of_scaled_S2 {Ω lam h δ b c : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (hh : 0 < h) (hh_lt : h < lam) (hlamb : lam < b)
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g) (hτ₀ : |g τ₀| < lam)
    (hcond : c * (2 * δ * Ω * supNorm g / (b - lam)) ≤ hStar lam h)
    {r : ℕ} (hr : r + 1 < (moduloFoldList lam h g τ₀).length) :
    c * (2 * δ / (b - lam)) ≤
      ((moduloFoldList lam h g τ₀)[r + 1]).1 - ((moduloFoldList lam h g τ₀)[r]).1 := by
  have hne : moduloFoldList lam h g τ₀ ≠ [] := List.length_pos_iff.mp (by omega)
  have hsup_ge : lam ≤ supNorm g :=
    supNorm_ge_lam_of_moduloFoldList_ne_nil hΩ hlam hh.le hh_lt hg_cont hg hτ₀ hne
  have hsup_pos : 0 < supNorm g := hlam.trans_le hsup_ge
  have hdenom_pos : 0 < Ω * supNorm g := mul_pos hΩ hsup_pos
  have hbc_pos : 0 < b - lam := sub_pos.mpr hlamb
  have hmul_eq : c * (2 * δ * Ω * supNorm g / (b - lam)) =
      (c * (2 * δ / (b - lam))) * (Ω * supNorm g) := by
    field_simp [hbc_pos.ne']
  have hle_sep : c * (2 * δ / (b - lam)) ≤ hStar lam h / (Ω * supNorm g) :=
    (le_div_iff₀ hdenom_pos).mpr (hmul_eq ▸ hcond)
  exact hle_sep.trans (moduloFoldList_separation hΩ hlam hh.le hh_lt hg_cont hg hτ₀ hr)

/-- **Lemma 3 (`lem:sufficient_conditions`), Item 1 (`S₂`)**: under
`S2Cond lam h δ b Ω N (supNorm g)`, consecutive folds in `moduloFoldList lam h g τ₀` are separated
by at least `N * Tmax` where `Tmax = 2 * δ / (b - lam)`. -/
theorem S2Cond_implies_fold_separation {Ω lam h δ b : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ} {N : ℕ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (hh : 0 < h) (hh_lt : h < lam) (_hδ : 0 < δ)
    (hlamb : lam < b) (_hN : 2 ≤ N) (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g)
    (hτ₀ : |g τ₀| < lam) (hs2 : S2Cond lam h δ b Ω N (supNorm g))
    {r : ℕ} (hr : r + 1 < (moduloFoldList lam h g τ₀).length) :
    (N : ℝ) * (2 * δ / (b - lam)) ≤
      ((moduloFoldList lam h g τ₀)[r + 1]).1 - ((moduloFoldList lam h g τ₀)[r]).1 :=
  fold_separation_of_scaled_S2 hΩ hlam hh hh_lt hlamb hg_cont hg hτ₀ (S2Cond_iff.mp hs2) hr

/-- **Lemma 3 (`lem:sufficient_conditions`), Item 1 (`S₂⁺`)**: under
`S2PlusOneCond lam h δ b Ω N (supNorm g)`, consecutive folds in `moduloFoldList lam h g τ₀` are
separated by at least `(N + 1) * Tmax` where `Tmax = 2 * δ / (b - lam)`. -/
theorem S2PlusOneCond_implies_fold_separation {Ω lam h δ b : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ} {N : ℕ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (hh : 0 < h) (hh_lt : h < lam) (_hδ : 0 < δ)
    (hlamb : lam < b) (_hN : 2 ≤ N) (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g)
    (hτ₀ : |g τ₀| < lam) (hs2 : S2PlusOneCond lam h δ b Ω N (supNorm g))
    {r : ℕ} (hr : r + 1 < (moduloFoldList lam h g τ₀).length) :
    ((N : ℝ) + 1) * (2 * δ / (b - lam)) ≤
      ((moduloFoldList lam h g τ₀)[r + 1]).1 - ((moduloFoldList lam h g τ₀)[r]).1 :=
  fold_separation_of_scaled_S2 hΩ hlam hh hh_lt hlamb hg_cont hg hτ₀ (S2PlusOneCond_iff.mp hs2) hr

/-- Whenever at least one fold occurs (`moduloFoldList lam h g τ₀ ≠ []`), `S2Cond` implies the
sub-Nyquist contraction condition `2 * δ * Ω < π * (b - lam)` required for ASDM local-average
reconstruction. -/
theorem S2Cond_implies_nyquist_of_folds_ne_nil {Ω lam h δ b : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ} {N : ℕ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (hh : 0 < h) (hh_lt : h < lam) (hlamb : lam < b) (hN : 2 ≤ N)
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g) (hτ₀ : |g τ₀| < lam)
    (hne : moduloFoldList lam h g τ₀ ≠ []) (hs2 : S2Cond lam h δ b Ω N (supNorm g)) :
    2 * δ * Ω < Real.pi * (b - lam) := by
  have hbc_pos : 0 < b - lam := sub_pos.mpr hlamb
  by_cases hδ : 0 ≤ δ
  · have hsup_ge : lam ≤ supNorm g :=
      supNorm_ge_lam_of_moduloFoldList_ne_nil hΩ hlam hh.le hh_lt hg_cont hg hτ₀ hne
    have hsup_pos : 0 < supNorm g := hlam.trans_le hsup_ge
    have hhstar_lt : hStar lam h < supNorm g := by
      rw [hStar_eq_left hh_lt.le]
      exact hh_lt.trans_le hsup_ge
    have hN_ge : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    rw [S2Cond_iff] at hs2
    have hmul : 2 * δ * Ω * ((N : ℝ) * supNorm g) / (b - lam) ≤ hStar lam h := by
      have heq : 2 * δ * Ω * ((N : ℝ) * supNorm g) / (b - lam) =
          (N : ℝ) * (2 * δ * Ω * supNorm g / (b - lam)) := by ring
      rwa [heq]
    have h1 : 2 * δ * Ω * ((N : ℝ) * supNorm g) ≤ hStar lam h * (b - lam) :=
      (div_le_iff₀ hbc_pos).mp hmul
    have h2 : 2 * δ * Ω * (2 * supNorm g) ≤ 2 * δ * Ω * ((N : ℝ) * supNorm g) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hN_ge hsup_pos.le) (by positivity)
    have h3 : hStar lam h * (b - lam) < supNorm g * (b - lam) :=
      mul_lt_mul_of_pos_right hhstar_lt hbc_pos
    have h4 : 2 * (2 * δ * Ω) * supNorm g < (b - lam) * supNorm g := by linarith
    have h5 : 2 * (2 * δ * Ω) < b - lam := lt_of_mul_lt_mul_right h4 hsup_pos.le
    have hpi : (1 : ℝ) / 2 < Real.pi := by linarith [Real.pi_gt_three]
    calc 2 * δ * Ω < (1 / 2 : ℝ) * (b - lam) := by linarith
      _ < Real.pi * (b - lam) := mul_lt_mul_of_pos_right hpi hbc_pos
  · push Not at hδ
    have hneg : 2 * δ * Ω < 0 := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg two_pos hδ) hΩ
    exact hneg.trans (mul_pos Real.pi_pos hbc_pos)

/-! ### Section 3: Lemma 3 (`lem:sufficient_conditions`) — Item 2 and Erratum 3 -/

private lemma kappaFactor_pos {lam h b : ℝ} (hlam : 0 < lam) (hh : 0 < h) (hh_lt : h < lam)
    (hlamb : lam < b) (N : ℕ) :
    0 < kappaFactor lam h b N := by
  have hC_pos : 0 < asdmRatioC lam b := asdmRatioC_pos hlam hlamb
  have hlamh_pos : 0 < lambdaH lam h := lambdaH_pos hh.le hh_lt
  have hhstar_pos : 0 < hStar lam h := hStar_pos hh hh_lt
  have hrpow_pos : 0 < (asdmRatioC lam b) ^ ((2 : ℝ) + 1 / ((N : ℝ) - 1)) :=
    Real.rpow_pos_of_pos hC_pos _
  rw [kappaFactor_def]
  exact lt_min zero_lt_one (div_pos hlamh_pos (by positivity))

/-- **Lemma 3 (`lem:sufficient_conditions`), Item 2** (with regularity regime guard
`N = 2 ∨ lambdaH lam h ≤ e * N * gInf`): if
`δ < (b - lam) * hStar lam h * kappaFactor lam h b N / (2 * N * Ω * gInf)`, then both `S1Cond` and
`S2Cond` hold. -/
theorem sufficient_conditions_item2 {Ω lam h δ b gInf : ℝ} {N : ℕ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (hh : 0 < h) (hh_lt : h < lam) (hlamb : lam < b) (hδ : 0 < δ)
    (hN : 2 ≤ N) (hgInf : 0 < gInf)
    (hreg : N = 2 ∨ lambdaH lam h ≤ Real.exp 1 * (N : ℝ) * gInf)
    (hδ_lt : δ < (b - lam) * hStar lam h * kappaFactor lam h b N / (2 * (N : ℝ) * Ω * gInf)) :
    S1Cond lam h δ b Ω N gInf ∧ S2Cond lam h δ b Ω N gInf := by
  let C : ℝ := asdmRatioC lam b
  let e : ℝ := Real.exp 1
  have hbc_pos : 0 < b - lam := sub_pos.mpr hlamb
  have hC_pos : 0 < C := asdmRatioC_pos hlam hlamb
  have he_pos : 0 < e := Real.exp_pos 1
  have hlamh_pos : 0 < lambdaH lam h := lambdaH_pos hh.le hh_lt
  have hhstar_pos : 0 < hStar lam h := hStar_pos hh hh_lt
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hs2 : S2Cond lam h δ b Ω N gInf := by
    rw [S2Cond_iff]
    have hkap_le : kappaFactor lam h b N ≤ 1 := by
      rw [kappaFactor_def]; exact min_le_left _ _
    have hδ_le : δ < (b - lam) * hStar lam h / (2 * (N : ℝ) * Ω * gInf) := by
      refine hδ_lt.trans_le (div_le_div_of_nonneg_right ?_ (by positivity))
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hkap_le
        (mul_nonneg hbc_pos.le hhstar_pos.le)
    have hmul : δ * (2 * (N : ℝ) * Ω * gInf) < (b - lam) * hStar lam h :=
      (lt_div_iff₀ (by positivity)).mp hδ_le
    have hdiv : (N : ℝ) * (2 * δ * Ω * gInf / (b - lam)) < hStar lam h := by
      rw [← mul_div_assoc, div_lt_iff₀ hbc_pos]
      linarith [hmul]
    exact hdiv.le
  refine ⟨?_, hs2⟩
  rw [S1Cond_iff]
  let M : ℕ := N - 1
  have hM_pos : 0 < M := by omega
  have hMN : (M : ℝ) = (N : ℝ) - 1 := by
    have h1 : 1 ≤ N := by omega
    simp [M, Nat.cast_sub h1]
  have hkap_le : kappaFactor lam h b N ≤
      lambdaH lam h / (e ^ 2 * hStar lam h * C ^ ((2 : ℝ) + 1 / (M : ℝ))) := by
    rw [kappaFactor_def, hMN]
    exact min_le_right _ _
  have hδ_bound : δ <
      (b - lam) * hStar lam h *
        (lambdaH lam h / (e ^ 2 * hStar lam h * C ^ ((2 : ℝ) + 1 / (M : ℝ)))) /
          (2 * (N : ℝ) * Ω * gInf) := by
    refine hδ_lt.trans_le (div_le_div_of_nonneg_right ?_ (by positivity))
    exact mul_le_mul_of_nonneg_left hkap_le (mul_nonneg hbc_pos.le hhstar_pos.le)
  have hC_rpow : C ^ ((2 : ℝ) + 1 / (M : ℝ)) = C ^ 2 * C ^ (1 / (M : ℝ)) := by
    rw [Real.rpow_add hC_pos, Real.rpow_two]
  let A : ℝ := C ^ 2 / (b - lam) * (2 * δ * Ω * e)
  have hA_pos : 0 < A := by positivity
  have hA_lt : A < lambdaH lam h / (e * (N : ℝ) * gInf * C ^ (1 / (M : ℝ))) := by
    have hrpow_pos : 0 < C ^ (1 / (M : ℝ)) := Real.rpow_pos_of_pos hC_pos _
    have h1 : δ * (2 * (N : ℝ) * Ω * gInf) <
        (b - lam) * hStar lam h *
          (lambdaH lam h / (e ^ 2 * hStar lam h * (C ^ 2 * C ^ (1 / (M : ℝ))))) := by
      rw [← hC_rpow]
      exact (lt_div_iff₀ (by positivity)).mp hδ_bound
    have h2 : (b - lam) * hStar lam h *
        (lambdaH lam h / (e ^ 2 * hStar lam h * (C ^ 2 * C ^ (1 / (M : ℝ))))) =
        (b - lam) * lambdaH lam h / (e ^ 2 * C ^ 2 * C ^ (1 / (M : ℝ))) := by
      field_simp [hhstar_pos.ne', he_pos.ne', hC_pos.ne', hrpow_pos.ne']
    rw [h2] at h1
    have h3 : (2 * δ * Ω) * (e ^ 2 * C ^ 2 * C ^ (1 / (M : ℝ))) * ((N : ℝ) * gInf) <
        (b - lam) * lambdaH lam h := by
      have hmul := (lt_div_iff₀ (by positivity)).mp h1
      linarith [hmul]
    dsimp only [A]
    rw [lt_div_iff₀ (by positivity)]
    have hscale : (C ^ 2 / (b - lam) * (2 * δ * Ω * e)) *
        (e * (N : ℝ) * gInf * C ^ (1 / (M : ℝ))) =
        ((2 * δ * Ω) * (e ^ 2 * C ^ 2 * C ^ (1 / (M : ℝ))) * ((N : ℝ) * gInf)) / (b - lam) := by
      field_simp [hbc_pos.ne']
    rw [hscale, div_lt_iff₀ hbc_pos]
    linarith [h3]
  have hpow_lt : A ^ M < (lambdaH lam h / (e * (N : ℝ) * gInf * C ^ (1 / (M : ℝ)))) ^ M :=
    pow_lt_pow_left₀ hA_lt hA_pos.le hM_pos.ne'
  have hC_powM : (C ^ (1 / (M : ℝ))) ^ M = C := by
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
    rw [← Real.rpow_natCast (C ^ (1 / (M : ℝ))) M, ← Real.rpow_mul hC_pos.le,
      one_div_mul_cancel hM_ne, Real.rpow_one]
  have hpow_eq : (lambdaH lam h / (e * (N : ℝ) * gInf * C ^ (1 / (M : ℝ)))) ^ M =
      lambdaH lam h ^ M / (e ^ M * (N : ℝ) ^ M * gInf ^ M * C) := by
    rw [div_pow, mul_pow, mul_pow, mul_pow, hC_powM]
  rw [hpow_eq] at hpow_lt
  have hmul_g : A ^ M * gInf < lambdaH lam h ^ M / (e ^ M * (N : ℝ) ^ M * gInf ^ M * C) * gInf :=
    mul_lt_mul_of_pos_right hpow_lt hgInf
  have hM_split : M = (M - 1) + 1 := by omega
  have hrhs_split :
      lambdaH lam h ^ M / (e ^ M * (N : ℝ) ^ M * gInf ^ M * C) * gInf =
        (lambdaH lam h / (C * (N : ℝ) * e)) *
          (lambdaH lam h / (e * (N : ℝ) * gInf)) ^ (M - 1) := by
    conv_lhs => rw [hM_split]
    rw [pow_succ, pow_succ, pow_succ, pow_succ, div_pow, mul_pow, mul_pow]
    field_simp [he_pos.ne', hN_pos.ne', hgInf.ne', hC_pos.ne']
  rw [hrhs_split] at hmul_g
  have hfactor_le : (lambdaH lam h / (e * (N : ℝ) * gInf)) ^ (M - 1) ≤ 1 := by
    rcases hreg with rfl | hle
    · have hM1 : M - 1 = 0 := by simp [M]
      rw [hM1, pow_zero]
    · refine pow_le_one₀ (by positivity) ?_
      exact (div_le_one (by positivity)).mpr hle
  have hfinal : (lambdaH lam h / (C * (N : ℝ) * e)) *
      (lambdaH lam h / (e * (N : ℝ) * gInf)) ^ (M - 1) ≤
      lambdaH lam h / (C * (N : ℝ) * e) := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hfactor_le (div_nonneg hlamh_pos.le (by positivity))
  exact hmul_g.trans_le hfinal

/-- Corollary of `sufficient_conditions_item2` under the simpler condition `N = 2 ∨ lam ≤ gInf`
(in particular whenever `lam ≤ supNorm g`, as holds whenever at least one fold occurs). -/
theorem sufficient_conditions_item2_of_lam_le {Ω lam h δ b gInf : ℝ} {N : ℕ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (hh : 0 < h) (hh_lt : h < lam) (hlamb : lam < b) (hδ : 0 < δ)
    (hN : 2 ≤ N) (hgInf : 0 < gInf) (hreg : N = 2 ∨ lam ≤ gInf)
    (hδ_lt : δ < (b - lam) * hStar lam h * kappaFactor lam h b N / (2 * (N : ℝ) * Ω * gInf)) :
    S1Cond lam h δ b Ω N gInf ∧ S2Cond lam h δ b Ω N gInf := by
  refine sufficient_conditions_item2 hΩ hlam hh hh_lt hlamb hδ hN hgInf (hreg.imp_right ?_) hδ_lt
  intro hle
  have hlamh_lt : lambdaH lam h ≤ lam := by rw [lambdaH_def]; linarith
  have he_ge : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hN_ge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hmul : gInf ≤ Real.exp 1 * (N : ℝ) * gInf := by
    nlinarith [mul_le_mul he_ge hN_ge zero_le_one (Real.exp_pos 1).le]
  exact (hlamh_lt.trans hle).trans hmul

/-- **Lemma 3 (`lem:sufficient_conditions`), Item 2 (strengthened `(N + 1)`-separation form)**:
under `N = 2 ∨ lambdaH lam h ≤ Real.exp 1 * N * gInf` and
`δ < (b - lam) * hStar lam h * kappaFactor lam h b N / (2 * (N + 1) * Ω * gInf)`, both `S1Cond` and
`S2PlusOneCond` hold. -/
theorem sufficient_conditions_item2_plusOne {Ω lam h δ b gInf : ℝ} {N : ℕ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (hh : 0 < h) (hh_lt : h < lam) (hlamb : lam < b) (hδ : 0 < δ)
    (hN : 2 ≤ N) (hgInf : 0 < gInf)
    (hreg : N = 2 ∨ lambdaH lam h ≤ Real.exp 1 * (N : ℝ) * gInf)
    (hδ_lt :
      δ < (b - lam) * hStar lam h * kappaFactor lam h b N / (2 * ((N : ℝ) + 1) * Ω * gInf)) :
    S1Cond lam h δ b Ω N gInf ∧ S2PlusOneCond lam h δ b Ω N gInf := by
  have hbc_pos : 0 < b - lam := sub_pos.mpr hlamb
  have hhstar_pos : 0 < hStar lam h := hStar_pos hh hh_lt
  have hkap_pos : 0 < kappaFactor lam h b N := kappaFactor_pos hlam hh hh_lt hlamb N
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hden_le : 2 * (N : ℝ) * Ω * gInf ≤ 2 * ((N : ℝ) + 1) * Ω * gInf := by nlinarith
  have hδ_N : δ < (b - lam) * hStar lam h * kappaFactor lam h b N / (2 * (N : ℝ) * Ω * gInf) :=
    hδ_lt.trans_le (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le)
  have hs1 := (sufficient_conditions_item2 hΩ hlam hh hh_lt hlamb hδ hN hgInf hreg hδ_N).1
  refine ⟨hs1, ?_⟩
  rw [S2PlusOneCond_iff]
  have hkap_le : kappaFactor lam h b N ≤ 1 := by rw [kappaFactor_def]; exact min_le_left _ _
  have hδ_le : δ < (b - lam) * hStar lam h / (2 * ((N : ℝ) + 1) * Ω * gInf) := by
    refine hδ_lt.trans_le (div_le_div_of_nonneg_right ?_ (by positivity))
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hkap_le
      (mul_nonneg hbc_pos.le hhstar_pos.le)
  have hmul : δ * (2 * ((N : ℝ) + 1) * Ω * gInf) < (b - lam) * hStar lam h :=
    (lt_div_iff₀ (by positivity)).mp hδ_le
  have hdiv : ((N : ℝ) + 1) * (2 * δ * Ω * gInf / (b - lam)) < hStar lam h := by
    rw [← mul_div_assoc, div_lt_iff₀ hbc_pos]
    linarith [hmul]
  exact hdiv.le

private lemma supNorm_scaled_bandlimitedSinc :
    supNorm (fun x : ℝ ↦ (1 / 100 : ℝ) * MeasureTheory.bandlimitedSinc 1 x) =
      1 / (100 * Real.pi) := by
  let g : ℝ → ℝ := fun x ↦ (1 / 100 : ℝ) * MeasureTheory.bandlimitedSinc 1 x
  have hg_cont : Continuous g := continuous_const.mul (MeasureTheory.continuous_bandlimitedSinc 1)
  have hg_bl : MeasureTheory.IsRealBandLimited 1 g := by
    simpa only [Pi.smul_def, smul_eq_mul] using
      (MeasureTheory.isRealBandLimited_bandlimitedSinc zero_le_one).smul (1 / 100 : ℝ)
  have hpi : 0 < Real.pi := Real.pi_pos
  refine le_antisymm ?_ ?_
  · rw [supNorm_le_iff hg_cont hg_bl]
    intro x
    dsimp only [g]
    rw [MeasureTheory.bandlimitedSinc_apply, one_mul, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 100),
      abs_of_nonneg (div_nonneg zero_le_one hpi.le)]
    calc (1 / 100 : ℝ) * ((1 / Real.pi) * |Real.sinc x|)
        ≤ (1 / 100 : ℝ) * ((1 / Real.pi) * 1) := by
          gcongr; exact Real.abs_sinc_le_one x
      _ = 1 / (100 * Real.pi) := by ring
  · have h0 : g 0 = 1 / (100 * Real.pi) := by
      dsimp only [g]
      rw [MeasureTheory.bandlimitedSinc_apply, mul_zero, Real.sinc_zero]
      ring
    have habs0 : |g 0| = 1 / (100 * Real.pi) := by
      rw [h0, abs_of_pos (by positivity)]
    exact habs0 ▸ abs_le_supNorm hg_cont hg_bl 0

/-- **Erratum 3 counterexample to Lemma 3 (`lem:sufficient_conditions`), Item 2**: for `N = 3`,
`lam = 1`, `h = 1 / 2`, `b = 2`, `Ω = 1`, and the continuous `1`-band-limited signal
`g x = (1 / 100) * bandlimitedSinc 1 x` (with `supNorm g = 1 / (100 * π) > 0`), there exists
`δ > 0` strictly below `(b - lam) * hStar lam h * kappaFactor lam h b 3 / (2 * 3 * Ω * supNorm g)`
such that `¬ S1Cond lam h δ b Ω 3 (supNorm g)`. -/
theorem sufficient_conditions_item2_counterexample :
    let lam : ℝ := 1
    let h : ℝ := 1 / 2
    let b : ℝ := 2
    let Ω : ℝ := 1
    let N : ℕ := 3
    let g : ℝ → ℝ := fun x ↦ (1 / 100 : ℝ) * MeasureTheory.bandlimitedSinc 1 x
    Continuous g ∧ MeasureTheory.IsRealBandLimited Ω g ∧
      supNorm g = 1 / (100 * Real.pi) ∧ 0 < supNorm g ∧
      ∃ δ : ℝ, 0 < δ ∧
        δ < (b - lam) * hStar lam h * kappaFactor lam h b N / (2 * (N : ℝ) * Ω * supNorm g) ∧
        ¬ S1Cond lam h δ b Ω N (supNorm g) := by
  dsimp only
  let g : ℝ → ℝ := fun x ↦ (1 / 100 : ℝ) * MeasureTheory.bandlimitedSinc 1 x
  have hg_cont : Continuous g := continuous_const.mul (MeasureTheory.continuous_bandlimitedSinc 1)
  have hg_bl : MeasureTheory.IsRealBandLimited 1 g := by
    simpa only [g, Pi.smul_def, smul_eq_mul] using
      (MeasureTheory.isRealBandLimited_bandlimitedSinc zero_le_one).smul (1 / 100 : ℝ)
  have hsup : supNorm g = 1 / (100 * Real.pi) := supNorm_scaled_bandlimitedSinc
  have hsup_pos : 0 < supNorm g := by rw [hsup]; positivity
  refine ⟨hg_cont, hg_bl, hsup, hsup_pos, ?_⟩
  let e : ℝ := Real.exp 1
  have he_pos : 0 < e := Real.exp_pos 1
  have he_gt : 2 < e := by
    have h1 := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    dsimp only [e]; linarith
  have he_lt : e < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hpi_gt : 3 < Real.pi := Real.pi_gt_three
  have hC : asdmRatioC 1 2 = 3 := by rw [asdmRatioC_def]; norm_num
  have hlamh : lambdaH 1 (1 / 2) = 3 / 4 := by rw [lambdaH_def]; norm_num
  have hhstar : hStar 1 (1 / 2) = 1 / 2 := hStar_eq_left (by norm_num)
  have hpow3_ge : (9 : ℝ) ≤ (3 : ℝ) ^ ((5 : ℝ) / 2) := by
    have h1 : (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h1]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hkap_eq : kappaFactor 1 (1 / 2) 2 3 =
      (3 / 4 : ℝ) / (e ^ 2 * (1 / 2) * (3 : ℝ) ^ ((5 : ℝ) / 2)) := by
    rw [kappaFactor_def, hlamh, hhstar, hC]
    have hexp : (2 : ℝ) + 1 / ((3 : ℕ) - 1 : ℝ) = (5 : ℝ) / 2 := by norm_num
    rw [hexp]
    refine min_eq_right (div_le_one_of_le₀ ?_ (by positivity))
    nlinarith [hpow3_ge]
  let B : ℝ := Real.sqrt ((3 / 4 : ℝ) / (9 * e * supNorm g)) / (18 * e)
  let U : ℝ := (2 - 1) * hStar 1 (1 / 2) * kappaFactor 1 (1 / 2) 2 3 /
    (2 * ((3 : ℕ) : ℝ) * 1 * supNorm g)
  have hB_pos : 0 < B := by positivity
  have hU_pos : 0 < U := by
    dsimp only [U]
    rw [hhstar, hkap_eq]
    positivity
  have hB_sq : B ^ 2 = 1 / (3888 * e ^ 3 * supNorm g) := by
    dsimp only [B]
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp [he_pos.ne', hsup_pos.ne']
    ring
  have hpow5_sq : ((3 : ℝ) ^ ((5 : ℝ) / 2)) ^ 2 = 243 := by
    rw [← Real.rpow_natCast ((3 : ℝ) ^ ((5 : ℝ) / 2)) 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hU_eq : U = 1 / (8 * e ^ 2 * (3 : ℝ) ^ ((5 : ℝ) / 2) * supNorm g) := by
    dsimp only [U]
    rw [hhstar, hkap_eq]
    have hpow_ne : (3 : ℝ) ^ ((5 : ℝ) / 2) ≠ 0 := by positivity
    field_simp [he_pos.ne', hpow_ne, hsup_pos.ne']
    ring
  have hU_sq : U ^ 2 = 1 / (15552 * e ^ 4 * supNorm g ^ 2) := by
    rw [hU_eq, div_pow, one_pow, mul_pow, mul_pow, mul_pow, hpow5_sq]
    ring
  have h4eg : 4 * e * supNorm g < 1 := by
    rw [hsup]
    have h4e : 4 * e < 100 * Real.pi := by nlinarith [he_lt, hpi_gt]
    calc 4 * e * (1 / (100 * Real.pi)) = (4 * e) / (100 * Real.pi) := by ring
      _ < 1 := (div_lt_one (by positivity)).mpr h4e
  have hsq_lt : B ^ 2 < U ^ 2 := by
    rw [hB_sq, hU_sq]
    refine div_lt_div_of_pos_left zero_lt_one (by positivity) ?_
    calc 15552 * e ^ 4 * supNorm g ^ 2
        = (4 * e * supNorm g) * (3888 * e ^ 3 * supNorm g) := by ring
      _ < 1 * (3888 * e ^ 3 * supNorm g) := mul_lt_mul_of_pos_right h4eg (by positivity)
      _ = 3888 * e ^ 3 * supNorm g := one_mul _
  have hBU : B < U := lt_of_pow_lt_pow_left₀ 2 hU_pos.le hsq_lt
  have hδ_lt_U : (B + U) / 2 < U := by linarith
  refine ⟨(B + U) / 2, by linarith, hδ_lt_U, ?_⟩
  rw [S1Cond_iff, hC, hlamh]
  push Not
  have hB_lt_δ : B < (B + U) / 2 := by linarith
  have hsqrt_lt : Real.sqrt ((3 / 4 : ℝ) / (9 * e * supNorm g)) < 18 * e * ((B + U) / 2) := by
    have h1 := mul_lt_mul_of_pos_right hB_lt_δ (by positivity : 0 < 18 * e)
    dsimp only [B] at h1
    rw [div_mul_cancel₀ _ (by positivity : 18 * e ≠ 0)] at h1
    linarith [h1]
  have hsq_ge : (3 / 4 : ℝ) / (9 * e * supNorm g) < (18 * e * ((B + U) / 2)) ^ 2 := by
    have hsq := pow_lt_pow_left₀ hsqrt_lt (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hmul_g : (3 / 4 : ℝ) / (9 * e) < (18 * e * ((B + U) / 2)) ^ 2 * supNorm g := by
    have h1 := mul_lt_mul_of_pos_right hsq_ge hsup_pos
    have h2 : (3 / 4 : ℝ) / (9 * e * supNorm g) * supNorm g = (3 / 4 : ℝ) / (9 * e) := by
      field_simp [he_pos.ne', hsup_pos.ne']
    rwa [h2] at h1
  have hlhs_eq : ((3 : ℝ) ^ 2 / (2 - 1) * (2 * ((B + U) / 2) * 1 * e)) ^ (3 - 1) * supNorm g =
      (18 * e * ((B + U) / 2)) ^ 2 * supNorm g := by
    rw [show (3 : ℕ) - 1 = 2 by norm_num]
    ring
  have hrhs_eq : (3 / 4 : ℝ) / ((3 : ℝ) * ((3 : ℕ) : ℝ) * e) = (3 / 4 : ℝ) / (9 * e) := by
    rw [show ((3 : ℕ) : ℝ) = 3 by norm_num]
    ring
  rw [hlhs_eq, hrhs_eq]
  exact hmul_g.le

end Papers.arxiv_2208_10234
