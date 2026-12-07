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
public import PaperLib.Analysis.Fourier.BandLimitedSinc

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Single-Fold Threshold Localization, Recovery, and Erratum 1 (`arXiv:2208.10234v1`)

This module formalizes the single-fold recovery theory for Modulo Event-Driven Sampling (MEDS)
and documents the index discrepancy in the compiled threshold formula from Dorian Florescu and
Ayush Bhandari, *Time Encoding via Unlimited Sampling: Theory, Algorithms and Hardware
Validation* (`arXiv:2208.10234v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Envelope and threshold bounds**: `psiThreshold_le_phi0_left`,
  `psiThreshold_le_phi0_right`, `psiThreshold_le_phi1_left`, `psiThreshold_le_phi1_right`,
  `phi0_le_max_singleFold_left`, `phi1_le_max_singleFold_right`.
- **Lemma 2 (`lem:km_kM`) — Single-fold exceedance localization**:
  `singleFold_cluster_endpoints`, `singleFold_exceedanceSet_eq`, `lem_km_kM`.
- **Theorem 1 (`th:convergence_tau`) — Single-fold sign and time recovery**:
  `th_convergence_tau_of_cluster`, `th_convergence_tau`.
- **Sinc second-derivative bounds and Erratum 1 counterexample for `psiThresholdPaper`**:
  `bandlimitedSinc_eq_integral_cos`, `deriv_two_bandlimitedSinc_le`,
  `deriv_two_bandlimitedSinc_near_zero`, `lem_km_kM_paper_counterexample` (all inside
  `Papers.arxiv_2208_10234`).

## Source correspondence

In `main_new_AB_Arxiv.tex`:
- Section IV-B (`subsect:OneFold`, `lem:km_kM`, `eq:def_phi01`, `eq:km_kM`,
  `th:convergence_tau`, `eq:s_1`, `eq:tau1_err1`, `eq:tau1_err2`) and Section VI (`sect:Proofs`):
  envelope minimax inequalities, single-fold exceedance cluster localization, and sign/time
  estimation error bounds.

## Formalization Notes

- In `lem:km_kM` of `arXiv:2208.10234v1`, the compiled formula for `Ψ^N[k]` (`psiThresholdPaper`)
  writes `ϕ_{1,k-1}` at the third argument of the minimum instead of `ϕ_{1,k+1}` (`psiThreshold`),
  which corresponds to solving `k = K₁ - 1` for `K₁ = k + 1`. The theorem
  `lem_km_kM_paper_counterexample` exhibits a concrete strictly increasing grid `t`, continuous
  band-limited signal `g`, and single fold `τ₁ ∈ [t 10, t 11)` satisfying all hypotheses of
  `lem:km_kM` under `psiThresholdPaper` for which `9, 10 ∉ exceedanceSetPaper` and
  `sSup (exceedanceSetPaper ...) < 10 - 1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_10234

open MeasureTheory Set Filter Topology

/-! ### Section 1: Envelope and Threshold Bounds -/

/-- Upper bound `psiThreshold lam h t N (K₁ - N + 1) ≤ lambdaH lam h * phi0 t N K₁` for
`0 ≤ lambdaH lam h`. -/
theorem psiThreshold_le_phi0_left {lam h : ℝ} (hlam : 0 ≤ lambdaH lam h)
    (t : ℤ → ℝ) (N : ℕ) (K₁ : ℤ) :
    psiThreshold lam h t N (K₁ - (N : ℤ) + 1) ≤ lambdaH lam h * phi0 t N K₁ := by
  rw [psiThreshold_def, show K₁ - (N : ℤ) + 1 + (N : ℤ) - 1 = K₁ by omega]
  exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_left _ _)) hlam

/-- Upper bound `psiThreshold lam h t N (K₁ - N + 2) ≤ lambdaH lam h * phi0 t N K₁` for
`0 ≤ lambdaH lam h`. -/
theorem psiThreshold_le_phi0_right {lam h : ℝ} (hlam : 0 ≤ lambdaH lam h)
    (t : ℤ → ℝ) (N : ℕ) (K₁ : ℤ) :
    psiThreshold lam h t N (K₁ - (N : ℤ) + 2) ≤ lambdaH lam h * phi0 t N K₁ := by
  rw [psiThreshold_def, show K₁ - (N : ℤ) + 2 + (N : ℤ) - 2 = K₁ by omega]
  exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_right _ _)) hlam

/-- Upper bound `psiThreshold lam h t N (K₁ - 1) ≤ lambdaH lam h * phi1 t N K₁` for
`0 ≤ lambdaH lam h`. -/
theorem psiThreshold_le_phi1_left {lam h : ℝ} (hlam : 0 ≤ lambdaH lam h)
    (t : ℤ → ℝ) (N : ℕ) (K₁ : ℤ) :
    psiThreshold lam h t N (K₁ - 1) ≤ lambdaH lam h * phi1 t N K₁ := by
  rw [psiThreshold_def, show K₁ - 1 + 1 = K₁ by omega]
  exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hlam

/-- Upper bound `psiThreshold lam h t N K₁ ≤ lambdaH lam h * phi1 t N K₁` for
`0 ≤ lambdaH lam h`. -/
theorem psiThreshold_le_phi1_right {lam h : ℝ} (hlam : 0 ≤ lambdaH lam h)
    (t : ℤ → ℝ) (N : ℕ) (K₁ : ℤ) :
    psiThreshold lam h t N K₁ ≤ lambdaH lam h * phi1 t N K₁ := by
  rw [psiThreshold_def]
  exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hlam

private lemma envelope_minimax_aux {a b c p : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    a * b / (a + b + c) ≤ max (a * p) |c * p - b * (1 - p)| := by
  have hden : 0 < a + b + c := by linarith
  rcases le_total (b / (a + b + c)) p with hle | hge
  · have hmul : b ≤ p * (a + b + c) := (div_le_iff₀ hden).mp hle
    exact le_max_of_le_left ((div_le_iff₀ hden).mpr (by nlinarith [ha, hmul]))
  · have hmul : p * (a + b + c) ≤ b := (le_div_iff₀ hden).mp hge
    have hpos : 0 ≤ (b + c) * (b - p * (a + b + c)) :=
      mul_nonneg (by linarith) (sub_nonneg.mpr hmul)
    have hdiff_le : a * b / (a + b + c) ≤ -(c * p - b * (1 - p)) :=
      (div_le_iff₀ hden).mpr (by nlinarith [hpos])
    exact le_max_of_le_right (hdiff_le.trans (neg_le_abs _))

private lemma normalized_singleFold_abs_eq {t : ℤ → ℝ} (ht : StrictMono t) {N : ℕ}
    (hN : 2 ≤ N) {K₁ : ℤ} {τ₁ : ℝ} (hτ₁ : τ₁ ∈ Set.Icc (t K₁) (t (K₁ + 1))) {s₁ : ℝ}
    (hs₁ : s₁ ∈ ({1, -1} : Set ℝ)) {lam h : ℝ} (hlam : 0 < lambdaH lam h) (k : ℤ) :
    |nonuniformDiff t N (fun m ↦ primFoldResidual lam h [(τ₁, s₁)] (t m)) k| /
        (2 * lambdaH lam h) =
      |(|muKernel t K₁ N k| * ((t (K₁ + 1) - τ₁) / (t (K₁ + 1) - t K₁)) -
        |betaKernel t K₁ N k| * (1 - (t (K₁ + 1) - τ₁) / (t (K₁ + 1) - t K₁)))| := by
  have h2lam_pos : 0 < 2 * lambdaH lam h := by positivity
  have hs₁_abs : |s₁| = 1 := by rcases hs₁ with rfl | rfl <;> simp
  rw [nonuniformDiff_primFoldResidual_singleton ht hτ₁ s₁ lam h hN k, ← two_mul_lambdaH,
    abs_mul, abs_mul, hs₁_abs, one_mul, abs_of_pos h2lam_pos, mul_div_cancel_left₀ _ h2lam_pos.ne',
    abs_muKernel_mul_add_betaKernel_mul ht K₁ hN k]

/-- Left stencil envelope minimax bound: at least one of the left two normalized single-fold
response magnitudes `E (K₁ - N + 1)`, `E (K₁ - N + 2)` dominates `phi0 t N K₁`. -/
theorem phi0_le_max_singleFold_left {t : ℤ → ℝ} (ht : StrictMono t)
    {N : ℕ} (hN : 2 ≤ N) {K₁ : ℤ} {τ₁ : ℝ}
    (hτ₁ : τ₁ ∈ Set.Icc (t K₁) (t (K₁ + 1))) {s₁ : ℝ} (hs₁ : s₁ ∈ ({1, -1} : Set ℝ))
    {lam h : ℝ} (hlam : 0 < lambdaH lam h) :
    let E : ℤ → ℝ := fun k ↦
      |nonuniformDiff t N (fun m ↦ primFoldResidual lam h [(τ₁, s₁)] (t m)) k| /
        (2 * lambdaH lam h)
    phi0 t N K₁ ≤ max (E (K₁ - (N : ℤ) + 1)) (E (K₁ - (N : ℤ) + 2)) := by
  intro E
  set p : ℝ := (t (K₁ + 1) - τ₁) / (t (K₁ + 1) - t K₁)
  have hp : p ∈ Set.Icc 0 1 := foldWeight_mem_Icc ht hτ₁
  have hbeta0 : betaKernel t K₁ N (K₁ - (N : ℤ) + 1) = 0 :=
    (betaKernel_sign_char ht K₁ hN _).2 (by simp only [Set.mem_Icc]; omega)
  have hE1 : E (K₁ - (N : ℤ) + 1) = |muKernel t K₁ N (K₁ - (N : ℤ) + 1)| * p := by
    dsimp only [E]
    rw [normalized_singleFold_abs_eq ht hN hτ₁ hs₁ hlam, hbeta0, abs_zero, zero_mul, sub_zero,
      abs_of_nonneg (mul_nonneg (abs_nonneg _) hp.1)]
  have hE2 : E (K₁ - (N : ℤ) + 2) =
      |(|muKernel t K₁ N (K₁ - (N : ℤ) + 2)| * p -
        |betaKernel t K₁ N (K₁ - (N : ℤ) + 2)| * (1 - p))| :=
    normalized_singleFold_abs_eq ht hN hτ₁ hs₁ hlam _
  rw [phi0_def, hE1, hE2]
  exact envelope_minimax_aux (abs_pos.mpr (muKernel_left_pos ht K₁ hN).ne')
    (abs_pos.mpr (betaKernel_left_pos ht K₁ hN).ne') (abs_nonneg _)

/-- Right stencil envelope minimax bound: at least one of the right two normalized single-fold
response magnitudes `E (K₁ - 1)`, `E K₁` dominates `phi1 t N K₁`. -/
theorem phi1_le_max_singleFold_right {t : ℤ → ℝ} (ht : StrictMono t)
    {N : ℕ} (hN : 2 ≤ N) {K₁ : ℤ} {τ₁ : ℝ}
    (hτ₁ : τ₁ ∈ Set.Icc (t K₁) (t (K₁ + 1))) {s₁ : ℝ} (hs₁ : s₁ ∈ ({1, -1} : Set ℝ))
    {lam h : ℝ} (hlam : 0 < lambdaH lam h) :
    let E : ℤ → ℝ := fun k ↦
      |nonuniformDiff t N (fun m ↦ primFoldResidual lam h [(τ₁, s₁)] (t m)) k| /
        (2 * lambdaH lam h)
    phi1 t N K₁ ≤ max (E (K₁ - 1)) (E K₁) := by
  intro E
  set p : ℝ := (t (K₁ + 1) - τ₁) / (t (K₁ + 1) - t K₁)
  set q : ℝ := 1 - p
  have hq0 : 0 ≤ q := sub_nonneg.mpr (foldWeight_mem_Icc ht hτ₁).2
  have hmu0 : muKernel t K₁ N K₁ = 0 :=
    (muKernel_sign_char ht K₁ hN K₁).2 (by simp only [Set.mem_Icc]; omega)
  have hE2 : E K₁ = |betaKernel t K₁ N K₁| * q := by
    dsimp only [E]
    rw [normalized_singleFold_abs_eq ht hN hτ₁ hs₁ hlam, hmu0, abs_zero, zero_mul, zero_sub,
      abs_neg, abs_of_nonneg (mul_nonneg (abs_nonneg _) hq0)]
  have hE1 : E (K₁ - 1) =
      |(|betaKernel t K₁ N (K₁ - 1)| * q - |muKernel t K₁ N (K₁ - 1)| * (1 - q))| := by
    dsimp only [E]
    rw [normalized_singleFold_abs_eq ht hN hτ₁ hs₁ hlam (K₁ - 1),
      show 1 - q = p by dsimp only [q]; ring, ← abs_neg]
    congr 1; ring
  have ha : 0 < |betaKernel t K₁ N K₁| := abs_pos.mpr (by
    rw [← Function.mem_support, support_betaKernel ht K₁ hN]; exact ⟨by omega, le_rfl⟩)
  have hb : 0 < |muKernel t K₁ N (K₁ - 1)| := abs_pos.mpr (by
    rw [← Function.mem_support, support_muKernel ht K₁ hN]; exact ⟨by omega, le_rfl⟩)
  rw [phi1_def, mul_comm |muKernel t K₁ N (K₁ - 1)|,
    add_comm |muKernel t K₁ N (K₁ - 1)|, hE1, hE2, max_comm]
  exact envelope_minimax_aux ha hb (abs_nonneg _)

/-! ### Section 2: Lemma 2 (`lem:km_kM`) — Single-Fold Exceedance Localization -/

private lemma mem_exceedanceSet_of_envelope_le {lam h : ℝ} (hlam : 0 < lambdaH lam h)
    {t : ℤ → ℝ} {N : ℕ} {τ₁ s₁ : ℝ} {g : ℝ → ℝ} {X : ℤ → ℝ} {k : ℤ} {ϕ : ℝ}
    (hpsi : psiThreshold lam h t N k ≤ lambdaH lam h * ϕ)
    (hphi : ϕ ≤ |nonuniformDiff t N (fun m ↦ primFoldResidual lam h [(τ₁, s₁)] (t m)) k| /
      (2 * lambdaH lam h))
    (hG : |nonuniformDiff t N (fun m ↦ primG g (t m)) k| < psiThreshold lam h t N k)
    (hX : nonuniformDiff t N X k =
      nonuniformDiff t N (fun m ↦ primG g (t m)) k -
        nonuniformDiff t N (fun m ↦ primFoldResidual lam h [(τ₁, s₁)] (t m)) k) :
    k ∈ exceedanceSet lam h t N X := by
  have h2lam : 0 < 2 * lambdaH lam h := by positivity
  have hE_ge : 2 * psiThreshold lam h t N k ≤
      |nonuniformDiff t N (fun m ↦ primFoldResidual lam h [(τ₁, s₁)] (t m)) k| := by
    linarith [(le_div_iff₀ h2lam).mp hphi, hpsi]
  have hid : nonuniformDiff t N (fun m ↦ primFoldResidual lam h [(τ₁, s₁)] (t m)) k =
      nonuniformDiff t N (fun m ↦ primG g (t m)) k - nonuniformDiff t N X k := by linarith [hX]
  have htri : |nonuniformDiff t N (fun m ↦ primFoldResidual lam h [(τ₁, s₁)] (t m)) k| ≤
      |nonuniformDiff t N X k| + |nonuniformDiff t N (fun m ↦ primG g (t m)) k| := by
    rw [hid]; exact (abs_sub _ _).trans (by rw [add_comm])
  rw [mem_exceedanceSet_iff]; linarith

private lemma exists_mem_left_exceedanceSet {lam h : ℝ} (hlam : 0 < lambdaH lam h)
    {t : ℤ → ℝ} (ht : StrictMono t) {N : ℕ} (hN : 2 ≤ N)
    {K₁ : ℤ} {τ₁ : ℝ} (hτ₁ : τ₁ ∈ Set.Icc (t K₁) (t (K₁ + 1)))
    {s₁ : ℝ} (hs₁ : s₁ ∈ ({1, -1} : Set ℝ)) {g : ℝ → ℝ} {X : ℤ → ℝ}
    (hG_bd : ∀ k ∈ Set.Icc (K₁ - (N : ℤ) + 1) K₁,
      |nonuniformDiff t N (fun m ↦ primG g (t m)) k| < psiThreshold lam h t N k)
    (hX : ∀ k ∈ Set.Icc (K₁ - (N : ℤ) + 1) K₁,
      nonuniformDiff t N X k =
        nonuniformDiff t N (fun m ↦ primG g (t m)) k -
          nonuniformDiff t N (fun m ↦ primFoldResidual lam h [(τ₁, s₁)] (t m)) k) :
    ∃ k ∈ ({K₁ - (N : ℤ) + 1, K₁ - (N : ℤ) + 2} : Set ℤ),
      k ∈ exceedanceSet lam h t N X := by
  rcases le_max_iff.mp (phi0_le_max_singleFold_left ht hN hτ₁ hs₁ hlam) with h1 | h2
  · exact ⟨_, Or.inl rfl, mem_exceedanceSet_of_envelope_le hlam
      (psiThreshold_le_phi0_left hlam.le t N K₁) h1 (hG_bd _ ⟨le_rfl, by omega⟩)
      (hX _ ⟨le_rfl, by omega⟩)⟩
  · exact ⟨_, Or.inr rfl, mem_exceedanceSet_of_envelope_le hlam
      (psiThreshold_le_phi0_right hlam.le t N K₁) h2 (hG_bd _ ⟨by omega, by omega⟩)
      (hX _ ⟨by omega, by omega⟩)⟩

private lemma exists_mem_right_exceedanceSet {lam h : ℝ} (hlam : 0 < lambdaH lam h)
    {t : ℤ → ℝ} (ht : StrictMono t) {N : ℕ} (hN : 2 ≤ N)
    {K₁ : ℤ} {τ₁ : ℝ} (hτ₁ : τ₁ ∈ Set.Icc (t K₁) (t (K₁ + 1)))
    {s₁ : ℝ} (hs₁ : s₁ ∈ ({1, -1} : Set ℝ)) {g : ℝ → ℝ} {X : ℤ → ℝ}
    (hG_bd : ∀ k ∈ Set.Icc (K₁ - (N : ℤ) + 1) K₁,
      |nonuniformDiff t N (fun m ↦ primG g (t m)) k| < psiThreshold lam h t N k)
    (hX : ∀ k ∈ Set.Icc (K₁ - (N : ℤ) + 1) K₁,
      nonuniformDiff t N X k =
        nonuniformDiff t N (fun m ↦ primG g (t m)) k -
          nonuniformDiff t N (fun m ↦ primFoldResidual lam h [(τ₁, s₁)] (t m)) k) :
    ∃ k ∈ ({K₁ - 1, K₁} : Set ℤ), k ∈ exceedanceSet lam h t N X := by
  rcases le_max_iff.mp (phi1_le_max_singleFold_right ht hN hτ₁ hs₁ hlam) with h1 | h2
  · exact ⟨_, Or.inl rfl, mem_exceedanceSet_of_envelope_le hlam
      (psiThreshold_le_phi1_left hlam.le t N K₁) h1 (hG_bd _ ⟨by omega, by omega⟩)
      (hX _ ⟨by omega, by omega⟩)⟩
  · exact ⟨_, Or.inr rfl, mem_exceedanceSet_of_envelope_le hlam
      (psiThreshold_le_phi1_right hlam.le t N K₁) h2 (hG_bd _ ⟨by omega, le_rfl⟩)
      (hX _ ⟨by omega, le_rfl⟩)⟩

/-- Local single-fold cluster endpoint localization: for any finite set `C ⊆ [K₁ - N + 1, K₁]`
agreeing with `exceedanceSet lam h t N X` on `[K₁ - N + 1, K₁]` where `X` satisfies the
single-fold equation and `|𝒟^N G| < Ψ^N`, `C` is nonempty with `C.min' ∈ {K₁ - N + 1,
K₁ - N + 2}`, `C.max' ∈ {K₁ - 1, K₁}`, and `C.min' ≤ C.max'`. -/
theorem singleFold_cluster_endpoints {lam h : ℝ} (hlam : 0 < lambdaH lam h)
    {t : ℤ → ℝ} (ht : StrictMono t) {N : ℕ} (hN : 2 ≤ N)
    {K₁ : ℤ} {τ₁ : ℝ} (hτ₁ : τ₁ ∈ Set.Icc (t K₁) (t (K₁ + 1)))
    {s₁ : ℝ} (hs₁ : s₁ ∈ ({1, -1} : Set ℝ)) {g : ℝ → ℝ} {X : ℤ → ℝ}
    (hG_bd : ∀ k ∈ Set.Icc (K₁ - (N : ℤ) + 1) K₁,
      |nonuniformDiff t N (fun m ↦ primG g (t m)) k| < psiThreshold lam h t N k)
    (hX : ∀ k ∈ Set.Icc (K₁ - (N : ℤ) + 1) K₁,
      nonuniformDiff t N X k =
        nonuniformDiff t N (fun m ↦ primG g (t m)) k -
          nonuniformDiff t N (fun m ↦ primFoldResidual lam h [(τ₁, s₁)] (t m)) k)
    {C : Finset ℤ}
    (hC_sub : (C : Set ℤ) ⊆ Set.Icc (K₁ - (N : ℤ) + 1) K₁)
    (hC_mem : ∀ k ∈ Set.Icc (K₁ - (N : ℤ) + 1) K₁,
      k ∈ C ↔ k ∈ exceedanceSet lam h t N X) :
    C.Nonempty ∧
      ∀ hC : C.Nonempty,
        C.min' hC ∈ ({K₁ - (N : ℤ) + 1, K₁ - (N : ℤ) + 2} : Set ℤ) ∧
          C.max' hC ∈ ({K₁ - 1, K₁} : Set ℤ) ∧
          C.min' hC ≤ C.max' hC := by
  obtain ⟨k₁, hk₁_set, hk₁_exc⟩ := exists_mem_left_exceedanceSet hlam ht hN hτ₁ hs₁ hG_bd hX
  obtain ⟨k₂, hk₂_set, hk₂_exc⟩ := exists_mem_right_exceedanceSet hlam ht hN hτ₁ hs₁ hG_bd hX
  have hk₁_C : k₁ ∈ C :=
    (hC_mem k₁ (by rcases hk₁_set with rfl | rfl <;> exact ⟨by omega, by omega⟩)).mpr hk₁_exc
  have hk₂_C : k₂ ∈ C :=
    (hC_mem k₂ (by rcases hk₂_set with rfl | rfl <;> exact ⟨by omega, by omega⟩)).mpr hk₂_exc
  refine ⟨⟨k₁, hk₁_C⟩, fun hC ↦ ?_⟩
  have hmin_Icc := hC_sub (C.min'_mem hC); have hmax_Icc := hC_sub (C.max'_mem hC)
  have hmin_le : C.min' hC ≤ k₁ := C.min'_le k₁ hk₁_C
  have hle_max : k₂ ≤ C.max' hC := C.le_max' k₂ hk₂_C
  refine ⟨?_, ?_, C.min'_le _ (C.max'_mem hC)⟩
  · rcases hk₁_set with rfl | rfl <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;>
      have := hmin_Icc.1 <;> omega
  · rcases hk₂_set with rfl | rfl <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;>
      have := hmax_Icc.2 <;> omega

/-- Exact localization of the single-fold exceedance set `exceedanceSet lam h t N X` inside
`[K₁ - N + 1, K₁]`, intersecting both `{K₁ - N + 1, K₁ - N + 2}` and `{K₁ - 1, K₁}`. -/
theorem singleFold_exceedanceSet_eq {lam h : ℝ} (hlam : 0 < lambdaH lam h)
    {t : ℤ → ℝ} (ht : StrictMono t) {N : ℕ} (hN : 2 ≤ N)
    {K₁ : ℤ} {τ₁ : ℝ} (hτ₁ : τ₁ ∈ Set.Icc (t K₁) (t (K₁ + 1)))
    {s₁ : ℝ} (hs₁ : s₁ ∈ ({1, -1} : Set ℝ)) {g : ℝ → ℝ} {X : ℤ → ℝ}
    (hG_bd : ∀ k : ℤ,
      |nonuniformDiff t N (fun m ↦ primG g (t m)) k| < psiThreshold lam h t N k)
    (hX : ∀ k : ℤ,
      nonuniformDiff t N X k =
        nonuniformDiff t N (fun m ↦ primG g (t m)) k -
          nonuniformDiff t N (fun m ↦ primFoldResidual lam h [(τ₁, s₁)] (t m)) k) :
    exceedanceSet lam h t N X ⊆ Set.Icc (K₁ - (N : ℤ) + 1) K₁ ∧
      (∃ k ∈ ({K₁ - (N : ℤ) + 1, K₁ - (N : ℤ) + 2} : Set ℤ), k ∈ exceedanceSet lam h t N X) ∧
      (∃ k ∈ ({K₁ - 1, K₁} : Set ℤ), k ∈ exceedanceSet lam h t N X) := by
  refine ⟨fun k hk ↦ ?_,
    exists_mem_left_exceedanceSet hlam ht hN hτ₁ hs₁ (fun k _ ↦ hG_bd k) (fun k _ ↦ hX k),
    exists_mem_right_exceedanceSet hlam ht hN hτ₁ hs₁ (fun k _ ↦ hG_bd k) (fun k _ ↦ hX k)⟩
  by_contra hnot
  have hE0 := nonuniformDiff_primFoldResidual_singleton_eq_zero_of_notMem ht hτ₁ s₁ lam h hN hnot
  rw [mem_exceedanceSet_iff, hX k, hE0, sub_zero] at hk
  exact (not_le_of_gt (hG_bd k)) hk

private lemma int_csInf_mem {S : Set ℤ} (hne : S.Nonempty) (hbdd : BddBelow S) : sInf S ∈ S := by
  by_contra hnot
  have : sInf S + 1 ≤ sInf S := le_csInf hne fun x hx ↦ by
    have := csInf_le hbdd hx; have : x ≠ sInf S := fun h ↦ hnot (h ▸ hx); omega
  omega

private lemma int_csSup_mem {S : Set ℤ} (hne : S.Nonempty) (hbdd : BddAbove S) : sSup S ∈ S := by
  by_contra hnot
  have : sSup S ≤ sSup S - 1 := csSup_le hne fun x hx ↦ by
    have := le_csSup hbdd hx; have : x ≠ sSup S := fun h ↦ hnot (h ▸ hx); omega
  omega

/-- **Lemma 2 (`lem:km_kM`)**: Under `|𝒟^N G(t_k)| < Ψ^N[k]` and the single-fold measurement
equation on a strictly increasing grid `t` with `N ≥ 2`, the exceedance set
`exceedanceSet lam h t N X` is nonempty and bounded, and its minimum `km` and maximum `kM`
satisfy `km ∈ {K₁ - N + 1, K₁ - N + 2}`, `kM ∈ {K₁ - 1, K₁}`, and `km ≤ kM`. -/
theorem lem_km_kM {lam h : ℝ} (hlam : 0 < lambdaH lam h)
    {t : ℤ → ℝ} (ht : StrictMono t) {N : ℕ} (hN : 2 ≤ N)
    {K₁ : ℤ} {τ₁ : ℝ} (hτ₁ : τ₁ ∈ Set.Icc (t K₁) (t (K₁ + 1)))
    {s₁ : ℝ} (hs₁ : s₁ ∈ ({1, -1} : Set ℝ)) {g : ℝ → ℝ} {X : ℤ → ℝ}
    (hG_bd : ∀ k : ℤ,
      |nonuniformDiff t N (fun m ↦ primG g (t m)) k| < psiThreshold lam h t N k)
    (hX : ∀ k : ℤ,
      nonuniformDiff t N X k =
        nonuniformDiff t N (fun m ↦ primG g (t m)) k -
          nonuniformDiff t N (fun m ↦ primFoldResidual lam h [(τ₁, s₁)] (t m)) k) :
    (exceedanceSet lam h t N X).Nonempty ∧
      BddBelow (exceedanceSet lam h t N X) ∧ BddAbove (exceedanceSet lam h t N X) ∧
      let km := sInf (exceedanceSet lam h t N X)
      let kM := sSup (exceedanceSet lam h t N X)
      km ∈ ({K₁ - (N : ℤ) + 1, K₁ - (N : ℤ) + 2} : Set ℤ) ∧
        kM ∈ ({K₁ - 1, K₁} : Set ℤ) ∧ km ≤ kM := by
  obtain ⟨hsub, ⟨k₁, hk₁_set, hk₁_exc⟩, ⟨k₂, hk₂_set, hk₂_exc⟩⟩ :=
    singleFold_exceedanceSet_eq hlam ht hN hτ₁ hs₁ hG_bd hX
  have hne : (exceedanceSet lam h t N X).Nonempty := ⟨k₁, hk₁_exc⟩
  have hbb : BddBelow (exceedanceSet lam h t N X) := ⟨K₁ - (N : ℤ) + 1, fun _ hk ↦ (hsub hk).1⟩
  have hba : BddAbove (exceedanceSet lam h t N X) := ⟨K₁, fun _ hk ↦ (hsub hk).2⟩
  have hmin_Icc := hsub (int_csInf_mem hne hbb); have hmax_Icc := hsub (int_csSup_mem hne hba)
  have hmin_le : sInf (exceedanceSet lam h t N X) ≤ k₁ := csInf_le hbb hk₁_exc
  have hle_max : k₂ ≤ sSup (exceedanceSet lam h t N X) := le_csSup hba hk₂_exc
  refine ⟨hne, hbb, hba, ?_, ?_, csInf_le_csSup hne hbb hba⟩
  · rcases hk₁_set with rfl | rfl <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;>
      have := hmin_Icc.1 <;> omega
  · rcases hk₂_set with rfl | rfl <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;>
      have := hmax_Icc.2 <;> omega

/-! ### Section 3: Theorem 1 (`th:convergence_tau`) — Single-Fold Sign and Time Recovery -/

private lemma realSign_sub_eq_neg_realSign {a b θ : ℝ} (ha : |a| < θ) (hab : θ ≤ |a - b|) :
    realSign (a - b) = -realSign b := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · have hpos : 0 < a - b := by_contra fun hle ↦ by
      rw [not_lt] at hle; rw [abs_of_nonpos hle] at hab; linarith [(abs_lt.mp ha).1]
    rw [realSign_of_neg hb, realSign_of_pos hpos, neg_neg]
  · rw [sub_zero] at hab; exact absurd hab (not_le_of_gt ha)
  · have hneg : a - b < 0 := by_contra fun hge ↦ by
      rw [not_lt] at hge; rw [abs_of_nonneg hge] at hab; linarith [(abs_lt.mp ha).2]
    rw [realSign_of_pos hb, realSign_of_neg hneg]

private lemma singleFold_estFoldSign_eq {lam h : ℝ} (hlam : 0 < lambdaH lam h)
    {t : ℤ → ℝ} (ht : StrictMono t) {N : ℕ} (hN : 2 ≤ N)
    {K₁ : ℤ} {τ₁ : ℝ} (hτ₁ : τ₁ ∈ Set.Icc (t K₁) (t (K₁ + 1)))
    {s₁ : ℝ} (hs₁ : s₁ ∈ ({1, -1} : Set ℝ)) {g : ℝ → ℝ} {X : ℤ → ℝ} {km : ℤ}
    (hkm_mem : km ∈ ({K₁ - (N : ℤ) + 1, K₁ - (N : ℤ) + 2} : Set ℤ))
    (hkm_exc : km ∈ exceedanceSet lam h t N X)
    (hkm_min : km = K₁ - (N : ℤ) + 2 → (K₁ - (N : ℤ) + 1) ∉ exceedanceSet lam h t N X)
    (hG_left : |nonuniformDiff t N (fun m ↦ primG g (t m)) (K₁ - (N : ℤ) + 1)| <
      psiThreshold lam h t N (K₁ - (N : ℤ) + 1))
    (hG_km : |nonuniformDiff t N (fun m ↦ primG g (t m)) km| < psiThreshold lam h t N km)
    (hX : ∀ k ∈ ({K₁ - (N : ℤ) + 1, km} : Set ℤ),
      nonuniformDiff t N X k =
        nonuniformDiff t N (fun m ↦ primG g (t m)) k -
          nonuniformDiff t N (fun m ↦ primFoldResidual lam h [(τ₁, s₁)] (t m)) k) :
    estFoldSign t N X km = s₁ := by
  have hXkm := hX km (Or.inr rfl)
  rw [mem_exceedanceSet_iff] at hkm_exc
  rw [estFoldSign_def, hXkm, realSign_sub_eq_neg_realSign hG_km (hXkm ▸ hkm_exc), neg_neg]
  set p : ℝ := (t (K₁ + 1) - τ₁) / (t (K₁ + 1) - t K₁)
  have hp : p ∈ Set.Icc 0 1 := foldWeight_mem_Icc ht hτ₁
  have hs₁_sign : realSign s₁ = s₁ := by
    rcases hs₁ with rfl | rfl
    · exact realSign_of_pos zero_lt_one
    · exact realSign_of_neg (by norm_num)
  have h2lam_pos : 0 < 2 * lambdaH lam h := by positivity
  rw [nonuniformDiff_primFoldResidual_singleton ht hτ₁ s₁ lam h hN km, ← two_mul_lambdaH,
    realSign_mul, realSign_mul, hs₁_sign, realSign_of_pos h2lam_pos, mul_one]
  suffices hpos : 0 < muKernel t K₁ N km * p + betaKernel t K₁ N km * (1 - p) by
    rw [realSign_of_pos hpos, mul_one]
  have hbeta0 : betaKernel t K₁ N (K₁ - (N : ℤ) + 1) = 0 :=
    (betaKernel_sign_char ht K₁ hN _).2 (by simp only [Set.mem_Icc]; omega)
  rcases hkm_mem with hkm1 | hkm2
  · subst hkm1
    have hp_pos : 0 < p := lt_of_le_of_ne hp.1 fun hp0 ↦ by
      have hp0' : (t (K₁ + 1) - τ₁) / (t (K₁ + 1) - t K₁) = 0 := hp0.symm
      have hE0 : nonuniformDiff t N (fun m ↦ primFoldResidual lam h [(τ₁, s₁)] (t m))
          (K₁ - (N : ℤ) + 1) = 0 := by
        rw [nonuniformDiff_primFoldResidual_singleton ht hτ₁ s₁ lam h hN, hp0', hbeta0]; ring
      rw [hXkm, hE0, sub_zero] at hkm_exc
      exact (not_le_of_gt hG_km) hkm_exc
    rw [hbeta0, zero_mul, add_zero]
    exact mul_pos (muKernel_left_pos ht K₁ hN) hp_pos
  · have hnot_exc := hkm_min hkm2
    rw [mem_exceedanceSet_iff, not_le] at hnot_exc
    have hXleft := hX (K₁ - (N : ℤ) + 1) (Or.inl rfl)
    have htri : |nonuniformDiff t N (fun m ↦ primFoldResidual lam h [(τ₁, s₁)] (t m))
        (K₁ - (N : ℤ) + 1)| ≤
        |nonuniformDiff t N X (K₁ - (N : ℤ) + 1)| +
          |nonuniformDiff t N (fun m ↦ primG g (t m)) (K₁ - (N : ℤ) + 1)| := by
      have hid : nonuniformDiff t N (fun m ↦ primFoldResidual lam h [(τ₁, s₁)] (t m))
          (K₁ - (N : ℤ) + 1) =
          nonuniformDiff t N (fun m ↦ primG g (t m)) (K₁ - (N : ℤ) + 1) -
            nonuniformDiff t N X (K₁ - (N : ℤ) + 1) := by linarith
      rw [hid]; exact (abs_sub _ _).trans (by rw [add_comm])
    have hE_lt : |nonuniformDiff t N (fun m ↦ primFoldResidual lam h [(τ₁, s₁)] (t m))
        (K₁ - (N : ℤ) + 1)| < 2 * psiThreshold lam h t N (K₁ - (N : ℤ) + 1) := by linarith
    have hnorm_left : |nonuniformDiff t N (fun m ↦ primFoldResidual lam h [(τ₁, s₁)] (t m))
        (K₁ - (N : ℤ) + 1)| / (2 * lambdaH lam h) =
        |muKernel t K₁ N (K₁ - (N : ℤ) + 1)| * p := by
      rw [normalized_singleFold_abs_eq ht hN hτ₁ hs₁ hlam, hbeta0, abs_zero, zero_mul, sub_zero,
        abs_of_nonneg (mul_nonneg (abs_nonneg _) hp.1)]
    have hphi_lt : |muKernel t K₁ N (K₁ - (N : ℤ) + 1)| * p < phi0 t N K₁ := by
      have h2psi : 2 * psiThreshold lam h t N (K₁ - (N : ℤ) + 1) ≤
          phi0 t N K₁ * (2 * lambdaH lam h) := by
        linarith [psiThreshold_le_phi0_left hlam.le t N K₁]
      rw [← hnorm_left]; exact (div_lt_iff₀ h2lam_pos).mpr (lt_of_lt_of_le hE_lt h2psi)
    rw [hkm2]
    set a : ℝ := |muKernel t K₁ N (K₁ - (N : ℤ) + 1)|
    set b : ℝ := |betaKernel t K₁ N (K₁ - (N : ℤ) + 2)|
    set c : ℝ := |muKernel t K₁ N (K₁ - (N : ℤ) + 2)|
    have ha : 0 < a := abs_pos.mpr (muKernel_left_pos ht K₁ hN).ne'
    have hb_pos : 0 < betaKernel t K₁ N (K₁ - (N : ℤ) + 2) := betaKernel_left_pos ht K₁ hN
    have hb_eq : betaKernel t K₁ N (K₁ - (N : ℤ) + 2) = b := (abs_of_pos hb_pos).symm
    have hc_eq : muKernel t K₁ N (K₁ - (N : ℤ) + 2) = -c := by
      dsimp only [c]; rw [abs_of_nonpos (muKernel_second_nonpos ht K₁ hN), neg_neg]
    rw [phi0_def] at hphi_lt
    change a * p < a * b / (a + b + c) at hphi_lt
    have hden_pos : 0 < a + b + c := by positivity
    have hmul_lt : a * p * (a + b + c) < a * b := (lt_div_iff₀ hden_pos).mp hphi_lt
    have hsum_lt : (a + b + c) * p < b := by nlinarith [ha, hmul_lt]
    rw [hb_eq, hc_eq]; nlinarith [ha, hp.1, hsum_lt]

/-- **Theorem 1 (`th:convergence_tau`) — Cluster form**: for any cluster endpoints `(km, kM)`
satisfying the Lemma 2 containment and boundary properties around `K₁`, `estFoldSign t N X km`
recovers `s₁`, `estFoldTime t N km kM` lies in `[t K₁, t (K₁ + 1)]`, `kM - km` takes one of
the three values `N - 1`, `N - 2`, `N - 3`, and the time error satisfies `≤ Tmax / 2` in Cases 1
and 3 and `≤ Tmax` in Case 2. -/
theorem th_convergence_tau_of_cluster {lam h Tmin Tmax : ℝ} (hlam : 0 < lambdaH lam h)
    {t : ℤ → ℝ} (ht : IsSeparatedSamplingGrid Tmin Tmax t) {N : ℕ} (hN : 2 ≤ N)
    {K₁ : ℤ} {τ₁ : ℝ} (hτ₁ : τ₁ ∈ Set.Icc (t K₁) (t (K₁ + 1)))
    {s₁ : ℝ} (hs₁ : s₁ ∈ ({1, -1} : Set ℝ)) {g : ℝ → ℝ} {X : ℤ → ℝ} {km kM : ℤ}
    (hkm_mem : km ∈ ({K₁ - (N : ℤ) + 1, K₁ - (N : ℤ) + 2} : Set ℤ))
    (hkM_mem : kM ∈ ({K₁ - 1, K₁} : Set ℤ))
    (hkm_le : km ≤ kM)
    (hkm_exc : km ∈ exceedanceSet lam h t N X)
    (hkm_min : km = K₁ - (N : ℤ) + 2 → (K₁ - (N : ℤ) + 1) ∉ exceedanceSet lam h t N X)
    (hG_left : |nonuniformDiff t N (fun m ↦ primG g (t m)) (K₁ - (N : ℤ) + 1)| <
      psiThreshold lam h t N (K₁ - (N : ℤ) + 1))
    (hG_km : |nonuniformDiff t N (fun m ↦ primG g (t m)) km| <
      psiThreshold lam h t N km)
    (hX : ∀ k ∈ ({K₁ - (N : ℤ) + 1, km} : Set ℤ),
      nonuniformDiff t N X k =
        nonuniformDiff t N (fun m ↦ primG g (t m)) k -
          nonuniformDiff t N (fun m ↦ primFoldResidual lam h [(τ₁, s₁)] (t m)) k) :
    estFoldSign t N X km = s₁ ∧
      estFoldTime t N km kM ∈ Set.Icc (t K₁) (t (K₁ + 1)) ∧
      kM - km ∈ ({(N : ℤ) - 1, (N : ℤ) - 2, (N : ℤ) - 3} : Set ℤ) ∧
      (kM - km = (N : ℤ) - 1 → |τ₁ - estFoldTime t N km kM| ≤ Tmax / 2) ∧
      (kM - km = (N : ℤ) - 2 → |τ₁ - estFoldTime t N km kM| ≤ Tmax) ∧
      (kM - km = (N : ℤ) - 3 → |τ₁ - estFoldTime t N km kM| ≤ Tmax / 2) ∧
      |τ₁ - estFoldTime t N km kM| ≤ Tmax := by
  have hs_eq := singleFold_estFoldSign_eq hlam ht.strictMono hN hτ₁ hs₁ hkm_mem hkm_exc
    hkm_min hG_left hG_km hX
  obtain ⟨hTmin, hTle, hstep⟩ := isSeparatedSamplingGrid_iff.mp ht
  have hTmax_pos : 0 < Tmax := hTmin.trans_le hTle
  have hgap_K₁ : t (K₁ + 1) - t K₁ ≤ Tmax := (hstep K₁).2
  have ht_le : t K₁ ≤ t (K₁ + 1) := (ht.strictMono (by omega : K₁ < K₁ + 1)).le
  have hmid_mem : (t K₁ + t (K₁ + 1)) / 2 ∈ Set.Icc (t K₁) (t (K₁ + 1)) :=
    ⟨by linarith, by linarith⟩
  have hmid_err : |τ₁ - (t K₁ + t (K₁ + 1)) / 2| ≤ Tmax / 2 :=
    abs_le.mpr ⟨by linarith [hτ₁.1, hgap_K₁], by linarith [hτ₁.2, hgap_K₁]⟩
  have hdiff_cases :
      kM - km = (N : ℤ) - 1 ∨ kM - km = (N : ℤ) - 2 ∨ kM - km = (N : ℤ) - 3 := by
    rcases hkm_mem with rfl | rfl <;> rcases hkM_mem with rfl | rfl <;> omega
  have h1 : kM - km = (N : ℤ) - 1 →
      estFoldTime t N km kM ∈ Set.Icc (t K₁) (t (K₁ + 1)) ∧
        |τ₁ - estFoldTime t N km kM| ≤ Tmax / 2 := fun hcase ↦ by
    have hkM_eq : kM = K₁ := by
      rcases hkm_mem with rfl | rfl <;> rcases hkM_mem with rfl | rfl <;> omega
    rw [estFoldTime_of_sub_eq_sub_one t N hcase, hkM_eq]; exact ⟨hmid_mem, hmid_err⟩
  have h2 : kM - km = (N : ℤ) - 2 →
      estFoldTime t N km kM ∈ Set.Icc (t K₁) (t (K₁ + 1)) ∧
        |τ₁ - estFoldTime t N km kM| ≤ Tmax := fun hcase ↦ by
    rw [estFoldTime_of_sub_eq_sub_two t N hcase]
    rcases hkM_mem with rfl | rfl
    · rw [show K₁ - 1 + 1 = K₁ by omega]
      exact ⟨⟨le_rfl, ht_le⟩, abs_le.mpr ⟨by linarith [hτ₁.1], by linarith [hτ₁.2, hgap_K₁]⟩⟩
    · exact ⟨⟨ht_le, le_rfl⟩, abs_le.mpr ⟨by linarith [hτ₁.1, hgap_K₁], by linarith [hτ₁.2]⟩⟩
  have h3 : kM - km = (N : ℤ) - 3 →
      estFoldTime t N km kM ∈ Set.Icc (t K₁) (t (K₁ + 1)) ∧
        |τ₁ - estFoldTime t N km kM| ≤ Tmax / 2 := fun hcase ↦ by
    have hkM_eq : kM = K₁ - 1 := by
      rcases hkm_mem with rfl | rfl <;> rcases hkM_mem with rfl | rfl <;> omega
    rw [estFoldTime_of_sub_eq_sub_three t N hcase, hkM_eq,
      show K₁ - 1 + 1 = K₁ by omega, show K₁ - 1 + 2 = K₁ + 1 by omega]
    exact ⟨hmid_mem, hmid_err⟩
  rcases hdiff_cases with hc | hc | hc
  · exact ⟨hs_eq, (h1 hc).1, Or.inl hc, fun _ ↦ (h1 hc).2, fun h ↦ by omega,
      fun h ↦ by omega, by linarith [(h1 hc).2, hTmax_pos]⟩
  · exact ⟨hs_eq, (h2 hc).1, Or.inr (Or.inl hc), fun h ↦ by omega,
      fun _ ↦ (h2 hc).2, fun h ↦ by omega, (h2 hc).2⟩
  · exact ⟨hs_eq, (h3 hc).1, Or.inr (Or.inr hc), fun h ↦ by omega,
      fun h ↦ by omega, fun _ ↦ (h3 hc).2, by linarith [(h3 hc).2, hTmax_pos]⟩

/-- **Theorem 1 (`th:convergence_tau`)**: Under `|𝒟^N G(t_k)| < Ψ^N[k]` and the single-fold
measurement equation on a `(Tmin, Tmax)`-separated grid `t` with `N ≥ 2`, setting
`km = sInf (exceedanceSet lam h t N X)` and `kM = sSup (exceedanceSet lam h t N X)` yields
exact fold sign recovery `estFoldSign t N X km = s₁` and fold time accuracy
`|τ₁ - estFoldTime t N km kM| ≤ Tmax` (and `≤ Tmax / 2` in Cases 1 and 3). -/
theorem th_convergence_tau {lam h Tmin Tmax : ℝ} (hlam : 0 < lambdaH lam h)
    {t : ℤ → ℝ} (ht : IsSeparatedSamplingGrid Tmin Tmax t) {N : ℕ} (hN : 2 ≤ N)
    {K₁ : ℤ} {τ₁ : ℝ} (hτ₁ : τ₁ ∈ Set.Icc (t K₁) (t (K₁ + 1)))
    {s₁ : ℝ} (hs₁ : s₁ ∈ ({1, -1} : Set ℝ)) {g : ℝ → ℝ} {X : ℤ → ℝ}
    (hG_bd : ∀ k : ℤ,
      |nonuniformDiff t N (fun m ↦ primG g (t m)) k| < psiThreshold lam h t N k)
    (hX : ∀ k : ℤ,
      nonuniformDiff t N X k =
        nonuniformDiff t N (fun m ↦ primG g (t m)) k -
          nonuniformDiff t N (fun m ↦ primFoldResidual lam h [(τ₁, s₁)] (t m)) k) :
    let km := sInf (exceedanceSet lam h t N X)
    let kM := sSup (exceedanceSet lam h t N X)
    estFoldSign t N X km = s₁ ∧
      estFoldTime t N km kM ∈ Set.Icc (t K₁) (t (K₁ + 1)) ∧
      kM - km ∈ ({(N : ℤ) - 1, (N : ℤ) - 2, (N : ℤ) - 3} : Set ℤ) ∧
      (kM - km = (N : ℤ) - 1 → |τ₁ - estFoldTime t N km kM| ≤ Tmax / 2) ∧
      (kM - km = (N : ℤ) - 2 → |τ₁ - estFoldTime t N km kM| ≤ Tmax) ∧
      (kM - km = (N : ℤ) - 3 → |τ₁ - estFoldTime t N km kM| ≤ Tmax / 2) ∧
      |τ₁ - estFoldTime t N km kM| ≤ Tmax := by
  obtain ⟨hne, hbb, _, hkm_mem, hkM_mem, hkm_le⟩ :=
    lem_km_kM hlam ht.strictMono hN hτ₁ hs₁ hG_bd hX
  exact th_convergence_tau_of_cluster hlam ht hN hτ₁ hs₁ hkm_mem hkM_mem hkm_le
    (int_csInf_mem hne hbb) (fun _ hmem ↦ by have := csInf_le hbb hmem; omega)
    (hG_bd _) (hG_bd _) (fun k _ ↦ hX k)

/-! ### Section 4: Sinc Second-Derivative Bounds and Erratum 1 Counterexample -/

/-- Cosine integral representation of the `Ω`-band-limited reproducing kernel `bandlimitedSinc`:
for `0 < Ω` and all `u : ℝ`, `bandlimitedSinc Ω u = (1 / (2 * π)) * ∫ ξ in (-Ω)..Ω, cos (ξ * u)`.
-/
theorem bandlimitedSinc_eq_integral_cos {Ω : ℝ} (hΩ : 0 < Ω) (u : ℝ) :
    bandlimitedSinc Ω u = (1 / (2 * Real.pi)) * ∫ ξ in (-Ω)..Ω, Real.cos (ξ * u) := by
  by_cases hu : u = 0
  · subst hu
    simp only [bandlimitedSinc_def, mul_zero, Real.sinc_zero, mul_one, Real.cos_zero,
      intervalIntegral.integral_const, smul_eq_mul]
    field_simp [Real.pi_ne_zero]; ring
  · rw [bandlimitedSinc_eq_sin_div hu]
    have hd : ∀ ξ ∈ Set.uIcc (-Ω) Ω,
        HasDerivAt (fun x : ℝ ↦ Real.sin (x * u) / u) (Real.cos (ξ * u)) ξ := fun ξ _ ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ x * u) u ξ := by
        simpa using (hasDerivAt_id ξ).mul_const u
      simpa [mul_div_cancel_right₀ _ hu] using hlin.sin.div_const u
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun ξ ↦ Real.cos (ξ * u)).intervalIntegrable _ _)]
    rw [show (-Ω) * u = -(Ω * u) by ring, Real.sin_neg]
    field_simp [Real.pi_ne_zero, hu]; ring

private lemma hasDerivAt_sinc_Ioc {Ω : ℝ} (hΩ : 0 < Ω) (u : ℝ) (F F' : ℝ → ℝ → ℝ) (bound : ℝ)
    (hFm : ∀ x, AEStronglyMeasurable (F x) (volume.restrict (Set.Ioc (-Ω) Ω)))
    (hFi : IntervalIntegrable (F u) volume (-Ω) Ω)
    (hF'm : AEStronglyMeasurable (F' u) (volume.restrict (Set.Ioc (-Ω) Ω)))
    (hbd : ∀ ξ ∈ Set.Ioc (-Ω) Ω, ∀ x, ‖F' x ξ‖ ≤ bound)
    (hd : ∀ ξ x, HasDerivAt (F · ξ) (F' x ξ) x) :
    HasDerivAt (fun x ↦ (1 / (2 * Real.pi)) * ∫ ξ in Set.Ioc (-Ω) Ω, F x ξ)
      ((1 / (2 * Real.pi)) * ∫ ξ in (-Ω)..Ω, F' u ξ) u := by
  have hint := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ)
    (μ := volume.restrict (Set.Ioc (-Ω) Ω)) (F := F) (F' := F') (bound := fun _ ↦ bound)
    Filter.univ_mem (Filter.Eventually.of_forall hFm) hFi.1 hF'm
    ((ae_restrict_mem measurableSet_Ioc).mono fun ξ hξ x _ ↦ hbd ξ hξ x)
    (intervalIntegrable_const (μ := volume) (a := -Ω) (b := Ω) (c := bound)).1
    (Filter.Eventually.of_forall fun ξ x _ ↦ hd ξ x)).2
  rw [← intervalIntegral.integral_of_le (by linarith : -Ω ≤ Ω)] at hint
  exact hint.const_mul (1 / (2 * Real.pi))

private lemma hasDerivAt_bandlimitedSinc {Ω : ℝ} (hΩ : 0 < Ω) (u : ℝ) :
    HasDerivAt (bandlimitedSinc Ω)
      ((1 / (2 * Real.pi)) * ∫ ξ in (-Ω)..Ω, -ξ * Real.sin (ξ * u)) u := by
  have hfun : bandlimitedSinc Ω =
      fun x : ℝ ↦ (1 / (2 * Real.pi)) * ∫ ξ in Set.Ioc (-Ω) Ω, Real.cos (ξ * x) :=
    funext fun x ↦ by
      rw [bandlimitedSinc_eq_integral_cos hΩ x, intervalIntegral.integral_of_le (by linarith)]
  rw [hfun]
  refine hasDerivAt_sinc_Ioc hΩ u (fun x ξ ↦ Real.cos (ξ * x))
    (fun x ξ ↦ -ξ * Real.sin (ξ * x)) Ω
    (fun x ↦ (by fun_prop : Continuous fun ξ ↦ Real.cos (ξ * x)).aestronglyMeasurable)
    ((by fun_prop : Continuous fun ξ ↦ Real.cos (ξ * u)).intervalIntegrable (-Ω) Ω)
    (by fun_prop : Continuous fun ξ ↦ -ξ * Real.sin (ξ * u)).aestronglyMeasurable
    (fun ξ hξ x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_neg]
      exact (mul_le_mul (abs_le.mpr ⟨hξ.1.le, hξ.2⟩) (Real.abs_sin_le_one _)
        (abs_nonneg _) hΩ.le).trans_eq (mul_one Ω))
    (fun ξ x ↦ by
      have hlin : HasDerivAt (fun y : ℝ ↦ ξ * y) ξ x := by
        simpa using (hasDerivAt_id x).const_mul ξ
      convert hlin.cos using 1; ring)

private lemma hasDerivAt_deriv_bandlimitedSinc {Ω : ℝ} (hΩ : 0 < Ω) (u : ℝ) :
    HasDerivAt (deriv (bandlimitedSinc Ω))
      (-(1 / (2 * Real.pi)) * ∫ ξ in (-Ω)..Ω, ξ ^ 2 * Real.cos (ξ * u)) u := by
  have hfun : deriv (bandlimitedSinc Ω) =
      fun x : ℝ ↦ (1 / (2 * Real.pi)) * ∫ ξ in Set.Ioc (-Ω) Ω, -ξ * Real.sin (ξ * x) :=
    funext fun x ↦ by
      rw [(hasDerivAt_bandlimitedSinc hΩ x).deriv, intervalIntegral.integral_of_le (by linarith)]
  have hneg_eq : (1 / (2 * Real.pi)) * (∫ ξ in (-Ω)..Ω, -(ξ ^ 2 * Real.cos (ξ * u))) =
      -(1 / (2 * Real.pi)) * ∫ ξ in (-Ω)..Ω, ξ ^ 2 * Real.cos (ξ * u) := by
    rw [intervalIntegral.integral_neg]; ring
  rw [hfun, ← hneg_eq]
  refine hasDerivAt_sinc_Ioc hΩ u (fun x ξ ↦ -ξ * Real.sin (ξ * x))
    (fun x ξ ↦ -(ξ ^ 2 * Real.cos (ξ * x))) (Ω ^ 2)
    (fun x ↦ (by fun_prop : Continuous fun ξ ↦ -ξ * Real.sin (ξ * x)).aestronglyMeasurable)
    ((by fun_prop : Continuous fun ξ ↦ -ξ * Real.sin (ξ * u)).intervalIntegrable (-Ω) Ω)
    (by fun_prop : Continuous fun ξ ↦ -(ξ ^ 2 * Real.cos (ξ * u))).aestronglyMeasurable
    (fun ξ hξ x ↦ by
      have hsq : ξ ^ 2 ≤ Ω ^ 2 := by nlinarith [abs_le.mp (abs_le.mpr ⟨hξ.1.le, hξ.2⟩)]
      rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ξ)]
      exact (mul_le_mul hsq (Real.abs_cos_le_one _) (abs_nonneg _) (sq_nonneg Ω)).trans_eq
        (mul_one _))
    (fun ξ x ↦ by
      have hlin : HasDerivAt (fun y : ℝ ↦ ξ * y) ξ x := by
        simpa using (hasDerivAt_id x).const_mul ξ
      convert hlin.sin.const_mul (-ξ) using 1; ring)

private lemma iteratedDeriv_two_bandlimitedSinc {Ω : ℝ} (hΩ : 0 < Ω) (u : ℝ) :
    iteratedDeriv 2 (bandlimitedSinc Ω) u =
      -(1 / (2 * Real.pi)) * ∫ ξ in (-Ω)..Ω, ξ ^ 2 * Real.cos (ξ * u) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (hasDerivAt_deriv_bandlimitedSinc hΩ u).deriv

private lemma integral_sq_Icc_symm (Ω : ℝ) : ∫ ξ in (-Ω)..Ω, ξ ^ 2 = 2 * Ω ^ 3 / 3 := by
  have hd : ∀ ξ ∈ Set.uIcc (-Ω) Ω, HasDerivAt (fun x : ℝ ↦ x ^ 3 / 3) (ξ ^ 2) ξ := fun ξ _ ↦ by
    convert (hasDerivAt_pow 3 ξ).div_const 3 using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_id.pow 2).intervalIntegrable _ _)]
  ring

/-- Global sharp bound `|iteratedDeriv 2 (bandlimitedSinc Ω) u| ≤ Ω ^ 3 / (3 * π)` for `0 < Ω`.
-/
theorem deriv_two_bandlimitedSinc_le {Ω : ℝ} (hΩ : 0 < Ω) (u : ℝ) :
    |iteratedDeriv 2 (bandlimitedSinc Ω) u| ≤ Ω ^ 3 / (3 * Real.pi) := by
  rw [iteratedDeriv_two_bandlimitedSinc hΩ u, abs_mul, abs_neg,
    abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
  have h1 : |∫ ξ in (-Ω)..Ω, ξ ^ 2 * Real.cos (ξ * u)| ≤
      ∫ ξ in (-Ω)..Ω, |ξ ^ 2 * Real.cos (ξ * u)| :=
    intervalIntegral.abs_integral_le_integral_abs (by linarith)
  have h2 : (∫ ξ in (-Ω)..Ω, |ξ ^ 2 * Real.cos (ξ * u)|) ≤ ∫ ξ in (-Ω)..Ω, ξ ^ 2 :=
    intervalIntegral.integral_mono_on (by linarith)
      ((by fun_prop : Continuous fun ξ : ℝ ↦ ξ ^ 2 * Real.cos (ξ * u)).abs.intervalIntegrable
        (-Ω) Ω)
      ((continuous_id.pow 2).intervalIntegrable (-Ω) Ω) fun ξ _ ↦ by
        rw [abs_mul, abs_of_nonneg (sq_nonneg ξ)]
        exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (sq_nonneg ξ)).trans_eq
          (mul_one _)
  have hid : (1 / (2 * Real.pi)) * ∫ ξ in (-Ω)..Ω, ξ ^ 2 = Ω ^ 3 / (3 * Real.pi) := by
    rw [integral_sq_Icc_symm Ω]; field_simp [Real.pi_ne_zero]
  exact (mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)).trans_eq hid

/-- Near-origin quadratic error bound for `iteratedDeriv 2 (bandlimitedSinc Ω)`:
for `0 < Ω` and `|u| ≤ 9`,
`|iteratedDeriv 2 (bandlimitedSinc Ω) u + Ω ^ 3 / (3 * π)| ≤ Ω ^ 5 * 81 / (3 * π)`. -/
theorem deriv_two_bandlimitedSinc_near_zero {Ω : ℝ} (hΩ : 0 < Ω) {u : ℝ} (hu : |u| ≤ 9) :
    |iteratedDeriv 2 (bandlimitedSinc Ω) u + Ω ^ 3 / (3 * Real.pi)| ≤
      Ω ^ 5 * 81 / (3 * Real.pi) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hint1 : IntervalIntegrable (fun ξ : ℝ ↦ ξ ^ 2) volume (-Ω) Ω :=
    (continuous_id.pow 2).intervalIntegrable (-Ω) Ω
  have hint2 : IntervalIntegrable (fun ξ : ℝ ↦ ξ ^ 2 * Real.cos (ξ * u)) volume (-Ω) Ω :=
    (by fun_prop : Continuous fun ξ : ℝ ↦ ξ ^ 2 * Real.cos (ξ * u)).intervalIntegrable (-Ω) Ω
  have hsum_eq : iteratedDeriv 2 (bandlimitedSinc Ω) u + Ω ^ 3 / (3 * Real.pi) =
      (1 / (2 * Real.pi)) * ∫ ξ in (-Ω)..Ω, ξ ^ 2 * (1 - Real.cos (ξ * u)) := by
    have hcube : Ω ^ 3 / (3 * Real.pi) = (1 / (2 * Real.pi)) * ∫ ξ in (-Ω)..Ω, ξ ^ 2 := by
      rw [integral_sq_Icc_symm Ω]; field_simp [hpi.ne']
    rw [iteratedDeriv_two_bandlimitedSinc hΩ u, hcube,
      show -(1 / (2 * Real.pi)) * (∫ ξ in (-Ω)..Ω, ξ ^ 2 * Real.cos (ξ * u)) +
          (1 / (2 * Real.pi)) * (∫ ξ in (-Ω)..Ω, ξ ^ 2) =
        (1 / (2 * Real.pi)) * ((∫ ξ in (-Ω)..Ω, ξ ^ 2) -
          ∫ ξ in (-Ω)..Ω, ξ ^ 2 * Real.cos (ξ * u)) by ring,
      ← intervalIntegral.integral_sub hint1 hint2]
    congr 1; exact intervalIntegral.integral_congr fun ξ _ ↦ by ring
  have hpt : ∀ ξ ∈ Set.Icc (-Ω) Ω,
      0 ≤ ξ ^ 2 * (1 - Real.cos (ξ * u)) ∧
        ξ ^ 2 * (1 - Real.cos (ξ * u)) ≤ (81 * Ω ^ 2 / 2) * ξ ^ 2 := fun ξ hξ ↦ by
    have hcos_eq : 1 - Real.cos (ξ * u) = 2 * Real.sin (ξ * u / 2) ^ 2 := by
      have h2 := Real.cos_two_mul (ξ * u / 2)
      have hsc := Real.sin_sq_add_cos_sq (ξ * u / 2)
      rw [show 2 * (ξ * u / 2) = ξ * u by ring] at h2; linarith
    have hsin_sq : Real.sin (ξ * u / 2) ^ 2 ≤ (ξ * u / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (ξ * u / 2)), ← sq_abs (ξ * u / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
    have hξu : (ξ * u) ^ 2 ≤ (Ω * 9) ^ 2 := by
      rw [← sq_abs (ξ * u), abs_mul]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul (abs_le.mpr hξ) hu (abs_nonneg u) hΩ.le) 2
    exact ⟨mul_nonneg (sq_nonneg ξ) (sub_nonneg.mpr (Real.cos_le_one _)),
      (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg ξ)).trans_eq (mul_comm _ _)⟩
  have hint_le : (∫ ξ in (-Ω)..Ω, ξ ^ 2 * (1 - Real.cos (ξ * u))) ≤
      (81 * Ω ^ 2 / 2) * (2 * Ω ^ 3 / 3) := by
    rw [← integral_sq_Icc_symm Ω, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by linarith)
      ((by fun_prop : Continuous fun ξ : ℝ ↦ ξ ^ 2 * (1 - Real.cos (ξ * u))).intervalIntegrable
        (-Ω) Ω)
      (hint1.const_mul _) fun ξ hξ ↦ (hpt ξ hξ).2
  have hint_nn : 0 ≤ ∫ ξ in (-Ω)..Ω, ξ ^ 2 * (1 - Real.cos (ξ * u)) :=
    intervalIntegral.integral_nonneg (by linarith) fun ξ hξ ↦ (hpt ξ hξ).1
  rw [hsum_eq, abs_of_nonneg (mul_nonneg (by positivity) hint_nn)]
  have hfin : (1 / (2 * Real.pi)) * ((81 * Ω ^ 2 / 2) * (2 * Ω ^ 3 / 3)) ≤
      Ω ^ 5 * 81 / (3 * Real.pi) := by
    rw [show (1 / (2 * Real.pi)) * ((81 * Ω ^ 2 / 2) * (2 * Ω ^ 3 / 3)) =
      Ω ^ 5 * 81 / (6 * Real.pi) by ring]
    gcongr; linarith
  exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans hfin

private def counterGrid (k : ℤ) : ℝ :=
  (k : ℝ) + (if 11 ≤ k then 9 else 0) + (if 12 ≤ k then 1 else 0) + (if 13 ≤ k then 4 else 0)

private lemma counterGrid_strictMono : StrictMono counterGrid := fun a b hab ↦ by
  dsimp only [counterGrid]; have : (a : ℝ) < (b : ℝ) := Int.cast_lt.mpr hab; split_ifs <;> linarith

private lemma counterGrid_step (k : ℤ) :
    counterGrid (k + 1) - counterGrid k =
      if k = 10 then 10 else if k = 11 then 2 else if k = 12 then 5 else 1 := by
  dsimp only [counterGrid]; split_ifs <;> first | omega | (push_cast; ring)

private lemma counterGrid_sub_of_le_ten {a b : ℤ} (ha : a ≤ 10) (hb : b ≤ 10) :
    counterGrid a - counterGrid b = ((a - b : ℤ) : ℝ) := by
  dsimp only [counterGrid]; split_ifs <;> first | omega | (push_cast; ring)

private lemma counterGrid_sub_of_thirteen_le {a b : ℤ} (ha : 13 ≤ a) (hb : 13 ≤ b) :
    counterGrid a - counterGrid b = ((a - b : ℤ) : ℝ) := by
  dsimp only [counterGrid]; split_ifs <;> first | omega | (push_cast; ring)

private lemma muKernel_three_eval (t : ℤ → ℝ) (l j : ℤ) :
    muKernel t l 3 j =
      if j = l - 2 then 1 / ((t (l + 1) - t (l - 1)) * (t (l + 1) - t (l - 2)))
      else if j = l - 1 then -1 / ((t (l + 1) - t (l - 1)) * (t (l + 2) - t (l - 1)))
      else 0 := by
  rw [muKernel_succ t l (by omega : 2 ≤ 2) j, muKernel_two, muKernel_two,
    show j + ((2 + 1 : ℕ) : ℤ) = j + 3 by omega]
  by_cases hj2 : j = l - 2
  · subst hj2
    rw [show l - 2 + 1 = l - 1 by omega, show l - 2 + 3 = l + 1 by omega,
      ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc,
      ite_eq_right_iff.mpr fun hc ↦ absurd hc (by omega : l - 2 ≠ l - 1),
      ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc,
      show l - 1 + 2 = l + 1 by omega, sub_zero, div_div]
  · by_cases hj1 : j = l - 1
    · subst hj1
      rw [show l - 1 + 3 = l + 2 by omega, ite_eq_right_iff.mpr fun hc ↦ absurd hc hj2,
        ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc,
        ite_eq_right_iff.mpr fun hc ↦ absurd hc (by omega : l - 1 + 1 ≠ l - 1),
        ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc,
        show l - 1 + 2 = l + 1 by omega, zero_sub, neg_div, div_div, neg_div]
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hj2,
        ite_eq_right_iff.mpr fun hc ↦ absurd hc hj1,
        ite_eq_right_iff.mpr fun hc ↦ absurd hc (by omega : j + 1 ≠ l - 1),
        ite_eq_right_iff.mpr fun hc ↦ absurd hc hj1, sub_self, zero_div]

private lemma phi0_eq_of_uniform_three {t : ℤ → ℝ} {l : ℤ}
    (h1 : t (l + 1) - t (l - 1) = 2) (h2 : t (l + 1) - t (l - 2) = 3)
    (h3 : t (l + 2) - t l = 2) (h4 : t (l + 2) - t (l - 1) = 3) :
    phi0 t 3 l = 1 / 18 := by
  rw [phi0_def]; simp only [betaKernel_eq_muKernel_add_one, muKernel_three_eval]
  split_ifs <;> first | omega | (
    rw [show l + 1 + 1 = l + 2 by omega, show l + 1 - 1 = l by omega,
      show l + 1 - 2 = l - 1 by omega, h1, h2, h3, h4]; norm_num)

private lemma phi1_eq_of_uniform_three {t : ℤ → ℝ} {l : ℤ}
    (h1 : t (l + 1) - t (l - 1) = 2) (h2 : t (l + 2) - t (l - 1) = 3)
    (h3 : t (l + 2) - t l = 2) (h4 : t (l + 3) - t l = 3) :
    phi1 t 3 l = 1 / 18 := by
  rw [phi1_def]; simp only [betaKernel_eq_muKernel_add_one, muKernel_three_eval]
  split_ifs <;> first | omega | (
    rw [show l + 1 + 1 = l + 2 by omega, show l + 1 + 2 = l + 3 by omega,
      show l + 1 - 1 = l by omega, show l + 1 - 2 = l - 1 by omega, h1, h2, h3, h4]; norm_num)

private lemma phi0_counterGrid_ge (l : ℤ) : 1 / 534 ≤ phi0 counterGrid 3 l := by
  by_cases hl_lo : l ≤ 8
  · refine (phi0_eq_of_uniform_three ?_ ?_ ?_ ?_).ge.trans' (by norm_num)
    all_goals rw [counterGrid_sub_of_le_ten (by omega) (by omega)]; norm_num
  · by_cases hl_hi : 15 ≤ l
    · refine (phi0_eq_of_uniform_three ?_ ?_ ?_ ?_).ge.trans' (by norm_num)
      all_goals rw [counterGrid_sub_of_thirteen_le (by omega) (by omega)]; norm_num
    · have : l ∈ Set.Icc 9 14 := ⟨by omega, by omega⟩
      rcases this with ⟨_, _⟩
      interval_cases l <;>
        · rw [phi0_def]; simp_rw [betaKernel_eq_muKernel_add_one, muKernel_three_eval]
          norm_num [counterGrid]

private lemma phi1_counterGrid_ge (l : ℤ) : 1 / 534 ≤ phi1 counterGrid 3 l := by
  by_cases hl_lo : l ≤ 7
  · refine (phi1_eq_of_uniform_three ?_ ?_ ?_ ?_).ge.trans' (by norm_num)
    all_goals rw [counterGrid_sub_of_le_ten (by omega) (by omega)]; norm_num
  · by_cases hl_hi : 14 ≤ l
    · refine (phi1_eq_of_uniform_three ?_ ?_ ?_ ?_).ge.trans' (by norm_num)
      all_goals rw [counterGrid_sub_of_thirteen_le (by omega) (by omega)]; norm_num
    · have : l ∈ Set.Icc 8 13 := ⟨by omega, by omega⟩
      rcases this with ⟨_, _⟩
      interval_cases l <;>
        · rw [phi1_def]; simp_rw [betaKernel_eq_muKernel_add_one, muKernel_three_eval]
          norm_num [counterGrid]

private lemma psiThresholdPaper_counterGrid_ge (k : ℤ) :
    (1 / 712 : ℝ) ≤ psiThresholdPaper 1 (1 / 2) counterGrid 3 k := by
  rw [psiThresholdPaper_def, show lambdaH 1 (1 / 2) = 3 / 4 by rw [lambdaH_def]; norm_num]
  have hmin : (1 / 534 : ℝ) ≤
      min (min (phi0 counterGrid 3 (k + (3 : ℕ) - 1)) (phi0 counterGrid 3 (k + (3 : ℕ) - 2)))
        (min (phi1 counterGrid 3 (k - 1)) (phi1 counterGrid 3 k)) :=
    le_min (le_min (phi0_counterGrid_ge _) (phi0_counterGrid_ge _))
      (le_min (phi1_counterGrid_ge _) (phi1_counterGrid_ge _))
  linarith

private lemma iteratedDeriv_two_scaled_sinc_shift {Ω A c : ℝ} (hΩ : 0 < Ω) (ξ : ℝ) :
    iteratedDeriv 2 (fun x : ℝ ↦ A * bandlimitedSinc Ω (x - c)) ξ =
      A * iteratedDeriv 2 (bandlimitedSinc Ω) (ξ - c) := by
  have heq1 : deriv (fun y : ℝ ↦ A * bandlimitedSinc Ω (y - c)) =
      fun x : ℝ ↦ A * deriv (bandlimitedSinc Ω) (x - c) := funext fun x ↦ by
    have hc := (hasDerivAt_bandlimitedSinc hΩ (x - c)).comp x ((hasDerivAt_id x).sub_const c)
    rw [← (hasDerivAt_bandlimitedSinc hΩ (x - c)).deriv] at hc
    exact (by simpa [mul_one] using hc.const_mul A :
      HasDerivAt (fun y : ℝ ↦ A * bandlimitedSinc Ω (y - c))
        (A * deriv (bandlimitedSinc Ω) (x - c)) x).deriv
  have hc2 := (hasDerivAt_deriv_bandlimitedSinc hΩ (ξ - c)).comp ξ ((hasDerivAt_id ξ).sub_const c)
  rw [← (hasDerivAt_deriv_bandlimitedSinc hΩ (ξ - c)).deriv] at hc2
  have hd2 : HasDerivAt (fun x : ℝ ↦ A * deriv (bandlimitedSinc Ω) (x - c))
      (A * deriv (deriv (bandlimitedSinc Ω)) (ξ - c)) ξ := by
    simpa [mul_one] using hc2.const_mul A
  rw [iteratedDeriv_succ, iteratedDeriv_one, heq1, hd2.deriv, iteratedDeriv_succ,
    iteratedDeriv_one]

/-- **Erratum 1 counterexample (`lem:km_kM` under `psiThresholdPaper`)**: under the section-local
single-fold and strictly increasing grid hypotheses of `lem:km_kM`, exhibits a strictly
increasing grid `t`, a continuous `10⁻⁴`-band-limited signal `g`, a single fold `τ₁ ∈ [t 10, t 11)`,
and `X k = primG g (t k) - primFoldResidual 1 (1 / 2) [(τ₁, 1)] (t k)` satisfying
`|𝒟³ G(t_k)| < Ψ_paper³[k]` for all `k : ℤ`, yet `9, 10 ∉ exceedanceSetPaper` and
`sSup (exceedanceSetPaper ...) < 10 - 1`, refuting the compiled index `ϕ_{1,k-1}` in `lem:km_kM`
(by `moduloFoldList_sum_snd_eq_zero`, a nonzero-fold `moduloFoldList` on `PW_Ω` always has even
fold count). -/
theorem lem_km_kM_paper_counterexample :
    ∃ (t : ℤ → ℝ) (g : ℝ → ℝ) (X : ℤ → ℝ) (τ₁ : ℝ),
      StrictMono t ∧ t 0 = 0 ∧
        (∀ k : ℤ, t (k + 1) - t k =
          if k = 10 then 10 else if k = 11 then 2 else if k = 12 then 5 else 1) ∧
        Continuous g ∧ IsRealBandLimited (1 / 10000) g ∧ τ₁ ∈ Set.Ico (t 10) (t 11) ∧
        (∀ k : ℤ, X k = primG g (t k) - primFoldResidual 1 (1 / 2) [(τ₁, 1)] (t k)) ∧
        (∀ k : ℤ, |nonuniformDiff t 3 (fun m ↦ primG g (t m)) k| <
            psiThresholdPaper 1 (1 / 2) t 3 k) ∧
        9 ∉ exceedanceSetPaper 1 (1 / 2) t 3 X ∧
        10 ∉ exceedanceSetPaper 1 (1 / 2) t 3 X ∧
        (exceedanceSetPaper 1 (1 / 2) t 3 X).Nonempty ∧
        BddAbove (exceedanceSetPaper 1 (1 / 2) t 3 X) ∧
        sSup (exceedanceSetPaper 1 (1 / 2) t 3 X) < 10 - 1 := by
  let Ω : ℝ := 1 / 10000; let M : ℝ := 69 / 50000; let A : ℝ := 18 * Real.pi * M / Ω ^ 3
  let p : ℝ := 63 / 100; let τ₁ : ℝ := counterGrid 11 - p * (counterGrid 11 - counterGrid 10)
  let g : ℝ → ℝ := fun x ↦ A * bandlimitedSinc Ω (x - 18)
  let X : ℤ → ℝ := fun k ↦
    primG g (counterGrid k) - primFoldResidual 1 (1 / 2) [(τ₁, 1)] (counterGrid k)
  have hΩ : 0 < Ω := by dsimp only [Ω]; norm_num
  have hpi : 0 < Real.pi := Real.pi_pos
  have hA_pos : 0 < A := by dsimp only [A, M, Ω]; positivity
  have hτ₁_val : τ₁ = 137 / 10 := by dsimp only [τ₁, p]; norm_num [counterGrid]
  have hτ₁_Ico : τ₁ ∈ Set.Ico (counterGrid 10) (counterGrid 11) := by
    rw [hτ₁_val]; norm_num [counterGrid]
  have hτ₁_Icc : τ₁ ∈ Set.Icc (counterGrid 10) (counterGrid 11) := Set.Ico_subset_Icc_self hτ₁_Ico
  have hg_cont : Continuous g :=
    continuous_const.mul ((continuous_bandlimitedSinc Ω).comp (continuous_id.sub continuous_const))
  have hg_bl : IsRealBandLimited Ω g := (isRealBandLimited_bandlimitedSinc_sub hΩ.le 18).smul A
  have hidA : A * (Ω ^ 3 / (3 * Real.pi)) / 6 = M := by
    dsimp only [A]; field_simp [hΩ.ne', hpi.ne']; ring
  have hG_bd_M : ∀ k : ℤ,
      |nonuniformDiff counterGrid 3 (fun m ↦ primG g (counterGrid m)) k| ≤ M := fun k ↦ by
    obtain ⟨ξ, _, hξ⟩ := exists_iteratedDeriv_nonuniformDiff_primG (by omega : 1 ≤ 3)
      counterGrid_strictMono hg_cont hg_bl k
    rw [hξ, show (3 - 1 : ℕ) = 2 by rfl, iteratedDeriv_two_scaled_sinc_shift hΩ ξ, abs_div,
      abs_mul, abs_of_pos hA_pos, show ((Nat.factorial 3 : ℕ) : ℝ) = 6 by norm_num,
      abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    have hbd := deriv_two_bandlimitedSinc_le hΩ (ξ - 18)
    exact (by gcongr : A * |iteratedDeriv 2 (bandlimitedSinc Ω) (ξ - 18)| / 6 ≤
      A * (Ω ^ 3 / (3 * Real.pi)) / 6).trans_eq hidA
  have hG_bd : ∀ k : ℤ,
      |nonuniformDiff counterGrid 3 (fun m ↦ primG g (counterGrid m)) k| <
        psiThresholdPaper 1 (1 / 2) counterGrid 3 k := fun k ↦
    (hG_bd_M k).trans_lt ((by dsimp only [M]; norm_num : M < 1 / 712).trans_le
      (psiThresholdPaper_counterGrid_ge k))
  have hG_near : ∀ {k : ℤ}, counterGrid 9 ≤ counterGrid k → counterGrid (k + 3) ≤ counterGrid 13 →
      |nonuniformDiff counterGrid 3 (fun m ↦ primG g (counterGrid m)) k + M| ≤
        M * Ω ^ 2 * 81 := fun {k} hk_lo hk_hi ↦ by
    obtain ⟨ξ, hξ_Icc, hξ⟩ := exists_iteratedDeriv_nonuniformDiff_primG (by omega : 1 ≤ 3)
      counterGrid_strictMono hg_cont hg_bl k
    rw [show (k + ((3 : ℕ) : ℤ)) = k + 3 by omega] at hξ_Icc
    have ht9 : counterGrid 9 = 9 := by norm_num [counterGrid]
    have ht13 : counterGrid 13 = 27 := by norm_num [counterGrid]
    have hnear := deriv_two_bandlimitedSinc_near_zero hΩ (u := ξ - 18) (abs_le.mpr
      ⟨by linarith [hξ_Icc.1, hk_lo, ht9], by linarith [hξ_Icc.2, hk_hi, ht13]⟩)
    have hid2 : nonuniformDiff counterGrid 3 (fun m ↦ primG g (counterGrid m)) k + M =
        (A / 6) * (iteratedDeriv 2 (bandlimitedSinc Ω) (ξ - 18) + Ω ^ 3 / (3 * Real.pi)) := by
      rw [hξ, show (3 - 1 : ℕ) = 2 by rfl, iteratedDeriv_two_scaled_sinc_shift hΩ ξ,
        show ((Nat.factorial 3 : ℕ) : ℝ) = 6 by norm_num, ← hidA]; ring
    rw [hid2, abs_mul, abs_of_pos (by positivity : 0 < A / 6)]
    refine (mul_le_mul_of_nonneg_left hnear (by positivity)).trans_eq ?_
    dsimp only [A]; field_simp [hΩ.ne', hpi.ne']; ring
  have hX_sub : ∀ k : ℤ, nonuniformDiff counterGrid 3 X k =
      nonuniformDiff counterGrid 3 (fun m ↦ primG g (counterGrid m)) k -
        nonuniformDiff counterGrid 3 (fun m ↦ primFoldResidual 1 (1 / 2) [(τ₁, 1)]
          (counterGrid m)) k := fun k ↦ nonuniformDiff_sub counterGrid 3 _ _ k
  have hE_eval : ∀ k : ℤ,
      nonuniformDiff counterGrid 3 (fun m ↦ primFoldResidual 1 (1 / 2) [(τ₁, 1)] (counterGrid m))
        k = (3 / 2) * (muKernel counterGrid 10 3 k * (63 / 100) +
          betaKernel counterGrid 10 3 k * (37 / 100)) := fun k ↦ by
    rw [nonuniformDiff_primFoldResidual_singleton counterGrid_strictMono hτ₁_Icc 1 1 (1 / 2)
      (by omega : 2 ≤ 3) k, show (counterGrid (10 + 1) - τ₁) /
      (counterGrid (10 + 1) - counterGrid 10) = 63 / 100 by rw [hτ₁_val]; norm_num [counterGrid]]
    ring
  have hnot9 : 9 ∉ exceedanceSetPaper 1 (1 / 2) counterGrid 3 X := by
    have hpsi9 : psiThresholdPaper 1 (1 / 2) counterGrid 3 9 = 1 / 576 := by
      rw [psiThresholdPaper_def, lambdaH_def]
      simp_rw [phi0_def, phi1_def, betaKernel_eq_muKernel_add_one, muKernel_three_eval]
      norm_num [counterGrid]
    have hE9 : (3 / 2 : ℝ) * (muKernel counterGrid 10 3 9 * (63 / 100) +
        betaKernel counterGrid 10 3 9 * (37 / 100)) = -(1047 / 343200) := by
      simp_rw [betaKernel_eq_muKernel_add_one, muKernel_three_eval]; norm_num [counterGrid]
    have hG9 := abs_le.mp
      (hG_near le_rfl (counterGrid_strictMono.monotone (by omega : (12 : ℤ) ≤ 13)))
    rw [mem_exceedanceSetPaper_iff, not_le, hpsi9, hX_sub 9, hE_eval 9, hE9, abs_lt]
    dsimp only [M, Ω] at hG9; exact ⟨by linarith [hG9.1], by linarith [hG9.2]⟩
  have hnot10 : 10 ∉ exceedanceSetPaper 1 (1 / 2) counterGrid 3 X := by
    have hpsi10 : psiThresholdPaper 1 (1 / 2) counterGrid 3 10 = 1 / 712 := by
      rw [psiThresholdPaper_def, lambdaH_def]
      simp_rw [phi0_def, phi1_def, betaKernel_eq_muKernel_add_one, muKernel_three_eval]
      norm_num [counterGrid]
    have hE10 : (3 / 2 : ℝ) * (muKernel counterGrid 10 3 10 * (63 / 100) +
        betaKernel counterGrid 10 3 10 * (37 / 100)) = -(37 / 13600) := by
      simp_rw [betaKernel_eq_muKernel_add_one, muKernel_three_eval]; norm_num [counterGrid]
    have hG10 := abs_le.mp
      (hG_near (counterGrid_strictMono.monotone (by omega : (9 : ℤ) ≤ 10)) le_rfl)
    rw [mem_exceedanceSetPaper_iff, not_le, hpsi10, hX_sub 10, hE_eval 10, hE10, abs_lt]
    dsimp only [M, Ω] at hG10; exact ⟨by linarith [hG10.1], by linarith [hG10.2]⟩
  have hmem8 : 8 ∈ exceedanceSetPaper 1 (1 / 2) counterGrid 3 X := by
    have hpsi8 : psiThresholdPaper 1 (1 / 2) counterGrid 3 8 = 1 / 576 := by
      rw [psiThresholdPaper_def, lambdaH_def]
      simp_rw [phi0_def, phi1_def, betaKernel_eq_muKernel_add_one, muKernel_three_eval]
      norm_num [counterGrid]
    have hE8 : (3 / 2 : ℝ) * (muKernel counterGrid 10 3 8 * (63 / 100) +
        betaKernel counterGrid 10 3 8 * (37 / 100)) = 63 / 8800 := by
      simp_rw [betaKernel_eq_muKernel_add_one, muKernel_three_eval]; norm_num [counterGrid]
    have hG8 := abs_le.mp (hG_bd_M 8)
    rw [mem_exceedanceSetPaper_iff, hpsi8, hX_sub 8, hE_eval 8, hE8]
    dsimp only [M] at hG8; exact le_trans (by linarith [hG8.2]) (neg_le_abs _)
  have hub : ∀ k ∈ exceedanceSetPaper 1 (1 / 2) counterGrid 3 X, k ≤ 8 := fun k hk ↦ by
    by_contra hgt; push Not at hgt
    rcases (by omega : k = 9 ∨ k = 10 ∨ 11 ≤ k) with rfl | rfl | hk11
    · exact hnot9 hk
    · exact hnot10 hk
    · have hE0 := nonuniformDiff_primFoldResidual_singleton_eq_zero_of_notMem (k := k)
        counterGrid_strictMono hτ₁_Icc 1 1 (1 / 2) (by omega : 2 ≤ 3)
        (fun hmem ↦ by have := hmem.2; omega)
      rw [mem_exceedanceSetPaper_iff, hX_sub k, hE0, sub_zero] at hk
      exact (not_le_of_gt (hG_bd k)) hk
  have hne : (exceedanceSetPaper 1 (1 / 2) counterGrid 3 X).Nonempty := ⟨8, hmem8⟩
  have hba : BddAbove (exceedanceSetPaper 1 (1 / 2) counterGrid 3 X) := ⟨8, hub⟩
  refine ⟨counterGrid, g, X, τ₁, counterGrid_strictMono, by norm_num [counterGrid],
    counterGrid_step, hg_cont, hg_bl, hτ₁_Ico, fun _ ↦ rfl, hG_bd, hnot9, hnot10, hne, hba,
    by have := csSup_le hne hub; omega⟩

end Papers.arxiv_2208_10234
