module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Waida, Kimihiro Yamazaki, Atsushi
   Tokuhisa, Mutsuyo Wada, Yuichiro Wada, "Investigating Self-Supervised Image Denoising with
   Denaturation", arXiv:2405.01124 (v1), https://arxiv.org/abs/2405.01124. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01124.PopulationMinimizer
public import Papers.arxiv_2405_01124.CoveringAndRademacher
public import Papers.arxiv_2405_01124.UniformConvergence

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Non-Asymptotic ERM Error Bound and Empirical Risk Minimizer Existence

Formalizes ERM existence over `lipschitzModelClass d L`, Appendix A.2 deterministic and
concentration inequalities, and Theorem 1 from Waida et al., *"Investigating Self-Supervised Image
Denoising with Denaturation"* (`arXiv:2405.01124v1`, CC BY 4.0) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_01124.exists_empiricalRiskMinimizer`: ERM existence.
- `Papers.arxiv_2405_01124.erm_sq_error_le_time_shift_add_denatured_error`,
  `Papers.arxiv_2405_01124.erm_time_shift_sq_le`,
  `Papers.arxiv_2405_01124.denatured_pred_sq_error_le`,
  `Papers.arxiv_2405_01124.integral_prod_y_eq_integral_denaturation`,
  `Papers.arxiv_2405_01124.empirical_target_sq_error_le`: Eqs. (9), (10), (13), (20)--(21).
- `Papers.arxiv_2405_01124.exists_conditionalLossRademacher_bound`,
  `Papers.arxiv_2405_01124.empirical_tau_sq_mean_concentration`,
  `Papers.arxiv_2405_01124.empirical_target_mean_concentration`: concentration inequalities.
- `Papers.arxiv_2405_01124.non_asymptotic_erm_bound`,
  `Papers.arxiv_2405_01124.exists_erm_with_non_asymptotic_bound`: Theorem 1 bounds.

## Source correspondence

- Section 4.2 (`\label{thm:non-asymptotic theory}`, lines 337--355, `main_arxiv_v3.tex`):
  `exists_empiricalRiskMinimizer`, `non_asymptotic_erm_bound`,
  `exists_erm_with_non_asymptotic_bound`; Appendix A.2 (`\label{eq:proof theorem 1 eq 1}`--
  `10.555`, lines 1561--1704): deterministic & concentration lemmas.

## Formalization notes

In `arXiv:2405.01124v1`, Eq. (10) (`\label{eq:proof theorem 1 eq 2}`, line 1578) bounds
$\|\widehat{f}(\bm{y}_{0,j}, 0) - \widehat{f}(\bm{y}_{0,j}, \tau_i)\|_2^2$ by $L^2 \tau_i^2$
rather than $d L^2 \tau_i^2$ (`erm_time_shift_sq_le`); as $C$ may depend on $d$, Theorem 1
holds as stated (without assuming $\bm{y}_{\tau_i, j}$ i.i.d. across $i$ or $\delta > M e^{-N}$).
-/

public section
noncomputable section

namespace Papers.arxiv_2405_01124

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Existence of Empirical Risk Minimizers via Finite-Sample McShane Extension -/

private def spaceTimeDist {d : ℕ} (z₁ z₂ : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  √(‖z₁.1 - z₂.1‖ ^ 2 + |z₁.2 - z₂.2| ^ 2)

private lemma spaceTimeDist_nonneg {d : ℕ} (z₁ z₂ : EuclideanSpace ℝ (Fin d) × ℝ) :
    0 ≤ spaceTimeDist z₁ z₂ := Real.sqrt_nonneg _

private lemma spaceTimeDist_comm {d : ℕ} (z₁ z₂ : EuclideanSpace ℝ (Fin d) × ℝ) :
    spaceTimeDist z₁ z₂ = spaceTimeDist z₂ z₁ := by
  simp [spaceTimeDist, norm_sub_rev, abs_sub_comm]

private lemma spaceTimeDist_triangle {d : ℕ} (z₁ z₂ z₃ : EuclideanSpace ℝ (Fin d) × ℝ) :
    spaceTimeDist z₁ z₃ ≤ spaceTimeDist z₁ z₂ + spaceTimeDist z₂ z₃ := by
  set a₁ := ‖z₁.1 - z₂.1‖; set a₂ := ‖z₂.1 - z₃.1‖
  set b₁ := |z₁.2 - z₂.2|; set b₂ := |z₂.2 - z₃.2|
  have ha := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub z₁.1 z₂.1 z₃.1) 2
  have hb := pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le z₁.2 z₂.2 z₃.2) 2
  have hcs : a₁ * a₂ + b₁ * b₂ ≤ √(a₁ ^ 2 + b₁ ^ 2) * √(a₂ ^ 2 + b₂ ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact (le_abs_self _).trans ((Real.sqrt_sq (abs_nonneg _)).symm.trans_le
      (Real.sqrt_le_sqrt (by rw [sq_abs]; nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁)])))
  rw [spaceTimeDist, spaceTimeDist, spaceTimeDist,
    ← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  exact Real.sqrt_le_sqrt (by
    rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; linarith)

/-- For $L \ge 0$ and $\bm{y}_{0,j} \in [0, 1]^d$, $\tau_i \in [0, 1]$,
`empiricalTimeAwareLoss` attains its minimum over `lipschitzModelClass d L`. -/
theorem exists_empiricalRiskMinimizer {d M N : ℕ} {L : ℝ} (hL : 0 ≤ L)
    {y0 : Fin M → EuclideanSpace ℝ (Fin d)} (hy0 : ∀ j, y0 j ∈ EuclideanSpace.unitCube d)
    {τ : Fin N → ℝ} (hτ : ∀ i, τ i ∈ Icc (0 : ℝ) 1)
    (yτ : Fin M → Fin N → EuclideanSpace ℝ (Fin d)) :
    ∃ fHat, IsEmpiricalRiskMinimizer L y0 τ yτ fHat := by
  classical
  let S : Finset (EuclideanSpace ℝ (Fin d) × ℝ) := insert (0, 0)
    (Finset.univ.biUnion fun j : Fin M ↦ Finset.univ.image fun i : Fin N ↦ (y0 j, τ i))
  have hji_mem (j : Fin M) (i : Fin N) : (y0 j, τ i) ∈ S := Finset.mem_insert_of_mem
    (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
  have hS_dom : ∀ z ∈ S, z.1 ∈ EuclideanSpace.unitCube d ∧ z.2 ∈ Icc (0 : ℝ) 1 := fun z hz ↦ by
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact ⟨EuclideanSpace.zero_mem_unitCube d, le_rfl, zero_le_one⟩
    · rcases Finset.mem_biUnion.mp hz' with ⟨j, _, hi⟩
      rcases Finset.mem_image.mp hi with ⟨i, _, rfl⟩; exact ⟨hy0 j, hτ i⟩
  let z₀ : S := ⟨(0, 0), Finset.mem_insert_self _ _⟩
  have hS_ne : S.attach.Nonempty := ⟨z₀, Finset.mem_attach _ _⟩
  let K : Set (S → EuclideanSpace ℝ (Fin d)) :=
    {g | g z₀ = 0 ∧ ∀ k : Fin d, ∀ a b : S, |g a k - g b k| ≤ L * spaceTimeDist a.1 b.1}
  have h0_mem_K : (0 : S → EuclideanSpace ℝ (Fin d)) ∈ K :=
    ⟨rfl, fun _ a b ↦ by simp [mul_nonneg hL (spaceTimeDist_nonneg a.1 b.1)]⟩
  have hK_closed : IsClosed K := by
    have hc_z : IsClosed {g : S → EuclideanSpace ℝ (Fin d) | g z₀ = 0} :=
      isClosed_eq (continuous_apply z₀) continuous_const
    have hc_lip : IsClosed {g : S → EuclideanSpace ℝ (Fin d) |
        ∀ k : Fin d, ∀ a b : S, |g a k - g b k| ≤ L * spaceTimeDist a.1 b.1} := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun k ↦ isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
        isClosed_le (continuous_abs.comp (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).comp
          (continuous_apply a)).sub ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).comp
          (continuous_apply b)))) continuous_const
    exact hc_z.inter hc_lip
  let R : ℝ := S.attach.sup' hS_ne fun a ↦ √(d : ℝ) * (L * spaceTimeDist a.1 z₀.1)
  have hR_nn : 0 ≤ R := (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hL
    (spaceTimeDist_nonneg z₀.1 z₀.1))).trans (Finset.le_sup'
      (fun a : S ↦ √(d : ℝ) * (L * spaceTimeDist a.1 z₀.1)) (Finset.mem_attach S z₀))
  have hK_bdd : Bornology.IsBounded K := isBounded_iff_forall_norm_le.mpr ⟨R, fun g hg ↦
    (pi_norm_le_iff_of_nonneg hR_nn).mpr fun a ↦ le_trans (by
      rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
      refine ⟨mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hL (spaceTimeDist_nonneg _ _)),
        (Finset.sum_le_sum (g := fun _ ↦ (L * spaceTimeDist a.1 z₀.1) ^ 2) fun k _ ↦
          ?_).trans_eq (by simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)])⟩
      have hk := hg.2 k a z₀; rw [hg.1, PiLp.zero_apply, sub_zero, ← Real.norm_eq_abs] at hk
      exact pow_le_pow_left₀ (norm_nonneg _) hk 2)
      (Finset.le_sup' (fun b : S ↦ √(d : ℝ) * (L * spaceTimeDist b.1 z₀.1))
        (Finset.mem_attach S a))⟩
  let J : (S → EuclideanSpace ℝ (Fin d)) → ℝ := fun g ↦ ((M : ℝ) * (N : ℝ))⁻¹ *
    ∑ j : Fin M, ∑ i : Fin N, ‖g ⟨(y0 j, τ i), hji_mem j i⟩ - yτ j i‖ ^ 2
  have hJ_cont : Continuous J := continuous_const.mul <| continuous_finsetSum Finset.univ
    fun j _ ↦ continuous_finsetSum Finset.univ fun i _ ↦
      (((continuous_apply (⟨(y0 j, τ i), hji_mem j i⟩ : S)).sub continuous_const).norm).pow 2
  obtain ⟨gStar, hgStar_K, hgStar_min⟩ := (Metric.isCompact_of_isClosed_isBounded
    hK_closed hK_bdd).exists_isMinOn ⟨0, h0_mem_K⟩ hJ_cont.continuousOn
  let fHat : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) := fun u t ↦
    WithLp.toLp 2 fun k : Fin d ↦
      S.attach.sup' hS_ne fun a ↦ gStar a k - L * spaceTimeDist (u, t) a.1
  have hfHat_on_S : ∀ b : S, fHat b.1.1 b.1.2 = gStar b := fun b ↦ by
    ext k; dsimp only [fHat]
    refine le_antisymm ((Finset.sup'_le_iff hS_ne _).mpr fun a _ ↦ ?_)
      ((show gStar b k - L * spaceTimeDist b.1 b.1 = gStar b k by simp [spaceTimeDist]) ▸
        Finset.le_sup' (fun a : S ↦ gStar a k - L * spaceTimeDist b.1 a.1)
          (Finset.mem_attach S b))
    have hk := (le_abs_self _).trans (hgStar_K.2 k a b)
    rw [spaceTimeDist_comm a.1 b.1] at hk; linarith
  have hfHat_mem : fHat ∈ lipschitzModelClass d L := by
    rw [lipschitzModelClass_def]
    refine ⟨(hfHat_on_S z₀).trans hgStar_K.1, fun k u₁ _ u₂ _ t₁ _ t₂ _ ↦ ?_⟩
    have hdir (z₁ z₂ : EuclideanSpace ℝ (Fin d) × ℝ) :
        fHat z₁.1 z₁.2 k - fHat z₂.1 z₂.2 k ≤ L * spaceTimeDist z₁ z₂ := by
      rw [sub_le_iff_le_add]; refine (Finset.sup'_le_iff hS_ne _).mpr fun a _ ↦ ?_
      have htri := mul_le_mul_of_nonneg_left (spaceTimeDist_triangle z₂ z₁ a.1) hL
      have hle := Finset.le_sup' (fun b : S ↦ gStar b k - L * spaceTimeDist z₂ b.1)
        (Finset.mem_attach S a)
      rw [spaceTimeDist_comm z₁ z₂]; linarith
    have h2 := hdir (u₂, t₂) (u₁, t₁); rw [spaceTimeDist_comm] at h2
    exact abs_sub_le_iff.mpr ⟨hdir (u₁, t₁) (u₂, t₂), h2⟩
  refine ⟨fHat, ?_⟩; rw [isEmpiricalRiskMinimizer_def]; refine ⟨hfHat_mem, fun f hf ↦ ?_⟩
  rw [lipschitzModelClass_def] at hf
  have hgf_K : (fun a : S ↦ f a.1.1 a.1.2) ∈ K := ⟨hf.1, fun k a b ↦ hf.2 k a.1.1
    (hS_dom a.1 a.2).1 b.1.1 (hS_dom b.1 b.2).1 a.1.2 (hS_dom a.1 a.2).2 b.1.2 (hS_dom b.1 b.2).2⟩
  rw [empiricalTimeAwareLoss_def, empiricalTimeAwareLoss_def]
  refine le_of_eq_of_le ?_ (isMinOn_iff.mp hgStar_min (fun a ↦ f a.1.1 a.1.2) hgf_K)
  dsimp only [J]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
    have hb := hfHat_on_S ⟨(y0 j, τ i), hji_mem j i⟩; dsimp only at hb; rw [hb]

/-! ### Deterministic Error Decompositions for Theorem 1 -/

private lemma norm_sub_sq_le_two_mul_add_two_mul {E : Type*} [SeminormedAddCommGroup E]
    (a b c : E) : ‖a - c‖ ^ 2 ≤ 2 * ‖a - b‖ ^ 2 + 2 * ‖b - c‖ ^ 2 :=
  by nlinarith [sq_nonneg (‖a - b‖ - ‖b - c‖),
    pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub a b c) 2]

private lemma norm_double_avg_sq_le {d M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (v : Fin M → Fin N → EuclideanSpace ℝ (Fin d)) :
    ‖((M : ℝ) * (N : ℝ))⁻¹ • ∑ j : Fin M, ∑ i : Fin N, v j i‖ ^ 2 ≤
      ((M : ℝ) * (N : ℝ))⁻¹ * ∑ j : Fin M, ∑ i : Fin N, ‖v j i‖ ^ 2 := by
  have hMN : (0 : ℝ) < (M : ℝ) * (N : ℝ) := mul_pos (Nat.cast_pos.mpr hM) (Nat.cast_pos.mpr hN)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hMN.le), mul_pow]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M × Fin N))
    (fun _ ↦ (1 : ℝ)) (fun p ↦ ‖v p.1 p.2‖)
  simp only [one_pow, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul, nsmul_eq_mul, mul_one, Fintype.sum_prod_type] at hcs
  have hnorm : ‖∑ j : Fin M, ∑ i : Fin N, v j i‖ ≤ ∑ j : Fin M, ∑ i : Fin N, ‖v j i‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
  exact (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hcs)
    (sq_nonneg _)).trans_eq (by have := hMN.ne'; field_simp)

/-- Equation (9): squared Euclidean error between
$\widehat{\bm{x}}_0$ and $\bm{x}_0$ decomposes via the empirical space-time prediction mean. -/
theorem erm_sq_error_le_time_shift_add_denatured_error {d M N : ℕ}
    (y0 : Fin M → EuclideanSpace ℝ (Fin d)) (τ : Fin N → ℝ)
    (fHat : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ‖ermPrediction y0 fHat - x₀‖ ^ 2 ≤
      2 * ‖ermPrediction y0 fHat -
          ((M : ℝ) * (N : ℝ))⁻¹ • ∑ j : Fin M, ∑ i : Fin N, fHat (y0 j) (τ i)‖ ^ 2 +
        2 * ‖(((M : ℝ) * (N : ℝ))⁻¹ •
            ∑ j : Fin M, ∑ i : Fin N, fHat (y0 j) (τ i)) - x₀‖ ^ 2 :=
  norm_sub_sq_le_two_mul_add_two_mul _ _ _

/-- Sharp Equation (10): squared time-shift error for
$f \in \mathrm{lipschitzModelClass}\,d\,L$ is at most $d L^2 N^{-1} \sum_{i=1}^N \tau_i^2$. -/
theorem erm_time_shift_sq_le {d M N : ℕ} (hM : 0 < M) (hN : 0 < N) {L : ℝ}
    {y0 : Fin M → EuclideanSpace ℝ (Fin d)} (hy0 : ∀ j, y0 j ∈ EuclideanSpace.unitCube d)
    {τ : Fin N → ℝ} (hτ : ∀ i, τ i ∈ Icc (0 : ℝ) 1)
    {fHat : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hfHat : fHat ∈ lipschitzModelClass d L) :
    ‖ermPrediction y0 fHat -
        ((M : ℝ) * (N : ℝ))⁻¹ • ∑ j : Fin M, ∑ i : Fin N, fHat (y0 j) (τ i)‖ ^ 2 ≤
      (d : ℝ) * L ^ 2 * ((N : ℝ)⁻¹ * ∑ i : Fin N, (τ i) ^ 2) := by
  have hM_ne : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  rw [show ermPrediction y0 fHat - ((M : ℝ) * (N : ℝ))⁻¹ • ∑ j : Fin M, ∑ i : Fin N,
      fHat (y0 j) (τ i) = ((M : ℝ) * (N : ℝ))⁻¹ • ∑ j : Fin M, ∑ i : Fin N,
      (fHat (y0 j) 0 - fHat (y0 j) (τ i)) by
    rw [ermPrediction_def]; ext k
    simp only [PiLp.sub_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
      smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum]; field_simp]
  refine (norm_double_avg_sq_le hM hN _).trans ?_
  rw [lipschitzModelClass_def] at hfHat
  have hpt (j : Fin M) (i : Fin N) :
      ‖fHat (y0 j) 0 - fHat (y0 j) (τ i)‖ ^ 2 ≤ (d : ℝ) * L ^ 2 * (τ i) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    refine (Finset.sum_le_sum (g := fun _ ↦ (L * |τ i|) ^ 2) fun k _ ↦ ?_).trans_eq
      (by simp [mul_pow, sq_abs]; ring)
    rw [PiLp.sub_apply, Real.norm_eq_abs]
    have hk := hfHat.2 k (y0 j) (hy0 j) (y0 j) (hy0 j) 0 ⟨le_rfl, zero_le_one⟩ (τ i) (hτ i)
    rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_add, zero_sub, abs_neg,
      Real.sqrt_sq (abs_nonneg _)] at hk
    exact pow_le_pow_left₀ (abs_nonneg _) hk 2
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦
    hpt j i) (by positivity)).trans_eq <| by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; field_simp

/-- Equation (13): bounds the squared distance from the
empirical denatured prediction mean to $\bm{x}_0$ via `empiricalTimeAwareLoss`. -/
theorem denatured_pred_sq_error_le {d M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (y0 : Fin M → EuclideanSpace ℝ (Fin d)) (τ : Fin N → ℝ)
    (yτ : Fin M → Fin N → EuclideanSpace ℝ (Fin d))
    (fHat : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ‖(((M : ℝ) * (N : ℝ))⁻¹ • ∑ j : Fin M, ∑ i : Fin N, fHat (y0 j) (τ i)) - x₀‖ ^ 2 ≤
      2 * empiricalTimeAwareLoss y0 τ yτ fHat +
        2 * ‖(((M : ℝ) * (N : ℝ))⁻¹ • ∑ j : Fin M, ∑ i : Fin N, yτ j i) - x₀‖ ^ 2 := by
  refine (norm_sub_sq_le_two_mul_add_two_mul _
    (((M : ℝ) * (N : ℝ))⁻¹ • ∑ j : Fin M, ∑ i : Fin N, yτ j i) _).trans ?_
  rw [show (((M : ℝ) * (N : ℝ))⁻¹ • ∑ j : Fin M, ∑ i : Fin N, fHat (y0 j) (τ i)) -
      (((M : ℝ) * (N : ℝ))⁻¹ • ∑ j : Fin M, ∑ i : Fin N, yτ j i) =
      ((M : ℝ) * (N : ℝ))⁻¹ • ∑ j : Fin M, ∑ i : Fin N, (fHat (y0 j) (τ i) - yτ j i) by
    rw [← smul_sub, ← Finset.sum_sub_distrib]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_sub_distrib _ _).symm,
    empiricalTimeAwareLoss_def]
  linarith [norm_double_avg_sq_le hM hN fun j i ↦ fHat (y0 j) (τ i) - yτ j i]

/-- Under Assumption 1(A), $\mathbb{E}_{\bm{y}, \tau}[\bm{y}_\tau] =
\mathbb{E}_\tau[\phi_\tau(\bm{x}_0)]$ on `(Ω_y × Ω_τ, P_y × P_τ)`. -/
theorem integral_prod_y_eq_integral_denaturation {Ω_y Ω_τ : Type*} [MeasurableSpace Ω_y]
    [MeasurableSpace Ω_τ] (P_y : Measure Ω_y) [IsProbabilityMeasure P_y] (P_τ : Measure Ω_τ)
    [IsProbabilityMeasure P_τ] {d : ℕ} {B₂ : ℝ} {y : Ω_y → ℝ → EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {x₀ : EuclideanSpace ℝ (Fin d)} {τ : Ω_τ → ℝ}
    (hAssump : denaturationDataAssumption P_y 1 y φ x₀)
    (hy : Measurable (Function.uncurry y))
    (hτ_meas : Measurable τ) (hτ : ∀ ω₂, τ ω₂ ∈ Icc (0 : ℝ) 1)
    (hy_bdd : ∀ᵐ q ∂(P_y.prod P_τ), ‖y q.1 (τ q.2)‖ ≤ B₂) :
    (∫ q : Ω_y × Ω_τ, y q.1 (τ q.2) ∂(P_y.prod P_τ)) = ∫ ω₂, φ x₀ (τ ω₂) ∂P_τ := by
  have hy_int : Integrable (fun q : Ω_y × Ω_τ ↦ y q.1 (τ q.2)) (P_y.prod P_τ) :=
    Integrable.of_bound (hy.comp (measurable_fst.prodMk
      (hτ_meas.comp measurable_snd))).aestronglyMeasurable B₂ hy_bdd
  rw [denaturationDataAssumption_def] at hAssump; rw [integral_prod_symm _ hy_int]
  exact integral_congr_ae (ae_of_all _ fun ω₂ ↦ (hAssump.1 (τ ω₂) (hτ ω₂)).2)

/-- Equations (20)--(21) (`\label{eq:proof theorem 1 eq 9}`--`10`): error decomposition around
$\mathbb{E}[\bm{y}_\tau]$ via `denaturationGap`. -/
theorem empirical_target_sq_error_le {Ω_y Ω_τ : Type*} [MeasurableSpace Ω_y]
    [MeasurableSpace Ω_τ] (P_y : Measure Ω_y) [IsProbabilityMeasure P_y] (P_τ : Measure Ω_τ)
    [IsProbabilityMeasure P_τ] {d : ℕ} {B₂ : ℝ} {y : Ω_y → ℝ → EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {x₀ : EuclideanSpace ℝ (Fin d)} {τ : Ω_τ → ℝ}
    (hAssump : denaturationDataAssumption P_y 1 y φ x₀)
    (hy : Measurable (Function.uncurry y))
    (hτ_meas : Measurable τ) (hτ : ∀ ω₂, τ ω₂ ∈ Icc (0 : ℝ) 1)
    (hy_bdd : ∀ᵐ q ∂(P_y.prod P_τ), ‖y q.1 (τ q.2)‖ ≤ B₂)
    (yBar : EuclideanSpace ℝ (Fin d)) :
    ‖yBar - x₀‖ ^ 2 ≤
      2 * ‖yBar - ∫ q : Ω_y × Ω_τ, y q.1 (τ q.2) ∂(P_y.prod P_τ)‖ ^ 2 +
        2 * denaturationGap P_τ φ τ x₀ := by
  rw [denaturationGap_def, ← integral_prod_y_eq_integral_denaturation P_y P_τ hAssump hy hτ_meas
    hτ hy_bdd]; exact norm_sub_sq_le_two_mul_add_two_mul _ _ _

/-! ### Uniform Rademacher Complexity Bound and Target-Mean Concentration -/

private lemma integral_le_const_of_forall_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ℝ} {K : ℝ} (hK : 0 ≤ K) (hf : ∀ x, f x ≤ K) :
    (∫ x, f x ∂μ) ≤ K := by
  by_cases hint : Integrable f μ
  · exact (integral_mono hint (integrable_const K) hf).trans_eq (by simp)
  · exact (integral_undef hint).trans_le hK

private lemma empRad_comp_sample {α β : Type*} {d N : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))}
    (Φ : (EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) → β → ℝ)
    (h : α → β) (x : Fin N → α) :
    empiricalRademacherComplexity {g : α → ℝ | ∃ f ∈ S, g = fun a ↦ Φ f (h a)} x =
      empiricalRademacherComplexity {g : β → ℝ | ∃ f ∈ S, g = Φ f} (fun i ↦ h (x i)) := by
  simp only [empiricalRademacherComplexity_eq_rademacherComplexity]; congr 1; ext v
  simp only [mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, ⟨f, hf, rfl⟩, hv⟩ ↦ ⟨Φ f, ⟨f, hf, rfl⟩, hv⟩,
    fun ⟨_, ⟨f, hf, rfl⟩, hv⟩ ↦ ⟨fun a ↦ Φ f (h a), ⟨f, hf, rfl⟩, hv⟩⟩

private lemma empRad_fin_eq' {α : Type*} {N : ℕ} (ℱ : Set (α → ℝ)) (x : Fin N → α) :
    empiricalRademacherComplexity ℱ x = 𝔼 ε : Fin N → ℤˣ, sSup ((fun g : α → ℝ ↦
      (N : ℝ)⁻¹ * ∑ i : Fin N, ((ε i : ℤ) : ℝ) * g (x i)) '' ℱ) := by
  have hu : @Finset.univ (Fin N → ℤˣ) (@Pi.instFintype (Fin N) (fun _ ↦ ℤˣ)
      (Classical.decEq (Fin N)) _ _) = Finset.univ := by ext; simp
  simp only [empiricalRademacherComplexity_def, Fintype.card_fin]; rw [hu]

private lemma empRad_congr_eval' {ι α : Type*} {N : ℕ} {S : Set ι}
    (Φ₁ Φ₂ : ι → α → ℝ) (x : Fin N → α) (hx : ∀ s ∈ S, ∀ i, Φ₁ s (x i) = Φ₂ s (x i)) :
    empiricalRademacherComplexity {g : α → ℝ | ∃ s ∈ S, g = Φ₁ s} x =
      empiricalRademacherComplexity {g : α → ℝ | ∃ s ∈ S, g = Φ₂ s} x := by
  rw [empRad_fin_eq', empRad_fin_eq']
  refine Finset.univ.expect_congr rfl fun ε _ ↦ congrArg sSup ?_
  ext r; simp only [mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    refine ⟨Φ₂ s, ⟨s, hs, rfl⟩, congrArg ((N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)⟩
    rw [hx s hs i]
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    refine ⟨Φ₁ s, ⟨s, hs, rfl⟩, congrArg ((N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)⟩
    rw [hx s hs i]

private lemma popRad_congr_ae_eval' {ι α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {N : ℕ} {S : Set ι} (Φ₁ Φ₂ : ι → α → ℝ)
    (hae : ∀ᵐ a ∂P, ∀ s ∈ S, Φ₁ s a = Φ₂ s a) :
    populationRademacherComplexity (Fin N) P {g : α → ℝ | ∃ s ∈ S, g = Φ₁ s} =
      populationRademacherComplexity (Fin N) P {g : α → ℝ | ∃ s ∈ S, g = Φ₂ s} := by
  rw [populationRademacherComplexity_def, populationRademacherComplexity_def]
  refine integral_congr_ae ?_
  have hpi : ∀ᵐ x : Fin N → α ∂(Measure.pi fun _ ↦ P),
      ∀ i : Fin N, ∀ s ∈ S, Φ₁ s (x i) = Φ₂ s (x i) :=
    ae_all_iff.mpr fun i ↦
      (measurePreserving_eval (fun _ ↦ P) i).quasiMeasurePreserving.ae hae
  exact hpi.mono fun x hx ↦ empRad_congr_eval' Φ₁ Φ₂ x fun s hs i ↦ hx i s hs

private def trimVec' {d : ℕ} (B₂ : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := by
  classical exact if ‖v‖ ≤ B₂ then v else 0

private lemma trimVec'_eq_self {d : ℕ} {B₂ : ℝ} {v : EuclideanSpace ℝ (Fin d)}
    (hv : ‖v‖ ≤ B₂) : trimVec' B₂ v = v := by
  classical exact ite_eq_left_iff.mpr fun h ↦ absurd hv h

private lemma norm_trimVec'_le {d : ℕ} {B₂ : ℝ} (hB₂ : 0 ≤ B₂) (v : EuclideanSpace ℝ (Fin d)) :
    ‖trimVec' B₂ v‖ ≤ B₂ := by
  classical dsimp [trimVec']; split_ifs with h
  · exact h
  · simp [hB₂]

private lemma measurable_trimVec' {α : Type*} [MeasurableSpace α] {d : ℕ} (B₂ : ℝ)
    {g : α → EuclideanSpace ℝ (Fin d)} (hg : Measurable g) :
    Measurable (fun a ↦ trimVec' B₂ (g a)) := by
  classical
  simpa only [trimVec'] using
    Measurable.ite (measurableSet_le hg.norm measurable_const) hg measurable_const

/-- Uniform $O(N^{-1/2})$ bound on `conditionalLossRademacher P_τ d N L y₁ τ` with constant
$C_{\mathrm{rad}} > 0$ depending only on $d, L, B_2$. -/
theorem exists_conditionalLossRademacher_bound {Ω_τ : Type*} [MeasurableSpace Ω_τ]
    (P_τ : Measure Ω_τ) [IsProbabilityMeasure P_τ] {d : ℕ} {L B₂ : ℝ}
    (hL : 0 < L) (hB₂ : 0 ≤ B₂) :
    ∃ C_rad > 0, ∀ {N : ℕ}, 1 ≤ N →
      ∀ {y₁ : ℝ → EuclideanSpace ℝ (Fin d)}, y₁ 0 ∈ EuclideanSpace.unitCube d →
      ∀ {τ : Ω_τ → ℝ}, Measurable τ → (∀ ω₂, τ ω₂ ∈ Icc (0 : ℝ) 1) →
      Measurable (fun ω₂ ↦ y₁ (τ ω₂)) → (∀ᵐ ω₂ ∂P_τ, ‖y₁ (τ ω₂)‖ ≤ B₂) →
      conditionalLossRademacher P_τ d N L y₁ τ ≤ C_rad / √(N : ℝ) := by
  obtain ⟨C₁, hC₁, hbd₁⟩ := rademacher_complexity_norm_eval (d := d) hL
  obtain ⟨C₂, hC₂, hbd₂⟩ := rademacher_complexity_inner_eval (d := d) hL hB₂
  refine ⟨2 * (L * √((d : ℝ) * ((√(d : ℝ)) ^ 2 + 1))) * C₁ + 2 * C₂, by positivity,
    fun {N} hN {y₁} hy₀ {τ} hτ_meas hτ hyτ_meas hy_bdd ↦ ?_⟩
  have h₁ : populationRademacherComplexity (Fin N) P_τ
      {g | ∃ f ∈ lipschitzModelClass d L, g = fun ω₂ ↦ ‖f (y₁ 0) (τ ω₂)‖} ≤ C₁ / √(N : ℝ) := by
    rw [populationRademacherComplexity_def]
    refine integral_le_const_of_forall_le _ (K := C₁ / √(N : ℝ)) (by positivity) fun ω₂_vec ↦ ?_
    rw [empRad_comp_sample (fun f t ↦ ‖f (y₁ 0) t‖) τ ω₂_vec]
    exact hbd₁ hN hy₀ _ fun i ↦ hτ (ω₂_vec i)
  let v : Ω_τ → EuclideanSpace ℝ (Fin d) := fun ω₂ ↦ trimVec' B₂ (y₁ (τ ω₂))
  have hv_bdd : ∀ ω₂, ‖v ω₂‖ ≤ B₂ := fun ω₂ ↦ norm_trimVec'_le hB₂ _
  have hv_ae : ∀ᵐ ω₂ ∂P_τ, v ω₂ = y₁ (τ ω₂) := hy_bdd.mono fun _ h ↦ trimVec'_eq_self h
  have h₂_eq : populationRademacherComplexity (Fin N) P_τ
      {g | ∃ f ∈ lipschitzModelClass d L, g = fun ω₂ ↦ inner ℝ (f (y₁ 0) (τ ω₂)) (y₁ (τ ω₂))} =
      populationRademacherComplexity (Fin N) P_τ
        {g | ∃ f ∈ lipschitzModelClass d L, g = fun ω₂ ↦ inner ℝ (f (y₁ 0) (τ ω₂)) (v ω₂)} :=
    popRad_congr_ae_eval' P_τ (N := N) (S := lipschitzModelClass d L)
      (fun f ω₂ ↦ inner ℝ (f (y₁ 0) (τ ω₂)) (y₁ (τ ω₂)))
      (fun f ω₂ ↦ inner ℝ (f (y₁ 0) (τ ω₂)) (v ω₂))
      (hv_ae.mono fun ω₂ h _ _ ↦ by rw [h])
  have h₂ : populationRademacherComplexity (Fin N) P_τ
      {g | ∃ f ∈ lipschitzModelClass d L, g = fun ω₂ ↦ inner ℝ (f (y₁ 0) (τ ω₂)) (y₁ (τ ω₂))} ≤
      C₂ / √(N : ℝ) := by
    rw [h₂_eq, populationRademacherComplexity_def]
    refine integral_le_const_of_forall_le _ (K := C₂ / √(N : ℝ)) (by positivity) fun ω₂_vec ↦ ?_
    rw [empRad_comp_sample (fun f (p : ℝ × EuclideanSpace ℝ (Fin d)) ↦
      inner ℝ (f (y₁ 0) p.1) p.2) (fun ω₂ ↦ (τ ω₂, v ω₂)) ω₂_vec]
    exact hbd₂ hN hy₀ _ (fun i ↦ hτ (ω₂_vec i)) _ fun i ↦ hv_bdd (ω₂_vec i)
  exact ((conditionalLossRademacher_le (N := N) P_τ hL.le hy₀ (norm_le_sqrt_of_mem_unitCube hy₀)
    hτ_meas hτ hyτ_meas hy_bdd).trans (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
      (mul_le_mul_of_nonneg_left h₂ zero_le_two))).trans_eq (by ring)

/-- Hoeffding concentration for the empirical second moment $N^{-1} \sum_{i=1}^N \tau_i^2$
of $\tau_i \in [0, 1]$ (Equation (11)). -/
theorem empirical_tau_sq_mean_concentration {Ω_τ : Type*} [MeasurableSpace Ω_τ]
    (P_τ : Measure Ω_τ) [IsProbabilityMeasure P_τ] {N : ℕ} (hN : 0 < N)
    {τ : Ω_τ → ℝ} (hτ_meas : Measurable τ) (hτ : ∀ ω₂, τ ω₂ ∈ Icc (0 : ℝ) 1)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin N ↦ P_τ).real
      {ω₂_vec : Fin N → Ω_τ |
        (N : ℝ)⁻¹ * ∑ i : Fin N, (τ (ω₂_vec i)) ^ 2 ≤
          (∫ ω₂, (τ ω₂) ^ 2 ∂P_τ) + √(Real.log (1 / δ) / (2 * (N : ℝ)))} := by
  have h := measureReal_empiricalExpectation_le_integral_add_ge_hoeffding P_τ hN
    (g := fun ω₂ ↦ (τ ω₂) ^ 2) (hτ_meas.pow_const 2) zero_le_one
    (fun ω₂ ↦ ⟨sq_nonneg _, by nlinarith [(hτ ω₂).1, (hτ ω₂).2]⟩) hδ hδ1
  simpa only [empiricalExpectation_def, Fintype.card_fin, one_pow, one_mul] using h

private lemma one_lt_log_four : (1 : ℝ) < Real.log 4 := by
  have h := Real.exp_bound (x := 1) (n := 2) (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr (by linarith [(abs_le.mp h).2])

private lemma measureReal_compl_le_of_le_real {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {s : Set α} (hs : MeasurableSet s)
    {r : ℝ} (h : 1 - r ≤ μ.real s) : μ.real sᶜ ≤ r := by
  have hsum := probReal_univ (μ := μ)
  rw [← union_compl_self s, measureReal_union disjoint_compl_right hs.compl] at hsum; linarith

private lemma measureReal_ge_one_sub_of_subset_union_two {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {G B₁ B₂ : Set α} {r₁ r₂ : ℝ}
    (hsub : univ ⊆ G ∪ (B₁ ∪ B₂)) (hB₁ : μ.real B₁ ≤ r₁) (hB₂ : μ.real B₂ ≤ r₂) :
    1 - (r₁ + r₂) ≤ μ.real G := by
  linarith [probReal_univ (μ := μ), measureReal_mono (μ := μ) hsub,
    measureReal_union_le (μ := μ) G (B₁ ∪ B₂), measureReal_union_le (μ := μ) B₁ B₂]

private lemma measurable_double_avg {Ω_y Ω_τ : Type*} [MeasurableSpace Ω_y]
    [MeasurableSpace Ω_τ] {d M N : ℕ} {y : Ω_y → ℝ → EuclideanSpace ℝ (Fin d)}
    (hy : Measurable (Function.uncurry y)) {τ : Ω_τ → ℝ} (hτ_meas : Measurable τ) :
    Measurable fun p : (Fin M → Ω_y) × (Fin N → Ω_τ) ↦
      ((M : ℝ) * (N : ℝ))⁻¹ • ∑ j : Fin M, ∑ i : Fin N, y (p.1 j) (τ (p.2 i)) :=
  (Finset.measurable_sum (Finset.univ : Finset (Fin M)) fun j _ ↦
    Finset.measurable_sum (Finset.univ : Finset (Fin N)) fun i _ ↦
      hy.comp (((measurable_pi_apply j).comp measurable_fst).prodMk
        (hτ_meas.comp ((measurable_pi_apply i).comp measurable_snd)))).const_smul
    (((M : ℝ) * (N : ℝ))⁻¹)

private lemma measureReal_norm_empiricalExpectation_sub_integral_gt {α : Type*}
    [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] {d n : ℕ} (hd : 0 < d)
    (hn : 0 < n) {f : α → EuclideanSpace ℝ (Fin d)} (hf : Measurable f)
    {B₂ : ℝ} (hB₂ : 0 ≤ B₂) (hbdd : ∀ a, ‖f a‖ ≤ B₂) {δ : ℝ} (hδ : 0 < δ) (hδ4 : δ < 1 / 4) :
    (Measure.pi fun _ : Fin n ↦ P).real
        {x : Fin n → α |
          2 * (d : ℝ) * B₂ ^ 2 * Real.log (4 * (d : ℝ) / δ) / (n : ℝ) <
            ‖(n : ℝ)⁻¹ • ∑ i : Fin n, f (x i) - ∫ a, f a ∂P‖ ^ 2} ≤ δ / 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1d : (1 : ℝ) ≤ d := by exact_mod_cast hd
  let δ' : ℝ := δ / (2 * (d : ℝ))
  have hδ' : 0 < δ' := div_pos hδ (by positivity)
  have hδ'1 : δ' ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  let t : ℝ := (2 * B₂) * √(Real.log (4 * (d : ℝ) / δ) / (2 * (n : ℝ)))
  have hdt_sq : (d : ℝ) * t ^ 2 =
      2 * (d : ℝ) * B₂ ^ 2 * Real.log (4 * (d : ℝ) / δ) / (n : ℝ) := by
    have hlog := Real.log_nonneg ((one_le_div hδ).mpr (by linarith : δ ≤ 4 * (d : ℝ)))
    dsimp [t]; rw [mul_pow, Real.sq_sqrt (div_nonneg hlog (by positivity))]; ring
  have hf_int := Integrable.of_bound hf.aestronglyMeasurable B₂ (ae_of_all P hbdd)
  let Bad_k (k : Fin d) : Set (Fin n → α) :=
    {x | t < |((n : ℝ)⁻¹ • ∑ i : Fin n, f (x i) - ∫ a, f a ∂P) k|}
  have hBad_k : ∀ k : Fin d, (Measure.pi fun _ : Fin n ↦ P).real (Bad_k k) ≤ δ' := fun k ↦ by
    let fk : α → ℝ := fun a ↦ f a k
    have hfk_meas : Measurable fk :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable.comp hf
    have hhoef := measureReal_abs_empiricalExpectation_sub_integral_le_ge_hoeffding hn hfk_meas
      (by linarith : -B₂ ≤ B₂) (ae_of_all P fun a ↦ abs_le.mp ((Real.norm_eq_abs _).symm.trans_le
        ((PiLp.norm_apply_le (f a) k).trans (hbdd a)))) hδ' hδ'1
    have heq_coord (x : Fin n → α) : ((n : ℝ)⁻¹ • ∑ i : Fin n, f (x i) - ∫ a, f a ∂P) k =
        empiricalExpectation x fk - ∫ a, fk a ∂P := by
      have hint_k : (∫ a, f a ∂P) k = ∫ a, fk a ∂P :=
        ((EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm hf_int).symm
      rw [PiLp.sub_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul,
        hint_k, empiricalExpectation_def, Fintype.card_fin]
    have hrew_t : (B₂ - -B₂) * √(Real.log (2 / δ') / (2 * (n : ℝ))) = t := by
      rw [show 2 / δ' = 4 * (d : ℝ) / δ by
        dsimp [δ']; have := hδ.ne'; have := hd_pos.ne'; field_simp; norm_num]
      dsimp [t]; ring_nf
    have hBad_meas : MeasurableSet (Bad_k k) := measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (by simp_rw [heq_coord]; exact
        (measurable_empiricalExpectation hfk_meas).sub measurable_const))
    rw [show {x : Fin n → α | |empiricalExpectation x fk - ∫ a, fk a ∂P| ≤
        (B₂ - -B₂) * √(Real.log (2 / δ') / (2 * (n : ℝ)))} = (Bad_k k)ᶜ by ext x; simp only [
      Bad_k, mem_compl_iff, Set.mem_ofPred_eq, not_lt, heq_coord, hrew_t]] at hhoef
    simpa only [compl_compl] using measureReal_compl_le_of_le_real hBad_meas.compl hhoef
  have hsub : {x : Fin n → α | 2 * (d : ℝ) * B₂ ^ 2 * Real.log (4 * (d : ℝ) / δ) / (n : ℝ) <
      ‖(n : ℝ)⁻¹ • ∑ i : Fin n, f (x i) - ∫ a, f a ∂P‖ ^ 2} ⊆ ⋃ k : Fin d, Bad_k k := by
    intro x hx; simp only [Set.mem_ofPred_eq, ← hdt_sq] at hx
    by_contra hnot; simp only [mem_iUnion, Bad_k, Set.mem_ofPred_eq, not_exists, not_lt] at hnot
    refine absurd ?_ (not_le_of_gt hx)
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact (Finset.sum_le_sum (g := fun _ ↦ t ^ 2) fun k _ ↦ pow_le_pow_left₀ (norm_nonneg _)
      ((Real.norm_eq_abs _).trans_le (hnot k)) 2).trans_eq (by simp)
  exact (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans <|
    (Finset.sum_le_sum fun k _ ↦ hBad_k k).trans_eq (by simp [δ']; field_simp))

/-- Two-stage Hoeffding concentration of the empirical denatured target mean
$(MN)^{-1} \sum_{j=1}^M \sum_{i=1}^N \bm{y}_{\tau_i, j}$ around
$\mathbb{E}_\tau[\phi_\tau(\bm{x}_0)]$ ($M, N \ge 1$, $0 < \delta < 1/4$; Eqs. (22)--(25)). -/
theorem empirical_target_mean_concentration {Ω_y Ω_τ : Type*}
    [MeasurableSpace Ω_y] [MeasurableSpace Ω_τ]
    (P_y : Measure Ω_y) [IsProbabilityMeasure P_y]
    (P_τ : Measure Ω_τ) [IsProbabilityMeasure P_τ]
    {d : ℕ} {B₂ : ℝ} (hB₂ : 0 ≤ B₂) :
    ∃ C > 0, ∀ {M N : ℕ}, 1 ≤ M → 1 ≤ N →
      ∀ {y : Ω_y → ℝ → EuclideanSpace ℝ (Fin d)},
      ∀ {φ : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)},
      ∀ {x₀ : EuclideanSpace ℝ (Fin d)} {τ : Ω_τ → ℝ},
      denaturationDataAssumption P_y 1 y φ x₀ →
      Measurable (Function.uncurry y) →
      Measurable τ → (∀ ω₂, τ ω₂ ∈ Icc (0 : ℝ) 1) →
      (∀ᵐ q ∂(P_y.prod P_τ), ‖y q.1 (τ q.2)‖ ≤ B₂) →
      ∀ {δ : ℝ}, 0 < δ → δ < 1 / 4 →
        1 - δ ≤ ((Measure.pi fun _ : Fin M ↦ P_y).prod
          (Measure.pi fun _ : Fin N ↦ P_τ)).real
          {p : (Fin M → Ω_y) × (Fin N → Ω_τ) |
            ‖(((M : ℝ) * (N : ℝ))⁻¹ •
                ∑ j : Fin M, ∑ i : Fin N, y (p.1 j) (τ (p.2 i))) -
              (∫ ω₂, φ x₀ (τ ω₂) ∂P_τ)‖ ^ 2 ≤
              C * √(Real.log ((M : ℝ) / δ) / min (M : ℝ) (N : ℝ))} := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, one_pos, fun {M N} _ _ {y φ x₀ τ} _ _ _ _ _ {δ} hδ _ ↦ ?_⟩
    rw [show {p : (Fin M → Ω_y) × (Fin N → Ω_τ) | _} = univ by
      ext; simp only [Set.mem_ofPred_eq, mem_univ,
        Subsingleton.elim (_ - _) (0 : EuclideanSpace ℝ (Fin 0)), norm_zero,
        zero_pow two_ne_zero, one_mul, Real.sqrt_nonneg], probReal_univ]; linarith
  · have h1d : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hlog4d_nn : 0 ≤ Real.log (4 * (d : ℝ)) := Real.log_nonneg (by linarith)
    let C : ℝ := 4 * B₂ ^ 2 + 8 * (d : ℝ) * B₂ ^ 2 * (Real.log (4 * (d : ℝ)) + 1) + 1
    refine ⟨C, by positivity,
      fun {M N} hM hN {y φ x₀ τ} hAssump hy hτ_meas hτ hy_bdd {δ} hδ hδ4 ↦ ?_⟩
    let μ_y := Measure.pi fun _ : Fin M ↦ P_y; let μ_τ := Measure.pi fun _ : Fin N ↦ P_τ
    let μ := μ_y.prod μ_τ
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [denaturationDataAssumption_def] at hAssump
    let w : Ω_y → Ω_τ → EuclideanSpace ℝ (Fin d) := fun ω₁ ω₂ ↦ trimVec' B₂ (y ω₁ (τ ω₂))
    have hyτ_meas : Measurable fun q : Ω_y × Ω_τ ↦ y q.1 (τ q.2) :=
      hy.comp (measurable_fst.prodMk (hτ_meas.comp measurable_snd))
    have hw_meas : Measurable (Function.uncurry w) := measurable_trimVec' B₂ hyτ_meas
    have hw_bdd : ∀ ω₁ ω₂, ‖w ω₁ ω₂‖ ≤ B₂ := fun ω₁ ω₂ ↦ norm_trimVec'_le hB₂ _
    have hw_ae : ∀ᵐ q ∂(P_y.prod P_τ), w q.1 q.2 = y q.1 (τ q.2) :=
      hy_bdd.mono fun _ h ↦ trimVec'_eq_self h
    let ψ : Ω_τ → EuclideanSpace ℝ (Fin d) := fun ω₂ ↦ ∫ ω₁, w ω₁ ω₂ ∂P_y
    have hψ_meas : Measurable ψ := hw_meas.stronglyMeasurable.integral_prod_left.measurable
    have hw_int (ω₂ : Ω_τ) : Integrable (fun ω₁ ↦ w ω₁ ω₂) P_y := Integrable.of_bound
      (hw_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable B₂
      (ae_of_all _ fun ω₁ ↦ hw_bdd ω₁ ω₂)
    have hψ_bdd : ∀ ω₂, ‖ψ ω₂‖ ≤ B₂ := fun ω₂ ↦
      (norm_integral_le_integral_norm _).trans ((integral_mono (hw_int ω₂).norm
        (integrable_const B₂) fun ω₁ ↦ hw_bdd ω₁ ω₂).trans_eq (by simp))
    have hψ_ae : ∀ᵐ ω₂ ∂P_τ, ψ ω₂ = φ x₀ (τ ω₂) := by
      have hswap : ∀ᵐ ω₂ ∂P_τ, ∀ᵐ ω₁ ∂P_y, w ω₁ ω₂ = y ω₁ (τ ω₂) :=
        Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hw_ae)
      exact hswap.mono fun ω₂ hω₂ ↦ (integral_congr_ae hω₂).trans (hAssump.1 _ (hτ ω₂)).2
    let wBar : (Fin M → Ω_y) × (Fin N → Ω_τ) → EuclideanSpace ℝ (Fin d) := fun p ↦
      ((M : ℝ) * (N : ℝ))⁻¹ • ∑ j : Fin M, ∑ i : Fin N, w (p.1 j) (p.2 i)
    let psiBar : (Fin N → Ω_τ) → EuclideanSpace ℝ (Fin d) := fun ω₂_vec ↦
      (N : ℝ)⁻¹ • ∑ i : Fin N, ψ (ω₂_vec i)
    let mu : EuclideanSpace ℝ (Fin d) := ∫ ω₂, ψ ω₂ ∂P_τ
    have hmu_eq : mu = ∫ ω₂, φ x₀ (τ ω₂) ∂P_τ := integral_congr_ae hψ_ae
    let r_I : ℝ := 2 * (d : ℝ) * B₂ ^ 2 * Real.log (4 * (d : ℝ) / δ) / (M : ℝ)
    let r_II : ℝ := 2 * (d : ℝ) * B₂ ^ 2 * Real.log (4 * (d : ℝ) / δ) / (N : ℝ)
    let Bad_II : Set (Fin N → Ω_τ) := {ω₂_vec | r_II < ‖psiBar ω₂_vec - mu‖ ^ 2}
    have hBad_II : μ_τ.real Bad_II ≤ δ / 2 :=
      measureReal_norm_empiricalExpectation_sub_integral_gt P_τ hd hN hψ_meas hB₂ hψ_bdd hδ hδ4
    let Bad_I : Set ((Fin M → Ω_y) × (Fin N → Ω_τ)) := {p | r_I < ‖wBar p - psiBar p.2‖ ^ 2}
    have hwBar_meas : Measurable wBar :=
      (Finset.measurable_sum (Finset.univ : Finset (Fin M)) fun j _ ↦
        Finset.measurable_sum (Finset.univ : Finset (Fin N)) fun i _ ↦
          hw_meas.comp (((measurable_pi_apply j).comp measurable_fst).prodMk
            ((measurable_pi_apply i).comp measurable_snd))).const_smul (((M : ℝ) * (N : ℝ))⁻¹)
    have hBad_I_meas : MeasurableSet Bad_I := measurableSet_lt measurable_const
      ((hwBar_meas.sub (((Finset.measurable_sum (Finset.univ : Finset (Fin N)) fun i _ ↦
        hψ_meas.comp (measurable_pi_apply i)).const_smul
        ((N : ℝ)⁻¹)).comp measurable_snd)).norm.pow_const 2)
    have hBad_I : μ.real Bad_I ≤ δ / 2 := by
      have hslice (ω₂_vec : Fin N → Ω_τ) :
          μ_y ((fun ω₁_vec ↦ (ω₁_vec, ω₂_vec)) ⁻¹' Bad_I) ≤ ENNReal.ofReal (δ / 2) := by
        let g : Ω_y → EuclideanSpace ℝ (Fin d) := fun ω₁ ↦
          (N : ℝ)⁻¹ • ∑ i : Fin N, w ω₁ (ω₂_vec i)
        have hg_meas : Measurable g := (Finset.measurable_sum (Finset.univ : Finset (Fin N))
          fun i _ ↦ hw_meas.comp (measurable_id.prodMk (measurable_const (a := ω₂_vec i)))
          ).const_smul ((N : ℝ)⁻¹)
        have hg_bdd (ω₁ : Ω_y) : ‖g ω₁‖ ≤ B₂ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
            hw_bdd _ _)) (by positivity)).trans_eq (by simp [hN_pos.ne'])
        have hg_int : ∫ ω₁, g ω₁ ∂P_y = psiBar ω₂_vec := by
          rw [integral_smul, integral_finsetSum Finset.univ fun i _ ↦ hw_int (ω₂_vec i)]
        rw [show (fun ω₁_vec ↦ (ω₁_vec, ω₂_vec)) ⁻¹' Bad_I = {ω₁_vec |
            r_I < ‖(M : ℝ)⁻¹ • ∑ j : Fin M, g (ω₁_vec j) - ∫ ω₁, g ω₁ ∂P_y‖ ^ 2} by
          ext ω₁_vec; simp only [mem_preimage, Bad_I, Set.mem_ofPred_eq, hg_int, wBar]
          simp only [g, Finset.smul_sum, smul_smul, mul_inv]]
        exact (ENNReal.ofReal_toReal (measure_ne_top μ_y _)).symm.trans_le
          (ENNReal.ofReal_le_ofReal (measureReal_norm_empiricalExpectation_sub_integral_gt
            P_y hd hM hg_meas hB₂ hg_bdd hδ hδ4))
      rw [measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((Measure.prod_apply_symm
        hBad_I_meas).trans_le ((lintegral_mono hslice).trans_eq (by simp)))).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    have hBad_II_prod : μ.real (univ ×ˢ Bad_II) ≤ δ / 2 := by
      rwa [measureReal_def, Measure.prod_prod, measure_univ, one_mul, ← measureReal_def]
    let Good_w : Set ((Fin M → Ω_y) × (Fin N → Ω_τ)) :=
      {p | ∀ (j : Fin M) (i : Fin N), ‖y (p.1 j) (τ (p.2 i))‖ ≤ B₂}
    have hGood_w : ∀ᵐ p ∂μ, p ∈ Good_w := ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun i ↦
      ((measurePreserving_eval (fun _ ↦ P_y) j).prod
        (measurePreserving_eval (fun _ ↦ P_τ) i)).quasiMeasurePreserving.ae hy_bdd
    have hBad_null : μ.real Good_wᶜ = 0 := by
      rw [measureReal_def, show Good_wᶜ = {p | p ∉ Good_w} from rfl, ae_iff.mp hGood_w,
        ENNReal.toReal_zero]
    have huniv : univ ⊆ {p : (Fin M → Ω_y) × (Fin N → Ω_τ) |
        ‖(((M : ℝ) * (N : ℝ))⁻¹ •
            ∑ j : Fin M, ∑ i : Fin N, y (p.1 j) (τ (p.2 i))) -
          (∫ ω₂, φ x₀ (τ ω₂) ∂P_τ)‖ ^ 2 ≤
          C * √(Real.log ((M : ℝ) / δ) / min (M : ℝ) (N : ℝ))} ∪
        (Bad_I ∪ (univ ×ˢ Bad_II ∪ Good_wᶜ)) := fun p _ ↦ by
      by_cases h1 : p ∈ Bad_I; · exact Or.inr (Or.inl h1)
      by_cases h2 : p.2 ∈ Bad_II; · exact Or.inr (Or.inr (Or.inl ⟨mem_univ _, h2⟩))
      by_cases h3 : p ∉ Good_w; · exact Or.inr (Or.inr (Or.inr h3))
      rw [not_not] at h3
      simp only [Bad_I, Bad_II, Set.mem_ofPred_eq, not_lt] at h1 h2
      have hmin_pos : 0 < min (M : ℝ) (N : ℝ) := lt_min hM_pos hN_pos
      have hinv_sum : (M : ℝ)⁻¹ + (N : ℝ)⁻¹ ≤ 2 / min (M : ℝ) (N : ℝ) := by
        rw [div_eq_mul_inv]; linarith [inv_anti₀ hmin_pos (min_le_left (M : ℝ) (N : ℝ)),
          inv_anti₀ hmin_pos (min_le_right (M : ℝ) (N : ℝ))]
      have hlog_4d_nn : 0 ≤ Real.log (4 * (d : ℝ) / δ) :=
        Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
      have hlog_1δ_le : Real.log (1 / δ) ≤ Real.log ((M : ℝ) / δ) := Real.log_le_log
        (one_div_pos.mpr hδ) (div_le_div_of_nonneg_right (by exact_mod_cast hM) hδ.le)
      have hlog_ge1 : 1 ≤ Real.log ((M : ℝ) / δ) := (one_lt_log_four.trans (Real.log_lt_log
        (by norm_num) (by rw [lt_div_iff₀ hδ]; linarith))).le.trans hlog_1δ_le
      have hlog_split : Real.log (4 * (d : ℝ) / δ) ≤
          (Real.log (4 * (d : ℝ)) + 1) * Real.log ((M : ℝ) / δ) := by
        rw [Real.log_div (by positivity) hδ.ne', sub_eq_add_neg, ← Real.log_inv, ← one_div]
        nlinarith
      let u : ℝ := Real.log ((M : ℝ) / δ) / min (M : ℝ) (N : ℝ)
      have hu_nn : 0 ≤ u := div_nonneg (by positivity) hmin_pos.le
      have hbd_u : ‖wBar p - mu‖ ^ 2 ≤
          8 * (d : ℝ) * B₂ ^ 2 * (Real.log (4 * (d : ℝ)) + 1) * u := by
        have := norm_sub_sq_le_two_mul_add_two_mul (wBar p) (psiBar p.2) mu
        dsimp [r_I, r_II] at h1 h2; rw [div_eq_mul_inv] at h1 h2
        refine ((by rw [mul_add]; linarith : ‖wBar p - mu‖ ^ 2 ≤ 4 * (d : ℝ) * B₂ ^ 2 *
          Real.log (4 * (d : ℝ) / δ) * ((M : ℝ)⁻¹ + (N : ℝ)⁻¹)).trans
          (mul_le_mul_of_nonneg_left hinv_sum (by positivity))).trans ?_
        calc _ = 8 * (d : ℝ) * B₂ ^ 2 * Real.log (4 * (d : ℝ) / δ) /
              min (M : ℝ) (N : ℝ) := by ring
          _ ≤ _ := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_split
            (by positivity)) hmin_pos.le).trans_eq (by dsimp [u]; ring)
      have hwBar_norm : ‖wBar p‖ ≤ B₂ := by
        dsimp only [wBar]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hw_bdd _ _)))
          (by positivity)).trans_eq (by simp; field_simp)
      have hmu_norm : ‖mu‖ ≤ B₂ := (norm_integral_le_integral_norm _).trans ((integral_mono
        (Integrable.of_bound hψ_meas.aestronglyMeasurable B₂ (ae_of_all _ hψ_bdd)).norm
        (integrable_const B₂) hψ_bdd).trans_eq (by simp))
      have hbd_det : ‖wBar p - mu‖ ^ 2 ≤ 4 * B₂ ^ 2 := (pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le (wBar p) mu).trans (add_le_add hwBar_norm hmu_norm)) 2).trans_eq (by ring)
      have hwBar_eq : wBar p =
          ((M : ℝ) * (N : ℝ))⁻¹ • ∑ j : Fin M, ∑ i : Fin N, y (p.1 j) (τ (p.2 i)) := by
        dsimp only [wBar]; congr 1
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
          trimVec'_eq_self (h3 j i)
      have hres : ‖wBar p - mu‖ ^ 2 ≤
          C * √(Real.log ((M : ℝ) / δ) / min (M : ℝ) (N : ℝ)) := by
        by_cases hu1 : u ≤ 1
        · exact hbd_u.trans ((mul_le_mul_of_nonneg_left ((Real.mul_self_sqrt hu_nn).symm.trans_le
            (mul_le_of_le_one_left (Real.sqrt_nonneg u) (Real.sqrt_le_one.mpr hu1)))
            (by positivity)).trans (mul_le_mul_of_nonneg_right
            (by dsimp [C]; linarith [sq_nonneg B₂]) (Real.sqrt_nonneg _)))
        · exact hbd_det.trans ((le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr
            (le_of_not_ge hu1))).trans (mul_le_mul_of_nonneg_right
            (by dsimp [C]; linarith [show 0 ≤ 8 * (d : ℝ) * B₂ ^ 2 *
              (Real.log (4 * (d : ℝ)) + 1) by positivity]) (Real.sqrt_nonneg _)))
      refine Or.inl ?_; simp only [Set.mem_ofPred_eq]; rwa [← hwBar_eq, ← hmu_eq]
    have htot := (probReal_univ (μ := μ)).symm.le.trans ((measureReal_mono huniv).trans
      ((measureReal_union_le _ _).trans (add_le_add le_rfl ((measureReal_union_le _ _).trans
        (add_le_add le_rfl (measureReal_union_le _ _))))))
    linarith

/-! ### Theorem 1: Non-Asymptotic Error Bound for Empirical Risk Minimizers -/

private lemma measurable_eval_lipschitz {α : Type*} [MeasurableSpace α] {d : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : f ∈ lipschitzModelClass d L) {u : α → EuclideanSpace ℝ (Fin d)}
    (hu_meas : Measurable u) (hu : ∀ a, u a ∈ EuclideanSpace.unitCube d) {t : α → ℝ}
    (ht_meas : Measurable t) (ht : ∀ a, t a ∈ Icc (0 : ℝ) 1) :
    Measurable (fun a ↦ f (u a) (t a)) := by
  rw [lipschitzModelClass_def] at hf
  have hcont : Continuous fun p : ↥(EuclideanSpace.unitCube d) × ↥(Icc (0 : ℝ) 1) ↦
      f p.1.1 p.2.1 := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
      (continuous_pi fun k ↦ Metric.continuous_iff.mpr fun p ε hε ↦ ?_)
    let M : ℝ := max L 0 + 1; have hM_pos : 0 < M := by positivity
    refine ⟨ε / (2 * M), div_pos hε (by positivity), fun q hqp ↦ ?_⟩
    have hdu : ‖q.1.1 - p.1.1‖ ≤ dist q p :=
      (Subtype.dist_eq q.1 p.1).symm.trans_le (le_max_left _ _)
    have hdt : |q.2.1 - p.2.1| ≤ dist q p := (Real.dist_eq q.2.1 p.2.1).symm.trans_le
      ((Subtype.dist_eq q.2 p.2).symm.trans_le (le_max_right _ _))
    have hrad : √(‖q.1.1 - p.1.1‖ ^ 2 + |q.2.1 - p.2.1| ^ 2) ≤ 2 * dist q p :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) hdu 2,
          pow_le_pow_left₀ (abs_nonneg _) hdt 2, sq_nonneg (dist q p)]⟩
    rw [Real.dist_eq]
    exact ((hf.2 k q.1.1 q.1.2 p.1.1 p.1.2 q.2.1 q.2.2 p.2.1 p.2.2).trans
      (mul_le_mul ((le_max_left L 0).trans (by dsimp [M]; linarith)) hrad (Real.sqrt_nonneg _)
      hM_pos.le)).trans_lt ((mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hqp zero_lt_two)
      hM_pos).trans_eq (by have := hM_pos.ne'; field_simp))
  exact hcont.measurable.comp
    ((hu_meas.subtype_mk (h := hu)).prodMk (ht_meas.subtype_mk (h := ht)))

private lemma sqrt_two_sq_mul_div_le {B a n r : ℝ} (hB : 0 ≤ B) (hdiv : a / n ≤ r) :
    √(2 * B ^ 2 * a / n) ≤ √2 * B * √r := by
  rw [show 2 * B ^ 2 * a / n = (√2 * B) ^ 2 * (a / n) by
      rw [mul_pow, Real.sq_sqrt zero_le_two]; ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiv) (by positivity)

/-- Theorem 1: under Assumption 1(A)--(C) on `[0, 1]` and
almost-sure bound `‖y q.1 (τ q.2)‖ ≤ B₂`, with probability at least $1 - 4\delta$, every ERM
satisfies the error bound. -/
theorem non_asymptotic_erm_bound {Ω_y Ω_τ : Type*}
    [MeasurableSpace Ω_y] [MeasurableSpace Ω_τ]
    (P_y : Measure Ω_y) [IsProbabilityMeasure P_y]
    (P_τ : Measure Ω_τ) [IsProbabilityMeasure P_τ]
    {d : ℕ} {L B₂ : ℝ} (hL : 0 < L) (hB₂ : 0 ≤ B₂)
    {y : Ω_y → ℝ → EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {x₀ : EuclideanSpace ℝ (Fin d)} {τ : Ω_τ → ℝ}
    (hAssump : denaturationDataAssumption P_y 1 y φ x₀)
    (hy : Measurable (Function.uncurry y)) (hy0 : ∀ ω₁, y ω₁ 0 ∈ EuclideanSpace.unitCube d)
    (hτ_meas : Measurable τ) (hτ : ∀ ω₂, τ ω₂ ∈ Icc (0 : ℝ) 1)
    (hy_bdd : ∀ᵐ q ∂(P_y.prod P_τ), ‖y q.1 (τ q.2)‖ ≤ B₂) :
    ∃ C > 0, ∀ {M N : ℕ}, 1 ≤ M → 1 ≤ N → ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      1 - 4 * δ ≤
        ((Measure.pi fun _ : Fin M ↦ P_y).prod
          (Measure.pi fun _ : Fin N ↦ P_τ)).real
          {p : (Fin M → Ω_y) × (Fin N → Ω_τ) |
            ∀ fHat, IsEmpiricalRiskMinimizer L
              (fun j ↦ y (p.1 j) 0) (fun i ↦ τ (p.2 i))
              (fun j i ↦ y (p.1 j) (τ (p.2 i))) fHat →
            ‖ermPrediction (fun j ↦ y (p.1 j) 0) fHat - x₀‖ ^ 2 ≤
              C * (approximationError (P_y.prod P_τ) (fun q t ↦ y q.1 t)
                  (fun q ↦ τ q.2) L +
                denaturationGap P_τ φ τ x₀ +
                L ^ 2 * (∫ ω₂, (τ ω₂) ^ 2 ∂P_τ) +
                (N : ℝ) ^ (-(1 / 2 : ℝ)) +
                √((min (M : ℝ) (N : ℝ))⁻¹ * Real.log ((M : ℝ) / δ)))} := by
  obtain ⟨C_rad, hC_rad, hRad_bd⟩ := exists_conditionalLossRademacher_bound P_τ hL hB₂
  obtain ⟨C_mean, hC_mean, hMean_bd⟩ := empirical_target_mean_concentration P_y P_τ hB₂
  let B : ℝ := sharpUniformLossRadius d L (√(d : ℝ)) B₂
  have hB_nn : 0 ≤ B := sharpUniformLossRadius_nonneg d L (√(d : ℝ)) B₂
  let C : ℝ := 8 + 2 * (d : ℝ) + 4 * (1 + 2 * C_rad) +
    2 * (d : ℝ) * L ^ 2 + 8 * √2 * B + 8 * C_mean
  refine ⟨C, by positivity, fun {M N} hM hN {δ} hδ hδ1 ↦ ?_⟩
  by_cases hδ4 : 1 / 4 ≤ δ
  · exact (by linarith : 1 - 4 * δ ≤ 0).trans measureReal_nonneg
  · have hδ4' : δ < 1 / 4 := lt_of_not_ge hδ4
    let μ := (Measure.pi fun _ : Fin M ↦ P_y).prod (Measure.pi fun _ : Fin N ↦ P_τ)
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hmin_pos : 0 < min (M : ℝ) (N : ℝ) := lt_min hM_pos hN_pos
    have hNrpow_eq : (N : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / √(N : ℝ) := by
      rw [Real.rpow_neg hN_pos.le, ← Real.sqrt_eq_rpow, one_div]
    let S_loss : Set ℝ := (fun f ↦ populationTimeAwareLoss (P_y.prod P_τ)
      (fun q t ↦ y q.1 t) (fun q ↦ τ q.2) f) '' lipschitzModelClass d L
    have hS_ne : S_loss.Nonempty := ⟨_, 0, zero_mem_lipschitzModelClass hL.le, rfl⟩
    have happrox_nn : 0 ≤ approximationError (P_y.prod P_τ) (fun q t ↦ y q.1 t)
        (fun q ↦ τ q.2) L := by
      rw [approximationError_def]; refine le_csInf hS_ne ?_; rintro _ ⟨_, _, rfl⟩
      dsimp only; rw [populationTimeAwareLoss_def]; exact integral_nonneg fun _ ↦ sq_nonneg _
    obtain ⟨_, ⟨fStar, hfStar, rfl⟩, hfStar_lt⟩ := exists_lt_of_csInf_lt hS_ne
      (lt_add_of_pos_right _ (hNrpow_eq ▸ one_div_pos.mpr (Real.sqrt_pos.mpr hN_pos)))
    rw [← approximationError_def] at hfStar_lt
    let radTerm : ℝ := √((min (M : ℝ) (N : ℝ))⁻¹ * Real.log ((M : ℝ) / δ))
    have h1δ_le : Real.log (1 / δ) ≤ Real.log ((M : ℝ) / δ) := Real.log_le_log
      (one_div_pos.mpr hδ) (div_le_div_of_nonneg_right (by exact_mod_cast hM) hδ.le)
    have hlog_1_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1)
    let G₁_τ : Set (Fin N → Ω_τ) := {ω₂_vec | (N : ℝ)⁻¹ * ∑ i : Fin N, (τ (ω₂_vec i)) ^ 2 ≤
      (∫ ω₂, (τ ω₂) ^ 2 ∂P_τ) + √(Real.log (1 / δ) / (2 * (N : ℝ)))}
    have hBad₁ : μ.real ((univ ×ˢ G₁_τ)ᶜ) ≤ δ := by
      rw [show (univ ×ˢ G₁_τ : Set (_ × _))ᶜ = univ ×ˢ G₁_τᶜ by ext; simp, measureReal_def,
        Measure.prod_prod, measure_univ, one_mul, ← measureReal_def]
      exact measureReal_compl_le_of_le_real (measurableSet_le (measurable_const.mul
        (Finset.measurable_sum Finset.univ fun i _ ↦
          (hτ_meas.comp (measurable_pi_apply i)).pow_const 2)) measurable_const)
        (empirical_tau_sq_mean_concentration P_τ hN hτ_meas hτ hδ hδ1)
    let rhs₂ : ℝ := populationTimeAwareLoss (P_y.prod P_τ) (fun q t ↦ y q.1 t)
        (fun q ↦ τ q.2) fStar + 2 * (C_rad / √(N : ℝ)) +
      √(2 * B ^ 2 * Real.log ((M : ℝ) / δ) / (N : ℝ)) + √(2 * B ^ 2 * Real.log (1 / δ) / (M : ℝ))
    let G₂ : Set ((Fin M → Ω_y) × (Fin N → Ω_τ)) := {p | empiricalTimeAwareLoss
      (fun j ↦ y (p.1 j) 0) (fun i ↦ τ (p.2 i)) (fun j i ↦ y (p.1 j) (τ (p.2 i))) fStar ≤ rhs₂}
    have hG₂_meas : MeasurableSet G₂ := measurableSet_le (by
      simp_rw [empiricalTimeAwareLoss_def]; refine (Finset.measurable_sum Finset.univ fun j _ ↦
        Finset.measurable_sum Finset.univ fun i _ ↦ ?_).const_mul _
      have hy0j : Measurable fun p : (Fin M → Ω_y) × (Fin N → Ω_τ) ↦ y (p.1 j) 0 :=
        (hy.comp (measurable_id.prodMk (measurable_const (a := (0 : ℝ))))).comp
          ((measurable_pi_apply j).comp measurable_fst)
      have hτi : Measurable fun p : (Fin M → Ω_y) × (Fin N → Ω_τ) ↦ τ (p.2 i) :=
        hτ_meas.comp ((measurable_pi_apply i).comp measurable_snd)
      exact (((measurable_eval_lipschitz hfStar hy0j (fun p ↦ hy0 (p.1 j)) hτi
        (fun p ↦ hτ (p.2 i))).sub (hy.comp (((measurable_pi_apply j).comp measurable_fst).prodMk
        hτi))).norm).pow_const 2) measurable_const
    have hBad₂ : μ.real G₂ᶜ ≤ 2 * δ := by
      let H_rad : Set ((Fin M → Ω_y) × (Fin N → Ω_τ)) :=
        {p | ∀ j : Fin M, ∀ᵐ ω₂ ∂P_τ, ‖y (p.1 j) (τ ω₂)‖ ≤ B₂}
      have hH_rad : ∀ᵐ p ∂μ, p ∈ H_rad := ae_all_iff.mpr fun j ↦
        ((measurePreserving_eval (fun _ ↦ P_y) j).comp
          measurePreserving_fst).quasiMeasurePreserving.ae (Measure.ae_ae_of_ae_prod hy_bdd)
      have hH_rad_null : μ.real H_radᶜ = 0 := by
        rw [measureReal_def, show H_radᶜ = {p | p ∉ H_rad} from rfl, ae_iff.mp hH_rad,
          ENNReal.toReal_zero]
      have h_uc := uniform_convergence_u_statistics P_y P_τ hM hN hL.le hfStar hy hy0 hτ_meas hτ
        hy_bdd hδ hδ1
      have h_uc_sub : {p : (Fin M → Ω_y) × (Fin N → Ω_τ) |
          empiricalTimeAwareLoss (fun j ↦ y (p.1 j) 0) (fun i ↦ τ (p.2 i))
            (fun j i ↦ y (p.1 j) (τ (p.2 i))) fStar ≤
          populationTimeAwareLoss (P_y.prod P_τ) (fun q t ↦ y q.1 t) (fun q ↦ τ q.2) fStar +
            2 * ((M : ℝ)⁻¹ * ∑ j : Fin M, conditionalLossRademacher P_τ d N L (y (p.1 j)) τ) +
            √(2 * (sharpUniformLossRadius d L (√(d : ℝ)) B₂) ^ 2 *
              Real.log ((M : ℝ) / δ) / (N : ℝ)) +
            √(2 * (sharpUniformLossRadius d L (√(d : ℝ)) B₂) ^ 2 *
              Real.log (1 / δ) / (M : ℝ))} ⊆ G₂ ∪ H_radᶜ := fun p hp ↦ by
        by_cases hrad : p ∉ H_rad; · exact Or.inr hrad
        rw [not_not] at hrad; refine Or.inl ?_
        simp only [G₂, Set.mem_ofPred_eq] at hp ⊢
        have hrad_avg : (M : ℝ)⁻¹ * ∑ j : Fin M,
            conditionalLossRademacher P_τ d N L (y (p.1 j)) τ ≤ C_rad / √(N : ℝ) :=
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hRad_bd hN (hy0 (p.1 j))
            hτ_meas hτ (hy.comp (measurable_const.prodMk hτ_meas)) (hrad j))
            (inv_nonneg.mpr hM_pos.le)).trans_eq <| by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
              exact inv_mul_cancel_left₀ hM_pos.ne' _
        linarith
      have hG₂_le : 1 - 2 * δ ≤ μ.real G₂ := by
        linarith [h_uc, measureReal_mono (μ := μ) h_uc_sub, measureReal_union_le (μ := μ) G₂ H_radᶜ,
          hH_rad_null]
      exact measureReal_compl_le_of_le_real hG₂_meas hG₂_le
    let G₃ : Set ((Fin M → Ω_y) × (Fin N → Ω_τ)) := {p | ‖(((M : ℝ) * (N : ℝ))⁻¹ •
        ∑ j : Fin M, ∑ i : Fin N, y (p.1 j) (τ (p.2 i))) - (∫ ω₂, φ x₀ (τ ω₂) ∂P_τ)‖ ^ 2 ≤
      C_mean * √(Real.log ((M : ℝ) / δ) / min (M : ℝ) (N : ℝ))}
    have hBad₃ : μ.real G₃ᶜ ≤ δ := measureReal_compl_le_of_le_real (measurableSet_le
      (((measurable_double_avg hy hτ_meas).sub measurable_const).norm.pow_const 2)
      measurable_const) (hMean_bd hM hN hAssump hy hτ_meas hτ hy_bdd hδ hδ4')
    have huniv : univ ⊆ {p : (Fin M → Ω_y) × (Fin N → Ω_τ) |
        ∀ fHat, IsEmpiricalRiskMinimizer L (fun j ↦ y (p.1 j) 0) (fun i ↦ τ (p.2 i))
          (fun j i ↦ y (p.1 j) (τ (p.2 i))) fHat →
        ‖ermPrediction (fun j ↦ y (p.1 j) 0) fHat - x₀‖ ^ 2 ≤
          C * (approximationError (P_y.prod P_τ) (fun q t ↦ y q.1 t) (fun q ↦ τ q.2) L +
            denaturationGap P_τ φ τ x₀ + L ^ 2 * (∫ ω₂, (τ ω₂) ^ 2 ∂P_τ) +
            (N : ℝ) ^ (-(1 / 2 : ℝ)) + radTerm)} ∪
        ((univ ×ˢ G₁_τ)ᶜ ∪ (G₂ᶜ ∪ G₃ᶜ)) := fun p _ ↦ by
      by_cases hp1 : p ∉ univ ×ˢ G₁_τ; · exact Or.inr (Or.inl hp1)
      by_cases hp2 : p ∉ G₂; · exact Or.inr (Or.inr (Or.inl hp2))
      by_cases hp3 : p ∉ G₃; · exact Or.inr (Or.inr (Or.inr hp3))
      rw [not_not] at hp1 hp2 hp3
      refine Or.inl fun fHat hfHat ↦ ?_
      rw [isEmpiricalRiskMinimizer_def] at hfHat
      let y0p := fun j ↦ y (p.1 j) 0; let τp := fun i ↦ τ (p.2 i)
      let yτp := fun j i ↦ y (p.1 j) (τ (p.2 i))
      let yBar : EuclideanSpace ℝ (Fin d) :=
        ((M : ℝ) * (N : ℝ))⁻¹ • ∑ j : Fin M, ∑ i : Fin N, yτp j i
      have h2 := erm_time_shift_sq_le hM hN (fun j ↦ hy0 (p.1 j)) (fun i ↦ hτ (p.2 i)) hfHat.1
      have h4 := empirical_target_sq_error_le P_y P_τ hAssump hy hτ_meas hτ hy_bdd yBar
      have hsqrt_1δ : √(Real.log (1 / δ) / (2 * (N : ℝ))) ≤ radTerm :=
        Real.sqrt_le_sqrt ((div_eq_inv_mul _ _).trans_le <| mul_le_mul (inv_anti₀ hmin_pos
          (by linarith [min_le_right (M : ℝ) (N : ℝ)])) h1δ_le hlog_1_nn (by positivity))
      have hsqrt_N : √(2 * B ^ 2 * Real.log ((M : ℝ) / δ) / (N : ℝ)) ≤ √2 * B * radTerm :=
        sqrt_two_sq_mul_div_le hB_nn ((div_eq_inv_mul _ _).trans_le <| mul_le_mul_of_nonneg_right
          (inv_anti₀ hmin_pos (min_le_right _ _)) (hlog_1_nn.trans h1δ_le))
      have hsqrt_M : √(2 * B ^ 2 * Real.log (1 / δ) / (M : ℝ)) ≤ √2 * B * radTerm :=
        sqrt_two_sq_mul_div_le hB_nn ((div_eq_inv_mul _ _).trans_le <| mul_le_mul (inv_anti₀
          hmin_pos (min_le_left _ _)) h1δ_le hlog_1_nn (inv_nonneg.mpr hmin_pos.le))
      have hG₃_mem : ‖yBar - ∫ ω₂, φ x₀ (τ ω₂) ∂P_τ‖ ^ 2 ≤ C_mean * radTerm := by
        simpa only [G₃, Set.mem_ofPred_eq, radTerm, div_eq_inv_mul] using hp3
      have hT₁ : ‖ermPrediction y0p fHat - ((M : ℝ) * (N : ℝ))⁻¹ •
          ∑ j : Fin M, ∑ i : Fin N, fHat (y0p j) (τp i)‖ ^ 2 ≤
          (d : ℝ) * (L ^ 2 * (∫ ω₂, (τ ω₂) ^ 2 ∂P_τ)) + (d : ℝ) * L ^ 2 * radTerm :=
        h2.trans ((mul_le_mul_of_nonneg_left (hp1.2.trans (add_le_add le_rfl hsqrt_1δ))
          (by positivity)).trans_eq (by ring))
      have hT₂ : empiricalTimeAwareLoss y0p τp yτp fHat ≤
          approximationError (P_y.prod P_τ) (fun q t ↦ y q.1 t) (fun q ↦ τ q.2) L +
            (1 + 2 * C_rad) * (N : ℝ) ^ (-(1 / 2 : ℝ)) + 2 * √2 * B * radTerm := by
        have hrad_rw : 2 * (C_rad / √(N : ℝ)) = 2 * C_rad * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [hNrpow_eq, div_eq_mul_inv, one_div]; ring
        have hfp : empiricalTimeAwareLoss y0p τp yτp fStar ≤ rhs₂ := hp2; dsimp only [rhs₂] at hfp
        linarith [hfHat.2 fStar hfStar, hfStar_lt.le, hsqrt_N, hsqrt_M, hrad_rw]
      have hcomb : ‖ermPrediction y0p fHat - x₀‖ ^ 2 ≤
          4 * approximationError (P_y.prod P_τ) (fun q t ↦ y q.1 t) (fun q ↦ τ q.2) L +
            8 * denaturationGap P_τ φ τ x₀ + 2 * (d : ℝ) * (L ^ 2 * (∫ ω₂, (τ ω₂) ^ 2 ∂P_τ)) +
            4 * (1 + 2 * C_rad) * (N : ℝ) ^ (-(1 / 2 : ℝ)) +
            (2 * (d : ℝ) * L ^ 2 + 8 * √2 * B + 8 * C_mean) * radTerm := by
        rw [integral_prod_y_eq_integral_denaturation P_y P_τ hAssump hy hτ_meas hτ hy_bdd] at h4
        linarith [erm_sq_error_le_time_shift_add_denatured_error y0p τp fHat x₀,
          denatured_pred_sq_error_le hM hN y0p τp yτp fHat x₀]
      have hgap_nn : 0 ≤ denaturationGap P_τ φ τ x₀ := by
        rw [denaturationGap_def]; exact sq_nonneg _
      have hτsq_nn : 0 ≤ L ^ 2 * ∫ ω₂, (τ ω₂) ^ 2 ∂P_τ :=
        mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
      have hrad_nn : 0 ≤ radTerm := Real.sqrt_nonneg _
      refine hcomb.trans ?_; rw [mul_add C, mul_add C, mul_add C, mul_add C]
      gcongr <;> (dsimp [C]; linarith
        [show 0 ≤ 2 * (d : ℝ) * L ^ 2 by positivity, show 0 ≤ 8 * √2 * B by positivity])
    linarith [measureReal_ge_one_sub_of_subset_union_two huniv hBad₁
      ((measureReal_union_le _ _).trans (add_le_add hBad₂ hBad₃))]

/-- Joint existence-and-bound corollary of `exists_empiricalRiskMinimizer` and
`non_asymptotic_erm_bound`. -/
theorem exists_erm_with_non_asymptotic_bound {Ω_y Ω_τ : Type*}
    [MeasurableSpace Ω_y] [MeasurableSpace Ω_τ]
    (P_y : Measure Ω_y) [IsProbabilityMeasure P_y]
    (P_τ : Measure Ω_τ) [IsProbabilityMeasure P_τ]
    {d : ℕ} {L B₂ : ℝ} (hL : 0 < L) (hB₂ : 0 ≤ B₂)
    {y : Ω_y → ℝ → EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {x₀ : EuclideanSpace ℝ (Fin d)} {τ : Ω_τ → ℝ}
    (hAssump : denaturationDataAssumption P_y 1 y φ x₀)
    (hy : Measurable (Function.uncurry y)) (hy0 : ∀ ω₁, y ω₁ 0 ∈ EuclideanSpace.unitCube d)
    (hτ_meas : Measurable τ) (hτ : ∀ ω₂, τ ω₂ ∈ Icc (0 : ℝ) 1)
    (hy_bdd : ∀ᵐ q ∂(P_y.prod P_τ), ‖y q.1 (τ q.2)‖ ≤ B₂) :
    ∃ C > 0, ∀ {M N : ℕ}, 1 ≤ M → 1 ≤ N → ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      1 - 4 * δ ≤
        ((Measure.pi fun _ : Fin M ↦ P_y).prod
          (Measure.pi fun _ : Fin N ↦ P_τ)).real
          {p : (Fin M → Ω_y) × (Fin N → Ω_τ) |
            ∃ fHat, IsEmpiricalRiskMinimizer L
              (fun j ↦ y (p.1 j) 0) (fun i ↦ τ (p.2 i))
              (fun j i ↦ y (p.1 j) (τ (p.2 i))) fHat ∧
            ‖ermPrediction (fun j ↦ y (p.1 j) 0) fHat - x₀‖ ^ 2 ≤
              C * (approximationError (P_y.prod P_τ) (fun q t ↦ y q.1 t)
                  (fun q ↦ τ q.2) L +
                denaturationGap P_τ φ τ x₀ +
                L ^ 2 * (∫ ω₂, (τ ω₂) ^ 2 ∂P_τ) +
                (N : ℝ) ^ (-(1 / 2 : ℝ)) +
                √((min (M : ℝ) (N : ℝ))⁻¹ * Real.log ((M : ℝ) / δ)))} := by
  obtain ⟨C, hC, hbd⟩ := non_asymptotic_erm_bound P_y P_τ hL hB₂ hAssump hy hy0 hτ_meas hτ hy_bdd
  refine ⟨C, hC, fun {M N} hM hN {δ} hδ hδ1 ↦ (hbd hM hN hδ hδ1).trans <|
    measureReal_mono fun p hp ↦ Exists.elim (exists_empiricalRiskMinimizer hL.le
      (fun j ↦ hy0 (p.1 j)) (fun i ↦ hτ (p.2 i)) (fun j i ↦ y (p.1 j) (τ (p.2 i))))
      fun fHat hfHat ↦ ⟨fHat, hfHat, hp fHat hfHat⟩⟩

end Papers.arxiv_2405_01124
