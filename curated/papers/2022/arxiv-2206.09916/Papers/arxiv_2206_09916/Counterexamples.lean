module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amir-Salar Esteki, Hossein Moradian, and Solmaz S. Kia, "The fastest linearly converging
discrete-time average consensus using buffered information", arXiv:2206.09916 (v1),
https://arxiv.org/abs/2206.09916. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2206_09916.DelayDifference
public import Papers.arxiv_2206_09916.GraphLaplacianBasis
public import Papers.arxiv_2206_09916.KuruklisDisk

import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2206.09916v1`

Concrete counterexamples on connected undirected graphs satisfying every standing and local
assumption of Esteki, Moradian, and Kia, *The fastest linearly converging discrete-time average
consensus using buffered information* (`arXiv:2206.09916v1`):

1. **Admissible delay bound and one-step delay tolerance**:
   `Papers.arxiv_2206_09916.paperDhat` and `Papers.arxiv_2206_09916.paperDbar` formalize the
   literal integer bound printed in Section IV. On $K_2$ ($\lambda_2 = \lambda_N = 2$),
   $\delta = 3 / 4 \in (0, 2 / \lambda_N)$ gives `paperDhat δ 2 ∈ (0, 1)` and `paperDbar δ 2 = 1`
   while `kuruklisPoly (δ * 2) 1 = X^2 - X + 3/2` has roots of modulus $\sqrt{3 / 2} > 1$ and
   $d = 1$ is unstable; likewise $\delta = 1 / 4 \in (0, 1 / \lambda_N)$ gives
   `paperDhat δ 2 ∈ (2, 3)` and `paperDbar δ 2 = 3` while $2 \sin(\pi / 14) < 1 / 2$ makes $d = 3$
   unstable.
2. **Convergence-factor delay bound and supercritical delay monotonicity**: On $K_2$, at
   $\delta = 1 / 5$ ($c = 2 / 5$, $|1 - c| = 3 / 5$) and $d = 1$, $\phi = \arccos(3 / 10)$ solves
   $\sin(1 \cdot \phi) / \sin(2\phi) = 1 / |1 - c|$ and satisfies both literal inequalities of the
   printed bound while $|1 - c| = 3 / 5 < \sqrt{2 / 5} = \mathrm{kuruklisMaxRootMod}(2 / 5, 1)$.
   At $\delta = 1 / 4$ ($c = 1 / 2$), `kuruklisCrit d < 1 / 2` for $d = 1, 2, 3$, yet
   `kuruklisMaxRootMod (1 / 2) d` strictly increases across $d = 1, 2, 3$.
3. **Triple Momentum parameter ratio**: Formalizing the literal recurrence
   (`Papers.arxiv_2206_09916.paperTmRho`, `Papers.arxiv_2206_09916.paperTmX`) with
   $\rho = 1 - \sqrt{\lambda_N / \lambda_2}$, all denominators are nonzero yet zero-average
   eigenmode trajectories diverge geometrically on both a weighted connected graph
   (`Papers.arxiv_2206_09916.weightedTmCounterexampleGraph`, $\lambda_2 = 3$, $\lambda_3 = 27$,
   $\rho = -2$) and the unweighted path graph `SimpleGraph.pathGraph 4`
   ($\lambda_2 = 2 - \sqrt{2}$, $\lambda_4 = 2 + \sqrt{2}$, $\rho < -1$).

## Main declarations

- `Papers.arxiv_2206_09916.paperDhat`, `Papers.arxiv_2206_09916.paperDbar`,
  `Papers.arxiv_2206_09916.paperDhat_lt_paperDbar`,
  `Papers.arxiv_2206_09916.paperDbar_le_of_paperDhat_lt`,
  `Papers.arxiv_2206_09916.paperDbar_eq_iff`,
  `Papers.arxiv_2206_09916.completeGraph_two_paperDhat_three_quarters`,
  `Papers.arxiv_2206_09916.completeGraph_two_paperDbar_three_quarters`,
  `Papers.arxiv_2206_09916.counterexample_admissible_delay_one_unstable`,
  `Papers.arxiv_2206_09916.completeGraph_two_paperDhat_one_quarter`,
  `Papers.arxiv_2206_09916.completeGraph_two_paperDbar_one_quarter`,
  `Papers.arxiv_2206_09916.counterexample_admissible_delay_three_unstable`.
- `Papers.arxiv_2206_09916.counterexample_delay_rate_inverted_angle`,
  `Papers.arxiv_2206_09916.counterexample_delay_rate_not_decreasing`.
- `Papers.arxiv_2206_09916.paperTmRho`, `Papers.arxiv_2206_09916.paperTmAlpha`,
  `Papers.arxiv_2206_09916.paperTmBeta`, `Papers.arxiv_2206_09916.paperTmGamma`,
  `Papers.arxiv_2206_09916.paperTmDelta`, `Papers.arxiv_2206_09916.paperTmXi`,
  `Papers.arxiv_2206_09916.paperTmY`, `Papers.arxiv_2206_09916.paperTmX`,
  `Papers.arxiv_2206_09916.completeGraph_two_paperTmX_eq_avg`,
  `Papers.arxiv_2206_09916.paperTmX_top_eigenmode_add_two`,
  `Papers.arxiv_2206_09916.weightedTmCounterexampleGraph`,
  `Papers.arxiv_2206_09916.weightedTmCounterexampleGraph_isUndirectedConnectedGraph`,
  `Papers.arxiv_2206_09916.weightedTmCounterexampleGraph_lapLambdaTwo`,
  `Papers.arxiv_2206_09916.weightedTmCounterexampleGraph_lapLambdaMax`,
  `Papers.arxiv_2206_09916.counterexample_paperTm_weighted_diverges`,
  `Papers.arxiv_2206_09916.pathGraph_four_lapLambdaTwo`,
  `Papers.arxiv_2206_09916.pathGraph_four_lapLambdaMax`,
  `Papers.arxiv_2206_09916.counterexample_paperTm_pathGraph_four_diverges`.

## Source correspondence

- `main.tex` (`arXiv:2206.09916v1`):
  - Section IV, Lemma IV.1, Eq. (14), and line 522 (`main.tex:514-522`):
    `Papers.arxiv_2206_09916.paperDhat`, `Papers.arxiv_2206_09916.paperDbar`,
    `Papers.arxiv_2206_09916.counterexample_admissible_delay_one_unstable`,
    `Papers.arxiv_2206_09916.counterexample_admissible_delay_three_unstable`.
  - Section IV & Appendix, Theorem IV.1 and Eq. (16) (`main.tex:530-536, 702-714`):
    `Papers.arxiv_2206_09916.counterexample_delay_rate_inverted_angle`,
    `Papers.arxiv_2206_09916.counterexample_delay_rate_not_decreasing`.
  - Section V, Eq. (18) and line 599 (`main.tex:592-599, 625-630`):
    `Papers.arxiv_2206_09916.paperTmRho`, `Papers.arxiv_2206_09916.paperTmX`,
    `Papers.arxiv_2206_09916.counterexample_paperTm_weighted_diverges`,
    `Papers.arxiv_2206_09916.counterexample_paperTm_pathGraph_four_diverges`.

## Formalization Notes

1. In Lemma IV.1, Eq. (14), and line 522 (`main.tex:514-522`), writing $d > \hat{d}$ instead of
   $d < \hat{d}$ makes $\bar{d}$ the first unstable integer delay, and stepsizes
   $\delta \in [1 / \lambda_N, 2 / \lambda_N)$ do not tolerate $d = 1$.
2. In Theorem IV.1, Eq. (16), and line 535 (`main.tex:530-536`),
   $\sin(d\phi) / \sin((d + 1)\phi) = 1 / |1 - \delta \lambda_i|$ inverts $|1 - \delta \lambda_i|$,
   and $d^d / (d + 1)^{d + 1} < \delta \lambda_i$ reverses the subcritical regime in which the
   convergence factor decreases with delay.
3. In Eq. (18), line 599, and Theorem V.1 (`main.tex:599, 625-630`),
   $\rho = 1 - \sqrt{\lambda_N / \lambda_2}$ inverts $\rho = 1 - \sqrt{\lambda_2 / \lambda_N}$ and
   diverges geometrically whenever $\lambda_N > 4 \lambda_2$.
-/

public section

namespace Papers.arxiv_2206_09916

open Filter Matrix SimpleGraph Topology
open scoped Matrix InnerProductSpace Polynomial Topology

/-! ### 1. Admissible Delay Bound (`paperDhat`, `paperDbar`) and $K_2$ Instability -/

/-- Literal critical delay threshold `(1 / 2) * (π / (2 * arcsin(δ * lam / 2)) - 1)` associated
with stepsize `δ` and nonzero Laplacian eigenvalue `lam`. -/
noncomputable def paperDhat (δ lam : ℝ) : ℝ :=
  (1 / 2) * (Real.pi / (2 * Real.arcsin (δ * lam / 2)) - 1)
lemma paperDhat_def (δ lam : ℝ) :
    paperDhat δ lam = (1 / 2) * (Real.pi / (2 * Real.arcsin (δ * lam / 2)) - 1) := by
  rw [paperDhat]

/-- Literal nonnegative integer delay bound `min {d ∈ ℕ | paperDhat δ lam < d}`. -/
noncomputable def paperDbar (δ lam : ℝ) : ℕ := sInf {d : ℕ | paperDhat δ lam < (d : ℝ)}
lemma paperDbar_def (δ lam : ℝ) : paperDbar δ lam = sInf {d : ℕ | paperDhat δ lam < (d : ℝ)} := by
  rw [paperDbar]

/-- `paperDbar δ lam` strictly exceeds `paperDhat δ lam`. -/
theorem paperDhat_lt_paperDbar (δ lam : ℝ) : paperDhat δ lam < (paperDbar δ lam : ℝ) := by
  rw [paperDbar_def]
  exact Nat.sInf_mem (⟨_, exists_nat_gt (paperDhat δ lam) |>.choose_spec⟩ :
    {d : ℕ | paperDhat δ lam < (d : ℝ)}.Nonempty)

/-- `paperDbar δ lam` is at most any `d : ℕ` exceeding `paperDhat δ lam`. -/
theorem paperDbar_le_of_paperDhat_lt {δ lam : ℝ} {d : ℕ} (hd : paperDhat δ lam < (d : ℝ)) :
    paperDbar δ lam ≤ d := by rw [paperDbar_def]; exact Nat.sInf_le hd

/-- Characterization of `paperDbar δ lam = m` as the least natural number above
`paperDhat δ lam`. -/
theorem paperDbar_eq_iff {δ lam : ℝ} {m : ℕ} :
    paperDbar δ lam = m ↔
      paperDhat δ lam < (m : ℝ) ∧ ∀ d : ℕ, paperDhat δ lam < (d : ℝ) → m ≤ d :=
  ⟨fun h ↦ ⟨h ▸ paperDhat_lt_paperDbar δ lam, fun _ hd ↦ h ▸ paperDbar_le_of_paperDhat_lt hd⟩,
    fun ⟨hlt, hmin⟩ ↦ le_antisymm (paperDbar_le_of_paperDhat_lt hlt)
      (hmin _ (paperDhat_lt_paperDbar δ lam))⟩

private lemma sin_pi_div_fourteen_lt : Real.sin (Real.pi / 14) < 9 / 40 := by
  linarith [Real.sin_le (div_nonneg Real.pi_pos.le (by norm_num : (0 : ℝ) ≤ 14)), Real.pi_lt_d2]

private lemma quarter_lt_sin_pi_div_ten : (1 / 4 : ℝ) < Real.sin (Real.pi / 10) := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
  have h6 : Real.pi / 6 ∈ Set.Icc 0 Real.pi :=
    ⟨div_nonneg Real.pi_pos.le (by norm_num), div_le_self Real.pi_pos.le (by norm_num)⟩
  have hsec := strictConcaveOn_sin_Icc.concaveOn.2 h0 h6 (by norm_num : (0 : ℝ) ≤ 2 / 5)
    (by norm_num : (0 : ℝ) ≤ 3 / 5) (by norm_num)
  have hcomb : (2 / 5 : ℝ) • (0 : ℝ) + (3 / 5 : ℝ) • (Real.pi / 6) = Real.pi / 10 := by
    simp only [smul_eq_mul]; ring
  rw [hcomb, smul_eq_mul, smul_eq_mul, Real.sin_zero, Real.sin_pi_div_six] at hsec
  linarith

private lemma delayCharPoly_fin_one_neg_eq_kuruklisPoly (lam δ : ℝ) (d : ℕ) :
    delayCharPoly (Matrix.of fun (_ _ : Fin 1) ↦ -lam) δ d =
      kuruklisPoly (δ * lam) d := by
  rw [delayCharPoly_def, Matrix.det_unique, kuruklisPoly_def]
  simp only [Fin.default_eq_zero, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    Matrix.map_apply, Function.comp_apply, Complex.ofRealHom_eq_coe, Matrix.of_apply, smul_eq_mul,
    mul_one, Complex.ofReal_mul, Polynomial.smul_eq_C_mul, map_neg, map_mul]
  ring

private lemma delayCharPoly_completeGraph_two_neg_outLaplacian (δ : ℝ) (d : ℕ) :
    delayCharPoly (-((SimpleGraph.completeGraph (Fin 2)).adjMatrix ℝ).outLaplacian) δ d =
      (Polynomial.X ^ (d + 1) - Polynomial.X ^ d) * kuruklisPoly (δ * 2) d := by
  set A : Matrix (Fin 2) (Fin 2) ℝ := (SimpleGraph.completeGraph (Fin 2)).adjMatrix ℝ
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hL00 : (-A.outLaplacian) 0 0 = -1 := by
    simp [A, outLaplacian_apply, outWeight_def, Fin.sum_univ_two]
  have hL11 : (-A.outLaplacian) 1 1 = -1 := by
    simp [A, outLaplacian_apply, outWeight_def, Fin.sum_univ_two]
  have hL01 : (-A.outLaplacian) 0 1 = 1 := by simp [A, outLaplacian_apply, h01]
  have hL10 : (-A.outLaplacian) 1 0 = 1 := by simp [A, outLaplacian_apply, h10]
  rw [delayCharPoly_def, Matrix.det_fin_two, kuruklisPoly_def]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, h01, h10,
    Matrix.map_apply, Function.comp_apply, Complex.ofRealHom_eq_coe, smul_eq_mul, mul_one, mul_zero,
    Polynomial.smul_eq_C_mul, Complex.ofReal_mul, Complex.ofReal_ofNat, map_mul, map_ofNat]
  rw [hL00, hL11, hL01, hL10]
  push_cast; simp only [map_neg, map_one]; ring

private lemma not_isDelayAsympStable_completeGraph_two_of_root {δ : ℝ} {d : ℕ} {s : ℂ}
    (hs : (kuruklisPoly (δ * 2) d).IsRoot s) (hgt : 1 ≤ ‖s‖) :
    let A := (SimpleGraph.completeGraph (Fin 2)).adjMatrix ℝ
    ¬ IsDelayAsympStable (-A.outLaplacian) δ d ∧
      ¬ IsDelayAsympStable (Matrix.of fun (_ _ : Fin 1) ↦ -lapLambdaTwo A) δ d := by
  intro A; constructor <;> rw [isDelayAsympStable_iff_roots_norm_lt_one] <;> intro hstab
  · have hroot : (delayCharPoly (-A.outLaplacian) δ d).IsRoot s := by
      rw [Polynomial.IsRoot, delayCharPoly_completeGraph_two_neg_outLaplacian, Polynomial.eval_mul,
        hs.eq_zero, mul_zero]
    linarith [hstab s hroot]
  · have hroot : (delayCharPoly (Matrix.of fun (_ _ : Fin 1) ↦ -lapLambdaTwo A) δ d).IsRoot s := by
      rwa [delayCharPoly_fin_one_neg_eq_kuruklisPoly, completeGraph_two_adjMatrix_lapLambdaTwo]
    linarith [hstab s hroot]

/-- On $K_2$ ($\lambda_2 = 2$) at stepsize $\delta = 3 / 4$, `paperDhat (3 / 4) 2` lies strictly in
`(0, 1)`. -/
theorem completeGraph_two_paperDhat_three_quarters :
    0 < paperDhat (3 / 4) 2 ∧ paperDhat (3 / 4) 2 < 1 := by
  rw [paperDhat_def, show (3 / 4 : ℝ) * 2 / 2 = 3 / 4 by norm_num]
  have hasin_pos : 0 < Real.arcsin (3 / 4) := Real.arcsin_pos.mpr (by norm_num)
  have hasin_lt : Real.arcsin (3 / 4) < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr (by norm_num)
  have hasin_gt : Real.pi / 6 < Real.arcsin (3 / 4) := by
    have h6 : Real.arcsin (1 / 2) = Real.pi / 6 := by
      rw [← Real.sin_pi_div_six, Real.arcsin_sin] <;> linarith [Real.pi_pos]
    exact h6 ▸ Real.strictMonoOn_arcsin ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num)
  have h1 : 1 < Real.pi / (2 * Real.arcsin (3 / 4)) :=
    (one_lt_div (by positivity : 0 < 2 * Real.arcsin (3 / 4))).mpr (by linarith)
  have h2 : Real.pi / (2 * Real.arcsin (3 / 4)) < 3 :=
    (div_lt_iff₀ (by positivity : 0 < 2 * Real.arcsin (3 / 4))).mpr (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- On $K_2$ ($\lambda_2 = 2$) at stepsize $\delta = 3 / 4$, `paperDbar (3 / 4) 2 = 1`. -/
theorem completeGraph_two_paperDbar_three_quarters : paperDbar (3 / 4) 2 = 1 := by
  obtain ⟨h0, h1⟩ := completeGraph_two_paperDhat_three_quarters
  rw [paperDbar_eq_iff]; refine ⟨by exact_mod_cast h1, fun d hd ↦ ?_⟩
  by_contra hd0; obtain rfl : d = 0 := by omega
  linarith

/-- **Sub-case 1a ($\delta = 3 / 4$ on $K_2$)**: `A := (completeGraph (Fin 2)).adjMatrix ℝ`
satisfies `IsUndirectedConnectedGraph A`, $\lambda_2 = \lambda_N = 2$,
$\delta = 3 / 4 \in (0, 2 / \lambda_N)$, `paperDhat δ 2 ∈ (0, 1)`, and `paperDbar δ 2 = 1`, yet at
$d = 1$ every root of `kuruklisPoly (δ * 2) 1 = X^2 - X + 3 / 2` has modulus $\sqrt{3 / 2} > 1$
and neither `-A.outLaplacian` nor the disagreement scalar mode is delay-asymptotically stable. -/
theorem counterexample_admissible_delay_one_unstable :
    (let A := (SimpleGraph.completeGraph (Fin 2)).adjMatrix ℝ
    let δ : ℝ := 3 / 4
    IsUndirectedConnectedGraph A ∧ lapLambdaTwo A = 2 ∧ lapLambdaMax A = 2 ∧
    (0 < δ ∧ δ < 2 / lapLambdaMax A) ∧
    (0 < paperDhat δ (lapLambdaTwo A) ∧ paperDhat δ (lapLambdaTwo A) < 1) ∧
    paperDbar δ (lapLambdaTwo A) = 1 ∧
    kuruklisPoly (δ * lapLambdaTwo A) 1 =
      Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (3 / 2 : ℂ) ∧
    ((∀ s : ℂ, (kuruklisPoly (δ * lapLambdaTwo A) 1).IsRoot s →
        ‖s‖ = Real.sqrt (3 / 2)) ∧ 1 < Real.sqrt (3 / 2)) ∧
    ¬ IsDelayAsympStable (-A.outLaplacian) (3 / 4) 1 ∧
    ¬ IsDelayAsympStable (Matrix.of fun (_ _ : Fin 1) ↦ -lapLambdaTwo A) (3 / 4) 1) := by
  intro A δ
  have hl2 : lapLambdaTwo A = 2 := completeGraph_two_adjMatrix_lapLambdaTwo
  have hlm : lapLambdaMax A = 2 := completeGraph_two_adjMatrix_lapLambdaMax
  have hc : δ * lapLambdaTwo A = 3 / 2 := by rw [hl2]; norm_num [δ]
  have hpoly : kuruklisPoly (3 / 2) 1 =
      Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (3 / 2 : ℂ) := by
    rw [kuruklisPoly_def]; norm_num
  have hroots_norm : ∀ s : ℂ, (kuruklisPoly (3 / 2) 1).IsRoot s →
      ‖s‖ = Real.sqrt (3 / 2) := fun s hs ↦ by
    rw [isRoot_kuruklisPoly_iff, pow_one] at hs
    have hre_eq : s.re ^ 2 - s.im ^ 2 - s.re + 3 / 2 = 0 := by
      have hr := congrArg Complex.re hs
      simp only [show (1 + 1 : ℕ) = 2 by rfl, sq, Complex.add_re, Complex.sub_re, Complex.mul_re,
        Complex.ofReal_re, Complex.zero_re] at hr; norm_num at hr; linarith
    have him_eq : (2 * s.re - 1) * s.im = 0 := by
      have hi := congrArg Complex.im hs
      simp only [show (1 + 1 : ℕ) = 2 by rfl, sq, Complex.add_im, Complex.sub_im, Complex.mul_im,
        Complex.ofReal_im, Complex.zero_im] at hi; linarith
    rcases mul_eq_zero.mp him_eq with hre1 | him0
    · rw [← pow_left_inj₀ (norm_nonneg s) (Real.sqrt_nonneg _) two_ne_zero,
        Real.sq_sqrt (by norm_num), Complex.sq_norm, Complex.normSq_apply]; nlinarith
    · exfalso; nlinarith [sq_nonneg (s.re - 1 / 2)]
  have hsqrt_gt : 1 < Real.sqrt (3 / 2) := by rw [Real.lt_sqrt zero_le_one]; norm_num
  obtain ⟨s₀, hs₀, _⟩ := exists_root_norm_eq_kuruklisMaxRootMod (3 / 2) 1
  have hinstab := not_isDelayAsympStable_completeGraph_two_of_root (δ := 3 / 4) (d := 1)
    (by rw [show (3 / 4 : ℝ) * 2 = 3 / 2 by norm_num]; exact hs₀)
    ((hroots_norm s₀ hs₀).symm ▸ hsqrt_gt.le)
  exact ⟨completeGraph_two_adjMatrix_isUndirectedConnectedGraph, hl2, hlm,
    ⟨by norm_num [δ], by rw [hlm]; norm_num [δ]⟩,
    hl2 ▸ completeGraph_two_paperDhat_three_quarters,
    hl2 ▸ completeGraph_two_paperDbar_three_quarters, hc ▸ hpoly,
    ⟨hc ▸ hroots_norm, hsqrt_gt⟩, hinstab.1, hinstab.2⟩

/-- On $K_2$ ($\lambda_2 = 2$) at stepsize $\delta = 1 / 4$, `paperDhat (1 / 4) 2` lies strictly in
`(2, 3)`. -/
theorem completeGraph_two_paperDhat_one_quarter :
    2 < paperDhat (1 / 4) 2 ∧ paperDhat (1 / 4) 2 < 3 := by
  rw [paperDhat_def, show (1 / 4 : ℝ) * 2 / 2 = 1 / 4 by norm_num]
  have hasin_pos : 0 < Real.arcsin (1 / 4) := Real.arcsin_pos.mpr (by norm_num)
  have hasin_lt : Real.arcsin (1 / 4) < Real.pi / 10 := by
    have h10 : Real.arcsin (Real.sin (Real.pi / 10)) = Real.pi / 10 := by
      apply Real.arcsin_sin <;> linarith [Real.pi_pos]
    exact h10 ▸ Real.strictMonoOn_arcsin ⟨by norm_num, by norm_num⟩
      ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩ quarter_lt_sin_pi_div_ten
  have hasin_gt : Real.pi / 14 < Real.arcsin (1 / 4) := by
    have h14 : Real.arcsin (Real.sin (Real.pi / 14)) = Real.pi / 14 := by
      apply Real.arcsin_sin <;> linarith [Real.pi_pos]
    exact h14 ▸ Real.strictMonoOn_arcsin ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
      ⟨by norm_num, by norm_num⟩ (sin_pi_div_fourteen_lt.trans (by norm_num))
  have hd_pos : 0 < 2 * Real.arcsin (1 / 4) := by positivity
  have h1 : 5 < Real.pi / (2 * Real.arcsin (1 / 4)) := (lt_div_iff₀ hd_pos).mpr (by linarith)
  have h2 : Real.pi / (2 * Real.arcsin (1 / 4)) < 7 := (div_lt_iff₀ hd_pos).mpr (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- On $K_2$ ($\lambda_2 = 2$) at stepsize $\delta = 1 / 4$, `paperDbar (1 / 4) 2 = 3`. -/
theorem completeGraph_two_paperDbar_one_quarter : paperDbar (1 / 4) 2 = 3 := by
  obtain ⟨h2, h3⟩ := completeGraph_two_paperDhat_one_quarter
  rw [paperDbar_eq_iff]; refine ⟨by exact_mod_cast h3, fun d hd ↦ ?_⟩
  by_contra hlt; linarith [show (d : ℝ) ≤ 2 by exact_mod_cast (show d ≤ 2 by omega)]

private lemma one_lt_kuruklisMaxRootMod_half_three :
    1 < kuruklisMaxRootMod (1 / 2) 3 := by
  have hsin : 2 * Real.sin (Real.pi / (4 * (3 : ℕ) + 2)) < 9 / 20 := by
    rw [show (4 * (3 : ℕ) + 2 : ℝ) = 14 by norm_num]; linarith [sin_pi_div_fourteen_lt]
  have hge1 : 1 ≤ kuruklisMaxRootMod (9 / 20) 3 := by
    by_contra hlt; push Not at hlt
    have hiff := kuruklisMaxRootMod_lt_iff.trans
      (kuruklis_roots_norm_lt_one_iff (by decide : 1 ≤ 3)
        (by norm_num : (0 : ℝ) < 9 / 20))
    linarith [hiff.mp hlt]
  have hcrit : kuruklisCrit 3 ≤ 9 / 20 := by
    rw [kuruklisCrit_three]; norm_num
  exact hge1.trans_lt (kuruklisMaxRootMod_strictMonoOn (by decide : 1 ≤ 3)
    hcrit (hcrit.trans (by norm_num)) (by norm_num : (9 / 20 : ℝ) < 1 / 2))

/-- **Sub-case 1b ($\delta = 1 / 4$ on $K_2$)**: `A := (completeGraph (Fin 2)).adjMatrix ℝ`
satisfies $\delta = 1 / 4 \in (0, 1 / \lambda_N) \subset (0, 2 / \lambda_N)$,
`paperDhat δ 2 ∈ (2, 3)`, and `paperDbar δ 2 = 3`, with the disagreement mode stable for $d = 1, 2$
yet satisfying $2 \sin(\pi / 14) < 1 / 2 = \delta \lambda_2$ at $d = 3$, so `kuruklisPoly (1 / 2) 3`
has a root strictly outside the unit disk and delay stability fails at $d = 3$. -/
theorem counterexample_admissible_delay_three_unstable :
    (let A := (SimpleGraph.completeGraph (Fin 2)).adjMatrix ℝ
    let δ : ℝ := 1 / 4
    IsUndirectedConnectedGraph A ∧ lapLambdaTwo A = 2 ∧ lapLambdaMax A = 2 ∧
    (0 < δ ∧ δ < 1 / lapLambdaMax A ∧ δ < 2 / lapLambdaMax A) ∧
    (2 < paperDhat δ (lapLambdaTwo A) ∧ paperDhat δ (lapLambdaTwo A) < 3) ∧
    paperDbar δ (lapLambdaTwo A) = 3 ∧
    IsDelayAsympStable (Matrix.of fun (_ _ : Fin 1) ↦ -lapLambdaTwo A) (1 / 4) 1 ∧
    IsDelayAsympStable (Matrix.of fun (_ _ : Fin 1) ↦ -lapLambdaTwo A) (1 / 4) 2 ∧
    2 * Real.sin (Real.pi / 14) < δ * lapLambdaTwo A ∧
    (∃ s : ℂ, (kuruklisPoly (1 / 2) 3).IsRoot s ∧ 1 < ‖s‖) ∧
    ¬ IsDelayAsympStable (-A.outLaplacian) (1 / 4) 3 ∧
    ¬ IsDelayAsympStable (Matrix.of fun (_ _ : Fin 1) ↦ -lapLambdaTwo A) (1 / 4) 3) := by
  intro A δ
  have hl2 : lapLambdaTwo A = 2 := completeGraph_two_adjMatrix_lapLambdaTwo
  have hlm : lapLambdaMax A = 2 := completeGraph_two_adjMatrix_lapLambdaMax
  have hc : δ * lapLambdaTwo A = 1 / 2 := by rw [hl2]; norm_num [δ]
  obtain ⟨s₃, hs₃, hns₃⟩ := exists_root_norm_eq_kuruklisMaxRootMod (1 / 2) 3
  have hs₃_gt : 1 < ‖s₃‖ := hns₃.symm ▸ one_lt_kuruklisMaxRootMod_half_three
  have hinstab := not_isDelayAsympStable_completeGraph_two_of_root (δ := 1 / 4) (d := 3)
    (by rw [show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num]; exact hs₃) hs₃_gt.le
  refine ⟨completeGraph_two_adjMatrix_isUndirectedConnectedGraph, hl2, hlm,
    ⟨by norm_num [δ], by rw [hlm]; norm_num [δ], by rw [hlm]; norm_num [δ]⟩,
    hl2 ▸ completeGraph_two_paperDhat_one_quarter,
    hl2 ▸ completeGraph_two_paperDbar_one_quarter, ?_, ?_,
    by rw [hc]; linarith [sin_pi_div_fourteen_lt], ⟨s₃, hs₃, hs₃_gt⟩, hinstab.1, hinstab.2⟩
  · rw [isDelayAsympStable_iff_roots_norm_lt_one, delayCharPoly_fin_one_neg_eq_kuruklisPoly,
      hl2, show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num,
      kuruklis_roots_norm_lt_one_iff le_rfl (by norm_num)]
    rw [show (4 * (1 : ℕ) + 2 : ℝ) = 6 by norm_num, Real.sin_pi_div_six]; norm_num
  · rw [isDelayAsympStable_iff_roots_norm_lt_one, delayCharPoly_fin_one_neg_eq_kuruklisPoly,
      hl2, show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num,
      kuruklis_roots_norm_lt_one_iff (by decide) (by norm_num)]
    rw [show (4 * (2 : ℕ) + 2 : ℝ) = 10 by norm_num]; linarith [quarter_lt_sin_pi_div_ten]

/-! ### 2. Convergence-Factor Delay Bound and Supercritical Delay Monotonicity -/

/-- **Sub-case 2a (inverted angle equation on $K_2$ with $\delta = 1 / 5$, $d = 1$)**: for
$c = \delta \lambda_2 = 2 / 5$ ($|1 - c| = 3 / 5$), $\phi = \arccos(3 / 10) \in [0, \pi / 2]$
solves $\sin(1 \cdot \phi) / \sin(2 \phi) = 1 / |1 - c|$ and satisfies both literal inequalities
of the printed delay bound at $d = 1$, yet $|1 - c| = 3 / 5 < \sqrt{2 / 5} =
\mathrm{kuruklisMaxRootMod}(2 / 5, 1)$. -/
theorem counterexample_delay_rate_inverted_angle :
    let A := (SimpleGraph.completeGraph (Fin 2)).adjMatrix ℝ
    let δ : ℝ := 1 / 5; let c : ℝ := δ * lapLambdaTwo A; let φ : ℝ := Real.arccos (3 / 10)
    IsUndirectedConnectedGraph A ∧ lapLambdaTwo A = 2 ∧ lapLambdaMax A = 2 ∧
    (0 < δ ∧ δ < 1 / lapLambdaMax A ∧ δ < 2 / lapLambdaMax A) ∧ c = 2 / 5 ∧ |1 - c| = 3 / 5 ∧
    φ ∈ Set.Icc 0 (Real.pi / 2) ∧ Real.sin (1 * φ) / Real.sin (2 * φ) = 1 / |1 - c| ∧
    (1 : ℝ) < |1 - c| / (1 - |1 - c|) ∧
    (1 : ℝ) < Real.log (c / Real.sqrt ((1 - c) ^ 2 + 1 - 2 * |1 - c| * Real.cos φ)) /
        Real.log |1 - c| ∧
    kuruklisMaxRootMod c 1 = Real.sqrt (2 / 5) ∧
    |1 - c| < kuruklisMaxRootMod c 1 := by
  intro A δ c φ
  have hl2 : lapLambdaTwo A = 2 := completeGraph_two_adjMatrix_lapLambdaTwo
  have hlm : lapLambdaMax A = 2 := completeGraph_two_adjMatrix_lapLambdaMax
  have hc : c = 2 / 5 := by dsimp [c, δ]; rw [hl2]; norm_num
  have habs : |1 - c| = 3 / 5 := by rw [hc]; norm_num
  have hcos : Real.cos φ = 3 / 10 := Real.cos_arccos (by norm_num) (by norm_num)
  have hsin_pos : 0 < Real.sin φ := by rw [Real.sin_arccos]; exact Real.sqrt_pos.mpr (by norm_num)
  have hsolve : Real.sin (1 * φ) / Real.sin (2 * φ) = 1 / |1 - c| := by
    rw [one_mul, Real.sin_two_mul, hcos, habs]; field_simp [hsin_pos.ne']; ring
  have hrad : Real.sqrt ((1 - c) ^ 2 + 1 - 2 * |1 - c| * Real.cos φ) = 1 := by
    rw [habs, hc, hcos]; norm_num
  have hlog_ineq : (1 : ℝ) <
      Real.log (c / Real.sqrt ((1 - c) ^ 2 + 1 - 2 * |1 - c| * Real.cos φ)) /
        Real.log |1 - c| := by
    rw [hrad, habs, hc, div_one,
      lt_div_iff_of_neg (Real.log_neg (by norm_num) (by norm_num)), one_mul]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hk1 : kuruklisMaxRootMod c 1 = Real.sqrt (2 / 5) := by
    rw [hc, kuruklisMaxRootMod_one_eq]; norm_num
  have hgt : |1 - c| < kuruklisMaxRootMod c 1 := by
    rw [habs, hk1, Real.lt_sqrt (by norm_num)]; norm_num
  exact ⟨completeGraph_two_adjMatrix_isUndirectedConnectedGraph, hl2, hlm,
    ⟨by norm_num [δ], by rw [hlm]; norm_num [δ], by rw [hlm]; norm_num [δ]⟩,
    hc, habs, ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr (by norm_num)⟩,
    hsolve, by rw [habs]; norm_num, hlog_ineq, hk1, hgt⟩

/-- **Sub-case 2b (supercritical non-monotonicity in delay on $K_2$ with $\delta = 1 / 4$)**: for
$c = \delta \lambda_2 = 1 / 2$, `kuruklisCrit d < c` holds for $d = 1, 2, 3$, yet
`kuruklisMaxRootMod (1 / 2) 1 < kuruklisMaxRootMod (1 / 2) 2 < 1 < kuruklisMaxRootMod (1 / 2) 3`. -/
theorem counterexample_delay_rate_not_decreasing :
    let A := (SimpleGraph.completeGraph (Fin 2)).adjMatrix ℝ
    let δ : ℝ := 1 / 4; let c : ℝ := δ * lapLambdaTwo A
    IsUndirectedConnectedGraph A ∧ lapLambdaTwo A = 2 ∧ lapLambdaMax A = 2 ∧
    (0 < δ ∧ δ < 1 / lapLambdaMax A ∧ c = 1 / 2) ∧
    kuruklisCrit 1 < 1 / 2 ∧ kuruklisCrit 2 < 1 / 2 ∧
    kuruklisCrit 3 < 1 / 2 ∧
    kuruklisMaxRootMod (1 / 2) 1 < kuruklisMaxRootMod (1 / 2) 2 ∧
    kuruklisMaxRootMod (1 / 2) 2 < 1 ∧ 1 < kuruklisMaxRootMod (1 / 2) 3 ∧
    kuruklisMaxRootMod (1 / 2) 2 < kuruklisMaxRootMod (1 / 2) 3 := by
  intro A δ c
  have hl2 : lapLambdaTwo A = 2 := completeGraph_two_adjMatrix_lapLambdaTwo
  have hlm : lapLambdaMax A = 2 := completeGraph_two_adjMatrix_lapLambdaMax
  have h12 : kuruklisMaxRootMod (1 / 2) 1 <
      kuruklisMaxRootMod (1 / 2) 2 := by
    have hk1 : kuruklisMaxRootMod (1 / 2) 1 = Real.sqrt (1 / 2) := by
      rw [kuruklisMaxRootMod_one_eq]; norm_num
    let f : ℝ → ℝ := fun x ↦ x ^ 3 - x ^ 2 + 1 / 2
    obtain ⟨r, ⟨hr_lo, hr_hi⟩, hr_eq⟩ := intermediate_value_Icc
      (by norm_num : (-3 / 4 : ℝ) ≤ -1 / 2) (by fun_prop : ContinuousOn f _)
      (show (0 : ℝ) ∈ Set.Icc (f (-3 / 4)) (f (-1 / 2)) from
        ⟨by dsimp [f]; norm_num, by dsimp [f]; norm_num⟩)
    dsimp only [f] at hr_eq
    set v : ℝ := Real.sqrt ((1 - r) * (-1 - 3 * r))
    have hv_sq : v ^ 2 = (1 - r) * (-1 - 3 * r) := Real.sq_sqrt (by nlinarith)
    let z : ℂ := ((1 - r : ℝ) + (v : ℝ) * Complex.I) / 2
    have hz_quad : z ^ 2 + ((r - 1 : ℝ) : ℂ) * z + ((r * (r - 1) : ℝ) : ℂ) = 0 := by
      dsimp [z]
      have hvC : (v : ℂ) ^ 2 = ((1 - r : ℝ) : ℂ) * ((-1 - 3 * r : ℝ) : ℂ) := by exact_mod_cast hv_sq
      push_cast at hvC ⊢
      calc (((1 - (r : ℂ)) + (v : ℂ) * Complex.I) / 2) ^ 2 +
            ((r : ℂ) - 1) * (((1 - (r : ℂ)) + (v : ℂ) * Complex.I) / 2) + (r : ℂ) * ((r : ℂ) - 1)
          = (-(1 - (r : ℂ)) ^ 2 + 4 * (r : ℂ) * ((r : ℂ) - 1) +
              (v : ℂ) ^ 2 * Complex.I ^ 2) / 4 := by ring
        _ = 0 := by rw [Complex.I_sq, hvC]; ring
    have hz_root : (kuruklisPoly (1 / 2) 2).IsRoot z := by
      rw [isRoot_kuruklisPoly_iff, show (2 + 1 : ℕ) = 3 by rfl]
      have hrC : (r : ℂ) ^ 3 - (r : ℂ) ^ 2 + ((1 / 2 : ℝ) : ℂ) = 0 := by exact_mod_cast hr_eq
      push_cast at hz_quad hrC ⊢; linear_combination (z - (r : ℂ)) * hz_quad + hrC
    have hnsq : ‖z‖ ^ 2 = r * (r - 1) := by
      rw [Complex.sq_norm, Complex.normSq_apply]; dsimp [z]
      simp only [Complex.div_re, Complex.div_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.re_ofNat, Complex.im_ofNat, Complex.normSq_ofNat]; nlinarith [hv_sq]
    have hnorm_gt : Real.sqrt (1 / 2) < ‖z‖ := by
      rw [Real.sqrt_lt' (norm_pos_iff.mpr fun h0 ↦ by rw [h0, norm_zero] at hnsq; nlinarith)]
      nlinarith [hr_eq, hr_lo, hr_hi]
    exact hk1 ▸ hnorm_gt.trans_le (norm_le_kuruklisMaxRootMod hz_root)
  have h2_lt_1 : kuruklisMaxRootMod (1 / 2) 2 < 1 := by
    rw [kuruklisMaxRootMod_lt_iff,
      kuruklis_roots_norm_lt_one_iff (by decide) (by norm_num),
      show (4 * (2 : ℕ) + 2 : ℝ) = 10 by norm_num]; linarith [quarter_lt_sin_pi_div_ten]
  have h1_lt_3 := one_lt_kuruklisMaxRootMod_half_three
  exact ⟨completeGraph_two_adjMatrix_isUndirectedConnectedGraph, hl2, hlm,
    ⟨by norm_num [δ], by rw [hlm]; norm_num [δ], by dsimp [c, δ]; rw [hl2]; norm_num⟩,
    by rw [kuruklisCrit_one]; norm_num, by rw [kuruklisCrit_two]; norm_num,
    by rw [kuruklisCrit_three]; norm_num, h12, h2_lt_1, h1_lt_3, h2_lt_1.trans h1_lt_3⟩

/-! ### 3. Literal Triple Momentum Consensus Algorithm and Divergence Counterexamples -/

section TripleMomentumDefs

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]

/-- Literal Triple Momentum parameter `1 - √(lapLambdaMax A / lapLambdaTwo A)` using the
eigenvalue ratio printed in the source paper. -/
noncomputable def paperTmRho (A : Matrix V V ℝ) : ℝ :=
  1 - Real.sqrt (lapLambdaMax A / lapLambdaTwo A)
lemma paperTmRho_def (A : Matrix V V ℝ) :
    paperTmRho A = 1 - Real.sqrt (lapLambdaMax A / lapLambdaTwo A) := by rw [paperTmRho]

/-- Literal Triple Momentum stepsize `(1 + paperTmRho A) / lapLambdaMax A`. -/
noncomputable def paperTmAlpha (A : Matrix V V ℝ) : ℝ := (1 + paperTmRho A) / lapLambdaMax A
lemma paperTmAlpha_def (A : Matrix V V ℝ) :
    paperTmAlpha A = (1 + paperTmRho A) / lapLambdaMax A := by rw [paperTmAlpha]

/-- Literal Triple Momentum momentum parameter `paperTmRho A ^ 2 / (2 - paperTmRho A)`. -/
noncomputable def paperTmBeta (A : Matrix V V ℝ) : ℝ := paperTmRho A ^ 2 / (2 - paperTmRho A)
lemma paperTmBeta_def (A : Matrix V V ℝ) :
    paperTmBeta A = paperTmRho A ^ 2 / (2 - paperTmRho A) := by rw [paperTmBeta]

/-- Literal Triple Momentum extrapolation parameter
`paperTmRho A ^ 2 / ((1 + paperTmRho A) * (2 - paperTmRho A))`. -/
noncomputable def paperTmGamma (A : Matrix V V ℝ) : ℝ :=
  paperTmRho A ^ 2 / ((1 + paperTmRho A) * (2 - paperTmRho A))
lemma paperTmGamma_def (A : Matrix V V ℝ) :
    paperTmGamma A = paperTmRho A ^ 2 / ((1 + paperTmRho A) * (2 - paperTmRho A)) := by
  rw [paperTmGamma]

/-- Literal Triple Momentum output parameter `paperTmRho A ^ 2 / (1 - paperTmRho A ^ 2)`. -/
noncomputable def paperTmDelta (A : Matrix V V ℝ) : ℝ := paperTmRho A ^ 2 / (1 - paperTmRho A ^ 2)
lemma paperTmDelta_def (A : Matrix V V ℝ) :
    paperTmDelta A = paperTmRho A ^ 2 / (1 - paperTmRho A ^ 2) := by rw [paperTmDelta]

/-- Auxiliary state sequence `ξ(k)` of the literal Triple Momentum consensus algorithm initialized
at `ξ(0) = ξ(1) = r`. -/
noncomputable def paperTmXi (A : Matrix V V ℝ) (r : V → ℝ) : ℕ → V → ℝ
  | 0 => r
  | 1 => r
  | k + 2 =>
      (1 + paperTmBeta A) • paperTmXi A r (k + 1) - paperTmBeta A • paperTmXi A r k -
        paperTmAlpha A • (A.outLaplacian *ᵥ
          ((1 + paperTmGamma A) • paperTmXi A r (k + 1) - paperTmGamma A • paperTmXi A r k))

/-- Extrapolated state sequence `y(k)` of the literal Triple Momentum consensus algorithm. -/
noncomputable def paperTmY (A : Matrix V V ℝ) (r : V → ℝ) : ℕ → V → ℝ
  | 0 => r
  | k + 1 => (1 + paperTmGamma A) • paperTmXi A r (k + 1) - paperTmGamma A • paperTmXi A r k

/-- Output consensus estimate sequence `x(k)` of the literal Triple Momentum consensus algorithm. -/
noncomputable def paperTmX (A : Matrix V V ℝ) (r : V → ℝ) : ℕ → V → ℝ
  | 0 => r
  | k + 1 => (1 + paperTmDelta A) • paperTmXi A r (k + 1) - paperTmDelta A • paperTmXi A r k

@[simp] theorem paperTmXi_zero (A : Matrix V V ℝ) (r : V → ℝ) : paperTmXi A r 0 = r := by
  simp [paperTmXi]
@[simp] theorem paperTmXi_one (A : Matrix V V ℝ) (r : V → ℝ) : paperTmXi A r 1 = r := by
  simp [paperTmXi]
@[simp] theorem paperTmY_zero (A : Matrix V V ℝ) (r : V → ℝ) : paperTmY A r 0 = r := by
  simp [paperTmY]
@[simp] theorem paperTmY_succ (A : Matrix V V ℝ) (r : V → ℝ) (k : ℕ) :
    paperTmY A r (k + 1) =
      (1 + paperTmGamma A) • paperTmXi A r (k + 1) - paperTmGamma A • paperTmXi A r k := by
  simp [paperTmY]
@[simp] theorem paperTmX_zero (A : Matrix V V ℝ) (r : V → ℝ) : paperTmX A r 0 = r := by
  simp [paperTmX]
@[simp] theorem paperTmX_succ (A : Matrix V V ℝ) (r : V → ℝ) (k : ℕ) :
    paperTmX A r (k + 1) =
      (1 + paperTmDelta A) • paperTmXi A r (k + 1) - paperTmDelta A • paperTmXi A r k := by
  simp [paperTmX]
@[simp] theorem paperTmXi_add_two (A : Matrix V V ℝ) (r : V → ℝ) (k : ℕ) :
    paperTmXi A r (k + 2) =
      (1 + paperTmBeta A) • paperTmXi A r (k + 1) - paperTmBeta A • paperTmXi A r k -
        paperTmAlpha A • (A.outLaplacian *ᵥ paperTmY A r (k + 1)) := by
  simp [paperTmXi, paperTmY]

/-- Positive benchmark on $K_2$ ($\lambda_2 = \lambda_N = 2$, so `paperTmRho = 0`): for every
initial vector `r : Fin 2 → ℝ` and `k : ℕ`, `paperTmX` equals the consensus average at step
`k + 2`. -/
theorem completeGraph_two_paperTmX_eq_avg (r : Fin 2 → ℝ) (k : ℕ) :
    let A := (SimpleGraph.completeGraph (Fin 2)).adjMatrix ℝ
    paperTmX A r (k + 2) = fun _ ↦ (r 0 + r 1) / 2 := by
  intro A
  have hrho : paperTmRho A = 0 := by
    rw [paperTmRho_def, completeGraph_two_adjMatrix_lapLambdaTwo,
      completeGraph_two_adjMatrix_lapLambdaMax]; norm_num
  have halpha : paperTmAlpha A = 1 / 2 := by
    rw [paperTmAlpha_def, hrho, completeGraph_two_adjMatrix_lapLambdaMax]; norm_num
  have hbeta : paperTmBeta A = 0 := by rw [paperTmBeta_def, hrho]; norm_num
  have hgamma : paperTmGamma A = 0 := by rw [paperTmGamma_def, hrho]; norm_num
  have hdelta : paperTmDelta A = 0 := by rw [paperTmDelta_def, hrho]; norm_num
  let avg : Fin 2 → ℝ := fun _ ↦ (r 0 + r 1) / 2
  have hstep : ∀ m : ℕ, paperTmXi A r (m + 2) =
      paperTmXi A r (m + 1) - (1 / 2 : ℝ) • (A.outLaplacian *ᵥ paperTmXi A r (m + 1)) := fun m ↦ by
    rw [paperTmXi_add_two, paperTmY_succ, halpha, hbeta, hgamma]; simp
  have havg_step : r - (1 / 2 : ℝ) • (A.outLaplacian *ᵥ r) = avg := by
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    ext i; fin_cases i <;>
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Fin.sum_univ_two,
        outLaplacian_apply, outWeight_def, A, SimpleGraph.adjMatrix_apply,
        SimpleGraph.completeGraph_eq_top, SimpleGraph.top_adj, ne_eq, not_true_eq_false,
        not_false_eq_true, ↓reduceIte, h01, h10, avg, Fin.zero_eta, Fin.mk_one] <;> ring
  have hxi : ∀ m : ℕ, paperTmXi A r (m + 2) = avg := fun m ↦ by
    induction m with
    | zero => rw [hstep 0, paperTmXi_one, havg_step]
    | succ m ih =>
      rw [hstep (m + 1), ih, outLaplacian_mulVec_const A ((r 0 + r 1) / 2), smul_zero, sub_zero]
  rw [paperTmX_succ, hdelta, hxi k, add_zero, one_smul, zero_smul, sub_zero]

/-- Exact geometric evolution of `paperTmX` along any eigenvector `v` of `A.outLaplacian`
associated with `lapLambdaMax A` when all denominators are nonzero. -/
theorem paperTmX_top_eigenmode_add_two {A : Matrix V V ℝ} {v : V → ℝ}
    (hv : A.outLaplacian *ᵥ v = lapLambdaMax A • v) (hlm : lapLambdaMax A ≠ 0)
    (hrho1 : 1 + paperTmRho A ≠ 0) (hrho2 : 2 - paperTmRho A ≠ 0)
    (hrho_sq : 1 - paperTmRho A ^ 2 ≠ 0) (k : ℕ) :
    paperTmX A v (k + 2) = ((-paperTmRho A) ^ (k + 1) / (1 - paperTmRho A)) • v := by
  set ρ := paperTmRho A
  have hpair : ∀ m : ℕ, paperTmXi A v m = (if m = 0 then 1 else (-ρ) ^ (m - 1)) • v ∧
      paperTmXi A v (m + 1) = ((-ρ) ^ m) • v := fun m ↦ by
    induction m with
    | zero => exact ⟨by simp, by simp⟩
    | succ m ih =>
      refine ⟨by simpa using ih.2, ?_⟩
      rw [paperTmXi_add_two, paperTmY_succ, ih.2, ih.1]
      have hy : (1 + paperTmGamma A) • ((-ρ) ^ m • v) -
          paperTmGamma A • ((if m = 0 then 1 else (-ρ) ^ (m - 1)) • v) =
          ((1 + paperTmGamma A) * (-ρ) ^ m -
            paperTmGamma A * (if m = 0 then 1 else (-ρ) ^ (m - 1))) • v := by
        rw [smul_smul, smul_smul, ← sub_smul]
      rw [hy, mulVec_smul, hv, smul_smul, smul_smul, smul_smul, smul_smul, ← sub_smul, ← sub_smul]
      congr 1; rw [paperTmAlpha_def, paperTmBeta_def, paperTmGamma_def]
      have hcal : (1 + ρ ^ 2 / (2 - ρ)) * (-ρ) ^ m -
          ρ ^ 2 / (2 - ρ) * (if m = 0 then 1 else (-ρ) ^ (m - 1)) -
          (1 + ρ) / lapLambdaMax A * ((1 + ρ ^ 2 / ((1 + ρ) * (2 - ρ))) * (-ρ) ^ m -
            ρ ^ 2 / ((1 + ρ) * (2 - ρ)) * (if m = 0 then 1 else (-ρ) ^ (m - 1))) *
            lapLambdaMax A = (-ρ) ^ (m + 1) := by
        rw [pow_succ']; field_simp [hlm, hrho1, hrho2]; ring
      exact hcal
  rw [paperTmX_succ, (hpair (k + 1)).2, (hpair k).2, smul_smul, smul_smul, ← sub_smul]; congr 1
  have h1m : 1 - ρ ≠ 0 := fun h0 ↦ hrho_sq (by
    rw [show 1 - ρ ^ 2 = (1 - ρ) * (1 + ρ) by ring, h0, zero_mul])
  rw [paperTmDelta_def]
  change (1 + ρ ^ 2 / (1 - ρ ^ 2)) * (-ρ) ^ (k + 1) - ρ ^ 2 / (1 - ρ ^ 2) * (-ρ) ^ k =
    (-ρ) ^ (k + 1) / (1 - ρ)
  rw [show 1 - ρ ^ 2 = (1 - ρ) * (1 + ρ) by ring, pow_succ']; field_simp [h1m, hrho1]; ring

end TripleMomentumDefs

/-! ### 4. Orthogonal-Eigenvector Helper and Weighted / Simple-Graph Counterexamples -/

private lemma ascOutLapEigenvalues_eq_of_orthogonal_eigenvectors {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hSymm : A.IsSymm) (u : Fin n → Fin n → ℝ) (lam : Fin n → ℝ)
    (hlam : Monotone lam) (hne : ∀ i, u i ≠ 0) (horth : Pairwise fun i j ↦ u i ⬝ᵥ u j = 0)
    (heig : ∀ i, A.outLaplacian *ᵥ u i = lam i • u i) :
    ∀ i : Fin (Fintype.card (Fin n)),
      ascOutLapEigenvalues A i = lam (finCongr (Fintype.card_fin n) i) := by
  let uLp : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ WithLp.toLp 2 (u i)
  have hu_pos : ∀ i, 0 < ‖uLp i‖ := fun i ↦ norm_pos_iff.mpr fun h0 ↦
    hne i (by ext k; exact congrFun (congrArg WithLp.ofLp h0) k)
  let bVec : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ (‖uLp i‖)⁻¹ • uLp i
  have hb_orth : Orthonormal ℝ bVec := by
    rw [orthonormal_iff_ite]; intro i j
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, bVec, inner_smul_left, inner_smul_right, starRingEnd_apply,
        star_trivial, real_inner_self_eq_norm_sq]; field_simp [(hu_pos i).ne']
    · simp only [hij, ↓reduceIte, bVec, inner_smul_left, inner_smul_right, starRingEnd_apply,
        star_trivial, EuclideanSpace.inner_eq_star_dotProduct]
      have horth' : (uLp j).ofLp ⬝ᵥ (uLp i).ofLp = 0 := horth (Ne.symm hij)
      rw [horth', mul_zero, mul_zero]
  let eCard : Fin (Fintype.card (Fin n)) ≃ Fin n := finCongr (Fintype.card_fin n)
  let B : OrthonormalBasis (Fin (Fintype.card (Fin n))) ℝ (EuclideanSpace ℝ (Fin n)) :=
    (OrthonormalBasis.mk hb_orth
      (hb_orth.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge).reindex eCard.symm
  let revPerm : Fin (Fintype.card (Fin n)) ≃ Fin (Fintype.card (Fin n)) :=
    ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  let eFin := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let B' := (B.reindex revPerm).reindex eFin
  let μ : Fin (Fintype.card (Fin n)) → ℝ := fun k ↦ lam (eCard k.rev)
  have hμ_anti : Antitone μ := fun i j hij ↦ hlam (by simpa [eCard] using Fin.rev_le_rev.mpr hij)
  have hBeig : ∀ k : Fin (Fintype.card (Fin n)),
      A.symOutLaplacian *ᵥ ⇑(B.reindex revPerm k) = μ k • ⇑(B.reindex revPerm k) := fun k ↦ by
    rw [symOutLaplacian_eq_of_isSymm hSymm]
    have hB_apply : ⇑(B.reindex revPerm k) = bVec (eCard k.rev) := by
      simp [B, revPerm, OrthonormalBasis.coe_mk]
    rw [hB_apply]
    change A.outLaplacian *ᵥ ((‖uLp (eCard k.rev)‖)⁻¹ • u (eCard k.rev)) =
      μ k • ((‖uLp (eCard k.rev)‖)⁻¹ • u (eCard k.rev))
    rw [mulVec_smul, heig, smul_comm]
  let T : Module.End ℝ (EuclideanSpace ℝ (Fin n)) := Matrix.toEuclideanLin A.symOutLaplacian
  have hT_std : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis T = A.symOutLaplacian := by
    ext i j; simp [LinearMap.toMatrix_apply, T, Matrix.toLpLin_apply,
      EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
  have hT_B' : LinearMap.toMatrix B'.toBasis B'.toBasis T = Matrix.diagonal (μ ∘ eFin.symm) := by
    ext i j; rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, B'.repr_apply_apply]
    have hTj : T (B' j) = μ (eFin.symm j) • B' j := PiLp.ext fun x ↦ by
      simpa [B', OrthonormalBasis.reindex_apply, T, Matrix.toLpLin_apply] using
        congrFun (hBeig (eFin.symm j)) x
    rw [hTj, inner_smul_right, orthonormal_iff_ite.mp B'.orthonormal i j]
    by_cases hij : i = j <;> simp [hij]
  have hchar : A.symOutLaplacian.charpoly = ∏ k, (Polynomial.X - Polynomial.C (μ k)) := by
    have h1 : A.symOutLaplacian.charpoly = T.charpoly := by
      rw [← hT_std, LinearMap.charpoly_toMatrix]
    have h2 : (Matrix.diagonal (μ ∘ eFin.symm)).charpoly = T.charpoly := by
      rw [← hT_B', LinearMap.charpoly_toMatrix]
    rw [h1, ← h2, Matrix.charpoly_diagonal]
    exact Fintype.prod_equiv eFin.symm _ _ fun _ ↦ rfl
  have hroots : A.symOutLaplacian.charpoly.roots = Multiset.map μ Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hsort : (A.symOutLaplacian.charpoly.roots.map RCLike.re).sort (· ≥ ·) = List.ofFn μ := by
    rw [hroots]; simp only [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def,
      RCLike.re_to_real, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]; exact hμ_anti.sortedGE_ofFn
  have heig0 : (isHermitian_symOutLaplacian A).eigenvalues₀ = μ :=
    List.ofFn_inj.mp ((isHermitian_symOutLaplacian A).sort_roots_charpoly_eq_eigenvalues₀.symm.trans
      hsort)
  intro i; rw [ascOutLapEigenvalues_apply, heig0]; dsimp only [μ]; rw [Fin.rev_rev]

private lemma exists_pow_gt_of_one_lt {q : ℝ} (hq : 1 < q) (M : ℝ) : ∃ m : ℕ, M < q ^ m := by
  obtain ⟨m, hm⟩ := exists_nat_gt (M / (q - 1))
  have hmul : M < (m : ℝ) * (q - 1) := (div_lt_iff₀ (by linarith)).mp hm
  have hbern := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ q - 1) m
  exact ⟨m, by linarith [show (1 + (q - 1)) ^ m = q ^ m by ring]⟩

private lemma not_tendsto_zero_of_unbounded {f : ℕ → ℝ}
    (hunbdd : ∀ M : ℝ, ∃ k : ℕ, M < |f k - 0|) : ¬ Tendsto f atTop (𝓝 0) := by
  intro hf
  have hev : ∀ᶠ n : ℕ in atTop, |f n - 0| < 1 := by
    simpa [Real.dist_eq] using hf.eventually (Metric.ball_mem_nhds 0 one_pos)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨k₀, hk₀⟩ := hunbdd (1 + ∑ j ∈ Finset.range K, |f j - 0|)
  by_cases hlt : k₀ < K
  · linarith [Finset.single_le_sum (fun j _ ↦ abs_nonneg (f j - 0)) (Finset.mem_range.mpr hlt)]
  · linarith [hK k₀ (Nat.le_of_not_lt hlt),
      Finset.sum_nonneg fun j (_ : j ∈ Finset.range K) ↦ abs_nonneg (f j - 0)]

/-- Weighted 3-vertex connected undirected graph with off-diagonal edge weights
`A 0 1 = A 1 0 = 13` and `A 0 2 = A 2 0 = A 1 2 = A 2 1 = 1`. -/
def weightedTmCounterexampleGraph : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 13 else 1
lemma weightedTmCounterexampleGraph_def :
    weightedTmCounterexampleGraph =
      Matrix.of fun i j ↦
        if i = j then 0 else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 13 else 1 := by
  rw [weightedTmCounterexampleGraph]
@[simp] theorem weightedTmCounterexampleGraph_apply (i j : Fin 3) :
    weightedTmCounterexampleGraph i j =
      if i = j then 0 else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 13 else 1 := by
  rw [weightedTmCounterexampleGraph, Matrix.of_apply]

/-- `weightedTmCounterexampleGraph` is a connected undirected weighted graph. -/
theorem weightedTmCounterexampleGraph_isUndirectedConnectedGraph :
    IsUndirectedConnectedGraph weightedTmCounterexampleGraph := by
  rw [isUndirectedConnectedGraph_iff]
  refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num,
    by ext i j; fin_cases i <;> fin_cases j <;> simp, fun i ↦ by simp, ?_⟩
  rw [isStronglyConnected_iff]; intro i j
  by_cases hij : i = j
  · subst hij; exact .refl
  · refine Relation.ReflTransGen.single ?_
    rw [supportDigraph_adj]; fin_cases i <;> fin_cases j <;> simp_all

private lemma weightedTmCounterexampleGraph_ascOutLapEigenvalues :
    ∀ i : Fin (Fintype.card (Fin 3)),
      ascOutLapEigenvalues weightedTmCounterexampleGraph i =
        (![0, 3, 27] : Fin 3 → ℝ) (finCongr (Fintype.card_fin 3) i) := by
  let u : Fin 3 → Fin 3 → ℝ := ![![1, 1, 1], ![1, 1, -2], ![1, -1, 0]]
  let lam : Fin 3 → ℝ := ![0, 3, 27]
  refine ascOutLapEigenvalues_eq_of_orthogonal_eigenvectors
    weightedTmCounterexampleGraph_isUndirectedConnectedGraph.symm u lam
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [lam]; norm_num)
    (fun i h0 ↦ by have h := congrFun h0 0; fin_cases i <;> simp [u] at h)
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [u, dotProduct, Fin.sum_univ_three] <;> norm_num)
    fun i ↦ ?_
  ext j; fin_cases i <;> fin_cases j <;>
    simp [u, lam, mulVec, dotProduct, Fin.sum_univ_three, outLaplacian_apply, outWeight_def] <;>
    norm_num

/-- `weightedTmCounterexampleGraph` has second Laplacian eigenvalue `lapLambdaTwo = 3`. -/
theorem weightedTmCounterexampleGraph_lapLambdaTwo :
    lapLambdaTwo weightedTmCounterexampleGraph = 3 := by
  rw [lapLambdaTwo_def, weightedTmCounterexampleGraph_ascOutLapEigenvalues]; rfl

/-- `weightedTmCounterexampleGraph` has largest Laplacian eigenvalue `lapLambdaMax = 27`. -/
theorem weightedTmCounterexampleGraph_lapLambdaMax :
    lapLambdaMax weightedTmCounterexampleGraph = 27 := by
  rw [lapLambdaMax_def, weightedTmCounterexampleGraph_ascOutLapEigenvalues]; norm_num

/-- On the 3-vertex weighted connected graph `A₃ := weightedTmCounterexampleGraph`,
`IsUndirectedConnectedGraph A₃` holds with `lapLambdaTwo A₃ = 3`, `lapLambdaMax A₃ = 27`, and
`paperTmRho A₃ = -2` (with all denominators in `(α, β, γ, δ)` strictly nonzero), yet for the
zero-average initial vector `r = ![1, 1, -2]` the trajectory `paperTmX A₃ r (k + 1) 2` equals
`-((2 / 3) * (4 / 3) ^ (k + 1) + (5 / 3) * (2 / 3) ^ (k + 1))` and diverges to `∞`. -/
theorem counterexample_paperTm_weighted_diverges :
    let A₃ := weightedTmCounterexampleGraph; let r : Fin 3 → ℝ := ![1, 1, -2]
    A₃ 0 1 = 13 ∧ A₃ 1 0 = 13 ∧ A₃ 0 2 = 1 ∧ A₃ 2 0 = 1 ∧ A₃ 1 2 = 1 ∧ A₃ 2 1 = 1 ∧
    IsUndirectedConnectedGraph A₃ ∧ lapLambdaTwo A₃ = 3 ∧ lapLambdaMax A₃ = 27 ∧
    paperTmRho A₃ = -2 ∧ (1 - paperTmRho A₃ ^ 2 = -3 ∧ 1 - paperTmRho A₃ ^ 2 ≠ 0) ∧
    (1 + paperTmRho A₃ = -1 ∧ 1 + paperTmRho A₃ ≠ 0) ∧
    (2 - paperTmRho A₃ = 4 ∧ 2 - paperTmRho A₃ ≠ 0) ∧ (∑ i, r i) / 3 = 0 ∧
    (∀ k : ℕ, paperTmX A₃ r (k + 1) 2 =
      -((2 / 3 : ℝ) * (4 / 3 : ℝ) ^ (k + 1) + (5 / 3 : ℝ) * (2 / 3 : ℝ) ^ (k + 1))) ∧
    (∀ M : ℝ, ∃ k : ℕ, M < |paperTmX A₃ r k 2 - 0|) ∧
    ¬ Tendsto (fun k : ℕ ↦ paperTmX A₃ r k 2) atTop (𝓝 ((∑ i, r i) / 3)) := by
  intro A₃ r
  have hl2 := weightedTmCounterexampleGraph_lapLambdaTwo
  have hlm := weightedTmCounterexampleGraph_lapLambdaMax
  have hrho : paperTmRho A₃ = -2 := by
    dsimp [A₃]; rw [paperTmRho_def, hl2, hlm]
    rw [show (27 / 3 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have halpha : paperTmAlpha A₃ = -1 / 27 := by
    dsimp [A₃]; rw [paperTmAlpha_def, hrho, hlm]; norm_num
  have hbeta : paperTmBeta A₃ = 1 := by dsimp [A₃]; rw [paperTmBeta_def, hrho]; norm_num
  have hgamma : paperTmGamma A₃ = -1 := by dsimp [A₃]; rw [paperTmGamma_def, hrho]; norm_num
  have hdelta : paperTmDelta A₃ = -4 / 3 := by dsimp [A₃]; rw [paperTmDelta_def, hrho]; norm_num
  have hLr : A₃.outLaplacian *ᵥ r = (3 : ℝ) • r := by
    ext j; fin_cases j <;>
      simp [A₃, r, mulVec, dotProduct, Fin.sum_univ_three, outLaplacian_apply, outWeight_def] <;>
      norm_num
  let cSeq : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) * (4 / 3 : ℝ) ^ k + (1 / 2 : ℝ) * (2 / 3 : ℝ) ^ k
  have hpair : ∀ k : ℕ, paperTmXi A₃ r k = cSeq k • r ∧
      paperTmXi A₃ r (k + 1) = cSeq (k + 1) • r :=
    fun k ↦ by
      induction k with
      | zero =>
        exact ⟨by rw [paperTmXi_zero, show cSeq 0 = 1 by norm_num [cSeq], one_smul],
          by rw [paperTmXi_one, show cSeq 1 = 1 by norm_num [cSeq], one_smul]⟩
      | succ m ih =>
        refine ⟨ih.2, ?_⟩
        rw [paperTmXi_add_two, paperTmY_succ, ih.2, ih.1, halpha, hbeta, hgamma]
        have hy : (1 + (-1 : ℝ)) • (cSeq (m + 1) • r) - (-1 : ℝ) • (cSeq m • r) = cSeq m • r := by
          rw [add_neg_cancel, zero_smul, zero_sub, neg_one_smul, neg_neg]
        rw [hy, mulVec_smul, hLr, smul_smul, smul_smul, smul_smul, smul_smul, ← sub_smul,
          ← sub_smul]; congr 1; dsimp [cSeq]; ring
  have hx_formula : ∀ k : ℕ, paperTmX A₃ r (k + 1) 2 =
      -((2 / 3 : ℝ) * (4 / 3 : ℝ) ^ (k + 1) + (5 / 3 : ℝ) * (2 / 3 : ℝ) ^ (k + 1)) := fun k ↦ by
    rw [paperTmX_succ, (hpair k).2, (hpair k).1, hdelta]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, show r 2 = -2 from rfl, cSeq]; ring
  have hunbdd : ∀ M : ℝ, ∃ k : ℕ, M < |paperTmX A₃ r k 2 - 0| := fun M ↦ by
    obtain ⟨m, hm⟩ := exists_pow_gt_of_one_lt (by norm_num : (1 : ℝ) < 4 / 3) ((3 / 2) * M)
    refine ⟨m + 1, ?_⟩; rw [sub_zero, hx_formula m, abs_neg]
    rw [abs_of_pos (add_pos (by positivity) (by positivity))]
    have hpow : (4 / 3 : ℝ) ^ m ≤ (4 / 3 : ℝ) ^ (m + 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4 / 3) (Nat.le_succ m)
    have hpos : (0 : ℝ) < (2 / 3 : ℝ) ^ (m + 1) := by positivity
    linarith
  have havg : (∑ i, r i) / 3 = 0 := by simp [r, Fin.sum_univ_three]; norm_num
  refine ⟨by norm_num [A₃], by norm_num [A₃], by norm_num [A₃], by norm_num [A₃],
    by norm_num [A₃], by norm_num [A₃],
    weightedTmCounterexampleGraph_isUndirectedConnectedGraph, hl2, hlm, hrho,
    ⟨by rw [hrho]; norm_num, by rw [hrho]; norm_num⟩,
    ⟨by rw [hrho]; norm_num, by rw [hrho]; norm_num⟩,
    ⟨by rw [hrho]; norm_num, by rw [hrho]; norm_num⟩,
    havg, hx_formula, hunbdd, fun hconv ↦ not_tendsto_zero_of_unbounded hunbdd (havg ▸ hconv)⟩

private lemma pathGraph_four_outLaplacian_mulVec (v : Fin 4 → ℝ) :
    ((pathGraph 4).adjMatrix ℝ).outLaplacian *ᵥ v =
      ![v 0 - v 1, -v 0 + 2 * v 1 - v 2, -v 1 + 2 * v 2 - v 3, -v 2 + v 3] := by
  ext i; fin_cases i <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.outLaplacian_apply,
      Matrix.outWeight_def, adjMatrix_apply, pathGraph_adj, Fin.isValue, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;> norm_num <;> ring

private lemma pathGraph_four_ascOutLapEigenvalues :
    ∀ i : Fin (Fintype.card (Fin 4)),
      ascOutLapEigenvalues ((pathGraph 4).adjMatrix ℝ) i =
        (![0, 2 - Real.sqrt 2, 2, 2 + Real.sqrt 2] : Fin 4 → ℝ)
          (finCongr (Fintype.card_fin 4) i) := by
  set s := Real.sqrt 2
  have hs_sq : s ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hs_pos : 0 < s := Real.sqrt_pos.mpr two_pos
  have hs_lt : s < 2 := by rw [Real.sqrt_lt' two_pos]; norm_num
  let u : Fin 4 → Fin 4 → ℝ :=
    ![![1, 1, 1, 1], ![1, s - 1, 1 - s, -1], ![1, -1, -1, 1], ![1, -1 - s, 1 + s, -1]]
  let lam : Fin 4 → ℝ := ![0, 2 - s, 2, 2 + s]
  refine ascOutLapEigenvalues_eq_of_orthogonal_eigenvectors
    (pathGraph 4).isSymm_adjMatrix u lam
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [lam] <;> linarith)
    (fun i h0 ↦ by have h := congrFun h0 0; fin_cases i <;> simp [u] at h)
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [u, dotProduct, Fin.sum_univ_four] <;>
        nlinarith [hs_sq])
    fun i ↦ ?_
  rw [pathGraph_four_outLaplacian_mulVec]
  ext j; fin_cases i <;> fin_cases j <;> simp [u, lam] <;> nlinarith [hs_sq]

/-- The 4-vertex path graph `SimpleGraph.pathGraph 4` has second Laplacian eigenvalue
`lapLambdaTwo = 2 - √2`. -/
theorem pathGraph_four_lapLambdaTwo :
    lapLambdaTwo ((pathGraph 4).adjMatrix ℝ) = 2 - Real.sqrt 2 := by
  rw [lapLambdaTwo_def, pathGraph_four_ascOutLapEigenvalues]; rfl

/-- The 4-vertex path graph `SimpleGraph.pathGraph 4` has largest Laplacian eigenvalue
`lapLambdaMax = 2 + √2`. -/
theorem pathGraph_four_lapLambdaMax :
    lapLambdaMax ((pathGraph 4).adjMatrix ℝ) = 2 + Real.sqrt 2 := by
  rw [lapLambdaMax_def, pathGraph_four_ascOutLapEigenvalues]; norm_num

/-- On the unweighted connected path graph `P₄ := SimpleGraph.pathGraph 4` (with edges `0-1`,
`1-2`, `2-3`), `lapLambdaTwo = 2 - √2`, `lapLambdaMax = 2 + √2`, and `paperTmRho < -1` (all
denominators in `(α, β, γ, δ)` strictly nonzero), yet along the zero-average `λ_4` eigenmode
`r = ![1, -1 - √2, 1 + √2, -1]`, `paperTmX` grows geometrically as
`((-paperTmRho) ^ (k + 1) / (1 - paperTmRho)) • r` and diverges to `∞`. -/
theorem counterexample_paperTm_pathGraph_four_diverges :
    let P₄ := SimpleGraph.pathGraph 4; let A₄ := P₄.adjMatrix ℝ
    let r : Fin 4 → ℝ := ![1, -1 - Real.sqrt 2, 1 + Real.sqrt 2, -1]
    P₄.Connected ∧ (P₄.Adj 0 1 ∧ P₄.Adj 1 2 ∧ P₄.Adj 2 3) ∧ IsUndirectedConnectedGraph A₄ ∧
    lapLambdaTwo A₄ = 2 - Real.sqrt 2 ∧ lapLambdaMax A₄ = 2 + Real.sqrt 2 ∧ paperTmRho A₄ < -1 ∧
    (1 + paperTmRho A₄ ≠ 0 ∧ 2 - paperTmRho A₄ ≠ 0 ∧ 1 - paperTmRho A₄ ^ 2 ≠ 0) ∧
    (∑ i, r i) / 4 = 0 ∧
    (∀ k : ℕ, paperTmX A₄ r (k + 2) =
      ((-paperTmRho A₄) ^ (k + 1) / (1 - paperTmRho A₄)) • r) ∧
    (∀ M : ℝ, ∃ k : ℕ, M < |paperTmX A₄ r k 0 - 0|) ∧
    ¬ Tendsto (fun k : ℕ ↦ paperTmX A₄ r k 0) atTop (𝓝 ((∑ i, r i) / 4)) := by
  intro P₄ A₄ r
  have hconn_G : P₄.Connected := SimpleGraph.connected_pathGraph_add_one 3
  have hl2 : lapLambdaTwo A₄ = 2 - Real.sqrt 2 := pathGraph_four_lapLambdaTwo
  have hlm : lapLambdaMax A₄ = 2 + Real.sqrt 2 := pathGraph_four_lapLambdaMax
  set s := Real.sqrt 2
  have hs_sq : s ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hs_pos : 0 < s := Real.sqrt_pos.mpr two_pos
  have hs_lt : s < 2 := by rw [Real.sqrt_lt' two_pos]; norm_num
  have h4lt : 4 < lapLambdaMax A₄ / lapLambdaTwo A₄ := by
    rw [hl2, hlm, lt_div_iff₀ (by linarith)]; nlinarith [hs_sq, hs_pos]
  have hrho_lt : paperTmRho A₄ < -1 := by
    rw [paperTmRho_def]
    linarith [show 2 < Real.sqrt (lapLambdaMax A₄ / lapLambdaTwo A₄) by
      rw [Real.lt_sqrt zero_le_two]; linarith]
  have heig_r : A₄.outLaplacian *ᵥ r = lapLambdaMax A₄ • r := by
    dsimp [A₄, P₄]; rw [pathGraph_four_outLaplacian_mulVec, hlm]
    ext j; fin_cases j <;> simp [r, s] <;> nlinarith [hs_sq]
  have hgeom : ∀ k : ℕ, paperTmX A₄ r (k + 2) =
      ((-paperTmRho A₄) ^ (k + 1) / (1 - paperTmRho A₄)) • r :=
    paperTmX_top_eigenmode_add_two heig_r (by rw [hlm]; linarith) (by linarith) (by linarith)
      (by nlinarith)
  have havg : (∑ i, r i) / 4 = 0 := by simp [r, Fin.sum_univ_four]; ring
  have hunbdd : ∀ M : ℝ, ∃ k : ℕ, M < |paperTmX A₄ r k 0 - 0| := fun M ↦ by
    have hq_gt : 1 < -paperTmRho A₄ := by linarith
    have hden_pos : 0 < 1 - paperTmRho A₄ := by linarith
    obtain ⟨m, hm⟩ := exists_pow_gt_of_one_lt hq_gt (M * (1 - paperTmRho A₄))
    refine ⟨m + 2, ?_⟩
    have hx0 : paperTmX A₄ r (m + 2) 0 = (-paperTmRho A₄) ^ (m + 1) / (1 - paperTmRho A₄) := by
      rw [hgeom m]; simp [r]
    rw [sub_zero, hx0, abs_of_pos (div_pos (pow_pos (by linarith) _) hden_pos),
      lt_div_iff₀ hden_pos]
    exact hm.trans_le (pow_le_pow_right₀ hq_gt.le (Nat.le_succ m))
  exact ⟨hconn_G, ⟨by simp [P₄, SimpleGraph.pathGraph_adj],
      by simp [P₄, SimpleGraph.pathGraph_adj], by simp [P₄, SimpleGraph.pathGraph_adj]⟩,
    isUndirectedConnectedGraph_adjMatrix hconn_G, hl2, hlm, hrho_lt,
    ⟨by linarith, by linarith, by nlinarith⟩, havg, hgeom, hunbdd,
    fun hconv ↦ not_tendsto_zero_of_unbounded hunbdd (havg ▸ hconv)⟩

end Papers.arxiv_2206_09916
