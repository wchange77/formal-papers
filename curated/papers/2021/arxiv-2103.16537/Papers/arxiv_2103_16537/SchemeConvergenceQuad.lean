module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esten Nicolai Wøien, Markus Grasmair, "A
   PDE-based Method for Shape Registration", arXiv:2103.16537, https://arxiv.org/abs/2103.16537.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16537.Defs
public import Papers.arxiv_2103_16537.ValueFunctionPaths
public import Papers.arxiv_2103_16537.ValueFunctionProperties
public import Papers.arxiv_2103_16537.ViscosityHJB
public import Papers.arxiv_2103_16537.SchemeFrameworkCore
public import Papers.arxiv_2103_16537.SchemeFrameworkDu
public import Papers.arxiv_2103_16537.SchemeFrameworkQuad
public import Papers.arxiv_2103_16537.ProposedSchemesPart1

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Convergence of $Du$-Based and $D(u^2)$-Based Monotone HJB Schemes

Uniform grid convergence to `valueFunction` for both general $Du$-based monotone schemes
(Theorem 3) and singular $D(u^2)$-based monotone schemes (Theorem 4), including causal stability
bounds, non-causal existence via
Knaster–Tarski comparison, $v = u^2$-interpolated (`quadSqrtInterp`) schemes, and the explicit
schemes $U_1, U_\infty, V_1, V_\infty$.

## Main declarations

* `Papers.arxiv_2103_16537.duScheme_convergesOnGrid`,
  `exists_duSchemeSolution_convergesOnGrid_of_valid`, `duScheme_convergesOnGrid_of_causal`,
  `duScheme_linCell_lp_convergesOnGrid`, `duScheme_linCell_lp1_convergesOnGrid`,
  `duScheme_linCell_lpTop_convergesOnGrid`: convergence of $Du$-based monotone schemes (Theorem 3),
  including the concrete schemes $U_1$ and $U_\infty$.
* `Papers.arxiv_2103_16537.exists_duSchemeSolution_le_duSq`,
  `duSqScheme_upperHalfRelaxed_subsolution_pos`, `duSqScheme_convergesOnGrid_of_valid`,
  `duSqScheme_convergesOnGrid_of_causal`: convergence of $u$-interpolated $D(u^2)$-based monotone
  schemes (Theorem 4).
* `Papers.arxiv_2103_16537.duSqScheme_quadInterp_upperHalfRelaxed_subsolution_pos`,
  `duSqScheme_quadInterp_convergesOnGrid_of_lower`, `duSqScheme_quadInterp_convergesOnGrid`,
  `duSqScheme_quadLinCell_lp_convergesOnGrid`, `duSqScheme_quadLinCell_lp1_convergesOnGrid`,
  `duSqScheme_quadLinCell_lpTop_convergesOnGrid`, `duSqScheme_zero_region_eq_zero`: convergence of
  $v = u^2$-interpolated $D(u^2)$ schemes (including $V_1$ and $V_\infty$) and exact zero-region
  agreement.

## Source correspondence

* `chapters/dphjb.tex`: Section 4.1, Section 4.2, Section 5.1–5.2.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_16537

open Filter InnerProductSpace Metric Set Topology
open scoped ENNReal Gradient NNReal

private lemma isCompact_box01_local : IsCompact box01 := by
  have heq : box01 = (fun p : ℝ × ℝ ↦ vec2 p.1 p.2) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
    ext x
    simp only [mem_box01_iff, Set.mem_image, Set.mem_prod, Set.mem_Icc]
    exact ⟨fun hx ↦ ⟨(x 0, x 1), hx, vec2_eta x⟩,
      by rintro ⟨⟨a, b⟩, hab, rfl⟩; simpa using hab⟩
  rw [heq]
  have hcont : Continuous (fun p : ℝ × ℝ ↦ vec2 p.1 p.2) := by
    rw [show (fun p : ℝ × ℝ ↦ vec2 p.1 p.2) =
      fun p : ℝ × ℝ ↦ p.1 • vec2 1 0 + p.2 • vec2 0 1 by
        ext p i; fin_cases i <;> simp [vec2_def]]
    exact (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
  exact (isCompact_Icc.prod isCompact_Icc).image hcont

private lemma exists_bound_forcing_on_box01 {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f box01) (hf_nonneg : ∀ x ∈ box01, 0 ≤ f x) :
    ∃ M_f : ℝ, 0 ≤ M_f ∧ ∀ x ∈ box01, 0 ≤ f x ∧ f x ≤ M_f := by
  obtain ⟨M₀, hM₀⟩ := isCompact_box01_local.exists_bound_of_continuousOn hf
  refine ⟨max M₀ 0, le_max_right M₀ 0, fun x hx ↦ ⟨hf_nonneg x hx, ?_⟩⟩
  have h1 : f x ≤ |f x| := le_abs_self (f x)
  have h2 : |f x| ≤ M₀ := by simpa [Real.norm_eq_abs] using hM₀ x hx
  exact h1.trans (h2.trans (le_max_left M₀ 0))

private lemma strictTouchesFromAbove_add_norm_sq_cInfty {u φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (ht : TauCeti.PDE.TouchesFromAboveOn hjbDomain u φ x₀) :
    let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ φ y + ‖y - x₀‖ ^ 2
    ContDiff ℝ (⊤ : ℕ∞) ψ ∧
      TauCeti.PDE.StrictTouchesFromAboveOn hjbDomain u ψ x₀ ∧ ∇ ψ x₀ = ∇ φ x₀ := by
  rw [TauCeti.PDE.touchesFromAboveOn_iff] at ht
  have hsq_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - x₀‖ ^ 2) := by
    have hsub : ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y - x₀) :=
      contDiff_id.sub contDiff_const
    have hsq_top : ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - x₀‖ ^ 2) := by
      simpa [real_inner_self_eq_norm_sq] using hsub.inner ℝ hsub
    exact hsq_top.of_le le_top
  refine ⟨hφ.add hsq_cd, ?_, ?_⟩
  · rw [TauCeti.PDE.strictTouchesFromAboveOn_iff]
    refine ⟨ht.1, by simp [ht.2.1], ht.2.2.mono fun y hy hne ↦ ?_⟩
    linarith [sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))]
  · change ∇ (φ + fun y ↦ ‖y - x₀‖ ^ 2) x₀ = ∇ φ x₀
    rw [TauCeti.gradient_add (hφ.differentiable (by simp) x₀)
        (hsq_cd.differentiable (by simp) x₀),
      TauCeti.gradient_norm_sq_sub x₀ x₀, sub_self, smul_zero, add_zero]

private lemma tendsto_backward_diff_quotient_cInfty {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x₀ α₀ : EuclideanSpace ℝ (Fin 2)} {ySeq αSeq : ℕ → EuclideanSpace ℝ (Fin 2)}
    {hSeq : ℕ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hy : Tendsto ySeq atTop (𝓝 x₀))
    (hα : Tendsto αSeq atTop (𝓝 α₀)) (hh : Tendsto hSeq atTop (𝓝 0))
    (hh_pos : ∀ k, 0 < hSeq k) :
    Tendsto (fun k ↦ (ψ (ySeq k - hSeq k • αSeq k) - ψ (ySeq k)) / hSeq k) atTop
      (𝓝 (-⟪∇ ψ x₀, α₀⟫_ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let p₀ := ∇ ψ x₀
  let r_fn : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ψ z - ⟪p₀, z⟫_ℝ
  have hfderiv_r :
      ∀ z, HasFDerivAt r_fn (InnerProductSpace.toDual ℝ _ (∇ ψ z - p₀)) z := fun z ↦ by
    have h1 := hasGradientAt_iff_hasFDerivAt.mp (hψ.differentiable (by simp) z).hasGradientAt
    have h2 : HasFDerivAt (fun w ↦ ⟪p₀, w⟫_ℝ) (InnerProductSpace.toDual ℝ _ p₀) z :=
      ((innerSL ℝ p₀).hasFDerivAt (x := z)).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
    exact (h1.sub h2).congr_fderiv (map_sub _ _ _).symm
  set Cα := ‖α₀‖ + 2
  have hCα : 0 < Cα := by positivity
  have hcont0 : ∀ᶠ z in 𝓝 x₀, ‖∇ ψ z - p₀‖ < ε / (2 * Cα) := by
    have ht := ((hψ.continuous_gradient (by simp)).tendsto x₀).sub (tendsto_const_nhds (x := p₀))
    rw [sub_self] at ht
    exact (ht.eventually
      (Metric.ball_mem_nhds 0 (show 0 < ε / (2 * Cα) by positivity))).mono fun z hz ↦ by
      simpa [dist_zero_right] using hz
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hcont0
  have hshift_tend : Tendsto (fun k ↦ ySeq k - hSeq k • αSeq k) atTop (𝓝 x₀) := by
    simpa using hy.sub (hh.smul hα)
  have hev := (hy.eventually (Metric.ball_mem_nhds x₀ hδ)).and
    ((hshift_tend.eventually (Metric.ball_mem_nhds x₀ hδ)).and
      (((hα.norm).eventually (Iio_mem_nhds (show ‖α₀‖ < Cα by dsimp [Cα]; linarith))).and
        (((tendsto_const_nhds.inner hα).neg).eventually
          (Metric.ball_mem_nhds (-⟪p₀, α₀⟫_ℝ) (half_pos hε)))))
  refine eventually_atTop.mp (hev.mono fun k ⟨hyk, hsk, hαk, hink⟩ ↦ ?_)
  have hmvt := (convex_ball x₀ δ).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (hfderiv_r z).differentiableAt)
    (fun z hz ↦ by
      rw [(hfderiv_r z).fderiv, LinearIsometryEquiv.norm_map]
      exact (hball hz).le) (Metric.mem_ball.mpr hyk) (Metric.mem_ball.mpr hsk)
  have hrem_eq : r_fn (ySeq k - hSeq k • αSeq k) - r_fn (ySeq k) =
      (ψ (ySeq k - hSeq k • αSeq k) - ψ (ySeq k)) + hSeq k * ⟪p₀, αSeq k⟫_ℝ := by
    dsimp only [r_fn]; rw [inner_sub_right, real_inner_smul_right]; ring
  rw [hrem_eq, Real.norm_eq_abs, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_pos (hh_pos k)] at hmvt
  have hquot : |(ψ (ySeq k - hSeq k • αSeq k) - ψ (ySeq k)) / hSeq k - (-⟪p₀, αSeq k⟫_ℝ)| ≤
      ε / 2 := by
    have hdiv : ((ψ (ySeq k - hSeq k • αSeq k) - ψ (ySeq k)) + hSeq k * ⟪p₀, αSeq k⟫_ℝ) / hSeq k =
        (ψ (ySeq k - hSeq k • αSeq k) - ψ (ySeq k)) / hSeq k - (-⟪p₀, αSeq k⟫_ℝ) := by
      field_simp [(hh_pos k).ne']; ring
    rw [← hdiv, abs_div, abs_of_pos (hh_pos k), div_le_iff₀ (hh_pos k)]
    refine hmvt.trans ?_
    calc ε / (2 * Cα) * (hSeq k * ‖αSeq k‖)
        ≤ ε / (2 * Cα) * (hSeq k * Cα) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (le_of_lt hαk) (hh_pos k).le) (by positivity)
      _ = ε / 2 * hSeq k := by field_simp [hCα.ne']
  rw [Real.dist_eq] at hink ⊢
  calc |(ψ (ySeq k - hSeq k • αSeq k) - ψ (ySeq k)) / hSeq k - -⟪p₀, α₀⟫_ℝ|
      ≤ |(ψ (ySeq k - hSeq k • αSeq k) - ψ (ySeq k)) / hSeq k - -⟪p₀, αSeq k⟫_ℝ| +
          |-⟪p₀, αSeq k⟫_ℝ - -⟪p₀, α₀⟫_ℝ| := abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hquot hink
    _ = ε := add_halves ε

/-! ### Section 1: Convergence of $Du$-Based Schemes (Theorem 3) -/

/-- Convergence of general $Du$-based monotone schemes (Theorem 3): any
uniformly bounded sequence of grid solutions to `IsDuSchemeSolution A f g` converges uniformly on
$[0, 1]_{1/N}^2$ to `valueFunction f`. -/
theorem duScheme_convergesOnGrid {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) {g : InterpFamily} (hg : IsValidInterpFamily A g)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContinuousOn f box01)
    (hf_nonneg : ∀ x ∈ box01, 0 ≤ f x) {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ}
    (hbd : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |uSeq N y| ≤ M)
    (hsol : ∀ᶠ N in atTop, IsDuSchemeSolution A f g N (uSeq N)) :
    ConvergesOnGrid uSeq (valueFunction f) := by
  obtain ⟨M_f, hM_f, hf_bd⟩ := exists_bound_forcing_on_box01 hf hf_nonneg
  have hf_abs : ∀ x ∈ box01, |f x| ≤ M_f := fun x hx ↦
    abs_le.mpr ⟨by linarith [(hf_bd x hx).1], (hf_bd x hx).2⟩
  have hvis := valueFunction_isHJBViscositySolution hA hf hf_nonneg
  rcases isHJBViscositySolution_iff.mp hvis with ⟨hu_cont, _, hu_sub, hu_sup⟩
  rw [isHJBSubsolution_iff] at hu_sub
  rw [isHJBSupersolution_iff] at hu_sup
  have hbd_inflow : ∀ z ∈ inflowBoundary,
      upperHalfRelaxed uSeq z = 0 ∧ lowerHalfRelaxed uSeq z = 0 :=
    fun z hz ↦ duScheme_inflowBoundary_zero hA hg hM_f hf_abs hbd hsol hz
  have hup_le : ∀ x ∈ box01, upperHalfRelaxed uSeq x ≤ valueFunction f x :=
    hjb_comparisonPrinciple_smooth hA hf (upperSemicontinuousOn_upperHalfRelaxed hbd)
      hu_cont.lowerSemicontinuousOn
      (fun z hz ↦ by
        rw [(hbd_inflow z hz).1]
        exact valueFunction_eq_zero_of_mem_inflowBoundary f hz |>.ge)
      (duScheme_upperHalfRelaxed_subsolution hA hg hf hbd hsol)
      (fun x hx φ hφ ht ↦ hu_sup x hx φ (hφ.of_le le_top).contDiffAt ht)
  have hle_lo : ∀ x ∈ box01, valueFunction f x ≤ lowerHalfRelaxed uSeq x :=
    hjb_comparisonPrinciple_smooth hA hf hu_cont.upperSemicontinuousOn
      (lowerSemicontinuousOn_lowerHalfRelaxed hbd)
      (fun z hz ↦ by
        rw [(hbd_inflow z hz).2]
        exact valueFunction_eq_zero_of_mem_inflowBoundary f hz |>.le)
      (fun x hx φ hφ ht ↦ hu_sub x hx φ (hφ.of_le le_top).contDiffAt ht)
      (duScheme_lowerHalfRelaxed_supersolution hA hg hf hbd hsol)
  exact convergesOnGrid_of_halfRelaxed_sandwich hbd hu_cont fun x hx ↦ ⟨hup_le x hx, hle_lo x hx⟩

/-- Existence and uniform convergence of a bounded sequence of $Du$-scheme solutions under valid
non-causal interpolation `IsValidInterpFamily A g`. -/
theorem exists_duSchemeSolution_convergesOnGrid_of_valid {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) {g : InterpFamily} (hg : IsValidInterpFamily A g)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContinuousOn f box01)
    (hf_nonneg : ∀ x ∈ box01, 0 ≤ f x) :
    ∃ uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ,
      (∀ᶠ N in atTop, IsDuSchemeSolution A f g N (uSeq N)) ∧
      (∃ M : ℝ, ∀ᶠ N in atTop, ∀ y ∈ grid01 N, 0 ≤ uSeq N y ∧ uSeq N y ≤ M) ∧
      ConvergesOnGrid uSeq (valueFunction f) := by
  classical
  obtain ⟨M_f, hM_f, hf_bd⟩ := exists_bound_forcing_on_box01 hf hf_nonneg
  have hex := exists_duSchemeSolution_eventually_of_valid hA hg hM_f hf_bd
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hex
  let uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun N ↦
    if h : N₀ ≤ N then Classical.choose (hN₀ N h) else 0
  let M : ℝ := M_f ^ 2 / 2 + 3
  have hsol : ∀ᶠ N in atTop, IsDuSchemeSolution A f g N (uSeq N) :=
    eventually_atTop.mpr ⟨N₀, fun N hN ↦ by
      dsimp only [uSeq]; split_ifs with h_if
      · exact (Classical.choose_spec (hN₀ N hN)).1
      · exact absurd hN h_if⟩
  have hbd0 : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, 0 ≤ uSeq N y ∧ uSeq N y ≤ M :=
    eventually_atTop.mpr ⟨N₀, fun N hN y hy ↦ by
      dsimp only [uSeq]; split_ifs with h_if
      · have hspec := (Classical.choose_spec (hN₀ N hN)).2 y hy
        have hbox := mem_box01_iff.mp (grid01_subset_box01 N hy)
        have hlin : duLinearBarrier M_f 1 y ≤ M := by
          rw [duLinearBarrier_def]
          dsimp only [M]
          nlinarith [hbox.1.2, hbox.2.2, sq_nonneg M_f]
        exact ⟨hspec.1, hspec.2.trans hlin⟩
      · exact absurd hN h_if⟩
  have hM0 : 0 ≤ M := by dsimp [M]; positivity
  have hbd : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |uSeq N y| ≤ M :=
    hbd0.mono fun N hN y hy ↦ abs_le.mpr ⟨by linarith [(hN y hy).1, hM0], (hN y hy).2⟩
  exact ⟨uSeq, hsol, ⟨M, hbd0⟩, duScheme_convergesOnGrid hA hg hf hf_nonneg hbd hsol⟩

/-- Uniform $L^\infty$ bound for any sequence of solutions to a causal $Du$-scheme. -/
theorem duScheme_bound_of_causal {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) {g : InterpFamily} (hg : IsCausalInterpFamily A g)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {M_f : ℝ} (hM_f : 0 ≤ M_f)
    (hf : ∀ x ∈ box01, 0 ≤ f x ∧ f x ≤ M_f) {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : ∀ᶠ N in atTop, IsDuSchemeSolution A f g N (uSeq N)) :
    ∀ᶠ N in atTop, ∀ y ∈ grid01 N, 0 ≤ uSeq N y ∧ uSeq N y ≤ 2 * M_f * dirMaxGeomMean A := by
  filter_upwards [eventually_ge_atTop 1, hsol] with N hN hsolN y hy
  obtain ⟨⟨u₀, hu₀_sol, hu₀_bd⟩, huniq⟩ :=
    exists_unique_duSchemeSolution_of_causal hA hg hM_f hf hN
  rw [huniq (uSeq N) u₀ hsolN hu₀_sol y hy]
  exact hu₀_bd y hy

/-- Automatic convergence of any solution sequence to a causal $Du$-scheme, without assuming an
a priori uniform bound. -/
theorem duScheme_convergesOnGrid_of_causal {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) {g : InterpFamily} (hg : IsCausalInterpFamily A g)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContinuousOn f box01)
    (hf_nonneg : ∀ x ∈ box01, 0 ≤ f x) {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : ∀ᶠ N in atTop, IsDuSchemeSolution A f g N (uSeq N)) :
    ConvergesOnGrid uSeq (valueFunction f) := by
  obtain ⟨M_f, hM_f, hf_bd⟩ := exists_bound_forcing_on_box01 hf hf_nonneg
  have hbd0 := duScheme_bound_of_causal hA hg hM_f hf_bd hsol
  have hM_nn : 0 ≤ 2 * M_f * dirMaxGeomMean A :=
    mul_nonneg (mul_nonneg zero_le_two hM_f) (dirMaxGeomMean_nonneg hA)
  have hbd : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |uSeq N y| ≤ 2 * M_f * dirMaxGeomMean A :=
    hbd0.mono fun N hN y hy ↦ abs_le.mpr ⟨by linarith [(hN y hy).1], (hN y hy).2⟩
  exact duScheme_convergesOnGrid hA hg.isValidInterpFamily hf hf_nonneg hbd hsol

/-- Convergence of the concrete linear-cell $Du$ scheme on any $\ell^r$ direction sphere
($1 \le r \le \infty$). -/
theorem duScheme_linCell_lp_convergesOnGrid {r : ℝ≥0∞} (hr : 1 ≤ r)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContinuousOn f box01)
    (hf_nonneg : ∀ x ∈ box01, 0 ≤ f x) {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : ∀ᶠ N in atTop,
      IsDuSchemeSolution (lpDirectionSphere r 1) f linCellInterp N (uSeq N)) :
    ConvergesOnGrid uSeq (valueFunction f) :=
  duScheme_convergesOnGrid_of_causal (isCompactDirectionSet_lpDirectionSphere hr)
    (linCellInterp_isCausalInterpFamily hr) hf hf_nonneg hsol

/-- Convergence of the explicit $U_1$ scheme (`(eq:u1)`, $A = A_1(1)$, `linCellInterp`). -/
theorem duScheme_linCell_lp1_convergesOnGrid {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f box01) (hf_nonneg : ∀ x ∈ box01, 0 ≤ f x)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : ∀ᶠ N in atTop,
      IsDuSchemeSolution (lpDirectionSphere 1 1) f linCellInterp N (uSeq N)) :
    ConvergesOnGrid uSeq (valueFunction f) :=
  duScheme_linCell_lp_convergesOnGrid le_rfl hf hf_nonneg hsol

/-- Convergence of the explicit $U_\infty$ scheme (`(eq:uinf)`, $A = A_\infty(1)$,
`linCellInterp`). -/
theorem duScheme_linCell_lpTop_convergesOnGrid {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f box01) (hf_nonneg : ∀ x ∈ box01, 0 ≤ f x)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : ∀ᶠ N in atTop,
      IsDuSchemeSolution (lpDirectionSphere ⊤ 1) f linCellInterp N (uSeq N)) :
    ConvergesOnGrid uSeq (valueFunction f) :=
  duScheme_linCell_lp_convergesOnGrid le_top hf hf_nonneg hsol

/-! ### Section 2: General $D(u^2)$-Scheme Domination and Convergence (Theorem 4) -/

/-- Monotonicity of `lowerHalfRelaxed` with respect to eventually dominated grid sequences. -/
theorem lowerHalfRelaxed_mono {uSeq vSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ box01)
    (hbd_u : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |uSeq N y| ≤ M)
    (hbd_v : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |vSeq N y| ≤ M)
    (hle : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, uSeq N y ≤ vSeq N y) :
    lowerHalfRelaxed uSeq x ≤ lowerHalfRelaxed vSeq x := by
  rw [lowerHalfRelaxed_apply, lowerHalfRelaxed_apply, neg_le_neg_iff]
  have hbd_neg_u : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |-uSeq N y| ≤ M :=
    hbd_u.mono fun N hN y hy ↦ by simpa [abs_neg] using hN y hy
  have hbd_neg_v : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |-vSeq N y| ≤ M :=
    hbd_v.mono fun N hN y hy ↦ by simpa [abs_neg] using hN y hy
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlt : upperHalfRelaxed (fun N y ↦ -uSeq N y) x <
      upperHalfRelaxed (fun N y ↦ -uSeq N y) x + ε := by linarith
  rw [upperHalfRelaxed_def] at hlt
  obtain ⟨L, ⟨r, hr, N₀, hL⟩, hL_lt⟩ :=
    exists_lt_of_csInf_lt
      (by
        obtain ⟨N_M, hNM⟩ := eventually_atTop.mp hbd_neg_u
        exact ⟨M, 1, zero_lt_one, N_M, fun N hN y hy _ ↦ (abs_le.mp (hNM N hN y hy)).2⟩)
      hlt
  rw [← upperHalfRelaxed_def] at hL_lt
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hle
  refine (upperHalfRelaxed_le_of_eventually_le hx hbd_neg_v
    ⟨r, hr, max N₀ N₁, fun N hN y hy hdy ↦ ?_⟩).trans hL_lt.le
  have h1 := hN₁ N ((le_max_right _ _).trans hN) y hy
  have h2 := hL N ((le_max_left _ _).trans hN) y hy hdy
  linarith

private lemma lowerHalfRelaxed_eq_of_convergesOnGrid
    {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ}
    (hbd : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |uSeq N y| ≤ M)
    (hu_cont : ContinuousOn u box01) (hconv : ConvergesOnGrid uSeq u)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ box01) :
    u x ≤ lowerHalfRelaxed uSeq x := by
  rw [lowerHalfRelaxed_apply, le_neg]
  rw [convergesOnGrid_iff] at hconv
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hu_cont x hx) (ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hconv (ε / 2) (half_pos hε))
  have hbd_neg : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |-uSeq N y| ≤ M :=
    hbd.mono fun N hN y hy ↦ by simpa [abs_neg] using hN y hy
  refine upperHalfRelaxed_le_of_eventually_le hx hbd_neg ⟨δ, hδ, N₀, fun N hN y hy hdy ↦ ?_⟩
  have hcu := hN₀ N hN y hy
  have hdu := hball (grid01_subset_box01 N hy) hdy
  rw [abs_lt] at hcu
  rw [Real.dist_eq, abs_lt] at hdu
  linarith

/-- Knaster–Tarski comparison: given any non-negative solution $u$ of a $D(u^2)$-scheme for
$g_{\mathrm{sq}}$ and a monotone constant-preserving family $g_{\mathrm{low}} \le g_{\mathrm{sq}}$
on $[0, 1]_{1/N}^2$, there exists a $Du$-scheme solution $\tilde{u}$ for $g_{\mathrm{low}}$ with
$0 \le \tilde{u} \le u$ on $[0, 1]_{1/N}^2$. -/
theorem exists_duSchemeSolution_le_duSq {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) {g_low g_sq : InterpFamily}
    (hg_low_mono : IsMonotoneInterp A g_low) (hg_low_const : IsConstPreservingInterp A g_low)
    (hg_le : ∀ N ≥ 1, ∀ x ∈ gridInterior N, ∀ α ∈ A, ∀ w : EuclideanSpace ℝ (Fin 2) → ℝ,
      (∀ y ∈ grid01 N, 0 ≤ w y) → g_low N x α w ≤ g_sq N x α w)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf_nonneg : ∀ x ∈ box01, 0 ≤ f x)
    {N : ℕ} (hN : 1 ≤ N) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu_nn : ∀ y ∈ grid01 N, 0 ≤ u y) (hu_sol : IsDuSqSchemeSolution A f g_sq N u)
    (hsq_bdd : ∀ x ∈ gridInterior N, BddAbove ((fun α ↦
      gridStep N * f x * Real.sqrt (α 0 * α 1) +
        Real.sqrt ((gridStep N) ^ 2 * (f x) ^ 2 * (α 0 * α 1) + (g_sq N x α u) ^ 2)) '' A)) :
    ∃ uTilde : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsDuSchemeSolution A f g_low N uTilde ∧ ∀ y ∈ grid01 N, 0 ≤ uTilde y ∧ uTilde y ≤ u y := by
  classical
  rw [isDuSqSchemeSolution_iff] at hu_sol
  let u_top : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ if z ∈ gridInterior N then u z else 0
  have htop_nn : ∀ z, 0 ≤ u_top z := fun z ↦ by
    dsimp only [u_top]; split_ifs with hz
    · exact hu_nn z (gridInterior_subset_grid01 N hz)
    · exact le_rfl
  have htop_eq_on_grid : ∀ y ∈ grid01 N, u_top y = u y := fun y hy ↦ by
    have hgu : y ∈ gridBoundary N ∪ gridInterior N := by rwa [← grid01_eq_union N]
    dsimp only [u_top]
    rcases hgu with hbd_y | hint_y
    · have hnot : y ∉ gridInterior N :=
        Set.disjoint_left.mp (disjoint_gridBoundary_gridInterior hN) hbd_y
      split_ifs
      exact (hu_sol.1 y hbd_y).symm
    · split_ifs
      rfl
  let T := duSweepOp A f g_low N
  have hT_mono : ∀ v₁ v₂ : EuclideanSpace ℝ (Fin 2) → ℝ,
      (∀ z, v₁ z ≤ v₂ z) → ∀ z, T v₁ z ≤ T v₂ z := fun v₁ v₂ hv z ↦ by
    dsimp only [T]; rw [duSweepOp_def, duSweepOp_def]
    split_ifs with hz
    · exact duSchemeRhs_mono hA hg_low_mono hg_low_const f hN hz fun y _ ↦ hv y
    · exact le_rfl
  have hT_zero : ∀ z, 0 ≤ T 0 z := fun z ↦ by
    dsimp only [T]; rw [duSweepOp_def]
    split_ifs with hz
    · obtain ⟨α₀, hα₀⟩ := hA.nonempty
      have h0 : 0 ≤ g_low N z α₀ 0 + gridStep N * f z * Real.sqrt (α₀ 0 * α₀ 1) := by
        rw [show (0 : EuclideanSpace ℝ (Fin 2) → ℝ) = fun _ ↦ 0 from rfl,
          isConstPreservingInterp_iff.mp hg_low_const N hN z hz α₀ hα₀ 0]
        exact add_nonneg le_rfl (mul_nonneg (mul_nonneg (gridStep_nonneg N)
          (hf_nonneg z (grid01_subset_box01 N (gridInterior_subset_grid01 N hz))))
          (Real.sqrt_nonneg _))
      rw [duSchemeRhs_def]
      exact h0.trans (le_csSup (duSchemeRhs_bddAbove hA hg_low_mono hg_low_const f hN hz 0)
        ⟨α₀, hα₀, rfl⟩)
    · exact le_rfl
  have hT_top : ∀ z, T u_top z ≤ u_top z := fun z ↦ by
    dsimp only [T]; rw [duSweepOp_def]
    split_ifs with hz
    · have hrhs_le : duSchemeRhs A f g_low N z u_top ≤ duSqSchemeRhs A f g_sq N z u := by
        rw [duSchemeRhs_def, duSqSchemeRhs_def]
        refine csSup_le (hA.nonempty.image _) ?_
        rintro _ ⟨α, hα, rfl⟩
        dsimp only
        have hg_m : g_low N z α u_top ≤ g_low N z α u :=
          isMonotoneInterp_iff.mp hg_low_mono N hN z hz α hα u_top u
            fun y hy ↦ (htop_eq_on_grid y hy).le
        have hg_cmp : g_low N z α u ≤ g_sq N z α u := hg_le N hN z hz α hα u hu_nn
        have hnn := mem_nonnegQuadrant_iff.mp
          ((isAdmissibleDirectionSet_iff.mp (isCompactDirectionSet_iff.mp hA).1).1 hα)
        have hsq_rad : (g_sq N z α u) ^ 2 ≤
            (gridStep N) ^ 2 * (f z) ^ 2 * (α 0 * α 1) + (g_sq N z α u) ^ 2 := by
          have : 0 ≤ (gridStep N) ^ 2 * (f z) ^ 2 * (α 0 * α 1) := by
            have := mul_nonneg hnn.1 hnn.2; positivity
          linarith
        have hgsq_le : g_sq N z α u ≤
            Real.sqrt ((gridStep N) ^ 2 * (f z) ^ 2 * (α 0 * α 1) + (g_sq N z α u) ^ 2) :=
          (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt hsq_rad))
        have hterm : g_low N z α u_top + gridStep N * f z * Real.sqrt (α 0 * α 1) ≤
            gridStep N * f z * Real.sqrt (α 0 * α 1) +
              Real.sqrt ((gridStep N) ^ 2 * (f z) ^ 2 * (α 0 * α 1) + (g_sq N z α u) ^ 2) := by
          linarith
        exact hterm.trans (le_csSup (hsq_bdd z hz) ⟨α, hα, rfl⟩)
      have htop_z : u_top z = u z := by dsimp only [u_top]; split_ifs; rfl
      rw [htop_z, hu_sol.2 z hz]
      exact hrhs_le
    · have htop_z : u_top z = 0 := by dsimp only [u_top]; split_ifs; rfl
      rw [htop_z]
  let S : Set (EuclideanSpace ℝ (Fin 2) → ℝ) :=
    {w | (∀ z, 0 ≤ w z ∧ w z ≤ u_top z) ∧ ∀ z, T w z ≤ w z}
  have htop_mem : u_top ∈ S := ⟨fun z ↦ ⟨htop_nn z, le_rfl⟩, hT_top⟩
  let u_star : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ sInf ((fun w ↦ w z) '' S)
  have hne_z : ∀ z, ((fun w : EuclideanSpace ℝ (Fin 2) → ℝ ↦ w z) '' S).Nonempty :=
    fun z ↦ ⟨u_top z, u_top, htop_mem, rfl⟩
  have hbb_z : ∀ z, BddBelow ((fun w : EuclideanSpace ℝ (Fin 2) → ℝ ↦ w z) '' S) :=
    fun z ↦ ⟨0, by rintro _ ⟨w, hw, rfl⟩; exact (hw.1 z).1⟩
  have hustar_le : ∀ w ∈ S, ∀ z, u_star z ≤ w z :=
    fun w hw z ↦ csInf_le (hbb_z z) ⟨w, hw, rfl⟩
  have hustar_bd : ∀ z, 0 ≤ u_star z ∧ u_star z ≤ u_top z := fun z ↦
    ⟨le_csInf (hne_z z) (by rintro _ ⟨w, hw, rfl⟩; exact (hw.1 z).1), hustar_le u_top htop_mem z⟩
  have hT_ustar_le : ∀ z, T u_star z ≤ u_star z := fun z ↦
    le_csInf (hne_z z) (by
      rintro _ ⟨w, hw, rfl⟩
      exact (hT_mono u_star w (hustar_le w hw) z).trans (hw.2 z))
  have hT_ustar_mem : T u_star ∈ S :=
    ⟨fun z ↦ ⟨(hT_zero z).trans (hT_mono 0 u_star (fun w ↦ (hustar_bd w).1) z),
      (hT_ustar_le z).trans (hustar_bd z).2⟩, hT_mono (T u_star) u_star hT_ustar_le⟩
  have hfix : ∀ z, T u_star z = u_star z := fun z ↦
    le_antisymm (hT_ustar_le z) (hustar_le (T u_star) hT_ustar_mem z)
  refine ⟨u_star, isDuSchemeSolution_iff.mpr ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩, fun y hy ↦ ?_⟩
  · have hnot : x ∉ gridInterior N :=
      Set.disjoint_left.mp (disjoint_gridBoundary_gridInterior hN) hx
    have := hfix x
    simpa [T, duSweepOp_def, hnot] using this.symm
  · have := hfix x
    simpa [T, duSweepOp_def, hx] using this.symm
  · exact ⟨(hustar_bd y).1, (hustar_bd y).2.trans_eq (htop_eq_on_grid y hy)⟩

/-- Positive-locus Barles–Souganidis subsolution consistency for $u$-interpolated
$D(u^2)$-schemes: wherever $\overline{u}(x_0) > 0$ in $(0, 1]^2$, $\overline{u}$ satisfies the
smooth HJB subsolution inequality. -/
theorem duSqScheme_upperHalfRelaxed_subsolution_pos {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) {g : InterpFamily} (hg : IsValidInterpFamily A g)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContinuousOn f box01)
    (hf_nonneg : ∀ x ∈ box01, 0 ≤ f x) {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ}
    (hbd : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, 0 ≤ uSeq N y ∧ uSeq N y ≤ M)
    (hsol : ∀ᶠ N in atTop, IsDuSqSchemeSolution A f g N (uSeq N)) :
    ∀ x₀ ∈ hjbDomain, 0 < upperHalfRelaxed uSeq x₀ → ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ →
        TauCeti.PDE.TouchesFromAboveOn hjbDomain (upperHalfRelaxed uSeq) φ x₀ →
          (0 : EReal) ≤ hamiltonianEReal A f x₀ (∇ φ x₀) := by
  intro x₀ hx₀ hx₀_pos φ hφ htouch
  rcases isCompactDirectionSet_iff.mp hA with ⟨_, hA_comp⟩
  rcases isValidInterpFamily_iff.mp hg with ⟨hg_mono, hg_loc, hg_const, hg_sup⟩
  have hbd_abs : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |uSeq N y| ≤ max M 0 :=
    hbd.mono fun N hN y hy ↦ abs_le.mpr
      ⟨by linarith [(hN y hy).1, le_max_right M 0], (hN y hy).2.trans (le_max_left M 0)⟩
  obtain ⟨hψ_cd, hψ_strict, hψ_grad⟩ := strictTouchesFromAbove_add_norm_sq_cInfty hφ htouch
  let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ φ y + ‖y - x₀‖ ^ 2
  have hψ_x0 : ψ x₀ = upperHalfRelaxed uSeq x₀ := by
    have heq := (TauCeti.PDE.touchesFromAboveOn_iff.mp htouch).2.1
    dsimp [ψ]; simp [heq]
  obtain ⟨r, NSeq, ySeq, hr, hN_mono, hy_mem, hy_tend, hξ_tend, hmax⟩ :=
    exists_gridInterior_max_seq_of_strictTouchesFromAbove hbd_abs hψ_cd.continuous hψ_strict
  obtain ⟨C, hC, hloc⟩ := isLocalisedInterp_iff.mp hg_loc
  obtain ⟨ω, hω_m, hω_bd⟩ := isSuperlinearInterp_iff.mp hg_sup ψ hψ_cd 1 zero_lt_one
  let ξSeq : ℕ → ℝ := fun k ↦ uSeq (NSeq k) (ySeq k) - ψ (ySeq k)
  let hSeq : ℕ → ℝ := fun k ↦ gridStep (NSeq k)
  have hh_pos : ∀ k, 0 < hSeq k := fun k ↦ gridStep_pos (hy_mem k).1
  have hh_tend : Tendsto hSeq atTop (𝓝 0) := tendsto_gridStep_atTop.comp hN_mono.tendsto_atTop
  have hCh_tend : Tendsto (fun k ↦ C * hSeq k) atTop (𝓝 0) := by
    simpa using hh_tend.const_mul C
  have hω_tend : Tendsto (fun k ↦ ω (hSeq k)) atTop (𝓝 0) :=
    (isModulusOfContinuity_iff.mp hω_m).2.2.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hh_tend
        (Filter.Eventually.of_forall hh_pos))
  have ht_tend : Tendsto (fun k ↦ uSeq (NSeq k) (ySeq k)) atTop (𝓝 (upperHalfRelaxed uSeq x₀)) := by
    have heq : (fun k ↦ uSeq (NSeq k) (ySeq k)) = fun k ↦ ψ (ySeq k) + ξSeq k := by
      ext k; dsimp [ξSeq]; ring
    rw [heq, ← add_zero (upperHalfRelaxed uSeq x₀), ← hψ_x0]
    exact ((hψ_cd.continuous.tendsto x₀).comp hy_tend).add hξ_tend
  have hev_k : ∀ᶠ k in atTop,
      (∀ y ∈ grid01 (NSeq k), 0 ≤ uSeq (NSeq k) y ∧ uSeq (NSeq k) y ≤ M) ∧
      IsDuSqSchemeSolution A f g (NSeq k) (uSeq (NSeq k)) ∧
      dist (ySeq k) x₀ < r / 2 ∧ C * hSeq k < r / 2 ∧ |ξSeq k| ≤ 1 ∧
      upperHalfRelaxed uSeq x₀ / 2 < uSeq (NSeq k) (ySeq k) := by
    filter_upwards [hN_mono.tendsto_atTop.eventually hbd,
      hN_mono.tendsto_atTop.eventually hsol,
      hy_tend.eventually (Metric.ball_mem_nhds x₀ (half_pos hr)),
      hCh_tend.eventually (Iio_mem_nhds (half_pos hr)),
      hξ_tend.eventually (Metric.ball_mem_nhds 0 zero_lt_one),
      ht_tend.eventually (Ioi_mem_nhds (half_lt_self hx₀_pos))] with k hk1 hk2 hk3 hk4 hk5 hk6
    exact ⟨hk1, hk2, hk3, hk4, (by simpa [Real.dist_eq] using hk5 : |ξSeq k| < 1).le, hk6⟩
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hev_k
  have hex_α : ∀ m : ℕ, ∃ α ∈ A,
      -hSeq (m + k₀) ≤
        ((ψ (ySeq (m + k₀) - hSeq (m + k₀) • α) + ξSeq (m + k₀) +
            ω (hSeq (m + k₀)) * hSeq (m + k₀)) + uSeq (NSeq (m + k₀)) (ySeq (m + k₀))) /
          (2 * uSeq (NSeq (m + k₀)) (ySeq (m + k₀))) *
            ((ψ (ySeq (m + k₀) - hSeq (m + k₀) • α) - ψ (ySeq (m + k₀))) / hSeq (m + k₀) +
              ω (hSeq (m + k₀))) +
          f (ySeq (m + k₀)) * Real.sqrt (α 0 * α 1) := by
    intro m
    let k := m + k₀
    rcases hk₀ k (Nat.le_add_left k₀ m) with ⟨hbd_k, hsol_k, hdy_k, hCh_k, hξ_k, ht_gt⟩
    have hy_int := (hy_mem k).2.1
    have h1N := (hy_mem k).1
    have ht_pos : 0 < uSeq (NSeq k) (ySeq k) := (half_pos hx₀_pos).trans ht_gt
    have hfx_nn : 0 ≤ f (ySeq k) :=
      hf_nonneg (ySeq k) (grid01_subset_box01 _ (gridInterior_subset_grid01 _ hy_int))
    have hM_nn : 0 ≤ max M 0 := le_max_right M 0
    have hg_abs : ∀ α ∈ A, |g (NSeq k) (ySeq k) α (uSeq (NSeq k))| ≤ max M 0 := fun α hα ↦ by
      have hgb := interp_bdd_of_grid01_bdd hg_mono hg_const h1N hy_int hα hbd_k
      rw [abs_of_nonneg hgb.1]; exact hgb.2.trans (le_max_left M 0)
    have hop0 : duSqSchemeOp A f g (NSeq k) (ySeq k) (uSeq (NSeq k) (ySeq k)) (uSeq (NSeq k)) = 0 :=
      (duSqSchemeOp_eq_zero_iff hA f h1N ht_pos hfx_nn (uSeq (NSeq k)) hM_nn hg_abs).mpr
        ((isDuSqSchemeSolution_iff.mp hsol_k).2 (ySeq k) hy_int)
    have hlt_op : -hSeq k <
        duSqSchemeOp A f g (NSeq k) (ySeq k) (uSeq (NSeq k) (ySeq k)) (uSeq (NSeq k)) := by
      rw [hop0]; linarith [hh_pos k]
    rw [duSqSchemeOp_def] at hlt_op
    obtain ⟨_, ⟨α, hα, rfl⟩, hα_gt⟩ := exists_lt_of_lt_csSup (hA.nonempty.image _) hlt_op
    dsimp only at hα_gt
    let w : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ min (uSeq (NSeq k) z) (ψ z + ξSeq k)
    have hg_loc_eq : g (NSeq k) (ySeq k) α (uSeq (NSeq k)) = g (NSeq k) (ySeq k) α w :=
      hloc (NSeq k) h1N (ySeq k) hy_int α hα _ _ fun z hz hdz ↦ by
        have hzr : dist z x₀ ≤ r :=
          ((dist_triangle z (ySeq k) x₀).trans_lt
            ((add_lt_add (hdz.trans hCh_k) hdy_k).trans_eq (add_halves r))).le
        have hm := hmax k z hz hzr
        exact (min_eq_left (by dsimp [ξSeq]; linarith)).symm
    have hg_m : g (NSeq k) (ySeq k) α w ≤ g (NSeq k) (ySeq k) α (fun z ↦ ψ z + ξSeq k) :=
      isMonotoneInterp_iff.mp hg_mono (NSeq k) h1N (ySeq k) hy_int α hα _ _
        fun z _ ↦ min_le_right _ _
    have hsup := hω_bd (NSeq k) h1N (ySeq k) hy_int α hα (ξSeq k) hξ_k
    rw [abs_div, abs_of_pos (hh_pos k), div_le_iff₀ (hh_pos k)] at hsup
    have hg_nn : 0 ≤ g (NSeq k) (ySeq k) α (uSeq (NSeq k)) :=
      (interp_bdd_of_grid01_bdd hg_mono hg_const h1N hy_int hα hbd_k).1
    let B := ψ (ySeq k - hSeq k • α) + ξSeq k + ω (hSeq k) * hSeq k
    have hg_le_B : g (NSeq k) (ySeq k) α (uSeq (NSeq k)) ≤ B := by
      rw [hg_loc_eq]; exact hg_m.trans (by dsimp only [B]; linarith [(abs_le.mp hsup).2])
    have hg_sq_le : (g (NSeq k) (ySeq k) α (uSeq (NSeq k))) ^ 2 ≤ B ^ 2 := by
      nlinarith [hg_nn, hg_le_B]
    have hden_pos : 0 < 2 * uSeq (NSeq k) (ySeq k) * hSeq k :=
      mul_pos (mul_pos zero_lt_two ht_pos) (hh_pos k)
    have hdiv_le : ((g (NSeq k) (ySeq k) α (uSeq (NSeq k))) ^ 2 - (uSeq (NSeq k) (ySeq k)) ^ 2) /
          (2 * uSeq (NSeq k) (ySeq k) * gridStep (NSeq k)) ≤
        (B ^ 2 - (uSeq (NSeq k) (ySeq k)) ^ 2) / (2 * uSeq (NSeq k) (ySeq k) * hSeq k) :=
      div_le_div_of_nonneg_right (by linarith) hden_pos.le
    have hid : (B ^ 2 - (uSeq (NSeq k) (ySeq k)) ^ 2) / (2 * uSeq (NSeq k) (ySeq k) * hSeq k) =
        (B + uSeq (NSeq k) (ySeq k)) / (2 * uSeq (NSeq k) (ySeq k)) *
          ((ψ (ySeq k - hSeq k • α) - ψ (ySeq k)) / hSeq k + ω (hSeq k)) := by
      have hsub_eq : B - uSeq (NSeq k) (ySeq k) =
          (ψ (ySeq k - hSeq k • α) - ψ (ySeq k)) + ω (hSeq k) * hSeq k := by
        dsimp only [B, ξSeq]; ring
      have hsq_diff : B ^ 2 - (uSeq (NSeq k) (ySeq k)) ^ 2 =
          (B + uSeq (NSeq k) (ySeq k)) * (B - uSeq (NSeq k) (ySeq k)) := by ring
      rw [hsq_diff, hsub_eq]; field_simp [ht_pos.ne', (hh_pos k).ne']
    have hstep : -hSeq k ≤ (B + uSeq (NSeq k) (ySeq k)) / (2 * uSeq (NSeq k) (ySeq k)) *
        ((ψ (ySeq k - hSeq k • α) - ψ (ySeq k)) / hSeq k + ω (hSeq k)) +
        f (ySeq k) * Real.sqrt (α 0 * α 1) := by
      have h1 := hα_gt.le.trans (add_le_add hdiv_le le_rfl)
      rwa [hid] at h1
    exact ⟨α, hα, hstep⟩
  choose αSeq hα_mem hα_ineq using hex_α
  obtain ⟨α_star, hα_star, φ_sub, hφ_mono, hα_sub⟩ := hA_comp.tendsto_subseq hα_mem
  let idx : ℕ → ℕ := fun j ↦ φ_sub j + k₀
  have hidx_tend : Tendsto idx atTop atTop :=
    (tendsto_add_atTop_nat k₀).comp hφ_mono.tendsto_atTop
  have hquot_tend := tendsto_backward_diff_quotient_cInfty hψ_cd (hy_tend.comp hidx_tend)
    hα_sub (hh_tend.comp hidx_tend) (fun j ↦ hh_pos (idx j))
  have hshift_tend : Tendsto (fun j ↦ ySeq (idx j) - hSeq (idx j) • αSeq (φ_sub j))
      atTop (𝓝 x₀) := by
    have h0 := (hy_tend.comp hidx_tend).sub ((hh_tend.comp hidx_tend).smul hα_sub)
    simpa [zero_smul, sub_zero] using h0
  have hB_tend : Tendsto (fun j ↦ ψ (ySeq (idx j) - hSeq (idx j) • αSeq (φ_sub j)) +
      ξSeq (idx j) + ω (hSeq (idx j)) * hSeq (idx j)) atTop (𝓝 (upperHalfRelaxed uSeq x₀)) := by
    have h0 := (((hψ_cd.continuous.tendsto x₀).comp hshift_tend).add
      (hξ_tend.comp hidx_tend)).add
      ((hω_tend.comp hidx_tend).mul (hh_tend.comp hidx_tend))
    have heq_lim : φ x₀ + ‖x₀ - x₀‖ ^ 2 + 0 + 0 * 0 = upperHalfRelaxed uSeq x₀ := by
      have h := hψ_x0; dsimp only [ψ] at h; linarith
    exact heq_lim ▸ h0
  have hfac_tend : Tendsto (fun j ↦
      ((ψ (ySeq (idx j) - hSeq (idx j) • αSeq (φ_sub j)) + ξSeq (idx j) +
          ω (hSeq (idx j)) * hSeq (idx j)) + uSeq (NSeq (idx j)) (ySeq (idx j))) /
        (2 * uSeq (NSeq (idx j)) (ySeq (idx j)))) atTop (𝓝 1) := by
    have hdiv := (hB_tend.add (ht_tend.comp hidx_tend)).div
      ((ht_tend.comp hidx_tend).const_mul 2) (by linarith [hx₀_pos])
    have heq1 : (upperHalfRelaxed uSeq x₀ + upperHalfRelaxed uSeq x₀) /
        (2 * upperHalfRelaxed uSeq x₀) = 1 := by
      field_simp [hx₀_pos.ne']; ring
    rwa [heq1] at hdiv
  have hf_tend : Tendsto (fun j ↦ f (ySeq (idx j))) atTop (𝓝 (f x₀)) :=
    (hf x₀ (hjbDomain_subset_box01 hx₀)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hy_tend.comp hidx_tend)
        (Filter.Eventually.of_forall fun j ↦
          grid01_subset_box01 _ (gridInterior_subset_grid01 _ (hy_mem (idx j)).2.1)))
  have hsqrt_tend : Tendsto (fun j ↦ Real.sqrt (αSeq (φ_sub j) 0 * αSeq (φ_sub j) 1)) atTop
      (𝓝 (Real.sqrt (α_star 0 * α_star 1))) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp
      (((continuous_apply_fin2 0).tendsto _ |>.comp hα_sub).mul
        ((continuous_apply_fin2 1).tendsto _ |>.comp hα_sub))
  have hrhs_tend := (hfac_tend.mul (hquot_tend.add (hω_tend.comp hidx_tend))).add
    (hf_tend.mul hsqrt_tend)
  have hlhs_tend : Tendsto (fun j ↦ -hSeq (idx j)) atTop (𝓝 0) := by
    simpa using (hh_tend.comp hidx_tend).neg
  have hlim_ineq := le_of_tendsto_of_tendsto hlhs_tend hrhs_tend
    (Filter.Eventually.of_forall fun j ↦ hα_ineq (φ_sub j))
  rw [add_zero, one_mul, hψ_grad, ← hamiltonianTerm_def] at hlim_ineq
  rw [hamiltonianEReal_def]
  exact (EReal.coe_le_coe_iff.mpr hlim_ineq).trans (le_iSup₂_of_le α_star hα_star le_rfl)

/-- Convergence of general $u$-interpolated $D(u^2)$-based monotone schemes (Theorem 4) under
`IsCompactDirectionSet A` and `IsValidInterpFamily A g`. -/
theorem duSqScheme_convergesOnGrid_of_valid {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) {g : InterpFamily} (hg : IsValidInterpFamily A g)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContinuousOn f box01)
    (hf_nonneg : ∀ x ∈ box01, 0 ≤ f x) {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ}
    (hbd : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, 0 ≤ uSeq N y ∧ uSeq N y ≤ M)
    (hsol : ∀ᶠ N in atTop, IsDuSqSchemeSolution A f g N (uSeq N)) :
    ConvergesOnGrid uSeq (valueFunction f) := by
  classical
  obtain ⟨M_f, hM_f, hf_bd⟩ := exists_bound_forcing_on_box01 hf hf_nonneg
  rcases isValidInterpFamily_iff.mp hg with ⟨hg_mono, _, hg_const, _⟩
  have hbd_abs : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |uSeq N y| ≤ max M 0 :=
    hbd.mono fun N hN y hy ↦ abs_le.mpr
      ⟨by linarith [(hN y hy).1, le_max_right M 0], (hN y hy).2.trans (le_max_left M 0)⟩
  have hvis := valueFunction_isHJBViscositySolution hA hf hf_nonneg
  rcases isHJBViscositySolution_iff.mp hvis with ⟨hu_cont, _, _, hu_sup⟩
  rw [isHJBSupersolution_iff] at hu_sup
  have hbd_inflow : ∀ z ∈ inflowBoundary,
      upperHalfRelaxed uSeq z = 0 ∧ lowerHalfRelaxed uSeq z = 0 :=
    fun z hz ↦ duSqScheme_inflowBoundary_zero hA hg hM_f hf_bd hbd hsol hz
  have hup_le : ∀ x ∈ box01, upperHalfRelaxed uSeq x ≤ valueFunction f x :=
    hjb_comparisonPrinciple_smooth_posSub hA hf (upperSemicontinuousOn_upperHalfRelaxed hbd_abs)
      hu_cont.lowerSemicontinuousOn (fun z hz ↦ valueFunction_nonneg hf hf_nonneg hz)
      (fun z hz ↦ by
        rw [(hbd_inflow z hz).1]
        exact valueFunction_eq_zero_of_mem_inflowBoundary f hz |>.ge)
      (fun x hx hpos φ hφ ht ↦
        duSqScheme_upperHalfRelaxed_subsolution_pos hA hg hf hf_nonneg hbd hsol
          x hx hpos φ (hφ.of_le le_top) ht)
      (fun x hx φ hφ ht ↦ hu_sup x hx φ (hφ.of_le le_top).contDiffAt ht)
  have hex_low : ∀ᶠ N in atTop, ∃ uTilde : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsDuSchemeSolution A f g N uTilde ∧
      ∀ y ∈ grid01 N, 0 ≤ uTilde y ∧ uTilde y ≤ uSeq N y := by
    filter_upwards [eventually_ge_atTop 1, hbd, hsol] with N hN hbdN hsolN
    refine exists_duSchemeSolution_le_duSq hA hg_mono hg_const (fun _ _ _ _ _ _ _ _ ↦ le_rfl)
      hf_nonneg hN (fun y hy ↦ (hbdN y hy).1) hsolN fun x hx ↦ ?_
    refine duSqSchemeRhs_bddAbove_of_abs_le hA f (uSeq N) (le_max_right M 0) (fun α hα ↦ ?_)
      (hf_nonneg x (grid01_subset_box01 N (gridInterior_subset_grid01 N hx)))
    have hgb := interp_bdd_of_grid01_bdd hg_mono hg_const hN hx hα hbdN
    rw [abs_of_nonneg hgb.1]; exact hgb.2.trans (le_max_left M 0)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hex_low
  let uTildeSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun N ↦
    if h : N₀ ≤ N then Classical.choose (hN₀ N h) else 0
  have ht_sol : ∀ᶠ N in atTop, IsDuSchemeSolution A f g N (uTildeSeq N) :=
    eventually_atTop.mpr ⟨N₀, fun N hN ↦ by
      dsimp only [uTildeSeq]; split_ifs with h_if
      · exact (Classical.choose_spec (hN₀ N hN)).1
      · exact absurd hN h_if⟩
  have ht_le : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, uTildeSeq N y ≤ uSeq N y :=
    eventually_atTop.mpr ⟨N₀, fun N hN y hy ↦ by
      dsimp only [uTildeSeq]; split_ifs with h_if
      · exact ((Classical.choose_spec (hN₀ N hN)).2 y hy).2
      · exact absurd hN h_if⟩
  have ht_bd : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |uTildeSeq N y| ≤ max M 0 := by
    filter_upwards [eventually_atTop.mpr ⟨N₀, fun N hN ↦ hN⟩, hbd] with N hN hbdN y hy
    dsimp only [uTildeSeq]; split_ifs with h_if
    · have hs := (Classical.choose_spec (hN₀ N hN)).2 y hy
      exact abs_le.mpr ⟨by linarith [hs.1, le_max_right M 0],
        hs.2.trans ((hbdN y hy).2.trans (le_max_left M 0))⟩
    · exact absurd hN h_if
  have ht_conv : ConvergesOnGrid uTildeSeq (valueFunction f) :=
    duScheme_convergesOnGrid hA hg hf hf_nonneg ht_bd ht_sol
  have hle_lo : ∀ x ∈ box01, valueFunction f x ≤ lowerHalfRelaxed uSeq x := fun x hx ↦
    (lowerHalfRelaxed_eq_of_convergesOnGrid ht_bd hu_cont ht_conv hx).trans
      (lowerHalfRelaxed_mono hx ht_bd hbd_abs ht_le)
  exact convergesOnGrid_of_halfRelaxed_sandwich hbd_abs hu_cont
    fun x hx ↦ ⟨hup_le x hx, hle_lo x hx⟩

/-- Automatic convergence of any solution sequence to a causal $u$-interpolated $D(u^2)$-scheme,
without assuming an a priori uniform bound. -/
theorem duSqScheme_convergesOnGrid_of_causal {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) {g : InterpFamily} (hg : IsCausalInterpFamily A g)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContinuousOn f box01)
    (hf_nonneg : ∀ x ∈ box01, 0 ≤ f x) {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : ∀ᶠ N in atTop, IsDuSqSchemeSolution A f g N (uSeq N)) :
    ConvergesOnGrid uSeq (valueFunction f) := by
  obtain ⟨M_f, hM_f, hf_bd⟩ := exists_bound_forcing_on_box01 hf hf_nonneg
  have hbd : ∀ᶠ N in atTop, ∀ y ∈ grid01 N,
      0 ≤ uSeq N y ∧ uSeq N y ≤ 4 * M_f * dirMaxGeomMean A := by
    filter_upwards [eventually_ge_atTop 1, hsol] with N hN hsolN y hy
    obtain ⟨⟨u₀, hu₀_sol, hu₀_bd⟩, huniq⟩ :=
      exists_unique_duSqSchemeSolution_of_causal hA hg hM_f hf_bd hN
    rw [huniq (uSeq N) u₀ hsolN hu₀_sol y hy]
    exact hu₀_bd y hy
  exact duSqScheme_convergesOnGrid_of_valid hA hg.isValidInterpFamily hf hf_nonneg hbd hsol

/-! ### Section 3: $v = u^2$-Interpolated (`quadSqrtInterp`) Schemes and $V_1, V_\infty$ -/

/-- Positive-locus Barles–Souganidis subsolution consistency for $v = u^2$-interpolated
$D(u^2)$-schemes (`quadSqrtInterp G`). -/
theorem duSqScheme_quadInterp_upperHalfRelaxed_subsolution_pos
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : IsCompactDirectionSet A)
    {G : InterpFamily} (hG : IsValidInterpFamily A G)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContinuousOn f box01)
    (hf_nonneg : ∀ x ∈ box01, 0 ≤ f x) {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ}
    (hbd : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, 0 ≤ uSeq N y ∧ uSeq N y ≤ M)
    (hsol : ∀ᶠ N in atTop, IsDuSqSchemeSolution A f (quadSqrtInterp G) N (uSeq N)) :
    ∀ x₀ ∈ hjbDomain, 0 < upperHalfRelaxed uSeq x₀ → ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ →
        TauCeti.PDE.TouchesFromAboveOn hjbDomain (upperHalfRelaxed uSeq) φ x₀ →
          (0 : EReal) ≤ hamiltonianEReal A f x₀ (∇ φ x₀) := by
  intro x₀ hx₀ hx₀_pos φ hφ htouch
  rcases isCompactDirectionSet_iff.mp hA with ⟨_, hA_comp⟩
  rcases isValidInterpFamily_iff.mp hG with ⟨hG_mono, hG_loc, hG_const, hG_sup⟩
  let vSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun N y ↦ (uSeq N y) ^ 2
  have hM_nn : 0 ≤ max M 0 := le_max_right M 0
  have hbd_v : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |vSeq N y| ≤ (max M 0) ^ 2 :=
    hbd.mono fun N hN y hy ↦ by
      dsimp only [vSeq]; rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hN y hy).1 ((hN y hy).2.trans (le_max_left M 0)) 2
  obtain ⟨hψ₁_cd, hψ₁_strict, hψ₁_grad⟩ :=
    strictTouchesFromAbove_add_norm_sq_cInfty hφ htouch
  let ψ₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ φ y + ‖y - x₀‖ ^ 2
  let ψ₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (ψ₁ y) ^ 2
  have hψ₁_x0 : ψ₁ x₀ = upperHalfRelaxed uSeq x₀ := by
    have heq := (TauCeti.PDE.touchesFromAboveOn_iff.mp htouch).2.1
    dsimp [ψ₁]; simp [heq]
  have hψ₂_cd : ContDiff ℝ (⊤ : ℕ∞) ψ₂ := hψ₁_cd.pow 2
  have hψ₂_grad : ∇ ψ₂ x₀ = (2 * upperHalfRelaxed uSeq x₀) • ∇ φ x₀ := by
    have h1 := hasGradientAt_iff_hasFDerivAt.mp (hψ₁_cd.differentiable (by simp) x₀).hasGradientAt
    have h2 : HasFDerivAt ψ₂
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) ((2 * ψ₁ x₀) • ∇ ψ₁ x₀)) x₀ := by
      change HasFDerivAt (fun y ↦ (ψ₁ y) ^ 2) _ x₀
      convert h1.pow 2 using 1
      ext v
      simp only [smul_apply, nsmul_eq_mul, InnerProductSpace.toDual_apply_apply, smul_eq_mul,
        real_inner_smul_left]; ring
    rw [(hasGradientAt_iff_hasFDerivAt.mpr h2).gradient, hψ₁_grad, hψ₁_x0]
  have hψ₂_strict :
      TauCeti.PDE.StrictTouchesFromAboveOn hjbDomain (upperHalfRelaxed vSeq) ψ₂ x₀ := by
    rw [TauCeti.PDE.strictTouchesFromAboveOn_iff] at hψ₁_strict ⊢
    rcases hψ₁_strict with ⟨hx₀_hjb, _, hstrict₁⟩
    have hv_x0 : upperHalfRelaxed vSeq x₀ = ψ₂ x₀ := by
      dsimp only [ψ₂]
      rw [(upperHalfRelaxed_sq_eq (hjbDomain_subset_box01 hx₀_hjb) hbd).2, hψ₁_x0]
    refine ⟨hx₀_hjb, hv_x0, ?_⟩
    have hψ₁_pos0 : 0 < ψ₁ x₀ := hψ₁_x0.symm ▸ hx₀_pos
    have hψ₁_pos : ∀ᶠ y in 𝓝 x₀, 0 < ψ₁ y :=
      (hψ₁_cd.continuous.tendsto x₀).eventually (Ioi_mem_nhds hψ₁_pos0)
    filter_upwards [hstrict₁, nhdsWithin_le_nhds hψ₁_pos,
      eventually_mem_nhdsWithin] with y hy_lt hy_pos hy_hjb hy_ne
    have hy_box := hjbDomain_subset_box01 hy_hjb
    have hsq := upperHalfRelaxed_sq_eq hy_box hbd
    rw [hsq.2]
    have hlt_y := hy_lt hy_ne
    dsimp only [ψ₂]
    nlinarith [hsq.1]
  obtain ⟨r, NSeq, ySeq, hr, hN_mono, hy_mem, hy_tend, hξ_tend, hmax⟩ :=
    exists_gridInterior_max_seq_of_strictTouchesFromAbove hbd_v hψ₂_cd.continuous hψ₂_strict
  obtain ⟨C, hC, hloc⟩ := isLocalisedInterp_iff.mp hG_loc
  obtain ⟨ω, hω_m, hω_bd⟩ := isSuperlinearInterp_iff.mp hG_sup ψ₂ hψ₂_cd 1 zero_lt_one
  let ξSeq : ℕ → ℝ := fun k ↦ vSeq (NSeq k) (ySeq k) - ψ₂ (ySeq k)
  let hSeq : ℕ → ℝ := fun k ↦ gridStep (NSeq k)
  have hh_pos : ∀ k, 0 < hSeq k := fun k ↦ gridStep_pos (hy_mem k).1
  have hh_tend : Tendsto hSeq atTop (𝓝 0) := tendsto_gridStep_atTop.comp hN_mono.tendsto_atTop
  have hCh_tend : Tendsto (fun k ↦ C * hSeq k) atTop (𝓝 0) := by
    simpa using hh_tend.const_mul C
  have hω_tend : Tendsto (fun k ↦ ω (hSeq k)) atTop (𝓝 0) :=
    (isModulusOfContinuity_iff.mp hω_m).2.2.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hh_tend
        (Filter.Eventually.of_forall hh_pos))
  have hv_tend : Tendsto (fun k ↦ vSeq (NSeq k) (ySeq k)) atTop
      (𝓝 ((upperHalfRelaxed uSeq x₀) ^ 2)) := by
    have heq : (fun k ↦ vSeq (NSeq k) (ySeq k)) = fun k ↦ ψ₂ (ySeq k) + ξSeq k := by
      ext k; dsimp [ξSeq]; ring
    have hψ₂_x0 : ψ₂ x₀ = (upperHalfRelaxed uSeq x₀) ^ 2 := by dsimp [ψ₂]; rw [hψ₁_x0]
    rw [heq, ← add_zero ((upperHalfRelaxed uSeq x₀) ^ 2), ← hψ₂_x0]
    exact ((hψ₂_cd.continuous.tendsto x₀).comp hy_tend).add hξ_tend
  have ht_tend : Tendsto (fun k ↦ uSeq (NSeq k) (ySeq k)) atTop (𝓝 (upperHalfRelaxed uSeq x₀)) := by
    have hsqrt_tend := (Real.continuous_sqrt.tendsto _).comp hv_tend
    rw [Real.sqrt_sq hx₀_pos.le] at hsqrt_tend
    refine hsqrt_tend.congr' ?_
    filter_upwards [hN_mono.tendsto_atTop.eventually hbd] with k hk
    exact Real.sqrt_sq (hk (ySeq k) (gridInterior_subset_grid01 _ (hy_mem k).2.1)).1
  have hev_k : ∀ᶠ k in atTop,
      (∀ y ∈ grid01 (NSeq k), 0 ≤ uSeq (NSeq k) y ∧ uSeq (NSeq k) y ≤ M) ∧
      IsDuSqSchemeSolution A f (quadSqrtInterp G) (NSeq k) (uSeq (NSeq k)) ∧
      dist (ySeq k) x₀ < r / 2 ∧ C * hSeq k < r / 2 ∧ |ξSeq k| ≤ 1 ∧
      upperHalfRelaxed uSeq x₀ / 2 < uSeq (NSeq k) (ySeq k) := by
    filter_upwards [hN_mono.tendsto_atTop.eventually hbd,
      hN_mono.tendsto_atTop.eventually hsol,
      hy_tend.eventually (Metric.ball_mem_nhds x₀ (half_pos hr)),
      hCh_tend.eventually (Iio_mem_nhds (half_pos hr)),
      hξ_tend.eventually (Metric.ball_mem_nhds 0 zero_lt_one),
      ht_tend.eventually (Ioi_mem_nhds (half_lt_self hx₀_pos))] with k hk1 hk2 hk3 hk4 hk5 hk6
    exact ⟨hk1, hk2, hk3, hk4, (by simpa [Real.dist_eq] using hk5 : |ξSeq k| < 1).le, hk6⟩
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hev_k
  have hex_α : ∀ m : ℕ, ∃ α ∈ A,
      -hSeq (m + k₀) ≤
        (1 / (2 * uSeq (NSeq (m + k₀)) (ySeq (m + k₀)))) *
          ((ψ₂ (ySeq (m + k₀) - hSeq (m + k₀) • α) - ψ₂ (ySeq (m + k₀))) / hSeq (m + k₀) +
            ω (hSeq (m + k₀))) +
          f (ySeq (m + k₀)) * Real.sqrt (α 0 * α 1) := by
    intro m
    let k := m + k₀
    rcases hk₀ k (Nat.le_add_left k₀ m) with ⟨hbd_k, hsol_k, hdy_k, hCh_k, hξ_k, ht_gt⟩
    have hy_int := (hy_mem k).2.1
    have h1N := (hy_mem k).1
    have ht_pos : 0 < uSeq (NSeq k) (ySeq k) := (half_pos hx₀_pos).trans ht_gt
    have hfx_nn : 0 ≤ f (ySeq k) :=
      hf_nonneg (ySeq k) (grid01_subset_box01 _ (gridInterior_subset_grid01 _ hy_int))
    have hq_abs : ∀ α ∈ A, |quadSqrtInterp G (NSeq k) (ySeq k) α (uSeq (NSeq k))| ≤ max M 0 := by
      intro α hα
      have hv_bd : ∀ z ∈ grid01 (NSeq k), 0 ≤ vSeq (NSeq k) z ∧ vSeq (NSeq k) z ≤ (max M 0) ^ 2 :=
        fun z hz ↦ ⟨sq_nonneg _,
          pow_le_pow_left₀ (hbd_k z hz).1 ((hbd_k z hz).2.trans (le_max_left M 0)) 2⟩
      have hGb := interp_bdd_of_grid01_bdd hG_mono hG_const h1N hy_int hα hv_bd
      rw [quadSqrtInterp_def, max_eq_left hGb.1, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (Real.sqrt_le_sqrt hGb.2).trans_eq (Real.sqrt_sq hM_nn)
    have hop0 : duSqSchemeOp A f (quadSqrtInterp G) (NSeq k) (ySeq k)
        (uSeq (NSeq k) (ySeq k)) (uSeq (NSeq k)) = 0 :=
      (duSqSchemeOp_eq_zero_iff hA f h1N ht_pos hfx_nn (uSeq (NSeq k)) hM_nn hq_abs).mpr
        ((isDuSqSchemeSolution_iff.mp hsol_k).2 (ySeq k) hy_int)
    have hlt_op : -hSeq k <
        duSqSchemeOp A f (quadSqrtInterp G) (NSeq k) (ySeq k) (uSeq (NSeq k) (ySeq k))
          (uSeq (NSeq k)) := by
      rw [hop0]; linarith [hh_pos k]
    rw [duSqSchemeOp_def] at hlt_op
    obtain ⟨_, ⟨α, hα, rfl⟩, hα_gt⟩ := exists_lt_of_lt_csSup (hA.nonempty.image _) hlt_op
    dsimp only at hα_gt
    let w : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ min (vSeq (NSeq k) z) (ψ₂ z + ξSeq k)
    have hG_loc_eq : G (NSeq k) (ySeq k) α (vSeq (NSeq k)) = G (NSeq k) (ySeq k) α w :=
      hloc (NSeq k) h1N (ySeq k) hy_int α hα _ _ fun z hz hdz ↦ by
        have hzr : dist z x₀ ≤ r :=
          ((dist_triangle z (ySeq k) x₀).trans_lt
            ((add_lt_add (hdz.trans hCh_k) hdy_k).trans_eq (add_halves r))).le
        have hm := hmax k z hz hzr
        exact (min_eq_left (by dsimp [ξSeq]; linarith)).symm
    have hG_m : G (NSeq k) (ySeq k) α w ≤ G (NSeq k) (ySeq k) α (fun z ↦ ψ₂ z + ξSeq k) :=
      isMonotoneInterp_iff.mp hG_mono (NSeq k) h1N (ySeq k) hy_int α hα _ _
        fun z _ ↦ min_le_right _ _
    have hsup := hω_bd (NSeq k) h1N (ySeq k) hy_int α hα (ξSeq k) hξ_k
    rw [abs_div, abs_of_pos (hh_pos k), div_le_iff₀ (hh_pos k)] at hsup
    have hq_sq := quadSqrtInterp_sq_of_nonneg hG_mono hG_const h1N hy_int hα (uSeq (NSeq k))
    have hG_le : (quadSqrtInterp G (NSeq k) (ySeq k) α (uSeq (NSeq k))) ^ 2 -
          (uSeq (NSeq k) (ySeq k)) ^ 2 ≤
        (ψ₂ (ySeq k - hSeq k • α) - ψ₂ (ySeq k)) + ω (hSeq k) * hSeq k := by
      change (quadSqrtInterp G (NSeq k) (ySeq k) α (uSeq (NSeq k))) ^ 2 - vSeq (NSeq k) (ySeq k) ≤ _
      have hv_eq : vSeq (NSeq k) (ySeq k) = ψ₂ (ySeq k) + ξSeq k := by dsimp [ξSeq]; ring
      rw [hq_sq]
      change G (NSeq k) (ySeq k) α (vSeq (NSeq k)) - vSeq (NSeq k) (ySeq k) ≤ _
      rw [hG_loc_eq, hv_eq]
      linarith [(abs_le.mp hsup).2]
    have hden_pos : 0 < 2 * uSeq (NSeq k) (ySeq k) * hSeq k :=
      mul_pos (mul_pos zero_lt_two ht_pos) (hh_pos k)
    have hdiv_le : ((quadSqrtInterp G (NSeq k) (ySeq k) α (uSeq (NSeq k))) ^ 2 -
            (uSeq (NSeq k) (ySeq k)) ^ 2) /
          (2 * uSeq (NSeq k) (ySeq k) * gridStep (NSeq k)) ≤
        (1 / (2 * uSeq (NSeq k) (ySeq k))) *
          ((ψ₂ (ySeq k - hSeq k • α) - ψ₂ (ySeq k)) / hSeq k + ω (hSeq k)) := by
      refine (div_le_div_of_nonneg_right hG_le hden_pos.le).trans_eq ?_
      change ((ψ₂ (ySeq k - hSeq k • α) - ψ₂ (ySeq k)) + ω (hSeq k) * hSeq k) /
          (2 * uSeq (NSeq k) (ySeq k) * hSeq k) = _
      field_simp [ht_pos.ne', (hh_pos k).ne']
    have hstep : -hSeq k ≤ (1 / (2 * uSeq (NSeq k) (ySeq k))) *
        ((ψ₂ (ySeq k - hSeq k • α) - ψ₂ (ySeq k)) / hSeq k + ω (hSeq k)) +
        f (ySeq k) * Real.sqrt (α 0 * α 1) :=
      hα_gt.le.trans (add_le_add hdiv_le le_rfl)
    exact ⟨α, hα, hstep⟩
  choose αSeq hα_mem hα_ineq using hex_α
  obtain ⟨α_star, hα_star, φ_sub, hφ_mono, hα_sub⟩ := hA_comp.tendsto_subseq hα_mem
  let idx : ℕ → ℕ := fun j ↦ φ_sub j + k₀
  have hidx_tend : Tendsto idx atTop atTop :=
    (tendsto_add_atTop_nat k₀).comp hφ_mono.tendsto_atTop
  have hquot_tend := tendsto_backward_diff_quotient_cInfty hψ₂_cd (hy_tend.comp hidx_tend)
    hα_sub (hh_tend.comp hidx_tend) (fun j ↦ hh_pos (idx j))
  have hinv_tend : Tendsto (fun j ↦ 1 / (2 * uSeq (NSeq (idx j)) (ySeq (idx j)))) atTop
      (𝓝 (1 / (2 * upperHalfRelaxed uSeq x₀))) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div ((ht_tend.comp hidx_tend).const_mul 2)
      (by linarith [hx₀_pos])
  have hf_tend : Tendsto (fun j ↦ f (ySeq (idx j))) atTop (𝓝 (f x₀)) :=
    (hf x₀ (hjbDomain_subset_box01 hx₀)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hy_tend.comp hidx_tend)
        (Filter.Eventually.of_forall fun j ↦
          grid01_subset_box01 _ (gridInterior_subset_grid01 _ (hy_mem (idx j)).2.1)))
  have hsqrt_tend : Tendsto (fun j ↦ Real.sqrt (αSeq (φ_sub j) 0 * αSeq (φ_sub j) 1)) atTop
      (𝓝 (Real.sqrt (α_star 0 * α_star 1))) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp
      (((continuous_apply_fin2 0).tendsto _ |>.comp hα_sub).mul
        ((continuous_apply_fin2 1).tendsto _ |>.comp hα_sub))
  have hrhs_tend := (hinv_tend.mul (hquot_tend.add (hω_tend.comp hidx_tend))).add
    (hf_tend.mul hsqrt_tend)
  have hlhs_tend : Tendsto (fun j ↦ -hSeq (idx j)) atTop (𝓝 0) := by
    simpa using (hh_tend.comp hidx_tend).neg
  have hlim_ineq := le_of_tendsto_of_tendsto hlhs_tend hrhs_tend
    (Filter.Eventually.of_forall fun j ↦ hα_ineq (φ_sub j))
  rw [add_zero, hψ₂_grad, real_inner_smul_left] at hlim_ineq
  have hcancel : 1 / (2 * upperHalfRelaxed uSeq x₀) *
      -(2 * upperHalfRelaxed uSeq x₀ * ⟪∇ φ x₀, α_star⟫_ℝ) = -⟪∇ φ x₀, α_star⟫_ℝ := by
    field_simp [hx₀_pos.ne']
  rw [hcancel, ← hamiltonianTerm_def] at hlim_ineq
  rw [hamiltonianEReal_def]
  exact (EReal.coe_le_coe_iff.mpr hlim_ineq).trans (le_iSup₂_of_le α_star hα_star le_rfl)

/-- General convergence of $v = u^2$-interpolated $D(u^2)$-schemes (`quadSqrtInterp G`) whenever
a valid lower family `g_low ≤ quadSqrtInterp G` exists on non-negative grid functions. -/
theorem duSqScheme_quadInterp_convergesOnGrid_of_lower
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : IsCompactDirectionSet A)
    {G g_low : InterpFamily} (hG : IsValidInterpFamily A G)
    (hg_low : IsValidInterpFamily A g_low)
    (hg_le : ∀ N ≥ 1, ∀ x ∈ gridInterior N, ∀ α ∈ A, ∀ w : EuclideanSpace ℝ (Fin 2) → ℝ,
      (∀ y ∈ grid01 N, 0 ≤ w y) → g_low N x α w ≤ quadSqrtInterp G N x α w)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContinuousOn f box01)
    (hf_nonneg : ∀ x ∈ box01, 0 ≤ f x) {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ}
    (hbd : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, 0 ≤ uSeq N y ∧ uSeq N y ≤ M)
    (hsol : ∀ᶠ N in atTop, IsDuSqSchemeSolution A f (quadSqrtInterp G) N (uSeq N)) :
    ConvergesOnGrid uSeq (valueFunction f) := by
  classical
  obtain ⟨M_f, hM_f, hf_bd⟩ := exists_bound_forcing_on_box01 hf hf_nonneg
  rcases isValidInterpFamily_iff.mp hG with ⟨hG_mono, _, hG_const, _⟩
  rcases isValidInterpFamily_iff.mp hg_low with ⟨hg_mono, _, hg_const, _⟩
  have hbd_abs : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |uSeq N y| ≤ max M 0 :=
    hbd.mono fun N hN y hy ↦ abs_le.mpr
      ⟨by linarith [(hN y hy).1, le_max_right M 0], (hN y hy).2.trans (le_max_left M 0)⟩
  have hvis := valueFunction_isHJBViscositySolution hA hf hf_nonneg
  rcases isHJBViscositySolution_iff.mp hvis with ⟨hu_cont, _, _, hu_sup⟩
  rw [isHJBSupersolution_iff] at hu_sup
  have hbd_inflow : ∀ z ∈ inflowBoundary,
      upperHalfRelaxed uSeq z = 0 ∧ lowerHalfRelaxed uSeq z = 0 :=
    fun z hz ↦ duSqScheme_quadInterp_inflowBoundary_zero hA hG hM_f hf_bd hbd hsol hz
  have hup_le : ∀ x ∈ box01, upperHalfRelaxed uSeq x ≤ valueFunction f x :=
    hjb_comparisonPrinciple_smooth_posSub hA hf (upperSemicontinuousOn_upperHalfRelaxed hbd_abs)
      hu_cont.lowerSemicontinuousOn (fun z hz ↦ valueFunction_nonneg hf hf_nonneg hz)
      (fun z hz ↦ by
        rw [(hbd_inflow z hz).1]
        exact valueFunction_eq_zero_of_mem_inflowBoundary f hz |>.ge)
      (fun x hx hpos φ hφ ht ↦
        duSqScheme_quadInterp_upperHalfRelaxed_subsolution_pos hA hG hf hf_nonneg hbd hsol
          x hx hpos φ (hφ.of_le le_top) ht)
      (fun x hx φ hφ ht ↦ hu_sup x hx φ (hφ.of_le le_top).contDiffAt ht)
  have hex_low : ∀ᶠ N in atTop, ∃ uTilde : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsDuSchemeSolution A f g_low N uTilde ∧
      ∀ y ∈ grid01 N, 0 ≤ uTilde y ∧ uTilde y ≤ uSeq N y := by
    filter_upwards [eventually_ge_atTop 1, hbd, hsol] with N hN hbdN hsolN
    refine exists_duSchemeSolution_le_duSq hA hg_mono hg_const hg_le hf_nonneg hN
      (fun y hy ↦ (hbdN y hy).1) hsolN fun x hx ↦ ?_
    refine duSqSchemeRhs_bddAbove_of_abs_le hA f (uSeq N) (le_max_right M 0) (fun α hα ↦ ?_)
      (hf_nonneg x (grid01_subset_box01 N (gridInterior_subset_grid01 N hx)))
    have hv_bd : ∀ z ∈ grid01 N, 0 ≤ (uSeq N z) ^ 2 ∧ (uSeq N z) ^ 2 ≤ (max M 0) ^ 2 :=
      fun z hz ↦ ⟨sq_nonneg _, pow_le_pow_left₀ (hbdN z hz).1 ((hbdN z hz).2.trans
        (le_max_left M 0)) 2⟩
    have hGb := interp_bdd_of_grid01_bdd hG_mono hG_const hN hx hα hv_bd
    rw [quadSqrtInterp_def, max_eq_left hGb.1, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_sqrt hGb.2).trans_eq (Real.sqrt_sq (le_max_right M 0))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hex_low
  let uTildeSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun N ↦
    if h : N₀ ≤ N then Classical.choose (hN₀ N h) else 0
  have ht_sol : ∀ᶠ N in atTop, IsDuSchemeSolution A f g_low N (uTildeSeq N) :=
    eventually_atTop.mpr ⟨N₀, fun N hN ↦ by
      dsimp only [uTildeSeq]; split_ifs with h_if
      · exact (Classical.choose_spec (hN₀ N hN)).1
      · exact absurd hN h_if⟩
  have ht_le : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, uTildeSeq N y ≤ uSeq N y :=
    eventually_atTop.mpr ⟨N₀, fun N hN y hy ↦ by
      dsimp only [uTildeSeq]; split_ifs with h_if
      · exact ((Classical.choose_spec (hN₀ N hN)).2 y hy).2
      · exact absurd hN h_if⟩
  have ht_bd : ∀ᶠ N in atTop, ∀ y ∈ grid01 N, |uTildeSeq N y| ≤ max M 0 := by
    filter_upwards [eventually_atTop.mpr ⟨N₀, fun N hN ↦ hN⟩, hbd] with N hN hbdN y hy
    dsimp only [uTildeSeq]; split_ifs with h_if
    · have hs := (Classical.choose_spec (hN₀ N hN)).2 y hy
      exact abs_le.mpr ⟨by linarith [hs.1, le_max_right M 0],
        hs.2.trans ((hbdN y hy).2.trans (le_max_left M 0))⟩
    · exact absurd hN h_if
  have ht_conv : ConvergesOnGrid uTildeSeq (valueFunction f) :=
    duScheme_convergesOnGrid hA hg_low hf hf_nonneg ht_bd ht_sol
  have hle_lo : ∀ x ∈ box01, valueFunction f x ≤ lowerHalfRelaxed uSeq x := fun x hx ↦
    (lowerHalfRelaxed_eq_of_convergesOnGrid ht_bd hu_cont ht_conv hx).trans
      (lowerHalfRelaxed_mono hx ht_bd hbd_abs ht_le)
  exact convergesOnGrid_of_halfRelaxed_sandwich hbd_abs hu_cont
    fun x hx ↦ ⟨hup_le x hx, hle_lo x hx⟩

/-- Convergence of any causal $v = u^2$-interpolated $D(u^2)$ scheme (`quadSqrtInterp G`)
dominated by a causal lower family $g_{\mathrm{low}} \le \sqrt{G(\cdot^2)}$. -/
theorem duSqScheme_quadInterp_convergesOnGrid {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) {G g_low : InterpFamily} (hG : IsCausalInterpFamily A G)
    (hg_low : IsCausalInterpFamily A g_low)
    (hg_le : ∀ N ≥ 1, ∀ x ∈ gridInterior N, ∀ α ∈ A, ∀ w : EuclideanSpace ℝ (Fin 2) → ℝ,
      (∀ y ∈ grid01 N, 0 ≤ w y) → g_low N x α w ≤ quadSqrtInterp G N x α w)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContinuousOn f box01)
    (hf_nonneg : ∀ x ∈ box01, 0 ≤ f x) {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : ∀ᶠ N in atTop, IsDuSqSchemeSolution A f (quadSqrtInterp G) N (uSeq N)) :
    ConvergesOnGrid uSeq (valueFunction f) := by
  obtain ⟨M_f, hM_f, hf_bd⟩ := exists_bound_forcing_on_box01 hf hf_nonneg
  have hbd : ∀ᶠ N in atTop, ∀ y ∈ grid01 N,
      0 ≤ uSeq N y ∧ uSeq N y ≤ 4 * M_f * dirMaxGeomMean A := by
    filter_upwards [eventually_ge_atTop 1, hsol] with N hN hsolN y hy
    obtain ⟨⟨u₀, hu₀_sol, hu₀_bd⟩, huniq⟩ :=
      exists_unique_duSqSchemeSolution_of_quadInterp hA hG hM_f hf_bd hN
    rw [huniq (uSeq N) u₀ hsolN hu₀_sol y hy]
    exact hu₀_bd y hy
  exact duSqScheme_quadInterp_convergesOnGrid_of_lower hA hG.isValidInterpFamily
    hg_low.isValidInterpFamily hg_le hf hf_nonneg hbd hsol

/-- Convergence of the concrete $v = u^2$-interpolated linear-cell $D(u^2)$ scheme on any
$\ell^r$ direction sphere ($1 \le r \le \infty$). -/
theorem duSqScheme_quadLinCell_lp_convergesOnGrid {r : ℝ≥0∞} (hr : 1 ≤ r)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContinuousOn f box01)
    (hf_nonneg : ∀ x ∈ box01, 0 ≤ f x) {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : ∀ᶠ N in atTop,
      IsDuSqSchemeSolution (lpDirectionSphere r 1) f (quadSqrtInterp linCellInterp) N (uSeq N)) :
    ConvergesOnGrid uSeq (valueFunction f) :=
  duSqScheme_quadInterp_convergesOnGrid (isCompactDirectionSet_lpDirectionSphere hr)
    (linCellInterp_isCausalInterpFamily hr) (linCellInterp_isCausalInterpFamily hr)
    (fun _ hN _ hx _ hα _ hu ↦ linCellInterp_le_quadSqrtInterp hr hN hx hα hu)
    hf hf_nonneg hsol

/-- Convergence of the explicit $V_1$ scheme (`(eq:v1)`, $A = A_1(1)$,
`quadSqrtInterp linCellInterp`). -/
theorem duSqScheme_quadLinCell_lp1_convergesOnGrid {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f box01) (hf_nonneg : ∀ x ∈ box01, 0 ≤ f x)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : ∀ᶠ N in atTop,
      IsDuSqSchemeSolution (lpDirectionSphere 1 1) f (quadSqrtInterp linCellInterp) N (uSeq N)) :
    ConvergesOnGrid uSeq (valueFunction f) :=
  duSqScheme_quadLinCell_lp_convergesOnGrid le_rfl hf hf_nonneg hsol

/-- Convergence of the explicit $V_\infty$ scheme (`(eq:vinf)`, $A = A_\infty(1)$,
`quadSqrtInterp linCellInterp`). -/
theorem duSqScheme_quadLinCell_lpTop_convergesOnGrid {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f box01) (hf_nonneg : ∀ x ∈ box01, 0 ≤ f x)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : ∀ᶠ N in atTop,
      IsDuSqSchemeSolution (lpDirectionSphere ⊤ 1) f (quadSqrtInterp linCellInterp) N (uSeq N)) :
    ConvergesOnGrid uSeq (valueFunction f) :=
  duSqScheme_quadLinCell_lp_convergesOnGrid le_top hf hf_nonneg hsol

/-- Exact zero-region correspondence for causal $D(u^2)$ schemes: wherever $f = 0$ on the causal
past $\{y \in [0, 1]^2 : y \le x_0\}$, both the PDE solution `valueFunction f` and every causal
$D(u^2)$ grid solution vanish identically on $\{y \in [0, 1]_{1/N}^2 : y \le x_0\}$. -/
theorem duSqScheme_zero_region_eq_zero {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompactDirectionSet A) {g : InterpFamily}
    (hg_cloc : IsCausalLocalisedInterp A g)
    (hg_zero : ∀ N ≥ 1, ∀ x ∈ gridInterior N, ∀ α ∈ A, g N x α (fun _ ↦ 0) = 0)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContinuousOn f box01)
    (hf_nonneg : ∀ x ∈ box01, 0 ≤ f x) {N : ℕ} (hN : 1 ≤ N)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : IsDuSqSchemeSolution A f g N u)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ hjbDomain)
    (hf0 : ∀ y ∈ box01, CoordLe y x₀ → f y = 0) :
    valueFunction f x₀ = 0 ∧ ∀ y ∈ grid01 N, CoordLe y x₀ → u y = 0 :=
  ⟨(valueFunction_eq_zero_iff_forall_coordLe hf hf_nonneg hx₀).mpr hf0,
    duSqScheme_eq_zero_of_forcing_zero_below hA hg_cloc hg_zero hN hu hf0⟩

end Papers.arxiv_2103_16537
