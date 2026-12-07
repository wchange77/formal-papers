module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Haotian, Xinquan Shao, Liu Shuai,
   "Simple Verification and Implementation of Observer Error Dynamics Linearization: A Pascal's
   Triangle--Hessian Matrix Criterion", arXiv:2608.18804 (v1), https://arxiv.org/abs/2608.18804.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18804.SingleOutputOperators
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Homeomorph.Defs

/-!
# Main Single-Output Theorem and FMS-to-OCF Diffeomorphism

Proves Theorem 1 characterizing single-output high-order fully measured
systems (FMS) via the Pascal--Hessian matrix criterion and explicit integral formulas for
`B_0, ..., B_{n-1}`, constructs the global FMS-to-OCF diffeomorphism `z = Ψ'(x)` by recursive
back-substitution, and verifies the pushforward of the observer vector field `f_p(x)` into
Observer Canonical Form (OCF) for `arXiv:2608.18804v1`.

## Main declarations

- `Papers.arxiv_2608_18804.pascalHessian_decomposition_eq`: explicit reconstruction
  `p(x) = ∑_{r=0}^{n-1} D^r B_r(x₁)` from the integral generators `pascalHessianB` on any open
  fiberwise star-shaped region `Ω`.
- `Papers.arxiv_2608_18804.thm_pascalHessian_iff_fullyMeasured`: equivalence between
  `IsFullyMeasuredSingleOutput` and `SatisfiesPascalHessian`.
- `Papers.arxiv_2608_18804.fmsToOcfInvCoord`,
  `Papers.arxiv_2608_18804.fmsToOcf_leftInverse`,
  `Papers.arxiv_2608_18804.fmsToOcf_rightInverse`,
  `Papers.arxiv_2608_18804.fmsToOcfHomeomorph`: global smooth inverse and diffeomorphism for
  `fmsToOcfCoord` (`(268)`--`(270)`).
- `Papers.arxiv_2608_18804.fmsToOcf_pushforward_eq`: pushforward of `observerVectorField n p` to
  `ocfVectorField n (fun y r ↦ B r y)` and output readout `x₁ = C z` (`(993)`--`(1015)`).

## Source correspondence

- `FMCF_arXiv.tex` §2.3 (`fms`, `transform1`--`transform2`), §3.1 (`thm:PH`, `eq:B0`--`eq:Br`),
  §3.2 (`eq:res` and sufficiency proof), and Appendix B (`eq:p_sum`--`eq:fp_s`).
-/

public section

namespace Papers.arxiv_2608_18804

open scoped Matrix

/-! ### Section-to-Fiber Integration and Theorem 1 -/

private lemma contDiff_piSingle {n : ℕ} (i : Fin n) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun s : ℝ ↦ (Pi.single i s : Fin n → ℝ)) := by
  refine contDiff_pi' fun j ↦ ?_
  by_cases hji : j = i
  · subst hji
    simp only [Pi.single_eq_same]
    exact contDiff_id
  · have hfun : (fun s : ℝ ↦ (Pi.single i s : Fin n → ℝ) j) = fun _ : ℝ ↦ (0 : ℝ) := by
      funext s
      simp [Pi.single_eq_of_ne hji]
    rw [hfun]
    exact contDiff_const

private lemma eq_on_section_of_partialCoord_pos_eq_zero {n : ℕ} (hn : 0 < n)
    {Ω : Set (Fin n → ℝ)} (hΩ_open : IsOpen Ω)
    (hΩ_seg : ∀ x ∈ Ω, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Pi.single ⟨0, hn⟩ (x ⟨0, hn⟩) + t • (x - Pi.single ⟨0, hn⟩ (x ⟨0, hn⟩)) ∈ Ω)
    {g : (Fin n → ℝ) → ℝ} (hg : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g Ω)
    (hzero : ∀ y ∈ Ω, ∀ j : Fin n, 0 < j.val → partialCoord j g y = 0)
    {x : Fin n → ℝ} (hx : x ∈ Ω) :
    g x = g (Pi.single ⟨0, hn⟩ (x ⟨0, hn⟩)) := by
  let x₀ : Fin n → ℝ := Pi.single ⟨0, hn⟩ (x ⟨0, hn⟩)
  let γ : ℝ → Fin n → ℝ := fun t ↦ x₀ + t • (x - x₀)
  let φ : ℝ → ℝ := fun t ↦ g (γ t)
  have hγ_cont : Continuous γ :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Ω := fun t ht ↦ hΩ_seg x hx t ht
  have hderiv_φ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (fderiv ℝ g (γ t) (x - x₀)) t := by
    intro t ht
    have hline : HasDerivAt γ (x - x₀) t := by
      simpa [γ] using ((hasDerivAt_id t).smul_const (x - x₀)).const_add x₀
    have hg_at : DifferentiableAt ℝ g (γ t) :=
      (hg.contDiffAt (hΩ_open.mem_nhds (hγ_mem t ht))).differentiableAt (by simp)
    exact hg_at.hasFDerivAt.comp_hasDerivAt t hline
  have hderiv_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv φ t = 0 := by
    intro t ht
    rw [(hderiv_φ t ht).deriv]
    have hsum : x - x₀ = ∑ j : Fin n, (x j - x₀ j) • Pi.single j (1 : ℝ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hsum, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, ← partialCoord_def]
    by_cases hj0 : j.val = 0
    · have hj_eq : j = ⟨0, hn⟩ := Fin.ext hj0
      subst hj_eq
      simp [x₀]
    · rw [hzero (γ t) (hγ_mem t ht) j (Nat.pos_of_ne_zero hj0), mul_zero]
  have hconst : φ 0 = φ 1 :=
    (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
      (fun t ht ↦ (hderiv_φ t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [fderivWithin_eq_fderiv (uniqueDiffOn_Icc zero_lt_one t ht)
          (hderiv_φ t ht).differentiableAt]
        ext
        simp [hderiv_zero t ht])
      (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have hφ0 : φ 0 = g x₀ := by simp [φ, γ]
  have hφ1 : φ 1 = g x := by simp [φ, γ]
  rw [← hφ1, ← hconst, hφ0]

private noncomputable def sectionIntegralWithBase {n : ℕ} (hn : 0 < n)
    (p : (Fin n → ℝ) → ℝ) (base : ℝ → ℝ) (r : Fin n) (x₁ : ℝ) : ℝ :=
  if r.val = 0 then
    p (Pi.single ⟨0, hn⟩ x₁)
  else
    ∫ s in (base x₁)..x₁, partialCoord r p (Pi.single ⟨0, hn⟩ s)

private lemma sectionIntegralWithBase_zero {n : ℕ} (hn : 0 < n)
    (p : (Fin n → ℝ) → ℝ) (base : ℝ → ℝ) (x₁ : ℝ) :
    sectionIntegralWithBase hn p base ⟨0, hn⟩ x₁ = p (Pi.single ⟨0, hn⟩ x₁) := by
  unfold sectionIntegralWithBase
  simp

private lemma sectionIntegralWithBase_pos {n : ℕ} (hn : 0 < n)
    (p : (Fin n → ℝ) → ℝ) (base : ℝ → ℝ) (r : Fin n) (hr : 0 < r.val) (x₁ : ℝ) :
    sectionIntegralWithBase hn p base r x₁ =
      ∫ s in (base x₁)..x₁, partialCoord r p (Pi.single ⟨0, hn⟩ s) := by
  unfold sectionIntegralWithBase
  have hne : r.val ≠ 0 := Nat.ne_of_gt hr
  simp [hne]

private lemma contDiffOn_and_deriv_sectionIntegralWithBase {n : ℕ} (hn : 0 < n)
    {Ω : Set (Fin n → ℝ)} (hΩ_open : IsOpen Ω)
    {p : (Fin n → ℝ) → ℝ} (hp : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) p Ω)
    {U₁ : Set ℝ} (hU₁_open : IsOpen U₁)
    (hU₁_sec : ∀ s ∈ U₁, Pi.single ⟨0, hn⟩ s ∈ Ω)
    {base : ℝ → ℝ}
    (hbase_mem : ∀ y₁ ∈ U₁, Set.uIcc (base y₁) y₁ ⊆ U₁)
    (hbase_loc : ∀ y₁ ∈ U₁, ∀ᶠ u in nhds y₁, base u = base y₁)
    (r : Fin n) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (sectionIntegralWithBase hn p base r) U₁ ∧
    (0 < r.val → ∀ y₁ ∈ U₁,
      deriv (sectionIntegralWithBase hn p base r) y₁ =
        partialCoord r p (Pi.single ⟨0, hn⟩ y₁)) := by
  have hline_smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun s : ℝ ↦ partialCoord r p (Pi.single ⟨0, hn⟩ s)) U₁ := by
    intro s hs
    have hps_nhds : Pi.single ⟨0, hn⟩ s ∈ Ω := hU₁_sec s hs
    obtain ⟨ρ, hρ, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp (hΩ_open.mem_nhds hps_nhds)
    obtain ⟨p_ext, hp_ext_smooth, hp_ext_eq⟩ :=
      exists_smooth_extension_from_ball (Pi.single ⟨0, hn⟩ s) hρ (hp.mono hball)
    have hev : (fun u : ℝ ↦ partialCoord r p (Pi.single ⟨0, hn⟩ u)) =ᶠ[nhds s]
        fun u ↦ partialCoord r p_ext (Pi.single ⟨0, hn⟩ u) := by
      have hpre : (fun u : ℝ ↦ (Pi.single ⟨0, hn⟩ u : Fin n → ℝ)) ⁻¹'
          Metric.ball (Pi.single ⟨0, hn⟩ s) (ρ / 4) ∈ nhds s :=
        (contDiff_piSingle ⟨0, hn⟩).continuous.continuousAt.preimage_mem_nhds
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity)))
      filter_upwards [hpre] with u hu
      have hp_u : p =ᶠ[nhds (Pi.single ⟨0, hn⟩ u)] p_ext := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hu] with z hz
        exact (hp_ext_eq z hz).symm
      rw [partialCoord_def, partialCoord_def, hp_u.fderiv_eq]
    exact (((contDiff_partialCoord hp_ext_smooth r).comp
      (contDiff_piSingle ⟨0, hn⟩)).contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt
  rcases Nat.eq_zero_or_pos r.val with hr0 | hr_pos
  · have hr_eq : r = ⟨0, hn⟩ := Fin.ext hr0
    subst hr_eq
    refine ⟨?_, fun h ↦ absurd h (lt_irrefl 0)⟩
    have hfun : sectionIntegralWithBase hn p base ⟨0, hn⟩ = fun s ↦ p (Pi.single ⟨0, hn⟩ s) :=
      funext fun s ↦ sectionIntegralWithBase_zero hn p base s
    rw [hfun]
    exact hp.comp (contDiff_piSingle ⟨0, hn⟩).contDiffOn fun s hs ↦ hU₁_sec s hs
  · have hstep : ∀ y₁ ∈ U₁,
        ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (sectionIntegralWithBase hn p base r) y₁ ∧
        deriv (sectionIntegralWithBase hn p base r) y₁ =
          partialCoord r p (Pi.single ⟨0, hn⟩ y₁) := by
      intro y₁ hy₁
      obtain ⟨δ, hδ, hball_U₁⟩ := Metric.nhds_basis_ball.mem_iff.mp (hU₁_open.mem_nhds hy₁)
      obtain ⟨g_ext, hg_ext_smooth, hg_ext_eq⟩ := exists_smooth_extension_from_ball_1d y₁ hδ
        (hline_smooth.mono hball_U₁)
      let c₀ : ℝ := ∫ s in (base y₁)..y₁, partialCoord r p (Pi.single ⟨0, hn⟩ s)
      let F_ext : ℝ → ℝ := fun u ↦ c₀ + ∫ s in y₁..u, g_ext s
      have hF_deriv : ∀ u : ℝ, HasDerivAt F_ext (g_ext u) u := by
        intro u
        have hftc := intervalIntegral.integral_hasDerivAt_right
          (hg_ext_smooth.continuous.intervalIntegrable y₁ u)
          (hg_ext_smooth.continuous.stronglyMeasurableAtFilter _ _)
          hg_ext_smooth.continuous.continuousAt
        simpa [F_ext] using hftc.const_add c₀
      have hF_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F_ext := by
        refine contDiff_infty_iff_deriv.mpr ⟨fun u ↦ (hF_deriv u).differentiableAt, ?_⟩
        have hd_eq : deriv F_ext = g_ext := funext fun u ↦ (hF_deriv u).deriv
        rw [hd_eq]
        exact hg_ext_smooth
      have hev : sectionIntegralWithBase hn p base r =ᶠ[nhds y₁] F_ext := by
        filter_upwards
          [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity : 0 < δ / 4)),
            hbase_loc y₁ hy₁] with u hu hbase_u
        rw [sectionIntegralWithBase_pos hn p base r hr_pos u, hbase_u]
        have hsub_uIcc : Set.uIcc y₁ u ⊆ Metric.ball y₁ (δ / 4) := by
          intro s hs
          have hdist : dist s y₁ ≤ dist u y₁ := by
            rw [Real.dist_eq, Real.dist_eq]
            rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
            · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
          exact Metric.mem_ball.mpr (lt_of_le_of_lt hdist (Metric.mem_ball.mp hu))
        have hint1 : IntervalIntegrable (fun s ↦ partialCoord r p (Pi.single ⟨0, hn⟩ s))
            MeasureTheory.volume (base y₁) y₁ :=
          (hline_smooth.continuousOn.mono (hbase_mem y₁ hy₁)).intervalIntegrable
        have hint2 : IntervalIntegrable (fun s ↦ partialCoord r p (Pi.single ⟨0, hn⟩ s))
            MeasureTheory.volume y₁ u :=
          (hline_smooth.continuousOn.mono fun s hs ↦
            hball_U₁ (Metric.mem_ball.mpr
              (by have := Metric.mem_ball.mp (hsub_uIcc hs); linarith))).intervalIntegrable
        rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
        dsimp [F_ext, c₀]
        congr 1
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        exact (hg_ext_eq s (hsub_uIcc hs)).symm
      refine ⟨hF_smooth.contDiffAt.congr_of_eventuallyEq hev, ?_⟩
      rw [hev.deriv_eq, (hF_deriv y₁).deriv, hg_ext_eq y₁ (Metric.mem_ball_self (by positivity))]
    exact ⟨fun y₁ hy₁ ↦ (hstep y₁ hy₁).1.contDiffWithinAt, fun _ y₁ hy₁ ↦ (hstep y₁ hy₁).2⟩

private lemma residual_eq_zero_on_section {n : ℕ} (hn : 0 < n) {p : (Fin n → ℝ) → ℝ}
    (B : Fin n → ℝ → ℝ)
    (hB0 : ∀ x₁ : ℝ, B ⟨0, hn⟩ x₁ = p (Pi.single ⟨0, hn⟩ x₁))
    (x₁ : ℝ) :
    p (Pi.single ⟨0, hn⟩ x₁) -
      ∑ r : Fin n, iterTotalDeriv n r.val (fun y ↦ B r (y ⟨0, hn⟩))
        (Pi.single ⟨0, hn⟩ x₁) = 0 := by
  have hsplit : ∑ r : Fin n,
      iterTotalDeriv n r.val (fun y ↦ B r (y ⟨0, hn⟩))
        (Pi.single ⟨0, hn⟩ x₁) =
      iterTotalDeriv n 0 (fun y ↦ B ⟨0, hn⟩ (y ⟨0, hn⟩))
        (Pi.single ⟨0, hn⟩ x₁) +
      ∑ r ∈ Finset.univ.erase ⟨0, hn⟩,
        iterTotalDeriv n r.val (fun y ↦ B r (y ⟨0, hn⟩))
          (Pi.single ⟨0, hn⟩ x₁) :=
    (Finset.add_sum_erase Finset.univ
      (fun r : Fin n ↦ iterTotalDeriv n r.val (fun y ↦ B r (y ⟨0, hn⟩))
        (Pi.single ⟨0, hn⟩ x₁))
      (Finset.mem_univ ⟨0, hn⟩)).symm
  rw [hsplit, iterTotalDeriv_zero]
  simp only [Pi.single_eq_same, hB0]
  have htail : ∑ r ∈ Finset.univ.erase ⟨0, hn⟩,
      iterTotalDeriv n r.val (fun y ↦ B r (y ⟨0, hn⟩))
        (Pi.single ⟨0, hn⟩ x₁) = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hr_ne : r ≠ ⟨0, hn⟩ := (Finset.mem_erase.mp hr).1
    have hr_pos : 1 ≤ r.val := by
      have : r.val ≠ 0 := fun h0 ↦ hr_ne (Fin.ext h0)
      omega
    exact iterTotalDeriv_univariate_piSingle_zero hn (B r) hr_pos x₁
  rw [htail, add_zero, sub_self]

private lemma sectionIntegralWithBase_decomposition_eq {n : ℕ} (hn : 0 < n)
    {Ω : Set (Fin n → ℝ)} (hΩ_open : IsOpen Ω)
    (hΩ_seg : ∀ x ∈ Ω, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Pi.single ⟨0, hn⟩ (x ⟨0, hn⟩) + t • (x - Pi.single ⟨0, hn⟩ (x ⟨0, hn⟩)) ∈ Ω)
    {p : (Fin n → ℝ) → ℝ} (hp : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) p Ω)
    (hPH : SatisfiesPascalHessian n p Ω)
    {U₁ : Set ℝ} (hU₁_open : IsOpen U₁)
    (hU₁_sub : ∀ x ∈ Ω, x ⟨0, hn⟩ ∈ U₁)
    (hU₁_sec : ∀ s ∈ U₁, Pi.single ⟨0, hn⟩ s ∈ Ω)
    {base : ℝ → ℝ}
    (hbase_mem : ∀ y₁ ∈ U₁, Set.uIcc (base y₁) y₁ ⊆ U₁)
    (hbase_loc : ∀ y₁ ∈ U₁, ∀ᶠ u in nhds y₁, base u = base y₁) :
    (∀ r, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (sectionIntegralWithBase hn p base r)
      ((fun x : Fin n → ℝ ↦ x ⟨0, hn⟩) '' Ω)) ∧
    ∀ x ∈ Ω, p x = ∑ r : Fin n,
      iterTotalDeriv n r.val (fun y ↦ sectionIntegralWithBase hn p base r (y ⟨0, hn⟩)) x := by
  let B : Fin n → ℝ → ℝ := fun r ↦ sectionIntegralWithBase hn p base r
  have hB_props : ∀ r,
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (B r) U₁ ∧
      (0 < r.val → ∀ y₁ ∈ U₁, deriv (B r) y₁ = partialCoord r p (Pi.single ⟨0, hn⟩ y₁)) :=
    fun r ↦ contDiffOn_and_deriv_sectionIntegralWithBase hn hΩ_open hp hU₁_open hU₁_sec
      hbase_mem hbase_loc r
  have himg_sub : ((fun x : Fin n → ℝ ↦ x ⟨0, hn⟩) '' Ω) ⊆ U₁ := by
    rintro _ ⟨x, hx, rfl⟩
    exact hU₁_sub x hx
  refine ⟨fun r ↦ (hB_props r).1.mono himg_sub, ?_⟩
  let q : (Fin n → ℝ) → ℝ := fun x ↦
    p x - ∑ r : Fin n, iterTotalDeriv n r.val (fun y ↦ B r (y ⟨0, hn⟩)) x
  have hB_comp_smooth : ∀ r : Fin n,
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : Fin n → ℝ ↦ B r (y ⟨0, hn⟩)) Ω := fun r ↦
    (hB_props r).1.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨0, hn⟩).contDiff.contDiffOn
      fun x hx ↦ hU₁_sub x hx
  have hlocal_ext : ∀ z ∈ Ω, ∃ (p_ext : (Fin n → ℝ) → ℝ) (B_ext : Fin n → ℝ → ℝ),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) p_ext ∧
      (∀ r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (B_ext r)) ∧
      p =ᶠ[nhds z] p_ext ∧
      (∀ r, (fun y : Fin n → ℝ ↦ B r (y ⟨0, hn⟩)) =ᶠ[nhds z]
        fun y ↦ B_ext r (y ⟨0, hn⟩)) ∧
      (∀ r, iterTotalDeriv n r.val (fun y ↦ B r (y ⟨0, hn⟩)) =ᶠ[nhds z]
        iterTotalDeriv n r.val (fun y ↦ B_ext r (y ⟨0, hn⟩))) ∧
      q =ᶠ[nhds z] fun y ↦
        p_ext y - ∑ r : Fin n, iterTotalDeriv n r.val (fun w ↦ B_ext r (w ⟨0, hn⟩)) y := by
    intro z hz
    obtain ⟨ρ₁, hρ₁, hball_Ω⟩ := Metric.nhds_basis_ball.mem_iff.mp (hΩ_open.mem_nhds hz)
    obtain ⟨p_ext, hp_ext_smooth, hp_ext_eq⟩ :=
      exists_smooth_extension_from_ball z hρ₁ (hp.mono hball_Ω)
    obtain ⟨ρ₂, hρ₂, hball_U₁⟩ :=
      Metric.nhds_basis_ball.mem_iff.mp (hU₁_open.mem_nhds (hU₁_sub z hz))
    choose B_ext hB_ext_smooth hB_ext_eq using fun r : Fin n ↦
      exists_smooth_extension_from_ball_1d (z ⟨0, hn⟩) hρ₂ ((hB_props r).1.mono hball_U₁)
    have hp_nhds : p =ᶠ[nhds z] p_ext := by
      filter_upwards
        [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity : 0 < ρ₁ / 4))]
        with y hy
      exact (hp_ext_eq y hy).symm
    have hB_nhds : ∀ r : Fin n,
        (fun y : Fin n → ℝ ↦ B r (y ⟨0, hn⟩)) =ᶠ[nhds z] fun y ↦ B_ext r (y ⟨0, hn⟩) := by
      intro r
      have hpre : (fun y : Fin n → ℝ ↦ y ⟨0, hn⟩) ⁻¹' Metric.ball (z ⟨0, hn⟩) (ρ₂ / 4) ∈
          nhds z :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨0, hn⟩).continuous.continuousAt
          |>.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity)))
      filter_upwards [hpre] with y hy
      exact (hB_ext_eq r (y ⟨0, hn⟩) hy).symm
    have hiter_nhds : ∀ r : Fin n,
        iterTotalDeriv n r.val (fun y ↦ B r (y ⟨0, hn⟩)) =ᶠ[nhds z]
          iterTotalDeriv n r.val (fun y ↦ B_ext r (y ⟨0, hn⟩)) :=
      fun r ↦ iterTotalDeriv_congr_eventuallyEq r.val (hB_nhds r)
    have hq_nhds : q =ᶠ[nhds z] fun y ↦
        p_ext y - ∑ r : Fin n, iterTotalDeriv n r.val (fun w ↦ B_ext r (w ⟨0, hn⟩)) y := by
      have hall : ∀ᶠ y in nhds z, ∀ r ∈ (Finset.univ : Finset (Fin n)),
          iterTotalDeriv n r.val (fun w ↦ B r (w ⟨0, hn⟩)) y =
            iterTotalDeriv n r.val (fun w ↦ B_ext r (w ⟨0, hn⟩)) y :=
        Filter.eventually_all_finset Finset.univ |>.mpr fun r _ ↦ hiter_nhds r
      filter_upwards [hp_nhds, hall] with y hpy hVy
      dsimp [q]
      rw [hpy]
      congr 1
      exact Finset.sum_congr rfl fun r _ ↦ hVy r (Finset.mem_univ r)
    exact ⟨p_ext, B_ext, hp_ext_smooth, hB_ext_smooth, hp_nhds, hB_nhds, hiter_nhds, hq_nhds⟩
  have hq_smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q Ω := by
    intro z hz
    obtain ⟨p_ext, B_ext, hp_ext_smooth, hB_ext_smooth, _, _, _, hq_nhds⟩ := hlocal_ext z hz
    have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun y ↦ p_ext y - ∑ r : Fin n, iterTotalDeriv n r.val (fun w ↦ B_ext r (w ⟨0, hn⟩)) y) :=
      hp_ext_smooth.sub (ContDiff.sum fun r _ ↦ contDiff_iterTotalDeriv r.val
        ((hB_ext_smooth r).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨0, hn⟩).contDiff))
    exact (hs.contDiffAt.congr_of_eventuallyEq hq_nhds).contDiffWithinAt
  have hq_PH : SatisfiesPascalHessian n q Ω := by
    rw [satisfiesPascalHessian_def] at hPH ⊢
    intro z hz i j
    obtain ⟨p_ext, B_ext, hp_ext_smooth, hB_ext_smooth, hp_nhds, _, _, hq_nhds⟩ := hlocal_ext z hz
    let q_ext : (Fin n → ℝ) → ℝ := fun y ↦
      p_ext y - ∑ r : Fin n, iterTotalDeriv n r.val (fun w ↦ B_ext r (w ⟨0, hn⟩)) y
    have hsum_ext_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun y ↦ ∑ r : Fin n, iterTotalDeriv n r.val (fun w ↦ B_ext r (w ⟨0, hn⟩)) y) :=
      ContDiff.sum fun r _ ↦ contDiff_iterTotalDeriv r.val
        ((hB_ext_smooth r).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨0, hn⟩).contDiff)
    have hsec_eq : ∀ a b : Fin n, secondPartialCoord a b q z = secondPartialCoord a b q_ext z := by
      intro a b
      obtain ⟨V, hV_eq, hV_open, hzV⟩ := eventually_nhds_iff.mp hq_nhds
      have h1_nhds : partialCoord b q =ᶠ[nhds z] partialCoord b q_ext := by
        filter_upwards [hV_open.mem_nhds hzV] with y hy
        have hy_eq : q =ᶠ[nhds y] q_ext :=
          Filter.eventuallyEq_of_mem (hV_open.mem_nhds hy) fun w hw ↦ hV_eq w hw
        rw [partialCoord_def, partialCoord_def, hy_eq.fderiv_eq]
      rw [secondPartialCoord_def, secondPartialCoord_def, partialCoord_def, partialCoord_def,
        h1_nhds.fderiv_eq]
    have hp_sec : ∀ u v : Fin n, secondPartialCoord u v p z = secondPartialCoord u v p_ext z := by
      intro u v
      obtain ⟨V, hV_eq, hV_open, hzV⟩ := eventually_nhds_iff.mp hp_nhds
      have h1_nhds : partialCoord v p =ᶠ[nhds z] partialCoord v p_ext := by
        filter_upwards [hV_open.mem_nhds hzV] with w hw
        have hw_eq : p =ᶠ[nhds w] p_ext :=
          Filter.eventuallyEq_of_mem (hV_open.mem_nhds hw) fun t ht ↦ hV_eq t ht
        rw [partialCoord_def, partialCoord_def, hw_eq.fderiv_eq]
      rw [secondPartialCoord_def, secondPartialCoord_def, partialCoord_def, partialCoord_def,
        h1_nhds.fderiv_eq]
    have hq_ext_pt :
        if h : i.val + j.val < n then
          secondPartialCoord i j q_ext z =
            (Nat.choose (i.val + j.val) i.val : ℝ) *
              secondPartialCoord ⟨0, by omega⟩ ⟨i.val + j.val, h⟩ q_ext z
        else secondPartialCoord i j q_ext z = 0 := by
      have h1 := hPH z hz i j
      have hsum_PH := (satisfiesPascalHessian_def n _ Set.univ).mp
        (satisfiesPascalHessian_finset_sum Finset.univ
          (fun r _ ↦ contDiff_iterTotalDeriv r.val ((hB_ext_smooth r).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨0, hn⟩).contDiff))
          (fun r _ ↦ iterTotalDeriv_univariate_satisfiesPascalHessian hn (hB_ext_smooth r) r.isLt
            Set.univ))
        z (Set.mem_univ z) i j
      split_ifs at h1 hsum_PH ⊢ with h
      · rw [secondPartialCoord_sub hp_ext_smooth hsum_ext_smooth i j z,
          secondPartialCoord_sub hp_ext_smooth hsum_ext_smooth ⟨0, by omega⟩ ⟨i.val + j.val, h⟩ z,
          ← hp_sec i j, ← hp_sec ⟨0, by omega⟩ ⟨i.val + j.val, h⟩, h1, hsum_PH]
        ring
      · rw [secondPartialCoord_sub hp_ext_smooth hsum_ext_smooth i j z, ← hp_sec i j, h1, hsum_PH,
          sub_self]
    split_ifs at hq_ext_pt ⊢ with h
    · rw [hsec_eq i j, hsec_eq ⟨0, by omega⟩ ⟨i.val + j.val, h⟩, hq_ext_pt]
    · rw [hsec_eq i j, hq_ext_pt]
  have hq_sec_deriv : ∀ (r : Fin n) (hr : 0 < r.val) (x₁ : ℝ), x₁ ∈ U₁ →
      partialCoord r q (Pi.single ⟨0, hn⟩ x₁) = 0 := by
    intro r hr x₁ hx₁
    let z₀ : Fin n → ℝ := Pi.single ⟨0, hn⟩ x₁
    have hz₀ : z₀ ∈ Ω := hU₁_sec x₁ hx₁
    obtain ⟨p_ext, B_ext, hp_ext_smooth, hB_ext_smooth, hp_nhds, hB_nhds, _, hq_nhds⟩ :=
      hlocal_ext z₀ hz₀
    let q_ext : (Fin n → ℝ) → ℝ := fun y ↦
      p_ext y - ∑ m : Fin n, iterTotalDeriv n m.val (fun w ↦ B_ext m (w ⟨0, hn⟩)) y
    have hq_deriv_eq : partialCoord r q z₀ = partialCoord r q_ext z₀ := by
      rw [partialCoord_def, partialCoord_def, hq_nhds.fderiv_eq]
    rw [hq_deriv_eq]
    have hB_ext_comp : ∀ m : Fin n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun w : Fin n → ℝ ↦ B_ext m (w ⟨0, hn⟩)) := fun m ↦
      (hB_ext_smooth m).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨0, hn⟩).contDiff
    have hsum_ext : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun y : Fin n → ℝ ↦ ∑ m : Fin n,
          iterTotalDeriv n m.val (fun w ↦ B_ext m (w ⟨0, hn⟩)) y) :=
      ContDiff.sum fun m _ ↦ contDiff_iterTotalDeriv m.val (hB_ext_comp m)
    rw [partialCoord_sub hp_ext_smooth hsum_ext r z₀,
      partialCoord_finset_sum Finset.univ
        (fun m _ ↦ contDiff_iterTotalDeriv m.val (hB_ext_comp m)) r z₀]
    have hsplit : ∑ m : Fin n,
        partialCoord r (iterTotalDeriv n m.val (fun w ↦ B_ext m (w ⟨0, hn⟩))) z₀ =
        partialCoord r (iterTotalDeriv n r.val (fun w ↦ B_ext r (w ⟨0, hn⟩))) z₀ +
        ∑ m ∈ Finset.univ.erase r,
          partialCoord r (iterTotalDeriv n m.val (fun w ↦ B_ext m (w ⟨0, hn⟩))) z₀ :=
      (Finset.add_sum_erase Finset.univ
        (fun m : Fin n ↦
          partialCoord r (iterTotalDeriv n m.val (fun w ↦ B_ext m (w ⟨0, hn⟩))) z₀)
        (Finset.mem_univ r)).symm
    rw [hsplit]
    have hdiag : partialCoord r (iterTotalDeriv n r.val (fun w ↦ B_ext r (w ⟨0, hn⟩))) z₀ =
        partialCoord r p z₀ := by
      rw [partialCoord_iterTotalDeriv hn (hB_ext_smooth r) r.val r z₀]
      simp only [le_refl, ↓reduceIte, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
        iterTotalDeriv_zero, z₀, Pi.single_eq_same]
      have hB_1d : B r =ᶠ[nhds x₁] B_ext r := by
        obtain ⟨V, hV_eq, hV_open, hzV⟩ := eventually_nhds_iff.mp (hB_nhds r)
        have hpre : (fun s : ℝ ↦ Pi.single ⟨0, hn⟩ s) ⁻¹' V ∈ nhds x₁ :=
          (contDiff_piSingle ⟨0, hn⟩).continuous.continuousAt.preimage_mem_nhds
            (by simpa [z₀] using hV_open.mem_nhds hzV)
        filter_upwards [hpre] with s hs
        simpa using hV_eq (Pi.single ⟨0, hn⟩ s) hs
      rw [← hB_1d.deriv_eq]
      exact (hB_props r).2 hr x₁ hx₁
    have hoff : ∑ m ∈ Finset.univ.erase r,
        partialCoord r (iterTotalDeriv n m.val (fun w ↦ B_ext m (w ⟨0, hn⟩))) z₀ = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hm_ne : m ≠ r := (Finset.mem_erase.mp hm).1
      have hval_ne : m.val ≠ r.val := fun h ↦ hm_ne (Fin.ext h)
      rw [partialCoord_iterTotalDeriv hn (hB_ext_smooth m) m.val r z₀]
      split_ifs with hrm
      · have hpos : 1 ≤ m.val - r.val := by omega
        rw [iterTotalDeriv_univariate_piSingle_zero hn (deriv (B_ext m)) hpos x₁, mul_zero]
      · rfl
    have hp_deriv_eq : partialCoord r p_ext z₀ = partialCoord r p z₀ := by
      rw [partialCoord_def, partialCoord_def, hp_nhds.fderiv_eq]
    rw [hp_deriv_eq, hdiag, hoff, add_zero, sub_self]
  have hq_ind : ∀ (d : ℕ) (r : Fin n), 0 < r.val → n - 1 - d ≤ r.val →
      ∀ x ∈ Ω, partialCoord r q x = 0 := by
    intro d
    induction d with
    | zero =>
      intro r hr_pos hr_ge x hx
      have hsec_zero : ∀ y ∈ Ω, ∀ j : Fin n, 0 < j.val →
          partialCoord j (partialCoord r q) y = 0 := by
        intro y hy j hj_pos
        obtain ⟨p_ext, B_ext, hp_ext_smooth, hB_ext_smooth, _, _, _, hq_nhds⟩ := hlocal_ext y hy
        obtain ⟨V, hV_eq, hV_open, hyV⟩ := eventually_nhds_iff.mp hq_nhds
        let q_ext : (Fin n → ℝ) → ℝ := fun w ↦
          p_ext w - ∑ m : Fin n, iterTotalDeriv n m.val (fun u ↦ B_ext m (u ⟨0, hn⟩)) w
        have hq_ext_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q_ext :=
          hp_ext_smooth.sub (ContDiff.sum fun m _ ↦ contDiff_iterTotalDeriv m.val
            ((hB_ext_smooth m).comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨0, hn⟩).contDiff))
        have hsec_q : ∀ a b : Fin n,
            secondPartialCoord a b q y = secondPartialCoord a b q_ext y := by
          intro a b
          have h1_nhds : partialCoord b q =ᶠ[nhds y] partialCoord b q_ext := by
            filter_upwards [hV_open.mem_nhds hyV] with w hw
            have hw_eq : q =ᶠ[nhds w] q_ext :=
              Filter.eventuallyEq_of_mem (hV_open.mem_nhds hw) fun t ht ↦ hV_eq t ht
            rw [partialCoord_def, partialCoord_def, hw_eq.fderiv_eq]
          rw [secondPartialCoord_def, secondPartialCoord_def, partialCoord_def, partialCoord_def,
            h1_nhds.fderiv_eq]
        rw [← secondPartialCoord_def, hsec_q j r, partialCoord_comm hq_ext_smooth j r y,
          ← hsec_q r j]
        have hPH_y := (satisfiesPascalHessian_def n q Ω).mp hq_PH y hy r j
        have hnot : ¬ (r.val + j.val < n) := by omega
        simp only [hnot, ↓reduceDIte] at hPH_y
        exact hPH_y
      have hpr_smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (partialCoord r q) Ω := by
        intro y hy
        obtain ⟨p_ext, B_ext, hp_ext_smooth, hB_ext_smooth, _, _, _, hq_nhds⟩ := hlocal_ext y hy
        let q_ext : (Fin n → ℝ) → ℝ := fun w ↦
          p_ext w - ∑ m : Fin n, iterTotalDeriv n m.val (fun u ↦ B_ext m (u ⟨0, hn⟩)) w
        have hq_ext_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q_ext :=
          hp_ext_smooth.sub (ContDiff.sum fun m _ ↦ contDiff_iterTotalDeriv m.val
            ((hB_ext_smooth m).comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨0, hn⟩).contDiff))
        obtain ⟨V, hV_eq, hV_open, hyV⟩ := eventually_nhds_iff.mp hq_nhds
        have hev : partialCoord r q =ᶠ[nhds y] partialCoord r q_ext := by
          filter_upwards [hV_open.mem_nhds hyV] with w hw
          have hw_eq : q =ᶠ[nhds w] q_ext :=
            Filter.eventuallyEq_of_mem (hV_open.mem_nhds hw) fun t ht ↦ hV_eq t ht
          rw [partialCoord_def, partialCoord_def, hw_eq.fderiv_eq]
        exact ((contDiff_partialCoord hq_ext_smooth r).contDiffAt.congr_of_eventuallyEq hev)
          |>.contDiffWithinAt
      rw [eq_on_section_of_partialCoord_pos_eq_zero hn hΩ_open hΩ_seg hpr_smooth hsec_zero hx]
      exact hq_sec_deriv r hr_pos (x ⟨0, hn⟩) (hU₁_sub x hx)
    | succ d ih =>
      intro r hr_pos hr_ge x hx
      by_cases hr_old : n - 1 - d ≤ r.val
      · exact ih r hr_pos hr_old x hx
      · have hsec_zero : ∀ y ∈ Ω, ∀ j : Fin n, 0 < j.val →
            partialCoord j (partialCoord r q) y = 0 := by
          intro y hy j hj_pos
          obtain ⟨p_ext, B_ext, hp_ext_smooth, hB_ext_smooth, _, _, _, hq_nhds⟩ := hlocal_ext y hy
          obtain ⟨V, hV_eq, hV_open, hyV⟩ := eventually_nhds_iff.mp hq_nhds
          let q_ext : (Fin n → ℝ) → ℝ := fun w ↦
            p_ext w - ∑ m : Fin n, iterTotalDeriv n m.val (fun u ↦ B_ext m (u ⟨0, hn⟩)) w
          have hq_ext_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q_ext :=
            hp_ext_smooth.sub (ContDiff.sum fun m _ ↦ contDiff_iterTotalDeriv m.val
              ((hB_ext_smooth m).comp
                (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨0, hn⟩).contDiff))
          have hsec_q : ∀ a b : Fin n,
              secondPartialCoord a b q y = secondPartialCoord a b q_ext y := by
            intro a b
            have h1_nhds : partialCoord b q =ᶠ[nhds y] partialCoord b q_ext := by
              filter_upwards [hV_open.mem_nhds hyV] with w hw
              have hw_eq : q =ᶠ[nhds w] q_ext :=
                Filter.eventuallyEq_of_mem (hV_open.mem_nhds hw) fun t ht ↦ hV_eq t ht
              rw [partialCoord_def, partialCoord_def, hw_eq.fderiv_eq]
            rw [secondPartialCoord_def, secondPartialCoord_def, partialCoord_def, partialCoord_def,
              h1_nhds.fderiv_eq]
          rw [← secondPartialCoord_def, hsec_q j r, partialCoord_comm hq_ext_smooth j r y,
            ← hsec_q r j]
          have hPH_y := (satisfiesPascalHessian_def n q Ω).mp hq_PH y hy r j
          split_ifs at hPH_y with hlt
          · rw [hPH_y]
            let r' : Fin n := ⟨r.val + j.val, hlt⟩
            have hr'_pos : 0 < r'.val := by dsimp [r']; omega
            have hr'_ge : n - 1 - d ≤ r'.val := by dsimp [r']; omega
            have hev : partialCoord r' q =ᶠ[nhds y] 0 :=
              Filter.eventuallyEq_of_mem (hΩ_open.mem_nhds hy) fun z hz ↦
                ih r' hr'_pos hr'_ge z hz
            have hd0 : partialCoord ⟨0, hn⟩ (partialCoord r' q) y = 0 := by
              rw [partialCoord_def, hev.fderiv_eq]
              simp
            rw [secondPartialCoord_def, hd0, mul_zero]
          · exact hPH_y
        have hpr_smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (partialCoord r q) Ω := by
          intro y hy
          obtain ⟨p_ext, B_ext, hp_ext_smooth, hB_ext_smooth, _, _, _, hq_nhds⟩ := hlocal_ext y hy
          let q_ext : (Fin n → ℝ) → ℝ := fun w ↦
            p_ext w - ∑ m : Fin n, iterTotalDeriv n m.val (fun u ↦ B_ext m (u ⟨0, hn⟩)) w
          have hq_ext_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q_ext :=
            hp_ext_smooth.sub (ContDiff.sum fun m _ ↦ contDiff_iterTotalDeriv m.val
              ((hB_ext_smooth m).comp
                (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨0, hn⟩).contDiff))
          obtain ⟨V, hV_eq, hV_open, hyV⟩ := eventually_nhds_iff.mp hq_nhds
          have hev : partialCoord r q =ᶠ[nhds y] partialCoord r q_ext := by
            filter_upwards [hV_open.mem_nhds hyV] with w hw
            have hw_eq : q =ᶠ[nhds w] q_ext :=
              Filter.eventuallyEq_of_mem (hV_open.mem_nhds hw) fun t ht ↦ hV_eq t ht
            rw [partialCoord_def, partialCoord_def, hw_eq.fderiv_eq]
          exact ((contDiff_partialCoord hq_ext_smooth r).contDiffAt.congr_of_eventuallyEq hev)
            |>.contDiffWithinAt
        rw [eq_on_section_of_partialCoord_pos_eq_zero hn hΩ_open hΩ_seg hpr_smooth hsec_zero hx]
        exact hq_sec_deriv r hr_pos (x ⟨0, hn⟩) (hU₁_sub x hx)
  intro x hx
  have hq_x : q x = 0 := by
    rw [eq_on_section_of_partialCoord_pos_eq_zero hn hΩ_open hΩ_seg hq_smooth
      (fun y hy j hj_pos ↦ hq_ind n j hj_pos (by omega) y hy) hx]
    exact residual_eq_zero_on_section hn B
      (fun x₁ ↦ sectionIntegralWithBase_zero hn p base x₁) (x ⟨0, hn⟩)
  exact sub_eq_zero.mp hq_x

/-- **Theorem 1 (`\label{thm:PH}`, sufficiency & explicit reconstruction)**: if `p` is smooth on
an open region `Ω ⊆ ℝⁿ` closed under fiberwise line segments to `Σ = {x | x₂ = ⋯ = xₙ = 0}` and
section segments from `0`, and satisfies `SatisfiesPascalHessian n p Ω`, then the integral
generators `B_r = pascalHessianB n p r` are smooth on the output projection of `Ω` and
`p(x) = ∑_{r=0}^{n-1} D^r B_r(x₁)` for all `x ∈ Ω`. -/
theorem pascalHessian_decomposition_eq {n : ℕ} (hn : 0 < n) {Ω : Set (Fin n → ℝ)}
    (hΩ_open : IsOpen Ω)
    (hΩ_seg : ∀ x ∈ Ω, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Pi.single ⟨0, hn⟩ (x ⟨0, hn⟩) + t • (x - Pi.single ⟨0, hn⟩ (x ⟨0, hn⟩)) ∈ Ω)
    (hΩ_zero : ∀ x ∈ Ω, ∀ s ∈ Set.uIcc (0 : ℝ) (x ⟨0, hn⟩), Pi.single ⟨0, hn⟩ s ∈ Ω)
    {p : (Fin n → ℝ) → ℝ} (hp : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) p Ω)
    (hPH : SatisfiesPascalHessian n p Ω) :
    (∀ r, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (pascalHessianB n p r)
      ((fun x : Fin n → ℝ ↦ x ⟨0, hn⟩) '' Ω)) ∧
    ∀ x ∈ Ω, p x = ∑ r : Fin n,
      iterTotalDeriv n r.val (fun y ↦ pascalHessianB n p r (y ⟨0, hn⟩)) x := by
  let U₁ : Set ℝ := {s : ℝ | ∀ t ∈ Set.uIcc (0 : ℝ) s, Pi.single ⟨0, hn⟩ t ∈ Ω}
  have hU₁_open : IsOpen U₁ := by
    rw [isOpen_iff_mem_nhds]
    intro s hs
    have hpre_open : IsOpen {t : ℝ | Pi.single ⟨0, hn⟩ t ∈ Ω} :=
      hΩ_open.preimage (contDiff_piSingle ⟨0, hn⟩).continuous
    have hs_mem : s ∈ {t : ℝ | Pi.single ⟨0, hn⟩ t ∈ Ω} := hs s (Set.right_mem_uIcc)
    obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp (hpre_open.mem_nhds hs_mem)
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)] with u hu t ht
    rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · by_cases hts : t ≤ s
      · exact hs t (Set.mem_uIcc.mpr (Or.inl ⟨h1, hts⟩))
      · push Not at hts
        refine hball (Metric.mem_ball.mpr ?_)
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        have hu_dist : dist u s < δ := Metric.mem_ball.mp hu
        rw [Real.dist_eq, abs_of_pos (by linarith)] at hu_dist
        linarith
    · by_cases hts : s ≤ t
      · exact hs t (Set.mem_uIcc.mpr (Or.inr ⟨hts, h2⟩))
      · push Not at hts
        refine hball (Metric.mem_ball.mpr ?_)
        rw [Real.dist_eq, abs_of_neg (by linarith)]
        have hu_dist : dist u s < δ := Metric.mem_ball.mp hu
        rw [Real.dist_eq, abs_of_neg (by linarith)] at hu_dist
        linarith
  have hU₁_sub : ∀ x ∈ Ω, x ⟨0, hn⟩ ∈ U₁ := fun x hx s hs ↦ hΩ_zero x hx s hs
  have hU₁_sec : ∀ s ∈ U₁, Pi.single ⟨0, hn⟩ s ∈ Ω := fun s hs ↦ hs s Set.right_mem_uIcc
  have hbase_mem : ∀ y₁ ∈ U₁, Set.uIcc (0 : ℝ) y₁ ⊆ U₁ := by
    intro y₁ hy₁ s hs t ht
    refine hy₁ t ?_
    rcases Set.mem_uIcc.mp hs with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩
    · rcases Set.mem_uIcc.mp ht with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
      · exact Set.mem_uIcc.mpr (Or.inl ⟨ht1, le_trans ht2 hs2⟩)
      · exact Set.mem_uIcc.mpr (Or.inl ⟨le_trans hs1 ht1, le_trans ht2 (le_trans hs1 hs2)⟩)
    · rcases Set.mem_uIcc.mp ht with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
      · exact Set.mem_uIcc.mpr (Or.inr ⟨le_trans hs1 (le_trans hs2 ht1), le_trans ht2 hs2⟩)
      · exact Set.mem_uIcc.mpr (Or.inr ⟨le_trans hs1 ht1, ht2⟩)
  have hbase_loc : ∀ y₁ ∈ U₁, ∀ᶠ u in nhds y₁, (0 : ℝ) = (0 : ℝ) := fun _ _ ↦
    Filter.Eventually.of_forall fun _ ↦ rfl
  have hB_eq : ∀ r : Fin n, pascalHessianB n p r = sectionIntegralWithBase hn p (fun _ ↦ 0) r := by
    intro r
    ext x₁
    rcases Nat.eq_zero_or_pos r.val with hr0 | hr_pos
    · have hr_eq : r = ⟨0, hn⟩ := Fin.ext hr0
      subst hr_eq
      rw [pascalHessianB_zero hn, sectionIntegralWithBase_zero hn]
    · rw [pascalHessianB_pos p r hr_pos, sectionIntegralWithBase_pos hn p _ r hr_pos]
  simp_rw [hB_eq]
  exact sectionIntegralWithBase_decomposition_eq hn hΩ_open hΩ_seg hp hPH hU₁_open hU₁_sub
    hU₁_sec hbase_mem hbase_loc

/-- **Theorem 1**: on any open region `Ω ⊆ ℝⁿ` closed under fiberwise line
segments to `Σ = {x | x₂ = ⋯ = xₙ = 0}`, a smooth function `p` defines a high-order fully
measured system (`IsFullyMeasuredSingleOutput n p Ω`) if and only if it satisfies the
Pascal--Hessian condition (`SatisfiesPascalHessian n p Ω`). -/
theorem thm_pascalHessian_iff_fullyMeasured {n : ℕ} (hn : 0 < n) {Ω : Set (Fin n → ℝ)}
    (hΩ_open : IsOpen Ω)
    (hΩ_seg : ∀ x ∈ Ω, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Pi.single ⟨0, hn⟩ (x ⟨0, hn⟩) + t • (x - Pi.single ⟨0, hn⟩ (x ⟨0, hn⟩)) ∈ Ω)
    {p : (Fin n → ℝ) → ℝ} (hp : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) p Ω) :
    IsFullyMeasuredSingleOutput n p Ω ↔ SatisfiesPascalHessian n p Ω := by
  constructor
  · intro hFMS
    rw [isFullyMeasuredSingleOutput_def] at hFMS
    obtain ⟨B, hB, hp_eq⟩ := hFMS
    rw [satisfiesPascalHessian_def]
    intro x hx i j
    let x₁₀ : ℝ := x ⟨0, hn⟩
    have hx₁₀_nhds : ((fun z : Fin n → ℝ ↦ z ⟨0, hn⟩) '' Ω) ∈ nhds x₁₀ := by
      let lift : ℝ → Fin n → ℝ := fun s ↦ x + Pi.single ⟨0, hn⟩ (s - x₁₀)
      have hlift_cont : Continuous lift :=
        continuous_const.add ((contDiff_piSingle ⟨0, hn⟩).continuous.comp
          (continuous_id.sub continuous_const))
      have hlift_0 : lift x₁₀ = x := by simp [lift, x₁₀]
      refine Filter.mem_of_superset
        (hlift_cont.continuousAt.preimage_mem_nhds (by rw [hlift_0]; exact hΩ_open.mem_nhds hx)) ?_
      intro s hs
      refine ⟨lift s, hs, ?_⟩
      simp [lift, x₁₀]
    obtain ⟨ρ, hρ, hball_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hx₁₀_nhds
    choose B_ext hB_ext_smooth hB_ext_eq using fun r : Fin n ↦
      exists_smooth_extension_from_ball_1d x₁₀ hρ ((hB r).mono hball_sub)
    let g_ext : (Fin n → ℝ) → ℝ := fun y ↦
      ∑ r : Fin n, iterTotalDeriv n r.val (fun w ↦ B_ext r (w ⟨0, hn⟩)) y
    have hB_nhds : ∀ r : Fin n,
        (fun w : Fin n → ℝ ↦ B r (w ⟨0, hn⟩)) =ᶠ[nhds x] fun w ↦ B_ext r (w ⟨0, hn⟩) := by
      intro r
      have hpre : (fun w : Fin n → ℝ ↦ w ⟨0, hn⟩) ⁻¹' Metric.ball x₁₀ (ρ / 4) ∈ nhds x :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨0, hn⟩).continuous.continuousAt
          |>.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity)))
      filter_upwards [hpre] with w hw
      exact (hB_ext_eq r (w ⟨0, hn⟩) hw).symm
    have hp_nhds : p =ᶠ[nhds x] g_ext := by
      have hall : ∀ᶠ y in nhds x, ∀ r ∈ (Finset.univ : Finset (Fin n)),
          iterTotalDeriv n r.val (fun w ↦ B r (w ⟨0, hn⟩)) y =
            iterTotalDeriv n r.val (fun w ↦ B_ext r (w ⟨0, hn⟩)) y :=
        Filter.eventually_all_finset Finset.univ |>.mpr fun r _ ↦
          iterTotalDeriv_congr_eventuallyEq r.val (hB_nhds r)
      filter_upwards [hΩ_open.mem_nhds hx, hall] with y hy hVy
      rw [hp_eq y hy]
      exact Finset.sum_congr rfl fun r _ ↦ hVy r (Finset.mem_univ r)
    have hg_PH : SatisfiesPascalHessian n g_ext Set.univ :=
      satisfiesPascalHessian_finset_sum Finset.univ
        (fun r _ ↦ contDiff_iterTotalDeriv r.val
          ((hB_ext_smooth r).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨0, hn⟩).contDiff))
        (fun r _ ↦ iterTotalDeriv_univariate_satisfiesPascalHessian hn (hB_ext_smooth r) r.isLt
          Set.univ)
    have hsec : ∀ a b : Fin n, secondPartialCoord a b p x = secondPartialCoord a b g_ext x := by
      intro a b
      obtain ⟨V, hV_eq, hV_open, hxV⟩ := eventually_nhds_iff.mp hp_nhds
      have hev_b : partialCoord b p =ᶠ[nhds x] partialCoord b g_ext := by
        filter_upwards [hV_open.mem_nhds hxV] with y hy
        have hev_y : p =ᶠ[nhds y] g_ext :=
          Filter.eventuallyEq_of_mem (hV_open.mem_nhds hy) fun z hz ↦ hV_eq z hz
        rw [partialCoord_def, partialCoord_def, hev_y.fderiv_eq]
      rw [secondPartialCoord_def, secondPartialCoord_def, partialCoord_def, partialCoord_def,
        hev_b.fderiv_eq]
    have hg_ij := (satisfiesPascalHessian_def n g_ext Set.univ).mp hg_PH x (Set.mem_univ x) i j
    split_ifs at hg_ij ⊢ with h
    · rw [hsec i j, hsec ⟨0, by omega⟩ ⟨i.val + j.val, h⟩, hg_ij]
    · rw [hsec i j, hg_ij]
  · intro hPH
    rw [isFullyMeasuredSingleOutput_def]
    classical
    let U₁ : Set ℝ := {s : ℝ | Pi.single ⟨0, hn⟩ s ∈ Ω}
    have hU₁_open : IsOpen U₁ := hΩ_open.preimage (contDiff_piSingle ⟨0, hn⟩).continuous
    have hU₁_sub : ∀ x ∈ Ω, x ⟨0, hn⟩ ∈ U₁ := fun x hx ↦ by
      have h0 := hΩ_seg x hx 0 (Set.left_mem_Icc.mpr zero_le_one)
      simpa [U₁] using h0
    have hU₁_sec : ∀ s ∈ U₁, Pi.single ⟨0, hn⟩ s ∈ Ω := fun _ hs ↦ hs
    let base : ℝ → ℝ := fun y₁ ↦
      if hy₁ : y₁ ∈ U₁ then
        Classical.choose
          (⟨y₁, mem_connectedComponentIn hy₁⟩ : (connectedComponentIn U₁ y₁).Nonempty)
      else 0
    have hbase_comp : ∀ y₁ ∈ U₁, base y₁ ∈ connectedComponentIn U₁ y₁ := by
      intro y₁ hy₁
      dsimp [base]
      rw [dite_eq_left hy₁]
      exact Classical.choose_spec
        (⟨y₁, mem_connectedComponentIn hy₁⟩ : (connectedComponentIn U₁ y₁).Nonempty)
    have hbase_mem : ∀ y₁ ∈ U₁, Set.uIcc (base y₁) y₁ ⊆ U₁ := by
      intro y₁ hy₁
      have hord : Set.OrdConnected (connectedComponentIn U₁ y₁) :=
        isPreconnected_connectedComponentIn.ordConnected
      have hsub_uIcc := hord.uIcc_subset (hbase_comp y₁ hy₁) (mem_connectedComponentIn hy₁)
      exact hsub_uIcc.trans (connectedComponentIn_subset U₁ y₁)
    have hbase_loc : ∀ y₁ ∈ U₁, ∀ᶠ u in nhds y₁, base u = base y₁ := by
      intro y₁ hy₁
      have hcomp_open : IsOpen (connectedComponentIn U₁ y₁) :=
        hU₁_open.connectedComponentIn
      filter_upwards [hcomp_open.mem_nhds (mem_connectedComponentIn hy₁)] with u hu
      have hu_U₁ : u ∈ U₁ := connectedComponentIn_subset U₁ y₁ hu
      have hcomp_eq : connectedComponentIn U₁ u = connectedComponentIn U₁ y₁ :=
        (connectedComponentIn_eq hu).symm
      dsimp [base]
      rw [dite_eq_left hu_U₁, dite_eq_left hy₁]
      simp [hcomp_eq]
    exact ⟨fun r ↦ sectionIntegralWithBase hn p base r,
      sectionIntegralWithBase_decomposition_eq hn hΩ_open hΩ_seg hp hPH hU₁_open hU₁_sub
        hU₁_sec hbase_mem hbase_loc⟩

private def shiftedSectionEmbed {n : ℕ} (hn : 0 < n) (x₀ : Fin n → ℝ) (s : ℝ) : Fin n → ℝ :=
  fun i ↦ if i = ⟨0, hn⟩ then s else x₀ i

private lemma contDiff_shiftedSectionEmbed {n : ℕ} (hn : 0 < n) (x₀ : Fin n → ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (shiftedSectionEmbed hn x₀) := by
  refine contDiff_pi' fun i ↦ ?_
  dsimp [shiftedSectionEmbed]
  split_ifs
  · exact contDiff_id
  · exact contDiff_const

private lemma shiftedSectionSegment_mem_ball {n : ℕ} (hn : 0 < n) {x₀ x : Fin n → ℝ}
    {r : ℝ} (hr : 0 < r) (hx : x ∈ Metric.ball x₀ r) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    shiftedSectionEmbed hn x₀ (x ⟨0, hn⟩) +
      t • (x - shiftedSectionEmbed hn x₀ (x ⟨0, hn⟩)) ∈ Metric.ball x₀ r := by
  rw [Metric.mem_ball, dist_pi_lt_iff hr]
  intro i
  dsimp [shiftedSectionEmbed]
  by_cases hi : i = ⟨0, hn⟩
  · subst hi
    simp only [↓reduceIte, sub_self, mul_zero, add_zero]
    exact (dist_le_pi_dist x x₀ ⟨0, hn⟩).trans_lt (Metric.mem_ball.mp hx)
  · simp only [hi, ↓reduceIte]
    rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_nonneg ht.1]
    have hxi : dist (x i) (x₀ i) < r :=
      (dist_le_pi_dist x x₀ i).trans_lt (Metric.mem_ball.mp hx)
    rw [Real.dist_eq] at hxi
    calc t * |x i - x₀ i| ≤ 1 * |x i - x₀ i| :=
          mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
      _ = |x i - x₀ i| := one_mul _
      _ < r := hxi

private lemma eq_on_shiftedSection_of_partialCoord_pos_eq_zero {n : ℕ} (hn : 0 < n)
    {x₀ : Fin n → ℝ} {r : ℝ} (hr : 0 < r)
    {g : (Fin n → ℝ) → ℝ} (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
    (hzero : ∀ y ∈ Metric.ball x₀ r, ∀ j : Fin n, 0 < j.val → partialCoord j g y = 0)
    {x : Fin n → ℝ} (hx : x ∈ Metric.ball x₀ r) :
    g x = g (shiftedSectionEmbed hn x₀ (x ⟨0, hn⟩)) := by
  let xs : Fin n → ℝ := shiftedSectionEmbed hn x₀ (x ⟨0, hn⟩)
  let γ : ℝ → Fin n → ℝ := fun t ↦ xs + t • (x - xs)
  let φ : ℝ → ℝ := fun t ↦ g (γ t)
  have hderiv_φ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (fderiv ℝ g (γ t) (x - xs)) t := by
    intro t _
    have hline : HasDerivAt γ (x - xs) t := by
      simpa [γ] using ((hasDerivAt_id t).smul_const (x - xs)).const_add xs
    exact ((hg.contDiffAt.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt t hline
  have hderiv_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv φ t = 0 := by
    intro t ht
    rw [(hderiv_φ t ht).deriv]
    have hsum : x - xs = ∑ j : Fin n, (x j - xs j) • Pi.single j (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    rw [hsum, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, ← partialCoord_def]
    by_cases hj0 : j.val = 0
    · have hj_eq : j = ⟨0, hn⟩ := Fin.ext hj0
      subst hj_eq; simp [xs, shiftedSectionEmbed]
    · rw [hzero (γ t) (shiftedSectionSegment_mem_ball hn hr hx ht) j (Nat.pos_of_ne_zero hj0),
        mul_zero]
  have hconst : φ 0 = φ 1 :=
    (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
      (fun t ht ↦ (hderiv_φ t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [fderivWithin_eq_fderiv (uniqueDiffOn_Icc zero_lt_one t ht)
          (hderiv_φ t ht).differentiableAt]
        ext; simp [hderiv_zero t ht])
      (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have h0 : φ 0 = g xs := by simp [φ, γ]
  have h1 : φ 1 = g x := by simp [φ, γ]
  rw [← h1, ← hconst, h0]

private noncomputable def shiftedSectionIntegralStep {n : ℕ} (hn : 0 < n)
    (p : (Fin n → ℝ) → ℝ) (x₀ : Fin n → ℝ) : ℕ → Fin n → ℝ → ℝ
  | 0 => fun m s ↦
    if _hm : 0 < m.val ∧ n - 1 ≤ m.val then
      ∫ t in (x₀ ⟨0, hn⟩)..s, partialCoord m p (shiftedSectionEmbed hn x₀ t)
    else 0
  | d + 1 => fun m s ↦
    if _hm : m.val = n - 1 - (d + 1) ∧ 0 < m.val then
      ∫ t in (x₀ ⟨0, hn⟩)..s,
        (partialCoord m p (shiftedSectionEmbed hn x₀ t) -
          ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ m.val < k.val),
            (Nat.choose k.val m.val : ℝ) *
              iterTotalDeriv n (k.val - m.val)
                (fun w ↦ deriv (shiftedSectionIntegralStep hn p x₀ d k) (w ⟨0, hn⟩))
                (shiftedSectionEmbed hn x₀ t))
    else shiftedSectionIntegralStep hn p x₀ d m s

private lemma contDiff_and_deriv_shiftedSectionIntegralStep {n : ℕ} (hn : 0 < n)
    {p : (Fin n → ℝ) → ℝ} (hp : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) p) (x₀ : Fin n → ℝ)
    (d : ℕ) :
    (∀ m : Fin n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (shiftedSectionIntegralStep hn p x₀ d m)) ∧
    (∀ m : Fin n, 0 < m.val → n - 1 - d ≤ m.val → ∀ s : ℝ,
      deriv (shiftedSectionIntegralStep hn p x₀ d m) s =
        partialCoord m p (shiftedSectionEmbed hn x₀ s) -
          ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ m.val < k.val),
            (Nat.choose k.val m.val : ℝ) *
              iterTotalDeriv n (k.val - m.val)
                (fun w ↦ deriv (shiftedSectionIntegralStep hn p x₀ d k) (w ⟨0, hn⟩))
                (shiftedSectionEmbed hn x₀ s)) := by
  have hint_smooth : ∀ (g : ℝ → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g →
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun s ↦ ∫ t in (x₀ ⟨0, hn⟩)..s, g t) ∧
      ∀ s : ℝ, deriv (fun u ↦ ∫ t in (x₀ ⟨0, hn⟩)..u, g t) s = g s := by
    intro g hg
    have hftc : ∀ s : ℝ, HasDerivAt (fun u ↦ ∫ t in (x₀ ⟨0, hn⟩)..u, g t) (g s) s := fun s ↦
      intervalIntegral.integral_hasDerivAt_right (hg.continuous.intervalIntegrable _ _)
        (hg.continuous.stronglyMeasurableAtFilter _ _) hg.continuous.continuousAt
    refine ⟨contDiff_infty_iff_deriv.mpr ⟨fun s ↦ (hftc s).differentiableAt, ?_⟩,
      fun s ↦ (hftc s).deriv⟩
    have hd : deriv (fun u ↦ ∫ t in (x₀ ⟨0, hn⟩)..u, g t) = g := funext fun s ↦ (hftc s).deriv
    rw [hd]; exact hg
  induction d with
  | zero =>
    refine ⟨fun m ↦ ?_, fun m hm_pos hm_ge s ↦ ?_⟩
    · have hfun : shiftedSectionIntegralStep hn p x₀ 0 m = fun s ↦
          if 0 < m.val ∧ n - 1 ≤ m.val then
            ∫ t in (x₀ ⟨0, hn⟩)..s, partialCoord m p (shiftedSectionEmbed hn x₀ t)
          else 0 := rfl
      rw [hfun]; split_ifs
      · exact (hint_smooth _ ((contDiff_partialCoord hp m).comp
          (contDiff_shiftedSectionEmbed hn x₀))).1
      · exact contDiff_const
    · have hm_eq : 0 < m.val ∧ n - 1 ≤ m.val := ⟨hm_pos, by omega⟩
      have hfun : shiftedSectionIntegralStep hn p x₀ 0 m =
          fun s ↦ ∫ t in (x₀ ⟨0, hn⟩)..s, partialCoord m p (shiftedSectionEmbed hn x₀ t) := by
        ext u; dsimp [shiftedSectionIntegralStep]; simp [hm_eq]
      rw [hfun]
      have hd0 : deriv (fun s ↦ ∫ t in (x₀ ⟨0, hn⟩)..s,
          partialCoord m p (shiftedSectionEmbed hn x₀ t)) s =
          partialCoord m p (shiftedSectionEmbed hn x₀ s) :=
        (hint_smooth _ ((contDiff_partialCoord hp m).comp
          (contDiff_shiftedSectionEmbed hn x₀))).2 s
      rw [hd0]
      have hemp : Finset.univ.filter (fun k : Fin n ↦ m < k) = ∅ := by
        ext k; simp; have := k.isLt; omega
      simp [hemp]
  | succ d ih =>
    have hintegrand_smooth : ∀ m : Fin n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun t : ℝ ↦ partialCoord m p (shiftedSectionEmbed hn x₀ t) -
          ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ m.val < k.val),
            (Nat.choose k.val m.val : ℝ) *
              iterTotalDeriv n (k.val - m.val)
                (fun w ↦ deriv (shiftedSectionIntegralStep hn p x₀ d k) (w ⟨0, hn⟩))
                (shiftedSectionEmbed hn x₀ t)) := by
      intro m
      refine ((contDiff_partialCoord hp m).comp (contDiff_shiftedSectionEmbed hn x₀)).sub ?_
      refine ContDiff.sum fun k _ ↦ contDiff_const.mul ?_
      have hdk : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (deriv (shiftedSectionIntegralStep hn p x₀ d k)) :=
        (contDiff_infty_iff_deriv.mp (ih.1 k)).2
      exact (contDiff_iterTotalDeriv (k.val - m.val) (hdk.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨0, hn⟩).contDiff)).comp
        (contDiff_shiftedSectionEmbed hn x₀)
    have hstep_eq_of_gt : ∀ k : Fin n, n - 1 - (d + 1) < k.val →
        shiftedSectionIntegralStep hn p x₀ (d + 1) k = shiftedSectionIntegralStep hn p x₀ d k := by
      intro k hk
      ext u; dsimp [shiftedSectionIntegralStep]
      simp [show ¬ (k.val = n - 1 - (d + 1) ∧ 0 < k.val) by omega]
    refine ⟨fun m ↦ ?_, fun m hm_pos hm_ge s ↦ ?_⟩
    · have hfun : shiftedSectionIntegralStep hn p x₀ (d + 1) m = fun s ↦
          if m.val = n - 1 - (d + 1) ∧ 0 < m.val then
            ∫ t in (x₀ ⟨0, hn⟩)..s,
              (partialCoord m p (shiftedSectionEmbed hn x₀ t) -
                ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ m.val < k.val),
                  (Nat.choose k.val m.val : ℝ) *
                    iterTotalDeriv n (k.val - m.val)
                      (fun w ↦ deriv (shiftedSectionIntegralStep hn p x₀ d k) (w ⟨0, hn⟩))
                      (shiftedSectionEmbed hn x₀ t))
          else shiftedSectionIntegralStep hn p x₀ d m s := rfl
      rw [hfun]; split_ifs
      · exact (hint_smooth _ (hintegrand_smooth m)).1
      · exact ih.1 m
    · by_cases hm_new : m.val = n - 1 - (d + 1)
      · have hm_cond : m.val = n - 1 - (d + 1) ∧ 0 < m.val := ⟨hm_new, hm_pos⟩
        have hfun : shiftedSectionIntegralStep hn p x₀ (d + 1) m = fun s ↦
            ∫ t in (x₀ ⟨0, hn⟩)..s,
              (partialCoord m p (shiftedSectionEmbed hn x₀ t) -
                ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ m.val < k.val),
                  (Nat.choose k.val m.val : ℝ) *
                    iterTotalDeriv n (k.val - m.val)
                      (fun w ↦ deriv (shiftedSectionIntegralStep hn p x₀ d k) (w ⟨0, hn⟩))
                      (shiftedSectionEmbed hn x₀ t)) := by
          ext u; dsimp [shiftedSectionIntegralStep]; split_ifs; rfl
        rw [hfun, (hint_smooth _ (hintegrand_smooth m)).2]
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hmk : m.val < k.val := (Finset.mem_filter.mp hk).2
        rw [hstep_eq_of_gt k (by omega)]
      · have hm_old : n - 1 - d ≤ m.val := by omega
        rw [hstep_eq_of_gt m (by omega), ih.2 m hm_pos hm_old s]
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hmk : m.val < k.val := (Finset.mem_filter.mp hk).2
        rw [hstep_eq_of_gt k (by omega)]

/-- Local FMS decomposition on an arbitrary open ball `Metric.ball x₀ r` (not necessarily
intersecting `Σ = {x | x₂ = ⋯ = xₙ = 0}`) via downward integration from `x₀`. -/
theorem exists_local_fms_decomposition_of_pascalHessian {n : ℕ} (hn : 0 < n)
    {x₀ : Fin n → ℝ} {r : ℝ} (hr : 0 < r)
    {p : (Fin n → ℝ) → ℝ} (hp : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) p)
    (hPH : SatisfiesPascalHessian n p (Metric.ball x₀ r)) :
    ∃ B : Fin n → ℝ → ℝ,
      (∀ m, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (B m)) ∧
      ∀ x ∈ Metric.ball x₀ r,
        p x = ∑ m : Fin n, iterTotalDeriv n m.val (fun y ↦ B m (y ⟨0, hn⟩)) x := by
  let Bstep := shiftedSectionIntegralStep hn p x₀ (n - 1)
  have hBstep := contDiff_and_deriv_shiftedSectionIntegralStep hn hp x₀ (n - 1)
  let B : Fin n → ℝ → ℝ := fun m s ↦
    if m.val = 0 then
      p (shiftedSectionEmbed hn x₀ s) -
        ∑ k ∈ Finset.univ.erase ⟨0, hn⟩,
          iterTotalDeriv n k.val (fun w ↦ Bstep k (w ⟨0, hn⟩)) (shiftedSectionEmbed hn x₀ s)
    else Bstep m s
  have hB_smooth : ∀ m : Fin n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (B m) := by
    intro m; dsimp [B]; split_ifs
    · exact (hp.comp (contDiff_shiftedSectionEmbed hn x₀)).sub
        (ContDiff.sum fun k _ ↦ (contDiff_iterTotalDeriv k.val ((hBstep.1 k).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨0, hn⟩).contDiff)).comp
          (contDiff_shiftedSectionEmbed hn x₀))
    · exact hBstep.1 m
  have hB_pos_eq : ∀ m : Fin n, 0 < m.val → B m = Bstep m := by
    intro m hm; ext s; dsimp [B]; simp [Nat.ne_of_gt hm]
  refine ⟨B, hB_smooth, ?_⟩
  let q : (Fin n → ℝ) → ℝ := fun x ↦
    p x - ∑ m : Fin n, iterTotalDeriv n m.val (fun w ↦ B m (w ⟨0, hn⟩)) x
  have hq_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q :=
    hp.sub (ContDiff.sum fun m _ ↦ contDiff_iterTotalDeriv m.val ((hB_smooth m).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨0, hn⟩).contDiff))
  have hq_PH : SatisfiesPascalHessian n q (Metric.ball x₀ r) :=
    satisfiesPascalHessian_sub hp
      (ContDiff.sum fun m _ ↦ contDiff_iterTotalDeriv m.val ((hB_smooth m).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨0, hn⟩).contDiff))
      hPH
      (satisfiesPascalHessian_finset_sum Finset.univ
        (fun m _ ↦ contDiff_iterTotalDeriv m.val ((hB_smooth m).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨0, hn⟩).contDiff))
        (fun m _ ↦ iterTotalDeriv_univariate_satisfiesPascalHessian hn (hB_smooth m) m.isLt
          (Metric.ball x₀ r)))
  have hq_sec : ∀ s : ℝ, q (shiftedSectionEmbed hn x₀ s) = 0 := by
    intro s
    dsimp [q]
    rw [← Finset.add_sum_erase Finset.univ
      (fun m : Fin n ↦ iterTotalDeriv n m.val (fun w ↦ B m (w ⟨0, hn⟩))
        (shiftedSectionEmbed hn x₀ s)) (Finset.mem_univ ⟨0, hn⟩), iterTotalDeriv_zero]
    have h0_eval : B ⟨0, hn⟩ (shiftedSectionEmbed hn x₀ s ⟨0, hn⟩) =
        p (shiftedSectionEmbed hn x₀ s) -
          ∑ k ∈ Finset.univ.erase ⟨0, hn⟩,
            iterTotalDeriv n k.val (fun w ↦ Bstep k (w ⟨0, hn⟩))
              (shiftedSectionEmbed hn x₀ s) := by
      simp [B, shiftedSectionEmbed]
    have htail_eq : ∑ k ∈ Finset.univ.erase ⟨0, hn⟩,
          iterTotalDeriv n k.val (fun w ↦ B k (w ⟨0, hn⟩)) (shiftedSectionEmbed hn x₀ s) =
        ∑ k ∈ Finset.univ.erase ⟨0, hn⟩,
          iterTotalDeriv n k.val (fun w ↦ Bstep k (w ⟨0, hn⟩)) (shiftedSectionEmbed hn x₀ s) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_pos : 0 < k.val := by
        have hne : k ≠ ⟨0, hn⟩ := (Finset.mem_erase.mp hk).1
        have : k.val ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
        omega
      rw [hB_pos_eq k hk_pos]
    rw [h0_eval, htail_eq]; ring
  have hq_sec_deriv : ∀ (m : Fin n) (hm : 0 < m.val) (s : ℝ),
      partialCoord m q (shiftedSectionEmbed hn x₀ s) = 0 := by
    intro m hm s
    have hB_comp : ∀ k : Fin n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun w : Fin n → ℝ ↦ B k (w ⟨0, hn⟩)) := fun k ↦
      (hB_smooth k).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨0, hn⟩).contDiff
    dsimp [q]
    rw [partialCoord_sub hp (ContDiff.sum fun k _ ↦ contDiff_iterTotalDeriv k.val (hB_comp k)),
      partialCoord_finset_sum Finset.univ (fun k _ ↦ contDiff_iterTotalDeriv k.val (hB_comp k))]
    have hs0 : shiftedSectionEmbed hn x₀ s ⟨0, hn⟩ = s := by simp [shiftedSectionEmbed]
    have hsplit : ∑ k : Fin n,
          partialCoord m (iterTotalDeriv n k.val (fun w ↦ B k (w ⟨0, hn⟩)))
            (shiftedSectionEmbed hn x₀ s) =
        partialCoord m (iterTotalDeriv n m.val (fun w ↦ B m (w ⟨0, hn⟩)))
          (shiftedSectionEmbed hn x₀ s) +
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ m.val < k.val),
          partialCoord m (iterTotalDeriv n k.val (fun w ↦ B k (w ⟨0, hn⟩)))
            (shiftedSectionEmbed hn x₀ s) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]
      congr 1
      refine (Finset.sum_subset (s₁ := Finset.univ.filter (fun k : Fin n ↦ m.val < k.val))
        (s₂ := Finset.univ.erase m)
        (fun k hk ↦ Finset.mem_erase.mpr ⟨fun heq ↦ by
          have := (Finset.mem_filter.mp hk).2; subst heq; omega, Finset.mem_univ k⟩)
        fun k hk hnot ↦ ?_).symm
      have hne : k ≠ m := (Finset.mem_erase.mp hk).1
      have hlt : k.val < m.val := by
        have h1 : k.val ≠ m.val := fun h ↦ hne (Fin.ext h)
        have h2 : ¬ m.val < k.val := fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
        omega
      rw [partialCoord_iterTotalDeriv hn (hB_smooth k) k.val m]
      simp [Nat.not_le.mpr hlt]
    rw [hsplit, partialCoord_iterTotalDeriv hn (hB_smooth m) m.val m]
    simp only [le_refl, ↓reduceIte, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
      iterTotalDeriv_zero, hs0]
    rw [hB_pos_eq m hm, hBstep.2 m hm (by omega) s]
    have hsum_match : ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ m.val < k.val),
          partialCoord m (iterTotalDeriv n k.val (fun w ↦ B k (w ⟨0, hn⟩)))
            (shiftedSectionEmbed hn x₀ s) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ m.val < k.val),
          (Nat.choose k.val m.val : ℝ) *
            iterTotalDeriv n (k.val - m.val)
              (fun w ↦ deriv (Bstep k) (w ⟨0, hn⟩)) (shiftedSectionEmbed hn x₀ s) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hmk : m.val < k.val := (Finset.mem_filter.mp hk).2
      rw [partialCoord_iterTotalDeriv hn (hB_smooth k) k.val m]
      simp [le_of_lt hmk, hB_pos_eq k (by omega)]
    rw [hsum_match]; ring
  have hq_ind : ∀ (d : ℕ) (m : Fin n), 0 < m.val → n - 1 - d ≤ m.val →
      ∀ x ∈ Metric.ball x₀ r, partialCoord m q x = 0 := by
    intro d; induction d with
    | zero =>
      intro m hm_pos hm_ge x hx
      have hsec_zero : ∀ y ∈ Metric.ball x₀ r, ∀ j : Fin n, 0 < j.val →
          partialCoord j (partialCoord m q) y = 0 := by
        intro y hy j hj_pos
        rw [← secondPartialCoord_def, partialCoord_comm hq_smooth j m y]
        have hPH_y := (satisfiesPascalHessian_def n q (Metric.ball x₀ r)).mp hq_PH y hy m j
        have hnot : ¬ (m.val + j.val < n) := by omega
        simp only [hnot, ↓reduceDIte] at hPH_y
        exact hPH_y
      rw [eq_on_shiftedSection_of_partialCoord_pos_eq_zero hn hr
        (contDiff_partialCoord hq_smooth m) hsec_zero hx]
      exact hq_sec_deriv m hm_pos (x ⟨0, hn⟩)
    | succ d ih =>
      intro m hm_pos hm_ge x hx
      by_cases hm_old : n - 1 - d ≤ m.val
      · exact ih m hm_pos hm_old x hx
      · have hsec_zero : ∀ y ∈ Metric.ball x₀ r, ∀ j : Fin n, 0 < j.val →
            partialCoord j (partialCoord m q) y = 0 := by
          intro y hy j hj_pos
          rw [← secondPartialCoord_def, partialCoord_comm hq_smooth j m y]
          have hPH_y := (satisfiesPascalHessian_def n q (Metric.ball x₀ r)).mp hq_PH y hy m j
          split_ifs at hPH_y ⊢ with hsum
          · have hev_sum : partialCoord ⟨m.val + j.val, hsum⟩ q =ᶠ[nhds y] fun _ ↦ (0 : ℝ) := by
              filter_upwards [Metric.isOpen_ball.mem_nhds hy] with w hw
              exact ih ⟨m.val + j.val, hsum⟩ (by dsimp; omega) (by dsimp; omega) w hw
            have hsec0 : secondPartialCoord ⟨0, by omega⟩ ⟨m.val + j.val, hsum⟩ q y = 0 := by
              rw [secondPartialCoord_def, partialCoord_def, hev_sum.fderiv_eq, fderiv_const_apply]
              simp
            rw [hPH_y, hsec0, mul_zero]
          · exact hPH_y
        rw [eq_on_shiftedSection_of_partialCoord_pos_eq_zero hn hr
          (contDiff_partialCoord hq_smooth m) hsec_zero hx]
        exact hq_sec_deriv m hm_pos (x ⟨0, hn⟩)
  intro x hx
  have hq0 : q x = 0 := by
    rw [eq_on_shiftedSection_of_partialCoord_pos_eq_zero hn hr hq_smooth
      (fun y hy j hj ↦ hq_ind (n - 1) j hj (by omega) y hy) hx, hq_sec]
  dsimp [q] at hq0
  exact sub_eq_zero.mp hq0

end Papers.arxiv_2608_18804
