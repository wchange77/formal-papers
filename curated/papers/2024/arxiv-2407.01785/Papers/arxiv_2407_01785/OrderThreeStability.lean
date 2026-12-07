module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Calvo, J. I. Montijano, L. Rández,
   "Modified Singly-Runge–Kutta-TASE Methods for the Numerical Solution of Stiff Differential
   Equations", arXiv:2407.01785 (v1), https://arxiv.org/abs/2407.01785, DOI:
   https://doi.org/10.1007/s10915-025-02813-4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_01785.OrderThreeMethods
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.PhragmenLindelof

/-!
# Sector $A(\theta)$- and $L(\theta)$-Stability of Third-Order MSRKTASE Methods

Sector Phragmén–Lindelöf and maximum-modulus stability criteria for explicit singly $W$-methods
together with certified global $A(\theta)$- and $L(\theta)$-stability sectors for the third-order
methods `SRKTASE3`, `MSRKTASE3a`, and `MSRKTASE3b` (`arXiv:2407.01785v1`, Section 4.2, Table 3,
and Figure 1).

## Main declarations

- `SinglyWTableau.stabilityFunction_conj`: conjugate symmetry
  $\hat R(\bar z) = \overline{\hat R(z)}$ away from the pole $1 - \alpha z = 0$.
- `SinglyWTableau.isAThetaStable_of_norm_ray_lt_one`,
  `SinglyWTableau.isLThetaStable_of_norm_ray_lt_one`: reduction of global $A(\theta)$- and
  $L(\theta)$-stability ($0 < \theta < \pi / 2$) to strict contraction along a single left-plane
  boundary ray $z = -t (1 + m i)$ ($t > 0$, $m \ge \tan \theta$).
- `srktase3_isAThetaStable_table3`, `srktase3_not_isAStable`: global $A(88.99^\circ)$-stability
  and failure of $A$-stability for `SRKTASE3`.
- `msrktase3a_isLThetaStable_repaired`, `msrktase3aRounded_isAThetaStable_repaired`,
  `not_msrktase3a_isAThetaStable_8082`, `msrktase3a_not_isAStable_and_not_isAThetaStable_table3`:
  global $L(80.80^\circ)$-stability of `MSRKTASE3a` (and $A(80.80^\circ)$-stability of
  `msrktase3aRounded`) paired with sharpness refuting $A(80.82^\circ)$-stability at
  $z_1 = -221 / 250 + (547 / 100) i$ and Table 3's $88.23^\circ$ claim at $z_0 = -1 / 2 + 5 i$.
- `msrktase3b_isLThetaStable_table3`, `msrktase3b_not_isAStable`: global $L(50.38^\circ)$-stability
  and failure of $A$-stability for `MSRKTASE3b`.

## Source correspondence

- `Modified-SINGLY_TASE.tex` (`arXiv:2407.01785v1`):
  - Section 2 (`lines 364–373`): $A(\theta)$- and $L(\theta)$-stability definitions and boundary
    reduction.
  - Section 4.2, Table 3 (`\label{tabla1}`, `lines 502–506`) and Figure 1 (`\label{figura1}`,
    `lines 629–643`): sector stability angles of `SRKTASE3` ($88.99^\circ$), `MSRKTASE3a`, and
    `MSRKTASE3b` ($50.38^\circ$).

## Formalization Notes

- Table 3 (`line 504`) lists $\theta = 88.23^\circ$ for `MSRKTASE3a`, corresponding to the small
  inner unstable lobe ($|\mathrm{Im}\, z| \le 2$) in the zoomed origin plot on the right of
  Figure 1 (`estab2.pdf`). In the global stability plot on the left of Figure 1 (`estab1.pdf`),
  the outer unstable lobe reaches $\theta \approx 80.81^\circ$: `msrktase3a` fails
  $A(88.23^\circ)$-stability at $z_0 = -1 / 2 + 5 i$
  (`msrktase3a_not_isAStable_and_not_isAThetaStable_table3`), is globally $L(80.80^\circ)$-stable
  (`msrktase3a_isLThetaStable_repaired`), and fails $A(80.82^\circ)$-stability
  (`not_msrktase3a_isAThetaStable_8082`).
-/

@[expose] public section

open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2407_01785

open NumericalAnalysis

/-! ### 1. Sector Phragmén–Lindelöf and Maximum-Modulus Criterion -/

namespace SinglyWTableau

section SectorCriterion

variable {sHat : ℕ}

/-- Conjugate symmetry $\hat R(\bar z) = \overline{\hat R(z)}$ of the linear stability function of
an explicit singly $W$-method away from the pole $1 - \alpha z = 0$. -/
theorem stabilityFunction_conj {W : SinglyWTableau sHat} (hW : W.IsExplicitSinglyW) {z : ℂ}
    (hz : 1 - z * (W.alpha : ℂ) ≠ 0) :
    W.stabilityFunction (starRingEnd ℂ z) = starRingEnd ℂ (W.stabilityFunction z) := by
  have hz_conj : 1 - starRingEnd ℂ z * (W.alpha : ℂ) ≠ 0 := by
    have heq : 1 - starRingEnd ℂ z * (W.alpha : ℂ) = starRingEnd ℂ (1 - z * (W.alpha : ℂ)) := by
      simp
    rw [heq]; simpa only [map_zero] using (RingHom.injective (starRingEnd ℂ)).ne hz
  rw [W.stabilityFunction_eq_nilpotent_sum hW hz_conj, W.stabilityFunction_eq_nilpotent_sum hW hz]
  simp

/-- Norm invariance $\|\hat R(\bar z)\| = \|\hat R(z)\|$ away from the pole $1 - \alpha z = 0$. -/
theorem norm_stabilityFunction_conj {W : SinglyWTableau sHat} (hW : W.IsExplicitSinglyW) {z : ℂ}
    (hz : 1 - z * (W.alpha : ℂ) ≠ 0) :
    ‖W.stabilityFunction (starRingEnd ℂ z)‖ = ‖W.stabilityFunction z‖ := by
  rw [W.stabilityFunction_conj hW hz, Complex.norm_conj]

private lemma exists_bound_neg_stabilityFunction_nonneg_re {W : SinglyWTableau sHat}
    (hW : W.IsExplicitSinglyW) (hα : 0 < W.alpha) :
    ∃ B₀ : ℝ, ∀ u : ℂ, 0 ≤ u.re → ‖W.stabilityFunction (-u)‖ ≤ B₀ := by
  let g : ℂ → ℂ := fun u ↦ W.stabilityFunction (-u)
  have hneg_inv_neg : -(W.alpha)⁻¹ < 0 := neg_neg_of_pos (inv_pos.mpr hα)
  have hdet_unit : IsUnit (W.aHat + W.gammaMat).det :=
    W.det_aHat_add_gammaMat hW ▸ isUnit_iff_ne_zero.mpr (pow_ne_zero sHat hα.ne')
  have hneg_cob : Filter.Tendsto (fun u : ℂ ↦ -u) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) :=
    tendsto_norm_atTop_iff_cobounded.mp
      (by simpa only [norm_neg] using tendsto_norm_cobounded_atTop)
  have hg_cob := (W.tendsto_stabilityFunction_cobounded hdet_unit).comp hneg_cob
  let B₁ : ℝ := ‖(W.stabilityLimitInf : ℂ)‖ + 1
  have hg_ev : {u : ℂ | ‖g u‖ ≤ B₁} ∈ Bornology.cobounded ℂ := by
    filter_upwards [hg_cob.norm (Metric.closedBall_mem_nhds ‖(W.stabilityLimitInf : ℂ)‖
      zero_lt_one)] with u hu
    have habs : |‖g u‖ - ‖(W.stabilityLimitInf : ℂ)‖| ≤ 1 := by
      simpa [Metric.mem_closedBall, Real.dist_eq] using hu
    linarith [(le_abs_self _).trans habs]
  obtain ⟨R₁, hR₁⟩ := (Bornology.isBounded_compl_iff.mpr hg_ev).subset_closedBall (0 : ℂ)
  let K : Set ℂ := Metric.closedBall (0 : ℂ) R₁ ∩ {u : ℂ | 0 ≤ u.re}
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) R₁).inter_right
      (isClosed_le continuous_const Complex.continuous_re)
  have hK_cont : ContinuousOn g K := fun u hu ↦
    (W.differentiableAt_neg_stabilityFunction hW hα
      (hneg_inv_neg.trans_le hu.2)).continuousAt.continuousWithinAt
  obtain ⟨M₁, hM₁⟩ := hK_comp.exists_bound_of_continuousOn hK_cont
  refine ⟨max M₁ B₁, fun u hu ↦ ?_⟩
  by_cases huB : u ∈ Metric.closedBall (0 : ℂ) R₁
  · exact (hM₁ u ⟨huB, hu⟩).trans (le_max_left _ _)
  · have hle : ‖g u‖ ≤ B₁ := by
      by_contra hnot
      exact huB (hR₁ hnot)
    exact hle.trans (le_max_right _ _)

/-- Sector Phragmén–Lindelöf and maximum-modulus criterion for $A(\theta)$-stability: if `W` is an
explicit singly $W$-method with `0 < W.alpha`, `0 < θ < π / 2`, `0 < m`, `tan θ ≤ m`, and
`‖R̂(-t (1 + m i))‖ < 1` along the single boundary ray `t > 0`, then `W.IsAThetaStable θ`. -/
theorem isAThetaStable_of_norm_ray_lt_one {W : SinglyWTableau sHat} (hW : W.IsExplicitSinglyW)
    (hα : 0 < W.alpha) {θ m : ℝ} (hθ_pos : 0 < θ) (hθ_lt : θ < Real.pi / 2) (hm_pos : 0 < m)
    (htan : Real.tan θ ≤ m)
    (hray : ∀ t : ℝ, 0 < t → ‖W.stabilityFunction ((-t : ℂ) * (1 + (m : ℂ) * Complex.I))‖ < 1) :
    W.IsAThetaStable θ := by
  set φ : ℝ := Real.arctan m
  have hφ_pos : 0 < φ := Real.arctan_pos.mpr hm_pos
  have hφ_lt : φ < Real.pi / 2 := Real.arctan_lt_pi_div_two m
  have hθ_le_φ : θ ≤ φ := by
    have h1 : -(Real.pi / 2) < θ := (neg_lt_zero.mpr Real.pi_div_two_pos).trans hθ_pos
    rw [← Real.arctan_tan h1 hθ_lt]
    exact Real.arctan_mono htan
  have hcosφ_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ_lt⟩
  have hsinφ_eq : Real.sin φ = m * Real.cos φ := by
    have htanφ : Real.tan φ = m := Real.tan_arctan m
    rwa [Real.tan_eq_sin_div_cos, div_eq_iff hcosφ_pos.ne'] at htanφ
  let F : ℂ → ℂ := fun ζ ↦ W.stabilityFunction (-Complex.exp ζ)
  have hneg_inv_neg : -(W.alpha)⁻¹ < 0 := neg_neg_of_pos (inv_pos.mpr hα)
  have hexp_re_pos : ∀ {ζ : ℂ}, -φ ≤ ζ.im → ζ.im ≤ φ → 0 < (Complex.exp ζ).re :=
    fun {ζ} h1 h2 ↦ by
      rw [Complex.exp_re]
      exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  have hF_diff : ∀ {ζ : ℂ}, -φ ≤ ζ.im → ζ.im ≤ φ → DifferentiableAt ℂ F ζ := fun {ζ} h1 h2 ↦
    (W.differentiableAt_neg_stabilityFunction hW hα
      (hneg_inv_neg.trans (hexp_re_pos h1 h2))).comp ζ Complex.differentiableAt_exp
  have hF_top : ∀ ζ : ℂ, ζ.im = φ → ‖F ζ‖ < 1 := fun ζ hζ ↦ by
    let t : ℝ := Real.exp ζ.re * Real.cos φ
    have ht : 0 < t := mul_pos (Real.exp_pos _) hcosφ_pos
    have heq : -Complex.exp ζ = ((-t : ℝ) : ℂ) * (1 + (m : ℂ) * Complex.I) := by
      apply Complex.ext
      · rw [Complex.neg_re, Complex.exp_re, hζ]
        simp only [t, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
          Complex.one_re, Complex.I_re, Complex.I_im, Complex.add_im, Complex.one_im,
          Complex.mul_im]; ring
      · rw [Complex.neg_im, Complex.exp_im, hζ, hsinφ_eq]
        simp only [t, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
          Complex.one_re, Complex.I_re, Complex.I_im, Complex.add_im, Complex.one_im,
          Complex.mul_re]; ring
    change ‖W.stabilityFunction (-Complex.exp ζ)‖ < 1
    rw [heq]; push_cast; exact hray t ht
  have hF_bot : ∀ ζ : ℂ, ζ.im = -φ → ‖F ζ‖ < 1 := fun ζ hζ ↦ by
    let t : ℝ := Real.exp ζ.re * Real.cos φ
    have ht : 0 < t := mul_pos (Real.exp_pos _) hcosφ_pos
    let z_ray : ℂ := (-t : ℂ) * (1 + (m : ℂ) * Complex.I)
    have hz_ray_ne : 1 - z_ray * (W.alpha : ℂ) ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0
      simp only [z_ray, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.neg_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.I_re, Complex.I_im,
        Complex.add_im, Complex.mul_im, Complex.neg_im, Complex.one_im, Complex.zero_re] at hre
      nlinarith
    have heq : -Complex.exp ζ = starRingEnd ℂ z_ray := by
      apply Complex.ext
      · rw [Complex.neg_re, Complex.exp_re, hζ, Real.cos_neg]
        simp only [z_ray, t, Complex.conj_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.one_re,
          Complex.one_im, Complex.I_re, Complex.I_im, Complex.mul_im]; ring
      · rw [Complex.neg_im, Complex.exp_im, hζ, Real.sin_neg, hsinφ_eq]
        simp only [z_ray, t, Complex.conj_im, Complex.mul_im, Complex.neg_re, Complex.neg_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.one_re,
          Complex.one_im, Complex.I_re, Complex.I_im, Complex.mul_re]; ring
    change ‖W.stabilityFunction (-Complex.exp ζ)‖ < 1
    rw [heq, W.norm_stabilityFunction_conj hW hz_ray_ne]
    exact hray t ht
  let U : Set ℂ := Complex.im ⁻¹' Set.Ioo (-φ) φ
  have hcl_sub : closure U ⊆ {ζ : ℂ | -φ ≤ ζ.im ∧ ζ.im ≤ φ} :=
    closure_minimal (fun _ h ↦ ⟨h.1.le, h.2.le⟩)
      ((isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le Complex.continuous_im continuous_const))
  have hfd : DiffContOnCl ℂ F U :=
    ⟨fun ζ hζ ↦ (hF_diff hζ.1.le hζ.2.le).differentiableWithinAt,
      fun ζ hζ ↦ (hF_diff (hcl_sub hζ).1 (hcl_sub hζ).2).continuousAt.continuousWithinAt⟩
  obtain ⟨B₀, hB₀⟩ := exists_bound_neg_stabilityFunction_nonneg_re hW hα
  have hB : ∃ c < Real.pi / (φ - -φ), ∃ B,
      F =O[Filter.comap (abs ∘ Complex.re) Filter.atTop ⊓ Filter.principal U]
        fun ζ ↦ Real.exp (B * Real.exp (c * |ζ.re|)) := by
    refine ⟨0, div_pos Real.pi_pos (by linarith), 0, Asymptotics.IsBigO.of_bound |B₀| ?_⟩
    filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self U)] with ζ hζ
    simpa using (hB₀ (Complex.exp ζ) (hexp_re_pos hζ.1.le hζ.2.le).le).trans (le_abs_self B₀)
  have hF_le : ∀ {ζ : ℂ}, -φ ≤ ζ.im → ζ.im ≤ φ → ‖F ζ‖ ≤ 1 := fun h1 h2 ↦
    PhragmenLindelof.horizontal_strip hfd hB (fun w hw ↦ (hF_bot w hw).le)
      (fun w hw ↦ (hF_top w hw).le) h1 h2
  have hF_lt : ∀ {ζ : ℂ}, -φ ≤ ζ.im → ζ.im ≤ φ → ‖F ζ‖ < 1 := fun {ζ} h1 h2 ↦ by
    rcases h1.eq_or_lt with h1_eq | h1_lt
    · exact hF_bot ζ h1_eq.symm
    rcases h2.eq_or_lt with h2_eq | h2_lt
    · exact hF_top ζ h2_eq
    by_contra hnot_lt
    have hnorm_eq : ‖F ζ‖ = 1 := le_antisymm (hF_le h1 h2) (le_of_not_gt hnot_lt)
    have hU_conv : Convex ℝ U :=
      (convex_Ioo (-φ) φ).linear_preimage Complex.imCLM.toLinearMap
    have hU_open : IsOpen U := isOpen_Ioo.preimage Complex.continuous_im
    have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hU_conv.isPreconnected hU_open
      (fun w hw ↦ (hF_diff hw.1.le hw.2.le).differentiableWithinAt) ⟨h1_lt, h2_lt⟩
      (fun w hw ↦ by simpa [hnorm_eq] using hF_le hw.1.le hw.2.le)
    let γ : ℝ → ℂ := fun s ↦ ((s * φ : ℝ) : ℂ) * Complex.I
    have hγ_cont : Continuous γ := by fun_prop
    have hγ1 : γ 1 = (φ : ℂ) * Complex.I := by simp [γ]
    have hγ_tendsto : Filter.Tendsto γ (𝓝[<] (1 : ℝ)) (𝓝 ((φ : ℂ) * Complex.I)) :=
      (hγ1 ▸ hγ_cont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have hF_cont_top : ContinuousAt F ((φ : ℂ) * Complex.I) :=
      (hF_diff (by simp; linarith) (by simp)).continuousAt
    have hFγ_tendsto : Filter.Tendsto (F ∘ γ) (𝓝[<] (1 : ℝ)) (𝓝 (F ζ)) :=
      tendsto_const_nhds.congr' <| by
        filter_upwards [Ioo_mem_nhdsLT (neg_lt_self zero_lt_one)] with s hs
        have hsU : γ s ∈ U := by
          simp only [U, Set.mem_preimage, Set.mem_Ioo, γ, Complex.mul_I_im, Complex.ofReal_re]
          exact ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
        exact (hconst hsU).symm
    have hneBot : (𝓝[<] (1 : ℝ)).NeBot := nhdsWithin_Iio_neBot le_rfl
    have heq_val : F ((φ : ℂ) * Complex.I) = F ζ :=
      tendsto_nhds_unique (hF_cont_top.tendsto.comp hγ_tendsto) hFγ_tendsto
    have htop_lt : ‖F ((φ : ℂ) * Complex.I)‖ < 1 := hF_top _ (by simp)
    rw [heq_val, hnorm_eq] at htop_lt
    exact lt_irrefl 1 htop_lt
  rw [W.isAThetaStable_iff]
  intro z hz_sec
  obtain ⟨hz_ne, harg⟩ := mem_leftSector_iff.mp hz_sec
  have hw_ne : -z ≠ 0 := neg_ne_zero.mpr hz_ne
  have harg_φ : |Complex.arg (-z)| ≤ φ := harg.trans hθ_le_φ
  let ζ : ℂ := Complex.log (-z)
  have hexp_ζ : Complex.exp ζ = -z := Complex.exp_log hw_ne
  have hζ_im : ζ.im = Complex.arg (-z) := Complex.log_im (-z)
  have h1 : -φ ≤ ζ.im := by rw [hζ_im]; exact (abs_le.mp harg_φ).1
  have h2 : ζ.im ≤ φ := by rw [hζ_im]; exact (abs_le.mp harg_φ).2
  have hz_re_neg : z.re < 0 := by
    have hpos := hexp_re_pos h1 h2
    rw [hexp_ζ, Complex.neg_re] at hpos; linarith
  have hdet_ne : (W.stabilityTableau.stabilityPencil z).det ≠ 0 := by
    rw [W.det_stabilityPencil hW z]; refine pow_ne_zero sHat fun h0 ↦ ?_
    have hre0 := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hre0
    nlinarith
  refine ⟨hdet_ne, ?_⟩
  have hFz : F ζ = W.stabilityFunction z := by simp [F, hexp_ζ]
  simpa [hFz] using hF_lt h1 h2

/-- Sector Phragmén–Lindelöf criterion for $L(\theta)$-stability: combines
`isAThetaStable_of_norm_ray_lt_one` with `W.stabilityLimitInf = 0`. -/
theorem isLThetaStable_of_norm_ray_lt_one {W : SinglyWTableau sHat} (hW : W.IsExplicitSinglyW)
    (hα : 0 < W.alpha) {θ m : ℝ} (hθ_pos : 0 < θ) (hθ_lt : θ < Real.pi / 2) (hm_pos : 0 < m)
    (htan : Real.tan θ ≤ m) (hinf : W.stabilityLimitInf = 0)
    (hray : ∀ t : ℝ, 0 < t → ‖W.stabilityFunction ((-t : ℂ) * (1 + (m : ℂ) * Complex.I))‖ < 1) :
    W.IsLThetaStable θ := by
  have hdet_unit : IsUnit (W.aHat + W.gammaMat).det :=
    W.det_aHat_add_gammaMat hW ▸ isUnit_iff_ne_zero.mpr (pow_ne_zero sHat hα.ne')
  exact (W.isLThetaStable_iff_stabilityLimitInf_eq_zero hdet_unit θ).mpr
    ⟨W.isAThetaStable_of_norm_ray_lt_one hW hα hθ_pos hθ_lt hm_pos htan hray, hinf⟩

end SectorCriterion

end SinglyWTableau

/-! ### 2. Trigonometric Slope Bounds and Ray Contraction Infrastructure -/

section Table3OrderThreeStability

private lemma cos_le_one_sub_sq_add_quartic {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let f : ℝ → ℝ := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t
  have hderiv : ∀ t : ℝ, HasDerivAt f (Real.sin t - (t - t ^ 3 / 6)) t := fun t ↦ by
    have h1 := HasDerivAt.add
      (HasDerivAt.sub (hasDerivAt_const t (1 : ℝ)) ((hasDerivAt_pow 2 t).div_const 2))
      ((hasDerivAt_pow 4 t).div_const 24)
    exact (h1.sub (Real.hasDerivAt_cos t)).congr_deriv (by ring)
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hderiv t).deriv, sub_nonneg]
        exact Real.sin_ge_sub_cube (interior_subset ht))
  have h0 : f 0 ≤ f x := hmono (by simp) hx hx
  simp only [f, Real.cos_zero] at h0; linarith

private lemma sin_le_sub_cube_add_quintic {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let g : ℝ → ℝ := fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t
  have hderiv : ∀ t : ℝ, HasDerivAt g (1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) t := fun t ↦ by
    have h1 := HasDerivAt.add
      (HasDerivAt.sub (hasDerivAt_id t) ((hasDerivAt_pow 3 t).div_const 6))
      ((hasDerivAt_pow 5 t).div_const 120)
    exact (h1.sub (Real.hasDerivAt_sin t)).congr_deriv (by ring)
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hderiv t).deriv, sub_nonneg]
        exact cos_le_one_sub_sq_add_quartic (interior_subset ht))
  have h0 : g 0 ≤ g x := hmono (by simp) hx hx
  simp only [g, Real.sin_zero] at h0; linarith

private lemma tan_srktase3_le : Real.tan (88.99 * Real.pi / 180) ≤ 284 / 5 := by
  set δ : ℝ := 1.01 * Real.pi / 180
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have heq : 88.99 * Real.pi / 180 = Real.pi / 2 - δ := by dsimp [δ]; ring
  rw [heq, Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
  have hδ_lo : 101 * (3141592 / 1000000) / 18000 < δ := by dsimp [δ]; linarith [Real.pi_gt_d6]
  have hδ_hi : δ < 101 * (3141593 / 1000000) / 18000 := by dsimp [δ]; linarith [Real.pi_lt_d6]
  have hδ3 : δ ^ 3 < (101 * (3141593 / 1000000 : ℝ) / 18000) ^ 3 :=
    pow_lt_pow_left₀ hδ_hi hδ_pos.le (by norm_num)
  have hsin_lb : δ - δ ^ 3 / 6 ≤ Real.sin δ := Real.sin_ge_sub_cube hδ_pos.le
  have hsin_pos : 0 < Real.sin δ := by linarith
  rw [div_le_iff₀ hsin_pos]
  linarith [Real.cos_le_one δ]

private lemma tan_msrktase3a_le : Real.tan (80.80 * Real.pi / 180) ≤ 247 / 40 := by
  set δ : ℝ := 9.20 * Real.pi / 180
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have heq : 80.80 * Real.pi / 180 = Real.pi / 2 - δ := by dsimp [δ]; ring
  rw [heq, Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
  have hδ_lo : 920 * (3141592 / 1000000) / 18000 < δ := by dsimp [δ]; linarith [Real.pi_gt_d6]
  have hδ_hi : δ < 920 * (3141593 / 1000000) / 18000 := by dsimp [δ]; linarith [Real.pi_lt_d6]
  have hδ2 : (920 * (3141592 / 1000000 : ℝ) / 18000) ^ 2 < δ ^ 2 :=
    pow_lt_pow_left₀ hδ_lo (by norm_num) (by norm_num)
  have hδ3 : δ ^ 3 < (920 * (3141593 / 1000000 : ℝ) / 18000) ^ 3 :=
    pow_lt_pow_left₀ hδ_hi hδ_pos.le (by norm_num)
  have hδ4 : δ ^ 4 < (920 * (3141593 / 1000000 : ℝ) / 18000) ^ 4 :=
    pow_lt_pow_left₀ hδ_hi hδ_pos.le (by norm_num)
  have hcos_ub : Real.cos δ ≤ 1 - δ ^ 2 / 2 + δ ^ 4 / 24 :=
    cos_le_one_sub_sq_add_quartic hδ_pos.le
  have hsin_lb : δ - δ ^ 3 / 6 ≤ Real.sin δ := Real.sin_ge_sub_cube hδ_pos.le
  have hsin_pos : 0 < Real.sin δ := by linarith
  rw [div_le_iff₀ hsin_pos]
  linarith

private lemma tan_msrktase3b_le : Real.tan (50.38 * Real.pi / 180) ≤ 151 / 125 := by
  set δ : ℝ := 5.38 * Real.pi / 180
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have heq : 50.38 * Real.pi / 180 = Real.pi / 4 + δ := by dsimp [δ]; ring
  have hδ_lo : 538 * (3141592 / 1000000) / 18000 < δ := by dsimp [δ]; linarith [Real.pi_gt_d6]
  have hδ_hi : δ < 538 * (3141593 / 1000000) / 18000 := by dsimp [δ]; linarith [Real.pi_lt_d6]
  have hδ2 : δ ^ 2 < (538 * (3141593 / 1000000 : ℝ) / 18000) ^ 2 :=
    pow_lt_pow_left₀ hδ_hi hδ_pos.le (by norm_num)
  have hδ3 : (538 * (3141592 / 1000000 : ℝ) / 18000) ^ 3 < δ ^ 3 :=
    pow_lt_pow_left₀ hδ_lo (by norm_num) (by norm_num)
  have hδ5 : δ ^ 5 < (538 * (3141593 / 1000000 : ℝ) / 18000) ^ 5 :=
    pow_lt_pow_left₀ hδ_hi hδ_pos.le (by norm_num)
  have hcos_lb : 1 - δ ^ 2 / 2 ≤ Real.cos δ := Real.one_sub_sq_div_two_le_cos
  have hsin_ub : Real.sin δ ≤ δ - δ ^ 3 / 6 + δ ^ 5 / 120 :=
    sin_le_sub_cube_add_quintic hδ_pos.le
  have hdiff_pos : 0 < Real.cos δ - Real.sin δ := by linarith
  rw [heq, Real.tan_eq_sin_div_cos, Real.sin_add, Real.cos_add, Real.sin_pi_div_four,
    Real.cos_pi_div_four]
  have h2 : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
  have hdiv : (Real.sqrt 2 / 2 * Real.cos δ + Real.sqrt 2 / 2 * Real.sin δ) /
      (Real.sqrt 2 / 2 * Real.cos δ - Real.sqrt 2 / 2 * Real.sin δ) =
      (Real.cos δ + Real.sin δ) / (Real.cos δ - Real.sin δ) := by
    have : Real.sqrt 2 / 2 ≠ 0 := h2.ne'
    field_simp
  rw [hdiv, div_le_iff₀ hdiff_pos]
  linarith

private def cMulPair (p q : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * q.1 - p.2 * q.2, p.1 * q.2 + p.2 * q.1)

private lemma cMulPair_eq (p q : ℝ × ℝ) :
    (((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) * ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I)) =
      ((cMulPair p q).1 : ℂ) + ((cMulPair p q).2 : ℂ) * Complex.I := by
  rw [cMulPair]; push_cast; linear_combination ((p.2 : ℂ) * (q.2 : ℂ)) * Complex.I_sq

private def cPowSmall (x y : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | 1 => (x, y)
  | 2 => (x ^ 2 - y ^ 2, 2 * x * y)
  | 3 => (x ^ 3 - 3 * x * y ^ 2, 3 * x ^ 2 * y - y ^ 3)
  | 4 => (x ^ 4 - 6 * x ^ 2 * y ^ 2 + y ^ 4, 4 * x ^ 3 * y - 4 * x * y ^ 3)
  | 5 => (x ^ 5 - 10 * x ^ 3 * y ^ 2 + 5 * x * y ^ 4,
      5 * x ^ 4 * y - 10 * x ^ 2 * y ^ 3 + y ^ 5)
  | 6 => (x ^ 6 - 15 * x ^ 4 * y ^ 2 + 15 * x ^ 2 * y ^ 4 - y ^ 6,
      6 * x ^ 5 * y - 20 * x ^ 3 * y ^ 3 + 6 * x * y ^ 5)
  | 7 => (x ^ 7 - 21 * x ^ 5 * y ^ 2 + 35 * x ^ 3 * y ^ 4 - 7 * x * y ^ 6,
      7 * x ^ 6 * y - 35 * x ^ 4 * y ^ 3 + 21 * x ^ 2 * y ^ 5 - y ^ 7)
  | 8 => (x ^ 8 - 28 * x ^ 6 * y ^ 2 + 70 * x ^ 4 * y ^ 4 - 28 * x ^ 2 * y ^ 6 + y ^ 8,
      8 * x ^ 7 * y - 56 * x ^ 5 * y ^ 3 + 56 * x ^ 3 * y ^ 5 - 8 * x * y ^ 7)
  | 9 => (x ^ 9 - 36 * x ^ 7 * y ^ 2 + 126 * x ^ 5 * y ^ 4 - 84 * x ^ 3 * y ^ 6 + 9 * x * y ^ 8,
      9 * x ^ 8 * y - 84 * x ^ 6 * y ^ 3 + 126 * x ^ 4 * y ^ 5 - 36 * x ^ 2 * y ^ 7 + y ^ 9)
  | _ + 10 => (0, 0)

private lemma cPowSmall_eq (x y : ℝ) {n : ℕ} (hn : n ≤ 9) :
    ((x : ℂ) + (y : ℂ) * Complex.I) ^ n =
      ((cPowSmall x y n).1 : ℂ) + ((cPowSmall x y n).2 : ℂ) * Complex.I := by
  have hstep : ∀ k : ℕ, k ≤ 8 →
      ((x : ℂ) + (y : ℂ) * Complex.I) ^ k =
        ((cPowSmall x y k).1 : ℂ) + ((cPowSmall x y k).2 : ℂ) * Complex.I →
      ((x : ℂ) + (y : ℂ) * Complex.I) ^ (k + 1) =
        ((cPowSmall x y (k + 1)).1 : ℂ) + ((cPowSmall x y (k + 1)).2 : ℂ) * Complex.I := by
    intro k hk ih
    rw [pow_succ, ih, show ((x : ℂ) + (y : ℂ) * Complex.I) =
      (((x, y).1 : ℝ) : ℂ) + (((x, y).2 : ℝ) : ℂ) * Complex.I from rfl,
      cMulPair_eq (cPowSmall x y k) (x, y)]
    interval_cases k <;> simp only [cMulPair, cPowSmall] <;> push_cast <;> ring
  interval_cases n
  · simp [cPowSmall]
  · exact hstep 0 (by omega) (by simp [cPowSmall])
  · exact hstep 1 (by omega) (hstep 0 (by omega) (by simp [cPowSmall]))
  · exact hstep 2 (by omega) (hstep 1 (by omega) (hstep 0 (by omega) (by simp [cPowSmall])))
  · exact hstep 3 (by omega) (hstep 2 (by omega) (hstep 1 (by omega)
      (hstep 0 (by omega) (by simp [cPowSmall]))))
  · exact hstep 4 (by omega) (hstep 3 (by omega) (hstep 2 (by omega)
      (hstep 1 (by omega) (hstep 0 (by omega) (by simp [cPowSmall])))))
  · exact hstep 5 (by omega) (hstep 4 (by omega) (hstep 3 (by omega)
      (hstep 2 (by omega) (hstep 1 (by omega) (hstep 0 (by omega) (by simp [cPowSmall]))))))
  · exact hstep 6 (by omega) (hstep 5 (by omega) (hstep 4 (by omega) (hstep 3 (by omega)
      (hstep 2 (by omega) (hstep 1 (by omega) (hstep 0 (by omega) (by simp [cPowSmall])))))))
  · exact hstep 7 (by omega) (hstep 6 (by omega) (hstep 5 (by omega) (hstep 4 (by omega)
      (hstep 3 (by omega) (hstep 2 (by omega) (hstep 1 (by omega)
        (hstep 0 (by omega) (by simp [cPowSmall]))))))))
  · exact hstep 8 (by omega) (hstep 7 (by omega) (hstep 6 (by omega) (hstep 5 (by omega)
      (hstep 4 (by omega) (hstep 3 (by omega) (hstep 2 (by omega) (hstep 1 (by omega)
        (hstep 0 (by omega) (by simp [cPowSmall])))))))))

private noncomputable def rayNumerPair (α β₂₂ β₃₂ m t : ℝ) : ℝ × ℝ :=
  let w := fun n ↦ cPowSmall (1 + t * α) (t * α * m) n
  let z := fun n ↦ cPowSmall (-t) (-t * m) n
  let term := fun k ↦
    let p := cMulPair (z (k + 1)) (w (8 - k))
    let c := msrktase3OptNilpotentMoment α β₂₂ β₃₂ k
    (p.1 * c, p.2 * c)
  ((w 9).1 + (term 0).1 + (term 1).1 + (term 2).1 + (term 3).1 + (term 4).1 +
      (term 5).1 + (term 6).1 + (term 7).1 + (term 8).1,
    (w 9).2 + (term 0).2 + (term 1).2 + (term 2).2 + (term 3).2 + (term 4).2 +
      (term 5).2 + (term 6).2 + (term 7).2 + (term 8).2)

private lemma msrktase3OptStabilityNumer_ray_eq (α β₂₂ β₃₂ m t : ℝ) :
    msrktase3OptStabilityNumer α β₂₂ β₃₂ ((-t : ℂ) * (1 + (m : ℂ) * Complex.I)) =
      (((rayNumerPair α β₂₂ β₃₂ m t).1 : ℝ) : ℂ) +
        (((rayNumerPair α β₂₂ β₃₂ m t).2 : ℝ) : ℂ) * Complex.I := by
  set z : ℂ := (-t : ℂ) * (1 + (m : ℂ) * Complex.I)
  have hz : z = ((-t : ℝ) : ℂ) + ((-t * m : ℝ) : ℂ) * Complex.I := by
    dsimp [z]; push_cast; ring
  have hw : 1 - z * (α : ℂ) = ((1 + t * α : ℝ) : ℂ) + ((t * α * m : ℝ) : ℂ) * Complex.I := by
    rw [hz]; push_cast; ring
  have hsum : (∑ k ∈ Finset.range 9, z ^ (k + 1) * (1 - z * (α : ℂ)) ^ (8 - k) *
      ((msrktase3OptNilpotentMoment α β₂₂ β₃₂ k : ℝ) : ℂ)) =
      ∑ k ∈ Finset.range 9,
        ((((cMulPair (cPowSmall (-t) (-t * m) (k + 1))
            (cPowSmall (1 + t * α) (t * α * m) (8 - k))).1 *
              msrktase3OptNilpotentMoment α β₂₂ β₃₂ k : ℝ) : ℂ) +
          (((cMulPair (cPowSmall (-t) (-t * m) (k + 1))
            (cPowSmall (1 + t * α) (t * α * m) (8 - k))).2 *
              msrktase3OptNilpotentMoment α β₂₂ β₃₂ k : ℝ) : ℂ) * Complex.I) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk9 : k < 9 := Finset.mem_range.mp hk
    rw [hw, hz, cPowSmall_eq _ _ (by omega), cPowSmall_eq _ _ (by omega), cMulPair_eq]
    push_cast; ring
  rw [msrktase3OptStabilityNumer_def, hsum, hw, cPowSmall_eq _ _ (by omega), rayNumerPair]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; push_cast; ring

private lemma norm_stabilityFunction_msrktase3Opt_ray_lt_one {α β₂₂ β₃₂ m t : ℝ}
    (hα : 0 < α) (ht : 0 < t)
    (hpos : 0 < ((1 + t * α) ^ 2 + (t * α * m) ^ 2) ^ 9 -
      ((rayNumerPair α β₂₂ β₃₂ m t).1 ^ 2 + (rayNumerPair α β₂₂ β₃₂ m t).2 ^ 2)) :
    ‖(msrktase3Opt α β₂₂ β₃₂).toSinglyWTableau.stabilityFunction
        ((-t : ℂ) * (1 + (m : ℂ) * Complex.I))‖ < 1 := by
  set z : ℂ := (-t : ℂ) * (1 + (m : ℂ) * Complex.I)
  have hw_eq : 1 - z * (α : ℂ) = ((1 + t * α : ℝ) : ℂ) + ((t * α * m : ℝ) : ℂ) * Complex.I := by
    dsimp [z]; push_cast; ring
  have hz_ne : 1 - z * (α : ℂ) ≠ 0 := by
    intro h0; have hre := congrArg Complex.re h0
    rw [hw_eq] at hre; simp at hre; nlinarith
  rw [msrktase3Opt_stabilityFunction α β₂₂ β₃₂ hz_ne, norm_div]
  have hden_pos : 0 < ‖(1 - z * (α : ℂ)) ^ 9‖ := by
    rw [norm_pow]; exact pow_pos (norm_pos_iff.mpr hz_ne) 9
  rw [div_lt_one hden_pos]
  have hden_sq : ‖(1 - z * (α : ℂ)) ^ 9‖ ^ 2 = ((1 + t * α) ^ 2 + (t * α * m) ^ 2) ^ 9 := by
    have h1 : ‖1 - z * (α : ℂ)‖ ^ 2 = (1 + t * α) ^ 2 + (t * α * m) ^ 2 := by
      rw [Complex.sq_norm, hw_eq, Complex.normSq_add_mul_I]
    rw [norm_pow, ← pow_mul, mul_comm 9 2, pow_mul, h1]
  have hnum_sq : ‖msrktase3OptStabilityNumer α β₂₂ β₃₂ z‖ ^ 2 =
      (rayNumerPair α β₂₂ β₃₂ m t).1 ^ 2 + (rayNumerPair α β₂₂ β₃₂ m t).2 ^ 2 := by
    rw [Complex.sq_norm, msrktase3OptStabilityNumer_ray_eq, Complex.normSq_add_mul_I]
  nlinarith [norm_nonneg (msrktase3OptStabilityNumer α β₂₂ β₃₂ z), hden_pos]

private noncomputable def srktase3SosPoly (t : ℝ) : ℝ :=
  t * (370713 / 262144 - 209312187 / 16384 * t + 2380471213 / 128 * t ^ 2 -
      20023912373 / 2 * t ^ 3 + 2476219409376 * t ^ 4 - 292964692385792 * t ^ 5 +
      15797213425041408 * t ^ 6 - 336952786275008512 * t ^ 7 +
      1931743087504130048 * t ^ 8) ^ 2 +
    t ^ 2 * (3117209 / 16384 - 1160400783 / 2048 * t + 1916603337 / 4 * t ^ 2 -
      172650724594 * t ^ 3 + 29572499894400 * t ^ 4 - 2387694759821312 * t ^ 5 +
      83129390733459456 * t ^ 6 - 996319283300532224 * t ^ 7 +
      1867539648889225216 * t ^ 8) ^ 2

private lemma srktase3_rayNumer_re (t : ℝ) :
    (rayNumerPair (18868 / 10000) (-3) (-3) (284 / 5) t).1 =
      1 + (39953 / 2500) * t + (-7035011451153 / 19531250) * t ^ 2 +
        (-1259977759303283267 / 292968750000) * t ^ 3 +
        (139583283864045476984269153 / 12207031250000000) * t ^ 4 +
        (554329432656697766167387037551 / 6103515625000000000) * t ^ 5 +
        (-28168469687963180732392648381802340717 / 476837158203125000000000) * t ^ 6 +
        (-613717835071379153452753018476939871461659 / 2384185791015625000000000000) * t ^ 7 +
        (22419861252391052437812422629253581287485821624749 /
          596046447753906250000000000000000) * t ^ 8 +
        (1803567495736861711475262214039477568844093510939433 /
          1490116119384765625000000000000000000) * t ^ 9 := by
  simp only [rayNumerPair, Nat.reduceSub, cPowSmall, cMulPair, msrktase3OptNilpotentMoment_apply]
  ring

private lemma srktase3_rayNumer_im (t : ℝ) :
    (rayNumerPair (18868 / 10000) (-3) (-3) (284 / 5) t).2 =
      (2836663 / 3125) * t + (24778847492 / 1953125) * t ^ 2 +
        (-29794823637764550719 / 366210937500) * t ^ 3 +
        (-123063378947014214270673 / 152587890625000) * t ^ 4 +
        (39259754134497056321946529285921 / 38146972656250000000) * t ^ 5 +
        (74658722427633016256659352687075991 / 11920928955078125000000) * t ^ 6 +
        (-6193952465494992043217121783894132637010027 /
          2980232238769531250000000000) * t ^ 7 +
        (-19865259410662493038215329376950365642363228509 /
          3725290298461914062500000000000) * t ^ 8 +
        (14110352523892117366306907629877296604188709046717527 /
          1862645149230957031250000000000000000) * t ^ 9 := by
  simp only [rayNumerPair, Nat.reduceSub, cPowSmall, cMulPair, msrktase3OptNilpotentMoment_apply]
  ring

/-- Global $A(88.99^\circ)$-stability of the benchmark scheme `SRKTASE3`. -/
theorem srktase3_isAThetaStable_table3 :
    srktase3.toSinglyWTableau.IsAThetaStable (88.99 * Real.pi / 180) := by
  rw [srktase3_def]
  refine SinglyWTableau.isAThetaStable_of_norm_ray_lt_one
    (ModifiedSinglyRKTaseTableau.toSinglyWTableau_isExplicitSinglyW _)
    (by norm_num [ModifiedSinglyRKTaseTableau.toSinglyWTableau_alpha, msrktase3Opt_alpha])
    (by positivity) (by linarith [Real.pi_pos]) (m := 284 / 5) (by norm_num) tan_srktase3_le
    fun t ht ↦ norm_stabilityFunction_msrktase3Opt_ray_lt_one (by norm_num) ht ?_
  have hsos : 0 ≤ srktase3SosPoly t := by unfold srktase3SosPoly; positivity
  have hquad : (1 + t * (18868 / 10000)) ^ 2 + (t * (18868 / 10000) * (284 / 5)) ^ 2 =
      1 + (4717 / 1250) * t + (1795159430609 / 156250000) * t ^ 2 := by ring
  rw [hquad, srktase3_rayNumer_re, srktase3_rayNumer_im]
  suffices hrem : 0 < (1 + (4717 / 1250) * t + (1795159430609 / 156250000) * t ^ 2) ^ 9 -
      ((1 + (39953 / 2500) * t + (-7035011451153 / 19531250) * t ^ 2 +
          (-1259977759303283267 / 292968750000) * t ^ 3 +
          (139583283864045476984269153 / 12207031250000000) * t ^ 4 +
          (554329432656697766167387037551 / 6103515625000000000) * t ^ 5 +
          (-28168469687963180732392648381802340717 / 476837158203125000000000) * t ^ 6 +
          (-613717835071379153452753018476939871461659 / 2384185791015625000000000000) * t ^ 7 +
          (22419861252391052437812422629253581287485821624749 /
            596046447753906250000000000000000) * t ^ 8 +
          (1803567495736861711475262214039477568844093510939433 /
            1490116119384765625000000000000000000) * t ^ 9) ^ 2 +
        ((2836663 / 3125) * t + (24778847492 / 1953125) * t ^ 2 +
          (-29794823637764550719 / 366210937500) * t ^ 3 +
          (-123063378947014214270673 / 152587890625000) * t ^ 4 +
          (39259754134497056321946529285921 / 38146972656250000000) * t ^ 5 +
          (74658722427633016256659352687075991 / 11920928955078125000000) * t ^ 6 +
          (-6193952465494992043217121783894132637010027 /
            2980232238769531250000000000) * t ^ 7 +
          (-19865259410662493038215329376950365642363228509 /
            3725290298461914062500000000000) * t ^ 8 +
          (14110352523892117366306907629877296604188709046717527 /
            1862645149230957031250000000000000000) * t ^ 9) ^ 2) -
      srktase3SosPoly t by linarith
  dsimp only [srktase3SosPoly]
  ring_nf
  positivity

private noncomputable def homMoment (α β₂₂ b₀ ε u v : ℝ) : ℕ → ℝ
  | 0 => (u + v) ^ 2
  | 1 => (1 / 2 - α) * (u + v) ^ 2
  | 2 => (α ^ 2 - α + 1 / 6) * (u + v) ^ 2
  | 3 => (-α ^ 2 * β₂₂ / 8 + 9 * α ^ 2 / 8 - α / 2) * (u + v) ^ 2
  | 4 => (α ^ 3 * β₂₂ / 8 - 5 * α ^ 3 / 8 + α ^ 2 * β₂₂ / 24 + 11 * α ^ 2 / 8) * (u + v) ^ 2 +
      (α ^ 2 / 12) * (b₀ * (u + v) + ε * (u - v)) * (u + v)
  | 5 => (-α ^ 4 * β₂₂ ^ 2 / 16 - α ^ 4 * β₂₂ / 2 - 7 * α ^ 4 / 16 - α ^ 3 * β₂₂ / 12 -
      23 * α ^ 3 / 12) * (u + v) ^ 2 - (α ^ 3 / 6) * (b₀ * (u + v) + ε * (u - v)) * (u + v)
  | 6 => (-α ^ 4 * β₂₂ ^ 2 / 16 - 9 * α ^ 4 * β₂₂ / 16 - α ^ 4 / 8) * (u + v) ^ 2 +
      (-5 * α ^ 4 * β₂₂ / 48 - 9 * α ^ 4 / 16) * (b₀ * (u + v) + ε * (u - v)) * (u + v) -
      (α ^ 4 / 12) * (b₀ * (u + v) + ε * (u - v)) ^ 2
  | 7 => (α ^ 5 * β₂₂ ^ 2 / 16 + 29 * α ^ 5 * β₂₂ / 48 + α ^ 5) * (u + v) ^ 2 +
      (5 * α ^ 5 * β₂₂ / 48 + 31 * α ^ 5 / 48) * (b₀ * (u + v) + ε * (u - v)) * (u + v) +
      (α ^ 5 / 12) * (b₀ * (u + v) + ε * (u - v)) ^ 2
  | 8 => (α ^ 6 * β₂₂ ^ 2 / 32 + 7 * α ^ 6 * β₂₂ / 24 + 25 * α ^ 6 / 96) * (u + v) ^ 2 +
      (α ^ 6 * β₂₂ ^ 2 / 32 + α ^ 6 * β₂₂ / 3 + 29 * α ^ 6 / 96) *
        (b₀ * (u + v) + ε * (u - v)) * (u + v) +
      (α ^ 6 * β₂₂ / 24 + α ^ 6 / 24) * (b₀ * (u + v) + ε * (u - v)) ^ 2
  | _ + 9 => 0

private lemma homMoment_eq_of_sum_one (α β₂₂ b₀ ε u v : ℝ) (huv : u + v = 1) (k : ℕ) :
    homMoment α β₂₂ b₀ ε u v k =
      msrktase3OptNilpotentMoment α β₂₂ (b₀ + ε * (u - v)) k := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
    simp only [homMoment, msrktase3OptNilpotentMoment_apply, huv] <;> ring

private noncomputable def homRayNumerPair (α β₂₂ b₀ ε m t u v : ℝ) : ℝ × ℝ :=
  let w := fun n ↦ cPowSmall (1 + t * α) (t * α * m) n
  let z := fun n ↦ cPowSmall (-t) (-t * m) n
  let term := fun k ↦
    let p := cMulPair (z (k + 1)) (w (8 - k))
    let c := homMoment α β₂₂ b₀ ε u v k
    (p.1 * c, p.2 * c)
  ((u + v) ^ 2 * (w 9).1 + (term 0).1 + (term 1).1 + (term 2).1 + (term 3).1 +
      (term 4).1 + (term 5).1 + (term 6).1 + (term 7).1 + (term 8).1,
    (u + v) ^ 2 * (w 9).2 + (term 0).2 + (term 1).2 + (term 2).2 + (term 3).2 +
      (term 4).2 + (term 5).2 + (term 6).2 + (term 7).2 + (term 8).2)

private lemma homRayNumerPair_eq_of_sum_one (α β₂₂ b₀ ε m t u v : ℝ) (huv : u + v = 1) :
    homRayNumerPair α β₂₂ b₀ ε m t u v =
      rayNumerPair α β₂₂ (b₀ + ε * (u - v)) m t := by
  simp only [homRayNumerPair, rayNumerPair, homMoment_eq_of_sum_one α β₂₂ b₀ ε u v huv, huv,
    one_pow, one_mul]

private noncomputable def msrktase3aSosPoly (t : ℝ) : ℝ :=
  t * (2965817 / 2097152 - 51191317 / 131072 * t + 266281133 / 16384 * t ^ 2 -
      3745933155 / 16384 * t ^ 3 + 2783574139 / 2048 * t ^ 4 - 7531146927 / 2048 * t ^ 5 +
      583368887 / 128 * t ^ 6 - 19155735 / 8 * t ^ 7 + 11735369 / 32 * t ^ 8) ^ 2 +
    t ^ 2 * (17562515 / 524288 - 775659287 / 262144 * t + 4487862297 / 65536 * t ^ 2 -
      5051919853 / 8192 * t ^ 3 + 10087238653 / 4096 * t ^ 4 - 2315191413 / 512 * t ^ 5 +
      952358893 / 256 * t ^ 6 - 1149971 * t ^ 7 + 458093 / 8 * t ^ 8) ^ 2

private noncomputable def msrktase3aHomRe (t u v : ℝ) : ℝ :=
  1 * v ^ 2 + 2 * u * v + 1 * u ^ 2 + (193 / 50) * t * v ^ 2 + (193 / 25) * t * u * v +
    (193 / 50) * t * u ^ 2 + (-56973231 / 250000) * t ^ 2 * v ^ 2 +
    (-56973231 / 125000) * t ^ 2 * u * v + (-56973231 / 250000) * t ^ 2 * u ^ 2 +
    (-169839801791 / 300000000) * t ^ 3 * v ^ 2 + (-169839801791 / 150000000) * t ^ 3 * u * v +
    (-169839801791 / 300000000) * t ^ 3 * u ^ 2 +
    (172340026313342859 / 64000000000000) * t ^ 4 * v ^ 2 +
    (172340026313342859 / 32000000000000) * t ^ 4 * u * v +
    (172340026313342859 / 64000000000000) * t ^ 4 * u ^ 2 +
    (3024457229861901387 / 640000000000000) * t ^ 5 * v ^ 2 +
    (6048913602570151491 / 640000000000000) * t ^ 5 * u * v +
    (378057046588531263 / 80000000000000) * t ^ 5 * u ^ 2 +
    (-8845479951568166402689347 / 1024000000000000000000) * t ^ 6 * v ^ 2 +
    (-8845468922019805868665719 / 512000000000000000000) * t ^ 6 * u * v +
    (-8845457892471445334642091 / 1024000000000000000000) * t ^ 6 * u ^ 2 +
    (-1831797322907219045375060920167 / 800000000000000000000000000) * t ^ 7 * v ^ 2 +
    (-7326625976103846976503374713167 / 1600000000000000000000000000) * t ^ 7 * u * v +
    (-1831515665267326360494993704487 / 800000000000000000000000000) * t ^ 7 * u ^ 2 +
    (-1931464326526624717891950868326189801 / 64000000000000000000000000000000) * t ^ 8 * v ^ 2 +
    (-7725930302109839624860813718477362551 / 128000000000000000000000000000000) * t ^ 8 * u * v +
    (-1931500824497152418570248306096083261 / 64000000000000000000000000000000) * t ^ 8 * u ^ 2 +
    (304262467854869058800377989547951029 / 64000000000000000000000000000000000) * t ^ 9 * v ^ 2 +
    (541077342750606847764409491638054529 / 128000000000000000000000000000000000) * t ^ 9 * u * v +
    (-4215404520965908233174726996800157 / 8000000000000000000000000000000000) * t ^ 9 * u ^ 2

private noncomputable def msrktase3aHomIm (t u v : ℝ) : ℝ :=
  (47671 / 2000) * t * v ^ 2 + (47671 / 1000) * t * u * v + (47671 / 2000) * t * u ^ 2 +
    (236873 / 3125) * t ^ 2 * v ^ 2 + (473746 / 3125) * t ^ 2 * u * v +
    (236873 / 3125) * t ^ 2 * u ^ 2 + (-12996917649859 / 12000000000) * t ^ 3 * v ^ 2 +
    (-12996917649859 / 6000000000) * t ^ 3 * u * v +
    (-12996917649859 / 12000000000) * t ^ 3 * u ^ 2 +
    (-805652859262797 / 400000000000) * t ^ 4 * v ^ 2 +
    (-805652859262797 / 200000000000) * t ^ 4 * u * v +
    (-805652859262797 / 400000000000) * t ^ 4 * u ^ 2 +
    (584258424612815325789 / 128000000000000000) * t ^ 5 * v ^ 2 +
    (1168516683642451955877 / 128000000000000000) * t ^ 5 * u * v +
    (73032282378704578761 / 16000000000000000) * t ^ 5 * u ^ 2 +
    (159044878455318756699903 / 12800000000000000000) * t ^ 6 * v ^ 2 +
    (159044680140112795806531 / 6400000000000000000) * t ^ 6 * u * v +
    (159044481824906834913159 / 12800000000000000000) * t ^ 6 * u ^ 2 +
    (-35119122737252660036582571102807 / 32000000000000000000000000000) * t ^ 7 * v ^ 2 +
    (-140465691093144543002758465455807 / 64000000000000000000000000000) * t ^ 7 * u * v +
    (-35113722811670512474020837301527 / 32000000000000000000000000000) * t ^ 7 * u ^ 2 +
    (20495389794972198553367331933705183 / 200000000000000000000000000000) * t ^ 8 * v ^ 2 +
    (81982333763980975844798952822218433 / 400000000000000000000000000000) * t ^ 8 * u * v +
    (20495777086687824408089915457144363 / 200000000000000000000000000000) * t ^ 8 * u ^ 2 +
    (1539805480331721872664116958403736907 /
      2560000000000000000000000000000000000) * t ^ 9 * v ^ 2 +
    (2738273516035892075754826018044577407 /
      5120000000000000000000000000000000000) * t ^ 9 * u * v +
    (-21333235837338093465598071236562531 / 320000000000000000000000000000000000) * t ^ 9 * u ^ 2

private lemma msrktase3a_homRayNumer_re (t u v : ℝ) :
    (homRayNumerPair (54 / 100) (-61 / 10) (-275034 / 100000) (4 / 1000000) (247 / 40) t u v).1 =
      msrktase3aHomRe t u v := by
  simp only [homRayNumerPair, Nat.reduceSub, homMoment, cPowSmall, cMulPair,
    msrktase3aHomRe]
  ring

private lemma msrktase3a_homRayNumer_im (t u v : ℝ) :
    (homRayNumerPair (54 / 100) (-61 / 10) (-275034 / 100000) (4 / 1000000) (247 / 40) t u v).2 =
      msrktase3aHomIm t u v := by
  simp only [homRayNumerPair, Nat.reduceSub, homMoment, cPowSmall, cMulPair,
    msrktase3aHomIm]
  ring

private lemma msrktase3a_ray_lt_one_of_abs_sub_lt {β₃₂ : ℝ}
    (hb : |β₃₂ - (-275034 / 100000)| < 4 / 1000000) {t : ℝ} (ht : 0 < t) :
    ‖(msrktase3Opt (54 / 100) (-61 / 10) β₃₂).toSinglyWTableau.stabilityFunction
        ((-t : ℂ) * (1 + ((247 / 40 : ℝ) : ℂ) * Complex.I))‖ < 1 := by
  refine norm_stabilityFunction_msrktase3Opt_ray_lt_one (by norm_num) ht ?_
  set ε : ℝ := 4 / 1000000
  set b₀ : ℝ := -275034 / 100000
  let u : ℝ := (ε + (β₃₂ - b₀)) / (2 * ε)
  let v : ℝ := (ε - (β₃₂ - b₀)) / (2 * ε)
  have hε : 0 < ε := by norm_num [ε]
  have habs := abs_lt.mp hb
  have hu : 0 < u := div_pos (by linarith [habs.1]) (by positivity)
  have hv : 0 < v := div_pos (by linarith [habs.2]) (by positivity)
  have huv : u + v = 1 := by dsimp [u, v]; field_simp; ring
  have hb_eq : β₃₂ = b₀ + ε * (u - v) := by dsimp [u, v]; field_simp; ring
  rw [hb_eq, ← homRayNumerPair_eq_of_sum_one (54 / 100) (-61 / 10) b₀ ε (247 / 40) t u v huv]
  have hsos : 0 ≤ msrktase3aSosPoly t := by unfold msrktase3aSosPoly; positivity
  have hquad : (1 + t * (54 / 100)) ^ 2 + (t * (54 / 100) * (247 / 40)) ^ 2 =
      1 + (27 / 25) * t + (45641961 / 4000000) * t ^ 2 := by ring
  rw [hquad, msrktase3a_homRayNumer_re, msrktase3a_homRayNumer_im]
  suffices hrem : 0 < (u + v) ^ 4 *
      ((1 + (27 / 25) * t + (45641961 / 4000000) * t ^ 2) ^ 9 - msrktase3aSosPoly t) -
      (msrktase3aHomRe t u v ^ 2 + msrktase3aHomIm t u v ^ 2) by
    rw [huv, one_pow, one_mul] at hrem; linarith
  dsimp only [msrktase3aHomRe, msrktase3aHomIm, msrktase3aSosPoly]
  ring_nf
  positivity

/-- Global $L(80.80^\circ)$-stability of `MSRKTASE3a` (`msrktase3a`). -/
theorem msrktase3a_isLThetaStable_repaired :
    msrktase3a.toSinglyWTableau.IsLThetaStable (80.80 * Real.pi / 180) := by
  have hinf := msrktase3a_order_and_stabilityLimitInf.2.2.2.2.1
  have hb : |msrktase3aBeta32 - (-275034 / 100000)| < 4 / 1000000 := by
    have hlo : (14637876 / 100 : ℝ) < Real.sqrt 21426743065 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hhi : Real.sqrt 21426743065 < (14637877 / 100 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [msrktase3aBeta32_def, abs_lt]; constructor <;> linarith
  rw [msrktase3a_def] at hinf ⊢
  exact SinglyWTableau.isLThetaStable_of_norm_ray_lt_one
    (ModifiedSinglyRKTaseTableau.toSinglyWTableau_isExplicitSinglyW _)
    (by norm_num [ModifiedSinglyRKTaseTableau.toSinglyWTableau_alpha, msrktase3Opt_alpha])
    (by positivity) (by linarith [Real.pi_pos]) (m := 247 / 40) (by norm_num) tan_msrktase3a_le
    hinf fun t ht ↦ msrktase3a_ray_lt_one_of_abs_sub_lt hb ht

/-- Global $A(80.80^\circ)$-stability of `MSRKTASE3a` (`msrktase3a`). -/
theorem msrktase3a_isAThetaStable_repaired :
    msrktase3a.toSinglyWTableau.IsAThetaStable (80.80 * Real.pi / 180) :=
  msrktase3a_isLThetaStable_repaired.1

/-- Global $A(80.80^\circ)$-stability of the rounded 5-decimal scheme `msrktase3aRounded`. -/
theorem msrktase3aRounded_isAThetaStable_repaired :
    msrktase3aRounded.toSinglyWTableau.IsAThetaStable (80.80 * Real.pi / 180) := by
  rw [msrktase3aRounded_def]
  exact SinglyWTableau.isAThetaStable_of_norm_ray_lt_one
    (ModifiedSinglyRKTaseTableau.toSinglyWTableau_isExplicitSinglyW _)
    (by norm_num [ModifiedSinglyRKTaseTableau.toSinglyWTableau_alpha, msrktase3Opt_alpha])
    (by positivity) (by linarith [Real.pi_pos]) (m := 247 / 40) (by norm_num) tan_msrktase3a_le
    fun t ht ↦ msrktase3a_ray_lt_one_of_abs_sub_lt (by norm_num) ht

/-- Sharpness of the global stability angle of `MSRKTASE3a`: neither `msrktase3a` nor
`msrktase3aRounded` is $A(80.82^\circ)$-stable, witnessed at $z_1 = -221 / 250 + (547 / 100) i$. -/
theorem not_msrktase3a_isAThetaStable_8082 :
    ¬ msrktase3a.toSinglyWTableau.IsAThetaStable (80.82 * Real.pi / 180) ∧
      ¬ msrktase3aRounded.toSinglyWTableau.IsAThetaStable (80.82 * Real.pi / 180) := by
  have hb := abs_lt.mp msrktase3aBeta32_approx
  let z₁ : ℂ := (-221 / 250 : ℝ) + (547 / 100 : ℝ) * Complex.I
  have hz₁_sec : z₁ ∈ leftSector (80.82 * Real.pi / 180) := by
    rw [mem_leftSector_iff]
    have hw_ne : -z₁ ≠ 0 := by intro h0; have := congrArg Complex.re h0; simp [z₁] at this
    refine ⟨neg_ne_zero.mp hw_ne, ?_⟩
    set θ : ℝ := 80.82 * Real.pi / 180
    have hcos_lt : Real.cos θ < Real.cos |Complex.arg (-z₁)| := by
      have hcos_arg : Real.cos |Complex.arg (-z₁)| = (221 / 250) / ‖-z₁‖ := by
        rw [Real.cos_abs, Complex.cos_arg hw_ne]; simp [z₁]; norm_num
      have hnorm_sq : ‖-z₁‖ ^ 2 = (221 / 250 : ℝ) ^ 2 + (547 / 100 : ℝ) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [z₁]; ring
      set δ : ℝ := 9.18 * Real.pi / 180
      have hδ_pos : 0 < δ := by dsimp [δ]; positivity
      have hδ_lo : 918 * (3141592 / 1000000) / 18000 < δ := by
        dsimp [δ]; linarith [Real.pi_gt_d6]
      have hδ_hi : δ < 918 * (3141593 / 1000000) / 18000 := by
        dsimp [δ]; linarith [Real.pi_lt_d6]
      have hδ3 : (918 * (3141592 / 1000000 : ℝ) / 18000) ^ 3 < δ ^ 3 :=
        pow_lt_pow_left₀ hδ_lo (by norm_num) (by norm_num)
      have hδ5 : δ ^ 5 < (918 * (3141593 / 1000000 : ℝ) / 18000) ^ 5 :=
        pow_lt_pow_left₀ hδ_hi hδ_pos.le (by norm_num)
      have hcos_eq : Real.cos θ = Real.sin δ := by
        rw [← Real.sin_pi_div_two_sub]; congr 1; dsimp [θ, δ]; ring
      have hsin_ub : Real.sin δ ≤ δ - δ ^ 3 / 6 + δ ^ 5 / 120 :=
        sin_le_sub_cube_add_quintic hδ_pos.le
      have hsin_nn : 0 ≤ Real.sin δ :=
        (Real.sin_pos_of_pos_of_lt_pi hδ_pos (by linarith [Real.pi_gt_d6])).le
      have hsin_num : Real.sin δ <
          918 * (3141593 / 1000000 : ℝ) / 18000 -
            (918 * (3141592 / 1000000 : ℝ) / 18000) ^ 3 / 6 +
            (918 * (3141593 / 1000000 : ℝ) / 18000) ^ 5 / 120 := by linarith
      have hsq_lt : Real.sin δ ^ 2 * ‖-z₁‖ ^ 2 < (221 / 250 : ℝ) ^ 2 := by
        rw [hnorm_sq]; nlinarith
      rw [hcos_eq, hcos_arg, lt_div_iff₀ (norm_pos_iff.mpr hw_ne)]
      nlinarith [mul_nonneg hsin_nn (norm_nonneg (-z₁)), mul_pow (Real.sin δ) ‖-z₁‖ 2]
    exact ((Real.strictAntiOn_cos.lt_iff_gt ⟨by positivity, by dsimp [θ]; linarith [Real.pi_pos]⟩
      ⟨abs_nonneg _, Complex.abs_arg_le_pi (-z₁)⟩).mp hcos_lt).le
  have hz₁_ne : 1 - z₁ * ((54 / 100 : ℝ) : ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp [z₁] at this; norm_num at this
  have hden_pos : 0 < ‖(1 - z₁ * ((54 / 100 : ℝ) : ℂ)) ^ 9‖ := by
    rw [norm_pow]; exact pow_pos (norm_pos_iff.mpr hz₁_ne) 9
  have hden_sq : ‖(1 - z₁ * ((54 / 100 : ℝ) : ℂ)) ^ 9‖ ^ 2 < 2185429000 := by
    have h1 : ‖1 - z₁ * ((54 / 100 : ℝ) : ℂ)‖ ^ 2 =
        (1 + (221 / 250 : ℝ) * (54 / 100)) ^ 2 + ((547 / 100 : ℝ) * (54 / 100)) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [z₁]; ring
    rw [norm_pow, ← pow_mul, mul_comm 9 2, pow_mul, h1]; norm_num
  have hgt_a : 1 < ‖msrktase3a.toSinglyWTableau.stabilityFunction z₁‖ := by
    rw [msrktase3a_def, msrktase3Opt_stabilityFunction _ _ _ hz₁_ne, norm_div, one_lt_div hden_pos]
    set N₁ := msrktase3OptStabilityNumer (54 / 100) (-61 / 10) msrktase3aBeta32 z₁
    have hN_sq : ‖N₁‖ ^ 2 = N₁.re ^ 2 + N₁.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hre : 13030 < -N₁.re := by
      simp only [N₁, msrktase3OptStabilityNumer_def, Finset.sum_range_succ, Finset.sum_range_zero,
        zero_add, msrktase3OptNilpotentMoment_apply, z₁]
      norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, pow_succ]; nlinarith [hb.1, hb.2]
    have him : 44910 < -N₁.im := by
      simp only [N₁, msrktase3OptStabilityNumer_def, Finset.sum_range_succ, Finset.sum_range_zero,
        zero_add, msrktase3OptNilpotentMoment_apply, z₁]
      norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, pow_succ]; nlinarith [hb.1, hb.2]
    nlinarith [norm_nonneg N₁]
  have hgt_r : 1 < ‖msrktase3aRounded.toSinglyWTableau.stabilityFunction z₁‖ := by
    rw [msrktase3aRounded_def, msrktase3Opt_stabilityFunction _ _ _ hz₁_ne, norm_div,
      one_lt_div hden_pos]
    set N₁ := msrktase3OptStabilityNumer (54 / 100) (-61 / 10) (-275034 / 100000) z₁
    have hN_sq : ‖N₁‖ ^ 2 = N₁.re ^ 2 + N₁.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hre : 13030 < -N₁.re := by
      simp only [N₁, msrktase3OptStabilityNumer_def, Finset.sum_range_succ, Finset.sum_range_zero,
        zero_add, msrktase3OptNilpotentMoment_apply, z₁]
      norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, pow_succ]
    have him : 44910 < -N₁.im := by
      simp only [N₁, msrktase3OptStabilityNumer_def, Finset.sum_range_succ, Finset.sum_range_zero,
        zero_add, msrktase3OptNilpotentMoment_apply, z₁]
      norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, pow_succ]
    nlinarith [norm_nonneg N₁]
  exact ⟨fun hT ↦ not_lt_of_ge (hT z₁ hz₁_sec).2.le hgt_a,
    fun hT ↦ not_lt_of_ge (hT z₁ hz₁_sec).2.le hgt_r⟩

private noncomputable def msrktase3bSosPoly (t : ℝ) : ℝ :=
  t * (2965819 / 2097152 - 265061765 / 2097152 * t + 6347869267 / 4194304 * t ^ 2 -
      11697586783 / 2097152 * t ^ 3 + 16890065853 / 2097152 * t ^ 4 -
      10461762859 / 2097152 * t ^ 5 + 2838828677 / 2097152 * t ^ 6 -
      316567373 / 2097152 * t ^ 7 + 19546563 / 4194304 * t ^ 8) ^ 2 +
    t ^ 2 * (81292525 / 4194304 - 545615357 / 1048576 * t + 13835510955 / 4194304 * t ^ 2 -
      15680574697 / 2097152 * t ^ 3 + 14737789729 / 2097152 * t ^ 4 -
      755955963 / 262144 * t ^ 5 + 2142413415 / 4194304 * t ^ 6 -
      138086965 / 4194304 * t ^ 7 + 1303075 / 4194304 * t ^ 8) ^ 2

private noncomputable def msrktase3bHomRe (t u v : ℝ) : ℝ :=
  1 * v ^ 2 + 2 * u * v + 1 * u ^ 2 + (101 / 25) * t * v ^ 2 + (202 / 25) * t * u * v +
    (101 / 25) * t * u ^ 2 + (-30271956 / 9765625) * t ^ 2 * v ^ 2 +
    (-60543912 / 9765625) * t ^ 2 * u * v + (-30271956 / 9765625) * t ^ 2 * u ^ 2 +
    (-14387309189 / 732421875) * t ^ 3 * v ^ 2 + (-28774618378 / 732421875) * t ^ 3 * u * v +
    (-14387309189 / 732421875) * t ^ 3 * u ^ 2 +
    (-8003781052874929 / 572204589843750) * t ^ 4 * v ^ 2 +
    (-8003781052874929 / 286102294921875) * t ^ 4 * u * v +
    (-8003781052874929 / 572204589843750) * t ^ 4 * u ^ 2 +
    (-188699136440540347 / 686645507812500000) * t ^ 5 * v ^ 2 +
    (-1886991359120109463 / 3433227539062500000) * t ^ 5 * u * v +
    (-58968479807337983 / 214576721191406250) * t ^ 5 * u ^ 2 +
    (-25808172569182748462549 / 4656612873077392578125) * t ^ 6 * v ^ 2 +
    (-258081726016704410263391 / 23283064365386962890625) * t ^ 6 * u * v +
    (-129040863170790667950646 / 23283064365386962890625) * t ^ 6 * u ^ 2 +
    (-518067612428945726224816966085137 / 41909515857696533203125000000000) * t ^ 7 * v ^ 2 +
    (-215861505867219163641364845129329 / 8731149137020111083984375000000) * t ^ 7 * u * v +
    (-25296270299497375784931986495866 / 2046363078989088535308837890625) * t ^ 7 * u ^ 2 +
    (-1248879904201789033217663798221379273 /
      454747350886464118957519531250000000) * t ^ 8 * v ^ 2 +
    (-4683299714781812275731659334078480769 /
      852651282912120223045349121093750000) * t ^ 8 * u * v +
    (-731765592001080535292320550647331168 /
      266453525910037569701671600341796875) * t ^ 8 * u ^ 2 +
    (-14882232533081287969247238089119 /
      10231815394945442676544189453125000000000) * t ^ 9 * v ^ 2 +
    (-1093980382107582345572105105273 /
      2131628207280300557613372802734375000000) * t ^ 9 * u * v +
    (940539712137808237212168883241 /
      999200722162640886381268501281738281250) * t ^ 9 * u ^ 2

private noncomputable def msrktase3bHomIm (t u v : ℝ) : ℝ :=
  (15251 / 3125) * t * v ^ 2 + (30502 / 3125) * t * u * v + (15251 / 3125) * t * u ^ 2 +
    (1273987 / 78125) * t ^ 2 * v ^ 2 + (2547974 / 78125) * t ^ 2 * u * v +
    (1273987 / 78125) * t ^ 2 * u ^ 2 + (990950249987 / 91552734375) * t ^ 3 * v ^ 2 +
    (1981900499974 / 91552734375) * t ^ 3 * u * v +
    (990950249987 / 91552734375) * t ^ 3 * u ^ 2 +
    (-4209333193364 / 762939453125) * t ^ 4 * v ^ 2 +
    (-8418666386728 / 762939453125) * t ^ 4 * u * v +
    (-4209333193364 / 762939453125) * t ^ 4 * u ^ 2 +
    (-360993614488789154897 / 429153442382812500000) * t ^ 5 * v ^ 2 +
    (-3609936134776783341413 / 2145767211914062500000) * t ^ 5 * u * v +
    (-112810503895802347933 / 134110450744628906250) * t ^ 5 * u ^ 2 +
    (11762324531232618853609 / 1341104507446289062500) * t ^ 6 * v ^ 2 +
    (117623245460391992955931 / 6705522537231445312500) * t ^ 6 * u * v +
    (29405811402114449343943 / 3352761268615722656250) * t ^ 6 * u ^ 2 +
    (8329262266942778223038834415502759 / 5238689482212066650390625000000000) * t ^ 7 * v ^ 2 +
    (3470525955628757654463890360120903 / 1091393642127513885498046875000000) * t ^ 7 * u * v +
    (406702261722424729848051669553462 / 255795384873636066913604736328125) * t ^ 7 * u ^ 2 +
    (-583367794132406863013859537536151 / 227373675443232059478759765625000) * t ^ 8 * v ^ 2 +
    (-729209754191533121845600485651701 / 142108547152020037174224853515625) * t ^ 8 * u * v +
    (-1823024414293894064595053676170752 / 710542735760100185871124267578125) * t ^ 8 * u ^ 2 +
    (31001998323516436962075805468657559 /
      1278976924368180334568023681640625000000000) * t ^ 9 * v ^ 2 +
    (2278930791913724852694942823858753 /
      266453525910037569701671600341796875000000) * t ^ 9 * u * v +
    (-1959290080576360019624687206028401 /
      124900090270330110797658562660217285156250) * t ^ 9 * u ^ 2

private lemma msrktase3b_homRayNumer_re (t u v : ℝ) :
    (homRayNumerPair (56 / 100) (6131 / 14700) (-803347009 / 100000000) (1 / 100000000)
        (151 / 125) t u v).1 =
      msrktase3bHomRe t u v := by
  simp only [homRayNumerPair, Nat.reduceSub, homMoment, cPowSmall, cMulPair,
    msrktase3bHomRe]
  ring

private lemma msrktase3b_homRayNumer_im (t u v : ℝ) :
    (homRayNumerPair (56 / 100) (6131 / 14700) (-803347009 / 100000000) (1 / 100000000)
        (151 / 125) t u v).2 =
      msrktase3bHomIm t u v := by
  simp only [homRayNumerPair, Nat.reduceSub, homMoment, cPowSmall, cMulPair,
    msrktase3bHomIm]
  ring

/-- Global $L(50.38^\circ)$-stability of `MSRKTASE3b` (`msrktase3b`). -/
theorem msrktase3b_isLThetaStable_table3 :
    msrktase3b.toSinglyWTableau.IsLThetaStable (50.38 * Real.pi / 180) := by
  have hinf := msrktase3b_properties.2.2.2.2.2.1
  have hb22 : msrktase3bBeta22 = 6131 / 14700 := by rw [msrktase3bBeta22_def]; norm_num
  have hb32 : |msrktase3bBeta32 - (-803347009 / 100000000)| < 1 / 100000000 := by
    have hlo : (156341934620 / 100 : ℝ) < Real.sqrt 2444280052086382841 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hhi : Real.sqrt 2444280052086382841 < (156341934621 / 100 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [msrktase3bBeta32_def, abs_lt]; constructor <;> linarith
  rw [msrktase3b_def, hb22] at hinf ⊢
  refine SinglyWTableau.isLThetaStable_of_norm_ray_lt_one
    (ModifiedSinglyRKTaseTableau.toSinglyWTableau_isExplicitSinglyW _)
    (by norm_num [ModifiedSinglyRKTaseTableau.toSinglyWTableau_alpha, msrktase3Opt_alpha])
    (by positivity) (by linarith [Real.pi_pos]) (m := 151 / 125) (by norm_num) tan_msrktase3b_le
    hinf fun t ht ↦ norm_stabilityFunction_msrktase3Opt_ray_lt_one (by norm_num) ht ?_
  set ε : ℝ := 1 / 100000000
  set b₀ : ℝ := -803347009 / 100000000
  let u : ℝ := (ε + (msrktase3bBeta32 - b₀)) / (2 * ε)
  let v : ℝ := (ε - (msrktase3bBeta32 - b₀)) / (2 * ε)
  have habs := abs_lt.mp hb32
  have hu : 0 < u := div_pos (by linarith [habs.1]) (by norm_num [ε])
  have hv : 0 < v := div_pos (by linarith [habs.2]) (by norm_num [ε])
  have huv : u + v = 1 := by dsimp [u, v]; field_simp; ring
  have hb_eq : msrktase3bBeta32 = b₀ + ε * (u - v) := by dsimp [u, v]; field_simp; ring
  rw [hb_eq, ← homRayNumerPair_eq_of_sum_one (56 / 100) (6131 / 14700) b₀ ε (151 / 125) t u v huv]
  have hsos : 0 ≤ msrktase3bSosPoly t := by unfold msrktase3bSosPoly; positivity
  have hquad : (1 + t * (56 / 100)) ^ 2 + (t * (56 / 100) * (151 / 125)) ^ 2 =
      1 + (28 / 25) * t + (7531496 / 9765625) * t ^ 2 := by ring
  rw [hquad, msrktase3b_homRayNumer_re, msrktase3b_homRayNumer_im]
  suffices hrem : 0 < (u + v) ^ 4 *
      ((1 + (28 / 25) * t + (7531496 / 9765625) * t ^ 2) ^ 9 - msrktase3bSosPoly t) -
      (msrktase3bHomRe t u v ^ 2 + msrktase3bHomIm t u v ^ 2) by
    rw [huv, one_pow, one_mul] at hrem; linarith
  dsimp only [msrktase3bHomRe, msrktase3bHomIm, msrktase3bSosPoly]
  ring_nf
  positivity

/-- Global $A(50.38^\circ)$-stability of `MSRKTASE3b` (`msrktase3b`). -/
theorem msrktase3b_isAThetaStable_table3 :
    msrktase3b.toSinglyWTableau.IsAThetaStable (50.38 * Real.pi / 180) :=
  msrktase3b_isLThetaStable_table3.1

private lemma one_lt_norm_stabilityFunction_msrktase3Opt {α β₂₂ β₃₂ : ℝ} {z : ℂ}
    (hz : 1 - z * (α : ℂ) ≠ 0)
    (hsq : Complex.normSq (1 - z * (α : ℂ)) ^ 9 <
      (msrktase3OptStabilityNumer α β₂₂ β₃₂ z).re ^ 2 +
        (msrktase3OptStabilityNumer α β₂₂ β₃₂ z).im ^ 2) :
    1 < ‖(msrktase3Opt α β₂₂ β₃₂).toSinglyWTableau.stabilityFunction z‖ := by
  rw [msrktase3Opt_stabilityFunction α β₂₂ β₃₂ hz, norm_div,
    one_lt_div (norm_pos_iff.mpr (pow_ne_zero 9 hz))]
  have hden_sq : ‖(1 - z * (α : ℂ)) ^ 9‖ ^ 2 = Complex.normSq (1 - z * (α : ℂ)) ^ 9 := by
    rw [norm_pow, ← pow_mul, mul_comm 9 2, pow_mul, Complex.normSq_eq_norm_sq]
  have hnum_sq : ‖msrktase3OptStabilityNumer α β₂₂ β₃₂ z‖ ^ 2 =
      (msrktase3OptStabilityNumer α β₂₂ β₃₂ z).re ^ 2 +
        (msrktase3OptStabilityNumer α β₂₂ β₃₂ z).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  nlinarith [norm_nonneg ((1 - z * (α : ℂ)) ^ 9),
    norm_nonneg (msrktase3OptStabilityNumer α β₂₂ β₃₂ z)]

private lemma msrktase3Opt_not_isAStable_of_gt {α β₂₂ β₃₂ : ℝ} {z : ℂ} (hz_re : z.re ≤ 0)
    (hgt : 1 < ‖(msrktase3Opt α β₂₂ β₃₂).toSinglyWTableau.stabilityFunction z‖) :
    ¬ (msrktase3Opt α β₂₂ β₃₂).toSinglyWTableau.IsAStable :=
  fun hA ↦ not_lt_of_ge (SinglyWTableau.isAStable_iff.mp hA z hz_re).2 hgt

private lemma msrktase3Opt_not_isAStable_at_three_I (α β₂₂ β₃₂ : ℝ)
    (hsq : Complex.normSq (1 - (3 * Complex.I) * (α : ℂ)) ^ 9 <
      (msrktase3OptStabilityNumer α β₂₂ β₃₂ (3 * Complex.I)).re ^ 2 +
        (msrktase3OptStabilityNumer α β₂₂ β₃₂ (3 * Complex.I)).im ^ 2) :
    ¬ (msrktase3Opt α β₂₂ β₃₂).toSinglyWTableau.IsAStable :=
  msrktase3Opt_not_isAStable_of_gt (z := 3 * Complex.I) (by simp)
    (one_lt_norm_stabilityFunction_msrktase3Opt
      (by intro h0; have := congrArg Complex.re h0; norm_num at this) hsq)

/-- `srktase3` is not $A$-stable (`θ = 88.99° < 90°`), witnessed at `z = i / 10`. -/
theorem srktase3_not_isAStable : ¬ srktase3.toSinglyWTableau.IsAStable := by
  rw [srktase3_def]; refine msrktase3Opt_not_isAStable_of_gt (z := Complex.I / 10) (by simp)
    (one_lt_norm_stabilityFunction_msrktase3Opt
      (by intro h0; have := congrArg Complex.re h0; norm_num at this) ?_)
  simp only [msrktase3OptStabilityNumer_def, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, msrktase3OptNilpotentMoment_apply, Complex.normSq_apply]
  norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im, pow_succ]

/-- `msrktase3a` is not $A$-stable and fails $A(88.23^\circ)$-stability (along with
`msrktase3aRounded`): at `z₀ = -1 / 2 + 5 i`, `|arg(-z₀)| < 88.23°` while `‖R̂(z₀)‖ > 1`. -/
theorem msrktase3a_not_isAStable_and_not_isAThetaStable_table3 :
    ¬ msrktase3a.toSinglyWTableau.IsAStable ∧
      ¬ msrktase3a.toSinglyWTableau.IsAThetaStable (88.23 * Real.pi / 180) ∧
      ¬ msrktase3aRounded.toSinglyWTableau.IsAThetaStable (88.23 * Real.pi / 180) := by
  have hb := abs_lt.mp msrktase3aBeta32_approx
  have hnotA : ¬ msrktase3a.toSinglyWTableau.IsAStable := by
    rw [msrktase3a_def]; apply msrktase3Opt_not_isAStable_at_three_I
    simp only [msrktase3OptStabilityNumer_def, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, msrktase3OptNilpotentMoment_apply, Complex.normSq_apply]
    norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, pow_succ]; nlinarith [hb.1, hb.2]
  let z₀ : ℂ := (-1 / 2 : ℝ) + 5 * Complex.I
  have hz₀_sec : z₀ ∈ leftSector (88.23 * Real.pi / 180) := by
    rw [mem_leftSector_iff]
    have hw_ne : -z₀ ≠ 0 := by intro h0; have := congrArg Complex.re h0; simp [z₀] at this
    refine ⟨neg_ne_zero.mp hw_ne, ?_⟩; set θ : ℝ := 88.23 * Real.pi / 180
    have hcos_lt : Real.cos θ < Real.cos |Complex.arg (-z₀)| := by
      have hcos_arg : Real.cos |Complex.arg (-z₀)| = (1 / 2) / ‖-z₀‖ := by
        rw [Real.cos_abs, Complex.cos_arg hw_ne]; simp [z₀]; norm_num
      have hnorm_lt : ‖-z₀‖ < 21 / 2 := by
        have hsq : ‖-z₀‖ ^ 2 = 101 / 4 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [z₀]; norm_num
        nlinarith [norm_nonneg (-z₀)]
      have hsin_le : Real.cos θ ≤ 1.77 * 4 / 180 := by
        rw [show Real.cos θ = Real.sin (1.77 * Real.pi / 180) by
          rw [← Real.cos_pi_div_two_sub]; congr 1; dsimp only [θ]; ring]
        have h2 := Real.sin_le (x := 1.77 * Real.pi / 180) (by positivity)
        have hpi := Real.pi_lt_four; linarith
      rw [hcos_arg, lt_div_iff₀ (norm_pos_iff.mpr hw_ne)]; nlinarith [norm_nonneg (-z₀)]
    exact ((Real.strictAntiOn_cos.lt_iff_gt ⟨by positivity, by dsimp [θ]; linarith [Real.pi_pos]⟩
      ⟨abs_nonneg _, Complex.abs_arg_le_pi (-z₀)⟩).mp hcos_lt).le
  have hz₀_ne : 1 - z₀ * ((54 / 100 : ℝ) : ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp [z₀] at this; norm_num at this
  have hgt_a : 1 < ‖msrktase3a.toSinglyWTableau.stabilityFunction z₀‖ := by
    rw [msrktase3a_def]; apply one_lt_norm_stabilityFunction_msrktase3Opt hz₀_ne
    set N₀ := msrktase3OptStabilityNumer (54 / 100) (-61 / 10) msrktase3aBeta32 z₀
    have hden : Complex.normSq (1 - z₀ * ((54 / 100 : ℝ) : ℂ)) ^ 9 < 352000000 := by
      simp only [Complex.normSq_apply, z₀]; norm_num [Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
    have hsum : 30500 < -N₀.re - N₀.im := by
      simp only [N₀, msrktase3OptStabilityNumer_def, Finset.sum_range_succ, Finset.sum_range_zero,
        zero_add, msrktase3OptNilpotentMoment_apply, z₀]
      norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, pow_succ]; nlinarith [hb.1, hb.2]
    nlinarith [sq_nonneg (N₀.re - N₀.im)]
  have hgt_r : 1 < ‖msrktase3aRounded.toSinglyWTableau.stabilityFunction z₀‖ := by
    rw [msrktase3aRounded_def]; apply one_lt_norm_stabilityFunction_msrktase3Opt hz₀_ne
    simp only [msrktase3OptStabilityNumer_def, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, msrktase3OptNilpotentMoment_apply, Complex.normSq_apply, z₀]
    norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, pow_succ]
  exact ⟨hnotA, fun hT ↦ not_lt_of_ge (hT z₀ hz₀_sec).2.le hgt_a,
    fun hT ↦ not_lt_of_ge (hT z₀ hz₀_sec).2.le hgt_r⟩

/-- `msrktase3b` is not $A$-stable (`θ = 50.38° < 90°`), witnessed at `z = 3 i`. -/
theorem msrktase3b_not_isAStable : ¬ msrktase3b.toSinglyWTableau.IsAStable := by
  have hb1 : -(1563419347 : ℝ) < -Real.sqrt 2444280052086382841 := by
    have hhi : Real.sqrt 2444280052086382841 < (1563419347 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hb2 : -Real.sqrt 2444280052086382841 < -(1563419346 : ℝ) := by
    have hlo : (1563419346 : ℝ) < Real.sqrt 2444280052086382841 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  rw [msrktase3b_def]; apply msrktase3Opt_not_isAStable_at_three_I
  simp only [msrktase3OptStabilityNumer_def, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, msrktase3OptNilpotentMoment_apply, Complex.normSq_apply, msrktase3bBeta22_def,
    msrktase3bBeta32_def]
  norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, pow_succ]; nlinarith

end Table3OrderThreeStability

end Papers.arxiv_2407_01785
