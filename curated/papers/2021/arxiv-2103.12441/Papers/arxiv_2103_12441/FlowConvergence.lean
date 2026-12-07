module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre-Louis Antonsanti, Joan Glaunès,
   Thomas Benseghir, Vincent Jugnon, Irène Kaltenmark, "Partial Matching in the Space of
   Varifolds", arXiv:2103.12441 (v1), https://arxiv.org/abs/2103.12441. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Papers.arxiv_2103_12441.VelocityFlow

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Weak Compactness, $C^1$ Flow Convergence, and Gaussian Admissible Velocity Spaces

Formalization of the analytical flow-convergence properties and Gaussian reproducing-kernel
velocity spaces underlying the LDDMM variational existence argument in `arXiv:2103.12441v1`,
Section 2.4 and Section 3, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2103_12441.exists_weakSubseq_of_norm_le`,
  `Papers.arxiv_2103_12441.exists_weakSubseq_of_velocityEnergy_le`,
  `Papers.arxiv_2103_12441.velocityEnergy_le_of_weakTendsto`: weak sequential compactness of
  norm/energy-bounded subsets in `VelocitySpace V` and weak lower semicontinuity of
  `velocityEnergy`.
* `Papers.arxiv_2103_12441.tendstoUniformlyOn_velocityFlow_of_weakTendsto`,
  `Papers.arxiv_2103_12441.tendstoUniformlyOn_flowEndpoint_of_weakTendsto`,
  `Papers.arxiv_2103_12441.tendstoUniformlyOn_velocityFlowFDeriv_of_weakTendsto`,
  `Papers.arxiv_2103_12441.tendstoUniformlyOn_fderiv_flowEndpoint_of_weakTendsto`: weak
  convergence in $L_V^2$ implies uniform $C^1$ convergence of the Carathéodory flows $\phi_t^{v_n}$
  and endpoint diffeomorphisms $\phi_1^{v_n}$ on compact subsets of $\mathbb{R}^d$.
* `Papers.arxiv_2103_12441.GaussianVelocitySpace`,
  `Papers.arxiv_2103_12441.isAdmissibleVelocitySpace_gaussian`,
  `Papers.arxiv_2103_12441.nontrivial_gaussianVelocitySpace`,
  `Papers.arxiv_2103_12441.exists_gaussianVelocitySpace_apply_zero_ne_zero`: concrete nontrivial
  Hilbert space of smooth Gaussian vector fields on $\mathbb{R}^d$ instantiating
  `IsAdmissibleVelocitySpace`.

## Source correspondence

In `template.tex` (`arXiv:2103.12441v1`), Section 2.4
(lines 320–349: direct variational method on $L_V^2$ and uniform convergence
of $\phi_1^{v_n}$ and $d_x \phi_1^{v_n}$ on compact shapes under weak convergence
$v_n \rightharpoonup v$ in $L_V^2$) and Section 3 (line 370: non-rigid Gaussian vector-field
Hilbert spaces).
-/

public section

namespace Papers.arxiv_2103_12441

noncomputable section

open Bornology Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Weak Sequential Compactness and Weak Lower Semicontinuity on `VelocitySpace V` -/

private lemma surjective_inclusionInDoubleDual_of_hilbert {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := by
  intro Φ
  let e := InnerProductSpace.toDual ℝ H
  let ψ : StrongDual ℝ H := Φ.comp e.toLinearIsometry.toContinuousLinearMap
  refine ⟨e.symm ψ, ContinuousLinearMap.ext fun f ↦ ?_⟩
  have h1 : NormedSpace.inclusionInDoubleDual ℝ H (e.symm ψ) f = f (e.symm ψ) := rfl
  rw [h1, ← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := e.symm ψ) (y := f),
    real_inner_comm]
  change ⟪e.symm ψ, e.symm f⟫ = Φ f
  rw [InnerProductSpace.toDual_symm_apply]
  change Φ (e (e.symm f)) = Φ f
  rw [e.apply_symm_apply]

private lemma tendsto_dual_of_weakTendsto {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {u : ℕ → E} {u₀ : E}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E u₀)))
    (f : StrongDual ℝ E) :
    Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f u₀)) :=
  ((WeakBilin.eval (topDualPairing ℝ E).flip f).continuous.tendsto
    (toWeakSpace ℝ E u₀)).comp hw

/-- Every norm-bounded sequence in `VelocitySpace V` admits a weakly convergent subsequence with
the same norm bound on the limit. -/
theorem exists_weakSubseq_of_norm_le {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {v : ℕ → VelocitySpace V} {R : ℝ} (hv : ∀ n, ‖v n‖ ≤ R) :
    ∃ (v₀ : VelocitySpace V) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (VelocitySpace V) (v (φ k))) atTop
        (𝓝 (toWeakSpace ℝ (VelocitySpace V) v₀)) ∧
      ‖v₀‖ ≤ R := by
  have hcomp : IsCompact (toWeakSpace ℝ (VelocitySpace V) '' closedBall 0 R) :=
    TauCeti.isCompact_toWeakSpace_closedBall surjective_inclusionInDoubleDual_of_hilbert 0 R
  have hseq := TauCeti.isSeqCompact_toWeakSpace_of_isCompact hcomp
  have hmem : ∀ n, toWeakSpace ℝ (VelocitySpace V) (v n) ∈
      toWeakSpace ℝ (VelocitySpace V) '' closedBall 0 R :=
    fun n ↦ ⟨v n, mem_closedBall_zero_iff.mpr (hv n), rfl⟩
  obtain ⟨_, ⟨v₀, hv₀, rfl⟩, φ, hφ, hlim⟩ := hseq hmem
  exact ⟨v₀, φ, hφ, hlim, mem_closedBall_zero_iff.mp hv₀⟩

/-- Weak sequential lower semicontinuity bound for `velocityEnergy` on `VelocitySpace V`. -/
theorem velocityEnergy_le_of_weakTendsto {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {v : ℕ → VelocitySpace V} {v₀ : VelocitySpace V} {B : ℝ}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (VelocitySpace V) (v n)) atTop
      (𝓝 (toWeakSpace ℝ (VelocitySpace V) v₀)))
    (hB : ∀ᶠ n in atTop, velocityEnergy (v n) ≤ B) :
    velocityEnergy v₀ ≤ B := by
  have hB_nonneg : 0 ≤ B := by
    obtain ⟨n, hn⟩ := hB.exists
    linarith [velocityEnergy_eq_norm_sq (v n), sq_nonneg ‖v n‖]
  rw [velocityEnergy_eq_norm_sq]
  rcases (norm_nonneg v₀).eq_or_lt with hv₀ | hv₀_pos
  · rw [← hv₀]; linarith
  · let f : StrongDual ℝ (VelocitySpace V) :=
      InnerProductSpace.toDual ℝ (VelocitySpace V) v₀
    have hlim : Tendsto (fun n ↦ ⟪v₀, v n⟫) atTop (𝓝 (‖v₀‖ ^ 2)) := by
      have hf := tendsto_dual_of_weakTendsto hw f
      simpa only [f, InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq] using hf
    have hle_ev : ∀ᶠ n in atTop, ⟪v₀, v n⟫ ≤ ‖v₀‖ * Real.sqrt B := by
      filter_upwards [hB] with n hn
      rw [velocityEnergy_eq_norm_sq] at hn
      have hvn : ‖v n‖ ≤ Real.sqrt B := by
        rw [← Real.sqrt_sq (norm_nonneg (v n))]
        exact Real.sqrt_le_sqrt hn
      exact (real_inner_le_norm v₀ (v n)).trans (mul_le_mul_of_nonneg_left hvn hv₀_pos.le)
    have hnorm_le : ‖v₀‖ ≤ Real.sqrt B := by nlinarith [le_of_tendsto hlim hle_ev]
    calc ‖v₀‖ ^ 2 ≤ Real.sqrt B ^ 2 := pow_le_pow_left₀ (norm_nonneg v₀) hnorm_le 2
      _ = B := Real.sq_sqrt hB_nonneg

/-- Every kinetic-energy-bounded sequence in `VelocitySpace V` admits a weakly convergent
subsequence preserving the energy bound. -/
theorem exists_weakSubseq_of_velocityEnergy_le {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {v : ℕ → VelocitySpace V} {B : ℝ} (hv : ∀ n, velocityEnergy (v n) ≤ B) :
    ∃ (v₀ : VelocitySpace V) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (VelocitySpace V) (v (φ k))) atTop
        (𝓝 (toWeakSpace ℝ (VelocitySpace V) v₀)) ∧
      velocityEnergy v₀ ≤ B := by
  have hB0 : 0 ≤ B := by linarith [hv 0, velocityEnergy_eq_norm_sq (v 0), sq_nonneg ‖v 0‖]
  have hnorm : ∀ n, ‖v n‖ ≤ Real.sqrt B := fun n ↦ by
    rw [← Real.sqrt_sq (norm_nonneg (v n))]
    exact Real.sqrt_le_sqrt (by rw [← velocityEnergy_eq_norm_sq]; exact hv n)
  obtain ⟨v₀, φ, hφ, hlim, hv₀⟩ := exists_weakSubseq_of_norm_le hnorm
  refine ⟨v₀, φ, hφ, hlim, ?_⟩
  rw [velocityEnergy_eq_norm_sq]
  exact (pow_le_pow_left₀ (norm_nonneg v₀) hv₀ 2).trans_eq (Real.sq_sqrt hB0)

/-! ### 2. Weak Convergence Implies Uniform $C^1$ Flow Convergence on Compacts -/

private lemma tendstoUniformlyOn_zero_of_equicontinuous {X F : Type*}
    [PseudoMetricSpace X] [SeminormedAddCommGroup F] {S : Set X} (hS : IsCompact S)
    {g : ℕ → X → F} (hpt : ∀ p ∈ S, Tendsto (fun n ↦ g n p) atTop (𝓝 0))
    (hequi : ∀ ε > 0, ∃ δ > 0, ∀ n, ∀ p ∈ S, ∀ q ∈ S, dist p q < δ → ‖g n p - g n q‖ < ε) :
    TendstoUniformlyOn g 0 atTop S := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ_eq⟩ := hequi (ε / 2) (half_pos hε)
  obtain ⟨t, htS, hcov⟩ := hS.elim_nhds_subcover (fun c ↦ ball c δ) (fun c _ ↦ ball_mem_nhds c hδ)
  have hfin : ∀ᶠ n in atTop, ∀ c ∈ t, ‖g n c‖ < ε / 2 := by
    rw [Filter.eventually_all_finset]
    intro c hc
    simpa only [sub_zero] using
      (tendsto_iff_norm_sub_tendsto_zero.mp (hpt c (htS c hc))).eventually
        (gt_mem_nhds (half_pos hε))
  filter_upwards [hfin] with n hn p hp
  obtain ⟨c, hct, hpc⟩ := mem_iUnion₂.mp (hcov hp)
  rw [Pi.zero_apply, dist_zero_left]
  calc ‖g n p‖ = ‖(g n p - g n c) + g n c‖ := by rw [sub_add_cancel]
    _ ≤ ‖g n p - g n c‖ + ‖g n c‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hδ_eq n p hp c (htS c hct) (mem_ball.mp hpc)) (hn c hct)
    _ = ε := add_halves ε

private lemma tendsto_clm_of_weakTendsto {H F : Type*}
    [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {u : ℕ → H} {u₀ : H}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H u₀)))
    (L : H →L[ℝ] F) :
    Tendsto (fun n ↦ L (u n)) atTop (𝓝 (L u₀)) := by
  let b := Module.Free.chooseBasis ℝ F
  have hpi : Tendsto (fun n i ↦ (b.coord i) (L (u n))) atTop
      (𝓝 (fun i ↦ (b.coord i) (L u₀))) :=
    tendsto_pi_nhds.mpr fun i ↦
      tendsto_dual_of_weakTendsto hw (((b.coord i).toContinuousLinearMap).comp L)
  have hcont : Continuous (fun f : _ → ℝ ↦ ∑ i, f i • b i) := by fun_prop
  simpa only [Function.comp_def, Module.Basis.coord_apply, Module.Basis.sum_repr] using
    ((hcont.tendsto _).comp hpi)

private lemma exists_norm_bound_of_weakTendsto {H : Type*}
    [SeminormedAddCommGroup H] [NormedSpace ℝ H] {u : ℕ → H} {u₀ : H}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H u₀))) :
    ∃ R : ℝ, 0 ≤ R ∧ ‖u₀‖ ≤ R ∧ ∀ n, ‖u n‖ ≤ R := by
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp hw.isBounded_range_of_toWeakSpace
  refine ⟨max (max 0 R₀) ‖u₀‖, (le_max_left 0 R₀).trans (le_max_left _ _), le_max_right _ _,
    fun n ↦ (hR₀ (u n) (mem_range_self n)).trans ((le_max_right 0 R₀).trans (le_max_left _ _))⟩

private lemma norm_intervalIntegral_le_sqrt_of_le {V F : Type*}
    [NormedAddCommGroup V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {w : VelocitySpace V} {B : ℝ} (hB : 0 ≤ B)
    (hf_le : ∀ s ∈ Icc (0 : ℝ) 1, ‖f s‖ ≤ B * ‖w s‖)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) :
    ‖∫ s in a..b, f s‖ ≤ B * Real.sqrt (b - a) * ‖w‖ := by
  have hiw : IntervalIntegrable (fun s ↦ B * ‖w s‖) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (IntegrableOn.mono_set (((integrableOn_velocity w).norm).const_mul B)
        (Icc_subset_Icc ha.1 hb.2))
  have hpt : ∀ᵐ s ∂volume, s ∈ Ioc a b → ‖f s‖ ≤ B * ‖w s‖ :=
    Filter.Eventually.of_forall fun s hs ↦ hf_le s ⟨ha.1.trans hs.1.le, hs.2.trans hb.2⟩
  calc ‖∫ s in a..b, f s‖
      ≤ ∫ s in a..b, B * ‖w s‖ := intervalIntegral.norm_integral_le_of_norm_le hab hpt hiw
    _ = B * ∫ s in a..b, ‖w s‖ := intervalIntegral.integral_const_mul B _
    _ ≤ B * (Real.sqrt (b - a) * ‖w‖) :=
        mul_le_mul_of_nonneg_left (intervalIntegral_norm_le_sqrt_mul_norm w ha.1 hab hb.2) hB
    _ = B * Real.sqrt (b - a) * ‖w‖ := by ring

private lemma norm_intervalIntegral_sub_le_sqrt {V F : Type*}
    [NormedAddCommGroup V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {w : VelocitySpace V} {B : ℝ} (hB : 0 ≤ B)
    (hf_int : IntegrableOn f (Icc (0 : ℝ) 1))
    (hf_le : ∀ s ∈ Icc (0 : ℝ) 1, ‖f s‖ ≤ B * ‖w s‖)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Icc (0 : ℝ) 1) :
    ‖(∫ s in (0 : ℝ)..t₁, f s) - (∫ s in (0 : ℝ)..t₂, f s)‖ ≤
      B * Real.sqrt |t₁ - t₂| * ‖w‖ := by
  have hi02 : IntervalIntegrable f volume 0 t₂ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht₂.1).mpr
      (hf_int.mono_set (Icc_subset_Icc_right ht₂.2))
  have hi21 : IntervalIntegrable f volume t₂ t₁ :=
    (hf_int.mono_set (uIcc_subset_Icc ht₂ ht₁)).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals hi02 hi21, add_sub_cancel_left]
  rcases le_total t₂ t₁ with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact norm_intervalIntegral_le_sqrt_of_le hB hf_le ht₂ ht₁ hle
  · rw [intervalIntegral.integral_symm, norm_neg, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact norm_intervalIntegral_le_sqrt_of_le hB hf_le ht₁ ht₂ hle

private lemma tendstoUniformlyOn_paramIntegral_of_weakTendsto {V E F : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [PseudoMetricSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Φ : ℝ → E → (V →L[ℝ] F)} {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hΦ_meas : ∀ (w : VelocitySpace V) (x : E),
      AEStronglyMeasurable (fun s ↦ Φ s x (w s)) (volume.restrict (Icc (0 : ℝ) 1)))
    (hΦ_norm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : E) (u : V), ‖Φ s x u‖ ≤ M₁ * ‖u‖)
    (hΦ_lip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (x₁ x₂ : E) (u : V),
      ‖Φ s x₁ u - Φ s x₂ u‖ ≤ M₂ * ‖u‖ * dist x₁ x₂)
    {v : ℕ → VelocitySpace V} {v₀ : VelocitySpace V}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (VelocitySpace V) (v n)) atTop
      (𝓝 (toWeakSpace ℝ (VelocitySpace V) v₀)))
    {K : Set E} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n (p : ℝ × E) ↦ ∫ s in (0 : ℝ)..p.1, Φ s p.2 ((v n - v₀) s))
      0 atTop (Icc (0 : ℝ) 1 ×ˢ K) := by
  have hint : ∀ (w : VelocitySpace V) (x : E),
      IntegrableOn (fun s ↦ Φ s x (w s)) (Icc (0 : ℝ) 1) := fun w x ↦
    (((integrableOn_velocity w).norm).const_mul M₁).mono' (hΦ_meas w x)
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs; exact hΦ_norm s hs x (w s))
  have hnorm0 : ∀ (w : VelocitySpace V) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : E),
      ‖∫ s in (0 : ℝ)..t, Φ s x (w s)‖ ≤ M₁ * ‖w‖ := fun w {t} ht x ↦ by
    have h0 := norm_intervalIntegral_le_sqrt_of_le hM₁ (fun s hs ↦ hΦ_norm s hs x (w s))
      ⟨le_rfl, zero_le_one⟩ ht ht.1
    rw [sub_zero] at h0
    exact h0.trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hM₁ (Real.sqrt_le_one.mpr ht.2)) (norm_nonneg w))
  have hpt : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ K,
      Tendsto (fun n ↦ ∫ s in (0 : ℝ)..p.1, Φ s p.2 ((v n - v₀) s)) atTop (𝓝 0) := by
    rintro ⟨t, x⟩ ⟨ht, -⟩
    let L : VelocitySpace V →L[ℝ] F := LinearMap.mkContinuous
      { toFun := fun w ↦ ∫ s in (0 : ℝ)..t, Φ s x (w s)
        map_add' := fun w₁ w₂ ↦ by
          have hae : ∀ᵐ s ∂volume, s ∈ uIoc 0 t →
              Φ s x ((w₁ + w₂) s) = Φ s x (w₁ s) + Φ s x (w₂ s) := by
            filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (Lp.coeFn_add w₁ w₂)]
              with s hs hsu
            rw [uIoc_of_le ht.1] at hsu
            rw [hs ⟨hsu.1.le, hsu.2.trans ht.2⟩, Pi.add_apply, map_add]
          rw [intervalIntegral.integral_congr_ae hae,
            intervalIntegral.integral_add
              ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
                ((hint w₁ x).mono_set (Icc_subset_Icc_right ht.2)))
              ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
                ((hint w₂ x).mono_set (Icc_subset_Icc_right ht.2)))]
        map_smul' := fun c w ↦ by
          have hae : ∀ᵐ s ∂volume, s ∈ uIoc 0 t → Φ s x ((c • w) s) = c • Φ s x (w s) := by
            filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (Lp.coeFn_smul c w)]
              with s hs hsu
            rw [uIoc_of_le ht.1] at hsu
            rw [hs ⟨hsu.1.le, hsu.2.trans ht.2⟩, Pi.smul_apply, map_smul]
          rw [RingHom.id_apply, intervalIntegral.integral_congr_ae hae,
            intervalIntegral.integral_smul] }
      M₁ (fun w ↦ hnorm0 w ht x)
    have hL := (tendsto_clm_of_weakTendsto hw L).sub_const (L v₀)
    have hL_eq : ∀ n, L (v n) - L v₀ = ∫ s in (0 : ℝ)..t, Φ s x ((v n - v₀) s) := fun n ↦ by
      rw [← map_sub]; rfl
    simpa only [sub_self, hL_eq] using hL
  obtain ⟨R, hR0, hv₀R, hvR⟩ := exists_norm_bound_of_weakTendsto hw
  refine tendstoUniformlyOn_zero_of_equicontinuous (isCompact_Icc.prod hK) hpt ?_
  intro ε hε
  let W := 2 * R
  have hW : 0 ≤ W := by positivity
  let A := M₁ * W + M₂ * W + 1
  have hA : 0 < A := by dsimp [A]; positivity
  let η := ε / (3 * A)
  have hη : 0 < η := div_pos hε (by positivity)
  refine ⟨min η (η ^ 2), lt_min hη (sq_pos_of_pos hη), ?_⟩
  rintro n ⟨t₁, x₁⟩ ⟨ht₁, -⟩ ⟨t₂, x₂⟩ ⟨ht₂, -⟩ hdist
  let w := v n - v₀
  have hwW : ‖w‖ ≤ W :=
    (norm_sub_le _ _).trans ((add_le_add (hvR n) hv₀R).trans_eq (two_mul R).symm)
  have ht_lt : |t₁ - t₂| < η ^ 2 := by
    have h1 : dist t₁ t₂ ≤ dist (t₁, x₁) (t₂, x₂) := by rw [Prod.dist_eq]; exact le_max_left _ _
    rw [Real.dist_eq] at h1
    exact h1.trans_lt (hdist.trans_le (min_le_right _ _))
  have hx_lt : dist x₁ x₂ < η := by
    have h2 : dist x₁ x₂ ≤ dist (t₁, x₁) (t₂, x₂) := by rw [Prod.dist_eq]; exact le_max_right _ _
    exact h2.trans_lt (hdist.trans_le (min_le_left _ _))
  have htime : ‖(∫ s in (0 : ℝ)..t₁, Φ s x₁ (w s)) - (∫ s in (0 : ℝ)..t₂, Φ s x₁ (w s))‖ ≤
      M₁ * W * η := by
    have hsq : Real.sqrt |t₁ - t₂| ≤ η := by
      rw [← Real.sqrt_sq hη.le]; exact Real.sqrt_le_sqrt ht_lt.le
    calc ‖(∫ s in (0 : ℝ)..t₁, Φ s x₁ (w s)) - (∫ s in (0 : ℝ)..t₂, Φ s x₁ (w s))‖
        ≤ M₁ * Real.sqrt |t₁ - t₂| * ‖w‖ :=
          norm_intervalIntegral_sub_le_sqrt hM₁ (hint w x₁) (fun s hs ↦ hΦ_norm s hs x₁ (w s))
            ht₁ ht₂
      _ ≤ M₁ * η * W := mul_le_mul (mul_le_mul_of_nonneg_left hsq hM₁) hwW (norm_nonneg _)
          (mul_nonneg hM₁ hη.le)
      _ = M₁ * W * η := by ring
  have hspace : ‖(∫ s in (0 : ℝ)..t₂, Φ s x₁ (w s)) - (∫ s in (0 : ℝ)..t₂, Φ s x₂ (w s))‖ ≤
      M₂ * W * η := by
    have hi1 : IntervalIntegrable (fun s ↦ Φ s x₁ (w s)) volume 0 t₂ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht₂.1).mpr
        ((hint w x₁).mono_set (Icc_subset_Icc_right ht₂.2))
    have hi2 : IntervalIntegrable (fun s ↦ Φ s x₂ (w s)) volume 0 t₂ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht₂.1).mpr
        ((hint w x₂).mono_set (Icc_subset_Icc_right ht₂.2))
    rw [← intervalIntegral.integral_sub hi1 hi2]
    have h0 := norm_intervalIntegral_le_sqrt_of_le (mul_nonneg hM₂ dist_nonneg)
      (fun s hs ↦ (hΦ_lip s hs x₁ x₂ (w s)).trans_eq (by ring)) ⟨le_rfl, zero_le_one⟩ ht₂ ht₂.1
    rw [sub_zero] at h0
    calc ‖∫ s in (0 : ℝ)..t₂, (Φ s x₁ (w s) - Φ s x₂ (w s))‖
        ≤ (M₂ * dist x₁ x₂) * Real.sqrt t₂ * ‖w‖ := h0
      _ ≤ (M₂ * dist x₁ x₂) * 1 * ‖w‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.sqrt_le_one.mpr ht₂.2) (mul_nonneg hM₂ dist_nonneg)) (norm_nonneg w)
      _ ≤ (M₂ * η) * 1 * W := mul_le_mul
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx_lt.le hM₂) zero_le_one)
          hwW (norm_nonneg _) (by positivity)
      _ = M₂ * W * η := by ring
  calc ‖(∫ s in (0 : ℝ)..t₁, Φ s x₁ (w s)) - (∫ s in (0 : ℝ)..t₂, Φ s x₂ (w s))‖
      ≤ ‖(∫ s in (0 : ℝ)..t₁, Φ s x₁ (w s)) - (∫ s in (0 : ℝ)..t₂, Φ s x₁ (w s))‖ +
          ‖(∫ s in (0 : ℝ)..t₂, Φ s x₁ (w s)) - (∫ s in (0 : ℝ)..t₂, Φ s x₂ (w s))‖ := by
        simpa only [sub_add_sub_cancel] using
          norm_add_le ((∫ s in (0 : ℝ)..t₁, Φ s x₁ (w s)) - (∫ s in (0 : ℝ)..t₂, Φ s x₁ (w s)))
            ((∫ s in (0 : ℝ)..t₂, Φ s x₁ (w s)) - (∫ s in (0 : ℝ)..t₂, Φ s x₂ (w s)))
    _ ≤ M₁ * W * η + M₂ * W * η := add_le_add htime hspace
    _ ≤ A * η := by dsimp [A]; nlinarith
    _ = ε / 3 := by dsimp [η]; field_simp [hA.ne']
    _ < ε := by linarith

section FlowConvergence

private lemma continuous_eval_family {V E F : Type*}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {T : E → V →L[ℝ] F} {C : ℝ} (hC : 0 ≤ C)
    (hnorm : ∀ x u, ‖T x u‖ ≤ C * ‖u‖)
    (hlip : ∀ u x y, ‖T x u - T y u‖ ≤ C * ‖u‖ * ‖x - y‖) :
    Continuous (fun p : V × E ↦ T p.2 p.1) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let M := C + C * ‖p₀.1‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨ε / M, div_pos hε hM, fun p hp ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hp
  rw [dist_eq_norm]
  have hsplit : T p.2 p.1 - T p₀.2 p₀.1 = T p.2 (p.1 - p₀.1) + (T p.2 p₀.1 - T p₀.2 p₀.1) := by
    rw [map_sub]; abel
  rw [hsplit]
  calc ‖T p.2 (p.1 - p₀.1) + (T p.2 p₀.1 - T p₀.2 p₀.1)‖
      ≤ ‖T p.2 (p.1 - p₀.1)‖ + ‖T p.2 p₀.1 - T p₀.2 p₀.1‖ := norm_add_le _ _
    _ ≤ C * ‖p.1 - p₀.1‖ + C * ‖p₀.1‖ * ‖p.2 - p₀.2‖ :=
        add_le_add (hnorm p.2 (p.1 - p₀.1)) (hlip p₀.1 p.2 p₀.2)
    _ ≤ C * (ε / M) + C * ‖p₀.1‖ * (ε / M) :=
        add_le_add (mul_le_mul_of_nonneg_left hp.1.le hC)
          (mul_le_mul_of_nonneg_left hp.2.le (mul_nonneg hC (norm_nonneg _)))
    _ < M * (ε / M) := by dsimp [M]; nlinarith [div_pos hε hM]
    _ = ε := mul_div_cancel₀ ε hM.ne'

private lemma sub_eq_add_three {G : Type*} [AddCommGroup G] (a b c g : G) :
    a - g = (c - g) + (b - c) + (a - b) := by abel

private lemma norm_add_three_le {G : Type*} [SeminormedAddCommGroup G] (a b c : G)
    {α β γ : ℝ} (ha : ‖a‖ ≤ α) (hb : ‖b‖ ≤ β) (hc : ‖c‖ ≤ γ) :
    ‖a + b + c‖ ≤ α + β + γ :=
  ((norm_add_le (a + b) c).trans (add_le_add (norm_add_le a b) le_rfl)).trans
    (add_le_add (add_le_add ha hb) hc)

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [FunLike V (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))]
  [IsAdmissibleVelocitySpace d V]

private lemma continuous_velocity_eval :
    Continuous (fun p : V × EuclideanSpace ℝ (Fin d) ↦
      (p.1 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) p.2) := by
  have hc := continuous_eval_family (T := velocityEvalCLM d V) (velocityBound_nonneg d V)
    (fun x u ↦ by rw [velocityEvalCLM_apply]; exact norm_velocity_apply_le u x)
    (fun u x y ↦ by
      rw [velocityEvalCLM_apply, velocityEvalCLM_apply]; exact norm_velocity_sub_le u x y)
  simpa only [velocityEvalCLM_apply] using hc

private lemma continuous_velocity_fderiv_eval :
    Continuous (fun p : V × EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (p.1 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) p.2) := by
  have hc := continuous_eval_family (T := velocityFDerivCLM d V) (velocityBound_nonneg d V)
    (fun x u ↦ by rw [velocityFDerivCLM_apply]; exact norm_velocity_fderiv_le u x)
    (fun u x y ↦ by
      rw [velocityFDerivCLM_apply, velocityFDerivCLM_apply]
      exact norm_velocity_fderiv_sub_le u x y)
  simpa only [velocityFDerivCLM_apply] using hc

private lemma intervalIntegrable_velocity_along_cont (w : VelocitySpace V)
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContinuousOn γ (Icc (0 : ℝ) 1))
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun s ↦ (w s) (γ s)) volume 0 r := by
  have hint : IntegrableOn (fun s ↦ (w s) (γ s)) (Icc (0 : ℝ) 1) :=
    (((integrableOn_velocity w).norm).const_mul (velocityBound d V)).mono'
      (continuous_velocity_eval.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable w).prodMk (hγ.aestronglyMeasurable measurableSet_Icc)))
      (Filter.Eventually.of_forall fun s ↦ norm_velocity_apply_le (w s) (γ s))
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
    (hint.mono_set (Icc_subset_Icc_right hr.2))

private lemma intervalIntegrable_fderiv_comp_along_cont (w : VelocitySpace V)
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContinuousOn γ (Icc (0 : ℝ) 1))
    {J : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hJ : ContinuousOn J (Icc (0 : ℝ) 1)) {M : ℝ} (hJ_le : ∀ s ∈ Icc (0 : ℝ) 1, ‖J s‖ ≤ M)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable
      (fun s ↦ (fderiv ℝ (w s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (γ s)).comp (J s)) volume 0 r := by
  have hcomp_cont : Continuous (fun p :
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) ×
        (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) ↦ p.1.comp p.2) :=
    (isBoundedBilinearMap_comp (𝕜 := ℝ)).continuous
  have hmeas := hcomp_cont.comp_aestronglyMeasurable
    ((continuous_velocity_fderiv_eval.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable w).prodMk (hγ.aestronglyMeasurable measurableSet_Icc))).prodMk
        (hJ.aestronglyMeasurable measurableSet_Icc))
  have hint : IntegrableOn
      (fun s ↦ (fderiv ℝ (w s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (γ s)).comp (J s)) (Icc (0 : ℝ) 1) := by
    refine (((integrableOn_velocity w).norm).const_mul (velocityBound d V * M)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    calc ‖(fderiv ℝ (w s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
            (γ s)).comp (J s)‖
        ≤ ‖fderiv ℝ (w s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (γ s)‖ * ‖J s‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (velocityBound d V * ‖w s‖) * M :=
          mul_le_mul (norm_velocity_fderiv_le (w s) (γ s)) (hJ_le s hs) (norm_nonneg _)
            (mul_nonneg (velocityBound_nonneg d V) (norm_nonneg _))
      _ = (velocityBound d V * M) * ‖w s‖ := by ring
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
    (hint.mono_set (Icc_subset_Icc_right hr.2))

private lemma intervalIntegrable_mul_cont {k u : ℝ → ℝ} {r : ℝ}
    (hk : IntegrableOn k (Icc (0 : ℝ) 1)) (hu : ContinuousOn u (Icc (0 : ℝ) 1))
    (hr : r ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun s ↦ k s * u s) volume 0 r := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  have hprod : IntegrableOn (fun s ↦ k s * u s) (Icc (0 : ℝ) 1) :=
    (hk.norm.mul_const (max B 0)).mono'
      (hk.aestronglyMeasurable.mul (hu.aestronglyMeasurable measurableSet_Icc))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left ((hB s hs).trans (le_max_left B 0)) (norm_nonneg _))
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
    (hprod.mono_set (Icc_subset_Icc_right hr.2))

private lemma intervalIntegral_velocityBound_le (w : VelocitySpace V) {R : ℝ} (hwR : ‖w‖ ≤ R)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    (∫ s in (0 : ℝ)..r, velocityBound d V * ‖w s‖) ≤ velocityBound d V * R := by
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (((intervalIntegral_norm_le_sqrt_mul_norm w le_rfl hr.1 hr.2).trans
      (mul_le_of_le_one_left (norm_nonneg _)
        (Real.sqrt_le_one.mpr (by linarith [hr.2])))).trans hwR)
    (velocityBound_nonneg d V)

/-- Weak convergence in `VelocitySpace V` implies uniform convergence of the Carathéodory flow
$(t, x) \mapsto \phi_t^{v_n}(x)$ on $[0, 1] \times K$ for every compact $K \subseteq \mathbb{R}^d$.
-/
theorem tendstoUniformlyOn_velocityFlow_of_weakTendsto
    {v : ℕ → VelocitySpace V} {v₀ : VelocitySpace V}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (VelocitySpace V) (v n)) atTop
      (𝓝 (toWeakSpace ℝ (VelocitySpace V) v₀)))
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n (p : ℝ × EuclideanSpace ℝ (Fin d)) ↦ velocityFlow (v n) p.1 p.2)
      (fun p ↦ velocityFlow v₀ p.1 p.2) atTop (Set.Icc (0 : ℝ) 1 ×ˢ K) := by
  have hC : 0 ≤ velocityBound d V := velocityBound_nonneg d V
  have he_unif : TendstoUniformlyOn
      (fun n (p : ℝ × EuclideanSpace ℝ (Fin d)) ↦
        ∫ s in (0 : ℝ)..p.1, velocityEvalCLM d V (velocityFlow v₀ s p.2) ((v n - v₀) s))
      0 atTop (Icc (0 : ℝ) 1 ×ˢ K) := by
    refine tendstoUniformlyOn_paramIntegral_of_weakTendsto
      (Φ := fun s x ↦ velocityEvalCLM d V (velocityFlow v₀ s x)) hC
      (mul_nonneg hC (Real.exp_nonneg (velocityBound d V * ‖v₀‖))) ?_ ?_ ?_ hw hK
    · intro w x
      exact (continuous_velocity_eval.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable w).prodMk
          ((continuousOn_velocityFlow_time v₀ x).aestronglyMeasurable measurableSet_Icc))).congr
        (Filter.Eventually.of_forall fun _ ↦ by simp)
    · intro s _ x u; rw [velocityEvalCLM_apply]; exact norm_velocity_apply_le u _
    · intro s hs x₁ x₂ u
      rw [velocityEvalCLM_apply, velocityEvalCLM_apply, dist_eq_norm]
      calc ‖u (velocityFlow v₀ s x₁) - u (velocityFlow v₀ s x₂)‖
          ≤ velocityBound d V * ‖u‖ * ‖velocityFlow v₀ s x₁ - velocityFlow v₀ s x₂‖ :=
            norm_velocity_sub_le u _ _
        _ ≤ velocityBound d V * ‖u‖ * (Real.exp (velocityBound d V * ‖v₀‖) * ‖x₁ - x₂‖) :=
            mul_le_mul_of_nonneg_left (norm_velocityFlow_sub_le v₀ hs x₁ x₂)
              (mul_nonneg hC (norm_nonneg u))
        _ = (velocityBound d V * Real.exp (velocityBound d V * ‖v₀‖)) * ‖u‖ * ‖x₁ - x₂‖ := by ring
  obtain ⟨R, _, _, hvR⟩ := exists_norm_bound_of_weakTendsto hw
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let L := Real.exp (velocityBound d V * R)
  have hL_pos : 0 < L := Real.exp_pos _
  let ε' := ε / (2 * L)
  have hε' : 0 < ε' := div_pos hε (by positivity)
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp he_unif) ε' hε'] with n hn ⟨t, x⟩ ⟨ht, hxK⟩
  have hk_int : IntegrableOn (fun s ↦ velocityBound d V * ‖v n s‖) (Icc (0 : ℝ) 1) :=
    ((integrableOn_velocity (v n)).norm).const_mul _
  have hcont_diff : ContinuousOn (fun r ↦ ‖velocityFlow (v n) r x - velocityFlow v₀ r x‖)
      (Icc (0 : ℝ) 1) :=
    ((continuousOn_velocityFlow_time (v n) x).sub (continuousOn_velocityFlow_time v₀ x)).norm
  have hle : ∀ r ∈ Icc (0 : ℝ) 1,
      ‖velocityFlow (v n) r x - velocityFlow v₀ r x‖ ≤
        ε' + ∫ s in (0 : ℝ)..r,
          (velocityBound d V * ‖v n s‖) * ‖velocityFlow (v n) s x - velocityFlow v₀ s x‖ := by
    intro r hr
    have hi_nn := intervalIntegrable_velocity_along_cont (v n)
      (continuousOn_velocityFlow_time (v n) x) hr
    have hi_n0 := intervalIntegrable_velocity_along_cont (v n)
      (continuousOn_velocityFlow_time v₀ x) hr
    have hi_00 := intervalIntegrable_velocity_along_cont v₀
      (continuousOn_velocityFlow_time v₀ x) hr
    have he_eq : (∫ s in (0 : ℝ)..r, (v n s) (velocityFlow v₀ s x)) -
        (∫ s in (0 : ℝ)..r, (v₀ s) (velocityFlow v₀ s x)) =
        ∫ s in (0 : ℝ)..r, velocityEvalCLM d V (velocityFlow v₀ s x) ((v n - v₀) s) := by
      rw [← intervalIntegral.integral_sub hi_n0 hi_00]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (Lp.coeFn_sub (v n) v₀)]
        with s hs hsu
      rw [uIoc_of_le hr.1] at hsu
      rw [hs ⟨hsu.1.le, hsu.2.trans hr.2⟩, Pi.sub_apply, map_sub, velocityEvalCLM_apply,
        velocityEvalCLM_apply]
    have hsplit : velocityFlow (v n) r x - velocityFlow v₀ r x =
        (∫ s in (0 : ℝ)..r, velocityEvalCLM d V (velocityFlow v₀ s x) ((v n - v₀) s)) +
          ∫ s in (0 : ℝ)..r,
            ((v n s) (velocityFlow (v n) s x) - (v n s) (velocityFlow v₀ s x)) := by
      rw [velocityFlow_eq_add_intervalIntegral (v n) x r hr,
        velocityFlow_eq_add_intervalIntegral v₀ x r hr, add_sub_add_left_eq_sub, ← he_eq,
        intervalIntegral.integral_sub hi_nn hi_n0]
      abel
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · have hnr := hn (r, x) ⟨hr, hxK⟩; rw [Pi.zero_apply, dist_zero_left] at hnr; exact hnr.le
    · exact intervalIntegral.norm_integral_le_of_norm_le hr.1
        (Filter.Eventually.of_forall fun s _ ↦ norm_velocity_sub_le (v n s) _ _)
        (intervalIntegrable_mul_cont hk_int hcont_diff hr)
  have hgr := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hcont_diff hk_int
    (Filter.Eventually.of_forall fun _ ↦ mul_nonneg hC (norm_nonneg _)) hle t ht
  rw [dist_eq_norm, norm_sub_rev]
  calc ‖velocityFlow (v n) t x - velocityFlow v₀ t x‖
      ≤ ε' * Real.exp (∫ s in (0 : ℝ)..t, velocityBound d V * ‖v n s‖) := hgr
    _ ≤ ε' * L := mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (intervalIntegral_velocityBound_le (v n) (hvR n) ht)) hε'.le
    _ = ε / 2 := by dsimp [ε']; field_simp [hL_pos.ne']
    _ < ε := half_lt_self hε

/-- Weak convergence in `VelocitySpace V` implies uniform convergence of the endpoint
diffeomorphisms $\phi_1^{v_n} \to \phi_1^{v_0}$ on every compact set $K \subseteq \mathbb{R}^d$. -/
theorem tendstoUniformlyOn_flowEndpoint_of_weakTendsto
    {v : ℕ → VelocitySpace V} {v₀ : VelocitySpace V}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (VelocitySpace V) (v n)) atTop
      (𝓝 (toWeakSpace ℝ (VelocitySpace V) v₀)))
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n x ↦ flowEndpointDiffeomorph (v n) x)
      (fun x ↦ flowEndpointDiffeomorph v₀ x) atTop K := by
  have hunif := tendstoUniformlyOn_velocityFlow_of_weakTendsto hw hK
  rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
  intro ε hε
  filter_upwards [hunif ε hε] with n hn x hx
  simpa only [flowEndpointDiffeomorph_apply] using hn (1, x) ⟨⟨zero_le_one, le_rfl⟩, hx⟩

private def flowFDerivTrajCLM (v₀ : VelocitySpace V) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    V →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
  ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))).flip
      (velocityFlowFDeriv v₀ s x)).comp (velocityFDerivCLM d V (velocityFlow v₀ s x))

@[simp]
private lemma flowFDerivTrajCLM_apply (v₀ : VelocitySpace V) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (u : V) :
    flowFDerivTrajCLM v₀ s x u =
      (fderiv ℝ (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (velocityFlow v₀ s x)).comp (velocityFlowFDeriv v₀ s x) := by
  change (velocityFDerivCLM d V (velocityFlow v₀ s x) u).comp (velocityFlowFDeriv v₀ s x) = _
  rw [velocityFDerivCLM_apply]

/-- Weak convergence in `VelocitySpace V` implies uniform convergence of the spatial Fréchet
derivatives $(t, x) \mapsto d_x \phi_t^{v_n}$ on $[0, 1] \times K$ for every compact
$K \subseteq \mathbb{R}^d$. -/
theorem tendstoUniformlyOn_velocityFlowFDeriv_of_weakTendsto
    {v : ℕ → VelocitySpace V} {v₀ : VelocitySpace V}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (VelocitySpace V) (v n)) atTop
      (𝓝 (toWeakSpace ℝ (VelocitySpace V) v₀)))
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun n (p : ℝ × EuclideanSpace ℝ (Fin d)) ↦ velocityFlowFDeriv (v n) p.1 p.2)
      (fun p ↦ velocityFlowFDeriv v₀ p.1 p.2) atTop (Set.Icc (0 : ℝ) 1 ×ˢ K) := by
  let C := velocityBound d V
  have hC : 0 ≤ C := velocityBound_nonneg d V
  let L₀ := Real.exp (C * ‖v₀‖)
  have hL₀ : 0 ≤ L₀ := Real.exp_nonneg _
  have hM₁ : 0 ≤ C * L₀ := mul_nonneg hC hL₀
  have hM₂ : 0 ≤ C * L₀ ^ 2 + C * (C * ‖v₀‖ * Real.exp (3 * (C * ‖v₀‖))) :=
    add_nonneg (mul_nonneg hC (sq_nonneg L₀))
      (mul_nonneg hC (mul_nonneg (mul_nonneg hC (norm_nonneg v₀)) (Real.exp_nonneg _)))
  have heJ_unif : TendstoUniformlyOn
      (fun n (p : ℝ × EuclideanSpace ℝ (Fin d)) ↦
        ∫ s in (0 : ℝ)..p.1, flowFDerivTrajCLM v₀ s p.2 ((v n - v₀) s))
      0 atTop (Icc (0 : ℝ) 1 ×ˢ K) := by
    refine tendstoUniformlyOn_paramIntegral_of_weakTendsto
      (F := EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) hM₁ hM₂ ?_ ?_ ?_ hw hK
    · intro w x
      have hcomp_cont : Continuous (fun p :
          (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) ×
            (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) ↦ p.1.comp p.2) :=
        (isBoundedBilinearMap_comp (𝕜 := ℝ)).continuous
      exact (hcomp_cont.comp_aestronglyMeasurable
        ((continuous_velocity_fderiv_eval.comp_aestronglyMeasurable
          ((Lp.aestronglyMeasurable w).prodMk
            ((continuousOn_velocityFlow_time v₀ x).aestronglyMeasurable
              measurableSet_Icc))).prodMk
          ((continuousOn_velocityFlowFDeriv_time v₀ x).aestronglyMeasurable
            measurableSet_Icc))).congr
        (Filter.Eventually.of_forall fun s ↦ (flowFDerivTrajCLM_apply v₀ s x (w s)).symm)
    · intro s hs x u
      rw [flowFDerivTrajCLM_apply]
      exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (norm_velocity_fderiv_le u _) (norm_velocityFlowFDeriv_le v₀ hs x)
          (norm_nonneg _) (mul_nonneg hC (norm_nonneg u)))).trans_eq (by ring)
    · intro s hs x₁ x₂ u
      rw [flowFDerivTrajCLM_apply, flowFDerivTrajCLM_apply, dist_eq_norm]
      let A₁ := fderiv ℝ (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (velocityFlow v₀ s x₁)
      let A₂ := fderiv ℝ (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (velocityFlow v₀ s x₂)
      let B₁ := velocityFlowFDeriv v₀ s x₁
      let B₂ := velocityFlowFDeriv v₀ s x₂
      have hsp : A₁.comp B₁ - A₂.comp B₂ = (A₁ - A₂).comp B₁ + A₂.comp (B₁ - B₂) := by ext z; simp
      rw [hsp]
      have hp1 : ‖(A₁ - A₂).comp B₁‖ ≤ (C * L₀ ^ 2) * ‖u‖ * ‖x₁ - x₂‖ :=
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          ((mul_le_mul (norm_velocity_fderiv_sub_le u _ _)
            (norm_velocityFlowFDeriv_le v₀ hs x₁) (norm_nonneg _)
            (mul_nonneg (mul_nonneg hC (norm_nonneg u)) (norm_nonneg _))).trans
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (norm_velocityFlow_sub_le v₀ hs x₁ x₂)
                (mul_nonneg hC (norm_nonneg u))) hL₀))).trans_eq (by ring)
      have hp2 : ‖A₂.comp (B₁ - B₂)‖ ≤
          (C * (C * ‖v₀‖ * Real.exp (3 * (C * ‖v₀‖)))) * ‖u‖ * ‖x₁ - x₂‖ :=
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (norm_velocity_fderiv_le u _)
            (norm_velocityFlowFDeriv_sub_le v₀ hs x₁ x₂) (norm_nonneg _)
            (mul_nonneg hC (norm_nonneg u)))).trans_eq (by ring)
      exact ((norm_add_le _ _).trans (add_le_add hp1 hp2)).trans_eq (by ring)
  have hφ_unif := tendstoUniformlyOn_velocityFlow_of_weakTendsto hw hK
  obtain ⟨R, hR0, _, hvR⟩ := exists_norm_bound_of_weakTendsto hw
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let L := Real.exp (C * R)
  have hL_pos : 0 < L := Real.exp_pos _
  let ε₁ := ε / (4 * L)
  have hε₁ : 0 < ε₁ := div_pos hε (by positivity)
  let B_φ := C * R * L₀ + 1
  have hB_φ : 0 < B_φ := by positivity
  let δ_φ := ε₁ / B_φ
  have hδ_φ : 0 < δ_φ := div_pos hε₁ hB_φ
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp heJ_unif) ε₁ hε₁,
    (Metric.tendstoUniformlyOn_iff.mp hφ_unif) δ_φ hδ_φ] with n hn_eJ hn_φ ⟨t, x⟩ ⟨ht, hxK⟩
  have hk_int : IntegrableOn (fun s ↦ C * ‖v n s‖) (Icc (0 : ℝ) 1) :=
    ((integrableOn_velocity (v n)).norm).const_mul C
  have hcont_diff : ContinuousOn
      (fun r ↦ ‖velocityFlowFDeriv (v n) r x - velocityFlowFDeriv v₀ r x‖) (Icc (0 : ℝ) 1) :=
    ((continuousOn_velocityFlowFDeriv_time (v n) x).sub
      (continuousOn_velocityFlowFDeriv_time v₀ x)).norm
  have hle : ∀ r ∈ Icc (0 : ℝ) 1,
      ‖velocityFlowFDeriv (v n) r x - velocityFlowFDeriv v₀ r x‖ ≤
        (2 * ε₁) + ∫ s in (0 : ℝ)..r,
          (C * ‖v n s‖) * ‖velocityFlowFDeriv (v n) s x - velocityFlowFDeriv v₀ s x‖ := by
    intro r hr
    have hi_nn := intervalIntegrable_fderiv_comp_along_cont (v n)
      (continuousOn_velocityFlow_time (v n) x) (continuousOn_velocityFlowFDeriv_time (v n) x)
      (fun s hs ↦ norm_velocityFlowFDeriv_le (v n) hs x) hr
    have hi_n_m := intervalIntegrable_fderiv_comp_along_cont (v n)
      (continuousOn_velocityFlow_time (v n) x) (continuousOn_velocityFlowFDeriv_time v₀ x)
      (fun s hs ↦ norm_velocityFlowFDeriv_le v₀ hs x) hr
    have hi_n0 := intervalIntegrable_fderiv_comp_along_cont (v n)
      (continuousOn_velocityFlow_time v₀ x) (continuousOn_velocityFlowFDeriv_time v₀ x)
      (fun s hs ↦ norm_velocityFlowFDeriv_le v₀ hs x) hr
    have hi_00 := intervalIntegrable_fderiv_comp_along_cont v₀
      (continuousOn_velocityFlow_time v₀ x) (continuousOn_velocityFlowFDeriv_time v₀ x)
      (fun s hs ↦ norm_velocityFlowFDeriv_le v₀ hs x) hr
    have heJ_eq : (∫ s in (0 : ℝ)..r,
          (fderiv ℝ (v n s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
            (velocityFlow v₀ s x)).comp (velocityFlowFDeriv v₀ s x)) -
        (∫ s in (0 : ℝ)..r,
          (fderiv ℝ (v₀ s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
            (velocityFlow v₀ s x)).comp (velocityFlowFDeriv v₀ s x)) =
        ∫ s in (0 : ℝ)..r, flowFDerivTrajCLM v₀ s x ((v n - v₀) s) := by
      rw [← intervalIntegral.integral_sub hi_n0 hi_00]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (Lp.coeFn_sub (v n) v₀)]
        with s hs hsu
      rw [uIoc_of_le hr.1] at hsu
      rw [← flowFDerivTrajCLM_apply, ← flowFDerivTrajCLM_apply,
        hs ⟨hsu.1.le, hsu.2.trans hr.2⟩, Pi.sub_apply, map_sub]
    have hsplit : velocityFlowFDeriv (v n) r x - velocityFlowFDeriv v₀ r x =
        (∫ s in (0 : ℝ)..r, flowFDerivTrajCLM v₀ s x ((v n - v₀) s)) +
          (∫ s in (0 : ℝ)..r,
            ((fderiv ℝ (v n s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
              (velocityFlow (v n) s x)).comp (velocityFlowFDeriv v₀ s x) -
              (fderiv ℝ (v n s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
                (velocityFlow v₀ s x)).comp (velocityFlowFDeriv v₀ s x))) +
          (∫ s in (0 : ℝ)..r,
            ((fderiv ℝ (v n s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
              (velocityFlow (v n) s x)).comp (velocityFlowFDeriv (v n) s x) -
              (fderiv ℝ (v n s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
                (velocityFlow (v n) s x)).comp (velocityFlowFDeriv v₀ s x))) := by
      rw [velocityFlowFDeriv_eq_add_intervalIntegral (v n) x r hr,
        velocityFlowFDeriv_eq_add_intervalIntegral v₀ x r hr, add_sub_add_left_eq_sub, ← heJ_eq,
        intervalIntegral.integral_sub hi_n_m hi_n0, intervalIntegral.integral_sub hi_nn hi_n_m]
      exact sub_eq_add_three _ _ _ _
    rw [hsplit]
    have hb_eJ : ‖∫ s in (0 : ℝ)..r, flowFDerivTrajCLM v₀ s x ((v n - v₀) s)‖ ≤ ε₁ := by
      have h := hn_eJ (r, x) ⟨hr, hxK⟩; rw [Pi.zero_apply, dist_zero_left] at h; exact h.le
    have hb_mid : ‖∫ s in (0 : ℝ)..r,
        ((fderiv ℝ (v n s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
          (velocityFlow (v n) s x)).comp (velocityFlowFDeriv v₀ s x) -
          (fderiv ℝ (v n s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
            (velocityFlow v₀ s x)).comp (velocityFlowFDeriv v₀ s x))‖ ≤ ε₁ := by
      have hib_mid : IntervalIntegrable (fun s ↦ (C * ‖v n s‖) * (δ_φ * L₀)) volume 0 r :=
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          (hk_int.mono_set (Icc_subset_Icc_right hr.2))).mul_const _
      have hpt_mid : ∀ᵐ s ∂volume, s ∈ Ioc 0 r →
          ‖(fderiv ℝ (v n s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
              (velocityFlow (v n) s x)).comp (velocityFlowFDeriv v₀ s x) -
            (fderiv ℝ (v n s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
              (velocityFlow v₀ s x)).comp (velocityFlowFDeriv v₀ s x)‖ ≤
          (C * ‖v n s‖) * (δ_φ * L₀) := by
        refine Filter.Eventually.of_forall fun s hs ↦ ?_
        have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.trans hr.2⟩
        have hcomp_sub :
            (fderiv ℝ (v n s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
              (velocityFlow (v n) s x)).comp (velocityFlowFDeriv v₀ s x) -
              (fderiv ℝ (v n s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
                (velocityFlow v₀ s x)).comp (velocityFlowFDeriv v₀ s x) =
            (fderiv ℝ (v n s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
              (velocityFlow (v n) s x) -
              fderiv ℝ (v n s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
                (velocityFlow v₀ s x)).comp (velocityFlowFDeriv v₀ s x) := by ext z; simp
        rw [hcomp_sub]
        have hφ_s : ‖velocityFlow (v n) s x - velocityFlow v₀ s x‖ ≤ δ_φ := by
          have h := hn_φ (s, x) ⟨hs01, hxK⟩; rw [dist_eq_norm, norm_sub_rev] at h; exact h.le
        exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          ((mul_le_mul (norm_velocity_fderiv_sub_le (v n s) _ _)
            (norm_velocityFlowFDeriv_le v₀ hs01 x) (norm_nonneg _)
            (mul_nonneg (mul_nonneg hC (norm_nonneg _)) (norm_nonneg _))).trans
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hφ_s (mul_nonneg hC (norm_nonneg _))) hL₀))).trans_eq
          (by ring)
      calc ‖∫ s in (0 : ℝ)..r,
              ((fderiv ℝ (v n s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
                (velocityFlow (v n) s x)).comp (velocityFlowFDeriv v₀ s x) -
                (fderiv ℝ (v n s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
                  (velocityFlow v₀ s x)).comp (velocityFlowFDeriv v₀ s x))‖
          ≤ ∫ s in (0 : ℝ)..r, (C * ‖v n s‖) * (δ_φ * L₀) :=
            intervalIntegral.norm_integral_le_of_norm_le hr.1 hpt_mid hib_mid
        _ = (∫ s in (0 : ℝ)..r, C * ‖v n s‖) * (δ_φ * L₀) :=
            intervalIntegral.integral_mul_const _ _
        _ ≤ (C * R) * (δ_φ * L₀) :=
            mul_le_mul_of_nonneg_right (intervalIntegral_velocityBound_le (v n) (hvR n) hr)
              (mul_nonneg hδ_φ.le hL₀)
        _ ≤ B_φ * δ_φ := by dsimp [B_φ]; nlinarith
        _ = ε₁ := mul_div_cancel₀ ε₁ hB_φ.ne'
    have hb_gr : ‖∫ s in (0 : ℝ)..r,
        ((fderiv ℝ (v n s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
          (velocityFlow (v n) s x)).comp (velocityFlowFDeriv (v n) s x) -
          (fderiv ℝ (v n s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
            (velocityFlow (v n) s x)).comp (velocityFlowFDeriv v₀ s x))‖ ≤
        ∫ s in (0 : ℝ)..r,
          (C * ‖v n s‖) * ‖velocityFlowFDeriv (v n) s x - velocityFlowFDeriv v₀ s x‖ := by
      refine intervalIntegral.norm_integral_le_of_norm_le hr.1
        (Filter.Eventually.of_forall fun s _ ↦ ?_)
        (intervalIntegrable_mul_cont hk_int hcont_diff hr)
      rw [← ContinuousLinearMap.comp_sub]
      exact ((fderiv ℝ (v n s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (velocityFlow (v n) s x)).opNorm_comp_le _).trans
        (mul_le_mul_of_nonneg_right (norm_velocity_fderiv_le (v n s) _) (norm_nonneg _))
    linarith [norm_add_three_le _ _ _ hb_eJ hb_mid hb_gr]
  have hgr := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hcont_diff hk_int
    (Filter.Eventually.of_forall fun _ ↦ mul_nonneg hC (norm_nonneg _)) hle t ht
  rw [dist_eq_norm, norm_sub_rev]
  calc ‖velocityFlowFDeriv (v n) t x - velocityFlowFDeriv v₀ t x‖
      ≤ (2 * ε₁) * Real.exp (∫ s in (0 : ℝ)..t, C * ‖v n s‖) := hgr
    _ ≤ (2 * ε₁) * L := mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (intervalIntegral_velocityBound_le (v n) (hvR n) ht))
          (by positivity)
    _ = ε / 2 := by dsimp [ε₁]; field_simp [hL_pos.ne']; ring
    _ < ε := half_lt_self hε

/-- Weak convergence in `VelocitySpace V` implies uniform convergence of the spatial Fréchet
derivatives $d_x \phi_1^{v_n} \to d_x \phi_1^{v_0}$ on every compact set $K \subseteq \mathbb{R}^d$.
-/
theorem tendstoUniformlyOn_fderiv_flowEndpoint_of_weakTendsto
    {v : ℕ → VelocitySpace V} {v₀ : VelocitySpace V}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (VelocitySpace V) (v n)) atTop
      (𝓝 (toWeakSpace ℝ (VelocitySpace V) v₀)))
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n x ↦ fderiv ℝ (flowEndpointDiffeomorph (v n)) x)
      (fun x ↦ fderiv ℝ (flowEndpointDiffeomorph v₀) x) atTop K := by
  have hunif := tendstoUniformlyOn_velocityFlowFDeriv_of_weakTendsto hw hK
  rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
  intro ε hε
  filter_upwards [hunif ε hε] with n hn x hx
  simpa only [fderiv_flowEndpointDiffeomorph] using hn (1, x) ⟨⟨zero_le_one, le_rfl⟩, hx⟩

end FlowConvergence

/-! ### 3. Concrete Admissible Gaussian Velocity Space `GaussianVelocitySpace d σ₀` -/

/-- Closed unit ball $\overline{B}(0, 1) \subseteq \mathbb{R}^d$ supporting Gaussian velocity
generators. -/
def gaussSupportBall (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := closedBall 0 1

/-- Restricted Lebesgue measure on $\overline{B}(0, 1) \subseteq \mathbb{R}^d$. -/
def gaussSupportMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.restrict (gaussSupportBall d)

private lemma isFiniteMeasure_gaussSupportMeasure (d : ℕ) :
    IsFiniteMeasure (gaussSupportMeasure d) :=
  ⟨by
    rw [gaussSupportMeasure, Measure.restrict_apply_univ]
    exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).measure_lt_top⟩

/-- Isotropic Gaussian scalar kernel $z \mapsto \exp(-\|z\|^2 / \sigma_0^2)$ on $\mathbb{R}^d$. -/
def gaussScalarKernel {d : ℕ} (σ₀ : ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-‖z‖ ^ 2 / σ₀ ^ 2)

private lemma gaussScalarKernel_pos {d : ℕ} (σ₀ : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    0 < gaussScalarKernel σ₀ z := Real.exp_pos _

private lemma gaussScalarKernel_le_one {d : ℕ} (σ₀ : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    gaussScalarKernel σ₀ z ≤ 1 := by
  rw [gaussScalarKernel, Real.exp_le_one_iff, neg_div]
  exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) (sq_nonneg _))

private lemma norm_gaussScalarKernel_le_one {d : ℕ} (σ₀ : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    ‖gaussScalarKernel σ₀ z‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (gaussScalarKernel_pos σ₀ z).le]
  exact gaussScalarKernel_le_one σ₀ z

private lemma contDiff_gaussScalarKernel {d : ℕ} (σ₀ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (gaussScalarKernel (d := d) σ₀) := by
  have heq : gaussScalarKernel (d := d) σ₀ =
      fun z : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-⟪z, z⟫ / σ₀ ^ 2) :=
    funext fun z ↦ by simp [gaussScalarKernel]
  rw [heq]
  exact ((((isBoundedBilinearMap_inner (𝕜 := ℝ)
    (E := EuclideanSpace ℝ (Fin d))).contDiff.comp
      (contDiff_id.prodMk contDiff_id)).neg).div_const (σ₀ ^ 2)).exp

private lemma hasFDerivAt_norm_sq_euclidean {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2)
      ((2 : ℝ) • ((InnerProductSpace.toDual ℝ
        (EuclideanSpace ℝ (Fin d))).toLinearIsometry.toContinuousLinearMap z)) z := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  filter_upwards [ball_mem_nhds (0 : EuclideanSpace ℝ (Fin d)) hε] with h hh
  rw [mem_ball_zero_iff] at hh
  have hid : ‖z + h‖ ^ 2 - ‖z‖ ^ 2 -
      ((2 : ℝ) • ((InnerProductSpace.toDual ℝ
        (EuclideanSpace ℝ (Fin d))).toLinearIsometry.toContinuousLinearMap z)) h = ‖h‖ ^ 2 := by
    change ‖z + h‖ ^ 2 - ‖z‖ ^ 2 - 2 * ⟪z, h⟫ = ‖h‖ ^ 2
    rw [← real_inner_self_eq_norm_sq (z + h), ← real_inner_self_eq_norm_sq z,
      ← real_inner_self_eq_norm_sq h, real_inner_add_add_self]
    ring
  rw [hid, Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)

private lemma fderiv_gaussScalarKernel_eq {d : ℕ} (σ₀ : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (gaussScalarKernel (d := d) σ₀) z =
      (-(2 / σ₀ ^ 2) * gaussScalarKernel σ₀ z) •
        ((InnerProductSpace.toDual ℝ
          (EuclideanSpace ℝ (Fin d))).toLinearIsometry.toContinuousLinearMap z) := by
  have heq : gaussScalarKernel (d := d) σ₀ =
      fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(1 / σ₀ ^ 2) * ‖x‖ ^ 2) :=
    funext fun x ↦ by rw [gaussScalarKernel]; exact congrArg Real.exp (by ring)
  have hhd : HasFDerivAt (gaussScalarKernel (d := d) σ₀)
      (Real.exp (-(1 / σ₀ ^ 2) * ‖z‖ ^ 2) • ((-(1 / σ₀ ^ 2)) • ((2 : ℝ) •
        ((InnerProductSpace.toDual ℝ
          (EuclideanSpace ℝ (Fin d))).toLinearIsometry.toContinuousLinearMap z)))) z := by
    rw [heq]
    exact (Real.hasDerivAt_exp _).comp_hasFDerivAt z
      ((hasFDerivAt_norm_sq_euclidean z).const_mul (-(1 / σ₀ ^ 2)))
  rw [hhd.fderiv, smul_smul, smul_smul]
  congr 1; rw [← congrFun heq z]; ring

private lemma norm_fderiv_gaussScalarKernel_le {d : ℕ} {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (z : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (gaussScalarKernel (d := d) σ₀) z‖ ≤ 2 / σ₀ := by
  rw [fderiv_gaussScalarKernel_eq, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_pos (by positivity), abs_of_pos (gaussScalarKernel_pos σ₀ z),
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.norm_map]
  let t := ‖z‖ / σ₀
  have hte : t * gaussScalarKernel σ₀ z ≤ 1 := by
    have hexp_ge : 2 * t ≤ Real.exp (t ^ 2) :=
      (by nlinarith [sq_nonneg (t - 1)] : 2 * t ≤ t ^ 2 + 1).trans (Real.add_one_le_exp (t ^ 2))
    have hker_eq : gaussScalarKernel σ₀ z = (Real.exp (t ^ 2))⁻¹ := by
      dsimp [gaussScalarKernel, t]; rw [div_pow, neg_div, Real.exp_neg]
    rw [hker_eq, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith [div_nonneg (norm_nonneg z) hσ₀.le]
  calc (2 / σ₀ ^ 2) * gaussScalarKernel σ₀ z * ‖z‖
      = (2 / σ₀) * (t * gaussScalarKernel σ₀ z) := by dsimp [t]; field_simp [hσ₀.ne']
    _ ≤ (2 / σ₀) * 1 := mul_le_mul_of_nonneg_left hte (by positivity)
    _ = 2 / σ₀ := mul_one _

private lemma norm_fderiv_fderiv_gaussScalarKernel_le {d : ℕ} {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (z : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (fderiv ℝ (gaussScalarKernel (d := d) σ₀)) z‖ ≤ 6 / σ₀ ^ 2 := by
  let D : EuclideanSpace ℝ (Fin d) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin d)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).toLinearIsometry.toContinuousLinearMap
  have hDz : ∀ v, ‖D v‖ = ‖v‖ := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).norm_map
  let c : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ -(2 / σ₀ ^ 2) * gaussScalarKernel σ₀ x
  have hc1 : ContDiff ℝ (1 : ℕ∞ω) (gaussScalarKernel (d := d) σ₀) :=
    (contDiff_gaussScalarKernel σ₀).of_le (WithTop.coe_le_coe.mpr le_top)
  have hc_diff : HasFDerivAt c ((-(2 / σ₀ ^ 2)) • fderiv ℝ (gaussScalarKernel (d := d) σ₀) z) z :=
    ((hc1.differentiable one_ne_zero z).hasFDerivAt).const_mul _
  have hg_diff : HasFDerivAt (fderiv ℝ (gaussScalarKernel (d := d) σ₀))
      (c z • D + ((-(2 / σ₀ ^ 2)) • fderiv ℝ (gaussScalarKernel (d := d) σ₀) z).smulRight (D z))
      z :=
    (hc_diff.smul D.hasFDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fderiv_gaussScalarKernel_eq σ₀))
  rw [hg_diff.fderiv]
  have hcz : |c z| ≤ 2 / σ₀ ^ 2 := by
    dsimp [c]
    rw [abs_mul, abs_neg, abs_of_pos (by positivity), abs_of_pos (gaussScalarKernel_pos σ₀ z)]
    exact mul_le_of_le_one_right (by positivity) (gaussScalarKernel_le_one σ₀ z)
  let t := ‖z‖ / σ₀
  have ht2_ker : t ^ 2 * gaussScalarKernel σ₀ z ≤ 1 := by
    have hker_eq : gaussScalarKernel σ₀ z = (Real.exp (t ^ 2))⁻¹ := by
      dsimp [gaussScalarKernel, t]; rw [div_pow, neg_div, Real.exp_neg]
    rw [hker_eq, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact (by linarith : t ^ 2 ≤ t ^ 2 + 1).trans (Real.add_one_le_exp (t ^ 2))
  have h2 : ‖((-(2 / σ₀ ^ 2)) • fderiv ℝ (gaussScalarKernel (d := d) σ₀) z).smulRight (D z)‖ ≤
      4 / σ₀ ^ 2 := by
    rw [ContinuousLinearMap.norm_smulRight_apply, hDz z, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (by positivity), fderiv_gaussScalarKernel_eq, norm_smul, Real.norm_eq_abs,
      abs_mul, abs_neg, abs_of_pos (by positivity), abs_of_pos (gaussScalarKernel_pos σ₀ z),
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.norm_map]
    calc (2 / σ₀ ^ 2) * ((2 / σ₀ ^ 2) * gaussScalarKernel σ₀ z * ‖z‖) * ‖z‖
        = (4 / σ₀ ^ 2) * (t ^ 2 * gaussScalarKernel σ₀ z) := by
          dsimp [t]; field_simp [hσ₀.ne']; ring
      _ ≤ (4 / σ₀ ^ 2) * 1 := mul_le_mul_of_nonneg_left ht2_ker (by positivity)
      _ = 4 / σ₀ ^ 2 := mul_one _
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [add_apply]
  have hv1 : ‖(c z • D) v‖ ≤ (2 / σ₀ ^ 2) * ‖v‖ := by
    change ‖c z • D v‖ ≤ (2 / σ₀ ^ 2) * ‖v‖
    rw [norm_smul, Real.norm_eq_abs, hDz v]
    exact mul_le_mul_of_nonneg_right hcz (norm_nonneg v)
  have hv2 : ‖(((-(2 / σ₀ ^ 2)) • fderiv ℝ (gaussScalarKernel (d := d) σ₀) z).smulRight (D z)) v‖ ≤
      (4 / σ₀ ^ 2) * ‖v‖ :=
    (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg v))
  exact ((norm_add_le _ _).trans (add_le_add hv1 hv2)).trans_eq (by ring)

/-- $L^1$–$L^2$ constant $(1 + |\overline{B}(0, 1)|) / 2$ on `gaussSupportMeasure d`. -/
def gaussMassConst (d : ℕ) : ℝ := (1 + (gaussSupportMeasure d).real univ) / 2

private lemma gaussMassConst_nonneg (d : ℕ) : 0 ≤ gaussMassConst d := by
  dsimp [gaussMassConst]
  linarith [MeasureTheory.measureReal_nonneg (μ := gaussSupportMeasure d) (s := univ)]

private lemma integrable_gaussBase {d : ℕ}
    (w : Lp (EuclideanSpace ℝ (Fin d)) 2 (gaussSupportMeasure d)) :
    Integrable w (gaussSupportMeasure d) := by
  have : IsFiniteMeasure (gaussSupportMeasure d) := isFiniteMeasure_gaussSupportMeasure d
  exact (Lp.memLp w).integrable one_le_two

private lemma integral_norm_gaussBase_le {d : ℕ}
    (w : Lp (EuclideanSpace ℝ (Fin d)) 2 (gaussSupportMeasure d)) :
    (∫ y, ‖w y‖ ∂gaussSupportMeasure d) ≤ gaussMassConst d * ‖w‖ := by
  have : IsFiniteMeasure (gaussSupportMeasure d) := isFiniteMeasure_gaussSupportMeasure d
  rcases (norm_nonneg w).eq_or_lt with hw0 | hw_pos
  · have hwz : w = 0 := norm_eq_zero.mp hw0.symm
    subst hwz
    have hae : ∀ᵐ y ∂gaussSupportMeasure d,
        ‖(0 : Lp (EuclideanSpace ℝ (Fin d)) 2 (gaussSupportMeasure d)) y‖ = 0 := by
      filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) 2 (gaussSupportMeasure d)] with y hy
      rw [hy, Pi.zero_apply, norm_zero]
    rw [integral_congr_ae hae, integral_zero, norm_zero, mul_zero]
  · have hsq_eq : (∫ y, ‖w y‖ ^ 2 ∂gaussSupportMeasure d) = ‖w‖ ^ 2 := by
      simpa only [real_inner_self_eq_norm_sq] using (L2.inner_def (𝕜 := ℝ) w w).symm
    have hsq_int : Integrable (fun y ↦ ‖w y‖ ^ 2) (gaussSupportMeasure d) :=
      (Lp.memLp w).integrable_norm_pow two_ne_zero
    have hf1 : Integrable (fun y ↦ (1 / (2 * ‖w‖)) * ‖w y‖ ^ 2) (gaussSupportMeasure d) :=
      hsq_int.const_mul (1 / (2 * ‖w‖))
    have hf2 : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ ‖w‖ / 2) (gaussSupportMeasure d) :=
      integrable_const (‖w‖ / 2)
    have hpt : ∀ y, ‖w y‖ ≤ (1 / (2 * ‖w‖)) * ‖w y‖ ^ 2 + ‖w‖ / 2 := fun y ↦ by
      have hnn : 0 ≤ (1 / (2 * ‖w‖)) * (‖w y‖ - ‖w‖) ^ 2 := by positivity
      have hid : (1 / (2 * ‖w‖)) * ‖w y‖ ^ 2 + ‖w‖ / 2 - ‖w y‖ =
          (1 / (2 * ‖w‖)) * (‖w y‖ - ‖w‖) ^ 2 := by field_simp [hw_pos.ne']; ring
      linarith
    calc (∫ y, ‖w y‖ ∂gaussSupportMeasure d)
        ≤ ∫ y, ((1 / (2 * ‖w‖)) * ‖w y‖ ^ 2 + ‖w‖ / 2) ∂gaussSupportMeasure d :=
          integral_mono (integrable_gaussBase w).norm (hf1.add hf2) hpt
      _ = (∫ y, (1 / (2 * ‖w‖)) * ‖w y‖ ^ 2 ∂gaussSupportMeasure d) +
            ∫ _, ‖w‖ / 2 ∂gaussSupportMeasure d := integral_add hf1 hf2
      _ = (1 / (2 * ‖w‖)) * ‖w‖ ^ 2 + (gaussSupportMeasure d).real univ * (‖w‖ / 2) := by
          rw [integral_const_mul, hsq_eq, integral_const, smul_eq_mul]
      _ = gaussMassConst d * ‖w‖ := by dsimp [gaussMassConst]; field_simp [hw_pos.ne']

/-- Gaussian convolution of $w \in L^2(\overline{B}(0, 1), \mathbb{R}^d)$ evaluated at $x \in
\mathbb{R}^d$. -/
def gaussConv {d : ℕ} (σ₀ : ℝ)
    (w : Lp (EuclideanSpace ℝ (Fin d)) 2 (gaussSupportMeasure d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∫ y, gaussScalarKernel σ₀ (x - y) • w y ∂gaussSupportMeasure d

private lemma integrable_gaussConv_integrand {d : ℕ} (σ₀ : ℝ)
    (w : Lp (EuclideanSpace ℝ (Fin d)) 2 (gaussSupportMeasure d))
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ gaussScalarKernel σ₀ (x - y) • w y) (gaussSupportMeasure d) :=
  (integrable_gaussBase w).norm.mono'
    ((((contDiff_gaussScalarKernel σ₀).continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable).smul (Lp.aestronglyMeasurable w))
    (Filter.Eventually.of_forall fun y ↦ by
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_gaussScalarKernel_le_one σ₀ (x - y)))

private lemma gaussConv_add {d : ℕ} (σ₀ : ℝ)
    (w₁ w₂ : Lp (EuclideanSpace ℝ (Fin d)) 2 (gaussSupportMeasure d))
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussConv σ₀ (w₁ + w₂) x = gaussConv σ₀ w₁ x + gaussConv σ₀ w₂ x := by
  rw [gaussConv, gaussConv, gaussConv]
  have hae : ∀ᵐ y ∂gaussSupportMeasure d,
      gaussScalarKernel σ₀ (x - y) • (w₁ + w₂) y =
        gaussScalarKernel σ₀ (x - y) • w₁ y + gaussScalarKernel σ₀ (x - y) • w₂ y := by
    filter_upwards [Lp.coeFn_add w₁ w₂] with y hy; rw [hy, Pi.add_apply, smul_add]
  rw [integral_congr_ae hae,
    integral_add (integrable_gaussConv_integrand σ₀ w₁ x) (integrable_gaussConv_integrand σ₀ w₂ x)]

private lemma gaussConv_smul {d : ℕ} (σ₀ c : ℝ)
    (w : Lp (EuclideanSpace ℝ (Fin d)) 2 (gaussSupportMeasure d))
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussConv σ₀ (c • w) x = c • gaussConv σ₀ w x := by
  rw [gaussConv, gaussConv]
  have hae : ∀ᵐ y ∂gaussSupportMeasure d,
      gaussScalarKernel σ₀ (x - y) • (c • w) y = c • (gaussScalarKernel σ₀ (x - y) • w y) := by
    filter_upwards [Lp.coeFn_smul c w] with y hy; rw [hy, Pi.smul_apply, smul_comm]
  rw [integral_congr_ae hae, integral_smul]

private lemma norm_gaussConv_le {d : ℕ} (σ₀ : ℝ)
    (w : Lp (EuclideanSpace ℝ (Fin d)) 2 (gaussSupportMeasure d))
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖gaussConv σ₀ w x‖ ≤ gaussMassConst d * ‖w‖ :=
  (norm_integral_le_integral_norm _).trans
    ((integral_mono (integrable_gaussConv_integrand σ₀ w x).norm (integrable_gaussBase w).norm
      (fun y ↦ by
        rw [norm_smul]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (norm_gaussScalarKernel_le_one σ₀ (x - y)))).trans
      (integral_norm_gaussBase_le w))

/-- Continuous linear evaluation functional $w \mapsto \mathrm{gaussConv}_{\sigma_0}(w)(x)$. -/
def gaussConvEvalCLM (d : ℕ) (σ₀ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Lp (EuclideanSpace ℝ (Fin d)) 2 (gaussSupportMeasure d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ gaussConv σ₀ w x
      map_add' := fun w₁ w₂ ↦ gaussConv_add σ₀ w₁ w₂ x
      map_smul' := fun c w ↦ gaussConv_smul σ₀ c w x }
    (gaussMassConst d) (fun w ↦ norm_gaussConv_le σ₀ w x)

/-- Null submodule of Gaussian convolution on $L^2(\overline{B}(0, 1), \mathbb{R}^d)$. -/
def gaussNullSubmodule (d : ℕ) (σ₀ : ℝ) :
    Submodule ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2 (gaussSupportMeasure d)) :=
  ⨅ x : EuclideanSpace ℝ (Fin d), LinearMap.ker (gaussConvEvalCLM d σ₀ x).toLinearMap

private lemma isClosed_gaussNullSubmodule (d : ℕ) (σ₀ : ℝ) : IsClosed
    (gaussNullSubmodule d σ₀ : Set (Lp (EuclideanSpace ℝ (Fin d)) 2 (gaussSupportMeasure d))) := by
  have hset : (gaussNullSubmodule d σ₀ :
      Set (Lp (EuclideanSpace ℝ (Fin d)) 2 (gaussSupportMeasure d))) =
      ⋂ x : EuclideanSpace ℝ (Fin d), (gaussConvEvalCLM d σ₀ x) ⁻¹' {0} := by
    ext w; simp [gaussNullSubmodule]
  rw [hset]
  exact isClosed_iInter fun x ↦ isClosed_singleton.preimage (gaussConvEvalCLM d σ₀ x).continuous

/-- Hilbert space of smooth Gaussian-convolved vector fields on `EuclideanSpace ℝ (Fin d)` with
bandwidth parameter `σ₀`, realized as the orthogonal complement of the nullspace of Gaussian
convolution on $L^2(\overline{B}(0, 1), \mathbb{R}^d)$. -/
@[expose]
def GaussianVelocitySpace (d : ℕ) (σ₀ : ℝ) : Type := ↥((gaussNullSubmodule d σ₀)ᗮ)

instance instNormedAddCommGroupGaussianVelocitySpace (d : ℕ) (σ₀ : ℝ) :
    NormedAddCommGroup (GaussianVelocitySpace d σ₀) :=
  inferInstanceAs (NormedAddCommGroup ↥((gaussNullSubmodule d σ₀)ᗮ))

instance instInnerProductSpaceGaussianVelocitySpace (d : ℕ) (σ₀ : ℝ) :
    InnerProductSpace ℝ (GaussianVelocitySpace d σ₀) :=
  inferInstanceAs (InnerProductSpace ℝ ↥((gaussNullSubmodule d σ₀)ᗮ))

instance instCompleteSpaceGaussianVelocitySpace (d : ℕ) (σ₀ : ℝ) :
    CompleteSpace (GaussianVelocitySpace d σ₀) :=
  inferInstanceAs (CompleteSpace ↥((gaussNullSubmodule d σ₀)ᗮ))

instance instFunLikeGaussianVelocitySpace (d : ℕ) (σ₀ : ℝ) :
    FunLike (GaussianVelocitySpace d σ₀)
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) where
  coe u := gaussConv σ₀ u.1
  coe_injective u₁ u₂ h := Subtype.ext <| by
    have hmem : u₁.1 - u₂.1 ∈ gaussNullSubmodule d σ₀ := by
      unfold gaussNullSubmodule; rw [Submodule.mem_iInf]; intro x
      change gaussConvEvalCLM d σ₀ x (u₁.1 - u₂.1) = 0
      rw [map_sub]; exact sub_eq_zero.mpr (congrFun h x)
    exact sub_eq_zero.mp (inner_self_eq_zero.mp
      ((Submodule.sub_mem _ u₁.2 u₂.2) (u₁.1 - u₂.1) hmem))

private lemma coe_gaussianVelocitySpace {d : ℕ} {σ₀ : ℝ} (u : GaussianVelocitySpace d σ₀) :
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = gaussConv σ₀ u.1 := rfl

private lemma coe_gaussianVelocitySpace_apply {d : ℕ} {σ₀ : ℝ} (u : GaussianVelocitySpace d σ₀)
    (x : EuclideanSpace ℝ (Fin d)) : u x = gaussConv σ₀ u.1 x := rfl

private lemma contDiff_gaussConv_scalar_nnreal {d : ℕ} (σ₀ : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0} (hf_meas : AEMeasurable f (gaussSupportMeasure d))
    (hf_fin : (∫⁻ y, (f y : ℝ≥0∞) ∂gaussSupportMeasure d) ≠ ⊤) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∫ y, (f y : ℝ) * gaussScalarKernel σ₀ (x - y) ∂gaussSupportMeasure d) := by
  let ν := (gaussSupportMeasure d).withDensity (fun y ↦ (f y : ℝ≥0∞))
  have hν_restrict : ν.restrict (gaussSupportBall d) = ν := by
    dsimp [ν, gaussSupportMeasure, gaussSupportBall]
    rw [MeasureTheory.restrict_withDensity measurableSet_closedBall,
      Measure.restrict_restrict measurableSet_closedBall, inter_self]
  have hν_fin : ν (gaussSupportBall d) ≠ ⊤ := by
    refine ((measure_mono (subset_univ (gaussSupportBall d))).trans_lt ?_).ne
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact hf_fin.lt_top
  have hparam := ContDiff.parametric_integral (μ := ν)
    (f := fun x y : EuclideanSpace ℝ (Fin d) ↦ gaussScalarKernel σ₀ (x - y))
    (k := gaussSupportBall d) (s₀ := gaussSupportBall d)
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) Subset.rfl hν_fin
    ((contDiff_gaussScalarKernel σ₀).comp (contDiff_fst.sub contDiff_snd))
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦
        ∫ y in gaussSupportBall d, gaussScalarKernel σ₀ (x - y) ∂ν) =
      fun x ↦ ∫ y, (f y : ℝ) * gaussScalarKernel σ₀ (x - y) ∂gaussSupportMeasure d := by
    funext x; rw [hν_restrict, integral_withDensity_eq_integral_smul₀ hf_meas]; rfl
  rwa [heq] at hparam

private lemma contDiff_gaussConv {d : ℕ} (σ₀ : ℝ)
    (w : Lp (EuclideanSpace ℝ (Fin d)) 2 (gaussSupportMeasure d)) :
    ContDiff ℝ (⊤ : ℕ∞) (gaussConv σ₀ w) := by
  have hker_meas : ∀ x : EuclideanSpace ℝ (Fin d),
      AEStronglyMeasurable (fun y ↦ gaussScalarKernel σ₀ (x - y)) (gaussSupportMeasure d) :=
    fun x ↦ ((contDiff_gaussScalarKernel σ₀).continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hmul_int : ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ}, Integrable g (gaussSupportMeasure d) →
      ∀ x : EuclideanSpace ℝ (Fin d),
        Integrable (fun y ↦ g y * gaussScalarKernel σ₀ (x - y)) (gaussSupportMeasure d) :=
    fun hg x ↦ hg.norm.mono' (hg.1.mul (hker_meas x)) (Filter.Eventually.of_forall fun y ↦ by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_gaussScalarKernel_le_one _ _))
  have htoNN_int : ∀ {h : EuclideanSpace ℝ (Fin d) → ℝ}, Integrable h (gaussSupportMeasure d) →
      Integrable (fun y ↦ (Real.toNNReal (h y) : ℝ)) (gaussSupportMeasure d) := fun hh ↦
    hh.norm.mono'
      (NNReal.continuous_coe.comp_aestronglyMeasurable
        (measurable_real_toNNReal.comp_aemeasurable hh.1.aemeasurable).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (NNReal.coe_nonneg _), Real.coe_toNNReal', Real.norm_eq_abs]
        exact max_le (le_abs_self _) (abs_nonneg _))
  have hcoord : ∀ j : Fin d, ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∫ y, (w y j) * gaussScalarKernel σ₀ (x - y) ∂gaussSupportMeasure d) := fun j ↦ by
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ w y j
    have hg_int : Integrable g (gaussSupportMeasure d) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) j).integrable_comp (integrable_gaussBase w)
    let f_pos : EuclideanSpace ℝ (Fin d) → ℝ≥0 := fun y ↦ Real.toNNReal (g y)
    let f_neg : EuclideanSpace ℝ (Fin d) → ℝ≥0 := fun y ↦ Real.toNNReal (-g y)
    have hfp_int : Integrable (fun y ↦ (f_pos y : ℝ)) (gaussSupportMeasure d) := htoNN_int hg_int
    have hfn_int : Integrable (fun y ↦ (f_neg y : ℝ)) (gaussSupportMeasure d) :=
      htoNN_int hg_int.neg
    have hfp_fin : (∫⁻ y, (f_pos y : ℝ≥0∞) ∂gaussSupportMeasure d) ≠ ⊤ := by
      simpa only [ENNReal.ofReal_coe_nnreal] using ((hasFiniteIntegral_iff_ofReal
        (Filter.Eventually.of_forall fun y ↦ NNReal.coe_nonneg (f_pos y))).mp hfp_int.2).ne
    have hfn_fin : (∫⁻ y, (f_neg y : ℝ≥0∞) ∂gaussSupportMeasure d) ≠ ⊤ := by
      simpa only [ENNReal.ofReal_coe_nnreal] using ((hasFiniteIntegral_iff_ofReal
        (Filter.Eventually.of_forall fun y ↦ NNReal.coe_nonneg (f_neg y))).mp hfn_int.2).ne
    have heq_j : (fun x : EuclideanSpace ℝ (Fin d) ↦
          ∫ y, (w y j) * gaussScalarKernel σ₀ (x - y) ∂gaussSupportMeasure d) =
        fun x ↦ (∫ y, (f_pos y : ℝ) * gaussScalarKernel σ₀ (x - y) ∂gaussSupportMeasure d) -
          ∫ y, (f_neg y : ℝ) * gaussScalarKernel σ₀ (x - y) ∂gaussSupportMeasure d := by
      funext x
      rw [← integral_sub (hmul_int hfp_int x) (hmul_int hfn_int x)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      have hreal : g y = (f_pos y : ℝ) - (f_neg y : ℝ) := by
        dsimp [f_pos, f_neg]
        rcases le_total 0 (g y) with hgy | hgy
        · rw [max_eq_left hgy, max_eq_right (neg_nonpos.mpr hgy), sub_zero]
        · rw [max_eq_right hgy, max_eq_left (neg_nonneg.mpr hgy), zero_sub, neg_neg]
      change g y * gaussScalarKernel σ₀ (x - y) = _; rw [hreal, sub_mul]
    rw [heq_j]
    exact (contDiff_gaussConv_scalar_nnreal σ₀
      (measurable_real_toNNReal.comp_aemeasurable hg_int.1.aemeasurable) hfp_fin).sub
      (contDiff_gaussConv_scalar_nnreal σ₀
        (measurable_real_toNNReal.comp_aemeasurable hg_int.neg.1.aemeasurable) hfn_fin)
  have hsum_eq : gaussConv σ₀ w = fun x : EuclideanSpace ℝ (Fin d) ↦
      ∑ j : Fin d, (∫ y, (w y j) * gaussScalarKernel σ₀ (x - y) ∂gaussSupportMeasure d) •
        EuclideanSpace.basisFun (Fin d) ℝ j := by
    funext x
    refine (((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (gaussConv σ₀ w x)).symm).trans
      (Finset.sum_congr rfl fun j _ ↦ ?_)
    congr 1; rw [EuclideanSpace.basisFun_repr]
    change (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) j) (gaussConv σ₀ w x) = _
    rw [gaussConv, ← (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) j).integral_comp_comm
      (integrable_gaussConv_integrand σ₀ w x)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    change gaussScalarKernel σ₀ (x - y) * w y j = w y j * gaussScalarKernel σ₀ (x - y); ring
  rw [hsum_eq]
  exact ContDiff.sum fun j _ ↦ (hcoord j).smul contDiff_const

private lemma fderiv_and_norm_integral_comp_le {d : ℕ} {G H : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (B : EuclideanSpace ℝ (Fin d) →L[ℝ] (G →L[ℝ] H)) (hB : ∀ v, ‖B v‖ ≤ ‖v‖)
    {K : EuclideanSpace ℝ (Fin d) → G} (hK : ContDiff ℝ (1 : ℕ∞ω) K)
    {M₀ M₁ : ℝ} (hM₁ : 0 ≤ M₁) (hK₀ : ∀ z, ‖K z‖ ≤ M₀) (hK₁ : ∀ z, ‖fderiv ℝ K z‖ ≤ M₁)
    (w : Lp (EuclideanSpace ℝ (Fin d)) 2 (gaussSupportMeasure d))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun x ↦ ∫ y, B (w y) (K (x - y)) ∂gaussSupportMeasure d) x₀ =
      (∫ y, (B (w y)).comp (fderiv ℝ K (x₀ - y)) ∂gaussSupportMeasure d) ∧
      ‖fderiv ℝ (fun x ↦ ∫ y, B (w y) (K (x - y)) ∂gaussSupportMeasure d) x₀‖ ≤
        M₁ * gaussMassConst d * ‖w‖ := by
  have hF₀_meas : ∀ x, AEStronglyMeasurable (fun y ↦ B (w y) (K (x - y)))
      (gaussSupportMeasure d) := fun x ↦
    (B.isBoundedBilinearMap.continuous).comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable w).prodMk
        ((hK.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable))
  have hF₀_int : Integrable (fun y ↦ B (w y) (K (x₀ - y))) (gaussSupportMeasure d) :=
    (((integrable_gaussBase w).norm).const_mul M₀).mono' (hF₀_meas x₀)
      (Filter.Eventually.of_forall fun y ↦ ((B (w y)).le_opNorm _).trans
        ((mul_le_mul (hB (w y)) (hK₀ _) (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _)))
  have hK'_cont : Continuous (fderiv ℝ K) := (hK.fderiv_right (m := 0) (by simp)).continuous
  have hF₁_meas : AEStronglyMeasurable
      (fun y ↦ (B (w y)).comp (fderiv ℝ K (x₀ - y))) (gaussSupportMeasure d) :=
    ((isBoundedBilinearMap_comp (𝕜 := ℝ)).continuous).comp_aestronglyMeasurable
      ((B.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable w)).prodMk
        ((hK'_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable))
  have hF₁_bnd : ∀ x y, ‖(B (w y)).comp (fderiv ℝ K (x - y))‖ ≤ M₁ * ‖w y‖ := fun x y ↦
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hB (w y)) (hK₁ (x - y)) (norm_nonneg _) (norm_nonneg _))).trans_eq (mul_comm _ _)
  have hhd : HasFDerivAt (fun x ↦ ∫ y, B (w y) (K (x - y)) ∂gaussSupportMeasure d)
      (∫ y, (B (w y)).comp (fderiv ℝ K (x₀ - y)) ∂gaussSupportMeasure d) x₀ := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ) Filter.univ_mem
      (Filter.Eventually.of_forall hF₀_meas) hF₀_int hF₁_meas
      (Filter.Eventually.of_forall fun y x _ ↦ hF₁_bnd x y)
      (((integrable_gaussBase w).norm).const_mul M₁)
      (Filter.Eventually.of_forall fun y x _ ↦ ?_)
    have hsub : HasFDerivAt (fun q ↦ q - y) (ContinuousLinearMap.id ℝ _) x := by
      have hz : (fun h : EuclideanSpace ℝ (Fin d) ↦
          (x + h - y) - (x - y) - (ContinuousLinearMap.id ℝ _) h) = 0 :=
        funext fun h ↦ by simp only [ContinuousLinearMap.id_apply, Pi.zero_apply]; abel
      rw [hasFDerivAt_iff_isLittleO_nhds_zero, hz]; exact Asymptotics.isLittleO_zero _ _
    have hKx : HasFDerivAt (fun q ↦ K (q - y)) (fderiv ℝ K (x - y)) x := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
        ((hK.differentiable one_ne_zero (x - y)).hasFDerivAt).comp x hsub
    exact (B (w y)).hasFDerivAt.comp x hKx
  refine ⟨hhd.fderiv, ?_⟩; rw [hhd.fderiv]
  have hF₁_int : Integrable (fun y ↦ (B (w y)).comp (fderiv ℝ K (x₀ - y)))
      (gaussSupportMeasure d) :=
    (((integrable_gaussBase w).norm).const_mul M₁).mono' hF₁_meas
      (Filter.Eventually.of_forall (hF₁_bnd x₀))
  calc ‖∫ y, (B (w y)).comp (fderiv ℝ K (x₀ - y)) ∂gaussSupportMeasure d‖
      ≤ ∫ y, ‖(B (w y)).comp (fderiv ℝ K (x₀ - y))‖ ∂gaussSupportMeasure d :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y, M₁ * ‖w y‖ ∂gaussSupportMeasure d :=
        integral_mono hF₁_int.norm (((integrable_gaussBase w).norm).const_mul M₁) (hF₁_bnd x₀)
    _ = M₁ * ∫ y, ‖w y‖ ∂gaussSupportMeasure d := integral_const_mul _ _
    _ ≤ M₁ * (gaussMassConst d * ‖w‖) :=
        mul_le_mul_of_nonneg_left (integral_norm_gaussBase_le w) hM₁
    _ = M₁ * gaussMassConst d * ‖w‖ := by ring

private lemma norm_fderiv_and_iteratedFDeriv_gaussConv_le {d : ℕ} {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (w : Lp (EuclideanSpace ℝ (Fin d)) 2 (gaussSupportMeasure d))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (gaussConv σ₀ w) x₀‖ ≤ (2 / σ₀) * gaussMassConst d * ‖w‖ ∧
      ‖iteratedFDeriv ℝ 2 (gaussConv σ₀ w) x₀‖ ≤ (6 / σ₀ ^ 2) * gaussMassConst d * ‖w‖ := by
  let B₁ := ContinuousLinearMap.smulRightL ℝ ℝ (EuclideanSpace ℝ (Fin d))
    (ContinuousLinearMap.id ℝ ℝ)
  have hB₁ : ∀ v, ‖B₁ v‖ ≤ ‖v‖ := fun v ↦ by
    change ‖(ContinuousLinearMap.id ℝ ℝ).smulRight v‖ ≤ ‖v‖
    rw [ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_of_le_one_left (norm_nonneg v) ContinuousLinearMap.norm_id_le
  have hc1_g : ContDiff ℝ (1 : ℕ∞ω) (gaussScalarKernel (d := d) σ₀) :=
    (contDiff_gaussScalarKernel σ₀).of_le (WithTop.coe_le_coe.mpr le_top)
  have hd1 : ∀ x, fderiv ℝ (gaussConv σ₀ w) x =
      (∫ y, (B₁ (w y)).comp (fderiv ℝ (gaussScalarKernel (d := d) σ₀) (x - y))
        ∂gaussSupportMeasure d) ∧
      ‖fderiv ℝ (gaussConv σ₀ w) x‖ ≤ (2 / σ₀) * gaussMassConst d * ‖w‖ := fun x ↦
    fderiv_and_norm_integral_comp_le B₁ hB₁ hc1_g (by positivity)
      (norm_gaussScalarKernel_le_one σ₀) (norm_fderiv_gaussScalarKernel_le hσ₀) w x
  let B₂ := (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin d))).flip
  have hB₂ : ∀ v, ‖B₂ v‖ ≤ ‖v‖ := fun v ↦
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun L ↦ by
      change ‖L.smulRight v‖ ≤ ‖v‖ * ‖L‖; rw [ContinuousLinearMap.norm_smulRight_apply, mul_comm]
  have hf1_eq : fderiv ℝ (gaussConv σ₀ w) = fun x ↦
      ∫ y, B₂ (w y) (fderiv ℝ (gaussScalarKernel (d := d) σ₀) (x - y)) ∂gaussSupportMeasure d :=
    funext fun x ↦ (hd1 x).1
  have hc1_g' : ContDiff ℝ (1 : ℕ∞ω) (fderiv ℝ (gaussScalarKernel (d := d) σ₀)) :=
    (contDiff_gaussScalarKernel σ₀).fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)
  have hb2_ff : ‖fderiv ℝ (fderiv ℝ (gaussConv σ₀ w)) x₀‖ ≤
      (6 / σ₀ ^ 2) * gaussMassConst d * ‖w‖ := by
    rw [hf1_eq]
    exact (fderiv_and_norm_integral_comp_le B₂ hB₂ hc1_g' (by positivity)
      (norm_fderiv_gaussScalarKernel_le hσ₀) (norm_fderiv_fderiv_gaussScalarKernel_le hσ₀) w x₀).2
  refine ⟨(hd1 x₀).2, ?_⟩
  let e0I := continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
  let e1I := continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
  have h1 : fderiv ℝ (gaussConv σ₀ w) =
      ⇑e1I.toContinuousLinearEquiv ∘ iteratedFDeriv ℝ 1 (gaussConv σ₀ w) := by
    funext y; apply ContinuousLinearMap.ext; intro z
    change (fderiv ℝ (gaussConv σ₀ w) y) z = e1I (iteratedFDeriv ℝ 1 (gaussConv σ₀ w) y) z
    rw [continuousMultilinearCurryFin1_apply, iteratedFDeriv_succ_apply_left]
    have hz : iteratedFDeriv ℝ 0 (gaussConv σ₀ w) =
        ⇑e0I.symm.toContinuousLinearEquiv ∘ gaussConv σ₀ w := rfl
    rw [hz, e0I.symm.toContinuousLinearEquiv.comp_fderiv]
    have hs : (Fin.snoc (0 : Fin 0 → EuclideanSpace ℝ (Fin d)) z :
        Fin 1 → EuclideanSpace ℝ (Fin d)) 0 = z := by simp
    rw [hs]; rfl
  have h2 := congrFun (fderiv_iteratedFDeriv (𝕜 := ℝ) (f := gaussConv σ₀ w) (n := 1)) x₀
  rw [Function.comp_apply] at h2
  let T := fderiv ℝ (iteratedFDeriv ℝ 1 (gaussConv σ₀ w)) x₀
  have hnorm_iter : ‖iteratedFDeriv ℝ 2 (gaussConv σ₀ w) x₀‖ = ‖T‖ := by
    dsimp [T]; rw [h2, LinearIsometryEquiv.norm_map]
  have hT_le : ‖T‖ ≤ ‖fderiv ℝ (fderiv ℝ (gaussConv σ₀ w)) x₀‖ := by
    refine T.opNorm_le_bound
      (ContinuousLinearMap.opNorm_nonneg (fderiv ℝ (fderiv ℝ (gaussConv σ₀ w)) x₀)) fun v ↦ ?_
    have hcomp_eq : fderiv ℝ (fderiv ℝ (gaussConv σ₀ w)) x₀ =
        e1I.toContinuousLinearEquiv.toContinuousLinearMap.comp T := by
      dsimp [T]; rw [h1, e1I.toContinuousLinearEquiv.comp_fderiv]
    calc ‖T v‖ = ‖e1I (T v)‖ := (e1I.norm_map (T v)).symm
      _ = ‖(fderiv ℝ (fderiv ℝ (gaussConv σ₀ w)) x₀) v‖ := by rw [hcomp_eq]; rfl
      _ ≤ ‖fderiv ℝ (fderiv ℝ (gaussConv σ₀ w)) x₀‖ * ‖v‖ :=
          (fderiv ℝ (fderiv ℝ (gaussConv σ₀ w)) x₀).le_opNorm v
  exact (hnorm_iter.trans_le hT_le).trans hb2_ff

/-- For every positive bandwidth `0 < σ₀`, `GaussianVelocitySpace d σ₀` is an admissible Hilbert
space of smooth Gaussian vector fields on `EuclideanSpace ℝ (Fin d)`. -/
theorem isAdmissibleVelocitySpace_gaussian {d : ℕ} {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    IsAdmissibleVelocitySpace d (GaussianVelocitySpace d σ₀) where
  add_apply u w x := by
    rw [coe_gaussianVelocitySpace_apply, coe_gaussianVelocitySpace_apply,
      coe_gaussianVelocitySpace_apply]
    exact gaussConv_add σ₀ u.1 w.1 x
  smul_apply c u x := by
    rw [coe_gaussianVelocitySpace_apply, coe_gaussianVelocitySpace_apply]
    exact gaussConv_smul σ₀ c u.1 x
  smooth_apply u := by rw [coe_gaussianVelocitySpace]; exact contDiff_gaussConv σ₀ u.1
  exists_c2_bound := by
    let C := max (gaussMassConst d)
      (max ((2 / σ₀) * gaussMassConst d) ((6 / σ₀ ^ 2) * gaussMassConst d))
    refine ⟨C, le_trans (gaussMassConst_nonneg d) (le_max_left _ _), fun u x ↦ ?_⟩
    rw [coe_gaussianVelocitySpace]
    have h12 := norm_fderiv_and_iteratedFDeriv_gaussConv_le hσ₀ u.1 x
    have hu_norm : ‖u.1‖ = ‖u‖ := rfl
    exact ⟨(norm_gaussConv_le σ₀ u.1 x).trans
        (by rw [hu_norm]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg u)),
      h12.1.trans (by
        rw [hu_norm]
        exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
          (norm_nonneg u)),
      h12.2.trans (by
        rw [hu_norm]
        exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
          (norm_nonneg u))⟩

/-- In positive ambient dimension `d ≠ 0` and for `0 < σ₀`, `GaussianVelocitySpace d σ₀` contains a
smooth Gaussian vector field that is nonzero at the origin. -/
theorem exists_gaussianVelocitySpace_apply_zero_ne_zero {d : ℕ} [NeZero d] {σ₀ : ℝ}
    (hσ₀ : 0 < σ₀) : ∃ u : GaussianVelocitySpace d σ₀, u 0 ≠ 0 ∧ u ≠ 0 := by
  have hfin : IsFiniteMeasure (gaussSupportMeasure d) := isFiniteMeasure_gaussSupportMeasure d
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, NeZero.pos d⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 ⟨0, NeZero.pos d⟩
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at he₀_norm; norm_num at he₀_norm
  let w₀ := Lp.const 2 (gaussSupportMeasure d) e₀
  have hw₀_zero : gaussConv σ₀ w₀ 0 ≠ 0 := by
    rw [gaussConv]
    have hae : ∀ᵐ y ∂gaussSupportMeasure d,
        gaussScalarKernel σ₀ ((0 : EuclideanSpace ℝ (Fin d)) - y) • w₀ y =
          gaussScalarKernel σ₀ (-y) • e₀ := by
      filter_upwards [Lp.coeFn_const 2 (gaussSupportMeasure d) e₀] with y hy
      rw [zero_sub, hy, Function.const_apply]
    rw [integral_congr_ae hae, integral_smul_const]
    have hball_pos : 0 < (gaussSupportMeasure d).real univ := by
      rw [Measure.real, gaussSupportMeasure, Measure.restrict_apply_univ]
      exact ENNReal.toReal_pos
        (((Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d))
          zero_lt_one).trans_le (measure_mono ball_subset_closedBall)).ne')
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).measure_lt_top.ne
    have hint_ker : Integrable (fun y ↦ gaussScalarKernel σ₀ (-y)) (gaussSupportMeasure d) :=
      (integrable_const (1 : ℝ)).mono'
        (((contDiff_gaussScalarKernel σ₀).continuous.comp continuous_neg).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun y ↦ norm_gaussScalarKernel_le_one σ₀ (-y))
    have hae_le : ∀ᵐ y ∂gaussSupportMeasure d,
        Real.exp (-1 / σ₀ ^ 2) ≤ gaussScalarKernel σ₀ (-y) := by
      have hmeas_ball : MeasurableSet (gaussSupportBall d) := measurableSet_closedBall
      filter_upwards [ae_restrict_mem hmeas_ball] with y hy
      rw [gaussSupportBall, mem_closedBall_zero_iff] at hy
      rw [gaussScalarKernel, Real.exp_le_exp, norm_neg, neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_right (by nlinarith [norm_nonneg y]) (sq_pos_of_pos hσ₀).le
    have hle := integral_mono_ae (integrable_const _) hint_ker hae_le
    rw [integral_const, smul_eq_mul, mul_comm] at hle
    exact smul_ne_zero (lt_of_lt_of_le (mul_pos (Real.exp_pos _) hball_pos) hle).ne' he₀_ne
  have hN_comp : CompleteSpace (gaussNullSubmodule d σ₀) :=
    (isClosed_gaussNullSubmodule d σ₀).completeSpace_coe
  have hN_proj : (gaussNullSubmodule d σ₀).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace (gaussNullSubmodule d σ₀)
  obtain ⟨y, hyN, z, hzO, hw₀_eq⟩ := Submodule.exists_add_mem_mem_orthogonal
    (K := gaussNullSubmodule d σ₀) w₀
  let u : GaussianVelocitySpace d σ₀ := ⟨z, hzO⟩
  have hy0 : gaussConv σ₀ y 0 = 0 := by
    unfold gaussNullSubmodule at hyN; rw [Submodule.mem_iInf] at hyN; exact hyN 0
  have hu0 : u 0 = gaussConv σ₀ w₀ 0 := by
    rw [coe_gaussianVelocitySpace_apply]
    change gaussConv σ₀ z 0 = gaussConv σ₀ w₀ 0
    rw [hw₀_eq, gaussConv_add, hy0, zero_add]
  refine ⟨u, by rw [hu0]; exact hw₀_zero, fun huz ↦ hw₀_zero ?_⟩
  rw [← hu0, huz, coe_gaussianVelocitySpace_apply]
  change gaussConv σ₀ 0 0 = 0
  simpa using gaussConv_smul σ₀ (0 : ℝ)
    (0 : Lp (EuclideanSpace ℝ (Fin d)) 2 (gaussSupportMeasure d)) 0

/-- `GaussianVelocitySpace d σ₀` is nontrivial whenever `d ≠ 0` and `0 < σ₀`. -/
theorem nontrivial_gaussianVelocitySpace {d : ℕ} [NeZero d] {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    Nontrivial (GaussianVelocitySpace d σ₀) := by
  obtain ⟨u, _, hu_ne⟩ := exists_gaussianVelocitySpace_apply_zero_ne_zero (d := d) hσ₀
  exact ⟨⟨u, 0, hu_ne⟩⟩

end
end Papers.arxiv_2103_12441
