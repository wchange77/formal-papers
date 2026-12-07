module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashant Solanki, Nikolaus Vertovec, Yannik
   Schnitzer, Jasper Van Beers, Coen de Visser, Alessandro Abate, "Certified Approximate
   Reachability (CARe): Formal Error Bounds on Deep Learning of Reachable Sets",
   arXiv:2503.23912 (v1), https://arxiv.org/abs/2503.23912. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23912.ValueFunction

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Hamiltonian Integral Test-Function Bounds

Local integral comparison bounds for `C¹` test functions `φ : ℝ × ℝ^m → ℝ` whose PDE operator
`∂_t φ + H(t, x, ∇_x φ) + c` satisfies a strict sign condition at `(t, x₀)`:
* when `∂_t φ + H(t, x, ∇_x φ) + c ≤ -θ < 0`, a measurable feedback yields a nonanticipative
  disturbance strategy forcing the integral increment below `-(θ * σ / 2)` for small `σ > 0`;
* when `θ ≤ ∂_t φ + H(t, x, ∇_x φ) + c`, a constant optimal control forces the integral increment
  above `θ * σ / 2` for small `σ > 0`.

## Main declarations

* `Papers.«arxiv-2503.23912».hamiltonianTest_upper_of_le`: nonanticipative strategy upper bound
  from a negative Hamiltonian test-function inequality (`\label{lemma_hamiltonian_1}`, Part I).
* `Papers.«arxiv-2503.23912».hamiltonianTest_lower_of_ge`: constant-control lower bound from a
  positive Hamiltonian test-function inequality (`\label{lemma_hamiltonian_1}`, Part II).

## Source correspondence

* `appedix.tex` (`\label{lemma_hamiltonian_1}`): Parts I and II providing the local test-function
  integral inequalities needed for the viscosity-solution verification theorem.
-/

public section

open Filter Function InnerProductSpace MeasureTheory Set intervalIntegral
open scoped Gradient NNReal Topology

namespace Papers.arxiv_2503_23912

section HamiltonianTestHelpers

private lemma deriv_time_eq_fderiv {m : ℕ} {φ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    {p : ℝ × EuclideanSpace ℝ (Fin m)}
    (hcd : ContDiffAt ℝ 1 (Function.uncurry φ) p) :
    deriv (fun r ↦ φ r p.2) p.1 = fderiv ℝ (Function.uncurry φ) p (1, 0) := by
  have hdiff := hcd.differentiableAt one_ne_zero
  have hline : HasDerivAt (fun r : ℝ ↦ (r, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact (hdiff.hasFDerivAt.comp_hasDerivAt p.1 hline).deriv

private lemma gradient_space_eq_fderiv {m : ℕ} {φ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    {p : ℝ × EuclideanSpace ℝ (Fin m)}
    (hcd : ContDiffAt ℝ 1 (Function.uncurry φ) p) :
    gradient (φ p.1) p.2 =
      (toDual ℝ (EuclideanSpace ℝ (Fin m))).symm
        ((fderiv ℝ (Function.uncurry φ) p).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin m)))) := by
  have hdiff := hcd.differentiableAt one_ne_zero
  have hline : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) ↦ (p.1, z))
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin m))) p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  have hfderiv := (hdiff.hasFDerivAt.comp p.2 hline).fderiv
  change fderiv ℝ (φ p.1) p.2 = _ at hfderiv
  rw [gradient, hfderiv]

private lemma bddBelow_inner_D {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))} {D : Set (EuclideanSpace ℝ (Fin l))}
    {t₀ T C₁ C₂ : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂)
    {t : ℝ} (ht : t ∈ Icc t₀ T) (x p : EuclideanSpace ℝ (Fin m))
    {u : EuclideanSpace ℝ (Fin k)} (hu : u ∈ U) :
    BddBelow ((fun d ↦ ⟪f t x u d, p⟫_ℝ) '' D) := by
  refine ⟨-(C₁ * ‖p‖), ?_⟩
  rintro _ ⟨d, hd, rfl⟩
  have hnorm := (abs_real_inner_le_norm (f t x u d) p).trans
    (mul_le_mul_of_nonneg_right (hf.norm_le t ht x u hu d hd) (norm_nonneg p))
  exact (abs_le.mp hnorm).1

private lemma bddAbove_sInf_inner_U {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))} {D : Set (EuclideanSpace ℝ (Fin l))}
    {t₀ T C₁ C₂ : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂)
    {t : ℝ} (ht : t ∈ Icc t₀ T) (x p : EuclideanSpace ℝ (Fin m)) :
    BddAbove ((fun u ↦ sInf ((fun d ↦ ⟪f t x u d, p⟫_ℝ) '' D)) '' U) := by
  refine ⟨C₁ * ‖p‖, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨d₀, hd₀⟩ := hf.nonempty_D
  have hle : ⟪f t x u d₀, p⟫_ℝ ≤ C₁ * ‖p‖ :=
    (le_abs_self _).trans <| (abs_real_inner_le_norm _ _).trans <|
      mul_le_mul_of_nonneg_right (hf.norm_le t ht x u hu d₀ hd₀) (norm_nonneg p)
  exact (csInf_le (bddBelow_inner_D hf ht x p hu) ⟨d₀, hd₀, rfl⟩).trans hle

private noncomputable def pickFeedback {k l : ℕ} (d₀ : EuclideanSpace ℝ (Fin l)) (δ : ℝ) :
    List (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l)) →
      EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin l)
  | [] => fun _ ↦ d₀
  | (u, d) :: rest => fun v ↦ if dist v u < δ then d else pickFeedback d₀ δ rest v

private lemma measurable_pickFeedback {k l : ℕ} (d₀ : EuclideanSpace ℝ (Fin l)) (δ : ℝ)
    (L : List (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l))) :
    Measurable (pickFeedback d₀ δ L) := by
  induction L with
  | nil => exact measurable_const
  | cons p rest ih =>
      rcases p with ⟨u, d⟩
      dsimp only [pickFeedback]
      refine Measurable.ite ?_ measurable_const ih
      exact measurableSet_lt (continuous_id.dist continuous_const).measurable measurable_const

private lemma pickFeedback_mem {k l : ℕ} {D : Set (EuclideanSpace ℝ (Fin l))}
    {d₀ : EuclideanSpace ℝ (Fin l)} (hd₀ : d₀ ∈ D) (δ : ℝ)
    {L : List (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l))}
    (hL : ∀ p ∈ L, p.2 ∈ D) (v : EuclideanSpace ℝ (Fin k)) :
    pickFeedback d₀ δ L v ∈ D := by
  induction L with
  | nil => exact hd₀
  | cons p rest ih =>
      rcases p with ⟨u, d⟩
      dsimp only [pickFeedback]
      split_ifs
      · exact hL (u, d) (by simp)
      · exact ih fun q hq ↦ hL q (by simp [hq])

private lemma pickFeedback_spec {k l : ℕ} (d₀ : EuclideanSpace ℝ (Fin l)) (δ : ℝ)
    {L : List (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l))}
    {v : EuclideanSpace ℝ (Fin k)} (hv : ∃ p ∈ L, dist v p.1 < δ) :
    ∃ p ∈ L, dist v p.1 < δ ∧ pickFeedback d₀ δ L v = p.2 := by
  induction L with
  | nil =>
      rcases hv with ⟨p, hp, _⟩
      simp at hp
  | cons q rest ih =>
      rcases q with ⟨u, d⟩
      dsimp only [pickFeedback]
      by_cases hvu : dist v u < δ
      · exact ⟨(u, d), by simp, hvu, ite_eq_left_iff.mpr fun h ↦ False.elim (h hvu)⟩
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hvu h)]
        obtain ⟨p, hp, hdist⟩ := hv
        rcases List.mem_cons.mp hp with rfl | hrest
        · exact False.elim (hvu hdist)
        · obtain ⟨q', hq', hqdist, hqeq⟩ := ih ⟨p, hrest, hdist⟩
          exact ⟨q', List.mem_cons_of_mem _ hq', hqdist, hqeq⟩

private lemma exists_hamiltonianTest_modulus {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {t₀ T C₁ C₂ : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂)
    {θ : ℝ} (hθ : 0 < θ) {t : ℝ} (ht : t ∈ Icc t₀ T)
    {x₀ : EuclideanSpace ℝ (Fin m)}
    {φ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (t, x₀)) :
    ∃ δ > 0, ∃ σ₀ > 0,
      (∀ σ ∈ Ioc 0 σ₀, t + σ ≤ T →
        ∀ u d, IsControlOn U t (t + σ) u → IsDisturbanceOn D t (t + σ) d →
          IntervalIntegrable
            (fun s ↦ deriv (fun r ↦ φ r (caratheodoryTraj f t x₀ u d (t + σ) s)) s +
              ⟪f s (caratheodoryTraj f t x₀ u d (t + σ) s) (u s) (d s),
                gradient (φ s) (caratheodoryTraj f t x₀ u d (t + σ) s)⟫_ℝ)
            volume t (t + σ) ∧
          φ (t + σ) (caratheodoryTraj f t x₀ u d (t + σ) (t + σ)) - φ t x₀ =
            ∫ s in t..(t + σ),
              (deriv (fun r ↦ φ r (caratheodoryTraj f t x₀ u d (t + σ) s)) s +
                ⟪f s (caratheodoryTraj f t x₀ u d (t + σ) s) (u s) (d s),
                  gradient (φ s) (caratheodoryTraj f t x₀ u d (t + σ) s)⟫_ℝ)) ∧
      (∀ σ ∈ Ioc 0 σ₀, t + σ ≤ T →
        ∀ u d, IsControlOn U t (t + σ) u → IsDisturbanceOn D t (t + σ) d →
          ∀ s ∈ Icc t (t + σ), ∀ u₀ ∈ U, ∀ u₁ ∈ U, ∀ d₀ ∈ D, dist u₁ u₀ < δ →
            |deriv (fun r ↦ φ r (caratheodoryTraj f t x₀ u d (t + σ) s)) s +
              ⟪f s (caratheodoryTraj f t x₀ u d (t + σ) s) u₁ d₀,
                gradient (φ s) (caratheodoryTraj f t x₀ u d (t + σ) s)⟫_ℝ -
              (deriv (fun r ↦ φ r x₀) t + ⟪f t x₀ u₀ d₀, gradient (φ t) x₀⟫_ℝ)| <
              θ / 4) := by
  obtain ⟨σ_int, hσ_int_pos, h_int⟩ := comp_contDiffAt_caratheodoryTraj_integral hf ht hφ
  have hcd_nhds : {p : ℝ × EuclideanSpace ℝ (Fin m) |
      ContDiffAt ℝ 1 (Function.uncurry φ) p} ∈ 𝓝 (t, x₀) :=
    hφ.eventually (by simp)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hcd_nhds
  let r₁ : ℝ := r / 2
  have hr₁_pos : 0 < r₁ := half_pos hr_pos
  have hr₁_lt : r₁ < r := half_lt_self hr_pos
  let K₁ : Set (ℝ × EuclideanSpace ℝ (Fin m)) :=
    (Icc t₀ T ∩ Icc (t - r₁) (t + r₁)) ×ˢ Metric.closedBall x₀ r₁
  have hK₁_compact : IsCompact K₁ :=
    (isCompact_Icc.inter_right isClosed_Icc).prod (isCompact_closedBall x₀ r₁)
  have hK₁_ball : K₁ ⊆ Metric.ball (t, x₀) r := by
    rintro ⟨s, y⟩ ⟨⟨_, hs⟩, hy⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1, hs.2, hr₁_lt]
    · rw [Metric.mem_closedBall] at hy
      linarith [hy, hr₁_lt]
  have hK₁_time : K₁ ⊆ Icc t₀ T ×ˢ Set.univ := by
    rintro ⟨s, y⟩ ⟨⟨hs, _⟩, _⟩
    exact ⟨hs, trivial⟩
  let K : Set ((ℝ × EuclideanSpace ℝ (Fin m)) ×
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l))) :=
    K₁ ×ˢ (U ×ˢ D)
  have hK_compact : IsCompact K := hK₁_compact.prod (hf.isCompact_U.prod hf.isCompact_D)
  let Λ₀ : ((ℝ × EuclideanSpace ℝ (Fin m)) ×
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l))) → ℝ :=
    fun q ↦ deriv (fun r' ↦ φ r' q.1.2) q.1.1 +
      ⟪f q.1.1 q.1.2 q.2.1 q.2.2, gradient (φ q.1.1) q.1.2⟫_ℝ
  have hfderiv_cont : ContinuousOn (fderiv ℝ (Function.uncurry φ)) K₁ := by
    intro p hp
    exact (hr_sub (hK₁_ball hp)).continuousAt_fderiv one_ne_zero |>.continuousWithinAt
  have hderiv_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦
      deriv (fun r' ↦ φ r' p.2) p.1) K₁ := by
    have hcont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦
        fderiv ℝ (Function.uncurry φ) p ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin m)))) K₁ :=
      (continuous_id.clm_apply continuous_const).comp_continuousOn hfderiv_cont
    refine hcont.congr ?_
    intro p hp
    exact deriv_time_eq_fderiv (hr_sub (hK₁_ball hp))
  have hgrad_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦
      gradient (φ p.1) p.2) K₁ := by
    have hcomp_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦
        (toDual ℝ (EuclideanSpace ℝ (Fin m))).symm
          ((fderiv ℝ (Function.uncurry φ) p).comp
            (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin m))))) K₁ :=
      (toDual ℝ (EuclideanSpace ℝ (Fin m))).symm.continuous.comp_continuousOn
        ((continuous_id.clm_comp continuous_const).comp_continuousOn hfderiv_cont)
    refine hcomp_cont.congr ?_
    intro p hp
    exact gradient_space_eq_fderiv (hr_sub (hK₁_ball hp))
  have hΛ₀_cont : ContinuousOn Λ₀ K := by
    have hf_cont : ContinuousOn
        (fun q : (ℝ × EuclideanSpace ℝ (Fin m)) ×
          (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l)) ↦
          f q.1.1 q.1.2 q.2.1 q.2.2) K :=
      hf.continuousOn.mono (prod_mono hK₁_time Subset.rfl)
    have hdt : ContinuousOn
        (fun q : (ℝ × EuclideanSpace ℝ (Fin m)) ×
          (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l)) ↦
          deriv (fun r' ↦ φ r' q.1.2) q.1.1) K :=
      hderiv_cont.comp continuousOn_fst (fun _ hq ↦ hq.1)
    have hgr : ContinuousOn
        (fun q : (ℝ × EuclideanSpace ℝ (Fin m)) ×
          (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l)) ↦
          gradient (φ q.1.1) q.1.2) K :=
      hgrad_cont.comp continuousOn_fst (fun _ hq ↦ hq.1)
    exact hdt.add (hf_cont.inner hgr)
  have hΛ₀_uc : UniformContinuousOn Λ₀ K := hK_compact.uniformContinuousOn_of_continuous hΛ₀_cont
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hΛ₀_uc (θ / 4) (by positivity)
  let ρ : ℝ := min r₁ (δ / 2)
  have hρ_pos : 0 < ρ := lt_min hr₁_pos (half_pos hδ_pos)
  let σ₁ : ℝ := min ρ (ρ / (C₁ + 1))
  have hσ₁_pos : 0 < σ₁ := lt_min hρ_pos (div_pos hρ_pos (by linarith [hf.nonneg_bound]))
  let σ₀ : ℝ := min σ_int σ₁
  have hσ₀_pos : 0 < σ₀ := lt_min hσ_int_pos hσ₁_pos
  refine ⟨δ, hδ_pos, σ₀, hσ₀_pos, ?_, ?_⟩
  · intro σ hσ hσT u d hu hd
    exact h_int σ ⟨hσ.1, hσ.2.trans (min_le_left _ _)⟩ hσT u d hu hd
  · intro σ hσ hσT u d hu hd s hs u₀ hu₀ u₁ hu₁ d₀ hd₀ hdist_u
    have hσ_le : σ ≤ σ₁ := hσ.2.trans (min_le_right _ _)
    have hσ_ρ : σ ≤ ρ := hσ_le.trans (min_le_left _ _)
    have hCσ_lt : C₁ * σ < ρ := by
      have h1 : σ ≤ ρ / (C₁ + 1) := hσ_le.trans (min_le_right _ _)
      have h2 : C₁ * σ ≤ C₁ * (ρ / (C₁ + 1)) := mul_le_mul_of_nonneg_left h1 hf.nonneg_bound
      have hpos : 0 < C₁ + 1 := by linarith [hf.nonneg_bound]
      have h3 : C₁ * (ρ / (C₁ + 1)) < ρ := by
        rw [mul_div_assoc', div_lt_iff₀ hpos]
        nlinarith
      exact h2.trans_lt h3
    have htσ_mem : t + σ ∈ Icc t₀ T := ⟨by linarith [ht.1, hσ.1], hσT⟩
    have hf_sub : IsGameDynamics f U D t (t + σ) C₁ C₂ :=
      hf.mono_interval ht htσ_mem (by linarith [hσ.1])
    let traj := caratheodoryTraj f t x₀ u d (t + σ)
    have hnorm : ‖traj s - x₀‖ ≤ C₁ * (s - t) :=
      norm_caratheodoryTraj_sub_init_le hf_sub hu hd x₀ hs
    have hdist_x : dist (traj s) x₀ < ρ := by
      rw [dist_eq_norm]
      have hst_le : C₁ * (s - t) ≤ C₁ * σ :=
        mul_le_mul_of_nonneg_left (by linarith [hs.2]) hf.nonneg_bound
      exact (hnorm.trans hst_le).trans_lt hCσ_lt
    have hdist_t : dist s t ≤ ρ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      linarith [hs.2, hσ_ρ]
    have hs_K₁ : (s, traj s) ∈ K₁ := by
      refine ⟨⟨⟨ht.1.trans hs.1, hs.2.trans hσT⟩, ?_⟩, ?_⟩
      · have hsr₁ : s - t ≤ r₁ := by
          have : s - t ≤ ρ := by linarith [hs.2, hσ_ρ]
          exact this.trans (min_le_left _ _)
        exact ⟨by linarith [hs.1, hr₁_pos], by linarith⟩
      · rw [Metric.mem_closedBall]
        exact hdist_x.le.trans (min_le_left _ _)
    have ht_K₁ : (t, x₀) ∈ K₁ :=
      ⟨⟨ht, by constructor <;> linarith [hr₁_pos]⟩, Metric.mem_closedBall_self hr₁_pos.le⟩
    have hq₁_K : ((s, traj s), (u₁, d₀)) ∈ K := ⟨hs_K₁, ⟨hu₁, hd₀⟩⟩
    have hq₀_K : ((t, x₀), (u₀, d₀)) ∈ K := ⟨ht_K₁, ⟨hu₀, hd₀⟩⟩
    have hdist_q : dist ((s, traj s), (u₁, d₀)) ((t, x₀), (u₀, d₀)) < δ := by
      rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff, max_lt_iff]
      have hρ_lt : ρ < δ := (min_le_right r₁ (δ / 2)).trans_lt (half_lt_self hδ_pos)
      exact ⟨⟨hdist_t.trans_lt hρ_lt, hdist_x.trans hρ_lt⟩,
        ⟨hdist_u, by simpa only [dist_self] using hδ_pos⟩⟩
    have hlt := hδ _ hq₁_K _ hq₀_K hdist_q
    rw [Real.dist_eq] at hlt
    exact hlt

end HamiltonianTestHelpers

/-- Local integral upper bound for a `C¹` test function satisfying
`∂_t φ + H(t, x₀, ∇_x φ) + c ≤ -θ < 0` at `(t, x₀)` (`\label{lemma_hamiltonian_1}`, Part I).
For all sufficiently small `σ > 0` (`t + σ ≤ T`), there exists a nonanticipative strategy `β`
such that every admissible control `u` yields
`φ(t + σ, x(t + σ)) - φ(t, x₀) + ∫ _ in t..(t + σ), c ≤ -(θ * σ / 2)`. -/
theorem hamiltonianTest_upper_of_le {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {t₀ T C₁ C₂ : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂)
    (c θ : ℝ) (hθ : 0 < θ) {t : ℝ} (ht : t ∈ Icc t₀ T)
    {x₀ : EuclideanSpace ℝ (Fin m)}
    {φ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (t, x₀))
    (hle : deriv (fun r ↦ φ r x₀) t +
      hamiltonian f U D t x₀ (gradient (φ t) x₀) + c ≤ -θ) :
    ∃ σ₀ > 0, ∀ σ ∈ Ioc 0 σ₀, t + σ ≤ T →
      ∃ β, IsNonanticipative U D t (t + σ) β ∧
        ∀ u, IsControlOn U t (t + σ) u →
          φ (t + σ) (caratheodoryTraj f t x₀ u (β u) (t + σ) (t + σ)) - φ t x₀ +
            ∫ _ in t..(t + σ), c ≤ -(θ * σ / 2) := by
  obtain ⟨δ, hδ_pos, σ₀, hσ₀_pos, h_int, h_osc⟩ :=
    exists_hamiltonianTest_modulus hf hθ ht hφ
  have hchoice : ∀ u : U, ∃ d ∈ D,
      deriv (fun r ↦ φ r x₀) t + ⟪f t x₀ u.1 d, gradient (φ t) x₀⟫_ℝ + c <
        -(3 * θ / 4) := by
    intro u
    have hbdd_U := bddAbove_sInf_inner_U hf ht x₀ (gradient (φ t) x₀)
    have hinf_le : sInf ((fun d ↦ ⟪f t x₀ u.1 d, gradient (φ t) x₀⟫_ℝ) '' D) ≤
        hamiltonian f U D t x₀ (gradient (φ t) x₀) := by
      rw [hamiltonian_def]
      exact le_csSup hbdd_U ⟨u.1, u.2, rfl⟩
    have hlt_inf : sInf ((fun d ↦ ⟪f t x₀ u.1 d, gradient (φ t) x₀⟫_ℝ) '' D) <
        -(3 * θ / 4) - deriv (fun r ↦ φ r x₀) t - c := by
      linarith
    have hbdd_D := bddBelow_inner_D hf ht x₀ (gradient (φ t) x₀) u.2
    obtain ⟨_, ⟨d, hd, rfl⟩, hlt_d⟩ := (csInf_lt_iff hbdd_D (hf.nonempty_D.image _)).mp hlt_inf
    exact ⟨d, hd, by linarith⟩
  choose dFun hdFun_mem hdFun_lt using hchoice
  have hcover : U ⊆ ⋃ u : U, Metric.ball u.1 δ := by
    intro u hu
    exact Set.mem_iUnion.mpr ⟨⟨u, hu⟩, Metric.mem_ball_self hδ_pos⟩
  obtain ⟨S, hS⟩ := hf.isCompact_U.elim_finite_subcover (fun u : U ↦ Metric.ball u.1 δ)
    (fun _ ↦ Metric.isOpen_ball) hcover
  obtain ⟨d₀, hd₀⟩ := hf.nonempty_D
  let L : List (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l)) :=
    S.toList.map (fun u : U ↦ (u.1, dFun u))
  let β₁ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin l) := pickFeedback d₀ δ L
  have hL_U : ∀ p ∈ L, p.1 ∈ U := by
    rintro p hp
    rcases List.mem_map.mp hp with ⟨u, _, rfl⟩
    exact u.2
  have hL_D : ∀ p ∈ L, p.2 ∈ D := by
    rintro p hp
    rcases List.mem_map.mp hp with ⟨u, _, rfl⟩
    exact hdFun_mem u
  have hL_lt : ∀ p ∈ L,
      deriv (fun r ↦ φ r x₀) t + ⟪f t x₀ p.1 p.2, gradient (φ t) x₀⟫_ℝ + c <
        -(3 * θ / 4) := by
    rintro p hp
    rcases List.mem_map.mp hp with ⟨u, _, rfl⟩
    exact hdFun_lt u
  have hβ₁_meas : Measurable β₁ := measurable_pickFeedback d₀ δ L
  have hβ₁_mem : ∀ v ∈ U, β₁ v ∈ D := fun v _ ↦ pickFeedback_mem hd₀ δ hL_D v
  refine ⟨σ₀, hσ₀_pos, fun σ hσ hσT ↦ ?_⟩
  refine ⟨fun u s ↦ β₁ (u s), isNonanticipative_of_measurable_feedback hβ₁_meas hβ₁_mem, ?_⟩
  intro u hu
  have hd : IsDisturbanceOn D t (t + σ) (fun s ↦ β₁ (u s)) :=
    (isNonanticipative_iff.mp
      (isNonanticipative_of_measurable_feedback hβ₁_meas hβ₁_mem)).1 u hu
  obtain ⟨hint, heq⟩ := h_int σ hσ hσT u (fun s ↦ β₁ (u s)) hu hd
  have hle_pt : ∀ s ∈ Icc t (t + σ),
      deriv (fun r ↦ φ r (caratheodoryTraj f t x₀ u (fun s ↦ β₁ (u s)) (t + σ) s)) s +
        ⟪f s (caratheodoryTraj f t x₀ u (fun s ↦ β₁ (u s)) (t + σ) s) (u s) (β₁ (u s)),
          gradient (φ s) (caratheodoryTraj f t x₀ u (fun s ↦ β₁ (u s)) (t + σ) s)⟫_ℝ + c ≤
        -(θ / 2) := by
    intro s hs
    have hus : u s ∈ U := (isControlOn_iff.mp hu).2 s hs
    have hmem_u : ∃ p ∈ L, dist (u s) p.1 < δ := by
      have hU := hS hus
      simp only [Set.mem_iUnion, exists_prop] at hU
      obtain ⟨w, hwS, hwball⟩ := hU
      refine ⟨(w.1, dFun w), List.mem_map.mpr ⟨w, Finset.mem_toList.mpr hwS, rfl⟩, ?_⟩
      simpa [Metric.mem_ball] using hwball
    obtain ⟨p, hpL, hpdist, hpeq⟩ := pickFeedback_spec d₀ δ hmem_u
    have hosc := h_osc σ hσ hσT u (fun s ↦ β₁ (u s)) hu hd s hs p.1 (hL_U p hpL)
      (u s) hus p.2 (hL_D p hpL) hpdist
    have hpt := hL_lt p hpL
    have h1 : deriv (fun r ↦ φ r (caratheodoryTraj f t x₀ u (fun s ↦ β₁ (u s)) (t + σ) s)) s +
        ⟪f s (caratheodoryTraj f t x₀ u (fun s ↦ β₁ (u s)) (t + σ) s) (u s) p.2,
          gradient (φ s) (caratheodoryTraj f t x₀ u (fun s ↦ β₁ (u s)) (t + σ) s)⟫_ℝ + c <
        -(θ / 2) := by
      have := (abs_lt.mp hosc).2
      linarith
    have hβ_eq : β₁ (u s) = p.2 := hpeq
    rw [hβ_eq]
    exact h1.le
  rw [heq, ← intervalIntegral.integral_add hint intervalIntegrable_const]
  have hmono := intervalIntegral.integral_mono_on (by linarith [hσ.1])
    (hint.add intervalIntegrable_const) intervalIntegrable_const hle_pt
  have hconst : (∫ _ in t..(t + σ), -(θ / 2)) = -(θ * σ / 2) := by
    rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]
    ring
  exact hmono.trans_eq hconst

/-- Local integral lower bound for a `C¹` test function satisfying
`θ ≤ ∂_t φ + H(t, x₀, ∇_x φ) + c` with `0 < θ` at `(t, x₀)` (`\label{lemma_hamiltonian_1}`,
Part II). For all sufficiently small `σ > 0` (`t + σ ≤ T`), there exists an admissible control `u`
such that every nonanticipative strategy `β` yields
`θ * σ / 2 ≤ φ(t + σ, x(t + σ)) - φ(t, x₀) + ∫ _ in t..(t + σ), c`. -/
theorem hamiltonianTest_lower_of_ge {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {t₀ T C₁ C₂ : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂)
    (c θ : ℝ) (hθ : 0 < θ) {t : ℝ} (ht : t ∈ Icc t₀ T)
    {x₀ : EuclideanSpace ℝ (Fin m)}
    {φ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (t, x₀))
    (hge : θ ≤ deriv (fun r ↦ φ r x₀) t +
      hamiltonian f U D t x₀ (gradient (φ t) x₀) + c) :
    ∃ σ₀ > 0, ∀ σ ∈ Ioc 0 σ₀, t + σ ≤ T →
      ∃ u, IsControlOn U t (t + σ) u ∧
        ∀ β, IsNonanticipative U D t (t + σ) β →
          θ * σ / 2 ≤
            φ (t + σ) (caratheodoryTraj f t x₀ u (β u) (t + σ) (t + σ)) - φ t x₀ +
              ∫ _ in t..(t + σ), c := by
  obtain ⟨δ, hδ_pos, σ₀, hσ₀_pos, h_int, h_osc⟩ :=
    exists_hamiltonianTest_modulus hf hθ ht hφ
  have hlt_sup : 3 * θ / 4 - deriv (fun r ↦ φ r x₀) t - c <
      sSup ((fun u ↦ sInf ((fun d ↦ ⟪f t x₀ u d, gradient (φ t) x₀⟫_ℝ) '' D)) '' U) := by
    rw [← hamiltonian_def]
    linarith
  have hne_U :
      ((fun u ↦ sInf ((fun d ↦ ⟪f t x₀ u d, gradient (φ t) x₀⟫_ℝ) '' D)) '' U).Nonempty :=
    hf.nonempty_U.image _
  obtain ⟨_, ⟨uStar, huStar, rfl⟩, huStar_gt⟩ := (lt_csSup_iff
    (bddAbove_sInf_inner_U hf ht x₀ (gradient (φ t) x₀)) hne_U).mp hlt_sup
  refine ⟨σ₀, hσ₀_pos, fun σ hσ hσT ↦ ?_⟩
  refine ⟨fun _ ↦ uStar, isControlOn_const huStar, ?_⟩
  intro β hβ
  have hu : IsControlOn U t (t + σ) (fun _ ↦ uStar) := isControlOn_const huStar
  have hd : IsDisturbanceOn D t (t + σ) (β (fun _ ↦ uStar)) :=
    (isNonanticipative_iff.mp hβ).1 _ hu
  obtain ⟨hint, heq⟩ := h_int σ hσ hσT (fun _ ↦ uStar) (β (fun _ ↦ uStar)) hu hd
  have hge_pt : ∀ s ∈ Icc t (t + σ),
      θ / 2 ≤
        deriv (fun r ↦ φ r (caratheodoryTraj f t x₀ (fun _ ↦ uStar) (β (fun _ ↦ uStar))
          (t + σ) s)) s +
          ⟪f s (caratheodoryTraj f t x₀ (fun _ ↦ uStar) (β (fun _ ↦ uStar)) (t + σ) s)
            uStar (β (fun _ ↦ uStar) s),
            gradient (φ s) (caratheodoryTraj f t x₀ (fun _ ↦ uStar) (β (fun _ ↦ uStar))
              (t + σ) s)⟫_ℝ + c := by
    intro s hs
    have hds : β (fun _ ↦ uStar) s ∈ D := (isDisturbanceOn_iff.mp hd).2 s hs
    have hbdd_D := bddBelow_inner_D hf ht x₀ (gradient (φ t) x₀) huStar
    have hinf_le : sInf ((fun d ↦ ⟪f t x₀ uStar d, gradient (φ t) x₀⟫_ℝ) '' D) ≤
        ⟪f t x₀ uStar (β (fun _ ↦ uStar) s), gradient (φ t) x₀⟫_ℝ :=
      csInf_le hbdd_D ⟨β (fun _ ↦ uStar) s, hds, rfl⟩
    have hpt : 3 * θ / 4 <
        deriv (fun r ↦ φ r x₀) t +
          ⟪f t x₀ uStar (β (fun _ ↦ uStar) s), gradient (φ t) x₀⟫_ℝ + c := by
      linarith
    have hosc := h_osc σ hσ hσT (fun _ ↦ uStar) (β (fun _ ↦ uStar)) hu hd s hs
      uStar huStar uStar huStar (β (fun _ ↦ uStar) s) hds
      (by simpa only [dist_self] using hδ_pos)
    have h1 := (abs_lt.mp hosc).1
    linarith
  rw [heq, ← intervalIntegral.integral_add hint intervalIntegrable_const]
  have hmono := intervalIntegral.integral_mono_on (by linarith [hσ.1])
    intervalIntegrable_const (hint.add intervalIntegrable_const) hge_pt
  have hconst : θ * σ / 2 = ∫ _ in t..(t + σ), θ / 2 := by
    rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]
    ring
  exact hconst.trans_le hmono

end Papers.arxiv_2503_23912
