module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhipeng Cao, Peiyang Song, Nikolaus
   Vertovec, Weiru Cui, Zhihao Yang, Mingkang Liu, Luxia Lin, Bai Xue, Alessandro Abate,
   "LLM2Cert: LLM Synthesis of Certificates with SMT/Lean Verification", arXiv:2610.30524 (v1),
   https://arxiv.org/abs/2610.30524v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30524.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Lyapunov Stability, Exponential Stability, and Region-of-Attraction Certificates

Formalizes Theorem 1 (`thm:lyapunov`, parts 1–4: Lyapunov stability, asymptotic stability, global
asymptotic stability, and local/global exponential stability) and Corollary 1 (`cor:roa`,
region-of-attraction verification) for both continuous-time and discrete-time closed-loop
dynamical systems from Cao et al. (`arXiv:2610.30524v1`, Section 2 and Appendix C.2).

## Main declarations

* `continuous_lyapunov_stable`, `discrete_lyapunov_stable`: Theorem 1(1), Lyapunov stability on
  a neighborhood $\mathcal{N}$ of the origin.
* `continuous_asymptotically_stable`, `discrete_asymptotically_stable`: Theorem 1(2), asymptotic
  stability on $\mathcal{N}$.
* `continuous_globally_asymptotically_stable`, `discrete_globally_asymptotically_stable`:
  Theorem 1(3), global asymptotic stability under radial unboundedness.
* `continuous_locally_exponentially_stable`, `continuous_globally_exponentially_stable`,
  `discrete_locally_exponentially_stable`, `discrete_locally_exponentially_stable_diff`,
  `discrete_globally_exponentially_stable`, `discrete_globally_exponentially_stable_diff`,
  `discrete_decay_iff_difference`: Theorem 1(4), local and global exponential stability in
  continuous and discrete time.
* `continuous_roa_of_sublevel`, `continuous_roa_of_lyapunov_sublevel`,
  `discrete_roa_of_sublevel`, `discrete_roa_of_lyapunov_sublevel`: Corollary 1 (`cor:roa`),
  region-of-attraction verification via compact sublevel sets $\Omega_c$.

## Source correspondence

* Theorem 1 (`thm:lyapunov`): `continuous_lyapunov_stable`, `discrete_lyapunov_stable`,
  `continuous_asymptotically_stable`, `discrete_asymptotically_stable`,
  `continuous_globally_asymptotically_stable`, `discrete_globally_asymptotically_stable`,
  `continuous_locally_exponentially_stable`, `continuous_globally_exponentially_stable`,
  `discrete_locally_exponentially_stable`, `discrete_globally_exponentially_stable`.
* Corollary 1 (`cor:roa`): `continuous_roa_of_sublevel`, `continuous_roa_of_lyapunov_sublevel`,
  `discrete_roa_of_sublevel`, `discrete_roa_of_lyapunov_sublevel`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_30524

open Filter InnerProductSpace Metric Set

open scoped Topology

section LyapunovHelpers

private lemma exists_sphere_mem {n : ℕ}
    [Nontrivial (EuclideanSpace ℝ (Fin n))] {r : ℝ} (hr : 0 < r) :
    (sphere (0 : EuclideanSpace ℝ (Fin n)) r).Nonempty := by
  obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin n))
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  refine ⟨(r / ‖v‖) • v, ?_⟩
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
    abs_of_pos (div_pos hr hv_pos), div_mul_cancel₀ r hv_pos.ne']

private lemma lieDerivative_zero_of_isLocalMin
    {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {N : Set (EuclideanSpace ℝ (Fin n))}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hN : N ∈ nhds (0 : EuclideanSpace ℝ (Fin n)))
    (hV : ContDiff ℝ 1 V)
    (hV0 : V 0 = 0)
    (hVpos : ∀ x ∈ N, x ≠ 0 → 0 < V x) :
    lieDerivative V f π 0 = 0 := by
  have hmin : IsLocalMin V (0 : EuclideanSpace ℝ (Fin n)) := by
    rw [IsLocalMin, IsMinFilter, eventually_iff_exists_mem]
    refine ⟨N, hN, fun x hx ↦ ?_⟩
    rcases eq_or_ne x 0 with rfl | hne
    · exact le_rfl
    · rw [hV0]
      exact (hVpos x hx hne).le
  have hfderiv : fderiv ℝ V 0 = 0 :=
    hmin.hasFDerivAt_eq_zero (hV.differentiable one_ne_zero 0).hasFDerivAt
  have hgrad : gradient V 0 = 0 := by
    rw [gradient, hfderiv, map_zero]
  rw [lieDerivative_apply, hgrad, inner_zero_left]

private lemma continuous_nonincreasing_of_lieDerivative_nonpos
    {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : ContDiff ℝ 1 V)
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hDV : ∀ x ∈ S, lieDerivative V f π x ≤ 0)
    {x₀ : EuclideanSpace ℝ (Fin n)} {φ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hφ : IsContinuousTrajectory f π x₀ φ)
    {a b : ℝ} (ha : 0 ≤ a) (hS : ∀ t ∈ Ico a b, φ t ∈ S) :
    ∀ t ∈ Icc a b, V (φ t) ≤ V (φ a) := by
  refine image_le_of_deriv_right_le_deriv_boundary
    (f := fun t ↦ V (φ t)) (f' := fun t ↦ lieDerivative V f π (φ t))
    (a := a) (b := b) (B := fun _ ↦ V (φ a)) (B' := fun _ ↦ (0 : ℝ))
    ?_ ?_ le_rfl continuousOn_const (fun t _ ↦ hasDerivWithinAt_const t (Ici t) (V (φ a))) ?_
  · exact hV.continuous.comp_continuousOn (hφ.continuousOn_Icc ha)
  · intro t ht
    exact (hasDerivWithinAt_comp_continuousTrajectory hV hφ (ha.trans ht.1)).mono
      (Ici_subset_Ici.2 (ha.trans ht.1))
  · intro t ht
    exact hDV (φ t) (hS t ht)

private lemma continuous_stay_in_closedBall
    {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : ContDiff ℝ 1 V)
    {r α : ℝ}
    (hSphere : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) r, α ≤ V x)
    (hDV : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r, lieDerivative V f π x ≤ 0)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀r : ‖x₀‖ < r) (hx₀α : V x₀ < α)
    {φ : ℝ → EuclideanSpace ℝ (Fin n)} (hφ : IsContinuousTrajectory f π x₀ φ) :
    ∀ t ≥ 0, ‖φ t‖ < r := by
  intro T hT
  by_contra! hrT
  set S : Set ℝ := Icc 0 T ∩ (fun t ↦ ‖φ t‖) ⁻¹' Ici r
  have hTS : T ∈ S := ⟨right_mem_Icc.2 hT, hrT⟩
  have hBdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
  have hcont_norm : ContinuousOn (fun t ↦ ‖φ t‖) (Icc 0 T) :=
    continuous_norm.comp_continuousOn (hφ.continuousOn_Icc le_rfl)
  have hClosed : IsClosed S :=
    hcont_norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  set t₁ := sInf S
  have ht₁ : t₁ ∈ S := hClosed.csInf_mem ⟨T, hTS⟩ hBdd
  have ht₁_pos : 0 < t₁ := by
    rcases eq_or_lt_of_le ht₁.1.1 with heq | hlt
    · have h0 : r ≤ ‖φ 0‖ := heq ▸ ht₁.2
      rw [hφ.initial] at h0
      exact False.elim (hx₀r.not_ge h0)
    · exact hlt
  have ht₁_le : ‖φ t₁‖ ≤ r := by
    have hcont1 : ContinuousOn (fun t ↦ ‖φ t‖) (closure (Ico 0 t₁)) := by
      rw [closure_Ico ht₁_pos.ne]
      exact hcont_norm.mono (Icc_subset_Icc_right ht₁.1.2)
    have hcl : t₁ ∈ closure (Ico 0 t₁) := by
      rw [closure_Ico ht₁_pos.ne]
      exact right_mem_Icc.2 ht₁_pos.le
    have him : ‖φ t₁‖ ∈ closure ((fun t ↦ ‖φ t‖) '' Ico 0 t₁) :=
      hcont1.image_closure ⟨t₁, hcl, rfl⟩
    refine isClosed_Iic.closure_subset_iff.2 ?_ him
    rintro _ ⟨t, ht, rfl⟩
    rw [mem_Iic]
    by_contra! hlt
    exact ht.2.not_ge (csInf_le hBdd ⟨⟨ht.1, ht.2.le.trans ht₁.1.2⟩, hlt.le⟩)
  have ht₁_sphere : φ t₁ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) r := by
    rw [mem_sphere_zero_iff_norm]
    exact le_antisymm ht₁_le ht₁.2
  have hV_dec : V (φ t₁) ≤ V (φ 0) := by
    refine continuous_nonincreasing_of_lieDerivative_nonpos hV hDV hφ le_rfl
      (fun t ht ↦ ?_) t₁ (right_mem_Icc.2 ht₁_pos.le)
    rw [mem_closedBall_zero_iff]
    by_contra! hlt
    exact ht.2.not_ge (csInf_le hBdd ⟨⟨ht.1, ht.2.le.trans ht₁.1.2⟩, hlt.le⟩)
  rw [hφ.initial] at hV_dec
  linarith [hSphere (φ t₁) ht₁_sphere]

private lemma continuous_lieDerivative_continuousOn
    {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin n))}
    (hV : ContDiff ℝ 1 V) (hf : ContinuousOn (closedLoop f π) K) :
    ContinuousOn (lieDerivative V f π) K := by
  have hgrad : Continuous (gradient V) := by
    have hfderiv : Continuous (fderiv ℝ V) := hV.continuous_fderiv one_ne_zero
    exact (toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp hfderiv
  exact (hgrad.continuousOn.inner hf).congr (fun x _ ↦ (lieDerivative_apply V f π x).symm)

private lemma continuous_tendsto_zero_of_compact_invariant
    {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K)
    (hf : ContinuousOn (closedLoop f π) K)
    (hV : ContDiff ℝ 1 V)
    (hVnonneg : ∀ x ∈ K, 0 ≤ V x)
    (hDVnonpos : ∀ x ∈ K, lieDerivative V f π x ≤ 0)
    (hDVneg : ∀ x ∈ K, x ≠ 0 → lieDerivative V f π x < 0)
    {x₀ : EuclideanSpace ℝ (Fin n)} {φ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hφ : IsContinuousTrajectory f π x₀ φ)
    (hφK : ∀ t ≥ 0, φ t ∈ K) :
    Tendsto φ atTop (nhds 0) := by
  rcases subsingleton_or_nontrivial (EuclideanSpace ℝ (Fin n)) with hsub | hnontriv
  · have hzero : φ = fun _ ↦ 0 := funext fun _ ↦ Subsingleton.elim _ 0
    rw [hzero]
    exact tendsto_const_nhds
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  simp_rw [dist_zero_right] at hnot
  obtain ⟨ε, hε, hex⟩ := hnot
  choose s hs_ge hs_norm using hex
  have hKε : IsCompact (K \ ball (0 : EuclideanSpace ℝ (Fin n)) ε) :=
    hK.diff isOpen_ball
  have hmem_Kε : ∀ k : ℕ, φ (s k) ∈ K \ ball (0 : EuclideanSpace ℝ (Fin n)) ε := by
    intro k
    refine ⟨hφK (s k) (le_trans (Nat.cast_nonneg k) (hs_ge k)), ?_⟩
    rw [mem_ball_zero_iff, not_lt]
    exact hs_norm k
  obtain ⟨xStar, hxStar, ψ, hψ, htend⟩ := hKε.tendsto_subseq hmem_Kε
  have hxStar_K : xStar ∈ K := hxStar.1
  have hxStar_ne : xStar ≠ 0 := by
    intro h0
    have hnot_ball := hxStar.2
    rw [h0, mem_ball_zero_iff, norm_zero] at hnot_ball
    exact hnot_ball hε
  have hDV_xStar : lieDerivative V f π xStar < 0 := hDVneg xStar hxStar_K hxStar_ne
  set η : ℝ := -lieDerivative V f π xStar / 2
  have hη : 0 < η := half_pos (neg_pos.2 hDV_xStar)
  have hη_eq : lieDerivative V f π xStar = -2 * η := by
    simp only [η]
    ring
  have hcont_DV : ContinuousWithinAt (lieDerivative V f π) K xStar :=
    continuous_lieDerivative_continuousOn hV hf xStar hxStar_K
  rw [Metric.continuousWithinAt_iff] at hcont_DV
  obtain ⟨ρ, hρ, hball_DV⟩ := hcont_DV η hη
  obtain ⟨yMax, _, hyMax_isMax⟩ :=
    hK.exists_isMaxOn ⟨φ 0, hφK 0 le_rfl⟩ hf.norm
  set M : ℝ := max ‖closedLoop f π yMax‖ 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hbound_f : ∀ y ∈ K, ‖closedLoop f π y‖ ≤ M :=
    fun y hy ↦ (hyMax_isMax hy).trans (le_max_left _ _)
  set τ : ℝ := ρ / (2 * M)
  have hτ : 0 < τ := div_pos hρ (mul_pos two_pos hM)
  have hstep_sub : ∀ tMin : ℝ, ∃ j : ℕ,
      tMin ≤ s (ψ j) ∧ dist (φ (s (ψ j))) xStar < ρ / 2 := by
    intro tMin
    obtain ⟨N₁, hN₁⟩ := exists_nat_ge tMin
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.1 htend) (ρ / 2) (half_pos hρ)
    set j := max N₁ N₂
    refine ⟨j, ?_, hN₂ j (le_max_right N₁ N₂)⟩
    have hj_le : (N₁ : ℝ) ≤ ψ j := by
      exact_mod_cast (le_max_left N₁ N₂).trans hψ.le_apply
    exact hN₁.trans (hj_le.trans (hs_ge (ψ j)))
  choose nextIdx hnext_ge hnext_dist using hstep_sub
  obtain ⟨m, hm0, hm_succ⟩ : ∃ m : ℕ → ℕ,
      m 0 = nextIdx 0 ∧ ∀ k : ℕ, m (k + 1) = nextIdx (s (ψ (m k)) + τ) :=
    ⟨Nat.rec (nextIdx 0) (fun _ prev ↦ nextIdx (s (ψ prev) + τ)), rfl, fun _ ↦ rfl⟩
  have hm_ge : ∀ k : ℕ, 0 ≤ s (ψ (m k)) := by
    intro k
    induction k with
    | zero =>
      rw [hm0]
      exact hnext_ge 0
    | succ k ih =>
      rw [hm_succ]
      exact (add_nonneg ih hτ.le).trans (hnext_ge _)
  have hm_step : ∀ k : ℕ, s (ψ (m k)) + τ ≤ s (ψ (m (k + 1))) := by
    intro k
    rw [hm_succ]
    exact hnext_ge (s (ψ (m k)) + τ)
  have hm_dist : ∀ k : ℕ, dist (φ (s (ψ (m k)))) xStar < ρ / 2 := by
    intro k
    cases k with
    | zero =>
      rw [hm0]
      exact hnext_dist 0
    | succ k =>
      rw [hm_succ]
      exact hnext_dist (s (ψ (m k)) + τ)
  have hV_drop : ∀ k : ℕ,
      V (φ (s (ψ (m (k + 1))))) ≤ V (φ (s (ψ (m k)))) - η * τ := by
    intro k
    set uk := s (ψ (m k))
    have huk : 0 ≤ uk := hm_ge k
    have huk_dist : dist (φ uk) xStar < ρ / 2 := hm_dist k
    have hderiv_bound : ∀ t ∈ Icc uk (uk + τ), ‖closedLoop f π (φ t)‖ ≤ M :=
      fun t ht ↦ hbound_f (φ t) (hφK t (huk.trans ht.1))
    have hhasDeriv : ∀ t ∈ Icc uk (uk + τ),
        HasDerivWithinAt φ (closedLoop f π (φ t)) (Icc uk (uk + τ)) t :=
      fun t ht ↦ (hφ.hasDerivWithinAt (huk.trans ht.1)).mono
        (fun _ hs ↦ huk.trans hs.1)
    have hDV_Icc : ∀ t ∈ Ico uk (uk + τ), lieDerivative V f π (φ t) ≤ -η := by
      intro t ht
      have hlip : ‖φ t - φ uk‖ ≤ M * ‖t - uk‖ :=
        (convex_Icc uk (uk + τ)).norm_image_sub_le_of_norm_hasDerivWithin_le
          hhasDeriv hderiv_bound (left_mem_Icc.2 (le_add_of_nonneg_right hτ.le))
          (Ico_subset_Icc_self ht)
      have hdist_t_uk : dist (φ t) (φ uk) < ρ / 2 := by
        rw [dist_eq_norm]
        have h1 : ‖t - uk‖ < τ := by
          rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 ht.1)]
          linarith [ht.2]
        have hmul : M * τ = ρ / 2 := by
          simp only [τ]
          field_simp
        have h2 : M * ‖t - uk‖ < M * τ := mul_lt_mul_of_pos_left h1 hM
        linarith [hlip, hmul, h2]
      have hdist_xStar : dist (φ t) xStar < ρ := by
        have htri := dist_triangle (φ t) (φ uk) xStar
        linarith
      have hclose := hball_DV (hφK t (huk.trans ht.1)) hdist_xStar
      rw [Real.dist_eq, abs_lt] at hclose
      linarith [hclose.2]
    have hdrop1 : V (φ (uk + τ)) ≤ V (φ uk) - η * τ := by
      have hle := image_le_of_deriv_right_le_deriv_boundary
        (f := fun t ↦ V (φ t) + η * t)
        (f' := fun t ↦ lieDerivative V f π (φ t) + η)
        (a := uk) (b := uk + τ)
        (B := fun _ ↦ V (φ uk) + η * uk) (B' := fun _ ↦ (0 : ℝ))
        ?_ ?_ le_rfl continuousOn_const
        (fun t _ ↦ hasDerivWithinAt_const t (Ici t) (V (φ uk) + η * uk))
        (fun t ht ↦ by linarith [hDV_Icc t ht])
        (right_mem_Icc.2 (le_add_of_nonneg_right hτ.le))
      · linarith
      · exact (hV.continuous.comp_continuousOn (hφ.continuousOn_Icc huk)).add
          (continuousOn_const.mul continuousOn_id)
      · intro t ht
        have h1 : HasDerivWithinAt (fun r ↦ V (φ r))
            (lieDerivative V f π (φ t)) (Ici t) t :=
          (hasDerivWithinAt_comp_continuousTrajectory hV hφ (huk.trans ht.1)).mono
            (Ici_subset_Ici.2 (huk.trans ht.1))
        have h2 : HasDerivWithinAt (fun r : ℝ ↦ η * r) η (Ici t) t := by
          simpa using (hasDerivWithinAt_id t (Ici t)).const_mul η
        exact h1.add h2
    have hdrop2 : V (φ (s (ψ (m (k + 1))))) ≤ V (φ (uk + τ)) :=
      continuous_nonincreasing_of_lieDerivative_nonpos hV hDVnonpos hφ
        (add_nonneg huk hτ.le) (fun t ht ↦ hφK t ((add_nonneg huk hτ.le).trans ht.1))
        (s (ψ (m (k + 1)))) (right_mem_Icc.2 (hm_step k))
    exact hdrop2.trans hdrop1
  have hV_iter : ∀ k : ℕ,
      V (φ (s (ψ (m k)))) ≤ V (φ (s (ψ (m 0)))) - (k : ℝ) * (η * τ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := (hV_drop k).trans (sub_le_sub_right ih (η * τ))
      push_cast
      linarith
  obtain ⟨kBig, hkBig⟩ := exists_nat_gt (V (φ (s (ψ (m 0)))) / (η * τ))
  have hητ : 0 < η * τ := mul_pos hη hτ
  have hneg_V : V (φ (s (ψ (m kBig)))) < 0 := by
    have hmul : V (φ (s (ψ (m 0)))) < (kBig : ℝ) * (η * τ) :=
      (div_lt_iff₀ hητ).1 hkBig
    linarith [hV_iter kBig]
  have hnonneg_V : 0 ≤ V (φ (s (ψ (m kBig)))) :=
    hVnonneg _ (hφK _ (hm_ge kBig))
  exact hneg_V.not_ge hnonneg_V

private lemma continuous_exp_decay_aux
    {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : ContDiff ℝ 1 V)
    {S : Set (EuclideanSpace ℝ (Fin n))} {c₃ : ℝ}
    (hdec : ∀ x ∈ S, lieDerivative V f π x ≤ -c₃ * V x)
    {x₀ : EuclideanSpace ℝ (Fin n)} {φ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hφ : IsContinuousTrajectory f π x₀ φ)
    {T : ℝ} (hT : 0 ≤ T) (hS : ∀ t ∈ Ico 0 T, φ t ∈ S) :
    V (φ T) ≤ V x₀ * Real.exp (-c₃ * T) := by
  have hle : Real.exp (c₃ * T) * V (φ T) ≤ Real.exp (c₃ * 0) * V (φ 0) := by
    refine image_le_of_deriv_right_le_deriv_boundary
      (f := fun t ↦ Real.exp (c₃ * t) * V (φ t))
      (f' := fun t ↦ Real.exp (c₃ * t) * (c₃ * V (φ t) + lieDerivative V f π (φ t)))
      (a := 0) (b := T)
      (B := fun _ ↦ Real.exp (c₃ * 0) * V (φ 0)) (B' := fun _ ↦ (0 : ℝ))
      ?_ ?_ le_rfl continuousOn_const
      (fun t _ ↦ hasDerivWithinAt_const t (Ici t) (Real.exp (c₃ * 0) * V (φ 0)))
      ?_ (right_mem_Icc.2 hT)
    · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hV.continuous.comp_continuousOn (hφ.continuousOn_Icc le_rfl))
    · intro t ht
      have hexp : HasDerivWithinAt (fun r ↦ Real.exp (c₃ * r))
          (Real.exp (c₃ * t) * c₃) (Ici t) t := by
        simpa using ((hasDerivWithinAt_id t (Ici t)).const_mul c₃).exp
      have hVφ : HasDerivWithinAt (fun r ↦ V (φ r))
          (lieDerivative V f π (φ t)) (Ici t) t :=
        (hasDerivWithinAt_comp_continuousTrajectory hV hφ ht.1).mono
          (Ici_subset_Ici.2 ht.1)
      convert hexp.mul hVφ using 1
      ring
    · intro t ht
      refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
      linarith [hdec (φ t) (hS t ht)]
  rw [mul_zero, Real.exp_zero, one_mul, hφ.initial] at hle
  calc
    V (φ T) = Real.exp (-c₃ * T) * (Real.exp (c₃ * T) * V (φ T)) := by
      rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-c₃ * T) * V x₀ :=
      mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ = V x₀ * Real.exp (-c₃ * T) := mul_comm _ _

private lemma norm_le_of_quadratic_exp
    {n : ℕ} {x₀ xt : EuclideanSpace ℝ (Fin n)} {V₀ Vt c₁ c₂ c₃ t : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hlow : c₁ * ‖xt‖ ^ 2 ≤ Vt) (hhigh : V₀ ≤ c₂ * ‖x₀‖ ^ 2)
    (hexp : Vt ≤ V₀ * Real.exp (-c₃ * t)) :
    ‖xt‖ ≤ Real.sqrt (c₂ / c₁) * ‖x₀‖ * Real.exp (-(c₃ / 2) * t) := by
  have hsq : ‖xt‖ ^ 2 ≤ (Real.sqrt (c₂ / c₁) * ‖x₀‖ * Real.exp (-(c₃ / 2) * t)) ^ 2 := by
    have hexp_sq : Real.exp (-(c₃ / 2) * t) ^ 2 = Real.exp (-c₃ * t) := by
      rw [← Real.exp_nat_mul]
      ring_nf
    have hsqrt_sq : Real.sqrt (c₂ / c₁) ^ 2 = c₂ / c₁ :=
      Real.sq_sqrt (div_pos hc₂ hc₁).le
    calc
      ‖xt‖ ^ 2 ≤ Vt / c₁ := (le_div_iff₀' hc₁).2 hlow
      _ ≤ (V₀ * Real.exp (-c₃ * t)) / c₁ :=
        div_le_div_of_nonneg_right hexp hc₁.le
      _ ≤ ((c₂ * ‖x₀‖ ^ 2) * Real.exp (-c₃ * t)) / c₁ :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hhigh (Real.exp_pos _).le) hc₁.le
      _ = (Real.sqrt (c₂ / c₁) * ‖x₀‖ * Real.exp (-(c₃ / 2) * t)) ^ 2 := by
        rw [mul_pow, mul_pow, hsqrt_sq, hexp_sq]
        ring
  have hnonneg : 0 ≤ Real.sqrt (c₂ / c₁) * ‖x₀‖ * Real.exp (-(c₃ / 2) * t) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (Real.exp_pos _).le
  exact (abs_le_of_sq_le_sq' hsq hnonneg).2

end LyapunovHelpers

section ContinuousTimeLyapunov

variable {n m : ℕ}

/-- Continuous-time Lyapunov stability (Theorem 1(1), `thm:lyapunov`):
if $V$ is $C^1$ with $V(0) = 0$, $V(x) > 0$ on $\mathcal{N} \setminus \{0\}$, and
$\mathcal{D}_\pi V(x) \le 0$ on $\mathcal{N}$, then the origin is Lyapunov stable on
$\mathcal{N}$. -/
theorem continuous_lyapunov_stable
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (N : Set (EuclideanSpace ℝ (Fin n)))
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (hN : N ∈ nhds (0 : EuclideanSpace ℝ (Fin n)))
    (hV : ContDiff ℝ 1 V)
    (hV0 : V 0 = 0)
    (hVpos : ∀ x ∈ N, x ≠ 0 → 0 < V x)
    (hDV : ∀ x ∈ N, lieDerivative V f π x ≤ 0) :
    IsContinuousLyapunovStableOn f π N := by
  rw [isContinuousLyapunovStableOn_iff]
  intro ε hε
  obtain ⟨r₁, hr₁, hclosed_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hN
  set r := min (ε / 2) r₁
  have hr : 0 < r := lt_min (half_pos hε) hr₁
  have hr_lt_ε : r < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hclosed_r : closedBall (0 : EuclideanSpace ℝ (Fin n)) r ⊆ N :=
    (closedBall_subset_closedBall (min_le_right _ _)).trans hclosed_sub
  rcases subsingleton_or_nontrivial (EuclideanSpace ℝ (Fin n)) with hsub | hnontriv
  · refine ⟨r, hr, ball_subset_closedBall.trans hclosed_r, fun x₀ _ φ _ t _ ↦ ?_⟩
    rw [Subsingleton.elim (φ t) 0, norm_zero]
    exact hε
  obtain ⟨xMin, hxMin, hxMin_isMin⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) r).exists_isMinOn
      (exists_sphere_mem hr) hV.continuous.continuousOn
  have hxMin_ne : xMin ≠ 0 := by
    intro h0
    rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hxMin
    exact hr.ne hxMin
  have hα : 0 < V xMin := hVpos xMin (hclosed_r (sphere_subset_closedBall hxMin)) hxMin_ne
  obtain ⟨δ₀, hδ₀, hball_V⟩ :=
    (Metric.continuousAt_iff.1 hV.continuous.continuousAt) (V xMin) hα
  set δ := min δ₀ r
  have hδ : 0 < δ := lt_min hδ₀ hr
  refine ⟨δ, hδ, (ball_subset_ball (min_le_right _ _)).trans
    (ball_subset_closedBall.trans hclosed_r), fun x₀ hx₀ φ hφ t ht ↦ ?_⟩
  have hx₀r : ‖x₀‖ < r := hx₀.trans_le (min_le_right _ _)
  have hx₀α : V x₀ < V xMin := by
    have hx₀_dist : dist x₀ 0 < δ₀ := by
      rw [dist_zero_right]
      exact hx₀.trans_le (min_le_left _ _)
    have hclose := hball_V hx₀_dist
    rw [Real.dist_eq, hV0, sub_zero] at hclose
    exact (abs_lt.1 hclose).2
  have hstay := continuous_stay_in_closedBall hV (fun x hx ↦ hxMin_isMin hx)
    (fun x hx ↦ hDV x (hclosed_r hx)) hx₀r hx₀α hφ t ht
  exact hstay.trans hr_lt_ε

/-- Continuous-time asymptotic stability (Theorem 1(2), `thm:lyapunov`):
if $f_\pi$ is continuous, $V$ is $C^1$ with $V(0) = 0$, $V(x) > 0$ and
$\mathcal{D}_\pi V(x) < 0$ on $\mathcal{N} \setminus \{0\}$, then the origin is asymptotically
stable on $\mathcal{N}$. -/
theorem continuous_asymptotically_stable
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (N : Set (EuclideanSpace ℝ (Fin n)))
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : Continuous (closedLoop f π))
    (hN : N ∈ nhds (0 : EuclideanSpace ℝ (Fin n)))
    (hV : ContDiff ℝ 1 V)
    (hV0 : V 0 = 0)
    (hVpos : ∀ x ∈ N, x ≠ 0 → 0 < V x)
    (hDV : ∀ x ∈ N, x ≠ 0 → lieDerivative V f π x < 0) :
    IsContinuousAsymptoticallyStableOn f π N := by
  have hDV0 : lieDerivative V f π 0 = 0 := lieDerivative_zero_of_isLocalMin hN hV hV0 hVpos
  have hDVnonpos : ∀ x ∈ N, lieDerivative V f π x ≤ 0 := by
    intro x hx
    rcases eq_or_ne x 0 with rfl | hne
    · exact hDV0.le
    · exact (hDV x hx hne).le
  have hstab := continuous_lyapunov_stable f π N V hN hV hV0 hVpos hDVnonpos
  rw [isContinuousAsymptoticallyStableOn_iff]
  refine ⟨hstab, ?_⟩
  obtain ⟨r, hr, hclosed_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hN
  obtain ⟨δ, hδ, hδ_sub, hstay⟩ := (isContinuousLyapunovStableOn_iff _ _ _).1 hstab r hr
  refine ⟨δ, hδ, hδ_sub, fun x₀ hx₀ φ hφ ↦ ?_⟩
  refine continuous_tendsto_zero_of_compact_invariant
    (K := closedBall (0 : EuclideanSpace ℝ (Fin n)) r)
    (isCompact_closedBall 0 r) hf.continuousOn hV
    (fun x hx ↦ ?_) (fun x hx ↦ hDVnonpos x (hclosed_sub hx))
    (fun x hx hne ↦ hDV x (hclosed_sub hx) hne) hφ
    (fun t ht ↦ mem_closedBall_zero_iff.2 (hstay x₀ hx₀ φ hφ t ht).le)
  rcases eq_or_ne x 0 with rfl | hne
  · rw [hV0]
  · exact (hVpos x (hclosed_sub hx) hne).le

/-- Continuous-time global asymptotic stability (Theorem 1(3), `thm:lyapunov`):
if $f_\pi$ is continuous, $V$ is $C^1$, positive definite, and radially unbounded on
$\mathbb{R}^n$, and $\mathcal{D}_\pi V(x) < 0$ for all $x \neq 0$, then the origin is globally
asymptotically stable. -/
theorem continuous_globally_asymptotically_stable
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : Continuous (closedLoop f π))
    (hV : ContDiff ℝ 1 V)
    (hV0 : V 0 = 0)
    (hVpos : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → 0 < V x)
    (hRad : IsRadiallyUnbounded V)
    (hDV : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → lieDerivative V f π x < 0) :
    IsContinuousGloballyAsymptoticallyStable f π := by
  have hDV0 : lieDerivative V f π 0 = 0 :=
    lieDerivative_zero_of_isLocalMin Filter.univ_mem hV hV0 (fun x _ hne ↦ hVpos x hne)
  have hDVnonpos : ∀ x, lieDerivative V f π x ≤ 0 := by
    intro x
    rcases eq_or_ne x 0 with rfl | hne
    · exact hDV0.le
    · exact (hDV x hne).le
  have hVnonneg : ∀ x, 0 ≤ V x := by
    intro x
    rcases eq_or_ne x 0 with rfl | hne
    · rw [hV0]
    · exact (hVpos x hne).le
  have hstab := (continuous_lyapunov_stable f π univ V Filter.univ_mem hV hV0
    (fun x _ hne ↦ hVpos x hne) (fun x _ ↦ hDVnonpos x)).isContinuousLyapunovStable
  rw [isContinuousGloballyAsymptoticallyStable_iff]
  refine ⟨hstab, fun x₀ φ hφ ↦ ?_⟩
  set c := V x₀ + 1
  have hK : IsCompact (sublevelSet V c) :=
    isCompact_sublevelSet_of_isRadiallyUnbounded hV.continuous hRad c
  have hinv : ∀ t ≥ 0, φ t ∈ sublevelSet V c := by
    intro t ht
    rw [mem_sublevelSet]
    have hle := continuous_nonincreasing_of_lieDerivative_nonpos hV (S := univ)
      (fun x _ ↦ hDVnonpos x) hφ le_rfl (fun _ _ ↦ trivial) t (right_mem_Icc.2 ht)
    rw [hφ.initial] at hle
    linarith
  exact continuous_tendsto_zero_of_compact_invariant hK hf.continuousOn hV
    (fun x _ ↦ hVnonneg x) (fun x _ ↦ hDVnonpos x) (fun x _ hne ↦ hDV x hne) hφ hinv

/-- Continuous-time local exponential stability (Theorem 1(4), `thm:lyapunov`):
if $c_1 \|x\|^2 \le V(x) \le c_2 \|x\|^2$ and $\mathcal{D}_\pi V(x) \le -c_3 V(x)$ on
$\mathcal{N}$ with $c_1, c_2, c_3 > 0$, then the origin is locally exponentially stable on
$\mathcal{N}$. -/
theorem continuous_locally_exponentially_stable
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (N : Set (EuclideanSpace ℝ (Fin n)))
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hN : N ∈ nhds (0 : EuclideanSpace ℝ (Fin n)))
    (hV : ContDiff ℝ 1 V)
    (hquad : ∀ x ∈ N, c₁ * ‖x‖ ^ 2 ≤ V x ∧ V x ≤ c₂ * ‖x‖ ^ 2)
    (hdec : ∀ x ∈ N, lieDerivative V f π x ≤ -c₃ * V x) :
    IsContinuousLocallyExponentiallyStable f π N := by
  rw [isContinuousLocallyExponentiallyStable_iff]
  obtain ⟨r, hr, hclosed_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hN
  set δ := min r (Real.sqrt (c₁ / c₂) * r)
  have hδ : 0 < δ := lt_min hr (mul_pos (Real.sqrt_pos.2 (div_pos hc₁ hc₂)) hr)
  refine ⟨Real.sqrt (c₂ / c₁), Real.sqrt_pos.2 (div_pos hc₂ hc₁), c₃ / 2, half_pos hc₃,
    δ, hδ, (ball_subset_ball (min_le_left _ _)).trans (ball_subset_closedBall.trans hclosed_sub),
    fun x₀ hx₀ φ hφ T hT ↦ ?_⟩
  have hV_nonneg : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r, 0 ≤ V x := by
    intro x hx
    exact (mul_nonneg hc₁.le (sq_nonneg ‖x‖)).trans (hquad x (hclosed_sub hx)).1
  have hDV_nonpos : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r,
      lieDerivative V f π x ≤ 0 := by
    intro x hx
    have h1 := hdec x (hclosed_sub hx)
    have h2 : 0 ≤ c₃ * V x := mul_nonneg hc₃.le (hV_nonneg x hx)
    linarith
  have hx₀_mem : x₀ ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r :=
    mem_closedBall_zero_iff.2 (hx₀.trans_le (min_le_left _ _)).le
  have hx₀_lt : V x₀ < c₁ * r ^ 2 := by
    have hlt_sqrt : ‖x₀‖ < Real.sqrt (c₁ / c₂) * r := hx₀.trans_le (min_le_right _ _)
    have hsq : ‖x₀‖ ^ 2 < (c₁ / c₂) * r ^ 2 := by
      have h1 : ‖x₀‖ ^ 2 < (Real.sqrt (c₁ / c₂) * r) ^ 2 :=
        sq_lt_sq' (by linarith [norm_nonneg x₀]) hlt_sqrt
      rwa [mul_pow, Real.sq_sqrt (div_pos hc₁ hc₂).le] at h1
    calc
      V x₀ ≤ c₂ * ‖x₀‖ ^ 2 := (hquad x₀ (hclosed_sub hx₀_mem)).2
      _ < c₂ * ((c₁ / c₂) * r ^ 2) := mul_lt_mul_of_pos_left hsq hc₂
      _ = c₁ * r ^ 2 := by
        field_simp [hc₂.ne']
  have hstay : ∀ t ≥ 0, φ t ∈ N := by
    intro t ht
    refine hclosed_sub (mem_closedBall_zero_iff.2 ?_)
    exact (continuous_stay_in_closedBall hV (fun x hx ↦ by
      have h1 := (hquad x (hclosed_sub (sphere_subset_closedBall hx))).1
      rwa [mem_sphere_zero_iff_norm.1 hx] at h1)
      hDV_nonpos (hx₀.trans_le (min_le_left _ _)) hx₀_lt hφ t ht).le
  have hexp := continuous_exp_decay_aux hV hdec hφ hT (fun t ht ↦ hstay t ht.1)
  exact norm_le_of_quadratic_exp hc₁ hc₂
    (hquad (φ T) (hstay T hT)).1 (hquad x₀ (hclosed_sub hx₀_mem)).2 hexp

/-- Continuous-time global exponential stability (Theorem 1(4), `thm:lyapunov`). -/
theorem continuous_globally_exponentially_stable
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hV : ContDiff ℝ 1 V)
    (hquad : ∀ x : EuclideanSpace ℝ (Fin n), c₁ * ‖x‖ ^ 2 ≤ V x ∧ V x ≤ c₂ * ‖x‖ ^ 2)
    (hdec : ∀ x : EuclideanSpace ℝ (Fin n), lieDerivative V f π x ≤ -c₃ * V x) :
    IsContinuousGloballyExponentiallyStable f π := by
  rw [isContinuousGloballyExponentiallyStable_iff]
  refine ⟨Real.sqrt (c₂ / c₁), Real.sqrt_pos.2 (div_pos hc₂ hc₁), c₃ / 2, half_pos hc₃,
    fun x₀ φ hφ T hT ↦ ?_⟩
  have hexp := continuous_exp_decay_aux hV (S := univ) (fun x _ ↦ hdec x) hφ hT (fun _ _ ↦ trivial)
  exact norm_le_of_quadratic_exp hc₁ hc₂ (hquad (φ T)).1 (hquad x₀).2 hexp

/-- Continuous-time region-of-attraction certificate (Corollary 1, `cor:roa`):
if the origin is an equilibrium, $V$ is $C^1$ with $V(0) = 0$, $V(x) > 0$ and
$\mathcal{D}_\pi V(x) < 0$ on $\Omega_c \setminus \{0\}$, and $\Omega_c$ is compact with
$\mathcal{X}_I \subseteq \Omega_c$, then $\mathcal{X}_I \subseteq \mathcal{R}_A(0)$. -/
theorem continuous_roa_of_sublevel
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (X_I : Set (EuclideanSpace ℝ (Fin n)))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ)
    (hf0 : IsContinuousEquilibrium f π 0)
    (hf : Continuous (closedLoop f π))
    (hV : ContDiff ℝ 1 V)
    (hc : 0 < c)
    (hV0 : V 0 = 0)
    (hVpos : ∀ x ∈ sublevelSet V c, x ≠ 0 → 0 < V x)
    (hDV : ∀ x ∈ sublevelSet V c, x ≠ 0 → lieDerivative V f π x < 0)
    (hK : IsCompact (sublevelSet V c))
    (hXI : X_I ⊆ sublevelSet V c) :
    InContinuousROA f π X_I := by
  rw [inContinuousROA_iff]
  have hDV0 : lieDerivative V f π 0 = 0 := by
    rw [lieDerivative_apply, (isContinuousEquilibrium_iff f π 0).1 hf0, inner_zero_right]
  have hDVnonpos : ∀ x ∈ sublevelSet V c, lieDerivative V f π x ≤ 0 := by
    intro x hx
    rcases eq_or_ne x 0 with rfl | hne
    · exact hDV0.le
    · exact (hDV x hx hne).le
  have hVnonneg : ∀ x ∈ sublevelSet V c, 0 ≤ V x := by
    intro x hx
    rcases eq_or_ne x 0 with rfl | hne
    · rw [hV0]
    · exact (hVpos x hx hne).le
  have hinv : ∀ x₀ ∈ sublevelSet V c, ∀ φ, IsContinuousTrajectory f π x₀ φ →
      ∀ t ≥ 0, φ t ∈ sublevelSet V c := by
    intro x₀ hx₀ φ hφ T hT
    rw [mem_sublevelSet] at hx₀ ⊢
    by_contra! hneg
    set S : Set ℝ := {t ∈ Icc 0 T | V (φ t) ≤ c}
    have h0S : (0 : ℝ) ∈ S := ⟨left_mem_Icc.2 hT, by rwa [hφ.initial]⟩
    have hBdd : BddAbove S := ⟨T, fun _ ht ↦ ht.1.2⟩
    have hcontV : ContinuousOn (fun t ↦ V (φ t)) (Icc 0 T) :=
      hV.continuous.comp_continuousOn (hφ.continuousOn_Icc le_rfl)
    have hClosed : IsClosed S :=
      hcontV.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    set tStar := sSup S
    have htStar : tStar ∈ S := hClosed.csSup_mem ⟨0, h0S⟩ hBdd
    have htStar_lt : tStar < T := by
      rcases eq_or_lt_of_le htStar.1.2 with heq | hlt
      · exact False.elim (hneg.not_ge (heq ▸ htStar.2))
      · exact hlt
    have hVtStar : V (φ tStar) = c := by
      by_contra! hne
      have hlt_c : V (φ tStar) < c := lt_of_le_of_ne htStar.2 hne
      have hcont_at := hcontV tStar htStar.1
      rw [Metric.continuousWithinAt_iff] at hcont_at
      obtain ⟨δ, hδ, hball⟩ := hcont_at ((c - V (φ tStar)) / 2) (half_pos (sub_pos.2 hlt_c))
      set t1 := tStar + min (δ / 2) ((T - tStar) / 2)
      have ht1_gt : tStar < t1 :=
        lt_add_of_pos_right tStar (lt_min (half_pos hδ) (half_pos (sub_pos.2 htStar_lt)))
      have ht1_le : t1 ≤ T := by
        have h1 : min (δ / 2) ((T - tStar) / 2) ≤ (T - tStar) / 2 := min_le_right _ _
        linarith
      have hclose := hball ⟨htStar.1.1.trans ht1_gt.le, ht1_le⟩ (by
        rw [Real.dist_eq, abs_of_pos (sub_pos.2 ht1_gt)]
        have h1 : t1 - tStar ≤ δ / 2 := by simp [t1]
        linarith)
      rw [Real.dist_eq] at hclose
      have ht1_mem : t1 ∈ S :=
        ⟨⟨htStar.1.1.trans ht1_gt.le, ht1_le⟩, by linarith [(abs_lt.1 hclose).2]⟩
      exact ht1_gt.not_ge (le_csSup hBdd ht1_mem)
    have hne0 : φ tStar ≠ 0 := by
      intro h0
      rw [h0, hV0] at hVtStar
      exact hc.ne hVtStar
    have hderiv_neg : lieDerivative V f π (φ tStar) < 0 :=
      hDV (φ tStar) (by rw [mem_sublevelSet]; exact htStar.2) hne0
    have hderivWithin : HasDerivWithinAt (fun t ↦ -V (φ t))
        (-lieDerivative V f π (φ tStar)) (Ici tStar) tStar :=
      ((hasDerivWithinAt_comp_continuousTrajectory hV hφ htStar.1.1).mono
        (Ici_subset_Ici.2 htStar.1.1)).neg
    have htend := hasDerivWithinAt_iff_tendsto.1 hderivWithin
    rw [Metric.tendsto_nhdsWithin_nhds] at htend
    set g' := -lieDerivative V f π (φ tStar)
    have hg' : 0 < g' := neg_pos.2 hderiv_neg
    have hg'_eq : g' = -lieDerivative V f π (φ tStar) := rfl
    obtain ⟨δ, hδ, hball⟩ := htend (g' / 2) (half_pos hg')
    set t1 := tStar + min (δ / 2) ((T - tStar) / 2)
    have ht1_gt : tStar < t1 :=
      lt_add_of_pos_right tStar (lt_min (half_pos hδ) (half_pos (sub_pos.2 htStar_lt)))
    have ht1_le : t1 ≤ T := by
      have h1 : min (δ / 2) ((T - tStar) / 2) ≤ (T - tStar) / 2 := min_le_right _ _
      linarith
    have hsa : 0 < t1 - tStar := sub_pos.2 ht1_gt
    have hdist := hball ht1_gt.le (by
      rw [Real.dist_eq, abs_of_pos hsa]
      have h1 : t1 - tStar ≤ δ / 2 := by simp [t1]
      linarith)
    simp only [dist_zero_right, norm_mul, norm_inv, Real.norm_eq_abs, abs_abs, smul_eq_mul]
      at hdist
    rw [abs_of_pos hsa, inv_mul_lt_iff₀ hsa] at hdist
    have hlt_neg := (abs_lt.1 hdist).1
    have ht1_V_le : V (φ t1) ≤ c := by
      nlinarith
    exact ht1_gt.not_ge (le_csSup hBdd ⟨⟨htStar.1.1.trans ht1_gt.le, ht1_le⟩, ht1_V_le⟩)
  intro x₀ hx₀ φ hφ
  exact continuous_tendsto_zero_of_compact_invariant hK hf.continuousOn hV
    hVnonneg hDVnonpos hDV hφ (hinv x₀ (hXI hx₀) φ hφ)

/-- Continuous-time asymptotic stability and region-of-attraction certificate on a neighborhood
$\mathcal{N}$ containing $\Omega_c$ (Corollary 1, `cor:roa`). -/
theorem continuous_roa_of_lyapunov_sublevel
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (N X_I : Set (EuclideanSpace ℝ (Fin n)))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ)
    (hf0 : IsContinuousEquilibrium f π 0)
    (hf : Continuous (closedLoop f π))
    (hN : N ∈ nhds (0 : EuclideanSpace ℝ (Fin n)))
    (hV : ContDiff ℝ 1 V)
    (hc : 0 < c)
    (hV0 : V 0 = 0)
    (hVpos : ∀ x ∈ N, x ≠ 0 → 0 < V x)
    (hDV : ∀ x ∈ N, x ≠ 0 → lieDerivative V f π x < 0)
    (hK : IsCompact (sublevelSet V c))
    (hXI : X_I ⊆ sublevelSet V c)
    (hSub : sublevelSet V c ⊆ N) :
    IsContinuousAsymptoticallyStableOn f π N ∧ InContinuousROA f π X_I :=
  ⟨continuous_asymptotically_stable f π N V hf hN hV hV0 hVpos hDV,
    continuous_roa_of_sublevel f π X_I V c hf0 hf hV hc hV0
      (fun x hx ↦ hVpos x (hSub hx)) (fun x hx ↦ hDV x (hSub hx)) hK hXI⟩

end ContinuousTimeLyapunov

section DiscreteTimeLyapunov

variable {n m : ℕ}

private lemma discrete_tendsto_zero_of_compact_invariant
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K)
    (hF : ContinuousOn (closedLoop F π) K)
    (hV : Continuous V)
    (hDVnonpos : ∀ x ∈ K, discreteDifference V F π x ≤ 0)
    (hDVneg : ∀ x ∈ K, x ≠ 0 → discreteDifference V F π x < 0)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hxK : ∀ k : ℕ, discreteTrajectory F π x₀ k ∈ K) :
    Tendsto (discreteTrajectory F π x₀) atTop (nhds 0) := by
  rcases subsingleton_or_nontrivial (EuclideanSpace ℝ (Fin n)) with hsub | hnontriv
  · have hzero : discreteTrajectory F π x₀ = fun _ ↦ 0 :=
      funext fun _ ↦ Subsingleton.elim _ 0
    rw [hzero]
    exact tendsto_const_nhds
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  simp_rw [dist_zero_right] at hnot
  obtain ⟨ε, hε, hex⟩ := hnot
  choose nextGe hnextGe_le hnextGe_norm using hex
  obtain ⟨φ, hφ0, hφ_succ⟩ : ∃ φ : ℕ → ℕ,
      φ 0 = nextGe 0 ∧ ∀ k : ℕ, φ (k + 1) = nextGe (φ k + 1) :=
    ⟨Nat.rec (nextGe 0) (fun _ prev ↦ nextGe (prev + 1)), rfl, fun _ ↦ rfl⟩
  have hφ_strict : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    rw [hφ_succ]
    exact Nat.lt_of_succ_le (hnextGe_le (φ k + 1))
  have hKε : IsCompact (K \ ball (0 : EuclideanSpace ℝ (Fin n)) ε) :=
    hK.diff isOpen_ball
  have hmem_Kε : ∀ k : ℕ,
      discreteTrajectory F π x₀ (φ k) ∈ K \ ball (0 : EuclideanSpace ℝ (Fin n)) ε := by
    intro k
    refine ⟨hxK (φ k), ?_⟩
    rw [mem_ball_zero_iff, not_lt]
    cases k with
    | zero =>
      rw [hφ0]
      exact hnextGe_norm 0
    | succ k =>
      rw [hφ_succ]
      exact hnextGe_norm (φ k + 1)
  obtain ⟨xStar, hxStar, ψ, hψ_strict, htend⟩ := hKε.tendsto_subseq hmem_Kε
  set u := φ ∘ ψ
  have hu_strict : StrictMono u := hφ_strict.comp hψ_strict
  have hxStar_K : xStar ∈ K := hxStar.1
  have hxStar_ne : xStar ≠ 0 := by
    intro h0
    have hnot_ball := hxStar.2
    rw [h0, mem_ball_zero_iff, norm_zero] at hnot_ball
    exact hnot_ball hε
  have hDV_lt : discreteDifference V F π xStar < 0 := hDVneg xStar hxStar_K hxStar_ne
  rw [discreteDifference_apply, sub_lt_zero] at hDV_lt
  have hanti : Antitone (fun k : ℕ ↦ V (discreteTrajectory F π x₀ k)) := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    have hdiff := hDVnonpos (discreteTrajectory F π x₀ k) (hxK k)
    rw [← discreteDifference_trajectory_succ] at hdiff
    linarith
  have hstep_le : ∀ k : ℕ,
      V (discreteTrajectory F π x₀ (u (k + 1))) ≤
        V (discreteTrajectory F π x₀ (u k + 1)) := by
    intro k
    exact hanti (hu_strict (Nat.lt_succ_self k))
  have htend_lhs :
      Tendsto (fun k ↦ V (discreteTrajectory F π x₀ (u (k + 1)))) atTop (nhds (V xStar)) :=
    (tendsto_add_atTop_iff_nat 1).2 (hV.continuousAt.tendsto.comp htend)
  have htend_next :
      Tendsto (fun k ↦ discreteTrajectory F π x₀ (u k + 1)) atTop
        (nhds (closedLoop F π xStar)) := by
    simp_rw [discreteTrajectory_succ]
    exact (hF xStar hxStar_K).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend
        (Eventually.of_forall fun k ↦ hxK (u k)))
  have htend_rhs :
      Tendsto (fun k ↦ V (discreteTrajectory F π x₀ (u k + 1))) atTop
        (nhds (V (closedLoop F π xStar))) :=
    hV.continuousAt.tendsto.comp htend_next
  have hle_lim : V xStar ≤ V (closedLoop F π xStar) :=
    le_of_tendsto_of_tendsto htend_lhs htend_rhs (Eventually.of_forall hstep_le)
  exact hDV_lt.not_ge hle_lim

/-- Discrete-time Lyapunov stability (Theorem 1(1), `thm:lyapunov`):
if $F_\pi$ is continuous at $0$ with $F_\pi(0) = 0$, $V$ is continuous with $V(0) = 0$,
$V(x) > 0$ on $\mathcal{N} \setminus \{0\}$, and $\mathcal{D}_\pi V(x) \le 0$ on
$\mathcal{N}$, then the origin is Lyapunov stable on $\mathcal{N}$. -/
theorem discrete_lyapunov_stable
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (N : Set (EuclideanSpace ℝ (Fin n)))
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (hN : N ∈ nhds (0 : EuclideanSpace ℝ (Fin n)))
    (hF : ContinuousAt (closedLoop F π) 0)
    (hF0 : IsDiscreteEquilibrium F π 0)
    (hV : Continuous V)
    (hV0 : V 0 = 0)
    (hVpos : ∀ x ∈ N, x ≠ 0 → 0 < V x)
    (hDV : ∀ x ∈ N, discreteDifference V F π x ≤ 0) :
    IsDiscreteLyapunovStableOn F π N := by
  rw [isDiscreteLyapunovStableOn_iff]
  intro ε hε
  obtain ⟨r₁, hr₁, hclosed_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hN
  set r := min (ε / 2) r₁
  have hr : 0 < r := lt_min (half_pos hε) hr₁
  have hr_lt_ε : r < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hclosed_r : closedBall (0 : EuclideanSpace ℝ (Fin n)) r ⊆ N :=
    (closedBall_subset_closedBall (min_le_right _ _)).trans hclosed_sub
  rcases subsingleton_or_nontrivial (EuclideanSpace ℝ (Fin n)) with hsub | hnontriv
  · refine ⟨r, hr, ball_subset_closedBall.trans hclosed_r, fun x₀ _ k ↦ ?_⟩
    rw [Subsingleton.elim (discreteTrajectory F π x₀ k) 0, norm_zero]
    exact hε
  obtain ⟨r₂, hr₂, hball_F⟩ := (Metric.continuousAt_iff.1 hF) r hr
  set r' := min (r / 2) r₂
  have hr' : 0 < r' := lt_min (half_pos hr) hr₂
  have hr'_lt_r : r' < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  set A : Set (EuclideanSpace ℝ (Fin n)) := closedBall 0 r \ ball 0 r'
  have hA_compact : IsCompact A := (isCompact_closedBall 0 r).diff isOpen_ball
  have hA_ne : A.Nonempty := by
    obtain ⟨w, hw⟩ := exists_sphere_mem (n := n) hr
    refine ⟨w, sphere_subset_closedBall hw, ?_⟩
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hw]
    exact hr'_lt_r.not_gt
  obtain ⟨xMin, hxMin, hxMin_isMin⟩ :=
    hA_compact.exists_isMinOn hA_ne hV.continuousOn
  have hxMin_ne : xMin ≠ 0 := by
    intro h0
    have hnot := hxMin.2
    rw [h0, mem_ball_zero_iff, norm_zero] at hnot
    exact hnot hr'
  have hα : 0 < V xMin := hVpos xMin (hclosed_r hxMin.1) hxMin_ne
  obtain ⟨δ₀, hδ₀, hball_V⟩ :=
    (Metric.continuousAt_iff.1 hV.continuousAt) (V xMin) hα
  set δ := min δ₀ r'
  have hδ : 0 < δ := lt_min hδ₀ hr'
  refine ⟨δ, hδ, (ball_subset_ball ((min_le_right _ _).trans hr'_lt_r.le)).trans
    (ball_subset_closedBall.trans hclosed_r), fun x₀ hx₀ k ↦ ?_⟩
  have hrec : ∀ m : ℕ,
      ‖discreteTrajectory F π x₀ m‖ < r' ∧ V (discreteTrajectory F π x₀ m) < V xMin := by
    intro m
    induction m with
    | zero =>
      rw [discreteTrajectory_zero]
      refine ⟨hx₀.trans_le (min_le_right _ _), ?_⟩
      have hx₀_dist : dist x₀ 0 < δ₀ := by
        rw [dist_zero_right]
        exact hx₀.trans_le (min_le_left _ _)
      have hclose := hball_V hx₀_dist
      rw [Real.dist_eq, hV0, sub_zero] at hclose
      exact (abs_lt.1 hclose).2
    | succ m ih =>
      rw [discreteTrajectory_succ]
      set xm := discreteTrajectory F π x₀ m
      have hF_lt : ‖closedLoop F π xm‖ < r := by
        have hxm_dist : dist xm 0 < r₂ := by
          rw [dist_zero_right]
          exact ih.1.trans_le (min_le_right _ _)
        have hclose := hball_F hxm_dist
        rwa [(isDiscreteEquilibrium_iff F π 0).1 hF0, dist_zero_right] at hclose
      have hV_le : V (closedLoop F π xm) ≤ V xm := by
        have hxm_N : xm ∈ N := hclosed_r (mem_closedBall_zero_iff.2 (ih.1.trans hr'_lt_r).le)
        have hdiff := hDV xm hxm_N
        rw [discreteDifference_apply] at hdiff
        linarith
      have hV_lt : V (closedLoop F π xm) < V xMin := hV_le.trans_lt ih.2
      refine ⟨?_, hV_lt⟩
      by_contra! hge
      have hmemA : closedLoop F π xm ∈ A :=
        ⟨mem_closedBall_zero_iff.2 hF_lt.le, by rwa [mem_ball_zero_iff, not_lt]⟩
      exact hV_lt.not_ge (hxMin_isMin hmemA)
  exact (hrec k).1.trans (hr'_lt_r.trans hr_lt_ε)

/-- Discrete-time asymptotic stability (Theorem 1(2), `thm:lyapunov`):
if $F_\pi$ is continuous with $F_\pi(0) = 0$, $V$ is continuous with $V(0) = 0$,
$V(x) > 0$ and $\mathcal{D}_\pi V(x) < 0$ on $\mathcal{N} \setminus \{0\}$, then the origin
is asymptotically stable on $\mathcal{N}$. -/
theorem discrete_asymptotically_stable
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (N : Set (EuclideanSpace ℝ (Fin n)))
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (hN : N ∈ nhds (0 : EuclideanSpace ℝ (Fin n)))
    (hF : Continuous (closedLoop F π))
    (hF0 : IsDiscreteEquilibrium F π 0)
    (hV : Continuous V)
    (hV0 : V 0 = 0)
    (hVpos : ∀ x ∈ N, x ≠ 0 → 0 < V x)
    (hDV : ∀ x ∈ N, x ≠ 0 → discreteDifference V F π x < 0) :
    IsDiscreteAsymptoticallyStableOn F π N := by
  have hDV0 : discreteDifference V F π 0 = 0 := by
    rw [discreteDifference_apply, (isDiscreteEquilibrium_iff F π 0).1 hF0, sub_self]
  have hDVnonpos : ∀ x ∈ N, discreteDifference V F π x ≤ 0 := by
    intro x hx
    rcases eq_or_ne x 0 with rfl | hne
    · exact hDV0.le
    · exact (hDV x hx hne).le
  have hstab := discrete_lyapunov_stable F π N V hN hF.continuousAt hF0 hV hV0 hVpos hDVnonpos
  rw [isDiscreteAsymptoticallyStableOn_iff]
  refine ⟨hstab, ?_⟩
  obtain ⟨r, hr, hclosed_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hN
  obtain ⟨δ, hδ, hδ_sub, hstay⟩ := (isDiscreteLyapunovStableOn_iff _ _ _).1 hstab r hr
  refine ⟨δ, hδ, hδ_sub, fun x₀ hx₀ ↦ ?_⟩
  exact discrete_tendsto_zero_of_compact_invariant
    (K := closedBall (0 : EuclideanSpace ℝ (Fin n)) r)
    (isCompact_closedBall 0 r) hF.continuousOn hV
    (fun x hx ↦ hDVnonpos x (hclosed_sub hx))
    (fun x hx hne ↦ hDV x (hclosed_sub hx) hne)
    (fun k ↦ mem_closedBall_zero_iff.2 (hstay x₀ hx₀ k).le)

/-- Discrete-time global asymptotic stability (Theorem 1(3), `thm:lyapunov`):
if $F_\pi$ is continuous with $F_\pi(0) = 0$, $V$ is continuous, positive definite, and radially
unbounded on $\mathbb{R}^n$, and $\mathcal{D}_\pi V(x) < 0$ for all $x \neq 0$, then the origin
is globally asymptotically stable. -/
theorem discrete_globally_asymptotically_stable
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (hF : Continuous (closedLoop F π))
    (hF0 : IsDiscreteEquilibrium F π 0)
    (hV : Continuous V)
    (hV0 : V 0 = 0)
    (hVpos : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → 0 < V x)
    (hRad : IsRadiallyUnbounded V)
    (hDV : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → discreteDifference V F π x < 0) :
    IsDiscreteGloballyAsymptoticallyStable F π := by
  have hDV0 : discreteDifference V F π 0 = 0 := by
    rw [discreteDifference_apply, (isDiscreteEquilibrium_iff F π 0).1 hF0, sub_self]
  have hDVnonpos : ∀ x, discreteDifference V F π x ≤ 0 := by
    intro x
    rcases eq_or_ne x 0 with rfl | hne
    · exact hDV0.le
    · exact (hDV x hne).le
  have hstab := (discrete_lyapunov_stable F π univ V Filter.univ_mem hF.continuousAt hF0 hV hV0
    (fun x _ hne ↦ hVpos x hne) (fun x _ ↦ hDVnonpos x)).isDiscreteLyapunovStable
  rw [isDiscreteGloballyAsymptoticallyStable_iff]
  refine ⟨hstab, fun x₀ ↦ ?_⟩
  set c := V x₀ + 1
  have hK : IsCompact (sublevelSet V c) :=
    isCompact_sublevelSet_of_isRadiallyUnbounded hV hRad c
  have hinv : ∀ k : ℕ, discreteTrajectory F π x₀ k ∈ sublevelSet V c := by
    intro k
    rw [mem_sublevelSet]
    induction k with
    | zero =>
      rw [discreteTrajectory_zero]
      linarith
    | succ k ih =>
      have hdiff := hDVnonpos (discreteTrajectory F π x₀ k)
      rw [← discreteDifference_trajectory_succ] at hdiff
      linarith
  exact discrete_tendsto_zero_of_compact_invariant hK hF.continuousOn hV
    (fun x _ ↦ hDVnonpos x) (fun x _ hne ↦ hDV x hne) hinv

/-- Equivalence between multiplicative decay $V(F_\pi(x)) \le \rho V(x)$ ($\rho \in (0, 1)$)
and difference decay $\mathcal{D}_\pi V(x) \le -c_3 V(x)$ ($c_3 = 1 - \rho \in (0, 1)$)
in Theorem 1(4). -/
lemma discrete_decay_iff_difference
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    V (closedLoop F π x) ≤ ρ * V x ↔
      discreteDifference V F π x ≤ -(1 - ρ) * V x := by
  rw [discreteDifference_apply]
  constructor <;> intro h <;> linarith

private lemma discrete_norm_le_of_iter_decay
    {x₀ xk : EuclideanSpace ℝ (Fin n)} {V₀ Vk c₁ c₂ ρ : ℝ} {k : ℕ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hρ0 : 0 < ρ)
    (hlow : c₁ * ‖xk‖ ^ 2 ≤ Vk) (hhigh : V₀ ≤ c₂ * ‖x₀‖ ^ 2)
    (hiter : Vk ≤ ρ ^ k * V₀) :
    ‖xk‖ ≤ Real.sqrt (c₂ / c₁) * ‖x₀‖ * Real.sqrt ρ ^ k := by
  have hsq : ‖xk‖ ^ 2 ≤ (Real.sqrt (c₂ / c₁) * ‖x₀‖ * Real.sqrt ρ ^ k) ^ 2 := by
    have hρ_sq : (Real.sqrt ρ ^ k) ^ 2 = ρ ^ k := by
      rw [← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt hρ0.le]
    have hsqrt_sq : Real.sqrt (c₂ / c₁) ^ 2 = c₂ / c₁ :=
      Real.sq_sqrt (div_pos hc₂ hc₁).le
    calc
      ‖xk‖ ^ 2 ≤ Vk / c₁ := (le_div_iff₀' hc₁).2 hlow
      _ ≤ (ρ ^ k * V₀) / c₁ := div_le_div_of_nonneg_right hiter hc₁.le
      _ ≤ (ρ ^ k * (c₂ * ‖x₀‖ ^ 2)) / c₁ :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hhigh (pow_nonneg hρ0.le k)) hc₁.le
      _ = (Real.sqrt (c₂ / c₁) * ‖x₀‖ * Real.sqrt ρ ^ k) ^ 2 := by
        rw [mul_pow, mul_pow, hsqrt_sq, hρ_sq]
        ring
  have hnonneg : 0 ≤ Real.sqrt (c₂ / c₁) * ‖x₀‖ * Real.sqrt ρ ^ k :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      (pow_nonneg (Real.sqrt_nonneg _) k)
  exact (abs_le_of_sq_le_sq' hsq hnonneg).2

/-- Discrete-time local exponential stability (Theorem 1(4), `thm:lyapunov`):
if $c_1 \|x\|^2 \le V(x) \le c_2 \|x\|^2$ and $V(F_\pi(x)) \le \rho V(x)$ on $\mathcal{N}$
with $c_1, c_2 > 0$ and $\rho \in (0, 1)$, then the origin is locally exponentially stable on
$\mathcal{N}$. -/
theorem discrete_locally_exponentially_stable
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (N : Set (EuclideanSpace ℝ (Fin n)))
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    {c₁ c₂ ρ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hN : N ∈ nhds (0 : EuclideanSpace ℝ (Fin n)))
    (hF : ContinuousAt (closedLoop F π) 0)
    (hF0 : IsDiscreteEquilibrium F π 0)
    (hquad : ∀ x ∈ N, c₁ * ‖x‖ ^ 2 ≤ V x ∧ V x ≤ c₂ * ‖x‖ ^ 2)
    (hdec : ∀ x ∈ N, V (closedLoop F π x) ≤ ρ * V x) :
    IsDiscreteLocallyExponentiallyStable F π N := by
  rw [isDiscreteLocallyExponentiallyStable_iff]
  obtain ⟨r, hr, hclosed_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hN
  obtain ⟨r₂, hr₂, hball_F⟩ := (Metric.continuousAt_iff.1 hF) r hr
  set r' := min r r₂
  have hr' : 0 < r' := lt_min hr hr₂
  set δ := min r' (Real.sqrt (c₁ / c₂) * r')
  have hδ : 0 < δ := lt_min hr' (mul_pos (Real.sqrt_pos.2 (div_pos hc₁ hc₂)) hr')
  have hsqrt_lt : Real.sqrt ρ < 1 := (Real.sqrt_lt' zero_lt_one).2 (by simpa using hρ.2)
  refine ⟨Real.sqrt (c₂ / c₁), Real.sqrt_pos.2 (div_pos hc₂ hc₁), Real.sqrt ρ,
    ⟨Real.sqrt_pos.2 hρ.1, hsqrt_lt⟩,
    δ, hδ, (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))).trans
      (ball_subset_closedBall.trans hclosed_sub),
    fun x₀ hx₀ k ↦ ?_⟩
  have hx₀_N : x₀ ∈ N := by
    have hx₀_r : ‖x₀‖ ≤ r := (hx₀.trans_le (min_le_left _ _)).le.trans (min_le_left _ _)
    exact hclosed_sub (mem_closedBall_zero_iff.2 hx₀_r)
  have hx₀_lt : V x₀ < c₁ * r' ^ 2 := by
    have hlt_sqrt : ‖x₀‖ < Real.sqrt (c₁ / c₂) * r' := hx₀.trans_le (min_le_right _ _)
    have hsq : ‖x₀‖ ^ 2 < (c₁ / c₂) * r' ^ 2 := by
      have h1 : ‖x₀‖ ^ 2 < (Real.sqrt (c₁ / c₂) * r') ^ 2 :=
        sq_lt_sq' (by linarith [norm_nonneg x₀]) hlt_sqrt
      rwa [mul_pow, Real.sq_sqrt (div_pos hc₁ hc₂).le] at h1
    calc
      V x₀ ≤ c₂ * ‖x₀‖ ^ 2 := (hquad x₀ hx₀_N).2
      _ < c₂ * ((c₁ / c₂) * r' ^ 2) := mul_lt_mul_of_pos_left hsq hc₂
      _ = c₁ * r' ^ 2 := by
        field_simp [hc₂.ne']
  have hrec : ∀ m : ℕ,
      ‖discreteTrajectory F π x₀ m‖ < r' ∧
        V (discreteTrajectory F π x₀ m) ≤ ρ ^ m * V x₀ := by
    intro m
    induction m with
    | zero =>
      rw [discreteTrajectory_zero, pow_zero, one_mul]
      exact ⟨hx₀.trans_le (min_le_left _ _), le_rfl⟩
    | succ m ih =>
      rw [discreteTrajectory_succ]
      set xm := discreteTrajectory F π x₀ m
      have hxm_r : ‖xm‖ < r := ih.1.trans_le (min_le_left _ _)
      have hxm_N : xm ∈ N := hclosed_sub (mem_closedBall_zero_iff.2 hxm_r.le)
      have hxm_r2 : ‖xm‖ < r₂ := ih.1.trans_le (min_le_right _ _)
      have hF_r : ‖closedLoop F π xm‖ < r := by
        have hxm_dist : dist xm 0 < r₂ := by
          rw [dist_zero_right]
          exact hxm_r2
        have hclose := hball_F hxm_dist
        rwa [(isDiscreteEquilibrium_iff F π 0).1 hF0, dist_zero_right] at hclose
      have hF_N : closedLoop F π xm ∈ N :=
        hclosed_sub (mem_closedBall_zero_iff.2 hF_r.le)
      have hV_step : V (closedLoop F π xm) ≤ ρ ^ (m + 1) * V x₀ := by
        calc
          V (closedLoop F π xm) ≤ ρ * V xm := hdec xm hxm_N
          _ ≤ ρ * (ρ ^ m * V x₀) := mul_le_mul_of_nonneg_left ih.2 hρ.1.le
          _ = ρ ^ (m + 1) * V x₀ := by
            rw [pow_succ']
            ring
      refine ⟨?_, hV_step⟩
      have hV_nonneg : 0 ≤ V x₀ := (mul_nonneg hc₁.le (sq_nonneg ‖x₀‖)).trans (hquad x₀ hx₀_N).1
      have hρ_pow_le : ρ ^ (m + 1) ≤ 1 := pow_le_one₀ hρ.1.le hρ.2.le
      have hV_lt : V (closedLoop F π xm) < c₁ * r' ^ 2 := by
        calc
          V (closedLoop F π xm) ≤ ρ ^ (m + 1) * V x₀ := hV_step
          _ ≤ 1 * V x₀ := mul_le_mul_of_nonneg_right hρ_pow_le hV_nonneg
          _ = V x₀ := one_mul _
          _ < c₁ * r' ^ 2 := hx₀_lt
      by_contra! hge
      have hsq_le : c₁ * r' ^ 2 ≤ V (closedLoop F π xm) := by
        calc
          c₁ * r' ^ 2 ≤ c₁ * ‖closedLoop F π xm‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hge) hc₁.le
          _ ≤ V (closedLoop F π xm) := (hquad _ hF_N).1
      exact hV_lt.not_ge hsq_le
  have hk_N : discreteTrajectory F π x₀ k ∈ N :=
    hclosed_sub (mem_closedBall_zero_iff.2 ((hrec k).1.trans_le (min_le_left _ _)).le)
  exact discrete_norm_le_of_iter_decay hc₁ hc₂ hρ.1
    (hquad _ hk_N).1 (hquad x₀ hx₀_N).2 (hrec k).2

/-- Discrete-time local exponential stability in difference form
$\mathcal{D}_\pi V(x) \le -c_3 V(x)$ for $c_3 \in (0, 1)$ (Theorem 1(4), `thm:lyapunov`). -/
theorem discrete_locally_exponentially_stable_diff
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (N : Set (EuclideanSpace ℝ (Fin n)))
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : c₃ ∈ Ioo (0 : ℝ) 1)
    (hN : N ∈ nhds (0 : EuclideanSpace ℝ (Fin n)))
    (hF : ContinuousAt (closedLoop F π) 0)
    (hF0 : IsDiscreteEquilibrium F π 0)
    (hquad : ∀ x ∈ N, c₁ * ‖x‖ ^ 2 ≤ V x ∧ V x ≤ c₂ * ‖x‖ ^ 2)
    (hdec : ∀ x ∈ N, discreteDifference V F π x ≤ -c₃ * V x) :
    IsDiscreteLocallyExponentiallyStable F π N := by
  refine discrete_locally_exponentially_stable F π N V hc₁ hc₂
    ⟨sub_pos.2 hc₃.2, sub_lt_self 1 hc₃.1⟩ hN hF hF0 hquad (fun x hx ↦ ?_)
  rw [discrete_decay_iff_difference]
  simpa using hdec x hx

/-- Discrete-time global exponential stability (Theorem 1(4), `thm:lyapunov`). -/
theorem discrete_globally_exponentially_stable
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    {c₁ c₂ ρ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hquad : ∀ x : EuclideanSpace ℝ (Fin n), c₁ * ‖x‖ ^ 2 ≤ V x ∧ V x ≤ c₂ * ‖x‖ ^ 2)
    (hdec : ∀ x : EuclideanSpace ℝ (Fin n), V (closedLoop F π x) ≤ ρ * V x) :
    IsDiscreteGloballyExponentiallyStable F π := by
  rw [isDiscreteGloballyExponentiallyStable_iff]
  have hsqrt_lt : Real.sqrt ρ < 1 := (Real.sqrt_lt' zero_lt_one).2 (by simpa using hρ.2)
  refine ⟨Real.sqrt (c₂ / c₁), Real.sqrt_pos.2 (div_pos hc₂ hc₁), Real.sqrt ρ,
    ⟨Real.sqrt_pos.2 hρ.1, hsqrt_lt⟩, fun x₀ k ↦ ?_⟩
  have hiter : V (discreteTrajectory F π x₀ k) ≤ ρ ^ k * V x₀ := by
    induction k with
    | zero => rw [discreteTrajectory_zero, pow_zero, one_mul]
    | succ k ih =>
      rw [discreteTrajectory_succ]
      calc
        V (closedLoop F π (discreteTrajectory F π x₀ k))
          ≤ ρ * V (discreteTrajectory F π x₀ k) := hdec _
        _ ≤ ρ * (ρ ^ k * V x₀) := mul_le_mul_of_nonneg_left ih hρ.1.le
        _ = ρ ^ (k + 1) * V x₀ := by
          rw [pow_succ']
          ring
  exact discrete_norm_le_of_iter_decay hc₁ hc₂ hρ.1
    (hquad _).1 (hquad x₀).2 hiter

/-- Discrete-time global exponential stability in difference form
$\mathcal{D}_\pi V(x) \le -c_3 V(x)$ for $c_3 \in (0, 1)$ (Theorem 1(4), `thm:lyapunov`). -/
theorem discrete_globally_exponentially_stable_diff
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : c₃ ∈ Ioo (0 : ℝ) 1)
    (hquad : ∀ x : EuclideanSpace ℝ (Fin n), c₁ * ‖x‖ ^ 2 ≤ V x ∧ V x ≤ c₂ * ‖x‖ ^ 2)
    (hdec : ∀ x : EuclideanSpace ℝ (Fin n), discreteDifference V F π x ≤ -c₃ * V x) :
    IsDiscreteGloballyExponentiallyStable F π := by
  refine discrete_globally_exponentially_stable F π V hc₁ hc₂
    ⟨sub_pos.2 hc₃.2, sub_lt_self 1 hc₃.1⟩ hquad (fun x ↦ ?_)
  rw [discrete_decay_iff_difference]
  simpa using hdec x

/-- Discrete-time region-of-attraction certificate (Corollary 1, `cor:roa`):
if the origin is an equilibrium, $F_\pi$ and $V$ are continuous,
$\mathcal{D}_\pi V(x) < 0$ on $\Omega_c \setminus \{0\}$, and $\Omega_c$ is compact with
$\mathcal{X}_I \subseteq \Omega_c$, then $\mathcal{X}_I \subseteq \mathcal{R}_A(0)$. -/
theorem discrete_roa_of_sublevel
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (X_I : Set (EuclideanSpace ℝ (Fin n)))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ)
    (hF0 : IsDiscreteEquilibrium F π 0)
    (hF : Continuous (closedLoop F π))
    (hV : Continuous V)
    (hDV : ∀ x ∈ sublevelSet V c, x ≠ 0 → discreteDifference V F π x < 0)
    (hK : IsCompact (sublevelSet V c))
    (hXI : X_I ⊆ sublevelSet V c) :
    InDiscreteROA F π X_I := by
  rw [inDiscreteROA_iff]
  have hDV0 : discreteDifference V F π 0 = 0 := by
    rw [discreteDifference_apply, (isDiscreteEquilibrium_iff F π 0).1 hF0, sub_self]
  have hDVnonpos : ∀ x ∈ sublevelSet V c, discreteDifference V F π x ≤ 0 := by
    intro x hx
    rcases eq_or_ne x 0 with rfl | hne
    · exact hDV0.le
    · exact (hDV x hx hne).le
  have hinv : ∀ x₀ ∈ sublevelSet V c, ∀ k : ℕ,
      discreteTrajectory F π x₀ k ∈ sublevelSet V c := by
    intro x₀ hx₀ k
    rw [mem_sublevelSet] at hx₀ ⊢
    induction k with
    | zero =>
      rw [discreteTrajectory_zero]
      exact hx₀
    | succ k ih =>
      have hdiff := hDVnonpos (discreteTrajectory F π x₀ k) (by rw [mem_sublevelSet]; exact ih)
      rw [← discreteDifference_trajectory_succ] at hdiff
      linarith
  intro x₀ hx₀
  exact discrete_tendsto_zero_of_compact_invariant hK hF.continuousOn hV
    hDVnonpos hDV (hinv x₀ (hXI hx₀))

/-- Discrete-time asymptotic stability and region-of-attraction certificate on a neighborhood
$\mathcal{N}$ containing $\Omega_c$ (Corollary 1, `cor:roa`). -/
theorem discrete_roa_of_lyapunov_sublevel
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (N X_I : Set (EuclideanSpace ℝ (Fin n)))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ)
    (hF0 : IsDiscreteEquilibrium F π 0)
    (hF : Continuous (closedLoop F π))
    (hN : N ∈ nhds (0 : EuclideanSpace ℝ (Fin n)))
    (hV : Continuous V)
    (hV0 : V 0 = 0)
    (hVpos : ∀ x ∈ N, x ≠ 0 → 0 < V x)
    (hDV : ∀ x ∈ N, x ≠ 0 → discreteDifference V F π x < 0)
    (hK : IsCompact (sublevelSet V c))
    (hXI : X_I ⊆ sublevelSet V c)
    (hSub : sublevelSet V c ⊆ N) :
    IsDiscreteAsymptoticallyStableOn F π N ∧ InDiscreteROA F π X_I :=
  ⟨discrete_asymptotically_stable F π N V hN hF hF0 hV hV0 hVpos hDV,
    discrete_roa_of_sublevel F π X_I V c hF0 hF hV
      (fun x hx ↦ hDV x (hSub hx)) hK hXI⟩

end DiscreteTimeLyapunov

end Papers.arxiv_2610_30524
