module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shingyu Leung, "A Quaternion--BCH Framework for the Local Accuracy of SIDER Interpolation",
arXiv:2606.12833 (2026-06-11), https://arxiv.org/abs/2606.12833. Original paper copyright (c) 2026
Shingyu Leung, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2606_12833.OrderRaising
public import Papers.arxiv_2606_12833.Sider2Base
public import Papers.arxiv_2606_12833.SiderLogExpansion

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# All-Order Local Consistency of SIDER-$n$ on $S^2$

Formalizes Section 7 of Shingyu Leung, *A Quaternion--BCH Framework for the Local Accuracy of
SIDER Interpolation* (`arXiv:2606.12833`), under standard Lean axioms:
- Inductive assembly of the unified local filtered divided-error representation
  $E_i^{[n]}(\theta; h) = h^{n+1} \Pi_n(\xi) C_n(\theta, \xi, h)$ on arbitrary bounded intervals
  via smooth transition-function patching (`exists_isLocalDividedError_siderLocalError_on_Icc`).
- **Theorem (`thm:q_all_order`, `sider_all_order_consistency` &
  `sider_all_order_consistency_stencil`)**: for every fixed $n \ge 2$ and smooth spherical curve
  $\gamma : \mathbb{R} \to S^2$, SIDER-$n$ has local order $n + 1$, i.e.,
  $d_{S^2}(\gamma(\theta h), P_i^{[n]}(\theta; h)) \le C |h|^{n+1}$
  uniformly for $i \le \theta \le i + n$ and $|h| < h_0$.
- **Section 7 Corollary (`sider_hierarchy_corollary`)**: explicit $O(|h|^3)$, $O(|h|^4)$,
  $O(|h|^5)$, and $O(|h|^{n+1})$ bounds for SIDER-2, SIDER-3, SIDER-4, and SIDER-$n$.
- **Intended-domain non-vacuity witness (`sider_nonvacuity_small_circle`)**: explicit verification
  of all hypotheses on a smooth non-geodesic small circle $\gamma(t) =
  (\frac{\sqrt{3}}{2}\cos t, \frac{\sqrt{3}}{2}\sin t, \frac{1}{2}) \in S^2$.
-/

@[expose] public section

open Filter Topology
open scoped ContDiff Nat Quaternion

namespace Papers.arxiv_2606_12833

section AllOrderConsistency

private lemma nodalVal_ne_zero_of_not_mem_range {k : ℕ} {u : ℝ}
    (hu : ∀ m ∈ Finset.range (k + 1), u ≠ (m : ℝ)) : nodalVal k u ≠ 0 := by
  rw [nodalVal_def, Finset.prod_ne_zero_iff]
  intro m hm
  exact sub_ne_zero.mpr (hu m hm)

/-- Uniqueness of local filtered divided-error quotients: if `C₁` and `C₂` are both `C^∞` at
`(s₀, ξ₀, 0)` and both factorize `E` as `(h ^ (k + 1) * nodalVal k ξ) • C_i (s, ξ, h)` near
`(s₀, ξ₀, 0)`, then `C₁ =ᶠ[𝓝 (s₀, ξ₀, 0)] C₂`, and hence `IsLocalDividedError k E C₂ s₀ ξ₀`
follows from `IsLocalDividedError k E C₁ s₀ ξ₀`. -/
private lemma isLocalDividedError_congr_quot {k : ℕ} {E C₁ C₂ : ℝ × ℝ × ℝ → ℍ} {s₀ ξ₀ : ℝ}
    (h₁ : IsLocalDividedError k E C₁ s₀ ξ₀)
    (hC₂_cd : ContDiffAt ℝ ∞ C₂ (s₀, ξ₀, 0))
    (hE₂ : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (s₀, ξ₀, 0),
      E p = (p.2.2 ^ (k + 1) * nodalVal k p.2.1) • C₂ p) :
    IsLocalDividedError k E C₂ s₀ ξ₀ := by
  obtain ⟨hC₁_cd, hE₁, hD₁⟩ := h₁
  have hcont_ball : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (s₀, ξ₀, 0),
      ContinuousAt C₁ p ∧ ContinuousAt C₂ p := by
    have h0_le : ((0 : ℕ) : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
    obtain ⟨U₁, hU₁, hC₁_on⟩ := (hC₁_cd.of_le h0_le).contDiffOn le_rfl (by simp)
    obtain ⟨U₂, hU₂, hC₂_on⟩ := (hC₂_cd.of_le h0_le).contDiffOn le_rfl (by simp)
    obtain ⟨V₁, hV₁U, hV₁o, hV₁m⟩ := mem_nhds_iff.mp hU₁
    obtain ⟨V₂, hV₂U, hV₂o, hV₂m⟩ := mem_nhds_iff.mp hU₂
    filter_upwards [hV₁o.mem_nhds hV₁m, hV₂o.mem_nhds hV₂m] with p hp₁ hp₂
    exact ⟨(hC₁_on.mono hV₁U).continuousOn.continuousAt (hV₁o.mem_nhds hp₁),
      (hC₂_on.mono hV₂U).continuousOn.continuousAt (hV₂o.mem_nhds hp₂)⟩
  obtain ⟨r, hr, hball⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem hcont_ball (Filter.inter_mem hE₁ hE₂))
  have heq_on_ball : ∀ p ∈ Metric.ball (s₀, ξ₀, 0) r, C₁ p = C₂ p := by
    intro p hp
    have hp_dist : dist p (s₀, ξ₀, 0) < r := Metric.mem_ball.mp hp
    let S : Finset ℝ := (Finset.range (k + 1)).image (fun m : ℕ ↦ (m : ℝ))
    have hseq_u : ∀ n : ℕ, ∃ u : ℝ, u ∈ Set.Ioo (p.2.1 - 1 / ((n + 1 : ℕ) : ℝ))
        (p.2.1 + 1 / ((n + 1 : ℕ) : ℝ)) \ (S : Set ℝ) := by
      intro n
      have hpos : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
      have hinf : (Set.Ioo (p.2.1 - 1 / ((n + 1 : ℕ) : ℝ))
          (p.2.1 + 1 / ((n + 1 : ℕ) : ℝ)) \ (S : Set ℝ)).Infinite :=
        (Set.Ioo_infinite (by linarith)).sdiff S.finite_toSet
      exact hinf.nonempty
    choose u hu_mem using hseq_u
    let hseq : ℕ → ℝ := fun n ↦ if p.2.2 = 0 then 1 / ((n + 1 : ℕ) : ℝ) else p.2.2
    have hh_ne : ∀ n : ℕ, hseq n ≠ 0 := by
      intro n; dsimp only [hseq]; split_ifs with h0
      · positivity
      · exact h0
    have hu_tend : Tendsto u atTop (𝓝 p.2.1) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hu_i := (hu_mem n).1
      rw [Real.dist_eq, abs_lt]
      have h1 : 1 / ((n + 1 : ℕ) : ℝ) < ε := by
        rw [div_lt_comm₀ (by positivity) hε]
        have hn_cast : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        push_cast; linarith
      exact ⟨by linarith [hu_i.1], by linarith [hu_i.2]⟩
    have hh_tend : Tendsto hseq atTop (𝓝 p.2.2) := by
      by_cases h0 : p.2.2 = 0
      · rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
        refine ⟨N, fun n hn ↦ ?_⟩
        simp only [hseq, h0, ↓reduceIte, dist_zero_right, Real.norm_eq_abs]
        have hpos : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
        rw [abs_of_pos hpos, div_lt_comm₀ (by positivity) hε]
        have hn_cast : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        push_cast; linarith
      · have hev : hseq =ᶠ[atTop] fun _ ↦ p.2.2 := by
          filter_upwards with n; simp [hseq, h0]
        exact tendsto_const_nhds.congr' hev.symm
    have hpt_tend : Tendsto (fun n : ℕ ↦ (p.1, u n, hseq n)) atTop (𝓝 p) := by
      rw [nhds_prod_eq, nhds_prod_eq]
      exact tendsto_const_nhds.prodMk (hu_tend.prodMk hh_tend)
    have hev_eq : ∀ᶠ n : ℕ in atTop, C₁ (p.1, u n, hseq n) = C₂ (p.1, u n, hseq n) := by
      filter_upwards [hpt_tend.eventually (Metric.ball_mem_nhds p (sub_pos.mpr hp_dist))] with n hn
      have hn_ball : (p.1, u n, hseq n) ∈ Metric.ball (s₀, ξ₀, 0) r := by
        rw [Metric.mem_ball]
        linarith [dist_triangle (p.1, u n, hseq n) p (s₀, ξ₀, 0)]
      obtain ⟨_, hE1n, hE2n⟩ := hball hn_ball
      have hfac : hseq n ^ (k + 1) * nodalVal k (u n) ≠ 0 := by
        refine mul_ne_zero (pow_ne_zero _ (hh_ne n))
          (nodalVal_ne_zero_of_not_mem_range fun m hm heq ↦ ?_)
        exact (hu_mem n).2 (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨m, hm, heq.symm⟩))
      have hsmul : (hseq n ^ (k + 1) * nodalVal k (u n)) • C₁ (p.1, u n, hseq n) =
          (hseq n ^ (k + 1) * nodalVal k (u n)) • C₂ (p.1, u n, hseq n) := by
        rw [← hE1n, ← hE2n]
      have hsc := congrArg (fun v : ℍ ↦ (hseq n ^ (k + 1) * nodalVal k (u n))⁻¹ • v) hsmul
      rw [smul_smul, inv_mul_cancel₀ hfac, one_smul,
        smul_smul, inv_mul_cancel₀ hfac, one_smul] at hsc
      exact hsc
    obtain ⟨⟨hC1p, hC2p⟩, _⟩ := hball hp
    exact tendsto_nhds_unique ((hC1p.tendsto.comp hpt_tend).congr' hev_eq)
      (hC2p.tendsto.comp hpt_tend)
  have hev_C : C₁ =ᶠ[𝓝 (s₀, ξ₀, 0)] C₂ := by
    filter_upwards [Metric.ball_mem_nhds (s₀, ξ₀, (0 : ℝ)) hr] with p hp
    exact heq_on_ball p hp
  refine ⟨hC₂_cd, hE₂, fun m ↦ ?_⟩
  obtain ⟨δ, hδ, hprod⟩ := Metric.mem_nhds_iff.mp hev_C
  filter_upwards [hD₁ m, Metric.ball_mem_nhds (s₀, ξ₀) (half_pos hδ)] with q hDq hq
  have hq_dist : dist q (s₀, ξ₀) < δ / 2 := Metric.mem_ball.mp hq
  simp only [Prod.dist_eq] at hq_dist
  have hev_u : (fun u : ℝ ↦ iteratedDeriv m (fun h : ℝ ↦ C₂ (q.1, u, h)) 0) =ᶠ[𝓝 q.2]
      fun u : ℝ ↦ iteratedDeriv m (fun h : ℝ ↦ C₁ (q.1, u, h)) 0 := by
    filter_upwards [Metric.ball_mem_nhds q.2 (half_pos hδ)] with u hu
    have hu_dist : dist u q.2 < δ / 2 := Metric.mem_ball.mp hu
    have hev_h : (fun h : ℝ ↦ C₂ (q.1, u, h)) =ᶠ[𝓝 (0 : ℝ)] fun h : ℝ ↦ C₁ (q.1, u, h) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh
      have hp_mem : (q.1, u, h) ∈ Metric.ball (s₀, ξ₀, 0) δ := by
        simp only [Metric.mem_ball, Prod.dist_eq] at hh ⊢
        rcases max_lt_iff.mp hq_dist with ⟨hq1, hq2⟩
        exact max_lt (by linarith) (max_lt ((dist_triangle u q.2 ξ₀).trans_lt (by linarith)) hh)
      exact (hprod hp_mem).symm
    exact hev_h.iteratedDeriv_eq m
  rw [hev_u.iteratedDeriv_eq (m + 1), hDq]

/-- Patch finitely many neighborhood-valid local filtered divided-error quotients into a single
unified quotient valid across a compact interval `[a, b]`. -/
private lemma exists_isLocalDividedError_on_Icc_of_nhds {k : ℕ} {E : ℝ × ℝ × ℝ → ℍ} {s₀ a b : ℝ}
    (hnhds : ∀ ξ₀ ∈ Set.Icc a b,
      ∃ (C_loc : ℝ × ℝ × ℝ → ℍ) (r : ℝ), 0 < r ∧
        ∀ ξ ∈ Metric.ball ξ₀ r, IsLocalDividedError k E C_loc s₀ ξ) :
    ∃ C : ℝ × ℝ × ℝ → ℍ, ∀ ξ ∈ Set.Icc a b, IsLocalDividedError k E C s₀ ξ := by
  by_cases hab : a ≤ b
  · have hpt : ∀ ξ₀ ∈ Set.Icc a b, ∃ (C_loc : ℝ × ℝ × ℝ → ℍ) (r : ℝ), 0 < r ∧
        (∀ ξ ∈ Metric.ball ξ₀ r, IsLocalDividedError k E C_loc s₀ ξ) ∧
        ∀ p ∈ Metric.ball (s₀, ξ₀, (0 : ℝ)) r,
          E p = (p.2.2 ^ (k + 1) * nodalVal k p.2.1) • C_loc p := by
      intro ξ₀ hξ₀
      obtain ⟨C_loc, r₁, hr₁, hdiv⟩ := hnhds ξ₀ hξ₀
      obtain ⟨_, hE_ev, _⟩ := hdiv ξ₀ (Metric.mem_ball_self hr₁)
      obtain ⟨r₂, hr₂, hball⟩ := Metric.mem_nhds_iff.mp hE_ev
      let r := min r₁ r₂
      have hr : 0 < r := lt_min hr₁ hr₂
      refine ⟨C_loc, r, hr, fun ξ hξ ↦ hdiv ξ (Metric.ball_subset_ball (min_le_left _ _) hξ),
        fun p hp ↦ hball (Metric.ball_subset_ball (min_le_right _ _) hp)⟩
    choose C_loc r hr_pos hr_div hr_fac using hpt
    obtain ⟨t, ht_cov⟩ := isCompact_Icc.elim_finite_subcover
      (fun p : Set.Icc a b ↦ Metric.ball (p : ℝ) (r p.1 p.2 / 2))
      (fun _ ↦ Metric.isOpen_ball) (fun ξ hξ ↦
        Set.mem_iUnion.mpr ⟨⟨ξ, hξ⟩, Metric.mem_ball_self (half_pos (hr_pos ξ hξ))⟩)
    let ψ : Set.Icc a b → ℝ → ℝ := fun j u ↦
      Real.smoothTransition (2 - 4 * ((u - j.1) / r j.1 j.2) ^ 2)
    let W : ℝ → ℝ := fun u ↦ ∑ j ∈ t, ψ j u
    have hψ_cd : ∀ j : Set.Icc a b, ContDiff ℝ ∞ (ψ j) := by
      intro j
      have hst : ContDiff ℝ ∞ Real.smoothTransition :=
        Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
      have hpoly : ContDiff ℝ ∞ (fun u : ℝ ↦ 2 - 4 * ((u - j.1) / r j.1 j.2) ^ 2) :=
        contDiff_const.sub
          (contDiff_const.mul (((contDiff_id.sub contDiff_const).div_const _).pow 2))
      exact hst.comp hpoly
    have hW_cd : ContDiff ℝ ∞ W :=
      ContDiff.sum fun j _ ↦ hψ_cd j
    have hψ_one : ∀ (j : Set.Icc a b) (u : ℝ), u ∈ Metric.ball j.1 (r j.1 j.2 / 2) → ψ j u = 1 := by
      intro j u hu
      apply Real.smoothTransition.one_of_one_le
      rw [Metric.mem_ball, Real.dist_eq] at hu
      have hrj : 0 < r j.1 j.2 := hr_pos j.1 j.2
      have hdiv_lt : |u - j.1| / r j.1 j.2 < 1 / 2 := by
        rw [div_lt_div_iff₀ hrj zero_lt_two]; linarith
      have hsq : ((u - j.1) / r j.1 j.2) ^ 2 ≤ 1 / 4 := by
        have h1 : |(u - j.1) / r j.1 j.2| ≤ 1 / 2 := by
          rw [abs_div, abs_of_pos hrj]; exact hdiv_lt.le
        nlinarith [abs_nonneg ((u - j.1) / r j.1 j.2), sq_abs ((u - j.1) / r j.1 j.2)]
      linarith
    have hψ_zero : ∀ (j : Set.Icc a b) (u : ℝ), r j.1 j.2 * (3 / 4) ≤ |u - j.1| → ψ j u = 0 := by
      intro j u hu
      apply Real.smoothTransition.zero_of_nonpos
      have hrj : 0 < r j.1 j.2 := hr_pos j.1 j.2
      have hdiv_ge : 3 / 4 ≤ |u - j.1| / r j.1 j.2 := by
        rw [le_div_iff₀ hrj]; linarith
      have hsq : 1 / 2 ≤ ((u - j.1) / r j.1 j.2) ^ 2 := by
        have h1 : 3 / 4 ≤ |(u - j.1) / r j.1 j.2| := by
          rw [abs_div, abs_of_pos hrj]; exact hdiv_ge
        nlinarith [sq_abs ((u - j.1) / r j.1 j.2)]
      linarith
    let U : Set ℝ := ⋃ j ∈ t, Metric.ball j.1 (r j.1 j.2 / 2)
    have hU_open : IsOpen U := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
    have hW_pos : ∀ u ∈ U, 0 < W u := by
      intro u hu
      obtain ⟨j₀, hj₀, hu₀⟩ := Set.mem_iUnion₂.mp hu
      have h1 : ψ j₀ u = 1 := hψ_one j₀ u hu₀
      have hle : ψ j₀ u ≤ ∑ j ∈ t, ψ j u :=
        Finset.single_le_sum (f := fun j : Set.Icc a b ↦ ψ j u)
          (fun j _ ↦ Real.smoothTransition.nonneg _) hj₀
      dsimp only [W]; linarith
    let C : ℝ × ℝ × ℝ → ℍ := fun p ↦ ∑ j ∈ t, (ψ j p.2.1 / W p.2.1) • C_loc j.1 j.2 p
    refine ⟨C, fun ξ hξ ↦ ?_⟩
    have hξ_U : ξ ∈ U := ht_cov hξ
    obtain ⟨j₀, hj₀_t, hξ_j₀⟩ := Set.mem_iUnion₂.mp hξ_U
    have hW_ne : W ξ ≠ 0 := (hW_pos ξ hξ_U).ne'
    have hC_cd : ContDiffAt ℝ ∞ C (s₀, ξ, 0) := by
      refine ContDiffAt.sum fun j _ ↦ ?_
      by_cases hnear : |ξ - j.1| < r j.1 j.2
      · have hξ_ball_j : ξ ∈ Metric.ball j.1 (r j.1 j.2) := by
          simpa [Metric.mem_ball, Real.dist_eq] using hnear
        have hCj_cd : ContDiffAt ℝ ∞ (C_loc j.1 j.2) (s₀, ξ, 0) :=
          (hr_div j.1 j.2 ξ hξ_ball_j).1
        have hcoeff_cd : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ ψ j p.2.1 / W p.2.1) (s₀, ξ, 0) :=
          ((hψ_cd j).contDiffAt.div hW_cd.contDiffAt hW_ne).comp (s₀, ξ, 0)
            (contDiff_fst.comp contDiff_snd).contDiffAt
        exact hcoeff_cd.smul hCj_cd
      · push Not at hnear
        have hev_zero :
            (fun p : ℝ × ℝ × ℝ ↦ (ψ j p.2.1 / W p.2.1) • C_loc j.1 j.2 p) =ᶠ[𝓝 (s₀, ξ, 0)]
              fun _ ↦ (0 : ℍ) := by
          have hrj : 0 < r j.1 j.2 := hr_pos j.1 j.2
          have hball_u : Metric.ball ξ (r j.1 j.2 / 4) ∈ 𝓝 ξ :=
            Metric.ball_mem_nhds ξ (by positivity)
          have hpre : (fun p : ℝ × ℝ × ℝ ↦ p.2.1) ⁻¹' Metric.ball ξ (r j.1 j.2 / 4) ∈
              𝓝 (s₀, ξ, 0) :=
            (continuous_fst.comp continuous_snd).continuousAt.preimage_mem_nhds hball_u
          filter_upwards [hpre] with p hp
          rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hp
          have hge : r j.1 j.2 * (3 / 4) ≤ |p.2.1 - j.1| := by
            have htri : |ξ - j.1| ≤ |ξ - p.2.1| + |p.2.1 - j.1| := by
              simpa [sub_eq_add_neg, add_assoc] using abs_add_le (ξ - p.2.1) (p.2.1 - j.1)
            rw [abs_sub_comm] at hp
            linarith
          simp [hψ_zero j p.2.1 hge]
        exact contDiffAt_const.congr_of_eventuallyEq hev_zero
    have ht_ne : t.Nonempty := ⟨j₀, hj₀_t⟩
    let r_min := t.inf' ht_ne fun j ↦ r j.1 j.2
    have hr_min : 0 < r_min := (Finset.lt_inf'_iff ht_ne).mpr fun j _ ↦ hr_pos j.1 j.2
    have hE_fac : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (s₀, ξ, 0),
        E p = (p.2.2 ^ (k + 1) * nodalVal k p.2.1) • C p := by
      have hU_nhds : (fun p : ℝ × ℝ × ℝ ↦ p.2.1) ⁻¹' U ∈ 𝓝 (s₀, ξ, 0) :=
        (continuous_fst.comp continuous_snd).continuousAt.preimage_mem_nhds (hU_open.mem_nhds hξ_U)
      filter_upwards [hU_nhds, Metric.ball_mem_nhds (s₀, ξ, (0 : ℝ)) hr_min] with p hpU hp_ball
      have hW_p : W p.2.1 ≠ 0 := (hW_pos p.2.1 hpU).ne'
      have hsum_one : ∑ j ∈ t, ψ j p.2.1 / W p.2.1 = 1 := by
        rw [← Finset.sum_div, div_self hW_p]
      dsimp only [C]
      rw [Finset.smul_sum]
      have hterm : ∀ j ∈ t,
          (p.2.2 ^ (k + 1) * nodalVal k p.2.1) • ((ψ j p.2.1 / W p.2.1) • C_loc j.1 j.2 p) =
            (ψ j p.2.1 / W p.2.1) • E p := by
        intro j hj_t
        by_cases hmem_j : |p.2.1 - j.1| < r j.1 j.2
        · have hp_ball_j : p ∈ Metric.ball (s₀, j.1, 0) (r j.1 j.2) := by
            simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] at hp_ball ⊢
            rcases max_lt_iff.mp hp_ball with ⟨hp_b1, hp_b2⟩
            rcases max_lt_iff.mp hp_b2 with ⟨_, hp_b22⟩
            have hr_le : r_min ≤ r j.1 j.2 := Finset.inf'_le (f := fun i ↦ r i.1 i.2) hj_t
            exact max_lt (lt_of_lt_of_le hp_b1 hr_le)
              (max_lt hmem_j (lt_of_lt_of_le hp_b22 hr_le))
          rw [smul_comm, ← hr_fac j.1 j.2 p hp_ball_j]
        · push Not at hmem_j
          have hge : r j.1 j.2 * (3 / 4) ≤ |p.2.1 - j.1| := by linarith [hr_pos j.1 j.2]
          simp [hψ_zero j p.2.1 hge]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, hsum_one, one_smul]
    exact isLocalDividedError_congr_quot
      (hr_div j₀.1 j₀.2 ξ (Metric.ball_subset_ball (half_le_self (hr_pos j₀.1 j₀.2).le) hξ_j₀))
      hC_cd hE_fac
  · refine ⟨fun _ ↦ 0, fun ξ hξ ↦ absurd (hξ.1.trans hξ.2) hab⟩

/-- **Inductive filtered divided-error representation on bounded intervals**: for every level
$n \ge 2$, smooth spherical curve $\gamma : \mathbb{R} \to S^2$, base point $s_0 \in \mathbb{R}$,
and compact interval $[a, b]$, there exists a single quotient $C_n : \mathbb{R} \times \mathbb{R}
\times \mathbb{R} \to \mathbb{H}$ such that `IsLocalDividedError n` holds across all
$\xi \in [a, b]$. -/
theorem exists_isLocalDividedError_siderLocalError_on_Icc {γ : ℝ → UnitSphereTwo}
    (hγ : ContDiff ℝ ∞ (curveQuat γ)) {n : ℕ} (hn : 2 ≤ n) (s₀ a b : ℝ) :
    ∃ C_n : ℝ × ℝ × ℝ → ℍ,
      ∀ ξ ∈ Set.Icc a b,
        IsLocalDividedError n
          (fun p : ℝ × ℝ × ℝ ↦ siderLocalError γ n p.1 p.2.1 p.2.2) C_n s₀ ξ := by
  induction n, hn using Nat.le_induction generalizing a b with
  | base =>
    obtain ⟨C₂, hC₂_div, _⟩ := exists_isLocalDividedError_siderLocalError_two hγ s₀
    exact ⟨C₂, fun ξ _ ↦ hC₂_div ξ⟩
  | succ m hm ih =>
    obtain ⟨C_m, hCm_Icc⟩ := ih (a - 2) (b + 1)
    refine exists_isLocalDividedError_on_Icc_of_nhds fun ξ₀ hξ₀ ↦ ?_
    obtain ⟨C_loc, hCloc_div0⟩ := exists_isLocalDividedError_sider_succ (by omega : 3 ≤ m + 1)
      (fun ξ hξ ↦ by
        rw [Nat.add_sub_cancel]
        exact hCm_Icc ξ ⟨by linarith [hξ₀.1, hξ.1], by linarith [hξ₀.2, hξ.2]⟩)
      (eventually_siderLocalError_succ_eq_bchSlerp hγ (by omega : 3 ≤ m + 1) s₀ ξ₀)
    obtain ⟨hCloc_cd, hCloc_ev, hCloc_der⟩ := hCloc_div0
    have h0_le : ((0 : ℕ) : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
    obtain ⟨U₀, hU₀_nhds, hCloc_c0⟩ := (hCloc_cd.of_le h0_le).contDiffOn le_rfl (by simp)
    obtain ⟨r₁, hr₁, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU₀_nhds hCloc_ev)
    let nonroots := (Finset.range (m + 2)).filter (fun d : ℕ ↦ (d : ℝ) ≠ ξ₀)
    let r_root : ℝ := if hne : nonroots.Nonempty
      then nonroots.inf' hne (fun d : ℕ ↦ |(d : ℝ) - ξ₀|) else 1
    have hr_root : 0 < r_root := by
      dsimp only [r_root]; split_ifs with hne
      · rw [Finset.lt_inf'_iff]; intro d hd
        exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hd).2)
      · exact zero_lt_one
    let r := min (min r₁ r_root) 1
    have hr : 0 < r := lt_min (lt_min hr₁ hr_root) zero_lt_one
    refine ⟨C_loc, r, hr, fun ξ hξ ↦ ?_⟩
    rcases eq_or_ne ξ ξ₀ with rfl | hξ_ne
    · exact ⟨hCloc_cd, hCloc_ev, hCloc_der⟩
    · have hξ_dist : |ξ - ξ₀| < r := by simpa [Metric.mem_ball, Real.dist_eq] using hξ
      have hnod_ne : nodalVal (m + 1) ξ ≠ 0 := by
        refine nodalVal_ne_zero_of_not_mem_range fun d hd heq ↦ ?_
        have hd_mem : d ∈ nonroots := Finset.mem_filter.mpr ⟨hd, fun h ↦ hξ_ne (heq.trans h)⟩
        have hle : r_root ≤ |(d : ℝ) - ξ₀| := by
          dsimp only [r_root]; split_ifs with hne
          · exact Finset.inf'_le _ hd_mem
          · exact absurd ⟨d, hd_mem⟩ hne
        have hr_le : r ≤ r_root := (min_le_left _ _).trans (min_le_right _ _)
        rw [← heq] at hle
        linarith
      obtain ⟨C_ξ, hCξ_div⟩ := exists_isLocalDividedError_sider_succ (by omega : 3 ≤ m + 1)
        (fun u hu ↦ by
          rw [Nat.add_sub_cancel]
          have hu_abs := abs_lt.mp hξ_dist
          have hr_le1 : r ≤ 1 := min_le_right _ _
          exact hCm_Icc u
            ⟨by linarith [hξ₀.1, hu.1, hu_abs.1], by linarith [hξ₀.2, hu.2, hu_abs.2]⟩)
        (eventually_siderLocalError_succ_eq_bchSlerp hγ (by omega : 3 ≤ m + 1) s₀ ξ)
      obtain ⟨hCξ_cd, hCξ_ev, hCξ_der⟩ := hCξ_div
      have hp_mem : (s₀, ξ, (0 : ℝ)) ∈ Metric.ball (s₀, ξ₀, (0 : ℝ)) r₁ := by
        simp only [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq]
        exact max_lt hr₁ (max_lt (lt_of_lt_of_le hξ_dist
          ((min_le_left _ _).trans (min_le_left _ _))) hr₁)
      obtain ⟨Uξ, hUξ, hCξ_c0⟩ := (hCξ_cd.of_le h0_le).contDiffOn le_rfl (by simp)
      have hnod_nhds : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (s₀, ξ, (0 : ℝ)), nodalVal (m + 1) p.2.1 ≠ 0 := by
        have hcont_nod : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ nodalVal (m + 1) p.2.1)
            (s₀, ξ, (0 : ℝ)) := by
          simp only [nodalVal_def]; fun_prop
        exact hcont_nod.eventually_ne hnod_ne
      have hev_C : C_loc =ᶠ[𝓝 (s₀, ξ, (0 : ℝ))] C_ξ := by
        obtain ⟨δ, hδ, hprod⟩ := Metric.mem_nhds_iff.mp
          (Filter.inter_mem (Metric.isOpen_ball.mem_nhds hp_mem)
            (Filter.inter_mem hUξ (Filter.inter_mem hCξ_ev hnod_nhds)))
        filter_upwards [Metric.ball_mem_nhds (s₀, ξ, (0 : ℝ)) hδ] with p hp
        have hp_dist : dist p (s₀, ξ, (0 : ℝ)) < δ := Metric.mem_ball.mp hp
        let hseq : ℕ → ℝ := fun n ↦ if p.2.2 = 0 then 1 / ((n + 1 : ℕ) : ℝ) else p.2.2
        have hh_ne : ∀ n : ℕ, hseq n ≠ 0 := by
          intro n; dsimp only [hseq]; split_ifs with h0
          · positivity
          · exact h0
        have hh_tend : Tendsto hseq atTop (𝓝 p.2.2) := by
          by_cases h0 : p.2.2 = 0
          · rw [Metric.tendsto_atTop]; intro ε hε
            obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
            refine ⟨N, fun n hn ↦ ?_⟩
            simp only [hseq, h0, ↓reduceIte, dist_zero_right, Real.norm_eq_abs]
            have hpos : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
            rw [abs_of_pos hpos, div_lt_comm₀ (by positivity) hε]
            have hn_cast : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
            push_cast; linarith
          · exact tendsto_const_nhds.congr'
              (Filter.Eventually.of_forall fun n ↦ by simp [hseq, h0])
        have hpt_tend : Tendsto (fun n : ℕ ↦ (p.1, p.2.1, hseq n)) atTop (𝓝 p) := by
          rw [nhds_prod_eq, nhds_prod_eq]
          exact tendsto_const_nhds.prodMk (tendsto_const_nhds.prodMk hh_tend)
        have hCloc_p : ContinuousAt C_loc p :=
          (hCloc_c0.mono fun x hx ↦ (hball hx).1).continuousOn.continuousAt
            (Metric.isOpen_ball.mem_nhds (hprod hp).1)
        have hCξ_p : ContinuousAt C_ξ p :=
          (hCξ_c0.mono fun x hx ↦ (hprod hx).2.1).continuousOn.continuousAt
            (Metric.isOpen_ball.mem_nhds hp)
        have hev_eq : ∀ᶠ n : ℕ in atTop,
            C_loc (p.1, p.2.1, hseq n) = C_ξ (p.1, p.2.1, hseq n) := by
          filter_upwards [hpt_tend.eventually
            (Metric.ball_mem_nhds p (sub_pos.mpr hp_dist))] with n hn
          have hn_ball : (p.1, p.2.1, hseq n) ∈ Metric.ball (s₀, ξ, (0 : ℝ)) δ := by
            rw [Metric.mem_ball]
            linarith [dist_triangle (p.1, p.2.1, hseq n) p (s₀, ξ, (0 : ℝ))]
          obtain ⟨hn_r1, _, hn_Eξ, hn_nod⟩ := hprod hn_ball
          have hn_Eloc := (hball hn_r1).2
          have hfac : hseq n ^ (m + 1 + 1) * nodalVal (m + 1) p.2.1 ≠ 0 :=
            mul_ne_zero (pow_ne_zero _ (hh_ne n)) hn_nod
          have hsmul : (hseq n ^ (m + 1 + 1) * nodalVal (m + 1) p.2.1) •
              C_loc (p.1, p.2.1, hseq n) =
              (hseq n ^ (m + 1 + 1) * nodalVal (m + 1) p.2.1) •
              C_ξ (p.1, p.2.1, hseq n) := by
            rw [← hn_Eloc, ← hn_Eξ]
          have hsc := congrArg (fun v : ℍ ↦
            (hseq n ^ (m + 1 + 1) * nodalVal (m + 1) p.2.1)⁻¹ • v) hsmul
          rw [smul_smul, inv_mul_cancel₀ hfac, one_smul,
            smul_smul, inv_mul_cancel₀ hfac, one_smul] at hsc
          exact hsc
        exact tendsto_nhds_unique ((hCloc_p.tendsto.comp hpt_tend).congr' hev_eq)
          (hCξ_p.tendsto.comp hpt_tend)
      exact isLocalDividedError_congr_quot ⟨hCξ_cd, hCξ_ev, hCξ_der⟩
        (hCξ_cd.congr_of_eventuallyEq hev_C)
        (Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds hp_mem) fun p hp ↦ (hball hp).2)

/-- **Local consistency of SIDER-$n$** (Section 7, Theorem 7.1, Equations (7.1) and (7.2)):
for every fixed $n \ge 2$, smooth spherical curve $\gamma : \mathbb{R} \to S^2$, stencil index
$i \in \mathbb{Z}$, and bounded interval $[a, b]$, there exist a filtered divided-error quotient
$C_n : \mathbb{R} \times \mathbb{R} \times \mathbb{R} \to \mathbb{H}$ and constants $C \ge 0$,
$h_0 > 0$ such that:
1. $E_i^{[n]}(\theta; h) = h^{n+1} \Pi_n(\xi) C_n(\theta h, \xi, h)$ near $(\theta h, \xi, h)$
   ($\xi = \theta - i$) with `IsLocalDividedError n` across $\xi \in [a - i, b - i]$;
2. $d_{S^2}(\gamma(\theta h), P_i^{[n]}(\theta; h)) \le C |h|^{n+1}$ uniformly for
   $\theta \in [a, b]$ and $|h| < h_0$. -/
theorem sider_all_order_consistency {γ : ℝ → UnitSphereTwo}
    (hγ : ContDiff ℝ ∞ (curveQuat γ)) {n : ℕ} (hn : 2 ≤ n) (i : ℤ) (a b : ℝ) :
    ∃ (C_n : ℝ × ℝ × ℝ → ℍ) (C h₀ : ℝ), 0 ≤ C ∧ 0 < h₀ ∧
      (∀ ξ ∈ Set.Icc (a - (i : ℝ)) (b - (i : ℝ)),
        IsLocalDividedError n
          (fun p : ℝ × ℝ × ℝ ↦ siderLocalError γ n p.1 p.2.1 p.2.2) C_n 0 ξ) ∧
      (∀ h : ℝ, |h| < h₀ → ∀ θ ∈ Set.Icc a b,
        Metric.sphericalDist (γ (θ * h))
          (quatToSphere (siderCurve γ n i θ h)
            (siderCurve_mem_imaginaryUnitSphere γ n i θ h)) ≤ C * |h| ^ (n + 1)) := by
  obtain ⟨C_n, hCn⟩ := exists_isLocalDividedError_siderLocalError_on_Icc hγ hn 0
    (a - (i : ℝ)) (b - (i : ℝ))
  obtain ⟨C, h₀, hC, hh₀, hdist⟩ := sphericalDist_siderCurve_le_of_isLocalDividedError hγ hCn
  exact ⟨C_n, C, h₀, hC, hh₀, hCn, hdist⟩

/-- **Canonical stencil specialization of Theorem 7.1** (Equation (7.2)):
on the canonical stencil interval $i \le \theta \le i + n$,
$d_{S^2}(\gamma(\theta h), P_i^{[n]}(\theta; h)) \le C |h|^{n+1}$ uniformly for $|h| < h_0$. -/
theorem sider_all_order_consistency_stencil {γ : ℝ → UnitSphereTwo}
    (hγ : ContDiff ℝ ∞ (curveQuat γ)) {n : ℕ} (hn : 2 ≤ n) (i : ℤ) :
    ∃ (C h₀ : ℝ), 0 ≤ C ∧ 0 < h₀ ∧
      ∀ h : ℝ, |h| < h₀ → ∀ θ ∈ Set.Icc (i : ℝ) ((i : ℝ) + (n : ℝ)),
        Metric.sphericalDist (γ (θ * h))
          (quatToSphere (siderCurve γ n i θ h)
            (siderCurve_mem_imaginaryUnitSphere γ n i θ h)) ≤ C * |h| ^ (n + 1) := by
  obtain ⟨_, C, h₀, hC, hh₀, _, hdist⟩ :=
    sider_all_order_consistency hγ hn i (i : ℝ) ((i : ℝ) + (n : ℝ))
  exact ⟨C, h₀, hC, hh₀, hdist⟩

/-- **SIDER hierarchy local accuracy orders** (Section 7, Corollary 7.2):
under the hypotheses of Theorem 7.1, SIDER-2 has local order $3$ ($O(|h|^3)$),
SIDER-3 has local order $4$ ($O(|h|^4)$), SIDER-4 has local order $5$ ($O(|h|^5)$), and
SIDER-$n$ has local order $n + 1$ ($O(|h|^{n+1})$) for every fixed $n \ge 2$. -/
theorem sider_hierarchy_corollary {γ : ℝ → UnitSphereTwo}
    (hγ : ContDiff ℝ ∞ (curveQuat γ)) (i : ℤ) :
    (∃ C₂ h₂ : ℝ, 0 ≤ C₂ ∧ 0 < h₂ ∧
      ∀ h : ℝ, |h| < h₂ → ∀ θ ∈ Set.Icc (i : ℝ) ((i : ℝ) + 2),
        Metric.sphericalDist (γ (θ * h))
          (quatToSphere (siderCurve γ 2 i θ h)
            (siderCurve_mem_imaginaryUnitSphere γ 2 i θ h)) ≤ C₂ * |h| ^ 3) ∧
    (∃ C₃ h₃ : ℝ, 0 ≤ C₃ ∧ 0 < h₃ ∧
      ∀ h : ℝ, |h| < h₃ → ∀ θ ∈ Set.Icc (i : ℝ) ((i : ℝ) + 3),
        Metric.sphericalDist (γ (θ * h))
          (quatToSphere (siderCurve γ 3 i θ h)
            (siderCurve_mem_imaginaryUnitSphere γ 3 i θ h)) ≤ C₃ * |h| ^ 4) ∧
    (∃ C₄ h₄ : ℝ, 0 ≤ C₄ ∧ 0 < h₄ ∧
      ∀ h : ℝ, |h| < h₄ → ∀ θ ∈ Set.Icc (i : ℝ) ((i : ℝ) + 4),
        Metric.sphericalDist (γ (θ * h))
          (quatToSphere (siderCurve γ 4 i θ h)
            (siderCurve_mem_imaginaryUnitSphere γ 4 i θ h)) ≤ C₄ * |h| ^ 5) ∧
    (∀ {n : ℕ}, 2 ≤ n → ∃ C_n h_n : ℝ, 0 ≤ C_n ∧ 0 < h_n ∧
      ∀ h : ℝ, |h| < h_n → ∀ θ ∈ Set.Icc (i : ℝ) ((i : ℝ) + (n : ℝ)),
        Metric.sphericalDist (γ (θ * h))
          (quatToSphere (siderCurve γ n i θ h)
            (siderCurve_mem_imaginaryUnitSphere γ n i θ h)) ≤ C_n * |h| ^ (n + 1)) := by
  refine ⟨?_, ?_, ?_, fun hn ↦ sider_all_order_consistency_stencil hγ hn i⟩
  · simpa using sider_all_order_consistency_stencil hγ (by decide : 2 ≤ 2) i
  · simpa using sider_all_order_consistency_stencil hγ (by decide : 2 ≤ 3) i
  · simpa using sider_all_order_consistency_stencil hγ (by decide : 2 ≤ 4) i

/-- **Intended-domain non-vacuity witness**: the smooth non-geodesic latitude small circle
$\gamma(t) = (\frac{\sqrt{3}}{2}\cos t, \frac{\sqrt{3}}{2}\sin t, \frac{1}{2}) \in S^2$
satisfies all hypotheses of Theorem 7.1, yielding non-vacuous $O(|h|^{n+1})$
geodesic convergence for every $n \ge 2$ and every stencil $i \in \mathbb{Z}$. -/
noncomputable def smallCircleCurve (t : ℝ) : UnitSphereTwo :=
  ⟨!₂[Real.sqrt 3 / 2 * Real.cos t, Real.sqrt 3 / 2 * Real.sin t, 1 / 2], by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    have hsq : ∑ j : Fin 3,
        ‖(!₂[Real.sqrt 3 / 2 * Real.cos t, Real.sqrt 3 / 2 * Real.sin t, 1 / 2] :
          EuclideanSpace ℝ (Fin 3)) j‖ ^ 2 = 1 := by
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Real.norm_eq_abs, sq_abs]
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hsc : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
      calc (Real.sqrt 3 / 2 * Real.cos t) ^ 2 + (Real.sqrt 3 / 2 * Real.sin t) ^ 2 + (1 / 2) ^ 2
          = (Real.sqrt 3 ^ 2 / 4) * (Real.cos t ^ 2 + Real.sin t ^ 2) + 1 / 4 := by ring
        _ = (3 / 4) * 1 + 1 / 4 := by rw [h3, hsc]
        _ = 1 := by norm_num
    rw [hsq, Real.sqrt_one]⟩

theorem contDiff_curveQuat_smallCircleCurve : ContDiff ℝ ∞ (curveQuat smallCircleCurve) := by
  have heq : curveQuat smallCircleCurve = fun t : ℝ ↦
      (Real.sqrt 3 / 2 * Real.cos t) • vecToPure !₂[1, 0, 0] +
        (Real.sqrt 3 / 2 * Real.sin t) • vecToPure !₂[0, 1, 0] +
        (1 / 2 : ℝ) • vecToPure !₂[0, 0, 1] := by
    funext t
    ext <;> simp [curveQuat_def, sphereToQuat_def, smallCircleCurve]
  rw [heq]
  exact (((contDiff_const.mul Real.contDiff_cos).smul contDiff_const).add
    ((contDiff_const.mul Real.contDiff_sin).smul contDiff_const)).add
    contDiff_const

theorem sider_nonvacuity_small_circle {n : ℕ} (hn : 2 ≤ n) (i : ℤ) :
    ∃ (C h₀ : ℝ), 0 ≤ C ∧ 0 < h₀ ∧
      ∀ h : ℝ, |h| < h₀ → ∀ θ ∈ Set.Icc (i : ℝ) ((i : ℝ) + (n : ℝ)),
        Metric.sphericalDist (smallCircleCurve (θ * h))
          (quatToSphere (siderCurve smallCircleCurve n i θ h)
            (siderCurve_mem_imaginaryUnitSphere smallCircleCurve n i θ h)) ≤
          C * |h| ^ (n + 1) :=
  sider_all_order_consistency_stencil contDiff_curveQuat_smallCircleCurve hn i

end AllOrderConsistency

end Papers.arxiv_2606_12833
