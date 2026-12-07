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

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Barrier Certificates for Safety and Forward Invariance

Formalizes the barrier certificate safety theorem, forward-invariant set synthesis corollary,
safety verification corollary, and safe-set invariance remark for both continuous-time and
discrete-time closed-loop dynamical systems from Cao et al. (`arXiv:2610.30524v1`, Section 2 and
Appendix C.2).

## Main declarations

* `continuous_barrier_no_exit`, `discrete_barrier_no_exit`: Theorem 2 (`thm:barrier_safety`) in
  continuous and discrete time.
* `continuous_barrier_forward_invariant`, `discrete_barrier_forward_invariant`,
  `continuous_barrier_set_synthesis`, `discrete_barrier_set_synthesis`: Corollary 2
  (`cor:barrier_set_synthesis`) establishing forward invariance and solving Problem 3 via the
  superlevel set $\mathcal{C}_B = \{x : B(x) \ge 0\}$.
* `continuous_barrier_safety`, `discrete_barrier_safety`: Corollary 3 (`cor:barrier_safety`)
  establishing Problem 4 safety verification from barrier conditions.
* `continuous_safe_set_invariance`, `discrete_safe_set_invariance`: Remark 2
  (`rem:unsafe_set_choice`) global safe-set invariance when $\mathcal{X}_U = \mathbb{R}^n \setminus
  \mathcal{X}$.

## Source correspondence

* Theorem 2 (`thm:barrier_safety`): `continuous_barrier_no_exit`, `discrete_barrier_no_exit`.
* Corollary 2 (`cor:barrier_set_synthesis`): `continuous_barrier_set_synthesis`,
  `discrete_barrier_set_synthesis`.
* Corollary 3 (`cor:barrier_safety`): `continuous_barrier_safety`, `discrete_barrier_safety`.
* Remark 2 (`rem:unsafe_set_choice`): `continuous_safe_set_invariance`,
  `discrete_safe_set_invariance`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_30524

open Filter InnerProductSpace Metric Set

open scoped Topology

section BarrierHelpers

private lemma exists_gt_of_hasDerivWithinAt_Ici_pos
    {g : ℝ → ℝ} {g' a b : ℝ} (hab : a < b)
    (hg : HasDerivWithinAt g g' (Ici a) a) (hg' : 0 < g') :
    ∃ c ∈ Ioo a b, ∀ s ∈ Ioc a c, g a < g s := by
  have htend := (hasDerivWithinAt_iff_tendsto.1 hg)
  rw [Metric.tendsto_nhdsWithin_nhds] at htend
  obtain ⟨δ, hδ, hball⟩ := htend (g' / 2) (half_pos hg')
  set c := a + min (δ / 2) ((b - a) / 2)
  have hca : a < c := lt_add_of_pos_right a (lt_min (half_pos hδ) (half_pos (sub_pos.2 hab)))
  have hcb : c < b := by
    have h1 : min (δ / 2) ((b - a) / 2) ≤ (b - a) / 2 := min_le_right _ _
    linarith
  refine ⟨c, ⟨hca, hcb⟩, fun s hs ↦ ?_⟩
  have hsa : 0 < s - a := sub_pos.2 hs.1
  have hsδ : dist s a < δ := by
    rw [Real.dist_eq, abs_of_pos hsa]
    have h1 : s - a ≤ c - a := sub_le_sub_right hs.2 a
    have h2 : c - a ≤ δ / 2 := by simp [c]
    linarith
  have hmem : s ∈ Ici a := hs.1.le
  have hdist := hball hmem hsδ
  simp only [dist_zero_right, norm_mul, norm_inv, Real.norm_eq_abs, abs_abs, smul_eq_mul] at hdist
  rw [abs_of_pos hsa, inv_mul_lt_iff₀ hsa] at hdist
  have hlt := (abs_lt.1 hdist).1
  nlinarith

private lemma continuous_barrier_invariance_aux
    {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {B : EuclideanSpace ℝ (Fin n) → ℝ}
    (hB : ContDiff ℝ 1 B)
    (hBdy : ∀ x ∈ X, B x = 0 → 0 < lieDerivative B f π x)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hBx₀ : 0 ≤ B x₀)
    {φ : ℝ → EuclideanSpace ℝ (Fin n)} (hφ : IsContinuousTrajectory f π x₀ φ)
    {T : ℝ} (hX : ∀ t ∈ Ico 0 T, φ t ∈ X) :
    ∀ t ∈ Icc 0 T, 0 ≤ B (φ t) := by
  have hle : ∀ t ∈ Icc 0 T, -B (φ t) ≤ 0 := by
    refine image_le_of_deriv_right_lt_deriv_boundary
      (f := fun t ↦ -B (φ t)) (f' := fun t ↦ -lieDerivative B f π (φ t))
      (a := 0) (b := T) (B := fun _ ↦ (0 : ℝ)) (B' := fun _ ↦ (0 : ℝ))
      ?_ ?_ ?_ (fun t ↦ hasDerivAt_const t (0 : ℝ)) ?_
    · exact (hB.continuous.comp_continuousOn (hφ.continuousOn_Icc le_rfl)).neg
    · intro t ht
      exact ((hasDerivWithinAt_comp_continuousTrajectory hB hφ ht.1).mono
        (Ici_subset_Ici.2 ht.1)).neg
    · rw [hφ.initial]
      exact neg_nonpos.2 hBx₀
    · intro t ht hzero
      exact neg_lt_zero.2 (hBdy (φ t) (hX t ht) (neg_eq_zero.1 hzero))
  intro t ht
  exact neg_nonpos.1 (hle t ht)

end BarrierHelpers

section ContinuousTimeBarriers

variable {n m : ℕ}

/-- Continuous-time barrier safety theorem (Theorem 2, `thm:barrier_safety`):
if $B < 0$ on $\mathcal{X}_U$ and $\nabla B(x) \neq 0$, $\mathcal{D}_\pi B(x) > 0$ whenever
$x \in \mathcal{X}$ and $B(x) = 0$, then no trajectory starting in $\mathcal{X}$ with
$B(x_0) \ge 0$ can stay in $\mathcal{X}$ on $[0, T)$ and reach $\mathcal{X}_U$ at time $T \ge 0$. -/
theorem continuous_barrier_no_exit
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (X X_U : Set (EuclideanSpace ℝ (Fin n)))
    (B : EuclideanSpace ℝ (Fin n) → ℝ)
    (hB : ContDiff ℝ 1 B)
    (hU : ∀ x ∈ X_U, B x < 0)
    (hBdy : ∀ x ∈ X, B x = 0 → gradient B x ≠ 0 ∧ 0 < lieDerivative B f π x) :
    ¬ ∃ x₀ ∈ X, 0 ≤ B x₀ ∧ ∃ φ, IsContinuousTrajectory f π x₀ φ ∧
      ∃ T ≥ 0, φ T ∈ X_U ∧ ∀ t ∈ Ico 0 T, φ t ∈ X := by
  rintro ⟨x₀, -, hBx₀, φ, hφ, T, hT, hTU, hX⟩
  have hBT : 0 ≤ B (φ T) := continuous_barrier_invariance_aux hB
    (fun x hx h0 ↦ (hBdy x hx h0).2) hBx₀ hφ hX T (right_mem_Icc.2 hT)
  exact (hU (φ T) hTU).not_ge hBT

/-- Forward invariance of the barrier superlevel set $\mathcal{C}_B = \{x : B(x) \ge 0\}$
when $\mathcal{C}_B \subseteq \mathcal{X}$ in continuous time. -/
theorem continuous_barrier_forward_invariant
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (B : EuclideanSpace ℝ (Fin n) → ℝ)
    (hB : ContDiff ℝ 1 B)
    (hBdy : ∀ x ∈ X, B x = 0 → gradient B x ≠ 0 ∧ 0 < lieDerivative B f π x)
    (hSub : superlevelSet B ⊆ X) :
    IsContinuousForwardInvariant f π (superlevelSet B) := by
  rw [isContinuousForwardInvariant_iff]
  intro x₀ hx₀ φ hφ T hT
  rw [mem_superlevelSet] at hx₀ ⊢
  by_contra! hneg
  set S : Set ℝ := {t ∈ Icc 0 T | ∀ s ∈ Icc 0 t, 0 ≤ B (φ s)}
  have h0S : (0 : ℝ) ∈ S := by
    refine ⟨left_mem_Icc.2 hT, fun s hs ↦ ?_⟩
    obtain rfl : s = 0 := le_antisymm hs.2 hs.1
    rw [hφ.initial]
    exact hx₀
  have hBdd : BddAbove S := ⟨T, fun _ ht ↦ ht.1.2⟩
  have hClosed : IsClosed S := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro t ht
    rw [mem_compl_iff] at ht
    by_cases ht_mem : t ∈ Icc 0 T
    · have hex : ∃ s₀ ∈ Icc 0 t, B (φ s₀) < 0 := by
        by_contra! hall
        exact ht ⟨ht_mem, hall⟩
      obtain ⟨s₀, hs₀, hBs₀⟩ := hex
      rcases eq_or_lt_of_le hs₀.2 with rfl | hst
      · have hcont : ContinuousWithinAt (fun r ↦ B (φ r)) (Icc 0 T) s₀ :=
          (hB.continuous.comp_continuousOn (hφ.continuousOn_Icc le_rfl)) s₀ ht_mem
        rw [Metric.continuousWithinAt_iff] at hcont
        obtain ⟨ε, hε, hball⟩ := hcont (-B (φ s₀) / 2) (half_pos (neg_pos.2 hBs₀))
        refine ⟨ε, hε, fun u hu_ball huS ↦ ?_⟩
        rw [mem_ball] at hu_ball
        have hu_mem : u ∈ Icc 0 T := huS.1
        have hclose := hball hu_mem hu_ball
        rw [Real.dist_eq] at hclose
        have hBu_nonneg : 0 ≤ B (φ u) := huS.2 u ⟨huS.1.1, le_rfl⟩
        linarith [(abs_lt.1 hclose).2]
      · refine ⟨t - s₀, sub_pos.2 hst, fun u hu_ball huS ↦ ?_⟩
        rw [mem_ball, Real.dist_eq, abs_lt] at hu_ball
        have hs₀u : s₀ ∈ Icc 0 u := ⟨hs₀.1, by linarith⟩
        exact hBs₀.not_ge (huS.2 s₀ hs₀u)
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isClosed_Icc.isOpen_compl t ht_mem
      exact ⟨ε, hε, fun u hu_ball huS ↦ hball hu_ball huS.1⟩
  set tStar := sSup S
  have htStar : tStar ∈ S := hClosed.csSup_mem ⟨0, h0S⟩ hBdd
  have htStar_lt : tStar < T := by
    rcases eq_or_lt_of_le htStar.1.2 with heq | hlt
    · have h0T : 0 ≤ B (φ T) := heq ▸ htStar.2 T ⟨hT, heq.ge⟩
      exact False.elim (hneg.not_ge h0T)
    · exact hlt
  have hBtStar : B (φ tStar) = 0 := by
    have hge : 0 ≤ B (φ tStar) := htStar.2 tStar ⟨htStar.1.1, le_rfl⟩
    by_contra! hne
    have hpos : 0 < B (φ tStar) := lt_of_le_of_ne hge (Ne.symm hne)
    have hcont : ContinuousWithinAt (fun r ↦ B (φ r)) (Icc 0 T) tStar :=
      (hB.continuous.comp_continuousOn (hφ.continuousOn_Icc le_rfl)) tStar htStar.1
    rw [Metric.continuousWithinAt_iff] at hcont
    obtain ⟨δ, hδ, hball⟩ := hcont (B (φ tStar) / 2) (half_pos hpos)
    set t1 := tStar + min (δ / 2) ((T - tStar) / 2)
    have ht1_gt : tStar < t1 :=
      lt_add_of_pos_right tStar (lt_min (half_pos hδ) (half_pos (sub_pos.2 htStar_lt)))
    have ht1_le : t1 ≤ T := by
      have h1 : min (δ / 2) ((T - tStar) / 2) ≤ (T - tStar) / 2 := min_le_right _ _
      linarith
    have ht1_mem : t1 ∈ S := by
      refine ⟨⟨htStar.1.1.trans ht1_gt.le, ht1_le⟩, fun s hs ↦ ?_⟩
      rcases le_or_gt s tStar with hle | hgt
      · exact htStar.2 s ⟨hs.1, hle⟩
      · have hs_mem : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht1_le⟩
        have hs_dist : dist s tStar < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.2 hgt)]
          have h1 : s - tStar ≤ t1 - tStar := sub_le_sub_right hs.2 tStar
          have h2 : t1 - tStar ≤ δ / 2 := by simp [t1]
          linarith
        have hclose := hball hs_mem hs_dist
        rw [Real.dist_eq] at hclose
        linarith [(abs_lt.1 hclose).1]
    exact ht1_gt.not_ge (le_csSup hBdd ht1_mem)
  have htStar_in_C : φ tStar ∈ superlevelSet B := by
    rw [mem_superlevelSet, hBtStar]
  have hderiv_pos : 0 < lieDerivative B f π (φ tStar) :=
    (hBdy (φ tStar) (hSub htStar_in_C) hBtStar).2
  have hderivWithin :
      HasDerivWithinAt (fun r ↦ B (φ r)) (lieDerivative B f π (φ tStar)) (Ici tStar) tStar :=
    (hasDerivWithinAt_comp_continuousTrajectory hB hφ htStar.1.1).mono
      (Ici_subset_Ici.2 htStar.1.1)
  obtain ⟨c, ⟨hca, hcb⟩, hgt⟩ :=
    exists_gt_of_hasDerivWithinAt_Ici_pos htStar_lt hderivWithin hderiv_pos
  have hc_mem : c ∈ S := by
    refine ⟨⟨htStar.1.1.trans hca.le, hcb.le⟩, fun s hs ↦ ?_⟩
    rcases le_or_gt s tStar with hle | hgt_s
    · exact htStar.2 s ⟨hs.1, hle⟩
    · have hlt_B := hgt s ⟨hgt_s, hs.2⟩
      rw [hBtStar] at hlt_B
      exact hlt_B.le
  exact hca.not_ge (le_csSup hBdd hc_mem)

/-- Continuous-time forward-invariant set synthesis (Corollary 2, `cor:barrier_set_synthesis`):
if $B$ satisfies the conditions of Theorem 2 and $\varnothing \neq \mathcal{C}_B \subseteq
\mathcal{X}$, then $\mathcal{C}_B$ is forward invariant, disjoint from $\mathcal{X}_U$, and
solves Problem 3. -/
theorem continuous_barrier_set_synthesis
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (X X_U : Set (EuclideanSpace ℝ (Fin n)))
    (B : EuclideanSpace ℝ (Fin n) → ℝ)
    (hB : ContDiff ℝ 1 B)
    (hU : ∀ x ∈ X_U, B x < 0)
    (hBdy : ∀ x ∈ X, B x = 0 → gradient B x ≠ 0 ∧ 0 < lieDerivative B f π x)
    (hNe : (superlevelSet B).Nonempty)
    (hSub : superlevelSet B ⊆ X) :
    IsContinuousSetSynthesisSolution f π X X_U (superlevelSet B) := by
  rw [isContinuousSetSynthesisSolution_iff]
  refine ⟨hNe, hSub, ?_, continuous_barrier_forward_invariant f π X B hB hBdy hSub⟩
  rw [Set.disjoint_left]
  intro x hxC hxU
  rw [mem_superlevelSet] at hxC
  exact (hU x hxU).not_ge hxC

/-- Continuous-time safety verification via barrier certificates (Corollary 3,
`cor:barrier_safety`): if $B$ satisfies Theorem 2 and $B(x) \ge 0$ for all
$x \in \mathcal{X}_I \subseteq \mathcal{X}$, then Problem 4 safety verification holds. -/
theorem continuous_barrier_safety
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (X X_I X_U : Set (EuclideanSpace ℝ (Fin n)))
    (B : EuclideanSpace ℝ (Fin n) → ℝ)
    (hB : ContDiff ℝ 1 B)
    (hU : ∀ x ∈ X_U, B x < 0)
    (hBdy : ∀ x ∈ X, B x = 0 → gradient B x ≠ 0 ∧ 0 < lieDerivative B f π x)
    (hXI_sub : X_I ⊆ X)
    (hXI : ∀ x ∈ X_I, 0 ≤ B x) :
    IsContinuousSafe f π X X_I X_U := by
  rw [isContinuousSafe_iff]
  intro x₀ hx₀ φ hφ T _ hX t ht
  refine ⟨hX t ht, fun htU ↦ ?_⟩
  exact continuous_barrier_no_exit f π X X_U B hB hU hBdy
    ⟨x₀, hXI_sub hx₀, hXI x₀ hx₀, φ, hφ, t, ht.1, htU,
      fun s hs ↦ hX s ⟨hs.1, hs.2.le.trans ht.2⟩⟩

/-- Safe-set invariance in continuous time (Remark 2, `rem:unsafe_set_choice`):
when $\mathcal{X}_U = \mathbb{R}^n \setminus \mathcal{X}$ and $B$ satisfies the continuous-time
barrier conditions with $B \ge 0$ on $\mathcal{X}_I$, every trajectory starting in $\mathcal{X}_I$
remains in $\mathcal{X}$ for all $t \ge 0$. -/
theorem continuous_safe_set_invariance
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (X X_I : Set (EuclideanSpace ℝ (Fin n)))
    (B : EuclideanSpace ℝ (Fin n) → ℝ)
    (hB : ContDiff ℝ 1 B)
    (hOut : ∀ x ∈ univ \ X, B x < 0)
    (hBdy : ∀ x ∈ X, B x = 0 → gradient B x ≠ 0 ∧ 0 < lieDerivative B f π x)
    (hXI : ∀ x ∈ X_I, 0 ≤ B x) :
    ∀ x₀ ∈ X_I, ∀ φ, IsContinuousTrajectory f π x₀ φ → ∀ t ≥ 0, φ t ∈ X := by
  have hSub : superlevelSet B ⊆ X := by
    intro x hx
    rw [mem_superlevelSet] at hx
    by_contra hx_not
    exact (hOut x ⟨mem_univ x, hx_not⟩).not_ge hx
  have hInv : IsContinuousForwardInvariant f π (superlevelSet B) :=
    continuous_barrier_forward_invariant f π univ B hB
      (fun x _ h0 ↦ hBdy x (hSub (by rw [mem_superlevelSet, h0])) h0)
      (subset_univ _)
  intro x₀ hx₀ φ hφ t ht
  exact hSub (hInv x₀ (by rw [mem_superlevelSet]; exact hXI x₀ hx₀) φ hφ t ht)

end ContinuousTimeBarriers

section DiscreteTimeBarriers

variable {n m : ℕ}

/-- Discrete-time barrier safety theorem (Theorem 2, `thm:barrier_safety`):
if $B < 0$ on $\mathcal{X}_U$ and $B(F_\pi(x)) \ge 0$ whenever $x \in \mathcal{X}$ and
$B(x) \ge 0$, then no discrete trajectory starting in $\mathcal{X}$ with $B(x_0) \ge 0$ can stay
in $\mathcal{X}$ for $k < T$ and reach $\mathcal{X}_U$ at step $T$. -/
theorem discrete_barrier_no_exit
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (X X_U : Set (EuclideanSpace ℝ (Fin n)))
    (B : EuclideanSpace ℝ (Fin n) → ℝ)
    (hU : ∀ x ∈ X_U, B x < 0)
    (hStep : ∀ x ∈ X, 0 ≤ B x → 0 ≤ B (closedLoop F π x)) :
    ¬ ∃ x₀ ∈ X, 0 ≤ B x₀ ∧ ∃ T : ℕ,
      discreteTrajectory F π x₀ T ∈ X_U ∧ ∀ k < T, discreteTrajectory F π x₀ k ∈ X := by
  rintro ⟨x₀, -, hBx₀, T, hTU, hX⟩
  have hle : ∀ k ≤ T, 0 ≤ B (discreteTrajectory F π x₀ k) := by
    intro k hk
    induction k with
    | zero =>
      rw [discreteTrajectory_zero]
      exact hBx₀
    | succ k ih =>
      rw [discreteTrajectory_succ]
      exact hStep _ (hX k hk) (ih (Nat.le_of_succ_le hk))
  exact (hU _ hTU).not_ge (hle T le_rfl)

/-- Forward invariance of the barrier superlevel set $\mathcal{C}_B = \{x : B(x) \ge 0\}$
when $\mathcal{C}_B \subseteq \mathcal{X}$ in discrete time. -/
theorem discrete_barrier_forward_invariant
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (B : EuclideanSpace ℝ (Fin n) → ℝ)
    (hStep : ∀ x ∈ X, 0 ≤ B x → 0 ≤ B (closedLoop F π x))
    (hSub : superlevelSet B ⊆ X) :
    IsDiscreteForwardInvariant F π (superlevelSet B) := by
  rw [isDiscreteForwardInvariant_iff]
  intro x₀ hx₀ k
  rw [mem_superlevelSet] at hx₀ ⊢
  induction k with
  | zero =>
    rw [discreteTrajectory_zero]
    exact hx₀
  | succ k ih =>
    rw [discreteTrajectory_succ]
    exact hStep _ (hSub (by rw [mem_superlevelSet]; exact ih)) ih

/-- Discrete-time forward-invariant set synthesis (Corollary 2, `cor:barrier_set_synthesis`). -/
theorem discrete_barrier_set_synthesis
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (X X_U : Set (EuclideanSpace ℝ (Fin n)))
    (B : EuclideanSpace ℝ (Fin n) → ℝ)
    (hU : ∀ x ∈ X_U, B x < 0)
    (hStep : ∀ x ∈ X, 0 ≤ B x → 0 ≤ B (closedLoop F π x))
    (hNe : (superlevelSet B).Nonempty)
    (hSub : superlevelSet B ⊆ X) :
    IsDiscreteSetSynthesisSolution F π X X_U (superlevelSet B) := by
  rw [isDiscreteSetSynthesisSolution_iff]
  refine ⟨hNe, hSub, ?_, discrete_barrier_forward_invariant F π X B hStep hSub⟩
  rw [Set.disjoint_left]
  intro x hxC hxU
  rw [mem_superlevelSet] at hxC
  exact (hU x hxU).not_ge hxC

/-- Discrete-time safety verification via barrier certificates (Corollary 3,
`cor:barrier_safety`). -/
theorem discrete_barrier_safety
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (X X_I X_U : Set (EuclideanSpace ℝ (Fin n)))
    (B : EuclideanSpace ℝ (Fin n) → ℝ)
    (hU : ∀ x ∈ X_U, B x < 0)
    (hStep : ∀ x ∈ X, 0 ≤ B x → 0 ≤ B (closedLoop F π x))
    (hXI_sub : X_I ⊆ X)
    (hXI : ∀ x ∈ X_I, 0 ≤ B x) :
    IsDiscreteSafe F π X X_I X_U := by
  rw [isDiscreteSafe_iff]
  intro x₀ hx₀ T _ hX k hk
  refine ⟨hX k hk, fun hkU ↦ ?_⟩
  exact discrete_barrier_no_exit F π X X_U B hU hStep
    ⟨x₀, hXI_sub hx₀, hXI x₀ hx₀, k, hkU, fun j hj ↦ hX j (hj.le.trans hk)⟩

/-- Safe-set invariance in discrete time (Remark 2, `rem:unsafe_set_choice`). -/
theorem discrete_safe_set_invariance
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (X X_I : Set (EuclideanSpace ℝ (Fin n)))
    (B : EuclideanSpace ℝ (Fin n) → ℝ)
    (hOut : ∀ x ∈ univ \ X, B x < 0)
    (hStep : ∀ x ∈ X, 0 ≤ B x → 0 ≤ B (closedLoop F π x))
    (hXI : ∀ x ∈ X_I, 0 ≤ B x) :
    ∀ x₀ ∈ X_I, ∀ k : ℕ, discreteTrajectory F π x₀ k ∈ X := by
  have hSub : superlevelSet B ⊆ X := by
    intro x hx
    rw [mem_superlevelSet] at hx
    by_contra hx_not
    exact (hOut x ⟨mem_univ x, hx_not⟩).not_ge hx
  have hInv : IsDiscreteForwardInvariant F π (superlevelSet B) :=
    discrete_barrier_forward_invariant F π univ B
      (fun x _ hx ↦ hStep x (hSub (by rw [mem_superlevelSet]; exact hx)) hx)
      (subset_univ _)
  intro x₀ hx₀ k
  exact hSub (hInv x₀ (by rw [mem_superlevelSet]; exact hXI x₀ hx₀) k)

end DiscreteTimeBarriers

end Papers.arxiv_2610_30524
