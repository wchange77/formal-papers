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

public import Papers.arxiv_2608_18804.MultiOutputOperators

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Compactness.Compact

/-!
# Multi-Output Path-Integral Generators and Theorem 3 Equivalence

Formalizes the explicit path-integral generators `B_{k, r}` (`eq:B0m`--`eq:Brm`), the
curl-free / Poincaré gradient identity (`gradient`--`Poincare`), and the full necessity-and-
sufficiency equivalence of Theorem 3 (`thm:PHm`) in `FMCF_arXiv.tex` §4:

- `contDiffOn_multiPascalHessianB`: `C^∞` smoothness of the path-integral generators `B_{k, r}`
  on `multiOutputProj ω v hv '' Ω`.
- `partialCoord_multiPascalHessianB_eq_section`: telescoping path-integral gradient identity
  `∂B_{k, r}/∂y_i = (∂p_k/∂x_{v i + r})(Σ(y))` (`gradient`--`Poincare`).
- `thm_multiPascalHessian_iff_multiFullyMeasured`: Theorem 3 (`thm:PHm`), proving equivalence
  between `IsFullyMeasuredMultiOutput` and `SatisfiesMultiPascalHessian` on open regions closed
  under fiberwise segments to `Σ` and section path-integral segments.

## Source correspondence

- `FMCF_arXiv.tex` §4 (`thm:PHm`, `eq:B0m`--`eq:Brm`, `gradient`, `Poincare`).
-/

public section

namespace Papers.arxiv_2608_18804

open scoped Matrix

private theorem contDiff_coord_proj {n : ℕ} (i : Fin n) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : Fin n → ℝ ↦ x i) :=
  contDiff_pi.mp contDiff_id i

private lemma contDiffOn_partialCoord {n : ℕ} {g : (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (hg : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g U) (i : Fin n) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (partialCoord i g) U := by
  have hfun : partialCoord i g = fun x ↦ fderiv ℝ g x (Pi.single i 1) :=
    funext fun x ↦ partialCoord_def i g x
  rw [hfun]
  exact (hg.fderiv_of_isOpen hU le_rfl).clm_apply contDiffOn_const

private lemma mul_mem_uIcc_zero {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (b : ℝ) :
    t * b ∈ Set.uIcc (0 : ℝ) b := by
  by_cases hb : 0 ≤ b
  · rw [Set.uIcc_of_le hb]
    exact ⟨mul_nonneg ht.1 hb, mul_le_of_le_one_left hb ht.2⟩
  · push Not at hb
    rw [Set.uIcc_of_ge hb.le]
    exact ⟨by simpa using mul_le_mul_of_nonpos_right ht.2 hb.le,
      mul_nonpos_of_nonneg_of_nonpos ht.1 hb.le⟩

private theorem contDiff_prefixOutputVec {ω : ℕ} (j : Fin ω) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : (Fin ω → ℝ) × ℝ ↦ prefixOutputVec j p.1 p.2) := by
  rw [contDiff_pi]
  intro m
  by_cases hm_lt : m.val < j.val
  · have hfun : (fun p : (Fin ω → ℝ) × ℝ ↦ prefixOutputVec j p.1 p.2 m) = fun p ↦ p.1 m := by
      ext p
      exact prefixOutputVec_lt j m hm_lt p.1 p.2
    rw [hfun]
    exact (contDiff_coord_proj m).comp contDiff_fst
  · by_cases hm_eq : m = j
    · subst hm_eq
      have hfun : (fun p : (Fin ω → ℝ) × ℝ ↦ prefixOutputVec m p.1 p.2 m) = fun p ↦ p.2 := by
        ext p
        exact prefixOutputVec_self m p.1 p.2
      rw [hfun]
      exact contDiff_snd
    · have hm_gt : j.val < m.val := by
        have hne : m.val ≠ j.val := fun h ↦ hm_eq (Fin.ext h)
        omega
      have hfun : (fun p : (Fin ω → ℝ) × ℝ ↦ prefixOutputVec j p.1 p.2 m) = fun _ ↦ 0 := by
        ext p
        exact prefixOutputVec_gt j m hm_gt p.1 p.2
      rw [hfun]
      exact contDiff_const

private theorem intervalIntegral_eq_mul_setIntegral_unit_of_continuousOn
    (φ : ℝ → ℝ) (u : ℝ) (_hφ : ContinuousOn φ (Set.uIcc 0 u)) :
    (∫ s in (0 : ℝ)..u, φ s) = u * ∫ t in Set.Ioc (0 : ℝ) 1, φ (t * u) := by
  by_cases hu : u = 0
  · subst hu
    simp
  · rw [← intervalIntegral.integral_of_le zero_le_one]
    have hcomm : (∫ t in (0 : ℝ)..1, φ (t * u)) = ∫ t in (0 : ℝ)..1, φ (u * t) :=
      intervalIntegral.integral_congr fun t _ ↦ by ring_nf
    rw [hcomm, intervalIntegral.integral_comp_mul_left φ hu, mul_zero, mul_one,
      smul_eq_mul, mul_inv_cancel_left₀ hu]

private lemma prefixOutputVec_succ_zero {ω : ℕ} (m : ℕ) (hm : m + 1 < ω) (y : Fin ω → ℝ) :
    prefixOutputVec ⟨m + 1, hm⟩ y 0 =
      prefixOutputVec ⟨m, by omega⟩ y (y ⟨m, by omega⟩) := by
  ext q
  have hq := q.isLt
  by_cases hq_lt : q.val < m
  · rw [prefixOutputVec_lt _ q (by dsimp; omega), prefixOutputVec_lt _ q hq_lt]
  · by_cases hq_eq : q.val = m
    · have hq1 : q = ⟨m, by omega⟩ := Fin.ext hq_eq
      rw [prefixOutputVec_lt _ q (by dsimp; omega), hq1, prefixOutputVec_self]
    · by_cases hq_succ : q.val = m + 1
      · have hq2 : q = ⟨m + 1, hm⟩ := Fin.ext hq_succ
        rw [hq2, prefixOutputVec_self, prefixOutputVec_gt _ _ (by dsimp; omega)]
      · rw [prefixOutputVec_gt _ q (by dsimp; omega), prefixOutputVec_gt _ q (by dsimp; omega)]

private lemma prefixOutputVec_last_self {ω : ℕ} (hω : 0 < ω) (y : Fin ω → ℝ) :
    prefixOutputVec ⟨ω - 1, Nat.sub_lt hω Nat.one_pos⟩ y
      (y ⟨ω - 1, Nat.sub_lt hω Nat.one_pos⟩) = y := by
  ext q
  have hq := q.isLt
  by_cases hq_lt : q.val < ω - 1
  · rw [prefixOutputVec_lt _ q hq_lt]
  · have hq_eq : q = ⟨ω - 1, Nat.sub_lt hω Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
    rw [hq_eq, prefixOutputVec_self]

private lemma multiSectionEmbed_mem_of_sec {ω v : ℕ} (hv : 0 < v)
    {Ω : Set (Fin (ω * v) → ℝ)}
    (hΩ_sec : ∀ x ∈ Ω, ∀ j : Fin ω, ∀ s ∈ Set.uIcc (0 : ℝ) (multiOutputProj ω v hv x j),
      multiSectionEmbed ω v hv (prefixOutputVec j (multiOutputProj ω v hv x) s) ∈ Ω)
    {x : Fin (ω * v) → ℝ} (hx : x ∈ Ω) :
    multiSectionEmbed ω v hv (multiOutputProj ω v hv x) ∈ Ω := by
  rcases Nat.eq_zero_or_pos ω with rfl | hω
  · have hxeq : multiSectionEmbed 0 v hv (multiOutputProj 0 v hv x) = x := by
      ext i
      exact Fin.elim0 (by simpa using i)
    rwa [hxeq]
  · let last : Fin ω := ⟨ω - 1, Nat.sub_lt hω Nat.one_pos⟩
    have hsec := hΩ_sec x hx last (multiOutputProj ω v hv x last) Set.right_mem_uIcc
    rwa [prefixOutputVec_last_self hω] at hsec

private lemma exists_ball_prefixOutputVec_mem {ω v : ℕ} (hv : 0 < v)
    {Ω : Set (Fin (ω * v) → ℝ)} (hΩ_open : IsOpen Ω)
    (hΩ_sec : ∀ x ∈ Ω, ∀ j : Fin ω, ∀ s ∈ Set.uIcc (0 : ℝ) (multiOutputProj ω v hv x j),
      multiSectionEmbed ω v hv (prefixOutputVec j (multiOutputProj ω v hv x) s) ∈ Ω)
    {x : Fin (ω * v) → ℝ} (hx : x ∈ Ω) :
    ∃ ρ > 0,
      Metric.ball (multiSectionEmbed ω v hv (multiOutputProj ω v hv x)) ρ ⊆ Ω ∧
      ∀ (j : Fin ω) (w : Fin ω → ℝ), w ∈ Metric.ball (multiOutputProj ω v hv x) ρ →
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          multiSectionEmbed ω v hv (prefixOutputVec j w (t * w j)) ∈ Ω := by
  let y : Fin ω → ℝ := multiOutputProj ω v hv x
  have hy_mem : multiSectionEmbed ω v hv y ∈ Ω := multiSectionEmbed_mem_of_sec hv hΩ_sec hx
  obtain ⟨ρ₀, hρ₀, hball₀⟩ := Metric.nhds_basis_ball.mem_iff.mp (hΩ_open.mem_nhds hy_mem)
  have hS : ∀ S : Finset (Fin ω), ∃ ρ > 0,
      Metric.ball (multiSectionEmbed ω v hv y) ρ ⊆ Ω ∧
      ∀ j ∈ S, ∀ w ∈ Metric.ball y ρ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        multiSectionEmbed ω v hv (prefixOutputVec j w (t * w j)) ∈ Ω := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨ρ₀, hρ₀, hball₀, fun _ hmem ↦ absurd hmem (Finset.notMem_empty _)⟩
    | @insert j S _ ih =>
      obtain ⟨ρ₁, hρ₁, hball₁, hS₁⟩ := ih
      let N : Set ((Fin ω → ℝ) × ℝ) :=
        {q | multiSectionEmbed ω v hv (prefixOutputVec j q.1 (q.2 * q.1 j)) ∈ Ω}
      have hN_open : IsOpen N :=
        hΩ_open.preimage ((contDiff_multiSectionEmbed ω v hv).continuous.comp
          ((contDiff_prefixOutputVec j).continuous.comp
            (continuous_fst.prodMk
              (continuous_snd.mul ((continuous_apply j).comp continuous_fst)))))
      have htube : ({y} : Set (Fin ω → ℝ)) ×ˢ Set.Icc (0 : ℝ) 1 ⊆ N := by
        rintro ⟨w, t⟩ ⟨hw, ht⟩
        rw [Set.mem_singleton_iff] at hw
        subst hw
        exact hΩ_sec x hx j (t * y j) (mul_mem_uIcc_zero ht (y j))
      obtain ⟨U, V, hU_open, _, hyU, hIccV, hUV_sub⟩ :=
        generalized_tube_lemma isCompact_singleton isCompact_Icc hN_open htube
      obtain ⟨ρ₂, hρ₂, hball₂⟩ := Metric.nhds_basis_ball.mem_iff.mp
        (hU_open.mem_nhds (hyU (Set.mem_singleton y)))
      refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, ?_, ?_⟩
      · intro z hz
        exact hball₁ (Metric.ball_subset_ball (min_le_left _ _) hz)
      · intro j' hj' w hw t ht
        have hw₁ : w ∈ Metric.ball y ρ₁ := Metric.ball_subset_ball (min_le_left _ _) hw
        have hw₂ : w ∈ Metric.ball y ρ₂ := Metric.ball_subset_ball (min_le_right _ _) hw
        rcases Finset.mem_insert.mp hj' with rfl | hjS
        · exact hUV_sub (Set.mk_mem_prod (hball₂ hw₂) (hIccV ht))
        · exact hS₁ j' hjS w hw₁ t ht
  obtain ⟨ρ, hρ, hball, hall⟩ := hS Finset.univ
  exact ⟨ρ, hρ, hball, fun j ↦ hall j (Finset.mem_univ j)⟩

/-- Smoothness (`C^∞`) of the explicit multi-output path-integral generators `B_{k, r}`
(`eq:B0m`--`eq:Brm`) on `multiOutputProj ω v hv '' Ω`. -/
theorem contDiffOn_multiPascalHessianB (ω v : ℕ) (hv : 0 < v)
    {p : Fin ω → (Fin (ω * v) → ℝ) → ℝ}
    {Ω : Set (Fin (ω * v) → ℝ)} (hΩ_open : IsOpen Ω)
    (hp : ∀ k, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (p k) Ω)
    (hΩ_sec : ∀ x ∈ Ω, ∀ j : Fin ω, ∀ s ∈ Set.uIcc (0 : ℝ) (multiOutputProj ω v hv x j),
      multiSectionEmbed ω v hv (prefixOutputVec j (multiOutputProj ω v hv x) s) ∈ Ω)
    (k : Fin ω) (r : Fin v) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (multiPascalHessianB ω v hv p k r)
      (multiOutputProj ω v hv '' Ω) := by
  by_cases hr : r.val = 0
  · have hr0 : r = ⟨0, hv⟩ := Fin.ext hr
    subst hr0
    have hfun : multiPascalHessianB ω v hv p k ⟨0, hv⟩ =
        fun y ↦ p k (multiSectionEmbed ω v hv y) := by
      ext y
      exact multiPascalHessianB_zero hv p k y
    rw [hfun]
    refine (hp k).comp (contDiff_multiSectionEmbed ω v hv).contDiffOn ?_
    rintro y ⟨x, hx, rfl⟩
    exact multiSectionEmbed_mem_of_sec hv hΩ_sec hx
  · have hr_pos : 0 < r.val := Nat.pos_of_ne_zero hr
    rintro _ ⟨x₀, hx₀, rfl⟩
    obtain ⟨ρ, hρ, _, htube⟩ := exists_ball_prefixOutputVec_mem hv hΩ_open hΩ_sec hx₀
    let y₀ : Fin ω → ℝ := multiOutputProj ω v hv x₀
    have heq_ball : Set.EqOn (multiPascalHessianB ω v hv p k r)
        (fun y ↦ ∑ j : Fin ω,
          y j * ∫ t in Set.Ioc (0 : ℝ) 1,
            partialCoord ⟨v * j.val + r.val, block_offset_lt j.isLt r.isLt⟩ (p k)
              (multiSectionEmbed ω v hv (prefixOutputVec j y (t * y j))))
        (Metric.ball y₀ ρ) := by
      intro y hy
      rw [multiPascalHessianB_pos hv p k r hr_pos y]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcont : ContinuousOn (fun s : ℝ ↦
          partialCoord ⟨v * j.val + r.val, block_offset_lt j.isLt r.isLt⟩ (p k)
            (multiSectionEmbed ω v hv (prefixOutputVec j y s))) (Set.uIcc 0 (y j)) := by
        refine (contDiffOn_partialCoord hΩ_open (hp k) _).continuousOn.comp
          ((contDiff_multiSectionEmbed ω v hv).continuous.comp
            ((contDiff_prefixOutputVec j).continuous.comp
              (continuous_const.prodMk continuous_id))).continuousOn ?_
        intro s hs
        by_cases hyj : y j = 0
        · have hs0 : s = 0 := by
            rw [hyj, Set.uIcc_self, Set.mem_singleton_iff] at hs
            exact hs
          have h0 := htube j y hy 0 (Set.left_mem_Icc.mpr zero_le_one)
          simpa [hs0] using h0
        · have hdiv_mem : s / y j ∈ Set.Icc (0 : ℝ) 1 := by
            rcases lt_trichotomy (y j) 0 with hneg | hzero | hpos
            · rw [Set.uIcc_of_ge hneg.le] at hs
              exact ⟨div_nonneg_of_nonpos hs.2 hneg.le,
                (div_le_iff_of_neg hneg).mpr (by linarith [hs.1])⟩
            · exact absurd hzero hyj
            · rw [Set.uIcc_of_le hpos.le] at hs
              exact ⟨div_nonneg hs.1 hpos.le, (div_le_one hpos).mpr hs.2⟩
          have hmul : (s / y j) * y j = s := div_mul_cancel₀ s hyj
          have hmem := htube j y hy (s / y j) hdiv_mem
          rwa [hmul] at hmem
      exact intervalIntegral_eq_mul_setIntegral_unit_of_continuousOn _ (y j) hcont
    have hsmooth_ball : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun y : Fin ω → ℝ ↦ ∑ j : Fin ω,
          y j * ∫ t in Set.Ioc (0 : ℝ) 1,
            partialCoord ⟨v * j.val + r.val, block_offset_lt j.isLt r.isLt⟩ (p k)
              (multiSectionEmbed ω v hv (prefixOutputVec j y (t * y j))))
        (Metric.ball y₀ ρ) := by
      refine ContDiffOn.sum fun j _ ↦ ?_
      have hker : ContDiffOn ℝ (⊤ : ℕ∞)
          (Function.uncurry fun (y : Fin ω → ℝ) (t : ℝ) ↦
            partialCoord ⟨v * j.val + r.val, block_offset_lt j.isLt r.isLt⟩ (p k)
              (multiSectionEmbed ω v hv (prefixOutputVec j y (t * y j))))
          (Metric.ball y₀ ρ ×ˢ Set.Icc (0 : ℝ) 1) := by
        have hsmooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
            (fun q : (Fin ω → ℝ) × ℝ ↦
              partialCoord ⟨v * j.val + r.val, block_offset_lt j.isLt r.isLt⟩ (p k)
                (multiSectionEmbed ω v hv (prefixOutputVec j q.1 (q.2 * q.1 j))))
            (Metric.ball y₀ ρ ×ˢ Set.Icc (0 : ℝ) 1) :=
          (contDiffOn_partialCoord hΩ_open (hp k) _).comp
            ((contDiff_multiSectionEmbed ω v hv).comp
              ((contDiff_prefixOutputVec j).comp
                (contDiff_fst.prodMk
                  (contDiff_snd.mul ((contDiff_coord_proj j).comp contDiff_fst))))).contDiffOn
            (fun q hq ↦ htube j q.1 hq.1 q.2 hq.2)
        exact hsmooth.of_le le_rfl
      have hparam : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : Fin ω → ℝ ↦
          ∫ t in Set.Ioc (0 : ℝ) 1,
            partialCoord ⟨v * j.val + r.val, block_offset_lt j.isLt r.isLt⟩ (p k)
              (multiSectionEmbed ω v hv (prefixOutputVec j y (t * y j))))
          (Metric.ball y₀ ρ) :=
        (ContDiffOn.parametric_integral (μ := MeasureTheory.volume)
          Metric.isOpen_ball isCompact_Icc Set.Ioc_subset_Icc_self
          hker (by simp)).of_le le_rfl
      exact (contDiff_coord_proj j).contDiffOn.mul hparam
    exact ((hsmooth_ball.congr heq_ball).contDiffAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ))).contDiffWithinAt

private lemma prefixOutputVec_add_single_of_lt {ω : ℕ} {i j : Fin ω} (hij : i.val < j.val)
    (y : Fin ω → ℝ) (t s : ℝ) :
    prefixOutputVec j (y + t • Pi.single i 1) s = prefixOutputVec j y s + t • Pi.single i 1 := by
  ext m
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  by_cases hm_lt : m.val < j.val
  · rw [prefixOutputVec_lt j m hm_lt, prefixOutputVec_lt j m hm_lt]
    simp [Pi.add_apply, Pi.smul_apply, Pi.single_apply]
  · by_cases hm_eq : m = j
    · subst hm_eq
      rw [prefixOutputVec_self, prefixOutputVec_self]
      have hne : m ≠ i := fun h ↦ by subst h; omega
      simp [hne]
    · have hm_gt : j.val < m.val := by
        have hne : m.val ≠ j.val := fun h ↦ hm_eq (Fin.ext h)
        omega
      rw [prefixOutputVec_gt j m hm_gt, prefixOutputVec_gt j m hm_gt]
      have hne : m ≠ i := fun h ↦ by subst h; omega
      simp [hne]

private lemma prefixOutputVec_add_single_of_eq {ω : ℕ} (i : Fin ω)
    (y : Fin ω → ℝ) (t s : ℝ) :
    prefixOutputVec i (y + t • Pi.single i 1) s = prefixOutputVec i y s := by
  ext m
  by_cases hm_lt : m.val < i.val
  · rw [prefixOutputVec_lt i m hm_lt, prefixOutputVec_lt i m hm_lt]
    have hne : m ≠ i := fun h ↦ by subst h; omega
    simp [Pi.add_apply, Pi.smul_apply, hne]
  · by_cases hm_eq : m = i
    · subst hm_eq
      rw [prefixOutputVec_self, prefixOutputVec_self]
    · have hm_gt : i.val < m.val := by
        have hne : m.val ≠ i.val := fun h ↦ hm_eq (Fin.ext h)
        omega
      rw [prefixOutputVec_gt i m hm_gt, prefixOutputVec_gt i m hm_gt]

private lemma prefixOutputVec_add_single_of_gt {ω : ℕ} {i j : Fin ω} (hji : j.val < i.val)
    (y : Fin ω → ℝ) (t s : ℝ) :
    prefixOutputVec j (y + t • Pi.single i 1) s = prefixOutputVec j y s := by
  ext m
  by_cases hm_lt : m.val < j.val
  · rw [prefixOutputVec_lt j m hm_lt, prefixOutputVec_lt j m hm_lt]
    have hne : m ≠ i := fun h ↦ by subst h; omega
    simp [Pi.add_apply, Pi.smul_apply, hne]
  · by_cases hm_eq : m = j
    · subst hm_eq
      rw [prefixOutputVec_self, prefixOutputVec_self]
    · have hm_gt : j.val < m.val := by
        have hne : m.val ≠ j.val := fun h ↦ hm_eq (Fin.ext h)
        omega
      rw [prefixOutputVec_gt j m hm_gt, prefixOutputVec_gt j m hm_gt]

private lemma hasDerivAt_integral_param_single_open (φ : ℝ → ℝ → ℝ)
    {U_t U_s : Set ℝ} (hUt : IsOpen U_t) (hUs : IsOpen U_s)
    (h0 : (0 : ℝ) ∈ U_t) (b : ℝ) (hb : Set.uIcc (0 : ℝ) b ⊆ U_s)
    (hφ : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry φ) (U_t ×ˢ U_s)) :
    HasDerivAt (fun t : ℝ ↦ ∫ s in (0 : ℝ)..b, φ t s)
      (∫ s in (0 : ℝ)..b, deriv (fun u ↦ φ u s) 0) 0 := by
  have h1 : ∀ᶠ t in nhds (0 : ℝ), (∫ s in (0 : ℝ)..b, φ t s) =
      b * ∫ u in Set.Ioc (0 : ℝ) 1, φ t (u * b) := by
    filter_upwards [hUt.mem_nhds h0] with t ht
    have hcont : ContinuousOn (fun s : ℝ ↦ φ t s) (Set.uIcc 0 b) :=
      hφ.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun s hs ↦ Set.mk_mem_prod ht (hb hs))
    exact intervalIntegral_eq_mul_setIntegral_unit_of_continuousOn (φ t) b hcont
  have hker_smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (Function.uncurry fun (t : ℝ) (u : ℝ) ↦ φ t (u * b))
      (U_t ×ˢ Set.Icc (0 : ℝ) 1) :=
    hφ.comp (contDiff_fst.prodMk (contDiff_snd.mul contDiff_const)).contDiffOn
      (fun q hq ↦ Set.mk_mem_prod hq.1 (hb (mul_mem_uIcc_zero hq.2 b)))
  have hker : ContDiffOn ℝ 1 (Function.uncurry fun (t : ℝ) (u : ℝ) ↦ φ t (u * b))
      (U_t ×ˢ Set.Icc (0 : ℝ) 1) :=
    hker_smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  have hparam := hasFDerivAt_integral_of_contDiffOn (μ := MeasureTheory.volume) (x₀ := (0 : ℝ))
    (hUt.mem_nhds h0) isCompact_Icc (by simp) Set.Ioc_subset_Icc_self hker
  have hfd_point : ∀ s ∈ U_s, fderiv ℝ (fun x ↦ φ x s) 0 =
      (fderiv ℝ (Function.uncurry φ) (0, s)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) := by
    intro s hs
    ext
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
    have h1_at :=
      ((hφ.contDiffAt ((hUt.prod hUs).mem_nhds (Set.mk_mem_prod h0 hs))).differentiableAt
        (by simp)).hasFDerivAt
    have hinl : HasFDerivAt (fun t : ℝ ↦ (t, s)) (ContinuousLinearMap.inl ℝ ℝ ℝ) 0 :=
      (hasFDerivAt_id (0 : ℝ)).prodMk (hasFDerivAt_const s (0 : ℝ))
    have hc := h1_at.comp (0 : ℝ) hinl
    exact congrArg (fun L ↦ L (1 : ℝ)) hc.fderiv
  have hfderiv_clm_cont : ContinuousOn (fun u : ℝ ↦ fderiv ℝ (fun x ↦ φ x (u * b)) 0)
      (Set.Icc (0 : ℝ) 1) := by
    have hfd_eq : Set.EqOn (fun u : ℝ ↦ fderiv ℝ (fun x ↦ φ x (u * b)) 0)
        (fun u : ℝ ↦ (fderiv ℝ (Function.uncurry φ) (0, u * b)).comp
          (ContinuousLinearMap.inl ℝ ℝ ℝ))
        (Set.Icc (0 : ℝ) 1) :=
      fun u hu ↦ hfd_point (u * b) (hb (mul_mem_uIcc_zero hu b))
    refine ContinuousOn.congr ?_ hfd_eq
    exact (ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℝ |>.flip
      (ContinuousLinearMap.inl ℝ ℝ ℝ)).continuous.comp_continuousOn
      ((hφ.fderiv_of_isOpen (m := (0 : ℕ)) (hUt.prod hUs) (by simp)).continuousOn.comp
        (continuous_const.prodMk (continuous_id.mul continuous_const)).continuousOn
        (fun u hu ↦ Set.mk_mem_prod h0 (hb (mul_mem_uIcc_zero hu b))))
  have hfderiv_cont : ContinuousOn (fun u : ℝ ↦ deriv (fun t ↦ φ t (u * b)) 0)
      (Set.Icc (0 : ℝ) 1) := by
    have hfd_eq : Set.EqOn (fun u : ℝ ↦ deriv (fun t ↦ φ t (u * b)) 0)
        (fun u : ℝ ↦ fderiv ℝ (fun x ↦ φ x (u * b)) 0 1) (Set.Icc (0 : ℝ) 1) := by
      intro u _
      dsimp only
      rw [fderiv_eq_smul_deriv]
      simp
    exact ((hfderiv_clm_cont.clm_apply continuousOn_const)).congr hfd_eq
  have hint_apply :
      (∫ u in Set.Ioc (0 : ℝ) 1, fderiv ℝ (fun x ↦ φ x (u * b)) 0) 1 =
        ∫ u in Set.Ioc (0 : ℝ) 1, deriv (fun t ↦ φ t (u * b)) 0 := by
    rw [ContinuousLinearMap.integral_apply
      (hfderiv_clm_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
    rw [fderiv_eq_smul_deriv]
    simp
  have hderiv1 : HasDerivAt (fun t : ℝ ↦ b * ∫ u in Set.Ioc (0 : ℝ) 1, φ t (u * b))
      (b * ∫ u in Set.Ioc (0 : ℝ) 1, deriv (fun t ↦ φ t (u * b)) 0) 0 := by
    rw [← hint_apply]
    exact (hparam.hasDerivAt).const_mul b
  have hcont_d : ContinuousOn (fun s : ℝ ↦ deriv (fun u ↦ φ u s) 0) (Set.uIcc 0 b) := by
    have hfd_eq : Set.EqOn (fun s : ℝ ↦ deriv (fun u ↦ φ u s) 0)
        (fun s : ℝ ↦ (fderiv ℝ (Function.uncurry φ) (0, s)).comp
          (ContinuousLinearMap.inl ℝ ℝ ℝ) 1) (Set.uIcc 0 b) := by
      intro s hs
      dsimp only
      rw [← hfd_point s (hb hs), fderiv_eq_smul_deriv]
      simp
    refine ContinuousOn.congr ?_ hfd_eq
    exact (((ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℝ |>.flip
      (ContinuousLinearMap.inl ℝ ℝ ℝ)).continuous.comp_continuousOn
      ((hφ.fderiv_of_isOpen (m := (0 : ℕ)) (hUt.prod hUs) (by simp)).continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn
        (fun s hs ↦ Set.mk_mem_prod h0 (hb hs)))).clm_apply continuousOn_const)
  refine (hderiv1.congr_of_eventuallyEq h1).congr_deriv ?_
  rw [intervalIntegral_eq_mul_setIntegral_unit_of_continuousOn _ b hcont_d]

private theorem partialCoord_comp_multiSectionEmbed_local (ω v : ℕ) (hv : 0 < v)
    {g : (Fin (ω * v) → ℝ) → ℝ} {y : Fin ω → ℝ}
    (hg : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g (multiSectionEmbed ω v hv y))
    (i : Fin ω) :
    partialCoord i (fun w ↦ g (multiSectionEmbed ω v hv w)) y =
      partialCoord ⟨v * i.val, block_start_lt hv i.isLt⟩ g (multiSectionEmbed ω v hv y) := by
  rw [partialCoord_def, partialCoord_def]
  have hd : HasDerivAt (fun t : ℝ ↦ g (multiSectionEmbed ω v hv (y + t • Pi.single i 1)))
      (fderiv ℝ (fun w ↦ g (multiSectionEmbed ω v hv w)) y (Pi.single i 1)) 0 := by
    have hcomp0 : HasFDerivAt (fun w ↦ g (multiSectionEmbed ω v hv w))
        (fderiv ℝ (fun w ↦ g (multiSectionEmbed ω v hv w)) y) (y + (0 : ℝ) • Pi.single i 1) := by
      rw [zero_smul, add_zero]
      exact ((hg.comp y (contDiff_multiSectionEmbed ω v hv).contDiffAt).differentiableAt
        (by simp)).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ ↦ y + t • Pi.single i 1) (Pi.single i 1) 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i 1)).const_add y
      rwa [one_smul] at h1
    exact hcomp0.comp_hasDerivAt (0 : ℝ) hline
  have hembed : ∀ t : ℝ, multiSectionEmbed ω v hv (y + t • Pi.single i 1) =
      multiSectionEmbed ω v hv y + t • Pi.single ⟨v * i.val, block_start_lt hv i.isLt⟩ 1 := by
    intro t
    ext q
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [multiSectionEmbed_apply, multiSectionEmbed_apply, Pi.single_apply]
    split_ifs with hmod hq1 hq2
    · have hdiv : (⟨q.val / v, (Nat.div_lt_iff_lt_mul hv).mpr q.isLt⟩ : Fin ω) = i := by
        ext
        have hval : q.val = v * i.val := congrArg Fin.val hq1
        dsimp
        rw [hval, Nat.mul_div_cancel_left i.val hv]
      rw [hdiv]
      simp [Pi.add_apply, Pi.smul_apply]
    · have hne : (⟨q.val / v, (Nat.div_lt_iff_lt_mul hv).mpr q.isLt⟩ : Fin ω) ≠ i := by
        intro hdiv
        apply hq1
        ext
        have hval : q.val / v = i.val := congrArg Fin.val hdiv
        dsimp
        exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)).symm.trans
          (congrArg (v * ·) hval)
      simp [Pi.add_apply, Pi.smul_apply, hne]
    · exfalso
      apply hmod
      have hval : q.val = v * i.val := congrArg Fin.val hq2
      rw [hval]
      exact Nat.mul_mod_right v i.val
    · ring
  have hd2 : HasDerivAt (fun t : ℝ ↦ g (multiSectionEmbed ω v hv (y + t • Pi.single i 1)))
      (fderiv ℝ g (multiSectionEmbed ω v hv y)
        (Pi.single ⟨v * i.val, block_start_lt hv i.isLt⟩ 1)) 0 := by
    have hfn : (fun t : ℝ ↦ g (multiSectionEmbed ω v hv (y + t • Pi.single i 1))) =
        fun t ↦ g (multiSectionEmbed ω v hv y +
          t • Pi.single ⟨v * i.val, block_start_lt hv i.isLt⟩ 1) := by
      ext t
      rw [hembed]
    rw [hfn]
    have hcomp0 : HasFDerivAt g (fderiv ℝ g (multiSectionEmbed ω v hv y))
        (multiSectionEmbed ω v hv y +
          (0 : ℝ) • Pi.single ⟨v * i.val, block_start_lt hv i.isLt⟩ 1) := by
      rw [zero_smul, add_zero]
      exact (hg.differentiableAt (by simp)).hasFDerivAt
    have hline : HasDerivAt
        (fun t : ℝ ↦ multiSectionEmbed ω v hv y +
          t • Pi.single ⟨v * i.val, block_start_lt hv i.isLt⟩ 1)
        (Pi.single ⟨v * i.val, block_start_lt hv i.isLt⟩ 1) 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const
        (Pi.single ⟨v * i.val, block_start_lt hv i.isLt⟩ 1)).const_add
        (multiSectionEmbed ω v hv y)
      rwa [one_smul] at h1
    exact hcomp0.comp_hasDerivAt (0 : ℝ) hline
  exact hd.unique hd2

private theorem deriv_prefixOutputVec_section_local (ω v : ℕ) (hv : 0 < v)
    {g : (Fin (ω * v) → ℝ) → ℝ} (j : Fin ω) (y : Fin ω → ℝ) (s : ℝ)
    (hg : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g
      (multiSectionEmbed ω v hv (prefixOutputVec j y s))) :
    HasDerivAt (fun u : ℝ ↦ g (multiSectionEmbed ω v hv (prefixOutputVec j y u)))
      (partialCoord ⟨v * j.val, block_start_lt hv j.isLt⟩ g
        (multiSectionEmbed ω v hv (prefixOutputVec j y s))) s := by
  have hshift : ∀ u : ℝ, prefixOutputVec j y (s + u) =
      prefixOutputVec j y s + u • Pi.single j 1 := by
    intro u
    ext m
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hm_lt : m.val < j.val
    · rw [prefixOutputVec_lt j m hm_lt, prefixOutputVec_lt j m hm_lt]
      have hne : m ≠ j := fun h ↦ by subst h; omega
      simp [hne]
    · by_cases hm_eq : m = j
      · subst hm_eq
        rw [prefixOutputVec_self, prefixOutputVec_self]
        simp
      · have hm_gt : j.val < m.val := by
          have hne : m.val ≠ j.val := fun h ↦ hm_eq (Fin.ext h)
          omega
        rw [prefixOutputVec_gt j m hm_gt, prefixOutputVec_gt j m hm_gt]
        have hne : m ≠ j := fun h ↦ by subst h; omega
        simp [hne]
  have hd0 : HasDerivAt (fun u : ℝ ↦ g (multiSectionEmbed ω v hv (prefixOutputVec j y (s + u))))
      (partialCoord j (fun w ↦ g (multiSectionEmbed ω v hv w)) (prefixOutputVec j y s)) 0 := by
    have hfn : (fun u : ℝ ↦ g (multiSectionEmbed ω v hv (prefixOutputVec j y (s + u)))) =
        fun u ↦ g (multiSectionEmbed ω v hv (prefixOutputVec j y s + u • Pi.single j 1)) := by
      ext u
      rw [hshift]
    rw [hfn, partialCoord_def]
    have hcomp0 : HasFDerivAt (fun w ↦ g (multiSectionEmbed ω v hv w))
        (fderiv ℝ (fun w ↦ g (multiSectionEmbed ω v hv w)) (prefixOutputVec j y s))
        (prefixOutputVec j y s + (0 : ℝ) • Pi.single j 1) := by
      rw [zero_smul, add_zero]
      exact ((hg.comp (prefixOutputVec j y s)
        (contDiff_multiSectionEmbed ω v hv).contDiffAt).differentiableAt (by simp)).hasFDerivAt
    have hline : HasDerivAt (fun u : ℝ ↦ prefixOutputVec j y s + u • Pi.single j 1)
        (Pi.single j 1) 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j 1)).const_add
        (prefixOutputVec j y s)
      rwa [one_smul] at h1
    exact hcomp0.comp_hasDerivAt (0 : ℝ) hline
  rw [partialCoord_comp_multiSectionEmbed_local ω v hv hg j] at hd0
  have hd_sub := hd0.comp_of_eq s ((hasDerivAt_id s).sub_const s) (sub_self s).symm
  rw [Function.comp_def] at hd_sub
  convert hd_sub using 1
  · ext u
    simp
  · simp

/-- **Telescoping Path-Integral Gradient Lemma (`(748)`--`(765)`)**: when `p` is smooth on an open
region `Ω` containing the section path segments and satisfies
`SatisfiesMultiPascalHessian ω v hv p Ω`, the explicit integrals `B_{k, r}` (`r > 0`) satisfy
`∂B_{k, r}/∂y_i = (∂p_k/∂x_{v i + r})(Σ(y))`. -/
theorem partialCoord_multiPascalHessianB_eq_section (ω v : ℕ) (hv : 0 < v)
    {p : Fin ω → (Fin (ω * v) → ℝ) → ℝ}
    {Ω : Set (Fin (ω * v) → ℝ)} (hΩ_open : IsOpen Ω)
    (hp : ∀ k, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (p k) Ω)
    (hΩ_sec : ∀ x ∈ Ω, ∀ j : Fin ω, ∀ s ∈ Set.uIcc (0 : ℝ) (multiOutputProj ω v hv x j),
      multiSectionEmbed ω v hv (prefixOutputVec j (multiOutputProj ω v hv x) s) ∈ Ω)
    (hph : SatisfiesMultiPascalHessian ω v hv p Ω)
    (k : Fin ω) (r : Fin v) (hr : 0 < r.val)
    {x : Fin (ω * v) → ℝ} (hx : x ∈ Ω) (i : Fin ω) :
    partialCoord i (multiPascalHessianB ω v hv p k r) (multiOutputProj ω v hv x) =
      partialCoord ⟨v * i.val + r.val, by
        calc v * i.val + r.val
            < v * i.val + v := by omega
          _ = v * (i.val + 1) := by ring
          _ ≤ v * ω := Nat.mul_le_mul_left v i.isLt
          _ = ω * v := Nat.mul_comm v ω⟩ (p k)
        (multiSectionEmbed ω v hv (multiOutputProj ω v hv x)) := by
  let y : Fin ω → ℝ := multiOutputProj ω v hv x
  let g : Fin ω → (Fin ω → ℝ) → ℝ := fun q w ↦
    partialCoord ⟨v * q.val + r.val, block_offset_lt q.isLt r.isLt⟩ (p k)
      (multiSectionEmbed ω v hv w)
  have hg_on : ∀ q, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g q)
      {w : Fin ω → ℝ | multiSectionEmbed ω v hv w ∈ Ω} := fun q ↦
    (contDiffOn_partialCoord hΩ_open (hp k) _).comp (contDiff_multiSectionEmbed ω v hv).contDiffOn
      (fun _ hw ↦ hw)
  have hB_fun : multiPascalHessianB ω v hv p k r = fun z ↦
      ∑ j : Fin ω, ∫ s in (0 : ℝ)..z j, g j (prefixOutputVec j z s) := by
    ext z
    exact multiPascalHessianB_pos hv p k r hr z
  rw [hB_fun, partialCoord_def]
  have hterm_deriv : ∀ j : Fin ω,
      HasDerivAt (fun t : ℝ ↦
        ∫ s in (0 : ℝ)..((y + t • Pi.single i 1) : Fin ω → ℝ) j,
          g j (prefixOutputVec j (y + t • Pi.single i 1) s))
        (if j.val < i.val then 0
         else if j = i then g i (prefixOutputVec i y (y i))
         else g i (prefixOutputVec j y (y j)) - g i (prefixOutputVec j y 0)) 0 := by
    intro j
    by_cases hji : j.val < i.val
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hji h]
      have hconst : (fun t : ℝ ↦
          ∫ s in (0 : ℝ)..((y + t • Pi.single i 1) : Fin ω → ℝ) j,
            g j (prefixOutputVec j (y + t • Pi.single i 1) s)) =
          fun _ ↦ ∫ s in (0 : ℝ)..y j, g j (prefixOutputVec j y s) := by
        ext t
        have hne : j ≠ i := fun h ↦ by subst h; omega
        simp [hne, prefixOutputVec_add_single_of_gt hji]
      rw [hconst]
      exact hasDerivAt_const 0 _
    · by_cases hjeq : j = i
      · subst hjeq
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hji, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        have hfn : (fun t : ℝ ↦
            ∫ s in (0 : ℝ)..((y + t • Pi.single j 1) : Fin ω → ℝ) j,
              g j (prefixOutputVec j (y + t • Pi.single j 1) s)) =
            fun t ↦ ∫ s in (0 : ℝ)..(y j + t), g j (prefixOutputVec j y s) := by
          ext t
          simp [prefixOutputVec_add_single_of_eq j]
        rw [hfn]
        let U_s : Set ℝ := {s : ℝ | multiSectionEmbed ω v hv (prefixOutputVec j y s) ∈ Ω}
        have hUs_open : IsOpen U_s :=
          hΩ_open.preimage ((contDiff_multiSectionEmbed ω v hv).continuous.comp
            ((contDiff_prefixOutputVec j).continuous.comp (continuous_const.prodMk continuous_id)))
        have hcont : ContinuousOn (fun s : ℝ ↦ g j (prefixOutputVec j y s)) U_s :=
          (hg_on j).continuousOn.comp
            ((contDiff_prefixOutputVec j).continuous.comp
              (continuous_const.prodMk continuous_id)).continuousOn
            (fun _ hs ↦ hs)
        have htop_mem : y j ∈ U_s := hΩ_sec x hx j (y j) Set.right_mem_uIcc
        have hftc := intervalIntegral.integral_hasDerivAt_right
          (hcont.mono fun s hs ↦ hΩ_sec x hx j s hs).intervalIntegrable
          (ContinuousAt.stronglyMeasurableAtFilter hUs_open
            (fun s hs ↦ hcont.continuousAt (hUs_open.mem_nhds hs)) (y j) htop_mem)
          (hcont.continuousAt (hUs_open.mem_nhds htop_mem))
        have hcomp := hftc.comp_of_eq (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (y j))
          (add_zero (y j)).symm
        rw [Function.comp_def] at hcomp
        simpa using hcomp
      · have hij : i.val < j.val := by
          have hne : j.val ≠ i.val := fun h ↦ hjeq (Fin.ext h)
          omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hji, ite_eq_right_iff.mpr fun h ↦ absurd h hjeq]
        have hfn : (fun t : ℝ ↦
            ∫ s in (0 : ℝ)..((y + t • Pi.single i 1) : Fin ω → ℝ) j,
              g j (prefixOutputVec j (y + t • Pi.single i 1) s)) =
            fun t ↦ ∫ s in (0 : ℝ)..y j, g j (prefixOutputVec j y s + t • Pi.single i 1) := by
          ext t
          simp [hjeq, prefixOutputVec_add_single_of_lt hij]
        rw [hfn]
        let N : Set (ℝ × ℝ) :=
          {q | multiSectionEmbed ω v hv (prefixOutputVec j y q.2 + q.1 • Pi.single i 1) ∈ Ω}
        have hN_open : IsOpen N :=
          hΩ_open.preimage ((contDiff_multiSectionEmbed ω v hv).continuous.comp
            (((contDiff_prefixOutputVec j).continuous.comp
              (continuous_const.prodMk continuous_snd)).add
              (continuous_fst.smul continuous_const)))
        have htube : ({(0 : ℝ)} : Set ℝ) ×ˢ Set.uIcc (0 : ℝ) (y j) ⊆ N := by
          rintro ⟨t, s⟩ ⟨ht, hs⟩
          rw [Set.mem_singleton_iff] at ht
          subst ht
          simpa [N] using hΩ_sec x hx j s hs
        obtain ⟨U_t, U_s, hUt_open, hUs_open, h0_Ut, huIcc_Us, hUV_sub⟩ :=
          generalized_tube_lemma isCompact_singleton isCompact_uIcc hN_open htube
        have hφ_smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
            (Function.uncurry fun (t : ℝ) (s : ℝ) ↦
              g j (prefixOutputVec j y s + t • Pi.single i 1))
            (U_t ×ˢ U_s) :=
          (hg_on j).comp
            (((contDiff_prefixOutputVec j).comp (contDiff_const.prodMk contDiff_snd)).add
              (contDiff_fst.smul contDiff_const)).contDiffOn
            (fun q hq ↦ hUV_sub hq)
        have hparam := hasDerivAt_integral_param_single_open
          (fun t s ↦ g j (prefixOutputVec j y s + t • Pi.single i 1))
          hUt_open hUs_open (h0_Ut (Set.mem_singleton 0)) (y j) huIcc_Us hφ_smooth
        have hderiv_eq : (∫ s in (0 : ℝ)..y j,
            deriv (fun t : ℝ ↦ g j (prefixOutputVec j y s + t • Pi.single i 1)) 0) =
            g i (prefixOutputVec j y (y j)) - g i (prefixOutputVec j y 0) := by
          have hintegrand : Set.EqOn
              (fun s : ℝ ↦ deriv (fun t : ℝ ↦ g j (prefixOutputVec j y s + t • Pi.single i 1)) 0)
              (fun s : ℝ ↦ deriv (fun u : ℝ ↦ g i (prefixOutputVec j y u)) s)
              (Set.uIcc 0 (y j)) := by
            intro s hs
            dsimp only
            have hz_mem : multiSectionEmbed ω v hv (prefixOutputVec j y s) ∈ Ω :=
              hΩ_sec x hx j s hs
            have hW_open : IsOpen {w : Fin ω → ℝ | multiSectionEmbed ω v hv w ∈ Ω} :=
              hΩ_open.preimage (contDiff_multiSectionEmbed ω v hv).continuous
            have hgj_at : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g j) (prefixOutputVec j y s) :=
              (hg_on j).contDiffAt (hW_open.mem_nhds hz_mem)
            have hp_jdx_at : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
                (partialCoord ⟨v * j.val + r.val, block_offset_lt j.isLt r.isLt⟩ (p k))
                (multiSectionEmbed ω v hv (prefixOutputVec j y s)) :=
              (contDiffOn_partialCoord hΩ_open (hp k) _).contDiffAt (hΩ_open.mem_nhds hz_mem)
            have hp_idx_at : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
                (partialCoord ⟨v * i.val + r.val, block_offset_lt i.isLt r.isLt⟩ (p k))
                (multiSectionEmbed ω v hv (prefixOutputVec j y s)) :=
              (contDiffOn_partialCoord hΩ_open (hp k) _).contDiffAt (hΩ_open.mem_nhds hz_mem)
            have hd1 : deriv (fun t : ℝ ↦ g j (prefixOutputVec j y s + t • Pi.single i 1)) 0 =
                partialCoord i (g j) (prefixOutputVec j y s) := by
              rw [partialCoord_def]
              have hline : HasDerivAt (fun t : ℝ ↦ prefixOutputVec j y s + t • Pi.single i 1)
                  (Pi.single i 1) 0 := by
                have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i 1)).const_add
                  (prefixOutputVec j y s)
                rwa [one_smul] at h1
              have hfd : HasFDerivAt (g j) (fderiv ℝ (g j) (prefixOutputVec j y s))
                  (prefixOutputVec j y s + (0 : ℝ) • Pi.single i 1) := by
                rw [zero_smul, add_zero]
                exact (hgj_at.differentiableAt (by simp)).hasFDerivAt
              have hc := hfd.comp_hasDerivAt (0 : ℝ) hline
              rw [Function.comp_def] at hc
              simpa using hc.deriv
            have hd2 : deriv (fun u : ℝ ↦ g i (prefixOutputVec j y u)) s =
                partialCoord ⟨v * j.val, block_start_lt hv j.isLt⟩
                  (partialCoord ⟨v * i.val + r.val, block_offset_lt i.isLt r.isLt⟩ (p k))
                  (multiSectionEmbed ω v hv (prefixOutputVec j y s)) :=
              (deriv_prefixOutputVec_section_local ω v hv j y s hp_idx_at).deriv
            rw [hd1, hd2]
            dsimp only [g]
            rw [partialCoord_comp_multiSectionEmbed_local ω v hv hp_jdx_at i,
              ← secondPartialCoord_def, ← secondPartialCoord_def]
            have hph_pt := hph
            rw [satisfiesMultiPascalHessian_def] at hph_pt
            have hph_eq := hph_pt k _ hz_mem
              ⟨v * j.val + r.val, block_offset_lt j.isLt r.isLt⟩
              ⟨v * i.val, block_start_lt hv i.isLt⟩
            dsimp only at hph_eq
            have hmod1 : (v * j.val + r.val) % v = r.val := block_mod_eq j.val r.isLt
            have hmod2 : (v * i.val) % v = 0 := Nat.mul_mod_right v i.val
            have hdiv1 : (v * j.val + r.val) / v = j.val := block_div_eq hv r.isLt
            have hdiv2 : (v * i.val) / v = i.val := Nat.mul_div_cancel_left i.val hv
            simp only [hmod1, hmod2, add_zero, r.isLt, ↓reduceDIte, hdiv1, hdiv2,
              Nat.choose_self, Nat.cast_one, one_mul] at hph_eq
            let z₀ : Fin (ω * v) → ℝ := multiSectionEmbed ω v hv (prefixOutputVec j y s)
            obtain ⟨ρ₀, hρ₀, hball₀⟩ := Metric.nhds_basis_ball.mem_iff.mp (hΩ_open.mem_nhds hz_mem)
            obtain ⟨p_ext, hp_ext, hp_ext_eq⟩ :=
              exists_smooth_extension_from_ball z₀ hρ₀ ((hp k).mono hball₀)
            have h2p_eq : ∀ a b : Fin (ω * v),
                secondPartialCoord a b (p k) z₀ = secondPartialCoord a b p_ext z₀ := by
              intro a b
              have hev_b : partialCoord b (p k) =ᶠ[nhds z₀] partialCoord b p_ext := by
                filter_upwards [Metric.isOpen_ball.mem_nhds
                  (Metric.mem_ball_self (by positivity : 0 < ρ₀ / 4))] with w hw
                have hp_w : p k =ᶠ[nhds w] p_ext := by
                  filter_upwards [Metric.isOpen_ball.mem_nhds hw] with u hu
                  exact (hp_ext_eq u hu).symm
                rw [partialCoord_def, partialCoord_def, hp_w.fderiv_eq]
              rw [secondPartialCoord_def, secondPartialCoord_def, partialCoord_def,
                partialCoord_def, hev_b.fderiv_eq]
            rw [h2p_eq, partialCoord_comm hp_ext, ← h2p_eq]
            exact hph_eq
          rw [intervalIntegral.integral_congr hintegrand]
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun u : ℝ ↦ g i (prefixOutputVec j y u))
            (fun s hs ↦ by
              have hz_mem : multiSectionEmbed ω v hv (prefixOutputVec j y s) ∈ Ω :=
                hΩ_sec x hx j s hs
              have hp_idx_at : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
                  (partialCoord ⟨v * i.val + r.val, block_offset_lt i.isLt r.isLt⟩ (p k))
                  (multiSectionEmbed ω v hv (prefixOutputVec j y s)) :=
                (contDiffOn_partialCoord hΩ_open (hp k) _).contDiffAt (hΩ_open.mem_nhds hz_mem)
              have hd := deriv_prefixOutputVec_section_local ω v hv j y s hp_idx_at
              simpa only [g, hd.deriv] using hd)
            ?_
          have hcont_d : ContinuousOn (deriv fun u : ℝ ↦ g i (prefixOutputVec j y u))
              (Set.uIcc 0 (y j)) := by
            have heq_d : Set.EqOn (deriv fun u : ℝ ↦ g i (prefixOutputVec j y u))
                (fun s ↦ partialCoord ⟨v * j.val, block_start_lt hv j.isLt⟩
                  (partialCoord ⟨v * i.val + r.val, block_offset_lt i.isLt r.isLt⟩ (p k))
                  (multiSectionEmbed ω v hv (prefixOutputVec j y s)))
                (Set.uIcc 0 (y j)) := by
              intro s hs
              have hz_mem : multiSectionEmbed ω v hv (prefixOutputVec j y s) ∈ Ω :=
                hΩ_sec x hx j s hs
              have hp_idx_at : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
                  (partialCoord ⟨v * i.val + r.val, block_offset_lt i.isLt r.isLt⟩ (p k))
                  (multiSectionEmbed ω v hv (prefixOutputVec j y s)) :=
                (contDiffOn_partialCoord hΩ_open (hp k) _).contDiffAt (hΩ_open.mem_nhds hz_mem)
              exact (deriv_prefixOutputVec_section_local ω v hv j y s hp_idx_at).deriv
            refine ContinuousOn.congr ?_ heq_d
            exact (contDiffOn_partialCoord hΩ_open
              (contDiffOn_partialCoord hΩ_open (hp k) _) _).continuousOn.comp
              ((contDiff_multiSectionEmbed ω v hv).continuous.comp
                ((contDiff_prefixOutputVec j).continuous.comp
                  (continuous_const.prodMk continuous_id))).continuousOn
              (fun s hs ↦ hΩ_sec x hx j s hs)
          exact hcont_d.intervalIntegrable
        rwa [hderiv_eq] at hparam
  have hsum_deriv := HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm_deriv j
  have hB_deriv : HasDerivAt
      (fun t : ℝ ↦ ∑ j : Fin ω,
        ∫ s in (0 : ℝ)..((y + t • Pi.single i 1) : Fin ω → ℝ) j,
          g j (prefixOutputVec j (y + t • Pi.single i 1) s))
      (fderiv ℝ (fun z : Fin ω → ℝ ↦ ∑ j : Fin ω,
        ∫ s in (0 : ℝ)..z j, g j (prefixOutputVec j z s)) y (Pi.single i 1)) 0 := by
    have hy_img : y ∈ multiOutputProj ω v hv '' Ω := ⟨x, hx, rfl⟩
    have hB_at : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (multiPascalHessianB ω v hv p k r) y := by
      have hopen_img : IsOpen (multiOutputProj ω v hv '' Ω) := by
        rw [isOpen_iff_mem_nhds]
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨ρz, hρz, hballz, _⟩ := exists_ball_prefixOutputVec_mem hv hΩ_open hΩ_sec hz
        refine Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρz)) ?_
        intro w hw
        refine ⟨multiSectionEmbed ω v hv w, hballz ?_, multiOutputProj_multiSectionEmbed hv w⟩
        rw [Metric.mem_ball, dist_pi_lt_iff hρz] at hw ⊢
        intro q
        rw [multiSectionEmbed_apply, multiSectionEmbed_apply]
        split_ifs with hmod
        · simpa using hw _
        · rw [Real.dist_eq, sub_self, abs_zero]
          exact hρz
      exact (contDiffOn_multiPascalHessianB ω v hv hΩ_open hp hΩ_sec k r).contDiffAt
        (hopen_img.mem_nhds hy_img)
    have hline : HasDerivAt (fun t : ℝ ↦ y + t • Pi.single i 1) (Pi.single i 1) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i 1)).const_add y)
    have hfd : HasFDerivAt (multiPascalHessianB ω v hv p k r)
        (fderiv ℝ (multiPascalHessianB ω v hv p k r) y) (y + (0 : ℝ) • Pi.single i 1) := by
      rw [zero_smul, add_zero]
      exact (hB_at.differentiableAt (by simp)).hasFDerivAt
    have hcomp := hfd.comp_hasDerivAt (0 : ℝ) hline
    rw [hB_fun] at hcomp
    change HasDerivAt (fun t : ℝ ↦ ∑ j : Fin ω,
      ∫ s in (0 : ℝ)..((y + t • Pi.single i 1) : Fin ω → ℝ) j,
        g j (prefixOutputVec j (y + t • Pi.single i 1) s)) _ 0 at hcomp
    simpa using hcomp
  rw [hB_deriv.unique hsum_deriv]
  have hω_pos : 0 < ω := Fin.pos i
  let f : ℕ → ℝ := fun m ↦
    if hm : m < ω then g i (prefixOutputVec ⟨m, hm⟩ y (y ⟨m, hm⟩)) else 0
  have hsum_eq :
      (∑ j : Fin ω,
        if j.val < i.val then 0
        else if j = i then g i (prefixOutputVec i y (y i))
        else g i (prefixOutputVec j y (y j)) - g i (prefixOutputVec j y 0)) =
      ∑ m ∈ Finset.Ico i.val ω,
        (if m = i.val then f i.val else f m - f (m - 1)) := by
    have hbij :
        (∑ j : Fin ω,
          if j.val < i.val then 0
          else if j = i then g i (prefixOutputVec i y (y i))
          else g i (prefixOutputVec j y (y j)) - g i (prefixOutputVec j y 0)) =
        ∑ m ∈ Finset.range ω,
          (if m < i.val then 0 else if m = i.val then f i.val else f m - f (m - 1)) := by
      refine Finset.sum_bij (fun j _ ↦ j.val)
        (fun j _ ↦ Finset.mem_range.mpr j.isLt)
        (fun j₁ _ j₂ _ h ↦ Fin.ext h)
        (fun m hm ↦ ⟨⟨m, Finset.mem_range.mp hm⟩, Finset.mem_univ _, rfl⟩) ?_
      intro j _
      by_cases hji : j.val < i.val
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hji h,
          ite_eq_left_iff.mpr fun h ↦ absurd hji h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hji,
          ite_eq_right_iff.mpr fun h ↦ absurd h hji]
        by_cases hjeq : j = i
        · subst hjeq
          rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          dsimp [f]
          simp only [j.isLt, ↓reduceIte]
        · have hjval_ne : j.val ≠ i.val := fun h ↦ hjeq (Fin.ext h)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjeq,
            ite_eq_right_iff.mpr fun h ↦ absurd h hjval_ne]
          have hj_pos : 0 < j.val := by omega
          obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj_pos)
          have hm_lt : m < ω := by have := j.isLt; omega
          have hj_fin : j = ⟨m + 1, by omega⟩ := Fin.ext hm_eq
          dsimp [f]
          simp only [j.isLt, show j.val - 1 < ω by omega, ↓reduceDIte]
          congr 1
          have hsub_fin : (⟨j.val - 1, by omega⟩ : Fin ω) = ⟨m, hm_lt⟩ := by
            ext
            dsimp
            omega
          rw [hsub_fin, hj_fin, prefixOutputVec_succ_zero]
    rw [hbij, Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le i.val) i.isLt.le]
    have hzero_bot :
        (∑ m ∈ Finset.Ico 0 i.val,
          if m < i.val then 0 else if m = i.val then f i.val else f m - f (m - 1)) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      exact ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Ico.mp hm).2 h
    rw [hzero_bot, zero_add]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    exact ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_Ico.mp hm).1 (Nat.not_le.mpr h)
  rw [hsum_eq, Finset.sum_eq_sum_Ico_succ_bot (by omega : i.val < ω),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have htail :
      (∑ m ∈ Finset.Ico (i.val + 1) ω, (if m = i.val then f i.val else f m - f (m - 1))) =
      ∑ k ∈ Finset.range (ω - (i.val + 1)), (f (i.val + 1 + k) - f (i.val + k)) := by
    rw [Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ite_eq_right_iff.mpr (by omega)]
    have hsub : i.val + 1 + k - 1 = i.val + k := by omega
    rw [hsub]
  rw [htail]
  simp only [Nat.add_assoc, Nat.add_comm 1, Finset.sum_range_sub (fun k ↦ f (i.val + k)),
    Nat.add_zero, add_sub_cancel]
  have htop_idx : i.val + (ω - (i.val + 1)) = ω - 1 := by omega
  rw [htop_idx]
  dsimp [f, g]
  simp only [Nat.sub_lt hω_pos Nat.one_pos, ↓reduceDIte, prefixOutputVec_last_self hω_pos y]
  rfl

/-! ### Theorem 3 (`thm:PHm`): Sufficiency and Equivalence -/

private theorem multiTotalDerivOp_eq_zero_on_section {ω v : ℕ} (hv : 0 < v)
    (g : (Fin (ω * v) → ℝ) → ℝ) (y : Fin ω → ℝ) :
    multiTotalDerivOp ω v g (multiSectionEmbed ω v hv y) = 0 := by
  rw [multiTotalDerivOp_def]
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
  have hmod : (v * a.val + l.val + 1) % v ≠ 0 := by
    have h2 : v * a.val + l.val + 1 = v * a.val + (l.val + 1) := by omega
    rw [h2, block_mod_eq a.val (by omega)]
    omega
  rw [multiSectionEmbed_of_mod_ne_zero hv y hmod, zero_mul]

private theorem iterMultiTotalDeriv_eq_zero_on_section {ω v m : ℕ} (hv : 0 < v) (hm : 0 < m)
    (g : (Fin (ω * v) → ℝ) → ℝ) (y : Fin ω → ℝ) :
    iterMultiTotalDeriv ω v m g (multiSectionEmbed ω v hv y) = 0 := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  rw [iterMultiTotalDeriv_succ]
  exact multiTotalDerivOp_eq_zero_on_section hv _ y

private lemma partialCoord_sub_at {n : ℕ} {g₁ g₂ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hg₁ : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g₁ x)
    (hg₂ : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g₂ x) (i : Fin n) :
    partialCoord i (fun y ↦ g₁ y - g₂ y) x = partialCoord i g₁ x - partialCoord i g₂ x := by
  rw [partialCoord_def, partialCoord_def, partialCoord_def]
  change fderiv ℝ (g₁ - g₂) x (Pi.single i 1) = _
  rw [fderiv_sub (hg₁.differentiableAt (by simp)) (hg₂.differentiableAt (by simp)),
    sub_apply]

private lemma secondPartialCoord_sub_on {n : ℕ} {g₁ g₂ : (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U)
    (hg₁ : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g₁ U)
    (hg₂ : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g₂ U)
    {x : Fin n → ℝ} (hx : x ∈ U) (i j : Fin n) :
    secondPartialCoord i j (fun y ↦ g₁ y - g₂ y) x =
      secondPartialCoord i j g₁ x - secondPartialCoord i j g₂ x := by
  have hev : partialCoord j (fun y ↦ g₁ y - g₂ y) =ᶠ[nhds x]
      fun y ↦ partialCoord j g₁ y - partialCoord j g₂ y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact partialCoord_sub_at (hg₁.contDiffAt (hU.mem_nhds hy))
      (hg₂.contDiffAt (hU.mem_nhds hy)) j
  have hd1 : DifferentiableAt ℝ (partialCoord j g₁) x :=
    ((contDiffOn_partialCoord hU hg₁ j).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ (partialCoord j g₂) x :=
    ((contDiffOn_partialCoord hU hg₂ j).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  rw [secondPartialCoord_def, partialCoord_def, hev.fderiv_eq, secondPartialCoord_def,
    secondPartialCoord_def, partialCoord_def, partialCoord_def]
  change fderiv ℝ (partialCoord j g₁ - partialCoord j g₂) x (Pi.single i 1) = _
  rw [fderiv_sub hd1 hd2, sub_apply]

private lemma const_of_hasDerivAt_zero_Icc {φ : ℝ → ℝ}
    (hφ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ 0 t) :
    φ 1 = φ 0 := by
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ by rw [Set.uIcc_of_le zero_le_one] at ht; exact hφ t ht) intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hint
  linarith

/-- **Explicit Multi-Output FMS Reconstruction (`thm:PHm`)**: on a smooth open region `Ω ⊆ ℝ^{ω v}`
closed under fiberwise line segments to `Σ` and section path-integral segments, if `p` satisfies
`SatisfiesMultiPascalHessian ω v hv p Ω`, then `B_{k, r} = multiPascalHessianB ω v hv p k r` are
`C^∞` on `multiOutputProj ω v hv '' Ω` and explicitly reconstruct
`p_k(x) = ∑_{r=0}^{v-1} D^r B_{k, r}(y)`. -/
theorem multiPascalHessian_decomposition_eq (ω v : ℕ) (hv : 0 < v)
    {p : Fin ω → (Fin (ω * v) → ℝ) → ℝ}
    {Ω : Set (Fin (ω * v) → ℝ)} (hΩ_open : IsOpen Ω)
    (hp : ∀ k, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (p k) Ω)
    (hΩ_fiber : ∀ x ∈ Ω, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      multiSectionEmbed ω v hv (multiOutputProj ω v hv x) +
        t • (x - multiSectionEmbed ω v hv (multiOutputProj ω v hv x)) ∈ Ω)
    (hΩ_sec : ∀ x ∈ Ω, ∀ j : Fin ω, ∀ s ∈ Set.uIcc (0 : ℝ) (multiOutputProj ω v hv x j),
      multiSectionEmbed ω v hv (prefixOutputVec j (multiOutputProj ω v hv x) s) ∈ Ω)
    (hph : SatisfiesMultiPascalHessian ω v hv p Ω) :
    (∀ k r, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (multiPascalHessianB ω v hv p k r)
      (multiOutputProj ω v hv '' Ω)) ∧
    (∀ k, ∀ x ∈ Ω, p k x = ∑ r : Fin v,
      iterMultiTotalDeriv ω v r.val
        (fun w ↦ multiPascalHessianB ω v hv p k r (multiOutputProj ω v hv w)) x) := by
  let B : Fin ω → Fin v → (Fin ω → ℝ) → ℝ := fun k r ↦ multiPascalHessianB ω v hv p k r
  have hB_on : ∀ k r, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (B k r)
      (multiOutputProj ω v hv '' Ω) :=
    fun k r ↦ contDiffOn_multiPascalHessianB ω v hv hΩ_open hp hΩ_sec k r
  refine ⟨hB_on, fun k x hx ↦ ?_⟩
  let y₀ : Fin ω → ℝ := multiOutputProj ω v hv x
  obtain ⟨ρ, hρ, hball_sec, _⟩ := exists_ball_prefixOutputVec_mem hv hΩ_open hΩ_sec hx
  have hball_img : Metric.ball y₀ ρ ⊆ multiOutputProj ω v hv '' Ω := by
    intro w hw
    refine ⟨multiSectionEmbed ω v hv w, hball_sec ?_, multiOutputProj_multiSectionEmbed hv w⟩
    rw [Metric.mem_ball, dist_pi_lt_iff hρ] at hw ⊢
    intro q
    rw [multiSectionEmbed_apply, multiSectionEmbed_apply]
    split_ifs with hmod
    · simpa [y₀] using hw _
    · rw [Real.dist_eq, sub_self, abs_zero]
      exact hρ
  choose B_ext hB_ext_smooth hB_ext_eq using fun (kr : Fin ω × Fin v) ↦
    exists_smooth_extension_from_ball y₀ hρ ((hB_on kr.1 kr.2).mono hball_img)
  let V : Set (Fin (ω * v) → ℝ) := Ω ∩ multiOutputProj ω v hv ⁻¹' Metric.ball y₀ (ρ / 4)
  have hV_open : IsOpen V :=
    hΩ_open.inter ((contDiff_multiOutputProj ω v hv).continuous.isOpen_preimage
      (Metric.ball y₀ (ρ / 4)) Metric.isOpen_ball)
  have hV_sub : V ⊆ Ω := fun _ h ↦ h.1
  have hB_nhds : ∀ (k' : Fin ω) (r : Fin v) {z : Fin (ω * v) → ℝ}, z ∈ V →
      (fun w ↦ B k' r (multiOutputProj ω v hv w)) =ᶠ[nhds z]
        fun w ↦ B_ext (k', r) (multiOutputProj ω v hv w) := by
    intro k' r z hz
    have hpre : multiOutputProj ω v hv ⁻¹' Metric.ball y₀ (ρ / 4) ∈ nhds z :=
      ((contDiff_multiOutputProj ω v hv).continuous.isOpen_preimage
        (Metric.ball y₀ (ρ / 4)) Metric.isOpen_ball).mem_nhds hz.2
    filter_upwards [hpre] with w hw
    exact (hB_ext_eq (k', r) (multiOutputProj ω v hv w) hw).symm
  let q_ext : Fin ω → (Fin (ω * v) → ℝ) → ℝ := fun k' z ↦
    p k' z - ∑ r : Fin v,
      iterMultiTotalDeriv ω v r.val (fun w ↦ B_ext (k', r) (multiOutputProj ω v hv w)) z
  have hq_smooth : ∀ k', ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (q_ext k') V := fun k' ↦
    ((hp k').mono hV_sub).sub (ContDiffOn.sum fun r _ ↦
      (contDiff_iterMultiTotalDeriv ω v r.val
        ((hB_ext_smooth (k', r)).comp (contDiff_multiOutputProj ω v hv))).contDiffOn)
  have hq_sec : q_ext k (multiSectionEmbed ω v hv y₀) = 0 := by
    dsimp only [q_ext]
    rw [Finset.sum_eq_single ⟨0, hv⟩]
    · rw [iterMultiTotalDeriv_zero, multiOutputProj_multiSectionEmbed,
        hB_ext_eq (k, ⟨0, hv⟩) y₀ (Metric.mem_ball_self (by positivity))]
      dsimp only [B]
      rw [multiPascalHessianB_zero, sub_self]
    · intro r _ hr_ne
      have hr_pos : 0 < r.val := Nat.pos_of_ne_zero fun h ↦ hr_ne (Fin.ext h)
      exact iterMultiTotalDeriv_eq_zero_on_section hv hr_pos _ y₀
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  have hq_deriv_sec : ∀ z ∈ V,
      ∀ (i : Fin ω) (r : Fin v), 0 < r.val →
      partialCoord ⟨v * i.val + r.val, block_offset_lt i.isLt r.isLt⟩ (q_ext k)
        (multiSectionEmbed ω v hv (multiOutputProj ω v hv z)) = 0 := by
    intro z hz i r hr_pos
    let yz : Fin ω → ℝ := multiOutputProj ω v hv z
    let idx : Fin (ω * v) := ⟨v * i.val + r.val, block_offset_lt i.isLt r.isLt⟩
    have hidx_mod : idx.val % v = r.val := block_mod_eq i.val r.isLt
    have hidx_div : idx.val / v = i.val := block_div_eq hv r.isLt
    have hsec_V : multiSectionEmbed ω v hv yz ∈ V := by
      have hsec_Ω : multiSectionEmbed ω v hv yz ∈ Ω := by
        simpa [yz] using hΩ_fiber z hz.1 0 (Set.left_mem_Icc.mpr zero_le_one)
      refine ⟨hsec_Ω, ?_⟩
      rw [Set.mem_preimage, multiOutputProj_multiSectionEmbed]
      exact hz.2
    have hq_fun : q_ext k = fun w ↦ p k w - ∑ m : Fin v,
        iterMultiTotalDeriv ω v m.val (fun u ↦ B_ext (k, m) (multiOutputProj ω v hv u)) w := rfl
    have hp_fd : HasFDerivAt (p k) (fderiv ℝ (p k) (multiSectionEmbed ω v hv yz))
        (multiSectionEmbed ω v hv yz) :=
      (((hp k).contDiffAt (hΩ_open.mem_nhds hsec_V.1)).differentiableAt (by simp)).hasFDerivAt
    have hsum_fd : HasFDerivAt
        (fun u ↦ ∑ m : Fin v,
          iterMultiTotalDeriv ω v m.val (fun w ↦ B_ext (k, m) (multiOutputProj ω v hv w)) u)
        (∑ m : Fin v,
          fderiv ℝ (iterMultiTotalDeriv ω v m.val
            (fun w ↦ B_ext (k, m) (multiOutputProj ω v hv w))) (multiSectionEmbed ω v hv yz))
        (multiSectionEmbed ω v hv yz) :=
      HasFDerivAt.fun_sum fun m _ ↦
        ((contDiff_iterMultiTotalDeriv ω v m.val
          ((hB_ext_smooth (k, m)).comp
            (contDiff_multiOutputProj ω v hv))).contDiffAt.differentiableAt
          (by simp)).hasFDerivAt
    rw [hq_fun, partialCoord_def, (hp_fd.fun_sub hsum_fd).fderiv, sub_apply,
      sum_apply, ← partialCoord_def]
    simp_rw [← partialCoord_def]
    have hsum_m :
        (∑ m : Fin v,
          partialCoord idx
            (iterMultiTotalDeriv ω v m.val (fun u ↦ B_ext (k, m) (multiOutputProj ω v hv u)))
            (multiSectionEmbed ω v hv yz)) =
        partialCoord i (B k r) yz := by
      rw [Finset.sum_eq_single r]
      · rw [partialCoord_iterMultiTotalDeriv ω v hv r.val
          (hB_ext_smooth (k, r)) idx (multiSectionEmbed ω v hv yz),
          hidx_mod, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
          Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, iterMultiTotalDeriv_zero,
          multiOutputProj_multiSectionEmbed]
        have hev_r : B_ext (k, r) =ᶠ[nhds yz] B k r := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hz.2] with w hw
          exact hB_ext_eq (k, r) w hw
        rw [partialCoord_def, partialCoord_def, hev_r.fderiv_eq]
        congr 1
        ext m
        simp [hidx_div]
      · intro m _ hm_ne
        rw [partialCoord_iterMultiTotalDeriv ω v hv m.val
          (hB_ext_smooth (k, m)) idx (multiSectionEmbed ω v hv yz),
          hidx_mod]
        split_ifs with hle
        · have hlt : r.val < m.val := by
            have hne : m.val ≠ r.val := fun h ↦ hm_ne (Fin.ext h)
            omega
          rw [iterMultiTotalDeriv_eq_zero_on_section hv (by omega) _ yz, mul_zero]
        · rfl
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    rw [hsum_m, sub_eq_zero]
    exact (partialCoord_multiPascalHessianB_eq_section ω v hv hΩ_open hp hΩ_sec hph k r hr_pos
      hz.1 i).symm
  have hq_ph : SatisfiesMultiPascalHessian ω v hv q_ext V := by
    rw [satisfiesMultiPascalHessian_def] at hph ⊢
    intro k' z hz i j
    have hq_fun : q_ext k' = fun w ↦ p k' w - ∑ r : Fin v,
        iterMultiTotalDeriv ω v r.val (fun u ↦ B_ext (k', r) (multiOutputProj ω v hv u)) w := rfl
    rw [hq_fun]
    have h1 := hph k' z hz.1 i j
    have hph_B : SatisfiesMultiPascalHessian ω v hv
        (fun a w ↦ ∑ r : Fin v,
          iterMultiTotalDeriv ω v r.val
            (fun u ↦ B_ext (a, r) (multiOutputProj ω v hv u)) w) V := by
      have hfms_ext : IsFullyMeasuredMultiOutput ω v hv
          (fun a w ↦ ∑ r : Fin v,
            iterMultiTotalDeriv ω v r.val
              (fun u ↦ B_ext (a, r) (multiOutputProj ω v hv u)) w) V := by
        rw [isFullyMeasuredMultiOutput_def]
        exact ⟨fun a r ↦ B_ext (a, r), fun a r ↦ (hB_ext_smooth (a, r)).contDiffOn,
          fun _ _ _ ↦ rfl⟩
      exact satisfiesMultiPascalHessian_of_fms ω v hv hfms_ext hV_open
    rw [satisfiesMultiPascalHessian_def] at hph_B
    have h2 := hph_B k' z hz i j
    dsimp only at h1 h2 ⊢
    have hp_on_V : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (p k') V := (hp k').mono hV_sub
    have hsum_on_V : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun w ↦ ∑ r : Fin v,
          iterMultiTotalDeriv ω v r.val (fun u ↦ B_ext (k', r) (multiOutputProj ω v hv u)) w) V :=
      (ContDiff.sum fun r _ ↦ contDiff_iterMultiTotalDeriv ω v r.val
        ((hB_ext_smooth (k', r)).comp (contDiff_multiOutputProj ω v hv))).contDiffOn
    by_cases hlt : i.val % v + j.val % v < v
    · simp only [hlt, ↓reduceDIte] at h1 h2 ⊢
      rw [secondPartialCoord_sub_on hV_open hp_on_V hsum_on_V hz,
        secondPartialCoord_sub_on hV_open hp_on_V hsum_on_V hz,
        h1, h2, ← mul_sub]
    · simp only [hlt, ↓reduceDIte] at h1 h2 ⊢
      rw [secondPartialCoord_sub_on hV_open hp_on_V hsum_on_V hz,
        h1, h2, sub_self]
  have hdesc : ∀ s : ℕ, ∀ z ∈ V,
      ∀ (i : Fin ω) (r : Fin v), 0 < r.val → v - s ≤ r.val →
      partialCoord ⟨v * i.val + r.val, block_offset_lt i.isLt r.isLt⟩ (q_ext k) z = 0 := by
    intro s
    induction s with
    | zero =>
      intro z _ i r _ hr_ge
      have := r.isLt
      omega
    | succ s ih =>
      intro z hz i r hr_pos hr_ge
      by_cases hr_prev : v - s ≤ r.val
      · exact ih z hz i r hr_pos hr_prev
      · let yz := multiOutputProj ω v hv z
        let zSec := multiSectionEmbed ω v hv yz
        let idx : Fin (ω * v) := ⟨v * i.val + r.val, block_offset_lt i.isLt r.isLt⟩
        let φ : ℝ → ℝ := fun t ↦ partialCoord idx (q_ext k) (zSec + t • (z - zSec))
        have hproj_zt : ∀ t : ℝ, multiOutputProj ω v hv (zSec + t • (z - zSec)) = yz := by
          intro t
          ext a
          dsimp [zSec, yz]
          rw [multiOutputProj_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            multiSectionEmbed_blockStart, Pi.sub_apply, multiSectionEmbed_blockStart,
            multiOutputProj_apply]
          ring
        have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ 0 t := by
          intro t ht
          let zt := zSec + t • (z - zSec)
          have hzt_Ω : zt ∈ Ω := hΩ_fiber z hz.1 t ht
          have hzt_V : zt ∈ V := ⟨hzt_Ω, by
            rw [Set.mem_preimage, hproj_zt t]
            exact hz.2⟩
          have hchain : HasDerivAt φ
              (fderiv ℝ (partialCoord idx (q_ext k)) zt (z - zSec)) t := by
            have hcomp := (((contDiffOn_partialCoord hV_open (hq_smooth k) idx).contDiffAt
              (hV_open.mem_nhds hzt_V)).differentiableAt
              (by simp)).hasFDerivAt.comp_hasDerivAt t
              (((hasDerivAt_id t).smul_const (z - zSec)).const_add zSec)
            change HasDerivAt φ _ t at hcomp
            simpa [zt] using hcomp
          have hvec : z - zSec = ∑ j : Fin (ω * v), (z j - zSec j) • Pi.single j 1 := by
            ext m
            simp [Finset.sum_apply, Pi.single_apply]
          have hzero : fderiv ℝ (partialCoord idx (q_ext k)) zt (z - zSec) = 0 := by
            rw [hvec, map_sum]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            rw [map_smul, smul_eq_mul, ← partialCoord_def, ← secondPartialCoord_def]
            by_cases hj_mod : j.val % v = 0
            · let b : Fin ω := ⟨j.val / v, (Nat.div_lt_iff_lt_mul hv).mpr j.isLt⟩
              have hj_eq : j = ⟨v * b.val, block_start_lt hv b.isLt⟩ := by
                ext
                exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hj_mod)).symm
              have hz_diff : z j - zSec j = 0 := by
                dsimp [zSec, yz]
                rw [hj_eq, multiSectionEmbed_blockStart, multiOutputProj_apply, sub_self]
              rw [hz_diff, zero_mul]
            · have hj_pos : 0 < j.val % v := Nat.pos_of_ne_zero hj_mod
              have hph_pt := hq_ph
              rw [satisfiesMultiPascalHessian_def] at hph_pt
              have hph_eq := hph_pt k zt hzt_V j idx
              dsimp only at hph_eq
              have hidx_mod : idx.val % v = r.val := block_mod_eq i.val r.isLt
              have hidx_div : idx.val / v = i.val := block_div_eq hv r.isLt
              by_cases hsum_lt : j.val % v + r.val < v
              · have hsum_lt' : j.val % v + idx.val % v < v := by omega
                simp only [hsum_lt', ↓reduceDIte] at hph_eq
                let r₁ : Fin v := ⟨j.val % v + r.val, hsum_lt⟩
                have hr₁_pos : 0 < r₁.val := by dsimp [r₁]; omega
                have hr₁_ge : v - s ≤ r₁.val := by dsimp [r₁]; omega
                have hvanish_nhds : partialCoord
                    ⟨v * i.val + r₁.val, block_offset_lt i.isLt r₁.isLt⟩ (q_ext k) =ᶠ[nhds zt]
                    fun _ ↦ 0 := by
                  filter_upwards [hV_open.mem_nhds hzt_V] with w hw
                  exact ih w hw i r₁ hr₁_pos hr₁_ge
                have hsec0 : secondPartialCoord
                    ⟨v * (j.val / v), block_start_lt hv ((Nat.div_lt_iff_lt_mul hv).mpr j.isLt)⟩
                    ⟨v * i.val + r₁.val, block_offset_lt i.isLt r₁.isLt⟩ (q_ext k) zt = 0 := by
                  have h0 : (fun _ : Fin (ω * v) → ℝ ↦ (0 : ℝ)) = Function.const _ 0 := rfl
                  rw [secondPartialCoord_def, partialCoord_def, hvanish_nhds.fderiv_eq,
                    h0, fderiv_const]
                  rfl
                have hidx_eq : (⟨v * (idx.val / v) + (j.val % v + idx.val % v),
                    block_offset_lt ((Nat.div_lt_iff_lt_mul hv).mpr idx.isLt) hsum_lt'⟩ :
                    Fin (ω * v)) =
                    ⟨v * i.val + r₁.val, block_offset_lt i.isLt r₁.isLt⟩ := by
                  ext
                  dsimp [r₁]
                  rw [hidx_div, hidx_mod]
                rw [hph_eq, hidx_eq, hsec0, mul_zero, mul_zero]
              · have hsum_nlt' : ¬ j.val % v + idx.val % v < v := by omega
                simp only [hsum_nlt', ↓reduceDIte] at hph_eq
                rw [hph_eq, mul_zero]
          rwa [hzero] at hchain
        have hφ_const : φ 1 = φ 0 := const_of_hasDerivAt_zero_Icc hφ_deriv
        have hφ1 : φ 1 = partialCoord idx (q_ext k) z := by
          dsimp [φ]
          congr 1
          ext m
          simp
        have hφ0 : φ 0 = 0 := by
          dsimp [φ]
          rw [zero_smul, add_zero]
          exact hq_deriv_sec z hz i r hr_pos
        rw [← hφ1, hφ_const, hφ0]
  have hx_V : x ∈ V := ⟨hx, by
    rw [Set.mem_preimage]
    exact Metric.mem_ball_self (by positivity)⟩
  let zSec₀ := multiSectionEmbed ω v hv y₀
  let ψ : ℝ → ℝ := fun t ↦ q_ext k (zSec₀ + t • (x - zSec₀))
  have hproj_xt : ∀ t : ℝ, multiOutputProj ω v hv (zSec₀ + t • (x - zSec₀)) = y₀ := by
    intro t
    ext a
    dsimp [zSec₀, y₀]
    rw [multiOutputProj_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      multiSectionEmbed_blockStart, Pi.sub_apply, multiSectionEmbed_blockStart,
      multiOutputProj_apply]
    ring
  have hψ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ 0 t := by
    intro t ht
    let xt := zSec₀ + t • (x - zSec₀)
    have hxt_Ω : xt ∈ Ω := hΩ_fiber x hx t ht
    have hxt_V : xt ∈ V := ⟨hxt_Ω, by
      rw [Set.mem_preimage, hproj_xt t]
      exact Metric.mem_ball_self (by positivity)⟩
    have hchain : HasDerivAt ψ (fderiv ℝ (q_ext k) xt (x - zSec₀)) t := by
      have hcomp := (((hq_smooth k).contDiffAt (hV_open.mem_nhds hxt_V)).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt t
        (((hasDerivAt_id t).smul_const (x - zSec₀)).const_add zSec₀)
      change HasDerivAt ψ _ t at hcomp
      simpa [xt] using hcomp
    have hvec : x - zSec₀ = ∑ j : Fin (ω * v), (x j - zSec₀ j) • Pi.single j 1 := by
      ext m
      simp [Finset.sum_apply, Pi.single_apply]
    have hzero : fderiv ℝ (q_ext k) xt (x - zSec₀) = 0 := by
      rw [hvec, map_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul, ← partialCoord_def]
      by_cases hj_mod : j.val % v = 0
      · let b : Fin ω := ⟨j.val / v, (Nat.div_lt_iff_lt_mul hv).mpr j.isLt⟩
        have hj_eq : j = ⟨v * b.val, block_start_lt hv b.isLt⟩ := by
          ext
          exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hj_mod)).symm
        have hx_diff : x j - zSec₀ j = 0 := by
          dsimp [zSec₀, y₀]
          rw [hj_eq, multiSectionEmbed_blockStart, multiOutputProj_apply, sub_self]
        rw [hx_diff, zero_mul]
      · have hj_pos : 0 < j.val % v := Nat.pos_of_ne_zero hj_mod
        let b : Fin ω := ⟨j.val / v, (Nat.div_lt_iff_lt_mul hv).mpr j.isLt⟩
        let r : Fin v := ⟨j.val % v, Nat.mod_lt j.val hv⟩
        have hj_eq : j = ⟨v * b.val + r.val, block_offset_lt b.isLt r.isLt⟩ := by
          ext
          dsimp [b, r]
          exact (Nat.div_add_mod j.val v).symm
        have hr_pos : 0 < r.val := hj_pos
        have hq_zero : partialCoord j (q_ext k) xt = 0 := by
          rw [hj_eq]
          exact hdesc v xt hxt_V b r hr_pos (by omega)
        rw [hq_zero, mul_zero]
    rwa [hzero] at hchain
  have hψ_const : ψ 1 = ψ 0 := const_of_hasDerivAt_zero_Icc hψ_deriv
  have hψ1 : ψ 1 = q_ext k x := by
    dsimp [ψ]
    congr 1
    ext m
    simp
  have hψ0 : ψ 0 = 0 := by
    dsimp [ψ]
    rw [zero_smul, add_zero]
    exact hq_sec
  have hqx_zero : q_ext k x = 0 := by
    rw [← hψ1, hψ_const, hψ0]
  have hqx_sub : p k x - ∑ r : Fin v,
      iterMultiTotalDeriv ω v r.val (fun w ↦ B_ext (k, r) (multiOutputProj ω v hv w)) x = 0 :=
    hqx_zero
  rw [sub_eq_zero.mp hqx_sub]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  exact (iterMultiTotalDeriv_congr_eventuallyEq r.val (hB_nhds k r hx_V)).eq_of_nhds.symm

/-- **Theorem 3 (`thm:PHm`)**: on a smooth open region `Ω ⊆ ℝ^{ω v}` closed under fiberwise line
segments to the section `Σ` and section path-integral segments, a smooth multi-output system admits
the high-order fully measured form (`FMS-MO`) if and only if it satisfies the multi-output
Pascal--Hessian condition (`PH:MO`), in which case `B_{k, r} = multiPascalHessianB ω v hv p k r`
explicitly realizes `p`. -/
theorem thm_multiPascalHessian_iff_multiFullyMeasured (ω v : ℕ) (hv : 0 < v)
    {p : Fin ω → (Fin (ω * v) → ℝ) → ℝ}
    {Ω : Set (Fin (ω * v) → ℝ)} (hΩ_open : IsOpen Ω)
    (hp : ∀ k, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (p k) Ω)
    (hΩ_fiber : ∀ x ∈ Ω, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      multiSectionEmbed ω v hv (multiOutputProj ω v hv x) +
        t • (x - multiSectionEmbed ω v hv (multiOutputProj ω v hv x)) ∈ Ω)
    (hΩ_sec : ∀ x ∈ Ω, ∀ j : Fin ω, ∀ s ∈ Set.uIcc (0 : ℝ) (multiOutputProj ω v hv x j),
      multiSectionEmbed ω v hv (prefixOutputVec j (multiOutputProj ω v hv x) s) ∈ Ω) :
    IsFullyMeasuredMultiOutput ω v hv p Ω ↔ SatisfiesMultiPascalHessian ω v hv p Ω := by
  refine ⟨fun hfms ↦ satisfiesMultiPascalHessian_of_fms ω v hv hfms hΩ_open, fun hph ↦ ?_⟩
  rw [isFullyMeasuredMultiOutput_def]
  obtain ⟨hB_on, hdecomp⟩ :=
    multiPascalHessian_decomposition_eq ω v hv hΩ_open hp hΩ_fiber hΩ_sec hph
  exact ⟨multiPascalHessianB ω v hv p, hB_on, hdecomp⟩

end Papers.arxiv_2608_18804
