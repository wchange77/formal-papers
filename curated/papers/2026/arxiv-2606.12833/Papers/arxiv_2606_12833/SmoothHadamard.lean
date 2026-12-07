module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shingyu Leung, "A Quaternion--BCH Framework for the Local Accuracy of SIDER Interpolation",
arXiv:2606.12833 (2026-06-11), https://arxiv.org/abs/2606.12833. Original paper copyright (c) 2026
Shingyu Leung, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Local Smooth Hadamard Division and Nodal Factor Extraction

This file develops local smooth Hadamard division along smooth sections, its specialization to
division by the step size `h` and by the nodal product `∏_{m=0}^k (u - m * h)` in the local
variables `(s, u, h)`, and the resulting uniform local bounds and leading-coefficient
identification on bounded `θ`-intervals.

## Main declarations

* `exists_contDiffAt_sub_smul_of_vanish` — local smooth Hadamard division along a smooth section
  `a : P → ℝ`: a `C^∞` map vanishing along `(p, a p)` factors smoothly as
  `(u - a p) • g (p, u)` near `(p₀, a p₀)`.
* `exists_contDiffAt_h_smul` — specialization to division by `h` for a smooth map on `ℝ × ℝ × ℝ`
  vanishing on `h = 0`.
* `eventually_eq_zero_at_h_zero_of_deriv_eq_zero` — if `f (s, u, h) = h • g (s, u, h)` near
  `(s₀, u₀, 0)` and `∂_h f (s, u, 0) = 0` near `(s₀, u₀)`, then `g (s, u, 0) = 0` near `(s₀, u₀)`.
* `exists_contDiffAt_nodal_smul` — iterated smooth Hadamard division extracting the nodal product
  `∏ m ∈ Finset.range (k + 1), (u - m * h)` from a smooth map vanishing at the nodes `u = m * h`
  (`0 ≤ m ≤ k`).
* `exists_bound_uniform_on_Icc` — uniform local boundedness of `g (θ * h, (θ - i) * h, h)` for
  `θ` in a bounded interval and small `|h|`.
* `exists_sub_zero_bound_uniform_on_Icc` — uniform `O(|h|)` Lipschitz deviation estimate between
  `g (θ * h, (θ - i) * h, h)` and `g (θ * h, 0, 0)` for a `C¹` map `g`.
* `eq_at_zero_of_nodal_smul_isBigO` — identification of the value `g (s₀, 0, 0)` of a continuous
  nodal quotient from an `O(|h|^(k + 2))` asymptotic expansion at a non-nodal point.

## Source correspondence

Analytic counterpart of the nodal-factor extraction (`lem:hadamard_nodal`) and local error
estimates in `arXiv:2606.12833v1`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Asymptotics ContDiff Topology unitInterval

namespace Papers.arxiv_2606_12833

section HadamardSection

/-- Local smooth Hadamard division along a smooth section `a : P → ℝ`. If `f : P × ℝ → F` is `C^∞`
at `(p₀, a p₀)`, `a` is `C^∞` at `p₀`, and `f (p, a p) = 0` for `p` near `p₀`, then there exists
`g : P × ℝ → F` that is `C^∞` at `(p₀, a p₀)` such that `f (p, u) = (u - a p) • g (p, u)` in a
neighborhood of `(p₀, a p₀)`. -/
theorem exists_contDiffAt_sub_smul_of_vanish
    {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : P × ℝ → F} {a : P → ℝ} {p₀ : P}
    (hf : ContDiffAt ℝ ∞ f (p₀, a p₀)) (ha : ContDiffAt ℝ ∞ a p₀)
    (hzero : ∀ᶠ p in 𝓝 p₀, f (p, a p) = 0) :
    ∃ g : P × ℝ → F, ContDiffAt ℝ ∞ g (p₀, a p₀) ∧
      ∀ᶠ x in 𝓝 (p₀, a p₀), f x = (x.2 - a x.1) • g x := by
  -- Define `g` explicitly via the segment integral of the second partial derivative.
  let g : P × ℝ → F := fun x ↦
    ∫ t in (0 : ℝ)..1, fderiv ℝ f (x.1, a x.1 + t * (x.2 - a x.1)) (0, 1)
  refine ⟨g, ?_, ?_⟩
  · -- Smoothness of `g` at `(p₀, a p₀)`: prove `ContDiffAt ℝ n g (p₀, a p₀)` for every `n : ℕ`.
    rw [contDiffAt_infty]
    intro n
    have hfn : ContDiffAt ℝ ((n + 1 : ℕ) : ℕ∞ω) f (p₀, a p₀) :=
      hf.of_le (by exact_mod_cast le_top)
    have han : ContDiffAt ℝ (n : ℕ∞ω) a p₀ :=
      ha.of_le (by exact_mod_cast le_top)
    obtain ⟨U, hU_nhds, hUf⟩ := hfn.contDiffOn le_rfl (by simp)
    obtain ⟨V, hV_nhds, hVa⟩ := han.contDiffOn le_rfl (by simp)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hU_nhds
    obtain ⟨U₁, hU₁, U₂, hU₂, hU₁₂⟩ := hU_nhds
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.mp hU₂
    have ha_cont : ContinuousAt a p₀ := ha.continuousAt
    have hpre : a ⁻¹' Metric.ball (a p₀) r₂ ∈ 𝓝 p₀ :=
      ha_cont.preimage_mem_nhds (Metric.ball_mem_nhds (a p₀) hr₂)
    have hP_nhds : U₁ ∩ V ∩ (a ⁻¹' Metric.ball (a p₀) r₂) ∈ 𝓝 p₀ :=
      Filter.inter_mem (Filter.inter_mem hU₁ hV_nhds) hpre
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp hP_nhds
    let B₁ : Set P := Metric.ball p₀ r₁
    let B₂ : Set ℝ := Metric.ball (a p₀) r₂
    let B : Set (P × ℝ) := B₁ ×ˢ B₂
    have hB_open : IsOpen B := Metric.isOpen_ball.prod Metric.isOpen_ball
    have hB_sub_U : B ⊆ U := fun x hx ↦
      hU₁₂ ⟨(hball₁ hx.1).1.1, hball₂ hx.2⟩
    have hB₁_sub_V : B₁ ⊆ V := fun p hp ↦ (hball₁ hp).1.2
    have ha_mem : ∀ p ∈ B₁, a p ∈ B₂ := fun p hp ↦ (hball₁ hp).2
    have hBf : ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞ω) f B := hUf.mono hB_sub_U
    have hBa : ContDiffOn ℝ (n : ℕ∞ω) a B₁ := hVa.mono hB₁_sub_V
    -- Partial derivative in the second coordinate is `C^n` on `B`.
    have hDf : ContDiffOn ℝ (n : ℕ∞ω) (fun z : P × ℝ ↦ fderiv ℝ f z (0, 1)) B := by
      have hfd : ContDiffOn ℝ (n : ℕ∞ω) (fderiv ℝ f) B :=
        hBf.fderiv_of_isOpen hB_open (by simp)
      exact hfd.clm_apply contDiffOn_const
    -- Define the integrand `H ((p, u), t) = fderiv ℝ f (p, a p + t * (u - a p)) (0, 1)` on an
    -- open set `W ⊆ (P × ℝ) × ℝ` containing `B × [0, 1]`.
    let φ : (P × ℝ) × ℝ → P × ℝ := fun q ↦ (q.1.1, a q.1.1 + q.2 * (q.1.2 - a q.1.1))
    let W : Set ((P × ℝ) × ℝ) := (B ×ˢ Set.univ) ∩ (φ ⁻¹' B)
    have hφ_cont : ContinuousOn φ (B ×ˢ Set.univ) := by
      have ha_cont_B : ContinuousOn (fun q : (P × ℝ) × ℝ ↦ a q.1.1) (B ×ˢ Set.univ) :=
        hBa.continuousOn.comp (continuous_fst.comp continuous_fst).continuousOn fun q hq ↦ hq.1.1
      have h1 : ContinuousOn (fun q : (P × ℝ) × ℝ ↦ q.1.1) (B ×ˢ Set.univ) :=
        (continuous_fst.comp continuous_fst).continuousOn
      have h2 : ContinuousOn (fun q : (P × ℝ) × ℝ ↦ q.1.2) (B ×ˢ Set.univ) :=
        (continuous_snd.comp continuous_fst).continuousOn
      have h3 : ContinuousOn (fun q : (P × ℝ) × ℝ ↦ q.2) (B ×ˢ Set.univ) :=
        continuous_snd.continuousOn
      exact h1.prodMk (ha_cont_B.add (h3.mul (h2.sub ha_cont_B)))
    have hW_open : IsOpen W := hφ_cont.isOpen_inter_preimage (hB_open.prod isOpen_univ) hB_open
    have hφ_cd : ContDiffOn ℝ (n : ℕ∞ω) φ W := by
      have hW_sub : W ⊆ B ×ˢ Set.univ := Set.inter_subset_left
      have ha_cd : ContDiffOn ℝ (n : ℕ∞ω) (fun q : (P × ℝ) × ℝ ↦ a q.1.1) W :=
        hBa.comp (contDiff_fst.comp contDiff_fst).contDiffOn fun q hq ↦ (hW_sub hq).1.1
      have h1 : ContDiffOn ℝ (n : ℕ∞ω) (fun q : (P × ℝ) × ℝ ↦ q.1.1) W :=
        (contDiff_fst.comp contDiff_fst).contDiffOn
      have h2 : ContDiffOn ℝ (n : ℕ∞ω) (fun q : (P × ℝ) × ℝ ↦ q.1.2) W :=
        (contDiff_snd.comp contDiff_fst).contDiffOn
      have h3 : ContDiffOn ℝ (n : ℕ∞ω) (fun q : (P × ℝ) × ℝ ↦ q.2) W :=
        contDiff_snd.contDiffOn
      exact h1.prodMk (ha_cd.add (h3.mul (h2.sub ha_cd)))
    have hH_cd : ContDiffOn ℝ (n : ℕ∞) (fun q : (P × ℝ) × ℝ ↦ fderiv ℝ f (φ q) (0, 1)) W := by
      have hcomp := hDf.comp hφ_cd Set.inter_subset_right
      exact hcomp
    have hBW : ∀ x ∈ B, ∀ t : I, (x, (t : ℝ)) ∈ W := by
      intro x hx t
      refine ⟨⟨hx, Set.mem_univ _⟩, ⟨hx.1, ?_⟩⟩
      have hconv : Convex ℝ B₂ := convex_ball (a p₀) r₂
      have hpt : (1 - (t : ℝ)) • a x.1 + (t : ℝ) • x.2 ∈ B₂ :=
        hconv (ha_mem x.1 hx.1) hx.2 (sub_nonneg.mpr t.2.2) t.2.1 (by ring)
      have heq : a x.1 + (t : ℝ) * (x.2 - a x.1) = (1 - (t : ℝ)) • a x.1 + (t : ℝ) • x.2 := by
        simp only [smul_eq_mul]
        ring
      dsimp only [φ]
      rwa [heq]
    have hg_cd : ContDiffOn ℝ (n : ℕ∞) g B := by
      have hint := TauCeti.contDiffOn_integral_smul_of_contDiffOn
        (μ := (volume : Measure I)) (g := fun _ : I ↦ (1 : ℝ))
        (integrable_const (1 : ℝ)) continuous_subtype_val hW_open hH_cd hBW
      refine hint.congr fun x _ ↦ ?_
      change ∫ t in (0 : ℝ)..1, fderiv ℝ f (x.1, a x.1 + t * (x.2 - a x.1)) (0, 1) =
        ∫ t : I, (1 : ℝ) • fderiv ℝ f (x.1, a x.1 + (t : ℝ) * (x.2 - a x.1)) (0, 1)
      simp only [one_smul]
      exact TauCeti.intervalIntegral_eq_integral_unitInterval _
    exact hg_cd.contDiffAt (hB_open.mem_nhds ⟨Metric.mem_ball_self hr₁, Metric.mem_ball_self hr₂⟩)
  · -- Factorization identity `f x = (x.2 - a x.1) • g x` near `(p₀, a p₀)`.
    have hf1 : ContDiffAt ℝ 1 f (p₀, a p₀) := hf.of_le (by simp)
    obtain ⟨U, hU_nhds, hUf⟩ := hf1.contDiffOn le_rfl (by simp)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hU_nhds
    obtain ⟨U₁, hU₁, U₂, hU₂, hU₁₂⟩ := hU_nhds
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.mp hU₂
    have hpre : a ⁻¹' Metric.ball (a p₀) r₂ ∈ 𝓝 p₀ :=
      ha.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (a p₀) hr₂)
    have hP_nhds : U₁ ∩ {p | f (p, a p) = 0} ∩ (a ⁻¹' Metric.ball (a p₀) r₂) ∈ 𝓝 p₀ :=
      Filter.inter_mem (Filter.inter_mem hU₁ hzero) hpre
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp hP_nhds
    let B₁ : Set P := Metric.ball p₀ r₁
    let B₂ : Set ℝ := Metric.ball (a p₀) r₂
    let B : Set (P × ℝ) := B₁ ×ˢ B₂
    have hB_open : IsOpen B := Metric.isOpen_ball.prod Metric.isOpen_ball
    have hB_sub_U : B ⊆ U := fun x hx ↦ hU₁₂ ⟨(hball₁ hx.1).1.1, hball₂ hx.2⟩
    have hBf : ContDiffOn ℝ 1 f B := hUf.mono hB_sub_U
    have hB_nhds : B ∈ 𝓝 (p₀, a p₀) :=
      hB_open.mem_nhds ⟨Metric.mem_ball_self hr₁, Metric.mem_ball_self hr₂⟩
    filter_upwards [hB_nhds] with x hx
    have hseg : ∀ t ∈ Set.uIcc (0 : ℝ) 1, (x.1, a x.1 + t * (x.2 - a x.1)) ∈ B := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      refine ⟨hx.1, ?_⟩
      have hconv : Convex ℝ B₂ := convex_ball (a p₀) r₂
      have hpt : (1 - t) • a x.1 + t • x.2 ∈ B₂ :=
        hconv (hball₁ hx.1).2 hx.2 (sub_nonneg.mpr ht.2) ht.1 (by ring)
      have heq : a x.1 + t * (x.2 - a x.1) = (1 - t) • a x.1 + t • x.2 := by
        simp only [smul_eq_mul]
        ring
      rwa [heq]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ f (x.1, a x.1 + s * (x.2 - a x.1)))
          ((x.2 - a x.1) • fderiv ℝ f (x.1, a x.1 + t * (x.2 - a x.1)) (0, 1)) t := by
      intro t ht
      have hmem : (x.1, a x.1 + t * (x.2 - a x.1)) ∈ B := hseg t ht
      have hf_diff : HasFDerivAt f (fderiv ℝ f (x.1, a x.1 + t * (x.2 - a x.1)))
          (x.1, a x.1 + t * (x.2 - a x.1)) :=
        ((hBf.contDiffAt (hB_open.mem_nhds hmem)).differentiableAt one_ne_zero).hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ ↦ (x.1, a x.1 + s * (x.2 - a x.1)))
          (0, x.2 - a x.1) t := by
        have h2 : HasDerivAt (fun s : ℝ ↦ a x.1 + s * (x.2 - a x.1)) (x.2 - a x.1) t := by
          have h2' := ((hasDerivAt_id t).mul_const (x.2 - a x.1)).const_add (a x.1)
          simpa only [one_mul, id_eq] using h2'
        exact (hasDerivAt_const t x.1).prodMk h2
      have hcomp := hf_diff.comp_hasDerivAt t hline
      have hsmul : fderiv ℝ f (x.1, a x.1 + t * (x.2 - a x.1)) (0, x.2 - a x.1) =
          (x.2 - a x.1) • fderiv ℝ f (x.1, a x.1 + t * (x.2 - a x.1)) (0, 1) := by
        have hvec : ((0 : P), x.2 - a x.1) = (x.2 - a x.1) • ((0 : P), (1 : ℝ)) := by
          ext <;> simp
        rw [hvec, map_smul]
      rwa [hsmul] at hcomp
    have hcont : ContinuousOn (fun t : ℝ ↦
        fderiv ℝ f (x.1, a x.1 + t * (x.2 - a x.1)) (0, 1)) (Set.uIcc 0 1) := by
      have hDf_cont : ContinuousOn (fun z : P × ℝ ↦ fderiv ℝ f z (0, 1)) B :=
        (hBf.continuousOn_fderiv_of_isOpen hB_open le_rfl).clm_apply continuousOn_const
      exact hDf_cont.comp
        (continuous_const.prodMk
          (continuous_const.add (continuous_id.mul continuous_const))).continuousOn hseg
    have hint : IntervalIntegrable
        (fun t : ℝ ↦ (x.2 - a x.1) • fderiv ℝ f (x.1, a x.1 + t * (x.2 - a x.1)) (0, 1))
        volume 0 1 :=
      (continuousOn_const.smul hcont).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have hfx0 : f (x.1, a x.1) = 0 := (hball₁ hx.1).1.2
    have h1 : (x.1, a x.1 + 1 * (x.2 - a x.1)) = x := by
      ext <;> simp
    have h0 : (x.1, a x.1 + 0 * (x.2 - a x.1)) = (x.1, a x.1) := by
      ext <;> simp
    rw [h1, h0, hfx0, sub_zero, intervalIntegral.integral_smul] at hftc
    exact hftc.symm

end HadamardSection

section DivisionByH

/-- Local smooth Hadamard division by the third coordinate `h` on `ℝ × ℝ × ℝ`. If `f` is `C^∞` at
`(s₀, u₀, 0)` and vanishes on `h = 0` near `(s₀, u₀)`, then `f (s, u, h) = h • g (s, u, h)` near
`(s₀, u₀, 0)` for a map `g` that is `C^∞` at `(s₀, u₀, 0)`. -/
theorem exists_contDiffAt_h_smul
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : ℝ × ℝ × ℝ → F} {s₀ u₀ : ℝ}
    (hf : ContDiffAt ℝ ∞ f (s₀, u₀, 0))
    (hzero : ∀ᶠ p : ℝ × ℝ in 𝓝 (s₀, u₀), f (p.1, p.2, 0) = 0) :
    ∃ g : ℝ × ℝ × ℝ → F, ContDiffAt ℝ ∞ g (s₀, u₀, 0) ∧
      ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (s₀, u₀, 0), f x = x.2.2 • g x := by
  let e : (ℝ × ℝ) × ℝ → ℝ × ℝ × ℝ := fun q ↦ (q.1.1, q.1.2, q.2)
  let eInv : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ := fun x ↦ ((x.1, x.2.1), x.2.2)
  have he : ContDiff ℝ ∞ e :=
    (contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
  have heInv : ContDiff ℝ ∞ eInv :=
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_snd.comp contDiff_snd)
  have hf' : ContDiffAt ℝ ∞ (f ∘ e) ((s₀, u₀), (0 : ℝ)) :=
    hf.comp ((s₀, u₀), (0 : ℝ)) he.contDiffAt
  obtain ⟨g', hg', hfac'⟩ := exists_contDiffAt_sub_smul_of_vanish
    (P := ℝ × ℝ) (a := fun _ ↦ (0 : ℝ)) hf' contDiffAt_const hzero
  refine ⟨g' ∘ eInv, hg'.comp (s₀, u₀, 0) heInv.contDiffAt, ?_⟩
  have hcont : ContinuousAt eInv (s₀, u₀, 0) := heInv.continuous.continuousAt
  filter_upwards [hcont.preimage_mem_nhds hfac'] with x hx
  simpa [e, eInv] using hx

/-- If `f (s, u, h) = h • g (s, u, h)` near `(s₀, u₀, 0)` with `g` smooth at `(s₀, u₀, 0)` and
`∂_h f (s, u, 0) = 0` for `(s, u)` near `(s₀, u₀)`, then `g (s, u, 0) = 0` for `(s, u)` near
`(s₀, u₀)`. -/
theorem eventually_eq_zero_at_h_zero_of_deriv_eq_zero
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ × ℝ × ℝ → F} {s₀ u₀ : ℝ}
    (hg : ContDiffAt ℝ ∞ g (s₀, u₀, 0))
    (hfac : ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (s₀, u₀, 0), f x = x.2.2 • g x)
    (hd : ∀ᶠ p : ℝ × ℝ in 𝓝 (s₀, u₀), HasDerivAt (fun h ↦ f (p.1, p.2, h)) 0 0) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (s₀, u₀), g (p.1, p.2, 0) = 0 := by
  have hg1 : ContDiffAt ℝ 1 g (s₀, u₀, 0) := hg.of_le (by simp)
  obtain ⟨U, hU_nhds, hUg⟩ := hg1.contDiffOn le_rfl (by simp)
  have hfac_nhds : {x : ℝ × ℝ × ℝ | f x = x.2.2 • g x} ∩ U ∈ 𝓝 (s₀, u₀, 0) :=
    Filter.inter_mem hfac hU_nhds
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hfac_nhds
  have hP_mem : Metric.ball s₀ r ×ˢ Metric.ball u₀ r ∈ 𝓝 (s₀, u₀) :=
    (Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
      ⟨Metric.mem_ball_self hr, Metric.mem_ball_self hr⟩
  filter_upwards [hP_mem, hd] with p hp hdp
  have hmem_ball :
      ∀ h ∈ Metric.ball (0 : ℝ) r, (p.1, p.2, h) ∈ Metric.ball (s₀, u₀, (0 : ℝ)) r := by
    intro h hh
    simp only [Metric.mem_ball, Prod.dist_eq] at hp hh ⊢
    exact max_lt hp.1 (max_lt hp.2 hh)
  have hslice_eq : (fun h ↦ f (p.1, p.2, h)) =ᶠ[𝓝 (0 : ℝ)] (fun h ↦ h • g (p.1, p.2, h)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with h hh
    exact (hball (hmem_ball h hh)).1
  have hslice_diff : HasDerivAt (fun h ↦ h • g (p.1, p.2, h)) (g (p.1, p.2, 0)) 0 := by
    have hg_at : ContDiffAt ℝ 1 g (p.1, p.2, 0) := by
      have hsub : Metric.ball (s₀, u₀, (0 : ℝ)) r ⊆ U := fun x hx ↦ (hball hx).2
      exact (hUg.mono hsub).contDiffAt
        (Metric.isOpen_ball.mem_nhds (hmem_ball 0 (Metric.mem_ball_self hr)))
    have hg_diff : HasDerivAt (fun h ↦ g (p.1, p.2, h))
        (fderiv ℝ g (p.1, p.2, 0) (0, 0, 1)) 0 := by
      have hfd := (hg_at.differentiableAt one_ne_zero).hasFDerivAt
      have hline : HasDerivAt (fun h : ℝ ↦ (p.1, p.2, h)) (0, 0, 1) (0 : ℝ) :=
        (hasDerivAt_const (0 : ℝ) p.1).prodMk
          ((hasDerivAt_const (0 : ℝ) p.2).prodMk (hasDerivAt_id (0 : ℝ)))
      exact hfd.comp_hasDerivAt (0 : ℝ) hline
    have hsmul : HasDerivAt (fun h : ℝ ↦ h • g (p.1, p.2, h))
        ((0 : ℝ) • fderiv ℝ g (p.1, p.2, 0) (0, 0, 1) + (1 : ℝ) • g (p.1, p.2, 0)) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul hg_diff
    simpa only [zero_smul, one_smul, zero_add] using hsmul
  exact ((hdp.congr_of_eventuallyEq hslice_eq.symm).unique hslice_diff).symm

end DivisionByH

section NodalDivision

/-- Iterated smooth Hadamard division extracting the nodal product
`∏ m ∈ Finset.range (k + 1), (u - m * h)` from a smooth function on `ℝ × ℝ × ℝ` vanishing at each
node `u = m * h` (`0 ≤ m ≤ k`) near `(s₀, 0)`. -/
theorem exists_contDiffAt_nodal_smul
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (k : ℕ) {f : ℝ × ℝ × ℝ → F} {s₀ : ℝ}
    (hf : ContDiffAt ℝ ∞ f (s₀, 0, 0))
    (hzero : ∀ m ≤ k, ∀ᶠ p : ℝ × ℝ in 𝓝 (s₀, 0), f (p.1, (m : ℝ) * p.2, p.2) = 0) :
    ∃ g : ℝ × ℝ × ℝ → F, ContDiffAt ℝ ∞ g (s₀, 0, 0) ∧
      ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (s₀, 0, 0),
        f x = (∏ m ∈ Finset.range (k + 1), (x.2.1 - (m : ℝ) * x.2.2)) • g x := by
  induction k with
  | zero =>
    let e : (ℝ × ℝ) × ℝ → ℝ × ℝ × ℝ := fun q ↦ (q.1.1, q.2, q.1.2)
    let eInv : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ := fun x ↦ ((x.1, x.2.2), x.2.1)
    have he : ContDiff ℝ ∞ e :=
      (contDiff_fst.comp contDiff_fst).prodMk
        (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
    have heInv : ContDiff ℝ ∞ eInv :=
      (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)).prodMk
        (contDiff_fst.comp contDiff_snd)
    have hf' : ContDiffAt ℝ ∞ (f ∘ e) ((s₀, (0 : ℝ)), (0 : ℝ)) :=
      hf.comp ((s₀, (0 : ℝ)), (0 : ℝ)) he.contDiffAt
    have hz0 : ∀ᶠ p : ℝ × ℝ in 𝓝 (s₀, (0 : ℝ)), (f ∘ e) (p, (0 : ℝ)) = 0 := by
      filter_upwards [hzero 0 le_rfl] with p hp
      simpa [e] using hp
    obtain ⟨g', hg', hfac'⟩ := exists_contDiffAt_sub_smul_of_vanish
      (P := ℝ × ℝ) (a := fun _ ↦ (0 : ℝ)) hf' contDiffAt_const hz0
    refine ⟨g' ∘ eInv, hg'.comp (s₀, 0, 0) heInv.contDiffAt, ?_⟩
    filter_upwards [heInv.continuous.continuousAt.preimage_mem_nhds hfac'] with x hx
    simpa [e, eInv] using hx
  | succ k ih =>
    obtain ⟨g₁, hg₁, hfac₁⟩ := ih (fun m hm ↦ hzero m (Nat.le_succ_of_le hm))
    -- Show `g₁ (s, (k + 1) * h, h) = 0` for `(s, h)` near `(s₀, 0)`.
    have hg₁_zero : ∀ᶠ p : ℝ × ℝ in 𝓝 (s₀, (0 : ℝ)),
        g₁ (p.1, ((k + 1 : ℕ) : ℝ) * p.2, p.2) = 0 := by
      let ψ : ℝ × ℝ → ℝ × ℝ × ℝ := fun p ↦ (p.1, ((k + 1 : ℕ) : ℝ) * p.2, p.2)
      have hψ_cont : Continuous ψ :=
        continuous_fst.prodMk ((continuous_const.mul continuous_snd).prodMk continuous_snd)
      have hψ0 : ψ (s₀, 0) = (s₀, 0, 0) := by simp [ψ]
      have hfac_pull : ∀ᶠ p : ℝ × ℝ in 𝓝 (s₀, (0 : ℝ)),
          f (ψ p) = (∏ m ∈ Finset.range (k + 1),
            (((k + 1 : ℕ) : ℝ) * p.2 - (m : ℝ) * p.2)) • g₁ (ψ p) := by
        have hmem := hψ_cont.continuousAt.preimage_mem_nhds (by rwa [hψ0] : _ ∈ 𝓝 (ψ (s₀, 0)))
        filter_upwards [hmem] with p hp
        exact hp
      have hboth : ∀ᶠ p : ℝ × ℝ in 𝓝 (s₀, (0 : ℝ)),
          p.2 ≠ 0 → g₁ (ψ p) = 0 := by
        filter_upwards [hzero (k + 1) le_rfl, hfac_pull] with p hfz hfp hp2
        rw [hfz] at hfp
        have hprod_ne : (∏ m ∈ Finset.range (k + 1),
            (((k + 1 : ℕ) : ℝ) * p.2 - (m : ℝ) * p.2)) ≠ 0 := by
          rw [Finset.prod_ne_zero_iff]
          intro m hm
          rw [Finset.mem_range] at hm
          have hsub : (((k + 1 : ℕ) : ℝ) - (m : ℝ)) ≠ 0 := by
            have hlt : (m : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hm
            linarith
          have : ((k + 1 : ℕ) : ℝ) * p.2 - (m : ℝ) * p.2 =
              (((k + 1 : ℕ) : ℝ) - (m : ℝ)) * p.2 := by ring
          rw [this]
          exact mul_ne_zero hsub hp2
        exact (smul_eq_zero.mp hfp.symm).resolve_left hprod_ne
      -- Upgrade from `p.2 ≠ 0` to an open ball around `(s₀, 0)` by continuity of `g₁ ∘ ψ`.
      have hg₁_ev_cont : ∀ᶠ p : ℝ × ℝ in 𝓝 (s₀, (0 : ℝ)), ContinuousAt (g₁ ∘ ψ) p := by
        have hg₁_1 : ContDiffAt ℝ 1 g₁ (s₀, 0, 0) := hg₁.of_le (by simp)
        obtain ⟨U, hU_nhds, hUg⟩ := hg₁_1.contDiffOn le_rfl (by simp)
        obtain ⟨W, hWU, hWopen, hWmem⟩ := mem_nhds_iff.mp hU_nhds
        have hpre : ψ ⁻¹' W ∈ 𝓝 (s₀, (0 : ℝ)) :=
          (hWopen.preimage hψ_cont).mem_nhds (by simpa [hψ0] using hWmem)
        filter_upwards [hpre] with p hp
        exact ((hUg.mono hWU).continuousOn.continuousAt (hWopen.mem_nhds hp)).comp
          hψ_cont.continuousAt
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hboth hg₁_ev_cont)
      filter_upwards [Metric.ball_mem_nhds (s₀, (0 : ℝ)) hr] with p hp
      by_cases hp2 : p.2 = 0
      · have hcont_p : ContinuousAt (g₁ ∘ ψ) p := (hball hp).2
        have hseq : Tendsto (fun n : ℕ ↦ (p.1, (1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 p) := by
          have h2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 p.2) := by
            rw [hp2]
            exact tendsto_one_div_add_atTop_nhds_zero_nat
          exact tendsto_const_nhds.prodMk_nhds h2
        have hlim : Tendsto (fun n : ℕ ↦ (g₁ ∘ ψ) (p.1, (1 : ℝ) / ((n : ℝ) + 1)))
            atTop (𝓝 ((g₁ ∘ ψ) p)) := hcont_p.tendsto.comp hseq
        have hev0 : ∀ᶠ n : ℕ in atTop,
            (g₁ ∘ ψ) (p.1, (1 : ℝ) / ((n : ℝ) + 1)) = 0 := by
          filter_upwards [hseq (Metric.isOpen_ball.mem_nhds hp)] with n hn
          exact (hball hn).1 (by positivity)
        have hlim0 : Tendsto (fun n : ℕ ↦ (g₁ ∘ ψ) (p.1, (1 : ℝ) / ((n : ℝ) + 1)))
            atTop (𝓝 (0 : F)) := tendsto_const_nhds.congr' (hev0.mono fun _ h ↦ h.symm)
        exact tendsto_nhds_unique hlim hlim0
      · exact (hball hp).1 hp2
    -- Apply `exists_contDiffAt_sub_smul_of_vanish` to `g₁` along `a (s, h) = (k + 1) * h`.
    let e : (ℝ × ℝ) × ℝ → ℝ × ℝ × ℝ := fun q ↦ (q.1.1, q.2, q.1.2)
    let eInv : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ := fun x ↦ ((x.1, x.2.2), x.2.1)
    have he : ContDiff ℝ ∞ e :=
      (contDiff_fst.comp contDiff_fst).prodMk
        (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
    have heInv : ContDiff ℝ ∞ eInv :=
      (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)).prodMk
        (contDiff_fst.comp contDiff_snd)
    let a : ℝ × ℝ → ℝ := fun p ↦ ((k + 1 : ℕ) : ℝ) * p.2
    have ha : ContDiffAt ℝ ∞ a (s₀, 0) :=
      (contDiff_const.mul contDiff_snd).contDiffAt
    have ha0 : a (s₀, 0) = 0 := by simp [a]
    have hg₁' : ContDiffAt ℝ ∞ (g₁ ∘ e) ((s₀, 0), a (s₀, 0)) := by
      rw [ha0]
      exact hg₁.comp ((s₀, 0), (0 : ℝ)) he.contDiffAt
    obtain ⟨g₂', hg₂', hfac₂'⟩ := exists_contDiffAt_sub_smul_of_vanish
      (P := ℝ × ℝ) (a := a) hg₁' ha hg₁_zero
    have hg₂ : ContDiffAt ℝ ∞ (g₂' ∘ eInv) (s₀, 0, 0) := by
      have : ContDiffAt ℝ ∞ g₂' (eInv (s₀, 0, 0)) := by
        simpa [eInv, ha0] using hg₂'
      exact this.comp (s₀, 0, 0) heInv.contDiffAt
    refine ⟨g₂' ∘ eInv, hg₂, ?_⟩
    have hfac₂ : ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (s₀, 0, 0),
        g₁ x = (x.2.1 - ((k + 1 : ℕ) : ℝ) * x.2.2) • (g₂' ∘ eInv) x := by
      have hmem : eInv (s₀, 0, 0) = ((s₀, 0), a (s₀, 0)) := by simp [eInv, ha0]
      have hpull := heInv.continuous.continuousAt.preimage_mem_nhds
        (by rwa [hmem] : _ ∈ 𝓝 (eInv (s₀, 0, 0)))
      filter_upwards [hpull] with x hx
      simpa [e, eInv, a] using hx
    filter_upwards [hfac₁, hfac₂] with x hx₁ hx₂
    rw [hx₁, hx₂, smul_smul, ← Finset.prod_range_succ]

end NodalDivision

section UniformBounds

/-- Uniform local boundedness of `g (θ * h, (θ - i) * h, h)` for `θ ∈ [a, b]` and small `|h|`
whenever `g` is continuous at `(0, 0, 0)`. -/
theorem exists_bound_uniform_on_Icc
    {F : Type*} [NormedAddCommGroup F]
    {g : ℝ × ℝ × ℝ → F} (hg : ContinuousAt g (0, 0, 0)) (i : ℤ) (a b : ℝ) :
    ∃ C h₀ : ℝ, 0 ≤ C ∧ 0 < h₀ ∧
      ∀ h : ℝ, |h| < h₀ → ∀ θ ∈ Set.Icc a b,
        ‖g (θ * h, (θ - (i : ℝ)) * h, h)‖ ≤ C := by
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hg 1 zero_lt_one
  let M : ℝ := max (max |a| |b|) (max |a - (i : ℝ)| |b - (i : ℝ)|) + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨‖g (0, 0, 0)‖ + 1, δ / M, by positivity, div_pos hδ hM_pos, ?_⟩
  intro h hh θ hθ
  have hθ_le : |θ| ≤ max |a| |b| := by
    rw [abs_le]
    have ha : -max |a| |b| ≤ a := by
      linarith [neg_abs_le a, le_max_left |a| |b|]
    have hb : b ≤ max |a| |b| := le_trans (le_abs_self b) (le_max_right |a| |b|)
    exact ⟨le_trans ha hθ.1, le_trans hθ.2 hb⟩
  have hθi_le : |θ - (i : ℝ)| ≤ max |a - (i : ℝ)| |b - (i : ℝ)| := by
    rw [abs_le]
    have ha : -max |a - (i : ℝ)| |b - (i : ℝ)| ≤ a - (i : ℝ) := by
      linarith [neg_abs_le (a - (i : ℝ)), le_max_left |a - (i : ℝ)| |b - (i : ℝ)|]
    have hb : b - (i : ℝ) ≤ max |a - (i : ℝ)| |b - (i : ℝ)| :=
      le_trans (le_abs_self (b - (i : ℝ))) (le_max_right |a - (i : ℝ)| |b - (i : ℝ)|)
    exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have h1 : |θ * h| < δ := by
    rw [abs_mul]
    calc |θ| * |h| ≤ M * |h| := mul_le_mul_of_nonneg_right
          (by linarith [le_max_left (max |a| |b|) (max |a - (i : ℝ)| |b - (i : ℝ)|)]) (abs_nonneg h)
      _ < M * (δ / M) := mul_lt_mul_of_pos_left hh hM_pos
      _ = δ := mul_div_cancel₀ δ hM_pos.ne'
  have h2 : |(θ - (i : ℝ)) * h| < δ := by
    rw [abs_mul]
    calc |θ - (i : ℝ)| * |h| ≤ M * |h| := mul_le_mul_of_nonneg_right
          (by linarith [le_max_right (max |a| |b|) (max |a - (i : ℝ)| |b - (i : ℝ)|)])
          (abs_nonneg h)
      _ < M * (δ / M) := mul_lt_mul_of_pos_left hh hM_pos
      _ = δ := mul_div_cancel₀ δ hM_pos.ne'
  have h3 : |h| < δ := by
    have hM1 : 1 ≤ M := by
      have : 0 ≤ max (max |a| |b|) (max |a - (i : ℝ)| |b - (i : ℝ)|) := by positivity
      linarith
    calc |h| = 1 * |h| := (one_mul _).symm
      _ ≤ M * |h| := mul_le_mul_of_nonneg_right hM1 (abs_nonneg h)
      _ < M * (δ / M) := mul_lt_mul_of_pos_left hh hM_pos
      _ = δ := mul_div_cancel₀ δ hM_pos.ne'
  have hdist : dist (θ * h, (θ - (i : ℝ)) * h, h) (0, 0, 0) < δ := by
    simp only [Prod.dist_eq, Real.dist_eq, sub_zero]
    exact max_lt h1 (max_lt h2 h3)
  have hlt : dist (g (θ * h, (θ - (i : ℝ)) * h, h)) (g (0, 0, 0)) < 1 := hball hdist
  rw [dist_eq_norm] at hlt
  have htri := norm_sub_norm_le (g (θ * h, (θ - (i : ℝ)) * h, h)) (g (0, 0, 0))
  linarith

/-- Uniform `O(|h|)` Lipschitz deviation estimate between `g (θ * h, (θ - i) * h, h)` and
`g (θ * h, 0, 0)` for `θ ∈ [a, b]` and small `|h|`, whenever `g` is `C¹` at `(0, 0, 0)`. -/
theorem exists_sub_zero_bound_uniform_on_Icc
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ × ℝ × ℝ → F} (hg : ContDiffAt ℝ 1 g (0, 0, 0)) (i : ℤ) (a b : ℝ) :
    ∃ C h₀ : ℝ, 0 ≤ C ∧ 0 < h₀ ∧
      ∀ h : ℝ, |h| < h₀ → ∀ θ ∈ Set.Icc a b,
        ‖g (θ * h, (θ - (i : ℝ)) * h, h) - g (θ * h, 0, 0)‖ ≤ C * |h| := by
  obtain ⟨U, hU_nhds, hUg⟩ := hg.contDiffOn le_rfl (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU_nhds
  let B : Set (ℝ × ℝ × ℝ) := Metric.ball (0, 0, 0) r
  have hB_open : IsOpen B := Metric.isOpen_ball
  have hBg : ContDiffOn ℝ 1 g B := hUg.mono hball
  have hDf_cont : ContinuousAt (fderiv ℝ g) (0, 0, 0) :=
    (hBg.continuousOn_fderiv_of_isOpen hB_open le_rfl).continuousAt
      (hB_open.mem_nhds (Metric.mem_ball_self hr))
  obtain ⟨δ₁, hδ₁, hDf_bound⟩ := Metric.continuousAt_iff.mp hDf_cont 1 zero_lt_one
  let δ : ℝ := min r δ₁
  have hδ : 0 < δ := lt_min hr hδ₁
  let B₀ : Set (ℝ × ℝ × ℝ) := Metric.ball (0, 0, 0) δ
  have hB₀_sub : B₀ ⊆ B := Metric.ball_subset_ball (min_le_left r δ₁)
  let L : ℝ := ‖fderiv ℝ g (0, 0, 0)‖ + 1
  have hL_nonneg : 0 ≤ L := by positivity
  let M : ℝ := max (max |a| |b|) (max |a - (i : ℝ)| |b - (i : ℝ)|) + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨L * M, δ / M, mul_nonneg hL_nonneg hM_pos.le, div_pos hδ hM_pos, ?_⟩
  intro h hh θ hθ
  have hθ_le : |θ| ≤ max |a| |b| := by
    rw [abs_le]
    have ha : -max |a| |b| ≤ a := by linarith [neg_abs_le a, le_max_left |a| |b|]
    have hb : b ≤ max |a| |b| := le_trans (le_abs_self b) (le_max_right |a| |b|)
    exact ⟨le_trans ha hθ.1, le_trans hθ.2 hb⟩
  have hθi_le : |θ - (i : ℝ)| ≤ max |a - (i : ℝ)| |b - (i : ℝ)| := by
    rw [abs_le]
    have ha : -max |a - (i : ℝ)| |b - (i : ℝ)| ≤ a - (i : ℝ) := by
      linarith [neg_abs_le (a - (i : ℝ)), le_max_left |a - (i : ℝ)| |b - (i : ℝ)|]
    have hb : b - (i : ℝ) ≤ max |a - (i : ℝ)| |b - (i : ℝ)| :=
      le_trans (le_abs_self (b - (i : ℝ))) (le_max_right |a - (i : ℝ)| |b - (i : ℝ)|)
    exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have h1 : |θ * h| < δ := by
    rw [abs_mul]
    calc |θ| * |h| ≤ M * |h| := mul_le_mul_of_nonneg_right
          (by linarith [le_max_left (max |a| |b|) (max |a - (i : ℝ)| |b - (i : ℝ)|)]) (abs_nonneg h)
      _ < M * (δ / M) := mul_lt_mul_of_pos_left hh hM_pos
      _ = δ := mul_div_cancel₀ δ hM_pos.ne'
  have h2 : |(θ - (i : ℝ)) * h| < δ := by
    rw [abs_mul]
    calc |θ - (i : ℝ)| * |h| ≤ M * |h| := mul_le_mul_of_nonneg_right
          (by linarith [le_max_right (max |a| |b|) (max |a - (i : ℝ)| |b - (i : ℝ)|)])
          (abs_nonneg h)
      _ < M * (δ / M) := mul_lt_mul_of_pos_left hh hM_pos
      _ = δ := mul_div_cancel₀ δ hM_pos.ne'
  have h3 : |h| < δ := by
    have hM1 : 1 ≤ M := by
      have : 0 ≤ max (max |a| |b|) (max |a - (i : ℝ)| |b - (i : ℝ)|) := by positivity
      linarith
    calc |h| = 1 * |h| := (one_mul _).symm
      _ ≤ M * |h| := mul_le_mul_of_nonneg_right hM1 (abs_nonneg h)
      _ < M * (δ / M) := mul_lt_mul_of_pos_left hh hM_pos
      _ = δ := mul_div_cancel₀ δ hM_pos.ne'
  have hx_mem : (θ * h, (θ - (i : ℝ)) * h, h) ∈ B₀ := by
    simp only [B₀, Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero]
    exact max_lt h1 (max_lt h2 h3)
  have hy_mem : (θ * h, (0 : ℝ), (0 : ℝ)) ∈ B₀ := by
    simp only [B₀, Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, abs_zero]
    exact max_lt h1 (max_lt hδ hδ)
  have hdiff_B₀ : ∀ z ∈ B₀, DifferentiableAt ℝ g z := fun z hz ↦
    (hBg.contDiffAt (hB_open.mem_nhds (hB₀_sub hz))).differentiableAt one_ne_zero
  have hnorm_le : ∀ z ∈ B₀, ‖fderiv ℝ g z‖ ≤ L := by
    intro z hz
    have hlt : dist (fderiv ℝ g z) (fderiv ℝ g (0, 0, 0)) < 1 :=
      hDf_bound (lt_of_lt_of_le hz (min_le_right r δ₁))
    rw [dist_eq_norm] at hlt
    have htri := norm_sub_norm_le (fderiv ℝ g z) (fderiv ℝ g (0, 0, 0))
    linarith
  have hmvt := (convex_ball ((0 : ℝ), (0 : ℝ), (0 : ℝ)) δ).norm_image_sub_le_of_norm_fderiv_le
    hdiff_B₀ hnorm_le hy_mem hx_mem
  have hdiff_norm : ‖(θ * h, (θ - (i : ℝ)) * h, h) - (θ * h, (0 : ℝ), (0 : ℝ))‖ ≤ M * |h| := by
    simp only [Prod.mk_sub_mk, sub_self, sub_zero, Prod.norm_def, Real.norm_eq_abs, abs_zero]
    have hM1 : 1 ≤ M := by
      have : 0 ≤ max (max |a| |b|) (max |a - (i : ℝ)| |b - (i : ℝ)|) := by positivity
      linarith
    have hle1 : |(θ - (i : ℝ)) * h| ≤ M * |h| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right
        (by linarith [le_max_right (max |a| |b|) (max |a - (i : ℝ)| |b - (i : ℝ)|)]) (abs_nonneg h)
    have hle2 : |h| ≤ M * |h| := by
      simpa using mul_le_mul_of_nonneg_right hM1 (abs_nonneg h)
    exact max_le (mul_nonneg hM_pos.le (abs_nonneg h)) (max_le hle1 hle2)
  calc ‖g (θ * h, (θ - (i : ℝ)) * h, h) - g (θ * h, 0, 0)‖
      ≤ L * ‖(θ * h, (θ - (i : ℝ)) * h, h) - (θ * h, (0 : ℝ), (0 : ℝ))‖ := hmvt
    _ ≤ L * (M * |h|) := mul_le_mul_of_nonneg_left hdiff_norm hL_nonneg
    _ = (L * M) * |h| := (mul_assoc L M |h|).symm

/-- Identification of the leading coefficient `g (s₀, 0, 0)` of a continuous nodal quotient from an
`O(|h|^(k + 2))` asymptotic expansion along a non-nodal ray `u = ξ * h`. -/
theorem eq_at_zero_of_nodal_smul_isBigO
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {f g : ℝ × ℝ × ℝ → F} {s₀ : ℝ} {c : F}
    (hg : ContinuousAt g (s₀, 0, 0))
    (hfac : ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (s₀, 0, 0),
      f x = (∏ m ∈ Finset.range (k + 1), (x.2.1 - (m : ℝ) * x.2.2)) • g x)
    {ξ : ℝ} (hξ : ∏ m ∈ Finset.range (k + 1), (ξ - (m : ℝ)) ≠ 0)
    (hasymp : (fun h : ℝ ↦
        f (s₀, ξ * h, h) - (h ^ (k + 1) * ∏ m ∈ Finset.range (k + 1), (ξ - (m : ℝ))) • c)
      =O[𝓝 (0 : ℝ)] fun h ↦ |h| ^ (k + 2)) :
    g (s₀, 0, 0) = c := by
  let Pξ : ℝ := ∏ m ∈ Finset.range (k + 1), (ξ - (m : ℝ))
  have hPξ : Pξ ≠ 0 := hξ
  let γ : ℝ → ℝ × ℝ × ℝ := fun h ↦ (s₀, ξ * h, h)
  have hγ_cont : Continuous γ :=
    continuous_const.prodMk ((continuous_const.mul continuous_id).prodMk continuous_id)
  have hγ0 : γ 0 = (s₀, 0, 0) := by simp [γ]
  have hlim_g : Tendsto (fun h : ℝ ↦ g (γ h)) (𝓝[≠] (0 : ℝ)) (𝓝 (g (s₀, 0, 0))) := by
    have hcont : ContinuousAt (g ∘ γ) 0 := by
      have : ContinuousAt g (γ 0) := by rwa [hγ0]
      exact this.comp hγ_cont.continuousAt
    have htend : Tendsto (fun h : ℝ ↦ g (γ h)) (𝓝 (0 : ℝ)) (𝓝 (g (s₀, 0, 0))) := by
      simpa [Function.comp_def, hγ0] using hcont.tendsto
    exact htend.mono_left nhdsWithin_le_nhds
  -- Extract the big-O bound and pull back `hfac` along `γ`.
  rw [Asymptotics.isBigO_iff] at hasymp
  obtain ⟨C, hC⟩ := hasymp
  have hfac_pull : ∀ᶠ h : ℝ in 𝓝 (0 : ℝ),
      f (γ h) = (h ^ (k + 1) * Pξ) • g (γ h) := by
    have hmem := hγ_cont.continuousAt.preimage_mem_nhds (by rwa [hγ0] : _ ∈ 𝓝 (γ 0))
    filter_upwards [hmem] with h hh
    have hprod : (∏ m ∈ Finset.range (k + 1), (ξ * h - (m : ℝ) * h)) = h ^ (k + 1) * Pξ := by
      have hfactor : ∀ m ∈ Finset.range (k + 1), ξ * h - (m : ℝ) * h = h * (ξ - (m : ℝ)) := by
        intro m _
        ring
      rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_range]
    simpa [γ, hprod] using hh
  -- Show `‖g (γ h) - c‖ ≤ (C / |Pξ|) * |h|` for `h ∈ 𝓝[≠] 0`.
  have hbound : ∀ᶠ h : ℝ in 𝓝[≠] (0 : ℝ), ‖g (γ h) - c‖ ≤ (C / |Pξ|) * |h| := by
    filter_upwards [nhdsWithin_le_nhds hC, nhdsWithin_le_nhds hfac_pull,
      self_mem_nhdsWithin] with h hCh hfh hh0
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hh0
    have hsub : f (s₀, ξ * h, h) - (h ^ (k + 1) * Pξ) • c =
        (h ^ (k + 1) * Pξ) • (g (γ h) - c) := by
      change f (γ h) - (h ^ (k + 1) * Pξ) • c = _
      rw [hfh, smul_sub]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_mul, abs_pow] at hCh
    have hnorm_rhs : ‖|h| ^ (k + 2)‖ = |h| ^ (k + 1) * |h| := by
      rw [Real.norm_of_nonneg (by positivity), pow_succ]
    rw [hnorm_rhs] at hCh
    have hh_pos : 0 < |h| := abs_pos.mpr hh0
    have hpow_pos : 0 < |h| ^ (k + 1) := pow_pos hh_pos (k + 1)
    have hPξ_pos : 0 < |Pξ| := abs_pos.mpr hPξ
    have hdiv : |Pξ| * ‖g (γ h) - c‖ ≤ C * |h| := by
      have : |h| ^ (k + 1) * (|Pξ| * ‖g (γ h) - c‖) ≤ |h| ^ (k + 1) * (C * |h|) := by
        linarith
      exact le_of_mul_le_mul_left this hpow_pos
    rw [div_mul_eq_mul_div, le_div_iff₀ hPξ_pos]
    linarith
  have hlim_sub : Tendsto (fun h : ℝ ↦ g (γ h) - c) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : F)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 : Tendsto (fun h : ℝ ↦ (C / |Pξ|) * |h|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have : Continuous (fun h : ℝ ↦ (C / |Pξ|) * |h|) := continuous_const.mul continuous_abs
      simpa using (this.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound h0
  have hlim_c : Tendsto (fun h : ℝ ↦ g (γ h)) (𝓝[≠] (0 : ℝ)) (𝓝 c) := by
    simpa using hlim_sub.add (tendsto_const_nhds (x := c))
  exact tendsto_nhds_unique hlim_g hlim_c

end UniformBounds

end Papers.arxiv_2606_12833
