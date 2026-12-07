module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Buescu, Emma D'Aniello, Henrique M.
   Oliveira, "Huygens Synchronization of Three Aligned Clocks", arXiv:2405.06585,
   https://arxiv.org/abs/2405.06585, DOI: https://doi.org/10.1007/s11071-024-10524-y. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.IntermediateValue

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Orbit-Glued Curves and Two-Ended Compactifications

Shared topological curve-gluing infrastructure used to construct the compactified heteroclinic
embeddings in `arXiv:2405.06585`:

1. **Interval compactification**: `unitIntervalEquivReal` ($(0, 1) \simeq_t \mathbb{R}$),
   `compactifyIcc` extending $f : \mathbb{R} \to \alpha$ with asymptotic limits $p_0, p_1$ to
   $[0, 1] \to \alpha$, continuity `continuous_compactifyIcc`, range identity, and strict
   monotonicity/antitonicity transfer (`strictMono_comp_compactifyIcc`,
   `strictAnti_comp_compactifyIcc`).
2. **Piecewise orbit interpolation**: `piecewiseOrbitCurve` interpolating a homeomorphism $H$
   along a continuous fundamental-domain curve segment $g([s_0, s_1])$ with $H(g(s_0)) = g(s_1)$,
   continuity `piecewiseOrbitCurve_continuous`, integer/iterate shift formulas, and contraction
   interval coverage (`contractingInterval_iter_neg`, `contractingInterval_range_cov`).
3. **One-dimensional monotonicity and squeeze helpers**: `strictMonoOn_of_continuousOn_injOn_Icc`,
   `strictMonoOn_Ici_of_Icc_steps`, `convex_comb_Ico`, and `tendsto_atBot_of_squeeze`.

## Main declarations

- `Papers.arxiv_2405_06585.unitIntervalEquivReal`,
  `Papers.arxiv_2405_06585.unitIntervalEquivReal_strictMono`
- `Papers.arxiv_2405_06585.compactifyIcc`,
  `Papers.arxiv_2405_06585.continuous_compactifyIcc`,
  `Papers.arxiv_2405_06585.range_compactifyIcc`,
  `Papers.arxiv_2405_06585.strictMono_comp_compactifyIcc`,
  `Papers.arxiv_2405_06585.strictAnti_comp_compactifyIcc`
- `Papers.arxiv_2405_06585.piecewiseOrbitCurve`,
  `Papers.arxiv_2405_06585.piecewiseOrbitCurve_continuous`,
  `Papers.arxiv_2405_06585.piecewiseOrbitCurve_add_one`,
  `Papers.arxiv_2405_06585.piecewiseOrbitCurve_iterate`,
  `Papers.arxiv_2405_06585.piecewiseOrbitCurve_nonneg_eval`,
  `Papers.arxiv_2405_06585.piecewiseOrbitCurve_neg_eval`
- `Papers.arxiv_2405_06585.strictMonoOn_of_continuousOn_injOn_Icc`,
  `Papers.arxiv_2405_06585.strictMonoOn_Ici_of_Icc_steps`,
  `Papers.arxiv_2405_06585.convex_comb_Ico`,
  `Papers.arxiv_2405_06585.contractingInterval_iter_neg`,
  `Papers.arxiv_2405_06585.contractingInterval_range_cov`,
  `Papers.arxiv_2405_06585.tendsto_atBot_of_squeeze`

## Source correspondence

Supporting topological infrastructure for Theorem 9 (`\label{Thm: Main}`) and Theorem 10
(`\label{Thm: Main2}`) in Section 4 of `arXiv:2405.06585`
(`BuescuDanielloOliveiraSubimission.tex`).
-/

@[expose] public section

namespace Papers.arxiv_2405_06585

open scoped Topology

section IntervalHelpers

private lemma homeomorph_zpow_continuous {α : Type*} [TopologicalSpace α] (H : α ≃ₜ α) (k : ℤ) :
    Continuous (⇑(H.toEquiv ^ k)) := by
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, ← Equiv.Perm.iterate_eq_pow]
    exact H.continuous.iterate n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, ← Equiv.Perm.iterate_eq_pow]
    exact H.continuous_invFun.iterate (n + 1)

private lemma homeomorph_zpow_add_one {α : Type*} [TopologicalSpace α] (H : α ≃ₜ α) (k : ℤ)
    (z : α) : (H.toEquiv ^ (k + 1)) z = H ((H.toEquiv ^ k) z) := by
  rw [add_comm k 1, zpow_add, Equiv.Perm.mul_apply, zpow_one]
  rfl

private lemma homeomorph_zpow_ofNat {α : Type*} [TopologicalSpace α] (H : α ≃ₜ α) (n : ℕ)
    (z : α) : (H.toEquiv ^ (n : ℤ)) z = H^[n] z := by
  rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]; rfl

private lemma homeomorph_zpow_neg {α : Type*} [TopologicalSpace α] (H : α ≃ₜ α) (n : ℕ)
    (z : α) : (H.toEquiv ^ (-(n : ℤ))) z = H.symm^[n] z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.cast_succ, neg_add, add_comm (-(n : ℤ)) (-1), zpow_add, Equiv.Perm.mul_apply,
      ih, zpow_neg_one, Function.iterate_succ_apply']
    rfl

/-- Strict monotonicity on `[a, b]` from continuity and injectivity with `f a < f b`. -/
theorem strictMonoOn_of_continuousOn_injOn_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b)) (hinj : Set.InjOn f (Set.Icc a b))
    (hfb : f a < f b) : StrictMonoOn f (Set.Icc a b) := by
  intro x hx y hy hxy
  rcases lt_trichotomy (f x) (f y) with hlt | heq | hgt
  · exact hlt
  · exact absurd (hinj hx hy heq) hxy.ne
  · exfalso
    rcases le_total (f a) (f y) with hay | hya
    · obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc hx.1
        (hcont.mono (Set.Icc_subset_Icc_right hx.2)) ⟨hay, hgt.le⟩
      have hcy : c = y := hinj (Set.Icc_subset_Icc_right hx.2 hc) hy hfc
      linarith [hc.2, hxy]
    · obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc hy.2
        (hcont.mono (Set.Icc_subset_Icc_left (b := b) hy.1)) ⟨hya, hfb.le⟩
      have hca : c = a := hinj (Set.Icc_subset_Icc_left (b := b) hy.1 hc)
        (Set.left_mem_Icc.mpr hab) hfc
      linarith [hc.1, hy.1, hxy, hx.1]

/-- Strict monotonicity on `[0, ∞)` from strict monotonicity on each unit interval `[n, n + 1]`. -/
theorem strictMonoOn_Ici_of_Icc_steps {ψ : ℝ → ℝ}
    (hstep : ∀ n : ℕ, StrictMonoOn ψ (Set.Icc (n : ℝ) (n + 1))) :
    StrictMonoOn ψ (Set.Ici (0 : ℝ)) := by
  have hnat : ∀ n : ℕ, ψ n ≤ ψ (n + 1) := fun n ↦
    (hstep n ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)).le
  have hnat_mono : Monotone (fun n : ℕ ↦ ψ n) :=
    monotone_nat_of_le_succ fun n ↦ by simpa [Nat.cast_add, Nat.cast_one] using hnat n
  intro t₁ ht₁ t₂ ht₂ hlt
  obtain ⟨n₁, hn₁⟩ := Int.eq_ofNat_of_zero_le (Int.floor_nonneg.mpr ht₁)
  obtain ⟨n₂, hn₂⟩ := Int.eq_ofNat_of_zero_le (Int.floor_nonneg.mpr (ht₁.trans hlt.le))
  have ht₁_low : (n₁ : ℝ) ≤ t₁ := by exact_mod_cast hn₁ ▸ Int.floor_le t₁
  have ht₁_hi : t₁ < (n₁ : ℝ) + 1 := by
    have h := Int.lt_floor_add_one t₁
    rw [hn₁, Int.cast_natCast] at h; exact h
  have ht₂_low : (n₂ : ℝ) ≤ t₂ := by exact_mod_cast hn₂ ▸ Int.floor_le t₂
  have ht₂_hi : t₂ < (n₂ : ℝ) + 1 := by
    have h := Int.lt_floor_add_one t₂
    rw [hn₂, Int.cast_natCast] at h; exact h
  have hfl_le : Int.floor t₁ ≤ Int.floor t₂ := Int.floor_mono hlt.le
  have hn_le : n₁ ≤ n₂ := by omega
  rcases eq_or_lt_of_le hn_le with rfl | hn_lt
  · exact hstep n₁ ⟨ht₁_low, ht₁_hi.le⟩ ⟨ht₂_low, ht₂_hi.le⟩ hlt
  · have h1 : ψ t₁ < ψ (n₁ + 1 : ℕ) := by
      simpa using hstep n₁ ⟨ht₁_low, ht₁_hi.le⟩ ⟨by linarith, le_rfl⟩ ht₁_hi
    have h2 : ψ (n₁ + 1 : ℕ) ≤ ψ n₂ := hnat_mono hn_lt
    have h3 : ψ n₂ ≤ ψ t₂ := by
      rcases eq_or_lt_of_le ht₂_low with rfl | hgt
      · exact le_rfl
      · exact (hstep n₂ ⟨le_rfl, by linarith⟩ ⟨ht₂_low, ht₂_hi.le⟩ hgt).le
    exact h1.trans_le (h2.trans h3)

/-- Convex combination `(1 - u) * s₀ + u * s₁` stays inside `[c, d)` for `u ∈ [0, 1]`. -/
theorem convex_comb_Ico {s₀ s₁ c d u : ℝ} (hs : s₀ < s₁) (hc : c ≤ s₀) (hd : s₁ < d)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : (1 - u) * s₀ + u * s₁ ∈ Set.Ico c d :=
  ⟨by nlinarith [hs, hu0, hu1, hc], (by nlinarith [hs, hu0, hu1] : _ ≤ s₁).trans_lt hd⟩

/-- Exponential contraction toward `0` on `[-r₀, 0)` under iteration of `T`. -/
theorem contractingInterval_iter_neg {T : ℝ → ℝ} {r₀ μ : ℝ} (hμ1 : 1 < μ)
    (hT : ∀ x ∈ Set.Ico (-r₀) 0, x < T x ∧ T x < 0 ∧ |T x| ≤ μ⁻¹ * |x|)
    {y : ℝ} (hy : y ∈ Set.Ico (-r₀) 0) :
    (∀ n : ℕ, T^[n] y ∈ Set.Ico (-r₀) 0 ∧ |T^[n] y| ≤ μ⁻¹ ^ n * |y|) ∧
      Filter.Tendsto (fun n : ℕ ↦ T^[n] y) Filter.atTop (𝓝 0) := by
  have hmem : ∀ n : ℕ, T^[n] y ∈ Set.Ico (-r₀) 0 := fun n ↦ by
    induction n with
    | zero => exact hy
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨ih.1.trans (hT _ ih).1.le, (hT _ ih).2.1⟩
  have hbd : ∀ n : ℕ, |T^[n] y| ≤ μ⁻¹ ^ n * |y| := fun n ↦ by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (hT _ (hmem m)).2.2.trans
        (mul_le_mul_of_nonneg_left ih (inv_nonneg.mpr (zero_lt_one.trans hμ1).le))
  have hpow : Filter.Tendsto (fun n : ℕ ↦ μ⁻¹ ^ n * |y|) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (zero_lt_one.trans hμ1).le)
      (inv_lt_one_of_one_lt₀ hμ1)).mul_const |y|
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact ⟨fun n ↦ ⟨hmem n, hbd n⟩,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow (fun _ ↦ abs_nonneg _) hbd⟩

/-- Forward iterate coverage of `[-r₀, 0)` from the fundamental interval `[-r₀, T (-r₀))`. -/
theorem contractingInterval_range_cov {T : ℝ → ℝ} {r₀ μ : ℝ} (hr₀ : 0 < r₀) (hμ1 : 1 < μ)
    (hT_cont : Continuous T)
    (hT : ∀ x ∈ Set.Ico (-r₀) 0, x < T x ∧ T x < 0 ∧ |T x| ≤ μ⁻¹ * |x|)
    {x : ℝ} (hx : x ∈ Set.Ico (-r₀) 0) :
    ∃ (n : ℕ) (u : ℝ), 0 ≤ u ∧ u < 1 ∧
      T^[n] ((1 - u) * (-r₀) + u * T (-r₀)) = x := by
  have hlim := (contractingInterval_iter_neg hμ1 hT ⟨le_rfl, neg_lt_zero.mpr hr₀⟩).2
  have hex : ∃ n : ℕ, x < T^[n] (-r₀) := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) (-x) (neg_pos.mpr hx.2)
    have hdist := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_lt] at hdist
    exact ⟨N, by linarith [hdist.1]⟩
  classical
  let m : ℕ := Nat.find hex
  have hm_spec : x < T^[m] (-r₀) := Nat.find_spec hex
  have hm_ne : m ≠ 0 := fun hm0 ↦ by
    rw [hm0, Function.iterate_zero_apply] at hm_spec; linarith [hx.1]
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
  have hn_le : T^[n] (-r₀) ≤ x := by
    by_contra hlt
    exact absurd (lt_of_not_ge hlt) (Nat.find_min hex (by omega))
  rw [hn, Function.iterate_succ_apply] at hm_spec
  have hlt_s01 : -r₀ < T (-r₀) := (hT (-r₀) ⟨le_rfl, neg_lt_zero.mpr hr₀⟩).1
  obtain ⟨θ, hθ_mem, hθ_eq⟩ := intermediate_value_Icc hlt_s01.le
    (hT_cont.iterate n).continuousOn ⟨hn_le, hm_spec.le⟩
  have hθ_lt : θ < T (-r₀) := lt_of_le_of_ne hθ_mem.2 fun h ↦ by
    rw [← h, hθ_eq] at hm_spec; exact lt_irrefl _ hm_spec
  let u : ℝ := (θ - (-r₀)) / (T (-r₀) - (-r₀))
  have hden : 0 < T (-r₀) - (-r₀) := sub_pos.mpr hlt_s01
  have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hθ_mem.1) hden.le
  have hu1 : u < 1 := (div_lt_one hden).mpr (by linarith)
  have hLu : (1 - u) * (-r₀) + u * T (-r₀) = θ := by
    dsimp [u]; field_simp [hden.ne']; ring
  exact ⟨n, u, hu0, hu1, by rw [hLu, hθ_eq]⟩

/-- Squeeze limit at `Filter.atBot` controlled by converging sequences `l, u : ℕ → ℝ` indexed by
`Int.floor t = -(k : ℤ)`. -/
theorem tendsto_atBot_of_squeeze {α : ℝ → ℝ} {l u : ℕ → ℝ} {L : ℝ}
    (hl : Filter.Tendsto l Filter.atTop (𝓝 L))
    (hu : Filter.Tendsto u Filter.atTop (𝓝 L))
    (hsq : ∀ t : ℝ, t < 0 → ∃ k : ℕ, Int.floor t = -(k : ℤ) ∧ l k ≤ α t ∧ α t ≤ u k) :
    Filter.Tendsto α Filter.atBot (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp hl) ε hε
  obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp hu) ε hε
  rw [Filter.eventually_atBot]
  refine ⟨-((max N0 N1 + 1 : ℕ) : ℝ), fun t ht ↦ ?_⟩
  have ht0 : t < 0 := by linarith [show (0 : ℝ) < ((max N0 N1 + 1 : ℕ) : ℝ) by positivity]
  obtain ⟨k, hfl, hlo, hhi⟩ := hsq t ht0
  have hk_ge : max N0 N1 ≤ k := by
    have hfl_le : Int.floor t ≤ -((max N0 N1 + 1 : ℕ) : ℤ) := by
      rw [Int.floor_le_iff, Int.cast_neg, Int.cast_natCast]; linarith
    omega
  have ha := hN0 k (hk_ge.trans' (le_max_left _ _))
  have hb := hN1 k (hk_ge.trans' (le_max_right _ _))
  rw [Real.dist_eq, abs_lt] at ha hb ⊢
  exact ⟨by linarith, by linarith⟩

end IntervalHelpers

section IntervalCompactification

/-- Explicit strictly increasing homeomorphism between `(0, 1)` and `ℝ`. -/
noncomputable def unitIntervalEquivReal : Set.Ioo (0 : ℝ) 1 ≃ₜ ℝ where
  toFun s := if s.1 ≤ 1 / 2 then 2 - 1 / s.1 else 1 / (1 - s.1) - 2
  invFun t := ⟨if t ≤ 0 then 1 / (2 - t) else 1 - 1 / (t + 2), by
    split_ifs with ht
    · exact ⟨div_pos one_pos (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
    · have ht' : 0 < t := lt_of_not_ge ht
      exact ⟨sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith)),
        sub_lt_self _ (div_pos one_pos (by linarith))⟩⟩
  left_inv s := by
    ext
    dsimp only
    have hs0 : 0 < s.1 := s.2.1
    have hs1 : 0 < 1 - s.1 := sub_pos.mpr s.2.2
    split_ifs with h1 h2 h2
    · field_simp [hs0.ne']; ring
    · exfalso; exact h2 (sub_nonpos.mpr ((le_div_iff₀ hs0).mpr (by linarith)))
    · exfalso
      have hlt : 2 < 1 / (1 - s.1) := (lt_div_iff₀ hs1).mpr (by linarith)
      linarith
    · field_simp [hs1.ne']; ring
  right_inv t := by
    dsimp only
    split_ifs with h1 h2 h2
    · have hne : (2 - t : ℝ) ≠ 0 := by linarith
      field_simp [hne]; ring
    · exfalso
      have : 1 / (2 - t) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      exact h2 this
    · exfalso
      have h1' : 0 < t := lt_of_not_ge h1
      have : 1 / (t + 2) < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
      linarith
    · have hne : (t + 2 : ℝ) ≠ 0 := by linarith
      field_simp [hne]; ring
  continuous_toFun := by
    refine continuous_if_le continuous_subtype_val continuous_const ?_ ?_ (fun s hs ↦ ?_)
    · exact continuousOn_const.sub
        (continuousOn_const.div continuous_subtype_val.continuousOn fun s _ ↦ s.2.1.ne')
    · exact (continuousOn_const.div
        (continuousOn_const.sub continuous_subtype_val.continuousOn)
          fun s _ ↦ (sub_pos.mpr s.2.2).ne').sub continuousOn_const
    · have hs' : s.1 = 1 / 2 := hs
      norm_num [hs']
  continuous_invFun := by
    refine Continuous.subtype_mk
      (continuous_if_le continuous_id continuous_const ?_ ?_ (fun t ht ↦ ?_)) _
    · exact continuousOn_const.div (continuousOn_const.sub continuousOn_id)
        fun t ht ↦ by have : t ≤ 0 := ht; linarith
    · exact continuousOn_const.sub (continuousOn_const.div
        (continuousOn_id.add continuousOn_const) fun t ht ↦ by have : 0 ≤ t := ht; linarith)
    · have ht' : t = 0 := ht
      norm_num [ht']

/-- Strict monotonicity of `unitIntervalEquivReal`. -/
theorem unitIntervalEquivReal_strictMono : StrictMono unitIntervalEquivReal := by
  intro s₁ s₂ hlt
  dsimp [unitIntervalEquivReal]
  have hs₁ := s₁.2; have hs₂ := s₂.2
  split_ifs with h1 h2 h2
  · have hdiv : 1 / s₂.1 < 1 / s₁.1 := one_div_lt_one_div_of_lt hs₁.1 hlt
    linarith
  · have hle1 : 2 - 1 / s₁.1 ≤ 0 := by rw [sub_nonpos, le_div_iff₀ hs₁.1]; linarith
    have hgt2 : 0 < 1 / (1 - s₂.1) - 2 := by
      have : s₂.1 > 1 / 2 := not_le.mp h2
      rw [sub_pos, lt_div_iff₀ (sub_pos.mpr hs₂.2)]; linarith
    linarith
  · exfalso; have : s₁.1 < s₂.1 := hlt; linarith
  · have hdiv : 1 / (1 - s₁.1) < 1 / (1 - s₂.1) := by
      apply one_div_lt_one_div_of_lt (sub_pos.mpr hs₂.2)
      have : s₁.1 < s₂.1 := hlt; linarith
    linarith

private lemma tendsto_unitIntervalEquivReal_zero :
    Filter.Tendsto (fun s : ℝ ↦ if h : s ∈ Set.Ioo (0 : ℝ) 1 then
        unitIntervalEquivReal ⟨s, h⟩ else 0) (𝓝[Set.Ioo 0 1] 0) Filter.atBot := by
  rw [Filter.tendsto_atBot]
  intro b
  let δ : ℝ := min (1 / 2) (1 / (max (-b) 0 + 3))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ_pos, fun s hs hsIoo ↦ ?_⟩
  have hdif : (if h : s ∈ Set.Ioo (0 : ℝ) 1 then unitIntervalEquivReal ⟨s, h⟩ else 0) =
      unitIntervalEquivReal ⟨s, hsIoo⟩ := by split_ifs; rfl
  rw [hdif]
  rw [Real.dist_eq, sub_zero, abs_of_pos hsIoo.1] at hs
  have hs_le : s ≤ 1 / 2 := (hs.trans_le (min_le_left _ _)).le
  have hs_lt : s < 1 / (max (-b) 0 + 3) := hs.trans_le (min_le_right _ _)
  dsimp [unitIntervalEquivReal]
  split_ifs with hhalf
  · have hmul : (max (-b) 0 + 3) * s < 1 := by
      rw [mul_comm]; exact (lt_div_iff₀ (by positivity : 0 < max (-b) 0 + 3)).mp hs_lt
    have hdiv : max (-b) 0 + 3 < 1 / s := (lt_div_iff₀ hsIoo.1).mpr hmul
    linarith [le_max_left (-b) 0]
  · exact absurd hs_le hhalf

private lemma tendsto_unitIntervalEquivReal_one :
    Filter.Tendsto (fun s : ℝ ↦ if h : s ∈ Set.Ioo (0 : ℝ) 1 then
        unitIntervalEquivReal ⟨s, h⟩ else 0) (𝓝[Set.Ioo 0 1] 1) Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  let δ : ℝ := min (1 / 2) (1 / (max b 0 + 3))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ_pos, fun s hs hsIoo ↦ ?_⟩
  have hdif : (if h : s ∈ Set.Ioo (0 : ℝ) 1 then unitIntervalEquivReal ⟨s, h⟩ else 0) =
      unitIntervalEquivReal ⟨s, hsIoo⟩ := by split_ifs; rfl
  rw [hdif]
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hsIoo.2), neg_sub] at hs
  have hs_gt : ¬ (s ≤ 1 / 2) := by linarith [hs.trans_le (min_le_left _ _)]
  have hs_lt : 1 - s < 1 / (max b 0 + 3) := hs.trans_le (min_le_right _ _)
  dsimp [unitIntervalEquivReal]
  split_ifs with hhalf
  · exact absurd hhalf hs_gt
  · have hmul : (max b 0 + 3) * (1 - s) < 1 := by
      rw [mul_comm]; exact (lt_div_iff₀ (by positivity : 0 < max b 0 + 3)).mp hs_lt
    have hdiv : max b 0 + 3 < 1 / (1 - s) := (lt_div_iff₀ (sub_pos.mpr hsIoo.2)).mpr hmul
    linarith [le_max_left b 0]

/-- Compactification of a two-ended curve `f : ℝ → α` onto `Set.Icc (0 : ℝ) 1` attaching `p₀` at
`0` (`t → -∞`) and `p₁` at `1` (`t → +∞`). -/
noncomputable def compactifyIcc {α : Type*} (f : ℝ → α) (p₀ p₁ : α)
    (s : Set.Icc (0 : ℝ) 1) : α :=
  if hs0 : (s : ℝ) = 0 then p₀ else if hs1 : (s : ℝ) = 1 then p₁ else
    f (unitIntervalEquivReal ⟨s.1, lt_of_le_of_ne s.2.1 (Ne.symm hs0),
      lt_of_le_of_ne s.2.2 hs1⟩)

/-- Definitional equation for `compactifyIcc`. -/
lemma compactifyIcc_def {α : Type*} (f : ℝ → α) (p₀ p₁ : α) (s : Set.Icc (0 : ℝ) 1) :
    compactifyIcc f p₀ p₁ s =
      if hs0 : (s : ℝ) = 0 then p₀ else if hs1 : (s : ℝ) = 1 then p₁ else
        f (unitIntervalEquivReal ⟨s.1, lt_of_le_of_ne s.2.1 (Ne.symm hs0),
          lt_of_le_of_ne s.2.2 hs1⟩) := rfl

/-- Evaluation of `compactifyIcc` when `(s : ℝ) = 0`. -/
lemma compactifyIcc_of_val_eq_zero {α : Type*} (f : ℝ → α) (p₀ p₁ : α)
    {s : Set.Icc (0 : ℝ) 1} (hs : s.1 = 0) : compactifyIcc f p₀ p₁ s = p₀ := by
  simp only [compactifyIcc_def, hs, ↓reduceDIte]

/-- Evaluation of `compactifyIcc` when `(s : ℝ) = 1`. -/
lemma compactifyIcc_of_val_eq_one {α : Type*} (f : ℝ → α) (p₀ p₁ : α)
    {s : Set.Icc (0 : ℝ) 1} (hs : s.1 = 1) : compactifyIcc f p₀ p₁ s = p₁ := by
  simp only [compactifyIcc_def, hs, one_ne_zero, ↓reduceDIte]

/-- Evaluation of `compactifyIcc` on interior parameter values `s.1 ∈ Set.Ioo 0 1`. -/
lemma compactifyIcc_of_mem_Ioo {α : Type*} (f : ℝ → α) (p₀ p₁ : α)
    {s : Set.Icc (0 : ℝ) 1} (hs : s.1 ∈ Set.Ioo (0 : ℝ) 1) :
    compactifyIcc f p₀ p₁ s = f (unitIntervalEquivReal ⟨s.1, hs⟩) := by
  simp only [compactifyIcc_def, hs.1.ne', hs.2.ne, ↓reduceDIte]

/-- Left endpoint evaluation for `compactifyIcc`. -/
@[simp, grind =] lemma compactifyIcc_zero {α : Type*} (f : ℝ → α) (p₀ p₁ : α) :
    compactifyIcc f p₀ p₁ ⟨0, le_rfl, zero_le_one⟩ = p₀ :=
  compactifyIcc_of_val_eq_zero f p₀ p₁ rfl

/-- Right endpoint evaluation for `compactifyIcc`. -/
@[simp, grind =] lemma compactifyIcc_one {α : Type*} (f : ℝ → α) (p₀ p₁ : α) :
    compactifyIcc f p₀ p₁ ⟨1, zero_le_one, le_rfl⟩ = p₁ :=
  compactifyIcc_of_val_eq_one f p₀ p₁ rfl

/-- Continuity of `compactifyIcc f p₀ p₁` on `[0, 1]` from asymptotic endpoint limits. -/
theorem continuous_compactifyIcc {α : Type*} [TopologicalSpace α] {f : ℝ → α} {p₀ p₁ : α}
    (hf : Continuous f) (hbot : Filter.Tendsto f Filter.atBot (𝓝 p₀))
    (htop : Filter.Tendsto f Filter.atTop (𝓝 p₁)) :
    Continuous (compactifyIcc f p₀ p₁) := by
  rw [continuous_iff_continuousAt]
  intro s₀
  by_cases hs0 : (s₀ : ℝ) = 0
  · have hcomp := hbot.comp tendsto_unitIntervalEquivReal_zero
    have hg0 : compactifyIcc f p₀ p₁ s₀ = p₀ := compactifyIcc_of_val_eq_zero f p₀ p₁ hs0
    rw [ContinuousAt, hg0, Filter.tendsto_def]
    intro U hU
    obtain ⟨δ, hδ, hδ_sub⟩ :=
      Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (hcomp hU))
    refine Metric.eventually_nhds_iff.mpr ⟨min δ 1, lt_min hδ zero_lt_one, fun s hs ↦ ?_⟩
    by_cases hs' : (s : ℝ) = 0
    · rw [compactifyIcc_of_val_eq_zero f p₀ p₁ hs']; exact mem_of_mem_nhds hU
    · have hdist : dist s.1 0 < min δ 1 := by simpa [Subtype.dist_eq, hs0] using hs
      have hs_pos : 0 < s.1 := lt_of_le_of_ne s.2.1 (Ne.symm hs')
      have hs_lt1 : s.1 < 1 := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos] at hdist
        exact hdist.trans_le (min_le_right _ _)
      have hIoo : s.1 ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs_pos, hs_lt1⟩
      have hmem := hδ_sub (hdist.trans_le (min_le_left _ _)) hIoo
      simp only [Function.comp_apply, hIoo, ↓reduceDIte] at hmem
      rw [compactifyIcc_of_mem_Ioo f p₀ p₁ hIoo]
      exact hmem
  · by_cases hs1 : (s₀ : ℝ) = 1
    · have hcomp := htop.comp tendsto_unitIntervalEquivReal_one
      have hg1 : compactifyIcc f p₀ p₁ s₀ = p₁ := compactifyIcc_of_val_eq_one f p₀ p₁ hs1
      rw [ContinuousAt, hg1, Filter.tendsto_def]
      intro U hU
      obtain ⟨δ, hδ, hδ_sub⟩ :=
        Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (hcomp hU))
      refine Metric.eventually_nhds_iff.mpr ⟨min δ 1, lt_min hδ zero_lt_one, fun s hs ↦ ?_⟩
      by_cases hs' : (s : ℝ) = 1
      · rw [compactifyIcc_of_val_eq_one f p₀ p₁ hs']; exact mem_of_mem_nhds hU
      · have hdist : dist s.1 1 < min δ 1 := by simpa [Subtype.dist_eq, hs1] using hs
        have hs_lt1 : s.1 < 1 := lt_of_le_of_ne s.2.2 hs'
        have hs_pos : 0 < s.1 := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt1), neg_sub] at hdist
          linarith [hdist.trans_le (min_le_right _ _)]
        have hIoo : s.1 ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs_pos, hs_lt1⟩
        have hmem := hδ_sub (hdist.trans_le (min_le_left _ _)) hIoo
        simp only [Function.comp_apply, hIoo, ↓reduceDIte] at hmem
        rw [compactifyIcc_of_mem_Ioo f p₀ p₁ hIoo]
        exact hmem
    · have hs₀_Ioo : s₀.1 ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne s₀.2.1 (Ne.symm hs0), lt_of_le_of_ne s₀.2.2 hs1⟩
      have hnbd : (Subtype.val ⁻¹' Set.Ioo (0 : ℝ) 1 : Set (Set.Icc (0 : ℝ) 1)) ∈ 𝓝 s₀ :=
        (isOpen_Ioo.preimage continuous_subtype_val).mem_nhds hs₀_Ioo
      let j : Set.Icc (0 : ℝ) 1 → Set.Ioo (0 : ℝ) 1 := fun s ↦
        if h : s.1 ∈ Set.Ioo 0 1 then ⟨s.1, h⟩ else ⟨1 / 2, by norm_num, by norm_num⟩
      have hj_eq : ∀ {s : Set.Icc (0 : ℝ) 1} (hs : s.1 ∈ Set.Ioo (0 : ℝ) 1),
          j s = ⟨s.1, hs⟩ := fun hs ↦ by dsimp only [j]; split_ifs; rfl
      have hj : ContinuousAt j s₀ := by
        rw [ContinuousAt, tendsto_subtype_rng, hj_eq hs₀_Ioo]
        refine continuous_subtype_val.continuousAt.tendsto.congr' ?_
        filter_upwards [hnbd] with s hs
        rw [hj_eq hs]
      have hcomp_at : ContinuousAt (fun s ↦ f (unitIntervalEquivReal (j s))) s₀ :=
        (hf.comp unitIntervalEquivReal.continuous).continuousAt.comp hj
      refine hcomp_at.congr ?_
      filter_upwards [hnbd] with s hs
      rw [hj_eq hs, compactifyIcc_of_mem_Ioo f p₀ p₁ hs]

/-- Exact image of `compactifyIcc f p₀ p₁`. -/
theorem range_compactifyIcc {α : Type*} (f : ℝ → α) (p₀ p₁ : α) :
    Set.range (compactifyIcc f p₀ p₁) = insert p₀ (insert p₁ (Set.range f)) := by
  ext z
  constructor
  · rintro ⟨s, rfl⟩
    by_cases hs0 : s.1 = 0
    · exact Or.inl (compactifyIcc_of_val_eq_zero f p₀ p₁ hs0)
    · by_cases hs1 : s.1 = 1
      · exact Or.inr (Or.inl (compactifyIcc_of_val_eq_one f p₀ p₁ hs1))
      · exact Or.inr (Or.inr ⟨_, (compactifyIcc_of_mem_Ioo f p₀ p₁
          ⟨lt_of_le_of_ne s.2.1 (Ne.symm hs0), lt_of_le_of_ne s.2.2 hs1⟩).symm⟩)
  · rintro (rfl | rfl | ⟨t, rfl⟩)
    · exact ⟨⟨0, le_rfl, zero_le_one⟩, compactifyIcc_zero f _ _⟩
    · exact ⟨⟨1, zero_le_one, le_rfl⟩, compactifyIcc_one f _ _⟩
    · let s₀ := unitIntervalEquivReal.symm t
      refine ⟨⟨s₀.1, s₀.2.1.le, s₀.2.2.le⟩, ?_⟩
      rw [compactifyIcc_of_mem_Ioo f p₀ p₁ s₀.2]
      exact congr_arg f (unitIntervalEquivReal.apply_symm_apply t)

/-- Set membership preservation for `compactifyIcc`. -/
theorem compactifyIcc_mem_of_subset {α : Type*} {f : ℝ → α} {p₀ p₁ : α} {S : Set α}
    (hp₀ : p₀ ∈ S) (hp₁ : p₁ ∈ S) (hf : ∀ t : ℝ, f t ∈ S) (s : Set.Icc (0 : ℝ) 1) :
    compactifyIcc f p₀ p₁ s ∈ S := by
  by_cases hs0 : s.1 = 0
  · rwa [compactifyIcc_of_val_eq_zero f p₀ p₁ hs0]
  · by_cases hs1 : s.1 = 1
    · rwa [compactifyIcc_of_val_eq_one f p₀ p₁ hs1]
    · rw [compactifyIcc_of_mem_Ioo f p₀ p₁
        ⟨lt_of_le_of_ne s.2.1 (Ne.symm hs0), lt_of_le_of_ne s.2.2 hs1⟩]
      exact hf _

/-- Transfer strict monotonicity of `φ ∘ f` (with endpoint ordering) to `compactifyIcc`. -/
theorem strictMono_comp_compactifyIcc {α : Type*} {f : ℝ → α} {p₀ p₁ : α} (φ : α → ℝ)
    (hmono : StrictMono (fun t ↦ φ (f t))) (hlow : ∀ t, φ p₀ < φ (f t))
    (hhi : ∀ t, φ (f t) < φ p₁) (hend : φ p₀ < φ p₁) :
    StrictMono (fun s ↦ φ (compactifyIcc f p₀ p₁ s)) := by
  intro s₁ s₂ hlt
  dsimp only
  rcases eq_or_lt_of_le s₁.2.1 with h10 | h1pos <;>
    rcases eq_or_lt_of_le s₂.2.2 with h21 | h2lt1
  · rw [compactifyIcc_of_val_eq_zero f p₀ p₁ h10.symm,
      compactifyIcc_of_val_eq_one f p₀ p₁ h21]
    exact hend
  · rw [compactifyIcc_of_val_eq_zero f p₀ p₁ h10.symm,
      compactifyIcc_of_mem_Ioo f p₀ p₁ ⟨lt_of_le_of_lt s₁.2.1 hlt, h2lt1⟩]
    exact hlow _
  · rw [compactifyIcc_of_mem_Ioo f p₀ p₁ ⟨h1pos, lt_of_lt_of_le hlt s₂.2.2⟩,
      compactifyIcc_of_val_eq_one f p₀ p₁ h21]
    exact hhi _
  · rw [compactifyIcc_of_mem_Ioo f p₀ p₁ ⟨h1pos, lt_of_lt_of_le hlt s₂.2.2⟩,
      compactifyIcc_of_mem_Ioo f p₀ p₁ ⟨lt_trans h1pos hlt, h2lt1⟩]
    exact hmono (unitIntervalEquivReal_strictMono hlt)

/-- Transfer strict antitonicity of `φ ∘ f` (with endpoint ordering) to `compactifyIcc`. -/
theorem strictAnti_comp_compactifyIcc {α : Type*} {f : ℝ → α} {p₀ p₁ : α} (φ : α → ℝ)
    (hanti : StrictAnti (fun t ↦ φ (f t))) (hlow : ∀ t, φ (f t) < φ p₀)
    (hhi : ∀ t, φ p₁ < φ (f t)) (hend : φ p₁ < φ p₀) :
    StrictAnti (fun s ↦ φ (compactifyIcc f p₀ p₁ s)) :=
  fun _ _ h ↦ neg_lt_neg_iff.mp <|
    strictMono_comp_compactifyIcc (fun z ↦ -φ z) (fun _ _ hlt ↦ neg_lt_neg (hanti hlt))
      (fun t ↦ neg_lt_neg (hlow t)) (fun t ↦ neg_lt_neg (hhi t)) (neg_lt_neg hend) h

end IntervalCompactification

section PiecewiseOrbitCurve

/-- Flow-conjugate curve glued from a fundamental-domain curve `g : ℝ → α` interpolating `s₀` to
`s₁` with `H (g s₀) = g s₁`. -/
noncomputable def piecewiseOrbitCurve {α : Type*} [TopologicalSpace α] (H : α ≃ₜ α)
    (g : ℝ → α) (s₀ s₁ t : ℝ) : α :=
  (H.toEquiv ^ Int.floor t) (g ((1 - Int.fract t) * s₀ + Int.fract t * s₁))

/-- Definitional equation for `piecewiseOrbitCurve`. -/
lemma piecewiseOrbitCurve_def {α : Type*} [TopologicalSpace α] (H : α ≃ₜ α)
    (g : ℝ → α) (s₀ s₁ t : ℝ) :
    piecewiseOrbitCurve H g s₀ s₁ t =
      (H.toEquiv ^ Int.floor t) (g ((1 - Int.fract t) * s₀ + Int.fract t * s₁)) := rfl

/-- Flow conjugacy: shifting the parameter by `1` applies `H`. -/
theorem piecewiseOrbitCurve_add_one {α : Type*} [TopologicalSpace α] (H : α ≃ₜ α)
    (g : ℝ → α) (s₀ s₁ t : ℝ) :
    piecewiseOrbitCurve H g s₀ s₁ (t + 1) = H (piecewiseOrbitCurve H g s₀ s₁ t) := by
  dsimp [piecewiseOrbitCurve]
  rw [Int.floor_add_one, Int.fract_add_one, homeomorph_zpow_add_one]

/-- Inverse flow conjugacy: applying `H.symm` shifts the parameter by `-1`. -/
theorem piecewiseOrbitCurve_symm_sub_one {α : Type*} [TopologicalSpace α] (H : α ≃ₜ α)
    (g : ℝ → α) (s₀ s₁ t : ℝ) :
    H.symm (piecewiseOrbitCurve H g s₀ s₁ t) = piecewiseOrbitCurve H g s₀ s₁ (t - 1) := by
  apply H.injective
  rw [H.apply_symm_apply, ← piecewiseOrbitCurve_add_one, sub_add_cancel]

/-- Forward `H^[k]` evaluation along `piecewiseOrbitCurve`. -/
theorem piecewiseOrbitCurve_iterate {α : Type*} [TopologicalSpace α] (H : α ≃ₜ α)
    (g : ℝ → α) (s₀ s₁ : ℝ) (k : ℕ) (t : ℝ) :
    H^[k] (piecewiseOrbitCurve H g s₀ s₁ t) = piecewiseOrbitCurve H g s₀ s₁ (t + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc, piecewiseOrbitCurve_add_one, Function.iterate_succ_apply', ih]

/-- Backward `H.symm^[k]` evaluation along `piecewiseOrbitCurve`. -/
theorem piecewiseOrbitCurve_symm_iterate {α : Type*} [TopologicalSpace α] (H : α ≃ₜ α)
    (g : ℝ → α) (s₀ s₁ : ℝ) (k : ℕ) (t : ℝ) :
    H.symm^[k] (piecewiseOrbitCurve H g s₀ s₁ t) = piecewiseOrbitCurve H g s₀ s₁ (t - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Nat.cast_succ, piecewiseOrbitCurve_symm_sub_one]
    ring_nf

/-- Explicit nonnegative evaluation formula on `[n, n + 1)`. -/
theorem piecewiseOrbitCurve_nonneg_eval {α : Type*} [TopologicalSpace α] (H : α ≃ₜ α)
    (g : ℝ → α) (s₀ s₁ : ℝ) {n : ℕ} {t : ℝ} (hnt : (n : ℝ) ≤ t) (htn1 : t < (n : ℝ) + 1) :
    piecewiseOrbitCurve H g s₀ s₁ t = H^[n] (g ((1 - (t - n)) * s₀ + (t - n) * s₁)) := by
  have hfl : Int.floor t = n := Int.floor_eq_iff.mpr ⟨hnt, htn1⟩
  have hfr : Int.fract t = t - n := by rw [Int.fract, hfl, Int.cast_natCast]
  rw [piecewiseOrbitCurve_def, hfl, hfr, homeomorph_zpow_ofNat H n]

/-- Explicit negative evaluation formula for `Int.floor t = -(k : ℤ)`. -/
theorem piecewiseOrbitCurve_neg_eval {α : Type*} [TopologicalSpace α] (H : α ≃ₜ α)
    (g : ℝ → α) (s₀ s₁ : ℝ) {k : ℕ} {t : ℝ} (hfl : Int.floor t = -(k : ℤ)) :
    piecewiseOrbitCurve H g s₀ s₁ t =
      H.symm^[k] (g ((1 - Int.fract t) * s₀ + Int.fract t * s₁)) := by
  rw [piecewiseOrbitCurve_def, hfl, homeomorph_zpow_neg H k]

/-- Continuity of `piecewiseOrbitCurve H g s₀ s₁` whenever `g` is continuous and `H (g s₀) = g s₁`.
-/
theorem piecewiseOrbitCurve_continuous {α : Type*} [TopologicalSpace α] (H : α ≃ₜ α)
    {g : ℝ → α} (hg : Continuous g) {s₀ s₁ : ℝ} (hstep : H (g s₀) = g s₁) :
    Continuous (piecewiseOrbitCurve H g s₀ s₁) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  let L : ℝ → ℝ := fun u ↦ (1 - u) * s₀ + u * s₁
  have hL : g (L 1) = H (g (L 0)) := by simp [L, hstep]
  by_cases hInt : ∃ n : ℤ, t₀ = n
  · rcases hInt with ⟨n, rfl⟩
    have hleft : ContinuousOn (piecewiseOrbitCurve H g s₀ s₁) (Set.Icc ((n : ℝ) - 1) n) := by
      refine ((homeomorph_zpow_continuous H (n - 1)).comp
        (hg.comp (by fun_prop :
          Continuous fun t ↦ L (t - ((n - 1 : ℤ) : ℝ))))).continuousOn.congr ?_
      intro t ht
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · dsimp [piecewiseOrbitCurve]
        have h1 : (n : ℝ) - ((n - 1 : ℤ) : ℝ) = 1 := by push_cast; ring
        rw [Int.floor_intCast, Int.fract_intCast, h1, hL,
          show (1 - (0 : ℝ)) * s₀ + 0 * s₁ = L 0 from rfl]
        calc (H.toEquiv ^ n) (g (L 0))
            = (H.toEquiv ^ (n - 1 + 1)) (g (L 0)) := by rw [sub_add_cancel]
          _ = (H.toEquiv ^ (n - 1)) (H (g (L 0))) := by
            rw [zpow_add, Equiv.Perm.mul_apply, zpow_one]; rfl
      · have hfl : Int.floor t = n - 1 := by
          rw [Int.floor_eq_iff, Int.cast_sub, Int.cast_one]; exact ⟨ht.1, by linarith⟩
        dsimp [piecewiseOrbitCurve, L]; rw [Int.fract, hfl]
    have hright : ContinuousOn (piecewiseOrbitCurve H g s₀ s₁) (Set.Icc (n : ℝ) (n + 1)) := by
      refine ((homeomorph_zpow_continuous H n).comp
        (hg.comp (by fun_prop : Continuous fun t ↦ L (t - (n : ℝ))))).continuousOn.congr ?_
      intro t ht
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · dsimp [piecewiseOrbitCurve, L]
        have hfl : Int.floor ((n : ℝ) + 1) = n + 1 := by rw [Int.floor_add_one, Int.floor_intCast]
        have hfr : Int.fract ((n : ℝ) + 1) = 0 := by rw [Int.fract_add_one, Int.fract_intCast]
        rw [hfl, hfr, add_sub_cancel_left, show (1 - (0 : ℝ)) * s₀ + 0 * s₁ = L 0 from rfl, hL,
          zpow_add, Equiv.Perm.mul_apply, zpow_one]; rfl
      · have hfl : Int.floor t = n := Int.floor_eq_iff.mpr ⟨ht.1, hlt⟩
        dsimp [piecewiseOrbitCurve, L]; rw [Int.fract, hfl]
    have hunion : ContinuousOn (piecewiseOrbitCurve H g s₀ s₁)
        (Set.Icc ((n : ℝ) - 1) n ∪ Set.Icc (n : ℝ) (n + 1)) :=
      hleft.union_of_isClosed hright isClosed_Icc isClosed_Icc
    rw [Set.Icc_union_Icc_eq_Icc (by linarith) (by linarith)] at hunion
    exact hunion.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  · have hfl_lt : (Int.floor t₀ : ℝ) < t₀ :=
      lt_of_le_of_ne (Int.floor_le t₀) fun h ↦ hInt ⟨Int.floor t₀, h.symm⟩
    have hfl_gt : t₀ < (Int.floor t₀ : ℝ) + 1 := Int.lt_floor_add_one t₀
    have hloc : ContinuousOn (piecewiseOrbitCurve H g s₀ s₁)
        (Set.Ioo (Int.floor t₀ : ℝ) ((Int.floor t₀ : ℝ) + 1)) := by
      refine ((homeomorph_zpow_continuous H (Int.floor t₀)).comp
        (hg.comp (by fun_prop :
          Continuous fun t ↦ L (t - (Int.floor t₀ : ℝ))))).continuousOn.congr ?_
      intro t ht
      have hfl : Int.floor t = Int.floor t₀ := Int.floor_eq_iff.mpr ⟨ht.1.le, ht.2⟩
      dsimp [piecewiseOrbitCurve, L]; rw [Int.fract, hfl]
    exact hloc.continuousAt (isOpen_Ioo.mem_nhds ⟨hfl_lt, hfl_gt⟩)

end PiecewiseOrbitCurve

end Papers.arxiv_2405_06585
