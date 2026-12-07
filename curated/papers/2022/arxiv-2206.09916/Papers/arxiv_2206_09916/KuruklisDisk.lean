module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amir-Salar Esteki, Hossein Moradian, and Solmaz S. Kia, "The fastest linearly converging
discrete-time average consensus using buffered information", arXiv:2206.09916 (v1),
https://arxiv.org/abs/2206.09916. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.FieldTheory.Separable
public import Papers.arxiv_2206_09916.KuruklisRoots

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Complex.Conformal.Rouche
import TauCeti.Analysis.Polynomial.Order
import TauCeti.Analysis.Polynomial.SimpleRoots.Basic
import TauCeti.RingTheory.Polynomial.Roots

/-!
# Kuruklis Disk Criterion, Monotonicity, and Root-Branch Analysis

This module completes the Kuruklis (1994) root-location, monotonicity, simplicity, and smooth
branch theory for `kuruklisPoly c d = X ^ (d + 1) - X ^ d + C (c : ℂ)` on top of
`Papers.arxiv_2206_09916.KuruklisRoots`:
1. Subcritical Rouché root counting on `‖z‖ = d / (d + 1)` and unique dominant real root.
2. Exact bidirectional Kuruklis disk and unit-disk criteria.
3. Global minimum at `kuruklisCrit d`, strict monotonicity in `c` and `d`, root simplicity away
   from `kuruklisCrit d`, double-root non-separability at `kuruklisCrit d`, local `C¹` root
   curves, and strictly increasing moduli for subdominant branches.
4. Closed-form degree-1 evaluation `kuruklisMaxRootMod c 1`.

## Main declarations

* `Papers.arxiv_2206_09916.kuruklis_unique_large_real_root`,
  `Papers.arxiv_2206_09916.kuruklisMaxRootMod_crit_eq`,
  `Papers.arxiv_2206_09916.kuruklisMaxRootMod_lt_inv_abs_iff`,
  `Papers.arxiv_2206_09916.kuruklis_roots_norm_lt_inv_abs_iff`,
  `Papers.arxiv_2206_09916.kuruklis_roots_norm_lt_one_iff`.
* `Papers.arxiv_2206_09916.div_le_kuruklisMaxRootMod`,
  `Papers.arxiv_2206_09916.kuruklisMaxRootMod_eq_div_iff`,
  `Papers.arxiv_2206_09916.kuruklisMaxRootMod_strictAntiOn`,
  `Papers.arxiv_2206_09916.kuruklisMaxRootMod_strictMonoOn`,
  `Papers.arxiv_2206_09916.kuruklisMaxRootMod_strictAnti_delay`.
* `Papers.arxiv_2206_09916.kuruklis_roots_simple_of_ne_crit`,
  `Papers.arxiv_2206_09916.kuruklisPoly_separable_of_ne_crit`,
  `Papers.arxiv_2206_09916.kuruklisPoly_crit_double_root`,
  `Papers.arxiv_2206_09916.not_separable_kuruklisPoly_crit`,
  `Papers.arxiv_2206_09916.kuruklis_exists_root_curve_of_ne_crit`,
  `Papers.arxiv_2206_09916.kuruklis_other_root_branch_strictMono`,
  `Papers.arxiv_2206_09916.kuruklisMaxRootMod_one_eq`.

## Source correspondence

- `main.tex` (`arXiv:2206.09916v1`, Appendix): `kuruklis_roots_norm_lt_inv_abs_iff`,
  `kuruklisMaxRootMod_lt_inv_abs_iff`, `kuruklis_unique_large_real_root`,
  `div_le_kuruklisMaxRootMod`, `kuruklisMaxRootMod_eq_div_iff`,
  `kuruklisMaxRootMod_strictAntiOn`, `kuruklisPoly_crit_double_root`,
  `not_separable_kuruklisPoly_crit`, `kuruklis_other_root_branch_strictMono`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_09916

open Filter Metric Topology Polynomial
open scoped Polynomial

/-! ### 1. Subcritical Regime (`0 < c < kuruklisCrit d`) via Rouché's Theorem -/

section Subcritical

private lemma strictMonoOn_kuruklisRealEval {d : ℕ} (hd : 1 ≤ d) (c : ℝ) :
    StrictMonoOn (fun x : ℝ ↦ x ^ (d + 1) - x ^ d + c) (Set.Ici ((d : ℝ) / (d + 1))) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ (d + 1) - t ^ d + c)
      ((d + 1 : ℝ) * x ^ d - d * x ^ (d - 1)) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (d + 1)) ((d + 1 : ℕ) * x ^ d) x := by
      simpa using hasDerivAt_pow (d + 1) x
    convert ((h1.sub (hasDerivAt_pow d x)).add (hasDerivAt_const x c)) using 1; push_cast; ring
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici _)
    (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hderiv x).hasDerivWithinAt) fun x hx ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at hx
  have hx_pos : 0 < x := (div_pos hd_pos (by positivity)).trans hx
  have hx_mul : (d : ℝ) < (d + 1) * x := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < d + 1)).mp hx; linarith
  have hpow : x ^ d = x ^ (d - 1) * x := by rw [← pow_succ, Nat.sub_add_cancel hd]
  rw [show (d + 1 : ℝ) * x ^ d - d * x ^ (d - 1) = x ^ (d - 1) * ((d + 1) * x - d) by
    rw [hpow]; ring]
  exact mul_pos (pow_pos hx_pos _) (sub_pos.mpr hx_mul)

private lemma real_eval_at_crit {d : ℕ} (c : ℝ) :
    ((d : ℝ) / (d + 1)) ^ (d + 1) - ((d : ℝ) / (d + 1)) ^ d + c = c - kuruklisCrit d := by
  rw [kuruklisCrit_def, div_pow, div_pow, pow_succ (d + 1 : ℝ) d, pow_succ (d : ℝ) d]
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hd1]; ring

private lemma finsum_analyticOrderNatAt_eval_ball_zero {p : ℂ[X]} (hp : p ≠ 0) (r : ℝ) :
    (∑ᶠ z ∈ Metric.ball (0 : ℂ) r, analyticOrderNatAt (fun w ↦ p.eval w) z) =
      (p.roots.filter fun z ↦ ‖z‖ < r).card := by
  classical
  have hord : ∀ a : ℂ, analyticOrderNatAt (fun z ↦ p.eval z) a = p.rootMultiplicity a := fun a ↦ by
    rw [analyticOrderNatAt, analyticOrderAt_eval hp a]; rfl
  set m := p.roots.filter fun z ↦ ‖z‖ < r
  have hsub : (m.toFinset : Set ℂ) ⊆ Metric.ball 0 r := fun z hz ↦ by
    simpa [Metric.mem_ball, dist_zero_right] using
      (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hz)).2
  have hsupp : ∀ z ∈ Metric.ball (0 : ℂ) r ∩
      Function.support (fun z ↦ analyticOrderNatAt (fun w ↦ p.eval w) z), z ∈ m.toFinset := by
    rintro z ⟨hzb, hzs⟩
    rw [Function.mem_support, hord z, ← count_roots, ne_eq, Multiset.count_eq_zero, not_not] at hzs
    exact Multiset.mem_toFinset.mpr
      (Multiset.mem_filter.mpr ⟨hzs, by simpa [Metric.mem_ball, dist_zero_right] using hzb⟩)
  rw [finsum_mem_eq_sum_of_subset _ hsupp hsub, ← Multiset.toFinset_sum_count_eq m]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [hord z, ← count_roots]
  exact (Multiset.count_filter_of_pos (p := fun w ↦ ‖w‖ < r)
    (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hz)).2).symm

private lemma card_roots_lt_eq_of_lt_crit {d : ℕ} (hd : 1 ≤ d) {c : ℝ}
    (hc0 : 0 < c) (hcrit : c < kuruklisCrit d) :
    ((kuruklisPoly c d).roots.filter fun z ↦ ‖z‖ < (d : ℝ) / (d + 1)).card = d := by
  set R : ℝ := (d : ℝ) / (d + 1)
  have hR_pos : 0 < R := div_pos (by exact_mod_cast hd) (by positivity)
  let q : Polynomial ℂ := -X ^ d
  let gPoly : Polynomial ℂ := X ^ (d + 1) + C (c : ℂ)
  have hfg_eq : (fun w ↦ q.eval w + gPoly.eval w) = fun w ↦ (kuruklisPoly c d).eval w := by
    funext w; simp only [q, gPoly, eval_neg, eval_pow, eval_X, eval_add, eval_C,
      eval_kuruklisPoly]; ring
  have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖gPoly.eval z‖ < ‖q.eval z‖ := fun z hz ↦ by
    have hzn : ‖z‖ = R := mem_sphere_zero_iff_norm.mp hz
    have hq_norm : ‖q.eval z‖ = R ^ d := by simp [q, hzn]
    have hg_norm : ‖gPoly.eval z‖ ≤ R ^ (d + 1) + c := by
      have h1 := norm_add_le (z ^ (d + 1)) (c : ℂ)
      rw [norm_pow, hzn, Complex.norm_real, Real.norm_of_nonneg hc0.le] at h1
      simpa only [gPoly, eval_add, eval_pow, eval_X, eval_C] using h1
    have hreal := real_eval_at_crit (d := d) c
    dsimp [R] at *; linarith
  have hrouche := TauCeti.rouche_add ((AnalyticOnNhd.eval_polynomial q).mono (Set.subset_univ _))
    ((AnalyticOnNhd.eval_polynomial gPoly).mono (Set.subset_univ _)) hsphere
  rw [hfg_eq,
    finsum_analyticOrderNatAt_eval_ball_zero (neg_ne_zero.mpr (pow_ne_zero d X_ne_zero)) R,
    finsum_analyticOrderNatAt_eval_ball_zero (kuruklisPoly_ne_zero c d) R] at hrouche
  have hcard_nsmul : ∀ m : ℕ, ((m • ({0} : Multiset ℂ)).filter fun z ↦ ‖z‖ < R).card = m := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [succ_nsmul, Multiset.filter_add, Multiset.card_add, ih]
                   simp [Multiset.filter_singleton, hR_pos]
  have hq_roots : q.roots = d • ({0} : Multiset ℂ) := by simp [q]
  rw [← hrouche, hq_roots, hcard_nsmul]

/-- For `1 ≤ d` and `0 < c < kuruklisCrit d`, `kuruklisPoly c d` has a unique real root `r` in
`(d / (d + 1), 1)`, every other complex root `s ≠ r` has modulus `< d / (d + 1)`, and
`kuruklisMaxRootMod c d = r`. -/
theorem kuruklis_unique_large_real_root {d : ℕ} (hd : 1 ≤ d) {c : ℝ}
    (hc0 : 0 < c) (hcrit : c < kuruklisCrit d) :
    (∃! r : ℝ, r ∈ Set.Ioo ((d : ℝ) / (d + 1)) 1 ∧ (kuruklisPoly c d).IsRoot (r : ℂ)) ∧
      (∀ r : ℝ, r ∈ Set.Ioo ((d : ℝ) / (d + 1)) 1 → (kuruklisPoly c d).IsRoot (r : ℂ) →
        (∀ s : ℂ, (kuruklisPoly c d).IsRoot s → s ≠ (r : ℂ) → ‖s‖ < (d : ℝ) / (d + 1)) ∧
        kuruklisMaxRootMod c d = r) := by
  set R : ℝ := (d : ℝ) / (d + 1)
  have hR_pos : 0 < R := div_pos (by exact_mod_cast hd) (by positivity)
  have hR_lt_one : R < 1 := (div_lt_one (by positivity : (0 : ℝ) < d + 1)).mpr (by linarith)
  have hf_cont : ContinuousOn (fun x : ℝ ↦ x ^ (d + 1) - x ^ d + c) (Set.Icc R 1) :=
    ((continuous_pow (d + 1)).sub (continuous_pow d) |>.add continuous_const).continuousOn
  obtain ⟨r, hr_Ioo, hr_eq⟩ := intermediate_value_Ioo hR_lt_one.le hf_cont
    (show (0 : ℝ) ∈ Set.Ioo (R ^ (d + 1) - R ^ d + c) (1 ^ (d + 1) - 1 ^ d + c) from
      ⟨by rw [real_eval_at_crit c]; linarith, by simpa using hc0⟩)
  have hr_root : (kuruklisPoly c d).IsRoot (r : ℂ) := by
    rw [isRoot_kuruklisPoly_iff]; exact_mod_cast hr_eq
  refine ⟨⟨r, ⟨hr_Ioo, hr_root⟩, fun r' hr' ↦ ?_⟩, fun r₀ hr₀_Ioo hr₀_root ↦ ?_⟩
  · have hr'_real : r' ^ (d + 1) - r' ^ d + c = 0 := by
      exact_mod_cast (isRoot_kuruklisPoly_iff c d (r' : ℂ)).mp hr'.2
    exact (strictMonoOn_kuruklisRealEval hd c).injOn hr'.1.1.le hr_Ioo.1.le
      (hr'_real.trans hr_eq.symm)
  · have hcard_all : (kuruklisPoly c d).roots.card = d + 1 := by
      rw [← natDegree_kuruklisPoly c d]
      exact (IsAlgClosed.splits (kuruklisPoly c d)).natDegree_eq_card_roots.symm
    have hsplit : (kuruklisPoly c d).roots.filter (fun z ↦ ‖z‖ < R) +
        (kuruklisPoly c d).roots.filter (fun z ↦ ¬ ‖z‖ < R) = (kuruklisPoly c d).roots := by
      simpa using Multiset.filter_add_not (fun z : ℂ ↦ ‖z‖ < R) (kuruklisPoly c d).roots
    have hcard_ge : ((kuruklisPoly c d).roots.filter fun z ↦ ¬ ‖z‖ < R).card = 1 := by
      have hsum := congrArg Multiset.card hsplit
      rw [Multiset.card_add, card_roots_lt_eq_of_lt_crit hd hc0 hcrit, hcard_all] at hsum; omega
    have hr₀_pos : 0 < r₀ := hR_pos.trans hr₀_Ioo.1
    have hr₀_norm : ‖(r₀ : ℂ)‖ = r₀ := by rw [Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]
    have hr₀_mem : (r₀ : ℂ) ∈ (kuruklisPoly c d).roots.filter fun z ↦ ¬ ‖z‖ < R :=
      Multiset.mem_filter.mpr ⟨(mem_roots (kuruklisPoly_ne_zero c d)).mpr hr₀_root,
        not_lt.mpr (hr₀_norm.symm ▸ hr₀_Ioo.1.le)⟩
    obtain ⟨w, hw⟩ := Multiset.card_eq_one.mp hcard_ge; rw [hw, Multiset.mem_singleton] at hr₀_mem
    have hfilt_eq : (kuruklisPoly c d).roots.filter (fun z ↦ ¬ ‖z‖ < R) = {(r₀ : ℂ)} := by
      rw [hw, hr₀_mem]
    have hs_lt : ∀ s : ℂ, (kuruklisPoly c d).IsRoot s → s ≠ (r₀ : ℂ) → ‖s‖ < R := by
      intro s hs hs_ne; by_contra hnot
      have hmem : s ∈ (kuruklisPoly c d).roots.filter fun z ↦ ¬ ‖z‖ < R :=
        Multiset.mem_filter.mpr ⟨(mem_roots (kuruklisPoly_ne_zero c d)).mpr hs, hnot⟩
      rw [hfilt_eq, Multiset.mem_singleton] at hmem; exact hs_ne hmem
    refine ⟨hs_lt, le_antisymm (kuruklisMaxRootMod_le_iff.mpr fun s hs ↦ ?_)
      (hr₀_norm ▸ norm_le_kuruklisMaxRootMod hr₀_root)⟩
    rcases eq_or_ne s (r₀ : ℂ) with rfl | hs_ne
    · exact hr₀_norm.le
    · exact (hs_lt s hs hs_ne).le.trans hr₀_Ioo.1.le

/-- For `1 ≤ d` and `0 < c < kuruklisCrit d`, `kuruklisMaxRootMod c d` lies in
`(d / (d + 1), 1)`. -/
theorem kuruklisMaxRootMod_mem_Ioo_of_lt_crit {d : ℕ} (hd : 1 ≤ d) {c : ℝ}
    (hc0 : 0 < c) (hcrit : c < kuruklisCrit d) :
    kuruklisMaxRootMod c d ∈ Set.Ioo ((d : ℝ) / (d + 1)) 1 := by
  obtain ⟨⟨r, ⟨hr_Ioo, hr_root⟩, _⟩, hother⟩ := kuruklis_unique_large_real_root hd hc0 hcrit
  rwa [(hother r hr_Ioo hr_root).2]

/-- For `1 ≤ d` and `0 < c < kuruklisCrit d`, `kuruklisMaxRootMod c d` is itself a root of
`kuruklisPoly c d`. -/
theorem kuruklisPoly_isRoot_kuruklisMaxRootMod_of_lt_crit {d : ℕ} (hd : 1 ≤ d) {c : ℝ}
    (hc0 : 0 < c) (hcrit : c < kuruklisCrit d) :
    (kuruklisPoly c d).IsRoot (kuruklisMaxRootMod c d : ℂ) := by
  obtain ⟨⟨r, ⟨hr_Ioo, hr_root⟩, _⟩, hother⟩ := kuruklis_unique_large_real_root hd hc0 hcrit
  rwa [(hother r hr_Ioo hr_root).2]

/-- For `1 ≤ d` and `0 < c < kuruklisCrit d`, any root `s ≠ kuruklisMaxRootMod c d` satisfies
`‖s‖ < d / (d + 1)`. -/
theorem norm_lt_of_isRoot_ne_kuruklisMaxRootMod {d : ℕ} (hd : 1 ≤ d) {c : ℝ}
    (hc0 : 0 < c) (hcrit : c < kuruklisCrit d) {s : ℂ}
    (hs : (kuruklisPoly c d).IsRoot s) (hs_ne : s ≠ (kuruklisMaxRootMod c d : ℂ)) :
    ‖s‖ < (d : ℝ) / (d + 1) := by
  obtain ⟨⟨r, ⟨hr_Ioo, hr_root⟩, _⟩, hother⟩ := kuruklis_unique_large_real_root hd hc0 hcrit
  have hspec := hother r hr_Ioo hr_root; rw [hspec.2] at hs_ne; exact hspec.1 s hs hs_ne

private lemma kuruklisMaxRootMod_lt_iff_of_lt_crit {d : ℕ} (hd : 1 ≤ d) {c R : ℝ}
    (hc0 : 0 < c) (hcrit : c < kuruklisCrit d) (hR : (d : ℝ) / (d + 1) < R) :
    kuruklisMaxRootMod c d < R ↔ R ^ d - R ^ (d + 1) < c := by
  have hM_Ioo := kuruklisMaxRootMod_mem_Ioo_of_lt_crit hd hc0 hcrit
  have hM_real : kuruklisMaxRootMod c d ^ (d + 1) - kuruklisMaxRootMod c d ^ d + c = 0 := by
    exact_mod_cast (isRoot_kuruklisPoly_iff c d _).mp
      (kuruklisPoly_isRoot_kuruklisMaxRootMod_of_lt_crit hd hc0 hcrit)
  rw [← (strictMonoOn_kuruklisRealEval hd c).lt_iff_lt hM_Ioo.1.le hR.le, hM_real]
  constructor <;> intro h <;> linarith

end Subcritical

/-! ### 2. No-Crossing Lemma, Maximum Modulus for `c ≥ kuruklisCrit d`, and Kuruklis Disk Theorem -/

section DiskCharacterization

private lemma exists_polar_of_im_nonneg {z : ℂ} (hz : 0 < ‖z‖) (him : 0 ≤ z.im) :
    ∃ θ ∈ Set.Icc 0 Real.pi, z = (‖z‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  set R := ‖z‖; have hre_le : |z.re| ≤ R := Complex.abs_re_le_norm z
  have hdiv_le : z.re / R ≤ 1 := (div_le_one hz).mpr ((le_abs_self z.re).trans hre_le)
  have hneg_le : -1 ≤ z.re / R := by rw [le_div_iff₀ hz, neg_one_mul]; exact neg_le_of_abs_le hre_le
  set θ := Real.arccos (z.re / R); have hcos : Real.cos θ = z.re / R :=
    Real.cos_arccos hneg_le hdiv_le
  have hsin_sq : Real.sin θ ^ 2 = (z.im / R) ^ 2 := by
    have hnormSq : z.re ^ 2 + z.im ^ 2 = R ^ 2 := by
      nlinarith [Complex.sq_norm z, Complex.normSq_apply z]
    rw [Real.sin_sq, hcos]; field_simp [hz.ne']; linarith
  have hsin : Real.sin θ = z.im / R := (sq_eq_sq₀
    (Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _))
    (div_nonneg him hz.le)).mp hsin_sq
  refine ⟨θ, ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, Complex.ext ?_ ?_⟩
  · simp [Complex.exp_ofReal_mul_I_re, hcos]; field_simp [hz.ne']
  · simp [Complex.exp_ofReal_mul_I_im, hsin]; field_simp [hz.ne']

private lemma pow_sub_pow_lt_crit_of_lt {d : ℕ} (hd : 1 ≤ d) {R : ℝ}
    (hR : (d : ℝ) / (d + 1) < R) : R ^ d - R ^ (d + 1) < kuruklisCrit d := by
  have hmono := strictMonoOn_kuruklisRealEval hd 0 (le_refl ((d : ℝ) / (d + 1))) hR.le hR
  have hcrit := real_eval_at_crit (d := d) 0
  simp only [add_zero, zero_sub] at hmono hcrit; linarith

private lemma no_crossing_on_sphere {d : ℕ} (hd : 1 ≤ d) {R c : ℝ}
    (hR : (d : ℝ) / (d + 1) < R) (hc : 0 < c)
    (hc_lo : R ^ d - R ^ (d + 1) < c) (hc_hi : c < kuruklisUpperBound d (1 / R))
    {z : ℂ} (hz : (kuruklisPoly c d).IsRoot z) (hnorm : ‖z‖ = R) : False := by
  have hR_pos : 0 < R := (div_pos (by exact_mod_cast hd) (by positivity)).trans hR
  have hupper_eq := kuruklisUpperBound_inv_eq hd hR
  let w : ℂ := if 0 ≤ z.im then z else star z
  have hw_root : (kuruklisPoly c d).IsRoot w := by
    dsimp [w]; split_ifs with him
    · exact hz
    · rw [isRoot_kuruklisPoly_iff] at hz ⊢; simpa using congrArg star hz
  have hw_norm : ‖w‖ = R := by dsimp [w]; split_ifs <;> simp [hnorm]
  have hw_im : 0 ≤ w.im := by
    dsimp [w]; split_ifs with him
    · exact him
    · simp only [Complex.conj_im, neg_nonneg]; linarith
  obtain ⟨θ, hθ_Icc, hw_polar⟩ := exists_polar_of_im_nonneg (hw_norm ▸ hR_pos) hw_im
  rw [hw_norm] at hw_polar
  have hc_sq : c ^ 2 = R ^ (2 * d) * (R ^ 2 + 1 - 2 * R * Real.cos θ) := by
    have hnorm_eq := congrArg (fun u : ℂ ↦ ‖u‖ ^ 2)
      (show w ^ d * (w - 1) = -(c : ℂ) by
        linear_combination (isRoot_kuruklisPoly_iff c d w).mp hw_root)
    rw [norm_mul, norm_pow, hw_norm, mul_pow, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg hc.le, ← pow_mul, mul_comm d 2] at hnorm_eq
    have hw_re : w.re = R * Real.cos θ := by rw [hw_polar]; simp [Complex.exp_ofReal_mul_I_re]
    have hw_sq : w.re ^ 2 + w.im ^ 2 = R ^ 2 := by
      nlinarith [Complex.sq_norm w, Complex.normSq_apply w, hw_norm]
    have hw1 : ‖w - 1‖ ^ 2 = R ^ 2 + 1 - 2 * R * Real.cos θ := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
      linarith [hw_re, hw_sq]
    rw [← hnorm_eq, hw1]
  have hsin_eq : Real.sin (d * θ) = R * Real.sin ((d + 1) * θ) := by
    have hpow : ∀ n : ℕ, w ^ n = (R : ℂ) ^ n * Complex.exp (((n : ℝ) * θ : ℝ) * Complex.I) :=
      fun n ↦ by rw [hw_polar, mul_pow, ← Complex.exp_nat_mul]; push_cast; ring_nf
    have him := congrArg Complex.im ((isRoot_kuruklisPoly_iff c d w).mp hw_root)
    rw [Complex.add_im, Complex.sub_im, hpow (d + 1), hpow d, Complex.ofReal_im, add_zero,
      Complex.zero_im] at him
    simp only [← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.exp_ofReal_mul_I_im, Nat.cast_add, Nat.cast_one] at him
    have hfac : R ^ d * (R * Real.sin ((d + 1 : ℝ) * θ) - Real.sin (d * θ)) = 0 := by
      rw [pow_succ'] at him; linear_combination him
    linarith [(mul_eq_zero.mp hfac).resolve_left (pow_pos hR_pos d).ne']
  set φ := kuruklisAngle d R; have hφ_Ioo := kuruklisAngle_mem_Ioo hd hR
  have hub_nn : 0 ≤ kuruklisUpperBound d (1 / R) := by rw [kuruklisUpperBound_def]; positivity
  have hrad_nn : 0 ≤ R ^ 2 + 1 - 2 * R * Real.cos φ := by
    nlinarith [sq_nonneg (R - 1), Real.cos_le_one φ, hR_pos]
  rcases hθ_Icc.1.eq_or_lt with rfl | hθ_pos
  · have hw_R : w = (R : ℂ) := by simpa using hw_polar
    have hpoly := (isRoot_kuruklisPoly_iff c d w).mp hw_root; rw [hw_R] at hpoly
    have hreal : R ^ (d + 1) - R ^ d + c = 0 :=
      Complex.ofReal_eq_zero.mp (by push_cast; exact hpoly)
    linarith
  · rcases lt_trichotomy θ (Real.pi / (d + 1)) with hθ_lt | hθ_eq | hθ_gt
    · have hsolve : Real.sin (d * θ) / Real.sin ((d + 1) * θ) = R := by
        rw [div_eq_iff (sin_succ_pos_of_mem_Ioo ⟨hθ_pos, hθ_lt⟩).ne', hsin_eq]
      have hc_eq : c ^ 2 = (kuruklisUpperBound d (1 / R)) ^ 2 := by
        rw [hc_sq, (kuruklisAngle_eq hd ⟨hθ_pos, hθ_lt⟩ hsolve).symm, hupper_eq, mul_pow,
          ← pow_mul, mul_comm 2 d, Real.sq_sqrt hrad_nn]
      linarith [(sq_eq_sq₀ hc.le hub_nn).mp hc_eq]
    · have hsin1 : Real.sin ((d + 1 : ℝ) * θ) = 0 := by
        rw [hθ_eq, mul_div_cancel₀ _ (by positivity), Real.sin_pi]
      have hsin2 : 0 < Real.sin (d * θ) := by
        rw [show (d : ℝ) * θ = Real.pi - Real.pi / (d + 1) by rw [hθ_eq]; field_simp; ring,
          Real.sin_pi_sub]
        exact Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by positivity))
          (div_lt_self Real.pi_pos (by exact_mod_cast Nat.lt_succ_of_le hd))
      rw [hsin1, mul_zero] at hsin_eq; linarith
    · have hcos_lt : Real.cos θ < Real.cos φ :=
        Real.strictAntiOn_cos ⟨hφ_Ioo.1.le, hφ_Ioo.2.le.trans (div_le_self Real.pi_pos.le
          (by linarith))⟩ ⟨hθ_pos.le, hθ_Icc.2⟩ (hφ_Ioo.2.trans hθ_gt)
      have hub_lt : (kuruklisUpperBound d (1 / R)) ^ 2 < c ^ 2 := by
        rw [hc_sq, hupper_eq, mul_pow, ← pow_mul, mul_comm 2 d, Real.sq_sqrt hrad_nn]
        have hlt_inner : R ^ 2 + 1 - 2 * R * Real.cos φ < R ^ 2 + 1 - 2 * R * Real.cos θ := by
          nlinarith [hcos_lt, hR_pos]
        simpa only [mul_comm d 2] using mul_lt_mul_of_pos_left hlt_inner (pow_pos hR_pos (d * 2))
      have hbad : kuruklisUpperBound d (1 / R) < c := by nlinarith
      linarith

private lemma kuruklisMaxRootMod_lt_of_between {d : ℕ} (hd : 1 ≤ d) {R c : ℝ}
    (hR : (d : ℝ) / (d + 1) < R) (hc : 0 < c)
    (hc_lo : R ^ d - R ^ (d + 1) < c) (hc_hi : c < kuruklisUpperBound d (1 / R)) :
    kuruklisMaxRootMod c d < R := by
  have hcrit_lt := kuruklisCrit_lt_kuruklisUpperBound_inv hd hR
  set L : ℝ := max 0 (R ^ d - R ^ (d + 1))
  set c₀ : ℝ := (L + kuruklisCrit d) / 2
  have hc₀_pos : 0 < c₀ := by
    have := le_max_left (0 : ℝ) (R ^ d - R ^ (d + 1)); dsimp [c₀, L]; linarith [kuruklisCrit_pos hd]
  have hc₀_lo : R ^ d - R ^ (d + 1) < c₀ := by
    have := le_max_right (0 : ℝ) (R ^ d - R ^ (d + 1))
    have := pow_sub_pow_lt_crit_of_lt hd hR; dsimp [c₀, L]; linarith
  have hc₀_crit : c₀ < kuruklisCrit d := by
    have := max_lt (kuruklisCrit_pos hd) (pow_sub_pow_lt_crit_of_lt hd hR)
    dsimp [c₀, L] at *; linarith
  have hM0 := (kuruklisMaxRootMod_lt_iff_of_lt_crit hd hc₀_pos hc₀_crit hR).mpr hc₀_lo
  by_contra hnot; push Not at hnot
  rcases le_total c₀ c with hc0c | hcc0
  · obtain ⟨t, ht_mem, ht_eq⟩ :=
      intermediate_value_Icc hc0c (continuous_kuruklisMaxRootMod d).continuousOn ⟨hM0.le, hnot⟩
    obtain ⟨z, hz_root, hz_norm⟩ := exists_root_norm_eq_kuruklisMaxRootMod t d
    exact no_crossing_on_sphere hd hR (hc₀_pos.trans_le ht_mem.1) (hc₀_lo.trans_le ht_mem.1)
      (ht_mem.2.trans_lt hc_hi) hz_root (hz_norm.trans ht_eq)
  · obtain ⟨t, ht_mem, ht_eq⟩ :=
      intermediate_value_Icc' hcc0 (continuous_kuruklisMaxRootMod d).continuousOn ⟨hM0.le, hnot⟩
    obtain ⟨z, hz_root, hz_norm⟩ := exists_root_norm_eq_kuruklisMaxRootMod t d
    exact no_crossing_on_sphere hd hR (hc.trans_le ht_mem.1) (hc_lo.trans_le ht_mem.1)
      (ht_mem.2.trans_lt (hc₀_crit.trans hcrit_lt)) hz_root (hz_norm.trans ht_eq)

/-- At `c = kuruklisCrit d` (`1 ≤ d`), `kuruklisMaxRootMod (kuruklisCrit d) d = d / (d + 1)`. -/
theorem kuruklisMaxRootMod_crit_eq {d : ℕ} (hd : 1 ≤ d) :
    kuruklisMaxRootMod (kuruklisCrit d) d = (d : ℝ) / (d + 1) := by
  set R₀ : ℝ := (d : ℝ) / (d + 1)
  have hroot : (kuruklisPoly (kuruklisCrit d) d).IsRoot (R₀ : ℂ) := by
    rw [isRoot_kuruklisPoly_iff]
    exact_mod_cast (by simpa [R₀] using real_eval_at_crit (d := d) (kuruklisCrit d))
  have hge : R₀ ≤ kuruklisMaxRootMod (kuruklisCrit d) d := by
    have hn := norm_le_kuruklisMaxRootMod hroot
    rwa [Complex.norm_real,
      Real.norm_of_nonneg (div_pos (by exact_mod_cast hd) (by positivity)).le] at hn
  refine le_antisymm ?_ hge; by_contra hgt; push Not at hgt
  exact (kuruklisMaxRootMod_lt_of_between hd hgt (kuruklisCrit_pos hd)
    (pow_sub_pow_lt_crit_of_lt hd hgt) (kuruklisCrit_lt_kuruklisUpperBound_inv hd hgt)).ne rfl

private lemma kuruklisMaxRootMod_eq_of_crit_lt {d : ℕ} (hd : 1 ≤ d) {c θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / (d + 1)))
    (hc_eq : Real.sin (d * θ) ^ d * Real.sin θ / Real.sin ((d + 1) * θ) ^ (d + 1) = c) :
    kuruklisMaxRootMod c d = Real.sin (d * θ) / Real.sin ((d + 1) * θ) := by
  set R_c := Real.sin (d * θ) / Real.sin ((d + 1) * θ)
  have hR_gt := div_lt_sin_div_sin_succ hd hθ
  have hc_gt : kuruklisCrit d < c := hc_eq ▸ kuruklisCrit_lt_kuruklisParam hd hθ
  have hc_pos := (kuruklisCrit_pos hd).trans hc_gt
  have hge : R_c ≤ kuruklisMaxRootMod c d := by
    have hroot := kuruklisPoly_isRoot_polar hθ; rw [hc_eq] at hroot
    have hn := norm_le_kuruklisMaxRootMod hroot
    have hr_pos := div_pos (sin_nat_pos_of_mem_Ioo hd le_rfl hθ) (sin_succ_pos_of_mem_Ioo hθ)
    rwa [norm_mul, ← Complex.ofReal_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
      Complex.norm_exp_ofReal_mul_I, mul_one] at hn
  refine le_antisymm ?_ hge; by_contra hgt; push Not at hgt; set M := kuruklisMaxRootMod c d
  have hM_gt_div : (d : ℝ) / (d + 1) < M := hR_gt.trans hgt
  have hφ_gt : θ < kuruklisAngle d M := by
    rw [← kuruklisAngle_eq hd hθ (rfl : R_c = R_c)]
    exact kuruklisAngle_strictMono hd hR_gt hM_gt_div hgt
  have hc_lt_ub : c < kuruklisUpperBound d (1 / M) := by
    rw [kuruklisUpperBound_inv_eq_kuruklisParam hd hM_gt_div, ← hc_eq]
    exact strictMonoOn_kuruklisParam hd hθ (kuruklisAngle_mem_Ioo hd hM_gt_div) hφ_gt
  exact (kuruklisMaxRootMod_lt_of_between hd hM_gt_div hc_pos
    ((pow_sub_pow_lt_crit_of_lt hd hM_gt_div).trans hc_gt) hc_lt_ub).ne rfl

/-- **Kuruklis disk criterion (`kuruklisMaxRootMod` form)**: for `1 ≤ d`, `0 < c`, and `a ≠ 0`,
`kuruklisMaxRootMod c d < 1 / |a|` if and only if `|a| < (d + 1) / d` and
`kuruklisLowerBound d a < c < kuruklisUpperBound d a`. -/
theorem kuruklisMaxRootMod_lt_inv_abs_iff {d : ℕ} (hd : 1 ≤ d) {c a : ℝ}
    (hc : 0 < c) (ha : a ≠ 0) :
    kuruklisMaxRootMod c d < 1 / |a| ↔
      |a| < (d + 1 : ℝ) / d ∧ kuruklisLowerBound d a < c ∧ c < kuruklisUpperBound d a := by
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hinv_iff : |a| < (d + 1 : ℝ) / d ↔ (d : ℝ) / (d + 1) < 1 / |a| := by
    rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < d + 1) ha_pos, lt_div_iff₀ hd_pos]
    constructor <;> intro h <;> linarith
  have hlb_eq : kuruklisLowerBound d a = (1 / |a|) ^ d - (1 / |a|) ^ (d + 1) := by
    rw [kuruklisLowerBound_def, one_div, inv_pow, inv_pow, pow_succ]; field_simp [ha_pos.ne']
  constructor
  · intro hlt
    have hdiv_le : (d : ℝ) / (d + 1) ≤ kuruklisMaxRootMod c d := by
      rcases lt_trichotomy c (kuruklisCrit d) with hc_lt | rfl | hc_gt
      · exact (kuruklisMaxRootMod_mem_Ioo_of_lt_crit hd hc hc_lt).1.le
      · rw [kuruklisMaxRootMod_crit_eq hd]
      · obtain ⟨θ, ⟨hθ, hc_eq⟩, _⟩ := exists_angle_param_eq hd hc_gt
        rw [kuruklisMaxRootMod_eq_of_crit_lt hd hθ hc_eq]; exact (div_lt_sin_div_sin_succ hd hθ).le
    have hR := hdiv_le.trans_lt hlt; have ha_lt := hinv_iff.mpr hR
    refine ⟨ha_lt, ?_, ?_⟩
    · rw [hlb_eq]; rcases lt_or_ge c (kuruklisCrit d) with hc_lt | hc_ge
      · exact (kuruklisMaxRootMod_lt_iff_of_lt_crit hd hc hc_lt hR).mp hlt
      · exact (pow_sub_pow_lt_crit_of_lt hd hR).trans_le hc_ge
    · rcases le_or_gt c (kuruklisCrit d) with hc_le | hc_gt
      · have hub := kuruklisCrit_lt_kuruklisUpperBound_inv hd hR
        rw [one_div_div, div_one, kuruklisUpperBound_abs] at hub; exact hc_le.trans_lt hub
      · rw [kuruklisUpperBound_eq_kuruklisParam hd ha ha_lt]
        set φ := kuruklisAngle d (1 / |a|); have hφ := kuruklisAngle_mem_Ioo hd hR
        obtain ⟨θ, ⟨hθ, hc_eq⟩, _⟩ := exists_angle_param_eq hd hc_gt
        rw [kuruklisMaxRootMod_eq_of_crit_lt hd hθ hc_eq] at hlt
        have hlt' : Real.sin (d * θ) / Real.sin ((d + 1) * θ) <
            Real.sin (d * φ) / Real.sin ((d + 1) * φ) := by rwa [kuruklisAngle_spec hd hR]
        have hθ_lt : θ < φ := by
          by_contra hle; push Not at hle; rcases hle.eq_or_lt with rfl | hgt
          · exact hlt'.ne rfl
          · exact (strictMonoOn_sin_div_sin_succ hd hφ hθ hgt).not_gt hlt'
        rw [← hc_eq]; exact strictMonoOn_kuruklisParam hd hθ hφ hθ_lt
  · rintro ⟨ha_lt, hlb, hub⟩
    have hR := hinv_iff.mp ha_lt
    have hub' : c < kuruklisUpperBound d (1 / (1 / |a|)) := by
      rwa [one_div_div, div_one, kuruklisUpperBound_abs]
    rw [hlb_eq] at hlb; exact kuruklisMaxRootMod_lt_of_between hd hR hc hlb hub'

/-- **Kuruklis root-location criterion**: for `1 ≤ d`, `0 < c`, and `a ≠ 0`, all complex roots `s`
of `s^(d + 1) - s^d + c = 0` satisfy `‖s‖ < 1 / |a|` if and only if `|a| < (d + 1) / d` and
`kuruklisLowerBound d a < c < kuruklisUpperBound d a`. -/
theorem kuruklis_roots_norm_lt_inv_abs_iff {d : ℕ} (hd : 1 ≤ d) {c a : ℝ}
    (hc : 0 < c) (ha : a ≠ 0) :
    (∀ s : ℂ, (kuruklisPoly c d).IsRoot s → ‖s‖ < 1 / |a|) ↔
      |a| < (d + 1 : ℝ) / d ∧ kuruklisLowerBound d a < c ∧ c < kuruklisUpperBound d a :=
  kuruklisMaxRootMod_lt_iff.symm.trans (kuruklisMaxRootMod_lt_inv_abs_iff hd hc ha)

/-- Exact unit-disk stability criterion (`|a| = 1`): for `1 ≤ d` and `0 < c`, all roots of
`kuruklisPoly c d` lie strictly inside the open unit disk if and only if
`c < 2 * Real.sin (Real.pi / (4 * d + 2))`. -/
theorem kuruklis_roots_norm_lt_one_iff {d : ℕ} (hd : 1 ≤ d) {c : ℝ} (hc : 0 < c) :
    (∀ s : ℂ, (kuruklisPoly c d).IsRoot s → ‖s‖ < 1) ↔
      c < 2 * Real.sin (Real.pi / (4 * d + 2)) := by
  have h1 : (∀ s : ℂ, (kuruklisPoly c d).IsRoot s → ‖s‖ < 1) ↔
      (|(1 : ℝ)| < (d + 1 : ℝ) / d ∧ kuruklisLowerBound d 1 < c ∧ c < kuruklisUpperBound d 1) := by
    simpa using kuruklis_roots_norm_lt_inv_abs_iff hd hc one_ne_zero
  have ha_lt : |(1 : ℝ)| < (d + 1 : ℝ) / d := by
    rw [abs_one, one_lt_div (by exact_mod_cast hd)]; linarith
  have hlb : kuruklisLowerBound d 1 < c := by simpa [kuruklisLowerBound_def] using hc
  have hφ_eq : kuruklisAngle d 1 = Real.pi / (2 * d + 1) := by
    have hd1 : (d : ℝ) + 1 < 2 * d + 1 := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    refine kuruklisAngle_eq hd ⟨div_pos Real.pi_pos (by positivity),
      div_lt_div_of_pos_left Real.pi_pos (by positivity) hd1⟩ ?_
    have hsum : (d + 1 : ℝ) * (Real.pi / (2 * d + 1)) =
        Real.pi - d * (Real.pi / (2 * d + 1)) := by field_simp; ring
    rw [hsum, Real.sin_pi_sub]
    have hpos : 0 < Real.sin (d * (Real.pi / (2 * d + 1))) := by
      refine Real.sin_pos_of_pos_of_lt_pi (mul_pos (by exact_mod_cast hd)
        (div_pos Real.pi_pos (by positivity))) ?_
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
    exact div_self hpos.ne'
  have hub_eq : kuruklisUpperBound d 1 = 2 * Real.sin (Real.pi / (4 * d + 2)) := by
    simp only [kuruklisUpperBound_def, abs_one, hφ_eq, one_pow, div_one, mul_one]
    have hhalf : Real.pi / (2 * d + 1) = 2 * (Real.pi / (4 * d + 2)) := by field_simp; ring
    have hcos : 1 + 1 - 2 * Real.cos (2 * (Real.pi / (4 * d + 2))) =
        (2 * Real.sin (Real.pi / (4 * d + 2))) ^ 2 := by
      rw [Real.cos_two_mul, ← Real.cos_sq_add_sin_sq (Real.pi / (4 * d + 2))]; ring
    rw [hhalf, hcos, Real.sqrt_sq]
    exact mul_nonneg zero_le_two (Real.sin_nonneg_of_nonneg_of_le_pi
      (div_nonneg Real.pi_pos.le (by positivity)) (div_le_self Real.pi_pos.le (by linarith)))
  rw [h1, hub_eq]
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨ha_lt, hlb, h⟩⟩

end DiskCharacterization

/-! ### 3. Minimum, Monotonicity, Simplicity, Sharpness, and Smooth Root Branches -/

section MonotonicityAndBranches

/-- For `1 ≤ d` and `0 < c`, `d / (d + 1) ≤ kuruklisMaxRootMod c d`. -/
theorem div_le_kuruklisMaxRootMod {d : ℕ} (hd : 1 ≤ d) {c : ℝ} (hc : 0 < c) :
    (d : ℝ) / (d + 1) ≤ kuruklisMaxRootMod c d := by
  rcases lt_trichotomy c (kuruklisCrit d) with hc_lt | rfl | hc_gt
  · exact (kuruklisMaxRootMod_mem_Ioo_of_lt_crit hd hc hc_lt).1.le
  · rw [kuruklisMaxRootMod_crit_eq hd]
  · obtain ⟨θ, ⟨hθ, hc_eq⟩, _⟩ := exists_angle_param_eq hd hc_gt
    rw [kuruklisMaxRootMod_eq_of_crit_lt hd hθ hc_eq]; exact (div_lt_sin_div_sin_succ hd hθ).le

/-- For `1 ≤ d` and `0 < c`, the unique minimum `kuruklisMaxRootMod c d = d / (d + 1)` holds if
and only if `c = kuruklisCrit d`. -/
theorem kuruklisMaxRootMod_eq_div_iff {d : ℕ} (hd : 1 ≤ d) {c : ℝ} (hc : 0 < c) :
    kuruklisMaxRootMod c d = (d : ℝ) / (d + 1) ↔ c = kuruklisCrit d := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ kuruklisMaxRootMod_crit_eq hd⟩
  rcases lt_trichotomy c (kuruklisCrit d) with hc_lt | rfl | hc_gt
  · exact absurd heq (kuruklisMaxRootMod_mem_Ioo_of_lt_crit hd hc hc_lt).1.ne'
  · rfl
  · obtain ⟨θ, ⟨hθ, hc_eq⟩, _⟩ := exists_angle_param_eq hd hc_gt
    rw [kuruklisMaxRootMod_eq_of_crit_lt hd hθ hc_eq] at heq
    exact absurd heq (div_lt_sin_div_sin_succ hd hθ).ne'

/-- For `1 ≤ d`, `c ↦ kuruklisMaxRootMod c d` is strictly decreasing on `(0, kuruklisCrit d]`. -/
theorem kuruklisMaxRootMod_strictAntiOn {d : ℕ} (hd : 1 ≤ d) :
    StrictAntiOn (fun c ↦ kuruklisMaxRootMod c d) (Set.Ioc 0 (kuruklisCrit d)) := by
  intro c₁ hc₁ c₂ hc₂ hlt; dsimp only
  rcases hc₂.2.eq_or_lt with rfl | hc₂_lt
  · rw [kuruklisMaxRootMod_crit_eq hd]; exact (kuruklisMaxRootMod_mem_Ioo_of_lt_crit hd hc₁.1 hlt).1
  · have hc₁_lt : c₁ < kuruklisCrit d := hlt.trans hc₂_lt
    have hM1 := kuruklisMaxRootMod_mem_Ioo_of_lt_crit hd hc₁.1 hc₁_lt
    have hM2 := kuruklisMaxRootMod_mem_Ioo_of_lt_crit hd hc₂.1 hc₂_lt
    have hr1 : (kuruklisMaxRootMod c₁ d) ^ (d + 1) - (kuruklisMaxRootMod c₁ d) ^ d + c₁ = 0 := by
      exact_mod_cast (isRoot_kuruklisPoly_iff c₁ d _).mp
        (kuruklisPoly_isRoot_kuruklisMaxRootMod_of_lt_crit hd hc₁.1 hc₁_lt)
    have hr2 : (kuruklisMaxRootMod c₂ d) ^ (d + 1) - (kuruklisMaxRootMod c₂ d) ^ d + c₂ = 0 := by
      exact_mod_cast (isRoot_kuruklisPoly_iff c₂ d _).mp
        (kuruklisPoly_isRoot_kuruklisMaxRootMod_of_lt_crit hd hc₂.1 hc₂_lt)
    rw [← (strictMonoOn_kuruklisRealEval hd c₂).lt_iff_lt hM2.1.le hM1.1.le, hr2]; linarith

/-- For `1 ≤ d`, `c ↦ kuruklisMaxRootMod c d` is strictly increasing on `[kuruklisCrit d, ∞)`. -/
theorem kuruklisMaxRootMod_strictMonoOn {d : ℕ} (hd : 1 ≤ d) :
    StrictMonoOn (fun c ↦ kuruklisMaxRootMod c d) (Set.Ici (kuruklisCrit d)) := by
  intro c₁ hc₁ c₂ hc₂ hlt; dsimp only
  obtain ⟨θ₂, ⟨hθ₂, hc₂_eq⟩, _⟩ := exists_angle_param_eq hd (lt_of_le_of_lt hc₁ hlt)
  rw [kuruklisMaxRootMod_eq_of_crit_lt hd hθ₂ hc₂_eq]
  rcases hc₁.eq_or_lt with rfl | hc₁_gt
  · rw [kuruklisMaxRootMod_crit_eq hd]; exact div_lt_sin_div_sin_succ hd hθ₂
  · obtain ⟨θ₁, ⟨hθ₁, hc₁_eq⟩, _⟩ := exists_angle_param_eq hd hc₁_gt
    rw [kuruklisMaxRootMod_eq_of_crit_lt hd hθ₁ hc₁_eq]
    have hθ_lt : θ₁ < θ₂ := by
      by_contra hle; push Not at hle; rcases hle.eq_or_lt with rfl | hgt
      · linarith
      · exact (strictMonoOn_kuruklisParam hd hθ₂ hθ₁ hgt).not_gt (by linarith)
    exact strictMonoOn_sin_div_sin_succ hd hθ₁ hθ₂ hθ_lt

/-- Delay improvement: for `1 ≤ d` and `0 < c < kuruklisCrit (d + 1)`,
`kuruklisMaxRootMod c (d + 1) < kuruklisMaxRootMod c d`. -/
theorem kuruklisMaxRootMod_strictAnti_delay {d : ℕ} (hd : 1 ≤ d) {c : ℝ}
    (hc0 : 0 < c) (hcrit : c < kuruklisCrit (d + 1)) :
    kuruklisMaxRootMod c (d + 1) < kuruklisMaxRootMod c d := by
  have hcrit_d : c < kuruklisCrit d := hcrit.trans (kuruklisCrit_strictAnti hd)
  set r₁ := kuruklisMaxRootMod c d; set r₂ := kuruklisMaxRootMod c (d + 1)
  have hr₁_Ioo := kuruklisMaxRootMod_mem_Ioo_of_lt_crit hd hc0 hcrit_d
  have hr₂_Ioo := kuruklisMaxRootMod_mem_Ioo_of_lt_crit (by omega : 1 ≤ d + 1) hc0 hcrit
  have hr₁_root : r₁ ^ (d + 1) - r₁ ^ d + c = 0 := by
    exact_mod_cast (isRoot_kuruklisPoly_iff c d _).mp
      (kuruklisPoly_isRoot_kuruklisMaxRootMod_of_lt_crit hd hc0 hcrit_d)
  set x₀ : ℝ := ((d + 1 : ℕ) : ℝ) / ((d + 1 : ℕ) + 1)
  have hx₀_gt : (d : ℝ) / (d + 1) < x₀ := by
    dsimp [x₀]; push_cast; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hx₀_eval : x₀ ^ (d + 1) - x₀ ^ d + c < 0 := by
    have hd2_eq : (d : ℝ) + 1 + 1 = d + 2 := by ring
    have hpow_lt : kuruklisCrit (d + 1) < ((d + 1 : ℝ) ^ d / (d + 2 : ℝ) ^ (d + 1)) := by
      rw [kuruklisCrit_def]; push_cast
      rw [hd2_eq, pow_succ (d + 1 : ℝ) d, pow_succ (d + 2 : ℝ) (d + 1), ← div_mul_div_comm]
      exact mul_lt_of_lt_one_right (by positivity) ((div_lt_one (by positivity)).mpr (by linarith))
    have hval : x₀ ^ (d + 1) - x₀ ^ d + c = c - (d + 1 : ℝ) ^ d / (d + 2 : ℝ) ^ (d + 1) := by
      dsimp [x₀]; push_cast
      rw [hd2_eq, div_pow, div_pow, pow_succ (d + 1 : ℝ) d, pow_succ (d + 2 : ℝ) d]
      have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hd2]; ring
    rw [hval]; linarith
  have hr₁_gt : x₀ < r₁ :=
    ((strictMonoOn_kuruklisRealEval hd c).lt_iff_lt hx₀_gt.le hr₁_Ioo.1.le).mp (by linarith)
  have hr₁_eval2 : 0 < r₁ ^ (d + 2) - r₁ ^ (d + 1) + c := by
    rw [show r₁ ^ (d + 2) - r₁ ^ (d + 1) + c = r₁ * (r₁ ^ (d + 1) - r₁ ^ d + c) + c * (1 - r₁) by
      ring, hr₁_root, mul_zero, zero_add]
    exact mul_pos hc0 (sub_pos.mpr hr₁_Ioo.2)
  have hr₂_root : r₂ ^ (d + 2) - r₂ ^ (d + 1) + c = 0 := by
    exact_mod_cast (isRoot_kuruklisPoly_iff c (d + 1) _).mp
      (kuruklisPoly_isRoot_kuruklisMaxRootMod_of_lt_crit (by omega) hc0 hcrit)
  exact ((strictMonoOn_kuruklisRealEval (by omega) c).lt_iff_lt hr₂_Ioo.1.le hr₁_gt.le).mp
    (by linarith)

private lemma eval_derivative_kuruklisPoly {d : ℕ} (hd : 1 ≤ d) (c : ℝ) (s : ℂ) :
    (derivative (kuruklisPoly c d)).eval s = s ^ (d - 1) * (((d : ℂ) + 1) * s - d) := by
  have hderiv : derivative (kuruklisPoly c d) =
      ((d + 1 : ℕ) : ℂ[X]) * X ^ d - (d : ℂ[X]) * X ^ (d - 1) := by
    simp [kuruklisPoly_def, derivative_pow, derivative_X]
  have hpow : s ^ d = s ^ (d - 1) * s := by rw [← pow_succ, Nat.sub_add_cancel hd]
  rw [hderiv, eval_sub, eval_mul, eval_mul, eval_natCast, eval_natCast, eval_pow, eval_pow, eval_X]
  push_cast; rw [hpow]; ring

/-- For `1 ≤ d`, `c ≠ 0`, and `c ≠ kuruklisCrit d`, every root of `kuruklisPoly c d` is simple
(`derivative.eval s ≠ 0`). -/
theorem kuruklis_roots_simple_of_ne_crit {d : ℕ} (hd : 1 ≤ d) {c : ℝ}
    (hc0 : c ≠ 0) (hcrit : c ≠ kuruklisCrit d) {s : ℂ} (hs : (kuruklisPoly c d).IsRoot s) :
    (derivative (kuruklisPoly c d)).eval s ≠ 0 := by
  intro hd0; rw [eval_derivative_kuruklisPoly hd, mul_eq_zero] at hd0
  rcases hd0 with hpow0 | hlin0
  · have hs0 : s = 0 := eq_zero_of_pow_eq_zero hpow0
    rw [isRoot_kuruklisPoly_iff, hs0, zero_pow (Nat.succ_ne_zero d), zero_pow (by omega)] at hs
    simp only [sub_self, zero_add, Complex.ofReal_eq_zero] at hs; exact hc0 hs
  · have hd1 : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < d + 1).ne'
    have hs_eq : s = ((d : ℝ) / (d + 1) : ℝ) := by
      push_cast; exact eq_div_of_mul_eq hd1 (by linear_combination hlin0)
    rw [isRoot_kuruklisPoly_iff, hs_eq] at hs
    have hreal : ((d : ℝ) / (d + 1)) ^ (d + 1) - ((d : ℝ) / (d + 1)) ^ d + c = 0 := by
      exact_mod_cast hs
    rw [real_eval_at_crit c, sub_eq_zero] at hreal; exact hcrit hreal

/-- For `1 ≤ d`, `c ≠ 0`, and `c ≠ kuruklisCrit d`, `kuruklisPoly c d` is separable. -/
theorem kuruklisPoly_separable_of_ne_crit {d : ℕ} (hd : 1 ≤ d) {c : ℝ}
    (hc0 : c ≠ 0) (hcrit : c ≠ kuruklisCrit d) : (kuruklisPoly c d).Separable :=
  (nodup_roots_iff_of_splits (kuruklisPoly_ne_zero c d)
    (IsAlgClosed.splits (kuruklisPoly c d))).mp
    (nodup_roots_of_forall_derivative_eval_ne_zero fun _ hs ↦
      kuruklis_roots_simple_of_ne_crit hd hc0 hcrit (isRoot_of_mem_roots hs))

/-- Sharpness at the critical parameter: for `1 ≤ d`, `d / (d + 1)` is a multiple root of
`kuruklisPoly (kuruklisCrit d) d`, where both the polynomial and its derivative vanish. -/
theorem kuruklisPoly_crit_double_root {d : ℕ} (hd : 1 ≤ d) :
    (kuruklisPoly (kuruklisCrit d) d).IsRoot ((d : ℝ) / (d + 1) : ℂ) ∧
      (Polynomial.derivative (kuruklisPoly (kuruklisCrit d) d)).eval
        ((d : ℝ) / (d + 1) : ℂ) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [isRoot_kuruklisPoly_iff]
    have hreal : ((d : ℝ) / (d + 1)) ^ (d + 1) - ((d : ℝ) / (d + 1)) ^ d + kuruklisCrit d = 0 := by
      rw [real_eval_at_crit, sub_self]
    simpa [Complex.ofReal_pow, Complex.ofReal_div] using congrArg Complex.ofReal hreal
  · have hd1 : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < d + 1).ne'
    rw [eval_derivative_kuruklisPoly hd, show ((d : ℂ) + 1) * ((d : ℝ) / (d + 1) : ℂ) - d = 0 by
      push_cast; field_simp [hd1]; ring, mul_zero]

/-- For `1 ≤ d`, `kuruklisPoly (kuruklisCrit d) d` is not separable. -/
theorem not_separable_kuruklisPoly_crit {d : ℕ} (hd : 1 ≤ d) :
    ¬ (kuruklisPoly (kuruklisCrit d) d).Separable := by
  rintro ⟨a, b, hab⟩
  obtain ⟨hroot, hderiv⟩ := kuruklisPoly_crit_double_root hd
  have h1 := congrArg (eval ((d : ℝ) / (d + 1) : ℂ)) hab
  rw [eval_add, eval_mul, eval_mul, hroot.eq_zero, hderiv, mul_zero, mul_zero, add_zero,
    eval_one] at h1
  exact zero_ne_one h1

/-- Local `C¹` root curve existence via the implicit function theorem: for `1 ≤ d`, `c₀ ≠ 0`,
`c₀ ≠ kuruklisCrit d`, and any root `s₀` of `kuruklisPoly c₀ d`, there exist an open neighborhood
`U` of `c₀` and a `C¹` map `s : ℝ → ℂ` on `U` with `s c₀ = s₀` and
`(kuruklisPoly c d).IsRoot (s c)` for all `c ∈ U`. -/
theorem kuruklis_exists_root_curve_of_ne_crit {d : ℕ} (hd : 1 ≤ d) {c₀ : ℝ}
    (hc₀ : c₀ ≠ 0) (hcrit : c₀ ≠ kuruklisCrit d) {s₀ : ℂ}
    (hs₀ : (kuruklisPoly c₀ d).IsRoot s₀) :
    ∃ U : Set ℝ, IsOpen U ∧ c₀ ∈ U ∧ ∃ s : ℝ → ℂ,
      s c₀ = s₀ ∧ ContDiffOn ℝ 1 s U ∧ ∀ c ∈ U, (kuruklisPoly c d).IsRoot (s c) := by
  let coeffFun : ℝ → (Fin (d + 1) → ℂ) := fun t i ↦
    if i.1 = 0 then (t : ℂ) else if i.1 = d then -1 else 0
  have hmonic_eq : ∀ t : ℝ, TauCeti.Polynomial.monicOfCoeff (coeffFun t) = kuruklisPoly t d :=
    fun t ↦ by
      have hfun : (fun i : Fin (d + 1) ↦ (kuruklisPoly t d).coeff i.1) = coeffFun t := by
        ext i; dsimp [coeffFun]; have hd0 : d ≠ 0 := by omega
        rcases eq_or_ne i.1 0 with h0 | h0 <;> rcases eq_or_ne i.1 d with hd_eq | hd_eq
        · omega
        · simp [kuruklisPoly_def, coeff_X_pow, coeff_C, h0, hd0.symm]
        · simp [kuruklisPoly_def, coeff_X_pow, coeff_C, hd_eq, hd0]
        · simp [kuruklisPoly_def, coeff_X_pow, coeff_C, h0, hd_eq, i.isLt.ne]
      rw [← hfun]
      exact TauCeti.Polynomial.monicOfCoeff_coeff (kuruklisPoly_monic t d)
        (natDegree_kuruklisPoly t d)
  obtain ⟨ψ, hψ0, hψa, hψ_root⟩ := TauCeti.Polynomial.exists_analyticAt_isRoot_monicOfCoeff
    (by rwa [hmonic_eq c₀])
    (by rw [hmonic_eq c₀]; exact kuruklis_roots_simple_of_ne_crit hd hc₀ hcrit hs₀)
  have hcoeff_cd : ContDiff ℝ 1 coeffFun := contDiff_pi.mpr fun i ↦ by
    dsimp [coeffFun]; split_ifs <;> [exact Complex.ofRealCLM.contDiff; exact contDiff_const;
      exact contDiff_const]
  have hev : ∀ᶠ t in 𝓝 c₀,
      ContDiffAt ℝ 1 (fun x ↦ ψ (coeffFun x)) t ∧ (kuruklisPoly t d).IsRoot (ψ (coeffFun t)) := by
    filter_upwards [hcoeff_cd.continuous.continuousAt.eventually hψa.eventually_analyticAt,
      hcoeff_cd.continuous.continuousAt.eventually hψ_root] with t ht_an ht_root
    exact ⟨((ht_an.contDiffAt : ContDiffAt ℂ 1 ψ (coeffFun t)).restrict_scalars ℝ).comp t
      hcoeff_cd.contDiffAt, by rwa [← hmonic_eq t]⟩
  obtain ⟨U, hU_sub, hU_open, hc₀U⟩ := _root_.mem_nhds_iff.mp hev
  exact ⟨U, hU_open, hc₀U, fun t ↦ ψ (coeffFun t), hψ0,
    fun t ht ↦ (hU_sub ht).1.contDiffWithinAt, fun t ht ↦ (hU_sub ht).2⟩

/-- For `1 ≤ d` and `0 < c < kuruklisCrit d`, any smooth branch of roots `s : ℝ → ℂ` on an open
set `U ⊆ (0, kuruklisCrit d)` other than the dominant real root `kuruklisMaxRootMod c d` has
strictly positive derivative of `‖s t‖ ^ 2` at `c ∈ U`. -/
theorem kuruklis_other_root_branch_strictMono {d : ℕ} (hd : 1 ≤ d) {U : Set ℝ}
    (hU : IsOpen U) (hUsub : U ⊆ Set.Ioo 0 (kuruklisCrit d)) {s : ℝ → ℂ} {c : ℝ}
    (hc : c ∈ U) (hs_diff : DifferentiableAt ℝ s c)
    (hs_root : ∀ c' ∈ U, (kuruklisPoly c' d).IsRoot (s c'))
    (hs_ne : s c ≠ (kuruklisMaxRootMod c d : ℂ)) :
    0 < deriv (fun t ↦ ‖s t‖ ^ 2) c := by
  have hc_Ioo := hUsub hc; have hc_pos : 0 < c := hc_Ioo.1
  set z : ℂ := s c; set s' : ℂ := deriv s c
  have hz_root : (kuruklisPoly c d).IsRoot z := hs_root c hc
  have hz_lt := norm_lt_of_isRoot_ne_kuruklisMaxRootMod hd hc_pos hc_Ioo.2 hz_root hs_ne
  have hz_ne0 : z ≠ 0 := fun hz0 ↦ by
    rw [isRoot_kuruklisPoly_iff, hz0, zero_pow (Nat.succ_ne_zero d), zero_pow (by omega)] at hz_root
    simp only [sub_self, zero_add, Complex.ofReal_eq_zero] at hz_root; exact hc_pos.ne' hz_root
  have hz_norm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne0
  have hpoly_ev : (fun t : ℝ ↦ (s t) ^ (d + 1) - (s t) ^ d + (t : ℂ)) =ᶠ[𝓝 c] 0 := by
    filter_upwards [hU.mem_nhds hc] with t ht; simpa [isRoot_kuruklisPoly_iff] using hs_root t ht
  have hs_hd : HasDerivAt s s' c := hs_diff.hasDerivAt
  have hofReal : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 c := Complex.ofRealCLM.hasDerivAt
  have hderiv0 : ((d + 1 : ℂ) * z ^ d - (d : ℂ) * z ^ (d - 1)) * s' + 1 = 0 := by
    have heq := (((hs_hd.pow (d + 1)).sub (hs_hd.pow d)).add hofReal).deriv.symm.trans
      (hpoly_ev.deriv_eq ▸ deriv_const c (0 : ℂ))
    dsimp [z, s']; push_cast at heq; linear_combination heq
  have hmul_z : ((d + 1 : ℂ) * c - z ^ d) * (s' / z) = 1 := by
    have hpow_z : z ^ d = z ^ (d - 1) * z := by rw [← pow_succ, Nat.sub_add_cancel hd]
    have hroot_eq : z ^ (d + 1) = z ^ d - (c : ℂ) := by
      linear_combination (isRoot_kuruklisPoly_iff c d z).mp hz_root
    calc ((d + 1 : ℂ) * c - z ^ d) * (s' / z)
        = ((d : ℂ) * z ^ d - (d + 1 : ℂ) * z ^ (d + 1)) * (s' / z) := by rw [hroot_eq]; ring
      _ = -(((d + 1 : ℂ) * z ^ d - (d : ℂ) * z ^ (d - 1)) * s') := by
          rw [pow_succ', hpow_z]; field_simp [hz_ne0]; ring
      _ = 1 := by linear_combination -hderiv0
  have h1z_gt : 1 / ((d : ℝ) + 1) < ‖1 - z‖ := by
    have htri : 1 - ‖z‖ ≤ ‖(1 : ℂ) - z‖ := by simpa using norm_sub_norm_le (1 : ℂ) z
    have : 1 - (d : ℝ) / (d + 1) = 1 / ((d : ℝ) + 1) := by field_simp; ring
    linarith
  have h1z_ne : (1 : ℂ) - z ≠ 0 :=
    norm_pos_iff.mp ((by positivity : (0 : ℝ) < 1 / (d + 1)).trans h1z_gt)
  have hzd_eq : z ^ d = (c : ℂ) / (1 - z) := by
    have h1 := (isRoot_kuruklisPoly_iff c d z).mp hz_root; rw [pow_succ'] at h1
    exact eq_div_of_mul_eq h1z_ne (by linear_combination -h1)
  have hre_zd_lt : (z ^ d).re < (d + 1 : ℝ) * c := by
    refine (Complex.re_le_norm _).trans_lt ?_
    rw [hzd_eq, norm_div, Complex.norm_real, Real.norm_of_nonneg hc_pos.le,
      div_lt_iff₀ (norm_pos_iff.mpr h1z_ne)]
    have hmul := mul_lt_mul_of_pos_left h1z_gt (by positivity : (0 : ℝ) < (d + 1) * c)
    have hsimp : (d + 1 : ℝ) * c * (1 / ((d : ℝ) + 1)) = c := by field_simp
    linarith
  have hw_re_pos : 0 < (((d + 1 : ℂ) * c - z ^ d).re) := by
    simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.natCast_re, Complex.one_re,
      Complex.ofReal_re, Complex.add_im, Complex.natCast_im, Complex.one_im, add_zero,
      Complex.ofReal_im, mul_zero, sub_zero]
    exact sub_pos.mpr hre_zd_lt
  have hw_ne : (d + 1 : ℂ) * c - z ^ d ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at hw_re_pos; exact lt_irrefl 0 hw_re_pos
  have hdiv_re_pos : 0 < (s' / z).re := by
    rw [eq_inv_of_mul_eq_one_left (by rwa [mul_comm] : (s' / z) * ((d + 1 : ℂ) * c - z ^ d) = 1),
      Complex.inv_re]
    exact div_pos hw_re_pos (Complex.normSq_pos.mpr hw_ne)
  have hsq_d : HasDerivAt (fun t ↦ ‖s t‖ ^ 2) (2 * (z.re * s'.re + z.im * s'.im)) c := by
    have heq : (fun t ↦ ‖s t‖ ^ 2) = fun t ↦ (s t).re ^ 2 + (s t).im ^ 2 := by
      ext t; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [heq]; convert (((Complex.reCLM.hasFDerivAt.comp_hasDerivAt c hs_hd).fun_pow 2).fun_add
      ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt c hs_hd).fun_pow 2)) using 1
    · rfl
    · simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, z]; norm_num; ring
  have hre_prod : z.re * s'.re + z.im * s'.im = ‖z‖ ^ 2 * (s' / z).re := by
    rw [div_eq_mul_inv, Complex.inv_def, Complex.mul_re, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.normSq_eq_norm_sq]
    field_simp [(pow_pos hz_norm_pos 2).ne']; ring
  rw [hsq_d.deriv, hre_prod]; exact mul_pos two_pos (mul_pos (pow_pos hz_norm_pos 2) hdiv_re_pos)

end MonotonicityAndBranches

/-! ### 4. Exact Degree-1 Evaluation -/

section DegreeOne

/-- Closed-form maximum root modulus for `d = 1`: for every `c : ℝ`,
`kuruklisMaxRootMod c 1 = if c ≤ 1 / 4 then (1 + Real.sqrt (1 - 4 * c)) / 2 else Real.sqrt c`. -/
theorem kuruklisMaxRootMod_one_eq (c : ℝ) :
    kuruklisMaxRootMod c 1 =
      if c ≤ 1 / 4 then (1 + Real.sqrt (1 - 4 * c)) / 2 else Real.sqrt c := by
  split_ifs with hc
  · set u : ℝ := Real.sqrt (1 - 4 * c); have hu_sq : u ^ 2 = 1 - 4 * c := Real.sq_sqrt (by linarith)
    set r₁ : ℝ := (1 + u) / 2; set r₂ : ℝ := (1 - u) / 2
    have hfac : ∀ s : ℂ, (kuruklisPoly c 1).IsRoot s ↔ s = (r₁ : ℂ) ∨ s = (r₂ : ℂ) := fun s ↦ by
      rw [isRoot_kuruklisPoly_iff, pow_one, show (1 + 1 : ℕ) = 2 by rfl]
      have hid : s ^ 2 - s + (c : ℂ) = (s - (r₁ : ℂ)) * (s - (r₂ : ℂ)) := by
        dsimp [r₁, r₂]; push_cast
        linear_combination (by exact_mod_cast hu_sq : (u : ℂ) ^ 2 = 1 - 4 * (c : ℂ)) / 4
      rw [hid, mul_eq_zero, sub_eq_zero, sub_eq_zero]
    have hu_nn : 0 ≤ u := Real.sqrt_nonneg _; have hr₁_nn : 0 ≤ r₁ := by dsimp [r₁]; linarith
    have hr₂_le : |r₂| ≤ r₁ := by dsimp [r₁, r₂]; rw [abs_le]; constructor <;> linarith
    refine le_antisymm (kuruklisMaxRootMod_le_iff.mpr fun s hs ↦ ?_)
      (by have hn := norm_le_kuruklisMaxRootMod ((hfac (r₁ : ℂ)).mpr (Or.inl rfl))
          rwa [Complex.norm_real, Real.norm_of_nonneg hr₁_nn] at hn)
    rcases (hfac s).mp hs with rfl | rfl
    · rw [Complex.norm_real, Real.norm_of_nonneg hr₁_nn]
    · rwa [Complex.norm_real, Real.norm_eq_abs]
  · push Not at hc; set u : ℝ := Real.sqrt (4 * c - 1)
    have hu_sq : u ^ 2 = 4 * c - 1 := Real.sq_sqrt (by linarith)
    set z₁ : ℂ := ((1 : ℂ) + (u : ℂ) * Complex.I) / 2
    set z₂ : ℂ := ((1 : ℂ) - (u : ℂ) * Complex.I) / 2
    have hfac : ∀ s : ℂ, (kuruklisPoly c 1).IsRoot s ↔ s = z₁ ∨ s = z₂ := fun s ↦ by
      rw [isRoot_kuruklisPoly_iff, pow_one, show (1 + 1 : ℕ) = 2 by rfl]
      have hid : s ^ 2 - s + (c : ℂ) = (s - z₁) * (s - z₂) := by
        dsimp [z₁, z₂]
        rw [show (c : ℂ) = (1 + (u : ℂ) ^ 2) / 4 by
          linear_combination -(by exact_mod_cast hu_sq : (u : ℂ) ^ 2 = 4 * (c : ℂ) - 1) / 4]
        ring_nf; rw [Complex.I_sq]; ring
      rw [hid, mul_eq_zero, sub_eq_zero, sub_eq_zero]
    have hnorm : ∀ σ : ℝ, σ ^ 2 = 1 →
        ‖((1 : ℂ) + (σ * u : ℝ) * Complex.I) / 2‖ = Real.sqrt c := fun σ hσ ↦ by
      rw [← pow_left_inj₀ (norm_nonneg _) (Real.sqrt_nonneg c) two_ne_zero,
        Real.sq_sqrt (by linarith), Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.div_re, Complex.div_im, Complex.add_re, Complex.add_im, Complex.one_re,
        Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.normSq_ofNat]
      nlinarith [hu_sq, hσ]
    have hnorm1 : ‖z₁‖ = Real.sqrt c := by simpa [z₁] using hnorm 1 (by norm_num)
    have hnorm2 : ‖z₂‖ = Real.sqrt c := by simpa [z₂, sub_eq_add_neg] using hnorm (-1) (by norm_num)
    refine le_antisymm (kuruklisMaxRootMod_le_iff.mpr fun s hs ↦ ?_)
      (by have hn := norm_le_kuruklisMaxRootMod ((hfac z₁).mpr (Or.inl rfl)); rwa [hnorm1] at hn)
    rcases (hfac s).mp hs with rfl | rfl <;> [exact hnorm1.le; exact hnorm2.le]

end DegreeOne

end Papers.arxiv_2206_09916

end
