module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shingyu Leung, "A Quaternion--BCH Framework for the Local Accuracy of SIDER Interpolation",
arXiv:2606.12833 (2026-06-11), https://arxiv.org/abs/2606.12833. Original paper copyright (c) 2026
Shingyu Leung, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2606_12833.BchSlerp
public import Papers.arxiv_2606_12833.FormalOrderRaising
public import Papers.arxiv_2606_12833.SmoothHadamard

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.NoncommRing
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Analytic Recursive Order Raising for SIDER Interpolation

Formalizes the analytic local divided-error representation (`IsLocalDividedError`) and recursive
order-raising theorem (`exists_isLocalDividedError_sider_succ`, Lemma `\label{lem:order_raising}`)
of Section 6 (`\label{sec:recursive_order_raising}`) of Shingyu Leung,
*A Quaternion--BCH Framework for the Local Accuracy of SIDER Interpolation* (`arXiv:2606.12833`),
under standard Lean axioms.
-/

@[expose] public section

open Filter Topology
open scoped Asymptotics ContDiff Nat Quaternion

namespace Papers.arxiv_2606_12833

section AnalyticOrderRaising

/-- Analytic local filtered divided-error representation of level `k` around `(s₀, ξ₀, 0)`:
`E (s, ξ, h) = (h ^ (k + 1) * nodalVal k ξ) • C (s, ξ, h)` near `(s₀, ξ₀, 0)`, where `C` is
`C^∞` at `(s₀, ξ₀, 0)` and its `r`-th `h`-Taylor coefficient at `h = 0` has vanishing `(r + 1)`-st
`ξ`-derivative near `(s₀, ξ₀)`. -/
def IsLocalDividedError (k : ℕ) (E C : ℝ × ℝ × ℝ → ℍ) (s₀ ξ₀ : ℝ) : Prop :=
  ContDiffAt ℝ ∞ C (s₀, ξ₀, 0) ∧
    (∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (s₀, ξ₀, 0), E p = (p.2.2 ^ (k + 1) * nodalVal k p.2.1) • C p) ∧
    (∀ r : ℕ, ∀ᶠ q : ℝ × ℝ in 𝓝 (s₀, ξ₀),
      iteratedDeriv (r + 1) (fun ξ : ℝ ↦ iteratedDeriv r (fun h : ℝ ↦ C (q.1, ξ, h)) 0) q.2 = 0)

theorem isLocalDividedError_def (k : ℕ) (E C : ℝ × ℝ × ℝ → ℍ) (s₀ ξ₀ : ℝ) :
    IsLocalDividedError k E C s₀ ξ₀ ↔
      ContDiffAt ℝ ∞ C (s₀, ξ₀, 0) ∧
        (∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (s₀, ξ₀, 0), E p = (p.2.2 ^ (k + 1) * nodalVal k p.2.1) • C p) ∧
        (∀ r : ℕ, ∀ᶠ q : ℝ × ℝ in 𝓝 (s₀, ξ₀),
          iteratedDeriv (r + 1)
            (fun ξ : ℝ ↦ iteratedDeriv r (fun h : ℝ ↦ C (q.1, ξ, h)) 0) q.2 = 0) := Iff.rfl

private lemma hasDerivAt_id_smul_zero {g : ℝ → ℍ} (hg : ContinuousAt g 0) :
    HasDerivAt (fun y : ℝ ↦ y • g y) (g 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine (hg.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh0 : h ≠ 0 := hh; simp [slope_def_module, smul_smul, inv_mul_cancel₀ hh0]

private lemma contDiffAt_iteratedDeriv_one :
    ∀ (n : ℕ) {f : ℝ → ℍ} {x : ℝ}, ContDiffAt ℝ ((n + 1 : ℕ) : ℕ∞ω) f x →
      ContDiffAt ℝ (1 : ℕ∞ω) (iteratedDeriv n f) x
  | 0, _, _, hf => by simpa using hf
  | n + 1, f, x, hf => by
    rw [show iteratedDeriv (n + 1) f = iteratedDeriv n (deriv f) by
      funext y; rw [iteratedDeriv_succ']]
    exact contDiffAt_iteratedDeriv_one n
      (hf.derivWithin (m := (n + 1 : ℕ)) (by exact_mod_cast le_rfl))

private lemma iteratedDeriv_h_smul :
    ∀ (n : ℕ) {f : ℝ → ℍ} {x : ℝ}, ContDiffAt ℝ (n : ℕ∞ω) f x →
      iteratedDeriv n (fun h : ℝ ↦ h • f h) x =
        x • iteratedDeriv n f x + (n : ℝ) • iteratedDeriv (n - 1) f x
  | 0, _, _, _ => by simp
  | n + 1, f, x, hf => by
    obtain ⟨U, hU_nhds, hf_on⟩ := hf.contDiffOn (n := ((n + 1 : ℕ) : ℕ∞ω)) le_rfl (by simp)
    obtain ⟨V, hVU, hV_open, hmem⟩ := mem_nhds_iff.mp hU_nhds
    have hev : iteratedDeriv n (fun h : ℝ ↦ h • f h) =ᶠ[𝓝 x]
        fun y : ℝ ↦ y • iteratedDeriv n f y + (n : ℝ) • iteratedDeriv (n - 1) f y := by
      filter_upwards [hV_open.mem_nhds hmem] with y hy
      exact iteratedDeriv_h_smul n
        (((hf_on.mono hVU).contDiffAt (hV_open.mem_nhds hy)).of_le
          (by exact_mod_cast Nat.le_succ n))
    have hdn : HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f x) x := by
      rw [iteratedDeriv_succ]
      exact ((contDiffAt_iteratedDeriv_one n hf).differentiableAt one_ne_zero).hasDerivAt
    have hd_all : HasDerivAt
        (fun y : ℝ ↦ y • iteratedDeriv n f y + (n : ℝ) • iteratedDeriv (n - 1) f y)
        (x • iteratedDeriv (n + 1) f x + ((n + 1 : ℕ) : ℝ) • iteratedDeriv n f x) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ y • iteratedDeriv n f y)
          (x • iteratedDeriv (n + 1) f x + (1 : ℝ) • iteratedDeriv n f x) x := by
        convert (hasDerivAt_id' x).smul hdn using 1
      cases n with
      | zero => simpa [add_comm] using h1
      | succ m =>
        have hdm : HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m + 1) f x) x := by
          rw [iteratedDeriv_succ]
          exact ((contDiffAt_iteratedDeriv_one m
            (hf.of_le (by exact_mod_cast (by omega : m + 1 ≤ m + 2)))).differentiableAt
            one_ne_zero).hasDerivAt
        convert h1.add (hdm.const_smul (((m + 1 : ℕ) : ℝ))) using 1
        · rfl
        · push_cast; module
    rw [iteratedDeriv_succ, hev.deriv_eq, hd_all.deriv, Nat.add_sub_cancel]

private lemma iteratedDeriv_h_smul_zero :
    ∀ (n : ℕ) {f : ℝ → ℍ}, ContDiffAt ℝ (n : ℕ∞ω) f 0 →
      iteratedDeriv (n + 1) (fun h : ℝ ↦ h • f h) 0 = ((n + 1 : ℕ) : ℝ) • iteratedDeriv n f 0
  | 0, _, hf => by
    rw [iteratedDeriv_one, iteratedDeriv_zero, Nat.cast_add, Nat.cast_zero, Nat.cast_one,
      zero_add, one_smul]
    exact (hasDerivAt_id_smul_zero hf.continuousAt).deriv
  | n + 1, f, hf => by
    obtain ⟨U, hU_nhds, hf_on⟩ := hf.contDiffOn (n := ((n + 1 : ℕ) : ℕ∞ω)) le_rfl (by simp)
    obtain ⟨V, hVU, hV_open, hmem⟩ := mem_nhds_iff.mp hU_nhds
    have hev : iteratedDeriv (n + 1) (fun h : ℝ ↦ h • f h) =ᶠ[𝓝 (0 : ℝ)]
        fun y : ℝ ↦ y • iteratedDeriv (n + 1) f y + ((n + 1 : ℕ) : ℝ) • iteratedDeriv n f y := by
      filter_upwards [hV_open.mem_nhds hmem] with y hy
      rw [iteratedDeriv_h_smul (n + 1) ((hf_on.mono hVU).contDiffAt (hV_open.mem_nhds hy)),
        Nat.add_sub_cancel]
    have hcont : ContinuousAt (iteratedDeriv (n + 1) f) 0 := by
      rw [show iteratedDeriv (n + 1) f = deriv (iteratedDeriv n f) by
        funext y; rw [iteratedDeriv_succ]]
      exact ((contDiffAt_iteratedDeriv_one n hf).derivWithin (m := (0 : ℕ)) le_rfl).continuousAt
    have hdn : HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f 0) 0 := by
      rw [iteratedDeriv_succ]
      exact ((contDiffAt_iteratedDeriv_one n hf).differentiableAt one_ne_zero).hasDerivAt
    have hsum : HasDerivAt
        (fun y : ℝ ↦ y • iteratedDeriv (n + 1) f y + ((n + 1 : ℕ) : ℝ) • iteratedDeriv n f y)
        (iteratedDeriv (n + 1) f 0 + ((n + 1 : ℕ) : ℝ) • iteratedDeriv (n + 1) f 0) 0 := by
      convert (hasDerivAt_id_smul_zero hcont).add (hdn.const_smul (((n + 1 : ℕ) : ℝ))) using 1
    rw [iteratedDeriv_succ, hev.deriv_eq, hsum.deriv]
    push_cast; module

private lemma exists_iteratedDeriv_pow_smul_zero (r m : ℕ) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ (f : ℝ → ℍ), ContDiffAt ℝ ((r + m : ℕ) : ℕ∞ω) f 0 →
      iteratedDeriv (r + m) (fun h : ℝ ↦ h ^ m • f h) 0 = c • iteratedDeriv r f 0 := by
  induction m with
  | zero => refine ⟨1, one_ne_zero, fun f _ ↦ by simp⟩
  | succ m ih =>
    obtain ⟨c, hc0, ih_eq⟩ := ih
    refine ⟨((r + m + 1 : ℕ) : ℝ) * c, mul_ne_zero (by positivity) hc0, fun f hf ↦ ?_⟩
    have hpow_cd : ContDiffAt ℝ ((r + m : ℕ) : ℕ∞ω) (fun h : ℝ ↦ h ^ m • f h) 0 :=
      ((contDiffAt_id.pow m).smul hf).of_le (by exact_mod_cast Nat.le_succ _)
    rw [show r + (m + 1) = (r + m) + 1 by omega,
      show (fun h : ℝ ↦ h ^ (m + 1) • f h) = fun h : ℝ ↦ h • (h ^ m • f h) by
        funext h; rw [pow_succ', mul_smul],
      iteratedDeriv_h_smul_zero (r + m) hpow_cd,
      ih_eq f (hf.of_le (by exact_mod_cast (by omega : r + m ≤ r + (m + 1)))), smul_smul]

private lemma iteratedDeriv_eq_zero_of_isBigO_pow :
    ∀ (r : ℕ) {R : ℝ → ℍ}, ContDiffAt ℝ (r : ℕ∞ω) R 0 →
      R =O[𝓝 (0 : ℝ)] (fun h ↦ |h| ^ (r + 1)) → iteratedDeriv r R 0 = 0
  | 0, R, _, hO => by
    rw [iteratedDeriv_zero]; obtain ⟨_, hC⟩ := hO.bound
    simpa [norm_le_zero_iff] using hC.self_of_nhds
  | r + 1, R, hR, hO => by
    have hR0 : R 0 = 0 := by
      obtain ⟨_, hC⟩ := hO.bound
      simpa [zero_pow (by omega : r + 2 ≠ 0), norm_le_zero_iff] using hC.self_of_nhds
    obtain ⟨U₁, hU₁, hR_on⟩ :=
      (hR.of_le (by exact_mod_cast (by omega : 1 ≤ r + 1))).contDiffOn (n := 1) le_rfl (by simp)
    obtain ⟨U₂, hU₂, hdR_on⟩ :=
      (hR.derivWithin (m := (r : ℕ)) (by exact_mod_cast le_rfl)).contDiffOn le_rfl (by simp)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU₁ hU₂)
    let R₁ : ℝ → ℍ := fun h ↦ ∫ t in (0 : ℝ)..1, deriv R (t * h)
    let B := Metric.ball (0 : ℝ) δ
    have hseg_b : ∀ {h t : ℝ}, h ∈ B → |t| ≤ 1 → t * h ∈ B := fun {h t} hh ht ↦ by
      simp only [B, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_mul] at hh ⊢
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right ht (abs_nonneg h)) (by linarith)
    have hR₁_cd : ContDiffAt ℝ (r : ℕ∞ω) R₁ 0 :=
      ((show ContDiffOn ℝ (r : ℕ∞ω) (fun h ↦ ∫ t : unitInterval, deriv R ((t : ℝ) * h)) B by
          simpa using TauCeti.contDiffOn_integral_smul_of_contDiffOn
            (MeasureTheory.integrable_const (1 : ℝ)) continuous_subtype_val
            ((Metric.isOpen_ball.prod isOpen_univ).inter
              ((continuous_snd.mul continuous_fst).isOpen_preimage B Metric.isOpen_ball))
            ((hdR_on.mono fun x hx ↦ (hball hx).2).comp
              (contDiff_snd.mul contDiff_fst).contDiffOn fun _ hq ↦ hq.2)
            (fun h hh t ↦ ⟨⟨hh, Set.mem_univ _⟩,
              hseg_b hh (abs_le.mpr ⟨by linarith [t.2.1], t.2.2⟩)⟩)).contDiffAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun h ↦ TauCeti.intervalIntegral_eq_integral_unitInterval _)
    have hR_fac : R =ᶠ[𝓝 (0 : ℝ)] fun h ↦ h • R₁ h := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh
      have hseg : ∀ t ∈ Set.uIcc (0 : ℝ) 1, t * h ∈ B := fun t ht ↦ by
        rw [Set.uIcc_of_le zero_le_one] at ht
        exact hseg_b hh (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y ↦ R (y * h))
        (f' := fun y ↦ h • deriv R (y * h)) (fun t ht ↦ by
          have hdiff := ((hR_on.mono fun x hx ↦ (hball hx).1).contDiffAt
            (Metric.isOpen_ball.mem_nhds (hseg t ht))).differentiableAt one_ne_zero
          simpa [Function.comp_def] using
            HasDerivAt.scomp t hdiff.hasDerivAt ((hasDerivAt_id t).mul_const h))
        (((continuousOn_const (c := h)).smul
          ((hdR_on.mono fun x hx ↦ (hball hx).2).continuousOn.comp
            (continuous_id.mul continuous_const).continuousOn hseg)).intervalIntegrable)
      rw [one_mul, zero_mul, hR0, sub_zero, intervalIntegral.integral_smul] at hftc
      exact hftc.symm
    obtain ⟨C, hC⟩ := hO.bound; let C' := max C 0
    have hR₁_ne : ∀ᶠ h in 𝓝[≠] (0 : ℝ), ‖R₁ h‖ ≤ C' * |h| ^ (r + 1) := by
      rw [eventually_nhdsWithin_iff]; filter_upwards [hC, hR_fac] with h hh1 hh2 hne
      rw [hh2, norm_smul, Real.norm_eq_abs,
        Real.norm_of_nonneg (by positivity : 0 ≤ |h| ^ (r + 2))] at hh1
      exact le_of_mul_le_mul_left (hh1.trans (by
        calc C * |h| ^ (r + 2) ≤ C' * |h| ^ (r + 2) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
          _ = |h| * (C' * |h| ^ (r + 1)) := by rw [pow_succ']; ring)) (abs_pos.mpr hne)
    have hR₁_0 := le_of_tendsto_of_tendsto
      (ContinuousAt.continuousWithinAt hR₁_cd.continuousAt.norm)
      (((continuous_const.mul (continuous_abs.pow (r + 1))).tendsto 0).mono_left
        nhdsWithin_le_nhds) hR₁_ne
    rw [hR_fac.iteratedDeriv_eq (r + 1), iteratedDeriv_h_smul_zero r hR₁_cd,
      iteratedDeriv_eq_zero_of_isBigO_pow r hR₁_cd (Asymptotics.isBigO_iff.mpr ⟨C', by
        filter_upwards [eventually_nhdsWithin_iff.mp hR₁_ne] with h hh
        rw [Real.norm_of_nonneg (by positivity : 0 ≤ |h| ^ (r + 1))]
        exact (eq_or_ne h 0).elim (fun h0 ↦ h0 ▸ hR₁_0) hh⟩), smul_zero]

private noncomputable def taylorSeries (F : ℝ → ℍ) : PowerSeries ℍ :=
  PowerSeries.mk fun n ↦ ((n.factorial : ℝ)⁻¹) • iteratedDeriv n F 0

private lemma coeff_taylorSeries (F : ℝ → ℍ) (n : ℕ) :
    PowerSeries.coeff n (taylorSeries F) = ((n.factorial : ℝ)⁻¹) • iteratedDeriv n F 0 :=
  PowerSeries.coeff_mk n _

private lemma coeff_taylorSeries_neg (F : ℝ → ℍ) (n : ℕ) :
    PowerSeries.coeff n (taylorSeries (fun h ↦ -F h)) = PowerSeries.coeff n (-taylorSeries F) := by
  rw [map_neg (PowerSeries.coeff n), coeff_taylorSeries, coeff_taylorSeries,
    iteratedDeriv_fun_neg, smul_neg]

private lemma coeff_taylorSeries_smul (c : ℝ) (F : ℝ → ℍ) (n : ℕ) :
    PowerSeries.coeff n (taylorSeries (fun h ↦ c • F h)) =
      PowerSeries.coeff n (c • taylorSeries F) := by
  rw [PowerSeries.coeff_smul, coeff_taylorSeries, coeff_taylorSeries,
    iteratedDeriv_fun_const_smul_field, smul_comm]

private lemma coeff_taylorSeries_mul {M : ℕ} {F G : ℝ → ℍ}
    (hF : ContDiffAt ℝ (M : ℕ∞ω) F 0) (hG : ContDiffAt ℝ (M : ℕ∞ω) G 0) {n : ℕ} (hn : n ≤ M) :
    PowerSeries.coeff n (taylorSeries (fun h ↦ F h * G h)) =
      PowerSeries.coeff n (taylorSeries F * taylorSeries G) := by
  rw [coeff_taylorSeries, PowerSeries.coeff_mul,
    iteratedDeriv_fun_mul (hF.of_le (by exact_mod_cast hn)) (hG.of_le (by exact_mod_cast hn)),
    Finset.smul_sum, ← Nat.succ_eq_add_one, ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ ((n.factorial : ℝ)⁻¹) • ((n.choose i : ℍ) * iteratedDeriv i F 0 *
        iteratedDeriv j G 0)) n]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hsum : x.1 + x.2 = n := Finset.mem_antidiagonal.mp hx
  rw [coeff_taylorSeries, coeff_taylorSeries, smul_mul_smul_comm,
    show ((n.choose x.1 : ℍ) * iteratedDeriv x.1 F 0 * iteratedDeriv x.2 G 0) =
      (n.choose x.1 : ℝ) • (iteratedDeriv x.1 F 0 * iteratedDeriv x.2 G 0) by
      rw [mul_assoc, Algebra.smul_def]; rfl, smul_smul, ← hsum]; congr 1
  have hchoose : ((x.1 + x.2).choose x.1 : ℝ) * (x.1.factorial : ℝ) * (x.2.factorial : ℝ) =
      ((x.1 + x.2).factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right x.1 x.2)
    rw [Nat.add_sub_cancel_left] at h; exact_mod_cast h
  field_simp [(Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _) : ((x.1 + x.2).factorial : ℝ) ≠ 0),
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _) : (x.1.factorial : ℝ) ≠ 0),
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _) : (x.2.factorial : ℝ) ≠ 0)]; linarith

private lemma coeff_taylorSeries_pow {M : ℕ} {F : ℝ → ℍ} (hF : ContDiffAt ℝ (M : ℕ∞ω) F 0) :
    ∀ (d : ℕ) {n : ℕ} (_ : n ≤ M),
      PowerSeries.coeff n (taylorSeries (fun h ↦ F h ^ d)) =
        PowerSeries.coeff n (taylorSeries F ^ d)
  | 0, r, _ => by
    rw [pow_zero, coeff_taylorSeries, PowerSeries.coeff_one]
    rcases r with _ | r <;> simp [iteratedDeriv_const]
  | d + 1, n, hn => by
    rw [show (fun h ↦ F h ^ (d + 1)) = fun h ↦ F h ^ d * F h by funext h; rw [pow_succ],
      pow_succ, coeff_taylorSeries_mul (hF.pow d) hF hn, PowerSeries.coeff_mul,
      PowerSeries.coeff_mul]
    exact Finset.sum_congr rfl fun x hx ↦ by
      have := Finset.mem_antidiagonal.mp hx; rw [coeff_taylorSeries_pow hF d (by omega)]

private lemma coeff_taylorSeries_h_smul {M : ℕ} {F : ℝ → ℍ}
    (hF : ContDiffAt ℝ (M : ℕ∞ω) F 0) {r : ℕ} (hr : r ≤ M) :
    PowerSeries.coeff r (taylorSeries (fun h ↦ h • F h)) =
      PowerSeries.coeff r (PowerSeries.X * taylorSeries F) := by
  cases r with
  | zero => rw [PowerSeries.coeff_zero_X_mul, coeff_taylorSeries]; simp
  | succ r =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_taylorSeries, coeff_taylorSeries,
      iteratedDeriv_h_smul_zero r (hF.of_le (by exact_mod_cast Nat.le_of_succ_le hr)), smul_smul,
      Nat.factorial_succ, Nat.cast_mul]; congr 1
    field_simp [(by positivity : ((r + 1 : ℕ) : ℝ) ≠ 0)]

private lemma coeff_taylorSeries_h_pow_smul {M : ℕ} {F : ℝ → ℍ} (hF : ContDiffAt ℝ (M : ℕ∞ω) F 0) :
    ∀ (d : ℕ) {r : ℕ} (_ : r ≤ M),
      PowerSeries.coeff r (taylorSeries (fun h ↦ h ^ d • F h)) =
        PowerSeries.coeff r (PowerSeries.X ^ d * taylorSeries F)
  | 0, r, _ => by simp
  | d + 1, 0, _ => by
    rw [show (fun h : ℝ ↦ h ^ (d + 1) • F h) = fun h : ℝ ↦ h • (h ^ d • F h) by
      funext h; rw [pow_succ', mul_smul],
      coeff_taylorSeries_h_smul (F := fun h : ℝ ↦ h ^ d • F h) ((contDiffAt_id.pow d).smul hF)
        (Nat.zero_le _), pow_succ', mul_assoc, PowerSeries.coeff_zero_X_mul,
      PowerSeries.coeff_zero_X_mul]
  | d + 1, r + 1, hr => by
    rw [show (fun h : ℝ ↦ h ^ (d + 1) • F h) = fun h : ℝ ↦ h • (h ^ d • F h) by
      funext h; rw [pow_succ', mul_smul],
      coeff_taylorSeries_h_smul (F := fun h : ℝ ↦ h ^ d • F h) ((contDiffAt_id.pow d).smul hF) hr,
      pow_succ', mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
      coeff_taylorSeries_h_pow_smul hF d (by omega)]

private lemma isBigO_comp_pow_of_contDiffAt {M : ℕ} (hM : 1 ≤ M) {F : ℝ → ℍ}
    (hF : ContDiffAt ℝ (M : ℕ∞ω) F 0) (hF0 : F 0 = 0) {g : ℍ → ℍ} {k : ℕ}
    (hg : g =O[𝓝 (0 : ℍ)] fun x : ℍ ↦ ‖x‖ ^ k) :
    (fun h ↦ g (F h)) =O[𝓝 (0 : ℝ)] fun h : ℝ ↦ |h| ^ k :=
  (hg.comp_tendsto
      (by have hc : Tendsto F (𝓝 0) (𝓝 (F 0)) := hF.continuousAt; rwa [hF0] at hc)).trans
    (((by simpa [hF0] using (hF.differentiableAt
      (by exact_mod_cast (by omega : M ≠ 0))).hasFDerivAt.isBigO_sub :
      F =O[𝓝 (0 : ℝ)] fun h ↦ h).trans
      ((Asymptotics.isBigO_refl (fun h : ℝ ↦ h) (𝓝 (0 : ℝ))).norm_right)).norm_left.pow k)

private lemma coeff_taylorSeries_eq_of_isBigO {M r : ℕ} (hr : r ≤ M) {F P : ℝ → ℍ}
    (hF : ContDiffAt ℝ (M : ℕ∞ω) F 0) (hP : ContDiffAt ℝ (M : ℕ∞ω) P 0)
    (hO : (fun h ↦ F h - P h) =O[𝓝 (0 : ℝ)] fun h ↦ |h| ^ (r + 1)) :
    PowerSeries.coeff r (taylorSeries F) = PowerSeries.coeff r (taylorSeries P) := by
  rw [coeff_taylorSeries, coeff_taylorSeries]
  have hdiff0 := iteratedDeriv_eq_zero_of_isBigO_pow r ((hF.sub hP).of_le (by exact_mod_cast hr)) hO
  rw [iteratedDeriv_fun_sub (hF.of_le (by exact_mod_cast hr))
    (hP.of_le (by exact_mod_cast hr))] at hdiff0; rw [sub_eq_zero.mp hdiff0]

private lemma iteratedDeriv_finset_sum_pow_smul {M r : ℕ} (hr : r ≤ M) (c : ℕ → ℝ) {F : ℝ → ℍ}
    (hF : ContDiffAt ℝ (M : ℕ∞ω) F 0) :
    iteratedDeriv r (fun h : ℝ ↦ ∑ n ∈ Finset.range (r + 1), c n • (F h ^ n)) 0 =
      ∑ n ∈ Finset.range (r + 1), c n • iteratedDeriv r (fun h : ℝ ↦ F h ^ n) 0 := by
  rw [iteratedDeriv_fun_sum fun n _ ↦ ((hF.pow n).const_smul (c n)).of_le (by exact_mod_cast hr)]
  exact Finset.sum_congr rfl fun n _ ↦ iteratedDeriv_fun_const_smul_field _ _

private lemma contDiffAt_exp_comp {M : ℕ} {A : ℝ → ℍ} (hA : ContDiffAt ℝ (M : ℕ∞ω) A 0) :
    ContDiffAt ℝ (M : ℕ∞ω) (fun h ↦ NormedSpace.exp (A h)) 0 :=
  ((NormedSpace.exp_analytic (A 0)).contDiffAt.of_le le_top).comp 0 hA

private lemma coeff_taylorSeries_exp {M : ℕ} (hM : 1 ≤ M) {F : ℝ → ℍ}
    (hF : ContDiffAt ℝ (M : ℕ∞ω) F 0) (hF0 : F 0 = 0) {r : ℕ} (hr : r ≤ M) :
    PowerSeries.coeff r (taylorSeries (fun h ↦ NormedSpace.exp (F h))) =
      PowerSeries.coeff r (formalExp (taylorSeries F)) := by
  rw [coeff_taylorSeries_eq_of_isBigO hr (contDiffAt_exp_comp hF)
      (ContDiffAt.sum fun n _ ↦ (hF.pow n).const_smul _)
      (isBigO_comp_pow_of_contDiffAt hM hF hF0 (by
        simpa only [zero_add, show (NormedSpace.expSeries ℝ ℍ).partialSum (r + 1) =
            fun x : ℍ ↦ ∑ n ∈ Finset.range (r + 1), ((n.factorial : ℝ)⁻¹) • (x ^ n) by
          funext x; simp [FormalMultilinearSeries.partialSum, NormedSpace.expSeries_apply_eq]] using
          (NormedSpace.exp_hasFPowerSeriesAt_zero (𝕂 := ℝ) (𝔸 := ℍ)).isBigO_sub_partialSum_pow
            (r + 1))),
    coeff_taylorSeries, coeff_formalExp, iteratedDeriv_finset_sum_pow_smul hr _ hF, Finset.smul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [smul_comm ((r.factorial : ℝ)⁻¹)]; have hpow := coeff_taylorSeries_pow hF n hr
    rw [coeff_taylorSeries] at hpow; rw [hpow]; congr 1
    simp

private lemma coeff_taylorSeries_logOneAdd {M : ℕ} (hM : 1 ≤ M) {U : ℝ → ℍ}
    (hU : ContDiffAt ℝ (M : ℕ∞ω) U 0) (hU0 : U 0 = 0) {r : ℕ} (hr : r ≤ M) :
    PowerSeries.coeff r (taylorSeries (fun h ↦ NormedSpace.log (1 + U h))) =
      PowerSeries.coeff r (formalLogOneAdd (taylorSeries U)) := by
  let c : ℕ → ℝ := fun n ↦ if n = 0 then (0 : ℝ) else ((-1 : ℝ) ^ (n + 1) / n)
  rw [show (fun h ↦ NormedSpace.log (1 + U h)) = (fun x : ℍ ↦ NormedSpace.log x) ∘ (fun h ↦ 1 + U h)
      by rfl, coeff_taylorSeries_eq_of_isBigO hr
      ((((NormedSpace.log_hasFPowerSeriesOnBall ℝ ℍ).analyticAt_of_mem
        (by rw [hU0, add_zero]; exact Metric.mem_eball_self zero_lt_one)).contDiffAt.of_le
        le_top).comp 0 (contDiffAt_const.add hU))
      (ContDiffAt.sum fun n _ ↦ (hU.pow n).const_smul _)
      (isBigO_comp_pow_of_contDiffAt hM hU hU0 (by
        simpa only [show (NormedSpace.logSeries ℝ ℍ).partialSum (r + 1) =
            fun x : ℍ ↦ ∑ n ∈ Finset.range (r + 1), c n • (x ^ n) by
          funext x; simp only [FormalMultilinearSeries.partialSum, NormedSpace.logSeries_apply,
            List.ofFn_const, List.prod_replicate, c]
          exact Finset.sum_congr rfl fun n _ ↦ by rcases n with _ | n <;> simp] using
          (NormedSpace.log_hasFPowerSeriesOnBall ℝ ℍ).hasFPowerSeriesAt.isBigO_sub_partialSum_pow
            (r + 1))),
    coeff_taylorSeries, coeff_formalLogOneAdd, iteratedDeriv_finset_sum_pow_smul hr _ hU,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [smul_comm ((r.factorial : ℝ)⁻¹)]; have hpow := coeff_taylorSeries_pow hU n hr
    rw [coeff_taylorSeries] at hpow; rw [hpow]; rcases n with _ | n
    · simp [c]
    · dsimp only [c]; congr 1
      simp

private lemma coeff_taylorSeries_sub_one {M : ℕ} {F : ℝ → ℍ}
    (hF : ContDiffAt ℝ (M : ℕ∞ω) F 0) {r : ℕ} (hr : r ≤ M) :
    PowerSeries.coeff r (taylorSeries (fun h ↦ F h - 1)) =
      PowerSeries.coeff r (taylorSeries F - 1) := by
  rw [map_sub (PowerSeries.coeff r), coeff_taylorSeries, coeff_taylorSeries,
    PowerSeries.coeff_one, iteratedDeriv_fun_sub (hF.of_le (by exact_mod_cast hr)) contDiffAt_const]
  rcases r with _ | r <;> simp [iteratedDeriv_const]

private lemma coeff_pow_congr {A : Type*} [Ring A] {M : ℕ} {P₁ P₂ : PowerSeries A}
    (hP : ∀ m ≤ M, PowerSeries.coeff m P₁ = PowerSeries.coeff m P₂) :
    ∀ d : ℕ, ∀ m ≤ M, PowerSeries.coeff m (P₁ ^ d) = PowerSeries.coeff m (P₂ ^ d)
  | 0, m, _ => by simp
  | d + 1, m, hm => by
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    exact Finset.sum_congr rfl fun x hx ↦ by
      have := Finset.mem_antidiagonal.mp hx
      rw [coeff_pow_congr hP d x.1 (by omega), hP x.2 (by omega)]

private lemma coeff_formalBch_congr {A : Type*} [Ring A] [Algebra ℚ A] {M : ℕ}
    {A₁ A₂ B₁ B₂ : PowerSeries A}
    (hA : ∀ m ≤ M, PowerSeries.coeff m A₁ = PowerSeries.coeff m A₂)
    (hB : ∀ m ≤ M, PowerSeries.coeff m B₁ = PowerSeries.coeff m B₂) {m : ℕ} (hm : m ≤ M) :
    PowerSeries.coeff m (formalBch A₁ B₁) = PowerSeries.coeff m (formalBch A₂ B₂) := by
  rw [formalBch_def, formalBch_def, coeff_formalLogOneAdd, coeff_formalLogOneAdd]
  refine Finset.sum_congr rfl fun d _ ↦ ?_; congr 1; refine coeff_pow_congr (fun j hj ↦ ?_) d m hm
  rw [map_sub, map_sub, PowerSeries.coeff_mul, PowerSeries.coeff_mul]; congr 1
  refine Finset.sum_congr rfl fun x hx ↦ ?_; have := Finset.mem_antidiagonal.mp hx
  rw [coeff_formalExp, coeff_formalExp, coeff_formalExp, coeff_formalExp]; congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by rw [coeff_pow_congr hA i x.1 (by omega)]
  · exact Finset.sum_congr rfl fun i _ ↦ by rw [coeff_pow_congr hB i x.2 (by omega)]

private lemma coeff_formalBchSlerpScalar_congr {M : ℕ} (lam : ℝ) {F₁ F₂ G₁ G₂ : PowerSeries ℍ}
    (hF : ∀ m ≤ M, PowerSeries.coeff m F₁ = PowerSeries.coeff m F₂)
    (hG : ∀ m ≤ M, PowerSeries.coeff m G₁ = PowerSeries.coeff m G₂) {r : ℕ} (hr : r ≤ M) :
    PowerSeries.coeff r (formalBchSlerpScalar lam F₁ G₁) =
      PowerSeries.coeff r (formalBchSlerpScalar lam F₂ G₂) := by
  rw [formalBchSlerpScalar_def, formalBchSlerpScalar_def]
  exact coeff_formalBch_congr hF (fun m hm ↦ by
    rw [PowerSeries.coeff_smul, PowerSeries.coeff_smul]; congr 1
    exact coeff_formalBch_congr
      (fun j hj ↦ by rw [map_neg (PowerSeries.coeff j), map_neg (PowerSeries.coeff j), hF j hj])
      hG hm) hr

private lemma contDiffAt_bch_comp {M : ℕ} {A B : ℝ → ℍ}
    (hA : ContDiffAt ℝ (M : ℕ∞ω) A 0) (hB : ContDiffAt ℝ (M : ℕ∞ω) B 0)
    (hA0 : A 0 = 0) (hB0 : B 0 = 0) : ContDiffAt ℝ (M : ℕ∞ω) (fun h ↦ bch (A h) (B h)) 0 := by
  have hmem1 : 1 + (NormedSpace.exp (A 0) * NormedSpace.exp (B 0) - 1) ∈
      Metric.eball (1 : ℍ) 1 := by
    rw [hA0, hB0]; simp [Metric.mem_eball_self zero_lt_one]
  exact (((NormedSpace.log_hasFPowerSeriesOnBall ℝ ℍ).analyticAt_of_mem
    hmem1).contDiffAt.comp 0 (contDiffAt_const.add (((contDiffAt_exp_comp hA).mul
    (contDiffAt_exp_comp hB)).sub contDiffAt_const))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun h ↦ by simp [bch_def])

private lemma coeff_taylorSeries_bch {M : ℕ} (hM : 1 ≤ M) {A B : ℝ → ℍ}
    (hA : ContDiffAt ℝ (M : ℕ∞ω) A 0) (hB : ContDiffAt ℝ (M : ℕ∞ω) B 0)
    (hA0 : A 0 = 0) (hB0 : B 0 = 0) {r : ℕ} (hr : r ≤ M) :
    PowerSeries.coeff r (taylorSeries (fun h ↦ bch (A h) (B h))) =
      PowerSeries.coeff r (formalBch (taylorSeries A) (taylorSeries B)) := by
  let +nondep : NormedAlgebra ℚ ℍ := .restrictScalars ℚ ℝ ℍ
  rw [show (fun h ↦ bch (A h) (B h)) =
      fun h ↦ NormedSpace.log (1 + (NormedSpace.exp (A h) * NormedSpace.exp (B h) - 1)) by
        funext h; simp [bch_def],
    coeff_taylorSeries_logOneAdd hM
      (((contDiffAt_exp_comp hA).mul (contDiffAt_exp_comp hB)).sub contDiffAt_const)
      (by simp [hA0, hB0]) hr, formalBch_def, coeff_formalLogOneAdd, coeff_formalLogOneAdd]
  refine Finset.sum_congr rfl fun d _ ↦ ?_; congr 1; refine coeff_pow_congr (fun j hj ↦ ?_) d r hr
  rw [coeff_taylorSeries_sub_one ((contDiffAt_exp_comp hA).mul (contDiffAt_exp_comp hB)) hj,
    map_sub (PowerSeries.coeff j), map_sub (PowerSeries.coeff j),
    coeff_taylorSeries_mul (contDiffAt_exp_comp hA) (contDiffAt_exp_comp hB) hj,
    PowerSeries.coeff_mul, PowerSeries.coeff_mul]; congr 1
  refine Finset.sum_congr rfl fun x hx ↦ ?_; have := Finset.mem_antidiagonal.mp hx
  rw [coeff_taylorSeries_exp hM hA hA0 (by omega), coeff_taylorSeries_exp hM hB hB0 (by omega)]

private lemma coeff_taylorSeries_bchSlerp {M : ℕ} (hM : 1 ≤ M) (lam : ℝ) {F G : ℝ → ℍ}
    (hF : ContDiffAt ℝ (M : ℕ∞ω) F 0) (hG : ContDiffAt ℝ (M : ℕ∞ω) G 0)
    (hF0 : F 0 = 0) (hG0 : G 0 = 0) {r : ℕ} (hr : r ≤ M) :
    PowerSeries.coeff r (taylorSeries (fun h ↦ bchSlerp lam (F h) (G h))) =
      PowerSeries.coeff r (formalBchSlerpScalar lam (taylorSeries F) (taylorSeries G)) := by
  rw [show (fun h ↦ bchSlerp lam (F h) (G h)) = fun h ↦ bch (F h) (lam • bch (-F h) (G h)) by
      funext h; simp [bchSlerp_def],
    coeff_taylorSeries_bch hM hF
      ((contDiffAt_bch_comp hF.neg hG (by simp [hF0]) hG0).const_smul lam)
      hF0 (by simp [hF0, hG0]) hr, formalBchSlerpScalar_def]
  refine coeff_formalBch_congr (fun _ _ ↦ rfl) (fun m hm ↦ ?_) hr
  rw [coeff_taylorSeries_smul, PowerSeries.coeff_smul, PowerSeries.coeff_smul,
    coeff_taylorSeries_bch hM hF.neg hG (by simp [hF0]) hG0 hm]
  congr 1; exact coeff_formalBch_congr (fun i _ ↦ coeff_taylorSeries_neg F i) (fun _ _ ↦ rfl) hm

private lemma contDiffAt_nat_of_infty {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (m : ℕ) : ContDiffAt ℝ (m : ℕ∞ω) f x :=
  hf.of_le (WithTop.coe_le_coe.mpr le_top)

private lemma eq_of_deriv_eq_zero_on_Ioo {a b : ℝ} {g : ℝ → ℍ}
    (hg : DifferentiableOn ℝ g (Set.Ioo a b)) (hd : ∀ ξ ∈ Set.Ioo a b, deriv g ξ = 0)
    {x y : ℝ} (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b) : g y = g x := by
  have hsub : Set.uIcc x y ⊆ Set.Ioo a b := (convex_Ioo a b).ordConnected.uIcc_subset hx hy
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ by
    have hdt := (hg.differentiableAt (isOpen_Ioo.mem_nhds (hsub ht))).hasDerivAt
    rwa [hd t (hsub ht)] at hdt) intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc; exact sub_eq_zero.mp hftc.symm

private lemma evalQPoly_eq_sum_basis (ξ : ℝ) (q : QPoly) :
    evalQPoly ξ q = q.re.eval ξ • (1 : ℍ) + q.imI.eval ξ • (⟨0, 1, 0, 0⟩ : ℍ) +
      q.imJ.eval ξ • (⟨0, 0, 1, 0⟩ : ℍ) + q.imK.eval ξ • (⟨0, 0, 0, 1⟩ : ℍ) := by
  ext <;> simp [evalQPoly_re, evalQPoly_imI, evalQPoly_imJ, evalQPoly_imK]

private lemma continuous_evalQPoly (q : QPoly) : Continuous (fun ξ : ℝ ↦ evalQPoly ξ q) := by
  simp_rw [evalQPoly_eq_sum_basis _ q]
  exact (((((q.re.contDiff_aeval (𝕜 := ℝ) ∞).continuous.smul continuous_const).add
    ((q.imI.contDiff_aeval (𝕜 := ℝ) ∞).continuous.smul continuous_const)).add
    ((q.imJ.contDiff_aeval (𝕜 := ℝ) ∞).continuous.smul continuous_const)).add
    ((q.imK.contDiff_aeval (𝕜 := ℝ) ∞).continuous.smul continuous_const))

private noncomputable def polyAntideriv (p : Polynomial ℝ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (p.natDegree + 1),
    Polynomial.C (p.coeff i / ((i + 1 : ℕ) : ℝ)) * Polynomial.X ^ (i + 1)

private lemma natDegree_polyAntideriv_le (p : Polynomial ℝ) :
    (polyAntideriv p).natDegree ≤ p.natDegree + 1 := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
  have hle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

private lemma hasDerivAt_polyAntideriv_eval (p : Polynomial ℝ) (ξ : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (polyAntideriv p).eval u) (p.eval ξ) ξ := by
  rw [show (fun u : ℝ ↦ (polyAntideriv p).eval u) = fun u : ℝ ↦
      ∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i / ((i + 1 : ℕ) : ℝ)) * u ^ (i + 1) by
        funext u; dsimp only [polyAntideriv]
        rw [← Polynomial.coe_evalRingHom, map_sum]; simp, Polynomial.eval_eq_sum_range]
  convert HasDerivAt.fun_sum fun i _ ↦
    ((hasDerivAt_pow (i + 1) ξ).const_mul (p.coeff i / ((i + 1 : ℕ) : ℝ))) using 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Nat.add_sub_cancel]; field_simp [(by positivity : ((i + 1 : ℕ) : ℝ) ≠ 0)]

private lemma exists_qPoly_of_iteratedDeriv_eq_zero :
    ∀ (d : ℕ) {a b ξ₀ : ℝ} {g : ℝ → ℍ},
      ξ₀ ∈ Set.Ioo a b → ContDiffOn ℝ ((d + 1 : ℕ) : ℕ∞ω) g (Set.Ioo a b) →
      (∀ ξ ∈ Set.Ioo a b, iteratedDeriv (d + 1) g ξ = 0) →
      ∃ q : QPoly, qPolyDegLe q d ∧ ∀ ξ ∈ Set.Ioo a b, g ξ = evalQPoly ξ q
  | 0, a, b, ξ₀, g, hξ₀, hg, hd => by
    refine ⟨constQPoly (g ξ₀), qPolyDegLe_constQPoly (g ξ₀), fun ξ hξ ↦ ?_⟩
    rw [evalQPoly_constQPoly]
    exact eq_of_deriv_eq_zero_on_Ioo (hg.differentiableOn (by simp))
      (fun u hu ↦ by simpa [iteratedDeriv_one] using hd u hu) hξ₀ hξ
  | d + 1, a, b, ξ₀, g, hξ₀, hg, hd => by
    obtain ⟨q', hq'_deg, hq'_eq⟩ := exists_qPoly_of_iteratedDeriv_eq_zero d hξ₀
      (fun ξ hξ ↦ ((hg.contDiffAt (isOpen_Ioo.mem_nhds hξ)).derivWithin
        (m := ((d + 1 : ℕ) : ℕ∞ω)) (by exact_mod_cast le_rfl)).contDiffWithinAt)
      (fun ξ hξ ↦ by rw [← iteratedDeriv_succ']; exact hd ξ hξ)
    let A : QPoly :=
      ⟨polyAntideriv q'.re, polyAntideriv q'.imI, polyAntideriv q'.imJ, polyAntideriv q'.imK⟩
    have hA_der : ∀ ξ : ℝ, HasDerivAt (fun u : ℝ ↦ evalQPoly u A) (evalQPoly ξ q') ξ := fun ξ ↦ by
      simp_rw [evalQPoly_eq_sum_basis _ A, evalQPoly_eq_sum_basis ξ q']
      exact ((((hasDerivAt_polyAntideriv_eval q'.re ξ).smul_const (1 : ℍ)).add
        ((hasDerivAt_polyAntideriv_eval q'.imI ξ).smul_const ⟨0, 1, 0, 0⟩)).add
        ((hasDerivAt_polyAntideriv_eval q'.imJ ξ).smul_const ⟨0, 0, 1, 0⟩)).add
        ((hasDerivAt_polyAntideriv_eval q'.imK ξ).smul_const ⟨0, 0, 0, 1⟩)
    rcases hq'_deg with ⟨h1, h2, h3, h4⟩
    refine ⟨A + constQPoly (g ξ₀ - evalQPoly ξ₀ A), qPolyDegLe_add
      ⟨?_, ?_, ?_, ?_⟩ (qPolyDegLe_mono (qPolyDegLe_constQPoly _) (Nat.zero_le _)),
      fun ξ hξ ↦ ?_⟩
    all_goals try exact (natDegree_polyAntideriv_le _).trans (by omega)
    have hconst := eq_of_deriv_eq_zero_on_Ioo ((hg.differentiableOn (by simp)).sub
        (fun u _ ↦ (hA_der u).differentiableAt.differentiableWithinAt)) (fun u hu ↦ by
        have hd1 := ((hg.differentiableOn (by simp)).differentiableAt
          (isOpen_Ioo.mem_nhds hu)).hasDerivAt
        change deriv (g - fun t ↦ evalQPoly t A) u = 0
        rw [(hd1.sub (hA_der u)).deriv, hq'_eq u hu, sub_self]) hξ₀ hξ
    rw [map_add, evalQPoly_constQPoly]
    exact eq_add_of_sub_eq' (by simpa [sub_eq_add_neg] using hconst)

private lemma iteratedDeriv_pow_smul_eq_zero_of_lt (c : ℍ) :
    ∀ (n i : ℕ), i < n → ∀ ξ : ℝ, iteratedDeriv n (fun u : ℝ ↦ u ^ i • c) ξ = 0
  | 0, _, hi, _ => (Nat.not_lt_zero _ hi).elim
  | n + 1, 0, _, _ => by simp [iteratedDeriv_const]
  | n + 1, i + 1, hi, ξ => by
    have hd : deriv (fun u : ℝ ↦ u ^ (i + 1) • c) =
        fun u : ℝ ↦ ((i + 1 : ℕ) : ℝ) • (u ^ i • c) := by
      funext u; exact (((hasDerivAt_pow (i + 1) u).smul_const c).deriv).trans (by simp [mul_smul])
    rw [iteratedDeriv_succ', hd, iteratedDeriv_fun_const_smul_field,
      iteratedDeriv_pow_smul_eq_zero_of_lt c n i (Nat.succ_lt_succ_iff.mp hi) ξ, smul_zero]

private lemma iteratedDeriv_evalQPoly_eq_zero {q : QPoly} {d : ℕ}
    (hq : qPolyDegLe q d) (ξ : ℝ) : iteratedDeriv (d + 1) (fun u : ℝ ↦ evalQPoly u q) ξ = 0 := by
  have hpoly_zero : ∀ (p : Polynomial ℝ) (v : ℍ), p.natDegree ≤ d →
      iteratedDeriv (d + 1) (fun u : ℝ ↦ p.eval u • v) ξ = 0 := fun p v hp ↦ by
    rw [show (fun u : ℝ ↦ p.eval u • v) =
        fun u : ℝ ↦ ∑ i ∈ Finset.range (d + 1), u ^ i • (p.coeff i • v) by
      funext u; rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp) u, Finset.sum_smul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm, mul_smul],
      iteratedDeriv_fun_sum (I := Finset.range (d + 1)) (f := fun i u ↦ u ^ i • (p.coeff i • v))
        fun i _ ↦ contDiffAt_nat_of_infty ((contDiff_id.pow i).smul_const _).contDiffAt (d + 1)]
    exact Finset.sum_eq_zero fun i hi ↦
      iteratedDeriv_pow_smul_eq_zero_of_lt _ (d + 1) i (Finset.mem_range.mp hi) ξ
  rcases hq with ⟨hre, hi, hj, hk⟩; simp_rw [evalQPoly_eq_sum_basis _ q]
  have hcd : ∀ (p : Polynomial ℝ) (v : ℍ), ContDiffAt ℝ ((d + 1 : ℕ) : ℕ∞ω)
      (fun u : ℝ ↦ p.eval u • v) ξ := fun p v ↦
    contDiffAt_nat_of_infty (((p.contDiff_aeval (𝕜 := ℝ) ∞).contDiffAt).smul_const v) (d + 1)
  rw [iteratedDeriv_fun_add (((hcd q.re 1).add (hcd q.imI _)).add (hcd q.imJ _)) (hcd q.imK _),
    iteratedDeriv_fun_add ((hcd q.re 1).add (hcd q.imI _)) (hcd q.imJ _),
    iteratedDeriv_fun_add (hcd q.re 1) (hcd q.imI _), hpoly_zero q.re 1 hre,
    hpoly_zero q.imI _ hi, hpoly_zero q.imJ _ hj, hpoly_zero q.imK _ hk]; simp

private lemma contDiffAt_iteratedDeriv_snd_nat :
    ∀ (m n : ℕ) {f : ℝ × ℝ × ℝ → ℍ} {s ξ : ℝ},
      ContDiffAt ℝ ((m + n : ℕ) : ℕ∞ω) f (s, ξ, 0) →
      ContDiffAt ℝ (n : ℕ∞ω) (fun u : ℝ ↦ iteratedDeriv m (fun h : ℝ ↦ f (s, u, h)) 0) ξ
  | 0, n, f, s, ξ, hf => by
    rw [show (fun u : ℝ ↦ iteratedDeriv 0 (fun h : ℝ ↦ f (s, u, h)) 0) = fun u : ℝ ↦ f (s, u, 0) by
      funext u; simp]
    exact (hf.of_le (by exact_mod_cast (by omega : n ≤ 0 + n))).comp ξ
      (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)).contDiffAt
  | m + 1, n, f, s, ξ, hf => by
    let df : ℝ × ℝ × ℝ → ℍ := fun p ↦ fderiv ℝ f p (0, 0, 1)
    obtain ⟨U, hU_nhds, hUf⟩ := (hf.of_le (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr
      (by omega : (m + n) + 1 ≤ (m + 1) + n)))).contDiffOn
      (n := (((m + n) + 1 : ℕ) : ℕ∞ω)) le_rfl (by intro h; cases h)
    obtain ⟨V, hVU, hV_open, hmem⟩ := mem_nhds_iff.mp hU_nhds
    have hdf_cd : ContDiffAt ℝ ((m + n : ℕ) : ℕ∞ω) df (s, ξ, 0) :=
      (((hUf.mono hVU).fderiv_of_isOpen hV_open (by exact_mod_cast (le_rfl : (m + n) + 1 ≤
        (m + n) + 1))).clm_apply contDiffOn_const).contDiffAt (hV_open.mem_nhds hmem)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU_nhds
    have hev : (fun u : ℝ ↦ iteratedDeriv (m + 1) (fun h : ℝ ↦ f (s, u, h)) 0) =ᶠ[𝓝 ξ]
        fun u : ℝ ↦ iteratedDeriv m (fun h : ℝ ↦ df (s, u, h)) 0 := by
      filter_upwards [Metric.ball_mem_nhds ξ hr] with u hu
      rw [iteratedDeriv_succ']; refine Filter.EventuallyEq.iteratedDeriv_eq (n := m) ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with h hh
      have hmem_b : (s, u, h) ∈ Metric.ball (s, ξ, (0 : ℝ)) r := by
        simp only [Metric.mem_ball, Prod.dist_eq, dist_self] at hu hh ⊢
        exact max_lt hr (max_lt hu hh)
      have hdiff := ((hUf.mono hball).contDiffAt (Metric.isOpen_ball.mem_nhds hmem_b))
        |>.differentiableAt (by intro h; cases h)
      simpa [df, Function.comp_def] using (hdiff.hasFDerivAt.comp_hasDerivAt h
        (HasFDerivAt.hasDerivAt
          ((hasDerivAt_const h s).prodMk ((hasDerivAt_const h u).prodMk (hasDerivAt_id h))))).deriv
    exact (contDiffAt_iteratedDeriv_snd_nat m n hdf_cd).congr_of_eventuallyEq hev

private lemma contDiffAt_slice_h {n : ℕ∞ω} {f : ℝ × ℝ × ℝ → ℍ} {s ξ h₀ : ℝ}
    (hf : ContDiffAt ℝ n f (s, ξ, h₀)) : ContDiffAt ℝ n (fun t : ℝ ↦ f (s, ξ, t)) h₀ :=
  hf.comp h₀ (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffAt

private lemma mem_ball3 {s ξ h s₀ ξ₀ h₀ r : ℝ}
    (hs : dist s s₀ < r) (hξ : dist ξ ξ₀ < r) (hh : dist h h₀ < r) :
    (s, ξ, h) ∈ Metric.ball (s₀, ξ₀, h₀) r := by
  simp only [Metric.mem_ball, Prod.dist_eq]; exact max_lt hs (max_lt hξ hh)

private lemma mem_ball_prod_of_mem_ball_zero {s q₁ s₀ ξ₀ h δb : ℝ}
    (hb0 : (s, q₁, (0 : ℝ)) ∈ Metric.ball (s₀, ξ₀, 0) δb)
    (hh : (s, q₁, h) ∈ Metric.ball (s, q₁, 0) δb) :
    (s, q₁, h) ∈ Metric.ball (s₀, ξ₀, 0) δb := by
  simp only [Metric.mem_ball, Prod.dist_eq, dist_self] at hb0 hh ⊢
  exact max_lt (max_lt_iff.mp hb0).1 (max_lt (max_lt_iff.mp (max_lt_iff.mp hb0).2).1
    (max_lt_iff.mp (max_lt_iff.mp hh).2).2)

private lemma contDiff_nodalVal (m : ℕ) : ContDiff ℝ ∞ (nodalVal m) := by
  rw [show nodalVal m = fun ξ : ℝ ↦ (nodalPoly m).eval ξ by funext ξ; simp]
  exact (nodalPoly m).contDiff_aeval (𝕜 := ℝ) ∞

private lemma exists_nodalVal_ne_zero_near (k : ℕ) (ξ₀ : ℝ) :
    ∃ δr > 0, ∀ ξ ∈ Set.Ioo (ξ₀ - δr) (ξ₀ + δr), ξ ≠ ξ₀ → nodalVal k ξ ≠ 0 := by
  let S := (Finset.range (k + 1)).filter fun m : ℕ ↦ (m : ℝ) ≠ ξ₀
  by_cases hS : S.Nonempty
  · refine ⟨S.inf' hS fun m ↦ |(m : ℝ) - ξ₀|, (Finset.lt_inf'_iff hS).mpr fun m hm ↦
      abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hm).2), fun ξ hξ hne hnod ↦ ?_⟩
    rw [nodalVal_def, Finset.prod_eq_zero_iff] at hnod
    obtain ⟨m, hm_rng, hm_eq⟩ := hnod; have hm_eq' : ξ = (m : ℝ) := sub_eq_zero.mp hm_eq
    have hle := Finset.inf'_le (f := fun j : ℕ ↦ |(j : ℝ) - ξ₀|) (s := S)
      (Finset.mem_filter.mpr ⟨hm_rng, show (m : ℝ) ≠ ξ₀ by rw [← hm_eq']; exact hne⟩)
    rcases hξ with ⟨h1, h2⟩; rw [hm_eq'] at h1 h2
    have habs : |(m : ℝ) - ξ₀| < S.inf' hS fun j ↦ |(j : ℝ) - ξ₀| :=
      abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩; linarith
  · refine ⟨1, zero_lt_one, fun ξ _ hne hnod ↦ ?_⟩
    rw [nodalVal_def, Finset.prod_eq_zero_iff] at hnod; obtain ⟨m, hm_rng, hm_eq⟩ := hnod
    exact hS ⟨m, Finset.mem_filter.mpr ⟨hm_rng, by rw [← sub_eq_zero.mp hm_eq]; exact hne⟩⟩

private lemma exists_tube_of_forall_isLocalDividedError {k : ℕ} (hk : 1 ≤ k)
    {E C : ℝ × ℝ × ℝ → ℍ} {s₀ ξ₀ : ℝ}
    (h_prev : ∀ ξ ∈ Set.Icc (ξ₀ - 1) ξ₀, IsLocalDividedError (k - 1) E C s₀ ξ) (M : ℕ) :
    ∃ δ > 0,
      (∀ p ∈ Metric.ball s₀ δ ×ˢ Set.Ioo (ξ₀ - 1 - δ) (ξ₀ + δ) ×ˢ Metric.ball (0 : ℝ) δ,
        ContDiffAt ℝ ((M + M + 2 : ℕ) : ℕ∞ω) C p ∧
          E p = (p.2.2 ^ k * nodalVal (k - 1) p.2.1) • C p) ∧
      (∀ m ≤ M, ∀ q ∈ Metric.ball s₀ δ ×ˢ Set.Ioo (ξ₀ - 1 - δ) (ξ₀ + δ),
        iteratedDeriv (m + 1) (fun ξ ↦ iteratedDeriv m (fun h ↦ C (q.1, ξ, h)) 0) q.2 = 0) := by
  have hpt : ∀ ξ ∈ Set.Icc (ξ₀ - 1) ξ₀, ∃ r > 0,
      (∀ p ∈ Metric.ball s₀ r ×ˢ Metric.ball ξ r ×ˢ Metric.ball (0 : ℝ) r,
        ContDiffAt ℝ ((M + M + 2 : ℕ) : ℕ∞ω) C p ∧
          E p = (p.2.2 ^ k * nodalVal (k - 1) p.2.1) • C p) ∧
      (∀ m ≤ M, ∀ q ∈ Metric.ball s₀ r ×ˢ Metric.ball ξ r,
        iteratedDeriv (m + 1) (fun u ↦ iteratedDeriv m (fun h ↦ C (q.1, u, h)) 0) q.2 = 0) := by
    intro ξ hξ; obtain ⟨hC_cd, hE_eq, hC_der⟩ := h_prev ξ hξ
    have hC_ev : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (s₀, ξ, 0),
        ContDiffAt ℝ ((M + M + 2 : ℕ) : ℕ∞ω) C p :=
      (contDiffAt_nat_of_infty hC_cd (M + M + 2)).eventually (by intro h; cases h)
    have hD_ev : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (s₀, ξ, 0), ∀ m ∈ Finset.range (M + 1),
        iteratedDeriv (m + 1) (fun u ↦ iteratedDeriv m (fun h ↦ C (p.1, u, h)) 0) p.2.1 = 0 :=
      (by fun_prop : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ (p.1, p.2.1))
        (s₀, ξ, (0 : ℝ))).tendsto.eventually
        ((Filter.eventually_all_finset (Finset.range (M + 1))).mpr fun m _ ↦ hC_der m)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem hC_ev (Filter.inter_mem hE_eq hD_ev) :
        {p : ℝ × ℝ × ℝ | ContDiffAt ℝ ((M + M + 2 : ℕ) : ℕ∞ω) C p ∧
          E p = (p.2.2 ^ (k - 1 + 1) * nodalVal (k - 1) p.2.1) • C p ∧
          ∀ m ∈ Finset.range (M + 1),
            iteratedDeriv (m + 1) (fun u ↦ iteratedDeriv m (fun h ↦ C (p.1, u, h)) 0) p.2.1 = 0} ∈
          𝓝 (s₀, ξ, 0))
    refine ⟨r, hr, fun p hp ↦ ?_, fun m hm q hq ↦ ?_⟩
    · have hb := hball (mem_ball3 (Metric.mem_ball.mp hp.1) (Metric.mem_ball.mp hp.2.1)
        (Metric.mem_ball.mp hp.2.2))
      exact ⟨hb.1, by simpa [Nat.sub_add_cancel hk] using hb.2.1⟩
    · exact (hball (mem_ball3 (Metric.mem_ball.mp hq.1) (Metric.mem_ball.mp hq.2)
        (Metric.mem_ball.mp (Metric.mem_ball_self hr : (0 : ℝ) ∈ Metric.ball (0 : ℝ) r)))).2.2
        m (Finset.mem_range.mpr (by omega))
  choose r hr_pos hr_prop using hpt
  obtain ⟨t, ht_cov⟩ := isCompact_Icc.elim_finite_subcover
    (fun p : Set.Icc (ξ₀ - 1) ξ₀ ↦ Metric.ball (p : ℝ) (r p.1 p.2 / 2))
    (fun _ ↦ Metric.isOpen_ball) (fun ξ hξ ↦
      Set.mem_iUnion.mpr ⟨⟨ξ, hξ⟩, Metric.mem_ball_self (half_pos (hr_pos ξ hξ))⟩)
  have ht_ne : t.Nonempty := by
    obtain ⟨p, hp, _⟩ := Set.mem_iUnion₂.mp (ht_cov ⟨by linarith, le_rfl⟩); exact ⟨p, hp⟩
  let δ := min 1 (t.inf' ht_ne fun p ↦ r p.1 p.2 / 2)
  have hδ : 0 < δ := lt_min zero_lt_one ((Finset.lt_inf'_iff ht_ne).mpr fun p _ ↦
    half_pos (hr_pos p.1 p.2))
  have hcover_pt : ∀ ξ ∈ Set.Ioo (ξ₀ - 1 - δ) (ξ₀ + δ),
      ∃ p ∈ t, ξ ∈ Metric.ball (p : ℝ) (r p.1 p.2) := by
    intro ξ hξ; let ξ' := max (ξ₀ - 1) (min ξ₀ ξ)
    obtain ⟨p, hp, hball_p⟩ := Set.mem_iUnion₂.mp (ht_cov (show ξ' ∈ Set.Icc (ξ₀ - 1) ξ₀ from
      ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩))
    have hle1 : ξ₀ - 1 ≤ ξ₀ := by linarith
    have hdist1 : dist ξ ξ' < δ := by
      rw [Real.dist_eq, abs_lt]
      rcases le_total ξ (ξ₀ - 1) with h1 | h1 <;> rcases le_total ξ ξ₀ with h2 | h2 <;>
        simp only [ξ', min_eq_left, min_eq_right, max_eq_left, max_eq_right, *] <;>
        constructor <;> linarith [hξ.1, hξ.2, hδ]
    have hδ_le : δ ≤ r p.1 p.2 / 2 := (min_le_right _ _).trans (Finset.inf'_le _ hp)
    rw [Metric.mem_ball] at hball_p
    exact ⟨p, hp, Metric.mem_ball.mpr (by linarith [dist_triangle ξ ξ' p.1])⟩
  have hδ_r : ∀ p ∈ t, δ ≤ r p.1 p.2 := fun p hp ↦
    (min_le_right _ _).trans ((Finset.inf'_le _ hp).trans (half_le_self (hr_pos p.1 p.2).le))
  refine ⟨δ, hδ, fun x hx ↦ ?_, fun m hm q hq ↦ ?_⟩
  · obtain ⟨p, hp, hξ_ball⟩ := hcover_pt x.2.1 hx.2.1
    exact (hr_prop p.1 p.2).1 x ⟨Metric.ball_subset_ball (hδ_r p hp) hx.1, hξ_ball,
      Metric.ball_subset_ball (hδ_r p hp) hx.2.2⟩
  · obtain ⟨p, hp, hξ_ball⟩ := hcover_pt q.2 hq.2
    exact (hr_prop p.1 p.2).2 m hm q ⟨Metric.ball_subset_ball (hδ_r p hp) hq.1, hξ_ball⟩

private lemma exists_contDiffAt_pow_h_smul_of_isBigO {k : ℕ} (hk : 3 ≤ k)
    {R_rem : ℝ × ℝ × ℝ → ℍ} {s₀ ξ₀ C_b : ℝ} (hR_cd : ContDiffAt ℝ ∞ R_rem (s₀, ξ₀, 0))
    (hR_le : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (s₀, ξ₀, 0), ‖R_rem p‖ ≤ C_b * |p.2.2| ^ (3 * k)) :
    ∃ Q : ℝ × ℝ × ℝ → ℍ, ContDiffAt ℝ ∞ Q (s₀, ξ₀, 0) ∧
      ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (s₀, ξ₀, 0), R_rem p = (p.2.2 ^ (k + 1)) • Q p := by
  have hQ_ex : ∀ j ≤ k + 1, ∃ Q : ℝ × ℝ × ℝ → ℍ, ContDiffAt ℝ ∞ Q (s₀, ξ₀, 0) ∧
      (∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (s₀, ξ₀, 0), R_rem p = (p.2.2 ^ j) • Q p) ∧
      (∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (s₀, ξ₀, 0), ‖Q p‖ ≤ C_b * |p.2.2| ^ (3 * k - j)) := by
    intro j hj; induction j with
    | zero => exact ⟨R_rem, hR_cd, Filter.Eventually.of_forall fun p ↦ by simp, hR_le⟩
    | succ j ih =>
      obtain ⟨Q_j, hQj_cd, hQj_fac, hQj_le⟩ := ih (by omega)
      obtain ⟨Q_next, hQnext_cd, hQnext_fac⟩ := exists_contDiffAt_h_smul hQj_cd (by
        filter_upwards [(by fun_prop : ContinuousAt (fun q : ℝ × ℝ ↦ (q.1, q.2, (0 : ℝ)))
          (s₀, ξ₀)).preimage_mem_nhds hQj_le] with q hq
        simpa [zero_pow (by omega : 3 * k - j ≠ 0), norm_le_zero_iff] using hq)
      refine ⟨Q_next, hQnext_cd,
        by filter_upwards [hQj_fac, hQnext_fac] with p hp1 hp2; rw [hp1, hp2, pow_succ, mul_smul],
        ?_⟩
      obtain ⟨U₁, hU₁_nhds, hQn_on⟩ :=
        (contDiffAt_nat_of_infty hQnext_cd 0).contDiffOn le_rfl (by simp)
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
        (Filter.inter_mem hU₁_nhds (Filter.inter_mem hQj_le hQnext_fac))
      filter_upwards [Metric.ball_mem_nhds (s₀, ξ₀, (0 : ℝ)) hr] with p hp
      have hdiv : ∀ h ≠ 0, (p.1, p.2.1, h) ∈ Metric.ball (s₀, ξ₀, (0 : ℝ)) r →
          ‖Q_next (p.1, p.2.1, h)‖ ≤ C_b * |h| ^ (3 * k - (j + 1)) := fun h hhne hmem ↦ by
        obtain ⟨_, h1, h2⟩ := hball hmem; dsimp only [Set.mem_ofPred_eq] at h1 h2
        rw [h2, norm_smul, Real.norm_eq_abs, show 3 * k - j = (3 * k - (j + 1)) + 1 by omega,
          pow_succ', mul_left_comm] at h1; exact le_of_mul_le_mul_left h1 (abs_pos.mpr hhne)
      rcases eq_or_ne p.2.2 0 with hh0 | hhne
      · rw [Metric.mem_ball, Prod.dist_eq] at hp
        have hnhds_b : Metric.ball (s₀, ξ₀, (0 : ℝ)) r ∈ 𝓝 (p.1, p.2.1, (0 : ℝ)) :=
          Metric.isOpen_ball.mem_nhds (mem_ball3 (max_lt_iff.mp hp).1
            (max_lt_iff.mp (max_lt_iff.mp hp).2).1 (by simp [hr] : dist (0 : ℝ) (0 : ℝ) < r))
        have hlim := le_of_tendsto_of_tendsto (f := fun t : ℝ ↦ ‖Q_next (p.1, p.2.1, t)‖)
          (g := fun t : ℝ ↦ C_b * |t| ^ (3 * k - (j + 1)))
          (ContinuousAt.continuousWithinAt (contDiffAt_slice_h ((hQn_on.mono fun x hx ↦
            (hball hx).1).contDiffAt hnhds_b)).continuousAt.norm)
          (((continuous_const.mul (continuous_abs.pow _)).tendsto 0).mono_left nhdsWithin_le_nhds)
          (by change ∀ᶠ t in 𝓝[≠] (0 : ℝ), _; rw [eventually_nhdsWithin_iff]
              filter_upwards [ContinuousAt.preimage_mem_nhds
                (by fun_prop : ContinuousAt (fun t : ℝ ↦ (p.1, p.2.1, t)) 0) hnhds_b] with t ht
                htne; exact hdiv t htne ht)
        rw [show p = (p.1, p.2.1, 0) by ext <;> simp [hh0]]; simpa [hh0] using hlim
      · exact hdiv p.2.2 hhne hp
  obtain ⟨Q, hQ_cd, hQ_fac, _⟩ := hQ_ex (k + 1) le_rfl; exact ⟨Q, hQ_cd, hQ_fac⟩

private lemma exists_contDiffAt_nodalVal_smul {k : ℕ} {Q_rem : ℝ × ℝ × ℝ → ℍ} {s₀ ξ₀ : ℝ}
    (hQ_cd : ContDiffAt ℝ ∞ Q_rem (s₀, ξ₀, 0))
    (hvan : ∀ m ≤ k, ξ₀ = (m : ℝ) →
      ∀ᶠ q : ℝ × ℝ in 𝓝 (s₀, (0 : ℝ)), Q_rem (q.1, (m : ℝ), q.2) = 0) :
    ∃ C_rem : ℝ × ℝ × ℝ → ℍ, ContDiffAt ℝ ∞ C_rem (s₀, ξ₀, 0) ∧
      ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (s₀, ξ₀, 0), Q_rem p = (nodalVal k p.2.1) • C_rem p := by
  by_cases hnod0 : nodalVal k ξ₀ = 0
  · rw [nodalVal_def, Finset.prod_eq_zero_iff] at hnod0; obtain ⟨m, hm_rng, hm_eq⟩ := hnod0
    have hξ₀_eq : ξ₀ = (m : ℝ) := sub_eq_zero.mp hm_eq
    let perm : (ℝ × ℝ) × ℝ → ℝ × ℝ × ℝ := fun w ↦ (w.1.1, w.2, w.1.2)
    let permInv : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ := fun p ↦ ((p.1, p.2.2), p.2.1)
    have hperm_cd : ContDiff ℝ ∞ perm := by fun_prop
    have hpermInv_cd : ContDiff ℝ ∞ permInv := by fun_prop
    have heq_perm : perm ((s₀, (0 : ℝ)), (m : ℝ)) = (s₀, ξ₀, 0) := by simp [perm, hξ₀_eq]
    obtain ⟨Q', hQ'_cd, hQ'_fac⟩ := exists_contDiffAt_sub_smul_of_vanish
      (P := ℝ × ℝ) (a := fun _ ↦ (m : ℝ))
      ((by rw [heq_perm]; exact hQ_cd : ContDiffAt ℝ ∞ Q_rem (perm ((s₀, (0 : ℝ)), (m : ℝ)))).comp
        ((s₀, (0 : ℝ)), (m : ℝ)) hperm_cd.contDiffAt) contDiffAt_const
      (hvan m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_rng)) hξ₀_eq)
    let restPoly : Polynomial ℝ :=
      ∏ j ∈ (Finset.range (k + 1)).erase m, (Polynomial.X - Polynomial.C (j : ℝ))
    let rest : ℝ → ℝ := fun ξ ↦ restPoly.eval ξ
    have hrest_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ rest p.2.1) :=
      (restPoly.contDiff_aeval (𝕜 := ℝ) ∞).comp (contDiff_fst.comp contDiff_snd)
    have hrest_ne : rest ξ₀ ≠ 0 := by
      rw [hξ₀_eq]; simp only [rest, restPoly, Polynomial.eval_prod, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
      exact Finset.prod_ne_zero_iff.mpr fun j hj ↦
        sub_ne_zero.mpr (Nat.cast_injective.ne (Finset.mem_erase.mp hj).1.symm)
    have heq_permInv : permInv (s₀, ξ₀, 0) = ((s₀, (0 : ℝ)), (m : ℝ)) := by simp [permInv, hξ₀_eq]
    refine ⟨fun p ↦ (rest p.2.1)⁻¹ • Q' (permInv p),
      (hrest_cd.contDiffAt.inv (by simpa using hrest_ne)).smul
        ((by rw [heq_permInv]; exact hQ'_cd :
          ContDiffAt ℝ ∞ Q' (permInv (s₀, ξ₀, 0))).comp (s₀, ξ₀, 0) hpermInv_cd.contDiffAt), ?_⟩
    filter_upwards [hpermInv_cd.continuous.continuousAt.preimage_mem_nhds (by rwa [heq_permInv]),
      hrest_cd.continuous.continuousAt.eventually_ne (by simpa using hrest_ne)] with p hp1 hp2
    rw [show nodalVal k p.2.1 = (p.2.1 - (m : ℝ)) * rest p.2.1 by
        rw [nodalVal_def, ← Finset.mul_prod_erase _ _ hm_rng]
        simp [rest, restPoly, Polynomial.eval_prod],
      mul_smul, ← mul_smul (rest p.2.1), mul_inv_cancel₀ hp2, one_smul]
    simpa [perm, permInv] using hp1
  · have hcd : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ nodalVal k p.2.1) :=
      (contDiff_nodalVal k).comp (by fun_prop : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ p.2.1))
    refine ⟨fun p ↦ (nodalVal k p.2.1)⁻¹ • Q_rem p,
      (hcd.contDiffAt.inv (by simpa using hnod0)).smul hQ_cd, ?_⟩
    filter_upwards [hcd.continuous.continuousAt.eventually_ne (by simpa using hnod0)] with p hp
    rw [smul_smul, mul_inv_cancel₀ (hp : nodalVal k p.2.1 ≠ 0), one_smul]

private lemma eq_at_of_eventuallyEq_nhdsNE {f g : ℝ → ℍ} {x₀ : ℝ}
    (hf : ContinuousAt f x₀) (hg : ContinuousAt g x₀) (heq : f =ᶠ[𝓝[≠] x₀] g) : f x₀ = g x₀ :=
  tendsto_nhds_unique hf.continuousWithinAt (hg.continuousWithinAt.congr' heq.symm)

private lemma exists_qSeries_of_tube {M : ℕ} {C_prev : ℝ × ℝ × ℝ → ℍ} {s₀ ξ₀ δ : ℝ} (hδ : 0 < δ)
    (htube : ∀ p ∈ Metric.ball s₀ δ ×ˢ Set.Ioo (ξ₀ - 1 - δ) (ξ₀ + δ) ×ˢ Metric.ball (0 : ℝ) δ,
      ContDiffAt ℝ ((M + M + 2 : ℕ) : ℕ∞ω) C_prev p)
    (htube_der : ∀ m ≤ M, ∀ q ∈ Metric.ball s₀ δ ×ˢ Set.Ioo (ξ₀ - 1 - δ) (ξ₀ + δ),
      iteratedDeriv (m + 1) (fun ξ ↦ iteratedDeriv m (fun h ↦ C_prev (q.1, ξ, h)) 0) q.2 = 0)
    {s : ℝ} (hs : s ∈ Metric.ball s₀ δ) :
    ∃ C_poly : QSeries, IsDegreeFiltered C_poly ∧
      ∀ m ≤ M, ∀ ξ ∈ Set.Ioo (ξ₀ - 1 - δ) (ξ₀ + δ),
        ((m.factorial : ℝ)⁻¹) • iteratedDeriv m (fun h ↦ C_prev (s, ξ, h)) 0 =
          evalQPoly ξ (PowerSeries.coeff m C_poly) := by
  have hpoly : ∀ m ≤ M, ∃ P : QPoly, qPolyDegLe P m ∧
      ∀ ξ ∈ Set.Ioo (ξ₀ - 1 - δ) (ξ₀ + δ),
        ((m.factorial : ℝ)⁻¹) • iteratedDeriv m (fun h ↦ C_prev (s, ξ, h)) 0 = evalQPoly ξ P := by
    intro m hm; obtain ⟨Q, hQ_deg, hQ_eq⟩ := exists_qPoly_of_iteratedDeriv_eq_zero m (ξ₀ := ξ₀)
      ⟨by linarith, by linarith⟩ (fun ξ hξ ↦ (contDiffAt_iteratedDeriv_snd_nat m (m + 1)
        ((htube (s, ξ, 0) ⟨hs, hξ, Metric.mem_ball_self hδ⟩).of_le
          (by exact_mod_cast (by omega : m + (m + 1) ≤ M + M + 2)))).contDiffWithinAt)
      (fun ξ hξ ↦ htube_der m hm (s, ξ) ⟨hs, hξ⟩)
    refine ⟨((m.factorial : ℚ)⁻¹) • Q, ?_, fun ξ hξ ↦ ?_⟩
    · have hC : ((m.factorial : ℚ)⁻¹) • Q = Polynomial.C ((m.factorial : ℝ)⁻¹) • Q := by
        apply QuaternionAlgebra.ext <;> (ext n; simp [Rat.smul_def, mul_comm])
      rw [hC]
      simpa using qPolyDegLe_smul (by simp : (Polynomial.C ((m.factorial : ℝ)⁻¹)).natDegree ≤ 0)
        hQ_deg
    · rw [show ((m.factorial : ℚ)⁻¹) • Q = Polynomial.C ((m.factorial : ℝ)⁻¹) • Q by
        apply QuaternionAlgebra.ext <;> (ext n; simp [Rat.smul_def, mul_comm]),
      evalQPoly_smul, Polynomial.eval_C, ← hQ_eq ξ hξ]
  refine ⟨PowerSeries.mk fun m ↦ if hm : m ≤ M then Classical.choose (hpoly m hm) else 0,
    fun m ↦ by rw [PowerSeries.coeff_mk]; split_ifs with hm
               · exact (Classical.choose_spec (hpoly m hm)).1
               · exact qPolyDegLe_zero m,
    fun m hm ξ hξ ↦ by
      rw [PowerSeries.coeff_mk]; split_ifs; exact (Classical.choose_spec (hpoly m hm)).2 ξ hξ⟩

private lemma coeff_taylorSeries_bchSlerpRem_eval {M : ℕ} (hM : 1 ≤ M) (k : ℕ)
    {F G : ℝ → ℍ} (hF : ContDiffAt ℝ (M : ℕ∞ω) F 0) (hG : ContDiffAt ℝ (M : ℕ∞ω) G 0)
    (hF0 : F 0 = 0) (hG0 : G 0 = 0) {X Y : QSeries} {ξ : ℝ}
    (hF_c : ∀ m ≤ M, PowerSeries.coeff m (taylorSeries F) = PowerSeries.coeff m (evalQSeries ξ X))
    (hG_c : ∀ m ≤ M, PowerSeries.coeff m (taylorSeries G) = PowerSeries.coeff m (evalQSeries ξ Y)) :
    ((M.factorial : ℝ)⁻¹) • iteratedDeriv M (fun h ↦ bchSlerpRem ((k : ℝ)⁻¹ * ξ) (F h) (G h)) 0 =
      evalQPoly ξ (PowerSeries.coeff M
        (formalBchSlerpRem (Polynomial.C ((k : ℝ)⁻¹) * Polynomial.X) X Y)) := by
  let lam_poly := Polynomial.C ((k : ℝ)⁻¹) * Polynomial.X
  have hbch_cd : ContDiffAt ℝ (M : ℕ∞ω) (fun h ↦ bchSlerp ((k : ℝ)⁻¹ * ξ) (F h) (G h)) 0 := by
    rw [show (fun h ↦ bchSlerp ((k : ℝ)⁻¹ * ξ) (F h) (G h)) =
      fun h ↦ bch (F h) (((k : ℝ)⁻¹ * ξ) • bch (-F h) (G h)) by funext h; simp [bchSlerp_def]]
    exact contDiffAt_bch_comp hF ((contDiffAt_bch_comp hF.neg hG
      (by simp [hF0]) hG0).const_smul _) hF0 (by simp [hF0, hG0])
  have hev := congrArg (PowerSeries.coeff M) (evalQSeries_formalBchSlerpRem ξ lam_poly X Y)
  rw [coeff_evalQSeries, show lam_poly.eval ξ = (k : ℝ)⁻¹ * ξ by simp [lam_poly]] at hev
  rw [show (fun h ↦ bchSlerpRem ((k : ℝ)⁻¹ * ξ) (F h) (G h)) =
      fun h ↦ bchSlerp ((k : ℝ)⁻¹ * ξ) (F h) (G h) -
        ((1 - (k : ℝ)⁻¹ * ξ) • F h + ((k : ℝ)⁻¹ * ξ) • G h) by funext h; simp [bchSlerpRem_def],
    iteratedDeriv_fun_sub hbch_cd ((hF.const_smul _).add (hG.const_smul _)),
    smul_sub, ← coeff_taylorSeries, coeff_taylorSeries_bchSlerp hM ((k : ℝ)⁻¹ * ξ)
      hF hG hF0 hG0 le_rfl,
    coeff_formalBchSlerpScalar_congr _ hF_c hG_c le_rfl, hev, map_sub, map_add,
    PowerSeries.coeff_smul, PowerSeries.coeff_smul, ← hF_c M le_rfl, ← hG_c M le_rfl,
    coeff_taylorSeries, coeff_taylorSeries,
    iteratedDeriv_fun_add (hF.const_smul _) (hG.const_smul _),
    iteratedDeriv_fun_const_smul_field, iteratedDeriv_fun_const_smul_field,
    smul_add, smul_comm ((M.factorial : ℝ)⁻¹), smul_comm ((M.factorial : ℝ)⁻¹)]

private lemma neville_linear_comb {k : ℕ} (hk : 1 ≤ k) (ξ h : ℝ) (C₁ C₂ : ℍ) :
    (1 - (k : ℝ)⁻¹ * ξ) • ((h ^ k * nodalVal (k - 1) ξ) • C₁) +
      ((k : ℝ)⁻¹ * ξ) • ((h ^ k * nodalVal (k - 1) (ξ - 1)) • C₂) =
      (h ^ k * nodalVal k ξ) • (-(k : ℝ)⁻¹ • (C₁ - C₂)) := by
  rw [smul_smul, smul_smul, mul_left_comm (1 - (k : ℝ)⁻¹ * ξ) (h ^ k) (nodalVal (k - 1) ξ),
    mul_left_comm ((k : ℝ)⁻¹ * ξ) (h ^ k) (nodalVal (k - 1) (ξ - 1)),
    nodalVal_neville_left hk ξ, nodalVal_neville_right hk ξ]
  module

private lemma exists_sider_base_cd {k : ℕ} (hk1 : 1 ≤ k) {E_prev C_prev : ℝ × ℝ × ℝ → ℍ}
    {s₀ ξ₀ : ℝ}
    (h_prev : ∀ ξ ∈ Set.Icc (ξ₀ - 1) ξ₀, IsLocalDividedError (k - 1) E_prev C_prev s₀ ξ) :
    ∃ δ₀ > 0,
      (∀ p ∈ Metric.ball s₀ δ₀ ×ˢ Set.Ioo (ξ₀ - 1 - δ₀) (ξ₀ + δ₀) ×ˢ Metric.ball (0 : ℝ) δ₀,
        ContDiffAt ℝ ((2 : ℕ) : ℕ∞ω) C_prev p ∧
          E_prev p = (p.2.2 ^ k * nodalVal (k - 1) p.2.1) • C_prev p) ∧
      (∀ q ∈ Metric.ball s₀ δ₀ ×ˢ Set.Ioo (ξ₀ - 1 - δ₀) (ξ₀ + δ₀),
        iteratedDeriv 1 (fun ξ ↦ iteratedDeriv 0 (fun h ↦ C_prev (q.1, ξ, h)) 0) q.2 = 0) ∧
      ContDiffAt ℝ ∞ C_prev (s₀, ξ₀, 0) ∧
      ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ C_prev (p.1, p.2.1 - 1, p.2.2)) (s₀, ξ₀, 0) ∧
      (∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (s₀, ξ₀, 0),
        E_prev p = (p.2.2 ^ k * nodalVal (k - 1) p.2.1) • C_prev p) ∧
      (∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (s₀, ξ₀, 0),
        E_prev (p.1, p.2.1 - 1, p.2.2) =
          (p.2.2 ^ k * nodalVal (k - 1) (p.2.1 - 1)) • C_prev (p.1, p.2.1 - 1, p.2.2)) := by
  obtain ⟨δ₀, hδ₀, htube0, htube0_der⟩ := exists_tube_of_forall_isLocalDividedError hk1 h_prev 0
  have hnhds0 := (Metric.isOpen_ball.prod (isOpen_Ioo.prod Metric.isOpen_ball)).mem_nhds
    (⟨Metric.mem_ball_self hδ₀, ⟨by linarith only [hδ₀], by linarith only [hδ₀]⟩,
      Metric.mem_ball_self hδ₀⟩ :
      (s₀, ξ₀, 0) ∈ Metric.ball s₀ δ₀ ×ˢ Set.Ioo (ξ₀ - δ₀) (ξ₀ + δ₀) ×ˢ Metric.ball (0 : ℝ) δ₀)
  refine ⟨δ₀, hδ₀, htube0, fun q hq ↦ htube0_der 0 le_rfl q hq,
    (h_prev ξ₀ ⟨by linarith, le_rfl⟩).1,
    (h_prev (ξ₀ - 1) ⟨le_rfl, by linarith⟩).1.comp (s₀, ξ₀, 0)
      (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).sub contDiff_const
        |>.prodMk (contDiff_snd.comp contDiff_snd))).contDiffAt,
    Filter.Eventually.mono hnhds0 fun p hp ↦ (htube0 p
      ⟨hp.1, ⟨by linarith only [(Set.mem_Ioo.mp hp.2.1).1], (Set.mem_Ioo.mp hp.2.1).2⟩, hp.2.2⟩).2,
    Filter.Eventually.mono hnhds0 fun p hp ↦ (htube0 (p.1, p.2.1 - 1, p.2.2)
      ⟨hp.1, ⟨by linarith only [(Set.mem_Ioo.mp hp.2.1).1],
        by linarith only [(Set.mem_Ioo.mp hp.2.1).2]⟩, hp.2.2⟩).2⟩

private lemma exists_sider_lin_part {k : ℕ} (hk1 : 1 ≤ k) {E_prev C_prev : ℝ × ℝ × ℝ → ℍ}
    {s₀ ξ₀ : ℝ}
    (h_prev : ∀ ξ ∈ Set.Icc (ξ₀ - 1) ξ₀, IsLocalDividedError (k - 1) E_prev C_prev s₀ ξ) :
    ∃ C_lin : ℝ × ℝ × ℝ → ℍ, ContDiffAt ℝ ∞ C_lin (s₀, ξ₀, 0) ∧
      ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (s₀, ξ₀, 0),
        -(k : ℝ)⁻¹ • (C_prev p - C_prev (p.1, p.2.1 - 1, p.2.2)) = p.2.2 • C_lin p := by
  obtain ⟨δ₀, hδ₀, htube0, htube0_der0, hC_right_cd, hC_shift_cd, _, _⟩ :=
    exists_sider_base_cd hk1 h_prev
  exact exists_contDiffAt_h_smul ((hC_right_cd.sub hC_shift_cd).const_smul (-(k : ℝ)⁻¹)) (by
    filter_upwards [(Metric.isOpen_ball.prod isOpen_Ioo).mem_nhds
      (⟨Metric.mem_ball_self hδ₀, ⟨by linarith only [hδ₀], by linarith only [hδ₀]⟩⟩ :
        (s₀, ξ₀) ∈ Metric.ball s₀ δ₀ ×ˢ Set.Ioo (ξ₀ - δ₀) (ξ₀ + δ₀))] with q hq
    have hconst := eq_of_deriv_eq_zero_on_Ioo (a := ξ₀ - 1 - δ₀) (b := ξ₀ + δ₀)
      (fun ξ hξ ↦ (((htube0 (q.1, ξ, 0) ⟨hq.1, hξ, Metric.mem_ball_self hδ₀⟩).1).comp ξ
        ((contDiff_const.prodMk (contDiff_id.prodMk contDiff_const) :
          ContDiff ℝ ∞ (fun u : ℝ ↦ (q.1, u, (0 : ℝ)))).contDiffAt.of_le
          (by decide))).differentiableAt (by decide) |>.differentiableWithinAt)
      (fun ξ hξ ↦ by
        dsimp only [Function.comp_def]; have h0 := htube0_der0 (q.1, ξ) ⟨hq.1, hξ⟩
        rw [iteratedDeriv_one] at h0; simpa only [iteratedDeriv_zero] using h0)
      (x := q.2 - 1) (y := q.2)
      ⟨by linarith only [(Set.mem_Ioo.mp hq.2).1], by linarith only [(Set.mem_Ioo.mp hq.2).2]⟩
      ⟨by linarith only [(Set.mem_Ioo.mp hq.2).1], by linarith only [(Set.mem_Ioo.mp hq.2).2]⟩
    dsimp only [Function.comp_def] at hconst; rw [hconst, sub_self, smul_zero])

private lemma exists_sider_rem_part {k : ℕ} (hk : 3 ≤ k) {E_prev C_prev : ℝ × ℝ × ℝ → ℍ}
    {s₀ ξ₀ : ℝ}
    (h_prev : ∀ ξ ∈ Set.Icc (ξ₀ - 1) ξ₀, IsLocalDividedError (k - 1) E_prev C_prev s₀ ξ) :
    ∃ C_rem : ℝ × ℝ × ℝ → ℍ, ContDiffAt ℝ ∞ C_rem (s₀, ξ₀, 0) ∧
      ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (s₀, ξ₀, 0),
        bchSlerpRem ((k : ℝ)⁻¹ * p.2.1) (E_prev p) (E_prev (p.1, p.2.1 - 1, p.2.2)) =
          (p.2.2 ^ (k + 1) * nodalVal k p.2.1) • C_rem p := by
  have hk1 : 1 ≤ k := by omega
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨δ₀, hδ₀, htube0, _, hC_right_cd, hC_shift_cd, hE_right_ev, hE_left_ev⟩ :=
    exists_sider_base_cd hk1 h_prev
  let R_rem : ℝ × ℝ × ℝ → ℍ := fun p ↦
    bchSlerpRem ((k : ℝ)⁻¹ * p.2.1) (E_prev p) (E_prev (p.1, p.2.1 - 1, p.2.2))
  have hE_right_cd : ContDiffAt ℝ ∞ E_prev (s₀, ξ₀, 0) :=
    (((contDiff_snd.comp contDiff_snd).pow k |>.mul
      ((contDiff_nodalVal (k - 1)).comp (contDiff_fst.comp contDiff_snd))).contDiffAt.smul
      hC_right_cd).congr_of_eventuallyEq hE_right_ev
  have hE_left_cd : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ E_prev (p.1, p.2.1 - 1, p.2.2))
      (s₀, ξ₀, 0) :=
    (((contDiff_snd.comp contDiff_snd).pow k |>.mul
      ((contDiff_nodalVal (k - 1)).comp ((contDiff_fst.comp contDiff_snd).sub
        contDiff_const))).contDiffAt.smul hC_shift_cd).congr_of_eventuallyEq hE_left_ev
  have hE_right_0 : E_prev (s₀, ξ₀, 0) = 0 := by
    rw [hE_right_ev.self_of_nhds]; simp [zero_pow (by omega : k ≠ 0)]
  have hE_left_0 : E_prev (s₀, ξ₀ - 1, 0) = 0 := by
    rw [hE_left_ev.self_of_nhds]; simp [zero_pow (by omega : k ≠ 0)]
  have hR_rem_cd : ContDiffAt ℝ ∞ R_rem (s₀, ξ₀, 0) := by
    dsimp only [R_rem]
    exact (by rw [hE_right_0, hE_left_0]; exact contDiffAt_bchSlerpRem ((k : ℝ)⁻¹ * ξ₀) :
      ContDiffAt ℝ ∞ (fun w : ℝ × ℍ × ℍ ↦ bchSlerpRem w.1 w.2.1 w.2.2)
        ((k : ℝ)⁻¹ * ξ₀, E_prev (s₀, ξ₀, 0), E_prev (s₀, ξ₀ - 1, 0))).comp (s₀, ξ₀, 0)
      (((contDiff_const (c := (k : ℝ)⁻¹)).mul (contDiff_fst.comp contDiff_snd)).contDiffAt.prodMk
        (hE_right_cd.prodMk hE_left_cd))
  obtain ⟨C₀, _, δ₁, hδ₁, hrem_b⟩ :=
    exists_bchSlerpRem_bound (M := |(k : ℝ)⁻¹ * ξ₀| + 1) (by positivity)
  let K₁ := ‖nodalVal (k - 1) ξ₀ • C_prev (s₀, ξ₀, 0)‖ + 1
  let K₂ := ‖nodalVal (k - 1) (ξ₀ - 1) • C_prev (s₀, ξ₀ - 1, 0)‖ + 1
  obtain ⟨Q_rem, hQ_rem_cd, hQ_rem_fac⟩ := exists_contDiffAt_pow_h_smul_of_isBigO hk hR_rem_cd
    (C_b := C₀ * (K₁ + K₂) ^ 3) (by
    filter_upwards [hE_right_ev, hE_left_ev,
      ContinuousAt.eventually_lt (ContinuousAt.norm
        (((contDiff_nodalVal (k - 1)).continuous.continuousAt.comp
          (continuous_fst.comp continuous_snd).continuousAt).smul hC_right_cd.continuousAt))
        continuousAt_const (lt_add_one _),
      ContinuousAt.eventually_lt (ContinuousAt.norm
        (((contDiff_nodalVal (k - 1)).continuous.continuousAt.comp
          ((continuous_fst.comp continuous_snd).sub continuous_const).continuousAt).smul
          hC_shift_cd.continuousAt)) continuousAt_const (lt_add_one _),
      (ContinuousAt.eventually_lt (ContinuousAt.norm
        (by fun_prop : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ (k : ℝ)⁻¹ * p.2.1) (s₀, ξ₀, 0)))
        continuousAt_const (by rw [Real.norm_eq_abs]; exact lt_add_one _)).mono fun _ hp ↦ hp.le,
      ContinuousAt.eventually_lt (ContinuousAt.norm hE_right_cd.continuousAt) continuousAt_const
        (by simpa [hE_right_0] using hδ₁),
      ContinuousAt.eventually_lt (ContinuousAt.norm hE_left_cd.continuousAt) continuousAt_const
        (by simpa [hE_left_0] using hδ₁)] with p hpE1 hpE2 hpK1 hpK2 hplam hpδ1 hpδ2
    calc ‖R_rem p‖ ≤ C₀ * (‖E_prev p‖ + ‖E_prev (p.1, p.2.1 - 1, p.2.2)‖) ^ 3 :=
          hrem_b _ hplam _ _ hpδ1 hpδ2
      _ ≤ C₀ * (K₁ * |p.2.2| ^ k + K₂ * |p.2.2| ^ k) ^ 3 := by
          gcongr
          · rw [hpE1, mul_smul, norm_smul, Real.norm_eq_abs, abs_pow, mul_comm (|p.2.2| ^ k)]
            exact mul_le_mul_of_nonneg_right hpK1.le (by positivity)
          · rw [hpE2, mul_smul, norm_smul, Real.norm_eq_abs, abs_pow, mul_comm (|p.2.2| ^ k)]
            exact mul_le_mul_of_nonneg_right hpK2.le (by positivity)
      _ = C₀ * (K₁ + K₂) ^ 3 * |p.2.2| ^ (3 * k) := by
          rw [← add_mul, mul_pow, ← pow_mul, mul_comm k 3, mul_assoc])
  obtain ⟨C_rem, hC_rem_cd, hQ_rem_nodal⟩ := exists_contDiffAt_nodalVal_smul (k := k) hQ_rem_cd (by
    intro m hm_le hξ₀_eq
    obtain ⟨U₁, hU₁_nhds, hQr_on⟩ :=
      (contDiffAt_nat_of_infty hQ_rem_cd 0).contDiffOn le_rfl (by simp)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU₁_nhds
      (Filter.inter_mem hQ_rem_fac (ContinuousAt.eventually_lt
        (ContinuousAt.norm hE_right_cd.continuousAt) continuousAt_const
        (by simpa [hE_right_0] using Real.log_pos one_lt_two))))
    let r' := min r δ₀; have hr' : 0 < r' := lt_min hr hδ₀
    filter_upwards [(Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
      (⟨Metric.mem_ball_self hr', Metric.mem_ball_self hr'⟩ :
        (s₀, (0 : ℝ)) ∈ Metric.ball s₀ r' ×ˢ Metric.ball (0 : ℝ) r')] with q hq
    have hvan_ne : ∀ t ∈ Metric.ball (0 : ℝ) r', t ≠ 0 → Q_rem (q.1, (m : ℝ), t) = 0 :=
      fun t ht ht0 ↦ by
        have hp_ball : (q.1, (m : ℝ), t) ∈ Metric.ball (s₀, ξ₀, 0) r :=
          hξ₀_eq ▸ mem_ball3 (lt_of_lt_of_le hq.1 (min_le_left _ _))
            (by simpa using hr) (lt_of_lt_of_le ht (min_le_left _ _))
        have hfac := (hball hp_ball).2.1; dsimp only [Set.mem_ofPred_eq] at hfac
        have hE_nat : ∀ j ≤ k - 1, (j : ℝ) ∈ Set.Ioo (ξ₀ - 1 - δ₀) (ξ₀ + δ₀) →
            E_prev (q.1, (j : ℝ), t) = 0 := fun j hj hj_mem ↦ by
          rw [(htube0 (q.1, (j : ℝ), t) ⟨Metric.ball_subset_ball (min_le_right _ _) hq.1,
            hj_mem, Metric.ball_subset_ball (min_le_right _ _) ht⟩).2,
            nodalVal_nat_eq_zero hj, mul_zero, zero_smul]
        have hRm : R_rem (q.1, (m : ℝ), t) = 0 := by
          dsimp only [R_rem]; rcases eq_or_ne m 0 with rfl | hm0
          · rw [Nat.cast_zero, mul_zero, show E_prev (q.1, (0 : ℝ), t) = 0 by
              simpa using hE_nat 0 (Nat.zero_le _) ⟨by rw [hξ₀_eq]; simp; linarith only [hδ₀],
                by rw [hξ₀_eq]; simp; linarith only [hδ₀]⟩]
            exact bchSlerpRem_zero_lam (by simp [Real.log_pos one_lt_two]) _
          · rcases eq_or_ne m k with hmk0 | hmk
            · have hlt := (hball hp_ball).2.2; dsimp only [Set.mem_ofPred_eq] at hlt
              have hsub : (k : ℝ) - 1 = ((k - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hk1, Nat.cast_one]
              rw [hmk0] at hξ₀_eq hlt; rw [hmk0, inv_mul_cancel₀ hk_ne,
                show E_prev (q.1, (k : ℝ) - 1, t) = 0 by
                  rw [hsub]; exact hE_nat (k - 1) le_rfl
                    ⟨by rw [← hsub, hξ₀_eq]; linarith only [hδ₀],
                     by rw [← hsub, hξ₀_eq]; linarith only [hδ₀]⟩]
              apply bchSlerpRem_one_lam; simpa using hlt
            · have hsub : (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) := by
                rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hm0), Nat.cast_one]
              rw [hE_nat m (by omega)
                  ⟨by rw [hξ₀_eq]; linarith only [hδ₀], by rw [hξ₀_eq]; linarith only [hδ₀]⟩,
                show E_prev (q.1, (m : ℝ) - 1, t) = 0 by
                  rw [hsub]; exact hE_nat (m - 1) (by omega)
                    ⟨by rw [← hsub, hξ₀_eq]; linarith only [hδ₀],
                     by rw [← hsub, hξ₀_eq]; linarith only [hδ₀]⟩,
                bchSlerpRem_self (by simp [Real.log_pos one_lt_two])]
        rw [hRm] at hfac; exact (smul_eq_zero.mp hfac.symm).resolve_left (pow_ne_zero _ ht0)
    rcases eq_or_ne q.2 0 with hq2 | hq2
    · rw [hq2]; refine eq_at_of_eventuallyEq_nhdsNE (g := fun _ : ℝ ↦ (0 : ℍ))
        (contDiffAt_slice_h ((hQr_on.mono fun x hx ↦ (hball hx).1).contDiffAt
          (Metric.isOpen_ball.mem_nhds (hξ₀_eq ▸ mem_ball3
            (lt_of_lt_of_le hq.1 (min_le_left _ _)) (by simpa using hr)
            (by simpa using hr))))).continuousAt continuousAt_const ?_
      rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr'] with t ht ht0; exact hvan_ne t ht ht0
    · exact hvan_ne q.2 hq.2 hq2)
  refine ⟨C_rem, hC_rem_cd, ?_⟩
  filter_upwards [hQ_rem_fac, hQ_rem_nodal] with p hp1 hp2
  dsimp only [R_rem] at hp1; rw [hp1, hp2, smul_smul]

private lemma sider_deriv_vanish {k : ℕ} (hk : 3 ≤ k) {E_prev C_prev C_lin C_rem : ℝ × ℝ × ℝ → ℍ}
    {s₀ ξ₀ : ℝ}
    (h_prev : ∀ ξ ∈ Set.Icc (ξ₀ - 1) ξ₀, IsLocalDividedError (k - 1) E_prev C_prev s₀ ξ)
    (hC_lin_cd : ContDiffAt ℝ ∞ C_lin (s₀, ξ₀, 0)) (hC_rem_cd : ContDiffAt ℝ ∞ C_rem (s₀, ξ₀, 0))
    (hD_fac : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (s₀, ξ₀, 0),
      -(k : ℝ)⁻¹ • (C_prev p - C_prev (p.1, p.2.1 - 1, p.2.2)) = p.2.2 • C_lin p)
    (hR_fac : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (s₀, ξ₀, 0),
      bchSlerpRem ((k : ℝ)⁻¹ * p.2.1) (E_prev p) (E_prev (p.1, p.2.1 - 1, p.2.2)) =
        (p.2.2 ^ (k + 1) * nodalVal k p.2.1) • C_rem p) (r : ℕ) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (s₀, ξ₀),
      iteratedDeriv (r + 1) (fun ξ : ℝ ↦
        iteratedDeriv r (fun h ↦ C_lin (q.1, ξ, h) + C_rem (q.1, ξ, h)) 0) q.2 = 0 := by
  have hk1 : 1 ≤ k := by omega
  let M := r + k + 1; let M_cd := M + r + 1
  let D : ℝ × ℝ × ℝ → ℍ := fun p ↦ -(k : ℝ)⁻¹ • (C_prev p - C_prev (p.1, p.2.1 - 1, p.2.2))
  let R_rem : ℝ × ℝ × ℝ → ℍ := fun p ↦
    bchSlerpRem ((k : ℝ)⁻¹ * p.2.1) (E_prev p) (E_prev (p.1, p.2.1 - 1, p.2.2))
  obtain ⟨δ, hδ, htube, htube_der⟩ := exists_tube_of_forall_isLocalDividedError hk1 h_prev M
  obtain ⟨c, hc0, hc_der⟩ := exists_iteratedDeriv_pow_smul_zero r (k + 1)
  obtain ⟨δr, hδr, hnod_ne⟩ := exists_nodalVal_ne_zero_near k ξ₀
  obtain ⟨U_lin, hU_lin_nhds, hClin_on⟩ :=
    (contDiffAt_nat_of_infty hC_lin_cd M_cd).contDiffOn le_rfl (by simp)
  obtain ⟨U_rem, hU_rem_nhds, hCrem_on⟩ :=
    (contDiffAt_nat_of_infty hC_rem_cd M_cd).contDiffOn le_rfl (by simp)
  obtain ⟨δb, hδb, hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Filter.inter_mem hU_lin_nhds hU_rem_nhds) (Filter.inter_mem hD_fac hR_fac))
  let δ' := min (min δ δr) δb; have hδ' : 0 < δ' := lt_min (lt_min hδ hδr) hδb
  have hδ'_δ : δ' ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ'_δr : δ' ≤ δr := (min_le_left _ _).trans (min_le_right _ _)
  filter_upwards [(Metric.isOpen_ball.prod isOpen_Ioo).mem_nhds
    (⟨Metric.mem_ball_self hδ', ⟨by linarith only [hδ'], by linarith only [hδ']⟩⟩ :
      (s₀, ξ₀) ∈ Metric.ball s₀ δ' ×ˢ Set.Ioo (ξ₀ - δ') (ξ₀ + δ'))] with q hq
  have hq_s : q.1 ∈ Metric.ball s₀ δ := Metric.ball_subset_ball hδ'_δ hq.1
  obtain ⟨C_poly, hC_poly_filt, hP_eval⟩ :=
    exists_qSeries_of_tube hδ (fun p hp ↦ (htube p hp).1) htube_der hq_s
  have hmem_ball0 : ∀ ξ ∈ Set.Ioo (ξ₀ - δ') (ξ₀ + δ'),
      (q.1, ξ, (0 : ℝ)) ∈ Metric.ball (s₀, ξ₀, 0) δb := fun ξ hξ ↦
    mem_ball3 (lt_of_lt_of_le hq.1 (min_le_right _ _)) (by
      rw [Real.dist_eq]; exact lt_of_lt_of_le (abs_lt.mpr
        ⟨by linarith only [(Set.mem_Ioo.mp hξ).1], by linarith only [(Set.mem_Ioo.mp hξ).2]⟩)
        (min_le_right _ _)) (by simpa using hδb)
  have hAt : ∀ ξ ∈ Set.Ioo (ξ₀ - δ') (ξ₀ + δ'),
      ContDiffAt ℝ (M_cd : ℕ∞ω) C_lin (q.1, ξ, 0) ∧
        ContDiffAt ℝ (M_cd : ℕ∞ω) C_rem (q.1, ξ, 0) := fun ξ hξ ↦
    ⟨(hClin_on.mono fun x hx ↦ (hball hx).1.1).contDiffAt
        (Metric.isOpen_ball.mem_nhds (hmem_ball0 ξ hξ)),
     (hCrem_on.mono fun x hx ↦ (hball hx).1.2).contDiffAt
        (Metric.isOpen_ball.mem_nhds (hmem_ball0 ξ hξ))⟩
  have hIoo_q : Set.Ioo (ξ₀ - δ') (ξ₀ + δ') ∈ 𝓝 q.2 :=
    Ioo_mem_nhds (Set.mem_Ioo.mp hq.2).1 (Set.mem_Ioo.mp hq.2).2
  have hClin_der0 : iteratedDeriv (r + 1)
      (fun ξ : ℝ ↦ iteratedDeriv r (fun h ↦ C_lin (q.1, ξ, h)) 0) q.2 = 0 := by
    let c_lin := (((r + 1 : ℕ) : ℝ)⁻¹ * (-(k : ℝ)⁻¹) * ((r + 1).factorial : ℝ))
    have hC_eval : ∀ u ∈ Set.Ioo (ξ₀ - 1 - δ) (ξ₀ + δ),
        iteratedDeriv (r + 1) (fun h ↦ C_prev (q.1, u, h)) 0 =
          (((r + 1).factorial : ℝ)) • evalQPoly u (PowerSeries.coeff (r + 1) C_poly) :=
      fun u hu ↦ by
        rw [← hP_eval (r + 1) (by omega) u hu, smul_smul,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_smul]
    have hev_lin : (fun ξ : ℝ ↦ iteratedDeriv r (fun h ↦ C_lin (q.1, ξ, h)) 0) =ᶠ[𝓝 q.2]
        fun ξ : ℝ ↦ c_lin • evalQPoly ξ (PowerSeries.coeff (r + 1) C_poly -
          shiftQPoly (PowerSeries.coeff (r + 1) C_poly)) := by
      filter_upwards [hIoo_q] with ξ hξ
      have hξ_m : ξ ∈ Set.Ioo (ξ₀ - 1 - δ) (ξ₀ + δ) :=
        ⟨by linarith only [(Set.mem_Ioo.mp hξ).1, hδ'_δ],
         by linarith only [(Set.mem_Ioo.mp hξ).2, hδ'_δ]⟩
      have hξ1_m : ξ - 1 ∈ Set.Ioo (ξ₀ - 1 - δ) (ξ₀ + δ) :=
        ⟨by linarith only [(Set.mem_Ioo.mp hξ).1, hδ'_δ],
         by linarith only [(Set.mem_Ioo.mp hξ).2, hδ'_δ]⟩
      have hD_ev : (fun h : ℝ ↦ D (q.1, ξ, h)) =ᶠ[𝓝 (0 : ℝ)] fun h : ℝ ↦ h • C_lin (q.1, ξ, h) :=
        Filter.Eventually.mono (ContinuousAt.preimage_mem_nhds
          (by fun_prop : ContinuousAt (fun t : ℝ ↦ (q.1, ξ, t)) 0)
          (Metric.ball_mem_nhds (q.1, ξ, (0 : ℝ)) hδb)) fun h hh ↦
          (hball (mem_ball_prod_of_mem_ball_zero (hmem_ball0 ξ hξ) hh)).2.1
      have hder_D : iteratedDeriv (r + 1) (fun h : ℝ ↦ D (q.1, ξ, h)) 0 =
          ((r + 1 : ℕ) : ℝ) • iteratedDeriv r (fun h ↦ C_lin (q.1, ξ, h)) 0 := by
        rw [hD_ev.iteratedDeriv_eq (r + 1), iteratedDeriv_h_smul_zero r
          ((contDiffAt_slice_h (hAt ξ hξ).1).of_le (by exact_mod_cast (by omega : r ≤ M_cd)))]
      dsimp only [D] at hder_D
      rw [iteratedDeriv_fun_const_smul_field, iteratedDeriv_fun_sub
          (((contDiffAt_slice_h (htube (q.1, ξ, 0)
            ⟨hq_s, hξ_m, Metric.mem_ball_self hδ⟩).1)).of_le
            (by exact_mod_cast (by omega : r + 1 ≤ M + M + 2)))
          (((contDiffAt_slice_h (htube (q.1, ξ - 1, 0)
            ⟨hq_s, hξ1_m, Metric.mem_ball_self hδ⟩).1)).of_le
            (by exact_mod_cast (by omega : r + 1 ≤ M + M + 2))),
        hC_eval ξ hξ_m, hC_eval (ξ - 1) hξ1_m, ← evalQPoly_shiftQPoly, ← smul_sub, ← map_sub]
        at hder_D
      have hsc := congrArg (fun v : ℍ ↦ (((r + 1 : ℕ) : ℝ)⁻¹) • v) hder_D
      rw [inv_smul_smul₀ (by positivity : (((r + 1 : ℕ) : ℝ)) ≠ 0), smul_smul] at hsc
      simpa [c_lin, mul_assoc, smul_smul] using hsc.symm
    rw [hev_lin.iteratedDeriv_eq (r + 1), iteratedDeriv_fun_const_smul_field,
      iteratedDeriv_evalQPoly_eq_zero (qPolyDegLe_sub_shiftQPoly (hC_poly_filt (r + 1))) q.2,
      smul_zero]
  have hCrem_der0 : iteratedDeriv (r + 1)
      (fun ξ : ℝ ↦ iteratedDeriv r (fun h ↦ C_rem (q.1, ξ, h)) 0) q.2 = 0 := by
    let X_q := PowerSeries.X ^ k * polySmulQSeries (nodalPoly (k - 1)) C_poly
    obtain ⟨R_q, hRq_filt, hRq_eq⟩ := hasFilteredDividedErrorForm_formalBchSlerpRem hk hC_poly_filt
    have hSlice : ∀ u ∈ Set.Ioo (ξ₀ - 1 - δ) (ξ₀ + δ),
        ContDiffAt ℝ ((M + M + 2 : ℕ) : ℕ∞ω) (fun h : ℝ ↦ E_prev (q.1, u, h)) 0 ∧
          E_prev (q.1, u, 0) = 0 ∧
          ∀ m ≤ M, PowerSeries.coeff m (taylorSeries (fun h ↦ E_prev (q.1, u, h))) =
            PowerSeries.coeff m (evalQSeries u X_q) := fun u hu ↦ by
      have hCu_cd := contDiffAt_slice_h (htube (q.1, u, 0) ⟨hq_s, hu, Metric.mem_ball_self hδ⟩).1
      have hEu_fac : (fun h ↦ E_prev (q.1, u, h)) =ᶠ[𝓝 (0 : ℝ)]
          fun h : ℝ ↦ h ^ k • (nodalVal (k - 1) u • C_prev (q.1, u, h)) := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh
        rw [(htube (q.1, u, h) ⟨hq_s, hu, hh⟩).2, mul_smul]
      refine ⟨(((contDiff_id.pow k).contDiffAt.of_le le_top).smul (hCu_cd.const_smul
          (nodalVal (k - 1) u))).congr_of_eventuallyEq hEu_fac,
        by have h0 := hEu_fac.self_of_nhds; dsimp only at h0
           rw [h0]; simp [zero_pow (by omega : k ≠ 0)], fun m hm ↦ ?_⟩
      rw [show taylorSeries (fun h ↦ E_prev (q.1, u, h)) =
          taylorSeries (fun h : ℝ ↦ h ^ k • (nodalVal (k - 1) u • C_prev (q.1, u, h))) by
          apply PowerSeries.ext; intro n
          rw [coeff_taylorSeries, coeff_taylorSeries, hEu_fac.iteratedDeriv_eq n],
        coeff_taylorSeries_h_pow_smul ((hCu_cd.const_smul _).of_le
          (by exact_mod_cast (by omega : M ≤ M + M + 2))) k hm]
      dsimp only [X_q]
      rw [coeff_evalQSeries, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
      split_ifs with hmk
      · rw [coeff_polySmulQSeries, evalQPoly_smul, nodalPoly_eval, coeff_taylorSeries_smul,
          PowerSeries.coeff_smul, coeff_taylorSeries, hP_eval (m - k) (by omega) u hu]
      · exact (map_zero (evalQPoly u)).symm
    have hCrem_eq_ne : ∀ ξ ∈ Set.Ioo (ξ₀ - δ') (ξ₀ + δ'), ξ ≠ ξ₀ →
        iteratedDeriv r (fun h ↦ C_rem (q.1, ξ, h)) 0 =
          ((M.factorial : ℝ) * c⁻¹) • evalQPoly ξ (PowerSeries.coeff r R_q) := fun ξ hξ hξ_ne ↦ by
      obtain ⟨hFh_cd, hFh0, hF_coeff⟩ := hSlice ξ
        ⟨by linarith only [(Set.mem_Ioo.mp hξ).1, hδ'_δ],
         by linarith only [(Set.mem_Ioo.mp hξ).2, hδ'_δ]⟩
      obtain ⟨hGh_cd, hGh0, hG_coeff0⟩ := hSlice (ξ - 1)
        ⟨by linarith only [(Set.mem_Ioo.mp hξ).1, hδ'_δ],
         by linarith only [(Set.mem_Ioo.mp hξ).2, hδ'_δ]⟩
      have hR_h : (fun h : ℝ ↦ R_rem (q.1, ξ, h)) =ᶠ[𝓝 (0 : ℝ)]
          fun h : ℝ ↦ h ^ (k + 1) • ((nodalVal k ξ) • C_rem (q.1, ξ, h)) := by
        filter_upwards [ContinuousAt.preimage_mem_nhds
          (by fun_prop : ContinuousAt (fun t : ℝ ↦ (q.1, ξ, t)) 0)
          (Metric.ball_mem_nhds (q.1, ξ, (0 : ℝ)) hδb)] with h hh
        dsimp only [R_rem]
        rw [(hball (mem_ball_prod_of_mem_ball_zero (hmem_ball0 ξ hξ) hh)).2.2, mul_smul]
      have hR_taylor := coeff_taylorSeries_bchSlerpRem_eval (by omega : 1 ≤ M) k
        (hFh_cd.of_le (by exact_mod_cast (by omega : M ≤ M + M + 2)))
        (hGh_cd.of_le (by exact_mod_cast (by omega : M ≤ M + M + 2))) hFh0 hGh0 hF_coeff
        (fun m hm ↦ by rw [evalQSeries_shiftQSeries]; exact hG_coeff0 m hm)
      rw [hRq_eq, PowerSeries.coeff_X_pow_mul', ite_eq_left_iff.mpr (fun h ↦ (h (by omega)).elim),
        show M - (k + 1) = r by omega, coeff_polySmulQSeries, evalQPoly_smul, nodalPoly_eval,
        show iteratedDeriv M (fun h : ℝ ↦ R_rem (q.1, ξ, h)) 0 =
          (c * nodalVal k ξ) • iteratedDeriv r (fun h ↦ C_rem (q.1, ξ, h)) 0 by
          rw [show M = r + (k + 1) by omega, hR_h.iteratedDeriv_eq (r + (k + 1)),
            hc_der _ (((contDiffAt_slice_h (hAt ξ hξ).2).const_smul _).of_le
              (by exact_mod_cast (by omega : r + (k + 1) ≤ M_cd))),
            iteratedDeriv_fun_const_smul_field, smul_smul], smul_smul] at hR_taylor
      have hnod_k_ne := hnod_ne ξ ⟨by linarith only [(Set.mem_Ioo.mp hξ).1, hδ'_δr],
        by linarith only [(Set.mem_Ioo.mp hξ).2, hδ'_δr]⟩ hξ_ne
      have hMfac_ne : (M.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hsc :=
        congrArg (fun v : ℍ ↦ ((M.factorial : ℝ)⁻¹ * (c * nodalVal k ξ))⁻¹ • v) hR_taylor
      rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero (inv_ne_zero hMfac_ne)
        (mul_ne_zero hc0 hnod_k_ne)), one_smul, smul_smul] at hsc
      rw [hsc]; congr 1
      field_simp [hc0, hnod_k_ne, hMfac_ne]
    have hev_rem : (fun ξ : ℝ ↦ iteratedDeriv r (fun h ↦ C_rem (q.1, ξ, h)) 0) =ᶠ[𝓝 q.2]
        fun ξ : ℝ ↦ ((M.factorial : ℝ) * c⁻¹) • evalQPoly ξ (PowerSeries.coeff r R_q) := by
      filter_upwards [hIoo_q] with ξ hξ
      rcases eq_or_ne ξ ξ₀ with hξ0 | hξ_ne
      · rw [hξ0]; refine eq_at_of_eventuallyEq_nhdsNE
          (contDiffAt_iteratedDeriv_snd_nat r 0 ((hAt ξ₀ (hξ0 ▸ hξ)).2.of_le
            (by exact_mod_cast (by omega : r + 0 ≤ M_cd)))).continuousAt
          ((continuousAt_const (y := (M.factorial : ℝ) * c⁻¹)).smul
            (continuous_evalQPoly _).continuousAt) ?_
        rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
        filter_upwards [Ioo_mem_nhds
          (by linarith only [(Set.mem_Ioo.mp hξ).1, hξ0] : ξ₀ - δ' < ξ₀)
          (by linarith only [(Set.mem_Ioo.mp hξ).2, hξ0] : ξ₀ < ξ₀ + δ')] with u hu hune
        exact hCrem_eq_ne u hu hune
      · exact hCrem_eq_ne ξ hξ hξ_ne
    rw [hev_rem.iteratedDeriv_eq (r + 1), iteratedDeriv_fun_const_smul_field,
      iteratedDeriv_evalQPoly_eq_zero (hRq_filt r) q.2, smul_zero]
  have hev_sum : (fun ξ : ℝ ↦ iteratedDeriv r (fun h ↦ C_lin (q.1, ξ, h) + C_rem (q.1, ξ, h)) 0)
      =ᶠ[𝓝 q.2] fun ξ : ℝ ↦
        iteratedDeriv r (fun h ↦ C_lin (q.1, ξ, h)) 0 +
          iteratedDeriv r (fun h ↦ C_rem (q.1, ξ, h)) 0 := by
    filter_upwards [hIoo_q] with ξ hξ
    exact iteratedDeriv_fun_add
      ((contDiffAt_slice_h (hAt ξ hξ).1).of_le (by exact_mod_cast (by omega : r ≤ M_cd)))
      ((contDiffAt_slice_h (hAt ξ hξ).2).of_le (by exact_mod_cast (by omega : r ≤ M_cd)))
  rw [hev_sum.iteratedDeriv_eq (r + 1), iteratedDeriv_fun_add
    (contDiffAt_iteratedDeriv_snd_nat r (r + 1)
      ((hAt q.2 hq.2).1.of_le (by exact_mod_cast (by omega : r + (r + 1) ≤ M_cd))))
    (contDiffAt_iteratedDeriv_snd_nat r (r + 1)
      ((hAt q.2 hq.2).2.of_le (by exact_mod_cast (by omega : r + (r + 1) ≤ M_cd)))),
    hClin_der0, hCrem_der0, add_zero]

/-- **Analytic recursive order raising** (Section 6, Lemma `\label{lem:order_raising}`): if
$k \ge 3$ and $E_{\mathrm{prev}}$ has a local filtered divided-error representation of level
$k - 1$ with quotient $C_{\mathrm{prev}}$ along $(s_0, \xi)$ for $\xi \in [\xi_0 - 1, \xi_0]$,
then the recursive SIDER step
$E_{\mathrm{next}}(s, \xi, h) =
  \mathcal{S}_{\xi/k}(E_{\mathrm{prev}}(s, \xi, h), E_{\mathrm{prev}}(s, \xi - 1, h))$
admits a local filtered divided-error representation of level $k$ near $(s_0, \xi_0, 0)$. -/
theorem exists_isLocalDividedError_sider_succ {k : ℕ} (hk : 3 ≤ k)
    {E_prev E_next C_prev : ℝ × ℝ × ℝ → ℍ} {s₀ ξ₀ : ℝ}
    (h_prev : ∀ ξ ∈ Set.Icc (ξ₀ - 1) ξ₀, IsLocalDividedError (k - 1) E_prev C_prev s₀ ξ)
    (h_sider : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (s₀, ξ₀, 0),
      E_next p = bchSlerp (p.2.1 / (k : ℝ)) (E_prev p) (E_prev (p.1, p.2.1 - 1, p.2.2))) :
    ∃ C_next : ℝ × ℝ × ℝ → ℍ, IsLocalDividedError k E_next C_next s₀ ξ₀ := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨_, _, _, _, _, _, hE_right_ev, hE_left_ev⟩ := exists_sider_base_cd hk1 h_prev
  obtain ⟨C_lin, hC_lin_cd, hD_fac⟩ := exists_sider_lin_part hk1 h_prev
  obtain ⟨C_rem, hC_rem_cd, hR_fac⟩ := exists_sider_rem_part hk h_prev
  refine ⟨fun p ↦ C_lin p + C_rem p, hC_lin_cd.add hC_rem_cd, ?_,
    sider_deriv_vanish hk h_prev hC_lin_cd hC_rem_cd hD_fac hR_fac⟩
  filter_upwards [h_sider, hE_right_ev, hE_left_ev, hD_fac, hR_fac] with p hp_sider hpEr hpEl hD hR
  rw [hp_sider, div_eq_inv_mul,
    ← sub_add_cancel (bchSlerp ((k : ℝ)⁻¹ * p.2.1) (E_prev p) (E_prev (p.1, p.2.1 - 1, p.2.2)))
      ((1 - (k : ℝ)⁻¹ * p.2.1) • E_prev p + ((k : ℝ)⁻¹ * p.2.1) • E_prev (p.1, p.2.1 - 1, p.2.2)),
    ← bchSlerpRem_def, hR, hpEr, hpEl,
    neville_linear_comb hk1 p.2.1 p.2.2 (C_prev p) (C_prev (p.1, p.2.1 - 1, p.2.2)),
    hD, smul_smul, pow_succ, add_comm, smul_add]
  congr 2; ring

end AnalyticOrderRaising

end Papers.arxiv_2606_12833
