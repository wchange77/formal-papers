module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahim Issa, Amedeo Roberto Esposito,
   Michael Gastpar, "Generalization Error Bounds for Noisy, Iterative Algorithms via Maximal
   Leakage", arXiv:2302.14518 (v1), https://arxiv.org/abs/2302.14518. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Laplace.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Lattice

/-!
# Core Definitions, $L_p$ Ball Volumes, and Iterative Algorithm Setup

This module formalizes Section 2 (Preliminaries, Problem Setup, and Notation) of Issa, Esposito,
and Gastpar, *Generalization Error Bounds for Noisy, Iterative Algorithms via Maximal Leakage*:

* $L_p$ norms `lpNorm`, closed balls `lpBall`, and Lebesgue volumes `lpBallVolume` on
  `Fin d → ℝ`, together with closed-form volume formulas for $p = 1, 2, \infty$ and ball
  inclusion monotonicity in $p$.
* The positive octant `positiveOctant`, the outer-ball leakage functional
  `ballLeakageIntegral` ($h(d, p, f, r)$), its positive-octant restriction
  `posOctantBallLeakageIntegral` ($h_+(d, p, f, r)$), the $2^d$ octant symmetry identity, and
  monotonicity in $p$.
* Empirical risk, true risk, generalization error, normalized noise densities, and the
  `NoisyIterativeAlgorithm` structure encoding the update recurrence, parameter-agnostic
  sampling (Assumption 1), $L_p$-bounded updates (Assumption 2), the Markov property, and the
  explicit additive-noise transition kernel.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2302_14518

/-! ### 1. $L_p$ Norms, Balls, and Volumes on `Fin d → ℝ` -/

/-- The $L_p$ norm on `Fin d → ℝ` for `p : ℝ≥0∞`, returning `0` when `p = 0` or when `d = 0` and
`p = ⊤`, `⨆ i : Fin d, |x i|` for `p = ⊤` (`d ≥ 1`), and `(∑ i : Fin d, |x i| ^ p.toReal) ^
(1 / p.toReal)` for finite `0 < p`. -/
@[expose] noncomputable def lpNorm (d : ℕ) (p : ℝ≥0∞) (x : Fin d → ℝ) : ℝ :=
  if p = ⊤ then
    if d = 0 then 0 else ⨆ i : Fin d, |x i|
  else if p = 0 then
    0
  else
    (∑ i : Fin d, |x i| ^ p.toReal) ^ (1 / p.toReal)

theorem lpNorm_def (d : ℕ) (p : ℝ≥0∞) (x : Fin d → ℝ) :
    lpNorm d p x =
      if p = ⊤ then
        if d = 0 then 0 else ⨆ i : Fin d, |x i|
      else if p = 0 then
        0
      else
        (∑ i : Fin d, |x i| ^ p.toReal) ^ (1 / p.toReal) :=
  rfl

theorem lpNorm_top (d : ℕ) (x : Fin d → ℝ) :
    lpNorm d ⊤ x = if d = 0 then 0 else ⨆ i : Fin d, |x i| := by
  simp [lpNorm_def]

theorem lpNorm_top_of_pos {d : ℕ} (hd : 0 < d) (x : Fin d → ℝ) :
    lpNorm d ⊤ x = ⨆ i : Fin d, |x i| := by
  simp [lpNorm_top, hd.ne']

theorem lpNorm_ofReal (d : ℕ) {q : ℝ} (hq : 0 < q) (x : Fin d → ℝ) :
    lpNorm d (ENNReal.ofReal q) x = (∑ i : Fin d, |x i| ^ q) ^ (1 / q) := by
  have hne_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hne_zero : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  rw [lpNorm_def, ite_eq_right hne_top, ite_eq_right hne_zero, ENNReal.toReal_ofReal hq.le]

@[simp]
theorem lpNorm_one (d : ℕ) (x : Fin d → ℝ) :
    lpNorm d 1 x = ∑ i : Fin d, |x i| := by
  have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by simp
  rw [h1, lpNorm_ofReal d zero_lt_one]
  simp

theorem lpNorm_two (d : ℕ) (x : Fin d → ℝ) :
    lpNorm d 2 x = Real.sqrt (∑ i : Fin d, x i ^ 2) := by
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  rw [h2, lpNorm_ofReal d zero_lt_two, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.rpow_two, sq_abs]

theorem lpNorm_nonneg (d : ℕ) (p : ℝ≥0∞) (x : Fin d → ℝ) : 0 ≤ lpNorm d p x := by
  rw [lpNorm_def]
  split_ifs with htop hd hp0
  · exact le_rfl
  · have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
    exact le_ciSup_of_le (Finite.bddAbove_range fun i : Fin d => |x i|)
      ⟨0, Nat.pos_of_ne_zero hd⟩ (abs_nonneg _)
  · exact le_rfl
  · exact Real.rpow_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _) _

@[simp]
theorem lpNorm_zero (d : ℕ) (p : ℝ≥0∞) : lpNorm d p 0 = 0 := by
  rw [lpNorm_def]
  split_ifs with htop hd hp0
  · rfl
  · simp
  · rfl
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 htop
    simp only [Pi.zero_apply, abs_zero, Real.zero_rpow hp_pos.ne', Finset.sum_const_zero,
      Real.zero_rpow (one_div_ne_zero hp_pos.ne')]

@[simp]
theorem lpNorm_neg (d : ℕ) (p : ℝ≥0∞) (x : Fin d → ℝ) : lpNorm d p (-x) = lpNorm d p x := by
  simp [lpNorm_def]

theorem lpNorm_sub_comm (d : ℕ) (p : ℝ≥0∞) (x y : Fin d → ℝ) :
    lpNorm d p (x - y) = lpNorm d p (y - x) := by
  rw [← neg_sub y x, lpNorm_neg]

theorem lpNorm_smul (d : ℕ) (p : ℝ≥0∞) (c : ℝ) (x : Fin d → ℝ) :
    lpNorm d p (c • x) = |c| * lpNorm d p x := by
  rw [lpNorm_def, lpNorm_def]
  split_ifs with htop hd hp0
  · simp
  · have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
    simp_rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact (Real.mul_iSup_of_nonneg (abs_nonneg c) _).symm
  · simp
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 htop
    simp_rw [Pi.smul_apply, smul_eq_mul, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg _),
      ← Finset.mul_sum]
    rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) _)
      (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp_pos.ne', Real.rpow_one]

theorem abs_le_lpNorm {d : ℕ} {p : ℝ≥0∞} (hp : 0 < p) (x : Fin d → ℝ) (i : Fin d) :
    |x i| ≤ lpNorm d p x := by
  cases p with
  | top =>
    have hd : d ≠ 0 := (Fin.pos i).ne'
    rw [lpNorm_top, ite_eq_right hd]
    exact le_ciSup (Finite.bddAbove_range fun j : Fin d => |x j|) i
  | coe p =>
    have hp_ne : p ≠ 0 := fun h0 => hp.ne' (congrArg _ h0)
    have hp_pos : 0 < (p : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hp_ne)
    have h_eq : (p : ℝ≥0∞) = ENNReal.ofReal (p : ℝ) := ENNReal.ofReal_coe_nnreal.symm
    rw [h_eq, lpNorm_ofReal d hp_pos]
    have hterm : |x i| ^ (p : ℝ) ≤ ∑ j : Fin d, |x j| ^ (p : ℝ) :=
      Finset.single_le_sum (fun j _ => Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ i)
    calc |x i| = (|x i| ^ (p : ℝ)) ^ (1 / (p : ℝ)) := by
          rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      _ ≤ (∑ j : Fin d, |x j| ^ (p : ℝ)) ^ (1 / (p : ℝ)) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hterm (one_div_nonneg.mpr hp_pos.le)

theorem lpNorm_eq_zero_iff {d : ℕ} {p : ℝ≥0∞} (hp : 0 < p) (x : Fin d → ℝ) :
    lpNorm d p x = 0 ↔ x = 0 := by
  refine ⟨fun h => funext fun i => ?_, fun h => h ▸ lpNorm_zero d p⟩
  have hle : |x i| ≤ 0 := h ▸ abs_le_lpNorm hp x i
  exact abs_nonpos_iff.mp hle

theorem lpNorm_top_le_iff {d : ℕ} {r : ℝ} (hr : 0 ≤ r) (x : Fin d → ℝ) :
    lpNorm d ⊤ x ≤ r ↔ ∀ i, |x i| ≤ r := by
  refine ⟨fun h i => (abs_le_lpNorm (by simp) x i).trans h, fun h => ?_⟩
  rw [lpNorm_top]
  split_ifs with hd
  · exact hr
  · have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
    exact ciSup_le h

theorem lpNorm_ofReal_le_iff {d : ℕ} {q r : ℝ} (hq : 0 < q) (hr : 0 ≤ r) (x : Fin d → ℝ) :
    lpNorm d (ENNReal.ofReal q) x ≤ r ↔ ∑ i : Fin d, |x i| ^ q ≤ r ^ q := by
  rw [lpNorm_ofReal d hq]
  have hsum : 0 ≤ ∑ i : Fin d, |x i| ^ q :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _
  refine ⟨fun h => ?_, fun h => ?_⟩
  · calc ∑ i : Fin d, |x i| ^ q = ((∑ i : Fin d, |x i| ^ q) ^ (1 / q)) ^ q := by
          rw [← Real.rpow_mul hsum, one_div_mul_cancel hq.ne', Real.rpow_one]
      _ ≤ r ^ q := Real.rpow_le_rpow (Real.rpow_nonneg hsum _) h hq.le
  · calc (∑ i : Fin d, |x i| ^ q) ^ (1 / q) ≤ (r ^ q) ^ (1 / q) :=
          Real.rpow_le_rpow hsum h (one_div_nonneg.mpr hq.le)
      _ = r := by rw [← Real.rpow_mul hr, mul_one_div_cancel hq.ne', Real.rpow_one]

/-- Monotonicity of $L_p$ norms in $p$: for $0 < q \le p \le \infty$, $\|x\|_p \le \|x\|_q$. -/
theorem lpNorm_anti_of_pos {d : ℕ} {q : ℝ} {p : ℝ≥0∞} (hq : 0 < q) (hqp : ENNReal.ofReal q ≤ p)
    (x : Fin d → ℝ) : lpNorm d p x ≤ lpNorm d (ENNReal.ofReal q) x := by
  set M := lpNorm d (ENNReal.ofReal q) x
  have hM_nonneg : 0 ≤ M := lpNorm_nonneg d _ x
  have hq_pos : 0 < ENNReal.ofReal q := ENNReal.ofReal_pos.mpr hq
  cases p with
  | top =>
    rw [lpNorm_top_le_iff hM_nonneg]
    exact fun i => abs_le_lpNorm hq_pos x i
  | coe p =>
    have hp_pos_enn : 0 < (p : ℝ≥0∞) := lt_of_lt_of_le hq_pos hqp
    have hp_ne : p ≠ 0 := fun h0 => hp_pos_enn.ne' (congrArg _ h0)
    have hp_pos : 0 < (p : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hp_ne)
    have hqp_real : q ≤ (p : ℝ) := by
      have := ENNReal.toReal_mono ENNReal.coe_ne_top hqp
      rwa [ENNReal.toReal_ofReal hq.le] at this
    have hp_eq : (p : ℝ≥0∞) = ENNReal.ofReal (p : ℝ) := ENNReal.ofReal_coe_nnreal.symm
    rw [hp_eq, lpNorm_ofReal_le_iff hp_pos hM_nonneg]
    rcases eq_or_lt_of_le hM_nonneg with hM0 | hM_pos
    · have hx0 : x = 0 := (lpNorm_eq_zero_iff hq_pos x).mp hM0.symm
      rw [hx0, ← hM0]
      simp [Real.zero_rpow hp_pos.ne']
    · have h_unit : ∑ i : Fin d, (|x i| / M) ^ q = 1 := by
        simp_rw [Real.div_rpow (abs_nonneg _) hM_nonneg, ← Finset.sum_div]
        rw [div_eq_one_iff_eq (Real.rpow_pos_of_pos hM_pos q).ne']
        have hM_eq : M ^ q = ∑ i : Fin d, |x i| ^ q := by
          dsimp [M]
          rw [lpNorm_ofReal d hq, ← Real.rpow_mul (Finset.sum_nonneg fun i _ =>
            Real.rpow_nonneg (abs_nonneg _) _), one_div_mul_cancel hq.ne', Real.rpow_one]
        exact hM_eq.symm
      have h_le_one : ∑ i : Fin d, (|x i| / M) ^ (p : ℝ) ≤ 1 := by
        rw [← h_unit]
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hxi : x i = 0
        · simp [hxi, Real.zero_rpow hp_pos.ne', Real.zero_rpow hq.ne']
        · have h_base_pos : 0 < |x i| / M := div_pos (abs_pos.mpr hxi) hM_pos
          have h_base_le_one : |x i| / M ≤ 1 :=
            (div_le_one hM_pos).mpr (abs_le_lpNorm hq_pos x i)
          exact Real.rpow_le_rpow_of_exponent_ge h_base_pos h_base_le_one hqp_real
      have h_mul := mul_le_mul_of_nonneg_right h_le_one (Real.rpow_nonneg hM_nonneg (p : ℝ))
      simp_rw [Finset.sum_mul, Real.div_rpow (abs_nonneg _) hM_nonneg,
        div_mul_cancel₀ _ (Real.rpow_pos_of_pos hM_pos (p : ℝ)).ne', one_mul] at h_mul
      exact h_mul

theorem lpNorm_sign_invariant (d : ℕ) (p : ℝ≥0∞) (s : Fin d → Bool) (x : Fin d → ℝ) :
    lpNorm d p (fun i => if s i then x i else -x i) = lpNorm d p x := by
  have habs : ∀ i, |if s i then x i else -x i| = |x i| := fun i => by
    cases s i <;> simp
  rw [lpNorm_def, lpNorm_def]
  simp_rw [habs]

theorem continuous_lpNorm (d : ℕ) (p : ℝ≥0∞) : Continuous (lpNorm d p) := by
  unfold lpNorm
  split_ifs with htop hd hp0
  · exact continuous_const
  · have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
    have hsup : (fun x : Fin d → ℝ => ⨆ i, |x i|) =
        fun x => Finset.univ.sup' Finset.univ_nonempty (fun i => |x i|) := by
      ext x
      exact (Finset.sup'_univ_eq_ciSup (fun i => |x i|)).symm
    rw [hsup]
    exact Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ =>
      continuous_abs.comp (continuous_apply i)
  · exact continuous_const
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 htop
    refine Continuous.rpow_const ?_ (fun _ => Or.inr (one_div_nonneg.mpr hp_pos.le))
    have hterm : ∀ i : Fin d, Continuous (fun x : Fin d → ℝ => |x i| ^ p.toReal) := fun i =>
      (continuous_abs.comp (continuous_apply i)).rpow_const (fun _ => Or.inr hp_pos.le)
    fun_prop

theorem measurable_lpNorm (d : ℕ) (p : ℝ≥0∞) : Measurable (lpNorm d p) :=
  (continuous_lpNorm d p).measurable

/-- Closed $L_p$-ball $\mathcal{B}_p^d(w, r) = \{x \in \mathbb{R}^d : \|x - w\|_p \le r\}$. -/
@[expose] def lpBall (d : ℕ) (p : ℝ≥0∞) (w : Fin d → ℝ) (r : ℝ) : Set (Fin d → ℝ) :=
  {x | lpNorm d p (x - w) ≤ r}

theorem lpBall_def (d : ℕ) (p : ℝ≥0∞) (w : Fin d → ℝ) (r : ℝ) :
    lpBall d p w r = {x | lpNorm d p (x - w) ≤ r} :=
  rfl

@[simp]
theorem mem_lpBall_iff {d : ℕ} {p : ℝ≥0∞} {w x : Fin d → ℝ} {r : ℝ} :
    x ∈ lpBall d p w r ↔ lpNorm d p (x - w) ≤ r :=
  Iff.rfl

theorem self_mem_lpBall {d : ℕ} {p : ℝ≥0∞} {w : Fin d → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    w ∈ lpBall d p w r := by
  simp [hr]

theorem neg_mem_lpBall_zero {d : ℕ} {p : ℝ≥0∞} {x : Fin d → ℝ} {r : ℝ} (hx : x ∈ lpBall d p 0 r) :
    -x ∈ lpBall d p 0 r := by
  simpa using hx

theorem measurableSet_lpBall (d : ℕ) (p : ℝ≥0∞) (w : Fin d → ℝ) (r : ℝ) :
    MeasurableSet (lpBall d p w r) :=
  measurableSet_le ((measurable_lpNorm d p).comp (measurable_id.sub measurable_const))
    measurable_const

theorem isClosed_lpBall (d : ℕ) (p : ℝ≥0∞) (w : Fin d → ℝ) (r : ℝ) :
    IsClosed (lpBall d p w r) :=
  isClosed_le ((continuous_lpNorm d p).comp (continuous_id.sub continuous_const)) continuous_const

theorem lpBall_subset_Icc {d : ℕ} {p : ℝ≥0∞} (hp : 0 < p) (w : Fin d → ℝ) (r : ℝ) :
    lpBall d p w r ⊆ Set.Icc (fun i => w i - max r 0) (fun i => w i + max r 0) := by
  intro x hx
  simp only [mem_lpBall_iff] at hx
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have h1 := (abs_le.mp ((abs_le_lpNorm hp (x - w) i).trans (hx.trans (le_max_left r 0)))).1
    dsimp [Pi.sub_apply] at h1
    linarith
  · have h2 := (abs_le.mp ((abs_le_lpNorm hp (x - w) i).trans (hx.trans (le_max_left r 0)))).2
    dsimp [Pi.sub_apply] at h2
    linarith

theorem isCompact_lpBall {d : ℕ} {p : ℝ≥0∞} (hp : 0 < p) (w : Fin d → ℝ) (r : ℝ) :
    IsCompact (lpBall d p w r) :=
  isCompact_Icc.of_isClosed_subset (isClosed_lpBall d p w r) (lpBall_subset_Icc hp w r)

/-- For $0 < q \le p \le \infty$, $\mathcal{B}_q^d(w, r) \subseteq \mathcal{B}_p^d(w, r)$. -/
theorem lpBall_subset_lpBall_of_le {d : ℕ} {q : ℝ} {p : ℝ≥0∞} (hq : 0 < q)
    (hqp : ENNReal.ofReal q ≤ p) (w : Fin d → ℝ) (r : ℝ) :
    lpBall d (ENNReal.ofReal q) w r ⊆ lpBall d p w r :=
  fun x hx => (lpNorm_anti_of_pos hq hqp (x - w)).trans hx

/-- Canonical `PiLp` norm bridge for finite exponents $1 \le q < \infty$. -/
theorem lpNorm_of_one_le_toLp (d : ℕ) {q : ℝ} (hq : 1 ≤ q) (x : Fin d → ℝ) :
    lpNorm d (ENNReal.ofReal q) x =
      ‖(WithLp.toLp (ENNReal.ofReal q) x : PiLp (ENNReal.ofReal q) (fun _ : Fin d => ℝ))‖ := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hp_one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    simpa using ENNReal.ofReal_le_ofReal hq
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨hp_one⟩
  rw [lpNorm_ofReal d hq_pos, PiLp.norm_eq_sum]
  · simp [ENNReal.toReal_ofReal hq_pos.le, Real.norm_eq_abs]
  · simp [ENNReal.toReal_ofReal hq_pos.le, hq_pos]

/-- Canonical `PiLp ⊤` norm bridge for $p = \infty$. -/
theorem lpNorm_top_toLp (d : ℕ) (x : Fin d → ℝ) :
    lpNorm d ⊤ x = ‖(WithLp.toLp ⊤ x : PiLp ⊤ (fun _ : Fin d => ℝ))‖ := by
  rw [lpNorm_top, PiLp.norm_eq_ciSup]
  split_ifs with hd
  · subst hd
    have : IsEmpty (Fin 0) := inferInstance
    simp
  · simp [Real.norm_eq_abs]

/-- Canonical `EuclideanSpace ℝ (Fin d)` norm bridge for $p = 2$. -/
theorem lpNorm_two_toEuclideanSpace (d : ℕ) (x : Fin d → ℝ) :
    lpNorm d 2 x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ := by
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [h2, lpNorm_of_one_le_toLp d one_le_two x]

/-- Membership in `lpBall d 2 w r` coincides with membership in `Metric.closedBall` in
`EuclideanSpace ℝ (Fin d)`. -/
theorem mem_lpBall_two_iff_mem_closedBall (d : ℕ) (w x : Fin d → ℝ) (r : ℝ) :
    x ∈ lpBall d 2 w r ↔
      (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) ∈ Metric.closedBall (WithLp.toLp 2 w) r := by
  rw [mem_lpBall_iff, lpNorm_two_toEuclideanSpace, Metric.mem_closedBall, dist_eq_norm]
  rfl

/-- Lebesgue volume $V_p(d, r)$ of the $L_p$-ball $\mathcal{B}_p^d(0, r)$. -/
@[expose] noncomputable def lpBallVolume (d : ℕ) (p : ℝ≥0∞) (r : ℝ) : ℝ :=
  (volume (lpBall d p 0 r)).toReal

theorem lpBallVolume_def (d : ℕ) (p : ℝ≥0∞) (r : ℝ) :
    lpBallVolume d p r = (volume (lpBall d p 0 r)).toReal :=
  rfl

theorem lpBallVolume_nonneg (d : ℕ) (p : ℝ≥0∞) (r : ℝ) : 0 ≤ lpBallVolume d p r :=
  ENNReal.toReal_nonneg

theorem lpBall_volume_lt_top {d : ℕ} {p : ℝ≥0∞} (hp : 0 < p) (w : Fin d → ℝ) (r : ℝ) :
    volume (lpBall d p w r) < ⊤ :=
  lt_of_le_of_lt (measure_mono (lpBall_subset_Icc hp w r)) (isCompact_Icc.measure_lt_top)

theorem lpBall_volume_eq_ofReal {d : ℕ} {p : ℝ≥0∞} (hp : 0 < p) (w : Fin d → ℝ) (r : ℝ) :
    volume (lpBall d p w r) = ENNReal.ofReal (lpBallVolume d p r) := by
  have h_pre : (fun x => x - w) ⁻¹' lpBall d p 0 r = lpBall d p w r := by
    ext x
    simp [lpBall_def]
  rw [← h_pre, (measurePreserving_sub_right volume w).measure_preimage
    (measurableSet_lpBall d p 0 r).nullMeasurableSet, lpBallVolume_def,
    ENNReal.ofReal_toReal (lpBall_volume_lt_top hp 0 r).ne]

/-- Closed-form $L_2$-ball volume: $V_2(d, r) = \frac{\pi^{d/2}}{\Gamma(d/2 + 1)} r^d$ for
$d \ge 1$ and $r \ge 0$. -/
theorem lpBallVolume_two_eq {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 ≤ r) :
    lpBallVolume d 2 r = Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1) * r ^ d := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  have hset : lpBall d 2 0 r = {x : Fin d → ℝ | (∑ i, |x i| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤ r} := by
    rw [lpBall_def]
    ext x
    simp only [mem_ofPred_eq, sub_zero, h2, lpNorm_ofReal d zero_lt_two]
  rw [lpBallVolume_def, hset, MeasureTheory.volume_sum_rpow_le (Fin d) (le_of_lt one_lt_two) r,
    Fintype.card_fin]
  have hg_half : 2 * Real.Gamma (1 / (2 : ℝ) + 1) = Real.sqrt Real.pi := by
    have h1 : (1 / (2 : ℝ) + 1 : ℝ) = 1 / 2 + 1 := rfl
    rw [h1, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have hpow_sqrt : (Real.sqrt Real.pi) ^ d = Real.pi ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    ring_nf
  have hnonneg : 0 ≤ (2 * Real.Gamma (1 / (2 : ℝ) + 1)) ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := by
    rw [hg_half, hpow_sqrt]
    positivity
  rw [ENNReal.toReal_mul, ← ENNReal.ofReal_pow hr, ENNReal.toReal_ofReal (pow_nonneg hr d),
    ENNReal.toReal_ofReal hnonneg, hg_half, hpow_sqrt, mul_comm]

/-- Closed-form $L_1$-ball volume: $V_1(d, r) = \frac{(2r)^d}{d!}$ for $d \ge 1$ and $r \ge 0$. -/
theorem lpBallVolume_one_eq {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 ≤ r) :
    lpBallVolume d 1 r = (2 * r) ^ d / (d.factorial : ℝ) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by simp
  have hset : lpBall d 1 0 r = {x : Fin d → ℝ | (∑ i, |x i| ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) ≤ r} := by
    rw [lpBall_def]
    ext x
    simp only [mem_ofPred_eq, sub_zero, h1, lpNorm_ofReal d zero_lt_one]
  rw [lpBallVolume_def, hset, MeasureTheory.volume_sum_rpow_le (Fin d) le_rfl r, Fintype.card_fin]
  have hg_two : 2 * Real.Gamma (1 / (1 : ℝ) + 1) = 2 := by
    have h11 : (1 / (1 : ℝ) + 1 : ℝ) = (1 : ℕ) + 1 := by norm_num
    rw [h11, Real.Gamma_nat_eq_factorial]
    norm_num
  have hg_fac : Real.Gamma ((d : ℝ) / 1 + 1) = (d.factorial : ℝ) := by
    rw [div_one, Real.Gamma_nat_eq_factorial]
  have hnonneg : 0 ≤ (2 * Real.Gamma (1 / (1 : ℝ) + 1)) ^ d / Real.Gamma ((d : ℝ) / 1 + 1) := by
    rw [hg_two, hg_fac]
    positivity
  rw [ENNReal.toReal_mul, ← ENNReal.ofReal_pow hr, ENNReal.toReal_ofReal (pow_nonneg hr d),
    ENNReal.toReal_ofReal hnonneg, hg_two, hg_fac, mul_comm, div_mul_eq_mul_div, ← mul_pow]

/-- Closed-form $L_\infty$-ball volume: $V_\infty(d, r) = (2r)^d$ for $r \ge 0$. -/
theorem lpBallVolume_top_eq (d : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    lpBallVolume d ⊤ r = (2 * r) ^ d := by
  have hset : lpBall d ⊤ 0 r = Set.Icc (fun _ : Fin d => -r) (fun _ : Fin d => r) := by
    ext x
    simp only [lpBall_def, mem_ofPred_eq, sub_zero, lpNorm_top_le_iff hr, abs_le, mem_Icc]
    exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun ⟨h1, h2⟩ i => ⟨h1 i, h2 i⟩⟩
  have hpi : volume (Set.Icc (fun _ : Fin d => -r) (fun _ : Fin d => r)) =
      ENNReal.ofReal (2 * r) ^ d := by
    have hset_pi : Set.Icc (fun _ : Fin d => -r) (fun _ : Fin d => r) =
        Set.pi Set.univ (fun _ : Fin d => Set.Icc (-r) r) := by
      ext x
      simp
    have hpi_eq : (volume : Measure (Fin d → ℝ)) =
        Measure.pi (fun _ : Fin d => (volume : Measure ℝ)) := volume_pi.symm
    rw [hset_pi, hpi_eq, Measure.pi_pi]
    simp [Real.volume_Icc, sub_neg_eq_add, ← two_mul]
  rw [lpBallVolume_def, hset, hpi, ← ENNReal.ofReal_pow (mul_nonneg zero_le_two hr),
    ENNReal.toReal_ofReal (pow_nonneg (mul_nonneg zero_le_two hr) d)]

/-! ### 2. Positive Octant and Leakage-Ball Functionals -/

/-- The positive octant $A_d = \{w \in \mathbb{R}^d : \forall i, w_i \ge 0\}$. -/
@[expose] def positiveOctant (d : ℕ) : Set (Fin d → ℝ) :=
  {w | ∀ i, 0 ≤ w i}

theorem positiveOctant_def (d : ℕ) : positiveOctant d = {w | ∀ i, 0 ≤ w i} :=
  rfl

@[simp]
theorem mem_positiveOctant_iff {d : ℕ} {w : Fin d → ℝ} :
    w ∈ positiveOctant d ↔ ∀ i, 0 ≤ w i :=
  Iff.rfl

theorem measurableSet_positiveOctant (d : ℕ) : MeasurableSet (positiveOctant d) := by
  have h : positiveOctant d = ⋂ i : Fin d, {w : Fin d → ℝ | 0 ≤ w i} := by
    ext w
    simp
  rw [h]
  exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)

/-- Extended-real outer-ball maximal-shift Lebesgue integral
$h_{\infty}(d, p, f, r) = \int_{\overline{\mathcal{B}_p^d}(0, r)}
\sup_{x \in \mathcal{B}_p^d(0, r)} f(w - x)\,dw \in \mathbb{R}_{\ge 0}^\infty$, avoiding Bochner
totalization when the outer supremum integral diverges. -/
@[expose] noncomputable def ennBallLeakageIntegral (d : ℕ) (p : ℝ≥0∞) (f : (Fin d → ℝ) → ℝ)
    (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ w in (lpBall d p 0 r)ᶜ, ENNReal.ofReal (⨆ x : lpBall d p 0 r, f (w - x.1))

theorem ennBallLeakageIntegral_def (d : ℕ) (p : ℝ≥0∞) (f : (Fin d → ℝ) → ℝ) (r : ℝ) :
    ennBallLeakageIntegral d p f r =
      ∫⁻ w in (lpBall d p 0 r)ᶜ, ENNReal.ofReal (⨆ x : lpBall d p 0 r, f (w - x.1)) :=
  rfl

/-- The outer-ball maximal-shift integral
$h(d, p, f, r) = \int_{\overline{\mathcal{B}_p^d}(0, r)} \sup_{x \in \mathcal{B}_p^d(0, r)}
f(w - x)\,dw$. -/
@[expose] noncomputable def ballLeakageIntegral (d : ℕ) (p : ℝ≥0∞) (f : (Fin d → ℝ) → ℝ)
    (r : ℝ) : ℝ :=
  ∫ w in (lpBall d p 0 r)ᶜ, ⨆ x : lpBall d p 0 r, f (w - x.1)

theorem ballLeakageIntegral_def (d : ℕ) (p : ℝ≥0∞) (f : (Fin d → ℝ) → ℝ) (r : ℝ) :
    ballLeakageIntegral d p f r = ∫ w in (lpBall d p 0 r)ᶜ, ⨆ x : lpBall d p 0 r, f (w - x.1) :=
  rfl

theorem ennBallLeakageIntegral_eq_ofReal_ballLeakageIntegral {d : ℕ} {p : ℝ≥0∞}
    {f : (Fin d → ℝ) → ℝ} {r : ℝ}
    (hnonneg : ∀ w ∈ (lpBall d p 0 r)ᶜ, 0 ≤ ⨆ x : lpBall d p 0 r, f (w - x.1))
    (hint : IntegrableOn (fun w => ⨆ x : lpBall d p 0 r, f (w - x.1)) (lpBall d p 0 r)ᶜ volume) :
    ennBallLeakageIntegral d p f r = ENNReal.ofReal (ballLeakageIntegral d p f r) := by
  rw [ennBallLeakageIntegral_def, ballLeakageIntegral_def,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem
      (measurableSet_lpBall d p 0 r).compl hnonneg)]

/-- The positive-octant outer-ball maximal-shift integral
$h_+(d, p, f, r) = \int_{\overline{\mathcal{B}_p^d}(0, r) \cap A_d}
\sup_{x \in \mathcal{B}_p^d(0, r)} f(w - x)\,dw$. -/
@[expose] noncomputable def posOctantBallLeakageIntegral (d : ℕ) (p : ℝ≥0∞) (f : (Fin d → ℝ) → ℝ)
    (r : ℝ) : ℝ :=
  ∫ w in (lpBall d p 0 r)ᶜ ∩ positiveOctant d, ⨆ x : lpBall d p 0 r, f (w - x.1)

theorem posOctantBallLeakageIntegral_def (d : ℕ) (p : ℝ≥0∞) (f : (Fin d → ℝ) → ℝ) (r : ℝ) :
    posOctantBallLeakageIntegral d p f r =
      ∫ w in (lpBall d p 0 r)ᶜ ∩ positiveOctant d, ⨆ x : lpBall d p 0 r, f (w - x.1) :=
  rfl

/-- Coordinatewise sign invariance of a function on `Fin d → ℝ`. -/
@[expose] def IsCoordSignInvariant {d : ℕ} (f : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ (s : Fin d → Bool) (w : Fin d → ℝ), f (fun i => if s i then w i else -w i) = f w

theorem isCoordSignInvariant_def {d : ℕ} (f : (Fin d → ℝ) → ℝ) :
    IsCoordSignInvariant f ↔
      ∀ (s : Fin d → Bool) (w : Fin d → ℝ), f (fun i => if s i then w i else -w i) = f w :=
  Iff.rfl

/-- Attainment of the global maximum at `0`. -/
@[expose] def IsMaximizedAtZero {d : ℕ} (f : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ x, f x ≤ f 0

theorem isMaximizedAtZero_def {d : ℕ} (f : (Fin d → ℝ) → ℝ) :
    IsMaximizedAtZero f ↔ ∀ x, f x ≤ f 0 :=
  Iff.rfl

private def reflectSign {d : ℕ} (s : Fin d → Bool) (w : Fin d → ℝ) : Fin d → ℝ :=
  fun i => if s i then w i else -w i

private lemma reflectSign_involutive {d : ℕ} (s : Fin d → Bool) :
    Function.Involutive (reflectSign s) := by
  intro w
  ext i
  dsimp [reflectSign]
  cases s i <;> simp

private lemma reflectSign_sub {d : ℕ} (s : Fin d → Bool) (w x : Fin d → ℝ) :
    reflectSign s (w - x) = reflectSign s w - reflectSign s x := by
  ext i
  dsimp [reflectSign]
  cases s i <;> simp [sub_eq_add_neg, add_comm]

private lemma measurable_reflectSign {d : ℕ} (s : Fin d → Bool) :
    Measurable (reflectSign s) := by
  refine Measurable.of_eval fun i => ?_
  dsimp [reflectSign]
  cases s i
  · exact (measurable_pi_apply i).neg
  · exact measurable_pi_apply i

private lemma measurePreserving_reflectSign {d : ℕ} (s : Fin d → Bool) :
    MeasurePreserving (reflectSign s) volume volume := by
  let fi : Fin d → ℝ → ℝ := fun i t => if s i then t else -t
  change MeasurePreserving (fun (a : Fin d → ℝ) (i : Fin d) => fi i (a i)) volume volume
  refine volume_preserving_pi fun i => ?_
  dsimp [fi]
  cases s i
  · exact Measure.measurePreserving_neg (volume : Measure ℝ)
  · exact MeasurePreserving.id (volume : Measure ℝ)

private lemma reflectSign_mem_lpBall_iff {d : ℕ} {p : ℝ≥0∞} {r : ℝ} (s : Fin d → Bool)
    (x : Fin d → ℝ) : reflectSign s x ∈ lpBall d p 0 r ↔ x ∈ lpBall d p 0 r := by
  simp only [mem_lpBall_iff, sub_zero]
  have h := lpNorm_sign_invariant d p s x
  change lpNorm d p (fun i => if s i then x i else -x i) ≤ r ↔ lpNorm d p x ≤ r
  rw [h]

private lemma reflectSign_ballSup {d : ℕ} {p : ℝ≥0∞} {f : (Fin d → ℝ) → ℝ} {r : ℝ}
    (hf : IsCoordSignInvariant f) (s : Fin d → Bool) (w : Fin d → ℝ) :
    (⨆ x : lpBall d p 0 r, f (reflectSign s w - x.1)) =
      ⨆ x : lpBall d p 0 r, f (w - x.1) := by
  let e : lpBall d p 0 r ≃ lpBall d p 0 r :=
    { toFun := fun x => ⟨reflectSign s x.1, (reflectSign_mem_lpBall_iff s x.1).mpr x.2⟩
      invFun := fun x => ⟨reflectSign s x.1, (reflectSign_mem_lpBall_iff s x.1).mpr x.2⟩
      left_inv := fun x => Subtype.ext (reflectSign_involutive s x.1)
      right_inv := fun x => Subtype.ext (reflectSign_involutive s x.1) }
  refine Equiv.iSup_congr e fun x => ?_
  dsimp [e]
  have h_inv : f (reflectSign s (w - reflectSign s x.1)) = f (w - reflectSign s x.1) :=
    hf s (w - reflectSign s x.1)
  rw [← h_inv, reflectSign_sub, reflectSign_involutive]

/-- Octant symmetry: when $f$ is invariant under coordinate sign flips and the outer-ball
supremum is integrable on $\overline{\mathcal{B}_p^d}(0, r)$,
$h(d, p, f, r) = 2^d h_+(d, p, f, r)$. -/
theorem ballLeakageIntegral_eq_two_pow_mul_posOctant (d : ℕ) (p : ℝ≥0∞)
    {f : (Fin d → ℝ) → ℝ} (r : ℝ) (hf_sym : IsCoordSignInvariant f)
    (hf_int : IntegrableOn (fun w => ⨆ x : lpBall d p 0 r, f (w - x.1))
      (lpBall d p 0 r)ᶜ volume) :
    ballLeakageIntegral d p f r = (2 : ℝ) ^ d * posOctantBallLeakageIntegral d p f r := by
  let g : (Fin d → ℝ) → ℝ := fun w => ⨆ x : lpBall d p 0 r, f (w - x.1)
  let strictPosOct : Set (Fin d → ℝ) := {w | ∀ i, 0 < w i}
  let strictOct : (Fin d → Bool) → Set (Fin d → ℝ) := fun s =>
    (lpBall d p 0 r)ᶜ ∩ reflectSign s ⁻¹' strictPosOct
  let nullHyps : Set (Fin d → ℝ) := ⋃ i : Fin d, {w : Fin d → ℝ | w i = 0}
  have h_null : volume nullHyps = 0 := by
    rw [measure_iUnion_null_iff]
    intro i
    have hpre : {w : Fin d → ℝ | w i = 0} =
        Set.pi Set.univ (fun j : Fin d => if j = i then ({0} : Set ℝ) else Set.univ) := by
      ext w
      simp only [mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
      constructor
      · intro hw j
        split_ifs with hj
        · subst hj; exact hw
        · trivial
      · intro h
        simpa using h i
    have hpi_eq : (volume : Measure (Fin d → ℝ)) =
        Measure.pi (fun _ : Fin d => (volume : Measure ℝ)) := volume_pi.symm
    rw [hpre, hpi_eq, Measure.pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have h_strictPos_meas : MeasurableSet strictPosOct := by
    have h : strictPosOct = ⋂ i : Fin d, {w : Fin d → ℝ | 0 < w i} := by
      ext w; simp [strictPosOct]
    rw [h]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
  have h_oct_meas : ∀ s : Fin d → Bool, MeasurableSet (strictOct s) := fun s =>
    (measurableSet_lpBall d p 0 r).compl.inter
      (h_strictPos_meas.preimage (measurable_reflectSign s))
  have h_oct_disj : Pairwise fun s₁ s₂ => Disjoint (strictOct s₁) (strictOct s₂) := by
    intro s₁ s₂ hne
    rw [Set.disjoint_left]
    intro w ⟨_, hw1⟩ ⟨_, hw2⟩
    obtain ⟨i, hi⟩ : ∃ i, s₁ i ≠ s₂ i := Function.ne_iff.mp hne
    have h1 := hw1 i
    have h2 := hw2 i
    dsimp [reflectSign] at h1 h2
    cases hs1 : s₁ i <;> cases hs2 : s₂ i <;> simp_all <;> linarith
  have h_oct_union : (⋃ s : Fin d → Bool, strictOct s) = (lpBall d p 0 r)ᶜ \ nullHyps := by
    ext w
    simp only [mem_iUnion, strictOct, strictPosOct, mem_inter_iff, mem_preimage, mem_ofPred_eq,
      reflectSign, mem_sdiff, nullHyps, not_exists]
    refine ⟨fun ⟨s, hw, hs⟩ => ⟨hw, fun i hwi => ?_⟩,
      fun ⟨hw, hne0⟩ => ⟨fun i => decide (0 < w i), hw, fun i => ?_⟩⟩
    · specialize hs i
      cases hsi : s i <;> simp_all
    · by_cases hwi : 0 < w i
      · simp [hwi]
      · have hneg : w i < 0 := lt_of_le_of_ne (not_lt.mp hwi) (hne0 i)
        simp [hwi, hneg]
  have h_full_ae : ((lpBall d p 0 r)ᶜ \ nullHyps : Set (Fin d → ℝ)) =ᵐ[volume]
      (lpBall d p 0 r)ᶜ :=
    sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right h_null)
  have h_pos_ae : ((lpBall d p 0 r)ᶜ ∩ strictPosOct : Set (Fin d → ℝ)) =ᵐ[volume]
      ((lpBall d p 0 r)ᶜ ∩ positiveOctant d : Set (Fin d → ℝ)) := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null ?_ h_null, measure_mono_null ?_ h_null⟩
    · intro w ⟨⟨hw_ball, hw1⟩, hw2⟩
      exact absurd ⟨hw_ball, fun i => le_of_lt (hw1 i)⟩ hw2
    · intro w ⟨⟨hw_ball, hw1⟩, hw2⟩
      simp only [strictPosOct, mem_inter_iff, mem_ofPred_eq, not_and_or, not_forall, not_lt] at hw2
      rcases hw2 with hnb | ⟨i, hwi⟩
      · exact absurd hw_ball hnb
      · exact mem_iUnion.mpr ⟨i, le_antisymm hwi (hw1 i)⟩
  have h_sum : ballLeakageIntegral d p f r = ∑ s : Fin d → Bool, ∫ w in strictOct s, g w := by
    rw [ballLeakageIntegral_def, ← setIntegral_congr_set h_full_ae, ← h_oct_union]
    exact integral_iUnion_fintype h_oct_meas h_oct_disj fun s =>
      hf_int.mono_set Set.inter_subset_left
  have h_each : ∀ s : Fin d → Bool,
      ∫ w in strictOct s, g w = posOctantBallLeakageIntegral d p f r := by
    intro s
    have hpre : reflectSign s ⁻¹' ((lpBall d p 0 r)ᶜ ∩ strictPosOct) = strictOct s := by
      ext w
      simp only [strictOct, mem_inter_iff, mem_preimage, mem_compl_iff, reflectSign_mem_lpBall_iff]
    have hemb : MeasurableEmbedding (reflectSign s) :=
      { injective := (reflectSign_involutive s).injective
        measurable := measurable_reflectSign s
        measurableSet_image' := fun U hU => by
          have himg : reflectSign s '' U = reflectSign s ⁻¹' U := by
            ext x
            exact ⟨fun ⟨y, hy, hyx⟩ => by
                rw [mem_preimage, ← hyx, reflectSign_involutive]
                exact hy,
              fun hx => ⟨reflectSign s x, hx, reflectSign_involutive s x⟩⟩
          rw [himg]
          exact hU.preimage (measurable_reflectSign s) }
    rw [posOctantBallLeakageIntegral_def, ← setIntegral_congr_set h_pos_ae,
      ← (measurePreserving_reflectSign s).setIntegral_preimage_emb hemb g
        ((lpBall d p 0 r)ᶜ ∩ strictPosOct), hpre]
    refine setIntegral_congr_fun (h_oct_meas s) fun w _ => ?_
    dsimp [g]
    exact (reflectSign_ballSup hf_sym s w).symm
  rw [h_sum]
  simp_rw [h_each, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- Pointwise monotonicity in $p$ of the ball supremum $\sup_{x \in \mathcal{B}_p^d(0, r)} f(w - x)$
when $f \ge 0$ is bounded above. -/
theorem ballSup_mono_p {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf_nonneg : ∀ y, 0 ≤ f y)
    (hf_bdd : ∃ M, ∀ y, f y ≤ M) {q : ℝ} {p : ℝ≥0∞} (hq : 0 < q) (hqp : ENNReal.ofReal q ≤ p)
    (r : ℝ) (w : Fin d → ℝ) :
    (⨆ x : lpBall d (ENNReal.ofReal q) 0 r, f (w - x.1)) ≤
      ⨆ x : lpBall d p 0 r, f (w - x.1) := by
  obtain ⟨M, hM⟩ := hf_bdd
  have hsub := lpBall_subset_lpBall_of_le hq hqp (0 : Fin d → ℝ) r
  by_cases hne : Nonempty (lpBall d (ENNReal.ofReal q) 0 r)
  · have hbdd_p : BddAbove (Set.range fun x : lpBall d p 0 r => f (w - x.1)) :=
      ⟨M, by rintro _ ⟨x, rfl⟩; exact hM _⟩
    refine ciSup_le fun x => ?_
    exact le_ciSup_of_le hbdd_p ⟨x.1, hsub x.2⟩ le_rfl
  · have : IsEmpty (lpBall d (ENNReal.ofReal q) 0 r) := not_nonempty_iff.mp hne
    rw [Real.iSup_of_isEmpty]
    by_cases hne_p : Nonempty (lpBall d p 0 r)
    · obtain ⟨x₀⟩ := hne_p
      have hbdd_p : BddAbove (Set.range fun x : lpBall d p 0 r => f (w - x.1)) :=
        ⟨M, by rintro _ ⟨x, rfl⟩; exact hM _⟩
      exact le_ciSup_of_le hbdd_p x₀ (hf_nonneg _)
    · have : IsEmpty (lpBall d p 0 r) := not_nonempty_iff.mp hne_p
      rw [Real.iSup_of_isEmpty]

/-- Decomposition of the full-space maximal-shift integral into the inner-ball volume term and
the outer-ball leakage integral `ballLeakageIntegral`. -/
theorem fullBallLeakageIntegral_eq {d : ℕ} {p : ℝ≥0∞} {f : (Fin d → ℝ) → ℝ} {r : ℝ}
    (_hp : 0 < p) (hr : 0 ≤ r) (hf0 : IsMaximizedAtZero f) (_hf_nonneg : ∀ y, 0 ≤ f y)
    (hf_int : Integrable (fun w => ⨆ x : lpBall d p 0 r, f (w - x.1)) volume) :
    ∫ w, (⨆ x : lpBall d p 0 r, f (w - x.1)) =
      f 0 * lpBallVolume d p r + ballLeakageIntegral d p f r := by
  have : Nonempty (lpBall d p 0 r) := ⟨⟨0, self_mem_lpBall hr⟩⟩
  let g : (Fin d → ℝ) → ℝ := fun w => ⨆ x : lpBall d p 0 r, f (w - x.1)
  have h_split := integral_add_compl (measurableSet_lpBall d p 0 r) hf_int
  have h_inner : ∫ w in lpBall d p 0 r, g w = f 0 * lpBallVolume d p r := by
    have h_const : ∀ w ∈ lpBall d p 0 r, g w = f 0 := by
      intro w hw
      have hbdd : BddAbove (Set.range fun x : lpBall d p 0 r => f (w - x.1)) :=
        ⟨f 0, by rintro _ ⟨x, rfl⟩; exact hf0 _⟩
      refine le_antisymm (ciSup_le fun x => hf0 _) ?_
      have h_att : f (w - (⟨w, hw⟩ : lpBall d p 0 r).1) = f 0 := by simp
      rw [← h_att]
      exact le_ciSup hbdd ⟨w, hw⟩
    rw [setIntegral_congr_fun (measurableSet_lpBall d p 0 r) h_const, setIntegral_const,
      Measure.real, lpBallVolume_def, smul_eq_mul, mul_comm]
  rw [← h_split, h_inner, ballLeakageIntegral_def]

/-- Monotonicity in $p$ of the upper-bound functional $f(0) V_p(d, r) + h(d, p, f, r)$:
for $0 < q \le p \le \infty$, the bound at $q$ is at most the bound at $p$. -/
theorem propGeneralBound_mono_p {d : ℕ} {f : (Fin d → ℝ) → ℝ} {q : ℝ} {p : ℝ≥0∞} {r : ℝ}
    (hq : 0 < q) (hqp : ENNReal.ofReal q ≤ p) (hr : 0 ≤ r) (hf0 : IsMaximizedAtZero f)
    (hf_nonneg : ∀ y, 0 ≤ f y)
    (hf_int_q : Integrable (fun w => ⨆ x : lpBall d (ENNReal.ofReal q) 0 r, f (w - x.1)) volume)
    (hf_int_p : Integrable (fun w => ⨆ x : lpBall d p 0 r, f (w - x.1)) volume) :
    f 0 * lpBallVolume d (ENNReal.ofReal q) r + ballLeakageIntegral d (ENNReal.ofReal q) f r ≤
      f 0 * lpBallVolume d p r + ballLeakageIntegral d p f r := by
  have hq_pos : 0 < ENNReal.ofReal q := ENNReal.ofReal_pos.mpr hq
  have hp_pos : 0 < p := lt_of_lt_of_le hq_pos hqp
  rw [← fullBallLeakageIntegral_eq hq_pos hr hf0 hf_nonneg hf_int_q,
    ← fullBallLeakageIntegral_eq hp_pos hr hf0 hf_nonneg hf_int_p]
  exact integral_mono hf_int_q hf_int_p (ballSup_mono_p hf_nonneg ⟨f 0, hf0⟩ hq hqp r)

/-! ### 3. Learning Setting, Risks, Noise Densities, and Noisy Iterative Algorithms -/

/-- True risk $L_{P_Z}(w) = \mathbb{E}_{P}[\ell(w, Z)]$. -/
@[expose] noncomputable def trueRisk {𝒵 : Type*} {d : ℕ} [MeasurableSpace 𝒵]
    (P : Measure 𝒵) (ℓ : (Fin d → ℝ) → 𝒵 → ℝ) (w : Fin d → ℝ) : ℝ :=
  ∫ z, ℓ w z ∂P

theorem trueRisk_def {𝒵 : Type*} {d : ℕ} [MeasurableSpace 𝒵]
    (P : Measure 𝒵) (ℓ : (Fin d → ℝ) → 𝒵 → ℝ) (w : Fin d → ℝ) :
    trueRisk P ℓ w = ∫ z, ℓ w z ∂P :=
  rfl

/-- Empirical risk $L_S(w) = \frac{1}{n} \sum_{i=1}^n \ell(w, Z_i)$. -/
@[expose] noncomputable def empiricalRisk {𝒵 : Type*} {d n : ℕ}
    (ℓ : (Fin d → ℝ) → 𝒵 → ℝ) (s : Fin n → 𝒵) (w : Fin d → ℝ) : ℝ :=
  ((n : ℝ))⁻¹ * ∑ i : Fin n, ℓ w (s i)

theorem empiricalRisk_def {𝒵 : Type*} {d n : ℕ}
    (ℓ : (Fin d → ℝ) → 𝒵 → ℝ) (s : Fin n → 𝒵) (w : Fin d → ℝ) :
    empiricalRisk ℓ s w = ((n : ℝ))⁻¹ * ∑ i : Fin n, ℓ w (s i) :=
  rfl

/-- Generalization error $\mathrm{gen\text{-}err}_P(w, S) = L_P(w) - L_S(w)$. -/
@[expose] noncomputable def generalizationError {𝒵 : Type*} {d n : ℕ} [MeasurableSpace 𝒵]
    (P : Measure 𝒵) (ℓ : (Fin d → ℝ) → 𝒵 → ℝ) (s : Fin n → 𝒵) (w : Fin d → ℝ) : ℝ :=
  trueRisk P ℓ w - empiricalRisk ℓ s w

theorem generalizationError_def {𝒵 : Type*} {d n : ℕ} [MeasurableSpace 𝒵]
    (P : Measure 𝒵) (ℓ : (Fin d → ℝ) → 𝒵 → ℝ) (s : Fin n → 𝒵) (w : Fin d → ℝ) :
    generalizationError P ℓ s w = trueRisk P ℓ w - empiricalRisk ℓ s w :=
  rfl

/-- Extended-real decomposition of the full-space maximal-shift Lebesgue integral into the
inner-ball mass `ENNReal.ofReal (f 0 * lpBallVolume d p r)` and `ennBallLeakageIntegral d p f r`,
requiring no global Bochner integrability guard. -/
theorem ennFullBallLeakageIntegral_eq {d : ℕ} {p : ℝ≥0∞} {f : (Fin d → ℝ) → ℝ} {r : ℝ}
    (_hp : 0 < p) (hr : 0 ≤ r) (hf0 : IsMaximizedAtZero f) (hf0_nonneg : 0 ≤ f 0) :
    (∫⁻ w, ENNReal.ofReal (⨆ x : lpBall d p 0 r, f (w - x.1))) =
      ENNReal.ofReal (f 0 * lpBallVolume d p r) + ennBallLeakageIntegral d p f r := by
  have : Nonempty (lpBall d p 0 r) := ⟨⟨0, self_mem_lpBall hr⟩⟩
  let g : (Fin d → ℝ) → ℝ := fun w => ⨆ x : lpBall d p 0 r, f (w - x.1)
  have h_split := lintegral_add_compl (μ := volume) (fun w => ENNReal.ofReal (g w))
    (measurableSet_lpBall d p 0 r)
  have h_inner : ∫⁻ w in lpBall d p 0 r, ENNReal.ofReal (g w) =
      ENNReal.ofReal (f 0 * lpBallVolume d p r) := by
    have h_const : ∀ w ∈ lpBall d p 0 r, ENNReal.ofReal (g w) = ENNReal.ofReal (f 0) := by
      intro w hw
      congr 1
      have hbdd : BddAbove (Set.range fun x : lpBall d p 0 r => f (w - x.1)) :=
        ⟨f 0, by rintro _ ⟨x, rfl⟩; exact hf0 _⟩
      refine le_antisymm (ciSup_le fun x => hf0 _) ?_
      have h_att : f (w - (⟨w, hw⟩ : lpBall d p 0 r).1) = f 0 := by simp
      rw [← h_att]
      exact le_ciSup hbdd ⟨w, hw⟩
    rw [setLIntegral_congr_fun (measurableSet_lpBall d p 0 r) h_const, setLIntegral_const,
      ENNReal.ofReal_mul hf0_nonneg, lpBallVolume_def,
      ENNReal.ofReal_toReal (lpBall_volume_lt_top _hp 0 r).ne, mul_comm]
  rw [← h_split, h_inner, ennBallLeakageIntegral_def]

/-- A normalized probability density function on `Fin d → ℝ` with respect to Lebesgue measure. -/
@[expose] def IsNormalizedDensity {d : ℕ} (f : (Fin d → ℝ) → ℝ) : Prop :=
  Measurable f ∧ (∀ x, 0 ≤ f x) ∧ ∫ x, f x = 1

theorem isNormalizedDensity_def {d : ℕ} (f : (Fin d → ℝ) → ℝ) :
    IsNormalizedDensity f ↔ Measurable f ∧ (∀ x, 0 ≤ f x) ∧ ∫ x, f x = 1 :=
  Iff.rfl

theorem IsNormalizedDensity.integrable {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : IsNormalizedDensity f) : Integrable f volume :=
  integrable_of_integral_eq_one hf.2.2

theorem IsNormalizedDensity.lintegral_ofReal_eq_one {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : IsNormalizedDensity f) : ∫⁻ x, ENNReal.ofReal (f x) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal hf.integrable (Filter.Eventually.of_forall hf.2.1),
    hf.2.2, ENNReal.ofReal_one]

/-- The $d$-dimensional isotropic Gaussian probability density with coordinate variance $\sigma^2$:
$f(x) = (2 \pi \sigma^2)^{-d/2} \exp\bigl(-\|x\|_2^2 / (2 \sigma^2)\bigr)$. -/
@[expose] noncomputable def isotropicGaussianDensity (d : ℕ) (σ : ℝ) (x : Fin d → ℝ) : ℝ :=
  (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-∑ i : Fin d, x i ^ 2 / (2 * σ ^ 2))

theorem isotropicGaussianDensity_def (d : ℕ) (σ : ℝ) (x : Fin d → ℝ) :
    isotropicGaussianDensity d σ x =
      (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-∑ i : Fin d, x i ^ 2 / (2 * σ ^ 2)) :=
  rfl

@[simp]
theorem isotropicGaussianDensity_apply (d : ℕ) (σ : ℝ) (x : Fin d → ℝ) :
    isotropicGaussianDensity d σ x =
      (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-∑ i : Fin d, x i ^ 2 / (2 * σ ^ 2)) :=
  rfl

theorem isotropicGaussianDensity_nonneg (d : ℕ) (σ : ℝ) (x : Fin d → ℝ) :
    0 ≤ isotropicGaussianDensity d σ x := by
  rw [isotropicGaussianDensity_def]
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_nonneg _)

theorem isotropicGaussianDensity_zero (d : ℕ) (σ : ℝ) :
    isotropicGaussianDensity d σ 0 = (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) := by
  simp

theorem isotropicGaussianDensity_zero_of_pos (d : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    isotropicGaussianDensity d σ 0 = ((2 * Real.pi * σ ^ 2) ^ ((d : ℝ) / 2))⁻¹ := by
  rw [isotropicGaussianDensity_zero, neg_div, Real.rpow_neg (by positivity)]

theorem isCoordSignInvariant_isotropicGaussianDensity (d : ℕ) (σ : ℝ) :
    IsCoordSignInvariant (isotropicGaussianDensity d σ) := by
  intro s w
  simp only [isotropicGaussianDensity_def]
  congr 3
  refine Finset.sum_congr rfl fun i _ => ?_
  cases s i <;> simp

theorem isMaximizedAtZero_isotropicGaussianDensity (d : ℕ) (σ : ℝ) :
    IsMaximizedAtZero (isotropicGaussianDensity d σ) := by
  intro x
  rw [isotropicGaussianDensity_def, isotropicGaussianDensity_zero]
  have hsum : 0 ≤ ∑ i : Fin d, x i ^ 2 / (2 * σ ^ 2) :=
    Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (by positivity)
  calc
    (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-∑ i : Fin d, x i ^ 2 / (2 * σ ^ 2))
      ≤ (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * Real.exp 0 :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_nonpos.mpr hsum))
          (Real.rpow_nonneg (by positivity) _)
    _ = (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) := by simp

/-- Product bridge between `isotropicGaussianDensity d σ` and Mathlib's `gaussianPDFReal 0 v`. -/
theorem isotropicGaussianDensity_eq_prod_gaussianPDFReal (d : ℕ) {σ : ℝ} (hσ : 0 < σ)
    (x : Fin d → ℝ) :
    isotropicGaussianDensity d σ x =
      ∏ i : Fin d, ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (σ ^ 2)) (x i) := by
  have hv : ((Real.toNNReal (σ ^ 2) : ℝ≥0) : ℝ) = σ ^ 2 :=
    Real.coe_toNNReal (σ ^ 2) (sq_nonneg σ)
  have h_fac : ∀ i : Fin d,
      ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (σ ^ 2)) (x i) =
        (2 * Real.pi * σ ^ 2) ^ (-(1 : ℝ) / 2) * Real.exp (-x i ^ 2 / (2 * σ ^ 2)) := by
    intro i
    rw [ProbabilityTheory.gaussianPDFReal_def]
    dsimp only
    rw [hv, sub_zero]
    congr 1
    · have hpos : 0 < 2 * Real.pi * σ ^ 2 := by positivity
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le]
      congr 1; ring
  simp_rw [h_fac]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, isotropicGaussianDensity_def]
  congr 1
  · symm
    rw [← Real.rpow_natCast ((2 * Real.pi * σ ^ 2) ^ (-(1 : ℝ) / 2)) d,
      ← Real.rpow_mul (by positivity)]
    congr 1; ring
  · congr 1
    simp_rw [neg_div, Finset.sum_neg_distrib]

theorem measurable_isotropicGaussianDensity (d : ℕ) (σ : ℝ) :
    Measurable (isotropicGaussianDensity d σ) := by
  have heq : isotropicGaussianDensity d σ =
      fun x => (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) *
        Real.exp (-∑ i : Fin d, x i ^ 2 / (2 * σ ^ 2)) :=
    funext (isotropicGaussianDensity_def d σ)
  rw [heq]
  refine measurable_const.mul (Real.continuous_exp.measurable.comp (Measurable.neg ?_))
  exact Finset.measurable_fun_sum Finset.univ fun i _ =>
    ((measurable_pi_apply i).pow_const 2).div_const (2 * σ ^ 2)

theorem isNormalizedDensity_isotropicGaussianDensity (d : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    IsNormalizedDensity (isotropicGaussianDensity d σ) := by
  refine ⟨measurable_isotropicGaussianDensity d σ, isotropicGaussianDensity_nonneg d σ, ?_⟩
  have h_prod : isotropicGaussianDensity d σ =
      fun x => ∏ i : Fin d, ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (σ ^ 2)) (x i) :=
    funext (isotropicGaussianDensity_eq_prod_gaussianPDFReal d hσ)
  have h_int1 : (∫ t : ℝ, ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (σ ^ 2)) t) = 1 := by
    have hv_ne : Real.toNNReal (σ ^ 2) ≠ 0 := by
      rw [ne_eq, Real.toNNReal_eq_zero]
      exact not_le.mpr (sq_pos_of_pos hσ)
    exact ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 hv_ne
  have hpi : (volume : Measure (Fin d → ℝ)) =
      Measure.pi (fun _ : Fin d => (volume : Measure ℝ)) := volume_pi.symm
  rw [h_prod, hpi,
    integral_fintype_prod_eq_pow (ι := Fin d)
      (ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (σ ^ 2))),
    h_int1, one_pow]

/-- One-dimensional symmetry around $0$ and non-increasing monotonicity on $[0, \infty)$. -/
@[expose] def IsSymmetricNonincreasing1D (f₀ : ℝ → ℝ) : Prop :=
  (∀ x, f₀ (-x) = f₀ x) ∧ AntitoneOn f₀ (Set.Ici 0)

theorem isSymmetricNonincreasing1D_def (f₀ : ℝ → ℝ) :
    IsSymmetricNonincreasing1D f₀ ↔ (∀ x, f₀ (-x) = f₀ x) ∧ AntitoneOn f₀ (Set.Ici 0) :=
  Iff.rfl

theorem IsSymmetricNonincreasing1D.le_zero {f₀ : ℝ → ℝ} (hf : IsSymmetricNonincreasing1D f₀)
    (x : ℝ) : f₀ x ≤ f₀ 0 := by
  have habs : f₀ x = f₀ |x| := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx, hf.1 x]
  rw [habs]
  exact hf.2 (Set.mem_Ici.mpr le_rfl) (abs_nonneg x) (abs_nonneg x)

/-- Product density $f(x) = \prod_{i=1}^d f_0(x_i)$ for i.i.d. coordinate noise. -/
@[expose] def productDensity (d : ℕ) (f₀ : ℝ → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, f₀ (x i)

theorem productDensity_def (d : ℕ) (f₀ : ℝ → ℝ) (x : Fin d → ℝ) :
    productDensity d f₀ x = ∏ i : Fin d, f₀ (x i) :=
  rfl

@[simp]
theorem productDensity_apply (d : ℕ) (f₀ : ℝ → ℝ) (x : Fin d → ℝ) :
    productDensity d f₀ x = ∏ i : Fin d, f₀ (x i) :=
  rfl

theorem productDensity_zero (d : ℕ) (f₀ : ℝ → ℝ) :
    productDensity d f₀ 0 = f₀ 0 ^ d := by
  simp

theorem isCoordSignInvariant_productDensity (d : ℕ) {f₀ : ℝ → ℝ}
    (hsym : ∀ x, f₀ (-x) = f₀ x) : IsCoordSignInvariant (productDensity d f₀) := by
  intro s w
  simp only [productDensity_def]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases s i <;> simp [hsym]

theorem isMaximizedAtZero_productDensity (d : ℕ) {f₀ : ℝ → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f₀ x) (hf_sym : IsSymmetricNonincreasing1D f₀) :
    IsMaximizedAtZero (productDensity d f₀) := by
  intro x
  simp only [productDensity_def]
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hf_sym.le_zero (x a)) ih
      (Finset.prod_nonneg fun i _ => hf_nonneg (x i))
      ((hf_nonneg (x a)).trans (hf_sym.le_zero (x a)))

theorem isNormalizedDensity_productDensity (d : ℕ) {f₀ : ℝ → ℝ}
    (hf_meas : Measurable f₀) (hf_nonneg : ∀ x, 0 ≤ f₀ x) (hf_int : ∫ x, f₀ x = 1) :
    IsNormalizedDensity (productDensity d f₀) := by
  refine ⟨Finset.measurable_fun_prod _ fun i _ => hf_meas.comp (measurable_pi_apply i),
    fun x => Finset.prod_nonneg fun i _ => hf_nonneg (x i), ?_⟩
  simp only [productDensity_def]
  have hpi_eq : (volume : Measure (Fin d → ℝ)) =
      Measure.pi (fun _ : Fin d => (volume : Measure ℝ)) := volume_pi.symm
  rw [hpi_eq, integral_fintype_prod_eq_pow (ι := Fin d) f₀, hf_int, one_pow]

/-- Prefix of iterates $W^k = (W_0, \ldots, W_k)$. -/
@[expose] def prefixIterates {Ω : Type*} {d T : ℕ}
    (W : Fin (T + 1) → Ω → (Fin d → ℝ)) (k : Fin (T + 1)) (ω : Ω) :
    Fin (k.1 + 1) → (Fin d → ℝ) :=
  fun i => W ⟨i.1, Nat.lt_of_lt_of_le i.2 k.2⟩ ω

@[simp]
theorem prefixIterates_apply {Ω : Type*} {d T : ℕ}
    (W : Fin (T + 1) → Ω → (Fin d → ℝ)) (k : Fin (T + 1)) (ω : Ω) (i : Fin (k.1 + 1)) :
    prefixIterates W k ω i = W ⟨i.1, Nat.lt_of_lt_of_le i.2 k.2⟩ ω :=
  rfl

theorem measurable_prefixIterates {Ω : Type*} {d T : ℕ} [MeasurableSpace Ω]
    {W : Fin (T + 1) → Ω → (Fin d → ℝ)} (hW : ∀ t, Measurable (W t)) (k : Fin (T + 1)) :
    Measurable (prefixIterates W k) :=
  Measurable.of_eval fun i : Fin (k.1 + 1) => hW ⟨i.1, Nat.lt_of_lt_of_le i.2 k.2⟩

/-- Prefix of mini-batches $Z^k = (Z_0, \ldots, Z_{k-1})$. -/
@[expose] def prefixBatches {Ω ℬ : Type*} {T : ℕ}
    (Z : Fin T → Ω → ℬ) (k : Fin (T + 1)) (ω : Ω) : Fin k.1 → ℬ :=
  fun i => Z ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_lt_succ k.2)⟩ ω

@[simp]
theorem prefixBatches_apply {Ω ℬ : Type*} {T : ℕ}
    (Z : Fin T → Ω → ℬ) (k : Fin (T + 1)) (ω : Ω) (i : Fin k.1) :
    prefixBatches Z k ω i = Z ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_lt_succ k.2)⟩ ω :=
  rfl

theorem measurable_prefixBatches {Ω ℬ : Type*} {T : ℕ} [MeasurableSpace Ω] [MeasurableSpace ℬ]
    {Z : Fin T → Ω → ℬ} (hZ : ∀ t, Measurable (Z t)) (k : Fin (T + 1)) :
    Measurable (prefixBatches Z k) :=
  Measurable.of_eval fun i : Fin k.1 => hZ ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_lt_succ k.2)⟩

/-- **Assumption 1 (Sampling)**: the mini-batch sampling strategy is agnostic to past
parameter vectors, i.e. $P(Z_{k+1} \mid Z^k, W^k, S) = P(Z_{k+1} \mid Z^k, S)$, expressed as
conditional independence of $Z_{k+1}$ and $W^k$ given $(Z^k, S)$. -/
@[expose] def Assumption1Sampling {Ω 𝒵 ℬ : Type*} {d T n : ℕ}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace 𝒵] [MeasurableSpace ℬ]
    (P : Measure Ω) [IsFiniteMeasure P]
    (S : Ω → (Fin n → 𝒵))
    (Z : Fin T → Ω → ℬ)
    (W : Fin (T + 1) → Ω → (Fin d → ℝ)) : Prop :=
  ∀ (k : ℕ) (hk : k + 1 < T)
    (hm : MeasurableSpace.comap
      (fun ω => (prefixBatches Z ⟨k + 1, Nat.lt_succ_of_lt hk⟩ ω, S ω)) inferInstance ≤
        ‹MeasurableSpace Ω›),
    CondIndepFun
      (MeasurableSpace.comap (fun ω => (prefixBatches Z ⟨k + 1, Nat.lt_succ_of_lt hk⟩ ω, S ω))
        inferInstance)
      hm (Z ⟨k + 1, hk⟩) (prefixIterates W ⟨k + 1, Nat.lt_succ_of_lt hk⟩) P

theorem assumption1Sampling_def {Ω 𝒵 ℬ : Type*} {d T n : ℕ}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace 𝒵] [MeasurableSpace ℬ]
    (P : Measure Ω) [IsFiniteMeasure P]
    (S : Ω → (Fin n → 𝒵))
    (Z : Fin T → Ω → ℬ)
    (W : Fin (T + 1) → Ω → (Fin d → ℝ)) :
    Assumption1Sampling P S Z W ↔
      ∀ (k : ℕ) (hk : k + 1 < T)
        (hm : MeasurableSpace.comap
          (fun ω => (prefixBatches Z ⟨k + 1, Nat.lt_succ_of_lt hk⟩ ω, S ω)) inferInstance ≤
            ‹MeasurableSpace Ω›),
        CondIndepFun
          (MeasurableSpace.comap (fun ω => (prefixBatches Z ⟨k + 1, Nat.lt_succ_of_lt hk⟩ ω, S ω))
            inferInstance)
          hm (Z ⟨k + 1, hk⟩) (prefixIterates W ⟨k + 1, Nat.lt_succ_of_lt hk⟩) P :=
  Iff.rfl

/-- **Assumption 2 ($L_p$-Boundedness)**: $\sup_{w, z} \|F(w, z)\|_p \le L$ with $0 \le L$. -/
@[expose] def Assumption2LpBounded {ℬ : Type*} (d : ℕ) (p : ℝ≥0∞)
    (F : (Fin d → ℝ) → ℬ → (Fin d → ℝ)) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ (w : Fin d → ℝ) (z : ℬ), lpNorm d p (F w z) ≤ L

theorem assumption2LpBounded_def {ℬ : Type*} (d : ℕ) (p : ℝ≥0∞)
    (F : (Fin d → ℝ) → ℬ → (Fin d → ℝ)) (L : ℝ) :
    Assumption2LpBounded d p F L ↔ 0 ≤ L ∧ ∀ (w : Fin d → ℝ) (z : ℬ), lpNorm d p (F w z) ≤ L :=
  Iff.rfl

theorem Assumption2LpBounded.mono_p {ℬ : Type*} {d : ℕ} {q : ℝ} {p : ℝ≥0∞}
    {F : (Fin d → ℝ) → ℬ → (Fin d → ℝ)} {L : ℝ} (hq : 0 < q) (hqp : ENNReal.ofReal q ≤ p)
    (hF : Assumption2LpBounded d (ENNReal.ofReal q) F L) :
    Assumption2LpBounded d p F L :=
  ⟨hF.1, fun w z => (lpNorm_anti_of_pos hq hqp (F w z)).trans (hF.2 w z)⟩

/-- A noisy iterative learning algorithm with dataset samples in $\mathcal{Z}$, mini-batches in
$\mathcal{B}$, update recurrence $W_{t+1} = g(W_t) - \eta_t F(W_t, Z_t) + \xi_t$, final output
$W_{\mathrm{out}} = \varphi(W^T)$, fresh absolutely continuous additive noise $\xi_t$ with pdf
$f_t$, parameter-agnostic sampling (Assumption 1), and $L_p$-bounded update directions
(Assumption 2). -/
structure NoisyIterativeAlgorithm (Ω 𝒵 ℬ : Type*) (d T n : ℕ)
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    [MeasurableSpace 𝒵] [StandardBorelSpace 𝒵] [Nonempty 𝒵]
    [MeasurableSpace ℬ] [StandardBorelSpace ℬ] [Nonempty ℬ] where
  /-- Training dataset $S = (S_1, \ldots, S_n) \in \mathcal{Z}^n$. -/
  S : Ω → (Fin n → 𝒵)
  measurable_S : Measurable S
  /-- Mini-batch sequence $(Z_0, \ldots, Z_{T-1})$ in $\mathcal{B}$ selected at each step. -/
  Z : Fin T → Ω → ℬ
  measurable_Z : ∀ t, Measurable (Z t)
  /-- Parameter iterate trajectory $(W_0, \ldots, W_T)$ in $\mathbb{R}^d$. -/
  W : Fin (T + 1) → Ω → (Fin d → ℝ)
  measurable_W : ∀ t, Measurable (W t)
  /-- Post-processing map $\varphi$ producing the final hypothesis from $(W_1, \ldots, W_T)$. -/
  φ : (Fin T → (Fin d → ℝ)) → (Fin d → ℝ)
  measurable_φ : Measurable φ
  /-- State transition map $g : \mathbb{R}^d \to \mathbb{R}^d$ applied to $W_t$. -/
  g : (Fin d → ℝ) → (Fin d → ℝ)
  measurable_g : Measurable g
  /-- Deterministic update direction $F : \mathbb{R}^d \times \mathcal{B} \to \mathbb{R}^d$. -/
  F : (Fin d → ℝ) → ℬ → (Fin d → ℝ)
  measurable_F : Measurable (Function.uncurry F)
  /-- Non-negative step-size schedule $(\eta_0, \ldots, \eta_{T-1})$. -/
  η : Fin T → ℝ
  stepSize_nonneg : ∀ t, 0 ≤ η t
  /-- Independent additive noise process $(\xi_0, \ldots, \xi_{T-1})$ in $\mathbb{R}^d$. -/
  ξ : Fin T → Ω → (Fin d → ℝ)
  measurable_ξ : ∀ t, Measurable (ξ t)
  /-- Lebesgue probability density function $f_t$ of $\xi_t$ at each step $t$. -/
  f : Fin T → (Fin d → ℝ) → ℝ
  noise_density : ∀ t, IsNormalizedDensity (f t)
  update_eq : ∀ (t : Fin T) (ω : Ω),
    W t.succ ω = g (W t.castSucc ω) - η t • F (W t.castSucc ω) (Z t ω) + ξ t ω
  noise_indep : ∀ t : Fin T,
    IndepFun (ξ t) (fun ω => (prefixIterates W t.castSucc ω, prefixBatches Z t.succ ω, S ω)) P
  noise_law : ∀ t : Fin T,
    P.map (ξ t) = volume.withDensity (fun x => ENNReal.ofReal (f t x))
  /-- Norm exponent $p \in (0, \infty]$ for the $L_p$-bounded update assumption. -/
  p : ℝ≥0∞
  p_pos : 0 < p
  /-- Uniform $L_p$ bound $L \ge 0$ on the update directions $F(w, z)$. -/
  L : ℝ
  assumption1 : Assumption1Sampling P S Z W
  assumption2 : Assumption2LpBounded d p F L

namespace NoisyIterativeAlgorithm

variable {Ω 𝒵 ℬ : Type*} {d T n : ℕ}
  [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace 𝒵] [StandardBorelSpace 𝒵] [Nonempty 𝒵]
  [MeasurableSpace ℬ] [StandardBorelSpace ℬ] [Nonempty ℬ]

/-- The final hypothesis $W_{\mathrm{out}} = \varphi(W_1, \ldots, W_T)$. -/
@[expose] def output (alg : NoisyIterativeAlgorithm Ω 𝒵 ℬ d T n P) (ω : Ω) : Fin d → ℝ :=
  alg.φ (fun t : Fin T => alg.W t.succ ω)

@[simp]
theorem output_apply (alg : NoisyIterativeAlgorithm Ω 𝒵 ℬ d T n P) (ω : Ω) :
    alg.output ω = alg.φ (fun t : Fin T => alg.W t.succ ω) :=
  rfl

theorem measurable_output (alg : NoisyIterativeAlgorithm Ω 𝒵 ℬ d T n P) :
    Measurable alg.output :=
  alg.measurable_φ.comp (Measurable.of_eval fun t : Fin T => alg.measurable_W t.succ)

/-- Conditional transition density $p_t(y \mid w, z) = f_t(y - g(w) + \eta_t F(w, z))$. -/
@[expose] def stepDensity (alg : NoisyIterativeAlgorithm Ω 𝒵 ℬ d T n P) (t : Fin T)
    (wz : (Fin d → ℝ) × ℬ) (y : Fin d → ℝ) : ℝ :=
  alg.f t (y - alg.g wz.1 + alg.η t • alg.F wz.1 wz.2)

@[simp]
theorem stepDensity_apply (alg : NoisyIterativeAlgorithm Ω 𝒵 ℬ d T n P) (t : Fin T)
    (wz : (Fin d → ℝ) × ℬ) (y : Fin d → ℝ) :
    alg.stepDensity t wz y = alg.f t (y - alg.g wz.1 + alg.η t • alg.F wz.1 wz.2) :=
  rfl

theorem measurable_stepDensity (alg : NoisyIterativeAlgorithm Ω 𝒵 ℬ d T n P) (t : Fin T) :
    Measurable (Function.uncurry (alg.stepDensity t)) := by
  refine (alg.noise_density t).1.comp ?_
  have h1 : Measurable (fun p : ((Fin d → ℝ) × ℬ) × (Fin d → ℝ) => p.2 - alg.g p.1.1) :=
    measurable_snd.sub (alg.measurable_g.comp (measurable_fst.comp measurable_fst))
  have h2 : Measurable (fun p : ((Fin d → ℝ) × ℬ) × (Fin d → ℝ) =>
      alg.η t • alg.F p.1.1 p.1.2) :=
    (alg.measurable_F.comp measurable_fst).const_smul (alg.η t)
  exact h1.add h2

theorem stepMeasure_eq_map (alg : NoisyIterativeAlgorithm Ω 𝒵 ℬ d T n P) (t : Fin T)
    (wz : (Fin d → ℝ) × ℬ) :
    volume.withDensity (fun y => ENNReal.ofReal (alg.stepDensity t wz y)) =
      (P.map (alg.ξ t)).map
        (fun u => alg.g wz.1 - alg.η t • alg.F wz.1 wz.2 + u) := by
  set c : Fin d → ℝ := alg.g wz.1 - alg.η t • alg.F wz.1 wz.2
  have h_add_meas : Measurable (fun u : Fin d → ℝ => c + u) := measurable_const.add measurable_id
  have h_shift : ∀ u : Fin d → ℝ, alg.stepDensity t wz (c + u) = alg.f t u := by
    intro u
    simp only [stepDensity_apply, c]
    congr 1
    abel
  ext s hs
  rw [alg.noise_law t, withDensity_apply _ hs, Measure.map_apply h_add_meas hs,
    withDensity_apply _ (h_add_meas hs), ← lintegral_indicator hs,
    ← lintegral_indicator (h_add_meas hs)]
  have hemb : MeasurableEmbedding (fun u : Fin d → ℝ => c + u) :=
    (MeasurableEquiv.addLeft c).measurableEmbedding
  rw [← (measurePreserving_add_left volume c).lintegral_comp_emb hemb]
  refine lintegral_congr fun u => ?_
  by_cases hu : c + u ∈ s
  · have hmem : u ∈ (fun u : Fin d → ℝ => c + u) ⁻¹' s := hu
    rw [Set.indicator_of_mem hu, h_shift, Set.indicator_of_mem hmem]
  · simp [hu]

theorem isNormalizedDensity_stepDensity (alg : NoisyIterativeAlgorithm Ω 𝒵 ℬ d T n P) (t : Fin T)
    (wz : (Fin d → ℝ) × ℬ) : IsNormalizedDensity (alg.stepDensity t wz) := by
  refine ⟨(alg.measurable_stepDensity t).comp (measurable_const.prodMk measurable_id),
    fun y => (alg.noise_density t).2.1 _, ?_⟩
  have h_add_meas : Measurable (fun u : Fin d → ℝ =>
      alg.g wz.1 - alg.η t • alg.F wz.1 wz.2 + u) :=
    measurable_const.add measurable_id
  have h_univ :
      volume.withDensity (fun y => ENNReal.ofReal (alg.stepDensity t wz y)) Set.univ = 1 := by
    rw [alg.stepMeasure_eq_map t wz, Measure.map_apply h_add_meas MeasurableSet.univ,
      Set.preimage_univ, Measure.map_apply (alg.measurable_ξ t) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h_univ
  have h_int : Integrable (alg.stepDensity t wz) volume := by
    refine ⟨((alg.measurable_stepDensity t).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have h_enorm : ∀ y, ‖alg.stepDensity t wz y‖ₑ = ENNReal.ofReal (alg.stepDensity t wz y) :=
      fun y => Real.eNorm_eq_ofReal ((alg.noise_density t).2.1 _)
    simp_rw [h_enorm]
    rw [h_univ]
    exact ENNReal.one_lt_top
  have heq : ∫ y, alg.stepDensity t wz y =
      (∫⁻ y, ENNReal.ofReal (alg.stepDensity t wz y)).toReal :=
    integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun y => (alg.noise_density t).2.1 _) h_int.1
  rw [heq, h_univ, ENNReal.toReal_one]

/-- The explicit Markov transition kernel $P(W_{t+1} \in \cdot \mid W_t = w, Z_t = z)$. -/
@[expose] noncomputable def stepKernel (alg : NoisyIterativeAlgorithm Ω 𝒵 ℬ d T n P) (t : Fin T) :
    Kernel ((Fin d → ℝ) × ℬ) (Fin d → ℝ) where
  toFun wz := volume.withDensity (fun y => ENNReal.ofReal (alg.stepDensity t wz y))
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have h_eq : (fun wz => (volume.withDensity
        (fun y => ENNReal.ofReal (alg.stepDensity t wz y))) s) =
        fun wz => ∫⁻ y, s.indicator 1 y * ENNReal.ofReal (alg.stepDensity t wz y) := by
      ext wz
      rw [withDensity_apply _ hs, ← lintegral_indicator hs]
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ s <;> simp [hy]
    rw [h_eq]
    have h_meas : Measurable (fun q : ((Fin d → ℝ) × ℬ) × (Fin d → ℝ) =>
        s.indicator (1 : (Fin d → ℝ) → ℝ≥0∞) q.2 * ENNReal.ofReal (alg.stepDensity t q.1 q.2)) :=
      ((measurable_one.indicator hs).comp measurable_snd).mul
        (ENNReal.measurable_ofReal.comp (alg.measurable_stepDensity t))
    exact h_meas.lintegral_prod_right'

@[simp]
theorem stepKernel_apply (alg : NoisyIterativeAlgorithm Ω 𝒵 ℬ d T n P) (t : Fin T)
    (wz : (Fin d → ℝ) × ℬ) :
    alg.stepKernel t wz = volume.withDensity (fun y => ENNReal.ofReal (alg.stepDensity t wz y)) :=
  rfl

instance instIsMarkovKernel_stepKernel (alg : NoisyIterativeAlgorithm Ω 𝒵 ℬ d T n P) (t : Fin T) :
    IsMarkovKernel (alg.stepKernel t) where
  isProbabilityMeasure wz := by
    refine ⟨?_⟩
    rw [stepKernel_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      (alg.isNormalizedDensity_stepDensity t wz).lintegral_ofReal_eq_one]

omit [StandardBorelSpace Ω] in
theorem condDistrib_additive_noise {β : Type*} [MeasurableSpace β]
    {X : Ω → β} (hX : Measurable X) {ξ : Ω → (Fin d → ℝ)} (hξ : Measurable ξ)
    (hind : IndepFun ξ X P) {ψ : β → (Fin d → ℝ)} (hψ : Measurable ψ)
    {κ : Kernel β (Fin d → ℝ)} [IsMarkovKernel κ]
    (hκ_eq : ∀ b : β, κ b = (P.map ξ).map (fun u => ψ b + u)) :
    condDistrib (fun ω => ψ (X ω) + ξ ω) X P =ᵐ[P.map X] κ := by
  refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hX ((hψ.comp hX).add hξ) ?_
  ext E hE
  change P.map (fun ω => (X ω, ψ (X ω) + ξ ω)) E = (P.map X ⊗ₘ κ) E
  have h_ind_prod : P.map (fun ω => (X ω, ξ ω)) = (P.map X).prod (P.map ξ) :=
    hind.symm.map_prod_eq_prod_map_map hX.aemeasurable hξ.aemeasurable
  have h_meas_map : Measurable (fun q : β × (Fin d → ℝ) => (q.1, ψ q.1 + q.2)) :=
    measurable_fst.prodMk ((hψ.comp measurable_fst).add measurable_snd)
  have h_add_meas : ∀ b : β, Measurable (fun u : Fin d → ℝ => ψ b + u) :=
    fun _ => measurable_const.add measurable_id
  have h_comp_map : P.map (fun ω => (X ω, ψ (X ω) + ξ ω)) =
      (P.map (fun ω => (X ω, ξ ω))).map (fun q : β × (Fin d → ℝ) => (q.1, ψ q.1 + q.2)) := by
    rw [Measure.map_map h_meas_map (hX.prodMk hξ)]
    rfl
  rw [h_comp_map, h_ind_prod, Measure.map_apply h_meas_map hE, Measure.compProd_apply hE,
    Measure.prod_apply (h_meas_map hE)]
  refine lintegral_congr fun b => ?_
  rw [hκ_eq b, Measure.map_apply (h_add_meas b) (measurable_prodMk_left hE)]
  rfl

/-- Channel kernel representation of $P(W_{t+1} \mid W_t, Z_t)$. -/
theorem condDistrib_step_ae_eq (alg : NoisyIterativeAlgorithm Ω 𝒵 ℬ d T n P) (t : Fin T) :
    condDistrib (alg.W t.succ) (fun ω => (alg.W t.castSucc ω, alg.Z t ω)) P =ᵐ[
      P.map (fun ω => (alg.W t.castSucc ω, alg.Z t ω))] alg.stepKernel t := by
  let proj : (Fin (t.1 + 1) → (Fin d → ℝ)) × (Fin (t.1 + 1) → ℬ) × (Fin n → 𝒵) →
      (Fin d → ℝ) × ℬ :=
    fun h => (h.1 ⟨t.1, Nat.lt_succ_self t.1⟩, h.2.1 ⟨t.1, Nat.lt_succ_self t.1⟩)
  have hproj : Measurable proj :=
    ((measurable_pi_apply _).comp measurable_fst).prodMk
      ((measurable_pi_apply _).comp (measurable_fst.comp measurable_snd))
  have hind : IndepFun (alg.ξ t) (fun ω => (alg.W t.castSucc ω, alg.Z t ω)) P :=
    (alg.noise_indep t).comp measurable_id hproj
  let ψ : (Fin d → ℝ) × ℬ → (Fin d → ℝ) := fun wz => alg.g wz.1 - alg.η t • alg.F wz.1 wz.2
  have hψ : Measurable ψ :=
    (alg.measurable_g.comp measurable_fst).sub ((alg.measurable_F).const_smul (alg.η t))
  have hW_eq : alg.W t.succ = fun ω => ψ (alg.W t.castSucc ω, alg.Z t ω) + alg.ξ t ω :=
    funext (alg.update_eq t)
  rw [hW_eq]
  exact condDistrib_additive_noise
    ((alg.measurable_W t.castSucc).prodMk (alg.measurable_Z t))
    (alg.measurable_ξ t) hind hψ (alg.stepMeasure_eq_map t)

/-- Projection from full history $(W^t, Z^T, S)$ to the current state-batch pair $(W_t, Z_t)$. -/
@[expose] def historyStepProj {𝒵 ℬ : Type*} {d T n : ℕ} (t : Fin T)
    (h : (Fin (t.1 + 1) → (Fin d → ℝ)) × (Fin T → ℬ) × (Fin n → 𝒵)) :
    (Fin d → ℝ) × ℬ :=
  (h.1 ⟨t.1, Nat.lt_succ_self t.1⟩, h.2.1 t)

omit [StandardBorelSpace 𝒵] [Nonempty 𝒵] [StandardBorelSpace ℬ] [Nonempty ℬ] in
theorem measurable_historyStepProj {d T n : ℕ} (t : Fin T) :
    Measurable (historyStepProj (𝒵 := 𝒵) (ℬ := ℬ) (d := d) (n := n) t) :=
  ((measurable_pi_apply _).comp measurable_fst).prodMk
    ((measurable_pi_apply t).comp (measurable_fst.comp measurable_snd))

end NoisyIterativeAlgorithm

attribute [nolint defsWithUnderscore]
  lpNorm lpBall lpBallVolume positiveOctant ennBallLeakageIntegral ballLeakageIntegral
  posOctantBallLeakageIntegral IsCoordSignInvariant IsMaximizedAtZero trueRisk empiricalRisk
  generalizationError IsNormalizedDensity isotropicGaussianDensity IsSymmetricNonincreasing1D
  productDensity prefixIterates prefixBatches Assumption1Sampling Assumption2LpBounded
  NoisyIterativeAlgorithm.S NoisyIterativeAlgorithm.Z NoisyIterativeAlgorithm.W
  NoisyIterativeAlgorithm.φ NoisyIterativeAlgorithm.g NoisyIterativeAlgorithm.F
  NoisyIterativeAlgorithm.η NoisyIterativeAlgorithm.ξ NoisyIterativeAlgorithm.f
  NoisyIterativeAlgorithm.p NoisyIterativeAlgorithm.L NoisyIterativeAlgorithm.output
  NoisyIterativeAlgorithm.stepDensity NoisyIterativeAlgorithm.stepKernel
  NoisyIterativeAlgorithm.historyStepProj

end Papers.arxiv_2302_14518
