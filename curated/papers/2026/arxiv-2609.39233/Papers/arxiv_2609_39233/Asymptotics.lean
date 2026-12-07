module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksym Petkus, "MultiTable: A Faster Hash
   Table at any Physical Load Factor up to and Including One", arXiv:2609.39233 (v1),
   https://arxiv.org/abs/2609.39233. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2609_39233.EfficientTable

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Logarithmic Depth and Constant Positive-Lookup Cost of the Efficient Multilevel Table

Formalizes the asymptotic analysis of the efficient multilevel table:
per-level geometric contraction above threshold $T$, explicit $O(\log q)$ depth,
and $O(1)$ pathwise and conditional expected positive-lookup probe bounds of Maksym Petkus,
*MultiTable: A Faster Hash Table at any Physical Load
Factor up to and Including One* (`arXiv:2609.39233v1`).

## Source correspondence

- `Multitable.tex` (`arXiv:2609.39233v1`):
  - : `depthBeta`, `depthThreshold`, `depthContraction`,
    `depthBeta_pos`, `depthBeta_le_half`, `four_mul_le_depthThreshold`, `lt_depthThreshold`,
    `depthContraction_pos`, `depthContraction_lt_one`, `log_inv_depthContraction_pos`.
  - , –,
    , : `depthCandidate_bounds`,
    `depthCandidate_cdf_chain`, `depthCandidate_tiltedUnused_and_feasible`,
    `lt_efficientDepth_of_depthThreshold_le`, `efficientPlannedInput_contraction_of_lt`,
    `efficientPlannedInput_contraction`, `efficientDepth_le_log`, `isBigO_efficientDepth_log`.
  - , : `mean_efficientPlannedInput_le`,
    `EfficientCascadeGood.mean_lookupProbeCount_le`, `efficientTable_cond_expected_lookup_le`,
    `canonicalCondExpectedLookup`, `isBigO_canonicalCondExpectedLookup_one`,
    `exists_nontrivial_asymptotic_efficientTable_witness`.

## Formalization Notes
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2609_39233

open Asymptotics Convexity Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology unitInterval

/-! ### 1. Asymptotic Contraction Constants and Parameter Ranges -/

/-- Asymptotic bucket-density factor
$\beta(s, \alpha) := \min\bigl(1/2,\; s / (8(2 + \ln(1 / (1 - \alpha))))\bigr)$. -/
def depthBeta (s : ℕ) (α : ℝ) : ℝ := min (1 / 2) ((s : ℝ) / (8 * (2 + Real.log (1 / (1 - α)))))
theorem depthBeta_def (s : ℕ) (α : ℝ) :
    depthBeta s α = min (1 / 2) ((s : ℝ) / (8 * (2 + Real.log (1 / (1 - α))))) := (rfl)

/-- Input threshold $T(s, \alpha, \delta) := \max\bigl(2s / \beta,\;
2s\ln(1/\delta) / ((1 - \alpha)\beta)\bigr)$ above which planned inputs contract geometrically. -/
def depthThreshold (s : ℕ) (α δ : ℝ) : ℝ :=
  max (2 * (s : ℝ) / depthBeta s α) (2 * (s : ℝ) * Real.log (1 / δ) / ((1 - α) * depthBeta s α))
theorem depthThreshold_def (s : ℕ) (α δ : ℝ) :
    depthThreshold s α δ = max (2 * (s : ℝ) / depthBeta s α)
      (2 * (s : ℝ) * Real.log (1 / δ) / ((1 - α) * depthBeta s α)) := (rfl)

/-- Geometric contraction factor $c(s, \alpha) := 1 - \alpha \beta / 2$. -/
def depthContraction (s : ℕ) (α : ℝ) : ℝ := 1 - α * depthBeta s α / 2
theorem depthContraction_def (s : ℕ) (α : ℝ) :
    depthContraction s α = 1 - α * depthBeta s α / 2 := (rfl)

/-- Positivity of `depthBeta s α` for $s \ge 1$ and $\alpha \in (0, 1)$. -/
theorem depthBeta_pos {s : ℕ} {α : ℝ} (hs : 1 ≤ s) (hα0 : 0 < α) (hα1 : α < 1) :
    0 < depthBeta s α := by
  rw [depthBeta_def, lt_min_iff]
  have hlog : 0 ≤ Real.log (1 / (1 - α)) :=
    Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith))
  exact ⟨by norm_num, div_pos (by exact_mod_cast hs) (by linarith)⟩

/-- Upper bound `depthBeta s α ≤ 1 / 2`. -/
theorem depthBeta_le_half (s : ℕ) (α : ℝ) : depthBeta s α ≤ 1 / 2 := min_le_left _ _

/-- For $s \ge 1$ and $\alpha \in (0, 1)$, `4 * s ≤ depthThreshold s α δ`. -/
theorem four_mul_le_depthThreshold {s : ℕ} {α : ℝ} (δ : ℝ)
    (hs : 1 ≤ s) (hα0 : 0 < α) (hα1 : α < 1) : 4 * (s : ℝ) ≤ depthThreshold s α δ :=
  ((le_div_iff₀ (depthBeta_pos hs hα0 hα1)).mpr
    (by nlinarith [depthBeta_le_half s α, Nat.cast_nonneg (α := ℝ) s])).trans (le_max_left _ _)

/-- Strict lower bound `(s : ℝ) < depthThreshold s α δ` for $s \ge 1$ and $\alpha \in (0, 1)$. -/
theorem lt_depthThreshold {s : ℕ} {α : ℝ} (δ : ℝ) (hs : 1 ≤ s) (hα0 : 0 < α) (hα1 : α < 1) :
    (s : ℝ) < depthThreshold s α δ := by
  linarith [show (0 : ℝ) < (s : ℝ) by exact_mod_cast hs, four_mul_le_depthThreshold δ hs hα0 hα1]

/-- Positivity of `depthContraction s α` for $\alpha \in (0, 1)$. -/
theorem depthContraction_pos {s : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < depthContraction s α := by rw [depthContraction_def]; nlinarith [depthBeta_le_half s α]

/-- Strict upper bound `depthContraction s α < 1` for $s \ge 1$ and $\alpha \in (0, 1)$. -/
theorem depthContraction_lt_one {s : ℕ} {α : ℝ} (hs : 1 ≤ s) (hα0 : 0 < α) (hα1 : α < 1) :
    depthContraction s α < 1 := by rw [depthContraction_def]; nlinarith [depthBeta_pos hs hα0 hα1]

/-- Positivity of $\ln(1 / c)$ for $s \ge 1$ and $\alpha \in (0, 1)$. -/
theorem log_inv_depthContraction_pos {s : ℕ} {α : ℝ} (hs : 1 ≤ s) (hα0 : 0 < α) (hα1 : α < 1) :
    0 < Real.log (1 / depthContraction s α) :=
  Real.log_pos ((one_lt_div (depthContraction_pos hα0 hα1)).mpr
    (depthContraction_lt_one hs hα0 hα1))

/-! ### 2. Feasibility of Candidate Bucket Count and Per-Level Contraction -/

/-- Arithmetic bounds on the candidate bucket count $n^* := \lfloor \beta o / s \rfloor$ and mean
load $\mu := o / n^*$ when $o \ge T(s, \alpha, \delta)$. -/
theorem depthCandidate_bounds {s : ℕ} {α δ : ℝ} {o : ℕ}
    (hs : 1 ≤ s) (hα0 : 0 < α) (hα1 : α < 1) (ho : depthThreshold s α δ ≤ (o : ℝ)) :
    let n_star := Nat.floor (depthBeta s α * (o : ℝ) / (s : ℝ))
    2 ≤ n_star ∧ depthBeta s α * (o : ℝ) / (2 * (s : ℝ)) ≤ (n_star : ℝ) ∧
      (n_star : ℝ) ≤ depthBeta s α * (o : ℝ) / (s : ℝ) ∧
      (s : ℝ) / depthBeta s α ≤ (o : ℝ) / (n_star : ℝ) ∧
      2 * (s : ℝ) ≤ (o : ℝ) / (n_star : ℝ) := by
  intro n_star
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hβ_pos := depthBeta_pos hs hα0 hα1
  have hβ_half := depthBeta_le_half s α
  let x : ℝ := depthBeta s α * (o : ℝ) / (s : ℝ)
  have hx_ge_two : 2 ≤ x := (le_div_iff₀ hs_pos).mpr
    (by linarith [(div_le_iff₀ hβ_pos).mp ((le_max_left _ _).trans ho)])
  have hn_two : 2 ≤ n_star := by exact_mod_cast Nat.le_floor hx_ge_two
  have hn_pos : (0 : ℝ) < (n_star : ℝ) := by exact_mod_cast (by omega : 0 < n_star)
  have hn_up : (n_star : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hn_lo : depthBeta s α * (o : ℝ) / (2 * (s : ℝ)) ≤ (n_star : ℝ) := by
    have hhalf : depthBeta s α * (o : ℝ) / (2 * (s : ℝ)) = x / 2 := by dsimp [x]; ring
    linarith [Nat.lt_floor_add_one x]
  have hμ_ge : (s : ℝ) / depthBeta s α ≤ (o : ℝ) / (n_star : ℝ) :=
    (div_le_div_iff₀ hβ_pos hn_pos).mpr (by linarith [(le_div_iff₀ hs_pos).mp hn_up])
  exact ⟨hn_two, hn_lo, hn_up, hμ_ge, ((le_div_iff₀ hβ_pos).mpr (by nlinarith)).trans hμ_ge⟩

/-- **Multiplicative Chernoff lower-tail chain** at $n^* = \lfloor \beta o / s \rfloor$ for
$o \ge T(s, \alpha, \delta)$: with $\mu = o / n^*$ and $\varepsilon = 1 - s / \mu \in [1/2, 1)$,
$F(s - 1; o, 1 / n^*) \le e^{-\mu \varepsilon^2 / 2} \le e^{-\mu / 8} \le e^{-s / (8\beta)} \le
(1 - \alpha) e^{-2}$. -/
theorem depthCandidate_cdf_chain {s : ℕ} {α δ : ℝ} {o : ℕ}
    (hs : 1 ≤ s) (hα0 : 0 < α) (hα1 : α < 1) (ho : depthThreshold s α δ ≤ (o : ℝ)) :
    let n_star := Nat.floor (depthBeta s α * (o : ℝ) / (s : ℝ))
    let μ := (o : ℝ) / (n_star : ℝ)
    let ε := 1 - (s : ℝ) / μ
    1 / 2 ≤ ε ∧ ε < 1 ∧
      binomOccupancyCdf (s - 1) o n_star ≤ Real.exp (-μ * ε ^ 2 / 2) ∧
      Real.exp (-μ * ε ^ 2 / 2) ≤ Real.exp (-μ / 8) ∧
      Real.exp (-μ / 8) ≤ Real.exp (-(s : ℝ) / (8 * depthBeta s α)) ∧
      Real.exp (-(s : ℝ) / (8 * depthBeta s α)) ≤ (1 - α) * Real.exp (-2) := by
  intro n_star μ ε
  rcases depthCandidate_bounds hs hα0 hα1 ho with ⟨hn2, _, _, hμ_β, hμ_2s⟩
  change (s : ℝ) / depthBeta s α ≤ μ at hμ_β; change 2 * (s : ℝ) ≤ μ at hμ_2s
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hβ_pos := depthBeta_pos hs hα0 hα1
  have hμ_pos : 0 < μ := by linarith
  have hε_half : 1 / 2 ≤ ε := by
    dsimp [ε]; linarith [(div_le_iff₀ hμ_pos).mpr (by linarith : (s : ℝ) ≤ 1 / 2 * μ)]
  have hε_lt : ε < 1 := by dsimp [ε]; linarith [div_pos hs_pos hμ_pos]
  have hmean : (invProb n_star : ℝ) * (o : ℝ) = μ := by
    rw [coe_invProb (by omega : 1 ≤ n_star)]; dsimp [μ]; ring
  have hstep1 : binomOccupancyCdf (s - 1) o n_star ≤ Real.exp (-μ * ε ^ 2 / 2) := by
    have hsub : {m : ℕ | m ≤ s - 1} ⊆
        {m : ℕ | (m : ℝ) ≤ (1 - ε) * ((invProb n_star : ℝ) * (o : ℝ))} := fun m hm ↦ by
      rw [Set.mem_ofPred_eq] at hm ⊢
      have h1ε : (1 - ε) * μ = (s : ℝ) := by
        dsimp [ε]; rw [sub_sub_cancel, div_mul_cancel₀ _ hμ_pos.ne']
      rw [hmean, h1ε]; exact_mod_cast hm.trans (Nat.sub_le s 1)
    rw [binomOccupancyCdf_def]
    exact (measureReal_mono hsub).trans ((ProbabilityTheory.binomial_real_le_one_sub_mul_le_exp o
      (invProb n_star) (by linarith : 0 ≤ ε)).trans_eq (by rw [hmean]))
  have hstep2 : Real.exp (-μ * ε ^ 2 / 2) ≤ Real.exp (-μ / 8) := by
    have hsq : 1 / 4 ≤ ε ^ 2 := by nlinarith
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hstep3 : Real.exp (-μ / 8) ≤ Real.exp (-(s : ℝ) / (8 * depthBeta s α)) := by
    have hdiv : -(s : ℝ) / (8 * depthBeta s α) = -((s : ℝ) / depthBeta s α) / 8 := by ring
    exact Real.exp_le_exp.mpr (by linarith)
  have hstep4 : Real.exp (-(s : ℝ) / (8 * depthBeta s α)) ≤ (1 - α) * Real.exp (-2) := by
    have hlog_nn : 0 ≤ Real.log (1 / (1 - α)) :=
      Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith))
    have hβ_le : depthBeta s α ≤ (s : ℝ) / (8 * (2 + Real.log (1 / (1 - α)))) := min_le_right _ _
    have hquo : 2 + Real.log (1 / (1 - α)) ≤ (s : ℝ) / (8 * depthBeta s α) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [(le_div_iff₀ (by linarith : 0 < 8 * (2 + Real.log (1 / (1 - α))))).mp hβ_le]
    have hexp_eq : Real.exp (-(2 + Real.log (1 / (1 - α)))) = (1 - α) * Real.exp (-2) := by
      rw [one_div, Real.log_inv]
      have harg : -(2 + -Real.log (1 - α)) = Real.log (1 - α) + (-2) := by ring
      rw [harg, Real.exp_add, Real.exp_log (by linarith : 0 < 1 - α)]
    rw [← hexp_eq]; refine Real.exp_le_exp.mpr ?_
    have hneg : -(s : ℝ) / (8 * depthBeta s α) = -((s : ℝ) / (8 * depthBeta s α)) := neg_div _ _
    linarith
  exact ⟨hε_half, hε_lt, hstep1, hstep2, hstep3, hstep4⟩

/-- **Unused-slot tilt bound and feasibility of $n^* = \lfloor \beta o / s \rfloor$**: for
$s \ge 1$, $\alpha \in (0, 1)$, $\delta \in (0, 1)$, and $o \ge T(s, \alpha, \delta)$, evaluating
`tiltedUnusedQuantile` at $\theta = 2 / s$ yields $w^*(n^*) \le (1 - \alpha) s n^*$ and hence
$n^* \in \mathrm{efficientFeasibleSet}(s, \alpha, \delta, o)$ with
$n^* \le \mathrm{efficientNextBuckets}(s, \alpha, \delta, o)$. -/
theorem depthCandidate_tiltedUnused_and_feasible {s : ℕ} {α δ : ℝ} {o : ℕ}
    (hs : 1 ≤ s) (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ho : depthThreshold s α δ ≤ (o : ℝ)) :
    let n_star := Nat.floor (depthBeta s α * (o : ℝ) / (s : ℝ))
    tiltedUnusedQuantile s o n_star δ ≤ (1 - α) * (s : ℝ) * (n_star : ℝ) ∧
      levelBound s o n_star δ ≤ (o : ℝ) - α * (s : ℝ) * (n_star : ℝ) ∧
      n_star ∈ efficientFeasibleSet s α δ o ∧ n_star ≤ efficientNextBuckets s α δ o := by
  intro n_star
  rcases depthCandidate_bounds hs hα0 hα1 ho with ⟨hn2, hn_lo, _, _, _⟩
  rcases depthCandidate_cdf_chain hs hα0 hα1 ho with ⟨_, _, hc1, hc2, hc3, hc4⟩
  have hF_le := ((hc1.trans hc2).trans hc3).trans hc4
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hβ_pos := depthBeta_pos hs hα0 hα1
  have hn1 : 1 ≤ n_star := by omega
  let θ : ℝ := 2 / (s : ℝ)
  have hθ_pos : 0 < θ := div_pos two_pos hs_pos
  have hpt : ∀ m : ℕ, Real.exp (θ * posPart ((s : ℝ) - (m : ℝ))) ≤
      1 + (Real.exp 2 - 1) * (if m ≤ s - 1 then (1 : ℝ) else 0) := fun m ↦ by
    by_cases hm : m ≤ s - 1
    · simp only [hm, ↓reduceIte, mul_one, add_sub_cancel]; refine Real.exp_le_exp.mpr ?_
      have hp : posPart ((s : ℝ) - (m : ℝ)) ≤ (s : ℝ) := by
        rw [posPart_sub_natCast]; exact_mod_cast Nat.sub_le s m
      exact (mul_le_mul_of_nonneg_left hp hθ_pos.le).trans_eq (div_mul_cancel₀ 2 hs_pos.ne')
    · simp only [hm, ↓reduceIte, mul_zero, add_zero]
      rw [posPart_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr (by omega : s ≤ m))),
        mul_zero, Real.exp_zero]
  have hint_pos : 0 < ∫ m : ℕ, Real.exp (θ * posPart ((s : ℝ) - (m : ℝ)))
      ∂Bin(o, invProb n_star) :=
    lt_of_lt_of_le (by simp : (0 : ℝ) < ∫ _ : ℕ, (1 : ℝ) ∂Bin(o, invProb n_star))
      (integral_mono (integrable_const 1) (integrable_binomial _) fun m ↦
        Real.exp_zero.symm.trans_le (Real.exp_le_exp.mpr (mul_nonneg hθ_pos.le (posPart_nonneg _))))
  have hint_le : (∫ m : ℕ, Real.exp (θ * posPart ((s : ℝ) - (m : ℝ))) ∂Bin(o, invProb n_star)) ≤
      1 + (Real.exp 2 - 1) * binomOccupancyCdf (s - 1) o n_star := by
    refine (integral_mono (integrable_binomial _) (integrable_binomial _) hpt).trans_eq ?_
    rw [integral_add (integrable_const 1) (integrable_binomial _), integral_const_mul]
    have hite : (fun m : ℕ ↦ if m ≤ s - 1 then (1 : ℝ) else 0) =
        ({m : ℕ | m ≤ s - 1}).indicator (1 : ℕ → ℝ) := by ext m; simp [Set.indicator]
    rw [hite, integral_indicator_one MeasurableSet.of_discrete, ← binomOccupancyCdf_def]; simp
  have hexp2_ge : (1 : ℝ) ≤ Real.exp 2 :=
    Real.exp_zero.symm.trans_le (Real.exp_le_exp.mpr (by norm_num))
  have hlog_int : Real.log (∫ m : ℕ, Real.exp (θ * posPart ((s : ℝ) - (m : ℝ)))
      ∂Bin(o, invProb n_star)) ≤ (Real.exp 2 - 1) * binomOccupancyCdf (s - 1) o n_star := by
    let u := (Real.exp 2 - 1) * binomOccupancyCdf (s - 1) o n_star
    have hu_nn : 0 ≤ u := mul_nonneg (by linarith) (binomOccupancyCdf_nonneg _ _ _)
    exact (Real.log_le_log hint_pos hint_le).trans ((Real.log_le_log (by linarith)
      (by linarith [Real.add_one_le_exp u])).trans_eq (Real.log_exp u))
  have hterm1 : (Real.exp 2 - 1) * binomOccupancyCdf (s - 1) o n_star ≤ 1 - α := by
    have hm := mul_le_mul_of_nonneg_left hF_le (by linarith : 0 ≤ Real.exp 2 - 1)
    have hid : (Real.exp 2 - 1) * ((1 - α) * Real.exp (-2)) = (1 - Real.exp (-2)) * (1 - α) := by
      have he0 : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add]; norm_num
      linear_combination (1 - α) * he0
    linarith [show (1 - Real.exp (-2)) * (1 - α) ≤ 1 - α by nlinarith [Real.exp_pos (-2)]]
  have hterm2 : Real.log (1 / δ) ≤ (1 - α) * (n_star : ℝ) := by
    have hmul := (div_le_iff₀ (mul_pos (by linarith : 0 < 1 - α) hβ_pos)).mp
      ((le_max_right _ _).trans ho)
    exact ((show Real.log (1 / δ) ≤ (1 - α) * (depthBeta s α * (o : ℝ) / (2 * (s : ℝ))) by
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]; linarith)).trans
      (mul_le_mul_of_nonneg_left hn_lo (by linarith))
  have hw_le : tiltedUnusedQuantile s o n_star δ ≤ (1 - α) * (s : ℝ) * (n_star : ℝ) := by
    refine (tiltedUnusedQuantile_le_of_pos hn1 hδ0 hδ1.le hθ_pos).trans ?_
    rw [tiltedUnusedObjective_def, div_le_iff₀ hθ_pos]
    have h1 := mul_le_mul_of_nonneg_left (hlog_int.trans hterm1) (Nat.cast_nonneg n_star)
    have hrhs : (1 - α) * (s : ℝ) * (n_star : ℝ) * θ =
        (n_star : ℝ) * (1 - α) + (1 - α) * (n_star : ℝ) := by
      dsimp [θ]; field_simp [hs_pos.ne']; ring
    linarith
  have hB_le : levelBound s o n_star δ ≤ (o : ℝ) - α * (s : ℝ) * (n_star : ℝ) := by
    refine (levelBound_le_B4 s o n_star δ).trans ?_; rw [levelBoundB4_def]; linarith
  have hfeas : α * (s : ℝ) * (n_star : ℝ) ≤ (o : ℝ) - levelBound s o n_star δ := by linarith
  exact ⟨hw_le, hB_le, (mem_efficientFeasibleSet_iff hs hα0 hδ0 hδ1).mpr ⟨hn1, hfeas⟩,
    le_efficientNextBuckets_of_feasible hs hα0 hδ0 hδ1 hn1 hfeas⟩

/-- Any level $i$ with planned input $o_i \ge T(s, \alpha, \delta)$ is strictly non-final. -/
theorem lt_efficientDepth_of_depthThreshold_le {s : ℕ} {α δ : ℝ} {q : ℕ}
    (hs : 1 ≤ s) (hα0 : 0 < α) (hα1 : α < 1) {i : Fin (efficientDepth s α δ q)}
    (hi : depthThreshold s α δ ≤ (efficientPlannedInput s α δ q i : ℝ)) :
    i.1 + 1 < efficientDepth s α δ q := by
  by_contra hnot
  have hi_eq : i = ⟨efficientDepth s α δ q - 1,
      Nat.sub_lt (one_le_efficientDepth s α δ q) zero_lt_one⟩ :=
    Fin.ext (by dsimp only; have := i.2; omega)
  have ho_le_s : (efficientPlannedInput s α δ q i : ℝ) ≤ (s : ℝ) := by
    rw [hi_eq]; exact_mod_cast (efficientTable_last_props α δ q hs).1
  linarith [lt_depthThreshold δ hs hα0 hα1]

/-- **Per-level geometric contraction** (given `hlt : i.1 + 1 < L`): whenever
$o_i \ge T(s, \alpha, \delta)$, $o_{i+1} \le c(s, \alpha)\, o_i$. -/
theorem efficientPlannedInput_contraction_of_lt {s : ℕ} {α δ : ℝ} {q : ℕ}
    (hs : 1 ≤ s) (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {i : Fin (efficientDepth s α δ q)} (hlt : i.1 + 1 < efficientDepth s α δ q)
    (hi : depthThreshold s α δ ≤ (efficientPlannedInput s α δ q i : ℝ)) :
    (efficientPlannedInput s α δ q ⟨i.1 + 1, hlt⟩ : ℝ) ≤
      depthContraction s α * (efficientPlannedInput s α δ q i : ℝ) := by
  rcases efficientTable_step_props hs hα0 hα1 hδ0 hδ1 i hlt with ⟨_, hni_eq, hfeas, _, hfloor, _⟩
  rcases depthCandidate_bounds hs hα0 hα1 hi with ⟨_, hn_lo, _, _, _⟩
  have hn_le : (Nat.floor (depthBeta s α * (efficientPlannedInput s α δ q i : ℝ) / (s : ℝ)) : ℝ) ≤
      (efficientBucketCounts s α δ q i : ℝ) := hni_eq ▸
    Nat.cast_le.mpr (depthCandidate_tiltedUnused_and_feasible hs hα0 hα1 hδ0 hδ1 hi).2.2.2
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hmul1 : α * depthBeta s α / 2 * (efficientPlannedInput s α δ q i : ℝ) ≤
      α * (s : ℝ) * (efficientBucketCounts s α δ q i : ℝ) := by
    rw [show α * depthBeta s α / 2 * (efficientPlannedInput s α δ q i : ℝ) = α * (s : ℝ) *
      (depthBeta s α * (efficientPlannedInput s α δ q i : ℝ) / (2 * (s : ℝ))) by
      field_simp [hs_pos.ne']]
    exact mul_le_mul_of_nonneg_left (hn_lo.trans hn_le) (by positivity)
  rw [depthContraction_def]; linarith

/-- **Per-level geometric contraction**: every level $i$ with $o_i \ge T(s, \alpha, \delta)$ is
non-final and satisfies $o_{i+1} \le c(s, \alpha)\, o_i$. -/
theorem efficientPlannedInput_contraction {s : ℕ} {α δ : ℝ} {q : ℕ}
    (hs : 1 ≤ s) (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {i : Fin (efficientDepth s α δ q)}
    (hi : depthThreshold s α δ ≤ (efficientPlannedInput s α δ q i : ℝ)) :
    ∃ hlt : i.1 + 1 < efficientDepth s α δ q,
      (efficientPlannedInput s α δ q ⟨i.1 + 1, hlt⟩ : ℝ) ≤
        depthContraction s α * (efficientPlannedInput s α δ q i : ℝ) :=
  ⟨lt_efficientDepth_of_depthThreshold_le hs hα0 hα1 hi,
    efficientPlannedInput_contraction_of_lt hs hα0 hα1 hδ0 hδ1 _ hi⟩

/-! ### 3. Explicit Logarithmic Depth Bound and Constant Positive-Lookup Cost -/

private lemma plannedInput_le_pow_contraction {s : ℕ} {α δ : ℝ} {q : ℕ}
    (hs : 1 ≤ s) (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ (k : ℕ) (hk : k < efficientDepth s α δ q),
      depthThreshold s α δ ≤ (efficientPlannedInput s α δ q ⟨k, hk⟩ : ℝ) →
        (efficientPlannedInput s α δ q ⟨k, hk⟩ : ℝ) ≤ depthContraction s α ^ k * (q : ℝ)
  | 0, hk, _ => by
    rw [show (⟨0, hk⟩ : Fin (efficientDepth s α δ q)) = 0 from rfl,
      efficientPlannedInput_zero, pow_zero, one_mul]
  | m + 1, hk, hm1 => by
    have hm : m < efficientDepth s α δ q := Nat.lt_of_succ_lt hk
    have hant : (efficientPlannedInput s α δ q ⟨m + 1, hk⟩ : ℝ) ≤
        (efficientPlannedInput s α δ q ⟨m, hm⟩ : ℝ) :=
      Nat.cast_le.mpr (efficientPlannedInput_antitone α δ q hs (Nat.le_succ m))
    exact (efficientPlannedInput_contraction_of_lt hs hα0 hα1 hδ0 hδ1 hk (hm1.trans hant)).trans
      ((mul_le_mul_of_nonneg_left
        (plannedInput_le_pow_contraction hs hα0 hα1 hδ0 hδ1 m hm (hm1.trans hant))
        (depthContraction_pos hα0 hα1).le).trans_eq (by rw [pow_succ']; ring))

private lemma card_highPlannedInput_le {s : ℕ} {α δ : ℝ} {q : ℕ}
    (hs : 1 ≤ s) (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hqT : depthThreshold s α δ ≤ (q : ℝ)) :
    ((Finset.univ.filter fun i : Fin (efficientDepth s α δ q) ↦
      depthThreshold s α δ ≤ (efficientPlannedInput s α δ q i : ℝ)).card : ℝ) ≤
      Real.log ((q : ℝ) / depthThreshold s α δ) / Real.log (1 / depthContraction s α) + 1 := by
  have hT_pos : 0 < depthThreshold s α δ :=
    lt_trans (by exact_mod_cast hs) (lt_depthThreshold δ hs hα0 hα1)
  have hc_pos := depthContraction_pos (s := s) hα0 hα1
  have hlogc_pos := log_inv_depthContraction_pos hs hα0 hα1
  let B : ℝ := Real.log ((q : ℝ) / depthThreshold s α δ) / Real.log (1 / depthContraction s α)
  have hB_nn : 0 ≤ B := div_nonneg (Real.log_nonneg ((one_le_div hT_pos).mpr hqT)) hlogc_pos.le
  let H := Finset.univ.filter fun i : Fin (efficientDepth s α δ q) ↦
    depthThreshold s α δ ≤ (efficientPlannedInput s α δ q i : ℝ)
  have hmaps : ∀ i ∈ H, i.1 ∈ Finset.range (Nat.floor B + 1) := fun i hi ↦ by
    have hiT := (Finset.mem_filter.mp hi).2
    have hpow := plannedInput_le_pow_contraction hs hα0 hα1 hδ0 hδ1 i.1 i.2 hiT
    have hinv_pow : (1 / depthContraction s α) ^ i.1 ≤ (q : ℝ) / depthThreshold s α δ := by
      rw [one_div_pow, div_le_div_iff₀ (pow_pos hc_pos i.1) hT_pos]; linarith [hiT.trans hpow]
    have hlog_pow : (i.1 : ℝ) * Real.log (1 / depthContraction s α) ≤
        Real.log ((q : ℝ) / depthThreshold s α δ) := by
      rw [← Real.log_pow]; exact Real.log_le_log (pow_pos (one_div_pos.mpr hc_pos) i.1) hinv_pow
    exact Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.le_floor ((le_div_iff₀ hlogc_pos).mpr hlog_pow)))
  have hcard : H.card ≤ Nat.floor B + 1 :=
    (Finset.card_le_card_of_injOn Fin.val hmaps (fun _ _ _ _ h ↦ Fin.ext h)).trans_eq
      (Finset.card_range _)
  linarith [show (H.card : ℝ) ≤ (Nat.floor B : ℝ) + 1 by exact_mod_cast hcard, Nat.floor_le hB_nn]

private lemma card_lowPlannedInput_le {s : ℕ} {α δ : ℝ} {q : ℕ}
    (hs : 1 ≤ s) (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ((Finset.univ.filter fun i : Fin (efficientDepth s α δ q) ↦
      (efficientPlannedInput s α δ q i : ℝ) < depthThreshold s α δ).card : ℝ) ≤
      depthThreshold s α δ / (s : ℝ) + 1 := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hT_pos : 0 < depthThreshold s α δ := lt_trans hs_pos (lt_depthThreshold δ hs hα0 hα1)
  let ilast : Fin (efficientDepth s α δ q) :=
    ⟨efficientDepth s α δ q - 1, Nat.sub_lt (one_le_efficientDepth s α δ q) zero_lt_one⟩
  let U := Finset.univ.filter fun i : Fin (efficientDepth s α δ q) ↦
    (efficientPlannedInput s α δ q i : ℝ) < depthThreshold s α δ
  let U_nf := Finset.univ.filter fun i : Fin (efficientDepth s α δ q) ↦
    i.1 + 1 < efficientDepth s α δ q ∧ (efficientPlannedInput s α δ q i : ℝ) < depthThreshold s α δ
  have hsub : U ⊆ insert ilast U_nf := fun i hi ↦ by
    have hiT := (Finset.mem_filter.mp hi).2
    by_cases hnf : i.1 + 1 < efficientDepth s α δ q
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnf, hiT⟩)
    · exact Finset.mem_insert.mpr (Or.inl (Fin.ext (by dsimp [ilast]; have := i.2; omega)))
  let g : Fin (efficientDepth s α δ q) → ℕ :=
    fun i ↦ (efficientPlannedInput s α δ q i - (s + 1)) / s
  have hmaps : ∀ i ∈ U_nf, g i ∈ Finset.range (Nat.floor (depthThreshold s α δ / (s : ℝ))) := by
    intro i hi; rcases (Finset.mem_filter.mp hi).2 with ⟨hnf, hiT⟩
    have hso := (efficientTable_step_props hs hα0 hα1 hδ0 hδ1 i hnf).1
    have hmul : g i * s ≤ efficientPlannedInput s α δ q i - (s + 1) := Nat.div_mul_le_self _ _
    have hlt_oi : (g i + 1) * s < efficientPlannedInput s α δ q i := by rw [add_one_mul]; omega
    exact Finset.mem_range.mpr (Nat.le_floor ((le_div_iff₀ hs_pos).mpr
      (lt_trans (by exact_mod_cast hlt_oi) hiT).le))
  have hstrict : ∀ {i j : Fin (efficientDepth s α δ q)},
      i ∈ U_nf → j ∈ U_nf → i < j → g j < g i := fun {i j} hi hj hij ↦ by
    have hi_nf := (Finset.mem_filter.mp hi).2.1
    have hj_nf := (Finset.mem_filter.mp hj).2.1
    have hi_step := (efficientTable_step_props hs hα0 hα1 hδ0 hδ1 i hi_nf).2.2.2.2.2
    have hj_so := (efficientTable_step_props hs hα0 hα1 hδ0 hδ1 j hj_nf).1
    have hant := efficientPlannedInput_antitone α δ q hs
      (show (⟨i.1 + 1, hi_nf⟩ : Fin (efficientDepth s α δ q)) ≤ j from Nat.succ_le_of_lt hij)
    have hdiff : (efficientPlannedInput s α δ q j - (s + 1)) + s ≤
        efficientPlannedInput s α δ q i - (s + 1) := by omega
    have hdiv := (Nat.add_div_right (efficientPlannedInput s α δ q j - (s + 1))
      (by omega : 0 < s)).symm.trans_le (Nat.div_le_div_right hdiff)
    dsimp [g]; omega
  have hinj : Set.InjOn g U_nf := fun i hi j hj heq ↦ by
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact absurd heq (ne_of_gt (hstrict hi hj hij))
    · rfl
    · exact absurd heq (ne_of_lt (hstrict hj hi hji))
  have hnf_card : U_nf.card ≤ Nat.floor (depthThreshold s α δ / (s : ℝ)) :=
    (Finset.card_le_card_of_injOn g hmaps hinj).trans_eq (Finset.card_range _)
  have hU_card : U.card ≤ Nat.floor (depthThreshold s α δ / (s : ℝ)) + 1 :=
    (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right hnf_card 1))
  linarith [show (U.card : ℝ) ≤ (Nat.floor (depthThreshold s α δ / (s : ℝ)) : ℝ) + 1 by
    exact_mod_cast hU_card, Nat.floor_le (div_nonneg hT_pos.le hs_pos.le)]

private lemma univ_eq_high_union_low (s : ℕ) (α δ : ℝ) (q : ℕ) :
    let H := Finset.univ.filter fun i : Fin (efficientDepth s α δ q) ↦
      depthThreshold s α δ ≤ (efficientPlannedInput s α δ q i : ℝ)
    let U := Finset.univ.filter fun i : Fin (efficientDepth s α δ q) ↦
      (efficientPlannedInput s α δ q i : ℝ) < depthThreshold s α δ
    (Finset.univ : Finset (Fin (efficientDepth s α δ q))) = H ∪ U ∧ Disjoint H U :=
  ⟨by ext i; simp [le_or_gt], Finset.disjoint_filter.mpr fun _ _ hge hlt ↦ not_lt_of_ge hge hlt⟩

/-- **Explicit logarithmic depth bound**: for $s \ge 1$, $\alpha \in (0, 1)$, $\delta \in (0, 1)$,
and $q \ge T(s, \alpha, \delta)$, $L \le \ln(q / T) / \ln(1 / c) + T / s + 2$. -/
theorem efficientDepth_le_log {s : ℕ} {α δ : ℝ} {q : ℕ}
    (hs : 1 ≤ s) (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hqT : depthThreshold s α δ ≤ (q : ℝ)) :
    (efficientDepth s α δ q : ℝ) ≤
      Real.log ((q : ℝ) / depthThreshold s α δ) / Real.log (1 / depthContraction s α) +
        depthThreshold s α δ / (s : ℝ) + 2 := by
  rcases univ_eq_high_union_low s α δ q with ⟨hunion, hdisj⟩
  have hcard : efficientDepth s α δ q =
      (Finset.univ.filter fun i : Fin (efficientDepth s α δ q) ↦
        depthThreshold s α δ ≤ (efficientPlannedInput s α δ q i : ℝ)).card +
      (Finset.univ.filter fun i : Fin (efficientDepth s α δ q) ↦
        (efficientPlannedInput s α δ q i : ℝ) < depthThreshold s α δ).card := by
    have h1 := congrArg Finset.card hunion
    rwa [Finset.card_univ, Fintype.card_fin, Finset.card_union_of_disjoint hdisj] at h1
  rw [hcard, Nat.cast_add]
  linarith [card_highPlannedInput_le hs hα0 hα1 hδ0 hδ1 hqT,
    card_lowPlannedInput_le (q := q) hs hα0 hα1 hδ0 hδ1]

/-- **Asymptotic $O(\log q)$ depth bound** for fixed $(s, \alpha, \delta)$ with $s \ge 1$,
$\alpha \in (0, 1)$, and $\delta \in (0, 1)$. -/
theorem isBigO_efficientDepth_log {s : ℕ} {α δ : ℝ}
    (hs : 1 ≤ s) (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (fun q : ℕ ↦ (efficientDepth s α δ q : ℝ)) =O[Filter.atTop]
      (fun q : ℕ ↦ Real.log (q : ℝ)) := by
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hT_ge1 : 1 ≤ depthThreshold s α δ := by linarith [four_mul_le_depthThreshold δ hs hα0 hα1]
  have hlogc_pos := log_inv_depthContraction_pos hs hα0 hα1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K : ℝ := 1 / Real.log (1 / depthContraction s α) +
    (depthThreshold s α δ / (s : ℝ) + 2) / Real.log 2
  refine Asymptotics.IsBigO.of_bound K
    (Filter.eventually_atTop.mpr ⟨max 2 (Nat.ceil (depthThreshold s α δ)), fun q hq ↦ ?_⟩)
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (le_max_left 2 _).trans hq
  have hqT : depthThreshold s α δ ≤ (q : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 2 _).trans hq)
  have hlogq_ge : Real.log 2 ≤ Real.log (q : ℝ) := Real.log_le_log (by norm_num) hq2
  have hlog_div_le : Real.log ((q : ℝ) / depthThreshold s α δ) ≤ Real.log (q : ℝ) :=
    Real.log_le_log (div_pos (by linarith) (by linarith)) (div_le_self (by linarith) hT_ge1)
  have hdepth := efficientDepth_le_log hs hα0 hα1 hδ0 hδ1 hqT
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (hlog2_pos.le.trans hlogq_ge)]
  have hpart1 : Real.log ((q : ℝ) / depthThreshold s α δ) / Real.log (1 / depthContraction s α) ≤
      (1 / Real.log (1 / depthContraction s α)) * Real.log (q : ℝ) := by
    rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hlog_div_le hlogc_pos.le
  have hpart2 : depthThreshold s α δ / (s : ℝ) + 2 ≤
      ((depthThreshold s α δ / (s : ℝ) + 2) / Real.log 2) * Real.log (q : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left ((one_le_div hlog2_pos).mpr hlogq_ge)
      (by positivity : 0 ≤ depthThreshold s α δ / (s : ℝ) + 2)
    rw [mul_one] at hmul; exact hmul.trans_eq (by ring)
  dsimp [K]; linarith

/-- **Normalized planned-input sum bound**: for $s \ge 1$, $\alpha \in (0, 1)$, $\delta \in (0, 1)$,
and $q \ge T(s, \alpha, \delta)$,
$\frac{1}{q} \sum_{i=0}^{L-1} o_i \le \frac{1}{1 - c} + \bigl(\frac{T}{s} + 1\bigr)\frac{T}{q}
\le \frac{1}{1 - c} + \frac{T}{s} + 1$. -/
theorem mean_efficientPlannedInput_le {s : ℕ} {α δ : ℝ} {q : ℕ}
    (hs : 1 ≤ s) (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hqT : depthThreshold s α δ ≤ (q : ℝ)) :
    (q : ℝ)⁻¹ * (∑ i : Fin (efficientDepth s α δ q), (efficientPlannedInput s α δ q i : ℝ)) ≤
      1 / (1 - depthContraction s α) +
        (depthThreshold s α δ / (s : ℝ) + 1) * (depthThreshold s α δ / (q : ℝ)) ∧
    1 / (1 - depthContraction s α) +
        (depthThreshold s α δ / (s : ℝ) + 1) * (depthThreshold s α δ / (q : ℝ)) ≤
      1 / (1 - depthContraction s α) + depthThreshold s α δ / (s : ℝ) + 1 := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hT_pos : 0 < depthThreshold s α δ := lt_trans hs_pos (lt_depthThreshold δ hs hα0 hα1)
  have hq_pos : 0 < (q : ℝ) := lt_of_lt_of_le hT_pos hqT
  have hc_pos := depthContraction_pos (s := s) hα0 hα1
  have hc_lt1 := depthContraction_lt_one hs hα0 hα1
  rcases univ_eq_high_union_low s α δ q with ⟨hunion, hdisj⟩
  let H := Finset.univ.filter fun i : Fin (efficientDepth s α δ q) ↦
    depthThreshold s α δ ≤ (efficientPlannedInput s α δ q i : ℝ)
  let U := Finset.univ.filter fun i : Fin (efficientDepth s α δ q) ↦
    (efficientPlannedInput s α δ q i : ℝ) < depthThreshold s α δ
  have hsum_H : ∑ i ∈ H, (efficientPlannedInput s α δ q i : ℝ) ≤
      (q : ℝ) / (1 - depthContraction s α) := by
    have h1 : ∑ i ∈ H, (efficientPlannedInput s α δ q i : ℝ) ≤
        ∑ i ∈ H, depthContraction s α ^ i.1 * (q : ℝ) := Finset.sum_le_sum fun i hi ↦
      plannedInput_le_pow_contraction hs hα0 hα1 hδ0 hδ1 i.1 i.2 (Finset.mem_filter.mp hi).2
    have h2 := (Finset.sum_image (s := H) (g := Fin.val)
      (f := fun k : ℕ ↦ depthContraction s α ^ k * (q : ℝ)) (fun _ _ _ _ h ↦ Fin.ext h)).symm
    have hsub : H.image Fin.val ⊆ Finset.range (efficientDepth s α δ q) := fun k hk ↦ by
      rcases Finset.mem_image.mp hk with ⟨i, _, rfl⟩; exact Finset.mem_range.mpr i.2
    have h3 := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun k : ℕ ↦ depthContraction s α ^ k * (q : ℝ)) fun _ _ _ ↦ by positivity
    have hgeom : ∑ k ∈ Finset.range (efficientDepth s α δ q), depthContraction s α ^ k ≤
        1 / (1 - depthContraction s α) := by
      rw [le_div_iff₀ (by linarith : 0 < 1 - depthContraction s α)]
      have hm := congrArg (· * (depthContraction s α - 1))
        (geom_sum_eq (ne_of_lt hc_lt1) (efficientDepth s α δ q))
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_lt hc_lt1))] at hm
      linarith [pow_nonneg hc_pos.le (efficientDepth s α δ q)]
    have h4 : ∑ k ∈ Finset.range (efficientDepth s α δ q), depthContraction s α ^ k * (q : ℝ) ≤
        (q : ℝ) / (1 - depthContraction s α) := by
      rw [← Finset.sum_mul, div_eq_inv_mul]; rw [one_div] at hgeom
      exact mul_le_mul_of_nonneg_right hgeom hq_pos.le
    exact h1.trans (h2.trans_le (h3.trans h4))
  have hsum_U : ∑ i ∈ U, (efficientPlannedInput s α δ q i : ℝ) ≤
      (depthThreshold s α δ / (s : ℝ) + 1) * depthThreshold s α δ := by
    have h1 : ∑ i ∈ U, (efficientPlannedInput s α δ q i : ℝ) ≤ ∑ _ ∈ U, depthThreshold s α δ :=
      Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2.le
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      (card_lowPlannedInput_le hs hα0 hα1 hδ0 hδ1) hT_pos.le)
  have hsplit : ∑ i : Fin (efficientDepth s α δ q), (efficientPlannedInput s α δ q i : ℝ) =
      (∑ i ∈ H, (efficientPlannedInput s α δ q i : ℝ)) +
        ∑ i ∈ U, (efficientPlannedInput s α δ q i : ℝ) := by
    conv_lhs => rw [hunion]; exact Finset.sum_union hdisj
  refine ⟨?_, by nlinarith [(div_le_one hq_pos).mpr hqT,
    show 0 ≤ depthThreshold s α δ / (s : ℝ) + 1 by positivity]⟩
  rw [hsplit]
  have htot := mul_le_mul_of_nonneg_left (add_le_add hsum_H hsum_U) (inv_nonneg.mpr hq_pos.le)
  have hrhs : (q : ℝ)⁻¹ * ((q : ℝ) / (1 - depthContraction s α) +
      (depthThreshold s α δ / (s : ℝ) + 1) * depthThreshold s α δ) =
      1 / (1 - depthContraction s α) +
        (depthThreshold s α δ / (s : ℝ) + 1) * (depthThreshold s α δ / (q : ℝ)) := by
    field_simp [hq_pos.ne']
  linarith

/-- **Pathwise positive-lookup probe bound on `EfficientCascadeGood`**: on any successful cascade
run with $q \ge T(s, \alpha, \delta)$, the average positive lookup probe count across all $q$ keys
is bounded by $\frac{1}{q}\sum_{i=0}^{L-1} o_i \le \frac{1}{1 - c} + \frac{T}{s} + 1$. -/
theorem EfficientCascadeGood.mean_lookupProbeCount_le {Ω : Type*} {s : ℕ} {α δ : ℝ} {q : ℕ}
    {h : (i : Fin (efficientDepth s α δ q)) → Fin q → Ω → Fin (efficientBucketCounts s α δ q i)}
    {ω : Ω} (hs : 1 ≤ s) (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hqT : depthThreshold s α δ ≤ (q : ℝ)) (hgood : EfficientCascadeGood s α δ q h ω) :
    (q : ℝ)⁻¹ * ∑ k : Fin q,
        (lookupProbeCount s (efficientBucketCounts s α δ q) h ω k : ℝ) ≤
      (q : ℝ)⁻¹ * ∑ i : Fin (efficientDepth s α δ q), (efficientPlannedInput s α δ q i : ℝ) ∧
    (q : ℝ)⁻¹ * ∑ k : Fin q,
        (lookupProbeCount s (efficientBucketCounts s α δ q) h ω k : ℝ) ≤
      1 / (1 - depthContraction s α) + depthThreshold s α δ / (s : ℝ) + 1 := by
  have hsum_eq : ∑ k : Fin q, (lookupProbeCount s (efficientBucketCounts s α δ q) h ω k : ℝ) =
      ∑ i : Fin (efficientDepth s α δ q),
        ((cascadeIncoming s (efficientBucketCounts s α δ q) h ω i.1).card : ℝ) := by
    exact_mod_cast sum_lookupProbeCount_eq_sum_card_cascadeIncoming s
      (efficientBucketCounts s α δ q) h ω
  have h1 : (q : ℝ)⁻¹ * ∑ k : Fin q,
      (lookupProbeCount s (efficientBucketCounts s α δ q) h ω k : ℝ) ≤
      (q : ℝ)⁻¹ * ∑ i : Fin (efficientDepth s α δ q), (efficientPlannedInput s α δ q i : ℝ) := by
    rw [hsum_eq]; exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ ↦ by exact_mod_cast hgood.card_cascadeIncoming_le i)
      (inv_nonneg.mpr (Nat.cast_nonneg q))
  have hmean := mean_efficientPlannedInput_le hs hα0 hα1 hδ0 hδ1 hqT
  exact ⟨h1, h1.trans (hmean.1.trans hmean.2)⟩

private lemma cascadeIncoming_eq_canonical' {Ω : Type*} {q L : ℕ} (s : ℕ) (n : Fin L → ℕ)
    (h : (i : Fin L) → Fin q → Ω → Fin (n i)) (ω : Ω) : ∀ idx, cascadeIncoming s n h ω idx =
      cascadeIncoming s n (fun i k (y : CanonicalCascadeSpace q n) ↦ y i k) (fun i k ↦ h i k ω) idx
  | 0 => by simp
  | idx + 1 => by
    by_cases hlt : idx < L
    · rw [cascadeIncoming_succ_of_lt s n h ω hlt, cascadeIncoming_succ_of_lt s n _ _ hlt,
        cascadeIncoming_eq_canonical' s n h ω idx]
    · rw [cascadeIncoming_succ_of_ge s n h ω (Nat.le_of_not_lt hlt),
        cascadeIncoming_succ_of_ge s n _ _ (Nat.le_of_not_lt hlt),
        cascadeIncoming_eq_canonical' s n h ω idx]

private lemma lookupProbeCount_eq_canonical {Ω : Type*} {q L : ℕ} (s : ℕ) (n : Fin L → ℕ)
    (h : (i : Fin L) → Fin q → Ω → Fin (n i)) (ω : Ω) (k : Fin q) : lookupProbeCount s n h ω k =
      lookupProbeCount s n (fun i r (y : CanonicalCascadeSpace q n) ↦ y i r)
        (fun i r ↦ h i r ω) k := by
  simp only [lookupProbeCount_def]; congr 1; ext i; simp [cascadeIncoming_eq_canonical' s n h ω i.1]

/-- **Conditional expected positive-lookup cost bound**: conditioned on `EfficientCascadeGood` and a
uniformly chosen key $k \sim \mathrm{Unif}(\mathrm{Fin}\,q)$, the expected number of lookup probes
for $q \ge T(s, \alpha, \delta)$ is at most $\frac{1}{1 - c} + \frac{T}{s} + 1$. -/
theorem efficientTable_cond_expected_lookup_le {Ω : Type*} [MeasurableSpace Ω]
    {s : ℕ} {α δ : ℝ} {q : ℕ} [NeZero q]
    {h : (i : Fin (efficientDepth s α δ q)) → Fin q → Ω → Fin (efficientBucketCounts s α δ q i)}
    {P : Measure Ω} (hs : 1 ≤ s) (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hqT : depthThreshold s α δ ≤ (q : ℝ))
    (hh : IsRandomOracleHash (efficientBucketCounts s α δ q) h P) :
    let E_good : Set Ω := {ω | EfficientCascadeGood s α δ q h ω}
    let ν_key : Measure (Fin q) := categoricalMeasure (uniformSimplex q)
    ∫ z : Ω × Fin q, (lookupProbeCount s (efficientBucketCounts s α δ q) h z.1 z.2 : ℝ)
        ∂((ProbabilityTheory.cond P E_good).prod ν_key) ≤
      1 / (1 - depthContraction s α) + depthThreshold s α δ / (s : ℝ) + 1 := by
  intro E_good ν_key
  let B_const : ℝ := 1 / (1 - depthContraction s α) + depthThreshold s α δ / (s : ℝ) + 1
  let _ : IsProbabilityMeasure P := hh.isProbabilityMeasure
  have hpos_real : 0 < P.real E_good := (efficientTable_success_prob_ge hs hα0 hα1 hδ0 hδ1 hh).2.2
  let μ_cond : Measure Ω := ProbabilityTheory.cond P E_good
  let _ : IsProbabilityMeasure μ_cond :=
    ProbabilityTheory.cond_isProbabilityMeasure fun h0 ↦ by simp [measureReal_def, h0] at hpos_real
  let Φ : Ω → CanonicalCascadeSpace q (efficientBucketCounts s α δ q) := fun ω i k ↦ h i k ω
  have hΦ : AEMeasurable Φ P := .of_eval fun i ↦ .of_eval fun k ↦ hh.aemeasurable i k
  have hΦ_cond : AEMeasurable Φ μ_cond := hΦ.mono_ac ProbabilityTheory.cond_absolutelyContinuous
  have hE_pre : E_good =
      Φ ⁻¹' {y | EfficientCascadeGood s α δ q (fun i k z ↦ z i k) y} := by
    ext ω; simp only [E_good, Set.mem_ofPred_eq, Set.mem_preimage, efficientCascadeGood_iff]
    exact forall_congr' fun i ↦ forall_congr' fun _ ↦ by
      rw [levelOverflow_eq_card_cascadeIncoming_succ, levelOverflow_eq_card_cascadeIncoming_succ,
        cascadeIncoming_eq_canonical' s (efficientBucketCounts s α δ q) h ω (i.1 + 1)]
  have hE_null : NullMeasurableSet E_good P :=
    hE_pre ▸ hΦ.nullMeasurableSet_preimage MeasurableSet.of_discrete
  let f : Ω × Fin q → ℝ :=
    fun z ↦ (lookupProbeCount s (efficientBucketCounts s α δ q) h z.1 z.2 : ℝ)
  have hf_eq : f = (fun p : CanonicalCascadeSpace q (efficientBucketCounts s α δ q) × Fin q ↦
      (lookupProbeCount s (efficientBucketCounts s α δ q) (fun i k z ↦ z i k) p.1 p.2 : ℝ)) ∘
      (fun z : Ω × Fin q ↦ (Φ z.1, z.2)) := by
    ext ⟨ω, k⟩
    exact congrArg Nat.cast (lookupProbeCount_eq_canonical s (efficientBucketCounts s α δ q) h ω k)
  have hf_aem : AEMeasurable f (μ_cond.prod ν_key) := hf_eq ▸
    Measurable.of_discrete.comp_aemeasurable ((hΦ_cond.comp_fst).prodMk measurable_snd.aemeasurable)
  have hf_int : Integrable f (μ_cond.prod ν_key) := by
    refine (integrable_const (efficientDepth s α δ q : ℝ)).mono' hf_aem.aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), lookupProbeCount_def]
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  rw [integral_prod f hf_int]
  have hinner : ∀ ω : Ω, (∫ k : Fin q, f (ω, k) ∂ν_key) = (q : ℝ)⁻¹ * ∑ k : Fin q,
      (lookupProbeCount s (efficientBucketCounts s α δ q) h ω k : ℝ) := fun ω ↦ by
    rw [integral_fintype Integrable.of_finite, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp [f, ν_key, smul_eq_mul, categoricalMeasure_real_singleton, uniformSimplex_weights]
  have hae_le : ∀ᵐ ω ∂μ_cond, (∫ k : Fin q, f (ω, k) ∂ν_key) ≤ B_const :=
    (ProbabilityTheory.ae_cond_mem₀ hE_null).mono fun ω hω ↦ (hinner ω).trans_le
      (EfficientCascadeGood.mean_lookupProbeCount_le hs hα0 hα1 hδ0 hδ1 hqT hω).2
  exact (integral_mono_ae hf_int.integral_prod_left (integrable_const B_const) hae_le).trans_eq
    (by rw [integral_const, probReal_univ, one_smul])

/-- Canonical conditional expected positive-lookup probe count on `CanonicalCascadeSpace` for $q$
keys ($0$ at $q = 0$). -/
def canonicalCondExpectedLookup (s : ℕ) (α δ : ℝ) (q : ℕ) : ℝ :=
  if hq : 1 ≤ q then
    let _ : NeZero q := ⟨Nat.ne_of_gt hq⟩
    ∫ z : CanonicalCascadeSpace q (efficientBucketCounts s α δ q) × Fin q,
      (lookupProbeCount s (efficientBucketCounts s α δ q) (fun i k y ↦ y i k) z.1 z.2 : ℝ)
      ∂((ProbabilityTheory.cond (canonicalCascadeMeasure q (efficientBucketCounts s α δ q))
        {y | EfficientCascadeGood s α δ q (fun i k y ↦ y i k) y}).prod
        (categoricalMeasure (uniformSimplex q)))
  else 0

theorem canonicalCondExpectedLookup_def (s : ℕ) (α δ : ℝ) (q : ℕ) :
    canonicalCondExpectedLookup s α δ q = if hq : 1 ≤ q then
      let _ : NeZero q := ⟨Nat.ne_of_gt hq⟩
      ∫ z : CanonicalCascadeSpace q (efficientBucketCounts s α δ q) × Fin q,
        (lookupProbeCount s (efficientBucketCounts s α δ q) (fun i k y ↦ y i k) z.1 z.2 : ℝ)
        ∂((ProbabilityTheory.cond (canonicalCascadeMeasure q (efficientBucketCounts s α δ q))
          {y | EfficientCascadeGood s α δ q (fun i k y ↦ y i k) y}).prod
          (categoricalMeasure (uniformSimplex q)))
      else 0 := (rfl)

theorem canonicalCondExpectedLookup_of_neZero (s : ℕ) (α δ : ℝ) (q : ℕ) [NeZero q] :
    canonicalCondExpectedLookup s α δ q =
      ∫ z : CanonicalCascadeSpace q (efficientBucketCounts s α δ q) × Fin q,
        (lookupProbeCount s (efficientBucketCounts s α δ q) (fun i k y ↦ y i k) z.1 z.2 : ℝ)
        ∂((ProbabilityTheory.cond (canonicalCascadeMeasure q (efficientBucketCounts s α δ q))
          {y | EfficientCascadeGood s α δ q (fun i k y ↦ y i k) y}).prod
          (categoricalMeasure (uniformSimplex q))) := by
  simp only [canonicalCondExpectedLookup_def, Nat.one_le_iff_ne_zero.mpr (NeZero.ne q), ↓reduceDIte]

/-- **Asymptotic $O(1)$ conditional expected positive-lookup cost** as $q \to \infty$ for fixed
$(s, \alpha, \delta)$ with $s \ge 1$, $\alpha \in (0, 1)$, and $\delta \in (0, 1)$. -/
theorem isBigO_canonicalCondExpectedLookup_one {s : ℕ} {α δ : ℝ}
    (hs : 1 ≤ s) (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (fun q : ℕ ↦ canonicalCondExpectedLookup s α δ q) =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound
    (1 / (1 - depthContraction s α) + depthThreshold s α δ / (s : ℝ) + 1)
    (Filter.eventually_atTop.mpr ⟨max 1 (Nat.ceil (depthThreshold s α δ)), fun q hq ↦ ?_⟩)
  let _ : NeZero q := ⟨Nat.ne_of_gt ((le_max_left 1 _).trans hq)⟩
  have hnn : 0 ≤ canonicalCondExpectedLookup s α δ q := by
    rw [canonicalCondExpectedLookup_of_neZero]; exact integral_nonneg fun _ ↦ Nat.cast_nonneg _
  rw [Real.norm_of_nonneg hnn, norm_one, mul_one, canonicalCondExpectedLookup_of_neZero]
  exact efficientTable_cond_expected_lookup_le hs hα0 hα1 hδ0 hδ1
    ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 _).trans hq))
    (isRandomOracleHash_canonical q (one_le_efficientBucketCounts s α δ q))

/-! ### 4. Concrete Intended-Domain Non-Vacuity Witness -/

/-- **Intended-domain non-vacuity witness** at $(s, \alpha, \delta, q) = (8, 1/2, 1/4, 1000)$ on
`canonicalCascadeMeasure`: all standing hypotheses of the logarithmic depth bound and conditional
expected lookup bound hold jointly with $T(s, \alpha, \delta) \le q$ and positive cascade success
probability. -/
theorem exists_nontrivial_asymptotic_efficientTable_witness :
    ∃ (s : ℕ) (α δ : ℝ) (q : ℕ) (_ : NeZero q),
      1 ≤ s ∧ 0 < α ∧ α < 1 ∧ 0 < δ ∧ δ < 1 ∧ depthThreshold s α δ ≤ (q : ℝ) ∧
      0 < (canonicalCascadeMeasure q (efficientBucketCounts s α δ q)).real
        {y | EfficientCascadeGood s α δ q (fun i k z ↦ z i k) y} ∧
      (efficientDepth s α δ q : ℝ) ≤
        Real.log ((q : ℝ) / depthThreshold s α δ) / Real.log (1 / depthContraction s α) +
          depthThreshold s α δ / (s : ℝ) + 2 ∧
      canonicalCondExpectedLookup s α δ q ≤
        1 / (1 - depthContraction s α) + depthThreshold s α δ / (s : ℝ) + 1 := by
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := (Real.log_le_log (by norm_num)
    (by linarith [Real.add_one_le_exp (1 : ℝ)])).trans_eq (Real.log_exp 1)
  have hβ_eq : depthBeta 8 (1 / 2) = 1 / (2 + Real.log 2) := by
    rw [depthBeta_def]; push_cast
    rw [show (1 : ℝ) / (1 - 1 / 2) = 2 by norm_num, show (8 : ℝ) / (8 * (2 + Real.log 2)) =
      1 / (2 + Real.log 2) by field_simp [show (2 + Real.log 2 : ℝ) ≠ 0 by linarith]]
    exact min_eq_right ((one_div_le_one_div (by linarith) (by norm_num)).mpr (by linarith))
  have hβ_pos : 0 < depthBeta 8 (1 / 2) := hβ_eq ▸ one_div_pos.mpr (by linarith)
  have hβ_ge : 1 / 3 ≤ depthBeta 8 (1 / 2) :=
    hβ_eq ▸ (one_div_le_one_div (by linarith) (by linarith)).mpr (by linarith)
  have hlog4_le : Real.log (1 / (1 / 4 : ℝ)) ≤ 2 := by
    rw [show (1 : ℝ) / (1 / 4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num; linarith
  have hT : depthThreshold 8 (1 / 2) (1 / 4) ≤ (1000 : ℝ) := by
    rw [depthThreshold_def, max_le_iff]
    exact ⟨(div_le_iff₀ hβ_pos).mpr (by push_cast; nlinarith),
      (div_le_iff₀ (mul_pos (by norm_num) hβ_pos)).mpr (by push_cast; nlinarith)⟩
  have hh := isRandomOracleHash_canonical 1000
    (one_le_efficientBucketCounts 8 (1 / 2) (1 / 4) 1000)
  refine ⟨8, 1 / 2, 1 / 4, 1000, inferInstance, by decide, by norm_num, by norm_num, by norm_num,
    by norm_num, hT, (efficientTable_success_prob_ge (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hh).2.2,
    efficientDepth_le_log (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hT,
    canonicalCondExpectedLookup_of_neZero 8 (1 / 2) (1 / 4) 1000 ▸
      efficientTable_cond_expected_lookup_le (by decide) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hT hh⟩

end Papers.arxiv_2609_39233

end
