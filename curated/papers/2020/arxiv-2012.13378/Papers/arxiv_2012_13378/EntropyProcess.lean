module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Seyyed Ali Hashemi, Marco Mondelli, Arman
Fazeli, Alexander Vardy, John Cioffi, and Andrea Goldsmith, "Parallelism versus Latency in
Simplified Successive-Cancellation Decoding of Polar Codes", arXiv:2012.13378 (v1),
https://arxiv.org/abs/2012.13378v1. Original paper copyright (c) 2020 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CoveringRate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Binary Entropy Inverse, Pruning Exponent Parameters, and HAU Bounding Process

This module formalizes the base-$2$ binary entropy function $h_2$ and its inverse $h_2^{(-1)}$,
the polarization exponent factor
$\gamma h_2^{(-1)}\!\left(\frac{\gamma(\mu+1)-1}{\gamma\mu}\right)$ and its limit as $\gamma \to 1$,
existence of the two-stage pruning parameters $(\gamma_1, \gamma_2, c_2)$, the Appendix A analytic
inequalities, and the Hassani–Alishahi–Urbanke (HAU) weight and bounding process for Hashemi,
Mondelli, Fazeli, Vardy, Cioffi, and Goldsmith, *Parallelism versus Latency in Simplified
Successive-Cancellation Decoding of Polar Codes* (`arXiv:2012.13378v1`).

## Main declarations

- `Papers.arxiv_2012_13378.binEntropyBaseTwo`,
  `Papers.arxiv_2012_13378.binEntropyBaseTwo_one_sixteenth_lt`: base-$2$ binary entropy
  $h_2(x) = -x\log_2 x - (1-x)\log_2(1-x)$ and numerical bound $h_2(1/16) < 2/5$.
- `Papers.arxiv_2012_13378.binEntropyInv`: the inverse binary entropy function
  $h_2^{(-1)} : [0, 1] \to [0, 1/2]$, clamped to $0$ on $(-\infty, 0)$ and $1/2$ on $(1, \infty)$.
- `Papers.arxiv_2012_13378.unpolarizedExpFactor`,
  `Papers.arxiv_2012_13378.tendsto_unpolarizedExpFactor_one`,
  `Papers.arxiv_2012_13378.exists_unpolarizedExpFactor_gt_one`,
  `Papers.arxiv_2012_13378.exists_second_pruning_params`: the polarization exponent factor
  $\gamma\,h_2^{(-1)}\!\left(\frac{\gamma(\mu+1)-1}{\gamma\mu}\right)$, its limit $1/2$ as
  $\gamma \to 1$, and parameter selection for both pruning stages.
- `Papers.arxiv_2012_13378.one_sub_mul_sqrt_two_sub_sq_le`,
  `Papers.arxiv_2012_13378.one_add_mul_two_pow_neg_le`: the analytic inequalities
  $1 - t\sqrt{2 - t^2} \le 2(1 - t)^2$ and
  $(1 + n_0)2^{-n_0} \le \frac{\sqrt{2}}{\ln 2} 2^{-n_0/2}$.
- `Papers.arxiv_2012_13378.onesCount`, `Papers.arxiv_2012_13378.zerosCount`,
  `Papers.arxiv_2012_13378.hauWeight`, `Papers.arxiv_2012_13378.hauProcess`: bit counts on
  `Fin n → Bool`, the HAU weight $w(b)$, and the HAU upper-bounding process together with its
  closed-form representation and double-exponential threshold equivalences.

## Source correspondence

- `Papers.arxiv_2012_13378.binEntropyBaseTwo`, `Papers.arxiv_2012_13378.binEntropyInv`,
  `Papers.arxiv_2012_13378.unpolarizedExpFactor` ↔ Lemma 1 (,
  Equation (14)) and Section III (`\eqref{eq:suff_conditions1}`–`\eqref{eq:limit}`).
- `Papers.arxiv_2012_13378.exists_unpolarizedExpFactor_gt_one` ↔ `\eqref{eq:suff_conditions1}`
  (Equation (15), Section III).
- `Papers.arxiv_2012_13378.exists_second_pruning_params` ↔ `\eqref{eq:suff_conditions2}`
  (Equation (16), Section III).
- `Papers.arxiv_2012_13378.tendsto_unpolarizedExpFactor_one` ↔ `\eqref{eq:limit}` (Equation (18),
  Section III).
- `Papers.arxiv_2012_13378.one_add_mul_two_pow_neg_le` ↔ `\eqref{eq:Zn0n11}` (Equation (28),
  Appendix A).
- `Papers.arxiv_2012_13378.one_sub_mul_sqrt_two_sub_sq_le` ↔ Equations (31)–(33) (Appendix A).
- `Papers.arxiv_2012_13378.hauWeight`, `Papers.arxiv_2012_13378.hauProcess` ↔
  `\eqref{eq:lemma22}` (Equation (27), Appendix A).

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2012_13378

/-! ### Part 1: Binary Entropy Function $h_2$ and Its Inverse $h_2^{(-1)} : [0, 1] \to [0, 1/2]$ -/

/-- Base-$2$ binary entropy function $h_2(x) = -x\log_2 x - (1-x)\log_2(1-x)$, defined as
`Real.qaryEntropyBase 2 x`. -/
noncomputable def binEntropyBaseTwo (x : ℝ) : ℝ :=
  Real.qaryEntropyBase 2 x

lemma binEntropyBaseTwo_def (x : ℝ) : binEntropyBaseTwo x = Real.qaryEntropyBase 2 x := by rfl

/-- Logarithmic expansion $h_2(x) = -x\log_2 x - (1-x)\log_2(1-x)$. -/
theorem binEntropyBaseTwo_eq_logb (x : ℝ) :
    binEntropyBaseTwo x = -x * Real.logb 2 x - (1 - x) * Real.logb 2 (1 - x) := by
  rw [binEntropyBaseTwo_def, Real.qaryEntropyBase_eq_logb]; push_cast
  have h1 : (2 : ℝ) - 1 = 1 := by norm_num
  rw [h1, Real.logb_one]; ring

/-- Value of $h_2$ at $0$: $h_2(0) = 0$. -/
@[simp]
theorem binEntropyBaseTwo_zero : binEntropyBaseTwo 0 = 0 := by simp [binEntropyBaseTwo_def]

/-- Value of $h_2$ at $1/2$: $h_2(1/2) = 1$. -/
theorem binEntropyBaseTwo_half : binEntropyBaseTwo (1 / 2) = 1 := Real.qaryEntropyBase_two_half

/-- Value of $h_2$ at $1$: $h_2(1) = 0$. -/
@[simp]
theorem binEntropyBaseTwo_one : binEntropyBaseTwo 1 = 0 := by rw [binEntropyBaseTwo_eq_logb]; simp

/-- Symmetry of the binary entropy function: $h_2(1 - x) = h_2(x)$. -/
theorem binEntropyBaseTwo_one_sub (x : ℝ) : binEntropyBaseTwo (1 - x) = binEntropyBaseTwo x := by
  rw [binEntropyBaseTwo_eq_logb, binEntropyBaseTwo_eq_logb, show 1 - (1 - x) = x by ring]; ring

/-- Nonnegativity of $h_2(x)$ on $[0, 1]$. -/
theorem binEntropyBaseTwo_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ binEntropyBaseTwo x :=
  Real.qaryEntropyBase_nonneg 2 hx0 hx1

/-- Upper bound $h_2(x) \le 1$ on $[0, 1]$. -/
theorem binEntropyBaseTwo_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : binEntropyBaseTwo x ≤ 1 :=
  Real.qaryEntropyBase_le_one (by decide) hx0 hx1

/-- Continuity of `binEntropyBaseTwo` on $\mathbb{R}$. -/
@[fun_prop]
theorem binEntropyBaseTwo_continuous : Continuous binEntropyBaseTwo :=
  Real.qaryEntropyBase_continuous 2

/-- Continuity of `binEntropyBaseTwo` on $[0, 1/2]$. -/
theorem binEntropyBaseTwo_continuousOn : ContinuousOn binEntropyBaseTwo (Icc 0 (1 / 2)) :=
  binEntropyBaseTwo_continuous.continuousOn

/-- Strict monotonicity of `binEntropyBaseTwo` on $[0, 1/2]$. -/
theorem binEntropyBaseTwo_strictMonoOn : StrictMonoOn binEntropyBaseTwo (Icc 0 (1 / 2)) := by
  have h := Real.qaryEntropyBase_strictMonoOn (q := 2) (by decide)
  rwa [show (1 - 1 / ((2 : ℕ) : ℝ)) = 1 / 2 by norm_num] at h

/-- Numerical upper bound $h_2(1 / 16) < 2 / 5$. -/
theorem binEntropyBaseTwo_one_sixteenth_lt : binEntropyBaseTwo (1 / 16) < 2 / 5 := by
  rw [binEntropyBaseTwo_eq_logb]
  have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hlog1 : Real.logb 2 (1 / 16 : ℝ) = -4 := by
    have hpow : (1 / 16 : ℝ) = ((2 : ℝ) ^ (4 : ℕ))⁻¹ := by norm_num
    have hlogb2 : Real.logb 2 2 = 1 := div_self hlog2_pos.ne'
    rw [hpow, Real.logb_inv, Real.logb_pow, hlogb2]
    norm_num
  have hlog15 : -Real.logb 2 (1 - 1 / 16 : ℝ) < 1 / 10 := by
    have hsub : (1 - 1 / 16 : ℝ) = (16 / 15 : ℝ)⁻¹ := by norm_num
    rw [hsub, Real.logb, Real.log_inv, neg_div, neg_neg, div_lt_iff₀ hlog2_pos]
    have hle := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16 / 15)
    linarith
  linarith

/-- Intermediate value existence for $h_2$: every $y \in [0, 1]$ is attained by
`binEntropyBaseTwo` at some $x \in [0, 1/2]$. -/
theorem exists_binEntropyBaseTwo_eq {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ∃ x ∈ Icc (0 : ℝ) (1 / 2), binEntropyBaseTwo x = y := by
  have hivt := intermediate_value_Icc (by norm_num) binEntropyBaseTwo_continuousOn
  rw [binEntropyBaseTwo_zero, binEntropyBaseTwo_half] at hivt
  exact hivt ⟨hy0, hy1⟩

/-- Inverse binary entropy function $h_2^{(-1)} : \mathbb{R} \to [0, 1/2]$: for $y \in [0, 1]$,
returns the unique $x \in [0, 1/2]$ such that $h_2(x) = y$, and clamps to $0$ for $y < 0$ and
$1/2$ for $y > 1$. -/
noncomputable def binEntropyInv (y : ℝ) : ℝ :=
  if hy : y ∈ Icc (0 : ℝ) 1 then
    Classical.choose (exists_binEntropyBaseTwo_eq hy.1 hy.2)
  else if y < 0 then 0 else 1 / 2

/-- For every $y \in \mathbb{R}$, `binEntropyInv y` lies in $[0, 1/2]$. -/
theorem binEntropyInv_mem_Icc (y : ℝ) : binEntropyInv y ∈ Icc (0 : ℝ) (1 / 2) := by
  unfold binEntropyInv
  split_ifs with hy
  · exact (Classical.choose_spec (exists_binEntropyBaseTwo_eq hy.1 hy.2)).1
  · exact ⟨le_rfl, by norm_num⟩
  · exact ⟨by norm_num, le_rfl⟩

/-- Nonnegativity of `binEntropyInv`. -/
theorem binEntropyInv_nonneg (y : ℝ) : 0 ≤ binEntropyInv y := (binEntropyInv_mem_Icc y).1

/-- Upper bound `binEntropyInv y ≤ 1 / 2`. -/
theorem binEntropyInv_le_half (y : ℝ) : binEntropyInv y ≤ 1 / 2 := (binEntropyInv_mem_Icc y).2

/-- Right-inverse identity $h_2(h_2^{(-1)}(y)) = y$ for $y \in [0, 1]$. -/
@[simp]
theorem binEntropyBaseTwo_binEntropyInv {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    binEntropyBaseTwo (binEntropyInv y) = y := by
  have hy : y ∈ Icc (0 : ℝ) 1 := ⟨hy0, hy1⟩
  have hdef : binEntropyInv y = Classical.choose (exists_binEntropyBaseTwo_eq hy.1 hy.2) := by
    unfold binEntropyInv; simp [hy]
  rw [hdef]; exact (Classical.choose_spec (exists_binEntropyBaseTwo_eq hy.1 hy.2)).2

/-- Left-inverse identity $h_2^{(-1)}(h_2(x)) = x$ for $x \in [0, 1/2]$. -/
theorem binEntropyInv_binEntropyBaseTwo {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    binEntropyInv (binEntropyBaseTwo x) = x := by
  have hx1' : x ≤ 1 := by linarith
  exact binEntropyBaseTwo_strictMonoOn.injOn
    (binEntropyInv_mem_Icc (binEntropyBaseTwo x)) ⟨hx0, hx1⟩
    (binEntropyBaseTwo_binEntropyInv (binEntropyBaseTwo_nonneg hx0 hx1')
      (binEntropyBaseTwo_le_one hx0 hx1'))

/-- Value of $h_2^{(-1)}$ at $0$: $h_2^{(-1)}(0) = 0$. -/
@[simp]
theorem binEntropyInv_zero : binEntropyInv 0 = 0 := by
  have h := binEntropyInv_binEntropyBaseTwo (x := 0) le_rfl (by norm_num)
  rwa [binEntropyBaseTwo_zero] at h

/-- Value of $h_2^{(-1)}$ at $1$: $h_2^{(-1)}(1) = 1 / 2$. -/
@[simp]
theorem binEntropyInv_one : binEntropyInv 1 = 1 / 2 := by
  have h := binEntropyInv_binEntropyBaseTwo (x := 1 / 2) (by norm_num) le_rfl
  rwa [binEntropyBaseTwo_half] at h

lemma binEntropyInv_of_nonpos {y : ℝ} (hy : y ≤ 0) : binEntropyInv y = 0 := by
  rcases lt_or_eq_of_le hy with hlt | rfl
  · have hnot : y ∉ Icc (0 : ℝ) 1 := fun h ↦ not_lt_of_ge h.1 hlt
    unfold binEntropyInv; simp [hnot, hlt]
  · exact binEntropyInv_zero

lemma binEntropyInv_of_one_le {y : ℝ} (hy : 1 ≤ y) : binEntropyInv y = 1 / 2 := by
  rcases lt_or_eq_of_le hy with hgt | rfl
  · have hnot : y ∉ Icc (0 : ℝ) 1 := fun h ↦ not_lt_of_ge h.2 hgt
    have hnot_lt : ¬(y < 0) := by linarith
    unfold binEntropyInv; simp [hnot, hnot_lt]
  · exact binEntropyInv_one

/-- Strict monotonicity of `binEntropyInv` on $[0, 1]$. -/
theorem binEntropyInv_strictMonoOn : StrictMonoOn binEntropyInv (Icc 0 1) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  by_contra! hge
  have hmono := binEntropyBaseTwo_strictMonoOn.monotoneOn
    (binEntropyInv_mem_Icc y₂) (binEntropyInv_mem_Icc y₁) hge
  rw [binEntropyBaseTwo_binEntropyInv hy₂.1 hy₂.2,
    binEntropyBaseTwo_binEntropyInv hy₁.1 hy₁.2] at hmono
  linarith

/-- Global monotonicity of `binEntropyInv` on $\mathbb{R}$. -/
theorem binEntropyInv_monotone : Monotone binEntropyInv := by
  intro y₁ y₂ hle
  by_cases hy₁ : y₁ ≤ 0
  · rw [binEntropyInv_of_nonpos hy₁]; exact binEntropyInv_nonneg y₂
  · by_cases hy₂ : 1 ≤ y₂
    · rw [binEntropyInv_of_one_le hy₂]; exact binEntropyInv_le_half y₁
    · push Not at hy₁ hy₂
      exact binEntropyInv_strictMonoOn.monotoneOn
        ⟨hy₁.le, by linarith⟩ ⟨by linarith, hy₂.le⟩ hle

/-- For $y \in (0, 1)$, `binEntropyInv y` lies strictly inside $(0, 1/2)$. -/
theorem binEntropyInv_mem_Ioo {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    binEntropyInv y ∈ Ioo (0 : ℝ) (1 / 2) := by
  constructor
  · rw [← binEntropyInv_zero]
    exact binEntropyInv_strictMonoOn ⟨le_rfl, by norm_num⟩ ⟨hy0.le, hy1.le⟩ hy0
  · rw [← binEntropyInv_one]
    exact binEntropyInv_strictMonoOn ⟨hy0.le, hy1.le⟩ ⟨by norm_num, le_rfl⟩ hy1

/-- Continuity of `binEntropyInv` on $\mathbb{R}$. -/
@[fun_prop]
theorem binEntropyInv_continuous : Continuous binEntropyInv := by
  rw [Metric.continuous_iff]
  intro y ε hε
  have hx0 : 0 ≤ binEntropyInv y := binEntropyInv_nonneg y
  have hx1 : binEntropyInv y ≤ 1 / 2 := binEntropyInv_le_half y
  have hupper : ∃ δ₁ > 0, ∀ y', y' < y + δ₁ → binEntropyInv y' < binEntropyInv y + ε := by
    by_cases htop : 1 / 2 < binEntropyInv y + ε / 2
    · exact ⟨1, zero_lt_one, fun y' _ ↦ by linarith [binEntropyInv_le_half y']⟩
    · push Not at htop
      set y₂ := binEntropyBaseTwo (binEntropyInv y + ε / 2)
      have hy₂_eq : binEntropyInv y₂ = binEntropyInv y + ε / 2 :=
        binEntropyInv_binEntropyBaseTwo (by linarith) htop
      have hy_lt_y₂ : y < y₂ := by
        by_contra! hge; linarith [binEntropyInv_monotone hge]
      refine ⟨y₂ - y, sub_pos.mpr hy_lt_y₂, fun y' hy' ↦ ?_⟩
      linarith [binEntropyInv_monotone (by linarith : y' ≤ y₂)]
  have hlower : ∃ δ₂ > 0, ∀ y', y - δ₂ < y' → binEntropyInv y - ε < binEntropyInv y' := by
    by_cases hbot : binEntropyInv y - ε / 2 < 0
    · exact ⟨1, zero_lt_one, fun y' _ ↦ by linarith [binEntropyInv_nonneg y']⟩
    · push Not at hbot
      set y₁ := binEntropyBaseTwo (binEntropyInv y - ε / 2)
      have hy₁_eq : binEntropyInv y₁ = binEntropyInv y - ε / 2 :=
        binEntropyInv_binEntropyBaseTwo hbot (by linarith)
      have hy₁_lt_y : y₁ < y := by
        by_contra! hle; linarith [binEntropyInv_monotone hle]
      refine ⟨y - y₁, sub_pos.mpr hy₁_lt_y, fun y' hy' ↦ ?_⟩
      linarith [binEntropyInv_monotone (by linarith : y₁ ≤ y')]
  rcases hupper with ⟨δ₁, hδ₁, H₁⟩
  rcases hlower with ⟨δ₂, hδ₂, H₂⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y' hy' ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hy' ⊢
  exact ⟨by linarith [H₂ y' (by linarith [min_le_right δ₁ δ₂])],
    by linarith [H₁ y' (by linarith [min_le_left δ₁ δ₂])]⟩

/-- Continuity of `binEntropyInv` on $[0, 1]$. -/
theorem binEntropyInv_continuousOn : ContinuousOn binEntropyInv (Icc 0 1) :=
  binEntropyInv_continuous.continuousOn

/-- The polarization exponent factor
$\gamma\,h_2^{(-1)}\!\left(\frac{\gamma(\mu+1)-1}{\gamma\mu}\right)$ appearing in the refined
unpolarized-channel bound and the tree-pruning conditions. -/
noncomputable def unpolarizedExpFactor (μ γ : ℝ) : ℝ :=
  γ * binEntropyInv ((γ * (μ + 1) - 1) / (γ * μ))

lemma unpolarizedExpFactor_def (μ γ : ℝ) :
    unpolarizedExpFactor μ γ = γ * binEntropyInv ((γ * (μ + 1) - 1) / (γ * μ)) := by rfl

/-- For $\mu > 0$ and $\gamma \in (1 / (1 + \mu), 1)$, the ratio
$\frac{\gamma(\mu + 1) - 1}{\gamma\mu}$ lies in $(0, 1)$. -/
theorem div_mem_Ioo_of_mem_Ioo {μ γ : ℝ} (hμ : 0 < μ) (hγ : γ ∈ Ioo (1 / (1 + μ)) 1) :
    (γ * (μ + 1) - 1) / (γ * μ) ∈ Ioo (0 : ℝ) 1 := by
  have h1μ : 0 < 1 + μ := by linarith
  have hγμ : 0 < γ * μ := mul_pos (lt_trans (by positivity) hγ.1) hμ
  have hnum_pos : 0 < γ * (μ + 1) - 1 := by linarith [(div_lt_iff₀ h1μ).mp hγ.1]
  exact ⟨div_pos hnum_pos hγμ, (div_lt_one hγμ).mpr (by linarith [hγ.2])⟩

/-- For $\mu > 0$ and $\gamma \in (1 / (1 + \mu), 1)$,
$h_2^{(-1)}\!\left(\frac{\gamma(\mu + 1) - 1}{\gamma\mu}\right) \in (0, 1/2)$. -/
theorem binEntropyInv_arg_mem_Ioo {μ γ : ℝ} (hμ : 0 < μ) (hγ : γ ∈ Ioo (1 / (1 + μ)) 1) :
    binEntropyInv ((γ * (μ + 1) - 1) / (γ * μ)) ∈ Ioo (0 : ℝ) (1 / 2) :=
  binEntropyInv_mem_Ioo (div_mem_Ioo_of_mem_Ioo hμ hγ).1 (div_mem_Ioo_of_mem_Ioo hμ hγ).2

/-- For $\mu > 0$ and $\gamma \in (1 / (1 + \mu), 1)$, `unpolarizedExpFactor μ γ` is strictly
positive. -/
theorem unpolarizedExpFactor_pos {μ γ : ℝ} (hμ : 0 < μ) (hγ : γ ∈ Ioo (1 / (1 + μ)) 1) :
    0 < unpolarizedExpFactor μ γ :=
  mul_pos (lt_trans (by positivity) hγ.1) (binEntropyInv_arg_mem_Ioo hμ hγ).1

/-- For $\mu > 0$ and $\gamma \in (1 / (1 + \mu), 1)$, setting
$\epsilon = h_2^{(-1)}\!\left(\frac{\gamma(\mu + 1) - 1}{\gamma\mu}\right)$ satisfies
$1 - h_2(\epsilon) = \frac{1 - \gamma}{\gamma\mu}$. -/
theorem one_sub_binEntropyBaseTwo_binEntropyInv {μ γ : ℝ} (hμ : 0 < μ)
    (hγ : γ ∈ Ioo (1 / (1 + μ)) 1) :
    1 - binEntropyBaseTwo (binEntropyInv ((γ * (μ + 1) - 1) / (γ * μ))) =
      (1 - γ) / (γ * μ) := by
  have harg := div_mem_Ioo_of_mem_Ioo hμ hγ
  have hγ0 : γ ≠ 0 := (lt_trans (by positivity) hγ.1).ne'
  have hμ0 : μ ≠ 0 := hμ.ne'
  rw [binEntropyBaseTwo_binEntropyInv harg.1.le harg.2.le]; field_simp [hγ0, hμ0]; ring

/-- At $\gamma = 1$ (for $\mu \ne 0$), `unpolarizedExpFactor μ 1 = 1 / 2`. -/
@[simp]
theorem unpolarizedExpFactor_one {μ : ℝ} (hμ : μ ≠ 0) : unpolarizedExpFactor μ 1 = 1 / 2 := by
  rw [unpolarizedExpFactor_def, show (1 * (μ + 1) - 1) / (1 * μ) = 1 by field_simp [hμ]; ring,
    binEntropyInv_one, one_mul]

/-- As $\gamma \to 1$, the polarization exponent factor
$\gamma\,h_2^{(-1)}\!\left(\frac{\gamma(\mu+1)-1}{\gamma\mu}\right)$ converges to $1 / 2$. -/
theorem tendsto_unpolarizedExpFactor_one {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (unpolarizedExpFactor μ) (nhds 1) (nhds (1 / 2)) := by
  rw [← unpolarizedExpFactor_one hμ.ne']
  refine (continuousAt_id.mul (binEntropyInv_continuous.continuousAt.comp ?_)).tendsto
  exact ((continuousAt_id.mul continuousAt_const).sub continuousAt_const).div
    (continuousAt_id.mul continuousAt_const) (by simpa using hμ.ne')

/-- For any $\mu > 0$ and $\epsilon > 0$, there exists $\gamma_1 \in (1 / (1 + \mu), 1)$ such that
$(2 + \epsilon)\,\gamma_1\,h_2^{(-1)}\!\left(\frac{\gamma_1(\mu+1)-1}{\gamma_1\mu}\right) > 1$. -/
theorem exists_unpolarizedExpFactor_gt_one {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε) :
    ∃ γ₁ ∈ Ioo (1 / (1 + μ)) 1, 1 < (2 + ε) * unpolarizedExpFactor μ γ₁ := by
  have hlim : Tendsto (fun γ ↦ (2 + ε) * unpolarizedExpFactor μ γ)
      (nhds 1) (nhds ((2 + ε) * (1 / 2))) :=
    tendsto_const_nhds.mul (tendsto_unpolarizedExpFactor_one hμ)
  rcases Metric.tendsto_nhds_nhds.mp hlim (ε / 4) (by positivity) with ⟨δ, hδ, Hδ⟩
  have h1μ_lt : 1 / (1 + μ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let m : ℝ := (1 / (1 + μ) + 1) / 2
  have hm_gt : 1 / (1 + μ) < m := by change 1 / (1 + μ) < (1 / (1 + μ) + 1) / 2; linarith
  have hm_lt : m < 1 := by change (1 / (1 + μ) + 1) / 2 < 1; linarith
  let γ₁ : ℝ := max m (1 - δ / 2)
  have hγ₁_lt : γ₁ < 1 := max_lt hm_lt (by linarith)
  have hγ₁_ge : 1 - δ / 2 ≤ γ₁ := le_max_right m (1 - δ / 2)
  have hdist : dist γ₁ 1 < δ := by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hclose := Hδ hdist; rw [Real.dist_eq, abs_lt] at hclose
  exact ⟨γ₁, ⟨lt_of_lt_of_le hm_gt (le_max_left _ _), hγ₁_lt⟩, by linarith⟩

/-- For any $\mu > 0$, there exist $\gamma_2 \in (1 / (1 + \mu), 1)$ and $c_2 > 0$ such that
$c_2\,\gamma_2\,h_2^{(-1)}\!\left(\frac{\gamma_2(\mu+1)-1}{\gamma_2\mu}\right) > 1$ and
$c_2 (1 - \gamma_2) / \mu > 1$. -/
theorem exists_second_pruning_params {μ : ℝ} (hμ : 0 < μ) :
    ∃ γ₂ ∈ Set.Ioo (1 / (1 + μ)) 1, ∃ c₂ > 0,
      1 < c₂ * unpolarizedExpFactor μ γ₂ ∧ 1 < c₂ * (1 - γ₂) / μ := by
  have h1μ_lt : 1 / (1 + μ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let γ₂ : ℝ := (1 / (1 + μ) + 1) / 2
  have hγ₂ : γ₂ ∈ Set.Ioo (1 / (1 + μ)) 1 :=
    ⟨by change 1 / (1 + μ) < (1 / (1 + μ) + 1) / 2; linarith,
     by change (1 / (1 + μ) + 1) / 2 < 1; linarith⟩
  have hu : 0 < unpolarizedExpFactor μ γ₂ := unpolarizedExpFactor_pos hμ hγ₂
  have h1γ₂ : 0 < 1 - γ₂ := sub_pos.mpr hγ₂.2
  let c₂ : ℝ := max (2 / unpolarizedExpFactor μ γ₂) (2 * μ / (1 - γ₂))
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨γ₂, hγ₂, c₂, hc₂_pos, ?_, ?_⟩
  · have hle := mul_le_mul_of_nonneg_right (le_max_left (2 / unpolarizedExpFactor μ γ₂)
      (2 * μ / (1 - γ₂))) hu.le
    rw [div_mul_cancel₀ 2 hu.ne'] at hle
    linarith
  · rw [lt_div_iff₀ hμ, one_mul]
    have hle := mul_le_mul_of_nonneg_right (le_max_right (2 / unpolarizedExpFactor μ γ₂)
      (2 * μ / (1 - γ₂))) h1γ₂.le
    rw [div_mul_cancel₀ (2 * μ) h1γ₂.ne'] at hle
    linarith

/-! ### Part 2: Analytic Inequalities -/

/-- For every $t \in [0, 1]$, $1 - t\sqrt{2 - t^2} \le 2(1 - t)^2$. -/
theorem one_sub_mul_sqrt_two_sub_sq_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 - t * Real.sqrt (2 - t ^ 2) ≤ 2 * (1 - t) ^ 2 := by
  have h2t : 0 ≤ 2 - t ^ 2 := by nlinarith
  have hB : 0 ≤ t * Real.sqrt (2 - t ^ 2) := by positivity
  by_cases hA : 1 - 2 * (1 - t) ^ 2 ≤ 0
  · linarith
  · push Not at hA
    have hsq : (1 - 2 * (1 - t) ^ 2) ^ 2 ≤ (t * Real.sqrt (2 - t ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h2t]
      have hdiff : t ^ 2 * (2 - t ^ 2) - (1 - 2 * (1 - t) ^ 2) ^ 2 =
          (1 - t) ^ 3 * (5 * t - 1) := by ring
      have h5t : 0 ≤ 5 * t - 1 := by by_contra! hlt; nlinarith [sq_nonneg (5 * t - 1)]
      have hpos : 0 ≤ (1 - t) ^ 3 * (5 * t - 1) := mul_nonneg (pow_nonneg (by linarith) 3) h5t
      linarith
    nlinarith

private lemma sq_add_one_le_four_mul_two_pow (n₀ : ℕ) : (1 + n₀) ^ 2 ≤ 4 * 2 ^ n₀ := by
  induction n₀ with
  | zero => decide
  | succ n ih =>
    rcases n with _ | _ | m
    · decide
    · decide
    · have hstep : (1 + (m + 2 + 1)) ^ 2 ≤ 2 * (1 + (m + 2)) ^ 2 := by
        calc (1 + (m + 2 + 1)) ^ 2 = m ^ 2 + 8 * m + 16 := by ring
          _ ≤ 2 * m ^ 2 + 12 * m + 18 := by omega
          _ = 2 * (1 + (m + 2)) ^ 2 := by ring
      exact (hstep.trans (Nat.mul_le_mul_left 2 ih)).trans_eq (by ring)

/-- For every $n_0 \in \mathbb{N}$,
$(1 + n_0) 2^{-n_0} \le \frac{\sqrt{2}}{\ln 2} 2^{-n_0 / 2}$. -/
theorem one_add_mul_two_pow_neg_le (n₀ : ℕ) :
    ((1 : ℝ) + (n₀ : ℝ)) * (2 : ℝ) ^ (-(n₀ : ℝ)) ≤
      (Real.sqrt 2 / Real.log 2) * (2 : ℝ) ^ (-(n₀ : ℝ) / 2) := by
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_lt : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
  have hlog_sq : (Real.log 2) ^ 2 ≤ 1 / 2 := by
    have : (Real.log 2) ^ 2 ≤ (7 / 10 : ℝ) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos hlog_pos, abs_of_pos (by norm_num)]; exact hlog_lt.le)
    linarith
  have hnat_real : (1 + (n₀ : ℝ)) ^ 2 ≤ 4 * (2 : ℝ) ^ n₀ := by
    exact_mod_cast sq_add_one_le_four_mul_two_pow n₀
  have hA_nonneg : 0 ≤ (1 + (n₀ : ℝ)) * Real.log 2 := by positivity
  have hB_pos : 0 < Real.sqrt 2 * (2 : ℝ) ^ ((n₀ : ℝ) / 2) := by positivity
  have hsq_le : ((1 + (n₀ : ℝ)) * Real.log 2) ^ 2 ≤
      (Real.sqrt 2 * (2 : ℝ) ^ ((n₀ : ℝ) / 2)) ^ 2 := by
    have hB_sq : (Real.sqrt 2 * (2 : ℝ) ^ ((n₀ : ℝ) / 2)) ^ 2 = 2 * (2 : ℝ) ^ n₀ := by
      rw [mul_pow, Real.sq_sqrt (by norm_num),
        ← Real.rpow_natCast ((2 : ℝ) ^ ((n₀ : ℝ) / 2)) 2,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast (2 : ℝ) n₀]
      congr 2; push_cast; ring
    rw [mul_pow, hB_sq]
    exact (mul_le_mul hnat_real hlog_sq (by positivity) (by positivity)).trans_eq (by ring)
  have hdiv : 1 + (n₀ : ℝ) ≤ (Real.sqrt 2 / Real.log 2) * (2 : ℝ) ^ ((n₀ : ℝ) / 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog_pos]; nlinarith
  refine (mul_le_mul_of_nonneg_right hdiv (by positivity : 0 ≤ (2 : ℝ) ^ (-(n₀ : ℝ)))).trans_eq ?_
  rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 2; ring

/-! ### Part 3: Bit Counts, HAU Weight, and Hassani–Alishahi–Urbanke Bounding Process -/

/-- Number of `true` ($1$) coordinates $\sum_{i=1}^n B_i$ in a bit vector
$b : \mathrm{Fin}\,n \to \mathrm{Bool}$. -/
def onesCount {n : ℕ} (b : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ b i = true).card

lemma onesCount_def {n : ℕ} (b : Fin n → Bool) :
    onesCount b = (Finset.univ.filter fun i : Fin n ↦ b i = true).card := by rfl

/-- Number of `false` ($0$) coordinates in a bit vector
$b : \mathrm{Fin}\,n \to \mathrm{Bool}$. -/
def zerosCount {n : ℕ} (b : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ b i = false).card

lemma zerosCount_def {n : ℕ} (b : Fin n → Bool) :
    zerosCount b = (Finset.univ.filter fun i : Fin n ↦ b i = false).card := by rfl

@[simp]
lemma onesCount_zero (b : Fin 0 → Bool) : onesCount b = 0 := by simp [onesCount]

@[simp]
lemma zerosCount_zero (b : Fin 0 → Bool) : zerosCount b = 0 := by simp [zerosCount]

/-- Flipping every bit of $b$ turns `onesCount` into `zerosCount`. -/
@[simp]
theorem onesCount_not {n : ℕ} (b : Fin n → Bool) :
    onesCount (fun i ↦ !b i) = zerosCount b := by simp [onesCount, zerosCount]

/-- Flipping every bit of $b$ turns `zerosCount` into `onesCount`. -/
@[simp]
theorem zerosCount_not {n : ℕ} (b : Fin n → Bool) :
    zerosCount (fun i ↦ !b i) = onesCount b := by simp [onesCount, zerosCount]

/-- The number of ones and the number of zeros in $b : \mathrm{Fin}\,n \to \mathrm{Bool}$ sum to
$n$. -/
theorem onesCount_add_zerosCount {n : ℕ} (b : Fin n → Bool) :
    onesCount b + zerosCount b = n := by
  rw [onesCount_def, zerosCount_def]
  have hcompl : (Finset.univ.filter fun i : Fin n ↦ b i = false) =
      (Finset.univ.filter fun i : Fin n ↦ ¬(b i = true)) := by ext i; simp
  rw [hcompl, Finset.card_filter_add_card_filter_not, Finset.card_fin]

lemma onesCount_succ_front {n : ℕ} (b : Fin (n + 1) → Bool) :
    onesCount b = (if b 0 = true then 1 else 0) + onesCount (fun i : Fin n ↦ b i.succ) := by
  rw [onesCount_def, onesCount_def, Fin.univ_succ, Finset.filter_cons]
  split_ifs with h0
  · rw [Finset.card_cons, Finset.filter_map, Finset.card_map, add_comm]; rfl
  · rw [Finset.filter_map, Finset.card_map, zero_add]; rfl

lemma onesCount_succ_back {n : ℕ} (b : Fin (n + 1) → Bool) :
    onesCount b = onesCount (Fin.init b) + (if b (Fin.last n) = true then 1 else 0) := by
  rw [onesCount_def, onesCount_def, Fin.univ_castSuccEmb, Finset.filter_cons]
  split_ifs with hlast
  · rw [Finset.card_cons, Finset.filter_map, Finset.card_map]; rfl
  · rw [Finset.filter_map, Finset.card_map, add_zero]; rfl

/-- The Hassani–Alishahi–Urbanke (HAU) weight $w(b) \ge 0$ of a bit sequence
$b : \mathrm{Fin}\,n \to \mathrm{Bool}$, defined recursively from the front by
$w(\mathrm{true} :: b') = w(b') / 2$ and $w(\mathrm{false} :: b') = 1 + w(b')$. -/
noncomputable def hauWeight : ∀ {n : ℕ}, (Fin n → Bool) → ℝ
  | 0, _ => 0
  | _ + 1, b =>
    if b 0 = true then hauWeight (fun i ↦ b i.succ) / 2
    else 1 + hauWeight (fun i ↦ b i.succ)

@[simp]
lemma hauWeight_zero (b : Fin 0 → Bool) : hauWeight b = 0 := by rfl

lemma hauWeight_succ {n : ℕ} (b : Fin (n + 1) → Bool) :
    hauWeight b = if b 0 = true then hauWeight (fun i ↦ b i.succ) / 2
      else 1 + hauWeight (fun i ↦ b i.succ) := by rfl

/-- The HAU weight is always nonnegative. -/
theorem hauWeight_nonneg {n : ℕ} (b : Fin n → Bool) : 0 ≤ hauWeight b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hauWeight_succ]; have h := ih (fun i ↦ b i.succ); split_ifs <;> linarith

/-- The Hassani–Alishahi–Urbanke upper-bounding process on bit paths
$b : \mathrm{Fin}\,n \to \mathrm{Bool}$ starting from initial value $x$: squares when the current
step is `true` ($B_k = 1$) and doubles when the current step is `false` ($B_k = 0$). -/
def hauProcess (x : ℝ) : ∀ {n : ℕ}, (Fin n → Bool) → ℝ
  | 0, _ => x
  | n + 1, b =>
    if b (Fin.last n) = true then (hauProcess x (Fin.init b)) ^ 2
    else 2 * hauProcess x (Fin.init b)

@[simp]
lemma hauProcess_zero (x : ℝ) (b : Fin 0 → Bool) : hauProcess x b = x := by rfl

lemma hauProcess_succ (x : ℝ) {n : ℕ} (b : Fin (n + 1) → Bool) :
    hauProcess x b = if b (Fin.last n) = true then (hauProcess x (Fin.init b)) ^ 2
      else 2 * hauProcess x (Fin.init b) := by rfl

/-- Nonnegativity of `hauProcess x b` for $x \ge 0$. -/
theorem hauProcess_nonneg {n : ℕ} {x : ℝ} (hx : 0 ≤ x) (b : Fin n → Bool) :
    0 ≤ hauProcess x b := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [hauProcess_succ]; have h := ih (Fin.init b); split_ifs <;> positivity

/-- Monotonicity of `hauProcess x b` with respect to the starting value $x \ge 0$. -/
theorem hauProcess_mono {n : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (b : Fin n → Bool) :
    hauProcess x b ≤ hauProcess y b := by
  induction n with
  | zero => exact hxy
  | succ n ih =>
    rw [hauProcess_succ, hauProcess_succ]
    have hinit := ih (Fin.init b); have hnn := hauProcess_nonneg hx (Fin.init b)
    split_ifs
    · exact pow_le_pow_left₀ hnn hinit 2
    · linarith

private lemma hauWeight_init_step {n : ℕ} (b : Fin (n + 1) → Bool) :
    hauWeight b = hauWeight (Fin.init b) +
      if b (Fin.last n) = true then 0 else (1 / 2 : ℝ) ^ onesCount (Fin.init b) := by
  induction n with
  | zero =>
    rw [hauWeight_succ]; have h0 : (0 : Fin 1) = Fin.last 0 := rfl; rw [h0]; simp
  | succ n ih =>
    rw [hauWeight_succ (n := n + 1) b, hauWeight_succ (n := n) (Fin.init b)]
    have hinit0 : Fin.init b 0 = b 0 := rfl
    have htail_init : (fun i : Fin n ↦ (Fin.init b) i.succ) =
        Fin.init (fun i : Fin (n + 1) ↦ b i.succ) := by ext i; rfl
    have htail_last : b (Fin.last n).succ = b (Fin.last (n + 1)) := rfl
    rw [hinit0, htail_init]
    have ih_tail := ih (fun i : Fin (n + 1) ↦ b i.succ); rw [htail_last] at ih_tail
    have hones := onesCount_succ_front (Fin.init b); rw [hinit0, htail_init] at hones
    rw [ih_tail, hones]
    split_ifs
    · ring
    · rw [pow_add, pow_one]; ring
    · ring
    · rw [zero_add]; ring

/-- Exact closed-form representation of `hauProcess x b` in terms of `hauWeight b` and
`onesCount b`:
$\mathrm{hauProcess}(x, b) = (x \cdot 2^{\mathrm{hauWeight}(b)})^{2^{\mathrm{onesCount}(b)}}$. -/
theorem hauProcess_eq_mul_two_rpow_hauWeight_pow {n : ℕ} (x : ℝ) (b : Fin n → Bool) :
    hauProcess x b = (x * (2 : ℝ) ^ hauWeight b) ^ (2 ^ onesCount b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hauProcess_succ, hauWeight_init_step, onesCount_succ_back]
    split_ifs with hlast
    · rw [ih (Fin.init b), add_zero, ← pow_mul, ← pow_succ]
    · rw [ih (Fin.init b), add_zero, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      have hpow2 :
          ((2 : ℝ) ^ ((1 / 2 : ℝ) ^ onesCount (Fin.init b))) ^ (2 ^ onesCount (Fin.init b)) =
            2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        push_cast; rw [← mul_pow]; norm_num
      calc 2 * (x * (2 : ℝ) ^ hauWeight (Fin.init b)) ^ (2 ^ onesCount (Fin.init b))
        _ = ((2 : ℝ) ^ ((1 / 2 : ℝ) ^ onesCount (Fin.init b))) ^ (2 ^ onesCount (Fin.init b)) *
            (x * (2 : ℝ) ^ hauWeight (Fin.init b)) ^ (2 ^ onesCount (Fin.init b)) := by rw [hpow2]
        _ = (x * ((2 : ℝ) ^ hauWeight (Fin.init b) *
            (2 : ℝ) ^ ((1 / 2 : ℝ) ^ onesCount (Fin.init b)))) ^
            (2 ^ onesCount (Fin.init b)) := by rw [← mul_pow]; ring

private lemma two_rpow_neg_two_pow_eq {k : ℕ} :
    (2 : ℝ) ^ (-(2 : ℝ) ^ (k : ℝ)) = (1 / 2 : ℝ) ^ (2 ^ k) := by
  have hpow : (2 : ℝ) ^ (k : ℝ) = ((2 ^ k : ℕ) : ℝ) := by
    rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
  rw [hpow, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, one_div, inv_pow]

/-- For $x \ge 0$, the double-exponential threshold condition
$\mathrm{hauProcess}(x, b) \le 2^{-2^{\mathrm{onesCount}(b)}}$ holds if and only if
$x \cdot 2^{\mathrm{hauWeight}(b)} \le 1 / 2$. -/
@[grind =]
theorem hauProcess_le_two_rpow_neg_iff {n : ℕ} {x : ℝ} (hx : 0 ≤ x) (b : Fin n → Bool) :
    hauProcess x b ≤ (2 : ℝ) ^ (-(2 : ℝ) ^ (onesCount b : ℝ)) ↔
      x * (2 : ℝ) ^ hauWeight b ≤ 1 / 2 := by
  rw [hauProcess_eq_mul_two_rpow_hauWeight_pow, two_rpow_neg_two_pow_eq]
  exact pow_le_pow_iff_left₀ (by positivity) (by norm_num) (Nat.two_pow_pos _).ne'

/-- For $x \ge 0$, the complementary threshold condition
$2^{-2^{\mathrm{onesCount}(b)}} < \mathrm{hauProcess}(x, b)$ holds if and only if
$1 / 2 < x \cdot 2^{\mathrm{hauWeight}(b)}$. -/
@[grind =]
theorem two_rpow_neg_lt_hauProcess_iff {n : ℕ} {x : ℝ} (hx : 0 ≤ x) (b : Fin n → Bool) :
    (2 : ℝ) ^ (-(2 : ℝ) ^ (onesCount b : ℝ)) < hauProcess x b ↔
      1 / 2 < x * (2 : ℝ) ^ hauWeight b := by
  rw [← not_le, hauProcess_le_two_rpow_neg_iff hx, not_le]

end Papers.arxiv_2012_13378
