module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhijian Li, Jack Xin, "Channel Pruning In
   Quantization-aware Training: An Adaptive Projection-gradient Descent-shrinkage-splitting
   Method", arXiv:2204.04375 (v1), https://arxiv.org/abs/2204.04375. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Nonconvex.TransformedL1
public import Papers.arxiv_2204_04375.AdaptiveSchedule

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Complementary Transformed-l1 Regularization and Layer-Collapse Prevention

This module formalizes the Complementary Transformed-$\ell_1$ ($\mathrm{CTL}_1$) penalty and its
layer-collapse prevention guarantees for quantized channel-pruned neural networks in Lean with
standard axioms:

1. **Scalar $\mathrm{CTL}_1$ penalty (`ctl1Scalar`)**:
   $x \mapsto 1 - |x| / (a + |x|) = a / (a + |x|)$ with shape parameter $a > 0$, even symmetry,
   unit value at $0$, range $(0, 1]$, strict antitonicity in $|x|$, strict monotonicity in $a$
   (including the parameter ordering $a = 10^{-3} < 10^{-2} < 10^{-1}$ at nonzero weights),
   asymptotic decay as $|x| \to \infty$, right-hand limit $1 - \ell_0(x)$ as $a \to 0^+$, and
   explicit violation of all three norm axioms (`ctl1Scalar_not_norm`).
2. **Layerwise $\mathrm{CTL}_1$ network penalty (`ctl1Net`)**:
   $\sum_{l=0}^{L-1} \mathrm{CTL}_1(a, \|w_l\|_1)$ across an $L$-layer convolutional network
   `ConvNetWeights L I κ`, with nonnegativity, layer-count upper bound, exact zero-layer counting
   lower bound, uniform active-layer upper bound, the layer-collapse prevention inequality
   (`ctl1Net_active_lt_collapsed`), and the $a \to 0^+$ zero-layer counting limit.

## Main declarations

* **Scalar $\mathrm{CTL}_1$ penalty**: `ctl1Scalar`, `ctl1Scalar_def`, `ctl1Scalar_eq_div`,
  `ctl1Scalar_neg`, `ctl1Scalar_zero`, `ctl1Scalar_pos`, `ctl1Scalar_nonneg`,
  `ctl1Scalar_le_one`, `ctl1Scalar_eq_one_iff`, `ctl1Scalar_not_norm`, `l0Scalar`, `l0Scalar_def`,
  `tendsto_ctl1Scalar_zero_right`, `tendsto_ctl1Scalar_zero_right_ite`,
  `ctl1Scalar_lt_of_abs_lt`, `ctl1Scalar_le_of_abs_le`, `ctl1Scalar_lt_of_lt_param`,
  `ctl1Scalar_figure4_ordering`, `tendsto_ctl1Scalar_atTop`, `tendsto_ctl1Scalar_atBot`.
* **Layerwise $\mathrm{CTL}_1$ penalty**: `ctl1Net`, `ctl1Net_def`, `ctl1Net_eq_sum`,
  `ctl1Net_eq_sum_div`, `ctl1Net_nonneg`, `ctl1Net_le_layers`, `card_zeroLayers_le_ctl1Net`,
  `one_le_ctl1Net_of_exists_zeroLayer`, `ctl1Net_le_of_forall_le_layerL1Norm`,
  `ctl1Net_active_lt_collapsed`, `ctl1Net_active_lt_collapsed_of_mul_lt`,
  `tendsto_ctl1Net_zero_right`, `exists_ctl1Net_collapse_witness`.

## Source correspondence

Anchored to `Template.tex` (`arXiv:2204.04375v1`):

* Section 6 (`Template.tex`, lines 278–287) and Figure `\ref{fig:NTL}` (`NTL1.png`):
  `ctl1Scalar`, `ctl1Scalar_def`, `ctl1Scalar_eq_div`, `ctl1Scalar_neg`, `ctl1Scalar_zero`,
  `ctl1Scalar_pos`, `ctl1Scalar_nonneg`, `ctl1Scalar_le_one`, `ctl1Scalar_eq_one_iff`,
  `ctl1Scalar_not_norm`, `l0Scalar`, `l0Scalar_def`, `tendsto_ctl1Scalar_zero_right`,
  `tendsto_ctl1Scalar_zero_right_ite`, `ctl1Scalar_lt_of_abs_lt`, `ctl1Scalar_le_of_abs_le`,
  `ctl1Scalar_lt_of_lt_param`, `ctl1Scalar_figure4_ordering`, `tendsto_ctl1Scalar_atTop`,
  `tendsto_ctl1Scalar_atBot`.
* Section 6 (`Template.tex`, lines 287–289):
  `ctl1Net`, `ctl1Net_def`, `ctl1Net_eq_sum`, `ctl1Net_eq_sum_div`, `ctl1Net_nonneg`,
  `ctl1Net_le_layers`, `card_zeroLayers_le_ctl1Net`, `one_le_ctl1Net_of_exists_zeroLayer`,
  `ctl1Net_le_of_forall_le_layerL1Norm`, `ctl1Net_active_lt_collapsed`,
  `ctl1Net_active_lt_collapsed_of_mul_lt`, `tendsto_ctl1Net_zero_right`,
  `exists_ctl1Net_collapse_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2204_04375

/-! ### Scalar Complementary Transformed-$\ell_1$ penalty -/

/-- Scalar Complementary Transformed-$\ell_1$ ($\mathrm{CTL}_1$) penalty
`x ↦ 1 - |x| / (a + |x|)` with shape parameter `a : ℝ`. -/
noncomputable def ctl1Scalar (a x : ℝ) : ℝ := PaperLib.Real.compTransformedL1 a x

/-- Defining formula for `ctl1Scalar`. -/
lemma ctl1Scalar_def (a x : ℝ) : ctl1Scalar a x = 1 - |x| / (a + |x|) :=
  PaperLib.Real.compTransformedL1_def a x

/-- Rational quotient form `ctl1Scalar a x = a / (a + |x|)` when `a + |x| ≠ 0`. -/
theorem ctl1Scalar_eq_div {a x : ℝ} (h : a + |x| ≠ 0) :
    ctl1Scalar a x = a / (a + |x|) :=
  PaperLib.Real.compTransformedL1_eq_div h

/-- Even symmetry of `ctl1Scalar`. -/
@[simp, grind =]
lemma ctl1Scalar_neg (a x : ℝ) : ctl1Scalar a (-x) = ctl1Scalar a x :=
  PaperLib.Real.compTransformedL1_neg a x

/-- Unit value `ctl1Scalar a 0 = 1` for `a ≠ 0`. -/
@[simp]
lemma ctl1Scalar_zero {a : ℝ} (ha : a ≠ 0) : ctl1Scalar a 0 = 1 := by
  have hden : a + |(0 : ℝ)| ≠ 0 := by simpa using ha
  rw [ctl1Scalar_eq_div hden, abs_zero, add_zero, div_self ha]

/-- Strict positivity `0 < ctl1Scalar a x` for `0 < a`. -/
theorem ctl1Scalar_pos {a : ℝ} (ha : 0 < a) (x : ℝ) : 0 < ctl1Scalar a x :=
  PaperLib.Real.compTransformedL1_pos ha x

/-- Nonnegativity `0 ≤ ctl1Scalar a x` for `0 ≤ a`. -/
theorem ctl1Scalar_nonneg {a : ℝ} (ha : 0 ≤ a) (x : ℝ) : 0 ≤ ctl1Scalar a x :=
  PaperLib.Real.compTransformedL1_nonneg ha x

/-- Unit upper bound `ctl1Scalar a x ≤ 1` for `0 ≤ a`. -/
theorem ctl1Scalar_le_one {a : ℝ} (ha : 0 ≤ a) (x : ℝ) : ctl1Scalar a x ≤ 1 :=
  PaperLib.Real.compTransformedL1_le_one ha x

/-- Characterization of the unit maximum `ctl1Scalar a x = 1` for `0 < a`. -/
theorem ctl1Scalar_eq_one_iff {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ctl1Scalar a x = 1 ↔ x = 0 :=
  PaperLib.Real.compTransformedL1_eq_one_iff ha x

/-- For every `0 < a`, `ctl1Scalar a` is not a norm: it is nonzero at `0`, fails absolute
homogeneity, and violates subadditivity. -/
theorem ctl1Scalar_not_norm {a : ℝ} (ha : 0 < a) :
    ctl1Scalar a 0 ≠ 0 ∧
      (∃ c x : ℝ, ctl1Scalar a (c * x) ≠ |c| * ctl1Scalar a x) ∧
      (∃ x y : ℝ, ctl1Scalar a x + ctl1Scalar a y < ctl1Scalar a (x + y)) :=
  PaperLib.Real.compTransformedL1_not_norm ha

/-- Scalar $\ell_0$ indicator `x ↦ if x = 0 then 0 else 1`. -/
noncomputable def l0Scalar (x : ℝ) : ℝ := if x = 0 then 0 else 1

/-- Defining formula for `l0Scalar`. -/
lemma l0Scalar_def (x : ℝ) : l0Scalar x = if x = 0 then 0 else 1 := rfl

private lemma one_sub_l0Scalar (x : ℝ) :
    1 - l0Scalar x = if x = 0 then 1 else 0 := by
  rw [l0Scalar_def]
  split_ifs <;> ring

/-- As `a → 0⁺`, `ctl1Scalar a x` converges to the zero-indicator `if x = 0 then 1 else 0`. -/
theorem tendsto_ctl1Scalar_zero_right_ite (x : ℝ) :
    Filter.Tendsto (fun a ↦ ctl1Scalar a x) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (if x = 0 then 1 else 0)) :=
  PaperLib.Real.tendsto_compTransformedL1_zero_right x

/-- As `a → 0⁺`, `ctl1Scalar a x` converges to `1 - l0Scalar x`. -/
theorem tendsto_ctl1Scalar_zero_right (x : ℝ) :
    Filter.Tendsto (fun a ↦ ctl1Scalar a x) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (1 - l0Scalar x)) := by
  simpa only [one_sub_l0Scalar] using tendsto_ctl1Scalar_zero_right_ite x

/-- Strict antitonicity of `ctl1Scalar a` in `|x|` for `0 < a`. -/
theorem ctl1Scalar_lt_of_abs_lt {a x y : ℝ} (ha : 0 < a) (hxy : |x| < |y|) :
    ctl1Scalar a y < ctl1Scalar a x :=
  PaperLib.Real.compTransformedL1_lt_of_abs_lt ha hxy

/-- Antitonicity of `ctl1Scalar a` in `|x|` for `0 ≤ a`. -/
theorem ctl1Scalar_le_of_abs_le {a x y : ℝ} (ha : 0 ≤ a) (hxy : |x| ≤ |y|) :
    ctl1Scalar a y ≤ ctl1Scalar a x :=
  PaperLib.Real.compTransformedL1_le_of_abs_le ha hxy

/-- Strict monotonicity of `ctl1Scalar` in the shape parameter `a` at `x ≠ 0`. -/
theorem ctl1Scalar_lt_of_lt_param {a₁ a₂ x : ℝ} (ha₁ : 0 < a₁) (ha : a₁ < a₂)
    (hx : x ≠ 0) : ctl1Scalar a₁ x < ctl1Scalar a₂ x :=
  PaperLib.Real.compTransformedL1_lt_of_lt_param ha₁ ha hx

/-- Strict ordering of the scalar $\mathrm{CTL}_1$ penalty across shape parameters
`a = 1 / 1000 < 1 / 100 < 1 / 10` at every nonzero real input `x ≠ 0`. -/
theorem ctl1Scalar_figure4_ordering {x : ℝ} (hx : x ≠ 0) :
    ctl1Scalar (1 / 1000) x < ctl1Scalar (1 / 100) x ∧
      ctl1Scalar (1 / 100) x < ctl1Scalar (1 / 10) x :=
  ⟨ctl1Scalar_lt_of_lt_param (by norm_num) (by norm_num) hx,
    ctl1Scalar_lt_of_lt_param (by norm_num) (by norm_num) hx⟩

/-- Asymptotic decay `ctl1Scalar a x → 0` as `x → +∞` for `0 < a`. -/
theorem tendsto_ctl1Scalar_atTop {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (ctl1Scalar a) Filter.atTop (nhds 0) :=
  PaperLib.Real.tendsto_compTransformedL1_atTop ha

/-- Asymptotic decay `ctl1Scalar a x → 0` as `x → -∞` for `0 < a`. -/
theorem tendsto_ctl1Scalar_atBot {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (ctl1Scalar a) Filter.atBot (nhds 0) :=
  PaperLib.Real.tendsto_compTransformedL1_atBot ha

/-! ### Layerwise $\mathrm{CTL}_1$ penalty and layer-collapse prevention -/

section Network

/-- Layerwise Complementary Transformed-$\ell_1$ ($\mathrm{CTL}_1$) network penalty
`∑ l : Fin L, ctl1Scalar a (layerL1Norm (w l))` across an `L`-layer network. -/
noncomputable def ctl1Net {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)] (a : ℝ)
    (w : PiLp 2 (fun l : Fin L ↦ PiLp 2 (fun i : I l ↦ EuclideanSpace ℝ (κ l i)))) : ℝ :=
  ∑ l : Fin L, ctl1Scalar a (layerL1Norm (w l))

/-- Defining formula for `ctl1Net`. -/
lemma ctl1Net_def {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)] (a : ℝ)
    (w : PiLp 2 (fun l : Fin L ↦ PiLp 2 (fun i : I l ↦ EuclideanSpace ℝ (κ l i)))) :
    ctl1Net a w = ∑ l : Fin L, ctl1Scalar a (layerL1Norm (w l)) := rfl

/-- Explicit sum representation of `ctl1Net` in terms of layer $\ell_1$ norms. -/
theorem ctl1Net_eq_sum {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)] (a : ℝ)
    (w : PiLp 2 (fun l : Fin L ↦ PiLp 2 (fun i : I l ↦ EuclideanSpace ℝ (κ l i)))) :
    ctl1Net a w = ∑ l : Fin L, (1 - layerL1Norm (w l) / (a + layerL1Norm (w l))) := by
  rw [ctl1Net_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [ctl1Scalar_def, abs_of_nonneg (layerL1Norm_nonneg (w l))]

/-- Rational quotient sum representation of `ctl1Net` for `0 < a`. -/
theorem ctl1Net_eq_sum_div {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)] {a : ℝ} (ha : 0 < a)
    (w : PiLp 2 (fun l : Fin L ↦ PiLp 2 (fun i : I l ↦ EuclideanSpace ℝ (κ l i)))) :
    ctl1Net a w = ∑ l : Fin L, a / (a + layerL1Norm (w l)) := by
  rw [ctl1Net_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hnonneg : 0 ≤ layerL1Norm (w l) := layerL1Norm_nonneg (w l)
  have hden : a + |layerL1Norm (w l)| ≠ 0 := by positivity
  rw [ctl1Scalar_eq_div hden, abs_of_nonneg hnonneg]

/-- Nonnegativity of `ctl1Net a w` for `0 ≤ a`. -/
theorem ctl1Net_nonneg {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)] {a : ℝ} (ha : 0 ≤ a)
    (w : PiLp 2 (fun l : Fin L ↦ PiLp 2 (fun i : I l ↦ EuclideanSpace ℝ (κ l i)))) :
    0 ≤ ctl1Net a w := by
  rw [ctl1Net_def]
  exact Finset.sum_nonneg fun l _ ↦ ctl1Scalar_nonneg ha (layerL1Norm (w l))

/-- Upper bound `ctl1Net a w ≤ (L : ℝ)` by the number of layers for `0 ≤ a`. -/
theorem ctl1Net_le_layers {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)] {a : ℝ} (ha : 0 ≤ a)
    (w : PiLp 2 (fun l : Fin L ↦ PiLp 2 (fun i : I l ↦ EuclideanSpace ℝ (κ l i)))) :
    ctl1Net a w ≤ (L : ℝ) := by
  rw [ctl1Net_def]
  have hle : ∑ l : Fin L, ctl1Scalar a (layerL1Norm (w l)) ≤ ∑ _l : Fin L, (1 : ℝ) :=
    Finset.sum_le_sum fun l _ ↦ ctl1Scalar_le_one ha (layerL1Norm (w l))
  simpa using hle

/-- The number of vanished layers is a lower bound for `ctl1Net a w` whenever `0 < a`. -/
theorem card_zeroLayers_le_ctl1Net {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)] {a : ℝ} (ha : 0 < a)
    (w : PiLp 2 (fun l : Fin L ↦ PiLp 2 (fun i : I l ↦ EuclideanSpace ℝ (κ l i)))) :
    ((Finset.univ.filter fun l : Fin L ↦ w l = 0).card : ℝ) ≤ ctl1Net a w := by
  rw [ctl1Net_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin L ↦ w l = 0)
      (fun l ↦ ctl1Scalar a (layerL1Norm (w l)))]
  have hzero : ∑ l ∈ Finset.univ.filter (fun l : Fin L ↦ w l = 0),
      ctl1Scalar a (layerL1Norm (w l)) =
      ((Finset.univ.filter fun l : Fin L ↦ w l = 0).card : ℝ) := by
    have hcongr : ∑ l ∈ Finset.univ.filter (fun l : Fin L ↦ w l = 0),
        ctl1Scalar a (layerL1Norm (w l)) =
        ∑ _l ∈ Finset.univ.filter (fun l : Fin L ↦ w l = 0), (1 : ℝ) := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Finset.mem_filter] at hl
      rw [(layerL1Norm_eq_zero_iff (w l)).mpr hl.2, ctl1Scalar_zero ha.ne']
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hnonneg : 0 ≤ ∑ l ∈ Finset.univ.filter (fun l : Fin L ↦ ¬ w l = 0),
      ctl1Scalar a (layerL1Norm (w l)) :=
    Finset.sum_nonneg fun l _ ↦ ctl1Scalar_nonneg ha.le (layerL1Norm (w l))
  linarith

/-- Any network with at least one vanished layer satisfies `1 ≤ ctl1Net a w` for `0 < a`. -/
theorem one_le_ctl1Net_of_exists_zeroLayer {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)] {a : ℝ} (ha : 0 < a)
    (w : PiLp 2 (fun l : Fin L ↦ PiLp 2 (fun i : I l ↦ EuclideanSpace ℝ (κ l i))))
    (h0 : ∃ l : Fin L, w l = 0) :
    1 ≤ ctl1Net a w := by
  obtain ⟨l, hl⟩ := h0
  have hmem : l ∈ Finset.univ.filter (fun m : Fin L ↦ w m = 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩
  have hcard : (1 : ℝ) ≤ ((Finset.univ.filter fun m : Fin L ↦ w m = 0).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨l, hmem⟩
  exact hcard.trans (card_zeroLayers_le_ctl1Net ha w)

/-- Uniform upper bound on `ctl1Net a w` when every layer has $\ell_1$ norm at least `M ≥ 0`. -/
theorem ctl1Net_le_of_forall_le_layerL1Norm {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)] {a M : ℝ} (ha : 0 < a)
    (hM : 0 ≤ M)
    (w : PiLp 2 (fun l : Fin L ↦ PiLp 2 (fun i : I l ↦ EuclideanSpace ℝ (κ l i))))
    (hw : ∀ l : Fin L, M ≤ layerL1Norm (w l)) :
    ctl1Net a w ≤ (L : ℝ) * (a / (a + M)) := by
  rw [ctl1Net_def]
  have hden : a + |M| ≠ 0 := by positivity
  have hterm : ∀ l ∈ (Finset.univ : Finset (Fin L)),
      ctl1Scalar a (layerL1Norm (w l)) ≤ a / (a + M) := by
    intro l _
    have habs : |M| ≤ |layerL1Norm (w l)| := by
      rw [abs_of_nonneg hM, abs_of_nonneg (layerL1Norm_nonneg (w l))]
      exact hw l
    calc ctl1Scalar a (layerL1Norm (w l))
        ≤ ctl1Scalar a M := ctl1Scalar_le_of_abs_le ha.le habs
      _ = a / (a + M) := by rw [ctl1Scalar_eq_div hden, abs_of_nonneg hM]
  have hsum : ∑ l : Fin L, ctl1Scalar a (layerL1Norm (w l)) ≤ ∑ _l : Fin L, (a / (a + M)) :=
    Finset.sum_le_sum hterm
  simpa [Finset.sum_const, nsmul_eq_mul] using hsum

/-- Layer-collapse prevention theorem: if `w₁` has at least one collapsed zero layer while `w₂`
has every layer active with `M ≤ layerL1Norm (w₂ l)` for `0 < M`, and `(L : ℝ) * (a / (a + M)) < 1`
with `0 < a`, then the active network `w₂` incurs strictly smaller $\mathrm{CTL}_1$ penalty than
the collapsed network `w₁`. -/
theorem ctl1Net_active_lt_collapsed {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)] {a M : ℝ} (ha : 0 < a)
    (hM : 0 < M)
    (w₁ w₂ : PiLp 2 (fun l : Fin L ↦ PiLp 2 (fun i : I l ↦ EuclideanSpace ℝ (κ l i))))
    (hzero : ∃ l : Fin L, w₁ l = 0) (hactive : ∀ l : Fin L, M ≤ layerL1Norm (w₂ l))
    (hparam : (L : ℝ) * (a / (a + M)) < 1) :
    ctl1Net a w₂ < ctl1Net a w₁ := by
  calc ctl1Net a w₂
      ≤ (L : ℝ) * (a / (a + M)) :=
        ctl1Net_le_of_forall_le_layerL1Norm ha hM.le w₂ hactive
    _ < 1 := hparam
    _ ≤ ctl1Net a w₁ :=
        one_le_ctl1Net_of_exists_zeroLayer ha w₁ hzero

/-- Layer-collapse prevention theorem formulated with the multiplicative parameter condition
`(L : ℝ) * a < a + M` for `0 < a` and `0 < M`. -/
theorem ctl1Net_active_lt_collapsed_of_mul_lt {L : ℕ} {I : Fin L → Type*}
    [∀ l, Fintype (I l)] {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    {a M : ℝ} (ha : 0 < a) (hM : 0 < M)
    (w₁ w₂ : PiLp 2 (fun l : Fin L ↦ PiLp 2 (fun i : I l ↦ EuclideanSpace ℝ (κ l i))))
    (hzero : ∃ l : Fin L, w₁ l = 0) (hactive : ∀ l : Fin L, M ≤ layerL1Norm (w₂ l))
    (hparam : (L : ℝ) * a < a + M) :
    ctl1Net a w₂ < ctl1Net a w₁ := by
  have hden : 0 < a + M := add_pos ha hM
  have hdiv : (L : ℝ) * (a / (a + M)) < 1 := by
    rw [mul_div_assoc', div_lt_one hden]
    exact hparam
  exact ctl1Net_active_lt_collapsed ha hM w₁ w₂ hzero hactive hdiv

/-- As `a → 0⁺`, `ctl1Net a w` converges to the exact number of vanished layers. -/
theorem tendsto_ctl1Net_zero_right {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (w : PiLp 2 (fun l : Fin L ↦ PiLp 2 (fun i : I l ↦ EuclideanSpace ℝ (κ l i)))) :
    Filter.Tendsto (fun a ↦ ctl1Net a w) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((Finset.univ.filter fun l : Fin L ↦ w l = 0).card : ℝ)) := by
  have hsum : Filter.Tendsto (fun a ↦ ∑ l : Fin L, ctl1Scalar a (layerL1Norm (w l)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∑ l : Fin L, (if layerL1Norm (w l) = 0 then (1 : ℝ) else 0))) :=
    tendsto_finsetSum Finset.univ fun l _ ↦ tendsto_ctl1Scalar_zero_right_ite (layerL1Norm (w l))
  have hcard : (∑ l : Fin L, (if layerL1Norm (w l) = 0 then (1 : ℝ) else 0)) =
      ((Finset.univ.filter fun l : Fin L ↦ w l = 0).card : ℝ) := by
    simp only [layerL1Norm_eq_zero_iff, Finset.sum_boole]
  simpa only [ctl1Net_def, hcard] using hsum

end Network

/-- Concrete 2-layer network witness on `L = 2` with `2` channels per layer and `2` weights per
channel at `a = 1 / 10`: a network with active nonzero weights in both layers achieves a strictly
smaller `ctl1Net` penalty than a network with a collapsed zero layer. -/
theorem exists_ctl1Net_collapse_witness :
    ∃ w₁ w₂ :
        PiLp 2 (fun _ : Fin 2 ↦ PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2))),
      (∃ l : Fin 2, w₁ l = 0) ∧ (∀ l : Fin 2, w₂ l ≠ 0) ∧
        ctl1Net (1 / 10 : ℝ) w₂ < ctl1Net (1 / 10 : ℝ) w₁ := by
  let chanOne : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)
  let layerActive : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) :=
    WithLp.toLp 2 (![chanOne, 0] : Fin 2 → EuclideanSpace ℝ (Fin 2))
  let w₁ : PiLp 2 (fun _ : Fin 2 ↦ PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2))) :=
    WithLp.toLp 2
      (![0, layerActive] : Fin 2 → PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)))
  let w₂ : PiLp 2 (fun _ : Fin 2 ↦ PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2))) :=
    WithLp.toLp 2
      (![layerActive, layerActive] : Fin 2 → PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)))
  have hlayer_norm : layerL1Norm layerActive = 1 := by
    rw [layerL1Norm_def, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two]
    change (|(1 : ℝ)| + |(0 : ℝ)|) + (|(0 : ℝ)| + |(0 : ℝ)|) = 1
    norm_num
  have hw₁_zero : ∃ l : Fin 2, w₁ l = 0 := ⟨0, rfl⟩
  have hw₂_active : ∀ l : Fin 2, (1 : ℝ) ≤ layerL1Norm (w₂ l) := by
    intro l
    fin_cases l
    · change (1 : ℝ) ≤ layerL1Norm layerActive
      linarith
    · change (1 : ℝ) ≤ layerL1Norm layerActive
      linarith
  have hw₂_ne : ∀ l : Fin 2, w₂ l ≠ 0 := by
    intro l hl
    have h1 : (1 : ℝ) ≤ layerL1Norm (w₂ l) := hw₂_active l
    rw [(layerL1Norm_eq_zero_iff (w₂ l)).mpr hl] at h1
    linarith
  refine ⟨w₁, w₂, hw₁_zero, hw₂_ne, ?_⟩
  exact ctl1Net_active_lt_collapsed (a := 1 / 10) (M := 1)
    (by norm_num) (by norm_num) w₁ w₂ hw₁_zero hw₂_active (by norm_num)

end Papers.arxiv_2204_04375
