module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ni Ding, Mohammad Amin Zarrabian, Parastoo
   Sadeghi, "$\alpha$-leakage by R\'{e}nyi Divergence and Sibson Mutual Information",
   arXiv:2405.00423 (v1), https://arxiv.org/abs/2405.00423. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Renyi.Divergence
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Probability.ProbabilityMassFunction.Finite

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.InformationTheory.KullbackLeibler.Basic

/-!
# Preliminaries: Kolmogorov–Nagumo $f$-Mean and Discrete Rényi Divergence

This module formalizes Section I-A (Notation) and Section II (Preliminaries) of Ni Ding, Mohammad
Amin Zarrabian, and Parastoo Sadeghi, *$\alpha$-leakage by Rényi Divergence and Sibson Mutual
Information* (`arXiv:2405.00423v1`):
1. Finite support `suppFinset` and normalized PMF construction `mkNormalizedPMF`.
2. The exponential Kolmogorov–Nagumo generator $f_\alpha(t) = \exp((\alpha - 1)t)$, its inverse
   $f_\alpha^{-1}(u) = \frac{1}{\alpha - 1}\log u$, elementary information gain
   $D_\alpha(P_X(x) \Vert Q_X(x)) = \log \frac{P_X(x)}{Q_X(x)}$, and subset
   relative information $D_\alpha(\mathbf{P}_X(\mathcal{B}) \Vert \mathbf{Q}_X(\mathcal{B}))$.
3. Extended-order discrete Rényi divergence $D_\alpha(\mathbf{P}_X \Vert \mathbf{Q}_X)$ across
   $\alpha \in [0, \infty]$ together with the full bridge
   `ofReal_pmfRenyiDiv_eq_renyiDiv` to `InformationTheory.renyiDiv` across **all**
   $\alpha \in [0, \infty]$.

## Main declarations

* `Papers.arxiv_2405_00423.suppFinset`, `Papers.arxiv_2405_00423.mkNormalizedPMF`: finite
  support finset of a `PMF` and construction of a normalized `PMF` from nonnegative weights.
* `Papers.arxiv_2405_00423.fExp`, `Papers.arxiv_2405_00423.fExpInv`,
  `Papers.arxiv_2405_00423.subsetKolmogorovNagumoMean`,
  `Papers.arxiv_2405_00423.kolmogorovNagumoMean`: Kolmogorov–Nagumo exponential $f$-means.
* `Papers.arxiv_2405_00423.elemInfoGain`, `Papers.arxiv_2405_00423.subsetRenyiDiv`,
  `Papers.arxiv_2405_00423.subsetRenyiDiv_eq_exp_elemInfoGain`,
  `Papers.arxiv_2405_00423.subsetRenyiDiv_eq_subsetKolmogorovNagumoMean`,
  `Papers.arxiv_2405_00423.subsetRenyiDiv_singleton`: Equations (1)–(2).
* `Papers.arxiv_2405_00423.pmfRenyiDiv`,
  `Papers.arxiv_2405_00423.pmfRenyiDiv_ofReal_eq_sum_univ`,
  `Papers.arxiv_2405_00423.pmfRenyiDiv_ofReal_eq_kolmogorovNagumoMean`,
  `Papers.arxiv_2405_00423.ofReal_pmfRenyiDiv_eq_renyiDiv`: Equation (3) and
  full extended-order bridge to `InformationTheory.renyiDiv`.

## Source correspondence

* `\label{eq:D}`, `\label{eq:DElement}` in `ITW2024.tex`
  (lines 219–228): `elemInfoGain`, `subsetRenyiDiv`, `subsetRenyiDiv_eq_exp_elemInfoGain`,
  `subsetRenyiDiv_eq_subsetKolmogorovNagumoMean`, `subsetRenyiDiv_singleton`.
* `\label{eq:Div}` in `ITW2024.tex` (lines 237–239):
  `pmfRenyiDiv`, `pmfRenyiDiv_ofReal_eq_sum_univ`, `pmfRenyiDiv_ofReal_eq_kolmogorovNagumoMean`,
  `ofReal_pmfRenyiDiv_eq_renyiDiv`.

## Formalization notes

None in Section II. See `Papers/arxiv_2405_00423/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2405_00423

/-! ### Support finsets and normalized PMF construction on finite alphabets -/

section SupportAndNormalizedPMF

variable {X : Type*} [Fintype X]

/-- The finite support `supp(P_X) = {x ∈ X : P_X(x) > 0}` of a probability mass function `P` on a
finite alphabet `X`. -/
def suppFinset (P : PMF X) : Finset X :=
  Finset.univ.filter fun x ↦ P x ≠ 0

/-- Definitional unfolding of `suppFinset P`. -/
theorem suppFinset_def (P : PMF X) :
    suppFinset P = Finset.univ.filter fun x ↦ P x ≠ 0 := (rfl)

@[simp, grind =]
theorem mem_suppFinset_iff {P : PMF X} {x : X} :
    x ∈ suppFinset P ↔ P x ≠ 0 := by
  simp [suppFinset_def]

@[simp]
theorem coe_suppFinset (P : PMF X) :
    (suppFinset P : Set X) = P.support := by
  ext x
  simp [PMF.mem_support_iff]

theorem mem_suppFinset_iff_toReal_pos {P : PMF X} {x : X} :
    x ∈ suppFinset P ↔ 0 < (P x).toReal := by
  rw [mem_suppFinset_iff]
  exact ⟨fun h ↦ ENNReal.toReal_pos h (P.apply_ne_top x),
    fun h h0 ↦ by simp [h0] at h⟩

theorem toReal_pos_of_mem_suppFinset {P : PMF X} {x : X} (hx : x ∈ suppFinset P) :
    0 < (P x).toReal :=
  mem_suppFinset_iff_toReal_pos.1 hx

theorem toReal_eq_zero_of_notMem_suppFinset {P : PMF X} {x : X} (hx : x ∉ suppFinset P) :
    (P x).toReal = 0 := by
  rw [mem_suppFinset_iff, Classical.not_not] at hx
  simp [hx]

/-- Every probability mass function `P` on a finite alphabet `X` has nonempty `suppFinset P`. -/
theorem suppFinset_nonempty (P : PMF X) : (suppFinset P).Nonempty := by
  obtain ⟨x, hx⟩ := P.support_nonempty
  exact ⟨x, mem_suppFinset_iff.2 ((P.mem_support_iff x).1 hx)⟩

/-- Sum of `(P x).toReal * g x` over `suppFinset P` agrees with the sum over all of `X`. -/
theorem sum_suppFinset_toReal_mul (P : PMF X) (g : X → ℝ) :
    ∑ x ∈ suppFinset P, (P x).toReal * g x = ∑ x : X, (P x).toReal * g x := by
  refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
  rw [toReal_eq_zero_of_notMem_suppFinset hx, zero_mul]

/-- The real masses `(P x).toReal` sum to `1` over `suppFinset P`. -/
@[simp]
theorem sum_suppFinset_toReal (P : PMF X) :
    ∑ x ∈ suppFinset P, (P x).toReal = 1 := by
  simpa using (sum_suppFinset_toReal_mul P (fun _ ↦ 1)).trans (by simp)

/-- Absolute continuity `P.support ⊆ Q.support` in terms of `suppFinset`. -/
theorem support_subset_iff_suppFinset_subset {P Q : PMF X} :
    P.support ⊆ Q.support ↔ suppFinset P ⊆ suppFinset Q := by
  rw [← coe_suppFinset P, ← coe_suppFinset Q, Finset.coe_subset]

/-- If `P.support ⊆ Q.support` and `x ∈ suppFinset P`, then `0 < (Q x).toReal`. -/
theorem toReal_pos_of_support_subset {P Q : PMF X} (hPQ : P.support ⊆ Q.support)
    {x : X} (hx : x ∈ suppFinset P) : 0 < (Q x).toReal :=
  toReal_pos_of_mem_suppFinset (support_subset_iff_suppFinset_subset.1 hPQ hx)

/-- Constructs a probability mass function on a finite alphabet `X` by normalizing a nonnegative
weight function `w : X → ℝ` that is strictly positive at some point. -/
def mkNormalizedPMF (w : X → ℝ) (hw_nn : ∀ x, 0 ≤ w x) (hw_pos : ∃ x, 0 < w x) : PMF X :=
  ⟨fun x ↦ ENNReal.ofReal (w x / ∑ x' : X, w x'),
    CompleteLattice.summable.hasSum_iff.2 <| by
      obtain ⟨x₀, hx₀⟩ := hw_pos
      have hsum_pos : 0 < ∑ x' : X, w x' :=
        hx₀.trans_le (Finset.single_le_sum (fun x _ ↦ hw_nn x) (Finset.mem_univ x₀))
      rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun x _ ↦
        div_nonneg (hw_nn x) hsum_pos.le, ← Finset.sum_div, div_self hsum_pos.ne',
        ENNReal.ofReal_one]⟩

/-- Pointwise evaluation of `mkNormalizedPMF` in `ℝ≥0∞`. -/
theorem mkNormalizedPMF_apply (w : X → ℝ) (hw_nn : ∀ x, 0 ≤ w x) (hw_pos : ∃ x, 0 < w x) (x : X) :
    mkNormalizedPMF w hw_nn hw_pos x = ENNReal.ofReal (w x / ∑ x' : X, w x') := (rfl)

/-- Pointwise real mass `(mkNormalizedPMF w hw_nn hw_pos x).toReal = w x / ∑ x', w x'`. -/
@[simp, grind =]
theorem mkNormalizedPMF_toReal (w : X → ℝ) (hw_nn : ∀ x, 0 ≤ w x) (hw_pos : ∃ x, 0 < w x)
    (x : X) :
    (mkNormalizedPMF w hw_nn hw_pos x).toReal = w x / ∑ x' : X, w x' := by
  obtain ⟨x₀, hx₀⟩ := hw_pos
  have hsum_pos : 0 < ∑ x' : X, w x' :=
    hx₀.trans_le (Finset.single_le_sum (fun y _ ↦ hw_nn y) (Finset.mem_univ x₀))
  rw [mkNormalizedPMF_apply, ENNReal.toReal_ofReal (div_nonneg (hw_nn x) hsum_pos.le)]

/-- Support characterization for `mkNormalizedPMF`: `x` lies in the support iff `0 < w x`. -/
theorem mem_support_mkNormalizedPMF_iff (w : X → ℝ) (hw_nn : ∀ x, 0 ≤ w x)
    (hw_pos : ∃ x, 0 < w x) (x : X) :
    x ∈ (mkNormalizedPMF w hw_nn hw_pos).support ↔ 0 < w x := by
  obtain ⟨x₀, hx₀⟩ := hw_pos
  have hsum_pos : 0 < ∑ x' : X, w x' :=
    hx₀.trans_le (Finset.single_le_sum (fun y _ ↦ hw_nn y) (Finset.mem_univ x₀))
  rw [PMF.mem_support_iff, mkNormalizedPMF_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le,
    div_pos_iff_of_pos_right hsum_pos]

theorem mem_suppFinset_mkNormalizedPMF_iff (w : X → ℝ) (hw_nn : ∀ x, 0 ≤ w x)
    (hw_pos : ∃ x, 0 < w x) (x : X) :
    x ∈ suppFinset (mkNormalizedPMF w hw_nn hw_pos) ↔ 0 < w x := by
  rw [mem_suppFinset_iff, ← PMF.mem_support_iff, mem_support_mkNormalizedPMF_iff]

end SupportAndNormalizedPMF

/-! ### Section II: Preliminaries ($f$-Mean and Rényi Relative Information) -/

section PreliminariesSubset

variable {X : Type*}

/-- The exponential generator $f_\alpha(t) = \exp((\alpha - 1)t)$ of Rényi relative information. -/
def fExp (α t : ℝ) : ℝ :=
  Real.exp ((α - 1) * t)

/-- Definitional unfolding of `fExp`. -/
theorem fExp_def (α t : ℝ) : fExp α t = Real.exp ((α - 1) * t) := (rfl)

/-- The inverse generator $f_\alpha^{-1}(u) = \frac{1}{\alpha - 1}\log u$ of Rényi relative
information. -/
def fExpInv (α u : ℝ) : ℝ :=
  (α - 1)⁻¹ * Real.log u

/-- Definitional unfolding of `fExpInv`. -/
theorem fExpInv_def (α u : ℝ) : fExpInv α u = (α - 1)⁻¹ * Real.log u := (rfl)

@[simp, grind =]
theorem fExpInv_fExp {α : ℝ} (hα₁ : α ≠ 1) (t : ℝ) :
    fExpInv α (fExp α t) = t := by
  rw [fExpInv_def, fExp_def, Real.log_exp, ← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.2 hα₁),
    one_mul]

@[simp, grind =]
theorem fExp_fExpInv {α : ℝ} (hα₁ : α ≠ 1) {u : ℝ} (hu : 0 < u) :
    fExp α (fExpInv α u) = u := by
  rw [fExp_def, fExpInv_def, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.2 hα₁), one_mul,
    Real.exp_log hu]

/-- The Kolmogorov–Nagumo $f$-mean on an event subset $\mathcal{B} \subseteq X$ with respect to the
normalized restriction of $P$ to $\mathcal{B}$. -/
def subsetKolmogorovNagumoMean (α : ℝ) (P : PMF X) (B : Finset X) (Z : X → ℝ) : ℝ :=
  fExpInv α (∑ x ∈ B, ((P x).toReal / ∑ x' ∈ B, (P x').toReal) * fExp α (Z x))

/-- Definitional unfolding of `subsetKolmogorovNagumoMean`. -/
theorem subsetKolmogorovNagumoMean_def (α : ℝ) (P : PMF X) (B : Finset X) (Z : X → ℝ) :
    subsetKolmogorovNagumoMean α P B Z =
      fExpInv α (∑ x ∈ B, ((P x).toReal / ∑ x' ∈ B, (P x').toReal) * fExp α (Z x)) := (rfl)

/-- **Elementary information gain** $D_\alpha(P_X(x) \Vert Q_X(x)) = \log \frac{P_X(x)}{Q_X(x)}$ at
an elementary outcome $x \in X$ (`\label{eq:DElement}`, eq. (2)). As noted in Section II, the
elementary information gain is independent of $\alpha$. -/
def elemInfoGain (P Q : PMF X) (x : X) : ℝ :=
  Real.log ((P x).toReal / (Q x).toReal)

/-- Definitional unfolding of `elemInfoGain`. -/
theorem elemInfoGain_def (P Q : PMF X) (x : X) :
    elemInfoGain P Q x = Real.log ((P x).toReal / (Q x).toReal) := (rfl)

/-- **Subset relative information** $D_\alpha(\mathbf{P}_X(\mathcal{B}) \Vert
\mathbf{Q}_X(\mathcal{B}))$ on an event subset $\mathcal{B} \subseteq X$ (`\label{eq:D}`, eq. (1)).
-/
def subsetRenyiDiv (α : ℝ) (P Q : PMF X) (B : Finset X) : ℝ :=
  (α - 1)⁻¹ * Real.log (∑ x ∈ B, ((P x).toReal / ∑ x' ∈ B, (P x').toReal) *
    ((P x).toReal / (Q x).toReal) ^ (α - 1))

/-- Definitional unfolding of `subsetRenyiDiv`. -/
theorem subsetRenyiDiv_def (α : ℝ) (P Q : PMF X) (B : Finset X) :
    subsetRenyiDiv α P Q B =
      (α - 1)⁻¹ * Real.log (∑ x ∈ B, ((P x).toReal / ∑ x' ∈ B, (P x').toReal) *
        ((P x).toReal / (Q x).toReal) ^ (α - 1)) := (rfl)

/-- Second equality of `\label{eq:D}` (eq. (1)): when $P_X(x) > 0$ and $Q_X(x) > 0$ on $x \in B$
with $P_X(x) \ne 0$, the power ratio $(P_X(x)/Q_X(x))^{\alpha - 1}$ in
$D_\alpha(\mathbf{P}_X(\mathcal{B}) \Vert \mathbf{Q}_X(\mathcal{B}))$ equals
$\exp((\alpha - 1) D_\alpha(P_X(x) \Vert Q_X(x)))$. -/
theorem subsetRenyiDiv_eq_exp_elemInfoGain (α : ℝ) (P Q : PMF X) (B : Finset X)
    (hPQ : ∀ x ∈ B, P x ≠ 0 → Q x ≠ 0) :
    subsetRenyiDiv α P Q B =
      (α - 1)⁻¹ * Real.log (∑ x ∈ B, ((P x).toReal / ∑ x' ∈ B, (P x').toReal) *
        Real.exp ((α - 1) * elemInfoGain P Q x)) := by
  rw [subsetRenyiDiv_def]
  congr 2
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  by_cases hPx : P x = 0
  · simp [hPx]
  · have hQx : Q x ≠ 0 := hPQ x hx hPx
    have hPpos : 0 < (P x).toReal := ENNReal.toReal_pos hPx (P.apply_ne_top x)
    have hQpos : 0 < (Q x).toReal := ENNReal.toReal_pos hQx (Q.apply_ne_top x)
    rw [elemInfoGain_def, Real.rpow_def_of_pos (div_pos hPpos hQpos),
      mul_comm (Real.log ((P x).toReal / (Q x).toReal))]

/-- Third equality of `\label{eq:D}` (eq. (1)): $D_\alpha(\mathbf{P}_X(\mathcal{B}) \Vert
\mathbf{Q}_X(\mathcal{B}))$ equals the Kolmogorov–Nagumo $f$-mean of the elementary information gain
on $\mathcal{B}$. -/
theorem subsetRenyiDiv_eq_subsetKolmogorovNagumoMean (α : ℝ) (P Q : PMF X) (B : Finset X)
    (hPQ : ∀ x ∈ B, P x ≠ 0 → Q x ≠ 0) :
    subsetRenyiDiv α P Q B = subsetKolmogorovNagumoMean α P B (elemInfoGain P Q) := by
  rw [subsetRenyiDiv_eq_exp_elemInfoGain α P Q B hPQ, subsetKolmogorovNagumoMean_def, fExpInv_def]
  rfl

/-- Singleton reduction of `\label{eq:D}` to `\label{eq:DElement}` (eq. (2)): for a singleton event
$\mathcal{B} = \{x\}$ with $P_X(x) > 0$, $Q_X(x) > 0$, and $\alpha \ne 1$,
$D_\alpha(\mathbf{P}_X(\{x\}) \Vert \mathbf{Q}_X(\{x\})) = \log \frac{P_X(x)}{Q_X(x)}$. -/
theorem subsetRenyiDiv_singleton {α : ℝ} (hα₁ : α ≠ 1) (P Q : PMF X) (x : X)
    (hPx : P x ≠ 0) (hQx : Q x ≠ 0) :
    subsetRenyiDiv α P Q {x} = elemInfoGain P Q x := by
  have hPpos : 0 < (P x).toReal := ENNReal.toReal_pos hPx (P.apply_ne_top x)
  rw [subsetRenyiDiv_eq_subsetKolmogorovNagumoMean α P Q {x}
    (fun y hy ↦ by simp only [Finset.mem_singleton] at hy; subst hy; exact fun _ ↦ hQx),
    subsetKolmogorovNagumoMean_def, Finset.sum_singleton, Finset.sum_singleton,
    div_self hPpos.ne', one_mul, fExpInv_fExp hα₁]

end PreliminariesSubset

section PreliminariesFintype

variable {X : Type*} [Fintype X]

/-- The Kolmogorov–Nagumo $f$-mean $f_\alpha^{-1}(\mathbb{E}_{P_X}[f_\alpha(Z(X))])$ of a real
function $Z : X \to \mathbb{R}$ with respect to a probability mass function $P$ on $X$. -/
def kolmogorovNagumoMean (α : ℝ) (P : PMF X) (Z : X → ℝ) : ℝ :=
  fExpInv α (∑ x ∈ suppFinset P, (P x).toReal * fExp α (Z x))

/-- Definitional unfolding of `kolmogorovNagumoMean`. -/
theorem kolmogorovNagumoMean_def (α : ℝ) (P : PMF X) (Z : X → ℝ) :
    kolmogorovNagumoMean α P Z =
      fExpInv α (∑ x ∈ suppFinset P, (P x).toReal * fExp α (Z x)) := (rfl)

/-- **Extended-order discrete Rényi divergence** $D_\alpha(\mathbf{P}_X \Vert \mathbf{Q}_X)$ on a
finite alphabet $X$ across $\alpha \in [0, \infty]$ (`\label{eq:Div}`, eq. (3), and lines 294–300):
- $-\log \sum_{x \in \mathrm{supp}(P_X)} Q_X(x)$ at $\alpha = 0$,
- $\sum_{x \in \mathrm{supp}(P_X)} P_X(x) \log \frac{P_X(x)}{Q_X(x)}$ at $\alpha = 1$,
- $\log \max_{x \in \mathrm{supp}(P_X)} \frac{P_X(x)}{Q_X(x)}$ at $\alpha = \infty$,
- $\frac{1}{\alpha - 1} \log \sum_{x \in \mathrm{supp}(P_X)} P_X(x)
    \left(\frac{P_X(x)}{Q_X(x)}\right)^{\alpha - 1}$ for $\alpha \in (0, 1) \cup (1, \infty)$. -/
def pmfRenyiDiv (α : ℝ≥0∞) (P Q : PMF X) : ℝ :=
  if α = 0 then
    -Real.log (∑ x ∈ suppFinset P, (Q x).toReal)
  else if α = 1 then
    ∑ x ∈ suppFinset P, (P x).toReal * Real.log ((P x).toReal / (Q x).toReal)
  else if α = ∞ then
    Real.log ((suppFinset P).sup' (suppFinset_nonempty P) fun x ↦ (P x).toReal / (Q x).toReal)
  else
    (α.toReal - 1)⁻¹ * Real.log (∑ x ∈ suppFinset P,
      (P x).toReal * ((P x).toReal / (Q x).toReal) ^ (α.toReal - 1))

/-- Definitional unfolding of `pmfRenyiDiv`. -/
theorem pmfRenyiDiv_def (α : ℝ≥0∞) (P Q : PMF X) :
    pmfRenyiDiv α P Q =
      if α = 0 then
        -Real.log (∑ x ∈ suppFinset P, (Q x).toReal)
      else if α = 1 then
        ∑ x ∈ suppFinset P, (P x).toReal * Real.log ((P x).toReal / (Q x).toReal)
      else if α = ∞ then
        Real.log ((suppFinset P).sup' (suppFinset_nonempty P) fun x ↦ (P x).toReal / (Q x).toReal)
      else
        (α.toReal - 1)⁻¹ * Real.log (∑ x ∈ suppFinset P,
          (P x).toReal * ((P x).toReal / (Q x).toReal) ^ (α.toReal - 1)) := (rfl)

@[simp, grind =]
theorem pmfRenyiDiv_zero (P Q : PMF X) :
    pmfRenyiDiv 0 P Q = -Real.log (∑ x ∈ suppFinset P, (Q x).toReal) := by
  simp [pmfRenyiDiv_def]

@[simp, grind =]
theorem pmfRenyiDiv_one (P Q : PMF X) :
    pmfRenyiDiv 1 P Q =
      ∑ x ∈ suppFinset P, (P x).toReal * Real.log ((P x).toReal / (Q x).toReal) := by
  simp [pmfRenyiDiv_def]

@[simp, grind =]
theorem pmfRenyiDiv_top (P Q : PMF X) :
    pmfRenyiDiv ∞ P Q =
      Real.log ((suppFinset P).sup' (suppFinset_nonempty P) fun x ↦ (P x).toReal / (Q x).toReal) :=
  by simp [pmfRenyiDiv_def]

theorem pmfRenyiDiv_of_ne {α : ℝ≥0∞} (hα₀ : α ≠ 0) (hα₁ : α ≠ 1) (hαtop : α ≠ ∞)
    (P Q : PMF X) :
    pmfRenyiDiv α P Q =
      (α.toReal - 1)⁻¹ * Real.log (∑ x ∈ suppFinset P,
        (P x).toReal * ((P x).toReal / (Q x).toReal) ^ (α.toReal - 1)) := by
  rw [pmfRenyiDiv_def, ite_eq_right hα₀, ite_eq_right hα₁, ite_eq_right hαtop]

theorem pmfRenyiDiv_ofReal {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) (P Q : PMF X) :
    pmfRenyiDiv (ENNReal.ofReal α) P Q =
      (α - 1)⁻¹ * Real.log (∑ x ∈ suppFinset P,
        (P x).toReal * ((P x).toReal / (Q x).toReal) ^ (α - 1)) := by
  have h0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.2 hα₀).ne'
  have h1 : ENNReal.ofReal α ≠ 1 := fun h ↦
    hα₁ (by simpa [hα₀.le] using congrArg ENNReal.toReal h)
  rw [pmfRenyiDiv_of_ne h0 h1 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hα₀.le]

/-- Full-alphabet summation form of `\label{eq:Div}` (eq. (3)): for $\alpha \in (0, 1) \cup
(1, \infty)$,
$D_\alpha(\mathbf{P}_X \Vert \mathbf{Q}_X) =
  \frac{1}{\alpha - 1} \log \sum_{x \in X} P_X(x) \left(\frac{P_X(x)}{Q_X(x)}\right)^{\alpha - 1}$.
-/
theorem pmfRenyiDiv_ofReal_eq_sum_univ {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) (P Q : PMF X) :
    pmfRenyiDiv (ENNReal.ofReal α) P Q =
      (α - 1)⁻¹ * Real.log (∑ x : X, (P x).toReal * ((P x).toReal / (Q x).toReal) ^ (α - 1)) := by
  rw [pmfRenyiDiv_ofReal hα₀ hα₁, sum_suppFinset_toReal_mul]

/-- Equivalence of `pmfRenyiDiv` with `subsetRenyiDiv` on `Finset.univ`. -/
theorem pmfRenyiDiv_ofReal_eq_subsetRenyiDiv_univ {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1)
    (P Q : PMF X) :
    pmfRenyiDiv (ENNReal.ofReal α) P Q = subsetRenyiDiv α P Q Finset.univ := by
  rw [pmfRenyiDiv_ofReal_eq_sum_univ hα₀ hα₁, subsetRenyiDiv_def, PMF.sum_toReal_eq_one]
  simp only [div_one]

/-- Second line of `\label{eq:Div}` (eq. (3)): $D_\alpha(\mathbf{P}_X \Vert \mathbf{Q}_X) =
f_\alpha^{-1}(\mathbb{E}_{P_X}[f_\alpha(D_\alpha(P_X(x) \Vert Q_X(x)))])$. -/
theorem pmfRenyiDiv_ofReal_eq_kolmogorovNagumoMean {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1)
    (P Q : PMF X) (hPQ : P.support ⊆ Q.support) :
    pmfRenyiDiv (ENNReal.ofReal α) P Q = kolmogorovNagumoMean α P (elemInfoGain P Q) := by
  rw [pmfRenyiDiv_ofReal hα₀ hα₁, kolmogorovNagumoMean_def, fExpInv_def]
  congr 2
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hPpos : 0 < (P x).toReal := toReal_pos_of_mem_suppFinset hx
  have hQpos : 0 < (Q x).toReal := toReal_pos_of_support_subset hPQ hx
  rw [fExp_def, elemInfoGain_def, Real.rpow_def_of_pos (div_pos hPpos hQpos),
    mul_comm (Real.log ((P x).toReal / (Q x).toReal))]

/-- Hellinger-power summation form of `pmfRenyiDiv`: for $\alpha \in (0, 1) \cup (1, \infty)$ and
$\mathbf{P}_X \ll \mathbf{Q}_X$,
$D_\alpha(\mathbf{P}_X \Vert \mathbf{Q}_X) =
  \frac{1}{\alpha - 1} \log \sum_{x \in \mathrm{supp}(P_X)} P_X(x)^\alpha Q_X(x)^{1 - \alpha}$. -/
theorem pmfRenyiDiv_ofReal_eq_log_sum_rpow {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1)
    (P Q : PMF X) (hPQ : P.support ⊆ Q.support) :
    pmfRenyiDiv (ENNReal.ofReal α) P Q =
      (α - 1)⁻¹ * Real.log (∑ x ∈ suppFinset P,
        (P x).toReal ^ α * (Q x).toReal ^ (1 - α)) := by
  rw [pmfRenyiDiv_ofReal hα₀ hα₁]
  congr 2
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hPpos : 0 < (P x).toReal := toReal_pos_of_mem_suppFinset hx
  have hQpos : 0 < (Q x).toReal := toReal_pos_of_support_subset hPQ hx
  rw [Real.div_rpow hPpos.le hQpos.le, div_eq_mul_inv, ← mul_assoc]
  congr 1
  · nth_rw 1 [← Real.rpow_one (P x).toReal]
    rw [← Real.rpow_add hPpos, add_sub_cancel]
  · rw [← Real.rpow_neg hQpos.le, neg_sub]

/-- Self-divergence $D_\alpha(\mathbf{P}_X \Vert \mathbf{P}_X) = 0$ for all
$\alpha \in [0, \infty]$. -/
@[simp, grind =]
theorem pmfRenyiDiv_self (α : ℝ≥0∞) (P : PMF X) : pmfRenyiDiv α P P = 0 := by
  by_cases h0 : α = 0
  · subst h0; simp
  by_cases h1 : α = 1
  · subst h1
    rw [pmfRenyiDiv_one]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [div_self (toReal_pos_of_mem_suppFinset hx).ne', Real.log_one, mul_zero]
  by_cases htop : α = ∞
  · subst htop
    rw [pmfRenyiDiv_top]
    have hsup : ((suppFinset P).sup' (suppFinset_nonempty P)
        fun x ↦ (P x).toReal / (P x).toReal) = 1 := by
      refine le_antisymm (Finset.sup'_le _ _ fun x hx ↦
        (div_self (toReal_pos_of_mem_suppFinset hx).ne').le) ?_
      obtain ⟨x₀, hx₀⟩ := suppFinset_nonempty P
      exact (div_self (toReal_pos_of_mem_suppFinset hx₀).ne').symm.trans_le
        (Finset.le_sup' (fun x ↦ (P x).toReal / (P x).toReal) hx₀)
    rw [hsup, Real.log_one]
  · rw [pmfRenyiDiv_of_ne h0 h1 htop]
    have hsum : (∑ x ∈ suppFinset P,
        (P x).toReal * ((P x).toReal / (P x).toReal) ^ (α.toReal - 1)) = 1 := by
      refine (Finset.sum_congr rfl fun x hx ↦ ?_).trans (sum_suppFinset_toReal P)
      rw [div_self (toReal_pos_of_mem_suppFinset hx).ne', Real.one_rpow, mul_one]
    rw [hsum, Real.log_one, mul_zero]

/-- Positivity of the Hellinger sum $\sum_{x \in \mathrm{supp}(P)} P(x)^\alpha Q(x)^{1 - \alpha}$
under $P.\mathrm{support} \subseteq Q.\mathrm{support}$. -/
theorem sum_tilted_weight_pos (P Q : PMF X) (hPQ : P.support ⊆ Q.support) (α : ℝ) :
    0 < ∑ x ∈ suppFinset P, (P x).toReal ^ α * (Q x).toReal ^ (1 - α) := by
  obtain ⟨x₀, hx₀⟩ := suppFinset_nonempty P
  exact (mul_pos (Real.rpow_pos_of_pos (toReal_pos_of_mem_suppFinset hx₀) α)
    (Real.rpow_pos_of_pos (toReal_pos_of_support_subset hPQ hx₀) (1 - α))).trans_le
    (Finset.single_le_sum (fun x _ ↦ mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      (Real.rpow_nonneg ENNReal.toReal_nonneg _)) hx₀)

end PreliminariesFintype

/-! ### Full Extended-Order Bridge to `InformationTheory.renyiDiv` on `Measure X` -/

section MeasureBridge

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Absolute continuity of discrete measures `P.toMeasure ≪ Q.toMeasure` is equivalent to support
inclusion `P.support ⊆ Q.support`. -/
theorem toMeasure_absolutelyContinuous_iff {P Q : PMF X} :
    P.toMeasure ≪ Q.toMeasure ↔ P.support ⊆ Q.support := by
  refine ⟨fun hac x hx ↦ ?_, fun hPQ ↦ Measure.AbsolutelyContinuous.mk fun s hs hQs ↦ ?_⟩
  · rw [PMF.mem_support_iff] at hx ⊢
    intro hQx
    have hQ0 : Q.toMeasure {x} = 0 := by
      rw [Q.toMeasure_apply_singleton x (measurableSet_singleton x), hQx]
    have hP0 := hac hQ0
    rw [P.toMeasure_apply_singleton x (measurableSet_singleton x)] at hP0
    exact hx hP0
  · rw [P.toMeasure_apply hs]
    refine tsum_eq_zero_iff.2 fun x ↦ ?_
    by_cases hxs : x ∈ s
    · simp only [Set.indicator_of_mem hxs]
      by_contra hPx
      have hQx : Q x ≠ 0 := hPQ hPx
      have hQ_le : Q x ≤ Q.toMeasure s := by
        rw [← Q.toMeasure_apply_singleton x (measurableSet_singleton x)]
        exact measure_mono (Set.singleton_subset_iff.2 hxs)
      exact hQx (le_antisymm (hQ_le.trans_eq hQs) zero_le)
    · simp [Set.indicator_of_notMem hxs]

variable [Fintype X]

/-- **Bridge between `pmfRenyiDiv` and `InformationTheory.renyiDiv` at finite orders**: for
$\alpha \in (0, 1) \cup (1, \infty)$ and $P.\mathrm{support} \subseteq Q.\mathrm{support}$,
$$\mathrm{ENNReal.ofReal}\,(D_\alpha(P \Vert Q)) =
  \mathrm{InformationTheory.renyiDiv}\,(\mathrm{ENNReal.ofReal}\ \alpha)\ P.\mathrm{toMeasure}\
    Q.\mathrm{toMeasure}.$$ -/
theorem ofReal_pmfRenyiDiv_ofReal_eq_renyiDiv {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1)
    (P Q : PMF X) (hPQ : P.support ⊆ Q.support) :
    ENNReal.ofReal (pmfRenyiDiv (ENNReal.ofReal α) P Q) =
      InformationTheory.renyiDiv (ENNReal.ofReal α) P.toMeasure Q.toMeasure := by
  have hac : P.toMeasure ≪ Q.toMeasure := toMeasure_absolutelyContinuous_iff.2 hPQ
  rw [InformationTheory.renyiDiv_ofReal hα₀ hα₁,
    InformationTheory.hellingerIntegral_fintype_of_ac hα₀ hac,
    pmfRenyiDiv_ofReal_eq_log_sum_rpow hα₀ hα₁ P Q hPQ]
  set Z : ℝ := ∑ x ∈ suppFinset P, (P x).toReal ^ α * (Q x).toReal ^ (1 - α)
  have hZ_pos : 0 < Z := sum_tilted_weight_pos P Q hPQ α
  have hsum_eq : (∑ x ∈ Finset.univ.filter (fun x : X ↦ 0 < Q.toMeasure {x}),
      P.toMeasure {x} ^ α * Q.toMeasure {x} ^ (1 - α)) = ENNReal.ofReal Z := by
    rw [ENNReal.ofReal_sum_of_nonneg fun x _ ↦
      mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
        (Real.rpow_nonneg ENNReal.toReal_nonneg _)]
    have hsub : suppFinset P ⊆ Finset.univ.filter (fun x : X ↦ 0 < Q.toMeasure {x}) := by
      intro x hx
      rw [Finset.mem_filter, Q.toMeasure_apply_singleton x (measurableSet_singleton x)]
      exact ⟨Finset.mem_univ x, pos_iff_ne_zero.2 (hPQ (mem_suppFinset_iff.1 hx))⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hQpos : 0 < (Q x).toReal := toReal_pos_of_support_subset hPQ hx
      rw [P.toMeasure_apply_singleton x (measurableSet_singleton x),
        Q.toMeasure_apply_singleton x (measurableSet_singleton x),
        ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg α),
        ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hα₀.le,
        ← ENNReal.ofReal_rpow_of_pos hQpos,
        ENNReal.ofReal_toReal (P.apply_ne_top x),
        ENNReal.ofReal_toReal (Q.apply_ne_top x)]
    · intro x _ hxP
      have hPx0 : P x = 0 := by simpa using hxP
      simp [P.toMeasure_apply_singleton x (measurableSet_singleton x), hPx0,
        ENNReal.zero_rpow_of_pos hα₀]
  rw [hsum_eq, ENNReal.log_ofReal_of_pos hZ_pos, ← EReal.coe_mul, EReal.real_coe_toENNReal]

/-- **Bridge at $\alpha = 0$**: `ENNReal.ofReal (pmfRenyiDiv 0 P Q)` equals
`InformationTheory.renyiDiv 0 P.toMeasure Q.toMeasure`. -/
theorem ofReal_pmfRenyiDiv_zero_eq_renyiDiv (P Q : PMF X) (hPQ : P.support ⊆ Q.support) :
    ENNReal.ofReal (pmfRenyiDiv 0 P Q) =
      InformationTheory.renyiDiv 0 P.toMeasure Q.toMeasure := by
  rw [InformationTheory.renyiDiv_zero, InformationTheory.hellingerIntegral_zero_fintype,
    pmfRenyiDiv_zero]
  set S : ℝ := ∑ x ∈ suppFinset P, (Q x).toReal
  obtain ⟨x₀, hx₀⟩ := suppFinset_nonempty P
  have hS_pos : 0 < S :=
    (toReal_pos_of_support_subset hPQ hx₀).trans_le
      (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) hx₀)
  have hfilter : Finset.univ.filter (fun x : X ↦ 0 < P.toMeasure {x}) = suppFinset P := by
    ext x
    simp [suppFinset_def, pos_iff_ne_zero]
  have hsum : (∑ x ∈ suppFinset P, Q.toMeasure {x}) = ENNReal.ofReal S := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Q.toMeasure_apply_singleton x (measurableSet_singleton x),
      ENNReal.ofReal_toReal (Q.apply_ne_top x)]
  rw [hfilter, hsum, ENNReal.log_ofReal_of_pos hS_pos, ← EReal.coe_neg, EReal.real_coe_toENNReal]

/-- **Bridge at $\alpha = 1$**: `ENNReal.ofReal (pmfRenyiDiv 1 P Q)` equals
`InformationTheory.renyiDiv 1 P.toMeasure Q.toMeasure`. -/
theorem ofReal_pmfRenyiDiv_one_eq_renyiDiv (P Q : PMF X) (hPQ : P.support ⊆ Q.support) :
    ENNReal.ofReal (pmfRenyiDiv 1 P Q) =
      InformationTheory.renyiDiv 1 P.toMeasure Q.toMeasure := by
  have hac : P.toMeasure ≪ Q.toMeasure := toMeasure_absolutelyContinuous_iff.2 hPQ
  rw [InformationTheory.renyiDiv_one, pmfRenyiDiv_one,
    InformationTheory.klDiv_of_ac_of_integrable hac Integrable.of_finite,
    integral_fintype _]
  · have hunivP : P.toMeasure.real Set.univ = 1 := by simp [Measure.real]
    have hunivQ : Q.toMeasure.real Set.univ = 1 := by simp [Measure.real]
    rw [hunivP, hunivQ, add_sub_cancel_right]
    congr 1
    symm
    rw [← Finset.sum_subset (Finset.subset_univ (suppFinset P))]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hQx : Q.toMeasure {x} ≠ 0 := by
        rw [Q.toMeasure_apply_singleton x (measurableSet_singleton x)]
        exact hPQ (mem_suppFinset_iff.1 hx)
      rw [smul_eq_mul, Measure.llr_eq_log_real_div_real_singleton P.toMeasure Q.toMeasure x hQx
        (measure_ne_top _ _), Measure.real, Measure.real,
        P.toMeasure_apply_singleton x (measurableSet_singleton x),
        Q.toMeasure_apply_singleton x (measurableSet_singleton x)]
    · intro x _ hx
      rw [mem_suppFinset_iff, Classical.not_not] at hx
      rw [Measure.real, P.toMeasure_apply_singleton x (measurableSet_singleton x), hx]
      simp
  · exact Integrable.of_finite

/-- **Bridge at $\alpha = \infty$**: `ENNReal.ofReal (pmfRenyiDiv ∞ P Q)` equals
`InformationTheory.renyiDiv ∞ P.toMeasure Q.toMeasure`. -/
theorem ofReal_pmfRenyiDiv_top_eq_renyiDiv (P Q : PMF X) (hPQ : P.support ⊆ Q.support) :
    ENNReal.ofReal (pmfRenyiDiv ∞ P Q) =
      InformationTheory.renyiDiv ∞ P.toMeasure Q.toMeasure := by
  rw [InformationTheory.renyiDiv_top, pmfRenyiDiv_top]
  set M : ℝ := (suppFinset P).sup' (suppFinset_nonempty P) fun x ↦ (P x).toReal / (Q x).toReal
  have hM_ge1 : 1 ≤ M := by
    by_contra! hlt
    have hsum_lt : ∑ x ∈ suppFinset P, (P x).toReal < ∑ x ∈ suppFinset P, (Q x).toReal := by
      refine Finset.sum_lt_sum_of_nonempty (suppFinset_nonempty P) fun x hx ↦ ?_
      have hQpos : 0 < (Q x).toReal := toReal_pos_of_support_subset hPQ hx
      have hle : (P x).toReal / (Q x).toReal ≤ M :=
        Finset.le_sup' (fun x' ↦ (P x').toReal / (Q x').toReal) hx
      exact (div_lt_one hQpos).1 (hle.trans_lt hlt)
    have hQ_le : ∑ x ∈ suppFinset P, (Q x).toReal ≤ 1 :=
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg).trans_eq
        (PMF.sum_toReal_eq_one Q)
    rw [sum_suppFinset_toReal] at hsum_lt
    linarith
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge1
  have hlog_nn : 0 ≤ Real.log M := Real.log_nonneg hM_ge1
  refine le_antisymm ?_ ?_
  · by_contra! hlt
    have hfin : InformationTheory.maxDiv P.toMeasure Q.toMeasure ≠ ∞ :=
      ne_top_of_lt (hlt.trans_le le_top)
    set c : ℝ := (InformationTheory.maxDiv P.toMeasure Q.toMeasure).toReal
    have hc_nn : 0 ≤ c := ENNReal.toReal_nonneg
    have hmax_eq : InformationTheory.maxDiv P.toMeasure Q.toMeasure = ENNReal.ofReal c :=
      (ENNReal.ofReal_toReal hfin).symm
    have hle_meas : P.toMeasure ≤ ENNReal.ofReal (Real.exp c) • Q.toMeasure :=
      (InformationTheory.maxDiv_le_ofReal_iff hc_nn).1 hmax_eq.le
    have hM_le : M ≤ Real.exp c := by
      refine Finset.sup'_le _ _ fun x hx ↦ ?_
      have hQpos : 0 < (Q x).toReal := toReal_pos_of_support_subset hPQ hx
      have hx_le := hle_meas {x}
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        P.toMeasure_apply_singleton x (measurableSet_singleton x),
        Q.toMeasure_apply_singleton x (measurableSet_singleton x)] at hx_le
      have hx_real : (P x).toReal ≤ Real.exp c * (Q x).toReal := by
        have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Q.apply_ne_top x))
          hx_le
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos c).le] at h1
      exact (div_le_iff₀ hQpos).2 hx_real
    have hlog_le : Real.log M ≤ c := by
      rw [← Real.log_exp c]
      exact Real.log_le_log hM_pos hM_le
    have hofReal : ENNReal.ofReal (Real.log M) ≤ ENNReal.ofReal c :=
      ENNReal.ofReal_le_ofReal hlog_le
    rw [← hmax_eq] at hofReal
    exact (not_le_of_gt hlt) hofReal
  · rw [InformationTheory.maxDiv_le_ofReal_iff hlog_nn, Real.exp_log hM_pos]
    refine Measure.le_iff.2 fun s hs ↦ ?_
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, P.toMeasure_apply hs, Q.toMeasure_apply hs,
      tsum_fintype, tsum_fintype, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    by_cases hxs : x ∈ s
    · simp only [Set.indicator_of_mem hxs]
      by_cases hx : x ∈ suppFinset P
      · have hQpos : 0 < (Q x).toReal := toReal_pos_of_support_subset hPQ hx
        have hle : (P x).toReal ≤ M * (Q x).toReal :=
          (div_le_iff₀ hQpos).1 (Finset.le_sup' (fun x' ↦ (P x').toReal / (Q x').toReal) hx)
        have hofReal := ENNReal.ofReal_le_ofReal hle
        rwa [ENNReal.ofReal_toReal (P.apply_ne_top x), ENNReal.ofReal_mul hM_pos.le,
          ENNReal.ofReal_toReal (Q.apply_ne_top x)] at hofReal
      · rw [mem_suppFinset_iff, Classical.not_not] at hx
        simp [hx]
    · simp [Set.indicator_of_notMem hxs]

/-- **Full extended-order bridge to `InformationTheory.renyiDiv`**: for **all**
$\alpha \in [0, \infty]$ and $P.\mathrm{support} \subseteq Q.\mathrm{support}$,
$$\mathrm{ENNReal.ofReal}\,(D_\alpha(P \Vert Q)) =
  \mathrm{InformationTheory.renyiDiv}\ \alpha\ P.\mathrm{toMeasure}\ Q.\mathrm{toMeasure}.$$ -/
theorem ofReal_pmfRenyiDiv_eq_renyiDiv (α : ℝ≥0∞) (P Q : PMF X) (hPQ : P.support ⊆ Q.support) :
    ENNReal.ofReal (pmfRenyiDiv α P Q) =
      InformationTheory.renyiDiv α P.toMeasure Q.toMeasure := by
  by_cases h0 : α = 0
  · subst h0; exact ofReal_pmfRenyiDiv_zero_eq_renyiDiv P Q hPQ
  by_cases h1 : α = 1
  · subst h1; exact ofReal_pmfRenyiDiv_one_eq_renyiDiv P Q hPQ
  by_cases htop : α = ∞
  · subst htop; exact ofReal_pmfRenyiDiv_top_eq_renyiDiv P Q hPQ
  · have hr₀ : 0 < α.toReal := ENNReal.toReal_pos h0 htop
    have hr₁ : α.toReal ≠ 1 := fun h ↦ h1 ((ENNReal.toReal_eq_one_iff α).1 h)
    have hα_eq : α = ENNReal.ofReal α.toReal := (ENNReal.ofReal_toReal htop).symm
    rw [hα_eq]
    exact ofReal_pmfRenyiDiv_ofReal_eq_renyiDiv hr₀ hr₁ P Q hPQ

end MeasureBridge

end Papers.arxiv_2405_00423
