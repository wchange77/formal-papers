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

public import Papers.arxiv_2405_00423.Preliminaries

import Mathlib.Analysis.MeanInequalities

/-!
# $\tilde{f}$-Mean Information Gain and Proposition 1

This module formalizes Section III ($\tilde{f}$-mean Information Gain) of Ni Ding, Mohammad Amin
Zarrabian, and Parastoo Sadeghi, *$\alpha$-leakage by Rényi Divergence and Sibson Mutual
Information* (`arXiv:2405.00423v1`):
1. The $\tilde{f}$-mean generator $\tilde{f}_\alpha(t) = \exp(\frac{\alpha - 1}{\alpha}t)$, its
   inverse $\tilde{f}_\alpha^{-1}(u) = \frac{\alpha}{\alpha - 1}\log u$, subset $\tilde{f}$-mean
   information gain, and extended-order $\tilde{f}$-mean information gain
   $\tilde{D}_\alpha(\boldsymbol{\Phi}_X \Vert \mathbf{Q}_X \mid \mathbf{P}_X)$ across
   $\alpha \in [0, \infty]$ in both real (`fTildeInfoGain`) and extended-real
   (`fTildeInfoGainEReal`) forms.
2. The explicit maximizer $\boldsymbol{\Phi}_X^*$ (`optimalTiltedPMF`) and Proposition 1,
proving for all $\alpha \in [0, \infty]$ that
   $D_\alpha(\mathbf{P}_X \Vert \mathbf{Q}_X) =
     \max_{\boldsymbol{\Phi}_X}
       \tilde{D}_\alpha(\boldsymbol{\Phi}_X \Vert \mathbf{Q}_X \mid \mathbf{P}_X)$
   is attained at $\boldsymbol{\Phi}_X^*$ — both in `ℝ` (with totalization guard
   $\mathbf{P}_X \ll \boldsymbol{\Phi}_X$ for $\alpha \le 1$) and over the entire unrestricted
   simplex $\triangle_X$ in `EReal`.
3. A concrete counterexample (`counterexample_optimalTiltedPMF_zero_eq_Q`) showing that the proof
   remark on line 301 claiming $\boldsymbol{\Phi}_X^* = \mathbf{Q}_X$ at $\alpha = 0$ fails when
   $\mathrm{supp}(P_X) \subsetneq \mathrm{supp}(Q_X)$, together with the sharp repair
   (`optimalTiltedPMF 0` and `optimalTiltedPMF_zero_of_support_eq`).

## Main declarations

* `Papers.arxiv_2405_00423.fTildeExp`, `Papers.arxiv_2405_00423.fTildeExpInv`,
  `Papers.arxiv_2405_00423.subsetFTildeMean`, `Papers.arxiv_2405_00423.subsetFTildeInfoGain`,
  `Papers.arxiv_2405_00423.fTildeMean`, `Papers.arxiv_2405_00423.fTildeInfoGain`,
  `Papers.arxiv_2405_00423.fTildeInfoGainEReal`: Equation (4) and full
  extended-order $\tilde{f}$-mean information gain.
* `Papers.arxiv_2405_00423.argmaxLikelihoodFinset_eq_univ_filter`,
  `Papers.arxiv_2405_00423.optimalTiltedPMF`,
  `Papers.arxiv_2405_00423.fTildeInfoGain_optimalTiltedPMF`,
  `Papers.arxiv_2405_00423.fTildeInfoGain_le_pmfRenyiDiv`,
  `Papers.arxiv_2405_00423.isGreatest_fTildeInfoGain`,
  `Papers.arxiv_2405_00423.csSup_fTildeInfoGain_eq_pmfRenyiDiv`,
  `Papers.arxiv_2405_00423.isGreatest_fTildeInfoGainEReal`,
  `Papers.arxiv_2405_00423.iSup_fTildeInfoGainEReal_eq_pmfRenyiDiv`: Proposition 1.
* `Papers.arxiv_2405_00423.counterexample_optimalTiltedPMF_zero_eq_Q`: counterexample to the
  $\alpha = 0$ maximizer claim $\boldsymbol{\Phi}_X^* = \mathbf{Q}_X$ (`ITW2024.tex:301`) under
  strict support inclusion $\mathrm{supp}(P_X) \subsetneq \mathrm{supp}(Q_X)$.

## Source correspondence

* `\label{eq:DNew}` in `ITW2024.tex` (lines 255–259):
  `subsetFTildeInfoGain`, `subsetFTildeInfoGain_eq_exp_elemInfoGain`,
  `subsetFTildeInfoGain_eq_subsetFTildeMean`, `subsetFTildeInfoGain_singleton`.
* `\label{prop:Fund}` in `ITW2024.tex` (lines 263–302):
  `fTildeInfoGain`, `fTildeInfoGainEReal`, `argmaxLikelihoodFinset_eq_univ_filter`,
  `optimalTiltedPMF`, `fTildeInfoGain_optimalTiltedPMF`,
  `fTildeInfoGain_le_pmfRenyiDiv`, `isGreatest_fTildeInfoGain`,
  `csSup_fTildeInfoGain_eq_pmfRenyiDiv`, `isGreatest_fTildeInfoGainEReal`,
  `iSup_fTildeInfoGainEReal_eq_pmfRenyiDiv`, `counterexample_optimalTiltedPMF_zero_eq_Q`.

## Formalization notes

See `Papers/arxiv_2405_00423/README.md` (`## Formalization Notes` and `## Refuted Key Results`)
for the $\alpha = 0$ maximizer remark at `ITW2024.tex:301`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2405_00423

/-! ### Section III: $\tilde{f}$-Mean Generator and Subset Information Gain -/

section FTildeSubset

variable {X : Type*}

/-- The $\tilde{f}$-mean generator
$\tilde{f}_\alpha(t) = \exp\left(\frac{\alpha - 1}{\alpha}t\right)$ of Section III. -/
def fTildeExp (α t : ℝ) : ℝ :=
  Real.exp (((α - 1) / α) * t)

/-- Definitional unfolding of `fTildeExp`. -/
theorem fTildeExp_def (α t : ℝ) : fTildeExp α t = Real.exp (((α - 1) / α) * t) := (rfl)

/-- The inverse $\tilde{f}$-mean generator $\tilde{f}_\alpha^{-1}(u) =
\frac{\alpha}{\alpha - 1}\log u$ of Section III. -/
def fTildeExpInv (α u : ℝ) : ℝ :=
  (α / (α - 1)) * Real.log u

/-- Definitional unfolding of `fTildeExpInv`. -/
theorem fTildeExpInv_def (α u : ℝ) : fTildeExpInv α u = (α / (α - 1)) * Real.log u := (rfl)

@[simp, grind =]
theorem fTildeExpInv_fTildeExp {α : ℝ} (hα₀ : α ≠ 0) (hα₁ : α ≠ 1) (t : ℝ) :
    fTildeExpInv α (fTildeExp α t) = t := by
  rw [fTildeExpInv_def, fTildeExp_def, Real.log_exp]
  field_simp [hα₀, sub_ne_zero.2 hα₁]

@[simp, grind =]
theorem fTildeExp_fTildeExpInv {α : ℝ} (hα₀ : α ≠ 0) (hα₁ : α ≠ 1) {u : ℝ} (hu : 0 < u) :
    fTildeExp α (fTildeExpInv α u) = u := by
  rw [fTildeExp_def, fTildeExpInv_def]
  have hcancel : (α - 1) / α * (α / (α - 1) * Real.log u) = Real.log u := by
    field_simp [hα₀, sub_ne_zero.2 hα₁]
  rw [hcancel, Real.exp_log hu]

/-- The $\tilde{f}$-mean on an event subset $\mathcal{B} \subseteq X$ with respect to the
normalized restriction of $P$ to $\mathcal{B}$. -/
def subsetFTildeMean (α : ℝ) (P : PMF X) (B : Finset X) (Z : X → ℝ) : ℝ :=
  fTildeExpInv α (∑ x ∈ B, ((P x).toReal / ∑ x' ∈ B, (P x').toReal) * fTildeExp α (Z x))

/-- Definitional unfolding of `subsetFTildeMean`. -/
theorem subsetFTildeMean_def (α : ℝ) (P : PMF X) (B : Finset X) (Z : X → ℝ) :
    subsetFTildeMean α P B Z =
      fTildeExpInv α (∑ x ∈ B, ((P x).toReal / ∑ x' ∈ B, (P x').toReal) * fTildeExp α (Z x)) :=
  (rfl)

/-- **Subset $\tilde{f}$-mean information gain**
$\tilde{D}_\alpha(\boldsymbol{\Phi}_X(\mathcal{B}) \Vert
  \mathbf{Q}_X(\mathcal{B}) \mid \mathbf{P}_X(\mathcal{B}))$
on an event subset $\mathcal{B} \subseteq X$ (`\label{eq:DNew}`, eq. (4)). -/
def subsetFTildeInfoGain (α : ℝ) (Φ Q P : PMF X) (B : Finset X) : ℝ :=
  (α / (α - 1)) * Real.log (∑ x ∈ B, ((P x).toReal / ∑ x' ∈ B, (P x').toReal) *
    ((Φ x).toReal / (Q x).toReal) ^ ((α - 1) / α))

/-- Definitional unfolding of `subsetFTildeInfoGain`. -/
theorem subsetFTildeInfoGain_def (α : ℝ) (Φ Q P : PMF X) (B : Finset X) :
    subsetFTildeInfoGain α Φ Q P B =
      (α / (α - 1)) * Real.log (∑ x ∈ B, ((P x).toReal / ∑ x' ∈ B, (P x').toReal) *
        ((Φ x).toReal / (Q x).toReal) ^ ((α - 1) / α)) := (rfl)

/-- Second equality of `\label{eq:DNew}` (eq. (4)): expressing
$(\Phi_X(x)/Q_X(x))^{(\alpha - 1)/\alpha}$ via $\exp(\frac{\alpha - 1}{\alpha}
\tilde{D}_\alpha(\Phi_X(x) \Vert Q_X(x)))$. -/
theorem subsetFTildeInfoGain_eq_exp_elemInfoGain (α : ℝ) (Φ Q P : PMF X) (B : Finset X)
    (hPΦ : ∀ x ∈ B, P x ≠ 0 → Φ x ≠ 0) (hPQ : ∀ x ∈ B, P x ≠ 0 → Q x ≠ 0) :
    subsetFTildeInfoGain α Φ Q P B =
      (α / (α - 1)) * Real.log (∑ x ∈ B, ((P x).toReal / ∑ x' ∈ B, (P x').toReal) *
        Real.exp (((α - 1) / α) * elemInfoGain Φ Q x)) := by
  rw [subsetFTildeInfoGain_def]
  congr 2
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  by_cases hPx : P x = 0
  · simp [hPx]
  · have hΦpos : 0 < (Φ x).toReal := ENNReal.toReal_pos (hPΦ x hx hPx) (Φ.apply_ne_top x)
    have hQpos : 0 < (Q x).toReal := ENNReal.toReal_pos (hPQ x hx hPx) (Q.apply_ne_top x)
    rw [elemInfoGain_def, Real.rpow_def_of_pos (div_pos hΦpos hQpos),
      mul_comm (Real.log ((Φ x).toReal / (Q x).toReal))]

/-- Third equality of `\label{eq:DNew}` (eq. (4)):
$\tilde{D}_\alpha(\boldsymbol{\Phi}_X(\mathcal{B}) \Vert
  \mathbf{Q}_X(\mathcal{B}) \mid \mathbf{P}_X(\mathcal{B}))$
equals the $\tilde{f}$-mean of the elementary information gain on $\mathcal{B}$. -/
theorem subsetFTildeInfoGain_eq_subsetFTildeMean (α : ℝ) (Φ Q P : PMF X) (B : Finset X)
    (hPΦ : ∀ x ∈ B, P x ≠ 0 → Φ x ≠ 0) (hPQ : ∀ x ∈ B, P x ≠ 0 → Q x ≠ 0) :
    subsetFTildeInfoGain α Φ Q P B = subsetFTildeMean α P B (elemInfoGain Φ Q) := by
  rw [subsetFTildeInfoGain_eq_exp_elemInfoGain α Φ Q P B hPΦ hPQ, subsetFTildeMean_def,
    fTildeExpInv_def]
  rfl

/-- Singleton reduction of `\label{eq:DNew}` (Footnote 2, line 260). -/
theorem subsetFTildeInfoGain_singleton {α : ℝ} (hα₀ : α ≠ 0) (hα₁ : α ≠ 1) (Φ Q P : PMF X) (x : X)
    (hPx : P x ≠ 0) (hΦx : Φ x ≠ 0) (hQx : Q x ≠ 0) :
    subsetFTildeInfoGain α Φ Q P {x} = elemInfoGain Φ Q x := by
  have hPpos : 0 < (P x).toReal := ENNReal.toReal_pos hPx (P.apply_ne_top x)
  rw [subsetFTildeInfoGain_eq_subsetFTildeMean α Φ Q P {x}
    (fun y hy ↦ by simp only [Finset.mem_singleton] at hy; subst hy; exact fun _ ↦ hΦx)
    (fun y hy ↦ by simp only [Finset.mem_singleton] at hy; subst hy; exact fun _ ↦ hQx),
    subsetFTildeMean_def, Finset.sum_singleton, Finset.sum_singleton, div_self hPpos.ne', one_mul,
    fTildeExpInv_fTildeExp hα₀ hα₁]

end FTildeSubset

/-! ### Full Extended-Order $\tilde{f}$-Mean Information Gain and Explicit Maximizer -/

section FTildeInfoGain

variable {X : Type*} [Fintype X]

/-- The $\tilde{f}$-mean $\tilde{f}_\alpha^{-1}(\mathbb{E}_{P_X}[\tilde{f}_\alpha(Z(X))])$ of a
function $Z : X \to \mathbb{R}$ with respect to a frequency distribution $P$ on $X$. -/
def fTildeMean (α : ℝ) (P : PMF X) (Z : X → ℝ) : ℝ :=
  fTildeExpInv α (∑ x ∈ suppFinset P, (P x).toReal * fTildeExp α (Z x))

/-- Definitional unfolding of `fTildeMean`. -/
theorem fTildeMean_def (α : ℝ) (P : PMF X) (Z : X → ℝ) :
    fTildeMean α P Z =
      fTildeExpInv α (∑ x ∈ suppFinset P, (P x).toReal * fTildeExp α (Z x)) := (rfl)

/-- **Extended-order $\tilde{f}$-mean information gain**
$\tilde{D}_\alpha(\boldsymbol{\Phi}_X \Vert \mathbf{Q}_X \mid \mathbf{P}_X)$ across
$\alpha \in [0, \infty]$ (Section III, lines 263–271). -/
def fTildeInfoGain (α : ℝ≥0∞) (Φ Q P : PMF X) : ℝ :=
  if α = 0 then
    Real.log ((suppFinset P).inf' (suppFinset_nonempty P) fun x ↦ (Φ x).toReal / (Q x).toReal)
  else if α = 1 then
    ∑ x ∈ suppFinset P, (P x).toReal * Real.log ((Φ x).toReal / (Q x).toReal)
  else if α = ∞ then
    Real.log (∑ x ∈ suppFinset P, (P x).toReal * ((Φ x).toReal / (Q x).toReal))
  else
    (α.toReal / (α.toReal - 1)) * Real.log (∑ x ∈ suppFinset P,
      (P x).toReal * ((Φ x).toReal / (Q x).toReal) ^ ((α.toReal - 1) / α.toReal))

/-- Definitional unfolding of `fTildeInfoGain`. -/
theorem fTildeInfoGain_def (α : ℝ≥0∞) (Φ Q P : PMF X) :
    fTildeInfoGain α Φ Q P =
      if α = 0 then
        Real.log ((suppFinset P).inf' (suppFinset_nonempty P) fun x ↦ (Φ x).toReal / (Q x).toReal)
      else if α = 1 then
        ∑ x ∈ suppFinset P, (P x).toReal * Real.log ((Φ x).toReal / (Q x).toReal)
      else if α = ∞ then
        Real.log (∑ x ∈ suppFinset P, (P x).toReal * ((Φ x).toReal / (Q x).toReal))
      else
        (α.toReal / (α.toReal - 1)) * Real.log (∑ x ∈ suppFinset P,
          (P x).toReal * ((Φ x).toReal / (Q x).toReal) ^ ((α.toReal - 1) / α.toReal)) := (rfl)

@[simp, grind =]
theorem fTildeInfoGain_zero (Φ Q P : PMF X) :
    fTildeInfoGain 0 Φ Q P =
      Real.log ((suppFinset P).inf' (suppFinset_nonempty P) fun x ↦ (Φ x).toReal / (Q x).toReal) :=
  by simp [fTildeInfoGain_def]

@[simp, grind =]
theorem fTildeInfoGain_one (Φ Q P : PMF X) :
    fTildeInfoGain 1 Φ Q P =
      ∑ x ∈ suppFinset P, (P x).toReal * Real.log ((Φ x).toReal / (Q x).toReal) := by
  simp [fTildeInfoGain_def]

@[simp, grind =]
theorem fTildeInfoGain_top (Φ Q P : PMF X) :
    fTildeInfoGain ∞ Φ Q P =
      Real.log (∑ x ∈ suppFinset P, (P x).toReal * ((Φ x).toReal / (Q x).toReal)) := by
  simp [fTildeInfoGain_def]

/-- Full-alphabet sum form at $\alpha = \infty$ (line 269). -/
theorem fTildeInfoGain_top_eq_sum_univ (Φ Q P : PMF X) :
    fTildeInfoGain ∞ Φ Q P = Real.log (∑ x : X, (P x).toReal * ((Φ x).toReal / (Q x).toReal)) := by
  rw [fTildeInfoGain_top, sum_suppFinset_toReal_mul]

theorem fTildeInfoGain_of_ne {α : ℝ≥0∞} (hα₀ : α ≠ 0) (hα₁ : α ≠ 1) (hαtop : α ≠ ∞)
    (Φ Q P : PMF X) :
    fTildeInfoGain α Φ Q P =
      (α.toReal / (α.toReal - 1)) * Real.log (∑ x ∈ suppFinset P,
        (P x).toReal * ((Φ x).toReal / (Q x).toReal) ^ ((α.toReal - 1) / α.toReal)) := by
  rw [fTildeInfoGain_def, ite_eq_right hα₀, ite_eq_right hα₁, ite_eq_right hαtop]

theorem fTildeInfoGain_ofReal {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) (Φ Q P : PMF X) :
    fTildeInfoGain (ENNReal.ofReal α) Φ Q P =
      (α / (α - 1)) * Real.log (∑ x ∈ suppFinset P,
        (P x).toReal * ((Φ x).toReal / (Q x).toReal) ^ ((α - 1) / α)) := by
  have h0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.2 hα₀).ne'
  have h1 : ENNReal.ofReal α ≠ 1 := fun h ↦
    hα₁ (by simpa [hα₀.le] using congrArg ENNReal.toReal h)
  rw [fTildeInfoGain_of_ne h0 h1 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hα₀.le]

/-- Full-alphabet sum form of `fTildeInfoGain` for $\alpha \in (0, 1) \cup (1, \infty)$ (line 266).
-/
theorem fTildeInfoGain_ofReal_eq_sum_univ {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) (Φ Q P : PMF X) :
    fTildeInfoGain (ENNReal.ofReal α) Φ Q P =
      (α / (α - 1)) * Real.log (∑ x : X,
        (P x).toReal * ((Φ x).toReal / (Q x).toReal) ^ ((α - 1) / α)) := by
  rw [fTildeInfoGain_ofReal hα₀ hα₁, sum_suppFinset_toReal_mul]

/-- Equivalence of `fTildeInfoGain` with `subsetFTildeInfoGain` on `Finset.univ`. -/
theorem fTildeInfoGain_ofReal_eq_subsetFTildeInfoGain_univ {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1)
    (Φ Q P : PMF X) :
    fTildeInfoGain (ENNReal.ofReal α) Φ Q P = subsetFTildeInfoGain α Φ Q P Finset.univ := by
  rw [fTildeInfoGain_ofReal_eq_sum_univ hα₀ hα₁, subsetFTildeInfoGain_def, PMF.sum_toReal_eq_one]
  simp only [div_one]

/-- Representation of `fTildeInfoGain` as `fTildeMean` of `elemInfoGain Φ Q`. -/
theorem fTildeInfoGain_ofReal_eq_fTildeMean {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1)
    (Φ Q P : PMF X) (hPΦ : P.support ⊆ Φ.support) (hPQ : P.support ⊆ Q.support) :
    fTildeInfoGain (ENNReal.ofReal α) Φ Q P = fTildeMean α P (elemInfoGain Φ Q) := by
  rw [fTildeInfoGain_ofReal hα₀ hα₁, fTildeMean_def, fTildeExpInv_def]
  congr 2
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hΦpos : 0 < (Φ x).toReal := toReal_pos_of_support_subset hPΦ hx
  have hQpos : 0 < (Q x).toReal := toReal_pos_of_support_subset hPQ hx
  rw [fTildeExp_def, elemInfoGain_def, Real.rpow_def_of_pos (div_pos hΦpos hQpos),
    mul_comm (Real.log ((Φ x).toReal / (Q x).toReal))]

/-- **Extended-real $\tilde{f}$-mean information gain** taking values in `EReal`, returning `⊥`
($-\infty$) on boundary candidates where $\log 0 = -\infty$ (namely when $\alpha \le 1$ and
$P.\mathrm{support} \not\subseteq \Phi.\mathrm{support}$, or when $\alpha > 1$ and
$P.\mathrm{support} \cap \Phi.\mathrm{support} = \emptyset$). This enables maximizing over the
entire unrestricted probability simplex $\triangle_X$ without any support restriction on $\Phi$. -/
def fTildeInfoGainEReal (α : ℝ≥0∞) (Φ Q P : PMF X) : EReal :=
  if α ≤ 1 then
    @ite EReal (P.support ⊆ Φ.support) (Classical.propDecidable _)
      (fTildeInfoGain α Φ Q P : EReal) ⊥
  else
    @ite EReal (∃ x ∈ suppFinset P, Φ x ≠ 0) (Classical.propDecidable _)
      (fTildeInfoGain α Φ Q P : EReal) ⊥

/-- Definitional unfolding of `fTildeInfoGainEReal`. -/
theorem fTildeInfoGainEReal_def (α : ℝ≥0∞) (Φ Q P : PMF X) :
    fTildeInfoGainEReal α Φ Q P =
      if α ≤ 1 then
        @ite EReal (P.support ⊆ Φ.support) (Classical.propDecidable _)
          (fTildeInfoGain α Φ Q P : EReal) ⊥
      else
        @ite EReal (∃ x ∈ suppFinset P, Φ x ≠ 0) (Classical.propDecidable _)
          (fTildeInfoGain α Φ Q P : EReal) ⊥ := (rfl)

theorem fTildeInfoGainEReal_of_support_subset (α : ℝ≥0∞) {Φ Q P : PMF X}
    (hPΦ : P.support ⊆ Φ.support) :
    fTildeInfoGainEReal α Φ Q P = (fTildeInfoGain α Φ Q P : EReal) := by
  rw [fTildeInfoGainEReal_def]
  by_cases h1 : α ≤ 1
  · rw [ite_eq_left h1, ite_eq_left hPΦ]
  · rw [ite_eq_right h1]
    obtain ⟨x₀, hx₀⟩ := suppFinset_nonempty P
    have hinter : ∃ x ∈ suppFinset P, Φ x ≠ 0 :=
      ⟨x₀, hx₀,
        (Φ.mem_support_iff x₀).1 (hPΦ ((P.mem_support_iff x₀).2 (mem_suppFinset_iff.1 hx₀)))⟩
    exact ite_eq_left hinter

/-! #### Explicit maximizer $\boldsymbol{\Phi}_X^*$ of Proposition 1 -/

/-- The subset $\arg\max_{x \in \mathrm{supp}(P_X)} \frac{P_X(x)}{Q_X(x)}$. -/
def argmaxLikelihoodFinset (P Q : PMF X) : Finset X :=
  (suppFinset P).filter fun x ↦
    (P x).toReal / (Q x).toReal =
      (suppFinset P).sup' (suppFinset_nonempty P) fun x' ↦ (P x').toReal / (Q x').toReal

/-- Definitional unfolding of `argmaxLikelihoodFinset`. -/
theorem argmaxLikelihoodFinset_def (P Q : PMF X) :
    argmaxLikelihoodFinset P Q =
      (suppFinset P).filter fun x ↦
        (P x).toReal / (Q x).toReal =
          (suppFinset P).sup' (suppFinset_nonempty P)
            fun x' ↦ (P x').toReal / (Q x').toReal := (rfl)

@[simp]
theorem mem_argmaxLikelihoodFinset_iff {P Q : PMF X} {x : X} :
    x ∈ argmaxLikelihoodFinset P Q ↔
      x ∈ suppFinset P ∧
        (P x).toReal / (Q x).toReal =
          (suppFinset P).sup' (suppFinset_nonempty P) fun x' ↦ (P x').toReal / (Q x').toReal := by
  simp [argmaxLikelihoodFinset_def]

theorem argmaxLikelihoodFinset_subset_suppFinset (P Q : PMF X) :
    argmaxLikelihoodFinset P Q ⊆ suppFinset P :=
  Finset.filter_subset _ _

/-- On a finite alphabet, `argmaxLikelihoodFinset P Q` is always nonempty. -/
theorem argmaxLikelihoodFinset_nonempty (P Q : PMF X) :
    (argmaxLikelihoodFinset P Q).Nonempty := by
  obtain ⟨x, hx, hmax⟩ := Finset.exists_mem_eq_sup' (suppFinset_nonempty P)
    (fun x' ↦ (P x').toReal / (Q x').toReal)
  exact ⟨x, mem_argmaxLikelihoodFinset_iff.2 ⟨hx, hmax.symm⟩⟩

/-- Under $\mathbf{P}_X \ll \mathbf{Q}_X$, `argmaxLikelihoodFinset P Q` coincides with the
full-alphabet $\arg\max_{x \in X} \frac{P_X(x)}{Q_X(x)}$ (`ITW2024.tex:301`), since outside
$\mathrm{supp}(P_X)$ the ratio is $0 < 1 \le \max_{x'} \frac{P_X(x')}{Q_X(x')}$. -/
theorem argmaxLikelihoodFinset_eq_univ_filter [Nonempty X] (P Q : PMF X)
    (hPQ : P.support ⊆ Q.support) :
    argmaxLikelihoodFinset P Q =
      Finset.univ.filter fun x ↦
        (P x).toReal / (Q x).toReal =
          Finset.univ.sup' Finset.univ_nonempty fun x' ↦ (P x').toReal / (Q x').toReal := by
  set f : X → ℝ := fun x ↦ (P x).toReal / (Q x).toReal
  set M : ℝ := (suppFinset P).sup' (suppFinset_nonempty P) f
  have hM_ge1 : 1 ≤ M := by
    by_contra! hlt
    have hsum_lt : ∑ x ∈ suppFinset P, (P x).toReal < ∑ x ∈ suppFinset P, (Q x).toReal := by
      refine Finset.sum_lt_sum_of_nonempty (suppFinset_nonempty P) fun x hx ↦ ?_
      have hQpos : 0 < (Q x).toReal := toReal_pos_of_support_subset hPQ hx
      exact (div_lt_one hQpos).1 ((Finset.le_sup' f hx).trans_lt hlt)
    have hQ_le : ∑ x ∈ suppFinset P, (Q x).toReal ≤ 1 :=
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg).trans_eq
        (PMF.sum_toReal_eq_one Q)
    rw [sum_suppFinset_toReal] at hsum_lt
    linarith
  have hsup_eq : Finset.univ.sup' Finset.univ_nonempty f = M := by
    refine le_antisymm (Finset.sup'_le _ _ fun x _ ↦ ?_)
      (Finset.sup'_mono f (Finset.subset_univ _) (suppFinset_nonempty P))
    by_cases hx : x ∈ suppFinset P
    · exact Finset.le_sup' f hx
    · have hfx0 : f x = 0 := by simp [f, toReal_eq_zero_of_notMem_suppFinset hx]
      exact hfx0.le.trans (zero_le_one.trans hM_ge1)
  ext x
  simp only [mem_argmaxLikelihoodFinset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  change (x ∈ suppFinset P ∧ f x = M) ↔ f x = Finset.univ.sup' Finset.univ_nonempty f
  rw [hsup_eq]
  refine ⟨fun h ↦ h.2, fun hfx ↦ ⟨?_, hfx⟩⟩
  by_contra hx
  have hfx0 : f x = 0 := by simp [f, toReal_eq_zero_of_notMem_suppFinset hx]
  linarith

omit [Fintype X] in
private lemma exists_pos_tilted_weight (α : ℝ) (P Q : PMF X) (hPQ : P.support ⊆ Q.support) :
    ∃ x : X, 0 < (P x).toReal ^ α / (Q x).toReal ^ (α - 1) := by
  obtain ⟨x₀, hx₀⟩ := P.support_nonempty
  have hPpos := ENNReal.toReal_pos ((P.mem_support_iff x₀).1 hx₀) (P.apply_ne_top x₀)
  have hQpos := ENNReal.toReal_pos ((Q.mem_support_iff x₀).1 (hPQ hx₀)) (Q.apply_ne_top x₀)
  exact ⟨x₀, div_pos (Real.rpow_pos_of_pos hPpos α) (Real.rpow_pos_of_pos hQpos (α - 1))⟩

omit [Fintype X] in
private lemma exists_pos_zero_weight (P Q : PMF X) (hPQ : P.support ⊆ Q.support) :
    ∃ x : X, 0 < (if P x ≠ 0 then (Q x).toReal else 0) := by
  obtain ⟨x₀, hx₀⟩ := P.support_nonempty
  have hPx₀ : P x₀ ≠ 0 := (P.mem_support_iff x₀).1 hx₀
  have hQpos := ENNReal.toReal_pos ((Q.mem_support_iff x₀).1 (hPQ hx₀)) (Q.apply_ne_top x₀)
  exact ⟨x₀, by rw [ite_eq_left hPx₀]; exact hQpos⟩

private lemma exists_pos_top_weight (P Q : PMF X) :
    ∃ x : X, 0 < @ite ℝ (x ∈ argmaxLikelihoodFinset P Q) (Classical.propDecidable _) 1 0 := by
  obtain ⟨x₀, hx₀⟩ := argmaxLikelihoodFinset_nonempty P Q
  exact ⟨x₀, by rw [ite_eq_left hx₀]; exact zero_lt_one⟩

/-- **Optimal tilted probability distribution** $\boldsymbol{\Phi}_X^*$ maximizing
$\tilde{D}_\alpha(\boldsymbol{\Phi}_X \Vert \mathbf{Q}_X \mid \mathbf{P}_X)$ in Proposition 1
(`\label{prop:Fund}`, lines 279 and 301). At $\alpha = 0$, this is the normalized restriction of
$\mathbf{Q}_X$ to $\mathrm{supp}(P_X)$ (the $\alpha \to 0^+$ limit), which coincides with
$\mathbf{Q}_X$ when $\mathrm{supp}(P_X) = \mathrm{supp}(Q_X)$. -/
def optimalTiltedPMF (α : ℝ≥0∞) (P Q : PMF X) (hPQ : P.support ⊆ Q.support) : PMF X :=
  if h0 : α = 0 then
    mkNormalizedPMF (fun x ↦ if P x ≠ 0 then (Q x).toReal else 0)
      (fun x ↦ by split_ifs <;> positivity) (exists_pos_zero_weight P Q hPQ)
  else if htop : α = ∞ then
    mkNormalizedPMF
      (fun x ↦ @ite ℝ (x ∈ argmaxLikelihoodFinset P Q) (Classical.propDecidable _) 1 0)
      (fun x ↦ by by_cases hx : x ∈ argmaxLikelihoodFinset P Q <;> simp [hx])
      (exists_pos_top_weight P Q)
  else
    mkNormalizedPMF (fun x ↦ (P x).toReal ^ α.toReal / (Q x).toReal ^ (α.toReal - 1))
      (fun x ↦ div_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
        (Real.rpow_nonneg ENNReal.toReal_nonneg _))
      (exists_pos_tilted_weight α.toReal P Q hPQ)

/-- Pointwise formula for $\Phi_X^*(x)$ at any finite positive order $\alpha \in (0, \infty)$
(line 279). -/
@[simp, grind =]
theorem optimalTiltedPMF_ofReal_toReal {α : ℝ} (hα₀ : 0 < α) (P Q : PMF X)
    (hPQ : P.support ⊆ Q.support) (x : X) :
    (optimalTiltedPMF (ENNReal.ofReal α) P Q hPQ x).toReal =
      ((P x).toReal ^ α / (Q x).toReal ^ (α - 1)) /
        ∑ x' : X, ((P x').toReal ^ α / (Q x').toReal ^ (α - 1)) := by
  have h0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.2 hα₀).ne'
  have htop : ENNReal.ofReal α ≠ ∞ := ENNReal.ofReal_ne_top
  rw [optimalTiltedPMF, dite_eq_right_of_eq_false (eq_false h0),
    dite_eq_right_of_eq_false (eq_false htop), mkNormalizedPMF_toReal,
    ENNReal.toReal_ofReal hα₀.le]

/-- At $\alpha = 1$, $\boldsymbol{\Phi}_X^* = \mathbf{P}_X$ (line 301). -/
@[simp, grind =]
theorem optimalTiltedPMF_one (P Q : PMF X) (hPQ : P.support ⊆ Q.support) :
    optimalTiltedPMF 1 P Q hPQ = P := by
  ext x
  have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by simp
  have htr := optimalTiltedPMF_ofReal_toReal zero_lt_one P Q hPQ x
  rw [← h1] at htr
  simp only [sub_self, Real.rpow_zero, div_one, Real.rpow_one, PMF.sum_toReal_eq_one] at htr
  rw [← ENNReal.ofReal_toReal ((optimalTiltedPMF 1 P Q hPQ).apply_ne_top x), htr,
    ENNReal.ofReal_toReal (P.apply_ne_top x)]

/-- Pointwise formula for $\Phi_X^*(x)$ at $\alpha = 0$. -/
@[simp, grind =]
theorem optimalTiltedPMF_zero_toReal (P Q : PMF X) (hPQ : P.support ⊆ Q.support) (x : X) :
    (optimalTiltedPMF 0 P Q hPQ x).toReal =
      (if P x ≠ 0 then (Q x).toReal else 0) / ∑ x' ∈ suppFinset P, (Q x').toReal := by
  simp only [optimalTiltedPMF, ↓reduceDIte, mkNormalizedPMF_toReal]
  congr 1
  rw [suppFinset_def, Finset.sum_filter]

/-- When $\mathrm{supp}(P_X) = \mathrm{supp}(Q_X)$, the $\alpha = 0$ maximizer
$\boldsymbol{\Phi}_X^*$ equals $\mathbf{Q}_X$ (sharp repair of line 301). -/
theorem optimalTiltedPMF_zero_of_support_eq (P Q : PMF X) (hPQ : P.support = Q.support) :
    optimalTiltedPMF 0 P Q hPQ.subset = Q := by
  ext x
  have htr := optimalTiltedPMF_zero_toReal P Q hPQ.subset x
  have hsupp : suppFinset P = suppFinset Q := by
    rw [← Finset.coe_inj, coe_suppFinset, coe_suppFinset, hPQ]
  rw [hsupp, sum_suppFinset_toReal Q, div_one] at htr
  have hite : (if P x ≠ 0 then (Q x).toReal else 0) = (Q x).toReal := by
    by_cases hPx : P x ≠ 0
    · rw [ite_eq_left hPx]
    · rw [ite_eq_right hPx]
      have hnot : x ∉ Q.support := hPQ ▸ (P.mem_support_iff x).not.2 hPx
      simp [(Q.mem_support_iff x).not_left.1 hnot]
  rw [hite] at htr
  rw [← ENNReal.ofReal_toReal ((optimalTiltedPMF 0 P Q hPQ.subset).apply_ne_top x), htr,
    ENNReal.ofReal_toReal (Q.apply_ne_top x)]

/-- Pointwise formula for $\Phi_X^*(x)$ at $\alpha = \infty$ (line 301). -/
@[simp, grind =]
theorem optimalTiltedPMF_top_toReal (P Q : PMF X) (hPQ : P.support ⊆ Q.support) (x : X) :
    (optimalTiltedPMF ∞ P Q hPQ x).toReal =
      @ite ℝ (x ∈ argmaxLikelihoodFinset P Q) (Classical.propDecidable _)
        ((argmaxLikelihoodFinset P Q).card : ℝ)⁻¹ 0 := by
  have h0 : (∞ : ℝ≥0∞) ≠ 0 := ENNReal.top_ne_zero
  rw [optimalTiltedPMF, dite_eq_right_of_eq_false (eq_false h0),
    dite_eq_left_of_eq_true (eq_true rfl), mkNormalizedPMF_toReal]
  have hsum : (∑ x' : X,
      @ite ℝ (x' ∈ argmaxLikelihoodFinset P Q) (Classical.propDecidable _) 1 0) =
      (argmaxLikelihoodFinset P Q).card := by
    rw [← Finset.sum_subset (Finset.subset_univ (argmaxLikelihoodFinset P Q))]
    · rw [Finset.sum_congr rfl fun x' hx' ↦ ite_eq_left hx', Finset.sum_const, nsmul_eq_mul,
        mul_one]
    · intro x' _ hx'
      exact ite_eq_right hx'
  rw [hsum]
  by_cases hx : x ∈ argmaxLikelihoodFinset P Q <;> simp [hx, div_eq_mul_inv]

/-- For every finite order $\alpha \in [0, \infty)$, the support of $\boldsymbol{\Phi}_X^*$ equals
$\mathrm{supp}(P_X)$. -/
@[simp]
theorem support_optimalTiltedPMF {α : ℝ≥0∞} (hαtop : α ≠ ∞) (P Q : PMF X)
    (hPQ : P.support ⊆ Q.support) :
    (optimalTiltedPMF α P Q hPQ).support = P.support := by
  ext x
  by_cases h0 : α = 0
  · subst h0
    rw [optimalTiltedPMF, dite_eq_left_of_eq_true (eq_true rfl),
      mem_support_mkNormalizedPMF_iff, PMF.mem_support_iff]
    by_cases hPx : P x ≠ 0
    · rw [ite_eq_left hPx]
      exact ⟨fun _ ↦ hPx, fun _ ↦ toReal_pos_of_support_subset hPQ (mem_suppFinset_iff.2 hPx)⟩
    · rw [ite_eq_right hPx]
      exact ⟨fun h ↦ False.elim (lt_irrefl 0 h), fun h ↦ False.elim (hPx h)⟩
  · rw [optimalTiltedPMF, dite_eq_right_of_eq_false (eq_false h0),
      dite_eq_right_of_eq_false (eq_false hαtop), mem_support_mkNormalizedPMF_iff,
      PMF.mem_support_iff]
    have hr₀ : 0 < α.toReal := ENNReal.toReal_pos h0 hαtop
    by_cases hPx : P x ≠ 0
    · have hx : x ∈ suppFinset P := mem_suppFinset_iff.2 hPx
      have hPpos : 0 < (P x).toReal := toReal_pos_of_mem_suppFinset hx
      have hQpos : 0 < (Q x).toReal := toReal_pos_of_support_subset hPQ hx
      exact ⟨fun _ ↦ hPx,
        fun _ ↦ div_pos (Real.rpow_pos_of_pos hPpos _) (Real.rpow_pos_of_pos hQpos _)⟩
    · push Not at hPx
      simp [hPx, Real.zero_rpow hr₀.ne']

/-- For every extended order $\alpha \in [0, \infty]$, `optimalTiltedPMF α P Q hPQ` has some point
of positive mass inside `suppFinset P`. -/
theorem exists_mem_suppFinset_optimalTiltedPMF_ne_zero (α : ℝ≥0∞) (P Q : PMF X)
    (hPQ : P.support ⊆ Q.support) :
    ∃ x ∈ suppFinset P, optimalTiltedPMF α P Q hPQ x ≠ 0 := by
  by_cases htop : α = ∞
  · subst htop
    obtain ⟨x₀, hx₀⟩ := argmaxLikelihoodFinset_nonempty P Q
    refine ⟨x₀, argmaxLikelihoodFinset_subset_suppFinset P Q hx₀, ?_⟩
    have hpos : 0 < (optimalTiltedPMF ∞ P Q hPQ x₀).toReal := by
      rw [optimalTiltedPMF_top_toReal, ite_eq_left hx₀]
      exact inv_pos.2 (Nat.cast_pos.2 (Finset.card_pos.2 ⟨x₀, hx₀⟩))
    intro h0
    simp [h0] at hpos
  · obtain ⟨x₀, hx₀⟩ := suppFinset_nonempty P
    have hmem : x₀ ∈ (optimalTiltedPMF α P Q hPQ).support := by
      rw [support_optimalTiltedPMF htop]
      exact (P.mem_support_iff x₀).2 (mem_suppFinset_iff.1 hx₀)
    exact ⟨x₀, hx₀, ((optimalTiltedPMF α P Q hPQ).mem_support_iff x₀).1 hmem⟩

private lemma sum_tilted_weight_eq_rpow (P Q : PMF X) (hPQ : P.support ⊆ Q.support)
    {α : ℝ} (hα₀ : 0 < α) :
    (∑ x : X, (P x).toReal ^ α / (Q x).toReal ^ (α - 1)) =
      ∑ x ∈ suppFinset P, (P x).toReal ^ α * (Q x).toReal ^ (1 - α) := by
  rw [← Finset.sum_subset (Finset.subset_univ (suppFinset P))]
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [div_eq_mul_inv, ← Real.rpow_neg (toReal_pos_of_support_subset hPQ hx).le, neg_sub]
  · intro x _ hx
    rw [toReal_eq_zero_of_notMem_suppFinset hx, Real.zero_rpow hα₀.ne', zero_div]

/-! ### Proposition 1 -/

/-- **Attainment in Proposition 1**: for all $\alpha \in [0, \infty]$ and
$\mathbf{P}_X \ll \mathbf{Q}_X$, evaluating `fTildeInfoGain` at `optimalTiltedPMF α P Q hPQ`
recovers `pmfRenyiDiv α P Q`. -/
theorem fTildeInfoGain_optimalTiltedPMF (α : ℝ≥0∞) (P Q : PMF X) (hPQ : P.support ⊆ Q.support) :
    fTildeInfoGain α (optimalTiltedPMF α P Q hPQ) Q P = pmfRenyiDiv α P Q := by
  by_cases h0 : α = 0
  · subst h0
    rw [fTildeInfoGain_zero, pmfRenyiDiv_zero]
    set S : ℝ := ∑ x' ∈ suppFinset P, (Q x').toReal
    obtain ⟨x₀, hx₀⟩ := suppFinset_nonempty P
    have hconst : ((suppFinset P).inf' (suppFinset_nonempty P)
        fun x ↦ (optimalTiltedPMF 0 P Q hPQ x).toReal / (Q x).toReal) = S⁻¹ := by
      have hpt : ∀ x ∈ suppFinset P,
          (optimalTiltedPMF 0 P Q hPQ x).toReal / (Q x).toReal = S⁻¹ := fun x hx ↦ by
        have hQpos : 0 < (Q x).toReal := toReal_pos_of_support_subset hPQ hx
        rw [optimalTiltedPMF_zero_toReal, ite_eq_left (mem_suppFinset_iff.1 hx), div_div,
          mul_comm S, ← div_div, div_self hQpos.ne', one_div]
      exact le_antisymm ((Finset.inf'_le _ hx₀).trans_eq (hpt x₀ hx₀))
        (Finset.le_inf' _ _ fun x hx ↦ (hpt x hx).ge)
    rw [hconst, Real.log_inv]
  by_cases h1 : α = 1
  · subst h1; rw [optimalTiltedPMF_one, fTildeInfoGain_one, pmfRenyiDiv_one]
  by_cases htop : α = ∞
  · subst htop
    rw [fTildeInfoGain_top, pmfRenyiDiv_top]
    set M : ℝ := (suppFinset P).sup' (suppFinset_nonempty P) fun x' ↦ (P x').toReal / (Q x').toReal
    set A : Finset X := argmaxLikelihoodFinset P Q
    have hA_pos : (0 : ℝ) < A.card :=
      Nat.cast_pos.2 (Finset.card_pos.2 (argmaxLikelihoodFinset_nonempty P Q))
    have hsum : (∑ x ∈ suppFinset P,
        (P x).toReal * ((optimalTiltedPMF ∞ P Q hPQ x).toReal / (Q x).toReal)) = M := by
      rw [← Finset.sum_subset (argmaxLikelihoodFinset_subset_suppFinset P Q)]
      · calc
          ∑ x ∈ A, (P x).toReal * ((optimalTiltedPMF ∞ P Q hPQ x).toReal / (Q x).toReal)
            = ∑ _x ∈ A, (A.card : ℝ)⁻¹ * M := Finset.sum_congr rfl fun x hx ↦ by
              have hM : (P x).toReal / (Q x).toReal = M := (mem_argmaxLikelihoodFinset_iff.1 hx).2
              rw [optimalTiltedPMF_top_toReal, ite_eq_left hx, ← hM]; ring
          _ = M := by
            rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hA_pos.ne', one_mul]
      · intro x _ hxA
        rw [optimalTiltedPMF_top_toReal, ite_eq_right hxA, zero_div, mul_zero]
    rw [hsum]
  · set r : ℝ := α.toReal
    have hr₀ : 0 < r := ENNReal.toReal_pos h0 htop
    have hr₁ : r ≠ 1 := fun h ↦ h1 ((ENNReal.toReal_eq_one_iff α).1 h)
    have hα_eq : α = ENNReal.ofReal r := (ENNReal.ofReal_toReal htop).symm
    rw [hα_eq, fTildeInfoGain_ofReal hr₀ hr₁, pmfRenyiDiv_ofReal_eq_log_sum_rpow hr₀ hr₁ P Q hPQ]
    set Z : ℝ := ∑ x ∈ suppFinset P, (P x).toReal ^ r * (Q x).toReal ^ (1 - r)
    have hZ_pos : 0 < Z := sum_tilted_weight_pos P Q hPQ r
    have hZ_sum : (∑ x' : X, (P x').toReal ^ r / (Q x').toReal ^ (r - 1)) = Z :=
      sum_tilted_weight_eq_rpow P Q hPQ hr₀
    have hinner : (∑ x ∈ suppFinset P,
        (P x).toReal *
          ((optimalTiltedPMF (ENNReal.ofReal r) P Q hPQ x).toReal / (Q x).toReal) ^
            ((r - 1) / r)) = Z ^ r⁻¹ := by
      have hterm : ∀ x ∈ suppFinset P,
          (P x).toReal *
            ((optimalTiltedPMF (ENNReal.ofReal r) P Q hPQ x).toReal / (Q x).toReal) ^
              ((r - 1) / r) =
            Z ^ (-((r - 1) / r)) * ((P x).toReal ^ r * (Q x).toReal ^ (1 - r)) := fun x hx ↦ by
        have hPpos : 0 < (P x).toReal := toReal_pos_of_mem_suppFinset hx
        have hQpos : 0 < (Q x).toReal := toReal_pos_of_support_subset hPQ hx
        rw [optimalTiltedPMF_ofReal_toReal hr₀ P Q hPQ x, hZ_sum]
        have hratio : ((P x).toReal ^ r / (Q x).toReal ^ (r - 1) / Z) / (Q x).toReal =
            Z⁻¹ * ((P x).toReal / (Q x).toReal) ^ r := by
          rw [div_div, mul_comm Z, ← div_div, div_eq_mul_inv _ Z, mul_comm _ Z⁻¹]
          congr 1
          rw [Real.div_rpow hPpos.le hQpos.le, div_div, ← Real.rpow_add_one hQpos.ne' (r - 1),
            sub_add_cancel]
        have hQinv : ((Q x).toReal ^ (r - 1))⁻¹ = (Q x).toReal ^ (1 - r) := by
          rw [← Real.rpow_neg hQpos.le, neg_sub]
        rw [hratio, Real.mul_rpow (inv_nonneg.2 hZ_pos.le)
          (Real.rpow_nonneg (div_nonneg hPpos.le hQpos.le) r),
          Real.inv_rpow hZ_pos.le, ← Real.rpow_neg hZ_pos.le,
          ← Real.rpow_mul (div_nonneg hPpos.le hQpos.le), mul_div_cancel₀ _ hr₀.ne',
          Real.div_rpow hPpos.le hQpos.le, div_eq_mul_inv ((P x).toReal ^ (r - 1)), hQinv]
        calc
          (P x).toReal * (Z ^ (-((r - 1) / r)) * ((P x).toReal ^ (r - 1) * (Q x).toReal ^ (1 - r)))
            = Z ^ (-((r - 1) / r)) *
                (((P x).toReal ^ (1 : ℝ) * (P x).toReal ^ (r - 1)) * (Q x).toReal ^ (1 - r)) := by
              rw [Real.rpow_one]; ring
          _ = Z ^ (-((r - 1) / r)) * ((P x).toReal ^ r * (Q x).toReal ^ (1 - r)) := by
              rw [← Real.rpow_add hPpos, add_sub_cancel]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      change Z ^ (-((r - 1) / r)) * Z = Z ^ r⁻¹
      nth_rw 2 [← Real.rpow_one Z]
      rw [← Real.rpow_add hZ_pos]
      congr 1; field_simp [hr₀.ne']; ring
    rw [hinner, Real.log_rpow hZ_pos]
    field_simp [hr₀.ne', sub_ne_zero.2 hr₁]

private lemma fTildeInfoGain_ofReal_le_of_one_lt {r : ℝ} (hr₁ : 1 < r) (Φ Q P : PMF X)
    (hPQ : P.support ⊆ Q.support) (hinter : ∃ x ∈ suppFinset P, Φ x ≠ 0) :
    fTildeInfoGain (ENNReal.ofReal r) Φ Q P ≤ pmfRenyiDiv (ENNReal.ofReal r) P Q := by
  have hr₀ : 0 < r := zero_lt_one.trans hr₁
  have hr_ne1 : r ≠ 1 := hr₁.ne'
  rw [fTildeInfoGain_ofReal hr₀ hr_ne1, pmfRenyiDiv_ofReal_eq_log_sum_rpow hr₀ hr_ne1 P Q hPQ]
  set Z : ℝ := ∑ x ∈ suppFinset P, (P x).toReal ^ r * (Q x).toReal ^ (1 - r)
  have hZ_pos : 0 < Z := sum_tilted_weight_pos P Q hPQ r
  set S : ℝ := ∑ x ∈ suppFinset P,
    (P x).toReal * ((Φ x).toReal / (Q x).toReal) ^ ((r - 1) / r)
  obtain ⟨x₀, hx₀, hΦ₀⟩ := hinter
  have hΦ₀_pos : 0 < (Φ x₀).toReal := ENNReal.toReal_pos hΦ₀ (Φ.apply_ne_top x₀)
  have hS_pos : 0 < S :=
    (mul_pos (toReal_pos_of_mem_suppFinset hx₀)
      (Real.rpow_pos_of_pos (div_pos hΦ₀_pos (toReal_pos_of_support_subset hPQ hx₀)) _)).trans_le
      (Finset.single_le_sum (fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg
        (Real.rpow_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) _)) hx₀)
  have hΦ_sum_le : ∑ x ∈ suppFinset P, (Φ x).toReal ≤ 1 :=
    (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg).trans_eq
      (PMF.sum_toReal_eq_one Φ)
  have hr1_pos : 0 < r - 1 := sub_pos.2 hr₁
  have hw₁ : 0 ≤ r⁻¹ := inv_nonneg.2 hr₀.le
  have hw₂ : 0 ≤ (r - 1) / r := div_nonneg hr1_pos.le hr₀.le
  have hw_sum : r⁻¹ + (r - 1) / r = 1 := by field_simp [hr₀.ne']; ring
  have hpt : ∀ x ∈ suppFinset P,
      Z ^ (-r⁻¹) * ((P x).toReal * ((Φ x).toReal / (Q x).toReal) ^ ((r - 1) / r)) ≤
        r⁻¹ * (Z⁻¹ * ((P x).toReal ^ r * (Q x).toReal ^ (1 - r))) +
        ((r - 1) / r) * (Φ x).toReal := fun x hx ↦ by
    have hPpos : 0 < (P x).toReal := toReal_pos_of_mem_suppFinset hx
    have hQpos : 0 < (Q x).toReal := toReal_pos_of_support_subset hPQ hx
    by_cases hΦx : Φ x = 0
    · have hexp_pos : (r - 1) / r ≠ 0 := (div_pos hr1_pos hr₀).ne'
      simp only [hΦx, ENNReal.toReal_zero, zero_div, Real.zero_rpow hexp_pos, mul_zero, add_zero]
      positivity
    · have hΦpos : 0 < (Φ x).toReal := ENNReal.toReal_pos hΦx (Φ.apply_ne_top x)
      let a : ℝ := Z⁻¹ * ((P x).toReal ^ r * (Q x).toReal ^ (1 - r))
      let b : ℝ := (Φ x).toReal
      have ha : 0 < a := mul_pos (inv_pos.2 hZ_pos)
        (mul_pos (Real.rpow_pos_of_pos hPpos r) (Real.rpow_pos_of_pos hQpos (1 - r)))
      have hgm := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂ ha.le hΦpos.le hw_sum
      have hQinv : ((Q x).toReal ^ ((r - 1) / r))⁻¹ = (Q x).toReal ^ ((1 - r) * r⁻¹) := by
        rw [← Real.rpow_neg hQpos.le]; congr 1; ring
      have hab : a ^ r⁻¹ * b ^ ((r - 1) / r) =
          Z ^ (-r⁻¹) * ((P x).toReal * ((Φ x).toReal / (Q x).toReal) ^ ((r - 1) / r)) := by
        dsimp [a, b]
        rw [Real.mul_rpow (inv_nonneg.2 hZ_pos.le)
          (mul_nonneg (Real.rpow_nonneg hPpos.le r) (Real.rpow_nonneg hQpos.le (1 - r))),
          Real.inv_rpow hZ_pos.le, ← Real.rpow_neg hZ_pos.le,
          Real.mul_rpow (Real.rpow_nonneg hPpos.le r) (Real.rpow_nonneg hQpos.le (1 - r)),
          ← Real.rpow_mul hPpos.le, mul_inv_cancel₀ hr₀.ne', Real.rpow_one,
          ← Real.rpow_mul hQpos.le,
          Real.div_rpow hΦpos.le hQpos.le, div_eq_mul_inv ((Φ x).toReal ^ ((r - 1) / r)), hQinv]
        ring
      rwa [hab] at hgm
  have hsum_le : Z ^ (-r⁻¹) * S ≤ 1 := by
    calc
      Z ^ (-r⁻¹) * S
        = ∑ x ∈ suppFinset P,
            Z ^ (-r⁻¹) * ((P x).toReal * ((Φ x).toReal / (Q x).toReal) ^ ((r - 1) / r)) := by
          rw [← Finset.mul_sum]
      _ ≤ ∑ x ∈ suppFinset P,
            (r⁻¹ * (Z⁻¹ * ((P x).toReal ^ r * (Q x).toReal ^ (1 - r))) +
              ((r - 1) / r) * (Φ x).toReal) := Finset.sum_le_sum hpt
      _ = r⁻¹ * (Z⁻¹ * Z) + ((r - 1) / r) * ∑ x ∈ suppFinset P, (Φ x).toReal := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ r⁻¹ * 1 + ((r - 1) / r) * 1 := by
          rw [inv_mul_cancel₀ hZ_pos.ne']
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hΦ_sum_le hw₂)
      _ = 1 := by linarith
  have hS_le_Zr : S ≤ Z ^ r⁻¹ := by
    have hZr_pos : 0 < Z ^ r⁻¹ := Real.rpow_pos_of_pos hZ_pos r⁻¹
    have hmul := mul_le_mul_of_nonneg_left hsum_le hZr_pos.le
    rw [← mul_assoc, ← Real.rpow_add hZ_pos, add_neg_cancel, Real.rpow_zero, one_mul,
      mul_one] at hmul
    exact hmul
  have hlog : Real.log S ≤ r⁻¹ * Real.log Z := by
    rw [← Real.log_rpow hZ_pos r⁻¹]
    exact Real.log_le_log hS_pos hS_le_Zr
  calc
    (r / (r - 1)) * Real.log S ≤ (r / (r - 1)) * (r⁻¹ * Real.log Z) :=
      mul_le_mul_of_nonneg_left hlog (div_nonneg hr₀.le hr1_pos.le)
    _ = (r - 1)⁻¹ * Real.log Z := by field_simp [hr₀.ne', hr1_pos.ne']

/-- **Upper bound in Proposition 1**: for all $\alpha \in [0, \infty]$,
$\mathbf{P}_X \ll \mathbf{Q}_X$, and $\mathbf{P}_X \ll \boldsymbol{\Phi}_X$,
$\tilde{D}_\alpha(\boldsymbol{\Phi}_X \Vert \mathbf{Q}_X \mid \mathbf{P}_X) \le
  D_\alpha(\mathbf{P}_X \Vert \mathbf{Q}_X)$. -/
theorem fTildeInfoGain_le_pmfRenyiDiv (α : ℝ≥0∞) (Φ Q P : PMF X)
    (hPQ : P.support ⊆ Q.support) (hPΦ : P.support ⊆ Φ.support) :
    fTildeInfoGain α Φ Q P ≤ pmfRenyiDiv α P Q := by
  by_cases h0 : α = 0
  · subst h0
    rw [fTildeInfoGain_zero, pmfRenyiDiv_zero]
    set m : ℝ := (suppFinset P).inf' (suppFinset_nonempty P) fun x ↦ (Φ x).toReal / (Q x).toReal
    set S : ℝ := ∑ x ∈ suppFinset P, (Q x).toReal
    obtain ⟨x₀, hx₀⟩ := suppFinset_nonempty P
    have hS_pos : 0 < S :=
      (toReal_pos_of_support_subset hPQ hx₀).trans_le
        (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) hx₀)
    have hm_pos : 0 < m := by
      obtain ⟨x₁, hx₁, hmin⟩ := Finset.exists_mem_eq_inf' (suppFinset_nonempty P)
        (fun x ↦ (Φ x).toReal / (Q x).toReal)
      rw [show m = (Φ x₁).toReal / (Q x₁).toReal from hmin]
      exact div_pos (toReal_pos_of_support_subset hPΦ hx₁) (toReal_pos_of_support_subset hPQ hx₁)
    have hmS_le : m * S ≤ 1 := by
      calc
        m * S = ∑ x ∈ suppFinset P, m * (Q x).toReal := by rw [Finset.mul_sum]
        _ ≤ ∑ x ∈ suppFinset P, (Φ x).toReal := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          have hQpos : 0 < (Q x).toReal := toReal_pos_of_support_subset hPQ hx
          exact (le_div_iff₀ hQpos).1 (Finset.inf'_le (fun x' ↦ (Φ x').toReal / (Q x').toReal) hx)
        _ ≤ ∑ x : X, (Φ x).toReal :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg
        _ = 1 := PMF.sum_toReal_eq_one Φ
    have hm_le : m ≤ S⁻¹ := by
      have hmul := mul_le_mul_of_nonneg_right hmS_le (inv_nonneg.2 hS_pos.le)
      rwa [mul_assoc, mul_inv_cancel₀ hS_pos.ne', mul_one, one_mul] at hmul
    rw [← Real.log_inv]
    exact Real.log_le_log hm_pos hm_le
  by_cases h1 : α = 1
  · subst h1
    rw [fTildeInfoGain_one, pmfRenyiDiv_one]
    have hdiff : (∑ x ∈ suppFinset P, (P x).toReal * Real.log ((Φ x).toReal / (Q x).toReal)) -
        (∑ x ∈ suppFinset P, (P x).toReal * Real.log ((P x).toReal / (Q x).toReal)) ≤ 0 := by
      rw [← Finset.sum_sub_distrib]
      calc
        ∑ x ∈ suppFinset P,
            ((P x).toReal * Real.log ((Φ x).toReal / (Q x).toReal) -
              (P x).toReal * Real.log ((P x).toReal / (Q x).toReal))
          = ∑ x ∈ suppFinset P, (P x).toReal * Real.log ((Φ x).toReal / (P x).toReal) := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            have hPpos : 0 < (P x).toReal := toReal_pos_of_mem_suppFinset hx
            have hQpos : 0 < (Q x).toReal := toReal_pos_of_support_subset hPQ hx
            have hΦpos : 0 < (Φ x).toReal := toReal_pos_of_support_subset hPΦ hx
            rw [← mul_sub, ← Real.log_div (div_pos hΦpos hQpos).ne' (div_pos hPpos hQpos).ne',
              div_div_div_cancel_right₀ hQpos.ne']
        _ ≤ ∑ x ∈ suppFinset P, ((Φ x).toReal - (P x).toReal) := by
            refine Finset.sum_le_sum fun x hx ↦ ?_
            have hPpos : 0 < (P x).toReal := toReal_pos_of_mem_suppFinset hx
            have hΦpos : 0 < (Φ x).toReal := toReal_pos_of_support_subset hPΦ hx
            have hmul := mul_le_mul_of_nonneg_left
              (Real.log_le_sub_one_of_pos (div_pos hΦpos hPpos)) hPpos.le
            rwa [mul_sub, mul_div_cancel₀ _ hPpos.ne', mul_one] at hmul
        _ = (∑ x ∈ suppFinset P, (Φ x).toReal) - 1 := by
            rw [Finset.sum_sub_distrib, sum_suppFinset_toReal]
        _ ≤ 0 := by
            have hΦ_le : ∑ x ∈ suppFinset P, (Φ x).toReal ≤ 1 :=
              (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg).trans_eq
                (PMF.sum_toReal_eq_one Φ)
            linarith
    linarith
  by_cases htop : α = ∞
  · subst htop
    rw [fTildeInfoGain_top, pmfRenyiDiv_top]
    set M : ℝ := (suppFinset P).sup' (suppFinset_nonempty P) fun x ↦ (P x).toReal / (Q x).toReal
    obtain ⟨x₀, hx₀⟩ := suppFinset_nonempty P
    have hsum_pos : 0 < ∑ x ∈ suppFinset P, (P x).toReal * ((Φ x).toReal / (Q x).toReal) :=
      (mul_pos (toReal_pos_of_mem_suppFinset hx₀)
        (div_pos (toReal_pos_of_support_subset hPΦ hx₀)
          (toReal_pos_of_support_subset hPQ hx₀))).trans_le
        (Finset.single_le_sum (fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg
          (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)) hx₀)
    have hsum_le : ∑ x ∈ suppFinset P, (P x).toReal * ((Φ x).toReal / (Q x).toReal) ≤ M := by
      calc
        ∑ x ∈ suppFinset P, (P x).toReal * ((Φ x).toReal / (Q x).toReal)
          = ∑ x ∈ suppFinset P, (Φ x).toReal * ((P x).toReal / (Q x).toReal) :=
            Finset.sum_congr rfl fun x _ ↦ by ring
        _ ≤ ∑ x ∈ suppFinset P, (Φ x).toReal * M :=
            Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left
              (Finset.le_sup' (fun x' ↦ (P x').toReal / (Q x').toReal) hx) ENNReal.toReal_nonneg
        _ = (∑ x ∈ suppFinset P, (Φ x).toReal) * M := by rw [← Finset.sum_mul]
        _ ≤ 1 * M := by
            have hM_pos : 0 < M :=
              (div_pos (toReal_pos_of_mem_suppFinset hx₀)
                (toReal_pos_of_support_subset hPQ hx₀)).trans_le
                (Finset.le_sup' (fun x' ↦ (P x').toReal / (Q x').toReal) hx₀)
            exact mul_le_mul_of_nonneg_right
              ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg).trans_eq
                (PMF.sum_toReal_eq_one Φ)) hM_pos.le
        _ = M := one_mul M
    exact Real.log_le_log hsum_pos hsum_le
  · set r : ℝ := α.toReal
    have hr₀ : 0 < r := ENNReal.toReal_pos h0 htop
    have hr₁ : r ≠ 1 := fun h ↦ h1 ((ENNReal.toReal_eq_one_iff α).1 h)
    have hα_eq : α = ENNReal.ofReal r := (ENNReal.ofReal_toReal htop).symm
    rcases lt_or_gt_of_ne hr₁ with hlt | hgt
    · rw [hα_eq, fTildeInfoGain_ofReal hr₀ hr₁, pmfRenyiDiv_ofReal_eq_log_sum_rpow hr₀ hr₁ P Q hPQ]
      set Z : ℝ := ∑ x ∈ suppFinset P, (P x).toReal ^ r * (Q x).toReal ^ (1 - r)
      have hZ_pos : 0 < Z := sum_tilted_weight_pos P Q hPQ r
      set S : ℝ := ∑ x ∈ suppFinset P,
        (P x).toReal * ((Φ x).toReal / (Q x).toReal) ^ ((r - 1) / r)
      obtain ⟨x₀, hx₀⟩ := suppFinset_nonempty P
      have hS_pos : 0 < S :=
        (mul_pos (toReal_pos_of_mem_suppFinset hx₀)
          (Real.rpow_pos_of_pos (div_pos (toReal_pos_of_support_subset hPΦ hx₀)
            (toReal_pos_of_support_subset hPQ hx₀)) _)).trans_le
          (Finset.single_le_sum (fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg
            (Real.rpow_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) _)) hx₀)
      have hΦ_sum_le : ∑ x ∈ suppFinset P, (Φ x).toReal ≤ 1 :=
        (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg).trans_eq
          (PMF.sum_toReal_eq_one Φ)
      have h1r : 0 < 1 - r := sub_pos.2 hlt
      have hSr_pos : 0 < S ^ r := Real.rpow_pos_of_pos hS_pos r
      have hpt : ∀ x ∈ suppFinset P,
          (S ^ r)⁻¹ * ((P x).toReal ^ r * (Q x).toReal ^ (1 - r)) ≤
            r * (S⁻¹ * ((P x).toReal * ((Φ x).toReal / (Q x).toReal) ^ ((r - 1) / r))) +
            (1 - r) * (Φ x).toReal := fun x hx ↦ by
        have hPpos : 0 < (P x).toReal := toReal_pos_of_mem_suppFinset hx
        have hQpos : 0 < (Q x).toReal := toReal_pos_of_support_subset hPQ hx
        have hΦpos : 0 < (Φ x).toReal := toReal_pos_of_support_subset hPΦ hx
        let a : ℝ := S⁻¹ * ((P x).toReal * ((Φ x).toReal / (Q x).toReal) ^ ((r - 1) / r))
        let b : ℝ := (Φ x).toReal
        have ha : 0 < a := mul_pos (inv_pos.2 hS_pos)
          (mul_pos hPpos (Real.rpow_pos_of_pos (div_pos hΦpos hQpos) _))
        have hgm := Real.geom_mean_le_arith_mean2_weighted hr₀.le h1r.le ha.le hΦpos.le
          (add_sub_cancel r 1)
        have hQinv : ((Q x).toReal ^ (r - 1))⁻¹ = (Q x).toReal ^ (1 - r) := by
          rw [← Real.rpow_neg hQpos.le, neg_sub]
        have hab : a ^ r * b ^ (1 - r) =
            (S ^ r)⁻¹ * ((P x).toReal ^ r * (Q x).toReal ^ (1 - r)) := by
          dsimp [a, b]
          rw [Real.mul_rpow (inv_nonneg.2 hS_pos.le)
            (mul_nonneg hPpos.le (Real.rpow_nonneg (div_nonneg hΦpos.le hQpos.le) _)),
            Real.inv_rpow hS_pos.le,
            Real.mul_rpow hPpos.le (Real.rpow_nonneg (div_nonneg hΦpos.le hQpos.le) _),
            ← Real.rpow_mul (div_nonneg hΦpos.le hQpos.le), div_mul_cancel₀ _ hr₀.ne',
            Real.div_rpow hΦpos.le hQpos.le, div_eq_mul_inv ((Φ x).toReal ^ (r - 1)), hQinv]
          calc
            (S ^ r)⁻¹ * ((P x).toReal ^ r * ((Φ x).toReal ^ (r - 1) * (Q x).toReal ^ (1 - r))) *
                (Φ x).toReal ^ (1 - r)
              = (S ^ r)⁻¹ * ((P x).toReal ^ r * (Q x).toReal ^ (1 - r)) *
                  ((Φ x).toReal ^ (r - 1) * (Φ x).toReal ^ (1 - r)) := by ring
            _ = (S ^ r)⁻¹ * ((P x).toReal ^ r * (Q x).toReal ^ (1 - r)) := by
                rw [← Real.rpow_add hΦpos, sub_add_sub_cancel, sub_self, Real.rpow_zero, mul_one]
        rwa [hab] at hgm
      have hsum_le : (S ^ r)⁻¹ * Z ≤ 1 := by
        calc
          (S ^ r)⁻¹ * Z
            = ∑ x ∈ suppFinset P, (S ^ r)⁻¹ * ((P x).toReal ^ r * (Q x).toReal ^ (1 - r)) := by
              rw [← Finset.mul_sum]
          _ ≤ ∑ x ∈ suppFinset P,
                (r * (S⁻¹ * ((P x).toReal * ((Φ x).toReal / (Q x).toReal) ^ ((r - 1) / r))) +
                  (1 - r) * (Φ x).toReal) := Finset.sum_le_sum hpt
          _ = r * (S⁻¹ * S) + (1 - r) * ∑ x ∈ suppFinset P, (Φ x).toReal := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
          _ ≤ r * 1 + (1 - r) * 1 := by
              rw [inv_mul_cancel₀ hS_pos.ne']
              exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hΦ_sum_le h1r.le)
          _ = 1 := by ring
      have hZ_le_Sr : Z ≤ S ^ r := by
        have hmul := mul_le_mul_of_nonneg_left hsum_le hSr_pos.le
        rwa [mul_inv_cancel_left₀ hSr_pos.ne', mul_one] at hmul
      have hlog : Real.log Z ≤ r * Real.log S := by
        rw [← Real.log_rpow hS_pos r]
        exact Real.log_le_log hZ_pos hZ_le_Sr
      have hr1_neg : (r - 1)⁻¹ < 0 := inv_lt_zero.2 (sub_lt_zero.2 hlt)
      calc
        r / (r - 1) * Real.log S = (r - 1)⁻¹ * (r * Real.log S) := by ring
        _ ≤ (r - 1)⁻¹ * Real.log Z := mul_le_mul_of_nonpos_left hlog hr1_neg.le
    · obtain ⟨x₀, hx₀⟩ := suppFinset_nonempty P
      rw [hα_eq]
      exact fTildeInfoGain_ofReal_le_of_one_lt hgt Φ Q P hPQ
        ⟨x₀, hx₀, hPΦ (mem_suppFinset_iff.1 hx₀)⟩

/-- At $\alpha = \infty$, the upper bound
$\tilde{D}_\infty(\boldsymbol{\Phi}_X \Vert \mathbf{Q}_X \mid \mathbf{P}_X) \le
  D_\infty(\mathbf{P}_X \Vert \mathbf{Q}_X)$ holds for **all** $\boldsymbol{\Phi}_X \in
\triangle_X$ without any support constraint on $\boldsymbol{\Phi}_X$. -/
theorem fTildeInfoGain_top_le_pmfRenyiDiv_top (Φ Q P : PMF X) (hPQ : P.support ⊆ Q.support) :
    fTildeInfoGain ∞ Φ Q P ≤ pmfRenyiDiv ∞ P Q := by
  rw [fTildeInfoGain_top, pmfRenyiDiv_top]
  set S : ℝ := ∑ x ∈ suppFinset P, (P x).toReal * ((Φ x).toReal / (Q x).toReal)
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
  have hS_le : S ≤ M := by
    calc
      S = ∑ x ∈ suppFinset P, (Φ x).toReal * ((P x).toReal / (Q x).toReal) :=
        Finset.sum_congr rfl fun x _ ↦ by ring
      _ ≤ ∑ x ∈ suppFinset P, (Φ x).toReal * M :=
        Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun x' ↦ (P x').toReal / (Q x').toReal) hx) ENNReal.toReal_nonneg
      _ = (∑ x ∈ suppFinset P, (Φ x).toReal) * M := by rw [← Finset.sum_mul]
      _ ≤ 1 * M := mul_le_mul_of_nonneg_right
          ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg).trans_eq
            (PMF.sum_toReal_eq_one Φ)) (zero_lt_one.trans_le hM_ge1).le
      _ = M := one_mul M
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg
    (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
  · rw [← hS0, Real.log_zero]
    exact Real.log_nonneg hM_ge1
  · exact Real.log_le_log hS_pos hS_le

/-- **Proposition 1 (`\label{prop:Fund}`, `IsGreatest` form in `ℝ`)**: for all
$\alpha \in [0, \infty)$ and $\mathbf{P}_X \ll \mathbf{Q}_X$,
$D_\alpha(\mathbf{P}_X \Vert \mathbf{Q}_X)$ is the greatest value of
$\tilde{D}_\alpha(\boldsymbol{\Phi}_X \Vert \mathbf{Q}_X \mid \mathbf{P}_X)$ over
$\{\boldsymbol{\Phi}_X \in \triangle_X \mid \mathbf{P}_X \ll \boldsymbol{\Phi}_X\}$, attained at
`optimalTiltedPMF α P Q hPQ`. -/
theorem isGreatest_fTildeInfoGain {α : ℝ≥0∞} (hαtop : α ≠ ∞) (P Q : PMF X)
    (hPQ : P.support ⊆ Q.support) :
    IsGreatest ((fun Φ : PMF X ↦ fTildeInfoGain α Φ Q P) ''
      {Φ : PMF X | P.support ⊆ Φ.support}) (pmfRenyiDiv α P Q) := by
  refine ⟨⟨optimalTiltedPMF α P Q hPQ, ?_, fTildeInfoGain_optimalTiltedPMF α P Q hPQ⟩, ?_⟩
  · simp [support_optimalTiltedPMF hαtop P Q hPQ]
  · rintro _ ⟨Φ, hPΦ, rfl⟩
    exact fTildeInfoGain_le_pmfRenyiDiv α Φ Q P hPQ hPΦ

/-- **Proposition 1 (`\label{prop:Fund}` at $\alpha = \infty$, `IsGreatest` form in `ℝ`)**. -/
theorem isGreatest_fTildeInfoGain_top (P Q : PMF X) (hPQ : P.support ⊆ Q.support) :
    IsGreatest (Set.range fun Φ : PMF X ↦ fTildeInfoGain ∞ Φ Q P) (pmfRenyiDiv ∞ P Q) := by
  refine ⟨⟨optimalTiltedPMF ∞ P Q hPQ, fTildeInfoGain_optimalTiltedPMF ∞ P Q hPQ⟩, ?_⟩
  rintro _ ⟨Φ, rfl⟩
  exact fTildeInfoGain_top_le_pmfRenyiDiv_top Φ Q P hPQ

/-- **Proposition 1 (`\label{prop:Fund}`, `sSup` form in `ℝ`)**. -/
theorem csSup_fTildeInfoGain_eq_pmfRenyiDiv {α : ℝ≥0∞} (hαtop : α ≠ ∞) (P Q : PMF X)
    (hPQ : P.support ⊆ Q.support) :
    sSup ((fun Φ : PMF X ↦ fTildeInfoGain α Φ Q P) ''
      {Φ : PMF X | P.support ⊆ Φ.support}) = pmfRenyiDiv α P Q :=
  (isGreatest_fTildeInfoGain hαtop P Q hPQ).csSup_eq

/-- **Proposition 1 (`\label{prop:Fund}` at $\alpha = \infty$, `⨆` form in `ℝ`)**. -/
theorem csSup_fTildeInfoGain_top_eq_pmfRenyiDiv_top (P Q : PMF X) (hPQ : P.support ⊆ Q.support) :
    (⨆ Φ : PMF X, fTildeInfoGain ∞ Φ Q P) = pmfRenyiDiv ∞ P Q :=
  (isGreatest_fTildeInfoGain_top P Q hPQ).csSup_eq

/-- **Unrestricted-simplex upper bound in `EReal`**: for **all** $\alpha \in [0, \infty]$ and
**all** $\boldsymbol{\Phi}_X \in \triangle_X$ (with no support constraint on $\boldsymbol{\Phi}_X$),
`fTildeInfoGainEReal α Φ Q P ≤ (pmfRenyiDiv α P Q : EReal)`. -/
theorem fTildeInfoGainEReal_le_pmfRenyiDiv (α : ℝ≥0∞) (Φ Q P : PMF X)
    (hPQ : P.support ⊆ Q.support) :
    fTildeInfoGainEReal α Φ Q P ≤ (pmfRenyiDiv α P Q : EReal) := by
  rw [fTildeInfoGainEReal_def]
  by_cases h1 : α ≤ 1
  · rw [ite_eq_left h1]
    by_cases hPΦ : P.support ⊆ Φ.support
    · rw [ite_eq_left hPΦ]
      exact EReal.coe_le_coe_iff.2 (fTildeInfoGain_le_pmfRenyiDiv α Φ Q P hPQ hPΦ)
    · rw [ite_eq_right hPΦ]
      exact bot_le
  · rw [ite_eq_right h1]
    by_cases hinter : ∃ x ∈ suppFinset P, Φ x ≠ 0
    · rw [ite_eq_left hinter]
      push Not at h1
      by_cases htop : α = ∞
      · subst htop
        exact EReal.coe_le_coe_iff.2 (fTildeInfoGain_top_le_pmfRenyiDiv_top Φ Q P hPQ)
      · have hgt : 1 < α.toReal := by
          have h1' : (1 : ℝ≥0∞).toReal < α.toReal :=
            (ENNReal.toReal_lt_toReal ENNReal.one_ne_top htop).2 h1
          simpa using h1'
        have hα_eq : α = ENNReal.ofReal α.toReal := (ENNReal.ofReal_toReal htop).symm
        rw [hα_eq]
        exact EReal.coe_le_coe_iff.2 (fTildeInfoGain_ofReal_le_of_one_lt hgt Φ Q P hPQ hinter)
    · rw [ite_eq_right hinter]
      exact bot_le

/-- **Attainment in `EReal`** for all $\alpha \in [0, \infty]$. -/
theorem fTildeInfoGainEReal_optimalTiltedPMF (α : ℝ≥0∞) (P Q : PMF X)
    (hPQ : P.support ⊆ Q.support) :
    fTildeInfoGainEReal α (optimalTiltedPMF α P Q hPQ) Q P = (pmfRenyiDiv α P Q : EReal) := by
  rw [fTildeInfoGainEReal_def]
  by_cases h1 : α ≤ 1
  · have htop : α ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top h1
    rw [ite_eq_left h1, ite_eq_left (support_optimalTiltedPMF htop P Q hPQ).ge,
      fTildeInfoGain_optimalTiltedPMF]
  · rw [ite_eq_right h1, ite_eq_left (exists_mem_suppFinset_optimalTiltedPMF_ne_zero α P Q hPQ),
      fTildeInfoGain_optimalTiltedPMF]

/-- **Proposition 1 (`\label{prop:Fund}`, unrestricted simplex `IsGreatest` form in `EReal`)**:
for **all** $\alpha \in [0, \infty]$ and $\mathbf{P}_X \ll \mathbf{Q}_X$,
$D_\alpha(\mathbf{P}_X \Vert \mathbf{Q}_X)$ is the maximum of `fTildeInfoGainEReal` over the entire
simplex $\triangle_X$. -/
theorem isGreatest_fTildeInfoGainEReal (α : ℝ≥0∞) (P Q : PMF X) (hPQ : P.support ⊆ Q.support) :
    IsGreatest (Set.range fun Φ : PMF X ↦ fTildeInfoGainEReal α Φ Q P)
      (pmfRenyiDiv α P Q : EReal) := by
  refine ⟨⟨optimalTiltedPMF α P Q hPQ, fTildeInfoGainEReal_optimalTiltedPMF α P Q hPQ⟩, ?_⟩
  rintro _ ⟨Φ, rfl⟩
  exact fTildeInfoGainEReal_le_pmfRenyiDiv α Φ Q P hPQ

/-- **Proposition 1 (`\label{prop:Fund}`, unrestricted simplex `⨆` form in `EReal`)**. -/
theorem iSup_fTildeInfoGainEReal_eq_pmfRenyiDiv (α : ℝ≥0∞) (P Q : PMF X)
    (hPQ : P.support ⊆ Q.support) :
    (⨆ Φ : PMF X, fTildeInfoGainEReal α Φ Q P) = (pmfRenyiDiv α P Q : EReal) :=
  (isGreatest_fTildeInfoGainEReal α P Q hPQ).csSup_eq

/-- Nonnegativity of discrete Rényi divergence $D_\alpha(\mathbf{P}_X \Vert \mathbf{Q}_X) \ge 0$
for all $\alpha \in [0, \infty]$ under $\mathbf{P}_X \ll \mathbf{Q}_X$, deduced directly from
Proposition 1 by testing at $\boldsymbol{\Phi}_X = \mathbf{Q}_X$. -/
theorem pmfRenyiDiv_nonneg (α : ℝ≥0∞) (P Q : PMF X) (hPQ : P.support ⊆ Q.support) :
    0 ≤ pmfRenyiDiv α P Q := by
  have hQ_zero : fTildeInfoGain α Q Q P = 0 := by
    by_cases h0 : α = 0
    · subst h0
      rw [fTildeInfoGain_zero]
      have hinf : ((suppFinset P).inf' (suppFinset_nonempty P)
          fun x ↦ (Q x).toReal / (Q x).toReal) = 1 := by
        refine le_antisymm ?_ (Finset.le_inf' _ _ fun x hx ↦
          (div_self (toReal_pos_of_support_subset hPQ hx).ne').ge)
        obtain ⟨x₀, hx₀⟩ := suppFinset_nonempty P
        exact (Finset.inf'_le _ hx₀).trans_eq (div_self (toReal_pos_of_support_subset hPQ hx₀).ne')
      rw [hinf, Real.log_one]
    by_cases h1 : α = 1
    · subst h1
      rw [fTildeInfoGain_one]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [div_self (toReal_pos_of_support_subset hPQ hx).ne', Real.log_one, mul_zero]
    by_cases htop : α = ∞
    · subst htop
      rw [fTildeInfoGain_top]
      have hsum : (∑ x ∈ suppFinset P, (P x).toReal * ((Q x).toReal / (Q x).toReal)) = 1 := by
        calc
          ∑ x ∈ suppFinset P, (P x).toReal * ((Q x).toReal / (Q x).toReal)
            = ∑ x ∈ suppFinset P, (P x).toReal := Finset.sum_congr rfl fun x hx ↦ by
              rw [div_self (toReal_pos_of_support_subset hPQ hx).ne', mul_one]
          _ = 1 := sum_suppFinset_toReal P
      rw [hsum, Real.log_one]
    · rw [fTildeInfoGain_of_ne h0 h1 htop]
      have hsum : (∑ x ∈ suppFinset P,
          (P x).toReal * ((Q x).toReal / (Q x).toReal) ^ ((α.toReal - 1) / α.toReal)) = 1 := by
        calc
          ∑ x ∈ suppFinset P,
              (P x).toReal * ((Q x).toReal / (Q x).toReal) ^ ((α.toReal - 1) / α.toReal)
            = ∑ x ∈ suppFinset P, (P x).toReal := Finset.sum_congr rfl fun x hx ↦ by
              rw [div_self (toReal_pos_of_support_subset hPQ hx).ne', Real.one_rpow, mul_one]
          _ = 1 := sum_suppFinset_toReal P
      rw [hsum, Real.log_one, mul_zero]
  rw [← hQ_zero]
  exact fTildeInfoGain_le_pmfRenyiDiv α Q Q P hPQ hPQ

end FTildeInfoGain

/-! ### Formalization Note: $\alpha = 0$ Maximizer Counterexample (`ITW2024.tex:301`) -/

section ZeroOrderNote

/-- **Counterexample to the $\alpha = 0$ maximizer claim $\boldsymbol{\Phi}_X^* = \mathbf{Q}_X$
in the proof of Proposition 1 (`ITW2024.tex:301`, `arXiv:2405.00423v1`)**: under the standing
assumption $\mathbf{P}_X \ll \mathbf{Q}_X$ (`ITW2024.tex:212`), taking $X = \mathrm{Bool}$,
$\mathbf{P}_X = \delta_{\mathrm{true}}$, and $\mathbf{Q}_X = \mathrm{Unif}(\mathrm{Bool})$ yields
$\tilde{D}_0(\mathbf{Q}_X \Vert \mathbf{Q}_X \mid \mathbf{P}_X) = 0 < \log 2 =
  D_0(\mathbf{P}_X \Vert \mathbf{Q}_X)$, so $\mathbf{Q}_X$ does not attain the maximum. The sharp
maximizer is `optimalTiltedPMF 0 P Q hPQ` (the normalized restriction of $\mathbf{Q}_X$ to
$\mathrm{supp}(P_X)$), which agrees with $\mathbf{Q}_X$ when
$\mathrm{supp}(P_X) = \mathrm{supp}(Q_X)$ (`optimalTiltedPMF_zero_of_support_eq`). -/
theorem counterexample_optimalTiltedPMF_zero_eq_Q :
    ∃ (P Q : PMF Bool) (hPQ : P.support ⊆ Q.support),
      fTildeInfoGain 0 Q Q P < pmfRenyiDiv 0 P Q ∧
      fTildeInfoGain 0 Q Q P = 0 ∧
      pmfRenyiDiv 0 P Q = Real.log 2 ∧
      optimalTiltedPMF 0 P Q hPQ ≠ Q := by
  let P : PMF Bool := PMF.pure true
  let Q : PMF Bool :=
    mkNormalizedPMF (fun _ : Bool ↦ (1 : ℝ)) (fun _ ↦ zero_le_one) ⟨true, zero_lt_one⟩
  have hQ_toReal : ∀ b : Bool, (Q b).toReal = 2⁻¹ := fun b ↦ by
    rw [mkNormalizedPMF_toReal, Fintype.sum_bool]
    norm_num
  have hPQ : P.support ⊆ Q.support := by
    intro b _
    rw [mem_support_mkNormalizedPMF_iff]
    exact zero_lt_one
  have hsuppP : suppFinset P = {true} := by
    ext b
    simp [P, suppFinset_def]
  have hD0 : pmfRenyiDiv 0 P Q = Real.log 2 := by
    rw [pmfRenyiDiv_zero, hsuppP, Finset.sum_singleton, hQ_toReal, Real.log_inv, neg_neg]
  have hQ_val : fTildeInfoGain 0 Q Q P = 0 := by
    rw [fTildeInfoGain_zero]
    have hinf : ((suppFinset P).inf' (suppFinset_nonempty P)
        fun x ↦ (Q x).toReal / (Q x).toReal) = 1 := by
      refine le_antisymm ?_ (Finset.le_inf' _ _ fun x _ ↦ by rw [hQ_toReal]; norm_num)
      obtain ⟨x₀, hx₀⟩ := suppFinset_nonempty P
      exact (Finset.inf'_le _ hx₀).trans_eq (by rw [hQ_toReal]; norm_num)
    rw [hinf, Real.log_one]
  refine ⟨P, Q, hPQ, ?_, hQ_val, hD0, ?_⟩
  · rw [hQ_val, hD0]
    exact Real.log_pos one_lt_two
  · intro heq
    have h1 := fTildeInfoGain_optimalTiltedPMF 0 P Q hPQ
    rw [heq, hQ_val, hD0] at h1
    linarith [Real.log_pos one_lt_two]

end ZeroOrderNote

end Papers.arxiv_2405_00423
