module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ning Kang, Shanzhao Qiu, Shifeng Zhang,
Zhenguo Li, Shutao Xia, "PILC: Practical Image Lossless Compression with an End-to-end GPU
Oriented Neural Framework", arXiv:2206.05279 (v1), https://arxiv.org/abs/2206.05279.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Base-2 Cross-Entropy Decomposition and Gibbs' Inequality (`arXiv:2206.05279v1`)

Formalization of Section 2 (,
Equation ) of Ning Kang, Shanzhao Qiu, Shifeng Zhang, Zhenguo Li, and
Shutao Xia, *PILC: Practical Image Lossless Compression with an End-to-end GPU Oriented Neural
Framework* (`arXiv:2206.05279v1`):

1. **Base-2 Discrete Shannon Entropy (`shannonEntropyBase2`, `pmfShannonEntropyBase2`)**:
   Definition $H(X) = -\sum_{x \in X} p(x) \log_2 p(x)$, non-negativity, and bridges to
   `pmfShannonEntropyReal` and `InformationTheory.pmfEntropyBase 2`.
2. **Expected Codeword Length and Kullback–Leibler Divergence
   (`expectedCodeLengthBase2`, `klDivBase2`, Equation )**:
   Proof of $L(X) = -\sum_{x \in X} p(x) \log_2 q(x) = H(X) + KL(P \Vert Q)$, Gibbs' inequality
   $0 \le KL(P \Vert Q)$ and $H(X) \le L(X)$, and the equality characterization
   $L(X) = H(X) \iff P = Q$.

## Main declarations

- `Papers.arxiv_2206_05279.shannonEntropyBase2`,
  `Papers.arxiv_2206_05279.pmfShannonEntropyBase2`,
  `Papers.arxiv_2206_05279.expectedCodeLengthBase2`,
  `Papers.arxiv_2206_05279.klDivBase2`.
- `Papers.arxiv_2206_05279.expectedCodeLengthBase2_eq_shannonEntropyBase2_add_klDivBase2`,
  `Papers.arxiv_2206_05279.klDivBase2_nonneg`,
  `Papers.arxiv_2206_05279.shannonEntropyBase2_le_expectedCodeLengthBase2`,
  `Papers.arxiv_2206_05279.klDivBase2_eq_zero_iff`,
  `Papers.arxiv_2206_05279.expectedCodeLengthBase2_eq_shannonEntropyBase2_iff`.

## Source correspondence

In `arxiv.tex`:
- Section 2 (, Equation ,
  lines 239–243): `shannonEntropyBase2`, `pmfShannonEntropyBase2`, `expectedCodeLengthBase2`,
  `klDivBase2`, `expectedCodeLengthBase2_eq_shannonEntropyBase2_add_klDivBase2`,
  `klDivBase2_nonneg`, `shannonEntropyBase2_le_expectedCodeLengthBase2`, `klDivBase2_eq_zero_iff`,
  `expectedCodeLengthBase2_eq_shannonEntropyBase2_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_05279

open scoped BigOperators
open InformationTheory

section ExpectedCodeLength

variable {α : Type*} [Fintype α]

/-- Base-2 discrete Shannon entropy $H(X) = -\sum_{x \in \alpha} p(x) \log_2 p(x)$ of a real weight
function $p : \alpha \to \mathbb{R}$ on a finite alphabet $\alpha$ (Section 2,
Equation ). -/
def shannonEntropyBase2 (p : α → ℝ) : ℝ :=
  -∑ x : α, p x * Real.logb 2 (p x)

/-- Definitional unfolding of `shannonEntropyBase2`. -/
lemma shannonEntropyBase2_def (p : α → ℝ) :
    shannonEntropyBase2 p = -∑ x : α, p x * Real.logb 2 (p x) := by
  unfold shannonEntropyBase2
  rfl

/-- Base-2 discrete Shannon entropy of a `PMF α` on a finite alphabet. -/
def pmfShannonEntropyBase2 (p : PMF α) : ℝ :=
  shannonEntropyBase2 (fun x ↦ (p x).toReal)

/-- Definitional unfolding of `pmfShannonEntropyBase2`. -/
lemma pmfShannonEntropyBase2_def (p : PMF α) :
    pmfShannonEntropyBase2 p = shannonEntropyBase2 (fun x ↦ (p x).toReal) := by
  unfold pmfShannonEntropyBase2
  rfl

/-- Base-2 Shannon entropy of a `PMF α` equals its natural-logarithm Shannon entropy
`pmfShannonEntropyReal p` divided by $\log 2$. -/
theorem pmfShannonEntropyBase2_eq_div_log_two (p : PMF α) :
    pmfShannonEntropyBase2 p = pmfShannonEntropyReal p / Real.log 2 := by
  rw [pmfShannonEntropyBase2_def, shannonEntropyBase2_def, pmfShannonEntropyReal_def,
    ← Finset.sum_neg_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Real.logb, Real.negMulLog]
  ring

/-- Base-2 Shannon entropy `pmfShannonEntropyBase2 p` coincides with `pmfEntropyBase 2 p`. -/
theorem pmfShannonEntropyBase2_eq_pmfEntropyBase (p : PMF α) :
    pmfShannonEntropyBase2 p = pmfEntropyBase 2 p := by
  rw [pmfShannonEntropyBase2_eq_div_log_two, pmfShannonEntropyReal_def, pmfEntropyBase_def]
  norm_num

/-- Base-2 Shannon entropy of a `PMF α` on a finite alphabet is non-negative. -/
theorem pmfShannonEntropyBase2_nonneg (p : PMF α) : 0 ≤ pmfShannonEntropyBase2 p := by
  rw [pmfShannonEntropyBase2_eq_div_log_two]
  exact div_nonneg (pmfShannonEntropyReal_nonneg p) (Real.log_pos (by norm_num)).le

/-- Base-2 expected codeword length (cross-entropy)
$L(X) = -\sum_{x \in \alpha} p(x) \log_2 q(x)$ under true probability distribution $p$ and
predicted probability distribution $q$ (Section 2, Equation ). -/
def expectedCodeLengthBase2 (p q : α → ℝ) : ℝ :=
  -∑ x : α, p x * Real.logb 2 (q x)

/-- Definitional unfolding of `expectedCodeLengthBase2`. -/
lemma expectedCodeLengthBase2_def (p q : α → ℝ) :
    expectedCodeLengthBase2 p q = -∑ x : α, p x * Real.logb 2 (q x) := by
  unfold expectedCodeLengthBase2
  rfl

/-- When the predicted distribution $q$ equals the true distribution $p$, the expected codeword
length coincides with the base-2 Shannon entropy $H(X)$. -/
@[simp, grind =]
theorem expectedCodeLengthBase2_self (p : α → ℝ) :
    expectedCodeLengthBase2 p p = shannonEntropyBase2 p := by
  unfold expectedCodeLengthBase2 shannonEntropyBase2
  rfl

/-- Base-2 Kullback–Leibler divergence $KL(P \Vert Q) = \sum_{x \in \alpha} p(x) \log_2(p(x)/q(x))$
on a finite alphabet $\alpha$ (Section 2, Equation ). -/
def klDivBase2 (p q : α → ℝ) : ℝ :=
  ∑ x : α, p x * Real.logb 2 (p x / q x)

/-- Definitional unfolding of `klDivBase2`. -/
lemma klDivBase2_def (p q : α → ℝ) :
    klDivBase2 p q = ∑ x : α, p x * Real.logb 2 (p x / q x) := by
  unfold klDivBase2
  rfl

/-- Base-2 KL divergence `klDivBase2 p q` equals the natural-logarithm discrete KL divergence
`discreteKLDiv p q` divided by $\log 2$. -/
theorem klDivBase2_eq_discreteKLDiv_div_log_two (p q : α → ℝ) :
    klDivBase2 p q = discreteKLDiv p q / Real.log 2 := by
  rw [klDivBase2_def, discreteKLDiv_eq_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Real.logb, mul_div_assoc]

/-- Base-2 KL divergence of any distribution with itself is zero. -/
@[simp, grind =]
theorem klDivBase2_self (p : α → ℝ) : klDivBase2 p p = 0 := by
  rw [klDivBase2_eq_discreteKLDiv_div_log_two, discreteKLDiv_self, zero_div]

/-- **Equation (1)**: whenever $\mathrm{supp}(p) \subseteq
\mathrm{supp}(q)$, the base-2 expected codeword length decomposes into the sum of base-2 Shannon
entropy and base-2 KL divergence:
$$L(X) = -\sum_{x \in X} p(x) \log_2 q(x) = H(X) + KL(P \Vert Q).$$ -/
theorem expectedCodeLengthBase2_eq_shannonEntropyBase2_add_klDivBase2 {p q : α → ℝ}
    (hsupp : ∀ x, p x ≠ 0 → q x ≠ 0) :
    expectedCodeLengthBase2 p q = shannonEntropyBase2 p + klDivBase2 p q := by
  rw [expectedCodeLengthBase2_def, shannonEntropyBase2_def, klDivBase2_def,
    ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hpx : p x = 0
  · simp [hpx]
  · have hqx : q x ≠ 0 := hsupp x hpx
    rw [Real.logb, Real.logb, Real.logb, Real.log_div hpx hqx]
    ring

/-- Specialization of Equation (1) to strictly positive predicted
probabilities $q(x) > 0$. -/
theorem expectedCodeLengthBase2_eq_add_of_pos {p q : α → ℝ} (hq : ∀ x, 0 < q x) :
    expectedCodeLengthBase2 p q = shannonEntropyBase2 p + klDivBase2 p q :=
  expectedCodeLengthBase2_eq_shannonEntropyBase2_add_klDivBase2 fun x _ ↦ (hq x).ne'

/-- **Gibbs' inequality in base 2**: for probability distributions $p, q$ on a finite alphabet
$\alpha$ with $\mathrm{supp}(p) \subseteq \mathrm{supp}(q)$, $0 \le KL(P \Vert Q)$. -/
theorem klDivBase2_nonneg {p q : α → ℝ}
    (hp₀ : ∀ x, 0 ≤ p x) (hq₀ : ∀ x, 0 ≤ q x)
    (hp₁ : ∑ x, p x = 1) (hq₁ : ∑ x, q x = 1) (hsupp : ∀ x, q x = 0 → p x = 0) :
    0 ≤ klDivBase2 p q := by
  rw [klDivBase2_eq_discreteKLDiv_div_log_two]
  exact div_nonneg (discreteKLDiv_nonneg hp₀ hq₀ hp₁ hq₁ hsupp)
    (Real.log_pos (by norm_num)).le

/-- **Shannon entropy lower bound on expected codeword length** (Section 2, lines 240–243): for
probability distributions $p, q$ on a finite alphabet $\alpha$ with
$\mathrm{supp}(p) \subseteq \mathrm{supp}(q)$, $H(X) \le L(X)$. -/
theorem shannonEntropyBase2_le_expectedCodeLengthBase2 {p q : α → ℝ}
    (hp₀ : ∀ x, 0 ≤ p x) (hq₀ : ∀ x, 0 ≤ q x)
    (hp₁ : ∑ x, p x = 1) (hq₁ : ∑ x, q x = 1) (hsupp : ∀ x, q x = 0 → p x = 0) :
    shannonEntropyBase2 p ≤ expectedCodeLengthBase2 p q := by
  rw [expectedCodeLengthBase2_eq_shannonEntropyBase2_add_klDivBase2 (fun x hpx hqx ↦
    hpx (hsupp x hqx))]
  linarith [klDivBase2_nonneg hp₀ hq₀ hp₁ hq₁ hsupp]

/-- **Equality in Gibbs' inequality** (Section 2, lines 240–243): for probability distributions
$p, q$ on a finite alphabet $\alpha$ with $\mathrm{supp}(p) \subseteq \mathrm{supp}(q)$,
$L(X) = H(X)$ if and only if $p = q$. -/
theorem expectedCodeLengthBase2_eq_shannonEntropyBase2_iff {p q : α → ℝ}
    (hp₀ : ∀ x, 0 ≤ p x) (hq₀ : ∀ x, 0 ≤ q x)
    (hp₁ : ∑ x, p x = 1) (hq₁ : ∑ x, q x = 1) (hsupp : ∀ x, q x = 0 → p x = 0) :
    expectedCodeLengthBase2 p q = shannonEntropyBase2 p ↔ p = q := by
  let P : PMF α := PMF.ofFintype (fun x ↦ ENNReal.ofReal (p x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hp₀ x, hp₁, ENNReal.ofReal_one])
  let Q : PMF α := PMF.ofFintype (fun x ↦ ENNReal.ofReal (q x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hq₀ x, hq₁, ENNReal.ofReal_one])
  have hP_real : ∀ x, (P x).toReal = p x := fun x ↦ by
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hp₀ x)]
  have hQ_real : ∀ x, (Q x).toReal = q x := fun x ↦ by
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hq₀ x)]
  have hsub : P.support ⊆ Q.support := fun x hx ↦ by
    rw [PMF.mem_support_iff] at hx ⊢
    intro hQx
    apply hx
    have hqx0 : q x = 0 := by
      have := congrArg ENNReal.toReal hQx
      simpa [Q, ENNReal.toReal_ofReal (hq₀ x)] using this
    simp [P, hsupp x hqx0]
  have hp_fin : pmfShannonEntropy P ≠ ⊤ :=
    pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal P ▸ ENNReal.ofReal_ne_top
  have hiff := pmfCrossEntropy_eq_pmfShannonEntropy_iff (p := P) (q := Q) hp_fin
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcross : pmfCrossEntropy P Q =
      ENNReal.ofReal (Real.log 2 * expectedCodeLengthBase2 p q) := by
    rw [pmfCrossEntropy_fintype hsub]
    congr 1
    rw [expectedCodeLengthBase2_def, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hP_real, hQ_real, Real.logb]
    field_simp [hlog2_pos.ne']
  have hent_eq : pmfShannonEntropyReal P = Real.log 2 * shannonEntropyBase2 p := by
    rw [pmfShannonEntropyReal_def, shannonEntropyBase2_def, mul_neg, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hP_real, Real.negMulLog, Real.logb]
    field_simp [hlog2_pos.ne']
  have hent : pmfShannonEntropy P =
      ENNReal.ofReal (Real.log 2 * shannonEntropyBase2 p) := by
    rw [pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal, hent_eq]
  have h_ent_nn : 0 ≤ Real.log 2 * shannonEntropyBase2 p :=
    hent_eq ▸ pmfShannonEntropyReal_nonneg P
  have h_cross_nn : 0 ≤ Real.log 2 * expectedCodeLengthBase2 p q := by
    have := shannonEntropyBase2_le_expectedCodeLengthBase2 hp₀ hq₀ hp₁ hq₁ hsupp
    nlinarith
  rw [hcross, hent, ENNReal.ofReal_eq_ofReal_iff h_cross_nn h_ent_nn,
    mul_left_cancel_iff_of_pos hlog2_pos] at hiff
  refine hiff.trans ⟨fun hPQ ↦ funext fun x ↦ ?_, fun hpq ↦ ?_⟩
  · have := congrArg (fun f : PMF α ↦ (f x).toReal) hPQ
    simpa [hP_real, hQ_real] using this
  · subst hpq
    rfl

/-- Base-2 KL divergence $KL(P \Vert Q) = 0$ if and only if $p = q$ whenever
$\mathrm{supp}(p) \subseteq \mathrm{supp}(q)$. -/
theorem klDivBase2_eq_zero_iff {p q : α → ℝ}
    (hp₀ : ∀ x, 0 ≤ p x) (hq₀ : ∀ x, 0 ≤ q x)
    (hp₁ : ∑ x, p x = 1) (hq₁ : ∑ x, q x = 1) (hsupp : ∀ x, q x = 0 → p x = 0) :
    klDivBase2 p q = 0 ↔ p = q := by
  have hde := expectedCodeLengthBase2_eq_shannonEntropyBase2_add_klDivBase2
    fun x hpx hqx ↦ hpx (hsupp x hqx)
  rw [← expectedCodeLengthBase2_eq_shannonEntropyBase2_iff hp₀ hq₀ hp₁ hq₁ hsupp, hde]
  exact add_eq_left.symm

end ExpectedCodeLength

end Papers.arxiv_2206_05279

end
