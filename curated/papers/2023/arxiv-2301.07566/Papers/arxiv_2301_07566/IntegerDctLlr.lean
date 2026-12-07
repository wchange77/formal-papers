module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigorii Trofimiuk, Evgeny Belyaev, Peter
   Trifonov, "Distributed Video Coding Based on Polar Codes", arXiv:2301.07566 (v1),
   https://arxiv.org/abs/2301.07566v1, DOI: https://doi.org/10.1109/LCOMM.2023.3237285. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2301_07566.DvcFramework

/-!
# Log-Likelihood Ratios for Integer DCT

This module formalizes the soft-input log-likelihood ratio (LLR) derivations for integer discrete
cosine transform (DCT) bands in distributed video coding (DVC) under the canonical Laplace
correlation noise model `TauCeti.Probability.laplacePDFReal s α⁻¹` and
`TauCeti.Probability.laplaceMeasure s α⁻¹`, together with the max-log simplification to sub-bin
minimum $L^1$ distances. All results use standard Lean axioms and canonical `Mathlib`, `TauCeti`,
and `PaperLib` carriers.

## Main declarations

* `Papers.arxiv_2301_07566.prefixCell` and `Papers.arxiv_2301_07566.extendPrefix`: prefix
  quantization cell $\mathcal{B}(b_0^{l-1}, \mathcal{U})$ and single-bit prefix extension
  $b_0^{l-1} . c$ over `ZMod 2`.
* `Papers.arxiv_2301_07566.prefixCell_eq_union_extendPrefix` and
  `Papers.arxiv_2301_07566.disjoint_prefixCell_extendPrefix`: partition of a prefix cell at
  level $l$ into disjoint $0$-extended and $1$-extended sub-bins at level $l + 1$.
* `Papers.arxiv_2301_07566.continuousPrefixProb`,
  `Papers.arxiv_2301_07566.continuousPrefixProb_eq_laplaceMeasure_real`, and
  `Papers.arxiv_2301_07566.basicLlr`: integrated Laplace sub-bin probabilities
  $\mathbf{P}(b_0^l \mid s_i)$, equivalence with `(laplaceMeasure s α⁻¹).real`, and basic
  soft-input LLRs $\mathbf{L}(\widehat{b}_0^{l-1} \mid s_i)$.
* `Papers.arxiv_2301_07566.discretePrefixCell`, `Papers.arxiv_2301_07566.discreteNormConst`,
  `Papers.arxiv_2301_07566.discreteSumProb`, `Papers.arxiv_2301_07566.discreteMaxProbOn`, and
  `Papers.arxiv_2301_07566.discreteMaxProb`: finite integer DCT alphabet prefix cells
  $\mathcal{B}(b_0^{l-1}, \mathcal{I})$, normalization constant $\Delta$, normalized discrete sum
  probabilities $P(b_0^l \mid s_i)$, and max-approximated probabilities
  $\widetilde{P}(b_0^l \mid s_i)$.
* `Papers.arxiv_2301_07566.setMinDist`, `Papers.arxiv_2301_07566.subbinMinDist`,
  `Papers.arxiv_2301_07566.subbinDistDiff`, and `Papers.arxiv_2301_07566.proposedLlr`:
  sub-bin minimum distances $R^{(j)}(b_0^{l-1} \mid s_i)$, distance difference
  $R(b_0^{l-1} \mid s_i) = R^{(1)}(b_0^{l-1} \mid s_i) - R^{(0)}(b_0^{l-1} \mid s_i)$, and
  proposed max-log LLR $L(b_0^{l-1} \mid s_i)$.
* `Papers.arxiv_2301_07566.proposedLlr_eq_log_max_div_max`,
  `Papers.arxiv_2301_07566.proposedLlr_eq_mul_sub_subbinMinDist`, and
  `Papers.arxiv_2301_07566.proposedLlr_eq_mul_subbinDistDiff`: exact reduction of the proposed
  LLR to $\alpha (R^{(1)}(b_0^{l-1} \mid s_i) - R^{(0)}(b_0^{l-1} \mid s_i)) =
  \alpha R(b_0^{l-1} \mid s_i)$.

## Source correspondence

* Section III-A (`polardvc.tex:3-22`,
  Eq. (1)--(2)): `prefixCell`, `extendPrefix`, `continuousPrefixProb`,
  `continuousPrefixProb_eq_laplaceMeasure_real`, `basicLlr`.
* Section III-B (`\label{ssProposedLLRs}`, `polardvc.tex:23-52`, Eq. (3)--(5)):
  `discretePrefixCell`, `discreteNormConst`, `discreteSumProb`, `discreteMaxProbOn`,
  `discreteMaxProb`, `setMinDist`, `subbinMinDist`, `subbinDistDiff`, `proposedLlr`,
  `proposedLlr_eq_log_max_div_max`, `proposedLlr_eq_mul_sub_subbinMinDist`,
  `proposedLlr_eq_mul_subbinDistDiff`.
-/

public section

namespace Papers.arxiv_2301_07566

/-! ### Section III-A: Prefix Quantization Cells and Basic Continuous Laplace LLRs -/

/-- The prefix quantization cell $\mathcal{B}(b_0^{l-1}, \mathcal{U})$ consisting of all elements
$x \in \mathcal{U}$ whose $\mu$-bit quantizer label $\bar{b} = Q(x)$ agrees with $b_0^{l-1}$ on the
first $l$ bit positions. -/
def prefixCell {α : Type*} {μ : ℕ} (Q : α → Fin μ → ZMod 2) {l : ℕ} (hl : l ≤ μ)
    (b : Fin l → ZMod 2) (U : Set α) : Set α :=
  {x ∈ U | ∀ k : Fin l, Q x ⟨k.val, by omega⟩ = b k}

/-- Definitional expansion of `prefixCell`. -/
theorem prefixCell_def {α : Type*} {μ : ℕ} (Q : α → Fin μ → ZMod 2) {l : ℕ} (hl : l ≤ μ)
    (b : Fin l → ZMod 2) (U : Set α) :
    prefixCell Q hl b U = {x ∈ U | ∀ k : Fin l, Q x ⟨k.val, by omega⟩ = b k} := by rfl

/-- Membership in `prefixCell` holds iff $x \in U$ and $Q(x)$ matches $b$ on the first $l$ bits. -/
@[simp, grind =]
theorem mem_prefixCell_iff {α : Type*} {μ : ℕ} (Q : α → Fin μ → ZMod 2) {l : ℕ} (hl : l ≤ μ)
    (b : Fin l → ZMod 2) (U : Set α) (x : α) :
    x ∈ prefixCell Q hl b U ↔ x ∈ U ∧ ∀ k : Fin l, Q x ⟨k.val, by omega⟩ = b k := by rfl

/-- Every prefix quantization cell is a subset of the ambient domain $U$. -/
theorem prefixCell_subset {α : Type*} {μ : ℕ} (Q : α → Fin μ → ZMod 2) {l : ℕ} (hl : l ≤ μ)
    (b : Fin l → ZMod 2) (U : Set α) : prefixCell Q hl b U ⊆ U := fun _ hx ↦ hx.1

/-- At prefix length $l = 0$, the prefix quantization cell is the entire ambient domain $U$. -/
@[simp, grind =]
theorem prefixCell_zero {α : Type*} {μ : ℕ} (Q : α → Fin μ → ZMod 2) (h0 : 0 ≤ μ)
    (b : Fin 0 → ZMod 2) (U : Set α) : prefixCell Q h0 b U = U := by ext x; simp

/-- Single-bit extension $b_0^{l-1} . \mathrm{bit}$ of an $l$-bit prefix at index $l$. -/
def extendPrefix {l : ℕ} (b : Fin l → ZMod 2) (bit : ZMod 2) : Fin (l + 1) → ZMod 2 :=
  Fin.snoc b bit

/-- Definitional expansion of `extendPrefix`. -/
theorem extendPrefix_def {l : ℕ} (b : Fin l → ZMod 2) (bit : ZMod 2) :
    extendPrefix b bit = Fin.snoc b bit := by rfl

/-- Evaluating `extendPrefix` at a cast-successor index recovers the original prefix bit. -/
@[simp, grind =]
theorem extendPrefix_castSucc {l : ℕ} (b : Fin l → ZMod 2) (bit : ZMod 2) (k : Fin l) :
    extendPrefix b bit k.castSucc = b k := by simp [extendPrefix]

/-- Evaluating `extendPrefix` at `Fin.last l` yields the appended bit. -/
@[simp, grind =]
theorem extendPrefix_last {l : ℕ} (b : Fin l → ZMod 2) (bit : ZMod 2) :
    extendPrefix b bit (Fin.last l) = bit := by simp [extendPrefix]

/-- Membership in the prefix cell of an extended prefix $b_0^{l-1} . \mathrm{bit}$ is equivalent to
membership in $\mathcal{B}(b_0^{l-1}, \mathcal{U})$ together with $Q(x)_l = \mathrm{bit}$. -/
theorem mem_prefixCell_extendPrefix_iff {α : Type*} {μ : ℕ} (Q : α → Fin μ → ZMod 2) {l : ℕ}
    (hl : l + 1 ≤ μ) (b : Fin l → ZMod 2) (bit : ZMod 2) (U : Set α) (x : α) :
    x ∈ prefixCell Q hl (extendPrefix b bit) U ↔
      x ∈ prefixCell Q (by omega : l ≤ μ) b U ∧ Q x ⟨l, by omega⟩ = bit := by
  rw [mem_prefixCell_iff, mem_prefixCell_iff, Fin.forall_fin_succ']
  simp [and_assoc]

/-- The $0$-extended and $1$-extended sub-bins of a prefix quantization cell are disjoint. -/
theorem disjoint_prefixCell_extendPrefix {α : Type*} {μ : ℕ} (Q : α → Fin μ → ZMod 2) {l : ℕ}
    (hl : l + 1 ≤ μ) (b : Fin l → ZMod 2) (U : Set α) :
    Disjoint (prefixCell Q hl (extendPrefix b 0) U) (prefixCell Q hl (extendPrefix b 1) U) := by
  rw [Set.disjoint_iff]
  intro x ⟨hx0, hx1⟩
  rw [mem_prefixCell_extendPrefix_iff] at hx0 hx1
  exact absurd (hx0.2.symm.trans hx1.2) (by decide)

/-- Every prefix quantization cell at level $l$ partitions into its $0$-extended and $1$-extended
sub-bins at level $l + 1$. -/
theorem prefixCell_eq_union_extendPrefix {α : Type*} {μ : ℕ} (Q : α → Fin μ → ZMod 2) {l : ℕ}
    (hl : l + 1 ≤ μ) (b : Fin l → ZMod 2) (U : Set α) :
    prefixCell Q (by omega : l ≤ μ) b U =
      prefixCell Q hl (extendPrefix b 0) U ∪ prefixCell Q hl (extendPrefix b 1) U := by
  ext x
  rw [Set.mem_union, mem_prefixCell_extendPrefix_iff, mem_prefixCell_extendPrefix_iff]
  constructor
  · intro hx
    have hbit : Q x ⟨l, by omega⟩ = 0 ∨ Q x ⟨l, by omega⟩ = 1 := by
      generalize Q x ⟨l, by omega⟩ = bit
      fin_cases bit
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hbit with h0 | h1
    · exact Or.inl ⟨hx, h0⟩
    · exact Or.inr ⟨hx, h1⟩
  · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx

/-- The continuous sub-bin probability
$\mathbf{P}(b_0^l \mid s_i) = \int_{\mathcal{B}(b_0^{l-1}, \mathcal{U})}
\mathrm{laplacePDFReal}(s_i, \alpha^{-1}, x) \, dx$. -/
noncomputable def continuousPrefixProb {μ : ℕ} (Q : ℝ → Fin μ → ZMod 2) {l : ℕ} (hl : l ≤ μ)
    (b : Fin l → ZMod 2) (U : Set ℝ) (α s : ℝ) : ℝ :=
  ∫ x in prefixCell Q hl b U, TauCeti.Probability.laplacePDFReal s α⁻¹ x

/-- Definitional expansion of `continuousPrefixProb`. -/
theorem continuousPrefixProb_def {μ : ℕ} (Q : ℝ → Fin μ → ZMod 2) {l : ℕ} (hl : l ≤ μ)
    (b : Fin l → ZMod 2) (U : Set ℝ) (α s : ℝ) :
    continuousPrefixProb Q hl b U α s =
      ∫ x in prefixCell Q hl b U, TauCeti.Probability.laplacePDFReal s α⁻¹ x := by rfl

/-- At prefix length $l = 0$, `continuousPrefixProb` integrates over the full domain $U$. -/
@[simp, grind =]
theorem continuousPrefixProb_zero {μ : ℕ} (Q : ℝ → Fin μ → ZMod 2) (h0 : 0 ≤ μ)
    (b : Fin 0 → ZMod 2) (U : Set ℝ) (α s : ℝ) :
    continuousPrefixProb Q h0 b U α s =
      ∫ x in U, TauCeti.Probability.laplacePDFReal s α⁻¹ x := by
  simp [continuousPrefixProb]

/-- The continuous prefix probability is nonnegative for every rate parameter $\alpha$. -/
theorem continuousPrefixProb_nonneg {μ : ℕ} (Q : ℝ → Fin μ → ZMod 2) {l : ℕ} (hl : l ≤ μ)
    (b : Fin l → ZMod 2) (U : Set ℝ) (α s : ℝ) :
    0 ≤ continuousPrefixProb Q hl b U α s :=
  MeasureTheory.integral_nonneg (fun x ↦ TauCeti.Probability.laplacePDFReal_nonneg s α⁻¹ x)

/-- On any measurable prefix quantization cell, `continuousPrefixProb` equals the real measure of
the cell under `TauCeti.Probability.laplaceMeasure s α⁻¹`. -/
theorem continuousPrefixProb_eq_laplaceMeasure_real {μ : ℕ} (Q : ℝ → Fin μ → ZMod 2) {l : ℕ}
    (hl : l ≤ μ) (b : Fin l → ZMod 2) (U : Set ℝ) (α s : ℝ)
    (hMeas : MeasurableSet (prefixCell Q hl b U)) :
    continuousPrefixProb Q hl b U α s =
      (TauCeti.Probability.laplaceMeasure s α⁻¹).real (prefixCell Q hl b U) := by
  rw [continuousPrefixProb_def, ← MeasureTheory.integral_indicator hMeas]
  have hfn :
      (prefixCell Q hl b U).indicator (TauCeti.Probability.laplacePDFReal s α⁻¹) =
        fun x ↦ TauCeti.Probability.laplacePDFReal s α⁻¹ x •
          (prefixCell Q hl b U).indicator (1 : ℝ → ℝ) x := by
    ext x
    by_cases hx : x ∈ prefixCell Q hl b U <;> simp [hx]
  rw [hfn, ← TauCeti.Probability.integral_laplaceMeasure_eq s α⁻¹
    ((prefixCell Q hl b U).indicator (1 : ℝ → ℝ)),
    MeasureTheory.integral_indicator_one hMeas]

/-- The continuous prefix probability at level $l$ decomposes as the sum of the $0$-extended and
$1$-extended sub-bin probabilities at level $l + 1$ whenever the $1$-extended sub-bin is
measurable. -/
theorem continuousPrefixProb_split {μ : ℕ} (Q : ℝ → Fin μ → ZMod 2) {l : ℕ} (hl : l + 1 ≤ μ)
    (b : Fin l → ZMod 2) (U : Set ℝ) (α s : ℝ)
    (hMeas₁ : MeasurableSet (prefixCell Q hl (extendPrefix b 1) U)) :
    continuousPrefixProb Q (by omega : l ≤ μ) b U α s =
      continuousPrefixProb Q hl (extendPrefix b 0) U α s +
        continuousPrefixProb Q hl (extendPrefix b 1) U α s := by
  rw [continuousPrefixProb_def, continuousPrefixProb_def, continuousPrefixProb_def,
    prefixCell_eq_union_extendPrefix Q hl b U]
  exact MeasureTheory.setIntegral_union (disjoint_prefixCell_extendPrefix Q hl b U) hMeas₁
    (TauCeti.Probability.integrable_laplacePDFReal s).integrableOn
    (TauCeti.Probability.integrable_laplacePDFReal s).integrableOn

/-- The basic soft-input log-likelihood ratio
$\mathbf{L}(\widehat{b}_0^{l-1} \mid s_i) =
\log \frac{\mathbf{P}(\widehat{b}_0^{l-1} . 0 \mid s_i)}
{\mathbf{P}(\widehat{b}_0^{l-1} . 1 \mid s_i)}$
for floating-point DCT coefficients. -/
noncomputable def basicLlr {μ : ℕ} (Q : ℝ → Fin μ → ZMod 2) {l : ℕ} (hl : l + 1 ≤ μ)
    (b : Fin l → ZMod 2) (U : Set ℝ) (α s : ℝ) : ℝ :=
  Real.log (continuousPrefixProb Q hl (extendPrefix b 0) U α s /
    continuousPrefixProb Q hl (extendPrefix b 1) U α s)

/-- Definitional expansion of `basicLlr`. -/
@[simp, grind =]
theorem basicLlr_def {μ : ℕ} (Q : ℝ → Fin μ → ZMod 2) {l : ℕ} (hl : l + 1 ≤ μ)
    (b : Fin l → ZMod 2) (U : Set ℝ) (α s : ℝ) :
    basicLlr Q hl b U α s =
      Real.log (continuousPrefixProb Q hl (extendPrefix b 0) U α s /
        continuousPrefixProb Q hl (extendPrefix b 1) U α s) := by rfl

/-- When both continuous sub-bin probabilities are nonzero, `basicLlr` equals the difference of
their logarithms. -/
theorem basicLlr_eq_log_sub_log {μ : ℕ} (Q : ℝ → Fin μ → ZMod 2) {l : ℕ} (hl : l + 1 ≤ μ)
    (b : Fin l → ZMod 2) (U : Set ℝ) (α s : ℝ)
    (h0 : continuousPrefixProb Q hl (extendPrefix b 0) U α s ≠ 0)
    (h1 : continuousPrefixProb Q hl (extendPrefix b 1) U α s ≠ 0) :
    basicLlr Q hl b U α s =
      Real.log (continuousPrefixProb Q hl (extendPrefix b 0) U α s) -
        Real.log (continuousPrefixProb Q hl (extendPrefix b 1) U α s) :=
  Real.log_div h0 h1

/-! ### Section III-B: Proposed Discrete Probabilities, Max-Log Approximation, and LLR Reduction -/

/-- The finite integer prefix quantization cell $\mathcal{B}(b_0^{l-1}, \mathcal{I})$ inside a
finite integer DCT alphabet $\mathcal{I} \subset \mathbb{Z}$. -/
def discretePrefixCell {μ : ℕ} (Q : ℤ → Fin μ → ZMod 2) {l : ℕ} (hl : l ≤ μ)
    (b : Fin l → ZMod 2) (I : Finset ℤ) : Finset ℤ :=
  I.filter (fun x ↦ ∀ k : Fin l, Q x ⟨k.val, by omega⟩ = b k)

/-- Definitional expansion of `discretePrefixCell`. -/
theorem discretePrefixCell_def {μ : ℕ} (Q : ℤ → Fin μ → ZMod 2) {l : ℕ} (hl : l ≤ μ)
    (b : Fin l → ZMod 2) (I : Finset ℤ) :
    discretePrefixCell Q hl b I =
      I.filter (fun x ↦ ∀ k : Fin l, Q x ⟨k.val, by omega⟩ = b k) := by rfl

/-- Membership in `discretePrefixCell` holds iff $x \in I$ and $Q(x)$ matches $b$ on $l$ bits. -/
@[simp, grind =]
theorem mem_discretePrefixCell_iff {μ : ℕ} (Q : ℤ → Fin μ → ZMod 2) {l : ℕ} (hl : l ≤ μ)
    (b : Fin l → ZMod 2) (I : Finset ℤ) (x : ℤ) :
    x ∈ discretePrefixCell Q hl b I ↔
      x ∈ I ∧ ∀ k : Fin l, Q x ⟨k.val, by omega⟩ = b k :=
  Finset.mem_filter

/-- Coercing `discretePrefixCell` to a set yields `prefixCell` on `(I : Set ℤ)`. -/
@[simp, grind =]
theorem coe_discretePrefixCell {μ : ℕ} (Q : ℤ → Fin μ → ZMod 2) {l : ℕ} (hl : l ≤ μ)
    (b : Fin l → ZMod 2) (I : Finset ℤ) :
    (discretePrefixCell Q hl b I : Set ℤ) = prefixCell Q hl b (I : Set ℤ) := by ext x; simp

/-- Every finite prefix cell is a subset of the alphabet $I$. -/
theorem discretePrefixCell_subset {μ : ℕ} (Q : ℤ → Fin μ → ZMod 2) {l : ℕ} (hl : l ≤ μ)
    (b : Fin l → ZMod 2) (I : Finset ℤ) : discretePrefixCell Q hl b I ⊆ I :=
  Finset.filter_subset _ I

/-- If a discrete prefix cell is nonempty, the ambient alphabet $I$ is nonempty. -/
theorem nonempty_of_discretePrefixCell_nonempty {μ : ℕ} {Q : ℤ → Fin μ → ZMod 2} {l : ℕ}
    {hl : l ≤ μ} {b : Fin l → ZMod 2} {I : Finset ℤ}
    (hB : (discretePrefixCell Q hl b I).Nonempty) : I.Nonempty :=
  hB.mono (discretePrefixCell_subset Q hl b I)

/-- At prefix length $l = 0$, the discrete prefix cell is the full integer alphabet $I$. -/
@[simp, grind =]
theorem discretePrefixCell_zero {μ : ℕ} (Q : ℤ → Fin μ → ZMod 2) (h0 : 0 ≤ μ)
    (b : Fin 0 → ZMod 2) (I : Finset ℤ) : discretePrefixCell Q h0 b I = I := by ext x; simp

/-- Membership in the discrete prefix cell of an extended prefix $b_0^{l-1} . \mathrm{bit}$ holds
iff the element lies in the parent cell and its $l$-th bit equals $\mathrm{bit}$. -/
theorem mem_discretePrefixCell_extendPrefix_iff {μ : ℕ} (Q : ℤ → Fin μ → ZMod 2) {l : ℕ}
    (hl : l + 1 ≤ μ) (b : Fin l → ZMod 2) (bit : ZMod 2) (I : Finset ℤ) (x : ℤ) :
    x ∈ discretePrefixCell Q hl (extendPrefix b bit) I ↔
      x ∈ discretePrefixCell Q (by omega : l ≤ μ) b I ∧ Q x ⟨l, by omega⟩ = bit := by
  rw [← Finset.mem_coe, ← Finset.mem_coe, coe_discretePrefixCell, coe_discretePrefixCell,
    mem_prefixCell_extendPrefix_iff]

/-- The $0$-extended and $1$-extended finite sub-bins of a discrete prefix cell are disjoint. -/
theorem disjoint_discretePrefixCell_extendPrefix {μ : ℕ} (Q : ℤ → Fin μ → ZMod 2) {l : ℕ}
    (hl : l + 1 ≤ μ) (b : Fin l → ZMod 2) (I : Finset ℤ) :
    Disjoint (discretePrefixCell Q hl (extendPrefix b 0) I)
      (discretePrefixCell Q hl (extendPrefix b 1) I) := by
  rw [← Finset.disjoint_coe, coe_discretePrefixCell, coe_discretePrefixCell]
  exact disjoint_prefixCell_extendPrefix Q hl b (I : Set ℤ)

/-- Every discrete prefix cell at level $l$ is the disjoint union of its $0$-extended and
$1$-extended sub-bins at level $l + 1$. -/
theorem discretePrefixCell_eq_union_extendPrefix {μ : ℕ} (Q : ℤ → Fin μ → ZMod 2) {l : ℕ}
    (hl : l + 1 ≤ μ) (b : Fin l → ZMod 2) (I : Finset ℤ) :
    discretePrefixCell Q (by omega : l ≤ μ) b I =
      discretePrefixCell Q hl (extendPrefix b 0) I ∪
        discretePrefixCell Q hl (extendPrefix b 1) I := by
  rw [← Finset.coe_inj, Finset.coe_union, coe_discretePrefixCell, coe_discretePrefixCell,
    coe_discretePrefixCell]
  exact prefixCell_eq_union_extendPrefix Q hl b (I : Set ℤ)

/-- The discrete Laplace normalization coefficient
$\Delta = \sum_{x \in \mathcal{I}} \mathrm{laplacePDFReal}(s_i, \alpha^{-1}, x)$ over a finite
integer DCT alphabet $\mathcal{I}$. -/
noncomputable def discreteNormConst (I : Finset ℤ) (α s : ℝ) : ℝ :=
  ∑ x ∈ I, TauCeti.Probability.laplacePDFReal s α⁻¹ (x : ℝ)

/-- Definitional expansion of `discreteNormConst`. -/
theorem discreteNormConst_def (I : Finset ℤ) (α s : ℝ) :
    discreteNormConst I α s =
      ∑ x ∈ I, TauCeti.Probability.laplacePDFReal s α⁻¹ (x : ℝ) := by rfl

/-- Over the empty alphabet, the discrete normalization constant is zero. -/
@[simp, grind =]
theorem discreteNormConst_empty (α s : ℝ) : discreteNormConst ∅ α s = 0 := by
  simp [discreteNormConst]

/-- Over a singleton alphabet $\{x\}$, the discrete normalization constant equals the Laplace
density evaluated at $x$. -/
@[simp, grind =]
theorem discreteNormConst_singleton (x : ℤ) (α s : ℝ) :
    discreteNormConst {x} α s = TauCeti.Probability.laplacePDFReal s α⁻¹ (x : ℝ) := by
  simp [discreteNormConst]

/-- The discrete normalization constant $\Delta$ is nonnegative for every rate $\alpha$. -/
theorem discreteNormConst_nonneg (I : Finset ℤ) (α s : ℝ) : 0 ≤ discreteNormConst I α s :=
  Finset.sum_nonneg (fun x _ ↦ TauCeti.Probability.laplacePDFReal_nonneg s α⁻¹ (x : ℝ))

/-- For $\alpha > 0$ and a nonempty integer alphabet $I$, $\Delta > 0$. -/
theorem discreteNormConst_pos {I : Finset ℤ} (hI : I.Nonempty) {α : ℝ} (hα : 0 < α) (s : ℝ) :
    0 < discreteNormConst I α s :=
  Finset.sum_pos (fun x _ ↦ laplacePDFReal_inv_pos hα s (x : ℝ)) hI

/-- For $\alpha > 0$ and a nonempty integer alphabet $I$, $\Delta \ne 0$. -/
theorem discreteNormConst_ne_zero {I : Finset ℤ} (hI : I.Nonempty) {α : ℝ} (hα : 0 < α) (s : ℝ) :
    discreteNormConst I α s ≠ 0 :=
  (discreteNormConst_pos hI hα s).ne'

/-- The normalized discrete sub-bin probability
$P(b_0^l \mid s_i) = \Delta^{-1} \sum_{x \in \mathcal{B}(b_0^{l-1}, \mathcal{I})} P(x \mid s_i)$
over an integer DCT alphabet $\mathcal{I}$. -/
noncomputable def discreteSumProb {μ : ℕ} (Q : ℤ → Fin μ → ZMod 2) {l : ℕ} (hl : l ≤ μ)
    (b : Fin l → ZMod 2) (I : Finset ℤ) (α s : ℝ) : ℝ :=
  (discreteNormConst I α s)⁻¹ *
    ∑ x ∈ discretePrefixCell Q hl b I, TauCeti.Probability.laplacePDFReal s α⁻¹ (x : ℝ)

/-- Definitional expansion of `discreteSumProb`. -/
theorem discreteSumProb_def {μ : ℕ} (Q : ℤ → Fin μ → ZMod 2) {l : ℕ} (hl : l ≤ μ)
    (b : Fin l → ZMod 2) (I : Finset ℤ) (α s : ℝ) :
    discreteSumProb Q hl b I α s =
      (discreteNormConst I α s)⁻¹ *
        ∑ x ∈ discretePrefixCell Q hl b I,
          TauCeti.Probability.laplacePDFReal s α⁻¹ (x : ℝ) := by rfl

/-- The normalized discrete sum probability is nonnegative for every rate $\alpha$. -/
theorem discreteSumProb_nonneg {μ : ℕ} (Q : ℤ → Fin μ → ZMod 2) {l : ℕ} (hl : l ≤ μ)
    (b : Fin l → ZMod 2) (I : Finset ℤ) (α s : ℝ) :
    0 ≤ discreteSumProb Q hl b I α s :=
  mul_nonneg (inv_nonneg.mpr (discreteNormConst_nonneg I α s))
    (Finset.sum_nonneg (fun x _ ↦ TauCeti.Probability.laplacePDFReal_nonneg s α⁻¹ (x : ℝ)))

/-- At prefix length $l = 0$, the normalized discrete sum probability equals $1$ whenever
$\alpha > 0$ and $I$ is nonempty. -/
@[simp, grind =]
theorem discreteSumProb_zero {μ : ℕ} (Q : ℤ → Fin μ → ZMod 2) (h0 : 0 ≤ μ)
    (b : Fin 0 → ZMod 2) {I : Finset ℤ} (hI : I.Nonempty) {α : ℝ} (hα : 0 < α) (s : ℝ) :
    discreteSumProb Q h0 b I α s = 1 := by
  simp only [discreteSumProb, discretePrefixCell_zero, ← discreteNormConst_def]
  exact inv_mul_cancel₀ (discreteNormConst_ne_zero hI hα s)

/-- Every normalized discrete sum probability is at most $1$. -/
theorem discreteSumProb_le_one {μ : ℕ} (Q : ℤ → Fin μ → ZMod 2) {l : ℕ} (hl : l ≤ μ)
    (b : Fin l → ZMod 2) (I : Finset ℤ) (α s : ℝ) :
    discreteSumProb Q hl b I α s ≤ 1 := by
  rw [discreteSumProb_def]
  by_cases hΔ : discreteNormConst I α s = 0
  · simp [hΔ]
  · have hΔpos : 0 < discreteNormConst I α s :=
      lt_of_le_of_ne (discreteNormConst_nonneg I α s) (Ne.symm hΔ)
    rw [inv_mul_le_iff₀ hΔpos, mul_one, discreteNormConst_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg (discretePrefixCell_subset Q hl b I)
      (fun x _ _ ↦ TauCeti.Probability.laplacePDFReal_nonneg s α⁻¹ (x : ℝ))

/-- The normalized discrete sum probability at level $l$ equals the sum of the $0$-extended and
$1$-extended sub-bin probabilities at level $l + 1$. -/
theorem discreteSumProb_split {μ : ℕ} (Q : ℤ → Fin μ → ZMod 2) {l : ℕ} (hl : l + 1 ≤ μ)
    (b : Fin l → ZMod 2) (I : Finset ℤ) (α s : ℝ) :
    discreteSumProb Q (by omega : l ≤ μ) b I α s =
      discreteSumProb Q hl (extendPrefix b 0) I α s +
        discreteSumProb Q hl (extendPrefix b 1) I α s := by
  rw [discreteSumProb_def, discreteSumProb_def, discreteSumProb_def, ← mul_add,
    discretePrefixCell_eq_union_extendPrefix Q hl b I,
    Finset.sum_union (disjoint_discretePrefixCell_extendPrefix Q hl b I)]

/-- The normalized maximum probability $\Delta^{-1} \max_{x \in B} P(x \mid s_i)$ over a nonempty
finite cell $B \subseteq \mathbb{Z}$ relative to alphabet $I$. -/
noncomputable def discreteMaxProbOn (B I : Finset ℤ) (hB : B.Nonempty) (α s : ℝ) : ℝ :=
  (discreteNormConst I α s)⁻¹ *
    (B.image (fun x : ℤ ↦ TauCeti.Probability.laplacePDFReal s α⁻¹ (x : ℝ))).max' (hB.image _)

/-- Definitional expansion of `discreteMaxProbOn`. -/
theorem discreteMaxProbOn_def (B I : Finset ℤ) (hB : B.Nonempty) (α s : ℝ) :
    discreteMaxProbOn B I hB α s =
      (discreteNormConst I α s)⁻¹ *
        (B.image (fun x : ℤ ↦
          TauCeti.Probability.laplacePDFReal s α⁻¹ (x : ℝ))).max' (hB.image _) := by rfl

/-- The max-approximated sub-bin probability
$\widetilde{P}(b_0^l \mid s_i) =
\Delta^{-1} \max_{x \in \mathcal{B}(b_0^{l-1}, \mathcal{I})} P(x \mid s_i)$. -/
noncomputable def discreteMaxProb {μ : ℕ} (Q : ℤ → Fin μ → ZMod 2) {l : ℕ} (hl : l ≤ μ)
    (b : Fin l → ZMod 2) (I : Finset ℤ)
    (hB : (discretePrefixCell Q hl b I).Nonempty) (α s : ℝ) : ℝ :=
  discreteMaxProbOn (discretePrefixCell Q hl b I) I hB α s

/-- Definitional expansion of `discreteMaxProb`. -/
@[simp, grind =]
theorem discreteMaxProb_def {μ : ℕ} (Q : ℤ → Fin μ → ZMod 2) {l : ℕ} (hl : l ≤ μ)
    (b : Fin l → ZMod 2) (I : Finset ℤ)
    (hB : (discretePrefixCell Q hl b I).Nonempty) (α s : ℝ) :
    discreteMaxProb Q hl b I hB α s =
      discreteMaxProbOn (discretePrefixCell Q hl b I) I hB α s := by rfl

/-- For $\alpha > 0$, `discreteMaxProb` is strictly positive on any nonempty prefix cell. -/
theorem discreteMaxProb_pos {μ : ℕ} (Q : ℤ → Fin μ → ZMod 2) {l : ℕ} (hl : l ≤ μ)
    (b : Fin l → ZMod 2) (I : Finset ℤ)
    (hB : (discretePrefixCell Q hl b I).Nonempty) {α : ℝ} (hα : 0 < α) (s : ℝ) :
    0 < discreteMaxProb Q hl b I hB α s := by
  rcases hB with ⟨x₀, hx₀⟩
  have hI : I.Nonempty := nonempty_of_discretePrefixCell_nonempty ⟨x₀, hx₀⟩
  apply mul_pos (inv_pos.mpr (discreteNormConst_pos hI hα s))
  have hmem := Finset.mem_image_of_mem
    (fun x : ℤ ↦ TauCeti.Probability.laplacePDFReal s α⁻¹ (x : ℝ)) hx₀
  exact lt_of_lt_of_le (laplacePDFReal_inv_pos hα s (x₀ : ℝ)) (Finset.le_max' _ _ hmem)

/-- `discreteMaxProb` is bounded above by `discreteSumProb` for every rate $\alpha$. -/
theorem discreteMaxProb_le_discreteSumProb {μ : ℕ} (Q : ℤ → Fin μ → ZMod 2) {l : ℕ} (hl : l ≤ μ)
    (b : Fin l → ZMod 2) (I : Finset ℤ)
    (hB : (discretePrefixCell Q hl b I).Nonempty) (α s : ℝ) :
    discreteMaxProb Q hl b I hB α s ≤ discreteSumProb Q hl b I α s := by
  rw [discreteMaxProb_def, discreteMaxProbOn_def, discreteSumProb_def]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (discreteNormConst_nonneg I α s))
  have hmem := Finset.max'_mem
    ((discretePrefixCell Q hl b I).image
      (fun x : ℤ ↦ TauCeti.Probability.laplacePDFReal s α⁻¹ (x : ℝ)))
    (hB.image _)
  rcases Finset.mem_image.mp hmem with ⟨x₀, hx₀, hfx₀⟩
  rw [← hfx₀]
  exact Finset.single_le_sum
    (f := fun x : ℤ ↦ TauCeti.Probability.laplacePDFReal s α⁻¹ (x : ℝ))
    (fun x _ ↦ TauCeti.Probability.laplacePDFReal_nonneg s α⁻¹ (x : ℝ)) hx₀

/-- `discreteSumProb` is at most the prefix-cell cardinality times `discreteMaxProb`. -/
theorem discreteSumProb_le_card_mul_discreteMaxProb {μ : ℕ} (Q : ℤ → Fin μ → ZMod 2) {l : ℕ}
    (hl : l ≤ μ) (b : Fin l → ZMod 2) (I : Finset ℤ)
    (hB : (discretePrefixCell Q hl b I).Nonempty) (α s : ℝ) :
    discreteSumProb Q hl b I α s ≤
      ((discretePrefixCell Q hl b I).card : ℝ) * discreteMaxProb Q hl b I hB α s := by
  rw [discreteMaxProb_def, discreteMaxProbOn_def, discreteSumProb_def, ← mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (discreteNormConst_nonneg I α s))
  have hle :
      ∑ x ∈ discretePrefixCell Q hl b I, TauCeti.Probability.laplacePDFReal s α⁻¹ (x : ℝ) ≤
        (discretePrefixCell Q hl b I).card •
          ((discretePrefixCell Q hl b I).image
            (fun x : ℤ ↦ TauCeti.Probability.laplacePDFReal s α⁻¹ (x : ℝ))).max' (hB.image _) :=
    Finset.sum_le_card_nsmul _ _ _ (fun x hx ↦
      Finset.le_max' _ _
        (Finset.mem_image_of_mem
          (fun y : ℤ ↦ TauCeti.Probability.laplacePDFReal s α⁻¹ (y : ℝ)) hx))
  simpa using hle

/-- Minimum $L^1$ distance $\min_{x \in B} |x - s|$ from $s \in \mathbb{R}$ to a nonempty finite
integer set $B \subset \mathbb{Z}$. -/
noncomputable def setMinDist (B : Finset ℤ) (hB : B.Nonempty) (s : ℝ) : ℝ :=
  (B.image (fun x : ℤ ↦ |(x : ℝ) - s|)).min' (hB.image _)

/-- Definitional expansion of `setMinDist`. -/
theorem setMinDist_def (B : Finset ℤ) (hB : B.Nonempty) (s : ℝ) :
    setMinDist B hB s = (B.image (fun x : ℤ ↦ |(x : ℝ) - s|)).min' (hB.image _) := by rfl

/-- On a singleton set $\{x\}$, `setMinDist` equals $|x - s|$. -/
@[simp, grind =]
theorem setMinDist_singleton (x : ℤ) (s : ℝ) :
    setMinDist {x} (Finset.singleton_nonempty x) s = |(x : ℝ) - s| := by simp [setMinDist]

/-- For every $x \in B$, `setMinDist B hB s ≤ |x - s|`. -/
theorem setMinDist_le_abs_sub {B : Finset ℤ} (hB : B.Nonempty) (s : ℝ) {x : ℤ} (hx : x ∈ B) :
    setMinDist B hB s ≤ |(x : ℝ) - s| :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem (fun y : ℤ ↦ |(y : ℝ) - s|) hx)

/-- There exists an integer $x \in B$ attaining `setMinDist B hB s`. -/
theorem exists_mem_eq_setMinDist (B : Finset ℤ) (hB : B.Nonempty) (s : ℝ) :
    ∃ x ∈ B, |(x : ℝ) - s| = setMinDist B hB s :=
  Finset.mem_image.mp (Finset.min'_mem _ (hB.image _))

/-- The minimum distance `setMinDist B hB s` is always nonnegative. -/
theorem setMinDist_nonneg (B : Finset ℤ) (hB : B.Nonempty) (s : ℝ) : 0 ≤ setMinDist B hB s := by
  rcases exists_mem_eq_setMinDist B hB s with ⟨x, _, hx⟩
  rw [← hx]; exact abs_nonneg _

/-- Characterization of `setMinDist B hB s = d` by attainment on $B$ and lower-bound dominance. -/
theorem setMinDist_eq_iff (B : Finset ℤ) (hB : B.Nonempty) (s d : ℝ) :
    setMinDist B hB s = d ↔
      (∃ x ∈ B, |(x : ℝ) - s| = d) ∧ (∀ x ∈ B, d ≤ |(x : ℝ) - s|) := by
  constructor
  · rintro rfl
    exact ⟨exists_mem_eq_setMinDist B hB s, fun x hx ↦ setMinDist_le_abs_sub hB s hx⟩
  · rintro ⟨⟨x₀, hx₀, rfl⟩, hle⟩
    apply le_antisymm (setMinDist_le_abs_sub hB s hx₀)
    rw [setMinDist_def, Finset.le_min'_iff]
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact hle x hx

/-- For $\alpha > 0$, maximizing the canonical Laplace density `laplacePDFReal s α⁻¹` over a
nonempty finite integer set $B$ yields $\frac{\alpha}{2} \exp(-\alpha \min_{x \in B} |x - s|)$. -/
theorem max_laplacePDFReal_inv_eq (B : Finset ℤ) (hB : B.Nonempty) {α : ℝ} (hα : 0 < α) (s : ℝ) :
    (B.image (fun x : ℤ ↦ TauCeti.Probability.laplacePDFReal s α⁻¹ (x : ℝ))).max' (hB.image _) =
      (α / 2) * Real.exp (-α * setMinDist B hB s) := by
  apply le_antisymm
  · rw [Finset.max'_le_iff]
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hdist : setMinDist B hB s ≤ |(x : ℝ) - s| := setMinDist_le_abs_sub hB s hx
    rw [laplacePDFReal_inv_eq hα, mul_le_mul_iff_right₀ (half_pos hα), Real.exp_le_exp]
    nlinarith
  · rcases exists_mem_eq_setMinDist B hB s with ⟨x₀, hx₀, hdist₀⟩
    have hfx₀ : (α / 2) * Real.exp (-α * setMinDist B hB s) =
        TauCeti.Probability.laplacePDFReal s α⁻¹ (x₀ : ℝ) := by
      rw [laplacePDFReal_inv_eq hα, hdist₀]
    rw [hfx₀]
    exact Finset.le_max' _ _
      (Finset.mem_image_of_mem
        (fun x : ℤ ↦ TauCeti.Probability.laplacePDFReal s α⁻¹ (x : ℝ)) hx₀)

/-- For $\alpha > 0$, `discreteMaxProbOn` reduces to
$\Delta^{-1} \frac{\alpha}{2} \exp(-\alpha \cdot \mathrm{setMinDist}(B, s))$. -/
theorem discreteMaxProbOn_eq_exp_setMinDist (B I : Finset ℤ) (hB : B.Nonempty) {α : ℝ}
    (hα : 0 < α) (s : ℝ) :
    discreteMaxProbOn B I hB α s =
      (discreteNormConst I α s)⁻¹ * ((α / 2) * Real.exp (-α * setMinDist B hB s)) := by
  rw [discreteMaxProbOn_def, max_laplacePDFReal_inv_eq B hB hα s]

/-- The sub-bin minimum distance
$R^{(j)}(b_0^{l-1} \mid s_i) = \min_{x \in \mathcal{B}(b_0^{l-1} . j, \mathcal{I})} |x - s_i|$
for bit value $j \in \mathbb{F}_2$. -/
noncomputable def subbinMinDist {μ : ℕ} (Q : ℤ → Fin μ → ZMod 2) {l : ℕ} (hl : l + 1 ≤ μ)
    (b : Fin l → ZMod 2) (j : ZMod 2) (I : Finset ℤ)
    (hB : (discretePrefixCell Q hl (extendPrefix b j) I).Nonempty) (s : ℝ) : ℝ :=
  setMinDist (discretePrefixCell Q hl (extendPrefix b j) I) hB s

/-- Definitional expansion of `subbinMinDist`. -/
@[simp, grind =]
theorem subbinMinDist_def {μ : ℕ} (Q : ℤ → Fin μ → ZMod 2) {l : ℕ} (hl : l + 1 ≤ μ)
    (b : Fin l → ZMod 2) (j : ZMod 2) (I : Finset ℤ)
    (hB : (discretePrefixCell Q hl (extendPrefix b j) I).Nonempty) (s : ℝ) :
    subbinMinDist Q hl b j I hB s =
      setMinDist (discretePrefixCell Q hl (extendPrefix b j) I) hB s := by rfl

/-- The sub-bin minimum distance difference
$R(b_0^{l-1} \mid s_i) = R^{(1)}(b_0^{l-1} \mid s_i) - R^{(0)}(b_0^{l-1} \mid s_i)$. -/
noncomputable def subbinDistDiff {μ : ℕ} (Q : ℤ → Fin μ → ZMod 2) {l : ℕ} (hl : l + 1 ≤ μ)
    (b : Fin l → ZMod 2) (I : Finset ℤ)
    (hB₀ : (discretePrefixCell Q hl (extendPrefix b 0) I).Nonempty)
    (hB₁ : (discretePrefixCell Q hl (extendPrefix b 1) I).Nonempty) (s : ℝ) : ℝ :=
  subbinMinDist Q hl b 1 I hB₁ s - subbinMinDist Q hl b 0 I hB₀ s

/-- Definitional expansion of `subbinDistDiff`. -/
@[simp, grind =]
theorem subbinDistDiff_def {μ : ℕ} (Q : ℤ → Fin μ → ZMod 2) {l : ℕ} (hl : l + 1 ≤ μ)
    (b : Fin l → ZMod 2) (I : Finset ℤ)
    (hB₀ : (discretePrefixCell Q hl (extendPrefix b 0) I).Nonempty)
    (hB₁ : (discretePrefixCell Q hl (extendPrefix b 1) I).Nonempty) (s : ℝ) :
    subbinDistDiff Q hl b I hB₀ hB₁ s =
      subbinMinDist Q hl b 1 I hB₁ s - subbinMinDist Q hl b 0 I hB₀ s := by rfl

/-- The proposed max-log soft-input LLR
$L(b_0^{l-1} \mid s_i) =
\log \frac{\widetilde{P}(b_0^{l-1} . 0 \mid s_i)}{\widetilde{P}(b_0^{l-1} . 1 \mid s_i)}$
for integer DCT coefficients. -/
noncomputable def proposedLlr {μ : ℕ} (Q : ℤ → Fin μ → ZMod 2) {l : ℕ} (hl : l + 1 ≤ μ)
    (b : Fin l → ZMod 2) (I : Finset ℤ)
    (hB₀ : (discretePrefixCell Q hl (extendPrefix b 0) I).Nonempty)
    (hB₁ : (discretePrefixCell Q hl (extendPrefix b 1) I).Nonempty) (α s : ℝ) : ℝ :=
  Real.log (discreteMaxProb Q hl (extendPrefix b 0) I hB₀ α s /
    discreteMaxProb Q hl (extendPrefix b 1) I hB₁ α s)

/-- Definitional expansion of `proposedLlr`. -/
theorem proposedLlr_def {μ : ℕ} (Q : ℤ → Fin μ → ZMod 2) {l : ℕ} (hl : l + 1 ≤ μ)
    (b : Fin l → ZMod 2) (I : Finset ℤ)
    (hB₀ : (discretePrefixCell Q hl (extendPrefix b 0) I).Nonempty)
    (hB₁ : (discretePrefixCell Q hl (extendPrefix b 1) I).Nonempty) (α s : ℝ) :
    proposedLlr Q hl b I hB₀ hB₁ α s =
      Real.log (discreteMaxProb Q hl (extendPrefix b 0) I hB₀ α s /
        discreteMaxProb Q hl (extendPrefix b 1) I hB₁ α s) := by rfl

/-- For $\alpha > 0$, the normalization factor $\Delta^{-1}$ cancels out of the ratio of
max-approximated sub-bin probabilities in `proposedLlr`. -/
theorem proposedLlr_eq_log_max_div_max {μ : ℕ} (Q : ℤ → Fin μ → ZMod 2) {l : ℕ} (hl : l + 1 ≤ μ)
    (b : Fin l → ZMod 2) (I : Finset ℤ)
    (hB₀ : (discretePrefixCell Q hl (extendPrefix b 0) I).Nonempty)
    (hB₁ : (discretePrefixCell Q hl (extendPrefix b 1) I).Nonempty) {α : ℝ} (hα : 0 < α)
    (s : ℝ) :
    proposedLlr Q hl b I hB₀ hB₁ α s =
      Real.log
        (((discretePrefixCell Q hl (extendPrefix b 0) I).image
            (fun x : ℤ ↦ TauCeti.Probability.laplacePDFReal s α⁻¹ (x : ℝ))).max' (hB₀.image _) /
          ((discretePrefixCell Q hl (extendPrefix b 1) I).image
            (fun x : ℤ ↦
              TauCeti.Probability.laplacePDFReal s α⁻¹ (x : ℝ))).max' (hB₁.image _)) := by
  have hI : I.Nonempty := nonempty_of_discretePrefixCell_nonempty hB₀
  have hΔ : (discreteNormConst I α s)⁻¹ ≠ 0 :=
    inv_ne_zero (discreteNormConst_ne_zero hI hα s)
  rw [proposedLlr_def, discreteMaxProb_def, discreteMaxProb_def, discreteMaxProbOn_def,
    discreteMaxProbOn_def, mul_div_mul_left _ _ hΔ]

/-- For $\alpha > 0$, the proposed LLR simplifies to
$\alpha (R^{(1)}(b_0^{l-1} \mid s_i) - R^{(0)}(b_0^{l-1} \mid s_i))$. -/
theorem proposedLlr_eq_mul_sub_subbinMinDist {μ : ℕ} (Q : ℤ → Fin μ → ZMod 2) {l : ℕ}
    (hl : l + 1 ≤ μ) (b : Fin l → ZMod 2) (I : Finset ℤ)
    (hB₀ : (discretePrefixCell Q hl (extendPrefix b 0) I).Nonempty)
    (hB₁ : (discretePrefixCell Q hl (extendPrefix b 1) I).Nonempty) {α : ℝ} (hα : 0 < α)
    (s : ℝ) :
    proposedLlr Q hl b I hB₀ hB₁ α s =
      α * (subbinMinDist Q hl b 1 I hB₁ s - subbinMinDist Q hl b 0 I hB₀ s) := by
  rw [proposedLlr_eq_log_max_div_max Q hl b I hB₀ hB₁ hα s,
    max_laplacePDFReal_inv_eq _ hB₀ hα s, max_laplacePDFReal_inv_eq _ hB₁ hα s,
    mul_div_mul_left _ _ (half_pos hα).ne', ← Real.exp_sub, Real.log_exp, subbinMinDist_def,
    subbinMinDist_def]
  ring

/-- Complete reduction of the proposed LLR: for $\alpha > 0$,
$L(b_0^{l-1} \mid s_i) = \alpha R(b_0^{l-1} \mid s_i)$. -/
theorem proposedLlr_eq_mul_subbinDistDiff {μ : ℕ} (Q : ℤ → Fin μ → ZMod 2) {l : ℕ}
    (hl : l + 1 ≤ μ) (b : Fin l → ZMod 2) (I : Finset ℤ)
    (hB₀ : (discretePrefixCell Q hl (extendPrefix b 0) I).Nonempty)
    (hB₁ : (discretePrefixCell Q hl (extendPrefix b 1) I).Nonempty) {α : ℝ} (hα : 0 < α)
    (s : ℝ) :
    proposedLlr Q hl b I hB₀ hB₁ α s = α * subbinDistDiff Q hl b I hB₀ hB₁ s := by
  rw [proposedLlr_eq_mul_sub_subbinMinDist Q hl b I hB₀ hB₁ hα s, subbinDistDiff_def]

end Papers.arxiv_2301_07566
