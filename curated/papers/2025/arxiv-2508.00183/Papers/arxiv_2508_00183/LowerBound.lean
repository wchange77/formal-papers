module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching-Fang Li, Mary Wootters, "Improved
   Bounds on Access-Redundancy Tradeoffs in Quantized Linear Computations", arXiv:2508.00183
   (v1), https://arxiv.org/abs/2508.00183. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.BinomialAsymptotics
public import PaperLib.Combinatorics.SetFamily.CoveringDesign
public import PaperLib.InformationTheory.Coding.CoveringRate
public import Papers.arxiv_2508_00183.CoveringCode

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Lattice.Nat

/-!
# Covering Designs, General Lower Bound, and Asymptotic Entropy Tradeoff

This module formalizes Section III.A (`v2/lower_bound.tex`, lines 1–65) of Ching-Fang Li and
Mary Wootters, *Improved Bounds on Access-Redundancy Tradeoffs in Quantized Linear Computations*
(`arXiv:2508.00183v1`), reusing canonical covering designs (`Finset.IsCoveringDesign`,
`Finset.coveringNumber`, and `Finset.coveringNumber_le` from
`PaperLib.Combinatorics.SetFamily.CoveringDesign`) and normalized binary entropy
(`Real.qaryEntropyBase 2` from `PaperLib.InformationTheory.Coding.CoveringRate`):

1. **Key Observation Eq. (1)**:
   - Sign vectors in a column subspace `colSubspace D S` (`spanSignVecFinset`), monotonicity in
     $S$, and the subspace bound
     $\lvert\mathrm{spanSignVecFinset}(D, S)\rvert \le 2^{\lvert S\rvert}$
     (`card_spanSignVecFinset_le`).
   - Key Observation Eq. (1) (`card_biUnion_powersetCard_spanSignVecFinset_le`,
     `card_biUnion_powersetCard_spanSignVecFinset_le_of_mem_powersetCard`): for any subset
     $\mathcal{T} \subseteq [n]$ of size $t \ge \ell$, the union over all
     $\mathcal{S} \in \binom{\mathcal{T}}{\ell}$ of the $\{\pm 1\}^k$-vectors in
     $\mathrm{span}(\mathbf{D}|_{\mathcal{S}})$ has cardinality at most $2^t$.
2. **Theorem 2**:
   - The covering-number lower bound $2^k \le C([n], t, \ell) \cdot 2^t$
     (`two_pow_le_coveringNumber_mul_two_pow`) and Theorem 2
     (`two_pow_le_add_log_choose_mul_div_choose_mul_two_pow`) via `Finset.coveringNumber_le`.
3. **Asymptotic Evaluation Eq. (3) and Corollary 1**:
   - Equivalence `Real.qaryEntropyBase 2 p = Real.binEntropy p / Real.log 2`
     (`qaryEntropyBase_two_eq_binEntropy_div`), the non-asymptotic binomial-entropy sandwich
     $(n + 1)^{-1} 2^{n H_2(\ell / n)} \le \binom{n}{\ell} \le 2^{n H_2(\ell / n)}$
     (`two_pow_mul_qaryEntropyBase_div_le_choose`, `choose_le_two_pow_mul_qaryEntropyBase`), and
     optimality of $r = 2$ for $r (1 - H_2(1 / r))$
     (`mul_one_sub_qaryEntropyBase_inv_nonneg`, `two_mul_one_sub_qaryEntropyBase_half`).
   - General-$r$ asymptotic lower bound (`qaryEntropyBase_lower_bound_of_isPmOneFeasiblePair`):
     for $r \ge 1$ and $r\lambda \le \nu$,
     $H_2(\lambda / \nu) \ge \bigl(1 - r (1 - H_2(1 / r)) \lambda\bigr) / \nu$.
   - Corollary 1 (`one_div_le_qaryEntropyBase_of_isPmOneFeasiblePair`): specialization at $r = 2$,
     showing every $\{\pm 1\}$-feasible pair $(\nu, \lambda)$ with $\lambda \le 1 / 2$ satisfies
     $H_2(\lambda / \nu) \ge 1 / \nu$, matching the trivial parity-check construction at
     $(\nu, \lambda) = (1, 1 / 2)$ (`qaryEntropyBase_trivial_feasible_pair`).

## Main declarations

- `Papers.arxiv_2508_00183.Protocol.monoAccess_min_len`
- `Papers.arxiv_2508_00183.spanSignVecFinset`,
  `Papers.arxiv_2508_00183.card_spanSignVecFinset_le`,
  `Papers.arxiv_2508_00183.card_biUnion_powersetCard_spanSignVecFinset_le`,
  `Papers.arxiv_2508_00183.card_biUnion_powersetCard_spanSignVecFinset_le_of_mem_powersetCard`
- `Papers.arxiv_2508_00183.two_pow_le_coveringNumber_mul_two_pow`,
  `Papers.arxiv_2508_00183.two_pow_le_add_log_choose_mul_div_choose_mul_two_pow`
- `Papers.arxiv_2508_00183.qaryEntropyBase_two_eq_binEntropy_div`,
  `Papers.arxiv_2508_00183.two_pow_mul_qaryEntropyBase_div_le_choose`,
  `Papers.arxiv_2508_00183.choose_le_two_pow_mul_qaryEntropyBase`,
  `Papers.arxiv_2508_00183.qaryEntropyBase_lower_bound_of_isPmOneFeasiblePair`,
  `Papers.arxiv_2508_00183.one_div_le_qaryEntropyBase_of_isPmOneFeasiblePair`,
  `Papers.arxiv_2508_00183.qaryEntropyBase_trivial_feasible_pair`

## Source correspondence

- `v2/lower_bound.tex`:
  - `\label{eq:key_observation}` (lines 6–9): `spanSignVecFinset`,
    `card_biUnion_powersetCard_spanSignVecFinset_le`,
    `card_biUnion_powersetCard_spanSignVecFinset_le_of_mem_powersetCard`.
  - Definition 3 & `\label{lemma:covering_design}` (lines 12–21): reused from
    `PaperLib.Combinatorics.SetFamily.CoveringDesign` (`Finset.IsCoveringDesign`,
    `Finset.coveringNumber`, `Finset.coveringNumber_le`).
  - `\label{thm:lower_bound}`, `\label{eq:main}` (lines 23–39):
    `two_pow_le_coveringNumber_mul_two_pow`,
    `two_pow_le_add_log_choose_mul_div_choose_mul_two_pow`.
  - `\label{eq:asymptotic_bound}` and `\label{cor:main}` (lines 40–57):
    `one_le_logb_add_log_choose_add_logb_choose_sub_logb_choose_add_div`,
    `two_pow_mul_qaryEntropyBase_div_le_choose`, `choose_le_two_pow_mul_qaryEntropyBase`,
    `qaryEntropyBase_lower_bound_of_isPmOneFeasiblePair`,
    `mul_one_sub_qaryEntropyBase_inv_nonneg`, `two_mul_one_sub_qaryEntropyBase_half`,
    `one_div_le_qaryEntropyBase_of_isPmOneFeasiblePair`, `qaryEntropyBase_trivial_feasible_pair`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_00183

open Filter Finset Function Matrix Set
open scoped Matrix Topology

/-! ### 1. Query-budget clamping and Key Observation Eq. (1) -/

/-- Any `Protocol A k n ℓ` also satisfies the clamped query budget `min ℓ n`, since every
column of `P.decodingMatrix` has length `n`. -/
def Protocol.monoAccess_min_len {A : Finset ℝ} {k n ℓ : ℕ} (P : Protocol A k n ℓ) :
    Protocol A k n (min ℓ n) where
  encodingMatrix := P.encodingMatrix
  decodingMatrix := P.decodingMatrix
  mul_eq_targetMatrix := P.mul_eq_targetMatrix
  col_hammingNorm_le w := by
    refine le_min (P.col_hammingNorm_le w) ?_
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

/-- The finite set of sign vectors $\mathbf{w} \in \{\pm 1\}^k$ lying in the column subspace
$\mathrm{span}(\mathbf{D}|_{\mathcal{S}})$. -/
noncomputable def spanSignVecFinset {k n : ℕ} (D : Matrix (Fin k) (Fin n) ℝ)
    (S : Finset (Fin n)) : Finset (Fin k → pmOneAlphabet) :=
  @Finset.filter _ (fun w ↦ coeSignVec w ∈ colSubspace D S) (Classical.decPred _) Finset.univ

theorem spanSignVecFinset_def {k n : ℕ} (D : Matrix (Fin k) (Fin n) ℝ) (S : Finset (Fin n)) :
    spanSignVecFinset D S =
      @Finset.filter _ (fun w ↦ coeSignVec w ∈ colSubspace D S)
        (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =]
theorem mem_spanSignVecFinset_iff {k n : ℕ} (D : Matrix (Fin k) (Fin n) ℝ) (S : Finset (Fin n))
    (w : Fin k → pmOneAlphabet) :
    w ∈ spanSignVecFinset D S ↔ coeSignVec w ∈ colSubspace D S := by
  simp [spanSignVecFinset]

/-- Monotonicity of `spanSignVecFinset D S` in the column subset `S`. -/
theorem spanSignVecFinset_mono {k n : ℕ} (D : Matrix (Fin k) (Fin n) ℝ)
    {S T : Finset (Fin n)} (hST : S ⊆ T) :
    spanSignVecFinset D S ⊆ spanSignVecFinset D T := by
  intro w hw
  rw [mem_spanSignVecFinset_iff] at hw ⊢
  exact colSubspace_mono D hST hw

/-- For any encoding matrix $\mathbf{D} \in \mathbb{R}^{k \times n}$ and subset
$\mathcal{S} \subseteq [n]$, at most $2^{\lvert\mathcal{S}\rvert}$ sign vectors lie in
$\mathrm{span}(\mathbf{D}|_{\mathcal{S}})$. -/
theorem card_spanSignVecFinset_le {k n : ℕ} (D : Matrix (Fin k) (Fin n) ℝ)
    (S : Finset (Fin n)) :
    (spanSignVecFinset D S).card ≤ 2 ^ S.card := by
  have hEq : (spanSignVecFinset D S : Set (Fin k → pmOneAlphabet)) =
      {w : Fin k → pmOneAlphabet | coeSignVec w ∈ colSubspace D S} := by
    ext w
    simp
  rw [← Set.ncard_coe_finset, hEq]
  exact ncard_signVec_mem_colSubspace_le D S

/-- For any subset $\mathcal{T} \subseteq [n]$ and $\ell \in \mathbb{N}$, the union of
`spanSignVecFinset D S` over all $\mathcal{S} \in \binom{\mathcal{T}}{\ell}$ is contained in
`spanSignVecFinset D T`. -/
theorem biUnion_powersetCard_spanSignVecFinset_subset {k n : ℕ} (D : Matrix (Fin k) (Fin n) ℝ)
    (ℓ : ℕ) (T : Finset (Fin n)) :
    (T.powersetCard ℓ).biUnion (spanSignVecFinset D) ⊆ spanSignVecFinset D T := by
  intro w hw
  rcases Finset.mem_biUnion.mp hw with ⟨S, hS, hwS⟩
  exact spanSignVecFinset_mono D (Finset.mem_powersetCard.mp hS).1 hwS

/-- **Key Observation Eq. (1)**: for any matrix
$\mathbf{D} \in \mathbb{R}^{k \times n}$, $\ell \in \mathbb{N}$, and subset
$\mathcal{T} \subseteq [n]$,
$\bigl\lvert \bigcup_{\mathcal{S} \in \binom{\mathcal{T}}{\ell}}
  \{\mathbf{w} \in \{\pm 1\}^k \mid \mathbf{w} \in \mathrm{span}(\mathbf{D}|_{\mathcal{S}})\}
\bigr\rvert \le 2^{\lvert\mathcal{T}\rvert}$. -/
theorem card_biUnion_powersetCard_spanSignVecFinset_le {k n : ℕ} (D : Matrix (Fin k) (Fin n) ℝ)
    (ℓ : ℕ) (T : Finset (Fin n)) :
    ((T.powersetCard ℓ).biUnion (spanSignVecFinset D)).card ≤ 2 ^ T.card :=
  (Finset.card_le_card (biUnion_powersetCard_spanSignVecFinset_subset D ℓ T)).trans
    (card_spanSignVecFinset_le D T)

/-- **Key Observation Eq. (1)** for a $t$-element subset
$\mathcal{T} \in \binom{[n]}{t}$:
$\bigl\lvert \bigcup_{\mathcal{S} \in \binom{\mathcal{T}}{\ell}}
  \{\mathbf{w} \in \{\pm 1\}^k \mid \mathbf{w} \in \mathrm{span}(\mathbf{D}|_{\mathcal{S}})\}
\bigr\rvert \le 2^t$. -/
theorem card_biUnion_powersetCard_spanSignVecFinset_le_of_mem_powersetCard {k n t : ℕ}
    (D : Matrix (Fin k) (Fin n) ℝ) (ℓ : ℕ) {T : Finset (Fin n)}
    (hT : T ∈ (Finset.univ : Finset (Fin n)).powersetCard t) :
    ((T.powersetCard ℓ).biUnion (spanSignVecFinset D)).card ≤ 2 ^ t := by
  rw [← (Finset.mem_powersetCard.mp hT).2]
  exact card_biUnion_powersetCard_spanSignVecFinset_le D ℓ T

/-- In any $\{\pm 1\}$-protocol with parameters $(k, n, \ell)$ and $\ell \le n$, every sign vector
$\mathbf{w} \in \{\pm 1\}^k$ lies in $\mathrm{span}(\mathbf{D}|_{\mathcal{S}})$ for some
$\mathcal{S} \in \binom{[n]}{\ell}$. -/
theorem univ_subset_biUnion_powersetCard_spanSignVecFinset {k n ℓ : ℕ}
    (P : PmOneProtocol k n ℓ) (hℓ : ℓ ≤ n) :
    (Finset.univ : Finset (Fin k → pmOneAlphabet)) ⊆
      ((Finset.univ : Finset (Fin n)).powersetCard ℓ).biUnion
        (spanSignVecFinset P.encodingMatrix) := by
  intro w _
  obtain ⟨S, hS, hwS⟩ := P.exists_mem_powersetCard_mem_colSubspace hℓ w
  rw [← coeSignVec_def] at hwS
  exact Finset.mem_biUnion.mpr ⟨S, hS, (mem_spanSignVecFinset_iff _ _ _).mpr hwS⟩

/-! ### 2. Theorem 2: General Lower Bound -/

/-- Covering-design lower bound (`v2/lower_bound.tex` lines 31–35): any $\{\pm 1\}$-protocol with
parameters $(k, n, \ell)$ and $\ell \le t \le n$ satisfies $2^k \le C([n], t, \ell) \cdot 2^t$. -/
theorem two_pow_le_coveringNumber_mul_two_pow {k n ℓ t : ℕ} (P : PmOneProtocol k n ℓ)
    (hℓt : ℓ ≤ t) (htn : t ≤ n) :
    2 ^ k ≤ Finset.coveringNumber (Finset.univ : Finset (Fin n)) t ℓ * 2 ^ t := by
  have htV : t ≤ (Finset.univ : Finset (Fin n)).card := by simpa using htn
  obtain ⟨F, hF, hFcard⟩ :=
    Finset.exists_isCoveringDesign_card_eq_coveringNumber hℓt htV
  rw [Finset.isCoveringDesign_def] at hF
  have hsub :
      ((Finset.univ : Finset (Fin n)).powersetCard ℓ).biUnion
          (spanSignVecFinset P.encodingMatrix) ⊆
        F.biUnion fun T ↦ (T.powersetCard ℓ).biUnion (spanSignVecFinset P.encodingMatrix) := by
    intro w hw
    rcases Finset.mem_biUnion.mp hw with ⟨S, hS, hwS⟩
    obtain ⟨T, hTF, hST⟩ := hF.2 S hS
    have hST_pow : S ∈ T.powersetCard ℓ :=
      Finset.mem_powersetCard.mpr ⟨hST, (Finset.mem_powersetCard.mp hS).2⟩
    exact Finset.mem_biUnion.mpr ⟨T, hTF, Finset.mem_biUnion.mpr ⟨S, hST_pow, hwS⟩⟩
  calc 2 ^ k
      = (Finset.univ : Finset (Fin k → pmOneAlphabet)).card := by
        rw [Finset.card_univ, card_signVec]
    _ ≤ (((Finset.univ : Finset (Fin n)).powersetCard ℓ).biUnion
          (spanSignVecFinset P.encodingMatrix)).card :=
        Finset.card_le_card (univ_subset_biUnion_powersetCard_spanSignVecFinset P (hℓt.trans htn))
    _ ≤ (F.biUnion fun T ↦
          (T.powersetCard ℓ).biUnion (spanSignVecFinset P.encodingMatrix)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ T ∈ F, ((T.powersetCard ℓ).biUnion (spanSignVecFinset P.encodingMatrix)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _T ∈ F, 2 ^ t := by
        refine Finset.sum_le_sum fun T hTF ↦ ?_
        exact card_biUnion_powersetCard_spanSignVecFinset_le_of_mem_powersetCard
          P.encodingMatrix ℓ (hF.1 hTF)
    _ = Finset.coveringNumber (Finset.univ : Finset (Fin n)) t ℓ * 2 ^ t := by
        rw [Finset.sum_const, smul_eq_mul, hFcard]

/-- **Theorem 2** (`\label{thm:lower_bound}`, General Lower
Bound): a $\{\pm 1\}$-protocol with parameters $(k, n, \ell)$ must satisfy, for any
$t \in \{\ell, \ell + 1, \dots, n\}$,
$2^k \le \bigl(1 + \ln \binom{t}{\ell}\bigr) \frac{\binom{n}{\ell}}{\binom{t}{\ell}} 2^t$. -/
theorem two_pow_le_add_log_choose_mul_div_choose_mul_two_pow {k n ℓ t : ℕ}
    (P : PmOneProtocol k n ℓ) (hℓt : ℓ ≤ t) (htn : t ≤ n) :
    (2 : ℝ) ^ k ≤
      (1 + Real.log (t.choose ℓ : ℝ)) * ((n.choose ℓ : ℝ) / (t.choose ℓ : ℝ)) * (2 : ℝ) ^ t := by
  have h1 :
      (2 : ℝ) ^ k ≤
        (Finset.coveringNumber (Finset.univ : Finset (Fin n)) t ℓ : ℝ) * (2 : ℝ) ^ t := by
    exact_mod_cast two_pow_le_coveringNumber_mul_two_pow P hℓt htn
  have hcov := Finset.coveringNumber_le (V := (Finset.univ : Finset (Fin n))) hℓt
    (by simpa using htn)
  simp only [Finset.card_univ, Fintype.card_fin] at hcov
  exact h1.trans (mul_le_mul_of_nonneg_right hcov (by positivity))

/-! ### 3. Asymptotic Evaluation Eq. (3) and Corollary 1 -/

/-- The canonical normalized base-2 entropy `Real.qaryEntropyBase 2 p` agrees with
`Real.binEntropy p / Real.log 2`. -/
theorem qaryEntropyBase_two_eq_binEntropy_div (p : ℝ) :
    Real.qaryEntropyBase 2 p = Real.binEntropy p / Real.log 2 := by
  rw [Real.qaryEntropyBase_eq_logb, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Nat.cast_ofNat, Real.negMulLog_def, Real.logb]
  norm_num
  ring

/-- Finite-size base-2 logarithmic form of Theorem 2 (`v2/lower_bound.tex` line 43): for any
$\{\pm 1\}$-protocol with parameters $(k, n, \ell)$,
$k \ge 1$, and $\ell \le t \le n$,
$1 \le \bigl(\log_2 (1 + \ln \binom{t}{\ell}) + \log_2 \binom{n}{\ell} -
  \log_2 \binom{t}{\ell} + t\bigr) / k$. -/
theorem one_le_logb_add_log_choose_add_logb_choose_sub_logb_choose_add_div {k n ℓ t : ℕ}
    (P : PmOneProtocol k n ℓ) (hk : 1 ≤ k) (hℓt : ℓ ≤ t) (htn : t ≤ n) :
    1 ≤ (Real.logb 2 (1 + Real.log (t.choose ℓ : ℝ)) +
          Real.logb 2 (n.choose ℓ : ℝ) - Real.logb 2 (t.choose ℓ : ℝ) + (t : ℝ)) / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have htl_pos : (0 : ℝ) < (t.choose ℓ : ℝ) := by exact_mod_cast Nat.choose_pos hℓt
  have htl_ge_one : (1 : ℝ) ≤ (t.choose ℓ : ℝ) := by exact_mod_cast Nat.choose_pos hℓt
  have hnl_pos : (0 : ℝ) < (n.choose ℓ : ℝ) := by
    exact_mod_cast Nat.choose_pos (hℓt.trans htn)
  have h1log_pos : 0 < 1 + Real.log (t.choose ℓ : ℝ) := by
    linarith [Real.log_nonneg htl_ge_one]
  have hmain := two_pow_le_add_log_choose_mul_div_choose_mul_two_pow P hℓt htn
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hmain
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
    Real.logb_mul (mul_pos h1log_pos (div_pos hnl_pos htl_pos)).ne' (by positivity),
    Real.logb_mul h1log_pos.ne' (div_pos hnl_pos htl_pos).ne',
    Real.logb_div hnl_pos.ne' htl_pos.ne',
    Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  rw [one_le_div hk_pos]
  linarith

private lemma two_rpow_mul_qaryEntropyBase_eq_exp_mul_binEntropy (n ℓ : ℕ) :
    (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 ((ℓ : ℝ) / (n : ℝ))) =
      Real.exp ((n : ℝ) * Real.binEntropy ((ℓ : ℝ) / (n : ℝ))) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), qaryEntropyBase_two_eq_binEntropy_div]
  congr 1
  field_simp [hlog2]

/-- Lower bound of the binomial binary-entropy sandwich (`v2/lower_bound.tex` line 47):
for $0 < n$ and $\ell \le n$,
$\frac{1}{n + 1} 2^{n H_2(\ell / n)} \le \binom{n}{\ell}$. -/
theorem two_pow_mul_qaryEntropyBase_div_le_choose {n ℓ : ℕ} (hn : 0 < n) (hℓn : ℓ ≤ n) :
    (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 ((ℓ : ℝ) / (n : ℝ))) / (n + 1 : ℝ) ≤
      (n.choose ℓ : ℝ) := by
  rw [two_rpow_mul_qaryEntropyBase_eq_exp_mul_binEntropy]
  exact Real.exp_mul_binEntropy_div_le_choose hn hℓn

/-- Upper bound of the binomial binary-entropy sandwich (`v2/lower_bound.tex` line 47):
for $0 < n$ and $\ell \le n$,
$\binom{n}{\ell} \le 2^{n H_2(\ell / n)}$. -/
theorem choose_le_two_pow_mul_qaryEntropyBase {n ℓ : ℕ} (hn : 0 < n) (hℓn : ℓ ≤ n) :
    (n.choose ℓ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 ((ℓ : ℝ) / (n : ℝ))) := by
  rw [two_rpow_mul_qaryEntropyBase_eq_exp_mul_binEntropy]
  exact Real.choose_le_exp_mul_binEntropy hn hℓn

/-- For all $r \ge 1$, $r \bigl(1 - H_2(1 / r)\bigr) \ge 0$ (`v2/lower_bound.tex` line 50). -/
theorem mul_one_sub_qaryEntropyBase_inv_nonneg {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ r * (1 - Real.qaryEntropyBase 2 (1 / r)) := by
  have hr0 : 0 ≤ 1 / r := by positivity
  have hr1 : 1 / r ≤ 1 := (div_le_one (by linarith)).mpr hr
  exact mul_nonneg (by linarith)
    (sub_nonneg.mpr (Real.qaryEntropyBase_le_one (q := 2) (by decide) hr0 hr1))

/-- At $r = 2$, $r \bigl(1 - H_2(1 / r)\bigr)$ achieves its minimum value $0$
(`v2/lower_bound.tex` line 50). -/
theorem two_mul_one_sub_qaryEntropyBase_half :
    (2 : ℝ) * (1 - Real.qaryEntropyBase 2 (1 / 2)) = 0 := by
  rw [Real.qaryEntropyBase_two_half, sub_self, mul_zero]

private lemma tendsto_logb_two_add_one_div_atTop :
    Tendsto (fun m : ℕ ↦ Real.logb 2 (m + 1 : ℝ) / (m : ℝ)) atTop (nhds 0) := by
  have hlog_rpow : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 : ℝ)) atTop (nhds 0) :=
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).congr fun x ↦ by
      simp [Real.rpow_one]
  have hnat_succ : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h1 : Tendsto (fun m : ℕ ↦ Real.log ((m : ℝ) + 1) / ((m : ℝ) + 1)) atTop (nhds 0) :=
    (hlog_rpow.comp hnat_succ).congr fun m ↦ by simp [Function.comp_apply, Real.rpow_one]
  have h2 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) / (m : ℝ)) atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_nhds_zero_nat
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    field_simp [hm0]
  have h3 :
      Tendsto (fun m : ℕ ↦
        Real.log ((m : ℝ) + 1) / ((m : ℝ) + 1) * (((m : ℝ) + 1) / (m : ℝ)) / Real.log 2)
        atTop (nhds (0 * 1 / Real.log 2)) :=
    (h1.mul h2).div_const (Real.log 2)
  rw [zero_mul, zero_div] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m _
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [← Real.log_div_log]
  field_simp [hm1]

/-- **General-$r$ asymptotic lower bound** (`v2/lower_bound.tex` lines 40–49): for any
$\{\pm 1\}$-feasible pair $(\nu, \lambda)$ and any $r \ge 1$ with $r\lambda \le \nu$,
$H_2(\lambda / \nu) \ge \bigl(1 - r (1 - H_2(1 / r)) \lambda\bigr) / \nu$. -/
theorem qaryEntropyBase_lower_bound_of_isPmOneFeasiblePair {ν μ r : ℝ}
    (hfeas : IsPmOneFeasiblePair (ν, μ)) (hr : 1 ≤ r) (hrμ : r * μ ≤ ν) :
    (1 - r * (1 - Real.qaryEntropyBase 2 (1 / r)) * μ) / ν ≤ Real.qaryEntropyBase 2 (μ / ν) := by
  have hν1 : 1 ≤ ν := hfeas.one_le_fst_and_nonneg_snd.1
  have hμ0 : 0 ≤ μ := hfeas.one_le_fst_and_nonneg_snd.2
  have hν_pos : 0 < ν := by linarith
  have hμν : μ ≤ ν := by nlinarith
  rw [isPmOneFeasiblePair_def, isFeasiblePair_def] at hfeas
  rcases hfeas with ⟨k, n, ℓ, hk, hP, hlim⟩
  rw [Prod.tendsto_iff] at hlim
  rcases hlim with ⟨hlim_n, hlim_ℓ⟩
  let ℓ' : ℕ → ℕ := fun i ↦ min (ℓ i) (n i)
  let t : ℕ → ℕ := fun i ↦ min ⌊r * (ℓ' i : ℝ)⌋₊ (n i)
  have hev_params : ∀ᶠ i : ℕ in atTop,
      1 ≤ k i ∧ 1 ≤ ℓ' i ∧ ℓ' i ≤ t i ∧ t i ≤ n i ∧ 1 ≤ t i ∧ 1 ≤ n i := by
    filter_upwards [eventually_ge_atTop 1] with i hi
    obtain ⟨Pi⟩ := hP i
    have hki : 1 ≤ k i := hi.trans (StrictMono.id_le hk i)
    have hkn : k i ≤ n i := PmOneProtocol.le_len Pi
    let Pi' : PmOneProtocol (k i) (n i) (ℓ' i) := Pi.monoAccess_min_len
    have hℓ1 : 1 ≤ ℓ' i := PmOneProtocol.one_le_access_of_pos Pi' hki
    have hℓn : ℓ' i ≤ n i := min_le_right _ _
    have hℓ_floor : ℓ' i ≤ ⌊r * (ℓ' i : ℝ)⌋₊ :=
      Nat.le_floor (le_mul_of_one_le_left (Nat.cast_nonneg _) hr)
    have hℓt : ℓ' i ≤ t i := le_min hℓ_floor hℓn
    have htn : t i ≤ n i := min_le_right _ _
    exact ⟨hki, hℓ1, hℓt, htn, hℓ1.trans hℓt, hki.trans hkn⟩
  have hlim_ℓ' : Tendsto (fun i ↦ (ℓ' i : ℝ) / (k i : ℝ)) atTop (nhds μ) := by
    have hmin : min μ ν = μ := min_eq_left hμν
    have h1 : Tendsto (fun i ↦ min ((ℓ i : ℝ) / (k i : ℝ)) ((n i : ℝ) / (k i : ℝ)))
        atTop (nhds (min μ ν)) :=
      hlim_ℓ.min hlim_n
    rw [hmin] at h1
    refine h1.congr fun i ↦ ?_
    dsimp [ℓ']
    rw [min_div_div_right (by positivity : (0 : ℝ) ≤ (k i : ℝ)), Nat.cast_min]
  have hlim_floor :
      Tendsto (fun i ↦ (⌊r * (ℓ' i : ℝ)⌋₊ : ℝ) / (k i : ℝ)) atTop (nhds (r * μ)) := by
    have hhi : Tendsto (fun i ↦ r * ((ℓ' i : ℝ) / (k i : ℝ))) atTop (nhds (r * μ)) :=
      tendsto_const_nhds.mul hlim_ℓ'
    have hinv : Tendsto (fun i : ℕ ↦ (1 : ℝ) / (k i : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hk.tendsto_atTop)
    have hlo : Tendsto (fun i ↦ r * ((ℓ' i : ℝ) / (k i : ℝ)) - 1 / (k i : ℝ))
        atTop (nhds (r * μ)) := by
      simpa using hhi.sub hinv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [hev_params] with i ⟨hki, _, _, _, _, _⟩
      have hk_pos : (0 : ℝ) < (k i : ℝ) := by positivity
      have hlt : r * (ℓ' i : ℝ) - 1 < (⌊r * (ℓ' i : ℝ)⌋₊ : ℝ) :=
        Nat.sub_one_lt_floor _
      have hdiv := div_le_div_of_nonneg_right hlt.le hk_pos.le
      rwa [sub_div, mul_div_assoc] at hdiv
    · filter_upwards [hev_params] with i ⟨hki, _, _, _, _, _⟩
      have hk_pos : (0 : ℝ) < (k i : ℝ) := by positivity
      have hle : (⌊r * (ℓ' i : ℝ)⌋₊ : ℝ) ≤ r * (ℓ' i : ℝ) :=
        Nat.floor_le (by positivity)
      have hdiv := div_le_div_of_nonneg_right hle hk_pos.le
      rwa [mul_div_assoc] at hdiv
  have hlim_t : Tendsto (fun i ↦ (t i : ℝ) / (k i : ℝ)) atTop (nhds (r * μ)) := by
    have hmin : min (r * μ) ν = r * μ := min_eq_left hrμ
    have h1 : Tendsto
        (fun i ↦ min ((⌊r * (ℓ' i : ℝ)⌋₊ : ℝ) / (k i : ℝ)) ((n i : ℝ) / (k i : ℝ)))
        atTop (nhds (min (r * μ) ν)) :=
      hlim_floor.min hlim_n
    rw [hmin] at h1
    refine h1.congr fun i ↦ ?_
    have ht_eq : (t i : ℝ) = min (⌊r * (ℓ' i : ℝ)⌋₊ : ℝ) (n i : ℝ) :=
      Nat.cast_min ⌊r * (ℓ' i : ℝ)⌋₊ (n i)
    rw [ht_eq, min_div_div_right (by positivity : (0 : ℝ) ≤ (k i : ℝ))]
  have hlim_mid :
      Tendsto
        (fun i ↦ ((t i : ℝ) / (k i : ℝ)) *
          (1 - Real.qaryEntropyBase 2 ((ℓ' i : ℝ) / (t i : ℝ))))
        atTop (nhds (r * μ * (1 - Real.qaryEntropyBase 2 (1 / r)))) := by
    by_cases hμ_zero : μ = 0
    · subst hμ_zero
      simp only [mul_zero, zero_mul] at hlim_t ⊢
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_t ?_ ?_
      · filter_upwards [hev_params] with i ⟨hki, _, hℓt, _, ht1, _⟩
        have h0 : 0 ≤ (ℓ' i : ℝ) / (t i : ℝ) := by positivity
        have h1 : (ℓ' i : ℝ) / (t i : ℝ) ≤ 1 :=
          (div_le_one (by positivity : (0 : ℝ) < (t i : ℝ))).mpr (by exact_mod_cast hℓt)
        have hH1 : Real.qaryEntropyBase 2 ((ℓ' i : ℝ) / (t i : ℝ)) ≤ 1 :=
          Real.qaryEntropyBase_le_one (q := 2) (by decide) h0 h1
        exact mul_nonneg (by positivity) (sub_nonneg.mpr hH1)
      · filter_upwards [hev_params] with i ⟨hki, _, hℓt, _, ht1, _⟩
        have h0 : 0 ≤ (ℓ' i : ℝ) / (t i : ℝ) := by positivity
        have h1 : (ℓ' i : ℝ) / (t i : ℝ) ≤ 1 :=
          (div_le_one (by positivity : (0 : ℝ) < (t i : ℝ))).mpr (by exact_mod_cast hℓt)
        have hH0 : 0 ≤ Real.qaryEntropyBase 2 ((ℓ' i : ℝ) / (t i : ℝ)) :=
          Real.qaryEntropyBase_nonneg 2 h0 h1
        exact mul_le_of_le_one_right (by positivity) (by linarith)
    · have hμ_pos : 0 < μ := lt_of_le_of_ne hμ0 (Ne.symm hμ_zero)
      have hrμ_pos : 0 < r * μ := mul_pos (by linarith) hμ_pos
      have hlim_ℓt : Tendsto (fun i ↦ (ℓ' i : ℝ) / (t i : ℝ)) atTop (nhds (1 / r)) := by
        have hquot := hlim_ℓ'.div hlim_t hrμ_pos.ne'
        have hEq : μ / (r * μ) = 1 / r := by field_simp [hμ_pos.ne']
        rw [hEq] at hquot
        refine hquot.congr' ?_
        filter_upwards [hev_params] with i ⟨hki, _, _, _, _, _⟩
        have hk_ne : (k i : ℝ) ≠ 0 := by positivity
        dsimp
        field_simp [hk_ne]
      exact hlim_t.mul
        (tendsto_const_nhds.sub
          (((Real.qaryEntropyBase_continuous 2).tendsto (1 / r)).comp hlim_ℓt))
  have hn_atTop : Tendsto n atTop atTop := by
    refine tendsto_atTop_mono (fun i ↦ ?_) hk.tendsto_atTop
    obtain ⟨Pi⟩ := hP i
    exact PmOneProtocol.le_len Pi
  have hlim_logn :
      Tendsto (fun i ↦ Real.logb 2 (n i + 1 : ℝ) / (k i : ℝ)) atTop (nhds 0) := by
    have h1 := (tendsto_logb_two_add_one_div_atTop.comp hn_atTop).mul hlim_n
    rw [zero_mul] at h1
    refine h1.congr' ?_
    filter_upwards [hev_params] with i ⟨_, _, _, _, _, hni⟩
    dsimp [Function.comp_apply]
    have hn_ne : (n i : ℝ) ≠ 0 := by positivity
    field_simp [hn_ne]
  have hlim_ℓn : Tendsto (fun i ↦ (ℓ' i : ℝ) / (n i : ℝ)) atTop (nhds (μ / ν)) := by
    have hquot := hlim_ℓ'.div hlim_n hν_pos.ne'
    refine hquot.congr' ?_
    filter_upwards [hev_params] with i ⟨hki, _, _, _, _, _⟩
    have hk_ne : (k i : ℝ) ≠ 0 := by positivity
    dsimp
    field_simp [hk_ne]
  have hlim_rhs :
      Tendsto
        (fun i ↦
          ((n i : ℝ) / (k i : ℝ)) * Real.qaryEntropyBase 2 ((ℓ' i : ℝ) / (n i : ℝ)) +
            ((t i : ℝ) / (k i : ℝ)) * (1 - Real.qaryEntropyBase 2 ((ℓ' i : ℝ) / (t i : ℝ))) +
            2 * (Real.logb 2 (n i + 1 : ℝ) / (k i : ℝ)))
        atTop (nhds (ν * Real.qaryEntropyBase 2 (μ / ν) +
          r * μ * (1 - Real.qaryEntropyBase 2 (1 / r)))) := by
    have hA :
        Tendsto
          (fun i ↦ ((n i : ℝ) / (k i : ℝ)) * Real.qaryEntropyBase 2 ((ℓ' i : ℝ) / (n i : ℝ)))
          atTop (nhds (ν * Real.qaryEntropyBase 2 (μ / ν))) :=
      hlim_n.mul (((Real.qaryEntropyBase_continuous 2).tendsto (μ / ν)).comp hlim_ℓn)
    have hC :
        Tendsto (fun i ↦ 2 * (Real.logb 2 (n i + 1 : ℝ) / (k i : ℝ))) atTop (nhds (2 * 0)) :=
      tendsto_const_nhds.mul hlim_logn
    rw [mul_zero] at hC
    simpa using (hA.add hlim_mid).add hC
  have hineq :
      1 ≤ ν * Real.qaryEntropyBase 2 (μ / ν) + r * μ * (1 - Real.qaryEntropyBase 2 (1 / r)) := by
    refine ge_of_tendsto hlim_rhs ?_
    filter_upwards [hev_params] with i ⟨hki, _, hℓt, htn, ht1, hn1⟩
    obtain ⟨Pi⟩ := hP i
    let Pi' : PmOneProtocol (k i) (n i) (ℓ' i) := Pi.monoAccess_min_len
    have hk_pos : (0 : ℝ) < (k i : ℝ) := by positivity
    have hbase :=
      one_le_logb_add_log_choose_add_logb_choose_sub_logb_choose_add_div Pi' hki hℓt htn
    have hub_n :
        Real.logb 2 ((n i).choose (ℓ' i) : ℝ) ≤
          (n i : ℝ) * Real.qaryEntropyBase 2 ((ℓ' i : ℝ) / (n i : ℝ)) := by
      rw [qaryEntropyBase_two_eq_binEntropy_div]
      exact Real.logb_two_choose_le_mul_binEntropy hn1 (hℓt.trans htn)
    have hlb_t :
        (t i : ℝ) * Real.qaryEntropyBase 2 ((ℓ' i : ℝ) / (t i : ℝ)) -
            Real.logb 2 (t i + 1 : ℝ) ≤
          Real.logb 2 ((t i).choose (ℓ' i) : ℝ) := by
      rw [qaryEntropyBase_two_eq_binEntropy_div]
      exact Real.mul_binEntropy_sub_logb_le_logb_two_choose ht1 hℓt
    have hlog_tl_le :
        Real.logb 2 (1 + Real.log ((t i).choose (ℓ' i) : ℝ)) ≤ Real.logb 2 (n i + 1 : ℝ) := by
      have htl_pos : (0 : ℝ) < ((t i).choose (ℓ' i) : ℝ) := by
        exact_mod_cast Nat.choose_pos hℓt
      have htl_ge_one : (1 : ℝ) ≤ ((t i).choose (ℓ' i) : ℝ) := by
        exact_mod_cast Nat.choose_pos hℓt
      have hlog2_le_one : Real.log 2 ≤ 1 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by
          have := Real.add_one_le_exp (1 : ℝ)
          linarith
        calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2e
          _ = 1 := Real.log_exp 1
      have hln_le : Real.log ((t i).choose (ℓ' i) : ℝ) ≤ (n i : ℝ) := by
        have h1 := Real.choose_le_exp_mul_binEntropy ht1 hℓt
        have h2 := (Real.log_le_log htl_pos h1).trans_eq (Real.log_exp _)
        have h3 : Real.binEntropy ((ℓ' i : ℝ) / (t i : ℝ)) ≤ 1 :=
          Real.binEntropy_le_log_two.trans hlog2_le_one
        have h4 : (t i : ℝ) * Real.binEntropy ((ℓ' i : ℝ) / (t i : ℝ)) ≤ (t i : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
        have h5 : (t i : ℝ) ≤ (n i : ℝ) := by exact_mod_cast htn
        linarith
      exact Real.logb_le_logb_of_le (by norm_num)
        (by linarith [Real.log_nonneg htl_ge_one]) (by linarith)
    have hlog_tn_le : Real.logb 2 (t i + 1 : ℝ) ≤ Real.logb 2 (n i + 1 : ℝ) := by
      have htn' : (t i : ℝ) ≤ (n i : ℝ) := by exact_mod_cast htn
      exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
    have hnum :
        Real.logb 2 (1 + Real.log ((t i).choose (ℓ' i) : ℝ)) +
            Real.logb 2 ((n i).choose (ℓ' i) : ℝ) -
            Real.logb 2 ((t i).choose (ℓ' i) : ℝ) + (t i : ℝ) ≤
          (n i : ℝ) * Real.qaryEntropyBase 2 ((ℓ' i : ℝ) / (n i : ℝ)) +
            (t i : ℝ) * (1 - Real.qaryEntropyBase 2 ((ℓ' i : ℝ) / (t i : ℝ))) +
            2 * Real.logb 2 (n i + 1 : ℝ) := by
      linarith
    calc (1 : ℝ)
        ≤ (Real.logb 2 (1 + Real.log ((t i).choose (ℓ' i) : ℝ)) +
            Real.logb 2 ((n i).choose (ℓ' i) : ℝ) -
            Real.logb 2 ((t i).choose (ℓ' i) : ℝ) + (t i : ℝ)) / (k i : ℝ) := hbase
      _ ≤ ((n i : ℝ) * Real.qaryEntropyBase 2 ((ℓ' i : ℝ) / (n i : ℝ)) +
            (t i : ℝ) * (1 - Real.qaryEntropyBase 2 ((ℓ' i : ℝ) / (t i : ℝ))) +
            2 * Real.logb 2 (n i + 1 : ℝ)) / (k i : ℝ) :=
          div_le_div_of_nonneg_right hnum hk_pos.le
      _ = ((n i : ℝ) / (k i : ℝ)) * Real.qaryEntropyBase 2 ((ℓ' i : ℝ) / (n i : ℝ)) +
            ((t i : ℝ) / (k i : ℝ)) * (1 - Real.qaryEntropyBase 2 ((ℓ' i : ℝ) / (t i : ℝ))) +
            2 * (Real.logb 2 (n i + 1 : ℝ) / (k i : ℝ)) := by
          ring
  exact (div_le_iff₀' hν_pos).mpr (by linarith)

/-- **Corollary 1**: a $\{\pm 1\}$-feasible pair $(\nu, \lambda)$ with
$\lambda \le 1 / 2$ must satisfy $H_2(\lambda / \nu) \ge 1 / \nu$. -/
theorem one_div_le_qaryEntropyBase_of_isPmOneFeasiblePair {ν μ : ℝ}
    (hfeas : IsPmOneFeasiblePair (ν, μ)) (hμ : μ ≤ 1 / 2) :
    1 / ν ≤ Real.qaryEntropyBase 2 (μ / ν) := by
  have hν1 : 1 ≤ ν := hfeas.one_le_fst_and_nonneg_snd.1
  have hgen := qaryEntropyBase_lower_bound_of_isPmOneFeasiblePair hfeas
    (r := 2) (by norm_num) (by linarith)
  rw [Real.qaryEntropyBase_two_half] at hgen
  simpa using hgen

/-- For the trivial parity-check feasible pair $(\nu, \lambda) = (1, 1 / 2)$
(`isPmOneFeasiblePair_one_half`), Corollary 1 holds with exact equality
$H_2(\lambda / \nu) = 1 / \nu = 1$ (`v2/lower_bound.tex` line 56). -/
theorem qaryEntropyBase_trivial_feasible_pair :
    IsPmOneFeasiblePair (1, 1 / 2) ∧
      Real.qaryEntropyBase 2 ((1 / 2 : ℝ) / 1) = 1 / (1 : ℝ) :=
  ⟨isPmOneFeasiblePair_one_half, by
    simpa only [div_one] using Real.qaryEntropyBase_two_half⟩

end Papers.arxiv_2508_00183
