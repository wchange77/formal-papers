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

public import PaperLib.InformationTheory.Coding.SpherePacking
public import Papers.arxiv_2508_00183.Formulation

import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.Order.Field

/-!
# Trivial Parity-Check Protocol and Covering-Code Block Constructions

This module formalizes the explicit exact $\{\pm 1\}$-protocol constructions from Section II.B.1
(`v2/formulation.tex`) and Footnote 3 (`v2/lower_bound.tex`) of
Ching-Fang Li and Mary Wootters, *Improved Bounds on Access-Redundancy Tradeoffs in Quantized
Linear Computations* (`arXiv:2508.00183v1`):

1. **The trivial parity-check protocol**:
   - Encoding matrix $\mathbf{D} = (\mathbf{I}_k \mid \mathbf{1}_k) \in
     \mathbb{R}^{k \times (k + 1)}$ and decoding matrix querying the parity-check node together
     with at most $k / 2$ systematic nodes (`trivialParityProtocol`), achieving the
     $\{\pm 1\}$-feasible pair $(1, 1 / 2)$ (`isPmOneFeasiblePair_one_half`).
2. **Covering-code block constructions of Ramkumar–Raviv–Tamo**:
   - Covering codes $\mathcal{C} \subseteq \{\pm 1\}^{k_0}$ of covering radius $r$
     (`IsSignCoveringCode`, `signCoveringRadius`, `signCoveringRadius_eq_sInf`) and antipodal
     representative sets $\hat{\mathcal{C}} \subseteq \mathcal{C}$ (`IsAntipodalSelector`),
     including the half-size identity $\lvert\mathcal{C}\rvert = 2 \lvert\hat{\mathcal{C}}\rvert$
     and the $k_0 / 2$ covering-radius bound for complement-closed codes.
   - Systematic covering-code block protocol $\mathbf{M} = (\mathbf{I}_{k_0} \mid \mathbf{B})$
     with parameters $(k_0, k_0 + \hat{c}, r + 1)$ (`systematicCoveringProtocol`), proving
     [1, Theorem 2] that $((k_0 + \hat{c}) / k_0, (r + 1) / k_0)$ is $\{\pm 1\}$-feasible
     (`isPmOneFeasiblePair_systematicCovering`,
     `isPmOneFeasiblePair_systematicCovering_signCoveringRadius`).
   - Non-systematic full-cube block protocol $\mathbf{M} = \mathbf{B}$ with parameters
     $(k_0, 2^{k_0 - 1}, 1)$ (`nonSystematicFullProtocol`), proving that
     $(2^{k_0 - 1} / k_0, 1 / k_0)$ is $\{\pm 1\}$-feasible
     (`isPmOneFeasiblePair_nonSystematicFull`).

## Main declarations

- `Papers.arxiv_2508_00183.trivialParityEncoding`,
  `Papers.arxiv_2508_00183.trivialParityDecoding`,
  `Papers.arxiv_2508_00183.trivialParityProtocol`,
  `Papers.arxiv_2508_00183.isPmOneFeasiblePair_one_half`
- `Papers.arxiv_2508_00183.IsSignCoveringCode`,
  `Papers.arxiv_2508_00183.signCoveringRadius`,
  `Papers.arxiv_2508_00183.signCoveringRadius_eq_sInf`,
  `Papers.arxiv_2508_00183.IsAntipodalSelector`,
  `Papers.arxiv_2508_00183.IsAntipodalSelector.two_mul_card_eq`,
  `Papers.arxiv_2508_00183.isSignCoveringCode_half_of_compl_closed`,
  `Papers.arxiv_2508_00183.two_mul_signCoveringRadius_le`
- `Papers.arxiv_2508_00183.systematicCoveringEncoding`,
  `Papers.arxiv_2508_00183.chooseSignedCodeword`,
  `Papers.arxiv_2508_00183.systematicCoveringDecoding`,
  `Papers.arxiv_2508_00183.systematicCoveringProtocol`,
  `Papers.arxiv_2508_00183.isPmOneFeasiblePair_systematicCovering`,
  `Papers.arxiv_2508_00183.isPmOneFeasiblePair_systematicCovering_signCoveringRadius`
- `Papers.arxiv_2508_00183.fullAntipodalHalfCube`,
  `Papers.arxiv_2508_00183.nonSystematicFullProtocol`,
  `Papers.arxiv_2508_00183.isPmOneFeasiblePair_nonSystematicFull`

## Source correspondence

- `v2/formulation.tex`:
  - `\label{subsubsec:construct}` (lines 35–51): `IsSignCoveringCode`, `signCoveringRadius`,
    `IsAntipodalSelector`, `systematicCoveringProtocol`,
    `isPmOneFeasiblePair_systematicCovering`,
    `isPmOneFeasiblePair_systematicCovering_signCoveringRadius`,
    `nonSystematicFullProtocol`, `isPmOneFeasiblePair_nonSystematicFull`.
- `v2/lower_bound.tex`:
  - Footnote 3 (line 50): `trivialParityProtocol`, `isPmOneFeasiblePair_one_half`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_00183

open Filter Finset Function Matrix Set
open scoped Matrix Topology

/-! ### 1. The trivial parity-check protocol achieving $(\nu, \lambda) = (1, 1 / 2)$ -/

/-- Encoding matrix $\mathbf{D} = (\mathbf{I}_k \mid \mathbf{1}_k) \in
\mathbb{R}^{k \times (k + 1)}$ of the trivial parity-check construction (Footnote 3 of
`v2/lower_bound.tex`), storing each $x_i$ together with one parity-check node
$\sum_{i=1}^k x_i$. -/
def trivialParityEncoding (k : ℕ) : Matrix (Fin k) (Fin (k + 1)) ℝ :=
  Matrix.of fun i j ↦
    if j.1 < k then
      if i.1 = j.1 then 1 else 0
    else 1

theorem trivialParityEncoding_def (k : ℕ) :
    trivialParityEncoding k =
      Matrix.of fun i j ↦ if j.1 < k then if i.1 = j.1 then 1 else 0 else 1 := by rfl

@[simp, grind =]
theorem trivialParityEncoding_apply (k : ℕ) (i : Fin k) (j : Fin (k + 1)) :
    trivialParityEncoding k i j = if j.1 < k then if i.1 = j.1 then 1 else 0 else 1 := by rfl

/-- Decoding matrix $\mathbf{A} \in \mathbb{R}^{(k + 1) \times 2^k}$ of the trivial parity-check
construction: for each $\mathbf{w} \in \{\pm 1\}^k$, let $P = \{i \mid w_i = 1\}$ and
$N = \{i \mid w_i = -1\}$. If $\lvert P\rvert \le k / 2$, query the parity check with weight $-1$
and each $i \in P$ with weight $+2$; otherwise $\lvert N\rvert \le k / 2$, so query the parity
check with weight $+1$ and each $i \in N$ with weight $-2$. -/
noncomputable def trivialParityDecoding (k : ℕ) :
    Matrix (Fin (k + 1)) (Fin k → pmOneAlphabet) ℝ :=
  Matrix.of fun j w ↦
    let posCount := (Finset.univ.filter fun i : Fin k ↦ (w i : ℝ) = 1).card
    if posCount ≤ k / 2 then
      if h : j.1 < k then
        if (w ⟨j.1, h⟩ : ℝ) = 1 then 2 else 0
      else -1
    else
      if h : j.1 < k then
        if (w ⟨j.1, h⟩ : ℝ) = -1 then -2 else 0
      else 1

/-- The trivial parity-check construction is a $\{\pm 1\}$-protocol with parameters
$(k, k + 1, k / 2 + 1)$ (Footnote 3 of `v2/lower_bound.tex`). -/
noncomputable def trivialParityProtocol (k : ℕ) : PmOneProtocol k (k + 1) (k / 2 + 1) where
  encodingMatrix := trivialParityEncoding k
  decodingMatrix := trivialParityDecoding k
  mul_eq_targetMatrix := by
    ext i w
    simp only [Matrix.mul_apply, trivialParityEncoding, trivialParityDecoding, Matrix.of_apply,
      targetMatrix_apply, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.is_lt, ↓reduceIte,
      ↓reduceDIte, Fin.val_last, lt_self_iff_false, Fin.eta]
    have hdelta : ∀ (f : Fin k → ℝ),
        (∑ x : Fin k, (if i.1 = x.1 then (1 : ℝ) else 0) * f x) = f i := by
      intro f
      have hcongr : ∀ x : Fin k,
          (if i.1 = x.1 then (1 : ℝ) else 0) * f x = if x = i then f x else 0 := by
        intro x
        by_cases hx : x = i
        · subst hx
          simp
        · have hne : i.1 ≠ x.1 := fun hval ↦ hx (Fin.ext hval.symm)
          simp [hx, hne]
      simp_rw [hcongr]
      simp
    by_cases hpos : (Finset.univ.filter fun r : Fin k ↦ (w r : ℝ) = 1).card ≤ k / 2
    · simp only [hpos, ↓reduceIte, mul_neg, mul_one, hdelta]
      rcases mem_pmOneAlphabet_iff (w i : ℝ) |>.mp (w i).2 with hw | hw <;>
        norm_num [hw]
    · simp only [hpos, ↓reduceIte, mul_one, hdelta]
      rcases mem_pmOneAlphabet_iff (w i : ℝ) |>.mp (w i).2 with hw | hw <;>
        norm_num [hw]
  col_hammingNorm_le w := by
    classical
    let Spos : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ (w i : ℝ) = 1
    let Sneg : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ (w i : ℝ) = -1
    have hpart : Spos.card + Sneg.card = k := by
      have h := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin k))) (p := fun i : Fin k ↦ (w i : ℝ) = 1)
      have hEq : (Finset.univ.filter fun i : Fin k ↦ ¬((w i : ℝ) = 1)) = Sneg := by
        ext i
        simp only [Sneg, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases mem_pmOneAlphabet_iff (w i : ℝ) |>.mp (w i).2 with hw | hw <;>
          norm_num [hw]
      rw [hEq, Finset.card_univ, Fintype.card_fin] at h
      exact h
    by_cases hpos : Spos.card ≤ k / 2
    · have hsub : (Finset.univ.filter fun j : Fin (k + 1) ↦ trivialParityDecoding k j w ≠ 0) ⊆
          insert (Fin.last k) (Spos.map ⟨Fin.castSucc, Fin.castSucc_injective k⟩) := by
        intro j hj
        have hj' : trivialParityDecoding k j w ≠ 0 := (Finset.mem_filter.mp hj).2
        dsimp [trivialParityDecoding] at hj'
        have hpos' : (Finset.univ.filter fun i : Fin k ↦ (w i : ℝ) = 1).card ≤ k / 2 := hpos
        simp only [hpos', ↓reduceIte] at hj'
        by_cases hlt : j.1 < k
        · simp only [hlt, ↓reduceDIte] at hj'
          have hw1 : (w ⟨j.1, hlt⟩ : ℝ) = 1 := by
            by_contra hne
            simp [hne] at hj'
          refine Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨j.1, hlt⟩, ?_, ?_⟩)
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1⟩
          · ext
            rfl
        · have hj2 := j.2
          have hlast : j = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
          exact hlast ▸ Finset.mem_insert_self _ _
      calc hammingNorm (fun j ↦ trivialParityDecoding k j w)
          ≤ (insert (Fin.last k) (Spos.map ⟨Fin.castSucc, Fin.castSucc_injective k⟩)).card :=
            Finset.card_le_card hsub
        _ ≤ (Spos.map ⟨Fin.castSucc, Fin.castSucc_injective k⟩).card + 1 :=
            Finset.card_insert_le _ _
        _ = Spos.card + 1 := by rw [Finset.card_map]
        _ ≤ k / 2 + 1 := Nat.add_le_add_right hpos 1
    · have hneg : Sneg.card ≤ k / 2 := by omega
      have hsub : (Finset.univ.filter fun j : Fin (k + 1) ↦ trivialParityDecoding k j w ≠ 0) ⊆
          insert (Fin.last k) (Sneg.map ⟨Fin.castSucc, Fin.castSucc_injective k⟩) := by
        intro j hj
        have hj' : trivialParityDecoding k j w ≠ 0 := (Finset.mem_filter.mp hj).2
        dsimp [trivialParityDecoding] at hj'
        have hpos' : ¬((Finset.univ.filter fun i : Fin k ↦ (w i : ℝ) = 1).card ≤ k / 2) := hpos
        simp only [hpos', ↓reduceIte] at hj'
        by_cases hlt : j.1 < k
        · simp only [hlt, ↓reduceDIte] at hj'
          have hw1 : (w ⟨j.1, hlt⟩ : ℝ) = -1 := by
            by_contra hne
            simp [hne] at hj'
          refine Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨j.1, hlt⟩, ?_, ?_⟩)
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1⟩
          · ext
            rfl
        · have hj2 := j.2
          have hlast : j = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
          exact hlast ▸ Finset.mem_insert_self _ _
      calc hammingNorm (fun j ↦ trivialParityDecoding k j w)
          ≤ (insert (Fin.last k) (Sneg.map ⟨Fin.castSucc, Fin.castSucc_injective k⟩)).card :=
            Finset.card_le_card hsub
        _ ≤ (Sneg.map ⟨Fin.castSucc, Fin.castSucc_injective k⟩).card + 1 :=
            Finset.card_insert_le _ _
        _ = Sneg.card + 1 := by rw [Finset.card_map]
        _ ≤ k / 2 + 1 := Nat.add_le_add_right hneg 1

/-- The trivial parity-check protocol achieves the $\{\pm 1\}$-feasible pair $(1, 1 / 2)$
(Footnote 3 of `v2/lower_bound.tex`). -/
theorem isPmOneFeasiblePair_one_half : IsPmOneFeasiblePair (1, 1 / 2) := by
  rw [isPmOneFeasiblePair_def, isFeasiblePair_def]
  refine ⟨fun i ↦ 2 * (i + 1), fun i ↦ 2 * (i + 1) + 1, fun i ↦ (2 * (i + 1)) / 2 + 1,
    ?_, fun i ↦ ⟨trivialParityProtocol (2 * (i + 1))⟩, ?_⟩
  · intro a b hab
    dsimp
    omega
  · rw [Prod.tendsto_iff]
    have hinv : Tendsto (fun i : ℕ ↦ (1 : ℝ) / ((2 * (i + 1) : ℕ) : ℝ)) atTop (nhds 0) := by
      have h1 : Tendsto (fun i : ℕ ↦ ((i + 1 : ℕ) : ℝ) * 2) atTop atTop :=
        Tendsto.atTop_mul_const (by norm_num : (0 : ℝ) < 2)
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
      have h2 : Tendsto (fun i : ℕ ↦ ((2 * (i + 1) : ℕ) : ℝ)) atTop atTop :=
        h1.congr fun i ↦ by push_cast; ring
      exact tendsto_const_nhds.div_atTop h2
    constructor
    · have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add hinv
      rw [add_zero] at h1
      refine h1.congr fun i ↦ ?_
      dsimp
      have hk : ((2 * (i + 1) : ℕ) : ℝ) ≠ 0 := by positivity
      rw [Nat.cast_add, Nat.cast_one, add_div, div_self hk]
    · have h2 := (tendsto_const_nhds (x := (1 / 2 : ℝ))).add hinv
      rw [add_zero] at h2
      refine h2.congr fun i ↦ ?_
      dsimp
      have hdiv : (2 * (i + 1)) / 2 = i + 1 := Nat.mul_div_right (i + 1) (by decide)
      have hi : (i : ℝ) + 1 ≠ 0 := by positivity
      rw [hdiv, Nat.cast_add, Nat.cast_one, add_div]
      congr 1
      push_cast
      field_simp [hi]

/-! ### 2. Covering-code block constructions -/

/-- A code $\mathcal{C} \subseteq \{\pm 1\}^{k_0}$ is a covering code of covering radius at most
$r$ if $\bigcup_{\mathbf{c} \in \mathcal{C}} B(\mathbf{c}, r) =
\{\pm 1\}^{k_0}$. -/
def IsSignCoveringCode {k₀ : ℕ} (C : Finset (Fin k₀ → pmOneAlphabet)) (r : ℕ) : Prop :=
  ∀ w : Fin k₀ → pmOneAlphabet, ∃ c ∈ C, hammingDist w c ≤ r

theorem isSignCoveringCode_def {k₀ : ℕ} (C : Finset (Fin k₀ → pmOneAlphabet)) (r : ℕ) :
    IsSignCoveringCode C r ↔ ∀ w : Fin k₀ → pmOneAlphabet, ∃ c ∈ C, hammingDist w c ≤ r :=
  Iff.rfl

/-- Equivalence between `IsSignCoveringCode C r` and the Hamming-ball union identity
$\bigcup_{\mathbf{c} \in \mathcal{C}} B(\mathbf{c}, r) = \{\pm 1\}^{k_0}$. -/
theorem isSignCoveringCode_iff_biUnion_hammingBall_eq_univ {k₀ : ℕ}
    (C : Finset (Fin k₀ → pmOneAlphabet)) (r : ℕ) :
    IsSignCoveringCode C r ↔ C.biUnion (fun c ↦ TauCeti.hammingBall c r) = Finset.univ := by
  simp [IsSignCoveringCode, Finset.eq_univ_iff_forall, TauCeti.mem_hammingBall, hammingDist_comm]

/-- The covering radius of a finite sign code $\mathcal{C} \subseteq \{\pm 1\}^{k_0}$, defined via
the canonical `TauCeti.coveringRadius`. -/
noncomputable def signCoveringRadius {k₀ : ℕ} (C : Finset (Fin k₀ → pmOneAlphabet)) : ℕ :=
  TauCeti.coveringRadius (C : Set (Fin k₀ → pmOneAlphabet))

theorem signCoveringRadius_def {k₀ : ℕ} (C : Finset (Fin k₀ → pmOneAlphabet)) :
    signCoveringRadius C = TauCeti.coveringRadius (C : Set (Fin k₀ → pmOneAlphabet)) := by rfl

/-- For a nonempty sign code $\mathcal{C} \subseteq \{\pm 1\}^{k_0}$,
`signCoveringRadius C ≤ r` holds if and only if `IsSignCoveringCode C r`. -/
theorem signCoveringRadius_le_iff {k₀ : ℕ} {C : Finset (Fin k₀ → pmOneAlphabet)}
    (hC : C.Nonempty) {r : ℕ} :
    signCoveringRadius C ≤ r ↔ IsSignCoveringCode C r := by
  rw [signCoveringRadius_def, TauCeti.coveringRadius_le_iff (Finset.coe_nonempty.mpr hC)]
  simp [isSignCoveringCode_def, TauCeti.mem_hammingBall, hammingDist_comm]

/-- Every nonempty sign code $\mathcal{C} \subseteq \{\pm 1\}^{k_0}$ is a covering code of radius
`signCoveringRadius C`. -/
theorem isSignCoveringCode_signCoveringRadius {k₀ : ℕ} {C : Finset (Fin k₀ → pmOneAlphabet)}
    (hC : C.Nonempty) : IsSignCoveringCode C (signCoveringRadius C) :=
  (signCoveringRadius_le_iff hC).mp le_rfl

/-- Characterization matching Eq. in `v2/formulation.tex` line 39: for a nonempty sign code
$\mathcal{C} \subseteq \{\pm 1\}^{k_0}$, `signCoveringRadius C` equals the minimum radius $r'$
such that $\bigcup_{\mathbf{c} \in \mathcal{C}} B(\mathbf{c}, r') = \{\pm 1\}^{k_0}$. -/
theorem signCoveringRadius_eq_sInf {k₀ : ℕ} {C : Finset (Fin k₀ → pmOneAlphabet)}
    (hC : C.Nonempty) :
    signCoveringRadius C =
      sInf { r' : ℕ | C.biUnion (fun c ↦ TauCeti.hammingBall c r') = Finset.univ } := by
  refine le_antisymm ?_ ?_
  · refine le_csInf ?_ ?_
    · refine ⟨signCoveringRadius C, ?_⟩
      exact (isSignCoveringCode_iff_biUnion_hammingBall_eq_univ C _).mp
        (isSignCoveringCode_signCoveringRadius hC)
    · intro r' hr'
      exact (signCoveringRadius_le_iff hC).mpr
        ((isSignCoveringCode_iff_biUnion_hammingBall_eq_univ C r').mpr hr')
  · refine Nat.sInf_le ?_
    exact (isSignCoveringCode_iff_biUnion_hammingBall_eq_univ C _).mp
      (isSignCoveringCode_signCoveringRadius hC)

/-- A sign code with positive covering radius `1 ≤ signCoveringRadius C` is nonempty. -/
theorem nonempty_of_one_le_signCoveringRadius {k₀ : ℕ} {C : Finset (Fin k₀ → pmOneAlphabet)}
    (hr : 1 ≤ signCoveringRadius C) : C.Nonempty := by
  by_contra hEmpty
  rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
  subst hEmpty
  have h0 : signCoveringRadius (∅ : Finset (Fin k₀ → pmOneAlphabet)) = 0 := by
    simp [signCoveringRadius]
  omega

/-- A subset $\hat{\mathcal{C}} \subseteq \mathcal{C}$ is an antipodal representative subcode
(`v2/formulation.tex` line 41) if for every $\mathbf{c} \in \mathcal{C}$ at least one of
$\pm\mathbf{c}$ lies in $\hat{\mathcal{C}}$ and $\hat{\mathcal{C}}$ never contains both
$\mathbf{c}$ and $-\mathbf{c}$. -/
def IsAntipodalSelector {k₀ : ℕ} (C C_hat : Finset (Fin k₀ → pmOneAlphabet)) : Prop :=
  C_hat ⊆ C ∧
    (∀ c ∈ C, c ∈ C_hat ∨ negSignVec c ∈ C_hat) ∧
    (∀ c ∈ C_hat, negSignVec c ∉ C_hat)

theorem isAntipodalSelector_def {k₀ : ℕ} (C C_hat : Finset (Fin k₀ → pmOneAlphabet)) :
    IsAntipodalSelector C C_hat ↔
      C_hat ⊆ C ∧
        (∀ c ∈ C, c ∈ C_hat ∨ negSignVec c ∈ C_hat) ∧
        (∀ c ∈ C_hat, negSignVec c ∉ C_hat) := Iff.rfl

/-- If $\mathcal{C} \subseteq \{\pm 1\}^{k_0}$ is closed under complement
($\mathbf{c} \in \mathcal{C} \iff -\mathbf{c} \in \mathcal{C}$) and $\hat{\mathcal{C}}$ is an
antipodal selector of $\mathcal{C}$, then
$\lvert\mathcal{C}\rvert = 2 \lvert\hat{\mathcal{C}}\rvert$ (`v2/formulation.tex` line 44). -/
theorem IsAntipodalSelector.two_mul_card_eq {k₀ : ℕ}
    {C C_hat : Finset (Fin k₀ → pmOneAlphabet)} (hA : IsAntipodalSelector C C_hat)
    (hCompl : ∀ c ∈ C, negSignVec c ∈ C) :
    2 * C_hat.card = C.card := by
  classical
  have hneg_inj : Function.Injective (negSignVec (k := k₀)) := fun u v huv ↦ by
    rw [← negSignVec_negSignVec u, huv, negSignVec_negSignVec]
  let negChat : Finset (Fin k₀ → pmOneAlphabet) :=
    C_hat.map ⟨negSignVec, hneg_inj⟩
  have hdisj : Disjoint C_hat negChat := by
    rw [Finset.disjoint_left]
    intro c hc hneg
    rcases Finset.mem_map.mp hneg with ⟨c', hc', rfl⟩
    exact hA.2.2 c' hc' hc
  have hunion : C_hat ∪ negChat = C := by
    ext c
    simp only [Finset.mem_union, negChat, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro (hc | ⟨c', hc', rfl⟩)
      · exact hA.1 hc
      · exact hCompl c' (hA.1 hc')
    · intro hc
      rcases hA.2.1 c hc with hc1 | hc2
      · exact Or.inl hc1
      · exact Or.inr ⟨negSignVec c, hc2, negSignVec_negSignVec c⟩
  rw [← hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, two_mul]

/-- Any nonempty code $\mathcal{C} \subseteq \{\pm 1\}^{k_0}$ closed under complement has covering
radius at most $k_0 / 2$. -/
theorem isSignCoveringCode_half_of_compl_closed {k₀ : ℕ}
    (C : Finset (Fin k₀ → pmOneAlphabet)) (hC : C.Nonempty)
    (hCompl : ∀ c ∈ C, negSignVec c ∈ C) :
    IsSignCoveringCode C (k₀ / 2) := by
  intro w
  rcases hC with ⟨c, hc⟩
  have hsum := hammingDist_add_hammingDist_negSignVec w c
  by_cases hle : hammingDist w c ≤ k₀ / 2
  · exact ⟨c, hc, hle⟩
  · refine ⟨negSignVec c, hCompl c hc, ?_⟩
    omega

/-- Every nonempty complement-closed sign code $\mathcal{C} \subseteq \{\pm 1\}^{k_0}$ has covering
radius satisfying `2 * signCoveringRadius C ≤ k₀`. -/
theorem two_mul_signCoveringRadius_le {k₀ : ℕ} {C : Finset (Fin k₀ → pmOneAlphabet)}
    (hC : C.Nonempty) (hCompl : ∀ c ∈ C, negSignVec c ∈ C) :
    2 * signCoveringRadius C ≤ k₀ := by
  have hle : signCoveringRadius C ≤ k₀ / 2 :=
    (signCoveringRadius_le_iff hC).mpr (isSignCoveringCode_half_of_compl_closed C hC hCompl)
  omega

section SystematicCoveringConstruction

variable {k₀ r : ℕ} {C C_hat : Finset (Fin k₀ → pmOneAlphabet)}

/-- Given an enumeration `e : Fin c_hat ≃ C_hat` of an antipodal representative code
$\hat{\mathcal{C}} \subseteq \mathcal{C}$, the systematic block encoding matrix
$\mathbf{M} = (\mathbf{I}_{k_0} \mid \mathbf{B}) \in \mathbb{R}^{k_0 \times (k_0 + \hat{c})}$
(`v2/formulation.tex` line 46). -/
def systematicCoveringEncoding {c_hat : ℕ} (e : Fin c_hat ≃ C_hat) :
    Matrix (Fin k₀) (Fin (k₀ + c_hat)) ℝ :=
  Matrix.of fun i j ↦
    if h : j.1 < k₀ then
      if i.1 = j.1 then 1 else 0
    else
      coeSignVec (e ⟨j.1 - k₀, by omega⟩).1 i

theorem systematicCoveringEncoding_def {c_hat : ℕ} (e : Fin c_hat ≃ C_hat) :
    systematicCoveringEncoding e =
      Matrix.of fun i j ↦
        if h : j.1 < k₀ then if i.1 = j.1 then 1 else 0
        else coeSignVec (e ⟨j.1 - k₀, by omega⟩).1 i := by rfl

@[simp, grind =]
theorem systematicCoveringEncoding_apply {c_hat : ℕ} (e : Fin c_hat ≃ C_hat)
    (i : Fin k₀) (j : Fin (k₀ + c_hat)) :
    systematicCoveringEncoding e i j =
      if h : j.1 < k₀ then if i.1 = j.1 then 1 else 0
      else coeSignVec (e ⟨j.1 - k₀, by omega⟩).1 i := by rfl

/-- For any $\mathbf{w} \in \{\pm 1\}^{k_0}$, chooses a representative codeword
$\mathbf{c}_0 \in \hat{\mathcal{C}}$ and sign $s \in \{\pm 1\}$ such that $s \mathbf{c}_0$ is
within Hamming distance $r$ of $\mathbf{w}$. -/
noncomputable def chooseSignedCodeword (hCov : IsSignCoveringCode C r)
    (hA : IsAntipodalSelector C C_hat) (w : Fin k₀ → pmOneAlphabet) :
    { p : C_hat × ℝ //
      (p.2 = 1 ∧ hammingDist w p.1.1 ≤ r) ∨
        (p.2 = -1 ∧ hammingDist w (negSignVec p.1.1) ≤ r) } := by
  classical
  let c := (hCov w).choose
  have hcC : c ∈ C := (hCov w).choose_spec.1
  have hdist : hammingDist w c ≤ r := (hCov w).choose_spec.2
  by_cases hc : c ∈ C_hat
  · exact ⟨(⟨c, hc⟩, 1), Or.inl ⟨rfl, hdist⟩⟩
  · have hneg : negSignVec c ∈ C_hat := (hA.2.1 c hcC).resolve_left hc
    refine ⟨(⟨negSignVec c, hneg⟩, -1), Or.inr ⟨rfl, ?_⟩⟩
    simpa [negSignVec_negSignVec] using hdist

/-- Decoding matrix for the systematic covering-code block protocol with parameters
$(k_0, k_0 + \hat{c}, r + 1)$ (`v2/formulation.tex` lines 46–48). -/
noncomputable def systematicCoveringDecoding {c_hat : ℕ} (e : Fin c_hat ≃ C_hat)
    (hCov : IsSignCoveringCode C r) (hA : IsAntipodalSelector C C_hat) :
    Matrix (Fin (k₀ + c_hat)) (Fin k₀ → pmOneAlphabet) ℝ :=
  Matrix.of fun j w ↦
    let sel := chooseSignedCodeword hCov hA w
    let c₀ := sel.1.1
    let sgn := sel.1.2
    if h : j.1 < k₀ then
      (w ⟨j.1, h⟩ : ℝ) - sgn * (c₀.1 ⟨j.1, h⟩ : ℝ)
    else
      if ⟨j.1 - k₀, by omega⟩ = e.symm c₀ then sgn else 0

/-- The single-block systematic covering-code protocol
$\mathbf{M} = (\mathbf{I}_{k_0} \mid \mathbf{B})$ is a $\{\pm 1\}$-protocol with parameters
$(k_0, k_0 + \hat{c}, r + 1)$ (`v2/formulation.tex` lines 46–48). -/
noncomputable def systematicCoveringProtocol {c_hat : ℕ} (e : Fin c_hat ≃ C_hat)
    (hCov : IsSignCoveringCode C r) (hA : IsAntipodalSelector C C_hat) :
    PmOneProtocol k₀ (k₀ + c_hat) (r + 1) where
  encodingMatrix := systematicCoveringEncoding e
  decodingMatrix := systematicCoveringDecoding e hCov hA
  mul_eq_targetMatrix := by
    ext i w
    let sel := chooseSignedCodeword hCov hA w
    let c₀ := sel.1.1
    let sgn := sel.1.2
    have hsplit : ∑ j : Fin (k₀ + c_hat),
        systematicCoveringEncoding e i j * systematicCoveringDecoding e hCov hA j w =
      (∑ j : Fin k₀,
        systematicCoveringEncoding e i (Fin.castAdd c_hat j) *
          systematicCoveringDecoding e hCov hA (Fin.castAdd c_hat j) w) +
      (∑ j : Fin c_hat,
        systematicCoveringEncoding e i (Fin.natAdd k₀ j) *
          systematicCoveringDecoding e hCov hA (Fin.natAdd k₀ j) w) :=
      Fin.sum_univ_add _
    rw [Matrix.mul_apply, hsplit]
    have hleft : ∑ j : Fin k₀,
        systematicCoveringEncoding e i (Fin.castAdd c_hat j) *
          systematicCoveringDecoding e hCov hA (Fin.castAdd c_hat j) w =
        (w i : ℝ) - sgn * (c₀.1 i : ℝ) := by
      have hterm : ∀ j : Fin k₀,
          systematicCoveringEncoding e i (Fin.castAdd c_hat j) *
            systematicCoveringDecoding e hCov hA (Fin.castAdd c_hat j) w =
          if j = i then (w j : ℝ) - sgn * (c₀.1 j : ℝ) else 0 := by
        intro j
        simp only [systematicCoveringEncoding, systematicCoveringDecoding, Matrix.of_apply,
          Fin.val_castAdd, Fin.is_lt, ↓reduceDIte, Fin.eta]
        by_cases hj : j = i
        · subst hj
          simp [c₀, sgn, sel]
        · have hne : i.1 ≠ j.1 := fun hval ↦ hj (Fin.ext hval.symm)
          simp [hj, hne]
      simp_rw [hterm]
      simp
    have hright : ∑ j : Fin c_hat,
        systematicCoveringEncoding e i (Fin.natAdd k₀ j) *
          systematicCoveringDecoding e hCov hA (Fin.natAdd k₀ j) w =
        sgn * (c₀.1 i : ℝ) := by
      have hterm : ∀ j : Fin c_hat,
          systematicCoveringEncoding e i (Fin.natAdd k₀ j) *
            systematicCoveringDecoding e hCov hA (Fin.natAdd k₀ j) w =
          if j = e.symm c₀ then (e j).1 i * sgn else 0 := by
        intro j
        have hnot : ¬((Fin.natAdd k₀ j).1 < k₀) := by simp [Fin.natAdd]
        have hsub : (⟨(Fin.natAdd k₀ j).1 - k₀, by omega⟩ : Fin c_hat) = j := by
          ext
          simp [Fin.natAdd]
        simp only [systematicCoveringEncoding, systematicCoveringDecoding, Matrix.of_apply,
          hnot, ↓reduceDIte, hsub, mul_ite, mul_zero]
        simp [c₀, sgn, sel, coeSignVec_apply]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq' Finset.univ (e.symm c₀)]
      simp [mul_comm]
    rw [hleft, hright, sub_add_cancel, targetMatrix_apply]
  col_hammingNorm_le w := by
    classical
    let sel := chooseSignedCodeword hCov hA w
    let c₀ := sel.1.1
    let sgn := sel.1.2
    let targetVec : Fin k₀ → pmOneAlphabet := if sgn = 1 then c₀.1 else negSignVec c₀.1
    have hdist_le : hammingDist w targetVec ≤ r := by
      rcases sel.2 with ⟨hs, hd⟩ | ⟨hs, hd⟩
      · simpa [targetVec, c₀, sgn, hs] using hd
      · have hne : sgn ≠ 1 := by dsimp [sgn]; linarith
        simpa [targetVec, c₀, sgn, hne] using hd
    let Sdiff : Finset (Fin k₀) := Finset.univ.filter fun i : Fin k₀ ↦ w i ≠ targetVec i
    have hSdiff_card : Sdiff.card ≤ r := by
      simpa [Sdiff, hammingDist] using hdist_le
    let codeNode : Fin (k₀ + c_hat) := Fin.natAdd k₀ (e.symm c₀)
    have hsub : (Finset.univ.filter fun j : Fin (k₀ + c_hat) ↦
        systematicCoveringDecoding e hCov hA j w ≠ 0) ⊆
        insert codeNode (Sdiff.map ⟨Fin.castAdd c_hat, Fin.castAdd_injective k₀ c_hat⟩) := by
      intro j hj
      have hj' : systematicCoveringDecoding e hCov hA j w ≠ 0 := (Finset.mem_filter.mp hj).2
      dsimp [systematicCoveringDecoding] at hj'
      by_cases hlt : j.1 < k₀
      · simp only [hlt, ↓reduceDIte] at hj'
        refine Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨j.1, hlt⟩, ?_, ?_⟩)
        · simp only [Sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
          intro hEq
          apply hj'
          rcases sel.2 with ⟨hs, _⟩ | ⟨hs, _⟩
          · have hs' : sgn = 1 := hs
            have htv : targetVec = c₀.1 := by simp [targetVec, hs']
            have hval : (w ⟨j.1, hlt⟩ : ℝ) = (c₀.1 ⟨j.1, hlt⟩ : ℝ) :=
              congrArg (fun a : pmOneAlphabet ↦ (a : ℝ)) (hEq.trans (congrFun htv _))
            change (w ⟨j.1, hlt⟩ : ℝ) - sgn * (c₀.1 ⟨j.1, hlt⟩ : ℝ) = 0
            rw [hs', one_mul, hval, sub_self]
          · have hs' : sgn = -1 := hs
            have hne : sgn ≠ 1 := by linarith
            have htv : targetVec = negSignVec c₀.1 := by simp [targetVec, hne]
            have hval : (w ⟨j.1, hlt⟩ : ℝ) = -(c₀.1 ⟨j.1, hlt⟩ : ℝ) := by
              have h1 := congrArg (fun a : pmOneAlphabet ↦ (a : ℝ)) (hEq.trans (congrFun htv _))
              have h2 : (negSignVec c₀.1 ⟨j.1, hlt⟩ : ℝ) = -(c₀.1 ⟨j.1, hlt⟩ : ℝ) :=
                coe_negSignVec_apply c₀.1 ⟨j.1, hlt⟩
              exact h1.trans h2
            change (w ⟨j.1, hlt⟩ : ℝ) - sgn * (c₀.1 ⟨j.1, hlt⟩ : ℝ) = 0
            rw [hs', hval]
            ring
        · ext
          rfl
      · simp only [hlt, ↓reduceDIte] at hj'
        have hidx : (⟨j.1 - k₀, by omega⟩ : Fin c_hat) = e.symm c₀ := by
          simp only [ite_eq_right_iff, Classical.not_imp] at hj'
          exact hj'.1
        have hjEq : j = codeNode := by
          ext
          have hval := congrArg Fin.val hidx
          dsimp [codeNode, Fin.natAdd] at hval ⊢
          omega
        exact hjEq ▸ Finset.mem_insert_self _ _
    calc hammingNorm (fun j ↦ systematicCoveringDecoding e hCov hA j w)
        ≤ (insert codeNode
            (Sdiff.map ⟨Fin.castAdd c_hat, Fin.castAdd_injective k₀ c_hat⟩)).card :=
          Finset.card_le_card hsub
      _ ≤ (Sdiff.map ⟨Fin.castAdd c_hat, Fin.castAdd_injective k₀ c_hat⟩).card + 1 :=
          Finset.card_insert_le _ _
      _ = Sdiff.card + 1 := by rw [Finset.card_map]
      _ ≤ r + 1 := Nat.add_le_add_right hSdiff_card 1

/-- Theorem 2 of Ramkumar–Raviv–Tamo (`v2/formulation.tex` line 44): given a covering code
$\mathcal{C} \subseteq \{\pm 1\}^{k_0}$ of covering radius $r$ and an antipodal selector
$\hat{\mathcal{C}} \subseteq \mathcal{C}$ of cardinality $\hat{c} = \lvert\hat{\mathcal{C}}\rvert$,
the pair $((k_0 + \hat{c}) / k_0, (r + 1) / k_0)$ is $\{\pm 1\}$-feasible. -/
theorem isPmOneFeasiblePair_systematicCovering (hk₀ : 1 ≤ k₀)
    (hCov : IsSignCoveringCode C r) (hA : IsAntipodalSelector C C_hat) :
    IsPmOneFeasiblePair (((k₀ + C_hat.card : ℕ) : ℝ) / k₀, ((r + 1 : ℕ) : ℝ) / k₀) := by
  have e : Fin C_hat.card ≃ C_hat :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe C_hat)).symm
  rw [isPmOneFeasiblePair_def]
  exact (systematicCoveringProtocol e hCov hA).isFeasiblePair_of_protocol hk₀

/-- Canonical covering-radius form of Theorem 2 of Ramkumar–Raviv–Tamo (`v2/formulation.tex`
lines 38–44): for any nonempty covering code $\mathcal{C} \subseteq \{\pm 1\}^{k_0}$ with
covering radius $r = \mathrm{signCoveringRadius}(\mathcal{C})$ and antipodal selector
$\hat{\mathcal{C}} \subseteq \mathcal{C}$, the pair
$((k_0 + \hat{c}) / k_0, (r + 1) / k_0)$ is $\{\pm 1\}$-feasible. -/
theorem isPmOneFeasiblePair_systematicCovering_signCoveringRadius (hk₀ : 1 ≤ k₀)
    (hC : C.Nonempty) (hA : IsAntipodalSelector C C_hat) :
    IsPmOneFeasiblePair
      (((k₀ + C_hat.card : ℕ) : ℝ) / k₀, ((signCoveringRadius C + 1 : ℕ) : ℝ) / k₀) :=
  isPmOneFeasiblePair_systematicCovering hk₀ (isSignCoveringCode_signCoveringRadius hC) hA

end SystematicCoveringConstruction

/-! #### The non-systematic full-cube construction achieving $(2^{k_0 - 1} / k_0, 1 / k_0)$ -/

/-- The canonical antipodal half-cube
$\hat{\mathcal{C}}_{k_0} = \{\mathbf{c} \in \{\pm 1\}^{k_0} \mid c_0 = 1\}$ of size
$2^{k_0 - 1}$ for $k_0 \ge 1$. -/
noncomputable def fullAntipodalHalfCube (k₀ : ℕ) (hk₀ : 1 ≤ k₀) :
    Finset (Fin k₀ → pmOneAlphabet) :=
  Finset.univ.filter fun c : Fin k₀ → pmOneAlphabet ↦ (c ⟨0, hk₀⟩ : ℝ) = 1

theorem fullAntipodalHalfCube_def (k₀ : ℕ) (hk₀ : 1 ≤ k₀) :
    fullAntipodalHalfCube k₀ hk₀ =
      Finset.univ.filter fun c : Fin k₀ → pmOneAlphabet ↦ (c ⟨0, hk₀⟩ : ℝ) = 1 := by rfl

@[simp, grind =]
theorem mem_fullAntipodalHalfCube_iff {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (c : Fin k₀ → pmOneAlphabet) :
    c ∈ fullAntipodalHalfCube k₀ hk₀ ↔ (c ⟨0, hk₀⟩ : ℝ) = 1 := by
  simp [fullAntipodalHalfCube]

/-- `fullAntipodalHalfCube k₀ hk₀` is an antipodal selector for the full sign cube
$\mathcal{C} = \{\pm 1\}^{k_0}$. -/
theorem isAntipodalSelector_fullAntipodalHalfCube {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    IsAntipodalSelector Finset.univ (fullAntipodalHalfCube k₀ hk₀) := by
  refine ⟨Finset.subset_univ _, fun c _ ↦ ?_, fun c hc hneg ↦ ?_⟩
  · simp only [fullAntipodalHalfCube, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases mem_pmOneAlphabet_iff (c ⟨0, hk₀⟩ : ℝ) |>.mp (c ⟨0, hk₀⟩).2 with h | h
    · exact Or.inl h
    · right
      rw [coe_negSignVec_apply]
      linarith
  · simp only [fullAntipodalHalfCube, Finset.mem_filter, Finset.mem_univ, true_and] at hc hneg
    rw [coe_negSignVec_apply] at hneg
    linarith

/-- The cardinality of `fullAntipodalHalfCube k₀ hk₀` is $2^{k_0 - 1}$. -/
@[simp]
theorem card_fullAntipodalHalfCube {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    (fullAntipodalHalfCube k₀ hk₀).card = 2 ^ (k₀ - 1) := by
  have h2 := (isAntipodalSelector_fullAntipodalHalfCube hk₀).two_mul_card_eq
    (fun _ _ ↦ Finset.mem_univ _)
  rw [Finset.card_univ, card_signVec] at h2
  have hpow : 2 ^ k₀ = 2 * 2 ^ (k₀ - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk₀, pow_succ']
  omega

/-- Non-systematic single-block protocol $\mathbf{M} = \mathbf{B} \in
\mathbb{R}^{k_0 \times 2^{k_0 - 1}}$ for $\mathcal{C} = \{\pm 1\}^{k_0}$ ($r = 0$,
`v2/formulation.tex` line 49), querying a single antipodal column ($\ell_0 = 1$). -/
noncomputable def nonSystematicFullProtocol (k₀ : ℕ) (hk₀ : 1 ≤ k₀) :
    PmOneProtocol k₀ (2 ^ (k₀ - 1)) 1 := by
  classical
  let Chat := fullAntipodalHalfCube k₀ hk₀
  let e : Fin (2 ^ (k₀ - 1)) ≃ Chat :=
    (Fintype.equivFinOfCardEq
      (by simp only [Fintype.card_coe, Chat, card_fullAntipodalHalfCube hk₀])).symm
  refine
    { encodingMatrix := Matrix.of fun i j ↦ ((e j).1 i : ℝ)
      decodingMatrix := Matrix.of fun j w ↦
        if h : w ∈ Chat then
          if j = e.symm ⟨w, h⟩ then 1 else 0
        else
          if hneg : negSignVec w ∈ Chat then
            if j = e.symm ⟨negSignVec w, hneg⟩ then -1 else 0
          else 0
      mul_eq_targetMatrix := ?_
      col_hammingNorm_le := ?_ }
  · ext i w
    simp only [Matrix.mul_apply, Matrix.of_apply, targetMatrix_apply]
    by_cases hw : w ∈ Chat
    · simp only [hw, ↓reduceDIte, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq' Finset.univ (e.symm ⟨w, hw⟩), Finset.mem_univ, ↓reduceIte,
        Equiv.apply_symm_apply]
    · have hneg : negSignVec w ∈ Chat :=
        ((isAntipodalSelector_fullAntipodalHalfCube hk₀).2.1 w (Finset.mem_univ w)).resolve_left hw
      simp only [hw, hneg, ↓reduceDIte, mul_ite, mul_neg, mul_one, mul_zero,
        Finset.sum_ite_eq' Finset.univ (e.symm ⟨negSignVec w, hneg⟩), Finset.mem_univ, ↓reduceIte,
        Equiv.apply_symm_apply]
      rw [coe_negSignVec_apply]
      ring
  · intro w
    by_cases hw : w ∈ Chat
    · have hsub : (Finset.univ.filter fun j : Fin (2 ^ (k₀ - 1)) ↦
          (if h : w ∈ Chat then if j = e.symm ⟨w, h⟩ then (1 : ℝ) else 0
           else if hneg : negSignVec w ∈ Chat then
             if j = e.symm ⟨negSignVec w, hneg⟩ then -1 else 0 else 0) ≠ 0) ⊆
          {e.symm ⟨w, hw⟩} := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hw, ↓reduceDIte, ne_eq,
          ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hj
        exact Finset.mem_singleton.mpr hj
      exact (Finset.card_le_card hsub).trans (by simp)
    · have hneg : negSignVec w ∈ Chat :=
        ((isAntipodalSelector_fullAntipodalHalfCube hk₀).2.1 w (Finset.mem_univ w)).resolve_left hw
      have hsub : (Finset.univ.filter fun j : Fin (2 ^ (k₀ - 1)) ↦
          (if h : w ∈ Chat then if j = e.symm ⟨w, h⟩ then (1 : ℝ) else 0
           else if hneg : negSignVec w ∈ Chat then
             if j = e.symm ⟨negSignVec w, hneg⟩ then -1 else 0 else 0) ≠ 0) ⊆
          {e.symm ⟨negSignVec w, hneg⟩} := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hw, hneg, ↓reduceDIte, ne_eq,
          ite_eq_right_iff, neg_eq_zero, one_ne_zero, imp_false, not_not] at hj
        exact Finset.mem_singleton.mpr hj
      exact (Finset.card_le_card hsub).trans (by simp)

/-- The non-systematic full-cube construction (`v2/formulation.tex` line 49) achieves the
$\{\pm 1\}$-feasible pair $(2^{k_0 - 1} / k_0, 1 / k_0)$ for every $k_0 \ge 1$. -/
theorem isPmOneFeasiblePair_nonSystematicFull {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    IsPmOneFeasiblePair (((2 ^ (k₀ - 1) : ℕ) : ℝ) / k₀, 1 / (k₀ : ℝ)) := by
  rw [isPmOneFeasiblePair_def]
  simpa using (nonSystematicFullProtocol k₀ hk₀).isFeasiblePair_of_protocol hk₀

end Papers.arxiv_2508_00183
