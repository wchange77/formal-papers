module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Fang, Keyi Shen, Anutam Srinivasan,
   Glen Chou, "GPU-Parallel Linearization Error Bounds for Real-Time Robust Optimal Control of
   Nonlinear and Neural Network Dynamics", arXiv:2607.01203 (v1),
   https://arxiv.org/abs/2607.01203. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Papers.arxiv_2607_01203.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Neural Network Linearization Error Bounds and Zonotopic Residual Maps

Formalization of CROWN-based affine relaxations, remainder interval enclosures, and zonotopic
residual error maps for `arXiv:2607.01203v1`:
- Forward interval bound propagation (IBP) and backward CROWN affine relaxation propagation on
  `NeuralNetwork.ANNChain` and `NeuralNetwork.ANN`, including the tight triangle relaxation for
  `NeuralNetwork.relu` and general continuous-activation constant min/max existence bounds.
- Local Jacobian reconciliation and exact componentwise box min/max attainment (`sInf` / `sSup`
  and explicit corner sums) for the Taylor linearization remainder around a nominal point.
- Interval matrix arithmetic for state-dependent disturbance mismatch $r^{\mathrm{dist}}$, total
  residual box enclosure, and the zonotopic mapping $(\Gamma_c, \Gamma_r)$ plus its Minkowski
  sum with the nominal exogenous disturbance zonotope $E(z_k) \mathcal{E}_{n_x}$.
- Concrete two-layer ReLU `NeuralNetwork.ANN` non-vacuity and negative witnesses.

## Main declarations

- `Papers.arxiv_2607_01203.SatisfiesAffineBounds`, `AffineBounds`, `ScalarAffineRelaxation`,
  `reluCrownRelax`, `constCrownRelax`, `crownChainBounds`, `crownANNBounds`,
  `crownChainBounds_sound`, `crown_relu_sound`, `exists_crown_affine_bounds`.
- `Papers.arxiv_2607_01203.jacobianAt`, `crownRemLow`, `crownRemHigh`,
  `crownRemLowBox`, `crownRemHighBox`, `crownRemainderBox`, `crown_remainder_pointwise`,
  `crown_remainder_interval`, `sInf_crownRemLow_boxSet`, `sSup_crownRemHigh_boxSet`.
- `Papers.arxiv_2607_01203.IntervalMatrix`, `intervalMatrixMem`,
  `intervalMatrixMulUnitBall`, `distErrorBox`, `totalResidualBox`, `gammaCenter`,
  `gammaRadius`, `residualError_mem_zonoMap`, `totalError_mem_combinedZonoMap`.

## Source correspondence

From `arxiv.tex` (`arXiv:2607.01203v1`, Sections 4.2--4.3):
- `\label{theo:crown}`, `\label{eq:crown_bounds}` (`crown_relu_sound`,
  `exists_crown_affine_bounds`).
- `\label{thm:crown_remainder}`, `\label{eq:crown_remainder_interval}`
  (`crown_remainder_pointwise`, `crown_remainder_interval`, `sInf_crownRemLow_boxSet`,
  `sSup_crownRemHigh_boxSet`).
- `\label{eq:interval_r_dist}` (`distErrorBox`, `distError_mem_distErrorBox`).
- `\label{eq:zono_map}` (`gammaCenter`, `gammaRadius`, `residualError_mem_zonoMap`,
  `totalError_mem_combinedZonoMap`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_01203

open scoped Pointwise Matrix

/-! ### Affine box enclosures and exact box extrema -/

/-- Exact coordinatewise box enclosure of an affine map `α ↦ W *ᵥ α + b` over `A : Box n`. -/
def affineMapBox {n m : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (A : Box n) : Box m :=
  fun i ↦
    (intervalSum Finset.univ fun j ↦ (A j).smul (W i j)).add
      (NumericalAnalysis.RealInterval.singleton (b i))

/-- Coordinatewise formula for `affineMapBox`. -/
@[simp, grind =]
lemma affineMapBox_apply {n m : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (A : Box n) (i : Fin m) :
    affineMapBox W b A i =
      (intervalSum Finset.univ fun j ↦ (A j).smul (W i j)).add
        (NumericalAnalysis.RealInterval.singleton (b i)) := by
  rw [affineMapBox]

/-- Explicit corner-sum formula for the lower endpoint of `affineMapBox W b A i`. -/
theorem affineMapBox_lo {n m : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (A : Box n) (i : Fin m) :
    (affineMapBox W b A i).lo =
      (∑ j : Fin n, Min.min (W i j * (A j).lo) (W i j * (A j).hi)) + b i := by
  simp [affineMapBox_apply]

/-- Explicit corner-sum formula for the upper endpoint of `affineMapBox W b A i`. -/
theorem affineMapBox_hi {n m : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (A : Box n) (i : Fin m) :
    (affineMapBox W b A i).hi =
      (∑ j : Fin n, Max.max (W i j * (A j).lo) (W i j * (A j).hi)) + b i := by
  simp [affineMapBox_apply]

/-- Soundness of `affineMapBox`: for `α ∈ boxSet A`, `W *ᵥ α + b` lies in `affineMapBox W b A`. -/
theorem mem_affineMapBox {n m : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {A : Box n} {α : Fin n → ℝ} (hα : boxMem A α) :
    boxMem (affineMapBox W b A) (W *ᵥ α + b) := by
  rw [boxMem_iff] at hα ⊢
  intro i
  rw [affineMapBox_apply, Pi.add_apply]
  refine NumericalAnalysis.RealInterval.mem_add ?_
    ((NumericalAnalysis.RealInterval.mem_singleton (b i) (b i)).mpr rfl)
  exact mem_intervalSum fun j _ ↦ (A j).mem_smul (hα j)

/-- Minimum attainment on `boxSet A`: the lower endpoint of `affineMapBox W b A i` is attained
at a box corner. -/
theorem exists_mem_affineMapBox_lo {n m : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (A : Box n) (i : Fin m) :
    ∃ α : Fin n → ℝ, boxMem A α ∧ (W *ᵥ α + b) i = (affineMapBox W b A i).lo := by
  refine ⟨fun j ↦ if 0 ≤ W i j then (A j).lo else (A j).hi, boxMem_iff.mpr fun j ↦ ?_, ?_⟩
  · split_ifs
    · exact (A j).mem_lo
    · exact (A j).mem_hi
  · rw [affineMapBox_lo, Pi.add_apply, Matrix.mulVec, dotProduct]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hj
    · rw [min_eq_left (mul_le_mul_of_nonneg_left (A j).le hj)]
    · rw [min_eq_right (mul_le_mul_of_nonpos_left (A j).le (lt_of_not_ge hj).le)]

/-- Maximum attainment on `boxSet A`: the upper endpoint of `affineMapBox W b A i` is attained
at a box corner. -/
theorem exists_mem_affineMapBox_hi {n m : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (A : Box n) (i : Fin m) :
    ∃ α : Fin n → ℝ, boxMem A α ∧ (W *ᵥ α + b) i = (affineMapBox W b A i).hi := by
  refine ⟨fun j ↦ if 0 ≤ W i j then (A j).hi else (A j).lo, boxMem_iff.mpr fun j ↦ ?_, ?_⟩
  · split_ifs
    · exact (A j).mem_hi
    · exact (A j).mem_lo
  · rw [affineMapBox_hi, Pi.add_apply, Matrix.mulVec, dotProduct]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hj
    · rw [max_eq_right (mul_le_mul_of_nonneg_left (A j).le hj)]
    · rw [max_eq_left (mul_le_mul_of_nonpos_left (A j).le (lt_of_not_ge hj).le)]

/-- Exact infimum formula: `(affineMapBox W b A i).lo` equals `sInf` of `(W *ᵥ · + b) i` over
`boxSet A`. -/
theorem sInf_affineMap_boxSet {n m : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (A : Box n) (i : Fin m) :
    sInf ((fun α ↦ (W *ᵥ α + b) i) '' boxSet A) = (affineMapBox W b A i).lo := by
  obtain ⟨α₀, hα₀, hval⟩ := exists_mem_affineMapBox_lo W b A i
  have hmem : (affineMapBox W b A i).lo ∈ (fun α ↦ (W *ᵥ α + b) i) '' boxSet A :=
    ⟨α₀, (mem_boxSet_iff).mpr hα₀, hval⟩
  have hbdd : BddBelow ((fun α ↦ (W *ᵥ α + b) i) '' boxSet A) := by
    refine ⟨(affineMapBox W b A i).lo, ?_⟩
    rintro y ⟨α, hα, rfl⟩
    exact ((boxMem_iff.mp (mem_affineMapBox W b ((mem_boxSet_iff).mp hα))) i).1
  refine le_antisymm (csInf_le hbdd hmem) (le_csInf ⟨_, hmem⟩ ?_)
  rintro y ⟨α, hα, rfl⟩
  exact ((boxMem_iff.mp (mem_affineMapBox W b ((mem_boxSet_iff).mp hα))) i).1

/-- Exact supremum formula: `(affineMapBox W b A i).hi` equals `sSup` of `(W *ᵥ · + b) i` over
`boxSet A`. -/
theorem sSup_affineMap_boxSet {n m : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (A : Box n) (i : Fin m) :
    sSup ((fun α ↦ (W *ᵥ α + b) i) '' boxSet A) = (affineMapBox W b A i).hi := by
  obtain ⟨α₀, hα₀, hval⟩ := exists_mem_affineMapBox_hi W b A i
  have hmem : (affineMapBox W b A i).hi ∈ (fun α ↦ (W *ᵥ α + b) i) '' boxSet A :=
    ⟨α₀, (mem_boxSet_iff).mpr hα₀, hval⟩
  have hbdd : BddAbove ((fun α ↦ (W *ᵥ α + b) i) '' boxSet A) := by
    refine ⟨(affineMapBox W b A i).hi, ?_⟩
    rintro y ⟨α, hα, rfl⟩
    exact ((boxMem_iff.mp (mem_affineMapBox W b ((mem_boxSet_iff).mp hα))) i).2
  refine le_antisymm (csSup_le ⟨_, hmem⟩ ?_) (le_csSup hbdd hmem)
  rintro y ⟨α, hα, rfl⟩
  exact ((boxMem_iff.mp (mem_affineMapBox W b ((mem_boxSet_iff).mp hα))) i).2

/-! ### Affine bounds predicate and scalar activation relaxations -/

/-- Predicate asserting that `(W_lo, b_lo, W_hi, b_hi)` enclose `p` over the box `A` via
`W_lo *ᵥ α + b_lo ≤ p α ≤ W_hi *ᵥ α + b_hi`. -/
def SatisfiesAffineBounds {n m : ℕ} (p : (Fin n → ℝ) → (Fin m → ℝ)) (A : Box n)
    (W_lo W_hi : Matrix (Fin m) (Fin n) ℝ) (b_lo b_hi : Fin m → ℝ) : Prop :=
  ∀ α, boxMem A α → ∀ i, (W_lo *ᵥ α + b_lo) i ≤ p α i ∧ p α i ≤ (W_hi *ᵥ α + b_hi) i

/-- Definitional characterization of `SatisfiesAffineBounds`. -/
theorem satisfiesAffineBounds_def {n m : ℕ} (p : (Fin n → ℝ) → (Fin m → ℝ)) (A : Box n)
    (W_lo W_hi : Matrix (Fin m) (Fin n) ℝ) (b_lo b_hi : Fin m → ℝ) :
    SatisfiesAffineBounds p A W_lo W_hi b_lo b_hi =
      (∀ α, boxMem A α → ∀ i, (W_lo *ᵥ α + b_lo) i ≤ p α i ∧ p α i ≤ (W_hi *ᵥ α + b_hi) i) := by
  rw [SatisfiesAffineBounds]

/-- Equivalence characterization of `SatisfiesAffineBounds`. -/
@[simp, grind =]
lemma satisfiesAffineBounds_iff {n m : ℕ} (p : (Fin n → ℝ) → (Fin m → ℝ)) (A : Box n)
    (W_lo W_hi : Matrix (Fin m) (Fin n) ℝ) (b_lo b_hi : Fin m → ℝ) :
    SatisfiesAffineBounds p A W_lo W_hi b_lo b_hi ↔
      ∀ α, boxMem A α → ∀ i, (W_lo *ᵥ α + b_lo) i ≤ p α i ∧ p α i ≤ (W_hi *ᵥ α + b_hi) i := by
  rw [SatisfiesAffineBounds]

/-- Bundled affine lower and upper matrix-bias pair `(slopeLo, biasLo, slopeHi, biasHi)`
mapping `ℝ^n` to `ℝ^m`. -/
@[ext]
structure AffineBounds (n m : ℕ) where
  /-- Lower-bounding linear matrix `W_lo`. -/
  slopeLo : Matrix (Fin m) (Fin n) ℝ
  /-- Lower-bounding bias vector `b_lo`. -/
  biasLo : Fin m → ℝ
  /-- Upper-bounding linear matrix `W_hi`. -/
  slopeHi : Matrix (Fin m) (Fin n) ℝ
  /-- Upper-bounding bias vector `b_hi`. -/
  biasHi : Fin m → ℝ

/-- Linear lower and upper relaxation parameters `(slopeLo, biasLo, slopeHi, biasHi)` for a
scalar activation on a real interval. -/
@[ext]
structure ScalarAffineRelaxation where
  /-- Lower-bounding scalar slope. -/
  slopeLo : ℝ
  /-- Lower-bounding scalar intercept. -/
  biasLo : ℝ
  /-- Upper-bounding scalar slope. -/
  slopeHi : ℝ
  /-- Upper-bounding scalar intercept. -/
  biasHi : ℝ

/-- Soundness predicate for a scalar affine relaxation `r` of activation `a` on interval `I`. -/
def ScalarAffineRelaxation.Sound (r : ScalarAffineRelaxation) (a : ℝ → ℝ)
    (I : NumericalAnalysis.RealInterval) : Prop :=
  ∀ y : ℝ, I.mem y → r.slopeLo * y + r.biasLo ≤ a y ∧ a y ≤ r.slopeHi * y + r.biasHi

/-- Equivalence characterization of `ScalarAffineRelaxation.Sound`. -/
@[simp, grind =]
lemma scalarAffineRelaxation_sound_iff (r : ScalarAffineRelaxation) (a : ℝ → ℝ)
    (I : NumericalAnalysis.RealInterval) :
    r.Sound a I ↔
      ∀ y : ℝ, I.mem y → r.slopeLo * y + r.biasLo ≤ a y ∧ a y ≤ r.slopeHi * y + r.biasHi := by
  rw [ScalarAffineRelaxation.Sound]

/-- Post-activation real interval derived from a scalar affine relaxation `r` over `I`. -/
noncomputable def postInterval (r : ScalarAffineRelaxation)
    (I : NumericalAnalysis.RealInterval) : NumericalAnalysis.RealInterval :=
  let lo := Min.min (r.slopeLo * I.lo) (r.slopeLo * I.hi) + r.biasLo
  let hi := Max.max (r.slopeHi * I.lo) (r.slopeHi * I.hi) + r.biasHi
  if h : lo ≤ hi then ⟨lo, hi, h⟩ else I

/-- Soundness of `postInterval` whenever `r` is sound for `a` on `I`. -/
theorem mem_postInterval {r : ScalarAffineRelaxation} {a : ℝ → ℝ}
    {I : NumericalAnalysis.RealInterval} (hr : r.Sound a I) {y : ℝ} (hy : I.mem y) :
    (postInterval r I).mem (a y) := by
  have hlo0 : Min.min (r.slopeLo * I.lo) (r.slopeLo * I.hi) ≤ r.slopeLo * I.lo := min_le_left _ _
  have hhi0 : r.slopeHi * I.lo ≤ Max.max (r.slopeHi * I.lo) (r.slopeHi * I.hi) := le_max_left _ _
  have h0 := (scalarAffineRelaxation_sound_iff r a I).mp hr I.lo I.mem_lo
  have hle : Min.min (r.slopeLo * I.lo) (r.slopeLo * I.hi) + r.biasLo ≤
      Max.max (r.slopeHi * I.lo) (r.slopeHi * I.hi) + r.biasHi := by linarith [h0.1, h0.2]
  dsimp only [postInterval]
  split_ifs
  rw [NumericalAnalysis.RealInterval.mem_def]
  have hsmulLo := (I.mem_smul (c := r.slopeLo) hy).1
  have hsmulHi := (I.mem_smul (c := r.slopeHi) hy).2
  rw [NumericalAnalysis.RealInterval.smul_lo] at hsmulLo
  rw [NumericalAnalysis.RealInterval.smul_hi] at hsmulHi
  have hyb := (scalarAffineRelaxation_sound_iff r a I).mp hr y hy
  exact ⟨by linarith [hyb.1, hsmulLo], by linarith [hyb.2, hsmulHi]⟩

/-- Constant min/max scalar affine relaxation of `a` over `I`. -/
noncomputable def constCrownRelax (a : ℝ → ℝ)
    (I : NumericalAnalysis.RealInterval) : ScalarAffineRelaxation where
  slopeLo := 0
  biasLo := sInf (a '' Set.Icc I.lo I.hi)
  slopeHi := 0
  biasHi := sSup (a '' Set.Icc I.lo I.hi)

/-- Soundness of `constCrownRelax` for any continuous scalar activation `a`. -/
theorem constCrownRelax_sound {a : ℝ → ℝ} (ha : Continuous a)
    (I : NumericalAnalysis.RealInterval) :
    (constCrownRelax a I).Sound a I := by
  rw [scalarAffineRelaxation_sound_iff]
  intro y hy
  have hcomp : IsCompact (a '' Set.Icc I.lo I.hi) := isCompact_Icc.image ha
  have hymem : a y ∈ a '' Set.Icc I.lo I.hi := ⟨y, (I.mem_Icc_iff y).mp hy, rfl⟩
  simp only [constCrownRelax, zero_mul, zero_add]
  exact ⟨csInf_le hcomp.bddBelow hymem, le_csSup hcomp.bddAbove hymem⟩

/-- Exact ReLU interval image `[relu I.lo, relu I.hi]`. -/
noncomputable def reluBox (I : NumericalAnalysis.RealInterval) :
    NumericalAnalysis.RealInterval :=
  ⟨NeuralNetwork.relu I.lo, NeuralNetwork.relu I.hi, max_le_max I.le le_rfl⟩

/-- Lower endpoint of `reluBox I`. -/
@[simp, grind =]
lemma reluBox_lo (I : NumericalAnalysis.RealInterval) :
    (reluBox I).lo = NeuralNetwork.relu I.lo := by rw [reluBox]

/-- Upper endpoint of `reluBox I`. -/
@[simp, grind =]
lemma reluBox_hi (I : NumericalAnalysis.RealInterval) :
    (reluBox I).hi = NeuralNetwork.relu I.hi := by rw [reluBox]

/-- Soundness of `reluBox`. -/
theorem mem_reluBox {I : NumericalAnalysis.RealInterval} {y : ℝ} (hy : I.mem y) :
    (reluBox I).mem (NeuralNetwork.relu y) := by
  rw [NumericalAnalysis.RealInterval.mem_def, reluBox_lo, reluBox_hi]
  rw [NumericalAnalysis.RealInterval.mem_def] at hy
  exact ⟨max_le_max hy.1 le_rfl, max_le_max hy.2 le_rfl⟩

/-- Tight triangle CROWN affine relaxation for `NeuralNetwork.relu` on `I`. -/
noncomputable def reluCrownRelax (I : NumericalAnalysis.RealInterval) :
    ScalarAffineRelaxation :=
  if I.hi ≤ 0 then ⟨0, 0, 0, 0⟩
  else if 0 ≤ I.lo then ⟨1, 0, 1, 0⟩
  else
    let s := if |I.lo| ≤ |I.hi| then (1 : ℝ) else 0
    let uSlope := I.hi / (I.hi - I.lo)
    let uBias := -(I.hi * I.lo) / (I.hi - I.lo)
    ⟨s, 0, uSlope, uBias⟩

private lemma relu_le_chord {l u y : ℝ} (hlt_lo : l < 0) (hlt_hi : 0 < u)
    (hlo : l ≤ y) (hhi : y ≤ u) :
    NeuralNetwork.relu y ≤ u / (u - l) * y + -(u * l) / (u - l) := by
  have hden : 0 < u - l := sub_pos.mpr (lt_trans hlt_lo hlt_hi)
  have hu_eq : u / (u - l) * y + -(u * l) / (u - l) = (u * (y - l)) / (u - l) := by
    rw [div_mul_eq_mul_div, ← add_div]
    congr 1; ring
  rw [hu_eq, le_div_iff₀ hden]
  rcases le_total y 0 with hy0 | hy0
  · rw [NeuralNetwork.relu_eq_zero_of_nonpos hy0, zero_mul]
    exact mul_nonneg hlt_hi.le (sub_nonneg.mpr hlo)
  · rw [NeuralNetwork.relu_eq_self_of_nonneg hy0]
    nlinarith

/-- Soundness of the tight triangle ReLU CROWN relaxation `reluCrownRelax`. -/
theorem reluCrownRelax_sound (I : NumericalAnalysis.RealInterval) :
    (reluCrownRelax I).Sound NeuralNetwork.relu I := by
  rw [scalarAffineRelaxation_sound_iff]
  intro y hy
  rw [NumericalAnalysis.RealInterval.mem_def] at hy
  dsimp only [reluCrownRelax]
  split_ifs with hhi hlo hcmp
  · simp [NeuralNetwork.relu_eq_zero_of_nonpos (le_trans hy.2 hhi)]
  · simp [NeuralNetwork.relu_eq_self_of_nonneg (le_trans hlo hy.1)]
  · exact ⟨by simp only [one_mul, add_zero, NeuralNetwork.relu_def]; exact le_max_left y 0,
      relu_le_chord (lt_of_not_ge hlo) (lt_of_not_ge hhi) hy.1 hy.2⟩
  · exact ⟨by simp only [zero_mul, zero_add]; exact NeuralNetwork.relu_nonneg y,
      relu_le_chord (lt_of_not_ge hlo) (lt_of_not_ge hhi) hy.1 hy.2⟩

/-! ### Forward IBP and backward CROWN propagation on `NeuralNetwork.ANN` -/

/-- Positive part `max w 0` of a real weight. -/
def posPart (w : ℝ) : ℝ := max w 0

/-- Negative part `min w 0` of a real weight. -/
def negPart (w : ℝ) : ℝ := min w 0

/-- Nonnegativity of the positive part `posPart w`. -/
lemma posPart_nonneg (w : ℝ) : 0 ≤ posPart w := le_max_right w 0

/-- Nonpositivity of the negative part `negPart w`. -/
lemma negPart_nonpos (w : ℝ) : negPart w ≤ 0 := min_le_right w 0

/-- Decomposition `posPart w + negPart w = w`. -/
lemma posPart_add_negPart (w : ℝ) : posPart w + negPart w = w := by
  rcases le_total 0 w with hw | hw <;> simp [posPart, negPart, hw]

private lemma mul_bounds_posPart_negPart (w l z u : ℝ) (hl : l ≤ z) (hu : z ≤ u) :
    posPart w * l + negPart w * u ≤ w * z ∧ w * z ≤ posPart w * u + negPart w * l := by
  have hsplit : w * z = posPart w * z + negPart w * z := by
    rw [← add_mul, posPart_add_negPart]
  rw [hsplit]
  exact ⟨add_le_add (mul_le_mul_of_nonneg_left hl (posPart_nonneg w))
      (mul_le_mul_of_nonpos_left hu (negPart_nonpos w)),
    add_le_add (mul_le_mul_of_nonneg_left hu (posPart_nonneg w))
      (mul_le_mul_of_nonpos_left hl (negPart_nonpos w))⟩

/-- Backward CROWN step propagating affine bounds across a coordinatewise scalar activation
relaxation `r`. -/
def crownBackpropActivation {k n : ℕ} (r : Fin k → ScalarAffineRelaxation)
    (B : AffineBounds k n) : AffineBounds k n where
  slopeLo := Matrix.of fun i j ↦
    posPart (B.slopeLo i j) * (r j).slopeLo + negPart (B.slopeLo i j) * (r j).slopeHi
  biasLo := fun i ↦
    (∑ j : Fin k, (posPart (B.slopeLo i j) * (r j).biasLo +
      negPart (B.slopeLo i j) * (r j).biasHi)) + B.biasLo i
  slopeHi := Matrix.of fun i j ↦
    posPart (B.slopeHi i j) * (r j).slopeHi + negPart (B.slopeHi i j) * (r j).slopeLo
  biasHi := fun i ↦
    (∑ j : Fin k, (posPart (B.slopeHi i j) * (r j).biasHi +
      negPart (B.slopeHi i j) * (r j).biasLo)) + B.biasHi i

private lemma crownBackpropActivation_sound {k n : ℕ}
    {r : Fin k → ScalarAffineRelaxation} (B : AffineBounds k n) {y z : Fin k → ℝ}
    (hz : ∀ j, (r j).slopeLo * y j + (r j).biasLo ≤ z j ∧
      z j ≤ (r j).slopeHi * y j + (r j).biasHi) (i : Fin n) :
    ((crownBackpropActivation r B).slopeLo *ᵥ y + (crownBackpropActivation r B).biasLo) i ≤
        (B.slopeLo *ᵥ z + B.biasLo) i ∧
      (B.slopeHi *ᵥ z + B.biasHi) i ≤
        ((crownBackpropActivation r B).slopeHi *ᵥ y +
          (crownBackpropActivation r B).biasHi) i := by
  simp only [crownBackpropActivation, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
  constructor
  · have hterm :
        ∑ j : Fin k,
          ((posPart (B.slopeLo i j) * (r j).slopeLo +
            negPart (B.slopeLo i j) * (r j).slopeHi) * y j +
          (posPart (B.slopeLo i j) * (r j).biasLo +
            negPart (B.slopeLo i j) * (r j).biasHi)) ≤
          ∑ j : Fin k, B.slopeLo i j * z j := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hb := (mul_bounds_posPart_negPart (B.slopeLo i j) _ (z j) _ (hz j).1 (hz j).2).1
      linarith
    rw [Finset.sum_add_distrib] at hterm
    linarith
  · have hterm :
        ∑ j : Fin k, B.slopeHi i j * z j ≤
          ∑ j : Fin k,
            ((posPart (B.slopeHi i j) * (r j).slopeHi +
              negPart (B.slopeHi i j) * (r j).slopeLo) * y j +
            (posPart (B.slopeHi i j) * (r j).biasHi +
              negPart (B.slopeHi i j) * (r j).biasLo)) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hb := (mul_bounds_posPart_negPart (B.slopeHi i j) _ (z j) _ (hz j).1 (hz j).2).2
      linarith
    rw [Finset.sum_add_distrib] at hterm
    linarith

/-- Pull affine bounds `B` backward through a preceding `NeuralNetwork.AffineLayer`. -/
def crownPullAffineLayer {m k n : ℕ} (L : NeuralNetwork.AffineLayer m k)
    (B : AffineBounds k n) : AffineBounds m n where
  slopeLo := B.slopeLo * L.weight
  biasLo := B.slopeLo *ᵥ L.bias + B.biasLo
  slopeHi := B.slopeHi * L.weight
  biasHi := B.slopeHi *ᵥ L.bias + B.biasHi

private lemma crownPullAffineLayer_eval {m k n : ℕ} (L : NeuralNetwork.AffineLayer m k)
    (B : AffineBounds k n) (x : Fin m → ℝ) :
    (crownPullAffineLayer L B).slopeLo *ᵥ x + (crownPullAffineLayer L B).biasLo =
        B.slopeLo *ᵥ L.eval x + B.biasLo ∧
      (crownPullAffineLayer L B).slopeHi *ᵥ x + (crownPullAffineLayer L B).biasHi =
        B.slopeHi *ᵥ L.eval x + B.biasHi := by
  simp only [crownPullAffineLayer, NeuralNetwork.AffineLayer.eval_def, Matrix.mulVec_add,
    Matrix.mulVec_mulVec]
  exact ⟨by abel, by abel⟩

/-- Constructive forward-IBP and backward-CROWN propagation over `NeuralNetwork.ANNChain`. -/
def crownChainBounds (actBox : NumericalAnalysis.RealInterval → NumericalAnalysis.RealInterval)
    (relax : NumericalAnalysis.RealInterval → ScalarAffineRelaxation) :
    {m n : ℕ} → NeuralNetwork.ANNChain m n → Box m → AffineBounds m n
  | _, _, .single L, _ => ⟨L.weight, L.bias, L.weight, L.bias⟩
  | _, _, .cons head tail, A =>
    let preBox := affineMapBox head.weight head.bias A
    let postBox := fun j ↦ actBox (preBox j)
    let tailBounds := crownChainBounds actBox relax tail postBox
    let actRelax := fun j ↦ relax (preBox j)
    crownPullAffineLayer head (crownBackpropActivation actRelax tailBounds)

/-- Constructive forward-IBP and backward-CROWN affine bounds on `NeuralNetwork.ANN`. -/
def crownANNBounds (actBox : NumericalAnalysis.RealInterval → NumericalAnalysis.RealInterval)
    (relax : NumericalAnalysis.RealInterval → ScalarAffineRelaxation)
    (Φ : NeuralNetwork.ANN) (A : Box Φ.inDim) : AffineBounds Φ.inDim Φ.outDim :=
  crownChainBounds actBox relax Φ.chain A

/-- Soundness of forward-IBP + backward-CROWN propagation on `NeuralNetwork.ANNChain`. -/
theorem crownChainBounds_sound (a : ℝ → ℝ)
    (actBox : NumericalAnalysis.RealInterval → NumericalAnalysis.RealInterval)
    (relax : NumericalAnalysis.RealInterval → ScalarAffineRelaxation)
    (hact : ∀ I y, I.mem y → (actBox I).mem (a y))
    (hrelax : ∀ I, (relax I).Sound a I)
    {m n : ℕ} (c : NeuralNetwork.ANNChain m n) (A : Box m) :
    SatisfiesAffineBounds (c.realize a) A
      (crownChainBounds actBox relax c A).slopeLo
      (crownChainBounds actBox relax c A).slopeHi
      (crownChainBounds actBox relax c A).biasLo
      (crownChainBounds actBox relax c A).biasHi := by
  induction c with
  | single L =>
    rw [satisfiesAffineBounds_iff]
    intro α _ i
    simp [crownChainBounds, NeuralNetwork.ANNChain.realize_single]
  | cons head tail ih =>
    rw [satisfiesAffineBounds_iff]
    intro α hα i
    let preBox := affineMapBox head.weight head.bias A
    let postBox := fun j ↦ actBox (preBox j)
    have hpre : boxMem preBox (head.eval α) := by
      rw [NeuralNetwork.AffineLayer.eval_def]
      exact mem_affineMapBox head.weight head.bias hα
    have hpre' := boxMem_iff.mp hpre
    have hpost : boxMem postBox (NeuralNetwork.multidimAct a (head.eval α)) :=
      boxMem_iff.mpr fun j ↦ hact (preBox j) (head.eval α j) (hpre' j)
    have htail := (satisfiesAffineBounds_iff _ _ _ _ _ _).mp (ih postBox)
      (NeuralNetwork.multidimAct a (head.eval α)) hpost i
    have hact_pt : ∀ j,
        (relax (preBox j)).slopeLo * head.eval α j + (relax (preBox j)).biasLo ≤
          NeuralNetwork.multidimAct a (head.eval α) j ∧
        NeuralNetwork.multidimAct a (head.eval α) j ≤
          (relax (preBox j)).slopeHi * head.eval α j + (relax (preBox j)).biasHi :=
      fun j ↦ (scalarAffineRelaxation_sound_iff _ _ _).mp (hrelax (preBox j))
        (head.eval α j) (hpre' j)
    have hback := crownBackpropActivation_sound
      (crownChainBounds actBox relax tail postBox) hact_pt i
    have hpull := crownPullAffineLayer_eval head
      (crownBackpropActivation (fun j ↦ relax (preBox j))
        (crownChainBounds actBox relax tail postBox)) α
    dsimp only [crownChainBounds]
    rw [hpull.1, hpull.2, NeuralNetwork.ANNChain.realize_cons]
    exact ⟨le_trans hback.1 htail.1, le_trans htail.2 hback.2⟩

/-- Soundness of tight triangle CROWN affine bounds for a ReLU `NeuralNetwork.ANN`. -/
theorem crown_relu_sound (Φ : NeuralNetwork.ANN) (A : Box Φ.inDim) :
    let B := crownANNBounds reluBox reluCrownRelax Φ A
    SatisfiesAffineBounds (Φ.realize NeuralNetwork.relu) A
      B.slopeLo B.slopeHi B.biasLo B.biasHi :=
  crownChainBounds_sound NeuralNetwork.relu reluBox reluCrownRelax
    (fun _ _ hy ↦ mem_reluBox hy) reluCrownRelax_sound Φ.chain A

/-- Existence of CROWN affine bounds for any `NeuralNetwork.ANN` with a continuous activation
`a` over any input box `A` (constructively via constant min/max layer relaxations). -/
theorem exists_crown_affine_bounds (Φ : NeuralNetwork.ANN) {a : ℝ → ℝ} (ha : Continuous a)
    (A : Box Φ.inDim) :
    ∃ (W_lo W_hi : Matrix (Fin Φ.outDim) (Fin Φ.inDim) ℝ)
      (b_lo b_hi : Fin Φ.outDim → ℝ),
      SatisfiesAffineBounds (Φ.realize a) A W_lo W_hi b_lo b_hi := by
  let relax := constCrownRelax a
  let actBox := fun I ↦ postInterval (relax I) I
  let B := crownANNBounds actBox relax Φ A
  refine ⟨B.slopeLo, B.slopeHi, B.biasLo, B.biasHi, ?_⟩
  exact crownChainBounds_sound a actBox relax
    (fun I _ hy ↦ mem_postInterval (constCrownRelax_sound ha I) hy)
    (constCrownRelax_sound ha) Φ.chain A

/-- Existence of affine bounds via constant box min/max for any continuous function `p` on a box
`A : Box n`. -/
theorem exists_const_affine_bounds {n m : ℕ} {p : (Fin n → ℝ) → (Fin m → ℝ)}
    (hp : Continuous p) (A : Box n) :
    ∃ (W_lo W_hi : Matrix (Fin m) (Fin n) ℝ) (b_lo b_hi : Fin m → ℝ),
      SatisfiesAffineBounds p A W_lo W_hi b_lo b_hi := by
  refine ⟨0, 0, fun i ↦ sInf ((fun α ↦ p α i) '' boxSet A),
    fun i ↦ sSup ((fun α ↦ p α i) '' boxSet A), ?_⟩
  rw [satisfiesAffineBounds_iff]
  intro α hα i
  have hcomp : IsCompact ((fun x ↦ p x i) '' boxSet A) :=
    (isCompact_boxSet A).image ((continuous_apply i).comp hp)
  have hmem : p α i ∈ (fun x ↦ p x i) '' boxSet A := ⟨α, (mem_boxSet_iff).mpr hα, rfl⟩
  simp only [Matrix.zero_mulVec, zero_add]
  exact ⟨csInf_le hcomp.bddBelow hmem, le_csSup hcomp.bddAbove hmem⟩

/-! ### Local Jacobian reconciliation and CROWN remainder intervals -/

/-- Jacobian matrix `J(αtilde)` of `p : (Fin n → ℝ) → (Fin m → ℝ)` at `αtilde`, with entries
`(fderiv ℝ p αtilde (Pi.single j 1)) i`. -/
noncomputable def jacobianAt {n m : ℕ} (p : (Fin n → ℝ) → (Fin m → ℝ))
    (αtilde : Fin n → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (fderiv ℝ p αtilde (Pi.single j 1)) i

/-- Coordinatewise entry formula for `jacobianAt`. -/
@[simp, grind =]
lemma jacobianAt_apply {n m : ℕ} (p : (Fin n → ℝ) → (Fin m → ℝ))
    (αtilde : Fin n → ℝ) (i : Fin m) (j : Fin n) :
    jacobianAt p αtilde i j = (fderiv ℝ p αtilde (Pi.single j 1)) i := by
  rw [jacobianAt]; rfl

private lemma vec_eq_sum_pi_single {n : ℕ} (v : Fin n → ℝ) :
    v = ∑ j : Fin n, v j • (Pi.single j (1 : ℝ)) := by
  ext i; simp [Pi.single_apply]

/-- Action of `jacobianAt p αtilde` agrees with `fderiv ℝ p αtilde` on every direction vector. -/
theorem jacobianAt_mulVec {n m : ℕ} (p : (Fin n → ℝ) → (Fin m → ℝ))
    (αtilde δ : Fin n → ℝ) :
    jacobianAt p αtilde *ᵥ δ = fderiv ℝ p αtilde δ := by
  ext i
  simp only [Matrix.mulVec, dotProduct, jacobianAt_apply]
  conv_rhs => rw [vec_eq_sum_pi_single δ, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Pointwise CROWN remainder lower affine function
`r_low(α) = (W_lo - J) α + J αtilde - p(αtilde) + b_lo`. -/
def crownRemLow {n m : ℕ} (W_lo : Matrix (Fin m) (Fin n) ℝ) (b_lo : Fin m → ℝ)
    (J : Matrix (Fin m) (Fin n) ℝ) (p : (Fin n → ℝ) → (Fin m → ℝ))
    (αtilde α : Fin n → ℝ) : Fin m → ℝ :=
  (W_lo - J) *ᵥ α + (J *ᵥ αtilde - p αtilde + b_lo)

/-- Coordinatewise formula for `crownRemLow`. -/
@[simp, grind =]
lemma crownRemLow_apply {n m : ℕ} (W_lo : Matrix (Fin m) (Fin n) ℝ) (b_lo : Fin m → ℝ)
    (J : Matrix (Fin m) (Fin n) ℝ) (p : (Fin n → ℝ) → (Fin m → ℝ))
    (αtilde α : Fin n → ℝ) (i : Fin m) :
    crownRemLow W_lo b_lo J p αtilde α i =
      ((W_lo - J) *ᵥ α) i + (J *ᵥ αtilde) i - p αtilde i + b_lo i := by
  rw [crownRemLow]; simp only [Pi.add_apply, Pi.sub_apply]; ring

/-- Pointwise CROWN remainder upper affine function
`r_high(α) = (W_hi - J) α + J αtilde - p(αtilde) + b_hi`. -/
def crownRemHigh {n m : ℕ} (W_hi : Matrix (Fin m) (Fin n) ℝ) (b_hi : Fin m → ℝ)
    (J : Matrix (Fin m) (Fin n) ℝ) (p : (Fin n → ℝ) → (Fin m → ℝ))
    (αtilde α : Fin n → ℝ) : Fin m → ℝ :=
  (W_hi - J) *ᵥ α + (J *ᵥ αtilde - p αtilde + b_hi)

/-- Coordinatewise formula for `crownRemHigh`. -/
@[simp, grind =]
lemma crownRemHigh_apply {n m : ℕ} (W_hi : Matrix (Fin m) (Fin n) ℝ) (b_hi : Fin m → ℝ)
    (J : Matrix (Fin m) (Fin n) ℝ) (p : (Fin n → ℝ) → (Fin m → ℝ))
    (αtilde α : Fin n → ℝ) (i : Fin m) :
    crownRemHigh W_hi b_hi J p αtilde α i =
      ((W_hi - J) *ᵥ α) i + (J *ᵥ αtilde) i - p αtilde i + b_hi i := by
  rw [crownRemHigh]; simp only [Pi.add_apply, Pi.sub_apply]; ring

/-- Pointwise CROWN remainder bound: for any `α ∈ A`, `crownRemLow` and `crownRemHigh` bracket
`taylorRemainderVec p α αtilde`. -/
theorem crown_remainder_pointwise {n m : ℕ} {p : (Fin n → ℝ) → (Fin m → ℝ)} {A : Box n}
    (αtilde : Fin n → ℝ) {W_lo W_hi : Matrix (Fin m) (Fin n) ℝ} {b_lo b_hi : Fin m → ℝ}
    (hbound : SatisfiesAffineBounds p A W_lo W_hi b_lo b_hi)
    {α : Fin n → ℝ} (hα : boxMem A α) (i : Fin m) :
    crownRemLow W_lo b_lo (jacobianAt p αtilde) p αtilde α i ≤
        taylorRemainderVec p α αtilde i ∧
      taylorRemainderVec p α αtilde i ≤
        crownRemHigh W_hi b_hi (jacobianAt p αtilde) p αtilde α i := by
  have hb := (satisfiesAffineBounds_iff p A W_lo W_hi b_lo b_hi).mp hbound α hα i
  have hjac : fderiv ℝ p αtilde (α - αtilde) =
      jacobianAt p αtilde *ᵥ α - jacobianAt p αtilde *ᵥ αtilde := by
    rw [← jacobianAt_mulVec, Matrix.mulVec_sub]
  rw [taylorRemainderVec_apply, hjac, crownRemLow_apply, crownRemHigh_apply,
    Matrix.sub_mulVec, Matrix.sub_mulVec]
  simp only [Pi.sub_apply, Pi.add_apply] at hb ⊢
  constructor <;> linarith [hb.1, hb.2]

/-- Box enclosure of the pointwise lower affine remainder map `crownRemLow`. -/
def crownRemLowBox {n m : ℕ} (W_lo : Matrix (Fin m) (Fin n) ℝ) (b_lo : Fin m → ℝ)
    (J : Matrix (Fin m) (Fin n) ℝ) (p : (Fin n → ℝ) → (Fin m → ℝ))
    (αtilde : Fin n → ℝ) (A : Box n) : Box m :=
  affineMapBox (W_lo - J) (J *ᵥ αtilde - p αtilde + b_lo) A

/-- Box enclosure of the pointwise upper affine remainder map `crownRemHigh`. -/
def crownRemHighBox {n m : ℕ} (W_hi : Matrix (Fin m) (Fin n) ℝ) (b_hi : Fin m → ℝ)
    (J : Matrix (Fin m) (Fin n) ℝ) (p : (Fin n → ℝ) → (Fin m → ℝ))
    (αtilde : Fin n → ℝ) (A : Box n) : Box m :=
  affineMapBox (W_hi - J) (J *ᵥ αtilde - p αtilde + b_hi) A

/-- Componentwise remainder interval box `[min_{α ∈ A} r_low(α), max_{α ∈ A} r_high(α)]`
certified by `SatisfiesAffineBounds` at nominal point `αtilde ∈ A`. -/
noncomputable def crownRemainderBox {n m : ℕ} (p : (Fin n → ℝ) → (Fin m → ℝ)) (A : Box n)
    (αtilde : Fin n → ℝ) (W_lo W_hi : Matrix (Fin m) (Fin n) ℝ) (b_lo b_hi : Fin m → ℝ)
    (hαtilde : boxMem A αtilde)
    (hbound : SatisfiesAffineBounds p A W_lo W_hi b_lo b_hi) : Box m :=
  let J := jacobianAt p αtilde
  let loBox := crownRemLowBox W_lo b_lo J p αtilde A
  let hiBox := crownRemHighBox W_hi b_hi J p αtilde A
  fun i ↦ ⟨(loBox i).lo, (hiBox i).hi, by
    have hpt := crown_remainder_pointwise αtilde hbound hαtilde i
    have hlo : (loBox i).lo ≤ crownRemLow W_lo b_lo J p αtilde αtilde i :=
      ((boxMem_iff.mp (mem_affineMapBox (W_lo - J) _ hαtilde)) i).1
    have hhi : crownRemHigh W_hi b_hi J p αtilde αtilde i ≤ (hiBox i).hi :=
      ((boxMem_iff.mp (mem_affineMapBox (W_hi - J) _ hαtilde)) i).2
    exact le_trans hlo (le_trans hpt.1 (le_trans hpt.2 hhi))⟩

/-- Lower endpoint of `crownRemainderBox`. -/
@[simp, grind =]
lemma crownRemainderBox_lo {n m : ℕ} (p : (Fin n → ℝ) → (Fin m → ℝ)) (A : Box n)
    (αtilde : Fin n → ℝ) (W_lo W_hi : Matrix (Fin m) (Fin n) ℝ) (b_lo b_hi : Fin m → ℝ)
    (hαtilde : boxMem A αtilde) (hbound : SatisfiesAffineBounds p A W_lo W_hi b_lo b_hi)
    (i : Fin m) :
    (crownRemainderBox p A αtilde W_lo W_hi b_lo b_hi hαtilde hbound i).lo =
      (crownRemLowBox W_lo b_lo (jacobianAt p αtilde) p αtilde A i).lo := by
  rw [crownRemainderBox]

/-- Upper endpoint of `crownRemainderBox`. -/
@[simp, grind =]
lemma crownRemainderBox_hi {n m : ℕ} (p : (Fin n → ℝ) → (Fin m → ℝ)) (A : Box n)
    (αtilde : Fin n → ℝ) (W_lo W_hi : Matrix (Fin m) (Fin n) ℝ) (b_lo b_hi : Fin m → ℝ)
    (hαtilde : boxMem A αtilde) (hbound : SatisfiesAffineBounds p A W_lo W_hi b_lo b_hi)
    (i : Fin m) :
    (crownRemainderBox p A αtilde W_lo W_hi b_lo b_hi hαtilde hbound i).hi =
      (crownRemHighBox W_hi b_hi (jacobianAt p αtilde) p αtilde A i).hi := by
  rw [crownRemainderBox]

/-- Lower endpoint of `crownRemainderBox` equals `sInf` of `crownRemLow` over `boxSet A`. -/
theorem sInf_crownRemLow_boxSet {n m : ℕ} {p : (Fin n → ℝ) → (Fin m → ℝ)} {A : Box n}
    {αtilde : Fin n → ℝ} {W_lo W_hi : Matrix (Fin m) (Fin n) ℝ} {b_lo b_hi : Fin m → ℝ}
    (hαtilde : boxMem A αtilde)
    (hbound : SatisfiesAffineBounds p A W_lo W_hi b_lo b_hi) (i : Fin m) :
    (crownRemainderBox p A αtilde W_lo W_hi b_lo b_hi hαtilde hbound i).lo =
      sInf ((fun α ↦ crownRemLow W_lo b_lo (jacobianAt p αtilde) p αtilde α i) ''
        boxSet A) := by
  rw [crownRemainderBox_lo]
  exact (sInf_affineMap_boxSet (W_lo - jacobianAt p αtilde)
    (jacobianAt p αtilde *ᵥ αtilde - p αtilde + b_lo) A i).symm

/-- Upper endpoint of `crownRemainderBox` equals `sSup` of `crownRemHigh` over `boxSet A`. -/
theorem sSup_crownRemHigh_boxSet {n m : ℕ} {p : (Fin n → ℝ) → (Fin m → ℝ)} {A : Box n}
    {αtilde : Fin n → ℝ} {W_lo W_hi : Matrix (Fin m) (Fin n) ℝ} {b_lo b_hi : Fin m → ℝ}
    (hαtilde : boxMem A αtilde)
    (hbound : SatisfiesAffineBounds p A W_lo W_hi b_lo b_hi) (i : Fin m) :
    (crownRemainderBox p A αtilde W_lo W_hi b_lo b_hi hαtilde hbound i).hi =
      sSup ((fun α ↦ crownRemHigh W_hi b_hi (jacobianAt p αtilde) p αtilde α i) ''
        boxSet A) := by
  rw [crownRemainderBox_hi]
  exact (sSup_affineMap_boxSet (W_hi - jacobianAt p αtilde)
    (jacobianAt p αtilde *ᵥ αtilde - p αtilde + b_hi) A i).symm

/-- Explicit corner-sum formula and attainment for the lower endpoint of `crownRemainderBox`. -/
theorem crownRemainderBox_lo_eq_and_attained {n m : ℕ} {p : (Fin n → ℝ) → (Fin m → ℝ)}
    {A : Box n} {αtilde : Fin n → ℝ} {W_lo W_hi : Matrix (Fin m) (Fin n) ℝ}
    {b_lo b_hi : Fin m → ℝ} (hαtilde : boxMem A αtilde)
    (hbound : SatisfiesAffineBounds p A W_lo W_hi b_lo b_hi) (i : Fin m) :
    let J := jacobianAt p αtilde
    let box := crownRemainderBox p A αtilde W_lo W_hi b_lo b_hi hαtilde hbound
    (box i).lo = (∑ j : Fin n, Min.min ((W_lo - J) i j * (A j).lo)
        ((W_lo - J) i j * (A j).hi)) + (J *ᵥ αtilde - p αtilde + b_lo) i ∧
      ∃ α ∈ boxSet A, crownRemLow W_lo b_lo J p αtilde α i = (box i).lo := by
  dsimp only
  rw [crownRemainderBox_lo]
  refine ⟨affineMapBox_lo _ _ A i, ?_⟩
  obtain ⟨α, hα, hval⟩ := exists_mem_affineMapBox_lo (W_lo - jacobianAt p αtilde)
    (jacobianAt p αtilde *ᵥ αtilde - p αtilde + b_lo) A i
  exact ⟨α, (mem_boxSet_iff).mpr hα, hval⟩

/-- Explicit corner-sum formula and attainment for the upper endpoint of `crownRemainderBox`. -/
theorem crownRemainderBox_hi_eq_and_attained {n m : ℕ} {p : (Fin n → ℝ) → (Fin m → ℝ)}
    {A : Box n} {αtilde : Fin n → ℝ} {W_lo W_hi : Matrix (Fin m) (Fin n) ℝ}
    {b_lo b_hi : Fin m → ℝ} (hαtilde : boxMem A αtilde)
    (hbound : SatisfiesAffineBounds p A W_lo W_hi b_lo b_hi) (i : Fin m) :
    let J := jacobianAt p αtilde
    let box := crownRemainderBox p A αtilde W_lo W_hi b_lo b_hi hαtilde hbound
    (box i).hi = (∑ j : Fin n, Max.max ((W_hi - J) i j * (A j).lo)
        ((W_hi - J) i j * (A j).hi)) + (J *ᵥ αtilde - p αtilde + b_hi) i ∧
      ∃ α ∈ boxSet A, crownRemHigh W_hi b_hi J p αtilde α i = (box i).hi := by
  dsimp only
  rw [crownRemainderBox_hi]
  refine ⟨affineMapBox_hi _ _ A i, ?_⟩
  obtain ⟨α, hα, hval⟩ := exists_mem_affineMapBox_hi (W_hi - jacobianAt p αtilde)
    (jacobianAt p αtilde *ᵥ αtilde - p αtilde + b_hi) A i
  exact ⟨α, (mem_boxSet_iff).mpr hα, hval⟩

/-- Soundness of the CROWN remainder interval enclosure over the entire box `boxSet A`. -/
theorem crown_remainder_interval {n m : ℕ} {p : (Fin n → ℝ) → (Fin m → ℝ)} {A : Box n}
    {αtilde : Fin n → ℝ} {W_lo W_hi : Matrix (Fin m) (Fin n) ℝ} {b_lo b_hi : Fin m → ℝ}
    (hαtilde : boxMem A αtilde)
    (hbound : SatisfiesAffineBounds p A W_lo W_hi b_lo b_hi)
    {α : Fin n → ℝ} (hα : boxMem A α) :
    taylorRemainderVec p α αtilde ∈
      boxSet (crownRemainderBox p A αtilde W_lo W_hi b_lo b_hi hαtilde hbound) := by
  rw [mem_boxSet_iff, boxMem_iff]
  intro i
  rw [NumericalAnalysis.RealInterval.mem_def, crownRemainderBox_lo, crownRemainderBox_hi]
  have hpt := crown_remainder_pointwise αtilde hbound hα i
  have hlo : (crownRemLowBox W_lo b_lo (jacobianAt p αtilde) p αtilde A i).lo ≤
      crownRemLow W_lo b_lo (jacobianAt p αtilde) p αtilde α i :=
    ((boxMem_iff.mp (mem_affineMapBox (W_lo - jacobianAt p αtilde) _ hα)) i).1
  have hhi : crownRemHigh W_hi b_hi (jacobianAt p αtilde) p αtilde α i ≤
      (crownRemHighBox W_hi b_hi (jacobianAt p αtilde) p αtilde A i).hi :=
    ((boxMem_iff.mp (mem_affineMapBox (W_hi - jacobianAt p αtilde) _ hα)) i).2
  exact ⟨le_trans hlo hpt.1, le_trans hpt.2 hhi⟩

/-- Zero Taylor remainder at `αtilde ∈ A` is enclosed in `crownRemainderBox`. -/
theorem zero_mem_crownRemainderBox {n m : ℕ} {p : (Fin n → ℝ) → (Fin m → ℝ)} {A : Box n}
    {αtilde : Fin n → ℝ} {W_lo W_hi : Matrix (Fin m) (Fin n) ℝ} {b_lo b_hi : Fin m → ℝ}
    (hαtilde : boxMem A αtilde)
    (hbound : SatisfiesAffineBounds p A W_lo W_hi b_lo b_hi) :
    (0 : Fin m → ℝ) ∈
      boxSet (crownRemainderBox p A αtilde W_lo W_hi b_lo b_hi hαtilde hbound) := by
  have hrem : taylorRemainderVec p αtilde αtilde = 0 := by
    ext i; rw [taylorRemainderVec_apply]; simp
  rw [← hrem]
  exact crown_remainder_interval hαtilde hbound hαtilde

/-! ### Interval matrices, disturbance error boxes, and zonotopic residual maps -/

/-- An `m × n` matrix of closed real intervals `[M_I(i, j)]`. -/
abbrev IntervalMatrix (m n : ℕ) : Type :=
  Matrix (Fin m) (Fin n) NumericalAnalysis.RealInterval

/-- Entrywise containment of a real matrix `M` in an interval matrix `M_I`. -/
def intervalMatrixMem {m n : ℕ} (M_I : IntervalMatrix m n)
    (M : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ i j, (M_I i j).mem (M i j)

/-- Equivalence characterization of `intervalMatrixMem`. -/
@[simp, grind =]
lemma intervalMatrixMem_iff {m n : ℕ} (M_I : IntervalMatrix m n)
    (M : Matrix (Fin m) (Fin n) ℝ) :
    intervalMatrixMem M_I M ↔ ∀ i j, (M_I i j).mem (M i j) := by
  rw [intervalMatrixMem]

/-- Interval matrix minus a scalar matrix: `M_I ⊖ M₀`. -/
def intervalMatrixSubMat {m n : ℕ} (M_I : IntervalMatrix m n)
    (M₀ : Matrix (Fin m) (Fin n) ℝ) : IntervalMatrix m n :=
  Matrix.of fun i j ↦ (M_I i j).sub (NumericalAnalysis.RealInterval.singleton (M₀ i j))

/-- Entrywise formula for `intervalMatrixSubMat`. -/
@[simp, grind =]
lemma intervalMatrixSubMat_apply {m n : ℕ} (M_I : IntervalMatrix m n)
    (M₀ : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    intervalMatrixSubMat M_I M₀ i j =
      (M_I i j).sub (NumericalAnalysis.RealInterval.singleton (M₀ i j)) := by
  rw [intervalMatrixSubMat]; rfl

/-- Soundness of `intervalMatrixSubMat`. -/
theorem intervalMatrixMem_subMat {m n : ℕ} {M_I : IntervalMatrix m n}
    {M M₀ : Matrix (Fin m) (Fin n) ℝ} (hM : intervalMatrixMem M_I M) :
    intervalMatrixMem (intervalMatrixSubMat M_I M₀) (M - M₀) := by
  rw [intervalMatrixMem_iff] at hM ⊢
  intro i j
  rw [intervalMatrixSubMat_apply, Matrix.sub_apply]
  exact (M_I i j).mem_sub (hM i j)
    ((NumericalAnalysis.RealInterval.mem_singleton (M₀ i j) (M₀ i j)).mpr rfl)

/-- Interval matrix-vector product `M_I * B` over a box `B : Box n`. -/
def intervalMatrixMulBox {m n : ℕ} (M_I : IntervalMatrix m n) (B : Box n) : Box m :=
  fun i ↦ intervalSum Finset.univ fun j ↦ (M_I i j).mul (B j)

/-- Coordinatewise formula for `intervalMatrixMulBox`. -/
@[simp, grind =]
lemma intervalMatrixMulBox_apply {m n : ℕ} (M_I : IntervalMatrix m n) (B : Box n)
    (i : Fin m) :
    intervalMatrixMulBox M_I B i = intervalSum Finset.univ fun j ↦ (M_I i j).mul (B j) := by
  rw [intervalMatrixMulBox]

/-- Soundness of `intervalMatrixMulBox`: `M *ᵥ x ∈ boxSet (intervalMatrixMulBox M_I B)`. -/
theorem mem_intervalMatrixMulBox {m n : ℕ} {M_I : IntervalMatrix m n} {B : Box n}
    {M : Matrix (Fin m) (Fin n) ℝ} {x : Fin n → ℝ}
    (hM : intervalMatrixMem M_I M) (hx : boxMem B x) :
    boxMem (intervalMatrixMulBox M_I B) (M *ᵥ x) := by
  rw [intervalMatrixMem_iff] at hM
  rw [boxMem_iff] at hx ⊢
  intro i
  rw [intervalMatrixMulBox_apply, Matrix.mulVec, dotProduct]
  exact mem_intervalSum fun j _ ↦ (M_I i j).mem_mul (hM i j) (hx j)

/-- Interval matrix image `M_I * E_n` of the unit $\ell_\infty$-ball `unitBall n`. -/
def intervalMatrixMulUnitBall {m n : ℕ} (M_I : IntervalMatrix m n) : Box m :=
  intervalMatrixMulBox M_I (fun _ ↦ NumericalAnalysis.RealInterval.unitInterval)

private lemma mul_unitInterval_eq_neg_abs_hi (I : NumericalAnalysis.RealInterval) :
    (I.mul NumericalAnalysis.RealInterval.unitInterval).lo = -I.abs.hi ∧
      (I.mul NumericalAnalysis.RealInterval.unitInterval).hi = I.abs.hi := by
  have hmin : ∀ x : ℝ, Min.min (-x) x = -|x| := fun x ↦ by
    rcases le_total 0 x with hx | hx
    · simp [abs_of_nonneg hx, min_eq_left (by linarith : -x ≤ x)]
    · simp [abs_of_nonpos hx, min_eq_right (by linarith : x ≤ -x)]
  have hmax : ∀ x : ℝ, Max.max (-x) x = |x| := fun x ↦ by
    rcases le_total 0 x with hx | hx
    · simp [abs_of_nonneg hx, max_eq_right (by linarith : -x ≤ x)]
    · simp [abs_of_nonpos hx, max_eq_left (by linarith : x ≤ -x)]
  rw [I.abs_hi_eq_max_abs, I.mul_lo, I.mul_hi,
    NumericalAnalysis.RealInterval.unitInterval_lo,
    NumericalAnalysis.RealInterval.unitInterval_hi]
  simp only [mul_neg_one, mul_one]
  refine ⟨?_, ?_⟩
  · rw [hmin I.lo, hmin I.hi]
    rcases le_total |I.lo| |I.hi| with h | h
    · rw [max_eq_right h, min_eq_right (neg_le_neg h)]
    · rw [max_eq_left h, min_eq_left (neg_le_neg h)]
  · rw [hmax I.lo, hmax I.hi]

/-- Explicit symmetric representation of `intervalMatrixMulUnitBall M_I` as a zero-centered
box with radius `∑ j, (M_I i j).abs.hi`. -/
theorem intervalMatrixMulUnitBall_eq_centerRadiusBox {m n : ℕ} (M_I : IntervalMatrix m n) :
    intervalMatrixMulUnitBall M_I =
      centerRadiusBox 0 (fun i ↦ ∑ j : Fin n, (M_I i j).abs.hi) (fun i ↦
        Finset.sum_nonneg fun j _ ↦ le_trans (abs_nonneg (M_I i j).lo)
          (by rw [(M_I i j).abs_hi_eq_max_abs]; exact le_max_left _ _)) := by
  ext i
  · simp [intervalMatrixMulUnitBall, (mul_unitInterval_eq_neg_abs_hi _).1,
      Finset.sum_neg_distrib]
  · simp [intervalMatrixMulUnitBall, (mul_unitInterval_eq_neg_abs_hi _).2]

/-- Soundness of `intervalMatrixMulUnitBall` for `w ∈ unitBall n`. -/
theorem mem_intervalMatrixMulUnitBall {m n : ℕ} {M_I : IntervalMatrix m n}
    {M : Matrix (Fin m) (Fin n) ℝ} {w : Fin n → ℝ}
    (hM : intervalMatrixMem M_I M) (hw : w ∈ unitBall n) :
    boxMem (intervalMatrixMulUnitBall M_I) (M *ᵥ w) := by
  have hwbox : boxMem (fun _ : Fin n ↦ NumericalAnalysis.RealInterval.unitInterval) w := by
    rw [← mem_boxSet_iff, ← unitBall_eq_boxSet]
    exact hw
  exact mem_intervalMatrixMulBox hM hwbox

/-- Disturbance mismatch box enclosure `([E](Ω_k^x) ⊖ E_k) E_{n_x}`. -/
def distErrorBox {nx : ℕ} (E_box : IntervalMatrix nx nx)
    (E_nom : Matrix (Fin nx) (Fin nx) ℝ) : Box nx :=
  intervalMatrixMulUnitBall (intervalMatrixSubMat E_box E_nom)

/-- Coordinatewise formula for `distErrorBox`. -/
@[simp, grind =]
lemma distErrorBox_apply {nx : ℕ} (E_box : IntervalMatrix nx nx)
    (E_nom : Matrix (Fin nx) (Fin nx) ℝ) (i : Fin nx) :
    distErrorBox E_box E_nom i =
      intervalMatrixMulUnitBall (intervalMatrixSubMat E_box E_nom) i := by
  rw [distErrorBox]

/-- Soundness of `distErrorBox` for `distError E z x w = (E x - E z) *ᵥ w`. -/
theorem distError_mem_distErrorBox {nx : ℕ} {E : (Fin nx → ℝ) → Matrix (Fin nx) (Fin nx) ℝ}
    {E_box : IntervalMatrix nx nx} {z x w : Fin nx → ℝ}
    (hE : intervalMatrixMem E_box (E x)) (hw : w ∈ unitBall nx) :
    distError E z x w ∈ boxSet (distErrorBox E_box (E z)) := by
  rw [mem_boxSet_iff, distError_def, distErrorBox]
  exact mem_intervalMatrixMulUnitBall (intervalMatrixMem_subMat hE) hw

/-- Total residual box enclosure
`[r_lo, r_hi] = [r_lo^lin, r_hi^lin] + [r_lo^dist, r_hi^dist]`. -/
def totalResidualBox {nx : ℕ} (r_lin : Box nx) (E_box : IntervalMatrix nx nx)
    (E_nom : Matrix (Fin nx) (Fin nx) ℝ) : Box nx :=
  boxAdd r_lin (distErrorBox E_box E_nom)

/-- Coordinatewise formula for `totalResidualBox`. -/
@[simp, grind =]
lemma totalResidualBox_apply {nx : ℕ} (r_lin : Box nx) (E_box : IntervalMatrix nx nx)
    (E_nom : Matrix (Fin nx) (Fin nx) ℝ) (i : Fin nx) :
    totalResidualBox r_lin E_box E_nom i =
      boxAdd r_lin (distErrorBox E_box E_nom) i := by
  rw [totalResidualBox]

/-- Center map `c̄ = ½ (r_lo + r_hi)` associated with a residual box `r_box`. -/
noncomputable def zonoMapCenter {nx : ℕ} (r_box : Box nx) : Fin nx → ℝ :=
  fun i ↦ (r_box i).mid

/-- Explicit endpoint formula for `zonoMapCenter`. -/
@[simp, grind =]
lemma zonoMapCenter_apply {nx : ℕ} (r_box : Box nx) (i : Fin nx) :
    zonoMapCenter r_box i = ((r_box i).lo + (r_box i).hi) / 2 := by
  rw [zonoMapCenter, NumericalAnalysis.RealInterval.mid_def]

/-- Generator matrix `R̄ = ½ diag(r_hi - r_lo)` associated with a residual box `r_box`. -/
noncomputable def zonoMapRadius {nx : ℕ} (r_box : Box nx) : Matrix (Fin nx) (Fin nx) ℝ :=
  Matrix.diagonal fun i ↦ (r_box i).rad

/-- Explicit half-width diagonal formula for `zonoMapRadius`. -/
theorem zonoMapRadius_eq {nx : ℕ} (r_box : Box nx) :
    zonoMapRadius r_box =
      (1 / 2 : ℝ) • Matrix.diagonal fun i ↦ (r_box i).hi - (r_box i).lo := by
  ext i j
  rw [zonoMapRadius, Matrix.smul_apply, smul_eq_mul]
  rcases eq_or_ne i j with rfl | hij
  · simp [NumericalAnalysis.RealInterval.rad_def]; ring
  · simp [hij]

/-- Exact equality between a box `r_box` and its diagonal zonotope representation. -/
theorem boxSet_eq_zonoMap {nx : ℕ} (r_box : Box nx) :
    boxSet r_box = zonoSet (zonoMapCenter r_box) (zonoMapRadius r_box) :=
  boxSet_eq_zonoSet r_box

/-- Combined zonotope center mapping `Γ_c` for the residual error box. -/
noncomputable def gammaCenter {nx : ℕ} (r_lin : Box nx) (E_box : IntervalMatrix nx nx)
    (E_nom : Matrix (Fin nx) (Fin nx) ℝ) : Fin nx → ℝ :=
  zonoMapCenter (totalResidualBox r_lin E_box E_nom)

/-- Definitional formula for `gammaCenter`. -/
theorem gammaCenter_def {nx : ℕ} (r_lin : Box nx) (E_box : IntervalMatrix nx nx)
    (E_nom : Matrix (Fin nx) (Fin nx) ℝ) :
    gammaCenter r_lin E_box E_nom = zonoMapCenter (totalResidualBox r_lin E_box E_nom) := by
  rw [gammaCenter]

/-- Combined zonotope generator mapping `Γ_r` for the residual error box. -/
noncomputable def gammaRadius {nx : ℕ} (r_lin : Box nx) (E_box : IntervalMatrix nx nx)
    (E_nom : Matrix (Fin nx) (Fin nx) ℝ) : Matrix (Fin nx) (Fin nx) ℝ :=
  zonoMapRadius (totalResidualBox r_lin E_box E_nom)

/-- Definitional formula for `gammaRadius`. -/
theorem gammaRadius_def {nx : ℕ} (r_lin : Box nx) (E_box : IntervalMatrix nx nx)
    (E_nom : Matrix (Fin nx) (Fin nx) ℝ) :
    gammaRadius r_lin E_box E_nom = zonoMapRadius (totalResidualBox r_lin E_box E_nom) := by
  rw [gammaRadius]

/-- Soundness of the zonotopic residual enclosure `Γ_c ⊕ Γ_r E_{n_x}` for `residualError`. -/
theorem residualError_mem_zonoMap {nx nu : ℕ}
    {f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {E : (Fin nx → ℝ) → Matrix (Fin nx) (Fin nx) ℝ}
    {A : Matrix (Fin nx) (Fin nx) ℝ} {B : Matrix (Fin nx) (Fin nu) ℝ}
    {z x : Fin nx → ℝ} {v u : Fin nu → ℝ} {w : Fin nx → ℝ}
    {r_lin : Box nx} {E_box : IntervalMatrix nx nx}
    (hlin : linError f A B z x v u ∈ boxSet r_lin)
    (hE : intervalMatrixMem E_box (E x))
    (hw : w ∈ unitBall nx) :
    residualError f E A B z x v u w ∈
      zonoSet (gammaCenter r_lin E_box (E z)) (gammaRadius r_lin E_box (E z)) := by
  rw [gammaCenter_def, gammaRadius_def, ← boxSet_eq_zonoMap, mem_boxSet_iff, residualError_def]
  exact boxMem_boxAdd ((mem_boxSet_iff).mp hlin)
    ((mem_boxSet_iff).mp (distError_mem_distErrorBox hE hw))

/-- Combined Minkowski-sum zonotope inclusion for `totalError = E(z) w + residualError`:
`totalError` belongs to `Γ_c ⊕ [E(z)  Γ_r] E_{2 n_x}`. -/
theorem totalError_mem_combinedZonoMap {nx nu : ℕ}
    {f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {E : (Fin nx → ℝ) → Matrix (Fin nx) (Fin nx) ℝ}
    {A : Matrix (Fin nx) (Fin nx) ℝ} {B : Matrix (Fin nx) (Fin nu) ℝ}
    {z x : Fin nx → ℝ} {v u : Fin nu → ℝ} {w : Fin nx → ℝ}
    {r_lin : Box nx} {E_box : IntervalMatrix nx nx}
    (hlin : linError f A B z x v u ∈ boxSet r_lin)
    (hE : intervalMatrixMem E_box (E x))
    (hw : w ∈ unitBall nx) :
    totalError f E A B z x v u w ∈
      zonoSet (gammaCenter r_lin E_box (E z))
        (Matrix.of fun i (k : Fin (nx + nx)) ↦
          (Matrix.fromCols (E z) (gammaRadius r_lin E_box (E z))) i
            (finSumFinEquiv.symm k)) := by
  have hsum := zonoSet_add_zonoSet (0 : Fin nx → ℝ) (gammaCenter r_lin E_box (E z))
    (E z) (gammaRadius r_lin E_box (E z))
  rw [zero_add] at hsum
  rw [← hsum, totalError_def]
  refine Set.add_mem_add ?_ (residualError_mem_zonoMap hlin hE hw)
  rw [mem_zonoSet_iff]
  exact ⟨w, hw, by simp⟩

/-- End-to-end neural-dynamics zonotopic residual guarantee: given CROWN affine bounds on the
augmented map `α ↦ f (splitState α) (splitInput α)` over box `A_box` containing `(z, v)` and
`(x, u)`, `residualError` at the Jacobian linearization `(A(z,v), B(z,v))` lies in the
zonotope `(Γ_c, Γ_r)` built from `crownRemainderBox`. -/
theorem neural_residualError_mem_zonoMap {nx nu : ℕ}
    {f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {E : (Fin nx → ℝ) → Matrix (Fin nx) (Fin nx) ℝ}
    {A_box : Box (nx + nu)} {z x : Fin nx → ℝ} {v u : Fin nu → ℝ} {w : Fin nx → ℝ}
    {W_lo W_hi : Matrix (Fin nx) (Fin (nx + nu)) ℝ} {b_lo b_hi : Fin nx → ℝ}
    {E_box : IntervalMatrix nx nx}
    (hf : DifferentiableAt ℝ (fun q : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f q.1 q.2) (z, v))
    (hzv : boxMem A_box (concatStateInput z v))
    (hxuv : boxMem A_box (concatStateInput x u))
    (hbound : SatisfiesAffineBounds (fun α ↦ f (splitState α) (splitInput α))
      A_box W_lo W_hi b_lo b_hi)
    (hE : intervalMatrixMem E_box (E x))
    (hw : w ∈ unitBall nx) :
    let r_lin := crownRemainderBox (fun α ↦ f (splitState α) (splitInput α))
      A_box (concatStateInput z v) W_lo W_hi b_lo b_hi hzv hbound
    residualError f E (linearizationA f z v) (linearizationB f z v) z x v u w ∈
      zonoSet (gammaCenter r_lin E_box (E z)) (gammaRadius r_lin E_box (E z)) := by
  intro r_lin
  have hlin :
      linError f (linearizationA f z v) (linearizationB f z v) z x v u ∈ boxSet r_lin := by
    rw [linError_eq_taylorRemainderVec hf]
    exact crown_remainder_interval hzv hbound hxuv
  exact residualError_mem_zonoMap hlin hE hw

/-! ### Concrete two-layer ReLU ANN non-vacuity and negative witnesses -/

/-- First affine layer `ℝ² → ℝ²` of the concrete two-layer ReLU witness network, mapping
`(α₀, α₁) ↦ (α₀ + α₁, α₀ - α₁)`. -/
def witnessReluLayer1 : NeuralNetwork.AffineLayer 2 2 where
  weight := !![1, 1; 1, -1]
  bias := 0

/-- Second affine layer `ℝ² → ℝ¹` of the concrete two-layer ReLU witness network, summing the two
hidden activations. -/
def witnessReluLayer2 : NeuralNetwork.AffineLayer 2 1 where
  weight := !![1, 1]
  bias := 0

/-- Chain of affine layers for the concrete two-layer ReLU witness network `ℝ² → ℝ² → ℝ¹`. -/
def witnessReluChain : NeuralNetwork.ANNChain 2 1 :=
  NeuralNetwork.ANNChain.cons witnessReluLayer1 (NeuralNetwork.ANNChain.single witnessReluLayer2)

/-- Concrete two-layer ReLU neural network `Φ : ℝ² → ℝ² → ℝ¹` realizing
`(α₀, α₁) ↦ relu (α₀ + α₁) + relu (α₀ - α₁)`. -/
def witnessReluANN : NeuralNetwork.ANN :=
  ⟨2, 1, witnessReluChain⟩

/-- Unit hypercube input box `[-1, 1]²` for the concrete two-layer ReLU witness. -/
def witnessInputBox : Box 2 :=
  fun _ ↦ NumericalAnalysis.RealInterval.unitInterval

/-- Nominal expansion point `αtilde = (0, 1)` inside `[-1, 1]²`, where the first hidden ReLU
neuron is active (`+1`) and the second is inactive (`-1`). -/
def witnessNominal : Fin 2 → ℝ := ![0, 1]

/-- Membership of `witnessNominal` in `witnessInputBox`. -/
lemma witnessNominal_mem_witnessInputBox : boxMem witnessInputBox witnessNominal := by
  rw [boxMem_iff]
  intro i
  fin_cases i <;> simp [witnessInputBox, witnessNominal,
    NumericalAnalysis.RealInterval.mem_unitInterval_iff_abs]

private lemma witnessReluChain_realize_eq (α : Fin 2 → ℝ) (i : Fin 1) :
    witnessReluChain.realize NeuralNetwork.relu α i =
      NeuralNetwork.relu (α 0 + α 1) + NeuralNetwork.relu (α 0 - α 1) := by
  fin_cases i
  simp only [witnessReluChain, NeuralNetwork.ANNChain.realize_cons,
    NeuralNetwork.ANNChain.realize_single, witnessReluLayer1, witnessReluLayer2,
    NeuralNetwork.AffineLayer.eval_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Pi.add_apply, Pi.zero_apply, add_zero, NeuralNetwork.multidimAct_apply, Fin.isValue]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring_nf

private lemma hasFDerivAt_witnessReluChain :
    HasFDerivAt (witnessReluChain.realize NeuralNetwork.relu)
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)
      witnessNominal := by
  let L : (Fin 2 → ℝ) →L[ℝ] (Fin 1 → ℝ) :=
    ContinuousLinearMap.pi fun _ : Fin 1 ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  refine L.hasFDerivAt.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds witnessNominal (by norm_num : (0 : ℝ) < 1 / 2)] with α hα
  rw [Metric.mem_ball, dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1 / 2)] at hα
  have habs0 := abs_lt.mp (by simpa [witnessNominal, Real.dist_eq] using hα 0)
  have habs1 := abs_lt.mp (by simpa [witnessNominal, Real.dist_eq] using hα 1)
  ext i
  rw [witnessReluChain_realize_eq, NeuralNetwork.relu_eq_self_of_nonneg (by linarith),
    NeuralNetwork.relu_eq_zero_of_nonpos (by linarith), add_zero]
  fin_cases i; simp [L]

private lemma jacobianAt_witnessReluChain :
    jacobianAt (witnessReluChain.realize NeuralNetwork.relu) witnessNominal = !![1, 1] := by
  ext i j
  fin_cases i
  rw [jacobianAt_apply, hasFDerivAt_witnessReluChain.fderiv]
  fin_cases j <;> simp

private lemma witness_crown_bounds :
    let Φ : NeuralNetwork.ANN := ⟨2, 1, witnessReluChain⟩
    let B := crownANNBounds reluBox reluCrownRelax Φ witnessInputBox
    B.slopeLo = !![2, 0] ∧ B.slopeHi = !![1, 0] ∧ B.biasHi = ![2] := by
  intro Φ B
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i; fin_cases j
    · dsimp only [B, crownANNBounds, crownChainBounds, Φ, witnessReluChain, witnessReluLayer1,
        witnessReluLayer2, crownPullAffineLayer, crownBackpropActivation, reluCrownRelax,
        reluBox, posPart, negPart]
      simp [Matrix.mul_apply, Fin.sum_univ_two, witnessInputBox]; norm_num
    · dsimp only [B, crownANNBounds, crownChainBounds, Φ, witnessReluChain, witnessReluLayer1,
        witnessReluLayer2, crownPullAffineLayer, crownBackpropActivation, reluCrownRelax,
        reluBox, posPart, negPart]
      simp [Matrix.mul_apply, Fin.sum_univ_two, witnessInputBox]
  · ext i j; fin_cases i; fin_cases j
    · dsimp only [B, crownANNBounds, crownChainBounds, Φ, witnessReluChain, witnessReluLayer1,
        witnessReluLayer2, crownPullAffineLayer, crownBackpropActivation, reluCrownRelax,
        reluBox, posPart, negPart]
      simp [Matrix.mul_apply, Fin.sum_univ_two, witnessInputBox]; norm_num
    · dsimp only [B, crownANNBounds, crownChainBounds, Φ, witnessReluChain, witnessReluLayer1,
        witnessReluLayer2, crownPullAffineLayer, crownBackpropActivation, reluCrownRelax,
        reluBox, posPart, negPart]
      simp [Matrix.mul_apply, Fin.sum_univ_two, witnessInputBox]
  · ext i; fin_cases i
    dsimp only [B, crownANNBounds, crownChainBounds, Φ, witnessReluChain, witnessReluLayer1,
      witnessReluLayer2, crownPullAffineLayer, crownBackpropActivation, reluCrownRelax,
      reluBox, posPart, negPart]
    simp [Fin.sum_univ_two, witnessInputBox]; norm_num

/-- Non-vacuity witness: the two-layer ReLU network `witnessReluANN` on `[-1, 1]²` around
`αtilde = (0, 1)` together with state-dependent disturbance matrix `E(x) = [[1 + x₀ / 2]]`
exhibits distinct CROWN bounds (`slopeLo ≠ slopeHi`), nonzero CROWN remainder bounds, off-center
zonotope `(Γ_c, Γ_r)`, containment of concrete disturbed residual and total errors, and strict
exclusion of an out-of-set point. -/
theorem witness_neuralLEB_nonvacuous :
    let Φ : NeuralNetwork.ANN := ⟨2, 1, witnessReluChain⟩
    let p := Φ.realize NeuralNetwork.relu
    let B := crownANNBounds reluBox reluCrownRelax Φ witnessInputBox
    let r_lin := crownRemainderBox p witnessInputBox witnessNominal
      B.slopeLo B.slopeHi B.biasLo B.biasHi witnessNominal_mem_witnessInputBox
      (crown_relu_sound Φ witnessInputBox)
    let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
      fun x u ↦ fun _ ↦ NeuralNetwork.relu (x 0 + u 0) + NeuralNetwork.relu (x 0 - u 0)
    let E : (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ :=
      fun x ↦ Matrix.of fun _ _ ↦ 1 + x 0 / 2
    let E_box : IntervalMatrix 1 1 :=
      Matrix.of fun _ _ ↦ ⟨1 / 2, 3 / 2, by norm_num⟩
    let z : Fin 1 → ℝ := ![0]
    let v : Fin 1 → ℝ := ![1]
    let x : Fin 1 → ℝ := ![-1]
    let u : Fin 1 → ℝ := ![-1]
    let w : Fin 1 → ℝ := ![-1]
    Φ = witnessReluANN ∧
      SatisfiesAffineBounds p witnessInputBox B.slopeLo B.slopeHi B.biasLo B.biasHi ∧
      B.slopeLo ≠ B.slopeHi ∧
      jacobianAt p witnessNominal = !![1, 1] ∧
      (0 : Fin 1 → ℝ) ∈ boxSet r_lin ∧
      residualError f E (linearizationA f z v) (linearizationB f z v) z x v u w ∈
        zonoSet (gammaCenter r_lin E_box (E z)) (gammaRadius r_lin E_box (E z)) ∧
      totalError f E (linearizationA f z v) (linearizationB f z v) z x v u w ∈
        zonoSet (gammaCenter r_lin E_box (E z))
          (Matrix.of fun i (k : Fin (1 + 1)) ↦
            (Matrix.fromCols (E z) (gammaRadius r_lin E_box (E z))) i
              (finSumFinEquiv.symm k)) ∧
      ![(10 : ℝ)] ∉
        zonoSet (gammaCenter r_lin E_box (E z)) (gammaRadius r_lin E_box (E z)) := by
  intro Φ p B r_lin f E E_box z v x u w
  have hp_eq : p = witnessReluChain.realize NeuralNetwork.relu := rfl
  have hB := witness_crown_bounds
  have hneq : B.slopeLo ≠ B.slopeHi := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    rw [hB.1, hB.2.1] at h00
    norm_num at h00
  have hfx : HasFDerivAt (fun y : Fin 1 → ℝ ↦ f y v)
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) z := by
    let Lx : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) :=
      ContinuousLinearMap.pi fun _ : Fin 1 ↦
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
    have hL : HasFDerivAt (fun y : Fin 1 → ℝ ↦ Lx y + ![1]) Lx z := by
      have hadd := Lx.hasFDerivAt.add (hasFDerivAt_const (![1] : Fin 1 → ℝ) z)
      rw [add_zero] at hadd
      exact hadd
    refine hL.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds z (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
    rw [Metric.mem_ball, dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1 / 2)] at hy
    have hy0 := abs_lt.mp (by simpa [z, Real.dist_eq] using hy 0)
    have hv0 : v 0 = 1 := rfl
    ext i; fin_cases i
    dsimp only [f]; rw [hv0]
    rw [NeuralNetwork.relu_eq_self_of_nonneg (by linarith),
      NeuralNetwork.relu_eq_zero_of_nonpos (by linarith), add_zero]
    simp [Lx]
  have hfu : HasFDerivAt (fun y : Fin 1 → ℝ ↦ f z y)
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) v := by
    let Lu : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) :=
      ContinuousLinearMap.pi fun _ : Fin 1 ↦
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
    refine Lu.hasFDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds v (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
    rw [Metric.mem_ball, dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1 / 2)] at hy
    have hy0 := abs_lt.mp (by simpa [v, Real.dist_eq] using hy 0)
    have hz0 : z 0 = 0 := rfl
    ext i; fin_cases i
    dsimp only [f]; rw [hz0, zero_add, zero_sub]
    rw [NeuralNetwork.relu_eq_self_of_nonneg (by linarith),
      NeuralNetwork.relu_eq_zero_of_nonpos (by linarith), add_zero]
    simp [Lu]
  have hlinA : linearizationA f z v = !![1] := by
    ext i j; fin_cases i; fin_cases j
    rw [linearizationA_apply, hfx.fderiv]; simp
  have hlinB : linearizationB f z v = !![1] := by
    ext i j; fin_cases i; fin_cases j
    rw [linearizationB_apply, hfu.fderiv]; simp
  have hxu_mem : boxMem witnessInputBox (![-1, -1] : Fin 2 → ℝ) := by
    rw [boxMem_iff]; intro i
    fin_cases i <;>
      simp [witnessInputBox, NumericalAnalysis.RealInterval.mem_unitInterval_iff_abs]
  have hlin_mem : linError f (linearizationA f z v) (linearizationB f z v) z x v u ∈
      boxSet r_lin := by
    have hrem_mem := crown_remainder_interval witnessNominal_mem_witnessInputBox
      (crown_relu_sound Φ witnessInputBox) hxu_mem
    have heq : linError f (linearizationA f z v) (linearizationB f z v) z x v u =
        taylorRemainderVec p ![-1, -1] witnessNominal := by
      ext i; fin_cases i
      rw [linError_apply, hlinA, hlinB, taylorRemainderVec_apply, ← jacobianAt_mulVec, hp_eq,
        jacobianAt_witnessReluChain, witnessReluChain_realize_eq, witnessReluChain_realize_eq]
      simp only [f, x, u, z, v, witnessNominal, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
        Fin.isValue, Pi.sub_apply]
      rw [Fin.sum_univ_two]
      norm_num [NeuralNetwork.relu_def]
    rw [heq]; exact hrem_mem
  have hE : intervalMatrixMem E_box (E x) := by
    rw [intervalMatrixMem_iff]; intro i j; fin_cases i; fin_cases j
    simp [E_box, E, x, NumericalAnalysis.RealInterval.mem_def]; norm_num
  have hw : w ∈ unitBall 1 := by
    rw [mem_unitBall_iff]; intro i; fin_cases i; simp [w]
  refine ⟨rfl, crown_relu_sound Φ witnessInputBox, hneq, hp_eq ▸ jacobianAt_witnessReluChain,
    zero_mem_crownRemainderBox witnessNominal_mem_witnessInputBox _,
    residualError_mem_zonoMap hlin_mem hE hw, totalError_mem_combinedZonoMap hlin_mem hE hw, ?_⟩
  rw [gammaCenter_def, gammaRadius_def, ← boxSet_eq_zonoMap, mem_boxSet_iff, boxMem_iff]
  intro h10
  have hhi := (h10 0).2
  dsimp only [r_lin] at hhi
  simp only [totalResidualBox_apply, boxAdd_apply, NumericalAnalysis.RealInterval.add_hi,
    crownRemainderBox_hi, crownRemHighBox, affineMapBox_hi, distErrorBox_apply,
    intervalMatrixMulUnitBall_eq_centerRadiusBox, centerRadiusBox_apply,
    NumericalAnalysis.RealInterval.ofMidRad_hi, Pi.zero_apply, zero_add] at hhi
  have hrem_hi :
      ((∑ j : Fin 2, Max.max ((B.slopeHi - jacobianAt p witnessNominal) 0 j *
          (witnessInputBox j).lo)
        ((B.slopeHi - jacobianAt p witnessNominal) 0 j * (witnessInputBox j).hi)) +
        (jacobianAt p witnessNominal *ᵥ witnessNominal - p witnessNominal + B.biasHi) 0) = 3 := by
    rw [hB.2.1, hB.2.2, hp_eq, jacobianAt_witnessReluChain, Fin.sum_univ_two]
    simp only [witnessInputBox, NumericalAnalysis.RealInterval.unitInterval_lo,
      NumericalAnalysis.RealInterval.unitInterval_hi, Fin.isValue, Matrix.sub_apply,
      Pi.add_apply, Pi.sub_apply, Matrix.mulVec, dotProduct, witnessNominal]
    rw [Fin.sum_univ_two, witnessReluChain_realize_eq]
    norm_num [NeuralNetwork.relu_def]
  have hdist_hi : (∑ j : Fin 1, (intervalMatrixSubMat E_box (E z) 0 j).abs.hi) = 1 / 2 := by
    simp [E_box, E, z, NumericalAnalysis.RealInterval.abs_hi]; norm_num
  have h10_0 : (![(10 : ℝ)] 0) = 10 := rfl
  linarith [hrem_hi, hdist_hi, h10_0]

end Papers.arxiv_2607_01203
