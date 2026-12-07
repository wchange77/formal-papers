module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franz Achleitner, Anton Arnold, Ansgar
   Jüngel, "Hypocoercivity for Linear ODEs and Strong Stability for Runge--Kutta Methods",
   arXiv:2310.19758, https://arxiv.org/abs/2310.19758. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import PaperLib.NumericalAnalysis.TimeIntegration.AlgebraicStability
public import PaperLib.NumericalAnalysis.TimeIntegration.PerturbedRungeKutta
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Papers.arxiv_2310_19758.Hypocoercivity

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit Runge--Kutta Methods, Stability Polynomials, and Strong Stability Notions

This module formalizes the Runge--Kutta setup, stability polynomial representation, strong
stability definitions, and inner-product norm counterexample of Section 2 of Achleitner, Arnold,
and Jüngel (`arXiv:2310.19758`):
1. Complex-coefficient Butcher tableaus `ComplexButcherTableau s` (with canonical embedding
   `ComplexButcherTableau.ofReal` from `ButcherTableau s`), explicit stage recursion
   `\eqref{1.RK}`, stability polynomial $R(z)$ (`\eqref{1.R}`), and order conditions `HasOrder`.
2. Equivalence of `rkStepVec` with $R(\tau\mathbf{L}) u^0$ and bridge lemmas connecting
   `ComplexButcherTableau.ofReal` with `ButcherTableau.explicitStep`,
   `ButcherTableau.IsLinearAutonomousOrder`, and `ButcherTableau.stabilityFunction`.
3. Strong stability (`\label{def.stab}`), the class $\mathcal{L}_{AS}^m$ (`\label{prop:LASm}`),
   and the formal counterexample `prop_lasm_arbitrary_p_counterexample` showing that Proposition 3
   requires either $\mathbf{P} = \mathbf{I}$ or a $\mathbf{P}$-adapted hypocoercivity index.

## Main declarations

* `ComplexButcherTableau`, `ComplexButcherTableau.ofReal`, `ComplexButcherTableau.IsExplicit`
* `ComplexButcherTableau.rkStageVec`, `ComplexButcherTableau.rkStepVec`,
  `ComplexButcherTableau.ofReal_rkStepVec_eq_explicitStep`
* `ComplexButcherTableau.iterStageCoeffC`, `ComplexButcherTableau.stabilityPoly`,
  `ComplexButcherTableau.rkStepVec_eq_aeval`
* `truncExpPoly`, `truncExpMat`, `ComplexButcherTableau.HasOrder`,
  `ComplexButcherTableau.hasOrder_iff_stabilityPoly_eq`,
  `ComplexButcherTableau.stabilityPoly_eq_truncExpPoly_of_eq_stages`
* `SatisfiesLyapunovWrt`, `IsStronglyStableWrtClass`, `IsStronglyStable`,
  `IsStronglyStableEuclideanWrtClass`, `LASm`, `prop_lasm_arbitrary_p_counterexample`

## Source correspondence

* `RK-kreta_arXiv.tex`
  (`\section{Strong stability for Runge--Kutta methods}`):
  - `\label{1.RK}` -> `ComplexButcherTableau`, `ComplexButcherTableau.rkStageVec`,
    `ComplexButcherTableau.rkStepVec`
  - `\label{1.R}`, `\label{defR}` -> `ComplexButcherTableau.stabilityPoly`, `truncExpPoly`,
    `truncExpMat`, `ComplexButcherTableau.HasOrder`,
    `ComplexButcherTableau.hasOrder_iff_stabilityPoly_eq`,
    `ComplexButcherTableau.stabilityPoly_eq_truncExpPoly_of_eq_stages`
  - `\label{def.stab}` -> `lyapunovNormSq`, `SatisfiesLyapunovWrt`, `IsStronglyStableWrtClass`,
    `IsStronglyStable`, `IsStronglyStableEuclideanWrtClass`
  - `\label{prop:LASm}` -> `LASm`, `prop_lasm_arbitrary_p_counterexample`

## Formalization notes

* In Definition 2(b) (`\label{def.stab}`) and Proposition 3 (`\label{prop:LASm}`), quantifying over
  *arbitrary* $\mathbf{P} > 0$ satisfying $\mathbf{L}^* \mathbf{P} + \mathbf{P} \mathbf{L} \le 0$
  while defining $\mathcal{L}_{AS}^m$ with respect to the Euclidean inner product fails already
  for forward Euler ($p = s = 1$, $m = 0$) on $n = 2$ (`prop_lasm_arbitrary_p_counterexample`);
  see `README.md#formalization-notes` §1.
-/

public section

namespace Papers.arxiv_2310_19758

open scoped ComplexOrder Matrix

/-! ### 1. Complex Butcher Tableaus and Explicit Runge--Kutta Stages (`\eqref{1.RK}`) -/

section TableauDefs

/-- An $s$-stage Runge--Kutta Butcher tableau $(a_{ij}, b_i, c_i)$ with complex coefficients,
matching `\eqref{1.RK}`. -/
@[ext]
structure ComplexButcherTableau (s : ℕ) where
  /-- Runge--Kutta coefficient matrix $(a_{ij})_{1 \le i,j \le s} \in \mathbb{C}^{s \times s}$. -/
  matrix : Matrix (Fin s) (Fin s) ℂ
  /-- Quadrature weights $(b_i)_{1 \le i \le s} \in \mathbb{C}^s$. -/
  weights : Fin s → ℂ
  /-- Stage nodes $(c_i)_{1 \le i \le s} \in \mathbb{C}^s$. -/
  nodes : Fin s → ℂ

namespace ComplexButcherTableau

/-- Canonical embedding of a real `ButcherTableau s` as a `ComplexButcherTableau s`. -/
@[expose] def ofReal {s : ℕ} (T : ButcherTableau s) : ComplexButcherTableau s where
  matrix := T.complexMatrix
  weights := T.complexWeights
  nodes := fun i ↦ (T.nodes i : ℂ)

@[simp]
theorem ofReal_matrix {s : ℕ} (T : ButcherTableau s) :
    (ofReal T).matrix = T.complexMatrix :=
  rfl

@[simp]
theorem ofReal_weights {s : ℕ} (T : ButcherTableau s) :
    (ofReal T).weights = T.complexWeights :=
  rfl

@[simp]
theorem ofReal_nodes {s : ℕ} (T : ButcherTableau s) (i : Fin s) :
    (ofReal T).nodes i = (T.nodes i : ℂ) :=
  rfl

/-- A complex Butcher tableau is *explicit* if $a_{ij} = 0$ for all $i \le j$. -/
def IsExplicit {s : ℕ} (T : ComplexButcherTableau s) : Prop :=
  ∀ i j : Fin s, i.1 ≤ j.1 → T.matrix i j = 0

/-- `ComplexButcherTableau.ofReal T` is explicit if and only if `T` is explicit. -/
theorem ofReal_isExplicit_iff {s : ℕ} (T : ButcherTableau s) :
    (ofReal T).IsExplicit ↔ T.IsExplicit := by
  simp only [IsExplicit, ButcherTableau.isExplicit_iff, ofReal_matrix,
    ButcherTableau.complexMatrix_apply, Complex.ofReal_eq_zero, Fin.le_iff_val_le_val]

/-- Well-founded auxiliary recursion computing stage $k < s$ of an explicit Runge--Kutta scheme
applied to $u' = \mathbf{L} u$ with time step $\tau$ and initial vector $u^0$. -/
@[expose] def rkStageAux {s n : ℕ} (T : ComplexButcherTableau s)
    (L : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ) (u₀ : Fin n → ℂ) :
    ∀ k : ℕ, k < s → (Fin n → ℂ)
  | k, hk =>
    L *ᵥ (u₀ + (τ : ℂ) • ∑ j ∈ (Finset.univ.filter fun j : Fin s ↦ j.1 < k).attach,
      T.matrix ⟨k, hk⟩ j.1 •
        rkStageAux T L τ u₀ j.1.1 j.1.2)
termination_by k => k
decreasing_by
  exact (Finset.mem_filter.mp j.2).2

private lemma rkStageAux_eq {s n : ℕ} (T : ComplexButcherTableau s)
    (L : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ) (u₀ : Fin n → ℂ) (k : ℕ) (hk : k < s) :
    rkStageAux T L τ u₀ k hk =
      L *ᵥ (u₀ + (τ : ℂ) • ∑ j : Fin s with j.1 < k,
        T.matrix ⟨k, hk⟩ j • rkStageAux T L τ u₀ j.1 j.2) := by
  rw [rkStageAux]
  congr 3
  exact Finset.sum_attach (Finset.univ.filter fun j : Fin s ↦ j.1 < k)
    fun j ↦ T.matrix ⟨k, hk⟩ j • rkStageAux T L τ u₀ j.1 j.2

/-- Stage vectors $K_i^1 \in \mathbb{C}^n$ ($i = 1, \dots, s$) of the explicit Runge--Kutta method
`\eqref{1.RK}` applied to $u' = \mathbf{L} u$ with step $\tau$ and initial data $u^0$. -/
@[expose] def rkStageVec {s n : ℕ} (T : ComplexButcherTableau s) (L : Matrix (Fin n) (Fin n) ℂ)
    (τ : ℝ) (u₀ : Fin n → ℂ) (i : Fin s) : Fin n → ℂ :=
  rkStageAux T L τ u₀ i.1 i.2

/-- Explicit stage recurrence `\eqref{1.RK}`: for an explicit tableau,
$K_i^1 = \mathbf{L}(u^0 + \tau \sum_{j=1}^{s} a_{ij} K_j^1)$. -/
theorem rkStageVec_apply {s n : ℕ} {T : ComplexButcherTableau s} (hT : T.IsExplicit)
    (L : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ) (u₀ : Fin n → ℂ) (i : Fin s) :
    T.rkStageVec L τ u₀ i =
      L *ᵥ (u₀ + (τ : ℂ) • ∑ j : Fin s, T.matrix i j • T.rkStageVec L τ u₀ j) := by
  dsimp only [rkStageVec]
  rw [rkStageAux_eq]
  congr 3
  refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
  have hij : i.1 ≤ j.1 :=
    not_lt.mp fun hlt ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
  simp [hT i j hij]

/-- One step $u^1 = u^0 + \tau \sum_{i=1}^s b_i K_i^1$ (`\eqref{1.RK}`) of a Runge--Kutta scheme
applied to $u' = \mathbf{L} u$. -/
@[expose] def rkStepVec {s n : ℕ} (T : ComplexButcherTableau s) (L : Matrix (Fin n) (Fin n) ℂ)
    (τ : ℝ) (u₀ : Fin n → ℂ) : Fin n → ℂ :=
  u₀ + (τ : ℂ) • ∑ i : Fin s, T.weights i • T.rkStageVec L τ u₀ i

/-- Definitional unfolding of `rkStepVec`. -/
theorem rkStepVec_def {s n : ℕ} (T : ComplexButcherTableau s) (L : Matrix (Fin n) (Fin n) ℂ)
    (τ : ℝ) (u₀ : Fin n → ℂ) :
    T.rkStepVec L τ u₀ = u₀ + (τ : ℂ) • ∑ i : Fin s, T.weights i • T.rkStageVec L τ u₀ i :=
  rfl

/-- For a real `ButcherTableau s`, `ComplexButcherTableau.ofReal` agrees with
`ButcherTableau.explicitStep` on `u ↦ L *ᵥ u`. -/
theorem ofReal_rkStepVec_eq_explicitStep {s n : ℕ} (T : ButcherTableau s)
    (L : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ) (u₀ : Fin n → ℂ) :
    (ofReal T).rkStepVec L τ u₀ = T.explicitStep (fun u ↦ L *ᵥ u) τ u₀ := by
  have hstages : ∀ (k : ℕ) (hk : k < s),
      (ofReal T).rkStageVec L τ u₀ ⟨k, hk⟩ =
        L *ᵥ T.explicitStages (fun u ↦ L *ᵥ u) τ u₀ ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      dsimp only [rkStageVec]
      rw [rkStageAux_eq, ButcherTableau.explicitStages_apply]
      congr 1
      have hfilter :
          (∑ j : Fin s,
            if j.1 < (⟨k, hk⟩ : Fin s).1 then
              T.matrix ⟨k, hk⟩ j • (L *ᵥ T.explicitStages (fun u ↦ L *ᵥ u) τ u₀ j)
            else 0) =
          ∑ j : Fin s with j.1 < k,
            T.matrix ⟨k, hk⟩ j • (L *ᵥ T.explicitStages (fun u ↦ L *ᵥ u) τ u₀ j) := by
        rw [← Finset.sum_filter]
      rw [hfilter]
      have hsmul :
          (τ : ℂ) • ∑ j : Fin s with j.1 < k,
            (ofReal T).matrix ⟨k, hk⟩ j • rkStageAux (ofReal T) L τ u₀ j.1 j.2 =
          τ • ∑ j : Fin s with j.1 < k,
            T.matrix ⟨k, hk⟩ j • (L *ᵥ T.explicitStages (fun u ↦ L *ᵥ u) τ u₀ j) := by
        rw [← Complex.coe_algebraMap, IsScalarTower.algebraMap_smul ℂ τ,
          Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j.1 < k := (Finset.mem_filter.mp hj).2
        have hih := ih j.1 hjk j.2
        dsimp only [rkStageVec] at hih
        rw [ofReal_matrix, ButcherTableau.complexMatrix_apply, hih,
          ← Complex.coe_algebraMap, IsScalarTower.algebraMap_smul ℂ (T.matrix ⟨k, hk⟩ j),
          smul_smul]
      rw [hsmul]
  rw [rkStepVec_def, ButcherTableau.explicitStep_apply, ButcherTableau.stageOut_apply]
  congr 1
  rw [← Complex.coe_algebraMap, IsScalarTower.algebraMap_smul ℂ τ,
    Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ofReal_weights, ButcherTableau.complexWeights_apply, hstages i.1 i.2,
    ← Complex.coe_algebraMap, IsScalarTower.algebraMap_smul ℂ (T.weights i),
    smul_smul]

end ComplexButcherTableau

end TableauDefs

/-! ### 2. Iterated Stage Coefficients, Stability Polynomial, and Order (`\eqref{1.R}`) -/

section StabilityPolynomial

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha _ => simp [Finset.sum_insert ha]

namespace ComplexButcherTableau

/-- Iterated Butcher-matrix power weights $c_{i,\ell} = (A^\ell \mathbf{1})_i \in \mathbb{C}$. -/
@[expose] def iterStageCoeffC {s : ℕ} (T : ComplexButcherTableau s) (i : Fin s) : ℕ → ℂ
  | 0 => 1
  | l + 1 => ∑ m : Fin s, T.matrix i m * T.iterStageCoeffC m l

@[simp]
theorem iterStageCoeffC_zero {s : ℕ} (T : ComplexButcherTableau s) (i : Fin s) :
    T.iterStageCoeffC i 0 = 1 :=
  rfl

@[simp]
theorem iterStageCoeffC_succ {s : ℕ} (T : ComplexButcherTableau s) (i : Fin s) (l : ℕ) :
    T.iterStageCoeffC i (l + 1) = ∑ m : Fin s, T.matrix i m * T.iterStageCoeffC m l :=
  rfl

/-- For an explicit tableau, `iterStageCoeffC i l = 0` whenever `i.1 < l`. -/
theorem iterStageCoeffC_eq_zero_of_lt {s : ℕ} {T : ComplexButcherTableau s} (hT : T.IsExplicit) :
    ∀ {l : ℕ} {i : Fin s}, i.1 < l → T.iterStageCoeffC i l = 0
  | 0, _, hi => absurd hi (Nat.not_lt_zero _)
  | l + 1, i, hi => by
    rw [iterStageCoeffC_succ]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases him : i.1 ≤ m.1
    · simp [hT i m him]
    · have hml : m.1 < l := by omega
      simp [iterStageCoeffC_eq_zero_of_lt hT hml]

/-- Compatibility of `iterStageCoeffC` with `ButcherTableau.iterStageCoeff`. -/
theorem ofReal_iterStageCoeffC {s : ℕ} (T : ButcherTableau s) (i : Fin s) (l : ℕ) :
    (ofReal T).iterStageCoeffC i l = (T.iterStageCoeff i l : ℂ) := by
  induction l generalizing i with
  | zero => simp
  | succ l ih =>
    simp [iterStageCoeffC_succ, ButcherTableau.iterStageCoeff_succ, ih]

/-- Stability polynomial $R(z) = 1 + \sum_{\ell=0}^{s-1} \left(\sum_{i=1}^s b_i c_{i,\ell}\right)
z^{\ell+1} \in \mathbb{C}[X]$ of an explicit Runge--Kutta tableau. -/
noncomputable def stabilityPoly {s : ℕ} (T : ComplexButcherTableau s) : Polynomial ℂ :=
  1 + ∑ l ∈ Finset.range s,
    Polynomial.C (∑ i : Fin s, T.weights i * T.iterStageCoeffC i l) * Polynomial.X ^ (l + 1)

/-- Definitional unfolding of `stabilityPoly`. -/
theorem stabilityPoly_def {s : ℕ} (T : ComplexButcherTableau s) :
    T.stabilityPoly =
      1 + ∑ l ∈ Finset.range s,
        Polynomial.C (∑ i : Fin s, T.weights i * T.iterStageCoeffC i l) *
          Polynomial.X ^ (l + 1) := by
  unfold stabilityPoly; rfl

/-- Explicit stage expansion on linear autonomous systems:
$K_i^1 = \sum_{\ell=0}^{s-1} c_{i,\ell} \tau^\ell \mathbf{L}^{\ell+1} u^0$. -/
theorem rkStageVec_eq_sum {s n : ℕ} {T : ComplexButcherTableau s} (hT : T.IsExplicit)
    (L : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ) (u₀ : Fin n → ℂ) (i : Fin s) :
    T.rkStageVec L τ u₀ i =
      ∑ l ∈ Finset.range s, (T.iterStageCoeffC i l * (τ : ℂ) ^ l) • (L ^ (l + 1) *ᵥ u₀) := by
  rcases i with ⟨k, hk⟩
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [rkStageVec_apply hT]
    have hsum_j :
        ∑ j : Fin s, T.matrix ⟨k, hk⟩ j • T.rkStageVec L τ u₀ j =
          ∑ l ∈ Finset.range s,
            (T.iterStageCoeffC ⟨k, hk⟩ (l + 1) * (τ : ℂ) ^ l) • (L ^ (l + 1) *ᵥ u₀) := by
      have hterm :
          ∀ j : Fin s,
            T.matrix ⟨k, hk⟩ j • T.rkStageVec L τ u₀ j =
              ∑ l ∈ Finset.range s,
                ((T.matrix ⟨k, hk⟩ j * T.iterStageCoeffC j l) * (τ : ℂ) ^ l) •
                  (L ^ (l + 1) *ᵥ u₀) := by
        intro j
        by_cases hjk : j.1 < k
        · rw [ih j.1 hjk j.2, Finset.smul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [smul_smul, mul_assoc]
        · have hkj : k ≤ j.1 := not_lt.mp hjk
          simp [hT ⟨k, hk⟩ j hkj]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [iterStageCoeffC_succ, Finset.sum_mul, Finset.sum_smul]
    rw [hsum_j, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sum]
    have hshift :
        (τ : ℂ) • ∑ l ∈ Finset.range s,
          L *ᵥ ((T.iterStageCoeffC ⟨k, hk⟩ (l + 1) * (τ : ℂ) ^ l) • (L ^ (l + 1) *ᵥ u₀)) =
        ∑ l ∈ Finset.range s,
          (T.iterStageCoeffC ⟨k, hk⟩ (l + 1) * (τ : ℂ) ^ (l + 1)) • (L ^ (l + 2) *ᵥ u₀) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Matrix.mulVec_smul, smul_smul, Matrix.mulVec_mulVec, ← pow_succ', pow_succ (τ : ℂ)]
      congr 1
      ring
    rw [hshift]
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le k) hk)) with
      ⟨r, rfl⟩
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have hvanish :
        (T.iterStageCoeffC ⟨k, hk⟩ (r + 1) * (τ : ℂ) ^ (r + 1)) • (L ^ (r + 2) *ᵥ u₀) = 0 := by
      rw [iterStageCoeffC_eq_zero_of_lt hT (show k < r + 1 from hk), zero_mul, zero_smul]
    rw [hvanish, add_zero, iterStageCoeffC_zero, pow_zero, mul_one, pow_one, one_smul, add_comm]

/-- Compact matrix-polynomial representation $u^1 = R(\tau \mathbf{L}) u^0$ of an explicit
Runge--Kutta step (`RK-kreta_arXiv.tex:231`). -/
theorem rkStepVec_eq_aeval {s n : ℕ} {T : ComplexButcherTableau s} (hT : T.IsExplicit)
    (L : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ) (u₀ : Fin n → ℂ) :
    T.rkStepVec L τ u₀ =
      (Polynomial.aeval ((τ : ℂ) • L) T.stabilityPoly) *ᵥ u₀ := by
  rw [rkStepVec_def, stabilityPoly, map_add, map_one, map_sum, Matrix.add_mulVec,
    Matrix.one_mulVec, Matrix.sum_mulVec]
  congr 1
  simp_rw [rkStageVec_eq_sum hT]
  rw [Finset.smul_sum]
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
    smul_pow, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, smul_smul, smul_smul, pow_succ (τ : ℂ)]
  congr 1
  ring

/-- Order-$p$ linear consistency condition for an $s$-stage explicit Runge--Kutta tableau:
$s \ge p$ and $\sum_{i=1}^s b_i c_{i,\ell} = \frac{1}{(\ell + 1)!}$ for all $0 \le \ell < p$. -/
def HasOrder {s : ℕ} (T : ComplexButcherTableau s) (p : ℕ) : Prop :=
  p ≤ s ∧
    ∀ l ∈ Finset.range p,
      ∑ i : Fin s, T.weights i * T.iterStageCoeffC i l = (1 : ℂ) / ((l + 1).factorial : ℂ)

/-- Bridge to `PaperLib`: `ComplexButcherTableau.ofReal T` has order $p$ iff
`T.IsLinearAutonomousOrder p` and $p \le s$. -/
theorem ofReal_hasOrder_iff_isLinearAutonomousOrder {s : ℕ} (T : ButcherTableau s) (p : ℕ) :
    (ofReal T).HasOrder p ↔ p ≤ s ∧ T.IsLinearAutonomousOrder p := by
  simp only [HasOrder, ButcherTableau.isLinearAutonomousOrder_iff, ofReal_weights,
    ButcherTableau.complexWeights_apply, ofReal_iterStageCoeffC]
  refine and_congr_right fun _ ↦ forall₂_congr fun l _ ↦ ?_
  have hcast :
      (∑ i : Fin s, (T.weights i : ℂ) * (T.iterStageCoeff i l : ℂ)) =
        ((∑ i : Fin s, T.weights i * T.iterStageCoeff i l : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_div]
  exact Complex.ofReal_inj

/-- Bridge to `PaperLib`: evaluating `stabilityPoly (ofReal T)` at $z \in \mathbb{C}$ agrees
with `T.stabilityFunction z` whenever `T.IsExplicit`. -/
theorem ofReal_eval_stabilityPoly_eq_stabilityFunction {s : ℕ} {T : ButcherTableau s}
    (hT : T.IsExplicit) (z : ℂ) :
    (ofReal T).stabilityPoly.eval z = T.stabilityFunction z := by
  have htri : (T.stabilityPencil z).IsLowerTriangular := by
    intro i j hij
    have hij' : i ≤ j := le_of_lt hij
    have hne : i ≠ j := ne_of_lt hij
    simp [ButcherTableau.stabilityPencil_apply, hT i j hij', hne]
  have hdet : (T.stabilityPencil z).det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular (T.stabilityPencil z) htri]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    simp [ButcherTableau.stabilityPencil_apply, hT i i le_rfl]
  rw [T.stabilityFunction_of_det_ne_zero hdet]
  have hmul_vec :
      (T.stabilityPencil z) *ᵥ
        (fun i : Fin s ↦ ∑ l ∈ Finset.range s, (T.iterStageCoeff i l : ℂ) * z ^ l) =
      (1 : Fin s → ℂ) := by
    rw [ButcherTableau.stabilityPencil_def, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, ButcherTableau.complexMatrix_apply]
    have hmul :
        z * ∑ j : Fin s, (T.matrix i j : ℂ) *
          ∑ l ∈ Finset.range s, (T.iterStageCoeff j l : ℂ) * z ^ l =
        ∑ l ∈ Finset.range s, (T.iterStageCoeff i (l + 1) : ℂ) * z ^ (l + 1) := by
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [ButcherTableau.iterStageCoeff_succ]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul]
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · exact Fin.elim0 i
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hs)
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [ButcherTableau.iterStageCoeff_zero, Complex.ofReal_one, pow_zero, mul_one]
      have hvan : (T.iterStageCoeff i (r + 1) : ℂ) * z ^ (r + 1) = 0 := by
        rw [T.iterStageCoeff_eq_zero_of_lt hT i.2, Complex.ofReal_zero, zero_mul]
      rw [hvan, add_zero]
      ring
  have hinv : (T.stabilityPencil z)⁻¹ *ᵥ (1 : Fin s → ℂ) =
      fun i : Fin s ↦ ∑ l ∈ Finset.range s, (T.iterStageCoeff i l : ℂ) * z ^ l := by
    rw [← hmul_vec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (Ne.isUnit hdet),
      Matrix.one_mulVec]
  rw [hinv, stabilityPoly]
  change Polynomial.evalRingHom z
      (1 + ∑ l ∈ Finset.range s,
        Polynomial.C (∑ i : Fin s, (ofReal T).weights i * (ofReal T).iterStageCoeffC i l) *
          Polynomial.X ^ (l + 1)) = _
  simp only [map_add, map_one, map_sum, map_mul, map_pow,
    Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
  congr 1
  simp only [dotProduct, ButcherTableau.complexWeights_apply, ofReal_weights,
    ofReal_iterStageCoeffC]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [pow_succ]
  ring

end ComplexButcherTableau

/-- Truncated exponential polynomial $\sum_{j=0}^p \frac{X^j}{j!} \in \mathbb{C}[X]$. -/
@[expose] noncomputable def truncExpPoly (p : ℕ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (p + 1), Polynomial.C ((1 : ℂ) / (j.factorial : ℂ)) * Polynomial.X ^ j

/-- Definitional unfolding of `truncExpPoly`. -/
theorem truncExpPoly_def (p : ℕ) :
    truncExpPoly p =
      ∑ j ∈ Finset.range (p + 1), Polynomial.C ((1 : ℂ) / (j.factorial : ℂ)) * Polynomial.X ^ j :=
  rfl

/-- Truncated exponential matrix polynomial $\sum_{j=0}^p \frac{1}{j!} \mathbf{A}^j$. -/
@[expose] noncomputable def truncExpMat {n : ℕ} (p : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  ∑ j ∈ Finset.range (p + 1), ((1 : ℂ) / (j.factorial : ℂ)) • A ^ j

/-- Evaluating `truncExpPoly p` at a matrix `A` yields `truncExpMat p A`. -/
theorem aeval_truncExpPoly {n : ℕ} (p : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    Polynomial.aeval A (truncExpPoly p) = truncExpMat p A := by
  simp only [truncExpPoly, truncExpMat, map_sum, map_mul, Polynomial.aeval_C, map_pow,
    Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]

/-- Characterization `\eqref{1.R}` of order $p$ via the stability polynomial:
$R(X) = \sum_{j=0}^p \frac{X^j}{j!} + \sum_{j=p+1}^s c_j \frac{X^j}{j!}$. -/
theorem ComplexButcherTableau.hasOrder_iff_stabilityPoly_eq {s : ℕ} (T : ComplexButcherTableau s)
    (p : ℕ) :
    T.HasOrder p ↔
      p ≤ s ∧
        T.stabilityPoly =
          truncExpPoly p +
            ∑ j ∈ Finset.Icc (p + 1) s,
              Polynomial.C ((j.factorial : ℂ) *
                ∑ i : Fin s, T.weights i * T.iterStageCoeffC i (j - 1)) *
                (Polynomial.C ((1 : ℂ) / (j.factorial : ℂ)) * Polynomial.X ^ j) := by
  constructor
  · rintro ⟨hps, hord⟩
    refine ⟨hps, ?_⟩
    rw [stabilityPoly, truncExpPoly, Finset.sum_range_succ']
    simp only [Nat.factorial_zero, Nat.cast_one, div_self (one_ne_zero : (1 : ℂ) ≠ 0),
      map_one, pow_zero, mul_one]
    rw [add_comm _ (1 : Polynomial ℂ), add_assoc, ← Finset.sum_range_add_sum_Ico _ hps]
    congr 1
    congr 1
    · refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [hord l hl]
    · refine Finset.sum_bij (fun l _ ↦ l + 1)
        (fun l hl ↦ by
          rcases Finset.mem_Ico.mp hl with ⟨h1, h2⟩
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun _ _ _ _ h ↦ Nat.succ_injective h)
        (fun j hj ↦ ?_)
        (fun l _ ↦ ?_)
      · rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
        exact ⟨j - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · simp only [Nat.add_sub_cancel]
        rw [← mul_assoc, ← map_mul]
        have hfac : (((l + 1).factorial : ℂ)) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        congr 2
        field_simp
  · rintro ⟨hps, hpoly⟩
    refine ⟨hps, fun l hl ↦ ?_⟩
    have hcoeff := congrArg (fun q : Polynomial ℂ ↦ q.coeff (l + 1)) hpoly
    have hltp : l + 1 < p + 1 := Nat.succ_lt_succ (Finset.mem_range.mp hl)
    have hnot_icc : ¬ (l + 1 ∈ Finset.Icc (p + 1) s) := by
      simp only [Finset.mem_Icc]; omega
    simp only [stabilityPoly, truncExpPoly, Polynomial.coeff_add, Polynomial.coeff_one,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add,
      coeff_finset_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hcoeff
    have hl_s : l ∈ Finset.range s :=
      Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hl) hps)
    have hs1 :
        (∑ x ∈ Finset.range s,
          (∑ i : Fin s, T.weights i * T.iterStageCoeffC i x) *
            if l + 1 = x + 1 then (1 : ℂ) else 0) =
        ∑ i : Fin s, T.weights i * T.iterStageCoeffC i l := by
      rw [Finset.sum_eq_single l]
      · simp
      · intro k _ hk
        have hne : l + 1 ≠ k + 1 := Nat.succ_injective.ne hk.symm
        split_ifs with h
        · exact absurd h hne
        · simp
      · intro h
        exact absurd hl_s h
    have hs2 :
        (∑ x ∈ Finset.range (p + 1),
          (1 : ℂ) / (x.factorial : ℂ) * if l + 1 = x then (1 : ℂ) else 0) =
        (1 : ℂ) / ((l + 1).factorial : ℂ) := by
      rw [Finset.sum_eq_single (l + 1)]
      · simp
      · intro k _ hk
        simp [Ne.symm hk]
      · intro h
        exact absurd (Finset.mem_range.mpr hltp) h
    have hs3 :
        (∑ x ∈ Finset.Icc (p + 1) s,
          ((x.factorial : ℂ) * ∑ i : Fin s, T.weights i * T.iterStageCoeffC i (x - 1)) *
            ((1 : ℂ) / (x.factorial : ℂ) * if l + 1 = x then (1 : ℂ) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hne : l + 1 ≠ j := fun h ↦ hnot_icc (h ▸ hj)
      simp [hne]
    rw [hs1, hs2, hs3, add_zero] at hcoeff
    exact hcoeff

/-- When $s = p$, an explicit Runge--Kutta scheme of order $p$ has stability polynomial
$R(X) = \sum_{j=0}^p \frac{X^j}{j!}$ (`RK-kreta_arXiv.tex:250`). -/
theorem ComplexButcherTableau.stabilityPoly_eq_truncExpPoly_of_eq_stages {p : ℕ}
    {T : ComplexButcherTableau p} (hord : T.HasOrder p) :
    T.stabilityPoly = truncExpPoly p := by
  have h := (T.hasOrder_iff_stabilityPoly_eq p).mp hord
  have hemp : Finset.Icc (p + 1) p = ∅ := Finset.Icc_eq_empty (by omega)
  simpa [hemp] using h.2

end StabilityPolynomial

/-! ### 3. Strong Stability Definitions (`\label{def.stab}`) and Counterexample -/

section StrongStabilityDefs

/-- Lyapunov matrix inequality `\eqref{ineq:Lyapunov}`: $\mathbf{P} > 0$ is Hermitian positive
definite and $\mathbf{L}^* \mathbf{P} + \mathbf{P} \mathbf{L} \le 0$. -/
@[expose] def SatisfiesLyapunovWrt {n : ℕ} (P L : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  P.PosDef ∧ (-(Lᴴ * P + P * L)).PosSemidef

/-- Definitional characterization of `SatisfiesLyapunovWrt`. -/
theorem satisfiesLyapunovWrt_iff {n : ℕ} (P L : Matrix (Fin n) (Fin n) ℂ) :
    SatisfiesLyapunovWrt P L ↔ P.PosDef ∧ (-(Lᴴ * P + P * L)).PosSemidef :=
  Iff.rfl

/-- **Definition 2(b)** (`\label{def.stab}`): strong stability of a Runge--Kutta scheme with
respect to a matrix class $\mathcal{L}_0$ (quantifying over all $\mathbf{P} > 0$ satisfying
`\eqref{ineq:Lyapunov}`). -/
@[expose] def IsStronglyStableWrtClass {s : ℕ} (T : ComplexButcherTableau s)
    (Lclass : ∀ n : ℕ, Set (Matrix (Fin n) (Fin n) ℂ)) : Prop :=
  ∀ (n : ℕ) (L : Matrix (Fin n) (Fin n) ℂ), L ∈ Lclass n →
    ∀ (P : Matrix (Fin n) (Fin n) ℂ), SatisfiesLyapunovWrt P L →
      ∃ eps : ℝ, 0 < eps ∧
        ∀ τ ∈ Set.Ico (0 : ℝ) eps, ∀ u₀ : Fin n → ℂ,
          lyapunovNormSq P (T.rkStepVec L τ u₀) ≤ lyapunovNormSq P u₀

/-- **Definition 2(a)** (`\label{def.stab}`): strong stability with respect to the class of all
Lyapunov stable matrices. -/
@[expose] def IsStronglyStable {s : ℕ} (T : ComplexButcherTableau s) : Prop :=
  IsStronglyStableWrtClass T (fun _ ↦ {L | IsLyapunovStable L})

/-- Euclidean-norm strong stability with respect to a semi-dissipative class $\mathcal{L}_0$
($\mathbf{P} = \mathbf{I}$ in Definition 2(b)). -/
@[expose] def IsStronglyStableEuclideanWrtClass {s : ℕ} (T : ComplexButcherTableau s)
    (Lclass : ∀ n : ℕ, Set (Matrix (Fin n) (Fin n) ℂ)) : Prop :=
  ∀ (n : ℕ) (L : Matrix (Fin n) (Fin n) ℂ), L ∈ Lclass n →
    ∃ eps : ℝ, 0 < eps ∧
      ∀ τ ∈ Set.Ico (0 : ℝ) eps, ∀ u₀ : Fin n → ℂ,
        lyapunovNormSq 1 (T.rkStepVec L τ u₀) ≤ lyapunovNormSq 1 u₀

/-- The subset $\mathcal{L}_{AS}^m$ of semi-dissipative asymptotically stable matrices with
$m_{HC}(\mathbf{L}) \le m$ (`\label{prop:LASm}`). -/
@[expose] def LASm (m n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {L | IsSemiDissipative L ∧ IsAsymptoticallyStable L ∧ HasHCIndexLe L m}

/-- **Source Erratum Counterexample** (`README.md#formalization-notes` §1, `\label{prop:LASm}`):
With arbitrary $\mathbf{P} > 0$ satisfying $\mathbf{L}^* \mathbf{P} + \mathbf{P} \mathbf{L} \le 0$
while $\mathcal{L}_{AS}^0$ uses the Euclidean inner product, forward Euler ($p = s = 1$, $m = 0$)
fails strong stability on $n = 2$ for every $\tau > 0$. -/
theorem prop_lasm_arbitrary_p_counterexample :
    ∃ (T : ComplexButcherTableau 1) (L P : Matrix (Fin 2) (Fin 2) ℂ) (u₀ : Fin 2 → ℂ),
      T.IsExplicit ∧ T.HasOrder 1 ∧ L ∈ LASm 0 2 ∧ SatisfiesLyapunovWrt P L ∧
        ∀ τ : ℝ, 0 < τ → lyapunovNormSq P u₀ < lyapunovNormSq P (T.rkStepVec L τ u₀) := by
  let T : ComplexButcherTableau 1 := ⟨0, fun _ ↦ 1, fun _ ↦ 0⟩
  let L : Matrix (Fin 2) (Fin 2) ℂ := !![(-1 : ℂ), 1; 0, -1]
  let P : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 0; 0, 1 / 4]
  let u₀ : Fin 2 → ℂ := ![1, 2]
  have hT_exp : T.IsExplicit := fun i j _ ↦ rfl
  have hT_ord : T.HasOrder 1 := by
    refine ⟨le_rfl, fun l hl ↦ ?_⟩
    have hl0 : l = 0 := by simp only [Finset.mem_range] at hl; omega
    subst hl0; simp [T]
  have hquad2 : ∀ (M : Matrix (Fin 2) (Fin 2) ℂ) (x : Fin 2 →₀ ℂ),
      (∑ a ∈ x.support, ∑ b ∈ x.support, star (x a) * M a b * x b) =
        star (x 0) * (M 0 0 * x 0 + M 0 1 * x 1) +
          star (x 1) * (M 1 0 * x 0 + M 1 1 * x 1) := by
    intro M x
    have h1 :
        (∑ a ∈ x.support, ∑ b ∈ x.support, star (x a) * M a b * x b) =
          ∑ a : Fin 2, ∑ b : Fin 2, star (x a) * M a b * x b := by
      rw [← Finset.sum_subset (Finset.subset_univ x.support) (fun a _ ha ↦ by
        simp [Finsupp.notMem_support_iff.mp ha])]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_subset (Finset.subset_univ x.support) (fun b _ hb ↦ by
        simp [Finsupp.notMem_support_iff.mp hb])]
    rw [h1, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    ring
  have hL_diss : IsDissipative L := by
    refine ⟨?_, fun x hx ↦ ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [L, Matrix.hermitianPart_def]
    · simp only [Finsupp.sum]
      rw [hquad2]
      have hx01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra h; push Not at h
        exact hx (Finsupp.ext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
      have h00 : (-Matrix.hermitianPart L) 0 0 = (1 : ℂ) := by
        simp [L, Matrix.hermitianPart_def]; norm_num
      have h01 : (-Matrix.hermitianPart L) 0 1 = -(1 / 2 : ℂ) := by
        simp [L, Matrix.hermitianPart_def]
      have h10 : (-Matrix.hermitianPart L) 1 0 = -(1 / 2 : ℂ) := by
        simp [L, Matrix.hermitianPart_def]
      have h11 : (-Matrix.hermitianPart L) 1 1 = (1 : ℂ) := by
        simp [L, Matrix.hermitianPart_def]; norm_num
      rw [h00, h01, h10, h11, Complex.lt_def]
      refine ⟨?_, ?_⟩
      · have hre :
            (star (x 0) * ((1 : ℂ) * x 0 + (-(1 / 2 : ℂ)) * x 1) +
              star (x 1) * ((-(1 / 2 : ℂ)) * x 0 + (1 : ℂ) * x 1)).re =
            (1 / 2 : ℝ) * (Complex.normSq (x 0) + Complex.normSq (x 1) +
              Complex.normSq (x 0 - x 1)) := by
          simp [Complex.normSq_apply, Complex.mul_re, Complex.sub_re, Complex.sub_im]
          ring
        have hpos_sum :
            0 < Complex.normSq (x 0) + Complex.normSq (x 1) + Complex.normSq (x 0 - x 1) := by
          rcases hx01 with h0 | h1
          · have : 0 < Complex.normSq (x 0) := Complex.normSq_pos.mpr h0
            linarith [Complex.normSq_nonneg (x 1), Complex.normSq_nonneg (x 0 - x 1)]
          · have : 0 < Complex.normSq (x 1) := Complex.normSq_pos.mpr h1
            linarith [Complex.normSq_nonneg (x 0), Complex.normSq_nonneg (x 0 - x 1)]
        rw [hre]; simp; linarith
      · simp [Complex.mul_im]; ring
  have hL_hc0 : HasHCIndex L 0 := (isDissipative_iff_hasHCIndex_zero L).mp hL_diss
  have hL_as : IsAsymptoticallyStable L :=
    (isAsymptoticallyStable_iff_exists_hasHCIndex hL_diss.isSemiDissipative).mpr ⟨0, hL_hc0⟩
  have hL_mem : L ∈ LASm 0 2 := ⟨hL_diss.isSemiDissipative, hL_as, hL_hc0.1⟩
  have hP_pd : P.PosDef := by
    refine ⟨?_, fun x hx ↦ ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [P]
    · simp only [Finsupp.sum]
      rw [hquad2]
      have hx01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra h; push Not at h
        exact hx (Finsupp.ext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
      have h00 : P 0 0 = (1 : ℂ) := by simp [P]
      have h01 : P 0 1 = (0 : ℂ) := by simp [P]
      have h10 : P 1 0 = (0 : ℂ) := by simp [P]
      have h11 : P 1 1 = (1 / 4 : ℂ) := by simp [P]
      rw [h00, h01, h10, h11, Complex.lt_def]
      refine ⟨?_, ?_⟩
      · have hre :
            (star (x 0) * ((1 : ℂ) * x 0 + (0 : ℂ) * x 1) +
              star (x 1) * ((0 : ℂ) * x 0 + (1 / 4 : ℂ) * x 1)).re =
            Complex.normSq (x 0) + (1 / 4 : ℝ) * Complex.normSq (x 1) := by
          simp [Complex.normSq_apply, Complex.mul_re]
          ring
        have hpos_sum : 0 < Complex.normSq (x 0) + (1 / 4 : ℝ) * Complex.normSq (x 1) := by
          rcases hx01 with h0 | h1
          · linarith [Complex.normSq_pos.mpr h0, Complex.normSq_nonneg (x 1)]
          · linarith [Complex.normSq_pos.mpr h1, Complex.normSq_nonneg (x 0)]
        rw [hre]; simp; linarith
      · simp [Complex.mul_im]; ring
  have hLyap : SatisfiesLyapunovWrt P L := by
    refine ⟨hP_pd, ?_, fun x ↦ ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [L, P, Matrix.mul_apply, Fin.sum_univ_two]
    · simp only [Finsupp.sum]
      rw [hquad2]
      have h00 : (-(Lᴴ * P + P * L)) 0 0 = (2 : ℂ) := by
        simp [L, P, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
      have h01 : (-(Lᴴ * P + P * L)) 0 1 = (-1 : ℂ) := by
        simp [L, P, Matrix.mul_apply, Fin.sum_univ_two]
      have h10 : (-(Lᴴ * P + P * L)) 1 0 = (-1 : ℂ) := by
        simp [L, P, Matrix.mul_apply, Fin.sum_univ_two]
      have h11 : (-(Lᴴ * P + P * L)) 1 1 = (1 / 2 : ℂ) := by
        simp [L, P, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
      rw [h00, h01, h10, h11, Complex.le_def]
      refine ⟨?_, ?_⟩
      · have hre :
            (star (x 0) * ((2 : ℂ) * x 0 + (-1 : ℂ) * x 1) +
              star (x 1) * ((-1 : ℂ) * x 0 + (1 / 2 : ℂ) * x 1)).re =
            (1 / 2 : ℝ) * Complex.normSq ((2 : ℂ) * x 0 - x 1) := by
          simp [Complex.normSq_apply, Complex.mul_re, Complex.sub_re, Complex.sub_im]
          ring
        have hnn : 0 ≤ (1 / 2 : ℝ) * Complex.normSq ((2 : ℂ) * x 0 - x 1) :=
          mul_nonneg (by norm_num) (Complex.normSq_nonneg _)
        rw [hre]; simp; linarith
      · simp [Complex.mul_im]; ring
  refine ⟨T, L, P, u₀, hT_exp, hT_ord, hL_mem, hLyap, fun τ hτ ↦ ?_⟩
  have hstage0 : T.rkStageVec L τ u₀ 0 = L *ᵥ u₀ := by
    rw [ComplexButcherTableau.rkStageVec_apply hT_exp]
    simp [T]
  have hstep : T.rkStepVec L τ u₀ = ![(1 : ℂ) + (τ : ℂ), (2 : ℂ) - 2 * (τ : ℂ)] := by
    rw [ComplexButcherTableau.rkStepVec_def, Fin.sum_univ_one, hstage0]
    ext i
    fin_cases i
    · simp [T, L, u₀]
      ring
    · simp [T, L, u₀]
      ring
  have h0 : lyapunovNormSq P u₀ = 2 := by
    simp [lyapunovNormSq_def, P, u₀, dotProduct, Matrix.mulVec]
    norm_num
  have h1 : lyapunovNormSq P (T.rkStepVec L τ u₀) = 2 + 2 * τ ^ 2 := by
    rw [hstep]
    simp [lyapunovNormSq_def, P, dotProduct, Matrix.mulVec]
    ring
  rw [h0, h1]
  nlinarith

end StrongStabilityDefs

end Papers.arxiv_2310_19758
