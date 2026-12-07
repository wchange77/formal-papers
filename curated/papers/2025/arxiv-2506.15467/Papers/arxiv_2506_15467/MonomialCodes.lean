module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Rowshan, Vlad-Florin Dragoi,
   "Towards Weight Distribution-Aware Polar Codes", arXiv:2506.15467 (v1),
   https://arxiv.org/abs/2506.15467. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.DecreasingMonomial.MinimumWeight
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Polar Codes as Decreasing Monomial Codes

This module formalizes Section 2 of Rowshan and Drăgoi, "Towards Weight Distribution-Aware Polar
Codes" (`arXiv:2506.15467v1`), establishing the monomial-code presentation of binary polar codes
under standard Lean axioms:

1. **Polar transform and generator matrix**: $G_2 = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$
   and $G_2^{\otimes m}$ via `Matrix.kroneckerPower`, explicit entry characterization, agreement
   between row $\mathrm{subchannelIndex}(f)$ and `aglFuncRep (ZMod 2) m (aglPureTranslation 1)
   (monomialEval f)`, linear independence, and `TauCeti.LinearCode.IsGeneratorMatrix`.
2. **Monomial enumeration**: degree stratification $\mathcal{I} = \bigcup_{j=0}^{m} \mathcal{I}_j$,
   $m = 2$ enumeration $\mathcal{M}_2 = \{x_0 x_1, x_1, x_0, \mathbf{1}\}$, and $m = 4, i = 12$.
3. **Minimum-weight enumeration & Remark 2**: code parameters $(2^m, |\mathcal{I}|, 2^{m-r})$,
   $|W_{w_{\min}}(\mathcal{I})| = \sum_{f \in \mathcal{I}_r} 2^{r + |\lambda_f(f)|}$, and freedom
   monotonicity comparison (`rem:lambda_contrib`).
4. **Union-Bhattacharyya bound**: $P_e \le \sum_{w=w_{\min}}^N |W_w(\mathcal{C})| \gamma^w$ on a
   probability space, link to `Set.weightEnumerator` and `TauCeti.aeval_weightEnumerator_diag`,
   exponential decay of $\gamma^w$, and leading-term dominance at small $\gamma$ / high SNR.
5. **SC decoding BLER formula**: telescoping chain-rule factorization
   $P_{SC}(\mathcal{I}) = 1 - \prod_{i \in \mathcal{I}} (1 - P(E_i))$, monotonicity, union bound,
   and a concrete $m = 2$ witness.

## Source correspondence

* M. Rowshan and V.-F. Dragoi, "Towards Weight Distribution-Aware Polar Codes",
  `arXiv:2506.15467v1` (2025), Section 2 (`\eqref{eq:sum_A_wm}`, Remark 1, Remark 2
  `\label{rem:lambda_contrib}`, Section 2.2 `\eqref{eq:union_Bh_bound}`, Section 2.3
  `\eqref{eq:SC_BLER}`). (Equation `\eqref{eq:formula_15w}` is formalized separately.)

## Formalization Notes

None. (Formalization note: Section 2.3 uses $E_i$ both for the disjoint first-error event in
$E = \bigcup_i E_i$ and for the conditional error probability in the product formula; we separate
`scFirstError` and `condBitErrorProb` so the telescoping identity holds directly.)
-/

@[expose] public section

namespace Papers.arxiv_2506_15467

open Finset InformationTheory MeasureTheory MvPolynomial TauCeti
open scoped BigOperators Matrix

noncomputable section

/-! ### 1. Polar kernel, Kronecker power, and generator matrices of monomial codes -/

section PolarTransform

private lemma zmod_two_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl

/-- The $2 \times 2$ Arıkan polar kernel $G_2 = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$
over $\mathbb{F}_2$. -/
def polarKernel : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1, 0; 1, 1]

/-- Definitional formula for `polarKernel`. -/
theorem polarKernel_def : polarKernel = !![1, 0; 1, 1] := (rfl)

/-- Pointwise evaluation formula for `polarKernel`. -/
@[simp, grind =]
theorem polarKernel_apply (a b : Fin 2) :
    polarKernel a b = if a = 0 ∧ b = 1 then 0 else 1 := by
  fin_cases a <;> fin_cases b <;> decide

/-- `polarKernel` is self-inverse over $\mathbb{F}_2$: `polarKernel * polarKernel = 1`. -/
theorem polarKernel_mul_self : polarKernel * polarKernel = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Equivalence between `Fin (2 ^ m)` and binary vectors `Fin m → ZMod 2`. -/
def bitsEquivVec (m : ℕ) : Fin (2 ^ m) ≃ (Fin m → ZMod 2) where
  toFun i k := if Nat.testBit i.1 k.1 then 1 else 0
  invFun x := monomialEquivFin m (Finset.univ.filter fun k : Fin m ↦ x k = 1)
  left_inv i := by
    dsimp only
    have hfilt : (Finset.univ.filter fun k : Fin m ↦
        (if Nat.testBit i.1 k.1 then (1 : ZMod 2) else 0) = 1) = natToMonomial i := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_natToMonomial_iff]
      cases Nat.testBit i.1 k.1 <;> decide
    rw [hfilt, monomialEquivFin_apply, monomialToNat_natToMonomial]
  right_inv x := by
    dsimp only; ext k
    have hbit : Nat.testBit (monomialEquivFin m (Finset.univ.filter fun j : Fin m ↦
        x j = 1)).1 k.1 = true ↔ x k = 1 := by
      rw [← mem_natToMonomial_iff, monomialEquivFin_apply, natToMonomial_monomialToNat]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases zmod_two_cases (x k) with hx | hx
    · have hbf : Nat.testBit (monomialEquivFin m (Finset.univ.filter fun j : Fin m ↦
          x j = 1)).1 k.1 = false := Bool.eq_false_iff.mpr fun ht ↦ by
        have h1 := hbit.mp ht; rw [hx] at h1; contradiction
      rw [hbf, hx]; rfl
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hbit.mpr hx) h, hx]

/-- Forward evaluation of `bitsEquivVec`. -/
@[simp, grind =]
theorem bitsEquivVec_apply (m : ℕ) (i : Fin (2 ^ m)) (k : Fin m) :
    bitsEquivVec m i k = if Nat.testBit i.1 k.1 then 1 else 0 := (rfl)

/-- Inverse evaluation of `bitsEquivVec`. -/
@[simp, grind =]
theorem bitsEquivVec_symm_apply (m : ℕ) (x : Fin m → ZMod 2) :
    (bitsEquivVec m).symm x = monomialEquivFin m (Finset.univ.filter fun k ↦ x k = 1) := (rfl)

/-- Equivalence between `Fin (2 ^ m)` and `Fin m → Fin 2`, matching `bitsEquivVec m`. -/
def finToBitsEquiv (m : ℕ) : Fin (2 ^ m) ≃ (Fin m → Fin 2) :=
  bitsEquivVec m

/-- Definitional formula for `finToBitsEquiv`. -/
theorem finToBitsEquiv_def (m : ℕ) : finToBitsEquiv m = bitsEquivVec m := (rfl)

/-- The $2^m \times 2^m$ polar transform matrix $G_{2^m} = G_2^{\otimes m}$ over $\mathbb{F}_2$. -/
def polarMatrix (m : ℕ) : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) (ZMod 2) :=
  (polarKernel.kroneckerPower (Fin m)).submatrix (finToBitsEquiv m) (finToBitsEquiv m)

/-- Definitional formula for `polarMatrix`. -/
theorem polarMatrix_def (m : ℕ) :
    polarMatrix m =
      (polarKernel.kroneckerPower (Fin m)).submatrix (finToBitsEquiv m) (finToBitsEquiv m) :=
  (rfl)

/-- Product entry formula for `polarMatrix`. -/
@[simp, grind =]
theorem polarMatrix_apply (m : ℕ) (i j : Fin (2 ^ m)) :
    polarMatrix m i j = ∏ k : Fin m, polarKernel (finToBitsEquiv m i k) (finToBitsEquiv m j k) := by
  rw [polarMatrix_def, Matrix.submatrix_apply, Matrix.kroneckerPower_apply]

/-- Closed-form binary entry characterization: `(polarMatrix m) i j = 1` iff
`natToMonomial j ⊆ natToMonomial i`. -/
theorem polarMatrix_entry (m : ℕ) (i j : Fin (2 ^ m)) :
    polarMatrix m i j = if natToMonomial j ⊆ natToMonomial i then 1 else 0 := by
  rw [polarMatrix_apply]
  by_cases hij : natToMonomial j ⊆ natToMonomial i
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hij h]
    refine Finset.prod_eq_one fun k _ ↦ ?_
    rw [polarKernel_apply]
    refine ite_eq_right_iff.mpr fun ⟨hi0, hj1⟩ ↦ ?_
    have hj_bit : Nat.testBit j.1 k.1 = true := by
      cases h : Nat.testBit j.1 k.1
      · have h0 : finToBitsEquiv m j k = 0 := by
          change (if Nat.testBit j.1 k.1 then (1 : Fin 2) else 0) = 0; simp [h]
        rw [h0] at hj1; contradiction
      · rfl
    have hi_bit : Nat.testBit i.1 k.1 = false := by
      cases h : Nat.testBit i.1 k.1
      · rfl
      · have h1 : finToBitsEquiv m i k = 1 := by
          change (if Nat.testBit i.1 k.1 then (1 : Fin 2) else 0) = 1; simp [h]
        rw [h1] at hi0; contradiction
    have hmem := hij (mem_natToMonomial_iff.mpr hj_bit)
    rw [mem_natToMonomial_iff, hi_bit] at hmem; contradiction
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
    rcases Finset.not_subset.mp hij with ⟨k, hkj, hki⟩
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    have hkt : Nat.testBit j.1 k.1 = true := mem_natToMonomial_iff.mp hkj
    have hkf : Nat.testBit i.1 k.1 = false :=
      Bool.eq_false_iff.mpr fun ht ↦ hki (mem_natToMonomial_iff.mpr ht)
    have ha : finToBitsEquiv m i k = 0 := by
      change (if Nat.testBit i.1 k.1 then (1 : Fin 2) else 0) = 0; simp [hkf]
    have hb : finToBitsEquiv m j k = 1 := by
      change (if Nat.testBit j.1 k.1 then (1 : Fin 2) else 0) = 1; simp [hkt]
    simp [ha, hb]

/-- Row `subchannelIndex f` of `polarMatrix m` equals `aglFuncRep (ZMod 2) m
(aglPureTranslation 1) (monomialEval f)` transported along `bitsEquivVec m`. -/
theorem row_polarMatrix_eq_aglFuncRep_monomialEval {m : ℕ} (f : Finset (Fin m))
    (x : Fin m → ZMod 2) :
    polarMatrix m (subchannelIndex f) ((bitsEquivVec m).symm x) =
      aglFuncRep (ZMod 2) m (aglPureTranslation 1) (monomialEval f) x := by
  rw [polarMatrix_entry, aglFuncRep_apply, aglActVec_pureTranslation, monomialEval_apply]
  have hsub_iff :
      natToMonomial ((bitsEquivVec m).symm x) ⊆ natToMonomial (subchannelIndex f) ↔
        ∀ k ∈ f, x k = 0 := by
    rw [bitsEquivVec_symm_apply, monomialEquivFin_apply, natToMonomial_monomialToNat,
      subchannelIndex_def, monomialEquivFin_apply, natToMonomial_monomialToNat]
    refine ⟨fun h k hk ↦ (zmod_two_cases (x k)).elim id fun hx1 ↦ ?_, fun hx k hk ↦ ?_⟩
    · exact False.elim ((Finset.mem_sdiff.mp (h (Finset.mem_filter.mpr
        ⟨Finset.mem_univ k, hx1⟩))).2 hk)
    · refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, fun hkf ↦ ?_⟩
      have hk1 : x k = 1 := (Finset.mem_filter.mp hk).2
      rw [hx k hkf] at hk1; contradiction
  split_ifs with hsub
  · have hx := hsub_iff.mp hsub
    exact (Finset.prod_eq_one fun k hk ↦ by simp [hx k hk]).symm
  · have hx := mt hsub_iff.mpr hsub
    push Not at hx; rcases hx with ⟨k, hkf, hkx⟩
    have hx1 : x k = 1 := (zmod_two_cases (x k)).resolve_left hkx
    refine (Finset.prod_eq_zero hkf ?_).symm
    rw [Pi.add_apply, hx1, Pi.one_apply]; decide

/-- `polarMatrix m` is self-inverse over $\mathbb{F}_2$: `polarMatrix m * polarMatrix m = 1`. -/
theorem polarMatrix_mul_self (m : ℕ) : polarMatrix m * polarMatrix m = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum :
      (∑ k : Fin (2 ^ m), polarMatrix m i k * polarMatrix m k j) =
        ∑ v : Fin m → Fin 2,
          (polarKernel.kroneckerPower (Fin m)) (finToBitsEquiv m i) v *
            (polarKernel.kroneckerPower (Fin m)) v (finToBitsEquiv m j) := by
    refine Fintype.sum_equiv (finToBitsEquiv m) _ _ fun k ↦ ?_
    simp only [polarMatrix_def, Matrix.submatrix_apply]
  rw [hsum, ← Matrix.mul_apply, ← Matrix.kroneckerPower_mul, polarKernel_mul_self,
    Matrix.kroneckerPower_one, Matrix.one_apply]
  simp only [(finToBitsEquiv m).injective.eq_iff]

/-- The rows of `polarMatrix m` are $\mathbb{F}_2$-linearly independent. -/
theorem linearIndependent_polarMatrix_rows (m : ℕ) :
    LinearIndependent (ZMod 2) (polarMatrix m).row := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hmul : c ᵥ* polarMatrix m = 0 := by rw [Matrix.vecMul_eq_sum]; exact hc
  have hself : (c ᵥ* polarMatrix m) ᵥ* polarMatrix m = c := by
    rw [Matrix.vecMul_vecMul, polarMatrix_mul_self, Matrix.vecMul_one]
  rw [hmul, Matrix.zero_vecMul] at hself
  exact fun i ↦ congrFun hself.symm i

/-- `polarMatrix m` is a generator matrix for `⊤ : LinearCode (ZMod 2) (Fin (2 ^ m))`. -/
theorem isGeneratorMatrix_polarMatrix_full (m : ℕ) :
    (⊤ : LinearCode (ZMod 2) (Fin (2 ^ m))).IsGeneratorMatrix (polarMatrix m) := by
  rw [TauCeti.LinearCode.isGeneratorMatrix_iff_forall]
  refine ⟨fun x _ ↦ ⟨x ᵥ* polarMatrix m, ?_⟩, fun _ ↦ Submodule.mem_top⟩
  rw [Matrix.vecMul_vecMul, polarMatrix_mul_self, Matrix.vecMul_one]

/-- Generator matrix $G(\mathcal{I})$ of a monomial code formed by rows `subchannelIndex f`
(`f ∈ I`) of `polarMatrix m`. -/
def polarGeneratorMatrix {m : ℕ} (I : Finset (Finset (Fin m))) :
    Matrix {f // f ∈ I} (Fin (2 ^ m)) (ZMod 2) :=
  (polarMatrix m).submatrix (fun f ↦ subchannelIndex f.1) id

/-- Definitional formula for `polarGeneratorMatrix`. -/
theorem polarGeneratorMatrix_def {m : ℕ} (I : Finset (Finset (Fin m))) :
    polarGeneratorMatrix I = (polarMatrix m).submatrix (fun f ↦ subchannelIndex f.1) id := (rfl)

/-- Pointwise evaluation formula for `polarGeneratorMatrix`. -/
@[simp, grind =]
theorem polarGeneratorMatrix_apply {m : ℕ} (I : Finset (Finset (Fin m))) (f : {f // f ∈ I})
    (j : Fin (2 ^ m)) :
    polarGeneratorMatrix I f j = polarMatrix m (subchannelIndex f.1) j := (rfl)

/-- The rows of `polarGeneratorMatrix I` are $\mathbb{F}_2$-linearly independent. -/
theorem linearIndependent_polarGeneratorMatrix_rows {m : ℕ} (I : Finset (Finset (Fin m))) :
    LinearIndependent (ZMod 2) (polarGeneratorMatrix I).row :=
  (linearIndependent_polarMatrix_rows m).comp _
    (subchannelIndex_injective.comp Subtype.val_injective)

/-- Transport of `monomialCode I` to `Fin (2 ^ m) → ZMod 2` along `bitsEquivVec m`. -/
def monomialCodeVec {m : ℕ} (I : Finset (Finset (Fin m))) :
    LinearCode (ZMod 2) (Fin (2 ^ m)) :=
  (monomialCode I).map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (bitsEquivVec m)).toLinearMap

/-- Definitional formula for `monomialCodeVec`. -/
theorem monomialCodeVec_def {m : ℕ} (I : Finset (Finset (Fin m))) :
    monomialCodeVec I =
      (monomialCode I).map
        (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (bitsEquivVec m)).toLinearMap := (rfl)

/-- Membership criterion for `monomialCodeVec`. -/
@[simp, grind =]
theorem mem_monomialCodeVec_iff {m : ℕ} {I : Finset (Finset (Fin m))}
    {y : Fin (2 ^ m) → ZMod 2} :
    y ∈ monomialCodeVec I ↔ y ∘ (bitsEquivVec m).symm ∈ monomialCode I := by
  rw [monomialCodeVec_def, Submodule.mem_map_equiv]; rfl

private lemma aglPureTranslation_one_mem_lta (m : ℕ) :
    aglPureTranslation (1 : Fin m → ZMod 2) ∈ lowerTriangularAffineSubgroup m := by
  rw [mem_lowerTriangularAffineSubgroup_iff, aglLinearPartHom_pureTranslation]
  exact ⟨fun i j hji ↦ by simp [Units.val_one, ne_of_gt hji], fun i ↦ by simp [Units.val_one]⟩

private lemma row_polarGeneratorMatrix_eq_map {m : ℕ} (I : Finset (Finset (Fin m)))
    (f : {f // f ∈ I}) :
    (polarGeneratorMatrix I).row f =
      LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (bitsEquivVec m)
        (aglFuncRep (ZMod 2) m (aglPureTranslation 1) (monomialEval f.1)) := by
  ext j
  change polarMatrix m (subchannelIndex f.1) j =
    aglFuncRep (ZMod 2) m (aglPureTranslation 1) (monomialEval f.1) (bitsEquivVec m j)
  rw [← row_polarMatrix_eq_aglFuncRep_monomialEval f.1 (bitsEquivVec m j),
    (bitsEquivVec m).symm_apply_apply j]

/-- For every decreasing monomial set `I`, `polarGeneratorMatrix I` is a generator matrix of
`monomialCodeVec I`. -/
theorem isGeneratorMatrix_polarGeneratorMatrix {m : ℕ} {I : Finset (Finset (Fin m))}
    (hdec : IsDecreasingMonomialSet I) :
    (monomialCodeVec I).IsGeneratorMatrix (polarGeneratorMatrix I) := by
  rw [TauCeti.LinearCode.isGeneratorMatrix_def, Matrix.generatedBy_eq_span_rows]
  let τ := aglPureTranslation (1 : Fin m → ZMod 2)
  have hτ : τ ∈ lowerTriangularAffineSubgroup m := aglPureTranslation_one_mem_lta m
  refine le_antisymm (Submodule.span_le.mpr ?_) fun y hy ↦ ?_
  · rintro _ ⟨f, rfl⟩
    rw [row_polarGeneratorMatrix_eq_map, SetLike.mem_coe, monomialCodeVec_def, Submodule.mem_map]
    exact ⟨_, aglFuncRep_monomialEval_mem_monomialCode hdec f.2 hτ, rfl⟩
  · rw [mem_monomialCodeVec_iff] at hy
    let d := aglFuncRep (ZMod 2) m τ (y ∘ (bitsEquivVec m).symm)
    have hd : d ∈ monomialCode I := aglFuncRep_mem_monomialCode hdec hτ hy
    let φ : ((Fin m → ZMod 2) → ZMod 2) →ₗ[ZMod 2] (Fin (2 ^ m) → ZMod 2) :=
      (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (bitsEquivVec m)).toLinearMap.comp
        (aglFuncRep (ZMod 2) m τ)
    have hadd : (1 : Fin m → ZMod 2) + 1 = 0 := by
      ext k; exact (by decide : (1 : ZMod 2) + 1 = 0)
    have hφ_d : φ d = y := by
      ext j
      change aglFuncRep (ZMod 2) m τ (aglFuncRep (ZMod 2) m τ (y ∘ (bitsEquivVec m).symm))
        (bitsEquivVec m j) = y j
      simp [τ, aglFuncRep_apply, aglActVec_pureTranslation, add_assoc, hadd]
    rw [← hφ_d]; rw [monomialCode_def] at hd
    have hle : Submodule.map φ (Submodule.span (ZMod 2)
        ((monomialEval : Finset (Fin m) → (Fin m → ZMod 2) → ZMod 2) '' ↑I)) ≤
        Submodule.span (ZMod 2) (Set.range (polarGeneratorMatrix I).row) := by
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      refine Submodule.subset_span ⟨⟨f, hf⟩, ?_⟩
      dsimp only [φ, τ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      exact row_polarGeneratorMatrix_eq_map I ⟨f, hf⟩
    exact hle (Submodule.mem_map_of_mem hd)

/-- Codeword representation $\mathcal{C}(\mathcal{I}) = \{v G(\mathcal{I}) \mid v \in
\mathbb{F}_2^K\}$. -/
theorem mem_monomialCodeVec_iff_exists_vecMul {m : ℕ} {I : Finset (Finset (Fin m))}
    (hdec : IsDecreasingMonomialSet I) (c : Fin (2 ^ m) → ZMod 2) :
    c ∈ monomialCodeVec I ↔ ∃ v : {f // f ∈ I} → ZMod 2, v ᵥ* polarGeneratorMatrix I = c := by
  have hgen : (polarGeneratorMatrix I).generatedBy = monomialCodeVec I :=
    (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp (isGeneratorMatrix_polarGeneratorMatrix hdec)
  rw [← hgen]
  exact Matrix.mem_generatedBy_iff

/-- Dimension of `monomialCodeVec I` equals `#I`. -/
@[simp]
theorem finrank_monomialCodeVec {m : ℕ} (I : Finset (Finset (Fin m))) :
    Module.finrank (ZMod 2) (monomialCodeVec I) = #I := by
  rw [monomialCodeVec_def, LinearEquiv.finrank_map_eq, finrank_monomialCode]

end PolarTransform

/-! ### 2. Monomial sets, degree stratification, and concrete sub-channel examples -/

section MonomialExamples

/-- The set $\mathcal{M}_m$ of all square-free monomials in $m$ variables. -/
def allMonomials (m : ℕ) : Finset (Finset (Fin m)) := Finset.univ

/-- Definitional formula for `allMonomials`. -/
theorem allMonomials_def (m : ℕ) : allMonomials m = Finset.univ := (rfl)

/-- Cardinality of $\mathcal{M}_m$ is $2^m$. -/
@[simp]
theorem card_allMonomials (m : ℕ) : #(allMonomials m) = 2 ^ m := by
  rw [allMonomials_def, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]

/-- Degree-$j$ stratum $\mathcal{I}_j = \{f \in \mathcal{I} \mid |f| = j\}$. -/
def degreeSubset {m : ℕ} (I : Finset (Finset (Fin m))) (j : ℕ) : Finset (Finset (Fin m)) :=
  I.filter fun f ↦ f.card = j

/-- Definitional formula for `degreeSubset`. -/
theorem degreeSubset_def {m : ℕ} (I : Finset (Finset (Fin m))) (j : ℕ) :
    degreeSubset I j = I.filter fun f ↦ f.card = j := (rfl)

/-- Membership criterion for `degreeSubset`. -/
@[simp, grind =]
theorem mem_degreeSubset_iff {m : ℕ} {I : Finset (Finset (Fin m))} {j : ℕ}
    {f : Finset (Fin m)} : f ∈ degreeSubset I j ↔ f ∈ I ∧ f.card = j := by
  simp [degreeSubset_def]

/-- Degree ranking decomposes $\mathcal{I} = \bigcup_{j=0}^{m} \mathcal{I}_j$. -/
theorem biUnion_degreeSubset {m : ℕ} (I : Finset (Finset (Fin m))) :
    (Finset.range (m + 1)).biUnion (degreeSubset I) = I := by
  ext f; simp only [Finset.mem_biUnion, Finset.mem_range, mem_degreeSubset_iff]
  refine ⟨fun ⟨_, _, hf, _⟩ ↦ hf, fun hf ↦ ⟨f.card, ?_, hf, rfl⟩⟩
  have hle : f.card ≤ m := by simpa using Finset.card_le_univ f
  omega

/-- Sub-channel index set associated to a monomial family `I`. -/
def monomialIndexSet {m : ℕ} (I : Finset (Finset (Fin m))) : Finset (Fin (2 ^ m)) :=
  I.image subchannelIndex

/-- Definitional formula for `monomialIndexSet`. -/
theorem monomialIndexSet_def {m : ℕ} (I : Finset (Finset (Fin m))) :
    monomialIndexSet I = I.image subchannelIndex := (rfl)

/-- Membership criterion for `monomialIndexSet`. -/
@[simp, grind =]
theorem mem_monomialIndexSet_iff {m : ℕ} {I : Finset (Finset (Fin m))} {i : Fin (2 ^ m)} :
    i ∈ monomialIndexSet I ↔ ∃ f ∈ I, subchannelIndex f = i := by
  simp [monomialIndexSet_def]

/-- Cardinality of `monomialIndexSet I` equals `#I`. -/
@[simp]
theorem card_monomialIndexSet {m : ℕ} (I : Finset (Finset (Fin m))) :
    #(monomialIndexSet I) = #I :=
  Finset.card_image_of_injective I subchannelIndex_injective

/-- For $m = 2$, $\mathcal{M}_2 = \{x_0 x_1, x_1, x_0, \mathbf{1}\}$. -/
theorem allMonomials_two :
    allMonomials 2 = ({{0, 1}, {1}, {0}, ∅} : Finset (Finset (Fin 2))) := by decide

/-- For $m = 2$, the sub-channel indices of `{0, 1}, {1}, {0}, ∅` are `0, 1, 2, 3`. -/
theorem subchannelIndex_two_examples :
    subchannelIndex ({0, 1} : Finset (Fin 2)) = ⟨0, by decide⟩ ∧
    subchannelIndex ({1} : Finset (Fin 2)) = ⟨1, by decide⟩ ∧
    subchannelIndex ({0} : Finset (Fin 2)) = ⟨2, by decide⟩ ∧
    subchannelIndex (∅ : Finset (Fin 2)) = ⟨3, by decide⟩ := by decide

/-- Explicit $4 \times 4$ polar matrix $G_2^{\otimes 2}$. -/
theorem polarMatrix_two_eq :
    polarMatrix 2 = !![1, 0, 0, 0; 1, 1, 0, 0; 1, 0, 1, 0; 1, 1, 1, 1] := by
  ext i j; rw [polarMatrix_entry]; fin_cases i <;> fin_cases j <;> decide

/-- Remark 1 example: for $m = 4$, index $12 = (1100)_2$ corresponds to $x_0 x_1$
(binary exponent $3 = (0011)_2$). -/
theorem subchannelIndexEquiv_symm_twelve_four :
    (subchannelIndexEquiv 4).symm ⟨12, by decide⟩ = ({0, 1} : Finset (Fin 4)) ∧
      monomialToNat ({0, 1} : Finset (Fin 4)) = ⟨3, by decide⟩ := by decide

end MonomialExamples

/-! ### 3. Minimum-weight enumeration and freedom monotonicity -/

section MinWeightEnumerationAndFreedom

/-- `monomialCode I` and `monomialCodeVec I` are permutation-equivalent linear codes. -/
theorem isPermutationEquivalent_monomialCodeVec {m : ℕ} (I : Finset (Finset (Fin m))) :
    IsPermutationEquivalent (monomialCode I) (monomialCodeVec I) :=
  isPermutationEquivalent_iff.mpr ⟨(bitsEquivVec m).symm, rfl⟩

/-- Minimum Hamming distance of `monomialCodeVec I` for a nonempty decreasing monomial set `I`. -/
theorem hammingMinDist_monomialCodeVec {m : ℕ} {I : Finset (Finset (Fin m))}
    (hI : I.Nonempty) (hdec : IsDecreasingMonomialSet I) :
    Set.hammingMinDist (monomialCodeVec I : Set (Fin (2 ^ m) → ZMod 2)) =
      2 ^ (m - I.sup Finset.card) := by
  rw [← (isPermutationEquivalent_monomialCodeVec I).hammingMinDist_eq]
  exact hammingMinDist_monomialCode hI hdec

/-- Equation (1) (`\eqref{eq:sum_A_wm}`) on `monomialCodeVec I`:
$|W_{w_{\min}}(\mathcal{I})| = \sum_{f \in \mathcal{I}_r} 2^{r + |\lambda_f(f)|}$. -/
theorem weightDistribution_hammingMinDist_monomialCodeVec {m : ℕ} {I : Finset (Finset (Fin m))}
    (hdec : IsDecreasingMonomialSet I) :
    (monomialCodeVec I : Set (Fin (2 ^ m) → ZMod 2)).weightDistribution
        (2 ^ (m - I.sup Finset.card)) =
      ∑ f ∈ degreeSubset I (I.sup Finset.card),
        2 ^ (I.sup Finset.card + monomialFreedomOn f f) := by
  rw [← (isPermutationEquivalent_monomialCodeVec I).weightDistribution_eq]
  exact weightDistribution_hammingMinDist_monomialCode hdec

private lemma sum_pow_freedom_bij {m : ℕ} {I J : Finset (Finset (Fin m))}
    (hsup : I.sup Finset.card = J.sup Finset.card) (φ : Finset (Fin m) → Finset (Fin m))
    (hmap : ∀ f ∈ degreeSubset I (I.sup Finset.card), φ f ∈ degreeSubset J (I.sup Finset.card))
    (hinj : ∀ f₁ ∈ degreeSubset I (I.sup Finset.card),
      ∀ f₂ ∈ degreeSubset I (I.sup Finset.card), φ f₁ = φ f₂ → f₁ = f₂)
    (hsurj : ∀ g ∈ degreeSubset J (I.sup Finset.card),
      ∃ f ∈ degreeSubset I (I.sup Finset.card), φ f = g) :
    (∑ f ∈ degreeSubset I (I.sup Finset.card),
        2 ^ (I.sup Finset.card + monomialFreedom (φ f))) =
      ∑ g ∈ degreeSubset J (J.sup Finset.card),
        2 ^ (J.sup Finset.card + monomialFreedom g) := by
  rw [← hsup]
  exact Finset.sum_bij (s := degreeSubset I (I.sup Finset.card))
    (t := degreeSubset J (I.sup Finset.card))
    (f := fun f ↦ 2 ^ (I.sup Finset.card + monomialFreedom (φ f)))
    (g := fun g ↦ 2 ^ (I.sup Finset.card + monomialFreedom g))
    (fun f _ ↦ φ f) hmap (fun f₁ hf₁ f₂ hf₂ ↦ hinj f₁ hf₁ f₂ hf₂)
    (fun g hg ↦ by rcases hsurj g hg with ⟨f, hf, hfg⟩; exact ⟨f, hf, hfg⟩)
    fun _ _ ↦ rfl

/-- Remark 2 (`rem:lambda_contrib`): if `I, J` are decreasing with the same top degree `r` and a
bijection `φ : degreeSubset I r → degreeSubset J r` satisfies `|\lambda_f| ≤ |\lambda_{φ f}|`,
then `A_{w_min}(I) ≤ A_{w_min}(J)`. -/
theorem weightDistribution_minDist_le_of_bijective_freedom_le {m : ℕ}
    {I J : Finset (Finset (Fin m))} (hI : IsDecreasingMonomialSet I)
    (hJ : IsDecreasingMonomialSet J) (hsup : I.sup Finset.card = J.sup Finset.card)
    (φ : Finset (Fin m) → Finset (Fin m))
    (hmap : ∀ f ∈ degreeSubset I (I.sup Finset.card), φ f ∈ degreeSubset J (I.sup Finset.card))
    (hinj : ∀ f₁ ∈ degreeSubset I (I.sup Finset.card),
      ∀ f₂ ∈ degreeSubset I (I.sup Finset.card), φ f₁ = φ f₂ → f₁ = f₂)
    (hsurj : ∀ g ∈ degreeSubset J (I.sup Finset.card),
      ∃ f ∈ degreeSubset I (I.sup Finset.card), φ f = g)
    (hle : ∀ f ∈ degreeSubset I (I.sup Finset.card),
      monomialFreedom f ≤ monomialFreedom (φ f)) :
    (monomialCode I : Set ((Fin m → ZMod 2) → ZMod 2)).weightDistribution
        (2 ^ (m - I.sup Finset.card)) ≤
      (monomialCode J : Set ((Fin m → ZMod 2) → ZMod 2)).weightDistribution
        (2 ^ (m - I.sup Finset.card)) := by
  have h1 := weightDistribution_hammingMinDist_monomialCode hI
  have h2 := weightDistribution_hammingMinDist_monomialCode hJ
  simp only [← degreeSubset_def] at h1 h2
  rw [h1]
  conv_rhs => rw [hsup, h2]
  rw [← sum_pow_freedom_bij hsup φ hmap hinj hsurj]
  exact Finset.sum_le_sum fun f hf ↦
    Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left (hle f hf) _)

/-- Strict Remark 2 comparison: if additionally some `f₀ ∈ degreeSubset I r` satisfies
`|\lambda_{f₀}| < |\lambda_{φ f₀}|`, then `A_{w_min}(I) < A_{w_min}(J)`. -/
theorem weightDistribution_minDist_lt_of_bijective_freedom_lt {m : ℕ}
    {I J : Finset (Finset (Fin m))} (hI : IsDecreasingMonomialSet I)
    (hJ : IsDecreasingMonomialSet J) (hsup : I.sup Finset.card = J.sup Finset.card)
    (φ : Finset (Fin m) → Finset (Fin m))
    (hmap : ∀ f ∈ degreeSubset I (I.sup Finset.card), φ f ∈ degreeSubset J (I.sup Finset.card))
    (hinj : ∀ f₁ ∈ degreeSubset I (I.sup Finset.card),
      ∀ f₂ ∈ degreeSubset I (I.sup Finset.card), φ f₁ = φ f₂ → f₁ = f₂)
    (hsurj : ∀ g ∈ degreeSubset J (I.sup Finset.card),
      ∃ f ∈ degreeSubset I (I.sup Finset.card), φ f = g)
    (hle : ∀ f ∈ degreeSubset I (I.sup Finset.card),
      monomialFreedom f ≤ monomialFreedom (φ f))
    (hlt : ∃ f₀ ∈ degreeSubset I (I.sup Finset.card),
      monomialFreedom f₀ < monomialFreedom (φ f₀)) :
    (monomialCode I : Set ((Fin m → ZMod 2) → ZMod 2)).weightDistribution
        (2 ^ (m - I.sup Finset.card)) <
      (monomialCode J : Set ((Fin m → ZMod 2) → ZMod 2)).weightDistribution
        (2 ^ (m - I.sup Finset.card)) := by
  have h1 := weightDistribution_hammingMinDist_monomialCode hI
  have h2 := weightDistribution_hammingMinDist_monomialCode hJ
  simp only [← degreeSubset_def] at h1 h2
  rw [h1]
  conv_rhs => rw [hsup, h2]
  rw [← sum_pow_freedom_bij hsup φ hmap hinj hsurj]
  rcases hlt with ⟨f₀, hf₀, hlt₀⟩
  exact Finset.sum_lt_sum
    (fun f hf ↦ Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left (hle f hf) _))
    ⟨f₀, hf₀, Nat.pow_lt_pow_right (by decide) (Nat.add_lt_add_left hlt₀ _)⟩

/-- Single-monomial replacement specialization of Remark 2: replacing `g₀ ∈ J_r` by `f₀ ∉ J \ {g₀}`
of degree `r` with `|\lambda_{f₀}| < |\lambda_{g₀}|` strictly decreases `A_{w_min}`. -/
theorem weightDistribution_minDist_lt_of_replace {m : ℕ} {J : Finset (Finset (Fin m))}
    {f₀ g₀ : Finset (Fin m)} (hI : IsDecreasingMonomialSet (insert f₀ (J.erase g₀)))
    (hJ : IsDecreasingMonomialSet J) (hg₀ : g₀ ∈ degreeSubset J (J.sup Finset.card))
    (hf₀_not : f₀ ∉ J.erase g₀) (hf₀_deg : f₀.card = J.sup Finset.card)
    (hlt : monomialFreedom f₀ < monomialFreedom g₀) :
    let I := insert f₀ (J.erase g₀)
    #I = #J ∧ I.sup Finset.card = J.sup Finset.card ∧
      (monomialCode I : Set ((Fin m → ZMod 2) → ZMod 2)).weightDistribution
          (2 ^ (m - J.sup Finset.card)) <
        (monomialCode J : Set ((Fin m → ZMod 2) → ZMod 2)).weightDistribution
          (2 ^ (m - J.sup Finset.card)) := by
  classical
  intro I
  have hg₀J : g₀ ∈ J := (mem_degreeSubset_iff.mp hg₀).1
  have hcard : #I = #J := by
    rw [Finset.card_insert_of_notMem hf₀_not, Finset.card_erase_of_mem hg₀J]
    have hpos : 0 < #J := Finset.card_pos.mpr ⟨g₀, hg₀J⟩
    omega
  have hsup : I.sup Finset.card = J.sup Finset.card := by
    refine le_antisymm (Finset.sup_le fun f hf ↦ ?_) ?_
    · rcases Finset.mem_insert.mp hf with rfl | hfe
      · exact hf₀_deg.le
      · exact Finset.le_sup (Finset.erase_subset _ _ hfe)
    · exact hf₀_deg ▸ Finset.le_sup (Finset.mem_insert_self f₀ _)
  have hIr : degreeSubset I (I.sup Finset.card) =
      insert f₀ ((degreeSubset J (J.sup Finset.card)).erase g₀) := by
    ext f; simp only [I, hsup, mem_degreeSubset_iff, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun ⟨hf, hd⟩ ↦ hf.elim (Or.inl ·) fun h ↦ Or.inr ⟨h.1, h.2, hd⟩,
      fun h ↦ h.elim (fun he ↦ ⟨Or.inl he, he ▸ hf₀_deg⟩) fun h ↦ ⟨Or.inr ⟨h.1, h.2.1⟩, h.2.2⟩⟩
  have hf₀_not_deg : f₀ ∉ (degreeSubset J (J.sup Finset.card)).erase g₀ := fun h ↦ hf₀_not <|
    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp h).1, (mem_degreeSubset_iff.mp
      (Finset.mem_erase.mp h).2).1⟩
  have hI_sum :
      (monomialCode I : Set ((Fin m → ZMod 2) → ZMod 2)).weightDistribution
          (2 ^ (m - J.sup Finset.card)) =
        2 ^ (J.sup Finset.card + monomialFreedom f₀) +
          ∑ f ∈ (degreeSubset J (J.sup Finset.card)).erase g₀,
            2 ^ (J.sup Finset.card + monomialFreedom f) := by
    have h := weightDistribution_hammingMinDist_monomialCode hI
    simp only [← degreeSubset_def] at h
    rw [hIr] at h
    rw [hsup] at h
    rw [h, Finset.sum_insert hf₀_not_deg]
  have hJ_sum :
      (monomialCode J : Set ((Fin m → ZMod 2) → ZMod 2)).weightDistribution
          (2 ^ (m - J.sup Finset.card)) =
        2 ^ (J.sup Finset.card + monomialFreedom g₀) +
          ∑ f ∈ (degreeSubset J (J.sup Finset.card)).erase g₀,
            2 ^ (J.sup Finset.card + monomialFreedom f) := by
    have h := weightDistribution_hammingMinDist_monomialCode hJ
    simp only [← degreeSubset_def] at h
    rw [h, ← Finset.add_sum_erase (degreeSubset J (J.sup Finset.card))
      (fun f ↦ 2 ^ (J.sup Finset.card + monomialFreedom f)) hg₀]
  refine ⟨hcard, hsup, ?_⟩
  rw [hI_sum, hJ_sum]
  exact Nat.add_lt_add_right (Nat.pow_lt_pow_right (by decide) (Nat.add_lt_add_left hlt _)) _

/-- Concrete $m = 5$ decreasing monomial set with smaller degree-2 freedom (`A_8 = 44`). -/
def exampleLambdaSwapLow : Finset (Finset (Fin 5)) :=
  (Finset.univ.filter fun s : Finset (Fin 5) ↦ s.card ≤ 1) ∪ {{0, 1}, {0, 2}, {0, 3}, {1, 2}}

/-- Concrete $m = 5$ decreasing monomial set with larger degree-2 freedom (`A_8 = 60`). -/
def exampleLambdaSwapHigh : Finset (Finset (Fin 5)) :=
  (Finset.univ.filter fun s : Finset (Fin 5) ↦ s.card ≤ 1) ∪ {{0, 1}, {0, 2}, {0, 3}, {0, 4}}

/-- Both `exampleLambdaSwapLow` and `exampleLambdaSwapHigh` are decreasing monomial sets of size
`10`, with minimum-weight multiplicities `44 < 60`. -/
theorem exampleLambdaSwap_spec :
    IsDecreasingMonomialSet exampleLambdaSwapLow ∧
    IsDecreasingMonomialSet exampleLambdaSwapHigh ∧
    #exampleLambdaSwapLow = 10 ∧ #exampleLambdaSwapHigh = 10 ∧
    (monomialCode exampleLambdaSwapLow : Set ((Fin 5 → ZMod 2) → ZMod 2)).weightDistribution 8 =
      44 ∧
    (monomialCode exampleLambdaSwapHigh : Set ((Fin 5 → ZMod 2) → ZMod 2)).weightDistribution 8 =
      60 := by
  have hLow : IsDecreasingMonomialSet exampleLambdaSwapLow := by
    intro f g hf hgf
    have hmax : ∀ s ∈ exampleLambdaSwapLow, s.card ≤ 2 := by decide
    have hgc : g.card ≤ 2 := (monomialRelLE_card_le hgf).trans (hmax f hf)
    by_cases hg1 : g.card ≤ 1
    · exact (by decide : ∀ s : Finset (Fin 5), s.card ≤ 1 → s ∈ exampleLambdaSwapLow) g hg1
    · have hg2 : g.card = 2 := by omega
      have hf2 : f.card = 2 := by have := monomialRelLE_card_le hgf; have := hmax f hf; omega
      have hsh := (monomialRelLE_iff_monomialShiftLE_of_card_eq (hg2.trans hf2.symm)).mp hgf
      have hfm : ∀ s ∈ exampleLambdaSwapLow, s.card = 2 → ∑ i ∈ s, (i : ℕ) ≤ 3 := by decide
      have hcl : ∀ s : Finset (Fin 5), s.card = 2 → ∑ i ∈ s, (i : ℕ) ≤ 3 →
          s ∈ exampleLambdaSwapLow := by decide
      exact hcl g hg2 ((monomialShiftLE_sum_le hsh).trans (hfm f hf hf2))
  have hHigh : IsDecreasingMonomialSet exampleLambdaSwapHigh := by
    intro f g hf hgf
    have hmax : ∀ s ∈ exampleLambdaSwapHigh, s.card ≤ 2 := by decide
    have hgc : g.card ≤ 2 := (monomialRelLE_card_le hgf).trans (hmax f hf)
    by_cases hg1 : g.card ≤ 1
    · exact (by decide : ∀ s : Finset (Fin 5), s.card ≤ 1 → s ∈ exampleLambdaSwapHigh) g hg1
    · have hg2 : g.card = 2 := by omega
      have hf2 : f.card = 2 := by have := monomialRelLE_card_le hgf; have := hmax f hf; omega
      have hsh := (monomialRelLE_iff_monomialShiftLE_of_card_eq (hg2.trans hf2.symm)).mp hgf
      have hf0 : ∀ s ∈ exampleLambdaSwapHigh, s.card = 2 → (0 : Fin 5) ∈ s := by decide
      have h1le : 1 ≤ (f.filter (· ≤ (0 : Fin 5))).card :=
        Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨hf0 f hf hf2, le_rfl⟩⟩
      rcases Finset.card_pos.mp (h1le.trans (hsh.2 0)) with ⟨x, hx⟩
      rw [Finset.mem_filter] at hx
      have h0g : (0 : Fin 5) ∈ g := (Fin.ext (by omega) : x = 0) ▸ hx.1
      exact (by decide : ∀ s : Finset (Fin 5), s.card = 2 → (0 : Fin 5) ∈ s →
        s ∈ exampleLambdaSwapHigh) g hg2 h0g
  have hsupL : exampleLambdaSwapLow.sup Finset.card = 2 := by decide
  have hsupH : exampleLambdaSwapHigh.sup Finset.card = 2 := by decide
  have hwL := weightDistribution_hammingMinDist_monomialCode hLow
  have hwH := weightDistribution_hammingMinDist_monomialCode hHigh
  rw [hsupL] at hwL; rw [hsupH] at hwH
  have hvL : (∑ f ∈ exampleLambdaSwapLow.filter (·.card = 2), 2 ^ (2 + monomialFreedom f)) =
      44 := by decide
  have hvH : (∑ f ∈ exampleLambdaSwapHigh.filter (·.card = 2), 2 ^ (2 + monomialFreedom f)) =
      60 := by decide
  exact ⟨hLow, hHigh, by decide, by decide, hwL.trans (by simpa using hvL),
    hwH.trans (by simpa using hvH)⟩

end MinWeightEnumerationAndFreedom

/-! ### 4. Union-Bhattacharyya bound (`\eqref{eq:union_Bh_bound}`) -/

section UnionBhattacharyyaBound

/-- AWGN Bhattacharyya parameter $\gamma = \exp(-R \cdot E_b/N_0)$. -/
def bhattacharyyaGamma (R snr : ℝ) : ℝ := Real.exp (-R * snr)

/-- Definitional formula for `bhattacharyyaGamma`. -/
theorem bhattacharyyaGamma_def (R snr : ℝ) :
    bhattacharyyaGamma R snr = Real.exp (-R * snr) := (rfl)

/-- Pointwise evaluation formula for `bhattacharyyaGamma`. -/
@[simp, grind =]
theorem bhattacharyyaGamma_apply (R snr : ℝ) :
    bhattacharyyaGamma R snr = Real.exp (-R * snr) := (rfl)

/-- Positivity of the Bhattacharyya parameter. -/
theorem bhattacharyyaGamma_pos (R snr : ℝ) : 0 < bhattacharyyaGamma R snr := Real.exp_pos _

/-- For `0 < R` and `0 < snr`, `bhattacharyyaGamma R snr < 1`. -/
theorem bhattacharyyaGamma_lt_one {R snr : ℝ} (hR : 0 < R) (hsnr : 0 < snr) :
    bhattacharyyaGamma R snr < 1 := by
  rw [bhattacharyyaGamma_apply, Real.exp_lt_one_iff]; nlinarith

/-- For `0 < R`, `bhattacharyyaGamma R` is strictly decreasing in SNR. -/
theorem bhattacharyyaGamma_strictAnti_snr {R : ℝ} (hR : 0 < R) :
    StrictAnti (bhattacharyyaGamma R) := fun _ _ h ↦ by
  rw [bhattacharyyaGamma_apply, bhattacharyyaGamma_apply, Real.exp_lt_exp]; nlinarith

/-- Exponential decay of `(bhattacharyyaGamma R snr) ^ w` as a function of weight `w`. -/
theorem bhattacharyyaGamma_pow_strictAnti {R snr : ℝ} (hR : 0 < R) (hsnr : 0 < snr) :
    StrictAnti (fun w : ℕ ↦ (bhattacharyyaGamma R snr) ^ w) := fun _ _ hab ↦
  pow_lt_pow_right_of_lt_one₀ (bhattacharyyaGamma_pos R snr)
    (bhattacharyyaGamma_lt_one hR hsnr) hab

/-- Union-Bhattacharyya bound $\sum_{w = w_{\min}}^{N} |W_w(\mathcal{C})| \gamma^w$. -/
def unionBhattacharyyaBound {ι : Type*} [Fintype ι] (C : Set (ι → ZMod 2))
    (wMin : ℕ) (γ : ℝ) : ℝ :=
  ∑ w ∈ Finset.Icc wMin (Fintype.card ι), (C.weightDistribution w : ℝ) * γ ^ w

/-- Definitional formula for `unionBhattacharyyaBound`. -/
theorem unionBhattacharyyaBound_def {ι : Type*} [Fintype ι] (C : Set (ι → ZMod 2))
    (wMin : ℕ) (γ : ℝ) :
    unionBhattacharyyaBound C wMin γ =
      ∑ w ∈ Finset.Icc wMin (Fintype.card ι), (C.weightDistribution w : ℝ) * γ ^ w := (rfl)

/-- Nonnegativity of `unionBhattacharyyaBound` for `0 ≤ γ`. -/
theorem unionBhattacharyyaBound_nonneg {ι : Type*} [Fintype ι]
    (C : Set (ι → ZMod 2)) (wMin : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) :
    0 ≤ unionBhattacharyyaBound C wMin γ :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hγ _)

/-- Connection to `Set.weightEnumerator`: $W_{\mathcal{C}}(1, \gamma) = 1 +
\mathrm{unionBhattacharyyaBound}\, \mathcal{C}\, w_{\min}\, \gamma$. -/
theorem aeval_weightEnumerator_one_eq_one_add_unionBhattacharyyaBound {ι : Type*} [Fintype ι]
    {C : Set (ι → ZMod 2)} (h0 : 0 ∈ C) {wMin : ℕ} (hwMin : 0 < wMin)
    (hmin : ∀ c ∈ C, c ≠ 0 → wMin ≤ hammingNorm c) (γ : ℝ) :
    MvPolynomial.aeval ![1, γ] C.weightEnumerator = 1 + unionBhattacharyyaBound C wMin γ := by
  have hC : C.Finite := Set.toFinite C
  rw [Set.weightEnumerator_def, map_sum]
  have hsum :
      (∑ w ∈ Finset.range (Fintype.card ι + 1),
        (MvPolynomial.aeval ![1, γ])
          (MvPolynomial.C (C.weightDistribution w : ℤ) * X 0 ^ (Fintype.card ι - w) *
            X 1 ^ w)) =
        ∑ w ∈ Finset.range (Fintype.card ι + 1), (C.weightDistribution w : ℝ) * γ ^ w :=
    Finset.sum_congr rfl fun w _ ↦ by simp
  rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.zero_lt_succ _)),
    Set.weightDistribution_zero h0, Nat.cast_one, pow_zero, mul_one]
  congr 1
  refine (Finset.sum_subset (fun w hw ↦ ?_) fun w hw hwIcc ↦ ?_).symm
  · rw [Finset.mem_Icc] at hw
    exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  · rw [Finset.mem_erase, Finset.mem_range] at hw; rw [Finset.mem_Icc] at hwIcc
    have hwd0 : C.weightDistribution w = 0 := by
      by_contra hne
      rcases (Set.weightDistribution_ne_zero_iff hC).mp hne with ⟨c, hc, hcw⟩
      have hc0 : c ≠ 0 := fun h ↦ by simp [h] at hcw; exact hw.1 hcw.symm
      have := hmin c hc hc0; omega
    simp [hwd0]

/-- At `γ = 1`, `1 + unionBhattacharyyaBound C (hammingMinDist C) 1 = Nat.card C` via
`TauCeti.aeval_weightEnumerator_diag`. -/
theorem unionBhattacharyyaBound_one {ι : Type*} [Fintype ι] (C : LinearCode (ZMod 2) ι)
    [Nontrivial C] :
    unionBhattacharyyaBound (C : Set (ι → ZMod 2))
        (Set.hammingMinDist (C : Set (ι → ZMod 2))) 1 =
      (Nat.card C : ℝ) - 1 := by
  have hC : (C : Set (ι → ZMod 2)).Finite := Set.toFinite _
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy⟩ := exists_pair_ne C
  have hnt : (C : Set (ι → ZMod 2)).Nontrivial := ⟨x, hx, y, hy, fun h ↦ hxy (Subtype.ext h)⟩
  have hpos : 0 < Set.hammingMinDist (C : Set (ι → ZMod 2)) := Set.hammingMinDist_pos_iff.mpr hnt
  have hmin : ∀ c ∈ (C : Set (ι → ZMod 2)), c ≠ 0 →
      Set.hammingMinDist (C : Set (ι → ZMod 2)) ≤ hammingNorm c := fun c hc hc0 ↦
    Set.hammingMinDist_le_hammingNorm C.zero_mem hc hc0
  have hev := aeval_weightEnumerator_one_eq_one_add_unionBhattacharyyaBound
    C.zero_mem hpos hmin (1 : ℝ)
  have hdiag := TauCeti.aeval_weightEnumerator_diag (C := (C : Set (ι → ZMod 2))) (1 : ℝ) hC
  rw [one_pow, mul_one, SetLike.coe_sort_coe] at hdiag
  rw [hev] at hdiag; linarith

/-- Union-Bhattacharyya bound (`\eqref{eq:union_Bh_bound}`): on `(Ω, μ)`, an ML error event covered
by pairwise errors `pairwiseErr c` of probability `≤ γ ^ hammingNorm c` satisfies
`μ.real errEvent ≤ unionBhattacharyyaBound C wMin γ`. -/
theorem measureReal_mlError_le_unionBhattacharyyaBound {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [Fintype ι] (C : LinearCode (ZMod 2) ι)
    (wMin : ℕ) (γ : ℝ) (errEvent : Set Ω) (pairwiseErr : (ι → ZMod 2) → Set Ω)
    (hw : ∀ c ∈ C, c ≠ 0 → wMin ≤ hammingNorm c)
    (hsub : ∀ ω ∈ errEvent, ∃ c ∈ C, c ≠ 0 ∧ ω ∈ pairwiseErr c)
    (hpw : ∀ c ∈ C, c ≠ 0 → μ.real (pairwiseErr c) ≤ γ ^ hammingNorm c) :
    μ.real errEvent ≤ unionBhattacharyyaBound (C : Set (ι → ZMod 2)) wMin γ := by
  classical
  let hC := Set.toFinite (C : Set (ι → ZMod 2))
  let S : Finset (ι → ZMod 2) := hC.toFinset.erase 0
  have hcov : errEvent ⊆ ⋃ c ∈ S, pairwiseErr c := fun ω hω ↦ by
    rcases hsub ω hω with ⟨c, hc, hc0, hpc⟩
    exact Set.mem_biUnion (Finset.mem_erase.mpr ⟨hc0, hC.mem_toFinset.mpr hc⟩) hpc
  have h1 : μ.real errEvent ≤ ∑ c ∈ S, μ.real (pairwiseErr c) :=
    (measureReal_mono hcov (measure_ne_top μ _)).trans (measureReal_biUnion_finset_le S pairwiseErr)
  have h2 : ∑ c ∈ S, μ.real (pairwiseErr c) ≤ ∑ c ∈ S, γ ^ hammingNorm c :=
    Finset.sum_le_sum fun c hc ↦
      hpw c (hC.mem_toFinset.mp (Finset.mem_erase.mp hc).2) (Finset.mem_erase.mp hc).1
  have hmaps : Set.MapsTo hammingNorm (S : Set (ι → ZMod 2))
      (Finset.Icc wMin (Fintype.card ι) : Set ℕ) := fun c hc ↦ by
    rw [Finset.mem_coe, Finset.mem_erase, hC.mem_toFinset] at hc
    exact Finset.mem_Icc.mpr ⟨hw c hc.2 hc.1, hammingNorm_le_card_fintype⟩
  have hfib : ∑ c ∈ S, γ ^ hammingNorm c =
      ∑ w ∈ Finset.Icc wMin (Fintype.card ι),
        ∑ _c ∈ S.filter (fun c ↦ hammingNorm c = w), γ ^ w := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun c hc ↦ by
      rw [(Finset.mem_filter.mp hc).2]
  have hbound :
      (∑ w ∈ Finset.Icc wMin (Fintype.card ι),
        ∑ _c ∈ S.filter (fun c ↦ hammingNorm c = w), γ ^ w) ≤
      unionBhattacharyyaBound (C : Set (ι → ZMod 2)) wMin γ := by
    rw [unionBhattacharyyaBound_def]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_le : (S.filter fun c ↦ hammingNorm c = w).card ≤
        (C : Set (ι → ZMod 2)).weightDistribution w := by
      rw [Set.weightDistribution_eq_card_filter hC w]
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset 0 _))
    by_cases hcard0 : (S.filter fun c ↦ hammingNorm c = w).card = 0
    · rw [hcard0, Nat.cast_zero, zero_mul]
      rcases eq_or_ne w 0 with rfl | hw0
      · simp [Set.weightDistribution_zero C.zero_mem]
      · have hdist0 : (C : Set (ι → ZMod 2)).weightDistribution w = 0 := by
          by_contra hne
          rcases (Set.weightDistribution_ne_zero_iff hC).mp hne with ⟨c, hc, hcw⟩
          have hc0 : c ≠ 0 := fun h ↦ by simp [h] at hcw; exact hw0 hcw.symm
          have hmem : c ∈ S.filter (fun c ↦ hammingNorm c = w) :=
            Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hc0, hC.mem_toFinset.mpr hc⟩, hcw⟩
          have := Finset.card_pos.mpr ⟨c, hmem⟩; omega
        simp [hdist0]
    · rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hcard0) with ⟨c, hc⟩
      have hcS := (Finset.mem_filter.mp hc).1
      rw [Finset.mem_erase, hC.mem_toFinset] at hcS
      have hγ : 0 ≤ γ ^ w := by
        have hle := hpw c hcS.2 hcS.1
        rw [(Finset.mem_filter.mp hc).2] at hle
        exact measureReal_nonneg.trans hle
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) hγ
  exact h1.trans (h2.trans (hfib ▸ hbound))

/-- Tail truncation bound for `unionBhattacharyyaBound` when `0 ≤ γ ≤ 1`. -/
theorem unionBhattacharyyaBound_tail_le {ι : Type*} [Fintype ι] (C : Set (ι → ZMod 2))
    (wMin k : ℕ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    unionBhattacharyyaBound C wMin γ -
        ∑ w ∈ Finset.Icc wMin k, (C.weightDistribution w : ℝ) * γ ^ w ≤
      (Nat.card C : ℝ) * γ ^ (k + 1) := by
  classical
  have hC : C.Finite := Set.toFinite C
  let s1 := Finset.Icc wMin k ∩ Finset.Icc wMin (Fintype.card ι)
  have hsub : Finset.Icc wMin (Fintype.card ι) =
      (Finset.Icc wMin (Fintype.card ι) \ Finset.Icc wMin k) ∪ s1 := by
    ext w; simp only [s1, Finset.mem_union, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_inter]
    omega
  have hs1_eq : ∑ w ∈ Finset.Icc wMin k, (C.weightDistribution w : ℝ) * γ ^ w =
      ∑ w ∈ s1, (C.weightDistribution w : ℝ) * γ ^ w := by
    refine (Finset.sum_subset Finset.inter_subset_left fun w hw hns1 ↦ ?_).symm
    rw [Finset.mem_inter, Finset.mem_Icc, Finset.mem_Icc] at hns1
    rw [Finset.mem_Icc] at hw
    rw [Set.weightDistribution_eq_zero_of_card_lt (by omega), Nat.cast_zero, zero_mul]
  have hdisj : Disjoint (Finset.Icc wMin (Fintype.card ι) \ Finset.Icc wMin k) s1 :=
    Disjoint.mono_right Finset.inter_subset_left disjoint_sdiff_self_left
  have hsplit : unionBhattacharyyaBound C wMin γ =
      (∑ w ∈ Finset.Icc wMin (Fintype.card ι) \ Finset.Icc wMin k,
        (C.weightDistribution w : ℝ) * γ ^ w) +
      ∑ w ∈ Finset.Icc wMin k, (C.weightDistribution w : ℝ) * γ ^ w := by
    rw [unionBhattacharyyaBound_def, hs1_eq]
    conv_lhs => rw [hsub]
    exact Finset.sum_union hdisj
  have hdiff : unionBhattacharyyaBound C wMin γ -
      ∑ w ∈ Finset.Icc wMin k, (C.weightDistribution w : ℝ) * γ ^ w =
      ∑ w ∈ Finset.Icc wMin (Fintype.card ι) \ Finset.Icc wMin k,
        (C.weightDistribution w : ℝ) * γ ^ w := by linarith
  rw [hdiff]
  have hterm : ∑ w ∈ Finset.Icc wMin (Fintype.card ι) \ Finset.Icc wMin k,
      (C.weightDistribution w : ℝ) * γ ^ w ≤
      ∑ w ∈ Finset.Icc wMin (Fintype.card ι) \ Finset.Icc wMin k,
        (C.weightDistribution w : ℝ) * γ ^ (k + 1) := by
    refine Finset.sum_le_sum fun w hw ↦ ?_
    rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hw
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hγ0 hγ1 (by omega)) (Nat.cast_nonneg _)
  refine hterm.trans ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hγ0 _)
  have hle_range :
      ∑ w ∈ Finset.Icc wMin (Fintype.card ι) \ Finset.Icc wMin k, C.weightDistribution w ≤
      ∑ w ∈ Finset.range (Fintype.card ι + 1), C.weightDistribution w :=
    Finset.sum_le_sum_of_subset fun w hw ↦ by
      rw [Finset.mem_sdiff, Finset.mem_Icc] at hw; exact Finset.mem_range.mpr (by omega)
  exact_mod_cast hle_range.trans_eq (Set.sum_weightDistribution hC)

/-- Leading-term dominance: if `C₁.weightDistribution wMin < C₂.weightDistribution wMin`
(`wMin ≤ N`), then `unionBhattacharyyaBound C₁ wMin γ < unionBhattacharyyaBound C₂ wMin γ` for all
`0 < γ < 1 / (Nat.card C₁ + 1)`. -/
theorem unionBhattacharyyaBound_lt_of_weightDistribution_lt_small_gamma {ι : Type*} [Fintype ι]
    {C₁ C₂ : Set (ι → ZMod 2)} {wMin : ℕ} (hwN : wMin ≤ Fintype.card ι)
    (hlt : C₁.weightDistribution wMin < C₂.weightDistribution wMin)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ_small : γ < 1 / ((Nat.card C₁ : ℝ) + 1)) :
    unionBhattacharyyaBound C₁ wMin γ < unionBhattacharyyaBound C₂ wMin γ := by
  have hden : (0 : ℝ) < (Nat.card C₁ : ℝ) + 1 := by positivity
  have hγ1 : γ ≤ 1 := hγ_small.le.trans <|
    (div_le_one hden).mpr (by linarith [show (0 : ℝ) ≤ Nat.card C₁ from Nat.cast_nonneg _])
  have htail := unionBhattacharyyaBound_tail_le C₁ wMin wMin hγ0.le hγ1
  have hIcc_self : Finset.Icc wMin wMin = {wMin} := by ext w; simp
  rw [hIcc_self, Finset.sum_singleton] at htail
  have hC2_ge : (C₂.weightDistribution wMin : ℝ) * γ ^ wMin ≤
      unionBhattacharyyaBound C₂ wMin γ := by
    rw [unionBhattacharyyaBound_def]
    exact Finset.single_le_sum (f := fun w ↦ (C₂.weightDistribution w : ℝ) * γ ^ w)
      (fun w _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hγ0.le _))
      (Finset.mem_Icc.mpr ⟨le_rfl, hwN⟩)
  have hdiff_lead : (C₁.weightDistribution wMin : ℝ) + 1 ≤ C₂.weightDistribution wMin := by
    exact_mod_cast hlt
  have hpow_pos : 0 < γ ^ wMin := pow_pos hγ0 wMin
  have hmul_lt : (Nat.card C₁ : ℝ) * γ < 1 := by
    have h1 := (lt_div_iff₀ hden).mp hγ_small; linarith
  have hgap : (Nat.card C₁ : ℝ) * γ ^ (wMin + 1) < γ ^ wMin := by
    rw [pow_succ, mul_comm (γ ^ wMin) γ, ← mul_assoc]
    exact (mul_lt_mul_of_pos_right hmul_lt hpow_pos).trans_eq (one_mul _)
  nlinarith

/-- High-SNR leading-term dominance for positive rate `0 < R`. -/
theorem unionBhattacharyyaBound_lt_of_large_snr {ι : Type*} [Fintype ι]
    {C₁ C₂ : Set (ι → ZMod 2)} {wMin : ℕ} (hwN : wMin ≤ Fintype.card ι)
    (hlt : C₁.weightDistribution wMin < C₂.weightDistribution wMin) {R : ℝ} (hR : 0 < R) :
    ∃ snr₀ : ℝ, ∀ snr : ℝ, snr₀ < snr →
      unionBhattacharyyaBound C₁ wMin (bhattacharyyaGamma R snr) <
        unionBhattacharyyaBound C₂ wMin (bhattacharyyaGamma R snr) := by
  let c : ℝ := (Nat.card C₁ : ℝ) + 1
  have hc : 0 < c := by positivity
  refine ⟨-(Real.log (1 / c)) / R, fun snr hsnr ↦ ?_⟩
  refine unionBhattacharyyaBound_lt_of_weightDistribution_lt_small_gamma hwN hlt
    (bhattacharyyaGamma_pos R snr) ?_
  rw [bhattacharyyaGamma_apply, ← Real.exp_log (one_div_pos.mpr hc), Real.exp_lt_exp]
  have hmul : -(Real.log (1 / c)) < R * snr := (div_lt_iff₀ hR).mp hsnr |>.trans_eq (mul_comm _ _)
  linarith

end UnionBhattacharyyaBound

/-! ### 5. Successive cancellation (SC) decoding BLER formula (`\eqref{eq:SC_BLER}`) -/

section SCBLERFormula

/-- Event that sub-channel `i` is decoded correctly: `uHat ω i = u ω i`. -/
def scBitCorrect {Ω : Type*} {N : ℕ} (u uHat : Ω → Fin N → ZMod 2) (i : Fin N) : Set Ω :=
  {ω | uHat ω i = u ω i}

/-- Definitional formula for `scBitCorrect`. -/
theorem scBitCorrect_def {Ω : Type*} {N : ℕ} (u uHat : Ω → Fin N → ZMod 2) (i : Fin N) :
    scBitCorrect u uHat i = {ω | uHat ω i = u ω i} := (rfl)

/-- Prefix correct-decoding event on bits `0, ..., k - 1`. -/
def scPrefixCorrect {Ω : Type*} {N : ℕ} (u uHat : Ω → Fin N → ZMod 2) (k : ℕ) : Set Ω :=
  ⋂ j : Fin N, if (j : ℕ) < k then scBitCorrect u uHat j else Set.univ

/-- Definitional formula for `scPrefixCorrect`. -/
theorem scPrefixCorrect_def {Ω : Type*} {N : ℕ} (u uHat : Ω → Fin N → ZMod 2) (k : ℕ) :
    scPrefixCorrect u uHat k =
      ⋂ j : Fin N, if (j : ℕ) < k then scBitCorrect u uHat j else Set.univ := (rfl)

/-- Membership criterion for `scPrefixCorrect`. -/
@[simp, grind =]
theorem mem_scPrefixCorrect_iff {Ω : Type*} {N : ℕ} (u uHat : Ω → Fin N → ZMod 2) (k : ℕ)
    (ω : Ω) :
    ω ∈ scPrefixCorrect u uHat k ↔ ∀ j : Fin N, (j : ℕ) < k → uHat ω j = u ω j := by
  simp [scPrefixCorrect_def, scBitCorrect_def]

/-- First-bit-error event $E_i = \{\hat{u}_i \ne u_i,\; \hat{u}_0^{i-1} = u_0^{i-1}\}$. -/
def scFirstError {Ω : Type*} {N : ℕ} (u uHat : Ω → Fin N → ZMod 2) (i : Fin N) : Set Ω :=
  scPrefixCorrect u uHat i.1 ∩ (scBitCorrect u uHat i)ᶜ

/-- Definitional formula for `scFirstError`. -/
theorem scFirstError_def {Ω : Type*} {N : ℕ} (u uHat : Ω → Fin N → ZMod 2) (i : Fin N) :
    scFirstError u uHat i = scPrefixCorrect u uHat i.1 ∩ (scBitCorrect u uHat i)ᶜ := (rfl)

/-- Block error event $E = \{\hat{u} \ne u\}$. -/
def scBlockError {Ω : Type*} {N : ℕ} (u uHat : Ω → Fin N → ZMod 2) : Set Ω :=
  {ω | uHat ω ≠ u ω}

/-- Correct block-decoding event $E^c = \{\hat{u} = u\}$. -/
def scBlockCorrect {Ω : Type*} {N : ℕ} (u uHat : Ω → Fin N → ZMod 2) : Set Ω :=
  {ω | uHat ω = u ω}

/-- `scBlockCorrect` is the complement of `scBlockError`. -/
theorem scBlockCorrect_eq_compl_scBlockError {Ω : Type*} {N : ℕ} (u uHat : Ω → Fin N → ZMod 2) :
    scBlockCorrect u uHat = (scBlockError u uHat)ᶜ := by ext ω; simp [scBlockCorrect, scBlockError]

/-- `scBlockCorrect` equals `scPrefixCorrect u uHat N`. -/
theorem scBlockCorrect_eq_scPrefixCorrect {Ω : Type*} {N : ℕ} (u uHat : Ω → Fin N → ZMod 2) :
    scBlockCorrect u uHat = scPrefixCorrect u uHat N := by
  ext ω; simp [scBlockCorrect, funext_iff, Fin.is_lt]

/-- `scBlockError` decomposes as the union of `scFirstError u uHat i` over `i : Fin N`. -/
theorem scBlockError_eq_iUnion_scFirstError {Ω : Type*} {N : ℕ} (u uHat : Ω → Fin N → ZMod 2) :
    scBlockError u uHat = ⋃ i : Fin N, scFirstError u uHat i := by
  ext ω
  simp only [scBlockError, Set.mem_ofPred_eq, Set.mem_iUnion, scFirstError_def, Set.mem_inter_iff,
    Set.mem_compl_iff, mem_scPrefixCorrect_iff, scBitCorrect_def]
  constructor
  · intro hne
    let S : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ uHat ω j ≠ u ω j
    have hSne : S.Nonempty := by
      by_contra hsempty
      rw [Finset.not_nonempty_iff_eq_empty] at hsempty
      apply hne; ext j; by_contra hj
      have : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      rw [hsempty] at this; exact Finset.notMem_empty j this
    let i₀ := S.min' hSne
    refine ⟨i₀, fun j hj ↦ ?_, (Finset.mem_filter.mp (S.min'_mem hSne)).2⟩
    by_contra hjne
    exact not_le.mpr hj (S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjne⟩))
  · rintro ⟨i, _, hi⟩ heq; exact hi (congrFun heq i)

/-- The first-error events `scFirstError u uHat i` are pairwise disjoint. -/
theorem pairwise_disjoint_scFirstError {Ω : Type*} {N : ℕ} (u uHat : Ω → Fin N → ZMod 2) :
    Pairwise fun i k ↦ Disjoint (scFirstError u uHat i) (scFirstError u uHat k) := by
  intro i k hik; rw [Set.disjoint_left]; intro ω hi hk; rw [scFirstError_def] at hi hk
  rcases lt_or_gt_of_ne hik with hlt | hgt
  · exact hi.2 ((mem_scPrefixCorrect_iff u uHat k.1 ω).mp hk.1 i hlt)
  · exact hk.2 ((mem_scPrefixCorrect_iff u uHat i.1 ω).mp hi.1 k hgt)

/-- Conditional sub-channel error probability
$P(\hat{u}_i \ne u_i \mid \hat{u}_0^{i-1} = u_0^{i-1})$. -/
def condBitErrorProb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N : ℕ} (u uHat : Ω → Fin N → ZMod 2) (i : Fin N) : ℝ :=
  if μ.real (scPrefixCorrect u uHat i.1) = 0 then 0
  else μ.real (scFirstError u uHat i) / μ.real (scPrefixCorrect u uHat i.1)

/-- Definitional formula for `condBitErrorProb`. -/
theorem condBitErrorProb_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N : ℕ} (u uHat : Ω → Fin N → ZMod 2) (i : Fin N) :
    condBitErrorProb μ u uHat i =
      if μ.real (scPrefixCorrect u uHat i.1) = 0 then 0
      else μ.real (scFirstError u uHat i) / μ.real (scPrefixCorrect u uHat i.1) := (rfl)

/-- Conditional bit error probability lies in `[0, 1]`. -/
theorem condBitErrorProb_nonneg_le_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {N : ℕ} (u uHat : Ω → Fin N → ZMod 2) (i : Fin N) :
    0 ≤ condBitErrorProb μ u uHat i ∧ condBitErrorProb μ u uHat i ≤ 1 := by
  rw [condBitErrorProb_def]
  split_ifs with h0
  · exact ⟨le_rfl, zero_le_one⟩
  · have hpos : 0 < μ.real (scPrefixCorrect u uHat i.1) :=
      lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
    have hle : μ.real (scFirstError u uHat i) ≤ μ.real (scPrefixCorrect u uHat i.1) :=
      measureReal_mono Set.inter_subset_left
    exact ⟨div_nonneg measureReal_nonneg hpos.le, (div_le_one hpos).mpr hle⟩

/-- If `μ (scFirstError u uHat i) = 0`, then `condBitErrorProb μ u uHat i = 0`. -/
theorem condBitErrorProb_eq_zero_of_measure_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {N : ℕ} {u uHat : Ω → Fin N → ZMod 2} {i : Fin N}
    (h0 : μ (scFirstError u uHat i) = 0) : condBitErrorProb μ u uHat i = 0 := by
  rw [condBitErrorProb_def]; split_ifs with hp <;> simp [Measure.real, h0]

/-- Abstract SC decoding BLER formula $1 - \prod_{i \in \mathcal{I}} (1 - p_i)$. -/
def scBLERFormula {N : ℕ} (infoIdx : Finset (Fin N)) (p : Fin N → ℝ) : ℝ :=
  1 - ∏ i ∈ infoIdx, (1 - p i)

/-- Definitional formula for `scBLERFormula`. -/
theorem scBLERFormula_def {N : ℕ} (infoIdx : Finset (Fin N)) (p : Fin N → ℝ) :
    scBLERFormula infoIdx p = 1 - ∏ i ∈ infoIdx, (1 - p i) := (rfl)

private lemma measurableSet_scPrefixCorrect {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {u uHat : Ω → Fin N → ZMod 2} (hm : ∀ i : Fin N, MeasurableSet (scBitCorrect u uHat i))
    (k : ℕ) : MeasurableSet (scPrefixCorrect u uHat k) := by
  refine MeasurableSet.iInter fun j ↦ ?_; split_ifs; exacts [hm j, MeasurableSet.univ]

private lemma scPrefixCorrect_succ {Ω : Type*} {N : ℕ} (u uHat : Ω → Fin N → ZMod 2)
    {k : ℕ} (hk : k < N) :
    scPrefixCorrect u uHat (k + 1) = scPrefixCorrect u uHat k ∩ scBitCorrect u uHat ⟨k, hk⟩ := by
  ext ω; simp only [mem_scPrefixCorrect_iff, Set.mem_inter_iff, scBitCorrect_def, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ⟨fun j hj ↦ h j (by omega), h ⟨k, hk⟩ (by simp)⟩, fun ⟨h1, h2⟩ j hj ↦ ?_⟩
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj_lt | hj_eq
  · exact h1 j hj_lt
  · exact (Fin.ext hj_eq : j = ⟨k, hk⟩) ▸ h2

/-- Disjoint first-error decomposition:
$P(E) = \sum_{i \in \mathcal{I}} P(E_i^{\mathrm{first}})$. -/
theorem measureReal_scBlockError_eq_sum_firstError {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {N : ℕ} (infoIdx : Finset (Fin N))
    (u uHat : Ω → Fin N → ZMod 2)
    (hm : ∀ i : Fin N, MeasurableSet (scBitCorrect u uHat i))
    (hfrozen : ∀ i ∉ infoIdx, μ (scFirstError u uHat i) = 0) :
    μ.real (scBlockError u uHat) = ∑ i ∈ infoIdx, μ.real (scFirstError u uHat i) := by
  have hm_first : ∀ i : Fin N, MeasurableSet (scFirstError u uHat i) := fun i ↦
    (measurableSet_scPrefixCorrect hm i.1).inter (hm i).compl
  rw [scBlockError_eq_iUnion_scFirstError,
    measureReal_iUnion_fintype (pairwise_disjoint_scFirstError u uHat) hm_first]
  rw [← Finset.sum_subset (Finset.subset_univ infoIdx) fun i _ hi ↦ by
    simp [Measure.real, hfrozen i hi]]

/-- Chain-rule factorization for prefix correct-decoding probability `scPrefixCorrect u uHat k`. -/
theorem measureReal_scPrefixCorrect_eq_prod {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {N : ℕ} (u uHat : Ω → Fin N → ZMod 2)
    (hm : ∀ i : Fin N, MeasurableSet (scBitCorrect u uHat i)) :
    ∀ k ≤ N, μ.real (scPrefixCorrect u uHat k) =
      ∏ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k),
        (1 - condBitErrorProb μ u uHat i)
  | 0, _ => by
    have heq : scPrefixCorrect u uHat 0 = Set.univ := by ext ω; simp
    have hfilt : (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < 0) = ∅ := by ext i; simp
    rw [heq, hfilt, probReal_univ, Finset.prod_empty]
  | k + 1, hk => by
    have hk_lt : k < N := hk
    have ih := measureReal_scPrefixCorrect_eq_prod μ u uHat hm k (Nat.le_of_lt hk)
    let i₀ : Fin N := ⟨k, hk_lt⟩
    have hfilt : (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < k + 1) =
        insert i₀ (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < k) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, i₀]; omega
    rw [hfilt, Finset.prod_insert (by simp [i₀]), ← ih, mul_comm, scPrefixCorrect_succ u uHat hk_lt]
    have hdisj : Disjoint (scPrefixCorrect u uHat k ∩ scBitCorrect u uHat i₀)
        (scFirstError u uHat i₀) := by
      rw [Set.disjoint_left, scFirstError_def]; intro ω h1 h2; exact h2.2 h1.2
    have hunion : (scPrefixCorrect u uHat k ∩ scBitCorrect u uHat i₀) ∪
        scFirstError u uHat i₀ = scPrefixCorrect u uHat k := by
      ext ω; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, scFirstError_def, i₀]
      tauto
    have hadd : μ.real (scPrefixCorrect u uHat k) =
        μ.real (scPrefixCorrect u uHat k ∩ scBitCorrect u uHat i₀) +
          μ.real (scFirstError u uHat i₀) := by
      conv_lhs => rw [← hunion]
      exact measureReal_union hdisj ((measurableSet_scPrefixCorrect hm k).inter (hm i₀).compl)
    change μ.real (scPrefixCorrect u uHat i₀.1 ∩ scBitCorrect u uHat i₀) =
      μ.real (scPrefixCorrect u uHat i₀.1) * (1 - condBitErrorProb μ u uHat i₀)
    rw [condBitErrorProb_def]
    split_ifs with hp
    · have hle : μ.real (scPrefixCorrect u uHat i₀.1 ∩ scBitCorrect u uHat i₀) ≤
          μ.real (scPrefixCorrect u uHat i₀.1) := measureReal_mono Set.inter_subset_left
      rw [le_antisymm (hle.trans_eq hp) measureReal_nonneg, hp, zero_mul]
    · rw [mul_sub, mul_one, mul_div_cancel₀ _ hp]
      change _ = μ.real (scPrefixCorrect u uHat k) - μ.real (scFirstError u uHat i₀)
      linarith

/-- Equation (5) (`\eqref{eq:SC_BLER}`): SC decoding BLER equals
`1 - ∏ i ∈ infoIdx, (1 - condBitErrorProb μ u uHat i)`. -/
theorem measureReal_scBlockError_eq_scBLERFormula {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {N : ℕ} (infoIdx : Finset (Fin N))
    (u uHat : Ω → Fin N → ZMod 2)
    (hm : ∀ i : Fin N, MeasurableSet (scBitCorrect u uHat i))
    (hfrozen : ∀ i ∉ infoIdx, μ (scFirstError u uHat i) = 0) :
    μ.real (scBlockError u uHat) = scBLERFormula infoIdx (condBitErrorProb μ u uHat) := by
  have hm_block : MeasurableSet (scBlockError u uHat) := by
    rw [scBlockError_eq_iUnion_scFirstError]
    exact MeasurableSet.iUnion fun i ↦ (measurableSet_scPrefixCorrect hm i.1).inter (hm i).compl
  have hcompl : μ.real (scBlockError u uHat) = 1 - μ.real (scBlockCorrect u uHat) := by
    have hadd := probReal_add_probReal_compl (μ := μ) hm_block
    rw [← scBlockCorrect_eq_compl_scBlockError] at hadd; linarith
  have hprod := measureReal_scPrefixCorrect_eq_prod μ u uHat hm N le_rfl
  have huniv : (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < N) = Finset.univ := by ext i; simp
  rw [huniv, ← scBlockCorrect_eq_scPrefixCorrect] at hprod
  have hprod_sub : ∏ i : Fin N, (1 - condBitErrorProb μ u uHat i) =
      ∏ i ∈ infoIdx, (1 - condBitErrorProb μ u uHat i) := by
    refine (Finset.prod_subset (Finset.subset_univ infoIdx) fun i _ hi ↦ ?_).symm
    rw [condBitErrorProb_eq_zero_of_measure_eq_zero μ (hfrozen i hi), sub_zero]
  rw [hcompl, hprod, hprod_sub, scBLERFormula_def]

/-- Boundary value `scBLERFormula ∅ p = 0`. -/
theorem scBLERFormula_empty {N : ℕ} (p : Fin N → ℝ) : scBLERFormula ∅ p = 0 := by
  simp [scBLERFormula_def]

/-- `scBLERFormula infoIdx p` lies in `[0, 1]` whenever `p i ∈ [0, 1]` on `infoIdx`. -/
theorem scBLERFormula_nonneg_le_one {N : ℕ} {infoIdx : Finset (Fin N)} {p : Fin N → ℝ}
    (hp : ∀ i ∈ infoIdx, 0 ≤ p i ∧ p i ≤ 1) :
    0 ≤ scBLERFormula infoIdx p ∧ scBLERFormula infoIdx p ≤ 1 := by
  have hprod0 : 0 ≤ ∏ i ∈ infoIdx, (1 - p i) :=
    Finset.prod_nonneg fun i hi ↦ by linarith [(hp i hi).2]
  have hprod1 : ∏ i ∈ infoIdx, (1 - p i) ≤ 1 :=
    Finset.prod_le_one₀ (fun i hi ↦ by linarith [(hp i hi).2])
      (fun i hi ↦ by linarith [(hp i hi).1])
  rw [scBLERFormula_def]; exact ⟨by linarith, by linarith⟩

/-- Monotonicity of `scBLERFormula` in the information index set `infoIdx`. -/
theorem scBLERFormula_mono_set {N : ℕ} {infoIdx₁ infoIdx₂ : Finset (Fin N)}
    (hsub : infoIdx₁ ⊆ infoIdx₂) {p : Fin N → ℝ}
    (hp : ∀ i ∈ infoIdx₂, 0 ≤ p i ∧ p i ≤ 1) :
    scBLERFormula infoIdx₁ p ≤ scBLERFormula infoIdx₂ p := by
  classical
  have hprod_ge : ∏ i ∈ infoIdx₂, (1 - p i) ≤ ∏ i ∈ infoIdx₁, (1 - p i) := by
    rw [← Finset.prod_sdiff hsub]
    have h1 : 0 ≤ ∏ i ∈ infoIdx₁, (1 - p i) :=
      Finset.prod_nonneg fun i hi ↦ by linarith [(hp i (hsub hi)).2]
    have h2 : ∏ i ∈ infoIdx₂ \ infoIdx₁, (1 - p i) ≤ 1 :=
      Finset.prod_le_one₀ (fun i hi ↦ by linarith [(hp i (Finset.sdiff_subset hi)).2])
        (fun i hi ↦ by linarith [(hp i (Finset.sdiff_subset hi)).1])
    exact (mul_le_mul_of_nonneg_right h2 h1).trans_eq (one_mul _)
  rw [scBLERFormula_def, scBLERFormula_def]; linarith

/-- Monotonicity of `scBLERFormula` in the sub-channel error probabilities `p`. -/
theorem scBLERFormula_mono_prob {N : ℕ} (infoIdx : Finset (Fin N)) {p q : Fin N → ℝ}
    (hq1 : ∀ i ∈ infoIdx, q i ≤ 1) (hpq : ∀ i ∈ infoIdx, p i ≤ q i) :
    scBLERFormula infoIdx p ≤ scBLERFormula infoIdx q := by
  have hprod : ∏ i ∈ infoIdx, (1 - q i) ≤ ∏ i ∈ infoIdx, (1 - p i) :=
    Finset.prod_le_prod₀ (fun i hi ↦ by linarith [hq1 i hi]) (fun i hi ↦ by linarith [hpq i hi])
  rw [scBLERFormula_def, scBLERFormula_def]; linarith

/-- Union-bound upper estimate `scBLERFormula infoIdx p ≤ ∑ i ∈ infoIdx, p i`. -/
theorem scBLERFormula_le_sum {N : ℕ} (infoIdx : Finset (Fin N)) {p : Fin N → ℝ}
    (hp : ∀ i ∈ infoIdx, 0 ≤ p i ∧ p i ≤ 1) :
    scBLERFormula infoIdx p ≤ ∑ i ∈ infoIdx, p i := by
  classical
  rw [scBLERFormula_def]
  suffices h : 1 - ∑ i ∈ infoIdx, p i ≤ ∏ i ∈ infoIdx, (1 - p i) by linarith
  induction infoIdx using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have hps : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1 := fun i hi ↦ hp i (Finset.mem_insert_of_mem hi)
    have hpa := hp a (Finset.mem_insert_self a s)
    have h1 := mul_le_mul_of_nonneg_left (ih hps) (by linarith [hpa.2] : 0 ≤ 1 - p a)
    have hsum : 0 ≤ ∑ i ∈ s, p i := Finset.sum_nonneg fun i hi ↦ (hps i hi).1
    have hpa_sum : 0 ≤ p a * ∑ i ∈ s, p i := mul_nonneg hpa.1 hsum
    rw [Finset.prod_insert has, Finset.sum_insert has]; nlinarith

/-- Concrete non-degenerate $m = 2$ ($N = 4$) SC probability witness with decreasing set
`I = {∅, {0}, {1}}`, information indices `{1, 2, 3}`, conditional error probabilities
`1/4, 1/3, 1/2`, and exact BLER `3 / 4`. -/
theorem scExampleTwo_bler :
    let I : Finset (Finset (Fin 2)) := {∅, {0}, {1}}
    IsDecreasingMonomialSet I ∧ monomialIndexSet I = {1, 2, 3} ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (u uHat : Ω → Fin 4 → ZMod 2),
      (∀ i : Fin 4, MeasurableSet (scBitCorrect u uHat i)) ∧
      (∀ i ∉ monomialIndexSet I, μ (scFirstError u uHat i) = 0) ∧
      condBitErrorProb μ u uHat 1 = 1 / 4 ∧ condBitErrorProb μ u uHat 2 = 1 / 3 ∧
      condBitErrorProb μ u uHat 3 = 1 / 2 ∧
      μ.real (scBlockError u uHat) = 3 / 4 ∧
      scBLERFormula (monomialIndexSet I) (condBitErrorProb μ u uHat) = 3 / 4 := by
  let I : Finset (Finset (Fin 2)) := {∅, {0}, {1}}
  have hdec : IsDecreasingMonomialSet I := fun f g hf hgf ↦
    (by decide : ∀ s : Finset (Fin 2), s.card ≤ 1 → s ∈ I) g
      ((monomialRelLE_card_le hgf).trans ((by decide : ∀ s ∈ I, s.card ≤ 1) f hf))
  have hidx : monomialIndexSet I = {1, 2, 3} := by decide
  let μ : @Measure (Fin 4) ⊤ := (1 / 4 : ENNReal) • Measure.count
  have hprob : @IsProbabilityMeasure (Fin 4) ⊤ μ := ⟨by
    have hms : @MeasurableSet (Fin 4) ⊤ ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) := trivial
    rw [← Finset.coe_univ]
    simp only [μ, smul_apply, smul_eq_mul, Measure.count_apply_finset' hms,
      Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, one_div]
    exact @ENNReal.inv_mul_cancel 4 (by norm_num) (by norm_num)⟩
  let u : Fin 4 → Fin 4 → ZMod 2 := fun _ _ ↦ 0
  let uHat : Fin 4 → Fin 4 → ZMod 2 := fun ω i ↦
    if (i = 1 ∧ ω = 0) ∨ (i = 2 ∧ ω = 1) ∨ (i = 3 ∧ ω = 2) then 1 else 0
  have hm : ∀ i : Fin 4, @MeasurableSet (Fin 4) ⊤ (scBitCorrect u uHat i) := fun _ ↦ trivial
  have hfrozen : ∀ i ∉ monomialIndexSet I, μ (scFirstError u uHat i) = 0 := fun i hi ↦ by
    rw [hidx] at hi
    have hi0 : i = 0 := by fin_cases i <;> simp_all
    subst hi0
    have hemp : scFirstError u uHat 0 = ∅ := by
      ext ω; simp [scFirstError_def, scBitCorrect_def, u, uHat]
    rw [hemp, measure_empty]
  have hmeas_eq (s : Finset (Fin 4)) : μ.real (s : Set (Fin 4)) = (s.card : ℝ) / 4 := by
    have hms : @MeasurableSet (Fin 4) ⊤ (s : Set (Fin 4)) := trivial
    simp only [μ, Measure.real, smul_apply, smul_eq_mul, Measure.count_apply_finset' hms]
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, one_div, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat]
    ring
  have hp0 : scPrefixCorrect u uHat 1 = (Finset.univ : Finset (Fin 4)) := by
    ext ω; simp [mem_scPrefixCorrect_iff, u, uHat]
  have hp1 : scPrefixCorrect u uHat 2 = (({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
    ext ω
    simp only [mem_scPrefixCorrect_iff, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton, Fin.forall_fin_succ, Fin.isValue, u, uHat]
    fin_cases ω <;> decide
  have hp2 : scPrefixCorrect u uHat 3 = (({2, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
    ext ω
    simp only [mem_scPrefixCorrect_iff, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton, Fin.forall_fin_succ, Fin.isValue, u, uHat]
    fin_cases ω <;> decide
  have he1 : scFirstError u uHat 1 = (({0} : Finset (Fin 4)) : Set (Fin 4)) := by
    ext ω
    simp only [scFirstError_def, Set.mem_inter_iff, Set.mem_compl_iff,
      mem_scPrefixCorrect_iff, scBitCorrect_def, Finset.mem_coe, Finset.mem_singleton,
      Fin.forall_fin_succ, Fin.isValue, u, uHat]
    fin_cases ω <;> decide
  have he2 : scFirstError u uHat 2 = (({1} : Finset (Fin 4)) : Set (Fin 4)) := by
    ext ω
    simp only [scFirstError_def, Set.mem_inter_iff, Set.mem_compl_iff,
      mem_scPrefixCorrect_iff, scBitCorrect_def, Finset.mem_coe, Finset.mem_singleton,
      Fin.forall_fin_succ, Fin.isValue, u, uHat]
    fin_cases ω <;> decide
  have he3 : scFirstError u uHat 3 = (({2} : Finset (Fin 4)) : Set (Fin 4)) := by
    ext ω
    simp only [scFirstError_def, Set.mem_inter_iff, Set.mem_compl_iff,
      mem_scPrefixCorrect_iff, scBitCorrect_def, Finset.mem_coe, Finset.mem_singleton,
      Fin.forall_fin_succ, Fin.isValue, u, uHat]
    fin_cases ω <;> decide
  have h1 : @condBitErrorProb (Fin 4) ⊤ μ 4 u uHat 1 = 1 / 4 := by
    rw [condBitErrorProb_def, show (1 : Fin 4).1 = 1 from rfl, hp0, he1, hmeas_eq, hmeas_eq]
    norm_num
  have h2 : @condBitErrorProb (Fin 4) ⊤ μ 4 u uHat 2 = 1 / 3 := by
    rw [condBitErrorProb_def, show (2 : Fin 4).1 = 2 from rfl, hp1, he2, hmeas_eq, hmeas_eq]
    norm_num
  have h3 : @condBitErrorProb (Fin 4) ⊤ μ 4 u uHat 3 = 1 / 2 := by
    rw [condBitErrorProb_def, show (3 : Fin 4).1 = 3 from rfl, hp2, he3, hmeas_eq, hmeas_eq]
    norm_num
  have hbler := @measureReal_scBlockError_eq_scBLERFormula (Fin 4) ⊤ μ hprob 4
    (monomialIndexSet I) u uHat hm hfrozen
  have hform : scBLERFormula (monomialIndexSet I) (@condBitErrorProb (Fin 4) ⊤ μ 4 u uHat) =
      3 / 4 := by
    rw [scBLERFormula_def, hidx, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_singleton, h1, h2, h3]
    norm_num
  exact ⟨hdec, hidx, Fin 4, ⊤, μ, hprob, u, uHat, hm, hfrozen, h1, h2, h3, hbler.trans hform,
    hform⟩

end SCBLERFormula

end

end Papers.arxiv_2506_15467
