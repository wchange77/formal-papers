module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shingyu Leung, "A Quaternion--BCH Framework for the Local Accuracy of SIDER Interpolation",
arXiv:2606.12833 (2026-06-11), https://arxiv.org/abs/2606.12833. Original paper copyright (c) 2026
Shingyu Leung, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Algebra.Lie.DynkinSpechtWever
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2606_12833.BchSlerp
public import Papers.arxiv_2606_12833.FormalBch

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.Normed.Algebra.Logarithm.Basic

/-!
# Formal Lie-Polynomial Structure of the SLERP BCH Expansion

Formalizes Lemma `\label{lem:q_formal_structure}` of Section 3 of
`leu26_BCH_NoFormat.tex` (`arXiv:2606.12833v1`) under standard Lean
axioms: for every $M \ge 1$, the SLERP BCH map
$\mathcal{S}_\lambda(X, Y) = \mathrm{BCH}(X, \lambda \, \mathrm{BCH}(-X, Y))$ expands as
$(1 - \lambda) X + \lambda Y + \sum_{r = 3}^{M} \mathcal{L}_r(X, Y; \lambda)
+ O((\|X\| + \|Y\|)^{M + 1})$
uniformly for bounded $\lambda$, where each $\mathcal{L}_r(X, Y; \lambda)$ is a homogeneous Lie
polynomial of degree $r$ in $(X, Y)$ with polynomial coefficients in $\lambda$ of degree $\le r$,
and $\mathcal{L}_2 = 0$.

- **Friedrichs' criterion & universal Lie series**: `freeCoprod`, `mem_lieSpan_of_primitive`,
  `bchHomogFree_mem_lieSpan`, `slerpFreeHomog_one`, `slerpFreeHomog_two`,
  `slerpFreeHomog_mem_liePolySpan`.
- **Quaternion evaluation & uniform remainder bound**: `evalPolyFree`, `evalSlerpLieHomog`,
  `exists_bchSlerp_formal_expansion_bound`.
-/

open Filter Topology
open scoped Asymptotics ContDiff Nat Quaternion TensorProduct

@[expose] public section

namespace Papers.arxiv_2606_12833

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-! ### 1. Friedrichs' Criterion in `FreeAlgebra ℚ (Fin 2)` -/

section Friedrichs

open LieAlgebra.DynkinSpechtWever

/-- The shuffle coproduct
`Δ : FreeAlgebra ℚ (Fin 2) →ₐ[ℚ] FreeAlgebra ℚ (Fin 2) ⊗[ℚ] FreeAlgebra ℚ (Fin 2)`
sending each generator `x_i` to `x_i ⊗ 1 + 1 ⊗ x_i`. -/
noncomputable def freeCoprod :
    FreeAlgebra ℚ (Fin 2) →ₐ[ℚ] FreeAlgebra ℚ (Fin 2) ⊗[ℚ] FreeAlgebra ℚ (Fin 2) :=
  FreeAlgebra.lift ℚ fun i : Fin 2 ↦
    FreeAlgebra.ι ℚ i ⊗ₜ[ℚ] (1 : FreeAlgebra ℚ (Fin 2)) +
      (1 : FreeAlgebra ℚ (Fin 2)) ⊗ₜ[ℚ] FreeAlgebra.ι ℚ i

@[simp]
theorem freeCoprod_ι (i : Fin 2) :
    freeCoprod (FreeAlgebra.ι ℚ i) =
      FreeAlgebra.ι ℚ i ⊗ₜ[ℚ] (1 : FreeAlgebra ℚ (Fin 2)) +
        (1 : FreeAlgebra ℚ (Fin 2)) ⊗ₜ[ℚ] FreeAlgebra.ι ℚ i :=
  FreeAlgebra.lift_ι_apply _ i

private noncomputable def freeAug : FreeAlgebra ℚ (Fin 2) →ₐ[ℚ] ℚ :=
  FreeAlgebra.lift ℚ fun _ : Fin 2 ↦ (0 : ℚ)

private noncomputable def freeWord2 (w : FreeMonoid (Fin 2)) : FreeAlgebra ℚ (Fin 2) :=
  (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℚ) (X := Fin 2)).symm (MonoidAlgebra.single w 1)

private lemma freeWord2_one : freeWord2 1 = 1 := map_one _
private lemma freeWord2_of (i : Fin 2) : freeWord2 (FreeMonoid.of i) = FreeAlgebra.ι ℚ i := by
  change MonoidAlgebra.lift ℚ _ _ _ (MonoidAlgebra.single (FreeMonoid.of i) 1) = _; simp
private lemma freeWord2_mul (u v : FreeMonoid (Fin 2)) :
    freeWord2 (u * v) = freeWord2 u * freeWord2 v := by
  simp only [freeWord2, ← map_mul, MonoidAlgebra.single_mul_single, one_mul]
private lemma freeWord2_ofList (l : List (Fin 2)) :
    freeWord2 (FreeMonoid.ofList l) = (l.map (FreeAlgebra.ι ℚ)).prod := by
  change MonoidAlgebra.lift ℚ _ _ _ (MonoidAlgebra.single (FreeMonoid.ofList l) 1) = _
  rw [MonoidAlgebra.lift_single, one_smul, FreeMonoid.lift_ofList]

private lemma freeAlg2_induction_word {P : FreeAlgebra ℚ (Fin 2) → Prop}
    (h1 : ∀ w : FreeMonoid (Fin 2), P (freeWord2 w)) (hadd : ∀ a b, P a → P b → P (a + b))
    (hsmul : ∀ (r : ℚ) (a), P a → P (r • a)) (a : FreeAlgebra ℚ (Fin 2)) : P a := by
  set e := FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℚ) (X := Fin 2)
  rw [← e.symm_apply_apply a]; induction e a using MonoidAlgebra.induction_on with
  | of w => exact h1 w
  | add _ _ hx hy => rw [map_add]; exact hadd _ _ hx hy
  | smul _ _ hx => rw [map_smul]; exact hsmul _ _ hx

private noncomputable def freeListBracket : List (Fin 2) → FreeAlgebra ℚ (Fin 2)
  | [] => 0
  | [x] => FreeAlgebra.ι ℚ x
  | x :: y :: l =>
      FreeAlgebra.ι ℚ x * freeListBracket (y :: l) - freeListBracket (y :: l) * FreeAlgebra.ι ℚ x

private noncomputable def rightDynkin : FreeAlgebra ℚ (Fin 2) →ₗ[ℚ] FreeAlgebra ℚ (Fin 2) :=
  (Finsupp.linearCombination ℚ fun w : FreeMonoid (Fin 2) ↦
    freeListBracket (FreeMonoid.toList w)).comp
    ((MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap.comp
      (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℚ) (X := Fin 2)).toLinearMap)

private lemma rightDynkin_freeWord2 (w : FreeMonoid (Fin 2)) :
    rightDynkin (freeWord2 w) = freeListBracket (FreeMonoid.toList w) := by
  simp [rightDynkin, freeWord2]

private lemma rightDynkin_one : rightDynkin 1 = 0 := by
  rw [← freeWord2_one, rightDynkin_freeWord2]; rfl

private lemma rightDynkin_ι_mul (i : Fin 2) (a : FreeAlgebra ℚ (Fin 2)) :
    rightDynkin (FreeAlgebra.ι ℚ i * a) =
      FreeAlgebra.ι ℚ i * rightDynkin a -
        rightDynkin a * FreeAlgebra.ι ℚ i + freeAug a • FreeAlgebra.ι ℚ i := by
  induction a using freeAlg2_induction_word with
  | hadd _ _ ha hb => simp only [mul_add, map_add, add_smul, ha, hb]; noncomm_ring
  | hsmul _ _ ha =>
    simp only [mul_smul_comm, map_smul, ha, smul_sub, smul_add, smul_mul_assoc,
      smul_eq_mul, mul_smul]
  | h1 w =>
    rcases h : FreeMonoid.toList w with _ | ⟨y, ys⟩
    · have hw : w = 1 := by rw [← FreeMonoid.ofList_toList w, h]; rfl
      subst hw; simp only [freeWord2_one, mul_one, rightDynkin_one, mul_zero, zero_mul, sub_self,
        zero_add, map_one, one_smul]
      rw [← freeWord2_of i, rightDynkin_freeWord2, FreeMonoid.toList_of]
      exact (freeWord2_of i).symm
    · have hw_eq : w = FreeMonoid.ofList (y :: ys) := by rw [← FreeMonoid.ofList_toList w, h]
      have haug : freeAug (freeWord2 w) = 0 := by
        rw [hw_eq, freeWord2_ofList, List.map_cons, List.prod_cons, map_mul, freeAug,
          FreeAlgebra.lift_ι_apply, zero_mul]
      have hiw : FreeMonoid.of i * w = FreeMonoid.ofList (i :: y :: ys) := by rw [hw_eq]; rfl
      rw [haug, zero_smul, add_zero, ← freeWord2_of i, ← freeWord2_mul, hiw, hw_eq,
        rightDynkin_freeWord2, rightDynkin_freeWord2, freeWord2_of]; rfl

private noncomputable def dynkinRightMul :
    FreeAlgebra ℚ (Fin 2) ⊗[ℚ] FreeAlgebra ℚ (Fin 2) →ₗ[ℚ] FreeAlgebra ℚ (Fin 2) :=
  TensorProduct.lift (LinearMap.mk₂ ℚ (fun a b ↦ rightDynkin a * b)
    (fun _ _ _ ↦ by rw [map_add, add_mul]) (fun _ _ _ ↦ by rw [map_smul, smul_mul_assoc])
    (fun _ _ _ ↦ mul_add _ _ _) (fun _ _ _ ↦ mul_smul_comm _ _ _))

private noncomputable def counitLeftMul :
    FreeAlgebra ℚ (Fin 2) ⊗[ℚ] FreeAlgebra ℚ (Fin 2) →ₗ[ℚ] FreeAlgebra ℚ (Fin 2) :=
  TensorProduct.lift (LinearMap.mk₂ ℚ (fun a b ↦ freeAug a • b)
    (fun _ _ _ ↦ by rw [map_add, add_smul]) (fun _ _ _ ↦ by rw [map_smul, smul_eq_mul, mul_smul])
    (fun _ _ _ ↦ smul_add _ _ _) (fun _ _ _ ↦ smul_comm _ _ _))

private lemma counitLeftMul_freeCoprod (u : FreeAlgebra ℚ (Fin 2)) :
    counitLeftMul (freeCoprod u) = u := by
  have hmul : ∀ t₁ t₂, counitLeftMul (t₁ * t₂) = counitLeftMul t₁ * counitLeftMul t₂ := by
    intro t₁ t₂; induction t₁ using TensorProduct.inductionOn with
    | tmul _ _ => induction t₂ using TensorProduct.inductionOn with
      | tmul _ _ =>
        dsimp only [counitLeftMul]; simp only [Algebra.TensorProduct.tmul_mul_tmul,
          TensorProduct.lift.tmul, LinearMap.mk₂_apply, map_mul, smul_mul_smul_comm]
      | add _ _ hx hy => simp only [mul_add, map_add, hx, hy]
    | add _ _ hx hy => simp only [add_mul, map_add, hx, hy]
  induction u using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul,
      show (1 : FreeAlgebra ℚ (Fin 2) ⊗[ℚ] FreeAlgebra ℚ (Fin 2)) = 1 ⊗ₜ[ℚ] 1 from rfl]
    dsimp only [counitLeftMul]; simp [Algebra.algebraMap_eq_smul_one]
  | grade1 _ =>
    rw [freeCoprod_ι, map_add]; dsimp only [counitLeftMul]
    rw [TensorProduct.lift.tmul, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
      LinearMap.mk₂_apply]; dsimp only [freeAug]
    rw [FreeAlgebra.lift_ι_apply, map_one, zero_smul, one_smul, zero_add]
  | mul _ _ ha hb => rw [map_mul, hmul, ha, hb]
  | add _ _ ha hb => rw [map_add, map_add, ha, hb]

private lemma dynkinRightMul_freeCoprod (u : FreeAlgebra ℚ (Fin 2)) :
    dynkinRightMul (freeCoprod u) = degreeDeriv ℚ (Fin 2) u := by
  have hgen : ∀ (i : Fin 2) (t : FreeAlgebra ℚ (Fin 2) ⊗[ℚ] FreeAlgebra ℚ (Fin 2)),
      dynkinRightMul ((FreeAlgebra.ι ℚ i ⊗ₜ[ℚ] 1 + 1 ⊗ₜ[ℚ] FreeAlgebra.ι ℚ i) * t) =
        FreeAlgebra.ι ℚ i * dynkinRightMul t + FreeAlgebra.ι ℚ i * counitLeftMul t := by
    intro i t; induction t using TensorProduct.inductionOn with
    | tmul _ _ =>
      dsimp only [dynkinRightMul, counitLeftMul]
      simp only [add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_add,
        TensorProduct.lift.tmul, LinearMap.mk₂_apply]
      rw [rightDynkin_ι_mul, add_mul, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]
      noncomm_ring
    | add _ _ ht₁ ht₂ => simp only [mul_add, map_add, ht₁, ht₂]; abel
  induction u using freeAlg2_induction_word with
  | hadd _ _ ha hb => simp only [map_add, ha, hb]
  | hsmul _ _ ha => simp only [map_smul, ha]
  | h1 w =>
    rw [← FreeMonoid.ofList_toList w]; generalize FreeMonoid.toList w = l
    induction l with
    | nil =>
      rw [show FreeMonoid.ofList ([] : List (Fin 2)) = 1 from rfl, freeWord2_one, map_one,
        degreeDeriv_one,
        show (1 : FreeAlgebra ℚ (Fin 2) ⊗[ℚ] FreeAlgebra ℚ (Fin 2)) = 1 ⊗ₜ[ℚ] 1 from rfl]
      dsimp only [dynkinRightMul]; simp [rightDynkin_one]
    | cons i l ih =>
      have hw : freeWord2 (FreeMonoid.ofList (i :: l)) =
          FreeAlgebra.ι ℚ i * freeWord2 (FreeMonoid.ofList l) := by
        rw [← freeWord2_of i, ← freeWord2_mul]; rfl
      rw [hw, map_mul, freeCoprod_ι, hgen, ih, counitLeftMul_freeCoprod,
        degreeDeriv_mul, degreeDeriv_ι, add_comm]

private lemma rightDynkin_mem_lieSpan (u : FreeAlgebra ℚ (Fin 2)) :
    rightDynkin u ∈
      LieSubalgebra.lieSpan ℚ (FreeAlgebra ℚ (Fin 2)) (Set.range (FreeAlgebra.ι ℚ)) := by
  induction u using freeAlg2_induction_word with
  | hadd _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | hsmul _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha
  | h1 w =>
    rw [rightDynkin_freeWord2]; generalize FreeMonoid.toList w = l
    induction l with
    | nil => exact Submodule.zero_mem _
    | cons x xs ih =>
      rcases xs with _ | ⟨y, ys⟩
      · exact LieSubalgebra.subset_lieSpan (Set.mem_range_self x)
      · exact LieSubalgebra.lie_mem _ (LieSubalgebra.subset_lieSpan (Set.mem_range_self x)) ih

/-- **Friedrichs' criterion in `FreeAlgebra ℚ (Fin 2)`**: every homogeneous element `u` of degree
`r ≥ 1` that is primitive under `freeCoprod` lies in the free Lie subalgebra generated by the
variables `FreeAlgebra.ι ℚ i`. -/
theorem mem_lieSpan_of_primitive {u : FreeAlgebra ℚ (Fin 2)} {r : ℕ} (hr : 1 ≤ r)
    (hdeg : degreeDeriv ℚ (Fin 2) u = (r : ℚ) • u)
    (hprim : freeCoprod u = u ⊗ₜ[ℚ] 1 + 1 ⊗ₜ[ℚ] u) :
    u ∈ LieSubalgebra.lieSpan ℚ (FreeAlgebra ℚ (Fin 2)) (Set.range (FreeAlgebra.ι ℚ)) := by
  have hθ : (r : ℚ) • u = rightDynkin u := by
    rw [← hdeg, ← dynkinRightMul_freeCoprod, hprim, map_add]
    dsimp only [dynkinRightMul]; simp [rightDynkin_one]
  rw [show u = (r : ℚ)⁻¹ • rightDynkin u by
    rw [← hθ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_smul]]
  exact Submodule.smul_mem _ _ (rightDynkin_mem_lieSpan u)

end Friedrichs

/-! ### 2. Universal BCH and SLERP-BCH Lie Polynomials -/

section UniversalLieSeries

open LieAlgebra.DynkinSpechtWever

/-- First free Lie generator $X_0$ in `FreeAlgebra ℚ (Fin 2)`. -/
def freeGen0 : FreeAlgebra ℚ (Fin 2) := FreeAlgebra.ι ℚ (0 : Fin 2)

/-- Second free Lie generator $X_1$ in `FreeAlgebra ℚ (Fin 2)`. -/
def freeGen1 : FreeAlgebra ℚ (Fin 2) := FreeAlgebra.ι ℚ (1 : Fin 2)

/-- Universal formal BCH series $\mathrm{BCH}(t X_0, t X_1)$ over `FreeAlgebra ℚ (Fin 2)`. -/
noncomputable def bchFreeSeries : PowerSeries (FreeAlgebra ℚ (Fin 2)) :=
  formalBch (PowerSeries.X * PowerSeries.C freeGen0) (PowerSeries.X * PowerSeries.C freeGen1)

/-- Degree-`r` homogeneous component of `bchFreeSeries`. -/
noncomputable def bchHomogFree (r : ℕ) : FreeAlgebra ℚ (Fin 2) := PowerSeries.coeff r bchFreeSeries

private noncomputable def eulerDiffOp (F : PowerSeries (FreeAlgebra ℚ (Fin 2))) :
    PowerSeries (FreeAlgebra ℚ (Fin 2)) :=
  PowerSeries.mk fun r ↦
    degreeDeriv ℚ (Fin 2) (PowerSeries.coeff r F) - (r : ℚ) • PowerSeries.coeff r F

private lemma eulerDiffOp_mul (F G : PowerSeries (FreeAlgebra ℚ (Fin 2))) :
    eulerDiffOp (F * G) = eulerDiffOp F * G + F * eulerDiffOp G := by
  apply PowerSeries.ext; intro r
  simp only [eulerDiffOp, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_mul,
    map_sum (degreeDeriv ℚ (Fin 2)), Finset.smul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_eq : (r : ℚ) = (p.1 : ℚ) + (p.2 : ℚ) := by
    exact_mod_cast (Finset.mem_antidiagonal.mp hp).symm
  rw [degreeDeriv_mul, hp_eq, add_smul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]; abel

private lemma eulerDiffOp_seriesSum (c : ℕ → ℚ) {F : PowerSeries (FreeAlgebra ℚ (Fin 2))}
    (hF : eulerDiffOp F = 0) :
    eulerDiffOp (PowerSeries.mk fun r ↦
      ∑ k ∈ Finset.range (r + 1), c k • PowerSeries.coeff r (F ^ k)) = 0 := by
  have hpow : ∀ k : ℕ, eulerDiffOp (F ^ k) = 0 := fun k ↦ by
    induction k with
    | zero =>
      rw [pow_zero]; exact PowerSeries.ext fun r ↦ by
        rcases r with _ | r <;> simp [eulerDiffOp, PowerSeries.coeff_one, degreeDeriv_one]
    | succ k ih => rw [pow_succ, eulerDiffOp_mul, ih, hF, zero_mul, mul_zero, add_zero]
  exact PowerSeries.ext fun r ↦ by
    simp only [eulerDiffOp, PowerSeries.coeff_mk, map_sum (degreeDeriv ℚ (Fin 2)), Finset.smul_sum,
      ← Finset.sum_sub_distrib, map_zero]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk := congrArg (PowerSeries.coeff r) (hpow k)
    simp only [eulerDiffOp, PowerSeries.coeff_mk, map_zero] at hk
    rw [map_smul, smul_comm, ← smul_sub, hk, smul_zero]

/-- Every coefficient `bchHomogFree r` of the universal BCH series is homogeneous of degree `r`. -/
theorem degreeDeriv_bchHomogFree (r : ℕ) :
    degreeDeriv ℚ (Fin 2) (bchHomogFree r) = (r : ℚ) • bchHomogFree r := by
  have hgen : ∀ i : Fin 2, eulerDiffOp (PowerSeries.X * PowerSeries.C (FreeAlgebra.ι ℚ i)) = 0 :=
    fun i ↦ PowerSeries.ext fun k ↦ by
      rcases k with _ | _ | k <;> simp [eulerDiffOp, PowerSeries.coeff_X, degreeDeriv_ι]
  have hbch : eulerDiffOp bchFreeSeries = 0 := by
    rw [bchFreeSeries, freeGen0, freeGen1, formalBch_def, formalLogOneAdd_def]
    refine eulerDiffOp_seriesSum _ ?_
    have hsub : ∀ U V, eulerDiffOp (U - V) = eulerDiffOp U - eulerDiffOp V := fun U V ↦
      PowerSeries.ext fun k ↦ by
        simp only [eulerDiffOp, PowerSeries.coeff_mk, map_sub, smul_sub]; abel
    have h1 : eulerDiffOp 1 = 0 := PowerSeries.ext fun k ↦ by
      rcases k with _ | k <;> simp [eulerDiffOp, PowerSeries.coeff_one, degreeDeriv_one]
    rw [hsub, h1, sub_zero, eulerDiffOp_mul, formalExp_def, formalExp_def,
      eulerDiffOp_seriesSum _ (hgen 0), eulerDiffOp_seriesSum _ (hgen 1), zero_mul, mul_zero,
      add_zero]
  have hr := congrArg (PowerSeries.coeff r) hbch
  simp only [eulerDiffOp, PowerSeries.coeff_mk, map_zero] at hr; exact sub_eq_zero.mp hr

private lemma commute_map_includeLeft_includeRight (P Q : PowerSeries (FreeAlgebra ℚ (Fin 2))) :
    Commute (PowerSeries.map (Algebra.TensorProduct.includeLeft :
      FreeAlgebra ℚ (Fin 2) →ₐ[ℚ] FreeAlgebra ℚ (Fin 2) ⊗[ℚ] FreeAlgebra ℚ (Fin 2)).toRingHom P)
      (PowerSeries.map (Algebra.TensorProduct.includeRight :
        FreeAlgebra ℚ (Fin 2) →ₐ[ℚ] FreeAlgebra ℚ (Fin 2) ⊗[ℚ] FreeAlgebra ℚ (Fin 2)).toRingHom
        Q) := by
  rw [commute_iff_eq]; apply PowerSeries.ext; intro r
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    (Finset.sum_equiv (Equiv.prodComm ℕ ℕ) (s := Finset.antidiagonal r)
      (t := Finset.antidiagonal r) (fun _ ↦ by simp [add_comm]) (fun _ _ ↦ rfl)).symm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply]

/-- Each homogeneous component `bchHomogFree r` is primitive under `freeCoprod`. -/
theorem freeCoprod_bchHomogFree (r : ℕ) :
    freeCoprod (bchHomogFree r) =
      bchHomogFree r ⊗ₜ[ℚ] (1 : FreeAlgebra ℚ (Fin 2)) +
        (1 : FreeAlgebra ℚ (Fin 2)) ⊗ₜ[ℚ] bchHomogFree r := by
  let inclL := (Algebra.TensorProduct.includeLeft :
    FreeAlgebra ℚ (Fin 2) →ₐ[ℚ] FreeAlgebra ℚ (Fin 2) ⊗[ℚ] FreeAlgebra ℚ (Fin 2)).toRingHom
  let inclR := (Algebra.TensorProduct.includeRight :
    FreeAlgebra ℚ (Fin 2) →ₐ[ℚ] FreeAlgebra ℚ (Fin 2) ⊗[ℚ] FreeAlgebra ℚ (Fin 2)).toRingHom
  let F₀ : PowerSeries (FreeAlgebra ℚ (Fin 2)) := PowerSeries.X * PowerSeries.C freeGen0
  let G₀ : PowerSeries (FreeAlgebra ℚ (Fin 2)) := PowerSeries.X * PowerSeries.C freeGen1
  let FL := PowerSeries.map inclL F₀; let FR := PowerSeries.map inclR F₀
  let GL' := PowerSeries.map inclL G₀; let GR' := PowerSeries.map inclR G₀
  have hc0 : ∀ (f : FreeAlgebra ℚ (Fin 2) →+* FreeAlgebra ℚ (Fin 2) ⊗[ℚ] FreeAlgebra ℚ (Fin 2))
      (x : FreeAlgebra ℚ (Fin 2)),
      PowerSeries.constantCoeff (PowerSeries.map f (PowerSeries.X * PowerSeries.C x)) = 0 :=
    fun f x ↦ by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_X_mul, map_zero]
  have hmap_F : PowerSeries.map freeCoprod.toRingHom F₀ = FL + FR := PowerSeries.ext fun n ↦ by
    rcases n with _ | _ | n <;> simp [F₀, FL, FR, inclL, inclR, freeGen0, PowerSeries.coeff_X,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply]
  have hmap_G : PowerSeries.map freeCoprod.toRingHom G₀ = GL' + GR' := PowerSeries.ext fun n ↦ by
    rcases n with _ | _ | n <;> simp [G₀, GL', GR', inclL, inclR, freeGen1, PowerSeries.coeff_X,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply]
  have hcomm_FR_GL : Commute (formalExp FR) (formalExp GL') := by
    dsimp only [FR, GL', inclL, inclR]; rw [← map_formalExp, ← map_formalExp]
    exact (commute_map_includeLeft_includeRight (formalExp G₀) (formalExp F₀)).symm
  have hB_c : ∀ f : FreeAlgebra ℚ (Fin 2) →+* FreeAlgebra ℚ (Fin 2) ⊗[ℚ] FreeAlgebra ℚ (Fin 2),
      PowerSeries.constantCoeff (PowerSeries.map f bchFreeSeries) = 0 := fun f ↦ by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, bchFreeSeries, constantCoeff_formalBch,
      map_zero]
  have hexp_B : ∀ f : FreeAlgebra ℚ (Fin 2) →+* FreeAlgebra ℚ (Fin 2) ⊗[ℚ] FreeAlgebra ℚ (Fin 2),
      formalExp (PowerSeries.map f bchFreeSeries) =
        formalExp (PowerSeries.map f F₀) * formalExp (PowerSeries.map f G₀) := fun f ↦ by
    rw [bchFreeSeries, map_formalBch f F₀ G₀, formalBch_def,
      formalExp_formalLogOneAdd (by simp [map_sub, map_mul]), add_sub_cancel]
  have hseries : PowerSeries.map freeCoprod.toRingHom bchFreeSeries =
      PowerSeries.map inclL bchFreeSeries + PowerSeries.map inclR bchFreeSeries := by
    rw [bchFreeSeries, map_formalBch, hmap_F, hmap_G, formalBch_def,
      formalExp_add_of_commute (commute_map_includeLeft_includeRight _ _) (hc0 _ _) (hc0 _ _),
      formalExp_add_of_commute (commute_map_includeLeft_includeRight _ _) (hc0 _ _) (hc0 _ _),
      mul_assoc (formalExp FL), ← mul_assoc (formalExp FR), hcomm_FR_GL.eq,
      mul_assoc (formalExp GL'), ← mul_assoc (formalExp FL), ← hexp_B inclL, ← hexp_B inclR,
      ← formalExp_add_of_commute (commute_map_includeLeft_includeRight _ _) (hB_c _) (hB_c _)]
    exact formalLogOneAdd_formalExp (by rw [map_add, hB_c _, hB_c _, add_zero])
  exact congrArg (PowerSeries.coeff r) hseries

/-- **Universal BCH Lie-polynomial theorem**: for every `r ≥ 1`, `bchHomogFree r` lies in the
free Lie subalgebra generated by `freeGen0` and `freeGen1`. -/
theorem bchHomogFree_mem_lieSpan {r : ℕ} (hr : 1 ≤ r) :
    bchHomogFree r ∈
      LieSubalgebra.lieSpan ℚ (FreeAlgebra ℚ (Fin 2)) (Set.range (FreeAlgebra.ι ℚ)) :=
  mem_lieSpan_of_primitive hr (degreeDeriv_bchHomogFree r) (freeCoprod_bchHomogFree r)

/-- Universal formal SLERP-BCH series $\mathrm{BCH}(t X_0, \lambda\,\mathrm{BCH}(-t X_0, t X_1))$
over `Polynomial ℚ ⊗[ℚ] FreeAlgebra ℚ (Fin 2)`. -/
noncomputable def slerpFreeSeries : PowerSeries (Polynomial ℚ ⊗[ℚ] FreeAlgebra ℚ (Fin 2)) :=
  formalBch (PowerSeries.X * PowerSeries.C ((1 : Polynomial ℚ) ⊗ₜ[ℚ] freeGen0))
    (PowerSeries.C (Polynomial.X ⊗ₜ[ℚ] (1 : FreeAlgebra ℚ (Fin 2))) *
      formalBch (-(PowerSeries.X * PowerSeries.C ((1 : Polynomial ℚ) ⊗ₜ[ℚ] freeGen0)))
        (PowerSeries.X * PowerSeries.C ((1 : Polynomial ℚ) ⊗ₜ[ℚ] freeGen1)))

private noncomputable def slerpFreeW : PowerSeries (Polynomial ℚ ⊗[ℚ] FreeAlgebra ℚ (Fin 2)) :=
  PowerSeries.C (Polynomial.X ⊗ₜ[ℚ] (1 : FreeAlgebra ℚ (Fin 2))) *
    formalBch (-(PowerSeries.X * PowerSeries.C ((1 : Polynomial ℚ) ⊗ₜ[ℚ] freeGen0)))
      (PowerSeries.X * PowerSeries.C ((1 : Polynomial ℚ) ⊗ₜ[ℚ] freeGen1))

/-- Degree-`r` homogeneous component of `slerpFreeSeries`. -/
noncomputable def slerpFreeHomog (r : ℕ) : Polynomial ℚ ⊗[ℚ] FreeAlgebra ℚ (Fin 2) :=
  PowerSeries.coeff r slerpFreeSeries

@[simp]
theorem slerpFreeHomog_zero : slerpFreeHomog 0 = 0 := by
  rw [slerpFreeHomog, slerpFreeSeries, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    constantCoeff_formalBch]

private lemma coeff_X_mul_C_lt_one_aux {A : Type*} [Ring A] (a : A) :
    ∀ j < 1, PowerSeries.coeff j (PowerSeries.X * PowerSeries.C a) = 0 := fun j hj ↦ by
  obtain rfl : j = 0 := Nat.lt_one_iff.mp hj; rw [PowerSeries.coeff_zero_X_mul]

private lemma coeff_mul_lt_of_lt {A : Type*} [Ring A] {P Q : PowerSeries A} {a b m : ℕ}
    (hP : ∀ i < a, PowerSeries.coeff i P = 0) (hQ : ∀ i < b, PowerSeries.coeff i Q = 0)
    (hm : m < a + b) : PowerSeries.coeff m (P * Q) = 0 := by
  rw [PowerSeries.coeff_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hp_eq := Finset.mem_antidiagonal.mp hp
  by_cases h1 : p.1 < a
  · rw [hP p.1 h1, zero_mul]
  · rw [hQ p.2 (by omega), mul_zero]

private lemma coeff_two_formalBch_X_C_left {A : Type*} [Ring A] [Algebra ℚ A] (a : A)
    {W : PowerSeries A} (hW0 : PowerSeries.coeff 0 W = 0) :
    PowerSeries.coeff 2 (formalBch (PowerSeries.X * PowerSeries.C a) W) =
      PowerSeries.coeff 2 W +
        (1 / 2 : ℚ) • (a * PowerSeries.coeff 1 W - PowerSeries.coeff 1 W * a) := by
  have hW : ∀ j < 1, PowerSeries.coeff j W = 0 := fun j hj ↦ by
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj; exact hW0
  have hF := coeff_X_mul_C_lt_one_aux a
  have hc1 : PowerSeries.coeff 2 (W * (PowerSeries.X * PowerSeries.C a)) =
      PowerSeries.coeff 1 W * a := by
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single (1, 1)]
    · simp
    · intro p hp hp1
      have hp_eq : p.1 + p.2 = 2 := Finset.mem_antidiagonal.mp hp
      rcases Nat.eq_zero_or_pos p.1 with h1 | h1
      · rw [h1, hW0, zero_mul]
      · rcases hp2 : p.2 with _ | _ | k
        · rw [PowerSeries.coeff_zero_X_mul, mul_zero]
        · exact absurd (Prod.ext (by omega) hp2) hp1
        · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_C, mul_zero]
    · exact fun h ↦ absurd (Finset.mem_antidiagonal.mpr (by decide : 1 + 1 = 2)) h
  have hc3R : ∀ P Q R : PowerSeries A,
      (∀ j < 1, PowerSeries.coeff j P = 0) → (∀ j < 1, PowerSeries.coeff j Q = 0) →
      (∀ j < 1, PowerSeries.coeff j R = 0) → PowerSeries.coeff 2 (P * (Q * R)) = 0 :=
    fun P Q R hP hQ hR ↦ coeff_mul_lt_of_lt hP (fun j hj ↦ coeff_mul_lt_of_lt hQ hR hj) (by decide)
  rw [coeff_formalBch_lt_four_mul hF hW (by decide : 2 < 4 * 1)]
  simp only [mul_sub, sub_mul, map_add, map_sub, PowerSeries.coeff_smul,
    mul_assoc (PowerSeries.X * PowerSeries.C a) W, mul_assoc W (PowerSeries.X * PowerSeries.C a),
    hc3R _ _ _ hF hF hW, hc3R _ _ _ hF hW hF, hc3R _ _ _ hW hF hF,
    hc3R _ _ _ hW hW hF, hc3R _ _ _ hW hF hW, hc3R _ _ _ hF hW hW, sub_self, smul_zero, add_zero]
  simp only [mul_assoc PowerSeries.X (PowerSeries.C a) W, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_succ_C, PowerSeries.coeff_C_mul, hc1, zero_add]

private lemma slerpFreeW_coeffs :
    PowerSeries.coeff 0 slerpFreeW = 0 ∧
      PowerSeries.coeff 1 slerpFreeW =
        Polynomial.X ⊗ₜ[ℚ] freeGen1 - Polynomial.X ⊗ₜ[ℚ] freeGen0 ∧
      PowerSeries.coeff 2 slerpFreeW =
        (1 / 2 : ℚ) • (Polynomial.X ⊗ₜ[ℚ] (freeGen1 * freeGen0 - freeGen0 * freeGen1)) := by
  let a0 : Polynomial ℚ ⊗[ℚ] FreeAlgebra ℚ (Fin 2) := (1 : Polynomial ℚ) ⊗ₜ[ℚ] freeGen0
  have hneg : -(PowerSeries.X * PowerSeries.C a0) = PowerSeries.X * PowerSeries.C (-a0) := by
    rw [← mul_neg, map_neg]
  refine ⟨by dsimp only [slerpFreeW]; rw [PowerSeries.coeff_C_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_formalBch, mul_zero], ?_, ?_⟩
  · dsimp only [slerpFreeW]; rw [PowerSeries.coeff_C_mul, hneg, coeff_one_formalBch_X_C]
    dsimp only [a0]; rw [mul_add, mul_neg, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, one_mul, sub_eq_add_neg, add_comm]
  · dsimp only [slerpFreeW]; rw [PowerSeries.coeff_C_mul, hneg, coeff_two_formalBch_X_C]
    simp only [a0, neg_mul, mul_neg, smul_sub, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      ← TensorProduct.tmul_neg, ← TensorProduct.tmul_sub, ← TensorProduct.tmul_smul]
    congr 2; rw [one_mul]; module

private lemma coeff_one_formalBch_of_coeff_zero {A : Type*} [Ring A] [Algebra ℚ A]
    {F W : PowerSeries A} (hF0 : PowerSeries.coeff 0 F = 0) (hW0 : PowerSeries.coeff 0 W = 0) :
    PowerSeries.coeff 1 (formalBch F W) = PowerSeries.coeff 1 F + PowerSeries.coeff 1 W := by
  have hF : ∀ j < 1, PowerSeries.coeff j F = 0 := fun j hj ↦ (Nat.lt_one_iff.mp hj) ▸ hF0
  have hW : ∀ j < 1, PowerSeries.coeff j W = 0 := fun j hj ↦ (Nat.lt_one_iff.mp hj) ▸ hW0
  have hc2 : ∀ P Q : PowerSeries A, (∀ j < 1, PowerSeries.coeff j P = 0) →
      (∀ j < 1, PowerSeries.coeff j Q = 0) → PowerSeries.coeff 1 (P * Q) = 0 :=
    fun _ _ hP hQ ↦ coeff_mul_lt_of_lt hP hQ (by decide)
  have hc3 : ∀ P Q R : PowerSeries A, (∀ j < 1, PowerSeries.coeff j P = 0) →
      (∀ j < 1, PowerSeries.coeff j Q = 0) → (∀ j < 1, PowerSeries.coeff j R = 0) →
      PowerSeries.coeff 1 (P * (Q * R)) = 0 :=
    fun _ _ _ hP hQ hR ↦ coeff_mul_lt_of_lt hP (fun j hj ↦ coeff_mul_lt_of_lt hQ hR hj) (by decide)
  rw [coeff_formalBch_lt_four_mul hF hW (by decide : 1 < 4 * 1)]
  simp only [mul_sub, sub_mul, map_add, map_sub, PowerSeries.coeff_smul,
    mul_assoc F W, mul_assoc W F,
    hc2 _ _ hF hW, hc2 _ _ hW hF, hc3 _ _ _ hF hF hW, hc3 _ _ _ hF hW hF, hc3 _ _ _ hW hF hF,
    hc3 _ _ _ hW hW hF, hc3 _ _ _ hW hF hW, hc3 _ _ _ hF hW hW, sub_self, smul_zero, add_zero]

/-- The degree-`1` component of `slerpFreeSeries` is `(1 - X) ⊗ₜ freeGen0 + X ⊗ₜ freeGen1`. -/
@[simp]
theorem slerpFreeHomog_one :
    slerpFreeHomog 1 = (1 - Polynomial.X) ⊗ₜ[ℚ] freeGen0 + Polynomial.X ⊗ₜ[ℚ] freeGen1 := by
  change PowerSeries.coeff 1 (formalBch (PowerSeries.X * PowerSeries.C _) slerpFreeW) = _
  rw [coeff_one_formalBch_of_coeff_zero (PowerSeries.coeff_zero_X_mul _) slerpFreeW_coeffs.1,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_C, slerpFreeW_coeffs.2.1,
    ← add_sub_assoc, add_comm ((1 : Polynomial ℚ) ⊗ₜ[ℚ] freeGen0),
    add_sub_assoc, ← TensorProduct.sub_tmul, add_comm]

/-- The degree-`2` component of `slerpFreeSeries` vanishes identically (`slerpFreeHomog 2 = 0`). -/
@[simp]
theorem slerpFreeHomog_two : slerpFreeHomog 2 = 0 := by
  change PowerSeries.coeff 2 (formalBch (PowerSeries.X * PowerSeries.C _) slerpFreeW) = 0
  rw [coeff_two_formalBch_X_C_left _ slerpFreeW_coeffs.1, slerpFreeW_coeffs.2.1,
    slerpFreeW_coeffs.2.2]
  simp only [mul_sub, sub_mul, smul_sub, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, mul_one, ← TensorProduct.tmul_smul, ← TensorProduct.tmul_sub, ← TensorProduct.tmul_add]
  convert TensorProduct.tmul_zero (R := ℚ) (M := Polynomial ℚ)
    (N := FreeAlgebra ℚ (Fin 2)) Polynomial.X using 1
  congr 1; module

private noncomputable def liePolyHomogSubmodule (r : ℕ) :
    Submodule ℚ (Polynomial ℚ ⊗[ℚ] FreeAlgebra ℚ (Fin 2)) :=
  Submodule.span ℚ { z | ∃ (p : Polynomial ℚ) (u : FreeAlgebra ℚ (Fin 2)),
    z = p ⊗ₜ[ℚ] u ∧ p.natDegree ≤ r ∧ degreeDeriv ℚ (Fin 2) u = (r : ℚ) • u ∧
      u ∈ LieSubalgebra.lieSpan ℚ (FreeAlgebra ℚ (Fin 2)) (Set.range (FreeAlgebra.ι ℚ)) }

private def IsGradedLiePoly (H : PowerSeries (Polynomial ℚ ⊗[ℚ] FreeAlgebra ℚ (Fin 2))) : Prop :=
  PowerSeries.constantCoeff H = 0 ∧ ∀ r : ℕ, 1 ≤ r → PowerSeries.coeff r H ∈ liePolyHomogSubmodule r

private lemma liePolyHomogSubmodule_bracket {i j : ℕ}
    {a b : Polynomial ℚ ⊗[ℚ] FreeAlgebra ℚ (Fin 2)}
    (ha : a ∈ liePolyHomogSubmodule i) (hb : b ∈ liePolyHomogSubmodule j) :
    a * b - b * a ∈ liePolyHomogSubmodule (i + j) := by
  induction ha using Submodule.span_induction with
  | zero => simp
  | add x₁ x₂ _ _ hx₁ hx₂ =>
    rw [show (x₁ + x₂) * b - b * (x₁ + x₂) = (x₁ * b - b * x₁) + (x₂ * b - b * x₂) by noncomm_ring]
    exact Submodule.add_mem _ hx₁ hx₂
  | smul q _ _ hx =>
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]; exact Submodule.smul_mem _ q hx
  | mem _ hx =>
    rcases hx with ⟨p, u, rfl, hp, hu_deg, hu_lie⟩
    induction hb using Submodule.span_induction with
    | zero => simp
    | add y₁ y₂ _ _ hy₁ hy₂ =>
      rw [show (p ⊗ₜ[ℚ] u) * (y₁ + y₂) - (y₁ + y₂) * (p ⊗ₜ[ℚ] u) =
        ((p ⊗ₜ[ℚ] u) * y₁ - y₁ * (p ⊗ₜ[ℚ] u)) + ((p ⊗ₜ[ℚ] u) * y₂ - y₂ * (p ⊗ₜ[ℚ] u)) by
          noncomm_ring]; exact Submodule.add_mem _ hy₁ hy₂
    | smul q _ _ hy =>
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]; exact Submodule.smul_mem _ q hy
    | mem _ hy =>
      rcases hy with ⟨q, v, rfl, hq, hv_deg, hv_lie⟩
      rw [show (p ⊗ₜ[ℚ] u) * (q ⊗ₜ[ℚ] v) - (q ⊗ₜ[ℚ] v) * (p ⊗ₜ[ℚ] u) =
          (p * q) ⊗ₜ[ℚ] (u * v - v * u) by
        simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_comm q p, ← TensorProduct.tmul_sub]]
      refine Submodule.subset_span ⟨p * q, u * v - v * u, rfl,
        Polynomial.natDegree_mul_le.trans (Nat.add_le_add hp hq), ?_,
        LieSubalgebra.lie_mem _ hu_lie hv_lie⟩
      rw [map_sub, degreeDeriv_mul, degreeDeriv_mul, hu_deg, hv_deg, Nat.cast_add, add_smul]
      simp only [smul_mul_assoc, mul_smul_comm, smul_sub]; abel

private lemma isGradedLiePoly_evalFree {A B : PowerSeries (Polynomial ℚ ⊗[ℚ] FreeAlgebra ℚ (Fin 2))}
    (hA : IsGradedLiePoly A) (hB : IsGradedLiePoly B) {w : FreeAlgebra ℚ (Fin 2)}
    (hw : w ∈ LieSubalgebra.lieSpan ℚ (FreeAlgebra ℚ (Fin 2)) (Set.range (FreeAlgebra.ι ℚ))) :
    IsGradedLiePoly (FreeAlgebra.lift ℚ ![A, B] w) := by
  induction hw using LieSubalgebra.lieSpan_induction with
  | mem _ hy => rcases hy with ⟨i, rfl⟩; fin_cases i <;> simpa [FreeAlgebra.lift_ι_apply]
  | zero => exact ⟨by simp, fun _ _ ↦ by simp⟩
  | add _ _ _ _ hx hy =>
    rw [map_add]; exact ⟨by simp [hx.1, hy.1], fun r hr ↦ by
      rw [map_add]; exact Submodule.add_mem _ (hx.2 r hr) (hy.2 r hr)⟩
  | smul q _ _ hx =>
    rw [map_smul]; exact ⟨by simp [hx.1], fun r hr ↦ by
      rw [PowerSeries.coeff_smul]; exact Submodule.smul_mem _ q (hx.2 r hr)⟩
  | lie x y _ _ hx hy =>
    change IsGradedLiePoly (FreeAlgebra.lift ℚ ![A, B] (x * y - y * x))
    rw [map_sub, map_mul, map_mul]; refine ⟨by simp [hx.1, hy.1], fun r _ ↦ ?_⟩
    have hswap : ∑ p ∈ Finset.antidiagonal r, PowerSeries.coeff p.1 (FreeAlgebra.lift ℚ ![A, B] y) *
          PowerSeries.coeff p.2 (FreeAlgebra.lift ℚ ![A, B] x) =
        ∑ p ∈ Finset.antidiagonal r, PowerSeries.coeff p.2 (FreeAlgebra.lift ℚ ![A, B] y) *
          PowerSeries.coeff p.1 (FreeAlgebra.lift ℚ ![A, B] x) :=
      Finset.sum_equiv (Equiv.prodComm ℕ ℕ) (fun _ ↦ by simp [add_comm]) (fun _ _ ↦ rfl)
    rw [map_sub, PowerSeries.coeff_mul, PowerSeries.coeff_mul, hswap, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun p hp ↦ ?_
    rcases Nat.eq_zero_or_pos p.1 with h1 | h1
    · rw [h1, PowerSeries.coeff_zero_eq_constantCoeff_apply, hx.1]; simp
    · rcases Nat.eq_zero_or_pos p.2 with h2 | h2
      · rw [h2, PowerSeries.coeff_zero_eq_constantCoeff_apply, hy.1]; simp
      · rw [← Finset.mem_antidiagonal.mp hp]
        exact liePolyHomogSubmodule_bracket (hx.2 p.1 h1) (hy.2 p.2 h2)

private lemma degreeDeriv_freeWord2 (w : FreeMonoid (Fin 2)) :
    degreeDeriv ℚ (Fin 2) (freeWord2 w) = ((FreeMonoid.toList w).length : ℚ) • freeWord2 w := by
  rw [← FreeMonoid.ofList_toList w]; generalize FreeMonoid.toList w = l
  induction l with
  | nil => rw [show FreeMonoid.ofList ([] : List (Fin 2)) = 1 from rfl, freeWord2_one,
      degreeDeriv_one, List.length_nil, Nat.cast_zero, zero_smul]
  | cons i l ih =>
    have hw : freeWord2 (FreeMonoid.ofList (i :: l)) =
        FreeAlgebra.ι ℚ i * freeWord2 (FreeMonoid.ofList l) := by
      rw [← freeWord2_of i, ← freeWord2_mul]; rfl
    rw [hw, degreeDeriv_mul, degreeDeriv_ι, ih, List.length_cons, Nat.cast_add, Nat.cast_one,
      add_comm, add_smul, one_smul, mul_smul_comm]

private lemma coeff_evalFree_lt_of_degreeDeriv_eq {S : Type*} [Ring S] [Algebra ℚ S]
    {A B : PowerSeries S} (hA : PowerSeries.constantCoeff A = 0)
    (hB : PowerSeries.constantCoeff B = 0) {u : FreeAlgebra ℚ (Fin 2)} {k : ℕ}
    (hu : degreeDeriv ℚ (Fin 2) u = (k : ℚ) • u) {j : ℕ} (hj : j < k) :
    PowerSeries.coeff j (FreeAlgebra.lift ℚ ![A, B] u) = 0 := by
  classical
  set e := FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℚ) (X := Fin 2)
  have hword : ∀ w : FreeMonoid (Fin 2), (FreeMonoid.toList w).length ≠ k → (e u).coeff w = 0 := by
    intro w hw
    have hlin : ∀ z : FreeAlgebra ℚ (Fin 2), (e (degreeDeriv ℚ (Fin 2) z)).coeff w =
        ((FreeMonoid.toList w).length : ℚ) * (e z).coeff w := fun z ↦ by
      induction z using freeAlg2_induction_word with
      | hadd _ _ ha hb =>
        simp only [map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, ha, hb, mul_add]
      | hsmul _ _ ha => simp only [map_smul, MonoidAlgebra.coeff_smul_apply, smul_eq_mul, ha]; ring
      | h1 v =>
        rw [degreeDeriv_freeWord2, map_smul, MonoidAlgebra.coeff_smul_apply, smul_eq_mul,
          show e (freeWord2 v) = MonoidAlgebra.single v 1 from e.apply_symm_apply _]
        by_cases hvw : v = w <;> simp [MonoidAlgebra.coeff_single, hvw]
    have hdeg := hlin u; rw [hu, map_smul, MonoidAlgebra.coeff_smul_apply, smul_eq_mul] at hdeg
    exact (mul_eq_zero.mp (by linarith : (((FreeMonoid.toList w).length : ℚ) - k) *
      (e u).coeff w = 0)).resolve_left (sub_ne_zero.mpr (Nat.cast_injective.ne hw))
  have hprod_lt : ∀ (l : List (Fin 2)) (m : ℕ), m < l.length → PowerSeries.coeff m
      (List.map (⇑(FreeAlgebra.lift ℚ ![A, B])) (List.map (FreeAlgebra.ι ℚ) l)).prod = 0 := by
    intro l; induction l with
    | nil => intro _ hm; simp at hm
    | cons i l ih =>
      intro m hm; rw [List.map_cons, List.map_cons, List.prod_cons]
      refine coeff_mul_lt_of_lt (a := 1) (b := l.length) (fun n hn ↦ ?_) ih (by simp at hm; omega)
      obtain rfl : n = 0 := Nat.lt_one_iff.mp hn
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, FreeAlgebra.lift_ι_apply]
      fin_cases i <;> simp [hA, hB]
  let lin := Finsupp.linearCombination ℚ freeWord2
  have hlin_eq : ∀ z : FreeAlgebra ℚ (Fin 2), lin (e z).coeff = z := fun z ↦ by
    induction z using freeAlg2_induction_word with
    | hadd a b ha hb => rw [map_add, MonoidAlgebra.coeff_add, map_add, ha, hb]
    | hsmul q a ha =>
      rw [show (e (q • a)).coeff = q • (e a).coeff from Finsupp.ext fun w ↦ by
        rw [map_smul, MonoidAlgebra.coeff_smul_apply, Finsupp.smul_apply], map_smul, ha]
    | h1 w =>
      rw [show (e (freeWord2 w)).coeff = Finsupp.single w 1 from Finsupp.ext fun v ↦ by
        rw [show e (freeWord2 w) = MonoidAlgebra.single w 1 from e.apply_symm_apply _]
        simp [MonoidAlgebra.coeff_single, Finsupp.single_apply],
        show lin (Finsupp.single w 1) = (1 : ℚ) • freeWord2 w from by
          simp [lin, Finsupp.linearCombination_single], one_smul]
  rw [← hlin_eq u]
  have hsupp : ∀ w ∈ (e u).coeff.support, (FreeMonoid.toList w).length = k :=
    fun w hw ↦ by_contra fun hne ↦ Finsupp.mem_support_iff.mp hw (hword w hne)
  generalize (e u).coeff = g at hsupp ⊢; induction g using Finsupp.induction with
  | zero => simp
  | single_add w q y hw hq0 hy =>
    rw [map_add, map_add, map_add]
    have hw_len : (FreeMonoid.toList w).length = k := hsupp w (by
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.notMem_support_iff.mp hw, add_zero]; exact hq0)
    rw [show lin (Finsupp.single w q) = q • freeWord2 w from by
        simp [lin, Finsupp.linearCombination_single],
      map_smul, PowerSeries.coeff_smul, ← FreeMonoid.ofList_toList w, freeWord2_ofList,
      map_list_prod, hprod_lt _ j (hw_len ▸ hj), smul_zero, zero_add]
    exact hy fun v hv ↦ hsupp v (by
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply]
      split_ifs with h
      · subst h; exact absurd hv hw
      · rw [zero_add]; exact Finsupp.mem_support_iff.mp hv)

private def IsDiagSeries {S : Type*} [Ring S] (U : PowerSeries (PowerSeries S)) : Prop :=
  ∀ k i : ℕ, i < k → PowerSeries.coeff i (PowerSeries.coeff k U) = 0

private noncomputable def collapseDiag {S : Type*} [Ring S] (U : PowerSeries (PowerSeries S)) :
    PowerSeries S :=
  PowerSeries.mk fun n ↦ ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (PowerSeries.coeff k U)

private lemma isDiagSeries_mul {S : Type*} [Ring S] {U V : PowerSeries (PowerSeries S)}
    (hU : IsDiagSeries U) (hV : IsDiagSeries V) : IsDiagSeries (U * V) := fun k i hik ↦ by
  rw [PowerSeries.coeff_mul, map_sum]; refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [PowerSeries.coeff_mul]; refine Finset.sum_eq_zero fun q hq ↦ ?_
  have hp_eq := Finset.mem_antidiagonal.mp hp; have hq_eq := Finset.mem_antidiagonal.mp hq
  by_cases h1 : q.1 < p.1
  · rw [hU p.1 q.1 h1, zero_mul]
  · rw [hV p.2 q.2 (by omega), mul_zero]

private lemma isDiagSeries_pow {S : Type*} [Ring S] {U : PowerSeries (PowerSeries S)}
    (hU : IsDiagSeries U) (m : ℕ) : IsDiagSeries (U ^ m) := fun k i hik ↦ by
  induction m generalizing k i with
  | zero => rw [pow_zero] at *; rcases k with _ | k <;> [omega; simp [PowerSeries.coeff_one]]
  | succ m ih => rw [pow_succ]; exact isDiagSeries_mul ih hU k i hik

private lemma collapseDiag_mul {S : Type*} [Ring S] {U V : PowerSeries (PowerSeries S)}
    (hU : IsDiagSeries U) (hV : IsDiagSeries V) :
    collapseDiag (U * V) = collapseDiag U * collapseDiag V := by
  apply PowerSeries.ext; intro n
  simp only [collapseDiag, PowerSeries.coeff_mk, PowerSeries.coeff_mul, Finset.sum_mul,
    Finset.mul_sum, map_sum]
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hq_eq : q.1 + q.2 = n := Finset.mem_antidiagonal.mp hq
  rw [← Finset.sum_sigma (s := Finset.range (n + 1)) (t := fun k ↦ Finset.antidiagonal k)
      (f := fun x : Σ _ : ℕ, ℕ × ℕ ↦
        PowerSeries.coeff q.1 (PowerSeries.coeff x.2.1 U) *
          PowerSeries.coeff q.2 (PowerSeries.coeff x.2.2 V)),
    Finset.sum_comm,
    ← Finset.sum_product' (s := Finset.range (q.1 + 1)) (t := Finset.range (q.2 + 1)),
    Finset.sum_subset (Finset.product_subset_product
      (Finset.range_mono (Nat.succ_le_succ (by omega : q.1 ≤ n)))
      (Finset.range_mono (Nat.succ_le_succ (by omega : q.2 ≤ n)))) (fun ab _ hab_not ↦ by
      simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hab_not
      rcases hab_not with h1 | h2
      · rw [hU ab.1 q.1 (by omega), zero_mul]
      · rw [hV ab.2 q.2 (by omega), mul_zero]),
    ← Finset.sum_subset (Finset.filter_subset
      (fun ab : ℕ × ℕ ↦ ab.1 + ab.2 < n + 1) (Finset.range (n + 1) ×ˢ Finset.range (n + 1)))
      (fun ab _ hab_not ↦ by
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, not_and_or,
          not_lt] at hab_not
        by_cases h1 : q.1 < ab.1
        · rw [hU ab.1 q.1 h1, zero_mul]
        · rw [hV ab.2 q.2 (by omega), mul_zero])]
  exact Finset.sum_bij (fun x _ ↦ x.2)
    (fun x hx ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hx
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega)
    (fun x₁ hx₁ x₂ hx₂ h ↦ by
      rcases x₁ with ⟨k₁, a₁, b₁⟩; rcases x₂ with ⟨k₂, a₂, b₂⟩; cases h
      have hk₁ := Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp hx₁).2
      have hk₂ := Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp hx₂).2
      exact Sigma.ext (hk₁.symm.trans hk₂) HEq.rfl)
    (fun ab hab ↦ by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
      exact ⟨⟨ab.1 + ab.2, ab⟩, by
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal]
        exact ⟨by omega, trivial⟩, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma collapseDiag_seriesSum {S : Type*} [Ring S] [Algebra ℚ S] (c : ℕ → ℚ)
    {U : PowerSeries (PowerSeries S)} (hU : IsDiagSeries U)
    (hU0 : PowerSeries.constantCoeff U = 0) :
    collapseDiag (PowerSeries.mk fun k ↦
      ∑ m ∈ Finset.range (k + 1), c m • PowerSeries.coeff k (U ^ m)) =
      PowerSeries.mk fun n ↦
        ∑ m ∈ Finset.range (n + 1), c m • PowerSeries.coeff n ((collapseDiag U) ^ m) := by
  have hpow : ∀ m : ℕ, collapseDiag (U ^ m) = (collapseDiag U) ^ m := fun m ↦ by
    induction m with
    | zero =>
      rw [pow_zero, pow_zero]; exact PowerSeries.ext fun n ↦ by
        rcases n with _ | n
        · simp [collapseDiag, PowerSeries.coeff_one]
        · simp only [collapseDiag, PowerSeries.coeff_mk, PowerSeries.coeff_one,
            Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          exact Finset.sum_eq_zero fun k _ ↦ by rcases k with _ | k <;> simp [PowerSeries.coeff_one]
    | succ m ih => rw [pow_succ, pow_succ, collapseDiag_mul (isDiagSeries_pow hU m) hU, ih]
  exact PowerSeries.ext fun n ↦ by
    simp_rw [collapseDiag, PowerSeries.coeff_mk, map_sum, PowerSeries.coeff_smul]
    rw [Finset.sum_congr rfl (fun k hk ↦ Finset.sum_subset
      (Finset.range_mono (Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))))
      fun m _ hm_not ↦ by
        rw [coeff_pow_eq_zero_of_constantCoeff_zero hU0
          (Nat.lt_of_not_ge fun h ↦ hm_not (Finset.mem_range.mpr (Nat.lt_succ_of_le h))),
          map_zero, smul_zero]), Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.smul_sum]; congr 1
    simpa [collapseDiag] using congrArg (PowerSeries.coeff n) (hpow m)

private lemma coeff_pow_eq_of_coeff_le {R : Type*} [Ring R] {A B : PowerSeries R} {r : ℕ}
    (h : ∀ j ≤ r, PowerSeries.coeff j A = PowerSeries.coeff j B) (m j : ℕ) (hj : j ≤ r) :
    PowerSeries.coeff j (A ^ m) = PowerSeries.coeff j (B ^ m) := by
  induction m generalizing j with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_eq := Finset.mem_antidiagonal.mp hp; rw [ih p.1 (by omega), h p.2 (by omega)]

private lemma map_X_mul_C {R S : Type*} [Ring R] [Ring S] (g : R →+* S) (a : R) :
    PowerSeries.map g (PowerSeries.X * PowerSeries.C a) = PowerSeries.X * PowerSeries.C (g a) :=
  PowerSeries.ext fun n ↦ by rcases n with _ | _ | n <;> simp [PowerSeries.coeff_X]

private lemma collapseDiag_X_pow_mul_C {S : Type*} [Ring S] {k : ℕ} {c : PowerSeries S}
    (hc : ∀ i < k, PowerSeries.coeff i c = 0) :
    IsDiagSeries (PowerSeries.X ^ k * PowerSeries.C c) ∧
      collapseDiag (PowerSeries.X ^ k * PowerSeries.C c) = c := by
  have hcoeff : ∀ m, PowerSeries.coeff m (PowerSeries.X ^ k * PowerSeries.C c) =
      if m = k then c else 0 := fun m ↦ by
    rw [PowerSeries.coeff_X_pow_mul']; split_ifs with hkm hmk
    · rw [show m - k = 0 by omega, PowerSeries.coeff_zero_C]
    · rw [PowerSeries.coeff_C, ite_eq_right_iff.mpr (by omega)]
    · omega
    · rfl
  refine ⟨fun m i him ↦ ?_, PowerSeries.ext fun n ↦ ?_⟩
  · rw [hcoeff m]; split_ifs with hmk <;> [subst hmk; simp]; exact hc i him
  · rw [collapseDiag, PowerSeries.coeff_mk]; by_cases hkn : k ≤ n
    · rw [Finset.sum_eq_single k (fun m _ hmk ↦ by simp [hcoeff m, hmk])
        (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)) h)]; simp [hcoeff k]
    · rw [hc n (Nat.not_le.mp hkn)]
      exact Finset.sum_eq_zero fun m hm ↦ by
        have hmn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        rw [hcoeff m, ite_eq_right_iff.mpr (by omega), map_zero]

private lemma coeff_formalBch_eq_sum_bchHomogFree {S : Type*} [Ring S] [Algebra ℚ S]
    {A B : PowerSeries S} (hA : PowerSeries.constantCoeff A = 0)
    (hB : PowerSeries.constantCoeff B = 0) (r : ℕ) :
    PowerSeries.coeff r (formalBch A B) =
      ∑ k ∈ Finset.Icc 1 r, PowerSeries.coeff r (FreeAlgebra.lift ℚ ![A, B] (bchHomogFree k)) := by
  let ψ := FreeAlgebra.lift ℚ ![A, B]
  let F₀ : PowerSeries (FreeAlgebra ℚ (Fin 2)) := PowerSeries.X * PowerSeries.C freeGen0
  let G₀ : PowerSeries (FreeAlgebra ℚ (Fin 2)) := PowerSeries.X * PowerSeries.C freeGen1
  let T : PowerSeries (FreeAlgebra ℚ (Fin 2)) :=
    ∑ k ∈ Finset.Icc 1 r, PowerSeries.X ^ k * PowerSeries.C (bchHomogFree k)
  have hT_eq : ∀ j ≤ r, PowerSeries.coeff j T = PowerSeries.coeff j bchFreeSeries := fun j hj ↦ by
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply,
        show PowerSeries.constantCoeff bchFreeSeries = 0 from constantCoeff_formalBch _ _, map_sum]
      exact Finset.sum_eq_zero fun k hk ↦ by
        have hk1 := (Finset.mem_Icc.mp hk).1
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_X_pow_mul',
          ite_eq_right_iff.mpr (by omega)]
    · dsimp only [T]; rw [map_sum, Finset.sum_eq_single j]
      · simp [bchHomogFree]
      · intro k _ hkj; rw [PowerSeries.coeff_X_pow_mul']; split_ifs with hle
        · rw [PowerSeries.coeff_C, ite_eq_right_iff.mpr (by omega)]
        · rfl
      · exact fun h ↦ absurd (Finset.mem_Icc.mpr ⟨hj_pos, hj⟩) h
  let F' := PowerSeries.map ψ.toRingHom F₀; let G' := PowerSeries.map ψ.toRingHom G₀
  let T' := PowerSeries.map ψ.toRingHom T
  have hF' : F' = PowerSeries.X * PowerSeries.C A := by simp [F', F₀, ψ, freeGen0, map_X_mul_C]
  have hG' : G' = PowerSeries.X * PowerSeries.C B := by simp [G', G₀, ψ, freeGen1, map_X_mul_C]
  have hT' : T' =
      ∑ k ∈ Finset.Icc 1 r, PowerSeries.X ^ k * PowerSeries.C (ψ (bchHomogFree k)) := by
    dsimp only [T', T]; rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ PowerSeries.ext fun n ↦ ?_
    simp only [PowerSeries.coeff_map, PowerSeries.coeff_X_pow_mul']
    split_ifs <;> simp [PowerSeries.coeff_C]; split_ifs <;> simp
  have hdiagX : ∀ c : PowerSeries S, PowerSeries.constantCoeff c = 0 →
      IsDiagSeries (PowerSeries.X * PowerSeries.C c) ∧
        collapseDiag (PowerSeries.X * PowerSeries.C c) = c := fun c hc ↦ by
    simpa using collapseDiag_X_pow_mul_C (k := 1) fun i hi ↦ by
      obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hdiagF' := hF' ▸ hdiagX A hA; have hdiagG' := hG' ▸ hdiagX B hB
  have hdiag_term : ∀ k ∈ Finset.Icc 1 r,
      IsDiagSeries (PowerSeries.X ^ k * PowerSeries.C (ψ (bchHomogFree k))) ∧
        collapseDiag (PowerSeries.X ^ k * PowerSeries.C (ψ (bchHomogFree k))) =
          ψ (bchHomogFree k) := fun k _ ↦ collapseDiag_X_pow_mul_C fun i hi ↦
    coeff_evalFree_lt_of_degreeDeriv_eq hA hB (degreeDeriv_bchHomogFree k) hi
  have hdiagT' : IsDiagSeries T' := by
    rw [hT']; exact Finset.sum_induction _ IsDiagSeries
      (fun _ _ ha hb k i hik ↦ by rw [map_add, map_add, ha k i hik, hb k i hik, add_zero])
      (fun _ _ _ ↦ by simp) (fun k hk ↦ (hdiag_term k hk).1)
  have hcollT' : collapseDiag T' = ∑ k ∈ Finset.Icc 1 r, ψ (bchHomogFree k) := by
    rw [hT']; apply PowerSeries.ext; intro n
    simp only [collapseDiag, PowerSeries.coeff_mk, map_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simpa [collapseDiag] using congrArg (PowerSeries.coeff n) (hdiag_term k hk).2
  have hT'0 : PowerSeries.constantCoeff T' = 0 := by
    rw [hT', ← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sum]
    exact Finset.sum_eq_zero fun k hk ↦ by
      have hk1 := (Finset.mem_Icc.mp hk).1
      rw [PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.mpr (by omega)]
  have hU_eq : ∀ j ≤ r, PowerSeries.coeff j (formalExp A * formalExp B - 1) =
      PowerSeries.coeff j (formalExp (collapseDiag T') - 1) := fun j hj ↦ by
    rw [map_sub, map_sub]; congr 1
    have hdiagExp : ∀ {U : PowerSeries (PowerSeries S)}, IsDiagSeries U →
        IsDiagSeries (PowerSeries.mk fun k ↦
          ∑ m ∈ Finset.range (k + 1), ((m ! : ℚ)⁻¹) • PowerSeries.coeff k (U ^ m)) :=
      fun hU k i hik ↦ by
        rw [PowerSeries.coeff_mk, map_sum]; exact Finset.sum_eq_zero fun m _ ↦ by
          rw [PowerSeries.coeff_smul, isDiagSeries_pow hU m k i hik, smul_zero]
    rw [← hdiagF'.2, ← hdiagG'.2, formalExp_def, formalExp_def, formalExp_def,
      ← collapseDiag_seriesSum _ hdiagF'.1 (by
        rw [hF', ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_X_mul]),
      ← collapseDiag_seriesSum _ hdiagG'.1 (by
        rw [hG', ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_X_mul]),
      ← collapseDiag_mul (hdiagExp hdiagF'.1) (hdiagExp hdiagG'.1),
      ← collapseDiag_seriesSum _ hdiagT' hT'0]
    change PowerSeries.coeff j (collapseDiag (formalExp F' * formalExp G')) =
      PowerSeries.coeff j (collapseDiag (formalExp T'))
    simp only [collapseDiag, PowerSeries.coeff_mk]; refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : m ≤ r := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hj
    dsimp only [F', G', T']
    rw [← map_formalExp, ← map_formalExp, ← map_mul, ← map_formalExp, PowerSeries.coeff_map,
      PowerSeries.coeff_map,
      show PowerSeries.coeff m (formalExp F₀ * formalExp G₀) = PowerSeries.coeff m (formalExp T) by
        rw [show formalExp F₀ * formalExp G₀ = formalExp bchFreeSeries by
          rw [bchFreeSeries, formalBch_def, formalExp_formalLogOneAdd (by simp [map_sub, map_mul]),
            add_sub_cancel], coeff_formalExp, coeff_formalExp]
        exact Finset.sum_congr rfl fun k _ ↦
          congrArg _ (coeff_pow_eq_of_coeff_le hT_eq k m hm_le).symm]
  have hcollT'_const : PowerSeries.constantCoeff (collapseDiag T') = 0 := by
    rw [hcollT', ← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sum]
    exact Finset.sum_eq_zero fun k hk ↦ coeff_evalFree_lt_of_degreeDeriv_eq hA hB
      (degreeDeriv_bchHomogFree k) (by have := (Finset.mem_Icc.mp hk).1; omega)
  rw [formalBch_def, coeff_formalLogOneAdd,
    Finset.sum_congr rfl (fun m _ ↦ congrArg _ (coeff_pow_eq_of_coeff_le hU_eq m r le_rfl)),
    ← coeff_formalLogOneAdd, formalLogOneAdd_formalExp hcollT'_const, hcollT', map_sum]

private lemma isGradedLiePoly_formalBch
    {A B : PowerSeries (Polynomial ℚ ⊗[ℚ] FreeAlgebra ℚ (Fin 2))}
    (hA : IsGradedLiePoly A) (hB : IsGradedLiePoly B) : IsGradedLiePoly (formalBch A B) := by
  refine ⟨constantCoeff_formalBch A B, fun r hr ↦ ?_⟩
  rw [coeff_formalBch_eq_sum_bchHomogFree hA.1 hB.1 r]; exact Submodule.sum_mem _ fun k hk ↦
    (isGradedLiePoly_evalFree hA hB (bchHomogFree_mem_lieSpan (Finset.mem_Icc.mp hk).1)).2 r hr

private lemma lift_neg0_mem_lieSpan {w : FreeAlgebra ℚ (Fin 2)}
    (hw : w ∈ LieSubalgebra.lieSpan ℚ (FreeAlgebra ℚ (Fin 2)) (Set.range (FreeAlgebra.ι ℚ))) :
    FreeAlgebra.lift ℚ ![-freeGen0, freeGen1] w ∈
      LieSubalgebra.lieSpan ℚ (FreeAlgebra ℚ (Fin 2)) (Set.range (FreeAlgebra.ι ℚ)) := by
  induction hw using LieSubalgebra.lieSpan_induction with
  | mem _ hz =>
    rcases hz with ⟨i, rfl⟩
    have hmem : ∀ j : Fin 2, FreeAlgebra.ι ℚ j ∈
        LieSubalgebra.lieSpan ℚ (FreeAlgebra ℚ (Fin 2)) (Set.range (FreeAlgebra.ι ℚ)) :=
      fun j ↦ LieSubalgebra.subset_lieSpan ⟨j, rfl⟩
    fin_cases i
    · simpa [FreeAlgebra.lift_ι_apply, freeGen0] using Submodule.neg_mem _ (hmem 0)
    · simpa [FreeAlgebra.lift_ι_apply, freeGen1] using hmem 1
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul q _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ q hx
  | lie x₁ x₂ _ _ hx hy =>
    change FreeAlgebra.lift ℚ ![-freeGen0, freeGen1] (x₁ * x₂ - x₂ * x₁) ∈ _
    rw [map_sub, map_mul, map_mul]; exact LieSubalgebra.lie_mem _ hx hy

/-- **SLERP-BCH Lie-polynomial structure**: for every `r ≥ 1`, `slerpFreeHomog r` is a `ℚ`-linear
combination of pure tensors `p ⊗ₜ u` where `u` is a homogeneous Lie polynomial of degree `r` in
`(X₀, X₁)` and `p` is a polynomial in `λ` of degree at most `r`. -/
theorem slerpFreeHomog_mem_liePolySpan (r : ℕ) (hr : 1 ≤ r) :
    slerpFreeHomog r ∈
      Submodule.span ℚ { z | ∃ (p : Polynomial ℚ) (u : FreeAlgebra ℚ (Fin 2)),
        z = p ⊗ₜ[ℚ] u ∧ p.natDegree ≤ r ∧ degreeDeriv ℚ (Fin 2) u = (r : ℚ) • u ∧
          u ∈ LieSubalgebra.lieSpan ℚ (FreeAlgebra ℚ (Fin 2)) (Set.range (FreeAlgebra.ι ℚ)) } := by
  let F := PowerSeries.X * PowerSeries.C ((1 : Polynomial ℚ) ⊗ₜ[ℚ] freeGen0)
  let G := PowerSeries.X * PowerSeries.C ((1 : Polynomial ℚ) ⊗ₜ[ℚ] freeGen1)
  let W := PowerSeries.C (Polynomial.X ⊗ₜ[ℚ] (1 : FreeAlgebra ℚ (Fin 2))) * formalBch (-F) G
  have hgen : ∀ i : Fin 2, IsGradedLiePoly
      (PowerSeries.X * PowerSeries.C ((1 : Polynomial ℚ) ⊗ₜ[ℚ] FreeAlgebra.ι ℚ i)) := fun i ↦ by
    refine ⟨by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact PowerSeries.coeff_zero_X_mul _,
      fun k hk ↦ ?_⟩
    rcases k with _ | _ | k
    · omega
    · simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_C]
      exact Submodule.subset_span ⟨1, FreeAlgebra.ι ℚ i, rfl, by simp, by simp [degreeDeriv_ι],
        LieSubalgebra.subset_lieSpan (Set.mem_range_self i)⟩
    · simp [PowerSeries.coeff_X]
  have hF : IsGradedLiePoly F := hgen 0; have hG : IsGradedLiePoly G := hgen 1
  have hnegF : IsGradedLiePoly (-F) :=
    ⟨by simp [hF.1], fun k hk ↦ by rw [map_neg]; exact Submodule.neg_mem _ (hF.2 k hk)⟩
  let inclR : FreeAlgebra ℚ (Fin 2) →+* Polynomial ℚ ⊗[ℚ] FreeAlgebra ℚ (Fin 2) :=
    (Algebra.TensorProduct.includeRight :
      FreeAlgebra ℚ (Fin 2) →ₐ[ℚ] Polynomial ℚ ⊗[ℚ] FreeAlgebra ℚ (Fin 2)).toRingHom
  let neg0Alg : FreeAlgebra ℚ (Fin 2) →ₐ[ℚ] FreeAlgebra ℚ (Fin 2) :=
    FreeAlgebra.lift ℚ (![-freeGen0, freeGen1] : Fin 2 → FreeAlgebra ℚ (Fin 2))
  have hneg0 : neg0Alg freeGen0 = -freeGen0 := FreeAlgebra.lift_ι_apply _ 0
  have hneg1 : neg0Alg freeGen1 = freeGen1 := FreeAlgebra.lift_ι_apply _ 1
  have hZ_eq : formalBch (-F) G =
      PowerSeries.map inclR (PowerSeries.map neg0Alg.toRingHom bchFreeSeries) := by
    rw [bchFreeSeries, map_formalBch, map_formalBch]; congr 1
    · rw [map_X_mul_C, map_X_mul_C]; dsimp only [F]
      change _ = PowerSeries.X * PowerSeries.C (inclR (neg0Alg freeGen0))
      rw [hneg0, map_neg]; simp [inclR, ← map_neg, ← mul_neg]
    · rw [map_X_mul_C, map_X_mul_C]; dsimp only [G]
      change _ = PowerSeries.X * PowerSeries.C (inclR (neg0Alg freeGen1))
      rw [hneg1]; simp [inclR]
  have hZ_poly : IsGradedLiePoly (formalBch (-F) G) := isGradedLiePoly_formalBch hnegF hG
  have hdeg_neg : ∀ z : FreeAlgebra ℚ (Fin 2),
      degreeDeriv ℚ (Fin 2) (neg0Alg z) = neg0Alg (degreeDeriv ℚ (Fin 2) z) := fun z ↦ by
    induction z using FreeAlgebra.induction with
    | grade0 _ =>
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, degreeDeriv_one, smul_zero,
        map_zero]
    | grade1 i => fin_cases i <;> simp [neg0Alg, freeGen0, freeGen1, degreeDeriv_ι]
    | mul a b ha hb => simp only [map_mul, degreeDeriv_mul, ha, hb, map_add]
    | add a b ha hb => simp only [map_add, ha, hb]
  have hW : IsGradedLiePoly W := by
    refine ⟨?_, fun k hk ↦ ?_⟩
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; dsimp only [W]
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, hZ_poly.1,
        mul_zero]
    · dsimp only [W]
      rw [PowerSeries.coeff_C_mul, hZ_eq, PowerSeries.coeff_map, PowerSeries.coeff_map]
      change (Polynomial.X ⊗ₜ[ℚ] (1 : FreeAlgebra ℚ (Fin 2))) *
        ((1 : Polynomial ℚ) ⊗ₜ[ℚ] neg0Alg (bchHomogFree k)) ∈ liePolyHomogSubmodule k
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      refine Submodule.subset_span ⟨Polynomial.X, neg0Alg (bchHomogFree k), rfl,
        by rw [Polynomial.natDegree_X]; exact hk,
        by rw [hdeg_neg, degreeDeriv_bchHomogFree k, map_smul],
        lift_neg0_mem_lieSpan (bchHomogFree_mem_lieSpan hk)⟩
  exact (isGradedLiePoly_formalBch hF hW).2 r hr

end UniversalLieSeries

/-! ### 3. Evaluation on `ℍ` and Uniform Analytic Remainder Bound -/

section QuaternionEvaluation

private noncomputable def evalPolyFreeBilin (lam : ℝ) (X Y : ℍ) :
    Polynomial ℚ →ₗ[ℚ] FreeAlgebra ℚ (Fin 2) →ₗ[ℚ] ℍ :=
  LinearMap.mk₂ ℚ (fun p u ↦ (Polynomial.aeval lam p) • FreeAlgebra.lift ℚ ![X, Y] u)
    (fun _ _ _ ↦ by rw [map_add, add_smul]) (fun q p u ↦ by rw [map_smul, IsScalarTower.smul_assoc])
    (fun _ _ _ ↦ by rw [map_add, smul_add])
    (fun q p u ↦ by rw [map_smul, smul_comm (Polynomial.aeval lam p) q])

end QuaternionEvaluation
end Papers.arxiv_2606_12833
end

public section
namespace Papers.arxiv_2606_12833
section QuaternionEvaluation

/-- Evaluation `ℚ`-algebra homomorphism `ℚ[λ] ⊗[ℚ] ℚ⟨X₀, X₁⟩ →ₐ[ℚ] ℍ` sending
`p(λ) ⊗ u(X₀, X₁)` to `p(lam) • u(X, Y)`. -/
noncomputable def evalPolyFree (lam : ℝ) (X Y : ℍ) :
    Polynomial ℚ ⊗[ℚ] FreeAlgebra ℚ (Fin 2) →ₐ[ℚ] ℍ where
  toFun := TensorProduct.lift (evalPolyFreeBilin lam X Y)
  map_one' := by simp [Algebra.TensorProduct.one_def, evalPolyFreeBilin]
  map_mul' x y := by
    induction x using TensorProduct.inductionOn with
    | tmul p₁ u₁ =>
      induction y using TensorProduct.inductionOn with
      | tmul p₂ u₂ =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.lift.tmul,
          evalPolyFreeBilin, LinearMap.mk₂_apply, map_mul, smul_mul_smul_comm]
      | add _ _ hy₁ hy₂ => simp only [mul_add, map_add, hy₁, hy₂]
    | add _ _ hx₁ hx₂ => simp only [add_mul, map_add, hx₁, hx₂]
  map_zero' := map_zero _; map_add' := map_add _
  commutes' q := by
    simp [Algebra.TensorProduct.algebraMap_apply, evalPolyFreeBilin,
      Polynomial.algebraMap_eq, IsScalarTower.algebraMap_apply ℚ ℝ ℍ, Algebra.smul_def]

end QuaternionEvaluation
end Papers.arxiv_2606_12833
end

@[expose] public section
namespace Papers.arxiv_2606_12833
section QuaternionEvaluation

@[simp]
theorem evalPolyFree_tmul (lam : ℝ) (X Y : ℍ) (p : Polynomial ℚ) (u : FreeAlgebra ℚ (Fin 2)) :
    evalPolyFree lam X Y (p ⊗ₜ[ℚ] u) =
      (Polynomial.aeval lam p) • FreeAlgebra.lift ℚ ![X, Y] u := by
  simp [evalPolyFree, evalPolyFreeBilin]

/-- The degree-`r` homogeneous Lie-polynomial term `ℒ_r(X, Y; λ)` in the SLERP BCH expansion. -/
noncomputable def evalSlerpLieHomog (r : ℕ) (lam : ℝ) (X Y : ℍ) : ℍ :=
  evalPolyFree lam X Y (slerpFreeHomog r)

theorem evalSlerpLieHomog_eq_coeff (r : ℕ) (lam : ℝ) (X Y : ℍ) :
    evalSlerpLieHomog r lam X Y =
      PowerSeries.coeff r
        (formalBchSlerpScalar lam (PowerSeries.X * PowerSeries.C X)
          (PowerSeries.X * PowerSeries.C Y)) := by
  have hev : ∀ i : Fin 2, evalPolyFree lam X Y ((1 : Polynomial ℚ) ⊗ₜ[ℚ] FreeAlgebra.ι ℚ i) =
      ![X, Y] i := fun i ↦ by simp [evalPolyFree_tmul]
  have harg2 : PowerSeries.map (evalPolyFree lam X Y).toRingHom
        (formalBch (-(PowerSeries.X * PowerSeries.C ((1 : Polynomial ℚ) ⊗ₜ[ℚ] freeGen0)))
          (PowerSeries.X * PowerSeries.C ((1 : Polynomial ℚ) ⊗ₜ[ℚ] freeGen1))) =
      formalBch (-(PowerSeries.X * PowerSeries.C X)) (PowerSeries.X * PowerSeries.C Y) := by
    dsimp only [freeGen0, freeGen1]; rw [map_formalBch, map_neg, map_X_mul_C, map_X_mul_C]; congr 2
    · exact congrArg (fun z ↦ PowerSeries.X * PowerSeries.C z) (hev 0)
    · exact congrArg PowerSeries.C (hev 1)
  rw [evalSlerpLieHomog, slerpFreeHomog]
  refine (PowerSeries.coeff_map (evalPolyFree lam X Y).toRingHom r slerpFreeSeries).symm.trans ?_
  rw [slerpFreeSeries, formalBchSlerpScalar_def, map_formalBch, map_X_mul_C]; congr 2
  · dsimp only [freeGen0]; simp
  · rw [map_mul, harg2]
    exact PowerSeries.ext fun n ↦ by
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_smul, Finset.sum_eq_single (0, n)]
      · simp only [PowerSeries.coeff_map, PowerSeries.coeff_zero_C]
        change evalPolyFree lam X Y (Polynomial.X ⊗ₜ[ℚ] 1) * _ = _
        rw [evalPolyFree_tmul, Polynomial.aeval_X, map_one, smul_mul_assoc, one_mul]
      · intro p hp hp0
        have hp1 : p.1 ≠ 0 :=
          fun h ↦ hp0 (Prod.ext h (by have := Finset.mem_antidiagonal.mp hp; omega))
        simp [PowerSeries.coeff_C, hp1]
      · simp

@[simp] theorem evalSlerpLieHomog_zero (lam : ℝ) (X Y : ℍ) : evalSlerpLieHomog 0 lam X Y = 0 := by
  rw [evalSlerpLieHomog_eq_coeff, coeff_zero_formalBchSlerpScalar_X_C]

@[simp] theorem evalSlerpLieHomog_one (lam : ℝ) (X Y : ℍ) :
    evalSlerpLieHomog 1 lam X Y = (1 - lam) • X + lam • Y := by
  rw [evalSlerpLieHomog_eq_coeff, coeff_one_formalBchSlerpScalar_X_C]

@[simp] theorem evalSlerpLieHomog_two (lam : ℝ) (X Y : ℍ) : evalSlerpLieHomog 2 lam X Y = 0 := by
  rw [evalSlerpLieHomog_eq_coeff, coeff_two_formalBchSlerpScalar_X_C]

@[simp] theorem evalSlerpLieHomog_three (lam : ℝ) (X Y : ℍ) :
    evalSlerpLieHomog 3 lam X Y = (lam * (1 - lam) / 12) • qComm (Y - X) (qComm X Y) := by
  rw [evalSlerpLieHomog_eq_coeff, coeff_three_formalBchSlerpScalar_X_C]

private noncomputable def scaleQSeries (t : ℝ) : PowerSeries ℍ →+* PowerSeries ℍ where
  toFun F := PowerSeries.mk fun n ↦ (t ^ n) • PowerSeries.coeff n F
  map_one' := PowerSeries.ext fun n ↦ by rcases n with _ | n <;> simp
  map_mul' F G := PowerSeries.ext fun n ↦ by
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun p hp ↦ by
      rw [← Finset.mem_antidiagonal.mp hp, pow_add, smul_mul_smul_comm]
  map_zero' := PowerSeries.ext fun n ↦ by simp
  map_add' F G := PowerSeries.ext fun n ↦ by simp [smul_add]

private lemma scaleQSeries_seriesSum (t : ℝ) (c : ℕ → ℚ) (F : PowerSeries ℍ) :
    scaleQSeries t (PowerSeries.mk fun n ↦
      ∑ m ∈ Finset.range (n + 1), c m • PowerSeries.coeff n (F ^ m)) =
      PowerSeries.mk fun n ↦
        ∑ m ∈ Finset.range (n + 1), c m • PowerSeries.coeff n ((scaleQSeries t F) ^ m) :=
  PowerSeries.ext fun n ↦ by
    simp only [scaleQSeries, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      PowerSeries.coeff_mk, Finset.smul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [← show scaleQSeries t F = PowerSeries.mk fun n ↦ (t ^ n) • PowerSeries.coeff n F from rfl,
        ← map_pow (scaleQSeries t) F m, smul_comm]; simp [scaleQSeries]

private lemma scaleQSeries_formalBch (t : ℝ) (F G : PowerSeries ℍ) :
    scaleQSeries t (formalBch F G) = formalBch (scaleQSeries t F) (scaleQSeries t G) := by
  rw [formalBch_def, formalBch_def, formalLogOneAdd_def, formalLogOneAdd_def,
    scaleQSeries_seriesSum, map_sub, map_mul, map_one,
    formalExp_def, formalExp_def, formalExp_def, formalExp_def,
    scaleQSeries_seriesSum, scaleQSeries_seriesSum]

theorem evalSlerpLieHomog_smul (r : ℕ) (lam t : ℝ) (X Y : ℍ) :
    evalSlerpLieHomog r lam (t • X) (t • Y) = (t ^ r) • evalSlerpLieHomog r lam X Y := by
  rw [evalSlerpLieHomog_eq_coeff, evalSlerpLieHomog_eq_coeff]
  have hsc : ∀ A : ℍ, scaleQSeries t (PowerSeries.X * PowerSeries.C A) =
      PowerSeries.X * PowerSeries.C (t • A) := fun A ↦
    PowerSeries.ext fun n ↦ by rcases n with _ | _ | n <;> simp [scaleQSeries, PowerSeries.coeff_X]
  have hser := congrArg (PowerSeries.coeff r) (show scaleQSeries t
      (formalBchSlerpScalar lam (PowerSeries.X * PowerSeries.C X)
        (PowerSeries.X * PowerSeries.C Y)) =
      formalBchSlerpScalar lam (PowerSeries.X * PowerSeries.C (t • X))
        (PowerSeries.X * PowerSeries.C (t • Y)) by
    rw [formalBchSlerpScalar_def, formalBchSlerpScalar_def, scaleQSeries_formalBch, hsc X,
      show ∀ F : PowerSeries ℍ, scaleQSeries t (lam • F) = lam • scaleQSeries t F from fun F ↦
        PowerSeries.ext fun n ↦ by simp [scaleQSeries, smul_comm (t ^ n) lam],
      scaleQSeries_formalBch, map_neg, hsc X, hsc Y])
  simpa [scaleQSeries] using hser.symm

private noncomputable def taylorSeriesOf (f : ℝ → ℍ) : PowerSeries ℍ :=
  PowerSeries.mk fun n ↦ ((n ! : ℝ)⁻¹) • iteratedDeriv n f 0

private lemma taylorSeriesOf_mul {f g : ℝ → ℍ} (hf : ContDiffAt ℝ ⊤ f 0) (hg : ContDiffAt ℝ ⊤ g 0) :
    taylorSeriesOf (fun t ↦ f t * g t) = taylorSeriesOf f * taylorSeriesOf g := by
  apply PowerSeries.ext; intro n
  simp only [taylorSeriesOf, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ ((i ! : ℝ)⁻¹) • iteratedDeriv i f 0 * ((j ! : ℝ)⁻¹) • iteratedDeriv j g 0) n,
    iteratedDeriv_fun_mul (hf.of_le le_top) (hg.of_le le_top), Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hfac : ((n ! : ℝ)⁻¹) * (n.choose i : ℝ) = ((i ! : ℝ)⁻¹) * (((n - i)! : ℝ)⁻¹) := by
    have h1 : (n.choose i : ℝ) * (i ! : ℝ) * ((n - i)! : ℝ) = (n ! : ℝ) := by
      norm_cast
      exact Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    have hpos : (0 : ℝ) < (n.choose i : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    rw [← h1]; field_simp
  simp only [Algebra.smul_def]
  rw [← map_natCast (algebraMap ℝ ℍ), ← mul_assoc, ← mul_assoc, ← map_mul, hfac, map_mul,
    mul_assoc ((algebraMap ℝ ℍ) (i ! : ℝ)⁻¹),
    Algebra.commutes ((n - i)! : ℝ)⁻¹ (iteratedDeriv i f 0), ← mul_assoc, mul_assoc]

private lemma taylorSeriesOf_pow {f : ℝ → ℍ} (hf : ContDiffAt ℝ ⊤ f 0) (m : ℕ) :
    taylorSeriesOf (fun t ↦ (f t) ^ m) = (taylorSeriesOf f) ^ m := by
  induction m with
  | zero =>
    exact PowerSeries.ext fun n ↦ by
      rcases n with _ | n <;> simp [taylorSeriesOf, iteratedDeriv_const]
  | succ m ih => simpa [pow_succ'] using (taylorSeriesOf_mul hf (hf.pow m)).trans (by rw [ih])

private lemma iteratedDeriv_eq_zero_of_norm_le_pow {R : ℝ → ℍ} {n : ℕ} {C : ℝ}
    (hR : ContDiffAt ℝ (n + 1) R 0) (hbound : ∀ᶠ t in 𝓝 (0 : ℝ), ‖R t‖ ≤ C * |t| ^ (n + 1)) :
    iteratedDeriv n R 0 = 0 := by
  have hstrong : ∀ k ≤ n, iteratedDeriv k R 0 = 0 := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hkn; rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · have h0 := hbound.self_of_nhds
        simp only [abs_zero, zero_pow (Nat.succ_ne_zero n), mul_zero] at h0
        simpa [iteratedDeriv_zero] using norm_le_zero_iff.mp h0
      · obtain ⟨U, hU_nhds, hU_cd⟩ := (hR.of_le (WithTop.coe_le_coe.mpr
          (ENat.natCast_le_natCast.mpr (Nat.add_le_add_right hkn 1)))).contDiffOn le_rfl (by simp)
        obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp
          (Filter.inter_mem hU_nhds hbound)
        have hcd_ball : ContDiffOn ℝ (k + 1) R (Metric.ball 0 δ) :=
          hU_cd.mono fun _ hy ↦ (hδ_sub hy).1
        have hball_Icc : Set.Icc 0 (δ / 2) ⊆ Metric.ball (0 : ℝ) δ := fun _ hy ↦ by
          rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hy.1]
          linarith [hy.2]
        have hcd_Icc : ContDiffOn ℝ (k + 1) R (Set.Icc 0 (δ / 2)) := hcd_ball.mono hball_Icc
        obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
          ((hcd_Icc.continuousOn_iteratedDerivWithin le_rfl
            (uniqueDiffOn_Icc (half_pos hδ_pos))).norm)
        set K : ℝ := |C| + |M₀| / (k ! : ℝ) + 1; have hK_pos : 0 < K := by positivity
        set t : ℝ := min (δ / 4) (min (1 / 2) (((k ! : ℝ)⁻¹ * ‖iteratedDeriv k R 0‖) / (2 * K)))
        by_contra hne
        have hnorm_pos : 0 < ‖iteratedDeriv k R 0‖ := norm_pos_iff.mpr hne
        have ht_pos : 0 < t := by positivity
        have ht_lt_δ2 : t < δ / 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
        have ht_lt_one : t < 1 :=
          lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
        have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Icc 0 (δ / 2) := Set.Icc_subset_Icc_right ht_lt_δ2.le
        have hy_cd : ∀ y ∈ Set.Icc (0 : ℝ) t, ContDiffAt ℝ (k + 1) R y := fun y hy ↦
          hcd_ball.contDiffAt (Metric.isOpen_ball.mem_nhds (hball_Icc (hsub hy)))
        have htay : taylorWithinEval R k (Set.Icc 0 t) 0 t =
            ((k ! : ℝ)⁻¹ * t ^ k) • iteratedDeriv k R 0 := by
          rw [taylor_within_apply, Finset.sum_eq_single k]
          · simp [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ht_pos)
              ((hy_cd 0 (Set.left_mem_Icc.mpr ht_pos.le)).of_le le_self_add)
              (Set.left_mem_Icc.mpr ht_pos.le)]
          · intro j hj hjk
            have hjk' : j < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjk
            rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ht_pos)
              ((hy_cd 0 (Set.left_mem_Icc.mpr ht_pos.le)).of_le
                ((Nat.cast_le.mpr hjk'.le).trans le_self_add))
              (Set.left_mem_Icc.mpr ht_pos.le), ih j hjk' (by omega), smul_zero]
          · exact fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) h
        have hrem := taylor_mean_remainder_bound (hcd_Icc.mono hsub)
          (Set.right_mem_Icc.mpr ht_pos.le) fun y hy ↦ by
            rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ht_pos) (hy_cd y hy) hy,
              ← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (half_pos hδ_pos))
                (hy_cd y hy) (hsub hy)]
            exact (le_abs_self _).trans (hM₀ y (hsub hy))
        have hRt : ‖R t‖ ≤ |C| * t ^ (n + 1) := by
          have h : ‖R t‖ ≤ C * |t| ^ (n + 1) :=
            (hδ_sub (hball_Icc (hsub (Set.right_mem_Icc.mpr ht_pos.le)))).2
          rw [abs_of_pos ht_pos] at h; exact h.trans (by gcongr; exact le_abs_self C)
        rw [sub_zero, htay] at hrem
        have h1 : ((k ! : ℝ)⁻¹ * t ^ k) * ‖iteratedDeriv k R 0‖ ≤
            ‖R t‖ + ‖R t - ((k ! : ℝ)⁻¹ * t ^ k) • iteratedDeriv k R 0‖ := by
          simpa [norm_sub_rev, norm_smul, Real.norm_of_nonneg (by positivity :
            0 ≤ (k ! : ℝ)⁻¹ * t ^ k)] using
            norm_add_le (R t) (((k ! : ℝ)⁻¹ * t ^ k) • iteratedDeriv k R 0 - R t)
        have hpow_le : t ^ (n + 1) ≤ t ^ (k + 1) :=
          pow_le_pow_of_le_one ht_pos.le ht_lt_one.le (Nat.add_le_add_right hkn 1)
        have htri : (k ! : ℝ)⁻¹ * ‖iteratedDeriv k R 0‖ ≤ K * t := by
          refine le_of_mul_le_mul_right ?_ (pow_pos ht_pos k)
          have hdiv : M₀ * t ^ (k + 1) / (k ! : ℝ) ≤ (|M₀| / (k ! : ℝ)) * t ^ (k + 1) := by
            rw [← div_mul_eq_mul_div]; gcongr; exact le_abs_self M₀
          have hC_le : |C| * t ^ (n + 1) ≤ |C| * t ^ (k + 1) := by gcongr
          have : ((k ! : ℝ)⁻¹ * t ^ k) * ‖iteratedDeriv k R 0‖ ≤ K * t ^ (k + 1) := by
            dsimp only [K]; nlinarith [pow_pos ht_pos (k + 1)]
          rw [pow_succ', ← mul_assoc, mul_right_comm] at this; exact this
        have hhalf : K * t ≤ ((k ! : ℝ)⁻¹ * ‖iteratedDeriv k R 0‖) / 2 := by
          have := mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _) :
            t ≤ ((k ! : ℝ)⁻¹ * ‖iteratedDeriv k R 0‖) / (2 * K)) hK_pos.le
          have h2K : K * (((k ! : ℝ)⁻¹ * ‖iteratedDeriv k R 0‖) / (2 * K)) =
              ((k ! : ℝ)⁻¹ * ‖iteratedDeriv k R 0‖) / 2 := by field_simp [hK_pos.ne']
          linarith
        linarith [show (0 : ℝ) < (k ! : ℝ)⁻¹ * ‖iteratedDeriv k R 0‖ by positivity]
  exact hstrong n le_rfl

private lemma taylorSeriesOf_poly_tail {f g : ℝ → ℍ} (hf : ContDiffAt ℝ ⊤ f 0) (hf0 : f 0 = 0)
    (hg : ContDiffAt ℝ ⊤ g 0) (a : ℕ → ℝ) (ha : ∀ k, |a k| ≤ 1) (n : ℕ)
    (hdiff : ∀ t, ‖f t‖ ≤ 1 / 2 → g t - ∑ m ∈ Finset.range (n + 1), a m • (f t) ^ m =
      ∑' k : ℕ, a (k + (n + 1)) • (f t) ^ (k + (n + 1))) :
    PowerSeries.coeff n (taylorSeriesOf g) =
      ∑ m ∈ Finset.range (n + 1), a m • PowerSeries.coeff n ((taylorSeriesOf f) ^ m) := by
  let P : ℝ → ℍ := fun t ↦ ∑ m ∈ Finset.range (n + 1), a m • (f t) ^ m
  have hP_cd : ContDiffAt ℝ ⊤ P 0 := ContDiffAt.sum fun m _ ↦ (hf.pow m).const_smul (a m)
  obtain ⟨L, hL⟩ := (hf.differentiableAt (by simp)).isBigO_sub.bound
  have hhalf : ∀ᶠ t in 𝓝 (0 : ℝ), ‖f t‖ < 1 / 2 :=
    hf.continuousAt.norm.eventually_lt continuousAt_const (by rw [hf0, norm_zero]; norm_num)
  have heq : iteratedDeriv n g 0 = iteratedDeriv n P 0 :=
    sub_eq_zero.mp ((iteratedDeriv_fun_sub (hg.of_le le_top) (hP_cd.of_le le_top)).symm.trans
      (iteratedDeriv_eq_zero_of_norm_le_pow ((hg.sub hP_cd).of_le le_top)
        (C := 2 * L ^ (n + 1)) (by
          filter_upwards [hL, hhalf] with t ht ht1
          rw [sub_zero, hf0, sub_zero, Real.norm_eq_abs] at ht; rw [hdiff t ht1.le]
          have hgeom : Summable fun k : ℕ ↦ ‖f t‖ ^ (n + 1) * (1 / 2 : ℝ) ^ k :=
            (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
          have hterm : ∀ k : ℕ, ‖a (k + (n + 1)) • (f t) ^ (k + (n + 1))‖ ≤
              ‖f t‖ ^ (n + 1) * (1 / 2 : ℝ) ^ k := fun k ↦ by
            rw [norm_smul, Real.norm_eq_abs, norm_pow, pow_add, mul_comm (‖f t‖ ^ k)]
            exact (mul_le_mul_of_nonneg_right (ha _) (by positivity)).trans
              (by rw [one_mul]; gcongr)
          have hsum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hgeom
          calc ‖∑' k : ℕ, a (k + (n + 1)) • (f t) ^ (k + (n + 1))‖
              ≤ ∑' k : ℕ, ‖f t‖ ^ (n + 1) * (1 / 2 : ℝ) ^ k :=
                (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum hterm hgeom)
            _ = 2 * ‖f t‖ ^ (n + 1) := by
                rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
            _ ≤ (2 * L ^ (n + 1)) * |t| ^ (n + 1) := by
                have : ‖f t‖ ^ (n + 1) ≤ (L * |t|) ^ (n + 1) := by gcongr
                rw [mul_pow] at this; linarith)))
  simp only [taylorSeriesOf, PowerSeries.coeff_mk, heq, P,
    iteratedDeriv_fun_sum fun m _ ↦ ((hf.pow m).const_smul (a m)).of_le le_top, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [iteratedDeriv_fun_const_smul_field, smul_smul, mul_comm ((n ! : ℝ)⁻¹), ← smul_smul]; congr 1
  simpa [taylorSeriesOf] using congrArg (PowerSeries.coeff n) (taylorSeriesOf_pow hf m)

private lemma taylorSeriesOf_exp {f : ℝ → ℍ} (hf : ContDiffAt ℝ ⊤ f 0) (hf0 : f 0 = 0) :
    taylorSeriesOf (fun t ↦ NormedSpace.exp (f t)) = formalExp (taylorSeriesOf f) := by
  have hexp_cd : ContDiffAt ℝ ⊤ (fun t ↦ NormedSpace.exp (f t)) 0 :=
    (NormedSpace.exp_analytic (f 0)).contDiffAt.comp 0 hf
  apply PowerSeries.ext; intro n
  rw [taylorSeriesOf_poly_tail hf hf0 hexp_cd (fun k : ℕ ↦ ((k ! : ℝ)⁻¹)) (fun k ↦ by
      rw [abs_of_pos (by positivity)]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos k)) n (fun t _ ↦ by
        rw [congrFun (NormedSpace.exp_eq_tsum ℝ) (f t),
          ← (NormedSpace.expSeries_summable' (𝕂 := ℝ) (f t)).sum_add_tsum_nat_add (n + 1),
          add_sub_cancel_left]), coeff_formalExp]
  exact Finset.sum_congr rfl fun m _ ↦ by
    simp [Algebra.smul_def, IsScalarTower.algebraMap_apply ℚ ℝ ℍ]

private lemma taylorSeriesOf_log_one_add {f : ℝ → ℍ} (hf : AnalyticAt ℝ f 0) (hf0 : f 0 = 0) :
    taylorSeriesOf (fun t ↦ NormedSpace.log (1 + f t)) = formalLogOneAdd (taylorSeriesOf f) := by
  have hlog_ana : AnalyticAt ℝ (fun t ↦ NormedSpace.log (1 + f t)) 0 :=
    (NormedSpace.analyticAt_log_one (𝕂 := ℝ) (A := ℍ)).comp_of_eq
      (analyticAt_const.add hf) (by simp [hf0])
  let a : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ (k + 1) / (k : ℝ)
  apply PowerSeries.ext; intro n
  rw [taylorSeriesOf_poly_tail hf.contDiffAt hf0 hlog_ana.contDiffAt a (fun k ↦ by
    rcases k with _ | k
    · simp [a]
    · simp only [a, abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast]
      exact div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos k) (by positivity)) n
    (fun t ht1 ↦ by
      have hsum := NormedSpace.logSeries_summable_of_norm_lt_one (𝕂 := ℝ) (A := ℍ)
        (lt_of_le_of_lt ht1 (by norm_num) : ‖f t‖ < 1)
      have hlog_eq := congrFun (NormedSpace.log_eq_logSeries_sum ℝ) (1 + f t)
      simp only [FormalMultilinearSeries.sum, add_sub_cancel_left,
        NormedSpace.logSeries_apply_eq] at hlog_eq
      rw [hlog_eq, ← hsum.sum_add_tsum_nat_add (n + 1), add_sub_cancel_left]),
    coeff_formalLogOneAdd]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rcases m with _ | m <;> simp [a, Algebra.smul_def, IsScalarTower.algebraMap_apply ℚ ℝ ℍ]

private lemma taylorSeriesOf_bch {f g : ℝ → ℍ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    taylorSeriesOf (fun t ↦ bch (f t) (g t)) = formalBch (taylorSeriesOf f) (taylorSeriesOf g) := by
  have hexp_f := (NormedSpace.exp_analytic (f 0)).comp hf
  have hexp_g := (NormedSpace.exp_analytic (g 0)).comp hg
  let h : ℝ → ℍ := fun t ↦ NormedSpace.exp (f t) * NormedSpace.exp (g t)
  have hh_ana : AnalyticAt ℝ h 0 := hexp_f.mul hexp_g
  have hsub : taylorSeriesOf (fun t ↦ h t - 1) = taylorSeriesOf h - 1 := PowerSeries.ext fun n ↦ by
    rcases n with _ | n
    · simp [taylorSeriesOf, h]
    · have hd : iteratedDeriv (n + 1) (fun t ↦ h t + (-1 : ℍ)) 0 = iteratedDeriv (n + 1) h 0 := by
        rw [iteratedDeriv_fun_add (hh_ana.contDiffAt.of_le le_top)
          (contDiffAt_const (c := (-1 : ℍ)).of_le le_top), iteratedDeriv_const,
          ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (Nat.succ_ne_zero n)), add_zero]
      simp only [taylorSeriesOf, PowerSeries.coeff_mk, sub_eq_add_neg, map_add, map_neg,
        PowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (Nat.succ_ne_zero n)),
        neg_zero, add_zero, hd]
  rw [show (fun t ↦ bch (f t) (g t)) = fun t ↦ NormedSpace.log (1 + (h t - 1)) from
      funext fun t ↦ by rw [bch_def, add_sub_cancel],
    taylorSeriesOf_log_one_add (f := fun t ↦ h t - 1) (hh_ana.sub analyticAt_const)
      (by simp [h, hf0, hg0]), hsub,
    taylorSeriesOf_mul (f := fun t ↦ NormedSpace.exp (f t)) (g := fun t ↦ NormedSpace.exp (g t))
      hexp_f.contDiffAt hexp_g.contDiffAt,
    taylorSeriesOf_exp hf.contDiffAt hf0, taylorSeriesOf_exp hg.contDiffAt hg0, formalBch_def]

private lemma iteratedDeriv_bchSlerp_ray (r : ℕ) (lam : ℝ) (X Y : ℍ) :
    iteratedDeriv r (fun t : ℝ ↦ bchSlerp lam (t • X) (t • Y)) 0 =
      (r ! : ℝ) • evalSlerpLieHomog r lam X Y := by
  have hlin : ∀ A : ℍ, AnalyticAt ℝ (fun t : ℝ ↦ t • A) 0 :=
    fun _ ↦ analyticAt_id.smul analyticAt_const
  have hlamZ : AnalyticAt ℝ (fun t : ℝ ↦ lam • bch (-(t • X)) (t • Y)) 0 :=
    (analyticAt_const (v := lam)).smul
      (analyticAt_bch.comp_of_eq ((hlin X).neg.prod (hlin Y)) (by simp))
  have hts_id : ∀ A : ℍ, taylorSeriesOf (fun t : ℝ ↦ t • A) = PowerSeries.X * PowerSeries.C A :=
    fun A ↦ PowerSeries.ext fun n ↦ by
      simp only [taylorSeriesOf, PowerSeries.coeff_mk]; rcases n with _ | _ | n
      · simp
      · simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_C]
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const A).deriv
      · rw [iteratedDeriv_succ', show deriv (fun t : ℝ ↦ t • A) = fun _ ↦ A from
          funext fun t ↦ by simpa using ((hasDerivAt_id t).smul_const A).deriv]
        simp [iteratedDeriv_const, PowerSeries.coeff_X]
  have hser : taylorSeriesOf (fun t ↦ bchSlerp lam (t • X) (t • Y)) =
      formalBchSlerpScalar lam (PowerSeries.X * PowerSeries.C X)
        (PowerSeries.X * PowerSeries.C Y) := by
    change taylorSeriesOf (fun t ↦ bch (t • X) (lam • bch (-(t • X)) (t • Y))) = _
    rw [taylorSeriesOf_bch (hlin X) hlamZ (zero_smul _ _) (by simp [bch_def]),
      show taylorSeriesOf (fun t : ℝ ↦ lam • bch (-(t • X)) (t • Y)) =
        lam • taylorSeriesOf (fun t : ℝ ↦ bch (-(t • X)) (t • Y)) from PowerSeries.ext fun n ↦ by
          simp [taylorSeriesOf, iteratedDeriv_fun_const_smul_field, smul_comm ((n ! : ℝ)⁻¹) lam],
      taylorSeriesOf_bch (f := fun t : ℝ ↦ -(t • X)) (g := fun t : ℝ ↦ t • Y)
        (hlin X).neg (hlin Y) (by simp) (zero_smul _ _),
      show taylorSeriesOf (fun t : ℝ ↦ -(t • X)) = -(PowerSeries.X * PowerSeries.C X) by
        rw [← hts_id X]
        exact PowerSeries.ext fun n ↦ by simp [taylorSeriesOf, iteratedDeriv_fun_neg],
      hts_id X, hts_id Y, formalBchSlerpScalar_def]
  have hc := congrArg (PowerSeries.coeff r) hser
  simp only [taylorSeriesOf, PowerSeries.coeff_mk, ← evalSlerpLieHomog_eq_coeff] at hc
  simpa [smul_smul, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)] using
    congrArg ((r ! : ℝ) • ·) hc

/-- **Uniform analytic remainder bound (`\label{lem:q_formal_structure}`)**: for every `M ≥ 1` and
`B ≥ 0`, there exist `C ≥ 0` and `δ > 0` such that for all `lam` with `|lam| ≤ B` and all `X, Y : ℍ`
with `‖X‖ < δ` and `‖Y‖ < δ`,
`‖bchSlerp lam X Y - ((1 - lam) • X + lam • Y + ∑ r ∈ Finset.Icc 3 M, evalSlerpLieHomog r lam X Y)‖`
is bounded by `C * (‖X‖ + ‖Y‖) ^ (M + 1)`. -/
theorem exists_bchSlerp_formal_expansion_bound {M : ℕ} (hM : 1 ≤ M) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C ≥ 0, ∃ δ > 0,
      ∀ lam : ℝ, |lam| ≤ B → ∀ X Y : ℍ, ‖X‖ < δ → ‖Y‖ < δ →
        ‖bchSlerp lam X Y -
          ((1 - lam) • X + lam • Y + ∑ r ∈ Finset.Icc 3 M, evalSlerpLieHomog r lam X Y)‖ ≤
          C * (‖X‖ + ‖Y‖) ^ (M + 1) := by
  let Φ : ℝ × (ℍ × ℍ) → ℍ := fun q ↦ bchSlerp q.1 q.2.1 q.2.2
  obtain ⟨W₁, W₂, hW₁, hW₂, hIcc_W₁, h0_W₂, hW_sub⟩ := generalized_tube_lemma isCompact_Icc
    isCompact_singleton (isOpen_iff_mem_nhds.mpr fun _ (hq : AnalyticAt ℝ Φ _) ↦
      hq.eventually_analyticAt) fun q hq ↦ by
        rw [show q = (q.1, (0, 0)) from Prod.ext rfl (Set.mem_singleton_iff.mp hq.2)]
        exact analyticAt_bchSlerp q.1
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hW₂.mem_nhds (Set.singleton_subset_iff.mp h0_W₂))
  let K_box : Set (ℝ × (ℍ × ℍ)) := Set.Icc (-B) B ×ˢ Metric.closedBall (0 : ℍ × ℍ) δ
  have hK_sub := Set.prod_mono hIcc_W₁ hδ_sub; have hW_open : IsOpen (W₁ ×ˢ W₂) := hW₁.prod hW₂
  have hΦ_cd : ContDiffOn ℝ (M + 1) Φ _ := fun _ hq ↦ (hW_sub hq).contDiffAt.contDiffWithinAt
  obtain ⟨C₀, hC₀⟩ := (isCompact_Icc.prod (isCompact_closedBall 0 δ)).exists_bound_of_continuousOn
    ((Continuous.comp_continuousOn continuous_norm
      (hΦ_cd.continuousOn_iteratedFDerivWithin le_rfl hW_open.uniqueDiffOn)).mono hK_sub)
  have hC₀_nonneg : 0 ≤ C₀ := (norm_nonneg _).trans
    (hC₀ (0, (0, 0)) ⟨⟨neg_nonpos.mpr hB, hB⟩, Metric.mem_closedBall_self hδ_pos.le⟩)
  refine ⟨C₀ / (M ! : ℝ), by positivity, δ, hδ_pos, fun lam hlam X Y hX hY ↦ ?_⟩
  let f : ℝ → ℍ := fun t ↦ bchSlerp lam (t • X) (t • Y); let p₀ : ℝ × (ℍ × ℍ) := (lam, (0, 0))
  let g : ℝ →L[ℝ] ℝ × (ℍ × ℍ) := ContinuousLinearMap.toSpanSingleton ℝ (0, (X, Y))
  have hg_norm : ‖g‖ ≤ ‖X‖ + ‖Y‖ := (ContinuousLinearMap.norm_toSpanSingleton _).le.trans (by
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg Y)) (le_add_of_nonneg_left (norm_nonneg X)))
  have hpt0 : ∀ t : ℝ, (fun s : ℝ ↦ (lam, (s • X, s • Y))) t = p₀ + g t := fun t ↦ by
    ext <;> simp [p₀, g, ContinuousLinearMap.toSpanSingleton_apply]
  have hray_box : ∀ t ∈ Set.Icc (0 : ℝ) 1, p₀ + g t ∈ K_box := fun t ht ↦ by
    rw [← hpt0 t]; refine ⟨abs_le.mp hlam, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, norm_smul, norm_smul,
      Real.norm_of_nonneg ht.1, ← mul_max_of_nonneg _ _ ht.1]
    exact (mul_le_of_le_one_left (by positivity) ht.2).trans (le_of_lt (max_lt hX hY))
  have hf_ana : ∀ t ∈ Set.Icc (0 : ℝ) 1, AnalyticAt ℝ f t := fun t ht ↦
    (hW_sub (hK_sub (hray_box t ht))).comp_of_eq (analyticAt_const.prod
      ((analyticAt_id.smul analyticAt_const).prod (analyticAt_id.smul analyticAt_const))) (hpt0 t)
  have htay : taylorWithinEval f M (Set.Icc 0 1) 0 1 =
      (1 - lam) • X + lam • Y + ∑ r ∈ Finset.Icc 3 M, evalSlerpLieHomog r lam X Y := by
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.mpr zero_le_one
    rw [taylor_within_apply, Finset.sum_congr rfl fun k _ ↦ by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
        (hf_ana 0 h0).contDiffAt h0, iteratedDeriv_bchSlerp_ray k lam X Y, sub_zero,
        one_pow, mul_one, smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_smul]]
    rcases eq_or_lt_of_le hM with rfl | hM2
    · simp [Finset.sum_range_succ]
    · have hrange : Finset.range (M + 1) = insert 0 (insert 1 (insert 2 (Finset.Icc 3 M))) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        Finset.sum_insert (by simp), evalSlerpLieHomog_zero, evalSlerpLieHomog_one,
        evalSlerpLieHomog_two, zero_add, zero_add]
  let s_shift := (fun q ↦ p₀ + q) ⁻¹' (W₁ ×ˢ W₂); let ψ : ℝ × (ℍ × ℍ) → ℍ := fun q ↦ Φ (p₀ + q)
  have hs_open : IsOpen s_shift := hW_open.preimage (continuous_const.add continuous_id)
  have hshift_fd : ∀ (k : ℕ) (x : ℝ × (ℍ × ℍ)), x ∈ s_shift →
      iteratedFDeriv ℝ k ψ x = iteratedFDeriv ℝ k Φ (p₀ + x) := fun k ↦ by
    induction k with
    | zero => intro _ _; exact ContinuousMultilinearMap.ext fun _ ↦ by simp [ψ]
    | succ k ih =>
      intro x hx
      rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left]
      simp only [Function.comp_apply]
      rw [(Filter.eventuallyEq_of_mem (hs_open.mem_nhds hx) fun y hy ↦ ih y hy).fderiv_eq]
      change (continuousMultilinearCurryLeftEquiv ℝ (fun _ ↦ ℝ × (ℍ × ℍ)) ℍ).symm
        (fderiv ℝ ((iteratedFDeriv ℝ k Φ) ∘ fun q ↦ p₀ + q) x) = _
      rw [fderiv_comp x (((hW_sub hx).contDiffAt (n := ω)).differentiableAt_iteratedFDeriv
        (by simp)) ((differentiableAt_const p₀).add differentiableAt_id),
        show fderiv ℝ (fun q ↦ p₀ + q) x = ContinuousLinearMap.id ℝ _ by
          simpa using ((hasFDerivAt_id x).const_add p₀).fderiv, ContinuousLinearMap.comp_id]
  have hrem := taylor_mean_remainder_bound (C := C₀ * (‖X‖ + ‖Y‖) ^ (M + 1))
    (fun t ht ↦ (hf_ana t ht).contDiffAt.contDiffWithinAt) (Set.right_mem_Icc.mpr zero_le_one)
    fun t ht ↦ by
      have hgt_mem : g t ∈ s_shift := hK_sub (hray_box t ht)
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
        (hf_ana t ht).contDiffAt ht, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv,
        show f = ψ ∘ g from funext fun _ ↦ by
          simp [f, ψ, Φ, p₀, g, ContinuousLinearMap.toSpanSingleton_apply],
        ← iteratedFDerivWithin_of_isOpen (M + 1) (hs_open.preimage g.continuous) hgt_mem,
        g.iteratedFDerivWithin_comp_right (show ContDiffOn ℝ (M + 1) ψ s_shift from fun q hq ↦
          ((hW_sub hq).contDiffAt.comp q (contDiffAt_const.add contDiffAt_id)).contDiffWithinAt)
          hs_open.uniqueDiffOn (hs_open.preimage g.continuous).uniqueDiffOn hgt_mem le_rfl,
        iteratedFDerivWithin_of_isOpen (M + 1) hs_open hgt_mem, hshift_fd (M + 1) (g t) hgt_mem]
      refine le_trans (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) ?_
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; gcongr
      rw [← iteratedFDerivWithin_of_isOpen (M + 1) hW_open hgt_mem]
      exact (le_abs_self _).trans (hC₀ (p₀ + g t) (hray_box t ht))
  rw [htay, sub_zero, one_pow, mul_one, ← div_mul_eq_mul_div] at hrem; simpa [f] using hrem

end QuaternionEvaluation

end Papers.arxiv_2606_12833
