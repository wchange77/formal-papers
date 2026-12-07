

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Terry Lyons, Andrew D. McLeod, "Higher
   Order Lipschitz Sandwich Theorems", arXiv:2404.06849, https://arxiv.org/abs/2404.06849.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyConvex.Completion
public import PaperLib.LinearAlgebra.PiTensorProduct.Submultiplicativity
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Analysis.Normed.Module.PiTensorProduct.ProjectiveSeminorm

import TauCeti.Analysis.Normed.Module.PiTensorProduct.Projective.Seminorm
import TauCeti.Analysis.Normed.Module.TensorProduct.InjectiveSeminorm
import TauCeti.LinearAlgebra.TensorPower.Basic

/-!
# Admissible Norms on Tensor Powers of Normed Spaces

This module formalizes admissible tensor-power norms on homogeneous tensor powers `⨂[ℝ]^n V` of an
arbitrary real normed space `V` without finite-dimensionality or completeness hypotheses, following
Section 2 of `arxiv-2404.06849` (originating in Schatten and Ryan). A tensor-power norm family is
represented as `ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)` with degree-`n` carrier `(ν n).Pre`
(`Seminorm.Pre`), avoiding typeclass diamonds with Mathlib's projective seminorm on `⨂[ℝ] i, E i`.

## Main declarations

- `TensorPower.dualMul`: algebraic tensor product `φ ⊗ σ : Module.Dual R (⨂[R]^(n + m) M)` of dual
  functionals on `⨂[R]^n M` and `⨂[R]^m M`, with `dualMul_mulEquiv_tmul`, `dualMul_gMul`, and
  `dualMul_tprod_append`.
- `TensorPower.IsAdmissibleNorm`: predicate for admissible tensor-power norm families `ν`, together
  with `levelZeroLinearIsometryEquiv`, `levelOneLinearIsometryEquiv`, `reindexLinearIsometryEquiv`,
  and `castLinearIsometryEquiv`.
- `StrongDual.tensorPowerMul`, `TensorPower.IsAdmissibleNorm.mul_eq`,
  `StrongDual.norm_tensorPowerMul`, `TensorPower.IsAdmissibleNorm.tprod_eq`,
  `TensorPower.IsAdmissibleNorm.tprodPow_eq`: bundled continuous dual tensor multiplication across
  all degrees `n, m : ℕ` and Ryan's primal and dual multiplicativity equalities.
- `TensorPower.projectiveSeminorm`, `TensorPower.isAdmissibleNorm_projectiveSeminorm`: projective
  tensor-power norm and its admissibility.
- `TensorPower.injectiveSeminorm`, `TensorPower.injectiveSeminorm_eq_sSup_unit_sphere`,
  `TensorPower.isAdmissibleNorm_injectiveSeminorm`, `TensorPower.injectiveSeminorm_eq_zero_iff`:
  injective tensor-power norm, unit-sphere formula, admissibility, and definiteness.
- `TensorPower.IsAdmissibleNorm.injectiveSeminorm_le`,
  `TensorPower.IsAdmissibleNorm.le_projectiveSeminorm`, `TensorPower.IsAdmissibleNorm.eq_zero_iff`,
  `TensorPower.IsAdmissibleNorm.normedAddCommGroupPre`, `TensorPower.IsAdmissibleNorm.t0SpacePre`:
  Ryan's sandwich inequality `injectiveSeminorm ≤ ν ≤ projectiveSeminorm` and automatic
  definiteness.
- `TensorPower.innerBilin`, `TensorPower.hilbertSeminorm`,
  `TensorPower.isAdmissibleNorm_hilbertSeminorm`: tensor-power inner product and Hilbert tensor
  norm on any real inner product space, proved admissible without completeness assumptions.
- `TensorPower.not_isAdmissibleNorm_zero`, `TensorPower.not_isAdmissibleNorm_two_smul_ge_two`,
  `TensorPower.injective_lt_hilbert_lt_projective_euclideanSpace_fin_two`: negative witnesses and
  strict separation `1 < √2 < 2` on `⨂[ℝ]^2 (EuclideanSpace ℝ (Fin 2))`.

## Source correspondence

- `main.tex`, Section 2 (lines 842–1008):
  - `\label{admissible_tensor_norm}`, `\label{sym_group_iso}`, `\label{ten_prod_unit_norm}`,
    `\label{ten_prod_unit_dual_norm}`: `TensorPower.dualMul`, `TensorPower.IsAdmissibleNorm`,
    `StrongDual.tensorPowerMul`, `TensorPower.IsAdmissibleNorm.mul_eq`,
    `StrongDual.norm_tensorPowerMul`, `TensorPower.IsAdmissibleNorm.tprod_eq`,
    `TensorPower.IsAdmissibleNorm.tprodPow_eq`.
  - `\label{proj_ten_norm}`: `TensorPower.projectiveSeminorm`,
    `TensorPower.projectiveSeminorm_eq_iInf`, `TensorPower.isAdmissibleNorm_projectiveSeminorm`.
  - `\label{inj_ten_norm}`: `TensorPower.injectiveSeminorm`,
    `TensorPower.injectiveSeminorm_eq_sSup_unit_sphere`,
    `TensorPower.isAdmissibleNorm_injectiveSeminorm`, `TensorPower.injectiveSeminorm_eq_zero_iff`.
  - `\label{inj<norm<proj}`: `TensorPower.IsAdmissibleNorm.injectiveSeminorm_le`,
    `TensorPower.IsAdmissibleNorm.le_projectiveSeminorm`,
    `TensorPower.IsAdmissibleNorm.eq_zero_iff`.
  - `\label{V^n_inner_product}`: `TensorPower.innerBilin`, `TensorPower.innerBilin_tprod_tprod`,
    `TensorPower.hilbertSeminorm`, `TensorPower.isAdmissibleNorm_hilbertSeminorm`.
-/

@[expose] public section

open scoped TensorProduct InnerProductSpace

namespace Papers.arxiv_2404_06849

namespace TensorPower

/-! ### Algebraic dual tensor-power multiplication -/

section DualMul

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Algebraic tensor product `φ ⊗ σ` of linear functionals `φ : Module.Dual R (⨂[R]^n M)` and
`σ : Module.Dual R (⨂[R]^m M)`, viewed as a linear functional on `⨂[R]^(n + m) M` via
`TensorPower.mulEquiv`. -/
noncomputable def dualMul {n m : ℕ} (φ : Module.Dual R (⨂[R]^n M))
    (σ : Module.Dual R (⨂[R]^m M)) : Module.Dual R (⨂[R]^(n + m) M) :=
  (TensorProduct.dualDistrib R (⨂[R]^n M) (⨂[R]^m M) (φ ⊗ₜ[R] σ)).comp
    TensorPower.mulEquiv.symm.toLinearMap

/-- Definitional unfolding of `TensorPower.dualMul`. -/
theorem dualMul_def {n m : ℕ} (φ : Module.Dual R (⨂[R]^n M)) (σ : Module.Dual R (⨂[R]^m M)) :
    dualMul φ σ = (TensorProduct.dualDistrib R (⨂[R]^n M) (⨂[R]^m M) (φ ⊗ₜ[R] σ)).comp
      TensorPower.mulEquiv.symm.toLinearMap := rfl

/-- Evaluating `TensorPower.dualMul φ σ` on `TensorPower.mulEquiv (v ⊗ₜ w)` yields `φ v * σ w`. -/
@[simp, grind =]
theorem dualMul_mulEquiv_tmul {n m : ℕ} (φ : Module.Dual R (⨂[R]^n M))
    (σ : Module.Dual R (⨂[R]^m M)) (v : ⨂[R]^n M) (w : ⨂[R]^m M) :
    dualMul φ σ (TensorPower.mulEquiv (v ⊗ₜ[R] w)) = φ v * σ w := by
  simp [dualMul_def]

/-- Evaluating `TensorPower.dualMul φ σ` on `GradedMonoid.GMul.mul v w` yields `φ v * σ w`. -/
@[simp, grind =]
theorem dualMul_gMul {n m : ℕ} (φ : Module.Dual R (⨂[R]^n M))
    (σ : Module.Dual R (⨂[R]^m M)) (v : ⨂[R]^n M) (w : ⨂[R]^m M) :
    dualMul φ σ (GradedMonoid.GMul.mul (A := fun k ↦ ⨂[R]^k M) v w) = φ v * σ w := by
  rw [TensorPower.gMul_def, dualMul_mulEquiv_tmul]

/-- Evaluating `TensorPower.dualMul φ σ` on the pure tensor of `Fin.append a b` factors as the
product of `φ` and `σ` on the pure tensors of `a` and `b`. -/
@[simp, grind =]
theorem dualMul_tprod_append {n m : ℕ} (φ : Module.Dual R (⨂[R]^n M))
    (σ : Module.Dual R (⨂[R]^m M)) (a : Fin n → M) (b : Fin m → M) :
    dualMul φ σ (PiTensorProduct.tprod R (Fin.append a b)) =
      φ (PiTensorProduct.tprod R a) * σ (PiTensorProduct.tprod R b) := by
  rw [← TensorPower.tprod_mul_tprod, dualMul_gMul]

private lemma algebraicDualEval_gMul {n m : ℕ} (v : ⨂[R]^n M) (w : ⨂[R]^m M)
    (α : Fin n → Module.Dual R M) (β : Fin m → Module.Dual R M) :
    PiTensorProduct.algebraicDualEval
        (GradedMonoid.GMul.mul (A := fun k ↦ ⨂[R]^k M) v w) (Fin.append α β) =
      PiTensorProduct.algebraicDualEval v α * PiTensorProduct.algebraicDualEval w β := by
  rw [PiTensorProduct.algebraicDualEval_eq_dualDistrib_tprod,
    PiTensorProduct.algebraicDualEval_eq_dualDistrib_tprod,
    PiTensorProduct.algebraicDualEval_eq_dualDistrib_tprod, TensorPower.gMul_def]
  let lhs := (PiTensorProduct.dualDistrib (⨂ₜ[R] k, Fin.append α β k)).comp
    (TensorPower.mulEquiv (R := R) (M := M)).toLinearMap
  let rhs := TensorProduct.dualDistrib R (⨂[R]^n M) (⨂[R]^m M)
    (PiTensorProduct.dualDistrib (⨂ₜ[R] i, α i) ⊗ₜ[R] PiTensorProduct.dualDistrib (⨂ₜ[R] j, β j))
  suffices lhs = rhs from LinearMap.congr_fun this (v ⊗ₜ[R] w)
  apply TensorProduct.ext'; intro x y
  suffices (TensorProduct.mk R _ _).compr₂ lhs = (TensorProduct.mk R _ _).compr₂ rhs from
    LinearMap.congr_fun₂ this x y
  ext a b
  simp [lhs, rhs, ← TensorPower.gMul_def, TensorPower.tprod_mul_tprod, Fin.prod_univ_add]

private lemma dualMul_dualDistrib_tprod {n m : ℕ} (α : Fin n → Module.Dual R M)
    (β : Fin m → Module.Dual R M) (u : ⨂[R]^(n + m) M) :
    dualMul (PiTensorProduct.dualDistrib (⨂ₜ[R] i, α i))
        (PiTensorProduct.dualDistrib (⨂ₜ[R] j, β j)) u =
      PiTensorProduct.algebraicDualEval u (Fin.append α β) := by
  obtain ⟨z, rfl⟩ := TensorPower.mulEquiv.surjective u
  induction z using TensorProduct.inductionOn with
  | tmul v w =>
    rw [dualMul_mulEquiv_tmul, ← TensorPower.gMul_def, algebraicDualEval_gMul,
      PiTensorProduct.algebraicDualEval_eq_dualDistrib_tprod,
      PiTensorProduct.algebraicDualEval_eq_dualDistrib_tprod]
  | add x y hx hy => simp [map_add, hx, hy]

end DualMul

/-! ### Definition of admissible tensor-power norms and core linear isometry API -/

section AdmissibleDef

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A family of seminorms `ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)` on the homogeneous tensor powers of
a real normed space `V` is an **admissible tensor-power norm family** if `ν 0` and `ν 1` agree with
the norms on `ℝ` and `V`, `Equiv.Perm (Fin n)` acts isometrically via `PiTensorProduct.reindex`, and
both graded tensor multiplication and continuous dual tensor multiplication are submultiplicative
for `n, m ≥ 1`. -/
@[mk_iff]
structure IsAdmissibleNorm (ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)) : Prop where
  /-- Normalization on the degree-`0` tensor power `⨂[ℝ]^0 V ≃ₗ[ℝ] ℝ`. -/
  zero_eq : ∀ u : ⨂[ℝ]^0 V, ν 0 u = ‖PiTensorProduct.isEmptyEquiv (Fin 0) u‖
  /-- Normalization on the degree-`1` tensor power `⨂[ℝ]^1 V ≃ₗ[ℝ] V`. -/
  one_eq : ∀ u : ⨂[ℝ]^1 V, ν 1 u = ‖PiTensorProduct.subsingletonEquiv (0 : Fin 1) u‖
  /-- Isometric invariance under permutation of tensor factors. -/
  reindex_eq : ∀ (n : ℕ) (ρ : Equiv.Perm (Fin n)) (v : ⨂[ℝ]^n V),
    ν n (PiTensorProduct.reindex ℝ (fun _ ↦ V) ρ v) = ν n v
  /-- Submultiplicativity of graded tensor multiplication for degrees `n, m ≥ 1`. -/
  mul_le : ∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m → ∀ (v : ⨂[ℝ]^n V) (w : ⨂[ℝ]^m V),
    ν (n + m) (GradedMonoid.GMul.mul (A := fun k ↦ ⨂[ℝ]^k V) v w) ≤ ν n v * ν m w
  /-- Submultiplicativity of dual tensor multiplication for degrees `n, m ≥ 1`. -/
  dual_mul_le : ∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m →
    ∀ (φ : StrongDual ℝ (ν n).Pre) (σ : StrongDual ℝ (ν m).Pre) (u : ⨂[ℝ]^(n + m) V),
      |TensorPower.dualMul (φ.toLinearMap.comp (ν n).toPre.toLinearMap)
        (σ.toLinearMap.comp (ν m).toPre.toLinearMap) u| ≤ ‖φ‖ * ‖σ‖ * ν (n + m) u

namespace IsAdmissibleNorm

private lemma cast_eq {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)} {n m : ℕ} (h : n = m) (v : ⨂[ℝ]^n V) :
    ν m (TensorPower.cast ℝ V h v) = ν n v := by
  subst h; simp

/-- Linear isometry equivalence `(ν n).Pre ≃ₗᵢ[ℝ] (ν m).Pre` induced by `h : n = m`. -/
noncomputable def castLinearIsometryEquiv (ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)) {n m : ℕ}
    (h : n = m) : (ν n).Pre ≃ₗᵢ[ℝ] (ν m).Pre where
  toLinearEquiv := ((ν n).ofPre.trans (TensorPower.cast ℝ V h)).trans (ν m).toPre
  norm_map' x := by
    simp only [LinearEquiv.trans_apply, Seminorm.norm_toPre]
    rw [cast_eq h, Seminorm.ofPre_apply, ← Seminorm.Pre.norm_def]

/-- Evaluating `castLinearIsometryEquiv` on `(ν n).toPre v` applies `TensorPower.cast`. -/
@[simp, grind =]
theorem castLinearIsometryEquiv_toPre (ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)) {n m : ℕ} (h : n = m)
    (v : ⨂[ℝ]^n V) :
    castLinearIsometryEquiv ν h ((ν n).toPre v) = (ν m).toPre (TensorPower.cast ℝ V h v) := rfl

/-- Symmetry of `castLinearIsometryEquiv` reverses the index equality `h : n = m`. -/
@[simp, grind =]
theorem castLinearIsometryEquiv_symm (ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)) {n m : ℕ} (h : n = m) :
    (castLinearIsometryEquiv ν h).symm = castLinearIsometryEquiv ν h.symm := by
  refine LinearIsometryEquiv.ext fun x ↦ ?_
  obtain ⟨v, rfl⟩ := (ν m).toPre.surjective x
  apply (castLinearIsometryEquiv ν h).injective
  simp

section GivenAdmissible

variable {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)}

/-- Under an admissible norm family `ν`, `TensorPower.algebraMap₀ r` has degree-`0` norm `|r|`. -/
theorem algebraMap₀_norm (hν : IsAdmissibleNorm ν) (r : ℝ) :
    ν 0 (TensorPower.algebraMap₀ r) = |r| := by
  rw [hν.zero_eq, ← Real.norm_eq_abs]
  exact congrArg norm ((PiTensorProduct.isEmptyEquiv (Fin 0)).apply_symm_apply r)

/-- Under an admissible norm family `ν`, the graded identity `1 : ⨂[ℝ]^0 V` has norm `1`. -/
theorem gOne_norm (hν : IsAdmissibleNorm ν) :
    ν 0 (GradedMonoid.GOne.one (A := fun k ↦ ⨂[ℝ]^k V)) = 1 := by
  rw [← TensorPower.algebraMap₀_one, hν.algebraMap₀_norm, abs_one]

/-- Under an admissible norm family `ν`, a degree-`1` pure tensor `⨂ₜ[ℝ] i, a i` has norm `‖a 0‖`.
-/
theorem tprod_one_norm (hν : IsAdmissibleNorm ν) (a : Fin 1 → V) :
    ν 1 (PiTensorProduct.tprod ℝ a) = ‖a 0‖ := by
  rw [hν.one_eq, PiTensorProduct.subsingletonEquiv_apply_tprod]

/-- Under an admissible norm family `ν`, `TensorPower.tprodPow ℝ 1 x` has degree-`1` norm `‖x‖`. -/
theorem tprodPow_one_norm (hν : IsAdmissibleNorm ν) (x : V) :
    ν 1 (TensorPower.tprodPow ℝ 1 x) = ‖x‖ := by
  rw [TensorPower.tprodPow_def, hν.tprod_one_norm]

/-- Submultiplicativity of graded tensor multiplication across all degrees `n, m : ℕ`. -/
theorem mul_le_all (hν : IsAdmissibleNorm ν) (n m : ℕ) (v : ⨂[ℝ]^n V) (w : ⨂[ℝ]^m V) :
    ν (n + m) (GradedMonoid.GMul.mul (A := fun k ↦ ⨂[ℝ]^k V) v w) ≤ ν n v * ν m w := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨r, rfl⟩ := (TensorPower.algebraMap₀ (R := ℝ) (M := V)).surjective v
    rw [← cast_eq (zero_add m), TensorPower.algebraMap₀_mul, map_smul_eq_mul, Real.norm_eq_abs,
      hν.algebraMap₀_norm]
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · obtain ⟨r, rfl⟩ := (TensorPower.algebraMap₀ (R := ℝ) (M := V)).surjective w
      rw [← cast_eq (add_zero n), TensorPower.mul_algebraMap₀, map_smul_eq_mul, Real.norm_eq_abs,
        hν.algebraMap₀_norm, mul_comm]
    · exact hν.mul_le hn hm v w

/-- Dual submultiplicativity across all degrees `n, m : ℕ` (including `n = 0` and `m = 0`). -/
theorem dual_mul_le_all (hν : IsAdmissibleNorm ν) {n m : ℕ}
    (φ : StrongDual ℝ (ν n).Pre) (σ : StrongDual ℝ (ν m).Pre) (u : ⨂[ℝ]^(n + m) V) :
    |TensorPower.dualMul (φ.toLinearMap.comp (ν n).toPre.toLinearMap)
      (σ.toLinearMap.comp (ν m).toPre.toLinearMap) u| ≤ ‖φ‖ * ‖σ‖ * ν (n + m) u := by
  have h1 : ‖(ν 0).toPre (TensorPower.algebraMap₀ (M := V) (1 : ℝ))‖ = 1 := by
    rw [Seminorm.norm_toPre, hν.algebraMap₀_norm, abs_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · let w : ⨂[ℝ]^m V := TensorPower.cast ℝ V (zero_add m) u
    have hu : u = GradedMonoid.GMul.mul (A := fun k ↦ ⨂[ℝ]^k V)
        (TensorPower.algebraMap₀ (1 : ℝ)) w :=
      (TensorPower.cast ℝ V (zero_add m)).injective
        (by simpa only [w, one_smul] using (TensorPower.algebraMap₀_mul (1 : ℝ) w).symm)
    conv_lhs => rw [hu, TensorPower.dualMul_gMul, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, abs_mul]
    exact (mul_le_mul (Real.norm_eq_abs _ ▸ φ.le_opNorm _) (Real.norm_eq_abs _ ▸ σ.le_opNorm _)
      (abs_nonneg _) (mul_nonneg (norm_nonneg φ) (norm_nonneg _))).trans_eq
      (by rw [h1, Seminorm.norm_toPre, cast_eq (zero_add m)]; ring)
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · let v : ⨂[ℝ]^n V := TensorPower.cast ℝ V (add_zero n) u
      have hu : u = GradedMonoid.GMul.mul (A := fun k ↦ ⨂[ℝ]^k V)
          v (TensorPower.algebraMap₀ (1 : ℝ)) :=
        (TensorPower.cast ℝ V (add_zero n)).injective
          (by simpa only [v, one_smul] using (TensorPower.mul_algebraMap₀ (1 : ℝ) v).symm)
      conv_lhs => rw [hu, TensorPower.dualMul_gMul, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearEquiv.coe_coe, LinearEquiv.coe_coe, abs_mul]
      exact (mul_le_mul (Real.norm_eq_abs _ ▸ φ.le_opNorm _) (Real.norm_eq_abs _ ▸ σ.le_opNorm _)
        (abs_nonneg _) (mul_nonneg (norm_nonneg φ) (norm_nonneg _))).trans_eq
        (by rw [h1, Seminorm.norm_toPre, cast_eq (add_zero n)]; ring)
    · exact hν.dual_mul_le hn hm φ σ u

/-- Canonical linear isometry equivalence `(ν 0).Pre ≃ₗᵢ[ℝ] ℝ` induced by `hν.zero_eq`. -/
noncomputable def levelZeroLinearIsometryEquiv (hν : IsAdmissibleNorm ν) :
    (ν 0).Pre ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv := (ν 0).ofPre.trans (PiTensorProduct.isEmptyEquiv (Fin 0))
  norm_map' x := by
    simp only [LinearEquiv.trans_apply, Seminorm.ofPre_apply]
    rw [← hν.zero_eq, ← Seminorm.Pre.norm_def]

/-- Evaluating `levelZeroLinearIsometryEquiv` on `(ν 0).toPre u` applies `isEmptyEquiv (Fin 0)`. -/
@[simp, grind =]
theorem levelZeroLinearIsometryEquiv_toPre (hν : IsAdmissibleNorm ν) (u : ⨂[ℝ]^0 V) :
    hν.levelZeroLinearIsometryEquiv ((ν 0).toPre u) = PiTensorProduct.isEmptyEquiv (Fin 0) u := rfl

/-- Inverse of `levelZeroLinearIsometryEquiv` sends `r : ℝ` to `(ν 0).toPre (algebraMap₀ r)`. -/
@[simp, grind =]
theorem levelZeroLinearIsometryEquiv_symm_apply (hν : IsAdmissibleNorm ν) (r : ℝ) :
    hν.levelZeroLinearIsometryEquiv.symm r = (ν 0).toPre (TensorPower.algebraMap₀ r) := rfl

/-- Canonical linear isometry equivalence `(ν 1).Pre ≃ₗᵢ[ℝ] V` induced by `hν.one_eq`. -/
noncomputable def levelOneLinearIsometryEquiv (hν : IsAdmissibleNorm ν) :
    (ν 1).Pre ≃ₗᵢ[ℝ] V where
  toLinearEquiv := (ν 1).ofPre.trans (PiTensorProduct.subsingletonEquiv (0 : Fin 1))
  norm_map' x := by
    simp only [LinearEquiv.trans_apply, Seminorm.ofPre_apply]
    rw [← hν.one_eq, ← Seminorm.Pre.norm_def]

/-- Evaluating `levelOneLinearIsometryEquiv` on `(ν 1).toPre u` applies `subsingletonEquiv 0`. -/
@[simp, grind =]
theorem levelOneLinearIsometryEquiv_toPre (hν : IsAdmissibleNorm ν) (u : ⨂[ℝ]^1 V) :
    hν.levelOneLinearIsometryEquiv ((ν 1).toPre u) =
      PiTensorProduct.subsingletonEquiv (0 : Fin 1) u := rfl

/-- Inverse of `levelOneLinearIsometryEquiv` sends `x : V` to `(ν 1).toPre (tprodPow ℝ 1 x)`. -/
@[simp, grind =]
theorem levelOneLinearIsometryEquiv_symm_apply (hν : IsAdmissibleNorm ν) (x : V) :
    hν.levelOneLinearIsometryEquiv.symm x = (ν 1).toPre (TensorPower.tprodPow ℝ 1 x) := by
  change (ν 1).toPre ((PiTensorProduct.subsingletonEquiv (0 : Fin 1)).symm x) = _
  rw [PiTensorProduct.subsingletonEquiv_symm_apply', TensorPower.tprodPow_def]

/-- Permutation linear isometry equivalence `(ν n).Pre ≃ₗᵢ[ℝ] (ν n).Pre` induced by
`ρ : Equiv.Perm (Fin n)`. -/
noncomputable def reindexLinearIsometryEquiv (hν : IsAdmissibleNorm ν) (n : ℕ)
    (ρ : Equiv.Perm (Fin n)) : (ν n).Pre ≃ₗᵢ[ℝ] (ν n).Pre where
  toLinearEquiv :=
    ((ν n).ofPre.trans (PiTensorProduct.reindex ℝ (fun _ ↦ V) ρ)).trans (ν n).toPre
  norm_map' x := by
    simp only [LinearEquiv.trans_apply, Seminorm.norm_toPre, Seminorm.ofPre_apply]
    rw [hν.reindex_eq, ← Seminorm.Pre.norm_def]

/-- Evaluating `reindexLinearIsometryEquiv` on `(ν n).toPre v` applies `PiTensorProduct.reindex`. -/
@[simp, grind =]
theorem reindexLinearIsometryEquiv_toPre (hν : IsAdmissibleNorm ν) (n : ℕ)
    (ρ : Equiv.Perm (Fin n)) (v : ⨂[ℝ]^n V) :
    hν.reindexLinearIsometryEquiv n ρ ((ν n).toPre v) =
      (ν n).toPre (PiTensorProduct.reindex ℝ (fun _ ↦ V) ρ v) := rfl

/-- Symmetry of `reindexLinearIsometryEquiv` inverts the permutation `ρ`. -/
@[simp, grind =]
theorem reindexLinearIsometryEquiv_symm (hν : IsAdmissibleNorm ν) (n : ℕ)
    (ρ : Equiv.Perm (Fin n)) :
    (hν.reindexLinearIsometryEquiv n ρ).symm = hν.reindexLinearIsometryEquiv n ρ.symm := by
  refine LinearIsometryEquiv.ext fun x ↦ ?_
  obtain ⟨v, rfl⟩ := (ν n).toPre.surjective x
  apply (hν.reindexLinearIsometryEquiv n ρ).injective
  simp only [LinearIsometryEquiv.apply_symm_apply, reindexLinearIsometryEquiv_toPre]
  congr 1
  induction v using PiTensorProduct.induction_on with
  | smul_tprod r m =>
    simp only [map_smul, PiTensorProduct.reindex_tprod]
    congr 2; ext i; exact congrArg m (ρ.apply_symm_apply i).symm
  | add a b ha hb => rw [map_add, map_add, ← ha, ← hb]

end GivenAdmissible

end IsAdmissibleNorm

end AdmissibleDef

end TensorPower

/-! ### Bundled continuous dual tensor-power multiplication and Ryan's equalities -/

namespace StrongDual

section TensorPowerMul

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)}

/-- Bundled continuous dual tensor-power multiplication `φ ⊗ σ : StrongDual ℝ (ν (n + m)).Pre`
for any admissible tensor-power norm family `ν` and all degrees `n, m : ℕ`. -/
noncomputable def tensorPowerMul (hν : TensorPower.IsAdmissibleNorm ν) {n m : ℕ}
    (φ : StrongDual ℝ (ν n).Pre) (σ : StrongDual ℝ (ν m).Pre) :
    StrongDual ℝ (ν (n + m)).Pre :=
  ((TensorPower.dualMul (φ.toLinearMap.comp (ν n).toPre.toLinearMap)
      (σ.toLinearMap.comp (ν m).toPre.toLinearMap)).comp
    (ν (n + m)).ofPre.toLinearMap).mkContinuous (‖φ‖ * ‖σ‖) fun x ↦ by
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, Seminorm.ofPre_apply, Real.norm_eq_abs,
      Seminorm.Pre.norm_def]
    exact hν.dual_mul_le_all φ σ x.toCarrier

/-- Unfolding characterization of `StrongDual.tensorPowerMul` on `(ν (n + m)).toPre u`. -/
@[simp, grind =]
theorem tensorPowerMul_toPre (hν : TensorPower.IsAdmissibleNorm ν) {n m : ℕ}
    (φ : StrongDual ℝ (ν n).Pre) (σ : StrongDual ℝ (ν m).Pre) (u : ⨂[ℝ]^(n + m) V) :
    tensorPowerMul hν φ σ ((ν (n + m)).toPre u) =
      TensorPower.dualMul (φ.toLinearMap.comp (ν n).toPre.toLinearMap)
        (σ.toLinearMap.comp (ν m).toPre.toLinearMap) u := rfl

/-- Evaluating `StrongDual.tensorPowerMul hν φ σ` on the graded tensor product
`(ν (n + m)).toPre (GradedMonoid.GMul.mul v w)` yields `φ ((ν n).toPre v) * σ ((ν m).toPre w)`. -/
@[grind =]
theorem tensorPowerMul_toPre_gMul (hν : TensorPower.IsAdmissibleNorm ν) {n m : ℕ}
    (φ : StrongDual ℝ (ν n).Pre) (σ : StrongDual ℝ (ν m).Pre)
    (v : ⨂[ℝ]^n V) (w : ⨂[ℝ]^m V) :
    tensorPowerMul hν φ σ
        ((ν (n + m)).toPre (GradedMonoid.GMul.mul (A := fun k ↦ ⨂[ℝ]^k V) v w)) =
      φ ((ν n).toPre v) * σ ((ν m).toPre w) := by simp

/-- Dual operator-norm submultiplicativity `‖φ ⊗ σ‖ ≤ ‖φ‖ * ‖σ‖` across all degrees `n, m : ℕ`. -/
theorem norm_tensorPowerMul_le (hν : TensorPower.IsAdmissibleNorm ν) {n m : ℕ}
    (φ : StrongDual ℝ (ν n).Pre) (σ : StrongDual ℝ (ν m).Pre) :
    ‖tensorPowerMul hν φ σ‖ ≤ ‖φ‖ * ‖σ‖ :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg (norm_nonneg φ) (norm_nonneg σ)) _

end TensorPowerMul

end StrongDual

namespace TensorPower.IsAdmissibleNorm

section RyanEqualities

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)}

/-- **Ryan's primal multiplicativity equality**: if `ν` is an admissible tensor-power norm family,
then `ν (n + m) (GradedMonoid.GMul.mul v w) = ν n v * ν m w` for all `n, m : ℕ`, `v : ⨂[ℝ]^n V`,
and `w : ⨂[ℝ]^m V`. -/
theorem mul_eq (hν : IsAdmissibleNorm ν) (n m : ℕ) (v : ⨂[ℝ]^n V) (w : ⨂[ℝ]^m V) :
    ν (n + m) (GradedMonoid.GMul.mul (A := fun k ↦ ⨂[ℝ]^k V) v w) = ν n v * ν m w := by
  refine le_antisymm (hν.mul_le_all n m v w) ?_
  obtain ⟨φ, hφ_norm, hφ_val⟩ := exists_dual_vector'' ℝ ((ν n).toPre v)
  obtain ⟨σ, hσ_norm, hσ_val⟩ := exists_dual_vector'' ℝ ((ν m).toPre w)
  simp only [RCLike.ofReal_real_eq_id, id_eq, Seminorm.norm_toPre] at hφ_val hσ_val
  let ψ := StrongDual.tensorPowerMul hν φ σ
  have hψ_norm : ‖ψ‖ ≤ 1 := (StrongDual.norm_tensorPowerMul_le hν φ σ).trans
    ((mul_le_mul hφ_norm hσ_norm (norm_nonneg σ) zero_le_one).trans_eq (_root_.one_mul 1))
  let vw := GradedMonoid.GMul.mul (A := fun k ↦ ⨂[ℝ]^k V) v w
  have hψ_eval : ψ ((ν (n + m)).toPre vw) = ν n v * ν m w := by
    rw [StrongDual.tensorPowerMul_toPre_gMul, hφ_val, hσ_val]
  have hnonneg : 0 ≤ ν n v * ν m w := mul_nonneg (apply_nonneg (ν n) v) (apply_nonneg (ν m) w)
  calc
    ν n v * ν m w = ‖ψ ((ν (n + m)).toPre vw)‖ := by
      rw [← Real.norm_of_nonneg hnonneg, ← hψ_eval]
    _ ≤ ‖ψ‖ * ‖(ν (n + m)).toPre vw‖ := ψ.le_opNorm _
    _ ≤ 1 * ν (n + m) vw := by
      rw [Seminorm.norm_toPre]; exact mul_le_mul_of_nonneg_right hψ_norm (apply_nonneg _ _)
    _ = ν (n + m) vw := _root_.one_mul _

/-- Every admissible tensor-power norm family `ν` is a cross norm: on any pure tensor
`PiTensorProduct.tprod ℝ a` in `⨂[ℝ]^n V`, `ν n` equals `∏ i, ‖a i‖`. -/
theorem tprod_eq (hν : IsAdmissibleNorm ν) (n : ℕ) (a : Fin n → V) :
    ν n (PiTensorProduct.tprod ℝ a) = ∏ i, ‖a i‖ := by
  induction n with
  | zero =>
    rw [Subsingleton.elim a Fin.elim0, ← TensorPower.gOne_def, hν.gOne_norm,
      Finset.univ_eq_empty, Finset.prod_empty]
  | succ n ih =>
    let a₁ : Fin n → V := fun i ↦ a i.castSucc
    let a₂ : Fin 1 → V := fun _ ↦ a (Fin.last n)
    have happ : Fin.append a₁ a₂ = a := by
      ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · change Fin.append a₁ a₂ (Fin.natAdd n 0) = a (Fin.last n); rw [Fin.append_right]
      · change Fin.append a₁ a₂ (Fin.castAdd 1 j) = a j.castSucc; rw [Fin.append_left]
    conv_lhs => rw [← happ, ← TensorPower.tprod_mul_tprod]
    rw [hν.mul_eq, ih, hν.tprod_one_norm, Fin.prod_univ_castSucc]

/-- Under an admissible tensor-power norm family `ν`, `TensorPower.tprodPow ℝ s x` has norm
`‖x‖ ^ s`. -/
theorem tprodPow_eq (hν : IsAdmissibleNorm ν) (s : ℕ) (x : V) :
    ν s (TensorPower.tprodPow ℝ s x) = ‖x‖ ^ s := by
  rw [TensorPower.tprodPow_def, hν.tprod_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end RyanEqualities

end TensorPower.IsAdmissibleNorm

namespace StrongDual

/-- **Ryan's dual multiplicativity equality**: for any admissible tensor-power norm family `ν` and
all `n, m : ℕ`, `φ : StrongDual ℝ (ν n).Pre`, and `σ : StrongDual ℝ (ν m).Pre`,
`‖StrongDual.tensorPowerMul hν φ σ‖ = ‖φ‖ * ‖σ‖`. -/
@[simp, grind =]
theorem norm_tensorPowerMul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)} (hν : TensorPower.IsAdmissibleNorm ν) {n m : ℕ}
    (φ : StrongDual ℝ (ν n).Pre) (σ : StrongDual ℝ (ν m).Pre) :
    ‖tensorPowerMul hν φ σ‖ = ‖φ‖ * ‖σ‖ := by
  refine le_antisymm (norm_tensorPowerMul_le hν φ σ) ?_
  set M := ‖tensorPowerMul hν φ σ‖
  have hpoint : ∀ (x : (ν n).Pre) (y : (ν m).Pre), ‖φ x‖ * ‖σ y‖ ≤ M * (‖x‖ * ‖y‖) := by
    intro x y
    obtain ⟨v, rfl⟩ := (ν n).toPre.surjective x
    obtain ⟨w, rfl⟩ := (ν m).toPre.surjective y
    have heval := (tensorPowerMul hν φ σ).le_opNorm
      ((ν (n + m)).toPre (GradedMonoid.GMul.mul (A := fun k ↦ ⨂[ℝ]^k V) v w))
    rwa [tensorPowerMul_toPre_gMul, norm_mul, Seminorm.norm_toPre, hν.mul_eq,
      ← Seminorm.norm_toPre, ← Seminorm.norm_toPre] at heval
  have hx_bound : ∀ x : (ν n).Pre, ‖φ x‖ * ‖σ‖ ≤ M * ‖x‖ := fun x ↦ by
    by_cases hφx : ‖φ x‖ = 0
    · rw [hφx, zero_mul]; positivity
    · have hφx_pos : 0 < ‖φ x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hφx)
      refine (le_div_iff₀' hφx_pos).mp (σ.opNorm_le_bound (by positivity) fun y ↦ ?_)
      rw [div_mul_eq_mul_div, le_div_iff₀ hφx_pos, mul_comm ‖σ y‖ ‖φ x‖, mul_assoc]
      exact hpoint x y
  by_cases hσ0 : ‖σ‖ = 0
  · rw [hσ0, mul_zero]; exact norm_nonneg (tensorPowerMul hν φ σ)
  · have hσ_pos : 0 < ‖σ‖ := lt_of_le_of_ne (norm_nonneg σ) (Ne.symm hσ0)
    refine (le_div_iff₀ hσ_pos).mp (φ.opNorm_le_bound (by positivity) fun x ↦ ?_)
    rw [div_mul_eq_mul_div, le_div_iff₀ hσ_pos]
    exact hx_bound x

end StrongDual

/-! ### Projective tensor-power norm -/

namespace TensorPower

section Projective

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The **projective tensor-power seminorm** `‖·‖_{proj, n}` on `⨂[ℝ]^n V`. -/
noncomputable def projectiveSeminorm (n : ℕ) : Seminorm ℝ (⨂[ℝ]^n V) :=
  PiTensorProduct.projectiveSeminorm

/-- Definitional unfolding of `TensorPower.projectiveSeminorm`. -/
theorem projectiveSeminorm_def (n : ℕ) :
    projectiveSeminorm V n = PiTensorProduct.projectiveSeminorm := rfl

/-- Explicit pure-tensor decomposition infimum formula for `TensorPower.projectiveSeminorm`. -/
theorem projectiveSeminorm_eq_iInf (n : ℕ) (v : ⨂[ℝ]^n V) :
    projectiveSeminorm V n v =
      ⨅ p : PiTensorProduct.lifts v, (p.val.toList.map (fun q ↦ ‖q.1‖ * ∏ i, ‖q.2 i‖)).sum := rfl

private lemma projectiveSeminorm_eq_projectiveSeminormOf (n : ℕ) :
    projectiveSeminorm V n =
      PiTensorProduct.projectiveSeminormOf (fun _ : Fin n ↦ normSeminorm ℝ V) := by
  rw [PiTensorProduct.projectiveSeminormOf_normSeminorm]; ext; rfl

private lemma projectiveSeminorm_tprod_le' {n : ℕ} (m : Fin n → V) :
    projectiveSeminorm V n (PiTensorProduct.tprod ℝ m) ≤ ∏ i, ‖m i‖ :=
  PiTensorProduct.projectiveSeminorm_tprod_le m

/-- The projective tensor-power norm family `TensorPower.projectiveSeminorm V` is admissible on
every real normed space `V`. -/
theorem isAdmissibleNorm_projectiveSeminorm : IsAdmissibleNorm (projectiveSeminorm V) where
  zero_eq u := by
    refine le_antisymm ?_ ?_
    · obtain ⟨r, rfl⟩ := (TensorPower.algebraMap₀ (R := ℝ) (M := V)).surjective u
      have hr : PiTensorProduct.isEmptyEquiv (Fin 0) (TensorPower.algebraMap₀ (M := V) r) = r :=
        (PiTensorProduct.isEmptyEquiv (Fin 0)).apply_symm_apply r
      rw [hr, TensorPower.algebraMap₀_eq_smul_one, map_smul_eq_mul, TensorPower.gOne_def]
      have h1 : projectiveSeminorm V 0 (PiTensorProduct.tprod ℝ (@Fin.elim0 V)) ≤ 1 := by
        simpa only [Finset.univ_eq_empty, Finset.prod_empty] using
          projectiveSeminorm_tprod_le' V (@Fin.elim0 V)
      exact (mul_le_mul_of_nonneg_left h1 (norm_nonneg r)).trans_eq (_root_.mul_one _)
    · rw [projectiveSeminorm_eq_projectiveSeminormOf]
      exact ((PiTensorProduct.le_projectiveSeminormOf_iff (fun _ : Fin 0 ↦ normSeminorm ℝ V)
        ((normSeminorm ℝ ℝ).comp (PiTensorProduct.isEmptyEquiv (Fin 0)).toLinearMap)).mpr
        fun m ↦ by simp) u
  one_eq u := by
    refine le_antisymm ?_ ?_
    · obtain ⟨x, rfl⟩ := (PiTensorProduct.subsingletonEquiv (R := ℝ) (s := fun _ : Fin 1 ↦ V)
        (0 : Fin 1)).symm.surjective u
      rw [LinearEquiv.apply_symm_apply, PiTensorProduct.subsingletonEquiv_symm_apply']
      simpa only [Fin.prod_univ_one] using projectiveSeminorm_tprod_le' V (fun _ : Fin 1 ↦ x)
    · rw [projectiveSeminorm_eq_projectiveSeminormOf]
      exact ((PiTensorProduct.le_projectiveSeminormOf_iff (fun _ : Fin 1 ↦ normSeminorm ℝ V)
        ((normSeminorm ℝ V).comp (PiTensorProduct.subsingletonEquiv (0 : Fin 1)).toLinearMap)).mpr
        fun m ↦ by simp) u
  reindex_eq n ρ v := by
    rw [projectiveSeminorm_eq_projectiveSeminormOf]
    exact TauCeti.projectiveSeminormOf_reindex (fun _ : Fin n ↦ normSeminorm ℝ V) ρ v
  mul_le {_n _m} _ _ v w := by
    let gMulLin : ⨂[ℝ]^_n V →ₗ[ℝ] ⨂[ℝ]^_m V →ₗ[ℝ] ⨂[ℝ]^(_n + _m) V :=
      (TensorProduct.mk ℝ _ _).compr₂ TensorPower.mulEquiv.toLinearMap
    have hstep1 : ∀ (a : Fin _n → V) (y : ⨂[ℝ]^_m V),
        projectiveSeminorm V (_n + _m) (gMulLin (PiTensorProduct.tprod ℝ a) y) ≤
          (∏ i, ‖a i‖) * projectiveSeminorm V _m y := fun a y ↦ by
      rw [projectiveSeminorm_eq_projectiveSeminormOf V _m]
      refine PiTensorProduct.seminorm_le_mul_projectiveSeminormOf
        (fun _ : Fin _m ↦ normSeminorm ℝ V)
        ((projectiveSeminorm V (_n + _m)).comp (gMulLin (PiTensorProduct.tprod ℝ a)))
        (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (fun b ↦ ?_) y
      simp only [Seminorm.comp_apply, gMulLin, ← TensorPower.gMul_eq_coe_linearMap,
        TensorPower.tprod_mul_tprod, coe_normSeminorm]
      exact (projectiveSeminorm_tprod_le' V (Fin.append a b)).trans_eq
        (by simp [Fin.prod_univ_add])
    have hstep2 := PiTensorProduct.seminorm_le_mul_projectiveSeminormOf
      (fun _ : Fin _n ↦ normSeminorm ℝ V) ((projectiveSeminorm V (_n + _m)).comp (gMulLin.flip w))
      (apply_nonneg (projectiveSeminorm V _m) w)
      (fun a ↦ by
        rw [Seminorm.comp_apply, LinearMap.flip_apply, mul_comm]
        simpa only [coe_normSeminorm] using hstep1 a w) v
    rwa [Seminorm.comp_apply, LinearMap.flip_apply, ← projectiveSeminorm_eq_projectiveSeminormOf,
      mul_comm] at hstep2
  dual_mul_le {_n _m} _ _ φ σ u := by
    let φ₀ := φ.toLinearMap.comp (projectiveSeminorm V _n).toPre.toLinearMap
    let σ₀ := σ.toLinearMap.comp (projectiveSeminorm V _m).toPre.toLinearMap
    rw [projectiveSeminorm_eq_projectiveSeminormOf V (_n + _m)]
    refine PiTensorProduct.seminorm_le_mul_projectiveSeminormOf
      (fun _ : Fin (_n + _m) ↦ normSeminorm ℝ V)
      ((normSeminorm ℝ ℝ).comp (TensorPower.dualMul φ₀ σ₀))
      (mul_nonneg (norm_nonneg φ) (norm_nonneg σ)) (fun c ↦ ?_) u
    let a : Fin _n → V := fun i ↦ c (Fin.castAdd _m i)
    let b : Fin _m → V := fun j ↦ c (Fin.natAdd _n j)
    have hc : Fin.append a b = c := Fin.append_castAdd_natAdd (f := c)
    simp only [Seminorm.comp_apply, coe_normSeminorm, Real.norm_eq_abs, ← hc,
      TensorPower.dualMul_tprod_append, abs_mul, Fin.prod_univ_add, Fin.append_left,
      Fin.append_right]
    have hφa : |φ₀ (PiTensorProduct.tprod ℝ a)| ≤ ‖φ‖ * ∏ i, ‖a i‖ :=
      (Real.norm_eq_abs _ ▸ φ.le_opNorm ((projectiveSeminorm V _n).toPre _)).trans
        (mul_le_mul_of_nonneg_left (projectiveSeminorm_tprod_le' V a) (norm_nonneg φ))
    have hσb : |σ₀ (PiTensorProduct.tprod ℝ b)| ≤ ‖σ‖ * ∏ j, ‖b j‖ :=
      (Real.norm_eq_abs _ ▸ σ.le_opNorm ((projectiveSeminorm V _m).toPre _)).trans
        (mul_le_mul_of_nonneg_left (projectiveSeminorm_tprod_le' V b) (norm_nonneg σ))
    exact (mul_le_mul hφa hσb (abs_nonneg _) (mul_nonneg (norm_nonneg φ)
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))).trans_eq (by ring)

end Projective

/-! ### Injective tensor-power norm and definiteness -/

section Injective

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]

private lemma injectiveEvalSet_nonempty (n : ℕ) (v : ⨂[ℝ]^n V) :
    { r : ℝ | ∃ φ : Fin n → StrongDual ℝ V, (∀ i, ‖φ i‖ ≤ 1) ∧
      r = |PiTensorProduct.algebraicDualEval v (fun i ↦ (φ i).toLinearMap)| }.Nonempty :=
  ⟨|PiTensorProduct.algebraicDualEval v (fun _ ↦ (0 : StrongDual ℝ V).toLinearMap)|,
    fun _ ↦ 0, fun _ ↦ by simp, rfl⟩

private lemma abs_algebraicDualEval_le_projectiveSeminorm {n : ℕ} (v : ⨂[ℝ]^n V)
    (φ : Fin n → StrongDual ℝ V) (hφ : ∀ i, ‖φ i‖ ≤ 1) :
    |PiTensorProduct.algebraicDualEval v (fun i ↦ (φ i).toLinearMap)| ≤
      projectiveSeminorm V n v := by
  rw [PiTensorProduct.algebraicDualEval_eq_dualDistrib_tprod,
    projectiveSeminorm_eq_projectiveSeminormOf]
  have hle : (normSeminorm ℝ ℝ).comp (PiTensorProduct.dualDistrib (⨂ₜ[ℝ] i, (φ i).toLinearMap)) ≤
      PiTensorProduct.projectiveSeminormOf (fun _ : Fin n ↦ normSeminorm ℝ V) := by
    rw [PiTensorProduct.le_projectiveSeminormOf_iff]
    intro m
    simp only [Seminorm.comp_apply, coe_normSeminorm, PiTensorProduct.dualDistrib_apply,
      Real.norm_eq_abs, ContinuousLinearMap.coe_coe, Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦
      (Real.norm_eq_abs _ ▸ (φ i).le_opNorm (m i)).trans
        ((mul_le_mul_of_nonneg_right (hφ i) (norm_nonneg _)).trans_eq (_root_.one_mul _))
  exact hle v

private lemma injectiveEvalSet_bddAbove (n : ℕ) (v : ⨂[ℝ]^n V) :
    BddAbove { r : ℝ | ∃ φ : Fin n → StrongDual ℝ V, (∀ i, ‖φ i‖ ≤ 1) ∧
      r = |PiTensorProduct.algebraicDualEval v (fun i ↦ (φ i).toLinearMap)| } :=
  ⟨projectiveSeminorm V n v, fun _ ⟨φ, hφ, hr⟩ ↦
    hr ▸ abs_algebraicDualEval_le_projectiveSeminorm V v φ hφ⟩

/-- The **injective tensor-power seminorm** `‖·‖_{inj, n}` on `⨂[ℝ]^n V`, defined as the supremum
of `|(φ₁ ⊗ ⋯ ⊗ φₙ)(v)|` over tuples `φ : Fin n → StrongDual ℝ V` with `∀ i, ‖φ i‖ ≤ 1`. -/
noncomputable def injectiveSeminorm (n : ℕ) : Seminorm ℝ (⨂[ℝ]^n V) where
  toFun v := sSup { r : ℝ | ∃ φ : Fin n → StrongDual ℝ V,
    (∀ i, ‖φ i‖ ≤ 1) ∧ r = |PiTensorProduct.algebraicDualEval v (fun i ↦ (φ i).toLinearMap)| }
  map_zero' := by
    exact le_antisymm
      (csSup_le (injectiveEvalSet_nonempty V n 0) fun _ ⟨_, _, hr⟩ ↦ by simp [hr])
      (le_csSup_of_le (injectiveEvalSet_bddAbove V n 0)
        ⟨fun _ ↦ 0, fun _ ↦ by simp, by simp⟩ le_rfl)
  add_le' x y := by
    refine csSup_le (injectiveEvalSet_nonempty V n (x + y)) fun _ ⟨φ, hφ, hr⟩ ↦ ?_
    rw [hr, map_add, add_apply]
    exact (abs_add_le _ _).trans (add_le_add
      (le_csSup (injectiveEvalSet_bddAbove V n x) ⟨φ, hφ, rfl⟩)
      (le_csSup (injectiveEvalSet_bddAbove V n y) ⟨φ, hφ, rfl⟩))
  neg' x := by
    congr 1; ext r; simp only [Set.mem_ofPred, map_neg, neg_apply, abs_neg]
  smul' c x := by
    have hle : ∀ (a : ℝ) (z : ⨂[ℝ]^n V),
        sSup { r : ℝ | ∃ φ : Fin n → StrongDual ℝ V, (∀ i, ‖φ i‖ ≤ 1) ∧
          r = |PiTensorProduct.algebraicDualEval (a • z) (fun i ↦ (φ i).toLinearMap)| } ≤
          ‖a‖ * sSup { r : ℝ | ∃ φ : Fin n → StrongDual ℝ V, (∀ i, ‖φ i‖ ≤ 1) ∧
            r = |PiTensorProduct.algebraicDualEval z (fun i ↦ (φ i).toLinearMap)| } :=
      fun a z ↦ csSup_le (injectiveEvalSet_nonempty V n (a • z)) fun _ ⟨φ, hφ, hr⟩ ↦ by
        rw [hr, map_smul, smul_apply, smul_eq_mul, abs_mul, ← Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left
          (le_csSup (injectiveEvalSet_bddAbove V n z) ⟨φ, hφ, rfl⟩) (norm_nonneg a)
    refine le_antisymm (hle c x) ?_
    by_cases hc : c = 0
    · subst hc; rw [norm_zero, zero_mul]
      obtain ⟨r, ⟨φ, hφ, rfl⟩⟩ := injectiveEvalSet_nonempty V n (0 • x)
      exact (abs_nonneg _).trans (le_csSup (injectiveEvalSet_bddAbove V n (0 • x)) ⟨φ, hφ, rfl⟩)
    · have hinv := hle c⁻¹ (c • x)
      rw [inv_smul_smul₀ hc, norm_inv] at hinv
      exact (le_inv_mul_iff₀ (norm_pos_iff.mpr hc)).mp hinv

/-- Definitional characterization of `TensorPower.injectiveSeminorm` as the supremum over closed
unit-ball dual tuples `∀ i, ‖φ i‖ ≤ 1`. -/
theorem injectiveSeminorm_def (n : ℕ) (v : ⨂[ℝ]^n V) :
    injectiveSeminorm V n v =
      sSup { r : ℝ | ∃ φ : Fin n → StrongDual ℝ V, (∀ i, ‖φ i‖ ≤ 1) ∧
        r = |PiTensorProduct.algebraicDualEval v (fun i ↦ (φ i).toLinearMap)| } := rfl

/-- Pointwise bound `|(φ₁ ⊗ ⋯ ⊗ φₙ)(v)| ≤ injectiveSeminorm V n v` when `∀ i, ‖φ i‖ ≤ 1`. -/
theorem abs_algebraicDualEval_le_injectiveSeminorm {n : ℕ} (v : ⨂[ℝ]^n V)
    (φ : Fin n → StrongDual ℝ V) (hφ : ∀ i, ‖φ i‖ ≤ 1) :
    |PiTensorProduct.algebraicDualEval v (fun i ↦ (φ i).toLinearMap)| ≤ injectiveSeminorm V n v :=
  le_csSup (injectiveEvalSet_bddAbove V n v) ⟨φ, hφ, rfl⟩

/-- Universal upper-bound characterization of `TensorPower.injectiveSeminorm`. -/
theorem injectiveSeminorm_le_iff {n : ℕ} {v : ⨂[ℝ]^n V} {C : ℝ} :
    injectiveSeminorm V n v ≤ C ↔
      ∀ φ : Fin n → StrongDual ℝ V, (∀ i, ‖φ i‖ ≤ 1) →
        |PiTensorProduct.algebraicDualEval v (fun i ↦ (φ i).toLinearMap)| ≤ C :=
  ⟨fun h φ hφ ↦ (abs_algebraicDualEval_le_injectiveSeminorm V v φ hφ).trans h,
    fun h ↦ csSup_le (injectiveEvalSet_nonempty V n v) fun _ ⟨φ, hφ, hr⟩ ↦ hr ▸ h φ hφ⟩

/-- Unit-sphere supremum formula for `TensorPower.injectiveSeminorm` on any nontrivial real normed
space `V`: `injectiveSeminorm V n v` equals the supremum over unit-norm functionals
`∀ i, ‖φ i‖ = 1` (in particular for all `n ≥ 1`). -/
theorem injectiveSeminorm_eq_sSup_unit_sphere [Nontrivial V] (n : ℕ) (v : ⨂[ℝ]^n V) :
    injectiveSeminorm V n v =
      sSup { r : ℝ | ∃ φ : Fin n → StrongDual ℝ V, (∀ i, ‖φ i‖ = 1) ∧
        r = |PiTensorProduct.algebraicDualEval v (fun i ↦ (φ i).toLinearMap)| } := by
  let S₁ : Set ℝ := { r : ℝ | ∃ φ : Fin n → StrongDual ℝ V,
    (∀ i, ‖φ i‖ = 1) ∧ r = |PiTensorProduct.algebraicDualEval v (fun i ↦ (φ i).toLinearMap)| }
  obtain ⟨g₀, hg₀, -⟩ := exists_dual_vector' ℝ (0 : V)
  have hS₁_ne : S₁.Nonempty := ⟨_, fun _ ↦ g₀, fun _ ↦ hg₀, rfl⟩
  have hS₁_sub : S₁ ⊆ { r : ℝ | ∃ φ : Fin n → StrongDual ℝ V,
      (∀ i, ‖φ i‖ ≤ 1) ∧ r = |PiTensorProduct.algebraicDualEval v (fun i ↦ (φ i).toLinearMap)| } :=
    fun _ ⟨φ, hφ, hr⟩ ↦ ⟨φ, fun i ↦ (hφ i).le, hr⟩
  have hS₁_bdd : BddAbove S₁ := (injectiveEvalSet_bddAbove V n v).mono hS₁_sub
  have hS₁_nonneg : 0 ≤ sSup S₁ := by
    obtain ⟨_, ⟨φ, hφ, rfl⟩⟩ := hS₁_ne
    exact (abs_nonneg _).trans (le_csSup hS₁_bdd ⟨φ, hφ, rfl⟩)
  refine le_antisymm (injectiveSeminorm_le_iff V |>.mpr fun φ hφ ↦ ?_)
    (csSup_le_csSup (injectiveEvalSet_bddAbove V n v) hS₁_ne hS₁_sub)
  by_cases hzero : ∃ i, φ i = 0
  · obtain ⟨i₀, hi₀⟩ := hzero
    rw [(PiTensorProduct.algebraicDualEval v).map_coord_zero i₀ (by simp [hi₀]), abs_zero]
    exact hS₁_nonneg
  · push Not at hzero
    let ψ : Fin n → StrongDual ℝ V := fun i ↦ (‖φ i‖)⁻¹ • φ i
    have hψ_norm : ∀ i, ‖ψ i‖ = 1 := fun i ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hzero i))]
    have hφ_eq : (fun i ↦ (φ i).toLinearMap) = fun i ↦ ‖φ i‖ • (ψ i).toLinearMap := by
      ext i x; simp [ψ, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hzero i))]
    rw [hφ_eq, MultilinearMap.map_smul_univ, smul_eq_mul, abs_mul]
    simp only [RingHom.id_apply]
    rw [abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ norm_nonneg (φ i))]
    exact (mul_le_mul_of_nonneg_right
      (Finset.prod_le_one₀ (fun i _ ↦ norm_nonneg (φ i)) fun i _ ↦ hφ i) (abs_nonneg _)).trans
      ((_root_.one_mul _).le.trans (le_csSup hS₁_bdd ⟨ψ, hψ_norm, rfl⟩))

private lemma algebraicDualEval_reindex {n : ℕ} (ρ : Equiv.Perm (Fin n)) (v : ⨂[ℝ]^n V)
    (φ : Fin n → Module.Dual ℝ V) :
    PiTensorProduct.algebraicDualEval (PiTensorProduct.reindex ℝ (fun _ ↦ V) ρ v) φ =
      PiTensorProduct.algebraicDualEval v (φ ∘ ρ) := by
  induction v using PiTensorProduct.induction_on with
  | smul_tprod r m =>
    rw [map_smul, map_smul, smul_apply, map_smul, smul_apply, PiTensorProduct.reindex_tprod,
      PiTensorProduct.algebraicDualEval_tprod, PiTensorProduct.algebraicDualEval_tprod]
    congr 1
    exact (Equiv.prod_comp ρ (fun i ↦ φ i (m (ρ.symm i)))).symm.trans
      (Finset.prod_congr rfl fun i _ ↦ by simp)
  | add x y hx hy => simp [map_add, hx, hy]

/-- The injective tensor-power norm family `TensorPower.injectiveSeminorm V` is admissible on every
real normed space `V`. -/
theorem isAdmissibleNorm_injectiveSeminorm : IsAdmissibleNorm (injectiveSeminorm V) where
  zero_eq u := by
    obtain ⟨r, rfl⟩ := (TensorPower.algebraMap₀ (R := ℝ) (M := V)).surjective u
    have hr : PiTensorProduct.isEmptyEquiv (Fin 0) (TensorPower.algebraMap₀ (M := V) r) = r :=
      (PiTensorProduct.isEmptyEquiv (Fin 0)).apply_symm_apply r
    have heval : ∀ φ : Fin 0 → StrongDual ℝ V,
        PiTensorProduct.algebraicDualEval (TensorPower.algebraMap₀ (M := V) r)
          (fun i ↦ (φ i).toLinearMap) = r := fun φ ↦ by
      rw [TensorPower.algebraMap₀_eq_smul_one, TensorPower.gOne_def, map_smul, smul_apply,
        PiTensorProduct.algebraicDualEval_tprod]; simp
    rw [hr, Real.norm_eq_abs]
    refine le_antisymm ((injectiveSeminorm_le_iff V).mpr fun φ _ ↦ by rw [heval φ]) ?_
    have h := abs_algebraicDualEval_le_injectiveSeminorm V (TensorPower.algebraMap₀ r)
      (fun _ ↦ 0) (fun _ ↦ by simp)
    rwa [heval] at h
  one_eq u := by
    obtain ⟨x, rfl⟩ := (PiTensorProduct.subsingletonEquiv (R := ℝ) (s := fun _ : Fin 1 ↦ V)
      (0 : Fin 1)).symm.surjective u
    rw [LinearEquiv.apply_symm_apply, PiTensorProduct.subsingletonEquiv_symm_apply']
    refine le_antisymm ((injectiveSeminorm_le_iff V).mpr fun φ hφ ↦ ?_) ?_
    · rw [PiTensorProduct.algebraicDualEval_tprod, Fin.prod_univ_one]
      exact (Real.norm_eq_abs _ ▸ (φ 0).le_opNorm x).trans
        ((mul_le_mul_of_nonneg_right (hφ 0) (norm_nonneg x)).trans_eq (_root_.one_mul _))
    · obtain ⟨g, hg_norm, hg_val⟩ := exists_dual_vector'' ℝ x
      simp only [RCLike.ofReal_real_eq_id, id_eq] at hg_val
      have h := abs_algebraicDualEval_le_injectiveSeminorm V
        (PiTensorProduct.tprod ℝ (fun _ : Fin 1 ↦ x)) (fun _ ↦ g) (fun _ ↦ hg_norm)
      rwa [PiTensorProduct.algebraicDualEval_tprod, Fin.prod_univ_one,
        ContinuousLinearMap.coe_coe, hg_val, abs_norm] at h
  reindex_eq n ρ v := by
    have hle : ∀ (σ : Equiv.Perm (Fin n)) (w : ⨂[ℝ]^n V),
        injectiveSeminorm V n (PiTensorProduct.reindex ℝ (fun _ ↦ V) σ w) ≤
          injectiveSeminorm V n w := fun σ w ↦
      (injectiveSeminorm_le_iff V).mpr fun φ hφ ↦ by
        rw [algebraicDualEval_reindex]
        exact abs_algebraicDualEval_le_injectiveSeminorm V w (φ ∘ σ) fun i ↦ hφ (σ i)
    refine le_antisymm (hle ρ v) ?_
    have hinv : PiTensorProduct.reindex ℝ (fun _ ↦ V) ρ.symm
        (PiTensorProduct.reindex ℝ (fun _ ↦ V) ρ v) = v := by
      induction v using PiTensorProduct.induction_on with
      | smul_tprod r m =>
        simp only [map_smul, PiTensorProduct.reindex_tprod]
        congr 2; ext i; exact congrArg m (ρ.symm_apply_apply i)
      | add a b ha hb => simp only [map_add, ha, hb]
    conv_lhs => rw [← hinv]
    exact hle ρ.symm (PiTensorProduct.reindex ℝ (fun _ ↦ V) ρ v)
  mul_le {_n _m} _ _ v w := by
    rw [injectiveSeminorm_le_iff V]
    intro γ hγ
    let α : Fin _n → StrongDual ℝ V := fun i ↦ γ (Fin.castAdd _m i)
    let β : Fin _m → StrongDual ℝ V := fun j ↦ γ (Fin.natAdd _n j)
    have hγ_eq : (fun k ↦ (γ k).toLinearMap) =
        Fin.append (fun i ↦ (α i).toLinearMap) (fun j ↦ (β j).toLinearMap) := by
      ext k x; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp [α, β]
    rw [hγ_eq, algebraicDualEval_gMul, abs_mul]
    exact mul_le_mul
      (abs_algebraicDualEval_le_injectiveSeminorm V v α fun i ↦ hγ _)
      (abs_algebraicDualEval_le_injectiveSeminorm V w β fun j ↦ hγ _)
      (abs_nonneg _) (apply_nonneg _ _)
  dual_mul_le {_n _m} _ _ φ σ u := by
    let φ' : Module.Dual ℝ (⨂[ℝ]^_n V) :=
      φ.toLinearMap.comp (injectiveSeminorm V _n).toPre.toLinearMap
    let σ' : Module.Dual ℝ (⨂[ℝ]^_m V) :=
      σ.toLinearMap.comp (injectiveSeminorm V _m).toPre.toLinearMap
    have hφ' : ∀ x : ⨂[ℝ]^_n V, |φ' x| ≤ ‖φ‖ * injectiveSeminorm V _n x := fun x ↦ by
      have h := φ.le_opNorm ((injectiveSeminorm V _n).toPre x)
      rwa [Real.norm_eq_abs, Seminorm.norm_toPre] at h
    have hσ' : ∀ y : ⨂[ℝ]^_m V, |σ' y| ≤ ‖σ‖ * injectiveSeminorm V _m y := fun y ↦ by
      have h := σ.le_opNorm ((injectiveSeminorm V _m).toPre y)
      rwa [Real.norm_eq_abs, Seminorm.norm_toPre] at h
    obtain ⟨s, hdecomp⟩ := TensorProduct.exists_finset (TensorPower.mulEquiv.symm u)
    have hu_eq : u = ∑ p ∈ s, GradedMonoid.GMul.mul (A := fun k ↦ ⨂[ℝ]^k V) p.1 p.2 := by
      have h := congrArg TensorPower.mulEquiv hdecomp
      rwa [LinearEquiv.apply_symm_apply, map_sum] at h
    have hstep1 : TensorPower.dualMul φ' σ' u = φ' (∑ p ∈ s, σ' p.2 • p.1) := by
      rw [hu_eq, map_sum, map_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by
        rw [TensorPower.dualMul_gMul, map_smul, smul_eq_mul, mul_comm]
    have hstep2 : injectiveSeminorm V _n (∑ p ∈ s, σ' p.2 • p.1) ≤
        ‖σ‖ * injectiveSeminorm V (_n + _m) u := by
      rw [injectiveSeminorm_le_iff V]
      intro α hα
      let A : Module.Dual ℝ (⨂[ℝ]^_n V) :=
        PiTensorProduct.dualDistrib (⨂ₜ[ℝ] i, (α i).toLinearMap)
      have hA_eq : PiTensorProduct.algebraicDualEval (∑ p ∈ s, σ' p.2 • p.1)
          (fun i ↦ (α i).toLinearMap) = σ' (∑ p ∈ s, A p.1 • p.2) := by
        rw [PiTensorProduct.algebraicDualEval_eq_dualDistrib_tprod, map_sum, map_sum]
        exact Finset.sum_congr rfl fun p _ ↦ by
          rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
      rw [hA_eq]
      refine (hσ' _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg σ))
      rw [injectiveSeminorm_le_iff V]
      intro β hβ
      have hαβ_eq : (fun k ↦ (Fin.append α β k).toLinearMap) =
          Fin.append (fun i ↦ (α i).toLinearMap) (fun j ↦ (β j).toLinearMap) := by
        ext k x; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp
      have hB_eq : PiTensorProduct.algebraicDualEval (∑ p ∈ s, A p.1 • p.2)
          (fun j ↦ (β j).toLinearMap) =
            PiTensorProduct.algebraicDualEval u (fun k ↦ (Fin.append α β k).toLinearMap) := by
        rw [hαβ_eq, ← dualMul_dualDistrib_tprod,
          PiTensorProduct.algebraicDualEval_eq_dualDistrib_tprod, map_sum, hu_eq, map_sum]
        exact Finset.sum_congr rfl fun p _ ↦ by
          rw [map_smul, smul_eq_mul, TensorPower.dualMul_gMul]
      have hαβ_norm : ∀ k, ‖Fin.append α β k‖ ≤ 1 := fun k ↦
        Fin.addCases (fun i ↦ by rw [Fin.append_left]; exact hα i)
          (fun j ↦ by rw [Fin.append_right]; exact hβ j) k
      rw [hB_eq]
      exact abs_algebraicDualEval_le_injectiveSeminorm V u (Fin.append α β) hαβ_norm
    rw [hstep1]
    exact (hφ' _).trans ((mul_le_mul_of_nonneg_left hstep2 (norm_nonneg φ)).trans_eq
      (_root_.mul_assoc _ _ _).symm)

private lemma algebraicDualEval_contractStrongDual_finCons {n : ℕ} (x : V ⊗[ℝ] ⨂[ℝ]^n V)
    (φ₀ : StrongDual ℝ V) (ψ : Fin n → StrongDual ℝ V) :
    PiTensorProduct.algebraicDualEval (TensorProduct.contractStrongDual ℝ V (⨂[ℝ]^n V) x φ₀)
        (fun i ↦ (ψ i).toLinearMap) =
      PiTensorProduct.algebraicDualEval
        (PiTensorProduct.finConsEquiv ℝ (fun _ : Fin (n + 1) ↦ V) x)
        (fun k ↦ ContinuousLinearMap.toLinearMap
          (Fin.cons (α := fun _ ↦ StrongDual ℝ V) φ₀ ψ k)) := by
  let lhs : V ⊗[ℝ] ⨂[ℝ]^n V →ₗ[ℝ] ℝ :=
    (PiTensorProduct.dualDistrib (⨂ₜ[ℝ] i, (ψ i).toLinearMap)).comp
      ((ContinuousLinearMap.apply ℝ (⨂[ℝ]^n V) φ₀).toLinearMap.comp
        (TensorProduct.contractStrongDual ℝ V (⨂[ℝ]^n V)))
  let rhs : V ⊗[ℝ] ⨂[ℝ]^n V →ₗ[ℝ] ℝ :=
    (PiTensorProduct.dualDistrib (⨂ₜ[ℝ] k, ContinuousLinearMap.toLinearMap
      (Fin.cons (α := fun _ ↦ StrongDual ℝ V) φ₀ ψ k))).comp
      (PiTensorProduct.finConsEquiv ℝ (fun _ : Fin (n + 1) ↦ V)).toLinearMap
  rw [PiTensorProduct.algebraicDualEval_eq_dualDistrib_tprod,
    PiTensorProduct.algebraicDualEval_eq_dualDistrib_tprod]
  suffices lhs = rhs from LinearMap.congr_fun this x
  apply TensorProduct.ext'; intro a w
  induction w using PiTensorProduct.induction_on with
  | smul_tprod r m => simp [lhs, rhs, TensorProduct.tmul_smul, Fin.prod_univ_succ]
  | add w₁ w₂ hw₁ hw₂ => simp [TensorProduct.tmul_add, map_add, hw₁, hw₂]

/-- Definiteness of `TensorPower.injectiveSeminorm` on any real normed space `V`:
`injectiveSeminorm V n v = 0 ↔ v = 0` for all `n : ℕ` and `v : ⨂[ℝ]^n V`. -/
@[simp, grind =]
theorem injectiveSeminorm_eq_zero_iff (n : ℕ) (v : ⨂[ℝ]^n V) :
    injectiveSeminorm V n v = 0 ↔ v = 0 := by
  refine ⟨?_, fun hv ↦ hv ▸ map_zero _⟩
  induction n with
  | zero =>
    intro hv
    rw [(isAdmissibleNorm_injectiveSeminorm V).zero_eq, norm_eq_zero] at hv
    exact (PiTensorProduct.isEmptyEquiv (Fin 0)).injective (hv.trans (map_zero _).symm)
  | succ n ih =>
    intro hv
    let e := PiTensorProduct.finConsEquiv ℝ (fun _ : Fin (n + 1) ↦ V)
    let x : V ⊗[ℝ] ⨂[ℝ]^n V := e.symm v
    have hex : e x = v := e.apply_symm_apply v
    have hcontract_unit : ∀ φ₀ : StrongDual ℝ V, ‖φ₀‖ ≤ 1 →
        TensorProduct.contractStrongDual ℝ V (⨂[ℝ]^n V) x φ₀ = 0 := fun φ₀ hφ₀ ↦ ih _ <|
      le_antisymm ((injectiveSeminorm_le_iff V).mpr fun ψ hψ ↦ by
        rw [algebraicDualEval_contractStrongDual_finCons V x φ₀ ψ, hex]
        exact (abs_algebraicDualEval_le_injectiveSeminorm V v
          (Fin.cons (α := fun _ ↦ StrongDual ℝ V) φ₀ ψ) (Fin.cases hφ₀ hψ)).trans hv.le)
        (apply_nonneg _ _)
    have hcontract_zero : TensorProduct.contractStrongDual ℝ V (⨂[ℝ]^n V) x = 0 := by
      ext φ₀
      by_cases h0 : φ₀ = 0
      · subst h0; simp
      · have hnorm : ‖φ₀‖ ≠ 0 := norm_ne_zero_iff.mpr h0
        let φ₁ : StrongDual ℝ V := (‖φ₀‖)⁻¹ • φ₀
        have hφ₁_norm : ‖φ₁‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnorm]
        have hφ₀_eq : φ₀ = ‖φ₀‖ • φ₁ := by simp [φ₁, smul_smul, mul_inv_cancel₀ hnorm]
        rw [hφ₀_eq, map_smul, hcontract_unit φ₁ hφ₁_norm, smul_zero, zero_apply]
    have hx0 : x = 0 := TensorProduct.contractStrongDual_injective
      (hcontract_zero.trans (map_zero _).symm)
    rw [← hex, hx0, map_zero]

end Injective

/-! ### Sandwich inequality and automatic definiteness of admissible norms -/

namespace IsAdmissibleNorm

section SandwichAndDefiniteness

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)}

private noncomputable def liftStrongDualTuple (hν : IsAdmissibleNorm ν) :
    ∀ {n : ℕ}, (Fin n → StrongDual ℝ V) → StrongDual ℝ (ν n).Pre
  | 0, _ => hν.levelZeroLinearIsometryEquiv.toLinearIsometry.toContinuousLinearMap
  | n + 1, φ =>
      StrongDual.tensorPowerMul hν
        (hν.liftStrongDualTuple (fun i : Fin n ↦ φ i.castSucc))
        ((φ (Fin.last n)).comp
          hν.levelOneLinearIsometryEquiv.toLinearIsometry.toContinuousLinearMap)

private lemma liftStrongDualTuple_toPre (hν : IsAdmissibleNorm ν) :
    ∀ {n : ℕ} (φ : Fin n → StrongDual ℝ V) (v : ⨂[ℝ]^n V),
      hν.liftStrongDualTuple φ ((ν n).toPre v) =
        PiTensorProduct.algebraicDualEval v (fun i ↦ (φ i).toLinearMap)
  | 0, φ, v => by
      obtain ⟨r, rfl⟩ := (TensorPower.algebraMap₀ (R := ℝ) (M := V)).surjective v
      have hr : PiTensorProduct.isEmptyEquiv (Fin 0) (TensorPower.algebraMap₀ (M := V) r) = r :=
        (PiTensorProduct.isEmptyEquiv (Fin 0)).apply_symm_apply r
      change hν.levelZeroLinearIsometryEquiv ((ν 0).toPre (TensorPower.algebraMap₀ r)) = _
      rw [hν.levelZeroLinearIsometryEquiv_toPre, hr,
        TensorPower.algebraMap₀_eq_smul_one, TensorPower.gOne_def, map_smul, smul_apply,
        PiTensorProduct.algebraicDualEval_tprod]; simp
  | n + 1, φ, v => by
      let lhs : (⨂[ℝ]^(n + 1) V) →ₗ[ℝ] ℝ :=
        (hν.liftStrongDualTuple φ).toLinearMap.comp (ν (n + 1)).toPre.toLinearMap
      let rhs : (⨂[ℝ]^(n + 1) V) →ₗ[ℝ] ℝ :=
        PiTensorProduct.dualDistrib (⨂ₜ[ℝ] i, (φ i).toLinearMap)
      suffices lhs = rhs by
        rw [PiTensorProduct.algebraicDualEval_eq_dualDistrib_tprod]
        exact LinearMap.congr_fun this v
      ext a
      simp only [LinearMap.compMultilinearMap_apply, lhs, rhs, LinearMap.comp_apply,
        ContinuousLinearMap.coe_coe, LinearEquiv.coe_coe, PiTensorProduct.dualDistrib_apply]
      let a₁ : Fin n → V := fun i ↦ a i.castSucc
      let a₂ : Fin 1 → V := fun _ ↦ a (Fin.last n)
      have happ : Fin.append a₁ a₂ = a := by
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · change Fin.append a₁ a₂ (Fin.natAdd n 0) = a (Fin.last n); rw [Fin.append_right]
        · change Fin.append a₁ a₂ (Fin.castAdd 1 j) = a j.castSucc; rw [Fin.append_left]
      conv_lhs => rw [← happ, ← TensorPower.tprod_mul_tprod]
      change StrongDual.tensorPowerMul hν
          (hν.liftStrongDualTuple (fun i : Fin n ↦ φ i.castSucc))
          ((φ (Fin.last n)).comp
            hν.levelOneLinearIsometryEquiv.toLinearIsometry.toContinuousLinearMap)
          ((ν (n + 1)).toPre (GradedMonoid.GMul.mul (A := fun k ↦ ⨂[ℝ]^k V)
            (PiTensorProduct.tprod ℝ a₁) (PiTensorProduct.tprod ℝ a₂))) = ∏ i, φ i (a i)
      rw [StrongDual.tensorPowerMul_toPre_gMul,
        hν.liftStrongDualTuple_toPre (fun i : Fin n ↦ φ i.castSucc) (PiTensorProduct.tprod ℝ a₁),
        PiTensorProduct.algebraicDualEval_tprod, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
        hν.levelOneLinearIsometryEquiv_toPre, PiTensorProduct.subsingletonEquiv_apply_tprod,
        Fin.prod_univ_castSucc]; rfl

private lemma norm_liftStrongDualTuple_le (hν : IsAdmissibleNorm ν) :
    ∀ {n : ℕ} (φ : Fin n → StrongDual ℝ V), ‖hν.liftStrongDualTuple φ‖ ≤ ∏ i, ‖φ i‖
  | 0, _ => by
      rw [Finset.univ_eq_empty, Finset.prod_empty]
      exact hν.levelZeroLinearIsometryEquiv.toLinearIsometry.norm_toContinuousLinearMap_le
  | n + 1, φ => by
      change ‖StrongDual.tensorPowerMul hν _ _‖ ≤ _
      rw [StrongDual.norm_tensorPowerMul, Fin.prod_univ_castSucc]
      refine mul_le_mul (hν.norm_liftStrongDualTuple_le _) ?_
        (ContinuousLinearMap.opNorm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul_of_nonneg_left
          hν.levelOneLinearIsometryEquiv.toLinearIsometry.norm_toContinuousLinearMap_le
          (norm_nonneg _)).trans_eq (_root_.mul_one _))

/-- **Ryan's lower sandwich bound**: every admissible tensor-power norm family `ν` dominates
`TensorPower.injectiveSeminorm V` across all degrees `n : ℕ`. -/
theorem injectiveSeminorm_le (hν : IsAdmissibleNorm ν) (n : ℕ) (v : ⨂[ℝ]^n V) :
    injectiveSeminorm V n v ≤ ν n v := by
  rw [injectiveSeminorm_le_iff V]
  intro φ hφ
  rw [← hν.liftStrongDualTuple_toPre φ v, ← Real.norm_eq_abs]
  exact ((hν.liftStrongDualTuple φ).le_opNorm _).trans <|
    (Seminorm.norm_toPre (ν n) v ▸ mul_le_mul_of_nonneg_right
      (hν.norm_liftStrongDualTuple_le φ) (apply_nonneg _ _)).trans <|
      (mul_le_mul_of_nonneg_right
        (Finset.prod_le_one₀ (fun i _ ↦ norm_nonneg (φ i)) fun i _ ↦ hφ i)
        (apply_nonneg _ _)).trans_eq (_root_.one_mul _)

/-- **Ryan's upper sandwich bound**: every admissible tensor-power norm family `ν` is dominated by
`TensorPower.projectiveSeminorm V` across all degrees `n : ℕ`. -/
theorem le_projectiveSeminorm (hν : IsAdmissibleNorm ν) (n : ℕ) (v : ⨂[ℝ]^n V) :
    ν n v ≤ projectiveSeminorm V n v := by
  rw [projectiveSeminorm_eq_projectiveSeminormOf]
  exact ((PiTensorProduct.le_projectiveSeminormOf_iff _ _).mpr fun a ↦ (hν.tprod_eq n a).le) v

/-- Every admissible tensor-power seminorm `ν n` on a real normed space `V` is automatically a
definite norm: `ν n v = 0 ↔ v = 0`. -/
theorem eq_zero_iff (hν : IsAdmissibleNorm ν) (n : ℕ) (v : ⨂[ℝ]^n V) :
    ν n v = 0 ↔ v = 0 :=
  ⟨fun hv ↦ (injectiveSeminorm_eq_zero_iff V n v).mp <|
    le_antisymm ((hν.injectiveSeminorm_le n v).trans hv.le) (apply_nonneg _ _),
    fun hv ↦ hv ▸ map_zero _⟩

/-- Bundled `NormedAddCommGroup` structure on `(ν n).Pre` for an admissible tensor-power norm
family `ν`, kept as an `@[instance_reducible]` definition rather than a global instance so
`SeminormedAddCommGroup (ν n).Pre` synthesis remains diamond-free. -/
@[instance_reducible]
noncomputable def normedAddCommGroupPre (hν : IsAdmissibleNorm ν) (n : ℕ) :
    NormedAddCommGroup (ν n).Pre :=
  NormedAddCommGroup.ofSeparation fun x hx ↦
    Seminorm.Pre.ext ((hν.eq_zero_iff n x.toCarrier).mp hx)

/-- `(ν n).Pre` is `T0Space` (hence Hausdorff) whenever `ν` is an admissible tensor-power norm
family. -/
theorem t0SpacePre (hν : IsAdmissibleNorm ν) (n : ℕ) : T0Space (ν n).Pre := by
  rw [t0Space_iff_inseparable]
  intro x y hxy
  rw [Metric.inseparable_iff, dist_eq_norm, Seminorm.Pre.norm_def] at hxy
  exact Seminorm.Pre.ext (sub_eq_zero.mp ((hν.eq_zero_iff n _).mp hxy))

end SandwichAndDefiniteness

end IsAdmissibleNorm

/-! ### Hilbert / inner-product tensor-power norm -/

section Hilbert

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Symmetric positive-semidefinite bilinear form `⟨·, ·⟩_{V^{\otimes n}}` on `⨂[ℝ]^n V` extending
the inner product of `V` via `⟨u₁ ⊗ ⋯ ⊗ uₙ, w₁ ⊗ ⋯ ⊗ wₙ⟩ = ∏ s, ⟪u s, w s⟫_ℝ`. -/
noncomputable def innerBilin (n : ℕ) : LinearMap.BilinForm ℝ (⨂[ℝ]^n V) :=
  PiTensorProduct.piTensorBilin (fun _ : Fin n ↦ innerₗ V)

/-- Definitional unfolding of `TensorPower.innerBilin`. -/
theorem innerBilin_def (n : ℕ) :
    innerBilin V n = PiTensorProduct.piTensorBilin (fun _ : Fin n ↦ innerₗ V) := rfl

/-- Pure-tensor evaluation formula `⟨⨂ₜ a, ⨂ₜ b⟩ = ∏ s, ⟪a s, b s⟫_ℝ` for `TensorPower.innerBilin`.
-/
@[simp, grind =]
theorem innerBilin_tprod_tprod {n : ℕ} (a b : Fin n → V) :
    innerBilin V n (PiTensorProduct.tprod ℝ a) (PiTensorProduct.tprod ℝ b) =
      ∏ s : Fin n, ⟪a s, b s⟫_ℝ := by simp [innerBilin_def]

/-- `TensorPower.innerBilin V n` is symmetric. -/
theorem isSymm_innerBilin (n : ℕ) : (innerBilin V n).IsSymm :=
  PiTensorProduct.isSymm_piTensorBilin fun _ ↦ ⟨fun x y ↦ real_inner_comm y x⟩

/-- `TensorPower.innerBilin V n` is symmetric and positive semidefinite. -/
theorem isPosSemidef_innerBilin (n : ℕ) : (innerBilin V n).IsPosSemidef :=
  PiTensorProduct.isPosSemidef_piTensorBilin fun _ ↦
    ⟨⟨fun x y ↦ real_inner_comm y x⟩, ⟨fun _ ↦ real_inner_self_nonneg⟩⟩

/-- Reindexing tensor factors by a permutation `ρ : Equiv.Perm (Fin n)` preserves
`TensorPower.innerBilin`. -/
@[simp, grind =]
theorem innerBilin_reindex (n : ℕ) (ρ : Equiv.Perm (Fin n)) (u w : ⨂[ℝ]^n V) :
    innerBilin V n (PiTensorProduct.reindex ℝ (fun _ ↦ V) ρ u)
        (PiTensorProduct.reindex ℝ (fun _ ↦ V) ρ w) = innerBilin V n u w := by
  let T := (PiTensorProduct.reindex ℝ (fun _ : Fin n ↦ V) ρ).toLinearMap
  suffices (innerBilin V n).comp T T = innerBilin V n from LinearMap.congr_fun₂ this u w
  ext a b
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.BilinForm.comp_apply, T,
    LinearEquiv.coe_coe, PiTensorProduct.reindex_tprod, innerBilin_tprod_tprod]
  exact Equiv.prod_comp ρ.symm (fun s ↦ ⟪a s, b s⟫_ℝ)

/-- Multiplicativity of `TensorPower.innerBilin` across graded tensor products. -/
@[simp, grind =]
theorem innerBilin_gMul_gMul {n m : ℕ} (v₁ v₂ : ⨂[ℝ]^n V) (w₁ w₂ : ⨂[ℝ]^m V) :
    innerBilin V (n + m)
        (GradedMonoid.GMul.mul (A := fun k ↦ ⨂[ℝ]^k V) v₁ w₁)
        (GradedMonoid.GMul.mul (A := fun k ↦ ⨂[ℝ]^k V) v₂ w₂) =
      innerBilin V n v₁ v₂ * innerBilin V m w₁ w₂ := by
  rw [TensorPower.gMul_def, TensorPower.gMul_def]
  induction v₁ using PiTensorProduct.induction_on with
  | smul_tprod r₁ a₁ =>
    induction v₂ using PiTensorProduct.induction_on with
    | smul_tprod r₂ a₂ =>
      induction w₁ using PiTensorProduct.induction_on with
      | smul_tprod s₁ b₁ =>
        induction w₂ using PiTensorProduct.induction_on with
        | smul_tprod s₂ b₂ =>
          rw [TensorProduct.smul_tmul_smul, TensorProduct.smul_tmul_smul,
            TensorPower.mulEquiv.map_smul, TensorPower.mulEquiv.map_smul,
            ← TensorPower.gMul_def, ← TensorPower.gMul_def,
            TensorPower.tprod_mul_tprod, TensorPower.tprod_mul_tprod]
          simp only [LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right,
            innerBilin_tprod_tprod, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
          ring
        | add y₁ y₂ hy₁ hy₂ =>
          rw [TensorProduct.tmul_add, map_add, LinearMap.BilinForm.add_right, hy₁, hy₂,
            LinearMap.BilinForm.add_right, mul_add]
      | add x₁ x₂ hx₁ hx₂ =>
        rw [TensorProduct.tmul_add, map_add, LinearMap.BilinForm.add_left, hx₁, hx₂,
          LinearMap.BilinForm.add_left, mul_add]
    | add u₁ u₂ hu₁ hu₂ =>
      rw [TensorProduct.add_tmul, map_add, LinearMap.BilinForm.add_right, hu₁, hu₂,
        LinearMap.BilinForm.add_right, add_mul]
  | add z₁ z₂ hz₁ hz₂ =>
    rw [TensorProduct.add_tmul, map_add, LinearMap.BilinForm.add_left, hz₁, hz₂,
      LinearMap.BilinForm.add_left, add_mul]

/-- The **Hilbert tensor-power seminorm** `u ↦ √(innerBilin V n u u)` on `⨂[ℝ]^n V`. -/
noncomputable def hilbertSeminorm (n : ℕ) : Seminorm ℝ (⨂[ℝ]^n V) where
  toFun u := Real.sqrt (innerBilin V n u u)
  map_zero' := by simp
  add_le' := (isPosSemidef_innerBilin V n).sqrt_self_add_le
  neg' u := by simp
  smul' c u := by simpa only [Real.norm_eq_abs] using (innerBilin V n).sqrt_self_smul c u

/-- Definitional unfolding of `TensorPower.hilbertSeminorm`. -/
theorem hilbertSeminorm_def (n : ℕ) :
    ⇑(hilbertSeminorm V n) = fun u ↦ Real.sqrt (innerBilin V n u u) := rfl

/-- Evaluating `TensorPower.hilbertSeminorm V n` at `u` returns `√(innerBilin V n u u)`. -/
@[simp, grind =]
theorem hilbertSeminorm_apply (n : ℕ) (u : ⨂[ℝ]^n V) :
    hilbertSeminorm V n u = Real.sqrt (innerBilin V n u u) := rfl

/-- `TensorPower.hilbertSeminorm V n` satisfies the parallelogram identity (`Seminorm.IsHilbert`),
inducing an `InnerProductSpace ℝ` structure on `(hilbertSeminorm V n).LocalCompletion`. -/
theorem isHilbert_hilbertSeminorm (n : ℕ) : (hilbertSeminorm V n).IsHilbert := by
  rw [Seminorm.isHilbert_iff]; intro x y
  have hpsd := isPosSemidef_innerBilin V n
  rw [hilbertSeminorm_apply, hilbertSeminorm_apply, hilbertSeminorm_apply, hilbertSeminorm_apply,
    Real.mul_self_sqrt (hpsd.nonneg (x + y)), Real.mul_self_sqrt (hpsd.nonneg (x - y)),
    Real.mul_self_sqrt (hpsd.nonneg x), Real.mul_self_sqrt (hpsd.nonneg y)]
  simp only [LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right,
    LinearMap.BilinForm.sub_left, LinearMap.BilinForm.sub_right, hpsd.isSymm.eq y x]; ring

private lemma innerBilin_mapIncl_const (U : Submodule ℝ V) (k : ℕ) (x y : ⨂[ℝ]^k U) :
    innerBilin V k (PiTensorProduct.mapIncl (fun _ : Fin k ↦ U) x)
        (PiTensorProduct.mapIncl (fun _ : Fin k ↦ U) y) = innerBilin U k x y := by
  rw [innerBilin_def, innerBilin_def, PiTensorProduct.piTensorBilin_mapIncl]; rfl

private lemma exists_riesz_repr_of_finiteDimensional (U : Submodule ℝ V) [FiniteDimensional ℝ U]
    (k : ℕ) {f : Module.Dual ℝ (⨂[ℝ]^k U)} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x : ⨂[ℝ]^k U, |f x| ≤ C * hilbertSeminorm U k x) :
    ∃ w : ⨂[ℝ]^k U, (∀ x : ⨂[ℝ]^k U, f x = innerBilin U k w x) ∧
      hilbertSeminorm U k w ≤ C := by
  have : FiniteDimensional ℝ (⨂[ℝ]^k U) :=
    Module.Finite.of_basis (Basis.piTensorProduct (fun _ : Fin k ↦ Module.finBasis ℝ U))
  let hL := isPosSemidef_innerBilin U k
  let B := hL.oneZeroOrthoBasis
  have hB := hL.isOneZeroOrthoBasis_oneZeroOrthoBasis
  let w : ⨂[ℝ]^k U := ∑ s : Fin (Module.finrank ℝ (⨂[ℝ]^k U)), f (B s) • B s
  have hw_eval : ∀ x : ⨂[ℝ]^k U, f x = innerBilin U k w x := by
    have hbasis : ∀ s, f (B s) = innerBilin U k w (B s) := fun s ↦ by
      simp only [w, LinearMap.BilinForm.sum_left, LinearMap.BilinForm.smul_left]
      rw [Finset.sum_eq_single s]
      · rcases hB.self_eq_one_or_zero s with h1 | h0
        · change f (B s) = f (B s) * innerBilin U k (B s) (B s); rw [h1, _root_.mul_one]
        · have habs := hf (B s)
          rw [hilbertSeminorm_apply, h0, Real.sqrt_zero, mul_zero] at habs
          change f (B s) = f (B s) * innerBilin U k (B s) (B s)
          rw [h0, mul_zero, abs_nonpos_iff.mp habs]
      · exact fun r _ hrs ↦ by rw [hB.isOrthoᵢ hrs, mul_zero]
      · exact fun hs ↦ absurd (Finset.mem_univ s) hs
    intro x
    conv_lhs => rw [← B.sum_repr x]
    conv_rhs => rw [← B.sum_repr x]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [hbasis s]
  refine ⟨w, hw_eval, ?_⟩
  by_cases hw0 : hilbertSeminorm U k w = 0
  · rw [hw0]; exact hC
  · have hw_pos : 0 < hilbertSeminorm U k w := lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm hw0)
    have hself : hilbertSeminorm U k w * hilbertSeminorm U k w = f w := by
      rw [hilbertSeminorm_apply, Real.mul_self_sqrt (hL.nonneg w), hw_eval w]
    exact le_of_mul_le_mul_right (hself.le.trans ((le_abs_self _).trans (hf w))) hw_pos

/-- The Hilbert tensor-power norm family `TensorPower.hilbertSeminorm V` is admissible on every
real inner product space `V` (without assuming `CompleteSpace V` or `FiniteDimensional ℝ V`). -/
theorem isAdmissibleNorm_hilbertSeminorm : IsAdmissibleNorm (hilbertSeminorm V) where
  zero_eq u := by
    obtain ⟨r, rfl⟩ := (TensorPower.algebraMap₀ (R := ℝ) (M := V)).surjective u
    have hr : PiTensorProduct.isEmptyEquiv (Fin 0) (TensorPower.algebraMap₀ (M := V) r) = r :=
      (PiTensorProduct.isEmptyEquiv (Fin 0)).apply_symm_apply r
    rw [hr, hilbertSeminorm_apply,
      TensorPower.algebraMap₀_eq_smul_one, TensorPower.gOne_def,
      LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, innerBilin_tprod_tprod,
      Finset.univ_eq_empty, Finset.prod_empty, _root_.mul_one, ← sq, Real.sqrt_sq_eq_abs,
      Real.norm_eq_abs]
  one_eq u := by
    obtain ⟨x, rfl⟩ := (PiTensorProduct.subsingletonEquiv (R := ℝ) (s := fun _ : Fin 1 ↦ V)
      (0 : Fin 1)).symm.surjective u
    rw [LinearEquiv.apply_symm_apply, PiTensorProduct.subsingletonEquiv_symm_apply',
      hilbertSeminorm_apply, innerBilin_tprod_tprod, Fin.prod_univ_one,
      real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg x)]
  reindex_eq n ρ v := by rw [hilbertSeminorm_apply, hilbertSeminorm_apply, innerBilin_reindex]
  mul_le {_n _m} _ _ v w := by
    rw [hilbertSeminorm_apply, hilbertSeminorm_apply, hilbertSeminorm_apply, innerBilin_gMul_gMul,
      Real.sqrt_mul ((isPosSemidef_innerBilin V _n).nonneg v)]
  dual_mul_le {_n _m} _ _ φ σ u := by
    let φ₀ := φ.toLinearMap.comp (hilbertSeminorm V _n).toPre.toLinearMap
    let σ₀ := σ.toLinearMap.comp (hilbertSeminorm V _m).toPre.toLinearMap
    obtain ⟨Ufam, hFG, u₁, rfl⟩ := PiTensorProduct.exists_fg_submodule_mapIncl_eq u
    have hU_fg : (Finset.univ.sup Ufam).FG := by
      classical
      exact Finset.induction_on (motive := fun s ↦ (s.sup Ufam).FG) Finset.univ Submodule.fg_bot
        fun i s _ hs ↦ by rw [Finset.sup_insert]; exact (hFG i).sup hs
    let U : Submodule ℝ V := Finset.univ.sup Ufam
    have : FiniteDimensional ℝ U := Module.Finite.iff_fg.mpr hU_fg
    let u₀ : ⨂[ℝ]^(_n + _m) U := PiTensorProduct.map
      (fun i ↦ Submodule.inclusion (Finset.le_sup (f := Ufam) (Finset.mem_univ i))) u₁
    have hu₀ : PiTensorProduct.mapIncl (fun _ : Fin (_n + _m) ↦ U) u₀ =
        PiTensorProduct.mapIncl Ufam u₁ := by
      simp only [u₀, PiTensorProduct.mapIncl, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
      rfl
    rw [← hu₀]
    have hφ_sub : ∀ x : ⨂[ℝ]^_n U,
        |φ₀ (PiTensorProduct.mapIncl (fun _ : Fin _n ↦ U) x)| ≤ ‖φ‖ * hilbertSeminorm U _n x :=
      fun x ↦ by
        have h1 := φ.le_opNorm ((hilbertSeminorm V _n).toPre
          (PiTensorProduct.mapIncl (fun _ : Fin _n ↦ U) x))
        rwa [Real.norm_eq_abs, Seminorm.norm_toPre, hilbertSeminorm_apply,
          innerBilin_mapIncl_const] at h1
    have hσ_sub : ∀ y : ⨂[ℝ]^_m U,
        |σ₀ (PiTensorProduct.mapIncl (fun _ : Fin _m ↦ U) y)| ≤ ‖σ‖ * hilbertSeminorm U _m y :=
      fun y ↦ by
        have h1 := σ.le_opNorm ((hilbertSeminorm V _m).toPre
          (PiTensorProduct.mapIncl (fun _ : Fin _m ↦ U) y))
        rwa [Real.norm_eq_abs, Seminorm.norm_toPre, hilbertSeminorm_apply,
          innerBilin_mapIncl_const] at h1
    obtain ⟨wφ, hwφ_eq, hwφ_le⟩ := exists_riesz_repr_of_finiteDimensional V U _n
      (f := φ₀.comp (PiTensorProduct.mapIncl (fun _ : Fin _n ↦ U))) (norm_nonneg φ) hφ_sub
    obtain ⟨wσ, hwσ_eq, hwσ_le⟩ := exists_riesz_repr_of_finiteDimensional V U _m
      (f := σ₀.comp (PiTensorProduct.mapIncl (fun _ : Fin _m ↦ U))) (norm_nonneg σ) hσ_sub
    let wφσ := GradedMonoid.GMul.mul (A := fun k ↦ ⨂[ℝ]^k U) wφ wσ
    have hpair : (TensorPower.dualMul φ₀ σ₀).comp
          (PiTensorProduct.mapIncl (fun _ : Fin (_n + _m) ↦ U)) =
        innerBilin U (_n + _m) wφσ := by
      suffices ((TensorPower.dualMul φ₀ σ₀).comp
          (PiTensorProduct.mapIncl (fun _ : Fin (_n + _m) ↦ U))).comp
            TensorPower.mulEquiv.toLinearMap =
          (innerBilin U (_n + _m) wφσ).comp TensorPower.mulEquiv.toLinearMap by
        refine LinearMap.ext fun z ↦ ?_
        simpa using LinearMap.congr_fun this (TensorPower.mulEquiv.symm z)
      apply TensorProduct.ext'; intro x y
      have hmap : PiTensorProduct.mapIncl (fun _ : Fin (_n + _m) ↦ U)
          (TensorPower.mulEquiv (x ⊗ₜ[ℝ] y)) = TensorPower.mulEquiv
            (PiTensorProduct.mapIncl (fun _ : Fin _n ↦ U) x ⊗ₜ[ℝ]
              PiTensorProduct.mapIncl (fun _ : Fin _m ↦ U) y) := by
        simpa only [PiTensorProduct.mapIncl, LinearMap.comp_apply, LinearEquiv.coe_coe,
          TensorProduct.map_tmul] using
          (LinearMap.congr_fun (TauCeti.TensorPower.mulEquiv_comp_map_const _n _m U.subtype)
            (x ⊗ₜ[ℝ] y)).symm
      conv_lhs => rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, hmap,
        TensorPower.dualMul_mulEquiv_tmul]
      conv_rhs => rw [LinearMap.comp_apply, LinearEquiv.coe_coe, ← TensorPower.gMul_def,
        innerBilin_gMul_gMul]
      rw [← hwφ_eq x, ← hwσ_eq y]
      rfl
    rw [show TensorPower.dualMul φ₀ σ₀ (PiTensorProduct.mapIncl (fun _ ↦ U) u₀) =
        innerBilin U (_n + _m) wφσ u₀ from LinearMap.congr_fun hpair u₀,
      hilbertSeminorm_apply, innerBilin_mapIncl_const V U (_n + _m) u₀ u₀]
    refine ((isPosSemidef_innerBilin U (_n + _m)).abs_apply_le_sqrt_mul_sqrt _ _).trans ?_
    rw [innerBilin_gMul_gMul, Real.sqrt_mul ((isPosSemidef_innerBilin U _n).nonneg wφ),
      ← hilbertSeminorm_apply, ← hilbertSeminorm_apply]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hwφ_le hwσ_le (apply_nonneg _ _) (norm_nonneg φ)) (Real.sqrt_nonneg _)

end Hilbert

/-! ### Non-vacuity, negative witnesses, and strict separation in degree `2` -/

section WitnessesAndSeparation

/-- Negative witness: the zero seminorm family is never admissible on any real normed space `V`. -/
theorem not_isAdmissibleNorm_zero (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ¬ IsAdmissibleNorm (fun n : ℕ ↦ (0 : Seminorm ℝ (⨂[ℝ]^n V))) := by
  intro h; have h1 := h.gOne_norm; simp at h1

/-- Negative witness on any nontrivial real normed space `V`: keeping degrees `0` and `1`
normalized while scaling the projective norm by `2` for `n ≥ 2` violates admissibility. -/
theorem not_isAdmissibleNorm_two_smul_ge_two (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Nontrivial V] :
    ¬ IsAdmissibleNorm (fun n : ℕ ↦
      if n ≤ 1 then projectiveSeminorm V n else (2 : NNReal) • projectiveSeminorm V n) := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have h2 := h.tprodPow_eq 2 x
  have hproj := (isAdmissibleNorm_projectiveSeminorm V).tprodPow_eq 2 x
  have hcond : ¬ (2 : ℕ) ≤ 1 := by decide
  simp only [hcond, ↓reduceIte, smul_apply, NNReal.smul_def, NNReal.coe_ofNat,
    smul_eq_mul, hproj] at h2
  linarith

/-- Strict separation of the injective, Hilbert, and projective admissible tensor-power norms on
`E = EuclideanSpace ℝ (Fin 2)` at degree `n = 2`: on `ω = e₀ ⊗ e₀ + e₁ ⊗ e₁`,
`injectiveSeminorm E 2 ω = 1 < hilbertSeminorm E 2 ω = √2 < projectiveSeminorm E 2 ω = 2`. -/
theorem injective_lt_hilbert_lt_projective_euclideanSpace_fin_two :
    let E := EuclideanSpace ℝ (Fin 2)
    let e₀ : E := EuclideanSpace.single 0 1
    let e₁ : E := EuclideanSpace.single 1 1
    let ω : ⨂[ℝ]^2 E := TensorPower.tprodPow ℝ 2 e₀ + TensorPower.tprodPow ℝ 2 e₁
    injectiveSeminorm E 2 ω = 1 ∧
      hilbertSeminorm E 2 ω = Real.sqrt 2 ∧
      projectiveSeminorm E 2 ω = 2 ∧
      injectiveSeminorm E 2 ω < hilbertSeminorm E 2 ω ∧
      hilbertSeminorm E 2 ω < projectiveSeminorm E 2 ω := by
  intro E e₀ e₁ ω
  have he₀₀ : ⟪e₀, e₀⟫_ℝ = 1 := by rw [EuclideanSpace.inner_single_left]; simp [e₀]
  have he₁₁ : ⟪e₁, e₁⟫_ℝ = 1 := by rw [EuclideanSpace.inner_single_left]; simp [e₁]
  have he₀₁ : ⟪e₀, e₁⟫_ℝ = 0 := by rw [EuclideanSpace.inner_single_left]; simp [e₁]
  have he₁₀ : ⟪e₁, e₀⟫_ℝ = 0 := by rw [EuclideanSpace.inner_single_left]; simp [e₀]
  have hne₀ : ‖e₀‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg e₀), ← real_inner_self_eq_norm_sq, he₀₀, Real.sqrt_one]
  have hne₁ : ‖e₁‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg e₁), ← real_inner_self_eq_norm_sq, he₁₁, Real.sqrt_one]
  have hhilb : hilbertSeminorm E 2 ω = Real.sqrt 2 := by
    rw [hilbertSeminorm_apply]; congr 1
    simp only [ω, TensorPower.tprodPow_def, LinearMap.BilinForm.add_left,
      LinearMap.BilinForm.add_right, innerBilin_tprod_tprod, Fin.prod_univ_two,
      he₀₀, he₁₁, he₀₁, he₁₀]; norm_num
  have hinj : injectiveSeminorm E 2 ω = 1 := by
    refine le_antisymm ((injectiveSeminorm_le_iff E).mpr fun φ hφ ↦ ?_) ?_
    · have hsq : ∀ ψ : StrongDual ℝ E, ‖ψ‖ ≤ 1 → (ψ e₀) ^ 2 + (ψ e₁) ^ 2 ≤ 1 := fun ψ hψ ↦ by
        let z : E := ψ e₀ • e₀ + ψ e₁ • e₁
        have hz_sq : ‖z‖ ^ 2 = (ψ e₀) ^ 2 + (ψ e₁) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq]
          simp only [z, inner_add_left, inner_add_right, real_inner_smul_left,
            real_inner_smul_right, he₀₀, he₁₁, he₀₁, he₁₀]; ring
        have hψz : ψ z = (ψ e₀) ^ 2 + (ψ e₁) ^ 2 := by
          simp only [z, map_add, map_smul, smul_eq_mul]; ring
        have hle : ψ z ≤ ‖z‖ := (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ ψ.le_opNorm z).trans
          ((mul_le_mul_of_nonneg_right hψ (norm_nonneg z)).trans_eq (_root_.one_mul _)))
        have hle_sq : (ψ z) ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (by rw [hψz]; positivity) hle 2
        rw [hψz, hz_sq] at hle_sq; nlinarith
      have h0 := hsq (φ 0) (hφ 0)
      have h1 := hsq (φ 1) (hφ 1)
      simp only [ω, map_add, add_apply, PiTensorProduct.algebraicDualEval_tprodPow,
        Fin.prod_univ_two, ContinuousLinearMap.coe_coe]
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (φ 0 e₀ - φ 1 e₀), sq_nonneg (φ 0 e₁ - φ 1 e₁),
        sq_nonneg (φ 0 e₀ + φ 1 e₀), sq_nonneg (φ 0 e₁ + φ 1 e₁)]
    · let φ₀ : StrongDual ℝ E := innerSL ℝ e₀
      have hφ₀_norm : ‖φ₀‖ ≤ 1 := by rw [innerSL_apply_norm, hne₀]
      have h := abs_algebraicDualEval_le_injectiveSeminorm E ω (fun _ ↦ φ₀) (fun _ ↦ hφ₀_norm)
      have heval : PiTensorProduct.algebraicDualEval ω (fun _ ↦ φ₀.toLinearMap) = 1 := by
        rw [map_add, add_apply, PiTensorProduct.algebraicDualEval_tprodPow,
          PiTensorProduct.algebraicDualEval_tprodPow, Fin.prod_univ_two, Fin.prod_univ_two]
        simp only [φ₀, ContinuousLinearMap.coe_coe, innerSL_apply_apply, he₀₀, he₀₁]; norm_num
      rwa [heval, abs_one] at h
  have hproj : projectiveSeminorm E 2 ω = 2 := by
    refine le_antisymm ?_ ?_
    · calc
        projectiveSeminorm E 2 ω ≤
            projectiveSeminorm E 2 (TensorPower.tprodPow ℝ 2 e₀) +
              projectiveSeminorm E 2 (TensorPower.tprodPow ℝ 2 e₁) := map_add_le_add _ _ _
        _ = ‖e₀‖ ^ 2 + ‖e₁‖ ^ 2 := by
          rw [(isAdmissibleNorm_projectiveSeminorm E).tprodPow_eq,
            (isAdmissibleNorm_projectiveSeminorm E).tprodPow_eq]
        _ = 2 := by rw [hne₀, hne₁]; norm_num
    · let τ : (⨂[ℝ]^2 E) →ₗ[ℝ] ℝ :=
        (TensorProduct.lift (innerₗ E)).comp
          (PiTensorProduct.finTwoEquiv ℝ (fun _ : Fin 2 ↦ E)).toLinearMap
      let q : Seminorm ℝ (⨂[ℝ]^2 E) := (normSeminorm ℝ ℝ).comp τ
      have hq : q ≤ PiTensorProduct.projectiveSeminormOf (fun _ : Fin 2 ↦ normSeminorm ℝ E) :=
        (PiTensorProduct.le_projectiveSeminormOf_iff _ _).mpr fun m ↦ by
          simp only [q, τ, Seminorm.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
            PiTensorProduct.finTwoEquiv_tprod, TensorProduct.lift.tmul, innerₗ_apply_apply,
            coe_normSeminorm, Real.norm_eq_abs, Fin.prod_univ_two]
          exact abs_real_inner_le_norm (m 0) (m 1)
      have hqω : q ω = 2 := by
        simp only [q, τ, ω, TensorPower.tprodPow_def, Seminorm.comp_apply, map_add,
          LinearMap.comp_apply, LinearEquiv.coe_coe, PiTensorProduct.finTwoEquiv_tprod,
          TensorProduct.lift.tmul, innerₗ_apply_apply, he₀₀, he₁₁, coe_normSeminorm,
          Real.norm_eq_abs]; norm_num
      rw [← hqω, projectiveSeminorm_eq_projectiveSeminormOf]
      exact hq ω
  have h1_lt_sqrt2 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  have hsqrt2_lt_2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact ⟨hinj, hhilb, hproj, by rw [hinj, hhilb]; exact h1_lt_sqrt2,
    by rw [hhilb, hproj]; exact hsqrt2_lt_2⟩

end WitnessesAndSeparation

end TensorPower

end Papers.arxiv_2404_06849
