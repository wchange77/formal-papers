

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

public import Papers.arxiv_2404_06849.AdmissibleTensorNorm

/-!
# Symmetric Continuous Linear Maps on Tensor Powers

This module formalizes symmetric continuous linear operators $\mathcal{L}(V^{\otimes l}; W)$ on
admissible tensor powers `(ν l).Pre`, where `ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)` is a family of
tensor-power norms.

## Main declarations

- `ContinuousLinearMap.IsSymmetricTensorPower`: permutation invariance of continuous linear maps
  `(ν l).Pre →L[ℝ] W` under `PiTensorProduct.reindex`, with `_iff`, zero/module closure, and
  automatic symmetry in degrees `0` and `1`.
- `TensorPower.symmetricCLMSubmodule`, `TensorPower.SymmetricCLM`: bundled closed submodule and
  normed vector space of symmetric continuous linear maps on `(ν l).Pre`, with evaluation API
  `evalTensor`, constructor `mkOfBound`, unit-sphere operator norm formula
  `opNorm_eq_sSup_unit_sphere` / `SymmetricCLM.norm_eq_sSup_unit_sphere`, and canonical isometries
  `levelZeroLinearIsometryEquiv`, `levelOneLinearIsometryEquiv`, and `ofRealScalar`.

## Source correspondence

- `main.tex`, Section 2 Part B (lines 1009–1060):
  - `\label{choice_of_op_norm}`: `ContinuousLinearMap.opNorm_eq_sSup_unit_sphere`,
    `TensorPower.SymmetricCLM.norm_eq_sSup_unit_sphere`.
-/

@[expose] public section

open scoped TensorProduct

namespace Papers.arxiv_2404_06849

section SymmetricCLM

namespace ContinuousLinearMap

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A continuous linear map `A : (ν l).Pre →L[ℝ] W` is symmetric on the `l`-th tensor power if it
is invariant under every factor permutation `ρ : Equiv.Perm (Fin l)` acting via
`PiTensorProduct.reindex`. -/
def IsSymmetricTensorPower {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)} {l : ℕ}
    (A : (ν l).Pre →L[ℝ] W) : Prop :=
  ∀ (ρ : Equiv.Perm (Fin l)) (v : ⨂[ℝ]^l V),
    A ((ν l).toPre (PiTensorProduct.reindex ℝ (fun _ ↦ V) ρ v)) = A ((ν l).toPre v)

/-- Definitional unfolding of `ContinuousLinearMap.IsSymmetricTensorPower`. -/
theorem isSymmetricTensorPower_def {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)} {l : ℕ}
    (A : (ν l).Pre →L[ℝ] W) :
    IsSymmetricTensorPower A =
      (∀ (ρ : Equiv.Perm (Fin l)) (v : ⨂[ℝ]^l V),
        A ((ν l).toPre (PiTensorProduct.reindex ℝ (fun _ ↦ V) ρ v)) = A ((ν l).toPre v)) :=
  rfl

@[simp, grind =]
theorem isSymmetricTensorPower_iff {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)} {l : ℕ}
    (A : (ν l).Pre →L[ℝ] W) :
    IsSymmetricTensorPower A ↔
      ∀ (ρ : Equiv.Perm (Fin l)) (v : ⨂[ℝ]^l V),
        A ((ν l).toPre (PiTensorProduct.reindex ℝ (fun _ ↦ V) ρ v)) = A ((ν l).toPre v) :=
  Iff.rfl

/-- The zero continuous linear map is symmetric on every tensor power. -/
theorem isSymmetricTensorPower_zero {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)} {l : ℕ} :
    IsSymmetricTensorPower (0 : (ν l).Pre →L[ℝ] W) := fun _ _ ↦ rfl

/-- Sum of two symmetric continuous linear maps is symmetric. -/
theorem IsSymmetricTensorPower.add {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)} {l : ℕ}
    {A B : (ν l).Pre →L[ℝ] W} (hA : IsSymmetricTensorPower A) (hB : IsSymmetricTensorPower B) :
    IsSymmetricTensorPower (A + B) := fun ρ v ↦ by simp only [add_apply, hA ρ v, hB ρ v]

/-- Negation of a symmetric continuous linear map is symmetric. -/
theorem IsSymmetricTensorPower.neg {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)} {l : ℕ}
    {A : (ν l).Pre →L[ℝ] W} (hA : IsSymmetricTensorPower A) :
    IsSymmetricTensorPower (-A) := fun ρ v ↦ by simp only [neg_apply, hA ρ v]

/-- Difference of two symmetric continuous linear maps is symmetric. -/
theorem IsSymmetricTensorPower.sub {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)} {l : ℕ}
    {A B : (ν l).Pre →L[ℝ] W} (hA : IsSymmetricTensorPower A) (hB : IsSymmetricTensorPower B) :
    IsSymmetricTensorPower (A - B) := fun ρ v ↦ by simp only [sub_apply, hA ρ v, hB ρ v]

/-- Scalar multiple of a symmetric continuous linear map is symmetric. -/
theorem IsSymmetricTensorPower.smul {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)} {l : ℕ} (c : ℝ)
    {A : (ν l).Pre →L[ℝ] W} (hA : IsSymmetricTensorPower A) :
    IsSymmetricTensorPower (c • A) := fun ρ v ↦ by simp only [smul_apply, hA ρ v]

/-- Every continuous linear map on degree `0` is automatically symmetric. -/
theorem isSymmetricTensorPower_zero_deg {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)}
    (A : (ν 0).Pre →L[ℝ] W) : IsSymmetricTensorPower A := fun ρ v ↦ by
  rw [Subsingleton.elim ρ (Equiv.refl _), PiTensorProduct.reindex_refl, LinearEquiv.refl_apply]

/-- Every continuous linear map on degree `1` is automatically symmetric. -/
theorem isSymmetricTensorPower_one_deg {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)}
    (A : (ν 1).Pre →L[ℝ] W) : IsSymmetricTensorPower A := fun ρ v ↦ by
  rw [Subsingleton.elim ρ (Equiv.refl _), PiTensorProduct.reindex_refl, LinearEquiv.refl_apply]

/-- Unit-sphere supremum formula for the operator norm of `A : (ν l).Pre →L[ℝ] W` when `ν` is
admissible and either `l = 0` or `V` is nontrivial. -/
theorem opNorm_eq_sSup_unit_sphere {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)}
    (hν : TensorPower.IsAdmissibleNorm ν) {l : ℕ} (hlV : l = 0 ∨ Nontrivial V)
    (A : (ν l).Pre →L[ℝ] W) :
    ‖A‖ = sSup { r : ℝ | ∃ v : ⨂[ℝ]^l V, ν l v = 1 ∧ r = ‖A ((ν l).toPre v)‖ } := by
  have hv₀ : ∃ v₀ : ⨂[ℝ]^l V, ν l v₀ = 1 := by
    rcases hlV with rfl | hV
    · exact ⟨GradedMonoid.GOne.one (A := fun n ↦ ⨂[ℝ]^n V), hν.gOne_norm⟩
    · obtain ⟨x, hx⟩ := exists_ne (0 : V)
      have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      refine ⟨TensorPower.tprodPow ℝ l (‖x‖⁻¹ • x), ?_⟩
      rw [hν.tprodPow_eq, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hx0,
        one_pow]
  obtain ⟨v₀, hv₀⟩ := hv₀
  refine Eq.symm (csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨_, v₀, hv₀, rfl⟩ ?_ fun ub hub ↦ ?_)
  · rintro _ ⟨v, hv, rfl⟩
    simpa only [Seminorm.norm_toPre, hv, mul_one] using A.le_opNorm ((ν l).toPre v)
  · by_cases hub0 : ub < 0
    · exact ⟨_, ⟨v₀, hv₀, rfl⟩, hub0.trans_le (norm_nonneg _)⟩
    · obtain ⟨x, hx⟩ := A.exists_mul_lt_of_lt_opNorm (not_lt.mp hub0) hub
      have hx0 : ‖x‖ ≠ 0 := fun h0 ↦ by
        rw [h0, mul_zero] at hx
        have hle := A.le_opNorm x
        rw [h0, mul_zero] at hle
        exact absurd (hx.trans_le hle) (lt_irrefl 0)
      have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) hx0.symm
      refine ⟨_, ⟨(‖x‖⁻¹) • x.toCarrier, ?_, rfl⟩, ?_⟩
      · rw [map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_norm, ← Seminorm.Pre.norm_def,
          inv_mul_cancel₀ hx0]
      · have hpre : (ν l).toPre ((‖x‖⁻¹) • x.toCarrier) = (‖x‖⁻¹) • x := by ext; rfl
        rw [hpre, map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
        have hmul := mul_lt_mul_of_pos_left hx (inv_pos.mpr hxpos)
        rwa [mul_left_comm, inv_mul_cancel₀ hx0, mul_one] at hmul

end ContinuousLinearMap

namespace TensorPower

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Submodule of symmetric continuous linear maps `(ν l).Pre →L[ℝ] W`. -/
def symmetricCLMSubmodule (ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V))
    (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] (l : ℕ) :
    Submodule ℝ ((ν l).Pre →L[ℝ] W) where
  carrier := { A : (ν l).Pre →L[ℝ] W | ContinuousLinearMap.IsSymmetricTensorPower A }
  zero_mem' := ContinuousLinearMap.isSymmetricTensorPower_zero
  add_mem' hA hB := hA.add hB
  smul_mem' c _ hA := hA.smul c

/-- Definitional unfolding of `TensorPower.symmetricCLMSubmodule`. -/
theorem symmetricCLMSubmodule_def (ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V))
    (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] (l : ℕ) :
    (symmetricCLMSubmodule ν W l : Set ((ν l).Pre →L[ℝ] W)) =
      { A | ContinuousLinearMap.IsSymmetricTensorPower A } := rfl

@[simp, grind =]
theorem mem_symmetricCLMSubmodule_iff (ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V))
    (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] (l : ℕ) (A : (ν l).Pre →L[ℝ] W) :
    A ∈ symmetricCLMSubmodule ν W l ↔ ContinuousLinearMap.IsSymmetricTensorPower A := Iff.rfl

/-- `TensorPower.symmetricCLMSubmodule ν W l` is a closed submodule of `(ν l).Pre →L[ℝ] W`. -/
theorem isClosed_symmetricCLMSubmodule (ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V))
    (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] (l : ℕ) :
    IsClosed (symmetricCLMSubmodule ν W l : Set ((ν l).Pre →L[ℝ] W)) := by
  have heq : (symmetricCLMSubmodule ν W l : Set ((ν l).Pre →L[ℝ] W)) =
      ⋂ (ρ : Equiv.Perm (Fin l)) (v : ⨂[ℝ]^l V),
        { A : (ν l).Pre →L[ℝ] W |
          A ((ν l).toPre (PiTensorProduct.reindex ℝ (fun _ ↦ V) ρ v)) = A ((ν l).toPre v) } := by
    ext A; simp [Set.mem_iInter]
  rw [heq]
  refine isClosed_iInter fun ρ ↦ isClosed_iInter fun v ↦ isClosed_eq ?_ ?_ <;>
    exact (ContinuousLinearMap.apply ℝ W _).continuous

/-- The normed vector space of symmetric continuous linear maps `(ν l).Pre →L[ℝ] W`. -/
abbrev SymmetricCLM (ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V))
    (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] (l : ℕ) : Type _ :=
  ↥(symmetricCLMSubmodule ν W l)

namespace SymmetricCLM

variable {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)} {W : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] {l : ℕ}

/-- Evaluate a symmetric continuous linear map `A : SymmetricCLM ν W l` on `v : ⨂[ℝ]^l V`. -/
def evalTensor (A : SymmetricCLM ν W l) (v : ⨂[ℝ]^l V) : W := A.1 ((ν l).toPre v)

/-- Definitional unfolding of `TensorPower.SymmetricCLM.evalTensor`. -/
theorem evalTensor_def (A : SymmetricCLM ν W l) (v : ⨂[ℝ]^l V) :
    A.evalTensor v = A.1 ((ν l).toPre v) := rfl

/-- Extensionality for `TensorPower.SymmetricCLM` via tensor evaluation. -/
@[ext]
theorem ext {A B : SymmetricCLM ν W l} (h : ∀ v : ⨂[ℝ]^l V, A.evalTensor v = B.evalTensor v) :
    A = B := by
  apply Subtype.ext; ext x
  obtain ⟨v, rfl⟩ := (ν l).toPre.surjective x
  exact h v

@[simp, grind =]
theorem evalTensor_zero (v : ⨂[ℝ]^l V) : (0 : SymmetricCLM ν W l).evalTensor v = 0 := rfl

@[simp, grind =]
theorem evalTensor_add (A B : SymmetricCLM ν W l) (v : ⨂[ℝ]^l V) :
    (A + B).evalTensor v = A.evalTensor v + B.evalTensor v := rfl

@[simp, grind =]
theorem evalTensor_sub (A B : SymmetricCLM ν W l) (v : ⨂[ℝ]^l V) :
    (A - B).evalTensor v = A.evalTensor v - B.evalTensor v := rfl

@[simp, grind =]
theorem evalTensor_neg (A : SymmetricCLM ν W l) (v : ⨂[ℝ]^l V) :
    (-A).evalTensor v = -A.evalTensor v := rfl

@[simp, grind =]
theorem evalTensor_smul (c : ℝ) (A : SymmetricCLM ν W l) (v : ⨂[ℝ]^l V) :
    (c • A).evalTensor v = c • A.evalTensor v := rfl

@[simp, grind =]
theorem evalTensor_sum {ι : Type*} (s : Finset ι) (A : ι → SymmetricCLM ν W l) (v : ⨂[ℝ]^l V) :
    (∑ i ∈ s, A i).evalTensor v = ∑ i ∈ s, (A i).evalTensor v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

@[simp, grind =]
theorem evalTensor_tensor_zero (A : SymmetricCLM ν W l) : A.evalTensor 0 = 0 := by
  simp [evalTensor_def]

@[simp, grind =]
theorem evalTensor_tensor_add (A : SymmetricCLM ν W l) (v w : ⨂[ℝ]^l V) :
    A.evalTensor (v + w) = A.evalTensor v + A.evalTensor w := by
  simp [evalTensor_def]

@[simp, grind =]
theorem evalTensor_tensor_sub (A : SymmetricCLM ν W l) (v w : ⨂[ℝ]^l V) :
    A.evalTensor (v - w) = A.evalTensor v - A.evalTensor w := by
  simp [evalTensor_def]

@[simp, grind =]
theorem evalTensor_tensor_neg (A : SymmetricCLM ν W l) (v : ⨂[ℝ]^l V) :
    A.evalTensor (-v) = -A.evalTensor v := by
  simp [evalTensor_def]

@[simp, grind =]
theorem evalTensor_tensor_smul (A : SymmetricCLM ν W l) (c : ℝ) (v : ⨂[ℝ]^l V) :
    A.evalTensor (c • v) = c • A.evalTensor v := by
  simp [evalTensor_def]

@[simp, grind =]
theorem evalTensor_tensor_sum {ι : Type*} (A : SymmetricCLM ν W l) (s : Finset ι)
    (v : ι → ⨂[ℝ]^l V) :
    A.evalTensor (∑ i ∈ s, v i) = ∑ i ∈ s, A.evalTensor (v i) := by
  simp [evalTensor_def]

/-- Factor permutation invariance of `TensorPower.SymmetricCLM.evalTensor`. -/
@[simp, grind =]
theorem evalTensor_reindex (A : SymmetricCLM ν W l) (ρ : Equiv.Perm (Fin l)) (v : ⨂[ℝ]^l V) :
    A.evalTensor (PiTensorProduct.reindex ℝ (fun _ ↦ V) ρ v) = A.evalTensor v := A.2 ρ v

/-- Operator-norm pointwise bound `‖A.evalTensor v‖ ≤ ‖A‖ * ν l v`. -/
theorem norm_evalTensor_le (A : SymmetricCLM ν W l) (v : ⨂[ℝ]^l V) :
    ‖A.evalTensor v‖ ≤ ‖A‖ * ν l v := by
  change ‖A.1 ((ν l).toPre v)‖ ≤ ‖A.1‖ * ν l v
  simpa only [Seminorm.norm_toPre] using A.1.le_opNorm ((ν l).toPre v)

/-- Characterization of operator-norm upper bounds `‖A‖ ≤ M` for `0 ≤ M`. -/
theorem norm_le_iff (A : SymmetricCLM ν W l) {M : ℝ} (hM : 0 ≤ M) :
    ‖A‖ ≤ M ↔ ∀ v : ⨂[ℝ]^l V, ‖A.evalTensor v‖ ≤ M * ν l v := by
  change ‖A.1‖ ≤ M ↔ _
  rw [ContinuousLinearMap.opNorm_le_iff hM]
  refine ⟨fun h v ↦ by simpa only [evalTensor_def, Seminorm.norm_toPre] using h ((ν l).toPre v),
    fun h x ↦ ?_⟩
  obtain ⟨v, rfl⟩ := (ν l).toPre.surjective x
  simpa only [evalTensor_def, Seminorm.norm_toPre] using h v

/-- Construct a `SymmetricCLM ν W l` from a permutation-invariant linear map bounded by
`C * ν l v`. -/
noncomputable def mkOfBound (f : ⨂[ℝ]^l V →ₗ[ℝ] W) (C : ℝ)
    (hC : ∀ v : ⨂[ℝ]^l V, ‖f v‖ ≤ C * ν l v)
    (hsym : ∀ (ρ : Equiv.Perm (Fin l)) (v : ⨂[ℝ]^l V),
      f (PiTensorProduct.reindex ℝ (fun _ ↦ V) ρ v) = f v) :
    SymmetricCLM ν W l :=
  ⟨(f.comp (ν l).ofPre.toLinearMap).mkContinuous C fun x ↦ by
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, Seminorm.ofPre_apply,
        Seminorm.Pre.norm_def] using hC x.toCarrier,
    fun ρ v ↦ by
      simp only [LinearMap.mkContinuous_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        Seminorm.ofPre_apply, Seminorm.toCarrier_toPre]
      exact hsym ρ v⟩

@[simp, grind =]
theorem evalTensor_mkOfBound (f : ⨂[ℝ]^l V →ₗ[ℝ] W) (C : ℝ)
    (hC : ∀ v : ⨂[ℝ]^l V, ‖f v‖ ≤ C * ν l v)
    (hsym : ∀ (ρ : Equiv.Perm (Fin l)) (v : ⨂[ℝ]^l V),
      f (PiTensorProduct.reindex ℝ (fun _ ↦ V) ρ v) = f v) (v : ⨂[ℝ]^l V) :
    (mkOfBound f C hC hsym).evalTensor v = f v := rfl

/-- Operator norm bound `‖mkOfBound f C hC hsym‖ ≤ C` for `0 ≤ C`. -/
theorem norm_mkOfBound_le (f : ⨂[ℝ]^l V →ₗ[ℝ] W) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ v : ⨂[ℝ]^l V, ‖f v‖ ≤ C * ν l v)
    (hsym : ∀ (ρ : Equiv.Perm (Fin l)) (v : ⨂[ℝ]^l V),
      f (PiTensorProduct.reindex ℝ (fun _ ↦ V) ρ v) = f v) :
    ‖mkOfBound f C hC hsym‖ ≤ C := (norm_le_iff _ hC0).mpr hC

/-- Unit-sphere supremum formula for the operator norm on `TensorPower.SymmetricCLM ν W l`. -/
theorem norm_eq_sSup_unit_sphere (hν : TensorPower.IsAdmissibleNorm ν) (hlV : l = 0 ∨ Nontrivial V)
    (A : SymmetricCLM ν W l) :
    ‖A‖ = sSup { r : ℝ | ∃ v : ⨂[ℝ]^l V, ν l v = 1 ∧ r = ‖A.evalTensor v‖ } :=
  ContinuousLinearMap.opNorm_eq_sSup_unit_sphere hν hlV A.1

/-- Canonical linear isometry equivalence identifying degree-0 symmetric maps with `W`. -/
noncomputable def levelZeroLinearIsometryEquiv (hν : TensorPower.IsAdmissibleNorm ν) :
    SymmetricCLM ν W 0 ≃ₗᵢ[ℝ] W where
  toFun A := A.evalTensor (GradedMonoid.GOne.one (A := fun n ↦ ⨂[ℝ]^n V))
  invFun w :=
    ⟨hν.levelZeroLinearIsometryEquiv.toLinearIsometry.toContinuousLinearMap.smulRight w,
      ContinuousLinearMap.isSymmetricTensorPower_zero_deg _⟩
  map_add' A B := evalTensor_add A B _
  map_smul' c A := evalTensor_smul c A _
  left_inv A := by
    ext v
    obtain ⟨r, rfl⟩ := (TensorPower.algebraMap₀ (R := ℝ) (M := V)).surjective v
    have hzero : hν.levelZeroLinearIsometryEquiv ((ν 0).toPre (TensorPower.algebraMap₀ r)) = r := by
      rw [hν.levelZeroLinearIsometryEquiv_toPre]
      exact (PiTensorProduct.isEmptyEquiv (Fin 0)).apply_symm_apply r
    change hν.levelZeroLinearIsometryEquiv ((ν 0).toPre (TensorPower.algebraMap₀ r)) •
      A.evalTensor (GradedMonoid.GOne.one (A := fun n ↦ ⨂[ℝ]^n V)) = _
    rw [hzero, TensorPower.algebraMap₀_eq_smul_one, evalTensor_tensor_smul]
  right_inv w := by
    change hν.levelZeroLinearIsometryEquiv
      ((ν 0).toPre (GradedMonoid.GOne.one (A := fun n ↦ ⨂[ℝ]^n V))) • w = w
    rw [← TensorPower.algebraMap₀_one, hν.levelZeroLinearIsometryEquiv_toPre]
    change (PiTensorProduct.isEmptyEquiv (Fin 0)) ((PiTensorProduct.isEmptyEquiv (Fin 0)).symm 1) •
      w = w
    simp
  norm_map' A := by
    refine le_antisymm ?_ ((norm_le_iff A (norm_nonneg _)).mpr fun v ↦ ?_)
    · change ‖A.evalTensor (GradedMonoid.GOne.one (A := fun n ↦ ⨂[ℝ]^n V))‖ ≤ ‖A‖
      simpa only [hν.gOne_norm, _root_.mul_one] using
        A.norm_evalTensor_le (GradedMonoid.GOne.one (A := fun n ↦ ⨂[ℝ]^n V))
    · obtain ⟨r, rfl⟩ := (TensorPower.algebraMap₀ (R := ℝ) (M := V)).surjective v
      change _ ≤ ‖A.evalTensor (GradedMonoid.GOne.one (A := fun n ↦ ⨂[ℝ]^n V))‖ * _
      rw [hν.algebraMap₀_norm, TensorPower.algebraMap₀_eq_smul_one, evalTensor_tensor_smul,
        norm_smul, Real.norm_eq_abs, mul_comm]

@[simp, grind =]
theorem levelZeroLinearIsometryEquiv_apply (hν : TensorPower.IsAdmissibleNorm ν)
    (A : SymmetricCLM ν W 0) :
    levelZeroLinearIsometryEquiv hν A =
      A.evalTensor (GradedMonoid.GOne.one (A := fun n ↦ ⨂[ℝ]^n V)) := rfl

@[simp, grind =]
theorem evalTensor_levelZeroLinearIsometryEquiv_symm (hν : TensorPower.IsAdmissibleNorm ν)
    (w : W) (v : ⨂[ℝ]^0 V) :
    ((levelZeroLinearIsometryEquiv hν).symm w).evalTensor v =
      PiTensorProduct.isEmptyEquiv (Fin 0) v • w := rfl

/-- Canonical linear isometry equivalence identifying degree-1 symmetric maps with `V →L[ℝ] W`. -/
noncomputable def levelOneLinearIsometryEquiv (hν : TensorPower.IsAdmissibleNorm ν) :
    SymmetricCLM ν W 1 ≃ₗᵢ[ℝ] (V →L[ℝ] W) where
  toFun A := A.1.comp hν.levelOneLinearIsometryEquiv.symm.toLinearIsometry.toContinuousLinearMap
  invFun T :=
    ⟨T.comp hν.levelOneLinearIsometryEquiv.toLinearIsometry.toContinuousLinearMap,
      ContinuousLinearMap.isSymmetricTensorPower_one_deg _⟩
  map_add' A B := by ext x; simp
  map_smul' c A := by ext x; simp
  left_inv A := by apply Subtype.ext; ext x; simp
  right_inv T := by
    ext x
    simp [hν.levelOneLinearIsometryEquiv_symm_apply, TensorPower.tprodPow_def]
  norm_map' A := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
      change ‖A.1 (hν.levelOneLinearIsometryEquiv.symm x)‖ ≤ ‖A.1‖ * ‖x‖
      have h := A.1.le_opNorm (hν.levelOneLinearIsometryEquiv.symm x)
      rw [hν.levelOneLinearIsometryEquiv_symm_apply, Seminorm.norm_toPre, hν.tprodPow_eq,
        pow_one] at h
      simpa only [hν.levelOneLinearIsometryEquiv_symm_apply] using h
    · change ‖A.1‖ ≤ ‖A.1.comp
        hν.levelOneLinearIsometryEquiv.symm.toLinearIsometry.toContinuousLinearMap‖
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
      obtain ⟨y, rfl⟩ := hν.levelOneLinearIsometryEquiv.symm.surjective x
      have h := (A.1.comp
        hν.levelOneLinearIsometryEquiv.symm.toLinearIsometry.toContinuousLinearMap).le_opNorm y
      simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, hν.levelOneLinearIsometryEquiv_symm_apply,
        Seminorm.norm_toPre, hν.tprodPow_eq, pow_one] using h

@[simp, grind =]
theorem levelOneLinearIsometryEquiv_apply (hν : TensorPower.IsAdmissibleNorm ν)
    (A : SymmetricCLM ν W 1) (x : V) :
    levelOneLinearIsometryEquiv hν A x = A.evalTensor (TensorPower.tprodPow ℝ 1 x) := by
  change A.1 (hν.levelOneLinearIsometryEquiv.symm x) = _
  rw [hν.levelOneLinearIsometryEquiv_symm_apply]
  rfl

@[simp, grind =]
theorem evalTensor_levelOneLinearIsometryEquiv_symm (hν : TensorPower.IsAdmissibleNorm ν)
    (T : V →L[ℝ] W) (v : ⨂[ℝ]^1 V) :
    ((levelOneLinearIsometryEquiv hν).symm T).evalTensor v =
      T (PiTensorProduct.subsingletonEquiv (0 : Fin 1) v) := rfl

private lemma constantBaseRingEquiv_symm_eq_smul (l : ℕ) (r : ℝ) :
    (PiTensorProduct.constantBaseRingEquiv (Fin l) ℝ).symm r =
      r • TensorPower.tprodPow ℝ l (1 : ℝ) := by
  rw [PiTensorProduct.constantBaseRingEquiv_symm, Algebra.algebraMap_eq_smul_one]
  rfl

/-- Canonical linear isometry equivalence identifying `W` with `SymmetricCLM ν W l` when `V = ℝ`,
sending `w : W` to the map taking `r^⊗l` to `r^l • w`. -/
noncomputable def ofRealScalar {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n ℝ)}
    (hν : TensorPower.IsAdmissibleNorm ν) (l : ℕ) :
    W ≃ₗᵢ[ℝ] SymmetricCLM ν W l where
  toFun w :=
    mkOfBound
      ((LinearMap.lsmul ℝ W).flip w ∘ₗ
        (PiTensorProduct.constantBaseRingEquiv (Fin l) ℝ).toLinearMap)
      ‖w‖
      (fun v ↦ by
        obtain ⟨r, rfl⟩ := (PiTensorProduct.constantBaseRingEquiv (Fin l) ℝ).symm.surjective v
        simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgEquiv.apply_symm_apply,
          LinearMap.flip_apply, LinearMap.lsmul_apply, norm_smul, Real.norm_eq_abs]
        rw [constantBaseRingEquiv_symm_eq_smul, map_smul_eq_mul, Real.norm_eq_abs, hν.tprodPow_eq,
          norm_one, one_pow, _root_.mul_one, mul_comm ‖w‖])
      (fun ρ v ↦ by
        obtain ⟨r, rfl⟩ := (PiTensorProduct.constantBaseRingEquiv (Fin l) ℝ).symm.surjective v
        rw [constantBaseRingEquiv_symm_eq_smul, map_smul, TensorPower.reindex_tprodPow])
  invFun A := A.evalTensor (TensorPower.tprodPow ℝ l (1 : ℝ))
  map_add' w₁ w₂ := by ext v; simp [map_add]
  map_smul' c w := by ext v; simp [smul_smul]
  left_inv w := by simp [TensorPower.tprodPow_def]
  right_inv A := by
    ext v
    obtain ⟨r, rfl⟩ := (PiTensorProduct.constantBaseRingEquiv (Fin l) ℝ).symm.surjective v
    rw [constantBaseRingEquiv_symm_eq_smul]
    simp [TensorPower.tprodPow_def]
  norm_map' w := by
    let f : ⨂[ℝ]^l ℝ →ₗ[ℝ] W :=
      (LinearMap.lsmul ℝ W).flip w ∘ₗ (PiTensorProduct.constantBaseRingEquiv (Fin l) ℝ).toLinearMap
    have hC : ∀ v : ⨂[ℝ]^l ℝ, ‖f v‖ ≤ ‖w‖ * ν l v := fun v ↦ by
      obtain ⟨r, rfl⟩ := (PiTensorProduct.constantBaseRingEquiv (Fin l) ℝ).symm.surjective v
      simp only [f, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgEquiv.apply_symm_apply,
        LinearMap.flip_apply, LinearMap.lsmul_apply, norm_smul, Real.norm_eq_abs]
      rw [constantBaseRingEquiv_symm_eq_smul, map_smul_eq_mul, Real.norm_eq_abs, hν.tprodPow_eq,
        norm_one, one_pow, _root_.mul_one, mul_comm ‖w‖]
    have hsym : ∀ (ρ : Equiv.Perm (Fin l)) (v : ⨂[ℝ]^l ℝ),
        f (PiTensorProduct.reindex ℝ (fun _ ↦ ℝ) ρ v) = f v := fun ρ v ↦ by
      obtain ⟨r, rfl⟩ := (PiTensorProduct.constantBaseRingEquiv (Fin l) ℝ).symm.surjective v
      rw [constantBaseRingEquiv_symm_eq_smul, map_smul, TensorPower.reindex_tprodPow]
    refine le_antisymm (norm_mkOfBound_le f ‖w‖ (norm_nonneg w) hC hsym) ?_
    have h1 := norm_evalTensor_le (mkOfBound f ‖w‖ hC hsym) (TensorPower.tprodPow ℝ l (1 : ℝ))
    rw [evalTensor_mkOfBound, hν.tprodPow_eq, norm_one, one_pow, _root_.mul_one] at h1
    simp only [f, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, TensorPower.tprodPow_def,
      PiTensorProduct.constantBaseRingEquiv_tprod, Finset.prod_const_one, LinearMap.flip_apply,
      LinearMap.lsmul_apply, one_smul] at h1
    exact h1

@[simp, grind =]
theorem evalTensor_ofRealScalar {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n ℝ)}
    (hν : TensorPower.IsAdmissibleNorm ν) (l : ℕ) (w : W) (v : ⨂[ℝ]^l ℝ) :
    (ofRealScalar hν l w).evalTensor v =
      PiTensorProduct.constantBaseRingEquiv (Fin l) ℝ v • w := rfl

/-- Evaluating `ofRealScalar hν l w` on `tprodPow ℝ l r` scales `w` by `r ^ l`. -/
@[grind =]
theorem evalTensor_ofRealScalar_tprodPow {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n ℝ)}
    (hν : TensorPower.IsAdmissibleNorm ν) (l : ℕ) (w : W) (r : ℝ) :
    (ofRealScalar hν l w).evalTensor (TensorPower.tprodPow ℝ l r) = r ^ l • w := by
  simp [TensorPower.tprodPow_def]

@[simp, grind =]
theorem ofRealScalar_symm_apply {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n ℝ)}
    (hν : TensorPower.IsAdmissibleNorm ν) (l : ℕ) (A : SymmetricCLM ν W l) :
    (ofRealScalar hν l).symm A = A.evalTensor (TensorPower.tprodPow ℝ l (1 : ℝ)) := rfl

end SymmetricCLM

end TensorPower

end SymmetricCLM

end Papers.arxiv_2404_06849
