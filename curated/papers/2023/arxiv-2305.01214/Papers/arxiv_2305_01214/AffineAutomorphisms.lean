module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marvin Geiselhart, Jannis Clausius, Stephan
   ten Brink, "Rate-Compatible Polar Codes for Automorphism Ensemble Decoding", arXiv:2305.01214
   (v1), https://arxiv.org/abs/2305.01214v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_2305_01214.LupDecomposition
public import Papers.arxiv_2305_01214.PolarDefs
public import TauCeti.InformationTheory.Coding.Equivalence

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith

/-!
# Affine Permutations, Bit-Coordinate Stabilizers, and $\mathrm{BLTA}(\mathbf{s})$

This module defines the permutation automorphism group $\mathrm{Aut}(\mathcal{C})$, affine
permutations $\hat{\mathbf{i}}' = \mathbf{A}\hat{\mathbf{i}} + \mathbf{b}$, the affine
automorphism group $\mathrm{Aut}_{\mathrm{aff}}(\mathcal{C})$, binary-digit permutations
$f_\sigma$, set stabilizers $\mathrm{Stab}(\mathcal{S})$, block profiles $\mathbf{s}$,
block-preserving permutations $P_{\mathbf{s}}$, and the block lower-triangular affine group
$\mathrm{BLTA}(\mathbf{s})$ from Section II-E of Geiselhart, Clausius, and ten Brink
(`arXiv:2305.01214v1`).

## Main declarations

* `Papers.arxiv_2305_01214.permAutGroup`,
  `Papers.arxiv_2305_01214.permAutGroupEquivTauCeti`: permutation automorphism group of a linear
  code and isomorphism with `TauCeti.permutationAut`.
* `Papers.arxiv_2305_01214.affineVecPerm`, `Papers.arxiv_2305_01214.affinePerm`,
  `Papers.arxiv_2305_01214.affinePermSubgroup`, `Papers.arxiv_2305_01214.affineAutGroup`:
  affine permutations and affine automorphism group.
* `Papers.arxiv_2305_01214.digitPerm`, `Papers.arxiv_2305_01214.indexStab`: binary-digit
  permutation action $f_\sigma$ and stabilizer subgroup $\mathrm{Stab}(\mathcal{S})$.
* `Papers.arxiv_2305_01214.IsBlockProfile`, `Papers.arxiv_2305_01214.blockIndexOfList`,
  `Papers.arxiv_2305_01214.IsBlockLowerTriangular`,
  `Papers.arxiv_2305_01214.blockPermSubgroup`, `Papers.arxiv_2305_01214.bltaSubgroup`:
  block-profile predicates and subgroups $P_{\mathbf{s}}$, $\mathrm{BLTA}(\mathbf{s})$.

## Source correspondence

* Section II-E (`main.tex:228-262`, `eq:affine_perm`): definitions and subgroup structures of
  $\mathrm{Aut}(\mathcal{C})$, $\mathrm{Aut}_{\mathrm{aff}}(\mathcal{C})$,
  $f_\sigma$, $\mathrm{Stab}(\mathcal{S})$, $P_{\mathbf{s}}$, and
  $\mathrm{BLTA}(\mathbf{s})$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_01214

open scoped Matrix

/-! ### Permutation Automorphism Group -/

private def permToLinearEquiv {N : ℕ} (π : Equiv.Perm (Fin N)) :
    (Fin N → ZMod 2) ≃ₗ[ZMod 2] (Fin N → ZMod 2) :=
  LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) π.symm

/-- The (permutation) automorphism group $\mathrm{Aut}(\mathcal{C}) \le S_N$ of a binary
linear code $\mathcal{C} \subseteq \mathbb{F}_2^N$ (`main.tex:229-233`). -/
def permAutGroup {N : ℕ} (C : TauCeti.LinearCode (ZMod 2) (Fin N)) :
    Subgroup (Equiv.Perm (Fin N)) where
  carrier := {π | ∀ c ∈ C, c ∘ π.symm ∈ C}
  one_mem' c hc := hc
  mul_mem' {π₁ π₂} h₁ h₂ c hc := by
    have h2 : c ∘ π₂.symm ∈ C := h₂ c hc
    have h1 : (c ∘ π₂.symm) ∘ π₁.symm ∈ C := h₁ (c ∘ π₂.symm) h2
    have hcomp : (c ∘ π₂.symm) ∘ π₁.symm = c ∘ (π₁ * π₂).symm := by
      ext i
      simp [Equiv.Perm.mul_def]
    rwa [hcomp] at h1
  inv_mem' {π} h c hc := by
    obtain ⟨k, hk0, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite π)
    have hinv : π⁻¹ = π ^ (k - 1) := by
      rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel hk0, hpow]
    rw [hinv]
    suffices ∀ m : ℕ, ∀ x ∈ C, x ∘ (π ^ m).symm ∈ C from this (k - 1) c hc
    intro m
    induction m with
    | zero => intro x hx; exact hx
    | succ m ih =>
      intro x hx
      have h1 : x ∘ (π ^ m).symm ∈ C := ih x hx
      have h2 : (x ∘ (π ^ m).symm) ∘ π.symm ∈ C := h _ h1
      have hcomp : (x ∘ (π ^ m).symm) ∘ π.symm = x ∘ (π ^ (m + 1)).symm := by
        ext i
        rw [pow_succ']
        simp [Equiv.Perm.mul_def]
      rwa [hcomp] at h2

@[simp]
theorem mem_permAutGroup_iff {N : ℕ} {C : TauCeti.LinearCode (ZMod 2) (Fin N)}
    {π : Equiv.Perm (Fin N)} :
    π ∈ permAutGroup C ↔ ∀ c ∈ C, c ∘ π.symm ∈ C := by
  unfold permAutGroup
  rfl

/-- Canonical group isomorphism between `permAutGroup C` and `TauCeti.permutationAut C`. -/
noncomputable def permAutGroupEquivTauCeti {N : ℕ} (C : TauCeti.LinearCode (ZMod 2) (Fin N)) :
    permAutGroup C ≃* TauCeti.permutationAut C where
  toFun π := ⟨permToLinearEquiv π.1, by
    rw [TauCeti.mem_permutationAut]
    refine ⟨TauCeti.funCongrLeft_mem_permutationGroup π.1, ?_⟩
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨c, hc, rfl⟩
      exact (mem_permAutGroup_iff.mp π.2) c hc
    · exact LinearEquiv.finrank_map_eq (permToLinearEquiv π.1) C⟩
  invFun f := ⟨Exists.choose (TauCeti.mem_permutationGroup.mp
      (TauCeti.mem_permutationAut.mp f.2).1),
    mem_permAutGroup_iff.mpr fun c hc ↦ by
      have hspec := Exists.choose_spec (TauCeti.mem_permutationGroup.mp
        (TauCeti.mem_permutationAut.mp f.2).1)
      have hmap := (TauCeti.mem_permutationAut.mp f.2).2
      have hmem : (f : (Fin N → ZMod 2) ≃ₗ[ZMod 2] (Fin N → ZMod 2)).toLinearMap c ∈
          Submodule.map (f : (Fin N → ZMod 2) ≃ₗ[ZMod 2] (Fin N → ZMod 2)).toLinearMap C :=
        Submodule.mem_map_of_mem hc
      rw [hmap] at hmem
      rw [← hspec] at hmem
      exact hmem⟩
  left_inv π := by
    ext j
    let f : TauCeti.permutationAut C := ⟨permToLinearEquiv π.1, by
      rw [TauCeti.mem_permutationAut]
      refine ⟨TauCeti.funCongrLeft_mem_permutationGroup π.1, ?_⟩
      apply Submodule.eq_of_le_of_finrank_eq
      · rintro _ ⟨c, hc, rfl⟩; exact (mem_permAutGroup_iff.mp π.2) c hc
      · exact LinearEquiv.finrank_map_eq (permToLinearEquiv π.1) C⟩
    have hspec := Exists.choose_spec (TauCeti.mem_permutationGroup.mp
      (TauCeti.mem_permutationAut.mp f.2).1)
    let σ := Exists.choose (TauCeti.mem_permutationGroup.mp
      (TauCeti.mem_permutationAut.mp f.2).1)
    have hfun := congr_fun
      (LinearEquiv.congr_fun hspec (fun k ↦ if k = j then (1 : ZMod 2) else 0)) (σ j)
    simp only [f, permToLinearEquiv, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
      at hfun
    change (if σ.symm (σ j) = j then (1 : ZMod 2) else 0) = _ at hfun
    rw [Equiv.symm_apply_apply] at hfun
    by_contra hne
    dsimp only at hne
    have h1 : π.1.symm (σ j) ≠ j :=
      fun h ↦ hne (congrArg Fin.val ((Equiv.symm_apply_eq π.1).mp h))
    simp [h1] at hfun
  right_inv f := by
    ext c j
    have hspec := Exists.choose_spec (TauCeti.mem_permutationGroup.mp
      (TauCeti.mem_permutationAut.mp f.2).1)
    exact congr_fun (LinearEquiv.congr_fun hspec c) j
  map_mul' π₁ π₂ := by
    ext c j
    simp [permToLinearEquiv, Equiv.Perm.mul_def]

/-! ### Affine Permutations and Stabilizers -/

/-- Affine bijection $\mathbf{x} \mapsto \mathbf{A}\mathbf{x} + \mathbf{b}$ on $\mathbb{F}_2^n$
for $\mathbf{A} \in \mathrm{GL}_n(\mathbb{F}_2)$ and $\mathbf{b} \in \mathbb{F}_2^n$. -/
def affineVecPerm {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2))
    (b : Fin n → ZMod 2) : Equiv.Perm (Fin n → ZMod 2) where
  toFun x := A.1 *ᵥ x + b
  invFun y := (A⁻¹).1 *ᵥ (y + b)
  left_inv x := by
    dsimp only
    have hb : b + b = 0 := by
      ext j
      exact CharTwo.add_self_eq_zero (b j)
    rw [add_assoc, hb, add_zero, Matrix.mulVec_mulVec]
    have hinv : (A⁻¹).1 * A.1 = 1 := Units.inv_mul A
    rw [hinv, Matrix.one_mulVec]
  right_inv y := by
    dsimp only
    rw [Matrix.mulVec_mulVec]
    have hinv : A.1 * (A⁻¹).1 = 1 := Units.mul_inv A
    rw [hinv, Matrix.one_mulVec, add_assoc]
    have hb : b + b = 0 := by
      ext j
      exact CharTwo.add_self_eq_zero (b j)
    rw [hb, add_zero]

@[simp]
theorem affineVecPerm_apply {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2))
    (b x : Fin n → ZMod 2) :
    affineVecPerm A b x = A.1 *ᵥ x + b := by
  unfold affineVecPerm
  rfl

@[simp]
theorem affineVecPerm_symm_apply {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2))
    (b y : Fin n → ZMod 2) :
    (affineVecPerm A b).symm y = (A⁻¹).1 *ᵥ (y + b) := by
  unfold affineVecPerm
  rfl

/-- Affine permutation $\pi \in S_{2^n}$ induced by
$\hat{\mathbf{i}}' = \mathbf{A}\hat{\mathbf{i}} + \mathbf{b}$ (`main.tex:238-242`,
eq. `eq:affine_perm`). -/
def affinePerm (n : ℕ) (A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2))
    (b : Fin n → ZMod 2) : Equiv.Perm (Fin (2 ^ n)) :=
  (binaryExpansion n).permCongr.symm (affineVecPerm A b)

@[simp]
theorem binaryExpansion_affinePerm (n : ℕ) (A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2))
    (b : Fin n → ZMod 2) (i : Fin (2 ^ n)) :
    binaryExpansion n (affinePerm n A b i) = A.1 *ᵥ binaryExpansion n i + b := by
  unfold affinePerm
  rw [Equiv.permCongr_symm_apply, Equiv.apply_symm_apply, affineVecPerm_apply]

theorem affinePerm_one_zero (n : ℕ) : affinePerm n 1 0 = 1 := by
  refine Equiv.ext fun i ↦ (binaryExpansion n).injective ?_
  simp

theorem affinePerm_mul (n : ℕ) (A₁ A₂ : Matrix.GeneralLinearGroup (Fin n) (ZMod 2))
    (b₁ b₂ : Fin n → ZMod 2) :
    affinePerm n A₁ b₁ * affinePerm n A₂ b₂ = affinePerm n (A₁ * A₂) (A₁.1 *ᵥ b₂ + b₁) := by
  refine Equiv.ext fun i ↦ (binaryExpansion n).injective ?_
  simp [Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]

theorem affinePerm_inv (n : ℕ) (A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2))
    (b : Fin n → ZMod 2) :
    (affinePerm n A b)⁻¹ = affinePerm n A⁻¹ ((A⁻¹).1 *ᵥ b) := by
  rw [inv_eq_iff_mul_eq_one, affinePerm_mul]
  have hinv : A * A⁻¹ = 1 := mul_inv_cancel A
  have hb : A.1 *ᵥ ((A⁻¹).1 *ᵥ b) + b = 0 := by
    rw [Matrix.mulVec_mulVec]
    have hinv' : A.1 * (A⁻¹).1 = 1 := Units.mul_inv A
    rw [hinv', Matrix.one_mulVec]
    ext j
    exact CharTwo.add_self_eq_zero (b j)
  rw [hinv, hb, affinePerm_one_zero]

@[simp]
theorem affinePerm_symm_apply (n : ℕ) (A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2))
    (b : Fin n → ZMod 2) (j : Fin (2 ^ n)) :
    (affinePerm n A b).symm j =
      (binaryExpansion n).symm (affineVecPerm A⁻¹ ((A⁻¹).1 *ᵥ b) (binaryExpansion n j)) := by
  change (affinePerm n A b)⁻¹ j = _
  rw [affinePerm_inv]
  apply (binaryExpansion n).injective
  simp [affineVecPerm_apply]

/-- The subgroup of all affine permutations in $S_{2^n}$. -/
def affinePermSubgroup (n : ℕ) : Subgroup (Equiv.Perm (Fin (2 ^ n))) where
  carrier := {π | ∃ A b, affinePerm n A b = π}
  one_mem' := ⟨1, 0, affinePerm_one_zero n⟩
  mul_mem' := by
    rintro _ _ ⟨A₁, b₁, rfl⟩ ⟨A₂, b₂, rfl⟩
    exact ⟨A₁ * A₂, A₁.1 *ᵥ b₂ + b₁, (affinePerm_mul n A₁ A₂ b₁ b₂).symm⟩
  inv_mem' := by
    rintro _ ⟨A, b, rfl⟩
    exact ⟨A⁻¹, (A⁻¹).1 *ᵥ b, (affinePerm_inv n A b).symm⟩

@[simp]
theorem mem_affinePermSubgroup_iff {n : ℕ} {π : Equiv.Perm (Fin (2 ^ n))} :
    π ∈ affinePermSubgroup n ↔ ∃ A b, affinePerm n A b = π := by
  unfold affinePermSubgroup
  rfl

/-- The affine automorphism group $\mathrm{Aut}_{\mathrm{aff}}(\mathcal{C})$ of a code
$\mathcal{C}$ of blocklength $2^n$ (`main.tex:243`). -/
def affineAutGroup (n : ℕ) (C : TauCeti.LinearCode (ZMod 2) (Fin (2 ^ n))) :
    Subgroup (Equiv.Perm (Fin (2 ^ n))) :=
  permAutGroup C ⊓ affinePermSubgroup n

@[simp]
theorem mem_affineAutGroup_iff {n : ℕ} {C : TauCeti.LinearCode (ZMod 2) (Fin (2 ^ n))}
    {π : Equiv.Perm (Fin (2 ^ n))} :
    π ∈ affineAutGroup n C ↔ π ∈ permAutGroup C ∧ π ∈ affinePermSubgroup n := by
  unfold affineAutGroup
  rfl

/-- Permutation $f_\sigma \in S_{2^n}$ acting on binary coordinates by
$\widehat{f_\sigma(i)}_l = \hat{i}_{\sigma^{-1}(l)}$ (`main.tex:254`). -/
def digitPerm (n : ℕ) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (2 ^ n)) :=
  (binaryExpansion n).permCongr.symm (Equiv.piCongrLeft (fun _ : Fin n ↦ ZMod 2) σ)

@[simp]
theorem binaryExpansion_digitPerm (n : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin (2 ^ n)) (l : Fin n) :
    binaryExpansion n (digitPerm n σ i) l = binaryExpansion n i (σ.symm l) := by
  unfold digitPerm
  rw [Equiv.permCongr_symm_apply, Equiv.apply_symm_apply]
  simp [Equiv.piCongrLeft]

theorem digitPerm_eq_affinePerm (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    digitPerm n σ = affinePerm n (permGLMatrix σ) 0 := by
  refine Equiv.ext fun i ↦ ?_
  have h : binaryExpansion n (digitPerm n σ i) =
      binaryExpansion n (affinePerm n (permGLMatrix σ) 0 i) := by
    refine funext fun l ↦ ?_
    simp only [binaryExpansion_digitPerm, binaryExpansion_affinePerm, Pi.add_apply, Pi.zero_apply,
      add_zero, Matrix.mulVec, dotProduct, permGLMatrix_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (σ.symm l))]
    have hrest : ∑ x ∈ Finset.univ.erase (σ.symm l),
        (if σ x = l then (1 : ZMod 2) else 0) * binaryExpansion n i x = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hne : σ x ≠ l := fun h ↦
        (Finset.mem_erase.mp hx).1 ((Equiv.symm_apply_eq σ).mpr h.symm).symm
      simp [hne]
    rw [hrest, add_zero, Equiv.apply_symm_apply]
    simp
  exact (binaryExpansion n).injective h

theorem digitPerm_one (n : ℕ) : digitPerm n 1 = 1 := by
  rw [digitPerm_eq_affinePerm, permGLMatrix_one, affinePerm_one_zero]

theorem digitPerm_mul (n : ℕ) (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    digitPerm n (σ₁ * σ₂) = digitPerm n σ₁ * digitPerm n σ₂ := by
  refine Equiv.ext fun i ↦ ?_
  have h : binaryExpansion n (digitPerm n (σ₁ * σ₂) i) =
      binaryExpansion n ((digitPerm n σ₁ * digitPerm n σ₂) i) := by
    refine funext fun l ↦ ?_
    rw [binaryExpansion_digitPerm, Equiv.Perm.mul_def]
    change binaryExpansion n i (σ₂.symm (σ₁.symm l)) =
      binaryExpansion n (digitPerm n σ₁ (digitPerm n σ₂ i)) l
    simp only [binaryExpansion_digitPerm]
  exact (binaryExpansion n).injective h

theorem digitPerm_inv (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    digitPerm n σ⁻¹ = (digitPerm n σ)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← digitPerm_mul, inv_mul_cancel, digitPerm_one]

/-- The stabilizer $\mathrm{Stab}(\mathcal{S}) \le S_n$ of a set
$\mathcal{S} \subseteq \mathbb{Z}_{2^n}$ (`main.tex:247-255`). -/
def indexStab (n : ℕ) (S : Finset (Fin (2 ^ n))) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {σ | ∀ i ∈ S, digitPerm n σ i ∈ S}
  one_mem' i hi := by simpa [digitPerm_one] using hi
  mul_mem' {σ₁ σ₂} h₁ h₂ i hi := by
    rw [digitPerm_mul]
    exact h₁ _ (h₂ i hi)
  inv_mem' {σ} h i hi := by
    have himg : S.image (digitPerm n σ) = S := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
        exact h y hy
      · rw [Finset.card_image_of_injective _ (digitPerm n σ).injective]
    have hi_img : i ∈ S.image (digitPerm n σ) := by rwa [himg]
    rcases Finset.mem_image.mp hi_img with ⟨y, hy, hyi⟩
    have hy_eq : digitPerm n σ⁻¹ i = y := by
      rw [digitPerm_inv, ← hyi]
      exact Equiv.symm_apply_apply (digitPerm n σ) y
    rwa [hy_eq]

@[simp]
theorem mem_indexStab_iff {n : ℕ} {S : Finset (Fin (2 ^ n))} {σ : Equiv.Perm (Fin n)} :
    σ ∈ indexStab n S ↔ ∀ i ∈ S, digitPerm n σ i ∈ S := by
  unfold indexStab
  rfl

/-! ### Block Profiles and $\mathrm{BLTA}(\mathbf{s})$ -/

/-- A list of block sizes $\mathbf{s} = [s_0, \dots, s_{m-1}]$ is a valid block profile for $n$
bits if each block size is positive and $\sum_{k=0}^{m-1} s_k = n$. -/
def IsBlockProfile (n : ℕ) (s : List ℕ) : Prop :=
  (∀ b ∈ s, 0 < b) ∧ s.sum = n

theorem isBlockProfile_iff (n : ℕ) (s : List ℕ) :
    IsBlockProfile n s ↔ (∀ b ∈ s, 0 < b) ∧ s.sum = n := by
  unfold IsBlockProfile
  rfl

/-- Map a bit position $l \in \mathbb{N}$ to its 0-based block index under $\mathbf{s}$. -/
def blockIndexOfList : List ℕ → ℕ → ℕ
  | [], _ => 0
  | b :: bs, l => if l < b then 0 else blockIndexOfList bs (l - b) + 1

@[simp]
theorem blockIndexOfList_nil (l : ℕ) : blockIndexOfList [] l = 0 := by
  simp [blockIndexOfList]

@[simp]
theorem blockIndexOfList_cons (b : ℕ) (bs : List ℕ) (l : ℕ) :
    blockIndexOfList (b :: bs) l = if l < b then 0 else blockIndexOfList bs (l - b) + 1 := by
  simp [blockIndexOfList]

theorem blockIndexOfList_mono (s : List ℕ) {l₁ l₂ : ℕ} (h : l₁ ≤ l₂) :
    blockIndexOfList s l₁ ≤ blockIndexOfList s l₂ := by
  induction s generalizing l₁ l₂ with
  | nil => simp [blockIndexOfList]
  | cons b bs ih =>
    simp only [blockIndexOfList]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact Nat.zero_le _
    · omega
    · exact Nat.add_le_add_right (ih (by omega)) 1

theorem blockIndexOfList_lt_length {n : ℕ} {s : List ℕ} (hs : IsBlockProfile n s)
    {l : ℕ} (hl : l < n) :
    blockIndexOfList s l < s.length := by
  induction s generalizing n l with
  | nil =>
    obtain ⟨_, hsum⟩ := hs
    simp only [List.sum_nil] at hsum
    omega
  | cons b bs ih =>
    obtain ⟨hpos, hsum⟩ := hs
    simp only [blockIndexOfList, List.length_cons]
    split_ifs with hlt
    · exact Nat.zero_lt_succ _
    · simp only [List.sum_cons] at hsum
      have hlt' : l - b < bs.sum := by omega
      have hs' : IsBlockProfile bs.sum bs :=
        ⟨fun _ hmem ↦ hpos _ (List.mem_cons_of_mem _ hmem), rfl⟩
      exact Nat.add_lt_add_right (ih hs' hlt') 1

/-- A matrix $\mathbf{A} \in \mathbb{F}_2^{n \times n}$ is block lower triangular with respect
to $\mathbf{s}$ if it has no nonzero entries above the block diagonal (`main.tex:260`). -/
def IsBlockLowerTriangular (n : ℕ) (s : List ℕ) (A : Matrix (Fin n) (Fin n) (ZMod 2)) : Prop :=
  ∀ r c : Fin n, blockIndexOfList s r < blockIndexOfList s c → A r c = 0

theorem isBlockLowerTriangular_iff (n : ℕ) (s : List ℕ)
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    IsBlockLowerTriangular n s A ↔
      ∀ r c : Fin n, blockIndexOfList s r < blockIndexOfList s c → A r c = 0 := by
  unfold IsBlockLowerTriangular
  rfl

theorem isBlockLowerTriangular_of_isLowerTriangular (n : ℕ) (s : List ℕ)
    {A : Matrix (Fin n) (Fin n) (ZMod 2)} (hL : ∀ r c : Fin n, r < c → A r c = 0) :
    IsBlockLowerTriangular n s A := by
  intro r c hblk
  apply hL
  by_contra hle
  have hmono := blockIndexOfList_mono s (Nat.le_of_not_lt hle)
  omega

private theorem blockIndex_eq_of_isBlockLowerTriangular {n : ℕ} {s : List ℕ}
    {σ : Equiv.Perm (Fin n)} (hσ : IsBlockLowerTriangular n s (permGLMatrix σ).1) :
    ∀ l : Fin n, blockIndexOfList s (σ l) = blockIndexOfList s l := by
  have hle : ∀ l : Fin n, blockIndexOfList s l ≤ blockIndexOfList s (σ l) := by
    intro l
    by_contra hlt
    have := hσ (σ l) l (Nat.lt_of_not_ge hlt)
    simp at this
  have hsum : ∑ l : Fin n, blockIndexOfList s (σ l) = ∑ l : Fin n, blockIndexOfList s l :=
    Equiv.sum_comp σ (fun l : Fin n ↦ blockIndexOfList s l)
  have hall := (Finset.sum_eq_sum_iff_of_le (fun l _ ↦ hle l)).mp hsum.symm
  intro l
  exact (hall l (Finset.mem_univ l)).symm

/-- The subgroup $P_{\mathbf{s}} \le S_n$ of permutations whose permutation matrices have no
nonzero entries above the block profile $\mathbf{s}$ (`main.tex:257-258`). -/
def blockPermSubgroup (n : ℕ) (s : List ℕ) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {σ | IsBlockLowerTriangular n s (permGLMatrix σ).1}
  one_mem' r c hblk := by
    have hrc : r ≠ c := fun h ↦ by subst h; omega
    simp [permGLMatrix_apply, hrc.symm]
  mul_mem' {σ₁ σ₂} h₁ h₂ r c hblk := by
    simp only [permGLMatrix_apply, ite_eq_right_iff, one_ne_zero, imp_false]
    intro heq
    rw [Equiv.Perm.mul_apply] at heq
    have h1 := blockIndex_eq_of_isBlockLowerTriangular h₁ (σ₂ c)
    have h2 := blockIndex_eq_of_isBlockLowerTriangular h₂ c
    rw [heq] at h1
    omega
  inv_mem' {σ} h r c hblk := by
    simp only [permGLMatrix_apply, ite_eq_right_iff, one_ne_zero, imp_false]
    intro heq
    have h' : c = σ r := (Equiv.symm_apply_eq σ).mp heq
    have h1 := blockIndex_eq_of_isBlockLowerTriangular h r
    rw [← h'] at h1
    omega

theorem mem_blockPermSubgroup_iff {n : ℕ} {s : List ℕ} {σ : Equiv.Perm (Fin n)} :
    σ ∈ blockPermSubgroup n s ↔ IsBlockLowerTriangular n s (permGLMatrix σ).1 := by
  unfold blockPermSubgroup
  rfl

theorem mem_blockPermSubgroup_iff_blockIndex_eq {n : ℕ} {s : List ℕ} (σ : Equiv.Perm (Fin n)) :
    σ ∈ blockPermSubgroup n s ↔
      ∀ l : Fin n, blockIndexOfList s (σ l) = blockIndexOfList s l := by
  constructor
  · exact blockIndex_eq_of_isBlockLowerTriangular
  · intro heq r c hblk
    simp only [permGLMatrix_apply, ite_eq_right_iff, one_ne_zero, imp_false]
    intro hσc
    have h1 := heq c
    rw [hσc] at h1
    omega

/-- The block lower-triangular affine group $\mathrm{BLTA}(\mathbf{s}) \le S_{2^n}$
(`main.tex:260`). -/
def bltaSubgroup (n : ℕ) (s : List ℕ) : Subgroup (Equiv.Perm (Fin (2 ^ n))) where
  carrier := {π | ∃ A b, affinePerm n A b = π ∧ IsBlockLowerTriangular n s A.1}
  one_mem' := ⟨1, 0, affinePerm_one_zero n, fun r c hblk ↦ by
    have hrc : r ≠ c := fun h ↦ by subst h; omega
    simp [hrc]⟩
  mul_mem' := by
    rintro _ _ ⟨A₁, b₁, rfl, hA₁⟩ ⟨A₂, b₂, rfl, hA₂⟩
    refine ⟨A₁ * A₂, A₁.1 *ᵥ b₂ + b₁, (affinePerm_mul n A₁ A₂ b₁ b₂).symm, ?_⟩
    intro r c hblk
    simp only [Units.val_mul, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hrk : blockIndexOfList s r < blockIndexOfList s k
    · rw [hA₁ r k hrk, zero_mul]
    · have hkc : blockIndexOfList s k < blockIndexOfList s c := by omega
      rw [hA₂ k c hkc, mul_zero]
  inv_mem' := by
    rintro _ ⟨A, b, rfl, hA⟩
    obtain ⟨k, hk0, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite A)
    have hAinv : A⁻¹ = A ^ (k - 1) := by
      rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel hk0, hpow]
    have hpow_blt : ∀ m : ℕ, IsBlockLowerTriangular n s (A ^ m).1 := by
      intro m
      induction m with
      | zero =>
        intro r c hblk
        have hrc : r ≠ c := fun h ↦ by subst h; omega
        simp [hrc]
      | succ m ih =>
        intro r c hblk
        rw [pow_succ']
        simp only [Units.val_mul, Matrix.mul_apply]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hrk : blockIndexOfList s r < blockIndexOfList s k
        · rw [hA r k hrk, zero_mul]
        · have hkc : blockIndexOfList s k < blockIndexOfList s c := by omega
          rw [ih k c hkc, mul_zero]
    refine ⟨A⁻¹, (A⁻¹).1 *ᵥ b, (affinePerm_inv n A b).symm, ?_⟩
    rw [hAinv]
    exact hpow_blt (k - 1)

theorem mem_bltaSubgroup_iff {n : ℕ} {s : List ℕ} {π : Equiv.Perm (Fin (2 ^ n))} :
    π ∈ bltaSubgroup n s ↔ ∃ A b, affinePerm n A b = π ∧ IsBlockLowerTriangular n s A.1 := by
  unfold bltaSubgroup
  rfl

/-- Equivalence with Mathlib's `Matrix.BlockTriangular` predicate using the dual block order. -/
theorem isBlockLowerTriangular_iff_blockTriangular {n : ℕ} (s : List ℕ)
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    IsBlockLowerTriangular n s A ↔
      A.BlockTriangular (fun r : Fin n ↦ OrderDual.toDual (blockIndexOfList s r)) :=
  Iff.rfl

/-- A coordinate-permutation affine automorphism belongs to $\mathrm{BLTA}(\mathbf{s})$ if and
only if the underlying bit permutation belongs to $P_{\mathbf{s}}$. -/
theorem digitPerm_mem_bltaSubgroup_iff {n : ℕ} {s : List ℕ} (σ : Equiv.Perm (Fin n)) :
    digitPerm n σ ∈ bltaSubgroup n s ↔ σ ∈ blockPermSubgroup n s := by
  constructor
  · intro hmem
    rw [mem_bltaSubgroup_iff] at hmem
    rcases hmem with ⟨P', b', hP'_eq, hP'_blt⟩
    rw [mem_blockPermSubgroup_iff]
    intro r c hblk
    have h00 := congr_arg (fun π' ↦ binaryExpansion n (π' 0)) hP'_eq.symm
    have h00' : binaryExpansion n (digitPerm n σ 0) = b' := by
      simpa [Matrix.mulVec_zero] using h00
    have hcc := congr_arg
      (fun π' ↦ binaryExpansion n (π' ((binaryExpansion n).symm (Pi.single c 1)))) hP'_eq
    simp only [binaryExpansion_affinePerm, Equiv.apply_symm_apply, ← h00'] at hcc
    have hl_eq := congr_fun hcc r
    simp only [Pi.add_apply, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
      Matrix.col_apply, binaryExpansion_digitPerm, Equiv.apply_symm_apply,
      binaryExpansion_zero, Pi.zero_apply, add_zero] at hl_eq
    have hP'r0 : P'.1 r c = 0 := hP'_blt r c hblk
    rw [hP'r0] at hl_eq
    have hne : σ c ≠ r := by
      intro h
      have h' : σ.symm r = c := (Equiv.symm_apply_eq σ).mpr h.symm
      simp [h'] at hl_eq
    simp [permGLMatrix_apply, hne]
  · intro hσ
    rw [mem_bltaSubgroup_iff]
    exact ⟨permGLMatrix σ, 0, (digitPerm_eq_affinePerm n σ).symm,
      (mem_blockPermSubgroup_iff).mp hσ⟩

end Papers.arxiv_2305_01214
