module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Facundo Franchino, Karolina Prawda,
   "Structured Pruning of Feedback Delay Networks", arXiv:2610.38768 (v1),
   https://arxiv.org/abs/2610.38768. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Block-Staged Orthogonal Matrices and Structural Spread

This module formalizes the block-staged orthogonal matrix family, orthogonality by construction,
two-channel Givens rotations, constant-geometry routing schedules, structural support spread,
Python-versus-kernel stage conjugation, and arithmetic and coefficient-storage counts for
structured pruning of Feedback Delay Networks (FDNs).

## Main declarations

- `blockIndexEquiv`, `gatherPerm`, `gatherMatrix`: contiguous `(block, offset)` indexing
  `Fin Q × Fin b ≃ Fin (Q * b)` and gather permutation matrix `P_ℓ`.
- `blockDiagMatrix`, `stageLayerMatrix`, `stageLayerApply`: block-diagonal matrix
  `B_ℓ = diag(W 0, ..., W (Q - 1))` and single-stage factor `Φ_ℓ = B_ℓ P_ℓ`.
- `stagedMatrix`, `stagedApply`, `stagedMatrix_mem_orthogonalGroup`: multi-layer staged operator
  `S = (B_{L-1} P_{L-1}) ⋯ (B_0 P_0)` and orthogonality by construction under standard Lean
  axioms.
- `pythonLayerMatrix`, `pythonStagedMatrix`,
  `stagedMatrix_constPerm_eq_conj_pythonStagedMatrix`: conjugation identity
  `S_kernel = Pᵀ * S_py * P` for repeated routing permutations.
- `givensRotation`, `givensRotation_mem_specialOrthogonalGroup`: two-channel plane rotation
  `R(θ)` in `SO(2)`.
- `constGeomGather`, `structuralSupport`, `structuralSupport_card`: constant-geometry gather
  `π(k, j) = k + j * Q` and structural spread count `min (b ^ L) N` for power-of-two sizes.
- `pairwiseOpsCount`, `radix4OpsCount`, `nominalMacOpsCount`, `pairwiseStorageCount`,
  `radix4StorageCount`: operation and coefficient-storage counts and reduction ratios.

## Source correspondence

- Gather layer `Φ_ℓ = B_ℓ P_ℓ`: `blockIndexEquiv`, `gatherPerm`, `gatherMatrix`,
  `blockDiagMatrix`, `stageLayerMatrix`, `stageLayerApply`.
- Staged operator and Orthogonality by construction: `stagedMatrix`, `stagedApply`,
  `stagedApply_eq_mulVec`, `stagedMatrix_mem_orthogonalGroup`.
- Givens plane rotations: `givensRotation`, `givensRotation_mem_specialOrthogonalGroup`,
  `givensRotation_add`, `givensRotation_add_two_pi`.
- Constant-geometry schedules and Structural spread: `constGeomGather`, `structuralSupport`,
  `structuralSupport_card`.
- Arithmetic and storage counts: `pairwiseOpsCount`, `radix4OpsCount`, `nominalMacOpsCount`,
  `pairwiseStorageCount`, `radix4StorageCount`, `pairwise_storage_reduction`,
  `radix4_storage_reduction`.
- Python-versus-kernel product conjugation: `pythonStagedMatrix`,
  `stagedMatrix_constPerm_eq_conj_pythonStagedMatrix`.

## Formalization notes: None.
-/

@[expose] public section

namespace Papers.arxiv_2610_38768

open scoped Matrix

/-! ### Gather permutations and block-diagonal matrices -/

/-- Contiguous block-offset equivalence `Fin Q × Fin b ≃ Fin (Q * b)` sending `(k, j) ↦ b * k + j`
and `i ↦ (i / b, i % b)`. -/
def blockIndexEquiv (Q b : ℕ) : Fin Q × Fin b ≃ Fin (Q * b) where
  toFun p :=
    ⟨b * p.1.1 + p.2.1,
      calc
        b * p.1.1 + p.2.1 < b * p.1.1 + b := Nat.add_lt_add_left p.2.2 _
        _ = (p.1.1 + 1) * b := by ring
        _ ≤ Q * b := Nat.mul_le_mul_right b p.1.2⟩
  invFun i :=
    have hb : 0 < b := Nat.pos_of_ne_zero fun h ↦ absurd i.2 (by simp [h])
    have hi : i.1 < b * Q := by simp [Nat.mul_comm]
    (⟨i.1 / b, Nat.div_lt_of_lt_mul hi⟩, ⟨i.1 % b, Nat.mod_lt i.1 hb⟩)
  left_inv p := by
    rcases p with ⟨k, j⟩
    have hb : 0 < b := Nat.pos_of_ne_zero fun h ↦ absurd j.2 (by simp [h])
    ext
    · change (b * k.1 + j.1) / b = k.1
      rw [Nat.mul_add_div hb, Nat.div_eq_of_lt j.2, Nat.add_zero]
    · change (b * k.1 + j.1) % b = j.1
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
  right_inv i := Fin.ext (Nat.div_add_mod i.1 b)

@[simp]
theorem blockIndexEquiv_apply (Q b : ℕ) (k : Fin Q) (j : Fin b) :
    (blockIndexEquiv Q b (k, j)).1 = b * k.1 + j.1 := rfl

@[simp]
theorem blockIndexEquiv_symm_apply_fst (Q b : ℕ) (i : Fin (Q * b)) :
    ((blockIndexEquiv Q b).symm i).1.1 = i.1 / b := rfl

@[simp]
theorem blockIndexEquiv_symm_apply_snd (Q b : ℕ) (i : Fin (Q * b)) :
    ((blockIndexEquiv Q b).symm i).2.1 = i.1 % b := rfl

/-- Permutation on `Fin (Q * b)` induced by a bijective gather `π : Fin Q × Fin b ≃ Fin (Q * b)`,
mapping contiguous slot `b * k + j` to channel `π (k, j)`. -/
def gatherPerm {Q b : ℕ} (π : Fin Q × Fin b ≃ Fin (Q * b)) : Equiv.Perm (Fin (Q * b)) :=
  (blockIndexEquiv Q b).symm.trans π

@[simp]
theorem gatherPerm_apply_block {Q b : ℕ} (π : Fin Q × Fin b ≃ Fin (Q * b))
    (k : Fin Q) (j : Fin b) :
    gatherPerm π (blockIndexEquiv Q b (k, j)) = π (k, j) := by
  simp [gatherPerm]

/-- Gather permutation matrix `P_ℓ` associated with a bijective gather `π`. -/
def gatherMatrix {Q b : ℕ} (π : Fin Q × Fin b ≃ Fin (Q * b)) :
    Matrix (Fin (Q * b)) (Fin (Q * b)) ℝ :=
  (gatherPerm π).permMatrix ℝ

/-- Multiplying `gatherMatrix π` by `x` places `x (π (k, j))` into contiguous position `(k, j)`. -/
theorem gatherMatrix_mulVec_block {Q b : ℕ} (π : Fin Q × Fin b ≃ Fin (Q * b))
    (x : Fin (Q * b) → ℝ) (k : Fin Q) (j : Fin b) :
    (gatherMatrix π *ᵥ x) (blockIndexEquiv Q b (k, j)) = x (π (k, j)) := by
  simp [gatherMatrix, Matrix.permMatrix_mulVec]

/-- Every gather permutation matrix lies in the real orthogonal group `O(Q * b)`. -/
theorem gatherMatrix_mem_orthogonalGroup {Q b : ℕ} (π : Fin Q × Fin b ≃ Fin (Q * b)) :
    gatherMatrix π ∈ Matrix.orthogonalGroup (Fin (Q * b)) ℝ :=
  Matrix.permMatrix_mem_orthogonalGroup ℝ (gatherPerm π)

/-- Block-diagonal matrix `diag(W 0, ..., W (Q - 1))` of size `(Q * b) × (Q * b)` built from `Q`
independent `b × b` real matrices. -/
def blockDiagMatrix {Q b : ℕ} (W : Fin Q → Matrix (Fin b) (Fin b) ℝ) :
    Matrix (Fin (Q * b)) (Fin (Q * b)) ℝ :=
  Matrix.of fun i j ↦
    if hk : i.1 / b = j.1 / b then
      have hb : 0 < b := Nat.pos_of_ne_zero fun h ↦ absurd i.2 (by simp [h])
      have hi : i.1 < b * Q := by simp [Nat.mul_comm]
      W ⟨i.1 / b, Nat.div_lt_of_lt_mul hi⟩
        ⟨i.1 % b, Nat.mod_lt i.1 hb⟩
        ⟨j.1 % b, Nat.mod_lt j.1 hb⟩
    else
      0

@[simp]
theorem blockDiagMatrix_apply_block {Q b : ℕ} (W : Fin Q → Matrix (Fin b) (Fin b) ℝ)
    (k : Fin Q) (r j : Fin b) :
    blockDiagMatrix W (blockIndexEquiv Q b (k, r)) (blockIndexEquiv Q b (k, j)) = W k r j := by
  have hb : 0 < b := Nat.pos_of_ne_zero fun h ↦ absurd r.2 (by simp [h])
  have hdiv : (blockIndexEquiv Q b (k, r)).1 / b = k.1 := by
    simp [Nat.mul_add_div hb, Nat.div_eq_of_lt r.2]
  have hdiv' : (blockIndexEquiv Q b (k, j)).1 / b = k.1 := by
    simp [Nat.mul_add_div hb, Nat.div_eq_of_lt j.2]
  have hmod : (blockIndexEquiv Q b (k, r)).1 % b = r.1 := by simp [Nat.mod_eq_of_lt r.2]
  have hmod' : (blockIndexEquiv Q b (k, j)).1 % b = j.1 := by simp [Nat.mod_eq_of_lt j.2]
  simp only [blockDiagMatrix, Matrix.of_apply, hdiv, hdiv', dite_true]
  congr 1 <;> exact Fin.ext ‹_›

theorem blockDiagMatrix_apply_of_ne {Q b : ℕ} (W : Fin Q → Matrix (Fin b) (Fin b) ℝ)
    {k₁ k₂ : Fin Q} (hk : k₁ ≠ k₂) (r j : Fin b) :
    blockDiagMatrix W (blockIndexEquiv Q b (k₁, r)) (blockIndexEquiv Q b (k₂, j)) = 0 := by
  have hb : 0 < b := Nat.pos_of_ne_zero fun h ↦ absurd r.2 (by simp [h])
  have hdiv₁ : (blockIndexEquiv Q b (k₁, r)).1 / b = k₁.1 := by
    simp [Nat.mul_add_div hb, Nat.div_eq_of_lt r.2]
  have hdiv₂ : (blockIndexEquiv Q b (k₂, j)).1 / b = k₂.1 := by
    simp [Nat.mul_add_div hb, Nat.div_eq_of_lt j.2]
  have hne : (blockIndexEquiv Q b (k₁, r)).1 / b ≠ (blockIndexEquiv Q b (k₂, j)).1 / b := by
    rw [hdiv₁, hdiv₂]; exact Fin.val_ne_of_ne hk
  simp only [blockDiagMatrix, Matrix.of_apply, hne, dite_false]

/-- Product of two block-diagonal matrices is block-diagonal with blockwise products. -/
theorem blockDiagMatrix_mul {Q b : ℕ} (W₁ W₂ : Fin Q → Matrix (Fin b) (Fin b) ℝ) :
    blockDiagMatrix W₁ * blockDiagMatrix W₂ = blockDiagMatrix (fun k ↦ W₁ k * W₂ k) := by
  ext i j
  obtain ⟨⟨k₁, r₁⟩, rfl⟩ := (blockIndexEquiv Q b).surjective i
  obtain ⟨⟨k₂, r₂⟩, rfl⟩ := (blockIndexEquiv Q b).surjective j
  rw [Matrix.mul_apply, ← Equiv.sum_comp (blockIndexEquiv Q b), Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k₁]
  · by_cases hk : k₁ = k₂
    · subst hk; simp [Matrix.mul_apply]
    · rw [blockDiagMatrix_apply_of_ne _ hk]
      exact Finset.sum_eq_zero fun r _ ↦ by rw [blockDiagMatrix_apply_of_ne W₂ hk, mul_zero]
  · intro k _ hk
    exact Finset.sum_eq_zero fun r _ ↦ by rw [blockDiagMatrix_apply_of_ne W₁ (Ne.symm hk), zero_mul]
  · intro hk; exact False.elim (hk (Finset.mem_univ k₁))

/-- Transpose of a block-diagonal matrix transposes each diagonal block. -/
theorem blockDiagMatrix_transpose {Q b : ℕ} (W : Fin Q → Matrix (Fin b) (Fin b) ℝ) :
    (blockDiagMatrix W)ᵀ = blockDiagMatrix (fun k ↦ (W k)ᵀ) := by
  ext i j
  obtain ⟨⟨k₁, r₁⟩, rfl⟩ := (blockIndexEquiv Q b).surjective i
  obtain ⟨⟨k₂, r₂⟩, rfl⟩ := (blockIndexEquiv Q b).surjective j
  by_cases hk : k₁ = k₂
  · subst hk; simp
  · simp [blockDiagMatrix_apply_of_ne _ hk, blockDiagMatrix_apply_of_ne _ (Ne.symm hk)]

/-- Block-diagonal matrix of `b × b` identities equals the `(Q * b) × (Q * b)` identity matrix. -/
theorem blockDiagMatrix_one (Q b : ℕ) :
    blockDiagMatrix (fun _ : Fin Q ↦ (1 : Matrix (Fin b) (Fin b) ℝ)) = 1 := by
  ext i j
  obtain ⟨⟨k₁, r₁⟩, rfl⟩ := (blockIndexEquiv Q b).surjective i
  obtain ⟨⟨k₂, r₂⟩, rfl⟩ := (blockIndexEquiv Q b).surjective j
  by_cases hk : k₁ = k₂
  · subst hk; simp [Matrix.one_apply]
  · have hne : blockIndexEquiv Q b (k₁, r₁) ≠ blockIndexEquiv Q b (k₂, r₂) := fun h ↦
      hk (congrArg Prod.fst ((blockIndexEquiv Q b).injective h))
    simp [blockDiagMatrix_apply_of_ne _ hk, hne]

/-- If every diagonal block `W k` is orthogonal, then `blockDiagMatrix W` is orthogonal. -/
theorem blockDiagMatrix_mem_orthogonalGroup {Q b : ℕ}
    {W : Fin Q → Matrix (Fin b) (Fin b) ℝ}
    (hW : ∀ k, W k ∈ Matrix.orthogonalGroup (Fin b) ℝ) :
    blockDiagMatrix W ∈ Matrix.orthogonalGroup (Fin (Q * b)) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, blockDiagMatrix_transpose, blockDiagMatrix_mul]
  have hblocks : (fun k ↦ W k * (W k)ᵀ) = fun _ ↦ (1 : Matrix (Fin b) (Fin b) ℝ) := by
    funext k; have hk := hW k; rw [Matrix.mem_orthogonalGroup_iff] at hk; exact hk
  rw [hblocks, blockDiagMatrix_one]

/-- Single-stage matrix `Φ_ℓ = B_ℓ P_ℓ` combining gather routing and block-diagonal mixing. -/
def stageLayerMatrix {Q b : ℕ} (W : Fin Q → Matrix (Fin b) (Fin b) ℝ)
    (π : Fin Q × Fin b ≃ Fin (Q * b)) : Matrix (Fin (Q * b)) (Fin (Q * b)) ℝ :=
  blockDiagMatrix W * gatherMatrix π

/-- Single-stage vector operator `Φ_ℓ(x)` writing `∑ j, W k r j * x (π (k, j))` to slot
`b * k + r`. -/
def stageLayerApply {Q b : ℕ} (W : Fin Q → Matrix (Fin b) (Fin b) ℝ)
    (π : Fin Q × Fin b ≃ Fin (Q * b)) (x : Fin (Q * b) → ℝ) : Fin (Q * b) → ℝ :=
  fun i ↦
    let idx := (blockIndexEquiv Q b).symm i
    ∑ j : Fin b, W idx.1 idx.2 j * x (π (idx.1, j))

@[simp]
theorem stageLayerApply_block {Q b : ℕ} (W : Fin Q → Matrix (Fin b) (Fin b) ℝ)
    (π : Fin Q × Fin b ≃ Fin (Q * b)) (x : Fin (Q * b) → ℝ) (k : Fin Q) (r : Fin b) :
    stageLayerApply W π x (blockIndexEquiv Q b (k, r)) =
      ∑ j : Fin b, W k r j * x (π (k, j)) := by
  simp [stageLayerApply]

/-- Vector application `stageLayerApply W π x` agrees with matrix-vector multiplication by
`stageLayerMatrix W π`. -/
theorem stageLayerApply_eq_mulVec {Q b : ℕ} (W : Fin Q → Matrix (Fin b) (Fin b) ℝ)
    (π : Fin Q × Fin b ≃ Fin (Q * b)) (x : Fin (Q * b) → ℝ) :
    stageLayerApply W π x = stageLayerMatrix W π *ᵥ x := by
  ext i
  obtain ⟨⟨k, r⟩, rfl⟩ := (blockIndexEquiv Q b).surjective i
  rw [stageLayerApply_block, stageLayerMatrix, ← Matrix.mulVec_mulVec]
  change _ = ∑ m : Fin (Q * b),
    blockDiagMatrix W (blockIndexEquiv Q b (k, r)) m * (gatherMatrix π *ᵥ x) m
  rw [← Equiv.sum_comp (blockIndexEquiv Q b), Fintype.sum_prod_type, Finset.sum_eq_single k]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [blockDiagMatrix_apply_block, gatherMatrix_mulVec_block]
  · intro k' _ hk'
    exact Finset.sum_eq_zero fun j _ ↦ by rw [blockDiagMatrix_apply_of_ne W (Ne.symm hk'), zero_mul]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

/-- A single stage `Φ_ℓ = B_ℓ P_ℓ` is orthogonal whenever every block `W k` is orthogonal. -/
theorem stageLayerMatrix_mem_orthogonalGroup {Q b : ℕ}
    {W : Fin Q → Matrix (Fin b) (Fin b) ℝ} (π : Fin Q × Fin b ≃ Fin (Q * b))
    (hW : ∀ k, W k ∈ Matrix.orthogonalGroup (Fin b) ℝ) :
    stageLayerMatrix W π ∈ Matrix.orthogonalGroup (Fin (Q * b)) ℝ :=
  Submonoid.mul_mem _ (blockDiagMatrix_mem_orthogonalGroup hW)
    (gatherMatrix_mem_orthogonalGroup π)

/-! ### Multi-stage feedback operator and orthogonality by construction -/

/-- Complete `L`-layer staged feedback matrix `S = (B_{L-1} P_{L-1}) ⋯ (B_0 P_0)`. -/
def stagedMatrix {Q b : ℕ} :
    {L : ℕ} →
    (Fin L → Fin Q → Matrix (Fin b) (Fin b) ℝ) →
    (Fin L → Fin Q × Fin b ≃ Fin (Q * b)) →
    Matrix (Fin (Q * b)) (Fin (Q * b)) ℝ
  | 0, _, _ => 1
  | L + 1, W, π =>
      stageLayerMatrix (W (Fin.last L)) (π (Fin.last L)) *
        stagedMatrix (fun ℓ ↦ W ℓ.castSucc) (fun ℓ ↦ π ℓ.castSucc)

/-- Iterative `L`-layer evaluation `(Φ_{L-1} ∘ ⋯ ∘ Φ_0)(x)`. -/
def stagedApply {Q b : ℕ} :
    {L : ℕ} →
    (Fin L → Fin Q → Matrix (Fin b) (Fin b) ℝ) →
    (Fin L → Fin Q × Fin b ≃ Fin (Q * b)) →
    (Fin (Q * b) → ℝ) → Fin (Q * b) → ℝ
  | 0, _, _, x => x
  | L + 1, W, π, x =>
      stageLayerApply (W (Fin.last L)) (π (Fin.last L))
        (stagedApply (fun ℓ ↦ W ℓ.castSucc) (fun ℓ ↦ π ℓ.castSucc) x)

/-- Iterative layer evaluation `stagedApply W π x` agrees with multiplication by
`stagedMatrix W π`. -/
theorem stagedApply_eq_mulVec {Q b : ℕ} :
    {L : ℕ} →
    (W : Fin L → Fin Q → Matrix (Fin b) (Fin b) ℝ) →
    (π : Fin L → Fin Q × Fin b ≃ Fin (Q * b)) →
    (x : Fin (Q * b) → ℝ) →
    stagedApply W π x = stagedMatrix W π *ᵥ x
  | 0, _, _, x => by simp [stagedApply, stagedMatrix]
  | L + 1, W, π, x => by
      simp only [stagedApply, stagedMatrix, stageLayerApply_eq_mulVec, ← Matrix.mulVec_mulVec]
      rw [stagedApply_eq_mulVec (fun ℓ ↦ W ℓ.castSucc) (fun ℓ ↦ π ℓ.castSucc) x]

/-- **Orthogonality by construction**: for any fixed bijective gathers `π` and any orthogonal
blocks `W ℓ k ∈ O(b)`, the staged feedback matrix `stagedMatrix W π` lies in `O(Q * b)`. -/
theorem stagedMatrix_mem_orthogonalGroup {Q b : ℕ} :
    {L : ℕ} →
    (W : Fin L → Fin Q → Matrix (Fin b) (Fin b) ℝ) →
    (π : Fin L → Fin Q × Fin b ≃ Fin (Q * b)) →
    (∀ ℓ k, W ℓ k ∈ Matrix.orthogonalGroup (Fin b) ℝ) →
    stagedMatrix W π ∈ Matrix.orthogonalGroup (Fin (Q * b)) ℝ
  | 0, _, _, _ => Submonoid.one_mem _
  | L + 1, W, π, hW =>
      Submonoid.mul_mem _
        (stageLayerMatrix_mem_orthogonalGroup (π (Fin.last L)) (hW (Fin.last L)))
        (stagedMatrix_mem_orthogonalGroup (fun ℓ ↦ W ℓ.castSucc) (fun ℓ ↦ π ℓ.castSucc)
          fun ℓ k ↦ hW ℓ.castSucc k)

/-- Python-convention layer matrix `P B_ℓ` applying mixing before routing. -/
def pythonLayerMatrix {Q b : ℕ} (W : Fin Q → Matrix (Fin b) (Fin b) ℝ)
    (π : Fin Q × Fin b ≃ Fin (Q * b)) : Matrix (Fin (Q * b)) (Fin (Q * b)) ℝ :=
  gatherMatrix π * blockDiagMatrix W

/-- Python-convention multi-layer product `S_py = (P B_{L-1}) ⋯ (P B_0)` for a repeated
permutation `π₀`. -/
def pythonStagedMatrix {Q b : ℕ} :
    {L : ℕ} →
    (Fin L → Fin Q → Matrix (Fin b) (Fin b) ℝ) →
    (Fin Q × Fin b ≃ Fin (Q * b)) →
    Matrix (Fin (Q * b)) (Fin (Q * b)) ℝ
  | 0, _, _ => 1
  | L + 1, W, π₀ =>
      pythonLayerMatrix (W (Fin.last L)) π₀ *
        pythonStagedMatrix (fun ℓ ↦ W ℓ.castSucc) π₀

/-- Conjugation relation between kernel-convention `S_kernel = (B_{L-1} P) ⋯ (B_0 P)` and
Python-convention `S_py = (P B_{L-1}) ⋯ (P B_0)` for a repeated gather `π₀`:
`S_kernel = Pᵀ * S_py * P`. -/
theorem stagedMatrix_constPerm_eq_conj_pythonStagedMatrix {Q b : ℕ} :
    {L : ℕ} →
    (W : Fin L → Fin Q → Matrix (Fin b) (Fin b) ℝ) →
    (π₀ : Fin Q × Fin b ≃ Fin (Q * b)) →
    stagedMatrix W (fun _ ↦ π₀) =
      (gatherMatrix π₀)ᵀ * pythonStagedMatrix W π₀ * gatherMatrix π₀
  | 0, _, π₀ => by
      have horth := gatherMatrix_mem_orthogonalGroup π₀
      rw [Matrix.mem_orthogonalGroup_iff'] at horth
      simp [stagedMatrix, pythonStagedMatrix, horth]
  | L + 1, W, π₀ => by
      have horth := gatherMatrix_mem_orthogonalGroup π₀
      have hPPt : gatherMatrix π₀ * (gatherMatrix π₀)ᵀ = 1 := by
        rw [Matrix.mem_orthogonalGroup_iff] at horth; exact horth
      have hPtP : (gatherMatrix π₀)ᵀ * gatherMatrix π₀ = 1 := by
        rw [Matrix.mem_orthogonalGroup_iff'] at horth; exact horth
      have ih := stagedMatrix_constPerm_eq_conj_pythonStagedMatrix
        (fun ℓ ↦ W ℓ.castSucc) π₀
      simp only [stagedMatrix, pythonStagedMatrix, stageLayerMatrix, pythonLayerMatrix]
      rw [ih]
      calc
        blockDiagMatrix (W (Fin.last L)) * gatherMatrix π₀ *
            ((gatherMatrix π₀)ᵀ * pythonStagedMatrix (fun ℓ ↦ W ℓ.castSucc) π₀ *
              gatherMatrix π₀)
          = blockDiagMatrix (W (Fin.last L)) * (gatherMatrix π₀ * (gatherMatrix π₀)ᵀ) *
              pythonStagedMatrix (fun ℓ ↦ W ℓ.castSucc) π₀ * gatherMatrix π₀ := by
              simp only [Matrix.mul_assoc]
        _ = ((gatherMatrix π₀)ᵀ * gatherMatrix π₀) * blockDiagMatrix (W (Fin.last L)) *
              pythonStagedMatrix (fun ℓ ↦ W ℓ.castSucc) π₀ * gatherMatrix π₀ := by
              rw [hPPt, Matrix.mul_one, hPtP, Matrix.one_mul]
        _ = (gatherMatrix π₀)ᵀ *
              (gatherMatrix π₀ * blockDiagMatrix (W (Fin.last L)) *
                pythonStagedMatrix (fun ℓ ↦ W ℓ.castSucc) π₀) *
              gatherMatrix π₀ := by
              simp only [Matrix.mul_assoc]

/-- Specialization of `stagedMatrix_constPerm_eq_conj_pythonStagedMatrix` to identical blocks `W`
across all layers. -/
theorem stagedMatrix_const_eq_conj_pythonStagedMatrix {Q b L : ℕ}
    (W : Fin Q → Matrix (Fin b) (Fin b) ℝ) (π₀ : Fin Q × Fin b ≃ Fin (Q * b)) :
    stagedMatrix (fun _ : Fin L ↦ W) (fun _ : Fin L ↦ π₀) =
      (gatherMatrix π₀)ᵀ * pythonStagedMatrix (fun _ : Fin L ↦ W) π₀ * gatherMatrix π₀ :=
  stagedMatrix_constPerm_eq_conj_pythonStagedMatrix (fun _ : Fin L ↦ W) π₀

/-! ### Two-channel Givens rotations -/

/-- Two-channel plane (Givens) rotation `R(θ)` with entries `[[cos θ, -sin θ], [sin θ, cos θ]]`. -/
noncomputable def givensRotation (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => Real.cos θ
    | 0, 1 => -Real.sin θ
    | 1, 0 => Real.sin θ
    | 1, 1 => Real.cos θ

@[simp]
theorem givensRotation_zero_zero (θ : ℝ) : givensRotation θ 0 0 = Real.cos θ := rfl

@[simp]
theorem givensRotation_zero_one (θ : ℝ) : givensRotation θ 0 1 = -Real.sin θ := rfl

@[simp]
theorem givensRotation_one_zero (θ : ℝ) : givensRotation θ 1 0 = Real.sin θ := rfl

@[simp]
theorem givensRotation_one_one (θ : ℝ) : givensRotation θ 1 1 = Real.cos θ := rfl

/-- Every Givens rotation has unit determinant. -/
theorem givensRotation_det (θ : ℝ) : (givensRotation θ).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [givensRotation_zero_zero, givensRotation_zero_one, givensRotation_one_zero,
    givensRotation_one_one]
  linarith [Real.cos_sq_add_sin_sq θ]

/-- Every Givens rotation lies in the special orthogonal group `SO(2)`. -/
theorem givensRotation_mem_specialOrthogonalGroup (θ : ℝ) :
    givensRotation θ ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff]
  refine ⟨rfl, by simp, ?_⟩
  simpa [sq] using Real.cos_sq_add_sin_sq θ

/-- Every Givens rotation lies in the orthogonal group `O(2)`. -/
theorem givensRotation_mem_orthogonalGroup (θ : ℝ) :
    givensRotation θ ∈ Matrix.orthogonalGroup (Fin 2) ℝ :=
  (Matrix.mem_specialOrthogonalGroup_iff.mp (givensRotation_mem_specialOrthogonalGroup θ)).1

/-- Zero-angle Givens rotation equals the `2 × 2` identity matrix. -/
theorem givensRotation_zero : givensRotation 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Angle addition law `R(θ₁ + θ₂) = R(θ₁) * R(θ₂)`. -/
theorem givensRotation_add (θ₁ θ₂ : ℝ) :
    givensRotation (θ₁ + θ₂) = givensRotation θ₁ * givensRotation θ₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

/-- Transposing a Givens rotation negates its angle: `R(θ)ᵀ = R(-θ)`. -/
theorem givensRotation_transpose (θ : ℝ) : (givensRotation θ)ᵀ = givensRotation (-θ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Periodicity of Givens rotations modulo `2π`. -/
theorem givensRotation_add_two_pi (θ : ℝ) :
    givensRotation (θ + 2 * Real.pi) = givensRotation θ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-! ### Constant-geometry schedules and structural spread -/

/-- Constant-geometry gather `π(k, j) = k + j * Q` pairing strided inputs across `b` sub-bands of
length `Q = N / b`. -/
def constGeomGather (Q b : ℕ) : Fin Q × Fin b ≃ Fin (Q * b) where
  toFun p :=
    ⟨p.1.1 + p.2.1 * Q,
      calc
        p.1.1 + p.2.1 * Q < Q + p.2.1 * Q := Nat.add_lt_add_right p.1.2 _
        _ = (p.2.1 + 1) * Q := by ring
        _ ≤ b * Q := Nat.mul_le_mul_right Q p.2.2
        _ = Q * b := Nat.mul_comm b Q⟩
  invFun i :=
    have hQ : 0 < Q := Nat.pos_of_ne_zero fun h ↦ absurd i.2 (by simp [h])
    (⟨i.1 % Q, Nat.mod_lt i.1 hQ⟩, ⟨i.1 / Q, Nat.div_lt_of_lt_mul i.2⟩)
  left_inv p := by
    rcases p with ⟨k, j⟩
    have hQ : 0 < Q := Nat.pos_of_ne_zero fun h ↦ absurd k.2 (by simp [h])
    ext
    · change (k.1 + j.1 * Q) % Q = k.1
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.2]
    · change (k.1 + j.1 * Q) / Q = j.1
      rw [Nat.add_mul_div_right _ _ hQ, Nat.div_eq_of_lt k.2, Nat.zero_add]
  right_inv i := by
    ext; change i.1 % Q + i.1 / Q * Q = i.1
    rw [Nat.mul_comm (i.1 / Q) Q]; exact Nat.mod_add_div i.1 Q

@[simp]
theorem constGeomGather_apply (Q b : ℕ) (k : Fin Q) (j : Fin b) :
    (constGeomGather Q b (k, j)).1 = k.1 + j.1 * Q := rfl

/-- Inductive `L`-layer structural dependency set of output channel `o` under `constGeomGather`. -/
def structuralSupport (Q b : ℕ) : ℕ → Fin (Q * b) → Finset (Fin (Q * b))
  | 0, o => {o}
  | L + 1, o =>
      have ho : o.1 < b * Q := by simp [Nat.mul_comm]
      let rowBlock : Fin Q := ⟨o.1 / b, Nat.div_lt_of_lt_mul ho⟩
      (Finset.univ.image fun j : Fin b ↦ constGeomGather Q b (rowBlock, j)).biUnion
        (structuralSupport Q b L)

private def inStructuralBand (a c L o x : ℕ) : Prop :=
  x % 2 ^ (a - min (c * L) a) = o / 2 ^ min (c * L) a

private theorem inStructuralBand_succ_iff {a c L o x : ℕ}
    (hc : c ≤ a) (ho : o < 2 ^ a) :
    (∃ j : ℕ, j < 2 ^ c ∧
      inStructuralBand a c L (o / 2 ^ c + j * 2 ^ (a - c)) x) ↔
      inStructuralBand a c (L + 1) o x := by
  dsimp only [inStructuralBand]
  set m := min (c * L) a
  set m' := min (c * (L + 1)) a
  by_cases hle : c * (L + 1) ≤ a
  · have hm : m = c * L := min_eq_left (le_trans (Nat.mul_le_mul_left c (Nat.le_succ L)) hle)
    have hm' : m' = c * (L + 1) := min_eq_left hle
    have hcm : c + m = m' := by rw [hm, hm']; ring
    have hdiv_pow : 2 ^ (a - c) = 2 ^ (a - m') * 2 ^ m := by rw [← pow_add]; congr 1; omega
    have hstep_val : ∀ j : ℕ,
        (o / 2 ^ c + j * 2 ^ (a - c)) / 2 ^ m = o / 2 ^ m' + j * 2 ^ (a - m') := fun j ↦ by
      rw [hdiv_pow, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos m),
        Nat.div_div_eq_div_mul, ← pow_add, hcm]
    have hdvd : 2 ^ (a - m') ∣ 2 ^ (a - m) := pow_dvd_pow 2 (by omega)
    have hrem_bound : o / 2 ^ m' < 2 ^ (a - m') := by
      apply Nat.div_lt_of_lt_mul; rw [← pow_add, Nat.add_sub_of_le (by omega)]; exact ho
    constructor
    · rintro ⟨j, -, hj⟩
      rw [hstep_val j] at hj
      calc
        x % 2 ^ (a - m') = (x % 2 ^ (a - m)) % 2 ^ (a - m') :=
          (Nat.mod_mod_of_dvd x hdvd).symm
        _ = (o / 2 ^ m' + j * 2 ^ (a - m')) % 2 ^ (a - m') := by rw [hj]
        _ = (o / 2 ^ m') % 2 ^ (a - m') := Nat.add_mul_mod_self_right _ _ _
        _ = o / 2 ^ m' := Nat.mod_eq_of_lt hrem_bound
    · intro h
      let r := x % 2 ^ (a - m)
      have hr_lt : r < 2 ^ (a - m') * 2 ^ c := by
        rw [← pow_add]; have hexp : a - m' + c = a - m := by omega
        rw [hexp]; exact Nat.mod_lt x (Nat.two_pow_pos _)
      refine ⟨r / 2 ^ (a - m'), Nat.div_lt_of_lt_mul hr_lt, ?_⟩
      rw [hstep_val]
      have hrmod : r % 2 ^ (a - m') = o / 2 ^ m' := by rw [Nat.mod_mod_of_dvd x hdvd, h]
      calc
        r = r % 2 ^ (a - m') + 2 ^ (a - m') * (r / 2 ^ (a - m')) :=
          (Nat.mod_add_div r (2 ^ (a - m'))).symm
        _ = o / 2 ^ m' + (r / 2 ^ (a - m')) * 2 ^ (a - m') := by rw [hrmod, Nat.mul_comm]
  · have hlt_a : a < c * (L + 1) := Nat.lt_of_not_ge hle
    have hm' : m' = a := min_eq_right (Nat.le_of_lt hlt_a)
    have hrhs : x % 2 ^ (a - m') = o / 2 ^ m' := by
      rw [hm', Nat.sub_self, pow_zero, Nat.mod_one, Nat.div_eq_of_lt ho]
    refine ⟨fun _ ↦ hrhs, fun _ ↦ ?_⟩
    by_cases hma : a ≤ c * L
    · have hm : m = a := min_eq_right hma
      refine ⟨0, Nat.two_pow_pos c, ?_⟩
      rw [hm, Nat.sub_self, pow_zero, Nat.mod_one, zero_mul, Nat.add_zero]
      exact (Nat.div_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self o _) ho)).symm
    · have hm : m = c * L := min_eq_left (Nat.le_of_not_ge hma)
      have hm_bounds : a - c < m ∧ m < a := by
        have h1 : a < c * L + c := by simpa [Nat.mul_add] using hlt_a
        have h2 : c * L < a := Nat.lt_of_not_ge hma
        omega
      let d := m - (a - c); let e := a - m; let q := x % 2 ^ e
      have hde : d + e = c := by omega
      have hdm : d + (a - c) = m := by omega
      have hq_lt : q < 2 ^ e := Nat.mod_lt x (Nat.two_pow_pos e)
      refine ⟨q * 2 ^ d, ?_, ?_⟩
      · calc
          q * 2 ^ d < 2 ^ e * 2 ^ d := Nat.mul_lt_mul_of_pos_right hq_lt (Nat.two_pow_pos d)
          _ = 2 ^ (e + d) := (pow_add 2 e d).symm
          _ = 2 ^ c := by rw [Nat.add_comm e d, hde]
      · have hpow_m : 2 ^ d * 2 ^ (a - c) = 2 ^ m := by rw [← pow_add, hdm]
        have ho_lt_m : o / 2 ^ c < 2 ^ m := by
          have ho_div : o / 2 ^ c < 2 ^ (a - c) := by
            apply Nat.div_lt_of_lt_mul; rw [← pow_add, Nat.add_sub_of_le hc]; exact ho
          exact lt_of_lt_of_le ho_div (Nat.pow_le_pow_right (by decide) (by omega))
        calc
          q = 0 + q := (Nat.zero_add q).symm
          _ = (o / 2 ^ c) / 2 ^ m + q := by rw [Nat.div_eq_of_lt ho_lt_m]
          _ = (o / 2 ^ c + q * 2 ^ m) / 2 ^ m :=
            (Nat.add_mul_div_right _ _ (Nat.two_pow_pos m)).symm
          _ = (o / 2 ^ c + (q * 2 ^ d) * 2 ^ (a - c)) / 2 ^ m := by rw [Nat.mul_assoc, hpow_m]

private theorem mem_structuralSupport_iff {N Q b a c : ℕ}
    (hN : N = 2 ^ a) (hb : b = 2 ^ c) (hc : c ≤ a) (hQ : Q = 2 ^ (a - c)) (hQb : Q * b = N) :
    ∀ (L : ℕ) (o x : Fin (Q * b)),
      x ∈ structuralSupport Q b L o ↔ inStructuralBand a c L o.1 x.1
  | 0, o, x => by
      have hx : x.1 < 2 ^ a := by simpa [hQb, hN] using x.2
      simp only [structuralSupport, Finset.mem_singleton, inStructuralBand, Nat.mul_zero,
        Nat.zero_min, Nat.sub_zero, pow_zero, Nat.div_one, Nat.mod_eq_of_lt hx, Fin.ext_iff]
  | L + 1, o, x => by
      have ho : o.1 < 2 ^ a := by simpa [hQb, hN] using o.2
      have ho_bq : o.1 < b * Q := by simp [Nat.mul_comm]
      simp only [structuralSupport, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨_, ⟨j, rfl⟩, hxL⟩
        rw [mem_structuralSupport_iff hN hb hc hQ hQb L] at hxL
        simp only [constGeomGather_apply, hb, hQ] at hxL
        exact (inStructuralBand_succ_iff hc ho).mp ⟨j.1, hb ▸ j.2, hxL⟩
      · intro h
        obtain ⟨jVal, hjVal, hxL⟩ := (inStructuralBand_succ_iff hc ho).mpr h
        let j : Fin b := ⟨jVal, hb.symm ▸ hjVal⟩
        refine ⟨constGeomGather Q b (⟨o.1 / b, Nat.div_lt_of_lt_mul ho_bq⟩, j), ⟨j, rfl⟩, ?_⟩
        rw [mem_structuralSupport_iff hN hb hc hQ hQb L]
        simpa [constGeomGather_apply, hb, hQ] using hxL

/-- **Structural spread**: for a power-of-two network `N = 2 ^ a` with block size `b = 2 ^ c`
(`1 ≤ c ≤ a`) and `Q = 2 ^ (a - c)` blocks per layer, the `L`-layer constant-geometry support
of any output channel `o` has cardinality `min (b ^ L) N`. -/
theorem structuralSupport_card {N Q b a c : ℕ}
    (hN : N = 2 ^ a) (hb : b = 2 ^ c) (_hc1 : 1 ≤ c) (hc : c ≤ a)
    (hQ : Q = 2 ^ (a - c)) (hQb : Q * b = N) (L : ℕ) (o : Fin (Q * b)) :
    (structuralSupport Q b L o).card = min (b ^ L) N := by
  set m := min (c * L) a; set e := a - m
  have hm_le : m ≤ a := min_le_right _ _
  have hme : m + e = a := by omega
  have ho : o.1 < 2 ^ a := by simpa [hQb, hN] using o.2
  have hk_lt : o.1 / 2 ^ m < 2 ^ e := by
    apply Nat.div_lt_of_lt_mul; rw [← pow_add, hme]; exact ho
  let embed : Fin (2 ^ m) → Fin (Q * b) := fun q ↦
    ⟨q.1 * 2 ^ e + o.1 / 2 ^ m,
      (calc
        q.1 * 2 ^ e + o.1 / 2 ^ m < q.1 * 2 ^ e + 2 ^ e := Nat.add_lt_add_left hk_lt _
        _ = (q.1 + 1) * 2 ^ e := by ring
        _ ≤ 2 ^ m * 2 ^ e := Nat.mul_le_mul_right _ q.2
        _ = 2 ^ a := by rw [← pow_add, hme]).trans_eq (hN.symm.trans hQb.symm)⟩
  have hembed_inj : Function.Injective embed := fun q₁ q₂ h ↦
    Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos e)
      (Nat.add_right_cancel (congrArg Fin.val h)))
  have hsupp_eq : structuralSupport Q b L o = Finset.univ.image embed := by
    ext x
    rw [mem_structuralSupport_iff hN hb hc hQ hQb L, Finset.mem_image]
    dsimp only [inStructuralBand]
    constructor
    · intro hxband
      have hx : x.1 < 2 ^ e * 2 ^ m := by
        rw [← pow_add, Nat.add_comm e m, hme, ← hN, ← hQb]; exact x.2
      refine ⟨⟨x.1 / 2 ^ e, Nat.div_lt_of_lt_mul hx⟩, Finset.mem_univ _, ?_⟩
      ext; dsimp only [embed]; rw [← hxband, Nat.mul_comm (x.1 / 2 ^ e)]
      exact Nat.div_add_mod x.1 (2 ^ e)
    · rintro ⟨q, -, rfl⟩
      dsimp only [embed]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hk_lt]
  rw [hsupp_eq, Finset.card_image_of_injective _ hembed_inj, Finset.card_univ, Fintype.card_fin,
    hb, hN, ← pow_mul]
  dsimp only [m]
  rcases le_total (c * L) a with hle | hge
  · rw [min_eq_left hle, min_eq_left (Nat.pow_le_pow_right (by decide) hle)]
  · rw [min_eq_right hge, min_eq_right (Nat.pow_le_pow_right (by decide) hge)]

/-! ### Operation and coefficient-storage counts -/

/-- Scalar arithmetic operations (4 multiplications and 2 additions per `2 × 2` block) for an
`N`-channel, `L`-layer pairwise staged operator: `3 * N * L`. -/
def pairwiseOpsCount (N L : ℕ) : ℕ := 3 * N * L

/-- Scalar arithmetic operations (16 multiplications and 12 additions per `4 × 4` block) for an
`N`-channel, `L`-layer radix-4 staged operator: `7 * N * L`. -/
def radix4OpsCount (N L : ℕ) : ℕ := 7 * N * L

/-- Nominal multiply-accumulate operation count `2 * b * N * L` for block size `b`. -/
def nominalMacOpsCount (b N L : ℕ) : ℕ := 2 * b * N * L

/-- Coefficient storage count `N * L` for pairwise `(cos θ, sin θ)` rotation stages. -/
def pairwiseStorageCount (N L : ℕ) : ℕ := N * L

/-- Coefficient storage count `4 * N * L` for explicit `4 × 4` radix-4 blocks. -/
def radix4StorageCount (N L : ℕ) : ℕ := 4 * N * L

/-- Summing 4 multiplications and 2 additions across `N / 2` blocks and `L` layers yields
`pairwiseOpsCount N L = 3 * N * L` for even `N`. -/
theorem pairwiseOpsCount_eq_block_sum {N L : ℕ} (hN : Even N) :
    (N / 2) * (4 + 2) * L = pairwiseOpsCount N L := by
  rcases hN with ⟨k, rfl⟩
  have hdiv : (k + k) / 2 = k := by omega
  rw [hdiv, pairwiseOpsCount]; ring

/-- Summing 16 multiplications and 12 additions across `N / 4` blocks and `L` layers yields
`radix4OpsCount N L = 7 * N * L` when `4 ∣ N`. -/
theorem radix4OpsCount_eq_block_sum {N L : ℕ} (hN : 4 ∣ N) :
    (N / 4) * (16 + 12) * L = radix4OpsCount N L := by
  rcases hN with ⟨k, rfl⟩
  have hdiv : 4 * k / 4 = k := Nat.mul_div_right k (by decide)
  rw [hdiv, radix4OpsCount]; ring

/-- Coefficient storage reduction factor relative to a dense `N × N` matrix is `N / L` for
pairwise rotation stages. -/
theorem pairwise_storage_reduction {N L : ℕ} (hN : 0 < N) (_hL : 0 < L) :
    N ^ 2 / pairwiseStorageCount N L = N / L := by
  rw [pairwiseStorageCount, sq, Nat.mul_div_mul_left N L hN]

/-- Coefficient storage reduction factor relative to a dense `N × N` matrix is `N / (4 * L)` for
radix-4 stages. -/
theorem radix4_storage_reduction {N L : ℕ} (hN : 0 < N) (_hL : 0 < L) :
    N ^ 2 / radix4StorageCount N L = N / (4 * L) := by
  rw [radix4StorageCount, sq, Nat.mul_comm 4 N, Nat.mul_assoc N 4 L,
    Nat.mul_div_mul_left N (4 * L) hN]

/-- Definitional unfolding of `gatherPerm`. -/
theorem gatherPerm_def {Q b : ℕ} (π : Fin Q × Fin b ≃ Fin (Q * b)) :
    gatherPerm π = (blockIndexEquiv Q b).symm.trans π := rfl

/-- Definitional unfolding of `gatherMatrix`. -/
theorem gatherMatrix_def {Q b : ℕ} (π : Fin Q × Fin b ≃ Fin (Q * b)) :
    gatherMatrix π = (gatherPerm π).permMatrix ℝ := rfl

/-- Entry formula for `blockDiagMatrix W` when `i.1 / b ≠ j.1 / b`. -/
theorem blockDiagMatrix_apply_of_div_ne {Q b : ℕ} (W : Fin Q → Matrix (Fin b) (Fin b) ℝ)
    {i j : Fin (Q * b)} (hne : i.1 / b ≠ j.1 / b) :
    blockDiagMatrix W i j = 0 := by
  simp only [blockDiagMatrix, Matrix.of_apply, hne, dite_false]

/-- Definitional unfolding of `stageLayerMatrix`. -/
theorem stageLayerMatrix_def {Q b : ℕ} (W : Fin Q → Matrix (Fin b) (Fin b) ℝ)
    (π : Fin Q × Fin b ≃ Fin (Q * b)) :
    stageLayerMatrix W π = blockDiagMatrix W * gatherMatrix π := rfl

/-- Zero-layer staged matrix equals the identity matrix. -/
theorem stagedMatrix_zero {Q b : ℕ}
    (W : Fin 0 → Fin Q → Matrix (Fin b) (Fin b) ℝ)
    (π : Fin 0 → Fin Q × Fin b ≃ Fin (Q * b)) :
    stagedMatrix W π = 1 := rfl

/-- Inductive step for `stagedMatrix` at depth `L + 1`. -/
theorem stagedMatrix_succ {Q b L : ℕ}
    (W : Fin (L + 1) → Fin Q → Matrix (Fin b) (Fin b) ℝ)
    (π : Fin (L + 1) → Fin Q × Fin b ≃ Fin (Q * b)) :
    stagedMatrix W π =
      stageLayerMatrix (W (Fin.last L)) (π (Fin.last L)) *
        stagedMatrix (fun ℓ ↦ W ℓ.castSucc) (fun ℓ ↦ π ℓ.castSucc) := rfl

/-- Forward application formula for `constGeomGather`. -/
@[simp]
theorem constGeomGather_apply_val (Q b : ℕ) (k : Fin Q) (j : Fin b) :
    (constGeomGather Q b (k, j)).1 = k.1 + j.1 * Q := rfl

end Papers.arxiv_2610_38768
