module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rosa M. Fernández-Alcalá, José D.
   Jiménez-López, Nicolas Le Bihan, Clive Cheong Took, "An Optimal Linear Fusion Estimation
   Algorithm of Reduced Dimension for T-Proper Systems with Multiple Packet Dropouts",
   arXiv:2410.14378 (v1), https://arxiv.org/abs/2410.14378, DOI:
   https://doi.org/10.3390/s23084047. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14378.SecondOrder

/-!
# Properness Conditions for the Packet-Dropout State-Space Model (Proposition 1)

This module formalizes Proposition 1 (`prooo`, `template.tex:489-521`) of `arXiv:2410.14378v1` for
both `𝕋_1`-proper and `𝕋_2`-proper multi-sensor packet-dropout systems:

- Unified `Fin 4`-block-diagonal matrix algebra (`IsBlockDiagBy`, `IsBlockDiagT1`, `IsBlockDiagT2`)
  including closure under matrix inversion (`IsBlockDiagBy.inv`) and singular-covariance necessity
  (`IsBlockDiagBy.conj_hermitian_of_mul`).
- Hadamard-product preservation of `𝕋_1`- and `𝕋_2`-block-diagonality under the unitary
  transformation `Υ = I_R ⊗ 𝒯` and Bernoulli covariance matrices.
- Proposition 1(1) (`prop1_state_T1_necessity`, `prop1_state_T1_of`, `prop1_state_T1_iff_of_isUnit`,
  `prop1_joint_T1`): exact state `𝕋_1`-properness characterization (both unconditionally via
  `Φ̄(t) Γ_{x̄}(t, t)` and via `Φ̄(t)` when `Γ_{x̄}(t, t)` is invertible) and joint/cross
  `𝕋_1`-properness of `x` and `y^{(r)}`.
- Proposition 1(2) (`prop1_state_T2_necessity`, `prop1_state_T2_of`, `prop1_state_T2_iff_of_isUnit`,
  `prop1_joint_T2`): exact state `𝕋_2`-properness characterization and repaired joint/cross
  `𝕋_2`-properness under the mathematically correct Bernoulli pairing
  `p_{j,η'}^{(r)}(t) = p_{j,r}^{(r)}(t)`, `p_{j,η''}^{(r)}(t) = p_{j,η}^{(r)}(t)`.

## Source correspondence

Source: `template.tex` (`arXiv:2410.14378v1`).

- Proposition 1(1) (`prooo`, `template.tex:489-499`, `\eqref{F1}`): `isBlockDiagT1_barPhi_iff`,
  `prop1_state_T1_of`, `prop1_state_T1_necessity`, `prop1_state_T1_iff_of_isUnit`, `prop1_joint_T1`.
- Proposition 1(2) (`prooo`, `template.tex:501-521`, `\eqref{F2}`): `isBlockDiagT2_barPhi_iff`,
  `prop1_state_T2_of`, `prop1_state_T2_necessity`, `prop1_state_T2_iff_of_isUnit`, `prop1_joint_T2`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix Kronecker

namespace Papers.arxiv_2410_14378

section BlockDiagonalAlgebra

/-- Block-diagonality of a `(Fin 4 × ι) × (Fin 4 × κ)` tessarine matrix with respect to a
block partition `blk : Fin 4 → β`. -/
def IsBlockDiagBy {β ι κ : Type*} (blk : Fin 4 → β)
    (A : Matrix (Fin 4 × ι) (Fin 4 × κ) Tessarine) : Prop :=
  ∀ (a b : Fin 4) (i : ι) (j : κ), blk a ≠ blk b → A (a, i) (b, j) = 0

/-- `𝕋_1`-block-diagonality (`4 × 4` block-diagonal, `a ≠ b → 0`). -/
abbrev IsBlockDiagT1 {ι κ : Type*} (A : Matrix (Fin 4 × ι) (Fin 4 × κ) Tessarine) : Prop :=
  IsBlockDiagBy id A

/-- `𝕋_2`-block-diagonality (`2 × 2` block-diagonal, `a / 2 ≠ b / 2 → 0`). -/
abbrev IsBlockDiagT2 {ι κ : Type*} (A : Matrix (Fin 4 × ι) (Fin 4 × κ) Tessarine) : Prop :=
  IsBlockDiagBy (fun a : Fin 4 ↦ a.val / 2) A

/-- Row-sensor `Fin 4`-block-diagonality for `(Fin 4 × ι) × (R × Fin 4 × κ)` matrices. -/
def IsSensorRowBlockDiagBy {β R ι κ : Type*} (blk : Fin 4 → β)
    (A : Matrix (Fin 4 × ι) (R × Fin 4 × κ) Tessarine) : Prop :=
  ∀ (a b : Fin 4) (r : R) (i : ι) (j : κ), blk a ≠ blk b → A (a, i) (r, b, j) = 0

/-- Multi-sensor `Fin 4`-block-diagonality for `(R × Fin 4 × ι) × (R × Fin 4 × κ)` matrices. -/
def IsSensorBlockDiagBy {β R ι κ : Type*} (blk : Fin 4 → β)
    (A : Matrix (R × Fin 4 × ι) (R × Fin 4 × κ) Tessarine) : Prop :=
  ∀ (r₁ r₂ : R) (a b : Fin 4) (i : ι) (j : κ), blk a ≠ blk b → A (r₁, a, i) (r₂, b, j) = 0

/-- Multi-sensor `𝕋_1`-block-diagonality. -/
abbrev IsSensorBlockDiagT1 {R ι κ : Type*}
    (A : Matrix (R × Fin 4 × ι) (R × Fin 4 × κ) Tessarine) : Prop :=
  IsSensorBlockDiagBy id A

/-- Multi-sensor `𝕋_2`-block-diagonality. -/
abbrev IsSensorBlockDiagT2 {R ι κ : Type*}
    (A : Matrix (R × Fin 4 × ι) (R × Fin 4 × κ) Tessarine) : Prop :=
  IsSensorBlockDiagBy (fun a : Fin 4 ↦ a.val / 2) A

/-- Row-sensor `𝕋_1`-block-diagonality. -/
abbrev IsSensorRowBlockDiagT1 {R ι κ : Type*}
    (A : Matrix (Fin 4 × ι) (R × Fin 4 × κ) Tessarine) : Prop :=
  IsSensorRowBlockDiagBy id A

/-- Row-sensor `𝕋_2`-block-diagonality. -/
abbrev IsSensorRowBlockDiagT2 {R ι κ : Type*}
    (A : Matrix (Fin 4 × ι) (R × Fin 4 × κ) Tessarine) : Prop :=
  IsSensorRowBlockDiagBy (fun a : Fin 4 ↦ a.val / 2) A

/-- Equivalence between `a.val / 2 ≠ b.val / 2` and `(a.val < 2 ↔ 2 ≤ b.val)` on `Fin 4`. -/
lemma fin4_div_two_ne_iff (a b : Fin 4) :
    a.val / 2 ≠ b.val / 2 ↔ (a.val < 2 ↔ 2 ≤ b.val) := by
  fin_cases a <;> fin_cases b <;> decide

/-- `barPhi F` is `𝕋_1`-block-diagonal iff `F 1 = 0 ∧ F 2 = 0 ∧ F 3 = 0`. -/
theorem isBlockDiagT1_barPhi_iff {ι : Type*} (F : Fin 4 → Matrix ι ι Tessarine) :
    IsBlockDiagT1 (barPhi F) ↔ F 1 = 0 ∧ F 2 = 0 ∧ F 3 = 0 := by
  constructor
  · intro h
    refine ⟨Matrix.ext fun i j ↦ ?_, Matrix.ext fun i j ↦ ?_, Matrix.ext fun i j ↦ ?_⟩
    · simpa [barPhi_apply, conjAt_zero, kleinMul_def] using h 0 1 i j (by decide)
    · simpa [barPhi_apply, conjAt_zero, kleinMul_def] using h 0 2 i j (by decide)
    · simpa [barPhi_apply, conjAt_zero, kleinMul_def] using h 0 3 i j (by decide)
  · rintro ⟨h1, h2, h3⟩ a b i j hab
    rw [barPhi_apply]
    have hk : kleinMul a b = 1 ∨ kleinMul a b = 2 ∨ kleinMul a b = 3 := by
      fin_cases a <;> fin_cases b <;> simp_all [kleinMul_def]
    rcases hk with h | h | h <;> simp [h, h1, h2, h3]

/-- `barPhi F` is `𝕋_2`-block-diagonal iff `F 2 = 0 ∧ F 3 = 0`. -/
theorem isBlockDiagT2_barPhi_iff {ι : Type*} (F : Fin 4 → Matrix ι ι Tessarine) :
    IsBlockDiagT2 (barPhi F) ↔ F 2 = 0 ∧ F 3 = 0 := by
  constructor
  · intro h
    refine ⟨Matrix.ext fun i j ↦ ?_, Matrix.ext fun i j ↦ ?_⟩
    · simpa [barPhi_apply, conjAt_zero, kleinMul_def] using h 0 2 i j (by decide)
    · simpa [barPhi_apply, conjAt_zero, kleinMul_def] using h 0 3 i j (by decide)
  · rintro ⟨h2, h3⟩ a b i j hab
    rw [barPhi_apply]
    have hk : kleinMul a b = 2 ∨ kleinMul a b = 3 := by
      fin_cases a <;> fin_cases b <;> simp_all [kleinMul_def]
    rcases hk with h | h <;> simp [h, h2, h3]

namespace IsBlockDiagBy

variable {β ι κ μ : Type*} {blk : Fin 4 → β}

theorem zero : IsBlockDiagBy blk (0 : Matrix (Fin 4 × ι) (Fin 4 × κ) Tessarine) :=
  fun _ _ _ _ _ ↦ rfl

theorem add {A B : Matrix (Fin 4 × ι) (Fin 4 × κ) Tessarine}
    (hA : IsBlockDiagBy blk A) (hB : IsBlockDiagBy blk B) :
    IsBlockDiagBy blk (A + B) := fun a b i j h ↦ by
  simp [hA a b i j h, hB a b i j h]

theorem sub {A B : Matrix (Fin 4 × ι) (Fin 4 × κ) Tessarine}
    (hA : IsBlockDiagBy blk A) (hB : IsBlockDiagBy blk B) :
    IsBlockDiagBy blk (A - B) := fun a b i j h ↦ by
  simp [hA a b i j h, hB a b i j h]

theorem conjTranspose {A : Matrix (Fin 4 × ι) (Fin 4 × κ) Tessarine}
    (hA : IsBlockDiagBy blk A) : IsBlockDiagBy blk Aᴴ := fun a b i j h ↦ by
  simp [Matrix.conjTranspose_apply, hA b a j i (Ne.symm h)]

theorem mul [Fintype μ] {A : Matrix (Fin 4 × ι) (Fin 4 × μ) Tessarine}
    {B : Matrix (Fin 4 × μ) (Fin 4 × κ) Tessarine}
    (hA : IsBlockDiagBy blk A) (hB : IsBlockDiagBy blk B) :
    IsBlockDiagBy blk (A * B) := fun a b i j hab ↦ by
  classical
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hca : blk a = blk c
  · rw [hB c b l j (hca ▸ hab), mul_zero]
  · rw [hA a c i l hca, zero_mul]

/-- Inverse of an invertible `Fin 4`-block-diagonal matrix over `Tessarine` is block-diagonal. -/
theorem inv [Fintype ι] [DecidableEq ι] {A : Matrix (Fin 4 × ι) (Fin 4 × ι) Tessarine}
    (hA : IsBlockDiagBy blk A) (hu : IsUnit A) :
    IsBlockDiagBy blk A⁻¹ := by
  classical
  have hAB : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).1 hu)
  have hBA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).1 hu)
  intro a c i j hac
  let P : Matrix (Fin 4 × ι) (Fin 4 × ι) Tessarine :=
    Matrix.diagonal fun p ↦ if blk p.1 = blk a then (1 : Tessarine) else 0
  have hcomm : P * A = A * P := by
    refine Matrix.ext fun ⟨b, l⟩ ⟨d, m⟩ ↦ ?_
    simp only [P, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hbd : blk b = blk d
    · simp [hbd]
    · simp [hA b d l m hbd]
  have hcommB : P * A⁻¹ = A⁻¹ * P := calc
    P * A⁻¹ = (A⁻¹ * A) * P * A⁻¹ := by rw [hBA, Matrix.one_mul]
    _ = A⁻¹ * (A * P) * A⁻¹ := by simp only [Matrix.mul_assoc]
    _ = A⁻¹ * (P * A) * A⁻¹ := by rw [hcomm]
    _ = A⁻¹ * P * (A * A⁻¹) := by simp only [Matrix.mul_assoc]
    _ = A⁻¹ * P := by rw [hAB, Matrix.mul_one]
  have hent := congrArg (fun M ↦ M (a, i) (c, j)) hcommB
  simpa [P, Matrix.diagonal_mul, Matrix.mul_diagonal, Ne.symm hac] using hent

/-- Key singular-covariance necessity lemma: if `Γ` is Hermitian and block-diagonal and `Φ * Γ`
is block-diagonal, then `Φ * Γ * Φᴴ` is block-diagonal without assuming `Γ` is invertible. -/
theorem conj_hermitian_of_mul [Fintype ι]
    {Φ Γ : Matrix (Fin 4 × ι) (Fin 4 × ι) Tessarine}
    (hΓ_bd : IsBlockDiagBy blk Γ) (hΓ_H : Γ.IsHermitian)
    (hΦΓ_bd : IsBlockDiagBy blk (Φ * Γ)) :
    IsBlockDiagBy blk (Φ * Γ * Φᴴ) := by
  classical
  have hΓΦH_bd : IsBlockDiagBy blk (Γ * Φᴴ) := by
    have heq : Γ * Φᴴ = (Φ * Γ)ᴴ := by
      rw [Matrix.conjTranspose_mul, hΓ_H]
    rw [heq]
    exact hΦΓ_bd.conjTranspose
  intro a d i l had
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hsplit : ∀ c : Fin 4,
      (∑ m : ι, (Φ * Γ) (a, i) (c, m) * Φᴴ (c, m) (d, l)) =
      if blk c = blk a then
        ∑ m : ι, (∑ b : Fin 4, ∑ j : ι, Φ (a, i) (b, j) * Γ (b, j) (c, m)) * Φᴴ (c, m) (d, l)
      else 0 := fun c ↦ by
    by_cases hca : blk c = blk a
    · simp only [hca, ↓reduceIte]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
    · simp only [hca, ↓reduceIte]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [hΦΓ_bd a c i m (Ne.symm hca), zero_mul]
  simp_rw [hsplit]
  rw [← Finset.sum_filter]
  -- Swap sums: for each (b, j), the filtered sum over c with blk c = blk a equals the full sum
  -- over c whenever blk b = blk a (since Γ(b, c) = 0 for blk c ≠ blk b), giving (Γ * Φᴴ)(b, d) = 0!
  have hzero_b : ∀ b : Fin 4, ∀ j : ι,
      ∑ c ∈ Finset.univ.filter (fun c : Fin 4 ↦ blk c = blk a),
        ∑ m : ι, Φ (a, i) (b, j) * Γ (b, j) (c, m) * Φᴴ (c, m) (d, l) = 0 := fun b j ↦ by
    by_cases hba : blk b = blk a
    · have hfull :
          (∑ c ∈ Finset.univ.filter (fun c : Fin 4 ↦ blk c = blk a),
            ∑ m : ι, Φ (a, i) (b, j) * Γ (b, j) (c, m) * Φᴴ (c, m) (d, l)) =
          ∑ c : Fin 4, ∑ m : ι, Φ (a, i) (b, j) * Γ (b, j) (c, m) * Φᴴ (c, m) (d, l) := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun c _ hc ↦ ?_
        have hca : blk c ≠ blk a := by simpa using hc
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        rw [hΓ_bd b c j m (hba.symm ▸ Ne.symm hca), mul_zero, zero_mul]
      rw [hfull]
      have hfac :
          (∑ c : Fin 4, ∑ m : ι, Φ (a, i) (b, j) * Γ (b, j) (c, m) * Φᴴ (c, m) (d, l)) =
          Φ (a, i) (b, j) * (Γ * Φᴴ) (b, j) (d, l) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ by rw [mul_assoc]
      rw [hfac, hΓΦH_bd b d j l (hba.symm ▸ had), mul_zero]
    · refine Finset.sum_eq_zero fun c hc ↦ Finset.sum_eq_zero fun m _ ↦ ?_
      have hca : blk c = blk a := (Finset.mem_filter.1 hc).2
      rw [hΓ_bd b c j m (hca.symm ▸ hba), mul_zero, zero_mul]
  calc
    (∑ c ∈ Finset.univ.filter (fun c : Fin 4 ↦ blk c = blk a),
        ∑ m : ι, (∑ b : Fin 4, ∑ j : ι, Φ (a, i) (b, j) * Γ (b, j) (c, m)) * Φᴴ (c, m) (d, l))
      = ∑ c ∈ Finset.univ.filter (fun c : Fin 4 ↦ blk c = blk a),
          ∑ m : ι, ∑ b : Fin 4, ∑ j : ι, Φ (a, i) (b, j) * Γ (b, j) (c, m) * Φᴴ (c, m) (d, l) := by
        refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
        simp_rw [Finset.sum_mul]
    _ = ∑ c ∈ Finset.univ.filter (fun c : Fin 4 ↦ blk c = blk a),
          ∑ b : Fin 4, ∑ j : ι, ∑ m : ι, Φ (a, i) (b, j) * Γ (b, j) (c, m) * Φᴴ (c, m) (d, l) := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
    _ = ∑ b : Fin 4, ∑ c ∈ Finset.univ.filter (fun c : Fin 4 ↦ blk c = blk a),
          ∑ j : ι, ∑ m : ι, Φ (a, i) (b, j) * Γ (b, j) (c, m) * Φᴴ (c, m) (d, l) :=
        Finset.sum_comm
    _ = ∑ b : Fin 4, ∑ j : ι,
          ∑ c ∈ Finset.univ.filter (fun c : Fin 4 ↦ blk c = blk a),
            ∑ m : ι, Φ (a, i) (b, j) * Γ (b, j) (c, m) * Φᴴ (c, m) (d, l) := by
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
    _ = 0 := Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun j _ ↦ hzero_b b j

end IsBlockDiagBy

section MultiSensorBlockDiagClosure

variable {β R ι κ μ : Type*} {blk : Fin 4 → β}

theorem IsSensorRowBlockDiagBy.zero :
    IsSensorRowBlockDiagBy blk (0 : Matrix (Fin 4 × ι) (R × Fin 4 × κ) Tessarine) :=
  fun _ _ _ _ _ _ ↦ rfl

theorem IsSensorRowBlockDiagBy.add {A B : Matrix (Fin 4 × ι) (R × Fin 4 × κ) Tessarine}
    (hA : IsSensorRowBlockDiagBy blk A) (hB : IsSensorRowBlockDiagBy blk B) :
    IsSensorRowBlockDiagBy blk (A + B) := fun a b r i j h ↦ by
  simp [hA a b r i j h, hB a b r i j h]

theorem IsSensorRowBlockDiagBy.mul_left [Fintype μ]
    {A : Matrix (Fin 4 × ι) (Fin 4 × μ) Tessarine}
    {B : Matrix (Fin 4 × μ) (R × Fin 4 × κ) Tessarine}
    (hA : IsBlockDiagBy blk A) (hB : IsSensorRowBlockDiagBy blk B) :
    IsSensorRowBlockDiagBy blk (A * B) := fun a b r i j hab ↦ by
  classical
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hca : blk a = blk c
  · rw [hB c b r l j (hca ▸ hab), mul_zero]
  · rw [hA a c i l hca, zero_mul]

theorem IsSensorRowBlockDiagBy.mul_right [Fintype R] [Fintype μ]
    {A : Matrix (Fin 4 × ι) (R × Fin 4 × μ) Tessarine}
    {B : Matrix (R × Fin 4 × μ) (R × Fin 4 × κ) Tessarine}
    (hA : IsSensorRowBlockDiagBy blk A) (hB : IsSensorBlockDiagBy blk B) :
    IsSensorRowBlockDiagBy blk (A * B) := fun a b r i j hab ↦ by
  classical
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun r' _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hca : blk a = blk c
  · rw [hB r' r c b l j (hca ▸ hab), mul_zero]
  · rw [hA a c r' i l hca, zero_mul]

theorem IsSensorRowBlockDiagBy.mul_matC_transpose [Fintype ι] [DecidableEq ι]
    {A : Matrix (Fin 4 × κ) (Fin 4 × ι) Tessarine} (hA : IsBlockDiagBy blk A) :
    IsSensorRowBlockDiagBy blk (A * (matC R ι)ᵀ) := fun a b r i j hab ↦ by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
  simp only [Matrix.transpose_apply, matC_apply]
  split_ifs with h
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    rw [hA a b i j hab, zero_mul]
  · rw [mul_zero]

theorem IsSensorBlockDiagBy.zero :
    IsSensorBlockDiagBy blk (0 : Matrix (R × Fin 4 × ι) (R × Fin 4 × κ) Tessarine) :=
  fun _ _ _ _ _ _ _ ↦ rfl

theorem IsSensorBlockDiagBy.add {A B : Matrix (R × Fin 4 × ι) (R × Fin 4 × κ) Tessarine}
    (hA : IsSensorBlockDiagBy blk A) (hB : IsSensorBlockDiagBy blk B) :
    IsSensorBlockDiagBy blk (A + B) := fun r₁ r₂ a b i j h ↦ by
  simp [hA r₁ r₂ a b i j h, hB r₁ r₂ a b i j h]

theorem IsSensorBlockDiagBy.sub {A B : Matrix (R × Fin 4 × ι) (R × Fin 4 × κ) Tessarine}
    (hA : IsSensorBlockDiagBy blk A) (hB : IsSensorBlockDiagBy blk B) :
    IsSensorBlockDiagBy blk (A - B) := fun r₁ r₂ a b i j h ↦ by
  simp [hA r₁ r₂ a b i j h, hB r₁ r₂ a b i j h]

theorem IsSensorBlockDiagBy.conjTranspose {A : Matrix (R × Fin 4 × ι) (R × Fin 4 × κ) Tessarine}
    (hA : IsSensorBlockDiagBy blk A) : IsSensorBlockDiagBy blk Aᴴ := fun r₁ r₂ a b i j h ↦ by
  simp [Matrix.conjTranspose_apply, hA r₂ r₁ b a j i (Ne.symm h)]

theorem IsSensorBlockDiagBy.mul [Fintype R] [Fintype μ]
    {A : Matrix (R × Fin 4 × ι) (R × Fin 4 × μ) Tessarine}
    {B : Matrix (R × Fin 4 × μ) (R × Fin 4 × κ) Tessarine}
    (hA : IsSensorBlockDiagBy blk A) (hB : IsSensorBlockDiagBy blk B) :
    IsSensorBlockDiagBy blk (A * B) := fun r₁ r₂ a b i j hab ↦ by
  classical
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun r' _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hca : blk a = blk c
  · rw [hB r' r₂ c b l j (hca ▸ hab), mul_zero]
  · rw [hA r₁ r' a c i l hca, zero_mul]

theorem IsSensorBlockDiagBy.matC_mul [Fintype ι] [DecidableEq ι]
    {A : Matrix (Fin 4 × ι) (R × Fin 4 × κ) Tessarine} (hA : IsSensorRowBlockDiagBy blk A) :
    IsSensorBlockDiagBy blk (matC R ι * A) := fun r₁ r₂ a b i j hab ↦ by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
  simp only [matC_apply]
  split_ifs with h
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    rw [hA a b r₂ i j hab, mul_zero]
  · rw [zero_mul]

theorem IsSensorBlockDiagBy.one [DecidableEq R] [DecidableEq ι] :
    IsSensorBlockDiagBy blk (1 : Matrix (R × Fin 4 × ι) (R × Fin 4 × ι) Tessarine) :=
  fun r₁ r₂ a b i j hab ↦ by
    have hne : (r₁, a, i) ≠ (r₂, b, j) := fun h ↦ by
      have ha : a = b := congrArg (fun p ↦ p.2.1) h
      exact hab (congrArg blk ha)
    exact Matrix.one_apply_ne hne

end MultiSensorBlockDiagClosure

section UnitaryHadamardPreservation

variable {R ι : Type*} [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι]

/-- Outer-product Hadamard identity under `Υ`:
`Υ * ((a bᵀ) ⊙ (Υᴴ M Υ)) * Υᴴ = (Υ diag(a) Υᴴ) * M * (Υ diag(b) Υᴴ)`. -/
theorem upsilon_hadamard_outer (a b : R × Fin 4 × ι → Tessarine)
    (M : Matrix (R × Fin 4 × ι) (R × Fin 4 × ι) Tessarine) :
    matUpsilon R ι * ((Matrix.of fun p q ↦ a p * b q) ⊙ ((matUpsilon R ι)ᴴ * M * matUpsilon R ι)) *
      (matUpsilon R ι)ᴴ =
      (matUpsilon R ι * Matrix.diagonal a * (matUpsilon R ι)ᴴ) * M *
        (matUpsilon R ι * Matrix.diagonal b * (matUpsilon R ι)ᴴ) := by
  have hinner :
      (Matrix.of fun p q ↦ a p * b q) ⊙ ((matUpsilon R ι)ᴴ * M * matUpsilon R ι) =
        Matrix.diagonal a * ((matUpsilon R ι)ᴴ * M * matUpsilon R ι) * Matrix.diagonal b := by
    refine Matrix.ext fun p q ↦ ?_
    simp [Matrix.hadamard_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_assoc, mul_left_comm,
      mul_comm]
  rw [hinner]
  simp only [Matrix.mul_assoc]

/-- Diagonal Hadamard identity: `diag(v) ⊙ N = diag(fun p ↦ v p * N p p)`. -/
theorem diagonal_hadamard {α : Type*} [DecidableEq α] (v : α → Tessarine)
    (N : Matrix α α Tessarine) :
    Matrix.diagonal v ⊙ N = Matrix.diagonal (fun p ↦ v p * N p p) := by
  refine Matrix.ext fun p q ↦ ?_
  by_cases h : p = q
  · subst h; simp [Matrix.hadamard_apply]
  · simp [Matrix.hadamard_apply, Matrix.diagonal_apply_ne, h]

private lemma matA_eq_mkTessarine (a ν : Fin 4) :
    matA a ν =
      match a.val, ν.val with
      | _, 0 => mkTessarine 1 0 0 0
      | 0, 1 => mkTessarine 0 1 0 0
      | 0, 2 => mkTessarine 0 0 1 0
      | 0, 3 => mkTessarine 0 0 0 1
      | 1, 1 => mkTessarine 0 (-1) 0 0
      | 1, 2 => mkTessarine 0 0 1 0
      | 1, 3 => mkTessarine 0 0 0 (-1)
      | 2, 1 => mkTessarine 0 1 0 0
      | 2, 2 => mkTessarine 0 0 (-1) 0
      | 2, 3 => mkTessarine 0 0 0 (-1)
      | 3, 1 => mkTessarine 0 (-1) 0 0
      | 3, 2 => mkTessarine 0 0 (-1) 0
      | 3, 3 => mkTessarine 0 0 0 1
      | _, _ => 0 := by
  rw [matA_apply, tessarineUnit_eq_mkTessarine]
  fin_cases a <;> fin_cases ν <;> simp only [conjAt_mkTessarine] <;> simp

private lemma star_matA_mul_matA_self (a ν : Fin 4) :
    star (matA a ν) * matA a ν = 1 := by
  rw [matA_eq_mkTessarine]
  fin_cases a <;> fin_cases ν <;>
    (simp only [star_mkTessarine]
     simp [mkTessarine_def])

private lemma star_matA_mul_matA_T2_eq (a b μ₁ μ₂ : Fin 4)
    (hba : b.val / 2 = a.val / 2)
    (hμ : (μ₁ = 2 ∧ μ₂ = 0) ∨ (μ₁ = 3 ∧ μ₂ = 1)) :
    star (matA b μ₁) * matA a μ₁ = star (matA b μ₂) * matA a μ₂ := by
  have h0 : (0 : Fin 4).val = 0 := rfl
  have h1 : (1 : Fin 4).val = 1 := rfl
  have h2 : (2 : Fin 4).val = 2 := rfl
  have h3 : (3 : Fin 4).val = 3 := rfl
  rcases hμ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (fin_cases a <;> fin_cases b <;>
      first
      | contradiction
      | (simp only [matA_eq_mkTessarine, h0, h1, h2, h3]
         simp only [star_mkTessarine]
         simp [mkTessarine_def]))

private lemma matA_pair_sum_T2_zero (a b : Fin 4) (hab : a.val / 2 ≠ b.val / 2) :
    matA a 0 * star (matA b 0) + matA a 2 * star (matA b 2) = 0 ∧
    matA a 1 * star (matA b 1) + matA a 3 * star (matA b 3) = 0 := by
  have h0 : (0 : Fin 4).val = 0 := rfl
  have h1 : (1 : Fin 4).val = 1 := rfl
  have h2 : (2 : Fin 4).val = 2 := rfl
  have h3 : (3 : Fin 4).val = 3 := rfl
  fin_cases a <;> fin_cases b <;>
    first
    | exact False.elim (hab rfl)
    | (constructor <;>
        (simp only [matA_eq_mkTessarine, h0, h1, h2, h3]
         simp only [star_mkTessarine]
         simp [mkTessarine_def]))

/-- For a `𝕋_1`-block-diagonal matrix `M`, the diagonal of `𝒯ᴴ M 𝒯` is independent of
`ν : Fin 4`. -/
theorem matT_conjTranspose_mul_matT_diag_T1
    {M : Matrix (Fin 4 × ι) (Fin 4 × ι) Tessarine} (hM : IsBlockDiagT1 M)
    (ν : Fin 4) (i : ι) :
    ((matT ι)ᴴ * M * matT ι) (ν, i) (ν, i) = ((matT ι)ᴴ * M * matT ι) (0, i) (0, i) := by
  have hcalc : ∀ μ : Fin 4,
      ((matT ι)ᴴ * M * matT ι) (μ, i) (μ, i) =
        ∑ a : Fin 4, ((2 : ℝ)⁻¹ • (2 : ℝ)⁻¹ • M (a, i) (a, i)) := fun μ ↦ by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single i]
        · simp only [Matrix.conjTranspose_apply, matT_apply, ↓reduceIte, star_smul, star_trivial,
            smul_mul_assoc, mul_smul_comm]
          have hord : star (matA a μ) * M (a, i) (a, i) * matA a μ =
              M (a, i) (a, i) * (star (matA a μ) * matA a μ) := by
            rw [mul_comm (star (matA a μ)), mul_assoc]
          rw [hord, star_matA_mul_matA_self, mul_one]
        · intro l _ hli; simp [Matrix.conjTranspose_apply, matT_apply, hli]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      · intro b _ hba
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        rw [hM b a l i hba, mul_zero]
      · intro ha; exact False.elim (ha (Finset.mem_univ a))
    · intro l _ hli; simp [matT_apply, hli]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  rw [hcalc ν, hcalc 0]

/-- For a `𝕋_2`-block-diagonal matrix `M`, the diagonal of `𝒯ᴴ M 𝒯` satisfies
`d(2, i) = d(0, i)` and `d(3, i) = d(1, i)`. -/
theorem matT_conjTranspose_mul_matT_diag_T2
    {M : Matrix (Fin 4 × ι) (Fin 4 × ι) Tessarine} (hM : IsBlockDiagT2 M) (i : ι) :
    ((matT ι)ᴴ * M * matT ι) (2, i) (2, i) = ((matT ι)ᴴ * M * matT ι) (0, i) (0, i) ∧
    ((matT ι)ᴴ * M * matT ι) (3, i) (3, i) = ((matT ι)ᴴ * M * matT ι) (1, i) (1, i) := by
  have hent : ∀ μ : Fin 4,
      ((matT ι)ᴴ * M * matT ι) (μ, i) (μ, i) =
        ∑ a : Fin 4, ∑ b : Fin 4,
          (2 : ℝ)⁻¹ • (2 : ℝ)⁻¹ • (M (b, i) (a, i) * (star (matA b μ) * matA a μ)) := fun μ ↦ by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp only [Matrix.conjTranspose_apply, matT_apply, ↓reduceIte, star_smul, star_trivial,
          smul_mul_assoc, mul_smul_comm]
        congr 2; rw [mul_comm (star (matA b μ)), mul_assoc]
      · intro l _ hli; simp [Matrix.conjTranspose_apply, matT_apply, hli]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    · intro l _ hli; simp [matT_apply, hli]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have hpair : ∀ (μ₁ μ₂ : Fin 4),
      ((μ₁ = 2 ∧ μ₂ = 0) ∨ (μ₁ = 3 ∧ μ₂ = 1)) →
      ((matT ι)ᴴ * M * matT ι) (μ₁, i) (μ₁, i) =
        ((matT ι)ᴴ * M * matT ι) (μ₂, i) (μ₂, i) := fun μ₁ μ₂ hμ ↦ by
    rw [hent μ₁, hent μ₂]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hba : b.val / 2 = a.val / 2
    · rw [star_matA_mul_matA_T2_eq a b μ₁ μ₂ hba hμ]
    · simp [hM b a i i hba]
  exact ⟨hpair 2 0 (Or.inl ⟨rfl, rfl⟩), hpair 3 1 (Or.inr ⟨rfl, rfl⟩)⟩

/-- `𝒯 * diag(w) * 𝒯ᴴ` is `𝕋_1`-block-diagonal for any tessarine weights `w` constant on `Fin 4`. -/
theorem matT_diagonal_mul_conjTranspose_T1 (w : Fin 4 × ι → Tessarine)
    (hw : ∀ ν i, w (ν, i) = w (0, i)) :
    IsBlockDiagT1 (matT ι * Matrix.diagonal w * (matT ι)ᴴ) := by
  intro a b i j hab
  have hab' : a ≠ b := hab
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hij : i = j
  · subst hij
    have hsum : (∑ ν : Fin 4, ∑ l : ι,
        (matT ι * Matrix.diagonal w) (a, i) (ν, l) * (matT ι)ᴴ (ν, l) (b, i)) =
        (2 : ℝ)⁻¹ • (2 : ℝ)⁻¹ • (w (0, i) * (∑ ν : Fin 4, matA a ν * star (matA b ν))) := by
      rw [Finset.mul_sum, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, matT_apply, ↓reduceIte,
          star_smul, star_trivial, hw ν i, smul_mul_assoc, mul_smul_comm]
        congr 2; ring
      · intro l _ hli; simp [Matrix.mul_diagonal, matT_apply, Ne.symm hli]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    rw [hsum]
    have hA : ∑ ν : Fin 4, matA a ν * star (matA b ν) = 0 := by
      have h := congrArg (fun M ↦ M a b) matA_mul_conjTranspose
      rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_ne hab', smul_zero] at h
      simpa only [Matrix.conjTranspose_apply] using h
    rw [hA, mul_zero, smul_zero, smul_zero]
  · refine Finset.sum_eq_zero fun ν _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hli : i = l
    · subst hli; simp [Matrix.conjTranspose_apply, matT_apply, Ne.symm hij]
    · simp [Matrix.mul_diagonal, matT_apply, hli]

/-- `𝒯 * diag(w) * 𝒯ᴴ` is `𝕋_2`-block-diagonal for any tessarine weights `w` with
`w (2, i) = w (0, i)` and `w (3, i) = w (1, i)`. -/
theorem matT_diagonal_mul_conjTranspose_T2 (w : Fin 4 × ι → Tessarine)
    (hw02 : ∀ i, w (2, i) = w (0, i)) (hw13 : ∀ i, w (3, i) = w (1, i)) :
    IsBlockDiagT2 (matT ι * Matrix.diagonal w * (matT ι)ᴴ) := by
  intro a b i j hab
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hij : i = j
  · subst hij
    have hsum : (∑ ν : Fin 4, ∑ l : ι,
        (matT ι * Matrix.diagonal w) (a, i) (ν, l) * (matT ι)ᴴ (ν, l) (b, i)) =
        (2 : ℝ)⁻¹ • (2 : ℝ)⁻¹ •
          (w (0, i) * (matA a 0 * star (matA b 0) + matA a 2 * star (matA b 2)) +
           w (1, i) * (matA a 1 * star (matA b 1) + matA a 3 * star (matA b 3))) := by
      have h1 : ∀ ν : Fin 4,
          (∑ l : ι, (matT ι * Matrix.diagonal w) (a, i) (ν, l) * (matT ι)ᴴ (ν, l) (b, i)) =
          (2 : ℝ)⁻¹ • (2 : ℝ)⁻¹ • (w (ν, i) * (matA a ν * star (matA b ν))) := fun ν ↦ by
        rw [Finset.sum_eq_single i]
        · simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, matT_apply, ↓reduceIte,
            star_smul, star_trivial, smul_mul_assoc, mul_smul_comm]
          congr 2; ring
        · intro l _ hli; simp [Matrix.mul_diagonal, matT_apply, Ne.symm hli]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      simp_rw [h1, Fin.sum_univ_four, hw02 i, hw13 i, ← smul_add]
      congr 2; ring
    rw [hsum]
    obtain ⟨h02, h13⟩ := matA_pair_sum_T2_zero a b hab
    rw [h02, h13, mul_zero, mul_zero, add_zero, smul_zero, smul_zero]
  · refine Finset.sum_eq_zero fun ν _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hli : i = l
    · subst hli; simp [Matrix.conjTranspose_apply, matT_apply, Ne.symm hij]
    · simp [Matrix.mul_diagonal, matT_apply, hli]

private lemma upsilon_diagonal_mul_conjTranspose_entry (w : R × Fin 4 × ι → Tessarine)
    (r₁ r₂ : R) (a b : Fin 4) (i j : ι) :
    (matUpsilon R ι * Matrix.diagonal w * (matUpsilon R ι)ᴴ) (r₁, a, i) (r₂, b, j) =
      if r₁ = r₂ then
        (matT ι * Matrix.diagonal (fun q ↦ w (r₁, q)) * (matT ι)ᴴ) (a, i) (b, j)
      else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r₁]
  · by_cases hr : r₁ = r₂
    · subst hr
      simp only [↓reduceIte, Matrix.mul_diagonal, Matrix.conjTranspose_apply, matUpsilon_apply,
        one_mul]
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    · simp only [hr, Ne.symm hr, ↓reduceIte, Matrix.mul_diagonal, Matrix.conjTranspose_apply,
        matUpsilon_apply, one_mul, zero_mul, star_zero, mul_zero, Finset.sum_const_zero]
  · intro r' _ hr'
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    simp [Matrix.mul_diagonal, matUpsilon_apply, Ne.symm hr']
  · intro hr; exact False.elim (hr (Finset.mem_univ r₁))

private lemma upsilon_conjTranspose_mul_upsilon_diag_entry
    (M : Matrix (R × Fin 4 × ι) (R × Fin 4 × ι) Tessarine) (r : R) (ν : Fin 4) (i : ι) :
    ((matUpsilon R ι)ᴴ * M * matUpsilon R ι) (r, ν, i) (r, ν, i) =
      ((matT ι)ᴴ * (Matrix.of fun p q ↦ M (r, p) (r, q)) * matT ι) (ν, i) (ν, i) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
  · rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
    · simp only [Matrix.conjTranspose_apply, matUpsilon_apply, ↓reduceIte, one_mul,
        Matrix.mul_apply, Matrix.of_apply]
    · intro r' _ hr'
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      simp [Matrix.conjTranspose_apply, matUpsilon_apply, hr']
    · intro hr; exact False.elim (hr (Finset.mem_univ r))
  · intro r' _ hr'
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    simp [matUpsilon_apply, hr']
  · intro hr; exact False.elim (hr (Finset.mem_univ r))

/-- `Υ * diag(w) * Υᴴ` is `𝕋_1`-sensor-block-diagonal when `w` is constant on `Fin 4`. -/
theorem upsilon_diagonal_isSensorBlockDiagT1 (w : R × Fin 4 × ι → Tessarine)
    (hw : ∀ r ν i, w (r, ν, i) = w (r, 0, i)) :
    IsSensorBlockDiagT1 (matUpsilon R ι * Matrix.diagonal w * (matUpsilon R ι)ᴴ) := by
  intro r₁ r₂ a b i j hab
  rw [upsilon_diagonal_mul_conjTranspose_entry]
  split_ifs with hr
  · exact matT_diagonal_mul_conjTranspose_T1 (fun q ↦ w (r₁, q)) (hw r₁) a b i j hab
  · rfl

/-- `Υ * diag(w) * Υᴴ` is `𝕋_2`-sensor-block-diagonal when `w(r, 2, i) = w(r, 0, i)` and
`w(r, 3, i) = w(r, 1, i)`. -/
theorem upsilon_diagonal_isSensorBlockDiagT2 (w : R × Fin 4 × ι → Tessarine)
    (hw02 : ∀ r i, w (r, 2, i) = w (r, 0, i)) (hw13 : ∀ r i, w (r, 3, i) = w (r, 1, i)) :
    IsSensorBlockDiagT2 (matUpsilon R ι * Matrix.diagonal w * (matUpsilon R ι)ᴴ) := by
  intro r₁ r₂ a b i j hab
  rw [upsilon_diagonal_mul_conjTranspose_entry]
  split_ifs with hr
  · exact matT_diagonal_mul_conjTranspose_T2 (fun q ↦ w (r₁, q)) (hw02 r₁) (hw13 r₁) a b i j hab
  · rfl

/-- `Υ * (diag(v) ⊙ (Υᴴ M Υ)) * Υᴴ` preserves `𝕋_1`-block-diagonality when `v` is constant on
`Fin 4`. -/
theorem upsilon_hadamard_diag_isSensorBlockDiagT1 (v : R × Fin 4 × ι → Tessarine)
    (hv : ∀ r ν i, v (r, ν, i) = v (r, 0, i))
    {M : Matrix (R × Fin 4 × ι) (R × Fin 4 × ι) Tessarine} (hM : IsSensorBlockDiagT1 M) :
    IsSensorBlockDiagT1
      (matUpsilon R ι * (Matrix.diagonal v ⊙ ((matUpsilon R ι)ᴴ * M * matUpsilon R ι)) *
        (matUpsilon R ι)ᴴ) := by
  rw [diagonal_hadamard]
  refine upsilon_diagonal_isSensorBlockDiagT1 _ fun r ν i ↦ ?_
  rw [hv r ν i, upsilon_conjTranspose_mul_upsilon_diag_entry,
    upsilon_conjTranspose_mul_upsilon_diag_entry]
  congr 1
  exact matT_conjTranspose_mul_matT_diag_T1
    (M := Matrix.of fun p q ↦ M (r, p) (r, q))
    (fun a b l m hab ↦ hM r r a b l m hab) ν i

/-- `Υ * (diag(v) ⊙ (Υᴴ M Υ)) * Υᴴ` preserves `𝕋_2`-block-diagonality when
`v(r, 2, i) = v(r, 0, i)` and `v(r, 3, i) = v(r, 1, i)`. -/
theorem upsilon_hadamard_diag_isSensorBlockDiagT2 (v : R × Fin 4 × ι → Tessarine)
    (hv02 : ∀ r i, v (r, 2, i) = v (r, 0, i)) (hv13 : ∀ r i, v (r, 3, i) = v (r, 1, i))
    {M : Matrix (R × Fin 4 × ι) (R × Fin 4 × ι) Tessarine} (hM : IsSensorBlockDiagT2 M) :
    IsSensorBlockDiagT2
      (matUpsilon R ι * (Matrix.diagonal v ⊙ ((matUpsilon R ι)ᴴ * M * matUpsilon R ι)) *
        (matUpsilon R ι)ᴴ) := by
  rw [diagonal_hadamard]
  refine upsilon_diagonal_isSensorBlockDiagT2 _ (fun r i ↦ ?_) (fun r i ↦ ?_)
  · rw [hv02 r i, upsilon_conjTranspose_mul_upsilon_diag_entry,
      upsilon_conjTranspose_mul_upsilon_diag_entry]
    congr 1
    exact (matT_conjTranspose_mul_matT_diag_T2
      (M := Matrix.of fun p q ↦ M (r, p) (r, q))
      (fun a b l m hab ↦ hM r r a b l m hab) i).1
  · rw [hv13 r i, upsilon_conjTranspose_mul_upsilon_diag_entry,
      upsilon_conjTranspose_mul_upsilon_diag_entry]
    congr 1
    exact (matT_conjTranspose_mul_matT_diag_T2
      (M := Matrix.of fun p q ↦ M (r, p) (r, q))
      (fun a b l m hab ↦ hM r r a b l m hab) i).2

end UnitaryHadamardPreservation

end BlockDiagonalAlgebra

namespace TessarinePacketDropoutModel

section GeneralBlockDiagPropagation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {R ι : Type*} [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι]

/-- Forward propagation of `IsBlockDiagBy blk` for `Γ_{x̄(t), x̄(s)}` across all `(t, s : ℕ)`. -/
theorem state_blockDiag_of {β : Type*} (blk : Fin 4 → β)
    (M : TessarinePacketDropoutModel P R ι)
    (hx0 : IsBlockDiagBy blk (M.gammaBarX 0))
    (hu : ∀ t, IsBlockDiagBy blk (M.matBarQ t))
    (hPhi : ∀ t, IsBlockDiagBy blk (barPhi (M.F t))) :
    ∀ t s, IsBlockDiagBy blk
      (pseudoCorr P (fun ω ↦ augVec (M.state t ω)) (fun ω ↦ augVec (M.state s ω))) := by
  have hdiag : ∀ t, IsBlockDiagBy blk (M.gammaBarX t) := by
    intro t
    induction t with
    | zero => exact hx0
    | succ t ih =>
      rw [M.gammaBarX_succ t]
      exact ((hPhi t).mul ih |>.mul (hPhi t).conjTranspose).add (hu t)
  have hge : ∀ s d, IsBlockDiagBy blk
      (pseudoCorr P (fun ω ↦ augVec (M.state (s + d) ω)) (fun ω ↦ augVec (M.state s ω))) := by
    intro s d
    induction d with
    | zero => exact hdiag s
    | succ d ih =>
      have hrew : (fun ω ↦ augVec (M.state (s + d + 1) ω)) =
          fun ω ↦ barPhi (M.F (s + d)) *ᵥ augVec (M.state (s + d) ω) + augVec (M.u (s + d) ω) :=
        funext (M.augVec_state_succ (s + d))
      have hux : pseudoCorr P (fun ω ↦ augVec (M.u (s + d) ω))
          (fun ω ↦ augVec (M.state s ω)) = 0 := by
        rw [← pseudoCorr_conjTranspose (M.state_L2 s).augVec (M.u_L2 (s + d)).augVec,
          M.pseudoCorr_state_u_of_le (Nat.le_add_right s d), Matrix.conjTranspose_zero]
      rw [show s + (d + 1) = s + d + 1 by omega, hrew,
        pseudoCorr_add_left ((M.state_L2 (s + d)).augVec.mulVec _) (M.u_L2 (s + d)).augVec
          (M.state_L2 s).augVec,
        pseudoCorr_mulVec_left _ (M.state_L2 (s + d)).augVec (M.state_L2 s).augVec,
        hux, add_zero]
      exact (hPhi (s + d)).mul ih
  intro t s
  rcases le_total s t with hst | hts
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst
    exact hge s d
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hts
    rw [← pseudoCorr_conjTranspose (M.state_L2 (t + d)).augVec (M.state_L2 t).augVec]
    exact (hge t d).conjTranspose

/-- Sharp unconditional necessity of block-diagonality of `x(0)`, `Q̄(t)`, and
`Φ̄(t) Γ_{x̄}(t, t)` from process-level block-diagonality of `x`. -/
theorem state_blockDiag_necessity {β : Type*} (blk : Fin 4 → β)
    (M : TessarinePacketDropoutModel P R ι)
    (hx : ∀ t s, IsBlockDiagBy blk
      (pseudoCorr P (fun ω ↦ augVec (M.state t ω)) (fun ω ↦ augVec (M.state s ω)))) :
    IsBlockDiagBy blk (M.gammaBarX 0) ∧
    (∀ t, IsBlockDiagBy blk (M.matBarQ t)) ∧
    (∀ t, IsBlockDiagBy blk (barPhi (M.F t) * M.gammaBarX t)) := by
  have hPhiG : ∀ t, IsBlockDiagBy blk (barPhi (M.F t) * M.gammaBarX t) := fun t ↦ by
    have hrew : (fun ω ↦ augVec (M.state (t + 1) ω)) =
        fun ω ↦ barPhi (M.F t) *ᵥ augVec (M.state t ω) + augVec (M.u t ω) :=
      funext (M.augVec_state_succ t)
    have hux : pseudoCorr P (fun ω ↦ augVec (M.u t ω)) (fun ω ↦ augVec (M.state t ω)) = 0 := by
      rw [← pseudoCorr_conjTranspose (M.state_L2 t).augVec (M.u_L2 t).augVec,
        M.pseudoCorr_state_u_of_le le_rfl, Matrix.conjTranspose_zero]
    have hstep : pseudoCorr P (fun ω ↦ augVec (M.state (t + 1) ω))
        (fun ω ↦ augVec (M.state t ω)) = barPhi (M.F t) * M.gammaBarX t := by
      rw [hrew, pseudoCorr_add_left ((M.state_L2 t).augVec.mulVec _) (M.u_L2 t).augVec
          (M.state_L2 t).augVec,
        pseudoCorr_mulVec_left _ (M.state_L2 t).augVec (M.state_L2 t).augVec, hux, add_zero]
      rfl
    rw [← hstep]
    exact hx (t + 1) t
  have hQ : ∀ t, IsBlockDiagBy blk (M.matBarQ t) := fun t ↦ by
    have hrec := M.gammaBarX_succ t
    have hQeq : M.matBarQ t =
        M.gammaBarX (t + 1) - barPhi (M.F t) * M.gammaBarX t * (barPhi (M.F t))ᴴ := by
      rw [hrec]; abel
    rw [hQeq]
    exact (hx (t + 1) (t + 1)).sub
      (IsBlockDiagBy.conj_hermitian_of_mul (hx t t)
        (pseudoCorr_self_isHermitian (M.state_L2 t).augVec) (hPhiG t))
  exact ⟨hx 0 0, hQ, hPhiG⟩

/-- Unified propagation of joint and cross-sensor block-diagonality for `x̄` and `y⃗` across all
`(t, s : ℕ)`, parameterized by `blk : Fin 4 → β` and a diagonal-Hadamard preservation witness. -/
theorem joint_blockDiag_of {β : Type*} (blk : Fin 4 → β)
    (M : TessarinePacketDropoutModel P R ι)
    (hx : ∀ t s, IsBlockDiagBy blk
      (pseudoCorr P (fun ω ↦ augVec (M.state t ω)) (fun ω ↦ augVec (M.state s ω))))
    (hPhi : ∀ t, IsBlockDiagBy blk (barPhi (M.F t)))
    (hv : ∀ t, IsSensorBlockDiagBy blk (M.matVecR t))
    (huv : ∀ t, IsSensorRowBlockDiagBy blk (M.matVecS t))
    (hPi : ∀ t, IsSensorBlockDiagBy blk (M.matBarPiFull t))
    (hDiagHad : ∀ (t : ℕ) (sg : ℝ) (N : Matrix (R × Fin 4 × ι) (R × Fin 4 × ι) Tessarine),
      IsSensorBlockDiagBy blk N →
      IsSensorBlockDiagBy blk
        (matUpsilon R ι *
          (Matrix.diagonal (fun p : R × Fin 4 × ι ↦ algebraMap ℝ Tessarine
            (sg * (M.prob p.1 t p.2.1 p.2.2 : ℝ) * (1 - (M.prob p.1 t p.2.1 p.2.2 : ℝ)))) ⊙
            ((matUpsilon R ι)ᴴ * N * matUpsilon R ι)) * (matUpsilon R ι)ᴴ)) :
    (∀ t s, IsSensorRowBlockDiagBy blk (pseudoCorr P (fun ω ↦ augVec (M.state t ω)) (M.vecY s))) ∧
    (∀ t s, IsSensorBlockDiagBy blk (pseudoCorr P (M.vecY t) (M.vecY s))) := by
  have hPi1 : ∀ t, IsSensorBlockDiagBy blk (M.matBarPiOneSubFull t) := fun t ↦ by
    rw [M.matBarPiOneSubFull_eq_one_sub t]
    exact IsSensorBlockDiagBy.one.sub (hPi t)
  -- Step 1: Γ_{x̄(t), v⃗(s)} is row-sensor block-diagonal for all t, s
  have hxv : ∀ t s, IsSensorRowBlockDiagBy blk
      (pseudoCorr P (fun ω ↦ augVec (M.state t ω)) (M.vecV s)) := by
    intro t
    induction t with
    | zero =>
      intro s
      rw [M.pseudoCorr_state_vecV_of_le (Nat.zero_le s)]
      exact IsSensorRowBlockDiagBy.zero
    | succ t ih =>
      intro s
      have hrew : (fun ω ↦ augVec (M.state (t + 1) ω)) =
          fun ω ↦ barPhi (M.F t) *ᵥ augVec (M.state t ω) + augVec (M.u t ω) :=
        funext (M.augVec_state_succ t)
      rw [hrew, pseudoCorr_add_left ((M.state_L2 t).augVec.mulVec _) (M.u_L2 t).augVec
          (M.vecV_L2 s),
        pseudoCorr_mulVec_left _ (M.state_L2 t).augVec (M.vecV_L2 s)]
      by_cases hts : t = s
      · subst hts; exact ((ih t).mul_left (hPhi t)).add (huv t)
      · rw [M.pseudoCorr_u_vecV_of_ne hts, add_zero]
        exact (ih s).mul_left (hPhi t)
  -- Step 2: Γ_{x̄(t), z⃗(s)} and Γ_{z⃗(t), z⃗(s)} are block-diagonal for all t, s
  have hxz : ∀ t s, IsSensorRowBlockDiagBy blk
      (pseudoCorr P (fun ω ↦ augVec (M.state t ω)) (M.vecZ s)) := fun t s ↦ by
    have hz : M.vecZ s = fun ω ↦ matC R ι *ᵥ augVec (M.state s ω) + M.vecV s ω :=
      funext (M.vecZ_eq s)
    rw [hz, pseudoCorr_add_right (M.state_L2 t).augVec ((M.state_L2 s).augVec.mulVec _)
        (M.vecV_L2 s),
      pseudoCorr_mulVec_right _ (M.state_L2 t).augVec (M.state_L2 s).augVec, matC_conjTranspose]
    exact (IsSensorRowBlockDiagBy.mul_matC_transpose (hx t s)).add (hxv t s)
  have hzz : ∀ t s, IsSensorBlockDiagBy blk (pseudoCorr P (M.vecZ t) (M.vecZ s)) := fun t s ↦ by
    have hzt : M.vecZ t = fun ω ↦ matC R ι *ᵥ augVec (M.state t ω) + M.vecV t ω :=
      funext (M.vecZ_eq t)
    have hzs : M.vecZ s = fun ω ↦ matC R ι *ᵥ augVec (M.state s ω) + M.vecV s ω :=
      funext (M.vecZ_eq s)
    have hvx : IsSensorBlockDiagBy blk
        (pseudoCorr P (M.vecV t) (fun ω ↦ matC R ι *ᵥ augVec (M.state s ω))) := by
      rw [← pseudoCorr_conjTranspose ((M.state_L2 s).augVec.mulVec _) (M.vecV_L2 t),
        pseudoCorr_mulVec_left _ (M.state_L2 s).augVec (M.vecV_L2 t)]
      exact (IsSensorBlockDiagBy.matC_mul (hxv s t)).conjTranspose
    have hvv : IsSensorBlockDiagBy blk (pseudoCorr P (M.vecV t) (M.vecV s)) := by
      by_cases hts : t = s
      · subst hts; exact hv t
      · rw [M.pseudoCorr_vecV_vecV_of_ne hts]; exact IsSensorBlockDiagBy.zero
    rw [hzt, pseudoCorr_add_left ((M.state_L2 t).augVec.mulVec _) (M.vecV_L2 t) (M.vecZ_L2 s),
      pseudoCorr_mulVec_left _ (M.state_L2 t).augVec (M.vecZ_L2 s)]
    refine (IsSensorBlockDiagBy.matC_mul (hxz t s)).add ?_
    rw [hzs, pseudoCorr_add_right (M.vecV_L2 t) ((M.state_L2 s).augVec.mulVec _) (M.vecV_L2 s)]
    exact hvx.add hvv
  -- Step 3: Γ_{x̄(t), y⃗(s)} and Γ_{z⃗(t), y⃗(s)} are block-diagonal for all t, s
  have hxy : ∀ s t, IsSensorRowBlockDiagBy blk
      (pseudoCorr P (fun ω ↦ augVec (M.state t ω)) (M.vecY s)) := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      match s with
      | 0 => intro t; exact hxz t 0
      | 1 => intro t; exact hxz t 1
      | s + 2 =>
        have ih1 := ih (s + 1) (Nat.lt_succ_self (s + 1))
        intro t
        have hy : M.vecY (s + 2) = fun ω ↦
            M.matDVecGamma (s + 2) ω *ᵥ M.vecZ (s + 2) ω +
            M.matDVecOneSubGamma (s + 2) ω *ᵥ M.vecY (s + 1) ω :=
          funext (M.vecY_succ_succ s)
        rw [hy, pseudoCorr_add_right (M.state_L2 t).augVec
            (M.matDVecGamma_mulVec_L2 (s + 2) (M.vecZ_L2 (s + 2)))
            (M.matDVecOneSubGamma_mulVec_L2 (s + 2) (M.vecY_L2 (s + 1))),
          M.pseudoCorr_matDVecGamma_right (s + 2) (M.state_L2 t).augVec (M.vecZ_L2 (s + 2))
            (M.isPastMeasurable_augState (s + 2) t) (M.isPastMeasurable_vecZ (s + 2) (s + 2)),
          M.pseudoCorr_matDVecOneSubGamma_right (s + 2) (M.state_L2 t).augVec (M.vecY_L2 (s + 1))
            (M.isPastMeasurable_augState (s + 2) t)
            (M.isPastMeasurable_vecY (Nat.lt_succ_self (s + 1)))]
        exact ((hxz t (s + 2)).mul_right (hPi (s + 2))).add ((ih1 t).mul_right (hPi1 (s + 2)))
  have hzy : ∀ s t, IsSensorBlockDiagBy blk (pseudoCorr P (M.vecZ t) (M.vecY s)) := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      match s with
      | 0 => intro t; exact hzz t 0
      | 1 => intro t; exact hzz t 1
      | s + 2 =>
        have ih1 := ih (s + 1) (Nat.lt_succ_self (s + 1))
        intro t
        have hy : M.vecY (s + 2) = fun ω ↦
            M.matDVecGamma (s + 2) ω *ᵥ M.vecZ (s + 2) ω +
            M.matDVecOneSubGamma (s + 2) ω *ᵥ M.vecY (s + 1) ω :=
          funext (M.vecY_succ_succ s)
        rw [hy, pseudoCorr_add_right (M.vecZ_L2 t)
            (M.matDVecGamma_mulVec_L2 (s + 2) (M.vecZ_L2 (s + 2)))
            (M.matDVecOneSubGamma_mulVec_L2 (s + 2) (M.vecY_L2 (s + 1))),
          M.pseudoCorr_matDVecGamma_right (s + 2) (M.vecZ_L2 t) (M.vecZ_L2 (s + 2))
            (M.isPastMeasurable_vecZ (s + 2) t) (M.isPastMeasurable_vecZ (s + 2) (s + 2)),
          M.pseudoCorr_matDVecOneSubGamma_right (s + 2) (M.vecZ_L2 t) (M.vecY_L2 (s + 1))
            (M.isPastMeasurable_vecZ (s + 2) t)
            (M.isPastMeasurable_vecY (Nat.lt_succ_self (s + 1)))]
        exact ((hzz t (s + 2)).mul (hPi (s + 2))).add ((ih1 t).mul (hPi1 (s + 2)))
  -- Step 4: Hadamard term decomposition helper for Γ_{y⃗}(t + 2, t + 2)
  have hHadTerm : ∀ (t : ℕ) (a b : R × Fin 4 × ι → Tessarine) (sg : ℝ)
      (C : Matrix (R × Fin 4 × ι) (R × Fin 4 × ι) ℝ)
      (N : Matrix (R × Fin 4 × ι) (R × Fin 4 × ι) Tessarine),
      IsSensorBlockDiagBy blk (matUpsilon R ι * Matrix.diagonal a * (matUpsilon R ι)ᴴ) →
      IsSensorBlockDiagBy blk (matUpsilon R ι * Matrix.diagonal b * (matUpsilon R ι)ᴴ) →
      (∀ p q, algebraMap ℝ Tessarine (C p q) = a p * b q +
        (if p = q then algebraMap ℝ Tessarine
          (sg * (M.prob p.1 t p.2.1 p.2.2 : ℝ) * (1 - (M.prob p.1 t p.2.1 p.2.2 : ℝ)))
        else 0)) →
      IsSensorBlockDiagBy blk N →
      IsSensorBlockDiagBy blk
        (matUpsilon R ι * (C.map (algebraMap ℝ Tessarine) ⊙ ((matUpsilon R ι)ᴴ * N *
          matUpsilon R ι)) * (matUpsilon R ι)ᴴ) := fun t a b sg C N ha hb hC hN ↦ by
    have hsplit : C.map (algebraMap ℝ Tessarine) =
        (Matrix.of fun p q ↦ a p * b q) +
        Matrix.diagonal (fun p : R × Fin 4 × ι ↦ algebraMap ℝ Tessarine
          (sg * (M.prob p.1 t p.2.1 p.2.2 : ℝ) * (1 - (M.prob p.1 t p.2.1 p.2.2 : ℝ)))) := by
      refine Matrix.ext fun p q ↦ ?_
      simp only [Matrix.map_apply, Matrix.add_apply, Matrix.of_apply, Matrix.diagonal_apply]
      exact hC p q
    have hadd_had :
        (C.map (algebraMap ℝ Tessarine)) ⊙ ((matUpsilon R ι)ᴴ * N * matUpsilon R ι) =
        (Matrix.of fun p q ↦ a p * b q) ⊙ ((matUpsilon R ι)ᴴ * N * matUpsilon R ι) +
        Matrix.diagonal (fun p : R × Fin 4 × ι ↦ algebraMap ℝ Tessarine
          (sg * (M.prob p.1 t p.2.1 p.2.2 : ℝ) * (1 - (M.prob p.1 t p.2.1 p.2.2 : ℝ)))) ⊙
          ((matUpsilon R ι)ᴴ * N * matUpsilon R ι) := by
      rw [hsplit]
      refine Matrix.ext fun p q ↦ ?_
      simp [Matrix.hadamard_apply, add_mul]
    rw [hadd_had, Matrix.mul_add, Matrix.add_mul, upsilon_hadamard_outer]
    exact ((ha.mul hN).mul hb).add (hDiagHad t sg N hN)
  -- Step 5: Γ_{y⃗(t), y⃗(s)} is block-diagonal for all t, s by induction on N = max t s
  have hyy_le : ∀ N t s, t ≤ N → s ≤ N →
      IsSensorBlockDiagBy blk (pseudoCorr P (M.vecY t) (M.vecY s)) := by
    intro N
    induction N with
    | zero =>
      intro t s ht hs
      have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
      have hs0 : s = 0 := Nat.eq_zero_of_le_zero hs
      subst ht0; subst hs0; exact hzz 0 0
    | succ N ih =>
      intro t s ht hs
      match N with
      | 0 =>
        have hyt : M.vecY t = M.vecZ t := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ht with rfl | rfl <;> rfl
        have hys : M.vecY s = M.vecZ s := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hs with rfl | rfl <;> rfl
        rw [hyt, hys]; exact hzz t s
      | n + 1 =>
        by_cases ht' : t ≤ n + 1
        · by_cases hs' : s ≤ n + 1
          · exact ih t s ht' hs'
          · have hs_eq : s = n + 2 := by omega
            subst hs_eq
            have hy : M.vecY (n + 2) = fun ω ↦
                M.matDVecGamma (n + 2) ω *ᵥ M.vecZ (n + 2) ω +
                M.matDVecOneSubGamma (n + 2) ω *ᵥ M.vecY (n + 1) ω :=
              funext (M.vecY_succ_succ n)
            rw [hy, pseudoCorr_add_right (M.vecY_L2 t)
                (M.matDVecGamma_mulVec_L2 (n + 2) (M.vecZ_L2 (n + 2)))
                (M.matDVecOneSubGamma_mulVec_L2 (n + 2) (M.vecY_L2 (n + 1))),
              M.pseudoCorr_matDVecGamma_right (n + 2) (M.vecY_L2 t) (M.vecZ_L2 (n + 2))
                (M.isPastMeasurable_vecY (by omega)) (M.isPastMeasurable_vecZ (n + 2) (n + 2)),
              M.pseudoCorr_matDVecOneSubGamma_right (n + 2) (M.vecY_L2 t) (M.vecY_L2 (n + 1))
                (M.isPastMeasurable_vecY (by omega))
                (M.isPastMeasurable_vecY (Nat.lt_succ_self (n + 1)))]
            have hyz_bd : IsSensorBlockDiagBy blk (pseudoCorr P (M.vecY t) (M.vecZ (n + 2))) := by
              rw [← pseudoCorr_conjTranspose (M.vecZ_L2 (n + 2)) (M.vecY_L2 t)]
              exact (hzy t (n + 2)).conjTranspose
            exact (hyz_bd.mul (hPi (n + 2))).add
              ((ih t (n + 1) ht' le_rfl).mul (hPi1 (n + 2)))
        · have ht_eq : t = n + 2 := by omega
          subst ht_eq
          by_cases hs' : s ≤ n + 1
          · rw [← pseudoCorr_conjTranspose (M.vecY_L2 s) (M.vecY_L2 (n + 2))]
            have hy : M.vecY (n + 2) = fun ω ↦
                M.matDVecGamma (n + 2) ω *ᵥ M.vecZ (n + 2) ω +
                M.matDVecOneSubGamma (n + 2) ω *ᵥ M.vecY (n + 1) ω :=
              funext (M.vecY_succ_succ n)
            rw [hy, pseudoCorr_add_right (M.vecY_L2 s)
                (M.matDVecGamma_mulVec_L2 (n + 2) (M.vecZ_L2 (n + 2)))
                (M.matDVecOneSubGamma_mulVec_L2 (n + 2) (M.vecY_L2 (n + 1))),
              M.pseudoCorr_matDVecGamma_right (n + 2) (M.vecY_L2 s) (M.vecZ_L2 (n + 2))
                (M.isPastMeasurable_vecY (by omega)) (M.isPastMeasurable_vecZ (n + 2) (n + 2)),
              M.pseudoCorr_matDVecOneSubGamma_right (n + 2) (M.vecY_L2 s) (M.vecY_L2 (n + 1))
                (M.isPastMeasurable_vecY (by omega))
                (M.isPastMeasurable_vecY (Nat.lt_succ_self (n + 1)))]
            have hyz_bd : IsSensorBlockDiagBy blk (pseudoCorr P (M.vecY s) (M.vecZ (n + 2))) := by
              rw [← pseudoCorr_conjTranspose (M.vecZ_L2 (n + 2)) (M.vecY_L2 s)]
              exact (hzy s (n + 2)).conjTranspose
            exact ((hyz_bd.mul (hPi (n + 2))).add
              ((ih s (n + 1) hs' le_rfl).mul (hPi1 (n + 2)))).conjTranspose
          · have hs_eq : s = n + 2 := by omega
            subst hs_eq
            change IsSensorBlockDiagBy blk (M.gammaVecY (n + 2))
            rw [M.gammaVecY_succ_succ n]
            simp only [Matrix.mul_add, Matrix.add_mul]
            let aP : R × Fin 4 × ι → Tessarine :=
              fun p ↦ algebraMap ℝ Tessarine (M.prob p.1 (n + 2) p.2.1 p.2.2 : ℝ)
            let bP : R × Fin 4 × ι → Tessarine :=
              fun p ↦ algebraMap ℝ Tessarine (1 - (M.prob p.1 (n + 2) p.2.1 p.2.2 : ℝ))
            have hT1_N : M.matPsi1 (n + 2) +
                (matUpsilon R ι)ᴴ * M.matVecR (n + 2) * matUpsilon R ι =
                (matUpsilon R ι)ᴴ * pseudoCorr P (M.vecZ (n + 2)) (M.vecZ (n + 2)) *
                  matUpsilon R ι := by
              rw [M.pseudoCorr_vecZ_self (n + 2), Matrix.mul_add, Matrix.add_mul]
              change (matUpsilon R ι)ᴴ * matC R ι * M.gammaBarX (n + 2) * (matC R ι)ᵀ *
                  matUpsilon R ι + _ = _
              simp only [Matrix.mul_assoc]
            have hT2_N : M.matPsi2 (n + 2) =
                (matUpsilon R ι)ᴴ * pseudoCorr P (M.vecZ (n + 2)) (M.vecY (n + 1)) *
                  matUpsilon R ι := by
              rw [M.pseudoCorr_vecZ_vecY_prev n]
              change (matUpsilon R ι)ᴴ * matC R ι * M.gammaBarXYPrev (n + 2) * matUpsilon R ι = _
              simp only [Matrix.mul_assoc]
            have hT2H_N : (M.matPsi2 (n + 2))ᴴ =
                (matUpsilon R ι)ᴴ * pseudoCorr P (M.vecY (n + 1)) (M.vecZ (n + 2)) *
                  matUpsilon R ι := by
              have hc := congrArg Matrix.conjTranspose hT2_N
              rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
                Matrix.conjTranspose_conjTranspose,
                pseudoCorr_conjTranspose (M.vecZ_L2 (n + 2)) (M.vecY_L2 (n + 1))] at hc
              simpa [Matrix.mul_assoc] using hc
            have hT3_N : M.matPsi3 (n + 2) =
                (matUpsilon R ι)ᴴ * pseudoCorr P (M.vecY (n + 1)) (M.vecY (n + 1)) *
                  matUpsilon R ι := rfl
            rw [hT2H_N, hT1_N, hT2_N, hT3_N]
            have h1 := hHadTerm (n + 2) aP aP 1
              (realCorr P (M.vecGammaReal (n + 2)) (M.vecGammaReal (n + 2)))
              (pseudoCorr P (M.vecZ (n + 2)) (M.vecZ (n + 2))) (hPi (n + 2)) (hPi (n + 2))
              (fun p q ↦ by
                rw [M.realCorr_vecGammaReal (n + 2) p q]
                by_cases hpq : p = q
                · subst hpq; simp only [↓reduceIte, aP, ← map_mul, ← map_add]; congr 1; ring
                · simp only [hpq, ↓reduceIte, add_zero, aP, map_mul])
              (hzz (n + 2) (n + 2))
            have h2 := hHadTerm (n + 2) aP bP (-1)
              (realCorr P (M.vecGammaReal (n + 2)) (M.vecOneSubGammaReal (n + 2)))
              (pseudoCorr P (M.vecZ (n + 2)) (M.vecY (n + 1))) (hPi (n + 2)) (hPi1 (n + 2))
              (fun p q ↦ by
                rw [M.realCorr_vecGammaReal_oneSub (n + 2) p q]
                by_cases hpq : p = q
                · subst hpq; simp only [↓reduceIte, aP, bP, ← map_mul, ← map_add]; congr 1; ring
                · simp only [hpq, ↓reduceIte, add_zero, aP, bP, map_mul])
              (hzy (n + 1) (n + 2))
            have h3 := hHadTerm (n + 2) bP aP (-1)
              (realCorr P (M.vecGammaReal (n + 2)) (M.vecOneSubGammaReal (n + 2)))ᵀ
              (pseudoCorr P (M.vecY (n + 1)) (M.vecZ (n + 2))) (hPi1 (n + 2)) (hPi (n + 2))
              (fun p q ↦ by
                rw [Matrix.transpose_apply, M.realCorr_vecGammaReal_oneSub (n + 2) q p]
                by_cases hpq : p = q
                · subst hpq; simp only [↓reduceIte, aP, bP, ← map_mul, ← map_add]; congr 1; ring
                · simp only [hpq, Ne.symm hpq, ↓reduceIte, add_zero, aP, bP, ← map_mul]
                  congr 1; ring)
              (by
                rw [← pseudoCorr_conjTranspose (M.vecZ_L2 (n + 2)) (M.vecY_L2 (n + 1))]
                exact (hzy (n + 1) (n + 2)).conjTranspose)
            have h4 := hHadTerm (n + 2) bP bP 1
              (realCorr P (M.vecOneSubGammaReal (n + 2)) (M.vecOneSubGammaReal (n + 2)))
              (pseudoCorr P (M.vecY (n + 1)) (M.vecY (n + 1))) (hPi1 (n + 2)) (hPi1 (n + 2))
              (fun p q ↦ by
                rw [M.realCorr_vecOneSubGammaReal (n + 2) p q]
                by_cases hpq : p = q
                · subst hpq; simp only [↓reduceIte, bP, ← map_mul, ← map_add]; congr 1; ring
                · simp only [hpq, ↓reduceIte, add_zero, bP, map_mul])
              (ih (n + 1) (n + 1) le_rfl le_rfl)
            exact ((h1.add h2).add h3).add h4
  exact ⟨fun t s ↦ hxy s t, fun t s ↦ hyy_le (max t s) t s (le_max_left t s) (le_max_right t s)⟩

end GeneralBlockDiagPropagation

section Proposition1

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {R ι : Type*} [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι]

/-- Sufficient condition for state `𝕋_1`-properness: if `x(0)` and `u` are `𝕋_1`-proper and
`F_2(t) = F_3(t) = F_4(t) = 0` (`Φ̄(t)` is `𝕋_1`-block-diagonal), then the state process `x` is
`𝕋_1`-proper. -/
theorem prop1_state_T1_of (M : TessarinePacketDropoutModel P R ι)
    (hx0 : IsT1Proper P (fun _ : Unit ↦ M.x0))
    (hu : IsT1Proper P M.u)
    (hF : ∀ t, M.F t 1 = 0 ∧ M.F t 2 = 0 ∧ M.F t 3 = 0) :
    IsT1Proper P M.state := by
  rw [isT1Proper_iff_augVec_blockDiag M.state_L2]
  have hx0_bd : IsBlockDiagT1 (M.gammaBarX 0) := by
    have h := (isT1Proper_iff_augVec_blockDiag (fun _ : Unit ↦ M.x0_L2)).1 hx0 () ()
    exact fun a b i j hab ↦ h a b i j hab
  have hu_bd : ∀ t, IsBlockDiagT1 (M.matBarQ t) := fun t ↦ by
    have h := (isT1Proper_iff_augVec_blockDiag M.u_L2).1 hu t t
    exact fun a b i j hab ↦ h a b i j hab
  have hPhi_bd : ∀ t, IsBlockDiagT1 (barPhi (M.F t)) :=
    fun t ↦ (isBlockDiagT1_barPhi_iff (M.F t)).2 (hF t)
  exact M.state_blockDiag_of id hx0_bd hu_bd hPhi_bd

/-- Sharp necessary condition for state `𝕋_1`-properness: if `x` is `𝕋_1`-proper, then `x(0)`
and `u` are `𝕋_1`-proper and `Φ̄(t) Γ_{x̄}(t, t)` is `𝕋_1`-block-diagonal for all `t`. -/
theorem prop1_state_T1_necessity (M : TessarinePacketDropoutModel P R ι)
    (hx : IsT1Proper P M.state) :
    IsT1Proper P (fun _ : Unit ↦ M.x0) ∧
    IsT1Proper P M.u ∧
    ∀ t, IsBlockDiagT1 (barPhi (M.F t) * M.gammaBarX t) := by
  have hx_bd : ∀ t s, IsBlockDiagT1
      (pseudoCorr P (fun ω ↦ augVec (M.state t ω)) (fun ω ↦ augVec (M.state s ω))) :=
    (isT1Proper_iff_augVec_blockDiag M.state_L2).1 hx
  obtain ⟨hx0_bd, hQ_bd, hPhiG⟩ := M.state_blockDiag_necessity id hx_bd
  refine ⟨?_, ?_, hPhiG⟩
  · rw [isT1Proper_iff_augVec_blockDiag (fun _ : Unit ↦ M.x0_L2)]
    intro _ _ a b i j hab; exact hx0_bd a b i j hab
  · rw [isT1Proper_iff_augVec_blockDiag M.u_L2]
    intro t s a b i j hab
    by_cases hts : t = s
    · subst hts; exact hQ_bd t a b i j hab
    · rw [M.u_white t s hts]; rfl

/-- Equivalence for state `𝕋_1`-properness under invertible `Γ_{x̄}(t, t)`: when `Γ_{x̄}(t, t)`
is invertible for all `t`, `x` is `𝕋_1`-proper if and only if `x(0)` and `u` are `𝕋_1`-proper and
`F_2(t) = F_3(t) = F_4(t) = 0`. -/
theorem prop1_state_T1_iff_of_isUnit (M : TessarinePacketDropoutModel P R ι)
    (hUnit : ∀ t, IsUnit (M.gammaBarX t)) :
    IsT1Proper P M.state ↔
      IsT1Proper P (fun _ : Unit ↦ M.x0) ∧
      IsT1Proper P M.u ∧
      ∀ t, M.F t 1 = 0 ∧ M.F t 2 = 0 ∧ M.F t 3 = 0 := by
  constructor
  · intro hx
    obtain ⟨hx0, hu, hPhiG⟩ := M.prop1_state_T1_necessity hx
    refine ⟨hx0, hu, fun t ↦ (isBlockDiagT1_barPhi_iff (M.F t)).1 ?_⟩
    have hx_bd := (isT1Proper_iff_augVec_blockDiag M.state_L2).1 hx t t
    have hinv_bd : IsBlockDiagT1 (M.gammaBarX t)⁻¹ := IsBlockDiagBy.inv hx_bd (hUnit t)
    have hmul : barPhi (M.F t) * M.gammaBarX t * (M.gammaBarX t)⁻¹ = barPhi (M.F t) := by
      rw [Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (hUnit t)), Matrix.mul_one]
    rw [← hmul]
    exact (hPhiG t).mul hinv_bd
  · rintro ⟨hx0, hu, hF⟩
    exact M.prop1_state_T1_of hx0 hu hF

/-- Joint and cross-sensor `𝕋_1`-properness: under `𝕋_1`-properness of `x(0)`, `u`, `Φ̄(t)`,
`v^{(r)}`, and `(u, v^{(r)})` together with component-independent Bernoulli rates
`p_{j,ν}^{(r)}(t) = p_{j,r}^{(r)}(t)`, the state `x` and available observations `y^{(r)}` are
jointly `𝕋_1`-proper and pairwise cross `𝕋_1`-proper across all sensors, and `Γ_{x̄ y⃗}(t, s)` and
`Γ_{y⃗ y⃗}(t, s)` are `𝕋_1`-block-diagonal for all `t, s`. -/
theorem prop1_joint_T1 (M : TessarinePacketDropoutModel P R ι)
    (hx0 : IsT1Proper P (fun _ : Unit ↦ M.x0))
    (hu : IsT1Proper P M.u)
    (hF : ∀ t, M.F t 1 = 0 ∧ M.F t 2 = 0 ∧ M.F t 3 = 0)
    (hv : ∀ r, IsT1Proper P (M.v r))
    (huv : ∀ r, IsCrossT1Proper P M.u (M.v r))
    (hp : ∀ r t μ j, M.prob r t μ j = M.prob r t 0 j) :
    (∀ r, IsJointlyT1Proper P M.state (M.availObs r)) ∧
    (∀ r₁ r₂, IsCrossT1Proper P (M.availObs r₁) (M.availObs r₂)) ∧
    (∀ t s, IsSensorRowBlockDiagT1 (pseudoCorr P (fun ω ↦ augVec (M.state t ω)) (M.vecY s))) ∧
    (∀ t s, IsSensorBlockDiagT1 (pseudoCorr P (M.vecY t) (M.vecY s))) := by
  have hx := M.prop1_state_T1_of hx0 hu hF
  have hx_bd : ∀ t s, IsBlockDiagT1
      (pseudoCorr P (fun ω ↦ augVec (M.state t ω)) (fun ω ↦ augVec (M.state s ω))) :=
    (isT1Proper_iff_augVec_blockDiag M.state_L2).1 hx
  have hPhi_bd : ∀ t, IsBlockDiagT1 (barPhi (M.F t)) :=
    fun t ↦ (isBlockDiagT1_barPhi_iff (M.F t)).2 (hF t)
  have hv_bd : ∀ t, IsSensorBlockDiagT1 (M.matVecR t) := fun t r₁ r₂ a b i j hab ↦ by
    by_cases hr : r₁ = r₂
    · subst hr
      exact (isT1Proper_iff_augVec_blockDiag (M.v_L2 r₁)).1 (hv r₁) t t a b i j hab
    · exact congrArg (fun A ↦ A (a, i) (b, j)) (M.v_white r₁ r₂ t t (Or.inl hr))
  have huv_bd : ∀ t, IsSensorRowBlockDiagT1 (M.matVecS t) := fun t a b r i j hab ↦
    (isCrossT1Proper_iff_augVec_blockDiag M.u_L2 (M.v_L2 r)).1 (huv r) t t a b i j hab
  have hPi_bd : ∀ t, IsSensorBlockDiagT1 (M.matBarPiFull t) := fun t ↦
    upsilon_diagonal_isSensorBlockDiagT1 _ fun r ν i ↦ by
      rw [hp r t ν i]
  have hDiagHad : ∀ (t : ℕ) (sg : ℝ) (N : Matrix (R × Fin 4 × ι) (R × Fin 4 × ι) Tessarine),
      IsSensorBlockDiagT1 N →
      IsSensorBlockDiagT1
        (matUpsilon R ι *
          (Matrix.diagonal (fun p : R × Fin 4 × ι ↦ algebraMap ℝ Tessarine
            (sg * (M.prob p.1 t p.2.1 p.2.2 : ℝ) * (1 - (M.prob p.1 t p.2.1 p.2.2 : ℝ)))) ⊙
            ((matUpsilon R ι)ᴴ * N * matUpsilon R ι)) * (matUpsilon R ι)ᴴ) := fun t sg N hN ↦
    upsilon_hadamard_diag_isSensorBlockDiagT1 _ (fun r ν i ↦ by rw [hp r t ν i]) hN
  obtain ⟨hxy_bd, hyy_bd⟩ := M.joint_blockDiag_of id hx_bd hPhi_bd hv_bd huv_bd hPi_bd hDiagHad
  have hcross_yy : ∀ r₁ r₂, IsCrossT1Proper P (M.availObs r₁) (M.availObs r₂) := fun r₁ r₂ ↦ by
    rw [isCrossT1Proper_iff_augVec_blockDiag (M.availObs_L2 r₁) (M.availObs_L2 r₂)]
    intro t s a b i j hab
    exact hyy_bd t s r₁ r₂ a b i j hab
  refine ⟨fun r ↦ ⟨hx, ?_, ?_⟩, hcross_yy, hxy_bd, hyy_bd⟩
  · rw [isT1Proper_iff_augVec_blockDiag (M.availObs_L2 r)]
    intro t s a b i j hab; exact hyy_bd t s r r a b i j hab
  · rw [isCrossT1Proper_iff_augVec_blockDiag M.state_L2 (M.availObs_L2 r)]
    intro t s a b i j hab; exact hxy_bd t s a b r i j hab

/-- Sufficient condition for state `𝕋_2`-properness: if `x(0)` and `u` are `𝕋_2`-proper and
`F_3(t) = F_4(t) = 0` (`Φ̄(t)` is `𝕋_2`-block-diagonal), then the state process `x` is
`𝕋_2`-proper. -/
theorem prop1_state_T2_of (M : TessarinePacketDropoutModel P R ι)
    (hx0 : IsT2Proper P (fun _ : Unit ↦ M.x0))
    (hu : IsT2Proper P M.u)
    (hF : ∀ t, M.F t 2 = 0 ∧ M.F t 3 = 0) :
    IsT2Proper P M.state := by
  rw [isT2Proper_iff_augVec_blockDiag M.state_L2]
  have hx0_bd : IsBlockDiagT2 (M.gammaBarX 0) := by
    have h := (isT2Proper_iff_augVec_blockDiag (fun _ : Unit ↦ M.x0_L2)).1 hx0 () ()
    exact fun a b i j hab ↦ h a b i j ((fin4_div_two_ne_iff a b).1 hab)
  have hu_bd : ∀ t, IsBlockDiagT2 (M.matBarQ t) := fun t ↦ by
    have h := (isT2Proper_iff_augVec_blockDiag M.u_L2).1 hu t t
    exact fun a b i j hab ↦ h a b i j ((fin4_div_two_ne_iff a b).1 hab)
  have hPhi_bd : ∀ t, IsBlockDiagT2 (barPhi (M.F t)) :=
    fun t ↦ (isBlockDiagT2_barPhi_iff (M.F t)).2 (hF t)
  intro t s a b i j hab
  exact M.state_blockDiag_of (fun c : Fin 4 ↦ c.val / 2) hx0_bd hu_bd hPhi_bd t s a b i j
    ((fin4_div_two_ne_iff a b).2 hab)

/-- Sharp necessary condition for state `𝕋_2`-properness: if `x` is `𝕋_2`-proper, then `x(0)`
and `u` are `𝕋_2`-proper and `Φ̄(t) Γ_{x̄}(t, t)` is `𝕋_2`-block-diagonal for all `t`. -/
theorem prop1_state_T2_necessity (M : TessarinePacketDropoutModel P R ι)
    (hx : IsT2Proper P M.state) :
    IsT2Proper P (fun _ : Unit ↦ M.x0) ∧
    IsT2Proper P M.u ∧
    ∀ t, IsBlockDiagT2 (barPhi (M.F t) * M.gammaBarX t) := by
  have hx_bd : ∀ t s, IsBlockDiagT2
      (pseudoCorr P (fun ω ↦ augVec (M.state t ω)) (fun ω ↦ augVec (M.state s ω))) :=
    fun t s a b i j hab ↦
      (isT2Proper_iff_augVec_blockDiag M.state_L2).1 hx t s a b i j
        ((fin4_div_two_ne_iff a b).1 hab)
  obtain ⟨hx0_bd, hQ_bd, hPhiG⟩ := M.state_blockDiag_necessity (fun c : Fin 4 ↦ c.val / 2) hx_bd
  refine ⟨?_, ?_, hPhiG⟩
  · rw [isT2Proper_iff_augVec_blockDiag (fun _ : Unit ↦ M.x0_L2)]
    intro _ _ a b i j hab; exact hx0_bd a b i j ((fin4_div_two_ne_iff a b).2 hab)
  · rw [isT2Proper_iff_augVec_blockDiag M.u_L2]
    intro t s a b i j hab
    by_cases hts : t = s
    · subst hts; exact hQ_bd t a b i j ((fin4_div_two_ne_iff a b).2 hab)
    · rw [M.u_white t s hts]; rfl

/-- Equivalence for state `𝕋_2`-properness under invertible `Γ_{x̄}(t, t)`: when `Γ_{x̄}(t, t)`
is invertible for all `t`, `x` is `𝕋_2`-proper if and only if `x(0)` and `u` are `𝕋_2`-proper and
`F_3(t) = F_4(t) = 0`. -/
theorem prop1_state_T2_iff_of_isUnit (M : TessarinePacketDropoutModel P R ι)
    (hUnit : ∀ t, IsUnit (M.gammaBarX t)) :
    IsT2Proper P M.state ↔
      IsT2Proper P (fun _ : Unit ↦ M.x0) ∧
      IsT2Proper P M.u ∧
      ∀ t, M.F t 2 = 0 ∧ M.F t 3 = 0 := by
  constructor
  · intro hx
    obtain ⟨hx0, hu, hPhiG⟩ := M.prop1_state_T2_necessity hx
    refine ⟨hx0, hu, fun t ↦ (isBlockDiagT2_barPhi_iff (M.F t)).1 ?_⟩
    have hx_bd : IsBlockDiagT2 (M.gammaBarX t) := fun a b i j hab ↦
      (isT2Proper_iff_augVec_blockDiag M.state_L2).1 hx t t a b i j
        ((fin4_div_two_ne_iff a b).1 hab)
    have hinv_bd : IsBlockDiagT2 (M.gammaBarX t)⁻¹ := IsBlockDiagBy.inv hx_bd (hUnit t)
    have hmul : barPhi (M.F t) * M.gammaBarX t * (M.gammaBarX t)⁻¹ = barPhi (M.F t) := by
      rw [Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (hUnit t)), Matrix.mul_one]
    rw [← hmul]
    exact (hPhiG t).mul hinv_bd
  · rintro ⟨hx0, hu, hF⟩
    exact M.prop1_state_T2_of hx0 hu hF

/-- Joint and cross-sensor `𝕋_2`-properness: under `𝕋_2`-properness of `x(0)`, `u`, `Φ̄(t)`,
`v^{(r)}`, and `(u, v^{(r)})` together with the Bernoulli probability pairing
`p_{j,η'}^{(r)}(t) = p_{j,r}^{(r)}(t)` and `p_{j,η''}^{(r)}(t) = p_{j,η}^{(r)}(t)`, the state `x`
and available observations `y^{(r)}` are jointly `𝕋_2`-proper and pairwise cross `𝕋_2`-proper
across all sensors, and `Γ_{x̄ y⃗}(t, s)` and `Γ_{y⃗ y⃗}(t, s)` are `𝕋_2`-block-diagonal for all
`t, s`. -/
theorem prop1_joint_T2 (M : TessarinePacketDropoutModel P R ι)
    (hx0 : IsT2Proper P (fun _ : Unit ↦ M.x0))
    (hu : IsT2Proper P M.u)
    (hF : ∀ t, M.F t 2 = 0 ∧ M.F t 3 = 0)
    (hv : ∀ r, IsT2Proper P (M.v r))
    (huv : ∀ r, IsCrossT2Proper P M.u (M.v r))
    (hp02 : ∀ r t j, M.prob r t 2 j = M.prob r t 0 j)
    (hp13 : ∀ r t j, M.prob r t 3 j = M.prob r t 1 j) :
    (∀ r, IsJointlyT2Proper P M.state (M.availObs r)) ∧
    (∀ r₁ r₂, IsCrossT2Proper P (M.availObs r₁) (M.availObs r₂)) ∧
    (∀ t s, IsSensorRowBlockDiagT2 (pseudoCorr P (fun ω ↦ augVec (M.state t ω)) (M.vecY s))) ∧
    (∀ t s, IsSensorBlockDiagT2 (pseudoCorr P (M.vecY t) (M.vecY s))) := by
  have hx := M.prop1_state_T2_of hx0 hu hF
  have hx_bd : ∀ t s, IsBlockDiagT2
      (pseudoCorr P (fun ω ↦ augVec (M.state t ω)) (fun ω ↦ augVec (M.state s ω))) :=
    fun t s a b i j hab ↦
      (isT2Proper_iff_augVec_blockDiag M.state_L2).1 hx t s a b i j
        ((fin4_div_two_ne_iff a b).1 hab)
  have hPhi_bd : ∀ t, IsBlockDiagT2 (barPhi (M.F t)) :=
    fun t ↦ (isBlockDiagT2_barPhi_iff (M.F t)).2 (hF t)
  have hv_bd : ∀ t, IsSensorBlockDiagT2 (M.matVecR t) := fun t r₁ r₂ a b i j hab ↦ by
    by_cases hr : r₁ = r₂
    · subst hr
      exact (isT2Proper_iff_augVec_blockDiag (M.v_L2 r₁)).1 (hv r₁) t t a b i j
        ((fin4_div_two_ne_iff a b).1 hab)
    · exact congrArg (fun A ↦ A (a, i) (b, j)) (M.v_white r₁ r₂ t t (Or.inl hr))
  have huv_bd : ∀ t, IsSensorRowBlockDiagT2 (M.matVecS t) := fun t a b r i j hab ↦
    (isCrossT2Proper_iff_augVec_blockDiag M.u_L2 (M.v_L2 r)).1 (huv r) t t a b i j
      ((fin4_div_two_ne_iff a b).1 hab)
  have hPi_bd : ∀ t, IsSensorBlockDiagT2 (M.matBarPiFull t) := fun t ↦
    upsilon_diagonal_isSensorBlockDiagT2 _
      (fun r i ↦ by rw [hp02 r t i]) (fun r i ↦ by rw [hp13 r t i])
  have hDiagHad : ∀ (t : ℕ) (sg : ℝ) (N : Matrix (R × Fin 4 × ι) (R × Fin 4 × ι) Tessarine),
      IsSensorBlockDiagT2 N →
      IsSensorBlockDiagT2
        (matUpsilon R ι *
          (Matrix.diagonal (fun p : R × Fin 4 × ι ↦ algebraMap ℝ Tessarine
            (sg * (M.prob p.1 t p.2.1 p.2.2 : ℝ) * (1 - (M.prob p.1 t p.2.1 p.2.2 : ℝ)))) ⊙
            ((matUpsilon R ι)ᴴ * N * matUpsilon R ι)) * (matUpsilon R ι)ᴴ) := fun t sg N hN ↦
    upsilon_hadamard_diag_isSensorBlockDiagT2 _
      (fun r i ↦ by rw [hp02 r t i]) (fun r i ↦ by rw [hp13 r t i]) hN
  obtain ⟨hxy_bd, hyy_bd⟩ := M.joint_blockDiag_of (fun c : Fin 4 ↦ c.val / 2)
    hx_bd hPhi_bd hv_bd huv_bd hPi_bd hDiagHad
  have hcross_yy : ∀ r₁ r₂, IsCrossT2Proper P (M.availObs r₁) (M.availObs r₂) := fun r₁ r₂ ↦ by
    rw [isCrossT2Proper_iff_augVec_blockDiag (M.availObs_L2 r₁) (M.availObs_L2 r₂)]
    intro t s a b i j hab
    exact hyy_bd t s r₁ r₂ a b i j ((fin4_div_two_ne_iff a b).2 hab)
  refine ⟨fun r ↦ ⟨hx, ?_, ?_⟩, hcross_yy, hxy_bd, hyy_bd⟩
  · rw [isT2Proper_iff_augVec_blockDiag (M.availObs_L2 r)]
    intro t s a b i j hab; exact hyy_bd t s r r a b i j ((fin4_div_two_ne_iff a b).2 hab)
  · rw [isCrossT2Proper_iff_augVec_blockDiag M.state_L2 (M.availObs_L2 r)]
    intro t s a b i j hab; exact hxy_bd t s a b r i j ((fin4_div_two_ne_iff a b).2 hab)

end Proposition1

end TessarinePacketDropoutModel

end Papers.arxiv_2410_14378
