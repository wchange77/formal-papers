module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Massucco, Davide Murari,
   Carola-Bibiane Schönlieb, "Deep Network Trainability via Persistent Subspace Orthogonality",
   arXiv:2508.02882 (v1), https://arxiv.org/abs/2508.02882. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02882.Defs

import PaperLib.Analysis.Matrix.OrthogonalPerturbation
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Function.AreaFormula.Multiplicity
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Persistent Subspace Orthogonality

Formalization of Section 4 (`\label{se:PSO}`, lines 396–533) of Alex Massucco, Davide Murari,
and Carola-Bibiane Schönlieb, *Deep Network Trainability via Persistent Subspace Orthogonality*
(`arXiv:2508.02882v1`), proved under standard Lean axioms.

## Main declarations

* First construction & projectors:
  `hasSubspaceOrthogonalityOn_univ_of_ae_jacobianMatrix_orthogonal`,
  `hasSubspaceOrthogonalityOn_univ_comp_matrix`, `norm_mul_transpose_toEuclideanLin_eq_on_range`,
  `coordBlockProjector`, `coordBlockSubspace`, `coordBlockProjector_ne_bot_and_isometric`.
* Second construction (LeakyReLU): `leakyReluRegularSet`, `leakyReluSlopeDiag`,
  `leakyReluActiveDomain`, `leakyReluIsometricSubspace`,
  `volume_compl_leakyReluRegularSet_eq_zero`, `lipschitzWith_one_feedforwardBlock`,
  `hasFDerivAt_feedforwardBlock_on_regularSet`,
  `leakyReluIsometricSubspace_ne_bot_and_isometric`,
  `hasSubspaceOrthogonalityOn_feedforwardBlock`.
* Composition & non-persistence: `ae_norm_fderiv_networkComp_eq_of_pso`,
  `hasSubspaceOrthogonalityOn_networkComp_of_pso`,
  `exists_layers_subspaceOrthogonal_not_pso_fin_two`.
* Approach 1 (`sharedLeakyNet`): `networkComp_sharedLeakyNet`,
  `hasSubspaceOrthogonalityOn_networkComp_sharedLeakyNet`,
  `hasPersistentSubspaceOrthogonalityOn_sharedLeakyNet_of_pos`,
  `hasPersistentSubspaceOrthogonalityOn_sharedReLUNet_posCone`.
* Approach 2 (`splitOrthogonalLayer`) & spectral norm bound:
  `fderiv_splitOrthogonalLayer_isometric_on_range`, `absFeedforwardLayer`,
  `lipschitzWith_one_absFeedforwardLayer`,
  `ae_jacobianMatrix_absFeedforwardLayer_mem_orthogonalGroup`,
  `quasiMeasurePreserving_absFeedforwardLayer`, `quasiMeasurePreserving_transpose_toEuclideanLin`,
  `quasiMeasurePreserving_of_lipschitzWith_ae_jacobianMatrix_orthogonal`,
  `hasPersistentSubspaceOrthogonalityOn_splitOrthogonalNetwork`,
  `hasPersistentSubspaceOrthogonalityOn_splitAbsNetwork`, `coordBlockEmbed`,
  `coordBlockEmbed_isOrthonormalCols`, `blockPad`, `vecPad`,
  `splitOrthogonalLayer_coordBlockEmbed_abs`,
  `hasPersistentSubspaceOrthogonalityOn_splitAbsNetwork_oneDim`,
  `lipschitzWith_one_splitOrthogonalLayer`, `lipschitzWith_one_splitAbsLayer`,
  `spectralNorm_jacobianMatrix_le_one_of_lipschitzWith_one`.

## Source correspondence

* `mainArxiv_new.tex` (`arXiv:2508.02882v1`), `\label{se:PSO}`:
  line 403, Lemma `\ref{lem:first-construction}`, `\eqref{eq:projection}`,
  Lemma `\ref{lem:second-construction}`, Remark 4.4, `\eqref{eq:Wx}`, Definition `\ref{def:pso}`,
  Remark 4.6, Approach 1 (`\label{app1}`, `\eqref{eq:idempotent}`), and Approach 2
  (`\label{app2}`, `\eqref{eq:splitOrthogonal}`, lines 520–526).

## Formalization notes

In `arXiv:2508.02882v1`, Section 4 (`\label{se:PSO}`):
1. In Approach 1 (`\label{app1}`), when `α = 0` (ReLU) and `L ≥ 2`, inputs with `(Qx)_i < 0`
   map after layer 1 to `(Qx_2)_i = 0`, a ReLU non-differentiability hyperplane; PSO holds on
   `leakyReluActiveDomain Q 0` for `α ∈ (0, 1)` and on `{x | ∀ i, 0 < (Q.toEuclideanLin x) i}` for
   `α = 0`.
2. At lines 524 and 526, `b_ℓ ∈ ℝ^m` stands for `ℝ^{n-k}` and the outer/inner matrix labels
   `A_ℓ, B_ℓ` and transpose on `A_ℓ` are swapped relative to line 522 (`A_ℓᵀ |B_ℓ y + b_ℓ|`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2508_02882

local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)
local notation "Mat " n:arg => Matrix (Fin n) (Fin n) ℝ

private lemma mul_toEuclideanLin_apply {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (x : Euc n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

private lemma one_toEuclideanLin_apply {n : ℕ} (x : Euc n) :
    (1 : Mat n).toEuclideanLin x = x := by
  ext i; exact congrFun (Matrix.one_mulVec x.ofLp) i

private lemma diagonal_toEuclideanLin_apply {n : ℕ} (d : Fin n → ℝ) (x : Euc n) (i : Fin n) :
    (Matrix.diagonal d).toEuclideanLin x i = d i * x i := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec_diagonal]

private lemma transpose_mem_orthogonalGroup {n : ℕ} {A : Mat n}
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Aᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
  exact (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hA

private lemma norm_toEuclideanLin_of_mem_orthogonalGroup {n : ℕ} {A : Mat n}
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) (x : Euc n) : ‖A.toEuclideanLin x‖ = ‖x‖ :=
  (Matrix.isOrthonormalCols_of_mem_orthogonalGroup hA).norm_toEuclideanLin x

private lemma lipschitzWith_toEuclideanLin {n m : ℕ} {U : Matrix (Fin n) (Fin m) ℝ}
    (hU : U.IsOrthonormalCols) : LipschitzWith 1 U.toEuclideanLin :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub, hU.norm_toEuclideanLin]

private lemma lipschitzWith_transpose_toEuclideanLin {n m : ℕ} {U : Matrix (Fin n) (Fin m) ℝ}
    (hU : U.IsOrthonormalCols) : LipschitzWith 1 Uᵀ.toEuclideanLin :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
    have h := Matrix.norm_toEuclideanLin_le_spectralNorm Uᵀ (x - y)
    rw [Matrix.spectralNorm_transpose] at h
    exact h.trans (mul_le_of_le_one_left (norm_nonneg _) hU.spectralNorm_le_one)

private noncomputable def orthogonalLinearIsometryEquiv {n : ℕ} {A : Mat n}
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Euc n ≃ₗᵢ[ℝ] Euc n where
  toLinearMap := A.toEuclideanLin
  invFun := Aᵀ.toEuclideanLin
  left_inv x := by
    change Aᵀ.toEuclideanLin (A.toEuclideanLin x) = x
    rw [← mul_toEuclideanLin_apply, (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hA,
      one_toEuclideanLin_apply]
  right_inv x := by
    change A.toEuclideanLin (Aᵀ.toEuclideanLin x) = x
    rw [← mul_toEuclideanLin_apply, (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hA,
      one_toEuclideanLin_apply]
  norm_map' := norm_toEuclideanLin_of_mem_orthogonalGroup hA

private lemma lipschitzWith_one_orthEntrywise {n : ℕ} {σ : ℝ → ℝ} (hσ : LipschitzWith 1 σ)
    {A B : Mat n} (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hB : B ∈ Matrix.orthogonalGroup (Fin n) ℝ) (b : Euc n) :
    LipschitzWith 1
      (fun x : Euc n ↦ Aᵀ.toEuclideanLin (entrywiseMap σ (B.toEuclideanLin x + b))) := by
  have hent : LipschitzWith 1 (entrywiseMap (n := n) σ) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      have hsq : dist (entrywiseMap σ x) (entrywiseMap σ y) ^ 2 ≤ (1 * dist x y) ^ 2 := by
        rw [one_mul, dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_sq_eq,
          EuclideanSpace.norm_sq_eq]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simp only [PiLp.sub_apply, entrywiseMap_apply, Real.norm_eq_abs, ← Real.dist_eq]
        simpa using pow_le_pow_left₀ dist_nonneg (hσ.dist_le_mul (x i) (y i)) 2
      exact (abs_le_of_sq_le_sq' hsq (mul_nonneg zero_le_one dist_nonneg)).2
  have hBaff : LipschitzWith 1 (fun x : Euc n ↦ B.toEuclideanLin x + b) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub,
        ← map_sub, norm_toEuclideanLin_of_mem_orthogonalGroup hB]
  have h := (lipschitzWith_toEuclideanLin
    (Matrix.isOrthonormalCols_of_mem_orthogonalGroup (transpose_mem_orthogonalGroup hA))).comp
    (hent.comp hBaff)
  rw [mul_one, mul_one] at h; exact h

private lemma hasFDerivAt_orthEntrywise {n : ℕ} {σ : ℝ → ℝ} (A B : Mat n) (b x : Euc n)
    {slopes : Fin n → ℝ}
    (hσ : ∀ i : Fin n, HasDerivAt σ (slopes i) ((B.toEuclideanLin x + b) i)) :
    HasFDerivAt (fun z : Euc n ↦ Aᵀ.toEuclideanLin (entrywiseMap σ (B.toEuclideanLin z + b)))
      (LinearMap.toContinuousLinearMap (Aᵀ * Matrix.diagonal slopes * B).toEuclideanLin) x := by
  let y : Euc n := B.toEuclideanLin x + b
  have hsum : entrywiseMap (n := n) σ =
      fun z ↦ ∑ i : Fin n, σ (z i) • EuclideanSpace.single i (1 : ℝ) := by
    ext z j; simp [entrywiseMap_apply, EuclideanSpace.single, Pi.single_apply]
  have hcoord : ∀ i : Fin n,
      HasFDerivAt (fun z : Euc n ↦ σ (z i) • EuclideanSpace.single i (1 : ℝ))
        (((slopes i • (EuclideanSpace.proj i : Euc n →L[ℝ] ℝ))).smulRight
          (EuclideanSpace.single i (1 : ℝ))) y := fun i ↦
    ((hσ i).comp_hasFDerivAt y (EuclideanSpace.proj i : Euc n →L[ℝ] ℝ).hasFDerivAt).smul_const
      (EuclideanSpace.single i (1 : ℝ))
  have hent : HasFDerivAt (entrywiseMap σ)
      (LinearMap.toContinuousLinearMap (Matrix.diagonal slopes).toEuclideanLin) y := by
    have hderiv := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hcoord i
    rw [← hsum] at hderiv; refine hderiv.congr_fderiv ?_
    ext v j; simp [Matrix.mulVec_diagonal, EuclideanSpace.single, Pi.single_apply, mul_comm]
  refine ((LinearMap.toContinuousLinearMap Aᵀ.toEuclideanLin).hasFDerivAt.comp x
    (hent.comp x ((LinearMap.toContinuousLinearMap B.toEuclideanLin).hasFDerivAt.add_const
      b))).congr_fderiv ?_
  ext v i; change (Aᵀ.toEuclideanLin ((Matrix.diagonal slopes).toEuclideanLin
    (B.toEuclideanLin v))) i = ((Aᵀ * Matrix.diagonal slopes * B).toEuclideanLin v) i
  rw [mul_toEuclideanLin_apply, mul_toEuclideanLin_apply]

/-! ### 1. Exact Jacobian Orthogonality and First Construction -/

/-- Exact Jacobian orthogonality a.e. on `ℝⁿ` (`n ≥ 1`) implies subspace orthogonality. -/
theorem hasSubspaceOrthogonalityOn_univ_of_ae_jacobianMatrix_orthogonal {n : ℕ} (hn : 1 ≤ n)
    {F : Euc n → Euc n} {K : ℝ≥0} (hLip : LipschitzWith K F)
    (hOrth : ∀ᵐ x : Euc n,
      EuclideanSpace.jacobianMatrix F x ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    HasSubspaceOrthogonalityOn F Set.univ := by
  rw [hasSubspaceOrthogonalityOn_iff_of_lipschitzWith hLip, Measure.restrict_univ]
  filter_upwards [hOrth] with x hx
  refine ⟨⊤, fun hbot ↦ ?_, fun v _ ↦ ?_⟩
  · have hm : EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ) ∈ (⊤ : Submodule ℝ (Euc n)) := trivial
    rw [hbot, Submodule.mem_bot] at hm; simpa using congrArg (fun z : Euc n ↦ z ⟨0, hn⟩) hm
  · rw [← EuclideanSpace.toEuclideanLin_jacobianMatrix]
    exact norm_toEuclideanLin_of_mem_orthogonalGroup hx v

/-- Left-composing a Lipschitz map whose Jacobian is a.e. orthogonal with a matrix `P` isometric
on a non-trivial subspace `V` yields subspace orthogonality on `Set.univ` with `(F'(x))ᵀ V`. -/
theorem hasSubspaceOrthogonalityOn_univ_comp_matrix {n : ℕ} {F : Euc n → Euc n} {K : ℝ≥0}
    (hLip : LipschitzWith K F)
    (hOrth : ∀ᵐ x : Euc n,
      EuclideanSpace.jacobianMatrix F x ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (P : Mat n) {V : Submodule ℝ (Euc n)} (hVne : V ≠ ⊥)
    (hPV : ∀ v ∈ V, ‖P.toEuclideanLin v‖ = ‖v‖) :
    HasSubspaceOrthogonalityOn (fun x ↦ P.toEuclideanLin (F x)) Set.univ ∧
      ∀ᵐ x : Euc n, DifferentiableAt ℝ (fun y ↦ P.toEuclideanLin (F y)) x ∧
        V.map (EuclideanSpace.jacobianMatrix F x)ᵀ.toEuclideanLin ≠ ⊥ ∧
        ∀ u ∈ V.map (EuclideanSpace.jacobianMatrix F x)ᵀ.toEuclideanLin,
          ‖fderiv ℝ (fun y ↦ P.toEuclideanLin (F y)) x u‖ = ‖u‖ := by
  let Pclm : Euc n →L[ℝ] Euc n := LinearMap.toContinuousLinearMap P.toEuclideanLin
  have hae : ∀ᵐ x : Euc n, DifferentiableAt ℝ (fun y ↦ P.toEuclideanLin (F y)) x ∧
      V.map (EuclideanSpace.jacobianMatrix F x)ᵀ.toEuclideanLin ≠ ⊥ ∧
      ∀ u ∈ V.map (EuclideanSpace.jacobianMatrix F x)ᵀ.toEuclideanLin,
        ‖fderiv ℝ (fun y ↦ P.toEuclideanLin (F y)) x u‖ = ‖u‖ := by
    filter_upwards [hLip.ae_differentiableAt (μ := volume), hOrth] with x hdiff hJ
    have hf : HasFDerivAt (fun y ↦ P.toEuclideanLin (F y)) (Pclm.comp (fderiv ℝ F x)) x :=
      Pclm.hasFDerivAt.comp x hdiff.hasFDerivAt
    refine ⟨hf.differentiableAt, fun hbot ↦ ?_, ?_⟩
    · obtain ⟨v₀, hv₀V, hv₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVne
      have hm := Submodule.mem_map_of_mem
        (f := (EuclideanSpace.jacobianMatrix F x)ᵀ.toEuclideanLin) hv₀V
      rw [hbot, Submodule.mem_bot] at hm
      have hn := norm_toEuclideanLin_of_mem_orthogonalGroup (transpose_mem_orthogonalGroup hJ) v₀
      rw [hm, norm_zero] at hn; exact hv₀ne (norm_eq_zero.mp hn.symm)
    · rintro u ⟨v, hvV, rfl⟩
      rw [hf.fderiv, ContinuousLinearMap.comp_apply,
        ← EuclideanSpace.toEuclideanLin_jacobianMatrix, ← mul_toEuclideanLin_apply,
        (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hJ, one_toEuclideanLin_apply]
      change ‖P.toEuclideanLin v‖ = ‖(EuclideanSpace.jacobianMatrix F x)ᵀ.toEuclideanLin v‖
      rw [hPV v hvV,
        norm_toEuclideanLin_of_mem_orthogonalGroup (transpose_mem_orthogonalGroup hJ)]
  refine ⟨(hasSubspaceOrthogonalityOn_iff_of_lipschitzWith (Pclm.lipschitzWith.comp hLip)).mpr ?_,
    hae⟩
  rw [Measure.restrict_univ]; exact hae.mono fun _ hx ↦ ⟨_, hx.2.1, hx.2.2⟩

/-- For `1 ≤ m` and `U.IsOrthonormalCols`, `range U ≠ ⊥` and `U * Uᵀ` is isometric on
`range U`. -/
theorem norm_mul_transpose_toEuclideanLin_eq_on_range {n m : ℕ} (hm : 1 ≤ m)
    {U : Matrix (Fin n) (Fin m) ℝ} (hU : U.IsOrthonormalCols) :
    LinearMap.range U.toEuclideanLin ≠ ⊥ ∧
      ∀ v ∈ LinearMap.range U.toEuclideanLin, ‖(U * Uᵀ).toEuclideanLin v‖ = ‖v‖ := by
  refine ⟨fun hbot ↦ ?_, fun _ ⟨y, hy⟩ ↦ ?_⟩
  · let e₀ : Euc m := EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ)
    have hmem : U.toEuclideanLin e₀ ∈ LinearMap.range U.toEuclideanLin := ⟨e₀, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have hn := hU.norm_toEuclideanLin e₀; rw [hmem, norm_zero] at hn
    have h1 : ‖e₀‖ = 1 := by simp [e₀]
    linarith
  · subst hy; rw [← mul_toEuclideanLin_apply, Matrix.mul_assoc,
      Matrix.isOrthonormalCols_iff.mp hU, Matrix.mul_one]

/-- Coordinate block orthogonal projector onto the first `n - k` coordinates of `ℝⁿ`. -/
noncomputable def coordBlockProjector (n k : ℕ) : Mat n :=
  Matrix.diagonal (fun i : Fin n ↦ if i.val < n - k then (1 : ℝ) else 0)

theorem coordBlockProjector_def (n k : ℕ) : coordBlockProjector n k =
    Matrix.diagonal (fun i : Fin n ↦ if i.val < n - k then (1 : ℝ) else 0) := by rfl

@[simp] theorem coordBlockProjector_apply_diag (n k : ℕ) (i : Fin n) :
    coordBlockProjector n k i i = if i.val < n - k then (1 : ℝ) else 0 := by
  rw [coordBlockProjector_def, Matrix.diagonal_apply_eq]

/-- Subspace of `ℝⁿ` supported on the first `n - k` coordinates. -/
noncomputable def coordBlockSubspace (n k : ℕ) : Submodule ℝ (Euc n) where
  carrier := {v : Euc n | ∀ i : Fin n, n - k ≤ i.val → v i = 0}
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' _ _ := rfl
  smul_mem' _ _ ha i hi := by simp [ha i hi]

@[simp] theorem mem_coordBlockSubspace_iff {n k : ℕ} {v : Euc n} :
    v ∈ coordBlockSubspace n k ↔ ∀ i : Fin n, n - k ≤ i.val → v i = 0 := by rfl

/-- For `k < n`, `coordBlockSubspace n k ≠ ⊥` and `coordBlockProjector n k` is isometric on it. -/
theorem coordBlockProjector_ne_bot_and_isometric {n k : ℕ} (hk : k < n) :
    coordBlockSubspace n k ≠ ⊥ ∧
      ∀ v ∈ coordBlockSubspace n k, ‖(coordBlockProjector n k).toEuclideanLin v‖ = ‖v‖ := by
  let idx0 : Fin n := ⟨0, by omega⟩
  refine ⟨fun hbot ↦ ?_, fun v hv ↦ ?_⟩
  · let e₀ : Euc n := EuclideanSpace.single idx0 (1 : ℝ)
    have hm : e₀ ∈ coordBlockSubspace n k := fun i hi ↦ by
      have hne : i ≠ idx0 := fun h ↦ by subst h; dsimp [idx0] at hi; omega
      simp [e₀, EuclideanSpace.single, hne]
    rw [hbot, Submodule.mem_bot] at hm
    simpa [e₀, idx0] using congrArg (fun z : Euc n ↦ z idx0) hm
  · suffices h : (coordBlockProjector n k).toEuclideanLin v = v by rw [h]
    ext i; rw [coordBlockProjector_def, diagonal_toEuclideanLin_apply]
    by_cases hi : i.val < n - k
    · simp [hi]
    · simp [hi, mem_coordBlockSubspace_iff.mp hv i (Nat.le_of_not_lt hi)]

/-! ### 2. LeakyReLU Feedforward Construction and Regularity -/

/-- Regular set `W = {x | ∀ i, (B x + b)_i ≠ 0}` away from all LeakyReLU hyperplanes. -/
def leakyReluRegularSet {n : ℕ} (B : Mat n) (b : Euc n) : Set (Euc n) :=
  {x | ∀ i : Fin n, (B.toEuclideanLin x + b) i ≠ 0}

@[simp] theorem mem_leakyReluRegularSet_iff {n : ℕ} {B : Mat n} {b x : Euc n} :
    x ∈ leakyReluRegularSet B b ↔ ∀ i : Fin n, (B.toEuclideanLin x + b) i ≠ 0 := by rfl

/-- Diagonal slope matrix `D(x)` of `leakyRelu α` at `B x + b`. -/
noncomputable def leakyReluSlopeDiag {n : ℕ} (α : ℝ) (B : Mat n) (b x : Euc n) : Mat n :=
  Matrix.diagonal (fun i : Fin n ↦ if 0 < (B.toEuclideanLin x + b) i then 1 else α)

theorem leakyReluSlopeDiag_def {n : ℕ} (α : ℝ) (B : Mat n) (b x : Euc n) :
    leakyReluSlopeDiag α B b x =
      Matrix.diagonal (fun i : Fin n ↦ if 0 < (B.toEuclideanLin x + b) i then 1 else α) := by rfl

@[simp] theorem leakyReluSlopeDiag_apply_diag {n : ℕ} (α : ℝ) (B : Mat n) (b x : Euc n)
    (i : Fin n) :
    leakyReluSlopeDiag α B b x i i = if 0 < (B.toEuclideanLin x + b) i then 1 else α := by
  rw [leakyReluSlopeDiag_def, Matrix.diagonal_apply_eq]

/-- Active domain `Ω = {x | ∃ i, 0 < (B x + b)_i}` with at least one positive pre-activation. -/
def leakyReluActiveDomain {n : ℕ} (B : Mat n) (b : Euc n) : Set (Euc n) :=
  {x | ∃ i : Fin n, 0 < (B.toEuclideanLin x + b) i}

@[simp] theorem mem_leakyReluActiveDomain_iff {n : ℕ} {B : Mat n} {b x : Euc n} :
    x ∈ leakyReluActiveDomain B b ↔ ∃ i : Fin n, 0 < (B.toEuclideanLin x + b) i := by rfl

private lemma isOpen_leakyReluActiveDomain {n : ℕ} (B : Mat n) (b : Euc n) :
    IsOpen (leakyReluActiveDomain B b) := by
  have heq : leakyReluActiveDomain B b =
      ⋃ i : Fin n, {x : Euc n | 0 < (B.toEuclideanLin x + b) i} := by ext x; simp
  rw [heq]; refine isOpen_iUnion fun i ↦ isOpen_lt continuous_const ?_
  exact (EuclideanSpace.proj i).continuous.comp
    ((LinearMap.toContinuousLinearMap B.toEuclideanLin).continuous.add continuous_const)

/-- Isometric subspace `V_x = {Bᵀ u : D(x) u = u}` for `feedforwardBlock α A B b`. -/
noncomputable def leakyReluIsometricSubspace {n : ℕ} (α : ℝ) (B : Mat n) (b x : Euc n) :
    Submodule ℝ (Euc n) :=
  (LinearMap.ker ((leakyReluSlopeDiag α B b x - 1).toEuclideanLin)).map Bᵀ.toEuclideanLin

theorem leakyReluIsometricSubspace_def {n : ℕ} (α : ℝ) (B : Mat n) (b x : Euc n) :
    leakyReluIsometricSubspace α B b x =
      (LinearMap.ker ((leakyReluSlopeDiag α B b x - 1).toEuclideanLin)).map
        Bᵀ.toEuclideanLin := by rfl

/-- The hyperplane complement `(leakyReluRegularSet B b)ᶜ` has Lebesgue measure zero. -/
theorem volume_compl_leakyReluRegularSet_eq_zero {n : ℕ} {B : Mat n}
    (hB : B ∈ Matrix.orthogonalGroup (Fin n) ℝ) (b : Euc n) :
    volume (leakyReluRegularSet B b)ᶜ = 0 := by
  have hcompl : (leakyReluRegularSet B b)ᶜ =
      ⋃ i : Fin n, {x : Euc n | (B.toEuclideanLin x + b) i = 0} := by ext x; simp
  rw [hcompl]; refine measure_iUnion_null fun i ↦ ?_
  let ν : Euc n := Bᵀ.toEuclideanLin (EuclideanSpace.single i (1 : ℝ))
  have hνne : ν ≠ 0 := fun h0 ↦ by
    have hn := norm_toEuclideanLin_of_mem_orthogonalGroup (transpose_mem_orthogonalGroup hB)
      (EuclideanSpace.single i (1 : ℝ))
    change ‖ν‖ = _ at hn; rw [h0, norm_zero] at hn; simp at hn
  have hset : {x : Euc n | (B.toEuclideanLin x + b) i = 0} = {x : Euc n | ⟪x, ν⟫_ℝ = -b i} := by
    ext x; have hconj : Bᵀ = Bᴴ := by ext r s; simp [Matrix.conjTranspose_apply]
    have hinner : ⟪x, ν⟫_ℝ = (B.toEuclideanLin x) i := by
      dsimp only [ν]; rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        LinearMap.adjoint_inner_right, EuclideanSpace.inner_single_right]; simp
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, hinner, add_eq_zero_iff_eq_neg]
  rw [hset]; exact Measure.addHaar_setOf_inner_eq volume hνne (-b i)

/-- Every `feedforwardBlock α A B b` with `α ∈ [0, 1)` and `A, B ∈ O(n)` is `1`-Lipschitz. -/
theorem lipschitzWith_one_feedforwardBlock {n : ℕ} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    {A B : Mat n} (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hB : B ∈ Matrix.orthogonalGroup (Fin n) ℝ) (b : Euc n) :
    LipschitzWith 1 (feedforwardBlock α A B b) := by
  rw [feedforwardBlock_def]; refine lipschitzWith_one_orthEntrywise ?_ hA hB b
  refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, leakyRelu_def, leakyRelu_def]
  refine (abs_max_sub_max_le_max (α * s) s (α * t) t).trans (max_le ?_ le_rfl)
  rw [← mul_sub, abs_mul, abs_of_nonneg hα.1]; exact mul_le_of_le_one_left (abs_nonneg _) hα.2.le

/-- On `leakyReluRegularSet B b`, `feedforwardBlock α A B b` is differentiable with Jacobian
`Aᵀ * leakyReluSlopeDiag α B b x * B`. -/
theorem hasFDerivAt_feedforwardBlock_on_regularSet {n : ℕ} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (A B : Mat n) (b : Euc n) {x : Euc n} (hx : x ∈ leakyReluRegularSet B b) :
    HasFDerivAt (feedforwardBlock α A B b)
      (LinearMap.toContinuousLinearMap (Aᵀ * leakyReluSlopeDiag α B b x * B).toEuclideanLin) x ∧
      DifferentiableAt ℝ (feedforwardBlock α A B b) x ∧
      EuclideanSpace.jacobianMatrix (feedforwardBlock α A B b) x =
        Aᵀ * leakyReluSlopeDiag α B b x * B := by
  have hcoord : ∀ i : Fin n, HasDerivAt (leakyRelu α)
      (if 0 < (B.toEuclideanLin x + b) i then 1 else α) ((B.toEuclideanLin x + b) i) := fun i ↦ by
    rcases lt_or_gt_of_ne (mem_leakyReluRegularSet_iff.mp hx i) with hneg | hpos
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hneg.not_gt]
      have hid : HasDerivAt (fun t : ℝ ↦ α * t) α ((B.toEuclideanLin x + b) i) := by
        simpa [mul_one] using (hasDerivAt_id _).const_mul α
      refine hid.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Iio.mem_nhds hneg] with t ht; exact leakyRelu_of_neg hα.2.le ht
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpos h]
      refine (hasDerivAt_id _).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds hpos] with t ht; exact leakyRelu_of_pos hα.2.le ht
  have hf : HasFDerivAt (feedforwardBlock α A B b)
      (LinearMap.toContinuousLinearMap
        (Aᵀ * leakyReluSlopeDiag α B b x * B).toEuclideanLin) x := by
    rw [feedforwardBlock_def, leakyReluSlopeDiag_def]
    exact hasFDerivAt_orthEntrywise A B b x hcoord
  exact ⟨hf, hf.differentiableAt, hf.jacobianMatrix_eq fun _ ↦ rfl⟩

/-- On `leakyReluActiveDomain B b ∩ leakyReluRegularSet B b`, `leakyReluIsometricSubspace` is
non-trivial and `fderiv ℝ (feedforwardBlock α A B b) x` acts isometrically on it. -/
theorem leakyReluIsometricSubspace_ne_bot_and_isometric {n : ℕ} {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) {A B : Mat n}
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hB : B ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (b : Euc n) {x : Euc n} (hx : x ∈ leakyReluActiveDomain B b ∩ leakyReluRegularSet B b) :
    leakyReluIsometricSubspace α B b x ≠ ⊥ ∧
      ∀ v ∈ leakyReluIsometricSubspace α B b x,
        ‖fderiv ℝ (feedforwardBlock α A B b) x v‖ = ‖v‖ := by
  have hderiv := hasFDerivAt_feedforwardBlock_on_regularSet hα A B b hx.2
  refine ⟨fun hbot ↦ ?_, ?_⟩
  · obtain ⟨i₀, hi₀⟩ := mem_leakyReluActiveDomain_iff.mp hx.1
    let u : Euc n := EuclideanSpace.single i₀ (1 : ℝ)
    have huKer : u ∈ LinearMap.ker ((leakyReluSlopeDiag α B b x - 1).toEuclideanLin) := by
      rw [LinearMap.mem_ker, map_sub, LinearMap.sub_apply, one_toEuclideanLin_apply, sub_eq_zero]
      ext j; rw [leakyReluSlopeDiag_def, diagonal_toEuclideanLin_apply]
      by_cases hj : j = i₀
      · subst hj; rw [ite_eq_left_iff.mpr fun h ↦ absurd hi₀ h, one_mul]
      · simp [u, EuclideanSpace.single, hj]
    have hv : Bᵀ.toEuclideanLin u ∈ leakyReluIsometricSubspace α B b x :=
      Submodule.mem_map_of_mem huKer
    rw [hbot, Submodule.mem_bot] at hv
    have hn := norm_toEuclideanLin_of_mem_orthogonalGroup (transpose_mem_orthogonalGroup hB) u
    rw [hv, norm_zero] at hn; simpa [u] using hn.symm
  · rintro v ⟨u, huKer, rfl⟩
    have hDu : (leakyReluSlopeDiag α B b x).toEuclideanLin u = u := by
      have hu0 : ((leakyReluSlopeDiag α B b x - 1).toEuclideanLin) u = 0 := huKer
      rwa [map_sub, LinearMap.sub_apply, one_toEuclideanLin_apply, sub_eq_zero] at hu0
    rw [hderiv.1.fderiv]
    change ‖(Aᵀ * leakyReluSlopeDiag α B b x * B).toEuclideanLin (Bᵀ.toEuclideanLin u)‖ =
      ‖Bᵀ.toEuclideanLin u‖
    rw [mul_toEuclideanLin_apply, mul_toEuclideanLin_apply, ← mul_toEuclideanLin_apply B Bᵀ,
      (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hB, one_toEuclideanLin_apply, hDu,
      norm_toEuclideanLin_of_mem_orthogonalGroup (transpose_mem_orthogonalGroup hA),
      norm_toEuclideanLin_of_mem_orthogonalGroup (transpose_mem_orthogonalGroup hB)]

/-- Every `feedforwardBlock α A B b` with `α ∈ [0, 1)` and `A, B ∈ O(n)` satisfies subspace
orthogonality on `leakyReluActiveDomain B b`. -/
theorem hasSubspaceOrthogonalityOn_feedforwardBlock {n : ℕ} {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) {A B : Mat n}
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hB : B ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (b : Euc n) :
    HasSubspaceOrthogonalityOn (feedforwardBlock α A B b) (leakyReluActiveDomain B b) := by
  rw [hasSubspaceOrthogonalityOn_iff_of_lipschitzWith
    (lipschitzWith_one_feedforwardBlock hα hA hB b)]
  filter_upwards [ae_restrict_mem (isOpen_leakyReluActiveDomain B b).measurableSet,
    ae_restrict_of_ae (ae_iff.mpr (volume_compl_leakyReluRegularSet_eq_zero hB b))] with x hxΩ hxW
  obtain ⟨hne, hiso⟩ := leakyReluIsometricSubspace_ne_bot_and_isometric hα hA hB b ⟨hxΩ, hxW⟩
  exact ⟨leakyReluIsometricSubspace α B b x, hne, hiso⟩

/-! ### 3. End-to-End Composition Preservation and Non-Persistence Counterexample -/

/-- Persistent subspace orthogonality guarantees a.e. differentiability of `networkComp Fs` and
isometry of `fderiv ℝ (networkComp Fs) x` on the non-trivial subspace `pulledBackSubspace`. -/
theorem ae_norm_fderiv_networkComp_eq_of_pso {n L : ℕ} {Fs : Fin L → Euc n → Euc n}
    {Ω : Set (Euc n)} (hpso : HasPersistentSubspaceOrthogonalityOn Fs Ω) :
    ∀ᵐ x ∂(volume.restrict Ω), DifferentiableAt ℝ (networkComp Fs) x ∧
      ∃ W : Submodule ℝ (Euc n), W ≠ ⊥ ∧ ∀ v ∈ W, ‖fderiv ℝ (networkComp Fs) x v‖ = ‖v‖ := by
  obtain ⟨_, V, hV, hW⟩ := hasPersistentSubspaceOrthogonalityOn_iff.mp hpso
  filter_upwards [ae_all_iff.mpr hV, hW] with x hxV hxW
  have hfderiv := hasFDerivAt_layerIter (fun ℓ ↦ (hxV ℓ).1) (Fin.last L)
  rw [← networkComp_def] at hfderiv
  refine ⟨hfderiv.differentiableAt,
    pulledBackSubspace Fs (fun ℓ ↦ V ℓ (layerIter Fs x ℓ.castSucc)) x, hxW, fun v hv ↦ ?_⟩
  rw [hfderiv.fderiv]
  exact norm_layerJacobianProd_eq_of_mem_pulledBackSubspace (fun ℓ ↦ (hxV ℓ).2.2) hv (Fin.last L)

/-- Every PSO network satisfies layerwise-style subspace orthogonality as an end-to-end map. -/
theorem hasSubspaceOrthogonalityOn_networkComp_of_pso {n L : ℕ} {Fs : Fin L → Euc n → Euc n}
    {Ω : Set (Euc n)} (hpso : HasPersistentSubspaceOrthogonalityOn Fs Ω) :
    HasSubspaceOrthogonalityOn (networkComp Fs) Ω := by
  have hLip := (hasPersistentSubspaceOrthogonalityOn_iff.mp hpso).1
  have hiter : ∀ j : Fin (L + 1), ∃ K : ℝ≥0, LipschitzWith K (fun x ↦ layerIter Fs x j) :=
    fun j ↦ Fin.induction ⟨1, by rw [funext (layerIter_zero Fs)]; exact LipschitzWith.id⟩
      (fun k ⟨K₁, hK₁⟩ ↦ let ⟨K₂, hK₂⟩ := hLip k
        ⟨K₂ * K₁, by rw [funext fun x ↦ layerIter_succ Fs x k]; exact hK₂.comp hK₁⟩) j
  obtain ⟨K, hK⟩ := hiter (Fin.last L); rw [← networkComp_def] at hK
  exact hasSubspaceOrthogonalityOn_iff.mpr ⟨⟨K, hK⟩, ae_norm_fderiv_networkComp_eq_of_pso hpso⟩

/-- Concrete 2-layer 2D counterexample: two orthogonal-projection layers each satisfy subspace
orthogonality on `Set.univ`, yet their composition vanishes identically so PSO fails and every
pulled-back subspace is `⊥`. -/
theorem exists_layers_subspaceOrthogonal_not_pso_fin_two :
    ∃ Fs : Fin 2 → Euc 2 → Euc 2,
      (∀ ℓ : Fin 2, HasSubspaceOrthogonalityOn (Fs ℓ) Set.univ) ∧ networkComp Fs = 0 ∧
      ¬ HasPersistentSubspaceOrthogonalityOn Fs Set.univ ∧
      ∀ (V : Fin 2 → Submodule ℝ (Euc 2)) (x : Euc 2),
        (∀ ℓ : Fin 2, ∀ w ∈ V ℓ, ‖fderiv ℝ (Fs ℓ) (layerIter Fs x ℓ.castSucc) w‖ = ‖w‖) →
        pulledBackSubspace Fs V x = ⊥ := by
  let P₀ : Mat 2 := coordBlockProjector 2 1
  let P₁ : Mat 2 := Matrix.diagonal ![0, (1 : ℝ)]
  let Fs : Fin 2 → Euc 2 → Euc 2 := ![fun x ↦ P₀.toEuclideanLin x, fun x ↦ P₁.toEuclideanLin x]
  have hid_orth : ∀ᵐ x : Euc 2,
      EuclideanSpace.jacobianMatrix (id : Euc 2 → Euc 2) x ∈ Matrix.orthogonalGroup (Fin 2) ℝ :=
    Eventually.of_forall fun x ↦ by
      rw [(hasFDerivAt_id x).jacobianMatrix_eq (M := 1) fun v ↦ (one_toEuclideanLin_apply v).symm]
      exact one_mem _
  have hP₀ := coordBlockProjector_ne_bot_and_isometric (n := 2) (k := 1) (by omega)
  have hF₀ := (hasSubspaceOrthogonalityOn_univ_comp_matrix LipschitzWith.id hid_orth P₀
    hP₀.1 hP₀.2).1
  have hF₁ : HasSubspaceOrthogonalityOn (Fs 1) Set.univ := by
    let e₁ : Euc 2 := EuclideanSpace.single 1 (1 : ℝ)
    have hne : Submodule.span ℝ {e₁} ≠ ⊥ := fun h ↦ by
      have hm : e₁ ∈ Submodule.span ℝ {e₁} := Submodule.subset_span (Set.mem_singleton e₁)
      rw [h, Submodule.mem_bot] at hm; simpa [e₁] using congrArg (fun z : Euc 2 ↦ z 1) hm
    refine (hasSubspaceOrthogonalityOn_univ_comp_matrix LipschitzWith.id hid_orth P₁ hne
      fun v hv ↦ ?_).1
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    suffices h : P₁.toEuclideanLin (c • e₁) = c • e₁ by rw [h]
    ext i; fin_cases i <;> simp [P₁, e₁, diagonal_toEuclideanLin_apply, EuclideanSpace.single]
  have hcomp : networkComp Fs = 0 := by
    ext x i
    rw [networkComp_apply, show (Fin.last 2 : Fin 3) = (1 : Fin 2).succ from rfl, layerIter_succ,
      show (1 : Fin 2).castSucc = (0 : Fin 2).succ from rfl, layerIter_succ,
      show (0 : Fin 2).castSucc = 0 from rfl, layerIter_zero]
    change (P₁.toEuclideanLin (P₀.toEuclideanLin x)) i = 0
    rw [← mul_toEuclideanLin_apply, show P₁ * P₀ = 0 by ext r s; fin_cases r <;> fin_cases s <;>
      simp [P₀, P₁, coordBlockProjector_def, Matrix.mul_apply, Fin.sum_univ_two]]; simp
  have hfderiv0 : ∀ x : Euc 2, fderiv ℝ (networkComp Fs) x = 0 := fun x ↦ by
    rw [hcomp]; exact (hasFDerivAt_const (0 : Euc 2) x).fderiv
  refine ⟨Fs, fun ℓ ↦ by fin_cases ℓ <;> assumption, hcomp, fun hpso ↦ ?_, fun V x hiso ↦ ?_⟩
  · have hae := ae_norm_fderiv_networkComp_eq_of_pso hpso; rw [Measure.restrict_univ] at hae
    obtain ⟨x, _, W, hWne, hWiso⟩ := hae.exists
    obtain ⟨v, hvW, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
    have hfv := hWiso v hvW; rw [hfderiv0 x] at hfv; simp only [zero_apply, norm_zero] at hfv
    exact hvne (norm_eq_zero.mp hfv.symm)
  · rw [Submodule.eq_bot_iff]; intro v hv
    have hdiff : ∀ ℓ : Fin 2, DifferentiableAt ℝ (Fs ℓ) (layerIter Fs x ℓ.castSucc) := fun ℓ ↦ by
      fin_cases ℓ
      · exact (LinearMap.toContinuousLinearMap P₀.toEuclideanLin).differentiableAt
      · exact (LinearMap.toContinuousLinearMap P₁.toEuclideanLin).differentiableAt
    have hfderiv := hasFDerivAt_layerIter hdiff (Fin.last 2); rw [← networkComp_def] at hfderiv
    have hn := norm_layerJacobianProd_eq_of_mem_pulledBackSubspace hiso hv (Fin.last 2)
    rw [← hfderiv.fderiv, hfderiv0 x] at hn; simp only [zero_apply, norm_zero] at hn
    exact norm_eq_zero.mp hn.symm

/-! ### 4. Approach 1: Shared-Weight LeakyReLU Networks -/

/-- Shared-weight `L`-layer LeakyReLU network `(Q, Q, 0)` from Approach 1. -/
noncomputable def sharedLeakyNet {n : ℕ} (L : ℕ) (α : ℝ) (Q : Mat n) : Fin L → Euc n → Euc n :=
  fun _ ↦ feedforwardBlock α Q Q 0

@[simp] theorem sharedLeakyNet_apply {n : ℕ} (L : ℕ) (α : ℝ) (Q : Mat n) (ℓ : Fin L) :
    sharedLeakyNet L α Q ℓ = feedforwardBlock α Q Q 0 := by rfl

private lemma layerIter_sharedLeakyNet {n L : ℕ} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    {Q : Mat n} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (x : Euc n)
    (j : Fin (L + 1)) (hj : 1 ≤ (j : ℕ)) :
    layerIter (sharedLeakyNet L α Q) x j = feedforwardBlock (α ^ (j : ℕ)) Q Q 0 x := by
  induction j using Fin.induction with
  | zero => simp at hj
  | succ k ih =>
    rw [layerIter_succ, sharedLeakyNet_apply]
    rcases Nat.eq_zero_or_pos (k : ℕ) with hk0 | hkpos
    · rw [(Fin.ext hk0 : k.castSucc = 0), layerIter_zero, Fin.val_succ, hk0, zero_add, pow_one]
    · rw [ih hkpos]; simp only [feedforwardBlock_apply, add_zero]
      rw [← mul_toEuclideanLin_apply, (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ,
        one_toEuclideanLin_apply]
      congr 1; ext i
      rw [entrywiseMap_apply, entrywiseMap_apply, entrywiseMap_apply, Fin.val_succ, pow_succ',
        Fin.val_castSucc]
      have hβ0 := pow_nonneg hα.1 (k : ℕ); have hβ1 := pow_le_one₀ hα.1 hα.2.le (n := (k : ℕ))
      have hαβ1 : α * α ^ (k : ℕ) ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hβ1 hα.1, hα.2]
      rcases lt_or_ge ((Q.toEuclideanLin x) i) 0 with hs | hs
      · have hβs := mul_nonpos_of_nonneg_of_nonpos hβ0 hs.le
        rw [leakyRelu_of_neg hβ1 hs, leakyRelu_def, leakyRelu_def,
          max_eq_left (by nlinarith [hα.2]), max_eq_left (by nlinarith), mul_assoc]
      · have hpos : ∀ γ ≤ (1 : ℝ), leakyRelu γ ((Q.toEuclideanLin x) i) =
            (Q.toEuclideanLin x) i := fun γ hγ ↦ by
          rw [leakyRelu_def]; exact max_eq_right (by nlinarith)
        rw [hpos _ hβ1, hpos _ hα.2.le, hpos _ hαβ1]

/-- Closed-form composition identity for `sharedLeakyNet` when `1 ≤ L`. -/
theorem networkComp_sharedLeakyNet {n L : ℕ} (hL : 1 ≤ L) {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) {Q : Mat n} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (x : Euc n) :
    networkComp (sharedLeakyNet L α Q) x = feedforwardBlock (α ^ L) Q Q 0 x := by
  rw [networkComp_apply]; exact layerIter_sharedLeakyNet hα hQ x (Fin.last L) hL

/-- End-to-end subspace orthogonality for `sharedLeakyNet` on `leakyReluActiveDomain Q 0`. -/
theorem hasSubspaceOrthogonalityOn_networkComp_sharedLeakyNet {n L : ℕ} (hL : 1 ≤ L)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) {Q : Mat n} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    HasSubspaceOrthogonalityOn (networkComp (sharedLeakyNet L α Q))
      (leakyReluActiveDomain Q 0) := by
  have hpow : α ^ L ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨pow_nonneg hα.1 L, pow_lt_one₀ hα.1 hα.2 (Nat.pos_iff_ne_zero.mp hL)⟩
  rw [funext (networkComp_sharedLeakyNet hL hα hQ)]
  exact hasSubspaceOrthogonalityOn_feedforwardBlock hpow hQ hQ 0

/-- For `α ∈ (0, 1)`, `sharedLeakyNet L α Q` satisfies PSO on `leakyReluActiveDomain Q 0`. -/
theorem hasPersistentSubspaceOrthogonalityOn_sharedLeakyNet_of_pos {n L : ℕ} {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) {Q : Mat n} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    HasPersistentSubspaceOrthogonalityOn (sharedLeakyNet L α Q) (leakyReluActiveDomain Q 0) := by
  have hαIco : α ∈ Set.Ico (0 : ℝ) 1 := ⟨hα.1.le, hα.2⟩
  have hinv : ∀ {x : Euc n}, x ∈ leakyReluActiveDomain Q 0 → x ∈ leakyReluRegularSet Q 0 →
      ∀ j : Fin (L + 1),
        (∀ i : Fin n, 0 < (Q.toEuclideanLin (layerIter (sharedLeakyNet L α Q) x j) + 0) i ↔
          0 < (Q.toEuclideanLin x + 0) i) ∧
        layerIter (sharedLeakyNet L α Q) x j ∈ leakyReluActiveDomain Q 0 ∧
        layerIter (sharedLeakyNet L α Q) x j ∈ leakyReluRegularSet Q 0 :=
      fun {x} hxΩ hxW j ↦ by
    rcases Nat.eq_zero_or_pos (j : ℕ) with h0 | hpos
    · have hj0 : j = 0 := Fin.ext h0; subst hj0
      rw [layerIter_zero]; exact ⟨fun _ ↦ Iff.rfl, hxΩ, hxW⟩
    · have hQ_iter : Q.toEuclideanLin (layerIter (sharedLeakyNet L α Q) x j) =
          entrywiseMap (leakyRelu (α ^ (j : ℕ))) (Q.toEuclideanLin x) := by
        rw [layerIter_sharedLeakyNet hαIco hQ x j hpos, feedforwardBlock_apply, add_zero,
          ← mul_toEuclideanLin_apply, (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ,
          one_toEuclideanLin_apply]
      have hsign : ∀ i : Fin n,
          (0 < (Q.toEuclideanLin (layerIter (sharedLeakyNet L α Q) x j) + 0) i ↔
            0 < (Q.toEuclideanLin x + 0) i) ∧
          ((Q.toEuclideanLin (layerIter (sharedLeakyNet L α Q) x j) + 0) i ≠ 0 ↔
            (Q.toEuclideanLin x + 0) i ≠ 0) := fun i ↦ by
        rw [add_zero, add_zero, hQ_iter, entrywiseMap_apply]
        have hp0 := pow_pos hα.1 (j : ℕ); have hp1 := pow_le_one₀ hα.1.le hα.2.le (n := (j : ℕ))
        rcases lt_trichotomy ((Q.toEuclideanLin x) i) 0 with hs | hs | hs
        · rw [leakyRelu_of_neg hp1 hs]; have hn := mul_neg_of_pos_of_neg hp0 hs
          exact ⟨⟨fun h ↦ absurd h hn.not_gt, fun h ↦ absurd h hs.not_gt⟩,
            ⟨fun _ ↦ hs.ne, fun _ ↦ hn.ne⟩⟩
        · simp [hs]
        · rw [leakyRelu_of_pos hp1 hs]; exact ⟨Iff.rfl, Iff.rfl⟩
      obtain ⟨i₀, hi₀⟩ := mem_leakyReluActiveDomain_iff.mp hxΩ
      exact ⟨fun i ↦ (hsign i).1, mem_leakyReluActiveDomain_iff.mpr ⟨i₀, (hsign i₀).1.mpr hi₀⟩,
        mem_leakyReluRegularSet_iff.mpr fun i ↦ (hsign i).2.mpr
          (mem_leakyReluRegularSet_iff.mp hxW i)⟩
  have hae := (ae_restrict_mem (isOpen_leakyReluActiveDomain Q 0).measurableSet).and
    (ae_restrict_of_ae (ae_iff.mpr (volume_compl_leakyReluRegularSet_eq_zero hQ 0)))
  refine hasPersistentSubspaceOrthogonalityOn_iff.mpr
    ⟨fun _ ↦ ⟨1, lipschitzWith_one_feedforwardBlock hαIco hQ hQ 0⟩,
      fun _ ↦ leakyReluIsometricSubspace α Q 0, fun ℓ ↦ ?_, ?_⟩
  · filter_upwards [hae] with x ⟨hxΩ, hxW⟩
    obtain ⟨_, hxℓΩ, hxℓW⟩ := hinv hxΩ hxW ℓ.castSucc
    obtain ⟨hne, hiso⟩ := leakyReluIsometricSubspace_ne_bot_and_isometric hαIco hQ hQ 0
      ⟨hxℓΩ, hxℓW⟩
    exact ⟨(hasFDerivAt_feedforwardBlock_on_regularSet hαIco Q Q 0 hxℓW).2.1, hne, hiso⟩
  · filter_upwards [hae] with x ⟨hxΩ, hxW⟩
    have hslope : ∀ ℓ : Fin L,
        leakyReluSlopeDiag α Q 0 (layerIter (sharedLeakyNet L α Q) x ℓ.castSucc) =
          leakyReluSlopeDiag α Q 0 x := fun ℓ ↦ by
      have hi_iff := (hinv hxΩ hxW ℓ.castSucc).1
      ext i j; by_cases hij : i = j
      · subst hij; rw [leakyReluSlopeDiag_apply_diag, leakyReluSlopeDiag_apply_diag]
        by_cases hp : 0 < (Q.toEuclideanLin x + 0) i
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd ((hi_iff i).mpr hp) h,
            ite_eq_left_iff.mpr fun h ↦ absurd hp h]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h fun h' ↦ hp ((hi_iff i).mp h'),
            ite_eq_right_iff.mpr fun h ↦ absurd h hp]
      · simp [leakyReluSlopeDiag_def, hij]
    have hfix : ∀ j : Fin (L + 1), ∀ v ∈ leakyReluIsometricSubspace α Q 0 x,
        layerJacobianProd (sharedLeakyNet L α Q) x j v = v := fun j v hv ↦ by
      induction j using Fin.induction with
      | zero => simp
      | succ k ih =>
        rw [layerJacobianProd_succ, ContinuousLinearMap.comp_apply, ih, sharedLeakyNet_apply,
          (hasFDerivAt_feedforwardBlock_on_regularSet hαIco Q Q 0
            (hinv hxΩ hxW k.castSucc).2.2).1.fderiv, hslope k]
        obtain ⟨u, huKer, rfl⟩ := hv
        have hu0 : ((leakyReluSlopeDiag α Q 0 x - 1).toEuclideanLin) u = 0 := huKer
        rw [map_sub, LinearMap.sub_apply, one_toEuclideanLin_apply, sub_eq_zero] at hu0
        change (Qᵀ * leakyReluSlopeDiag α Q 0 x * Q).toEuclideanLin (Qᵀ.toEuclideanLin u) =
          Qᵀ.toEuclideanLin u
        rw [mul_toEuclideanLin_apply, mul_toEuclideanLin_apply, ← mul_toEuclideanLin_apply Q Qᵀ,
          (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ, one_toEuclideanLin_apply, hu0]
    have hle : leakyReluIsometricSubspace α Q 0 x ≤ pulledBackSubspace (sharedLeakyNet L α Q)
        (fun ℓ ↦ leakyReluIsometricSubspace α Q 0
          (layerIter (sharedLeakyNet L α Q) x ℓ.castSucc)) x := fun v hv ↦ by
      rw [mem_pulledBackSubspace_iff]; intro ℓ
      rw [prefixJacobianCLM_apply, hfix ℓ.castSucc v hv, leakyReluIsometricSubspace_def, hslope ℓ,
        ← leakyReluIsometricSubspace_def]; exact hv
    exact fun hbot ↦ (leakyReluIsometricSubspace_ne_bot_and_isometric hαIco hQ hQ 0 ⟨hxΩ, hxW⟩).1
      (le_bot_iff.mp (hle.trans_eq hbot))

/-- For ReLU (`α = 0`, `1 ≤ n`), `sharedLeakyNet L 0 Q` satisfies PSO on the open positive cone
`{x | ∀ i, 0 < (Q.toEuclideanLin x) i}` for all depths `L : ℕ`. -/
theorem hasPersistentSubspaceOrthogonalityOn_sharedReLUNet_posCone {n L : ℕ} (hn : 1 ≤ n)
    {Q : Mat n} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    HasPersistentSubspaceOrthogonalityOn (sharedLeakyNet L 0 Q)
      {x : Euc n | ∀ i : Fin n, 0 < (Q.toEuclideanLin x) i} := by
  let Ωplus : Set (Euc n) := {x : Euc n | ∀ i : Fin n, 0 < (Q.toEuclideanLin x) i}
  have hΩopen : IsOpen Ωplus := by
    have heq : Ωplus = ⋂ i : Fin n, {x : Euc n | 0 < (Q.toEuclideanLin x) i} := by
      ext x; simp [Ωplus]
    rw [heq]; refine isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const ?_
    exact (EuclideanSpace.proj i).continuous.comp
      (LinearMap.toContinuousLinearMap Q.toEuclideanLin).continuous
  have hα0 : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  have htop : (⊤ : Submodule ℝ (Euc n)) ≠ ⊥ := fun hbot ↦ by
    have hm : EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ) ∈ (⊤ : Submodule ℝ (Euc n)) := trivial
    rw [hbot, Submodule.mem_bot] at hm; simpa using congrArg (fun z : Euc n ↦ z ⟨0, hn⟩) hm
  refine hasPersistentSubspaceOrthogonalityOn_iff.mpr
    ⟨fun _ ↦ ⟨1, lipschitzWith_one_feedforwardBlock hα0 hQ hQ 0⟩, fun _ _ ↦ ⊤, fun ℓ ↦ ?_, ?_⟩
  · filter_upwards [ae_restrict_mem hΩopen.measurableSet] with x hx
    have hiter : ∀ j : Fin (L + 1), layerIter (sharedLeakyNet L 0 Q) x j = x := fun j ↦ by
      induction j using Fin.induction with
      | zero => exact layerIter_zero _ _
      | succ k ih =>
        rw [layerIter_succ, sharedLeakyNet_apply, ih, feedforwardBlock_apply, add_zero]
        have hent : entrywiseMap (leakyRelu 0) (Q.toEuclideanLin x) = Q.toEuclideanLin x := by
          ext i; rw [entrywiseMap_apply, leakyRelu_of_pos zero_le_one (hx i)]
        rw [hent, ← mul_toEuclideanLin_apply,
          (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ, one_toEuclideanLin_apply]
    have hxW : x ∈ leakyReluRegularSet Q 0 :=
      mem_leakyReluRegularSet_iff.mpr fun i ↦ by rw [add_zero]; exact (hx i).ne'
    have hderiv := hasFDerivAt_feedforwardBlock_on_regularSet hα0 Q Q 0 hxW
    have hslope : leakyReluSlopeDiag 0 Q 0 x = 1 := by
      ext i j; by_cases hij : i = j
      · subst hij; rw [leakyReluSlopeDiag_apply_diag, add_zero, Matrix.one_apply_eq,
          ite_eq_left_iff.mpr fun h ↦ absurd (hx i) h]
      · simp [leakyReluSlopeDiag_def, hij]
    rw [hiter ℓ.castSucc, sharedLeakyNet_apply]
    refine ⟨hderiv.2.1, htop, fun v _ ↦ ?_⟩
    rw [hderiv.1.fderiv, hslope, Matrix.mul_one,
      (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ]
    change ‖(1 : Mat n).toEuclideanLin v‖ = ‖v‖; rw [one_toEuclideanLin_apply]
  · filter_upwards [ae_restrict_mem hΩopen.measurableSet] with x _
    simpa [pulledBackSubspace_def] using htop

/-! ### 5. Approach 2: Prescribed Shared Subspace Split-Orthogonal Layers -/

/-- Split-orthogonal layer `x ↦ U G(Uᵀ x)` preserving the prescribed subspace `range U`. -/
noncomputable def splitOrthogonalLayer {n m : ℕ} (U : Matrix (Fin n) (Fin m) ℝ)
    (G : Euc m → Euc m) (x : Euc n) : Euc n :=
  U.toEuclideanLin (G (Uᵀ.toEuclideanLin x))

theorem splitOrthogonalLayer_def {n m : ℕ} (U : Matrix (Fin n) (Fin m) ℝ) (G : Euc m → Euc m) :
    splitOrthogonalLayer U G = fun x ↦ U.toEuclideanLin (G (Uᵀ.toEuclideanLin x)) := by rfl

@[simp] theorem splitOrthogonalLayer_apply {n m : ℕ} (U : Matrix (Fin n) (Fin m) ℝ)
    (G : Euc m → Euc m) (x : Euc n) :
    splitOrthogonalLayer U G x = U.toEuclideanLin (G (Uᵀ.toEuclideanLin x)) := by rfl

/-- When `U.IsOrthonormalCols` (`1 ≤ m`) and `G` has orthogonal Jacobian at `Uᵀ x`,
`splitOrthogonalLayer U G` is differentiable at `x`, maps `range U` into itself, and is isometric
on `range U`. -/
theorem fderiv_splitOrthogonalLayer_isometric_on_range {n m : ℕ} (hm : 1 ≤ m)
    {U : Matrix (Fin n) (Fin m) ℝ} (hU : U.IsOrthonormalCols) {G : Euc m → Euc m} {x : Euc n}
    (hG : DifferentiableAt ℝ G (Uᵀ.toEuclideanLin x))
    (hJ : EuclideanSpace.jacobianMatrix G (Uᵀ.toEuclideanLin x) ∈
      Matrix.orthogonalGroup (Fin m) ℝ) :
    DifferentiableAt ℝ (splitOrthogonalLayer U G) x ∧ LinearMap.range U.toEuclideanLin ≠ ⊥ ∧
      (∀ v ∈ LinearMap.range U.toEuclideanLin,
        fderiv ℝ (splitOrthogonalLayer U G) x v ∈ LinearMap.range U.toEuclideanLin) ∧
      ∀ v ∈ LinearMap.range U.toEuclideanLin,
        ‖fderiv ℝ (splitOrthogonalLayer U G) x v‖ = ‖v‖ := by
  let Uclm := LinearMap.toContinuousLinearMap U.toEuclideanLin
  let UTclm := LinearMap.toContinuousLinearMap Uᵀ.toEuclideanLin
  have hderiv : HasFDerivAt (splitOrthogonalLayer U G)
      (Uclm.comp ((fderiv ℝ G (Uᵀ.toEuclideanLin x)).comp UTclm)) x := by
    rw [splitOrthogonalLayer_def]
    exact Uclm.hasFDerivAt.comp x (hG.hasFDerivAt.comp x UTclm.hasFDerivAt)
  refine ⟨hderiv.differentiableAt, (norm_mul_transpose_toEuclideanLin_eq_on_range hm hU).1,
    fun v _ ↦ ?_, fun v hv ↦ ?_⟩
  · rw [hderiv.fderiv]; exact ⟨fderiv ℝ G (Uᵀ.toEuclideanLin x) (Uᵀ.toEuclideanLin v), rfl⟩
  · obtain ⟨y, rfl⟩ := hv
    rw [hderiv.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    change ‖U.toEuclideanLin
      (fderiv ℝ G (Uᵀ.toEuclideanLin x) (Uᵀ.toEuclideanLin (U.toEuclideanLin y)))‖ =
      ‖U.toEuclideanLin y‖
    rw [← mul_toEuclideanLin_apply, Matrix.isOrthonormalCols_iff.mp hU, one_toEuclideanLin_apply,
      hU.norm_toEuclideanLin, hU.norm_toEuclideanLin,
      ← EuclideanSpace.toEuclideanLin_jacobianMatrix,
      norm_toEuclideanLin_of_mem_orthogonalGroup hJ]

/-- Modulus feedforward layer `y ↦ Aᵀ |B y + b|` on `ℝᵐ`. -/
noncomputable def absFeedforwardLayer {m : ℕ} (A B : Mat m) (b y : Euc m) : Euc m :=
  Aᵀ.toEuclideanLin (entrywiseMap abs (B.toEuclideanLin y + b))

theorem absFeedforwardLayer_def {m : ℕ} (A B : Mat m) (b : Euc m) : absFeedforwardLayer A B b =
    fun y ↦ Aᵀ.toEuclideanLin (entrywiseMap abs (B.toEuclideanLin y + b)) := by rfl

@[simp] theorem absFeedforwardLayer_apply {m : ℕ} (A B : Mat m) (b y : Euc m) :
    absFeedforwardLayer A B b y =
      Aᵀ.toEuclideanLin (entrywiseMap abs (B.toEuclideanLin y + b)) := by rfl

/-- For `A, B ∈ O(m)`, `absFeedforwardLayer A B b` is `1`-Lipschitz. -/
theorem lipschitzWith_one_absFeedforwardLayer {m : ℕ} {A B : Mat m}
    (hA : A ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hB : B ∈ Matrix.orthogonalGroup (Fin m) ℝ) (b : Euc m) :
    LipschitzWith 1 (absFeedforwardLayer A B b) := by
  rw [absFeedforwardLayer_def]; refine lipschitzWith_one_orthEntrywise ?_ hA hB b
  exact LipschitzWith.of_dist_le_mul fun s t ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]; exact abs_abs_sub_abs_le_abs_sub s t

private lemma diagonal_sign_mem_orthogonalGroup {m : ℕ} (s : Fin m → ℝ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) : Matrix.diagonal s ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  ext i j; by_cases hij : i = j
  · subst hij; rcases hs i with h | h <;> simp [h]
  · simp [hij]

/-- For `A, B ∈ O(m)`, `absFeedforwardLayer A B b` has orthogonal Jacobian almost everywhere. -/
theorem ae_jacobianMatrix_absFeedforwardLayer_mem_orthogonalGroup {m : ℕ} {A B : Mat m}
    (hA : A ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hB : B ∈ Matrix.orthogonalGroup (Fin m) ℝ) (b : Euc m) :
    ∀ᵐ y : Euc m, EuclideanSpace.jacobianMatrix (absFeedforwardLayer A B b) y ∈
      Matrix.orthogonalGroup (Fin m) ℝ := by
  filter_upwards [ae_iff.mpr (volume_compl_leakyReluRegularSet_eq_zero hB b)] with y hy
  let slopes : Fin m → ℝ := fun i ↦ if 0 < (B.toEuclideanLin y + b) i then 1 else -1
  have hcoord : ∀ i : Fin m, HasDerivAt abs (slopes i) ((B.toEuclideanLin y + b) i) := fun i ↦ by
    rcases lt_or_gt_of_ne (mem_leakyReluRegularSet_iff.mp hy i) with hneg | hpos
    · dsimp only [slopes]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hneg.not_gt]
      refine (hasDerivAt_id _).neg.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Iio.mem_nhds hneg] with t ht; exact abs_of_neg ht
    · dsimp only [slopes]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hpos h]
      refine (hasDerivAt_id _).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds hpos] with t ht; exact abs_of_pos ht
  have hf : HasFDerivAt (absFeedforwardLayer A B b)
      (LinearMap.toContinuousLinearMap (Aᵀ * Matrix.diagonal slopes * B).toEuclideanLin) y := by
    rw [absFeedforwardLayer_def]; exact hasFDerivAt_orthEntrywise A B b y hcoord
  rw [hf.jacobianMatrix_eq fun _ ↦ rfl]
  refine mul_mem (mul_mem (transpose_mem_orthogonalGroup hA)
    (diagonal_sign_mem_orthogonalGroup slopes fun i ↦ ?_)) hB
  dsimp only [slopes]; by_cases h : 0 < (B.toEuclideanLin y + b) i
  · exact Or.inl (ite_eq_left_iff.mpr fun hn ↦ absurd h hn)
  · exact Or.inr (ite_eq_right_iff.mpr fun hp ↦ absurd hp h)

/-- For `A, B ∈ O(m)`, `absFeedforwardLayer A B b` is quasi-measure-preserving. -/
theorem quasiMeasurePreserving_absFeedforwardLayer {m : ℕ} {A B : Mat m}
    (hA : A ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hB : B ∈ Matrix.orthogonalGroup (Fin m) ℝ) (b : Euc m) :
    QuasiMeasurePreserving (absFeedforwardLayer A B b) volume volume := by
  have hmeas := (lipschitzWith_one_absFeedforwardLayer hA hB b).continuous.measurable
  refine ⟨hmeas.aemeasurable, Measure.AbsolutelyContinuous.mk fun N hNm hN ↦ ?_⟩
  rw [Measure.map_apply hmeas hNm]
  let fB : Euc m → Euc m := fun y ↦ B.toEuclideanLin y + b
  have hfB_mp : MeasurePreserving fB volume volume :=
    (measurePreserving_add_right volume b).comp
      (orthogonalLinearIsometryEquiv hB).measurePreserving
  let gSign : (Fin m → Bool) → Euc m → Euc m := fun s z ↦
    Aᵀ.toEuclideanLin ((Matrix.diagonal (fun i ↦ if s i then (1 : ℝ) else -1)).toEuclideanLin z)
  have hgSign_mp : ∀ s : Fin m → Bool, MeasurePreserving (gSign s) volume volume := fun s ↦
    (orthogonalLinearIsometryEquiv (transpose_mem_orthogonalGroup hA)).measurePreserving.comp
      (orthogonalLinearIsometryEquiv (diagonal_sign_mem_orthogonalGroup _
        fun i ↦ by cases s i <;> simp)).measurePreserving
  have hsub : absFeedforwardLayer A B b ⁻¹' N ⊆
      (leakyReluRegularSet B b)ᶜ ∪ ⋃ s : Fin m → Bool, (gSign s ∘ fB) ⁻¹' N := fun y hy ↦ by
    by_cases hyW : y ∈ leakyReluRegularSet B b
    · right; let s₀ : Fin m → Bool := fun i ↦ decide (0 < (B.toEuclideanLin y + b) i)
      refine mem_iUnion.mpr ⟨s₀, ?_⟩
      have heq : (gSign s₀ ∘ fB) y = absFeedforwardLayer A B b y := by
        rw [Function.comp_apply, absFeedforwardLayer_apply]; dsimp only [gSign, fB]
        congr 1; ext i; rw [diagonal_toEuclideanLin_apply, entrywiseMap_apply]
        rcases lt_or_gt_of_ne (mem_leakyReluRegularSet_iff.mp hyW i) with hneg | hpos
        · have hs₀ : s₀ i ≠ true := by
            dsimp [s₀]; exact decide_eq_false hneg.not_gt ▸ Bool.false_ne_true
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs₀, abs_of_neg hneg, neg_one_mul]
        · have hs₀ : s₀ i = true := by dsimp [s₀]; exact decide_eq_true hpos
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hs₀ h, abs_of_pos hpos, one_mul]
      change (gSign s₀ ∘ fB) y ∈ N; rwa [heq]
    · exact Or.inl hyW
  exact measure_mono_null hsub (measure_union_null (volume_compl_leakyReluRegularSet_eq_zero hB b)
    (measure_iUnion_null fun s ↦ ((hgSign_mp s).comp hfB_mp).quasiMeasurePreserving.preimage_null
      hN))

/-- For any `U : Matrix (Fin n) (Fin m) ℝ` with orthonormal columns, `Uᵀ.toEuclideanLin` is
quasi-measure-preserving with respect to Lebesgue measure. -/
theorem quasiMeasurePreserving_transpose_toEuclideanLin {n m : ℕ}
    {U : Matrix (Fin n) (Fin m) ℝ} (hU : U.IsOrthonormalCols) :
    QuasiMeasurePreserving Uᵀ.toEuclideanLin volume volume := by
  have hm : m ≤ n := by
    have hle : U.rank ≤ n := by simpa using Matrix.rank_le_card_height U
    simpa [hU.rank_eq_card] using hle
  obtain ⟨U_perp, _, _, hsum⟩ := Matrix.exists_isOrthonormalCols_compl hU
  let Q : Mat n := Matrix.of fun i j ↦
    if hj : j.val < m then U i ⟨j.val, hj⟩ else U_perp i ⟨j.val - m, by omega⟩
  have hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]; ext i k
    rw [Matrix.mul_apply, ← hsum, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j.val < m)]
    congr 1
    · refine Finset.sum_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun r _ ↦ ⟨Fin.castLE hm r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩, rfl⟩)
        fun j hj ↦ by have hjlt := (Finset.mem_filter.mp hj).2; simp [Q, hjlt]
    · refine Finset.sum_bij
        (fun j hj ↦ ⟨j.val - m, by have := (Finset.mem_filter.mp hj).2; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by
          have := (Finset.mem_filter.mp hj₁).2; have := (Finset.mem_filter.mp hj₂).2
          have := Fin.mk.inj h; exact Fin.ext (by omega))
        (fun s _ ↦ ⟨⟨s.val + m, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
        fun j hj ↦ by have hjge := (Finset.mem_filter.mp hj).2; simp [Q, hjge]
  let p : Fin n → Prop := fun i ↦ i.val < m
  let eSub : {i : Fin n // p i} ≃ Fin m :=
    ⟨fun i ↦ ⟨i.1.val, i.2⟩, fun r ↦ ⟨Fin.castLE hm r, r.isLt⟩,
      fun _ ↦ Subtype.ext (Fin.ext rfl), fun _ ↦ Fin.ext rfl⟩
  have hQT := (orthogonalLinearIsometryEquiv
    (transpose_mem_orthogonalGroup hQ)).measurePreserving.quasiMeasurePreserving
  have hsub :=
    (volume_preserving_piEquivPiSubtypeProd (fun _ : Fin n ↦ ℝ) p).quasiMeasurePreserving
  have hproj := ((PiLp.volume_preserving_toLp (Fin m)).quasiMeasurePreserving.comp
    ((volume_measurePreserving_piCongrLeft (fun _ : Fin m ↦ ℝ) eSub).quasiMeasurePreserving.comp
      (Measure.quasiMeasurePreserving_fst.comp
        (hsub.comp (PiLp.volume_preserving_ofLp (Fin n)).quasiMeasurePreserving)))).comp hQT
  refine hproj.congr (Eventually.of_forall fun x ↦ ?_)
  ext r; simp only [Function.comp_apply, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply,
    eSub]
  change ∑ i : Fin n, Q i (Fin.castLE hm r) * x i = ∑ i : Fin n, U i r * x i
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Q]

/-- Every Lipschitz map `G : Euc m → Euc m` whose Jacobian matrix is orthogonal almost everywhere
is quasi-measure-preserving with respect to Lebesgue measure (Lusin's condition $N^{-1}$), via the
Lipschitz area formula with multiplicity. -/
theorem quasiMeasurePreserving_of_lipschitzWith_ae_jacobianMatrix_orthogonal {m : ℕ}
    {G : Euc m → Euc m} {K : ℝ≥0} (hK : LipschitzWith K G)
    (hOrth : ∀ᵐ y : Euc m, EuclideanSpace.jacobianMatrix G y ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    QuasiMeasurePreserving G volume volume := by
  have hmeas : Measurable G := hK.continuous.measurable
  refine ⟨hmeas.aemeasurable, Measure.AbsolutelyContinuous.mk fun N hNm hN ↦ ?_⟩
  rw [Measure.map_apply hmeas hNm]
  let s : Set (Euc m) := G ⁻¹' N
  have hs : MeasurableSet s := hNm.preimage hmeas
  have hlhs : ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ G x).normDet = volume s := by
    have hae : ∀ᵐ x ∂(volume.restrict s),
        ENNReal.ofReal (fderiv ℝ G x).normDet = 1 := by
      filter_upwards [ae_restrict_of_ae hOrth] with x hx
      have hlin : (fderiv ℝ G x).toLinearMap =
          (orthogonalLinearIsometryEquiv hx).toLinearIsometry.toLinearMap := by
        ext v i
        exact (congrArg (fun z : Euc m ↦ z i)
          (EuclideanSpace.toEuclideanLin_jacobianMatrix G x v)).symm
      change ENNReal.ofReal (fderiv ℝ G x).toLinearMap.normDet = 1
      rw [hlin, LinearIsometry.normDet_eq_one, ENNReal.ofReal_one]
    rw [lintegral_congr_ae hae, setLIntegral_one]
  rw [← hlhs, hK.lintegral_normDet_fderiv_eq_lintegral_encard hs.nullMeasurableSet,
    InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hN] with y hy
  have hemp : s ∩ G ⁻¹' {y} = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false,
      not_and, s]
    rintro hxN rfl
    exact hy hxN
  simp [hemp]

/-- General Approach 2 theorem: if `1 ≤ m`, `U.IsOrthonormalCols`, and every layer `Gs ℓ` is
Lipschitz and almost everywhere has an orthogonal Jacobian, `splitOrthogonalLayer U` satisfies
persistent subspace orthogonality on `Set.univ`. -/
theorem hasPersistentSubspaceOrthogonalityOn_splitOrthogonalNetwork {n m L : ℕ} (hm : 1 ≤ m)
    {U : Matrix (Fin n) (Fin m) ℝ} (hU : U.IsOrthonormalCols) {Gs : Fin L → Euc m → Euc m}
    (hLip : ∀ ℓ : Fin L, ∃ K : ℝ≥0, LipschitzWith K (Gs ℓ))
    (hOrth : ∀ ℓ : Fin L, ∀ᵐ y : Euc m,
      EuclideanSpace.jacobianMatrix (Gs ℓ) y ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    HasPersistentSubspaceOrthogonalityOn (fun ℓ ↦ splitOrthogonalLayer U (Gs ℓ)) Set.univ := by
  have hQmp : ∀ ℓ : Fin L, QuasiMeasurePreserving (Gs ℓ) volume volume := fun ℓ ↦ by
    obtain ⟨K, hK⟩ := hLip ℓ
    exact quasiMeasurePreserving_of_lipschitzWith_ae_jacobianMatrix_orthogonal hK (hOrth ℓ)
  let Fs : Fin L → Euc n → Euc n := fun ℓ ↦ splitOrthogonalLayer U (Gs ℓ)
  let Vc : Submodule ℝ (Euc n) := LinearMap.range U.toEuclideanLin
  have hFsLip : ∀ ℓ : Fin L, ∃ K : ℝ≥0, LipschitzWith K (Fs ℓ) := fun ℓ ↦ by
    obtain ⟨K, hK⟩ := hLip ℓ; refine ⟨1 * (K * 1), ?_⟩; dsimp only [Fs]
    rw [splitOrthogonalLayer_def]
    exact (lipschitzWith_toEuclideanLin hU).comp
      (hK.comp (lipschitzWith_transpose_toEuclideanLin hU))
  have hred : ∀ j : Fin (L + 1), ∃ g : Euc m → Euc m,
      (∀ x : Euc n, Uᵀ.toEuclideanLin (layerIter Fs x j) = g (Uᵀ.toEuclideanLin x)) ∧
      QuasiMeasurePreserving g volume volume := fun j ↦ by
    induction j using Fin.induction with
    | zero => exact ⟨id, fun _ ↦ by simp, QuasiMeasurePreserving.id volume⟩
    | succ k ih =>
      obtain ⟨g, hg, hgqmp⟩ := ih; refine ⟨Gs k ∘ g, fun x ↦ ?_, (hQmp k).comp hgqmp⟩
      rw [layerIter_succ]
      change Uᵀ.toEuclideanLin
        (U.toEuclideanLin (Gs k (Uᵀ.toEuclideanLin (layerIter Fs x k.castSucc)))) =
        Gs k (g (Uᵀ.toEuclideanLin x))
      rw [← mul_toEuclideanLin_apply, Matrix.isOrthonormalCols_iff.mp hU,
        one_toEuclideanLin_apply, hg x]
  have hae : ∀ ℓ : Fin L, ∀ᵐ x : Euc n,
      DifferentiableAt ℝ (Fs ℓ) (layerIter Fs x ℓ.castSucc) ∧ Vc ≠ ⊥ ∧
      (∀ v ∈ Vc, fderiv ℝ (Fs ℓ) (layerIter Fs x ℓ.castSucc) v ∈ Vc) ∧
      (∀ v ∈ Vc, ‖fderiv ℝ (Fs ℓ) (layerIter Fs x ℓ.castSucc) v‖ = ‖v‖) := fun ℓ ↦ by
    obtain ⟨g, hg, hgqmp⟩ := hred ℓ.castSucc; obtain ⟨K, hK⟩ := hLip ℓ
    filter_upwards [(hgqmp.comp (quasiMeasurePreserving_transpose_toEuclideanLin hU)).ae
      ((hK.ae_differentiableAt (μ := volume)).and (hOrth ℓ))] with x ⟨hdiff, hJ⟩
    simp only [Function.comp_apply, ← hg x] at hdiff hJ
    exact fderiv_splitOrthogonalLayer_isometric_on_range hm hU hdiff hJ
  refine hasPersistentSubspaceOrthogonalityOn_iff.mpr ⟨hFsLip, fun _ _ ↦ Vc, fun ℓ ↦ ?_, ?_⟩
  · rw [Measure.restrict_univ]; exact (hae ℓ).mono fun _ h ↦ ⟨h.1, h.2.1, h.2.2.2⟩
  · rw [Measure.restrict_univ]; filter_upwards [ae_all_iff.mpr hae] with x hx
    have hinv : ∀ j : Fin (L + 1), ∀ v ∈ Vc, layerJacobianProd Fs x j v ∈ Vc := fun j v hv ↦ by
      induction j using Fin.induction with
      | zero => simpa using hv
      | succ k ih =>
        rw [layerJacobianProd_succ, ContinuousLinearMap.comp_apply]; exact (hx k).2.2.1 _ ih
    have hle : Vc ≤ pulledBackSubspace Fs (fun _ ↦ Vc) x := fun v hv ↦ by
      rw [mem_pulledBackSubspace_iff]; intro ℓ
      rw [prefixJacobianCLM_apply]; exact hinv ℓ.castSucc v hv
    exact fun hbot ↦ (norm_mul_transpose_toEuclideanLin_eq_on_range hm hU).1
      (le_bot_iff.mp (hle.trans_eq hbot))

/-- Concrete Approach 2 instantiation: any `L`-layer split-orthogonal network with
`absFeedforwardLayer` satisfies PSO on `Set.univ`. -/
theorem hasPersistentSubspaceOrthogonalityOn_splitAbsNetwork {n m L : ℕ} (hm : 1 ≤ m)
    {U : Matrix (Fin n) (Fin m) ℝ} (hU : U.IsOrthonormalCols) (As Bs : Fin L → Mat m)
    (hAs : ∀ ℓ, As ℓ ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hBs : ∀ ℓ, Bs ℓ ∈ Matrix.orthogonalGroup (Fin m) ℝ) (bs : Fin L → Euc m) :
    HasPersistentSubspaceOrthogonalityOn
      (fun ℓ ↦ splitOrthogonalLayer U (absFeedforwardLayer (As ℓ) (Bs ℓ) (bs ℓ))) Set.univ :=
  hasPersistentSubspaceOrthogonalityOn_splitOrthogonalNetwork hm hU
    (fun ℓ ↦ ⟨1, lipschitzWith_one_absFeedforwardLayer (hAs ℓ) (hBs ℓ) (bs ℓ)⟩)
    (fun ℓ ↦ ae_jacobianMatrix_absFeedforwardLayer_mem_orthogonalGroup (hAs ℓ) (hBs ℓ) (bs ℓ))

/-- Coordinate embedding `U = [I_m; 0]` of `ℝᵐ` into the first `m` coordinates of `ℝⁿ`. -/
def coordBlockEmbed (n m : ℕ) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ if i.val = j.val then 1 else 0

private lemma sum_coordBlockEmbed_mul {n m : ℕ} (i : Fin n) (f : Fin m → ℝ) :
    ∑ j : Fin m, coordBlockEmbed n m i j * f j = if hi : i.val < m then f ⟨i.val, hi⟩ else 0 := by
  dsimp [coordBlockEmbed]; split_ifs with hi
  · rw [Finset.sum_eq_single ⟨i.val, hi⟩
      (fun j _ hj ↦ by simp [show i.val ≠ j.val from fun h ↦ hj (Fin.ext h.symm)])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  · exact Finset.sum_eq_zero fun j _ ↦ by
      simp [show i.val ≠ j.val from fun h ↦ hi (h ▸ j.isLt)]

/-- When `m ≤ n`, `coordBlockEmbed n m` has orthonormal columns. -/
theorem coordBlockEmbed_isOrthonormalCols {n m : ℕ} (hm : m ≤ n) :
    (coordBlockEmbed n m).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]; ext j k; rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (Fin.castLE hm j)
    (fun i _ hi ↦ by simp [coordBlockEmbed, show i.val ≠ j.val from fun h ↦ hi (Fin.ext h)])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  dsimp [coordBlockEmbed]; by_cases hjk : j = k
  · subst hjk; simp
  · simp [hjk, show j.val ≠ k.val from fun h ↦ hjk (Fin.ext h)]

/-- Zero-padded `n × n` block matrix placing `M : Mat m` in the top-left `m × m` block. -/
def blockPad {n m : ℕ} (M : Mat m) : Mat n :=
  Matrix.of fun i j ↦
    if hi : i.val < m then if hj : j.val < m then M ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0

theorem blockPad_def {n m : ℕ} (M : Mat m) : blockPad (n := n) M = Matrix.of fun i j ↦
    if hi : i.val < m then if hj : j.val < m then M ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0 := by
  rfl

@[simp, grind =] theorem blockPad_apply {n m : ℕ} (M : Mat m) (i j : Fin n) :
    blockPad M i j =
      if hi : i.val < m then if hj : j.val < m then M ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0 := by
  rfl

/-- Zero-padded vector placing `b : Euc m` in the first `m` coordinates of `Euc n`. -/
noncomputable def vecPad {n m : ℕ} (b : Euc m) : Euc n :=
  WithLp.toLp 2 fun i : Fin n ↦ if hi : i.val < m then b ⟨i.val, hi⟩ else 0

theorem vecPad_def {n m : ℕ} (b : Euc m) : vecPad (n := n) b =
    WithLp.toLp 2 fun i : Fin n ↦ if hi : i.val < m then b ⟨i.val, hi⟩ else 0 := by rfl

@[simp, grind =] theorem vecPad_apply {n m : ℕ} (b : Euc m) (i : Fin n) :
    vecPad b i = if hi : i.val < m then b ⟨i.val, hi⟩ else 0 := by rfl

private lemma coordBlockEmbed_apply {n m : ℕ} (y : Euc m) (i : Fin n) :
    (coordBlockEmbed n m).toEuclideanLin y i = if hi : i.val < m then y ⟨i.val, hi⟩ else 0 :=
  sum_coordBlockEmbed_mul i fun j ↦ y j

private lemma blockPad_eq_mul_embed {n m : ℕ} (M : Mat m) :
    blockPad (n := n) M = coordBlockEmbed n m * M * (coordBlockEmbed n m)ᵀ := by
  ext i j; rw [Matrix.mul_apply, blockPad_apply]
  have h1 : ∀ s : Fin m, (coordBlockEmbed n m * M) i s =
      if hi : i.val < m then M ⟨i.val, hi⟩ s else 0 := fun s ↦ by
    rw [Matrix.mul_apply]; exact sum_coordBlockEmbed_mul i fun r ↦ M r s
  by_cases hi : i.val < m
  · simp only [h1, hi, ↓reduceDIte, Matrix.transpose_apply, mul_comm (M ⟨i.val, hi⟩ _)]
    exact (sum_coordBlockEmbed_mul j fun s ↦ M ⟨i.val, hi⟩ s).symm
  · simp [h1, hi]

/-- Block-matrix representation of
`splitOrthogonalLayer (coordBlockEmbed n m) (absFeedforwardLayer A B b)`. -/
theorem splitOrthogonalLayer_coordBlockEmbed_abs {n m : ℕ} (hm : m ≤ n)
    (A B : Mat m) (b : Euc m) (x : Euc n) :
    splitOrthogonalLayer (coordBlockEmbed n m) (absFeedforwardLayer A B b) x =
      (blockPad Aᵀ).toEuclideanLin
        (entrywiseMap abs ((blockPad B).toEuclideanLin x + vecPad b)) := by
  have hU := coordBlockEmbed_isOrthonormalCols hm
  have hvp : vecPad (n := n) b = (coordBlockEmbed n m).toEuclideanLin b := by
    ext i; rw [coordBlockEmbed_apply]; rfl
  rw [blockPad_eq_mul_embed Aᵀ, blockPad_eq_mul_embed B, hvp, splitOrthogonalLayer_apply,
    absFeedforwardLayer_apply, mul_toEuclideanLin_apply, mul_toEuclideanLin_apply,
    mul_toEuclideanLin_apply, mul_toEuclideanLin_apply, ← map_add]
  congr 1; congr 1
  have hent : entrywiseMap abs ((coordBlockEmbed n m).toEuclideanLin
      (B.toEuclideanLin ((coordBlockEmbed n m)ᵀ.toEuclideanLin x) + b)) =
      (coordBlockEmbed n m).toEuclideanLin
        (entrywiseMap abs (B.toEuclideanLin ((coordBlockEmbed n m)ᵀ.toEuclideanLin x) + b)) := by
    ext i; rw [entrywiseMap_apply, coordBlockEmbed_apply, coordBlockEmbed_apply]
    split_ifs with hi
    · rw [entrywiseMap_apply]
    · exact abs_zero
  rw [hent, ← mul_toEuclideanLin_apply (coordBlockEmbed n m)ᵀ (coordBlockEmbed n m),
    Matrix.isOrthonormalCols_iff.mp hU, one_toEuclideanLin_apply]

/-- 1D specialization (`k = n - 1`, `m = 1`): `coordBlockEmbed n 1` gives a 1-dimensional
persistent isometric subspace across arbitrary depth `L`. -/
theorem hasPersistentSubspaceOrthogonalityOn_splitAbsNetwork_oneDim {n L : ℕ} (hn : 1 ≤ n)
    (As Bs : Fin L → Mat 1) (hAs : ∀ ℓ, As ℓ ∈ Matrix.orthogonalGroup (Fin 1) ℝ)
    (hBs : ∀ ℓ, Bs ℓ ∈ Matrix.orthogonalGroup (Fin 1) ℝ) (bs : Fin L → Euc 1) :
    Module.finrank ℝ (LinearMap.range (coordBlockEmbed n 1).toEuclideanLin) = 1 ∧
      HasPersistentSubspaceOrthogonalityOn
        (fun ℓ ↦ splitOrthogonalLayer (coordBlockEmbed n 1)
          (absFeedforwardLayer (As ℓ) (Bs ℓ) (bs ℓ))) Set.univ := by
  have hU := coordBlockEmbed_isOrthonormalCols hn
  refine ⟨?_, hasPersistentSubspaceOrthogonalityOn_splitAbsNetwork le_rfl hU As Bs hAs hBs bs⟩
  rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, hU.rank_eq_card, Fintype.card_fin]

/-- Any `splitOrthogonalLayer U G` with `U.IsOrthonormalCols` and `1`-Lipschitz `G` is
`1`-Lipschitz. -/
theorem lipschitzWith_one_splitOrthogonalLayer {n m : ℕ} {U : Matrix (Fin n) (Fin m) ℝ}
    (hU : U.IsOrthonormalCols) {G : Euc m → Euc m} (hG : LipschitzWith 1 G) :
    LipschitzWith 1 (splitOrthogonalLayer U G) := by
  have h := (lipschitzWith_toEuclideanLin hU).comp
    (hG.comp (lipschitzWith_transpose_toEuclideanLin hU))
  rw [mul_one, mul_one] at h; rw [splitOrthogonalLayer_def]; exact h

/-- Every `splitOrthogonalLayer U (absFeedforwardLayer A B b)` with `U.IsOrthonormalCols` and
`A, B ∈ O(m)` is `1`-Lipschitz on `ℝⁿ`. -/
theorem lipschitzWith_one_splitAbsLayer {n m : ℕ} {U : Matrix (Fin n) (Fin m) ℝ}
    (hU : U.IsOrthonormalCols) {A B : Mat m}
    (hA : A ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hB : B ∈ Matrix.orthogonalGroup (Fin m) ℝ) (b : Euc m) :
    LipschitzWith 1 (splitOrthogonalLayer U (absFeedforwardLayer A B b)) :=
  lipschitzWith_one_splitOrthogonalLayer hU (lipschitzWith_one_absFeedforwardLayer hA hB b)

/-- Any `1`-Lipschitz map `F : ℝⁿ → ℝⁿ` satisfies
`(EuclideanSpace.jacobianMatrix F x).spectralNorm ≤ 1` at every point `x`. -/
theorem spectralNorm_jacobianMatrix_le_one_of_lipschitzWith_one {n : ℕ} {F : Euc n → Euc n}
    (hLip : LipschitzWith 1 F) (x : Euc n) :
    (EuclideanSpace.jacobianMatrix F x).spectralNorm ≤ 1 := by
  rw [spectralNorm_jacobianMatrix]
  exact (norm_fderiv_le_of_lipschitz ℝ hLip).trans_eq NNReal.coe_one

end Papers.arxiv_2508_02882
