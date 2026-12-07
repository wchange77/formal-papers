module

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Papers.arxiv_1606_03641.Defs

/-!
# Isospectral Weighted Graph Laplacians via Similarity and Permutation Transformations

This module formalizes isospectrality of weighted graph Laplacians, the forward
spectrum-to-connectivity implication from Section 1, orthogonal similarity invariance and its
structural limitations from Section 3.1, permutation similarity as a sharp sufficient condition,
and the concrete four-agent isospectral family from Section 3.2 of Rajdeep Dutta and Daniel Pack,
*"Role of Iso-connectivity Topologies in Multi-agent Interactions"* (`arXiv:1606.03641v1`).

## Main declarations

- **Isospectrality and Section 1 forward implication**: `AreIsospectralLap`,
  `areIsospectralLap_def`, `areIsospectralLap_iff_ascLapSpectrum`,
  `areIsospectralLap_iff_charpoly`, `AreIsospectralLap.refl`,
  `AreIsospectralLap.symm`, `AreIsospectralLap.trans`,
  `algebraicConnectivity_eq_of_areIsospectralLap`.
- **Orthogonal similarity invariance**: `isSymm_orthConj`,
  `isHermitian_orthConj`, `charpoly_orthConj`,
  `posSemidef_orthConj`, `eigenvalues₀_orthConj`,
  `orthConj_mulVec_one`, `areIsospectralLap_of_orth_conj`,
  `algebraicConnectivity_eq_of_orth_conj`.
- **Permutation similarity repair**: `permConjWeight`,
  `permConjWeight_def`, `permConjWeight_apply`,
  `permConjWeight_symm`, `isGraphWeight_permConjWeight`,
  `connected_supportGraph_permConjWeight_iff`,
  `permMatrix_transpose_mul_self`, `permMatrix_mul_transpose`,
  `permMatrix_mulVec_one`, `one_vecMul_permMatrix`,
  `permConj_lapMatrix`, `areIsospectralLap_permConjWeight`,
  `algebraicConnectivity_permConjWeight`.
- **Section 3.2 four-agent isospectral example**: `section32Weight₁`,
  `section32Weight₁_def`, `section32Weight₂`,
  `section32Weight₂_def`, `section32Weight₃`,
  `section32Weight₃_def`, `section32Perm₁`,
  `section32Perm₂`, `section32J₁`, `section32J₁_def`,
  `section32J₂`, `section32J₂_def`,
  `lapMatrix_section32Weight₁_eq`, `section32J₁_eq`,
  `lapMatrix_section32Weight₂_eq`, `section32J₂_eq`,
  `lapMatrix_section32Weight₃_eq`, `section32J₁_conj_lapMatrix`,
  `section32J₂_conj_lapMatrix`, `charpoly_lapMatrix_section32Weight₁`,
  `ascLapSpectrum_section32Weight₁`,
  `algebraicConnectivity_section32Weight₁`,
  `connected_supportGraph_section32Weight₁`.
- **Section 3.1 counterexamples**: `starK13Weight`,
  `householderStarQ`, `householderStar_charpoly`,
  `householderStar_isSymm`, `householderStar_mulVec_one`,
  `householderStar_posSemidef`, `householderStar_entry_one_three`,
  `householderStar_not_exists_lapMatrix`, `negSection32J₁`,
  `negSection32J₁_def`, `negSection32J₁_transpose_mul_self`,
  `negSection32J₁_mul_transpose`, `negSection32J₁_ne_one`,
  `negSection32J₁_conj_lapMatrix`, `negSection32J₁_mulVec_one`,
  `one_vecMul_negSection32J₁`, `negSection32J₁_row_sum`,
  `negSection32J₁_col_sum`.

## Source correspondence

Corresponds to `sijdm_rd.tex` (`arXiv:1606.03641v1`):
- Section 1, line 61: `AreIsospectralLap`,
  `areIsospectralLap_iff_charpoly`,
  `algebraicConnectivity_eq_of_areIsospectralLap`.
- Theorem 3.1 (Section 3.1, lines 145–167; Eqs. (5)–(9)): `isSymm_orthConj`,
  `isHermitian_orthConj`, `charpoly_orthConj`,
  `posSemidef_orthConj`, `eigenvalues₀_orthConj`,
  `orthConj_mulVec_one`, `areIsospectralLap_of_orth_conj`,
  `algebraicConnectivity_eq_of_orth_conj`, and the Section 3.1 counterexamples.
- Section 3.2 (lines 171–230; Eqs. (10)–(14), Figure 1): permutation similarity repair
  (`permConjWeight`, `permConj_lapMatrix`) and the four-agent family (`section32Weight₁`,
  `section32Weight₂`, `section32Weight₃`,
  `section32J₁`, `section32J₂`, and spectral computations).

## Formalization notes

- In `sijdm_rd.tex` Theorem 3.1 (lines 145–147, `arXiv:1606.03641v1`), Section 3.1 states that
  applying $L_2 = Q^\top L_1 Q$ with an orthogonal matrix $Q$ satisfying $Q \mathbf{1} = \mathbf{1}$
  to a graph Laplacian $L_1$ generates an isospectral graph Laplacian $L_2$. While $L_2$ is
  symmetric positive semidefinite with $L_2 \mathbf{1} = \mathbf{0}$ and the same characteristic
  polynomial as $L_1$, it can acquire strictly positive off-diagonal entries
  (`starK13Weight`, `householderStarQ`, and
  `householderStar_not_exists_lapMatrix`).
- In `sijdm_rd.tex` line 167 (`arXiv:1606.03641v1`), the concluding claim of Section 3.1 asserts
  that obtaining a distinct isospectral graph Laplacian $L_2 = Q^\top L_1 Q$ from a base Laplacian
  $L_1$ requires the real orthogonal matrix $Q \neq I$ to have every row sum or column sum equal
  to $1$. Taking $Q = -J_1$ from Section 3.2 satisfies $Q^\top Q = Q Q^\top = I$, $Q \neq I$,
  and $Q^\top L_1 Q = L_2 \neq L_1$ while every row sum and column sum of $Q$ equals $-1$
  (`negSection32J₁_conj_lapMatrix`, `negSection32J₁_row_sum`, and
  `negSection32J₁_col_sum`). Permutation matrices supply the sharp sufficient class
  (`permConj_lapMatrix`).
-/

@[expose] public section

open scoped Matrix InnerProductSpace Polynomial

namespace Papers.arxiv_1606_03641

open WeightedGraph

/-! ### 1. Isospectrality and Orthogonal Similarity Invariance -/

section IsospectralLap

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Two symmetric weighted graphs on a finite vertex set `V` have isospectral Laplacians if their
ascending Laplacian spectra `ascLapSpectrum` coincide. -/
def AreIsospectralLap (w₁ w₂ : V → V → ℝ)
    (hw₁ : ∀ i j, w₁ i j = w₁ j i) (hw₂ : ∀ i j, w₂ i j = w₂ j i) : Prop :=
  ascLapSpectrum w₁ hw₁ = ascLapSpectrum w₂ hw₂

/-- Definitional unfolding of `AreIsospectralLap`. -/
lemma areIsospectralLap_def (w₁ w₂ : V → V → ℝ)
    (hw₁ : ∀ i j, w₁ i j = w₁ j i) (hw₂ : ∀ i j, w₂ i j = w₂ j i) :
    AreIsospectralLap w₁ w₂ hw₁ hw₂ = (ascLapSpectrum w₁ hw₁ = ascLapSpectrum w₂ hw₂) := rfl

/-- Two symmetric weighted graphs are Laplacian-isospectral if and only if their ascending
Laplacian spectra `ascLapSpectrum` coincide. -/
theorem areIsospectralLap_iff_ascLapSpectrum (w₁ w₂ : V → V → ℝ)
    (hw₁ : ∀ i j, w₁ i j = w₁ j i) (hw₂ : ∀ i j, w₂ i j = w₂ j i) :
    AreIsospectralLap w₁ w₂ hw₁ hw₂ ↔ ascLapSpectrum w₁ hw₁ = ascLapSpectrum w₂ hw₂ :=
  Iff.rfl

/-- Reflexivity of `AreIsospectralLap`. -/
theorem AreIsospectralLap.refl (w : V → V → ℝ) (hw : ∀ i j, w i j = w j i) :
    AreIsospectralLap w w hw hw := rfl

/-- Symmetry of `AreIsospectralLap`. -/
@[symm] theorem AreIsospectralLap.symm {w₁ w₂ : V → V → ℝ}
    {hw₁ : ∀ i j, w₁ i j = w₁ j i} {hw₂ : ∀ i j, w₂ i j = w₂ j i}
    (h : AreIsospectralLap w₁ w₂ hw₁ hw₂) : AreIsospectralLap w₂ w₁ hw₂ hw₁ :=
  Eq.symm h

/-- Transitivity of `AreIsospectralLap`. -/
@[trans] theorem AreIsospectralLap.trans {w₁ w₂ w₃ : V → V → ℝ}
    {hw₁ : ∀ i j, w₁ i j = w₁ j i} {hw₂ : ∀ i j, w₂ i j = w₂ j i}
    {hw₃ : ∀ i j, w₃ i j = w₃ j i}
    (h₁₂ : AreIsospectralLap w₁ w₂ hw₁ hw₂) (h₂₃ : AreIsospectralLap w₂ w₃ hw₂ hw₃) :
    AreIsospectralLap w₁ w₃ hw₁ hw₃ :=
  Eq.trans h₁₂ h₂₃

/-- Two symmetric weighted graphs have isospectral Laplacians if and only if their Laplacian
characteristic polynomials coincide. -/
@[simp, grind =] theorem areIsospectralLap_iff_charpoly (w₁ w₂ : V → V → ℝ)
    (hw₁ : ∀ i j, w₁ i j = w₁ j i) (hw₂ : ∀ i j, w₂ i j = w₂ j i) :
    AreIsospectralLap w₁ w₂ hw₁ hw₂ ↔ (lapMatrix w₁).charpoly = (lapMatrix w₂).charpoly := by
  let hH₁ := isHermitian_lapMatrix w₁ hw₁
  let hH₂ := isHermitian_lapMatrix w₂ hw₂
  constructor
  · intro h
    rw [← Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff hH₁ hH₂]
    ext v
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    have h₁ : hH₁.eigenvalues v = ascLapSpectrum w₁ hw₁ (e.symm v).rev := by
      rw [ascLapSpectrum_apply, Fin.rev_rev]
      rfl
    have h₂ : hH₂.eigenvalues v = ascLapSpectrum w₂ hw₂ (e.symm v).rev := by
      rw [ascLapSpectrum_apply, Fin.rev_rev]
      rfl
    rw [h₁, h₂, (areIsospectralLap_iff_ascLapSpectrum w₁ w₂ hw₁ hw₂).mp h]
  · intro hchar
    have heig₀ : hH₁.eigenvalues₀ = hH₂.eigenvalues₀ := by
      rw [← List.ofFn_inj, ← Matrix.IsHermitian.sort_roots_charpoly_eq_eigenvalues₀,
        ← Matrix.IsHermitian.sort_roots_charpoly_eq_eigenvalues₀, hchar]
    rw [areIsospectralLap_iff_ascLapSpectrum]
    ext k
    rw [ascLapSpectrum_apply, ascLapSpectrum_apply]
    exact congr_fun heig₀ k.rev

/-- Isospectral symmetric weighted graph Laplacians have identical algebraic connectivity. -/
theorem algebraicConnectivity_eq_of_areIsospectralLap {w₁ w₂ : V → V → ℝ}
    {hw₁ : ∀ i j, w₁ i j = w₁ j i} {hw₂ : ∀ i j, w₂ i j = w₂ j i}
    (h : AreIsospectralLap w₁ w₂ hw₁ hw₂) (hcard : 2 ≤ Fintype.card V) :
    algebraicConnectivity w₁ hw₁ hcard = algebraicConnectivity w₂ hw₂ hcard := by
  rw [algebraicConnectivity_eq_ascLapSpectrum_one, algebraicConnectivity_eq_ascLapSpectrum_one,
    (areIsospectralLap_iff_ascLapSpectrum w₁ w₂ hw₁ hw₂).mp h]

end IsospectralLap

section OrthogonalSimilarity

variable {V : Type*} [Fintype V]

/-- Congruence `Qᵀ * L * Q` preserves symmetry of a real square matrix `L`. -/
theorem isSymm_orthConj {L Q : Matrix V V ℝ} (hL : L.IsSymm) : (Qᵀ * L * Q).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hL.eq, Matrix.mul_assoc]

/-- Congruence `Qᵀ * L * Q` preserves the Hermitian property of a real square matrix `L`. -/
theorem isHermitian_orthConj {L Q : Matrix V V ℝ} (hL : L.IsHermitian) :
    (Qᵀ * L * Q).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm] at hL ⊢
  exact isSymm_orthConj hL

/-- Congruence `Qᵀ * L * Q` preserves positive semidefiniteness of a real square matrix `L`. -/
theorem posSemidef_orthConj {L Q : Matrix V V ℝ} (hL : L.PosSemidef) :
    (Qᵀ * L * Q).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hL.conjTranspose_mul_mul_same Q

/-- If `L *ᵥ 1 = 0` and `Q *ᵥ 1 = 1`, then `(Qᵀ * L * Q) *ᵥ 1 = 0`. -/
theorem orthConj_mulVec_one {L Q : Matrix V V ℝ}
    (hL1 : L *ᵥ (1 : V → ℝ) = 0) (hQ1 : Q *ᵥ (1 : V → ℝ) = 1) :
    (Qᵀ * L * Q) *ᵥ (1 : V → ℝ) = 0 := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQ1, hL1, Matrix.mulVec_zero]

variable [DecidableEq V]

/-- Orthogonal conjugation `Qᵀ * L * Q` with `Qᵀ * Q = 1` preserves the characteristic polynomial
of `L`. -/
theorem charpoly_orthConj {L Q : Matrix V V ℝ} (hQ : Qᵀ * Q = 1) :
    (Qᵀ * L * Q).charpoly = L.charpoly := by
  have hQQ : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hQQ, Matrix.one_mul]

/-- Orthogonal conjugation `Qᵀ * L * Q` with `Qᵀ * Q = 1` preserves the sorted eigenvalue tuple
`eigenvalues₀` of a real Hermitian matrix `L`. -/
theorem eigenvalues₀_orthConj {L Q : Matrix V V ℝ}
    (hQLQ : (Qᵀ * L * Q).IsHermitian) (hL : L.IsHermitian) (hQ : Qᵀ * Q = 1) :
    hQLQ.eigenvalues₀ = hL.eigenvalues₀ := by
  rw [← List.ofFn_inj, ← Matrix.IsHermitian.sort_roots_charpoly_eq_eigenvalues₀,
    ← Matrix.IsHermitian.sort_roots_charpoly_eq_eigenvalues₀, charpoly_orthConj hQ]

/-- If two symmetric graph Laplacians are orthogonally conjugate via `Qᵀ * lapMatrix w₁ * Q =
lapMatrix w₂` with `Qᵀ * Q = 1`, then `w₁` and `w₂` have isospectral Laplacians. -/
theorem areIsospectralLap_of_orth_conj {w₁ w₂ : V → V → ℝ}
    (hw₁ : ∀ i j, w₁ i j = w₁ j i) (hw₂ : ∀ i j, w₂ i j = w₂ j i) {Q : Matrix V V ℝ}
    (hQ : Qᵀ * Q = 1) (hconj : Qᵀ * lapMatrix w₁ * Q = lapMatrix w₂) :
    AreIsospectralLap w₁ w₂ hw₁ hw₂ := by
  rw [areIsospectralLap_iff_charpoly, ← hconj, charpoly_orthConj hQ]

/-- If two symmetric graph Laplacians are orthogonally conjugate via `Qᵀ * lapMatrix w₁ * Q =
lapMatrix w₂` with `Qᵀ * Q = 1`, then their algebraic connectivities agree. -/
theorem algebraicConnectivity_eq_of_orth_conj {w₁ w₂ : V → V → ℝ}
    (hw₁ : ∀ i j, w₁ i j = w₁ j i) (hw₂ : ∀ i j, w₂ i j = w₂ j i) {Q : Matrix V V ℝ}
    (hQ : Qᵀ * Q = 1) (hconj : Qᵀ * lapMatrix w₁ * Q = lapMatrix w₂)
    (hcard : 2 ≤ Fintype.card V) :
    algebraicConnectivity w₁ hw₁ hcard = algebraicConnectivity w₂ hw₂ hcard :=
  algebraicConnectivity_eq_of_areIsospectralLap
    (areIsospectralLap_of_orth_conj hw₁ hw₂ hQ hconj) hcard

end OrthogonalSimilarity

/-! ### 2. Permutation Similarity Repair -/

section PermutationSimilarity

variable {V : Type*}

/-- Permuted graph weight `(σ⁻¹)`-pullback $(i, j) \mapsto w(\sigma^{-1} i, \sigma^{-1} j)$,
corresponding to conjugation of `lapMatrix w` by `σ.permMatrix ℝ`. -/
def permConjWeight (σ : Equiv.Perm V) (w : V → V → ℝ) (i j : V) : ℝ :=
  w (σ⁻¹ i) (σ⁻¹ j)

/-- Definitional unfolding of `permConjWeight`. -/
lemma permConjWeight_def (σ : Equiv.Perm V) (w : V → V → ℝ) :
    permConjWeight σ w = fun i j ↦ w (σ⁻¹ i) (σ⁻¹ j) := rfl

@[simp, grind =] lemma permConjWeight_apply (σ : Equiv.Perm V) (w : V → V → ℝ) (i j : V) :
    permConjWeight σ w i j = w (σ⁻¹ i) (σ⁻¹ j) := rfl

/-- Permutation pullback preserves weight symmetry. -/
theorem permConjWeight_symm (σ : Equiv.Perm V) {w : V → V → ℝ} (hw : ∀ i j, w i j = w j i)
    (i j : V) : permConjWeight σ w i j = permConjWeight σ w j i :=
  hw (σ⁻¹ i) (σ⁻¹ j)

/-- Permutation pullback preserves `WeightedGraph.IsGraphWeight`. -/
theorem isGraphWeight_permConjWeight (σ : Equiv.Perm V) {w : V → V → ℝ} (hw : IsGraphWeight w) :
    IsGraphWeight (permConjWeight σ w) := by
  rw [isGraphWeight_iff]
  refine ⟨fun i j ↦ hw.nonneg _ _, fun i j ↦ permConjWeight_symm σ hw.symm i j,
    fun i ↦ hw.diag _, fun i ↦ ?_⟩
  exact (hw.summable (σ⁻¹ i)).comp_injective σ⁻¹.injective

/-- Support graph connectivity is invariant under `permConjWeight`. -/
theorem connected_supportGraph_permConjWeight_iff (σ : Equiv.Perm V) {w : V → V → ℝ}
    (hw : IsGraphWeight w) :
    (supportGraph (permConjWeight σ w) (isGraphWeight_permConjWeight σ hw)).Connected ↔
      (supportGraph w hw).Connected := by
  let iso : supportGraph (permConjWeight σ w) (isGraphWeight_permConjWeight σ hw) ≃g
      supportGraph w hw :=
    { toEquiv := σ.symm
      map_rel_iff' := by
        intro a b
        simp only [supportGraph_adj, permConjWeight_apply, Equiv.Perm.inv_def] }
  exact iso.connected_iff

variable [Fintype V] [DecidableEq V]

/-- Every real permutation matrix satisfies `Pᵀ * P = 1`. -/
theorem permMatrix_transpose_mul_self (σ : Equiv.Perm V) :
    (σ.permMatrix ℝ)ᵀ * σ.permMatrix ℝ = 1 := by
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]

/-- Every real permutation matrix satisfies `P * Pᵀ = 1`. -/
theorem permMatrix_mul_transpose (σ : Equiv.Perm V) :
    σ.permMatrix ℝ * (σ.permMatrix ℝ)ᵀ = 1 := by
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]

/-- Every real permutation matrix fixes the all-ones vector on the right: `P *ᵥ 1 = 1`. -/
theorem permMatrix_mulVec_one (σ : Equiv.Perm V) :
    σ.permMatrix ℝ *ᵥ (1 : V → ℝ) = 1 := by
  rw [Matrix.permMatrix_mulVec]
  rfl

/-- Every real permutation matrix fixes the all-ones vector on the left: `1 ᵥ* P = 1`. -/
theorem one_vecMul_permMatrix (σ : Equiv.Perm V) :
    (1 : V → ℝ) ᵥ* σ.permMatrix ℝ = 1 := by
  rw [Matrix.vecMul_permMatrix]
  rfl

/-- Conjugation of `lapMatrix w` by a permutation matrix `σ.permMatrix ℝ` equals
`lapMatrix (permConjWeight σ w)`. -/
theorem permConj_lapMatrix (σ : Equiv.Perm V) (w : V → V → ℝ) :
    (σ.permMatrix ℝ)ᵀ * lapMatrix w * σ.permMatrix ℝ = lapMatrix (permConjWeight σ w) := by
  have hsub : (σ.permMatrix ℝ)ᵀ * lapMatrix w * σ.permMatrix ℝ =
      (lapMatrix w).submatrix (⇑σ⁻¹) (⇑σ⁻¹) := by
    rw [Matrix.transpose_permMatrix, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_toPEquiv_mul, Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv]
    rfl
  rw [hsub]
  ext i j
  rw [Matrix.submatrix_apply]
  by_cases hij : i = j
  · subst hij
    rw [lapMatrix_apply_self, lapMatrix_apply_self]
    refine Finset.sum_equiv σ (fun k ↦ ?_) (fun k _ ↦ ?_)
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true, Equiv.Perm.inv_def, ne_eq]
      exact not_congr σ.eq_symm_apply
    · simp [permConjWeight_apply]
  · have hij' : σ⁻¹ i ≠ σ⁻¹ j := fun h ↦ hij (σ⁻¹.injective h)
    rw [lapMatrix_apply_of_ne _ hij', lapMatrix_apply_of_ne _ hij, permConjWeight_apply]

/-- Permutation pullback yields an isospectral graph Laplacian. -/
theorem areIsospectralLap_permConjWeight (σ : Equiv.Perm V) {w : V → V → ℝ}
    (hw : ∀ i j, w i j = w j i) :
    AreIsospectralLap w (permConjWeight σ w) hw (permConjWeight_symm σ hw) :=
  areIsospectralLap_of_orth_conj hw (permConjWeight_symm σ hw)
    (permMatrix_transpose_mul_self σ) (permConj_lapMatrix σ w)

/-- Permutation pullback preserves algebraic connectivity. -/
theorem algebraicConnectivity_permConjWeight (σ : Equiv.Perm V) {w : V → V → ℝ}
    (hw : ∀ i j, w i j = w j i) (hcard : 2 ≤ Fintype.card V) :
    algebraicConnectivity (permConjWeight σ w) (permConjWeight_symm σ hw) hcard =
      algebraicConnectivity w hw hcard :=
  (algebraicConnectivity_eq_of_areIsospectralLap
    (areIsospectralLap_permConjWeight σ hw) hcard).symm

end PermutationSimilarity

/-! ### 3. Section 3.2 Four-Agent Isospectral Example -/

section Section32Example

/-- Base four-agent `{0, 1}` graph weight `G₁` from Section 3.2 (the diamond graph $K_4 - e$
with missing edge `{1, 3}`). -/
def section32Weight₁ (i j : Fin 4) : ℝ :=
  if i = j ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then 0 else 1

/-- Definitional unfolding of `section32Weight₁`. -/
lemma section32Weight₁_def (i j : Fin 4) :
    section32Weight₁ i j = if i = j ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then 0 else 1 := rfl

@[simp, grind =] lemma section32Weight₁_apply (i j : Fin 4) :
    section32Weight₁ i j = if i = j ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then 0 else 1 := rfl

/-- Symmetry of `section32Weight₁`. -/
theorem section32Weight₁_symm (i j : Fin 4) : section32Weight₁ i j = section32Weight₁ j i := by
  fin_cases i <;> fin_cases j <;> simp

/-- `section32Weight₁` is a graph weight. -/
theorem isGraphWeight_section32Weight₁ : IsGraphWeight section32Weight₁ := by
  rw [isGraphWeight_finite_iff]
  refine ⟨fun i j ↦ ?_, section32Weight₁_symm, fun i ↦ by simp⟩
  dsimp only [section32Weight₁]
  split_ifs <;> norm_num

/-- Second four-agent `{0, 1}` graph weight `G₂` from Section 3.2 (missing edge `{0, 2}`). -/
def section32Weight₂ (i j : Fin 4) : ℝ :=
  if i = j ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 0 else 1

/-- Definitional unfolding of `section32Weight₂`. -/
lemma section32Weight₂_def (i j : Fin 4) :
    section32Weight₂ i j = if i = j ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 0 else 1 := rfl

@[simp, grind =] lemma section32Weight₂_apply (i j : Fin 4) :
    section32Weight₂ i j = if i = j ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 0 else 1 := rfl

/-- Symmetry of `section32Weight₂`. -/
theorem section32Weight₂_symm (i j : Fin 4) : section32Weight₂ i j = section32Weight₂ j i := by
  fin_cases i <;> fin_cases j <;> simp

/-- `section32Weight₂` is a graph weight. -/
theorem isGraphWeight_section32Weight₂ : IsGraphWeight section32Weight₂ := by
  rw [isGraphWeight_finite_iff]
  refine ⟨fun i j ↦ ?_, section32Weight₂_symm, fun i ↦ by simp⟩
  dsimp only [section32Weight₂]
  split_ifs <;> norm_num

/-- Third four-agent `{0, 1}` graph weight `G₃` from Section 3.2 (missing edge `{2, 3}`). -/
def section32Weight₃ (i j : Fin 4) : ℝ :=
  if i = j ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 0 else 1

/-- Definitional unfolding of `section32Weight₃`. -/
lemma section32Weight₃_def (i j : Fin 4) :
    section32Weight₃ i j = if i = j ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 0 else 1 := rfl

@[simp, grind =] lemma section32Weight₃_apply (i j : Fin 4) :
    section32Weight₃ i j = if i = j ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 0 else 1 := rfl

/-- Symmetry of `section32Weight₃`. -/
theorem section32Weight₃_symm (i j : Fin 4) : section32Weight₃ i j = section32Weight₃ j i := by
  fin_cases i <;> fin_cases j <;> simp

/-- `section32Weight₃` is a graph weight. -/
theorem isGraphWeight_section32Weight₃ : IsGraphWeight section32Weight₃ := by
  rw [isGraphWeight_finite_iff]
  refine ⟨fun i j ↦ ?_, section32Weight₃_symm, fun i ↦ by simp⟩
  dsimp only [section32Weight₃]
  split_ifs <;> norm_num

/-- Order-reversing permutation `(0 3)(1 2)` on `Fin 4` generating `section32J₁`. -/
def section32Perm₁ : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2

/-- Transposition `(1 2)` on `Fin 4` generating `section32J₂`. -/
def section32Perm₂ : Equiv.Perm (Fin 4) := Equiv.swap 1 2

/-- Permutation matrix $J_1$ from Section 3.2 (`sijdm_rd.tex`, lines 186–193). -/
noncomputable def section32J₁ : Matrix (Fin 4) (Fin 4) ℝ := section32Perm₁.permMatrix ℝ

/-- Definitional unfolding of `section32J₁`. -/
lemma section32J₁_def : section32J₁ = section32Perm₁.permMatrix ℝ := rfl

/-- Permutation matrix $J_2$ from Section 3.2 (`sijdm_rd.tex`, lines 206–213). -/
noncomputable def section32J₂ : Matrix (Fin 4) (Fin 4) ℝ := section32Perm₂.permMatrix ℝ

/-- Definitional unfolding of `section32J₂`. -/
lemma section32J₂_def : section32J₂ = section32Perm₂.permMatrix ℝ := rfl

private lemma section32Perm₁_apply (k : Fin 4) :
    section32Perm₁ k = match k with | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0 := by
  fin_cases k <;> decide

private lemma section32Perm₂_apply (k : Fin 4) :
    section32Perm₂ k = match k with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3 := by
  fin_cases k <;> decide

/-- Explicit matrix entries of `lapMatrix section32Weight₁` matching Section 3.2
(`sijdm_rd.tex`, lines 175–182). -/
theorem lapMatrix_section32Weight₁_eq :
    lapMatrix section32Weight₁ =
      Matrix.of fun i : Fin 4 ↦ match i with
        | 0 => (![3, -1, -1, -1] : Fin 4 → ℝ)
        | 1 => ![-1, 2, -1, 0]
        | 2 => ![-1, -1, 3, -1]
        | 3 => ![-1, 0, -1, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lapMatrix_apply_self, lapMatrix_apply_of_ne, Fin.sum_univ_four] <;> norm_num

/-- Explicit matrix entries of `section32J₁` matching Section 3.2
(`sijdm_rd.tex`, lines 186–193). -/
theorem section32J₁_eq :
    section32J₁ =
      Matrix.of fun i : Fin 4 ↦ match i with
        | 0 => (![0, 0, 0, 1] : Fin 4 → ℝ)
        | 1 => ![0, 0, 1, 0]
        | 2 => ![0, 1, 0, 0]
        | 3 => ![1, 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [section32J₁_def, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
      Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, section32Perm₁_apply,
      Matrix.of_apply] <;> norm_num

/-- Explicit matrix entries of `lapMatrix section32Weight₂` matching Section 3.2
(`sijdm_rd.tex`, lines 195–202). -/
theorem lapMatrix_section32Weight₂_eq :
    lapMatrix section32Weight₂ =
      Matrix.of fun i : Fin 4 ↦ match i with
        | 0 => (![2, -1, 0, -1] : Fin 4 → ℝ)
        | 1 => ![-1, 3, -1, -1]
        | 2 => ![0, -1, 2, -1]
        | 3 => ![-1, -1, -1, 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lapMatrix_apply_self, lapMatrix_apply_of_ne, Fin.sum_univ_four] <;> norm_num

/-- Explicit matrix entries of `section32J₂` matching Section 3.2
(`sijdm_rd.tex`, lines 206–213). -/
theorem section32J₂_eq :
    section32J₂ =
      Matrix.of fun i : Fin 4 ↦ match i with
        | 0 => (![1, 0, 0, 0] : Fin 4 → ℝ)
        | 1 => ![0, 0, 1, 0]
        | 2 => ![0, 1, 0, 0]
        | 3 => ![0, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [section32J₂_def, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
      Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, section32Perm₂_apply,
      Matrix.of_apply] <;> norm_num

/-- Explicit matrix entries of `lapMatrix section32Weight₃` matching Section 3.2
(`sijdm_rd.tex`, lines 214–221). -/
theorem lapMatrix_section32Weight₃_eq :
    lapMatrix section32Weight₃ =
      Matrix.of fun i : Fin 4 ↦ match i with
        | 0 => (![3, -1, -1, -1] : Fin 4 → ℝ)
        | 1 => ![-1, 3, -1, -1]
        | 2 => ![-1, -1, 2, 0]
        | 3 => ![-1, -1, 0, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lapMatrix_apply_self, lapMatrix_apply_of_ne, Fin.sum_univ_four] <;> norm_num

private lemma section32Perm₁_inv_apply (k : Fin 4) :
    section32Perm₁⁻¹ k = match k with | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0 := by
  fin_cases k <;> decide

private lemma section32Perm₂_inv_apply (k : Fin 4) :
    section32Perm₂⁻¹ k = match k with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3 := by
  fin_cases k <;> decide

/-- Identification of `section32Weight₂` as the `section32Perm₁`-pullback of `section32Weight₁`.
-/
theorem section32Weight₂_eq_permConjWeight :
    section32Weight₂ = permConjWeight section32Perm₁ section32Weight₁ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [permConjWeight_apply, section32Perm₁_inv_apply]

/-- Identification of `section32Weight₃` as the `section32Perm₂`-pullback of `section32Weight₁`.
-/
theorem section32Weight₃_eq_permConjWeight :
    section32Weight₃ = permConjWeight section32Perm₂ section32Weight₁ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [permConjWeight_apply, section32Perm₂_inv_apply]

/-- Permutation similarity $L_2 = J_1^\top L_1 J_1$ in Section 3.2. -/
theorem section32J₁_conj_lapMatrix :
    section32J₁ᵀ * lapMatrix section32Weight₁ * section32J₁ = lapMatrix section32Weight₂ := by
  rw [section32J₁_def, permConj_lapMatrix, ← section32Weight₂_eq_permConjWeight]

/-- Permutation similarity $L_3 = J_2^\top L_1 J_2$ in Section 3.2. -/
theorem section32J₂_conj_lapMatrix :
    section32J₂ᵀ * lapMatrix section32Weight₁ * section32J₂ = lapMatrix section32Weight₃ := by
  rw [section32J₂_def, permConj_lapMatrix, ← section32Weight₃_eq_permConjWeight]

/-- $L_1 \ne L_2$ in Section 3.2. -/
theorem lapMatrix_section32Weight₁_ne_two :
    lapMatrix section32Weight₁ ≠ lapMatrix section32Weight₂ := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M 0 0) h
  rw [lapMatrix_section32Weight₁_eq, lapMatrix_section32Weight₂_eq] at h00
  norm_num at h00

/-- $L_1 \ne L_3$ in Section 3.2. -/
theorem lapMatrix_section32Weight₁_ne_three :
    lapMatrix section32Weight₁ ≠ lapMatrix section32Weight₃ := by
  intro h
  have h11 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M 1 1) h
  rw [lapMatrix_section32Weight₁_eq, lapMatrix_section32Weight₃_eq] at h11
  norm_num at h11

/-- $L_2 \ne L_3$ in Section 3.2. -/
theorem lapMatrix_section32Weight₂_ne_three :
    lapMatrix section32Weight₂ ≠ lapMatrix section32Weight₃ := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M 0 0) h
  rw [lapMatrix_section32Weight₂_eq, lapMatrix_section32Weight₃_eq] at h00
  norm_num at h00

/-- $L_1$ and $L_2$ in Section 3.2 are isospectral. -/
theorem areIsospectralLap_section32Weight₁_two :
    AreIsospectralLap section32Weight₁ section32Weight₂
      section32Weight₁_symm section32Weight₂_symm :=
  areIsospectralLap_of_orth_conj section32Weight₁_symm section32Weight₂_symm
    (permMatrix_transpose_mul_self section32Perm₁) section32J₁_conj_lapMatrix

/-- $L_1$ and $L_3$ in Section 3.2 are isospectral. -/
theorem areIsospectralLap_section32Weight₁_three :
    AreIsospectralLap section32Weight₁ section32Weight₃
      section32Weight₁_symm section32Weight₃_symm :=
  areIsospectralLap_of_orth_conj section32Weight₁_symm section32Weight₃_symm
    (permMatrix_transpose_mul_self section32Perm₂) section32J₂_conj_lapMatrix

/-- $L_2$ and $L_3$ in Section 3.2 are isospectral. -/
theorem areIsospectralLap_section32Weight₂_three :
    AreIsospectralLap section32Weight₂ section32Weight₃
      section32Weight₂_symm section32Weight₃_symm :=
  areIsospectralLap_section32Weight₁_two.symm.trans areIsospectralLap_section32Weight₁_three

private noncomputable def section32EigVecFun (k : Fin 4) : Fin 4 → ℝ :=
  match k with
  | 0 => (1 / 2 : ℝ) • ![1, -1, 1, -1]
  | 1 => (1 / Real.sqrt 2 : ℝ) • ![1, 0, -1, 0]
  | 2 => (1 / Real.sqrt 2 : ℝ) • ![0, 1, 0, -1]
  | 3 => (1 / 2 : ℝ) • ![1, 1, 1, 1]

private noncomputable def section32EigVec (k : Fin 4) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (section32EigVecFun k)

private lemma orthonormal_section32EigVec : Orthonormal ℝ section32EigVec := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
    have hsqrt2 : (Real.sqrt 2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    fin_cases i <;>
      simp [section32EigVec, section32EigVecFun, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs,
        hsqrt2] <;> norm_num
  · fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simp [section32EigVec, section32EigVecFun, PiLp.inner_apply, Fin.sum_univ_four]
    · simp [section32EigVec, section32EigVecFun, PiLp.inner_apply, Fin.sum_univ_four]
    · simp [section32EigVec, section32EigVecFun, PiLp.inner_apply, Fin.sum_univ_four]
    · simp [section32EigVec, section32EigVecFun, PiLp.inner_apply, Fin.sum_univ_four]
    · exact (hij rfl).elim
    · simp [section32EigVec, section32EigVecFun, PiLp.inner_apply, Fin.sum_univ_four]
    · simp [section32EigVec, section32EigVecFun, PiLp.inner_apply, Fin.sum_univ_four]
    · simp [section32EigVec, section32EigVecFun, PiLp.inner_apply, Fin.sum_univ_four]
    · simp [section32EigVec, section32EigVecFun, PiLp.inner_apply, Fin.sum_univ_four]
    · exact (hij rfl).elim
    · simp [section32EigVec, section32EigVecFun, PiLp.inner_apply, Fin.sum_univ_four]
    · simp [section32EigVec, section32EigVecFun, PiLp.inner_apply, Fin.sum_univ_four]
    · simp [section32EigVec, section32EigVecFun, PiLp.inner_apply, Fin.sum_univ_four]
    · simp [section32EigVec, section32EigVecFun, PiLp.inner_apply, Fin.sum_univ_four]
    · exact (hij rfl).elim

private noncomputable def section32EigBasis :
    OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) :=
  OrthonormalBasis.mk orthonormal_section32EigVec
    (orthonormal_section32EigVec.linearIndependent.span_eq_top_of_card_eq_finrank'
      (by simp)).ge

private def section32Lam (k : Fin 4) : ℝ :=
  match k with
  | 0 => 4
  | 1 => 4
  | 2 => 2
  | 3 => 0

private lemma section32Eig_charpoly_and_eigenvalues₀ :
    (lapMatrix section32Weight₁).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C 4) ^ 2 ∧
      (isHermitian_lapMatrix section32Weight₁ section32Weight₁_symm).eigenvalues₀ =
        section32Lam := by
  let A := lapMatrix section32Weight₁
  let hA := isHermitian_lapMatrix section32Weight₁ section32Weight₁_symm
  let B := section32EigBasis
  have hA_eq := lapMatrix_section32Weight₁_eq
  have hBeig : ∀ k : Fin 4, A *ᵥ ⇑(B k) = section32Lam k • ⇑(B k) := by
    intro k
    have hBk : B k = section32EigVec k := by
      dsimp [B, section32EigBasis]
      rw [OrthonormalBasis.coe_mk]
    rw [hBk]
    ext i
    fin_cases k <;> fin_cases i <;>
      simp [A, hA_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        section32EigVec, section32EigVecFun, section32Lam] <;> ring
  let T : Module.End ℝ (EuclideanSpace ℝ (Fin 4)) := Matrix.toEuclideanLin A
  have hT_std :
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis T = A := by
    ext i j
    simp [LinearMap.toMatrix_apply, T, Matrix.toLpLin_apply, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply]
  have hT_B : LinearMap.toMatrix B.toBasis B.toBasis T = Matrix.diagonal section32Lam := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, B.repr_apply_apply]
    have hTj : T (B j) = section32Lam j • B j := by
      apply PiLp.ext
      intro x
      simp only [T, Matrix.toLpLin_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp]
      exact congr_fun (hBeig j) x
    rw [hTj, inner_smul_right, orthonormal_iff_ite.mp B.orthonormal i j]
    by_cases hij : i = j <;> simp [hij]
  have hchar_prod :
      A.charpoly = ∏ k : Fin 4, (Polynomial.X - Polynomial.C (section32Lam k)) := by
    have h1 : A.charpoly = T.charpoly := by rw [← hT_std, LinearMap.charpoly_toMatrix]
    have h2 : (Matrix.diagonal section32Lam).charpoly = T.charpoly := by
      rw [← hT_B, LinearMap.charpoly_toMatrix]
    rw [h1, ← h2, Matrix.charpoly_diagonal]
  have hchar : A.charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C 4) ^ 2 := by
    rw [hchar_prod, Fin.prod_univ_four]
    simp only [section32Lam, Polynomial.C_0, sub_zero]
    ring
  have hlam_anti : Antitone section32Lam := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [section32Lam] <;> norm_num
  have hroots : A.charpoly.roots = Multiset.map section32Lam Finset.univ.val := by
    rw [hchar_prod, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hsort : (A.charpoly.roots.map RCLike.re).sort (· ≥ ·) = List.ofFn section32Lam := by
    rw [hroots]
    simp only [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def,
      RCLike.re_to_real, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hlam_anti.sortedGE_ofFn
  exact ⟨hchar, List.ofFn_inj.mp (hA.sort_roots_charpoly_eq_eigenvalues₀.symm.trans hsort)⟩

/-- Exact characteristic polynomial of `lapMatrix section32Weight₁`:
$X (X - 2) (X - 4)^2$. -/
theorem charpoly_lapMatrix_section32Weight₁ :
    (lapMatrix section32Weight₁).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C 4) ^ 2 :=
  section32Eig_charpoly_and_eigenvalues₀.1

/-- Exact ascending Laplacian spectrum of `section32Weight₁`: `(0, 2, 4, 4)`. -/
theorem ascLapSpectrum_section32Weight₁ :
    ascLapSpectrum section32Weight₁ section32Weight₁_symm = ![0, 2, 4, 4] := by
  ext k
  rw [ascLapSpectrum_apply, section32Eig_charpoly_and_eigenvalues₀.2]
  fin_cases k <;> rfl

/-- Exact algebraic connectivity of `section32Weight₁`: $\lambda_2 = 2$. -/
theorem algebraicConnectivity_section32Weight₁ :
    algebraicConnectivity section32Weight₁ section32Weight₁_symm (by decide) = 2 := by
  rw [algebraicConnectivity_eq_ascLapSpectrum_one, ascLapSpectrum_section32Weight₁]
  rfl

/-- Exact ascending Laplacian spectrum of `section32Weight₂`: `(0, 2, 4, 4)`. -/
theorem ascLapSpectrum_section32Weight₂ :
    ascLapSpectrum section32Weight₂ section32Weight₂_symm = ![0, 2, 4, 4] := by
  rw [← (areIsospectralLap_iff_ascLapSpectrum _ _ _ _).mp
    areIsospectralLap_section32Weight₁_two]
  exact ascLapSpectrum_section32Weight₁

/-- Exact ascending Laplacian spectrum of `section32Weight₃`: `(0, 2, 4, 4)`. -/
theorem ascLapSpectrum_section32Weight₃ :
    ascLapSpectrum section32Weight₃ section32Weight₃_symm = ![0, 2, 4, 4] := by
  rw [← (areIsospectralLap_iff_ascLapSpectrum _ _ _ _).mp
    areIsospectralLap_section32Weight₁_three]
  exact ascLapSpectrum_section32Weight₁

/-- Exact algebraic connectivity of `section32Weight₂`: $\lambda_2 = 2$. -/
theorem algebraicConnectivity_section32Weight₂ :
    algebraicConnectivity section32Weight₂ section32Weight₂_symm (by decide) = 2 := by
  rw [← algebraicConnectivity_eq_of_areIsospectralLap areIsospectralLap_section32Weight₁_two]
  exact algebraicConnectivity_section32Weight₁

/-- Exact algebraic connectivity of `section32Weight₃`: $\lambda_2 = 2$. -/
theorem algebraicConnectivity_section32Weight₃ :
    algebraicConnectivity section32Weight₃ section32Weight₃_symm (by decide) = 2 := by
  rw [← algebraicConnectivity_eq_of_areIsospectralLap areIsospectralLap_section32Weight₁_three]
  exact algebraicConnectivity_section32Weight₁

/-- The support graph of `section32Weight₁` is connected. -/
theorem connected_supportGraph_section32Weight₁ :
    (supportGraph section32Weight₁ isGraphWeight_section32Weight₁).Connected := by
  rw [← algebraicConnectivity_pos_iff_connected isGraphWeight_section32Weight₁ (by decide),
    algebraicConnectivity_section32Weight₁]
  norm_num

/-- The support graph of `section32Weight₂` is connected. -/
theorem connected_supportGraph_section32Weight₂ :
    (supportGraph section32Weight₂ isGraphWeight_section32Weight₂).Connected := by
  rw [← algebraicConnectivity_pos_iff_connected isGraphWeight_section32Weight₂ (by decide),
    algebraicConnectivity_section32Weight₂]
  norm_num

/-- The support graph of `section32Weight₃` is connected. -/
theorem connected_supportGraph_section32Weight₃ :
    (supportGraph section32Weight₃ isGraphWeight_section32Weight₃).Connected := by
  rw [← algebraicConnectivity_pos_iff_connected isGraphWeight_section32Weight₃ (by decide),
    algebraicConnectivity_section32Weight₃]
  norm_num

end Section32Example

/-! ### 4. Section 3.1 Counterexamples -/

section Section31Counterexamples

/-- Edge weight for the 4-vertex star graph $K_{1,3}$ with center `0` and leaves `1, 2, 3`. -/
def starK13Weight (i j : Fin 4) : ℝ :=
  if (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0) then 1 else 0

/-- Definitional unfolding of `starK13Weight`. -/
lemma starK13Weight_def (i j : Fin 4) :
    starK13Weight i j = if (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0) then 1 else 0 := rfl

@[simp, grind =] lemma starK13Weight_apply (i j : Fin 4) :
    starK13Weight i j = if (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0) then 1 else 0 := rfl

/-- Symmetry of `starK13Weight`. -/
theorem starK13Weight_symm (i j : Fin 4) : starK13Weight i j = starK13Weight j i := by
  fin_cases i <;> fin_cases j <;> simp

/-- `starK13Weight` is a graph weight. -/
theorem isGraphWeight_starK13Weight : IsGraphWeight starK13Weight := by
  rw [isGraphWeight_finite_iff]
  refine ⟨fun i j ↦ ?_, starK13Weight_symm, fun i ↦ by simp⟩
  dsimp only [starK13Weight]
  split_ifs <;> norm_num

/-- Explicit matrix entries of `lapMatrix starK13Weight`. -/
theorem lapMatrix_starK13Weight_eq :
    lapMatrix starK13Weight =
      Matrix.of fun i : Fin 4 ↦ match i with
        | 0 => (![3, -1, -1, -1] : Fin 4 → ℝ)
        | 1 => ![-1, 1, 0, 0]
        | 2 => ![-1, 0, 1, 0]
        | 3 => ![-1, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lapMatrix_apply_self, lapMatrix_apply_of_ne, Fin.sum_univ_four]
  norm_num

/-- The support graph of `starK13Weight` ($K_{1,3}$) is connected. -/
theorem connected_supportGraph_starK13Weight :
    (supportGraph starK13Weight isGraphWeight_starK13Weight).Connected := by
  have hadj0 : ∀ k : Fin 4, k ≠ 0 →
      (supportGraph starK13Weight isGraphWeight_starK13Weight).Adj 0 k := by
    intro k hk
    rw [supportGraph_adj, starK13Weight_apply]
    simp [hk]
  refine ⟨fun a b ↦ ?_⟩
  have h0a : (supportGraph starK13Weight isGraphWeight_starK13Weight).Reachable 0 a := by
    by_cases ha : a = 0
    · subst ha; exact SimpleGraph.Reachable.refl 0
    · exact (hadj0 a ha).reachable
  have h0b : (supportGraph starK13Weight isGraphWeight_starK13Weight).Reachable 0 b := by
    by_cases hb : b = 0
    · subst hb; exact SimpleGraph.Reachable.refl 0
    · exact (hadj0 b hb).reachable
  exact h0a.symm.trans h0b

/-- Householder reflection $Q = I - \frac{1}{3} u u^\top$ for $u = [1, 1, -2, 0]^\top$. -/
noncomputable def householderStarQ : Matrix (Fin 4) (Fin 4) ℝ :=
  1 - (1 / 3 : ℝ) • Matrix.vecMulVec ![1, 1, -2, 0] ![1, 1, -2, 0]

/-- Definitional unfolding of `householderStarQ`. -/
lemma householderStarQ_def :
    householderStarQ =
      1 - (1 / 3 : ℝ) • Matrix.vecMulVec ![1, 1, -2, 0] ![1, 1, -2, 0] := rfl

/-- Symmetry of `householderStarQ`. -/
theorem householderStarQ_transpose : householderStarQᵀ = householderStarQ := by
  rw [householderStarQ_def, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
    Matrix.transpose_vecMulVec]

private lemma householderStarVec_dot_self :
    (![1, 1, -2, 0] : Fin 4 → ℝ) ⬝ᵥ ![1, 1, -2, 0] = 6 := by
  simp [dotProduct, Fin.sum_univ_four]
  norm_num

private lemma householderStarVec_dot_one :
    (![1, 1, -2, 0] : Fin 4 → ℝ) ⬝ᵥ (1 : Fin 4 → ℝ) = 0 := by
  simp [dotProduct, Fin.sum_univ_four]
  norm_num

/-- `householderStarQ` is orthogonal on the left: `Qᵀ * Q = 1`. -/
theorem householderStarQ_transpose_mul_self : householderStarQᵀ * householderStarQ = 1 := by
  rw [householderStarQ_transpose, householderStarQ_def]
  simp only [sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.vecMulVec_mul_vecMulVec, householderStarVec_dot_self, Matrix.vecMulVec_smul,
    smul_smul]
  have hcoeff : (1 / 3 : ℝ) * ((1 / 3 : ℝ) * 6) = (1 / 3 : ℝ) + (1 / 3 : ℝ) := by norm_num
  rw [hcoeff, add_smul]
  abel

/-- `householderStarQ` is orthogonal on the right: `Q * Qᵀ = 1`. -/
theorem householderStarQ_mul_transpose : householderStarQ * householderStarQᵀ = 1 :=
  mul_eq_one_comm.mp householderStarQ_transpose_mul_self

/-- `householderStarQ` fixes the all-ones vector on the right: `Q *ᵥ 1 = 1`. -/
theorem householderStarQ_mulVec_one : householderStarQ *ᵥ (1 : Fin 4 → ℝ) = 1 := by
  rw [householderStarQ_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec, householderStarVec_dot_one, op_smul_eq_smul, zero_smul, smul_zero,
    sub_zero]

/-- `householderStarQ` fixes the all-ones vector on the left: `1 ᵥ* Q = 1`. -/
theorem one_vecMul_householderStarQ : (1 : Fin 4 → ℝ) ᵥ* householderStarQ = 1 := by
  rw [← Matrix.mulVec_transpose, householderStarQ_transpose, householderStarQ_mulVec_one]

/-- `householderStarQ` is not the identity matrix. -/
theorem householderStarQ_ne_one : householderStarQ ≠ 1 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M 0 0) h
  simp only [householderStarQ_def, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Matrix.cons_val_zero, smul_eq_mul, mul_one] at h00
  norm_num at h00

/-- Conjugating `lapMatrix starK13Weight` by `householderStarQ` preserves symmetry. -/
theorem householderStar_isSymm :
    (householderStarQᵀ * lapMatrix starK13Weight * householderStarQ).IsSymm :=
  isSymm_orthConj (isSymm_lapMatrix starK13Weight starK13Weight_symm)

/-- Conjugating `lapMatrix starK13Weight` by `householderStarQ` preserves the
characteristic polynomial. -/
theorem householderStar_charpoly :
    (householderStarQᵀ * lapMatrix starK13Weight * householderStarQ).charpoly =
      (lapMatrix starK13Weight).charpoly :=
  charpoly_orthConj householderStarQ_transpose_mul_self

/-- Conjugating `lapMatrix starK13Weight` by `householderStarQ` preserves zero row
sums: `(Qᵀ L₁ Q) *ᵥ 1 = 0`. -/
theorem householderStar_mulVec_one :
    (householderStarQᵀ * lapMatrix starK13Weight * householderStarQ) *ᵥ (1 : Fin 4 → ℝ) = 0 :=
  orthConj_mulVec_one (lapMatrix_mulVec_one starK13Weight) householderStarQ_mulVec_one

/-- Conjugating `lapMatrix starK13Weight` by `householderStarQ` preserves positive
semidefiniteness. -/
theorem householderStar_posSemidef :
    (householderStarQᵀ * lapMatrix starK13Weight * householderStarQ).PosSemidef :=
  posSemidef_orthConj
    (posSemidef_lapMatrix isGraphWeight_starK13Weight.nonneg starK13Weight_symm)

/-- The off-diagonal `(1, 3)` entry of `householderStarQᵀ * lapMatrix starK13Weight *
householderStarQ` equals `1 / 3 > 0`. -/
theorem householderStar_entry_one_three :
    (householderStarQᵀ * lapMatrix starK13Weight * householderStarQ) 1 3 = 1 / 3 := by
  rw [householderStarQ_transpose, lapMatrix_starK13Weight_eq, Matrix.mul_apply]
  simp only [Fin.sum_univ_four, Matrix.mul_apply, householderStarQ_def, Matrix.sub_apply,
    Matrix.one_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    Matrix.of_apply]
  norm_num

/-- Sufficiency counterexample to Section 3.1 (`sijdm_rd.tex`, lines 145–147): although
`householderStarQ` is orthogonal with `Q *ᵥ 1 = 1`, `Qᵀ * lapMatrix starK13Weight * Q` has a
strictly positive off-diagonal entry and hence is not `lapMatrix w` for any `IsGraphWeight w`. -/
theorem householderStar_not_exists_lapMatrix :
    ∀ w : Fin 4 → Fin 4 → ℝ, IsGraphWeight w →
      householderStarQᵀ * lapMatrix starK13Weight * householderStarQ ≠ lapMatrix w := by
  intro w hw heq
  have h13 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M 1 3) heq
  rw [householderStar_entry_one_three, lapMatrix_apply_of_ne w (by decide)] at h13
  linarith [hw.nonneg 1 3]

/-- Negated Section 3.2 permutation matrix $Q = -J_1$ refuting the Section 3.1 necessity claim. -/
noncomputable def negSection32J₁ : Matrix (Fin 4) (Fin 4) ℝ := -section32J₁

/-- Definitional unfolding of `negSection32J₁`. -/
lemma negSection32J₁_def : negSection32J₁ = -section32J₁ := rfl

/-- `negSection32J₁` satisfies `Qᵀ * Q = 1`. -/
theorem negSection32J₁_transpose_mul_self : negSection32J₁ᵀ * negSection32J₁ = 1 := by
  rw [negSection32J₁_def, Matrix.transpose_neg, _root_.neg_mul_neg, section32J₁_def]
  exact permMatrix_transpose_mul_self section32Perm₁

/-- `negSection32J₁` satisfies `Q * Qᵀ = 1`. -/
theorem negSection32J₁_mul_transpose : negSection32J₁ * negSection32J₁ᵀ = 1 :=
  mul_eq_one_comm.mp negSection32J₁_transpose_mul_self

/-- `negSection32J₁` is distinct from the identity matrix. -/
theorem negSection32J₁_ne_one : negSection32J₁ ≠ 1 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M 0 0) h
  rw [negSection32J₁_def, Matrix.neg_apply, section32J₁_eq] at h00
  norm_num at h00

/-- Conjugating `L₁ = lapMatrix section32Weight₁` by `Q = -section32J₁` produces the distinct
isospectral graph Laplacian `L₂ = lapMatrix section32Weight₂`. -/
theorem negSection32J₁_conj_lapMatrix :
    negSection32J₁ᵀ * lapMatrix section32Weight₁ * negSection32J₁ =
      lapMatrix section32Weight₂ := by
  rw [negSection32J₁_def, Matrix.transpose_neg, _root_.neg_mul, _root_.neg_mul,
    _root_.mul_neg, _root_.neg_neg]
  exact section32J₁_conj_lapMatrix

/-- Every row sum of `negSection32J₁` equals `-1` (`Q *ᵥ 1 = -1`). -/
theorem negSection32J₁_mulVec_one : negSection32J₁ *ᵥ (1 : Fin 4 → ℝ) = -1 := by
  rw [negSection32J₁_def, Matrix.neg_mulVec, section32J₁_def, permMatrix_mulVec_one]

/-- Every column sum of `negSection32J₁` equals `-1` (`1 ᵥ* Q = -1`). -/
theorem one_vecMul_negSection32J₁ : (1 : Fin 4 → ℝ) ᵥ* negSection32J₁ = -1 := by
  rw [negSection32J₁_def, Matrix.vecMul_neg, section32J₁_def, one_vecMul_permMatrix]

/-- Every row sum of `negSection32J₁` equals `-1` (so none equals `1`). -/
theorem negSection32J₁_row_sum (i : Fin 4) : ∑ j : Fin 4, negSection32J₁ i j = -1 := by
  have hi := congr_fun negSection32J₁_mulVec_one i
  simpa [Matrix.mulVec, dotProduct] using hi

/-- Every column sum of `negSection32J₁` equals `-1` (so none equals `1`). -/
theorem negSection32J₁_col_sum (j : Fin 4) : ∑ i : Fin 4, negSection32J₁ i j = -1 := by
  have hj := congr_fun one_vecMul_negSection32J₁ j
  simpa [Matrix.vecMul, dotProduct] using hj

end Section31Counterexamples

end Papers.arxiv_1606_03641
