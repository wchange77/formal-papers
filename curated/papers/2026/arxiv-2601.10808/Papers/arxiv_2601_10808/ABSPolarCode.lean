module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Chernikov, Peter Trifonov,
   "Efficient LLR-Domain Decoding of ABS+ Polar Codes", arXiv:2601.10808 (v2),
   https://arxiv.org/abs/2601.10808. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10808.ArikanMatrix
public import Papers.arxiv_2601_10808.Defs
public import TauCeti.InformationTheory.Coding.Matrix

/-!
# ABS+ Pre-Transform, Generator Matrices, and Binary Linear Code

This module formalizes the ABS+ pre-transform matrix $Q_m^{\mathrm{ABS}+}$, the recursive
generator matrix $G_m^{\mathrm{ABS}+} = Q_m^{\mathrm{ABS}+}(G_{m-1}^{\mathrm{ABS}+} \otimes F)$,
the associated linear block code on `TauCeti.LinearCode`, and the $(8, 4)$ benchmark code from
Figure 2 of Mikhail Chernikov and Peter Trifonov, *"Efficient LLR-Domain Decoding of ABS+ Polar
Codes"* (`arXiv:2601.10808v2`).

## Main declarations

* `Papers.arxiv_2601_10808.absPreTransform`,
  `Papers.arxiv_2601_10808.vecMul_absPreTransform`
* `Papers.arxiv_2601_10808.absGeneratorMatrixAt`,
  `Papers.arxiv_2601_10808.absGeneratorMatrixAt_succ_eq_preTransform_mul`
* `Papers.arxiv_2601_10808.absGeneratorMatrix`, `Papers.arxiv_2601_10808.absLinearCode`,
  `Papers.arxiv_2601_10808.mem_absLinearCode_iff`
* `Papers.arxiv_2601_10808.fig2CodeSpec`,
  `Papers.arxiv_2601_10808.exists_nonempty_absCodeSpec_three`

## Source correspondence

* Section 2.4: `absPreTransform`, `vecMul_absPreTransform`,
  `absGeneratorMatrixAt`, `absGeneratorMatrix`, `absLinearCode`, `mem_absLinearCode_iff`.
* Section 2.4 (`Fig. 2`): `fig2Layer2`, `fig2Layer3`,
  `fig2CodeSpec`, `exists_nonempty_absCodeSpec_three`.
* Appendix (`\label{sect:appendix}` matrix factorization):
  `absGeneratorMatrixAt_succ_eq_preTransform_mul`.
-/

public section

namespace Papers.arxiv_2601_10808

open Matrix Finset

/-! ### ABS+ pre-transform matrices -/

/-- The ABS+ pre-transform matrix
$$Q_m^{\mathrm{ABS}+} = \left(\prod_{k \in \mathcal{I}_S^{(m)}} S_m(k)\right)
  \left(\prod_{k \in \mathcal{I}_A^{(m)}} A_m(k)\right).$$ -/
def absPreTransform {m : ℕ} (L : ABSLayerSpec m) :
    Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) (ZMod 2) :=
  ((L.swapSet.sort (· ≤ ·)).map (swapAdjMatrix (2 ^ m))).prod *
    ((L.addSet.sort (· ≤ ·)).map (addAdjMatrix (2 ^ m))).prod

/-- Definitional unfolding of `absPreTransform`. -/
theorem absPreTransform_def {m : ℕ} (L : ABSLayerSpec m) :
    absPreTransform L =
      ((L.swapSet.sort (· ≤ ·)).map (swapAdjMatrix (2 ^ m))).prod *
        ((L.addSet.sort (· ≤ ·)).map (addAdjMatrix (2 ^ m))).prod := by
  rfl

@[simp]
theorem absPreTransform_empty (m : ℕ) :
    absPreTransform (ABSLayerSpec.empty m) = 1 := by
  simp [absPreTransform_def]

private theorem isUnit_list_prod_of_forall {α : Type*} [Monoid α] :
    ∀ (l : List α), (∀ a ∈ l, IsUnit a) → IsUnit l.prod
  | [], _ => isUnit_one
  | a :: l, h =>
      (h a (by simp)).mul (isUnit_list_prod_of_forall l fun b hb ↦ h b (by simp [hb]))

/-- Every ABS+ pre-transform matrix $Q_m^{\mathrm{ABS}+}$ is invertible over $\mathbb{F}_2$. -/
theorem isUnit_absPreTransform {m : ℕ} (L : ABSLayerSpec m) :
    IsUnit (absPreTransform L) := by
  rw [absPreTransform_def]
  refine IsUnit.mul ?_ ?_
  · refine isUnit_list_prod_of_forall _ fun A hA ↦ ?_
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hA
    exact isUnit_swapAdjMatrix (2 ^ m) k
  · refine isUnit_list_prod_of_forall _ fun A hA ↦ ?_
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hA
    exact isUnit_addAdjMatrix (2 ^ m) k

private theorem vecMul_swapList_prod {m : ℕ} (L : ABSLayerSpec m) :
    ∀ (l : List ℕ) (hl : ∀ k ∈ l, k ∈ L.swapSet), l.Nodup →
      ∀ (x : Fin (2 ^ m) → ZMod 2) (j : Fin (2 ^ m)),
        (x ᵥ* (l.map (swapAdjMatrix (2 ^ m))).prod) j =
          if hk : j.val + 1 ∈ l then
            x ⟨j.val + 1, (L.swap_mem_bounds (j.val + 1) (hl _ hk)).2⟩
          else if hk' : j.val ∈ l then
            x ⟨j.val - 1, by
              have hb := L.swap_mem_bounds j.val (hl _ hk')
              omega⟩
          else x j := by
  intro l
  induction l with
  | nil =>
      intro _ _ x j
      simp
  | cons a t ih =>
      intro hl hnd x j
      have ha_mem : a ∈ L.swapSet := hl a (by simp)
      obtain ⟨ha1, ha2⟩ := L.swap_mem_bounds a ha_mem
      have ht_mem : ∀ k ∈ t, k ∈ L.swapSet := fun k hk ↦ hl k (by simp [hk])
      have ht_nd : t.Nodup := (List.nodup_cons.mp hnd).2
      have ha_not_t : a ∉ t := (List.nodup_cons.mp hnd).1
      rw [List.map_cons, List.prod_cons, ← Matrix.vecMul_vecMul]
      rw [ih ht_mem ht_nd (x ᵥ* swapAdjMatrix (2 ^ m) a) j]
      have ha_sep : ∀ b ∈ t, a + 4 ≤ b ∨ b + 4 ≤ a := fun b hb ↦
        L.sep_four (L.mem_allSet.mpr (Or.inl ha_mem))
          (L.mem_allSet.mpr (Or.inl (ht_mem b hb))) (fun hab ↦ ha_not_t (hab ▸ hb))
      by_cases hj1 : j.val + 1 ∈ t
      · have hsep := ha_sep (j.val + 1) hj1
        have hmem_at : j.val + 1 ∈ a :: t := by simp [hj1]
        have hne1 : j.val + 1 ≠ a - 1 := by omega
        have hne2 : j.val + 1 ≠ a := by omega
        simp only [hj1, hmem_at, ↓reduceDIte]
        rw [vecMul_swapAdjMatrix ha1 ha2]
        simp only [hne1, hne2, ↓reduceIte]
      · by_cases hj2 : j.val ∈ t
        · have hj_pos : 1 ≤ j.val := (L.swap_mem_bounds j.val (ht_mem j.val hj2)).1
          have hsep := ha_sep j.val hj2
          have hnot_at : j.val + 1 ∉ a :: t := by simp [hj1]; omega
          have hmem_at : j.val ∈ a :: t := by simp [hj2]
          have hne1 : j.val - 1 ≠ a - 1 := by omega
          have hne2 : j.val - 1 ≠ a := by omega
          simp only [hj1, hj2, hnot_at, hmem_at, ↓reduceDIte]
          rw [vecMul_swapAdjMatrix ha1 ha2]
          simp only [hne1, hne2, ↓reduceIte]
        · simp only [hj1, hj2, ↓reduceDIte]
          rw [vecMul_swapAdjMatrix ha1 ha2]
          by_cases hja : j.val = a - 1
          · have hmem_at : j.val + 1 ∈ a :: t := by simp [hja, ha1]
            simp only [hmem_at, ↓reduceDIte]
            simp only [hja, ↓reduceIte]
            exact congrArg x (Fin.ext (by simp; omega))
          · by_cases hja2 : j.val = a
            · have hnot_at : j.val + 1 ∉ a :: t := by simp [hj1]; omega
              have hmem_at : j.val ∈ a :: t := by simp [hja2]
              have hne_a : a ≠ a - 1 := by omega
              simp only [hnot_at, hmem_at, ↓reduceDIte]
              simp only [hja2, hne_a, ↓reduceIte]
            · have hnot1 : j.val + 1 ∉ a :: t := by simp [hj1]; omega
              have hnot2 : j.val ∉ a :: t := by simp [hj2, hja2]
              simp only [hja, hja2, hnot1, hnot2, ↓reduceIte, ↓reduceDIte]

private theorem vecMul_addList_prod {m : ℕ} (L : ABSLayerSpec m) :
    ∀ (l : List ℕ) (hl : ∀ k ∈ l, k ∈ L.addSet), l.Nodup →
      ∀ (x : Fin (2 ^ m) → ZMod 2) (j : Fin (2 ^ m)),
        (x ᵥ* (l.map (addAdjMatrix (2 ^ m))).prod) j =
          if hk : j.val + 1 ∈ l then
            x j + x ⟨j.val + 1, (L.add_mem_bounds (j.val + 1) (hl _ hk)).2⟩
          else x j := by
  intro l
  induction l with
  | nil =>
      intro _ _ x j
      simp
  | cons a t ih =>
      intro hl hnd x j
      have ha_mem : a ∈ L.addSet := hl a (by simp)
      obtain ⟨ha1, ha2⟩ := L.add_mem_bounds a ha_mem
      have ht_mem : ∀ k ∈ t, k ∈ L.addSet := fun k hk ↦ hl k (by simp [hk])
      have ht_nd : t.Nodup := (List.nodup_cons.mp hnd).2
      have ha_not_t : a ∉ t := (List.nodup_cons.mp hnd).1
      rw [List.map_cons, List.prod_cons, ← Matrix.vecMul_vecMul]
      rw [ih ht_mem ht_nd (x ᵥ* addAdjMatrix (2 ^ m) a) j]
      have ha_sep : ∀ b ∈ t, a + 4 ≤ b ∨ b + 4 ≤ a := fun b hb ↦
        L.sep_four (L.mem_allSet.mpr (Or.inr ha_mem))
          (L.mem_allSet.mpr (Or.inr (ht_mem b hb))) (fun hab ↦ ha_not_t (hab ▸ hb))
      by_cases hj1 : j.val + 1 ∈ t
      · have hsep := ha_sep (j.val + 1) hj1
        have hmem_at : j.val + 1 ∈ a :: t := by simp [hj1]
        have hne1 : j.val ≠ a - 1 := by omega
        have hne2 : j.val + 1 ≠ a - 1 := by omega
        simp only [hj1, hmem_at, ↓reduceDIte]
        simp only [vecMul_addAdjMatrix ha1 ha2, hne1, hne2, ↓reduceIte]
      · simp only [hj1, ↓reduceDIte]
        rw [vecMul_addAdjMatrix ha1 ha2]
        by_cases hja : j.val = a - 1
        · have hmem_at : j.val + 1 ∈ a :: t := by simp [hja, ha1]
          simp only [hmem_at, ↓reduceDIte]
          have hjp : (⟨a - 1, by omega⟩ : Fin (2 ^ m)) = j := (Fin.ext hja).symm
          simp only [hja, ↓reduceIte, hjp]
          exact congrArg (fun idx ↦ x j + x idx) (Fin.ext (by simp; omega))
        · have hnot_at : j.val + 1 ∉ a :: t := by simp [hj1]; omega
          simp only [hja, hnot_at, ↓reduceIte, ↓reduceDIte]

/-- Closed-form coordinate action of $Q_m^{\mathrm{ABS}+}$ on a binary row vector
$x \in \mathbb{F}_2^{2^m}$ (using 0-based index `j : Fin (2 ^ m)`, corresponding to 1-based position
`r = j.val + 1`). -/
theorem vecMul_absPreTransform {m : ℕ} (L : ABSLayerSpec m)
    (x : Fin (2 ^ m) → ZMod 2) (j : Fin (2 ^ m)) :
    (x ᵥ* absPreTransform L) j =
      if hs : j.val + 1 ∈ L.swapSet then
        x ⟨j.val + 1, (L.swap_mem_bounds _ hs).2⟩
      else if hs' : j.val ∈ L.swapSet then
        x ⟨j.val - 1, by
          have hb := L.swap_mem_bounds _ hs'
          omega⟩
      else if ha : j.val + 1 ∈ L.addSet then
        x j + x ⟨j.val + 1, (L.add_mem_bounds _ ha).2⟩
      else x j := by
  rw [absPreTransform_def, ← Matrix.vecMul_vecMul]
  set y := x ᵥ* ((L.swapSet.sort (· ≤ ·)).map (swapAdjMatrix (2 ^ m))).prod
  have hy : ∀ i : Fin (2 ^ m), y i =
      if hs : i.val + 1 ∈ L.swapSet then
        x ⟨i.val + 1, (L.swap_mem_bounds _ hs).2⟩
      else if hs' : i.val ∈ L.swapSet then
        x ⟨i.val - 1, by
          have hb := L.swap_mem_bounds _ hs'
          omega⟩
      else x i := by
    intro i
    have h1 := vecMul_swapList_prod L (L.swapSet.sort (· ≤ ·))
      (fun k hk ↦ (Finset.mem_sort (· ≤ ·)).mp hk) (L.swapSet.sort_nodup (· ≤ ·)) x i
    simp only [Finset.mem_sort] at h1
    exact h1
  have h2 := vecMul_addList_prod L (L.addSet.sort (· ≤ ·))
    (fun k hk ↦ (Finset.mem_sort (· ≤ ·)).mp hk) (L.addSet.sort_nodup (· ≤ ·)) y j
  simp only [Finset.mem_sort] at h2
  rw [h2]
  by_cases ha : j.val + 1 ∈ L.addSet
  · have ha_all : j.val + 1 ∈ L.allSet := L.mem_allSet.mpr (Or.inr ha)
    have hnot_s1 : j.val + 1 ∉ L.swapSet :=
      Finset.disjoint_right.mp L.disjoint_sets ha
    have hnot_s2 : j.val ∉ L.swapSet := by
      intro hjs
      have hsep := L.sep_four ha_all (L.mem_allSet.mpr (Or.inl hjs)) (by omega)
      omega
    have hnot_s3 : j.val + 2 ∉ L.swapSet := by
      intro hjs
      have hsep := L.sep_four ha_all (L.mem_allSet.mpr (Or.inl hjs)) (by omega)
      omega
    simp only [ha, hnot_s1, hnot_s2, ↓reduceDIte]
    rw [hy j]
    simp only [hnot_s1, hnot_s2, ↓reduceDIte]
    let j1 : Fin (2 ^ m) := ⟨j.val + 1, (L.add_mem_bounds _ ha).2⟩
    have hyj1 : y j1 = x j1 := by
      rw [hy j1]
      have hj1v1 : j1.val + 1 ∉ L.swapSet := by simpa [j1] using hnot_s3
      have hj1v2 : j1.val ∉ L.swapSet := by simpa [j1] using hnot_s1
      simp [hj1v1, hj1v2]
    rw [hyj1]
  · simp only [ha, ↓reduceDIte, hy j]

/-! ### ABS+ generator matrices and linear codes -/

/-- Recursive construction of the ABS+ generator matrix $G_k^{\mathrm{ABS}+}$ along a family of
layer transforms `layers : (lam : ℕ) → ABSLayerSpec lam`, with $G_0^{\mathrm{ABS}+} = I_1$ and
$G_{k+1}^{\mathrm{ABS}+} = Q_{k+1}^{\mathrm{ABS}+} (G_k^{\mathrm{ABS}+} \otimes F)$. -/
def absGeneratorMatrixAt (layers : (lam : ℕ) → ABSLayerSpec lam) :
    (k : ℕ) → Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) (ZMod 2)
  | 0 => 1
  | k + 1 =>
      absPreTransform (layers (k + 1)) *
        kroneckerRight (absGeneratorMatrixAt layers k) arikanKernel (Nat.pow_succ 2 k).symm

/-- Base case $G_0^{\mathrm{ABS}+} = I_1$. -/
@[simp]
theorem absGeneratorMatrixAt_zero (layers : (lam : ℕ) → ABSLayerSpec lam) :
    absGeneratorMatrixAt layers 0 = 1 := by
  rfl

/-- Recursive step $G_{k+1}^{\mathrm{ABS}+} = Q_{k+1}^{\mathrm{ABS}+} (G_k^{\mathrm{ABS}+}
\otimes F)$. -/
theorem absGeneratorMatrixAt_succ (layers : (lam : ℕ) → ABSLayerSpec lam) (k : ℕ) :
    absGeneratorMatrixAt layers (k + 1) =
      absPreTransform (layers (k + 1)) *
        kroneckerRight (absGeneratorMatrixAt layers k) arikanKernel (Nat.pow_succ 2 k).symm := by
  rfl

/-- When all layer specifications are empty, `absGeneratorMatrixAt` reduces to the classical
Arıkan polar generator matrix `arikanMatrix`. -/
theorem absGeneratorMatrixAt_empty (k : ℕ) :
    absGeneratorMatrixAt (fun lam ↦ ABSLayerSpec.empty lam) k = arikanMatrix k := by
  induction k with
  | zero => simp [absGeneratorMatrixAt_zero, arikanMatrix_zero]
  | succ k ih =>
      rw [absGeneratorMatrixAt_succ, arikanMatrix_succ, absPreTransform_empty, one_mul, ih]

/-- At layer $\lambda = 1$, $G_1^{\mathrm{ABS}+} = F$ (up to canonical index congruence
`2^1 = 1 * 2`). -/
theorem absGeneratorMatrixAt_one (layers : (lam : ℕ) → ABSLayerSpec lam) :
    absGeneratorMatrixAt layers 1 =
      kroneckerRight (1 : Matrix (Fin 1) (Fin 1) (ZMod 2))
        arikanKernel (Nat.pow_succ 2 0).symm := by
  rw [absGeneratorMatrixAt_succ, (layers 1).eq_empty_of_le_one le_rfl,
    absPreTransform_empty, one_mul, absGeneratorMatrixAt_zero]

/-- Factorization $G_{k+1}^{\mathrm{ABS}+} = Q_{k+1}^{\mathrm{ABS}+} (I_{2^k} \otimes F)
(G_k^{\mathrm{ABS}+} \otimes I_2)$ used in the recursive subchannel decomposition (Appendix). -/
theorem absGeneratorMatrixAt_succ_eq_preTransform_mul
    (layers : (lam : ℕ) → ABSLayerSpec lam) (k : ℕ) :
    absGeneratorMatrixAt layers (k + 1) =
      (absPreTransform (layers (k + 1)) *
        kroneckerRight (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) (ZMod 2))
          arikanKernel (Nat.pow_succ 2 k).symm) *
        kroneckerRight (absGeneratorMatrixAt layers k)
          (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) (Nat.pow_succ 2 k).symm := by
  rw [absGeneratorMatrixAt_succ, Matrix.mul_assoc, kroneckerRight_mul_kroneckerRight,
    one_mul, mul_one]

/-- Every $G_k^{\mathrm{ABS}+}$ is invertible over $\mathbb{F}_2$. -/
theorem isUnit_absGeneratorMatrixAt (layers : (lam : ℕ) → ABSLayerSpec lam) :
    (k : ℕ) → IsUnit (absGeneratorMatrixAt layers k)
  | 0 => isUnit_one
  | k + 1 =>
      (isUnit_absPreTransform (layers (k + 1))).mul
        (isUnit_kroneckerRight _ (isUnit_absGeneratorMatrixAt layers k) isUnit_arikanKernel)

/-- The $2^m \times 2^m$ generator matrix $G_m^{\mathrm{ABS}+}$ of an ABS+ polar code `spec`. -/
def absGeneratorMatrix {m : ℕ} (spec : ABSCodeSpec m) :
    Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) (ZMod 2) :=
  absGeneratorMatrixAt spec.layer m

/-- Definitional unfolding of `absGeneratorMatrix`. -/
theorem absGeneratorMatrix_def {m : ℕ} (spec : ABSCodeSpec m) :
    absGeneratorMatrix spec = absGeneratorMatrixAt spec.layer m := by
  rfl

/-- Every ABS+ generator matrix $G_m^{\mathrm{ABS}+}$ is invertible over $\mathbb{F}_2$. -/
theorem isUnit_absGeneratorMatrix {m : ℕ} (spec : ABSCodeSpec m) :
    IsUnit (absGeneratorMatrix spec) :=
  isUnit_absGeneratorMatrixAt spec.layer m

/-- Row-vector encoding by `absGeneratorMatrix spec` is injective over $\mathbb{F}_2$. -/
theorem vecMul_absGeneratorMatrix_injective {m : ℕ} (spec : ABSCodeSpec m) :
    Function.Injective (fun u : Fin (2 ^ m) → ZMod 2 ↦ u ᵥ* absGeneratorMatrix spec) := by
  intro u₁ u₂ h
  obtain ⟨U, hU⟩ := isUnit_absGeneratorMatrix spec
  have h1 : (u₁ ᵥ* U.val) ᵥ* U.inv = (u₂ ᵥ* U.val) ᵥ* U.inv := by
    rw [hU]
    exact congrArg (· ᵥ* U.inv) h
  rwa [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, U.val_inv,
    Matrix.vecMul_one, Matrix.vecMul_one] at h1

/-- The binary linear code $\mathcal{C} \le \mathbb{F}_2^{2^m}$ generated by the non-frozen rows
of $G_m^{\mathrm{ABS}+}$. -/
def absLinearCode {m : ℕ} (spec : ABSCodeSpec m) :
    TauCeti.LinearCode (ZMod 2) (Fin (2 ^ m)) :=
  Matrix.generatedBy
    ((absGeneratorMatrix spec).submatrix (fun i : {i : Fin (2 ^ m) // i ∉ spec.frozen} ↦ i.1) id)

/-- A vector $c \in \mathbb{F}_2^{2^m}$ belongs to `absLinearCode spec` if and only if
$c = u G_m^{\mathrm{ABS}+}$ for some message vector $u$ vanishing on `spec.frozen`. -/
theorem mem_absLinearCode_iff {m : ℕ} (spec : ABSCodeSpec m) (c : Fin (2 ^ m) → ZMod 2) :
    c ∈ absLinearCode spec ↔ ∃ u : Fin (2 ^ m) → ZMod 2, IsValidMessage spec u ∧
      u ᵥ* absGeneratorMatrix spec = c := by
  classical
  dsimp only [absLinearCode]
  rw [Matrix.generatedBy_def, LinearMap.mem_range]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨fun i ↦ if hi : i ∉ spec.frozen then a ⟨i, hi⟩ else 0,
      (isValidMessage_iff spec _).mpr fun i hi ↦ ?_, ?_⟩
    · simp [hi]
    · ext j
      simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Matrix.submatrix_apply,
        id_eq]
      rw [← Finset.sum_filter_add_sum_filter_not
        Finset.univ (fun i : Fin (2 ^ m) ↦ i ∉ spec.frozen)]
      have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ m) ↦ ¬ i ∉ spec.frozen),
          (if hi : i ∉ spec.frozen then a ⟨i, hi⟩ else 0) * absGeneratorMatrix spec i j = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hnot : ¬ i ∉ spec.frozen := (Finset.mem_filter.mp hi).2
        simp [hnot]
      rw [hzero, add_zero]
      refine Finset.sum_bij
        (fun (i : Fin (2 ^ m))
            (hi : i ∈ Finset.univ.filter (fun i : Fin (2 ^ m) ↦ i ∉ spec.frozen)) ↦
          (⟨i, (Finset.mem_filter.mp hi).2⟩ : {i : Fin (2 ^ m) // i ∉ spec.frozen}))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun x _ ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, rfl⟩)
        (fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2])
  · rintro ⟨u, hu, rfl⟩
    refine ⟨fun x ↦ u x.1, ?_⟩
    ext j
    simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Matrix.submatrix_apply,
      id_eq]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (2 ^ m) ↦ i ∉ spec.frozen)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ m) ↦ ¬ i ∉ spec.frozen),
        u i * absGeneratorMatrix spec i j = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hmem : i ∈ spec.frozen := by simpa using (Finset.mem_filter.mp hi).2
      rw [(isValidMessage_iff spec u).mp hu i hmem, zero_mul]
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun (x : {i : Fin (2 ^ m) // i ∉ spec.frozen}) _ ↦ x.1)
      (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
      (fun x y _ _ h ↦ Subtype.ext h)
      (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)

/-! ### Concrete $(8, 4)$ ABS+ benchmark code from Figure 2 -/

/-- Layer 2 specification for the $(8, 4)$ ABS+ polar code of Figure 2: $\mathcal{I}_S^{(2)} =
\emptyset$ and
$\mathcal{I}_A^{(2)} = \{2\}$. -/
def fig2Layer2 : ABSLayerSpec 2 where
  swapSet := ∅
  addSet := {2}
  swap_mem_bounds := by decide
  add_mem_bounds := by decide
  swap_even := by decide
  add_even := by decide
  disjoint_sets := by decide
  spacing := by decide

/-- Layer 3 specification for the $(8, 4)$ ABS+ polar code of Figure 2: $\mathcal{I}_S^{(3)} =
\{4\}$ and
$\mathcal{I}_A^{(3)} = \emptyset$. -/
def fig2Layer3 : ABSLayerSpec 3 where
  swapSet := {4}
  addSet := ∅
  swap_mem_bounds := by decide
  add_mem_bounds := by decide
  swap_even := by decide
  add_even := by decide
  disjoint_sets := by decide
  spacing := by decide

@[simp]
theorem fig2Layer2_swapSet : fig2Layer2.swapSet = ∅ := by rfl

@[simp]
theorem fig2Layer2_addSet : fig2Layer2.addSet = {2} := by rfl

@[simp]
theorem fig2Layer2_allSet : fig2Layer2.allSet = {2} := by
  simp [ABSLayerSpec.allSet_def]

@[simp]
theorem fig2Layer3_swapSet : fig2Layer3.swapSet = {4} := by rfl

@[simp]
theorem fig2Layer3_addSet : fig2Layer3.addSet = ∅ := by rfl

@[simp]
theorem fig2Layer3_allSet : fig2Layer3.allSet = {4} := by
  simp [ABSLayerSpec.allSet_def]

/-- The $(8, 4)$ ABS+ polar code from Figure 2, with frozen set
$\mathcal{F} = \{1, 2, 3, 4\}$ (0-based `{0, 1, 2, 3}`), $\mathcal{I}_S^{(3)} = \{4\}$,
$\mathcal{I}_A^{(3)} = \emptyset$, $\mathcal{I}_S^{(2)} = \emptyset$, and
$\mathcal{I}_A^{(2)} = \{2\}$. -/
def fig2CodeSpec : ABSCodeSpec 3 where
  frozen := {0, 1, 2, 3}
  layer lam := match lam with
    | 2 => fig2Layer2
    | 3 => fig2Layer3
    | n => ABSLayerSpec.empty n

@[simp]
theorem fig2CodeSpec_frozen : fig2CodeSpec.frozen = {0, 1, 2, 3} := by rfl

@[simp]
theorem fig2CodeSpec_layer_two : fig2CodeSpec.layer 2 = fig2Layer2 := by rfl

@[simp]
theorem fig2CodeSpec_layer_three : fig2CodeSpec.layer 3 = fig2Layer3 := by rfl

@[simp]
theorem fig2CodeSpec_layer_zero : fig2CodeSpec.layer 0 = ABSLayerSpec.empty 0 := by rfl

@[simp]
theorem fig2CodeSpec_layer_one : fig2CodeSpec.layer 1 = ABSLayerSpec.empty 1 := by rfl

/-- Non-vacuity witness: `ABSCodeSpec 3` is inhabited by the $(8, 4)$ ABS+ polar code
`fig2CodeSpec`. -/
theorem exists_nonempty_absCodeSpec_three : Nonempty (ABSCodeSpec 3) :=
  ⟨fig2CodeSpec⟩

end Papers.arxiv_2601_10808
