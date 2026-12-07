module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gastón De Boni Rovella, Meryem Benammar,
   "Improved Syndrome-based Neural Decoder for Linear Block Codes", arXiv:2402.13948 (v3),
   https://arxiv.org/abs/2402.13948, DOI: https://doi.org/10.1109/GLOBECOM54140.2023.10436980.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Prime.Basic
public import Papers.arxiv_2402_13948.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Coding.RowOperations

/-!
# Algebraic, Coding-Theoretic, and Architectural Results for SBND

Formalizes the deterministic linear-algebraic and coding-theoretic results of De Boni Rovella
and Benammar (2024), *Improved Syndrome-based Neural Decoder for Linear Block Codes*
(`arXiv:2402.13948v3`).

## Main declarations

* `Papers.arxiv_2402_13948.bpsk_add`, `Papers.arxiv_2402_13948.bpsk_mul_self`,
  `Papers.arxiv_2402_13948.abs_bpsk`, `Papers.arxiv_2402_13948.bin_bpsk_mul`, and
  `Papers.arxiv_2402_13948.bpsk_bin_mul_abs`: group homomorphism and sign-magnitude
  identities relating $\mathbb{F}_2$ addition and BPSK sign multiplication.
* `Papers.arxiv_2402_13948.polarTransform_mul_self`,
  `Papers.arxiv_2402_13948.polarGeneratorMatrix_mul_parityCheck_transpose`,
  `Papers.arxiv_2402_13948.polarCode_isParityCheckMatrix`, and
  `Papers.arxiv_2402_13948.polarCode_isPseudoInverse`: involutory property of
  $\mathrm{P}_{2^m} = \mathrm{F}^{\otimes m}$ and Lemma 1 (polar parity-check matrix and
  explicit pseudo-inverse $\mathrm{V}\mathrm{P}_{2^m}^T \bsm{x}^b$).
* `Papers.arxiv_2402_13948.exists_linearPseudoInverse` and
  `Papers.arxiv_2402_13948.syndrome_pseudoInverse_injective`: existence of a linear
  pseudo-inverse $\mathrm{A}$ for any full-row-rank generator matrix $\mathrm{G}$ and
  injectivity of $\bsm{y}^b \mapsto (\mathrm{H}\bsm{y}^b, \mathrm{A}\bsm{y}^b)$ (Bennatan et
  al. 2018, Lemma 1).
* `Papers.arxiv_2402_13948.exists_standardForm_parityCheck`: row-equivalence of any
  full-row-rank parity-check matrix to standard form without column swaps (Section III.D,
  Hill 1990 Theorem 5.5).
* `Papers.arxiv_2402_13948.sbndDecode_exact_of_accurate_flip`,
  `Papers.arxiv_2402_13948.sbndCodeword_mem_code`,
  `Papers.arxiv_2402_13948.stackedRnn_mem_Icc`, and
  `Papers.arxiv_2402_13948.scaledBinaryCrossEntropy_nonpos`: exact message recovery,
  valid-codeword guarantee, RNN output bounds, and non-positivity of the scaled binary
  cross-entropy objective.

## Source correspondence

* Section I (`Notation`, `Globecom_v2.tex:66`): `bpsk_add`, `bpsk_mul_self`, `bpsk_injective`,
  `bin_bpsk_mul`, `bpsk_bin_mul_abs`, `binVec_abs_injective`.
* Section II.C (`Lemma 1`, `Globecom_v2.tex:120-136`): `polarTransform_mul_self`,
  `polarGeneratorMatrix_mul_parityCheck_transpose`, `polarCode_isParityCheckMatrix`,
  `polarCode_isPseudoInverse`.
* Appendix (`Globecom_v2.tex:320-323`, recalling Bennatan et al. 2018 Lemma 1):
  `exists_linearPseudoInverse`, `syndrome_pseudoInverse_injective`.
* Section III.B–D (`Globecom_v2.tex:154-211`): `sbndDecode_exact_of_accurate_flip`,
  `sbndCodeword_mem_code`, `stackedRnn_mem_Icc`, `exists_standardForm_parityCheck`.
* Section IV.A (`Globecom_v2.tex:248-255`): `scaledBinaryCrossEntropy_nonpos`.
-/

public section

open scoped Matrix Kronecker

namespace Papers.arxiv_2402_13948

private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

/-! ### BPSK and hard-decision binary identities -/

/-- BPSK modulation is a group homomorphism from $(\mathbb{F}_2, +)$ to $(\{\pm 1\}, \cdot)$. -/
@[simp]
theorem bpsk_add (a b : ZMod 2) : bpsk (a + b) = bpsk a * bpsk b := by
  have htwo : (2 : ZMod 2) = 0 := by decide
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl
  · simp
  · simp
  · simp
  · rw [one_add_one_eq_two, htwo, bpsk_zero, bpsk_one]
    norm_num

/-- Every BPSK symbol squares to $+1$. -/
@[simp]
theorem bpsk_mul_self (b : ZMod 2) : bpsk b * bpsk b = 1 := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp

/-- Scalar BPSK modulation is injective. -/
theorem bpsk_injective : Function.Injective bpsk := by
  intro a b h
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl
  · rfl
  · simp at h; norm_num at h
  · simp at h; norm_num at h
  · rfl

/-- Vector BPSK modulation converts $\mathbb{F}_2$-addition into Hadamard multiplication. -/
@[simp]
theorem bpskVec_add {ι : Type*} (u v : ι → ZMod 2) :
    bpskVec (u + v) = hadamard (bpskVec u) (bpskVec v) := by
  ext i
  simp

/-- Componentwise product of a BPSK vector with itself is the all-$1$ vector. -/
@[simp]
theorem bpskVec_mul_self {ι : Type*} (u : ι → ZMod 2) :
    hadamard (bpskVec u) (bpskVec u) = fun _ ↦ 1 := by
  ext i
  simp

/-- Vector BPSK modulation is injective. -/
theorem bpskVec_injective {ι : Type*} : Function.Injective (bpskVec (ι := ι)) := by
  intro u v h
  ext i
  have hi : bpsk (u i) = bpsk (v i) := by
    simpa [bpskVec_apply] using congrFun h i
  exact bpsk_injective hi

/-- Hard-decision slicing inverts scalar BPSK modulation. -/
@[simp]
theorem bin_bpsk (b : ZMod 2) : bin (bpsk b) = b := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl
  · rw [bpsk_zero, bin_of_pos zero_lt_one]
  · rw [bpsk_one, bin_of_nonpos (by norm_num)]

/-- Multiplying a nonzero real number $z$ by $\mathrm{bpsk}(b)$ adds $b \in \mathbb{F}_2$ to its
hard-decision bit $z^b$. -/
theorem bin_bpsk_mul {b : ZMod 2} {z : ℝ} (hz : z ≠ 0) :
    bin (bpsk b * z) = b + bin z := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl
  · rw [bpsk_zero, one_mul, zero_add]
  · rcases lt_trichotomy z 0 with hneg | rfl | hpos
    · have hpos' : 0 < -z := neg_pos.mpr hneg
      rw [bpsk_one, neg_one_mul, bin_of_pos hpos', bin_of_nonpos hneg.le]
      decide
    · exact absurd rfl hz
    · have hneg' : -z ≤ 0 := neg_nonpos.mpr hpos.le
      rw [bpsk_one, neg_one_mul, bin_of_nonpos hneg', bin_of_pos hpos, add_zero]

/-- Vector form of `bin_bpsk_mul`: for $\bsm{y} = \bsm{x}^s \odot \bsm{z}$ with all
$z_i \neq 0$, we have $\bsm{y}^b = \bsm{x}^b \oplus \bsm{z}^b$. -/
theorem binVec_hadamard_bpskVec {ι : Type*} {b : ι → ZMod 2} {z : ι → ℝ}
    (hz : ∀ i, z i ≠ 0) :
    binVec (hadamard (bpskVec b) z) = b + binVec z := by
  ext i
  simp [bin_bpsk_mul (hz i)]

/-- Every BPSK symbol has unit absolute value: $|x^s| = 1$. -/
@[simp]
theorem abs_bpsk (b : ZMod 2) : |bpsk b| = 1 := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp

/-- Multiplying by a BPSK symbol preserves absolute value. -/
theorem abs_bpsk_mul (b : ZMod 2) (z : ℝ) : |bpsk b * z| = |z| := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp

/-- Componentwise BPSK modulation preserves magnitudes: $|\bsm{x}^s \odot \bsm{z}| = |\bsm{z}|$. -/
theorem abs_hadamard_bpskVec {ι : Type*} (b : ι → ZMod 2) (z : ι → ℝ) (i : ι) :
    |hadamard (bpskVec b) z i| = |z i| := by
  rw [hadamard_apply, bpskVec_apply, abs_bpsk_mul]

/-- Sign-magnitude decomposition $y = \mathrm{bpsk}(y^b) |y|$ for every $y \in \mathbb{R}$. -/
@[simp]
theorem bpsk_bin_mul_abs (y : ℝ) : bpsk (bin y) * |y| = y := by
  rcases lt_trichotomy y 0 with hneg | rfl | hpos
  · rw [bin_of_nonpos hneg.le, bpsk_one, abs_of_neg hneg]
    ring
  · simp
  · rw [bin_of_pos hpos, bpsk_zero, abs_of_pos hpos]
    ring

/-- The map $y \mapsto (y^b, |y|)$ is injective on $\mathbb{R}$. -/
theorem bin_abs_injective : Function.Injective (fun y : ℝ ↦ (bin y, |y|)) := by
  intro y₁ y₂ h
  have hb : bin y₁ = bin y₂ := congrArg Prod.fst h
  have ha : |y₁| = |y₂| := congrArg Prod.snd h
  calc
    y₁ = bpsk (bin y₁) * |y₁| := (bpsk_bin_mul_abs y₁).symm
    _ = bpsk (bin y₂) * |y₂| := by rw [hb, ha]
    _ = y₂ := bpsk_bin_mul_abs y₂

/-- The map $\bsm{y} \mapsto (\bsm{y}^b, |\bsm{y}|)$ is injective on $\mathbb{R}^\iota$. -/
theorem binVec_abs_injective {ι : Type*} :
    Function.Injective (fun y : ι → ℝ ↦ (binVec y, fun i ↦ |y i|)) := by
  intro y₁ y₂ h
  ext i
  have h1 : bin (y₁ i) = bin (y₂ i) := by
    simpa [binVec_apply] using congrFun (congrArg Prod.fst h) i
  have h2 : |y₁ i| = |y₂ i| := congrFun (congrArg Prod.snd h) i
  exact bin_abs_injective (Prod.ext h1 h2)

/-! ### Polar code parity-check matrix and pseudo-inverse (Lemma 1) -/

/-- Arıkan's kernel $\mathrm{F}$ is involutory over $\mathbb{F}_2$:
$\mathrm{F}^2 = \mathrm{I}_2$. -/
@[simp]
theorem arikanKernel_mul_self : arikanKernel * arikanKernel = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, arikanKernel_apply, Matrix.one_apply] <;>
    decide

private theorem reindex_mul_reindex {α β R : Type*} [Fintype α] [Fintype β]
    [NonUnitalNonAssocSemiring R] (e : α ≃ β) (A B : Matrix α α R) :
    Matrix.reindex e e A * Matrix.reindex e e B = Matrix.reindex e e (A * B) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun k ↦ A (e.symm i) k * B k (e.symm j))

private theorem kronecker_mul_kronecker {α β R : Type*}
    [Fintype α] [Fintype β] [CommSemiring R] (A C : Matrix α α R) (B D : Matrix β β R) :
    (A ⊗ₖ B) * (C ⊗ₖ D) = (A * C) ⊗ₖ (B * D) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
  ring

private theorem reindex_one {α β R : Type*} [DecidableEq α] [DecidableEq β] [Zero R] [One R]
    (e : α ≃ β) :
    Matrix.reindex e e (1 : Matrix α α R) = 1 := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply,
    e.symm.injective.eq_iff]

/-- The $m$-th Kronecker power $\mathrm{P}_{2^m} = \mathrm{F}^{\otimes m}$ is involutory
over $\mathbb{F}_2$: $\mathrm{P}_{2^m}^2 = \mathrm{I}_{2^m}$. -/
theorem polarTransform_mul_self : ∀ m : ℕ, polarTransform m * polarTransform m = 1
  | 0 => by simp [polarTransform_zero]
  | m + 1 => by
      rw [polarTransform_succ, reindex_mul_reindex, kronecker_mul_kronecker,
        polarTransform_mul_self m, arikanKernel_mul_self, Matrix.one_kronecker_one,
        reindex_one]

/-- The polar transform $\mathrm{P}_{2^m}$ is invertible over $\mathbb{F}_2$. -/
theorem polarTransform_isUnit (m : ℕ) : IsUnit (polarTransform m) :=
  ⟨⟨polarTransform m, polarTransform m, polarTransform_mul_self m,
    polarTransform_mul_self m⟩, rfl⟩

/-- The row-selection matrix $\mathrm{V}$ satisfies $\mathrm{V}\mathrm{V}^T = \mathrm{I}_k$. -/
theorem polarRowSelector_mul_transpose {k n : ℕ} (ιA : Fin k ↪ Fin n) :
    polarRowSelector ιA * (polarRowSelector ιA)ᵀ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum :
      ∑ l : Fin n, polarRowSelector ιA i l * (polarRowSelector ιA)ᵀ l j =
        ∑ l : Fin n, if l = ιA i then (if l = ιA j then (1 : ZMod 2) else 0) else 0 := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases h1 : l = ιA i <;> by_cases h2 : l = ιA j <;>
      simp [Matrix.transpose_apply, h1, h2, eq_comm]
  rw [hsum, Finset.sum_ite_eq' Finset.univ (ιA i)]
  simp [ιA.injective.eq_iff]

/-- **Lemma 1 (1), orthogonality** (`Globecom_v2.tex:122, 127`): for disjoint information and
frozen index embeddings $\iota_{\mathcal{A}}$ and $\iota_{\mathcal{A}^c}$, the polar generator
matrix $\mathrm{G} = \mathrm{V}\mathrm{P}_{2^m}$ and parity-check matrix $\mathrm{H}$ satisfy
$\mathrm{G}\mathrm{H}^T = 0$. -/
theorem polarGeneratorMatrix_mul_parityCheck_transpose (m : ℕ) {k : ℕ}
    (ιA : Fin k ↪ Fin (2 ^ m)) (ιAc : Fin (2 ^ m - k) ↪ Fin (2 ^ m))
    (hdisj : ∀ (i : Fin k) (r : Fin (2 ^ m - k)), ιA i ≠ ιAc r) :
    polarGeneratorMatrix m ιA * (polarParityCheckMatrix m ιAc)ᵀ = 0 := by
  ext i r
  rw [polarGeneratorMatrix_def, Matrix.mul_assoc, Matrix.mul_apply, Matrix.zero_apply]
  have hrow : ∀ j : Fin (2 ^ m),
      ((polarTransform m) * (polarParityCheckMatrix m ιAc)ᵀ) j r =
        if j = ιAc r then (1 : ZMod 2) else 0 := by
    intro j
    rw [Matrix.mul_apply]
    have hprod : (polarTransform m * polarTransform m) j (ιAc r) =
        (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) (ZMod 2)) j (ιAc r) := by
      rw [polarTransform_mul_self m]
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hprod
  have hsum :
      ∑ x : Fin (2 ^ m),
        polarRowSelector ιA i x *
          ((polarTransform m) * (polarParityCheckMatrix m ιAc)ᵀ) x r =
      ∑ x : Fin (2 ^ m), if x = ιAc r then polarRowSelector ιA i x else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hrow x]
    split_ifs <;> simp
  rw [hsum, Finset.sum_ite_eq' Finset.univ (ιAc r)]
  simp [hdisj i r]

/-- **Lemma 1 (1), parity-check matrix** (`Globecom_v2.tex:122`): for disjoint information and
frozen index embeddings $\iota_{\mathcal{A}}$ and $\iota_{\mathcal{A}^c}$, $\mathrm{H}$ is a
parity-check matrix for the polar code $\mathcal{C} = \mathrm{G}.\mathrm{generatedBy}$. -/
theorem polarCode_isParityCheckMatrix (m : ℕ) {k : ℕ}
    (ιA : Fin k ↪ Fin (2 ^ m)) (ιAc : Fin (2 ^ m - k) ↪ Fin (2 ^ m))
    (hdisj : ∀ (i : Fin k) (r : Fin (2 ^ m - k)), ιA i ≠ ιAc r) :
    (polarGeneratorMatrix m ιA).generatedBy.IsParityCheckMatrix
      (polarParityCheckMatrix m ιAc) := by
  rw [TauCeti.LinearCode.isParityCheckMatrix_def]
  have hle :
      (polarGeneratorMatrix m ιA).generatedBy ≤ (polarParityCheckMatrix m ιAc).checkedBy := by
    rw [Matrix.generatedBy_le_checkedBy_iff]
    have h := congrArg Matrix.transpose
      (polarGeneratorMatrix_mul_parityCheck_transpose m ιA ιAc hdisj)
    simpa [Matrix.transpose_mul] using h
  have hk_le : k ≤ 2 ^ m := by
    simpa using Fintype.card_le_of_injective ιA ιA.injective
  have hsum_eq_vecMul : ∀ {p q : ℕ} (g : Fin p → ZMod 2) (M : Matrix (Fin p) (Fin q) (ZMod 2)),
      (∑ i : Fin p, g i • M.row i) = g ᵥ* M := by
    intro p q g M
    ext j
    simp [Matrix.vecMul, dotProduct]
  have hV_li : LinearIndependent (ZMod 2) (polarRowSelector ιA).row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [hsum_eq_vecMul] at hg
    have hmul : (g ᵥ* polarRowSelector ιA) (ιA i) = 0 := congrFun hg (ιA i)
    simpa [Matrix.vecMul, dotProduct, ιA.injective.eq_iff] using hmul
  have hW_li : LinearIndependent (ZMod 2) (polarRowSelector ιAc).row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg r
    rw [hsum_eq_vecMul] at hg
    have hmul : (g ᵥ* polarRowSelector ιAc) (ιAc r) = 0 := congrFun hg (ιAc r)
    simpa [Matrix.vecMul, dotProduct, ιAc.injective.eq_iff] using hmul
  have hG_li : LinearIndependent (ZMod 2) (polarGeneratorMatrix m ιA).row := by
    rw [polarGeneratorMatrix_def, Fintype.linearIndependent_iff]
    intro g hg
    rw [hsum_eq_vecMul] at hg
    have hmul0 : g ᵥ* polarRowSelector ιA = 0 := by
      calc
        g ᵥ* polarRowSelector ιA
          = (g ᵥ* polarRowSelector ιA) ᵥ* (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) (ZMod 2)) :=
            (Matrix.vecMul_one _).symm
        _ = (g ᵥ* polarRowSelector ιA) ᵥ* (polarTransform m * polarTransform m) := by
            rw [polarTransform_mul_self m]
        _ = ((g ᵥ* polarRowSelector ιA) ᵥ* polarTransform m) ᵥ* polarTransform m :=
            (Matrix.vecMul_vecMul _ _ _).symm
        _ = 0 ᵥ* polarTransform m :=
            congrArg (· ᵥ* polarTransform m) ((Matrix.vecMul_vecMul _ _ _).trans hg)
        _ = 0 := Matrix.zero_vecMul _
    exact Fintype.linearIndependent_iff.mp hV_li g (by rw [hsum_eq_vecMul]; exact hmul0)
  have hH_eq : polarParityCheckMatrix m ιAc =
      polarRowSelector ιAc * (polarTransform m)ᵀ := by
    ext r j
    rw [Matrix.mul_apply, polarParityCheckMatrix_apply]
    have hsum :
        ∑ l : Fin (2 ^ m), polarRowSelector ιAc r l * (polarTransform m)ᵀ l j =
          ∑ l : Fin (2 ^ m), if l = ιAc r then polarTransform m j l else 0 := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp [Matrix.transpose_apply, eq_comm]
    rw [hsum, Finset.sum_ite_eq' Finset.univ (ιAc r)]
    simp
  have hH_li : LinearIndependent (ZMod 2) (polarParityCheckMatrix m ιAc).row := by
    rw [hH_eq, Fintype.linearIndependent_iff]
    intro g hg
    rw [hsum_eq_vecMul] at hg
    have hPT_mul : (polarTransform m)ᵀ * (polarTransform m)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, polarTransform_mul_self m, Matrix.transpose_one]
    have hmul0 : g ᵥ* polarRowSelector ιAc = 0 := by
      calc
        g ᵥ* polarRowSelector ιAc
          = (g ᵥ* polarRowSelector ιAc) ᵥ* (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) (ZMod 2)) :=
            (Matrix.vecMul_one _).symm
        _ = (g ᵥ* polarRowSelector ιAc) ᵥ* ((polarTransform m)ᵀ * (polarTransform m)ᵀ) := by
            rw [hPT_mul]
        _ = ((g ᵥ* polarRowSelector ιAc) ᵥ* (polarTransform m)ᵀ) ᵥ* (polarTransform m)ᵀ :=
            (Matrix.vecMul_vecMul _ _ _).symm
        _ = 0 ᵥ* (polarTransform m)ᵀ :=
            congrArg (· ᵥ* (polarTransform m)ᵀ) ((Matrix.vecMul_vecMul _ _ _).trans hg)
        _ = 0 := Matrix.zero_vecMul _
    exact Fintype.linearIndependent_iff.mp hW_li g (by rw [hsum_eq_vecMul]; exact hmul0)
  have hG_finrank : Module.finrank (ZMod 2) (polarGeneratorMatrix m ιA).generatedBy = k := by
    have h := TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (Matrix.isGeneratorMatrix_generatedBy (polarGeneratorMatrix m ιA)) hG_li
    simpa using h.symm
  have hH_le_dim :
      Module.finrank (ZMod 2) (polarParityCheckMatrix m ιAc).checkedBy ≤ 2 ^ m := by
    simp
  have hH_finrank :
      Module.finrank (ZMod 2) (polarParityCheckMatrix m ιAc).checkedBy = 2 ^ m - (2 ^ m - k) := by
    have h :=
      TauCeti.LinearCode.card_eq_card_sub_finrank_of_isParityCheckMatrix_of_linearIndependent
        (Matrix.isParityCheckMatrix_checkedBy (polarParityCheckMatrix m ιAc)) hH_li
    simp only [Fintype.card_fin] at h
    omega
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  rw [hG_finrank, hH_finrank]
  omega

/-- **Lemma 1 (2)** (`Globecom_v2.tex:123`): if $\bsm{x}^b = \mathrm{G}^T \bsm{u}^b$, then
$\bsm{u}^b = \mathrm{V}\mathrm{P}_{2^m}^T \bsm{x}^b$, so `polarPseudoInverse m ιA` is a valid
pseudo-inverse for the $(2^m, k)$ polar code generated by $\mathrm{G}$. -/
theorem polarCode_isPseudoInverse (m : ℕ) {k : ℕ} (ιA : Fin k ↪ Fin (2 ^ m)) :
    IsPseudoInverse (polarGeneratorMatrix m ιA) (polarPseudoInverse m ιA) := by
  rw [isPseudoInverse_iff]
  intro u
  rw [polarPseudoInverse_def, encodeLinear_def, polarGeneratorMatrix_def,
    Matrix.mulVec_mulVec, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (polarTransform m)ᵀ, ← Matrix.transpose_mul,
    polarTransform_mul_self m, Matrix.transpose_one, Matrix.one_mul,
    polarRowSelector_mul_transpose ιA, Matrix.one_mulVec]

/-! ### Linear pseudo-inverse existence and joint map injectivity (Bennatan et al. 2018) -/

/-- **Bennatan et al. (2018), Lemma 1 (1)** (`Globecom_v2.tex:321`): for any full-row-rank
generator matrix $\mathrm{G} : \mathrm{Matrix}\ (\mathrm{Fin}\ k)\ (\mathrm{Fin}\ n)\ F$ over a
field $F$, there exists a $k \times n$ matrix $\mathrm{A}$ such that $\mathrm{A}\mathrm{G}^T =
\mathrm{I}_k$. -/
theorem exists_linearPseudoInverse {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (hG : LinearIndependent F G.row) :
    ∃ A : Matrix (Fin k) (Fin n) F, A * Gᵀ = 1 := by
  have hcol : LinearIndependent F Gᵀ.col := by
    simpa [Matrix.col_transpose] using hG
  have hinj : Function.Injective Gᵀ.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hu
    refine funext (Fintype.linearIndependent_iff.mp hcol u ?_)
    ext j
    have hj := congrFun hu j
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hj
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective Gᵀ.mulVecLin
    (LinearMap.ker_eq_bot.mpr hinj)
  refine ⟨LinearMap.toMatrix' L, ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
  exact hL

/-- **Bennatan et al. (2018), Lemma 1 (2)** (`Globecom_v2.tex:322`): if $\mathrm{H}$ is a
parity-check matrix for $\mathcal{C} = \mathrm{G}.\mathrm{generatedBy}$ and $\mathrm{A}$ is a
linear pseudo-inverse satisfying $\mathrm{A}\mathrm{G}^T = \mathrm{I}_k$, then the stacked map
$\bsm{y}^b \mapsto (\mathrm{H}\bsm{y}^b, \mathrm{A}\bsm{y}^b)$ is injective. -/
theorem syndrome_pseudoInverse_injective {F : Type*} [Field F] {m k n : ℕ}
    {G : Matrix (Fin k) (Fin n) F} {H : Matrix (Fin m) (Fin n) F}
    {A : Matrix (Fin k) (Fin n) F}
    (hH : G.generatedBy.IsParityCheckMatrix H) (hA : A * Gᵀ = 1) :
    Function.Injective (fun y : Fin n → F ↦ (H *ᵥ y, A *ᵥ y)) := by
  have hlin : Function.Injective (H.mulVecLin.prod A.mulVecLin) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    rw [LinearMap.mem_ker, LinearMap.prod_apply, Prod.mk_eq_zero] at hy
    obtain ⟨hHy, hAy⟩ := hy
    have hyC : y ∈ G.generatedBy :=
      (TauCeti.LinearCode.isParityCheckMatrix_iff_mem.mp hH y).mpr hHy
    obtain ⟨u, rfl⟩ := Matrix.mem_generatedBy_iff.mp hyC
    have hu : u = 0 := by
      calc
        u = (1 : Matrix (Fin k) (Fin k) F) *ᵥ u := (Matrix.one_mulVec u).symm
        _ = (A * Gᵀ) *ᵥ u := by rw [hA]
        _ = A *ᵥ (Gᵀ *ᵥ u) := (Matrix.mulVec_mulVec u A Gᵀ).symm
        _ = A *ᵥ (u ᵥ* G) := by rw [Matrix.mulVec_transpose]
        _ = 0 := hAy
    rw [hu, Matrix.zero_vecMul]
  exact hlin

/-! ### Parity-check matrix standardization (Section III.D, Hill 1990 Theorem 5.5) -/

/-- **Section III.D (`Globecom_v2.tex:206-211`, Hill 1990 Theorem 5.5)**: any full-row-rank
$m \times n$ parity-check matrix $\mathrm{H}$ over a field $F$ can be reduced by left
multiplication by an invertible $m \times m$ matrix $\mathrm{P}$ (without column swaps) to a
matrix $\mathrm{H}' = \mathrm{P}\mathrm{H}$ containing $\mathrm{I}_m$ as a column submatrix,
having standard form $(\mathrm{I}_m \mid \mathrm{S}_r)$ up to a column permutation, and
preserving both the row space and the checked linear code. -/
theorem exists_standardForm_parityCheck {F : Type*} [Field F] {m n : ℕ}
    (H : Matrix (Fin m) (Fin n) F) (hH : LinearIndependent F H.row) :
    ∃ (P : (Matrix (Fin m) (Fin m) F)ˣ) (hm : m ≤ n),
      HasIdentitySubmatrix (P.val * H) ∧
      IsStandardForm hm (P.val * H) ∧
      (P.val * H).generatedBy = H.generatedBy ∧
      (P.val * H).checkedBy = H.checkedBy := by
  have hm : m ≤ n := by
    simpa using hH.fintype_card_le_finrank
  have hH_finrank : Module.finrank F H.generatedBy = m := by
    have h := TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (Matrix.isGeneratorMatrix_generatedBy H) hH
    simpa using h.symm
  have hspan : Submodule.span F (Set.range H.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hrange : Set.range H.col = Set.range Hᵀ.row := by
      ext v
      simp [Matrix.row_transpose]
    rw [hrange, ← Matrix.generatedBy_eq_span_rows, Matrix.finrank_generatedBy,
      Matrix.rank_transpose, ← Matrix.finrank_generatedBy, hH_finrank]
    simp
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent F (Set.range H.col)
  have hs_fin : s.Finite := (Set.finite_range H.col).subset hs_sub
  have : Fintype s := hs_fin.fintype
  let b : Module.Basis s F (Fin m → F) :=
    Module.Basis.mk hs_li (by
      have htop : (⊤ : Submodule F (Fin m → F)) ≤ Submodule.span F s := by
        rw [← hspan, ← hs_span]
      simpa using htop)
  have hcard : Fintype.card s = m := by
    have h := Module.finrank_eq_card_basis b
    rw [Module.finrank_fin_fun] at h
    exact h.symm
  let eIdx : Fin m ≃ s := Fintype.equivOfCardEq (by simp [hcard])
  have hchoose : ∀ i : Fin m, ∃ j : Fin n, H.col j = (eIdx i).1 := by
    intro i
    exact hs_sub (eIdx i).2
  choose f hf using hchoose
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ h
    have h1 : (eIdx i₁).1 = (eIdx i₂).1 := by
      rw [← hf i₁, ← hf i₂, h]
    exact eIdx.injective (Subtype.ext h1)
  let cols : Fin m ↪ Fin n := ⟨f, hf_inj⟩
  let M : Matrix (Fin m) (Fin m) F := Matrix.of fun i j ↦ H i (cols j)
  have hM_col : LinearIndependent F M.col := by
    have hcols_eq : M.col = fun j ↦ b (eIdx j) := by
      ext j i
      have hji : H.col (f j) i = (eIdx j).1 i := congrFun (hf j) i
      simpa [M, cols, b] using hji
    rw [hcols_eq]
    exact b.linearIndependent.comp eIdx eIdx.injective
  have hM_inj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hu
    refine funext (Fintype.linearIndependent_iff.mp hM_col u ?_)
    ext i
    have hi := congrFun hu i
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hi
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective M.mulVecLin
    (LinearMap.ker_eq_bot.mpr hM_inj)
  have hPM_eq : LinearMap.toMatrix' L * M = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
    exact hL
  have hMP_eq : M * LinearMap.toMatrix' L = 1 :=
    mul_eq_one_comm.mp hPM_eq
  let P : (Matrix (Fin m) (Fin m) F)ˣ :=
    ⟨LinearMap.toMatrix' L, M, hPM_eq, hMP_eq⟩
  refine ⟨P, hm, ?_, ?_, ?_, ?_⟩
  · rw [hasIdentitySubmatrix_iff]
    refine ⟨cols, fun i j ↦ ?_⟩
    have hPM : (P.val * M) i j = (1 : Matrix (Fin m) (Fin m) F) i j := by rw [hPM_eq]
    simpa [P, M, Matrix.mul_apply, Matrix.one_apply] using hPM
  · rw [isStandardForm_iff]
    have hrange_card : Fintype.card ↑(Set.range cols) = m := by
      rw [Set.card_range_of_injective cols.injective, Fintype.card_fin]
    have hcomp_card : Fintype.card ↑(Set.range cols)ᶜ = n - m := by
      rw [Fintype.card_compl_set, Fintype.card_fin, hrange_card]
    let eComp : Fin (n - m) ≃ ↑(Set.range cols)ᶜ :=
      Fintype.equivOfCardEq (by simp [hcomp_card])
    let eSum : Fin m ⊕ Fin (n - m) ≃ Fin n :=
      ((Equiv.ofInjective cols cols.injective).sumCongr eComp).trans
        (Equiv.Set.sumCompl (Set.range cols))
    let eFin : Fin m ⊕ Fin (n - m) ≃ Fin n :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hm))
    let σ : Equiv.Perm (Fin n) := eFin.symm.trans eSum
    refine ⟨σ, fun i j ↦ ?_⟩
    have hσ : σ (Fin.castLE hm j) = cols j := by
      have hcast : eFin.symm (Fin.castLE hm j) = Sum.inl j := by
        apply eFin.injective
        ext
        simp [eFin, finSumFinEquiv_apply_left]
      simp [σ, hcast, eSum]
    rw [hσ]
    have hPM : (P.val * M) i j = (1 : Matrix (Fin m) (Fin m) F) i j := by rw [hPM_eq]
    simpa [P, M, Matrix.mul_apply, Matrix.one_apply] using hPM
  · exact Matrix.generatedBy_mul_eq_of_isUnit P.val H P.isUnit
  · exact Matrix.checkedBy_mul_of_isUnit P.isUnit H

/-! ### SBND decoder recovery, codeword validity, RNN bounds, and training loss -/

/-- When the neural estimator predicts the exact bit-flip pattern
$\bsm{\hat{w}}^b = \bsm{w}^b = \bsm{\tilde{u}}^b \oplus \bsm{u}^b$, the SBND decoder recovers
the exact transmitted message $\bsm{\hat{u}}^b = \bsm{u}^b$. -/
theorem sbndDecode_exact_of_accurate_flip {m n k : ℕ}
    (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (pinv : (Fin n → ZMod 2) → (Fin k → ZMod 2))
    (estimator : (Fin n ⊕ Fin m → ℝ) → (Fin k → ℝ))
    (y : Fin n → ℝ) (u : Fin k → ZMod 2)
    (hflip : binVec (estimator (sbndInput H y)) = messageFlipBin u (noisyMessage pinv y)) :
    sbndDecode H pinv estimator y = u := by
  rw [sbndDecode_def, hflip, messageFlipBin_def]
  ext i
  simp only [Pi.add_apply]
  rcases zmod2_eq_zero_or_one (noisyMessage pinv y i) with h | h <;>
    rcases zmod2_eq_zero_or_one (u i) with hu | hu <;>
    rw [h, hu] <;> decide

/-- Re-encoding the SBND output $\bsm{\hat{u}}^b$ with $\mathrm{G}$ always produces a valid
codeword in $\mathcal{C} = \mathrm{G}.\mathrm{generatedBy}$, ruling out invalid decoder outputs
(`Globecom_v2.tex:154`). -/
theorem sbndCodeword_mem_code {m n k : ℕ}
    (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (pinv : (Fin n → ZMod 2) → (Fin k → ZMod 2))
    (estimator : (Fin n ⊕ Fin m → ℝ) → (Fin k → ℝ))
    (y : Fin n → ℝ) :
    encodeLinear G (sbndDecode H pinv estimator y) ∈ G.generatedBy := by
  rw [Matrix.mem_generatedBy_iff]
  refine ⟨sbndDecode H pinv estimator y, ?_⟩
  rw [encodeLinear_def, Matrix.mulVec_transpose]

private theorem tanh_mem_Icc (z : ℝ) : Real.tanh z ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hpos : 0 < (Real.exp z + Real.exp (-z)) / 2 := by
    linarith [Real.exp_pos z, Real.exp_pos (-z)]
  rw [Set.mem_Icc, le_div_iff₀ hpos, div_le_iff₀ hpos]
  constructor <;> linarith [Real.exp_pos z, Real.exp_pos (-z)]

/-- Every output entry of the stacked GRU estimator lies in $[-1, 1]$ (`Globecom_v2.tex:204`). -/
theorem stackedRnn_mem_Icc {dIn dH k : ℕ}
    (step : ℕ → (Fin dH → ℝ) → (Fin dH → ℝ) → Fin dH → ℝ)
    (Wout : Matrix (Fin k) (Fin dH) ℝ) (bout : Fin k → ℝ)
    (D T : ℕ) (x0 : Fin dIn → ℝ) (embed : (Fin dIn → ℝ) → Fin dH → ℝ)
    (i : Fin k) :
    stackedRnn step Wout bout D T x0 embed i ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [stackedRnn_def]
  exact tanh_mem_Icc _

/-- The scaled binary cross-entropy training objective $L(\bsm{w}^s, \bsm{\hat{w}}^s)$ is
non-positive for target signs $w_i \in [-1, 1]$ and predictions $\hat{w}_i \in (-1, 1)$. -/
theorem scaledBinaryCrossEntropy_nonpos {k : ℕ} (w wHat : Fin k → ℝ)
    (hw : ∀ i, w i ∈ Set.Icc (-1 : ℝ) 1)
    (hwHat : ∀ i, wHat i ∈ Set.Ioo (-1 : ℝ) 1) :
    scaledBinaryCrossEntropy w wHat ≤ 0 := by
  rw [scaledBinaryCrossEntropy_def, binaryCrossEntropy_def]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  have ha0 : 0 ≤ (1 - w i) / 2 := by linarith [(hw i).2]
  have ha1 : 0 ≤ 1 - (1 - w i) / 2 := by linarith [(hw i).1]
  have hb0 : 0 < (1 - wHat i) / 2 := by linarith [(hwHat i).2]
  have hb1 : 0 < 1 - (1 - wHat i) / 2 := by linarith [(hwHat i).1]
  have hlog1 : Real.log ((1 - wHat i) / 2) ≤ 0 := Real.log_nonpos hb0.le (by linarith [(hwHat i).1])
  have hlog2 : Real.log (1 - (1 - wHat i) / 2) ≤ 0 :=
    Real.log_nonpos hb1.le (by linarith [(hwHat i).2])
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha0 hlog1)
    (mul_nonpos_of_nonneg_of_nonpos ha1 hlog2)

end Papers.arxiv_2402_13948
