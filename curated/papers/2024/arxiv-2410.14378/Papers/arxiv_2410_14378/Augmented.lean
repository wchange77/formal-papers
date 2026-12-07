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

public import Papers.arxiv_2410_14378.Tessarine
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Hadamard

/-!
# Augmented Tessarine Vectors, Star Product, and Reduced-Dimension Operators

This module formalizes the real-to-augmented unitary transform `𝒯`, Definition 3's componentwise
`⋆` product, and Section 3's multi-sensor stacking and reduced-dimension `𝕋_k` operators for
`arXiv:2410.14378v1`.

## Main declarations

- `Papers.«arxiv-2410.14378».realVec`, `augVec`, `matA`, `matT`: real and augmented tessarine
  vectors and the unitary transformation `matT` (`matTᴴ * matT = 1`, `augVec x = 2 • matT *ᵥ x^r`).
- `Papers.«arxiv-2410.14378».starProd`, `starOne`, `matD`: the componentwise star product
  `x ⋆ y` (Definition 3) and augmented identity `augVec (starProd x y) = matD x *ᵥ augVec y`.
- `Papers.«arxiv-2410.14378».projBlock`, `matBk`, `matTk`, `matUpsilon`, `matUpsilonK`,
  `matDeltaK`, `matC`, `matCk`, `matPi1`, `matPi2`: multi-sensor stacking and reduced-dimension
  `𝕋_k` matrices and exact block formulas for `matTk * diagonal p * matTᴴ`.

## Source correspondence

Source: `template.tex` (`arXiv:2410.14378v1`).

- Augmented transform (`template.tex:312-324`): `realVec`, `augVec`, `matA`, `matT`,
  `matT_conjTranspose_mul`, `augVec_eq_two_mul_matT`.
- Definition 3 and star-product property (`template.tex:369-376`): `starProd`, `starOne`,
  `matD`, `augVec_starProd`.
- Reduced-dimension matrices (`template.tex:481-482, 528-566`): `projBlock`, `matBk`, `matTk`,
  `matUpsilon`, `matUpsilonK`, `matDeltaK`, `matC`, `matCk`, `matPi1`, `matPi2`,
  `matTk_one_diagonal_matT_conjTranspose_eq`, `matTk_two_diagonal_matT_conjTranspose_eq`.
- `𝕋_2` probability pairing (`README.md#formalization-notes`, Entry 1): under the paper's
  definitions of `*` and `η`, block-diagonalization of `matTk 2 * diagonal p * matTᴴ` into
  `[Π_2, 0]` holds under `p_r = p_{η'}` and `p_η = p_{η''}` (with `Π_a = diag(p_r + p_η)`,
  `Π_b = diag(p_r - p_η)`), whereas `p_r = p_η`, `p_{η'} = p_{η''}` leaves a nonzero `(0, 2)`
  entry `(p_r - p_{η'}) / 2` (`matTk_two_diagonal_matT_conjTranspose_entry_zero_two`).
-/

@[expose] public section

open scoped Matrix Kronecker

namespace Papers.arxiv_2410_14378

section AugmentedAndStarProd

variable {ι : Type*}

/-- Real stacked vector `x^r = [x_r^T, x_η^T, x_{η'}^T, x_{η''}^T]^T` of `x : ι → Tessarine`. -/
noncomputable def realVec (x : ι → Tessarine) : Fin 4 × ι → ℝ :=
  fun p ↦ tessarinePart p.1 (x p.2)

/-- Augmented tessarine vector `x̄ = [x^T, x^{*T}, x^{ηT}, x^{η''T}]^T`. -/
noncomputable def augVec (x : ι → Tessarine) : Fin 4 × ι → Tessarine :=
  fun p ↦ conjAt p.1 (x p.2)

/-- Entrywise evaluation of `realVec`. -/
@[simp]
lemma realVec_apply (x : ι → Tessarine) (ν : Fin 4) (i : ι) :
    realVec x (ν, i) = tessarinePart ν (x i) := rfl

/-- Entrywise evaluation of `augVec`. -/
@[simp]
lemma augVec_apply (x : ι → Tessarine) (a : Fin 4) (i : ι) :
    augVec x (a, i) = conjAt a (x i) := rfl

/-- The `4 × 4` tessarine transformation matrix `𝒜`, with `(a, b)` entry
`conjAt a (tessarineUnit b)`. -/
noncomputable def matA : Matrix (Fin 4) (Fin 4) Tessarine :=
  Matrix.of fun a b ↦ conjAt a (tessarineUnit b)

/-- Entrywise evaluation of `matA`. -/
@[simp]
lemma matA_apply (a b : Fin 4) : matA a b = conjAt a (tessarineUnit b) := rfl

/-- Walsh-Hadamard sign character `χ(a, ν) ∈ {±1}` satisfying
`conjAt a (tessarineUnit ν) = walshSign a ν • tessarineUnit ν`. -/
private def walshSign (a ν : Fin 4) : ℝ :=
  match a.val, ν.val with
  | 0, _ => 1
  | _, 0 => 1
  | 1, 1 => -1 | 1, 2 => 1 | 1, 3 => -1
  | 2, 1 => 1 | 2, 2 => -1 | 2, 3 => -1
  | 3, 1 => -1 | 3, 2 => -1 | 3, 3 => 1
  | _, _ => 1

private lemma conjAt_tessarineUnit (a ν : Fin 4) :
    conjAt a (tessarineUnit ν) = walshSign a ν • tessarineUnit ν := by
  rw [tessarineUnit_eq_mkTessarine]
  fin_cases a <;> fin_cases ν <;>
    (simp only [conjAt_mkTessarine]; simp [walshSign, mkTessarine_def])

private lemma walshSign_mul (a b ν : Fin 4) :
    walshSign a ν * walshSign b ν = walshSign (kleinMul a b) ν := by
  fin_cases a <;> fin_cases b <;> fin_cases ν <;> norm_num [walshSign, kleinMul_def]

private lemma tessarineUnit_mul_star (ν : Fin 4) :
    tessarineUnit ν * star (tessarineUnit ν) = 1 := by
  rw [tessarineUnit_eq_mkTessarine]
  fin_cases ν <;> (simp only [star_mkTessarine]; simp [mkTessarine_def])

private lemma sum_conjAt (x : Tessarine) :
    ∑ a : Fin 4, conjAt a x = (4 : ℝ) • algebraMap ℝ Tessarine (rePart x) := by
  rw [← mkTessarine_parts x, rePart_mkTessarine, Fin.sum_univ_four, algebraMap_eq_mkTessarine]
  simp only [conjAt_zero, conjAt_one, conjAt_two, conjAt_three, AlgEquiv.coe_refl, id_eq,
    tConj_eq_star, star_mkTessarine, tEta_mkTessarine, tEtaDoublePrime_mkTessarine,
    smul_mkTessarine]
  simp only [mkTessarine_def, neg_smul, mul_zero, zero_smul, add_zero]
  module

private lemma rePart_star_tessarineUnit_mul (i j : Fin 4) :
    rePart (star (tessarineUnit i) * tessarineUnit j) = if i = j then 1 else 0 := by
  have he1 : etaPrime * eta = etaDoublePrime := by rw [mul_comm, eta_mul_etaPrime]
  have he2 : etaDoublePrime * etaPrime = eta := by rw [mul_comm, etaPrime_mul_etaDoublePrime]
  fin_cases i <;> fin_cases j <;>
    simp [← tConj_eq_star, he1, he2,
      show tConj eta = -eta by
        simpa [mkTessarine_def] using tConj_mkTessarine 0 1 0 0,
      show tConj etaPrime = etaPrime by
        simpa [mkTessarine_def] using tConj_mkTessarine 0 0 1 0,
      show tConj etaDoublePrime = -etaDoublePrime by
        simpa [mkTessarine_def] using tConj_mkTessarine 0 0 0 1,
      show rePart (1 : Tessarine) = 1 by
        simpa [mkTessarine_def] using rePart_mkTessarine 1 0 0 0,
      show rePart eta = 0 by
        simpa [mkTessarine_def] using rePart_mkTessarine 0 1 0 0,
      show rePart etaPrime = 0 by
        simpa [mkTessarine_def] using rePart_mkTessarine 0 0 1 0,
      show rePart etaDoublePrime = 0 by
        simpa [mkTessarine_def] using rePart_mkTessarine 0 0 0 1]

/-- `𝒜ᴴ * 𝒜 = 4 I₄`. -/
theorem matA_conjTranspose_mul :
    matAᴴ * matA = (4 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) Tessarine) := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
  have hterm : ∀ a : Fin 4,
      matAᴴ i a * matA a j = conjAt a (star (tessarineUnit i) * tessarineUnit j) := fun a ↦ by
    rw [Matrix.conjTranspose_apply, matA_apply, matA_apply, map_mul, conjAt_star]
  simp_rw [hterm, sum_conjAt, rePart_star_tessarineUnit_mul]
  split_ifs <;> simp [mkTessarine_def]

/-- `𝒜 * 𝒜ᴴ = 4 I₄`. -/
theorem matA_mul_conjTranspose :
    matA * matAᴴ = (4 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) Tessarine) := by
  refine Matrix.ext fun a b ↦ ?_
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
  have hterm : ∀ ν : Fin 4,
      matA a ν * matAᴴ ν b = walshSign (kleinMul a b) ν • (1 : Tessarine) := fun ν ↦ by
    rw [Matrix.conjTranspose_apply, matA_apply, matA_apply, conjAt_tessarineUnit,
      conjAt_tessarineUnit, star_smul, star_trivial, smul_mul_smul_comm, walshSign_mul,
      tessarineUnit_mul_star]
  simp_rw [hterm, ← Finset.sum_smul, Fin.sum_univ_four]
  fin_cases a <;> fin_cases b <;>
    simp [walshSign, kleinMul_def] <;>
    norm_num

/-- The unitary transformation matrix `𝒯 = (1/2) 𝒜 ⊗ I_ι`. -/
noncomputable def matT (ι : Type*) [DecidableEq ι] :
    Matrix (Fin 4 × ι) (Fin 4 × ι) Tessarine :=
  (2 : ℝ)⁻¹ • (matA ⊗ₖ (1 : Matrix ι ι Tessarine))

/-- Unfolding lemma for `matT`. -/
lemma matT_def (ι : Type*) [DecidableEq ι] :
    matT ι = (2 : ℝ)⁻¹ • (matA ⊗ₖ (1 : Matrix ι ι Tessarine)) := rfl

/-- Entrywise evaluation of `matT`. -/
@[simp]
lemma matT_apply [DecidableEq ι] (a b : Fin 4) (i j : ι) :
    matT ι (a, i) (b, j) = if i = j then (2 : ℝ)⁻¹ • matA a b else 0 := by
  simp only [matT, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- Left unitarity of `𝒯`: `𝒯ᴴ * 𝒯 = I`. -/
theorem matT_conjTranspose_mul [Fintype ι] [DecidableEq ι] :
    (matT ι)ᴴ * matT ι = 1 := by
  rw [matT_def, Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, matA_conjTranspose_mul, Matrix.one_mul, Matrix.smul_kronecker,
    smul_smul, Matrix.one_kronecker_one]
  norm_num

/-- `𝒯 * 𝒯ᴴ = I`. -/
theorem matT_mul_conjTranspose [Fintype ι] [DecidableEq ι] :
    matT ι * (matT ι)ᴴ = 1 := by
  rw [matT_def, Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, matA_mul_conjTranspose, Matrix.one_mul, Matrix.smul_kronecker,
    smul_smul, Matrix.one_kronecker_one]
  norm_num

/-- Relation `x̄ = 2 𝒯 x^r` between the augmented and real tessarine vectors. -/
theorem augVec_eq_two_mul_matT [Fintype ι] [DecidableEq ι] (x : ι → Tessarine) :
    augVec x = (2 : ℝ) • (matT ι *ᵥ fun p ↦ algebraMap ℝ Tessarine (realVec x p)) := by
  funext ⟨a, i⟩
  simp only [augVec_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    matT_apply, realVec_apply]
  have hinner : ∀ b : Fin 4,
      (∑ j : ι, (if i = j then (2 : ℝ)⁻¹ • matA a b else 0) *
        algebraMap ℝ Tessarine (tessarinePart b (x j))) =
      (2 : ℝ)⁻¹ • (tessarinePart b (x i) • matA a b) := fun b ↦ by
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
      rw [smul_comm]
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  simp_rw [hinner, ← Finset.smul_sum, smul_smul]
  have htwo : (2 : ℝ) * (2 : ℝ)⁻¹ = 1 := by norm_num
  rw [htwo, one_smul]
  have hx := (sum_tessarinePart_smul_unit (x i)).symm
  conv_lhs => rw [hx]
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_smul, matA_apply]

/-- Scalar componentwise `⋆` product of two tessarines. -/
noncomputable def starProdScalar (x y : Tessarine) : Tessarine :=
  mkTessarine (rePart x * rePart y) (etaPart x * etaPart y)
    (etaPrimePart x * etaPrimePart y) (etaDoublePrimePart x * etaDoublePrimePart y)

/-- Definition lemma for `starProdScalar`. -/
lemma starProdScalar_def (x y : Tessarine) :
    starProdScalar x y =
      mkTessarine (rePart x * rePart y) (etaPart x * etaPart y)
        (etaPrimePart x * etaPrimePart y) (etaDoublePrimePart x * etaDoublePrimePart y) := rfl

/-- Componentwise `⋆` product of two tessarine vectors. -/
noncomputable def starProd (x y : ι → Tessarine) : ι → Tessarine :=
  fun i ↦ starProdScalar (x i) (y i)

/-- Entrywise formula for `starProd`. -/
lemma starProd_apply (x y : ι → Tessarine) (i : ι) :
    starProd x y i = starProdScalar (x i) (y i) := rfl

/-- Multiplicative identity `1 + η + η' + η''` for the scalar `⋆` product. -/
noncomputable def starOneScalar : Tessarine := mkTessarine 1 1 1 1

/-- Multiplicative identity vector for `starProd`, whose real representation is all ones. -/
noncomputable def starOne (ι : Type*) : ι → Tessarine := fun _ ↦ starOneScalar

/-- Real components of `starProd x y` are the entrywise products of the real components. -/
@[simp]
theorem realVec_starProd (x y : ι → Tessarine) (p : Fin 4 × ι) :
    realVec (starProd x y) p = realVec x p * realVec y p := by
  rcases p with ⟨ν, i⟩
  fin_cases ν <;> simp [realVec, starProd, starProdScalar]

/-- Real components of `starOne ι` are identically `1`. -/
@[simp]
theorem realVec_starOne (p : Fin 4 × ι) : realVec (starOne ι) p = 1 := by
  rcases p with ⟨ν, i⟩
  fin_cases ν <;> simp [realVec, starOne, starOneScalar]

/-- Real components of `starOne ι - x` equal `1 - realVec x`. -/
@[simp]
theorem realVec_starOne_sub (x : ι → Tessarine) (p : Fin 4 × ι) :
    realVec (starOne ι - x) p = 1 - realVec x p := by
  rcases p with ⟨ν, i⟩
  simp only [realVec_apply, Pi.sub_apply, map_sub]
  have h1 : tessarinePart ν (starOne ι i) = 1 := realVec_starOne (ν, i)
  rw [h1]

/-- `starOne` is a left identity for `starProd`. -/
@[simp]
theorem starProd_starOne_left (x : ι → Tessarine) : starProd (starOne ι) x = x := by
  funext i
  apply tessarine_ext <;>
    simp [starProd, starProdScalar, starOne, starOneScalar]

/-- Augmented diagonal operator `𝒟^x = 𝒯 diag(x^r) 𝒯ᴴ`. -/
noncomputable def matD [Fintype ι] [DecidableEq ι] (x : ι → Tessarine) :
    Matrix (Fin 4 × ι) (Fin 4 × ι) Tessarine :=
  matT ι * Matrix.diagonal (fun p ↦ algebraMap ℝ Tessarine (realVec x p)) * (matT ι)ᴴ

/-- The augmented vector of `x ⋆ y` equals `𝒟^x ȳ`. -/
theorem augVec_starProd [Fintype ι] [DecidableEq ι] (x y : ι → Tessarine) :
    augVec (starProd x y) = matD x *ᵥ augVec y := by
  rw [augVec_eq_two_mul_matT (starProd x y), augVec_eq_two_mul_matT y, matD,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.mul_assoc, Matrix.mul_assoc, matT_conjTranspose_mul, Matrix.mul_one,
    ← Matrix.mulVec_mulVec]
  congr 1
  congr 1
  funext p
  simp [Matrix.mulVec_diagonal, realVec_starProd, map_mul]

end AugmentedAndStarProd

section ReducedOperators

variable {R ι : Type*}

/-- Block projection matrix `[I_{kn}, 0_{kn × (4-k)n}]` selecting the first `k` conjugation
blocks (`k ≤ 4`). -/
noncomputable def projBlock (k : ℕ) (hk : k ≤ 4) (ι : Type*) [DecidableEq ι] :
    Matrix (Fin k × ι) (Fin 4 × ι) Tessarine :=
  Matrix.of fun p q ↦ if Fin.castLE hk p.1 = q.1 ∧ p.2 = q.2 then 1 else 0

/-- Entrywise evaluation of `projBlock`. -/
@[simp]
lemma projBlock_apply (k : ℕ) (hk : k ≤ 4) [DecidableEq ι] (a : Fin k) (i : ι) (b : Fin 4)
    (j : ι) :
    projBlock k hk ι (a, i) (b, j) = if Fin.castLE hk a = b ∧ i = j then 1 else 0 := rfl

/-- Action of `projBlock` on a vector restricts the first index via `Fin.castLE`. -/
@[simp]
theorem projBlock_mulVec (k : ℕ) (hk : k ≤ 4) [Fintype ι] [DecidableEq ι]
    (v : Fin 4 × ι → Tessarine) (a : Fin k) (i : ι) :
    (projBlock k hk ι *ᵥ v) (a, i) = v (Fin.castLE hk a, i) := by
  simp only [Matrix.mulVec, dotProduct, projBlock_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (Fin.castLE hk a)]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Ne.symm hji]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  · intro b _ hba
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [Ne.symm hba]
  · intro ha; exact False.elim (ha (Finset.mem_univ _))

/-- `projBlock * (projBlock)ᵀ = I`. -/
theorem projBlock_mul_transpose (k : ℕ) (hk : k ≤ 4) [Fintype ι] [DecidableEq ι] :
    projBlock k hk ι * (projBlock k hk ι)ᵀ = 1 := by
  refine Matrix.ext fun p q ↦ ?_
  rcases p with ⟨a, i⟩
  rcases q with ⟨b, j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [projBlock_apply, Matrix.transpose_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (Fin.castLE hk a)]
  · rw [Finset.sum_eq_single i]
    · by_cases hab : a = b
      · subst hab
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      · have hne : Fin.castLE hk b ≠ Fin.castLE hk a := fun h ↦
          hab (Fin.ext (by simpa using congrArg Fin.val h)).symm
        simp [hab, hne]
    · intro l _ hli; simp [Ne.symm hli]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  · intro c _ hca
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    simp [Ne.symm hca]
  · intro ha; exact False.elim (ha (Finset.mem_univ _))

/-- Reduced transformation matrix `ℬ_k`, equal to the first `k` rows of `𝒜`. -/
noncomputable def matBk (k : ℕ) (hk : k ≤ 4) : Matrix (Fin k) (Fin 4) Tessarine :=
  Matrix.of fun a b ↦ matA (Fin.castLE hk a) b

/-- Reduced unitary-slice matrix `𝒯_k = (1/2) ℬ_k ⊗ I_ι`. -/
noncomputable def matTk (k : ℕ) (hk : k ≤ 4) (ι : Type*) [DecidableEq ι] :
    Matrix (Fin k × ι) (Fin 4 × ι) Tessarine :=
  (2 : ℝ)⁻¹ • (matBk k hk ⊗ₖ (1 : Matrix ι ι Tessarine))

/-- Entrywise evaluation of `matTk`. -/
@[simp]
lemma matTk_apply (k : ℕ) (hk : k ≤ 4) [DecidableEq ι] (a : Fin k) (i : ι) (b : Fin 4) (j : ι) :
    matTk k hk ι (a, i) (b, j) = if i = j then (2 : ℝ)⁻¹ • matA (Fin.castLE hk a) b else 0 := by
  simp only [matTk, matBk, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.of_apply,
    Matrix.one_apply]
  split_ifs <;> simp

/-- `𝒯_k = [I_{kn}, 0] * 𝒯`. -/
theorem matTk_eq_projBlock_mul_matT (k : ℕ) (hk : k ≤ 4) [Fintype ι] [DecidableEq ι] :
    matTk k hk ι = projBlock k hk ι * matT ι := by
  refine Matrix.ext fun ⟨a, i⟩ ⟨b, j⟩ ↦ ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (Fin.castLE hk a)]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro l _ hli; simp [Ne.symm hli]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  · intro c _ hca
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    simp [Ne.symm hca]
  · intro ha; exact False.elim (ha (Finset.mem_univ _))

/-- Multi-sensor block transformation matrix `Υ = I_R ⊗ 𝒯`. -/
noncomputable def matUpsilon (R ι : Type*) [DecidableEq R] [DecidableEq ι] :
    Matrix (R × Fin 4 × ι) (R × Fin 4 × ι) Tessarine :=
  (1 : Matrix R R Tessarine) ⊗ₖ matT ι

/-- Entrywise formula for `matUpsilon`. -/
lemma matUpsilon_apply (R ι : Type*) [DecidableEq R] [DecidableEq ι]
    (p q : R × Fin 4 × ι) :
    matUpsilon R ι p q = (if p.1 = q.1 then 1 else 0) * matT ι p.2 q.2 := by
  simp [matUpsilon, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- Reduced multi-sensor transformation matrix `Υ_k = I_R ⊗ 𝒯_k`. -/
noncomputable def matUpsilonK (k : ℕ) (hk : k ≤ 4) (R ι : Type*) [DecidableEq R] [DecidableEq ι] :
    Matrix (R × Fin k × ι) (R × Fin 4 × ι) Tessarine :=
  (1 : Matrix R R Tessarine) ⊗ₖ matTk k hk ι

/-- Entrywise formula for `matUpsilonK`. -/
lemma matUpsilonK_apply (k : ℕ) (hk : k ≤ 4) (R ι : Type*) [DecidableEq R] [DecidableEq ι]
    (p : R × Fin k × ι) (q : R × Fin 4 × ι) :
    matUpsilonK k hk R ι p q = (if p.1 = q.1 then 1 else 0) * matTk k hk ι p.2 q.2 := by
  simp [matUpsilonK, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- Multi-sensor block reduction matrix `Δ_k = I_R ⊗ [I_{kn}, 0]`. -/
noncomputable def matDeltaK (k : ℕ) (hk : k ≤ 4) (R ι : Type*) [DecidableEq R] [DecidableEq ι] :
    Matrix (R × Fin k × ι) (R × Fin 4 × ι) Tessarine :=
  (1 : Matrix R R Tessarine) ⊗ₖ projBlock k hk ι

/-- Entrywise formula for `matDeltaK`. -/
lemma matDeltaK_apply (k : ℕ) (hk : k ≤ 4) (R ι : Type*) [DecidableEq R] [DecidableEq ι]
    (p : R × Fin k × ι) (q : R × Fin 4 × ι) :
    matDeltaK k hk R ι p q = (if p.1 = q.1 then 1 else 0) * projBlock k hk ι p.2 q.2 := by
  simp [matDeltaK, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- `Υ_k = Δ_k * Υ`. -/
theorem matUpsilonK_eq_matDeltaK_mul_matUpsilon (k : ℕ) (hk : k ≤ 4)
    [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι] :
    matUpsilonK k hk R ι = matDeltaK k hk R ι * matUpsilon R ι := by
  rw [matUpsilonK, matDeltaK, matUpsilon, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    matTk_eq_projBlock_mul_matT]

/-- `Υᴴ * Υ = I`. -/
theorem matUpsilon_conjTranspose_mul [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι] :
    (matUpsilon R ι)ᴴ * matUpsilon R ι = 1 := by
  rw [matUpsilon, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, matT_conjTranspose_mul, Matrix.one_kronecker_one]

/-- `Υ * Υᴴ = I`. -/
theorem matUpsilon_mul_conjTranspose [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι] :
    matUpsilon R ι * (matUpsilon R ι)ᴴ = 1 := by
  rw [matUpsilon, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, matT_mul_conjTranspose, Matrix.one_kronecker_one]

/-- `Υ_k * Υᴴ = Δ_k`. -/
theorem matUpsilonK_mul_matUpsilon_conjTranspose (k : ℕ) (hk : k ≤ 4)
    [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι] :
    matUpsilonK k hk R ι * (matUpsilon R ι)ᴴ = matDeltaK k hk R ι := by
  rw [matUpsilonK_eq_matDeltaK_mul_matUpsilon, Matrix.mul_assoc, matUpsilon_mul_conjTranspose,
    Matrix.mul_one]

/-- Stacked observation matrix `𝒞 = 1_R ⊗ I_{4n}`. -/
noncomputable def matC (R ι : Type*) [DecidableEq ι] :
    Matrix (R × Fin 4 × ι) (Fin 4 × ι) Tessarine :=
  Matrix.of fun p q ↦ if p.2 = q then 1 else 0

/-- Entrywise formula for `matC`. -/
lemma matC_apply (R ι : Type*) [DecidableEq ι] (p : R × Fin 4 × ι) (q : Fin 4 × ι) :
    matC R ι p q = if p.2 = q then 1 else 0 := rfl

/-- Reduced stacked observation matrix `𝒞_k = 1_R ⊗ I_{kn}`. -/
noncomputable def matCk (k : ℕ) (R ι : Type*) [DecidableEq ι] :
    Matrix (R × Fin k × ι) (Fin k × ι) Tessarine :=
  Matrix.of fun p q ↦ if p.2 = q then 1 else 0

/-- Entrywise formula for `matCk`. -/
lemma matCk_apply (k : ℕ) (R ι : Type*) [DecidableEq ι] (p : R × Fin k × ι) (q : Fin k × ι) :
    matCk k R ι p q = if p.2 = q then 1 else 0 := rfl

/-- `Δ_k * 𝒞 = 𝒞_k * [I_{kn}, 0]`. -/
theorem matDeltaK_mul_matC (k : ℕ) (hk : k ≤ 4)
    [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι] :
    matDeltaK k hk R ι * matC R ι = matCk k R ι * projBlock k hk ι := by
  refine Matrix.ext fun ⟨r, a, i⟩ ⟨b, j⟩ ↦ ?_
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single r]
  · simp only [matDeltaK, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul,
      matC, matCk, Matrix.of_apply]
    rw [Finset.sum_eq_single (b, j)]
    · rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hli; simp [Ne.symm hli]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      · intro c _ hca
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        simp [Ne.symm hca]
      · intro ha; exact False.elim (ha (Finset.mem_univ a))
    · intro q _ hq; simp [hq]
    · intro hbj; exact False.elim (hbj (Finset.mem_univ _))
  · intro r' _ hr'
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    simp [matDeltaK, Matrix.kroneckerMap_apply, Ne.symm hr']
  · intro hr; exact False.elim (hr (Finset.mem_univ r))

/-- Closed-form Walsh-Hadamard entry formula for `(1/4) 𝒜 diag(p) 𝒜ᴴ`. -/
theorem matA_diagonal_matA_conjTranspose_apply (p : Fin 4 → ℝ) (a b : Fin 4) :
    ((4 : ℝ)⁻¹ • (matA * Matrix.diagonal (fun ν ↦ algebraMap ℝ Tessarine (p ν)) * matAᴴ)) a b =
      algebraMap ℝ Tessarine (match (kleinMul a b).val with
        | 0 => (p 0 + p 1 + p 2 + p 3) / 4
        | 1 => (p 0 - p 1 + p 2 - p 3) / 4
        | 2 => (p 0 + p 1 - p 2 - p 3) / 4
        | _ => (p 0 - p 1 - p 2 + p 3) / 4) := by
  rw [Matrix.smul_apply, Matrix.mul_apply]
  have hterm : ∀ ν : Fin 4,
      (matA * Matrix.diagonal (fun μ ↦ algebraMap ℝ Tessarine (p μ))) a ν * matAᴴ ν b =
        (walshSign (kleinMul a b) ν * p ν) • (1 : Tessarine) := fun ν ↦ by
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, matA_apply, matA_apply,
      conjAt_tessarineUnit, conjAt_tessarineUnit, star_smul, star_trivial,
      Algebra.algebraMap_eq_smul_one, smul_mul_smul_comm, mul_one, smul_mul_smul_comm,
      tessarineUnit_mul_star, mul_comm (walshSign a ν) (p ν), mul_assoc,
      walshSign_mul, mul_comm]
  simp_rw [hterm, ← Finset.sum_smul, smul_smul, ← Algebra.algebraMap_eq_smul_one,
    Fin.sum_univ_four]
  congr 1
  generalize kleinMul a b = c
  fin_cases c <;> simp [walshSign] <;> ring

/-- Exact entrywise evaluation of `𝒯 diag(p) 𝒯ᴴ` for any real diagonal vector `p`. -/
theorem matT_diagonal_matT_conjTranspose_apply [Fintype ι] [DecidableEq ι]
    (p : Fin 4 × ι → ℝ) (a b : Fin 4) (i j : ι) :
    (matT ι * Matrix.diagonal (fun q ↦ algebraMap ℝ Tessarine (p q)) * (matT ι)ᴴ) (a, i) (b, j) =
      if i = j then
        algebraMap ℝ Tessarine (match (kleinMul a b).val with
          | 0 => (p (0, i) + p (1, i) + p (2, i) + p (3, i)) / 4
          | 1 => (p (0, i) - p (1, i) + p (2, i) - p (3, i)) / 4
          | 2 => (p (0, i) + p (1, i) - p (2, i) - p (3, i)) / 4
          | _ => (p (0, i) - p (1, i) - p (2, i) + p (3, i)) / 4)
      else 0 := by
  have hmul :
      (matT ι * Matrix.diagonal (fun q ↦ algebraMap ℝ Tessarine (p q)) * (matT ι)ᴴ) (a, i) (b, j) =
        ∑ ν : Fin 4, ∑ l : ι,
          matT ι (a, i) (ν, l) * algebraMap ℝ Tessarine (p (ν, l)) *
            star (matT ι (b, j) (ν, l)) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  rw [hmul]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, matT_apply]
    have hsum :
        (∑ ν : Fin 4, ∑ l : ι,
          (if i = l then (2 : ℝ)⁻¹ • matA a ν else 0) * algebraMap ℝ Tessarine (p (ν, l)) *
            star (if i = l then (2 : ℝ)⁻¹ • matA b ν else 0)) =
        ((4 : ℝ)⁻¹ • (matA * Matrix.diagonal (fun ν ↦ algebraMap ℝ Tessarine (p (ν, i))) *
            matAᴴ)) a b := by
      rw [Matrix.smul_apply, Matrix.mul_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Finset.sum_eq_single i]
      · simp only [↓reduceIte, star_smul, star_trivial, smul_mul_assoc, mul_smul_comm, smul_smul]
        congr 1; norm_num
      · intro l _ hli; simp [Ne.symm hli]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    rw [hsum, matA_diagonal_matA_conjTranspose_apply]
  · simp only [hij, ↓reduceIte, matT_apply]
    refine Finset.sum_eq_zero fun ν _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hil : i = l
    · subst hil; simp [Ne.symm hij]
    · simp [hil]

/-- The `𝕋_1` expected dropout matrix `Π_1 = diag(p_1, …, p_n)`. -/
noncomputable def matPi1 [DecidableEq ι] (p : ι → ℝ) :
    Matrix (Fin 1 × ι) (Fin 1 × ι) Tessarine :=
  Matrix.diagonal fun q ↦ algebraMap ℝ Tessarine (p q.2)

/-- The `𝕋_2` expected dropout matrix `Π_2 = (1/2) [[Π_a, Π_b], [Π_b, Π_a]]` with repaired
`Π_a = diag(p_r + p_η)` and `Π_b = diag(p_r - p_η)`. -/
noncomputable def matPi2 [DecidableEq ι] (p_r p_eta : ι → ℝ) :
    Matrix (Fin 2 × ι) (Fin 2 × ι) Tessarine :=
  Matrix.of fun p q ↦
    if p.2 = q.2 then
      algebraMap ℝ Tessarine (if p.1 = q.1 then (p_r p.2 + p_eta p.2) / 2
        else (p_r p.2 - p_eta p.2) / 2)
    else 0

/-- `matPi1` is Hermitian. -/
theorem matPi1_isHermitian [DecidableEq ι] (p : ι → ℝ) : (matPi1 p).IsHermitian := by
  refine Matrix.ext fun q₁ q₂ ↦ ?_
  by_cases h : q₁ = q₂
  · subst h; simp [matPi1, Matrix.conjTranspose_apply]
  · simp [matPi1, Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne, h, Ne.symm h]

/-- `matPi2` is Hermitian. -/
theorem matPi2_isHermitian [DecidableEq ι] (p_r p_eta : ι → ℝ) :
    (matPi2 p_r p_eta).IsHermitian := by
  refine Matrix.ext fun ⟨a, i⟩ ⟨b, j⟩ ↦ ?_
  simp only [Matrix.conjTranspose_apply, matPi2, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, Ne.symm hab]
  · simp [hij, Ne.symm hij]

/-- Under the `𝕋_1` Bernoulli probability equality `p_{j,r} = p_{j,η} = p_{j,η'} = p_{j,η''}`,
`𝒯_1 diag(p) 𝒯ᴴ = Π_1 * [I_n, 0]`. -/
theorem matTk_one_diagonal_matT_conjTranspose_eq [Fintype ι] [DecidableEq ι]
    (p : Fin 4 × ι → ℝ) (hp : ∀ ν : Fin 4, ∀ i : ι, p (ν, i) = p (0, i)) :
    matTk 1 (by decide) ι * Matrix.diagonal (fun q ↦ algebraMap ℝ Tessarine (p q)) * (matT ι)ᴴ =
      matPi1 (fun i ↦ p (0, i)) * projBlock 1 (by decide) ι := by
  rw [matTk_eq_projBlock_mul_matT, Matrix.mul_assoc, Matrix.mul_assoc]
  refine Matrix.ext fun ⟨a, i⟩ ⟨b, j⟩ ↦ ?_
  have h1 : (projBlock 1 (by decide) ι *
      (matT ι * (Matrix.diagonal (fun q ↦ algebraMap ℝ Tessarine (p q)) * (matT ι)ᴴ)))
      (a, i) (b, j) =
      (matT ι * Matrix.diagonal (fun q ↦ algebraMap ℝ Tessarine (p q)) * (matT ι)ᴴ)
        (Fin.castLE (by decide) a, i) (b, j) := by
    rw [← Matrix.mul_assoc (matT ι), Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (Fin.castLE (by decide) a)]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hli; simp [Ne.symm hli]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    · intro c _ hca
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      simp [Ne.symm hca]
    · intro ha; exact False.elim (ha (Finset.mem_univ _))
  rw [h1, matT_diagonal_matT_conjTranspose_apply]
  have h2 : (matPi1 (fun l ↦ p (0, l)) * projBlock 1 (by decide) ι) (a, i) (b, j) =
      if Fin.castLE (by decide) a = b ∧ i = j then algebraMap ℝ Tessarine (p (0, i)) else 0 := by
    rw [matPi1, Matrix.diagonal_mul, projBlock_apply]
    split_ifs <;> simp
  rw [h2]
  by_cases hij : i = j
  · subst hij
    fin_cases a; fin_cases b <;>
      simp only [Fin.castLE_mk, Fin.mk.injEq, Nat.reduceEqDiff, and_true, ↓reduceIte,
        kleinMul_def, hp 1 i, hp 2 i, hp 3 i]
    · congr 1; ring
    · rw [show (p (0, i) - p (0, i) + p (0, i) - p (0, i)) / 4 = 0 by ring, map_zero]
    · rw [show (p (0, i) + p (0, i) - p (0, i) - p (0, i)) / 4 = 0 by ring, map_zero]
    · rw [show (p (0, i) - p (0, i) - p (0, i) + p (0, i)) / 4 = 0 by ring, map_zero]
  · simp [hij]

/-- Under the repaired `𝕋_2` Bernoulli probability pairing `p_{j,r} = p_{j,η'}` and
`p_{j,η} = p_{j,η''}`, `𝒯_2 diag(p) 𝒯ᴴ = Π_2 * [I_{2n}, 0]`. -/
theorem matTk_two_diagonal_matT_conjTranspose_eq [Fintype ι] [DecidableEq ι]
    (p : Fin 4 × ι → ℝ)
    (hp02 : ∀ i : ι, p (2, i) = p (0, i)) (hp13 : ∀ i : ι, p (3, i) = p (1, i)) :
    matTk 2 (by decide) ι * Matrix.diagonal (fun q ↦ algebraMap ℝ Tessarine (p q)) * (matT ι)ᴴ =
      matPi2 (fun i ↦ p (0, i)) (fun i ↦ p (1, i)) * projBlock 2 (by decide) ι := by
  rw [matTk_eq_projBlock_mul_matT, Matrix.mul_assoc, Matrix.mul_assoc]
  refine Matrix.ext fun ⟨a, i⟩ ⟨b, j⟩ ↦ ?_
  have h1 : (projBlock 2 (by decide) ι *
      (matT ι * (Matrix.diagonal (fun q ↦ algebraMap ℝ Tessarine (p q)) * (matT ι)ᴴ)))
      (a, i) (b, j) =
      (matT ι * Matrix.diagonal (fun q ↦ algebraMap ℝ Tessarine (p q)) * (matT ι)ᴴ)
        (Fin.castLE (by decide) a, i) (b, j) := by
    rw [← Matrix.mul_assoc (matT ι), Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (Fin.castLE (by decide) a)]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hli; simp [Ne.symm hli]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    · intro c _ hca
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      simp [Ne.symm hca]
    · intro ha; exact False.elim (ha (Finset.mem_univ _))
  rw [h1, matT_diagonal_matT_conjTranspose_apply]
  have h2 : (matPi2 (fun l ↦ p (0, l)) (fun l ↦ p (1, l)) * projBlock 2 (by decide) ι)
      (a, i) (b, j) =
      if h : b.val < 2 then
        matPi2 (fun l ↦ p (0, l)) (fun l ↦ p (1, l)) (a, i) (⟨b.val, h⟩, j)
      else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases hb : b.val < 2
    · simp only [hb, ↓reduceDIte]
      rw [Finset.sum_eq_single (⟨b.val, hb⟩ : Fin 2)]
      · rw [Finset.sum_eq_single j]
        · simp only [projBlock_apply, Fin.castLE_mk, Fin.eta, and_self, ↓reduceIte, mul_one]
        · intro l _ hlj; simp [projBlock_apply, hlj]
        · intro hj; exact False.elim (hj (Finset.mem_univ j))
      · intro c _ hc
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        have hne : Fin.castLE (by decide : 2 ≤ 4) c ≠ b := by
          intro h; apply hc; exact Fin.ext (by simpa using congrArg Fin.val h)
        simp [projBlock_apply, hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · simp only [hb, ↓reduceDIte]
      refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
      have hne : Fin.castLE (by decide : 2 ≤ 4) c ≠ b := by
        intro h; exact hb (h ▸ c.isLt)
      simp [projBlock_apply, hne]
  rw [h2]
  by_cases hij : i = j
  · subst hij
    fin_cases a <;> fin_cases b <;>
      simp only [matPi2, Matrix.of_apply, Fin.castLE_mk, Fin.mk.injEq, Nat.reduceEqDiff,
        Nat.reduceLT, ↓reduceIte, ↓reduceDIte, kleinMul_def, Fin.val_zero, Fin.val_two, hp02, hp13]
    · congr 1; ring
    · congr 1; ring
    · rw [show (p (0, i) + p (1, i) - p (0, i) - p (1, i)) / 4 = 0 by ring, map_zero]
    · rw [show (p (0, i) - p (1, i) - p (0, i) + p (1, i)) / 4 = 0 by ring, map_zero]
    · congr 1; ring
    · congr 1; ring
    · rw [show (p (0, i) - p (1, i) - p (0, i) + p (1, i)) / 4 = 0 by ring, map_zero]
    · rw [show (p (0, i) + p (1, i) - p (0, i) - p (1, i)) / 4 = 0 by ring, map_zero]
  · simp [matPi2, hij]

/-- Under the alternative pairing `p_{j,r} = p_{j,η}` and `p_{j,η'} = p_{j,η''}`,
the `(0, 2)` block entry of `𝒯_2 diag(p) 𝒯ᴴ` equals `(p_{j,r} - p_{j,η'}) / 2`, which is nonzero
whenever `p_{j,r} ≠ p_{j,η'}`. -/
theorem matTk_two_diagonal_matT_conjTranspose_entry_zero_two [Fintype ι] [DecidableEq ι]
    (p : Fin 4 × ι → ℝ) (i : ι)
    (hp01 : p (1, i) = p (0, i)) (hp23 : p (3, i) = p (2, i)) :
    (matTk 2 (by decide) ι * Matrix.diagonal (fun q ↦ algebraMap ℝ Tessarine (p q)) * (matT ι)ᴴ)
        (0, i) (2, i) =
      algebraMap ℝ Tessarine ((p (0, i) - p (2, i)) / 2) := by
  rw [matTk_eq_projBlock_mul_matT, Matrix.mul_assoc, Matrix.mul_assoc]
  have h1 : (projBlock 2 (by decide) ι *
      (matT ι * (Matrix.diagonal (fun q ↦ algebraMap ℝ Tessarine (p q)) * (matT ι)ᴴ)))
      (0, i) (2, i) =
      (matT ι * Matrix.diagonal (fun q ↦ algebraMap ℝ Tessarine (p q)) * (matT ι)ᴴ)
        (0, i) (2, i) := by
    rw [← Matrix.mul_assoc (matT ι), Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (0 : Fin 4)]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hli; simp [Ne.symm hli]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    · intro c _ hca
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      simp [Ne.symm hca]
    · intro ha; exact False.elim (ha (Finset.mem_univ _))
  rw [h1, matT_diagonal_matT_conjTranspose_apply]
  have hk : (kleinMul 0 2).val = 2 := rfl
  simp only [↓reduceIte, hk, hp01, hp23]
  congr 1; ring

end ReducedOperators

end Papers.arxiv_2410_14378
