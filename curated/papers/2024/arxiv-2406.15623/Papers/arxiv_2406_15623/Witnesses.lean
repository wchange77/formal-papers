module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Truman Hickok and Sriram Nagaraj,
   "Marrying Compressed Sensing and Deep Signal Separation", arXiv:2406.15623 (v1, 2024-06-21),
   https://arxiv.org/abs/2406.15623v1. Original paper copyright (c) 2024 Truman Hickok and Sriram
   Nagaraj, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Papers.arxiv_2406_15623.Defs

/-!
# Intended-Domain Compressive Separation Witnesses and Sharpness Counterexamples

This module constructs concrete Euclidean witnesses inhabiting the full compressive blind signal
separation model of Truman Hickok and Sriram Nagaraj, *Marrying Compressed Sensing and Deep Signal
Separation* (`arXiv:2406.15623v1`), at $50\%$ sensing rate ($D = 4$, $d = 2$, $k = 2$, $N = 2$),
together with Euclidean counterexamples documenting the statement discrepancies recorded in
`README.md#formalization-notes`:

1. **Concrete $50\%$-rate compressive signal separation witness ($D = 4$, $d = 2$, $k = 2$,
   $N = 2$)**: an involutive sparsifying basis (`Papers.arxiv_2406_15623.bssSparsifyingBasis`), a
   coordinate-projection sensing matrix (`Papers.arxiv_2406_15623.bssSensingMatrix`) acting
   homomorphically with respect to Hadamard mixing
   (`Papers.arxiv_2406_15623.isSensingHom_bssSensingMatrix`), a linearly independent $2$-signal
   dictionary (`Papers.arxiv_2406_15623.bssDictionary`) whose members have exact sparsity $2$ in
   `Papers.arxiv_2406_15623.bssSparsifyingBasis`, a linear perfect reconstructor
   (`Papers.arxiv_2406_15623.bssPerfectReconstructor`), a globally $5$-Lipschitz affine canonical
   separator (`Papers.arxiv_2406_15623.bssCanonicalSeparator`), an exact rank-$1$-latent
   two-branch autoencoder realization
   (`Papers.arxiv_2406_15623.twoBranchAutoencoder_bss_eq_compressedSeparator`), an explicit
   $\varepsilon$-accurate Lipschitz-regularized imperfect reconstructor
   (`Papers.arxiv_2406_15623.bssPerturbedReconstructor`), and their joint inhabitation theorem
   (`Papers.arxiv_2406_15623.exists_joint_compressive_bss_witness`).
2. **Ordered vs commutative separation impossibility**: for $k \ge 2$ and any commutative
   associative mixing operator satisfying `Papers.arxiv_2406_15623.IsMixingOp`, no single-valued map
   achieves ordered separation `Papers.arxiv_2406_15623.IsOrderedSeparator` once two dictionary
   signals are distinct (`Papers.arxiv_2406_15623.not_exists_isOrderedSeparator_of_comm`,
   `Papers.arxiv_2406_15623.not_exists_isOrderedSeparator_bssDictionary`).
3. **Off-manifold non-uniqueness and Moore–Penrose distinctness in compressed oracle Converse**:
   compressed canonical separation oracles agree with
   `Papers.arxiv_2406_15623.compressedSeparator` on
   `Papers.arxiv_2406_15623.compressedMixedSignals` yet need not agree globally on $\mathbb{R}^d$
   (`Papers.arxiv_2406_15623.exists_isCanonicalSeparator_compressed_ne_compressedSeparator`), and a
   perfect reconstructor on $\bigcup_{m=1}^N \bar{\mathcal{X}}_m$ need not coincide with the
   Moore–Penrose pseudoinverse $\Phi^\dagger$
   (`Papers.arxiv_2406_15623.bssPerfectReconstructor_ne_pinv`).
4. **Unbounded error amplification without oracle regularity under imperfect reconstruction**: for
   every constant $L \in \mathbb{R}$ and every $\varepsilon > 0$, there exist $2$-sparse signals in
   $\mathbb{R}^4$, homomorphic sensing, a canonical separation oracle, and an $\varepsilon$-accurate
   reconstructor $R$ for which `Papers.arxiv_2406_15623.compressedSeparator` amplifies an
   $\varepsilon / 2$ perturbation across mixture fibers so that the reconstructed separation error
   exceeds $L \varepsilon$
   (`Papers.arxiv_2406_15623.exists_counterexample_unregularized_compressedSeparator_bound`).

## Main declarations

- `Papers.arxiv_2406_15623.bssSparsifyingBasis`,
  `Papers.arxiv_2406_15623.bssSparsifyingBasis_mul_self`,
  `Papers.arxiv_2406_15623.isUnit_det_bssSparsifyingBasis`.
- `Papers.arxiv_2406_15623.bssSensingMatrix`,
  `Papers.arxiv_2406_15623.isSensingHom_bssSensingMatrix`,
  `Papers.arxiv_2406_15623.pinv_bssSensingMatrix`.
- `Papers.arxiv_2406_15623.bssDictionary`, `Papers.arxiv_2406_15623.bssDictionary_zero_ne_one`,
  `Papers.arxiv_2406_15623.linearIndependent_bssDictionary`,
  `Papers.arxiv_2406_15623.supportCard_bssSparsifyingBasis_bssDictionary`,
  `Papers.arxiv_2406_15623.isKSparseInBasis_bssDictionary`.
- `Papers.arxiv_2406_15623.bssPerfectReconstructor`,
  `Papers.arxiv_2406_15623.isPerfectReconstructor_bss`.
- `Papers.arxiv_2406_15623.bssCanonicalSeparator`,
  `Papers.arxiv_2406_15623.isCanonicalSeparator_bssCanonicalSeparator`,
  `Papers.arxiv_2406_15623.isPermSeparator_bssCanonicalSeparator`,
  `Papers.arxiv_2406_15623.lipschitzWith_bssCanonicalSeparator`,
  `Papers.arxiv_2406_15623.exists_lipschitzWith_bssCanonicalSeparator`.
- `Papers.arxiv_2406_15623.bssAutoencoderEnc`, `Papers.arxiv_2406_15623.bssAutoencoderDec`,
  `Papers.arxiv_2406_15623.twoBranchAutoencoder_bss_eq_compressedSeparator`.
- `Papers.arxiv_2406_15623.bssPerturbedReconstructor`,
  `Papers.arxiv_2406_15623.norm_bssDictionary_sub_bssPerturbedReconstructor_lt`,
  `Papers.arxiv_2406_15623.norm_sub_bssPerturbedReconstructor_le_of_mem_mixedSignals_bss`,
  `Papers.arxiv_2406_15623.lipschitzWith_bssPerturbedReconstructor_comp_bssSensingMatrix`,
  `Papers.arxiv_2406_15623.exists_joint_compressive_bss_witness`.
- `Papers.arxiv_2406_15623.not_exists_isOrderedSeparator_of_comm`,
  `Papers.arxiv_2406_15623.not_exists_isOrderedSeparator_bssDictionary`,
  `Papers.arxiv_2406_15623.exists_isCanonicalSeparator_compressed_ne_compressedSeparator`,
  `Papers.arxiv_2406_15623.bssPerfectReconstructor_ne_pinv`,
  `Papers.arxiv_2406_15623.exists_counterexample_unregularized_compressedSeparator_bound`.

## Source correspondence

Corresponds to compiled `cdss.tex` (`arXiv:2406.15623v1`):
- Section II.A–C, Equation (1) (lines 80–97) and Section III.A–B (lines 101–118):
  intended-domain $50\%$-rate witness (`Papers.arxiv_2406_15623.bssSparsifyingBasis`,
  `Papers.arxiv_2406_15623.bssSensingMatrix`, `Papers.arxiv_2406_15623.bssDictionary`,
  `Papers.arxiv_2406_15623.bssPerfectReconstructor`,
  `Papers.arxiv_2406_15623.bssCanonicalSeparator`, `Papers.arxiv_2406_15623.bssAutoencoderEnc`,
  `Papers.arxiv_2406_15623.bssAutoencoderDec`, `Papers.arxiv_2406_15623.bssPerturbedReconstructor`,
  `Papers.arxiv_2406_15623.exists_joint_compressive_bss_witness`).
- Section II.B–C (lines 84, 86): ordered vs commutative separation counterexamples
  (`Papers.arxiv_2406_15623.not_exists_isOrderedSeparator_of_comm`,
  `Papers.arxiv_2406_15623.not_exists_isOrderedSeparator_bssDictionary`).
- Section II.C, Theorem 1 converse (lines 87–91): off-manifold compressed oracle witness and
  Moore–Penrose pseudoinverse counterexample
  (`Papers.arxiv_2406_15623.exists_isCanonicalSeparator_compressed_ne_compressedSeparator`,
  `Papers.arxiv_2406_15623.pinv_bssSensingMatrix`,
  `Papers.arxiv_2406_15623.bssPerfectReconstructor_ne_pinv`).
- Section II.C, imperfect-reconstruction error theorem (lines 93–97): unregularized compressed
  separator counterexample
  (`Papers.arxiv_2406_15623.exists_counterexample_unregularized_compressedSeparator_bound`).
-/

@[expose] public section

namespace Papers.arxiv_2406_15623

/-! ### Part 1: Concrete $50\%$-Rate Compressive Signal Separation Witness -/

section ConcreteWitness

/-- Involutive sparsifying basis matrix $\Psi \in \mathbb{R}^{4 \times 4}$ mapping
$(u_0, u_1, u_2, u_3) \mapsto (u_0, u_1, u_0 - u_2, u_1 - u_3)$, annihilating the last two
coordinates on the $2$-dimensional repeated-block subspace $\{(a, b, a, b) : a, b \in \mathbb{R}\}$.
-/
def bssSparsifyingBasis : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![1, 0, -1, 0], ![0, 1, 0, -1]]

/-- Definitional unfolding of `EuclideanSpace.bssSparsifyingBasis`. -/
lemma bssSparsifyingBasis_def :
    bssSparsifyingBasis =
      Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![1, 0, -1, 0], ![0, 1, 0, -1]] := rfl

/-- The sparsifying basis matrix `EuclideanSpace.bssSparsifyingBasis` is an involution:
$\Psi^2 = I_4$. -/
@[simp, grind =] theorem bssSparsifyingBasis_mul_self :
    bssSparsifyingBasis * bssSparsifyingBasis = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bssSparsifyingBasis_def, Matrix.mul_apply, Fin.sum_univ_four]

/-- Invertibility of $\det \Psi$ for `EuclideanSpace.bssSparsifyingBasis`. -/
theorem isUnit_det_bssSparsifyingBasis : IsUnit bssSparsifyingBasis.det :=
  IsUnit.of_mul_eq_one bssSparsifyingBasis.det <| by
    rw [← Matrix.det_mul, bssSparsifyingBasis_mul_self, Matrix.det_one]

/-- Matrix-vector action of `EuclideanSpace.bssSparsifyingBasis` on $\mathrm{Fin}\, 4 \to
\mathbb{R}$. -/
@[simp, grind =] lemma mulVec_bssSparsifyingBasis (v : Fin 4 → ℝ) :
    bssSparsifyingBasis.mulVec v = ![v 0, v 1, v 0 - v 2, v 1 - v 3] := by
  ext i
  fin_cases i <;>
    simp [bssSparsifyingBasis_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four, sub_eq_add_neg]

/-- Coordinatewise action of `EuclideanSpace.bssSparsifyingBasis` on $\mathbb{R}^4$. -/
lemma ofLp_toEuclideanLin_bssSparsifyingBasis (u : EuclideanSpace ℝ (Fin 4)) :
    (Matrix.toEuclideanLin bssSparsifyingBasis u).ofLp =
      ![u.ofLp 0, u.ofLp 1, u.ofLp 0 - u.ofLp 2, u.ofLp 1 - u.ofLp 3] := by
  simp

private lemma isKSparseInBasis_bssSparsifyingBasis_repeated (a b : ℝ) :
    IsKSparseInBasis bssSparsifyingBasis 2 (WithLp.toLp 2 ![a, b, a, b]) := by
  rw [isKSparseInBasis_iff]
  refine ⟨isUnit_det_bssSparsifyingBasis, ?_⟩
  refine (supportCard_le_card_of_forall_notMem (S := ({0, 1} : Finset (Fin 4))) fun i hi ↦ ?_).trans
    (by decide)
  rw [ofLp_toEuclideanLin_bssSparsifyingBasis]
  fin_cases i
  · exact absurd (by decide : (0 : Fin 4) ∈ ({0, 1} : Finset (Fin 4))) hi
  · exact absurd (by decide : (1 : Fin 4) ∈ ({0, 1} : Finset (Fin 4))) hi
  · simp
  · simp

/-- Compressive sensing matrix $\Phi \in \mathbb{R}^{2 \times 4}$ operating at $50\%$ sensing rate
by retaining coordinates $0$ and $1$. -/
def bssSensingMatrix : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0]]

/-- Definitional unfolding of `EuclideanSpace.bssSensingMatrix`. -/
lemma bssSensingMatrix_def :
    bssSensingMatrix = Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0]] := rfl

/-- Matrix-vector action of `EuclideanSpace.bssSensingMatrix` on $\mathrm{Fin}\, 4 \to
\mathbb{R}$. -/
@[simp, grind =] lemma mulVec_bssSensingMatrix (v : Fin 4 → ℝ) :
    bssSensingMatrix.mulVec v = ![v 0, v 1] := by
  ext i
  fin_cases i <;>
    simp [bssSensingMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- Coordinatewise action of `EuclideanSpace.bssSensingMatrix` on $\mathbb{R}^4$. -/
lemma ofLp_toEuclideanLin_bssSensingMatrix (u : EuclideanSpace ℝ (Fin 4)) :
    (Matrix.toEuclideanLin bssSensingMatrix u).ofLp = ![u.ofLp 0, u.ofLp 1] := by
  simp

/-- Explicit `WithLp.toLp` formula for `EuclideanSpace.bssSensingMatrix` applied to $u \in
\mathbb{R}^4$. -/
lemma toEuclideanLin_bssSensingMatrix_apply (u : EuclideanSpace ℝ (Fin 4)) :
    Matrix.toEuclideanLin bssSensingMatrix u = WithLp.toLp 2 ![u.ofLp 0, u.ofLp 1] := by
  ext i
  simp

/-- `EuclideanSpace.bssSensingMatrix` commutes with binary entrywise Hadamard multiplication. -/
theorem toEuclideanLin_bssSensingMatrix_hadamardMix (u v : EuclideanSpace ℝ (Fin 4)) :
    Matrix.toEuclideanLin bssSensingMatrix (hadamardMix u v) =
      hadamardMix (Matrix.toEuclideanLin bssSensingMatrix u)
        (Matrix.toEuclideanLin bssSensingMatrix v) := by
  ext i
  fin_cases i <;> simp

/-- `EuclideanSpace.bssSensingMatrix` satisfies `EuclideanSpace.IsSensingHom` with respect to
entrywise Hadamard mixing for every signal family $x : \mathrm{Fin}\, N \to \mathbb{R}^4$ and every
mixture arity $k \in \mathbb{N}$. -/
theorem isSensingHom_bssSensingMatrix {N k : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 4)) :
    IsSensingHom bssSensingMatrix hadamardMix hadamardMix x k :=
  isSensingHom_of_map_mix toEuclideanLin_bssSensingMatrix_hadamardMix x k

/-- Two-element uncompressed signal dictionary in $\mathbb{R}^4$ with $x_0 = (2, 1, 2, 1)$ and
$x_1 = (3, 5, 3, 5)$. -/
def bssDictionary : Fin 2 → EuclideanSpace ℝ (Fin 4) :=
  ![WithLp.toLp 2 ![2, 1, 2, 1], WithLp.toLp 2 ![3, 5, 3, 5]]

/-- Definitional unfolding of `EuclideanSpace.bssDictionary`. -/
lemma bssDictionary_def :
    bssDictionary = ![WithLp.toLp 2 ![2, 1, 2, 1], WithLp.toLp 2 ![3, 5, 3, 5]] := rfl

/-- First dictionary signal $x_0 = (2, 1, 2, 1)$. -/
@[simp, grind =] lemma bssDictionary_zero :
    bssDictionary 0 = WithLp.toLp 2 ![2, 1, 2, 1] := rfl

/-- Second dictionary signal $x_1 = (3, 5, 3, 5)$. -/
@[simp, grind =] lemma bssDictionary_one :
    bssDictionary 1 = WithLp.toLp 2 ![3, 5, 3, 5] := rfl

/-- The two signals in `EuclideanSpace.bssDictionary` are distinct. -/
theorem bssDictionary_zero_ne_one : bssDictionary 0 ≠ bssDictionary 1 := by
  intro h
  have h0 : (bssDictionary 0).ofLp 0 = (bssDictionary 1).ofLp 0 := congrArg (fun v ↦ v.ofLp 0) h
  norm_num at h0

/-- Linear independence of `EuclideanSpace.bssDictionary` over $\mathbb{R}$. -/
theorem linearIndependent_bssDictionary : LinearIndependent ℝ bssDictionary := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [Fin.sum_univ_two] at hg
  have h0 : (g 0 • bssDictionary 0 + g 1 • bssDictionary 1).ofLp 0 = 0 := by rw [hg]; rfl
  have h1 : (g 0 • bssDictionary 0 + g 1 • bssDictionary 1).ofLp 1 = 0 := by rw [hg]; rfl
  change g 0 * 2 + g 1 * 3 = 0 at h0
  change g 0 * 1 + g 1 * 5 = 0 at h1
  have hg0 : g 0 = 0 := by linarith
  have hg1 : g 1 = 0 := by linarith
  fin_cases i
  · exact hg0
  · exact hg1

/-- Both signals in `EuclideanSpace.bssDictionary` have exact support cardinality $2$ in
`EuclideanSpace.bssSparsifyingBasis`. -/
theorem supportCard_bssSparsifyingBasis_bssDictionary (i : Fin 2) :
    supportCard (Matrix.toEuclideanLin bssSparsifyingBasis (bssDictionary i)) = 2 := by
  classical
  rw [supportCard_eq_card_filter]
  have hset :
      (Finset.univ.filter fun j : Fin 4 ↦
        (Matrix.toEuclideanLin bssSparsifyingBasis (bssDictionary i)).ofLp j ≠ 0) = {0, 1} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      ofLp_toEuclideanLin_bssSparsifyingBasis]
    fin_cases i <;> fin_cases j <;> norm_num
  rw [hset]
  decide

/-- Both signals in `EuclideanSpace.bssDictionary` are $2$-sparse in
`EuclideanSpace.bssSparsifyingBasis`. -/
theorem isKSparseInBasis_bssDictionary (i : Fin 2) :
    IsKSparseInBasis bssSparsifyingBasis 2 (bssDictionary i) := by
  fin_cases i
  · exact isKSparseInBasis_bssSparsifyingBasis_repeated 2 1
  · exact isKSparseInBasis_bssSparsifyingBasis_repeated 3 5

/-- Neither signal in `EuclideanSpace.bssDictionary` is $1$-sparse in
`EuclideanSpace.bssSparsifyingBasis`. -/
theorem not_isKSparseInBasis_one_bssDictionary (i : Fin 2) :
    ¬ IsKSparseInBasis bssSparsifyingBasis 1 (bssDictionary i) := by
  rw [isKSparseInBasis_iff, supportCard_bssSparsifyingBasis_bssDictionary]
  omega

private lemma ofLp_repeated_of_mem_mixedSignals {m : ℕ} (hm : 1 ≤ m)
    {x : Fin 2 → EuclideanSpace ℝ (Fin 4)}
    (hx : ∀ i : Fin 2, (x i).ofLp 2 = (x i).ofLp 0 ∧ (x i).ofLp 3 = (x i).ofLp 1)
    {z : EuclideanSpace ℝ (Fin 4)} (hz : z ∈ mixedSignals hadamardMix x m) :
    z.ofLp 2 = z.ofLp 0 ∧ z.ofLp 3 = z.ofLp 1 := by
  rw [mem_mixedSignals_iff] at hz
  obtain ⟨idx, rfl⟩ := hz
  simp only [ofLp_iteratedMix_hadamardMix hm, Function.comp_apply]
  exact ⟨Finset.prod_congr rfl fun j _ ↦ (hx (idx j)).1,
    Finset.prod_congr rfl fun j _ ↦ (hx (idx j)).2⟩

private lemma bssDictionary_repeated (i : Fin 2) :
    (bssDictionary i).ofLp 2 = (bssDictionary i).ofLp 0 ∧
      (bssDictionary i).ofLp 3 = (bssDictionary i).ofLp 1 := by
  fin_cases i <;> simp

/-- Linear perfect reconstructor $R : \mathbb{R}^2 \toₗ[\mathbb{R}] \mathbb{R}^4$ mapping
$(y_0, y_1) \mapsto (y_0, y_1, y_0, y_1)$. -/
noncomputable def bssPerfectReconstructor :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun y := WithLp.toLp 2 ![y.ofLp 0, y.ofLp 1, y.ofLp 0, y.ofLp 1]
  map_add' y₁ y₂ := by
    ext i
    fin_cases i <;> simp
  map_smul' c y := by
    ext i
    fin_cases i <;> simp

/-- Definitional evaluation of `EuclideanSpace.bssPerfectReconstructor`. -/
lemma bssPerfectReconstructor_def (y : EuclideanSpace ℝ (Fin 2)) :
    bssPerfectReconstructor y = WithLp.toLp 2 ![y.ofLp 0, y.ofLp 1, y.ofLp 0, y.ofLp 1] := rfl

/-- Evaluation of `EuclideanSpace.bssPerfectReconstructor` on $y \in \mathbb{R}^2$. -/
@[simp, grind =] lemma bssPerfectReconstructor_apply (y : EuclideanSpace ℝ (Fin 2)) :
    bssPerfectReconstructor y = WithLp.toLp 2 ![y.ofLp 0, y.ofLp 1, y.ofLp 0, y.ofLp 1] := rfl

/-- `EuclideanSpace.bssPerfectReconstructor` achieves exact reconstruction on
$\bigcup_{m=1}^2 \bar{\mathcal{X}}_m$ for `EuclideanSpace.bssDictionary`. -/
theorem isPerfectReconstructor_bss :
    IsPerfectReconstructor bssSensingMatrix bssPerfectReconstructor hadamardMix bssDictionary := by
  rw [isPerfectReconstructor_iff]
  intro m hm z hz
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  obtain ⟨h20, h31⟩ := ofLp_repeated_of_mem_mixedSignals hm1 bssDictionary_repeated hz
  ext i
  rw [bssPerfectReconstructor_apply]
  fin_cases i <;> simp [h20, h31]

/-- Globally Lipschitz affine canonical separation operator $\mathcal{O} : \mathbb{R}^4 \to
\Pi_{L^2}(\mathrm{Fin}\, 2, \mathbb{R}^4)$ interpolating exact source recovery across all $2$-fold
Hadamard mixtures of `EuclideanSpace.bssDictionary`. -/
noncomputable def bssCanonicalSeparator (u : EuclideanSpace ℝ (Fin 4)) :
    PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 4)) :=
  WithLp.toLp 2
    ![bssDictionary 0 +
        ((-2 * u.ofLp 0 + u.ofLp 1 + 7) / 14) • (bssDictionary 1 - bssDictionary 0),
      bssDictionary 0 +
        ((20 * u.ofLp 0 - 3 * u.ofLp 1 - 77) / 28) • (bssDictionary 1 - bssDictionary 0)]

/-- Definitional unfolding of `EuclideanSpace.bssCanonicalSeparator`. -/
lemma bssCanonicalSeparator_def (u : EuclideanSpace ℝ (Fin 4)) :
    bssCanonicalSeparator u =
      WithLp.toLp 2
        ![bssDictionary 0 +
            ((-2 * u.ofLp 0 + u.ofLp 1 + 7) / 14) • (bssDictionary 1 - bssDictionary 0),
          bssDictionary 0 +
            ((20 * u.ofLp 0 - 3 * u.ofLp 1 - 77) / 28) • (bssDictionary 1 - bssDictionary 0)] := rfl

/-- First output slot of `EuclideanSpace.bssCanonicalSeparator`. -/
@[simp, grind =] lemma ofLp_bssCanonicalSeparator_zero (u : EuclideanSpace ℝ (Fin 4)) :
    (bssCanonicalSeparator u).ofLp 0 =
      bssDictionary 0 +
        ((-2 * u.ofLp 0 + u.ofLp 1 + 7) / 14) • (bssDictionary 1 - bssDictionary 0) := rfl

/-- Second output slot of `EuclideanSpace.bssCanonicalSeparator`. -/
@[simp, grind =] lemma ofLp_bssCanonicalSeparator_one (u : EuclideanSpace ℝ (Fin 4)) :
    (bssCanonicalSeparator u).ofLp 1 =
      bssDictionary 0 +
        ((20 * u.ofLp 0 - 3 * u.ofLp 1 - 77) / 28) • (bssDictionary 1 - bssDictionary 0) := rfl

private lemma fin_two_eq_zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

/-- `EuclideanSpace.bssCanonicalSeparator` is a canonical monotone-index separation oracle for
$2$-fold Hadamard mixtures of `EuclideanSpace.bssDictionary`. -/
theorem isCanonicalSeparator_bssCanonicalSeparator :
    IsCanonicalSeparator hadamardMix bssDictionary 2 bssCanonicalSeparator := by
  rw [isCanonicalSeparator_iff]
  intro idx hmono
  have hle : idx 0 ≤ idx 1 := hmono (by decide)
  obtain h0 | h0 := fin_two_eq_zero_or_one (idx 0) <;>
    obtain h1 | h1 := fin_two_eq_zero_or_one (idx 1)
  · ext j c
    fin_cases j <;> fin_cases c <;> norm_num [h0, h1]
  · ext j c
    fin_cases j <;> fin_cases c <;> norm_num [h0, h1]
  · rw [h0, h1] at hle
    exact absurd hle (by decide)
  · ext j c
    fin_cases j <;> fin_cases c <;> norm_num [h0, h1]

/-- `EuclideanSpace.bssCanonicalSeparator` is a permutation-invariant separation oracle for $2$-fold
Hadamard mixtures of `EuclideanSpace.bssDictionary`. -/
theorem isPermSeparator_bssCanonicalSeparator :
    IsPermSeparator hadamardMix bssDictionary 2 bssCanonicalSeparator :=
  isMixingOp_hadamardMix.isPermSeparator_of_isCanonicalSeparator
    isCanonicalSeparator_bssCanonicalSeparator

/-- `EuclideanSpace.bssCanonicalSeparator` is globally $5$-Lipschitz on $\mathbb{R}^4$. -/
theorem lipschitzWith_bssCanonicalSeparator : LipschitzWith 5 bssCanonicalSeparator := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  have hd_norm : ‖bssDictionary 1 - bssDictionary 0‖ ^ 2 = 34 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
    norm_num
  have hslot0 :
      dist ((bssCanonicalSeparator u).ofLp 0) ((bssCanonicalSeparator v).ofLp 0) ^ 2 =
        ((-2 * (u.ofLp 0 - v.ofLp 0) + (u.ofLp 1 - v.ofLp 1)) / 14) ^ 2 * 34 := by
    rw [dist_eq_norm, ofLp_bssCanonicalSeparator_zero, ofLp_bssCanonicalSeparator_zero,
      add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hd_norm]
    congr 2
    ring
  have hslot1 :
      dist ((bssCanonicalSeparator u).ofLp 1) ((bssCanonicalSeparator v).ofLp 1) ^ 2 =
        ((20 * (u.ofLp 0 - v.ofLp 0) - 3 * (u.ofLp 1 - v.ofLp 1)) / 28) ^ 2 * 34 := by
    rw [dist_eq_norm, ofLp_bssCanonicalSeparator_one, ofLp_bssCanonicalSeparator_one,
      add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hd_norm]
    congr 2
    ring
  have hdist_lhs :
      dist (bssCanonicalSeparator u) (bssCanonicalSeparator v) ^ 2 =
        ((-2 * (u.ofLp 0 - v.ofLp 0) + (u.ofLp 1 - v.ofLp 1)) / 14) ^ 2 * 34 +
          ((20 * (u.ofLp 0 - v.ofLp 0) - 3 * (u.ofLp 1 - v.ofLp 1)) / 28) ^ 2 * 34 := by
    rw [PiLp.dist_sq_eq_of_L2, Fin.sum_univ_two]
    exact congrArg₂ (· + ·) hslot0 hslot1
  have hdist_rhs :
      dist u v ^ 2 =
        (u.ofLp 0 - v.ofLp 0) ^ 2 + (u.ofLp 1 - v.ofLp 1) ^ 2 +
          (u.ofLp 2 - v.ofLp 2) ^ 2 + (u.ofLp 3 - v.ofLp 3) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
    simp only [PiLp.sub_apply]
  have hsq : dist (bssCanonicalSeparator u) (bssCanonicalSeparator v) ^ 2 ≤
      ((5 : NNReal) * dist u v) ^ 2 := by
    rw [hdist_lhs, mul_pow, hdist_rhs]
    push_cast
    set a := u.ofLp 0 - v.ofLp 0
    set b := u.ofLp 1 - v.ofLp 1
    have h1 := sq_nonneg (a + 2 * b)
    have h2 := sq_nonneg (3 * a + 20 * b)
    have h3 := sq_nonneg a
    have h4 := sq_nonneg b
    have h5 := sq_nonneg (u.ofLp 2 - v.ofLp 2)
    have h6 := sq_nonneg (u.ofLp 3 - v.ofLp 3)
    nlinarith
  have hrhs_nonneg : 0 ≤ (5 : ℝ) * dist u v := mul_nonneg (by positivity) dist_nonneg
  exact le_of_sq_le_sq hsq hrhs_nonneg

/-- `EuclideanSpace.bssCanonicalSeparator` admits a global Lipschitz constant on $\mathbb{R}^4$. -/
theorem exists_lipschitzWith_bssCanonicalSeparator :
    ∃ K : NNReal, LipschitzWith K bssCanonicalSeparator :=
  ⟨5, lipschitzWith_bssCanonicalSeparator⟩

/-- The compressed operator
`compressedSeparator bssSensingMatrix bssCanonicalSeparator bssPerfectReconstructor` is a canonical
monotone-index separation oracle for compressed $2$-fold mixtures of `EuclideanSpace.bssDictionary`.
-/
theorem isCanonicalSeparator_compressedSeparator_bss :
    IsCanonicalSeparator hadamardMix
      (fun i ↦ Matrix.toEuclideanLin bssSensingMatrix (bssDictionary i)) 2
      (compressedSeparator bssSensingMatrix bssCanonicalSeparator bssPerfectReconstructor) := by
  rw [isCanonicalSeparator_iff]
  intro idx hmono
  change compressedSeparator bssSensingMatrix bssCanonicalSeparator bssPerfectReconstructor
      (iteratedMix hadamardMix
        (fun j ↦ Matrix.toEuclideanLin bssSensingMatrix (bssDictionary (idx j)))) =
    WithLp.toLp 2 (fun j ↦ Matrix.toEuclideanLin bssSensingMatrix (bssDictionary (idx j)))
  rw [← (isSensingHom_bssSensingMatrix bssDictionary).apply idx, compressedSeparator_apply,
    isPerfectReconstructor_bss.apply_iteratedMix (by decide) le_rfl idx,
    isCanonicalSeparator_bssCanonicalSeparator.apply hmono, kroneckerLift_toLp]
  rfl

/-- The compressed operator
`compressedSeparator bssSensingMatrix bssCanonicalSeparator bssPerfectReconstructor` is a
permutation-invariant separation oracle for compressed $2$-fold mixtures of
`EuclideanSpace.bssDictionary`. -/
theorem isPermSeparator_compressedSeparator_bss :
    IsPermSeparator hadamardMix
      (fun i ↦ Matrix.toEuclideanLin bssSensingMatrix (bssDictionary i)) 2
      (compressedSeparator bssSensingMatrix bssCanonicalSeparator bssPerfectReconstructor) :=
  isMixingOp_hadamardMix.isPermSeparator_of_isCanonicalSeparator
    isCanonicalSeparator_compressedSeparator_bss

/-- Two-branch autoencoder encoder $\mathcal{E} : \mathbb{R}^2 \to \mathbb{R}^1 \times \mathbb{R}^1$
extracting the two $1$-dimensional affine latent mixing coordinates of a compressed input $y \in
\mathbb{R}^2$. -/
noncomputable def bssAutoencoderEnc (y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
  (WithLp.toLp 2 ![(-2 * y.ofLp 0 + y.ofLp 1 + 7) / 14],
    WithLp.toLp 2 ![(20 * y.ofLp 0 - 3 * y.ofLp 1 - 77) / 28])

/-- Definitional unfolding of `EuclideanSpace.bssAutoencoderEnc`. -/
lemma bssAutoencoderEnc_def (y : EuclideanSpace ℝ (Fin 2)) :
    bssAutoencoderEnc y =
      (WithLp.toLp 2 ![(-2 * y.ofLp 0 + y.ofLp 1 + 7) / 14],
        WithLp.toLp 2 ![(20 * y.ofLp 0 - 3 * y.ofLp 1 - 77) / 28]) := rfl

/-- First latent branch of `EuclideanSpace.bssAutoencoderEnc`. -/
@[simp, grind =] lemma fst_bssAutoencoderEnc (y : EuclideanSpace ℝ (Fin 2)) :
    (bssAutoencoderEnc y).1 = WithLp.toLp 2 ![(-2 * y.ofLp 0 + y.ofLp 1 + 7) / 14] := rfl

/-- Second latent branch of `EuclideanSpace.bssAutoencoderEnc`. -/
@[simp, grind =] lemma snd_bssAutoencoderEnc (y : EuclideanSpace ℝ (Fin 2)) :
    (bssAutoencoderEnc y).2 = WithLp.toLp 2 ![(20 * y.ofLp 0 - 3 * y.ofLp 1 - 77) / 28] := rfl

/-- Shared latent branch decoder $\mathcal{D} : \mathbb{R}^1 \to \mathbb{R}^2$ mapping a scalar
latent code $z \in \mathbb{R}^1$ to the compressed dictionary interpolation
$\Phi x_0 + z_0 (\Phi x_1 - \Phi x_0)$. -/
noncomputable def bssAutoencoderDec (z : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 2) :=
  Matrix.toEuclideanLin bssSensingMatrix (bssDictionary 0) +
    z.ofLp 0 •
      (Matrix.toEuclideanLin bssSensingMatrix (bssDictionary 1) -
        Matrix.toEuclideanLin bssSensingMatrix (bssDictionary 0))

/-- Definitional unfolding of `EuclideanSpace.bssAutoencoderDec`. -/
lemma bssAutoencoderDec_def (z : EuclideanSpace ℝ (Fin 1)) :
    bssAutoencoderDec z =
      Matrix.toEuclideanLin bssSensingMatrix (bssDictionary 0) +
        z.ofLp 0 •
          (Matrix.toEuclideanLin bssSensingMatrix (bssDictionary 1) -
            Matrix.toEuclideanLin bssSensingMatrix (bssDictionary 0)) := rfl

/-- Evaluation of `EuclideanSpace.bssAutoencoderDec` in compressed coordinates. -/
@[simp, grind =] lemma ofLp_bssAutoencoderDec_apply (z : EuclideanSpace ℝ (Fin 1)) (i : Fin 2) :
    (bssAutoencoderDec z).ofLp i =
      (Matrix.toEuclideanLin bssSensingMatrix (bssDictionary 0)).ofLp i +
        z.ofLp 0 *
          ((Matrix.toEuclideanLin bssSensingMatrix (bssDictionary 1)).ofLp i -
            (Matrix.toEuclideanLin bssSensingMatrix (bssDictionary 0)).ofLp i) := by
  rw [bssAutoencoderDec_def]
  simp

/-- The $1$-dimensional-latent two-branch autoencoder
`twoBranchAutoencoder bssAutoencoderEnc bssAutoencoderDec bssAutoencoderDec` equals
`compressedSeparator bssSensingMatrix bssCanonicalSeparator bssPerfectReconstructor` identically on
$\mathbb{R}^2$. -/
theorem twoBranchAutoencoder_bss_eq_compressedSeparator :
    twoBranchAutoencoder bssAutoencoderEnc bssAutoencoderDec bssAutoencoderDec =
      compressedSeparator bssSensingMatrix bssCanonicalSeparator bssPerfectReconstructor := by
  funext y
  ext j i
  fin_cases j
  · simp [bssAutoencoderDec_def]
  · simp [bssAutoencoderDec_def]

/-- Affine perturbed reconstructor $R_\delta : \mathbb{R}^2 \to \mathbb{R}^4$ shifting the first
repeated coordinate pair by $\delta$, mapping $(y_0, y_1) \mapsto (y_0 + \delta, y_1, y_0 + \delta,
y_1)$. -/
def bssPerturbedReconstructor (δ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![y.ofLp 0 + δ, y.ofLp 1, y.ofLp 0 + δ, y.ofLp 1]

/-- Definitional unfolding of `EuclideanSpace.bssPerturbedReconstructor`. -/
lemma bssPerturbedReconstructor_def (δ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    bssPerturbedReconstructor δ y =
      WithLp.toLp 2 ![y.ofLp 0 + δ, y.ofLp 1, y.ofLp 0 + δ, y.ofLp 1] := rfl

/-- Coordinatewise evaluation of `EuclideanSpace.bssPerturbedReconstructor`. -/
@[simp, grind =] lemma ofLp_bssPerturbedReconstructor_apply (δ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    (bssPerturbedReconstructor δ y).ofLp = ![y.ofLp 0 + δ, y.ofLp 1, y.ofLp 0 + δ, y.ofLp 1] := rfl

private lemma norm_sub_bssPerturbedReconstructor_lt_of_repeated {ε : ℝ} (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin 4)} (hu2 : u.ofLp 2 = u.ofLp 0) (hu3 : u.ofLp 3 = u.ofLp 1) :
    ‖u - bssPerturbedReconstructor (ε / 2) (Matrix.toEuclideanLin bssSensingMatrix u)‖ < ε := by
  have hsq :
      ‖u - bssPerturbedReconstructor (ε / 2) (Matrix.toEuclideanLin bssSensingMatrix u)‖ ^ 2 <
        ε ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
    simp only [PiLp.sub_apply, ofLp_bssPerturbedReconstructor_apply,
      ofLp_toEuclideanLin_bssSensingMatrix, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue, hu2, hu3]
    nlinarith [sq_pos_of_pos hε]
  nlinarith [norm_nonneg
    (u - bssPerturbedReconstructor (ε / 2) (Matrix.toEuclideanLin bssSensingMatrix u))]

/-- For every $\varepsilon > 0$, `bssPerturbedReconstructor (ε / 2)` reconstructs each signal in
`EuclideanSpace.bssDictionary` within Euclidean error strictly less than $\varepsilon$. -/
theorem norm_bssDictionary_sub_bssPerturbedReconstructor_lt {ε : ℝ} (hε : 0 < ε) (i : Fin 2) :
    ‖bssDictionary i -
        bssPerturbedReconstructor (ε / 2)
          (Matrix.toEuclideanLin bssSensingMatrix (bssDictionary i))‖ < ε :=
  norm_sub_bssPerturbedReconstructor_lt_of_repeated hε (bssDictionary_repeated i).1
    (bssDictionary_repeated i).2

/-- For every $\varepsilon > 0$, `bssPerturbedReconstructor (ε / 2)` reconstructs every $2$-fold
Hadamard mixture $z \in \bar{\mathcal{X}}_2$ of `EuclideanSpace.bssDictionary` within Euclidean
error at most $\varepsilon$. -/
theorem norm_sub_bssPerturbedReconstructor_le_of_mem_mixedSignals_bss {ε : ℝ} (hε : 0 < ε)
    {z : EuclideanSpace ℝ (Fin 4)} (hz : z ∈ mixedSignals hadamardMix bssDictionary 2) :
    ‖z - bssPerturbedReconstructor (ε / 2) (Matrix.toEuclideanLin bssSensingMatrix z)‖ ≤ ε := by
  obtain ⟨h20, h31⟩ := ofLp_repeated_of_mem_mixedSignals (by decide) bssDictionary_repeated hz
  exact le_of_lt (norm_sub_bssPerturbedReconstructor_lt_of_repeated hε h20 h31)

/-- For every shift $\delta \in \mathbb{R}$, the sensing-and-reconstruction composite
`bssPerturbedReconstructor δ ∘ Matrix.toEuclideanLin bssSensingMatrix` is $2$-Lipschitz on
$\mathbb{R}^4$. -/
theorem lipschitzWith_bssPerturbedReconstructor_comp_bssSensingMatrix (δ : ℝ) :
    LipschitzWith 2 (bssPerturbedReconstructor δ ∘ Matrix.toEuclideanLin bssSensingMatrix) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  have hsq :
      dist ((bssPerturbedReconstructor δ ∘ Matrix.toEuclideanLin bssSensingMatrix) u)
          ((bssPerturbedReconstructor δ ∘ Matrix.toEuclideanLin bssSensingMatrix) v) ^ 2 ≤
        ((2 : NNReal) * dist u v) ^ 2 := by
    rw [dist_eq_norm, mul_pow, dist_eq_norm, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
    push_cast
    simp only [Function.comp_apply, PiLp.sub_apply, ofLp_bssPerturbedReconstructor_apply,
      ofLp_toEuclideanLin_bssSensingMatrix, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue]
    nlinarith [sq_nonneg (u.ofLp 0 - v.ofLp 0), sq_nonneg (u.ofLp 1 - v.ofLp 1),
      sq_nonneg (u.ofLp 2 - v.ofLp 2), sq_nonneg (u.ofLp 3 - v.ofLp 3)]
  exact le_of_sq_le_sq hsq (mul_nonneg (by positivity) dist_nonneg)

/-- Joint intended-domain inhabitation theorem at $50\%$ sensing rate ($D = 4$, $d = 2$, $k = 2$,
$N = 2$): for every $\varepsilon > 0$, there exist an invertible sparsifying basis $\Psi \in
\mathbb{R}^{4 \times 4}$, a sensing matrix $\Phi \in \mathbb{R}^{2 \times 4}$, a linearly
independent $2$-signal dictionary $x : \mathrm{Fin}\, 2 \to \mathbb{R}^4$ of exact sparsity $2$ in
$\Psi$, commutative distributive mixing operators on $\mathbb{R}^4$ and $\mathbb{R}^2$, a linear
perfect reconstructor $R_{\mathrm{perf}}$, an $\varepsilon$-accurate imperfect reconstructor
$R_{\mathrm{imp}}$, a globally Lipschitz canonical separator $\mathcal{O}$, and a rank-$1$-latent
two-branch autoencoder $(\mathcal{E}, \mathcal{D})$ simultaneously satisfying every standing and
local assumption of the signal model, the compressed oracle correspondence, the
Lipschitz-regularized imperfect reconstruction model, and the two-branch autoencoder architecture.
-/
theorem exists_joint_compressive_bss_witness {ε : ℝ} (hε : 0 < ε) :
    ∃ (Ψ : Matrix (Fin 4) (Fin 4) ℝ)
      (Φ : Matrix (Fin 2) (Fin 4) ℝ)
      (x : Fin 2 → EuclideanSpace ℝ (Fin 4))
      (op4 : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (op2 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (R_perf : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))
      (R_imp : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4))
      (O : EuclideanSpace ℝ (Fin 4) → PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 4)))
      (K_O : NNReal)
      (enc : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
      (dec : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2)),
      IsUnit Ψ.det ∧
      LinearIndependent ℝ x ∧
      (∀ i : Fin 2, IsKSparseInBasis Ψ 2 (x i) ∧ ¬ IsKSparseInBasis Ψ 1 (x i)) ∧
      IsMixingOp op4 ∧
      IsMixingOp op2 ∧
      IsSensingHom Φ op4 op2 x 2 ∧
      IsPerfectReconstructor Φ R_perf op4 x ∧
      IsCanonicalSeparator op4 x 2 O ∧
      IsPermSeparator op4 x 2 O ∧
      LipschitzWith K_O O ∧
      IsCanonicalSeparator op2 (fun i ↦ Matrix.toEuclideanLin Φ (x i)) 2
        (compressedSeparator Φ O R_perf) ∧
      IsPermSeparator op2 (fun i ↦ Matrix.toEuclideanLin Φ (x i)) 2
        (compressedSeparator Φ O R_perf) ∧
      twoBranchAutoencoder enc dec dec = compressedSeparator Φ O R_perf ∧
      (∀ i : Fin 2, ‖x i - R_imp (Matrix.toEuclideanLin Φ (x i))‖ < ε) ∧
      (∀ z ∈ mixedSignals op4 x 2, ‖z - R_imp (Matrix.toEuclideanLin Φ z)‖ ≤ ε) ∧
      LipschitzWith 2 (R_imp ∘ Matrix.toEuclideanLin Φ) :=
  ⟨bssSparsifyingBasis, bssSensingMatrix, bssDictionary, hadamardMix, hadamardMix,
    bssPerfectReconstructor, bssPerturbedReconstructor (ε / 2), bssCanonicalSeparator, 5,
    bssAutoencoderEnc, bssAutoencoderDec, isUnit_det_bssSparsifyingBasis,
    linearIndependent_bssDictionary,
    fun i ↦ ⟨isKSparseInBasis_bssDictionary i, not_isKSparseInBasis_one_bssDictionary i⟩,
    isMixingOp_hadamardMix, isMixingOp_hadamardMix, isSensingHom_bssSensingMatrix bssDictionary,
    isPerfectReconstructor_bss, isCanonicalSeparator_bssCanonicalSeparator,
    isPermSeparator_bssCanonicalSeparator, lipschitzWith_bssCanonicalSeparator,
    isCanonicalSeparator_compressedSeparator_bss, isPermSeparator_compressedSeparator_bss,
    twoBranchAutoencoder_bss_eq_compressedSeparator,
    norm_bssDictionary_sub_bssPerturbedReconstructor_lt hε,
    fun _ hz ↦ norm_sub_bssPerturbedReconstructor_le_of_mem_mixedSignals_bss hε hz,
    lipschitzWith_bssPerturbedReconstructor_comp_bssSensingMatrix (ε / 2)⟩

end ConcreteWitness

/-! ### Part 2: Compiling Counterexamples for Statement Discrepancies -/

section OrderedVsCommutative

/-- Under any commutative associative mixing operator satisfying `EuclideanSpace.IsMixingOp`, if
$k \ge 2$ and two dictionary signals $x_{i_0} \ne x_{i_1}$ are distinct, then no single-valued map
$\mathcal{O}$ can satisfy `EuclideanSpace.IsOrderedSeparator`. -/
theorem not_exists_isOrderedSeparator_of_comm {D N k : ℕ}
    {op : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    (hop : IsMixingOp op) (hk : 2 ≤ k) {x : Fin N → EuclideanSpace ℝ (Fin D)} {i₀ i₁ : Fin N}
    (hne : x i₀ ≠ x i₁) :
    ¬ ∃ O, IsOrderedSeparator op x k O := by
  rintro ⟨O, hO⟩
  let p₀ : Fin k := ⟨0, by omega⟩
  let p₁ : Fin k := ⟨1, by omega⟩
  have hp₀₁ : p₀ ≠ p₁ := by
    intro h
    exact absurd (congrArg Fin.val h) (by simp [p₀, p₁])
  let idx₀ : Fin k → Fin N := fun j ↦ if j = p₁ then i₁ else i₀
  let idx₁ : Fin k → Fin N := idx₀ ∘ Equiv.swap p₀ p₁
  have hmix : iteratedMix op (x ∘ idx₁) = iteratedMix op (x ∘ idx₀) := by
    change iteratedMix op ((x ∘ idx₀) ∘ Equiv.swap p₀ p₁) = iteratedMix op (x ∘ idx₀)
    exact hop.iteratedMix_comp_perm (x ∘ idx₀) (Equiv.swap p₀ p₁)
  have htuple : WithLp.toLp 2 (x ∘ idx₀) = WithLp.toLp 2 (x ∘ idx₁) := by
    rw [← hO.apply idx₀, ← hmix, hO.apply idx₁]
  have hcomp : (WithLp.toLp 2 (x ∘ idx₀)).ofLp p₀ = (WithLp.toLp 2 (x ∘ idx₁)).ofLp p₀ :=
    congrArg (fun w ↦ w.ofLp p₀) htuple
  simp only [Function.comp_apply, idx₁, idx₀, Equiv.swap_apply_left, hp₀₁, ↓reduceIte] at hcomp
  exact hne hcomp

/-- Concrete Euclidean witness for ordered separation impossibility: even though
`EuclideanSpace.bssDictionary` is $2$-sparse in `EuclideanSpace.bssSparsifyingBasis` and admits the
globally Lipschitz canonical separator `EuclideanSpace.bssCanonicalSeparator`, no ordered separation
oracle exists for $2$-fold Hadamard mixtures of `EuclideanSpace.bssDictionary`. -/
theorem not_exists_isOrderedSeparator_bssDictionary :
    ¬ ∃ O, IsOrderedSeparator hadamardMix bssDictionary 2 O :=
  not_exists_isOrderedSeparator_of_comm isMixingOp_hadamardMix le_rfl bssDictionary_zero_ne_one

end OrderedVsCommutative

section ConverseAndPseudoinverse

/-- The zero vector in $\mathbb{R}^2$ does not belong to the compressed $2$-fold mixed signal set
`compressedMixedSignals bssSensingMatrix hadamardMix bssDictionary 2`. -/
theorem zero_notMem_compressedMixedSignals_bss :
    (0 : EuclideanSpace ℝ (Fin 2)) ∉
      compressedMixedSignals bssSensingMatrix hadamardMix bssDictionary 2 := by
  rw [mem_compressedMixedSignals_iff]
  rintro ⟨idx, h0⟩
  have hc :
      (iteratedMix hadamardMix
        (fun j ↦ Matrix.toEuclideanLin bssSensingMatrix (bssDictionary (idx j)))).ofLp 0 = 0 := by
    rw [h0]
    rfl
  obtain h_idx0 | h_idx0 := fin_two_eq_zero_or_one (idx 0) <;>
    obtain h_idx1 | h_idx1 := fin_two_eq_zero_or_one (idx 1) <;>
    norm_num [h_idx0, h_idx1] at hc

/-- Off-manifold non-uniqueness in the converse of the compressed oracle correspondence: on
`(bssSensingMatrix, bssDictionary, k = 2)`, there exists a compressed canonical (and
permutation-invariant) separation oracle $\hat{\mathcal{O}}'$ that agrees with
`compressedSeparator bssSensingMatrix bssCanonicalSeparator bssPerfectReconstructor` on
`compressedMixedSignals bssSensingMatrix hadamardMix bssDictionary 2` yet differs globally as an
operator on $\mathbb{R}^2$. -/
theorem exists_isCanonicalSeparator_compressed_ne_compressedSeparator :
    ∃ O_hat' : EuclideanSpace ℝ (Fin 2) → PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)),
      IsCanonicalSeparator hadamardMix
        (fun i ↦ Matrix.toEuclideanLin bssSensingMatrix (bssDictionary i)) 2 O_hat' ∧
      IsPermSeparator hadamardMix
        (fun i ↦ Matrix.toEuclideanLin bssSensingMatrix (bssDictionary i)) 2 O_hat' ∧
      (∀ y ∈ compressedMixedSignals bssSensingMatrix hadamardMix bssDictionary 2,
        O_hat' y =
          compressedSeparator bssSensingMatrix bssCanonicalSeparator bssPerfectReconstructor y) ∧
      O_hat' ≠
        compressedSeparator bssSensingMatrix bssCanonicalSeparator bssPerfectReconstructor := by
  classical
  let O_hat := compressedSeparator bssSensingMatrix bssCanonicalSeparator bssPerfectReconstructor
  let shift : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) :=
    WithLp.toLp 2 ![WithLp.toLp 2 ![1, 0], 0]
  let O_hat' : EuclideanSpace ℝ (Fin 2) → PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) :=
    fun y ↦ if y = 0 then O_hat 0 + shift else O_hat y
  have hagree :
      ∀ y ∈ compressedMixedSignals bssSensingMatrix hadamardMix bssDictionary 2,
        O_hat' y = O_hat y := by
    intro y hy
    have hy0 : y ≠ 0 := fun h ↦ zero_notMem_compressedMixedSignals_bss (h ▸ hy)
    simp [O_hat', hy0]
  have hcanon :
      IsCanonicalSeparator hadamardMix
        (fun i ↦ Matrix.toEuclideanLin bssSensingMatrix (bssDictionary i)) 2 O_hat' := by
    rw [isCanonicalSeparator_iff]
    intro idx hmono
    have hmem :
        iteratedMix hadamardMix
          (fun j ↦ Matrix.toEuclideanLin bssSensingMatrix (bssDictionary (idx j))) ∈
          compressedMixedSignals bssSensingMatrix hadamardMix bssDictionary 2 :=
      mem_compressedMixedSignals_iff.mpr ⟨idx, rfl⟩
    rw [Function.comp_def, hagree _ hmem]
    exact isCanonicalSeparator_compressedSeparator_bss.apply hmono
  refine ⟨O_hat', hcanon,
    isMixingOp_hadamardMix.isPermSeparator_of_isCanonicalSeparator hcanon, hagree, ?_⟩
  intro heq
  have h0 : O_hat' 0 = O_hat 0 := congrFun heq 0
  simp only [O_hat', ↓reduceIte, add_eq_left] at h0
  have hshift : (shift.ofLp 0).ofLp 0 = 0 := by
    rw [h0]
    rfl
  norm_num [shift] at hshift

/-- The Moore–Penrose pseudoinverse of `EuclideanSpace.bssSensingMatrix` equals its transpose
$\Phi^\top \in \mathbb{R}^{4 \times 2}$. -/
@[simp, grind =] theorem pinv_bssSensingMatrix :
    bssSensingMatrix.pinv = bssSensingMatrix.transpose := by
  have hmul : bssSensingMatrix * bssSensingMatrix.transpose = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [bssSensingMatrix_def, Matrix.mul_apply, Fin.sum_univ_four]
  rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hmul, Matrix.one_mul]
  · rw [Matrix.mul_assoc, hmul, Matrix.mul_one]
  · rw [hmul]
    exact Matrix.isHermitian_one
  · rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.isHermitian_conjTranspose_mul_self bssSensingMatrix

/-- Counterexample to identifying a perfect reconstructor $R$ with the Moore–Penrose pseudoinverse
$\Phi^\dagger$ when $d < D$: `EuclideanSpace.bssPerfectReconstructor` satisfies
`EuclideanSpace.IsPerfectReconstructor` for `(bssSensingMatrix, bssDictionary)`, whereas
$\Phi^\dagger(\Phi x_0) = (2, 1, 0, 0) \ne (2, 1, 2, 1) = x_0$, so $\Phi^\dagger$ is not a perfect
reconstructor and `bssPerfectReconstructor` does not equal $\Phi^\dagger$. -/
theorem bssPerfectReconstructor_ne_pinv :
    IsPerfectReconstructor bssSensingMatrix bssPerfectReconstructor hadamardMix bssDictionary ∧
      Matrix.toEuclideanLin bssSensingMatrix.pinv
        (Matrix.toEuclideanLin bssSensingMatrix (bssDictionary 0)) ≠ bssDictionary 0 ∧
      ¬ IsPerfectReconstructor bssSensingMatrix (Matrix.toEuclideanLin bssSensingMatrix.pinv)
        hadamardMix bssDictionary ∧
      (bssPerfectReconstructor : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4)) ≠
        Matrix.toEuclideanLin bssSensingMatrix.pinv := by
  have hne0 :
      Matrix.toEuclideanLin bssSensingMatrix.pinv
        (Matrix.toEuclideanLin bssSensingMatrix (bssDictionary 0)) ≠ bssDictionary 0 := by
    intro h
    have h2 :
        (Matrix.toEuclideanLin bssSensingMatrix.pinv
          (Matrix.toEuclideanLin bssSensingMatrix (bssDictionary 0))).ofLp 2 =
          (bssDictionary 0).ofLp 2 :=
      congrArg (fun v ↦ v.ofLp 2) h
    rw [pinv_bssSensingMatrix] at h2
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      bssSensingMatrix_def] at h2
  have hnot_perf :
      ¬ IsPerfectReconstructor bssSensingMatrix (Matrix.toEuclideanLin bssSensingMatrix.pinv)
        hadamardMix bssDictionary :=
    fun hperf ↦ hne0 (hperf.apply_signal 0)
  have hne_fun :
      (bssPerfectReconstructor : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4)) ≠
        Matrix.toEuclideanLin bssSensingMatrix.pinv := by
    intro hfun
    exact hnot_perf (hfun ▸ isPerfectReconstructor_bss)
  exact ⟨isPerfectReconstructor_bss, hne0, hnot_perf, hne_fun⟩

end ConverseAndPseudoinverse

section ImperfectReconstructionCounterexample

/-- Counterexample to an unregularized linear-in-$\varepsilon$ error bound for
`EuclideanSpace.compressedSeparator` under imperfect reconstruction: for every constant
$L \in \mathbb{R}$ and every $\varepsilon > 0$, there exist $2$-sparse signals
$x : \mathrm{Fin}\, 2 \to \mathbb{R}^4$ in `EuclideanSpace.bssSparsifyingBasis` satisfying
`EuclideanSpace.IsSensingHom` under `EuclideanSpace.bssSensingMatrix`, an affine canonical (and
permutation-invariant) separation oracle $\mathcal{O}_0$, an affine reconstructor $R$ with
$\|z - R(\Phi z)\| < \varepsilon$ on all dictionary signals and all $2$-fold mixtures, and a
monotone index tuple `idx` such that for every permutation-invariant (and hence every canonical)
separation oracle $\mathcal{O}$ on $\bar{\mathcal{X}}_2$, the reconstructed compressed separation
error exceeds $L \varepsilon$. -/
theorem exists_counterexample_unregularized_compressedSeparator_bound (L : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (x : Fin 2 → EuclideanSpace ℝ (Fin 4))
      (O₀ : EuclideanSpace ℝ (Fin 4) → PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 4)))
      (R : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4))
      (idx : Fin 2 → Fin 2),
      (∀ i : Fin 2, IsKSparseInBasis bssSparsifyingBasis 2 (x i)) ∧
      IsSensingHom bssSensingMatrix hadamardMix hadamardMix x 2 ∧
      IsCanonicalSeparator hadamardMix x 2 O₀ ∧
      IsPermSeparator hadamardMix x 2 O₀ ∧
      (∀ i : Fin 2, ‖x i - R (Matrix.toEuclideanLin bssSensingMatrix (x i))‖ < ε) ∧
      (∀ z ∈ mixedSignals hadamardMix x 2,
        ‖z - R (Matrix.toEuclideanLin bssSensingMatrix z)‖ < ε) ∧
      Monotone idx ∧
      (∀ O : EuclideanSpace ℝ (Fin 4) → PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 4)),
        IsCanonicalSeparator hadamardMix x 2 O →
          L * ε <
            ‖blockMap 2 R
              (compressedSeparator bssSensingMatrix O R
                (Matrix.toEuclideanLin bssSensingMatrix (iteratedMix hadamardMix (x ∘ idx)))) -
              WithLp.toLp 2 (x ∘ idx)‖) ∧
      (∀ O : EuclideanSpace ℝ (Fin 4) → PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 4)),
        IsPermSeparator hadamardMix x 2 O →
          L * ε <
            ‖blockMap 2 R
              (compressedSeparator bssSensingMatrix O R
                (Matrix.toEuclideanLin bssSensingMatrix (iteratedMix hadamardMix (x ∘ idx)))) -
              WithLp.toLp 2 (x ∘ idx)‖) := by
  let B : ℝ := max 1 ((|L| + 1) * ε + 1)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  have hB_ne : B ≠ 0 := hB_pos.ne'
  have hε_ne : ε ≠ 0 := hε.ne'
  have hLε_lt_B : L * ε < B := by
    have hBound : (|L| + 1) * ε + 1 ≤ B := le_max_right _ _
    have hle : L * ε ≤ |L| * ε := mul_le_mul_of_nonneg_right (le_abs_self L) hε.le
    nlinarith
  let x : Fin 2 → EuclideanSpace ℝ (Fin 4) :=
    ![WithLp.toLp 2 ![1, 0, 1, 0], WithLp.toLp 2 ![1 + ε / 2, B, 1 + ε / 2, B]]
  have hx_sparse : ∀ i : Fin 2, IsKSparseInBasis bssSparsifyingBasis 2 (x i) := by
    intro i
    fin_cases i
    · exact isKSparseInBasis_bssSparsifyingBasis_repeated 1 0
    · exact isKSparseInBasis_bssSparsifyingBasis_repeated (1 + ε / 2) B
  have hx_rep : ∀ i : Fin 2, (x i).ofLp 2 = (x i).ofLp 0 ∧ (x i).ofLp 3 = (x i).ofLp 1 := by
    intro i
    fin_cases i <;> simp [x]
  let O₀ : EuclideanSpace ℝ (Fin 4) → PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 4)) :=
    fun u ↦
      WithLp.toLp 2
        ![x 0 + (u.ofLp 1 / B ^ 2) • (x 1 - x 0),
          x 0 + ((u.ofLp 0 - 1) / (ε / 2) - (1 + ε / 2) * (u.ofLp 1 / B ^ 2)) • (x 1 - x 0)]
  have hO₀_canon : IsCanonicalSeparator hadamardMix x 2 O₀ := by
    rw [isCanonicalSeparator_iff]
    intro idx hmono
    have hle : idx 0 ≤ idx 1 := hmono (by decide)
    obtain h0 | h0 := fin_two_eq_zero_or_one (idx 0) <;>
      obtain h1 | h1 := fin_two_eq_zero_or_one (idx 1)
    · ext j c
      fin_cases j <;> fin_cases c <;> simp [O₀, x, h0, h1]
    · ext j c
      fin_cases j <;> fin_cases c <;>
        { rw [iteratedMix_two]
          dsimp [O₀, x]
          rw [h0, h1]
          dsimp
          field_simp
          ring }
    · rw [h0, h1] at hle
      exact absurd hle (by decide)
    · ext j c
      fin_cases j <;> fin_cases c <;>
        { rw [iteratedMix_two]
          dsimp [O₀, x]
          rw [h0, h1]
          dsimp
          field_simp
          ring }
  let R : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4) :=
    bssPerturbedReconstructor (ε / 2)
  have hR_sig : ∀ i : Fin 2, ‖x i - R (Matrix.toEuclideanLin bssSensingMatrix (x i))‖ < ε :=
    fun i ↦ norm_sub_bssPerturbedReconstructor_lt_of_repeated hε (hx_rep i).1 (hx_rep i).2
  have hR_mix :
      ∀ z ∈ mixedSignals hadamardMix x 2,
        ‖z - R (Matrix.toEuclideanLin bssSensingMatrix z)‖ < ε := by
    intro z hz
    obtain ⟨h20, h31⟩ := ofLp_repeated_of_mem_mixedSignals (by decide) hx_rep hz
    exact norm_sub_bssPerturbedReconstructor_lt_of_repeated hε h20 h31
  let idx : Fin 2 → Fin 2 := fun _ ↦ 0
  have h_perm_blowup :
      ∀ O : EuclideanSpace ℝ (Fin 4) → PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 4)),
        IsPermSeparator hadamardMix x 2 O →
          L * ε <
            ‖blockMap 2 R
              (compressedSeparator bssSensingMatrix O R
                (Matrix.toEuclideanLin bssSensingMatrix (iteratedMix hadamardMix (x ∘ idx)))) -
              WithLp.toLp 2 (x ∘ idx)‖ := by
    intro O hO
    have hshift :
        R (Matrix.toEuclideanLin bssSensingMatrix (iteratedMix hadamardMix (x ∘ idx))) =
          iteratedMix hadamardMix (x ∘ ![0, 1]) := by
      ext c
      fin_cases c <;> simp [R, idx, x]
    obtain ⟨σ, hσ⟩ := hO.apply ![0, 1]
    let j₁ : Fin 2 := σ.symm 1
    have hσj₁ : σ j₁ = 1 := Equiv.apply_symm_apply σ 1
    set w :=
      blockMap 2 R
          (compressedSeparator bssSensingMatrix O R
            (Matrix.toEuclideanLin bssSensingMatrix (iteratedMix hadamardMix (x ∘ idx)))) -
        WithLp.toLp 2 (x ∘ idx)
    have hw_coord : (w.ofLp j₁).ofLp 1 = B := by
      rw [PiLp.sub_apply, ofLp_blockMap_apply, compressedSeparator_apply, hshift, hσ,
        ofLp_kroneckerLift_apply]
      simp [R, idx, x, hσj₁]
    have hB_le_slot : B ≤ ‖w.ofLp j₁‖ := by
      calc B ≤ |B| := le_abs_self B
        _ = ‖(w.ofLp j₁).ofLp 1‖ := by rw [hw_coord, Real.norm_eq_abs]
        _ ≤ ‖w.ofLp j₁‖ := PiLp.norm_apply_le (w.ofLp j₁) 1
    have hslot_le_norm : ‖w.ofLp j₁‖ ≤ ‖w‖ := PiLp.norm_apply_le w j₁
    exact hLε_lt_B.trans_le (hB_le_slot.trans hslot_le_norm)
  exact ⟨x, O₀, R, idx, hx_sparse, isSensingHom_bssSensingMatrix x, hO₀_canon,
    isMixingOp_hadamardMix.isPermSeparator_of_isCanonicalSeparator hO₀_canon, hR_sig, hR_mix,
    monotone_const,
    fun O hO ↦ h_perm_blowup O (isMixingOp_hadamardMix.isPermSeparator_of_isCanonicalSeparator hO),
    h_perm_blowup⟩

end ImperfectReconstructionCounterexample

end Papers.arxiv_2406_15623
