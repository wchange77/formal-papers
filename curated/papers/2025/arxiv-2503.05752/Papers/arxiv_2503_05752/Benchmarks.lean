module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Fashamiha, David Salac, "A
   Modified Hermite Radial Basis Function for Accurate Interpolation", arXiv:2503.05752,
   https://arxiv.org/abs/2503.05752. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2503_05752.Kernels

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fin.VecNotation

/-!
# Benchmark Test Functions, Discrete $L_\infty$ Error, and Complexity

Formalization of the benchmark test functions, exact coordinate partial derivatives, polynomial
subspace membership, discrete $L_\infty$ error metric, and unknown/admissibility counts from
Sections 3.2, 5.1, and 5.3 of Fashamiha and Salac (arXiv:2503.05752):

1. Trigonometric benchmark `trigTestFun`, partial derivatives `trigTestFunDx`/`Dy`, and
   `HasDerivAt`/`deriv` identities (Section 3.2).
2. Six-Hump Camelback polynomial benchmark `sixHumpCamelback`, partial derivatives
   `sixHumpCamelbackDx`/`Dy`, and membership in `RadialBasis.euclideanPolySubspace 2 6`
   (Section 5.1).
3. Discrete $L_\infty$ error `discreteLInfError`, unknown count `mhrbfUnknownCount`, and
   node-count admissibility `IsAdmissibleNodeCount` (Section 5.3).

## Source correspondence
* Section 3.2, Eq. (13): `trigTestFun`, derivatives, `discreteLInfError`.
* Section 5.1, Eq. (14): `sixHumpCamelback`, derivatives, polynomial membership.
* Section 5.3: `mhrbfUnknownCount`, `IsAdmissibleNodeCount`.
-/

@[expose] public section

open Set

namespace Papers.arxiv_2503_05752

section Benchmarks

private lemma coord_add_single_zero (z : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (z + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = z 0 + t ∧
      (z + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = z 1 := by
  simp [PiLp.add_apply, PiLp.smul_apply]

private lemma coord_add_single_one (z : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (z + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = z 0 ∧
      (z + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = z 1 + t := by
  simp [PiLp.add_apply, PiLp.smul_apply]

/-- Oscillatory trigonometric benchmark function $\sin(6x) + \cos(4y) + \sin(3x + 2y)$. -/
noncomputable def trigTestFun (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin (6 * z 0) + Real.cos (4 * z 1) + Real.sin (3 * z 0 + 2 * z 1)

/-- Definitional formula for `trigTestFun`. -/
theorem trigTestFun_def (z : EuclideanSpace ℝ (Fin 2)) :
    trigTestFun z = Real.sin (6 * z 0) + Real.cos (4 * z 1) + Real.sin (3 * z 0 + 2 * z 1) := rfl

/-- Exact $x$-partial derivative of `trigTestFun`. -/
noncomputable def trigTestFunDx (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  6 * Real.cos (6 * z 0) + 3 * Real.cos (3 * z 0 + 2 * z 1)

/-- Definitional formula for `trigTestFunDx`. -/
theorem trigTestFunDx_def (z : EuclideanSpace ℝ (Fin 2)) :
    trigTestFunDx z = 6 * Real.cos (6 * z 0) + 3 * Real.cos (3 * z 0 + 2 * z 1) := rfl

/-- Exact $y$-partial derivative of `trigTestFun`. -/
noncomputable def trigTestFunDy (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -4 * Real.sin (4 * z 1) + 2 * Real.cos (3 * z 0 + 2 * z 1)

/-- Definitional formula for `trigTestFunDy`. -/
theorem trigTestFunDy_def (z : EuclideanSpace ℝ (Fin 2)) :
    trigTestFunDy z = -4 * Real.sin (4 * z 1) + 2 * Real.cos (3 * z 0 + 2 * z 1) := rfl

/-- Exact $x$-partial derivative (`HasDerivAt`) of `trigTestFun` at `z`. -/
theorem hasDerivAt_trigTestFun_x (z : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun t : ℝ ↦ trigTestFun (z + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
      (trigTestFunDx z) 0 := by
  have ha1 : HasDerivAt (fun t : ℝ ↦ 6 * (z 0 + t)) 6 0 := by
    simpa using ((hasDerivAt_id' 0).const_add (z 0)).const_mul 6
  have ha2 : HasDerivAt (fun t : ℝ ↦ 3 * (z 0 + t) + 2 * z 1) 3 0 := by
    simpa using (((hasDerivAt_id' 0).const_add (z 0)).const_mul 3).add_const (2 * z 1)
  refine (((ha1.sin.congr_deriv (by simp [mul_comm])).add_const (Real.cos (4 * z 1))).add
    (ha2.sin.congr_deriv (by simp [mul_comm]))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [Pi.add_apply]
  have hc := coord_add_single_zero z t
  rw [trigTestFun_def, hc.1, hc.2]

/-- Exact $x$-partial derivative (`deriv`) of `trigTestFun` at `z`. -/
theorem deriv_trigTestFun_x (z : EuclideanSpace ℝ (Fin 2)) :
    deriv (fun t : ℝ ↦ trigTestFun (z + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) 0 =
      trigTestFunDx z := (hasDerivAt_trigTestFun_x z).deriv

/-- Exact $y$-partial derivative (`HasDerivAt`) of `trigTestFun` at `z`. -/
theorem hasDerivAt_trigTestFun_y (z : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun t : ℝ ↦ trigTestFun (z + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
      (trigTestFunDy z) 0 := by
  have ha1 : HasDerivAt (fun t : ℝ ↦ 4 * (z 1 + t)) 4 0 := by
    simpa using ((hasDerivAt_id' 0).const_add (z 1)).const_mul 4
  have ha2 : HasDerivAt (fun t : ℝ ↦ 3 * z 0 + 2 * (z 1 + t)) 2 0 := by
    simpa using (((hasDerivAt_id' 0).const_add (z 1)).const_mul 2).const_add (3 * z 0)
  refine (((ha1.cos.congr_deriv ?_).const_add (Real.sin (6 * z 0))).add
      (ha2.sin.congr_deriv (by simp [mul_comm]))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ ?_)
  · simp only [add_zero]
    ring
  simp only [Pi.add_apply]
  have hc := coord_add_single_one z t
  rw [trigTestFun_def, hc.1, hc.2]

/-- Exact $y$-partial derivative (`deriv`) of `trigTestFun` at `z`. -/
theorem deriv_trigTestFun_y (z : EuclideanSpace ℝ (Fin 2)) :
    deriv (fun t : ℝ ↦ trigTestFun (z + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) 0 =
      trigTestFunDy z := (hasDerivAt_trigTestFun_y z).deriv

/-- The degree-6 Six-Hump Camelback benchmark polynomial on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def sixHumpCamelback (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (4 - (21 / 10 : ℝ) * (z 0) ^ 2 + (z 0) ^ 4 / 3) * (z 0) ^ 2 +
    z 0 * z 1 + (-4 + 4 * (z 1) ^ 2) * (z 1) ^ 2

/-- Definitional formula for `sixHumpCamelback`. -/
theorem sixHumpCamelback_def (z : EuclideanSpace ℝ (Fin 2)) :
    sixHumpCamelback z = (4 - (21 / 10 : ℝ) * (z 0) ^ 2 + (z 0) ^ 4 / 3) * (z 0) ^ 2 +
      z 0 * z 1 + (-4 + 4 * (z 1) ^ 2) * (z 1) ^ 2 := rfl

/-- Exact $x$-partial derivative of `sixHumpCamelback`. -/
noncomputable def sixHumpCamelbackDx (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  8 * z 0 - (42 / 5 : ℝ) * (z 0) ^ 3 + 2 * (z 0) ^ 5 + z 1

/-- Definitional formula for `sixHumpCamelbackDx`. -/
theorem sixHumpCamelbackDx_def (z : EuclideanSpace ℝ (Fin 2)) :
    sixHumpCamelbackDx z = 8 * z 0 - (42 / 5 : ℝ) * (z 0) ^ 3 + 2 * (z 0) ^ 5 + z 1 := rfl

/-- Exact $y$-partial derivative of `sixHumpCamelback`. -/
noncomputable def sixHumpCamelbackDy (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  z 0 - 8 * z 1 + 16 * (z 1) ^ 3

/-- Definitional formula for `sixHumpCamelbackDy`. -/
theorem sixHumpCamelbackDy_def (z : EuclideanSpace ℝ (Fin 2)) :
    sixHumpCamelbackDy z = z 0 - 8 * z 1 + 16 * (z 1) ^ 3 := rfl

/-- Exact $x$-partial derivative (`HasDerivAt`) of `sixHumpCamelback` at `z`. -/
theorem hasDerivAt_sixHumpCamelback_x (z : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun t : ℝ ↦ sixHumpCamelback (z + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
      (sixHumpCamelbackDx z) 0 := by
  have hx : HasDerivAt (fun t : ℝ ↦ z 0 + t) 1 0 := by
    simpa using (hasDerivAt_id' 0).const_add (z 0)
  have hsum := (((((hx.fun_pow 2).const_mul 4).add ((hx.fun_pow 4).const_mul (-(21 / 10 : ℝ)))).add
    ((hx.fun_pow 6).const_mul (1 / 3 : ℝ))).add (by simpa using hx.mul_const (z 1))).add_const
    ((-4 + 4 * (z 1) ^ 2) * (z 1) ^ 2)
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · simp only [Pi.add_apply]
    have hc := coord_add_single_zero z t
    rw [sixHumpCamelback_def, hc.1, hc.2]
    ring
  · rw [sixHumpCamelbackDx_def]
    simp only [add_zero]
    ring

/-- Exact $x$-partial derivative (`deriv`) of `sixHumpCamelback` at `z`. -/
theorem deriv_sixHumpCamelback_x (z : EuclideanSpace ℝ (Fin 2)) :
    deriv (fun t : ℝ ↦ sixHumpCamelback (z + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) 0 =
      sixHumpCamelbackDx z := (hasDerivAt_sixHumpCamelback_x z).deriv

/-- Exact $y$-partial derivative (`HasDerivAt`) of `sixHumpCamelback` at `z`. -/
theorem hasDerivAt_sixHumpCamelback_y (z : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun t : ℝ ↦ sixHumpCamelback (z + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
      (sixHumpCamelbackDy z) 0 := by
  have hy : HasDerivAt (fun t : ℝ ↦ z 1 + t) 1 0 := by
    simpa using (hasDerivAt_id' 0).const_add (z 1)
  have hsum := (((by simpa using hy.const_mul (z 0) :
    HasDerivAt (fun t : ℝ ↦ z 0 * (z 1 + t)) (z 0) 0).const_add
    ((4 - (21 / 10 : ℝ) * (z 0) ^ 2 + (z 0) ^ 4 / 3) * (z 0) ^ 2)).add
    ((hy.fun_pow 2).const_mul (-4))).add ((hy.fun_pow 4).const_mul 4)
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · simp only [Pi.add_apply]
    have hc := coord_add_single_one z t
    rw [sixHumpCamelback_def, hc.1, hc.2]
    ring
  · rw [sixHumpCamelbackDy_def]
    simp only [add_zero]
    ring

/-- Exact $y$-partial derivative (`deriv`) of `sixHumpCamelback` at `z`. -/
theorem deriv_sixHumpCamelback_y (z : EuclideanSpace ℝ (Fin 2)) :
    deriv (fun t : ℝ ↦ sixHumpCamelback (z + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) 0 =
      sixHumpCamelbackDy z := (hasDerivAt_sixHumpCamelback_y z).deriv

/-- Membership of `sixHumpCamelback` in the 2D polynomial subspace of total degree at most $6$. -/
theorem sixHumpCamelback_mem_euclideanPolySubspace :
    sixHumpCamelback ∈ RadialBasis.euclideanPolySubspace 2 6 := by
  let S := RadialBasis.euclideanPolySubspace 2 6
  have hexpand : sixHumpCamelback = (4 : ℝ) • RadialBasis.euclideanMonomial 2 ![2, 0] -
      (21 / 10 : ℝ) • RadialBasis.euclideanMonomial 2 ![4, 0] +
      (1 / 3 : ℝ) • RadialBasis.euclideanMonomial 2 ![6, 0] +
      RadialBasis.euclideanMonomial 2 ![1, 1] -
      (4 : ℝ) • RadialBasis.euclideanMonomial 2 ![0, 2] +
      (4 : ℝ) • RadialBasis.euclideanMonomial 2 ![0, 4] := by
    ext z
    simp only [sixHumpCamelback_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      RadialBasis.euclideanMonomial_def, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  have hm : ∀ a b : ℕ, a + b ≤ 6 → RadialBasis.euclideanMonomial 2 ![a, b] ∈ S := fun a b hab ↦
    RadialBasis.euclideanMonomial_mem_euclideanPolySubspace (by simpa [Fin.sum_univ_two] using hab)
  rw [hexpand]
  exact S.add_mem (S.sub_mem (S.add_mem (S.add_mem (S.sub_mem
    (S.smul_mem _ (hm 2 0 (by decide))) (S.smul_mem _ (hm 4 0 (by decide))))
    (S.smul_mem _ (hm 6 0 (by decide)))) (hm 1 1 (by decide)))
    (S.smul_mem _ (hm 0 2 (by decide)))) (S.smul_mem _ (hm 0 4 (by decide)))

/-- Discrete $L_\infty$ error $\max_{k \in \kappa} |f(k) - s(k)|$ (totalized to $0$ on empty). -/
noncomputable def discreteLInfError {κ : Type*} [Fintype κ] (f s : κ → ℝ) : ℝ :=
  if h : (Finset.univ : Finset κ).Nonempty then Finset.univ.sup' h fun k ↦ |f k - s k| else 0

/-- Definitional formula for `discreteLInfError`. -/
theorem discreteLInfError_def {κ : Type*} [Fintype κ] (f s : κ → ℝ) :
    discreteLInfError f s = if h : (Finset.univ : Finset κ).Nonempty then
      Finset.univ.sup' h fun k ↦ |f k - s k| else 0 := rfl

/-- On an empty evaluation index type `κ`, `discreteLInfError` equals $0$. -/
@[simp, grind =]
theorem discreteLInfError_of_isEmpty {κ : Type*} [Fintype κ] [IsEmpty κ]
    (f s : κ → ℝ) : discreteLInfError f s = 0 := by
  simp [discreteLInfError_def]

/-- Nonnegativity of `discreteLInfError`. -/
theorem discreteLInfError_nonneg {κ : Type*} [Fintype κ] (f s : κ → ℝ) :
    0 ≤ discreteLInfError f s := by
  rw [discreteLInfError_def]
  split_ifs with h
  · obtain ⟨k, hk⟩ := h
    exact le_trans (abs_nonneg _) (Finset.le_sup' (fun j ↦ |f j - s j|) hk)
  · exact le_rfl

/-- Every nodal absolute error $|f(k) - s(k)|$ is bounded above by `discreteLInfError f s`. -/
theorem abs_sub_le_discreteLInfError {κ : Type*} [Fintype κ] (f s : κ → ℝ) (k : κ) :
    |f k - s k| ≤ discreteLInfError f s := by
  have hne : (Finset.univ : Finset κ).Nonempty := ⟨k, Finset.mem_univ k⟩
  simp only [discreteLInfError_def, hne, ↓reduceDIte]
  exact Finset.le_sup' (fun j ↦ |f j - s j|) (Finset.mem_univ k)

/-- On nonempty `κ`, `discreteLInfError f s ≤ r` iff every residual satisfies
$|f(k) - s(k)| \le r$. -/
theorem discreteLInfError_le_iff {κ : Type*} [Fintype κ] [Nonempty κ] (f s : κ → ℝ) (r : ℝ) :
    discreteLInfError f s ≤ r ↔ ∀ k, |f k - s k| ≤ r := by
  simp only [discreteLInfError_def, Finset.univ_nonempty, ↓reduceDIte, Finset.sup'_le_iff,
    Finset.mem_univ, forall_true_left]

/-- Vanishing characterization: `discreteLInfError f s = 0` iff `f` and `s` agree on all nodes. -/
theorem discreteLInfError_eq_zero_iff {κ : Type*} [Fintype κ] (f s : κ → ℝ) :
    discreteLInfError f s = 0 ↔ ∀ k, f k = s k := by
  rw [discreteLInfError_def]
  split_ifs with h
  · rw [le_antisymm_iff]
    constructor
    · intro hle k
      exact sub_eq_zero.mp (abs_nonpos_iff.mp
        ((Finset.le_sup' (fun j ↦ |f j - s j|) (Finset.mem_univ k)).trans hle.1))
    · intro ha
      refine ⟨Finset.sup'_le h _ fun j _ ↦ by simp [ha j], ?_⟩
      obtain ⟨k, hk⟩ := h
      exact le_trans (abs_nonneg _) (Finset.le_sup' (fun j ↦ |f j - s j|) hk)
  · have : IsEmpty κ := ⟨fun k ↦ h ⟨k, Finset.mem_univ k⟩⟩
    simp [IsEmpty.forall_iff]

/-- Symmetry of `discreteLInfError`. -/
theorem discreteLInfError_symm {κ : Type*} [Fintype κ] (f s : κ → ℝ) :
    discreteLInfError f s = discreteLInfError s f := by
  simp only [discreteLInfError_def, abs_sub_comm]

/-- Total unknown count $3N + M$ of the polynomial-augmented 2D MHRBF linear system. -/
def mhrbfUnknownCount (N l : ℕ) : ℕ := 3 * N + polyBasisDim 2 l

/-- Definitional formula for `mhrbfUnknownCount`. -/
theorem mhrbfUnknownCount_def (N l : ℕ) :
    mhrbfUnknownCount N l = 3 * N + polyBasisDim 2 l := rfl

/-- Combinatorial formula $3N + \binom{l + 2}{2}$ for `mhrbfUnknownCount`. -/
theorem mhrbfUnknownCount_eq_choose (N l : ℕ) :
    mhrbfUnknownCount N l = 3 * N + (l + 2).choose 2 := by
  rw [mhrbfUnknownCount_def, polyBasisDim_def]

/-- Dimension-theoretic formula for `mhrbfUnknownCount` via `RadialBasis.euclideanPolySubspace`. -/
theorem mhrbfUnknownCount_eq_finrank (N l : ℕ) :
    mhrbfUnknownCount N l = 3 * N + Module.finrank ℝ (RadialBasis.euclideanPolySubspace 2 l) := by
  rw [mhrbfUnknownCount_def, polyBasisDim_eq_finrank]

/-- Equality of `mhrbfUnknownCount (Fintype.card ι) l` with the matrix dimension. -/
theorem mhrbfUnknownCount_eq_card (l : ℕ) (ι : Type*) [Fintype ι] :
    mhrbfUnknownCount (Fintype.card ι) l =
      Fintype.card ((ι ⊕ ι ⊕ ι) ⊕ MvPolynomial.PrincipalLattice 2 l) := by
  rw [mhrbfUnknownCount_def, polyBasisDim_eq_card, Fintype.card_sum, Fintype.card_sum,
    Fintype.card_sum]
  ring

/-- Node-count admissibility predicate $M \le N$ for 2D degree-$l$ augmenting polynomials. -/
def IsAdmissibleNodeCount (N l : ℕ) : Prop := polyBasisDim 2 l ≤ N

/-- Definitional formula for `IsAdmissibleNodeCount`. -/
theorem isAdmissibleNodeCount_def (N l : ℕ) :
    IsAdmissibleNodeCount N l = (polyBasisDim 2 l ≤ N) := rfl

/-- Characterization of `IsAdmissibleNodeCount`. -/
@[simp, grind =]
theorem isAdmissibleNodeCount_iff {N l : ℕ} :
    IsAdmissibleNodeCount N l ↔ polyBasisDim 2 l ≤ N := Iff.rfl

/-- Combinatorial characterization $\binom{l + 2}{2} \le N$ of `IsAdmissibleNodeCount`. -/
theorem isAdmissibleNodeCount_iff_choose {N l : ℕ} :
    IsAdmissibleNodeCount N l ↔ (l + 2).choose 2 ≤ N := by
  rw [isAdmissibleNodeCount_iff, polyBasisDim_def]

/-- Any finite node set `x : ι → EuclideanSpace ℝ (Fin 2)` unisolvent for degree-$l$ polynomials
satisfies `IsAdmissibleNodeCount (Fintype.card ι) l`. -/
theorem isAdmissibleNodeCount_of_isPolyUnisolventOn {l : ℕ} {ι : Type*} [Fintype ι]
    {x : ι → EuclideanSpace ℝ (Fin 2)} (huni : RadialBasis.IsPolyUnisolventOn 2 l x) :
    IsAdmissibleNodeCount (Fintype.card ι) l := by
  rw [isAdmissibleNodeCount_iff, polyBasisDim_def]
  have hle := RadialBasis.choose_le_card_of_isPolyUnisolventOn huni
  rw [Nat.add_comm 2 l] at hle
  rw [← Nat.choose_symm (by omega : 2 ≤ l + 2), Nat.add_sub_cancel]
  exact hle

end Benchmarks

end Papers.arxiv_2503_05752
