module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Gründler, Moritz Maibaum, Philipp
   Petersen, "Certified and accurate computation of function space norms of deep neural
   networks", arXiv:2603.06431v2, https://arxiv.org/abs/2603.06431. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntervalCalculus.BoxEnclosure
public import PaperLib.NumericalAnalysis.NeuralNetwork.ActivationRegions
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Papers.arxiv_2603_06431.BoxPartitionAndQuadrature
public import Papers.arxiv_2603_06431.SobolevAndBoxes

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.MvPolynomial.Monad

/-!
# Exact Integration on ReLU Activation Pieces and Higher-Order ReLU Networks

Formalizes the activation-piece check and exact quadrature integration material in Subsection 4.1
of Gründler–Maibaum–Petersen (`arXiv:2603.06431` v2):
1. Activation piece containment from singleton image
   (`subset_activationPiece_of_image_eq_singleton`), box-vertex criterion `prop:ActiPieceCheck`
   (`activationPattern_boxSet_singleton_iff_boxVertices`) with finite vertex-enumeration
   equivalence, and affine-linearity criterion `prop:AffLinPieceCheck`
   (`exists_affine_on_boxSet_of_boxVertices_singleton`).
2. Exact quadrature integration on activation-piece boxes (`rem:ExactIntegration`,
   `main.tex:1220–1222`, `main.tex:1158`, `main.tex:98–99`) for `Φ_i`
   (`exact_quadrature_relu_on_boxSet`), for `|Φ_i|^p̃` under the sharp condition `Even p̃` or
   constant output sign (`exact_quadrature_abs_pow_relu_on_boxSet`), and for the full
   vector-output `L^{p̃}` sum integrand `∑ i, |Φ_i|^p̃`
   (`exact_quadrature_sum_abs_pow_relu_on_boxSet`,
   `exact_quadrature_sum_abs_pow_relu_on_boxSet_of_vertices`), together with the vertex-sign
   equivalence (`relu_constSign_on_boxSet_iff_boxVertices`), Simpson's rule
   (`simpsonQuadratureRule1D`) with degree of exactness `3 > 1`, a concrete 1-hidden-layer
   counterexample showing necessity of the parity/sign hypothesis for `|Φ_i|^1` even when
   `1 < m` (`exactIntegration_abs_pow_odd_signChange_counterexample`), and a joint non-vacuity
   witness (`exact_quadrature_sum_abs_pow_relu_nonvacuous`).
3. Higher-order ReLU networks with activation `reluPow k x = (relu x)^k` (`rem:higher-orderReLU`,
   `main.tex:1223–1225`), proving polynomial representation of degree `≤ k ^ Φ.hiddenLength` on
   regions of constant hidden pre-activation sign (`exists_mvPolynomial_reluPow_of_constSign`),
   exact quadrature integration on subboxes (`exact_quadrature_reluPow_on_boxSet`,
   `exact_quadrature_reluPow_on_boxSet_of_degree`), and a joint non-vacuity witness
   (`exact_quadrature_reluPow_nonvacuous`).
-/

public section

namespace Papers.arxiv_2603_06431

open MeasureTheory Set

/-! ### Activation Pieces and Box Vertex Checks -/

/-- If the image of `S` under `Φ.activationPattern` is `{a}`, then `S ⊆ Φ.activationPiece a`. -/
theorem subset_activationPiece_of_image_eq_singleton (Φ : NeuralNetwork.ANN)
    {S : Set (Fin Φ.inDim → ℝ)} {a : NeuralNetwork.ANN.ActivationPattern Φ}
    (h : Φ.activationPattern '' S = {a}) :
    S ⊆ Φ.activationPiece a := by
  intro u hu
  rw [NeuralNetwork.ANN.mem_activationPiece_iff]
  have himg : Φ.activationPattern u ∈ ({a} : Set (NeuralNetwork.ANN.ActivationPattern Φ)) := by
    rw [← h]
    exact ⟨u, hu, rfl⟩
  exact Set.mem_singleton_iff.mp himg

/-- For a nonempty set `S`, `Φ.activationPattern '' S = {a}` iff `S ⊆ Φ.activationPiece a`. -/
theorem image_activationPattern_eq_singleton_iff (Φ : NeuralNetwork.ANN)
    {S : Set (Fin Φ.inDim → ℝ)} (hS : S.Nonempty)
    (a : NeuralNetwork.ANN.ActivationPattern Φ) :
    Φ.activationPattern '' S = {a} ↔ S ⊆ Φ.activationPiece a := by
  constructor
  · exact subset_activationPiece_of_image_eq_singleton Φ
  · intro hsub
    apply Set.Subset.antisymm
    · rintro _ ⟨u, hu, rfl⟩
      exact Set.mem_singleton_iff.mpr (NeuralNetwork.ANN.mem_activationPiece_iff.mp (hsub hu))
    · rintro _ rfl
      obtain ⟨u, hu⟩ := hS
      exact ⟨u, hu, NeuralNetwork.ANN.mem_activationPiece_iff.mp (hsub hu)⟩

private theorem boxVertices_nonempty {d : ℕ} (K : Fin d → NonemptyInterval ℝ) :
    (NonemptyInterval.boxVertices K).Nonempty :=
  ⟨NonemptyInterval.boxVertex K (fun _ ↦ false), ⟨fun _ ↦ false, rfl⟩⟩

/-- Finite vertex-enumeration equivalence: `Φ.activationPattern '' boxVertices K = {a}` iff
every one of the `2^d` vertices `NonemptyInterval.boxVertex K b` has activation pattern `a`. -/
theorem image_activationPattern_boxVertices_eq_singleton_iff (Φ : NeuralNetwork.ANN)
    (K : Fin Φ.inDim → NonemptyInterval ℝ) (a : NeuralNetwork.ANN.ActivationPattern Φ) :
    Φ.activationPattern '' NonemptyInterval.boxVertices K = {a} ↔
      ∀ b : Fin Φ.inDim → Bool, Φ.activationPattern (NonemptyInterval.boxVertex K b) = a := by
  rw [image_activationPattern_eq_singleton_iff Φ (boxVertices_nonempty K) a]
  constructor
  · intro hsub b
    exact NeuralNetwork.ANN.mem_activationPiece_iff.mp (hsub ⟨b, rfl⟩)
  · rintro hall _ ⟨b, rfl⟩
    exact NeuralNetwork.ANN.mem_activationPiece_iff.mpr (hall b)

/-- Finite vertex-enumeration criterion without pre-specifying `a`: `boxVertices K` has
singleton activation pattern iff every vertex agrees with the base vertex `fun _ ↦ false`. -/
theorem exists_image_activationPattern_boxVertices_eq_singleton_iff (Φ : NeuralNetwork.ANN)
    (K : Fin Φ.inDim → NonemptyInterval ℝ) :
    (∃ a : NeuralNetwork.ANN.ActivationPattern Φ,
        Φ.activationPattern '' NonemptyInterval.boxVertices K = {a}) ↔
      ∀ b : Fin Φ.inDim → Bool,
        Φ.activationPattern (NonemptyInterval.boxVertex K b) =
          Φ.activationPattern (NonemptyInterval.boxVertex K fun _ ↦ false) := by
  constructor
  · rintro ⟨a, ha⟩ b
    have hall := (image_activationPattern_boxVertices_eq_singleton_iff Φ K a).mp ha
    exact (hall b).trans (hall (fun _ ↦ false)).symm
  · intro hall
    refine ⟨Φ.activationPattern (NonemptyInterval.boxVertex K fun _ ↦ false), ?_⟩
    exact (image_activationPattern_boxVertices_eq_singleton_iff Φ K _).mpr hall

/-- Fixed-pattern form of Proposition `prop:ActiPieceCheck`: `boxSet K` has singleton
activation pattern `{a}` iff `boxVertices K` has singleton activation pattern `{a}`. -/
theorem activationPattern_boxSet_eq_singleton_iff_boxVertices (Φ : NeuralNetwork.ANN)
    (K : Fin Φ.inDim → NonemptyInterval ℝ) (a : NeuralNetwork.ANN.ActivationPattern Φ) :
    Φ.activationPattern '' NonemptyInterval.boxSet K = {a} ↔
      Φ.activationPattern '' NonemptyInterval.boxVertices K = {a} := by
  rw [image_activationPattern_eq_singleton_iff Φ (NonemptyInterval.boxSet_nonempty K) a,
    image_activationPattern_eq_singleton_iff Φ (boxVertices_nonempty K) a]
  constructor
  · intro hsub
    exact (NonemptyInterval.boxVertices_subset_boxSet K).trans hsub
  · intro hsub
    rw [← NonemptyInterval.convexHull_boxVertices_eq_boxSet K]
    exact convexHull_min hsub (Φ.convex_activationPiece a)

/-- Proposition `prop:ActiPieceCheck`: `Φ.activationPattern '' boxSet K` is a singleton iff
`Φ.activationPattern '' boxVertices K` is a singleton. -/
theorem activationPattern_boxSet_singleton_iff_boxVertices (Φ : NeuralNetwork.ANN)
    (K : Fin Φ.inDim → NonemptyInterval ℝ) :
    (∃ a : NeuralNetwork.ANN.ActivationPattern Φ,
        Φ.activationPattern '' NonemptyInterval.boxSet K = {a}) ↔
      (∃ a : NeuralNetwork.ANN.ActivationPattern Φ,
        Φ.activationPattern '' NonemptyInterval.boxVertices K = {a}) :=
  exists_congr (activationPattern_boxSet_eq_singleton_iff_boxVertices Φ K)

/-- If the vertices of `K` share activation pattern `a`, then `boxSet K ⊆ Φ.activationPiece a`. -/
theorem boxSet_subset_activationPiece_of_boxVertices (Φ : NeuralNetwork.ANN)
    {K : Fin Φ.inDim → NonemptyInterval ℝ} {a : NeuralNetwork.ANN.ActivationPattern Φ}
    (h : Φ.activationPattern '' NonemptyInterval.boxVertices K = {a}) :
    NonemptyInterval.boxSet K ⊆ Φ.activationPiece a :=
  subset_activationPiece_of_image_eq_singleton Φ
    ((activationPattern_boxSet_eq_singleton_iff_boxVertices Φ K a).mpr h)

/-- Proposition `prop:AffLinPieceCheck`: if the activation patterns of the vertices of `K`
coincide, then `Φ.realize relu` is affine linear on `boxSet K`. -/
theorem exists_affine_on_boxSet_of_boxVertices_singleton (Φ : NeuralNetwork.ANN)
    {K : Fin Φ.inDim → NonemptyInterval ℝ} {a : NeuralNetwork.ANN.ActivationPattern Φ}
    (h : Φ.activationPattern '' NonemptyInterval.boxVertices K = {a}) :
    ∃ (A : Matrix (Fin Φ.outDim) (Fin Φ.inDim) ℝ) (b : Fin Φ.outDim → ℝ),
      ∀ u ∈ NonemptyInterval.boxSet K, Φ.realize NeuralNetwork.relu u = A.mulVec u + b := by
  obtain ⟨A, b, haff⟩ := Φ.exists_affine_on_activationPiece a
  have hsub := boxSet_subset_activationPiece_of_boxVertices Φ h
  exact ⟨A, b, fun u hu ↦ haff u (hsub hu)⟩

/-! ### Exact Quadrature Integration on ReLU Pieces -/

/-- If `f` agrees on `boxSet K` (`K ≤ Ω`) with a polynomial of total degree `≤ m`, and `I` is
exact for polynomials of total degree `≤ m`, then `I.eval f K = ∫ u in boxSet K, f u`. -/
theorem QuadratureRule.eval_eq_setIntegral_of_eqOn_mvPolynomial {d : ℕ}
    {Ω : Fin d → NonemptyInterval ℝ} {I : QuadratureRule d Ω} {m : ℕ}
    (hI : I.IsExactFor {g | ∃ p : MvPolynomial (Fin d) ℝ, p.totalDegree ≤ m ∧
      g = fun u ↦ MvPolynomial.eval u p})
    {K : Fin d → NonemptyInterval ℝ} (hK : K ≤ Ω) {f : (Fin d → ℝ) → ℝ}
    {p : MvPolynomial (Fin d) ℝ} (hp : p.totalDegree ≤ m)
    (hf : ∀ u ∈ NonemptyInterval.boxSet K, f u = MvPolynomial.eval u p) :
    I.eval f K = ∫ u in NonemptyInterval.boxSet K, f u := by
  have heval : I.eval f K = I.eval (fun u ↦ MvPolynomial.eval u p) K := by
    rw [QuadratureRule.eval_def, QuadratureRule.eval_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hf (I.nodes K j) (I.mem_box K hK j)]
  have hint : ∫ u in NonemptyInterval.boxSet K, f u =
      ∫ u in NonemptyInterval.boxSet K, MvPolynomial.eval u p :=
    MeasureTheory.setIntegral_congr_fun (measurableSet_boxSet K) hf
  rw [QuadratureRule.isExactFor_iff] at hI
  have hex := hI (fun u ↦ MvPolynomial.eval u p) ⟨p, hp, rfl⟩ K hK
  exact heval.trans (hex.trans hint.symm)

private noncomputable def affineComponentPoly {d m : ℕ}
    (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) (i : Fin m) :
    MvPolynomial (Fin d) ℝ :=
  MvPolynomial.C (b i) + ∑ j : Fin d, MvPolynomial.C (A i j) * MvPolynomial.X j

private lemma eval_affineComponentPoly {d m : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (i : Fin m) (u : Fin d → ℝ) :
    MvPolynomial.eval u (affineComponentPoly A b i) = (A.mulVec u + b) i := by
  simp only [affineComponentPoly, map_add, map_sum, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X, Pi.add_apply, Matrix.mulVec, dotProduct]
  rw [add_comm]

private lemma totalDegree_affineComponentPoly {d m : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (b : Fin m → ℝ) (i : Fin m) :
    (affineComponentPoly A b i).totalDegree ≤ 1 := by
  rw [affineComponentPoly]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · simp
  · refine (MvPolynomial.totalDegree_finsetSum Finset.univ _).trans ?_
    refine Finset.sup_le fun j _ ↦ ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hX : (MvPolynomial.X j : MvPolynomial (Fin d) ℝ).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_X j).le
    simp [MvPolynomial.totalDegree_C]

/-- Remark `rem:ExactIntegration` (`main.tex:1220–1222`, `main.tex:1158`): if `K ≤ Ω`, the
vertex activation patterns of `K` form `{a}`, and `I` is exact for polynomials of total degree
`≤ m` with `1 ≤ m`, then `I` integrates every output component `Φ_i` on `boxSet K` with zero
error. -/
theorem exact_quadrature_relu_on_boxSet (Φ : NeuralNetwork.ANN)
    {Ω : Fin Φ.inDim → NonemptyInterval ℝ} {I : QuadratureRule Φ.inDim Ω} {m : ℕ} (hm : 1 ≤ m)
    (hI : I.IsExactFor {g | ∃ p : MvPolynomial (Fin Φ.inDim) ℝ, p.totalDegree ≤ m ∧
      g = fun u ↦ MvPolynomial.eval u p})
    {K : Fin Φ.inDim → NonemptyInterval ℝ} (hK : K ≤ Ω)
    {a : NeuralNetwork.ANN.ActivationPattern Φ}
    (ha : Φ.activationPattern '' NonemptyInterval.boxVertices K = {a}) (i : Fin Φ.outDim) :
    I.eval (fun u ↦ Φ.realize NeuralNetwork.relu u i) K =
      ∫ u in NonemptyInterval.boxSet K, Φ.realize NeuralNetwork.relu u i := by
  obtain ⟨A, b, haff⟩ := exists_affine_on_boxSet_of_boxVertices_singleton Φ ha
  refine QuadratureRule.eval_eq_setIntegral_of_eqOn_mvPolynomial hI hK
    ((totalDegree_affineComponentPoly A b i).trans hm) fun u hu ↦ ?_
  rw [haff u hu, eval_affineComponentPoly]

/-- Corollary of `exact_quadrature_relu_on_boxSet` assuming `I.HasDegreeOfExactness m`
(`1 ≤ m`). -/
theorem exact_quadrature_relu_on_boxSet_of_degree (Φ : NeuralNetwork.ANN)
    {Ω : Fin Φ.inDim → NonemptyInterval ℝ} {I : QuadratureRule Φ.inDim Ω} {m : ℕ} (hm : 1 ≤ m)
    (hI : I.HasDegreeOfExactness m)
    {K : Fin Φ.inDim → NonemptyInterval ℝ} (hK : K ≤ Ω)
    {a : NeuralNetwork.ANN.ActivationPattern Φ}
    (ha : Φ.activationPattern '' NonemptyInterval.boxVertices K = {a}) (i : Fin Φ.outDim) :
    I.eval (fun u ↦ Φ.realize NeuralNetwork.relu u i) K =
      ∫ u in NonemptyInterval.boxSet K, Φ.realize NeuralNetwork.relu u i :=
  exact_quadrature_relu_on_boxSet Φ hm
    ((QuadratureRule.hasDegreeOfExactness_iff I m).mp hI).1 hK ha i

private lemma convex_nonneg_affine {d m : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (i : Fin m) :
    Convex ℝ {u : Fin d → ℝ | 0 ≤ (A.mulVec u + b) i} := by
  intro u hu v hv α β hα hβ hαβ
  change 0 ≤ (A.mulVec (α • u + β • v) + b) i
  have heq : (A.mulVec (α • u + β • v) + b) i =
      α * (A.mulVec u + b) i + β * (A.mulVec v + b) i := by
    simp only [Pi.add_apply, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    have hb : b i = α * b i + β * b i := by
      calc b i = (α + β) * b i := by rw [hαβ, one_mul]
        _ = α * b i + β * b i := add_mul _ _ _
    linarith
  rw [heq]
  exact add_nonneg (mul_nonneg hα hu) (mul_nonneg hβ hv)

private lemma convex_nonpos_affine {d m : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (i : Fin m) :
    Convex ℝ {u : Fin d → ℝ | (A.mulVec u + b) i ≤ 0} := by
  intro u hu v hv α β hα hβ hαβ
  change (A.mulVec (α • u + β • v) + b) i ≤ 0
  have heq : (A.mulVec (α • u + β • v) + b) i =
      α * (A.mulVec u + b) i + β * (A.mulVec v + b) i := by
    simp only [Pi.add_apply, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    have hb : b i = α * b i + β * b i := by
      calc b i = (α + β) * b i := by rw [hαβ, one_mul]
        _ = α * b i + β * b i := add_mul _ _ _
    linarith
  rw [heq]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hα hu) (mul_nonpos_of_nonneg_of_nonpos hβ hv)

/-- On an activation-piece box `K`, nonnegativity of `Φ_i` on `boxSet K` holds iff it holds on
the `2^d` vertices `boxVertices K`. -/
theorem relu_nonneg_on_boxSet_iff_boxVertices (Φ : NeuralNetwork.ANN)
    {K : Fin Φ.inDim → NonemptyInterval ℝ} {a : NeuralNetwork.ANN.ActivationPattern Φ}
    (ha : Φ.activationPattern '' NonemptyInterval.boxVertices K = {a}) (i : Fin Φ.outDim) :
    (∀ u ∈ NonemptyInterval.boxSet K, 0 ≤ Φ.realize NeuralNetwork.relu u i) ↔
      ∀ v ∈ NonemptyInterval.boxVertices K, 0 ≤ Φ.realize NeuralNetwork.relu v i := by
  constructor
  · intro h u hu
    exact h u (NonemptyInterval.boxVertices_subset_boxSet K hu)
  · intro hv u hu
    obtain ⟨A, b, haff⟩ := exists_affine_on_boxSet_of_boxVertices_singleton Φ ha
    have hsub : NonemptyInterval.boxVertices K ⊆ {x : Fin Φ.inDim → ℝ | 0 ≤ (A.mulVec x + b) i} :=
      fun v hvm ↦ by
        change 0 ≤ (A.mulVec v + b) i
        rw [← haff v (NonemptyInterval.boxVertices_subset_boxSet K hvm)]
        exact hv v hvm
    have hconv := convexHull_min hsub (convex_nonneg_affine A b i)
    rw [NonemptyInterval.convexHull_boxVertices_eq_boxSet K] at hconv
    rw [haff u hu]
    exact hconv hu

/-- On an activation-piece box `K`, nonpositivity of `Φ_i` on `boxSet K` holds iff it holds on
the `2^d` vertices `boxVertices K`. -/
theorem relu_nonpos_on_boxSet_iff_boxVertices (Φ : NeuralNetwork.ANN)
    {K : Fin Φ.inDim → NonemptyInterval ℝ} {a : NeuralNetwork.ANN.ActivationPattern Φ}
    (ha : Φ.activationPattern '' NonemptyInterval.boxVertices K = {a}) (i : Fin Φ.outDim) :
    (∀ u ∈ NonemptyInterval.boxSet K, Φ.realize NeuralNetwork.relu u i ≤ 0) ↔
      ∀ v ∈ NonemptyInterval.boxVertices K, Φ.realize NeuralNetwork.relu v i ≤ 0 := by
  constructor
  · intro h u hu
    exact h u (NonemptyInterval.boxVertices_subset_boxSet K hu)
  · intro hv u hu
    obtain ⟨A, b, haff⟩ := exists_affine_on_boxSet_of_boxVertices_singleton Φ ha
    have hsub : NonemptyInterval.boxVertices K ⊆ {x : Fin Φ.inDim → ℝ | (A.mulVec x + b) i ≤ 0} :=
      fun v hvm ↦ by
        change (A.mulVec v + b) i ≤ 0
        rw [← haff v (NonemptyInterval.boxVertices_subset_boxSet K hvm)]
        exact hv v hvm
    have hconv := convexHull_min hsub (convex_nonpos_affine A b i)
    rw [NonemptyInterval.convexHull_boxVertices_eq_boxSet K] at hconv
    rw [haff u hu]
    exact hconv hu

/-- On an activation-piece box `K`, `Φ_i` has constant sign on `boxSet K` iff it has constant
sign on `boxVertices K`. -/
theorem relu_constSign_on_boxSet_iff_boxVertices (Φ : NeuralNetwork.ANN)
    {K : Fin Φ.inDim → NonemptyInterval ℝ} {a : NeuralNetwork.ANN.ActivationPattern Φ}
    (ha : Φ.activationPattern '' NonemptyInterval.boxVertices K = {a}) (i : Fin Φ.outDim) :
    ((∀ u ∈ NonemptyInterval.boxSet K, 0 ≤ Φ.realize NeuralNetwork.relu u i) ∨
        (∀ u ∈ NonemptyInterval.boxSet K, Φ.realize NeuralNetwork.relu u i ≤ 0)) ↔
      ((∀ v ∈ NonemptyInterval.boxVertices K, 0 ≤ Φ.realize NeuralNetwork.relu v i) ∨
        (∀ v ∈ NonemptyInterval.boxVertices K, Φ.realize NeuralNetwork.relu v i ≤ 0)) := by
  rw [relu_nonneg_on_boxSet_iff_boxVertices Φ ha i, relu_nonpos_on_boxSet_iff_boxVertices Φ ha i]

/-- Sharp corrected form of Remark `rem:ExactIntegration` (`main.tex:1220–1222`) and
`main.tex:1158` for `|Φ_i(u)|^p̃`: on an activation-piece box `K ≤ Ω`, if `I` is exact for
polynomials of total degree `≤ m` with `p̃ ≤ m`, and either `Even p̃` or `Φ_i` does not change
sign on `K`, then `I` integrates `|Φ_i|^p̃` on `K` with zero error. -/
theorem exact_quadrature_abs_pow_relu_on_boxSet (Φ : NeuralNetwork.ANN)
    {Ω : Fin Φ.inDim → NonemptyInterval ℝ} {I : QuadratureRule Φ.inDim Ω} {ptilde m : ℕ}
    (hpt : ptilde ≤ m)
    (hI : I.IsExactFor {g | ∃ p : MvPolynomial (Fin Φ.inDim) ℝ, p.totalDegree ≤ m ∧
      g = fun u ↦ MvPolynomial.eval u p})
    {K : Fin Φ.inDim → NonemptyInterval ℝ} (hK : K ≤ Ω)
    {a : NeuralNetwork.ANN.ActivationPattern Φ}
    (ha : Φ.activationPattern '' NonemptyInterval.boxVertices K = {a}) (i : Fin Φ.outDim)
    (hsign : Even ptilde ∨
      (∀ u ∈ NonemptyInterval.boxSet K, 0 ≤ Φ.realize NeuralNetwork.relu u i) ∨
      (∀ u ∈ NonemptyInterval.boxSet K, Φ.realize NeuralNetwork.relu u i ≤ 0)) :
    I.eval (fun u ↦ |Φ.realize NeuralNetwork.relu u i| ^ ptilde) K =
      ∫ u in NonemptyInterval.boxSet K, |Φ.realize NeuralNetwork.relu u i| ^ ptilde := by
  obtain ⟨A, b, haff⟩ := exists_affine_on_boxSet_of_boxVertices_singleton Φ ha
  let L := affineComponentPoly A b i
  have hLdeg : L.totalDegree ≤ 1 := totalDegree_affineComponentPoly A b i
  have hLpow : (L ^ ptilde).totalDegree ≤ m := by
    calc (L ^ ptilde).totalDegree
        ≤ ptilde * L.totalDegree := MvPolynomial.totalDegree_pow L ptilde
      _ ≤ ptilde * 1 := Nat.mul_le_mul_left ptilde hLdeg
      _ ≤ m := by simpa using hpt
  rcases hsign with heven | hpos | hneg
  · refine QuadratureRule.eval_eq_setIntegral_of_eqOn_mvPolynomial hI hK hLpow fun u hu ↦ ?_
    rw [heven.pow_abs, haff u hu, ← eval_affineComponentPoly A b i u, map_pow]
  · refine QuadratureRule.eval_eq_setIntegral_of_eqOn_mvPolynomial hI hK hLpow fun u hu ↦ ?_
    rw [abs_of_nonneg (hpos u hu), haff u hu, ← eval_affineComponentPoly A b i u, map_pow]
  · refine QuadratureRule.eval_eq_setIntegral_of_eqOn_mvPolynomial
        hI hK (p := (-L) ^ ptilde) ?_ ?_
    · calc ((-L) ^ ptilde).totalDegree
          ≤ ptilde * (-L).totalDegree := MvPolynomial.totalDegree_pow (-L) ptilde
        _ = ptilde * L.totalDegree := by rw [MvPolynomial.totalDegree_neg]
        _ ≤ ptilde * 1 := Nat.mul_le_mul_left ptilde hLdeg
        _ ≤ m := by simpa using hpt
    · intro u hu
      rw [abs_of_nonpos (hneg u hu), haff u hu, ← eval_affineComponentPoly A b i u, map_pow,
        map_neg]

/-- Vertex-check form of `exact_quadrature_abs_pow_relu_on_boxSet`: checking `Even p̃` or constant
sign on `boxVertices K` suffices for exact quadrature of `|Φ_i|^p̃`. -/
theorem exact_quadrature_abs_pow_relu_on_boxSet_of_vertices (Φ : NeuralNetwork.ANN)
    {Ω : Fin Φ.inDim → NonemptyInterval ℝ} {I : QuadratureRule Φ.inDim Ω} {ptilde m : ℕ}
    (hpt : ptilde ≤ m)
    (hI : I.IsExactFor {g | ∃ p : MvPolynomial (Fin Φ.inDim) ℝ, p.totalDegree ≤ m ∧
      g = fun u ↦ MvPolynomial.eval u p})
    {K : Fin Φ.inDim → NonemptyInterval ℝ} (hK : K ≤ Ω)
    {a : NeuralNetwork.ANN.ActivationPattern Φ}
    (ha : Φ.activationPattern '' NonemptyInterval.boxVertices K = {a}) (i : Fin Φ.outDim)
    (hsign : Even ptilde ∨
      (∀ v ∈ NonemptyInterval.boxVertices K, 0 ≤ Φ.realize NeuralNetwork.relu v i) ∨
      (∀ v ∈ NonemptyInterval.boxVertices K, Φ.realize NeuralNetwork.relu v i ≤ 0)) :
    I.eval (fun u ↦ |Φ.realize NeuralNetwork.relu u i| ^ ptilde) K =
      ∫ u in NonemptyInterval.boxSet K, |Φ.realize NeuralNetwork.relu u i| ^ ptilde := by
  refine exact_quadrature_abs_pow_relu_on_boxSet Φ hpt hI hK ha i ?_
  rcases hsign with heven | hpos | hneg
  · exact .inl heven
  · exact .inr (.inl ((relu_nonneg_on_boxSet_iff_boxVertices Φ ha i).mpr hpos))
  · exact .inr (.inr ((relu_nonpos_on_boxSet_iff_boxVertices Φ ha i).mpr hneg))

/-- Evaluation of a quadrature rule commutes with finite sums of integrands. -/
theorem QuadratureRule.eval_finset_sum {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    (I : QuadratureRule d Ω) {ι : Type*} (s : Finset ι) (f : ι → (Fin d → ℝ) → ℝ)
    (K : Fin d → NonemptyInterval ℝ) :
    I.eval (fun u ↦ ∑ i ∈ s, f i u) K = ∑ i ∈ s, I.eval (f i) K := by
  rw [QuadratureRule.eval_def]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← QuadratureRule.eval_def]

/-- Exact quadrature integration on activation-piece boxes (`rem:ExactIntegration`,
`main.tex:1220–1222`, `main.tex:98–99`, `main.tex:1158`) for the full vector-output `L^{p̃}`
integrand `u ↦ ∑ i, |Φ_i(u)|^p̃`: on `K ≤ Ω`, if `I` is exact for polynomials of total degree
`≤ m` with `p̃ ≤ m`, and either `Even p̃` or every output component `Φ_i` has constant sign on `K`,
then `I` integrates `∑ i, |Φ_i|^p̃` on `K` with zero error. -/
theorem exact_quadrature_sum_abs_pow_relu_on_boxSet (Φ : NeuralNetwork.ANN)
    {Ω : Fin Φ.inDim → NonemptyInterval ℝ} {I : QuadratureRule Φ.inDim Ω} {ptilde m : ℕ}
    (hpt : ptilde ≤ m)
    (hI : I.IsExactFor {g | ∃ p : MvPolynomial (Fin Φ.inDim) ℝ, p.totalDegree ≤ m ∧
      g = fun u ↦ MvPolynomial.eval u p})
    {K : Fin Φ.inDim → NonemptyInterval ℝ} (hK : K ≤ Ω)
    {a : NeuralNetwork.ANN.ActivationPattern Φ}
    (ha : Φ.activationPattern '' NonemptyInterval.boxVertices K = {a})
    (hsign : Even ptilde ∨
      ∀ i : Fin Φ.outDim,
        (∀ u ∈ NonemptyInterval.boxSet K, 0 ≤ Φ.realize NeuralNetwork.relu u i) ∨
        (∀ u ∈ NonemptyInterval.boxSet K, Φ.realize NeuralNetwork.relu u i ≤ 0)) :
    I.eval (fun u ↦ ∑ i : Fin Φ.outDim, |Φ.realize NeuralNetwork.relu u i| ^ ptilde) K =
      ∫ u in NonemptyInterval.boxSet K,
        ∑ i : Fin Φ.outDim, |Φ.realize NeuralNetwork.relu u i| ^ ptilde := by
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin Φ.outDim)),
      IntegrableOn (fun u ↦ |Φ.realize NeuralNetwork.relu u i| ^ ptilde)
        (NonemptyInterval.boxSet K) volume := fun i _ ↦
    ((((continuous_apply i).comp
      (Φ.continuous_realize NeuralNetwork.continuous_relu)).abs.pow
        ptilde).continuousOn).integrableOn_compact (NonemptyInterval.isCompact_boxSet K)
  rw [QuadratureRule.eval_finset_sum, MeasureTheory.integral_finsetSum Finset.univ hint]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact exact_quadrature_abs_pow_relu_on_boxSet Φ hpt hI hK ha i (hsign.imp id fun h ↦ h i)

/-- Vertex-check form of `exact_quadrature_sum_abs_pow_relu_on_boxSet` (`rem:ExactIntegration`,
`main.tex:1220–1222`, `main.tex:98–99`): checking `Even p̃` or constant componentwise sign on the
`2^d` vertices `boxVertices K` suffices for exact quadrature of `u ↦ ∑ i, |Φ_i(u)|^p̃` on `K`. -/
theorem exact_quadrature_sum_abs_pow_relu_on_boxSet_of_vertices (Φ : NeuralNetwork.ANN)
    {Ω : Fin Φ.inDim → NonemptyInterval ℝ} {I : QuadratureRule Φ.inDim Ω} {ptilde m : ℕ}
    (hpt : ptilde ≤ m)
    (hI : I.IsExactFor {g | ∃ p : MvPolynomial (Fin Φ.inDim) ℝ, p.totalDegree ≤ m ∧
      g = fun u ↦ MvPolynomial.eval u p})
    {K : Fin Φ.inDim → NonemptyInterval ℝ} (hK : K ≤ Ω)
    {a : NeuralNetwork.ANN.ActivationPattern Φ}
    (ha : Φ.activationPattern '' NonemptyInterval.boxVertices K = {a})
    (hsign : Even ptilde ∨
      ∀ i : Fin Φ.outDim,
        (∀ v ∈ NonemptyInterval.boxVertices K, 0 ≤ Φ.realize NeuralNetwork.relu v i) ∨
        (∀ v ∈ NonemptyInterval.boxVertices K, Φ.realize NeuralNetwork.relu v i ≤ 0)) :
    I.eval (fun u ↦ ∑ i : Fin Φ.outDim, |Φ.realize NeuralNetwork.relu u i| ^ ptilde) K =
      ∫ u in NonemptyInterval.boxSet K,
        ∑ i : Fin Φ.outDim, |Φ.realize NeuralNetwork.relu u i| ^ ptilde := by
  refine exact_quadrature_sum_abs_pow_relu_on_boxSet Φ hpt hI hK ha ?_
  rcases hsign with heven | hvert
  · exact .inl heven
  · refine .inr fun i ↦ ?_
    rcases hvert i with hpos | hneg
    · exact .inl ((relu_nonneg_on_boxSet_iff_boxVertices Φ ha i).mpr hpos)
    · exact .inr ((relu_nonpos_on_boxSet_iff_boxVertices Φ ha i).mpr hneg)

/-! #### Counterexample to `|Φ|^p̃` Exactness (`rem:ExactIntegration`, `main.tex:1220–1222`) -/

private lemma setIntegral_fin_one_boxSet (L : Fin 1 → NonemptyInterval ℝ) (g : ℝ → ℝ) :
    ∫ u in NonemptyInterval.boxSet L, g (u 0) = ∫ t in (L 0).fst..(L 0).snd, g t := by
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp : MeasurePreserving e volume volume :=
    MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  have hpre : e ⁻¹' Set.Icc (L 0).fst (L 0).snd = NonemptyInterval.boxSet L := by
    ext u
    simp only [Set.mem_preimage, Set.mem_Icc, NonemptyInterval.mem_boxSet_iff, e,
      MeasurableEquiv.funUnique_apply]
    exact ⟨fun h i ↦ by fin_cases i; exact h, fun h ↦ h 0⟩
  have hch := hmp.setIntegral_preimage_emb e.measurableEmbedding g
    (Set.Icc (L 0).fst (L 0).snd)
  rw [hpre] at hch
  have he_g : (fun u : Fin 1 → ℝ ↦ g (e u)) = (fun u ↦ g (u 0)) := funext fun _ ↦ rfl
  rw [he_g] at hch
  rw [hch, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (L 0).fst_le_snd]

private lemma setIntegral_abs_unitIntervalBox1 :
    ∫ u in NonemptyInterval.boxSet
        (fun _ : Fin 1 ↦ (⟨(-1, 1), by norm_num⟩ : NonemptyInterval ℝ)),
      |u 0| = 1 := by
  let K : Fin 1 → NonemptyInterval ℝ := fun _ ↦ ⟨(-1, 1), by norm_num⟩
  change ∫ u in NonemptyInterval.boxSet K, |u 0| = 1
  rw [setIntegral_fin_one_boxSet]
  change ∫ t in (-1 : ℝ)..1, |t| = 1
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (continuous_abs.intervalIntegrable (-1) 0) (continuous_abs.intervalIntegrable 0 1)]
  have hleft : ∫ t in (-1 : ℝ)..0, |t| = 1 / 2 := by
    have hcongr : ∫ t in (-1 : ℝ)..0, |t| = ∫ t in (-1 : ℝ)..0, (-t) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at ht
      exact abs_of_nonpos ht.2
    rw [hcongr, intervalIntegral.integral_neg, integral_id]
    norm_num
  have hright : ∫ t in (0 : ℝ)..1, |t| = 1 / 2 := by
    have hcongr : ∫ t in (0 : ℝ)..1, |t| = ∫ t in (0 : ℝ)..1, t := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      exact abs_of_nonneg ht.1
    rw [hcongr, integral_id]
    norm_num
  rw [hleft, hright]
  norm_num

/-- The 3-point Simpson quadrature rule on 1D boxes
`ℐ(f, [a, b]) = ((b - a) / 6) (f a + 4 f ((a + b) / 2) + f b)`. -/
noncomputable def simpsonQuadratureRule1D (Ω : Fin 1 → NonemptyInterval ℝ) :
    QuadratureRule 1 Ω where
  numPoints _ := 3
  weights L k := if k = 1 then (2 / 3 : ℝ) * (L 0).length else (1 / 6 : ℝ) * (L 0).length
  nodes L k _ :=
    if k = 0 then (L 0).fst
    else if k = 1 then ((L 0).fst + (L 0).snd) / 2
    else (L 0).snd
  mem_box L _ k i := by
    fin_cases i
    fin_cases k
    · exact ⟨le_rfl, (L 0).fst_le_snd⟩
    · change (L 0).fst ≤ ((L 0).fst + (L 0).snd) / 2 ∧
        ((L 0).fst + (L 0).snd) / 2 ≤ (L 0).snd
      constructor <;> linarith [(L 0).fst_le_snd]
    · exact ⟨(L 0).fst_le_snd, le_rfl⟩

@[simp]
theorem simpsonQuadratureRule1D_eval (Ω : Fin 1 → NonemptyInterval ℝ)
    (f : (Fin 1 → ℝ) → ℝ) (L : Fin 1 → NonemptyInterval ℝ) :
    (simpsonQuadratureRule1D Ω).eval f L =
      ((L 0).length / 6) *
        (f (fun _ ↦ (L 0).fst) + 4 * f (fun _ ↦ ((L 0).fst + (L 0).snd) / 2) +
          f (fun _ ↦ (L 0).snd)) := by
  simp only [QuadratureRule.eval_def, simpsonQuadratureRule1D, Fin.sum_univ_three]
  norm_num
  ring

private lemma mvPolynomial_eval_fin_one_totalDegree_le_three (p : MvPolynomial (Fin 1) ℝ)
    (hp : p.totalDegree ≤ 3) (x : Fin 1 → ℝ) :
    MvPolynomial.eval x p =
      ∑ k ∈ Finset.range 4, p.coeff (Finsupp.single 0 k) * (x 0) ^ k := by
  classical
  rw [MvPolynomial.eval_eq']
  have hsub : p.support ⊆ Finset.image (Finsupp.single (0 : Fin 1)) (Finset.range 4) := by
    intro m hm
    have hmdeg : (∑ i ∈ m.support, m i) ≤ 3 :=
      (Finset.le_sup (f := fun s : Fin 1 →₀ ℕ ↦ ∑ i ∈ s.support, s i) hm).trans hp
    have hm0 : m 0 ≤ 3 := by
      by_cases h0 : (0 : Fin 1) ∈ m.support
      · exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h0).trans hmdeg
      · rw [Finsupp.notMem_support_iff.mp h0]
        exact Nat.zero_le _
    refine Finset.mem_image.mpr ⟨m 0, Finset.mem_range.mpr (by omega), ?_⟩
    exact Finsupp.ext fun i ↦ by fin_cases i; simp
  rw [Finset.sum_subset hsub (fun m _ hm ↦ by simp [MvPolynomial.notMem_support_iff.mp hm])]
  rw [Finset.sum_image (fun a _ b _ hab ↦ by
    have := congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) hab
    simpa using this)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

/-- On every nondegenerate 1D box `Ω`, `simpsonQuadratureRule1D Ω` has nonnegative weights, is
exact for constants, and has degree of exactness `3`. -/
theorem simpsonQuadratureRule1D_hasDegreeOfExactness_three
    {Ω : Fin 1 → NonemptyInterval ℝ} (hΩ : (Ω 0).fst < (Ω 0).snd) :
    (simpsonQuadratureRule1D Ω).IsPositiveWeightExactConst ∧
      (simpsonQuadratureRule1D Ω).HasDegreeOfExactness 3 := by
  have hex3 :
      (simpsonQuadratureRule1D Ω).IsExactFor
        {f | ∃ p : MvPolynomial (Fin 1) ℝ, p.totalDegree ≤ 3 ∧
          f = fun x ↦ MvPolynomial.eval x p} := by
    rw [QuadratureRule.isExactFor_iff]
    rintro _ ⟨p, hp, rfl⟩ L _
    let c : ℕ → ℝ := fun k ↦ p.coeff (Finsupp.single 0 k)
    have hfun : (fun x : Fin 1 → ℝ ↦ MvPolynomial.eval x p) =
        fun x ↦ (((c 0 * x 0 ^ 0 + c 1 * x 0 ^ 1) + c 2 * x 0 ^ 2) + c 3 * x 0 ^ 3) := by
      funext x
      rw [mvPolynomial_eval_fin_one_totalDegree_le_three p hp x]
      simp only [c, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [hfun, setIntegral_fin_one_boxSet L
      (fun t ↦ (((c 0 * t ^ 0 + c 1 * t ^ 1) + c 2 * t ^ 2) + c 3 * t ^ 3))]
    have hi : ∀ k : ℕ, IntervalIntegrable (fun t : ℝ ↦ c k * t ^ k) volume
        (L 0).fst (L 0).snd :=
      fun k ↦ (by continuity : Continuous (fun t : ℝ ↦ c k * t ^ k)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (((hi 0).add (hi 1)).add (hi 2)) (hi 3),
      intervalIntegral.integral_add ((hi 0).add (hi 1)) (hi 2),
      intervalIntegral.integral_add (hi 0) (hi 1)]
    simp_rw [intervalIntegral.integral_const_mul, integral_pow]
    rw [simpsonQuadratureRule1D_eval]
    change (((L 0).snd - (L 0).fst) / 6) * _ = _
    norm_num
    ring
  have hpos : (simpsonQuadratureRule1D Ω).IsPositiveWeightExactConst := by
    rw [QuadratureRule.isPositiveWeightExactConst_iff]
    refine ⟨fun L _ k ↦ ?_, ?_⟩
    · dsimp [simpsonQuadratureRule1D]
      split_ifs <;> exact mul_nonneg (by norm_num) (L 0).length_nonneg
    · rw [QuadratureRule.isExactFor_iff]
      rintro _ ⟨c, rfl⟩ L hL
      exact ((QuadratureRule.isExactFor_iff _ _).mp hex3) _
        ⟨MvPolynomial.C c, by simp, funext fun _ ↦ by simp⟩ L hL
  refine ⟨hpos, (QuadratureRule.hasDegreeOfExactness_iff _ 3).mpr ⟨hex3, ?_⟩⟩
  rw [QuadratureRule.isExactFor_iff]
  intro hex4
  set mid : ℝ := ((Ω 0).fst + (Ω 0).snd) / 2
  set h : ℝ := ((Ω 0).snd - (Ω 0).fst) / 2
  have hh : 0 < h := by dsimp [h]; linarith
  let p : MvPolynomial (Fin 1) ℝ := (MvPolynomial.X 0 - MvPolynomial.C mid) ^ 4
  have hp_deg : p.totalDegree ≤ 4 := by
    have hsub :
        (MvPolynomial.X 0 - MvPolynomial.C mid : MvPolynomial (Fin 1) ℝ).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_sub _ _).trans
        (max_le (MvPolynomial.totalDegree_X 0).le (by simp))
    dsimp only [p]
    calc ((MvPolynomial.X (0 : Fin 1) - MvPolynomial.C mid :
              MvPolynomial (Fin 1) ℝ) ^ 4).totalDegree
          ≤ 4 * (MvPolynomial.X (0 : Fin 1) - MvPolynomial.C mid).totalDegree :=
            MvPolynomial.totalDegree_pow _ 4
      _ ≤ 4 * 1 := Nat.mul_le_mul_left 4 hsub
  have heq := hex4 (fun x ↦ MvPolynomial.eval x p) ⟨p, hp_deg, rfl⟩ Ω le_rfl
  have heval : (simpsonQuadratureRule1D Ω).eval (fun x ↦ MvPolynomial.eval x p) Ω =
      (2 / 3 : ℝ) * h ^ 5 := by
    rw [simpsonQuadratureRule1D_eval]
    have hfst : (Ω 0).fst - mid = -h := by dsimp [mid, h]; ring
    have hsnd : (Ω 0).snd - mid = h := by dsimp [mid, h]; ring
    have hlen : (Ω 0).length = 2 * h := by
      change (Ω 0).snd - (Ω 0).fst = 2 * (((Ω 0).snd - (Ω 0).fst) / 2)
      ring
    simp only [p, map_pow, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, hfst, hsnd, hlen]
    ring
  have hint : ∫ x in NonemptyInterval.boxSet Ω, MvPolynomial.eval x p = (2 / 5 : ℝ) * h ^ 5 := by
    have hfp : (fun x : Fin 1 → ℝ ↦ MvPolynomial.eval x p) = fun x ↦ (x 0 - mid) ^ 4 :=
      funext fun x ↦ by simp [p]
    rw [hfp, setIntegral_fin_one_boxSet Ω (fun t ↦ (t - mid) ^ 4),
      intervalIntegral.integral_comp_sub_right (fun t : ℝ ↦ t ^ 4) mid]
    have hfst : (Ω 0).fst - mid = -h := by dsimp [mid, h]; ring
    have hsnd : (Ω 0).snd - mid = h := by dsimp [mid, h]; ring
    rw [hfst, hsnd, integral_pow]
    ring
  rw [heval, hint] at heq
  have hh5 : 0 < h ^ 5 := pow_pos hh 5
  linarith

private lemma hiddenLength_pos_and_hasPosDims_one_hidden
    (L₀ L₁ : NeuralNetwork.AffineLayer 1 1) :
    let Φ : NeuralNetwork.ANN :=
      ⟨1, 1, NeuralNetwork.ANNChain.cons L₀ (NeuralNetwork.ANNChain.single L₁)⟩
    0 < Φ.hiddenLength ∧ Φ.HasPosDims := by
  intro Φ
  have hhidden : 0 < Φ.hiddenLength := by
    simp [Φ, NeuralNetwork.ANN.hiddenLength_mk, NeuralNetwork.ANNChain.hiddenLength_cons,
      NeuralNetwork.ANNChain.length_single]
  have hpos : Φ.HasPosDims := by
    rw [NeuralNetwork.ANN.hasPosDims_iff]
    intro k hk
    have hlen : Φ.length = 2 := by
      simp [Φ, NeuralNetwork.ANN.length_mk, NeuralNetwork.ANNChain.length_cons,
        NeuralNetwork.ANNChain.length_single]
    rw [hlen] at hk
    match k with
    | 0 => simp [Φ]
    | 1 => simp [Φ]
    | 2 => simp [Φ]
    | _ + 3 => omega
  exact ⟨hhidden, hpos⟩

private lemma activationPattern_unitBox_one_hidden (L₁ : NeuralNetwork.AffineLayer 1 1) :
    let L₀ : NeuralNetwork.AffineLayer 1 1 := ⟨1, fun _ ↦ 2⟩
    let Φ : NeuralNetwork.ANN :=
      ⟨1, 1, NeuralNetwork.ANNChain.cons L₀ (NeuralNetwork.ANNChain.single L₁)⟩
    let K : Fin 1 → NonemptyInterval ℝ := fun _ ↦ ⟨(-1, 1), by norm_num⟩
    Φ.activationPattern '' NonemptyInterval.boxVertices K =
      {(fun _ _ ↦ 1 : NeuralNetwork.ANN.ActivationPattern Φ)} := by
  intro L₀ Φ K
  refine (image_activationPattern_boxVertices_eq_singleton_iff Φ K _).mpr fun b ↦ ?_
  funext ℓ j
  have hℓ : ℓ.val = 0 := by have := ℓ.isLt; simp [Φ] at this; omega
  have hℓ' : ℓ = ⟨0, by simp [Φ]⟩ := Fin.ext hℓ
  subst hℓ'
  have hmem : (-1 : ℝ) ≤ NonemptyInterval.boxVertex K b 0 :=
    (NonemptyInterval.boxVertex_mem_boxSet K b 0).1
  rw [NeuralNetwork.ANN.activationPattern_apply, NeuralNetwork.ANN.hiddenActivation_def]
  have hpos_act : 0 < Φ.chain.hiddenActivation NeuralNetwork.relu 1
      (NonemptyInterval.boxVertex K b) j := by
    have hj0 : j.val = 0 := by have := j.isLt; simp [Φ] at this; omega
    have hj' : j = ⟨0, by simp [Φ]⟩ := Fin.ext hj0
    subst hj'
    change 0 < NeuralNetwork.relu (L₀.eval (NonemptyInterval.boxVertex K b) 0)
    have h0 : L₀.eval (NonemptyInterval.boxVertex K b) 0 =
        NonemptyInterval.boxVertex K b 0 + 2 := by
      simp [L₀, NeuralNetwork.AffineLayer.eval_apply, Matrix.one_mulVec]
    rw [h0, NeuralNetwork.relu_eq_self_of_nonneg (by linarith)]
    linarith
  exact NeuralNetwork.ANN.reluSign_eq_one_iff.mpr hpos_act

/-- Counterexample to Remark `rem:ExactIntegration` (`main.tex:1220–1222`) and `main.tex:1158`
when `p̃ = 1` is odd and `Φ` changes sign on `K = [-1, 1]`: `Φ` is a 1-hidden-layer ReLU network
with positive layer dimensions (`0 < Φ.hiddenLength` and `Φ.HasPosDims`) lying on a single
activation piece on `K`, Simpson's quadrature rule is positive-weight, constant-exact, and has
degree of exactness `3 > p̃`, yet `I.eval (|Φ| ^ 1) K = 2 / 3 ≠ 1 = ∫_K |Φ| ^ 1`. -/
theorem exactIntegration_abs_pow_odd_signChange_counterexample :
    ∃ (Φ : NeuralNetwork.ANN) (K : Fin Φ.inDim → NonemptyInterval ℝ)
      (I : QuadratureRule Φ.inDim K) (a : NeuralNetwork.ANN.ActivationPattern Φ)
      (i : Fin Φ.outDim) (m : ℕ),
      0 < Φ.hiddenLength ∧
      Φ.HasPosDims ∧
      1 < m ∧
      Φ.activationPattern '' NonemptyInterval.boxVertices K = {a} ∧
      I.IsPositiveWeightExactConst ∧
      I.HasDegreeOfExactness m ∧
      I.eval (fun u ↦ |Φ.realize NeuralNetwork.relu u i| ^ 1) K ≠
        ∫ u in NonemptyInterval.boxSet K, |Φ.realize NeuralNetwork.relu u i| ^ 1 := by
  let L₀ : NeuralNetwork.AffineLayer 1 1 := ⟨1, fun _ ↦ 2⟩
  let L₁ : NeuralNetwork.AffineLayer 1 1 := ⟨1, fun _ ↦ -2⟩
  let Φ : NeuralNetwork.ANN :=
    ⟨1, 1, NeuralNetwork.ANNChain.cons L₀ (NeuralNetwork.ANNChain.single L₁)⟩
  let K : Fin 1 → NonemptyInterval ℝ := fun _ ↦ ⟨(-1, 1), by norm_num⟩
  let I : QuadratureRule 1 K := simpsonQuadratureRule1D K
  let a : NeuralNetwork.ANN.ActivationPattern Φ := fun _ _ ↦ 1
  obtain ⟨hhidden, hposDims⟩ := hiddenLength_pos_and_hasPosDims_one_hidden L₀ L₁
  have ha : Φ.activationPattern '' NonemptyInterval.boxVertices K = {a} :=
    activationPattern_unitBox_one_hidden L₁
  have hreal : ∀ u : Fin 1 → ℝ, -2 ≤ u 0 → Φ.realize NeuralNetwork.relu u 0 = u 0 := by
    intro u hu
    have h0 : L₀.eval u 0 = u 0 + 2 := by
      simp [L₀, NeuralNetwork.AffineLayer.eval_apply, Matrix.one_mulVec]
    rw [NeuralNetwork.ANN.realize_mk, NeuralNetwork.ANNChain.realize_cons,
      NeuralNetwork.ANNChain.realize_single, NeuralNetwork.AffineLayer.eval_apply]
    simp only [L₁, Matrix.one_mulVec, NeuralNetwork.multidimAct_apply]
    rw [h0, NeuralNetwork.relu_eq_self_of_nonneg (by linarith)]
    ring
  obtain ⟨hpos, hdeg3⟩ := simpsonQuadratureRule1D_hasDegreeOfExactness_three
    (show (K 0).fst < (K 0).snd by change (-1 : ℝ) < 1; norm_num)
  refine ⟨Φ, K, I, a, 0, 3, hhidden, hposDims, by omega, ha, hpos, hdeg3, ?_⟩
  · have heval : I.eval (fun u ↦ |Φ.realize NeuralNetwork.relu u 0| ^ 1) K = 2 / 3 := by
      rw [simpsonQuadratureRule1D_eval]
      have hlen : (K 0).length = 2 := by change (1 : ℝ) - (-1) = 2; norm_num
      have hfst : (K 0).fst = -1 := rfl
      have hsnd : (K 0).snd = 1 := rfl
      have hmid : ((K 0).fst + (K 0).snd) / 2 = 0 := by rw [hfst, hsnd]; norm_num
      rw [hlen, hfst, hsnd, hmid, pow_one, pow_one, pow_one,
        hreal _ (by norm_num), hreal _ (by norm_num), hreal _ (by norm_num)]
      norm_num
    have hint1 :
        ∫ u in NonemptyInterval.boxSet K, |Φ.realize NeuralNetwork.relu u 0| ^ 1 = 1 := by
      have hcongr : ∫ u in NonemptyInterval.boxSet K, |Φ.realize NeuralNetwork.relu u 0| ^ 1 =
          ∫ u in NonemptyInterval.boxSet K, |u 0| := by
        refine MeasureTheory.setIntegral_congr_fun (measurableSet_boxSet K) fun u hu ↦ ?_
        have hu0 : (-1 : ℝ) ≤ u 0 := (hu 0).1
        rw [pow_one, hreal u (by linarith)]
      exact hcongr.trans setIntegral_abs_unitIntervalBox1
    rw [heval, hint1]
    norm_num

/-! ### Higher-Order ReLU Networks (`rem:higher-orderReLU`, `main.tex:1223–1225`) -/

/-- Higher-order ReLU activation `reluPow k x = (NeuralNetwork.relu x) ^ k`
(`rem:higher-orderReLU`, `main.tex:1223–1225`). -/
noncomputable def reluPow (k : ℕ) (x : ℝ) : ℝ :=
  (NeuralNetwork.relu x) ^ k

theorem reluPow_def : reluPow = fun k x ↦ (NeuralNetwork.relu x) ^ k := by rfl

@[simp]
theorem reluPow_apply (k : ℕ) (x : ℝ) : reluPow k x = (NeuralNetwork.relu x) ^ k := by rfl

theorem reluPow_one (x : ℝ) : reluPow 1 x = NeuralNetwork.relu x := by
  rw [reluPow_apply, pow_one]

lemma reluPow_of_nonneg {k : ℕ} {x : ℝ} (hx : 0 ≤ x) : reluPow k x = x ^ k := by
  rw [reluPow_apply, NeuralNetwork.relu_eq_self_of_nonneg hx]

lemma reluPow_of_nonpos {k : ℕ} {x : ℝ} (hx : x ≤ 0) : reluPow k x = (0 : ℝ) ^ k := by
  rw [reluPow_apply, NeuralNetwork.relu_eq_zero_of_nonpos hx]

private lemma exists_mvPolynomial_chain_reluPow :
    ∀ {m n : ℕ} (c : NeuralNetwork.ANNChain m n) (k : ℕ) (S : Set (Fin m → ℝ)),
      (∀ ℓ : Fin c.hiddenLength, ∀ j : Fin (c.dimAt (ℓ.val + 1)),
        (∀ u ∈ S, 0 ≤ c.preActivation (reluPow k) (ℓ.val + 1) u j) ∨
        (∀ u ∈ S, c.preActivation (reluPow k) (ℓ.val + 1) u j ≤ 0)) →
      ∀ i : Fin n, ∃ p : MvPolynomial (Fin m) ℝ,
        p.totalDegree ≤ k ^ c.hiddenLength ∧
        ∀ u ∈ S, c.realize (reluPow k) u i = MvPolynomial.eval u p
  | _, _, .single L, k, _, _, i => by
    refine ⟨affineComponentPoly L.weight L.bias i, ?_, fun u _ ↦ ?_⟩
    · simp only [NeuralNetwork.ANNChain.hiddenLength_single, pow_zero]
      exact totalDegree_affineComponentPoly L.weight L.bias i
    · rw [NeuralNetwork.ANNChain.realize_single, NeuralNetwork.AffineLayer.eval_def,
        eval_affineComponentPoly]
  | m, _, .cons (k := d₁) head tail, k, S, hsign, i => by
    let g : (Fin m → ℝ) → (Fin d₁ → ℝ) :=
      fun u ↦ NeuralNetwork.multidimAct (reluPow k) (head.eval u)
    let S' : Set (Fin d₁ → ℝ) := g '' S
    have hsign' : ∀ ℓ' : Fin tail.hiddenLength, ∀ j : Fin (tail.dimAt (ℓ'.val + 1)),
        (∀ v ∈ S', 0 ≤ tail.preActivation (reluPow k) (ℓ'.val + 1) v j) ∨
        (∀ v ∈ S', tail.preActivation (reluPow k) (ℓ'.val + 1) v j ≤ 0) := by
      intro ℓ' j
      have hℓ'_lt : ℓ'.val + 1 < (NeuralNetwork.ANNChain.cons head tail).hiddenLength := by
        have hlt : ℓ'.val < tail.length - 1 := ℓ'.isLt
        rw [NeuralNetwork.ANNChain.hiddenLength_cons]
        omega
      let ℓ : Fin (NeuralNetwork.ANNChain.cons head tail).hiddenLength := ⟨ℓ'.val + 1, hℓ'_lt⟩
      rcases hsign ℓ j with hpos | hneg
      · left
        rintro _ ⟨u, hu, rfl⟩
        exact hpos u hu
      · right
        rintro _ ⟨u, hu, rfl⟩
        exact hneg u hu
    obtain ⟨q, hq_deg, hq_eq⟩ := exists_mvPolynomial_chain_reluPow tail k S' hsign' i
    have hcomp : ∀ r : Fin d₁, ∃ P : MvPolynomial (Fin m) ℝ,
        P.totalDegree ≤ k ∧ ∀ u ∈ S, g u r = MvPolynomial.eval u P := by
      intro r
      let ℓ₀ : Fin (NeuralNetwork.ANNChain.cons head tail).hiddenLength :=
        ⟨0, by simp [NeuralNetwork.ANNChain.hiddenLength_cons, tail.length_pos]⟩
      rcases hsign ℓ₀ r with hpos | hneg
      · refine ⟨(affineComponentPoly head.weight head.bias r) ^ k, ?_, fun u hu ↦ ?_⟩
        · calc ((affineComponentPoly head.weight head.bias r) ^ k).totalDegree
              ≤ k * (affineComponentPoly head.weight head.bias r).totalDegree :=
                MvPolynomial.totalDegree_pow _ k
            _ ≤ k * 1 :=
              Nat.mul_le_mul_left k (totalDegree_affineComponentPoly head.weight head.bias r)
            _ = k := mul_one k
        · change reluPow k (head.eval u r) = _
          have hpos' : 0 ≤ head.eval u r := hpos u hu
          rw [reluPow_of_nonneg hpos', NeuralNetwork.AffineLayer.eval_def,
            ← eval_affineComponentPoly head.weight head.bias r u, map_pow]
      · refine ⟨MvPolynomial.C ((0 : ℝ) ^ k), ?_, fun u hu ↦ ?_⟩
        · rw [MvPolynomial.totalDegree_C]
          exact Nat.zero_le k
        · change reluPow k (head.eval u r) = _
          have hneg' : head.eval u r ≤ 0 := hneg u hu
          rw [reluPow_of_nonpos hneg', MvPolynomial.eval_C]
    choose P hP_deg hP_eq using hcomp
    refine ⟨MvPolynomial.bind₁ P q, ?_, fun u hu ↦ ?_⟩
    · have hbind := MvPolynomial.totalDegree_bind₁_le hP_deg q
      have hlen :
          (NeuralNetwork.ANNChain.cons head tail).hiddenLength = tail.hiddenLength + 1 := by
        have h1 := tail.one_le_length
        rw [NeuralNetwork.ANNChain.hiddenLength_cons, NeuralNetwork.ANNChain.hiddenLength_def]
        omega
      rw [hlen, pow_succ]
      exact hbind.trans (Nat.mul_le_mul_right k hq_deg)
    · rw [NeuralNetwork.ANNChain.realize_cons]
      change tail.realize (reluPow k) (g u) i = MvPolynomial.eval u (MvPolynomial.bind₁ P q)
      rw [hq_eq (g u) ⟨u, hu, rfl⟩]
      change MvPolynomial.eval (g u) q = (MvPolynomial.aeval u) (MvPolynomial.bind₁ P q)
      rw [MvPolynomial.aeval_bind₁]
      refine congrArg (fun x ↦ MvPolynomial.eval x q) (funext fun r ↦ ?_)
      exact hP_eq r u hu

/-- Remark `rem:higher-orderReLU` (`main.tex:1223–1225`): if every hidden pre-activation neuron of
`Φ` has constant sign (`≥ 0` or `≤ 0`) on `S`, then each component `u ↦ Φ.realize (reluPow k) u i`
agrees on `S` with a polynomial of total degree `≤ k ^ Φ.hiddenLength`. -/
theorem exists_mvPolynomial_reluPow_of_constSign (Φ : NeuralNetwork.ANN) (k : ℕ)
    {S : Set (Fin Φ.inDim → ℝ)}
    (hsign : ∀ ℓ : Fin Φ.hiddenLength, ∀ j : Fin (Φ.dimAt (ℓ.val + 1)),
      (∀ u ∈ S, 0 ≤ Φ.preActivation (reluPow k) (ℓ.val + 1) u j) ∨
      (∀ u ∈ S, Φ.preActivation (reluPow k) (ℓ.val + 1) u j ≤ 0))
    (i : Fin Φ.outDim) :
    ∃ p : MvPolynomial (Fin Φ.inDim) ℝ,
      p.totalDegree ≤ k ^ Φ.hiddenLength ∧
      ∀ u ∈ S, Φ.realize (reluPow k) u i = MvPolynomial.eval u p :=
  exists_mvPolynomial_chain_reluPow Φ.chain k S hsign i

/-- Exact quadrature integration for `reluPow k` networks on a box `K ⊆ S` (`K ≤ Ω`) when all
hidden pre-activations have constant sign on `S` and `I` is exact for polynomials of total degree
`≤ m` with `k ^ Φ.hiddenLength ≤ m`. -/
theorem exact_quadrature_reluPow_on_boxSet (Φ : NeuralNetwork.ANN) (k : ℕ)
    {Ω : Fin Φ.inDim → NonemptyInterval ℝ} {I : QuadratureRule Φ.inDim Ω} {m : ℕ}
    (hm : k ^ Φ.hiddenLength ≤ m)
    (hI : I.IsExactFor {g | ∃ p : MvPolynomial (Fin Φ.inDim) ℝ, p.totalDegree ≤ m ∧
      g = fun u ↦ MvPolynomial.eval u p})
    {K : Fin Φ.inDim → NonemptyInterval ℝ} (hK : K ≤ Ω) {S : Set (Fin Φ.inDim → ℝ)}
    (hKS : NonemptyInterval.boxSet K ⊆ S)
    (hsign : ∀ ℓ : Fin Φ.hiddenLength, ∀ j : Fin (Φ.dimAt (ℓ.val + 1)),
      (∀ u ∈ S, 0 ≤ Φ.preActivation (reluPow k) (ℓ.val + 1) u j) ∨
      (∀ u ∈ S, Φ.preActivation (reluPow k) (ℓ.val + 1) u j ≤ 0))
    (i : Fin Φ.outDim) :
    I.eval (fun u ↦ Φ.realize (reluPow k) u i) K =
      ∫ u in NonemptyInterval.boxSet K, Φ.realize (reluPow k) u i := by
  obtain ⟨p, hp_deg, hp_eq⟩ := exists_mvPolynomial_reluPow_of_constSign Φ k hsign i
  exact QuadratureRule.eval_eq_setIntegral_of_eqOn_mvPolynomial hI hK (hp_deg.trans hm)
    fun u hu ↦ hp_eq u (hKS hu)

/-- Degree-of-exactness corollary of `exact_quadrature_reluPow_on_boxSet`. -/
theorem exact_quadrature_reluPow_on_boxSet_of_degree (Φ : NeuralNetwork.ANN) (k : ℕ)
    {Ω : Fin Φ.inDim → NonemptyInterval ℝ} {I : QuadratureRule Φ.inDim Ω} {m : ℕ}
    (hm : k ^ Φ.hiddenLength ≤ m) (hI : I.HasDegreeOfExactness m)
    {K : Fin Φ.inDim → NonemptyInterval ℝ} (hK : K ≤ Ω) {S : Set (Fin Φ.inDim → ℝ)}
    (hKS : NonemptyInterval.boxSet K ⊆ S)
    (hsign : ∀ ℓ : Fin Φ.hiddenLength, ∀ j : Fin (Φ.dimAt (ℓ.val + 1)),
      (∀ u ∈ S, 0 ≤ Φ.preActivation (reluPow k) (ℓ.val + 1) u j) ∨
      (∀ u ∈ S, Φ.preActivation (reluPow k) (ℓ.val + 1) u j ≤ 0))
    (i : Fin Φ.outDim) :
    I.eval (fun u ↦ Φ.realize (reluPow k) u i) K =
      ∫ u in NonemptyInterval.boxSet K, Φ.realize (reluPow k) u i :=
  exact_quadrature_reluPow_on_boxSet Φ k hm
    ((QuadratureRule.hasDegreeOfExactness_iff I m).mp hI).1 hK hKS hsign i

/-! ### Joint Non-Vacuity Witnesses -/

/-- Joint non-vacuity witness for `exact_quadrature_sum_abs_pow_relu_on_boxSet_of_vertices`:
exhibits a non-constant 1-hidden-layer ReLU network `u ↦ relu (u + 2)` with positive layer
dimensions on `K = [-1, 1] ⊆ Ω = [-2, 2]`, `p̃ = 1` (odd), Simpson's rule (`m = 3 ≥ p̃`), and a
single positive-sign activation piece on `K` where quadrature is exact. -/
theorem exact_quadrature_sum_abs_pow_relu_nonvacuous :
    ∃ (Φ : NeuralNetwork.ANN) (Ω K : Fin Φ.inDim → NonemptyInterval ℝ)
      (I : QuadratureRule Φ.inDim Ω) (a : NeuralNetwork.ANN.ActivationPattern Φ)
      (ptilde m : ℕ) (x₀ x₁ : Fin Φ.inDim → ℝ),
      0 < Φ.hiddenLength ∧
      Φ.HasPosDims ∧
      x₀ ∈ NonemptyInterval.boxSet K ∧
      x₁ ∈ NonemptyInterval.boxSet K ∧
      Φ.realize NeuralNetwork.relu x₀ ≠ Φ.realize NeuralNetwork.relu x₁ ∧
      K ≤ Ω ∧
      0 < boxVolume K ∧
      Odd ptilde ∧
      ptilde ≤ m ∧
      I.HasDegreeOfExactness m ∧
      Φ.activationPattern '' NonemptyInterval.boxVertices K = {a} ∧
      (Even ptilde ∨
        ∀ i : Fin Φ.outDim,
          (∀ u ∈ NonemptyInterval.boxVertices K, 0 ≤ Φ.realize NeuralNetwork.relu u i) ∨
          (∀ u ∈ NonemptyInterval.boxVertices K, Φ.realize NeuralNetwork.relu u i ≤ 0)) ∧
      I.eval (fun u ↦ ∑ i : Fin Φ.outDim, |Φ.realize NeuralNetwork.relu u i| ^ ptilde) K =
        ∫ u in NonemptyInterval.boxSet K,
          ∑ i : Fin Φ.outDim, |Φ.realize NeuralNetwork.relu u i| ^ ptilde ∧
      (∑ i : Fin Φ.outDim, I.eval (fun u ↦ |Φ.realize NeuralNetwork.relu u i| ^ ptilde) K) =
        ∑ i : Fin Φ.outDim,
          ∫ u in NonemptyInterval.boxSet K, |Φ.realize NeuralNetwork.relu u i| ^ ptilde := by
  let L₀ : NeuralNetwork.AffineLayer 1 1 := ⟨1, fun _ ↦ 2⟩
  let L₁ : NeuralNetwork.AffineLayer 1 1 := ⟨1, fun _ ↦ 0⟩
  let Φ : NeuralNetwork.ANN :=
    ⟨1, 1, NeuralNetwork.ANNChain.cons L₀ (NeuralNetwork.ANNChain.single L₁)⟩
  let Ω : Fin 1 → NonemptyInterval ℝ := fun _ ↦ ⟨(-2, 2), by norm_num⟩
  let K : Fin 1 → NonemptyInterval ℝ := fun _ ↦ ⟨(-1, 1), by norm_num⟩
  let I : QuadratureRule 1 Ω := simpsonQuadratureRule1D Ω
  let a : NeuralNetwork.ANN.ActivationPattern Φ := fun _ _ ↦ 1
  let x₀ : Fin 1 → ℝ := fun _ ↦ -1
  let x₁ : Fin 1 → ℝ := fun _ ↦ 1
  obtain ⟨hhidden, hposDims⟩ := hiddenLength_pos_and_hasPosDims_one_hidden L₀ L₁
  have ha : Φ.activationPattern '' NonemptyInterval.boxVertices K = {a} :=
    activationPattern_unitBox_one_hidden L₁
  have hreal : ∀ u : Fin 1 → ℝ, -2 ≤ u 0 → Φ.realize NeuralNetwork.relu u 0 = u 0 + 2 := by
    intro u hu
    have h0 : L₀.eval u 0 = u 0 + 2 := by
      simp [L₀, NeuralNetwork.AffineLayer.eval_apply, Matrix.one_mulVec]
    rw [NeuralNetwork.ANN.realize_mk, NeuralNetwork.ANNChain.realize_cons,
      NeuralNetwork.ANNChain.realize_single, NeuralNetwork.AffineLayer.eval_apply]
    simp only [L₁, Matrix.one_mulVec, NeuralNetwork.multidimAct_apply, add_zero]
    rw [h0, NeuralNetwork.relu_eq_self_of_nonneg (by linarith)]
  have hx₀ : x₀ ∈ NonemptyInterval.boxSet K := fun j ↦ by
    fin_cases j
    change (-1 : ℝ) ≤ -1 ∧ (-1 : ℝ) ≤ 1
    norm_num
  have hx₁ : x₁ ∈ NonemptyInterval.boxSet K := fun j ↦ by
    fin_cases j
    change (-1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1
    norm_num
  have hnc : Φ.realize NeuralNetwork.relu x₀ ≠ Φ.realize NeuralNetwork.relu x₁ := by
    intro h
    have h0 := congrFun h 0
    rw [hreal x₀ (by norm_num), hreal x₁ (by norm_num)] at h0
    norm_num [x₀, x₁] at h0
  have hK : K ≤ Ω := fun j ↦ by
    fin_cases j
    exact ⟨by norm_num, by norm_num⟩
  have hvol : 0 < boxVolume K := by
    change 0 < ∏ j : Fin 1, (K j).length
    simp [K, NonemptyInterval.length]
  have hodd : Odd (1 : ℕ) := by decide
  have hpt : (1 : ℕ) ≤ 3 := by omega
  obtain ⟨_, hdeg3⟩ := simpsonQuadratureRule1D_hasDegreeOfExactness_three
    (show (Ω 0).fst < (Ω 0).snd by change (-2 : ℝ) < 2; norm_num)
  have hI : I.IsExactFor {g | ∃ p : MvPolynomial (Fin Φ.inDim) ℝ, p.totalDegree ≤ 3 ∧
      g = fun u ↦ MvPolynomial.eval u p} :=
    ((QuadratureRule.hasDegreeOfExactness_iff I 3).mp hdeg3).1
  have hsign :
      Even 1 ∨
        ∀ i : Fin Φ.outDim,
          (∀ u ∈ NonemptyInterval.boxVertices K, 0 ≤ Φ.realize NeuralNetwork.relu u i) ∨
          (∀ u ∈ NonemptyInterval.boxVertices K, Φ.realize NeuralNetwork.relu u i ≤ 0) := by
    refine Or.inr fun i ↦ Or.inl fun u hu ↦ ?_
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    have hu0 : (-1 : ℝ) ≤ u 0 := (NonemptyInterval.boxVertices_subset_boxSet K hu 0).1
    rw [hreal u (by linarith)]
    linarith
  have hex_sum := exact_quadrature_sum_abs_pow_relu_on_boxSet_of_vertices Φ hpt hI hK ha hsign
  have hex_comp :
      (∑ i : Fin Φ.outDim, I.eval (fun u ↦ |Φ.realize NeuralNetwork.relu u i| ^ 1) K) =
        ∑ i : Fin Φ.outDim,
          ∫ u in NonemptyInterval.boxSet K, |Φ.realize NeuralNetwork.relu u i| ^ 1 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact exact_quadrature_abs_pow_relu_on_boxSet_of_vertices Φ hpt hI hK ha i
      (hsign.imp id fun h ↦ h i)
  exact ⟨Φ, Ω, K, I, a, 1, 3, x₀, x₁, hhidden, hposDims, hx₀, hx₁, hnc, hK, hvol, hodd, hpt,
    hdeg3, ha, hsign, hex_sum, hex_comp⟩

/-- Joint non-vacuity witness for `exact_quadrature_reluPow_on_boxSet_of_degree`: exhibits the
non-constant 1-hidden-layer higher-order ReLU network `u ↦ reluPow 2 (u + 2)` (`k = 2 ≥ 2`) with
positive layer dimensions on `K = [-1, 1] ⊆ Ω = [-2, 2]`, `S = boxSet K`, Simpson's rule
(`m = 3 ≥ 2 ^ 1`), and nonnegative hidden pre-activation on `S` where quadrature is exact. -/
theorem exact_quadrature_reluPow_nonvacuous :
    ∃ (Φ : NeuralNetwork.ANN) (k : ℕ) (S : Set (Fin Φ.inDim → ℝ))
      (Ω K : Fin Φ.inDim → NonemptyInterval ℝ) (I : QuadratureRule Φ.inDim Ω)
      (m : ℕ) (i : Fin Φ.outDim) (x₀ x₁ : Fin Φ.inDim → ℝ),
      2 ≤ k ∧
      0 < Φ.hiddenLength ∧
      Φ.HasPosDims ∧
      x₀ ∈ NonemptyInterval.boxSet K ∧
      x₁ ∈ NonemptyInterval.boxSet K ∧
      Φ.realize (reluPow k) x₀ ≠ Φ.realize (reluPow k) x₁ ∧
      K ≤ Ω ∧
      0 < boxVolume K ∧
      NonemptyInterval.boxSet K ⊆ S ∧
      k ^ Φ.hiddenLength ≤ m ∧
      I.HasDegreeOfExactness m ∧
      (∀ ℓ : Fin Φ.hiddenLength, ∀ j : Fin (Φ.dimAt (ℓ.val + 1)),
        (∀ u ∈ S, 0 ≤ Φ.preActivation (reluPow k) (ℓ.val + 1) u j) ∨
        (∀ u ∈ S, Φ.preActivation (reluPow k) (ℓ.val + 1) u j ≤ 0)) ∧
      I.eval (fun u ↦ Φ.realize (reluPow k) u i) K =
        ∫ u in NonemptyInterval.boxSet K, Φ.realize (reluPow k) u i := by
  let L₀ : NeuralNetwork.AffineLayer 1 1 := ⟨1, fun _ ↦ 2⟩
  let L₁ : NeuralNetwork.AffineLayer 1 1 := ⟨1, fun _ ↦ 0⟩
  let Φ : NeuralNetwork.ANN :=
    ⟨1, 1, NeuralNetwork.ANNChain.cons L₀ (NeuralNetwork.ANNChain.single L₁)⟩
  let Ω : Fin 1 → NonemptyInterval ℝ := fun _ ↦ ⟨(-2, 2), by norm_num⟩
  let K : Fin 1 → NonemptyInterval ℝ := fun _ ↦ ⟨(-1, 1), by norm_num⟩
  let S : Set (Fin 1 → ℝ) := NonemptyInterval.boxSet K
  let I : QuadratureRule 1 Ω := simpsonQuadratureRule1D Ω
  let x₀ : Fin 1 → ℝ := fun _ ↦ -1
  let x₁ : Fin 1 → ℝ := fun _ ↦ 1
  obtain ⟨hhidden, hposDims⟩ := hiddenLength_pos_and_hasPosDims_one_hidden L₀ L₁
  have hreal : ∀ u : Fin 1 → ℝ, -2 ≤ u 0 → Φ.realize (reluPow 2) u 0 = (u 0 + 2) ^ 2 := by
    intro u hu
    have h0 : L₀.eval u 0 = u 0 + 2 := by
      simp [L₀, NeuralNetwork.AffineLayer.eval_apply, Matrix.one_mulVec]
    rw [NeuralNetwork.ANN.realize_mk, NeuralNetwork.ANNChain.realize_cons,
      NeuralNetwork.ANNChain.realize_single, NeuralNetwork.AffineLayer.eval_apply]
    simp only [L₁, Matrix.one_mulVec, NeuralNetwork.multidimAct_apply, add_zero]
    rw [h0, reluPow_of_nonneg (by linarith)]
  have hx₀ : x₀ ∈ NonemptyInterval.boxSet K := fun j ↦ by
    fin_cases j
    change (-1 : ℝ) ≤ -1 ∧ (-1 : ℝ) ≤ 1
    norm_num
  have hx₁ : x₁ ∈ NonemptyInterval.boxSet K := fun j ↦ by
    fin_cases j
    change (-1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1
    norm_num
  have hnc : Φ.realize (reluPow 2) x₀ ≠ Φ.realize (reluPow 2) x₁ := by
    intro h
    have h0 := congrFun h 0
    rw [hreal x₀ (by norm_num), hreal x₁ (by norm_num)] at h0
    norm_num [x₀, x₁] at h0
  have hK : K ≤ Ω := fun j ↦ by
    fin_cases j
    exact ⟨by norm_num, by norm_num⟩
  have hvol : 0 < boxVolume K := by
    change 0 < ∏ j : Fin 1, (K j).length
    simp [K, NonemptyInterval.length]
  have hm : (2 : ℕ) ^ Φ.hiddenLength ≤ 3 := by
    simp [Φ, NeuralNetwork.ANN.hiddenLength_mk, NeuralNetwork.ANNChain.hiddenLength_cons,
      NeuralNetwork.ANNChain.length_single]
  obtain ⟨_, hdeg3⟩ := simpsonQuadratureRule1D_hasDegreeOfExactness_three
    (show (Ω 0).fst < (Ω 0).snd by change (-2 : ℝ) < 2; norm_num)
  have hsign :
      ∀ ℓ : Fin Φ.hiddenLength, ∀ j : Fin (Φ.dimAt (ℓ.val + 1)),
        (∀ u ∈ S, 0 ≤ Φ.preActivation (reluPow 2) (ℓ.val + 1) u j) ∨
        (∀ u ∈ S, Φ.preActivation (reluPow 2) (ℓ.val + 1) u j ≤ 0) := by
    intro ℓ j
    have hℓ : ℓ.val = 0 := by have := ℓ.isLt; simp [Φ] at this; omega
    have hℓ' : ℓ = ⟨0, by simp [Φ]⟩ := Fin.ext hℓ
    subst hℓ'
    have hj : j.val = 0 := by have := j.isLt; simp [Φ] at this; omega
    have hj' : j = ⟨0, by simp [Φ]⟩ := Fin.ext hj
    subst hj'
    refine Or.inl fun u hu ↦ ?_
    have hu0 : (-1 : ℝ) ≤ u 0 := (hu 0).1
    rw [NeuralNetwork.ANN.preActivation_def]
    change 0 ≤ (NeuralNetwork.ANNChain.cons L₀ (NeuralNetwork.ANNChain.single L₁)).preActivation
      (reluPow 2) 1 u ⟨0, by simp⟩
    rw [NeuralNetwork.ANNChain.preActivation_cons_one]
    have h0 : L₀.eval u 0 = u 0 + 2 := by
      simp [L₀, NeuralNetwork.AffineLayer.eval_apply, Matrix.one_mulVec]
    change 0 ≤ L₀.eval u 0
    rw [h0]
    linarith
  have hex := exact_quadrature_reluPow_on_boxSet_of_degree Φ 2 hm hdeg3 hK Set.Subset.rfl hsign 0
  exact ⟨Φ, 2, S, Ω, K, I, 3, 0, x₀, x₁, by omega, hhidden, hposDims, hx₀, hx₁, hnc, hK, hvol,
    Set.Subset.rfl, hm, hdeg3, hsign, hex⟩

end Papers.arxiv_2603_06431

end
