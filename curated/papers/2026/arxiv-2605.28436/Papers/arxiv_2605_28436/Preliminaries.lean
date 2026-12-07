module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mireille Boutin, Gregor Kemper,
   "Localization from Pseudoranges: Quadrics and Duality", arXiv:2605.28436,
   https://arxiv.org/abs/2605.28436. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Preliminaries: Global Positioning, Sphere Intersection, and Solution Quadric

This module formalizes Sections 1 and 2a of Mireille Boutin and Gregor Kemper,
"Localization from Pseudoranges: Quadrics and Duality" (`arXiv:2605.28436`), under standard Lean
axioms.

## Main declarations

* `Eucl`: `n`-dimensional real Euclidean space `EuclideanSpace ℝ (Fin n)`.
* `gpsSolSet`, `gpsSqSolSet`, `gpsIneqSet`: solution sets of the global positioning equations,
  their squared form, and the pseudorange inequality condition.
* `quadBilin`, `sphereInterSet`, `sphereMatrix`, `sphereRhs`, `sphereLinearSet`,
  `sphereLinearAffineSubspace`: the general sphere intersection problem and its linearization.
* `gpsB`, `gpsA`, `satDirSubspace`, `satAffSubspace`: satellite matrices and subspaces, with
  four-way rank equivalences for affinely independent satellites.
* `gpsV`, `gpsBeta`, `gpsU`, `gpsAlpha`: unique auxiliary parameters on the affine and linear
  satellite subspaces, together with kernel bases for `gpsB` and `gpsA`.
* `gpsG`, `gpsSqSolSet_eq_of_orthonormalBasis`, `gpsSqSolSet_eq_orth`, `gpsCanonicalOrthBasis`,
  `gpsSqSolSet_eq_canonical`, `solQuadric`: parametric characterization of the squared solution
  set and the quadric of solutions.

## Source correspondence

* `\label{sSpheres}`, `\label{eqX}`:
  `gpsSolSet`, `gpsSqSolSet`, `gpsIneqSet`, `mem_gpsSolSet_iff`.
* `\label{eqSpheres}`,
  `\label{eqQuadratic}`: `sphereInterSet`, `sphereMatrix`, `sphereLinearSet`,
  `mem_sphereInterSet_iff_mulVec`, `mem_sphereInterSet_iff_exists_linear_quadratic`.
* `\label{sQsol}`,
  `\label{eqUalpha}`: `gpsB`, `gpsA`, `existsUnique_gpsVBeta`, `existsUnique_gpsUAlpha`.
* `\label{tSol}`, `\label{eqQsol}`: `gpsSqSolSet_eq_of_orthonormalBasis`, `solQuadric`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_28436

noncomputable section

open Matrix Submodule

/-- `n`-dimensional real Euclidean space. -/
abbrev Eucl (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-! ## Section 1: Global positioning and sphere intersection -/

section GlobalPositioningSets
variable {n m : ℕ}

/-- The solution set of the global positioning equations `‖s i - x‖ = t i - b`. -/
def gpsSolSet (s : Fin m → Eucl n) (t : Fin m → ℝ) : Set (ℝ × Eucl n) :=
  {p | ∀ i : Fin m, ‖s i - p.2‖ = t i - p.1}

/-- The solution set of the squared global positioning equations
`‖s i - x‖ ^ 2 = (t i - b) ^ 2`. -/
def gpsSqSolSet (s : Fin m → Eucl n) (t : Fin m → ℝ) : Set (ℝ × Eucl n) :=
  {p | ∀ i : Fin m, ‖s i - p.2‖ ^ 2 = (t i - p.1) ^ 2}

/-- The pseudorange inequality region `b ≤ t i` for all satellites `i`. -/
def gpsIneqSet (t : Fin m → ℝ) : Set ℝ := {b | ∀ i : Fin m, b ≤ t i}

theorem gpsSolSet_def (s : Fin m → Eucl n) (t : Fin m → ℝ) :
    gpsSolSet s t = {p | ∀ i : Fin m, ‖s i - p.2‖ = t i - p.1} := rfl
theorem gpsSqSolSet_def (s : Fin m → Eucl n) (t : Fin m → ℝ) :
    gpsSqSolSet s t = {p | ∀ i : Fin m, ‖s i - p.2‖ ^ 2 = (t i - p.1) ^ 2} := rfl
theorem gpsIneqSet_def (t : Fin m → ℝ) : gpsIneqSet t = {b | ∀ i : Fin m, b ≤ t i} := rfl

@[simp, grind =] theorem mem_gpsSolSet_iff_forall {s : Fin m → Eucl n} {t : Fin m → ℝ}
    {p : ℝ × Eucl n} : p ∈ gpsSolSet s t ↔ ∀ i : Fin m, ‖s i - p.2‖ = t i - p.1 := Iff.rfl
@[simp, grind =] theorem mem_gpsSqSolSet_iff {s : Fin m → Eucl n} {t : Fin m → ℝ}
    {p : ℝ × Eucl n} : p ∈ gpsSqSolSet s t ↔ ∀ i : Fin m, ‖s i - p.2‖ ^ 2 = (t i - p.1) ^ 2 :=
  Iff.rfl
@[simp, grind =] theorem mem_gpsIneqSet_iff {t : Fin m → ℝ} {b : ℝ} :
    b ∈ gpsIneqSet t ↔ ∀ i : Fin m, b ≤ t i := Iff.rfl

/-- The unsquared global positioning equations are equivalent to the squared equations together
with the inequality `b ≤ t i` for every satellite `i`. -/
theorem mem_gpsSolSet_iff {s : Fin m → Eucl n} {t : Fin m → ℝ} {p : ℝ × Eucl n} :
    p ∈ gpsSolSet s t ↔ p ∈ gpsSqSolSet s t ∧ p.1 ∈ gpsIneqSet t := by
  simp only [mem_gpsSolSet_iff_forall, mem_gpsSqSolSet_iff, mem_gpsIneqSet_iff, ← forall_and]
  refine forall_congr' fun i ↦ ⟨fun h ↦ ⟨congrArg (· ^ 2) h, sub_nonneg.mp (h ▸ norm_nonneg _)⟩,
    fun ⟨hsq, hle⟩ ↦ by
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (sub_nonneg.mpr hle)]⟩

theorem gpsSolSet_eq_gpsSqSolSet_inter (s : Fin m → Eucl n) (t : Fin m → ℝ) :
    gpsSolSet s t = gpsSqSolSet s t ∩ Prod.fst ⁻¹' gpsIneqSet t := by
  ext p; exact mem_gpsSolSet_iff

end GlobalPositioningSets

section SphereIntersection
variable {r m : ℕ}

/-- The bilinear form `x ⬝ᵥ (Q *ᵥ y)` associated with a matrix `Q : Matrix (Fin r) (Fin r) ℝ`. -/
def quadBilin (Q : Matrix (Fin r) (Fin r) ℝ) (x y : Fin r → ℝ) : ℝ :=
  dotProduct x (Q.mulVec y)

theorem quadBilin_def (Q : Matrix (Fin r) (Fin r) ℝ) (x y : Fin r → ℝ) :
    quadBilin Q x y = dotProduct x (Q.mulVec y) := rfl
@[simp] theorem quadBilin_add_left (Q : Matrix (Fin r) (Fin r) ℝ) (x₁ x₂ y : Fin r → ℝ) :
    quadBilin Q (x₁ + x₂) y = quadBilin Q x₁ y + quadBilin Q x₂ y := by
  simp [quadBilin, add_dotProduct]
@[simp] theorem quadBilin_add_right (Q : Matrix (Fin r) (Fin r) ℝ) (x y₁ y₂ : Fin r → ℝ) :
    quadBilin Q x (y₁ + y₂) = quadBilin Q x y₁ + quadBilin Q x y₂ := by
  simp [quadBilin, mulVec_add, dotProduct_add]
@[simp] theorem quadBilin_sub_left (Q : Matrix (Fin r) (Fin r) ℝ) (x₁ x₂ y : Fin r → ℝ) :
    quadBilin Q (x₁ - x₂) y = quadBilin Q x₁ y - quadBilin Q x₂ y := by
  simp [quadBilin, sub_dotProduct]
@[simp] theorem quadBilin_sub_right (Q : Matrix (Fin r) (Fin r) ℝ) (x y₁ y₂ : Fin r → ℝ) :
    quadBilin Q x (y₁ - y₂) = quadBilin Q x y₁ - quadBilin Q x y₂ := by
  simp [quadBilin, mulVec_sub, dotProduct_sub]
@[simp] theorem quadBilin_smul_left (Q : Matrix (Fin r) (Fin r) ℝ) (c : ℝ) (x y : Fin r → ℝ) :
    quadBilin Q (c • x) y = c * quadBilin Q x y := by simp [quadBilin, smul_dotProduct]
@[simp] theorem quadBilin_smul_right (Q : Matrix (Fin r) (Fin r) ℝ) (c : ℝ) (x y : Fin r → ℝ) :
    quadBilin Q x (c • y) = c * quadBilin Q x y := by simp [quadBilin, mulVec_smul, dotProduct_smul]

theorem quadBilin_symm {Q : Matrix (Fin r) (Fin r) ℝ} (hQ : Q.IsSymm) (x y : Fin r → ℝ) :
    quadBilin Q x y = quadBilin Q y x := by
  rw [quadBilin_def, quadBilin_def, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hQ.eq,
    dotProduct_comm]

/-- The solution set of the sphere intersection problem `⟨ŝ i - x, ŝ i - x⟩_Q = d i`. -/
def sphereInterSet (Q : Matrix (Fin r) (Fin r) ℝ) (shat : Fin m → (Fin r → ℝ))
    (d : Fin m → ℝ) : Set (Fin r → ℝ) :=
  {x | ∀ i : Fin m, quadBilin Q (shat i - x) (shat i - x) = d i}

theorem sphereInterSet_def (Q : Matrix (Fin r) (Fin r) ℝ) (shat : Fin m → (Fin r → ℝ))
    (d : Fin m → ℝ) :
    sphereInterSet Q shat d = {x | ∀ i : Fin m, quadBilin Q (shat i - x) (shat i - x) = d i} := rfl
@[simp, grind =] theorem mem_sphereInterSet_iff {Q : Matrix (Fin r) (Fin r) ℝ}
    {shat : Fin m → (Fin r → ℝ)} {d : Fin m → ℝ} {x : Fin r → ℝ} :
    x ∈ sphereInterSet Q shat d ↔ ∀ i : Fin m, quadBilin Q (shat i - x) (shat i - x) = d i :=
  Iff.rfl

/-- The matrix `A ∈ ℝ^{m × (r + 1)}` associated with the sphere intersection problem. -/
def sphereMatrix (Q : Matrix (Fin r) (Fin r) ℝ) (shat : Fin m → (Fin r → ℝ)) :
    Matrix (Fin m) (Fin r ⊕ Unit) ℝ :=
  Matrix.of fun i c ↦ match c with | Sum.inl j => 2 * (Q.mulVec (shat i)) j | Sum.inr () => -1

@[simp] theorem sphereMatrix_inl (Q : Matrix (Fin r) (Fin r) ℝ) (shat : Fin m → (Fin r → ℝ))
    (i : Fin m) (j : Fin r) : sphereMatrix Q shat i (Sum.inl j) = 2 * (Q.mulVec (shat i)) j := rfl
@[simp] theorem sphereMatrix_inr (Q : Matrix (Fin r) (Fin r) ℝ) (shat : Fin m → (Fin r → ℝ))
    (i : Fin m) (u : Unit) : sphereMatrix Q shat i (Sum.inr u) = -1 := rfl

/-- The right-hand side vector `⟨ŝ i, ŝ i⟩_Q - d i` of the linearized sphere system. -/
def sphereRhs (Q : Matrix (Fin r) (Fin r) ℝ) (shat : Fin m → (Fin r → ℝ))
    (d : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ quadBilin Q (shat i) (shat i) - d i

@[simp] theorem sphereRhs_apply (Q : Matrix (Fin r) (Fin r) ℝ) (shat : Fin m → (Fin r → ℝ))
    (d : Fin m → ℝ) (i : Fin m) :
    sphereRhs Q shat d i = quadBilin Q (shat i) (shat i) - d i := rfl

/-- The linear solution set `L ⊆ ℝ^r × ℝ` of the augmented sphere intersection equations. -/
def sphereLinearSet (Q : Matrix (Fin r) (Fin r) ℝ) (shat : Fin m → (Fin r → ℝ))
    (d : Fin m → ℝ) : Set ((Fin r → ℝ) × ℝ) :=
  {p | (sphereMatrix Q shat).mulVec (Sum.elim p.1 (fun _ ↦ p.2)) = sphereRhs Q shat d}

theorem sphereLinearSet_def (Q : Matrix (Fin r) (Fin r) ℝ) (shat : Fin m → (Fin r → ℝ))
    (d : Fin m → ℝ) :
    sphereLinearSet Q shat d =
      {p | (sphereMatrix Q shat).mulVec (Sum.elim p.1 (fun _ ↦ p.2)) = sphereRhs Q shat d} := rfl
@[simp, grind =] theorem mem_sphereLinearSet_iff {Q : Matrix (Fin r) (Fin r) ℝ}
    {shat : Fin m → (Fin r → ℝ)} {d : Fin m → ℝ} {p : (Fin r → ℝ) × ℝ} :
    p ∈ sphereLinearSet Q shat d ↔
      (sphereMatrix Q shat).mulVec (Sum.elim p.1 (fun _ ↦ p.2)) = sphereRhs Q shat d := Iff.rfl

/-- The affine subspace `L ⊆ ℝ^r × ℝ` of solutions to the linearized sphere system. -/
def sphereLinearAffineSubspace (Q : Matrix (Fin r) (Fin r) ℝ) (shat : Fin m → (Fin r → ℝ))
    (d : Fin m → ℝ) : AffineSubspace ℝ ((Fin r → ℝ) × ℝ) :=
  let L : ((Fin r → ℝ) × ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun p ↦ (sphereMatrix Q shat).mulVec (Sum.elim p.1 (fun _ : Unit ↦ p.2))
      map_add' := fun p q ↦ by
        have h : Sum.elim (p.1 + q.1) (fun _ : Unit ↦ p.2 + q.2) =
            Sum.elim p.1 (fun _ : Unit ↦ p.2) + Sum.elim q.1 (fun _ : Unit ↦ q.2) := by
          ext (_ | _) <;> rfl
        rw [Prod.fst_add, Prod.snd_add, h, mulVec_add]
      map_smul' := fun c p ↦ by
        have h : Sum.elim (c • p.1) (fun _ : Unit ↦ c * p.2) =
            c • Sum.elim p.1 (fun _ : Unit ↦ p.2) := by ext (_ | _) <;> rfl
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, h, mulVec_smul] }
  (AffineSubspace.mk' (sphereRhs Q shat d) ⊥).comap L.toAffineMap

@[simp] theorem coe_sphereLinearAffineSubspace (Q : Matrix (Fin r) (Fin r) ℝ)
    (shat : Fin m → (Fin r → ℝ)) (d : Fin m → ℝ) :
    (sphereLinearAffineSubspace Q shat d : Set ((Fin r → ℝ) × ℝ)) = sphereLinearSet Q shat d := by
  ext p; simp [sphereLinearAffineSubspace, AffineSubspace.mem_mk', sub_eq_zero]

@[simp] theorem sphereMatrix_mulVec_sumElim {Q : Matrix (Fin r) (Fin r) ℝ} (hQ : Q.IsSymm)
    (shat : Fin m → (Fin r → ℝ)) (x : Fin r → ℝ) (lam : ℝ) (i : Fin m) :
    (sphereMatrix Q shat).mulVec (Sum.elim x (fun _ ↦ lam)) i =
      2 * quadBilin Q (shat i) x - lam := by
  rw [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
  have hsum : ∑ j : Fin r, sphereMatrix Q shat i (Sum.inl j) *
      Sum.elim x (fun _ : Unit ↦ lam) (Sum.inl j) = 2 * quadBilin Q (shat i) x := by
    rw [quadBilin_symm hQ, quadBilin_def, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [sphereMatrix_inl, mul_assoc, mul_comm]
  rw [hsum]; simp; ring

/-- Rewriting the sphere intersection system as a matrix equation. -/
theorem mem_sphereInterSet_iff_mulVec {Q : Matrix (Fin r) (Fin r) ℝ} (hQ : Q.IsSymm)
    {shat : Fin m → (Fin r → ℝ)} {d : Fin m → ℝ} {x : Fin r → ℝ} :
    x ∈ sphereInterSet Q shat d ↔
      (sphereMatrix Q shat).mulVec (Sum.elim x (fun _ ↦ quadBilin Q x x)) =
        sphereRhs Q shat d := by
  rw [mem_sphereInterSet_iff, funext_iff]; refine forall_congr' fun i ↦ ?_
  rw [sphereMatrix_mulVec_sumElim hQ, sphereRhs_apply]
  have hexp : quadBilin Q (shat i - x) (shat i - x) =
      quadBilin Q (shat i) (shat i) - 2 * quadBilin Q (shat i) x + quadBilin Q x x := by
    simp only [quadBilin_sub_left, quadBilin_sub_right]; rw [quadBilin_symm hQ x (shat i)]; ring
  rw [hexp]; constructor <;> intro h <;> linarith

/-- Equivalence between the sphere intersection system and the linear system paired with
the quadratic constraint `⟨x, x⟩_Q - λ = 0`. -/
theorem mem_sphereInterSet_iff_exists_linear_quadratic {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q.IsSymm) {shat : Fin m → (Fin r → ℝ)} {d : Fin m → ℝ} {x : Fin r → ℝ} :
    x ∈ sphereInterSet Q shat d ↔
      ∃ lam : ℝ, (x, lam) ∈ sphereLinearSet Q shat d ∧ quadBilin Q x x - lam = 0 := by
  rw [mem_sphereInterSet_iff_mulVec hQ]
  refine ⟨fun h ↦ ⟨quadBilin Q x x, h, sub_self _⟩, fun ⟨lam, hlin, hquad⟩ ↦ ?_⟩
  simpa [(sub_eq_zero.mp hquad).symm] using hlin

end SphereIntersection

section GPSSphereSpecialization
variable {n m : ℕ}

/-- The Minkowski metric matrix `diag(-1, 1, ..., 1)` on `Fin (n + 1)`. -/
def minkowskiMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.diagonal (Fin.cases (-1) (fun _ ↦ 1))

theorem minkowskiMatrix_isSymm (n : ℕ) : (minkowskiMatrix n).IsSymm := Matrix.isSymm_diagonal _

/-- Embedding of `(b, x) ∈ ℝ × Eucl n` into `Fin (n + 1) → ℝ`. -/
def gpsLiftVec (b : ℝ) (x : Eucl n) : Fin (n + 1) → ℝ := Fin.cases b (fun j ↦ x j)

@[simp] theorem gpsLiftVec_zero (b : ℝ) (x : Eucl n) : gpsLiftVec b x 0 = b := rfl
@[simp] theorem gpsLiftVec_succ (b : ℝ) (x : Eucl n) (j : Fin n) :
    gpsLiftVec b x j.succ = x j := rfl
theorem gpsLiftVec_sub (b₁ b₂ : ℝ) (x₁ x₂ : Eucl n) :
    gpsLiftVec b₁ x₁ - gpsLiftVec b₂ x₂ = gpsLiftVec (b₁ - b₂) (x₁ - x₂) := by
  ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp

@[simp] theorem quadBilin_minkowskiMatrix (b₁ b₂ : ℝ) (x₁ x₂ : Eucl n) :
    quadBilin (minkowskiMatrix n) (gpsLiftVec b₁ x₁) (gpsLiftVec b₂ x₂) =
      inner ℝ x₁ x₂ - b₁ * b₂ := by
  simp only [quadBilin_def, minkowskiMatrix, dotProduct, mulVec_diagonal, Fin.sum_univ_succ,
    gpsLiftVec_zero, Fin.cases_zero, gpsLiftVec_succ, Fin.cases_succ, one_mul, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial]
  have hsum : ∑ i : Fin n, x₁ i * x₂ i = ∑ i : Fin n, x₂ i * x₁ i :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  linarith

theorem quadBilin_minkowskiMatrix_self (b : ℝ) (x : Eucl n) :
    quadBilin (minkowskiMatrix n) (gpsLiftVec b x) (gpsLiftVec b x) = ‖x‖ ^ 2 - b ^ 2 := by
  rw [quadBilin_minkowskiMatrix, real_inner_self_eq_norm_sq, sq, sq]

/-- The squared global positioning system is the specialization of `sphereInterSet` to the
Minkowski form `diag(-1, 1, ..., 1)` and right-hand side `0`. -/
theorem mem_gpsSqSolSet_iff_mem_sphereInterSet {s : Fin m → Eucl n} {t : Fin m → ℝ}
    {b : ℝ} {x : Eucl n} :
    (b, x) ∈ gpsSqSolSet s t ↔
      gpsLiftVec b x ∈ sphereInterSet (minkowskiMatrix n) (fun i ↦ gpsLiftVec (t i) (s i)) 0 := by
  simp only [mem_gpsSqSolSet_iff, mem_sphereInterSet_iff, Pi.zero_apply, gpsLiftVec_sub,
    quadBilin_minkowskiMatrix_self, sub_eq_zero]

end GPSSphereSpecialization

/-! ## Section 2a: Matrices `B` and `A`, rank equivalences, and Theorem 2.1 -/

section MatricesBA
variable {n m : ℕ}

/-- Packs `(v, β) ∈ Eucl n × ℝ` as a vector indexed by `Fin n ⊕ Unit`. -/
def vecPair (v : Eucl n) (β : ℝ) : Fin n ⊕ Unit → ℝ := Sum.elim (fun j ↦ v j) (fun _ ↦ β)

/-- Packs `(b, v, λ) ∈ ℝ × Eucl n × ℝ` as a vector indexed by `Unit ⊕ (Fin n ⊕ Unit)`. -/
def vecTriple (b : ℝ) (v : Eucl n) (lam : ℝ) : Unit ⊕ (Fin n ⊕ Unit) → ℝ :=
  Sum.elim (fun _ ↦ b) (vecPair v lam)

@[simp] theorem vecPair_inl (v : Eucl n) (β : ℝ) (j : Fin n) :
    vecPair v β (Sum.inl j) = v j := rfl
@[simp] theorem vecPair_inr (v : Eucl n) (β : ℝ) (u : Unit) :
    vecPair v β (Sum.inr u) = β := rfl
@[simp] theorem vecTriple_inl (b : ℝ) (v : Eucl n) (lam : ℝ) (u : Unit) :
    vecTriple b v lam (Sum.inl u) = b := rfl
@[simp] theorem vecTriple_inr (b : ℝ) (v : Eucl n) (lam : ℝ) (c : Fin n ⊕ Unit) :
    vecTriple b v lam (Sum.inr c) = vecPair v lam c := rfl
theorem vecPair_add (v₁ v₂ : Eucl n) (β₁ β₂ : ℝ) :
    vecPair (v₁ + v₂) (β₁ + β₂) = vecPair v₁ β₁ + vecPair v₂ β₂ := by ext (_ | _) <;> rfl
theorem vecPair_sub (v₁ v₂ : Eucl n) (β₁ β₂ : ℝ) :
    vecPair (v₁ - v₂) (β₁ - β₂) = vecPair v₁ β₁ - vecPair v₂ β₂ := by ext (_ | _) <;> rfl
theorem vecPair_smul (c : ℝ) (v : Eucl n) (β : ℝ) :
    vecPair (c • v) (c * β) = c • vecPair v β := by ext (_ | _) <;> rfl
@[simp] theorem vecPair_zero : vecPair (0 : Eucl n) 0 = 0 := by ext (_ | _) <;> rfl

theorem vecPair_injective : Function.Injective (fun p : Eucl n × ℝ ↦ vecPair p.1 p.2) := by
  rintro ⟨v₁, β₁⟩ ⟨v₂, β₂⟩ h; ext j
  · exact congr_fun h (Sum.inl j)
  · exact congr_fun h (Sum.inr ())

theorem vecPair_surjective (z : Fin n ⊕ Unit → ℝ) : ∃ (v : Eucl n) (β : ℝ), vecPair v β = z := by
  refine ⟨WithLp.toLp 2 (fun j ↦ z (Sum.inl j)), z (Sum.inr ()), ?_⟩; ext (_ | _) <;> rfl

theorem vecTriple_add (b₁ b₂ : ℝ) (v₁ v₂ : Eucl n) (lam₁ lam₂ : ℝ) :
    vecTriple (b₁ + b₂) (v₁ + v₂) (lam₁ + lam₂) =
      vecTriple b₁ v₁ lam₁ + vecTriple b₂ v₂ lam₂ := by ext (_ | _ | _) <;> rfl
theorem vecTriple_sub (b₁ b₂ : ℝ) (v₁ v₂ : Eucl n) (lam₁ lam₂ : ℝ) :
    vecTriple (b₁ - b₂) (v₁ - v₂) (lam₁ - lam₂) =
      vecTriple b₁ v₁ lam₁ - vecTriple b₂ v₂ lam₂ := by ext (_ | _ | _) <;> rfl
theorem vecTriple_smul (c b : ℝ) (v : Eucl n) (lam : ℝ) :
    vecTriple (c * b) (c • v) (c * lam) = c • vecTriple b v lam := by ext (_ | _ | _) <;> rfl
@[simp] theorem vecTriple_zero : vecTriple 0 (0 : Eucl n) 0 = 0 := by ext (_ | _ | _) <;> rfl

theorem vecTriple_surjective (z : Unit ⊕ (Fin n ⊕ Unit) → ℝ) :
    ∃ (b : ℝ) (v : Eucl n) (lam : ℝ), vecTriple b v lam = z := by
  refine ⟨z (Sum.inl ()), WithLp.toLp 2 (fun j ↦ z (Sum.inr (Sum.inl j))),
    z (Sum.inr (Sum.inr ())), ?_⟩; ext (_ | _ | _) <;> rfl

/-- The matrix `B ∈ ℝ^{m × (n + 1)}` with rows `(2 s i ^ T, -1)`. -/
def gpsB (s : Fin m → Eucl n) : Matrix (Fin m) (Fin n ⊕ Unit) ℝ :=
  Matrix.of fun i c ↦ match c with | Sum.inl j => 2 * s i j | Sum.inr () => -1

/-- The augmented matrix `A ∈ ℝ^{m × (n + 2)}` with rows `(-2 t i, 2 s i ^ T, -1)`. -/
def gpsA (s : Fin m → Eucl n) (t : Fin m → ℝ) : Matrix (Fin m) (Unit ⊕ (Fin n ⊕ Unit)) ℝ :=
  Matrix.of fun i c ↦ match c with | Sum.inl () => -2 * t i | Sum.inr c' => gpsB s i c'

@[simp] theorem gpsB_inl (s : Fin m → Eucl n) (i : Fin m) (j : Fin n) :
    gpsB s i (Sum.inl j) = 2 * s i j := rfl
@[simp] theorem gpsB_inr (s : Fin m → Eucl n) (i : Fin m) (u : Unit) :
    gpsB s i (Sum.inr u) = -1 := rfl
@[simp] theorem gpsA_inl (s : Fin m → Eucl n) (t : Fin m → ℝ) (i : Fin m) (u : Unit) :
    gpsA s t i (Sum.inl u) = -2 * t i := rfl
@[simp] theorem gpsA_inr (s : Fin m → Eucl n) (t : Fin m → ℝ) (i : Fin m) (c : Fin n ⊕ Unit) :
    gpsA s t i (Sum.inr c) = gpsB s i c := rfl
theorem gpsB_eq_submatrix_gpsA (s : Fin m → Eucl n) (t : Fin m → ℝ) :
    gpsB s = (gpsA s t).submatrix id Sum.inr := rfl

@[simp] theorem gpsB_mulVec_vecPair (s : Fin m → Eucl n) (v : Eucl n) (β : ℝ) (i : Fin m) :
    (gpsB s).mulVec (vecPair v β) i = 2 * inner ℝ (s i) v - β := by
  rw [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
  have hsum : ∑ j : Fin n, gpsB s i (Sum.inl j) * vecPair v β (Sum.inl j) =
      2 * inner ℝ (s i) v := by
    rw [PiLp.inner_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [gpsB_inl, vecPair_inl, RCLike.inner_apply, conj_trivial]; ring
  rw [hsum]; simp; ring

@[simp] theorem gpsA_mulVec_vecTriple (s : Fin m → Eucl n) (t : Fin m → ℝ) (b : ℝ) (v : Eucl n)
    (lam : ℝ) (i : Fin m) :
    (gpsA s t).mulVec (vecTriple b v lam) i = -2 * t i * b + 2 * inner ℝ (s i) v - lam := by
  rw [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
  have hB : ∑ c : Fin n ⊕ Unit, gpsA s t i (Sum.inr c) * vecTriple b v lam (Sum.inr c) =
      (gpsB s).mulVec (vecPair v lam) i := by simp [mulVec, dotProduct]
  rw [hB, gpsB_mulVec_vecPair]; simp only [gpsA_inl, vecTriple_inl]; ring

theorem gpsA_mulVec_vecTriple_zero (s : Fin m → Eucl n) (t : Fin m → ℝ) (v : Eucl n) (lam : ℝ) :
    (gpsA s t).mulVec (vecTriple 0 v lam) = (gpsB s).mulVec (vecPair v lam) := by ext i; simp

theorem mem_gpsSqSolSet_iff_gpsA_mulVec (s : Fin m → Eucl n) (t : Fin m → ℝ) (b : ℝ)
    (x : Eucl n) :
    (b, x) ∈ gpsSqSolSet s t ↔
      (gpsA s t).mulVec (vecTriple b x (‖x‖ ^ 2 - b ^ 2)) = (fun i ↦ ‖s i‖ ^ 2 - t i ^ 2) := by
  rw [mem_gpsSqSolSet_iff, funext_iff]; refine forall_congr' fun i ↦ ?_
  rw [gpsA_mulVec_vecTriple, norm_sub_sq_real]; constructor <;> intro h <;> linarith

theorem mem_gpsSqSolSet_iff_exists_gpsA_mulVec (s : Fin m → Eucl n) (t : Fin m → ℝ)
    (b : ℝ) (x : Eucl n) :
    (b, x) ∈ gpsSqSolSet s t ↔
      ∃ lam : ℝ, (gpsA s t).mulVec (vecTriple b x lam) = (fun i ↦ ‖s i‖ ^ 2 - t i ^ 2) ∧
        ‖x‖ ^ 2 - b ^ 2 - lam = 0 := by
  rw [mem_gpsSqSolSet_iff_gpsA_mulVec]
  refine ⟨fun h ↦ ⟨‖x‖ ^ 2 - b ^ 2, h, sub_self _⟩, fun ⟨lam, hlin, hquad⟩ ↦ ?_⟩
  simpa [(sub_eq_zero.mp hquad).symm] using hlin

end MatricesBA

section SubspacesAndRank
variable {n m : ℕ}

/-- The linear subspace `U = ⟨s i - s j⟩_lin ⊆ Eucl n` spanned by differences of satellite
positions. -/
def satDirSubspace (s : Fin m → Eucl n) : Submodule ℝ (Eucl n) := vectorSpan ℝ (Set.range s)

/-- The affine subspace `⟨s 0, ..., s (m - 1)⟩_aff ⊆ Eucl n` spanned by the satellite
positions. -/
def satAffSubspace (s : Fin m → Eucl n) : AffineSubspace ℝ (Eucl n) := affineSpan ℝ (Set.range s)

theorem satDirSubspace_def (s : Fin m → Eucl n) :
    satDirSubspace s = vectorSpan ℝ (Set.range s) := rfl
theorem satAffSubspace_def (s : Fin m → Eucl n) :
    satAffSubspace s = affineSpan ℝ (Set.range s) := rfl
@[simp] theorem satAffSubspace_direction (s : Fin m → Eucl n) :
    (satAffSubspace s).direction = satDirSubspace s := direction_affineSpan ℝ (Set.range s)
theorem sat_mem_satAffSubspace (s : Fin m → Eucl n) (i : Fin m) :
    s i ∈ satAffSubspace s := subset_affineSpan ℝ (Set.range s) ⟨i, rfl⟩
theorem sat_sub_mem_satDirSubspace (s : Fin m → Eucl n) (i j : Fin m) :
    s i - s j ∈ satDirSubspace s := vsub_mem_vectorSpan ℝ ⟨i, rfl⟩ ⟨j, rfl⟩

theorem satDirSubspace_eq_span_sub (s : Fin m → Eucl n) (hm : 0 < m) :
    satDirSubspace s = Submodule.span ℝ (Set.range fun i : Fin m ↦ s i - s ⟨0, hm⟩) := by
  rw [satDirSubspace_def, vectorSpan_range_eq_span_range_vsub_right ℝ s ⟨0, hm⟩]
  simp [vsub_eq_sub]

private theorem mem_orthogonal_span_range_iff {ι : Type*} (f : ι → Eucl n) (x : Eucl n) :
    x ∈ (Submodule.span ℝ (Set.range f))ᗮ ↔ ∀ i : ι, inner ℝ (f i) x = 0 := by
  refine ⟨fun hx i ↦ (Submodule.mem_orthogonal _ _).mp hx _ (Submodule.subset_span ⟨i, rfl⟩),
    fun hx ↦ ?_⟩
  rw [Submodule.mem_orthogonal]; intro y hy
  induction hy using Submodule.span_induction with
  | mem _ h => obtain ⟨i, rfl⟩ := h; exact hx i
  | zero => simp
  | add _ _ _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
  | smul _ _ _ hu => rw [inner_smul_left, hu, mul_zero]

theorem mem_satAffSubspace_iff_sub_mem {s : Fin m → Eucl n} (i : Fin m) {v : Eucl n} :
    v ∈ satAffSubspace s ↔ v - s i ∈ satDirSubspace s := by
  rw [satAffSubspace_def, ← satAffSubspace_direction, satAffSubspace_def]
  exact ⟨fun hv ↦ AffineSubspace.vsub_mem_direction hv (sat_mem_satAffSubspace s i),
    fun hv ↦ by simpa [sub_add_cancel] using
      AffineSubspace.vadd_mem_of_mem_direction hv (sat_mem_satAffSubspace s i)⟩

/-- Affinely independent points in `Eucl n` have cardinality at most `n + 1`. -/
theorem card_le_add_one_of_affineIndependent {s : Fin m → Eucl n}
    (hs : AffineIndependent ℝ s) : m ≤ n + 1 := by
  have h := hs.card_le_finrank_succ; rw [Fintype.card_fin] at h
  have hle : Module.finrank ℝ (vectorSpan ℝ (Set.range s)) ≤ Module.finrank ℝ (Eucl n) :=
    Submodule.finrank_le _
  rw [finrank_euclideanSpace_fin] at hle; omega

/-- `gpsB s` has full row rank `m` if and only if the satellite positions are affinely
independent. -/
theorem rank_gpsB_eq_iff_affineIndependent (s : Fin m → Eucl n) :
    (gpsB s).rank = m ↔ AffineIndependent ℝ s := by
  conv_lhs => rhs; rw [← Fintype.card_fin m]
  rw [Matrix.rank_eq_card_iff_vecMul_injective, vecMul_injective_iff, affineIndependent_iff]
  constructor
  · intro hli S w hwsum hwcomb i hi
    let w' : Fin m → ℝ := fun k ↦ if k ∈ S then w k else 0
    have hwsum' : ∑ k : Fin m, w' k = 0 := by
      simpa [w', Finset.sum_ite_mem, Finset.univ_inter] using hwsum
    have hwcomb' : ∑ k : Fin m, w' k • s k = 0 := by
      simpa [w', Finset.sum_ite_mem, Finset.univ_inter] using hwcomb
    have hzero : ∑ k : Fin m, w' k • (gpsB s).row k = 0 := by
      ext c; rcases c with j | u
      · simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, gpsB_inl, smul_eq_mul,
          Pi.zero_apply]
        have hcombj : ∑ k : Fin m, w' k * s k j = 0 := by
          simpa using congrArg (fun v : Eucl n ↦ v j) hwcomb'
        calc ∑ k : Fin m, w' k * (2 * s k j)
            = 2 * ∑ k : Fin m, w' k * s k j := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
          _ = 0 := by rw [hcombj, mul_zero]
      · simp [Finset.sum_apply, hwsum']
    simpa [w', hi] using linearIndependent_iff'.mp hli Finset.univ w' hzero i (Finset.mem_univ i)
  · intro haff; rw [linearIndependent_iff']; intro S c hc i hi
    have hwsum : S.sum c = 0 := by simpa [gpsB_inr] using congrFun hc (Sum.inr ())
    have hwcomb : ∑ k ∈ S, c k • s k = 0 := by
      ext j; have hinl := congrFun hc (Sum.inl j)
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, gpsB_inl, smul_eq_mul,
        Pi.zero_apply] at hinl
      have h2 : 2 * ∑ k ∈ S, c k * s k j = 0 := by
        rw [Finset.mul_sum]; convert hinl using 2 with k _; ring
      simpa [PiLp.smul_apply, smul_eq_mul] using (mul_eq_zero.mp h2).resolve_left two_ne_zero
    exact haff S c hwsum hwcomb i hi

/-- When `m > 0`, `finrank (satDirSubspace s) = m - 1` iff `AffineIndependent ℝ s`. -/
theorem finrank_satDirSubspace_eq_iff_affineIndependent (s : Fin m → Eucl n) (hm : 0 < m) :
    Module.finrank ℝ (satDirSubspace s) = m - 1 ↔ AffineIndependent ℝ s := by
  have hm' : Fintype.card (Fin m) = (m - 1) + 1 := by rw [Fintype.card_fin]; omega
  rw [satDirSubspace_def, affineIndependent_iff_finrank_vectorSpan_eq ℝ s hm']

theorem finrank_satAffSubspace_direction_eq_iff (s : Fin m → Eucl n) (hm : 0 < m) :
    Module.finrank ℝ (satAffSubspace s).direction = m - 1 ↔ AffineIndependent ℝ s := by
  rw [satAffSubspace_direction]; exact finrank_satDirSubspace_eq_iff_affineIndependent s hm

theorem rank_gpsB_eq_iff_finrank_satDirSubspace (s : Fin m → Eucl n) (hm : 0 < m) :
    (gpsB s).rank = m ↔ Module.finrank ℝ (satDirSubspace s) = m - 1 :=
  (rank_gpsB_eq_iff_affineIndependent s).trans
    (finrank_satDirSubspace_eq_iff_affineIndependent s hm).symm

theorem rank_gpsB_eq_iff_affineIndependent_and_le (s : Fin m → Eucl n) :
    (gpsB s).rank = m ↔ AffineIndependent ℝ s ∧ m ≤ n + 1 :=
  (rank_gpsB_eq_iff_affineIndependent s).trans
    ⟨fun hs ↦ ⟨hs, card_le_add_one_of_affineIndependent hs⟩, And.left⟩

theorem rank_gpsB_le_rank_gpsA (s : Fin m → Eucl n) (t : Fin m → ℝ) :
    (gpsB s).rank ≤ (gpsA s t).rank := by
  rw [gpsB_eq_submatrix_gpsA s t]; exact Matrix.rank_submatrix_le (gpsA s t) id Sum.inr

theorem rank_gpsA_eq_of_rank_gpsB_eq {s : Fin m → Eucl n} (t : Fin m → ℝ)
    (hB : (gpsB s).rank = m) : (gpsA s t).rank = m := by
  refine le_antisymm (by simpa using Matrix.rank_le_card_height (gpsA s t)) ?_
  calc m = (gpsB s).rank := hB.symm
    _ ≤ (gpsA s t).rank := rank_gpsB_le_rank_gpsA s t

theorem rank_gpsA_eq_of_affineIndependent {s : Fin m → Eucl n} (t : Fin m → ℝ)
    (hs : AffineIndependent ℝ s) : (gpsA s t).rank = m :=
  rank_gpsA_eq_of_rank_gpsB_eq t ((rank_gpsB_eq_iff_affineIndependent s).mpr hs)

theorem mulVec_gpsB_surjective {s : Fin m → Eucl n} (hs : AffineIndependent ℝ s) :
    Function.Surjective (gpsB s).mulVec := by
  have hrange : LinearMap.range (gpsB s).mulVecLin = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [← Matrix.rank, (rank_gpsB_eq_iff_affineIndependent s).mpr hs,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  intro y; simpa using (hrange ▸ Submodule.mem_top : y ∈ LinearMap.range (gpsB s).mulVecLin)

end SubspacesAndRank

section OrthonormalAndParameters
variable {n m k : ℕ}

/-- The constant inner product `γ j = ⟨s i, w j⟩` (independent of `i`) for a vector `w j ∈ Uᗮ`. -/
def gpsGamma (s : Fin m → Eucl n) (w : OrthonormalBasis (Fin k) ℝ ↥(satDirSubspace s)ᗮ)
    (hm : 0 < m) (j : Fin k) : ℝ := inner ℝ (s ⟨0, hm⟩) (w j : Eucl n)

theorem inner_sat_orth_eq_gpsGamma {s : Fin m → Eucl n}
    (w : OrthonormalBasis (Fin k) ℝ ↥(satDirSubspace s)ᗮ) (hm : 0 < m) (i : Fin m) (j : Fin k) :
    inner ℝ (s i) (w j : Eucl n) = gpsGamma s w hm j := by
  have horth := Submodule.inner_right_of_mem_orthogonal
    (sat_sub_mem_satDirSubspace s i ⟨0, hm⟩) (w j).2
  rwa [inner_sub_left, sub_eq_zero] at horth

/-- A vector `u ∈ Eucl n` lies in `satDirSubspace s` iff it is orthogonal to every `w j`. -/
theorem mem_satDirSubspace_iff_forall_inner_eq_zero {s : Fin m → Eucl n}
    (w : OrthonormalBasis (Fin k) ℝ ↥(satDirSubspace s)ᗮ) {u : Eucl n} :
    u ∈ satDirSubspace s ↔ ∀ j : Fin k, inner ℝ u (w j : Eucl n) = 0 := by
  refine ⟨fun hu j ↦ Submodule.inner_right_of_mem_orthogonal hu (w j).2, fun hu ↦ ?_⟩
  rw [← Submodule.orthogonal_orthogonal (satDirSubspace s)]; intro z hz
  have hzval : z = ∑ j : Fin k, inner ℝ (w j : Eucl n) z • (w j : Eucl n) := by
    simpa using congrArg Subtype.val (w.sum_repr' ⟨z, hz⟩).symm
  rw [hzval, sum_inner]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [inner_smul_left, real_inner_comm u _, hu j, mul_zero]

/-- A point `v ∈ Eucl n` lies in `satAffSubspace s` iff `⟨v, w j⟩ = γ j` for all `j`. -/
theorem mem_satAffSubspace_iff_forall_inner_eq_gpsGamma {s : Fin m → Eucl n}
    (w : OrthonormalBasis (Fin k) ℝ ↥(satDirSubspace s)ᗮ) (hm : 0 < m) {v : Eucl n} :
    v ∈ satAffSubspace s ↔ ∀ j : Fin k, inner ℝ v (w j : Eucl n) = gpsGamma s w hm j := by
  rw [mem_satAffSubspace_iff_sub_mem ⟨0, hm⟩, mem_satDirSubspace_iff_forall_inner_eq_zero w]
  exact forall_congr' fun j ↦ by rw [inner_sub_left, sub_eq_zero, gpsGamma]

private theorem mem_orthogonal_of_gpsB_mulVec_eq {s : Fin m → Eucl n} (hm : 0 < m)
    {x : Eucl n} {lam : ℝ}
    (hB : ∀ i : Fin m, (gpsB s).mulVec (vecPair x lam) i =
      (gpsB s).mulVec (vecPair x lam) ⟨0, hm⟩) :
    x ∈ (satDirSubspace s)ᗮ := by
  rw [satDirSubspace_eq_span_sub s hm, mem_orthogonal_span_range_iff]; intro i
  have hi := hB i; simp only [gpsB_mulVec_vecPair] at hi
  rw [inner_sub_left]; linarith

private theorem existsUnique_gpsB_mulVec_mem_satDirSubspace {s : Fin m → Eucl n} (hm : 0 < m)
    (hs : AffineIndependent ℝ s) (rhs : Fin m → ℝ) :
    ∃! p : Eucl n × ℝ, (gpsB s).mulVec (vecPair p.1 p.2) = rhs ∧ p.1 ∈ satDirSubspace s := by
  obtain ⟨z₀, hz₀⟩ := mulVec_gpsB_surjective hs rhs
  obtain ⟨v₀, β₀, rfl⟩ := vecPair_surjective z₀
  let v : Eucl n := (satDirSubspace s).starProjection v₀
  let β : ℝ := β₀ - 2 * inner ℝ (s ⟨0, hm⟩) (v₀ - v)
  have hv_mem : v ∈ satDirSubspace s := (satDirSubspace s).starProjection_apply_mem v₀
  have hv_orth : v₀ - v ∈ (satDirSubspace s)ᗮ := Submodule.sub_starProjection_mem_orthogonal v₀
  have hB : (gpsB s).mulVec (vecPair v β) = rhs := by
    ext i
    have hi := Submodule.inner_right_of_mem_orthogonal
      (sat_sub_mem_satDirSubspace s i ⟨0, hm⟩) hv_orth
    rw [inner_sub_left, sub_eq_zero] at hi
    have h0 := congrFun hz₀ i; simp only [gpsB_mulVec_vecPair] at h0 ⊢
    rw [show inner ℝ (s i) v = inner ℝ (s i) v₀ - inner ℝ (s i) (v₀ - v) by
      rw [inner_sub_right]; ring, hi]
    simp only [β]; linarith
  refine ⟨(v, β), ⟨hB, hv_mem⟩, ?_⟩
  rintro ⟨v', β'⟩ ⟨hB', hv'_mem⟩
  have hvorth : v' - v ∈ (satDirSubspace s)ᗮ := mem_orthogonal_of_gpsB_mulVec_eq hm (lam := β' - β)
    fun i ↦ by
      have h1 := congrFun hB' i; have h2 := congrFun hB i
      have h10 := congrFun hB' ⟨0, hm⟩; have h20 := congrFun hB ⟨0, hm⟩
      simp only [gpsB_mulVec_vecPair] at h1 h2 h10 h20 ⊢
      rw [inner_sub_right, inner_sub_right]; linarith
  have hveq : v' = v := sub_eq_zero.mp
    ((Submodule.disjoint_def.mp (satDirSubspace s).orthogonal_disjoint) _
      ((satDirSubspace s).sub_mem hv'_mem hv_mem) hvorth)
  have hβeq : β' = β := by
    have h1 := congrFun hB' ⟨0, hm⟩; have h2 := congrFun hB ⟨0, hm⟩
    simp only [gpsB_mulVec_vecPair, hveq] at h1 h2; linarith
  exact Prod.ext hveq hβeq

/-- Existence and uniqueness of `(v, β) ∈ satAffSubspace s × ℝ` solving
`B * (v, β) = (‖s i‖^2 - t i^2)_i`. -/
theorem existsUnique_gpsVBeta {s : Fin m → Eucl n} (t : Fin m → ℝ) (hm : 0 < m)
    (hs : AffineIndependent ℝ s) :
    ∃! p : Eucl n × ℝ,
      (gpsB s).mulVec (vecPair p.1 p.2) = (fun i ↦ ‖s i‖ ^ 2 - t i ^ 2) ∧
        p.1 ∈ satAffSubspace s := by
  let i₀ : Fin m := ⟨0, hm⟩
  let rhs : Fin m → ℝ := fun i ↦ ‖s i‖ ^ 2 - t i ^ 2 - 2 * inner ℝ (s i) (s i₀)
  obtain ⟨⟨v₀, β₀⟩, ⟨hB₀, hv₀⟩, huniq⟩ := existsUnique_gpsB_mulVec_mem_satDirSubspace hm hs rhs
  refine ⟨(s i₀ + v₀, β₀), ⟨?_, ?_⟩, ?_⟩
  · ext i; have hi := congrFun hB₀ i
    simp only [gpsB_mulVec_vecPair, rhs, inner_add_right] at hi ⊢; linarith
  · rw [mem_satAffSubspace_iff_sub_mem i₀]; simpa using hv₀
  · rintro ⟨v, β⟩ ⟨hB, hv⟩; rw [mem_satAffSubspace_iff_sub_mem i₀] at hv
    have hB' : (gpsB s).mulVec (vecPair (v - s i₀) β) = rhs := by
      ext i; have hi := congrFun hB i
      simp only [gpsB_mulVec_vecPair, rhs, inner_sub_right] at hi ⊢; linarith
    have heq := huniq (v - s i₀, β) ⟨hB', hv⟩
    have h1 : v = s i₀ + v₀ := eq_add_of_sub_eq' (congrArg Prod.fst heq)
    have h2 : β = β₀ := congrArg Prod.snd heq
    exact Prod.ext h1 h2

/-- Existence and uniqueness of `(u, α) ∈ satDirSubspace s × ℝ` solving
`A * (1, u, 2α)^T = 0`. -/
theorem existsUnique_gpsUAlpha {s : Fin m → Eucl n} (t : Fin m → ℝ) (hm : 0 < m)
    (hs : AffineIndependent ℝ s) :
    ∃! p : Eucl n × ℝ,
      (gpsA s t).mulVec (vecTriple 1 p.1 (2 * p.2)) = 0 ∧ p.1 ∈ satDirSubspace s := by
  obtain ⟨⟨u, β⟩, ⟨hB, hu⟩, huniq⟩ :=
    existsUnique_gpsB_mulVec_mem_satDirSubspace hm hs (fun i ↦ 2 * t i)
  refine ⟨(u, β / 2), ⟨?_, hu⟩, ?_⟩
  · ext i; have hi := congrFun hB i
    simp only [gpsB_mulVec_vecPair] at hi
    simp only [gpsA_mulVec_vecTriple, mul_one, Pi.zero_apply]; linarith
  · rintro ⟨u', α'⟩ ⟨hA', hu'⟩
    have hB' : (gpsB s).mulVec (vecPair u' (2 * α')) = fun i ↦ 2 * t i := by
      ext i; have hi := congrFun hA' i
      simp only [gpsA_mulVec_vecTriple, mul_one, Pi.zero_apply] at hi
      simp only [gpsB_mulVec_vecPair]; linarith
    have heq := huniq (u', 2 * α') ⟨hB', hu'⟩
    have h1 : u' = u := congrArg Prod.fst heq
    have h2 : α' = β / 2 := by linarith [congrArg Prod.snd heq]
    exact Prod.ext h1 h2

/-- The unique vector `v ∈ satAffSubspace s` solving `B * (v, β) = (‖s i‖^2 - t i^2)_i`
when `m > 0` and `s` is affinely independent (and `0` otherwise). -/
def gpsV (s : Fin m → Eucl n) (t : Fin m → ℝ) : Eucl n := by
  classical exact if h : 0 < m ∧ AffineIndependent ℝ s then
    (Classical.choose (existsUnique_gpsVBeta t h.1 h.2).exists).1 else 0

/-- The unique scalar `β` paired with `gpsV s t` solving `B * (v, β) = (‖s i‖^2 - t i^2)_i`
when `m > 0` and `s` is affinely independent (and `0` otherwise). -/
def gpsBeta (s : Fin m → Eucl n) (t : Fin m → ℝ) : ℝ := by
  classical exact if h : 0 < m ∧ AffineIndependent ℝ s then
    (Classical.choose (existsUnique_gpsVBeta t h.1 h.2).exists).2 else 0

/-- The unique vector `u ∈ satDirSubspace s` solving `A * (1, u, 2α)^T = 0` when `m > 0` and
`s` is affinely independent (and `0` otherwise). -/
def gpsU (s : Fin m → Eucl n) (t : Fin m → ℝ) : Eucl n := by
  classical exact if h : 0 < m ∧ AffineIndependent ℝ s then
    (Classical.choose (existsUnique_gpsUAlpha t h.1 h.2).exists).1 else 0

/-- The unique scalar `α` paired with `gpsU s t` solving `A * (1, u, 2α)^T = 0` when `m > 0`
and `s` is affinely independent (and `0` otherwise). -/
def gpsAlpha (s : Fin m → Eucl n) (t : Fin m → ℝ) : ℝ := by
  classical exact if h : 0 < m ∧ AffineIndependent ℝ s then
    (Classical.choose (existsUnique_gpsUAlpha t h.1 h.2).exists).2 else 0

theorem gpsV_mem_satAffSubspace {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) : gpsV s t ∈ satAffSubspace s := by
  simp only [gpsV]; split_ifs with h
  · exact (Classical.choose_spec (existsUnique_gpsVBeta t h.1 h.2).exists).2
  · exact absurd ⟨hm, hs⟩ h

theorem gpsB_mulVec_gpsV_gpsBeta {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) :
    (gpsB s).mulVec (vecPair (gpsV s t) (gpsBeta s t)) = (fun i ↦ ‖s i‖ ^ 2 - t i ^ 2) := by
  simp only [gpsV, gpsBeta]; split_ifs with h
  · exact (Classical.choose_spec (existsUnique_gpsVBeta t h.1 h.2).exists).1
  · exact absurd ⟨hm, hs⟩ h

theorem two_inner_sat_gpsV_sub_gpsBeta {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) (i : Fin m) :
    2 * inner ℝ (s i) (gpsV s t) - gpsBeta s t = ‖s i‖ ^ 2 - t i ^ 2 := by
  simpa [gpsB_mulVec_vecPair] using congrFun (gpsB_mulVec_gpsV_gpsBeta (t := t) hm hs) i

theorem gpsV_eq_of_spec {s : Fin m → Eucl n} {t : Fin m → ℝ} (hm : 0 < m)
    (hs : AffineIndependent ℝ s) {v : Eucl n} {β : ℝ}
    (hB : (gpsB s).mulVec (vecPair v β) = (fun i ↦ ‖s i‖ ^ 2 - t i ^ 2))
    (hv : v ∈ satAffSubspace s) : v = gpsV s t :=
  congrArg Prod.fst <| (existsUnique_gpsVBeta t hm hs).unique (y₁ := (v, β))
    (y₂ := (gpsV s t, gpsBeta s t)) ⟨hB, hv⟩
    ⟨gpsB_mulVec_gpsV_gpsBeta hm hs, gpsV_mem_satAffSubspace hm hs⟩

theorem gpsBeta_eq_of_spec {s : Fin m → Eucl n} {t : Fin m → ℝ} (hm : 0 < m)
    (hs : AffineIndependent ℝ s) {v : Eucl n} {β : ℝ}
    (hB : (gpsB s).mulVec (vecPair v β) = (fun i ↦ ‖s i‖ ^ 2 - t i ^ 2))
    (hv : v ∈ satAffSubspace s) : β = gpsBeta s t :=
  congrArg Prod.snd <| (existsUnique_gpsVBeta t hm hs).unique (y₁ := (v, β))
    (y₂ := (gpsV s t, gpsBeta s t)) ⟨hB, hv⟩
    ⟨gpsB_mulVec_gpsV_gpsBeta hm hs, gpsV_mem_satAffSubspace hm hs⟩

theorem inner_gpsV_orth_eq_gpsGamma {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (w : OrthonormalBasis (Fin k) ℝ ↥(satDirSubspace s)ᗮ) (hm : 0 < m)
    (hs : AffineIndependent ℝ s) (j : Fin k) :
    inner ℝ (gpsV s t) (w j : Eucl n) = gpsGamma s w hm j :=
  (mem_satAffSubspace_iff_forall_inner_eq_gpsGamma w hm).mp
    (gpsV_mem_satAffSubspace (t := t) hm hs) j

theorem gpsU_mem_satDirSubspace {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) : gpsU s t ∈ satDirSubspace s := by
  simp only [gpsU]; split_ifs with h
  · exact (Classical.choose_spec (existsUnique_gpsUAlpha t h.1 h.2).exists).2
  · exact absurd ⟨hm, hs⟩ h

theorem inner_gpsU_eq_zero_of_mem_orthogonal {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) {z : Eucl n} (hz : z ∈ (satDirSubspace s)ᗮ) :
    inner ℝ (gpsU s t) z = 0 :=
  Submodule.inner_right_of_mem_orthogonal (gpsU_mem_satDirSubspace (t := t) hm hs) hz

theorem gpsA_mulVec_gpsU_gpsAlpha {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) :
    (gpsA s t).mulVec (vecTriple 1 (gpsU s t) (2 * gpsAlpha s t)) = 0 := by
  simp only [gpsU, gpsAlpha]; split_ifs with h
  · exact (Classical.choose_spec (existsUnique_gpsUAlpha t h.1 h.2).exists).1
  · exact absurd ⟨hm, hs⟩ h

theorem inner_sat_gpsU_sub_gpsAlpha {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) (i : Fin m) :
    inner ℝ (s i) (gpsU s t) - gpsAlpha s t = t i := by
  have hi := congrFun (gpsA_mulVec_gpsU_gpsAlpha (t := t) hm hs) i
  simp only [gpsA_mulVec_vecTriple, mul_one, Pi.zero_apply] at hi; linarith

theorem gpsU_eq_of_spec {s : Fin m → Eucl n} {t : Fin m → ℝ} (hm : 0 < m)
    (hs : AffineIndependent ℝ s) {u : Eucl n} {α : ℝ}
    (hA : (gpsA s t).mulVec (vecTriple 1 u (2 * α)) = 0) (hu : u ∈ satDirSubspace s) :
    u = gpsU s t :=
  congrArg Prod.fst <| (existsUnique_gpsUAlpha t hm hs).unique (y₁ := (u, α))
    (y₂ := (gpsU s t, gpsAlpha s t)) ⟨hA, hu⟩
    ⟨gpsA_mulVec_gpsU_gpsAlpha hm hs, gpsU_mem_satDirSubspace hm hs⟩

theorem gpsAlpha_eq_of_spec {s : Fin m → Eucl n} {t : Fin m → ℝ} (hm : 0 < m)
    (hs : AffineIndependent ℝ s) {u : Eucl n} {α : ℝ}
    (hA : (gpsA s t).mulVec (vecTriple 1 u (2 * α)) = 0) (hu : u ∈ satDirSubspace s) :
    α = gpsAlpha s t :=
  congrArg Prod.snd <| (existsUnique_gpsUAlpha t hm hs).unique (y₁ := (u, α))
    (y₂ := (gpsU s t, gpsAlpha s t)) ⟨hA, hu⟩
    ⟨gpsA_mulVec_gpsU_gpsAlpha hm hs, gpsU_mem_satDirSubspace hm hs⟩

/-! ### Kernel bases for `B` and `A` -/

/-- Basis vectors `(w j, 2 γ j)` of `ker B`. -/
def gpsBKerVec (s : Fin m → Eucl n) (w : OrthonormalBasis (Fin k) ℝ ↥(satDirSubspace s)ᗮ)
    (hm : 0 < m) (j : Fin k) : Fin n ⊕ Unit → ℝ :=
  vecPair (w j : Eucl n) (2 * gpsGamma s w hm j)

theorem gpsBKerVec_mem_ker (s : Fin m → Eucl n)
    (w : OrthonormalBasis (Fin k) ℝ ↥(satDirSubspace s)ᗮ) (hm : 0 < m) (j : Fin k) :
    gpsBKerVec s w hm j ∈ LinearMap.ker (gpsB s).mulVecLin := by
  rw [LinearMap.mem_ker]; ext i
  simp only [mulVecLin_apply, gpsBKerVec, gpsB_mulVec_vecPair, Pi.zero_apply]
  rw [inner_sat_orth_eq_gpsGamma w hm i j]; ring

theorem linearIndependent_gpsBKerVec (s : Fin m → Eucl n)
    (w : OrthonormalBasis (Fin k) ℝ ↥(satDirSubspace s)ᗮ) (hm : 0 < m) :
    LinearIndependent ℝ (gpsBKerVec s w hm) := by
  rw [Fintype.linearIndependent_iff]; intro c hc j
  have hvec : (∑ l : Fin k, c l • (w l : Eucl n)) = 0 := by
    ext idx; simpa [gpsBKerVec, PiLp.smul_apply, smul_eq_mul] using congrFun hc (Sum.inl idx)
  have hw := congrArg (inner ℝ (w j : Eucl n)) hvec; rw [inner_zero_right, inner_sum] at hw
  have hdelta : ∀ l : Fin k, inner ℝ (w j : Eucl n) (c l • (w l : Eucl n)) =
      if l = j then c l else 0 := fun l ↦ by
    rw [inner_smul_right]; change c l * inner ℝ (w j) (w l) = if l = j then c l else 0
    rw [w.inner_eq_ite j l]; by_cases h1 : j = l <;> [subst h1; simp [h1, Ne.symm h1]]; simp
  simpa [hdelta] using hw

theorem span_gpsBKerVec_eq_ker (s : Fin m → Eucl n)
    (w : OrthonormalBasis (Fin k) ℝ ↥(satDirSubspace s)ᗮ) (hm : 0 < m) :
    Submodule.span ℝ (Set.range (gpsBKerVec s w hm)) = LinearMap.ker (gpsB s).mulVecLin := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun z hz ↦ ?_
  · rintro _ ⟨j, rfl⟩; exact gpsBKerVec_mem_ker s w hm j
  · obtain ⟨x, lam, rfl⟩ := vecPair_surjective z
    rw [LinearMap.mem_ker, mulVecLin_apply, funext_iff] at hz
    have hx_orth : x ∈ (satDirSubspace s)ᗮ :=
      mem_orthogonal_of_gpsB_mulVec_eq hm fun i ↦ by rw [hz i, hz ⟨0, hm⟩]; rfl
    let y : Fin k → ℝ := fun j ↦ inner ℝ (w j : Eucl n) x
    have hx_sum : x = ∑ j : Fin k, y j • (w j : Eucl n) := by
      simpa [y] using congrArg Subtype.val (w.sum_repr' ⟨x, hx_orth⟩).symm
    have hlam : lam = ∑ j : Fin k, y j * (2 * gpsGamma s w hm j) := by
      have h0 := hz ⟨0, hm⟩; simp only [gpsB_mulVec_vecPair, Pi.zero_apply] at h0
      rw [show lam = 2 * inner ℝ (s ⟨0, hm⟩) x by linarith, hx_sum, inner_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [inner_smul_right, gpsGamma]; ring
    have hz_eq : vecPair x lam = ∑ j : Fin k, y j • gpsBKerVec s w hm j := by
      ext c; rcases c with idx | u
      · simpa [gpsBKerVec, PiLp.smul_apply, smul_eq_mul] using
          congrArg (fun u : Eucl n ↦ u idx) hx_sum
      · simpa [gpsBKerVec] using hlam
    rw [hz_eq]; exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Basis `(w j, 2 γ j)` for `ker B`. -/
def gpsBKerBasis (s : Fin m → Eucl n)
    (w : OrthonormalBasis (Fin k) ℝ ↥(satDirSubspace s)ᗮ) (hm : 0 < m) :
    Module.Basis (Fin k) ℝ (LinearMap.ker (gpsB s).mulVecLin) :=
  Module.Basis.mk
    ((linearIndependent_gpsBKerVec s w hm).codRestrict (LinearMap.ker (gpsB s).mulVecLin)
      (gpsBKerVec_mem_ker s w hm))
    (fun ⟨z, hz⟩ _ ↦ by
      obtain ⟨y, hy⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
        (span_gpsBKerVec_eq_ker s w hm ▸ hz)
      rw [Submodule.mem_span_range_iff_exists_fun]; exact ⟨y, Subtype.ext (by simpa using hy)⟩)

@[simp] theorem coe_gpsBKerBasis_apply (s : Fin m → Eucl n)
    (w : OrthonormalBasis (Fin k) ℝ ↥(satDirSubspace s)ᗮ) (hm : 0 < m) (j : Fin k) :
    ((gpsBKerBasis s w hm j : LinearMap.ker (gpsB s).mulVecLin) : Fin n ⊕ Unit → ℝ) =
      gpsBKerVec s w hm j := by simp [gpsBKerBasis]

/-- First kernel vector `(1, u, 2α)` of `A`. -/
def gpsAKerVec₀ (s : Fin m → Eucl n) (t : Fin m → ℝ) : Unit ⊕ (Fin n ⊕ Unit) → ℝ :=
  vecTriple 1 (gpsU s t) (2 * gpsAlpha s t)

/-- Remaining kernel vectors `(0, w j, 2 γ j)` of `A`. -/
def gpsAKerVec (s : Fin m → Eucl n) (w : OrthonormalBasis (Fin k) ℝ ↥(satDirSubspace s)ᗮ)
    (hm : 0 < m) (j : Fin k) : Unit ⊕ (Fin n ⊕ Unit) → ℝ :=
  vecTriple 0 (w j : Eucl n) (2 * gpsGamma s w hm j)

theorem gpsAKerVec₀_mem_ker {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) :
    gpsAKerVec₀ s t ∈ LinearMap.ker (gpsA s t).mulVecLin := by
  rw [LinearMap.mem_ker, mulVecLin_apply]; exact gpsA_mulVec_gpsU_gpsAlpha hm hs

theorem gpsAKerVec_mem_ker (s : Fin m → Eucl n) (t : Fin m → ℝ)
    (w : OrthonormalBasis (Fin k) ℝ ↥(satDirSubspace s)ᗮ) (hm : 0 < m) (j : Fin k) :
    gpsAKerVec s w hm j ∈ LinearMap.ker (gpsA s t).mulVecLin := by
  rw [LinearMap.mem_ker, mulVecLin_apply]
  change (gpsA s t).mulVec (vecTriple 0 (w j : Eucl n) (2 * gpsGamma s w hm j)) = 0
  rw [gpsA_mulVec_vecTriple_zero]; exact LinearMap.mem_ker.mp (gpsBKerVec_mem_ker s w hm j)

theorem linearIndependent_gpsAKerVec (s : Fin m → Eucl n) (t : Fin m → ℝ)
    (w : OrthonormalBasis (Fin k) ℝ ↥(satDirSubspace s)ᗮ) (hm : 0 < m) :
    LinearIndependent ℝ (Sum.elim (fun _ : Unit ↦ gpsAKerVec₀ s t) (gpsAKerVec s w hm)) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hb0 : c (Sum.inl ()) = 0 := by simpa [gpsAKerVec₀, gpsAKerVec] using congrFun hc (Sum.inl ())
  have hsumB : ∑ j : Fin k, c (Sum.inr j) • gpsBKerVec s w hm j = 0 := by
    ext idx; simpa [hb0, gpsAKerVec, gpsBKerVec] using congrFun hc (Sum.inr idx)
  have hrest := (Fintype.linearIndependent_iff.mp (linearIndependent_gpsBKerVec s w hm))
    (fun j ↦ c (Sum.inr j)) hsumB
  intro x; rcases x with u | j <;> [exact hb0; exact hrest j]

theorem span_gpsAKerVec_eq_ker {s : Fin m → Eucl n} (t : Fin m → ℝ)
    (w : OrthonormalBasis (Fin k) ℝ ↥(satDirSubspace s)ᗮ) (hm : 0 < m)
    (hs : AffineIndependent ℝ s) :
    Submodule.span ℝ (Set.range (Sum.elim (fun _ : Unit ↦ gpsAKerVec₀ s t) (gpsAKerVec s w hm))) =
      LinearMap.ker (gpsA s t).mulVecLin := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun z hz ↦ ?_
  · rintro _ ⟨u | j, rfl⟩ <;> [exact gpsAKerVec₀_mem_ker hm hs; exact gpsAKerVec_mem_ker s t w hm j]
  · obtain ⟨b, x, lam, rfl⟩ := vecTriple_surjective z
    let z' := vecTriple b x lam - b • gpsAKerVec₀ s t
    have hz'_eq : z' = vecTriple 0 (x - b • gpsU s t) (lam - b * (2 * gpsAlpha s t)) := by
      simp only [z', gpsAKerVec₀, ← vecTriple_smul, ← vecTriple_sub]; ring_nf
    have hz'_ker : vecPair (x - b • gpsU s t) (lam - b * (2 * gpsAlpha s t)) ∈
        LinearMap.ker (gpsB s).mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply, ← gpsA_mulVec_vecTriple_zero s t, ← hz'_eq]
      exact LinearMap.mem_ker.mp (Submodule.sub_mem _ hz
        (Submodule.smul_mem _ b (gpsAKerVec₀_mem_ker hm hs)))
    obtain ⟨y, hy⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
      (span_gpsBKerVec_eq_ker s w hm ▸ hz'_ker)
    have hz_decomp : vecTriple b x lam =
        b • gpsAKerVec₀ s t + ∑ j : Fin k, y j • gpsAKerVec s w hm j := by
      refine eq_add_of_sub_eq' ?_
      rw [← show z' = vecTriple b x lam - b • gpsAKerVec₀ s t from rfl, hz'_eq]
      ext c; rcases c with u | idx
      · simp [gpsAKerVec]
      · simpa [gpsAKerVec, gpsBKerVec] using (congrFun hy idx).symm
    rw [hz_decomp]
    exact Submodule.add_mem _ (Submodule.smul_mem _ b (Submodule.subset_span ⟨Sum.inl (), rfl⟩))
      (Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ (y j) (Submodule.subset_span ⟨Sum.inr j, rfl⟩))

/-- Basis `((1, u, 2α), (0, w j, 2γ j)_j)` for `ker A`. -/
def gpsAKerBasis {s : Fin m → Eucl n} (t : Fin m → ℝ)
    (w : OrthonormalBasis (Fin k) ℝ ↥(satDirSubspace s)ᗮ) (hm : 0 < m)
    (hs : AffineIndependent ℝ s) :
    Module.Basis (Unit ⊕ Fin k) ℝ (LinearMap.ker (gpsA s t).mulVecLin) :=
  Module.Basis.mk
    ((linearIndependent_gpsAKerVec s t w hm).codRestrict (LinearMap.ker (gpsA s t).mulVecLin)
      (fun i ↦ by rcases i with u | j
                  · exact gpsAKerVec₀_mem_ker hm hs
                  · exact gpsAKerVec_mem_ker s t w hm j))
    (fun ⟨z, hz⟩ _ ↦ by
      obtain ⟨y, hy⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
        (span_gpsAKerVec_eq_ker t w hm hs ▸ hz)
      rw [Submodule.mem_span_range_iff_exists_fun]; exact ⟨y, Subtype.ext (by simpa using hy)⟩)

@[simp] theorem coe_gpsAKerBasis_inl {s : Fin m → Eucl n} (t : Fin m → ℝ)
    (w : OrthonormalBasis (Fin k) ℝ ↥(satDirSubspace s)ᗮ) (hm : 0 < m)
    (hs : AffineIndependent ℝ s) (u : Unit) :
    ((gpsAKerBasis t w hm hs (Sum.inl u) : LinearMap.ker (gpsA s t).mulVecLin) :
        Unit ⊕ (Fin n ⊕ Unit) → ℝ) = gpsAKerVec₀ s t := by simp [gpsAKerBasis]

@[simp] theorem coe_gpsAKerBasis_inr {s : Fin m → Eucl n} (t : Fin m → ℝ)
    (w : OrthonormalBasis (Fin k) ℝ ↥(satDirSubspace s)ᗮ) (hm : 0 < m)
    (hs : AffineIndependent ℝ s) (j : Fin k) :
    ((gpsAKerBasis t w hm hs (Sum.inr j) : LinearMap.ker (gpsA s t).mulVecLin) :
        Unit ⊕ (Fin n ⊕ Unit) → ℝ) = gpsAKerVec s w hm j := by simp [gpsAKerBasis]

/-- Parametric description of the affine solution space `L` for
`A * (b, x, λ)^T = (‖s i‖^2 - t i^2)`. -/
theorem gpsA_mulVec_eq_rhs_iff {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (w : OrthonormalBasis (Fin k) ℝ ↥(satDirSubspace s)ᗮ) (hm : 0 < m)
    (hs : AffineIndependent ℝ s) {b : ℝ} {x : Eucl n} {lam : ℝ} :
    (gpsA s t).mulVec (vecTriple b x lam) = (fun i ↦ ‖s i‖ ^ 2 - t i ^ 2) ↔
      ∃ y : Fin k → ℝ,
        x = gpsV s t + b • gpsU s t + ∑ j : Fin k, y j • (w j : Eucl n) ∧
        lam = gpsBeta s t + 2 * b * gpsAlpha s t + 2 * ∑ j : Fin k, y j * gpsGamma s w hm j := by
  constructor
  · intro hA
    let z := vecTriple b x lam - vecTriple 0 (gpsV s t) (gpsBeta s t) - b • gpsAKerVec₀ s t
    have hz_eq : z = vecTriple 0 (x - gpsV s t - b • gpsU s t)
        (lam - gpsBeta s t - 2 * b * gpsAlpha s t) := by
      simp only [z, gpsAKerVec₀, ← vecTriple_smul, ← vecTriple_sub]; ring_nf
    have hz_ker : vecPair (x - gpsV s t - b • gpsU s t)
        (lam - gpsBeta s t - 2 * b * gpsAlpha s t) ∈ LinearMap.ker (gpsB s).mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply, ← gpsA_mulVec_vecTriple_zero s t, ← hz_eq]
      simp [z, mulVec_sub, mulVec_smul, hA, gpsA_mulVec_vecTriple_zero,
        gpsB_mulVec_gpsV_gpsBeta hm hs,
        show (gpsA s t).mulVec (gpsAKerVec₀ s t) = 0 from gpsA_mulVec_gpsU_gpsAlpha hm hs]
    obtain ⟨y, hy⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
      (span_gpsBKerVec_eq_ker s w hm ▸ hz_ker)
    refine ⟨y, ?_, ?_⟩
    · have hx : x - gpsV s t - b • gpsU s t = ∑ j : Fin k, y j • (w j : Eucl n) := by
        ext idx; simpa [gpsBKerVec, PiLp.smul_apply, smul_eq_mul] using
          (congrFun hy (Sum.inl idx)).symm
      rw [← hx]; abel
    · have hlam := congrFun hy (Sum.inr ())
      simp only [Finset.sum_apply, Pi.smul_apply, gpsBKerVec, vecPair_inr, smul_eq_mul] at hlam
      have hlam' : lam - gpsBeta s t - 2 * b * gpsAlpha s t =
          2 * ∑ j : Fin k, y j * gpsGamma s w hm j := by
        rw [← hlam, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
  · rintro ⟨y, hx, hlam⟩
    have hvec : vecTriple b x lam = vecTriple 0 (gpsV s t) (gpsBeta s t) + b • gpsAKerVec₀ s t +
        ∑ j : Fin k, y j • gpsAKerVec s w hm j := by
      ext c; rcases c with u | (idx | u')
      · simp [gpsAKerVec₀, gpsAKerVec]
      · simpa [gpsAKerVec₀, gpsAKerVec, PiLp.smul_apply, smul_eq_mul] using
          congrArg (fun u : Eucl n ↦ u idx) hx
      · simp only [vecTriple_inr, vecPair_inr, Pi.add_apply, Pi.smul_apply, gpsAKerVec₀,
          gpsAKerVec, Finset.sum_apply, smul_eq_mul]
        rw [hlam, Finset.mul_sum]; ring_nf
    have hkersum : (gpsA s t).mulVec (∑ j : Fin k, y j • gpsAKerVec s w hm j) = 0 := by
      rw [← mulVecLin_apply, map_sum]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [map_smul, LinearMap.mem_ker.mp (gpsAKerVec_mem_ker s t w hm j), smul_zero]
    rw [hvec, mulVec_add, mulVec_add, mulVec_smul, gpsA_mulVec_vecTriple_zero,
      gpsB_mulVec_gpsV_gpsBeta hm hs,
      show (gpsA s t).mulVec (gpsAKerVec₀ s t) = 0 from gpsA_mulVec_gpsU_gpsAlpha hm hs,
      hkersum, smul_zero, add_zero, add_zero]

end OrthonormalAndParameters

section Theorem21AndQuadric
variable {n m k : ℕ}

/-- The quadratic polynomial `g(b, y)` appearing in the parametric form of `gpsSqSolSet`. -/
def gpsG (s : Fin m → Eucl n) (t : Fin m → ℝ) (b : ℝ) (y : Fin k → ℝ) : ℝ :=
  (∑ j : Fin k, y j ^ 2) + (‖gpsU s t‖ ^ 2 - 1) * b ^ 2 +
    2 * (inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t) * b + ‖gpsV s t‖ ^ 2 - gpsBeta s t

theorem gpsG_def (s : Fin m → Eucl n) (t : Fin m → ℝ) (b : ℝ) (y : Fin k → ℝ) :
    gpsG s t b y = (∑ j : Fin k, y j ^ 2) + (‖gpsU s t‖ ^ 2 - 1) * b ^ 2 +
      2 * (inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t) * b + ‖gpsV s t‖ ^ 2 - gpsBeta s t := rfl

private theorem norm_sq_sum_orthonormalBasis {S : Submodule ℝ (Eucl n)}
    (w : OrthonormalBasis (Fin k) ℝ ↥S) (c : Fin k → ℝ) :
    ‖∑ j : Fin k, c j • (w j : Eucl n)‖ ^ 2 = ∑ j : Fin k, c j ^ 2 := by
  let ysub : ↥S := ∑ j : Fin k, c j • w j
  have hnorm_eq : ‖∑ j : Fin k, c j • (w j : Eucl n)‖ = ‖ysub‖ := by
    change _ = ‖(ysub : Eucl n)‖; simp [ysub]
  rw [hnorm_eq, ← w.sum_sq_inner_left]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : inner ℝ ysub (w j) = c j := by
    simp only [ysub, sum_inner]
    have hterm : ∀ l : Fin k, inner ℝ (c l • w l) (w j) = if l = j then c l else 0 := fun l ↦ by
      rw [inner_smul_left, w.inner_eq_ite l j]; by_cases h : l = j <;> simp [h]
    simp [hterm]
  rw [hij]

private theorem norm_sq_add_smul_add_sum_orth {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (w : OrthonormalBasis (Fin k) ℝ ↥(satDirSubspace s)ᗮ) (hm : 0 < m)
    (hs : AffineIndependent ℝ s) (b : ℝ) (y : Fin k → ℝ) :
    ‖gpsV s t + b • gpsU s t + ∑ j : Fin k, y j • (w j : Eucl n)‖ ^ 2 - b ^ 2 -
      (gpsBeta s t + 2 * b * gpsAlpha s t + 2 * ∑ j : Fin k, y j * gpsGamma s w hm j) =
      gpsG s t b y := by
  let wsum : Eucl n := ∑ j : Fin k, y j • (w j : Eucl n)
  have hu_orth : inner ℝ (gpsU s t) wsum = 0 := inner_gpsU_eq_zero_of_mem_orthogonal hm hs
    (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (y j) (w j).2)
  have hv_orth : inner ℝ (gpsV s t) wsum = ∑ j : Fin k, y j * gpsGamma s w hm j := by
    simp only [wsum, inner_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [inner_smul_right, inner_gpsV_orth_eq_gpsGamma w hm hs j, mul_comm]
  have h2 : ‖gpsV s t + b • gpsU s t‖ ^ 2 =
      ‖gpsV s t‖ ^ 2 + 2 * b * inner ℝ (gpsU s t) (gpsV s t) + b ^ 2 * ‖gpsU s t‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_comm (gpsV s t) (gpsU s t)]; ring
  rw [norm_add_sq_real _ wsum, h2, inner_add_left, inner_smul_left, hu_orth, hv_orth,
    norm_sq_sum_orthonormalBasis w y, gpsG_def]; ring

/-- Parametric characterization of `gpsSqSolSet`: given an orthonormal basis `w` of
`(satDirSubspace s)ᗮ`, `(b, x) ∈ gpsSqSolSet s t` iff `x = v + b u + ∑ y j w j` with
`g(b, y) = 0`. -/
theorem gpsSqSolSet_eq_of_orthonormalBasis {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (w : OrthonormalBasis (Fin k) ℝ ↥(satDirSubspace s)ᗮ) (hm : 0 < m)
    (hs : AffineIndependent ℝ s) :
    gpsSqSolSet s t =
      {p : ℝ × Eucl n | ∃ y : Fin k → ℝ,
        p.2 = gpsV s t + p.1 • gpsU s t + ∑ j : Fin k, y j • (w j : Eucl n) ∧
          gpsG s t p.1 y = 0} := by
  ext ⟨b, x⟩; simp only [Set.mem_ofPred_eq, mem_gpsSqSolSet_iff_exists_gpsA_mulVec]; constructor
  · rintro ⟨lam, hlin, hquad⟩
    obtain ⟨y, hx, hlam⟩ := (gpsA_mulVec_eq_rhs_iff w hm hs).mp hlin
    exact ⟨y, hx, by rwa [← norm_sq_add_smul_add_sum_orth w hm hs b y, ← hx, ← hlam]⟩
  · rintro ⟨y, hx, hg⟩
    refine ⟨gpsBeta s t + 2 * b * gpsAlpha s t + 2 * ∑ j : Fin k, y j * gpsGamma s w hm j,
      (gpsA_mulVec_eq_rhs_iff w hm hs).mpr ⟨y, hx, rfl⟩, ?_⟩
    rw [hx, norm_sq_add_smul_add_sum_orth w hm hs b y, hg]

theorem mem_gpsSqSolSet_iff_of_orthonormalBasis {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (w : OrthonormalBasis (Fin k) ℝ ↥(satDirSubspace s)ᗮ) (hm : 0 < m)
    (hs : AffineIndependent ℝ s) {p : ℝ × Eucl n} :
    p ∈ gpsSqSolSet s t ↔
      ∃ y : Fin k → ℝ,
        p.2 = gpsV s t + p.1 • gpsU s t + ∑ j : Fin k, y j • (w j : Eucl n) ∧
          gpsG s t p.1 y = 0 := by rw [gpsSqSolSet_eq_of_orthonormalBasis w hm hs]; rfl

/-- Uniqueness of the orthogonal coordinates `y` in the representation
`x = v + b u + ∑ j, y j • w j`. -/
theorem eq_inner_of_eq_gpsV_add_smul_gpsU_add_sum {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (w : OrthonormalBasis (Fin k) ℝ ↥(satDirSubspace s)ᗮ) {b : ℝ} {x : Eucl n} {y : Fin k → ℝ}
    (hx : x = gpsV s t + b • gpsU s t + ∑ j : Fin k, y j • (w j : Eucl n)) (j : Fin k) :
    y j = inner ℝ (x - gpsV s t - b • gpsU s t) (w j : Eucl n) := by
  have hdiff : x - gpsV s t - b • gpsU s t = ∑ l : Fin k, y l • (w l : Eucl n) := by rw [hx]; abel
  rw [hdiff, sum_inner]
  have hterm : ∀ l : Fin k, inner ℝ (y l • (w l : Eucl n)) (w j : Eucl n) =
      if l = j then y l else 0 := fun l ↦ by
    rw [inner_smul_left]; change y l * inner ℝ (w l) (w j) = if l = j then y l else 0
    rw [w.inner_eq_ite l j]; by_cases h : l = j <;> simp [h]
  simp [hterm]

/-- Basis-free parametrization of `gpsSqSolSet` expressing the orthogonal remainder as `y ∈ Uᗮ`. -/
theorem gpsSqSolSet_eq_orth {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) :
    gpsSqSolSet s t =
      {p : ℝ × Eucl n | ∃ y ∈ (satDirSubspace s)ᗮ,
        p.2 = gpsV s t + p.1 • gpsU s t + y ∧
          ‖y‖ ^ 2 + (‖gpsU s t‖ ^ 2 - 1) * p.1 ^ 2 +
            2 * (inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t) * p.1 +
            ‖gpsV s t‖ ^ 2 - gpsBeta s t = 0} := by
  let w := stdOrthonormalBasis ℝ ↥(satDirSubspace s)ᗮ
  rw [gpsSqSolSet_eq_of_orthonormalBasis w hm hs]; ext ⟨b, x⟩; simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨c, hx, hc⟩
    refine ⟨∑ j, c j • (w j : Eucl n),
      Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (c j) (w j).2, hx, ?_⟩
    rw [norm_sq_sum_orthonormalBasis w c]; simpa [gpsG_def] using hc
  · rintro ⟨y, hy_mem, hx, hy_eq⟩
    let c : Fin (Module.finrank ℝ ↥(satDirSubspace s)ᗮ) → ℝ :=
      fun j ↦ inner ℝ (w j) (⟨y, hy_mem⟩ : ↥(satDirSubspace s)ᗮ)
    have hy_sum : y = ∑ j, c j • (w j : Eucl n) := by
      simpa [c] using congrArg Subtype.val (w.sum_repr' ⟨y, hy_mem⟩).symm
    have hc_norm : ∑ j, c j ^ 2 = ‖y‖ ^ 2 := by
      have hsub : ‖(⟨y, hy_mem⟩ : ↥(satDirSubspace s)ᗮ)‖ = ‖y‖ := rfl
      simpa [c, real_inner_comm, hsub] using
        w.sum_sq_inner_left (⟨y, hy_mem⟩ : ↥(satDirSubspace s)ᗮ)
    exact ⟨c, hx.trans (by rw [hy_sum]), by rwa [gpsG_def, hc_norm]⟩

theorem mem_gpsSqSolSet_iff_orth {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) {p : ℝ × Eucl n} :
    p ∈ gpsSqSolSet s t ↔
      ∃ y ∈ (satDirSubspace s)ᗮ,
        p.2 = gpsV s t + p.1 • gpsU s t + y ∧
          ‖y‖ ^ 2 + (‖gpsU s t‖ ^ 2 - 1) * p.1 ^ 2 +
            2 * (inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t) * p.1 +
            ‖gpsV s t‖ ^ 2 - gpsBeta s t = 0 := by rw [gpsSqSolSet_eq_orth hm hs]; rfl

/-- Dimension `n + 1 - m` of the orthogonal complement `(satDirSubspace s)ᗮ`. -/
theorem finrank_satDirSubspace_orthogonal {s : Fin m → Eucl n}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) :
    Module.finrank ℝ ↥(satDirSubspace s)ᗮ = n + 1 - m := by
  have hsum := (satDirSubspace s).finrank_add_finrank_orthogonal
  have hU := (finrank_satDirSubspace_eq_iff_affineIndependent s hm).mpr hs
  have hE : Module.finrank ℝ (Eucl n) = n := finrank_euclideanSpace_fin; omega

/-- Canonical orthonormal basis of `(satDirSubspace s)ᗮ` indexed by `Fin (n + 1 - m)`. -/
def gpsCanonicalOrthBasis {s : Fin m → Eucl n}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) :
    OrthonormalBasis (Fin (n + 1 - m)) ℝ ↥(satDirSubspace s)ᗮ :=
  (stdOrthonormalBasis ℝ ↥(satDirSubspace s)ᗮ).reindex
    (finCongr (finrank_satDirSubspace_orthogonal hm hs))

/-- Canonical `k = n + 1 - m` specialization of the `gpsSqSolSet` parametrization. -/
theorem gpsSqSolSet_eq_canonical {s : Fin m → Eucl n} (t : Fin m → ℝ)
    (hm : 0 < m) (hs : AffineIndependent ℝ s) :
    gpsSqSolSet s t =
      {p : ℝ × Eucl n | ∃ y : Fin (n + 1 - m) → ℝ,
        p.2 = gpsV s t + p.1 • gpsU s t +
          ∑ j : Fin (n + 1 - m), y j • (gpsCanonicalOrthBasis hm hs j : Eucl n) ∧
          gpsG s t p.1 y = 0} :=
  gpsSqSolSet_eq_of_orthonormalBasis (gpsCanonicalOrthBasis hm hs) hm hs

/-- The quadric of solutions `Q_sol ⊆ Eucl n`, i.e. the projection of `gpsSqSolSet s t` onto
`Eucl n`. -/
def solQuadric (s : Fin m → Eucl n) (t : Fin m → ℝ) : Set (Eucl n) :=
  {x : Eucl n | ∃ b : ℝ, (b, x) ∈ gpsSqSolSet s t}

theorem solQuadric_def (s : Fin m → Eucl n) (t : Fin m → ℝ) :
    solQuadric s t = {x : Eucl n | ∃ b : ℝ, (b, x) ∈ gpsSqSolSet s t} := rfl
@[simp, grind =] theorem mem_solQuadric_iff {s : Fin m → Eucl n} {t : Fin m → ℝ} {x : Eucl n} :
    x ∈ solQuadric s t ↔ ∃ b : ℝ, (b, x) ∈ gpsSqSolSet s t := Iff.rfl

end Theorem21AndQuadric

end

end Papers.arxiv_2605_28436
