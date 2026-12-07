module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas A. Henzinger, Kaushik Mallik, Pouya
   Sadeghi, Đorđe Žikelić, "Supermartingale Certificates for Quantitative Omega-regular
   Verification and Control", arXiv:2505.18833, https://arxiv.org/abs/2505.18833. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Monad
public import Papers.arxiv_2505_18833.Certificate

import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Polynomial Template-Based Synthesis Algorithms and Soundness (Section 4, Theorem 2)

This module formalizes Section 4 (`sec:algo`) and Theorem 2 (`thm:alg:soundness`) of Henzinger,
Mallik, Sadeghi, and Žikelić (`arXiv:2505.18833`):

- **Step 1 (Templates)**: `PolyTemplate` and `PolyControllerTemplate` represent multivariate
  polynomial templates of degree at most `d` for `V^safe`, `V^live`, supporting invariants
  `P_I^1, …, P_I^{n_I}`, and controllers `π` using `MvPolynomial (Fin n) ℝ`.
- **Step 2(A) (Prenex Normal Form)**:
  - `affine_le_of_boxVertices`, `affine_mem_Icc_of_boxVertices`, and
    `affine_mem_Icc_of_endpoints_1d` prove the sharp affine + additive-box prenex elimination
    (Step 2(A)(i)), alongside compiling counterexamples (`step2Ai_affine_constant_counterexample`
    and `step2Ai_multidim_two_corners_counterexample`) documenting the constant-term and
    multi-dimensional corner conditions noted in `README.md` (`## Formalization Notes`).
  - `prenex_universal_lifting_sound` proves unconditional soundness of the general universal
    lifting transformation (Step 2(A)(ii)).
- **Step 2(B) (Moment-based expectation)**: `projectExpectedPoly`,
  `integrable_mvPolynomial_eval_elim`, and `integral_mvPolynomial_eval_elim` prove that the
  one-step expectation `𝔼_w[Q(x, w)]` of a multivariate polynomial in `(x, w)` equals the
  polynomial in `x` obtained by replacing `w`-monomials with raw moments of `d`.
- **Step 3 (Positivstellensatz / Putinar & Farkas certificates)**: `IsSumOfSquares`,
  `PutinarEntailmentCert`, and `FarkasEntailmentCert` formalize genuine algebraic Positivstellensatz
  entailment witnesses with soundness proofs (`PutinarEntailmentCert.eval_nonneg`,
  `FarkasEntailmentCert.eval_nonneg`, `FarkasEntailmentCert.toPutinar`).
- **Theorem 2 (`thm:alg:soundness`)**: `verification_algorithm_soundness` and
  `control_algorithm_soundness` prove that any Putinar/Farkas-certified solution of the polynomial
  synthesis encoding yields a valid LDBSM certificate as in Definition 1 and certifies satisfaction
  of `φ` with probability at least `p`.
-/

public section

noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2505_18833

/-! ## Step 3: Putinar (SOS) and Farkas Algebraic Entailment Certificates -/

section Positivstellensatz

/-- A multivariate polynomial over `ℝ` is a sum of squares (SOS) if it equals `∑ᵢ sᵢ²` for finitely
many polynomials `sᵢ`. -/
def IsSumOfSquares {σ : Type*} (P : MvPolynomial σ ℝ) : Prop :=
  ∃ (k : ℕ) (s : Fin k → MvPolynomial σ ℝ), P = ∑ i : Fin k, s i ^ 2

theorem IsSumOfSquares.eval_nonneg {σ : Type*} {P : MvPolynomial σ ℝ} (hP : IsSumOfSquares P)
    (v : σ → ℝ) : 0 ≤ MvPolynomial.eval v P := by
  rcases hP with ⟨k, s, rfl⟩
  rw [map_sum]
  exact Finset.sum_nonneg fun i _ ↦ by
    rw [map_pow]
    exact sq_nonneg _

theorem isSumOfSquares_C_of_nonneg {σ : Type*} {c : ℝ} (hc : 0 ≤ c) :
    IsSumOfSquares (MvPolynomial.C c : MvPolynomial σ ℝ) := by
  refine ⟨1, fun _ ↦ MvPolynomial.C (Real.sqrt c), ?_⟩
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, ← map_pow,
    Real.sq_sqrt hc]

/-- A Putinar Positivstellensatz certificate witnessing the quantified polynomial entailment
`∀ v, (∀ g ∈ hyps, 0 ≤ eval v g) → 0 ≤ eval v concl` via a quadratic-module representation
`concl = σ₀ + ∑ⱼ σⱼ * gⱼ` with each `σⱼ` a sum of squares (Section 4, Step 3). -/
structure PutinarEntailmentCert {σ : Type*} (hyps : List (MvPolynomial σ ℝ))
    (concl : MvPolynomial σ ℝ) where
  /-- Leading SOS polynomial `σ₀`. -/
  sigma0 : MvPolynomial σ ℝ
  /-- Proof that `σ₀` is SOS. -/
  sigma0_sos : IsSumOfSquares sigma0
  /-- SOS multipliers `σ₁, …, σ_k` matching `hyps`. -/
  mults : List (MvPolynomial σ ℝ)
  /-- Number of multipliers matches `hyps.length`. -/
  mults_length : mults.length = hyps.length
  /-- Every multiplier is SOS. -/
  mults_sos : ∀ m ∈ mults, IsSumOfSquares m
  /-- Algebraic Putinar identity `concl = σ₀ + ∑ⱼ σⱼ * gⱼ`. -/
  identity : concl = sigma0 + (List.zipWith (· * ·) mults hyps).sum

private theorem eval_zipWith_mul_nonneg {σ : Type*} (v : σ → ℝ)
    (ms gs : List (MvPolynomial σ ℝ))
    (hms : ∀ m ∈ ms, IsSumOfSquares m) (hgs : ∀ g ∈ gs, 0 ≤ MvPolynomial.eval v g) :
    0 ≤ MvPolynomial.eval v (List.zipWith (· * ·) ms gs).sum := by
  induction ms generalizing gs with
  | nil => simp
  | cons m ms ih =>
    cases gs with
    | nil => simp
    | cons g gs =>
      simp only [List.zipWith_cons_cons, List.sum_cons, map_add, map_mul]
      have hm0 : 0 ≤ MvPolynomial.eval v m := (hms m (List.mem_cons_self)).eval_nonneg v
      have hg0 : 0 ≤ MvPolynomial.eval v g := hgs g List.mem_cons_self
      have hrest : 0 ≤ MvPolynomial.eval v (List.zipWith (· * ·) ms gs).sum :=
        ih gs (fun x hx ↦ hms x (List.mem_cons_of_mem m hx))
          (fun x hx ↦ hgs x (List.mem_cons_of_mem g hx))
      exact add_nonneg (mul_nonneg hm0 hg0) hrest

/-- Soundness of a Putinar Positivstellensatz certificate: any valuation satisfying `hyps ≥ 0`
satisfies `concl ≥ 0`. -/
theorem PutinarEntailmentCert.eval_nonneg {σ : Type*} {hyps : List (MvPolynomial σ ℝ)}
    {concl : MvPolynomial σ ℝ} (cert : PutinarEntailmentCert hyps concl) (v : σ → ℝ)
    (hhyps : ∀ g ∈ hyps, 0 ≤ MvPolynomial.eval v g) :
    0 ≤ MvPolynomial.eval v concl := by
  rw [cert.identity, map_add]
  exact add_nonneg (cert.sigma0_sos.eval_nonneg v)
    (eval_zipWith_mul_nonneg v cert.mults hyps cert.mults_sos hhyps)

/-- A Farkas linear-conic certificate witnessing
`∀ v, (∀ g ∈ hyps, 0 ≤ eval v g) → 0 ≤ eval v concl` via `concl = c₀ + ∑ⱼ cⱼ * gⱼ` with
`c₀, cⱼ ≥ 0` (the degree-1 specialization of Step 3). -/
structure FarkasEntailmentCert {σ : Type*} (hyps : List (MvPolynomial σ ℝ))
    (concl : MvPolynomial σ ℝ) where
  /-- Non-negative constant offset `c₀ ≥ 0`. -/
  c0 : ℝ
  c0_nonneg : 0 ≤ c0
  /-- Non-negative scalar multipliers `c₁, …, c_k ≥ 0`. -/
  coeffs : List ℝ
  coeffs_length : coeffs.length = hyps.length
  coeffs_nonneg : ∀ c ∈ coeffs, 0 ≤ c
  /-- Algebraic Farkas identity `concl = C c₀ + ∑ⱼ C cⱼ * gⱼ`. -/
  identity : concl = MvPolynomial.C c0 +
    (List.zipWith (fun c g ↦ MvPolynomial.C c * g) coeffs hyps).sum

private theorem zipWith_map_C {σ : Type*} (cs : List ℝ) (gs : List (MvPolynomial σ ℝ)) :
    List.zipWith (· * ·) (cs.map MvPolynomial.C) gs =
      List.zipWith (fun c g ↦ MvPolynomial.C c * g) cs gs := by
  induction cs generalizing gs with
  | nil => simp
  | cons c cs ih =>
    cases gs with
    | nil => simp
    | cons g gs => simp [ih gs]

/-- Every Farkas certificate embeds directly into a Putinar SOS certificate via `C c = (C √c)²`. -/
def FarkasEntailmentCert.toPutinar {σ : Type*} {hyps : List (MvPolynomial σ ℝ)}
    {concl : MvPolynomial σ ℝ} (cert : FarkasEntailmentCert hyps concl) :
    PutinarEntailmentCert hyps concl where
  sigma0 := MvPolynomial.C cert.c0
  sigma0_sos := isSumOfSquares_C_of_nonneg cert.c0_nonneg
  mults := cert.coeffs.map MvPolynomial.C
  mults_length := by simp [cert.coeffs_length]
  mults_sos := by
    intro m hm
    rcases List.mem_map.1 hm with ⟨c, hc, rfl⟩
    exact isSumOfSquares_C_of_nonneg (cert.coeffs_nonneg c hc)
  identity := by
    rw [zipWith_map_C]
    exact cert.identity

/-- Soundness of a Farkas certificate. -/
theorem FarkasEntailmentCert.eval_nonneg {σ : Type*} {hyps : List (MvPolynomial σ ℝ)}
    {concl : MvPolynomial σ ℝ} (cert : FarkasEntailmentCert hyps concl) (v : σ → ℝ)
    (hhyps : ∀ g ∈ hyps, 0 ≤ MvPolynomial.eval v g) :
    0 ≤ MvPolynomial.eval v concl :=
  cert.toPutinar.eval_nonneg v hhyps

end Positivstellensatz

/-! ## Step 2(B): Moment-Based Polynomial Expectation -/

section MomentExpectation

/-- Raw multivariate moment `𝔼[∏ⱼ (wVal w j)^(α j)]` of a disturbance distribution `d`. -/
def rawMoment {W : Type*} [MeasurableSpace W] {p : ℕ} (d : Measure W) (wVal : W → Fin p → ℝ)
    (α : Fin p →₀ ℕ) : ℝ :=
  ∫ w, (∏ j ∈ α.support, (wVal w j) ^ α j) ∂d

/-- `d` has finite moments up to total degree `D` along `wVal : W → Fin p → ℝ`. -/
def HasFiniteMoments {W : Type*} [MeasurableSpace W] {p : ℕ} (d : Measure W)
    (wVal : W → Fin p → ℝ) (D : ℕ) : Prop :=
  ∀ α : Fin p →₀ ℕ, α.sum (fun _ k ↦ k) ≤ D →
    Integrable (fun w : W ↦ ∏ j ∈ α.support, (wVal w j) ^ α j) d

/-- Every bounded disturbance distribution has finite moments of every order `D`. -/
theorem hasFiniteMoments_of_bounded {W : Type*} [MeasurableSpace W] {p : ℕ}
    {d : Measure W} [IsProbabilityMeasure d] {wVal : W → Fin p → ℝ} (hwVal : Measurable wVal)
    {R : ℝ} (hbdd : ∀ w : W, ∀ j : Fin p, |wVal w j| ≤ R) (D : ℕ) :
    HasFiniteMoments d wVal D := by
  intro α _
  have hmeas : Measurable (fun w : W ↦ ∏ j ∈ α.support, (wVal w j) ^ α j) :=
    Finset.measurable_prod α.support fun j _ ↦
      ((measurable_pi_apply j).comp hwVal).pow_const (α j)
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    (∏ j ∈ α.support, R ^ α j) (ae_of_all _ fun w ↦ ?_)
  rw [Real.norm_eq_abs, Finset.abs_prod]
  gcongr with j _
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hbdd w j) (α j)

/-- Moment-projected polynomial over `Fin n`: replaces each disturbance monomial `w^αW` in
`Q(x, w) : MvPolynomial (Fin n ⊕ Fin p) ℝ` by its raw moment `rawMoment d wVal αW`
(Section 4, Step 2(B)). -/
def projectExpectedPoly {W : Type*} [MeasurableSpace W] {n p : ℕ}
    (d : Measure W) (wVal : W → Fin p → ℝ)
    (Q : MvPolynomial (Fin n ⊕ Fin p) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ α ∈ Q.support,
    MvPolynomial.monomial (α.comapDomain Sum.inl Sum.inl_injective.injOn)
      (Q.coeff α * rawMoment d wVal (α.comapDomain Sum.inr Sum.inr_injective.injOn))

private theorem prod_sumElim_eq {n p : ℕ} (α : (Fin n ⊕ Fin p) →₀ ℕ)
    (x : Fin n → ℝ) (y : Fin p → ℝ) :
    (∏ k ∈ α.support, (Sum.elim x y k) ^ α k) =
      (∏ i ∈ (α.comapDomain Sum.inl Sum.inl_injective.injOn).support,
          x i ^ (α.comapDomain Sum.inl Sum.inl_injective.injOn) i) *
        (∏ j ∈ (α.comapDomain Sum.inr Sum.inr_injective.injOn).support,
          y j ^ (α.comapDomain Sum.inr Sum.inr_injective.injOn) j) := by
  have hL : ∏ i : Fin n, x i ^ (α.comapDomain Sum.inl Sum.inl_injective.injOn) i =
      ∏ i ∈ (α.comapDomain Sum.inl Sum.inl_injective.injOn).support,
        x i ^ (α.comapDomain Sum.inl Sum.inl_injective.injOn) i := by
    symm
    refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    simp only [Finsupp.mem_support_iff, not_not] at hi
    simp [hi]
  have hR : ∏ j : Fin p, y j ^ (α.comapDomain Sum.inr Sum.inr_injective.injOn) j =
      ∏ j ∈ (α.comapDomain Sum.inr Sum.inr_injective.injOn).support,
        y j ^ (α.comapDomain Sum.inr Sum.inr_injective.injOn) j := by
    symm
    refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    simp only [Finsupp.mem_support_iff, not_not] at hj
    simp [hj]
  have hAll : ∏ k : Fin n ⊕ Fin p, (Sum.elim x y k) ^ α k =
      ∏ k ∈ α.support, (Sum.elim x y k) ^ α k := by
    symm
    refine Finset.prod_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
    simp only [Finsupp.mem_support_iff, not_not] at hk
    simp [hk]
  rw [← hL, ← hR, ← hAll, Fintype.prod_sum_type]
  simp [Finsupp.comapDomain_apply]

private theorem comapDomain_inr_sum_le {n p : ℕ} (α : (Fin n ⊕ Fin p) →₀ ℕ) :
    (α.comapDomain Sum.inr Sum.inr_injective.injOn).sum (fun _ k ↦ k) ≤
      α.sum (fun _ k ↦ k) := by
  have h1 : (α.comapDomain Sum.inr Sum.inr_injective.injOn).sum (fun _ k ↦ k) =
      ∑ j : Fin p, α (Sum.inr j) := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simp [Finsupp.comapDomain_apply]
  have h2 : α.sum (fun _ k ↦ k) = (∑ i : Fin n, α (Sum.inl i)) + ∑ j : Fin p, α (Sum.inr j) := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fintype.sum_sum_type]
  omega

/-- Integrability of `w ↦ MvPolynomial.eval (Sum.elim x (wVal w)) Q` when `d` has finite moments
up to `Q.totalDegree`. -/
theorem integrable_mvPolynomial_eval_elim {W : Type*} [MeasurableSpace W] {n p : ℕ}
    {d : Measure W} {wVal : W → Fin p → ℝ} {Q : MvPolynomial (Fin n ⊕ Fin p) ℝ}
    (hmom : HasFiniteMoments d wVal Q.totalDegree) (x : Fin n → ℝ) :
    Integrable (fun w : W ↦ MvPolynomial.eval (Sum.elim x (wVal w)) Q) d := by
  have hrew : (fun w : W ↦ MvPolynomial.eval (Sum.elim x (wVal w)) Q) =
      fun w ↦ ∑ α ∈ Q.support,
        (Q.coeff α * ∏ i ∈ (α.comapDomain Sum.inl Sum.inl_injective.injOn).support,
          x i ^ (α.comapDomain Sum.inl Sum.inl_injective.injOn) i) *
        (∏ j ∈ (α.comapDomain Sum.inr Sum.inr_injective.injOn).support,
          (wVal w j) ^ (α.comapDomain Sum.inr Sum.inr_injective.injOn) j) := by
    funext w
    rw [MvPolynomial.eval_eq]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [prod_sumElim_eq]
    ring
  rw [hrew]
  refine integrable_finsetSum Q.support fun α hα ↦ ?_
  have hdeg : (α.comapDomain Sum.inr Sum.inr_injective.injOn).sum (fun _ k ↦ k) ≤ Q.totalDegree :=
    (comapDomain_inr_sum_le α).trans (Finset.le_sup (f := fun s : (Fin n ⊕ Fin p) →₀ ℕ ↦
      s.sum (fun _ k ↦ k)) hα)
  exact (hmom _ hdeg).const_mul _

/-- **Step 2(B) Soundness (Exact Moment Expectation)**: If `d` has finite moments up to
`Q.totalDegree`, then for every state `x : Fin n → ℝ`,
`∫ w, eval (Sum.elim x (wVal w)) Q ∂d = eval x (projectExpectedPoly d wVal Q)`. -/
theorem integral_mvPolynomial_eval_elim {W : Type*} [MeasurableSpace W] {n p : ℕ}
    {d : Measure W} {wVal : W → Fin p → ℝ} {Q : MvPolynomial (Fin n ⊕ Fin p) ℝ}
    (hmom : HasFiniteMoments d wVal Q.totalDegree) (x : Fin n → ℝ) :
    ∫ w, MvPolynomial.eval (Sum.elim x (wVal w)) Q ∂d =
      MvPolynomial.eval x (projectExpectedPoly d wVal Q) := by
  have hrew : (fun w : W ↦ MvPolynomial.eval (Sum.elim x (wVal w)) Q) =
      fun w ↦ ∑ α ∈ Q.support,
        (Q.coeff α * ∏ i ∈ (α.comapDomain Sum.inl Sum.inl_injective.injOn).support,
          x i ^ (α.comapDomain Sum.inl Sum.inl_injective.injOn) i) *
        (∏ j ∈ (α.comapDomain Sum.inr Sum.inr_injective.injOn).support,
          (wVal w j) ^ (α.comapDomain Sum.inr Sum.inr_injective.injOn) j) := by
    funext w
    rw [MvPolynomial.eval_eq]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [prod_sumElim_eq]
    ring
  rw [hrew, integral_finsetSum]
  · rw [projectExpectedPoly, map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [integral_const_mul, MvPolynomial.eval_monomial, rawMoment, Finsupp.prod]
    ring
  · intro α hα
    have hdeg : (α.comapDomain Sum.inr Sum.inr_injective.injOn).sum (fun _ k ↦ k) ≤
        Q.totalDegree :=
      (comapDomain_inr_sum_le α).trans (Finset.le_sup (f := fun s : (Fin n ⊕ Fin p) →₀ ℕ ↦
        s.sum (fun _ k ↦ k)) hα)
    exact (hmom _ hdeg).const_mul _

end MomentExpectation

/-! ## Step 2(A): Prenex Normal Form Transformations and Formalization-Note Counterexamples -/

section PrenexTransformations

/-- Axis-aligned box domain `∏ⱼ [wMin j, wMax j] ⊆ ℝ^p` (Step 2(A)(i)). -/
def boxDomain {p : ℕ} (wMin wMax : Fin p → ℝ) : Set (Fin p → ℝ) :=
  {w | ∀ j : Fin p, wMin j ≤ w j ∧ w j ≤ wMax j}

/-- Vertex of `boxDomain wMin wMax` indexed by `b : Fin p → Bool`. -/
def boxVertex {p : ℕ} (wMin wMax : Fin p → ℝ) (b : Fin p → Bool) : Fin p → ℝ :=
  fun j ↦ if b j then wMax j else wMin j

/-- An affine function `z ↦ c + ∑ⱼ aⱼ zⱼ` on `ℝ^p` attains its minimum over a box at a box vertex:
if it is non-negative at all `2^p` box vertices `g + v`, then it is non-negative at `g + w` for all
`w ∈ boxDomain wMin wMax` (sharp Step 2(A)(i) for `γ₂`). -/
theorem affine_nonneg_of_boxVertices {p : ℕ} (c : ℝ) (a g wMin wMax : Fin p → ℝ)
    (hvert : ∀ b : Fin p → Bool, 0 ≤ c + ∑ j : Fin p, a j * (g j + boxVertex wMin wMax b j))
    {w : Fin p → ℝ} (hw : w ∈ boxDomain wMin wMax) :
    0 ≤ c + ∑ j : Fin p, a j * (g j + w j) := by
  classical
  let bMin : Fin p → Bool := fun j ↦ decide (a j < 0)
  have hle : ∑ j : Fin p, a j * (g j + boxVertex wMin wMax bMin j) ≤
      ∑ j : Fin p, a j * (g j + w j) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases ha : a j < 0
    · have hb : boxVertex wMin wMax bMin j = wMax j := by simp [boxVertex, bMin, ha]
      rw [hb]
      have h1 : g j + w j ≤ g j + wMax j := add_le_add_right (hw j).2 (g j)
      exact mul_le_mul_of_nonpos_left h1 ha.le
    · have ha' : 0 ≤ a j := not_lt.1 ha
      have hb : boxVertex wMin wMax bMin j = wMin j := by simp [boxVertex, bMin, ha]
      rw [hb]
      have h1 : g j + wMin j ≤ g j + w j := add_le_add_right (hw j).1 (g j)
      exact mul_le_mul_of_nonneg_left h1 ha'
  linarith [hvert bMin]

/-- Sharp Step 2(A)(i) for `γ₁`: an affine function lies in `[lo, hi]` across `boxDomain wMin wMax`
if and only if it lies in `[lo, hi]` at all `2^p` box vertices. -/
theorem affine_mem_Icc_of_boxVertices {p : ℕ} (c lo hi : ℝ) (a g wMin wMax : Fin p → ℝ)
    (hvert : ∀ b : Fin p → Bool,
      lo ≤ c + ∑ j : Fin p, a j * (g j + boxVertex wMin wMax b j) ∧
      c + ∑ j : Fin p, a j * (g j + boxVertex wMin wMax b j) ≤ hi)
    {w : Fin p → ℝ} (hw : w ∈ boxDomain wMin wMax) :
    lo ≤ c + ∑ j : Fin p, a j * (g j + w j) ∧ c + ∑ j : Fin p, a j * (g j + w j) ≤ hi := by
  constructor
  · have h1 := affine_nonneg_of_boxVertices (c - lo) a g wMin wMax
      (fun b ↦ by linarith [(hvert b).1]) hw
    linarith
  · have h2 := affine_nonneg_of_boxVertices (hi - c) (fun j ↦ -a j) g wMin wMax
      (fun b ↦ by
        have hsum : ∑ j : Fin p, (-a j) * (g j + boxVertex wMin wMax b j) =
            -(∑ j : Fin p, a j * (g j + boxVertex wMin wMax b j)) := by
          simp [Finset.sum_neg_distrib]
        linarith [(hvert b).2]) hw
    have hsum' : ∑ j : Fin p, (-a j) * (g j + w j) = -(∑ j : Fin p, a j * (g j + w j)) := by
      simp [Finset.sum_neg_distrib]
    linarith

/-- One-dimensional specialization of Step 2(A)(i): for `p = 1`, checking the two endpoints `wMin`
and `wMax` suffices for any affine function `V(z) = c + a * z` with additive disturbance. -/
theorem affine_mem_Icc_of_endpoints_1d (c a g wMin wMax lo hi : ℝ)
    (hmin : lo ≤ c + a * (g + wMin) ∧ c + a * (g + wMin) ≤ hi)
    (hmax : lo ≤ c + a * (g + wMax) ∧ c + a * (g + wMax) ≤ hi)
    {w : ℝ} (hw : wMin ≤ w ∧ w ≤ wMax) :
    lo ≤ c + a * (g + w) ∧ c + a * (g + w) ≤ hi := by
  have h := affine_mem_Icc_of_boxVertices (p := 1) c lo hi (fun _ ↦ a) (fun _ ↦ g)
    (fun _ ↦ wMin) (fun _ ↦ wMax) (fun b ↦ by
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, boxVertex]
      cases b 0
      · simpa using hmin
      · simpa using hmax)
    (w := fun _ ↦ w) (fun _ ↦ hw)
  simpa using h

/-- **Formalization-Note counterexample 1 (Section 4, Step 2(A)(i), affine constant term)**:
For Example 3's degree-1 affine safety certificate `V(x) = -9 + (5/16) * x`, the homogeneous split
`V(g + w) = V(g) + V(w)` stated in lines 616–621 fails (it is off by `V(0) = -9`), whereas
evaluating `V(g + w)` at the endpoints `wMin` and `wMax` holds cleanly. -/
theorem step2Ai_affine_constant_counterexample :
    let V : ℝ → ℝ := fun x ↦ -9 + (5 / 16 : ℝ) * x
    V (0 + 1) ≠ V 0 + V 1 := by
  norm_num

/-- **Formalization-Note counterexample 2 (Section 4, Step 2(A)(i), multi-dimensional box)**:
In dimension `p = 2` on `[0, 1] × [0, 1]`, the linear function `V(w₁, w₂) = w₁ - w₂` vanishes at
both opposite corners `wMin = (0, 0)` and `wMax = (1, 1)` (hence lies in `[-1/2, 1/2]` at both),
yet takes value `1 ∉ [-1/2, 1/2]` at the interior vertex `(1, 0) ∈ [0, 1]²`. -/
theorem step2Ai_multidim_two_corners_counterexample :
    let V : (Fin 2 → ℝ) → ℝ := fun w ↦ w 0 - w 1
    let wMin : Fin 2 → ℝ := fun _ ↦ 0
    let wMax : Fin 2 → ℝ := fun _ ↦ 1
    let wBad : Fin 2 → ℝ := ![1, 0]
    wBad ∈ boxDomain wMin wMax ∧
    (-1 / 2 : ℝ) ≤ V wMin ∧ V wMin ≤ 1 / 2 ∧
    (-1 / 2 : ℝ) ≤ V wMax ∧ V wMax ≤ 1 / 2 ∧
    ¬ ((-1 / 2 : ℝ) ≤ V wBad ∧ V wBad ≤ 1 / 2) := by
  refine ⟨fun j ↦ ?_, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  fin_cases j <;> norm_num

/-- **Step 2(A)(ii) Soundness (Universal Lifting)**: Lifting the universal `∀ w ∈ 𝒲` clauses out of
the existential disjunction `∃ a q'` to hold uniformly over all transitions `(a, q')` yields a
sound (stronger) prenex sufficient condition for Definition 1(e)–(f). -/
theorem prenex_universal_lifting_sound {X U W Q P : Type*} [MeasurableSpace X] [MeasurableSpace U]
    [MeasurableSpace W] (S : SDS X U W) (π : X × Q → U) (A : LDBA Q (Set P))
    (L : AtomicLabeling X P) (Vsafe : X × Q → ℝ) (inv : Set (X × Q)) (εS MS βS : ℝ)
    (extra : Set P → Q → Prop) (x : X) (q : Q)
    (hAllInv : ∀ a q', A.Tr q a q' → ∀ w : W, (S.f x (π (x, q)) w, q') ∈ inv)
    (hAllDiff : ∀ a q', A.Tr q a q' → ∀ w : W,
      βS ≤ Vsafe (x, q) - Vsafe (S.f x (π (x, q)) w, q') ∧
      Vsafe (x, q) - Vsafe (S.f x (π (x, q)) w, q') ≤ βS + MS)
    (hEx : ∃ a q', A.Tr q a q' ∧ L.label x = a ∧
      (∫ w, Vsafe (S.f x (π (x, q)) w, q') ∂S.d) + εS ≤ Vsafe (x, q) ∧ extra a q') :
    ∃ a q', A.Tr q a q' ∧ SafetyCond S π L Vsafe inv εS MS βS x q a q' ∧ extra a q' := by
  obtain ⟨a, q', htr, hla, hdec, hex⟩ := hEx
  exact ⟨a, q', htr, safetyCond_iff.2 ⟨hla, hAllInv a q' htr, hdec, hAllDiff a q' htr⟩, hex⟩

end PrenexTransformations

/-! ## Piecewise-Polynomial SDS, Templates, and Theorem 2 (`thm:alg:soundness`) -/

section PolynomialSynthesis

/-- One polynomial dynamics branch `(guards, dyn)` in the piecewise-polynomial specification
(Section 4, equation `(eq:piecewisepolynomial)`). Each guard is written in the non-negative form
`g_i(x) ≥ 0` (equivalent to `-g_i(x) ≤ 0`). -/
structure PolyBranch (n m p : ℕ) where
  /-- Guard polynomials defining the active region `{x | ∀ g ∈ guards, 0 ≤ eval x g}`. -/
  guards : List (MvPolynomial (Fin n) ℝ)
  /-- Coordinate polynomials `f_k(x, u, w)` of the next state in `ℝ^n`. -/
  dyn : Fin n → MvPolynomial (Fin n ⊕ Fin m ⊕ Fin p) ℝ

/-- Evaluation of a dynamics polynomial at `(x, u, w)`. -/
def PolyBranch.evalDyn {n m p : ℕ} (b : PolyBranch n m p)
    (x : Fin n → ℝ) (u : Fin m → ℝ) (w : Fin p → ℝ) : Fin n → ℝ :=
  fun i ↦ MvPolynomial.eval (Sum.elim x (Sum.elim u w)) (b.dyn i)

theorem PolyBranch.evalDyn_apply {n m p : ℕ} (b : PolyBranch n m p)
    (x : Fin n → ℝ) (u : Fin m → ℝ) (w : Fin p → ℝ) (i : Fin n) :
    b.evalDyn x u w i = MvPolynomial.eval (Sum.elim x (Sum.elim u w)) (b.dyn i) := by rfl

/-- Substitution of a polynomial state-feedback controller `uPoly : Fin m → MvPolynomial (Fin n) ℝ`
into a dynamics branch `b`, producing a polynomial in `(x, w) : Fin n ⊕ Fin p`. -/
def PolyBranch.closedLoop {n m p : ℕ} (b : PolyBranch n m p)
    (uPoly : Fin m → MvPolynomial (Fin n) ℝ) : Fin n → MvPolynomial (Fin n ⊕ Fin p) ℝ :=
  fun i ↦ MvPolynomial.bind₁
    (Sum.elim (fun k : Fin n ↦ MvPolynomial.X (Sum.inl k))
      (Sum.elim (fun j : Fin m ↦ MvPolynomial.rename Sum.inl (uPoly j))
        (fun r : Fin p ↦ MvPolynomial.X (Sum.inr r))))
    (b.dyn i)

private theorem eval_bind₁_eq {σ τ : Type*} (f : σ → MvPolynomial τ ℝ) (v : τ → ℝ)
    (P : MvPolynomial σ ℝ) :
    MvPolynomial.eval v (MvPolynomial.bind₁ f P) =
      MvPolynomial.eval (fun i ↦ MvPolynomial.eval v (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem PolyBranch.eval_closedLoop {n m p : ℕ} (b : PolyBranch n m p)
    (uPoly : Fin m → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) (w : Fin p → ℝ) (i : Fin n) :
    MvPolynomial.eval (Sum.elim x w) (b.closedLoop uPoly i) =
      b.evalDyn x (fun j ↦ MvPolynomial.eval x (uPoly j)) w i := by
  unfold PolyBranch.closedLoop PolyBranch.evalDyn
  rw [eval_bind₁_eq]
  congr 2
  funext k
  cases k with
  | inl k => simp
  | inr k =>
    cases k with
    | inl j => simp [MvPolynomial.eval_rename]
    | inr r => simp

/-- Composition `P(f_b(x, π(x), w))` as a polynomial in `(x, w) : Fin n ⊕ Fin p`. -/
def composeNextPoly {n m p : ℕ} (P : MvPolynomial (Fin n) ℝ) (b : PolyBranch n m p)
    (uPoly : Fin m → MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n ⊕ Fin p) ℝ :=
  MvPolynomial.bind₁ (b.closedLoop uPoly) P

theorem eval_composeNextPoly {n m p : ℕ} (P : MvPolynomial (Fin n) ℝ) (b : PolyBranch n m p)
    (uPoly : Fin m → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) (w : Fin p → ℝ) :
    MvPolynomial.eval (Sum.elim x w) (composeNextPoly P b uPoly) =
      MvPolynomial.eval (b.evalDyn x (fun j ↦ MvPolynomial.eval x (uPoly j)) w) P := by
  unfold composeNextPoly
  rw [eval_bind₁_eq]
  congr 2
  funext i
  exact b.eval_closedLoop uPoly x w i

/-- A piecewise-polynomial SDS representation pairing an `SDS (Fin n → ℝ) (Fin m → ℝ) W` with
polynomial descriptions of `Init`, the disturbance domain `W`, and piecewise-polynomial dynamics
(Section 4, `eq:piecewisepolynomial`). -/
structure PolySDS (n m p : ℕ) (W : Type*) [MeasurableSpace W] where
  /-- Underlying Borel-measurable SDS. -/
  sds : SDS (Fin n → ℝ) (Fin m → ℝ) W
  /-- Coordinate embedding of the disturbance space `W` into `ℝ^p`. -/
  wVal : W → Fin p → ℝ
  measurable_wVal : Measurable wVal
  /-- Polynomials `g(w) ≥ 0` satisfied by every disturbance `w : W`. -/
  distPolys : List (MvPolynomial (Fin p) ℝ)
  distPolys_sound : ∀ (w : W), ∀ g ∈ distPolys, 0 ≤ MvPolynomial.eval (wVal w) g
  /-- Polynomials `g(x) ≥ 0` satisfied by every initial state `x ∈ Init`. -/
  initPolys : List (MvPolynomial (Fin n) ℝ)
  initPolys_sound : ∀ x ∈ sds.init, ∀ g ∈ initPolys, 0 ≤ MvPolynomial.eval x g
  /-- Finite list of piecewise-polynomial branches. -/
  branches : List (PolyBranch n m p)
  /-- Branch coverage: every state `x` falls in some branch whose guards hold and whose polynomial
  dynamics agree with `sds.f x u (wVal w)`. -/
  branches_cover : ∀ x : Fin n → ℝ, ∃ b ∈ branches,
    (∀ g ∈ b.guards, 0 ≤ MvPolynomial.eval x g) ∧
    (∀ (u : Fin m → ℝ) (w : W), sds.f x u w = b.evalDyn x u (wVal w))

/-- Polynomial atomic labeling where each atomic proposition `a ∈ P` is given by an
`MvPolynomial (Fin n) ℝ` (Section 4). -/
structure PolyAtomicLabeling (n : ℕ) (P : Type*) where
  /-- Polynomial defining each atomic proposition `p ∈ P` via `p ∈ L(x) ↔ 0 ≤ eval x (poly p)`. -/
  poly : P → MvPolynomial (Fin n) ℝ

/-- Underlying Borel-measurable `AtomicLabeling` induced by a `PolyAtomicLabeling`. -/
def PolyAtomicLabeling.toAtomicLabeling {n : ℕ} {P : Type*} (L : PolyAtomicLabeling n P) :
    AtomicLabeling (Fin n → ℝ) P where
  expr p x := MvPolynomial.eval x (L.poly p)
  measurable_expr p := (MvPolynomial.continuous_eval (p := L.poly p)).measurable

theorem PolyAtomicLabeling.toAtomicLabeling_expr {n : ℕ} {P : Type*} (L : PolyAtomicLabeling n P)
    (p : P) (x : Fin n → ℝ) :
    L.toAtomicLabeling.expr p x = MvPolynomial.eval x (L.poly p) := by rfl

/-- Step-1 polynomial certificate template `(V^safe, V^live, I)` of degree `≤ d` with `nI`
invariant polynomials per automaton state `q` and certificate constants (Section 4, Step 1). -/
structure PolyTemplate (n d nI : ℕ) (Q : Type*) where
  /-- Safety polynomial template `V^safe(·, q)` of degree `≤ d`. -/
  VsafePoly : Q → MvPolynomial (Fin n) ℝ
  VsafePoly_deg : ∀ q, (VsafePoly q).totalDegree ≤ d
  /-- Liveness polynomial template `V^live(·, q)` of degree `≤ d`. -/
  VlivePoly : Q → MvPolynomial (Fin n) ℝ
  VlivePoly_deg : ∀ q, (VlivePoly q).totalDegree ≤ d
  /-- Invariant polynomial templates `P_I^1(·, q), …, P_I^{nI}(·, q)` of degree `≤ d`. -/
  invPolys : Q → Fin nI → MvPolynomial (Fin n) ℝ
  invPolys_deg : ∀ q j, (invPolys q j).totalDegree ≤ d
  /-- Safety initial threshold `η^S ≤ 0`. -/
  ηS : ℝ
  /-- Safety one-step expected decrease `ε^S > 0`. -/
  εS : ℝ
  /-- Safety bounded-difference interval width `M^S > 0`. -/
  MS : ℝ
  /-- Safety bounded-difference lower shift `β^S ∈ ℝ`. -/
  βS : ℝ
  /-- Liveness one-step expected decrease `ε^L > 0`. -/
  εL : ℝ
  /-- Liveness bounded expected increase at accepting states `M^L > 0`. -/
  ML : ℝ
  ηS_nonpos : ηS ≤ 0
  εS_pos : 0 < εS
  MS_pos : 0 < MS
  εL_pos : 0 < εL
  ML_pos : 0 < ML

namespace PolyTemplate

variable {n d nI : ℕ} {Q : Type*}

/-- Evaluated safety function `V^safe : ℝ^n × Q → ℝ`. -/
def evalVsafe (T : PolyTemplate n d nI Q) (p : (Fin n → ℝ) × Q) : ℝ :=
  MvPolynomial.eval p.1 (T.VsafePoly p.2)

theorem evalVsafe_apply (T : PolyTemplate n d nI Q) (p : (Fin n → ℝ) × Q) :
    T.evalVsafe p = MvPolynomial.eval p.1 (T.VsafePoly p.2) := by rfl

/-- Evaluated liveness function `V^live : ℝ^n × Q → ℝ`. -/
def evalVlive (T : PolyTemplate n d nI Q) (p : (Fin n → ℝ) × Q) : ℝ :=
  MvPolynomial.eval p.1 (T.VlivePoly p.2)

theorem evalVlive_apply (T : PolyTemplate n d nI Q) (p : (Fin n → ℝ) × Q) :
    T.evalVlive p = MvPolynomial.eval p.1 (T.VlivePoly p.2) := by rfl

/-- Evaluated supporting invariant `I = {(x, q) | ∀ j, P_I^j(x, q) ≥ 0}`. -/
def evalInv (T : PolyTemplate n d nI Q) : Set ((Fin n → ℝ) × Q) :=
  {p | ∀ j : Fin nI, 0 ≤ MvPolynomial.eval p.1 (T.invPolys p.2 j)}

/-- List of invariant polynomials at automaton state `q`. -/
def invPolyList (T : PolyTemplate n d nI Q) (q : Q) : List (MvPolynomial (Fin n) ℝ) :=
  List.ofFn (T.invPolys q)

theorem invPolyList_eq (T : PolyTemplate n d nI Q) (q : Q) :
    T.invPolyList q = List.ofFn (T.invPolys q) := by rfl

theorem mem_evalInv_iff_forall_invPolyList (T : PolyTemplate n d nI Q) (x : Fin n → ℝ) (q : Q) :
    (x, q) ∈ T.evalInv ↔ ∀ g ∈ T.invPolyList q, 0 ≤ MvPolynomial.eval x g := by
  simp [evalInv, invPolyList]

theorem measurable_evalVsafe [MeasurableSpace Q] [DiscreteMeasurableSpace Q] [Countable Q]
    (T : PolyTemplate n d nI Q) : Measurable T.evalVsafe := by
  intro s hs
  have hEq : T.evalVsafe ⁻¹' s =
      ⋃ q : Q, {x : Fin n → ℝ | MvPolynomial.eval x (T.VsafePoly q) ∈ s} ×ˢ ({q} : Set Q) := by
    ext ⟨x, q⟩
    simp [evalVsafe]
  rw [hEq]
  exact MeasurableSet.iUnion fun q ↦
    (hs.preimage (MvPolynomial.continuous_eval (p := T.VsafePoly q)).measurable).prod
      MeasurableSet.of_discrete

theorem measurable_evalVlive [MeasurableSpace Q] [DiscreteMeasurableSpace Q] [Countable Q]
    (T : PolyTemplate n d nI Q) : Measurable T.evalVlive := by
  intro s hs
  have hEq : T.evalVlive ⁻¹' s =
      ⋃ q : Q, {x : Fin n → ℝ | MvPolynomial.eval x (T.VlivePoly q) ∈ s} ×ˢ ({q} : Set Q) := by
    ext ⟨x, q⟩
    simp [evalVlive]
  rw [hEq]
  exact MeasurableSet.iUnion fun q ↦
    (hs.preimage (MvPolynomial.continuous_eval (p := T.VlivePoly q)).measurable).prod
      MeasurableSet.of_discrete

theorem measurableSet_evalInv [MeasurableSpace Q] [DiscreteMeasurableSpace Q] [Countable Q]
    (T : PolyTemplate n d nI Q) : MeasurableSet T.evalInv := by
  have hEq : T.evalInv =
      ⋃ q : Q, (⋂ j : Fin nI, {x : Fin n → ℝ | 0 ≤ MvPolynomial.eval x (T.invPolys q j)}) ×ˢ
        ({q} : Set Q) := by
    ext ⟨x, q⟩
    simp [evalInv]
  rw [hEq]
  refine MeasurableSet.iUnion fun q ↦ (MeasurableSet.iInter fun j ↦ ?_).prod
    MeasurableSet.of_discrete
  exact measurableSet_le measurable_const
    (MvPolynomial.continuous_eval (p := T.invPolys q j)).measurable

/-- Certified probability lower bound `1 - exp(8 * η^S * ε^S / (M^S)²)` of the template. -/
def probBound (T : PolyTemplate n d nI Q) : ℝ :=
  1 - Real.exp (8 * T.ηS * T.εS / T.MS ^ 2)

theorem probBound_eq (T : PolyTemplate n d nI Q) :
    T.probBound = 1 - Real.exp (8 * T.ηS * T.εS / T.MS ^ 2) := by rfl

end PolyTemplate

/-- Step-1 polynomial controller template `π(·, q) : ℝ^n → ℝ^m` of degree `≤ d` (Section 4,
Step 1). Memoryless polynomial controllers correspond to `ctrlPoly q = πPoly` independent of `q`. -/
structure PolyControllerTemplate (n m d : ℕ) (Q : Type*) where
  /-- Coordinate polynomials for `π(x, q)` in `ℝ^m`. -/
  ctrlPoly : Q → Fin m → MvPolynomial (Fin n) ℝ
  ctrlPoly_deg : ∀ q j, (ctrlPoly q j).totalDegree ≤ d

/-- Evaluation of a polynomial controller template as a function `(Fin n → ℝ) × Q → Fin m → ℝ`. -/
def PolyControllerTemplate.eval {n m d : ℕ} {Q : Type*} (C : PolyControllerTemplate n m d Q)
    (p : (Fin n → ℝ) × Q) : Fin m → ℝ :=
  fun j ↦ MvPolynomial.eval p.1 (C.ctrlPoly p.2 j)

theorem PolyControllerTemplate.eval_apply {n m d : ℕ} {Q : Type*}
    (C : PolyControllerTemplate n m d Q) (p : (Fin n → ℝ) × Q) (j : Fin m) :
    C.eval p j = MvPolynomial.eval p.1 (C.ctrlPoly p.2 j) := by rfl

theorem PolyControllerTemplate.measurable_eval {n m d : ℕ} {Q : Type*}
    [MeasurableSpace Q] [DiscreteMeasurableSpace Q] [Countable Q]
    (C : PolyControllerTemplate n m d Q) : Measurable C.eval := by
  intro s hs
  have hEq : C.eval ⁻¹' s =
      ⋃ q : Q, {x : Fin n → ℝ | (fun j ↦ MvPolynomial.eval x (C.ctrlPoly q j)) ∈ s} ×ˢ
        ({q} : Set Q) := by
    ext ⟨x, q⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_ofPred_eq,
      Set.mem_singleton_iff, exists_eq_right']
    rfl
  rw [hEq]
  refine MeasurableSet.iUnion fun q ↦ (hs.preimage ?_).prod MeasurableSet.of_discrete
  exact measurable_pi_iff.2 fun j ↦ (MvPolynomial.continuous_eval (p := C.ctrlPoly q j)).measurable

/-- Lift a polynomial in `x : Fin n` into `(x, w) : Fin n ⊕ Fin p`. -/
def liftStatePoly {n p : ℕ} (P : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n ⊕ Fin p) ℝ :=
  MvPolynomial.rename Sum.inl P

theorem eval_liftStatePoly {n p : ℕ} (P : MvPolynomial (Fin n) ℝ) (v : Fin n ⊕ Fin p → ℝ) :
    MvPolynomial.eval v (liftStatePoly P) = MvPolynomial.eval (v ∘ Sum.inl) P := by
  simp [liftStatePoly, MvPolynomial.eval_rename]

/-- Lift a polynomial in `w : Fin p` into `(x, w) : Fin n ⊕ Fin p`. -/
def liftDistPoly {n p : ℕ} (P : MvPolynomial (Fin p) ℝ) : MvPolynomial (Fin n ⊕ Fin p) ℝ :=
  MvPolynomial.rename Sum.inr P

theorem eval_liftDistPoly {n p : ℕ} (P : MvPolynomial (Fin p) ℝ) (v : Fin n ⊕ Fin p → ℝ) :
    MvPolynomial.eval v (liftDistPoly P) = MvPolynomial.eval (v ∘ Sum.inr) P := by
  simp [liftDistPoly, MvPolynomial.eval_rename]

/-- One Putinar-certified transition cell `(b, a, q', cellPolys)` for Step 2–3 of Section 4:
when `x` satisfies `invPolyList q`, `V^safe(x, q) ≤ 0`, branch `b`'s guards, and `cellPolys`
(encoding `L(x) = a` and any additional semi-algebraic cell split), all clauses of Definition 1(e)
or (f) are witnessed by genuine `PutinarEntailmentCert`s over `MvPolynomial`. -/
structure CertifiedTransitionCell {n m p d nI : ℕ} {W Q P : Type*} [MeasurableSpace W]
    (PS : PolySDS n m p W) (A : LDBA Q (Set P)) (L : PolyAtomicLabeling n P)
    (T : PolyTemplate n d nI Q) (C : PolyControllerTemplate n m d Q) (q : Q) where
  /-- Active piecewise-polynomial dynamics branch. -/
  branch : PolyBranch n m p
  branch_mem : branch ∈ PS.branches
  /-- Atomic letter `a ∈ 2^P` matched by this cell. -/
  letter : Set P
  /-- LDBA successor state `q' ∈ Δ(q, a)`. -/
  nextState : Q
  valid_tr : A.Tr q letter nextState
  /-- Non-strict cell guard polynomials `h(x) ≥ 0` (e.g., encoding `p ∈ L(x)`). -/
  cellGuards : List (MvPolynomial (Fin n) ℝ)
  /-- Strict cell guard polynomials `s(x) > 0` (e.g., encoding negated atomic propositions
  `p ∉ L(x)` via `-exp_p(x) > 0`). -/
  strictGuards : List (MvPolynomial (Fin n) ℝ)
  /-- Soundness of cell guards for the atomic letter:
  `∀ x, (∀ h ∈ cellGuards, h(x) ≥ 0) → (∀ s ∈ strictGuards, s(x) > 0) → L(x) = a`. -/
  cellGuards_label : ∀ x : Fin n → ℝ,
    (∀ h ∈ cellGuards, 0 ≤ MvPolynomial.eval x h) →
    (∀ s ∈ strictGuards, 0 < MvPolynomial.eval x s) →
    L.toAtomicLabeling.label x = letter
  /-- Finite-moment hypothesis for `V^safe(f_b(x, π(x, q), w), q')`. -/
  moments_safe : HasFiniteMoments PS.sds.d PS.wVal
    (composeNextPoly (T.VsafePoly nextState) branch (C.ctrlPoly q)).totalDegree
  /-- Finite-moment hypothesis for `V^live(f_b(x, π(x, q), w), q')`. -/
  moments_live : HasFiniteMoments PS.sds.d PS.wVal
    (composeNextPoly (T.VlivePoly nextState) branch (C.ctrlPoly q)).totalDegree
  /-- Putinar certificates for one-step invariance `(f_b(x, π(x, q), w), q') ∈ I`
  (Condition S3+). -/
  cert_inv : ∀ j : Fin nI, PutinarEntailmentCert
    ((T.invPolyList q ++ [-T.VsafePoly q] ++ branch.guards ++ cellGuards ++
      strictGuards).map liftStatePoly ++ PS.distPolys.map liftDistPoly)
    (composeNextPoly (T.invPolys nextState j) branch (C.ctrlPoly q))
  /-- Putinar certificate for strict expected decrease of `V^safe` using the moment-projected
  polynomial `projectExpectedPoly` (Condition S3+). -/
  cert_safe_dec : PutinarEntailmentCert
    (T.invPolyList q ++ [-T.VsafePoly q] ++ branch.guards ++ cellGuards ++ strictGuards)
    (T.VsafePoly q - projectExpectedPoly PS.sds.d PS.wVal
      (composeNextPoly (T.VsafePoly nextState) branch (C.ctrlPoly q)) - MvPolynomial.C T.εS)
  /-- Putinar certificate for lower bounded difference `β^S ≤ V^safe(x, q) - V^safe(next, q')`
  (Condition S3+). -/
  cert_safe_diff_lo : PutinarEntailmentCert
    ((T.invPolyList q ++ [-T.VsafePoly q] ++ branch.guards ++ cellGuards ++
      strictGuards).map liftStatePoly ++ PS.distPolys.map liftDistPoly)
    (liftStatePoly (T.VsafePoly q) -
      composeNextPoly (T.VsafePoly nextState) branch (C.ctrlPoly q) - MvPolynomial.C T.βS)
  /-- Putinar certificate for upper bounded difference `V^safe(x, q) - V^safe(next, q') ≤ β^S + M^S`
  (Condition S3+). -/
  cert_safe_diff_hi : PutinarEntailmentCert
    ((T.invPolyList q ++ [-T.VsafePoly q] ++ branch.guards ++ cellGuards ++
      strictGuards).map liftStatePoly ++ PS.distPolys.map liftDistPoly)
    (MvPolynomial.C (T.βS + T.MS) -
      (liftStatePoly (T.VsafePoly q) -
        composeNextPoly (T.VsafePoly nextState) branch (C.ctrlPoly q)))
  /-- Putinar certificate for `V^live` expected decrease (L2) when `q ∉ A.accept`. -/
  cert_live_nonacc : q ∉ A.accept → PutinarEntailmentCert
    (T.invPolyList q ++ [-T.VsafePoly q] ++ branch.guards ++ cellGuards ++ strictGuards)
    (T.VlivePoly q - projectExpectedPoly PS.sds.d PS.wVal
      (composeNextPoly (T.VlivePoly nextState) branch (C.ctrlPoly q)) - MvPolynomial.C T.εL)
  /-- Putinar certificate for `V^live` bounded expected increase (L3+) when `q ∈ A.accept`. -/
  cert_live_acc : q ∈ A.accept → PutinarEntailmentCert
    (T.invPolyList q ++ [-T.VsafePoly q] ++ branch.guards ++ cellGuards ++ strictGuards)
    (T.VlivePoly q + MvPolynomial.C T.ML - projectExpectedPoly PS.sds.d PS.wVal
      (composeNextPoly (T.VlivePoly nextState) branch (C.ctrlPoly q)))

/-- A complete Putinar/PolyQEnt-certified solution to the Step-2/Step-3 quantified polynomial
entailment system `(eq:b)` of Section 4 for template `T` and controller template `C`. -/
structure PolyQEntSolution {n m p d nI : ℕ} {W Q P : Type*} [MeasurableSpace W]
    (PS : PolySDS n m p W) (A : LDBA Q (Set P)) (L : PolyAtomicLabeling n P)
    (T : PolyTemplate n d nI Q) (C : PolyControllerTemplate n m d Q) where
  /-- Condition (a): Putinar certificates for `Init × {q_init} ⊆ I`. -/
  cert_init_inv : ∀ j : Fin nI, PutinarEntailmentCert PS.initPolys (T.invPolys A.qInit j)
  /-- Condition (b) (S1): Putinar certificate for `∀ x ∈ Init, V^safe(x, q_init) ≤ η^S`. -/
  cert_init_safe : PutinarEntailmentCert PS.initPolys (MvPolynomial.C T.ηS - T.VsafePoly A.qInit)
  /-- Condition (c) (S2): Putinar certificates for `V^safe(x, q) ≥ 0` on `I_q` for rejecting `q`. -/
  cert_reject_safe : ∀ q ∈ A.rejectStates,
    PutinarEntailmentCert (T.invPolyList q) (T.VsafePoly q)
  /-- Condition (d) (L1): Putinar certificates for `V^live(x, q) ≥ 0` on `I_q`. -/
  cert_live_nonneg : ∀ q : Q, PutinarEntailmentCert (T.invPolyList q) (T.VlivePoly q)
  /-- Conditions (e) and (f): certified transition cells for each non-rejecting `q`. -/
  cells : (q : Q) → List (CertifiedTransitionCell PS A L T C q)
  /-- Cell coverage: every `(x, q) ∈ I ∩ {V^safe ≤ 0}` with `q ∉ Q_reject` matches an active cell
  whose branch reproduces `PS.sds.f`. -/
  cells_cover : ∀ (q : Q), q ∉ A.rejectStates → ∀ (x : Fin n → ℝ),
    (x, q) ∈ T.evalInv → T.evalVsafe (x, q) ≤ 0 →
    ∃ cell ∈ cells q,
      (∀ g ∈ cell.branch.guards, 0 ≤ MvPolynomial.eval x g) ∧
      (∀ h ∈ cell.cellGuards, 0 ≤ MvPolynomial.eval x h) ∧
      (∀ s ∈ cell.strictGuards, 0 < MvPolynomial.eval x s) ∧
      (∀ w : W, PS.sds.f x (C.eval (x, q)) w = cell.branch.evalDyn x (C.eval (x, q)) (PS.wVal w))

/-- Any `PolyQEntSolution` extracts a genuine `FiniteMemoryLDBSMCertificate` satisfying all
conditions (a)–(f) of Definition 1 (`def:certificate`). -/
def PolyQEntSolution.toCertificate {n m p d nI : ℕ} {W Q P : Type*} [MeasurableSpace W]
    [MeasurableSpace Q] [DiscreteMeasurableSpace Q] [Countable Q]
    {PS : PolySDS n m p W} {A : LDBA Q (Set P)} {L : PolyAtomicLabeling n P}
    {T : PolyTemplate n d nI Q} {C : PolyControllerTemplate n m d Q}
    (sol : PolyQEntSolution PS A L T C) :
    FiniteMemoryLDBSMCertificate PS.sds C.eval A L.toAtomicLabeling where
  Vsafe := T.evalVsafe
  Vlive := T.evalVlive
  inv := T.evalInv
  measurable_Vsafe := T.measurable_evalVsafe
  measurable_Vlive := T.measurable_evalVlive
  measurableSet_inv := T.measurableSet_evalInv
  ηS := T.ηS
  εS := T.εS
  MS := T.MS
  βS := T.βS
  εL := T.εL
  ML := T.ML
  ηS_nonpos := T.ηS_nonpos
  εS_pos := T.εS_pos
  MS_pos := T.MS_pos
  εL_pos := T.εL_pos
  ML_pos := T.ML_pos
  init_inv := fun x hx j ↦ (sol.cert_init_inv j).eval_nonneg x (PS.initPolys_sound x hx)
  init_safe := fun x hx ↦ by
    have h := sol.cert_init_safe.eval_nonneg x (PS.initPolys_sound x hx)
    simp only [map_sub, MvPolynomial.eval_C] at h
    exact sub_nonneg.1 h
  reject_safe := fun x q hxI hq ↦
    (sol.cert_reject_safe q hq).eval_nonneg x ((T.mem_evalInv_iff_forall_invPolyList x q).1 hxI)
  live_nonneg := fun ⟨x, q⟩ hxI ↦
    (sol.cert_live_nonneg q).eval_nonneg x ((T.mem_evalInv_iff_forall_invPolyList x q).1 hxI)
  cond_nonacc := by
    intro x q hxI hna hnr hVs
    obtain ⟨cell, _, hbguards, hcguards, hsguards, hdyn⟩ := sol.cells_cover q hnr x hxI hVs
    have hXhyps : ∀ g ∈ (T.invPolyList q ++ [-T.VsafePoly q] ++ cell.branch.guards ++
        cell.cellGuards ++ cell.strictGuards), 0 ≤ MvPolynomial.eval x g := by
      intro g hg
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with ((((hinv | rfl) | hbg) | hcg) | hsg)
      · exact (T.mem_evalInv_iff_forall_invPolyList x q).1 hxI g hinv
      · simp only [map_neg]
        change MvPolynomial.eval x (T.VsafePoly q) ≤ 0 at hVs
        linarith
      · exact hbguards g hbg
      · exact hcguards g hcg
      · exact (hsguards g hsg).le
    have hXWhyps : ∀ (w : W), ∀ g ∈
        ((T.invPolyList q ++ [-T.VsafePoly q] ++ cell.branch.guards ++
          cell.cellGuards ++ cell.strictGuards).map liftStatePoly ++
          PS.distPolys.map liftDistPoly),
        0 ≤ MvPolynomial.eval (Sum.elim x (PS.wVal w)) g := by
      intro w g hg
      rw [List.mem_append] at hg
      rcases hg with hL | hR
      · rcases List.mem_map.1 hL with ⟨g₀, hg₀, rfl⟩
        simpa [liftStatePoly, MvPolynomial.eval_rename] using hXhyps g₀ hg₀
      · rcases List.mem_map.1 hR with ⟨g₀, hg₀, rfl⟩
        simpa [liftDistPoly, MvPolynomial.eval_rename] using PS.distPolys_sound w g₀ hg₀
    have hNextVsafe : ∀ w : W,
        T.evalVsafe (PS.sds.f x (C.eval (x, q)) w, cell.nextState) =
          MvPolynomial.eval (Sum.elim x (PS.wVal w))
            (composeNextPoly (T.VsafePoly cell.nextState) cell.branch (C.ctrlPoly q)) := by
      intro w
      rw [hdyn w, PolyTemplate.evalVsafe, eval_composeNextPoly]
      rfl
    have hNextVlive : ∀ w : W,
        T.evalVlive (PS.sds.f x (C.eval (x, q)) w, cell.nextState) =
          MvPolynomial.eval (Sum.elim x (PS.wVal w))
            (composeNextPoly (T.VlivePoly cell.nextState) cell.branch (C.ctrlPoly q)) := by
      intro w
      rw [hdyn w, PolyTemplate.evalVlive, eval_composeNextPoly]
      rfl
    refine ⟨cell.letter, cell.nextState, cell.valid_tr, safetyCond_iff.2 ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · exact cell.cellGuards_label x hcguards hsguards
    · intro w j
      have h := (cell.cert_inv j).eval_nonneg (Sum.elim x (PS.wVal w)) (hXWhyps w)
      rw [eval_composeNextPoly] at h
      rw [hdyn w]
      exact h
    · simp_rw [hNextVsafe]
      rw [integral_mvPolynomial_eval_elim cell.moments_safe x]
      have h := cell.cert_safe_dec.eval_nonneg x hXhyps
      simp only [map_sub, MvPolynomial.eval_C] at h
      change _ + T.εS ≤ MvPolynomial.eval x (T.VsafePoly q)
      linarith
    · intro w
      rw [hNextVsafe w]
      have hlo := cell.cert_safe_diff_lo.eval_nonneg (Sum.elim x (PS.wVal w)) (hXWhyps w)
      have hhi := cell.cert_safe_diff_hi.eval_nonneg (Sum.elim x (PS.wVal w)) (hXWhyps w)
      simp only [map_sub, MvPolynomial.eval_C, liftStatePoly, MvPolynomial.eval_rename,
        Function.comp_def, Sum.elim_inl] at hlo hhi
      change T.βS ≤ MvPolynomial.eval x (T.VsafePoly q) - _ ∧
        MvPolynomial.eval x (T.VsafePoly q) - _ ≤ T.βS + T.MS
      exact ⟨by linarith, by linarith⟩
    · simp_rw [hNextVlive]
      exact integrable_mvPolynomial_eval_elim cell.moments_live x
    · simp_rw [hNextVlive]
      rw [integral_mvPolynomial_eval_elim cell.moments_live x]
      have h := (cell.cert_live_nonacc hna).eval_nonneg x hXhyps
      simp only [map_sub, MvPolynomial.eval_C] at h
      change _ + T.εL ≤ MvPolynomial.eval x (T.VlivePoly q)
      linarith
  cond_acc := by
    intro x q hxI ha hVs
    have hnr : q ∉ A.rejectStates := Set.disjoint_left.1 A.disjoint_accept_rejectStates ha
    obtain ⟨cell, _, hbguards, hcguards, hsguards, hdyn⟩ := sol.cells_cover q hnr x hxI hVs
    have hXhyps : ∀ g ∈ (T.invPolyList q ++ [-T.VsafePoly q] ++ cell.branch.guards ++
        cell.cellGuards ++ cell.strictGuards), 0 ≤ MvPolynomial.eval x g := by
      intro g hg
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with ((((hinv | rfl) | hbg) | hcg) | hsg)
      · exact (T.mem_evalInv_iff_forall_invPolyList x q).1 hxI g hinv
      · simp only [map_neg]
        change MvPolynomial.eval x (T.VsafePoly q) ≤ 0 at hVs
        linarith
      · exact hbguards g hbg
      · exact hcguards g hcg
      · exact (hsguards g hsg).le
    have hXWhyps : ∀ (w : W), ∀ g ∈
        ((T.invPolyList q ++ [-T.VsafePoly q] ++ cell.branch.guards ++
          cell.cellGuards ++ cell.strictGuards).map liftStatePoly ++
          PS.distPolys.map liftDistPoly),
        0 ≤ MvPolynomial.eval (Sum.elim x (PS.wVal w)) g := by
      intro w g hg
      rw [List.mem_append] at hg
      rcases hg with hL | hR
      · rcases List.mem_map.1 hL with ⟨g₀, hg₀, rfl⟩
        simpa [liftStatePoly, MvPolynomial.eval_rename] using hXhyps g₀ hg₀
      · rcases List.mem_map.1 hR with ⟨g₀, hg₀, rfl⟩
        simpa [liftDistPoly, MvPolynomial.eval_rename] using PS.distPolys_sound w g₀ hg₀
    have hNextVsafe : ∀ w : W,
        T.evalVsafe (PS.sds.f x (C.eval (x, q)) w, cell.nextState) =
          MvPolynomial.eval (Sum.elim x (PS.wVal w))
            (composeNextPoly (T.VsafePoly cell.nextState) cell.branch (C.ctrlPoly q)) := by
      intro w
      rw [hdyn w, PolyTemplate.evalVsafe, eval_composeNextPoly]
      rfl
    have hNextVlive : ∀ w : W,
        T.evalVlive (PS.sds.f x (C.eval (x, q)) w, cell.nextState) =
          MvPolynomial.eval (Sum.elim x (PS.wVal w))
            (composeNextPoly (T.VlivePoly cell.nextState) cell.branch (C.ctrlPoly q)) := by
      intro w
      rw [hdyn w, PolyTemplate.evalVlive, eval_composeNextPoly]
      rfl
    refine ⟨cell.letter, cell.nextState, cell.valid_tr, safetyCond_iff.2 ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · exact cell.cellGuards_label x hcguards hsguards
    · intro w j
      have h := (cell.cert_inv j).eval_nonneg (Sum.elim x (PS.wVal w)) (hXWhyps w)
      rw [eval_composeNextPoly] at h
      rw [hdyn w]
      exact h
    · simp_rw [hNextVsafe]
      rw [integral_mvPolynomial_eval_elim cell.moments_safe x]
      have h := cell.cert_safe_dec.eval_nonneg x hXhyps
      simp only [map_sub, MvPolynomial.eval_C] at h
      change _ + T.εS ≤ MvPolynomial.eval x (T.VsafePoly q)
      linarith
    · intro w
      rw [hNextVsafe w]
      have hlo := cell.cert_safe_diff_lo.eval_nonneg (Sum.elim x (PS.wVal w)) (hXWhyps w)
      have hhi := cell.cert_safe_diff_hi.eval_nonneg (Sum.elim x (PS.wVal w)) (hXWhyps w)
      simp only [map_sub, MvPolynomial.eval_C, liftStatePoly, MvPolynomial.eval_rename,
        Function.comp_def, Sum.elim_inl] at hlo hhi
      change T.βS ≤ MvPolynomial.eval x (T.VsafePoly q) - _ ∧
        MvPolynomial.eval x (T.VsafePoly q) - _ ≤ T.βS + T.MS
      exact ⟨by linarith, by linarith⟩
    · simp_rw [hNextVlive]
      exact integrable_mvPolynomial_eval_elim cell.moments_live x
    · simp_rw [hNextVlive]
      rw [integral_mvPolynomial_eval_elim cell.moments_live x]
      have h := (cell.cert_live_acc ha).eval_nonneg x hXhyps
      simp only [map_sub, map_add, MvPolynomial.eval_C] at h
      change _ ≤ MvPolynomial.eval x (T.VlivePoly q) + T.ML
      linarith

/-- Helper constructing a memoryless `PolyControllerTemplate` from a given polynomial controller
`πPoly : Fin m → MvPolynomial (Fin n) ℝ` (used in the verification algorithm). -/
def PolyControllerTemplate.ofMemoryless {n m d : ℕ} {Q : Type*}
    (πPoly : Fin m → MvPolynomial (Fin n) ℝ) (hdeg : ∀ j, (πPoly j).totalDegree ≤ d) :
    PolyControllerTemplate n m d Q where
  ctrlPoly _ := πPoly
  ctrlPoly_deg _ := hdeg

theorem PolyControllerTemplate.ofMemoryless_ctrlPoly {n m d : ℕ} {Q : Type*}
    (πPoly : Fin m → MvPolynomial (Fin n) ℝ) (hdeg : ∀ j, (πPoly j).totalDegree ≤ d) (q : Q) :
    (PolyControllerTemplate.ofMemoryless πPoly hdeg).ctrlPoly q = πPoly := by rfl

/-- **Theorem 2, Part 1 (`thm:alg:soundness` — Verification Algorithm Soundness)**:
Suppose that the verification algorithm returns a Putinar-certified polynomial template `T`
(together with its Positivstellensatz solution `sol`) for a piecewise-polynomial SDS `PS`, a given
polynomial controller `πPoly`, an LDBA `A` accepting specification `φ`, and probability threshold
`p ≤ T.probBound`. Then:
1. `(T.evalVsafe, T.evalVlive, T.evalInv)` is a valid LDBSM certificate as in Definition 1, and
2. for every initial state `x₀ ∈ PS.sds.init`, the SDS under controller `π` satisfies `φ` with
   probability at least `p`: `ℙ^{𝒮, π}_{x₀}[φ] ≥ p`. -/
theorem verification_algorithm_soundness {n m p d nI : ℕ} {W Q P : Type*} [MeasurableSpace W]
    [MeasurableSpace Q] [DiscreteMeasurableSpace Q] [Finite Q] [Finite P]
    (PS : PolySDS n m p W) (A : LDBA Q (Set P)) (L : PolyAtomicLabeling n P)
    (φ : Spec (Fin n → ℝ)) (hAcc : A.AcceptsSpec L.toAtomicLabeling φ)
    (πPoly : Fin m → MvPolynomial (Fin n) ℝ) (hπDeg : ∀ j, (πPoly j).totalDegree ≤ d)
    (T : PolyTemplate n d nI Q)
    (sol : PolyQEntSolution PS A L T (PolyControllerTemplate.ofMemoryless πPoly hπDeg))
    {prob : ℝ} (hprob : prob ≤ T.probBound) :
    let π : (Fin n → ℝ) → (Fin m → ℝ) := fun x j ↦ MvPolynomial.eval x (πPoly j)
    Nonempty (LDBSMCertificate PS.sds π A L.toAtomicLabeling) ∧
    ∀ x₀ ∈ PS.sds.init, ENNReal.ofReal prob ≤ PS.sds.pathMeasure π x₀ φ := by
  intro π
  have hπMeas : Measurable π :=
    measurable_pi_iff.2 fun j ↦ (MvPolynomial.continuous_eval (p := πPoly j)).measurable
  let V : LDBSMCertificate PS.sds π A L.toAtomicLabeling := sol.toCertificate
  refine ⟨⟨V⟩, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨πProd, _, hbound⟩ := ldbsm_soundness PS.sds hπMeas A L.toAtomicLabeling φ hAcc V hprob
  exact (hbound x₀ hx₀).1.trans (hbound x₀ hx₀).2

/-- **Theorem 2, Part 2 (`thm:alg:soundness` — Control Algorithm Soundness)**:
Suppose that the control algorithm returns a Putinar-certified polynomial template `T` and a
polynomial controller template `C` (together with Positivstellensatz solution `sol`) for a
piecewise-polynomial SDS `PS`, an LDBA `A` accepting specification `φ`, and probability threshold
`p ≤ T.probBound`. Then:
1. `(T.evalVsafe, T.evalVlive, T.evalInv)` is a valid LDBSM certificate for the synthesized
   controller `C.eval` as in Definition 1, and
2. there exists a Borel-measurable product controller `πProd` extending `C.eval` such that for
   every initial state `x₀ ∈ PS.sds.init`, the controlled SDS satisfies `φ` with probability at
   least `p` (and if `C` is memoryless, `ℙ^{𝒮, π}_{x₀}[φ] ≥ p`). -/
theorem control_algorithm_soundness {n m p d nI : ℕ} {W Q P : Type*} [MeasurableSpace W]
    [MeasurableSpace Q] [DiscreteMeasurableSpace Q] [Finite Q] [Finite P]
    (PS : PolySDS n m p W) (A : LDBA Q (Set P)) (L : PolyAtomicLabeling n P)
    (φ : Spec (Fin n → ℝ)) (hAcc : A.AcceptsSpec L.toAtomicLabeling φ)
    (T : PolyTemplate n d nI Q) (C : PolyControllerTemplate n m d Q)
    (sol : PolyQEntSolution PS A L T C)
    {prob : ℝ} (hprob : prob ≤ T.probBound) :
    Nonempty (FiniteMemoryLDBSMCertificate PS.sds C.eval A L.toAtomicLabeling) ∧
    ∃ πProd : ProductController PS.sds A L.toAtomicLabeling,
      πProd.sysCtrl = C.eval ∧
      ∀ x₀ ∈ PS.sds.init,
        ENNReal.ofReal prob ≤ finiteMemoryPathMeasure PS.sds A L.toAtomicLabeling πProd x₀ φ := by
  let V : FiniteMemoryLDBSMCertificate PS.sds C.eval A L.toAtomicLabeling := sol.toCertificate
  refine ⟨⟨V⟩, ?_⟩
  have hprob' : prob ≤ V.probBound := by
    rw [FiniteMemoryLDBSMCertificate.probBound_eq]
    exact hprob
  obtain ⟨πProd, hsys, hbound⟩ :=
    ldbsm_soundness_finiteMemory PS.sds C.measurable_eval A L.toAtomicLabeling φ hAcc V hprob'
  exact ⟨πProd, hsys, fun x₀ hx₀ ↦ (hbound x₀ hx₀).1.trans (hbound x₀ hx₀).2⟩

end PolynomialSynthesis

end Papers.arxiv_2505_18833

end
