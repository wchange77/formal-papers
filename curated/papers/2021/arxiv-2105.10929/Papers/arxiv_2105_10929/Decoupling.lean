module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin K Tapley, "On the preservation of
   second integrals by Runge-Kutta methods", arXiv:2105.10929, https://arxiv.org/abs/2105.10929.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_10929.Defs

/-!
# Decoupling ODEs with Affine Higher-Integral Subsystems and Algorithm 1

This module formalizes Subsection 4.1 of Tapley (`arXiv:2105.10929v1`) under standard Lean axioms:
the counterexample and sharp range-invariance repair for the ODE decoupling theorem
(``), the constructive linear-algebraic decoupling step of Algorithm 1
(``), a sharpness counterexample demonstrating necessity of the affine hypothesis in
Algorithm 1, and unconditional non-vacuity witnesses for both main decoupling theorems.

## Main declarations

- `Papers.arxiv_2105_10929.genOdeCounterexample_not_decouplable`:
  counterexample to the literal formulation of Theorem 4 (``) without the
  `A`-invariance hypothesis on the column span of `V`.
- `Papers.arxiv_2105_10929.decouple_ode_of_range_invariant`:
  sharp repaired range-invariant version of Theorem 4 (``).
- `Papers.arxiv_2105_10929.algorithm1_decouple_step`:
  constructive lower-triangular decoupling step of Algorithm 1 (``).
- `Papers.arxiv_2105_10929.algorithm1_requires_affine_constraint`:
  planar sharpness counterexample proving that the affine directional-derivative hypothesis in
  Algorithm 1 cannot be dropped.
- `Papers.arxiv_2105_10929.decouple_ode_of_range_invariant_nonvacuous`,
  `Papers.arxiv_2105_10929.algorithm1_decouple_step_nonvacuous`:
  unconditional non-degenerate witnesses jointly satisfying all hypotheses of
  `decouple_ode_of_range_invariant` and `algorithm1_decouple_step`.

## Source correspondence

- `AffineDPs.tex` (Subsection 4.1, `arXiv:2105.10929v1`):
  - `` (lines 770–796):
    `Papers.arxiv_2105_10929.genOdeCounterexample_not_decouplable`,
    `Papers.arxiv_2105_10929.decouple_ode_of_range_invariant`,
    `Papers.arxiv_2105_10929.decouple_ode_of_range_invariant_nonvacuous`.
  - `` (lines 826–850):
    `Papers.arxiv_2105_10929.algorithm1_decouple_step`,
    `Papers.arxiv_2105_10929.algorithm1_requires_affine_constraint`,
    `Papers.arxiv_2105_10929.algorithm1_decouple_step_nonvacuous`.

## Formalization Notes

- `AffineDPs.tex`, Subsection 4.1, Theorem 4 (``,
  lines 770–796) omits the invariance hypothesis that `A` preserves the column span of `V`
  (`∀ j, A *ᵥ V.col j ∈ Submodule.span ℝ (Set.range V.col)`), claiming `Q A x = L Q x` whenever
  `V` has rank `n - m` and `vᵢ ∈ ker Q`. For `n = 2, m = 1, k = 1` with `A = [[0, 1], [0, 0]]`,
  `v₁ = (0, 1)ᵀ`, and `b₁(x) = x₂²`, `genOdeCounterexample_not_decouplable` proves no nonzero
  `Q` and `L` satisfy `Q f(x) = L (Q x)`. Adding `A`-invariance of `colSpan V` yields the
  repaired theorem `decouple_ode_of_range_invariant`.
-/

public section

namespace Papers.arxiv_2105_10929

open scoped Matrix

/-! ### Decoupling ODEs with Affine Higher-Integral Subsystems and Algorithm 1 -/

section DecouplingAndAlgorithm1

/-- **Counterexample to Unqualified Theorem 4 (``)**:
for `n = 2, m = 1, k = 1`, `A = !![0, 1; 0, 0]`, `V = !![0; 1]` (which has rank `2 - 1 = 1`), and
`b₁(x) = x₂²`, the ODE `dx/dt = A x + b₁(x) v₁ = (x₂, x₂²)ᵀ` admits **no** nonzero row vector
`Q : Matrix (Fin 1) (Fin 2) ℝ` and scalar matrix `L : Matrix (Fin 1) (Fin 1) ℝ` satisfying
`Q *ᵥ f(x) = L *ᵥ (Q *ᵥ x)` for all `x : Fin 2 → ℝ`.
This demonstrates that Theorem 4 (``) requires the `A`-invariance hypothesis
`A (colSpan V) ⊆ colSpan V` (equivalently `Q A V = 0`). -/
theorem genOdeCounterexample_not_decouplable :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), 1; 0, 0]
    let V : Matrix (Fin 2) (Fin 1) ℝ := !![(0 : ℝ); 1]
    let b : Fin 1 → (Fin 2 → ℝ) → ℝ := fun _ x ↦ (x 1) ^ 2
    let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ A *ᵥ x + ∑ i : Fin 1, b i x • V.col i
    V.rank = 2 - 1 ∧
      ¬ ∃ (Q : Matrix (Fin 1) (Fin 2) ℝ) (L : Matrix (Fin 1) (Fin 1) ℝ),
        Q ≠ 0 ∧ ∀ x : Fin 2 → ℝ, Q *ᵥ f x = L *ᵥ (Q *ᵥ x) := by
  intro A V b f
  refine ⟨?_, ?_⟩
  · have hli : LinearIndependent ℝ V.col := by
      rw [Fintype.linearIndependent_iff]; intro g hg i; fin_cases i
      simpa [V] using congrFun hg 1
    rw [Matrix.rank, Matrix.range_mulVecLin V, finrank_span_eq_card hli, Fintype.card_fin]
  · rintro ⟨Q, L, hQ_ne, hdec⟩
    have hVcol : V.col 0 = ![0, 1] := by ext i; fin_cases i <;> simp [V]
    have heq : ∀ x₀ x₁ : ℝ,
        Q 0 0 * x₁ + Q 0 1 * x₁ ^ 2 = L 0 0 * (Q 0 0 * x₀ + Q 0 1 * x₁) := fun x₀ x₁ ↦ by
      simpa [f, A, hVcol, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrFun (hdec ![x₀, x₁]) 0
    have h10 := heq 1 0
    have h01 := heq 0 1
    have h0m1 := heq 0 (-1)
    simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, mul_one] at h10 h01 h0m1
    have hq1 : Q 0 1 = 0 := by linarith
    have hq0 : Q 0 0 = 0 := by rw [hq1] at h01; linarith
    exact hQ_ne (by ext i j; fin_cases i; fin_cases j <;> assumption)

/-- **Repaired Theorem 4 (``)**: if `f(x) = A *ᵥ x + ∑ i : Fin k, b i x • V.col i`
where `V : Matrix (Fin n) (Fin k) ℝ` has rank `n - m` (`m ≤ n`) and `A` leaves the column span of
`V` invariant (`∀ j : Fin k, A *ᵥ V.col j ∈ Submodule.span ℝ (Set.range V.col)`), then there exist
matrices `Q : Matrix (Fin m) (Fin n) ℝ`, `R : Matrix (Fin (n - m)) (Fin n) ℝ`, and
`L : Matrix (Fin m) (Fin m) ℝ`, together with a map `g`, such that:
1. `Q * V = 0`,
2. the stacked rows `Sum.elim Q R` are linearly independent (so `x ↦ (Q *ᵥ x, R *ᵥ x)` is a
   linear isomorphism `(Fin n → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) × (Fin (n - m) → ℝ)`),
3. `Q *ᵥ f x = L *ᵥ (Q *ᵥ x)` for all `x`, and
4. `R *ᵥ f x = g (Q *ᵥ x) (R *ᵥ x)` for all `x`. -/
theorem decouple_ode_of_range_invariant {n m k : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin k) ℝ)
    (b : Fin k → (Fin n → ℝ) → ℝ)
    (hrank : V.rank = n - m)
    (hA_inv : ∀ j : Fin k, A *ᵥ V.col j ∈ Submodule.span ℝ (Set.range V.col)) :
    let f : (Fin n → ℝ) → (Fin n → ℝ) := fun x ↦ A *ᵥ x + ∑ i : Fin k, b i x • V.col i
    ∃ (Q : Matrix (Fin m) (Fin n) ℝ) (R : Matrix (Fin (n - m)) (Fin n) ℝ)
      (L : Matrix (Fin m) (Fin m) ℝ)
      (g : (Fin m → ℝ) → (Fin (n - m) → ℝ) → (Fin (n - m) → ℝ)),
      Q * V = 0 ∧
      LinearIndependent ℝ (Sum.elim Q R) ∧
      (∀ x : Fin n → ℝ, Q *ᵥ f x = L *ᵥ (Q *ᵥ x)) ∧
      (∀ x : Fin n → ℝ, R *ᵥ f x = g (Q *ᵥ x) (R *ᵥ x)) := by
  intro f
  let W : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (Set.range V.col)
  have hfinW : Module.finrank ℝ W = n - m := by
    have hrange : LinearMap.range V.mulVecLin = W := Matrix.range_mulVecLin V
    rwa [Matrix.rank, hrange] at hrank
  obtain ⟨U, hWU⟩ := Submodule.exists_isCompl W
  have hfinU : Module.finrank ℝ U = m := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hWU
    rw [hfinW, Module.finrank_fin_fun] at hsum
    omega
  let bU : Module.Basis (Fin m) ℝ U := Module.finBasisOfFinrankEq ℝ U hfinU
  let bW : Module.Basis (Fin (n - m)) ℝ W := Module.finBasisOfFinrankEq ℝ W hfinW
  let eUW : (Fin n → ℝ) ≃ₗ[ℝ] U × W := (Submodule.prodEquivOfIsCompl U W hWU.symm).symm
  let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) × (Fin (n - m) → ℝ) :=
    eUW.trans (bU.equivFun.prodCongr bW.equivFun)
  let qLin : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) := (LinearMap.fst ℝ _ _).comp e.toLinearMap
  let rLin : (Fin n → ℝ) →ₗ[ℝ] (Fin (n - m) → ℝ) := (LinearMap.snd ℝ _ _).comp e.toLinearMap
  let Q : Matrix (Fin m) (Fin n) ℝ := LinearMap.toMatrix' qLin
  let R : Matrix (Fin (n - m)) (Fin n) ℝ := LinearMap.toMatrix' rLin
  have hQx : ∀ x : Fin n → ℝ, Q *ᵥ x = (e x).1 := fun x ↦ by
    have hx : x = ∑ i : Fin n, x i • Pi.single i 1 := by ext i; simp [Pi.single_apply]
    conv_rhs => rw [hx, map_sum]
    ext a
    simp [Q, qLin, Matrix.mulVec, dotProduct, LinearMap.toMatrix'_apply, map_smul,
      Prod.fst_sum, mul_comm]
  have hRx : ∀ x : Fin n → ℝ, R *ᵥ x = (e x).2 := fun x ↦ by
    have hx : x = ∑ i : Fin n, x i • Pi.single i 1 := by ext i; simp [Pi.single_apply]
    conv_rhs => rw [hx, map_sum]
    ext a
    simp [R, rLin, Matrix.mulVec, dotProduct, LinearMap.toMatrix'_apply, map_smul,
      Prod.snd_sum, mul_comm]
  have heW : ∀ w : Fin n → ℝ, w ∈ W → (e w).1 = 0 := by
    intro w hw
    have heuw : eUW w = (0, ⟨w, hw⟩) := by
      apply eUW.symm.injective
      rw [eUW.symm_apply_apply]
      change w = ((0 : U) : Fin n → ℝ) + w
      simp
    simp [e, heuw]
  have hQV : Q * V = 0 := by
    ext a j
    have hcol : V.col j ∈ W := Submodule.subset_span ⟨j, rfl⟩
    have h1 := congrFun (hQx (V.col j)) a
    rw [heW (V.col j) hcol] at h1
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h1
  have hA_W : ∀ w : Fin n → ℝ, w ∈ W → A *ᵥ w ∈ W := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨j, rfl⟩
      exact hA_inv j
    | zero => simp
    | add x y _ _ ihx ihy =>
      rw [Matrix.mulVec_add]
      exact W.add_mem ihx ihy
    | smul c x _ ih =>
      rw [Matrix.mulVec_smul]
      exact W.smul_mem c ih
  let L : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun a b ↦ qLin (A *ᵥ e.symm (Pi.single b 1, 0)) a
  have hL_apply : ∀ p : Fin m → ℝ, L *ᵥ p = Q *ᵥ (A *ᵥ e.symm (p, 0)) := by
    intro p
    have hp : p = ∑ b : Fin m, p b • Pi.single b 1 := by
      ext b; simp [Pi.single_apply]
    have hsum_vec : A *ᵥ e.symm (p, 0) =
        ∑ b : Fin m, p b • (A *ᵥ e.symm (Pi.single b 1, 0)) := by
      conv_lhs => rw [hp]
      have hpair : (∑ b : Fin m, p b • Pi.single b 1, (0 : Fin (n - m) → ℝ)) =
          ∑ b : Fin m, p b • (Pi.single b 1, (0 : Fin (n - m) → ℝ)) := by
        ext <;> simp [Prod.fst_sum, Prod.snd_sum]
      rw [hpair, map_sum, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [map_smul, Matrix.mulVec_smul]
    rw [hQx, hsum_vec, map_sum]
    ext a
    simp [L, qLin, Matrix.mulVec, dotProduct, map_smul, Prod.fst_sum, mul_comm]
  let g : (Fin m → ℝ) → (Fin (n - m) → ℝ) → (Fin (n - m) → ℝ) :=
    fun p y ↦ R *ᵥ f (e.symm (p, y))
  have hG_li : LinearIndependent ℝ (Sum.elim Q R) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsurj : Function.Surjective (Matrix.mulVecLin (Sum.elim Q R)) := by
      intro pair
      let x₀ := e.symm (fun a ↦ pair (Sum.inl a), fun b ↦ pair (Sum.inr b))
      refine ⟨x₀, ?_⟩
      ext ij
      change ((Sum.elim Q R) *ᵥ x₀) ij = pair ij
      cases ij with
      | inl a =>
        change (Q *ᵥ x₀) a = pair (Sum.inl a)
        rw [hQx]; simp [x₀]
      | inr b =>
        change (R *ᵥ x₀) b = pair (Sum.inr b)
        rw [hRx]; simp [x₀]
    intro ij
    obtain ⟨x, hx⟩ := hsurj (Pi.single ij 1)
    change (Sum.elim Q R) *ᵥ x = Pi.single ij 1 at hx
    have hsum : ∑ k : Fin m ⊕ Fin (n - m), c k * ((Sum.elim Q R) *ᵥ x) k = 0 := by
      simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      have hl := congrFun hc l
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hl
      calc ∑ k : Fin m ⊕ Fin (n - m), c k * ((Sum.elim Q R) k l * x l)
          = (∑ k : Fin m ⊕ Fin (n - m), c k * (Sum.elim Q R) k l) * x l := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = 0 * x l := by rw [hl]
        _ = 0 := zero_mul _
    rw [hx] at hsum
    simpa [Pi.single_apply] using hsum
  refine ⟨Q, R, L, g, hQV, hG_li, ?_, ?_⟩
  · intro x
    have hx_split : x = e.symm (Q *ᵥ x, 0) + e.symm (0, R *ᵥ x) := by
      have h1 : (Q *ᵥ x, 0) + (0, R *ᵥ x) = e x := by
        ext <;> simp [hQx, hRx]
      rw [← map_add, h1, e.symm_apply_apply]
    have hw_mem : e.symm (0, R *ᵥ x) ∈ W := by
      have h1 : e.symm (0, R *ᵥ x) =
          ((0 : U) : Fin n → ℝ) + (bW.equivFun.symm (R *ᵥ x) : Fin n → ℝ) := by
        simp [e, eUW]
      rw [h1, Submodule.coe_zero, zero_add]
      exact (bW.equivFun.symm (R *ᵥ x)).2
    have hV_sum : Q *ᵥ (∑ i : Fin k, b i x • V.col i) = 0 := by
      rw [Matrix.mulVec_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Matrix.mulVec_smul]
      have hcol : Q *ᵥ V.col i = 0 := by
        ext a
        have ha := congrFun (congrFun hQV a) i
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using ha
      rw [hcol, smul_zero]
    calc Q *ᵥ f x
        = Q *ᵥ (A *ᵥ x) + Q *ᵥ (∑ i : Fin k, b i x • V.col i) := by
          simp [f, Matrix.mulVec_add]
      _ = Q *ᵥ (A *ᵥ (e.symm (Q *ᵥ x, 0) + e.symm (0, R *ᵥ x))) := by
          rw [hV_sum, add_zero, ← hx_split]
      _ = Q *ᵥ (A *ᵥ e.symm (Q *ᵥ x, 0)) + Q *ᵥ (A *ᵥ e.symm (0, R *ᵥ x)) := by
          rw [Matrix.mulVec_add, Matrix.mulVec_add]
      _ = L *ᵥ (Q *ᵥ x) + 0 := by
          rw [hL_apply]
          simp only [hQx]
          rw [heW _ (hA_W _ hw_mem)]
      _ = L *ᵥ (Q *ᵥ x) := add_zero _
  · intro x
    have h1 : e.symm (Q *ᵥ x, R *ᵥ x) = x := by
      have h2 : (Q *ᵥ x, R *ᵥ x) = e x := by ext <;> simp [hQx, hRx]
      rw [h2, e.symm_apply_apply]
    simp [g, h1]

/-- **Constructive Decoupling Step of Algorithm 1 (``)**:
suppose `P : Fin m → Fin n → ℝ` has linearly independent rows, `r : Fin m → ℝ`, `lam : Fin m → ℝ`,
and for each `a : Fin m`, the directional derivative `x ↦ dotProduct (P a) (f x)` is affine and
satisfies `dotProduct (P a) (f x) = lam a * affineForm (P a) (r a) x` whenever
`affineForm (P b) (r b) x = 0` for all `b < a`. Then:
1. There exists a lower-triangular matrix `L : Matrix (Fin m) (Fin m) ℝ` with diagonal
   `L a a = lam a` such that
   `(fun a ↦ dotProduct (P a) (f x)) = L *ᵥ (fun a ↦ affineForm (P a) (r a) x)` for all
   `x : Fin n → ℝ`.
2. For any complementary matrix `R : Matrix (Fin k) (Fin n) ℝ` such that the square stacked matrix
   `G : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℝ :=`
   `fun i j ↦ Sum.elim P R i ((finSumFinEquiv.trans (finCongr hdim)) j)`
   is invertible (`IsUnit G.det`), the coordinate map `x ↦ (pVec x, R *ᵥ x)` is bijective with
   explicit affine inverse
   `invCoord p y = (G⁻¹ *ᵥ Sum.elim (p - r) y) ∘ (finSumFinEquiv.trans (finCongr hdim)).symm`,
   decoupling `f` into the lower-triangular linear subsystem `L *ᵥ pVec x` and nonlinear subsystem
   `g (pVec x) (R *ᵥ x)`. -/
theorem algorithm1_decouple_step {n m k : ℕ} (hdim : m + k = n)
    {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (P : Fin m → Fin n → ℝ) (r lam : Fin m → ℝ)
    (hP_li : LinearIndependent ℝ P)
    (haff : ∀ a : Fin m, ∃ (w : Fin n → ℝ) (c₀ : ℝ),
      ∀ x : Fin n → ℝ, dotProduct (P a) (f x) = dotProduct w x + c₀)
    (hnested : ∀ (a : Fin m) (x : Fin n → ℝ),
      (∀ b : Fin m, b < a → affineForm (P b) (r b) x = 0) →
      dotProduct (P a) (f x) = lam a * affineForm (P a) (r a) x) :
    ∃ L : Matrix (Fin m) (Fin m) ℝ,
      (∀ a b : Fin m, a < b → L a b = 0) ∧
      (∀ a : Fin m, L a a = lam a) ∧
      (∀ x : Fin n → ℝ,
        (fun a : Fin m ↦ dotProduct (P a) (f x)) =
          L *ᵥ (fun a : Fin m ↦ affineForm (P a) (r a) x)) ∧
      (∀ (R : Matrix (Fin k) (Fin n) ℝ),
        let G : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℝ :=
          fun i j ↦ Sum.elim P R i ((finSumFinEquiv.trans (finCongr hdim)) j)
        (hG : IsUnit G.det) →
        ∃ (invCoord : (Fin m → ℝ) → (Fin k → ℝ) → (Fin n → ℝ))
          (g : (Fin m → ℝ) → (Fin k → ℝ) → (Fin k → ℝ)),
          (∀ x : Fin n → ℝ,
            invCoord (fun a : Fin m ↦ affineForm (P a) (r a) x) (R *ᵥ x) = x) ∧
          (∀ (p : Fin m → ℝ) (y : Fin k → ℝ),
            (fun a : Fin m ↦ affineForm (P a) (r a) (invCoord p y)) = p ∧
            R *ᵥ invCoord p y = y) ∧
          (∀ x : Fin n → ℝ,
            R *ᵥ f x = g (fun a : Fin m ↦ affineForm (P a) (r a) x) (R *ᵥ x))) := by
  choose w c₀ hw using haff
  have hex_functional : ∀ (S : Submodule ℝ (Fin n → ℝ)) (z : Fin n → ℝ),
      z ∉ S → ∃ v : Fin n → ℝ, (∀ s ∈ S, dotProduct s v = 0) ∧ dotProduct z v = 1 := by
    intro S z hz
    obtain ⟨U, hSU⟩ := Submodule.exists_isCompl S
    let eSU : (Fin n → ℝ) ≃ₗ[ℝ] S × U := (Submodule.prodEquivOfIsCompl S U hSU).symm
    let projU : (Fin n → ℝ) →ₗ[ℝ] U := (LinearMap.snd ℝ S U).comp eSU.toLinearMap
    have hz_u : projU z ≠ 0 := by
      intro hzero
      have hz_eq : (Submodule.prodEquivOfIsCompl S U hSU) (eSU z) = z := eSU.symm_apply_apply z
      have h1 : (eSU z).2 = 0 := hzero
      have h2 : ((eSU z).1 : Fin n → ℝ) + ((eSU z).2 : Fin n → ℝ) = z := hz_eq
      rw [h1, Submodule.coe_zero, add_zero] at h2
      apply hz
      rw [← h2]
      exact (eSU z).1.2
    have hcoe_ne : (projU z : Fin n → ℝ) ≠ 0 := Subtype.coe_ne_coe.mpr hz_u
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hcoe_ne
    let φU : U →ₗ[ℝ] ℝ := ((projU z : Fin n → ℝ) j₀)⁻¹ • ((LinearMap.proj j₀).comp U.subtype)
    let ψ : (Fin n → ℝ) →ₗ[ℝ] ℝ := φU.comp projU
    let v : Fin n → ℝ := fun j ↦ ψ (Pi.single j 1)
    have hv_apply : ∀ u : Fin n → ℝ, dotProduct u v = ψ u := by
      intro u
      have hu : u = ∑ j : Fin n, u j • Pi.single j 1 := by
        ext j; simp [Pi.single_apply]
      conv_rhs => rw [hu, map_sum]
      simp [v, dotProduct, map_smul, smul_eq_mul]
    refine ⟨v, fun s hs ↦ ?_, ?_⟩
    · rw [hv_apply]
      have hs_eq : eSU s = (⟨s, hs⟩, 0) := by
        apply eSU.symm.injective
        rw [eSU.symm_apply_apply]
        change s = s + ((0 : U) : Fin n → ℝ)
        simp
      have hs0 : projU s = 0 := by simp [projU, hs_eq]
      simp [ψ, hs0]
    · rw [hv_apply]
      change ((projU z : Fin n → ℝ) j₀)⁻¹ * (projU z : Fin n → ℝ) j₀ = 1
      exact inv_mul_cancel₀ hj₀
  have hex_x0 : ∀ a : Fin m, ∃ x₀ : Fin n → ℝ,
      ∀ b : Fin m, b < a → affineForm (P b) (r b) x₀ = 0 := by
    intro a
    have hdual_b : ∀ b : {b : Fin m // b < a}, ∃ v : Fin n → ℝ,
        (∀ c : {c : Fin m // c < a}, c ≠ b → dotProduct (P c.1) v = 0) ∧
        dotProduct (P b.1) v = 1 := by
      intro b
      let S_not_b : Submodule ℝ (Fin n → ℝ) :=
        Submodule.span ℝ (Set.range (fun c : {c : {c : Fin m // c < a} // c ≠ b} ↦ P c.1.1))
      have hnot_mem : P b.1 ∉ S_not_b := by
        have h1 := hP_li.notMem_span_image (x := b.1) (s := {c : Fin m | c < a ∧ c ≠ b.1})
          (by simp)
        have hsub : S_not_b ≤ Submodule.span ℝ (P '' {c : Fin m | c < a ∧ c ≠ b.1}) := by
          refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun c ↦ Submodule.subset_span ?_)
          exact ⟨c.1.1, ⟨c.1.2, fun h ↦ c.2 (Subtype.ext h)⟩, rfl⟩
        exact fun hmem ↦ h1 (hsub hmem)
      obtain ⟨v, hv_orth, hv_one⟩ := hex_functional S_not_b (P b.1) hnot_mem
      refine ⟨v, fun c hcb ↦ ?_, hv_one⟩
      exact hv_orth (P c.1) (Submodule.subset_span ⟨⟨c, hcb⟩, rfl⟩)
    choose vb hvb_orth hvb_one using hdual_b
    refine ⟨∑ b : {b : Fin m // b < a}, (-r b.1) • vb b, fun c hca ↦ ?_⟩
    simp only [affineForm_apply, dotProduct_sum, dotProduct_smul, smul_eq_mul]
    rw [Finset.sum_eq_single ⟨c, hca⟩]
    · rw [hvb_one ⟨c, hca⟩]
      ring
    · intro b _ hbc
      rw [hvb_orth b ⟨c, hca⟩ (Ne.symm hbc), mul_zero]
    · intro hc_not
      exfalso
      apply hc_not
      simp
  choose x₀ hx₀_zero using hex_x0
  have hex_row : ∀ a : Fin m, ∃ coeff : {b : Fin m // b < a} → ℝ,
      w a - lam a • P a = ∑ b : {b : Fin m // b < a}, coeff b • P b.1 := by
    intro a
    have hψ_x₀ : dotProduct (w a - lam a • P a) (x₀ a) + (c₀ a - lam a * r a) = 0 := by
      have h1 := hnested a (x₀ a) (hx₀_zero a)
      rw [hw a (x₀ a)] at h1
      simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul, affineForm_apply] at h1 ⊢
      linarith
    have horth_ker : ∀ v : Fin n → ℝ,
        (∀ b : {b : Fin m // b < a}, dotProduct (P b.1) v = 0) →
        dotProduct (w a - lam a • P a) v = 0 := by
      intro v hv
      have hxv_zero : ∀ b : Fin m, b < a → affineForm (P b) (r b) (x₀ a + v) = 0 := by
        intro b hba
        have hb := hv ⟨b, hba⟩
        simp only [affineForm_apply, dotProduct_add, hb, add_zero]
        exact hx₀_zero a b hba
      have h1 := hnested a (x₀ a + v) hxv_zero
      rw [hw a (x₀ a + v)] at h1
      simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul, affineForm_apply,
        dotProduct_add] at h1 hψ_x₀ ⊢
      linarith
    let S_a : Submodule ℝ (Fin n → ℝ) :=
      Submodule.span ℝ (Set.range (fun b : {b : Fin m // b < a} ↦ P b.1))
    have hmem : w a - lam a • P a ∈ S_a := by
      by_contra hnot
      obtain ⟨v, hv_orth, hv_one⟩ := hex_functional S_a (w a - lam a • P a) hnot
      have hv_ker : ∀ b : {b : Fin m // b < a}, dotProduct (P b.1) v = 0 := fun b ↦
        hv_orth _ (Submodule.subset_span ⟨b, rfl⟩)
      have h0 := horth_ker v hv_ker
      linarith
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    rcases hmem with ⟨coeff, hcoeff⟩
    exact ⟨coeff, hcoeff.symm⟩
  choose coeff hcoeff using hex_row
  let L : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun a b ↦
    if hba : b < a then coeff a ⟨b, hba⟩ else if b = a then lam a else 0
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    have h1 : ¬ b < a := not_lt_of_gt hab
    have h2 : b ≠ a := ne_of_gt hab
    simp [L, h1, h2]
  · intro a
    simp [L]
  · intro x
    ext a
    have hnested_x₀ := hnested a (x₀ a) (hx₀_zero a)
    rw [hw a (x₀ a)] at hnested_x₀
    have hw_exp : w a = lam a • P a + ∑ b : {b : Fin m // b < a}, coeff a b • P b.1 := by
      rw [add_comm]
      exact sub_eq_iff_eq_add.mp (hcoeff a)
    have hc₀_eq : c₀ a = lam a * r a + ∑ b : {b : Fin m // b < a}, coeff a b * r b.1 := by
      have h1 := hnested_x₀
      rw [hw_exp] at h1
      simp only [add_dotProduct, smul_dotProduct, sum_dotProduct, smul_eq_mul,
        affineForm_apply] at h1
      have hsub : ∀ b : {b : Fin m // b < a}, dotProduct (P b.1) (x₀ a) = -r b.1 := by
        intro b
        have hb := hx₀_zero a b.1 b.2
        simp only [affineForm_apply] at hb
        linarith
      simp_rw [hsub, mul_neg, Finset.sum_neg_distrib] at h1
      linarith
    have hsum_L : (∑ b : Fin m,
        (if hba : b < a then coeff a ⟨b, hba⟩ else if b = a then lam a else 0) *
          (dotProduct (P b) x + r b)) =
        lam a * (dotProduct (P a) x + r a) +
          ∑ b : {b : Fin m // b < a}, coeff a b * (dotProduct (P b.1) x + r b.1) := by
      have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : Fin m ↦ b < a)
        (fun b : Fin m ↦ (if hba : b < a then coeff a ⟨b, hba⟩ else if b = a then lam a else 0) *
          (dotProduct (P b) x + r b))).symm
      rw [hsplit, add_comm]
      congr 1
      · rw [Finset.sum_eq_single a]
        · simp
        · intro b hb hba
          simp [hba, (Finset.mem_filter.mp hb).2]
        · intro ha_not
          exfalso
          apply ha_not
          simp
      · rw [Finset.sum_subtype (p := fun b : Fin m ↦ b < a)
          (Finset.univ.filter (fun b : Fin m ↦ b < a))
          (fun b ↦ by simp)
          (fun b ↦ (if hba : b < a then coeff a ⟨b, hba⟩ else if b = a then lam a else 0) *
            (dotProduct (P b) x + r b))]
        refine Finset.sum_congr rfl fun (b : { b : Fin m // b < a }) _ ↦ ?_
        simp [b.2]
    rw [hw a x, hw_exp, hc₀_eq]
    simp only [Matrix.mulVec, affineForm_apply, L, Matrix.of_apply]
    conv_rhs => rw [dotProduct, hsum_L]
    simp only [dotProduct, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_rhs => simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    simp only [mul_assoc]
    ring
  · intro R G hG
    let eIdx : Fin m ⊕ Fin k ≃ Fin n := finSumFinEquiv.trans (finCongr hdim)
    let invCoord : (Fin m → ℝ) → (Fin k → ℝ) → (Fin n → ℝ) :=
      fun p y ↦ (G⁻¹ *ᵥ Sum.elim (p - r) y) ∘ eIdx.symm
    let g : (Fin m → ℝ) → (Fin k → ℝ) → (Fin k → ℝ) :=
      fun p y ↦ R *ᵥ f (invCoord p y)
    have hG_apply : ∀ x : Fin n → ℝ,
        G *ᵥ (x ∘ eIdx) =
          Sum.elim ((fun a : Fin m ↦ affineForm (P a) (r a) x) - r) (R *ᵥ x) := by
      intro x
      ext ij
      cases ij with
      | inl a =>
        have hsum : (∑ j : Fin m ⊕ Fin k, G (Sum.inl a) j * x (eIdx j)) =
            ∑ l : Fin n, P a l * x l := by
          rw [← Equiv.sum_comp eIdx]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp [G, eIdx]
          rfl
        simp [Matrix.mulVec, dotProduct, affineForm_apply, hsum]
      | inr b =>
        have hsum : (∑ j : Fin m ⊕ Fin k, G (Sum.inr b) j * x (eIdx j)) =
            ∑ l : Fin n, R b l * x l := by
          rw [← Equiv.sum_comp eIdx]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp [G, eIdx]
          rfl
        simp [Matrix.mulVec, dotProduct, hsum]
    have hinv_left : ∀ x : Fin n → ℝ,
        invCoord (fun a : Fin m ↦ affineForm (P a) (r a) x) (R *ᵥ x) = x := by
      intro x
      dsimp only [invCoord]
      rw [← hG_apply x, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G hG, Matrix.one_mulVec]
      ext l
      simp
    have hinv_right : ∀ (p : Fin m → ℝ) (y : Fin k → ℝ),
        (fun a : Fin m ↦ affineForm (P a) (r a) (invCoord p y)) = p ∧
        R *ᵥ invCoord p y = y := by
      intro p y
      have h1 : G *ᵥ (invCoord p y ∘ eIdx) = Sum.elim (p - r) y := by
        have hcomp : (invCoord p y ∘ eIdx) = G⁻¹ *ᵥ Sum.elim (p - r) y := by
          ext j; simp [invCoord]
        rw [hcomp, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hG, Matrix.one_mulVec]
      rw [hG_apply] at h1
      constructor
      · ext a
        have ha := congrFun h1 (Sum.inl a)
        simp only [Sum.elim_inl, Pi.sub_apply] at ha
        linarith
      · ext b
        have hb := congrFun h1 (Sum.inr b)
        simpa [Sum.elim_inr] using hb
    refine ⟨invCoord, g, hinv_left, hinv_right, fun x ↦ ?_⟩
    dsimp only [g]
    rw [hinv_left x]

/-- **Sharpness of the Affine Constraint in Algorithm 1 (``)**:
for the planar quadratic vector field `f(x₀, x₁) = (x₀, x₁ + x₀ x₁)` with standard coordinate
rows `P = ![![1, 0], ![0, 1]]`, zero offsets `r = ![0, 0]`, and constant cofactors `lam = ![1, 1]`,
the rows of `P` are linearly independent and satisfy the nested constant-cofactor Darboux
conditions (on `{x₀ = 0}`, `f₁(x) = x₁ = 1 · p₁(x)`), yet no linear matrix
`L : Matrix (Fin 2) (Fin 2) ℝ` satisfies `P f(x) = L p(x)` identically. Thus the affine hypothesis
`haff` in `algorithm1_decouple_step` is mathematically necessary. -/
theorem algorithm1_requires_affine_constraint :
    let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ ![x 0, x 1 + x 0 * x 1]
    let P : Fin 2 → Fin 2 → ℝ := ![![(1 : ℝ), 0], ![0, 1]]
    let r : Fin 2 → ℝ := ![0, 0]
    let lam : Fin 2 → ℝ := ![1, 1]
    LinearIndependent ℝ P ∧
      (∀ (a : Fin 2) (x : Fin 2 → ℝ),
        (∀ b : Fin 2, b < a → affineForm (P b) (r b) x = 0) →
        dotProduct (P a) (f x) = lam a * affineForm (P a) (r a) x) ∧
      ¬ ∃ L : Matrix (Fin 2) (Fin 2) ℝ,
        ∀ x : Fin 2 → ℝ,
          (fun a : Fin 2 ↦ dotProduct (P a) (f x)) =
            L *ᵥ (fun a : Fin 2 ↦ affineForm (P a) (r a) x) := by
  intro f P r lam
  refine ⟨?_, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    · simpa [P, Fin.sum_univ_two] using congrFun hc 0
    · simpa [P, Fin.sum_univ_two] using congrFun hc 1
  · intro a x hzero
    fin_cases a
    · simp [f, P, r, lam, affineForm_apply, dotProduct, Fin.sum_univ_two]
    · have hx0 : x 0 = 0 := by
        simpa [P, r, affineForm_apply, dotProduct, Fin.sum_univ_two] using hzero 0 (by decide)
      simp [f, P, r, lam, affineForm_apply, dotProduct, Fin.sum_univ_two, hx0]
  · rintro ⟨L, hL⟩
    have hrow : ∀ x₀ x₁ : ℝ, x₁ + x₀ * x₁ = L 1 0 * x₀ + L 1 1 * x₁ := fun x₀ x₁ ↦ by
      simpa [f, P, r, affineForm_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrFun (hL ![x₀, x₁]) 1
    have h10 := hrow 1 0
    have h01 := hrow 0 1
    have h11 := hrow 1 1
    linarith

/-- **Non-vacuity witness for `decouple_ode_of_range_invariant`**:
for `n = 2, m = 1, k = 1`, `A = !![1, 0; 0, 2]`, `V = !![0; 1]`, and `b₀(x) = x₀²`, every
hypothesis of `decouple_ode_of_range_invariant` holds unconditionally (`1 ≤ 2`, `V.rank = 1`, and
`A` leaves the column span of `V` invariant), yielding a concrete nonlinear decoupled ODE. -/
theorem decouple_ode_of_range_invariant_nonvacuous :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 0; 0, 2]
    let V : Matrix (Fin 2) (Fin 1) ℝ := !![(0 : ℝ); 1]
    let b : Fin 1 → (Fin 2 → ℝ) → ℝ := fun _ x ↦ (x 0) ^ 2
    let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ A *ᵥ x + ∑ i : Fin 1, b i x • V.col i
    (1 : ℕ) ≤ 2 ∧
      V.rank = 2 - 1 ∧
      (∀ j : Fin 1, A *ᵥ V.col j ∈ Submodule.span ℝ (Set.range V.col)) ∧
      (∃ (Q : Matrix (Fin 1) (Fin 2) ℝ) (R : Matrix (Fin (2 - 1)) (Fin 2) ℝ)
        (L : Matrix (Fin 1) (Fin 1) ℝ)
        (g : (Fin 1 → ℝ) → (Fin (2 - 1) → ℝ) → (Fin (2 - 1) → ℝ)),
        Q * V = 0 ∧
        LinearIndependent ℝ (Sum.elim Q R) ∧
        (∀ x : Fin 2 → ℝ, Q *ᵥ f x = L *ᵥ (Q *ᵥ x)) ∧
        (∀ x : Fin 2 → ℝ, R *ᵥ f x = g (Q *ᵥ x) (R *ᵥ x))) := by
  intro A V b f
  have hm : (1 : ℕ) ≤ 2 := by decide
  have hrank : V.rank = 2 - 1 := by
    have hli : LinearIndependent ℝ V.col := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      fin_cases i
      simpa [V] using congrFun hg 1
    rw [Matrix.rank, Matrix.range_mulVecLin V, finrank_span_eq_card hli, Fintype.card_fin]
  have hA_inv : ∀ j : Fin 1, A *ᵥ V.col j ∈ Submodule.span ℝ (Set.range V.col) := by
    intro j
    fin_cases j
    change A *ᵥ V.col 0 ∈ Submodule.span ℝ (Set.range V.col)
    have hAv : A *ᵥ V.col 0 = (2 : ℝ) • V.col 0 := by
      ext i; fin_cases i <;> simp [A, V, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hAv]
    exact Submodule.smul_mem _ 2 (Submodule.subset_span ⟨0, rfl⟩)
  exact ⟨hm, hrank, hA_inv, decouple_ode_of_range_invariant hm A V b hrank hA_inv⟩

/-- **Non-vacuity witness for `algorithm1_decouple_step`**:
for `n = 3, m = 2, k = 1`, the nonlinear vector field
`f(x₀, x₁, x₂) = (2(x₀ + 1), (x₀ + 1) + 3(x₁ + 2), x₀² + x₁ x₂)` with affine forms
`p₀(x) = x₀ + 1`, `p₁(x) = x₁ + 2`, cofactors `lam = ![2, 3]`, and complementary row
`R = !![0, 0, 1]` jointly satisfies every hypothesis of `algorithm1_decouple_step` together with
invertibility of the stacked coordinate matrix `G`. -/
theorem algorithm1_decouple_step_nonvacuous :
    let hdim : 2 + 1 = 3 := rfl
    let f : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
      fun x ↦ ![2 * (x 0 + 1), (x 0 + 1) + 3 * (x 1 + 2), (x 0) ^ 2 + x 1 * x 2]
    let P : Fin 2 → Fin 3 → ℝ := ![![(1 : ℝ), 0, 0], ![0, 1, 0]]
    let r : Fin 2 → ℝ := ![1, 2]
    let lam : Fin 2 → ℝ := ![2, 3]
    let R : Matrix (Fin 1) (Fin 3) ℝ := !![(0 : ℝ), 0, 1]
    let G : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
      fun i j ↦ Sum.elim P R i ((finSumFinEquiv.trans (finCongr hdim)) j)
    LinearIndependent ℝ P ∧
      (∀ a : Fin 2, ∃ (w : Fin 3 → ℝ) (c₀ : ℝ),
        ∀ x : Fin 3 → ℝ, dotProduct (P a) (f x) = dotProduct w x + c₀) ∧
      (∀ (a : Fin 2) (x : Fin 3 → ℝ),
        (∀ b : Fin 2, b < a → affineForm (P b) (r b) x = 0) →
        dotProduct (P a) (f x) = lam a * affineForm (P a) (r a) x) ∧
      IsUnit G.det ∧
      (∃ L : Matrix (Fin 2) (Fin 2) ℝ,
        (∀ a b : Fin 2, a < b → L a b = 0) ∧
        (∀ a : Fin 2, L a a = lam a) ∧
        (∀ x : Fin 3 → ℝ,
          (fun a : Fin 2 ↦ dotProduct (P a) (f x)) =
            L *ᵥ (fun a : Fin 2 ↦ affineForm (P a) (r a) x))) := by
  intro hdim f P r lam R G
  have hP_li : LinearIndependent ℝ P := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    · simpa [P, Fin.sum_univ_two] using congrFun hc 0
    · simpa [P, Fin.sum_univ_two] using congrFun hc 1
  have haff : ∀ a : Fin 2, ∃ (w : Fin 3 → ℝ) (c₀ : ℝ),
      ∀ x : Fin 3 → ℝ, dotProduct (P a) (f x) = dotProduct w x + c₀ := by
    intro a; fin_cases a
    · exact ⟨![2, 0, 0], 2, fun x ↦ by simp [f, P, dotProduct, Fin.sum_univ_three]; ring⟩
    · exact ⟨![1, 3, 0], 7, fun x ↦ by simp [f, P, dotProduct, Fin.sum_univ_three]; ring⟩
  have hnested : ∀ (a : Fin 2) (x : Fin 3 → ℝ),
      (∀ b : Fin 2, b < a → affineForm (P b) (r b) x = 0) →
      dotProduct (P a) (f x) = lam a * affineForm (P a) (r a) x := by
    intro a x hzero; fin_cases a
    · simp [f, P, r, lam, affineForm_apply, dotProduct, Fin.sum_univ_three]
    · have hx0 : x 0 + 1 = 0 := by
        simpa [P, r, affineForm_apply, dotProduct, Fin.sum_univ_three] using hzero 0 (by decide)
      simp [f, P, r, lam, affineForm_apply, dotProduct, Fin.sum_univ_three, hx0]
  have hG_one : G = 1 := by
    ext i j
    rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
      simp [G, P, R, finSumFinEquiv, Sum.elim]
  have hG : IsUnit G.det := by rw [hG_one, Matrix.det_one]; exact isUnit_one
  obtain ⟨L, hL_lt, hL_diag, hL_eq, _⟩ :=
    algorithm1_decouple_step hdim P r lam hP_li haff hnested
  exact ⟨hP_li, haff, hnested, hG, ⟨L, hL_lt, hL_diag, hL_eq⟩⟩

end DecouplingAndAlgorithm1

end Papers.arxiv_2105_10929
