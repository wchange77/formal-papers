module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yann Ollivier, "Which Features are Best for
   Successor Features?", arXiv:2502.10790 (v1), https://arxiv.org/abs/2502.10790. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10790.AdvantageKernel

/-!
# Optimal Features in Deterministic Environments

Formalizes the advantage norm / Dirichlet seminorm identities and the explicit spectral
characterizations of optimal successor features in deterministic environments:

1. Deterministic MDPs and zero conditional variance (`P g^{\cdot 2} = (P g)^{\cdot 2}`).
2. Advantage norm (`‖f‖_A² = ‖f‖_{L²(ρ)}² - ‖P_{π₀} f‖_{L²(ρ)}²`), Laplacian form, and Dirichlet
   seminorm identity at `γ = 1`.
3. `γ = 1`: optimal features are the largest eigenfunctions of `Δ₁⁻¹ + (Δ₁⁻¹)*`.
4. Reversibility (`Δ₁⁻¹ + (Δ₁⁻¹)* = 4 (Δ₁ + Δ₁*)⁻¹` on `L²_0(ρ)`) and an explicit non-reversible
   `Fin 3 × Fin 2` deterministic MDP counterexample where `Δ₁⁻¹ + (Δ₁⁻¹)*` and `Δ₁ + Δ₁*` do
   not commute.
5. `γ = 0`: optimal features are the smallest eigenfunctions of `P_{π₀}* P_{π₀}`.
6. `0 < γ < 1`: optimal features are the largest eigenfunctions of
   `Δ⁻¹ + (Δ⁻¹)* - (1 - γ²) (Δ⁻¹)* Δ⁻¹`.

## Main declarations

- `IsDeterministicMDP`, `deterministicTransitionKernel`, `isDeterministicMDP_iff_mulVec_sq`.
- `advNormSq_eq_sub_stateActionTransition_of_isDeterministicMDP`,
  `advNormSq_eq_laplacian_of_isDeterministicMDP`, `dirichlet_form_eq_half_sum_sq`,
  `two_mul_dirichlet_form_eq_of_isDeterministicMDP`.
- `symLaplacianOneInv`, `advantageKernelOne_quadratic_eq_symLaplacianOneInv`,
  `trace_le_trace_optimalKernelFeatures_symLaplacianOneInv`.
- `symLaplacianOneInv_eq_two_smul_of_reversible`,
  `laplacian_one_add_adjoint_mulVec_symLaplacianOneInv_of_reversible`,
  `symLaplacianOneInv_nonrev_not_commute`.
- `advantageKernel_zero_quadratic_eq_of_isDeterministicMDP`,
  `trace_advantageKernel_zero_eq_sum_one_sub_smallest`.
- `detGenOperator`, `advantageKernel_quadratic_eq_detGenOperator`,
  `trace_advantageKernel_le_trace_optimalKernelFeatures_detGenOperator`.

## Source correspondence

Corresponds to `whylowfreq.tex`, Section 4 Dirichlet note
(`L819-827`), Section 5 (`thm:lap` at `L965-981`, reversibility discussion at `L988-1012`,
`prop:gamma0` at `L1020-1037`, `thm:gen` at `L1055-1074`), and Section 6 (`prop:Anorm` at
`L1588-1649`, proofs at `L1652-1781`).

## Formalization Notes

None in this module.
-/

public section

open Filter Finset Matrix ProbabilityTheory
open scoped BigOperators

namespace Papers.arxiv_2502_10790

section Helpers

private lemma isHermitian_iff_isSymm_real {ι : Type*} {M : Matrix ι ι ℝ} :
    M.IsHermitian ↔ M.IsSymm := by simp [Matrix.IsHermitian, Matrix.IsSymm]
private lemma dotProduct_mulVec_symm {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (x y : ι → ℝ) : y ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ (M *ᵥ y) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]
private lemma eq_of_isSymm_of_dotProduct_mulVec_self_eq {ι : Type*} [Fintype ι]
    {M N : Matrix ι ι ℝ} (hM : M.IsSymm) (hN : N.IsSymm)
    (h : ∀ x : ι → ℝ, x ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ (N *ᵥ x)) : M = N := by classical
  have hbilin : ∀ x y : ι → ℝ, x ⬝ᵥ (M *ᵥ y) = x ⬝ᵥ (N *ᵥ y) := fun x y ↦ by
    have hxy := h (x + y); have hx := h x; have hy := h y
    simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct] at hxy
    rw [dotProduct_mulVec_symm hM x y, dotProduct_mulVec_symm hN x y] at hxy; linarith
  ext i j; simpa [Matrix.mulVec_single_one] using hbilin (Pi.single i 1) (Pi.single j 1)
private lemma quad_col_eq {ι κ : Type*} [Fintype ι] (Φ : Matrix ι κ ℝ) (K : Matrix ι ι ℝ)
    (i : κ) : (Φᵀ * K * Φ) i i = (fun x ↦ Φ x i) ⬝ᵥ (K *ᵥ fun x ↦ Φ x i) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, Finset.mul_sum,
    Finset.sum_mul]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦
    Finset.sum_congr rfl fun b _ ↦ by ring
private lemma l2RhoInner_self_eq_l2RhoNormSq {S A : Type*} [Fintype S] [Fintype A]
    (ρ f : S × A → ℝ) : l2RhoInner ρ f f = l2RhoNormSq ρ f := by
  simp only [l2RhoInner_def, l2RhoNormSq_def, sq, mul_assoc]
private lemma inner_diagRhoSqrt_eq_l2RhoInner {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] {ρ : S × A → ℝ} (hρ : ∀ sa, 0 ≤ ρ sa) (f g : S × A → ℝ) :
    inner ℝ (WithLp.toLp 2 (diagRhoSqrt ρ *ᵥ f)) (WithLp.toLp 2 (diagRhoSqrt ρ *ᵥ g)) =
      l2RhoInner ρ f g := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
    Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, diagRhoSqrt_transpose,
    Matrix.vecMul_vecMul, diagRhoSqrt_mul_diagRhoSqrt hρ, ← Matrix.dotProduct_mulVec,
    ← l2RhoInner_eq_dotProduct_diagRho_mulVec]
private lemma orthonormal_diagRhoSqrt_mulVec {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] {ρ : S × A → ℝ} (hρ : ∀ sa, 0 ≤ ρ sa) {d : ℕ}
    {Φ : Matrix (S × A) (Fin d) ℝ} (hΦ : IsL2RhoOrthonormal ρ Φ) :
    Orthonormal ℝ (fun i : Fin d ↦
      WithLp.toLp 2 (diagRhoSqrt ρ *ᵥ fun sa ↦ Φ sa i) : Fin d → EuclideanSpace ℝ (S × A)) := by
  rw [orthonormal_iff_ite]; intro i j; rw [inner_diagRhoSqrt_eq_l2RhoInner hρ]
  exact (isL2RhoOrthonormal_iff_l2RhoInner ρ Φ).mp hΦ i j
private lemma bessel_sum_inner_sq_le {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {w : Fin d → E} (hw : Orthonormal ℝ w) (x : E) :
    ∑ i : Fin d, (inner ℝ (w i) x) ^ 2 ≤ ‖x‖ ^ 2 := by
  let proj : E := ∑ i : Fin d, inner ℝ (w i) x • w i
  have hproj : ‖proj‖ ^ 2 = ∑ i : Fin d, (inner ℝ (w i) x) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
        real_inner_self_eq_norm_sq, hw.1 i, one_pow, mul_one, sq]
    · intro j _ hji; rw [inner_smul_left, inner_smul_right, hw.2 hji.symm, mul_zero, mul_zero]
    · simp
  have hcross : inner ℝ x proj = ∑ i : Fin d, (inner ℝ (w i) x) ^ 2 := by
    rw [inner_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [inner_smul_right, real_inner_comm (w i) x, sq]
  linarith [sq_nonneg ‖x - proj‖, norm_sub_sq_real x proj, hproj, hcross]
private lemma sum_filter_lt_eq_sum_castLE {N d : ℕ} (hd : d ≤ N) (f : Fin N → ℝ) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ (k : ℕ) < d), f k =
      ∑ i : Fin d, f (Fin.castLE hd i) :=
  (Finset.sum_bij (fun i _ ↦ Fin.castLE hd i) (fun i _ ↦ by simp [i.isLt])
    (fun _ _ _ _ h ↦ Fin.castLE_injective hd h) (fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact ⟨⟨k.1, hk⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ ↦ rfl)).symm
private lemma sum_mul_le_sum_castLE_of_antitone {N d : ℕ} (hd : d ≤ N) {a : Fin N → ℝ}
    (ha : Antitone a) {c : Fin N → ℝ} (hc0 : ∀ k, 0 ≤ c k) (hc1 : ∀ k, c k ≤ 1)
    (hcsum : ∑ k : Fin N, c k = (d : ℝ)) :
    ∑ k : Fin N, a k * c k ≤ ∑ i : Fin d, a (Fin.castLE hd i) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · rw [Nat.cast_zero] at hcsum
    have hc0' : ∀ k : Fin N, c k = 0 := fun k ↦ by
      linarith [hc0 k, Finset.single_le_sum (fun j _ ↦ hc0 j) (Finset.mem_univ k)]
    simp [hc0']
  let lam : ℝ := a ⟨d - 1, by omega⟩
  let s1 := Finset.univ.filter (fun k : Fin N ↦ (k : ℕ) < d)
  let s2 := Finset.univ.filter (fun k : Fin N ↦ ¬((k : ℕ) < d))
  have hcard : ∑ _k ∈ s1, (1 : ℝ) = (d : ℝ) := by
    rw [sum_filter_lt_eq_sum_castLE hd (fun _ ↦ (1 : ℝ))]; simp
  rw [← sum_filter_lt_eq_sum_castLE hd a, ← Finset.sum_filter_add_sum_filter_not
      (s := Finset.univ) (p := fun k : Fin N ↦ (k : ℕ) < d) (f := fun k ↦ a k * c k)]
  have hhead : ∑ k ∈ s1, a k * c k - ∑ k ∈ s1, a k ≤ ∑ k ∈ s1, lam * (c k - 1) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun k hk ↦ ?_
    simp only [s1, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    rw [show a k * c k - a k = a k * (c k - 1) by ring]
    exact mul_le_mul_of_nonpos_right (ha (Fin.mk_le_mk.mpr (by omega))) (sub_nonpos.mpr (hc1 k))
  have htail : ∑ k ∈ s2, a k * c k ≤ ∑ k ∈ s2, lam * c k := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    simp only [s2, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
    exact mul_le_mul_of_nonneg_right (ha (Fin.mk_le_mk.mpr (by omega))) (hc0 k)
  have hpart := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin N)))
    (p := fun k : Fin N ↦ (k : ℕ) < d) (f := c)
  rw [hcsum] at hpart
  have hsum_lam : (∑ k ∈ s1, lam * (c k - 1)) + (∑ k ∈ s2, lam * c k) = 0 := by
    simp only [← Finset.mul_sum, Finset.sum_sub_distrib, hcard]
    rw [← mul_add, show (∑ k ∈ s1, c k - (d : ℝ)) + ∑ k ∈ s2, c k = 0 by linarith, mul_zero]
  linarith
private lemma trace_quad_le_of_orthonormal_eigenbasis {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] {ρ : S × A → ℝ} (hρ : ∀ sa, 0 < ρ sa)
    (K : Matrix (S × A) (S × A) ℝ) {B : Matrix (S × A) (Fin (Fintype.card (S × A))) ℝ}
    (hB : IsL2RhoOrthonormal ρ B) {eig : Fin (Fintype.card (S × A)) → ℝ}
    (heig_anti : Antitone eig)
    (heig : ∀ k, (diagRhoInv ρ * K) *ᵥ (fun sa ↦ B sa k) = eig k • (fun sa ↦ B sa k))
    {d : ℕ} {Φ : Matrix (S × A) (Fin d) ℝ} (hΦ : IsL2RhoOrthonormal ρ Φ) :
    (Φᵀ * K * Φ).trace ≤
      ∑ i : Fin d, eig (Fin.castLE (card_le_of_isL2RhoOrthonormal hρ hΦ) i) := by
  by_cases hne : IsEmpty (S × A)
  · have hd0 : d = 0 := Nat.eq_zero_of_le_zero (by
      simpa [Fintype.card_eq_zero] using card_le_of_isL2RhoOrthonormal hρ hΦ)
    subst hd0; simp [Matrix.trace]
  have : Nonempty (S × A) := not_isEmpty_iff.mp hne
  let N := Fintype.card (S × A); have hρ_nn : ∀ sa, 0 ≤ ρ sa := fun sa ↦ (hρ sa).le
  have hbw := orthonormal_diagRhoSqrt_mulVec hρ_nn hB
  let b : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (S × A)) := OrthonormalBasis.mk hbw
    (hbw.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [finrank_euclideanSpace])).ge
  have hb : ∀ k : Fin N, b k = WithLp.toLp 2 (diagRhoSqrt ρ *ᵥ fun sa ↦ B sa k) :=
    fun k ↦ by rw [OrthonormalBasis.coe_mk]
  have hS_col : ∀ k : Fin N, symKernel ρ K *ᵥ WithLp.ofLp (b k) = eig k • WithLp.ofLp (b k) :=
    fun k ↦ by rw [hb k]; exact (eigenvector_diagRhoInv_mul_iff hρ K _ _).mp (heig k)
  let w : Fin d → EuclideanSpace ℝ (S × A) :=
    fun i ↦ WithLp.toLp 2 (diagRhoSqrt ρ *ᵥ fun sa ↦ Φ sa i)
  have hw : Orthonormal ℝ w := orthonormal_diagRhoSqrt_mulVec hρ_nn hΦ
  have hquad_col : ∀ i : Fin d, (fun sa ↦ Φ sa i) ⬝ᵥ (K *ᵥ fun sa ↦ Φ sa i) =
      ∑ k : Fin N, eig k * (inner ℝ (b k) (w i)) ^ 2 := fun i ↦ by
    have hinner_S : (fun sa ↦ Φ sa i) ⬝ᵥ (K *ᵥ fun sa ↦ Φ sa i) =
        inner ℝ (Matrix.toEuclideanLin (symKernel ρ K) (w i)) (w i) := by
      symm; rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      change (diagRhoSqrt ρ *ᵥ fun sa ↦ Φ sa i) ⬝ᵥ
        (symKernel ρ K *ᵥ (diagRhoSqrt ρ *ᵥ fun sa ↦ Φ sa i)) = _
      rw [symKernel_def, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
        diagRhoInvSqrt_mul_diagRhoSqrt hρ, Matrix.mul_one, ← Matrix.mulVec_mulVec,
        dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose,
        diagRhoInvSqrt_transpose, Matrix.vecMul_vecMul, diagRhoInvSqrt_mul_diagRhoSqrt hρ,
        Matrix.vecMul_one, dotProduct_comm]
    have hT_wi : Matrix.toEuclideanLin (symKernel ρ K) (w i) =
        ∑ k : Fin N, (inner ℝ (b k) (w i) * eig k) • b k := by
      nth_rw 1 [← b.sum_repr' (w i)]; rw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, show Matrix.toEuclideanLin (symKernel ρ K) (b k) = eig k • b k by
        ext sa; exact congrFun (hS_col k) sa, smul_smul]
    rw [hinner_S, hT_wi, sum_inner]; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [inner_smul_left, starRingEnd_apply, star_trivial]; ring
  let c : Fin N → ℝ := fun k ↦ ∑ i : Fin d, (inner ℝ (b k) (w i)) ^ 2
  rw [show (Φᵀ * K * Φ).trace = ∑ k : Fin N, eig k * c k by
    simp only [Matrix.trace, Matrix.diag_apply, quad_col_eq, hquad_col]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ by simp only [c, Finset.mul_sum]]
  have hc_sum : ∑ k : Fin N, c k = (d : ℝ) := by
    dsimp only [c]; rw [Finset.sum_comm]
    exact (Finset.sum_congr rfl fun i _ ↦ by
      have hb_sum := b.sum_sq_norm_inner_right (w i)
      simp only [Real.norm_eq_abs, sq_abs, hw.1 i, one_pow] at hb_sum; exact hb_sum).trans (by
      simp)
  exact sum_mul_le_sum_castLE_of_antitone (card_le_of_isL2RhoOrthonormal hρ hΦ) heig_anti
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (fun k ↦ (Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm]).trans_le
      ((bessel_sum_inner_sq_le hw (b k)).trans_eq (by rw [b.orthonormal.1 k, one_pow]))) hc_sum
private lemma kernelEigenvalues_eq_of_orthonormal_eigenbasis {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] {ρ : S × A → ℝ} (hρ : ∀ sa, 0 < ρ sa)
    {K : Matrix (S × A) (S × A) ℝ} (hK : K.IsHermitian)
    {B : Matrix (S × A) (Fin (Fintype.card (S × A))) ℝ} (hB : IsL2RhoOrthonormal ρ B)
    {eig : Fin (Fintype.card (S × A)) → ℝ} (heig_anti : Antitone eig)
    (heig : ∀ k, (diagRhoInv ρ * K) *ᵥ (fun sa ↦ B sa k) = eig k • (fun sa ↦ B sa k))
    (k : Fin (Fintype.card (S × A))) : kernelEigenvalues ρ hK k = eig k := by
  let N := Fintype.card (S × A)
  have hsum : ∀ m : ℕ, ∀ hm : m ≤ N, ∑ i : Fin m, kernelEigenvalues ρ hK (Fin.castLE hm i) =
      ∑ i : Fin m, eig (Fin.castLE hm i) := fun m hm ↦ by
    let ΦB : Matrix (S × A) (Fin m) ℝ := Matrix.of fun sa i ↦ B sa (Fin.castLE hm i)
    have hΦB : IsL2RhoOrthonormal ρ ΦB := by
      rw [isL2RhoOrthonormal_iff_l2RhoInner]; intro i j
      simpa [ΦB, (Fin.castLE_injective hm).eq_iff] using
        (isL2RhoOrthonormal_iff_l2RhoInner ρ B).mp hB (Fin.castLE hm i) (Fin.castLE hm j)
    refine le_antisymm ?_ ?_
    · rw [← trace_optimalKernelFeatures_eq_sum hρ hK hm]
      exact trace_quad_le_of_orthonormal_eigenbasis hρ K hB heig_anti heig
        (isL2RhoOrthonormal_optimalKernelFeatures hρ hK hm)
    · rw [← trace_quad_of_orthonormal_eigenvectors hρ hΦB fun i ↦ heig (Fin.castLE hm i)]
      exact trace_orthonormal_quad_le_sum_kernelEigenvalues hρ hK hΦB
  have h0 := hsum k.1 k.isLt.le; have h1 := hsum (k.1 + 1) k.isLt
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at h1
  change (∑ i : Fin k.1, kernelEigenvalues ρ hK (Fin.castLE k.isLt.le i)) +
      kernelEigenvalues ρ hK (Fin.castLE k.isLt (Fin.last k.1)) =
    (∑ i : Fin k.1, eig (Fin.castLE k.isLt.le i)) + eig (Fin.castLE k.isLt (Fin.last k.1)) at h1
  rw [show (Fin.castLE k.isLt (Fin.last k.1) : Fin N) = k from Fin.ext (by simp), h0] at h1
  linarith

end Helpers

section DeterministicMDP

variable {S A : Type*}

/-- An MDP transition kernel `P` is **deterministic** if every state-action pair `(s, a)`
transitions with probability `1` to a single next state `s'`. -/
def IsDeterministicMDP [DecidableEq S] (P : S → A → S → ℝ) : Prop :=
  ∀ s a, ∃ s', ∀ s'', P s a s'' = if s'' = s' then 1 else 0
/-- Definitional formula for `IsDeterministicMDP`. -/
lemma isDeterministicMDP_def [DecidableEq S] (P : S → A → S → ℝ) :
    IsDeterministicMDP P = (∀ s a, ∃ s', ∀ s'', P s a s'' = if s'' = s' then 1 else 0) := (rfl)
/-- Equivalence characterization of `IsDeterministicMDP`. -/
@[simp, grind =] lemma isDeterministicMDP_iff [DecidableEq S] (P : S → A → S → ℝ) :
    IsDeterministicMDP P ↔ ∀ s a, ∃ s', ∀ s'', P s a s'' = if s'' = s' then 1 else 0 := Iff.rfl
/-- Canonical deterministic transition kernel induced by a next-state map `nextState : S → A → S`.
-/
def deterministicTransitionKernel [DecidableEq S] (nextState : S → A → S) : S → A → S → ℝ :=
  fun s a s' ↦ if s' = nextState s a then 1 else 0
/-- Definitional formula for `deterministicTransitionKernel`. -/
lemma deterministicTransitionKernel_def [DecidableEq S] (nextState : S → A → S) :
    deterministicTransitionKernel nextState = fun s a s' ↦ if s' = nextState s a then 1 else 0 :=
  (rfl)
/-- Pointwise evaluation of `deterministicTransitionKernel`. -/
@[simp, grind =] lemma deterministicTransitionKernel_apply [DecidableEq S]
    (nextState : S → A → S) (s : S) (a : A) (s' : S) :
    deterministicTransitionKernel nextState s a s' = if s' = nextState s a then 1 else 0 := (rfl)
/-- `deterministicTransitionKernel nextState` is a valid MDP transition kernel. -/
theorem isMDPTransitionKernel_deterministicTransitionKernel [Fintype S] [DecidableEq S]
    (nextState : S → A → S) :
    IsMDPTransitionKernel (deterministicTransitionKernel nextState) := by
  intro a; rw [isStochasticMatrix_iff]
  refine ⟨fun s s' ↦ ?_, fun s ↦ by simp [deterministicTransitionKernel_apply]⟩
  simp only [Matrix.of_apply, deterministicTransitionKernel_apply]; split_ifs <;> norm_num
/-- `deterministicTransitionKernel nextState` satisfies `IsDeterministicMDP`. -/
theorem isDeterministicMDP_deterministicTransitionKernel [DecidableEq S]
    (nextState : S → A → S) : IsDeterministicMDP (deterministicTransitionKernel nextState) :=
  fun s a ↦ ⟨nextState s a, fun _ ↦ rfl⟩
private lemma transitionKernelMatrix_mulVec_sq_of_isDeterministicMDP [Fintype S] [DecidableEq S]
    {P : S → A → S → ℝ} (hdet : IsDeterministicMDP P) (g : S → ℝ) :
    transitionKernelMatrix P *ᵥ (fun s ↦ g s ^ 2) =
      fun sa ↦ ((transitionKernelMatrix P *ᵥ g) sa) ^ 2 := by
  ext ⟨s, a⟩; obtain ⟨s', hs'⟩ := hdet s a
  simp only [Matrix.mulVec, dotProduct, transitionKernelMatrix_apply, hs', ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
/-- Zero conditional variance characterization of deterministic MDPs (`L1630-1634`):
an MDP transition kernel `P` is deterministic iff `P (g^{\cdot 2}) = (P g)^{\cdot 2}` for all
state functions `g : S → ℝ`. -/
theorem isDeterministicMDP_iff_mulVec_sq [Fintype S] [DecidableEq S] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) :
    IsDeterministicMDP P ↔ ∀ g : S → ℝ, transitionKernelMatrix P *ᵥ (fun s ↦ g s ^ 2) =
      fun sa ↦ ((transitionKernelMatrix P *ᵥ g) sa) ^ 2 := by
  refine ⟨fun hdet ↦ transitionKernelMatrix_mulVec_sq_of_isDeterministicMDP hdet,
    fun hsq s a ↦ ?_⟩
  have hP_nonneg : ∀ s'', 0 ≤ P s a s'' := fun s'' ↦ (hP a).nonneg s s''
  have hP_sum : ∑ s'' : S, P s a s'' = 1 := (hP a).row_sum s
  have h01 : ∀ s', P s a s' = 0 ∨ P s a s' = 1 := fun s' ↦ by
    have htest := congrFun (hsq (Pi.single s' (1 : ℝ))) (s, a)
    rw [show (fun u : S ↦ ((Pi.single s' (1 : ℝ) : S → ℝ) u) ^ 2) = Pi.single s' (1 : ℝ) by
      ext u; by_cases hu : u = s' <;> simp [hu]] at htest
    simp only [Matrix.mulVec, dotProduct, transitionKernelMatrix_apply] at htest
    rw [show ∑ u : S, P s a u * (Pi.single s' (1 : ℝ) : S → ℝ) u = P s a s' by
      rw [Finset.sum_eq_single s'] <;> simp +contextual [Pi.single_eq_of_ne]] at htest
    rcases mul_eq_zero.mp (show P s a s' * (P s a s' - 1) = 0 by linarith) with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have hex : ∃ s', P s a s' ≠ 0 := by
    by_contra hnone; push Not at hnone
    linarith [Finset.sum_eq_zero fun s'' (_ : s'' ∈ Finset.univ) ↦ hnone s'']
  obtain ⟨s', hs'_ne⟩ := hex; refine ⟨s', fun s'' ↦ ?_⟩
  split_ifs with hEq
  · rw [hEq]; exact (h01 s').resolve_left hs'_ne
  · have hs'_one : P s a s' = 1 := (h01 s').resolve_left hs'_ne
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (show ({s', s''} : Finset S) ⊆ Finset.univ from Finset.subset_univ _)
      fun u _ _ ↦ hP_nonneg u
    rw [Finset.sum_pair (Ne.symm hEq), hP_sum] at hle
    exact le_antisymm (by linarith) (hP_nonneg s'')

end DeterministicMDP

section AdvantageNormAndDirichlet

variable {S A : Type*} [Fintype S] [Fintype A]

private lemma sum_stationaryStateMarginal_mul_eq {P : S → A → S → ℝ} {π₀ : Matrix S A ℝ}
    (hπ₀ : IsStochasticMatrix π₀) {ρ : S × A → ℝ}
    (hstat : IsStationaryMeasure (stateActionTransition P π₀) ρ) (h : S → ℝ) :
    ∑ s' : S, stationaryStateMarginal ρ s' * h s' =
      ∑ sa : S × A, ρ sa * (transitionKernelMatrix P *ᵥ h) sa := by
  calc ∑ s' : S, stationaryStateMarginal ρ s' * h s'
      = ∑ sa' : S × A, ρ sa' * h sa'.1 := by
          simp_rw [stationaryStateMarginal_def, Finset.sum_mul]
          exact (Fintype.sum_prod_type fun sa' : S × A ↦ ρ sa' * h sa'.1).symm
    _ = ∑ sa' : S × A, (ρ ᵥ* stateActionTransition P π₀) sa' * h sa'.1 :=
          Finset.sum_congr rfl fun sa' _ ↦ by rw [congrFun hstat sa']
    _ = ∑ sa : S × A, ∑ s' : S, ∑ a' : A, ρ sa * (P sa.1 sa.2 s' * π₀ s' a') * h s' := by
          simp_rw [Matrix.vecMul, dotProduct, stateActionTransition_apply, Finset.sum_mul]
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun sa _ ↦ Fintype.sum_prod_type _
    _ = ∑ sa : S × A, ρ sa * (transitionKernelMatrix P *ᵥ h) sa := by
          refine Finset.sum_congr rfl fun sa _ ↦ ?_
          simp only [Matrix.mulVec, dotProduct, transitionKernelMatrix_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s' _ ↦ ?_
          rw [show ∑ a' : A, ρ sa * (P sa.1 sa.2 s' * π₀ s' a') * h s' =
              (∑ a' : A, π₀ s' a') * (ρ sa * P sa.1 sa.2 s' * h s') by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a' _ ↦ by ring,
            hπ₀.row_sum s', one_mul]; ring
private lemma transitionKernelMatrix_mulVec_policyAvg (P : S → A → S → ℝ) (π₀ : Matrix S A ℝ)
    (f : S × A → ℝ) :
    transitionKernelMatrix P *ᵥ policyAvg π₀ f = stateActionTransition P π₀ *ᵥ f := by
  ext ⟨s, a⟩; simp only [Matrix.mulVec, dotProduct, transitionKernelMatrix_apply, policyAvg_def,
    stateActionTransition_apply, Fintype.sum_prod_type, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun a' _ ↦ by ring
/-- **Proposition (`prop:Anorm`), Part 1**: in a deterministic environment,
`‖f‖_A² = ‖f‖_{L²(ρ)}² - ‖P_{π₀} f‖_{L²(ρ)}²`. -/
theorem advNormSq_eq_sub_stateActionTransition_of_isDeterministicMDP [DecidableEq S]
    {P : S → A → S → ℝ} (hdet : IsDeterministicMDP P) {π₀ : Matrix S A ℝ}
    (hπ₀ : IsStochasticMatrix π₀) {ρ : S × A → ℝ}
    (hstat : IsStationaryMeasure (stateActionTransition P π₀) ρ) (f : S × A → ℝ) :
    advNormSq ρ π₀ f = l2RhoNormSq ρ f - l2RhoNormSq ρ (stateActionTransition P π₀ *ᵥ f) := by
  rw [advNormSq_eq_sub hπ₀ hstat f,
    sum_stationaryStateMarginal_mul_eq hπ₀ hstat (fun s' ↦ policyAvg π₀ f s' ^ 2),
    transitionKernelMatrix_mulVec_sq_of_isDeterministicMDP hdet (policyAvg π₀ f),
    transitionKernelMatrix_mulVec_policyAvg, ← l2RhoNormSq_def]
/-- **Proposition (`prop:Anorm`), Part 2**: in a deterministic environment with `γ ≠ 0`,
`‖f‖_A² = (1 / γ²) * (2 ⟨f, Δ f⟩_{L²(ρ)} - ‖Δ f‖_{L²(ρ)}² - (1 - γ²) ‖f‖_{L²(ρ)}²)`. -/
theorem advNormSq_eq_laplacian_of_isDeterministicMDP [DecidableEq S] [DecidableEq A]
    {P : S → A → S → ℝ} (hdet : IsDeterministicMDP P) {π₀ : Matrix S A ℝ}
    (hπ₀ : IsStochasticMatrix π₀) {ρ : S × A → ℝ}
    (hstat : IsStationaryMeasure (stateActionTransition P π₀) ρ) {γ : ℝ} (hγ : γ ≠ 0)
    (f : S × A → ℝ) :
    advNormSq ρ π₀ f = (1 / γ ^ 2) * (2 * l2RhoInner ρ f (laplacian P γ π₀ *ᵥ f) -
      l2RhoNormSq ρ (laplacian P γ π₀ *ᵥ f) - (1 - γ ^ 2) * l2RhoNormSq ρ f) := by
  have hnorm : γ ^ 2 * l2RhoNormSq ρ (stateActionTransition P π₀ *ᵥ f) =
      l2RhoNormSq ρ (f - laplacian P γ π₀ *ᵥ f) := by
    rw [show f - laplacian P γ π₀ *ᵥ f = γ • (stateActionTransition P π₀ *ᵥ f) by
        ext sa; simp only [laplacian_def, Matrix.sub_mulVec, Matrix.one_mulVec,
          Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring,
      l2RhoNormSq_def, Finset.mul_sum, l2RhoNormSq_def]
    exact Finset.sum_congr rfl fun sa _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [l2RhoNormSq_sub_eq] at hnorm
  rw [advNormSq_eq_sub_stateActionTransition_of_isDeterministicMDP hdet hπ₀ hstat f]
  have hγ2 : γ ^ 2 ≠ 0 := pow_ne_zero 2 hγ; field_simp [hγ2]; linarith
/-- Dirichlet form identity (`L819-822`): for any stationary distribution `ρ` of `P_{π₀}`,
`⟨f, Δ₁ f⟩_{L²(ρ)} = (1 / 2) ∑_{sa, sa'} ρ(sa) P_{π₀}(sa, sa') (f(sa') - f(sa))²`. -/
theorem dirichlet_form_eq_half_sum_sq [DecidableEq S] [DecidableEq A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀)
    {ρ : S × A → ℝ} (hstat : IsStationaryMeasure (stateActionTransition P π₀) ρ) (f : S × A → ℝ) :
    l2RhoInner ρ f (laplacian P 1 π₀ *ᵥ f) =
      (1 / 2) * ∑ sa : S × A, ∑ sa' : S × A,
        ρ sa * stateActionTransition P π₀ sa sa' * (f sa' - f sa) ^ 2 := by
  have hM := isStochasticMatrix_stateActionTransition hP hπ₀
  have hsum1 : ∑ sa : S × A, ∑ sa' : S × A, ρ sa * stateActionTransition P π₀ sa sa' * f sa' ^ 2 =
      ∑ sa' : S × A, ρ sa' * f sa' ^ 2 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun sa' _ ↦ ?_
    have hs := congrFun hstat sa'; simp only [Matrix.vecMul, dotProduct] at hs
    rw [← Finset.sum_mul, hs]
  have hsum2 : ∑ sa : S × A, ∑ sa' : S × A, ρ sa * stateActionTransition P π₀ sa sa' * f sa ^ 2 =
      ∑ sa : S × A, ρ sa * f sa ^ 2 := by
    refine Finset.sum_congr rfl fun sa _ ↦ ?_
    rw [show ∑ sa' : S × A, ρ sa * stateActionTransition P π₀ sa sa' * f sa ^ 2 =
        (∑ sa' : S × A, stateActionTransition P π₀ sa sa') * (ρ sa * f sa ^ 2) by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun sa' _ ↦ by ring,
      hM.row_sum sa, one_mul]
  have hcross : ∑ sa : S × A, ∑ sa' : S × A, ρ sa * stateActionTransition P π₀ sa sa' *
      (f sa * f sa') = l2RhoInner ρ f (stateActionTransition P π₀ *ᵥ f) := by
    rw [l2RhoInner_def]; refine Finset.sum_congr rfl fun sa _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun sa' _ ↦ by ring
  rw [show ∑ sa : S × A, ∑ sa' : S × A,
        ρ sa * stateActionTransition P π₀ sa sa' * (f sa' - f sa) ^ 2 =
      ∑ sa : S × A, ∑ sa' : S × A,
        (ρ sa * stateActionTransition P π₀ sa sa' * f sa' ^ 2 -
          2 * (ρ sa * stateActionTransition P π₀ sa sa' * (f sa * f sa')) +
          ρ sa * stateActionTransition P π₀ sa sa' * f sa ^ 2) by
    exact Finset.sum_congr rfl fun sa _ ↦ Finset.sum_congr rfl fun sa' _ ↦ by ring]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsum1, hsum2, hcross, laplacian_one_eq_one_sub, Matrix.sub_mulVec, Matrix.one_mulVec,
    l2RhoInner_sub_right, l2RhoInner_self_eq_l2RhoNormSq, l2RhoNormSq_def]; ring
/-- Nonnegativity of the Dirichlet form `0 ≤ ⟨f, Δ₁ f⟩_{L²(ρ)}` for nonnegative stationary `ρ`. -/
theorem dirichlet_form_nonneg [DecidableEq S] [DecidableEq A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀)
    {ρ : S × A → ℝ} (hρ : ∀ sa, 0 ≤ ρ sa)
    (hstat : IsStationaryMeasure (stateActionTransition P π₀) ρ) (f : S × A → ℝ) :
    0 ≤ l2RhoInner ρ f (laplacian P 1 π₀ *ᵥ f) := by
  rw [dirichlet_form_eq_half_sum_sq hP hπ₀ hstat f]
  have hM := isStochasticMatrix_stateActionTransition hP hπ₀
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun sa _ ↦ Finset.sum_nonneg fun sa' _ ↦
    mul_nonneg (mul_nonneg (hρ sa) (hM.nonneg sa sa')) (sq_nonneg _))
/-- Dirichlet norm decomposition at `γ = 1` in a deterministic environment (`L825-827`):
`2 ⟨f, Δ₁ f⟩_{L²(ρ)} = ‖Δ₁ f‖_{L²(ρ)}² + ‖f‖_A²`. -/
theorem two_mul_dirichlet_form_eq_of_isDeterministicMDP [DecidableEq S] [DecidableEq A]
    {P : S → A → S → ℝ} (hdet : IsDeterministicMDP P) {π₀ : Matrix S A ℝ}
    (hπ₀ : IsStochasticMatrix π₀) {ρ : S × A → ℝ}
    (hstat : IsStationaryMeasure (stateActionTransition P π₀) ρ) (f : S × A → ℝ) :
    2 * l2RhoInner ρ f (laplacian P 1 π₀ *ᵥ f) =
      l2RhoNormSq ρ (laplacian P 1 π₀ *ᵥ f) + advNormSq ρ π₀ f := by
  have h := advNormSq_eq_laplacian_of_isDeterministicMDP hdet hπ₀ hstat (γ := 1) one_ne_zero f
  norm_num at h; linarith

end AdvantageNormAndDirichlet

section DeterministicGammaOne

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
  [Nonempty S] [Nonempty A]

/-- Symmetrized inverse Laplacian `Δ₁⁻¹ + (Δ₁⁻¹)*` in `L²(ρ)` at `γ = 1`. -/
noncomputable def symLaplacianOneInv {P : S → A → S → ℝ} {π₀ : Matrix S A ℝ}
    (hP : IsMDPTransitionKernel P) (hπ₀ : IsStochasticMatrix π₀)
    (hIrr : (stateActionTransition P π₀).IsIrreducible) : Matrix (S × A) (S × A) ℝ :=
  laplacianOneInv hP hπ₀ hIrr +
    l2RhoAdjoint (stationaryDist hP hπ₀ hIrr) (laplacianOneInv hP hπ₀ hIrr)
/-- Definitional formula for `symLaplacianOneInv`. -/
lemma symLaplacianOneInv_def {P : S → A → S → ℝ} {π₀ : Matrix S A ℝ}
    (hP : IsMDPTransitionKernel P) (hπ₀ : IsStochasticMatrix π₀)
    (hIrr : (stateActionTransition P π₀).IsIrreducible) :
    symLaplacianOneInv hP hπ₀ hIrr = laplacianOneInv hP hπ₀ hIrr +
      l2RhoAdjoint (stationaryDist hP hπ₀ hIrr) (laplacianOneInv hP hπ₀ hIrr) := (rfl)
/-- Entrywise evaluation of `symLaplacianOneInv`. -/
@[simp, grind =] lemma symLaplacianOneInv_apply {P : S → A → S → ℝ} {π₀ : Matrix S A ℝ}
    (hP : IsMDPTransitionKernel P) (hπ₀ : IsStochasticMatrix π₀)
    (hIrr : (stateActionTransition P π₀).IsIrreducible) (i j : S × A) :
    symLaplacianOneInv hP hπ₀ hIrr i j = laplacianOneInv hP hπ₀ hIrr i j +
      l2RhoAdjoint (stationaryDist hP hπ₀ hIrr) (laplacianOneInv hP hπ₀ hIrr) i j := (rfl)

section GammaOneProperties

variable {P : S → A → S → ℝ} {π₀ : Matrix S A ℝ}
  (hP : IsMDPTransitionKernel P) (hπ₀ : IsStochasticMatrix π₀)
  (hIrr : (stateActionTransition P π₀).IsIrreducible)

/-- `symLaplacianOneInv` annihilates constant functions. -/
theorem symLaplacianOneInv_mulVec_one :
    symLaplacianOneInv hP hπ₀ hIrr *ᵥ (1 : S × A → ℝ) = 0 := by
  rw [symLaplacianOneInv_def, Matrix.add_mulVec, laplacianOneInv_mulVec_one hP hπ₀ hIrr,
    l2RhoAdjoint_laplacianOneInv_mulVec_one hP hπ₀ hIrr, add_zero]
/-- `symLaplacianOneInv *ᵥ f` always lies in `L²_0(ρ)`. -/
theorem isZeroMean_symLaplacianOneInv_mulVec (f : S × A → ℝ) :
    IsZeroMean (stationaryDist hP hπ₀ hIrr) (symLaplacianOneInv hP hπ₀ hIrr *ᵥ f) := by
  rw [isZeroMean_def, symLaplacianOneInv_def, Matrix.add_mulVec, dotProduct_add,
    (isZeroMean_def _ _).mp (isZeroMean_laplacianOneInv_mulVec hP hπ₀ hIrr f),
    (isZeroMean_def _ _).mp (isZeroMean_l2RhoAdjoint_laplacianOneInv_mulVec hP hπ₀ hIrr f),
    add_zero]
/-- `symLaplacianOneInv` is self-adjoint in `L²(ρ)`. -/
theorem l2RhoAdjoint_symLaplacianOneInv :
    l2RhoAdjoint (stationaryDist hP hπ₀ hIrr) (symLaplacianOneInv hP hπ₀ hIrr) =
      symLaplacianOneInv hP hπ₀ hIrr := by
  have hρ := fun sa ↦ (stationaryDist_pos hP hπ₀ hIrr sa).ne'
  rw [symLaplacianOneInv_def, l2RhoAdjoint_add, l2RhoAdjoint_l2RhoAdjoint hρ, add_comm]
/-- Symmetry of the weighted kernel `diag(ρ) * symLaplacianOneInv`. -/
theorem isSymm_diagRho_mul_symLaplacianOneInv :
    (diagRho (stationaryDist hP hπ₀ hIrr) * symLaplacianOneInv hP hπ₀ hIrr).IsSymm := by
  let ρ := stationaryDist hP hπ₀ hIrr; have hρ := fun sa ↦ (stationaryDist_pos hP hπ₀ hIrr sa).ne'
  rw [Matrix.IsSymm, Matrix.transpose_mul, diagRho_transpose, ← Matrix.one_mul (_ᵀ * _),
    ← diagRho_mul_diagRhoInv hρ, Matrix.mul_assoc, ← Matrix.mul_assoc (diagRhoInv ρ),
    ← l2RhoAdjoint_def, l2RhoAdjoint_symLaplacianOneInv hP hπ₀ hIrr]
/-- Hermitian symmetry of `diag(ρ) * symLaplacianOneInv`. -/
theorem isHermitian_diagRho_mul_symLaplacianOneInv :
    (diagRho (stationaryDist hP hπ₀ hIrr) * symLaplacianOneInv hP hπ₀ hIrr).IsHermitian :=
  isHermitian_iff_isSymm_real.mpr (isSymm_diagRho_mul_symLaplacianOneInv hP hπ₀ hIrr)
/-- **Theorem (`thm:lap`), quadratic form identity (`L971-973`)**:
for a deterministic MDP at `γ = 1` and `r ∈ L²_0(ρ)`,
`rᵀ A_{π₀} r = ⟨r, (Δ₁⁻¹ + (Δ₁⁻¹)* - I) r⟩_{L²(ρ)}`. -/
theorem advantageKernelOne_quadratic_eq_symLaplacianOneInv (hdet : IsDeterministicMDP P)
    {r : S → A → ℝ} (hr : IsZeroMean (stationaryDist hP hπ₀ hIrr) (Function.uncurry r)) :
    Function.uncurry r ⬝ᵥ (advantageKernelOne hP hπ₀ hIrr *ᵥ Function.uncurry r) =
      l2RhoInner (stationaryDist hP hπ₀ hIrr) (Function.uncurry r)
        ((symLaplacianOneInv hP hπ₀ hIrr - 1) *ᵥ Function.uncurry r) := by
  let ρ := stationaryDist hP hπ₀ hIrr; have hρ := fun sa ↦ (stationaryDist_pos hP hπ₀ hIrr sa).ne'
  let x := Function.uncurry r
  have hdir := two_mul_dirichlet_form_eq_of_isDeterministicMDP hdet hπ₀
    (isStationaryMeasure_stationaryDist hP hπ₀ hIrr) (qValueOne hP hπ₀ hIrr r)
  rw [laplacian_one_mulVec_qValueOne hP hπ₀ hIrr hr] at hdir
  rw [advantageKernelOne_quadratic_eq hP hπ₀ hIrr x, Function.curry_uncurry r]
  have h2 : 2 * l2RhoInner ρ (qValueOne hP hπ₀ hIrr r) x =
      l2RhoInner ρ x (symLaplacianOneInv hP hπ₀ hIrr *ᵥ x) := by
    rw [qValueOne_def, symLaplacianOneInv_def, Matrix.add_mulVec, l2RhoInner_add_right,
      ← l2RhoInner_mulVec_left hρ (laplacianOneInv hP hπ₀ hIrr) x x,
      l2RhoInner_comm ρ (laplacianOneInv hP hπ₀ hIrr *ᵥ x) x]; ring
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, l2RhoInner_sub_right,
    l2RhoInner_self_eq_l2RhoNormSq, ← h2]; linarith
/-- Global matrix identity on `S × A` at `γ = 1` in a deterministic environment:
`advantageKernelOne = diag(ρ) * symLaplacianOneInv - (diag(ρ) - ρ ⊗ ρ)`. -/
theorem advantageKernelOne_eq_diagRho_mul_symLaplacianOneInv_sub (hdet : IsDeterministicMDP P) :
    advantageKernelOne hP hπ₀ hIrr =
      diagRho (stationaryDist hP hπ₀ hIrr) * symLaplacianOneInv hP hπ₀ hIrr -
        (diagRho (stationaryDist hP hπ₀ hIrr) -
          Matrix.of fun i j : S × A ↦
            stationaryDist hP hπ₀ hIrr i * stationaryDist hP hπ₀ hIrr j) := by
  let ρ := stationaryDist hP hπ₀ hIrr
  let R : Matrix (S × A) (S × A) ℝ := Matrix.of fun i j ↦ ρ i * ρ j
  have hR_symm : R.IsSymm := by ext i j; simp [R, mul_comm]
  refine eq_of_isSymm_of_dotProduct_mulVec_self_eq (isSymm_advantageKernelOne hP hπ₀ hIrr)
    (Matrix.IsSymm.sub (isSymm_diagRho_mul_symLaplacianOneInv hP hπ₀ hIrr)
      (Matrix.IsSymm.sub (diagRho_transpose ρ) hR_symm)) fun x ↦ ?_
  let c : ℝ := ρ ⬝ᵥ x; let x₀ : S × A → ℝ := x - c • (1 : S × A → ℝ)
  have hx₀ : IsZeroMean ρ x₀ := by
    rw [isZeroMean_def, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      show ρ ⬝ᵥ (1 : S × A → ℝ) = 1 by simpa [dotProduct] using sum_stationaryDist hP hπ₀ hIrr,
      mul_one, sub_self]
  have hsplit : ∀ {M : Matrix (S × A) (S × A) ℝ}, M.IsSymm → M *ᵥ (1 : S × A → ℝ) = 0 →
      x ⬝ᵥ (M *ᵥ x) = x₀ ⬝ᵥ (M *ᵥ x₀) := fun {M} hM hM1 ↦ by
    have hM1_left : (1 : S × A → ℝ) ⬝ᵥ (M *ᵥ x₀) = 0 := by
      rw [dotProduct_mulVec_symm hM, hM1, dotProduct_zero]
    rw [show x = x₀ + c • (1 : S × A → ℝ) by simp [x₀], Matrix.mulVec_add, Matrix.mulVec_smul,
      hM1, smul_zero, add_zero, add_dotProduct, smul_dotProduct, smul_eq_mul, hM1_left, mul_zero,
      add_zero]
  have hAx := hsplit (isSymm_advantageKernelOne hP hπ₀ hIrr)
    (advantageKernelOne_mulVec_one hP hπ₀ hIrr)
  have hKx := hsplit (isSymm_diagRho_mul_symLaplacianOneInv hP hπ₀ hIrr) (by
    rw [← Matrix.mulVec_mulVec, symLaplacianOneInv_mulVec_one hP hπ₀ hIrr, Matrix.mulVec_zero])
  have hP1 : (diagRho ρ - R) *ᵥ (1 : S × A → ℝ) = 0 := by
    rw [Matrix.sub_mulVec]; ext sa
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, diagRho_apply, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Pi.one_apply, mul_one, R, Matrix.of_apply, Pi.zero_apply]
    rw [← Finset.mul_sum, sum_stationaryDist hP hπ₀ hIrr, mul_one, sub_self]
  have hPx := hsplit (Matrix.IsSymm.sub (diagRho_transpose ρ) hR_symm) hP1
  have hRx₀ : R *ᵥ x₀ = 0 := by
    ext sa; simp only [Matrix.mulVec, dotProduct, R, Matrix.of_apply, Pi.zero_apply]
    rw [show ∑ j : S × A, ρ sa * ρ j * x₀ j = ρ sa * (ρ ⬝ᵥ x₀) by
      rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring,
      (isZeroMean_def ρ x₀).mp hx₀, mul_zero]
  have hquad := advantageKernelOne_quadratic_eq_symLaplacianOneInv hP hπ₀ hIrr hdet
    (r := Function.curry x₀) (by simpa [Function.uncurry_curry] using hx₀)
  simp only [Function.uncurry_curry] at hquad
  rw [Matrix.sub_mulVec, dotProduct_sub, hAx, hKx, hPx, Matrix.sub_mulVec, hRx₀, sub_zero,
    ← Matrix.mulVec_mulVec, ← l2RhoInner_eq_dotProduct_diagRho_mulVec,
    ← l2RhoInner_eq_dotProduct_diagRho_mulVec, l2RhoInner_self_eq_l2RhoNormSq, hquad,
    Matrix.sub_mulVec, Matrix.one_mulVec, l2RhoInner_sub_right, l2RhoInner_self_eq_l2RhoNormSq]
/-- On `L²_0(ρ)`, `diag(ρ)⁻¹ * advantageKernelOne = symLaplacianOneInv - 1`. -/
theorem diagRhoInv_mul_advantageKernelOne_mulVec_of_isZeroMean (hdet : IsDeterministicMDP P)
    {x : S × A → ℝ} (hx : IsZeroMean (stationaryDist hP hπ₀ hIrr) x) :
    (diagRhoInv (stationaryDist hP hπ₀ hIrr) * advantageKernelOne hP hπ₀ hIrr) *ᵥ x =
      (symLaplacianOneInv hP hπ₀ hIrr - 1) *ᵥ x := by
  let ρ := stationaryDist hP hπ₀ hIrr; have hρ := fun sa ↦ (stationaryDist_pos hP hπ₀ hIrr sa).ne'
  have hRx : (Matrix.of fun i j : S × A ↦ ρ i * ρ j) *ᵥ x = 0 := by
    ext sa; simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [show ∑ j : S × A, ρ sa * ρ j * x j = ρ sa * (ρ ⬝ᵥ x) by
      rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring,
      (isZeroMean_def ρ x).mp hx, mul_zero]
  rw [advantageKernelOne_eq_diagRho_mul_symLaplacianOneInv_sub hP hπ₀ hIrr hdet,
    Matrix.mul_sub, Matrix.mul_sub, ← Matrix.mul_assoc, diagRhoInv_mul_diagRho hρ, Matrix.one_mul,
    Matrix.sub_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hRx, Matrix.mulVec_zero,
    sub_zero, Matrix.sub_mulVec, Matrix.one_mulVec]
/-- On `L²_0(ρ)`, `symLaplacianOneInv` satisfies
`‖x‖_{L²(ρ)}² ≤ ⟨x, symLaplacianOneInv x⟩_{L²(ρ)}`. -/
theorem l2RhoNormSq_le_l2RhoInner_symLaplacianOneInv_of_isZeroMean (hdet : IsDeterministicMDP P)
    {x : S × A → ℝ} (hx : IsZeroMean (stationaryDist hP hπ₀ hIrr) x) :
    l2RhoNormSq (stationaryDist hP hπ₀ hIrr) x ≤
      l2RhoInner (stationaryDist hP hπ₀ hIrr) x (symLaplacianOneInv hP hπ₀ hIrr *ᵥ x) := by
  have hpsd := (posSemidef_advantageKernelOne hP hπ₀ hIrr).dotProduct_mulVec_nonneg x
  simp only [star_trivial] at hpsd
  have hquad := advantageKernelOne_quadratic_eq_symLaplacianOneInv hP hπ₀ hIrr hdet
    (r := Function.curry x) (by simpa [Function.uncurry_curry] using hx)
  simp only [Function.uncurry_curry, Matrix.sub_mulVec, Matrix.one_mulVec,
    l2RhoInner_sub_right, l2RhoInner_self_eq_l2RhoNormSq] at hquad; linarith
/-- On `L²(ρ)`, all but the last eigenvalue of `symLaplacianOneInv` are `≥ 1`. -/
theorem one_le_kernelEigenvalues_symLaplacianOneInv (hdet : IsDeterministicMDP P)
    (j : Fin (Fintype.card (S × A))) (hj : (j : ℕ) + 1 < Fintype.card (S × A)) :
    1 ≤ kernelEigenvalues (stationaryDist hP hπ₀ hIrr)
      (isHermitian_diagRho_mul_symLaplacianOneInv hP hπ₀ hIrr) j := by
  let ρ := stationaryDist hP hπ₀ hIrr
  let hK := isHermitian_diagRho_mul_symLaplacianOneInv hP hπ₀ hIrr
  have hρ := fun sa ↦ stationaryDist_pos hP hπ₀ hIrr sa
  let Φ := optimalKernelFeatures ρ hK (le_rfl : Fintype.card (S × A) ≤ Fintype.card (S × A))
  have hΦ := (isL2RhoOrthonormal_iff_l2RhoInner ρ Φ).mp
    (isL2RhoOrthonormal_optimalKernelFeatures hρ hK le_rfl)
  let col : Fin (Fintype.card (S × A)) → (S × A → ℝ) := fun k sa ↦ Φ sa k
  have hcol_eig : ∀ k, symLaplacianOneInv hP hπ₀ hIrr *ᵥ col k =
      kernelEigenvalues ρ hK k • col k := fun k ↦ by
    have h1 := diagRhoInv_mul_optimalKernelFeatures_col hρ hK le_rfl k
    change (diagRhoInv ρ * (diagRho ρ * symLaplacianOneInv hP hπ₀ hIrr)) *ᵥ col k =
      kernelEigenvalues ρ hK k • col k at h1
    rwa [← Matrix.mul_assoc, diagRhoInv_mul_diagRho fun sa ↦ (hρ sa).ne', Matrix.one_mul] at h1
  by_contra! hlt
  let k0 : Fin (Fintype.card (S × A)) :=
    ⟨Fintype.card (S × A) - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
  have hjk0 : j < k0 := Fin.mk_lt_mk.mpr (by omega)
  have hμk0 := kernelEigenvalues_antitone ρ hK hjk0.le
  have hcontra : ∀ x : S × A → ℝ, IsZeroMean ρ x →
      l2RhoInner ρ x (symLaplacianOneInv hP hπ₀ hIrr *ᵥ x) < l2RhoNormSq ρ x → False :=
    fun x hxm _ ↦ by
      linarith [l2RhoNormSq_le_l2RhoInner_symLaplacianOneInv_of_isZeroMean hP hπ₀ hIrr hdet hxm]
  by_cases hij : l2RhoInner ρ 1 (col j) = 0
  · refine hcontra (col j) ((isZeroMean_iff_l2RhoInner_one ρ (col j)).mpr
      (by rw [l2RhoInner_comm]; exact hij)) ?_
    rw [hcol_eig j, l2RhoInner_smul_right, show l2RhoInner ρ (col j) (col j) = 1 by
      simpa [col] using hΦ j j, mul_one, ← l2RhoInner_self_eq_l2RhoNormSq,
      show l2RhoInner ρ (col j) (col j) = 1 by simpa [col] using hΦ j j]; exact hlt
  · let c1 := l2RhoInner ρ 1 (col k0); let c2 := l2RhoInner ρ 1 (col j)
    let x := c1 • col j - c2 • col k0
    have hjj : l2RhoInner ρ (col j) (col j) = 1 := by simpa [col] using hΦ j j
    have hk0k0 : l2RhoInner ρ (col k0) (col k0) = 1 := by simpa [col] using hΦ k0 k0
    have hjk : l2RhoInner ρ (col j) (col k0) = 0 := by simpa [col, hjk0.ne] using hΦ j k0
    have hkj : l2RhoInner ρ (col k0) (col j) = 0 := by rw [l2RhoInner_comm, hjk]
    refine hcontra x (by
      rw [isZeroMean_iff_l2RhoInner_one, l2RhoInner_comm, l2RhoInner_sub_right,
        l2RhoInner_smul_right, l2RhoInner_smul_right]; simp only [c1, c2]; ring) ?_
    rw [show l2RhoInner ρ x (symLaplacianOneInv hP hπ₀ hIrr *ᵥ x) =
        kernelEigenvalues ρ hK j * c1 ^ 2 + kernelEigenvalues ρ hK k0 * c2 ^ 2 by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hcol_eig j, hcol_eig k0]
      simp only [x, l2RhoInner_sub_left, l2RhoInner_sub_right, l2RhoInner_smul_left,
        l2RhoInner_smul_right, hjj, hk0k0, hjk, hkj]; ring,
      show l2RhoNormSq ρ x = c1 ^ 2 + c2 ^ 2 by
        rw [← l2RhoInner_self_eq_l2RhoNormSq]
        simp only [x, l2RhoInner_sub_left, l2RhoInner_sub_right, l2RhoInner_smul_left,
          l2RhoInner_smul_right, hjj, hk0k0, hjk, hkj]; ring]
    linarith [mul_le_of_le_one_left (sq_nonneg c1) hlt.le,
      mul_lt_of_lt_one_left (sq_pos_of_ne_zero hij) (hμk0.trans_lt hlt)]
/-- All columns of `optimalKernelFeatures` for `symLaplacianOneInv` with index `j + 1 < |S × A|`
lie in `L²_0(ρ)`. -/
theorem isZeroMean_optimalKernelFeatures_symLaplacianOneInv_col (hdet : IsDeterministicMDP P)
    {d : ℕ} (hd : d ≤ Fintype.card (S × A)) (i : Fin d)
    (hi : (i : ℕ) + 1 < Fintype.card (S × A)) :
    IsZeroMean (stationaryDist hP hπ₀ hIrr)
      (fun sa ↦ optimalKernelFeatures (stationaryDist hP hπ₀ hIrr)
        (isHermitian_diagRho_mul_symLaplacianOneInv hP hπ₀ hIrr) hd sa i) := by
  let ρ := stationaryDist hP hπ₀ hIrr
  let hK := isHermitian_diagRho_mul_symLaplacianOneInv hP hπ₀ hIrr
  have hρ := fun sa ↦ stationaryDist_pos hP hπ₀ hIrr sa
  let μ := kernelEigenvalues ρ hK (Fin.castLE hd i)
  have hμ := one_le_kernelEigenvalues_symLaplacianOneInv hP hπ₀ hIrr hdet (Fin.castLE hd i) hi
  have heig : symLaplacianOneInv hP hπ₀ hIrr *ᵥ (fun sa ↦ optimalKernelFeatures ρ hK hd sa i) =
      μ • (fun sa ↦ optimalKernelFeatures ρ hK hd sa i) := by
    have hcol := diagRhoInv_mul_optimalKernelFeatures_col hρ hK hd i
    change (diagRhoInv ρ * (diagRho ρ * symLaplacianOneInv hP hπ₀ hIrr)) *ᵥ _ = μ • _ at hcol
    rwa [← Matrix.mul_assoc, diagRhoInv_mul_diagRho fun sa ↦ (hρ sa).ne', Matrix.one_mul] at hcol
  rw [isZeroMean_iff_l2RhoInner_one, l2RhoInner_comm]
  exact (mul_eq_zero.mp (by
    rw [← l2RhoInner_smul_right, ← heig, l2RhoInner_mulVec_right fun sa ↦ (hρ sa).ne',
      l2RhoAdjoint_symLaplacianOneInv, symLaplacianOneInv_mulVec_one,
      l2RhoInner_zero_left] : μ * l2RhoInner ρ 1
        (fun sa ↦ optimalKernelFeatures ρ hK hd sa i) = 0)).resolve_left (by linarith)
private lemma last_col_optimalKernelFeatures_symLaplacianOneInv_eq_smul_one
    (hdet : IsDeterministicMDP P) : ∃ c : ℝ, (fun sa : S × A ↦
      optimalKernelFeatures (stationaryDist hP hπ₀ hIrr)
        (isHermitian_diagRho_mul_symLaplacianOneInv hP hπ₀ hIrr)
        (le_rfl : Fintype.card (S × A) ≤ Fintype.card (S × A)) sa
        ⟨Fintype.card (S × A) - 1, Nat.sub_lt Fintype.card_pos one_pos⟩) =
      c • (1 : S × A → ℝ) := by
  let ρ := stationaryDist hP hπ₀ hIrr
  let hK := isHermitian_diagRho_mul_symLaplacianOneInv hP hπ₀ hIrr
  have hρ := fun sa ↦ stationaryDist_pos hP hπ₀ hIrr sa
  let N := Fintype.card (S × A); let Φ := optimalKernelFeatures ρ hK (le_rfl : N ≤ N)
  have hbw := orthonormal_diagRhoSqrt_mulVec (fun sa ↦ (hρ sa).le)
    (isL2RhoOrthonormal_optimalKernelFeatures hρ hK le_rfl)
  let b : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (S × A)) := OrthonormalBasis.mk hbw
    (hbw.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [finrank_euclideanSpace])).ge
  have hb : ∀ j, b j = WithLp.toLp 2 (diagRhoSqrt ρ *ᵥ fun sa ↦ Φ sa j) :=
    fun j ↦ by rw [OrthonormalBasis.coe_mk]
  let u : EuclideanSpace ℝ (S × A) := WithLp.toLp 2 (diagRhoSqrt ρ *ᵥ (1 : S × A → ℝ))
  let k0 : Fin N := ⟨N - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
  have hu_col : u = inner ℝ (b k0) u • b k0 := by
    nth_rw 1 [← b.sum_repr' u]; refine Finset.sum_eq_single k0 (fun j _ hj ↦ ?_) (by simp)
    have hzm := isZeroMean_optimalKernelFeatures_symLaplacianOneInv_col hP hπ₀ hIrr hdet le_rfl j
      (by have := Fin.val_ne_of_ne hj; dsimp only [k0] at this; omega)
    rw [isZeroMean_iff_l2RhoInner_one] at hzm
    rw [hb, inner_diagRhoSqrt_eq_l2RhoInner fun sa ↦ (hρ sa).le, hzm, zero_smul]
  have hc_ne : inner ℝ (b k0) u ≠ 0 := fun h0 ↦ by
    have hu1 : ‖u‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_diagRhoSqrt_eq_l2RhoInner fun sa ↦ (hρ sa).le]
      simpa [l2RhoInner_def] using sum_stationaryDist hP hπ₀ hIrr
    rw [hu_col, h0, zero_smul, norm_zero, zero_pow two_ne_zero] at hu1; norm_num at hu1
  have h1_eq : (1 : S × A → ℝ) = inner ℝ (b k0) u • fun sa ↦ Φ sa k0 := by
    have hcol_eq : diagRhoSqrt ρ *ᵥ (1 : S × A → ℝ) =
        diagRhoSqrt ρ *ᵥ (inner ℝ (b k0) u • fun sa ↦ Φ sa k0) := by
      have hof : u.ofLp = (inner ℝ (b k0) u • b k0).ofLp := congrArg WithLp.ofLp hu_col
      nth_rw 2 [hb k0] at hof; rwa [Matrix.mulVec_smul]
    have hmul := congrArg (diagRhoInvSqrt ρ *ᵥ ·) hcol_eq
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, diagRhoInvSqrt_mul_diagRhoSqrt hρ,
      Matrix.one_mulVec, Matrix.one_mulVec] at hmul
  refine ⟨(inner ℝ (b k0) u)⁻¹, ?_⟩; ext sa; have hsa := congrFun h1_eq sa
  simp only [Pi.one_apply, Pi.smul_apply, smul_eq_mul] at hsa ⊢; field_simp [hc_ne]; linarith
private noncomputable def detOneEigVal (k : Fin (Fintype.card (S × A))) : ℝ :=
  if (k : ℕ) + 1 < Fintype.card (S × A) then
    kernelEigenvalues (stationaryDist hP hπ₀ hIrr)
      (isHermitian_diagRho_mul_symLaplacianOneInv hP hπ₀ hIrr) k - 1 else 0
private lemma detOneEigVal_antitone (hdet : IsDeterministicMDP P) :
    Antitone (detOneEigVal hP hπ₀ hIrr) := by
  intro i j hij; by_cases hi : (i : ℕ) + 1 < Fintype.card (S × A) <;>
    by_cases hj : (j : ℕ) + 1 < Fintype.card (S × A) <;>
    simp only [detOneEigVal, hi, hj, ↓reduceIte]
  · exact sub_le_sub_right (kernelEigenvalues_antitone (stationaryDist hP hπ₀ hIrr)
      (isHermitian_diagRho_mul_symLaplacianOneInv hP hπ₀ hIrr) hij) 1
  · linarith [one_le_kernelEigenvalues_symLaplacianOneInv hP hπ₀ hIrr hdet i hi]
  · exfalso; have := Fin.mk_le_mk.mp hij; omega
  · exact le_rfl
private lemma diagRhoInv_mul_advantageKernelOne_optimalKernelFeatures_col
    (hdet : IsDeterministicMDP P) {d : ℕ} (hd : d ≤ Fintype.card (S × A)) (i : Fin d) :
    (diagRhoInv (stationaryDist hP hπ₀ hIrr) * advantageKernelOne hP hπ₀ hIrr) *ᵥ
        (fun sa ↦ optimalKernelFeatures (stationaryDist hP hπ₀ hIrr)
          (isHermitian_diagRho_mul_symLaplacianOneInv hP hπ₀ hIrr) hd sa i) =
      detOneEigVal hP hπ₀ hIrr (Fin.castLE hd i) •
        (fun sa ↦ optimalKernelFeatures (stationaryDist hP hπ₀ hIrr)
          (isHermitian_diagRho_mul_symLaplacianOneInv hP hπ₀ hIrr) hd sa i) := by
  let ρ := stationaryDist hP hπ₀ hIrr
  let hK := isHermitian_diagRho_mul_symLaplacianOneInv hP hπ₀ hIrr
  have hρ := fun sa ↦ stationaryDist_pos hP hπ₀ hIrr sa
  by_cases hi : (i : ℕ) + 1 < Fintype.card (S × A)
  · rw [diagRhoInv_mul_advantageKernelOne_mulVec_of_isZeroMean hP hπ₀ hIrr hdet
      (isZeroMean_optimalKernelFeatures_symLaplacianOneInv_col hP hπ₀ hIrr hdet hd i hi),
      Matrix.sub_mulVec, Matrix.one_mulVec,
      show symLaplacianOneInv hP hπ₀ hIrr *ᵥ (fun sa ↦ optimalKernelFeatures ρ hK hd sa i) =
          kernelEigenvalues ρ hK (Fin.castLE hd i) •
            (fun sa ↦ optimalKernelFeatures ρ hK hd sa i) by
        have hcol := diagRhoInv_mul_optimalKernelFeatures_col hρ hK hd i
        change (diagRhoInv ρ * (diagRho ρ * symLaplacianOneInv hP hπ₀ hIrr)) *ᵥ _ = _ at hcol
        rwa [← Matrix.mul_assoc, diagRhoInv_mul_diagRho fun sa ↦ (hρ sa).ne', Matrix.one_mul]
          at hcol]
    simp only [detOneEigVal, show ((Fin.castLE hd i : Fin (Fintype.card (S × A))) : ℕ) + 1 <
      Fintype.card (S × A) by simpa using hi, ↓reduceIte, sub_smul, one_smul]; rfl
  · have hlast : ¬ ((Fin.castLE hd i : Fin (Fintype.card (S × A))) : ℕ) + 1 <
        Fintype.card (S × A) := by simpa using hi
    obtain ⟨c, hc⟩ :=
      last_col_optimalKernelFeatures_symLaplacianOneInv_eq_smul_one hP hπ₀ hIrr hdet
    rw [show (fun sa ↦ optimalKernelFeatures ρ hK hd sa i) = c • (1 : S × A → ℝ) by
        rw [show (fun sa ↦ optimalKernelFeatures ρ hK hd sa i) =
            fun sa ↦ optimalKernelFeatures ρ hK le_rfl sa (Fin.castLE hd i) by
          ext sa; simp [optimalKernelFeatures_apply],
          show Fin.castLE hd i = ⟨Fintype.card (S × A) - 1,
            Nat.sub_lt Fintype.card_pos one_pos⟩ from Fin.ext (by
              simp only [Fin.val_castLE]; have := i.isLt; omega)]; exact hc,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_smul, advantageKernelOne_mulVec_one hP hπ₀ hIrr,
      smul_zero, Matrix.mulVec_zero, detOneEigVal, ite_eq_right_iff.mpr (fun h ↦ absurd h hlast),
      zero_smul]
/-- **Theorem (`thm:lap`), trace formula (`L979-980`)**: for `d ≤ |S × A|`, the top `d`
eigenfunctions of `Δ₁⁻¹ + (Δ₁⁻¹)*` satisfy
`Tr(Φ_lapᵀ * A_{π₀} * Φ_lap) = ∑_{i < d} λ_i(A_{π₀})`. -/
theorem trace_optimalKernelFeatures_symLaplacianOneInv_eq_sum_kernelEigenvalues
    (hdet : IsDeterministicMDP P) {d : ℕ} (hd : d ≤ Fintype.card (S × A)) :
    ((optimalKernelFeatures (stationaryDist hP hπ₀ hIrr)
        (isHermitian_diagRho_mul_symLaplacianOneInv hP hπ₀ hIrr) hd)ᵀ *
        advantageKernelOne hP hπ₀ hIrr *
        optimalKernelFeatures (stationaryDist hP hπ₀ hIrr)
          (isHermitian_diagRho_mul_symLaplacianOneInv hP hπ₀ hIrr) hd).trace =
      ∑ i : Fin d, kernelEigenvalues (stationaryDist hP hπ₀ hIrr)
        (isHermitian_advantageKernelOne hP hπ₀ hIrr) (Fin.castLE hd i) := by
  let ρ := stationaryDist hP hπ₀ hIrr
  let hK := isHermitian_diagRho_mul_symLaplacianOneInv hP hπ₀ hIrr
  have hρ := fun sa ↦ stationaryDist_pos hP hπ₀ hIrr sa
  rw [trace_quad_of_orthonormal_eigenvectors hρ
    (isL2RhoOrthonormal_optimalKernelFeatures hρ hK hd)
    (diagRhoInv_mul_advantageKernelOne_optimalKernelFeatures_col hP hπ₀ hIrr hdet hd)]
  exact Finset.sum_congr rfl fun i _ ↦ (kernelEigenvalues_eq_of_orthonormal_eigenbasis hρ
    (isHermitian_advantageKernelOne hP hπ₀ hIrr)
    (isL2RhoOrthonormal_optimalKernelFeatures hρ hK le_rfl)
    (detOneEigVal_antitone hP hπ₀ hIrr hdet)
    (diagRhoInv_mul_advantageKernelOne_optimalKernelFeatures_col hP hπ₀ hIrr hdet le_rfl)
    (Fin.castLE hd i)).symm
/-- **Theorem (`thm:lap`), spectral optimality (`L979-980`)**: in a deterministic environment at
`γ = 1`, the top `d` eigenfunctions of `Δ₁⁻¹ + (Δ₁⁻¹)*` maximize `Tr(Φᵀ * A_{π₀} * Φ)` over all
`L²(ρ)`-orthonormal `d`-frames `Φ`. -/
theorem trace_le_trace_optimalKernelFeatures_symLaplacianOneInv (hdet : IsDeterministicMDP P)
    {d : ℕ} {Φ : Matrix (S × A) (Fin d) ℝ}
    (hΦ : IsL2RhoOrthonormal (stationaryDist hP hπ₀ hIrr) Φ) :
    (Φᵀ * advantageKernelOne hP hπ₀ hIrr * Φ).trace ≤
      ((optimalKernelFeatures (stationaryDist hP hπ₀ hIrr)
          (isHermitian_diagRho_mul_symLaplacianOneInv hP hπ₀ hIrr)
          (card_le_of_isL2RhoOrthonormal (stationaryDist_pos hP hπ₀ hIrr) hΦ))ᵀ *
        advantageKernelOne hP hπ₀ hIrr * optimalKernelFeatures (stationaryDist hP hπ₀ hIrr)
          (isHermitian_diagRho_mul_symLaplacianOneInv hP hπ₀ hIrr)
          (card_le_of_isL2RhoOrthonormal (stationaryDist_pos hP hπ₀ hIrr) hΦ)).trace := by
  have hρ := fun sa ↦ stationaryDist_pos hP hπ₀ hIrr sa
  rw [trace_optimalKernelFeatures_symLaplacianOneInv_eq_sum_kernelEigenvalues hP hπ₀ hIrr hdet
    (card_le_of_isL2RhoOrthonormal hρ hΦ)]
  exact trace_orthonormal_quad_le_sum_kernelEigenvalues hρ
    (isHermitian_advantageKernelOne hP hπ₀ hIrr) hΦ
/-- Scattered-reward optimality of the top `d` eigenfunctions of `Δ₁⁻¹ + (Δ₁⁻¹)*` at `γ = 1`. -/
theorem scattered_objective_optimalKernelFeatures_symLaplacianOneInv_eq
    (hdet : IsDeterministicMDP P) (a b : ℝ) {d : ℕ} (hd : d ≤ Fintype.card (S × A)) :
    let ρ := stationaryDist hP hπ₀ hIrr
    let Φ := optimalKernelFeatures ρ (isHermitian_diagRho_mul_symLaplacianOneInv hP hπ₀ hIrr) hd
    a * (Φᵀ * advantageKernelOne hP hπ₀ hIrr * Φ).trace -
        b * (constFeatureProj ρ Φ ⬝ᵥ (advantageKernelOne hP hπ₀ hIrr *ᵥ constFeatureProj ρ Φ)) =
      a * ∑ i : Fin d, kernelEigenvalues ρ (isHermitian_advantageKernelOne hP hπ₀ hIrr)
        (Fin.castLE hd i) := by
  intro ρ Φ; have hρ := fun sa ↦ stationaryDist_pos hP hπ₀ hIrr sa
  rw [quad_constFeatureProj_eq_zero_of_eigenvectors hρ (posSemidef_advantageKernelOne hP hπ₀ hIrr)
      (advantageKernelOne_mulVec_one hP hπ₀ hIrr) (isL2RhoOrthonormal_optimalKernelFeatures hρ
        (isHermitian_diagRho_mul_symLaplacianOneInv hP hπ₀ hIrr) hd)
      (fun i ↦ ⟨_, diagRhoInv_mul_advantageKernelOne_optimalKernelFeatures_col hP hπ₀ hIrr
        hdet hd i⟩), mul_zero, sub_zero,
    trace_optimalKernelFeatures_symLaplacianOneInv_eq_sum_kernelEigenvalues hP hπ₀ hIrr hdet hd]

end GammaOneProperties

end DeterministicGammaOne

section ReversibilityAndCounterexample

section ReversibleCase

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
  [Nonempty S] [Nonempty A] {P : S → A → S → ℝ} {π₀ : Matrix S A ℝ}
  (hP : IsMDPTransitionKernel P) (hπ₀ : IsStochasticMatrix π₀)
  (hIrr : (stateActionTransition P π₀).IsIrreducible)
  (hrev : l2RhoAdjoint (stationaryDist hP hπ₀ hIrr)
    (stateActionTransition P π₀) = stateActionTransition P π₀)
include hP hπ₀ hIrr hrev

/-- If `P_{π₀}` is reversible (`L²(ρ)`-self-adjoint), then `laplacianOneInv` is
`L²(ρ)`-self-adjoint. -/
theorem l2RhoAdjoint_laplacianOneInv_eq_of_reversible :
    l2RhoAdjoint (stationaryDist hP hπ₀ hIrr) (laplacianOneInv hP hπ₀ hIrr) =
      laplacianOneInv hP hπ₀ hIrr := by
  let ρ := stationaryDist hP hπ₀ hIrr
  let hU := hIrr.isUnichain (isStochasticMatrix_stateActionTransition hP hπ₀)
  let Pstat : Matrix (S × A) (S × A) ℝ := hU.stationaryMatrix
  have hρ := fun sa ↦ (stationaryDist_pos hP hπ₀ hIrr sa).ne'
  have hadj_Pstat : l2RhoAdjoint ρ Pstat = Pstat := by
    ext i j; have hri := hρ i; dsimp only [ρ] at hri ⊢; rw [stationaryDist_def] at hri ⊢
    simp only [l2RhoAdjoint_apply, Pstat, Matrix.IsUnichain.stationaryMatrix_apply]
    field_simp [hri]
  calc l2RhoAdjoint ρ (laplacianOneInv hP hπ₀ hIrr)
      = l2RhoAdjoint ρ (laplacianOneInv hP hπ₀ hIrr) * (1 - Pstat) := by
          rw [Matrix.mul_sub, Matrix.mul_one, show l2RhoAdjoint ρ (laplacianOneInv hP hπ₀ hIrr) *
              Pstat = 0 by
            rw [← hadj_Pstat, ← l2RhoAdjoint_mul hρ, laplacianOneInv_def,
              hU.stationaryMatrix_mul_deviationMatrix]; ext i j; simp [l2RhoAdjoint_apply],
            sub_zero]
    _ = (l2RhoAdjoint ρ (laplacianOneInv hP hπ₀ hIrr) * laplacian P 1 π₀) *
          laplacianOneInv hP hπ₀ hIrr := by
          rw [Matrix.mul_assoc, laplacian_one_eq_one_sub, laplacianOneInv_def,
            hU.one_sub_mul_deviationMatrix]
    _ = (1 - Pstat) * laplacianOneInv hP hπ₀ hIrr := by
          rw [show laplacian P 1 π₀ = l2RhoAdjoint ρ (laplacian P 1 π₀) by
              rw [laplacian_one_eq_one_sub, l2RhoAdjoint_sub, l2RhoAdjoint_one hρ, hrev],
            ← l2RhoAdjoint_mul hρ, laplacian_one_eq_one_sub, laplacianOneInv_def,
            hU.one_sub_mul_deviationMatrix, l2RhoAdjoint_sub, l2RhoAdjoint_one hρ, hadj_Pstat]
    _ = laplacianOneInv hP hπ₀ hIrr := by
          rw [Matrix.sub_mul, Matrix.one_mul, laplacianOneInv_def,
            hU.stationaryMatrix_mul_deviationMatrix, sub_zero]
/-- In the reversible case, `symLaplacianOneInv = 2 • laplacianOneInv`. -/
theorem symLaplacianOneInv_eq_two_smul_of_reversible :
    symLaplacianOneInv hP hπ₀ hIrr = (2 : ℝ) • laplacianOneInv hP hπ₀ hIrr := by
  rw [symLaplacianOneInv_def, l2RhoAdjoint_laplacianOneInv_eq_of_reversible hP hπ₀ hIrr hrev,
    two_smul]
/-- Reversibility identity (`L996-997`): if `P_{π₀}` is reversible, then on `L²_0(ρ)` we have
`(Δ₁ + Δ₁*) *ᵥ (symLaplacianOneInv *ᵥ r) = 4 • r`, i.e., `Δ₁⁻¹ + (Δ₁⁻¹)* = 4 (Δ₁ + Δ₁*)⁻¹`. -/
theorem laplacian_one_add_adjoint_mulVec_symLaplacianOneInv_of_reversible {r : S × A → ℝ}
    (hr : IsZeroMean (stationaryDist hP hπ₀ hIrr) r) :
    (laplacian P 1 π₀ + l2RhoAdjoint (stationaryDist hP hπ₀ hIrr) (laplacian P 1 π₀)) *ᵥ
        (symLaplacianOneInv hP hπ₀ hIrr *ᵥ r) = (4 : ℝ) • r := by
  let ρ := stationaryDist hP hπ₀ hIrr; have hρ := fun sa ↦ (stationaryDist_pos hP hπ₀ hIrr sa).ne'
  rw [show l2RhoAdjoint ρ (laplacian P 1 π₀) = laplacian P 1 π₀ by
      rw [laplacian_one_eq_one_sub, l2RhoAdjoint_sub, l2RhoAdjoint_one hρ, hrev],
    symLaplacianOneInv_eq_two_smul_of_reversible hP hπ₀ hIrr hrev, ← two_smul ℝ,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul,
    laplacian_one_mulVec_laplacianOneInv hP hπ₀ hIrr hr]; norm_num

end ReversibleCase

section NonReversibleCounterexample

/-- Deterministic next-state map on `Fin 3 × Fin 2` yielding a non-reversible irreducible MDP. -/
def nonrevNextState (s : Fin 3) (a : Fin 2) : Fin 3 :=
  match s, a with | 0, 0 => 1 | 0, 1 => 2 | 1, 0 => 2 | 1, 1 => 0 | 2, _ => 0
/-- Definitional formula for `nonrevNextState`. -/
lemma nonrevNextState_def (s : Fin 3) (a : Fin 2) : nonrevNextState s a =
    match s, a with | 0, 0 => 1 | 0, 1 => 2 | 1, 0 => 2 | 1, 1 => 0 | 2, _ => 0 := (rfl)
/-- Pointwise evaluation of `nonrevNextState`. -/
@[simp, grind =] lemma nonrevNextState_apply (s : Fin 3) (a : Fin 2) : nonrevNextState s a =
    match s, a with | 0, 0 => 1 | 0, 1 => 2 | 1, 0 => 2 | 1, 1 => 0 | 2, _ => 0 := (rfl)
/-- Deterministic MDP transition kernel for the `Fin 3 × Fin 2` counterexample. -/
def nonrevKernel : Fin 3 → Fin 2 → Fin 3 → ℝ := deterministicTransitionKernel nonrevNextState
/-- Definitional formula for `nonrevKernel`. -/
lemma nonrevKernel_def : nonrevKernel = deterministicTransitionKernel nonrevNextState := (rfl)
/-- Entrywise evaluation of `nonrevKernel`. -/
@[simp, grind =] lemma nonrevKernel_apply (s : Fin 3) (a : Fin 2) (s' : Fin 3) :
    nonrevKernel s a s' = if s' = nonrevNextState s a then 1 else 0 := (rfl)
/-- Uniform policy `(1/2, 1/2)` on `Fin 3 × Fin 2`. -/
noncomputable def nonrevPolicy : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
/-- Definitional formula for `nonrevPolicy`. -/
lemma nonrevPolicy_def : nonrevPolicy = Matrix.of fun _ _ ↦ (1 / 2 : ℝ) := (rfl)
/-- Entrywise evaluation of `nonrevPolicy`. -/
@[simp, grind =] lemma nonrevPolicy_apply (s : Fin 3) (a : Fin 2) :
    nonrevPolicy s a = 1 / 2 := (rfl)
/-- `nonrevKernel` is a valid MDP transition kernel. -/
theorem isMDPTransitionKernel_nonrevKernel : IsMDPTransitionKernel nonrevKernel :=
  isMDPTransitionKernel_deterministicTransitionKernel nonrevNextState
/-- `nonrevKernel` is deterministic. -/
theorem isDeterministicMDP_nonrevKernel : IsDeterministicMDP nonrevKernel :=
  isDeterministicMDP_deterministicTransitionKernel nonrevNextState
/-- `nonrevPolicy` is row-stochastic. -/
theorem isStochasticMatrix_nonrevPolicy : IsStochasticMatrix nonrevPolicy := by
  rw [isStochasticMatrix_iff]; exact ⟨fun _ _ ↦ by norm_num, fun _ ↦ by simp⟩
/-- `stateActionTransition nonrevKernel nonrevPolicy` is irreducible. -/
theorem isIrreducible_nonrevTransition :
    (stateActionTransition nonrevKernel nonrevPolicy).IsIrreducible := by
  let M := stateActionTransition nonrevKernel nonrevPolicy
  refine ⟨(isStochasticMatrix_stateActionTransition isMDPTransitionKernel_nonrevKernel
    isStochasticMatrix_nonrevPolicy).nonneg, ?_⟩
  let _ : Quiver (Fin 3 × Fin 2) := Matrix.toQuiver M
  have hedge : ∀ sa sa' : Fin 3 × Fin 2, sa'.1 = nonrevNextState sa.1 sa.2 → (sa ⟶ sa') :=
    fun sa sa' h ↦ ⟨by simp [M, stateActionTransition_apply, h]⟩
  have hto : ∀ sa : Fin 3 × Fin 2, Nonempty {p : Quiver.Path sa (0, 0) // 0 < p.length} := by
    intro ⟨s, a⟩; fin_cases s <;> fin_cases a
    · exact ⟨⟨.cons (.cons .nil (hedge _ (1, 1) rfl)) (hedge _ (0, 0) rfl), by simp⟩⟩
    · exact ⟨⟨.cons (.cons .nil (hedge _ (2, 0) rfl)) (hedge _ (0, 0) rfl), by simp⟩⟩
    · exact ⟨⟨.cons (.cons .nil (hedge _ (2, 0) rfl)) (hedge _ (0, 0) rfl), by simp⟩⟩
    · exact ⟨⟨(hedge (1, 1) (0, 0) rfl).toPath, by simp⟩⟩
    · exact ⟨⟨(hedge (2, 0) (0, 0) rfl).toPath, by simp⟩⟩
    · exact ⟨⟨(hedge (2, 1) (0, 0) rfl).toPath, by simp⟩⟩
  have hfrom : ∀ sa' : Fin 3 × Fin 2, Nonempty {p : Quiver.Path (0, 0) sa' // 0 < p.length} := by
    intro ⟨s', a'⟩; fin_cases s'
    · exact ⟨⟨.cons (.cons .nil (hedge _ (1, 1) rfl)) (hedge _ (0, a') rfl), by simp⟩⟩
    · exact ⟨⟨(hedge (0, 0) (1, a') rfl).toPath, by simp⟩⟩
    · exact ⟨⟨.cons (.cons .nil (hedge _ (1, 0) rfl)) (hedge _ (2, a') rfl), by simp⟩⟩
  intro sa sa'; obtain ⟨p1, hp1⟩ := hto sa; obtain ⟨p2, hp2⟩ := hfrom sa'
  exact ⟨p1.comp p2, by simp; omega⟩
private noncomputable def nonrevRho (sa : Fin 3 × Fin 2) : ℝ :=
  if sa.1 = 0 then 2 / 9 else if sa.1 = 1 then 1 / 9 else 1 / 6
private lemma stationaryDist_nonrev_eq :
    stationaryDist isMDPTransitionKernel_nonrevKernel isStochasticMatrix_nonrevPolicy
      isIrreducible_nonrevTransition = nonrevRho := by
  let M := stateActionTransition nonrevKernel nonrevPolicy
  let hU := isIrreducible_nonrevTransition.isUnichain
    (isStochasticMatrix_stateActionTransition isMDPTransitionKernel_nonrevKernel
      isStochasticMatrix_nonrevPolicy)
  have hstat : nonrevRho ᵥ* M = nonrevRho := by
    ext ⟨s', a'⟩; fin_cases s' <;> fin_cases a' <;> simp [Matrix.vecMul, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, M, nonrevRho] <;> norm_num
  have hsum : ∑ sa : Fin 3 × Fin 2, nonrevRho sa = 1 := by
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, nonrevRho]; norm_num
  have hmul := congrArg (fun v ↦ v ᵥ* hU.fundamentalMatrix) (show
      (nonrevRho - hU.stationary) ᵥ* (1 - M + hU.stationaryMatrix) = 0 by
    rw [Matrix.sub_vecMul,
      show nonrevRho ᵥ* (1 - M + hU.stationaryMatrix) = hU.stationary by
        rw [Matrix.vecMul_add, Matrix.vecMul_sub, Matrix.vecMul_one, hstat, sub_self, zero_add]
        ext sa; simp [Matrix.vecMul, dotProduct, ← Finset.sum_mul, hsum],
      show hU.stationary ᵥ* (1 - M + hU.stationaryMatrix) = hU.stationary by
        rw [Matrix.vecMul_add, Matrix.vecMul_sub, Matrix.vecMul_one,
          hU.isStationaryMeasure_stationary, sub_self, zero_add]
        ext sa; simp [Matrix.vecMul, dotProduct, ← Finset.sum_mul,
          hU.isProbDist_stationary.sum_eq_one], sub_self])
  rw [Matrix.vecMul_vecMul, hU.one_sub_add_stationaryMatrix_mul_fundamentalMatrix,
    Matrix.vecMul_one, Matrix.zero_vecMul, sub_eq_zero] at hmul
  rw [stationaryDist_def]; exact hmul.symm
private noncomputable def nonrevR0 : Fin 3 × Fin 2 → ℝ :=
  fun sa ↦ if sa = (0, 0) then 1 else if sa = (0, 1) then -1 else 0
private noncomputable def nonrevW0 : Fin 3 × Fin 2 → ℝ :=
  fun sa ↦ if sa.1 = 0 then -1 / 9 else if sa.1 = 1 then 8 / 9 else -4 / 9
private lemma nonrev_hadj_inv_solve {u v : Fin 3 × Fin 2 → ℝ}
    (hu : IsZeroMean (stationaryDist isMDPTransitionKernel_nonrevKernel
      isStochasticMatrix_nonrevPolicy isIrreducible_nonrevTransition) u)
    (huv : l2RhoAdjoint (stationaryDist isMDPTransitionKernel_nonrevKernel
      isStochasticMatrix_nonrevPolicy isIrreducible_nonrevTransition)
      (laplacian nonrevKernel 1 nonrevPolicy) *ᵥ u = v) :
    l2RhoAdjoint (stationaryDist isMDPTransitionKernel_nonrevKernel
      isStochasticMatrix_nonrevPolicy isIrreducible_nonrevTransition)
      (laplacianOneInv isMDPTransitionKernel_nonrevKernel isStochasticMatrix_nonrevPolicy
        isIrreducible_nonrevTransition) *ᵥ v = u := by
  let hP := isMDPTransitionKernel_nonrevKernel; let hπ := isStochasticMatrix_nonrevPolicy
  let hIrr := isIrreducible_nonrevTransition; let ρ := stationaryDist hP hπ hIrr
  have hρ := fun sa ↦ (stationaryDist_pos hP hπ hIrr sa).ne'
  have hU := hIrr.isUnichain (isStochasticMatrix_stateActionTransition hP hπ)
  have hPstat_u : hU.stationaryMatrix *ᵥ u = 0 := by
    ext sa; simp only [Matrix.mulVec, dotProduct, Matrix.IsUnichain.stationaryMatrix_apply,
      Pi.zero_apply]
    have hzm := (isZeroMean_def ρ u).mp hu; dsimp only [ρ] at hzm
    rw [stationaryDist_def] at hzm; exact hzm
  have hadj_Pstat : l2RhoAdjoint ρ hU.stationaryMatrix = hU.stationaryMatrix := by
    ext i j; have hri := hρ i; dsimp only [ρ] at hri ⊢; rw [stationaryDist_def] at hri ⊢
    simp only [l2RhoAdjoint_apply, Matrix.IsUnichain.stationaryMatrix_apply]; field_simp [hri]
  rw [← huv, Matrix.mulVec_mulVec,
    show l2RhoAdjoint ρ (laplacianOneInv hP hπ hIrr) *
        l2RhoAdjoint ρ (laplacian nonrevKernel 1 nonrevPolicy) = 1 - hU.stationaryMatrix by
      rw [← l2RhoAdjoint_mul hρ, laplacian_one_eq_one_sub, laplacianOneInv_def,
        hU.one_sub_mul_deviationMatrix, l2RhoAdjoint_sub, l2RhoAdjoint_one hρ, hadj_Pstat],
    Matrix.sub_mulVec, Matrix.one_mulVec, hPstat_u, sub_zero]
private lemma nonrev_sym_r0 :
    let hP := isMDPTransitionKernel_nonrevKernel; let hπ := isStochasticMatrix_nonrevPolicy
    let hIrr := isIrreducible_nonrevTransition; let ρ := stationaryDist hP hπ hIrr
    IsZeroMean ρ nonrevR0 ∧ IsZeroMean ρ nonrevW0 ∧
      symLaplacianOneInv hP hπ hIrr *ᵥ nonrevR0 = (2 : ℝ) • nonrevR0 + nonrevW0 ∧
      ((laplacian nonrevKernel 1 nonrevPolicy +
        l2RhoAdjoint ρ (laplacian nonrevKernel 1 nonrevPolicy)) *ᵥ
        (symLaplacianOneInv hP hπ hIrr *ᵥ nonrevR0)) (0, 0) = 3 := by
  intro hP hπ hIrr ρ; have hρ_eq : ρ = nonrevRho := stationaryDist_nonrev_eq
  have hr0_zm : IsZeroMean ρ nonrevR0 := by
    rw [isZeroMean_def, hρ_eq]; simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
      Fin.sum_univ_two, nonrevRho, nonrevR0]
  have hw0_zm : IsZeroMean ρ nonrevW0 := by
    rw [isZeroMean_def, hρ_eq]; simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
      Fin.sum_univ_two, nonrevRho, nonrevW0]; norm_num
  have hΔr0 : laplacian nonrevKernel 1 nonrevPolicy *ᵥ nonrevR0 = nonrevR0 := by
    ext ⟨s, a⟩; fin_cases s <;> fin_cases a <;> simp [Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, nonrevR0]
  have hΔadj_z0 : l2RhoAdjoint ρ (laplacian nonrevKernel 1 nonrevPolicy) *ᵥ
      (nonrevR0 + nonrevW0) = nonrevR0 := by
    ext ⟨s, a⟩; fin_cases s <;> fin_cases a <;> simp [hρ_eq, nonrevRho, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, nonrevR0, nonrevW0] <;>
      norm_num
  have hsym_r0 : symLaplacianOneInv hP hπ hIrr *ᵥ nonrevR0 = (2 : ℝ) • nonrevR0 + nonrevW0 := by
    have hDr0 : laplacianOneInv hP hπ hIrr *ᵥ nonrevR0 = nonrevR0 := by
      nth_rw 1 [← hΔr0]; exact laplacianOneInv_mulVec_laplacian_one hP hπ hIrr hr0_zm
    have hz0_zm : IsZeroMean ρ (nonrevR0 + nonrevW0) := by
      rw [isZeroMean_def, dotProduct_add, (isZeroMean_def ρ nonrevR0).mp hr0_zm,
        (isZeroMean_def ρ nonrevW0).mp hw0_zm, add_zero]
    rw [symLaplacianOneInv_def, Matrix.add_mulVec, hDr0, nonrev_hadj_inv_solve hz0_zm hΔadj_z0]
    ext sa; simp; ring
  refine ⟨hr0_zm, hw0_zm, hsym_r0, ?_⟩
  rw [hsym_r0]; simp [hρ_eq, nonrevRho, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Fin.sum_univ_three, Fin.sum_univ_two, nonrevR0, nonrevW0]; norm_num
/-- Non-reversibility counterexample (`L995-996, 1011-1012`): for the deterministic irreducible
`Fin 3 × Fin 2` MDP `(nonrevKernel, nonrevPolicy)`, symmetrizing does not commute with taking the
inverse: `symLaplacianOneInv` does not commute with `Δ₁ + Δ₁*`. -/
theorem symLaplacianOneInv_nonrev_not_commute :
    let hP := isMDPTransitionKernel_nonrevKernel; let hπ := isStochasticMatrix_nonrevPolicy
    let hIrr := isIrreducible_nonrevTransition; let ρ := stationaryDist hP hπ hIrr
    let SΔ := laplacian nonrevKernel 1 nonrevPolicy +
      l2RhoAdjoint ρ (laplacian nonrevKernel 1 nonrevPolicy)
    symLaplacianOneInv hP hπ hIrr * SΔ ≠ SΔ * symLaplacianOneInv hP hπ hIrr := by
  intro hP hπ hIrr ρ SΔ hcomm; have hρ_eq : ρ = nonrevRho := stationaryDist_nonrev_eq
  obtain ⟨_, hw0_zm, hsym_r0, hLHS_00⟩ := nonrev_sym_r0
  let m0 : Fin 3 × Fin 2 → ℝ := fun sa ↦ if sa.1 = 0 then 0 else if sa.1 = 1 then 1 else -2 / 3
  let y0 : Fin 3 × Fin 2 → ℝ := fun sa ↦ match sa with
    | (0, 0) => 20 / 27 | (0, 1) => -16 / 27
    | (1, 0) => 11 / 27 | (1, 1) => 29 / 27 | (2, _) => -16 / 27
  have hRHS_00 : (symLaplacianOneInv hP hπ hIrr *ᵥ (SΔ *ᵥ nonrevR0)) (0, 0) = 85 / 27 := by
    rw [show SΔ *ᵥ nonrevR0 = (2 : ℝ) • nonrevR0 - m0 by
        ext ⟨s, a⟩; fin_cases s <;> fin_cases a <;> simp [SΔ, hρ_eq, nonrevRho, Matrix.mulVec,
          dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, nonrevR0, m0]
          <;> norm_num,
      Matrix.mulVec_sub, Matrix.mulVec_smul, hsym_r0, symLaplacianOneInv_def, Matrix.add_mulVec,
      show laplacianOneInv hP hπ hIrr *ᵥ m0 = y0 by
        rw [show m0 = laplacian nonrevKernel 1 nonrevPolicy *ᵥ y0 by
          ext ⟨s, a⟩; fin_cases s <;> fin_cases a <;> simp [Matrix.mulVec, dotProduct,
            Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, y0, m0] <;> norm_num]
        exact laplacianOneInv_mulVec_laplacian_one hP hπ hIrr (by
          rw [isZeroMean_def, stationaryDist_nonrev_eq]; simp [dotProduct, Fintype.sum_prod_type,
            Fin.sum_univ_three, Fin.sum_univ_two, nonrevRho, y0]; norm_num),
      nonrev_hadj_inv_solve hw0_zm (by
        ext ⟨s, a⟩; fin_cases s <;> fin_cases a <;> simp [stationaryDist_nonrev_eq, nonrevRho,
          Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two,
          nonrevW0, m0] <;> norm_num)]
    simp [nonrevR0, nonrevW0, y0]; norm_num
  have heq := congrFun (congrArg (fun A ↦ A *ᵥ nonrevR0) hcomm) (0, 0)
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hRHS_00, hLHS_00] at heq; norm_num at heq
/-- In the non-reversible `Fin 3 × Fin 2` deterministic MDP, `(Δ₁ + Δ₁*) * symLaplacianOneInv`
fails to be `4 • I` on `L²_0(ρ)`. -/
theorem laplacian_add_adjoint_mulVec_symLaplacianOneInv_nonrev_ne_four_smul :
    let hP := isMDPTransitionKernel_nonrevKernel; let hπ := isStochasticMatrix_nonrevPolicy
    let hIrr := isIrreducible_nonrevTransition; let ρ := stationaryDist hP hπ hIrr
    let SΔ := laplacian nonrevKernel 1 nonrevPolicy +
      l2RhoAdjoint ρ (laplacian nonrevKernel 1 nonrevPolicy)
    ∃ r : Fin 3 × Fin 2 → ℝ, IsZeroMean ρ r ∧
      SΔ *ᵥ (symLaplacianOneInv hP hπ hIrr *ᵥ r) ≠ (4 : ℝ) • r := by
  intro hP hπ hIrr ρ SΔ; obtain ⟨hr0_zm, _, _, hLHS_00⟩ := nonrev_sym_r0
  refine ⟨nonrevR0, hr0_zm, fun heq ↦ ?_⟩
  have h00 := congrFun heq (0, 0); dsimp only [SΔ, ρ] at h00; rw [hLHS_00] at h00
  simp [nonrevR0] at h00

end NonReversibleCounterexample

end ReversibilityAndCounterexample

section DeterministicGammaZero

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]

/-- Transition Gram matrix `Mᵀ * diag(ρ) * M`, representing `diag(ρ) * M* * M` in `L²(ρ)`. -/
def transitionGramMatrix (ρ : S × A → ℝ) (M : Matrix (S × A) (S × A) ℝ) :
    Matrix (S × A) (S × A) ℝ := Mᵀ * diagRho ρ * M
/-- Definitional formula for `transitionGramMatrix`. -/
lemma transitionGramMatrix_def (ρ : S × A → ℝ) (M : Matrix (S × A) (S × A) ℝ) :
    transitionGramMatrix ρ M = Mᵀ * diagRho ρ * M := (rfl)
/-- Entrywise evaluation of `transitionGramMatrix`. -/
@[simp, grind =] lemma transitionGramMatrix_apply (ρ : S × A → ℝ) (M : Matrix (S × A) (S × A) ℝ)
    (i j : S × A) : transitionGramMatrix ρ M i j = ∑ k : S × A, M k i * ρ k * M k j := by
  simp only [transitionGramMatrix_def, Matrix.mul_apply, Matrix.transpose_apply, diagRho_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
/-- Symmetry of `transitionGramMatrix`. -/
theorem isSymm_transitionGramMatrix (ρ : S × A → ℝ) (M : Matrix (S × A) (S × A) ℝ) :
    (transitionGramMatrix ρ M).IsSymm := by
  rw [Matrix.IsSymm, transitionGramMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, diagRho_transpose, Matrix.mul_assoc]
/-- Hermitian symmetry of `transitionGramMatrix`. -/
theorem isHermitian_transitionGramMatrix (ρ : S × A → ℝ) (M : Matrix (S × A) (S × A) ℝ) :
    (transitionGramMatrix ρ M).IsHermitian :=
  isHermitian_iff_isSymm_real.mpr (isSymm_transitionGramMatrix ρ M)
/-- Operator correspondence `diag(ρ)⁻¹ * (Mᵀ * diag(ρ) * M) = M* * M`. -/
theorem diagRhoInv_mul_transitionGramMatrix_eq (ρ : S × A → ℝ) (M : Matrix (S × A) (S × A) ℝ) :
    diagRhoInv ρ * transitionGramMatrix ρ M = l2RhoAdjoint ρ M * M := by
  simp only [transitionGramMatrix_def, l2RhoAdjoint_def, Matrix.mul_assoc]

section GammaZeroIdentities

variable {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (hdet : IsDeterministicMDP P)
  {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀) {ρ : S × A → ℝ} (hρ : ∀ sa, ρ sa ≠ 0)
  (hstat : IsStationaryMeasure (stateActionTransition P π₀) ρ)
include hP hdet hπ₀ hρ hstat

/-- **Proposition (`prop:gamma0`), quadratic form identity (`L1026-1028`)**:
for a deterministic MDP at `γ = 0`, `rᵀ A_{π₀} r = ⟨r, (I - P_{π₀}* P_{π₀}) r⟩_{L²(ρ)}`. -/
theorem advantageKernel_zero_quadratic_eq_of_isDeterministicMDP (r : S → A → ℝ) :
    Function.uncurry r ⬝ᵥ (advantageKernel P ρ 0 π₀ *ᵥ Function.uncurry r) =
      l2RhoInner ρ (Function.uncurry r)
        ((1 - l2RhoAdjoint ρ (stateActionTransition P π₀) * stateActionTransition P π₀) *ᵥ
          Function.uncurry r) := by
  rw [advantageKernel_quadratic_eq_l2RhoNormSq hP ρ le_rfl zero_lt_one hπ₀ r,
    ← advNormSq_qValue hP ρ r le_rfl zero_lt_one hπ₀, qValue_zero_discount,
    advNormSq_eq_sub_stateActionTransition_of_isDeterministicMDP hdet hπ₀ hstat,
    ← l2RhoInner_self_eq_l2RhoNormSq, ← l2RhoInner_self_eq_l2RhoNormSq,
    l2RhoInner_mulVec_left hρ, Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    l2RhoInner_sub_right]
/-- Matrix identity at `γ = 0`:
`advantageKernel P ρ 0 π₀ = diag(ρ) - transitionGramMatrix ρ P_{π₀}`. -/
theorem advantageKernel_zero_eq_sub_transitionGramMatrix_of_isDeterministicMDP :
    advantageKernel P ρ 0 π₀ =
      diagRho ρ - transitionGramMatrix ρ (stateActionTransition P π₀) := by
  refine eq_of_isSymm_of_dotProduct_mulVec_self_eq (isSymm_advantageKernel P ρ 0 π₀)
    (Matrix.IsSymm.sub (diagRho_transpose ρ)
      (isSymm_transitionGramMatrix ρ (stateActionTransition P π₀))) fun x ↦ ?_
  have hq := advantageKernel_zero_quadratic_eq_of_isDeterministicMDP hP hdet hπ₀ hρ hstat
    (Function.curry x)
  rw [Function.uncurry_curry, Matrix.sub_mulVec, Matrix.one_mulVec, l2RhoInner_sub_right,
    l2RhoInner_eq_dotProduct_diagRho_mulVec, l2RhoInner_eq_dotProduct_diagRho_mulVec,
    show diagRho ρ *ᵥ ((l2RhoAdjoint ρ (stateActionTransition P π₀) *
        stateActionTransition P π₀) *ᵥ x) =
      transitionGramMatrix ρ (stateActionTransition P π₀) *ᵥ x by
      rw [Matrix.mulVec_mulVec x (diagRho ρ), ← diagRhoInv_mul_transitionGramMatrix_eq ρ,
        ← Matrix.mul_assoc, diagRho_mul_diagRhoInv hρ, Matrix.one_mul],
    ← dotProduct_sub, ← Matrix.sub_mulVec] at hq; exact hq
/-- Operator identity at `γ = 0`: `diag(ρ)⁻¹ * advantageKernel P ρ 0 π₀ = I - P_{π₀}* P_{π₀}`. -/
theorem diagRhoInv_mul_advantageKernel_zero_eq_of_isDeterministicMDP :
    diagRhoInv ρ * advantageKernel P ρ 0 π₀ =
      1 - l2RhoAdjoint ρ (stateActionTransition P π₀) * stateActionTransition P π₀ := by
  rw [advantageKernel_zero_eq_sub_transitionGramMatrix_of_isDeterministicMDP hP hdet hπ₀ hρ hstat,
    Matrix.mul_sub, diagRhoInv_mul_diagRho hρ, diagRhoInv_mul_transitionGramMatrix_eq ρ]

end GammaZeroIdentities

section GammaZeroOptimality

variable {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (hdet : IsDeterministicMDP P)
  {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀) {ρ : S × A → ℝ} (hρ : ∀ sa, 0 < ρ sa)
  (hstat : IsStationaryMeasure (stateActionTransition P π₀) ρ)
include hP hdet hπ₀ hρ hstat

/-- Eigenvalue correspondence at `γ = 0`:
`λ_k(A_{π₀}) = 1 - λ_{N - 1 - k}(P_{π₀}* P_{π₀})`. -/
theorem kernelEigenvalues_advantageKernel_zero_eq (k : Fin (Fintype.card (S × A))) :
    kernelEigenvalues ρ (isHermitian_advantageKernel P ρ 0 π₀) k =
      1 - kernelEigenvalues ρ (isHermitian_transitionGramMatrix ρ (stateActionTransition P π₀))
        (Fin.rev k) := by
  let N := Fintype.card (S × A); let M := stateActionTransition P π₀
  let hG := isHermitian_transitionGramMatrix ρ M
  let ΦG := optimalKernelFeatures ρ hG (le_rfl : N ≤ N)
  let B : Matrix (S × A) (Fin N) ℝ := Matrix.of fun sa j ↦ ΦG sa (Fin.rev j)
  have hB : IsL2RhoOrthonormal ρ B := by
    rw [isL2RhoOrthonormal_iff_l2RhoInner]; intro i j
    simpa [B, Fin.rev_inj] using (isL2RhoOrthonormal_iff_l2RhoInner ρ ΦG).mp
      (isL2RhoOrthonormal_optimalKernelFeatures hρ hG le_rfl) (Fin.rev i) (Fin.rev j)
  have heig : ∀ j : Fin N, (diagRhoInv ρ * advantageKernel P ρ 0 π₀) *ᵥ (fun sa ↦ B sa j) =
      (1 - kernelEigenvalues ρ hG (Fin.rev j)) • (fun sa ↦ B sa j) := fun j ↦ by
    have hGcol := diagRhoInv_mul_optimalKernelFeatures_col hρ hG le_rfl (Fin.rev j)
    rw [diagRhoInv_mul_transitionGramMatrix_eq ρ,
      show Fin.castLE (le_rfl : N ≤ N) (Fin.rev j) = Fin.rev j from Fin.ext rfl] at hGcol
    rw [diagRhoInv_mul_advantageKernel_zero_eq_of_isDeterministicMDP hP hdet hπ₀
      (fun sa ↦ (hρ sa).ne') hstat, Matrix.sub_mulVec, Matrix.one_mulVec]
    change (fun sa ↦ ΦG sa (Fin.rev j)) - (l2RhoAdjoint ρ M * M) *ᵥ (fun sa ↦ ΦG sa (Fin.rev j)) =
      (1 - kernelEigenvalues ρ hG (Fin.rev j)) • (fun sa ↦ ΦG sa (Fin.rev j))
    rw [hGcol, sub_smul, one_smul]
  exact kernelEigenvalues_eq_of_orthonormal_eigenbasis hρ
    (isHermitian_advantageKernel P ρ 0 π₀) hB
    (fun i j hij ↦ sub_le_sub_left (kernelEigenvalues_antitone ρ hG (Fin.rev_le_rev.mpr hij)) 1)
    heig k
/-- **Proposition (`prop:gamma0`), spectral upper bound (`L1034-1036`)**:
for any `L²(ρ)`-orthonormal `d`-frame `Φ`, `Tr(Φᵀ A_{π₀} Φ) ≤ ∑_{i < d} (1 - μ_{N - 1 - i})`,
where `μ_k` are the decreasingly ordered eigenvalues of `P_{π₀}* P_{π₀}`. -/
theorem trace_advantageKernel_zero_le_sum_one_sub_smallest {d : ℕ} {Φ : Matrix (S × A) (Fin d) ℝ}
    (hΦ : IsL2RhoOrthonormal ρ Φ) :
    (Φᵀ * advantageKernel P ρ 0 π₀ * Φ).trace ≤ ∑ i : Fin d, (1 - kernelEigenvalues ρ
      (isHermitian_transitionGramMatrix ρ (stateActionTransition P π₀))
      (Fin.rev (Fin.castLE (card_le_of_isL2RhoOrthonormal hρ hΦ) i))) :=
  (trace_orthonormal_quad_le_sum_kernelEigenvalues hρ (isHermitian_advantageKernel P ρ 0 π₀)
    hΦ).trans_eq (Finset.sum_congr rfl fun _ _ ↦
      kernelEigenvalues_advantageKernel_zero_eq hP hdet hπ₀ hρ hstat _)
/-- **Proposition (`prop:gamma0`), optimality (`L1034-1036`)**:
any `L²(ρ)`-orthonormal `d`-frame `Φ` whose columns are eigenvectors of `P_{π₀}* P_{π₀}`
corresponding to its `d` smallest eigenvalues attains the maximum trace
`∑_{i < d} (1 - μ_{N - 1 - i})`. -/
theorem trace_advantageKernel_zero_eq_sum_one_sub_smallest {d : ℕ}
    (hd : d ≤ Fintype.card (S × A)) {Φ : Matrix (S × A) (Fin d) ℝ} (hΦ : IsL2RhoOrthonormal ρ Φ)
    (heig : ∀ i : Fin d, (l2RhoAdjoint ρ (stateActionTransition P π₀) *
        stateActionTransition P π₀) *ᵥ (fun sa ↦ Φ sa i) = kernelEigenvalues ρ
        (isHermitian_transitionGramMatrix ρ (stateActionTransition P π₀))
        (Fin.rev (Fin.castLE hd i)) • (fun sa ↦ Φ sa i)) :
    (Φᵀ * advantageKernel P ρ 0 π₀ * Φ).trace = ∑ i : Fin d, (1 - kernelEigenvalues ρ
      (isHermitian_transitionGramMatrix ρ (stateActionTransition P π₀))
      (Fin.rev (Fin.castLE hd i))) :=
  trace_quad_of_orthonormal_eigenvectors hρ hΦ fun i ↦ by
    rw [diagRhoInv_mul_advantageKernel_zero_eq_of_isDeterministicMDP hP hdet hπ₀
      (fun sa ↦ (hρ sa).ne') hstat, Matrix.sub_mulVec, Matrix.one_mulVec, heig i, sub_smul,
      one_smul]
/-- The top `d` eigenfunctions of `advantageKernel P ρ 0 π₀` are `L²(ρ)`-orthonormal eigenvectors
of `P_{π₀}* P_{π₀}` corresponding to its `d` smallest eigenvalues. -/
theorem optimalKernelFeatures_advantageKernel_zero_eigenvectors {d : ℕ}
    (hd : d ≤ Fintype.card (S × A)) (i : Fin d) :
    (l2RhoAdjoint ρ (stateActionTransition P π₀) * stateActionTransition P π₀) *ᵥ
        (fun sa ↦ optimalKernelFeatures ρ (isHermitian_advantageKernel P ρ 0 π₀) hd sa i) =
      kernelEigenvalues ρ (isHermitian_transitionGramMatrix ρ (stateActionTransition P π₀))
        (Fin.rev (Fin.castLE hd i)) • (fun sa ↦ optimalKernelFeatures ρ
          (isHermitian_advantageKernel P ρ 0 π₀) hd sa i) := by
  have hcol := diagRhoInv_mul_optimalKernelFeatures_col hρ
    (isHermitian_advantageKernel P ρ 0 π₀) hd i
  rw [diagRhoInv_mul_advantageKernel_zero_eq_of_isDeterministicMDP hP hdet hπ₀
      (fun sa ↦ (hρ sa).ne') hstat, Matrix.sub_mulVec, Matrix.one_mulVec,
    kernelEigenvalues_advantageKernel_zero_eq hP hdet hπ₀ hρ hstat, sub_smul, one_smul] at hcol
  exact sub_right_inj.mp hcol

end GammaZeroOptimality

end DeterministicGammaZero

section DeterministicGeneralDiscount

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]

/-- Spectral operator for `0 < γ < 1` in a deterministic environment (`L1072-1073`):
`Δ⁻¹ + (Δ⁻¹)* - (1 - γ²) (Δ⁻¹)* Δ⁻¹`. -/
noncomputable def detGenOperator (P : S → A → S → ℝ) (ρ : S × A → ℝ) (γ : ℝ)
    (π₀ : Matrix S A ℝ) : Matrix (S × A) (S × A) ℝ :=
  (laplacian P γ π₀)⁻¹ + l2RhoAdjoint ρ (laplacian P γ π₀)⁻¹ -
    (1 - γ ^ 2) • (l2RhoAdjoint ρ (laplacian P γ π₀)⁻¹ * (laplacian P γ π₀)⁻¹)
/-- Definitional formula for `detGenOperator`. -/
lemma detGenOperator_def (P : S → A → S → ℝ) (ρ : S × A → ℝ) (γ : ℝ) (π₀ : Matrix S A ℝ) :
    detGenOperator P ρ γ π₀ = (laplacian P γ π₀)⁻¹ + l2RhoAdjoint ρ (laplacian P γ π₀)⁻¹ -
      (1 - γ ^ 2) • (l2RhoAdjoint ρ (laplacian P γ π₀)⁻¹ * (laplacian P γ π₀)⁻¹) := (rfl)
/-- Entrywise evaluation of `detGenOperator`. -/
@[simp, grind =] lemma detGenOperator_apply (P : S → A → S → ℝ) (ρ : S × A → ℝ) (γ : ℝ)
    (π₀ : Matrix S A ℝ) (i j : S × A) : detGenOperator P ρ γ π₀ i j = (laplacian P γ π₀)⁻¹ i j +
      l2RhoAdjoint ρ (laplacian P γ π₀)⁻¹ i j -
      (1 - γ ^ 2) * (l2RhoAdjoint ρ (laplacian P γ π₀)⁻¹ * (laplacian P γ π₀)⁻¹) i j := (rfl)
/-- `detGenOperator` is self-adjoint in `L²(ρ)`. -/
theorem l2RhoAdjoint_detGenOperator (P : S → A → S → ℝ) {ρ : S × A → ℝ}
    (hρ : ∀ sa, ρ sa ≠ 0) (γ : ℝ) (π₀ : Matrix S A ℝ) :
    l2RhoAdjoint ρ (detGenOperator P ρ γ π₀) = detGenOperator P ρ γ π₀ := by
  rw [detGenOperator_def, l2RhoAdjoint_sub, l2RhoAdjoint_add, l2RhoAdjoint_smul,
    l2RhoAdjoint_mul hρ, l2RhoAdjoint_l2RhoAdjoint hρ, add_comm]
/-- Symmetry of the weighted kernel `diag(ρ) * detGenOperator`. -/
theorem isSymm_diagRho_mul_detGenOperator (P : S → A → S → ℝ) {ρ : S × A → ℝ}
    (hρ : ∀ sa, ρ sa ≠ 0) (γ : ℝ) (π₀ : Matrix S A ℝ) :
    (diagRho ρ * detGenOperator P ρ γ π₀).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, diagRho_transpose, ← Matrix.one_mul (_ᵀ * _),
    ← diagRho_mul_diagRhoInv hρ, Matrix.mul_assoc, ← Matrix.mul_assoc (diagRhoInv ρ),
    ← l2RhoAdjoint_def, l2RhoAdjoint_detGenOperator P hρ γ π₀]
/-- Hermitian symmetry of `diag(ρ) * detGenOperator`. -/
theorem isHermitian_diagRho_mul_detGenOperator (P : S → A → S → ℝ) {ρ : S × A → ℝ}
    (hρ : ∀ sa, ρ sa ≠ 0) (γ : ℝ) (π₀ : Matrix S A ℝ) :
    (diagRho ρ * detGenOperator P ρ γ π₀).IsHermitian :=
  isHermitian_iff_isSymm_real.mpr (isSymm_diagRho_mul_detGenOperator P hρ γ π₀)
/-- Alternative factorization (`L1777-1779`):
`rᵀ A_{π₀} r = ⟨r, (Δ⁻¹)* (I - P_{π₀}* P_{π₀}) Δ⁻¹ r⟩_{L²(ρ)}`. -/
theorem advantageKernel_quadratic_eq_inv_laplacian_mul {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (hdet : IsDeterministicMDP P) {π₀ : Matrix S A ℝ}
    (hπ₀ : IsStochasticMatrix π₀) {ρ : S × A → ℝ} (hρ : ∀ sa, ρ sa ≠ 0)
    (hstat : IsStationaryMeasure (stateActionTransition P π₀) ρ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (r : S → A → ℝ) :
    Function.uncurry r ⬝ᵥ (advantageKernel P ρ γ π₀ *ᵥ Function.uncurry r) =
      l2RhoInner ρ (Function.uncurry r)
        ((l2RhoAdjoint ρ (laplacian P γ π₀)⁻¹ *
          (1 - l2RhoAdjoint ρ (stateActionTransition P π₀) * stateActionTransition P π₀) *
          (laplacian P γ π₀)⁻¹) *ᵥ Function.uncurry r) := by
  let x := Function.uncurry r; let Q := qValue P r γ π₀; let B := (laplacian P γ π₀)⁻¹
  let M := stateActionTransition P π₀
  rw [advantageKernel_quadratic_eq_l2RhoNormSq hP ρ hγ₀ hγ₁ hπ₀ r,
    ← advNormSq_qValue hP ρ r hγ₀ hγ₁ hπ₀,
    advNormSq_eq_sub_stateActionTransition_of_isDeterministicMDP hdet hπ₀ hstat,
    ← l2RhoInner_self_eq_l2RhoNormSq, ← l2RhoInner_self_eq_l2RhoNormSq]
  change l2RhoInner ρ Q Q - l2RhoInner ρ (M *ᵥ Q) (M *ᵥ Q) = _
  rw [l2RhoInner_mulVec_left hρ M Q (M *ᵥ Q), Matrix.mulVec_mulVec,
    show Q = B *ᵥ x from qValue_eq_inv_laplacian_mulVec hP r hγ₀ hγ₁ hπ₀,
    l2RhoInner_mulVec_left hρ B x (B *ᵥ x),
    l2RhoInner_mulVec_left hρ B x ((l2RhoAdjoint ρ M * M) *ᵥ (B *ᵥ x)),
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← l2RhoInner_sub_right,
    ← Matrix.sub_mulVec, Matrix.mul_sub (l2RhoAdjoint ρ B) 1 (l2RhoAdjoint ρ M * M),
    Matrix.mul_one, ← Matrix.sub_mul]

section GenDiscountIdentities

variable {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (hdet : IsDeterministicMDP P)
  {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀) {ρ : S × A → ℝ} (hρ : ∀ sa, ρ sa ≠ 0)
  (hstat : IsStationaryMeasure (stateActionTransition P π₀) ρ) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
include hP hdet hπ₀ hρ hstat hγ₀ hγ₁

/-- **Theorem (`thm:gen`), quadratic form identity (`L1061-1063`)**: for a deterministic MDP and
`0 < γ < 1`, `rᵀ A_{π₀} r = (1 / γ²) ⟨r, (detGenOperator - I) r⟩_{L²(ρ)}`. -/
theorem advantageKernel_quadratic_eq_detGenOperator (r : S → A → ℝ) :
    Function.uncurry r ⬝ᵥ (advantageKernel P ρ γ π₀ *ᵥ Function.uncurry r) =
      (1 / γ ^ 2) * l2RhoInner ρ (Function.uncurry r)
        ((detGenOperator P ρ γ π₀ - 1) *ᵥ Function.uncurry r) := by
  let x := Function.uncurry r; let Q := qValue P r γ π₀; let B := (laplacian P γ π₀)⁻¹
  have hQ : Q = B *ᵥ x := qValue_eq_inv_laplacian_mulVec hP r hγ₀.le hγ₁ hπ₀
  rw [advantageKernel_quadratic_eq_l2RhoNormSq hP ρ hγ₀.le hγ₁ hπ₀ r,
    ← advNormSq_qValue hP ρ r hγ₀.le hγ₁ hπ₀,
    advNormSq_eq_laplacian_of_isDeterministicMDP hdet hπ₀ hstat hγ₀.ne',
    qValue_bellman_eq hP r hγ₀.le hγ₁ hπ₀,
    show 2 * l2RhoInner ρ Q x = l2RhoInner ρ x ((B + l2RhoAdjoint ρ B) *ᵥ x) by
      rw [hQ, Matrix.add_mulVec, l2RhoInner_add_right, ← l2RhoInner_mulVec_left hρ B x x,
        l2RhoInner_comm ρ (B *ᵥ x) x]; ring,
    show l2RhoNormSq ρ Q = l2RhoInner ρ x ((l2RhoAdjoint ρ B * B) *ᵥ x) by
      rw [hQ, ← l2RhoInner_self_eq_l2RhoNormSq, l2RhoInner_mulVec_left hρ, Matrix.mulVec_mulVec],
    ← l2RhoInner_self_eq_l2RhoNormSq]; congr 1
  rw [detGenOperator_def, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, l2RhoInner_sub_right, l2RhoInner_sub_right, l2RhoInner_smul_right]; ring
/-- Matrix identity for `0 < γ < 1`:
`advantageKernel P ρ γ π₀ = (1 / γ²) • (diag(ρ) * (detGenOperator P ρ γ π₀ - I))`. -/
theorem advantageKernel_eq_inv_sq_smul_diagRho_mul_detGenOperator_sub_one :
    advantageKernel P ρ γ π₀ = (1 / γ ^ 2) • (diagRho ρ * (detGenOperator P ρ γ π₀ - 1)) := by
  refine eq_of_isSymm_of_dotProduct_mulVec_self_eq (isSymm_advantageKernel P ρ γ π₀) (by
    rw [Matrix.mul_sub, Matrix.mul_one]; exact Matrix.IsSymm.smul
      (Matrix.IsSymm.sub (isSymm_diagRho_mul_detGenOperator P hρ γ π₀) (diagRho_transpose ρ)) _)
    fun x ↦ ?_
  have hq := advantageKernel_quadratic_eq_detGenOperator hP hdet hπ₀ hρ hstat hγ₀ hγ₁
    (Function.curry x)
  rw [Function.uncurry_curry, l2RhoInner_eq_dotProduct_diagRho_mulVec, Matrix.mulVec_mulVec] at hq
  rw [hq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
/-- Operator identity for `0 < γ < 1`:
`diag(ρ)⁻¹ * advantageKernel P ρ γ π₀ = (1 / γ²) • (detGenOperator P ρ γ π₀ - I)`. -/
theorem diagRhoInv_mul_advantageKernel_eq_detGenOperator :
    diagRhoInv ρ * advantageKernel P ρ γ π₀ = (1 / γ ^ 2) • (detGenOperator P ρ γ π₀ - 1) := by
  rw [advantageKernel_eq_inv_sq_smul_diagRho_mul_detGenOperator_sub_one hP hdet hπ₀ hρ hstat hγ₀
    hγ₁, Matrix.mul_smul, ← Matrix.mul_assoc, diagRhoInv_mul_diagRho hρ, Matrix.one_mul]
/-- Trace shift identity for `0 < γ < 1`: for any `L²(ρ)`-orthonormal `d`-frame `Φ`,
`Tr(Φᵀ A_{π₀} Φ) = (1 / γ²) * (Tr(Φᵀ diag(ρ) detGenOperator Φ) - d)`. -/
theorem trace_advantageKernel_eq_inv_sq_mul_sub {d : ℕ} {Φ : Matrix (S × A) (Fin d) ℝ}
    (hΦ : IsL2RhoOrthonormal ρ Φ) :
    (Φᵀ * advantageKernel P ρ γ π₀ * Φ).trace =
      (1 / γ ^ 2) * ((Φᵀ * (diagRho ρ * detGenOperator P ρ γ π₀) * Φ).trace - (d : ℝ)) := by
  rw [advantageKernel_eq_inv_sq_smul_diagRho_mul_detGenOperator_sub_one hP hdet hπ₀ hρ hstat hγ₀
      hγ₁, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_assoc Φᵀ (diagRho ρ) _,
    ← Matrix.mul_assoc Φᵀ (diagRho ρ) Φ, show (Φᵀ * diagRho ρ * Φ).trace = (d : ℝ) by
      rw [← featureGram_def, (isL2RhoOrthonormal_iff ρ Φ).mp hΦ, Matrix.trace_one,
        Fintype.card_fin], smul_eq_mul]

end GenDiscountIdentities

section GenDiscountOptimality

variable {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (hdet : IsDeterministicMDP P)
  {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀) {ρ : S × A → ℝ} (hρ : ∀ sa, 0 < ρ sa)
  (hstat : IsStationaryMeasure (stateActionTransition P π₀) ρ) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
include hP hdet hπ₀ hρ hstat hγ₀ hγ₁

/-- Nonnegativity (`L1765-1767`): `0 ≤ ⟨x, (detGenOperator - I) x⟩_{L²(ρ)}` for all `x`. -/
theorem detGenOperator_sub_one_nonneg (x : S × A → ℝ) :
    0 ≤ l2RhoInner ρ x ((detGenOperator P ρ γ π₀ - 1) *ᵥ x) := by
  have hpsd :=
    (posSemidef_advantageKernel P (fun sa ↦ (hρ sa).le) γ π₀).dotProduct_mulVec_nonneg x
  simp only [star_trivial] at hpsd
  rw [show x ⬝ᵥ (advantageKernel P ρ γ π₀ *ᵥ x) = (1 / γ ^ 2) *
      l2RhoInner ρ x ((detGenOperator P ρ γ π₀ - 1) *ᵥ x) by
    simpa [Function.uncurry_curry] using advantageKernel_quadratic_eq_detGenOperator hP hdet hπ₀
      (fun sa ↦ (hρ sa).ne') hstat hγ₀ hγ₁ (Function.curry x)] at hpsd
  exact nonneg_of_mul_nonneg_right hpsd (one_div_pos.mpr (sq_pos_of_pos hγ₀))
/-- **Theorem (`thm:gen`), spectral optimality (`L1070-1073`)**:
for `0 < γ < 1` in a deterministic environment, the top `d` eigenfunctions of `detGenOperator`
maximize `Tr(Φᵀ A_{π₀} Φ)` over all `L²(ρ)`-orthonormal `d`-frames `Φ`. -/
theorem trace_advantageKernel_le_trace_optimalKernelFeatures_detGenOperator
    {d : ℕ} {Φ : Matrix (S × A) (Fin d) ℝ} (hΦ : IsL2RhoOrthonormal ρ Φ) :
    (Φᵀ * advantageKernel P ρ γ π₀ * Φ).trace ≤
      ((optimalKernelFeatures ρ (isHermitian_diagRho_mul_detGenOperator P
          (fun sa ↦ (hρ sa).ne') γ π₀) (card_le_of_isL2RhoOrthonormal hρ hΦ))ᵀ *
        advantageKernel P ρ γ π₀ * optimalKernelFeatures ρ
          (isHermitian_diagRho_mul_detGenOperator P (fun sa ↦ (hρ sa).ne') γ π₀)
          (card_le_of_isL2RhoOrthonormal hρ hΦ)).trace := by
  have hρ_ne := fun sa ↦ (hρ sa).ne'; have hd := card_le_of_isL2RhoOrthonormal hρ hΦ
  let hK := isHermitian_diagRho_mul_detGenOperator P hρ_ne γ π₀
  rw [trace_advantageKernel_eq_inv_sq_mul_sub hP hdet hπ₀ hρ_ne hstat hγ₀ hγ₁ hΦ,
    trace_advantageKernel_eq_inv_sq_mul_sub hP hdet hπ₀ hρ_ne hstat hγ₀ hγ₁
      (isL2RhoOrthonormal_optimalKernelFeatures hρ hK hd)]
  have hky := trace_orthonormal_quad_le_sum_kernelEigenvalues hρ hK hΦ
  rw [← trace_optimalKernelFeatures_eq_sum hρ hK hd] at hky
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right hky _) (div_nonneg zero_le_one (sq_nonneg γ))
/-- Eigenvalue optimality of the top `d` eigenfunctions of `detGenOperator` for `0 < γ < 1`. -/
theorem trace_optimalKernelFeatures_detGenOperator_eq_sum_kernelEigenvalues
    {d : ℕ} (hd : d ≤ Fintype.card (S × A)) :
    let hK := isHermitian_diagRho_mul_detGenOperator P (fun sa ↦ (hρ sa).ne') γ π₀
    let Φ := optimalKernelFeatures ρ hK hd
    (Φᵀ * advantageKernel P ρ γ π₀ * Φ).trace = ∑ i : Fin d,
      kernelEigenvalues ρ (isHermitian_advantageKernel P ρ γ π₀) (Fin.castLE hd i) := by
  intro hK Φ
  have hle1 := trace_orthonormal_quad_le_sum_kernelEigenvalues hρ
    (isHermitian_advantageKernel P ρ γ π₀) (isL2RhoOrthonormal_optimalKernelFeatures hρ hK hd)
  have hle2 := trace_advantageKernel_le_trace_optimalKernelFeatures_detGenOperator hP hdet hπ₀ hρ
    hstat hγ₀ hγ₁
    (isL2RhoOrthonormal_optimalKernelFeatures hρ (isHermitian_advantageKernel P ρ γ π₀) hd)
  rw [trace_optimalKernelFeatures_eq_sum hρ (isHermitian_advantageKernel P ρ γ π₀) hd] at hle2
  exact le_antisymm hle1 hle2
/-- Scattered-reward optimality of the top `d` eigenfunctions of `detGenOperator` for `0 < γ < 1`.
-/
theorem scattered_objective_optimalKernelFeatures_detGenOperator_eq (a b : ℝ) {d : ℕ}
    (hd : d ≤ Fintype.card (S × A)) :
    let hK := isHermitian_diagRho_mul_detGenOperator P (fun sa ↦ (hρ sa).ne') γ π₀
    let Φ := optimalKernelFeatures ρ hK hd
    a * (Φᵀ * advantageKernel P ρ γ π₀ * Φ).trace -
        b * (constFeatureProj ρ Φ ⬝ᵥ (advantageKernel P ρ γ π₀ *ᵥ constFeatureProj ρ Φ)) =
      a * ∑ i : Fin d,
        kernelEigenvalues ρ (isHermitian_advantageKernel P ρ γ π₀) (Fin.castLE hd i) := by
  intro hK Φ; have hρ_ne := fun sa ↦ (hρ sa).ne'
  have hΦ := isL2RhoOrthonormal_optimalKernelFeatures hρ hK hd
  have heig : ∀ i : Fin d, ∃ μ : ℝ,
      (diagRhoInv ρ * advantageKernel P ρ γ π₀) *ᵥ (fun sa ↦ Φ sa i) = μ • (fun sa ↦ Φ sa i) := by
    intro i; refine ⟨(1 / γ ^ 2) * (kernelEigenvalues ρ hK (Fin.castLE hd i) - 1), ?_⟩
    have hcol := diagRhoInv_mul_optimalKernelFeatures_col hρ hK hd i
    rw [← Matrix.mul_assoc, diagRhoInv_mul_diagRho hρ_ne, Matrix.one_mul] at hcol
    rw [diagRhoInv_mul_advantageKernel_eq_detGenOperator hP hdet hπ₀ hρ_ne hstat hγ₀ hγ₁,
      Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      show detGenOperator P ρ γ π₀ *ᵥ (fun sa ↦ Φ sa i) =
        kernelEigenvalues ρ hK (Fin.castLE hd i) • (fun sa ↦ Φ sa i) from hcol]
    ext sa; simp; ring
  rw [quad_constFeatureProj_eq_zero_of_eigenvectors hρ
      (posSemidef_advantageKernel P (fun sa ↦ (hρ sa).le) γ π₀)
      (advantageKernel_mulVec_one hP ρ hγ₀.le hγ₁ hπ₀) hΦ heig,
    mul_zero, sub_zero, trace_optimalKernelFeatures_detGenOperator_eq_sum_kernelEigenvalues
      hP hdet hπ₀ hρ hstat hγ₀ hγ₁ hd]

end GenDiscountOptimality

end DeterministicGeneralDiscount

end Papers.arxiv_2502_10790
