module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Fochesato, Han Wang, Antonis
   Papachristodoulou, Paul Goulart, "Synthesis of safety certificates for discrete-time
   uncertain systems via convex optimization", arXiv:2505.08559,
   https://arxiv.org/abs/2505.08559. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_08559.FilterAndGeneral
public import Papers.arxiv_2505_08559.InputAndAmbiguity

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Counterexamples for Big-M, Extensions, and Numerical Examples (`arXiv:2505.08559` §§3.2, 4–5)

Genuine-carrier compiling counterexamples demonstrating why statement discrepancies in
big-M `(15d)–(15e)`, §§4.2–4.4, and §5 Example 1 fail under the paper's standing assumptions.

## Main declarations

- `Papers.arxiv_2505_08559.exists_counterexample_unrepaired_bigM_unsound_neg`,
  `Papers.arxiv_2505_08559.exists_counterexample_unrepaired_bigM_unsound_nonneg`: big-M `(15)`
  swapped `M z` and `M (1 - z)` fail soundness in both sign regimes.
- `Papers.arxiv_2505_08559.exists_counterexample_unrepaired_hausdorff_rescaling`: Hausdorff
  rescaling `Ωtilde⁻¹ = (1 + d)^2 Ω⁻¹` shrinks the ellipsoid and fails robust invariance.
- `Papers.arxiv_2505_08559.unrepairedGelbrichLMI_infeasible`: universal infeasibility of the
  unrepaired Gelbrich LMI `(22)`.
- `Papers.arxiv_2505_08559.exists_counterexample_unrepaired_safetyFilter_sign`,
  `Papers.arxiv_2505_08559.exists_counterexample_unrepaired_safetyFilter_kappa_unsound`,
  `Papers.arxiv_2505_08559.exists_counterexample_unrepaired_safetyFilter_kappa_incomplete`:
  safety-filter LMI `(25)` sign and `κ` discrepancies on SDP-`(8)`-feasible systems.
- `Papers.arxiv_2505_08559.exists_counterexample_unrepaired_obstacle_union`: Example 2 `∪` vs `∩`
  mismatch.
- `Papers.arxiv_2505_08559.exists_counterexample_alg1_step2_nonconvex_sigma_b`: Algorithm 1 Step 2
  nonconvexity when `(Ω', σ_b)` vary jointly.
- `Papers.arxiv_2505_08559.pendulum_finHorizon_infeasible`: infeasibility of §5 Example 1
  Pendulum under the stated `β = 0.8, δ = 0`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2505_08559

open Matrix Set
open scoped InnerProductSpace MatrixOrder

/-! ### 1. Big-M `(15d)–(15e)` and Hausdorff Rescaling `(§4.2)` -/

section BigMAndHausdorff

/-- **Counterexample to unrepaired big-M constraints for `δ < 0, z = 0`**: all five unamended
constraints hold with `z = 0` for every sufficiently large `M ≥ M₀ > 0`, yet
`finHorizonOptAlpha β δ σ T > αbar`. -/
theorem exists_counterexample_unrepaired_bigM_unsound_neg :
    ∃ (β σ αbar δ : ℝ) (T : ℕ) (z : Fin 2) (M₀ : ℝ),
      0 < β ∧ β < 1 ∧ 0 < σ ∧ σ < 1 ∧ 0 < αbar ∧ αbar < 1 ∧ 0 < T ∧
      β - 1 < δ ∧ δ ≤ β ∧ δ < 0 ∧ z = 0 ∧ 0 < M₀ ∧
      ∀ M ≥ M₀,
        -M * (1 - (z.val : ℝ)) ≤ δ ∧
        δ ≤ M * (z.val : ℝ) ∧
        bigMTheta2 β T - bigMTheta1 β T * σ - αbar - bigMTheta3 β T * δ ≤ M * (1 - (z.val : ℝ)) ∧
        bigMTheta4 σ αbar T + β - 1 - δ ≤ M * (z.val : ℝ) ∧
        αbar < finHorizonOptAlpha β δ σ T := by
  refine ⟨1 / 2, 1 / 2, 7 / 8, -(1 / 4), 1, 0, 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Nat.one_pos,
    by norm_num, by norm_num, by norm_num, rfl, zero_lt_one, fun M hM ↦ ?_⟩
  refine ⟨by norm_num; linarith, by norm_num, ?_, ?_, ?_⟩
  · simp [bigMTheta1_def, bigMTheta2_def, bigMTheta3_def]; linarith
  · simp [bigMTheta4_def]; norm_num
  · simp [finHorizonOptAlpha_def]; norm_num

/-- **Counterexample to unrepaired big-M constraints for `0 ≤ δ, z = 1`**: all five unamended
constraints hold with `z = 1` for every sufficiently large `M ≥ M₀ > 0`, yet
`finHorizonOptAlpha β δ σ T > αbar`. -/
theorem exists_counterexample_unrepaired_bigM_unsound_nonneg :
    ∃ (β σ αbar δ : ℝ) (T : ℕ) (z : Fin 2) (M₀ : ℝ),
      0 < β ∧ β < 1 ∧ 0 < σ ∧ σ < 1 ∧ 0 < αbar ∧ αbar < 1 ∧ 0 < T ∧
      β - 1 < δ ∧ δ ≤ β ∧ 0 ≤ δ ∧ z = 1 ∧ 0 < M₀ ∧
      ∀ M ≥ M₀,
        -M * (1 - (z.val : ℝ)) ≤ δ ∧
        δ ≤ M * (z.val : ℝ) ∧
        bigMTheta2 β T - bigMTheta1 β T * σ - αbar - bigMTheta3 β T * δ ≤ M * (1 - (z.val : ℝ)) ∧
        bigMTheta4 σ αbar T + β - 1 - δ ≤ M * (z.val : ℝ) ∧
        αbar < finHorizonOptAlpha β δ σ T := by
  refine ⟨1 / 2, 1 / 2, 21 / 32, 1 / 8, 1, 1, 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Nat.one_pos,
    by norm_num, by norm_num, by norm_num, rfl, zero_lt_one, fun M hM ↦ ?_⟩
  refine ⟨by norm_num, by norm_num; linarith, ?_, ?_, ?_⟩
  · simp [bigMTheta1_def, bigMTheta2_def, bigMTheta3_def]; norm_num
  · simp [bigMTheta4_def]; linarith
  · simp [finHorizonOptAlpha_def]; norm_num

/-- **Counterexample to Hausdorff rescaling `Ωtilde⁻¹ = (1 + d)^2 Ω⁻¹`**: for `Ω = 1` and `d = 1`
(`W = closedBall 0 2`), setting `Ω_bad⁻¹ = 4 • 1` (`Ω_bad = (1 / 4) • 1`) breaks both the rescaled
membership claim `(1 + d) • x ∈ quadraticEllipsoid 0 Ω_bad` and robust invariance under `W`. -/
theorem exists_counterexample_unrepaired_hausdorff_rescaling :
    let Ω : Matrix (Fin 1) (Fin 1) ℝ := 1
    let d : ℝ := 1
    let Ω_bad : Matrix (Fin 1) (Fin 1) ℝ := ((1 + d) ^ 2)⁻¹ • Ω
    let W : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 (1 + d)
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    x ∈ Matrix.quadraticEllipsoid 0 Ω ∧
      ((1 + d) • x) ∉ Matrix.quadraticEllipsoid 0 Ω_bad ∧
      ∃ w ∈ W, (0 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin 0 +
          (0 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin
            (linearFeedback Ω_bad 0 0) +
          (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin w ∉
        Matrix.quadraticEllipsoid 0 Ω_bad := by
  intro Ω d Ω_bad W x
  have hΩ_bad_inv : Ω_bad⁻¹ = (4 : ℝ) • 1 := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j; simp [Ω_bad, Ω, d]; norm_num
  refine ⟨?_, ?_, WithLp.toLp 2 ![2], ?_, ?_⟩
  · rw [Matrix.mem_quadraticEllipsoid_iff_dotProduct, sub_zero]; simp [Ω, x, dotProduct]
  · rw [Matrix.mem_quadraticEllipsoid_iff_dotProduct, sub_zero, hΩ_bad_inv]
    simp [d, x, dotProduct, Matrix.mulVec]; norm_num
  · simp [W, d, EuclideanSpace.norm_eq]; norm_num
  · rw [Matrix.mem_quadraticEllipsoid_iff_dotProduct, sub_zero, hΩ_bad_inv]
    simp [dotProduct, Matrix.mulVec]; norm_num

end BigMAndHausdorff

/-! ### 2. Prop. 4.3 Gelbrich LMI `(22)`, Safety Filter `(25)`, Example 2, Alg. 1, Pendulum -/

section ExtensionsAndExamplesErrata

/-- **Universal infeasibility of the unrepaired Gelbrich LMI**: for any nonempty dimension,
`Ω.PosDef`, `S.PosSemidef`, and `0 ≤ rho`, the printed Gelbrich LMI constraints have no
solution `(γ, Q, Z, q₀)`. -/
theorem unrepairedGelbrichLMI_infeasible {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A B : Matrix ι ι ℝ) (S : Matrix ι ι ℝ) (hS : S.PosSemidef) (beta rho : ℝ)
    (hrho : 0 ≤ rho) (Ω : Matrix ι ι ℝ) (hΩ : Ω.PosDef) (Y : Matrix ι ι ℝ)
    (gam q₀ : ℝ) (Q Z : Matrix ι ι ℝ) (hgam : 0 ≤ gam)
    (hQΩ : 0 ≤ Matrix.fromBlocks Q 1 1 Ω)
    (hLMI : 0 ≤ Matrix.fromBlocks (gam • (1 : Matrix ι ι ℝ) - Q) (gam • CFC.sqrt S)
      (gam • CFC.sqrt S) Z)
    (hq₀_mat : Matrix.fromBlocks ((1 - beta) • Ω) (Ω * Aᵀ + Bᵀ * Yᵀ)
      (Ω * Aᵀ + Bᵀ * Yᵀ)ᵀ Ω ≤ q₀ • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)) :
    ¬ (q₀ + gam * (rho - S.trace) + Z.trace ≤ 0) := by
  intro htr
  let _ : Invertible Ω := hΩ.isUnit.invertible
  have hQ_nn : ∀ v : ι → ℝ, 0 ≤ v ⬝ᵥ Q *ᵥ v := fun v ↦ by
    have h0 := (Matrix.LE.le.posSemidef hQΩ).dotProduct_mulVec_nonneg (v ⊕ᵥ (-(Ω⁻¹ *ᵥ v)))
    rw [star_trivial, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block] at h0
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.one_mulVec, Matrix.mulVec_neg,
      Matrix.one_mul, dotProduct_add, dotProduct_neg, neg_dotProduct, Matrix.mulVec_mulVec,
      Matrix.mul_inv_of_invertible, Matrix.one_mulVec] at h0
    have hV : 0 ≤ v ⬝ᵥ Ω⁻¹ *ᵥ v := by
      simpa only [star_trivial] using hΩ.inv.posSemidef.dotProduct_mulVec_nonneg v
    have hsym : (Ω⁻¹ *ᵥ v) ⬝ᵥ v = v ⬝ᵥ Ω⁻¹ *ᵥ v := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hΩ.inv.isHermitian.isSymm.eq,
        dotProduct_comm]
    rw [hsym] at h0; linarith
  have hS_sym : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq]
  have hS_sq : CFC.sqrt S * CFC.sqrt S = S := by
    calc CFC.sqrt S * CFC.sqrt S = CFC.sqrt S * (CFC.sqrt S)ᵀ := by rw [hS_sym]
      _ = S := hS.sqrt_mul_transpose_sqrt
  have hdiag : ∀ i : ι, gam * S i i ≤ Z i i := fun i ↦ by
    let ei : ι → ℝ := Pi.single i 1
    let ui : ι → ℝ := CFC.sqrt S *ᵥ ei
    have h0 := (Matrix.LE.le.posSemidef hLMI).dotProduct_mulVec_nonneg (ui ⊕ᵥ (-ei))
    rw [star_trivial, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block] at h0
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_neg, dotProduct_add, dotProduct_sub, dotProduct_smul,
      dotProduct_neg, neg_dotProduct, smul_eq_mul] at h0
    have hui_ui : ui ⬝ᵥ ui = S i i := by
      dsimp only [ui]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS_sym, Matrix.mulVec_mulVec,
        hS_sq]
      simp [ei, dotProduct, Matrix.mulVec, Pi.single_apply]
    have hui_ei : ui ⬝ᵥ (CFC.sqrt S) *ᵥ ei = S i i := hui_ui
    have hei_ui : ei ⬝ᵥ (CFC.sqrt S) *ᵥ ui = S i i := by
      dsimp only [ui]
      rw [Matrix.mulVec_mulVec, hS_sq]
      simp [ei, dotProduct, Matrix.mulVec, Pi.single_apply]
    have hZii : ei ⬝ᵥ Z *ᵥ ei = Z i i := by
      simp [ei, dotProduct, Matrix.mulVec, Pi.single_apply]
    have h0' : 0 ≤ gam * S i i - ui ⬝ᵥ Q *ᵥ ui + -(gam * S i i) +
        (gam * -S i i + -(-Z i i)) := by
      simpa only [hui_ui, hui_ei, hei_ui, hZii] using h0
    linarith [hQ_nn ui]
  have htrace_le : gam * S.trace ≤ Z.trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ hdiag i
  let i0 : ι := Classical.arbitrary ι
  have hq0_pos : 0 < q₀ := by
    have hd := (Matrix.le_iff.mp hq₀_mat).diag_nonneg (i := .inr i0)
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, Matrix.fromBlocks_apply₂₂] at hd
    linarith [hΩ.diag_pos (i := i0)]
  have hgr : 0 ≤ gam * rho := mul_nonneg hgam hrho
  linarith

private lemma isInfHorizonFeasible_finOne_zero_one {d β lam : ℝ} (hd : d ^ 2 ≤ lam)
    (hlam1 : lam ≤ 1 - β) :
    IsInfHorizonFeasible (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (d • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (![Pi.single 0 1, Pi.single 0 (-1)] : Fin 2 → Fin 1 → ℝ) β lam
      (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ) := by
  refine ⟨Matrix.PosDef.one, ?_, ?_, fun j ↦ by fin_cases j <;> simp [dotProduct, Matrix.mulVec]⟩
  · rw [infHorizonInvarianceLMI_def, Matrix.le_iff, zero_sub,
      Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (by
        ext ((i | i) | i) ((j | j) | j) <;> simp [Matrix.one_apply, eq_comm]), fun z ↦ ?_⟩
    simp only [star_trivial, dotProduct, mulVec, Fintype.sum_sum_type,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.neg_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.mul_apply, Matrix.zero_mul,
      Matrix.zero_apply, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
    have h0 : 0 ≤ (1 - β - lam) * (z (.inl (.inl 0))) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h2 : 0 ≤ (lam - d ^ 2) * (z (.inl (.inr 0))) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h3 : 0 ≤ (d * z (.inl (.inr 0)) - z (.inr 0)) ^ 2 := sq_nonneg _
    ring_nf at h0 h2 h3 ⊢
    linarith
  · rw [Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (by
        ext (i | i) (j | j) <;> simp [Matrix.one_apply, eq_comm]), fun z ↦ ?_⟩
    simp only [star_trivial, dotProduct, mulVec, Fintype.sum_sum_type, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.one_apply_eq]
    nlinarith [sq_nonneg (z (.inl 0) + z (.inr 0))]

/-- **Counterexample to safety-filter LMI sign error**: on a controllable SDP-feasible system
(`A = 0, B = 1, D = (1/2) • 1, Ω = 1, β = 1/2`), `L + λ I` instead of `λ I - L` accepts an
infeasible control input `u = 1/2` at `x = 0 ∈ ℬ`. -/
theorem exists_counterexample_unrepaired_safetyFilter_sign :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let D : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
    let Ω : Matrix (Fin 1) (Fin 1) ℝ := 1
    let β : ℝ := 1 / 2
    let x : EuclideanSpace ℝ (Fin 1) := 0
    let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 2]
    let L := Dᵀ * Ω⁻¹ * D
    let v := (Dᵀ * Ω⁻¹ * B) *ᵥ u.ofLp + (Dᵀ * Ω⁻¹) *ᵥ (A *ᵥ x.ofLp)
    let κ := x.ofLp ⬝ᵥ (Aᵀ * Ω⁻¹ * A - (1 - β) • Ω⁻¹) *ᵥ x.ofLp - β
    0 < β ∧ β < 1 ∧ x ∈ Matrix.quadraticEllipsoid 0 Ω ∧
      (∃ (q : ℕ) (R : Matrix (Fin 1) (Fin 1) ℝ) (a : Fin q → Fin 1 → ℝ) (lam_sdp : ℝ)
        (Y_sdp : Matrix (Fin 1) (Fin 1) ℝ), R.PosDef ∧ 0 < lam_sdp ∧ lam_sdp < 1 ∧
        IsInfHorizonFeasible A B D R a β lam_sdp Ω Y_sdp) ∧
      ∃ lam gam : ℝ, 0 ≤ lam ∧ 0 ≤ gam ∧
        u.ofLp ⬝ᵥ (Bᵀ * Ω⁻¹ * B) *ᵥ u.ofLp + 2 * (((Bᵀ * Ω⁻¹) *ᵥ (A *ᵥ x.ofLp)) ⬝ᵥ u.ofLp) +
          κ + gam ≤ 0 ∧
        0 ≤ Matrix.fromBlocks (L + lam • (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (Matrix.replicateCol Unit v) (Matrix.replicateRow Unit v)
          (Matrix.of fun _ _ ↦ gam - lam) ∧
        ¬ IsSafetyFilterFeasible A B D Ω β x u := by
  intro A B D Ω β x u L v κ
  have hΩ1 : (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  have hv0 : v 0 = 1 / 4 := by
    simp [v, D, Ω, B, A, x, u, hΩ1, Matrix.mulVec, dotProduct]; norm_num
  refine ⟨by norm_num, by norm_num, by rw [Matrix.mem_quadraticEllipsoid_iff_dotProduct]; simp [x],
    ⟨2, 1, ![Pi.single 0 1, Pi.single 0 (-1)], 1 / 4, 0, Matrix.PosDef.one, by norm_num,
      by norm_num, isInfHorizonFeasible_finOne_zero_one (by norm_num) (by norm_num)⟩,
    0, 1 / 4, le_rfl, by norm_num, ?_, ?_, fun hfeas ↦ ?_⟩
  · simp [A, B, Ω, x, u, κ, β, hΩ1, dotProduct, Matrix.mulVec]; norm_num
  · rw [Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (by
        ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [L, D, Ω, Matrix.one_apply, eq_comm]), fun z ↦ ?_⟩
    simp only [star_trivial, dotProduct, mulVec, Fintype.sum_sum_type, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, Matrix.replicateCol_apply, Matrix.replicateRow_apply, Matrix.of_apply,
      smul_eq_mul, L, D, Ω, hv0, hΩ1]; norm_num
    nlinarith [sq_nonneg (z (.inl 0) + z (.inr ()))]
  · have hw := hfeas (WithLp.toLp 2 ![1]) (by rw [mem_unitBallSupport_iff]; simp [dotProduct])
    simp [quadCBF_def, hΩ1, dotProduct, Matrix.mulVec, A, B, D, Ω, β, x, u] at hw; norm_num at hw

/-- **Unsoundness of unrepaired `κ = xᵀ (Aᵀ Ω⁻¹ A - β Ω⁻¹) x + (β - 1)`**: on a controllable
SDP-feasible system (`A = 0, B = 1, D = (1/4) • 1, Ω = 1, β = 1/4`), even with `λ I - L`, the
unamended `κ` accepts infeasible `(x = 0, u = 1/2)`. -/
theorem exists_counterexample_unrepaired_safetyFilter_kappa_unsound :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let D : Matrix (Fin 1) (Fin 1) ℝ := (1 / 4 : ℝ) • 1
    let Ω : Matrix (Fin 1) (Fin 1) ℝ := 1
    let β : ℝ := 1 / 4
    let x : EuclideanSpace ℝ (Fin 1) := 0
    let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 2]
    let v := (Dᵀ * Ω⁻¹ * B) *ᵥ u.ofLp + (Dᵀ * Ω⁻¹) *ᵥ (A *ᵥ x.ofLp)
    let κ_bad := x.ofLp ⬝ᵥ (Aᵀ * Ω⁻¹ * A - β • Ω⁻¹) *ᵥ x.ofLp + (β - 1)
    0 < β ∧ β < 1 ∧ x ∈ Matrix.quadraticEllipsoid 0 Ω ∧
      (∃ (q : ℕ) (R : Matrix (Fin 1) (Fin 1) ℝ) (a : Fin q → Fin 1 → ℝ) (lam_sdp : ℝ)
        (Y_sdp : Matrix (Fin 1) (Fin 1) ℝ), R.PosDef ∧ 0 < lam_sdp ∧ lam_sdp < 1 ∧
        IsInfHorizonFeasible A B D R a β lam_sdp Ω Y_sdp) ∧
      ∃ lam gam : ℝ, 0 ≤ lam ∧ 0 ≤ gam ∧
        u.ofLp ⬝ᵥ (Bᵀ * Ω⁻¹ * B) *ᵥ u.ofLp + 2 * (((Bᵀ * Ω⁻¹) *ᵥ (A *ᵥ x.ofLp)) ⬝ᵥ u.ofLp) +
          κ_bad + gam ≤ 0 ∧
        0 ≤ Matrix.fromBlocks (lam • (1 : Matrix (Fin 1) (Fin 1) ℝ) - Dᵀ * Ω⁻¹ * D)
          (Matrix.replicateCol Unit v) (Matrix.replicateRow Unit v)
          (Matrix.of fun _ _ ↦ gam - lam) ∧
        ¬ IsSafetyFilterFeasible A B D Ω β x u := by
  intro A B D Ω β x u v κ_bad
  have hΩ1 : (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  have hv0 : v 0 = 1 / 8 := by
    simp [v, D, Ω, B, A, x, u, hΩ1, Matrix.mulVec, dotProduct]; norm_num
  refine ⟨by norm_num, by norm_num, by rw [Matrix.mem_quadraticEllipsoid_iff_dotProduct]; simp [x],
    ⟨2, 1, ![Pi.single 0 1, Pi.single 0 (-1)], 1 / 16, 0, Matrix.PosDef.one, by norm_num,
      by norm_num, isInfHorizonFeasible_finOne_zero_one (by norm_num) (by norm_num)⟩,
    1 / 8, 1 / 2, by norm_num, by norm_num, ?_, ?_, fun hfeas ↦ ?_⟩
  · simp [A, B, Ω, β, x, u, κ_bad, hΩ1, dotProduct, Matrix.mulVec]; norm_num
  · rw [Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (by
        ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [D, Ω, Matrix.one_apply, eq_comm]), fun z ↦ ?_⟩
    simp only [star_trivial, dotProduct, mulVec, Fintype.sum_sum_type, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, Matrix.replicateCol_apply, Matrix.replicateRow_apply, Matrix.of_apply,
      smul_eq_mul, D, Ω, hv0, hΩ1]; norm_num
    nlinarith [sq_nonneg (z (.inl 0) + 2 * z (.inr ())), sq_nonneg (z (.inr ()))]
  · have hw := hfeas (WithLp.toLp 2 ![1]) (by rw [mem_unitBallSupport_iff]; simp [dotProduct])
    simp [quadCBF_def, hΩ1, dotProduct, Matrix.mulVec, A, B, D, Ω, β, x, u] at hw; norm_num at hw

/-- **Incompleteness of unrepaired `κ = xᵀ (Aᵀ Ω⁻¹ A - β Ω⁻¹) x + (β - 1)`**: on a controllable
SDP-feasible system (`A = 0, B = 1, D = (1/2) • 1, Ω = 1, β = 3/4`) at `x = 0 ∈ ℬ, u = 1/4`,
`IsSafetyFilterFeasible` holds yet no `(lam, gam)` satisfies the unamended `κ` constraint. -/
theorem exists_counterexample_unrepaired_safetyFilter_kappa_incomplete :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let D : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
    let Ω : Matrix (Fin 1) (Fin 1) ℝ := 1
    let β : ℝ := 3 / 4
    let x : EuclideanSpace ℝ (Fin 1) := 0
    let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 4]
    let κ_bad := x.ofLp ⬝ᵥ (Aᵀ * Ω⁻¹ * A - β • Ω⁻¹) *ᵥ x.ofLp + (β - 1)
    0 < β ∧ β < 1 ∧ x ∈ Matrix.quadraticEllipsoid 0 Ω ∧
      (∃ (q : ℕ) (R : Matrix (Fin 1) (Fin 1) ℝ) (a : Fin q → Fin 1 → ℝ) (lam_sdp : ℝ)
        (Y_sdp : Matrix (Fin 1) (Fin 1) ℝ), R.PosDef ∧ 0 < lam_sdp ∧ lam_sdp < 1 ∧
        IsInfHorizonFeasible A B D R a β lam_sdp Ω Y_sdp) ∧
      IsSafetyFilterFeasible A B D Ω β x u ∧
      ¬ ∃ lam gam : ℝ, 0 ≤ lam ∧ 0 ≤ gam ∧
        u.ofLp ⬝ᵥ (Bᵀ * Ω⁻¹ * B) *ᵥ u.ofLp + 2 * (((Bᵀ * Ω⁻¹) *ᵥ (A *ᵥ x.ofLp)) ⬝ᵥ u.ofLp) +
          κ_bad + gam ≤ 0 ∧
        0 ≤ Matrix.fromBlocks (lam • (1 : Matrix (Fin 1) (Fin 1) ℝ) - Dᵀ * Ω⁻¹ * D)
          (Matrix.replicateCol Unit ((Dᵀ * Ω⁻¹ * B) *ᵥ u.ofLp + (Dᵀ * Ω⁻¹) *ᵥ (A *ᵥ x.ofLp)))
          (Matrix.replicateRow Unit ((Dᵀ * Ω⁻¹ * B) *ᵥ u.ofLp + (Dᵀ * Ω⁻¹) *ᵥ (A *ᵥ x.ofLp)))
          (Matrix.of fun _ _ ↦ gam - lam) := by
  intro A B D Ω β x u κ_bad
  have hΩ1 : (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  refine ⟨by norm_num, by norm_num, by rw [Matrix.mem_quadraticEllipsoid_iff_dotProduct]; simp [x],
    ⟨2, 1, ![Pi.single 0 1, Pi.single 0 (-1)], 1 / 4, 0, Matrix.PosDef.one, by norm_num,
      by norm_num, isInfHorizonFeasible_finOne_zero_one (by norm_num) (by norm_num)⟩,
    fun w hw ↦ ?_, ?_⟩
  · rw [mem_unitBallSupport_iff] at hw
    have hstep : (A.toEuclideanLin x + B.toEuclideanLin u + D.toEuclideanLin w).ofLp 0 =
        (1 / 4 : ℝ) + (1 / 2 : ℝ) * w.ofLp 0 := by
      change (A *ᵥ x.ofLp + B *ᵥ u.ofLp + D *ᵥ w.ofLp) 0 = _
      simp [A, B, D, x, u, Matrix.mulVec, dotProduct]
    simp only [dotProduct, Fin.sum_univ_one, Fin.isValue] at hw
    simp only [quadCBF_def, Ω, β, hΩ1, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Fin.isValue,
      Matrix.one_apply_eq, one_mul, hstep, x, PiLp.zero_apply, zero_mul]
    nlinarith [sq_nonneg (w.ofLp 0), sq_nonneg (w.ofLp 0 - 1), sq_nonneg (w.ofLp 0 + 1)]
  · rintro ⟨lam, gam, _, _, hq, hM⟩
    have hdiag1 := (Matrix.LE.le.posSemidef hM).diag_nonneg (i := .inl 0)
    have hdiag2 := (Matrix.LE.le.posSemidef hM).diag_nonneg (i := .inr ())
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul, hΩ1, D, Ω] at hdiag1 hdiag2
    simp [A, B, Ω, β, x, u, κ_bad, hΩ1, dotProduct, Matrix.mulVec] at hq
    norm_num at hdiag1 hdiag2 hq
    linarith

/-- **Counterexample to obstacle-avoidance set union typo**: for semialgebraic sets `Ybar` and
`𝒪 i`, `Ybar ∪ (univ \ ⋃ i, 𝒪 i) ≠ Ybar \ ⋃ i, 𝒪 i` in general. -/
theorem exists_counterexample_unrepaired_obstacle_union :
    ∃ (Ybar : Set (Fin 1 → ℝ)) (𝒪 : Fin 1 → Set (Fin 1 → ℝ)),
      TauCeti.IsSemialgebraic Ybar ∧ (∀ i, TauCeti.IsSemialgebraic (𝒪 i)) ∧
      Ybar ∪ (Set.univ \ ⋃ i, 𝒪 i) ≠ Ybar \ ⋃ i, 𝒪 i := by
  refine ⟨{x | x 0 ≤ 0}, fun _ ↦ {x | 1 ≤ x 0}, ?_, fun _ ↦ ?_, fun heq ↦ ?_⟩
  · have hset : {x : Fin 1 → ℝ | x 0 ≤ 0} =
        {x : Fin 1 → ℝ | 0 ≤ MvPolynomial.eval x (-MvPolynomial.X 0)} := by
      ext x; simp
    rw [hset]; exact TauCeti.isSemialgebraic_eval_nonneg (-MvPolynomial.X 0)
  · have hset : {x : Fin 1 → ℝ | 1 ≤ x 0} =
        {x : Fin 1 → ℝ | 0 ≤ MvPolynomial.eval x (MvPolynomial.X 0 - 1)} := by
      ext x; simp
    rw [hset]; exact TauCeti.isSemialgebraic_eval_nonneg (MvPolynomial.X 0 - 1)
  · have hmem2 : (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) ∈
        ({x : Fin 1 → ℝ | x 0 ≤ 0} : Set (Fin 1 → ℝ)) ∪
        (Set.univ \ ⋃ _ : Fin 1, {x : Fin 1 → ℝ | 1 ≤ x 0}) := by
      refine Or.inr ⟨trivial, ?_⟩
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists]
      intro _; norm_num
    rw [heq] at hmem2
    have hle : (1 / 2 : ℝ) ≤ 0 := hmem2.1
    norm_num at hle

private lemma alg1_step2_poly_fin_one (c sb sw : ℝ) :
    let A : Matrix (Fin 1) (Fin 1) ℝ := (1 / 4 : ℝ) • 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 0
    let D : Matrix (Fin 1) (Fin 1) ℝ := (1 / 8 : ℝ) • 1
    let K : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Ω' : Matrix (Fin 1) (Fin 1) ℝ := c • 1
    let σ_b : MvPolynomial (Fin 1) ℝ := MvPolynomial.C sb
    let σ_w : MvPolynomial (Fin 1) ℝ := MvPolynomial.C sw
    MvPolynomial.bind₁ (closedLoopNextStatePoly A B D K) (quadFormCBFPoly Ω') -
        MvPolynomial.rename Sum.inl σ_b * MvPolynomial.rename Sum.inl (quadFormCBFPoly Ω') -
        MvPolynomial.rename Sum.inl σ_w * unitBallPoly (Fin 1) (Fin 1) =
      MvPolynomial.C (1 - sb - sw) +
        MvPolynomial.C (sb * c - c / 16) * MvPolynomial.X (.inl 0) ^ 2 -
        MvPolynomial.C (c / 16) * MvPolynomial.X (.inl 0) * MvPolynomial.X (.inr 0) +
        MvPolynomial.C (sw - c / 64) * MvPolynomial.X (.inr 0) ^ 2 := by
  intro A B D K Ω' σ_b σ_w
  conv_lhs =>
    simp only [quadFormCBFPoly_def, closedLoopNextStatePoly_def, unitBallPoly_def, A, B, D, K,
      Ω', σ_b, σ_w, Matrix.zero_mul, add_zero, Matrix.add_apply, Matrix.zero_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Fin.sum_univ_one, Fin.isValue,
      map_sub, map_one, map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right,
      MvPolynomial.rename_C, MvPolynomial.rename_X]
  let x : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ := MvPolynomial.X (.inl 0)
  let w : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ := MvPolynomial.X (.inr 0)
  have hc0 : (1 : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ) - MvPolynomial.C sb - MvPolynomial.C sw =
      MvPolynomial.C (1 - sb - sw) := by
    rw [← map_one MvPolynomial.C, ← map_sub, ← map_sub]
  have hc1 : MvPolynomial.C sb * MvPolynomial.C c -
      MvPolynomial.C c * MvPolynomial.C (1 / 4 : ℝ) * MvPolynomial.C (1 / 4 : ℝ) =
      (MvPolynomial.C (sb * c - c / 16) : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ) := by
    simp only [← map_mul, ← map_sub]; congr 1; ring
  have hc2 : (2 : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ) * MvPolynomial.C c *
      MvPolynomial.C (1 / 4 : ℝ) * MvPolynomial.C (1 / 8 : ℝ) = MvPolynomial.C (c / 16) := by
    rw [(map_ofNat MvPolynomial.C 2).symm]
    simp only [← map_mul]; congr 1; ring
  have hc3 : MvPolynomial.C sw -
      MvPolynomial.C c * MvPolynomial.C (1 / 8 : ℝ) * MvPolynomial.C (1 / 8 : ℝ) =
      (MvPolynomial.C (sw - c / 64) : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ) := by
    simp only [← map_mul, ← map_sub]; congr 1; ring
  calc 1 - MvPolynomial.C c * (MvPolynomial.C (1 / 4 : ℝ) * x + MvPolynomial.C (1 / 8 : ℝ) * w) *
          (MvPolynomial.C (1 / 4 : ℝ) * x + MvPolynomial.C (1 / 8 : ℝ) * w) -
        MvPolynomial.C sb * (1 - MvPolynomial.C c * x * x) - MvPolynomial.C sw * (1 - w ^ 2)
      = ((1 : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ) - MvPolynomial.C sb - MvPolynomial.C sw) +
          (MvPolynomial.C sb * MvPolynomial.C c -
            MvPolynomial.C c * MvPolynomial.C (1 / 4 : ℝ) * MvPolynomial.C (1 / 4 : ℝ)) * x ^ 2 -
          ((2 : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ) * MvPolynomial.C c *
            MvPolynomial.C (1 / 4 : ℝ) * MvPolynomial.C (1 / 8 : ℝ)) * x * w +
          (MvPolynomial.C sw -
            MvPolynomial.C c * MvPolynomial.C (1 / 8 : ℝ) * MvPolynomial.C (1 / 8 : ℝ)) *
            w ^ 2 := by ring
    _ = MvPolynomial.C (1 - sb - sw) + MvPolynomial.C (sb * c - c / 16) * x ^ 2 -
          MvPolynomial.C (c / 16) * x * w + MvPolynomial.C (sw - c / 64) * w ^ 2 := by
        rw [hc0, hc1, hc2, hc3]

/-- **Counterexample to CBF-update SOS subproblem convexity when `σ_b` varies**: even restricting to
`Ω'.PosDef` and compact initial/safe sets, two feasible tuples `(Ω'₁, σ_b1, σ_w1, σ_r1, σ_s1)` and
`(Ω'₂, σ_b2, σ_w2, σ_r2, σ_s2)` have a midpoint violating the SOS invariance condition. -/
theorem exists_counterexample_alg1_step2_nonconvex_sigma_b :
    let A : Matrix (Fin 1) (Fin 1) ℝ := (1 / 4 : ℝ) • 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 0
    let D : Matrix (Fin 1) (Fin 1) ℝ := (1 / 8 : ℝ) • 1
    let r : Fin 1 → MvPolynomial (Fin 1) ℝ :=
      fun _ ↦ 1 - MvPolynomial.C (16 : ℝ) * MvPolynomial.X 0 ^ 2
    let s : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ 1 - MvPolynomial.X 0 ^ 2
    let K : Matrix (Fin 1) (Fin 1) ℝ := 0
    ∃ (Ω₁ Ω₂ : Matrix (Fin 1) (Fin 1) ℝ) (σ_b1 σ_b2 σ_w1 σ_w2 : MvPolynomial (Fin 1) ℝ)
      (σ_r1 σ_r2 σ_s1 σ_s2 : Fin 1 → MvPolynomial (Fin 1) ℝ),
      IsAlg1Step2Feasible A B D r s K Ω₁ σ_b1 σ_w1 σ_r1 σ_s1 ∧
      IsAlg1Step2Feasible A B D r s K Ω₂ σ_b2 σ_w2 σ_r2 σ_s2 ∧
      ¬ IsAlg1Step2Feasible A B D r s K ((1 / 2 : ℝ) • Ω₁ + (1 / 2 : ℝ) • Ω₂)
        ((1 / 2 : ℝ) • σ_b1 + (1 / 2 : ℝ) • σ_b2) ((1 / 2 : ℝ) • σ_w1 + (1 / 2 : ℝ) • σ_w2)
        ((1 / 2 : ℝ) • σ_r1 + (1 / 2 : ℝ) • σ_r2) ((1 / 2 : ℝ) • σ_s1 + (1 / 2 : ℝ) • σ_s2) := by
  intro A B D r s K
  let Ω₁ : Matrix (Fin 1) (Fin 1) ℝ := (1 : ℝ) • 1
  let Ω₂ : Matrix (Fin 1) (Fin 1) ℝ := (16 : ℝ) • 1
  let σ_b1 : MvPolynomial (Fin 1) ℝ := MvPolynomial.C (3 / 32 : ℝ)
  let σ_b2 : MvPolynomial (Fin 1) ℝ := MvPolynomial.C (3 / 16 : ℝ)
  let σ_w1 : MvPolynomial (Fin 1) ℝ := MvPolynomial.C (3 / 64 : ℝ)
  let σ_w2 : MvPolynomial (Fin 1) ℝ := MvPolynomial.C (3 / 8 : ℝ)
  let σ_r1 : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ MvPolynomial.C (1 / 16 : ℝ)
  let σ_r2 : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ 1
  let σ_s1 : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ 1
  let σ_s2 : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ 1
  have hsqC : ∀ c : ℝ, 0 ≤ c → IsSumSq (MvPolynomial.C c : MvPolynomial (Fin 1) ℝ) :=
    fun c hc ↦ by
      rw [show (MvPolynomial.C c : MvPolynomial (Fin 1) ℝ) = MvPolynomial.C (Real.sqrt c) ^ 2 by
        rw [← map_pow, Real.sq_sqrt hc]]
      exact (IsSquare.sq _).isSumSq
  have hquad_sos : ∀ (a0 c1 c2 c3 : ℝ), 0 ≤ a0 → 0 < c1 → c1 * c3 = c2 ^ 2 →
      IsSumSq (MvPolynomial.C a0 + MvPolynomial.C c1 * MvPolynomial.X (.inl 0) ^ 2 -
        MvPolynomial.C (2 * c2) * MvPolynomial.X (.inl 0) * MvPolynomial.X (.inr 0) +
        MvPolynomial.C c3 * MvPolynomial.X (.inr 0) ^ 2 : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ) := by
    intro a0 c1 c2 c3 ha0 hc1 hdet
    have ha0' : (MvPolynomial.C (Real.sqrt a0) : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ) ^ 2 =
        MvPolynomial.C a0 := by rw [← map_pow, Real.sq_sqrt ha0]
    have hc1' : (MvPolynomial.C (Real.sqrt c1) : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ) ^ 2 =
        MvPolynomial.C c1 := by rw [← map_pow, Real.sq_sqrt hc1.le]
    have hc12 : (MvPolynomial.C (Real.sqrt c1) : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ) *
        MvPolynomial.C (c2 / Real.sqrt c1) = MvPolynomial.C c2 := by
      rw [← map_mul, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hc1).ne']
    have hc3' : (MvPolynomial.C (c2 / Real.sqrt c1) : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ) ^ 2 =
        MvPolynomial.C c3 := by
      rw [← map_pow, div_pow, Real.sq_sqrt hc1.le, ← hdet, mul_div_cancel_left₀ _ hc1.ne']
    have hpoly : (MvPolynomial.C a0 + MvPolynomial.C c1 * MvPolynomial.X (.inl 0) ^ 2 -
        MvPolynomial.C (2 * c2) * MvPolynomial.X (.inl 0) * MvPolynomial.X (.inr 0) +
        MvPolynomial.C c3 * MvPolynomial.X (.inr 0) ^ 2 : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ) =
        MvPolynomial.C (Real.sqrt a0) ^ 2 +
        (MvPolynomial.C (Real.sqrt c1) * MvPolynomial.X (.inl 0) -
          MvPolynomial.C (c2 / Real.sqrt c1) * MvPolynomial.X (.inr 0)) ^ 2 := by
      rw [ha0', sub_sq, mul_pow, mul_pow, hc1', hc3']
      have h2 : (MvPolynomial.C (2 * c2) : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ) =
          (2 : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ) * (MvPolynomial.C (Real.sqrt c1) *
            MvPolynomial.C (c2 / Real.sqrt c1)) := by
        rw [hc12, (map_ofNat MvPolynomial.C 2).symm, ← map_mul]
      rw [h2]; ring
    rw [hpoly]; exact ((IsSquare.sq _).isSumSq).add ((IsSquare.sq _).isSumSq)
  refine ⟨Ω₁, Ω₂, σ_b1, σ_b2, σ_w1, σ_w2, σ_r1, σ_r2, σ_s1, σ_s2, ?_, ?_, fun hmid ↦ ?_⟩
  · refine ⟨by simpa [Ω₁] using Matrix.PosDef.one, hsqC _ (by norm_num), hsqC _ (by norm_num),
      fun _ ↦ hsqC _ (by norm_num), fun _ ↦ IsSumSq.one, ?_, ?_, fun _ ↦ ?_⟩
    · rw [alg1_step2_poly_fin_one 1 (3 / 32) (3 / 64)]
      have h55 : MvPolynomial.C (1 - 3 / 32 - 3 / 64 : ℝ) =
          (MvPolynomial.C (55 / 64 : ℝ) : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ) := by norm_num
      have h32a : MvPolynomial.C (3 / 32 * 1 - 1 / 16 : ℝ) =
          (MvPolynomial.C (1 / 32 : ℝ) : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ) := by norm_num
      have h32b : MvPolynomial.C (1 / 16 : ℝ) =
          (MvPolynomial.C (2 * (1 / 32 : ℝ)) : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ) := by norm_num
      have h32c : MvPolynomial.C (3 / 64 - 1 / 64 : ℝ) =
          (MvPolynomial.C (1 / 32 : ℝ) : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ) := by norm_num
      rw [h55, h32a, h32b, h32c]
      exact hquad_sos (55 / 64) (1 / 32) (1 / 32) (1 / 32) (by norm_num) (by norm_num) (by norm_num)
    · have hpol : quadFormCBFPoly Ω₁ - ∑ j : Fin 1, σ_r1 j * r j =
          MvPolynomial.C (15 / 16 : ℝ) := by
        simp only [quadFormCBFPoly_def, Ω₁, σ_r1, r, Fin.sum_univ_one, Fin.isValue,
          Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, map_one, one_mul]
        have h1 : (1 : MvPolynomial (Fin 1) ℝ) - MvPolynomial.C (1 / 16 : ℝ) =
            MvPolynomial.C (15 / 16 : ℝ) := by
          rw [← map_one MvPolynomial.C, ← map_sub]; norm_num
        have h2 : (MvPolynomial.C (1 / 16 : ℝ) : MvPolynomial (Fin 1) ℝ) * MvPolynomial.C 16 =
            1 := by
          rw [← map_mul, ← map_one MvPolynomial.C]; norm_num
        calc (1 : MvPolynomial (Fin 1) ℝ) - MvPolynomial.X 0 * MvPolynomial.X 0 -
              MvPolynomial.C (1 / 16 : ℝ) * (1 - MvPolynomial.C (16 : ℝ) * MvPolynomial.X 0 ^ 2)
            = ((1 : MvPolynomial (Fin 1) ℝ) - MvPolynomial.C (1 / 16 : ℝ)) +
                (MvPolynomial.C (1 / 16 : ℝ) * MvPolynomial.C 16 - 1) *
                  MvPolynomial.X 0 ^ 2 := by ring
          _ = MvPolynomial.C (15 / 16 : ℝ) := by rw [h1, h2, sub_self, zero_mul, add_zero]
      rw [hpol]; exact hsqC _ (by norm_num)
    · have hpol : -quadFormCBFPoly Ω₁ + σ_s1 0 * s 0 = 0 := by
        simp [quadFormCBFPoly_def, Ω₁, σ_s1, s]; ring
      rw [hpol]; exact IsSumSq.zero
  · refine ⟨Matrix.PosDef.one.smul (by norm_num), hsqC _ (by norm_num), hsqC _ (by norm_num),
      fun _ ↦ IsSumSq.one, fun _ ↦ IsSumSq.one, ?_, ?_, fun _ ↦ ?_⟩
    · rw [alg1_step2_poly_fin_one 16 (3 / 16) (3 / 8)]
      have h7 : MvPolynomial.C (1 - 3 / 16 - 3 / 8 : ℝ) =
          (MvPolynomial.C (7 / 16 : ℝ) : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ) := by norm_num
      have h2a : MvPolynomial.C (3 / 16 * 16 - 16 / 16 : ℝ) =
          (MvPolynomial.C (2 : ℝ) : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ) := by norm_num
      have h2b : MvPolynomial.C (16 / 16 : ℝ) =
          (MvPolynomial.C (2 * (1 / 2 : ℝ)) : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ) := by norm_num
      have h8c : MvPolynomial.C (3 / 8 - 16 / 64 : ℝ) =
          (MvPolynomial.C (1 / 8 : ℝ) : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ) := by norm_num
      rw [h7, h2a, h2b, h8c]
      exact hquad_sos (7 / 16) 2 (1 / 2) (1 / 8) (by norm_num) (by norm_num) (by norm_num)
    · have hpol : quadFormCBFPoly Ω₂ - ∑ j : Fin 1, σ_r2 j * r j = 0 := by
        simp [quadFormCBFPoly_def, Ω₂, σ_r2, r]; ring
      rw [hpol]; exact IsSumSq.zero
    · have hpol : -quadFormCBFPoly Ω₂ + σ_s2 0 * s 0 =
          (MvPolynomial.C (Real.sqrt 15) * MvPolynomial.X 0) ^ 2 := by
        simp only [quadFormCBFPoly_def, Ω₂, σ_s2, s, Fin.sum_univ_one, Fin.isValue,
          Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, one_mul]
        have h15 : (MvPolynomial.C (16 : ℝ) : MvPolynomial (Fin 1) ℝ) - 1 = MvPolynomial.C 15 := by
          rw [← map_one MvPolynomial.C, ← map_sub]; norm_num
        rw [mul_pow, ← map_pow, Real.sq_sqrt (by norm_num)]
        calc -((1 : MvPolynomial (Fin 1) ℝ) - MvPolynomial.C (16 : ℝ) *
                MvPolynomial.X 0 * MvPolynomial.X 0) + (1 - MvPolynomial.X 0 ^ 2)
            = ((MvPolynomial.C (16 : ℝ) : MvPolynomial (Fin 1) ℝ) - 1) *
                MvPolynomial.X 0 ^ 2 := by ring
          _ = MvPolynomial.C (15 : ℝ) * MvPolynomial.X 0 ^ 2 := by rw [h15]
      rw [hpol]; exact (IsSquare.sq _).isSumSq
  · rcases hmid with ⟨-, -, -, -, -, hinv, -, -⟩
    have hev := MvPolynomial.isSumSq_eval_nonneg hinv (Sum.elim ![10] ![30])
    simp only [map_sub, map_add, map_mul, map_smul, MvPolynomial.eval_rename,
      Function.comp_def, Sum.elim_inl] at hev
    have hbind : MvPolynomial.eval (Sum.elim ![10] ![30]) (MvPolynomial.bind₁
        (closedLoopNextStatePoly A B D K) (quadFormCBFPoly ((1 / 2 : ℝ) • Ω₁ + (1 / 2 : ℝ) • Ω₂))) =
        1 - (fun i ↦ MvPolynomial.eval (Sum.elim ![10] ![30])
          (closedLoopNextStatePoly A B D K i)) ⬝ᵥ
          ((1 / 2 : ℝ) • Ω₁ + (1 / 2 : ℝ) • Ω₂) *ᵥ
          (fun i ↦ MvPolynomial.eval (Sum.elim ![10] ![30])
            (closedLoopNextStatePoly A B D K i)) := by
      have hfn : ∀ (f : Fin 1 → MvPolynomial (Fin 1 ⊕ Fin 1) ℝ) (g : Fin 1 ⊕ Fin 1 → ℝ)
          (p : MvPolynomial (Fin 1) ℝ), MvPolynomial.eval g (MvPolynomial.bind₁ f p) =
            MvPolynomial.eval (fun i ↦ MvPolynomial.eval g (f i)) p := by
        intro f g p
        induction p using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => simp [map_add, hp, hq]
        | mul_X p i hp => simp [map_mul, hp]
      rw [hfn, eval_quadFormCBFPoly]
    rw [hbind, eval_quadFormCBFPoly, eval_unitBallPoly] at hev
    simp only [eval_closedLoopNextStatePoly, A, B, D, K, Ω₁, Ω₂, σ_b1, σ_b2, σ_w1, σ_w2,
      Matrix.zero_mul, add_zero, dotProduct, Pi.add_apply, Matrix.mulVec, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, Fin.sum_univ_one, Fin.isValue,
      Matrix.cons_val_zero] at hev
    norm_num at hev

/-- **Infeasibility of linearized inverted pendulum SDP under `β = 0.8, δ = 0`**: for every
`R, Ω : Matrix (Fin 2) (Fin 2) ℝ` and `Y : Matrix (Fin 1) (Fin 2) ℝ`, `IsFinHorizonFeasible`
for the inverted pendulum data fails (consistent with `1 - β = 0.8`, i.e. `β = 0.2`). -/
theorem pendulum_finHorizon_infeasible (R Ω : Matrix (Fin 2) (Fin 2) ℝ)
    (Y : Matrix (Fin 1) (Fin 2) ℝ) :
    ¬ IsFinHorizonFeasible pendulumA pendulumB pendulumD R pendulumSigma pendulumSafeCoeffs
      pendulumBeta pendulumDelta Ω Y := by
  rintro ⟨hΩ, hcov, hLMI, -, hsafe⟩
  rw [covLMI_iff_trace_le pendulumD pendulumSigma_posDef.posSemidef hΩ] at hcov
  have hM := (Matrix.LE.le.posSemidef hLMI).dotProduct_mulVec_nonneg
    ((![(-5 : ℝ), -(1 / 20)] : Fin 2 → ℝ) ⊕ᵥ (![(1 : ℝ), 0] : Fin 2 → ℝ))
  have hsym : Ω 1 0 = Ω 0 1 := (hΩ.isHermitian.isSymm.apply 1 0).symm
  rw [star_trivial, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block] at hM
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct, Pi.add_apply, Matrix.mulVec,
    Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, pendulumA_def, pendulumB_def,
    pendulumBeta_def, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
    Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, smul_eq_mul, hsym] at hM
  have hineq1 : 8000 * Ω 0 0 + 200 * Ω 0 1 + Ω 1 1 ≤ 0 := by linarith
  have ha_pos : 0 < Ω 0 0 := hΩ.diag_pos (i := 0)
  have hc_pos : 0 < Ω 1 1 := hΩ.diag_pos (i := 1)
  have hdet_pos : 0 < Ω.det := hΩ.det_pos
  have hdet_eq : Ω.det = Ω 0 0 * Ω 1 1 - Ω 0 1 ^ 2 := by
    rw [Matrix.det_fin_two, hsym]; ring
  have hdet_le : 32000 * Ω.det ≤ Ω 1 1 ^ 2 := by
    have h1 : 0 ≤ -200 * Ω 0 1 - (8000 * Ω 0 0 + Ω 1 1) := by linarith
    have h2 : 0 ≤ -200 * Ω 0 1 + (8000 * Ω 0 0 + Ω 1 1) := by linarith
    have hsq : (8000 * Ω 0 0 + Ω 1 1) ^ 2 ≤ 40000 * Ω 0 1 ^ 2 := by
      have hm := mul_nonneg h1 h2; linarith
    nlinarith [sq_nonneg (8000 * Ω 0 0 - 3 / 2 * Ω 1 1)]
  have hinv_eq : Ω⁻¹ = Ω.det⁻¹ • Ω.adjugate := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have hinv00 : Ω⁻¹ 0 0 = Ω 1 1 / Ω.det := by
    rw [hinv_eq, Matrix.smul_apply, Matrix.adjugate_fin_two, smul_eq_mul, div_eq_inv_mul]; simp
  have hinv11 : Ω⁻¹ 1 1 = Ω 0 0 / Ω.det := by
    rw [hinv_eq, Matrix.smul_apply, Matrix.adjugate_fin_two, smul_eq_mul, div_eq_inv_mul]; simp
  simp only [pendulumD_def, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, pendulumBeta_def,
    pendulumDelta_def, sub_zero, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.isValue, pendulumSigma_def, Matrix.diagonal_apply, hinv00, hinv11]
    at hcov
  norm_num at hcov
  have hcov_mul : Ω 1 1 * (3 / 400 : ℝ) ^ 2 + Ω 0 0 * (1 / 20 : ℝ) ^ 2 ≤ 4 / 5 * Ω.det := by
    have hmul := mul_le_mul_of_nonneg_right hcov hdet_pos.le
    calc Ω 1 1 * (3 / 400 : ℝ) ^ 2 + Ω 0 0 * (1 / 20 : ℝ) ^ 2
        = (Ω 1 1 / Ω.det * (9 / 160000) + Ω 0 0 / Ω.det * (1 / 400)) * Ω.det := by
            field_simp [hdet_pos.ne']; ring
      _ ≤ 4 / 5 * Ω.det := hmul
  have hc_gt : 9 / 4 < Ω 1 1 := by nlinarith
  have hs3 : (6 / Real.pi) * (Ω 1 1 * (6 / Real.pi)) ≤ 1 := by
    simpa [pendulumSafeCoeffs_def, dotProduct, Matrix.mulVec, Pi.single_apply] using hsafe 3
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hc_le : Ω 1 1 ≤ (Real.pi / 6) ^ 2 := by
    have hmul : (6 / Real.pi) ^ 2 * Ω 1 1 ≤ 1 := by
      calc (6 / Real.pi) ^ 2 * Ω 1 1 = (6 / Real.pi) * (Ω 1 1 * (6 / Real.pi)) := by ring
        _ ≤ 1 := hs3
    have hpos_sq : 0 < (6 / Real.pi) ^ 2 := sq_pos_of_pos (div_pos (by norm_num) hpi_pos)
    calc Ω 1 1 ≤ 1 / (6 / Real.pi) ^ 2 := (le_div_iff₀' hpos_sq).mpr hmul
      _ = (Real.pi / 6) ^ 2 := by field_simp [hpi_pos.ne']
  have hbound : (Real.pi / 6) ^ 2 < 4 / 9 := by nlinarith
  linarith

end ExtensionsAndExamplesErrata

end Papers.arxiv_2505_08559

end
