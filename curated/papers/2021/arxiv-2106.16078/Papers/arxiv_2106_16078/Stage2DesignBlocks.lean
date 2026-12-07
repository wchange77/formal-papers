module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Xing, Benjamin Gravell, Xingkang He,
   Karl Henrik Johansson, Tyler Summers, "Identification of Linear Systems with Multiplicative
   Noise from Multiple Trajectory Data", arXiv:2106.16078 (v1),
   https://arxiv.org/abs/2106.16078. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_16078.FiniteSampleNominal

/-!
# Stage-2 Design Moment Blocks and Matrix Bernstein Bounds (`etaD`, `etaL`)

This module formalizes the Stage-2 nominal moment blocks (`M₁`, `L₁`, `U`) and Matrix Bernstein
concentration bounds (`η_D`, `η_L`) from the first half of Lemma 7
in Appendix G of Yu Xing, Benjamin Gravell, Xingkang He, Karl Henrik Johansson, and Tyler Summers,
*Identification of Linear Systems with Multiplicative Noise from Multiple Trajectory Data*
(`arXiv:2106.16078v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_16078.nominalBlockM1`, `Papers.arxiv_2106_16078.nominalBlockL1`,
  `Papers.arxiv_2106_16078.nominalBlockU`: deterministic Stage-2 moment blocks.
* `Papers.arxiv_2106_16078.swap_prod_gram_eq`,
  `Papers.arxiv_2106_16078.l2_opNorm_eq_of_swap_prod`: product-order transpose invariance of
  cross-moment Gram matrices and spectral norms.
* `Papers.arxiv_2106_16078.etaD`, `Papers.arxiv_2106_16078.etaL`: Stage-2 Matrix Bernstein
  tail bounds (`η_D`, `η_L`).
* `Papers.arxiv_2106_16078.lemma7_bounded_D`, `Papers.arxiv_2106_16078.lemma7_bounded_M2`,
  `Papers.arxiv_2106_16078.lemma7_bounded_L1`: concentration bounds for
  `empDesignD - nominalDesignD`, shifted second-moment blocks, and cross-moment blocks.

## Source correspondence

* Appendix G (`arxiv.tex`, lines 2810–3077): definitions of
  `M₁`, `M₂`, `L₁`, `L₂`, `U` (lines 2820–2837, 2901–2907), Lemma 7 `D`-bound
  (`\label{lem:bounded_C_and_D}`, lines 2839–3022), shifted `M₂` bound (`\label{eq:bound_of_M2}`,
  lines 3029–3034), and cross-moment `L₁`/`L₂` bounds (`\label{eq:bound_of_L1}`,
  lines 3035–3077).

## Formalization Notes

* None for `etaD`, `etaL`, and the Matrix Bernstein block bounds themselves (see
  `Papers/arxiv_2106_16078/README.md` for Erratum 4 on the subsequent `etaC` bound of Lemma 7).
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal InnerProductSpace Kronecker Matrix MatrixOrder Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2106_16078

/-! ### 1. Stage-2 Nominal Moment Blocks and Swap-Norm Identities -/

section Stage2Blocks

/-- Nominal reduced second-moment block `M₁ = [\tilde{X}_{ℓ-1} ⋯ \tilde{X}_0]`. -/
def nominalBlockM1 {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (SigmaA' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (SigmaB' : Matrix (Fin n × Fin n) (Fin m × Fin m) ℝ)
    (μ₀ : Fin n → ℝ) (X₀ : Matrix (Fin n) (Fin n) ℝ) (ν : ℕ → Fin m → ℝ)
    (Ubar : ℕ → Matrix (Fin m) (Fin m) ℝ) (ℓ : ℕ) : Matrix (LowerTriIdx n) (Fin ℓ) ℝ :=
  Matrix.of fun p j ↦ nominalRedSecTraj A B SigmaA' SigmaB' μ₀ X₀ ν Ubar j.rev.1 p

theorem nominalBlockM1_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (SigmaA' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (SigmaB' : Matrix (Fin n × Fin n) (Fin m × Fin m) ℝ) (μ₀ : Fin n → ℝ)
    (X₀ : Matrix (Fin n) (Fin n) ℝ) (ν : ℕ → Fin m → ℝ) (Ubar : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (ℓ : ℕ) : nominalBlockM1 A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ =
      Matrix.of fun p j ↦ nominalRedSecTraj A B SigmaA' SigmaB' μ₀ X₀ ν Ubar j.rev.1 p := by
  rfl

/-- Nominal cross-moment block `L₁ = [W_{ℓ-1} ⋯ W_0]`. -/
def nominalBlockL1 {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (μ₀ : Fin n → ℝ) (ν : ℕ → Fin m → ℝ) (ℓ : ℕ) : Matrix (Fin m × Fin n) (Fin ℓ) ℝ :=
  Matrix.of fun q j ↦ nominalCrossW A B μ₀ ν j.rev.1 q

theorem nominalBlockL1_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (μ₀ : Fin n → ℝ) (ν : ℕ → Fin m → ℝ) (ℓ : ℕ) :
    nominalBlockL1 A B μ₀ ν ℓ = Matrix.of fun q j ↦ nominalCrossW A B μ₀ ν j.rev.1 q := by rfl

/-- Deterministic reduced input second-moment block `U = [\tilde{U}_{ℓ-1} ⋯ \tilde{U}_0]`. -/
def nominalBlockU {m : ℕ} (ν : ℕ → Fin m → ℝ) (Ubar : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (ℓ : ℕ) : Matrix (LowerTriIdx m) (Fin ℓ) ℝ :=
  Matrix.of fun q j ↦ inputReducedSecondMoment ν Ubar j.rev.1 q

theorem nominalBlockU_def {m : ℕ} (ν : ℕ → Fin m → ℝ) (Ubar : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (ℓ : ℕ) : nominalBlockU ν Ubar ℓ =
      Matrix.of fun q j ↦ inputReducedSecondMoment ν Ubar j.rev.1 q := by rfl

/-- Swapping product factors in row indices preserves the column Gram matrix `Yᵀ * Y = Xᵀ * X`. -/
theorem swap_prod_gram_eq {n m ℓ : ℕ} (X : Matrix (Fin m × Fin n) (Fin ℓ) ℝ)
    (Y : Matrix (Fin n × Fin m) (Fin ℓ) ℝ) (hXY : ∀ i k j, Y (i, k) j = X (k, i) j) :
    Yᵀ * Y = Xᵀ * X := by
  ext j₁ j₂; simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact Fintype.sum_equiv (Equiv.prodComm (Fin n) (Fin m))
    (fun q ↦ Y q j₁ * Y q j₂) (fun q ↦ X q j₁ * X q j₂) fun ⟨i, k⟩ ↦ by simp [hXY]

/-- Swapping product factors in row indices preserves the Euclidean operator norm `‖Y‖ = ‖X‖`. -/
theorem l2_opNorm_eq_of_swap_prod {n m ℓ : ℕ} (X : Matrix (Fin m × Fin n) (Fin ℓ) ℝ)
    (Y : Matrix (Fin n × Fin m) (Fin ℓ) ℝ) (hXY : ∀ i k j, Y (i, k) j = X (k, i) j) :
    ‖Y‖ = ‖X‖ := by
  have hsq : ‖Y‖ ^ 2 = ‖X‖ ^ 2 := by
    rw [← l2_opNorm_transpose_mul_self Y, swap_prod_gram_eq X Y hXY,
      l2_opNorm_transpose_mul_self X]
  exact (sq_eq_sq₀ (norm_nonneg Y) (norm_nonneg X)).mp hsq

/-- Matrix Bernstein tail bound `η_D(ε)` for Stage-2 empirical regressor matrices. -/
def etaD (n ℓ nr : ℕ) (cF ε : ℝ) : ℝ := bernsteinTail (n * (n + 1) / 2) ℓ nr cF ε

theorem etaD_def (n ℓ nr : ℕ) (cF ε : ℝ) :
    etaD n ℓ nr cF ε = bernsteinTail (n * (n + 1) / 2) ℓ nr cF ε := by rfl

theorem etaD_nonneg (n ℓ nr : ℕ) (cF ε : ℝ) : 0 ≤ etaD n ℓ nr cF ε :=
  bernsteinTail_nonneg _ ℓ nr cF ε

theorem antitoneOn_etaD (n ℓ nr : ℕ) (cF : ℝ) : AntitoneOn (etaD n ℓ nr cF) (Set.Ici 0) :=
  antitoneOn_bernsteinTail _ ℓ nr cF

/-- Matrix Bernstein tail bound `η_L(ε)` for Stage-2 cross-moment blocks. -/
def etaL (n m ℓ nr : ℕ) (cW ε : ℝ) : ℝ := bernsteinTail (n * m) ℓ nr cW ε

theorem etaL_def (n m ℓ nr : ℕ) (cW ε : ℝ) :
    etaL n m ℓ nr cW ε = bernsteinTail (n * m) ℓ nr cW ε := by rfl

theorem etaL_nonneg (n m ℓ nr : ℕ) (cW ε : ℝ) : 0 ≤ etaL n m ℓ nr cW ε :=
  bernsteinTail_nonneg _ ℓ nr cW ε

theorem antitoneOn_etaL (n m ℓ nr : ℕ) (cW : ℝ) : AntitoneOn (etaL n m ℓ nr cW) (Set.Ici 0) :=
  antitoneOn_bernsteinTail _ ℓ nr cW

end Stage2Blocks

/-! ### 2. Stage-2 Matrix Bernstein Concentration (`D`, `M₂`, and `L₁`) -/

section Stage2TailSetup

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n m ℓ nr : ℕ}
  {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
  {SigmaA' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ}
  {SigmaB' : Matrix (Fin n × Fin n) (Fin m × Fin m) ℝ}
  {μ₀ : Fin n → ℝ} {X₀ : Matrix (Fin n) (Fin n) ℝ} {ν : ℕ → Fin m → ℝ}
  {Ubar : ℕ → Matrix (Fin m) (Fin m) ℝ} {x₀ : Fin nr → Ω → Fin n → ℝ}
  {u : Fin nr → ℕ → Ω → Fin m → ℝ} {Abar : Fin nr → ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
  {Bbar : Fin nr → ℕ → Ω → Matrix (Fin n) (Fin m) ℝ}
  {cX cU cAbar cBbar cμ cDeltaX cν cSigmaA' cSigmaB' : ℝ}

private lemma secondMomentDevBlock_prob_le (hnr : 1 ≤ nr)
    (h1 : Assumption1 μ ℓ A B SigmaA' SigmaB' μ₀ X₀ ν Ubar x₀ u Abar Bbar)
    (h2 : Assumption2 μ ℓ x₀ u Abar Bbar cX cU cAbar cBbar)
    (hdev : DeviationBounds μ ℓ SigmaA' SigmaB' x₀ u Abar Bbar cμ cDeltaX cν cSigmaA' cSigmaB')
    (τ : Fin ℓ → ℕ) (hτ : ∀ j : Fin ℓ, τ j ≤ ℓ) {ε : ℝ} (hε : 0 < ε) :
    let x_emp := fun ω (k : Fin nr) t ↦ multiRolloutState A B Abar Bbar x₀ u k t ω
    let Mhat := fun ω ↦ Matrix.of fun (p : LowerTriIdx n) (j : Fin ℓ) ↦
      empReducedSecondMoment (x_emp ω) (τ j) p
    let Mnom := Matrix.of fun (p : LowerTriIdx n) (j : Fin ℓ) ↦
      nominalRedSecTraj A B SigmaA' SigmaB' μ₀ X₀ ν Ubar (τ j) p
    μ.real {ω | ε ≤ ‖Mhat ω - Mnom‖} ≤
      etaD n ℓ nr
        (constCF A B SigmaA' SigmaB' ℓ cX cU cAbar cBbar cμ cDeltaX cν cSigmaA' cSigmaB') ε := by
  intro x_emp Mhat Mnom
  set cF := constCF A B SigmaA' SigmaB' ℓ cX cU cAbar cBbar cμ cDeltaX cν cSigmaA' cSigmaB'
  have hnr_ne : (nr : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let W : Fin nr → Ω → Matrix (LowerTriIdx n) (Fin ℓ) ℝ := fun k ω ↦ Matrix.of fun p j ↦
    (P1 n *ᵥ vect (outerMat (x_emp ω k (τ j)) (x_emp ω k (τ j)))) p -
      nominalRedSecTraj A B SigmaA' SigmaB' μ₀ X₀ ν Ubar (τ j) p
  have hEq (ω : Ω) : Mhat ω - Mnom = (nr : ℝ)⁻¹ • ∑ k : Fin nr, W k ω := by
    ext p j
    have havg := congrFun (empReducedSecondMoment_eq_avg (x_emp ω) (τ j)) p
    simp only [Mhat, Mnom, W, Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply,
      Matrix.sum_apply, smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_sub] at havg ⊢
    rw [havg, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, inv_mul_cancel_left₀ hnr_ne]
  simp_rw [hEq]
  let φ : ((Fin (ℓ + 1) → Fin n → ℝ) × (Fin ℓ → Fin m → ℝ)) →
      Matrix (LowerTriIdx n) (Fin ℓ) ℝ := fun p ↦ Matrix.of fun q j ↦
    let v := p.1 (⟨τ j, Nat.lt_succ_of_le (hτ j)⟩ : Fin (ℓ + 1))
    (P1 n *ᵥ vect (outerMat v v)) q -
      nominalRedSecTraj A B SigmaA' SigmaB' μ₀ X₀ ν Ubar (τ j) q
  have hφ : Measurable φ := by
    change Measurable fun p : (Fin (ℓ + 1) → Fin n → ℝ) × (Fin ℓ → Fin m → ℝ) ↦
      fun (q : LowerTriIdx n) (j : Fin ℓ) ↦
        (P1 n *ᵥ vect (outerMat (p.1 ⟨τ j, Nat.lt_succ_of_le (hτ j)⟩)
          (p.1 ⟨τ j, Nat.lt_succ_of_le (hτ j)⟩))) q -
          nominalRedSecTraj A B SigmaA' SigmaB' μ₀ X₀ ν Ubar (τ j) q
    refine Measurable.of_eval fun q ↦ Measurable.of_eval fun j ↦ ?_
    have hv : Measurable fun p : (Fin (ℓ + 1) → Fin n → ℝ) × (Fin ℓ → Fin m → ℝ) ↦
        p.1 ⟨τ j, Nat.lt_succ_of_le (hτ j)⟩ :=
      (measurable_pi_apply _).comp measurable_fst
    simp only [P1_mulVec_apply, Matrix.vec, outerMat_apply]
    exact (((measurable_pi_apply q.1.2).comp hv).mul
      ((measurable_pi_apply q.1.1).comp hv)).sub measurable_const
  have hW_ind : iIndepFun W μ := h1.iIndepFun_of_state_input (fun _ ↦ φ) (fun _ ↦ hφ)
  have hW_meas (k : Fin nr) : AEMeasurable (W k) μ := by
    rw [show W k = (φ ∘ bundleToStateInput A B ℓ) ∘ rolloutBundle x₀ u Abar Bbar ℓ k by
      funext ω; ext q j
      simp [Function.comp_def, bundleToStateInput_rolloutBundle, W, φ, x_emp]]
    exact (hφ.comp (measurable_bundleToStateInput A B ℓ)).comp_aemeasurable
      (h1.aemeasurable_bundle k)
  set M : ℝ := Real.sqrt ((ℓ : ℝ) * cF ^ 2)
  have hW_bdd (k : Fin nr) : ∀ᵐ ω ∂μ, ‖W k ω‖ ≤ M := by
    filter_upwards [hdev.lemma1_ae h1 h2 k] with ω hω
    refine (l2_opNorm_le_frobenius (W k ω)).trans (Real.sqrt_le_sqrt ?_)
    rw [Finset.sum_comm]
    calc ∑ j : Fin ℓ, ∑ p : LowerTriIdx n, (W k ω p j) ^ 2
        ≤ ∑ _j : Fin ℓ, cF ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          have hexp_j : (∫ ω', P1 n *ᵥ vect (outerMat (x_emp ω' k (τ j))
              (x_emp ω' k (τ j))) ∂μ) =
              nominalRedSecTraj A B SigmaA' SigmaB' μ₀ X₀ ν Ubar (τ j) :=
            h1.expected_reducedSecondMoment k (hτ j)
          let L1 : (Fin n × Fin n → ℝ) →L[ℝ] (LowerTriIdx n → ℝ) :=
            LinearMap.toContinuousLinearMap
              { toFun := fun v ↦ P1 n *ᵥ v, map_add' := mulVec_add (P1 n),
                map_smul' := mulVec_smul (P1 n) }
          have hint_outer : Integrable (fun ω' ↦ vect (outerMat (x_emp ω' k (τ j))
              (x_emp ω' k (τ j)))) μ := by
            have hxt_meas : AEMeasurable (fun ω' ↦ x_emp ω' k (τ j)) μ :=
              (h1.integrable_state k (hτ j)).aemeasurable
            have hc : Continuous fun v : Fin n → ℝ ↦ vect (outerMat v v) :=
              continuous_pi fun ⟨a, b⟩ ↦ (continuous_apply b).mul (continuous_apply a)
            refine integrable_of_ae_eucNorm_le
              (C := constCM A B ℓ cX cU cAbar cBbar ^ 2)
              (hc.measurable.comp_aemeasurable hxt_meas) ?_
            filter_upwards [hdev.lemma1_ae h1 h2 k] with ω' hω'
            rw [eucNorm_vec_outerMat, ← sq]
            exact pow_le_pow_left₀ (eucNorm_nonneg _) (hω'.1 (τ j) (hτ j)).1 2
          have hcol : (fun p ↦ W k ω p j) = P1 n *ᵥ vect (outerMat (x_emp ω k (τ j))
              (x_emp ω k (τ j)) - ∫ ω', outerMat (x_emp ω' k (τ j)) (x_emp ω' k (τ j)) ∂μ) := by
            have hcomm : P1 n *ᵥ ∫ ω', vect (outerMat (x_emp ω' k (τ j))
                (x_emp ω' k (τ j))) ∂μ =
                nominalRedSecTraj A B SigmaA' SigmaB' μ₀ X₀ ν Ubar (τ j) := by
              change L1 (∫ ω', vect (outerMat (x_emp ω' k (τ j)) (x_emp ω' k (τ j))) ∂μ) = _
              rw [← L1.integral_comp_comm hint_outer]; exact hexp_j
            ext p
            change (P1 n *ᵥ vect (outerMat (x_emp ω k (τ j)) (x_emp ω k (τ j)))) p -
              nominalRedSecTraj A B SigmaA' SigmaB' μ₀ X₀ ν Ubar (τ j) p =
              (P1 n *ᵥ Matrix.vec (outerMat (x_emp ω k (τ j)) (x_emp ω k (τ j)) -
                ∫ ω', outerMat (x_emp ω' k (τ j)) (x_emp ω' k (τ j)) ∂μ)) p
            rw [Matrix.vec_sub, vec_integral, mulVec_sub, Pi.sub_apply, hcomm]
          have heuc : eucNorm (fun p ↦ W k ω p j) ≤ cF := by
            rw [hcol]
            exact (eucNorm_P1_mulVec_le _).trans (hω.1 (τ j) (hτ j)).2.2.2.2
          rw [← eucNorm_sq]
          exact pow_le_pow_left₀ (eucNorm_nonneg _) heuc 2
      _ = (ℓ : ℝ) * cF ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  rcases (Real.sqrt_nonneg ((ℓ : ℝ) * cF ^ 2)).eq_or_lt with hM0 | hM_pos
  · have hall : ∀ᵐ ω ∂μ, ∀ k : Fin nr, ‖W k ω‖ ≤ 0 :=
      ae_all_iff.mpr fun k ↦ by simpa only [← hM0, M] using hW_bdd k
    have hlt_ae : ∀ᵐ ω ∂μ, ‖(nr : ℝ)⁻¹ • ∑ k : Fin nr, W k ω‖ < ε := by
      filter_upwards [hall] with ω hω
      simpa [Finset.sum_eq_zero fun k _ ↦ norm_le_zero_iff.mp (hω k)] using hε
    have hnull : μ {ω | ε ≤ ‖(nr : ℝ)⁻¹ • ∑ k : Fin nr, W k ω‖} = 0 := by
      simpa only [not_lt] using ae_iff.mp hlt_ae
    rw [Measure.real, hnull, ENNReal.toReal_zero]; exact etaD_nonneg n ℓ nr cF ε
  · have hW_mean (k : Fin nr) (_hk : k ∈ (Finset.univ : Finset (Fin nr))) :
        ∫ ω, W k ω ∂μ = 0 := by
      have hintW : Integrable (W k) μ := integrable_of_ae_l2_opNorm_le (hW_meas k) (hW_bdd k)
      ext p j
      let Epj : Matrix (LowerTriIdx n) (Fin ℓ) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
        { toFun := fun X ↦ X p j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      let Ep : (LowerTriIdx n → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ v p, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      change Epj (∫ ω, W k ω ∂μ) = 0
      rw [← Epj.integral_comp_comm hintW]
      have hint_sq : Integrable (fun ω ↦ P1 n *ᵥ vect (outerMat (x_emp ω k (τ j))
          (x_emp ω k (τ j)))) μ := by
        have hxt_meas : AEMeasurable (fun ω' ↦ x_emp ω' k (τ j)) μ :=
          (h1.integrable_state k (hτ j)).aemeasurable
        have hc : Continuous fun v : Fin n → ℝ ↦ P1 n *ᵥ vect (outerMat v v) :=
          continuous_pi fun q ↦ by simp only [P1_mulVec_apply, Matrix.vec, outerMat_apply]; fun_prop
        refine integrable_of_ae_eucNorm_le
          (C := constCM A B ℓ cX cU cAbar cBbar ^ 2)
          (hc.measurable.comp_aemeasurable hxt_meas) ?_
        filter_upwards [hdev.lemma1_ae h1 h2 k] with ω' hω'
        refine (eucNorm_P1_mulVec_le _).trans ?_
        rw [eucNorm_vec_outerMat, ← sq]
        exact pow_le_pow_left₀ (eucNorm_nonneg _) (hω'.1 (τ j) (hτ j)).1 2
      have hW_eq : (fun ω ↦ Epj (W k ω)) = fun ω ↦
          Ep (P1 n *ᵥ vect (outerMat (x_emp ω k (τ j)) (x_emp ω k (τ j)))) -
            nominalRedSecTraj A B SigmaA' SigmaB' μ₀ X₀ ν Ubar (τ j) p := by
        funext ω; rfl
      rw [hW_eq, integral_sub (Ep.integrable_comp hint_sq) (integrable_const _), integral_const,
        probReal_univ, one_smul, Ep.integral_comp_comm hint_sq,
        h1.expected_reducedSecondMoment k (hτ j)]
      exact sub_self _
    have hbern := rect_matrix_bernstein_avg hW_ind hW_meas ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      hW_mean hM_pos (fun k _ ↦ hW_bdd k) hε
    simp only [Finset.card_univ, Fintype.card_fin, card_lowerTriIdx] at hbern
    refine hbern.trans_eq ?_; rw [etaD_def, bernsteinTail_def]; congr 2
    rw [Real.sq_sqrt (by positivity : 0 ≤ (ℓ : ℝ) * cF ^ 2)]; ring

/-- **Lemma 7 (`\label{lem:bounded_C_and_D}`, `D`-bound)**: Matrix Bernstein tail bound for
`empDesignD - nominalDesignD`. -/
theorem lemma7_bounded_D (hnr : 1 ≤ nr)
    (h1 : Assumption1 μ ℓ A B SigmaA' SigmaB' μ₀ X₀ ν Ubar x₀ u Abar Bbar)
    (h2 : Assumption2 μ ℓ x₀ u Abar Bbar cX cU cAbar cBbar)
    (hdev : DeviationBounds μ ℓ SigmaA' SigmaB' x₀ u Abar Bbar cμ cDeltaX cν cSigmaA' cSigmaB')
    {ε : ℝ} (hε : 0 < ε) :
    let x_emp := fun ω (k : Fin nr) t ↦ multiRolloutState A B Abar Bbar x₀ u k t ω
    μ.real {ω | ε ≤ ‖empDesignD (ℓ := ℓ) (x_emp ω) ν Ubar -
        nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ‖} ≤
      etaD n ℓ nr
        (constCF A B SigmaA' SigmaB' ℓ cX cU cAbar cBbar cμ cDeltaX cν cSigmaA' cSigmaB') ε := by
  intro x_emp
  have hEq (ω : Ω) : empDesignD (ℓ := ℓ) (x_emp ω) ν Ubar -
      nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ =
      Matrix.fromRows
        ((Matrix.of fun p (j : Fin ℓ) ↦ empReducedSecondMoment (x_emp ω) j.rev.1 p) -
          nominalBlockM1 A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ)
        (0 : Matrix (LowerTriIdx m) (Fin ℓ) ℝ) := by
    ext (p | q) j <;> simp [empDesignD_def, nominalDesignD_def, nominalBlockM1_def]
  simp_rw [hEq, l2_opNorm_fromRows_zero]
  exact secondMomentDevBlock_prob_le hnr h1 h2 hdev (fun j ↦ j.rev.1) (fun j ↦ j.rev.isLt.le) hε

/-- **Lemma 7 (`\label{eq:bound_of_M2}`, shifted block)**: Matrix Bernstein tail bound for the
shifted empirical reduced second-moment block `M₂hat - M₂`. -/
theorem lemma7_bounded_M2 (hnr : 1 ≤ nr)
    (h1 : Assumption1 μ ℓ A B SigmaA' SigmaB' μ₀ X₀ ν Ubar x₀ u Abar Bbar)
    (h2 : Assumption2 μ ℓ x₀ u Abar Bbar cX cU cAbar cBbar)
    (hdev : DeviationBounds μ ℓ SigmaA' SigmaB' x₀ u Abar Bbar cμ cDeltaX cν cSigmaA' cSigmaB')
    {ε : ℝ} (hε : 0 < ε) :
    let x_emp := fun ω (k : Fin nr) t ↦ multiRolloutState A B Abar Bbar x₀ u k t ω
    let M2hat := fun ω ↦ Matrix.of fun (p : LowerTriIdx n) (j : Fin ℓ) ↦
      empReducedSecondMoment (x_emp ω) (j.rev.1 + 1) p
    let M2 := Matrix.of fun (p : LowerTriIdx n) (j : Fin ℓ) ↦
      nominalRedSecTraj A B SigmaA' SigmaB' μ₀ X₀ ν Ubar (j.rev.1 + 1) p
    μ.real {ω | ε ≤ ‖M2hat ω - M2‖} ≤
      etaD n ℓ nr
        (constCF A B SigmaA' SigmaB' ℓ cX cU cAbar cBbar cμ cDeltaX cν cSigmaA' cSigmaB') ε :=
  secondMomentDevBlock_prob_le hnr h1 h2 hdev (fun j ↦ j.rev.1 + 1)
    (fun j ↦ Nat.succ_le_of_lt j.rev.isLt) hε

/-- **Lemma 7 (`\label{eq:bound_of_L1}`, cross block)**: Matrix Bernstein tail bound for the
empirical state-input cross-moment block `L₁hat - L₁`. -/
theorem lemma7_bounded_L1 (hnr : 1 ≤ nr)
    (h1 : Assumption1 μ ℓ A B SigmaA' SigmaB' μ₀ X₀ ν Ubar x₀ u Abar Bbar)
    (h2 : Assumption2 μ ℓ x₀ u Abar Bbar cX cU cAbar cBbar)
    (hdev : DeviationBounds μ ℓ SigmaA' SigmaB' x₀ u Abar Bbar cμ cDeltaX cν cSigmaA' cSigmaB')
    {ε : ℝ} (hε : 0 < ε) :
    let x_emp := fun ω (k : Fin nr) t ↦ multiRolloutState A B Abar Bbar x₀ u k t ω
    let L1hat := fun ω ↦ Matrix.of fun (q : Fin m × Fin n) (j : Fin ℓ) ↦
      empCrossW (x_emp ω) ν j.rev.1 q
    μ.real {ω | ε ≤ ‖L1hat ω - nominalBlockL1 A B μ₀ ν ℓ‖} ≤
      etaL n m ℓ nr (constCW A B ℓ cX cU cAbar cBbar cμ cν) ε := by
  intro x_emp L1hat
  set cW := constCW A B ℓ cX cU cAbar cBbar cμ cν
  set cN := constCN A B ℓ cX cU cAbar cBbar cμ cν
  set cM := constCM A B ℓ cX cU cAbar cBbar
  by_cases hn0 : n = 0
  · subst hn0
    rw [show {ω | ε ≤ ‖L1hat ω - nominalBlockL1 A B μ₀ ν ℓ‖} = ∅ by
      ext ω; simp [Subsingleton.elim (L1hat ω - nominalBlockL1 A B μ₀ ν ℓ) 0, not_le.mpr hε],
      measureReal_empty]
    exact etaL_nonneg 0 m ℓ nr cW ε
  by_cases hm0 : m = 0
  · subst hm0
    rw [show {ω | ε ≤ ‖L1hat ω - nominalBlockL1 A B μ₀ ν ℓ‖} = ∅ by
      ext ω; simp [Subsingleton.elim (L1hat ω - nominalBlockL1 A B μ₀ ν ℓ) 0, not_le.mpr hε],
      measureReal_empty]
    exact etaL_nonneg n 0 ℓ nr cW ε
  have : NeZero n := ⟨hn0⟩
  have : NeZero m := ⟨hm0⟩
  have h2ℓ : 2 ≤ ℓ := horizon_two_le h1.horizon_le
  let k₀ : Fin nr := ⟨0, by omega⟩
  have hnr_ne : (nr : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let W : Fin nr → Ω → Matrix (Fin m × Fin n) (Fin ℓ) ℝ := fun k ω ↦ Matrix.of fun q j ↦
    vect (outerMat (x_emp ω k j.rev.1) (ν j.rev.1)) q - nominalCrossW A B μ₀ ν j.rev.1 q
  have hEq (ω : Ω) :
      L1hat ω - nominalBlockL1 A B μ₀ ν ℓ = (nr : ℝ)⁻¹ • ∑ k : Fin nr, W k ω := by
    ext ⟨a, b⟩ j
    have havg := congrFun (empCrossW_eq_vect_outerMat (x_emp ω) ν j.rev.1) (a, b)
    simp only [L1hat, nominalBlockL1_def, W, Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply,
      Matrix.sum_apply, smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_sub] at havg ⊢
    rw [havg, inv_mul_cancel_left₀ hnr_ne]
    simp only [Matrix.vec, outerMat_apply, empMean_apply, Finset.sum_mul, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hEq]
  let φ : ((Fin (ℓ + 1) → Fin n → ℝ) × (Fin ℓ → Fin m → ℝ)) →
      Matrix (Fin m × Fin n) (Fin ℓ) ℝ := fun p ↦ Matrix.of fun q j ↦
    vect (outerMat (p.1 ⟨j.rev.1, Nat.lt_succ_of_lt j.rev.isLt⟩) (ν j.rev.1)) q -
      nominalCrossW A B μ₀ ν j.rev.1 q
  have hφ : Measurable φ := by
    change Measurable fun p : (Fin (ℓ + 1) → Fin n → ℝ) × (Fin ℓ → Fin m → ℝ) ↦
      fun (q : Fin m × Fin n) (j : Fin ℓ) ↦
        vect (outerMat (p.1 ⟨j.rev.1, Nat.lt_succ_of_lt j.rev.isLt⟩) (ν j.rev.1)) q -
          nominalCrossW A B μ₀ ν j.rev.1 q
    refine Measurable.of_eval fun ⟨a, b⟩ ↦ Measurable.of_eval fun j ↦ ?_
    have hv : Measurable fun p : (Fin (ℓ + 1) → Fin n → ℝ) × (Fin ℓ → Fin m → ℝ) ↦
        p.1 ⟨j.rev.1, Nat.lt_succ_of_lt j.rev.isLt⟩ b :=
      (measurable_pi_apply b).comp ((measurable_pi_apply _).comp measurable_fst)
    exact (hv.mul measurable_const).sub measurable_const
  have hW_ind : iIndepFun W μ := h1.iIndepFun_of_state_input (fun _ ↦ φ) (fun _ ↦ hφ)
  have hW_meas (k : Fin nr) : AEMeasurable (W k) μ := by
    rw [show W k = (φ ∘ bundleToStateInput A B ℓ) ∘ rolloutBundle x₀ u Abar Bbar ℓ k by
      funext ω; ext q j
      simp [Function.comp_def, bundleToStateInput_rolloutBundle, W, φ, x_emp]]
    exact (hφ.comp (measurable_bundleToStateInput A B ℓ)).comp_aemeasurable
      (h1.aemeasurable_bundle k)
  set M : ℝ := Real.sqrt ((ℓ : ℝ) * cW ^ 2)
  have hcν_nn : 0 ≤ cν := by
    obtain ⟨ω, hω⟩ := (hdev.inputDev_bdd k₀ 0 (by omega)).exists
    exact (eucNorm_nonneg _).trans hω
  have hW_bdd (k : Fin nr) : ∀ᵐ ω ∂μ, ‖W k ω‖ ≤ M := by
    filter_upwards [hdev.lemma1_ae h1 h2 k] with ω hω
    refine (l2_opNorm_le_frobenius (W k ω)).trans (Real.sqrt_le_sqrt ?_)
    rw [Finset.sum_comm]
    calc ∑ j : Fin ℓ, ∑ q : Fin m × Fin n, (W k ω q j) ^ 2
        ≤ ∑ _j : Fin ℓ, cW ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          have hj_lt : j.rev.1 < ℓ := j.rev.isLt
          have hν_bdd : eucNorm (ν j.rev.1) ≤ cU := by
            rw [← h1.input_mean k j.rev.1 hj_lt]
            exact eucNorm_integral_le (h2.input_bdd k j.rev.1 hj_lt)
          have hcol : (fun q ↦ W k ω q j) = vect
              (outerMat (x_emp ω k j.rev.1 - nominalMeanTraj A B μ₀ ν j.rev.1) (ν j.rev.1)) := by
            ext ⟨a, b⟩
            simp [W, nominalCrossW_def, Matrix.vec, outerMat_apply, sub_mul]
          have hcM_nn : 0 ≤ cM := (eucNorm_nonneg _).trans (hω.1 j.rev.1 hj_lt.le).1
          have heuc : eucNorm (fun q ↦ W k ω q j) ≤ cW := by
            rw [hcol, eucNorm_vec_outerMat]
            calc eucNorm (x_emp ω k j.rev.1 - nominalMeanTraj A B μ₀ ν j.rev.1) *
                    eucNorm (ν j.rev.1)
                ≤ cN * cU := mul_le_mul (hω.1 j.rev.1 hj_lt.le).2.1 hν_bdd (eucNorm_nonneg _)
                    ((eucNorm_nonneg _).trans (hω.1 j.rev.1 hj_lt.le).2.1)
              _ ≤ cN * cU + cM * cν := le_add_of_nonneg_right (mul_nonneg hcM_nn hcν_nn)
              _ = cW := (constCW_def A B ℓ cX cU cAbar cBbar cμ cν).symm
          rw [← eucNorm_sq]
          exact pow_le_pow_left₀ (eucNorm_nonneg _) heuc 2
      _ = (ℓ : ℝ) * cW ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  rcases (Real.sqrt_nonneg ((ℓ : ℝ) * cW ^ 2)).eq_or_lt with hM0 | hM_pos
  · have hall : ∀ᵐ ω ∂μ, ∀ k : Fin nr, ‖W k ω‖ ≤ 0 :=
      ae_all_iff.mpr fun k ↦ by simpa only [← hM0, M] using hW_bdd k
    have hlt_ae : ∀ᵐ ω ∂μ, ‖(nr : ℝ)⁻¹ • ∑ k : Fin nr, W k ω‖ < ε := by
      filter_upwards [hall] with ω hω
      simpa [Finset.sum_eq_zero fun k _ ↦ norm_le_zero_iff.mp (hω k)] using hε
    have hnull : μ {ω | ε ≤ ‖(nr : ℝ)⁻¹ • ∑ k : Fin nr, W k ω‖} = 0 := by
      simpa only [not_lt] using ae_iff.mp hlt_ae
    rw [Measure.real, hnull, ENNReal.toReal_zero]; exact etaL_nonneg n m ℓ nr cW ε
  · have hW_mean (k : Fin nr) (_hk : k ∈ (Finset.univ : Finset (Fin nr))) :
        ∫ ω, W k ω ∂μ = 0 := by
      have hintW : Integrable (W k) μ := integrable_of_ae_l2_opNorm_le (hW_meas k) (hW_bdd k)
      ext ⟨a, b⟩ j
      let Eabj : Matrix (Fin m × Fin n) (Fin ℓ) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
        { toFun := fun X ↦ X (a, b) j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      let Eb : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) b
      change Eabj (∫ ω, W k ω ∂μ) = 0
      rw [← Eabj.integral_comp_comm hintW]
      have hint_st := h1.integrable_state k j.rev.isLt.le
      have hW_eq : (fun ω ↦ Eabj (W k ω)) = fun ω ↦
          Eb (x_emp ω k j.rev.1) * ν j.rev.1 a -
            nominalMeanTraj A B μ₀ ν j.rev.1 b * ν j.rev.1 a := by
        funext ω
        change (W k ω) (a, b) j = _
        simp only [W, Matrix.of_apply, Matrix.vec, outerMat_apply, nominalCrossW_def]
        rfl
      rw [hW_eq, integral_sub ((Eb.integrable_comp hint_st).mul_const _) (integrable_const _),
        integral_mul_const, integral_const, probReal_univ, one_smul,
        Eb.integral_comp_comm hint_st, h1.expected_state k j.rev.isLt.le]
      exact sub_self _
    have hbern := rect_matrix_bernstein_avg hW_ind hW_meas ⟨k₀, Finset.mem_univ _⟩
      hW_mean hM_pos (fun k _ ↦ hW_bdd k) hε
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hbern
    refine hbern.trans_eq ?_; rw [etaL_def, bernsteinTail_def]; congr 2
    · rw [mul_comm m n]
    · rw [Real.sq_sqrt (by positivity : 0 ≤ (ℓ : ℝ) * cW ^ 2)]; ring

end Stage2TailSetup

end Papers.arxiv_2106_16078

end

end
