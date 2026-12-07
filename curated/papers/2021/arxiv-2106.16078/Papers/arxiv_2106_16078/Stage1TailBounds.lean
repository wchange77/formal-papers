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

public import Papers.arxiv_2106_16078.GramConcentration

/-!
# Stage-1 Nominal Design Matrix Tail Bounds (Lemmas 4–6 and Erratum 3)

This module formalizes the Stage-1 Matrix Bernstein, cross-Gram, and Gram-pseudoinverse tail
bounds of Appendix F in Yu Xing, Benjamin Gravell, Xingkang He, Karl Henrik Johansson, and Tyler
Summers, *Identification of Linear Systems with Multiplicative Noise from Multiple Trajectory Data*
(`arXiv:2106.16078v1`), under standard Lean axioms:

1. **Lemma 4 (`lem:bounded_Y_and_Z`) and Erratum 3**: finite-sample tail bounds `deltaY` for
   `empDesignY - nominalDesignY` (`lemma4_bounded_Y`) and `empDesignZ - nominalDesignZ`
   (`lemma4_bounded_Z`), the concrete `n = 1, m = 1, ℓ = 2, nr = 1` counterexample refuting the
   paper's equality `ℙ{‖Yhat - Y‖₂ ≥ ε} = ℙ{‖Zhat - Z‖₂ ≥ ε}` (`lemma4_erratum_counterexample`),
   and the repaired joint union bound `2 * deltaY` (`lemma4_bounded_Y_union_Z`).
2. **Lemma 5 (`lem:deltaYZ`)**: cross-Gram concentration `deltaYZ` (`lemma5_deltaYZ`).
3. **Lemma 6 (`lem:deltaZZ`)**: Stage-1 regressor Gram-pseudoinverse concentration `delta0`,
   `deltaM`, `deltaZZ` (`lemma6_deltaZZ`), instantiated from `gram_pinv_sub_inv_prob_le`.

## Main declarations

* `Papers.arxiv_2106_16078.deltaY`, `Papers.arxiv_2106_16078.lemma4_bounded_Y`,
  `Papers.arxiv_2106_16078.lemma4_bounded_Z`,
  `Papers.arxiv_2106_16078.lemma4_bounded_Y_union_Z`,
  `Papers.arxiv_2106_16078.lemma4_erratum_counterexample`.
* `Papers.arxiv_2106_16078.deltaYZ`, `Papers.arxiv_2106_16078.lemma5_deltaYZ`.
* `Papers.arxiv_2106_16078.delta0`, `Papers.arxiv_2106_16078.deltaM`,
  `Papers.arxiv_2106_16078.deltaZZ`, `Papers.arxiv_2106_16078.lemma6_deltaZZ`.

## Source correspondence

* Appendix F (`arxiv.tex`, lines 1984–2551): Lemma 4
  (`\label{lem:bounded_Y_and_Z}`, lines 1984–2031), Lemma 5 (`\label{lem:deltaYZ}`,
  lines 2034–2102), and Lemma 6 (`\label{lem:deltaZZ}`, lines 2105–2551).

## Formalization Notes

* In Lemma 4 (`\label{lem:bounded_Y_and_Z}`, lines 1987–1990 and 2020–2023 of `arXiv:2106.16078v1`),
  $\|\hat{Y} - Y\|_2$ and $\|\hat{Z} - Z\|_2$ shift the time window by one step and need not agree
  (`lemma4_erratum_counterexample`); the joint union bound therefore carries a factor of $2$
  (`lemma4_bounded_Y_union_Z`), which propagates into `deltaYZ` (`lemma5_deltaYZ`).
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal InnerProductSpace Kronecker Matrix MatrixOrder Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2106_16078

private theorem firstMomentStep_eq {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (μ : Fin n → ℝ) (ν : Fin m → ℝ) :
    firstMomentStep A B μ ν = A *ᵥ μ + B *ᵥ ν := rfl

private theorem firstMomentTrajectory_zero {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (μ₀ : Fin n → ℝ) (ν : ℕ → Fin m → ℝ) :
    firstMomentTrajectory A B μ₀ ν 0 = μ₀ := rfl

private theorem firstMomentTrajectory_succ {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (μ₀ : Fin n → ℝ) (ν : ℕ → Fin m → ℝ) (t : ℕ) :
    firstMomentTrajectory A B μ₀ ν (t + 1) =
      firstMomentStep A B (firstMomentTrajectory A B μ₀ ν t) (ν t) := rfl

private theorem reducedSecondMomentStep_eq {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (tildeSA : Matrix (LowerTriIdx n) (LowerTriIdx n) ℝ)
    (tildeSB : Matrix (LowerTriIdx n) (LowerTriIdx m) ℝ) (tildeX : LowerTriIdx n → ℝ)
    (tildeU : LowerTriIdx m → ℝ) (W : Fin m × Fin n → ℝ) (W' : Fin n × Fin m → ℝ) :
    reducedSecondMomentStep A B tildeSA tildeSB tildeX tildeU W W' =
      (tildeA A + tildeSA) *ᵥ tildeX + (tildeB B + tildeSB) *ᵥ tildeU +
        K_BA A B *ᵥ W + K_AB A B *ᵥ W' := rfl

private theorem reducedSecondMomentTrajectory_zero {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (tildeSA : Matrix (LowerTriIdx n) (LowerTriIdx n) ℝ)
    (tildeSB : Matrix (LowerTriIdx n) (LowerTriIdx m) ℝ) (tildeX₀ : LowerTriIdx n → ℝ)
    (tildeU : ℕ → LowerTriIdx m → ℝ) (W : ℕ → Fin m × Fin n → ℝ) (W' : ℕ → Fin n × Fin m → ℝ) :
    reducedSecondMomentTrajectory A B tildeSA tildeSB tildeX₀ tildeU W W' 0 = tildeX₀ := rfl

private theorem reducedSecondMomentTrajectory_succ {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (tildeSA : Matrix (LowerTriIdx n) (LowerTriIdx n) ℝ)
    (tildeSB : Matrix (LowerTriIdx n) (LowerTriIdx m) ℝ) (tildeX₀ : LowerTriIdx n → ℝ)
    (tildeU : ℕ → LowerTriIdx m → ℝ) (W : ℕ → Fin m × Fin n → ℝ)
    (W' : ℕ → Fin n × Fin m → ℝ) (t : ℕ) :
    reducedSecondMomentTrajectory A B tildeSA tildeSB tildeX₀ tildeU W W' (t + 1) =
      reducedSecondMomentStep A B tildeSA tildeSB
        (reducedSecondMomentTrajectory A B tildeSA tildeSB tildeX₀ tildeU W W' t)
        (tildeU t) (W t) (W' t) := rfl

private theorem systemStep_eq {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Abar : Matrix (Fin n) (Fin n) ℝ)
    (Bbar : Matrix (Fin n) (Fin m) ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    systemStep A B Abar Bbar x u = (A + Abar) *ᵥ x + (B + Bbar) *ᵥ u := rfl

/-! ### 1. Tail Function `deltaY`, Lemma 4 (`lem:bounded_Y_and_Z`), and Erratum 3 Counterexample -/

/-- Matrix Bernstein tail bound `δ_Y(ε)` for Stage-1 empirical design matrices. -/
def deltaY (n ℓ nr : ℕ) (cN ε : ℝ) : ℝ := bernsteinTail n ℓ nr cN ε

/-- Definitional unfolding of `deltaY`. -/
theorem deltaY_def (n ℓ nr : ℕ) (cN ε : ℝ) :
    deltaY n ℓ nr cN ε = bernsteinTail n ℓ nr cN ε := by rfl

/-- `deltaY` is nonnegative for all arguments. -/
theorem deltaY_nonneg (n ℓ nr : ℕ) (cN ε : ℝ) : 0 ≤ deltaY n ℓ nr cN ε :=
  bernsteinTail_nonneg n ℓ nr cN ε

/-- `deltaY n ℓ nr cN` is antitone on `[0, ∞)`. -/
theorem antitoneOn_deltaY (n ℓ nr : ℕ) (cN : ℝ) : AntitoneOn (deltaY n ℓ nr cN) (Set.Ici 0) :=
  antitoneOn_bernsteinTail n ℓ nr cN

section FiniteRolloutSetup

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n m ℓ nr : ℕ}
  {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
  {SigmaA' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ}
  {SigmaB' : Matrix (Fin n × Fin n) (Fin m × Fin m) ℝ}
  {μ₀ : Fin n → ℝ} {X₀ : Matrix (Fin n) (Fin n) ℝ} {ν : ℕ → Fin m → ℝ}
  {Ubar : ℕ → Matrix (Fin m) (Fin m) ℝ} {x₀ : Fin nr → Ω → Fin n → ℝ}
  {u : Fin nr → ℕ → Ω → Fin m → ℝ} {Abar : Fin nr → ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
  {Bbar : Fin nr → ℕ → Ω → Matrix (Fin n) (Fin m) ℝ}
  {cX cU cAbar cBbar cμ cDeltaX cν cSigmaA' cSigmaB' : ℝ}

private lemma stateDevBlock_prob_le (hnr : 1 ≤ nr)
    (h1 : Assumption1 μ ℓ A B SigmaA' SigmaB' μ₀ X₀ ν Ubar x₀ u Abar Bbar)
    (h2 : Assumption2 μ ℓ x₀ u Abar Bbar cX cU cAbar cBbar)
    (hdev : DeviationBounds μ ℓ SigmaA' SigmaB' x₀ u Abar Bbar cμ cDeltaX cν cSigmaA' cSigmaB')
    (τ : Fin ℓ → ℕ) (hτ : ∀ j : Fin ℓ, τ j ≤ ℓ) {ε : ℝ} (hε : 0 < ε) :
    let W : Fin nr → Ω → Matrix (Fin n) (Fin ℓ) ℝ := fun k ω ↦ Matrix.of fun i j ↦
      multiRolloutState A B Abar Bbar x₀ u k (τ j) ω i - nominalMeanTraj A B μ₀ ν (τ j) i
    μ.real {ω | ε ≤ ‖(nr : ℝ)⁻¹ • ∑ k : Fin nr, W k ω‖} ≤
      deltaY n ℓ nr (constCN A B ℓ cX cU cAbar cBbar cμ cν) ε := by
  intro W
  set cN := constCN A B ℓ cX cU cAbar cBbar cμ cν
  let φ : ((Fin (ℓ + 1) → Fin n → ℝ) × (Fin ℓ → Fin m → ℝ)) → Matrix (Fin n) (Fin ℓ) ℝ :=
    fun p ↦ Matrix.of fun i j ↦
      p.1 (⟨τ j, Nat.lt_succ_of_le (hτ j)⟩ : Fin (ℓ + 1)) i - nominalMeanTraj A B μ₀ ν (τ j) i
  have hφ : Measurable φ := by
    change Measurable fun p : (Fin (ℓ + 1) → Fin n → ℝ) × (Fin ℓ → Fin m → ℝ) ↦
      fun (i : Fin n) (j : Fin ℓ) ↦
        p.1 (⟨τ j, Nat.lt_succ_of_le (hτ j)⟩ : Fin (ℓ + 1)) i - nominalMeanTraj A B μ₀ ν (τ j) i
    refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
    have hfst : Measurable fun p : (Fin (ℓ + 1) → Fin n → ℝ) × (Fin ℓ → Fin m → ℝ) ↦
        p.1 (⟨τ j, Nat.lt_succ_of_le (hτ j)⟩ : Fin (ℓ + 1)) :=
      (measurable_pi_apply (⟨τ j, Nat.lt_succ_of_le (hτ j)⟩ : Fin (ℓ + 1))).comp measurable_fst
    exact ((measurable_pi_apply i).comp hfst).sub measurable_const
  have hW_ind : iIndepFun W μ := h1.iIndepFun_of_state_input (fun _ ↦ φ) (fun _ ↦ hφ)
  have hW_meas (k : Fin nr) : AEMeasurable (W k) μ := by
    rw [show W k = (φ ∘ bundleToStateInput A B ℓ) ∘ rolloutBundle x₀ u Abar Bbar ℓ k by
      funext ω; simp [Function.comp_def, bundleToStateInput_rolloutBundle, W, φ]]
    exact (hφ.comp (measurable_bundleToStateInput A B ℓ)).comp_aemeasurable
      (h1.aemeasurable_bundle k)
  set M : ℝ := Real.sqrt ((ℓ : ℝ) * cN ^ 2)
  have hW_bdd (k : Fin nr) : ∀ᵐ ω ∂μ, ‖W k ω‖ ≤ M := by
    filter_upwards [hdev.lemma1_ae h1 h2 k] with ω hω
    refine (l2_opNorm_le_frobenius (W k ω)).trans (Real.sqrt_le_sqrt ?_)
    rw [Finset.sum_comm]
    calc ∑ j : Fin ℓ, ∑ i : Fin n, (W k ω i j) ^ 2
        ≤ ∑ _j : Fin ℓ, cN ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            rw [← eucNorm_sq]
            exact pow_le_pow_left₀ (eucNorm_nonneg _) (hω.1 (τ j) (hτ j)).2.1 2
      _ = (ℓ : ℝ) * cN ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  rcases (Real.sqrt_nonneg ((ℓ : ℝ) * cN ^ 2)).eq_or_lt with hM0 | hM_pos
  · have hall : ∀ᵐ ω ∂μ, ∀ k : Fin nr, ‖W k ω‖ ≤ 0 :=
      ae_all_iff.mpr fun k ↦ by simpa only [← hM0, M] using hW_bdd k
    have hlt_ae : ∀ᵐ ω ∂μ, ‖(nr : ℝ)⁻¹ • ∑ k : Fin nr, W k ω‖ < ε := by
      filter_upwards [hall] with ω hω
      simpa [Finset.sum_eq_zero fun k _ ↦ norm_le_zero_iff.mp (hω k)] using hε
    have hnull : μ {ω | ε ≤ ‖(nr : ℝ)⁻¹ • ∑ k : Fin nr, W k ω‖} = 0 := by
      simpa only [not_lt] using ae_iff.mp hlt_ae
    rw [Measure.real, hnull, ENNReal.toReal_zero]; exact deltaY_nonneg _ _ _ _ _
  · have hW_mean (k : Fin nr) (_hk : k ∈ (Finset.univ : Finset (Fin nr))) :
        ∫ ω, W k ω ∂μ = 0 := by
      have hintW : Integrable (W k) μ := integrable_of_ae_l2_opNorm_le (hW_meas k) (hW_bdd k)
      ext i j
      let Eij : Matrix (Fin n) (Fin ℓ) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
        { toFun := fun X ↦ X i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      let Ei : (Fin n → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ v i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      change Eij (∫ ω, W k ω ∂μ) = 0
      rw [← Eij.integral_comp_comm hintW]
      have hint_st := h1.integrable_state k (hτ j)
      change ∫ ω, (Ei (multiRolloutState A B Abar Bbar x₀ u k (τ j) ω) -
        nominalMeanTraj A B μ₀ ν (τ j) i) ∂μ = 0
      rw [integral_sub (Ei.integrable_comp hint_st) (integrable_const _), integral_const,
        probReal_univ, one_smul, Ei.integral_comp_comm hint_st, h1.expected_state k (hτ j)]
      exact sub_self _
    have hbern := rect_matrix_bernstein_avg hW_ind hW_meas ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      hW_mean hM_pos (fun k _ ↦ hW_bdd k) hε
    simp only [Finset.card_univ, Fintype.card_fin] at hbern
    refine hbern.trans_eq ?_; rw [deltaY_def, bernsteinTail_def]; congr 2
    rw [Real.sq_sqrt (by positivity : 0 ≤ (ℓ : ℝ) * cN ^ 2)]; ring

/-- **Lemma 4 (`\label{lem:bounded_Y_and_Z}`, `Y`-bound)**: finite-sample Matrix Bernstein tail
bound for the empirical Stage-1 target matrix `empDesignY`. -/
theorem lemma4_bounded_Y (hnr : 1 ≤ nr)
    (h1 : Assumption1 μ ℓ A B SigmaA' SigmaB' μ₀ X₀ ν Ubar x₀ u Abar Bbar)
    (h2 : Assumption2 μ ℓ x₀ u Abar Bbar cX cU cAbar cBbar)
    (hdev : DeviationBounds μ ℓ SigmaA' SigmaB' x₀ u Abar Bbar cμ cDeltaX cν cSigmaA' cSigmaB')
    {ε : ℝ} (hε : 0 < ε) :
    let x_emp := fun ω (k : Fin nr) t ↦ multiRolloutState A B Abar Bbar x₀ u k t ω
    μ.real {ω | ε ≤ ‖empDesignY (ℓ := ℓ) (x_emp ω) - nominalDesignY A B μ₀ ν ℓ‖} ≤
      deltaY n ℓ nr (constCN A B ℓ cX cU cAbar cBbar cμ cν) ε := by
  intro x_emp
  have hnr_ne : (nr : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hEq (ω : Ω) : empDesignY (ℓ := ℓ) (x_emp ω) - nominalDesignY A B μ₀ ν ℓ =
      (nr : ℝ)⁻¹ • ∑ k : Fin nr, Matrix.of fun (i : Fin n) (j : Fin ℓ) ↦
        multiRolloutState A B Abar Bbar x₀ u k (j.rev.1 + 1) ω i -
          nominalMeanTraj A B μ₀ ν (j.rev.1 + 1) i := by
    ext i j
    simp only [empDesignY_def, nominalDesignY_def, Matrix.sub_apply, designY_apply, empMean_apply,
      Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub]
    rw [inv_mul_cancel_left₀ hnr_ne]
  simp_rw [hEq]
  exact stateDevBlock_prob_le hnr h1 h2 hdev (fun j ↦ j.rev.1 + 1)
    (fun j ↦ Nat.succ_le_of_lt j.rev.isLt) hε

/-- **Lemma 4 (`\label{lem:bounded_Y_and_Z}`, `Z`-bound)**: finite-sample Matrix Bernstein tail
bound for the empirical Stage-1 regressor matrix `empDesignZ`. -/
theorem lemma4_bounded_Z (hnr : 1 ≤ nr)
    (h1 : Assumption1 μ ℓ A B SigmaA' SigmaB' μ₀ X₀ ν Ubar x₀ u Abar Bbar)
    (h2 : Assumption2 μ ℓ x₀ u Abar Bbar cX cU cAbar cBbar)
    (hdev : DeviationBounds μ ℓ SigmaA' SigmaB' x₀ u Abar Bbar cμ cDeltaX cν cSigmaA' cSigmaB')
    {ε : ℝ} (hε : 0 < ε) :
    let x_emp := fun ω (k : Fin nr) t ↦ multiRolloutState A B Abar Bbar x₀ u k t ω
    μ.real {ω | ε ≤ ‖empDesignZ (ℓ := ℓ) (x_emp ω) ν - nominalDesignZ A B μ₀ ν ℓ‖} ≤
      deltaY n ℓ nr (constCN A B ℓ cX cU cAbar cBbar cμ cν) ε := by
  intro x_emp
  have hnr_ne : (nr : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hEq (ω : Ω) : empDesignZ (ℓ := ℓ) (x_emp ω) ν - nominalDesignZ A B μ₀ ν ℓ =
      Matrix.fromRows ((nr : ℝ)⁻¹ • ∑ k : Fin nr, Matrix.of fun (i : Fin n) (j : Fin ℓ) ↦
        multiRolloutState A B Abar Bbar x₀ u k j.rev.1 ω i - nominalMeanTraj A B μ₀ ν j.rev.1 i)
        (0 : Matrix (Fin m) (Fin ℓ) ℝ) := by
    ext (i | i) j
    · simp only [empDesignZ_def, nominalDesignZ_def, Matrix.sub_apply, designZ_inl_apply,
        empMean_apply, Matrix.fromRows_apply_inl, Matrix.smul_apply, Matrix.sum_apply,
        Matrix.of_apply, smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_sub]
      rw [inv_mul_cancel_left₀ hnr_ne]
    · simp [empDesignZ_def, nominalDesignZ_def]
  simp_rw [hEq, l2_opNorm_fromRows_zero]
  exact stateDevBlock_prob_le hnr h1 h2 hdev (fun j ↦ j.rev.1) (fun j ↦ j.rev.isLt.le) hε

/-- **Lemma 4 (`\label{lem:bounded_Y_and_Z}`, repaired joint union bound)**: joint tail probability
bound for `empDesignY - nominalDesignY` and `empDesignZ - nominalDesignZ`. -/
theorem lemma4_bounded_Y_union_Z (hnr : 1 ≤ nr)
    (h1 : Assumption1 μ ℓ A B SigmaA' SigmaB' μ₀ X₀ ν Ubar x₀ u Abar Bbar)
    (h2 : Assumption2 μ ℓ x₀ u Abar Bbar cX cU cAbar cBbar)
    (hdev : DeviationBounds μ ℓ SigmaA' SigmaB' x₀ u Abar Bbar cμ cDeltaX cν cSigmaA' cSigmaB')
    {ε : ℝ} (hε : 0 < ε) :
    let x_emp := fun ω (k : Fin nr) t ↦ multiRolloutState A B Abar Bbar x₀ u k t ω
    μ.real ({ω | ε ≤ ‖empDesignY (ℓ := ℓ) (x_emp ω) - nominalDesignY A B μ₀ ν ℓ‖} ∪
        {ω | ε ≤ ‖empDesignZ (ℓ := ℓ) (x_emp ω) ν - nominalDesignZ A B μ₀ ν ℓ‖}) ≤
      2 * deltaY n ℓ nr (constCN A B ℓ cX cU cAbar cBbar cμ cν) ε := by
  intro x_emp
  refine (measureReal_union_le _ _).trans ?_
  linarith [lemma4_bounded_Y hnr h1 h2 hdev hε, lemma4_bounded_Z hnr h1 h2 hdev hε]

end FiniteRolloutSetup

section Erratum3Counterexample

private def erratum3MuBool : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count

private instance instIsProbabilityMeasureErratum3MuBool : IsProbabilityMeasure erratum3MuBool where
  measure_univ := by
    simp only [erratum3MuBool, smul_apply, smul_eq_mul, Measure.count_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_bool, Nat.cast_ofNat]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private def erratum3Mu : Measure (Bool × Bool) := erratum3MuBool.prod erratum3MuBool

private instance instIsProbabilityMeasureErratum3Mu : IsProbabilityMeasure erratum3Mu := by
  unfold erratum3Mu; infer_instance

private lemma erratum3Mu_singleton (ω : Bool × Bool) : erratum3Mu {ω} = (4 : ℝ≥0∞)⁻¹ := by
  rcases ω with ⟨b₁, b₂⟩
  rw [show ({(b₁, b₂)} : Set (Bool × Bool)) = ({b₁} : Set Bool) ×ˢ ({b₂} : Set Bool) by
      ext ⟨x, y⟩; simp [Prod.ext_iff], erratum3Mu, Measure.prod_prod]
  simp only [erratum3MuBool, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one,
    ← ENNReal.mul_inv (Or.inl (by norm_num : (2 : ℝ≥0∞) ≠ 0))
      (Or.inl (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))]
  norm_num

private lemma integral_erratum3Mu {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool × Bool → E) : ∫ ω, f ω ∂erratum3Mu =
      (1 / 4 : ℝ) • (f (true, true) + f (true, false) + f (false, true) + f (false, false)) := by
  rw [integral_fintype (f := f) Integrable.of_finite]
  have hreal (ω : Bool × Bool) : erratum3Mu.real {ω} = 1 / 4 := by
    rw [Measure.real, erratum3Mu_singleton, ENNReal.toReal_inv]; norm_num
  simp_rw [hreal]; rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [smul_add, add_assoc]

private lemma iIndepFun_fin_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {β : Fin 1 → Type*} [∀ i, MeasurableSpace (β i)]
    (f : (i : Fin 1) → Ω → β i) : iIndepFun f μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro s _ _
  rcases Finset.subset_singleton_iff.mp
      (fun i _ ↦ Finset.mem_singleton.mpr (Subsingleton.elim i 0) : s ⊆ {0}) with rfl | rfl <;>
    simp

private lemma iIndepFun_of_fst_snd_const {J : Type*} {β : J → Type*} [∀ j, MeasurableSpace (β j)]
    (f : (j : J) → Bool × Bool → β j) {j₁ j₂ : J} (hne : j₁ ≠ j₂)
    {g₁ : Bool → β j₁} (hg₁ : f j₁ = g₁ ∘ Prod.fst) {g₂ : Bool → β j₂} (hg₂ : f j₂ = g₂ ∘ Prod.snd)
    (hconst : ∀ j, j ≠ j₁ → j ≠ j₂ → ∃ c, f j = Function.const (Bool × Bool) c) :
    iIndepFun f erratum3Mu := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro s sets _
  by_cases hempty : ∃ j ∈ s, j ≠ j₁ ∧ j ≠ j₂ ∧ f j ⁻¹' sets j = ∅
  · obtain ⟨j, hj, _, _, h0⟩ := hempty
    have hsub : (⋂ i ∈ s, f i ⁻¹' sets i) ⊆ ∅ :=
      (Set.biInter_subset_of_mem (t := fun i ↦ f i ⁻¹' sets i) hj).trans h0.subset
    rw [Set.subset_empty_iff.mp hsub, measure_empty, eq_comm]
    exact Finset.prod_eq_zero hj (by simp [h0])
  · push Not at hempty
    have huniv (j : J) (hj : j ∈ s) (h1 : j ≠ j₁) (h2 : j ≠ j₂) : f j ⁻¹' sets j = Set.univ := by
      obtain ⟨c, hc⟩ := hconst j h1 h2; obtain ⟨ω₀, hω₀⟩ := hempty j hj h1 h2
      have hmem : c ∈ sets j := by simpa [hc] using hω₀
      ext ω; simp [hc, hmem]
    let A₁ : Set Bool := if j₁ ∈ s then g₁ ⁻¹' sets j₁ else Set.univ
    let A₂ : Set Bool := if j₂ ∈ s then g₂ ⁻¹' sets j₂ else Set.univ
    have hinter : (⋂ i ∈ s, f i ⁻¹' sets i) = A₁ ×ˢ A₂ := by
      ext ⟨b₁, b₂⟩; simp only [Set.mem_iInter, Set.mem_prod, A₁, A₂]
      refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hb₁, hb₂⟩ i hi ↦ ?_⟩
      · split_ifs with h1; · exact by simpa [hg₁] using h j₁ h1
        · trivial
      · split_ifs with h2; · exact by simpa [hg₂] using h j₂ h2
        · trivial
      · by_cases e1 : i = j₁; · subst e1; simpa [hg₁, hi] using hb₁
        · by_cases e2 : i = j₂; · subst e2; simpa [hg₂, hi] using hb₂
          · rw [huniv i hi e1 e2]; trivial
    have hp1 : erratum3MuBool A₁ = if j₁ ∈ s then erratum3Mu (f j₁ ⁻¹' sets j₁) else 1 := by
      split_ifs with h1
      · rw [show f j₁ ⁻¹' sets j₁ = A₁ ×ˢ Set.univ by ext ⟨_, _⟩; simp [A₁, h1, hg₁],
          erratum3Mu, Measure.prod_prod, measure_univ, mul_one]
      · rw [show A₁ = Set.univ by simp [A₁, h1], measure_univ]
    have hp2 : erratum3MuBool A₂ = if j₂ ∈ s then erratum3Mu (f j₂ ⁻¹' sets j₂) else 1 := by
      split_ifs with h2
      · rw [show f j₂ ⁻¹' sets j₂ = Set.univ ×ˢ A₂ by ext ⟨_, _⟩; simp [A₂, h2, hg₂],
          erratum3Mu, Measure.prod_prod, measure_univ, one_mul]
      · rw [show A₂ = Set.univ by simp [A₂, h2], measure_univ]
    have hprod : (∏ i ∈ s, erratum3Mu (f i ⁻¹' sets i)) =
        (∏ i ∈ ({j₁, j₂} : Finset J), if i ∈ s then erratum3Mu (f i ⁻¹' sets i) else 1) := by
      rw [← Finset.prod_filter]
      refine (Finset.prod_subset (fun i hi ↦ (Finset.mem_filter.mp hi).2) ?_).symm
      intro i his hnot
      have hne12 : ¬ (i = j₁ ∨ i = j₂) := fun hp ↦
        hnot (Finset.mem_filter.mpr ⟨by simpa using hp, his⟩)
      push Not at hne12; simp [huniv i his hne12.1 hne12.2]
    rw [hinter, show erratum3Mu (A₁ ×ˢ A₂) = erratum3MuBool A₁ * erratum3MuBool A₂ from
      Measure.prod_prod A₁ A₂, hp1, hp2, hprod, Finset.prod_pair hne]

private lemma l2_opNorm_fin_one_fin_two (M : Matrix (Fin 1) (Fin 2) ℝ) :
    ‖M‖ = Real.sqrt ((M 0 0) ^ 2 + (M 0 1) ^ 2) := by
  set c : ℝ := (M 0 0) ^ 2 + (M 0 1) ^ 2
  have hc : 0 ≤ c := by positivity
  have hgram : M * Mᵀ = c • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Fin.sum_univ_two, c, sq]
  have hone : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
    rw [← Matrix.PosDef.one.posSemidef.lambdaMax_eq_norm, Matrix.lambdaMax_one]
  have hsq : ‖M‖ ^ 2 = c := by
    rw [← l2_opNorm_mul_transpose_self M, hgram, norm_smul, Real.norm_of_nonneg hc, hone, mul_one]
  exact (sq_eq_sq₀ (norm_nonneg M) (Real.sqrt_nonneg c)).mp (by rw [hsq, Real.sq_sqrt hc])

/-- **Erratum 3 counterexample**: there exists a probability model
with `n = 1`, `m = 1`, `ℓ = 2`, `nr = 1` satisfying `Assumption1` and `Assumption2` in which
`‖empDesignY - nominalDesignY‖ = √2` while `‖empDesignZ - nominalDesignZ‖ = 1` everywhere, so at
`ε = 5 / 4` the tail probabilities are `1` and `0` respectively, refuting the claimed equality
`ℙ{‖Yhat - Y‖₂ ≥ ε} = ℙ{‖Zhat - Z‖₂ ≥ ε}`. -/
theorem lemma4_erratum_counterexample :
    ∃ (μ : Measure (Bool × Bool)) (A B : Matrix (Fin 1) (Fin 1) ℝ)
      (SigmaA' SigmaB' : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ)
      (μ₀ : Fin 1 → ℝ) (X₀ : Matrix (Fin 1) (Fin 1) ℝ)
      (ν : ℕ → Fin 1 → ℝ) (Ubar : ℕ → Matrix (Fin 1) (Fin 1) ℝ)
      (x₀ : Fin 1 → Bool × Bool → Fin 1 → ℝ) (u : Fin 1 → ℕ → Bool × Bool → Fin 1 → ℝ)
      (Abar Bbar : Fin 1 → ℕ → Bool × Bool → Matrix (Fin 1) (Fin 1) ℝ),
      IsProbabilityMeasure μ ∧
      Assumption1 μ 2 A B SigmaA' SigmaB' μ₀ X₀ ν Ubar x₀ u Abar Bbar ∧
      Assumption2 μ 2 x₀ u Abar Bbar 1 (Real.sqrt 2) 0 0 ∧
      (let x_emp := fun ω (k : Fin 1) t ↦ multiRolloutState A B Abar Bbar x₀ u k t ω
       (∀ ω, ‖empDesignY (ℓ := 2) (x_emp ω) - nominalDesignY A B μ₀ ν 2‖ = Real.sqrt 2 ∧
         ‖empDesignZ (ℓ := 2) (x_emp ω) ν - nominalDesignZ A B μ₀ ν 2‖ = 1) ∧
       μ.real {ω | (5 / 4 : ℝ) ≤
         ‖empDesignY (ℓ := 2) (x_emp ω) - nominalDesignY A B μ₀ ν 2‖} = 1 ∧
       μ.real {ω | (5 / 4 : ℝ) ≤
         ‖empDesignZ (ℓ := 2) (x_emp ω) ν - nominalDesignZ A B μ₀ ν 2‖} = 0) := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 0; let B : Matrix (Fin 1) (Fin 1) ℝ := 1
  let SigmaA' : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ := 0
  let SigmaB' : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ := 0
  let μ₀ : Fin 1 → ℝ := 0; let X₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let ν : ℕ → Fin 1 → ℝ | 0 => fun _ ↦ 1 | _ + 1 => 0
  let Ubar : ℕ → Matrix (Fin 1) (Fin 1) ℝ | 0 => 0 | 1 => Matrix.of fun _ _ ↦ 2 | _ + 2 => 0
  let x₀ : Fin 1 → Bool × Bool → Fin 1 → ℝ := fun _ ω _ ↦ if ω.1 then 1 else -1
  let u : Fin 1 → ℕ → Bool × Bool → Fin 1 → ℝ
    | _, 0, _ => fun _ ↦ 1 | _, 1, ω => fun _ ↦ if ω.2 then Real.sqrt 2 else -Real.sqrt 2
    | _, _ + 2, _ => 0
  let Abar : Fin 1 → ℕ → Bool × Bool → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ _ ↦ 0
  let Bbar : Fin 1 → ℕ → Bool × Bool → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ _ ↦ 0
  refine ⟨erratum3Mu, A, B, SigmaA', SigmaB', μ₀, X₀, ν, Ubar, x₀, u, Abar, Bbar,
    inferInstance, ?_, ?_, ?_⟩
  · refine
      { horizon_le := by decide
        init_ident := fun k₁ k₂ ↦ by
          rw [Subsingleton.elim k₁ k₂]; exact IdentDistrib.refl Integrable.of_finite.aemeasurable
        init_integrable := fun _ ↦ Integrable.of_finite
        init_outer_integrable := fun _ ↦ Integrable.of_finite
        init_mean := fun _ ↦ by rw [integral_erratum3Mu]; ext i; fin_cases i; norm_num [x₀, μ₀]
        init_secondMoment := fun _ ↦ by
          rw [integral_erratum3Mu]; ext i j; fin_cases i; fin_cases j
          simp only [Matrix.smul_apply, Matrix.add_apply, outerMat_apply, x₀, X₀, smul_eq_mul,
            ↓reduceIte, Matrix.one_apply_eq]
          norm_num
        noiseA_ident := fun _ _ _ _ _ _ ↦ IdentDistrib.refl aemeasurable_const
        noiseB_ident := fun _ _ _ _ _ _ ↦ IdentDistrib.refl aemeasurable_const
        noiseA_integrable := fun _ _ _ ↦ Integrable.of_finite
        noiseB_integrable := fun _ _ _ ↦ Integrable.of_finite
        noiseA_kron_integrable := fun _ _ _ ↦ Integrable.of_finite
        noiseB_kron_integrable := fun _ _ _ ↦ Integrable.of_finite
        noiseA_mean_zero := fun _ _ _ ↦ by simp [Abar]
        noiseB_mean_zero := fun _ _ _ ↦ by simp [Bbar]
        noiseA_secondMoment := fun _ _ _ ↦ by simp [Abar, SigmaA']
        noiseB_secondMoment := fun _ _ _ ↦ by simp [Bbar, SigmaB']
        input_ident := fun t _ k₁ k₂ ↦ by
          rw [Subsingleton.elim k₁ k₂]; exact IdentDistrib.refl Integrable.of_finite.aemeasurable
        input_integrable := fun _ _ _ ↦ Integrable.of_finite
        input_outer_integrable := fun _ _ _ ↦ Integrable.of_finite
        input_mean := fun _ t ht ↦ by
          rw [integral_erratum3Mu]; ext i; fin_cases i
          interval_cases t
          · simp [u, ν]; norm_num
          · simp [u, ν]
        input_secondMoment := fun _ t ht ↦ by
          rw [integral_erratum3Mu]; ext i j; fin_cases i; fin_cases j
          interval_cases t <;> simp only [Matrix.smul_apply, Matrix.add_apply, outerMat_apply,
            u, ν, Ubar, Matrix.of_apply, smul_eq_mul, ↓reduceIte] <;> norm_num
        rollouts_indep := iIndepFun_fin_one _
        within_rollout_indep := fun k ↦ by
          refine iIndepFun_of_fst_snd_const (rolloutPrimFamily x₀ u Abar Bbar 2 k)
            (j₁ := (Sum.inl () : RolloutPrimIdx 2))
            (j₂ := (Sum.inr (Sum.inl (⟨1, by decide⟩ : Fin 2)) : RolloutPrimIdx 2)) (by decide)
            (g₁ := fun b _ ↦ if b then (1 : ℝ) else -1)
            (by funext ω; exact rolloutPrimFamily_inl x₀ u Abar Bbar 2 k ω)
            (g₂ := fun b _ ↦ if b then Real.sqrt 2 else -Real.sqrt 2)
            (by funext ω; exact rolloutPrimFamily_input x₀ u Abar Bbar 2 k ⟨1, by decide⟩ ω)
            fun j hj1 hj2 ↦ ?_
          rcases j with ⟨⟩ | (s | s | s)
          · exact (hj1 rfl).elim
          · fin_cases s
            · exact ⟨fun _ ↦ 1, by
                funext ω; exact rolloutPrimFamily_input x₀ u Abar Bbar 2 k ⟨0, by decide⟩ ω⟩
            · exact (hj2 rfl).elim
          · exact ⟨(0 : Matrix (Fin 1) (Fin 1) ℝ), by
              funext ω; exact rolloutPrimFamily_noiseA x₀ u Abar Bbar 2 k s ω⟩
          · exact ⟨(0 : Matrix (Fin 1) (Fin 1) ℝ), by
              funext ω; exact rolloutPrimFamily_noiseB x₀ u Abar Bbar 2 k s ω⟩
        isUnit_ZZT := by
          have hμ0 : firstMomentTrajectory A B μ₀ ν 0 = 0 :=
            firstMomentTrajectory_zero A B μ₀ ν
          have hμ1 : firstMomentTrajectory A B μ₀ ν 1 = fun _ ↦ 1 := by
            rw [firstMomentTrajectory_succ, firstMomentStep_eq, hμ0]
            ext i; fin_cases i; simp [A, B, ν]
          rw [show nominalDesignZ A B μ₀ ν 2 * (nominalDesignZ A B μ₀ ν 2)ᵀ = 1 by
            ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
              simp [nominalDesignZ_def, Matrix.mul_apply, Fin.sum_univ_two, Fin.rev,
                hμ0, hμ1, ν]]
          exact isUnit_one
        isUnit_DDT := by
          set D := nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar 2
          let p₀ : LowerTriIdx 1 := ⟨(0, 0), le_rfl⟩
          have hp (p : LowerTriIdx 1) : p = p₀ := by
            rcases p with ⟨⟨i, j⟩, _⟩; fin_cases i; fin_cases j; rfl
          have hunivL : (Finset.univ : Finset (LowerTriIdx 1)) = {p₀} := by ext p; simp [hp p]
          have hX0 : nominalRedSecTraj A B SigmaA' SigmaB' μ₀ X₀ ν Ubar 0 p₀ = 1 := by
            rw [nominalRedSecTraj_def, reducedSecondMomentTrajectory_zero, P1_mulVec_vec,
              svect_apply]
            simp [X₀, p₀]
          have hU0 : inputReducedSecondMoment ν Ubar 0 p₀ = 1 := by
            rw [inputReducedSecondMoment_def, P2_def, P1_mulVec_vec, svect_apply]
            simp [Ubar, ν, outerMat_apply, p₀]
          have hU1 : inputReducedSecondMoment ν Ubar 1 p₀ = 2 := by
            rw [inputReducedSecondMoment_def, P2_def, P1_mulVec_vec, svect_apply]
            simp [Ubar, ν, outerMat_apply, p₀]
          have hB1 : tildeB B p₀ p₀ = 1 := by
            rw [tildeB_def, Q2_def]
            simp [B, Matrix.mul_apply, Fintype.sum_prod_type, P1_apply, Q1_apply, p₀]
          have hX1 : nominalRedSecTraj A B SigmaA' SigmaB' μ₀ X₀ ν Ubar 1 p₀ = 1 := by
            have htA : tildeA A = 0 := by rw [tildeA_def]; simp [A]
            have htSA : tildeSigmaA' SigmaA' = 0 := by rw [tildeSigmaA'_def]; simp [SigmaA']
            have htSB : tildeSigmaB' SigmaB' = 0 := by rw [tildeSigmaB'_def]; simp [SigmaB']
            have hKBA : K_BA A B = 0 := by rw [K_BA_def]; simp [A]
            have hKAB : K_AB A B = 0 := by rw [K_AB_def]; simp [A]
            rw [nominalRedSecTraj_def, reducedSecondMomentTrajectory_succ,
              reducedSecondMomentStep_eq, htA, htSA, htSB, hKBA, hKAB]
            simp only [add_zero, zero_mulVec, zero_add, mulVec, dotProduct, hunivL,
              Finset.sum_singleton, hB1, hU0, mul_one, Pi.add_apply, Pi.zero_apply, add_zero]
          let Minv : Matrix (LowerTriIdx 1 ⊕ LowerTriIdx 1) (LowerTriIdx 1 ⊕ LowerTriIdx 1) ℝ :=
            Matrix.of fun r c ↦ match r, c with
              | Sum.inl _, Sum.inl _ => 5 | Sum.inl _, Sum.inr _ => -3
              | Sum.inr _, Sum.inl _ => -3 | Sum.inr _, Sum.inr _ => 2
          refine isUnit_iff_exists.mpr ⟨Minv, ?_, ?_⟩ <;>
            (ext (i | i) (j | j) <;> rw [hp i, hp j] <;>
              simp [Matrix.mul_apply, Fintype.sum_sum_type, hunivL, Minv, Fin.sum_univ_two,
                D, nominalDesignD_def, hX1, hX0, hU1, hU0] <;> norm_num) }
  · refine
      { init_bdd := fun _ ↦ Filter.Eventually.of_forall fun ω ↦ by
          have hsq : eucNorm (x₀ 0 ω) ^ 2 = 1 := by rw [eucNorm_sq]; cases ω.1 <;> simp [x₀]
          nlinarith [eucNorm_nonneg (x₀ 0 ω)]
        input_bdd := fun _ t ht ↦ Filter.Eventually.of_forall fun ω ↦ by
          interval_cases t
          · have hsq : eucNorm (u 0 0 ω) ^ 2 = 1 := by rw [eucNorm_sq]; simp [u]
            exact (by nlinarith [eucNorm_nonneg (u 0 0 ω)] : eucNorm (u 0 0 ω) ≤ 1).trans
              (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num))
          · have hsq : eucNorm (u 0 1 ω) ^ 2 = 2 := by rw [eucNorm_sq]; cases ω.2 <;> simp [u]
            nlinarith [eucNorm_nonneg (u 0 1 ω), Real.sqrt_nonneg 2,
              Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        noiseA_bdd := fun _ _ _ ↦ Filter.Eventually.of_forall fun _ ↦ by simp [Abar]
        noiseB_bdd := fun _ _ _ ↦ Filter.Eventually.of_forall fun _ ↦ by simp [Bbar] }
  · dsimp only
    set x_emp := fun ω (k : Fin 1) t ↦ multiRolloutState A B Abar Bbar x₀ u k t ω
    have hnorms (ω : Bool × Bool) :
        ‖empDesignY (ℓ := 2) (x_emp ω) - nominalDesignY A B μ₀ ν 2‖ = Real.sqrt 2 ∧
          ‖empDesignZ (ℓ := 2) (x_emp ω) ν - nominalDesignZ A B μ₀ ν 2‖ = 1 := by
      have hx0 : x_emp ω 0 0 = x₀ 0 ω := by
        change rolloutState A B (Abar 0) (Bbar 0) (x₀ 0) (u 0) 0 ω = _
        rw [rolloutState_def, rolloutTrajectory_zero]
      have hx1 : x_emp ω 0 1 = fun _ ↦ 1 := by
        change rolloutState A B (Abar 0) (Bbar 0) (x₀ 0) (u 0) 1 ω = _
        rw [rolloutState_def, rolloutTrajectory_succ, rolloutTrajectory_zero, systemStep_eq]
        ext i; fin_cases i; simp [A, B, Abar, Bbar, u]
      have hx2 : x_emp ω 0 2 = fun _ ↦ if ω.2 then Real.sqrt 2 else -Real.sqrt 2 := by
        change rolloutState A B (Abar 0) (Bbar 0) (x₀ 0) (u 0) 2 ω = _
        rw [rolloutState_def, rolloutTrajectory_succ, systemStep_eq]
        ext i; fin_cases i; simp [A, B, Abar, Bbar, u]
      have hμ0 : nominalMeanTraj A B μ₀ ν 0 = 0 := firstMomentTrajectory_zero A B μ₀ ν
      have hμ1 : nominalMeanTraj A B μ₀ ν 1 = fun _ ↦ 1 := by
        change firstMomentTrajectory A B μ₀ ν 1 = _
        rw [firstMomentTrajectory_succ, firstMomentStep_eq, firstMomentTrajectory_zero]
        ext i; fin_cases i; simp [A, B, μ₀, ν]
      have hμ2 : nominalMeanTraj A B μ₀ ν 2 = 0 := by
        change firstMomentTrajectory A B μ₀ ν 2 = _
        rw [firstMomentTrajectory_succ, firstMomentStep_eq]
        ext i; fin_cases i; simp [A, B, ν]
      refine ⟨?_, ?_⟩
      · rw [l2_opNorm_fin_one_fin_two,
          show (empDesignY (ℓ := 2) (x_emp ω) - nominalDesignY A B μ₀ ν 2) 0 0 =
            if ω.2 then Real.sqrt 2 else -Real.sqrt 2 by
              simp [empDesignY_def, nominalDesignY_def, hx2, hμ2],
          show (empDesignY (ℓ := 2) (x_emp ω) - nominalDesignY A B μ₀ ν 2) 0 1 = 0 by
              simp [empDesignY_def, nominalDesignY_def, hx1, hμ1]]
        cases ω.2 <;> simp
      · let Ztop : Matrix (Fin 1) (Fin 2) ℝ :=
          Matrix.of fun i j ↦ empMean (x_emp ω) j.rev.1 i - nominalMeanTraj A B μ₀ ν j.rev.1 i
        rw [show empDesignZ (ℓ := 2) (x_emp ω) ν - nominalDesignZ A B μ₀ ν 2 =
            Matrix.fromRows Ztop (0 : Matrix (Fin 1) (Fin 2) ℝ) by
              ext (i | i) j <;> simp [empDesignZ_def, nominalDesignZ_def, Ztop],
          l2_opNorm_fromRows_zero, l2_opNorm_fin_one_fin_two,
          show Ztop 0 0 = 0 by simp [Ztop, hx1, hμ1],
          show Ztop 0 1 = if ω.1 then 1 else -1 by simp [Ztop, hx0, hμ0, x₀]]
        cases ω.1 <;> norm_num
    have hlt1 : (5 / 4 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 4)]; exact Real.sqrt_le_sqrt (by norm_num)
    refine ⟨hnorms, ?_, ?_⟩
    · rw [show {ω | (5 / 4 : ℝ) ≤ ‖empDesignY (ℓ := 2) (x_emp ω) - nominalDesignY A B μ₀ ν 2‖} =
          Set.univ by ext ω; simp [(hnorms ω).1, hlt1], probReal_univ]
    · rw [show {ω | (5 / 4 : ℝ) ≤ ‖empDesignZ (ℓ := 2) (x_emp ω) ν - nominalDesignZ A B μ₀ ν 2‖} =
          ∅ by ext ω; simp [(hnorms ω).2, show ¬ ((5 / 4 : ℝ) ≤ 1) by norm_num],
        measureReal_empty]

/-- **Lemma 4 (`\label{lem:bounded_Y_and_Z}`, lines 1987–1990), universal refutation**: the claim
that `ℙ{‖Yhat - Y‖₂ ≥ ε} = ℙ{‖Zhat - Z‖₂ ≥ ε}` holds under all `Assumption1` and `Assumption2`
models is false, as witnessed by `lemma4_erratum_counterexample`. -/
theorem lemma4_erratum_disproof :
    ¬ (∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (n m ℓ nr : ℕ) (_hnr : 1 ≤ nr)
      (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
      (SigmaA' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
      (SigmaB' : Matrix (Fin n × Fin n) (Fin m × Fin m) ℝ)
      (μ₀ : Fin n → ℝ) (X₀ : Matrix (Fin n) (Fin n) ℝ)
      (ν : ℕ → Fin m → ℝ) (Ubar : ℕ → Matrix (Fin m) (Fin m) ℝ)
      (x₀ : Fin nr → Ω → Fin n → ℝ) (u : Fin nr → ℕ → Ω → Fin m → ℝ)
      (Abar : Fin nr → ℕ → Ω → Matrix (Fin n) (Fin n) ℝ)
      (Bbar : Fin nr → ℕ → Ω → Matrix (Fin n) (Fin m) ℝ)
      (cX cU cAbar cBbar ε : ℝ),
      @Assumption1 Ω (Fin nr) mΩ μ n m ℓ A B SigmaA' SigmaB' μ₀ X₀ ν Ubar x₀ u Abar Bbar →
      @Assumption2 Ω (Fin nr) mΩ μ n m ℓ x₀ u Abar Bbar cX cU cAbar cBbar →
      0 < ε →
      let x_emp := fun ω (k : Fin nr) t ↦ multiRolloutState A B Abar Bbar x₀ u k t ω
      μ.real {ω | ε ≤ ‖empDesignY (ℓ := ℓ) (x_emp ω) - nominalDesignY A B μ₀ ν ℓ‖} =
        μ.real {ω | ε ≤ ‖empDesignZ (ℓ := ℓ) (x_emp ω) ν - nominalDesignZ A B μ₀ ν ℓ‖}) := by
  intro h
  obtain ⟨μ, A, B, SigmaA', SigmaB', μ₀, X₀, ν, Ubar, x₀, u, Abar, Bbar, hμ, h1, h2, _, hY, hZ⟩ :=
    lemma4_erratum_counterexample
  have heq :=
    h (Bool × Bool) inferInstance μ hμ 1 1 2 1 le_rfl
      A B SigmaA' SigmaB' μ₀ X₀ ν Ubar x₀ u Abar Bbar 1 (Real.sqrt 2) 0 0 (5 / 4)
      h1 h2 (by norm_num)
  dsimp only at heq
  rw [hY, hZ] at heq
  exact one_ne_zero heq

end Erratum3Counterexample

/-! ### 2. Tail Function `deltaYZ` and Lemma 5 (`lem:deltaYZ`) -/

/-- Repaired cross-Gram concentration bound `δ_{YZ}(ε)` incorporating the factor `2` from the union
bound over `empDesignY - nominalDesignY` and `empDesignZ - nominalDesignZ`. -/
def deltaYZ (n ℓ nr : ℕ) (cN normY normZ ε : ℝ) : ℝ :=
  2 * deltaY n ℓ nr cN (Real.sqrt (ε + ((normY + normZ) / 2) ^ 2) - (normY + normZ) / 2)

/-- Definitional unfolding of `deltaYZ`. -/
theorem deltaYZ_def (n ℓ nr : ℕ) (cN normY normZ ε : ℝ) :
    deltaYZ n ℓ nr cN normY normZ ε =
      2 * deltaY n ℓ nr cN (Real.sqrt (ε + ((normY + normZ) / 2) ^ 2) - (normY + normZ) / 2) := by
  rfl

/-- `deltaYZ` is nonnegative for all arguments. -/
theorem deltaYZ_nonneg (n ℓ nr : ℕ) (cN normY normZ ε : ℝ) :
    0 ≤ deltaYZ n ℓ nr cN normY normZ ε :=
  mul_nonneg zero_le_two (deltaY_nonneg _ _ _ _ _)

/-- `deltaYZ n ℓ nr cN normY normZ` is antitone on `[0, ∞)` when `0 ≤ normY + normZ`. -/
theorem antitoneOn_deltaYZ (n ℓ nr : ℕ) (cN : ℝ) {normY normZ : ℝ} (hs : 0 ≤ normY + normZ) :
    AntitoneOn (deltaYZ n ℓ nr cN normY normZ) (Set.Ici 0) := by
  intro u hu v _ huv; change 0 ≤ u at hu
  set s : ℝ := (normY + normZ) / 2
  have hs0 : 0 ≤ s := by positivity
  have h1 : 0 ≤ Real.sqrt (u + s ^ 2) - s := by
    have := Real.sqrt_le_sqrt (by linarith : s ^ 2 ≤ u + s ^ 2)
    rwa [Real.sqrt_sq hs0, ← sub_nonneg] at this
  have h2 : Real.sqrt (u + s ^ 2) - s ≤ Real.sqrt (v + s ^ 2) - s :=
    sub_le_sub_right (Real.sqrt_le_sqrt (by linarith)) s
  exact mul_le_mul_of_nonneg_left (antitoneOn_deltaY n ℓ nr cN h1 (h1.trans h2) h2) zero_le_two

/-- **Lemma 5**: finite-sample concentration bound for the Stage-1
cross-Gram matrix `empDesignY * (empDesignZ)ᵀ - nominalDesignY * (nominalDesignZ)ᵀ`. -/
theorem lemma5_deltaYZ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n m ℓ nr : ℕ} (hnr : 1 ≤ nr) {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {SigmaA' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ}
    {SigmaB' : Matrix (Fin n × Fin n) (Fin m × Fin m) ℝ}
    {μ₀ : Fin n → ℝ} {X₀ : Matrix (Fin n) (Fin n) ℝ} {ν : ℕ → Fin m → ℝ}
    {Ubar : ℕ → Matrix (Fin m) (Fin m) ℝ} {x₀ : Fin nr → Ω → Fin n → ℝ}
    {u : Fin nr → ℕ → Ω → Fin m → ℝ} {Abar : Fin nr → ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {Bbar : Fin nr → ℕ → Ω → Matrix (Fin n) (Fin m) ℝ}
    {cX cU cAbar cBbar cμ cDeltaX cν cSigmaA' cSigmaB' : ℝ}
    (h1 : Assumption1 μ ℓ A B SigmaA' SigmaB' μ₀ X₀ ν Ubar x₀ u Abar Bbar)
    (h2 : Assumption2 μ ℓ x₀ u Abar Bbar cX cU cAbar cBbar)
    (hdev : DeviationBounds μ ℓ SigmaA' SigmaB' x₀ u Abar Bbar cμ cDeltaX cν cSigmaA' cSigmaB')
    {ε : ℝ} (hε : 0 < ε) :
    let x_emp := fun ω (k : Fin nr) t ↦ multiRolloutState A B Abar Bbar x₀ u k t ω
    let Y := nominalDesignY A B μ₀ ν ℓ
    let Z := nominalDesignZ A B μ₀ ν ℓ
    μ.real {ω | ε ≤
        ‖empDesignY (ℓ := ℓ) (x_emp ω) * (empDesignZ (ℓ := ℓ) (x_emp ω) ν)ᵀ - Y * Zᵀ‖} ≤
      deltaYZ n ℓ nr (constCN A B ℓ cX cU cAbar cBbar cμ cν) ‖Y‖ ‖Z‖ ε := by
  intro x_emp Y Z
  set s : ℝ := (‖Y‖ + ‖Z‖) / 2
  have hs : 0 ≤ s := by positivity
  set r : ℝ := Real.sqrt (ε + s ^ 2) - s
  have hr : 0 < r := by
    have hlt := Real.sqrt_lt_sqrt (sq_nonneg s) (by linarith : s ^ 2 < ε + s ^ 2)
    rw [Real.sqrt_sq hs] at hlt; linarith
  have hsub : {ω | ε ≤
      ‖empDesignY (ℓ := ℓ) (x_emp ω) * (empDesignZ (ℓ := ℓ) (x_emp ω) ν)ᵀ - Y * Zᵀ‖} ⊆
      {ω | r ≤ ‖empDesignY (ℓ := ℓ) (x_emp ω) - Y‖} ∪
        {ω | r ≤ ‖empDesignZ (ℓ := ℓ) (x_emp ω) ν - Z‖} := by
    intro ω hω; change ε ≤ _ at hω
    set dY := ‖empDesignY (ℓ := ℓ) (x_emp ω) - Y‖
    set dZ := ‖empDesignZ (ℓ := ℓ) (x_emp ω) ν - Z‖
    set M := max dY dZ
    have hM_nn : 0 ≤ M := (norm_nonneg _).trans (le_max_left dY dZ)
    have hcross := hω.trans (l2_opNorm_mul_transpose_sub_le Y (empDesignY (ℓ := ℓ) (x_emp ω))
      Z (empDesignZ (ℓ := ℓ) (x_emp ω) ν))
    have hquad : ε + s ^ 2 ≤ (M + s) ^ 2 := by
      have h1 : dY * dZ ≤ M * M :=
        mul_le_mul (le_max_left dY dZ) (le_max_right dY dZ) (norm_nonneg _) hM_nn
      have h2 : dY * ‖Z‖ ≤ M * ‖Z‖ := mul_le_mul_of_nonneg_right (le_max_left dY dZ) (norm_nonneg Z)
      have h3 : ‖Y‖ * dZ ≤ ‖Y‖ * M := mul_le_mul_of_nonneg_left (le_max_right dY dZ) (norm_nonneg Y)
      have hs_eq : ‖Y‖ + ‖Z‖ = 2 * s := by simp [s]; ring
      nlinarith
    have hsqrt : Real.sqrt (ε + s ^ 2) ≤ M + s := by
      simpa only [Real.sqrt_sq (add_nonneg hM_nn hs)] using Real.sqrt_le_sqrt hquad
    exact le_max_iff.mp (by linarith : r ≤ M)
  exact (measureReal_mono hsub (measure_ne_top μ _)).trans
    (lemma4_bounded_Y_union_Z hnr h1 h2 hdev hr)

/-! ### 3. Stage-1 Gram-Pseudoinverse Tails `delta0`, `deltaM`, `deltaZZ` and Lemma 6 -/

/-- Stage-1 auto-Gram concentration tail `δ_0(ε)` (`lem:deltaZZ`). -/
def delta0 {n m ℓ : ℕ} (nr : ℕ) (cN : ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ) (ε : ℝ) : ℝ :=
  gramDelta0 Z (deltaY n ℓ nr cN) ε

/-- Definitional unfolding of `delta0`. -/
theorem delta0_def {n m ℓ : ℕ} (nr : ℕ) (cN : ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ) (ε : ℝ) :
    delta0 nr cN Z ε = gramDelta0 Z (deltaY n ℓ nr cN) ε := by rfl

/-- Stage-1 unit-sphere covering tail `δ_m(ε)` (`lem:deltaZZ`). -/
def deltaM {n m ℓ : ℕ} (nr : ℕ) (cN : ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ) (ε : ℝ) : ℝ :=
  gramDeltaM Z (deltaY n ℓ nr cN) ε

/-- Definitional unfolding of `deltaM`. -/
theorem deltaM_def {n m ℓ : ℕ} (nr : ℕ) (cN : ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ) (ε : ℝ) :
    deltaM nr cN Z ε = gramDeltaM Z (deltaY n ℓ nr cN) ε := by rfl

/-- Explicit `n + m` covering-exponent formula for `deltaM`. -/
theorem deltaM_eq {n m ℓ : ℕ} (nr : ℕ) (cN : ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ) (ε : ℝ) :
    deltaM nr cN Z ε =
      (9 ^ (n + m) + (16 * (Z * Zᵀ).lambdaMax / (Z * Zᵀ).lambdaMin + 1) ^ (n + m)) *
        delta0 nr cN Z ε := by
  simp [deltaM_def, gramDeltaM_def, gramCovFactor_def, delta0_def]

/-- Stage-1 Gram-pseudoinverse concentration tail `δ_{ZZ}(ε, ε_max)` (`lem:deltaZZ`). -/
def deltaZZ {n m ℓ : ℕ} (nr : ℕ) (cN : ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (ε εmax : ℝ) : ℝ :=
  gramDeltaInv Z (deltaY n ℓ nr cN) ε εmax

/-- Definitional unfolding of `deltaZZ`. -/
theorem deltaZZ_def {n m ℓ : ℕ} (nr : ℕ) (cN : ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (ε εmax : ℝ) : deltaZZ nr cN Z ε εmax = gramDeltaInv Z (deltaY n ℓ nr cN) ε εmax := by rfl

/-- `delta0` is antitone on `[0, ∞)`. -/
theorem antitoneOn_delta0 {n m ℓ : ℕ} (nr : ℕ) (cN : ℝ)
    (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ) : AntitoneOn (delta0 nr cN Z) (Set.Ici 0) :=
  antitoneOn_gramDelta0 Z (antitoneOn_deltaY n ℓ nr cN)

/-- `deltaM` is antitone on `[0, ∞)`. -/
theorem antitoneOn_deltaM {n m ℓ : ℕ} (nr : ℕ) (cN : ℝ)
    (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ) : AntitoneOn (deltaM nr cN Z) (Set.Ici 0) :=
  antitoneOn_gramDeltaM Z (antitoneOn_deltaY n ℓ nr cN)

/-- `deltaZZ` is antitone on `[0, εmax / 2]` for `εmax > 0`. -/
theorem antitoneOn_deltaZZ {n m ℓ : ℕ} (nr : ℕ) (cN : ℝ)
    (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ) {εmax : ℝ} (hεmax : 0 < εmax) :
    AntitoneOn (fun ε ↦ deltaZZ nr cN Z ε εmax) (Set.Icc 0 (εmax / 2)) :=
  antitoneOn_gramDeltaInv Z (antitoneOn_deltaY n ℓ nr cN) hεmax

/-- **Lemma 6**: finite-sample concentration bound for the Stage-1
regressor Gram pseudoinverse `(empDesignZ * empDesignZᵀ)† - (nominalDesignZ * nominalDesignZᵀ)⁻¹`.
-/
theorem lemma6_deltaZZ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n m ℓ nr : ℕ} (hnr : 1 ≤ nr) {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {SigmaA' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ}
    {SigmaB' : Matrix (Fin n × Fin n) (Fin m × Fin m) ℝ}
    {μ₀ : Fin n → ℝ} {X₀ : Matrix (Fin n) (Fin n) ℝ} {ν : ℕ → Fin m → ℝ}
    {Ubar : ℕ → Matrix (Fin m) (Fin m) ℝ} {x₀ : Fin nr → Ω → Fin n → ℝ}
    {u : Fin nr → ℕ → Ω → Fin m → ℝ} {Abar : Fin nr → ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {Bbar : Fin nr → ℕ → Ω → Matrix (Fin n) (Fin m) ℝ}
    {cX cU cAbar cBbar cμ cDeltaX cν cSigmaA' cSigmaB' : ℝ}
    (h1 : Assumption1 μ ℓ A B SigmaA' SigmaB' μ₀ X₀ ν Ubar x₀ u Abar Bbar)
    (h2 : Assumption2 μ ℓ x₀ u Abar Bbar cX cU cAbar cBbar)
    (hdev : DeviationBounds μ ℓ SigmaA' SigmaB' x₀ u Abar Bbar cμ cDeltaX cν cSigmaA' cSigmaB')
    {ε εmax : ℝ} (hε : 0 < ε) (hεmax : ε < εmax) :
    let x_emp := fun ω (k : Fin nr) t ↦ multiRolloutState A B Abar Bbar x₀ u k t ω
    let Z := nominalDesignZ A B μ₀ ν ℓ
    μ.real {ω | ε ≤
        ‖(empDesignZ (ℓ := ℓ) (x_emp ω) ν * (empDesignZ (ℓ := ℓ) (x_emp ω) ν)ᵀ).pinv -
          (Z * Zᵀ)⁻¹‖} ≤
      deltaZZ nr (constCN A B ℓ cX cU cAbar cBbar cμ cν) Z ε εmax :=
  gram_pinv_sub_inv_prob_le h1.isUnit_ZZT (deltaY_nonneg n ℓ nr _)
    (fun _ hu ↦ lemma4_bounded_Z hnr h1 h2 hdev hu) hε hεmax

end Papers.arxiv_2106_16078

end

end
