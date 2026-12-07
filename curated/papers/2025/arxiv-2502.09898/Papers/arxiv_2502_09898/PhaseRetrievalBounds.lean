module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Freeman, Daniel Haider, "Optimal
   lower Lipschitz bounds for ReLU layers, saturation, and phase retrieval", arXiv:2502.09898
   (v1), https://arxiv.org/abs/2502.09898. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09898.Injectivity
public import Papers.arxiv_2502_09898.ReLUBounds
public import Papers.arxiv_2502_09898.SaturationBounds

/-!
# Optimal Lower Lipschitz Bounds for Phase Retrieval and Unified Theorem 1

Formalizes Section 3.3 and unified Theorem 1 of `arXiv:2502.09898v1` ("Optimal lower Lipschitz
bounds for ReLU layers, saturation, and phase retrieval" by Daniel Freeman and Daniel Haider):
the $\sigma$-strong complement property, the sign-partition lower frame constant $A_{|\cdot|}$,
the comparison $\sigma^2 \le A_{|\cdot|} \le 2\sigma^2$, Theorem 3.10 and Corollary 3.11 on
optimal lower Lipschitz bounds for the intensity measurement operator $\mathcal{M}$, sharpness
examples in dimensions one and two, and the unified Theorem 1 for ReLU layers and saturated
measurements.

## Main declarations

* Strong complement property and $A_{|\cdot|}$: `HasStrongComplementProperty`,
  `hasStrongComplementProperty_def`, `optStrongComplementConst`, `optStrongComplementConst_def`,
  `optStrongComplementConst_nonneg`, `hasStrongComplementProperty_optStrongComplementConst`,
  `le_optStrongComplementConst`, `phasePairOptLowerBoundAt`, `phasePairOptLowerBoundAt_def`,
  `phaseOptLowerBound`, `phaseOptLowerBound_def`, `phaseOptLowerBound_nonneg`,
  `phaseOptLowerBound_le`.
* Comparison and stability bounds (Theorem 3.10 and Corollary 3.11):
  `optStrongComplementConst_sq_le_phaseOptLowerBound`,
  `sqrt_phaseOptLowerBound_le_optLowerLip_intensityMeasure`,
  `optLowerLip_intensityMeasure_le_sqrt_two_mul_sigma`, `phaseOptLowerBound_le_two_mul_sq`,
  `optLowerLip_intensityMeasure_bounds`, `optLowerLip_intensityMeasure_refined`.
* Sharpness examples: `repeatedUnitFrameOneD`, `optStrongComplementConst_repeatedUnitFrameOneD`,
  `phaseOptLowerBound_repeatedUnitFrameOneD`, `mercedesBenzFrameTwoD`,
  `optStrongComplementConst_mercedesBenzFrameTwoD`, `phaseOptLowerBound_mercedesBenzFrameTwoD`.
* Unified Theorem 1: `theorem_one_relu`, `theorem_one_sat`.

## Source correspondence

From `main.tex` (`arXiv:2502.09898v1`):
* Theorem 1 (`\label{E:relu}`, lines 205–220): `theorem_one_relu`,
  `theorem_one_sat`.
* Section 3.3 (`\label{eq:Apr}`, lines 722–725): `HasStrongComplementProperty`,
  `optStrongComplementConst`, `phasePairOptLowerBoundAt`, `phaseOptLowerBound`.
* Theorem 3.10 (`\label{thm:Blip}`, lines 728–737):
  `sqrt_phaseOptLowerBound_le_optLowerLip_intensityMeasure`,
  `optLowerLip_intensityMeasure_le_sqrt_two_mul_sigma`, `optLowerLip_intensityMeasure_bounds`.
* Section 3.3 comparison and sharpness examples (line 740):
  `optStrongComplementConst_sq_le_phaseOptLowerBound`, `phaseOptLowerBound_le_two_mul_sq`,
  `repeatedUnitFrameOneD`, `optStrongComplementConst_repeatedUnitFrameOneD`,
  `phaseOptLowerBound_repeatedUnitFrameOneD`, `mercedesBenzFrameTwoD`,
  `optStrongComplementConst_mercedesBenzFrameTwoD`, `phaseOptLowerBound_mercedesBenzFrameTwoD`.
* Corollary 3.11 (lines 741–746): `optLowerLip_intensityMeasure_refined`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2502_09898

/-! ### Section 3.3: Strong Complement Property and Sign-Partition Frame Constant -/

section StrongComplement

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]

/-- A finite family `Φ : I → E` satisfies the `sigma`-strong complement property if `0 ≤ sigma`
and for every `J : Finset I`, `max (A(J)) (A(Jᶜ)) ≥ sigma ^ 2`. -/
def HasStrongComplementProperty (sigma : ℝ) (Φ : I → E) : Prop :=
  by classical exact 0 ≤ sigma ∧ ∀ J : Finset I,
    sigma ^ 2 ≤ max (subfamilyOptLowerFrameBound Φ J) (subfamilyOptLowerFrameBound Φ Jᶜ)

/-- Definitional equation for `HasStrongComplementProperty`. -/
theorem hasStrongComplementProperty_def (sigma : ℝ) (Φ : I → E) :
    HasStrongComplementProperty sigma Φ =
      by classical exact 0 ≤ sigma ∧ ∀ J : Finset I,
        sigma ^ 2 ≤ max (subfamilyOptLowerFrameBound Φ J) (subfamilyOptLowerFrameBound Φ Jᶜ) :=
  rfl

/-- Characterization of `HasStrongComplementProperty` with an explicit `[DecidableEq I]`
instance. -/
theorem hasStrongComplementProperty_iff [DecidableEq I] {sigma : ℝ} {Φ : I → E} :
    HasStrongComplementProperty sigma Φ ↔
      0 ≤ sigma ∧ ∀ J : Finset I,
        sigma ^ 2 ≤ max (subfamilyOptLowerFrameBound Φ J) (subfamilyOptLowerFrameBound Φ Jᶜ) := by
  rw [hasStrongComplementProperty_def]
  classical
  convert Iff.rfl

/-- Largest constant `σ ≥ 0` for which `Φ` satisfies the `σ`-strong complement property. -/
noncomputable def optStrongComplementConst (Φ : I → E) : ℝ :=
  sSup {sigma : ℝ | HasStrongComplementProperty sigma Φ}

/-- Definitional equation for `optStrongComplementConst`. -/
theorem optStrongComplementConst_def (Φ : I → E) :
    optStrongComplementConst Φ = sSup {sigma : ℝ | HasStrongComplementProperty sigma Φ} := rfl

private lemma zero_mem_strongComplement_set (Φ : I → E) :
    (0 : ℝ) ∈ {sigma : ℝ | HasStrongComplementProperty sigma Φ} := by
  classical
  refine ⟨le_rfl, fun J ↦ ?_⟩
  rw [zero_pow (by norm_num)]
  exact le_max_of_le_left (subfamilyOptLowerFrameBound_nonneg Φ J)

private lemma strongComplement_set_bddAbove [Nontrivial E] (Φ : I → E) :
    BddAbove {sigma : ℝ | HasStrongComplementProperty sigma Φ} := by
  classical
  obtain ⟨u, hu⟩ := exists_norm_eq (E := E) (c := 1) zero_le_one
  let M : ℝ := ∑ i : I, ⟪Φ i, u⟫_ℝ ^ 2
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsub_le : ∀ J : Finset I, subfamilyOptLowerFrameBound Φ J ≤ M := by
    intro J
    have hspec := subfamilyOptLowerFrameBound_spec Φ J u
    rw [hu, one_pow, mul_one] at hspec
    exact hspec.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
      fun _ _ _ ↦ sq_nonneg _)
  refine ⟨M + 1, fun sigma hsigma ↦ ?_⟩
  have hsq : sigma ^ 2 ≤ M :=
    (hsigma.2 ∅).trans (max_le (hsub_le ∅) (hsub_le ∅ᶜ))
  nlinarith [sq_nonneg (sigma - 1 / 2)]

/-- Nonnegativity of `optStrongComplementConst`. -/
theorem optStrongComplementConst_nonneg (Φ : I → E) :
    0 ≤ optStrongComplementConst Φ :=
  Real.sSup_nonneg fun _ h ↦ h.1

/-- Any `sigma` satisfying `HasStrongComplementProperty sigma Φ` is at most
`optStrongComplementConst Φ`. -/
theorem le_optStrongComplementConst [Nontrivial E] {Φ : I → E} {sigma : ℝ}
    (h : HasStrongComplementProperty sigma Φ) :
    sigma ≤ optStrongComplementConst Φ :=
  le_csSup (strongComplement_set_bddAbove Φ) h

/-- `optStrongComplementConst Φ` itself satisfies `HasStrongComplementProperty`. -/
theorem hasStrongComplementProperty_optStrongComplementConst (Φ : I → E) :
    HasStrongComplementProperty (optStrongComplementConst Φ) Φ := by
  classical
  refine ⟨optStrongComplementConst_nonneg Φ, fun J ↦ ?_⟩
  let M : ℝ := max (subfamilyOptLowerFrameBound Φ J) (subfamilyOptLowerFrameBound Φ Jᶜ)
  have hM_nonneg : 0 ≤ M := le_max_of_le_left (subfamilyOptLowerFrameBound_nonneg Φ J)
  have hle : optStrongComplementConst Φ ≤ Real.sqrt M := by
    refine csSup_le ⟨0, zero_mem_strongComplement_set Φ⟩ fun sigma hsigma ↦ ?_
    exact Real.le_sqrt_of_sq_le (hsigma.2 J)
  calc (optStrongComplementConst Φ) ^ 2
      ≤ (Real.sqrt M) ^ 2 :=
        pow_le_pow_left₀ (optStrongComplementConst_nonneg Φ) hle 2
    _ = M := Real.sq_sqrt hM_nonneg

/-- Larger of the optimal lower frame bounds of `(Φ i)_{i ∈ I⁺(x, y)}` and
`(Φ i)_{i ∈ I⁻(x, y)}` at a pair `(x, y)`. -/
noncomputable def phasePairOptLowerBoundAt (Φ : I → E) (x y : E) : ℝ :=
  max (subfamilyOptLowerFrameBound Φ (sameSignSet Φ x y))
    (subfamilyOptLowerFrameBound Φ (oppSignSet Φ x y))

/-- Definitional equation for `phasePairOptLowerBoundAt`. -/
theorem phasePairOptLowerBoundAt_def (Φ : I → E) (x y : E) :
    phasePairOptLowerBoundAt Φ x y =
      max (subfamilyOptLowerFrameBound Φ (sameSignSet Φ x y))
        (subfamilyOptLowerFrameBound Φ (oppSignSet Φ x y)) := rfl

/-- Sign-partition phase-retrieval frame constant
`A_{|·|} = inf_{x, y : E} max {A⁺_{|·|}(x, y), A⁻_{|·|}(x, y)}`. -/
noncomputable def phaseOptLowerBound (Φ : I → E) : ℝ :=
  sInf (Set.range fun p : E × E ↦ phasePairOptLowerBoundAt Φ p.1 p.2)

/-- Definitional equation for `phaseOptLowerBound`. -/
theorem phaseOptLowerBound_def (Φ : I → E) :
    phaseOptLowerBound Φ =
      sInf (Set.range fun p : E × E ↦ phasePairOptLowerBoundAt Φ p.1 p.2) := rfl

private lemma phasePairOptLowerBoundAt_nonneg (Φ : I → E) (x y : E) :
    0 ≤ phasePairOptLowerBoundAt Φ x y :=
  le_max_of_le_left (subfamilyOptLowerFrameBound_nonneg Φ (sameSignSet Φ x y))

private lemma phaseOptLowerBound_range_bddBelow (Φ : I → E) :
    BddBelow (Set.range fun p : E × E ↦ phasePairOptLowerBoundAt Φ p.1 p.2) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact phasePairOptLowerBoundAt_nonneg Φ p.1 p.2

/-- Nonnegativity of `phaseOptLowerBound`. -/
theorem phaseOptLowerBound_nonneg (Φ : I → E) :
    0 ≤ phaseOptLowerBound Φ := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨p, rfl⟩
  exact phasePairOptLowerBoundAt_nonneg Φ p.1 p.2

/-- `phaseOptLowerBound Φ` is at most `phasePairOptLowerBoundAt Φ x y` for every `x, y : E`. -/
theorem phaseOptLowerBound_le (Φ : I → E) (x y : E) :
    phaseOptLowerBound Φ ≤ phasePairOptLowerBoundAt Φ x y :=
  csInf_le (phaseOptLowerBound_range_bddBelow Φ) ⟨(x, y), rfl⟩

private lemma le_phaseOptLowerBound {Φ : I → E} {c : ℝ}
    (hc : ∀ x y : E, c ≤ phasePairOptLowerBoundAt Φ x y) :
    c ≤ phaseOptLowerBound Φ := by
  refine le_csInf ⟨phasePairOptLowerBoundAt Φ 0 0, ⟨(0, 0), rfl⟩⟩ ?_
  rintro _ ⟨⟨x, y⟩, rfl⟩
  exact hc x y

/-- Lower comparison `σ ^ 2 ≤ A_{|·|}` (Section 3.3, line 740). -/
theorem optStrongComplementConst_sq_le_phaseOptLowerBound [Nontrivial E] (Φ : I → E) :
    (optStrongComplementConst Φ) ^ 2 ≤ phaseOptLowerBound Φ := by
  classical
  refine le_phaseOptLowerBound fun x y ↦ ?_
  let J := sameSignSet Φ x y
  have hcomp := (hasStrongComplementProperty_optStrongComplementConst Φ).2 J
  have hsub : Jᶜ ⊆ oppSignSet Φ x y := by
    intro i hi
    rw [Finset.mem_compl, mem_sameSignSet_iff, not_le] at hi
    exact mem_oppSignSet_iff.mpr hi.le
  have hmono :
      subfamilyOptLowerFrameBound Φ Jᶜ ≤ subfamilyOptLowerFrameBound Φ (oppSignSet Φ x y) :=
    subfamilyOptLowerFrameBound_mono Φ hsub
  exact hcomp.trans (max_le_max_left _ hmono)

end StrongComplement

/-! ### Theorem 3.10 and Corollary 3.11: Phase Retrieval Lower Lipschitz Bounds -/

section PhaseRetrievalLipschitz

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]

private lemma abs_sub_abs_sq_eq_sub_sq {a b : ℝ} (hab : 0 ≤ a * b) :
    (|a| - |b|) ^ 2 = (a - b) ^ 2 := by
  calc (|a| - |b|) ^ 2
      = |a| ^ 2 - 2 * (|a| * |b|) + |b| ^ 2 := by ring
    _ = a ^ 2 - 2 * |a * b| + b ^ 2 := by rw [sq_abs, sq_abs, abs_mul]
    _ = a ^ 2 - 2 * (a * b) + b ^ 2 := by rw [abs_of_nonneg hab]
    _ = (a - b) ^ 2 := by ring

private lemma abs_sub_abs_sq_eq_add_sq {a b : ℝ} (hab : a * b ≤ 0) :
    (|a| - |b|) ^ 2 = (a + b) ^ 2 := by
  calc (|a| - |b|) ^ 2
      = |a| ^ 2 - 2 * (|a| * |b|) + |b| ^ 2 := by ring
    _ = a ^ 2 - 2 * |a * b| + b ^ 2 := by rw [sq_abs, sq_abs, abs_mul]
    _ = a ^ 2 - 2 * (-(a * b)) + b ^ 2 := by rw [abs_of_nonpos hab]
    _ = (a + b) ^ 2 := by ring

private lemma abs_sub_abs_sq_le_min (a b : ℝ) :
    (|a| - |b|) ^ 2 ≤ min ((a - b) ^ 2) ((a + b) ^ 2) := by
  refine le_min ?_ ?_
  · have h1 : |(|a| - |b|)| ≤ |a - b| := abs_abs_sub_abs_le a b
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
  · have h1 : |(|a| - |b|)| ≤ |a + b| := by
      have habs : |b| = |-b| := (abs_neg b).symm
      rw [habs]
      simpa only [sub_neg_eq_add] using abs_abs_sub_abs_le a (-b)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2

/-- Lower bound `√A_{|·|} ≤ κ_L` on the optimal lower Lipschitz constant of `intensityMeasure Φ`
(`Theorem 3.10`). -/
theorem sqrt_phaseOptLowerBound_le_optLowerLip_intensityMeasure [Nontrivial E] (Φ : I → E) :
    Real.sqrt (phaseOptLowerBound Φ) ≤ optLowerLip (intensityMeasure Φ) := by
  have huniv : (Set.univ : Set (PhaseRay E)).Nontrivial := by
    obtain ⟨p, q, hpq⟩ := exists_pair_ne (PhaseRay E)
    exact ⟨p, Set.mem_univ p, q, Set.mem_univ q, hpq⟩
  rw [optLowerLip_def]
  refine le_optLowerLipOn huniv ⟨Real.sqrt_nonneg _, fun p _ q _ ↦ ?_⟩
  refine Quotient.inductionOn₂ p q fun x y ↦ ?_
  change Real.sqrt (phaseOptLowerBound Φ) * dist (toPhaseRay x) (toPhaseRay y) ≤
    dist (intensityMeasure Φ (toPhaseRay x)) (intensityMeasure Φ (toPhaseRay y))
  have hsq :
      (Real.sqrt (phaseOptLowerBound Φ) * dist (toPhaseRay x) (toPhaseRay y)) ^ 2 ≤
        dist (intensityMeasure Φ (toPhaseRay x)) (intensityMeasure Φ (toPhaseRay y)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (phaseOptLowerBound_nonneg Φ), dist_eq_norm,
      EuclideanSpace.norm_sq_eq]
    have hnorm :
        ∑ i : I, ‖(intensityMeasure Φ (toPhaseRay x) - intensityMeasure Φ (toPhaseRay y)) i‖ ^ 2 =
          ∑ i : I, (|⟪x, Φ i⟫_ℝ| - |⟪y, Φ i⟫_ℝ|) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Real.norm_eq_abs]
    rw [hnorm]
    have hle_pair := phaseOptLowerBound_le Φ x y
    rw [phasePairOptLowerBoundAt_def, le_max_iff] at hle_pair
    rcases hle_pair with hsame | hopp
    · have hdist_sq : dist (toPhaseRay x) (toPhaseRay y) ^ 2 ≤ ‖x - y‖ ^ 2 := by
        rw [dist_toPhaseRay_eq]
        exact pow_le_pow_left₀ (le_min (norm_nonneg _) (norm_nonneg _)) (min_le_left _ _) 2
      have hframe := subfamilyOptLowerFrameBound_spec Φ (sameSignSet Φ x y) (x - y)
      calc phaseOptLowerBound Φ * dist (toPhaseRay x) (toPhaseRay y) ^ 2
          ≤ subfamilyOptLowerFrameBound Φ (sameSignSet Φ x y) * ‖x - y‖ ^ 2 :=
            mul_le_mul hsame hdist_sq (sq_nonneg _)
              (subfamilyOptLowerFrameBound_nonneg Φ (sameSignSet Φ x y))
        _ ≤ ∑ i ∈ sameSignSet Φ x y, ⟪Φ i, x - y⟫_ℝ ^ 2 := hframe
        _ = ∑ i ∈ sameSignSet Φ x y, (|⟪x, Φ i⟫_ℝ| - |⟪y, Φ i⟫_ℝ|) ^ 2 := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [mem_sameSignSet_iff] at hi
            rw [real_inner_comm, inner_sub_left, abs_sub_abs_sq_eq_sub_sq hi]
        _ ≤ ∑ i : I, (|⟪x, Φ i⟫_ℝ| - |⟪y, Φ i⟫_ℝ|) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    · have hdist_sq : dist (toPhaseRay x) (toPhaseRay y) ^ 2 ≤ ‖x + y‖ ^ 2 := by
        rw [dist_toPhaseRay_eq]
        exact pow_le_pow_left₀ (le_min (norm_nonneg _) (norm_nonneg _)) (min_le_right _ _) 2
      have hframe := subfamilyOptLowerFrameBound_spec Φ (oppSignSet Φ x y) (x + y)
      calc phaseOptLowerBound Φ * dist (toPhaseRay x) (toPhaseRay y) ^ 2
          ≤ subfamilyOptLowerFrameBound Φ (oppSignSet Φ x y) * ‖x + y‖ ^ 2 :=
            mul_le_mul hopp hdist_sq (sq_nonneg _)
              (subfamilyOptLowerFrameBound_nonneg Φ (oppSignSet Φ x y))
        _ ≤ ∑ i ∈ oppSignSet Φ x y, ⟪Φ i, x + y⟫_ℝ ^ 2 := hframe
        _ = ∑ i ∈ oppSignSet Φ x y, (|⟪x, Φ i⟫_ℝ| - |⟪y, Φ i⟫_ℝ|) ^ 2 := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [mem_oppSignSet_iff] at hi
            rw [real_inner_comm, inner_add_left, abs_sub_abs_sq_eq_add_sq hi]
        _ ≤ ∑ i : I, (|⟪x, Φ i⟫_ℝ| - |⟪y, Φ i⟫_ℝ|) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  exact (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg) dist_nonneg).mp hsq

/-- Upper bound `κ_L ≤ √2 * σ` on the optimal lower Lipschitz constant of `intensityMeasure Φ`
(`Theorem 3.10`). -/
theorem optLowerLip_intensityMeasure_le_sqrt_two_mul_sigma
    [FiniteDimensional ℝ E] [Nontrivial E] (Φ : I → E) :
    optLowerLip (intensityMeasure Φ) ≤ Real.sqrt 2 * optStrongComplementConst Φ := by
  classical
  have huniv : (Set.univ : Set (PhaseRay E)).Nontrivial := by
    obtain ⟨p, q, hpq⟩ := exists_pair_ne (PhaseRay E)
    exact ⟨p, Set.mem_univ p, q, Set.mem_univ q, hpq⟩
  have hlip_nonneg : 0 ≤ optLowerLip (intensityMeasure Φ) := by
    rw [optLowerLip_def]
    exact optLowerLipOn_nonneg (intensityMeasure Φ) huniv
  have hcomp :
      HasStrongComplementProperty ((1 / Real.sqrt 2) * optLowerLip (intensityMeasure Φ)) Φ := by
    refine ⟨by positivity, fun J ↦ ?_⟩
    obtain ⟨u, hu_norm, hu_eq⟩ := exists_unit_vector_subfamilyOptLowerFrameBound Φ J
    obtain ⟨v, hv_norm, hv_eq⟩ := exists_unit_vector_subfamilyOptLowerFrameBound Φ Jᶜ
    let x : E := u + v
    let y : E := u - v
    have hxy_sub : x - y = (2 : ℝ) • v := by
      dsimp [x, y]
      rw [two_smul]
      abel
    have hxy_add : x + y = (2 : ℝ) • u := by
      dsimp [x, y]
      rw [two_smul]
      abel
    have hnorm_sub : ‖x - y‖ = 2 := by
      rw [hxy_sub, norm_smul, hv_norm, mul_one, Real.norm_eq_abs, abs_of_pos zero_lt_two]
    have hnorm_add : ‖x + y‖ = 2 := by
      rw [hxy_add, norm_smul, hu_norm, mul_one, Real.norm_eq_abs, abs_of_pos zero_lt_two]
    have hdist : dist (toPhaseRay x) (toPhaseRay y) = 2 := by
      rw [dist_toPhaseRay_eq, hnorm_sub, hnorm_add, min_self]
    have hne : toPhaseRay x ≠ toPhaseRay y := by
      intro heq
      rw [heq, dist_self] at hdist
      norm_num at hdist
    have hcoord (i : I) :
        (|⟪x, Φ i⟫_ℝ| - |⟪y, Φ i⟫_ℝ|) ^ 2 ≤ min (4 * ⟪Φ i, v⟫_ℝ ^ 2) (4 * ⟪Φ i, u⟫_ℝ ^ 2) := by
      have h1 : (⟪x, Φ i⟫_ℝ - ⟪y, Φ i⟫_ℝ) ^ 2 = 4 * ⟪Φ i, v⟫_ℝ ^ 2 := by
        rw [← inner_sub_left, hxy_sub, inner_smul_left, RCLike.conj_to_real, real_inner_comm]
        ring
      have h2 : (⟪x, Φ i⟫_ℝ + ⟪y, Φ i⟫_ℝ) ^ 2 = 4 * ⟪Φ i, u⟫_ℝ ^ 2 := by
        rw [← inner_add_left, hxy_add, inner_smul_left, RCLike.conj_to_real, real_inner_comm]
        ring
      simpa only [h1, h2] using abs_sub_abs_sq_le_min ⟪x, Φ i⟫_ℝ ⟪y, Φ i⟫_ℝ
    have hdist_meas_sq :
        dist (intensityMeasure Φ (toPhaseRay x)) (intensityMeasure Φ (toPhaseRay y)) ^ 2 ≤
          8 * max (subfamilyOptLowerFrameBound Φ J) (subfamilyOptLowerFrameBound Φ Jᶜ) := by
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
      have hnorm :
          ∑ i : I, ‖(intensityMeasure Φ (toPhaseRay x) - intensityMeasure Φ (toPhaseRay y)) i‖ ^ 2 =
            ∑ i : I, (|⟪x, Φ i⟫_ℝ| - |⟪y, Φ i⟫_ℝ|) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Real.norm_eq_abs]
      rw [hnorm, ← Finset.union_compl J, Finset.sum_union disjoint_compl_right]
      have hsumJ : ∑ i ∈ J, (|⟪x, Φ i⟫_ℝ| - |⟪y, Φ i⟫_ℝ|) ^ 2 ≤
          4 * subfamilyOptLowerFrameBound Φ J := by
        calc ∑ i ∈ J, (|⟪x, Φ i⟫_ℝ| - |⟪y, Φ i⟫_ℝ|) ^ 2
            ≤ ∑ i ∈ J, 4 * ⟪Φ i, u⟫_ℝ ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ (hcoord i).trans (min_le_right _ _)
          _ = 4 * ∑ i ∈ J, ⟪Φ i, u⟫_ℝ ^ 2 := (Finset.mul_sum _ _ _).symm
          _ = 4 * subfamilyOptLowerFrameBound Φ J := by rw [hu_eq]
      have hsumJc : ∑ i ∈ Jᶜ, (|⟪x, Φ i⟫_ℝ| - |⟪y, Φ i⟫_ℝ|) ^ 2 ≤
          4 * subfamilyOptLowerFrameBound Φ Jᶜ := by
        calc ∑ i ∈ Jᶜ, (|⟪x, Φ i⟫_ℝ| - |⟪y, Φ i⟫_ℝ|) ^ 2
            ≤ ∑ i ∈ Jᶜ, 4 * ⟪Φ i, v⟫_ℝ ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ (hcoord i).trans (min_le_left _ _)
          _ = 4 * ∑ i ∈ Jᶜ, ⟪Φ i, v⟫_ℝ ^ 2 := (Finset.mul_sum _ _ _).symm
          _ = 4 * subfamilyOptLowerFrameBound Φ Jᶜ := by rw [hv_eq]
      have hmax1 : subfamilyOptLowerFrameBound Φ J ≤
          max (subfamilyOptLowerFrameBound Φ J) (subfamilyOptLowerFrameBound Φ Jᶜ) :=
        le_max_left _ _
      have hmax2 : subfamilyOptLowerFrameBound Φ Jᶜ ≤
          max (subfamilyOptLowerFrameBound Φ J) (subfamilyOptLowerFrameBound Φ Jᶜ) :=
        le_max_right _ _
      linarith
    have hopt := optLowerLipOn_le_of_pair (f := intensityMeasure Φ)
      (Set.mem_univ (toPhaseRay x)) (Set.mem_univ (toPhaseRay y)) hne
    rw [← optLowerLip_def, hdist] at hopt
    have hopt_sq :
        optLowerLip (intensityMeasure Φ) ^ 2 ≤
          (dist (intensityMeasure Φ (toPhaseRay x)) (intensityMeasure Φ (toPhaseRay y)) / 2) ^ 2 :=
      pow_le_pow_left₀ hlip_nonneg hopt 2
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt zero_le_two]
    linarith
  have hle := le_optStrongComplementConst hcomp
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  calc optLowerLip (intensityMeasure Φ)
      = Real.sqrt 2 * ((1 / Real.sqrt 2) * optLowerLip (intensityMeasure Φ)) := by
        field_simp [hsqrt2.ne']
    _ ≤ Real.sqrt 2 * optStrongComplementConst Φ :=
        mul_le_mul_of_nonneg_left hle hsqrt2.le

/-- Upper comparison `A_{|·|} ≤ 2 * σ ^ 2` (Section 3.3, line 740). -/
theorem phaseOptLowerBound_le_two_mul_sq [FiniteDimensional ℝ E] [Nontrivial E] (Φ : I → E) :
    phaseOptLowerBound Φ ≤ 2 * (optStrongComplementConst Φ) ^ 2 := by
  have h1 := sqrt_phaseOptLowerBound_le_optLowerLip_intensityMeasure Φ
  have h2 := optLowerLip_intensityMeasure_le_sqrt_two_mul_sigma Φ
  have hsq :
      (Real.sqrt (phaseOptLowerBound Φ)) ^ 2 ≤
        (Real.sqrt 2 * optStrongComplementConst Φ) ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) (h1.trans h2) 2
  rw [Real.sq_sqrt (phaseOptLowerBound_nonneg Φ), mul_pow, Real.sq_sqrt zero_le_two] at hsq
  exact hsq

/-- **Theorem 3.10**: Two-sided optimal lower
Lipschitz bounds for the intensity measurement operator `intensityMeasure Φ` in terms of both
`optStrongComplementConst Φ` and `phaseOptLowerBound Φ`. -/
theorem optLowerLip_intensityMeasure_bounds [FiniteDimensional ℝ E] [Nontrivial E] (Φ : I → E) :
    (optStrongComplementConst Φ ≤ optLowerLip (intensityMeasure Φ) ∧
      optLowerLip (intensityMeasure Φ) ≤ Real.sqrt 2 * optStrongComplementConst Φ) ∧
    (Real.sqrt (phaseOptLowerBound Φ) ≤ optLowerLip (intensityMeasure Φ) ∧
      optLowerLip (intensityMeasure Φ) ≤ Real.sqrt (2 * phaseOptLowerBound Φ)) := by
  have hsqrtA := sqrt_phaseOptLowerBound_le_optLowerLip_intensityMeasure Φ
  have hsqrt2σ := optLowerLip_intensityMeasure_le_sqrt_two_mul_sigma Φ
  have hσ_le_sqrtA : optStrongComplementConst Φ ≤ Real.sqrt (phaseOptLowerBound Φ) := by
    rw [← Real.sqrt_sq (optStrongComplementConst_nonneg Φ)]
    exact Real.sqrt_le_sqrt (optStrongComplementConst_sq_le_phaseOptLowerBound Φ)
  have hsqrt2σ_le : Real.sqrt 2 * optStrongComplementConst Φ ≤
      Real.sqrt (2 * phaseOptLowerBound Φ) := by
    rw [Real.sqrt_mul zero_le_two, ← Real.sqrt_sq (optStrongComplementConst_nonneg Φ)]
    exact mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (optStrongComplementConst_sq_le_phaseOptLowerBound Φ)) (Real.sqrt_nonneg _)
  exact ⟨⟨hσ_le_sqrtA.trans hsqrtA, hsqrt2σ⟩, ⟨hsqrtA, hsqrt2σ.trans hsqrt2σ_le⟩⟩

/-- **Corollary 3.11**: Refined two-sided bound `√A_{|·|} ≤ κ_L ≤ √2 * σ` for
`intensityMeasure Φ`. -/
theorem optLowerLip_intensityMeasure_refined [FiniteDimensional ℝ E] [Nontrivial E] (Φ : I → E) :
    Real.sqrt (phaseOptLowerBound Φ) ≤ optLowerLip (intensityMeasure Φ) ∧
      optLowerLip (intensityMeasure Φ) ≤ Real.sqrt 2 * optStrongComplementConst Φ :=
  ⟨sqrt_phaseOptLowerBound_le_optLowerLip_intensityMeasure Φ,
    optLowerLip_intensityMeasure_le_sqrt_two_mul_sigma Φ⟩

end PhaseRetrievalLipschitz

/-! ### Section 3.3 Sharpness Examples -/

section SharpnessExamples

/-- Two copies of the unit basis vector in `ℝ¹`, realizing equality `A_{|·|} = 2 * σ ^ 2`
(Section 3.3, line 740). -/
noncomputable def repeatedUnitFrameOneD : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
  fun _ ↦ EuclideanSpace.single 0 1

private lemma inner_repeatedUnitFrameOneD (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
    ⟪repeatedUnitFrameOneD i, x⟫_ℝ = x 0 := by
  simp [repeatedUnitFrameOneD, PiLp.inner_apply]

private lemma norm_sq_oneD (x : EuclideanSpace ℝ (Fin 1)) :
    ‖x‖ ^ 2 = x 0 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
  simp [Real.norm_eq_abs]

private lemma subfamilyOptLowerFrameBound_repeatedUnitFrameOneD_singleton (i : Fin 2) :
    subfamilyOptLowerFrameBound repeatedUnitFrameOneD ({i} : Finset (Fin 2)) = 1 := by
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he_norm : ‖e‖ = 1 := by simp [e]
  refine le_antisymm ?_ ?_
  · have hspec := subfamilyOptLowerFrameBound_spec repeatedUnitFrameOneD ({i} : Finset (Fin 2)) e
    rw [he_norm, one_pow, mul_one, Finset.sum_singleton, inner_repeatedUnitFrameOneD] at hspec
    simpa [e] using hspec
  · refine optLowerFrameBound_le_of_forall fun x ↦ ?_
    simp only [subfamily_apply]
    rw [Finset.sum_coe_sort ({i} : Finset (Fin 2))
      (fun j ↦ ⟪repeatedUnitFrameOneD j, x⟫_ℝ ^ 2), Finset.sum_singleton,
      inner_repeatedUnitFrameOneD, norm_sq_oneD, one_mul]

private lemma subfamilyOptLowerFrameBound_repeatedUnitFrameOneD_univ :
    subfamilyOptLowerFrameBound repeatedUnitFrameOneD (Finset.univ : Finset (Fin 2)) = 2 := by
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he_norm : ‖e‖ = 1 := by simp [e]
  have he0 : e 0 = 1 := by simp [e]
  refine le_antisymm ?_ ?_
  · have hspec := subfamilyOptLowerFrameBound_spec repeatedUnitFrameOneD Finset.univ e
    rw [he_norm, one_pow, mul_one, Fin.sum_univ_two, inner_repeatedUnitFrameOneD,
      inner_repeatedUnitFrameOneD, he0] at hspec
    linarith
  · refine optLowerFrameBound_le_of_forall fun x ↦ ?_
    simp only [subfamily_apply]
    rw [Finset.sum_coe_sort (Finset.univ : Finset (Fin 2))
      (fun j ↦ ⟪repeatedUnitFrameOneD j, x⟫_ℝ ^ 2), Fin.sum_univ_two,
      inner_repeatedUnitFrameOneD, inner_repeatedUnitFrameOneD, norm_sq_oneD]
    linarith

/-- For `repeatedUnitFrameOneD`, `optStrongComplementConst repeatedUnitFrameOneD = 1`. -/
theorem optStrongComplementConst_repeatedUnitFrameOneD :
    optStrongComplementConst repeatedUnitFrameOneD = 1 := by
  refine le_antisymm ?_ ?_
  · have hcomp :=
      (hasStrongComplementProperty_iff.mp
        (hasStrongComplementProperty_optStrongComplementConst repeatedUnitFrameOneD)).2 {0}
    have hcompl : ({0} : Finset (Fin 2))ᶜ = {1} := by
      ext i
      fin_cases i <;> simp
    rw [hcompl, subfamilyOptLowerFrameBound_repeatedUnitFrameOneD_singleton 0,
      subfamilyOptLowerFrameBound_repeatedUnitFrameOneD_singleton 1, max_self] at hcomp
    nlinarith [optStrongComplementConst_nonneg repeatedUnitFrameOneD]
  · refine le_optStrongComplementConst
      (hasStrongComplementProperty_iff.mpr ⟨zero_le_one, fun J ↦ ?_⟩)
    rw [one_pow]
    by_cases h0 : (0 : Fin 2) ∈ J
    · have hsub : ({0} : Finset (Fin 2)) ⊆ J := Finset.singleton_subset_iff.mpr h0
      exact le_max_of_le_left
        ((subfamilyOptLowerFrameBound_repeatedUnitFrameOneD_singleton 0).symm.trans_le
          (subfamilyOptLowerFrameBound_mono repeatedUnitFrameOneD hsub))
    · have h0c : (0 : Fin 2) ∈ Jᶜ := Finset.mem_compl.mpr h0
      have hsub : ({0} : Finset (Fin 2)) ⊆ Jᶜ := Finset.singleton_subset_iff.mpr h0c
      exact le_max_of_le_right
        ((subfamilyOptLowerFrameBound_repeatedUnitFrameOneD_singleton 0).symm.trans_le
          (subfamilyOptLowerFrameBound_mono repeatedUnitFrameOneD hsub))

/-- For `repeatedUnitFrameOneD`, equality `A_{|·|} = 2 * σ ^ 2` holds (Section 3.3, line 740). -/
theorem phaseOptLowerBound_repeatedUnitFrameOneD :
    phaseOptLowerBound repeatedUnitFrameOneD =
      2 * (optStrongComplementConst repeatedUnitFrameOneD) ^ 2 := by
  rw [optStrongComplementConst_repeatedUnitFrameOneD]
  refine le_antisymm ?_ ?_
  · simpa [optStrongComplementConst_repeatedUnitFrameOneD] using
      phaseOptLowerBound_le_two_mul_sq repeatedUnitFrameOneD
  · refine le_phaseOptLowerBound fun x y ↦ ?_
    have hprod : ∀ i : Fin 2, ⟪x, repeatedUnitFrameOneD i⟫_ℝ * ⟪y, repeatedUnitFrameOneD i⟫_ℝ =
        x 0 * y 0 := by
      intro i
      rw [real_inner_comm (repeatedUnitFrameOneD i) x,
        real_inner_comm (repeatedUnitFrameOneD i) y, inner_repeatedUnitFrameOneD,
        inner_repeatedUnitFrameOneD]
    rcases le_total 0 (x 0 * y 0) with hpos | hneg
    · have hsame : sameSignSet repeatedUnitFrameOneD x y = Finset.univ := by
        ext i
        simp [mem_sameSignSet_iff, hprod i, hpos]
      rw [phasePairOptLowerBoundAt_def, hsame,
        subfamilyOptLowerFrameBound_repeatedUnitFrameOneD_univ]
      norm_num
    · have hopp : oppSignSet repeatedUnitFrameOneD x y = Finset.univ := by
        ext i
        simp [mem_oppSignSet_iff, hprod i, hneg]
      rw [phasePairOptLowerBoundAt_def, hopp,
        subfamilyOptLowerFrameBound_repeatedUnitFrameOneD_univ]
      norm_num

/-- The Mercedes-Benz unit norm tight frame of three vectors in `ℝ²`, realizing equality
`A_{|·|} = σ ^ 2` (Section 3.3, line 740). -/
noncomputable def mercedesBenzFrameTwoD : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![(1 : ℝ), 0]
  | 1 => WithLp.toLp 2 ![-(1 / 2 : ℝ), Real.sqrt 3 / 2]
  | 2 => WithLp.toLp 2 ![-(1 / 2 : ℝ), -(Real.sqrt 3 / 2)]

private lemma inner_mercedesBenzFrameTwoD_zero (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪mercedesBenzFrameTwoD 0, x⟫_ℝ = x 0 := by
  simp [mercedesBenzFrameTwoD, PiLp.inner_apply, Fin.sum_univ_two]

private lemma inner_mercedesBenzFrameTwoD_one (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪mercedesBenzFrameTwoD 1, x⟫_ℝ = -(1 / 2 : ℝ) * x 0 + (Real.sqrt 3 / 2) * x 1 := by
  simp [mercedesBenzFrameTwoD, PiLp.inner_apply, Fin.sum_univ_two]
  ring

private lemma inner_mercedesBenzFrameTwoD_two (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪mercedesBenzFrameTwoD 2, x⟫_ℝ = -(1 / 2 : ℝ) * x 0 - (Real.sqrt 3 / 2) * x 1 := by
  simp [mercedesBenzFrameTwoD, PiLp.inner_apply, Fin.sum_univ_two]
  ring

private lemma norm_sq_twoD (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs]

private lemma mb_sum_zero_one (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪mercedesBenzFrameTwoD 0, x⟫_ℝ ^ 2 + ⟪mercedesBenzFrameTwoD 1, x⟫_ℝ ^ 2 =
      (1 / 2 : ℝ) * ‖x‖ ^ 2 + ((Real.sqrt 3 / 2) * x 0 - (1 / 2 : ℝ) * x 1) ^ 2 := by
  rw [inner_mercedesBenzFrameTwoD_zero, inner_mercedesBenzFrameTwoD_one, norm_sq_twoD]
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma mb_sum_zero_two (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪mercedesBenzFrameTwoD 0, x⟫_ℝ ^ 2 + ⟪mercedesBenzFrameTwoD 2, x⟫_ℝ ^ 2 =
      (1 / 2 : ℝ) * ‖x‖ ^ 2 + ((Real.sqrt 3 / 2) * x 0 + (1 / 2 : ℝ) * x 1) ^ 2 := by
  rw [inner_mercedesBenzFrameTwoD_zero, inner_mercedesBenzFrameTwoD_two, norm_sq_twoD]
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma mb_sum_one_two (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪mercedesBenzFrameTwoD 1, x⟫_ℝ ^ 2 + ⟪mercedesBenzFrameTwoD 2, x⟫_ℝ ^ 2 =
      (1 / 2 : ℝ) * ‖x‖ ^ 2 + x 1 ^ 2 := by
  rw [inner_mercedesBenzFrameTwoD_one, inner_mercedesBenzFrameTwoD_two, norm_sq_twoD]
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma subfamilyOptLowerFrameBound_mb_zero_one :
    subfamilyOptLowerFrameBound mercedesBenzFrameTwoD ({0, 1} : Finset (Fin 3)) = 1 / 2 := by
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2]
  have hu_norm : ‖u‖ ^ 2 = 1 := by
    rw [norm_sq_twoD]
    have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith
  refine le_antisymm ?_ ?_
  · have hspec := subfamilyOptLowerFrameBound_spec mercedesBenzFrameTwoD ({0, 1} : Finset (Fin 3)) u
    have hpair : ∑ i ∈ ({0, 1} : Finset (Fin 3)), ⟪mercedesBenzFrameTwoD i, u⟫_ℝ ^ 2 =
        ⟪mercedesBenzFrameTwoD 0, u⟫_ℝ ^ 2 + ⟪mercedesBenzFrameTwoD 1, u⟫_ℝ ^ 2 :=
      Finset.sum_pair (by decide)
    rw [hpair, mb_sum_zero_one, hu_norm, mul_one, mul_one] at hspec
    have hu_null : (Real.sqrt 3 / 2) * u 0 - (1 / 2 : ℝ) * u 1 = 0 := by
      simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [hu_null, zero_pow (by norm_num), add_zero] at hspec
    exact hspec
  · refine optLowerFrameBound_le_of_forall fun x ↦ ?_
    simp only [subfamily_apply]
    rw [Finset.sum_coe_sort ({0, 1} : Finset (Fin 3))
      (fun i ↦ ⟪mercedesBenzFrameTwoD i, x⟫_ℝ ^ 2), Finset.sum_pair (by decide), mb_sum_zero_one]
    nlinarith [sq_nonneg ((Real.sqrt 3 / 2) * x 0 - (1 / 2 : ℝ) * x 1)]

private lemma subfamilyOptLowerFrameBound_mb_zero_two :
    subfamilyOptLowerFrameBound mercedesBenzFrameTwoD ({0, 2} : Finset (Fin 3)) = 1 / 2 := by
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, -(Real.sqrt 3 / 2)]
  have hu_norm : ‖u‖ ^ 2 = 1 := by
    rw [norm_sq_twoD]
    have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith
  refine le_antisymm ?_ ?_
  · have hspec := subfamilyOptLowerFrameBound_spec mercedesBenzFrameTwoD ({0, 2} : Finset (Fin 3)) u
    have hpair : ∑ i ∈ ({0, 2} : Finset (Fin 3)), ⟪mercedesBenzFrameTwoD i, u⟫_ℝ ^ 2 =
        ⟪mercedesBenzFrameTwoD 0, u⟫_ℝ ^ 2 + ⟪mercedesBenzFrameTwoD 2, u⟫_ℝ ^ 2 :=
      Finset.sum_pair (by decide)
    rw [hpair, mb_sum_zero_two, hu_norm, mul_one, mul_one] at hspec
    have hu_null : (Real.sqrt 3 / 2) * u 0 + (1 / 2 : ℝ) * u 1 = 0 := by
      simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [hu_null, zero_pow (by norm_num), add_zero] at hspec
    exact hspec
  · refine optLowerFrameBound_le_of_forall fun x ↦ ?_
    simp only [subfamily_apply]
    rw [Finset.sum_coe_sort ({0, 2} : Finset (Fin 3))
      (fun i ↦ ⟪mercedesBenzFrameTwoD i, x⟫_ℝ ^ 2), Finset.sum_pair (by decide), mb_sum_zero_two]
    nlinarith [sq_nonneg ((Real.sqrt 3 / 2) * x 0 + (1 / 2 : ℝ) * x 1)]

private lemma subfamilyOptLowerFrameBound_mb_one_two :
    subfamilyOptLowerFrameBound mercedesBenzFrameTwoD ({1, 2} : Finset (Fin 3)) = 1 / 2 := by
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hu_norm : ‖u‖ ^ 2 = 1 := by
    rw [norm_sq_twoD]
    simp [u]
  refine le_antisymm ?_ ?_
  · have hspec := subfamilyOptLowerFrameBound_spec mercedesBenzFrameTwoD ({1, 2} : Finset (Fin 3)) u
    have hpair : ∑ i ∈ ({1, 2} : Finset (Fin 3)), ⟪mercedesBenzFrameTwoD i, u⟫_ℝ ^ 2 =
        ⟪mercedesBenzFrameTwoD 1, u⟫_ℝ ^ 2 + ⟪mercedesBenzFrameTwoD 2, u⟫_ℝ ^ 2 :=
      Finset.sum_pair (by decide)
    rw [hpair, mb_sum_one_two, hu_norm, mul_one, mul_one] at hspec
    have hu_null : u 1 = 0 := by simp [u]
    rw [hu_null, zero_pow (by norm_num), add_zero] at hspec
    exact hspec
  · refine optLowerFrameBound_le_of_forall fun x ↦ ?_
    simp only [subfamily_apply]
    rw [Finset.sum_coe_sort ({1, 2} : Finset (Fin 3))
      (fun i ↦ ⟪mercedesBenzFrameTwoD i, x⟫_ℝ ^ 2), Finset.sum_pair (by decide), mb_sum_one_two]
    nlinarith [sq_nonneg (x 1)]

private lemma one_half_le_subfamilyOptLowerFrameBound_mb_of_two_le_card {S : Finset (Fin 3)}
    (hcard : 2 ≤ S.card) :
    (1 / 2 : ℝ) ≤ subfamilyOptLowerFrameBound mercedesBenzFrameTwoD S := by
  have hsub : ({0, 1} : Finset (Fin 3)) ⊆ S ∨ ({0, 2} : Finset (Fin 3)) ⊆ S ∨
      ({1, 2} : Finset (Fin 3)) ⊆ S := by
    by_cases h0 : (0 : Fin 3) ∈ S
    · by_cases h1 : (1 : Fin 3) ∈ S
      · exact Or.inl (Finset.insert_subset h0 (Finset.singleton_subset_iff.mpr h1))
      · have h2 : (2 : Fin 3) ∈ S := by
          by_contra h2
          have hsub0 : S ⊆ {0} := by
            intro i hi
            fin_cases i
            · simp
            · exact absurd hi h1
            · exact absurd hi h2
          have hle := Finset.card_le_card hsub0
          simp at hle
          omega
        exact Or.inr (Or.inl (Finset.insert_subset h0 (Finset.singleton_subset_iff.mpr h2)))
    · have hsub12 : S ⊆ {1, 2} := by
        intro i hi
        fin_cases i
        · exact absurd hi h0
        · simp
        · simp
      have h12 : S = {1, 2} :=
        Finset.eq_of_subset_of_card_le hsub12 (by simpa using hcard)
      exact Or.inr (Or.inr (by simp [h12]))
  rcases hsub with h | h | h
  · exact subfamilyOptLowerFrameBound_mb_zero_one.symm.trans_le
      (subfamilyOptLowerFrameBound_mono mercedesBenzFrameTwoD h)
  · exact subfamilyOptLowerFrameBound_mb_zero_two.symm.trans_le
      (subfamilyOptLowerFrameBound_mono mercedesBenzFrameTwoD h)
  · exact subfamilyOptLowerFrameBound_mb_one_two.symm.trans_le
      (subfamilyOptLowerFrameBound_mono mercedesBenzFrameTwoD h)

/-- For `mercedesBenzFrameTwoD`, `optStrongComplementConst mercedesBenzFrameTwoD = 1 / √2`. -/
theorem optStrongComplementConst_mercedesBenzFrameTwoD :
    optStrongComplementConst mercedesBenzFrameTwoD = 1 / Real.sqrt 2 := by
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  refine le_antisymm ?_ ?_
  · have hcomp :=
      (hasStrongComplementProperty_iff.mp
        (hasStrongComplementProperty_optStrongComplementConst mercedesBenzFrameTwoD)).2 {0}
    have hcompl : ({0} : Finset (Fin 3))ᶜ = {1, 2} := by
      ext i
      fin_cases i <;> simp
    have hzero : subfamilyOptLowerFrameBound mercedesBenzFrameTwoD ({0} : Finset (Fin 3)) = 0 := by
      let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
      have hv_norm : ‖v‖ ^ 2 = 1 := by
        rw [norm_sq_twoD]
        simp [v]
      refine le_antisymm ?_ (subfamilyOptLowerFrameBound_nonneg _ _)
      have hspec := subfamilyOptLowerFrameBound_spec mercedesBenzFrameTwoD ({0} : Finset (Fin 3)) v
      rw [Finset.sum_singleton, inner_mercedesBenzFrameTwoD_zero, hv_norm, mul_one] at hspec
      have hv0 : v 0 = 0 := by simp [v]
      rw [hv0, zero_pow (by norm_num)] at hspec
      exact hspec
    rw [hcompl, hzero, subfamilyOptLowerFrameBound_mb_one_two,
      max_eq_right (by norm_num)] at hcomp
    have hsq :
        (optStrongComplementConst mercedesBenzFrameTwoD) ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
      exact hcomp
    have habs := sq_le_sq.mp hsq
    rw [abs_of_nonneg (optStrongComplementConst_nonneg _), abs_of_pos (by positivity)] at habs
    exact habs
  · refine le_optStrongComplementConst
      (hasStrongComplementProperty_iff.mpr ⟨by positivity, fun J ↦ ?_⟩)
    rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
    have hsum : J.card + Jᶜ.card = 3 := by
      rw [Finset.card_add_card_compl, Fintype.card_fin]
    by_cases hJ : 2 ≤ J.card
    · exact le_max_of_le_left (one_half_le_subfamilyOptLowerFrameBound_mb_of_two_le_card hJ)
    · have hJc : 2 ≤ Jᶜ.card := by omega
      exact le_max_of_le_right (one_half_le_subfamilyOptLowerFrameBound_mb_of_two_le_card hJc)

/-- For `mercedesBenzFrameTwoD`, equality `A_{|·|} = σ ^ 2` holds (Section 3.3, line 740). -/
theorem phaseOptLowerBound_mercedesBenzFrameTwoD :
    phaseOptLowerBound mercedesBenzFrameTwoD =
      (optStrongComplementConst mercedesBenzFrameTwoD) ^ 2 := by
  refine le_antisymm ?_ (optStrongComplementConst_sq_le_phaseOptLowerBound mercedesBenzFrameTwoD)
  let x : EuclideanSpace ℝ (Fin 2) := mercedesBenzFrameTwoD 0
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hx0 : x 0 = 1 := by simp [x, mercedesBenzFrameTwoD]
  have hx1 : x 1 = 0 := by simp [x, mercedesBenzFrameTwoD]
  have hy0 : y 0 = 0 := by simp [y]
  have hy1 : y 1 = 1 := by simp [y]
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsame : sameSignSet mercedesBenzFrameTwoD x y = {0, 2} := by
    ext i
    fin_cases i
    · simp only [mem_sameSignSet_iff, Finset.mem_insert, Finset.mem_singleton]
      rw [real_inner_comm _ x, real_inner_comm _ y]
      simp only [Fin.zero_eta, inner_mercedesBenzFrameTwoD_zero, hx0, hy0, mul_zero, le_refl,
        true_or]
    · simp only [mem_sameSignSet_iff, Finset.mem_insert, Finset.mem_singleton]
      rw [real_inner_comm _ x, real_inner_comm _ y]
      simp only [Fin.mk_one, inner_mercedesBenzFrameTwoD_one, hx0, hx1, hy0, hy1]
      constructor
      · intro h
        exfalso
        nlinarith
      · intro h
        rcases h with h | h <;> simp at h
    · simp only [mem_sameSignSet_iff, Finset.mem_insert, Finset.mem_singleton]
      rw [real_inner_comm _ x, real_inner_comm _ y]
      simp only [Fin.reduceFinMk, inner_mercedesBenzFrameTwoD_two, hx0, hx1, hy0, hy1]
      refine ⟨fun _ ↦ Or.inr trivial, fun _ ↦ ?_⟩
      nlinarith
  have hopp : oppSignSet mercedesBenzFrameTwoD x y = {0, 1} := by
    ext i
    fin_cases i
    · simp only [mem_oppSignSet_iff, Finset.mem_insert, Finset.mem_singleton]
      rw [real_inner_comm _ x, real_inner_comm _ y]
      simp only [Fin.zero_eta, inner_mercedesBenzFrameTwoD_zero, hx0, hy0, mul_zero, le_refl,
        true_or]
    · simp only [mem_oppSignSet_iff, Finset.mem_insert, Finset.mem_singleton]
      rw [real_inner_comm _ x, real_inner_comm _ y]
      simp only [Fin.mk_one, inner_mercedesBenzFrameTwoD_one, hx0, hx1, hy0, hy1]
      refine ⟨fun _ ↦ Or.inr trivial, fun _ ↦ ?_⟩
      nlinarith
    · simp only [mem_oppSignSet_iff, Finset.mem_insert, Finset.mem_singleton]
      rw [real_inner_comm _ x, real_inner_comm _ y]
      simp only [Fin.reduceFinMk, inner_mercedesBenzFrameTwoD_two, hx0, hx1, hy0, hy1]
      constructor
      · intro h
        exfalso
        nlinarith
      · intro h
        rcases h with h | h <;> simp at h
  calc phaseOptLowerBound mercedesBenzFrameTwoD
      ≤ phasePairOptLowerBoundAt mercedesBenzFrameTwoD x y :=
        phaseOptLowerBound_le mercedesBenzFrameTwoD x y
    _ = 1 / 2 := by
        rw [phasePairOptLowerBoundAt_def, hsame, hopp,
          subfamilyOptLowerFrameBound_mb_zero_two, subfamilyOptLowerFrameBound_mb_zero_one,
          max_self]
    _ = (optStrongComplementConst mercedesBenzFrameTwoD) ^ 2 := by
        rw [optStrongComplementConst_mercedesBenzFrameTwoD, div_pow, one_pow,
          Real.sq_sqrt zero_le_two]

end SharpnessExamples

/-! ### Unified Theorem 1: Optimal Lower Lipschitz Bounds for ReLU and Saturation -/

section TheoremOne

/-- **Theorem 1 (i)** (`\label{E:relu}`, lines 205–214): For any frame `(Φ i)_{i ∈ Fin m}` of
`EuclideanSpace ℝ (Fin n)` and bias `α : Fin m → ℝ` such that `reluLayer Φ α` is injective, its
optimal lower Lipschitz bound satisfies `(1 / 2) * √A_α ≤ κ_L ≤ √A_α`. -/
theorem theorem_one_relu
    {n m : ℕ} [NeZero n] (Φ : Fin m → EuclideanSpace ℝ (Fin n))
    (hΦ : FiniteFrame.IsFrame ℝ Φ) (α : Fin m → ℝ)
    (hinj : Function.Injective (reluLayer Φ α)) :
    (1 / 2 : ℝ) * Real.sqrt (reluOptLowerBound Φ α) ≤ optLowerLip (reluLayer Φ α) ∧
      optLowerLip (reluLayer Φ α) ≤ Real.sqrt (reluOptLowerBound Φ α) :=
  optLowerLip_reluLayer_bounds Φ hΦ α hinj

/-- **Theorem 1 (ii)** (`\label{E:sat}`, lines 205–218): For any frame `(Φ i)_{i ∈ Fin m}` of
`EuclideanSpace ℝ (Fin n)` and saturation level `lam > 0` such that `satMeasure Φ lam` is
injective on the closed unit ball, its optimal lower Lipschitz bound on the closed unit ball
satisfies `min ((1 / 2) * √A_λ) λ ≤ κ_L ≤ √A_λ`. -/
theorem theorem_one_sat
    {n m : ℕ} [NeZero n] (Φ : Fin m → EuclideanSpace ℝ (Fin n))
    (hΦ : FiniteFrame.IsFrame ℝ Φ) {lam : ℝ} (hlam : 0 < lam)
    (hinj : Set.InjOn (satMeasure Φ lam) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) :
    min ((1 / 2 : ℝ) * Real.sqrt (satOptLowerBound Φ lam)) lam ≤
        optLowerLipOn (satMeasure Φ lam) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ∧
      optLowerLipOn (satMeasure Φ lam) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ≤
        Real.sqrt (satOptLowerBound Φ lam) :=
  optLowerLipOn_satMeasure_bounds Φ hΦ hlam hinj

end TheoremOne

end Papers.arxiv_2502_09898
