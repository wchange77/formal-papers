module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rosa M. Fernández-Alcalá, José D.
   Jiménez-López, Nicolas Le Bihan, Clive Cheong Took, "An Optimal Linear Fusion Estimation
   Algorithm of Reduced Dimension for T-Proper Systems with Multiple Packet Dropouts",
   arXiv:2410.14378 (v1), https://arxiv.org/abs/2410.14378, DOI:
   https://doi.org/10.3390/s23084047. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14378.StateSpace
import Mathlib.Probability.Independence.Integration

/-!
# Second-Order Recursions and Causal Independence for `arXiv:2410.14378v1`

This module establishes the single-sided expectation factorization lemmas, past-measurability
independence bridges, causal noise orthogonality relations, and second-order pseudo-correlation
recursions `\eqref{D local filter}`, `\eqref{Dxy}`, and `\eqref{Dy}` for the multi-sensor
tessarine state-space model with multiple packet dropouts in `arXiv:2410.14378v1`.

## Source correspondence

Source: `template.tex` (`arXiv:2410.14378v1`).

- Noise covariance definitions (`template.tex:483`): `matBarQ`, `matVecR`, `matVecS`.
- State recursion `\eqref{D local filter}` (`template.tex:690`): `gammaBarX`, `gammaBarX_succ`.
- Cross-covariance recursion `\eqref{Dxy}` (`template.tex:731-732`, `1190`): `gammaBarXY`,
  `gammaBarXY_one`, `gammaBarXY_succ_succ_prev`, `gammaBarXY_succ_succ`.
- Observation covariance recursion `\eqref{Dy}` (`template.tex:709-714, 738-740`): `gammaVecY`,
  `matPsi1`, `matPsi2`, `matPsi3`, `gammaVecY_one`, `gammaVecY_succ_succ`.
- Centered dropout operator (`template.tex:1176`): `matDeltaDK`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix Kronecker

namespace Papers.arxiv_2410_14378

section SingleSidedFactorization

variable {Ω ι κ : Type*} [MeasurableSpace Ω]

private lemma complete_tessarine_aux : CompleteSpace Tessarine := by
  have : Module.Finite ℝ Tessarine := Module.Finite.of_basis (Multicomplex.standardBasis ℝ 2)
  exact FiniteDimensional.completeSpace ℝ Tessarine

/-- `IsL2` closure under sandwiched real random diagonal multiplication `U diag(g) V *ᵥ X`
with `|g ω i| ≤ C` almost surely. -/
theorem IsL2.sandwich_real_mulVec [Fintype ι] [DecidableEq ι] {α γ : Type*} [Fintype γ]
    {P : Measure Ω} (U : Matrix α ι Tessarine) (V : Matrix ι γ Tessarine)
    {g : Ω → ι → ℝ} {X : Ω → γ → Tessarine}
    (hg_meas : ∀ i, AEStronglyMeasurable (fun ω ↦ g ω i) P)
    (hg_bdd : ∀ i, ∃ C : ℝ, ∀ᵐ ω ∂P, |g ω i| ≤ C)
    (hX : IsL2 P X) :
    IsL2 P (fun ω ↦ (U * Matrix.diagonal (fun i ↦ algebraMap ℝ Tessarine (g ω i)) * V) *ᵥ X ω) := by
  have hVX : IsL2 P (fun ω ↦ V *ᵥ X ω) := hX.mulVec V
  have hdiag : IsL2 P
      (fun ω ↦ Matrix.diagonal (fun i ↦ algebraMap ℝ Tessarine (g ω i)) *ᵥ (V *ᵥ X ω)) := by
    intro i
    obtain ⟨C, hC⟩ := hg_bdd i
    have hcont : Continuous (algebraMap ℝ Tessarine) := by
      have hfun : (algebraMap ℝ Tessarine : ℝ → Tessarine) = fun r ↦ r • (1 : Tessarine) := by
        funext r; exact Algebra.algebraMap_eq_smul_one r
      rw [hfun]; fun_prop
    have hmeas : AEStronglyMeasurable
        (fun ω ↦ algebraMap ℝ Tessarine (g ω i) * (V *ᵥ X ω) i) P :=
      continuous_mul.comp_aestronglyMeasurable₂ (hcont.comp_aestronglyMeasurable (hg_meas i))
        (hVX i).aestronglyMeasurable
    refine ((hVX i).norm.const_mul (max C 0)).mono'
      (by simpa [Matrix.mulVec_diagonal] using hmeas) ?_
    filter_upwards [hC] with ω hω
    simp only [Matrix.mulVec_diagonal, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hω.trans (le_max_left C 0)) (norm_nonneg _)
  have hrew : (fun ω ↦ (U * Matrix.diagonal (fun i ↦ algebraMap ℝ Tessarine (g ω i)) * V) *ᵥ
      X ω) = fun ω ↦ U *ᵥ (Matrix.diagonal (fun i ↦ algebraMap ℝ Tessarine (g ω i)) *ᵥ
      (V *ᵥ X ω)) := by
    funext ω; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [hrew]
  exact hdiag.mulVec U

/-- Single-sided factorization of `pseudoCorr` when a real diagonal random multiplier `g` is
independent of `(X, Y)`:
`Γ_{(diag(g) X) Y} = diag(E[g]) * Γ_{X Y}`. -/
theorem pseudoCorr_diag_left_of_indep [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {g : Ω → ι → ℝ} {X : Ω → ι → Tessarine} {Y : Ω → κ → Tessarine}
    (hg_meas : ∀ i, AEStronglyMeasurable (fun ω ↦ g ω i) P)
    (hX : ∀ i, AEStronglyMeasurable (fun ω ↦ X ω i) P)
    (hY : ∀ j, AEStronglyMeasurable (fun ω ↦ Y ω j) P)
    (hind : ∀ i j, (fun ω ↦ g ω i) ⟂ᵢ[P] (fun ω ↦ X ω i * star (Y ω j))) :
    pseudoCorr P
      (fun ω ↦ Matrix.diagonal (fun i ↦ algebraMap ℝ Tessarine (g ω i)) *ᵥ X ω) Y =
      Matrix.diagonal (fun i ↦ algebraMap ℝ Tessarine (∫ ω, g ω i ∂P)) *
        pseudoCorr P X Y := by
  have : CompleteSpace Tessarine := complete_tessarine_aux
  refine Matrix.ext fun i j ↦ ?_
  simp only [pseudoCorr_apply, Matrix.mulVec_diagonal, Matrix.diagonal_mul]
  have hentry : ∀ ω,
      algebraMap ℝ Tessarine (g ω i) * X ω i * star (Y ω j) =
        g ω i • (X ω i * star (Y ω j)) := fun ω ↦ by
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mul_assoc]
  simp_rw [hentry]
  have hXY : AEStronglyMeasurable (fun ω ↦ X ω i * star (Y ω j)) P :=
    continuous_mul.comp_aestronglyMeasurable₂ (hX i)
      (continuous_star.comp_aestronglyMeasurable (hY j))
  rw [(hind i j).integral_fun_smul_eq_smul_integral (hg_meas i) hXY,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

/-- Sandwiched single-sided factorization for `U diag(g) V X` against `Y`:
`Γ_{(U diag(g) V X) Y} = (U diag(E[g]) V) * Γ_{X Y}`. -/
theorem pseudoCorr_sandwich_left_of_indep [Fintype ι] [DecidableEq ι]
    {α β γ : Type*} [Fintype γ] {P : Measure Ω}
    (U : Matrix α ι Tessarine) (V : Matrix ι γ Tessarine)
    {g : Ω → ι → ℝ} {X : Ω → γ → Tessarine} {Y : Ω → β → Tessarine}
    (hg_meas : ∀ i, AEStronglyMeasurable (fun ω ↦ g ω i) P)
    (hg_bdd : ∀ i, ∃ C : ℝ, ∀ᵐ ω ∂P, |g ω i| ≤ C)
    (hX : IsL2 P X) (hY : IsL2 P Y)
    (hind : ∀ i j, (fun ω ↦ g ω i) ⟂ᵢ[P] (fun ω ↦ (V *ᵥ X ω) i * star (Y ω j))) :
    pseudoCorr P
      (fun ω ↦ (U * Matrix.diagonal (fun i ↦ algebraMap ℝ Tessarine (g ω i)) * V) *ᵥ X ω) Y =
      (U * Matrix.diagonal (fun i ↦ algebraMap ℝ Tessarine (∫ ω, g ω i ∂P)) * V) *
        pseudoCorr P X Y := by
  have hVX : IsL2 P (fun ω ↦ V *ᵥ X ω) := hX.mulVec V
  have hdiagX : IsL2 P
      (fun ω ↦ Matrix.diagonal (fun i ↦ algebraMap ℝ Tessarine (g ω i)) *ᵥ (V *ᵥ X ω)) := by
    have h1 := hVX.sandwich_real_mulVec (1 : Matrix ι ι Tessarine) (1 : Matrix ι ι Tessarine)
      hg_meas hg_bdd
    simpa [Matrix.one_mul, Matrix.mul_one] using h1
  have hrew : (fun ω ↦ (U * Matrix.diagonal (fun i ↦ algebraMap ℝ Tessarine (g ω i)) * V) *ᵥ
      X ω) = fun ω ↦ U *ᵥ (Matrix.diagonal (fun i ↦ algebraMap ℝ Tessarine (g ω i)) *ᵥ
      (V *ᵥ X ω)) := by
    funext ω; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [hrew, pseudoCorr_mulVec_left U hdiagX hY,
    pseudoCorr_diag_left_of_indep hg_meas (fun i ↦ (hVX i).aestronglyMeasurable)
      (fun j ↦ (hY j).aestronglyMeasurable) hind,
    pseudoCorr_mulVec_left V hX hY, Matrix.mul_assoc, Matrix.mul_assoc]

/-- Sandwiched single-sided factorization on the right:
`Γ_{X (U diag(g) V Y)} = Γ_{X Y} * (U diag(E[g]) V)ᴴ`. -/
theorem pseudoCorr_sandwich_right_of_indep [Fintype ι] [DecidableEq ι]
    {α β γ : Type*} [Fintype γ] {P : Measure Ω}
    (U : Matrix α ι Tessarine) (V : Matrix ι γ Tessarine)
    {g : Ω → ι → ℝ} {X : Ω → β → Tessarine} {Y : Ω → γ → Tessarine}
    (hg_meas : ∀ i, AEStronglyMeasurable (fun ω ↦ g ω i) P)
    (hg_bdd : ∀ i, ∃ C : ℝ, ∀ᵐ ω ∂P, |g ω i| ≤ C)
    (hX : IsL2 P X) (hY : IsL2 P Y)
    (hind : ∀ i j, (fun ω ↦ g ω i) ⟂ᵢ[P] (fun ω ↦ (V *ᵥ Y ω) i * star (X ω j))) :
    pseudoCorr P X
      (fun ω ↦ (U * Matrix.diagonal (fun i ↦ algebraMap ℝ Tessarine (g ω i)) * V) *ᵥ Y ω) =
      pseudoCorr P X Y *
        (U * Matrix.diagonal (fun i ↦ algebraMap ℝ Tessarine (∫ ω, g ω i ∂P)) * V)ᴴ := by
  have hL := pseudoCorr_sandwich_left_of_indep U V hg_meas hg_bdd hY hX hind
  have hDY := hY.sandwich_real_mulVec U V hg_meas hg_bdd
  have hH := congrArg Matrix.conjTranspose hL
  rw [pseudoCorr_conjTranspose hDY hX, Matrix.conjTranspose_mul,
    pseudoCorr_conjTranspose hY hX] at hH
  exact hH

end SingleSidedFactorization

namespace TessarinePacketDropoutModel

section PastMeasurabilityAndIndependence

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {R ι : Type*} [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι]

/-- Product measurable space of past Bernoulli variables (`< t`) and all signal/noise processes
`(x(0), u, v)`. -/
abbrev PastSignalsSpace (R ι : Type*) (t : ℕ) :=
  ({k : ℕ // k < t} × R × Fin 4 × ι → ℝ) ×
    ((ι → Tessarine) × (ℕ → ι → Tessarine) × (R → ℕ → ι → Tessarine))

/-- The combined past-dropout and signal-noise random variable at time `t`. -/
noncomputable def pastAndSignals (M : TessarinePacketDropoutModel P R ι) (t : ℕ) :
    Ω → PastSignalsSpace R ι t :=
  fun ω ↦
    (fun idx : {k : ℕ // k < t} × R × Fin 4 × ι ↦ M.vecGammaReal idx.1.val ω idx.2,
     (M.x0 ω, fun s ↦ M.u s ω, fun r s ↦ M.v r s ω))

/-- A random variable `X` is past-measurable at time `t` if it factors measurably through
`(γ(< t), x(0), u, v)`, hence is independent of `γ(t)`. -/
def IsPastMeasurable (M : TessarinePacketDropoutModel P R ι) (t : ℕ)
    {α : Type*} [MeasurableSpace α] (X : Ω → α) : Prop :=
  ∃ φ : PastSignalsSpace R ι t → α, Measurable φ ∧ X = φ ∘ M.pastAndSignals t

/-- `IsPastMeasurable` is monotone in time `t ≤ t'`. -/
theorem IsPastMeasurable.mono {M : TessarinePacketDropoutModel P R ι} {t t' : ℕ} (h : t ≤ t')
    {α : Type*} [MeasurableSpace α] {X : Ω → α} (hX : M.IsPastMeasurable t X) :
    M.IsPastMeasurable t' X := by
  rcases hX with ⟨φ, hφ, rfl⟩
  let restrict : PastSignalsSpace R ι t' → PastSignalsSpace R ι t :=
    fun p ↦ (fun idx ↦ p.1 (⟨idx.1.val, Nat.lt_of_lt_of_le idx.1.property h⟩, idx.2), p.2)
  have hres : Measurable restrict := by
    refine Measurable.prodMk ?_ measurable_snd
    exact Measurable.of_eval fun idx ↦ (measurable_pi_apply _).comp measurable_fst
  exact ⟨φ ∘ restrict, hφ.comp hres, rfl⟩

/-- `state s` is past-measurable at any time `t`. -/
theorem isPastMeasurable_state (M : TessarinePacketDropoutModel P R ι) (t s : ℕ) :
    M.IsPastMeasurable t (M.state s) := by
  refine ⟨fun p ↦ stateFromSignals M.F s p.2,
    (measurable_stateFromSignals M.F s).comp measurable_snd, ?_⟩
  funext ω
  exact (M.stateFromSignals_eq s ω).symm

/-- `augVec (state s)` is past-measurable at any time `t`. -/
theorem isPastMeasurable_augState (M : TessarinePacketDropoutModel P R ι) (t s : ℕ) :
    M.IsPastMeasurable t (fun ω ↦ augVec (M.state s ω)) := by
  rcases M.isPastMeasurable_state t s with ⟨φ, hφ, hEq⟩
  refine ⟨fun p ↦ augVec (φ p), (measurable_augVec ι).comp hφ, ?_⟩
  funext ω
  exact congrArg augVec (congrFun hEq ω)

/-- `u s` is past-measurable at any time `t`. -/
theorem isPastMeasurable_u (M : TessarinePacketDropoutModel P R ι) (t s : ℕ) :
    M.IsPastMeasurable t (M.u s) :=
  ⟨fun p ↦ p.2.2.1 s,
    (measurable_pi_apply s).comp (measurable_fst.comp (measurable_snd.comp measurable_snd)), rfl⟩

/-- `augVec (u s)` is past-measurable at any time `t`. -/
theorem isPastMeasurable_augU (M : TessarinePacketDropoutModel P R ι) (t s : ℕ) :
    M.IsPastMeasurable t (fun ω ↦ augVec (M.u s ω)) := by
  rcases M.isPastMeasurable_u t s with ⟨φ, hφ, hEq⟩
  refine ⟨fun p ↦ augVec (φ p), (measurable_augVec ι).comp hφ, ?_⟩
  funext ω
  exact congrArg augVec (congrFun hEq ω)

/-- `vecV s` is past-measurable at any time `t`. -/
theorem isPastMeasurable_vecV (M : TessarinePacketDropoutModel P R ι) (t s : ℕ) :
    M.IsPastMeasurable t (M.vecV s) := by
  refine ⟨fun p q ↦ augVec (p.2.2.2 q.1 s) q.2, ?_, rfl⟩
  refine Measurable.of_eval fun ⟨r, q⟩ ↦ ?_
  have hv : Measurable (fun p : PastSignalsSpace R ι t ↦ p.2.2.2 r s) :=
    (measurable_pi_apply s).comp
      ((measurable_pi_apply r).comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  exact (measurable_pi_apply q).comp ((measurable_augVec ι).comp hv)

/-- Deterministic matrix-vector multiplication preserves `IsPastMeasurable`. -/
theorem IsPastMeasurable.mulVec {M : TessarinePacketDropoutModel P R ι} {t : ℕ}
    {α β : Type*} [Fintype β] (A : Matrix α β Tessarine) {X : Ω → β → Tessarine}
    (hX : M.IsPastMeasurable t X) :
    M.IsPastMeasurable t (fun ω ↦ A *ᵥ X ω) := by
  rcases hX with ⟨φ, hφ, hEq⟩
  refine ⟨fun p ↦ A *ᵥ φ p, ?_, ?_⟩
  · refine Measurable.of_eval fun i ↦ ?_
    refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    exact measurable_const.mul ((measurable_pi_apply j).comp hφ)
  · funext ω
    exact congrArg (A *ᵥ ·) (congrFun hEq ω)

/-- Pointwise sum preserves `IsPastMeasurable`. -/
theorem IsPastMeasurable.add {M : TessarinePacketDropoutModel P R ι} {t : ℕ}
    {α : Type*} {X Y : Ω → α → Tessarine}
    (hX : M.IsPastMeasurable t X) (hY : M.IsPastMeasurable t Y) :
    M.IsPastMeasurable t (fun ω ↦ X ω + Y ω) := by
  rcases hX with ⟨φX, hφX, hEqX⟩
  rcases hY with ⟨φY, hφY, hEqY⟩
  refine ⟨fun p ↦ φX p + φY p, measurable_add_vec hφX hφY, ?_⟩
  funext ω
  exact congrArg₂ (· + ·) (congrFun hEqX ω) (congrFun hEqY ω)

/-- Pointwise difference preserves `IsPastMeasurable`. -/
theorem IsPastMeasurable.sub {M : TessarinePacketDropoutModel P R ι} {t : ℕ}
    {α : Type*} {X Y : Ω → α → Tessarine}
    (hX : M.IsPastMeasurable t X) (hY : M.IsPastMeasurable t Y) :
    M.IsPastMeasurable t (fun ω ↦ X ω - Y ω) := by
  rcases hX with ⟨φX, hφX, hEqX⟩
  rcases hY with ⟨φY, hφY, hEqY⟩
  refine ⟨fun p ↦ φX p - φY p, ?_, ?_⟩
  · refine Measurable.of_eval fun i ↦ ?_
    exact ((measurable_pi_apply i).comp hφX).sub ((measurable_pi_apply i).comp hφY)
  · funext ω
    exact congrArg₂ (· - ·) (congrFun hEqX ω) (congrFun hEqY ω)

/-- The constant zero vector is past-measurable at any time `t`. -/
theorem isPastMeasurable_zero (M : TessarinePacketDropoutModel P R ι) (t : ℕ) (α : Type*) :
    M.IsPastMeasurable t (fun _ (_ : α) ↦ (0 : Tessarine)) :=
  ⟨fun _ _ ↦ 0, measurable_const, rfl⟩

/-- `vecZ s` is past-measurable at any time `t`. -/
theorem isPastMeasurable_vecZ (M : TessarinePacketDropoutModel P R ι) (t s : ℕ) :
    M.IsPastMeasurable t (M.vecZ s) := by
  have h : M.vecZ s = fun ω ↦ matC R ι *ᵥ augVec (M.state s ω) + M.vecV s ω :=
    funext (M.vecZ_eq s)
  rw [h]
  exact ((M.isPastMeasurable_augState t s).mulVec (matC R ι)).add (M.isPastMeasurable_vecV t s)

/-- `vecY s` is past-measurable at any time `t > s`. -/
theorem isPastMeasurable_vecY (M : TessarinePacketDropoutModel P R ι) {t s : ℕ} (hs : s < t) :
    M.IsPastMeasurable t (M.vecY s) := by
  refine ⟨fun p q ↦ augVec (availObsFromPast M.F t q.1 s hs p) q.2, ?_, ?_⟩
  · refine Measurable.of_eval fun ⟨r, q⟩ ↦ ?_
    exact (measurable_pi_apply q).comp
      ((measurable_augVec ι).comp (measurable_availObsFromPast M.F t r s hs))
  · funext ω ⟨r, q⟩
    change augVec (M.availObs r s ω) q =
      augVec (availObsFromPast M.F t r s hs (M.pastAndSignals t ω)) q
    rw [pastAndSignals, M.availObsFromPast_eq t r s hs ω]

/-- `obsK k hk s` is past-measurable at any time `t > s`. -/
theorem isPastMeasurable_obsK (M : TessarinePacketDropoutModel P R ι) (k : ℕ) (hk : k ≤ 4)
    {t s : ℕ} (hs : s < t) :
    M.IsPastMeasurable t (M.obsK k hk s) :=
  (M.isPastMeasurable_vecY hs).mulVec (matDeltaK k hk R ι)

/-- Independence bridge: any measurable function of `vecGammaReal t` is independent of
`(V *ᵥ X) i * star ((V' *ᵥ Y) j)` whenever `X` and `Y` are past-measurable at time `t`. -/
theorem indepFun_gamma_past_mul_star (M : TessarinePacketDropoutModel P R ι) (t : ℕ)
    {α β γ δ : Type*} [Fintype γ] [Fintype δ]
    (f : (R × Fin 4 × ι → ℝ) → ℝ) (hf : Measurable f)
    (V : Matrix α γ Tessarine) (V' : Matrix β δ Tessarine)
    {X : Ω → γ → Tessarine} {Y : Ω → δ → Tessarine}
    (hX : M.IsPastMeasurable t X) (hY : M.IsPastMeasurable t Y) (i : α) (j : β) :
    (fun ω ↦ f (M.vecGammaReal t ω)) ⟂ᵢ[P]
      (fun ω ↦ (V *ᵥ X ω) i * star ((V' *ᵥ Y ω) j)) := by
  rcases hX.mulVec V with ⟨φX, hφX, hEqX⟩
  rcases hY.mulVec V' with ⟨φY, hφY, hEqY⟩
  have hΨ : Measurable (fun p : PastSignalsSpace R ι t ↦ φX p i * star (φY p j)) :=
    ((measurable_pi_apply i).comp hφX).mul
      (continuous_star.measurable.comp ((measurable_pi_apply j).comp hφY))
  have hcomp := (M.indepFun_gammaAt_past_and_signals t).comp hf hΨ
  have hEq : (fun ω ↦ (V *ᵥ X ω) i * star ((V' *ᵥ Y ω) j)) =
      (fun p ↦ φX p i * star (φY p j)) ∘ M.pastAndSignals t := by
    funext ω
    change (V *ᵥ X ω) i * star ((V' *ᵥ Y ω) j) = φX (M.pastAndSignals t ω) i *
      star (φY (M.pastAndSignals t ω) j)
    rw [congrFun hEqX ω, congrFun hEqY ω]; rfl
  rw [hEq]
  exact hcomp

/-- Single-sided independence bridge without a matrix factor on `Y` (requiring no `Fintype β`). -/
theorem indepFun_gamma_past_mul_star_right (M : TessarinePacketDropoutModel P R ι) (t : ℕ)
    {α β γ : Type*} [Fintype γ]
    (f : (R × Fin 4 × ι → ℝ) → ℝ) (hf : Measurable f)
    (V : Matrix α γ Tessarine)
    {X : Ω → γ → Tessarine} {Y : Ω → β → Tessarine}
    (hX : M.IsPastMeasurable t X) (hY : M.IsPastMeasurable t Y) (i : α) (j : β) :
    (fun ω ↦ f (M.vecGammaReal t ω)) ⟂ᵢ[P]
      (fun ω ↦ (V *ᵥ X ω) i * star (Y ω j)) := by
  rcases hX.mulVec V with ⟨φX, hφX, hEqX⟩
  rcases hY with ⟨φY, hφY, hEqY⟩
  have hΨ : Measurable (fun p : PastSignalsSpace R ι t ↦ φX p i * star (φY p j)) :=
    ((measurable_pi_apply i).comp hφX).mul
      (continuous_star.measurable.comp ((measurable_pi_apply j).comp hφY))
  have hcomp := (M.indepFun_gammaAt_past_and_signals t).comp hf hΨ
  have hEq : (fun ω ↦ (V *ᵥ X ω) i * star (Y ω j)) =
      (fun p ↦ φX p i * star (φY p j)) ∘ M.pastAndSignals t := by
    funext ω
    change (V *ᵥ X ω) i * star (Y ω j) = φX (M.pastAndSignals t ω) i *
      star (φY (M.pastAndSignals t ω) j)
    rw [congrFun hEqX ω, congrFun hEqY ω]; rfl
  rw [hEq]
  exact hcomp

private lemma integrable_vecGammaReal_apply (M : TessarinePacketDropoutModel P R ι)
    (t : ℕ) (p : R × Fin 4 × ι) :
    Integrable (fun ω ↦ M.vecGammaReal t ω p) P :=
  Integrable.of_mem_Icc 0 1 (M.measurable_vecGammaReal_apply t p).aemeasurable
    (by
      filter_upwards [M.gammaReal_ae_mem_zero_one p.1 t p.2.1 p.2.2] with ω hω
      change 0 ≤ realVec (M.gamma p.1 t ω) (p.2.1, p.2.2) ∧
        realVec (M.gamma p.1 t ω) (p.2.1, p.2.2) ≤ 1
      rcases hω with h0 | h1
      · rw [h0]; norm_num
      · rw [h1]; norm_num)

private lemma exp_vecOneSubGammaReal (M : TessarinePacketDropoutModel P R ι)
    (t : ℕ) (p : R × Fin 4 × ι) :
    ∫ ω, M.vecOneSubGammaReal t ω p ∂P = 1 - (M.prob p.1 t p.2.1 p.2.2 : ℝ) := by
  change ∫ ω, (1 - M.vecGammaReal t ω p) ∂P = _
  rw [integral_sub (integrable_const (1 : ℝ)) (M.integrable_vecGammaReal_apply t p),
    integral_const, probReal_univ, one_smul]
  exact congrArg (1 - ·) (M.exp_gammaReal p.1 t p.2.1 p.2.2)

/-- Left factorization of `matDVecGamma t` against past-measurable `X, Y`. -/
theorem pseudoCorr_matDVecGamma_left (M : TessarinePacketDropoutModel P R ι) (t : ℕ)
    {β : Type*} {X : Ω → R × Fin 4 × ι → Tessarine} {Y : Ω → β → Tessarine}
    (hX_L2 : IsL2 P X) (hY_L2 : IsL2 P Y)
    (hX_pm : M.IsPastMeasurable t X) (hY_pm : M.IsPastMeasurable t Y) :
    pseudoCorr P (fun ω ↦ M.matDVecGamma t ω *ᵥ X ω) Y =
      M.matBarPiFull t * pseudoCorr P X Y := by
  have h := pseudoCorr_sandwich_left_of_indep (g := M.vecGammaReal t)
    (matUpsilon R ι) (matUpsilon R ι)ᴴ
    (fun p ↦ (M.measurable_vecGammaReal_apply t p).aestronglyMeasurable)
    (fun p ↦ ⟨1, M.gammaReal_ae_abs_le_one p.1 t p.2.1 p.2.2⟩) hX_L2 hY_L2
    (fun p j ↦ M.indepFun_gamma_past_mul_star_right t (fun g ↦ g p) (measurable_pi_apply p)
      (matUpsilon R ι)ᴴ hX_pm hY_pm p j)
  have hexp : (fun p : R × Fin 4 × ι ↦
      algebraMap ℝ Tessarine (∫ ω, M.vecGammaReal t ω p ∂P)) =
      fun p ↦ algebraMap ℝ Tessarine (M.prob p.1 t p.2.1 p.2.2 : ℝ) := by
    funext p; exact congrArg (algebraMap ℝ Tessarine) (M.exp_gammaReal p.1 t p.2.1 p.2.2)
  rw [hexp] at h
  exact h

/-- Right factorization of `matDVecGamma t` against past-measurable `X, Y`. -/
theorem pseudoCorr_matDVecGamma_right (M : TessarinePacketDropoutModel P R ι) (t : ℕ)
    {β : Type*} {X : Ω → β → Tessarine} {Y : Ω → R × Fin 4 × ι → Tessarine}
    (hX_L2 : IsL2 P X) (hY_L2 : IsL2 P Y)
    (hX_pm : M.IsPastMeasurable t X) (hY_pm : M.IsPastMeasurable t Y) :
    pseudoCorr P X (fun ω ↦ M.matDVecGamma t ω *ᵥ Y ω) =
      pseudoCorr P X Y * M.matBarPiFull t := by
  have h := pseudoCorr_sandwich_right_of_indep (g := M.vecGammaReal t)
    (matUpsilon R ι) (matUpsilon R ι)ᴴ
    (fun p ↦ (M.measurable_vecGammaReal_apply t p).aestronglyMeasurable)
    (fun p ↦ ⟨1, M.gammaReal_ae_abs_le_one p.1 t p.2.1 p.2.2⟩) hX_L2 hY_L2
    (fun p j ↦ M.indepFun_gamma_past_mul_star_right t (fun g ↦ g p) (measurable_pi_apply p)
      (matUpsilon R ι)ᴴ hY_pm hX_pm p j)
  have hexp : (fun p : R × Fin 4 × ι ↦
      algebraMap ℝ Tessarine (∫ ω, M.vecGammaReal t ω p ∂P)) =
      fun p ↦ algebraMap ℝ Tessarine (M.prob p.1 t p.2.1 p.2.2 : ℝ) := by
    funext p; exact congrArg (algebraMap ℝ Tessarine) (M.exp_gammaReal p.1 t p.2.1 p.2.2)
  rw [hexp] at h
  change pseudoCorr P X (fun ω ↦ M.matDVecGamma t ω *ᵥ Y ω) =
    pseudoCorr P X Y * (M.matBarPiFull t)ᴴ at h
  rw [M.matBarPiFull_isHermitian t] at h
  exact h

/-- Left factorization of `matDVecOneSubGamma t` against past-measurable `X, Y`. -/
theorem pseudoCorr_matDVecOneSubGamma_left (M : TessarinePacketDropoutModel P R ι) (t : ℕ)
    {β : Type*} {X : Ω → R × Fin 4 × ι → Tessarine} {Y : Ω → β → Tessarine}
    (hX_L2 : IsL2 P X) (hY_L2 : IsL2 P Y)
    (hX_pm : M.IsPastMeasurable t X) (hY_pm : M.IsPastMeasurable t Y) :
    pseudoCorr P (fun ω ↦ M.matDVecOneSubGamma t ω *ᵥ X ω) Y =
      M.matBarPiOneSubFull t * pseudoCorr P X Y := by
  have h := pseudoCorr_sandwich_left_of_indep (g := M.vecOneSubGammaReal t)
    (matUpsilon R ι) (matUpsilon R ι)ᴴ
    (fun p ↦ (measurable_const.sub (M.measurable_vecGammaReal_apply t p)).aestronglyMeasurable)
    (fun p ↦ ⟨1, M.one_sub_gammaReal_ae_abs_le_one p.1 t p.2.1 p.2.2⟩) hX_L2 hY_L2
    (fun p j ↦ M.indepFun_gamma_past_mul_star_right t (fun g ↦ 1 - g p)
      (measurable_const.sub (measurable_pi_apply p)) (matUpsilon R ι)ᴴ hX_pm hY_pm p j)
  have hexp : (fun p : R × Fin 4 × ι ↦
      algebraMap ℝ Tessarine (∫ ω, M.vecOneSubGammaReal t ω p ∂P)) =
      fun p ↦ algebraMap ℝ Tessarine (1 - (M.prob p.1 t p.2.1 p.2.2 : ℝ)) := by
    funext p; exact congrArg (algebraMap ℝ Tessarine) (M.exp_vecOneSubGammaReal t p)
  rw [hexp] at h
  exact h

/-- Right factorization of `matDVecOneSubGamma t` against past-measurable `X, Y`. -/
theorem pseudoCorr_matDVecOneSubGamma_right (M : TessarinePacketDropoutModel P R ι) (t : ℕ)
    {β : Type*} {X : Ω → β → Tessarine} {Y : Ω → R × Fin 4 × ι → Tessarine}
    (hX_L2 : IsL2 P X) (hY_L2 : IsL2 P Y)
    (hX_pm : M.IsPastMeasurable t X) (hY_pm : M.IsPastMeasurable t Y) :
    pseudoCorr P X (fun ω ↦ M.matDVecOneSubGamma t ω *ᵥ Y ω) =
      pseudoCorr P X Y * M.matBarPiOneSubFull t := by
  have h := pseudoCorr_sandwich_right_of_indep (g := M.vecOneSubGammaReal t)
    (matUpsilon R ι) (matUpsilon R ι)ᴴ
    (fun p ↦ (measurable_const.sub (M.measurable_vecGammaReal_apply t p)).aestronglyMeasurable)
    (fun p ↦ ⟨1, M.one_sub_gammaReal_ae_abs_le_one p.1 t p.2.1 p.2.2⟩) hX_L2 hY_L2
    (fun p j ↦ M.indepFun_gamma_past_mul_star_right t (fun g ↦ 1 - g p)
      (measurable_const.sub (measurable_pi_apply p)) (matUpsilon R ι)ᴴ hY_pm hX_pm p j)
  have hexp : (fun p : R × Fin 4 × ι ↦
      algebraMap ℝ Tessarine (∫ ω, M.vecOneSubGammaReal t ω p ∂P)) =
      fun p ↦ algebraMap ℝ Tessarine (1 - (M.prob p.1 t p.2.1 p.2.2 : ℝ)) := by
    funext p; exact congrArg (algebraMap ℝ Tessarine) (M.exp_vecOneSubGammaReal t p)
  rw [hexp] at h
  change pseudoCorr P X (fun ω ↦ M.matDVecOneSubGamma t ω *ᵥ Y ω) =
    pseudoCorr P X Y * (M.matBarPiOneSubFull t)ᴴ at h
  rw [M.matBarPiOneSubFull_isHermitian t] at h
  exact h

/-- Centered reduced dropout matrix `Δ D_k^{γ⃗}(t) = D_k^{γ⃗}(t) - Π̄_k^{γ⃗}(t)`. -/
noncomputable def matDeltaDVecGammaK (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4) (t : ℕ) (ω : Ω) :
    Matrix (R × Fin k × ι) (R × Fin 4 × ι) Tessarine :=
  matUpsilonK k hk R ι *
    Matrix.diagonal (fun p ↦ algebraMap ℝ Tessarine
      (M.vecGammaReal t ω p - (M.prob p.1 t p.2.1 p.2.2 : ℝ))) *
    (matUpsilon R ι)ᴴ

/-- `Δ D_k^{γ⃗}(t) = D_k^{γ⃗}(t) - Π̄_k^{γ⃗}(t)`. -/
theorem matDeltaDVecGammaK_eq_sub (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4) (t : ℕ) (ω : Ω) :
    M.matDeltaDVecGammaK k hk t ω = M.matDVecGammaK k hk t ω - M.matBarPiK k hk t := by
  have hdiag :
      Matrix.diagonal (fun p : R × Fin 4 × ι ↦
        algebraMap ℝ Tessarine (M.vecGammaReal t ω p - (M.prob p.1 t p.2.1 p.2.2 : ℝ))) =
      Matrix.diagonal (fun p ↦ algebraMap ℝ Tessarine (M.vecGammaReal t ω p)) -
        Matrix.diagonal (fun p ↦ algebraMap ℝ Tessarine (M.prob p.1 t p.2.1 p.2.2 : ℝ)) := by
    refine Matrix.ext fun p q ↦ ?_
    by_cases h : p = q
    · subst h; simp [map_sub]
    · simp [Matrix.diagonal_apply_ne, h]
  change (matUpsilonK k hk R ι *
      Matrix.diagonal (fun p : R × Fin 4 × ι ↦ algebraMap ℝ Tessarine
        (M.vecGammaReal t ω p - (M.prob p.1 t p.2.1 p.2.2 : ℝ))) *
      (matUpsilon R ι)ᴴ) =
    (matUpsilonK k hk R ι *
      Matrix.diagonal (fun p : R × Fin 4 × ι ↦ algebraMap ℝ Tessarine (M.vecGammaReal t ω p)) *
      (matUpsilon R ι)ᴴ) -
    (matUpsilonK k hk R ι *
      Matrix.diagonal (fun p : R × Fin 4 × ι ↦
        algebraMap ℝ Tessarine (M.prob p.1 t p.2.1 p.2.2 : ℝ)) *
      (matUpsilon R ι)ᴴ)
  rw [hdiag, Matrix.mul_sub, Matrix.sub_mul]

/-- `Δ D_k^{γ⃗}(t) *ᵥ X` is orthogonal to any past-measurable `Y` (since `E[γ(t) - p(t)] = 0`). -/
theorem pseudoCorr_matDeltaDVecGammaK_left (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4) (t : ℕ)
    {β : Type*} {X : Ω → R × Fin 4 × ι → Tessarine} {Y : Ω → β → Tessarine}
    (hX_L2 : IsL2 P X) (hY_L2 : IsL2 P Y)
    (hX_pm : M.IsPastMeasurable t X) (hY_pm : M.IsPastMeasurable t Y) :
    pseudoCorr P (fun ω ↦ M.matDeltaDVecGammaK k hk t ω *ᵥ X ω) Y = 0 := by
  have h := pseudoCorr_sandwich_left_of_indep
    (g := fun ω p ↦ M.vecGammaReal t ω p - (M.prob p.1 t p.2.1 p.2.2 : ℝ))
    (matUpsilonK k hk R ι) (matUpsilon R ι)ᴴ
    (fun p ↦ ((M.measurable_vecGammaReal_apply t p).sub measurable_const).aestronglyMeasurable)
    (fun p ↦ ⟨1, M.gammaReal_sub_prob_ae_abs_le_one p.1 t p.2.1 p.2.2⟩) hX_L2 hY_L2
    (fun p j ↦ M.indepFun_gamma_past_mul_star_right t
      (fun g ↦ g p - (M.prob p.1 t p.2.1 p.2.2 : ℝ))
      ((measurable_pi_apply p).sub measurable_const) (matUpsilon R ι)ᴴ hX_pm hY_pm p j)
  have hexp : (fun p : R × Fin 4 × ι ↦
      algebraMap ℝ Tessarine
        (∫ ω, (M.vecGammaReal t ω p - (M.prob p.1 t p.2.1 p.2.2 : ℝ)) ∂P)) =
      fun _ ↦ (0 : Tessarine) := by
    funext p
    have hsub : ∫ ω, (M.vecGammaReal t ω p - (M.prob p.1 t p.2.1 p.2.2 : ℝ)) ∂P = 0 := by
      rw [integral_sub (M.integrable_vecGammaReal_apply t p) (integrable_const _),
        integral_const, probReal_univ, one_smul]
      exact sub_eq_zero.2 (M.exp_gammaReal p.1 t p.2.1 p.2.2)
    rw [hsub, map_zero]
  rw [hexp, Matrix.diagonal_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul] at h
  exact h

/-- `L2` integrability of `matDVecGamma t *ᵥ X`. -/
theorem matDVecGamma_mulVec_L2 (M : TessarinePacketDropoutModel P R ι) (t : ℕ)
    {X : Ω → R × Fin 4 × ι → Tessarine} (hX : IsL2 P X) :
    IsL2 P (fun ω ↦ M.matDVecGamma t ω *ᵥ X ω) :=
  hX.sandwich_real_mulVec (matUpsilon R ι) (matUpsilon R ι)ᴴ
    (fun p ↦ (M.measurable_vecGammaReal_apply t p).aestronglyMeasurable)
    (fun p ↦ ⟨1, M.gammaReal_ae_abs_le_one p.1 t p.2.1 p.2.2⟩)

/-- `L2` integrability of `matDVecOneSubGamma t *ᵥ X`. -/
theorem matDVecOneSubGamma_mulVec_L2 (M : TessarinePacketDropoutModel P R ι) (t : ℕ)
    {X : Ω → R × Fin 4 × ι → Tessarine} (hX : IsL2 P X) :
    IsL2 P (fun ω ↦ M.matDVecOneSubGamma t ω *ᵥ X ω) :=
  hX.sandwich_real_mulVec (matUpsilon R ι) (matUpsilon R ι)ᴴ
    (fun p ↦ (measurable_const.sub (M.measurable_vecGammaReal_apply t p)).aestronglyMeasurable)
    (fun p ↦ ⟨1, M.one_sub_gammaReal_ae_abs_le_one p.1 t p.2.1 p.2.2⟩)

/-- `L2` integrability of `matDeltaDVecGammaK k hk t *ᵥ X`. -/
theorem matDeltaDVecGammaK_mulVec_L2 (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4) (t : ℕ) {X : Ω → R × Fin 4 × ι → Tessarine} (hX : IsL2 P X) :
    IsL2 P (fun ω ↦ M.matDeltaDVecGammaK k hk t ω *ᵥ X ω) :=
  hX.sandwich_real_mulVec (matUpsilonK k hk R ι) (matUpsilon R ι)ᴴ
    (fun p ↦ ((M.measurable_vecGammaReal_apply t p).sub measurable_const).aestronglyMeasurable)
    (fun p ↦ ⟨1, M.gammaReal_sub_prob_ae_abs_le_one p.1 t p.2.1 p.2.2⟩)

/-- `L2` integrability of `matDVecGammaK k hk t *ᵥ X`. -/
theorem matDVecGammaK_mulVec_L2 (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4) (t : ℕ) {X : Ω → R × Fin 4 × ι → Tessarine} (hX : IsL2 P X) :
    IsL2 P (fun ω ↦ M.matDVecGammaK k hk t ω *ᵥ X ω) :=
  hX.sandwich_real_mulVec (matUpsilonK k hk R ι) (matUpsilon R ι)ᴴ
    (fun p ↦ (M.measurable_vecGammaReal_apply t p).aestronglyMeasurable)
    (fun p ↦ ⟨1, M.gammaReal_ae_abs_le_one p.1 t p.2.1 p.2.2⟩)

end PastMeasurabilityAndIndependence

section CausalOrthogonalityAndSecondOrder

/-- `(𝒞)ᴴ = 𝒞ᵀ`. -/
theorem matC_conjTranspose (R ι : Type*) [DecidableEq ι] :
    (matC R ι)ᴴ = (matC R ι)ᵀ := by
  refine Matrix.ext fun p q ↦ ?_
  simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, matC_apply]
  split_ifs <;> simp

/-- `(𝒞_k)ᴴ = 𝒞_kᵀ`. -/
theorem matCk_conjTranspose (k : ℕ) (R ι : Type*) [DecidableEq ι] :
    (matCk k R ι)ᴴ = (matCk k R ι)ᵀ := by
  refine Matrix.ext fun p q ↦ ?_
  simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, matCk_apply]
  split_ifs <;> simp

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {R ι : Type*} [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι]

/-- Augmented state noise covariance `Q̄(t) = Γ_{ū}(t, t)`. -/
noncomputable def matBarQ (M : TessarinePacketDropoutModel P R ι) (t : ℕ) :
    Matrix (Fin 4 × ι) (Fin 4 × ι) Tessarine :=
  pseudoCorr P (fun ω ↦ augVec (M.u t ω)) (fun ω ↦ augVec (M.u t ω))

/-- Stacked augmented measurement noise covariance `R⃗(t) = Γ_{v⃗}(t, t)`. -/
noncomputable def matVecR (M : TessarinePacketDropoutModel P R ι) (t : ℕ) :
    Matrix (R × Fin 4 × ι) (R × Fin 4 × ι) Tessarine :=
  pseudoCorr P (M.vecV t) (M.vecV t)

/-- Stacked augmented cross-noise covariance `S⃗(t) = Γ_{ū v⃗}(t, t)`. -/
noncomputable def matVecS (M : TessarinePacketDropoutModel P R ι) (t : ℕ) :
    Matrix (Fin 4 × ι) (R × Fin 4 × ι) Tessarine :=
  pseudoCorr P (fun ω ↦ augVec (M.u t ω)) (M.vecV t)

/-- `Γ_{x̄(t), ū(s)} = 0` whenever `t ≤ s`. -/
theorem pseudoCorr_state_u_of_le (M : TessarinePacketDropoutModel P R ι) :
    ∀ {t s : ℕ}, t ≤ s →
      pseudoCorr P (fun ω ↦ augVec (M.state t ω)) (fun ω ↦ augVec (M.u s ω)) = 0
  | 0, s, _ => M.x0_orth_u s
  | t + 1, s, hts => by
    have hrew : (fun ω ↦ augVec (M.state (t + 1) ω)) =
        fun ω ↦ barPhi (M.F t) *ᵥ augVec (M.state t ω) + augVec (M.u t ω) :=
      funext (M.augVec_state_succ t)
    rw [hrew, pseudoCorr_add_left ((M.state_L2 t).augVec.mulVec _) (M.u_L2 t).augVec
        (M.u_L2 s).augVec,
      pseudoCorr_mulVec_left _ (M.state_L2 t).augVec (M.u_L2 s).augVec,
      M.pseudoCorr_state_u_of_le (Nat.le_of_succ_le hts), Matrix.mul_zero,
      M.u_white t s (Nat.ne_of_lt hts), add_zero]

/-- `Γ_{x̄(t), v̄^{(r)}(s)} = 0` whenever `t ≤ s`. -/
theorem pseudoCorr_state_v_of_le (M : TessarinePacketDropoutModel P R ι) (r : R) :
    ∀ {t s : ℕ}, t ≤ s →
      pseudoCorr P (fun ω ↦ augVec (M.state t ω)) (fun ω ↦ augVec (M.v r s ω)) = 0
  | 0, s, _ => M.x0_orth_v r s
  | t + 1, s, hts => by
    have hrew : (fun ω ↦ augVec (M.state (t + 1) ω)) =
        fun ω ↦ barPhi (M.F t) *ᵥ augVec (M.state t ω) + augVec (M.u t ω) :=
      funext (M.augVec_state_succ t)
    rw [hrew, pseudoCorr_add_left ((M.state_L2 t).augVec.mulVec _) (M.u_L2 t).augVec
        (M.v_L2 r s).augVec,
      pseudoCorr_mulVec_left _ (M.state_L2 t).augVec (M.v_L2 r s).augVec,
      M.pseudoCorr_state_v_of_le r (Nat.le_of_succ_le hts), Matrix.mul_zero,
      M.uv_white r t s (Nat.ne_of_lt hts), add_zero]

/-- `Γ_{x̄(t), v⃗(s)} = 0` whenever `t ≤ s`. -/
theorem pseudoCorr_state_vecV_of_le (M : TessarinePacketDropoutModel P R ι) {t s : ℕ}
    (hts : t ≤ s) :
    pseudoCorr P (fun ω ↦ augVec (M.state t ω)) (M.vecV s) = 0 := by
  refine Matrix.ext fun p ⟨r, q⟩ ↦ ?_
  have h := congrArg (fun A ↦ A p q) (M.pseudoCorr_state_v_of_le r hts)
  exact h

/-- `Γ_{ū(t), v⃗(s)} = 0` whenever `t ≠ s`. -/
theorem pseudoCorr_u_vecV_of_ne (M : TessarinePacketDropoutModel P R ι) {t s : ℕ} (h : t ≠ s) :
    pseudoCorr P (fun ω ↦ augVec (M.u t ω)) (M.vecV s) = 0 := by
  refine Matrix.ext fun p ⟨r, q⟩ ↦ ?_
  have hv := congrArg (fun A ↦ A p q) (M.uv_white r t s h)
  exact hv

/-- `Γ_{v⃗(t), v⃗(s)} = 0` whenever `t ≠ s`. -/
theorem pseudoCorr_vecV_vecV_of_ne (M : TessarinePacketDropoutModel P R ι) {t s : ℕ} (h : t ≠ s) :
    pseudoCorr P (M.vecV t) (M.vecV s) = 0 := by
  refine Matrix.ext fun ⟨r₁, p⟩ ⟨r₂, q⟩ ↦ ?_
  have hv := congrArg (fun A ↦ A p q) (M.v_white r₁ r₂ t s (Or.inr h))
  exact hv

/-- `Γ_{z⃗(s), ū(t)} = 0` whenever `s < t`. -/
theorem pseudoCorr_vecZ_u_of_lt (M : TessarinePacketDropoutModel P R ι) {s t : ℕ} (hst : s < t) :
    pseudoCorr P (M.vecZ s) (fun ω ↦ augVec (M.u t ω)) = 0 := by
  have hz : M.vecZ s = fun ω ↦ matC R ι *ᵥ augVec (M.state s ω) + M.vecV s ω :=
    funext (M.vecZ_eq s)
  have hvu : pseudoCorr P (M.vecV s) (fun ω ↦ augVec (M.u t ω)) = 0 := by
    rw [← pseudoCorr_conjTranspose (M.u_L2 t).augVec (M.vecV_L2 s),
      M.pseudoCorr_u_vecV_of_ne (Nat.ne_of_gt hst), Matrix.conjTranspose_zero]
  rw [hz, pseudoCorr_add_left ((M.state_L2 s).augVec.mulVec _) (M.vecV_L2 s) (M.u_L2 t).augVec,
    pseudoCorr_mulVec_left _ (M.state_L2 s).augVec (M.u_L2 t).augVec,
    M.pseudoCorr_state_u_of_le (Nat.le_of_lt hst), Matrix.mul_zero, hvu, add_zero]

/-- `Γ_{z⃗(s), v⃗(t)} = 0` whenever `s < t`. -/
theorem pseudoCorr_vecZ_vecV_of_lt (M : TessarinePacketDropoutModel P R ι) {s t : ℕ} (hst : s < t) :
    pseudoCorr P (M.vecZ s) (M.vecV t) = 0 := by
  have hz : M.vecZ s = fun ω ↦ matC R ι *ᵥ augVec (M.state s ω) + M.vecV s ω :=
    funext (M.vecZ_eq s)
  rw [hz, pseudoCorr_add_left ((M.state_L2 s).augVec.mulVec _) (M.vecV_L2 s) (M.vecV_L2 t),
    pseudoCorr_mulVec_left _ (M.state_L2 s).augVec (M.vecV_L2 t),
    M.pseudoCorr_state_vecV_of_le (Nat.le_of_lt hst), Matrix.mul_zero,
    M.pseudoCorr_vecV_vecV_of_ne (Nat.ne_of_lt hst), add_zero]

/-- `Γ_{y⃗(s), ū(t)} = 0` whenever `s < t`. -/
theorem pseudoCorr_vecY_u_of_lt (M : TessarinePacketDropoutModel P R ι) :
    ∀ {s t : ℕ}, s < t → pseudoCorr P (M.vecY s) (fun ω ↦ augVec (M.u t ω)) = 0
  | 0, t, hst => M.pseudoCorr_vecZ_u_of_lt hst
  | 1, t, hst => M.pseudoCorr_vecZ_u_of_lt hst
  | s + 2, t, hst => by
    have hy : M.vecY (s + 2) = fun ω ↦
        M.matDVecGamma (s + 2) ω *ᵥ M.vecZ (s + 2) ω +
        M.matDVecOneSubGamma (s + 2) ω *ᵥ M.vecY (s + 1) ω :=
      funext (M.vecY_succ_succ s)
    rw [hy, pseudoCorr_add_left (M.matDVecGamma_mulVec_L2 (s + 2) (M.vecZ_L2 (s + 2)))
        (M.matDVecOneSubGamma_mulVec_L2 (s + 2) (M.vecY_L2 (s + 1))) (M.u_L2 t).augVec,
      M.pseudoCorr_matDVecGamma_left (s + 2) (M.vecZ_L2 (s + 2)) (M.u_L2 t).augVec
        (M.isPastMeasurable_vecZ (s + 2) (s + 2)) (M.isPastMeasurable_augU (s + 2) t),
      M.pseudoCorr_matDVecOneSubGamma_left (s + 2) (M.vecY_L2 (s + 1)) (M.u_L2 t).augVec
        (M.isPastMeasurable_vecY (Nat.lt_succ_self (s + 1))) (M.isPastMeasurable_augU (s + 2) t),
      M.pseudoCorr_vecZ_u_of_lt hst,
      M.pseudoCorr_vecY_u_of_lt (Nat.lt_of_succ_lt hst),
      Matrix.mul_zero, Matrix.mul_zero, add_zero]

/-- `Γ_{y⃗(s), v⃗(t)} = 0` whenever `s < t`. -/
theorem pseudoCorr_vecY_vecV_of_lt (M : TessarinePacketDropoutModel P R ι) :
    ∀ {s t : ℕ}, s < t → pseudoCorr P (M.vecY s) (M.vecV t) = 0
  | 0, t, hst => M.pseudoCorr_vecZ_vecV_of_lt hst
  | 1, t, hst => M.pseudoCorr_vecZ_vecV_of_lt hst
  | s + 2, t, hst => by
    have hy : M.vecY (s + 2) = fun ω ↦
        M.matDVecGamma (s + 2) ω *ᵥ M.vecZ (s + 2) ω +
        M.matDVecOneSubGamma (s + 2) ω *ᵥ M.vecY (s + 1) ω :=
      funext (M.vecY_succ_succ s)
    rw [hy, pseudoCorr_add_left (M.matDVecGamma_mulVec_L2 (s + 2) (M.vecZ_L2 (s + 2)))
        (M.matDVecOneSubGamma_mulVec_L2 (s + 2) (M.vecY_L2 (s + 1))) (M.vecV_L2 t),
      M.pseudoCorr_matDVecGamma_left (s + 2) (M.vecZ_L2 (s + 2)) (M.vecV_L2 t)
        (M.isPastMeasurable_vecZ (s + 2) (s + 2)) (M.isPastMeasurable_vecV (s + 2) t),
      M.pseudoCorr_matDVecOneSubGamma_left (s + 2) (M.vecY_L2 (s + 1)) (M.vecV_L2 t)
        (M.isPastMeasurable_vecY (Nat.lt_succ_self (s + 1))) (M.isPastMeasurable_vecV (s + 2) t),
      M.pseudoCorr_vecZ_vecV_of_lt hst,
      M.pseudoCorr_vecY_vecV_of_lt (Nat.lt_of_succ_lt hst),
      Matrix.mul_zero, Matrix.mul_zero, add_zero]

/-- Equal-time cross-correlation `Γ_{ū(t), z⃗(t)} = S⃗(t)`. -/
theorem pseudoCorr_u_vecZ_self (M : TessarinePacketDropoutModel P R ι) (t : ℕ) :
    pseudoCorr P (fun ω ↦ augVec (M.u t ω)) (M.vecZ t) = M.matVecS t := by
  have hz : M.vecZ t = fun ω ↦ matC R ι *ᵥ augVec (M.state t ω) + M.vecV t ω :=
    funext (M.vecZ_eq t)
  have hux : pseudoCorr P (fun ω ↦ augVec (M.u t ω)) (fun ω ↦ augVec (M.state t ω)) = 0 := by
    rw [← pseudoCorr_conjTranspose (M.state_L2 t).augVec (M.u_L2 t).augVec,
      M.pseudoCorr_state_u_of_le le_rfl, Matrix.conjTranspose_zero]
  rw [hz, pseudoCorr_add_right (M.u_L2 t).augVec ((M.state_L2 t).augVec.mulVec _) (M.vecV_L2 t),
    pseudoCorr_mulVec_right _ (M.u_L2 t).augVec (M.state_L2 t).augVec, hux, Matrix.zero_mul,
    zero_add]
  rfl

/-- At `t = 1`, `Γ_{ū(1), y⃗(1)} = S⃗(1)` (with no `Π̄^{γ⃗}(1)` factor because `y⃗(1) = z⃗(1)`). -/
theorem pseudoCorr_u_vecY_one (M : TessarinePacketDropoutModel P R ι) :
    pseudoCorr P (fun ω ↦ augVec (M.u 1 ω)) (M.vecY 1) = M.matVecS 1 :=
  M.pseudoCorr_u_vecZ_self 1

/-- For `t ≥ 2`, `Γ_{ū(t), y⃗(t)} = S⃗(t) Π̄^{γ⃗}(t)`. -/
theorem pseudoCorr_u_vecY_succ_succ (M : TessarinePacketDropoutModel P R ι) (t : ℕ) :
    pseudoCorr P (fun ω ↦ augVec (M.u (t + 2) ω)) (M.vecY (t + 2)) =
      M.matVecS (t + 2) * M.matBarPiFull (t + 2) := by
  have hy : M.vecY (t + 2) = fun ω ↦
      M.matDVecGamma (t + 2) ω *ᵥ M.vecZ (t + 2) ω +
      M.matDVecOneSubGamma (t + 2) ω *ᵥ M.vecY (t + 1) ω :=
    funext (M.vecY_succ_succ t)
  have huy : pseudoCorr P (fun ω ↦ augVec (M.u (t + 2) ω)) (M.vecY (t + 1)) = 0 := by
    rw [← pseudoCorr_conjTranspose (M.vecY_L2 (t + 1)) (M.u_L2 (t + 2)).augVec,
      M.pseudoCorr_vecY_u_of_lt (Nat.lt_succ_self (t + 1)), Matrix.conjTranspose_zero]
  rw [hy, pseudoCorr_add_right (M.u_L2 (t + 2)).augVec
      (M.matDVecGamma_mulVec_L2 (t + 2) (M.vecZ_L2 (t + 2)))
      (M.matDVecOneSubGamma_mulVec_L2 (t + 2) (M.vecY_L2 (t + 1))),
    M.pseudoCorr_matDVecGamma_right (t + 2) (M.u_L2 (t + 2)).augVec (M.vecZ_L2 (t + 2))
      (M.isPastMeasurable_augU (t + 2) (t + 2)) (M.isPastMeasurable_vecZ (t + 2) (t + 2)),
    M.pseudoCorr_matDVecOneSubGamma_right (t + 2) (M.u_L2 (t + 2)).augVec (M.vecY_L2 (t + 1))
      (M.isPastMeasurable_augU (t + 2) (t + 2))
      (M.isPastMeasurable_vecY (Nat.lt_succ_self (t + 1))),
    M.pseudoCorr_u_vecZ_self (t + 2), huy, Matrix.zero_mul, add_zero]

/-- Augmented state covariance `Γ_{x̄}(t, t) = E[x̄(t) x̄(t)ᴴ]`. -/
noncomputable def gammaBarX (M : TessarinePacketDropoutModel P R ι) (t : ℕ) :
    Matrix (Fin 4 × ι) (Fin 4 × ι) Tessarine :=
  pseudoCorr P (fun ω ↦ augVec (M.state t ω)) (fun ω ↦ augVec (M.state t ω))

/-- Initial augmented state covariance `Γ_{x̄}(0, 0) = P̄_0`. -/
theorem gammaBarX_zero (M : TessarinePacketDropoutModel P R ι) :
    M.gammaBarX 0 = pseudoCorr P (fun ω ↦ augVec (M.x0 ω)) (fun ω ↦ augVec (M.x0 ω)) := rfl

/-- State auto-covariance recursion:
`Γ_{x̄}(t + 1, t + 1) = Φ̄(t) Γ_{x̄}(t, t) Φ̄(t)ᴴ + Q̄(t)`. -/
theorem gammaBarX_succ (M : TessarinePacketDropoutModel P R ι) (t : ℕ) :
    M.gammaBarX (t + 1) =
      barPhi (M.F t) * M.gammaBarX t * (barPhi (M.F t))ᴴ + M.matBarQ t := by
  have hrew : (fun ω ↦ augVec (M.state (t + 1) ω)) =
      fun ω ↦ barPhi (M.F t) *ᵥ augVec (M.state t ω) + augVec (M.u t ω) :=
    funext (M.augVec_state_succ t)
  have hxu : pseudoCorr P (fun ω ↦ augVec (M.state t ω)) (fun ω ↦ augVec (M.u t ω)) = 0 :=
    M.pseudoCorr_state_u_of_le le_rfl
  have hux : pseudoCorr P (fun ω ↦ augVec (M.u t ω)) (fun ω ↦ augVec (M.state t ω)) = 0 := by
    rw [← pseudoCorr_conjTranspose (M.state_L2 t).augVec (M.u_L2 t).augVec, hxu,
      Matrix.conjTranspose_zero]
  rw [gammaBarX, hrew,
    pseudoCorr_add_left ((M.state_L2 t).augVec.mulVec _) (M.u_L2 t).augVec
      (((M.state_L2 t).augVec.mulVec _).add (M.u_L2 t).augVec),
    pseudoCorr_add_right ((M.state_L2 t).augVec.mulVec _) ((M.state_L2 t).augVec.mulVec _)
      (M.u_L2 t).augVec,
    pseudoCorr_add_right (M.u_L2 t).augVec ((M.state_L2 t).augVec.mulVec _) (M.u_L2 t).augVec,
    pseudoCorr_mulVec_left _ (M.state_L2 t).augVec ((M.state_L2 t).augVec.mulVec _),
    pseudoCorr_mulVec_right _ (M.state_L2 t).augVec (M.state_L2 t).augVec,
    pseudoCorr_mulVec_left _ (M.state_L2 t).augVec (M.u_L2 t).augVec,
    pseudoCorr_mulVec_right _ (M.u_L2 t).augVec (M.state_L2 t).augVec,
    hxu, hux, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_assoc]
  rfl

/-- State-observation cross-covariance `Γ_{x̄ y⃗}(t, t) = E[x̄(t) y⃗(t)ᴴ]`. -/
noncomputable def gammaBarXY (M : TessarinePacketDropoutModel P R ι) (t : ℕ) :
    Matrix (Fin 4 × ι) (R × Fin 4 × ι) Tessarine :=
  pseudoCorr P (fun ω ↦ augVec (M.state t ω)) (M.vecY t)

/-- One-step lag state-observation cross-covariance `Γ_{x̄ y⃗}(t, t - 1) = E[x̄(t) y⃗(t - 1)ᴴ]`. -/
noncomputable def gammaBarXYPrev (M : TessarinePacketDropoutModel P R ι) (t : ℕ) :
    Matrix (Fin 4 × ι) (R × Fin 4 × ι) Tessarine :=
  pseudoCorr P (fun ω ↦ augVec (M.state t ω)) (M.vecY (t - 1))

/-- Initial state-observation cross-covariance `Γ_{x̄ y⃗}(1, 1) = Γ_{x̄}(1, 1) 𝒞ᵀ`. -/
theorem gammaBarXY_one (M : TessarinePacketDropoutModel P R ι) :
    M.gammaBarXY 1 = M.gammaBarX 1 * (matC R ι)ᵀ := by
  have hz : M.vecY 1 = fun ω ↦ matC R ι *ᵥ augVec (M.state 1 ω) + M.vecV 1 ω :=
    funext (M.vecZ_eq 1)
  rw [gammaBarXY, hz, pseudoCorr_add_right (M.state_L2 1).augVec
      ((M.state_L2 1).augVec.mulVec _) (M.vecV_L2 1),
    pseudoCorr_mulVec_right _ (M.state_L2 1).augVec (M.state_L2 1).augVec,
    M.pseudoCorr_state_vecV_of_le le_rfl, add_zero, matC_conjTranspose]
  rfl

/-- Exact lag-1 cross-covariance at `t = 2`:
`Γ_{x̄ y⃗}(2, 1) = Φ̄(1) Γ_{x̄ y⃗}(1, 1) + S⃗(1)` (with no `Π̄^{γ⃗}(1)` factor). -/
theorem gammaBarXYPrev_two (M : TessarinePacketDropoutModel P R ι) :
    M.gammaBarXYPrev 2 = barPhi (M.F 1) * M.gammaBarXY 1 + M.matVecS 1 := by
  have hrew : (fun ω ↦ augVec (M.state 2 ω)) =
      fun ω ↦ barPhi (M.F 1) *ᵥ augVec (M.state 1 ω) + augVec (M.u 1 ω) :=
    funext (M.augVec_state_succ 1)
  rw [gammaBarXYPrev, hrew,
    pseudoCorr_add_left ((M.state_L2 1).augVec.mulVec _) (M.u_L2 1).augVec (M.vecY_L2 1),
    pseudoCorr_mulVec_left _ (M.state_L2 1).augVec (M.vecY_L2 1),
    M.pseudoCorr_u_vecY_one]
  rfl

/-- Exact lag-1 state-observation cross-covariance for `t ≥ 3`:
`Γ_{x̄ y⃗}(t + 3, t + 2) = Φ̄(t + 2) Γ_{x̄ y⃗}(t + 2, t + 2) + S⃗(t + 2) Π̄^{γ⃗}(t + 2)`. -/
theorem gammaBarXYPrev_succ_succ_succ (M : TessarinePacketDropoutModel P R ι) (t : ℕ) :
    M.gammaBarXYPrev (t + 3) =
      barPhi (M.F (t + 2)) * M.gammaBarXY (t + 2) +
        M.matVecS (t + 2) * M.matBarPiFull (t + 2) := by
  have hrew : (fun ω ↦ augVec (M.state (t + 3) ω)) =
      fun ω ↦ barPhi (M.F (t + 2)) *ᵥ augVec (M.state (t + 2) ω) + augVec (M.u (t + 2) ω) :=
    funext (M.augVec_state_succ (t + 2))
  change pseudoCorr P (fun ω ↦ augVec (M.state (t + 3) ω)) (M.vecY (t + 2)) = _
  rw [hrew,
    pseudoCorr_add_left ((M.state_L2 (t + 2)).augVec.mulVec _) (M.u_L2 (t + 2)).augVec
      (M.vecY_L2 (t + 2)),
    pseudoCorr_mulVec_left _ (M.state_L2 (t + 2)).augVec (M.vecY_L2 (t + 2)),
    M.pseudoCorr_u_vecY_succ_succ t]
  rfl

/-- State-observation cross-covariance recursion for all `t ≥ 2`. -/
theorem gammaBarXY_succ_succ (M : TessarinePacketDropoutModel P R ι) (t : ℕ) :
    M.gammaBarXY (t + 2) =
      M.gammaBarX (t + 2) * (matC R ι)ᵀ * M.matBarPiFull (t + 2) +
        M.gammaBarXYPrev (t + 2) * M.matBarPiOneSubFull (t + 2) := by
  have hy : M.vecY (t + 2) = fun ω ↦
      M.matDVecGamma (t + 2) ω *ᵥ M.vecZ (t + 2) ω +
      M.matDVecOneSubGamma (t + 2) ω *ᵥ M.vecY (t + 1) ω :=
    funext (M.vecY_succ_succ t)
  have hxz : pseudoCorr P (fun ω ↦ augVec (M.state (t + 2) ω)) (M.vecZ (t + 2)) =
      M.gammaBarX (t + 2) * (matC R ι)ᵀ := by
    have hz : M.vecZ (t + 2) = fun ω ↦ matC R ι *ᵥ augVec (M.state (t + 2) ω) + M.vecV (t + 2) ω :=
      funext (M.vecZ_eq (t + 2))
    rw [hz, pseudoCorr_add_right (M.state_L2 (t + 2)).augVec
        ((M.state_L2 (t + 2)).augVec.mulVec _) (M.vecV_L2 (t + 2)),
      pseudoCorr_mulVec_right _ (M.state_L2 (t + 2)).augVec (M.state_L2 (t + 2)).augVec,
      M.pseudoCorr_state_vecV_of_le le_rfl, add_zero, matC_conjTranspose]
    rfl
  rw [gammaBarXY, hy,
    pseudoCorr_add_right (M.state_L2 (t + 2)).augVec
      (M.matDVecGamma_mulVec_L2 (t + 2) (M.vecZ_L2 (t + 2)))
      (M.matDVecOneSubGamma_mulVec_L2 (t + 2) (M.vecY_L2 (t + 1))),
    M.pseudoCorr_matDVecGamma_right (t + 2) (M.state_L2 (t + 2)).augVec (M.vecZ_L2 (t + 2))
      (M.isPastMeasurable_augState (t + 2) (t + 2)) (M.isPastMeasurable_vecZ (t + 2) (t + 2)),
    M.pseudoCorr_matDVecOneSubGamma_right (t + 2) (M.state_L2 (t + 2)).augVec (M.vecY_L2 (t + 1))
      (M.isPastMeasurable_augState (t + 2) (t + 2))
      (M.isPastMeasurable_vecY (Nat.lt_succ_self (t + 1))),
    hxz]
  rfl

/-- Observation auto-covariance `Γ_{y⃗}(t, t) = E[y⃗(t) y⃗(t)ᴴ]`. -/
noncomputable def gammaVecY (M : TessarinePacketDropoutModel P R ι) (t : ℕ) :
    Matrix (R × Fin 4 × ι) (R × Fin 4 × ι) Tessarine :=
  pseudoCorr P (M.vecY t) (M.vecY t)

/-- Transformed state-covariance block `Ψ_1(t) = Υᴴ 𝒞 Γ_{x̄}(t, t) 𝒞ᵀ Υ`. -/
noncomputable def matPsi1 (M : TessarinePacketDropoutModel P R ι) (t : ℕ) :
    Matrix (R × Fin 4 × ι) (R × Fin 4 × ι) Tessarine :=
  (matUpsilon R ι)ᴴ * matC R ι * M.gammaBarX t * (matC R ι)ᵀ * matUpsilon R ι

/-- Transformed lag-1 cross-covariance block `Ψ_2(t) = Υᴴ 𝒞 Γ_{x̄ y⃗}(t, t - 1) Υ` (using the
exact `t = 2` boundary value via `gammaBarXYPrev`). -/
noncomputable def matPsi2 (M : TessarinePacketDropoutModel P R ι) (t : ℕ) :
    Matrix (R × Fin 4 × ι) (R × Fin 4 × ι) Tessarine :=
  (matUpsilon R ι)ᴴ * matC R ι * M.gammaBarXYPrev t * matUpsilon R ι

/-- Transformed lagged observation-covariance block `Ψ_3(t) = Υᴴ Γ_{y⃗}(t - 1, t - 1) Υ`. -/
noncomputable def matPsi3 (M : TessarinePacketDropoutModel P R ι) (t : ℕ) :
    Matrix (R × Fin 4 × ι) (R × Fin 4 × ι) Tessarine :=
  (matUpsilon R ι)ᴴ * M.gammaVecY (t - 1) * matUpsilon R ι

/-- Helper: `Γ_{z⃗(t), z⃗(t)} = 𝒞 Γ_{x̄}(t, t) 𝒞ᵀ + R⃗(t)`. -/
theorem pseudoCorr_vecZ_self (M : TessarinePacketDropoutModel P R ι) (t : ℕ) :
    pseudoCorr P (M.vecZ t) (M.vecZ t) =
      matC R ι * M.gammaBarX t * (matC R ι)ᵀ + M.matVecR t := by
  have hz : M.vecZ t = fun ω ↦ matC R ι *ᵥ augVec (M.state t ω) + M.vecV t ω :=
    funext (M.vecZ_eq t)
  have hxv : pseudoCorr P (fun ω ↦ augVec (M.state t ω)) (M.vecV t) = 0 :=
    M.pseudoCorr_state_vecV_of_le le_rfl
  have hvx : pseudoCorr P (M.vecV t) (fun ω ↦ augVec (M.state t ω)) = 0 := by
    rw [← pseudoCorr_conjTranspose (M.state_L2 t).augVec (M.vecV_L2 t), hxv,
      Matrix.conjTranspose_zero]
  rw [hz,
    pseudoCorr_add_left ((M.state_L2 t).augVec.mulVec _) (M.vecV_L2 t)
      (((M.state_L2 t).augVec.mulVec _).add (M.vecV_L2 t)),
    pseudoCorr_add_right ((M.state_L2 t).augVec.mulVec _) ((M.state_L2 t).augVec.mulVec _)
      (M.vecV_L2 t),
    pseudoCorr_add_right (M.vecV_L2 t) ((M.state_L2 t).augVec.mulVec _) (M.vecV_L2 t),
    pseudoCorr_mulVec_left _ (M.state_L2 t).augVec ((M.state_L2 t).augVec.mulVec _),
    pseudoCorr_mulVec_right _ (M.state_L2 t).augVec (M.state_L2 t).augVec,
    pseudoCorr_mulVec_left _ (M.state_L2 t).augVec (M.vecV_L2 t),
    pseudoCorr_mulVec_right _ (M.vecV_L2 t) (M.state_L2 t).augVec,
    hxv, hvx, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, matC_conjTranspose,
    Matrix.mul_assoc]
  rfl

/-- Initial observation auto-covariance `Γ_{y⃗}(1, 1) = 𝒞 Γ_{x̄}(1, 1) 𝒞ᵀ + R⃗(1)`. -/
theorem gammaVecY_one (M : TessarinePacketDropoutModel P R ι) :
    M.gammaVecY 1 = matC R ι * M.gammaBarX 1 * (matC R ι)ᵀ + M.matVecR 1 :=
  M.pseudoCorr_vecZ_self 1

/-- Helper: `Γ_{z⃗(t + 2), y⃗(t + 1)} = 𝒞 Γ_{x̄ y⃗}(t + 2, t + 1)`. -/
theorem pseudoCorr_vecZ_vecY_prev (M : TessarinePacketDropoutModel P R ι) (t : ℕ) :
    pseudoCorr P (M.vecZ (t + 2)) (M.vecY (t + 1)) =
      matC R ι * M.gammaBarXYPrev (t + 2) := by
  have hz : M.vecZ (t + 2) = fun ω ↦ matC R ι *ᵥ augVec (M.state (t + 2) ω) + M.vecV (t + 2) ω :=
    funext (M.vecZ_eq (t + 2))
  have hvy : pseudoCorr P (M.vecV (t + 2)) (M.vecY (t + 1)) = 0 := by
    rw [← pseudoCorr_conjTranspose (M.vecY_L2 (t + 1)) (M.vecV_L2 (t + 2)),
      M.pseudoCorr_vecY_vecV_of_lt (Nat.lt_succ_self (t + 1)), Matrix.conjTranspose_zero]
  rw [hz, pseudoCorr_add_left ((M.state_L2 (t + 2)).augVec.mulVec _) (M.vecV_L2 (t + 2))
      (M.vecY_L2 (t + 1)),
    pseudoCorr_mulVec_left _ (M.state_L2 (t + 2)).augVec (M.vecY_L2 (t + 1)), hvy, add_zero]
  rfl

/-- Observation auto-covariance recursion for all `t ≥ 2`. -/
theorem gammaVecY_succ_succ (M : TessarinePacketDropoutModel P R ι) (t : ℕ) :
    M.gammaVecY (t + 2) =
      matUpsilon R ι * (
        (realCorr P (M.vecGammaReal (t + 2)) (M.vecGammaReal (t + 2))).map
            (algebraMap ℝ Tessarine) ⊙
          (M.matPsi1 (t + 2) + (matUpsilon R ι)ᴴ * M.matVecR (t + 2) * matUpsilon R ι) +
        (realCorr P (M.vecGammaReal (t + 2)) (M.vecOneSubGammaReal (t + 2))).map
            (algebraMap ℝ Tessarine) ⊙ M.matPsi2 (t + 2) +
        (realCorr P (M.vecGammaReal (t + 2)) (M.vecOneSubGammaReal (t + 2)))ᵀ.map
            (algebraMap ℝ Tessarine) ⊙ (M.matPsi2 (t + 2))ᴴ +
        (realCorr P (M.vecOneSubGammaReal (t + 2)) (M.vecOneSubGammaReal (t + 2))).map
            (algebraMap ℝ Tessarine) ⊙ M.matPsi3 (t + 2)
      ) * (matUpsilon R ι)ᴴ := by
  have hy : M.vecY (t + 2) = fun ω ↦
      M.matDVecGamma (t + 2) ω *ᵥ M.vecZ (t + 2) ω +
      M.matDVecOneSubGamma (t + 2) ω *ᵥ M.vecY (t + 1) ω :=
    funext (M.vecY_succ_succ t)
  have hg_m : ∀ p, AEStronglyMeasurable (fun ω ↦ M.vecGammaReal (t + 2) ω p) P :=
    fun p ↦ (M.measurable_vecGammaReal_apply (t + 2) p).aestronglyMeasurable
  have h1g_m : ∀ p, AEStronglyMeasurable (fun ω ↦ M.vecOneSubGammaReal (t + 2) ω p) P :=
    fun p ↦ (measurable_const.sub (M.measurable_vecGammaReal_apply (t + 2) p)).aestronglyMeasurable
  have hg_b : ∀ p, ∃ C : ℝ, ∀ᵐ ω ∂P, |M.vecGammaReal (t + 2) ω p| ≤ C :=
    fun p ↦ ⟨1, M.gammaReal_ae_abs_le_one p.1 (t + 2) p.2.1 p.2.2⟩
  have h1g_b : ∀ p, ∃ C : ℝ, ∀ᵐ ω ∂P, |M.vecOneSubGammaReal (t + 2) ω p| ≤ C :=
    fun p ↦ ⟨1, M.one_sub_gammaReal_ae_abs_le_one p.1 (t + 2) p.2.1 p.2.2⟩
  have hz_pm := M.isPastMeasurable_vecZ (t + 2) (t + 2)
  have hy_pm := M.isPastMeasurable_vecY (Nat.lt_succ_self (t + 1))
  have h11 := pseudoCorr_sandwich_hadamard (matUpsilon R ι) (matUpsilon R ι)ᴴ
    (matUpsilon R ι) (matUpsilon R ι)ᴴ hg_m hg_m hg_b hg_b
    (M.vecZ_L2 (t + 2)) (M.vecZ_L2 (t + 2)) (fun p q ↦
      M.indepFun_gamma_past_mul_star (t + 2) (fun g ↦ g p * g q)
        ((measurable_pi_apply p).mul (measurable_pi_apply q))
        (matUpsilon R ι)ᴴ (matUpsilon R ι)ᴴ hz_pm hz_pm p q)
  have h12 := pseudoCorr_sandwich_hadamard (matUpsilon R ι) (matUpsilon R ι)ᴴ
    (matUpsilon R ι) (matUpsilon R ι)ᴴ hg_m h1g_m hg_b h1g_b
    (M.vecZ_L2 (t + 2)) (M.vecY_L2 (t + 1)) (fun p q ↦
      M.indepFun_gamma_past_mul_star (t + 2) (fun g ↦ g p * (1 - g q))
        ((measurable_pi_apply p).mul (measurable_const.sub (measurable_pi_apply q)))
        (matUpsilon R ι)ᴴ (matUpsilon R ι)ᴴ hz_pm hy_pm p q)
  have h21 := pseudoCorr_sandwich_hadamard (matUpsilon R ι) (matUpsilon R ι)ᴴ
    (matUpsilon R ι) (matUpsilon R ι)ᴴ h1g_m hg_m h1g_b hg_b
    (M.vecY_L2 (t + 1)) (M.vecZ_L2 (t + 2)) (fun p q ↦
      M.indepFun_gamma_past_mul_star (t + 2) (fun g ↦ (1 - g p) * g q)
        ((measurable_const.sub (measurable_pi_apply p)).mul (measurable_pi_apply q))
        (matUpsilon R ι)ᴴ (matUpsilon R ι)ᴴ hy_pm hz_pm p q)
  have h22 := pseudoCorr_sandwich_hadamard (matUpsilon R ι) (matUpsilon R ι)ᴴ
    (matUpsilon R ι) (matUpsilon R ι)ᴴ h1g_m h1g_m h1g_b h1g_b
    (M.vecY_L2 (t + 1)) (M.vecY_L2 (t + 1)) (fun p q ↦
      M.indepFun_gamma_past_mul_star (t + 2) (fun g ↦ (1 - g p) * (1 - g q))
        ((measurable_const.sub (measurable_pi_apply p)).mul
          (measurable_const.sub (measurable_pi_apply q)))
        (matUpsilon R ι)ᴴ (matUpsilon R ι)ᴴ hy_pm hy_pm p q)
  have hT_trans : realCorr P (M.vecOneSubGammaReal (t + 2)) (M.vecGammaReal (t + 2)) =
      (realCorr P (M.vecGammaReal (t + 2)) (M.vecOneSubGammaReal (t + 2)))ᵀ := by
    refine Matrix.ext fun p q ↦ ?_
    simp only [realCorr_apply, Matrix.transpose_apply, mul_comm]
  have hzz : (matUpsilon R ι)ᴴ * pseudoCorr P (M.vecZ (t + 2)) (M.vecZ (t + 2)) *
      (matUpsilon R ι)ᴴᴴ =
      M.matPsi1 (t + 2) + (matUpsilon R ι)ᴴ * M.matVecR (t + 2) * matUpsilon R ι := by
    rw [Matrix.conjTranspose_conjTranspose, M.pseudoCorr_vecZ_self (t + 2),
      Matrix.mul_add, Matrix.add_mul, matPsi1]
    simp only [Matrix.mul_assoc]
  have hzy : (matUpsilon R ι)ᴴ * pseudoCorr P (M.vecZ (t + 2)) (M.vecY (t + 1)) *
      (matUpsilon R ι)ᴴᴴ = M.matPsi2 (t + 2) := by
    rw [Matrix.conjTranspose_conjTranspose, M.pseudoCorr_vecZ_vecY_prev t, matPsi2]
    simp only [Matrix.mul_assoc]
  have hyz : (matUpsilon R ι)ᴴ * pseudoCorr P (M.vecY (t + 1)) (M.vecZ (t + 2)) *
      (matUpsilon R ι)ᴴᴴ = (M.matPsi2 (t + 2))ᴴ := by
    have hconj := congrArg Matrix.conjTranspose hzy
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose,
      pseudoCorr_conjTranspose (M.vecZ_L2 (t + 2)) (M.vecY_L2 (t + 1))] at hconj
    simpa [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using hconj
  have hyy : (matUpsilon R ι)ᴴ * pseudoCorr P (M.vecY (t + 1)) (M.vecY (t + 1)) *
      (matUpsilon R ι)ᴴᴴ = M.matPsi3 (t + 2) := by
    rw [Matrix.conjTranspose_conjTranspose, matPsi3]; rfl
  rw [gammaVecY, hy,
    pseudoCorr_add_left (M.matDVecGamma_mulVec_L2 (t + 2) (M.vecZ_L2 (t + 2)))
      (M.matDVecOneSubGamma_mulVec_L2 (t + 2) (M.vecY_L2 (t + 1)))
      ((M.matDVecGamma_mulVec_L2 (t + 2) (M.vecZ_L2 (t + 2))).add
        (M.matDVecOneSubGamma_mulVec_L2 (t + 2) (M.vecY_L2 (t + 1)))),
    pseudoCorr_add_right (M.matDVecGamma_mulVec_L2 (t + 2) (M.vecZ_L2 (t + 2)))
      (M.matDVecGamma_mulVec_L2 (t + 2) (M.vecZ_L2 (t + 2)))
      (M.matDVecOneSubGamma_mulVec_L2 (t + 2) (M.vecY_L2 (t + 1))),
    pseudoCorr_add_right (M.matDVecOneSubGamma_mulVec_L2 (t + 2) (M.vecY_L2 (t + 1)))
      (M.matDVecGamma_mulVec_L2 (t + 2) (M.vecZ_L2 (t + 2)))
      (M.matDVecOneSubGamma_mulVec_L2 (t + 2) (M.vecY_L2 (t + 1)))]
  change pseudoCorr P
        (fun ω ↦ (matUpsilon R ι * Matrix.diagonal (fun p ↦ algebraMap ℝ Tessarine
          (M.vecGammaReal (t + 2) ω p)) * (matUpsilon R ι)ᴴ) *ᵥ M.vecZ (t + 2) ω)
        (fun ω ↦ (matUpsilon R ι * Matrix.diagonal (fun p ↦ algebraMap ℝ Tessarine
          (M.vecGammaReal (t + 2) ω p)) * (matUpsilon R ι)ᴴ) *ᵥ M.vecZ (t + 2) ω) +
      pseudoCorr P
        (fun ω ↦ (matUpsilon R ι * Matrix.diagonal (fun p ↦ algebraMap ℝ Tessarine
          (M.vecGammaReal (t + 2) ω p)) * (matUpsilon R ι)ᴴ) *ᵥ M.vecZ (t + 2) ω)
        (fun ω ↦ (matUpsilon R ι * Matrix.diagonal (fun p ↦ algebraMap ℝ Tessarine
          (M.vecOneSubGammaReal (t + 2) ω p)) * (matUpsilon R ι)ᴴ) *ᵥ M.vecY (t + 1) ω) +
      (pseudoCorr P
        (fun ω ↦ (matUpsilon R ι * Matrix.diagonal (fun p ↦ algebraMap ℝ Tessarine
          (M.vecOneSubGammaReal (t + 2) ω p)) * (matUpsilon R ι)ᴴ) *ᵥ M.vecY (t + 1) ω)
        (fun ω ↦ (matUpsilon R ι * Matrix.diagonal (fun p ↦ algebraMap ℝ Tessarine
          (M.vecGammaReal (t + 2) ω p)) * (matUpsilon R ι)ᴴ) *ᵥ M.vecZ (t + 2) ω) +
      pseudoCorr P
        (fun ω ↦ (matUpsilon R ι * Matrix.diagonal (fun p ↦ algebraMap ℝ Tessarine
          (M.vecOneSubGammaReal (t + 2) ω p)) * (matUpsilon R ι)ᴴ) *ᵥ M.vecY (t + 1) ω)
        (fun ω ↦ (matUpsilon R ι * Matrix.diagonal (fun p ↦ algebraMap ℝ Tessarine
          (M.vecOneSubGammaReal (t + 2) ω p)) * (matUpsilon R ι)ᴴ) *ᵥ M.vecY (t + 1) ω)) = _
  rw [h11, h12, h21, h22, hzz, hzy, hyz, hyy, hT_trans]
  simp only [Matrix.mul_add, Matrix.add_mul, add_assoc]

end CausalOrthogonalityAndSecondOrder

end TessarinePacketDropoutModel

end Papers.arxiv_2410_14378
