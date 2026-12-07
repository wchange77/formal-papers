module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Calvo, J. I. Montijano, L. Rández,
   "Modified Singly-Runge–Kutta-TASE Methods for the Numerical Solution of Stiff Differential
   Equations", arXiv:2407.01785 (v1), https://arxiv.org/abs/2407.01785, DOI:
   https://doi.org/10.1007/s10915-025-02813-4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.AlgebraicStability
public import PaperLib.NumericalAnalysis.TimeIntegration.DeferredCorrection
public import PaperLib.NumericalAnalysis.TimeIntegration.RosenbrockWanner

/-!
# TASE Operators, Modified Singly-RKTASE Schemes, and Singly $W$-Methods

Core carriers and algebraic/stability definitions for Modified Singly-Runge–Kutta-TASE
(MSRKTASE) time-marching schemes and Steihaug–Wolfbrandt singly $W$-methods for stiff
initial value problems (`arXiv:2407.01785v1`, Sections 1 and 2).

## Main declarations

- `stabilizedField`, `rktaseOperator`, `singlyTaseOperator`, `lowerOnesMatrix`.
- `ModifiedSinglyRKTaseTableau`, `ModifiedSinglyRKTaseTableau.IsWellFormed`,
  `ModifiedSinglyRKTaseTableau.IsNormalizedBeta`, `ModifiedSinglyRKTaseTableau.IsSinglyRKTase`,
  `ModifiedSinglyRKTaseTableau.stageOperator`, `ModifiedSinglyRKTaseTableau.stagesNonauto`,
  `ModifiedSinglyRKTaseTableau.stepNonauto`, `ModifiedSinglyRKTaseTableau.stages`,
  `ModifiedSinglyRKTaseTableau.step`.
- `SinglyWTableau`, `SinglyWTableau.IsExplicitSinglyW`, `SinglyWTableau.gammaMat`,
  `SinglyWTableau.toRosenbrockWannerTableau`, `SinglyWTableau.stabilityTableau`,
  `SinglyWTableau.IsStageSol`, `SinglyWTableau.stages`, `SinglyWTableau.step`,
  `SinglyWTableau.stabilityFunction`, `SinglyWTableau.stabilityLimitInf`,
  `SinglyWTableau.IsAStable`, `SinglyWTableau.IsLStable`, `leftSector`,
  `SinglyWTableau.IsAThetaStable`, `SinglyWTableau.IsLThetaStable`.
- `stageBlockIdx`, `subStageIdx`, `stageSubIndex`,
  `ModifiedSinglyRKTaseTableau.toSinglyWTableau`.

## Source correspondence

- `Modified-SINGLY_TASE.tex` (`arXiv:2407.01785v1`):
  - Section 1, Eqs. (1)–(2) (`lines 109–128`): `stabilizedField`.
  - Section 1, Eq. (4) (`lines 142–145`): `rktaseOperator`.
  - Section 1, Eq. (5) (`lines 157–160`): `singlyTaseOperator`.
  - Section 1, Eqs. (7)–(8) (`lines 203–223`): `ModifiedSinglyRKTaseTableau`,
    `ModifiedSinglyRKTaseTableau.stageOperator`, `ModifiedSinglyRKTaseTableau.stagesNonauto`,
    `ModifiedSinglyRKTaseTableau.stepNonauto`, `ModifiedSinglyRKTaseTableau.stages`,
    `ModifiedSinglyRKTaseTableau.step`.
  - Section 2, singly $W$-methods and $(rs)$-stage representation (`lines 236–349`):
    `SinglyWTableau`, `SinglyWTableau.IsStageSol`, `SinglyWTableau.stages`, `SinglyWTableau.step`,
    `lowerOnesMatrix`, `ModifiedSinglyRKTaseTableau.toSinglyWTableau`.
  - Section 2, Eq. (9) and stability definitions (`lines 352–373`):
    `SinglyWTableau.stabilityFunction`, `SinglyWTableau.stabilityLimitInf`,
    `SinglyWTableau.IsAStable`, `SinglyWTableau.IsLStable`, `leftSector`,
    `SinglyWTableau.IsAThetaStable`, `SinglyWTableau.IsLThetaStable`.
-/

@[expose] public section

open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2407_01785

open NumericalAnalysis

/-! ### 1. TASE Operators and Stabilized Vector Fields -/

section StabilizedField
variable {n : Type*} [Fintype n]

/-- Stabilized right-hand side `(t, u) ↦ T(h) *ᵥ F(t, u)` transforming `Y'(t) = F(t, Y(t))` into
`U'(t) = T(h) F(t, U(t))` for step size `h`. -/
def stabilizedField (T : ℝ → Matrix n n ℝ) (F : ℝ → (n → ℝ) → (n → ℝ)) (h t : ℝ)
    (u : n → ℝ) : n → ℝ :=
  T h *ᵥ F t u

lemma stabilizedField_def (T : ℝ → Matrix n n ℝ) (F : ℝ → (n → ℝ) → (n → ℝ)) (h t : ℝ)
    (u : n → ℝ) : stabilizedField T F h t u = T h *ᵥ F t u := rfl

@[simp, grind =] lemma stabilizedField_apply (T : ℝ → Matrix n n ℝ)
    (F : ℝ → (n → ℝ) → (n → ℝ)) (h t : ℝ) (u : n → ℝ) :
    stabilizedField T F h t u = T h *ᵥ F t u := rfl

end StabilizedField

section TaseOperators
variable {n : Type*} [Fintype n] [DecidableEq n]

@[grind =] lemma stabilizedField_one (F : ℝ → (n → ℝ) → (n → ℝ)) (h t : ℝ) (u : n → ℝ) :
    stabilizedField (fun _ ↦ (1 : Matrix n n ℝ)) F h t u = F t u := by
  simp [stabilizedField]

/-- Multi-pole rational RKTASE operator `T(h) = ∑ j : Fin p, β_j • (I - (h * α_j) • W)⁻¹`. -/
noncomputable def rktaseOperator (p : ℕ) (α β : Fin p → ℝ) (W : Matrix n n ℝ) (h : ℝ) :
    Matrix n n ℝ :=
  ∑ j : Fin p, β j • (1 - (h * α j) • W)⁻¹

lemma rktaseOperator_def (p : ℕ) (α β : Fin p → ℝ) (W : Matrix n n ℝ) (h : ℝ) :
    rktaseOperator p α β W h = ∑ j : Fin p, β j • (1 - (h * α j) • W)⁻¹ := rfl

@[simp, grind =] lemma rktaseOperator_zero_step (p : ℕ) (α β : Fin p → ℝ) (W : Matrix n n ℝ) :
    rktaseOperator p α β W 0 = (∑ j : Fin p, β j) • (1 : Matrix n n ℝ) := by
  simp [rktaseOperator, Finset.sum_smul]

/-- Repeated-pole Singly-TASE operator
`T_r(h) = ∑ j : Fin r, β_j • ((I - (h * α) • W)⁻¹) ^ (j + 1)`. -/
noncomputable def singlyTaseOperator (r : ℕ) (α : ℝ) (β : Fin r → ℝ) (W : Matrix n n ℝ)
    (h : ℝ) : Matrix n n ℝ :=
  ∑ j : Fin r, β j • ((1 - (h * α) • W)⁻¹) ^ (j.1 + 1)

lemma singlyTaseOperator_def (r : ℕ) (α : ℝ) (β : Fin r → ℝ) (W : Matrix n n ℝ) (h : ℝ) :
    singlyTaseOperator r α β W h =
      ∑ j : Fin r, β j • ((1 - (h * α) • W)⁻¹) ^ (j.1 + 1) := rfl

@[simp, grind =] lemma singlyTaseOperator_zero_step (r : ℕ) (α : ℝ) (β : Fin r → ℝ)
    (W : Matrix n n ℝ) :
    singlyTaseOperator r α β W 0 = (∑ j : Fin r, β j) • (1 : Matrix n n ℝ) := by
  simp [singlyTaseOperator, Finset.sum_smul]

@[simp, grind =] lemma singlyTaseOperator_zero_matrix (r : ℕ) (α : ℝ) (β : Fin r → ℝ) (h : ℝ) :
    singlyTaseOperator r α β (0 : Matrix n n ℝ) h =
      (∑ j : Fin r, β j) • (1 : Matrix n n ℝ) := by
  simp [singlyTaseOperator, Finset.sum_smul]

@[simp, grind =] lemma singlyTaseOperator_zero_terms (α : ℝ) (β : Fin 0 → ℝ)
    (W : Matrix n n ℝ) (h : ℝ) :
    singlyTaseOperator 0 α β W h = 0 := by
  simp [singlyTaseOperator]

end TaseOperators

/-! ### 2. Modified Singly-RKTASE Tableaus and Stage Recursion -/

/-- An `s`-stage, `r`-term Modified Singly-Runge–Kutta-TASE (MSRKTASE) method consisting of an
underlying `s`-stage Runge–Kutta Butcher tableau `rk`, stage-dependent TASE coefficients
`beta : Matrix (Fin s) (Fin r) ℝ`, and positive shift parameter `alpha : ℝ`. -/
@[ext]
structure ModifiedSinglyRKTaseTableau (s r : ℕ) where
  /-- Underlying `s`-stage Runge–Kutta Butcher tableau `(A, b, c)`. -/
  rk : ButcherTableau s
  /-- Stage-dependent Singly-TASE coefficients `(β_{i,l})` of shape `s × r`. -/
  beta : Matrix (Fin s) (Fin r) ℝ
  /-- Shared implicitness parameter `α`. -/
  alpha : ℝ

namespace ModifiedSinglyRKTaseTableau

section Predicates
variable {s r : ℕ}

/-- `M.IsWellFormed` asserts that the underlying Runge–Kutta tableau is explicit and
node-consistent and that `0 < M.alpha`. -/
def IsWellFormed (M : ModifiedSinglyRKTaseTableau s r) : Prop :=
  M.rk.IsExplicit ∧ M.rk.IsNodeConsistent ∧ 0 < M.alpha

lemma isWellFormed_def (M : ModifiedSinglyRKTaseTableau s r) :
    M.IsWellFormed = (M.rk.IsExplicit ∧ M.rk.IsNodeConsistent ∧ 0 < M.alpha) := rfl

@[simp, grind =] lemma isWellFormed_iff {M : ModifiedSinglyRKTaseTableau s r} :
    M.IsWellFormed ↔ M.rk.IsExplicit ∧ M.rk.IsNodeConsistent ∧ 0 < M.alpha := Iff.rfl

/-- `M.IsNormalizedBeta` asserts the stage normalization `∑ l, β_{i,l} = 1` for every stage `i`. -/
def IsNormalizedBeta (M : ModifiedSinglyRKTaseTableau s r) : Prop :=
  ∀ i : Fin s, (∑ l : Fin r, M.beta i l) = 1

lemma isNormalizedBeta_def (M : ModifiedSinglyRKTaseTableau s r) :
    M.IsNormalizedBeta = ∀ i : Fin s, (∑ l : Fin r, M.beta i l) = 1 := rfl

@[simp, grind =] lemma isNormalizedBeta_iff {M : ModifiedSinglyRKTaseTableau s r} :
    M.IsNormalizedBeta ↔ ∀ i : Fin s, (∑ l : Fin r, M.beta i l) = 1 := Iff.rfl

/-- `M.IsSinglyRKTase` asserts that the TASE coefficients are stage-independent
(`β_{i₁,l} = β_{i₂,l}` for all stages `i₁, i₂` and powers `l`), recovering Singly-RKTASE. -/
def IsSinglyRKTase (M : ModifiedSinglyRKTaseTableau s r) : Prop :=
  ∀ i₁ i₂ : Fin s, ∀ l : Fin r, M.beta i₁ l = M.beta i₂ l

lemma isSinglyRKTase_def (M : ModifiedSinglyRKTaseTableau s r) :
    M.IsSinglyRKTase = ∀ i₁ i₂ : Fin s, ∀ l : Fin r, M.beta i₁ l = M.beta i₂ l := rfl

@[simp, grind =] lemma isSinglyRKTase_iff {M : ModifiedSinglyRKTaseTableau s r} :
    M.IsSinglyRKTase ↔ ∀ i₁ i₂ : Fin s, ∀ l : Fin r, M.beta i₁ l = M.beta i₂ l := Iff.rfl

end Predicates

section StepEvaluation
variable {s r : ℕ} {n : Type*} [Fintype n] [DecidableEq n]

/-- Stage-`i` Singly-TASE operator `T_i(h) = ∑ l : Fin r, β_{i,l} ((I - (h * α) • W)⁻¹)^(l + 1)`. -/
noncomputable def stageOperator (M : ModifiedSinglyRKTaseTableau s r) (i : Fin s)
    (W : Matrix n n ℝ) (h : ℝ) : Matrix n n ℝ :=
  singlyTaseOperator r M.alpha (M.beta i) W h

lemma stageOperator_def (M : ModifiedSinglyRKTaseTableau s r) (i : Fin s)
    (W : Matrix n n ℝ) (h : ℝ) :
    M.stageOperator i W h = singlyTaseOperator r M.alpha (M.beta i) W h := rfl

@[simp, grind =] lemma stageOperator_zero_step (M : ModifiedSinglyRKTaseTableau s r) (i : Fin s)
    (W : Matrix n n ℝ) :
    M.stageOperator i W 0 = (∑ l : Fin r, M.beta i l) • (1 : Matrix n n ℝ) := by
  simp [stageOperator]

/-- Recursive stage slopes `K_i = T_i(h) *ᵥ F(t₀ + c_i h, u₀ + h • ∑_{j < i} a_{ij} K_j)` of a
non-autonomous MSRKTASE step. -/
noncomputable def stagesNonauto (M : ModifiedSinglyRKTaseTableau s r)
    (F : ℝ → (n → ℝ) → (n → ℝ)) (W : Matrix n n ℝ) (t₀ h : ℝ) (u₀ : n → ℝ) :
    Fin s → (n → ℝ)
  | i =>
    let prev : Fin s → (n → ℝ) := fun j ↦
      if _ : j.1 < i.1 then M.stagesNonauto F W t₀ h u₀ j else 0
    M.stageOperator i W h *ᵥ
      F (t₀ + M.rk.nodes i * h)
        (u₀ + h • ∑ j ∈ Finset.univ.filter (· < i), M.rk.matrix i j • prev j)
termination_by i => i.1

/-- Unfolding identity for `ModifiedSinglyRKTaseTableau.stagesNonauto`. -/
theorem stagesNonauto_apply (M : ModifiedSinglyRKTaseTableau s r)
    (F : ℝ → (n → ℝ) → (n → ℝ)) (W : Matrix n n ℝ) (t₀ h : ℝ) (u₀ : n → ℝ) (i : Fin s) :
    M.stagesNonauto F W t₀ h u₀ i =
      M.stageOperator i W h *ᵥ
        F (t₀ + M.rk.nodes i * h)
          (u₀ + h • ∑ j ∈ Finset.univ.filter (· < i),
            M.rk.matrix i j • M.stagesNonauto F W t₀ h u₀ j) := by
  conv_lhs => rw [stagesNonauto]
  congr 2
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : j.1 < i.1 := Fin.lt_def.mp (Finset.mem_filter.mp hj).2
  simp [hji]

/-- Non-autonomous MSRKTASE one-step update `u₁ = u₀ + h • ∑ i, b_i • K_i`. -/
noncomputable def stepNonauto (M : ModifiedSinglyRKTaseTableau s r)
    (F : ℝ → (n → ℝ) → (n → ℝ)) (W : Matrix n n ℝ) (t₀ h : ℝ) (u₀ : n → ℝ) : n → ℝ :=
  u₀ + h • ∑ i : Fin s, M.rk.weights i • M.stagesNonauto F W t₀ h u₀ i

lemma stepNonauto_def (M : ModifiedSinglyRKTaseTableau s r)
    (F : ℝ → (n → ℝ) → (n → ℝ)) (W : Matrix n n ℝ) (t₀ h : ℝ) (u₀ : n → ℝ) :
    M.stepNonauto F W t₀ h u₀ =
      u₀ + h • ∑ i : Fin s, M.rk.weights i • M.stagesNonauto F W t₀ h u₀ i := rfl

@[simp, grind =] lemma stepNonauto_zero_step (M : ModifiedSinglyRKTaseTableau s r)
    (F : ℝ → (n → ℝ) → (n → ℝ)) (W : Matrix n n ℝ) (t₀ : ℝ) (u₀ : n → ℝ) :
    M.stepNonauto F W t₀ 0 u₀ = u₀ := by
  simp [stepNonauto]

/-- Autonomous MSRKTASE stage slopes `K_i = T_i(h) *ᵥ f(y₀ + h • ∑_{j < i} a_{ij} K_j)`. -/
noncomputable def stages (M : ModifiedSinglyRKTaseTableau s r) (f : (n → ℝ) → (n → ℝ))
    (W : Matrix n n ℝ) (h : ℝ) (y₀ : n → ℝ) : Fin s → (n → ℝ) :=
  M.stagesNonauto (fun _ y ↦ f y) W 0 h y₀

lemma stages_def (M : ModifiedSinglyRKTaseTableau s r) (f : (n → ℝ) → (n → ℝ))
    (W : Matrix n n ℝ) (h : ℝ) (y₀ : n → ℝ) :
    M.stages f W h y₀ = M.stagesNonauto (fun _ y ↦ f y) W 0 h y₀ := rfl

/-- Autonomous stage recurrence for `ModifiedSinglyRKTaseTableau.stages`. -/
theorem stages_apply (M : ModifiedSinglyRKTaseTableau s r) (f : (n → ℝ) → (n → ℝ))
    (W : Matrix n n ℝ) (h : ℝ) (y₀ : n → ℝ) (i : Fin s) :
    M.stages f W h y₀ i =
      M.stageOperator i W h *ᵥ
        f (y₀ + h • ∑ j ∈ Finset.univ.filter (· < i),
          M.rk.matrix i j • M.stages f W h y₀ j) := by
  simpa [stages] using M.stagesNonauto_apply (fun _ y ↦ f y) W 0 h y₀ i

/-- Autonomous MSRKTASE one-step update `y₁ = y₀ + h • ∑ i, b_i • K_i`. -/
noncomputable def step (M : ModifiedSinglyRKTaseTableau s r) (f : (n → ℝ) → (n → ℝ))
    (W : Matrix n n ℝ) (h : ℝ) (y₀ : n → ℝ) : n → ℝ :=
  M.stepNonauto (fun _ y ↦ f y) W 0 h y₀

lemma step_def (M : ModifiedSinglyRKTaseTableau s r) (f : (n → ℝ) → (n → ℝ))
    (W : Matrix n n ℝ) (h : ℝ) (y₀ : n → ℝ) :
    M.step f W h y₀ = M.stepNonauto (fun _ y ↦ f y) W 0 h y₀ := rfl

@[simp, grind =] lemma step_apply (M : ModifiedSinglyRKTaseTableau s r)
    (f : (n → ℝ) → (n → ℝ)) (W : Matrix n n ℝ) (h : ℝ) (y₀ : n → ℝ) :
    M.step f W h y₀ = y₀ + h • ∑ i : Fin s, M.rk.weights i • M.stages f W h y₀ i := rfl

@[grind =] lemma step_zero_step (M : ModifiedSinglyRKTaseTableau s r)
    (f : (n → ℝ) → (n → ℝ)) (W : Matrix n n ℝ) (y₀ : n → ℝ) :
    M.step f W 0 y₀ = y₀ := by
  simp [step]

end StepEvaluation

end ModifiedSinglyRKTaseTableau

/-! ### 3. Steihaug–Wolfbrandt Singly $W$-Methods and Linear Stability -/

/-- Strictly lower-triangular `r × r` matrix `L_r` with `(L_r)_{u,v} = 1` for `v < u` and `0`
for `u ≤ v`. -/
def lowerOnesMatrix (r : ℕ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun u v ↦ if v < u then 1 else 0

lemma lowerOnesMatrix_def (r : ℕ) :
    lowerOnesMatrix r = Matrix.of fun u v ↦ if v < u then 1 else 0 := rfl

@[simp, grind =] lemma lowerOnesMatrix_apply (r : ℕ) (u v : Fin r) :
    lowerOnesMatrix r u v = if v < u then 1 else 0 := rfl

lemma lowerOnesMatrix_apply_of_le {r : ℕ} {u v : Fin r} (h : u ≤ v) :
    lowerOnesMatrix r u v = 0 := by
  simp [not_lt.mpr h]

lemma lowerOnesMatrix_apply_of_lt {r : ℕ} {u v : Fin r} (h : v < u) :
    lowerOnesMatrix r u v = 1 := by
  simp [h]

/-- Closed left-plane sector `{z : ℂ | z ≠ 0 ∧ |arg (-z)| ≤ θ}` of half-angle `θ` around the
negative real axis. -/
def leftSector (θ : ℝ) : Set ℂ :=
  {z : ℂ | z ≠ 0 ∧ |Complex.arg (-z)| ≤ θ}

lemma leftSector_def (θ : ℝ) :
    leftSector θ = {z : ℂ | z ≠ 0 ∧ |Complex.arg (-z)| ≤ θ} := rfl

@[simp, grind =] lemma mem_leftSector_iff {θ : ℝ} {z : ℂ} :
    z ∈ leftSector θ ↔ z ≠ 0 ∧ |Complex.arg (-z)| ≤ θ := Iff.rfl

/-- An `sHat`-stage Steihaug–Wolfbrandt singly $W$-method tableau `(ĉ, Â, L, b̂, α)`. -/
@[ext]
structure SinglyWTableau (sHat : ℕ) where
  /-- Stage evaluation coefficient matrix `Â ∈ ℝ^{sHat × sHat}`. -/
  aHat : Matrix (Fin sHat) (Fin sHat) ℝ
  /-- Strictly lower-triangular stage linearization matrix `L ∈ ℝ^{sHat × sHat}`. -/
  lMat : Matrix (Fin sHat) (Fin sHat) ℝ
  /-- Quadrature weight vector `b̂ ∈ ℝ^{sHat}`. -/
  bHat : Fin sHat → ℝ
  /-- Stage node vector `ĉ ∈ ℝ^{sHat}`. -/
  cHat : Fin sHat → ℝ
  /-- Shared implicitness parameter `α ∈ ℝ`. -/
  alpha : ℝ

namespace SinglyWTableau

section StructureAndStages
variable {sHat : ℕ}

/-- `W.IsExplicitSinglyW` asserts that `Â` and `L` are strictly lower triangular and `ĉ = Â 1`. -/
def IsExplicitSinglyW (W : SinglyWTableau sHat) : Prop :=
  (∀ i j : Fin sHat, i ≤ j → W.aHat i j = 0) ∧
    (∀ i j : Fin sHat, i ≤ j → W.lMat i j = 0) ∧
    ∀ i : Fin sHat, W.cHat i = ∑ j : Fin sHat, W.aHat i j

lemma isExplicitSinglyW_def (W : SinglyWTableau sHat) :
    W.IsExplicitSinglyW =
      ((∀ i j : Fin sHat, i ≤ j → W.aHat i j = 0) ∧
        (∀ i j : Fin sHat, i ≤ j → W.lMat i j = 0) ∧
        ∀ i : Fin sHat, W.cHat i = ∑ j : Fin sHat, W.aHat i j) := rfl

@[simp, grind =] lemma isExplicitSinglyW_iff {W : SinglyWTableau sHat} :
    W.IsExplicitSinglyW ↔
      (∀ i j : Fin sHat, i ≤ j → W.aHat i j = 0) ∧
        (∀ i j : Fin sHat, i ≤ j → W.lMat i j = 0) ∧
        ∀ i : Fin sHat, W.cHat i = ∑ j : Fin sHat, W.aHat i j := Iff.rfl

/-- Modified linearization matrix `Γ = α • (I + L)`. -/
def gammaMat (W : SinglyWTableau sHat) : Matrix (Fin sHat) (Fin sHat) ℝ :=
  W.alpha • (1 + W.lMat)

lemma gammaMat_def (W : SinglyWTableau sHat) :
    W.gammaMat = W.alpha • (1 + W.lMat) := rfl

@[simp, grind =] lemma gammaMat_apply (W : SinglyWTableau sHat) (i j : Fin sHat) :
    W.gammaMat i j = W.alpha * ((1 : Matrix (Fin sHat) (Fin sHat) ℝ) i j + W.lMat i j) := by
  simp [gammaMat]

/-- Canonical embedding of `SinglyWTableau` into `RosenbrockWannerTableau`. -/
def toRosenbrockWannerTableau (W : SinglyWTableau sHat) : RosenbrockWannerTableau sHat where
  alpha := W.aHat
  gamma := W.gammaMat
  b := W.bHat
  bHat := W.bHat

lemma toRosenbrockWannerTableau_def (W : SinglyWTableau sHat) :
    W.toRosenbrockWannerTableau = ⟨W.aHat, W.gammaMat, W.bHat, W.bHat⟩ := rfl

@[simp] lemma toRosenbrockWannerTableau_alpha (W : SinglyWTableau sHat) :
    W.toRosenbrockWannerTableau.alpha = W.aHat := rfl

@[simp] lemma toRosenbrockWannerTableau_gamma (W : SinglyWTableau sHat) :
    W.toRosenbrockWannerTableau.gamma = W.gammaMat := rfl

@[simp] lemma toRosenbrockWannerTableau_b (W : SinglyWTableau sHat) :
    W.toRosenbrockWannerTableau.b = W.bHat := rfl

/-- Associated Butcher tableau `(Â + Γ, b̂, ĉ)` whose Runge–Kutta stability function equals the
linear stability function `R̂(z) = 1 + z b̂ᵀ (I - z(Â + Γ))⁻¹ 1` of the singly $W$-method. -/
def stabilityTableau (W : SinglyWTableau sHat) : ButcherTableau sHat where
  matrix := W.aHat + W.gammaMat
  weights := W.bHat
  nodes := W.cHat

lemma stabilityTableau_def (W : SinglyWTableau sHat) :
    W.stabilityTableau = ⟨W.aHat + W.gammaMat, W.bHat, W.cHat⟩ := rfl

@[simp] lemma stabilityTableau_matrix (W : SinglyWTableau sHat) :
    W.stabilityTableau.matrix = W.aHat + W.gammaMat := rfl

@[simp] lemma stabilityTableau_weights (W : SinglyWTableau sHat) :
    W.stabilityTableau.weights = W.bHat := rfl

@[simp] lemma stabilityTableau_nodes (W : SinglyWTableau sHat) :
    W.stabilityTableau.nodes = W.cHat := rfl

/-- Underlying pure Runge–Kutta Butcher tableau `(Â, b̂, ĉ)` capturing the `Γ`-free order
conditions of `W`. -/
def underlyingRKTableau (W : SinglyWTableau sHat) : ButcherTableau sHat where
  matrix := W.aHat
  weights := W.bHat
  nodes := W.cHat

lemma underlyingRKTableau_def (W : SinglyWTableau sHat) :
    W.underlyingRKTableau = ⟨W.aHat, W.bHat, W.cHat⟩ := rfl

@[simp] lemma underlyingRKTableau_matrix (W : SinglyWTableau sHat) :
    W.underlyingRKTableau.matrix = W.aHat := rfl

@[simp] lemma underlyingRKTableau_weights (W : SinglyWTableau sHat) :
    W.underlyingRKTableau.weights = W.bHat := rfl

@[simp] lemma underlyingRKTableau_nodes (W : SinglyWTableau sHat) :
    W.underlyingRKTableau.nodes = W.cHat := rfl

section MatrixEval
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Stage equation predicate `(I - h α W_mat) *ᵥ K̂_i = h f(y₀ + ∑_{j < i} â_{ij} K̂_j) +
(h α) W_mat *ᵥ ∑_{j < i} l_{ij} K̂_j` for an autonomous singly $W$-method step. -/
def IsStageSol (W : SinglyWTableau sHat) (f : (n → ℝ) → (n → ℝ)) (WMat : Matrix n n ℝ)
    (h : ℝ) (y₀ : n → ℝ) (kHat : Fin sHat → (n → ℝ)) : Prop :=
  ∀ i : Fin sHat,
    (1 - (h * W.alpha) • WMat) *ᵥ kHat i =
      h • f (y₀ + ∑ j ∈ Finset.univ.filter (· < i), W.aHat i j • kHat j) +
        (h * W.alpha) • (WMat *ᵥ ∑ j ∈ Finset.univ.filter (· < i), W.lMat i j • kHat j)

lemma isStageSol_def (W : SinglyWTableau sHat) (f : (n → ℝ) → (n → ℝ)) (WMat : Matrix n n ℝ)
    (h : ℝ) (y₀ : n → ℝ) (kHat : Fin sHat → (n → ℝ)) :
    W.IsStageSol f WMat h y₀ kHat =
      ∀ i : Fin sHat,
        (1 - (h * W.alpha) • WMat) *ᵥ kHat i =
          h • f (y₀ + ∑ j ∈ Finset.univ.filter (· < i), W.aHat i j • kHat j) +
            (h * W.alpha) • (WMat *ᵥ ∑ j ∈ Finset.univ.filter (· < i), W.lMat i j • kHat j) :=
  rfl

@[simp, grind =] lemma isStageSol_iff {W : SinglyWTableau sHat} {f : (n → ℝ) → (n → ℝ)}
    {WMat : Matrix n n ℝ} {h : ℝ} {y₀ : n → ℝ} {kHat : Fin sHat → (n → ℝ)} :
    W.IsStageSol f WMat h y₀ kHat ↔
      ∀ i : Fin sHat,
        (1 - (h * W.alpha) • WMat) *ᵥ kHat i =
          h • f (y₀ + ∑ j ∈ Finset.univ.filter (· < i), W.aHat i j • kHat j) +
            (h * W.alpha) • (WMat *ᵥ ∑ j ∈ Finset.univ.filter (· < i), W.lMat i j • kHat j) :=
  Iff.rfl

/-- Forward-substitution stage solver `K̂_i` for an autonomous singly $W$-method step via
`RosenbrockWannerTableau.matrixStages`. -/
noncomputable def stages (W : SinglyWTableau sHat) (f : (n → ℝ) → (n → ℝ))
    (WMat : Matrix n n ℝ) (h : ℝ) (y₀ : n → ℝ) : Fin sHat → (n → ℝ) :=
  W.toRosenbrockWannerTableau.matrixStages W.alpha 1 (fun y _ ↦ f y) WMat 0 y₀ 0 h

lemma stages_def (W : SinglyWTableau sHat) (f : (n → ℝ) → (n → ℝ)) (WMat : Matrix n n ℝ)
    (h : ℝ) (y₀ : n → ℝ) :
    W.stages f WMat h y₀ =
      W.toRosenbrockWannerTableau.matrixStages W.alpha 1 (fun y _ ↦ f y) WMat 0 y₀ 0 h := rfl

/-- Explicit stage recurrence for `SinglyWTableau.stages`. -/
theorem stages_apply (W : SinglyWTableau sHat) (f : (n → ℝ) → (n → ℝ)) (WMat : Matrix n n ℝ)
    (h : ℝ) (y₀ : n → ℝ) (i : Fin sHat) :
    W.stages f WMat h y₀ i =
      (1 - (h * W.alpha) • WMat)⁻¹ *ᵥ
        (h • f (y₀ + ∑ j ∈ Finset.univ.filter (· < i),
            W.aHat i j • W.stages f WMat h y₀ j) +
          (h * W.alpha) • (WMat *ᵥ ∑ j ∈ Finset.univ.filter (· < i),
            W.lMat i j • W.stages f WMat h y₀ j)) := by
  rw [stages_def, RosenbrockWannerTableau.matrixStages_apply]
  have hmul : W.alpha * h = h * W.alpha := mul_comm W.alpha h
  have hsum :
      h • (WMat *ᵥ ∑ j ∈ Finset.univ.filter (· < i),
          W.toRosenbrockWannerTableau.gamma i j •
            W.toRosenbrockWannerTableau.matrixStages W.alpha 1 (fun y _ ↦ f y) WMat 0 y₀ 0 h j) =
        (h * W.alpha) • (WMat *ᵥ ∑ j ∈ Finset.univ.filter (· < i),
          W.lMat i j • W.stages f WMat h y₀ j) := by
    have hinner :
        (∑ j ∈ Finset.univ.filter (· < i),
            W.toRosenbrockWannerTableau.gamma i j •
              W.toRosenbrockWannerTableau.matrixStages W.alpha 1 (fun y _ ↦ f y) WMat 0 y₀ 0 h j) =
          W.alpha • ∑ j ∈ Finset.univ.filter (· < i),
            W.lMat i j • W.stages f WMat h y₀ j := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : i ≠ j := (Finset.mem_filter.mp hj).2.ne'
      simp [hne, stages_def, smul_smul]
    rw [hinner, Matrix.mulVec_smul, smul_smul]
  rw [hmul, RosenbrockWannerTableau.stageState_def, toRosenbrockWannerTableau_alpha, hsum,
    smul_zero, add_zero]
  rfl

@[simp, grind =] lemma stages_zero_step (W : SinglyWTableau sHat) (f : (n → ℝ) → (n → ℝ))
    (WMat : Matrix n n ℝ) (y₀ : n → ℝ) :
    W.stages f WMat 0 y₀ = 0 := by
  ext i k
  rw [stages_apply]
  simp

/-- Autonomous singly $W$-method one-step update `Y_{n+1} = Y_n + ∑ i, b̂_i • K̂_i`. -/
noncomputable def step (W : SinglyWTableau sHat) (f : (n → ℝ) → (n → ℝ))
    (WMat : Matrix n n ℝ) (h : ℝ) (y₀ : n → ℝ) : n → ℝ :=
  y₀ + ∑ i : Fin sHat, W.bHat i • W.stages f WMat h y₀ i

lemma step_def (W : SinglyWTableau sHat) (f : (n → ℝ) → (n → ℝ)) (WMat : Matrix n n ℝ)
    (h : ℝ) (y₀ : n → ℝ) :
    W.step f WMat h y₀ = y₀ + ∑ i : Fin sHat, W.bHat i • W.stages f WMat h y₀ i := rfl

@[simp, grind =] lemma step_zero_step (W : SinglyWTableau sHat) (f : (n → ℝ) → (n → ℝ))
    (WMat : Matrix n n ℝ) (y₀ : n → ℝ) :
    W.step f WMat 0 y₀ = y₀ := by
  simp [step]

end MatrixEval

/-! ### 4. Stability Function, Limit at Infinity, and $A$/$L$/$A(\theta)$/$L(\theta)$-Stability -/

/-- Linear stability function `R̂(z) = 1 + z b̂ᵀ (I - z(Â + Γ))⁻¹ 1` of a singly $W$-method
(extended by `0` at poles where `det(I - z(Â + Γ)) = 0`). -/
noncomputable def stabilityFunction (W : SinglyWTableau sHat) (z : ℂ) : ℂ :=
  W.stabilityTableau.stabilityFunction z

lemma stabilityFunction_def (W : SinglyWTableau sHat) (z : ℂ) :
    W.stabilityFunction z = W.stabilityTableau.stabilityFunction z := rfl

@[simp] lemma stabilityFunction_zero (W : SinglyWTableau sHat) :
    W.stabilityFunction 0 = 1 :=
  W.stabilityTableau.stabilityFunction_zero

/-- Asymptotic stability value `R̂(∞) = 1 - b̂ᵀ (Â + Γ)⁻¹ 1` when `Â + Γ` is invertible, and `0`
otherwise. -/
noncomputable def stabilityLimitInf (W : SinglyWTableau sHat) : ℝ :=
  have := Classical.propDecidable (IsUnit (W.aHat + W.gammaMat).det)
  if IsUnit (W.aHat + W.gammaMat).det then
    1 - dotProduct W.bHat ((W.aHat + W.gammaMat)⁻¹ *ᵥ 1)
  else 0

lemma stabilityLimitInf_def (W : SinglyWTableau sHat) :
    W.stabilityLimitInf =
      have := Classical.propDecidable (IsUnit (W.aHat + W.gammaMat).det)
      if IsUnit (W.aHat + W.gammaMat).det then
        1 - dotProduct W.bHat ((W.aHat + W.gammaMat)⁻¹ *ᵥ 1)
      else 0 := rfl

@[simp, grind =] lemma stabilityLimitInf_of_det_ne_zero (W : SinglyWTableau sHat)
    (hdet : (W.aHat + W.gammaMat).det ≠ 0) :
    W.stabilityLimitInf = 1 - dotProduct W.bHat ((W.aHat + W.gammaMat)⁻¹ *ᵥ 1) := by
  classical
  rw [stabilityLimitInf_def]
  exact ite_eq_left (isUnit_iff_ne_zero.mpr hdet)

@[simp, grind =] lemma stabilityLimitInf_of_det_eq_zero (W : SinglyWTableau sHat)
    (hdet : (W.aHat + W.gammaMat).det = 0) :
    W.stabilityLimitInf = 0 := by
  classical
  rw [stabilityLimitInf_def]
  exact ite_eq_right (by simp [hdet])

/-- `W.IsAStable` holds if `R̂` has no poles and satisfies `‖R̂(z)‖ ≤ 1` on `{z : ℂ | z.re ≤ 0}`. -/
def IsAStable (W : SinglyWTableau sHat) : Prop :=
  W.stabilityTableau.IsAStable

lemma isAStable_def (W : SinglyWTableau sHat) :
    W.IsAStable = W.stabilityTableau.IsAStable := rfl

@[simp, grind =] lemma isAStable_iff {W : SinglyWTableau sHat} :
    W.IsAStable ↔
      ∀ z : ℂ, z.re ≤ 0 →
        (W.stabilityTableau.stabilityPencil z).det ≠ 0 ∧ ‖W.stabilityFunction z‖ ≤ 1 :=
  ButcherTableau.isAStable_iff

/-- `W.IsLStable` holds if `W` is $A$-stable and `R̂(z) → 0` as `|z| → ∞`. -/
def IsLStable (W : SinglyWTableau sHat) : Prop :=
  W.stabilityTableau.IsLStable

lemma isLStable_def (W : SinglyWTableau sHat) :
    W.IsLStable = W.stabilityTableau.IsLStable := rfl

@[simp, grind =] lemma isLStable_iff {W : SinglyWTableau sHat} :
    W.IsLStable ↔
      W.IsAStable ∧ Filter.Tendsto W.stabilityFunction (Bornology.cobounded ℂ) (𝓝 0) :=
  ButcherTableau.isLStable_iff

/-- `W.IsAThetaStable θ` holds if `R̂` has no poles and satisfies `‖R̂(z)‖ < 1` for all `z ≠ 0`
with `|arg (-z)| ≤ θ`. -/
def IsAThetaStable (W : SinglyWTableau sHat) (θ : ℝ) : Prop :=
  ∀ z ∈ leftSector θ,
    (W.stabilityTableau.stabilityPencil z).det ≠ 0 ∧ ‖W.stabilityFunction z‖ < 1

lemma isAThetaStable_def (W : SinglyWTableau sHat) (θ : ℝ) :
    W.IsAThetaStable θ =
      ∀ z ∈ leftSector θ,
        (W.stabilityTableau.stabilityPencil z).det ≠ 0 ∧ ‖W.stabilityFunction z‖ < 1 := rfl

@[simp, grind =] lemma isAThetaStable_iff {W : SinglyWTableau sHat} {θ : ℝ} :
    W.IsAThetaStable θ ↔
      ∀ z ∈ leftSector θ,
        (W.stabilityTableau.stabilityPencil z).det ≠ 0 ∧ ‖W.stabilityFunction z‖ < 1 := Iff.rfl

/-- `W.IsLThetaStable θ` holds if `W` is $A(\theta)$-stable and `R̂(z) → 0` as `|z| → ∞`. -/
def IsLThetaStable (W : SinglyWTableau sHat) (θ : ℝ) : Prop :=
  W.IsAThetaStable θ ∧ Filter.Tendsto W.stabilityFunction (Bornology.cobounded ℂ) (𝓝 0)

lemma isLThetaStable_def (W : SinglyWTableau sHat) (θ : ℝ) :
    W.IsLThetaStable θ =
      (W.IsAThetaStable θ ∧ Filter.Tendsto W.stabilityFunction (Bornology.cobounded ℂ) (𝓝 0)) :=
  rfl

@[simp, grind =] lemma isLThetaStable_iff {W : SinglyWTableau sHat} {θ : ℝ} :
    W.IsLThetaStable θ ↔
      W.IsAThetaStable θ ∧ Filter.Tendsto W.stabilityFunction (Bornology.cobounded ℂ) (𝓝 0) :=
  Iff.rfl

end StructureAndStages

end SinglyWTableau

/-! ### 5. Block-Index Bijection and $(rs)$-Stage Singly $W$-Method Embedding -/

section BlockEmbedding

/-- Outer Runge–Kutta stage index `m / r : Fin s` of a combined stage `m : Fin (s * r)`. -/
def stageBlockIdx {s r : ℕ} (m : Fin (s * r)) : Fin s :=
  ⟨m.1 / r, by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · exact absurd m.2 (by simp)
    · exact Nat.div_lt_of_lt_mul (m.2.trans_eq (Nat.mul_comm s r))⟩

/-- Inner TASE substage index `m % r : Fin r` of a combined stage `m : Fin (s * r)`. -/
def subStageIdx {s r : ℕ} (m : Fin (s * r)) : Fin r :=
  ⟨m.1 % r, by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · exact absurd m.2 (by simp)
    · exact Nat.mod_lt m.1 hr⟩

/-- Combined stage index `r * i + l : Fin (s * r)` for stage `i : Fin s` and substage `l`. -/
def stageSubIndex {s r : ℕ} (i : Fin s) (l : Fin r) : Fin (s * r) :=
  ⟨i.1 * r + l.1, by
    have hi : i.1 + 1 ≤ s := Nat.succ_le_of_lt i.2
    calc
      i.1 * r + l.1 < i.1 * r + r := Nat.add_lt_add_left l.2 (i.1 * r)
      _ = (i.1 + 1) * r := by ring
      _ ≤ s * r := Nat.mul_le_mul_right r hi⟩

@[simp] lemma val_stageBlockIdx {s r : ℕ} (m : Fin (s * r)) :
    (stageBlockIdx m).1 = m.1 / r := rfl

@[simp] lemma val_subStageIdx {s r : ℕ} (m : Fin (s * r)) :
    (subStageIdx m).1 = m.1 % r := rfl

@[simp] lemma val_stageSubIndex {s r : ℕ} (i : Fin s) (l : Fin r) :
    (stageSubIndex i l).1 = i.1 * r + l.1 := rfl

@[simp] lemma stageBlockIdx_stageSubIndex {s r : ℕ} (i : Fin s) (l : Fin r) :
    stageBlockIdx (stageSubIndex i l) = i := by
  ext
  simp only [val_stageBlockIdx, val_stageSubIndex]
  have hr : 0 < r := Nat.zero_lt_of_lt l.2
  rw [Nat.mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt l.2, Nat.add_zero]

@[simp] lemma subStageIdx_stageSubIndex {s r : ℕ} (i : Fin s) (l : Fin r) :
    subStageIdx (stageSubIndex i l) = l := by
  ext
  simp only [val_subStageIdx, val_stageSubIndex]
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt l.2]

@[simp] lemma stageSubIndex_stageBlockIdx_subStageIdx {s r : ℕ} (m : Fin (s * r)) :
    stageSubIndex (stageBlockIdx m) (subStageIdx m) = m := by
  ext
  simp only [val_stageSubIndex, val_stageBlockIdx, val_subStageIdx]
  rw [Nat.mul_comm, Nat.div_add_mod]

/-- Order-preserving equivalence `(i, l) ↦ r * i + l` between `Fin s × Fin r` and `Fin (s * r)`. -/
def stageSubEquiv (s r : ℕ) : Fin s × Fin r ≃ Fin (s * r) where
  toFun p := stageSubIndex p.1 p.2
  invFun m := (stageBlockIdx m, subStageIdx m)
  left_inv p := by simp
  right_inv m := by simp

@[simp] lemma stageSubEquiv_apply {s r : ℕ} (p : Fin s × Fin r) :
    stageSubEquiv s r p = stageSubIndex p.1 p.2 := rfl

@[simp] lemma stageSubEquiv_symm_apply {s r : ℕ} (m : Fin (s * r)) :
    (stageSubEquiv s r).symm m = (stageBlockIdx m, subStageIdx m) := rfl

/-- Summation over `Fin (s * r)` splits into nested sums over `Fin s` and `Fin r`. -/
theorem sum_fin_mul_eq {s r : ℕ} {M : Type*} [AddCommMonoid M] (g : Fin (s * r) → M) :
    (∑ m : Fin (s * r), g m) = ∑ i : Fin s, ∑ l : Fin r, g (stageSubIndex i l) := by
  rw [← (stageSubEquiv s r).sum_comp]
  simp [Fintype.sum_prod_type]

/-- Lexicographic characterization of `<` on `stageSubIndex`. -/
theorem stageSubIndex_lt_iff {s r : ℕ} {i₁ i₂ : Fin s} {l₁ l₂ : Fin r} :
    stageSubIndex i₁ l₁ < stageSubIndex i₂ l₂ ↔
      i₁ < i₂ ∨ (i₁ = i₂ ∧ l₁ < l₂) := by
  simp only [Fin.lt_def, Fin.ext_iff, val_stageSubIndex]
  constructor
  · intro h
    rcases lt_trichotomy i₁.1 i₂.1 with hi | hi | hi
    · exact Or.inl hi
    · rw [hi] at h
      exact Or.inr ⟨hi, Nat.lt_of_add_lt_add_left h⟩
    · exfalso
      have hle : i₂.1 + 1 ≤ i₁.1 := Nat.succ_le_of_lt hi
      have hbound : i₂.1 * r + l₂.1 < i₁.1 * r + l₁.1 := calc
        i₂.1 * r + l₂.1 < i₂.1 * r + r := Nat.add_lt_add_left l₂.2 _
        _ = (i₂.1 + 1) * r := by ring
        _ ≤ i₁.1 * r := Nat.mul_le_mul_right r hle
        _ ≤ i₁.1 * r + l₁.1 := Nat.le_add_right _ _
      exact Nat.lt_asymm h hbound
  · rintro (hi | ⟨hieq, hl⟩)
    · have hle : i₁.1 + 1 ≤ i₂.1 := Nat.succ_le_of_lt hi
      calc
        i₁.1 * r + l₁.1 < i₁.1 * r + r := Nat.add_lt_add_left l₁.2 _
        _ = (i₁.1 + 1) * r := by ring
        _ ≤ i₂.1 * r := Nat.mul_le_mul_right r hle
        _ ≤ i₂.1 * r + l₂.1 := Nat.le_add_right _ _
    · rw [hieq]
      exact Nat.add_lt_add_left hl _

/-- Equivalent `(s * r)`-stage Steihaug–Wolfbrandt singly $W$-method associated with an `s`-stage,
`r`-term MSRKTASE method `M` (`L = diag(L_r, ..., L_r)`, `Â_{i,j} = a_{ij} 1 β_jᵀ` for `j < i`,
`b̂_{i,l} = b_i β_{i,l}`, `ĉ = Â 1`). -/
def ModifiedSinglyRKTaseTableau.toSinglyWTableau {s r : ℕ}
    (M : ModifiedSinglyRKTaseTableau s r) : SinglyWTableau (s * r) where
  aHat := Matrix.of fun m n ↦
    if stageBlockIdx n < stageBlockIdx m then
      M.rk.matrix (stageBlockIdx m) (stageBlockIdx n) * M.beta (stageBlockIdx n) (subStageIdx n)
    else 0
  lMat := Matrix.of fun m n ↦
    if stageBlockIdx m = stageBlockIdx n then
      lowerOnesMatrix r (subStageIdx m) (subStageIdx n)
    else 0
  bHat := fun m ↦ M.rk.weights (stageBlockIdx m) * M.beta (stageBlockIdx m) (subStageIdx m)
  cHat := fun m ↦
    ∑ n : Fin (s * r),
      if stageBlockIdx n < stageBlockIdx m then
        M.rk.matrix (stageBlockIdx m) (stageBlockIdx n) * M.beta (stageBlockIdx n) (subStageIdx n)
      else 0
  alpha := M.alpha

namespace ModifiedSinglyRKTaseTableau

variable {s r : ℕ}

@[simp, grind =] lemma toSinglyWTableau_aHat_apply (M : ModifiedSinglyRKTaseTableau s r)
    (m n : Fin (s * r)) :
    M.toSinglyWTableau.aHat m n =
      if stageBlockIdx n < stageBlockIdx m then
        M.rk.matrix (stageBlockIdx m) (stageBlockIdx n) *
          M.beta (stageBlockIdx n) (subStageIdx n)
      else 0 := rfl

@[simp, grind =] lemma toSinglyWTableau_lMat_apply (M : ModifiedSinglyRKTaseTableau s r)
    (m n : Fin (s * r)) :
    M.toSinglyWTableau.lMat m n =
      if stageBlockIdx m = stageBlockIdx n then
        lowerOnesMatrix r (subStageIdx m) (subStageIdx n)
      else 0 := rfl

@[simp, grind =] lemma toSinglyWTableau_bHat_apply (M : ModifiedSinglyRKTaseTableau s r)
    (m : Fin (s * r)) :
    M.toSinglyWTableau.bHat m =
      M.rk.weights (stageBlockIdx m) * M.beta (stageBlockIdx m) (subStageIdx m) := rfl

@[simp, grind =] lemma toSinglyWTableau_cHat_apply (M : ModifiedSinglyRKTaseTableau s r)
    (m : Fin (s * r)) :
    M.toSinglyWTableau.cHat m = ∑ n : Fin (s * r), M.toSinglyWTableau.aHat m n := rfl

@[simp, grind =] lemma toSinglyWTableau_alpha (M : ModifiedSinglyRKTaseTableau s r) :
    M.toSinglyWTableau.alpha = M.alpha := rfl

/-- The `(s * r)`-stage $W$-method tableau `M.toSinglyWTableau` is always an explicit singly
$W$-method (`Â` and `L` strictly lower triangular, `ĉ = Â 1`). -/
theorem toSinglyWTableau_isExplicitSinglyW (M : ModifiedSinglyRKTaseTableau s r) :
    M.toSinglyWTableau.IsExplicitSinglyW := by
  refine ⟨fun m n hmn ↦ ?_, fun m n hmn ↦ ?_, fun m ↦ rfl⟩
  · rw [toSinglyWTableau_aHat_apply, ite_eq_right_iff]
    intro hlt
    exfalso
    have hmn' : stageSubIndex (stageBlockIdx m) (subStageIdx m) ≤
        stageSubIndex (stageBlockIdx n) (subStageIdx n) := by
      simpa using hmn
    rcases eq_or_lt_of_le hmn' with heq | hlt'
    · have hib : stageBlockIdx m = stageBlockIdx n := by
        simpa using congrArg stageBlockIdx heq
      exact hlt.ne' hib
    · rcases stageSubIndex_lt_iff.mp hlt' with hib | ⟨hib, _⟩
      · exact lt_asymm hlt hib
      · exact hlt.ne' hib
  · rw [toSinglyWTableau_lMat_apply, ite_eq_right_iff]
    intro hib
    have hmn' : stageSubIndex (stageBlockIdx m) (subStageIdx m) ≤
        stageSubIndex (stageBlockIdx n) (subStageIdx n) := by
      simpa using hmn
    rcases eq_or_lt_of_le hmn' with heq | hlt'
    · have hsub : subStageIdx m = subStageIdx n := by
        simpa using congrArg subStageIdx heq
      simp [hsub]
    · rcases stageSubIndex_lt_iff.mp hlt' with hib' | ⟨_, hsub⟩
      · exact absurd hib hib'.ne
      · exact lowerOnesMatrix_apply_of_le hsub.le

end ModifiedSinglyRKTaseTableau

end BlockEmbedding

end Papers.arxiv_2407_01785
