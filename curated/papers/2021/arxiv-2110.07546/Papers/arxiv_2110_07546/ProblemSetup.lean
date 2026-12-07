module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shumon Koga, Arash Asgharivaskasi, Nikolay
   Atanasov, "Active SLAM over Continuous Trajectory and Control: A Covariance-Feedback
   Approach", arXiv:2110.07546 (v1), https://arxiv.org/abs/2110.07546. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Active Information Acquisition Problem Setup

Formalization of the stochastic active information acquisition problem formulation in Section 2
(``) of Shumon Koga, Arash Asgharivaskasi, and Nikolay Atanasov, *Active SLAM
over Continuous Trajectory and Control: A Covariance-Feedback Approach*, `arXiv:2110.07546v1`,
proved under standard Lean axioms.

## Main declarations

- Linear target dynamics and observation models: `targetLinearStep`, `linearObservationStep`.
- Sensor information matrix and symmetry / positive-semidefiniteness properties:
  `sensorInfoMatrix`, `isSymm_sensorInfoMatrix`, `posSemidef_sensorInfoMatrix`.
- Discrete-time covariance Riccati update and symmetry / positive-definiteness preservation:
  `covRiccatiStep`, `isSymm_covRiccatiStep`, `posDef_inv_add_sensorInfoMatrix`,
  `posDef_covRiccatiStep`.
- Symmetric matrix half-vectorization and inverse reconstruction:
  `halfVecDim`, `card_upperTriPairs`, `halfVecIndexEquiv`, `vech`, `unvech`,
  `isSymm_unvech`, `unvech_vech`, `vech_unvech`.
- Vectorized covariance Riccati transition map:
  `vecCovUpdate`, `vecCovUpdate_vech`, `unvech_vecCovUpdate`.
- Closed-loop state-covariance rollout, finite-horizon cumulative cost, and $D$-optimality
  terminal objective:
  `closedLoopStateHalfVec`, `closedLoopSystemState`, `closedLoopHalfVec`,
  `closedLoopStateCov`, `closedLoopCovMatrix`, `posDef_closedLoopCovMatrix`,
  `closedLoopHalfVec_eq_vech_closedLoopCovMatrix`, `cumulativeHalfVecCost`,
  `closedLoopCumulativeCost`, `dOptimalTerminalCost`, `matrixCumulativeCost_dOptimal`.

## Source correspondence

Compiled source `root.tex` (`arXiv:2110.07546v1`), Section 2
(``, lines 200–271):
- `\eqref{eq:AIA1}` (lines 209–213): `targetLinearStep`, `linearObservationStep`.
- `\eqref{eq:cost-entropy}` and line 243: `dOptimalTerminalCost`, `matrixCumulativeCost_dOptimal`.
- `\eqref{eq:Riccati}` (line 237): `covRiccatiStep`, `isSymm_covRiccatiStep`,
  `posDef_inv_add_sensorInfoMatrix`, `posDef_covRiccatiStep`.
- `\eqref{eq:M-def}` (line 238): `sensorInfoMatrix`, `isSymm_sensorInfoMatrix`,
  `posSemidef_sensorInfoMatrix`.
- Half-vectorization `vech` (lines 247–253): `halfVecDim`, `halfVecIndexEquiv`, `vech`, `unvech`,
  `isSymm_unvech`, `unvech_vech`, `vech_unvech`.
- `Problem*` (`\eqref{eq:cost-sigma}`–`\eqref{eq:AIA-sigma}`, lines 258–269): `vecCovUpdate`,
  `vecCovUpdate_vech`, `closedLoopSystemState`, `closedLoopHalfVec`, `closedLoopCovMatrix`,
  `closedLoopCumulativeCost`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2110_07546

/-! ### Target dynamics, linear sensor model, and sensor information matrix -/

section SensorModel

/-- One-step linear stochastic dynamics $\mathbf{y}_{k+1} = A \mathbf{y}_k + S_k \mathbf{\xi}_k$
of the target state, where $S_k = \Xi_k^{1/2}$ is a matrix square-root factor of the target
process noise covariance $\Xi_k$. -/
def targetLinearStep {n_y : ℕ} (A S : Matrix (Fin n_y) (Fin n_y) ℝ)
    (y ξ : Fin n_y → ℝ) : Fin n_y → ℝ :=
  A *ᵥ y + S *ᵥ ξ

/-- Definitional equation for `targetLinearStep`. -/
theorem targetLinearStep_def {n_y : ℕ} (A S : Matrix (Fin n_y) (Fin n_y) ℝ)
    (y ξ : Fin n_y → ℝ) :
    targetLinearStep A S y ξ = A *ᵥ y + S *ᵥ ξ := rfl

/-- Componentwise evaluation of `targetLinearStep`. -/
@[simp, grind =]
lemma targetLinearStep_apply {n_y : ℕ} (A S : Matrix (Fin n_y) (Fin n_y) ℝ)
    (y ξ : Fin n_y → ℝ) (i : Fin n_y) :
    targetLinearStep A S y ξ i = (A *ᵥ y + S *ᵥ ξ) i := rfl

/-- Linear-Gaussian sensor measurement model
$\mathbf{z}_k = H(\mathbf{x}_k) \mathbf{y}_k + R(\mathbf{x}_k) \mathbf{v}_k$,
where $R(\mathbf{x}_k) = V(\mathbf{x}_k)^{1/2}$ is a matrix square-root factor of the sensor
noise covariance $V(\mathbf{x}_k)$. -/
def linearObservationStep {n_x n_y n_z : ℕ}
    (H : (Fin n_x → ℝ) → Matrix (Fin n_z) (Fin n_y) ℝ)
    (R : (Fin n_x → ℝ) → Matrix (Fin n_z) (Fin n_z) ℝ)
    (x : Fin n_x → ℝ) (y : Fin n_y → ℝ) (v : Fin n_z → ℝ) : Fin n_z → ℝ :=
  H x *ᵥ y + R x *ᵥ v

/-- Definitional equation for `linearObservationStep`. -/
theorem linearObservationStep_def {n_x n_y n_z : ℕ}
    (H : (Fin n_x → ℝ) → Matrix (Fin n_z) (Fin n_y) ℝ)
    (R : (Fin n_x → ℝ) → Matrix (Fin n_z) (Fin n_z) ℝ)
    (x : Fin n_x → ℝ) (y : Fin n_y → ℝ) (v : Fin n_z → ℝ) :
    linearObservationStep H R x y v = H x *ᵥ y + R x *ᵥ v := rfl

/-- Componentwise evaluation of `linearObservationStep`. -/
@[simp, grind =]
lemma linearObservationStep_apply {n_x n_y n_z : ℕ}
    (H : (Fin n_x → ℝ) → Matrix (Fin n_z) (Fin n_y) ℝ)
    (R : (Fin n_x → ℝ) → Matrix (Fin n_z) (Fin n_z) ℝ)
    (x : Fin n_x → ℝ) (y : Fin n_y → ℝ) (v : Fin n_z → ℝ) (i : Fin n_z) :
    linearObservationStep H R x y v i = (H x *ᵥ y + R x *ᵥ v) i := rfl

/-- The **sensor information matrix**
$M(\mathbf{x}) = H(\mathbf{x})^\top V(\mathbf{x})^{-1} H(\mathbf{x})$
determined by the observation matrix $H(\mathbf{x}) \in \mathbb{R}^{n_z \times n_y}$ and sensor
noise covariance $V(\mathbf{x}) \in \mathbb{R}^{n_z \times n_z}$. -/
noncomputable def sensorInfoMatrix {n_x n_y n_z : ℕ}
    (H : (Fin n_x → ℝ) → Matrix (Fin n_z) (Fin n_y) ℝ)
    (V : (Fin n_x → ℝ) → Matrix (Fin n_z) (Fin n_z) ℝ)
    (x : Fin n_x → ℝ) : Matrix (Fin n_y) (Fin n_y) ℝ :=
  (H x)ᵀ * (V x)⁻¹ * H x

/-- Definitional equation for `sensorInfoMatrix`. -/
theorem sensorInfoMatrix_def {n_x n_y n_z : ℕ}
    (H : (Fin n_x → ℝ) → Matrix (Fin n_z) (Fin n_y) ℝ)
    (V : (Fin n_x → ℝ) → Matrix (Fin n_z) (Fin n_z) ℝ)
    (x : Fin n_x → ℝ) :
    sensorInfoMatrix H V x = (H x)ᵀ * (V x)⁻¹ * H x := rfl

/-- Entrywise evaluation of `sensorInfoMatrix`. -/
@[simp, grind =]
lemma sensorInfoMatrix_apply {n_x n_y n_z : ℕ}
    (H : (Fin n_x → ℝ) → Matrix (Fin n_z) (Fin n_y) ℝ)
    (V : (Fin n_x → ℝ) → Matrix (Fin n_z) (Fin n_z) ℝ)
    (x : Fin n_x → ℝ) (i j : Fin n_y) :
    sensorInfoMatrix H V x i j = ((H x)ᵀ * (V x)⁻¹ * H x) i j := rfl

/-- Symmetry of the sensor information matrix $M(\mathbf{x})$ when $V(\mathbf{x})$ is
symmetric. -/
theorem isSymm_sensorInfoMatrix {n_x n_y n_z : ℕ}
    (H : (Fin n_x → ℝ) → Matrix (Fin n_z) (Fin n_y) ℝ)
    {V : (Fin n_x → ℝ) → Matrix (Fin n_z) (Fin n_z) ℝ}
    {x : Fin n_x → ℝ} (hV : (V x).IsSymm) :
    (sensorInfoMatrix H V x).IsSymm := by
  rw [sensorInfoMatrix_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hV.inv.eq, Matrix.mul_assoc]

/-- Positive semidefiniteness of the sensor information matrix $M(\mathbf{x})$ whenever
$V(\mathbf{x})$ is positive definite. -/
theorem posSemidef_sensorInfoMatrix {n_x n_y n_z : ℕ}
    (H : (Fin n_x → ℝ) → Matrix (Fin n_z) (Fin n_y) ℝ)
    {V : (Fin n_x → ℝ) → Matrix (Fin n_z) (Fin n_z) ℝ}
    {x : Fin n_x → ℝ} (hV : (V x).PosDef) :
    (sensorInfoMatrix H V x).PosSemidef := by
  rw [sensorInfoMatrix_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hV.inv.posSemidef.conjTranspose_mul_mul_same (H x)

end SensorModel

/-! ### Discrete-time covariance Riccati update -/

section CovarianceRiccati

/-- One-step covariance Riccati update
$\Sigma_{k+1} = A \left(\Sigma_k^{-1} + M(\mathbf{x}_{k+1})\right)^{-1} A^\top + \Xi_k$
for target transition matrix $A$, process noise covariance $\Xi$, prior covariance $S$, and
sensor information matrix $M$. -/
noncomputable def covRiccatiStep {n_y : ℕ}
    (A Ξ S M : Matrix (Fin n_y) (Fin n_y) ℝ) : Matrix (Fin n_y) (Fin n_y) ℝ :=
  A * (S⁻¹ + M)⁻¹ * Aᵀ + Ξ

/-- Definitional equation for `covRiccatiStep`. -/
theorem covRiccatiStep_def {n_y : ℕ}
    (A Ξ S M : Matrix (Fin n_y) (Fin n_y) ℝ) :
    covRiccatiStep A Ξ S M = A * (S⁻¹ + M)⁻¹ * Aᵀ + Ξ := rfl

/-- Entrywise evaluation of `covRiccatiStep`. -/
@[simp, grind =]
lemma covRiccatiStep_apply {n_y : ℕ}
    (A Ξ S M : Matrix (Fin n_y) (Fin n_y) ℝ) (i j : Fin n_y) :
    covRiccatiStep A Ξ S M i j = (A * (S⁻¹ + M)⁻¹ * Aᵀ + Ξ) i j := rfl

/-- Symmetry of `covRiccatiStep A Ξ S M` when $S$, $M$, and $\Xi$ are symmetric. -/
theorem isSymm_covRiccatiStep {n_y : ℕ}
    (A : Matrix (Fin n_y) (Fin n_y) ℝ)
    {Ξ S M : Matrix (Fin n_y) (Fin n_y) ℝ}
    (hS : S.IsSymm) (hM : M.IsSymm) (hΞ : Ξ.IsSymm) :
    (covRiccatiStep A Ξ S M).IsSymm := by
  rw [covRiccatiStep_def]
  refine Matrix.IsSymm.add ?_ hΞ
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    (hS.inv.add hM).inv.eq, Matrix.mul_assoc]

/-- Positive definiteness of the posterior information matrix $S^{-1} + M$ when $S$ is positive
definite and $M$ is positive semidefinite. -/
theorem posDef_inv_add_sensorInfoMatrix {n_y : ℕ}
    {S M : Matrix (Fin n_y) (Fin n_y) ℝ}
    (hS : S.PosDef) (hM : M.PosSemidef) :
    (S⁻¹ + M).PosDef :=
  hS.inv.add_posSemidef hM

/-- Positive definiteness of the updated covariance matrix
$A (S^{-1} + M)^{-1} A^\top + \Xi$ when $A$ is invertible, $S$ is positive definite, and $M$
and $\Xi$ are positive semidefinite. -/
theorem posDef_covRiccatiStep {n_y : ℕ}
    {A Ξ S M : Matrix (Fin n_y) (Fin n_y) ℝ}
    (hA : IsUnit A) (hS : S.PosDef) (hM : M.PosSemidef) (hΞ : Ξ.PosSemidef) :
    (covRiccatiStep A Ξ S M).PosDef := by
  rw [covRiccatiStep_def]
  have hP : (S⁻¹ + M)⁻¹.PosDef := (posDef_inv_add_sensorInfoMatrix hS hM).inv
  have hAPA : (A * (S⁻¹ + M)⁻¹ * Aᵀ).PosDef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
    exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hA).mpr hP
  exact hAPA.add_posSemidef hΞ

end CovarianceRiccati

/-! ### Half-vectorization of symmetric matrices -/

section HalfVectorization

/-- Dimension $n(n + 1)/2$ of the half-vectorization of an $n \times n$ symmetric matrix. -/
def halfVecDim (n : ℕ) : ℕ :=
  n * (n + 1) / 2

/-- Definitional equation for `halfVecDim`. -/
theorem halfVecDim_def (n : ℕ) : halfVecDim n = n * (n + 1) / 2 := rfl

/-- The number of upper-triangular index pairs $(i, j) \in \mathrm{Fin}\ n \times \mathrm{Fin}\ n$
with $i \le j$ equals $n(n + 1)/2$. -/
theorem card_upperTriPairs (n : ℕ) :
    Fintype.card {p : Fin n × Fin n // p.1 ≤ p.2} = halfVecDim n := by
  rw [Fintype.card_subtype, halfVecDim_def]
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit :
        (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1 ≤ p.2) =
          (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) ↦
            p.1 ≤ p.2 ∧ p.2 = Fin.last n) ∪
          (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) ↦
            p.1 ≤ p.2 ∧ p.2 ≠ Fin.last n) := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hdisj : Disjoint
        (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1 ≤ p.2 ∧ p.2 = Fin.last n)
        (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1 ≤ p.2 ∧ p.2 ≠ Fin.last n) := by
      rw [Finset.disjoint_filter]; intro p _ h1 h2; exact h2.2 h1.2
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
    have hlast :
        (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) ↦
            p.1 ≤ p.2 ∧ p.2 = Fin.last n).card = n + 1 := by
      refine (Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_).trans
        (by rw [Finset.card_univ, Fintype.card_fin])
      · intro p _; exact Finset.mem_univ _
      · intro p₁ hp₁ p₂ hp₂ h1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext h1 (hp₁.2.trans hp₂.2.symm)
      · intro i _
        refine ⟨(i, Fin.last n), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        exact Fin.le_last i
    have hinit :
        (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) ↦
            p.1 ≤ p.2 ∧ p.2 ≠ Fin.last n).card =
          (Finset.univ.filter fun q : Fin n × Fin n ↦ q.1 ≤ q.2).card := by
      refine Finset.card_bij (fun p _ ↦ (⟨p.1.1, ?_⟩, ⟨p.2.1, ?_⟩)) ?_ ?_ ?_
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
        have hlt : p.2.1 < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp p.2.2)
          (fun h ↦ ‹p.1 ≤ p.2 ∧ p.2 ≠ Fin.last n›.2 (Fin.ext h))
        exact Nat.lt_of_le_of_lt ‹p.1 ≤ p.2 ∧ p.2 ≠ Fin.last n›.1 hlt
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
        exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp p.2.2)
          (fun h ↦ ‹p.1 ≤ p.2 ∧ p.2 ≠ Fin.last n›.2 (Fin.ext h))
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp.1
      · intro p₁ _ p₂ _ h
        injection h with h1 h2
        have hv1 : p₁.1.1 = p₂.1.1 := congrArg (Fin.val : Fin n → ℕ) h1
        have hv2 : p₁.2.1 = p₂.2.1 := congrArg (Fin.val : Fin n → ℕ) h2
        exact Prod.ext (Fin.ext hv1) (Fin.ext hv2)
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        refine ⟨(Fin.castSucc q.1, Fin.castSucc q.2), ?_, by ext <;> rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.castSucc_le_castSucc_iff,
          ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_last]
        exact ⟨hq, Nat.ne_of_lt q.2.2⟩
    have hquad : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
    rw [hlast, hinit, ih]
    omega

/-- Canonical bijection between upper-triangular index pairs $(i, j)$ ($i \le j$) in
$\mathrm{Fin}\ n$ and $\mathrm{Fin}(n(n + 1)/2)$. -/
noncomputable def halfVecIndexEquiv (n : ℕ) :
    {p : Fin n × Fin n // p.1 ≤ p.2} ≃ Fin (halfVecDim n) :=
  Fintype.equivFinOfCardEq (card_upperTriPairs n)

/-- Half-vectorization operator $\mathrm{vech}(S) \in \mathbb{R}^{n(n+1)/2}$ extracting
the upper-triangular entries $S_{i,j}$ ($i \le j$) of an $n \times n$ matrix. -/
noncomputable def vech {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) : Fin (halfVecDim n) → ℝ :=
  fun k ↦
    let p := (halfVecIndexEquiv n).symm k
    S p.1.1 p.1.2

/-- Definitional equation for `vech`. -/
theorem vech_def {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    vech S = fun k ↦
      let p := (halfVecIndexEquiv n).symm k
      S p.1.1 p.1.2 := rfl

/-- Evaluation of `vech S` at an upper-triangular index pair $(i, j)$ ($i \le j$). -/
@[simp, grind =]
lemma vech_apply_equiv {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) (hij : i ≤ j) :
    vech S (halfVecIndexEquiv n ⟨(i, j), hij⟩) = S i j := by
  simp [vech_def]

/-- Reconstruction of a symmetric $n \times n$ matrix from a half-vectorization
$\sigma \in \mathbb{R}^{n(n+1)/2}$, placing $\sigma_{(i, j)}$ at $(i, j)$ for $i \le j$ and
$\sigma_{(j, i)}$ otherwise. -/
noncomputable def unvech {n : ℕ} (σ : Fin (halfVecDim n) → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if h : i ≤ j then
      σ (halfVecIndexEquiv n ⟨(i, j), h⟩)
    else
      σ (halfVecIndexEquiv n ⟨(j, i), le_of_not_ge h⟩)

/-- Definitional equation for `unvech`. -/
theorem unvech_def {n : ℕ} (σ : Fin (halfVecDim n) → ℝ) :
    unvech σ = Matrix.of fun i j ↦
      if h : i ≤ j then
        σ (halfVecIndexEquiv n ⟨(i, j), h⟩)
      else
        σ (halfVecIndexEquiv n ⟨(j, i), le_of_not_ge h⟩) := rfl

/-- Upper-triangular entry evaluation of `unvech`. -/
@[simp, grind =]
lemma unvech_apply_of_le {n : ℕ} (σ : Fin (halfVecDim n) → ℝ)
    {i j : Fin n} (hij : i ≤ j) :
    unvech σ i j = σ (halfVecIndexEquiv n ⟨(i, j), hij⟩) := by
  simp [unvech_def, hij]

/-- Strict lower-triangular entry evaluation of `unvech`. -/
lemma unvech_apply_of_not_le {n : ℕ} (σ : Fin (halfVecDim n) → ℝ)
    {i j : Fin n} (hij : ¬ i ≤ j) :
    unvech σ i j = σ (halfVecIndexEquiv n ⟨(j, i), le_of_not_ge hij⟩) := by
  simp [unvech_def, hij]

/-- Every matrix reconstructed via `unvech` is symmetric. -/
theorem isSymm_unvech {n : ℕ} (σ : Fin (halfVecDim n) → ℝ) :
    (unvech σ).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply]
  by_cases hji : j ≤ i
  · by_cases hij : i ≤ j
    · obtain rfl := le_antisymm hij hji
      rfl
    · rw [unvech_apply_of_le σ hji, unvech_apply_of_not_le σ hij]
  · have hij : i ≤ j := le_of_not_ge hji
    rw [unvech_apply_of_not_le σ hji, unvech_apply_of_le σ hij]

/-- Left-inverse property `unvech (vech S) = S` on symmetric matrices. -/
theorem unvech_vech {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm) :
    unvech (vech S) = S := by
  ext i j
  by_cases hij : i ≤ j
  · rw [unvech_apply_of_le _ hij, vech_apply_equiv]
  · rw [unvech_apply_of_not_le _ hij, vech_apply_equiv, (Matrix.transpose_apply S i j).symm, hS.eq]

/-- Right-inverse property `vech (unvech σ) = σ` on half-vectors. -/
@[simp]
theorem vech_unvech {n : ℕ} (σ : Fin (halfVecDim n) → ℝ) :
    vech (unvech σ) = σ := by
  ext k
  have h1 : vech (unvech σ) (halfVecIndexEquiv n ((halfVecIndexEquiv n).symm k)) =
      unvech σ ((halfVecIndexEquiv n).symm k).1.1 ((halfVecIndexEquiv n).symm k).1.2 :=
    vech_apply_equiv _ _ _ ((halfVecIndexEquiv n).symm k).2
  rw [(halfVecIndexEquiv n).apply_symm_apply k] at h1
  rw [h1, unvech_apply_of_le _ ((halfVecIndexEquiv n).symm k).2, Subtype.coe_eta,
    (halfVecIndexEquiv n).apply_symm_apply k]

end HalfVectorization

/-! ### Vectorized covariance Riccati update -/

section VectorizedRiccati

/-- Vectorized covariance Riccati transition map
$\mathbf{g}(\mathbf{\sigma}, \mathbf{x}) =
\mathrm{vech}\!\left(A (\mathrm{unvech}(\mathbf{\sigma})^{-1} + M(\mathbf{x}))^{-1} A^\top
+ \Xi\right)$. -/
noncomputable def vecCovUpdate {n_x n_y : ℕ}
    (A Ξ : Matrix (Fin n_y) (Fin n_y) ℝ)
    (M : (Fin n_x → ℝ) → Matrix (Fin n_y) (Fin n_y) ℝ)
    (σ : Fin (halfVecDim n_y) → ℝ) (x : Fin n_x → ℝ) :
    Fin (halfVecDim n_y) → ℝ :=
  vech (covRiccatiStep A Ξ (unvech σ) (M x))

/-- Definitional equation for `vecCovUpdate`. -/
theorem vecCovUpdate_def {n_x n_y : ℕ}
    (A Ξ : Matrix (Fin n_y) (Fin n_y) ℝ)
    (M : (Fin n_x → ℝ) → Matrix (Fin n_y) (Fin n_y) ℝ)
    (σ : Fin (halfVecDim n_y) → ℝ) (x : Fin n_x → ℝ) :
    vecCovUpdate A Ξ M σ x = vech (covRiccatiStep A Ξ (unvech σ) (M x)) := rfl

/-- Componentwise evaluation of `vecCovUpdate`. -/
@[simp, grind =]
lemma vecCovUpdate_apply {n_x n_y : ℕ}
    (A Ξ : Matrix (Fin n_y) (Fin n_y) ℝ)
    (M : (Fin n_x → ℝ) → Matrix (Fin n_y) (Fin n_y) ℝ)
    (σ : Fin (halfVecDim n_y) → ℝ) (x : Fin n_x → ℝ) (k : Fin (halfVecDim n_y)) :
    vecCovUpdate A Ξ M σ x k = vech (covRiccatiStep A Ξ (unvech σ) (M x)) k := rfl

/-- Compatibility of `vecCovUpdate` with `covRiccatiStep` on symmetric covariance matrices:
$\mathbf{g}(\mathrm{vech}(S), \mathbf{x}) =
\mathrm{vech}(A(S^{-1} + M(\mathbf{x}))^{-1}A^\top + \Xi)$. -/
theorem vecCovUpdate_vech {n_x n_y : ℕ}
    (A Ξ : Matrix (Fin n_y) (Fin n_y) ℝ)
    (M : (Fin n_x → ℝ) → Matrix (Fin n_y) (Fin n_y) ℝ)
    {S : Matrix (Fin n_y) (Fin n_y) ℝ} (hS : S.IsSymm) (x : Fin n_x → ℝ) :
    vecCovUpdate A Ξ M (vech S) x = vech (covRiccatiStep A Ξ S (M x)) := by
  rw [vecCovUpdate_def, unvech_vech hS]

/-- Matrix reconstruction of `vecCovUpdate` recovers `covRiccatiStep` when $\Xi$ and
$M(\mathbf{x})$ are symmetric. -/
theorem unvech_vecCovUpdate {n_x n_y : ℕ}
    (A : Matrix (Fin n_y) (Fin n_y) ℝ) {Ξ : Matrix (Fin n_y) (Fin n_y) ℝ}
    {M : (Fin n_x → ℝ) → Matrix (Fin n_y) (Fin n_y) ℝ}
    (σ : Fin (halfVecDim n_y) → ℝ) {x : Fin n_x → ℝ}
    (hM : (M x).IsSymm) (hΞ : Ξ.IsSymm) :
    unvech (vecCovUpdate A Ξ M σ x) = covRiccatiStep A Ξ (unvech σ) (M x) := by
  rw [vecCovUpdate_def]
  exact unvech_vech (isSymm_covRiccatiStep A (isSymm_unvech σ) hM hΞ)

end VectorizedRiccati

/-! ### Closed-loop policy rollout and $D$-optimality objective -/

section HalfVecRollout

variable {n_x n_y m : ℕ}
    (f : (Fin n_x → ℝ) → (Fin m → ℝ) → (Fin n_x → ℝ) → (Fin n_x → ℝ))
    (A : Matrix (Fin n_y) (Fin n_y) ℝ)
    (Ξ : ℕ → Matrix (Fin n_y) (Fin n_y) ℝ)
    (M : (Fin n_x → ℝ) → Matrix (Fin n_y) (Fin n_y) ℝ)
    (π : ℕ → (Fin n_x → ℝ) → (Fin (halfVecDim n_y) → ℝ) → (Fin m → ℝ))
    (x₀ : Fin n_x → ℝ) (σ₀ : Fin (halfVecDim n_y) → ℝ)
    (w : ℕ → Fin n_x → ℝ)

/-- Joint closed-loop recursion for the sensing system state $\mathbf{x}_k$ and half-vectorized
target covariance $\boldsymbol{\sigma}_k$ under feedback policy
$\mathbf{u}_k = \boldsymbol{\pi}_k(\mathbf{x}_k, \boldsymbol{\sigma}_k)$ and process noise
sequence $\mathbf{w}_k$. -/
noncomputable def closedLoopStateHalfVec :
    ℕ → (Fin n_x → ℝ) × (Fin (halfVecDim n_y) → ℝ)
  | 0 => (x₀, σ₀)
  | k + 1 =>
    let prev := closedLoopStateHalfVec k
    let xNext := f prev.1 (π k prev.1 prev.2) (w k)
    (xNext, vecCovUpdate A (Ξ k) M prev.2 xNext)

/-- Closed-loop sensing system state trajectory $\mathbf{x}_k$ at step $k$. -/
noncomputable def closedLoopSystemState (k : ℕ) : Fin n_x → ℝ :=
  (closedLoopStateHalfVec f A Ξ M π x₀ σ₀ w k).1

/-- Closed-loop half-vectorized covariance trajectory $\boldsymbol{\sigma}_k$ at step $k$. -/
noncomputable def closedLoopHalfVec (k : ℕ) : Fin (halfVecDim n_y) → ℝ :=
  (closedLoopStateHalfVec f A Ξ M π x₀ σ₀ w k).2

/-- Initial condition $\mathbf{x}_0 = x_0$ for `closedLoopSystemState`. -/
@[simp]
theorem closedLoopSystemState_zero :
    closedLoopSystemState f A Ξ M π x₀ σ₀ w 0 = x₀ := rfl

/-- Step recursion
$\mathbf{x}_{k+1} = \mathbf{f}(\mathbf{x}_k, \boldsymbol{\pi}_k(\mathbf{x}_k,
\boldsymbol{\sigma}_k), \mathbf{w}_k)$ for `closedLoopSystemState`. -/
@[simp]
theorem closedLoopSystemState_succ (k : ℕ) :
    closedLoopSystemState f A Ξ M π x₀ σ₀ w (k + 1) =
      f (closedLoopSystemState f A Ξ M π x₀ σ₀ w k)
        (π k (closedLoopSystemState f A Ξ M π x₀ σ₀ w k)
          (closedLoopHalfVec f A Ξ M π x₀ σ₀ w k))
        (w k) := rfl

/-- Initial condition $\boldsymbol{\sigma}_0 = \sigma_0$ for `closedLoopHalfVec`. -/
@[simp]
theorem closedLoopHalfVec_zero :
    closedLoopHalfVec f A Ξ M π x₀ σ₀ w 0 = σ₀ := rfl

/-- Step recursion
$\boldsymbol{\sigma}_{k+1} = \mathbf{g}_k(\boldsymbol{\sigma}_k, \mathbf{x}_{k+1})$
for `closedLoopHalfVec`. -/
@[simp]
theorem closedLoopHalfVec_succ (k : ℕ) :
    closedLoopHalfVec f A Ξ M π x₀ σ₀ w (k + 1) =
      vecCovUpdate A (Ξ k) M
        (closedLoopHalfVec f A Ξ M π x₀ σ₀ w k)
        (closedLoopSystemState f A Ξ M π x₀ σ₀ w (k + 1)) := rfl

end HalfVecRollout

section MatrixRollout

variable {n_x n_y m : ℕ}
    (f : (Fin n_x → ℝ) → (Fin m → ℝ) → (Fin n_x → ℝ) → (Fin n_x → ℝ))
    (A : Matrix (Fin n_y) (Fin n_y) ℝ)
    (Ξ : ℕ → Matrix (Fin n_y) (Fin n_y) ℝ)
    (M : (Fin n_x → ℝ) → Matrix (Fin n_y) (Fin n_y) ℝ)
    (π : ℕ → (Fin n_x → ℝ) → (Fin (halfVecDim n_y) → ℝ) → (Fin m → ℝ))
    (x₀ : Fin n_x → ℝ) (S₀ : Matrix (Fin n_y) (Fin n_y) ℝ)
    (w : ℕ → Fin n_x → ℝ)

/-- Joint closed-loop recursion in matrix covariance coordinates $(\mathbf{x}_k, \Sigma_k)$
with control $\mathbf{u}_k = \boldsymbol{\pi}_k(\mathbf{x}_k, \mathrm{vech}(\Sigma_k))$. -/
noncomputable def closedLoopStateCov :
    ℕ → (Fin n_x → ℝ) × Matrix (Fin n_y) (Fin n_y) ℝ
  | 0 => (x₀, S₀)
  | k + 1 =>
    let prev := closedLoopStateCov k
    let xNext := f prev.1 (π k prev.1 (vech prev.2)) (w k)
    (xNext, covRiccatiStep A (Ξ k) prev.2 (M xNext))

/-- Closed-loop target covariance matrix trajectory $\Sigma_k$ at step $k$. -/
noncomputable def closedLoopCovMatrix (k : ℕ) : Matrix (Fin n_y) (Fin n_y) ℝ :=
  (closedLoopStateCov f A Ξ M π x₀ S₀ w k).2

/-- Initial condition $\Sigma_0 = S_0$ for `closedLoopCovMatrix`. -/
@[simp]
theorem closedLoopCovMatrix_zero :
    closedLoopCovMatrix f A Ξ M π x₀ S₀ w 0 = S₀ := rfl

/-- Step recursion $\Sigma_{k+1} = A(\Sigma_k^{-1} + M(\mathbf{x}_{k+1}))^{-1}A^\top + \Xi_k$
for `closedLoopCovMatrix`. -/
@[simp]
theorem closedLoopCovMatrix_succ (k : ℕ) :
    closedLoopCovMatrix f A Ξ M π x₀ S₀ w (k + 1) =
      covRiccatiStep A (Ξ k)
        (closedLoopCovMatrix f A Ξ M π x₀ S₀ w k)
        (M (closedLoopStateCov f A Ξ M π x₀ S₀ w (k + 1)).1) := rfl

/-- Symmetry preservation along `closedLoopCovMatrix`. -/
theorem isSymm_closedLoopCovMatrix
    {Ξ : ℕ → Matrix (Fin n_y) (Fin n_y) ℝ}
    {M : (Fin n_x → ℝ) → Matrix (Fin n_y) (Fin n_y) ℝ}
    {S₀ : Matrix (Fin n_y) (Fin n_y) ℝ}
    (hS₀ : S₀.IsSymm) (hM : ∀ x, (M x).IsSymm) (hΞ : ∀ k, (Ξ k).IsSymm) (k : ℕ) :
    (closedLoopCovMatrix f A Ξ M π x₀ S₀ w k).IsSymm := by
  induction k with
  | zero => exact hS₀
  | succ k ih =>
    rw [closedLoopCovMatrix_succ]
    exact isSymm_covRiccatiStep A ih (hM _) (hΞ k)

/-- Positive definiteness preservation along `closedLoopCovMatrix`. -/
theorem posDef_closedLoopCovMatrix
    {A : Matrix (Fin n_y) (Fin n_y) ℝ}
    {Ξ : ℕ → Matrix (Fin n_y) (Fin n_y) ℝ}
    {M : (Fin n_x → ℝ) → Matrix (Fin n_y) (Fin n_y) ℝ}
    {S₀ : Matrix (Fin n_y) (Fin n_y) ℝ}
    (hA : IsUnit A) (hS₀ : S₀.PosDef) (hM : ∀ x, (M x).PosSemidef)
    (hΞ : ∀ k, (Ξ k).PosSemidef) (k : ℕ) :
    (closedLoopCovMatrix f A Ξ M π x₀ S₀ w k).PosDef := by
  induction k with
  | zero => exact hS₀
  | succ k ih =>
    rw [closedLoopCovMatrix_succ]
    exact posDef_covRiccatiStep hA ih (hM _) (hΞ k)

/-- Equivalence of the closed-loop half-vectorized rollout and the half-vectorization of the
closed-loop matrix covariance rollout when $S_0$, $M(\mathbf{x})$, and $\Xi_k$ are
symmetric. -/
theorem closedLoopHalfVec_eq_vech_closedLoopCovMatrix
    {Ξ : ℕ → Matrix (Fin n_y) (Fin n_y) ℝ}
    {M : (Fin n_x → ℝ) → Matrix (Fin n_y) (Fin n_y) ℝ}
    {S₀ : Matrix (Fin n_y) (Fin n_y) ℝ}
    (hS₀ : S₀.IsSymm) (hM : ∀ x, (M x).IsSymm) (hΞ : ∀ k, (Ξ k).IsSymm) (k : ℕ) :
    closedLoopStateHalfVec f A Ξ M π x₀ (vech S₀) w k =
      ((closedLoopStateCov f A Ξ M π x₀ S₀ w k).1,
        vech (closedLoopCovMatrix f A Ξ M π x₀ S₀ w k)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hsymm : (closedLoopCovMatrix f A Ξ M π x₀ S₀ w k).IsSymm :=
      isSymm_closedLoopCovMatrix f A π x₀ w hS₀ hM hΞ k
    simp only [closedLoopStateHalfVec, ih, closedLoopStateCov, closedLoopCovMatrix]
    exact Prod.ext rfl (vecCovUpdate_vech A (Ξ k) M hsymm _)

end MatrixRollout

section CostFunctionals

/-- Finite-horizon cumulative cost
$\sum_{k=0}^{K-1} c_k(\boldsymbol{\sigma}_k) + c_K(\boldsymbol{\sigma}_K)$
along a half-vectorized covariance sequence $\boldsymbol{\sigma}$. -/
def cumulativeHalfVecCost {n_y : ℕ}
    (c : ℕ → (Fin (halfVecDim n_y) → ℝ) → ℝ)
    (σ : ℕ → Fin (halfVecDim n_y) → ℝ) (K : ℕ) : ℝ :=
  (∑ k ∈ Finset.range K, c k (σ k)) + c K (σ K)

/-- Definitional equation for `cumulativeHalfVecCost`. -/
theorem cumulativeHalfVecCost_def {n_y : ℕ}
    (c : ℕ → (Fin (halfVecDim n_y) → ℝ) → ℝ)
    (σ : ℕ → Fin (halfVecDim n_y) → ℝ) (K : ℕ) :
    cumulativeHalfVecCost c σ K = (∑ k ∈ Finset.range K, c k (σ k)) + c K (σ K) := rfl

/-- Zero-horizon evaluation `cumulativeHalfVecCost c σ 0 = c 0 (σ 0)`. -/
@[simp]
theorem cumulativeHalfVecCost_zero {n_y : ℕ}
    (c : ℕ → (Fin (halfVecDim n_y) → ℝ) → ℝ)
    (σ : ℕ → Fin (halfVecDim n_y) → ℝ) :
    cumulativeHalfVecCost c σ 0 = c 0 (σ 0) := by
  simp [cumulativeHalfVecCost_def]

/-- Horizon-increment identity for `cumulativeHalfVecCost`. -/
@[simp]
theorem cumulativeHalfVecCost_succ {n_y : ℕ}
    (c : ℕ → (Fin (halfVecDim n_y) → ℝ) → ℝ)
    (σ : ℕ → Fin (halfVecDim n_y) → ℝ) (K : ℕ) :
    cumulativeHalfVecCost c σ (K + 1) =
      cumulativeHalfVecCost c σ K + c (K + 1) (σ (K + 1)) := by
  simp [cumulativeHalfVecCost_def, Finset.sum_range_succ, add_assoc]

section ClosedLoopCost

variable {n_x n_y m : ℕ}
    (f : (Fin n_x → ℝ) → (Fin m → ℝ) → (Fin n_x → ℝ) → (Fin n_x → ℝ))
    (A : Matrix (Fin n_y) (Fin n_y) ℝ)
    (Ξ : ℕ → Matrix (Fin n_y) (Fin n_y) ℝ)
    (M : (Fin n_x → ℝ) → Matrix (Fin n_y) (Fin n_y) ℝ)
    (π : ℕ → (Fin n_x → ℝ) → (Fin (halfVecDim n_y) → ℝ) → (Fin m → ℝ))
    (c : ℕ → (Fin (halfVecDim n_y) → ℝ) → ℝ)
    (x₀ : Fin n_x → ℝ) (σ₀ : Fin (halfVecDim n_y) → ℝ)
    (w : ℕ → Fin n_x → ℝ)

/-- Finite-horizon cumulative cost
$\sum_{k=0}^{K-1} c_k(\boldsymbol{\sigma}_k) + c_K(\boldsymbol{\sigma}_K)$
evaluated along the closed-loop trajectory generated by control policy $\boldsymbol{\pi}$ and
noise sequence $\mathbf{w}$. -/
noncomputable def closedLoopCumulativeCost (K : ℕ) : ℝ :=
  cumulativeHalfVecCost c (closedLoopHalfVec f A Ξ M π x₀ σ₀ w) K

/-- Definitional equation for `closedLoopCumulativeCost`. -/
theorem closedLoopCumulativeCost_def (K : ℕ) :
    closedLoopCumulativeCost f A Ξ M π c x₀ σ₀ w K =
      (∑ k ∈ Finset.range K, c k (closedLoopHalfVec f A Ξ M π x₀ σ₀ w k)) +
        c K (closedLoopHalfVec f A Ξ M π x₀ σ₀ w K) := rfl

/-- Zero-horizon evaluation `closedLoopCumulativeCost ... 0 = c 0 σ₀`. -/
@[simp]
theorem closedLoopCumulativeCost_zero :
    closedLoopCumulativeCost f A Ξ M π c x₀ σ₀ w 0 = c 0 σ₀ := by
  simp [closedLoopCumulativeCost]

/-- Horizon-increment identity for `closedLoopCumulativeCost`. -/
@[simp]
theorem closedLoopCumulativeCost_succ (K : ℕ) :
    closedLoopCumulativeCost f A Ξ M π c x₀ σ₀ w (K + 1) =
      closedLoopCumulativeCost f A Ξ M π c x₀ σ₀ w K +
        c (K + 1) (closedLoopHalfVec f A Ξ M π x₀ σ₀ w (K + 1)) := by
  simp [closedLoopCumulativeCost]

end ClosedLoopCost

/-- The $D$-optimality terminal covariance cost $\bar{c}_K(S_K) = \log \det(S_K)$.
When $S_K$ is positive definite, $\det(S_K) > 0$, so `Real.log` is evaluated on its
strictly positive domain. -/
noncomputable def dOptimalTerminalCost {n_y : ℕ}
    (S : Matrix (Fin n_y) (Fin n_y) ℝ) : ℝ :=
  Real.log S.det

/-- Definitional equation for `dOptimalTerminalCost`. -/
theorem dOptimalTerminalCost_def {n_y : ℕ}
    (S : Matrix (Fin n_y) (Fin n_y) ℝ) :
    dOptimalTerminalCost S = Real.log S.det := rfl

/-- Reduction of the finite-horizon matrix covariance objective
$\sum_{k=0}^{K-1} \bar{c}_k(S_k) + \bar{c}_K(S_K)$
to $D$-optimality $\log \det(S_K)$ when all stage costs $\bar{c}_k$ ($k < K$) vanish and
$\bar{c}_K = \mathrm{dOptimalTerminalCost}$. -/
theorem matrixCumulativeCost_dOptimal {n_y : ℕ}
    (cbar : ℕ → Matrix (Fin n_y) (Fin n_y) ℝ → ℝ)
    (S : ℕ → Matrix (Fin n_y) (Fin n_y) ℝ) (K : ℕ)
    (hstage : ∀ k < K, cbar k = 0)
    (hterm : cbar K = dOptimalTerminalCost) :
    (∑ k ∈ Finset.range K, cbar k (S k)) + cbar K (S K) =
      Real.log (S K).det := by
  have hsum : ∑ k ∈ Finset.range K, cbar k (S k) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [hstage k (Finset.mem_range.mp hk), Pi.zero_apply]
  rw [hsum, zero_add, hterm, dOptimalTerminalCost_def]

end CostFunctionals

end Papers.arxiv_2110_07546
