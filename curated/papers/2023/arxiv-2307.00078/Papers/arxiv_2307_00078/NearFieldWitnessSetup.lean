module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Don-Roberts Emenonye, Harpreet S. Dhillon,
   R. Michael Buehrer, "On the Limits of Single Anchor Localization: Near-Field vs Far-Field",
   arXiv:2307.00078 (v1), https://arxiv.org/abs/2307.00078. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2307_00078.EffectiveFIM
public import Papers.arxiv_2307_00078.NearFieldDerivatives

/-!
# Near-Field Separated-Centroid Witness Geometry and Dual-Role Reciprocity

Formalizes the shared separated-centroid, non-coplanar 3D near-field array witness geometry
(`nfWitnessPB`, `nfWitnessPU`, `nfWitnessSB`, `nfWitnessSU`, $0 < d_{BU} < d_{\mathrm{f}}$),
identity/time-division signaling (`nfWitnessF`, `nfWitnessX`, `nfDualF`, `nfDualX`), exact
distances, orientation Jacobian columns, rational phase factors, and the dual-role reciprocity
positive-definiteness reduction (`arXiv:2307.00078v1`, Section II-A/II-B and Section IV Table 1).

## Main declarations

- `Papers.arxiv_2307_00078.nfWitnessPB`, `Papers.arxiv_2307_00078.nfWitnessPU`,
  `Papers.arxiv_2307_00078.nfWitnessSB`, `Papers.arxiv_2307_00078.nfWitnessSU`,
  `Papers.arxiv_2307_00078.nfWitnessF`, `Papers.arxiv_2307_00078.nfWitnessX`,
  `Papers.arxiv_2307_00078.nfDualF`, `Papers.arxiv_2307_00078.nfDualX`,
  `Papers.arxiv_2307_00078.nfWitnessBeta`, `Papers.arxiv_2307_00078.nfDualBeta`:
  separated-centroid 3D array witness geometries, signaling schedules, and gain nuisance blocks.
- `Papers.arxiv_2307_00078.nfWitness_separated_centroids_nearField`,
  `Papers.arxiv_2307_00078.nfWitness_separated_centroids_nearField_of_diam_ge`: verifies
  $\mathbf{p}_U \neq \mathbf{p}_B$ and $0 < d_{BU} < d_{\mathrm{f}}$ for all apertures
  $D \ge 5$ (including the true max array diameter $D_{\max} = \sqrt{73}$).
- `Papers.arxiv_2307_00078.nfWitness_global_coords`,
  `Papers.arxiv_2307_00078.nfWitness_dists`,
  `Papers.arxiv_2307_00078.nfWitness_orient_cols`,
  `Papers.arxiv_2307_00078.nfWitness_dest_orient_cols`,
  `Papers.arxiv_2307_00078.nfWitness_exp_helpers`: exact witness coordinates, distances,
  Jacobian columns, and phase values.
- `Papers.arxiv_2307_00078.nfDual_gaussianFIM_posDef_of_primal_sum`,
  `Papers.arxiv_2307_00078.nfDual_beta_sum_eq`,
  `Papers.arxiv_2307_00078.nearField_gaussianFIM_posDef_neg_left`: Cauchy–Schwarz reciprocity
  and sign-flip positive-definiteness transfer lemmas.

## Source correspondence

- `main.tex` Section II-A (`fraunhoferDist`, line 510),
  Section II-B (`lines 519–524`), and Section IV (`Table 1`, `lines 675–698`, and `line 699`).
-/

public section

noncomputable section

namespace Papers.arxiv_2307_00078

open Complex Real Matrix

/-! ### 1. Separated-Centroid Near-Field Array Witness Geometries -/

/-- Separated source centroid $\mathbf{p}_B = [0, 1, 4/3]^T$ (exact mean of the three
source antenna positions $[0,0,0]^T, [0,3,0]^T, [0,0,4]^T$) for the near-field witness. -/
def nfWitnessPB : Fin 3 → ℝ := ![0, 1, 4 / 3]

/-- Separated destination centroid $\mathbf{p}_U = [11/6, 1/2, 0]^T \neq \mathbf{p}_B$ (exact
mean of the six destination antenna positions) strictly inside the near-field Fraunhofer distance
$d_{\mathrm{f}} = 2 D^2 / \lambda \ge 12.5 > \sqrt{97/18} \approx 2.321$. -/
def nfWitnessPU : Fin 3 → ℝ := ![11 / 6, 1 / 2, 0]

/-- Verification that the witness centroids $\mathbf{p}_B, \mathbf{p}_U$ are distinct and lie
strictly inside the near-field regime $0 < d_{BU} < d_{\mathrm{f}}$ at source array diameter
$D = 5$ and wavelength $\lambda = 4$ (and hence also at the true max array diameter
$D_{\max} = \sqrt{73} > 5$ of `nfWitnessSU`, where $d_{\mathrm{f}} = 36.5$). -/
theorem nfWitness_separated_centroids_nearField :
    nfWitnessPU ≠ nfWitnessPB ∧
      0 < centroidDist nfWitnessPB nfWitnessPU ∧
      centroidDist nfWitnessPB nfWitnessPU < fraunhoferDist 5 4 := by
  have hd : centroidDist nfWitnessPB nfWitnessPU = Real.sqrt (97 / 18) := by
    simp only [nfWitnessPB, nfWitnessPU, centroidDist_def, dotProduct, Fin.sum_univ_three,
      Fin.isValue, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    congr 1
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h2 := congr_fun h 2
    simp only [nfWitnessPB, nfWitnessPU, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at h2
    norm_num at h2
  · rw [hd]
    exact Real.sqrt_pos.mpr (by norm_num)
  · rw [hd, fraunhoferDist_def]
    have hlt3 : Real.sqrt (97 / 18) < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith

/-- Monotonicity extension of `nfWitness_separated_centroids_nearField` to any aperture
diameter $D \ge 5$, including the true maximum array diameter $D_{\max} = \sqrt{73}$ across
`nfWitnessSB` and `nfWitnessSU` (where `fraunhoferDist (Real.sqrt 73) 4 = 36.5 > d_BU`). -/
theorem nfWitness_separated_centroids_nearField_of_diam_ge {D : ℝ} (hD : 5 ≤ D) :
    centroidDist nfWitnessPB nfWitnessPU < fraunhoferDist D 4 := by
  have h5 := nfWitness_separated_centroids_nearField.2.2
  have hle : fraunhoferDist 5 4 ≤ fraunhoferDist D 4 := by
    simp only [fraunhoferDist_def]
    nlinarith
  exact lt_of_lt_of_le h5 hle

/-- Zero-mean local source antenna coordinates ($N_B = 3$) relative to centroid
$\mathbf{p}_B = [0, 1, 4/3]^T$ for the near-field witness. -/
def nfWitnessSB : Fin 3 → Fin 3 → ℝ
  | 0 => ![0, -1, -(4 / 3 : ℝ)]
  | 1 => ![0, 2, -(4 / 3 : ℝ)]
  | 2 => ![0, -1, 8 / 3]

/-- Zero-mean local destination antenna coordinates ($N_U = 6$) relative to centroid
$\mathbf{p}_U = [11/6, 1/2, 0]^T$ for the near-field 3D and joint 6D identifiability witness. -/
def nfWitnessSU : Fin 6 → Fin 3 → ℝ
  | 0 => ![-(11 / 6 : ℝ), 5 / 2, 4]
  | 1 => ![-(11 / 6 : ℝ), -(1 / 2 : ℝ), -4]
  | 2 => ![13 / 6, -(1 / 2 : ℝ), 0]
  | 3 => ![7 / 6, -(1 / 2 : ℝ), 0]
  | 4 => ![-(11 / 6 : ℝ), -(7 / 2 : ℝ), 0]
  | 5 => ![13 / 6, 5 / 2, 0]

/-- Verification that both `nfWitnessSB` and `nfWitnessSU` have zero mean, so `nfWitnessPB` and
`nfWitnessPU` are the literal array centroids (`main.tex` Section II, line 472). -/
theorem nfWitness_zero_mean :
    (∑ b : Fin 3, nfWitnessSB b = 0) ∧ (∑ u : Fin 6, nfWitnessSU u = 0) := by
  constructor <;>
  · ext i
    fin_cases i <;>
      simp [Fin.sum_univ_three, Fin.sum_univ_six, nfWitnessSB, nfWitnessSU]
    all_goals norm_num

/-- Unit-norm pilot vector ($T = 1, N_D = 3$, $\|\mathbf{x}\|^2 = 1$) for the near-field witness
(`main.tex` Section II-A, line 494). -/
@[expose] def nfWitnessX : Fin 1 → Fin 3 → ℂ := fun _ _ ↦ ((Real.sqrt 3)⁻¹ : ℂ)

/-- Identity precoding matrix (no beamforming, $\mathbf{F} = \mathbf{I}_3$) for the near-field
witness. -/
@[expose] def nfWitnessF : Fin 1 → Matrix (Fin 3) (Fin 3) ℂ := fun _ ↦ 1

/-- Entrywise expansion of `nfWitnessF`. -/
@[simp]
theorem nfWitnessF_apply (t : Fin 1) : nfWitnessF t = 1 := rfl

/-- Entrywise expansion of `nfWitnessX`. -/
@[simp]
theorem nfWitnessX_apply (t : Fin 1) (d : Fin 3) :
    nfWitnessX t d = ((Real.sqrt 3)⁻¹ : ℂ) := rfl

/-- Verification that the pilot vector `nfWitnessX` satisfies the unit-power constraint
$\|\mathbf{x}\|^2 = 1$ (`main.tex` line 494). -/
theorem nfWitnessX_unit_norm (t : Fin 1) :
    ∑ d : Fin 3, ‖nfWitnessX t d‖ ^ 2 = 1 := by
  have h3 : ‖((Real.sqrt 3)⁻¹ : ℂ)‖ ^ 2 = (1 / 3 : ℝ) := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 3), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), one_div]
  simp only [nfWitnessX_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, h3]
  norm_num

/-- Single-antenna time-division precoding ($T = 6, N_B' = 6, N_D' = 1$) for dual-role
near-field witnesses. -/
@[expose] def nfDualF : Fin 6 → Matrix (Fin 6) (Fin 1) ℂ := fun t ↦
  Matrix.of fun u _ ↦ if u = t then 1 else 0

/-- Entrywise expansion of `nfDualF`. -/
@[simp]
theorem nfDualF_apply (t u : Fin 6) (d : Fin 1) :
    nfDualF t u d = if u = t then 1 else 0 := rfl

/-- Unit pilot symbol ($T = 6, N_D' = 1$) for dual-role near-field witnesses. -/
@[expose] def nfDualX : Fin 6 → Fin 1 → ℂ := fun _ _ ↦ 1

/-- Entrywise expansion of `nfDualX`. -/
@[simp]
theorem nfDualX_apply (t : Fin 6) (d : Fin 1) : nfDualX t d = 1 := rfl

/-- Canonical complex-gain nuisance derivatives $[\beta_{\mathrm{R}}, \beta_{\mathrm{I}}]$ for
the primal near-field witness. -/
@[expose] def nfWitnessBeta : Fin 2 → Fin 1 → Fin 6 → ℂ := fun b ↦
  if b = 0 then
    nearFieldDerivBetaRe 1 4 nfWitnessPB 0 nfWitnessSB nfWitnessPU 0 nfWitnessSU
      nfWitnessF nfWitnessX
  else
    nearFieldDerivBetaIm 1 4 nfWitnessPB 0 nfWitnessSB nfWitnessPU 0 nfWitnessSU
      nfWitnessF nfWitnessX

/-- Entrywise expansion of `nfWitnessBeta`. -/
@[simp]
theorem nfWitnessBeta_apply (b : Fin 2) :
    nfWitnessBeta b =
      if b = 0 then
        nearFieldDerivBetaRe 1 4 nfWitnessPB 0 nfWitnessSB nfWitnessPU 0 nfWitnessSU
          nfWitnessF nfWitnessX
      else
        nearFieldDerivBetaIm 1 4 nfWitnessPB 0 nfWitnessSB nfWitnessPU 0 nfWitnessSU
          nfWitnessF nfWitnessX := rfl

/-- Canonical complex-gain nuisance derivatives $[\beta_{\mathrm{R}}, \beta_{\mathrm{I}}]$ for
the dual-role near-field witness. -/
@[expose] def nfDualBeta : Fin 2 → Fin 6 → Fin 3 → ℂ := fun b ↦
  if b = 0 then
    nearFieldDerivBetaRe 1 4 nfWitnessPU 0 nfWitnessSU nfWitnessPB 0 nfWitnessSB nfDualF nfDualX
  else
    nearFieldDerivBetaIm 1 4 nfWitnessPU 0 nfWitnessSU nfWitnessPB 0 nfWitnessSB nfDualF nfDualX

/-- Entrywise expansion of `nfDualBeta`. -/
@[simp]
theorem nfDualBeta_apply (b : Fin 2) :
    nfDualBeta b =
      if b = 0 then
        nearFieldDerivBetaRe 1 4 nfWitnessPU 0 nfWitnessSU nfWitnessPB 0 nfWitnessSB
          nfDualF nfDualX
      else
        nearFieldDerivBetaIm 1 4 nfWitnessPU 0 nfWitnessSU nfWitnessPB 0 nfWitnessSB
          nfDualF nfDualX := rfl

/-! ### 2. Exact Coordinates, Distances, Orientation Columns, and Phases -/

/-- Exact global coordinates for the near-field witness source and destination arrays. -/
theorem nfWitness_global_coords :
    (globalCoord nfWitnessPB 0 (nfWitnessSB 0) = ![0, 0, 0] ∧
     globalCoord nfWitnessPB 0 (nfWitnessSB 1) = ![0, 3, 0] ∧
     globalCoord nfWitnessPB 0 (nfWitnessSB 2) = ![0, 0, 4]) ∧
    (globalCoord nfWitnessPU 0 (nfWitnessSU 0) = ![0, 3, 4] ∧
     globalCoord nfWitnessPU 0 (nfWitnessSU 1) = ![0, 0, -4] ∧
     globalCoord nfWitnessPU 0 (nfWitnessSU 2) = ![4, 0, 0] ∧
     globalCoord nfWitnessPU 0 (nfWitnessSU 3) = ![3, 0, 0] ∧
     globalCoord nfWitnessPU 0 (nfWitnessSU 4) = ![0, -3, 0] ∧
     globalCoord nfWitnessPU 0 (nfWitnessSU 5) = ![4, 3, 0]) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals
    ext i
    fin_cases i <;>
      simp [globalCoord_def, localCoord_def, orientationMatrix_zero, nfWitnessPB, nfWitnessPU,
        nfWitnessSB, nfWitnessSU]
    all_goals norm_num

/-- Exact antenna-pair Euclidean distances $d_{bu}$ for the $3 \times 6$ near-field witness. -/
theorem nfWitness_dists :
    (nearFieldDist nfWitnessPB 0 (nfWitnessSB 0) nfWitnessPU 0 (nfWitnessSU 0) = 5 ∧
     nearFieldDist nfWitnessPB 0 (nfWitnessSB 1) nfWitnessPU 0 (nfWitnessSU 0) = 4 ∧
     nearFieldDist nfWitnessPB 0 (nfWitnessSB 2) nfWitnessPU 0 (nfWitnessSU 0) = 3) ∧
    (nearFieldDist nfWitnessPB 0 (nfWitnessSB 0) nfWitnessPU 0 (nfWitnessSU 1) = 4 ∧
     nearFieldDist nfWitnessPB 0 (nfWitnessSB 1) nfWitnessPU 0 (nfWitnessSU 1) = 5 ∧
     nearFieldDist nfWitnessPB 0 (nfWitnessSB 2) nfWitnessPU 0 (nfWitnessSU 1) = 8) ∧
    (nearFieldDist nfWitnessPB 0 (nfWitnessSB 0) nfWitnessPU 0 (nfWitnessSU 2) = 4 ∧
     nearFieldDist nfWitnessPB 0 (nfWitnessSB 1) nfWitnessPU 0 (nfWitnessSU 2) = 5 ∧
     nearFieldDist nfWitnessPB 0 (nfWitnessSB 2) nfWitnessPU 0 (nfWitnessSU 2) =
       4 * Real.sqrt 2) ∧
    (nearFieldDist nfWitnessPB 0 (nfWitnessSB 0) nfWitnessPU 0 (nfWitnessSU 3) = 3 ∧
     nearFieldDist nfWitnessPB 0 (nfWitnessSB 1) nfWitnessPU 0 (nfWitnessSU 3) =
       3 * Real.sqrt 2 ∧
     nearFieldDist nfWitnessPB 0 (nfWitnessSB 2) nfWitnessPU 0 (nfWitnessSU 3) = 5) ∧
    (nearFieldDist nfWitnessPB 0 (nfWitnessSB 0) nfWitnessPU 0 (nfWitnessSU 4) = 3 ∧
     nearFieldDist nfWitnessPB 0 (nfWitnessSB 1) nfWitnessPU 0 (nfWitnessSU 4) = 6 ∧
     nearFieldDist nfWitnessPB 0 (nfWitnessSB 2) nfWitnessPU 0 (nfWitnessSU 4) = 5) ∧
    (nearFieldDist nfWitnessPB 0 (nfWitnessSB 0) nfWitnessPU 0 (nfWitnessSU 5) = 5 ∧
     nearFieldDist nfWitnessPB 0 (nfWitnessSB 1) nfWitnessPU 0 (nfWitnessSU 5) = 4 ∧
     nearFieldDist nfWitnessPB 0 (nfWitnessSB 2) nfWitnessPU 0 (nfWitnessSU 5) = Real.sqrt 41) := by
  have hc := nfWitness_global_coords
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  all_goals
    simp only [nearFieldDist_def, centroidDist_def, hc, dotProduct, Fin.sum_univ_three,
      Fin.isValue, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  · rw [show (0 - 0) * (0 - 0) + (3 - 0) * (3 - 0) + (4 - 0) * (4 - 0) = (5 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  · rw [show (0 - 0) * (0 - 0) + (3 - 3) * (3 - 3) + (4 - 0) * (4 - 0) = (4 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  · rw [show (0 - 0) * (0 - 0) + (3 - 0) * (3 - 0) + (4 - 4) * (4 - 4) = (3 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  · rw [show (0 - 0) * (0 - 0) + (0 - 0) * (0 - 0) + (-4 - 0) * (-4 - 0) = (4 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  · rw [show (0 - 0) * (0 - 0) + (0 - 3) * (0 - 3) + (-4 - 0) * (-4 - 0) = (5 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  · rw [show (0 - 0) * (0 - 0) + (0 - 0) * (0 - 0) + (-4 - 4) * (-4 - 4) = (8 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  · rw [show (4 - 0) * (4 - 0) + (0 - 0) * (0 - 0) + (0 - 0) * (0 - 0) = (4 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  · rw [show (4 - 0) * (4 - 0) + (0 - 3) * (0 - 3) + (0 - 0) * (0 - 0) = (5 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  · rw [show (4 - 0) * (4 - 0) + (0 - 0) * (0 - 0) + (0 - 4) * (0 - 4) = (4 : ℝ) ^ 2 * 2 by
        norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  · rw [show (3 - 0) * (3 - 0) + (0 - 0) * (0 - 0) + (0 - 0) * (0 - 0) = (3 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  · rw [show (3 - 0) * (3 - 0) + (0 - 3) * (0 - 3) + (0 - 0) * (0 - 0) = (3 : ℝ) ^ 2 * 2 by
        norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  · rw [show (3 - 0) * (3 - 0) + (0 - 0) * (0 - 0) + (0 - 4) * (0 - 4) = (5 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  · rw [show (0 - 0) * (0 - 0) + (-3 - 0) * (-3 - 0) + (0 - 0) * (0 - 0) = (3 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  · rw [show (0 - 0) * (0 - 0) + (-3 - 3) * (-3 - 3) + (0 - 0) * (0 - 0) = (6 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  · rw [show (0 - 0) * (0 - 0) + (-3 - 0) * (-3 - 0) + (0 - 4) * (0 - 4) = (5 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  · rw [show (4 - 0) * (4 - 0) + (3 - 0) * (3 - 0) + (0 - 0) * (0 - 0) = (5 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  · rw [show (4 - 0) * (4 - 0) + (3 - 3) * (3 - 3) + (0 - 0) * (0 - 0) = (4 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  · norm_num

/-- Exact source orientation Jacobian columns
$\partial (\mathbf{Q}_B(\mathbf{0}) \widetilde{\mathbf{s}}_{B,b}) / \partial \Phi_{B,k}$
for the separated-centroid zero-mean near-field witness. -/
theorem nfWitness_orient_cols :
    (orientationMatrixDeriv 0 0 *ᵥ nfWitnessSB 0 = ![1, 0, 0] ∧
     orientationMatrixDeriv 0 0 *ᵥ nfWitnessSB 1 = ![-2, 0, 0] ∧
     orientationMatrixDeriv 0 0 *ᵥ nfWitnessSB 2 = ![1, 0, 0]) ∧
    (orientationMatrixDeriv 0 1 *ᵥ nfWitnessSB 0 = ![-(4 / 3 : ℝ), 0, 0] ∧
     orientationMatrixDeriv 0 1 *ᵥ nfWitnessSB 1 = ![-(4 / 3 : ℝ), 0, 0] ∧
     orientationMatrixDeriv 0 1 *ᵥ nfWitnessSB 2 = ![8 / 3, 0, 0]) ∧
    (orientationMatrixDeriv 0 2 *ᵥ nfWitnessSB 0 = ![0, 4 / 3, -1] ∧
     orientationMatrixDeriv 0 2 *ᵥ nfWitnessSB 1 = ![0, 4 / 3, 2] ∧
     orientationMatrixDeriv 0 2 *ᵥ nfWitnessSB 2 = ![0, -(8 / 3 : ℝ), -1]) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  all_goals
    ext i
    fin_cases i <;>
      simp [orientationMatrixDeriv_def, TauCeti.crossProductMatrix_apply, nfWitnessSB,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Exact destination orientation Jacobian columns
$\partial (\mathbf{Q}_U(\mathbf{0}) \widetilde{\mathbf{s}}_{U,u}) / \partial \Phi_{U,k}$
for the separated-centroid zero-mean near-field witness. -/
theorem nfWitness_dest_orient_cols :
    (orientationMatrixDeriv 0 0 *ᵥ nfWitnessSU 0 = ![-(5 / 2 : ℝ), -(11 / 6 : ℝ), 0] ∧
     orientationMatrixDeriv 0 1 *ᵥ nfWitnessSU 0 = ![4, 0, 11 / 6] ∧
     orientationMatrixDeriv 0 2 *ᵥ nfWitnessSU 0 = ![0, -4, 5 / 2]) ∧
    (orientationMatrixDeriv 0 0 *ᵥ nfWitnessSU 1 = ![1 / 2, -(11 / 6 : ℝ), 0] ∧
     orientationMatrixDeriv 0 1 *ᵥ nfWitnessSU 1 = ![-4, 0, 11 / 6] ∧
     orientationMatrixDeriv 0 2 *ᵥ nfWitnessSU 1 = ![0, 4, -(1 / 2 : ℝ)]) ∧
    (orientationMatrixDeriv 0 0 *ᵥ nfWitnessSU 2 = ![1 / 2, 13 / 6, 0] ∧
     orientationMatrixDeriv 0 1 *ᵥ nfWitnessSU 2 = ![0, 0, -(13 / 6 : ℝ)] ∧
     orientationMatrixDeriv 0 2 *ᵥ nfWitnessSU 2 = ![0, 0, -(1 / 2 : ℝ)]) ∧
    (orientationMatrixDeriv 0 0 *ᵥ nfWitnessSU 3 = ![1 / 2, 7 / 6, 0] ∧
     orientationMatrixDeriv 0 1 *ᵥ nfWitnessSU 3 = ![0, 0, -(7 / 6 : ℝ)] ∧
     orientationMatrixDeriv 0 2 *ᵥ nfWitnessSU 3 = ![0, 0, -(1 / 2 : ℝ)]) ∧
    (orientationMatrixDeriv 0 0 *ᵥ nfWitnessSU 4 = ![7 / 2, -(11 / 6 : ℝ), 0] ∧
     orientationMatrixDeriv 0 1 *ᵥ nfWitnessSU 4 = ![0, 0, 11 / 6] ∧
     orientationMatrixDeriv 0 2 *ᵥ nfWitnessSU 4 = ![0, 0, -(7 / 2 : ℝ)]) ∧
    (orientationMatrixDeriv 0 0 *ᵥ nfWitnessSU 5 = ![-(5 / 2 : ℝ), 13 / 6, 0] ∧
     orientationMatrixDeriv 0 1 *ᵥ nfWitnessSU 5 = ![0, 0, -(13 / 6 : ℝ)] ∧
     orientationMatrixDeriv 0 2 *ᵥ nfWitnessSU 5 = ![0, 0, 5 / 2]) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  all_goals
    ext i
    fin_cases i <;>
      simp [orientationMatrixDeriv_def, TauCeti.crossProductMatrix_apply, nfWitnessSU,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Exact complex phase factors at rational propagation distances for the near-field witness. -/
theorem nfWitness_exp_helpers :
    Complex.exp (-(Complex.I * (2 * Real.pi * (8 / 4)))) = 1 ∧
    Complex.exp (-(Complex.I * (2 * Real.pi * (6 / 4)))) = -1 ∧
    Complex.exp (-(Complex.I * (2 * Real.pi * (5 / 4)))) = -Complex.I ∧
    Complex.exp (-(Complex.I * (2 * Real.pi * (4 / 4)))) = 1 ∧
    Complex.exp (-(Complex.I * (2 * Real.pi * (3 / 4)))) = Complex.I ∧
    Complex.exp (-(Complex.I * (2 * Real.pi))) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have harg : -(Complex.I * (2 * Real.pi * (8 / 4))) =
        (-2 : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [harg]; exact Complex.exp_int_mul_two_pi_mul_I (-2)
  · have harg : -(Complex.I * (2 * Real.pi * (6 / 4))) =
        -(Real.pi * Complex.I) + (-1 : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_neg_pi_mul_I,
      Complex.exp_int_mul_two_pi_mul_I (-1), mul_one]
  · have harg : -(Complex.I * (2 * Real.pi * (5 / 4))) =
        (-Real.pi / 2 : ℂ) * Complex.I + (-1 : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_neg_pi_div_two_mul_I,
      Complex.exp_int_mul_two_pi_mul_I (-1), mul_one]
  · have harg : -(Complex.I * (2 * Real.pi * (4 / 4))) =
        (-1 : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [harg]; exact Complex.exp_int_mul_two_pi_mul_I (-1)
  · have harg : -(Complex.I * (2 * Real.pi * (3 / 4))) =
        (Real.pi / 2 : ℂ) * Complex.I + (-1 : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_pi_div_two_mul_I,
      Complex.exp_int_mul_two_pi_mul_I (-1), mul_one]
  · have harg : -(Complex.I * (2 * Real.pi)) = (-1 : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg]; exact Complex.exp_int_mul_two_pi_mul_I (-1)

/-! ### 3. Dual-Role Reciprocity and Positive-Definiteness Transfer -/

/-- Dual-role reduction with nonzero real scaling $c$: if a primal 1-slot $6$-antenna FIM
`gaussianFIM 2 dμPrim` is positive definite and `dμPrim idx 0 u = (c : ℂ) * ∑ b, dμDual idx u b`,
then the $6$-slot $3$-antenna dual FIM `gaussianFIM 2 dμDual` is positive definite. -/
theorem nfDual_gaussianFIM_posDef_of_primal_smul_sum {ι : Type*} [Finite ι]
    (dμPrim : ι → Fin 1 → Fin 6 → ℂ) (dμDual : ι → Fin 6 → Fin 3 → ℂ)
    {c : ℝ} (hc : c ≠ 0) (hprim : (gaussianFIM 2 dμPrim).PosDef)
    (hsum : ∀ idx (u : Fin 6), dμPrim idx 0 u = (c : ℂ) * ∑ b : Fin 3, dμDual idx u b) :
    (gaussianFIM 2 dμDual).PosDef := by
  have := Fintype.ofFinite ι
  have hpsd : (gaussianFIM 2 dμDual).PosSemidef := gaussianFIM_posSemidef (by norm_num) dμDual
  refine ⟨hpsd.1, fun {z} hz ↦ ?_⟩
  have hprim_pos := hprim.2 hz
  rw [gaussianFIM_finsupp_quadForm_eq] at hprim_pos
  have h22 : (2 : ℝ) / 2 = 1 := by norm_num
  simp only [Fin.sum_univ_one, Fin.isValue, h22, one_mul] at hprim_pos
  have hquad_dual :
      (z.sum fun i zi ↦ z.sum fun j zj ↦ star zi * (gaussianFIM 2 dμDual) i j * zj) =
      ∑ u : Fin 6, ∑ b : Fin 3, Complex.normSq (∑ i, (z i : ℂ) * dμDual i u b) := by
    rw [gaussianFIM_finsupp_quadForm_eq, h22, one_mul]
  have hcs :
      (∑ u : Fin 6, Complex.normSq (∑ i, (z i : ℂ) * dμPrim i 0 u)) ≤
      (3 * c ^ 2) *
        (∑ u : Fin 6, ∑ b : Fin 3, Complex.normSq (∑ i, (z i : ℂ) * dμDual i u b)) := by
    have hsq3 : ∀ g : Fin 3 → ℝ, (∑ b : Fin 3, g b) ^ 2 ≤ 3 * ∑ b : Fin 3, g b ^ 2 := fun g ↦ by
      simp only [Fin.sum_univ_three]
      nlinarith [sq_nonneg (g 0 - g 1), sq_nonneg (g 1 - g 2), sq_nonneg (g 0 - g 2)]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    have hsum_u :
        (∑ i, (z i : ℂ) * dμPrim i 0 u) =
        (c : ℂ) * ∑ b : Fin 3, ∑ i, (z i : ℂ) * dμDual i u b := by
      simp_rw [hsum, ← mul_assoc, mul_comm ((z _ : ℝ) : ℂ) (c : ℂ), mul_assoc, ← Finset.mul_sum]
      congr 1
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hsum_u, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_apply, Complex.re_sum,
      Complex.im_sum]
    have hre := hsq3 (fun b ↦ (∑ i, (z i : ℂ) * dμDual i u b).re)
    have him := hsq3 (fun b ↦ (∑ i, (z i : ℂ) * dμDual i u b).im)
    simp only [sq] at hre him
    have hc_sq : 0 ≤ c * c := mul_self_nonneg c
    have h3 :
        (∑ b : Fin 3, (∑ i, (z i : ℂ) * dμDual i u b).re) *
            (∑ b : Fin 3, (∑ i, (z i : ℂ) * dμDual i u b).re) +
          (∑ b : Fin 3, (∑ i, (z i : ℂ) * dμDual i u b).im) *
            (∑ b : Fin 3, (∑ i, (z i : ℂ) * dμDual i u b).im) ≤
        3 * ∑ b : Fin 3, Complex.normSq (∑ i, (z i : ℂ) * dμDual i u b) := by
      have hrhs :
          3 * (∑ b : Fin 3, Complex.normSq (∑ i, (z i : ℂ) * dμDual i u b)) =
          (3 * ∑ b : Fin 3, (∑ i, (z i : ℂ) * dμDual i u b).re *
            (∑ i, (z i : ℂ) * dμDual i u b).re) +
          (3 * ∑ b : Fin 3, (∑ i, (z i : ℂ) * dμDual i u b).im *
            (∑ i, (z i : ℂ) * dμDual i u b).im) := by
        simp only [Complex.normSq_apply, Finset.sum_add_distrib, mul_add]
      rw [hrhs]
      linarith
    calc
      (c * c) *
          ((∑ b : Fin 3, (∑ i, (z i : ℂ) * dμDual i u b).re) *
              (∑ b : Fin 3, (∑ i, (z i : ℂ) * dμDual i u b).re) +
            (∑ b : Fin 3, (∑ i, (z i : ℂ) * dμDual i u b).im) *
              (∑ b : Fin 3, (∑ i, (z i : ℂ) * dμDual i u b).im))
          ≤ (c * c) * (3 * ∑ b : Fin 3, Complex.normSq (∑ i, (z i : ℂ) * dμDual i u b)) :=
            mul_le_mul_of_nonneg_left h3 hc_sq
      _ = 3 * c ^ 2 * ∑ b : Fin 3, Complex.normSq (∑ i, (z i : ℂ) * dμDual i u b) := by ring
  have hc_pos : 0 < 3 * c ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hc)
  rw [hquad_dual]
  nlinarith

/-- Dual-role reduction: if a primal 1-slot $6$-antenna FIM `gaussianFIM 2 dμPrim` is positive
definite and `dμPrim idx 0 u = ∑ b : Fin 3, dμDual idx u b`, then the $6$-slot $3$-antenna
dual FIM `gaussianFIM 2 dμDual` is positive definite. -/
theorem nfDual_gaussianFIM_posDef_of_primal_sum {ι : Type*} [Finite ι]
    (dμPrim : ι → Fin 1 → Fin 6 → ℂ) (dμDual : ι → Fin 6 → Fin 3 → ℂ)
    (hprim : (gaussianFIM 2 dμPrim).PosDef)
    (hsum : ∀ idx (u : Fin 6), dμPrim idx 0 u = ∑ b : Fin 3, dμDual idx u b) :
    (gaussianFIM 2 dμDual).PosDef :=
  nfDual_gaussianFIM_posDef_of_primal_smul_sum dμPrim dμDual (c := 1) one_ne_zero hprim
    fun idx u ↦ by simpa using hsum idx u

/-- Reciprocity symmetry of Euclidean propagation distances between the primal and dual-role
near-field witness configurations. -/
theorem nfDual_dist_symm (b : Fin 3) (x : Fin 6) :
    nearFieldDist nfWitnessPU 0 (nfWitnessSU x) nfWitnessPB 0 (nfWitnessSB b) =
      nearFieldDist nfWitnessPB 0 (nfWitnessSB b) nfWitnessPU 0 (nfWitnessSU x) := by
  simp only [nearFieldDist_def, centroidDist_def, dotProduct, Pi.sub_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Identity-precoding transmit inner sum $\sum_d F_{0,b,d} x_{0,d} = 3^{-1/2}$ for
`nfWitnessF` and unit-norm `nfWitnessX`. -/
theorem nfWitness_fx_one (b : Fin 3) :
    (∑ d : Fin 3, nfWitnessF 0 b d * nfWitnessX 0 d) = ((Real.sqrt 3)⁻¹ : ℂ) := by
  fin_cases b <;> simp [nfWitnessF_apply, nfWitnessX_apply, Matrix.one_apply]

/-- Time-division dual-role precoding selector
$\sum_d F^{\mathrm{dual}}_{x,x',d} x^{\mathrm{dual}}_{x,d} = \delta_{x',x}$. -/
theorem nfDual_fdx_eq (x x' : Fin 6) :
    (∑ d : Fin 1, nfDualF x x' d * nfDualX x d) = if x' = x then 1 else 0 := by
  simp [nfDualF_apply, nfDualX_apply]

/-- Reciprocity identity equating the primal complex-gain derivative `nfWitnessBeta c 0 u` to
$3^{-1/2}$ times the sum across dual destination antennas
$\sum_b \mathrm{nfDualBeta}\; c\; u\; b$. -/
theorem nfDual_beta_sum_eq (c : Fin 2) (u : Fin 6) :
    nfWitnessBeta c 0 u = ((Real.sqrt 3)⁻¹ : ℂ) * ∑ b : Fin 3, nfDualBeta c u b := by
  have hdelay_symm : ∀ (b : Fin 3) (x : Fin 6),
      nearFieldDelay 4 nfWitnessPU 0 (nfWitnessSU x) nfWitnessPB 0 (nfWitnessSB b) =
        nearFieldDelay 4 nfWitnessPB 0 (nfWitnessSB b) nfWitnessPU 0 (nfWitnessSU x) :=
    fun b x ↦ by simp only [nearFieldDelay_def, nfDual_dist_symm b x]
  have hsumR_all :
      (∑ b : Fin 3, ∑ d : Fin 3, nfWitnessF 0 b d * nfWitnessX 0 d *
        Complex.exp (-Complex.I * (2 * Real.pi * ((1 : ℝ) : ℂ) *
          nearFieldDelay 4 nfWitnessPB 0 (nfWitnessSB b) nfWitnessPU 0 (nfWitnessSU u)))) =
      ((Real.sqrt 3)⁻¹ : ℂ) *
        ∑ b : Fin 3, ∑ x : Fin 6, ∑ d : Fin 1, nfDualF u x d * nfDualX u d *
          Complex.exp (-Complex.I * (2 * Real.pi * ((1 : ℝ) : ℂ) *
            nearFieldDelay 4 nfWitnessPU 0 (nfWitnessSU x) nfWitnessPB 0 (nfWitnessSB b))) := by
    have hsumR : ∀ b : Fin 3,
        (∑ x : Fin 6, (∑ d : Fin 1, nfDualF u x d * nfDualX u d) *
          Complex.exp (-Complex.I * (2 * Real.pi * ((1 : ℝ) : ℂ) *
            nearFieldDelay 4 nfWitnessPU 0 (nfWitnessSU x) nfWitnessPB 0 (nfWitnessSB b)))) =
        Complex.exp (-Complex.I * (2 * Real.pi * ((1 : ℝ) : ℂ) *
          nearFieldDelay 4 nfWitnessPB 0 (nfWitnessSB b) nfWitnessPU 0 (nfWitnessSU u))) := by
      intro b
      simp_rw [nfDual_fdx_eq u, hdelay_symm b]
      simp
    calc
      (∑ b : Fin 3, ∑ d : Fin 3, nfWitnessF 0 b d * nfWitnessX 0 d *
          Complex.exp (-Complex.I * (2 * Real.pi * ((1 : ℝ) : ℂ) *
            nearFieldDelay 4 nfWitnessPB 0 (nfWitnessSB b) nfWitnessPU 0 (nfWitnessSU u))))
          = ∑ b : Fin 3, (∑ d : Fin 3, nfWitnessF 0 b d * nfWitnessX 0 d) *
              Complex.exp (-Complex.I * (2 * Real.pi * ((1 : ℝ) : ℂ) *
                nearFieldDelay 4 nfWitnessPB 0 (nfWitnessSB b) nfWitnessPU 0
                  (nfWitnessSU u))) := by
            refine Finset.sum_congr rfl fun b _ ↦ by rw [Finset.sum_mul]
      _ = ∑ b : Fin 3, ((Real.sqrt 3)⁻¹ : ℂ) *
            Complex.exp (-Complex.I * (2 * Real.pi * ((1 : ℝ) : ℂ) *
              nearFieldDelay 4 nfWitnessPB 0 (nfWitnessSB b) nfWitnessPU 0 (nfWitnessSU u))) := by
            refine Finset.sum_congr rfl fun b _ ↦ by rw [nfWitness_fx_one b]
      _ = ((Real.sqrt 3)⁻¹ : ℂ) *
            ∑ b : Fin 3, Complex.exp (-Complex.I * (2 * Real.pi * ((1 : ℝ) : ℂ) *
              nearFieldDelay 4 nfWitnessPB 0 (nfWitnessSB b) nfWitnessPU 0 (nfWitnessSU u))) := by
            rw [Finset.mul_sum]
      _ = ((Real.sqrt 3)⁻¹ : ℂ) *
            ∑ b : Fin 3, ∑ x : Fin 6, (∑ d : Fin 1, nfDualF u x d * nfDualX u d) *
              Complex.exp (-Complex.I * (2 * Real.pi * ((1 : ℝ) : ℂ) *
                nearFieldDelay 4 nfWitnessPU 0 (nfWitnessSU x) nfWitnessPB 0
                  (nfWitnessSB b))) := by
            congr 1
            refine Finset.sum_congr rfl fun b _ ↦ (hsumR b).symm
      _ = ((Real.sqrt 3)⁻¹ : ℂ) *
            ∑ b : Fin 3, ∑ x : Fin 6, ∑ d : Fin 1, nfDualF u x d * nfDualX u d *
              Complex.exp (-Complex.I * (2 * Real.pi * ((1 : ℝ) : ℂ) *
                nearFieldDelay 4 nfWitnessPU 0 (nfWitnessSU x) nfWitnessPB 0
                  (nfWitnessSB b))) := by
            congr 1
            refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun x _ ↦
              Finset.sum_mul _ _ _
  fin_cases c
  · simp only [nfWitnessBeta_apply, nfDualBeta_apply, Fin.zero_eta, ↓reduceIte,
      nearFieldDerivBetaRe_apply]
    exact hsumR_all
  · simp only [nfWitnessBeta_apply, nfDualBeta_apply, Fin.mk_one, one_ne_zero,
      ↓reduceIte, nearFieldDerivBetaIm_apply, nearFieldDerivBetaRe_apply]
    rw [← Finset.mul_sum, hsumR_all, mul_left_comm]

/-- Negating the first derivative block preserves strict positive definiteness of the joint
`gaussianFIM`. -/
theorem nearField_gaussianFIM_posDef_neg_left {m₁ m₂ n : Type*} [Finite m₁] [Finite m₂]
    [Finite n] {T NU : ℕ} {σSq : ℝ}
    (dμ₁ dμ₁' : m₁ → Fin T → Fin NU → ℂ) (dμ₂ : m₂ → Fin T → Fin NU → ℂ)
    (dμBeta : n → Fin T → Fin NU → ℂ)
    (hneg : ∀ k t u, dμ₁' k t u = -dμ₁ k t u)
    (hpd : (gaussianFIM σSq (Sum.elim (Sum.elim dμ₁ dμ₂) dμBeta)).PosDef) :
    (gaussianFIM σSq (Sum.elim (Sum.elim dμ₁' dμ₂) dμBeta)).PosDef := by
  classical
  have := Fintype.ofFinite m₁
  have := Fintype.ofFinite m₂
  have := Fintype.ofFinite n
  refine ⟨gaussianFIM_isHermitian σSq _, fun {z} hz ↦ ?_⟩
  let f : (m₁ ⊕ m₂) ⊕ n → ℝ := fun
    | Sum.inl (Sum.inl i) => -z (Sum.inl (Sum.inl i))
    | Sum.inl (Sum.inr j) => z (Sum.inl (Sum.inr j))
    | Sum.inr b => z (Sum.inr b)
  let z' : (m₁ ⊕ m₂) ⊕ n →₀ ℝ := Finsupp.equivFunOnFinite.symm f
  have hz' : z' ≠ 0 := by
    intro h0
    apply hz
    ext ((i | j) | b)
    · have hi := congr_fun (congrArg DFunLike.coe h0) (Sum.inl (Sum.inl i))
      simp only [z', f, Finsupp.equivFunOnFinite_symm_apply_apply, Finsupp.coe_zero,
        Pi.zero_apply, neg_eq_zero] at hi
      simpa using hi
    · have hj := congr_fun (congrArg DFunLike.coe h0) (Sum.inl (Sum.inr j))
      simpa [z', f] using hj
    · have hb := congr_fun (congrArg DFunLike.coe h0) (Sum.inr b)
      simpa [z', f] using hb
  have hpos := hpd.2 hz'
  rw [gaussianFIM_finsupp_quadForm_eq] at hpos ⊢
  have hsum : ∀ t u,
      (∑ x : (m₁ ⊕ m₂) ⊕ n,
        ((z x : ℝ) : ℂ) * (Sum.elim (Sum.elim dμ₁' dμ₂) dμBeta) x t u) =
      (∑ x : (m₁ ⊕ m₂) ⊕ n,
        ((z' x : ℝ) : ℂ) * (Sum.elim (Sum.elim dμ₁ dμ₂) dμBeta) x t u) := by
    intro t u
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, z', f,
      Finsupp.equivFunOnFinite_symm_apply_apply, hneg, Complex.ofReal_neg, neg_mul, mul_neg]
  simp_rw [hsum]
  exact hpos

/-- Adding a real linear combination of the first derivative block to the second derivative block
preserves strict positive definiteness of the joint `gaussianFIM`. -/
theorem nearField_gaussianFIM_posDef_add_linear_right {m₁ m₂ n : Type*} [Fintype m₁] [Finite m₂]
    [Finite n] {T NU : ℕ} {σSq : ℝ}
    (dμ₁ : m₁ → Fin T → Fin NU → ℂ) (dμ₂ dμ₂' : m₂ → Fin T → Fin NU → ℂ)
    (dμBeta : n → Fin T → Fin NU → ℂ) (A : Matrix m₂ m₁ ℝ)
    (hshift : ∀ k t u, dμ₂' k t u = dμ₂ k t u + ∑ j : m₁, (A k j : ℂ) * dμ₁ j t u)
    (hpd : (gaussianFIM σSq (Sum.elim (Sum.elim dμ₁ dμ₂) dμBeta)).PosDef) :
    (gaussianFIM σSq (Sum.elim (Sum.elim dμ₁ dμ₂') dμBeta)).PosDef := by
  classical
  let _ : Fintype m₂ := Fintype.ofFinite m₂
  let _ : Fintype n := Fintype.ofFinite n
  refine ⟨gaussianFIM_isHermitian σSq _, fun {z} hz ↦ ?_⟩
  let f : (m₁ ⊕ m₂) ⊕ n → ℝ := fun
    | Sum.inl (Sum.inl j) => z (Sum.inl (Sum.inl j)) + ∑ k : m₂, z (Sum.inl (Sum.inr k)) * A k j
    | Sum.inl (Sum.inr k) => z (Sum.inl (Sum.inr k))
    | Sum.inr b => z (Sum.inr b)
  let z' : (m₁ ⊕ m₂) ⊕ n →₀ ℝ := Finsupp.equivFunOnFinite.symm f
  have hz' : z' ≠ 0 := by
    intro h0
    apply hz
    have h2 : ∀ k : m₂, z (Sum.inl (Sum.inr k)) = 0 := fun k ↦ by
      have hk := congr_fun (congrArg DFunLike.coe h0) (Sum.inl (Sum.inr k))
      simpa [z', f] using hk
    have hb : ∀ b : n, z (Sum.inr b) = 0 := fun b ↦ by
      have hb0 := congr_fun (congrArg DFunLike.coe h0) (Sum.inr b)
      simpa [z', f] using hb0
    have h1 : ∀ j : m₁, z (Sum.inl (Sum.inl j)) = 0 := fun j ↦ by
      have hj := congr_fun (congrArg DFunLike.coe h0) (Sum.inl (Sum.inl j))
      simp only [z', f, Finsupp.equivFunOnFinite_symm_apply_apply, Finsupp.coe_zero,
        Pi.zero_apply] at hj
      simpa [h2] using hj
    ext ((j | k) | b)
    · simpa using h1 j
    · simpa using h2 k
    · simpa using hb b
  have hpos := hpd.2 hz'
  rw [gaussianFIM_finsupp_quadForm_eq] at hpos ⊢
  have hsum : ∀ t u,
      (∑ x : (m₁ ⊕ m₂) ⊕ n,
        ((z x : ℝ) : ℂ) * (Sum.elim (Sum.elim dμ₁ dμ₂') dμBeta) x t u) =
      (∑ x : (m₁ ⊕ m₂) ⊕ n,
        ((z' x : ℝ) : ℂ) * (Sum.elim (Sum.elim dμ₁ dμ₂) dμBeta) x t u) := by
    intro t u
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, z', f,
      Finsupp.equivFunOnFinite_symm_apply_apply, hshift, mul_add, Complex.ofReal_add,
      Finset.sum_add_distrib, add_mul, Finset.mul_sum]
    have hswap :
        (∑ k : m₂, ∑ j : m₁, (z (Sum.inl (Sum.inr k)) : ℂ) * ((A k j : ℂ) * dμ₁ j t u)) =
        ∑ j : m₁, ∑ k : m₂, ((z (Sum.inl (Sum.inr k)) : ℝ) : ℂ) * ((A k j : ℝ) : ℂ) *
          dμ₁ j t u := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
    rw [hswap]
    ring
  simp_rw [hsum]
  exact hpos

/-- Scaling all derivative functions by a nonzero real scalar `c` preserves strict positive
definiteness of `gaussianFIM`. -/
theorem nearField_gaussianFIM_posDef_smul_deriv {ι : Type*} [Finite ι] {T NU : ℕ} {σSq c : ℝ}
    (hc : c ≠ 0) (dμ dμ' : ι → Fin T → Fin NU → ℂ)
    (hsmul : ∀ i t u, dμ' i t u = (c : ℂ) * dμ i t u)
    (hpd : (gaussianFIM σSq dμ).PosDef) :
    (gaussianFIM σSq dμ').PosDef := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  refine ⟨gaussianFIM_isHermitian σSq _, fun {z} hz ↦ ?_⟩
  let z' : ι →₀ ℝ := c • z
  have hz' : z' ≠ 0 := smul_ne_zero hc hz
  have hpos := hpd.2 hz'
  rw [gaussianFIM_finsupp_quadForm_eq] at hpos ⊢
  have hsum : ∀ t u,
      (∑ i : ι, ((z i : ℝ) : ℂ) * dμ' i t u) =
      ∑ i : ι, ((z' i : ℝ) : ℂ) * dμ i t u := by
    intro t u
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [z', Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hsmul, Complex.ofReal_mul]
    ring
  simp_rw [hsum]
  exact hpos

end Papers.arxiv_2307_00078
