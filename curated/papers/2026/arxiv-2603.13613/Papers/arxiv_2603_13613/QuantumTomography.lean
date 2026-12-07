module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos C. Rodriguez, "Robust Sequential
   Tracking via Bounded Information Geometry and Non-Parametric Field Actions", arXiv:2603.13613
   (v1), https://arxiv.org/abs/2603.13613. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13613.Defs
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Single-Qubit Quantum State Tomography and Bounded Information Geometry

Formalization of Section 4.3 (Eqs. 9–11) of Carlos C. Rodriguez, *Robust Sequential Tracking via
Bounded Information Geometry and Non-Parametric Field Actions* (`arXiv:2603.13613v1`), proved under
standard Lean axioms:

- Canonical Pauli algebra (`TauCeti.pauli`) and Bloch-ball density-matrix characterization
  (`QuantumInformation.blochState` / `blochMatrix`, `Matrix.IsDensityMatrix`).
- Nonnegativity of matrix quantum $\delta$-information separation (`quantumDeltaDiv`), its radial
  Bloch-ball formula relative to $I / 2$, and positive definiteness inside the bounded droplet.
- Empirical single-qubit tomography benchmarks (`mleQubitMatrix`, `boundedQubitMatrix`) and
  eigenvalue disproofs/repairs (`not_isEigenvalue_neg_380_mleQubitMatrix`,
  `not_isEigenvalue_boundedQubitMatrix`).
-/

public section

noncomputable section

open InformationTheory Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder NNReal

namespace Papers.arxiv_2603_13613

/-! ### Section 1: Canonical Pauli Algebra and Bloch Parameterization -/

section PauliAndBloch

/-- The Pauli-$X$ matrix is Hermitian. -/
theorem isHermitian_pauliX : pauliX.IsHermitian :=
  TauCeti.isHermitian_pauli _

/-- The Pauli-$Y$ matrix is Hermitian. -/
theorem isHermitian_pauliY : pauliY.IsHermitian :=
  TauCeti.isHermitian_pauli _

/-- The Pauli-$Z$ matrix is Hermitian. -/
theorem isHermitian_pauliZ : pauliZ.IsHermitian :=
  TauCeti.isHermitian_pauli _

/-- The Pauli-$X$ matrix is traceless. -/
theorem trace_pauliX : Matrix.trace pauliX = 0 :=
  TauCeti.trace_pauli _

/-- The Pauli-$Y$ matrix is traceless. -/
theorem trace_pauliY : Matrix.trace pauliY = 0 :=
  TauCeti.trace_pauli _

/-- The Pauli-$Z$ matrix is traceless. -/
theorem trace_pauliZ : Matrix.trace pauliZ = 0 :=
  TauCeti.trace_pauli _

/-- The Pauli-$X$ matrix squares to the identity. -/
theorem pauliX_mul_self : pauliX * pauliX = 1 := by
  rw [TauCeti.pauli_mul_self]; simp [dotProduct, Fin.sum_univ_three]

/-- The Pauli-$Y$ matrix squares to the identity. -/
theorem pauliY_mul_self : pauliY * pauliY = 1 := by
  rw [TauCeti.pauli_mul_self]; simp [dotProduct, Fin.sum_univ_three]

/-- The Pauli-$Z$ matrix squares to the identity. -/
theorem pauliZ_mul_self : pauliZ * pauliZ = 1 := by
  rw [TauCeti.pauli_mul_self]; simp [dotProduct, Fin.sum_univ_three]

private lemma pauli_anticomm {u v : Fin 3 → ℝ} (huv : u ⬝ᵥ v = 0) (hvu : v ⬝ᵥ u = 0)
    (hcross : u ⨯₃ v + v ⨯₃ u = 0) :
    TauCeti.pauli u * TauCeti.pauli v + TauCeti.pauli v * TauCeti.pauli u = 0 := by
  rw [TauCeti.pauli_mul_pauli, TauCeti.pauli_mul_pauli, huv, hvu]
  simp only [Complex.ofReal_zero, zero_smul, zero_add]
  rw [← smul_add, ← map_add, hcross, map_zero, smul_zero]

/-- Pauli-$X$ and Pauli-$Y$ anticommute. -/
theorem pauliX_mul_pauliY_add : pauliX * pauliY + pauliY * pauliX = 0 :=
  pauli_anticomm (by simp [dotProduct, Fin.sum_univ_three])
    (by simp [dotProduct, Fin.sum_univ_three])
    (by ext i; fin_cases i <;> simp [crossProduct])

/-- Pauli-$Y$ and Pauli-$Z$ anticommute. -/
theorem pauliY_mul_pauliZ_add : pauliY * pauliZ + pauliZ * pauliY = 0 :=
  pauli_anticomm (by simp [dotProduct, Fin.sum_univ_three])
    (by simp [dotProduct, Fin.sum_univ_three])
    (by ext i; fin_cases i <;> simp [crossProduct])

/-- Pauli-$Z$ and Pauli-$X$ anticommute. -/
theorem pauliZ_mul_pauliX_add : pauliZ * pauliX + pauliX * pauliZ = 0 :=
  pauli_anticomm (by simp [dotProduct, Fin.sum_univ_three])
    (by simp [dotProduct, Fin.sum_univ_three])
    (by ext i; fin_cases i <;> simp [crossProduct])

/-- Expansion of `blochMatrix x y z` in the canonical Pauli basis `(I + x X + y Y + z Z) / 2`. -/
theorem blochMatrix_eq_pauli_comb (x y z : ℝ) :
    blochMatrix x y z =
      (1 / 2 : ℂ) • (1 + (x : ℂ) • pauliX + (y : ℂ) • pauliY + (z : ℂ) • pauliZ) := by
  have hv : (![x, y, z] : Fin 3 → ℝ) =
      x • ![1, 0, 0] + y • ![0, 1, 0] + z • ![0, 0, 1] := by
    ext i; fin_cases i <;> simp
  change QuantumInformation.blochState ![x, y, z] =
    (1 / 2 : ℂ) • (1 + (x : ℂ) • TauCeti.pauli ![1, 0, 0] + (y : ℂ) • TauCeti.pauli ![0, 1, 0] +
      (z : ℂ) • TauCeti.pauli ![0, 0, 1])
  rw [QuantumInformation.blochState_def, QuantumInformation.blochMatrix_def, hv]
  simp only [map_add, map_smul, smul_add, smul_smul]
  push_cast; module

/-- At the origin `(0, 0, 0)`, `blochMatrix 0 0 0` equals the maximally mixed state `I / 2`. -/
theorem blochMatrix_zero : blochMatrix 0 0 0 = maximallyMixedQubit := by
  have h0 : (![0, 0, 0] : Fin 3 → ℝ) = 0 := by ext i; fin_cases i <;> rfl
  change QuantumInformation.blochState ![0, 0, 0] = QuantumInformation.blochState 0
  rw [h0]

/-- Every Bloch linear-inversion matrix with real coordinates is Hermitian. -/
theorem isHermitian_blochMatrix (x y z : ℝ) : (blochMatrix x y z).IsHermitian :=
  QuantumInformation.isHermitian_blochState ![x, y, z]

/-- Every Bloch linear-inversion matrix has unit trace. -/
theorem trace_blochMatrix (x y z : ℝ) : Matrix.trace (blochMatrix x y z) = 1 :=
  QuantumInformation.trace_blochState ![x, y, z]

/-- The determinant of `blochMatrix x y z` equals `(1 - (x^2 + y^2 + z^2)) / 4`. -/
theorem det_blochMatrix (x y z : ℝ) :
    Matrix.det (blochMatrix x y z) = ((1 - (x ^ 2 + y ^ 2 + z ^ 2)) / 4 : ℝ) := by
  change Matrix.det (QuantumInformation.blochState ![x, y, z]) = _
  rw [QuantumInformation.blochState_def, QuantumInformation.det_blochMatrix]
  congr 1; simp [dotProduct, Fin.sum_univ_three]; ring

private lemma re_trace_blochMatrix_mul_pauli (x y z : ℝ) (w : Fin 3 → ℝ) :
    RCLike.re (blochMatrix x y z * TauCeti.pauli w).trace = ![x, y, z] ⬝ᵥ w := by
  have hw : TauCeti.pauli w = QuantumInformation.blochMatrix 0 w := by
    rw [QuantumInformation.blochMatrix_def]; simp
  change RCLike.re (QuantumInformation.blochState ![x, y, z] * TauCeti.pauli w).trace = _
  rw [QuantumInformation.blochState_def, hw]
  change ((QuantumInformation.blochMatrix (1 / 2) ((1 / 2 : ℝ) • ![x, y, z]) *
    QuantumInformation.blochMatrix 0 w).trace).re = ![x, y, z] ⬝ᵥ w
  rw [QuantumInformation.re_trace_blochMatrix_mul_blochMatrix]
  simp [dotProduct, Fin.sum_univ_three]; ring

/-- Recovering the $x$-coordinate via $\mathrm{Re}\,\mathrm{Tr}(\rho X) = x$. -/
theorem re_trace_blochMatrix_mul_pauliX (x y z : ℝ) :
    RCLike.re (blochMatrix x y z * pauliX).trace = x := by
  rw [re_trace_blochMatrix_mul_pauli]; simp [dotProduct, Fin.sum_univ_three]

/-- Recovering the $y$-coordinate via $\mathrm{Re}\,\mathrm{Tr}(\rho Y) = y$. -/
theorem re_trace_blochMatrix_mul_pauliY (x y z : ℝ) :
    RCLike.re (blochMatrix x y z * pauliY).trace = y := by
  rw [re_trace_blochMatrix_mul_pauli]; simp [dotProduct, Fin.sum_univ_three]

/-- Recovering the $z$-coordinate via $\mathrm{Re}\,\mathrm{Tr}(\rho Z) = z$. -/
theorem re_trace_blochMatrix_mul_pauliZ (x y z : ℝ) :
    RCLike.re (blochMatrix x y z * pauliZ).trace = z := by
  rw [re_trace_blochMatrix_mul_pauli]; simp [dotProduct, Fin.sum_univ_three]

/-- Pauli readout expectations of the pure north-pole qubit state `|0⟩⟨0|` are `(0, 0, 1)`. -/
theorem re_trace_trueQubitMatrix_mul_pauli :
    RCLike.re (trueQubitMatrix * pauliX).trace = 0 ∧
    RCLike.re (trueQubitMatrix * pauliY).trace = 0 ∧
    RCLike.re (trueQubitMatrix * pauliZ).trace = 1 :=
  ⟨re_trace_blochMatrix_mul_pauliX 0 0 1,
   re_trace_blochMatrix_mul_pauliY 0 0 1,
   re_trace_blochMatrix_mul_pauliZ 0 0 1⟩

private lemma normSq_vec3 (x y z : ℝ) :
    (![x, y, z] : Fin 3 → ℝ) ⬝ᵥ ![x, y, z] = x ^ 2 + y ^ 2 + z ^ 2 := by
  simp [dotProduct, Fin.sum_univ_three]; ring

/-- A Bloch linear-inversion matrix `blochMatrix x y z` is positive semidefinite if and only if
`(x, y, z)` lies in the closed unit Bloch ball `x^2 + y^2 + z^2 ≤ 1`. -/
theorem posSemidef_blochMatrix_iff (x y z : ℝ) :
    (blochMatrix x y z).PosSemidef ↔ x ^ 2 + y ^ 2 + z ^ 2 ≤ 1 := by
  rw [QuantumInformation.posSemidef_blochState_iff, normSq_vec3]

/-- A Bloch linear-inversion matrix `blochMatrix x y z` is positive definite if and only if
`(x, y, z)` lies in the open unit Bloch ball `x^2 + y^2 + z^2 < 1`. -/
theorem posDef_blochMatrix_iff (x y z : ℝ) :
    (blochMatrix x y z).PosDef ↔ x ^ 2 + y ^ 2 + z ^ 2 < 1 := by
  refine ⟨fun hdef ↦ ?_, fun hlt ↦ ?_⟩
  · have hpsd := hdef.posSemidef
    have hle : x ^ 2 + y ^ 2 + z ^ 2 ≤ 1 := (posSemidef_blochMatrix_iff x y z).mp hpsd
    have hdet : (blochMatrix x y z).det ≠ 0 := hpsd.posDef_iff_det_ne_zero.mp hdef
    rw [det_blochMatrix] at hdet
    have hne : 1 - (x ^ 2 + y ^ 2 + z ^ 2) ≠ 0 := fun h ↦ hdet (by rw [h]; norm_num)
    exact lt_of_le_of_ne hle fun h ↦ hne (by linarith)
  · have hpsd : (blochMatrix x y z).PosSemidef := (posSemidef_blochMatrix_iff x y z).mpr hlt.le
    rw [hpsd.posDef_iff_det_ne_zero, det_blochMatrix]
    have hne : (1 - (x ^ 2 + y ^ 2 + z ^ 2)) / 4 ≠ 0 := by linarith
    exact_mod_cast hne

/-- A Bloch linear-inversion matrix `blochMatrix x y z` is a quantum density matrix if and only if
`(x, y, z)` lies in the closed unit Bloch ball `x^2 + y^2 + z^2 ≤ 1`. -/
theorem isDensityMatrix_blochMatrix_iff (x y z : ℝ) :
    Matrix.IsDensityMatrix (blochMatrix x y z) ↔ x ^ 2 + y ^ 2 + z ^ 2 ≤ 1 := by
  rw [Matrix.isDensityMatrix_iff, posSemidef_blochMatrix_iff, trace_blochMatrix]
  simp

/-- Every single-qubit density matrix is represented by a Bloch vector in the closed unit ball. -/
theorem exists_blochCoords_of_isDensityMatrix (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    ρ.IsDensityMatrix ↔
      ∃ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 ≤ 1 ∧ ρ = blochMatrix x y z := by
  refine ⟨fun hρ ↦ ?_, ?_⟩
  · obtain ⟨a₀, v, hv⟩ := QuantumInformation.exists_blochMatrix_of_isHermitian hρ.isHermitian
    have htr : 2 * (a₀ : ℂ) = 1 := by
      have h1 := hρ.trace
      rw [← hv, QuantumInformation.trace_blochMatrix] at h1
      exact h1
    have ha₀ : a₀ = 1 / 2 := by
      have hre := congrArg Complex.re htr
      simp at hre
      linarith
    have hρeq : ρ = blochMatrix (2 * v 0) (2 * v 1) (2 * v 2) := by
      change ρ = QuantumInformation.blochState ![2 * v 0, 2 * v 1, 2 * v 2]
      rw [← hv, ha₀, QuantumInformation.blochState_def]
      congr 1; ext i; fin_cases i <;> simp
    refine ⟨2 * v 0, 2 * v 1, 2 * v 2, ?_, hρeq⟩
    rw [hρeq, isDensityMatrix_blochMatrix_iff] at hρ
    exact hρ
  · rintro ⟨x, y, z, hball, rfl⟩
    exact (isDensityMatrix_blochMatrix_iff x y z).mpr hball

/-- The maximally mixed single-qubit state `I / 2` is a density matrix. -/
theorem isDensityMatrix_maximallyMixedQubit : maximallyMixedQubit.IsDensityMatrix := by
  rw [← blochMatrix_zero, isDensityMatrix_blochMatrix_iff]; norm_num

/-- The pure north-pole qubit state `|0⟩⟨0|` is a density matrix. -/
theorem isDensityMatrix_trueQubitMatrix : trueQubitMatrix.IsDensityMatrix := by
  change (blochMatrix 0 0 1).IsDensityMatrix; rw [isDensityMatrix_blochMatrix_iff]; norm_num

/-- The pure north-pole qubit state `|0⟩⟨0|` is a rank-one projector (`ρ * ρ = ρ`). -/
theorem trueQubitMatrix_mul_self : trueQubitMatrix * trueQubitMatrix = trueQubitMatrix :=
  (QuantumInformation.blochState_mul_self_eq_self_iff ![0, 0, 1]).mpr
    (by simp [dotProduct, Fin.sum_univ_three])

/-- The Gaussian Pauli readout distribution is a probability measure for every noise level `σ`. -/
theorem isProbabilityMeasure_pauliReadoutMeasure (ρ S : Matrix (Fin 2) (Fin 2) ℂ) (σ : ℝ≥0) :
    IsProbabilityMeasure (pauliReadoutMeasure ρ S σ) := by
  rw [pauliReadoutMeasure_def]; infer_instance

/-- The expectation of the Gaussian Pauli readout distribution equals `Re Tr(ρ S)`. -/
theorem integral_id_pauliReadoutMeasure (ρ S : Matrix (Fin 2) (Fin 2) ℂ) (σ : ℝ≥0) :
    ∫ x, x ∂(pauliReadoutMeasure ρ S σ) = RCLike.re (ρ * S).trace := by
  rw [pauliReadoutMeasure_def]; exact ProbabilityTheory.integral_id_gaussianReal

end PauliAndBloch

/-! ### Section 2: Matrix Quantum $\delta$-Information Separation and Radial Bloch Geometry -/

section QuantumDeltaSeparation

/-- At Bloch radius `r = 0`, the quantum $\delta$-information separation vanishes. -/
@[simp] theorem qubitDeltaDiv_zero (δ : ℝ) : qubitDeltaDiv δ 0 = 0 := by
  rw [qubitDeltaDiv_def]; simp

private lemma qubitDeltaDiv_one {δ : ℝ} (hδ0 : δ ≠ 0) :
    qubitDeltaDiv δ 1 = (1 - (2 : ℝ) ^ (δ - 1)) / (δ * (1 - δ)) := by
  rw [qubitDeltaDiv_def]
  norm_num [Real.zero_rpow hδ0]
  rw [Real.rpow_sub two_pos, Real.rpow_one]

/-- For every `δ ∈ (0, 1)`, `r ↦ qubitDeltaDiv δ r` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_qubitDeltaDiv {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    StrictMonoOn (qubitDeltaDiv δ) (Set.Icc 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  rw [qubitDeltaDiv_def, qubitDeltaDiv_def]
  have hconc := Real.strictConcaveOn_rpow hδ.1 hδ.2
  have hr2_pos : 0 < r₂ := lt_of_le_of_lt hr₁.1 hlt
  have hx_mem : 1 + r₂ ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by linarith [hr₂.1])
  have hy_mem : 1 - r₂ ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by linarith [hr₂.2])
  have hxy_ne : (1 + r₂ : ℝ) ≠ 1 - r₂ := by linarith
  set a : ℝ := (r₂ + r₁) / (2 * r₂)
  set b : ℝ := (r₂ - r₁) / (2 * r₂)
  have ha_pos : 0 < a := div_pos (by linarith [hr₁.1]) (by positivity)
  have hb_pos : 0 < b := div_pos (by linarith) (by positivity)
  have hab : a + b = 1 := by dsimp [a, b]; field_simp [hr2_pos.ne']; ring
  have hba : b + a = 1 := by linarith
  have hcomb1 : a • (1 + r₂) + b • (1 - r₂) = 1 + r₁ := by
    change a * (1 + r₂) + b * (1 - r₂) = 1 + r₁
    dsimp [a, b]; field_simp [hr2_pos.ne']; ring
  have hcomb2 : b • (1 + r₂) + a • (1 - r₂) = 1 - r₁ := by
    change b * (1 + r₂) + a * (1 - r₂) = 1 - r₁
    dsimp [a, b]; field_simp [hr2_pos.ne']; ring
  have h1 := hconc.2 hx_mem hy_mem hxy_ne ha_pos hb_pos hab
  have h2 := hconc.2 hx_mem hy_mem hxy_ne hb_pos ha_pos hba
  rw [hcomb1, smul_eq_mul, smul_eq_mul] at h1
  rw [hcomb2, smul_eq_mul, smul_eq_mul] at h2
  have hsum : (1 + r₂) ^ δ + (1 - r₂) ^ δ < (1 + r₁) ^ δ + (1 - r₁) ^ δ := by
    calc (1 + r₂) ^ δ + (1 - r₂) ^ δ
        = (a + b) * (1 + r₂) ^ δ + (b + a) * (1 - r₂) ^ δ := by rw [hab, hba, one_mul, one_mul]
      _ = (a * (1 + r₂) ^ δ + b * (1 - r₂) ^ δ) + (b * (1 + r₂) ^ δ + a * (1 - r₂) ^ δ) := by
          ring
      _ < (1 + r₁) ^ δ + (1 - r₁) ^ δ := add_lt_add h1 h2
  exact div_lt_div_of_pos_right (by linarith) (mul_pos hδ.1 (sub_pos.mpr hδ.2))

/-- For `δ ∈ (0, 1)` and `r ∈ [0, 1]`, `qubitDeltaDiv δ r` is nonnegative. -/
theorem qubitDeltaDiv_nonneg {δ r : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (hr : r ∈ Set.Icc 0 1) :
    0 ≤ qubitDeltaDiv δ r := by
  rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
  · simp
  · have hlt := strictMonoOn_qubitDeltaDiv hδ
      (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1) hr hr_pos
    rw [qubitDeltaDiv_zero] at hlt; exact hlt.le

/-- For `δ ∈ (0, 1)` and `r ∈ [0, 1]`, `qubitDeltaDiv δ r = 0` if and only if `r = 0`. -/
theorem qubitDeltaDiv_eq_zero_iff {δ r : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (hr : r ∈ Set.Icc 0 1) :
    qubitDeltaDiv δ r = 0 ↔ r = 0 := by
  refine ⟨fun hzero ↦ ?_, fun h ↦ by rw [h, qubitDeltaDiv_zero]⟩
  by_contra hne
  have hr_pos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hne)
  have hlt := strictMonoOn_qubitDeltaDiv hδ
    (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1) hr hr_pos
  rw [qubitDeltaDiv_zero, hzero] at hlt; exact lt_irrefl 0 hlt

/-- Simplified trace formula for matrix quantum $\delta$-information separation on density
matrices. -/
theorem quantumDeltaDiv_eq_one_sub_re_trace {n : Type*} [Fintype n] [DecidableEq n] (δ : ℝ)
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    quantumDeltaDiv δ ρ σ =
      (1 - RCLike.re (cfc (fun t : ℝ ↦ t ^ δ) ρ * cfc (fun t : ℝ ↦ t ^ (1 - δ)) σ).trace) /
        (δ * (1 - δ)) := by
  rw [quantumDeltaDiv_def]
  dsimp only
  simp only [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, hρ.trace, hσ.trace,
    Complex.real_smul, mul_one]
  have hlin : (δ : ℂ) + ((1 - δ : ℝ) : ℂ) = 1 := by push_cast; ring
  rw [hlin, map_sub, RCLike.re_to_complex, Complex.one_re]; ring

private lemma sum_eigenvalues_eq_one_of_isDensityMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) :
    ∑ i, hρ.isHermitian.eigenvalues i = 1 := by
  have htr := hρ.isHermitian.trace_cfc id
  rw [cfc_id ℝ ρ hρ.isHermitian.isSelfAdjoint, hρ.trace] at htr
  simpa using (congrArg RCLike.re htr).symm

/-- Nonnegativity of matrix quantum $\delta$-information separation for density matrices at order
`δ ∈ (0, 1)` via spectral decomposition and Young's inequality. -/
theorem quantumDeltaDiv_nonneg_of_isDensityMatrix {n : Type*} [Fintype n] [DecidableEq n] {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {ρ σ : Matrix n n ℂ}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    0 ≤ quantumDeltaDiv δ ρ σ := by
  have hδ0 : 0 < δ := hδ.1
  have hδ1 : 0 < 1 - δ := sub_pos.mpr hδ.2
  rw [quantumDeltaDiv_eq_one_sub_re_trace δ hρ hσ]
  refine div_nonneg ?_ (mul_pos hδ0 hδ1).le
  rw [sub_nonneg]
  let hA := hρ.isHermitian
  let hB := hσ.isHermitian
  let u := hA.eigenvectorBasis
  let v := hB.eigenvectorBasis
  rw [hA.re_trace_cfc_mul_cfc hB (fun t : ℝ ↦ t ^ δ) (fun t : ℝ ↦ t ^ (1 - δ))]
  have hbound :
      ∑ i, ∑ j,
        (hA.eigenvalues i) ^ δ * (hB.eigenvalues j) ^ (1 - δ) * ‖inner ℂ (u i) (v j)‖ ^ 2 ≤
      ∑ i, ∑ j,
        (δ * hA.eigenvalues i + (1 - δ) * hB.eigenvalues j) * ‖inner ℂ (u i) (v j)‖ ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    gcongr
    exact PaperLib.InformationTheory.rpow_mul_rpow_le_linear_comb hδ
      (hρ.posSemidef.eigenvalues_nonneg i) (hσ.posSemidef.eigenvalues_nonneg j)
  have hsum_left :
      ∑ i, ∑ j, (δ * hA.eigenvalues i) * ‖inner ℂ (u i) (v j)‖ ^ 2 = δ := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    have hv_norm : ∀ i, ∑ j, ‖inner ℂ (u i) (v j)‖ ^ 2 = 1 := fun i ↦ by
      rw [v.sum_sq_norm_inner_left (u i), u.orthonormal.1 i, one_pow]
    simp_rw [hv_norm, mul_one]
    rw [sum_eigenvalues_eq_one_of_isDensityMatrix hρ, mul_one]
  have hsum_right :
      ∑ i, ∑ j, ((1 - δ) * hB.eigenvalues j) * ‖inner ℂ (u i) (v j)‖ ^ 2 = 1 - δ := by
    rw [Finset.sum_comm]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    have hu_norm : ∀ j, ∑ i, ‖inner ℂ (u i) (v j)‖ ^ 2 = 1 := fun j ↦ by
      rw [u.sum_sq_norm_inner_right (v j), v.orthonormal.1 j, one_pow]
    simp_rw [hu_norm, mul_one]
    rw [sum_eigenvalues_eq_one_of_isDensityMatrix hσ, mul_one]
  calc
    ∑ i, ∑ j,
        (hA.eigenvalues i) ^ δ * (hB.eigenvalues j) ^ (1 - δ) * ‖inner ℂ (u i) (v j)‖ ^ 2
      ≤ ∑ i, ∑ j,
          (δ * hA.eigenvalues i + (1 - δ) * hB.eigenvalues j) * ‖inner ℂ (u i) (v j)‖ ^ 2 := hbound
    _ = (∑ i, ∑ j, (δ * hA.eigenvalues i) * ‖inner ℂ (u i) (v j)‖ ^ 2) +
          (∑ i, ∑ j, ((1 - δ) * hB.eigenvalues j) * ‖inner ℂ (u i) (v j)‖ ^ 2) := by
        simp_rw [add_mul, Finset.sum_add_distrib]
    _ = δ + (1 - δ) := by rw [hsum_left, hsum_right]
    _ = 1 := by ring

private lemma cfc_maximallyMixedQubit (g : ℝ → ℝ) :
    cfc g maximallyMixedQubit = ((g (1 / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hmax : maximallyMixedQubit = algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) (1 / 2) := by
    change QuantumInformation.blochState 0 = algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) (1 / 2)
    rw [Algebra.algebraMap_eq_smul_one, QuantumInformation.blochState_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp [QuantumInformation.blochMatrix_apply]
  rw [hmax, cfc_algebraMap (1 / 2 : ℝ) g, Algebra.algebraMap_eq_smul_one]
  ext i j; simp

/-- Exact radial formula for the quantum $\delta$-information separation between any Bloch state
`blochMatrix x y z` in the closed unit ball and the maximally mixed state `I / 2`. -/
theorem quantumDeltaDiv_blochMatrix_maximallyMixedQubit {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {x y z : ℝ} (hball : x ^ 2 + y ^ 2 + z ^ 2 ≤ 1) :
    quantumDeltaDiv δ (blochMatrix x y z) maximallyMixedQubit =
      qubitDeltaDiv δ (Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)) := by
  have hδ0 : 0 < δ := hδ.1
  have hδ1 : 0 < 1 - δ := sub_pos.mpr hδ.2
  have hρ : (blochMatrix x y z).IsDensityMatrix := (isDensityMatrix_blochMatrix_iff x y z).mpr hball
  rw [quantumDeltaDiv_eq_one_sub_re_trace δ hρ isDensityMatrix_maximallyMixedQubit,
    qubitDeltaDiv_def, cfc_maximallyMixedQubit, mul_smul_comm, mul_one, Matrix.trace_smul]
  let hH := hρ.isHermitian
  have htr_cfc :
      RCLike.re ((((1 / 2 : ℝ) ^ (1 - δ) : ℝ) : ℂ) •
        (cfc (fun t : ℝ ↦ t ^ δ) (blochMatrix x y z)).trace) =
        (1 / 2 : ℝ) ^ (1 - δ) * ((hH.eigenvalues 0) ^ δ + (hH.eigenvalues 1) ^ δ) := by
    rw [hH.trace_cfc (fun t : ℝ ↦ t ^ δ), Fin.sum_univ_two]; simp
  rw [htr_cfc]
  set r : ℝ := Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_le : r ≤ 1 := Real.sqrt_le_one.mpr hball
  have hr_sq : r ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := Real.sq_sqrt (by positivity)
  have hsum : hH.eigenvalues 0 + hH.eigenvalues 1 = 1 := by
    have h1 := sum_eigenvalues_eq_one_of_isDensityMatrix hρ
    rwa [Fin.sum_univ_two] at h1
  have hprod : hH.eigenvalues 0 * hH.eigenvalues 1 = (1 - r ^ 2) / 4 := by
    have hdet := hH.det_eq_prod_eigenvalues
    rw [det_blochMatrix, Fin.prod_univ_two, ← map_mul] at hdet
    have hre := congrArg RCLike.re hdet
    rw [RCLike.ofReal_re, RCLike.re_to_complex, Complex.ofReal_re] at hre
    rw [← hre, hr_sq]
  have he1 : hH.eigenvalues 1 = 1 - hH.eigenvalues 0 := by linarith
  have hquad : (hH.eigenvalues 0 - (1 + r) / 2) * (hH.eigenvalues 0 - (1 - r) / 2) = 0 := by
    rw [he1] at hprod; linear_combination -hprod
  have heig_pair :
      (hH.eigenvalues 0) ^ δ + (hH.eigenvalues 1) ^ δ =
        ((1 + r) / 2) ^ δ + ((1 - r) / 2) ^ δ := by
    rcases mul_eq_zero.mp hquad with h0 | h0
    · have he0 : hH.eigenvalues 0 = (1 + r) / 2 := sub_eq_zero.mp h0
      rw [he0, he1, he0]; ring_nf
    · have he0 : hH.eigenvalues 0 = (1 - r) / 2 := sub_eq_zero.mp h0
      rw [he0, he1, he0, add_comm]; ring_nf
  rw [heig_pair]
  have hp1 : ((1 + r) / 2) ^ δ = (1 + r) ^ δ * (1 / 2 : ℝ) ^ δ := by
    rw [div_eq_mul_one_div, Real.mul_rpow (by linarith) (by norm_num)]
  have hp2 : ((1 - r) / 2) ^ δ = (1 - r) ^ δ * (1 / 2 : ℝ) ^ δ := by
    rw [div_eq_mul_one_div, Real.mul_rpow (by linarith) (by norm_num)]
  have hhalf : (1 / 2 : ℝ) ^ (1 - δ) * (1 / 2 : ℝ) ^ δ = 1 / 2 := by
    rw [← Real.rpow_add (by norm_num), sub_add_cancel, Real.rpow_one]
  rw [hp1, hp2]
  have hcomb :
      (1 / 2 : ℝ) ^ (1 - δ) * ((1 + r) ^ δ * (1 / 2 : ℝ) ^ δ + (1 - r) ^ δ * (1 / 2 : ℝ) ^ δ) =
        ((1 + r) ^ δ + (1 - r) ^ δ) / 2 := by
    calc
      (1 / 2 : ℝ) ^ (1 - δ) * ((1 + r) ^ δ * (1 / 2 : ℝ) ^ δ + (1 - r) ^ δ * (1 / 2 : ℝ) ^ δ)
        = ((1 + r) ^ δ + (1 - r) ^ δ) * ((1 / 2 : ℝ) ^ (1 - δ) * (1 / 2 : ℝ) ^ δ) := by ring
      _ = ((1 + r) ^ δ + (1 - r) ^ δ) * (1 / 2) := by rw [hhalf]
      _ = ((1 + r) ^ δ + (1 - r) ^ δ) / 2 := by ring
  rw [hcomb]

/-- For `δ ∈ (0, 1)`, a Bloch state in the closed unit ball has zero quantum $\delta$-information
separation from `I / 2` if and only if it equals `I / 2`. -/
theorem quantumDeltaDiv_blochMatrix_eq_zero_iff {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {x y z : ℝ} (hball : x ^ 2 + y ^ 2 + z ^ 2 ≤ 1) :
    quantumDeltaDiv δ (blochMatrix x y z) maximallyMixedQubit = 0 ↔
      blochMatrix x y z = maximallyMixedQubit := by
  rw [quantumDeltaDiv_blochMatrix_maximallyMixedQubit hδ hball,
    qubitDeltaDiv_eq_zero_iff hδ ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr hball⟩,
    Real.sqrt_eq_zero (by positivity)]
  refine ⟨fun hsum0 ↦ ?_, fun heq ↦ ?_⟩
  · have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hz : z = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    rw [hx, hy, hz, blochMatrix_zero]
  · have hx : x = 0 := by
      rw [← re_trace_blochMatrix_mul_pauliX x y z, heq, ← blochMatrix_zero,
        re_trace_blochMatrix_mul_pauliX]
    have hy : y = 0 := by
      rw [← re_trace_blochMatrix_mul_pauliY x y z, heq, ← blochMatrix_zero,
        re_trace_blochMatrix_mul_pauliY]
    have hz : z = 0 := by
      rw [← re_trace_blochMatrix_mul_pauliZ x y z, heq, ← blochMatrix_zero,
        re_trace_blochMatrix_mul_pauliZ]
    rw [hx, hy, hz]; norm_num

/-- Under the non-degeneracy bound `1 / (ν * α) < (1 - 2^(δ - 1)) / (δ * (1 - δ))`, the droplet
cutoff strictly truncates the pure north-pole qubit state `|0⟩⟨0|`. -/
theorem one_sub_nu_alpha_quantumDeltaDiv_trueQubitMatrix_neg {δ ν α : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hν : 0 < ν) (hα : 0 < α)
    (hbound : 1 / (ν * α) < (1 - (2 : ℝ) ^ (δ - 1)) / (δ * (1 - δ))) :
    1 - ν * α * quantumDeltaDiv δ trueQubitMatrix maximallyMixedQubit < 0 := by
  have hval : quantumDeltaDiv δ trueQubitMatrix maximallyMixedQubit =
      (1 - (2 : ℝ) ^ (δ - 1)) / (δ * (1 - δ)) := by
    change quantumDeltaDiv δ (blochMatrix 0 0 1) maximallyMixedQubit = _
    rw [quantumDeltaDiv_blochMatrix_maximallyMixedQubit hδ (by norm_num)]
    have hsqrt : Real.sqrt ((0 : ℝ) ^ 2 + 0 ^ 2 + 1 ^ 2) = 1 := by norm_num
    rw [hsqrt, qubitDeltaDiv_one hδ.1.ne']
  rw [hval] at *
  have h1 : 1 < ((1 - (2 : ℝ) ^ (δ - 1)) / (δ * (1 - δ))) * (ν * α) :=
    (div_lt_iff₀ (mul_pos hν hα)).mp hbound
  linarith

/-- Any single-qubit density matrix `ρ` satisfying `0 ≤ 1 - ν * α * quantumDeltaDiv δ ρ (I / 2)`
under the non-degeneracy bound `1 / (ν * α) < (1 - 2^(δ - 1)) / (δ * (1 - δ))` lies strictly
inside the open Bloch ball and is therefore positive definite. -/
theorem posDef_of_one_sub_nu_alpha_quantumDeltaDiv_nonneg {δ ν α : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hν : 0 < ν) (hα : 0 < α)
    (hbound : 1 / (ν * α) < (1 - (2 : ℝ) ^ (δ - 1)) / (δ * (1 - δ)))
    {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : ρ.IsDensityMatrix)
    (hdrop : 0 ≤ 1 - ν * α * quantumDeltaDiv δ ρ maximallyMixedQubit) :
    ρ.PosDef := by
  obtain ⟨x, y, z, hball, rfl⟩ := (exists_blochCoords_of_isDensityMatrix ρ).mp hρ
  rw [posDef_blochMatrix_iff]
  set r : ℝ := Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)
  have hr_le : r ≤ 1 := Real.sqrt_le_one.mpr hball
  have hr_sq : r ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := Real.sq_sqrt (by positivity)
  have hr_lt : r < 1 := by
    refine lt_of_le_of_ne hr_le fun hr1 ↦ ?_
    have hdiv_le : qubitDeltaDiv δ r ≤ 1 / (ν * α) := by
      rw [← quantumDeltaDiv_blochMatrix_maximallyMixedQubit hδ hball, le_div_iff₀ (mul_pos hν hα)]
      linarith
    rw [hr1, qubitDeltaDiv_one hδ.1.ne'] at hdiv_le; linarith
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  nlinarith

end QuantumDeltaSeparation

/-! ### Section 3: Empirical Single-Qubit Tomography and Source Discrepancy Disproofs/Repairs -/

section EmpiricalTomographyAndErrata

private lemma blochMatrix_zero_zero (x y z : ℝ) :
    blochMatrix x y z 0 0 = (1 + (z : ℂ)) / 2 := by
  change QuantumInformation.blochState ![x, y, z] 0 0 = _
  simp only [QuantumInformation.blochState_def, QuantumInformation.blochMatrix_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul]; push_cast; ring

private lemma blochMatrix_zero_one (x y z : ℝ) :
    blochMatrix x y z 0 1 = ((x : ℂ) - (y : ℂ) * Complex.I) / 2 := by
  change QuantumInformation.blochState ![x, y, z] 0 1 = _
  simp only [QuantumInformation.blochState_def, QuantumInformation.blochMatrix_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Pi.smul_apply, smul_eq_mul]; push_cast; ring

private lemma blochMatrix_one_zero (x y z : ℝ) :
    blochMatrix x y z 1 0 = ((x : ℂ) + (y : ℂ) * Complex.I) / 2 := by
  change QuantumInformation.blochState ![x, y, z] 1 0 = _
  simp only [QuantumInformation.blochState_def, QuantumInformation.blochMatrix_apply,
    Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one,
    Pi.smul_apply, smul_eq_mul]; push_cast; ring

private lemma blochMatrix_one_one (x y z : ℝ) :
    blochMatrix x y z 1 1 = (1 - (z : ℂ)) / 2 := by
  change QuantumInformation.blochState ![x, y, z] 1 1 = _
  simp only [QuantumInformation.blochState_def, QuantumInformation.blochMatrix_apply,
    Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Pi.smul_apply, smul_eq_mul]; push_cast; ring

/-- The noisy linear-inversion matrix `mleQubitMatrix` lies outside the Bloch ball and is not
positive semidefinite. -/
theorem not_posSemidef_mleQubitMatrix : ¬ mleQubitMatrix.PosSemidef := by
  rw [mleQubitMatrix_def, posSemidef_blochMatrix_iff]; norm_num

/-- The noisy linear-inversion matrix `mleQubitMatrix` is not a valid quantum density matrix. -/
theorem not_isDensityMatrix_mleQubitMatrix : ¬ mleQubitMatrix.IsDensityMatrix := by
  rw [mleQubitMatrix_def, isDensityMatrix_blochMatrix_iff]; norm_num

@[simp] theorem boundedQubitMatrix_zero_zero : boundedQubitMatrix 0 0 = 696 / 1000 := by
  rw [boundedQubitMatrix_def, blochMatrix_zero_zero]; norm_num

@[simp] theorem boundedQubitMatrix_zero_one :
    boundedQubitMatrix 0 1 = -30 / 1000 - (127 / 1000) * Complex.I := by
  rw [boundedQubitMatrix_def, blochMatrix_zero_one]; push_cast; ring

@[simp] theorem boundedQubitMatrix_one_zero :
    boundedQubitMatrix 1 0 = -30 / 1000 + (127 / 1000) * Complex.I := by
  rw [boundedQubitMatrix_def, blochMatrix_one_zero]; push_cast; ring

@[simp] theorem boundedQubitMatrix_one_one : boundedQubitMatrix 1 1 = 304 / 1000 := by
  rw [boundedQubitMatrix_def, blochMatrix_one_one]; norm_num

/-- The bounded reconstruction `boundedQubitMatrix` lies strictly inside the open Bloch ball and
is positive definite. -/
theorem posDef_boundedQubitMatrix : boundedQubitMatrix.PosDef := by
  rw [boundedQubitMatrix_def, posDef_blochMatrix_iff]; norm_num

/-- The bounded reconstruction `boundedQubitMatrix` is a valid quantum density matrix. -/
theorem isDensityMatrix_boundedQubitMatrix : boundedQubitMatrix.IsDensityMatrix := by
  rw [boundedQubitMatrix_def, isDensityMatrix_blochMatrix_iff]; norm_num

/-- At `δ = 1 / 2`, `ν = 1 / 2`, and `α = 2`, the empirical bounded reconstruction
`boundedQubitMatrix` satisfies the nonnegativity condition `0 ≤ 1 - ν * α * I_δ(ρ || I / 2)`. -/
theorem one_sub_half_quantumDeltaDiv_boundedQubitMatrix_nonneg :
    0 ≤ 1 - (1 / 2 : ℝ) * 2 * quantumDeltaDiv (1 / 2) boundedQubitMatrix maximallyMixedQubit := by
  rw [boundedQubitMatrix_def,
    quantumDeltaDiv_blochMatrix_maximallyMixedQubit ⟨by norm_num, by norm_num⟩ (by norm_num),
    qubitDeltaDiv_def]
  set r : ℝ := Real.sqrt ((-60 / 1000 : ℝ) ^ 2 + (254 / 1000 : ℝ) ^ 2 + (392 / 1000 : ℝ) ^ 2)
  have hr_sq : r ^ 2 = 221780 / 1000000 := by
    rw [Real.sq_sqrt (by positivity)]; norm_num
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_lt : r < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have h1r : (1 + r) ^ (1 / 2 : ℝ) = Real.sqrt (1 + r) := (Real.sqrt_eq_rpow (1 + r)).symm
  have h2r : (1 - r) ^ (1 / 2 : ℝ) = Real.sqrt (1 - r) := (Real.sqrt_eq_rpow (1 - r)).symm
  rw [h1r, h2r]
  have hprod : Real.sqrt (1 + r) * Real.sqrt (1 - r) = Real.sqrt (778220 / 1000000) := by
    rw [← Real.sqrt_mul (by linarith)]; congr 1; nlinarith [hr_sq]
  have hsqrt_gt : (1 / 2 : ℝ) < Real.sqrt (778220 / 1000000) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsum_sq : (3 / 2 : ℝ) ^ 2 < (Real.sqrt (1 + r) + Real.sqrt (1 - r)) ^ 2 := by
    have hsq1 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + r by linarith)
    have hsq2 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - r by linarith)
    nlinarith [hprod, hsqrt_gt]
  have hsum_gt : (3 / 2 : ℝ) ≤ Real.sqrt (1 + r) + Real.sqrt (1 - r) := by
    nlinarith [Real.sqrt_nonneg (1 + r), Real.sqrt_nonneg (1 - r)]
  norm_num; linarith

/-- Unconditional non-degenerate joint witness for
`posDef_of_one_sub_nu_alpha_quantumDeltaDiv_nonneg` instantiated by `boundedQubitMatrix`. -/
theorem exists_quantum_droplet_posDef_witness :
    ∃ (δ ν α : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ),
      δ ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < ν ∧ 0 < α ∧
      1 / (ν * α) < (1 - (2 : ℝ) ^ (δ - 1)) / (δ * (1 - δ)) ∧
      ρ.IsDensityMatrix ∧ 0 ≤ 1 - ν * α * quantumDeltaDiv δ ρ maximallyMixedQubit ∧
      ρ ≠ maximallyMixedQubit ∧ ρ.PosDef := by
  refine ⟨1 / 2, 1 / 2, 2, boundedQubitMatrix, ⟨by norm_num, by norm_num⟩, by norm_num,
    by norm_num, ?_, isDensityMatrix_boundedQubitMatrix,
    one_sub_half_quantumDeltaDiv_boundedQubitMatrix_nonneg, ?_, posDef_boundedQubitMatrix⟩
  · have hexp : (2 : ℝ) ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt 2)⁻¹ := by
      have hsub : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
      rw [hsub, Real.rpow_neg zero_le_two (1 / 2), ← Real.sqrt_eq_rpow]
    have hsqrt2 : (4 / 3 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hinv : (Real.sqrt 2)⁻¹ < 3 / 4 := by
      have hlt := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 4 / 3) hsqrt2
      norm_num at hlt; exact hlt
    rw [hexp]; norm_num; linarith
  · intro heq
    have h00 := congrFun (congrFun heq 0) 0
    rw [boundedQubitMatrix_zero_zero, ← blochMatrix_zero, blochMatrix_zero_zero] at h00
    norm_num at h00

/-- The exact linear-inversion matrix `mleQubitMatrix` differs from the rounded matrix
`mleQubitRounded` displayed in Eq. (10). -/
theorem mleQubitMatrix_ne_mleQubitRounded : mleQubitMatrix ≠ mleQubitRounded := by
  intro heq
  have h11 := congrFun (congrFun heq 1) 1
  rw [mleQubitMatrix_def, blochMatrix_one_one, mleQubitRounded_apply] at h11
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at h11
  norm_num at h11

private lemma det_sub_smul_one_fin_two (M : Matrix (Fin 2) (Fin 2) ℂ) (μ : ℂ) :
    (M - μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det =
      (M 0 0 - μ) * (M 1 1 - μ) - M 0 1 * M 1 0 := by
  rw [Matrix.det_fin_two]; simp

private lemma not_hasEigenvalue_of_det_sub_ne_zero (M : Matrix (Fin 2) (Fin 2) ℂ) (μ : ℂ)
    (hdet : (M - μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det ≠ 0) :
    ¬ Module.End.HasEigenvalue M.toLin' μ := by
  intro hμ
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hmul : (M - μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ v = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.toLin'_apply,
      hv.apply_eq_smul, sub_self]
  exact hv.2 (Matrix.mulVec_injective_of_det_ne_zero hdet (hmul.trans (Matrix.mulVec_zero _).symm))

private lemma hasEigenvalue_blochMatrix_of_sq {x y z r : ℝ} (hx : x ≠ 0)
    (hr : r ^ 2 = x ^ 2 + y ^ 2 + z ^ 2) :
    Module.End.HasEigenvalue (blochMatrix x y z).toLin' (((1 + r) / 2 : ℝ) : ℂ) ∧
    Module.End.HasEigenvalue (blochMatrix x y z).toLin' (((1 - r) / 2 : ℝ) : ℂ) := by
  let vPos : Fin 2 → ℂ := fun i ↦
    if i = 0 then (x : ℂ) - (y : ℂ) * Complex.I else ((r - z : ℝ) : ℂ)
  have hvPos_ne : vPos ≠ 0 := fun h ↦ hx (by simpa [vPos] using congrArg Complex.re (congrFun h 0))
  let vNeg : Fin 2 → ℂ := fun i ↦
    if i = 0 then -((x : ℂ) - (y : ℂ) * Complex.I) else ((r + z : ℝ) : ℂ)
  have hvNeg_ne : vNeg ≠ 0 := fun h ↦ hx (by simpa [vNeg] using congrArg Complex.re (congrFun h 0))
  refine ⟨Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hvPos_ne⟩,
    Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hvNeg_ne⟩⟩
  · rw [Module.End.mem_eigenspace_iff]; ext i; fin_cases i
    · simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta,
        vPos, ↓reduceIte, one_ne_zero, Pi.smul_apply, smul_eq_mul]
      rw [blochMatrix_zero_zero, blochMatrix_zero_one]; push_cast; ring
    · simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.mk_one,
        vPos, one_ne_zero, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
      rw [blochMatrix_one_zero, blochMatrix_one_one]
      apply Complex.ext <;> simp <;> [nlinarith [hr]; ring]
  · rw [Module.End.mem_eigenspace_iff]; ext i; fin_cases i
    · simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta,
        vNeg, ↓reduceIte, one_ne_zero, Pi.smul_apply, smul_eq_mul]
      rw [blochMatrix_zero_zero, blochMatrix_zero_one]; push_cast; ring
    · simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.mk_one,
        vNeg, one_ne_zero, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
      rw [blochMatrix_one_zero, blochMatrix_one_one]
      apply Complex.ext <;> simp <;> [nlinarith [hr]; ring]

/-- Disproof and repair for the empirical MLE eigenvalue claim: `-380 / 1000` is not an eigenvalue
of either `mleQubitMatrix` or `mleQubitRounded`, whereas `-3805 / 10000` is the `(1, 1)` entry of
`mleQubitMatrix` and `(1 - Real.sqrt (3210211 / 1000000)) / 2 < 0` is its true negative
eigenvalue. -/
theorem not_isEigenvalue_neg_380_mleQubitMatrix :
    ¬ Module.End.HasEigenvalue mleQubitMatrix.toLin' (-380 / 1000 : ℂ) ∧
    ¬ Module.End.HasEigenvalue mleQubitRounded.toLin' (-380 / 1000 : ℂ) ∧
    mleQubitMatrix 1 1 = (-3805 / 10000 : ℂ) ∧
    Module.End.HasEigenvalue mleQubitMatrix.toLin'
      (((1 - Real.sqrt (3210211 / 1000000)) / 2 : ℝ) : ℂ) ∧
    (1 - Real.sqrt (3210211 / 1000000)) / 2 < 0 := by
  have hdet1 :
      (mleQubitMatrix - (-380 / 1000 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det ≠ 0 := by
    rw [det_sub_smul_one_fin_two]; intro hzero
    have hre := congrArg Complex.re hzero
    simp [mleQubitMatrix_def, blochMatrix_zero_zero, blochMatrix_zero_one,
      blochMatrix_one_zero, blochMatrix_one_one] at hre
    norm_num at hre
  have hdet2 :
      (mleQubitRounded - (-380 / 1000 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det ≠ 0 := by
    rw [det_sub_smul_one_fin_two]; intro hzero
    have hre := congrArg Complex.re hzero
    simp only [mleQubitRounded_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hre
    norm_num at hre
  have hdiag : mleQubitMatrix 1 1 = (-3805 / 10000 : ℂ) := by
    rw [mleQubitMatrix_def, blochMatrix_one_one]; norm_num
  set r : ℝ := Real.sqrt (3210211 / 1000000)
  have hr_sq : r ^ 2 = (-69 / 1000 : ℝ) ^ 2 + (323 / 1000 : ℝ) ^ 2 + (1761 / 1000 : ℝ) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hr_gt : 1 < r := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have heig : Module.End.HasEigenvalue mleQubitMatrix.toLin' (((1 - r) / 2 : ℝ) : ℂ) := by
    rw [mleQubitMatrix_def]
    exact (hasEigenvalue_blochMatrix_of_sq (by norm_num) hr_sq).2
  exact ⟨not_hasEigenvalue_of_det_sub_ne_zero mleQubitMatrix _ hdet1,
    not_hasEigenvalue_of_det_sub_ne_zero mleQubitRounded _ hdet2,
    hdiag, heig, by linarith⟩

/-- Disproof and repair for the bounded qubit reconstruction eigenvalue claim: neither `696 / 1000`
nor `304 / 1000` is an eigenvalue of `boundedQubitMatrix` (they are its `(0, 0)` and `(1, 1)`
diagonal entries), whereas its true eigenvalues are `(1 ± Real.sqrt (221780 / 1000000)) / 2`,
both strictly positive. -/
theorem not_isEigenvalue_boundedQubitMatrix :
    ¬ Module.End.HasEigenvalue boundedQubitMatrix.toLin' (696 / 1000 : ℂ) ∧
    ¬ Module.End.HasEigenvalue boundedQubitMatrix.toLin' (304 / 1000 : ℂ) ∧
    boundedQubitMatrix 0 0 = (696 / 1000 : ℂ) ∧
    boundedQubitMatrix 1 1 = (304 / 1000 : ℂ) ∧
    Module.End.HasEigenvalue boundedQubitMatrix.toLin'
      (((1 + Real.sqrt (221780 / 1000000)) / 2 : ℝ) : ℂ) ∧
    Module.End.HasEigenvalue boundedQubitMatrix.toLin'
      (((1 - Real.sqrt (221780 / 1000000)) / 2 : ℝ) : ℂ) ∧
    0 < (1 + Real.sqrt (221780 / 1000000)) / 2 ∧
    0 < (1 - Real.sqrt (221780 / 1000000)) / 2 := by
  have hdet_696 :
      (boundedQubitMatrix - (696 / 1000 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det ≠ 0 := by
    rw [det_sub_smul_one_fin_two]; intro hzero
    have hre := congrArg Complex.re hzero
    simp at hre; norm_num at hre
  have hdet_304 :
      (boundedQubitMatrix - (304 / 1000 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det ≠ 0 := by
    rw [det_sub_smul_one_fin_two]; intro hzero
    have hre := congrArg Complex.re hzero
    simp at hre; norm_num at hre
  set r : ℝ := Real.sqrt (221780 / 1000000)
  have hr_sq : r ^ 2 = (-60 / 1000 : ℝ) ^ 2 + (254 / 1000 : ℝ) ^ 2 + (392 / 1000 : ℝ) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_lt : r < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have heig :
      Module.End.HasEigenvalue boundedQubitMatrix.toLin' (((1 + r) / 2 : ℝ) : ℂ) ∧
      Module.End.HasEigenvalue boundedQubitMatrix.toLin' (((1 - r) / 2 : ℝ) : ℂ) := by
    rw [boundedQubitMatrix_def]
    exact hasEigenvalue_blochMatrix_of_sq (by norm_num) hr_sq
  exact ⟨not_hasEigenvalue_of_det_sub_ne_zero boundedQubitMatrix _ hdet_696,
    not_hasEigenvalue_of_det_sub_ne_zero boundedQubitMatrix _ hdet_304,
    boundedQubitMatrix_zero_zero, boundedQubitMatrix_one_one,
    heig.1, heig.2, by linarith, by linarith⟩

end EmpiricalTomographyAndErrata

end Papers.arxiv_2603_13613
