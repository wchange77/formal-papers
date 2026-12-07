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

public import Papers.arxiv_2307_00078.NearFieldWitnessSetup

/-!
# Near-Field Cross-Agent 3D and Joint 6D Identifiability Witnesses

Formalizes full-rank 3D and cross-agent joint 6D near-field estimability without beamforming
($\mathbf{F} = \mathbf{I}_3$, `arXiv:2307.00078v1`, Section II-B Case II & Scenario ii and
Section IV Table 1, line 699), together with dual-role $T = 6$ time-division precoding witnesses
(`nfDualF`, Section II-B Scenario iii), on the separated-centroid witness geometry in
`NearFieldWitnessSetup`:

- **Primal $\mathbf{F} = \mathbf{I}_3$ ($T = 1$, no beamforming)**: Case II ($[\mathbf{p}_U,
  \mathbf{\Phi}_B]$), its source-position negation ($[\mathbf{p}_B, \mathbf{\Phi}_B]$), and 3D
  sub-blocks $\mathbf{\Phi}_B$, $\mathbf{p}_U$, $\mathbf{p}_B$.
- **Dual-role time-division (`nfDualF`, $T = 6$)**: Case III ($[\mathbf{p}_B, \mathbf{\Phi}_U]$)
  and 3D sub-blocks $\mathbf{p}_B$, $\mathbf{\Phi}_U$ via reciprocity.

## Main declarations

- `Papers.arxiv_2307_00078.nearField_joint_destPos_sourceOrientation_efim_posDef_witness`:
  joint 6D estimability ($\mathrm{rank} = 6$) of $[\mathbf{p}_U, \mathbf{\Phi}_B]$ without
  beamforming ($\mathbf{F} = \mathbf{I}_3$).
- `Papers.arxiv_2307_00078.nearField_sourceOrientation_efim_posDef_witness`,
  `Papers.arxiv_2307_00078.nearField_destPos_efim_posDef_witness`,
  `Papers.arxiv_2307_00078.nearField_sourcePos_efim_posDef_witness`: 3D estimability
  ($\mathrm{rank} = 3$) of $\mathbf{\Phi}_B$, $\mathbf{p}_U$, and $\mathbf{p}_B$ without
  beamforming ($\mathbf{F} = \mathbf{I}_3$).
- `Papers.arxiv_2307_00078.nearField_joint_sourcePos_destOrientation_dual_witness`,
  `Papers.arxiv_2307_00078.nearField_sourcePos_dual_witness`,
  `Papers.arxiv_2307_00078.nearField_destOrientation_dual_witness`: dual-role $T = 6$
  time-division precoding witnesses (`nfDualF`) for Case III, $\mathbf{p}_B$, and
  $\mathbf{\Phi}_U$.

## Source correspondence

- `main.tex` Section II-B (`lines 519–524`, Cases II–III and
  Scenarios ii–iii) and Section IV (`Table 1`, `lines 675–698`, and `line 699`).
-/

public section

noncomputable section

namespace Papers.arxiv_2307_00078

open Complex Real Matrix

/-! ### 1. Cross-Agent 6D and 3D Identifiability Witnesses (Identity Precoding & Dual Role) -/

private abbrev nfDμPU : Fin 3 → Fin 1 → Fin 6 → ℂ :=
  nearFieldDerivDestPos (1 : ℂ) 1 4 nfWitnessPB 0 nfWitnessSB nfWitnessPU 0 nfWitnessSU
    nfWitnessF nfWitnessX

private abbrev nfDμΦB : Fin 3 → Fin 1 → Fin 6 → ℂ :=
  nearFieldDerivSourceEuler (1 : ℂ) 1 4 nfWitnessPB 0 nfWitnessSB nfWitnessPU 0 nfWitnessSU
    nfWitnessF nfWitnessX

private def nfRawPB : Fin 3 → ℝ := 0

private def nfRawPU : Fin 3 → ℝ := ![0, 0, 4]

private def nfRawSB : Fin 3 → Fin 3 → ℝ
  | 0 => ![0, 0, 0]
  | 1 => ![0, 3, 0]
  | 2 => ![0, 0, 4]

private def nfRawSU : Fin 6 → Fin 3 → ℝ
  | 0 => ![0, 3, 0]
  | 1 => ![0, 0, -8]
  | 2 => ![4, 0, -4]
  | 3 => ![3, 0, -4]
  | 4 => ![0, -3, -4]
  | 5 => ![4, 3, -4]

private def nfRawX : Fin 1 → Fin 3 → ℂ := fun _ _ ↦ 1

private abbrev nfRawDμPU : Fin 3 → Fin 1 → Fin 6 → ℂ :=
  nearFieldDerivDestPos (1 : ℂ) 1 4 nfRawPB 0 nfRawSB nfRawPU 0 nfRawSU nfWitnessF nfRawX

private abbrev nfRawDμΦB : Fin 3 → Fin 1 → Fin 6 → ℂ :=
  nearFieldDerivSourceEuler (1 : ℂ) 1 4 nfRawPB 0 nfRawSB nfRawPU 0 nfRawSU nfWitnessF nfRawX

private abbrev nfRawBeta : Fin 2 → Fin 1 → Fin 6 → ℂ := fun b ↦
  if b = 0 then
    nearFieldDerivBetaRe 1 4 nfRawPB 0 nfRawSB nfRawPU 0 nfRawSU nfWitnessF nfRawX
  else
    nearFieldDerivBetaIm 1 4 nfRawPB 0 nfRawSB nfRawPU 0 nfRawSU nfWitnessF nfRawX

private lemma nfRaw_global_coords :
    (globalCoord nfRawPB 0 (nfRawSB 0) = ![0, 0, 0] ∧
     globalCoord nfRawPB 0 (nfRawSB 1) = ![0, 3, 0] ∧
     globalCoord nfRawPB 0 (nfRawSB 2) = ![0, 0, 4]) ∧
    (globalCoord nfRawPU 0 (nfRawSU 0) = ![0, 3, 4] ∧
     globalCoord nfRawPU 0 (nfRawSU 1) = ![0, 0, -4] ∧
     globalCoord nfRawPU 0 (nfRawSU 2) = ![4, 0, 0] ∧
     globalCoord nfRawPU 0 (nfRawSU 3) = ![3, 0, 0] ∧
     globalCoord nfRawPU 0 (nfRawSU 4) = ![0, -3, 0] ∧
     globalCoord nfRawPU 0 (nfRawSU 5) = ![4, 3, 0]) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals
    ext i
    fin_cases i <;>
      simp [globalCoord_def, localCoord_def, orientationMatrix_zero, nfRawPB, nfRawPU,
        nfRawSB, nfRawSU, show (4 : ℝ) + -8 = -4 by norm_num]

private lemma nfRaw_dists :
    (nearFieldDist nfRawPB 0 (nfRawSB 0) nfRawPU 0 (nfRawSU 0) = 5 ∧
     nearFieldDist nfRawPB 0 (nfRawSB 1) nfRawPU 0 (nfRawSU 0) = 4 ∧
     nearFieldDist nfRawPB 0 (nfRawSB 2) nfRawPU 0 (nfRawSU 0) = 3) ∧
    (nearFieldDist nfRawPB 0 (nfRawSB 0) nfRawPU 0 (nfRawSU 1) = 4 ∧
     nearFieldDist nfRawPB 0 (nfRawSB 1) nfRawPU 0 (nfRawSU 1) = 5 ∧
     nearFieldDist nfRawPB 0 (nfRawSB 2) nfRawPU 0 (nfRawSU 1) = 8) ∧
    (nearFieldDist nfRawPB 0 (nfRawSB 0) nfRawPU 0 (nfRawSU 2) = 4 ∧
     nearFieldDist nfRawPB 0 (nfRawSB 1) nfRawPU 0 (nfRawSU 2) = 5 ∧
     nearFieldDist nfRawPB 0 (nfRawSB 2) nfRawPU 0 (nfRawSU 2) = 4 * Real.sqrt 2) ∧
    (nearFieldDist nfRawPB 0 (nfRawSB 0) nfRawPU 0 (nfRawSU 3) = 3 ∧
     nearFieldDist nfRawPB 0 (nfRawSB 1) nfRawPU 0 (nfRawSU 3) = 3 * Real.sqrt 2 ∧
     nearFieldDist nfRawPB 0 (nfRawSB 2) nfRawPU 0 (nfRawSU 3) = 5) ∧
    (nearFieldDist nfRawPB 0 (nfRawSB 0) nfRawPU 0 (nfRawSU 4) = 3 ∧
     nearFieldDist nfRawPB 0 (nfRawSB 1) nfRawPU 0 (nfRawSU 4) = 6 ∧
     nearFieldDist nfRawPB 0 (nfRawSB 2) nfRawPU 0 (nfRawSU 4) = 5) ∧
    (nearFieldDist nfRawPB 0 (nfRawSB 0) nfRawPU 0 (nfRawSU 5) = 5 ∧
     nearFieldDist nfRawPB 0 (nfRawSB 1) nfRawPU 0 (nfRawSU 5) = 4 ∧
     nearFieldDist nfRawPB 0 (nfRawSB 2) nfRawPU 0 (nfRawSU 5) = Real.sqrt 41) := by
  have h1 := nfRaw_global_coords
  have h2 := nfWitness_global_coords
  have hd := nfWitness_dists
  simp only [nearFieldDist_def, h1, h2] at hd ⊢
  exact hd

private lemma nfRaw_orient_cols :
    (orientationMatrixDeriv 0 0 *ᵥ nfRawSB 0 = ![0, 0, 0] ∧
     orientationMatrixDeriv 0 0 *ᵥ nfRawSB 1 = ![-3, 0, 0] ∧
     orientationMatrixDeriv 0 0 *ᵥ nfRawSB 2 = ![0, 0, 0]) ∧
    (orientationMatrixDeriv 0 1 *ᵥ nfRawSB 0 = ![0, 0, 0] ∧
     orientationMatrixDeriv 0 1 *ᵥ nfRawSB 1 = ![0, 0, 0] ∧
     orientationMatrixDeriv 0 1 *ᵥ nfRawSB 2 = ![4, 0, 0]) ∧
    (orientationMatrixDeriv 0 2 *ᵥ nfRawSB 0 = ![0, 0, 0] ∧
     orientationMatrixDeriv 0 2 *ᵥ nfRawSB 1 = ![0, 0, 3] ∧
     orientationMatrixDeriv 0 2 *ᵥ nfRawSB 2 = ![0, -4, 0]) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  all_goals
    ext i
    fin_cases i <;>
      simp [orientationMatrixDeriv_def, TauCeti.crossProductMatrix_apply, nfRawSB,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma nfRaw_cross8x8_posDef :
    (gaussianFIM 2 (Sum.elim (Sum.elim nfRawDμPU nfRawDμΦB) nfRawBeta)).PosDef := by
  set dμpU := nfRawDμPU
  set dμΦB := nfRawDμΦB
  set dμAll : (Fin 3 ⊕ Fin 3) ⊕ Fin 2 → Fin 1 → Fin 6 → ℂ :=
    Sum.elim (Sum.elim dμpU dμΦB) nfRawBeta
  have hc := nfRaw_global_coords
  have hd := nfRaw_dists
  have hcol := nfRaw_orient_cols
  obtain ⟨hexp8, hexp6, hexp5, hexp4, hexp3, hexp_2pi⟩ := nfWitness_exp_helpers
  refine gaussianFIM_posDef_of_inj (by norm_num) dμAll fun z hz ↦ ?_
  have hu0 := hz 0 0
  have hu1 := hz 0 1
  have hu2 := hz 0 2
  have hu3 := hz 0 3
  have hu4 := hz 0 4
  have hu5 := hz 0 5
  simp only [Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_two, Fin.isValue, dμAll,
    Sum.elim_inl, Sum.elim_inr, nfRawBeta, ↓reduceIte, one_ne_zero]
    at hu0 hu1 hu2 hu3 hu4 hu5
  set e2 : ℂ := Complex.exp (((-2 * Real.pi * Real.sqrt 2 : ℝ) : ℂ) * Complex.I)
  set e3 : ℂ := Complex.exp (((-3 * Real.pi * Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I)
  set e5 : ℂ := Complex.exp (((-Real.pi * Real.sqrt 41 / 2 : ℝ) : ℂ) * Complex.I)
  have harg2 : Complex.exp (-(Complex.I * (2 * Real.pi * Real.sqrt 2))) = e2 := by
    dsimp only [e2]; congr 1; push_cast; ring
  have harg3 : Complex.exp (-(Complex.I * (2 * Real.pi * (3 * Real.sqrt 2 / 4)))) = e3 := by
    dsimp only [e3]; congr 1; push_cast; ring
  have harg5 : Complex.exp (-(Complex.I * (2 * Real.pi * (Real.sqrt 41 / 4)))) = e5 := by
    dsimp only [e5]; congr 1; push_cast; ring
  have hval0 :
      dμpU 0 0 0 = 0 ∧
      dμpU 1 0 0 = ((Real.pi / 5 : ℝ) : ℂ) ∧
      dμpU 2 0 0 = -((2 * Real.pi / 5 : ℝ) : ℂ) - Complex.I * ((Real.pi / 2 : ℝ) : ℂ) ∧
      dμΦB 0 0 0 = 0 ∧
      dμΦB 1 0 0 = 0 ∧
      dμΦB 2 0 0 = ((2 * Real.pi : ℝ) : ℂ) + Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ) ∧
      nearFieldDerivBetaRe 1 4 nfRawPB 0 nfRawSB nfRawPU 0 nfRawSU
        nfWitnessF nfRawX 0 0 = 1 ∧
      nearFieldDerivBetaIm 1 4 nfRawPB 0 nfRawSB nfRawPU 0 nfRawSU
        nfWitnessF nfRawX 0 0 = Complex.I := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [dμpU, nfRawDμPU, nearFieldDerivDestPos_apply, nearFieldDelay_def, Fin.sum_univ_three,
        nfWitnessF_apply, nfRawX, hc, hd.1]
    · simp [dμpU, nfRawDμPU, nearFieldDerivDestPos_apply, nearFieldDelay_def, Fin.sum_univ_three,
        nfWitnessF_apply, nfRawX, hc, hd.1, hexp5, hexp3]
      ring_nf; rw [Complex.I_sq]; ring
    · simp [dμpU, nfRawDμPU, nearFieldDerivDestPos_apply, nearFieldDelay_def, Fin.sum_univ_three,
        nfWitnessF_apply, nfRawX, hc, hd.1, hexp5, hexp_2pi]
      ring_nf; rw [Complex.I_sq]; ring
    · simp [dμΦB, nfRawDμΦB, nearFieldDerivSourceEuler_apply, nearFieldDelay_def,
        Fin.sum_univ_three, nfWitnessF_apply, nfRawX, hc, hcol.1, hd.1]
    · simp [dμΦB, nfRawDμΦB, nearFieldDerivSourceEuler_apply, nearFieldDelay_def,
        Fin.sum_univ_three, nfWitnessF_apply, nfRawX, hc, hcol.2.1, hd.1]
    · simp [dμΦB, nfRawDμΦB, nearFieldDerivSourceEuler_apply, nearFieldDelay_def,
        Fin.sum_univ_three, nfWitnessF_apply, nfRawX, hc, hcol.2.2, hd.1, hexp3, hexp_2pi]
      ring_nf; rw [Complex.I_sq]; ring
    · simp [nearFieldDerivBetaRe_apply, nearFieldDelay_def, Fin.sum_univ_three,
        nfWitnessF_apply, nfRawX, hd.1, hexp5, hexp3, hexp_2pi]
    · simp only [nearFieldDerivBetaIm_apply]
      simp [nearFieldDerivBetaRe_apply, nearFieldDelay_def, Fin.sum_univ_three,
        nfWitnessF_apply, nfRawX, hd.1, hexp5, hexp3, hexp_2pi]
  have hval1 :
      dμpU 0 0 1 = 0 ∧
      dμpU 1 0 1 = ((3 * Real.pi / 10 : ℝ) : ℂ) ∧
      dμpU 2 0 1 = ((2 * Real.pi / 5 : ℝ) : ℂ) + Complex.I * (Real.pi : ℂ) ∧
      dμΦB 0 0 1 = 0 ∧
      dμΦB 1 0 1 = 0 ∧
      dμΦB 2 0 1 = -((6 * Real.pi / 5 : ℝ) : ℂ) ∧
      nearFieldDerivBetaRe 1 4 nfRawPB 0 nfRawSB nfRawPU 0 nfRawSU
        nfWitnessF nfRawX 0 1 = 2 - Complex.I ∧
      nearFieldDerivBetaIm 1 4 nfRawPB 0 nfRawSB nfRawPU 0 nfRawSU
        nfWitnessF nfRawX 0 1 = 1 + 2 * Complex.I := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [dμpU, nfRawDμPU, nearFieldDerivDestPos_apply, nearFieldDelay_def, Fin.sum_univ_three,
        nfWitnessF_apply, nfRawX, hc, hd.2.1]
    · simp [dμpU, nfRawDμPU, nearFieldDerivDestPos_apply, nearFieldDelay_def, Fin.sum_univ_three,
        nfWitnessF_apply, nfRawX, hc, hd.2.1, hexp5]
      ring_nf; rw [Complex.I_sq]; ring
    · simp [dμpU, nfRawDμPU, nearFieldDerivDestPos_apply, nearFieldDelay_def, Fin.sum_univ_three,
        nfWitnessF_apply, nfRawX, hc, hd.2.1, hexp5, hexp8, hexp_2pi]
      ring_nf; rw [Complex.I_sq]; ring
    · simp [dμΦB, nfRawDμΦB, nearFieldDerivSourceEuler_apply, nearFieldDelay_def,
        Fin.sum_univ_three, nfWitnessF_apply, nfRawX, hc, hcol.1, hd.2.1]
    · simp [dμΦB, nfRawDμΦB, nearFieldDerivSourceEuler_apply, nearFieldDelay_def,
        Fin.sum_univ_three, nfWitnessF_apply, nfRawX, hc, hcol.2.1, hd.2.1]
    · simp [dμΦB, nfRawDμΦB, nearFieldDerivSourceEuler_apply, nearFieldDelay_def,
        Fin.sum_univ_three, nfWitnessF_apply, nfRawX, hc, hcol.2.2, hd.2.1, hexp5]
      ring_nf; rw [Complex.I_sq]; ring
    · simp [nearFieldDerivBetaRe_apply, nearFieldDelay_def, Fin.sum_univ_three,
        nfWitnessF_apply, nfRawX, hd.2.1, hexp5, hexp8, hexp_2pi]
      ring
    · simp only [nearFieldDerivBetaIm_apply]
      simp [nearFieldDerivBetaRe_apply, nearFieldDelay_def, Fin.sum_univ_three,
        nfWitnessF_apply, nfRawX, hd.2.1, hexp5, hexp8, hexp_2pi]
      ring_nf; rw [Complex.I_sq]; ring
  have hval4 :
      dμpU 0 0 4 = 0 ∧
      dμpU 1 0 4 = -((Real.pi / 5 : ℝ) : ℂ) - Complex.I * ((Real.pi / 2 : ℝ) : ℂ) ∧
      dμpU 2 0 4 = ((2 * Real.pi / 5 : ℝ) : ℂ) ∧
      dμΦB 0 0 4 = 0 ∧
      dμΦB 1 0 4 = 0 ∧
      dμΦB 2 0 4 = ((6 * Real.pi / 5 : ℝ) : ℂ) ∧
      nearFieldDerivBetaRe 1 4 nfRawPB 0 nfRawSB nfRawPU 0 nfRawSU
        nfWitnessF nfRawX 0 4 = -1 ∧
      nearFieldDerivBetaIm 1 4 nfRawPB 0 nfRawSB nfRawPU 0 nfRawSU
        nfWitnessF nfRawX 0 4 = -Complex.I := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [dμpU, nfRawDμPU, nearFieldDerivDestPos_apply, nearFieldDelay_def, Fin.sum_univ_three,
        nfWitnessF_apply, nfRawX, hc, hd.2.2.2.2.1]
    · simp [dμpU, nfRawDμPU, nearFieldDerivDestPos_apply, nearFieldDelay_def, Fin.sum_univ_three,
        nfWitnessF_apply, nfRawX, hc, hd.2.2.2.2.1, hexp3, hexp6, hexp5]
      ring_nf; rw [Complex.I_sq]; ring
    · simp [dμpU, nfRawDμPU, nearFieldDerivDestPos_apply, nearFieldDelay_def, Fin.sum_univ_three,
        nfWitnessF_apply, nfRawX, hc, hd.2.2.2.2.1, hexp5]
      ring_nf; rw [Complex.I_sq]; ring
    · simp [dμΦB, nfRawDμΦB, nearFieldDerivSourceEuler_apply, nearFieldDelay_def,
        Fin.sum_univ_three, nfWitnessF_apply, nfRawX, hc, hcol.1, hd.2.2.2.2.1]
    · simp [dμΦB, nfRawDμΦB, nearFieldDerivSourceEuler_apply, nearFieldDelay_def,
        Fin.sum_univ_three, nfWitnessF_apply, nfRawX, hc, hcol.2.1, hd.2.2.2.2.1]
    · simp [dμΦB, nfRawDμΦB, nearFieldDerivSourceEuler_apply, nearFieldDelay_def,
        Fin.sum_univ_three, nfWitnessF_apply, nfRawX, hc, hcol.2.2, hd.2.2.2.2.1, hexp5]
      ring_nf; rw [Complex.I_sq]; ring
    · simp [nearFieldDerivBetaRe_apply, nearFieldDelay_def, Fin.sum_univ_three,
        nfWitnessF_apply, nfRawX, hd.2.2.2.2.1, hexp3, hexp6, hexp5]
    · simp only [nearFieldDerivBetaIm_apply]
      simp [nearFieldDerivBetaRe_apply, nearFieldDelay_def, Fin.sum_univ_three,
        nfWitnessF_apply, nfRawX, hd.2.2.2.2.1, hexp3, hexp6, hexp5]
  rw [hval0.1, hval0.2.1, hval0.2.2.1, hval0.2.2.2.1, hval0.2.2.2.2.1, hval0.2.2.2.2.2.1,
    hval0.2.2.2.2.2.2.1, hval0.2.2.2.2.2.2.2] at hu0
  rw [hval1.1, hval1.2.1, hval1.2.2.1, hval1.2.2.2.1, hval1.2.2.2.2.1, hval1.2.2.2.2.2.1,
    hval1.2.2.2.2.2.2.1, hval1.2.2.2.2.2.2.2] at hu1
  rw [hval4.1, hval4.2.1, hval4.2.2.1, hval4.2.2.2.1, hval4.2.2.2.2.1, hval4.2.2.2.2.2.1,
    hval4.2.2.2.2.2.2.1, hval4.2.2.2.2.2.2.2] at hu4
  have hu0_re := congrArg Complex.re hu0
  have hu0_im := congrArg Complex.im hu0
  have hu1_re := congrArg Complex.re hu1
  have hu1_im := congrArg Complex.im hu1
  have hu4_re := congrArg Complex.re hu4
  have hu4_im := congrArg Complex.im hu4
  simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.one_re, zero_mul,
    mul_zero, add_zero, zero_add, sub_zero, neg_zero, mul_one] at hu0_re hu1_re hu4_re
  simp only [Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_im, Complex.I_re, Complex.zero_im, zero_mul,
    mul_zero, add_zero, zero_add, neg_zero, mul_one] at hu0_im hu1_im hu4_im
  norm_num at hu0_re hu0_im hu1_re hu1_im hu4_re hu4_im
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hz_Φ2 : z (Sum.inl (Sum.inr 2)) = 0 := by
    have h1 : Real.pi * z (Sum.inl (Sum.inr 2)) = 0 := by linarith
    exact (mul_eq_zero.mp h1).resolve_left hpi.ne'
  rw [hz_Φ2] at hu0_re hu0_im hu1_re hu4_re
  simp only [zero_mul, neg_zero, add_zero] at hu0_re hu0_im hu1_re hu4_re
  have hz_p1 : z (Sum.inl (Sum.inl 1)) = 0 := by
    have h1 : Real.pi * z (Sum.inl (Sum.inl 1)) = 0 := by linarith
    exact (mul_eq_zero.mp h1).resolve_left hpi.ne'
  have hz_p2 : z (Sum.inl (Sum.inl 2)) = 0 := by
    have h1 : Real.pi * z (Sum.inl (Sum.inl 2)) = 0 := by linarith
    exact (mul_eq_zero.mp h1).resolve_left hpi.ne'
  have hz_r : z (Sum.inr 0) = 0 := by linarith
  have hz_i : z (Sum.inr 1) = 0 := by linarith
  rw [hz_p1, hz_p2, hz_Φ2, hz_r, hz_i] at hu2 hu3 hu5
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at hu2 hu3 hu5
  have he2_ns : Complex.normSq e2 = 1 := by
    dsimp only [e2]
    rw [Complex.normSq_apply, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      ← sq, ← sq, Real.cos_sq_add_sin_sq]
  have he3_ns : Complex.normSq e3 = 1 := by
    dsimp only [e3]
    rw [Complex.normSq_apply, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      ← sq, ← sq, Real.cos_sq_add_sin_sq]
  have he5_ns : Complex.normSq e5 = 1 := by
    dsimp only [e5]
    rw [Complex.normSq_apply, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      ← sq, ← sq, Real.cos_sq_add_sin_sq]
  have hsqrt2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsqrt41 : Real.sqrt 41 * Real.sqrt 41 = 41 := Real.mul_self_sqrt (by norm_num)
  have hs2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hs41_ne : Real.sqrt 41 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hs2C : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs2_ne
  have hs41C : (Real.sqrt 41 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs41_ne
  have hval2 :
      dμpU 0 0 2 =
        -((2 * Real.pi / 5 : ℝ) : ℂ) - Complex.I * ((Real.pi / 2 : ℝ) : ℂ) -
          Complex.I * ((Real.pi / (2 * Real.sqrt 2) : ℝ) : ℂ) * e2 ∧
      dμΦB 0 0 2 = -((6 * Real.pi / 5 : ℝ) : ℂ) ∧
      dμΦB 1 0 2 = Complex.I * ((2 * Real.pi / Real.sqrt 2 : ℝ) : ℂ) * e2 := by
    refine ⟨?_, ?_, ?_⟩
    · simp [dμpU, nfRawDμPU, nearFieldDerivDestPos_apply, nearFieldDelay_def, Fin.sum_univ_three,
        nfWitnessF_apply, nfRawX, hc, hd.2.2.1, hexp5, harg2, hexp_2pi]
      field_simp [hs2C]
      ring_nf
      rw [Complex.I_sq]
      ring
    · simp [dμΦB, nfRawDμΦB, nearFieldDerivSourceEuler_apply, nearFieldDelay_def,
        Fin.sum_univ_three, nfWitnessF_apply, nfRawX, hc, hcol.1, hd.2.2.1, hexp5]
      ring_nf; rw [Complex.I_sq]; ring
    · simp [dμΦB, nfRawDμΦB, nearFieldDerivSourceEuler_apply, nearFieldDelay_def,
        Fin.sum_univ_three, nfWitnessF_apply, nfRawX, hc, hcol.2.1, hd.2.2.1, harg2]
      field_simp [hs2C]
  have hval3 :
      dμpU 0 0 3 =
        ((Real.pi / 5 : ℝ) : ℂ) - Complex.I * ((Real.pi / (2 * Real.sqrt 2) : ℝ) : ℂ) * e3 ∧
      dμΦB 0 0 3 = -Complex.I * ((3 * Real.pi / (2 * Real.sqrt 2) : ℝ) : ℂ) * e3 ∧
      dμΦB 1 0 3 = ((6 * Real.pi / 5 : ℝ) : ℂ) := by
    refine ⟨?_, ?_, ?_⟩
    · simp [dμpU, nfRawDμPU, nearFieldDerivDestPos_apply, nearFieldDelay_def, Fin.sum_univ_three,
        nfWitnessF_apply, nfRawX, hc, hd.2.2.2.1, hexp3, hexp5, harg3]
      field_simp [hs2C]
      ring_nf; rw [Complex.I_sq]; ring
    · simp [dμΦB, nfRawDμΦB, nearFieldDerivSourceEuler_apply, nearFieldDelay_def,
        Fin.sum_univ_three, nfWitnessF_apply, nfRawX, hc, hcol.1, hd.2.2.2.1, harg3]
      field_simp [hs2C]
      ring
    · simp [dμΦB, nfRawDμΦB, nearFieldDerivSourceEuler_apply, nearFieldDelay_def,
        Fin.sum_univ_three, nfWitnessF_apply, nfRawX, hc, hcol.2.1, hd.2.2.2.1, hexp5]
      ring_nf; rw [Complex.I_sq]; ring
  have hval5 :
      dμpU 0 0 5 =
        -((2 * Real.pi / 5 : ℝ) : ℂ) - Complex.I * ((Real.pi / 2 : ℝ) : ℂ) -
          Complex.I * ((2 * Real.pi / Real.sqrt 41 : ℝ) : ℂ) * e5 ∧
      dμΦB 0 0 5 = -Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ) ∧
      dμΦB 1 0 5 = Complex.I * ((8 * Real.pi / Real.sqrt 41 : ℝ) : ℂ) * e5 := by
    refine ⟨?_, ?_, ?_⟩
    · simp [dμpU, nfRawDμPU, nearFieldDerivDestPos_apply, nearFieldDelay_def, Fin.sum_univ_three,
        nfWitnessF_apply, nfRawX, hc, hd.2.2.2.2.2, hexp5, harg5, hexp_2pi]
      field_simp [hs41C]
      ring_nf; rw [Complex.I_sq]; ring
    · simp [dμΦB, nfRawDμΦB, nearFieldDerivSourceEuler_apply, nearFieldDelay_def,
        Fin.sum_univ_three, nfWitnessF_apply, nfRawX, hc, hcol.1, hd.2.2.2.2.2, hexp_2pi]
      ring
    · simp [dμΦB, nfRawDμΦB, nearFieldDerivSourceEuler_apply, nearFieldDelay_def,
        Fin.sum_univ_three, nfWitnessF_apply, nfRawX, hc, hcol.2.1, hd.2.2.2.2.2, harg5]
      field_simp [hs41C]
      ring
  rw [hval2.1, hval2.2.1, hval2.2.2] at hu2
  rw [hval3.1, hval3.2.1, hval3.2.2] at hu3
  rw [hval5.1, hval5.2.1, hval5.2.2] at hu5
  set xp0 : ℝ := z (Sum.inl (Sum.inl 0))
  set xΦ0 : ℝ := z (Sum.inl (Sum.inr 0))
  set xΦ1 : ℝ := z (Sum.inl (Sum.inr 1))
  have hns2 : Complex.normSq
      (Complex.I * e2 * ((((4 * xΦ1 - xp0) * Real.pi / (2 * Real.sqrt 2) : ℝ) : ℂ))) =
      Complex.normSq
        ((((2 * xp0 + 6 * xΦ0) * Real.pi / 5 : ℝ) : ℂ) +
          Complex.I * ((xp0 * Real.pi / 2 : ℝ) : ℂ)) := by
    congr 1
    have hcoeff : ((2 * Real.pi / Real.sqrt 2 : ℝ) : ℂ) =
        4 * ((Real.pi / (2 * Real.sqrt 2) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcoeff] at hu2
    push_cast at *
    linear_combination hu2
  have hns3 : Complex.normSq
      (Complex.I * e3 * ((((xp0 + 3 * xΦ0) * Real.pi / (2 * Real.sqrt 2) : ℝ) : ℂ))) =
      Complex.normSq ((((xp0 + 6 * xΦ1) * Real.pi / 5 : ℝ) : ℂ)) := by
    congr 1
    have hcoeff : ((3 * Real.pi / (2 * Real.sqrt 2) : ℝ) : ℂ) =
        3 * ((Real.pi / (2 * Real.sqrt 2) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcoeff] at hu3
    push_cast at *
    linear_combination -hu3
  have hns5 : Complex.normSq
      (Complex.I * e5 * ((((4 * xΦ1 - xp0) * (2 * Real.pi) / Real.sqrt 41 : ℝ) : ℂ))) =
      Complex.normSq
        (((2 * xp0 * Real.pi / 5 : ℝ) : ℂ) +
          Complex.I * (((xp0 + 3 * xΦ0) * Real.pi / 2 : ℝ) : ℂ)) := by
    congr 1
    have hcoeff : ((8 * Real.pi / Real.sqrt 41 : ℝ) : ℂ) =
        4 * ((2 * Real.pi / Real.sqrt 41 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcoeff] at hu5
    push_cast at *
    linear_combination hu5
  have hre_im_ns : ∀ a b : ℝ, Complex.normSq ((a : ℂ) + Complex.I * (b : ℂ)) = a ^ 2 + b ^ 2 := by
    intro a b
    simp [Complex.normSq_apply, sq]
  simp only [Complex.normSq_mul, Complex.normSq_I, he2_ns, he3_ns, he5_ns, one_mul,
    Complex.normSq_ofReal, hre_im_ns] at hns2 hns3 hns5
  have hsqrt8 : (2 * Real.sqrt 2) * (2 * Real.sqrt 2) = 8 := by linear_combination 4 * hsqrt2
  have hpi_sq : (0 : ℝ) < Real.pi ^ 2 := sq_pos_of_pos hpi
  have hA : Real.pi ^ 2 * ((1 / 8 : ℝ) * (4 * xΦ1 - xp0) ^ 2 -
      ((4 / 25 : ℝ) * (xp0 + 3 * xΦ0) ^ 2 + (1 / 4 : ℝ) * xp0 ^ 2)) = 0 := by
    have h1 : (((4 * xΦ1 - xp0) * Real.pi / (2 * Real.sqrt 2)) *
        ((4 * xΦ1 - xp0) * Real.pi / (2 * Real.sqrt 2))) =
        Real.pi ^ 2 * ((1 / 8 : ℝ) * (4 * xΦ1 - xp0) ^ 2) := by
      calc
        (((4 * xΦ1 - xp0) * Real.pi / (2 * Real.sqrt 2)) *
            ((4 * xΦ1 - xp0) * Real.pi / (2 * Real.sqrt 2)))
            = Real.pi ^ 2 * (4 * xΦ1 - xp0) ^ 2 / ((2 * Real.sqrt 2) * (2 * Real.sqrt 2)) := by
              ring
        _ = Real.pi ^ 2 * ((1 / 8 : ℝ) * (4 * xΦ1 - xp0) ^ 2) := by rw [hsqrt8]; ring
    linear_combination hns2 - h1
  have hB : Real.pi ^ 2 * ((1 / 8 : ℝ) * (xp0 + 3 * xΦ0) ^ 2 -
      (1 / 25 : ℝ) * (xp0 + 6 * xΦ1) ^ 2) = 0 := by
    have h1 : (((xp0 + 3 * xΦ0) * Real.pi / (2 * Real.sqrt 2)) *
        ((xp0 + 3 * xΦ0) * Real.pi / (2 * Real.sqrt 2))) =
        Real.pi ^ 2 * ((1 / 8 : ℝ) * (xp0 + 3 * xΦ0) ^ 2) := by
      calc
        (((xp0 + 3 * xΦ0) * Real.pi / (2 * Real.sqrt 2)) *
            ((xp0 + 3 * xΦ0) * Real.pi / (2 * Real.sqrt 2)))
            = Real.pi ^ 2 * (xp0 + 3 * xΦ0) ^ 2 / ((2 * Real.sqrt 2) * (2 * Real.sqrt 2)) := by
              ring
        _ = Real.pi ^ 2 * ((1 / 8 : ℝ) * (xp0 + 3 * xΦ0) ^ 2) := by rw [hsqrt8]; ring
    linear_combination hns3 - h1
  have hD : Real.pi ^ 2 * ((4 / 41 : ℝ) * (4 * xΦ1 - xp0) ^ 2 -
      ((1 / 4 : ℝ) * (xp0 + 3 * xΦ0) ^ 2 + (4 / 25 : ℝ) * xp0 ^ 2)) = 0 := by
    have h1 : (((4 * xΦ1 - xp0) * (2 * Real.pi) / Real.sqrt 41) *
        ((4 * xΦ1 - xp0) * (2 * Real.pi) / Real.sqrt 41)) =
        Real.pi ^ 2 * ((4 / 41 : ℝ) * (4 * xΦ1 - xp0) ^ 2) := by
      calc
        (((4 * xΦ1 - xp0) * (2 * Real.pi) / Real.sqrt 41) *
            ((4 * xΦ1 - xp0) * (2 * Real.pi) / Real.sqrt 41))
            = 4 * Real.pi ^ 2 * (4 * xΦ1 - xp0) ^ 2 / (Real.sqrt 41 * Real.sqrt 41) := by ring
        _ = Real.pi ^ 2 * ((4 / 41 : ℝ) * (4 * xΦ1 - xp0) ^ 2) := by rw [hsqrt41]; ring
    linear_combination hns5 - h1
  have hA' : (1 / 8 : ℝ) * (4 * xΦ1 - xp0) ^ 2 -
      ((4 / 25 : ℝ) * (xp0 + 3 * xΦ0) ^ 2 + (1 / 4 : ℝ) * xp0 ^ 2) = 0 :=
    (mul_eq_zero.mp hA).resolve_left hpi_sq.ne'
  have hB' : (1 / 8 : ℝ) * (xp0 + 3 * xΦ0) ^ 2 - (1 / 25 : ℝ) * (xp0 + 6 * xΦ1) ^ 2 = 0 :=
    (mul_eq_zero.mp hB).resolve_left hpi_sq.ne'
  have hD' : (4 / 41 : ℝ) * (4 * xΦ1 - xp0) ^ 2 -
      ((1 / 4 : ℝ) * (xp0 + 3 * xΦ0) ^ 2 + (4 / 25 : ℝ) * xp0 ^ 2) = 0 :=
    (mul_eq_zero.mp hD).resolve_left hpi_sq.ne'
  have hS0_sq : (xp0 + 3 * xΦ0) ^ 2 = (16 / 57 : ℝ) * xp0 ^ 2 := by
    linear_combination -(3200 / 513 : ℝ) * ((41 / 32 : ℝ) * hD' - hA')
  have hQ1 : -1937 * xp0 ^ 2 - 11400 * (xp0 * xΦ1) + 22800 * xΦ1 ^ 2 = 0 := by
    have h1 : (1 / 8 : ℝ) * (4 * xΦ1 - xp0) ^ 2 - (1681 / 5700 : ℝ) * xp0 ^ 2 = 0 := by
      linear_combination hA' + (4 / 25 : ℝ) * hS0_sq
    linear_combination 11400 * h1
  have hQ2 : 7 * xp0 ^ 2 + 684 * (xp0 * xΦ1) + 2052 * xΦ1 ^ 2 = 0 := by
    have h1 : (2 / 57 : ℝ) * xp0 ^ 2 - (1 / 25 : ℝ) * (xp0 + 6 * xΦ1) ^ 2 = 0 := by
      linear_combination hB' - (1 / 8 : ℝ) * hS0_sq
    linear_combination -1425 * h1
  have hcross : 1245108 * (xp0 * xΦ1) + 4134324 * xΦ1 ^ 2 = 0 := by
    linear_combination (7 : ℝ) * hQ1 + (1937 : ℝ) * hQ2
  have hsq_rel : -103759 * xp0 ^ 2 + 3249000 * xΦ1 ^ 2 = 0 := by
    linear_combination (57 : ℝ) * hQ1 + (950 : ℝ) * hQ2
  have hxΦ1 : xΦ1 = 0 := by
    by_contra hne1
    have hxp0_lin : xp0 = -(344527 / 103759 : ℝ) * xΦ1 := by
      have h1 : xΦ1 * (103759 * xp0 + 344527 * xΦ1) = 0 := by linear_combination hcross / 12
      have h2 : 103759 * xp0 + 344527 * xΦ1 = 0 := (mul_eq_zero.mp h1).resolve_left hne1
      linarith
    have hsq_contra : (-103759 * (344527 / 103759 : ℝ) ^ 2 + 3249000) * xΦ1 ^ 2 = 0 := by
      linear_combination
        hsq_rel + 103759 * (xp0 - (344527 / 103759 : ℝ) * xΦ1) * hxp0_lin
    have hpos_xΦ1 : 0 < xΦ1 ^ 2 := sq_pos_of_ne_zero hne1
    have hnum_ne : (-103759 * (344527 / 103759 : ℝ) ^ 2 + 3249000) ≠ 0 := by norm_num
    exact hnum_ne ((mul_eq_zero.mp hsq_contra).resolve_right hpos_xΦ1.ne')
  have hxp0 : xp0 = 0 := by
    have h1 : xp0 ^ 2 = 0 := by
      linear_combination -(1 / 103759 : ℝ) * hsq_rel + (3249000 / 103759 : ℝ) * (xΦ1 * hxΦ1)
    exact sq_eq_zero_iff.mp h1
  have hxΦ0 : xΦ0 = 0 := by
    have h1 : (xp0 + 3 * xΦ0) ^ 2 = 0 := by rw [hS0_sq, hxp0]; norm_num
    have h2 : xp0 + 3 * xΦ0 = 0 := sq_eq_zero_iff.mp h1
    linarith
  ext ((i | j) | b)
  · fin_cases i <;> simp [hxp0, hz_p1, hz_p2, xp0]
  · fin_cases j <;> simp [hxΦ0, hxΦ1, hz_Φ2, xΦ0, xΦ1]
  · fin_cases b <;> simp [hz_r, hz_i]

/-- Joint $8 \times 8$ Gaussian FIM for $[\mathbf{p}_U, \mathbf{\Phi}_B, \beta_{\mathrm{R}},
\beta_{\mathrm{I}}]$ is strictly positive definite at identity precoding `nfWitnessF = 1`. -/
theorem nfWitness_cross8x8_posDef :
    let dμpU := nearFieldDerivDestPos (1 : ℂ) 1 4 nfWitnessPB 0 nfWitnessSB nfWitnessPU 0
      nfWitnessSU nfWitnessF nfWitnessX
    let dμΦB := nearFieldDerivSourceEuler (1 : ℂ) 1 4 nfWitnessPB 0 nfWitnessSB nfWitnessPU 0
      nfWitnessSU nfWitnessF nfWitnessX
    (gaussianFIM 2 (Sum.elim (Sum.elim dμpU dμΦB) nfWitnessBeta)).PosDef := by
  dsimp only
  let dμPU_mid : Fin 3 → Fin 1 → Fin 6 → ℂ :=
    nearFieldDerivDestPos (1 : ℂ) 1 4 nfWitnessPB 0 nfWitnessSB nfWitnessPU 0 nfWitnessSU
      nfWitnessF nfRawX
  let dμΦB_mid : Fin 3 → Fin 1 → Fin 6 → ℂ :=
    nearFieldDerivSourceEuler (1 : ℂ) 1 4 nfWitnessPB 0 nfWitnessSB nfWitnessPU 0 nfWitnessSU
      nfWitnessF nfRawX
  let dμBeta_mid : Fin 2 → Fin 1 → Fin 6 → ℂ := fun b ↦
    if b = 0 then
      nearFieldDerivBetaRe 1 4 nfWitnessPB 0 nfWitnessSB nfWitnessPU 0 nfWitnessSU
        nfWitnessF nfRawX
    else
      nearFieldDerivBetaIm 1 4 nfWitnessPB 0 nfWitnessSB nfWitnessPU 0 nfWitnessSU
        nfWitnessF nfRawX
  have h1 := nfRaw_global_coords
  have h2 := nfWitness_global_coords
  have hd_raw := nfRaw_dists
  have hd_wit := nfWitness_dists
  have hpu_mid : dμPU_mid = nfRawDμPU := by
    ext k t u
    fin_cases t; fin_cases u
    all_goals
      simp [dμPU_mid, nfRawDμPU, nearFieldDerivDestPos_apply, nearFieldDelay_def,
        nearFieldDist_def, Fin.sum_univ_three, h1, h2]
  have hbeta_mid : dμBeta_mid = nfRawBeta := by
    ext b t u
    fin_cases b <;> fin_cases t <;> fin_cases u
    all_goals
      simp [dμBeta_mid, nfRawBeta, nearFieldDerivBetaRe_apply, nearFieldDerivBetaIm_apply,
        nearFieldDelay_def, nearFieldDist_def, Fin.sum_univ_three, h1, h2]
  have hsb_shift : ∀ b : Fin 3, nfWitnessSB b = nfRawSB b - nfWitnessPB := by
    intro b
    have hg :
        globalCoord nfWitnessPB 0 (nfWitnessSB b) =
          globalCoord nfRawPB 0 (nfRawSB b) := by
      fin_cases b <;> simp [h1, h2]
    have hpb0 : nfRawPB = 0 := rfl
    simp only [globalCoord_def, localCoord_def, orientationMatrix_zero, Matrix.one_mulVec,
      hpb0, zero_add] at hg
    exact eq_sub_of_add_eq' hg
  have hshift_ΦB : ∀ k t u,
      dμΦB_mid k t u = nfRawDμΦB k t u +
        ∑ j : Fin 3, ((orientationMatrixDeriv 0 k *ᵥ nfWitnessPB) j : ℂ) * nfRawDμPU j t u := by
    intro k t u
    have hdot_eq : ∀ b : Fin 3,
        -((globalCoord nfWitnessPU 0 (nfWitnessSU u) - globalCoord nfWitnessPB 0 (nfWitnessSB b)) ⬝ᵥ
          (orientationMatrixDeriv 0 k *ᵥ nfWitnessSB b)) =
        -((globalCoord nfRawPU 0 (nfRawSU u) - globalCoord nfRawPB 0 (nfRawSB b)) ⬝ᵥ
          (orientationMatrixDeriv 0 k *ᵥ nfRawSB b)) +
          ∑ j : Fin 3, (orientationMatrixDeriv 0 k *ᵥ nfWitnessPB) j *
            (globalCoord nfRawPU 0 (nfRawSU u) - globalCoord nfRawPB 0 (nfRawSB b)) j := by
      intro b
      have hg_u :
          globalCoord nfWitnessPU 0 (nfWitnessSU u) = globalCoord nfRawPU 0 (nfRawSU u) := by
        fin_cases u <;> simp [h1, h2]
      have hg_b :
          globalCoord nfWitnessPB 0 (nfWitnessSB b) = globalCoord nfRawPB 0 (nfRawSB b) := by
        fin_cases b <;> simp [h1, h2]
      rw [hg_u, hg_b, hsb_shift b, Matrix.mulVec_sub, dotProduct_sub]
      simp only [dotProduct, Pi.sub_apply]
      have hcomm :
          (∑ j : Fin 3, (globalCoord nfRawPU 0 (nfRawSU u) j -
              globalCoord nfRawPB 0 (nfRawSB b) j) *
            (orientationMatrixDeriv 0 k *ᵥ nfWitnessPB) j) =
          ∑ j : Fin 3, (orientationMatrixDeriv 0 k *ᵥ nfWitnessPB) j *
            (globalCoord nfRawPU 0 (nfRawSU u) j - globalCoord nfRawPB 0 (nfRawSB b) j) :=
        Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      linarith
    have hdist_eq : ∀ b : Fin 3,
        nearFieldDist nfWitnessPB 0 (nfWitnessSB b) nfWitnessPU 0 (nfWitnessSU u) =
          nearFieldDist nfRawPB 0 (nfRawSB b) nfRawPU 0 (nfRawSU u) := by
      intro b
      have hg_u :
          globalCoord nfWitnessPU 0 (nfWitnessSU u) = globalCoord nfRawPU 0 (nfRawSU u) := by
        fin_cases u <;> simp [h1, h2]
      have hg_b :
          globalCoord nfWitnessPB 0 (nfWitnessSB b) = globalCoord nfRawPB 0 (nfRawSB b) := by
        fin_cases b <;> simp [h1, h2]
      simp only [nearFieldDist_def, hg_u, hg_b]
    simp only [dμΦB_mid, nfRawDμΦB, nfRawDμPU, nearFieldDerivSourceEuler_apply,
      nearFieldDerivDestPos_apply, nearFieldDelay_def]
    conv_lhs => rw [Finset.mul_sum]
    conv_rhs =>
      arg 1; rw [Finset.mul_sum]
    conv_rhs =>
      arg 2; arg 2; ext j
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    set Sd : ℂ := ∑ d : Fin 3, nfWitnessF t b d * nfRawX t d
    rw [hdot_eq b, hdist_eq b]
    simp only [add_div, Finset.sum_div, mul_div_assoc, Complex.ofReal_add, Complex.ofReal_sum,
      Complex.ofReal_mul, Pi.sub_apply]
    rw [add_mul, add_mul, Finset.sum_mul, Finset.sum_mul, mul_add, Finset.mul_sum]
    refine congr_arg₂ (· + ·) (by ring) ?_
    conv_lhs => rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hmid_pd :
      (gaussianFIM 2 (Sum.elim (Sum.elim nfRawDμPU dμΦB_mid) nfRawBeta)).PosDef :=
    nearField_gaussianFIM_posDef_add_linear_right nfRawDμPU nfRawDμΦB dμΦB_mid nfRawBeta
      (Matrix.of fun k j ↦ (orientationMatrixDeriv 0 k *ᵥ nfWitnessPB) j)
      hshift_ΦB nfRaw_cross8x8_posDef
  have hmid_pd' :
      (gaussianFIM 2 (Sum.elim (Sum.elim dμPU_mid dμΦB_mid) dμBeta_mid)).PosDef := by
    rwa [hpu_mid, hbeta_mid]
  have hc : (Real.sqrt 3)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
  refine nearField_gaussianFIM_posDef_smul_deriv hc
    (Sum.elim (Sum.elim dμPU_mid dμΦB_mid) dμBeta_mid)
    (Sum.elim (Sum.elim nfDμPU nfDμΦB) nfWitnessBeta) (fun idx t u ↦ ?_) hmid_pd'
  have hfx : ∀ b : Fin 3,
      (∑ d : Fin 3, nfWitnessF t b d * nfWitnessX t d) =
        ((Real.sqrt 3)⁻¹ : ℂ) * (∑ d : Fin 3, nfWitnessF t b d * nfRawX t d) := by
    intro b
    simp only [nfWitnessX_apply, nfRawX, mul_one, mul_comm _ ((Real.sqrt 3)⁻¹ : ℂ),
      ← Finset.mul_sum]
  rcases idx with (k | k) | c
  · simp only [Sum.elim_inl, nfDμPU, dμPU_mid, nearFieldDerivDestPos_apply, hfx,
      Complex.ofReal_inv]
    conv_lhs => rw [Finset.mul_sum]
    conv_rhs => rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  · simp only [Sum.elim_inl, Sum.elim_inr, nfDμΦB, dμΦB_mid, nearFieldDerivSourceEuler_apply, hfx,
      Complex.ofReal_inv]
    conv_lhs => rw [Finset.mul_sum]
    conv_rhs => rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  · fin_cases c
    · simp only [Sum.elim_inr, nfWitnessBeta_apply, dμBeta_mid, Fin.zero_eta, ↓reduceIte,
        nearFieldDerivBetaRe_apply, nfWitnessX_apply, nfRawX, Complex.ofReal_inv]
      conv_rhs => rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      conv_rhs => rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ by ring
    · simp only [Sum.elim_inr, nfWitnessBeta_apply, dμBeta_mid, Fin.mk_one, one_ne_zero,
        ↓reduceIte, nearFieldDerivBetaIm_apply, nearFieldDerivBetaRe_apply, nfWitnessX_apply,
        nfRawX, Complex.ofReal_inv]
      conv_lhs => rw [Finset.mul_sum]
      conv_rhs => rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      conv_lhs => rw [Finset.mul_sum]
      conv_rhs => rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ by ring

/-- **Near-Field Joint Case II ($[\mathbf{p}_U, \mathbf{\Phi}_B]$) 6D Identifiability Without
Beamforming (`main.tex` Table 1 & line 699)**:
With separated centroids $\mathbf{p}_B = [0, 1, 4/3]^T$, $\mathbf{p}_U = [11/6, 1/2, 0]^T$
($0 < d_{BU} < d_{\mathrm{f}}$), zero-mean arrays `nfWitnessSB`/`nfWitnessSU`, unit-norm pilot
`nfWitnessX`, and identity beamforming $\mathbf{F} = \mathbf{I}_3$, the joint $6 \times 6$ EFIM
$\mathbf{J}_{[\mathbf{p}_U, \mathbf{\Phi}_B]}^{\mathrm{e}}$ (with unknown complex path gain
$[\beta_{\mathrm{R}}, \beta_{\mathrm{I}}]^T$) is strictly positive definite (`isEstimable`) and
has full rank $6$. -/
theorem nearField_joint_destPos_sourceOrientation_efim_posDef_witness :
    let dμpU := nearFieldDerivDestPos (1 : ℂ) 1 4 nfWitnessPB 0 nfWitnessSB nfWitnessPU 0
      nfWitnessSU nfWitnessF nfWitnessX
    let dμΦB := nearFieldDerivSourceEuler (1 : ℂ) 1 4 nfWitnessPB 0 nfWitnessSB nfWitnessPU 0
      nfWitnessSU nfWitnessF nfWitnessX
    let J := gaussianFIM 2 (Sum.elim (Sum.elim dμpU dμΦB) nfWitnessBeta)
    isEstimable (efim J) ∧ (efim J).rank = 6 :=
  isEstimable_efim_of_posDef _ nfWitness_cross8x8_posDef

/-- **Near-Field 3D Source Orientation Identifiability Without Beamforming
(`main.tex` Table 1 & line 699)**:
With separated centroids $\mathbf{p}_B = [0, 1, 4/3]^T$, $\mathbf{p}_U = [11/6, 1/2, 0]^T$
($0 < d_{BU} < d_{\mathrm{f}}$), zero-mean arrays `nfWitnessSB`/`nfWitnessSU`, unit-norm pilot
`nfWitnessX`, and identity beamforming $\mathbf{F} = \mathbf{I}_3$, the $3 \times 3$
source-orientation EFIM $\mathbf{J}_{\mathbf{\Phi}_B}^{\mathrm{e}}$ (with unknown complex path
gain $[\beta_{\mathrm{R}}, \beta_{\mathrm{I}}]^T$) is strictly positive definite (`isEstimable`)
and has full rank $3$. -/
theorem nearField_sourceOrientation_efim_posDef_witness :
    let dμΦB := nearFieldDerivSourceEuler (1 : ℂ) 1 4 nfWitnessPB 0 nfWitnessSB nfWitnessPU 0
      nfWitnessSU nfWitnessF nfWitnessX
    let J := gaussianFIM 2 (Sum.elim dμΦB nfWitnessBeta)
    isEstimable (efim J) ∧ (efim J).rank = 3 := by
  let f : Fin 3 ⊕ Fin 2 → (Fin 3 ⊕ Fin 3) ⊕ Fin 2 := fun
    | Sum.inl j => Sum.inl (Sum.inr j)
    | Sum.inr b => Sum.inr b
  have hf : Function.Injective f := by
    rintro (j₁ | b₁) (j₂ | b₂) hxy <;> simp_all [f]
  have hsub := isEstimable_submatrix_efim_of_posDef nfWitness_cross8x8_posDef f hf
  have hJ : gaussianFIM 2 (Sum.elim nfDμΦB nfWitnessBeta) =
      (gaussianFIM 2 (Sum.elim (Sum.elim nfDμPU nfDμΦB) nfWitnessBeta)).submatrix f f := by
    ext (j₁ | b₁) (j₂ | b₂) <;> simp [f, Matrix.submatrix_apply, gaussianFIM_apply]
  change isEstimable (efim (gaussianFIM 2 (Sum.elim nfDμΦB nfWitnessBeta))) ∧ _
  rw [hJ]
  exact hsub

/-- **Near-Field 3D Destination Position Identifiability Without Beamforming
(`main.tex` Table 1)**:
With separated centroids $\mathbf{p}_B = [0, 1, 4/3]^T$, $\mathbf{p}_U = [11/6, 1/2, 0]^T$
($0 < d_{BU} < d_{\mathrm{f}}$), zero-mean arrays `nfWitnessSB`/`nfWitnessSU`, unit-norm pilot
`nfWitnessX`, and identity beamforming $\mathbf{F} = \mathbf{I}_3$, the $3 \times 3$
destination-position EFIM $\mathbf{J}_{\mathbf{p}_U}^{\mathrm{e}}$ (with unknown complex path
gain $[\beta_{\mathrm{R}}, \beta_{\mathrm{I}}]^T$) is strictly positive definite (`isEstimable`)
and has full rank $3$. -/
theorem nearField_destPos_efim_posDef_witness :
    let dμpU := nearFieldDerivDestPos (1 : ℂ) 1 4 nfWitnessPB 0 nfWitnessSB nfWitnessPU 0
      nfWitnessSU nfWitnessF nfWitnessX
    let J := gaussianFIM 2 (Sum.elim dμpU nfWitnessBeta)
    isEstimable (efim J) ∧ (efim J).rank = 3 := by
  let f : Fin 3 ⊕ Fin 2 → (Fin 3 ⊕ Fin 3) ⊕ Fin 2 := fun
    | Sum.inl i => Sum.inl (Sum.inl i)
    | Sum.inr b => Sum.inr b
  have hf : Function.Injective f := by
    rintro (i₁ | b₁) (i₂ | b₂) hxy <;> simp_all [f]
  have hsub := isEstimable_submatrix_efim_of_posDef nfWitness_cross8x8_posDef f hf
  have hJ : gaussianFIM 2 (Sum.elim nfDμPU nfWitnessBeta) =
      (gaussianFIM 2 (Sum.elim (Sum.elim nfDμPU nfDμΦB) nfWitnessBeta)).submatrix f f := by
    ext (i₁ | b₁) (i₂ | b₂) <;> simp [f, Matrix.submatrix_apply, gaussianFIM_apply]
  change isEstimable (efim (gaussianFIM 2 (Sum.elim nfDμPU nfWitnessBeta))) ∧ _
  rw [hJ]
  exact hsub

private abbrev nfDμPB : Fin 3 → Fin 1 → Fin 6 → ℂ :=
  nearFieldDerivSourcePos (1 : ℂ) 1 4 nfWitnessPB 0 nfWitnessSB nfWitnessPU 0 nfWitnessSU
    nfWitnessF nfWitnessX

/-- Joint $8 \times 8$ Gaussian FIM for $[\mathbf{p}_B, \mathbf{\Phi}_B, \beta_{\mathrm{R}},
\beta_{\mathrm{I}}]$ is strictly positive definite at identity precoding `nfWitnessF = 1`, by
negating the $\mathbf{p}_U$-block of `nfWitness_cross8x8_posDef`. -/
theorem nfWitness_cross_sourcePos8x8_posDef :
    let dμpB := nearFieldDerivSourcePos (1 : ℂ) 1 4 nfWitnessPB 0 nfWitnessSB nfWitnessPU 0
      nfWitnessSU nfWitnessF nfWitnessX
    let dμΦB := nearFieldDerivSourceEuler (1 : ℂ) 1 4 nfWitnessPB 0 nfWitnessSB nfWitnessPU 0
      nfWitnessSU nfWitnessF nfWitnessX
    (gaussianFIM 2 (Sum.elim (Sum.elim dμpB dμΦB) nfWitnessBeta)).PosDef := by
  refine nearField_gaussianFIM_posDef_neg_left nfDμPU nfDμPB nfDμΦB nfWitnessBeta
    (fun k t u ↦ ?_) nfWitness_cross8x8_posDef
  simp only [nfDμPB, nfDμPU, nearFieldDerivSourcePos_apply, nearFieldDerivDestPos_apply,
    neg_div, Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib, mul_neg]

/-- **Near-Field 3D Source Position Identifiability Without Beamforming
(`main.tex` Table 1 & line 699)**:
With separated centroids $\mathbf{p}_B = [0, 1, 4/3]^T$, $\mathbf{p}_U = [11/6, 1/2, 0]^T$
($0 < d_{BU} < d_{\mathrm{f}}$), zero-mean arrays `nfWitnessSB`/`nfWitnessSU`, unit-norm pilot
`nfWitnessX`, and identity beamforming $\mathbf{F} = \mathbf{I}_3$, the $3 \times 3$
source-position EFIM $\mathbf{J}_{\mathbf{p}_B}^{\mathrm{e}}$ (with unknown complex path gain
$[\beta_{\mathrm{R}}, \beta_{\mathrm{I}}]^T$) is strictly positive definite (`isEstimable`) and
has full rank $3$. -/
theorem nearField_sourcePos_efim_posDef_witness :
    let dμpB := nearFieldDerivSourcePos (1 : ℂ) 1 4 nfWitnessPB 0 nfWitnessSB nfWitnessPU 0
      nfWitnessSU nfWitnessF nfWitnessX
    let J := gaussianFIM 2 (Sum.elim dμpB nfWitnessBeta)
    isEstimable (efim J) ∧ (efim J).rank = 3 := by
  let f : Fin 3 ⊕ Fin 2 → (Fin 3 ⊕ Fin 3) ⊕ Fin 2 := fun
    | Sum.inl i => Sum.inl (Sum.inl i)
    | Sum.inr b => Sum.inr b
  have hf : Function.Injective f := by
    rintro (i₁ | b₁) (i₂ | b₂) hxy <;> simp_all [f]
  have hsub := isEstimable_submatrix_efim_of_posDef nfWitness_cross_sourcePos8x8_posDef f hf
  have hJ : gaussianFIM 2 (Sum.elim nfDμPB nfWitnessBeta) =
      (gaussianFIM 2 (Sum.elim (Sum.elim nfDμPB nfDμΦB) nfWitnessBeta)).submatrix f f := by
    ext (i₁ | b₁) (i₂ | b₂) <;> simp [f, Matrix.submatrix_apply, gaussianFIM_apply]
  change isEstimable (efim (gaussianFIM 2 (Sum.elim nfDμPB nfWitnessBeta))) ∧ _
  rw [hJ]
  exact hsub

private abbrev nfDualDμPB : Fin 3 → Fin 6 → Fin 3 → ℂ :=
  nearFieldDerivSourcePos (1 : ℂ) 1 4 nfWitnessPU 0 nfWitnessSU nfWitnessPB 0 nfWitnessSB
    nfDualF nfDualX

private abbrev nfDualDμΦU : Fin 3 → Fin 6 → Fin 3 → ℂ :=
  nearFieldDerivDestEuler (1 : ℂ) 1 4 nfWitnessPU 0 nfWitnessSU nfWitnessPB 0 nfWitnessSB
    nfDualF nfDualX

private lemma nfDual_cross8x8_posDef :
    (gaussianFIM 2 (Sum.elim (Sum.elim nfDualDμPB nfDualDμΦU) nfDualBeta)).PosDef := by
  have hc : (Real.sqrt 3)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
  refine nfDual_gaussianFIM_posDef_of_primal_smul_sum
    (Sum.elim (Sum.elim nfDμPU nfDμΦB) nfWitnessBeta)
    (Sum.elim (Sum.elim nfDualDμPB nfDualDμΦU) nfDualBeta)
    hc nfWitness_cross8x8_posDef fun idx u ↦ ?_
  rcases idx with (k | k) | c
  · simp only [nfDμPU, nfDualDμPB, Sum.elim_inl, nearFieldDerivSourcePos_apply,
      nearFieldDerivDestPos_apply, nearFieldDelay_def, nfWitness_fx_one, nfDual_fdx_eq, mul_one,
      mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      nfDual_dist_symm, Pi.sub_apply, neg_sub, Complex.ofReal_inv]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  · simp only [nfDμΦB, nfDualDμΦU, Sum.elim_inl, Sum.elim_inr, nearFieldDerivDestEuler_apply,
      nearFieldDerivSourceEuler_apply, nearFieldDelay_def, nfWitness_fx_one, nfDual_fdx_eq,
      mul_one, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, nfDual_dist_symm, Complex.ofReal_inv]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← neg_dotProduct, neg_sub]
    ring
  · simpa only [Sum.elim_inr, Complex.ofReal_inv] using nfDual_beta_sum_eq c u

/-- **Near-Field Dual-Role Case III ($[\mathbf{p}_B, \mathbf{\Phi}_U]$) 6D Identifiability With
Time-Division Precoding (`main.tex` Section II-B Scenario iii & Table 1)**:
Exchanging the roles of source $(N_B' = 6, \mathbf{p}_B' = \mathbf{p}_U, \widetilde{\mathbf{s}}_B'
= \widetilde{\mathbf{s}}_U)$ and destination $(N_U' = 3, \mathbf{p}_U' = \mathbf{p}_B,
\widetilde{\mathbf{s}}_U' = \widetilde{\mathbf{s}}_B)$ with single-antenna time-division
precoding `nfDualF` ($T = 6$), the joint $6 \times 6$ EFIM
$\mathbf{J}_{[\mathbf{p}_B, \mathbf{\Phi}_U]}^{\mathrm{e}}$ (with unknown
$[\beta_{\mathrm{R}}, \beta_{\mathrm{I}}]^T$) is strictly positive definite (`isEstimable`)
and has full rank $6$. -/
theorem nearField_joint_sourcePos_destOrientation_dual_witness :
    let dμpB := nearFieldDerivSourcePos (1 : ℂ) 1 4 nfWitnessPU 0 nfWitnessSU nfWitnessPB 0
      nfWitnessSB nfDualF nfDualX
    let dμΦU := nearFieldDerivDestEuler (1 : ℂ) 1 4 nfWitnessPU 0 nfWitnessSU nfWitnessPB 0
      nfWitnessSB nfDualF nfDualX
    let J := gaussianFIM 2 (Sum.elim (Sum.elim dμpB dμΦU) nfDualBeta)
    isEstimable (efim J) ∧ (efim J).rank = 6 :=
  isEstimable_efim_of_posDef _ nfDual_cross8x8_posDef

/-- **Near-Field Dual-Role 3D Source Position Identifiability With Time-Division Precoding
(`main.tex` Section II-B Scenario iii & Table 1)**:
Under the swapped dual-role configuration with $T = 6$ time-division precoding `nfDualF`, the
$3 \times 3$ source-position EFIM $\mathbf{J}_{\mathbf{p}_B}^{\mathrm{e}}$ (with unknown
complex path gain $[\beta_{\mathrm{R}}, \beta_{\mathrm{I}}]^T$) is strictly positive definite
(`isEstimable`) and has full rank $3$. -/
theorem nearField_sourcePos_dual_witness :
    let dμpB := nearFieldDerivSourcePos (1 : ℂ) 1 4 nfWitnessPU 0 nfWitnessSU nfWitnessPB 0
      nfWitnessSB nfDualF nfDualX
    let J := gaussianFIM 2 (Sum.elim dμpB nfDualBeta)
    isEstimable (efim J) ∧ (efim J).rank = 3 := by
  let f : Fin 3 ⊕ Fin 2 → (Fin 3 ⊕ Fin 3) ⊕ Fin 2 := fun
    | Sum.inl i => Sum.inl (Sum.inl i)
    | Sum.inr b => Sum.inr b
  have hf : Function.Injective f := by
    rintro (i₁ | b₁) (i₂ | b₂) hxy <;> simp_all [f]
  have hsub := isEstimable_submatrix_efim_of_posDef nfDual_cross8x8_posDef f hf
  have hJ : gaussianFIM 2 (Sum.elim nfDualDμPB nfDualBeta) =
      (gaussianFIM 2 (Sum.elim (Sum.elim nfDualDμPB nfDualDμΦU) nfDualBeta)).submatrix f f := by
    ext (i₁ | b₁) (i₂ | b₂) <;> simp [f, Matrix.submatrix_apply, gaussianFIM_apply]
  change isEstimable (efim (gaussianFIM 2 (Sum.elim nfDualDμPB nfDualBeta))) ∧ _
  rw [hJ]
  exact hsub

/-- **Near-Field Dual-Role 3D Destination Orientation Identifiability With Time-Division Precoding
(`main.tex` Section II-B Scenario iii & Table 1)**:
Under the swapped dual-role configuration with $T = 6$ time-division precoding `nfDualF`, the
$3 \times 3$ destination-orientation EFIM $\mathbf{J}_{\mathbf{\Phi}_U}^{\mathrm{e}}$ (with
unknown complex path gain $[\beta_{\mathrm{R}}, \beta_{\mathrm{I}}]^T$) is strictly positive
definite (`isEstimable`) and has full rank $3$. -/
theorem nearField_destOrientation_dual_witness :
    let dμΦU := nearFieldDerivDestEuler (1 : ℂ) 1 4 nfWitnessPU 0 nfWitnessSU nfWitnessPB 0
      nfWitnessSB nfDualF nfDualX
    let J := gaussianFIM 2 (Sum.elim dμΦU nfDualBeta)
    isEstimable (efim J) ∧ (efim J).rank = 3 := by
  let f : Fin 3 ⊕ Fin 2 → (Fin 3 ⊕ Fin 3) ⊕ Fin 2 := fun
    | Sum.inl j => Sum.inl (Sum.inr j)
    | Sum.inr b => Sum.inr b
  have hf : Function.Injective f := by
    rintro (j₁ | b₁) (j₂ | b₂) hxy <;> simp_all [f]
  have hsub := isEstimable_submatrix_efim_of_posDef nfDual_cross8x8_posDef f hf
  have hJ : gaussianFIM 2 (Sum.elim nfDualDμΦU nfDualBeta) =
      (gaussianFIM 2 (Sum.elim (Sum.elim nfDualDμPB nfDualDμΦU) nfDualBeta)).submatrix f f := by
    ext (j₁ | b₁) (j₂ | b₂) <;> simp [f, Matrix.submatrix_apply, gaussianFIM_apply]
  change isEstimable (efim (gaussianFIM 2 (Sum.elim nfDualDμΦU nfDualBeta))) ∧ _
  rw [hJ]
  exact hsub

end Papers.arxiv_2307_00078
