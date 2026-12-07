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

public import Papers.arxiv_2307_00078.EffectiveFIM
public import Papers.arxiv_2307_00078.FarFieldDerivatives

/-!
# Far-Field 2D and Joint 4D Time-Varying Beamforming Witnesses

Formalizes concrete time-varying beamforming witnesses ($N_B = 3, N_U \in \{2, 3\}, T = 2$)
achieving full-rank 2D and joint 4D estimability under the far-field plane-wave model
(`arXiv:2307.00078v1`, Section II-B and Section IV Table 1, `lines 675–699`):

- **2D Orientation and Position Achievability**: `farField_2D_beamforming_witness` ($N_U = 2$),
  `farField_destPos_2D_beamforming_witness`, `farField_destOrientation_2D_beamforming_witness`, and
  `farField_sourcePos_2D_beamforming_witness` ($N_U = 3$).
- **Joint 4D Achievability (Cases I–IV)**: `farField_joint_2D_caseI_witness`,
  `farField_joint_2D_caseII_witness`, `farField_joint_2D_caseIII_witness`, and
  `farField_joint_2D_caseIV_witness`.

## Main declarations

- `Papers.arxiv_2307_00078.ffBeamWitnessSB`, `Papers.arxiv_2307_00078.ffBeamWitnessSU`,
  `Papers.arxiv_2307_00078.ffBeamJointSU`, `Papers.arxiv_2307_00078.ffBeamWitnessF`,
  `Papers.arxiv_2307_00078.ffBeamWitnessX`, `Papers.arxiv_2307_00078.ffBeamJointBeta`:
  far-field beamforming witness geometries, precoding schedules, and gain nuisance block.
- `Papers.arxiv_2307_00078.farField_2D_beamforming_witness`: $N_U = 2 > 1, T = 2$ rank-2
  witness for $(\Phi_{B,1}, \Phi_{B,2})$.
- `Papers.arxiv_2307_00078.farField_joint_2D_caseI_witness`,
  `Papers.arxiv_2307_00078.farField_joint_2D_caseII_witness`,
  `Papers.arxiv_2307_00078.farField_joint_2D_caseIII_witness`,
  `Papers.arxiv_2307_00078.farField_joint_2D_caseIV_witness`: joint 4D rank-4 witnesses across
  Cases I–IV.
- `Papers.arxiv_2307_00078.farField_destPos_2D_beamforming_witness`,
  `Papers.arxiv_2307_00078.farField_destOrientation_2D_beamforming_witness`,
  `Papers.arxiv_2307_00078.farField_sourcePos_2D_beamforming_witness`: 2D rank-2 position and
  destination-orientation witnesses.

## Source correspondence

- `main.tex` Section II-B (`lines 519–524`) and Section IV
  (`Table 1`, `lines 675–699`).
-/

public section

noncomputable section

namespace Papers.arxiv_2307_00078

open Complex Real Matrix

/-! ### 1. Far-Field 2D & 4D Beamforming Achievability Witnesses -/

/-- Source array geometry ($N_B = 3$) for the far-field 2D beamforming witness. -/
def ffBeamWitnessSB : Fin 3 → Fin 3 → ℝ
  | 0 => ![0, 0, 0]
  | 1 => ![0, 1, 0]
  | 2 => ![1, 0, 0]

/-- Minimal destination array geometry ($N_U = 2 > 1$) for the far-field 2D orientation
beamforming witness. -/
def ffBeamWitnessSU : Fin 2 → Fin 3 → ℝ
  | 0 => ![0, 0, 0]
  | 1 => ![1, 0, 0]

/-- Extended destination array geometry ($N_U = 3$) for joint 4D far-field beamforming
witnesses across Cases I–IV. -/
def ffBeamJointSU : Fin 3 → Fin 3 → ℝ
  | 0 => ![0, 0, 0]
  | 1 => ![1, 0, 0]
  | 2 => ![0, 1, 0]

/-- Time-varying precoding matrices ($T = 2, N_B = 3, N_D = 1$) for the far-field beamforming
witnesses. -/
def ffBeamWitnessF : Fin 2 → Matrix (Fin 3) (Fin 1) ℂ
  | 0 => Matrix.of fun b _ ↦ if b = 0 then 1 else 0
  | 1 => Matrix.of fun b _ ↦ if b = 1 then 1 else if b = 2 then Complex.I else 0

/-- Unit pilot symbol ($T = 2, N_D = 1$) for the far-field beamforming witnesses. -/
def ffBeamWitnessX : Fin 2 → Fin 1 → ℂ := fun _ _ ↦ 1

private lemma ffBeam_geom_helpers :
    centroidDist (0 : Fin 3 → ℝ) ![0, 0, 1] = 1 ∧
    unitLOS (0 : Fin 3 → ℝ) ![0, 0, 1] = ![0, 0, 1] ∧
    Complex.exp (-Complex.I * (2 * Real.pi * ((1 : ℝ) : ℂ) *
      centroidDelay 1 (0 : Fin 3 → ℝ) ![0, 0, 1])) = 1 ∧
    (∀ b : Fin 3,
      txSteeringVec 1 0 ffBeamWitnessSB (unitLOS (0 : Fin 3 → ℝ) ![0, 0, 1]) b = 1) ∧
    (∀ u : Fin 3,
      rxSteeringVec 1 0 ffBeamJointSU (unitLOS (0 : Fin 3 → ℝ) ![0, 0, 1]) u = 1) ∧
    ffBeamWitnessF 0 *ᵥ ffBeamWitnessX 0 = ![1, 0, 0] ∧
    ffBeamWitnessF 1 *ᵥ ffBeamWitnessX 1 = ![0, 1, Complex.I] := by
  have hdist : centroidDist (0 : Fin 3 → ℝ) ![0, 0, 1] = 1 := by
    simp [centroidDist_def, dotProduct, Fin.sum_univ_three]
  have hlos : unitLOS (0 : Fin 3 → ℝ) ![0, 0, 1] = ![0, 0, 1] := by
    ext i; fin_cases i <;> simp [unitLOS_def, hdist]
  have hexp : Complex.exp (-Complex.I * (2 * Real.pi * ((1 : ℝ) : ℂ) *
      centroidDelay 1 (0 : Fin 3 → ℝ) ![0, 0, 1])) = 1 := by
      have harg : -Complex.I * (2 * Real.pi * ((1 : ℝ) : ℂ) *
          centroidDelay 1 (0 : Fin 3 → ℝ) ![0, 0, 1]) = (-1 : ℤ) * (2 * Real.pi * Complex.I) := by
        simp [centroidDelay_def, hdist]; ring
      rw [harg]; exact Complex.exp_int_mul_two_pi_mul_I (-1)
  refine ⟨hdist, hlos, hexp, ?_, ?_, ?_, ?_⟩
  · intro b
    fin_cases b <;>
      simp [txSteeringVec_apply, localCoord_def, orientationMatrix_zero, hlos, ffBeamWitnessSB,
        dotProduct, Fin.sum_univ_three]
  · intro u
    fin_cases u <;>
      simp [rxSteeringVec_apply, localCoord_def, orientationMatrix_zero, hlos, ffBeamJointSU,
        dotProduct, Fin.sum_univ_three]
  · ext b; fin_cases b <;> simp [ffBeamWitnessF, ffBeamWitnessX, Matrix.mulVec, dotProduct]
  · ext b; fin_cases b <;> simp [ffBeamWitnessF, ffBeamWitnessX, Matrix.mulVec, dotProduct]

private lemma ffBeam_orient_dots :
    ((unitLOS (0 : Fin 3 → ℝ) ![0, 0, 1]) ⬝ᵥ (orientationMatrixDeriv 0 1 *ᵥ ffBeamWitnessSB 0) =
      0 ∧
     (unitLOS (0 : Fin 3 → ℝ) ![0, 0, 1]) ⬝ᵥ (orientationMatrixDeriv 0 1 *ᵥ ffBeamWitnessSB 1) =
      0 ∧
     (unitLOS (0 : Fin 3 → ℝ) ![0, 0, 1]) ⬝ᵥ (orientationMatrixDeriv 0 1 *ᵥ ffBeamWitnessSB 2) =
      -1) ∧
    ((unitLOS (0 : Fin 3 → ℝ) ![0, 0, 1]) ⬝ᵥ (orientationMatrixDeriv 0 2 *ᵥ ffBeamWitnessSB 0) =
      0 ∧
     (unitLOS (0 : Fin 3 → ℝ) ![0, 0, 1]) ⬝ᵥ (orientationMatrixDeriv 0 2 *ᵥ ffBeamWitnessSB 1) =
      1 ∧
     (unitLOS (0 : Fin 3 → ℝ) ![0, 0, 1]) ⬝ᵥ (orientationMatrixDeriv 0 2 *ᵥ ffBeamWitnessSB 2) =
      0) := by
  have hlos := ffBeam_geom_helpers.2.1
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  all_goals
    simp only [hlos, orientationMatrixDeriv_def, TauCeti.crossProductMatrix_apply,
      ffBeamWitnessSB, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num

/-- **Far-Field 2D Orientation Estimability Witness With Time-Varying Beamforming
(`main.tex` Table 1 `lines 675–698` & `line 699`)**:
Under the far-field model with $N_B = 3$, $N_U = 2 > 1$, $N_D = 1$, and $T = 2$ time-varying
precoding vectors `ffBeamWitnessF`, the $2 \times 2$ EFIM of the active source orientation
angles $(\Phi_{B,1}, \Phi_{B,2})$ (with unknown complex gain $[\beta_{\mathrm{R}},
\beta_{\mathrm{I}}]^T$) is strictly positive definite (`isEstimable`) and has full rank $2$. -/
theorem farField_2D_beamforming_witness :
    let pB : Fin 3 → ℝ := 0
    let pU : Fin 3 → ℝ := ![0, 0, 1]
    let dμΦ2D : Fin 2 → Fin 2 → Fin 2 → ℂ := fun a ↦
      farFieldDerivSourceEuler (1 : ℂ) 1 1 1 pB 0 ffBeamWitnessSB pU 0 ffBeamWitnessSU
        ffBeamWitnessF ffBeamWitnessX (if a = 0 then 1 else 2)
    let dμR := farFieldDerivBetaRe 1 1 1 pB 0 ffBeamWitnessSB pU 0 ffBeamWitnessSU
      ffBeamWitnessF ffBeamWitnessX
    let dμI := farFieldDerivBetaIm 1 1 1 pB 0 ffBeamWitnessSB pU 0 ffBeamWitnessSU
      ffBeamWitnessF ffBeamWitnessX
    let J := gaussianFIM 2 (Sum.elim dμΦ2D (fun b : Fin 2 ↦ if b = 0 then dμR else dμI))
    isEstimable (efim J) ∧ (efim J).rank = 2 := by
  dsimp only
  set dμΦ2D : Fin 2 → Fin 2 → Fin 2 → ℂ := fun a ↦
    farFieldDerivSourceEuler (1 : ℂ) 1 1 1 0 0 ffBeamWitnessSB ![0, 0, 1] 0 ffBeamWitnessSU
      ffBeamWitnessF ffBeamWitnessX (if a = 0 then 1 else 2)
  set dμR := farFieldDerivBetaRe 1 1 1 0 0 ffBeamWitnessSB ![0, 0, 1] 0 ffBeamWitnessSU
    ffBeamWitnessF ffBeamWitnessX
  set dμI := farFieldDerivBetaIm 1 1 1 0 0 ffBeamWitnessSB ![0, 0, 1] 0 ffBeamWitnessSU
    ffBeamWitnessF ffBeamWitnessX
  set dμAll : Fin 2 ⊕ Fin 2 → Fin 2 → Fin 2 → ℂ :=
    Sum.elim dμΦ2D (fun b : Fin 2 ↦ if b = 0 then dμR else dμI)
  obtain ⟨_, hlos, hexp, htx, _, hFx0, hFx1⟩ := ffBeam_geom_helpers
  obtain ⟨hdot1, hdot2⟩ := ffBeam_orient_dots
  have hrx0 : rxSteeringVec 1 0 ffBeamWitnessSU (unitLOS (0 : Fin 3 → ℝ) ![0, 0, 1]) 0 = 1 := by
    simp [rxSteeringVec_apply, localCoord_def, orientationMatrix_zero, hlos, ffBeamWitnessSU,
      dotProduct, Fin.sum_univ_three]
  have hd0_00 : dμΦ2D 0 0 0 = 0 := by
    simp only [dμΦ2D, farFieldDerivSourceEuler_apply, hrx0, htx, star_one, hexp, hFx0,
      ↓reduceIte]
    rw [dotProduct, Fin.sum_univ_three]
    simp only [farFieldP_def, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, one_mul, mul_one, mul_zero,
      add_zero, hdot1.1]
    norm_num
  have hd1_00 : dμΦ2D 1 0 0 = 0 := by
    simp only [dμΦ2D, farFieldDerivSourceEuler_apply, hrx0, htx, star_one, hexp, hFx0,
      one_ne_zero, ↓reduceIte]
    rw [dotProduct, Fin.sum_univ_three]
    simp only [farFieldP_def, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, one_mul, mul_one, mul_zero,
      add_zero, hdot2.1]
    norm_num
  have hdR_00 : dμR 0 0 = 1 := by
    simp only [dμR, farFieldDerivBetaRe_apply, hexp, hrx0, htx, star_one, hFx0, Fin.sum_univ_three,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  have hdI_00 : dμI 0 0 = Complex.I := by
    simp only [dμI, farFieldDerivBetaIm_apply]
    change Complex.I * dμR 0 0 = Complex.I
    rw [hdR_00, mul_one]
  have hd0_10 : dμΦ2D 0 1 0 = ((2 * Real.pi : ℝ) : ℂ) := by
    simp only [dμΦ2D, farFieldDerivSourceEuler_apply, hrx0, htx, star_one, hexp, hFx1,
      ↓reduceIte]
    rw [dotProduct, Fin.sum_univ_three]
    simp only [farFieldP_def, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, one_mul, mul_one, mul_zero, zero_add, hdot1.2.1, hdot1.2.2]
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hd1_10 : dμΦ2D 1 1 0 = Complex.I * ((2 * Real.pi : ℝ) : ℂ) := by
    simp only [dμΦ2D, farFieldDerivSourceEuler_apply, hrx0, htx, star_one, hexp, hFx1,
      one_ne_zero, ↓reduceIte]
    rw [dotProduct, Fin.sum_univ_three]
    simp only [farFieldP_def, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, one_mul, mul_one, mul_zero,
      zero_add, hdot2.2.1, hdot2.2.2]
    push_cast; ring
  have hJ_pd : (gaussianFIM 2 dμAll).PosDef := by
    refine gaussianFIM_posDef_of_inj (by norm_num) dμAll fun z hz ↦ ?_
    have h00 := hz 0 0
    have h10 := hz 1 0
    simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.isValue, dμAll, Sum.elim_inl,
      Sum.elim_inr, ↓reduceIte, one_ne_zero] at h00 h10
    rw [hd0_00, hd1_00, hdR_00, hdI_00] at h00
    have h00_re := congrArg Complex.re h00
    have h00_im := congrArg Complex.im h00
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im, Complex.I_re,
      Complex.I_im, mul_zero, add_zero, zero_add, sub_zero, mul_one] at h00_re h00_im
    have hz_r : z (Sum.inr 0) = 0 := h00_re
    have hz_i : z (Sum.inr 1) = 0 := h00_im
    rw [hd0_10, hd1_10, hz_r, hz_i] at h10
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at h10
    have h10_re := congrArg Complex.re h10
    have h10_im := congrArg Complex.im h10
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re,
      Complex.zero_im, zero_mul, sub_zero, mul_zero, add_zero, zero_add, one_mul] at h10_re h10_im
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hz_0 : z (Sum.inl 0) = 0 := (mul_eq_zero.mp h10_re).resolve_right h2pi
    have hz_1 : z (Sum.inl 1) = 0 := (mul_eq_zero.mp h10_im).resolve_right h2pi
    ext (i | j)
    · fin_cases i <;> simp [hz_0, hz_1]
    · fin_cases j <;> simp [hz_r, hz_i]
  exact isEstimable_efim_of_posDef (gaussianFIM 2 dμAll) hJ_pd

/-- Canonical complex-gain nuisance derivatives $[\beta_{\mathrm{R}}, \beta_{\mathrm{I}}]$ for
the joint 4D far-field beamforming witness ($N_B = 3, N_U = 3, T = 2$). -/
@[expose] def ffBeamJointBeta : Fin 2 → Fin 2 → Fin 3 → ℂ := fun b ↦
  if b = 0 then
    farFieldDerivBetaRe 1 1 1 0 0 ffBeamWitnessSB ![0, 0, 1] 0 ffBeamJointSU
      ffBeamWitnessF ffBeamWitnessX
  else
    farFieldDerivBetaIm 1 1 1 0 0 ffBeamWitnessSB ![0, 0, 1] 0 ffBeamJointSU
      ffBeamWitnessF ffBeamWitnessX

/-- Entrywise expansion of `ffBeamJointBeta`. -/
@[simp]
theorem ffBeamJointBeta_apply (b : Fin 2) :
    ffBeamJointBeta b =
      if b = 0 then
        farFieldDerivBetaRe 1 1 1 0 0 ffBeamWitnessSB ![0, 0, 1] 0 ffBeamJointSU
          ffBeamWitnessF ffBeamWitnessX
      else
        farFieldDerivBetaIm 1 1 1 0 0 ffBeamWitnessSB ![0, 0, 1] 0 ffBeamJointSU
          ffBeamWitnessF ffBeamWitnessX := rfl

private abbrev ffJointDμPU : Fin 2 → Fin 2 → Fin 3 → ℂ := fun a ↦
  farFieldDerivDestPos (1 : ℂ) 1 1 1 0 0 ffBeamWitnessSB ![0, 0, 1] 0 ffBeamJointSU
    ffBeamWitnessF ffBeamWitnessX (if a = 0 then 0 else 1)

private abbrev ffJointDμPB : Fin 2 → Fin 2 → Fin 3 → ℂ := fun a ↦
  farFieldDerivSourcePos (1 : ℂ) 1 1 1 0 0 ffBeamWitnessSB ![0, 0, 1] 0 ffBeamJointSU
    ffBeamWitnessF ffBeamWitnessX (if a = 0 then 0 else 1)

private abbrev ffJointDμΦU : Fin 2 → Fin 2 → Fin 3 → ℂ := fun a ↦
  farFieldDerivDestEuler (1 : ℂ) 1 1 1 0 0 ffBeamWitnessSB ![0, 0, 1] 0 ffBeamJointSU
    ffBeamWitnessF ffBeamWitnessX (if a = 0 then 1 else 2)

private abbrev ffJointDμΦB : Fin 2 → Fin 2 → Fin 3 → ℂ := fun a ↦
  farFieldDerivSourceEuler (1 : ℂ) 1 1 1 0 0 ffBeamWitnessSB ![0, 0, 1] 0 ffBeamJointSU
    ffBeamWitnessF ffBeamWitnessX (if a = 0 then 1 else 2)

private lemma ffJoint_pU_vals :
    (∀ u : Fin 3, ffJointDμPU 0 0 u =
      -Complex.I * ((2 * Real.pi : ℝ) : ℂ) * ((ffBeamJointSU u 0 : ℝ) : ℂ)) ∧
    (∀ u : Fin 3, ffJointDμPU 1 0 u =
      -Complex.I * ((2 * Real.pi : ℝ) : ℂ) * ((ffBeamJointSU u 1 : ℝ) : ℂ)) ∧
    ffJointDμPU 0 1 0 = -((2 * Real.pi : ℝ) : ℂ) ∧
    ffJointDμPU 1 1 0 = Complex.I * ((2 * Real.pi : ℝ) : ℂ) := by
  obtain ⟨hdist, hlos, hexp, htx, hrx, hFx0, hFx1⟩ := ffBeam_geom_helpers
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u
    simp only [ffJointDμPU, farFieldDerivDestPos_apply, hrx, htx, star_one, hexp, hFx0]
    rw [dotProduct, Fin.sum_univ_three]
    simp only [farFieldKDest_def, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, hdist, hlos,
      localCoord_def, orientationMatrix_zero, ffBeamWitnessSB, dotProduct, Fin.sum_univ_three,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.one_mulVec, Pi.sub_apply, Pi.single_apply]
    simp
  · intro u
    simp only [ffJointDμPU, farFieldDerivDestPos_apply, hrx, htx, star_one, hexp, hFx0]
    rw [dotProduct, Fin.sum_univ_three]
    simp only [farFieldKDest_def, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, hdist, hlos,
      localCoord_def, orientationMatrix_zero, ffBeamWitnessSB, dotProduct, Fin.sum_univ_three,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.one_mulVec, Pi.sub_apply, Pi.single_apply]
    simp
  · simp only [ffJointDμPU, farFieldDerivDestPos_apply, hrx, htx, star_one, hexp, hFx1]
    rw [dotProduct, Fin.sum_univ_three]
    simp only [farFieldKDest_def, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, hdist, hlos,
      localCoord_def, orientationMatrix_zero, ffBeamJointSU, ffBeamWitnessSB, dotProduct,
      Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.one_mulVec, Pi.sub_apply, Pi.single_apply]
    simp; ring_nf; rw [Complex.I_sq]; ring
  · simp only [ffJointDμPU, farFieldDerivDestPos_apply, hrx, htx, star_one, hexp, hFx1]
    rw [dotProduct, Fin.sum_univ_three]
    simp only [farFieldKDest_def, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, hdist, hlos,
      localCoord_def, orientationMatrix_zero, ffBeamJointSU, ffBeamWitnessSB, dotProduct,
      Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.one_mulVec, Pi.sub_apply, Pi.single_apply]
    simp

private lemma ffJoint_beta_vals (u : Fin 3) :
    farFieldDerivBetaRe 1 1 1 0 0 ffBeamWitnessSB ![0, 0, 1] 0 ffBeamJointSU
      ffBeamWitnessF ffBeamWitnessX 0 u = 1 ∧
    farFieldDerivBetaIm 1 1 1 0 0 ffBeamWitnessSB ![0, 0, 1] 0 ffBeamJointSU
      ffBeamWitnessF ffBeamWitnessX 0 u = Complex.I := by
  obtain ⟨_, _, hexp, htx, hrx, hFx0, _⟩ := ffBeam_geom_helpers
  have hR : farFieldDerivBetaRe 1 1 1 0 0 ffBeamWitnessSB ![0, 0, 1] 0 ffBeamJointSU
      ffBeamWitnessF ffBeamWitnessX 0 u = 1 := by
    simp only [farFieldDerivBetaRe_apply, hexp, hrx, htx, star_one, hFx0, Fin.sum_univ_three,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  refine ⟨hR, ?_⟩
  simp only [farFieldDerivBetaIm_apply, hR, mul_one]

private lemma ffBeamJoint_caseII_posDef :
    (gaussianFIM 2 (Sum.elim (Sum.elim ffJointDμPU ffJointDμΦB) ffBeamJointBeta)).PosDef := by
  set dμpU := ffJointDμPU
  set dμΦB := ffJointDμΦB
  set dμAll : (Fin 2 ⊕ Fin 2) ⊕ Fin 2 → Fin 2 → Fin 3 → ℂ :=
    Sum.elim (Sum.elim dμpU dμΦB) ffBeamJointBeta
  obtain ⟨_, _, hexp, htx, hrx, hFx0, hFx1⟩ := ffBeam_geom_helpers
  obtain ⟨hdot1, hdot2⟩ := ffBeam_orient_dots
  obtain ⟨hpU0_0, hpU1_0, hpU0_10, hpU1_10⟩ := ffJoint_pU_vals
  have hΦB0_0 : ∀ u : Fin 3, dμΦB 0 0 u = 0 := fun u ↦ by
    simp only [dμΦB, farFieldDerivSourceEuler_apply, hrx, htx, star_one, hexp, hFx0, ↓reduceIte]
    rw [dotProduct, Fin.sum_univ_three]
    simp only [farFieldP_def, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, one_mul, mul_one, mul_zero,
      add_zero, hdot1.1]
    norm_num
  have hΦB1_0 : ∀ u : Fin 3, dμΦB 1 0 u = 0 := fun u ↦ by
    simp only [dμΦB, farFieldDerivSourceEuler_apply, hrx, htx, star_one, hexp, hFx0,
      one_ne_zero, ↓reduceIte]
    rw [dotProduct, Fin.sum_univ_three]
    simp only [farFieldP_def, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, one_mul, mul_one, mul_zero,
      add_zero, hdot2.1]
    norm_num
  have hΦB0_10 : dμΦB 0 1 0 = ((2 * Real.pi : ℝ) : ℂ) := by
    simp only [dμΦB, farFieldDerivSourceEuler_apply, hrx, htx, star_one, hexp, hFx1, ↓reduceIte]
    rw [dotProduct, Fin.sum_univ_three]
    simp only [farFieldP_def, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, one_mul, mul_one, mul_zero, zero_add, hdot1.2.1, hdot1.2.2]
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hΦB1_10 : dμΦB 1 1 0 = Complex.I * ((2 * Real.pi : ℝ) : ℂ) := by
    simp only [dμΦB, farFieldDerivSourceEuler_apply, hrx, htx, star_one, hexp, hFx1,
      one_ne_zero, ↓reduceIte]
    rw [dotProduct, Fin.sum_univ_three]
    simp only [farFieldP_def, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, one_mul, mul_one, mul_zero,
      zero_add, hdot2.2.1, hdot2.2.2]
    push_cast; ring
  refine gaussianFIM_posDef_of_inj (by norm_num) dμAll fun z hz ↦ ?_
  have h00 := hz 0 0
  have h01 := hz 0 1
  have h02 := hz 0 2
  have h10 := hz 1 0
  simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.isValue, dμAll, Sum.elim_inl,
    Sum.elim_inr, ffBeamJointBeta_apply, ↓reduceIte, one_ne_zero] at h00 h01 h02 h10
  dsimp only [dμpU] at h00 h01 h02 h10
  rw [hpU0_0 0, hpU1_0 0, hΦB0_0 0, hΦB1_0 0,
    (ffJoint_beta_vals 0).1, (ffJoint_beta_vals 0).2] at h00
  rw [hpU0_0 1, hpU1_0 1, hΦB0_0 1, hΦB1_0 1,
    (ffJoint_beta_vals 1).1, (ffJoint_beta_vals 1).2] at h01
  rw [hpU0_0 2, hpU1_0 2, hΦB0_0 2, hΦB1_0 2,
    (ffJoint_beta_vals 2).1, (ffJoint_beta_vals 2).2] at h02
  have hSU : ffBeamJointSU 0 0 = 0 ∧ ffBeamJointSU 0 1 = 0 ∧ ffBeamJointSU 1 0 = 1 ∧
      ffBeamJointSU 1 1 = 0 ∧ ffBeamJointSU 2 0 = 0 ∧ ffBeamJointSU 2 1 = 1 := by
    simp [ffBeamJointSU]
  rw [hSU.1, hSU.2.1] at h00
  rw [hSU.2.2.1, hSU.2.2.2.1] at h01
  rw [hSU.2.2.2.2.1, hSU.2.2.2.2.2] at h02
  have hr : z (Sum.inr 0) = 0 := by simpa using congrArg Complex.re h00
  have hi : z (Sum.inr 1) = 0 := by simpa using congrArg Complex.im h00
  rw [hr, hi] at h01 h02 h10
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hp0 : z (Sum.inl (Sum.inl 0)) = 0 := by
    have h := congrArg Complex.im h01
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.neg_im, Complex.I_im, Complex.ofReal_one, Complex.ofReal_zero,
      mul_zero, zero_mul, add_zero, zero_add, mul_one] at h
    simpa [h2pi] using h
  have hp1 : z (Sum.inl (Sum.inl 1)) = 0 := by
    have h := congrArg Complex.im h02
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.neg_im, Complex.I_im, Complex.ofReal_one, Complex.ofReal_zero,
      mul_zero, zero_mul, add_zero, zero_add, mul_one] at h
    simpa [h2pi] using h
  rw [hpU0_10, hpU1_10, hΦB0_10, hΦB1_10, hp0, hp1] at h10
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at h10
  have hb1 : z (Sum.inl (Sum.inr 0)) = 0 := by
    have h := congrArg Complex.re h10
    simpa [mul_eq_zero, h2pi] using h
  have hb2 : z (Sum.inl (Sum.inr 1)) = 0 := by
    have h := congrArg Complex.im h10
    simpa [mul_eq_zero, h2pi] using h
  ext ((i | j) | b)
  · fin_cases i <;> simp [hp0, hp1]
  · fin_cases j <;> simp [hb1, hb2]
  · fin_cases b <;> simp [hr, hi]

private lemma ffBeamJoint_caseI_posDef :
    (gaussianFIM 2 (Sum.elim (Sum.elim ffJointDμPU ffJointDμΦU) ffBeamJointBeta)).PosDef := by
  set dμpU := ffJointDμPU
  set dμΦU := ffJointDμΦU
  set dμAll : (Fin 2 ⊕ Fin 2) ⊕ Fin 2 → Fin 2 → Fin 3 → ℂ :=
    Sum.elim (Sum.elim dμpU dμΦU) ffBeamJointBeta
  obtain ⟨_, hlos, hexp, htx, hrx, hFx0, _⟩ := ffBeam_geom_helpers
  obtain ⟨hpU0_0, hpU1_0, hpU0_10, hpU1_10⟩ := ffJoint_pU_vals
  have hdu0 : ∀ u : Fin 3, (orientationMatrixDeriv 0 1 *ᵥ ffBeamJointSU u) ⬝ᵥ ![0, 0, 1] =
      -(ffBeamJointSU u 0) := fun u ↦ by
    fin_cases u <;>
      simp [orientationMatrixDeriv_def, TauCeti.crossProductMatrix_apply, ffBeamJointSU,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hdu1 : ∀ u : Fin 3, (orientationMatrixDeriv 0 2 *ᵥ ffBeamJointSU u) ⬝ᵥ ![0, 0, 1] =
      ffBeamJointSU u 1 := fun u ↦ by
    fin_cases u <;>
      simp [orientationMatrixDeriv_def, TauCeti.crossProductMatrix_apply, ffBeamJointSU,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hΦU0_0 : ∀ u : Fin 3, dμΦU 0 0 u =
      Complex.I * ((2 * Real.pi : ℝ) : ℂ) * ((ffBeamJointSU u 0 : ℝ) : ℂ) := fun u ↦ by
    simp only [dμΦU, farFieldDerivDestEuler_apply, farFieldPtilde_def, Matrix.mulVec_diagonal,
      hrx, htx, star_one, hexp, hFx0, ↓reduceIte]
    simp only [hlos, hdu0 u, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_one,
      one_mul, add_zero, div_one]
    push_cast; ring
  have hΦU1_0 : ∀ u : Fin 3, dμΦU 1 0 u =
      -Complex.I * ((2 * Real.pi : ℝ) : ℂ) * ((ffBeamJointSU u 1 : ℝ) : ℂ) := fun u ↦ by
    simp only [dμΦU, farFieldDerivDestEuler_apply, farFieldPtilde_def, Matrix.mulVec_diagonal,
      hrx, htx, star_one, hexp, hFx0, one_ne_zero, ↓reduceIte]
    simp only [hlos, hdu1 u, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_one,
      one_mul, add_zero, div_one]
  refine gaussianFIM_posDef_of_inj (by norm_num) dμAll fun z hz ↦ ?_
  have h00 := hz 0 0
  have h01 := hz 0 1
  have h02 := hz 0 2
  have h10 := hz 1 0
  simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.isValue, dμAll, Sum.elim_inl,
    Sum.elim_inr, ffBeamJointBeta_apply, ↓reduceIte, one_ne_zero] at h00 h01 h02 h10
  dsimp only [dμpU] at h00 h01 h02 h10
  rw [hpU0_0 0, hpU1_0 0, hΦU0_0 0, hΦU1_0 0,
    (ffJoint_beta_vals 0).1, (ffJoint_beta_vals 0).2] at h00
  rw [hpU0_0 1, hpU1_0 1, hΦU0_0 1, hΦU1_0 1,
    (ffJoint_beta_vals 1).1, (ffJoint_beta_vals 1).2] at h01
  rw [hpU0_0 2, hpU1_0 2, hΦU0_0 2, hΦU1_0 2,
    (ffJoint_beta_vals 2).1, (ffJoint_beta_vals 2).2] at h02
  have hSU : ffBeamJointSU 0 0 = 0 ∧ ffBeamJointSU 0 1 = 0 ∧ ffBeamJointSU 1 0 = 1 ∧
      ffBeamJointSU 1 1 = 0 ∧ ffBeamJointSU 2 0 = 0 ∧ ffBeamJointSU 2 1 = 1 := by
    simp [ffBeamJointSU]
  rw [hSU.1, hSU.2.1] at h00
  rw [hSU.2.2.1, hSU.2.2.2.1] at h01
  rw [hSU.2.2.2.2.1, hSU.2.2.2.2.2] at h02
  have hr : z (Sum.inr 0) = 0 := by simpa using congrArg Complex.re h00
  have hi : z (Sum.inr 1) = 0 := by simpa using congrArg Complex.im h00
  rw [hr, hi] at h01 h02 h10
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hu1 : z (Sum.inl (Sum.inr 0)) = z (Sum.inl (Sum.inl 0)) := by
    have h := congrArg Complex.im h01
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.neg_im, Complex.I_im, Complex.I_re, Complex.ofReal_one, Complex.ofReal_zero,
      Complex.zero_im, mul_zero, zero_mul, add_zero, zero_add, mul_one] at h
    have h' : 2 * Real.pi * (z (Sum.inl (Sum.inr 0)) - z (Sum.inl (Sum.inl 0))) = 0 := by
      linear_combination h
    linarith [(mul_eq_zero.mp h').resolve_left h2pi]
  have hu2 : z (Sum.inl (Sum.inr 1)) = -z (Sum.inl (Sum.inl 1)) := by
    have h := congrArg Complex.im h02
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.neg_im, Complex.I_im, Complex.ofReal_one, Complex.ofReal_zero,
      Complex.zero_im, mul_zero, zero_mul, add_zero, zero_add, mul_one] at h
    have h' : 2 * Real.pi * (z (Sum.inl (Sum.inr 1)) + z (Sum.inl (Sum.inl 1))) = 0 := by
      linear_combination -h
    linarith [(mul_eq_zero.mp h').resolve_left h2pi]
  have hΦU0_10 : dμΦU 0 1 0 = 0 := by
    simp only [dμΦU, farFieldDerivDestEuler_apply, farFieldPtilde_def, Matrix.mulVec_diagonal,
      hlos, hdu0 0, ↓reduceIte]
    simp [ffBeamJointSU]
  have hΦU1_10 : dμΦU 1 1 0 = 0 := by
    simp only [dμΦU, farFieldDerivDestEuler_apply, farFieldPtilde_def, Matrix.mulVec_diagonal,
      hlos, hdu1 0, one_ne_zero, ↓reduceIte]
    simp [ffBeamJointSU]
  rw [hpU0_10, hpU1_10, hΦU0_10, hΦU1_10] at h10
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at h10
  have hp0 : z (Sum.inl (Sum.inl 0)) = 0 := by
    have h := congrArg Complex.re h10
    simpa [mul_eq_zero, h2pi] using h
  have hp1 : z (Sum.inl (Sum.inl 1)) = 0 := by
    have h := congrArg Complex.im h10
    simpa [mul_eq_zero, h2pi] using h
  rw [hp0] at hu1
  rw [hp1] at hu2
  ext ((i | j) | b)
  · fin_cases i <;> simp [hp0, hp1]
  · fin_cases j <;> simp [hu1, hu2]
  · fin_cases b <;> simp [hr, hi]

private lemma ffBeamJoint_posDef_of_destPos (dμΦ : Fin 2 → Fin 2 → Fin 3 → ℂ)
    (hpd : (gaussianFIM 2 (Sum.elim (Sum.elim ffJointDμPU dμΦ) ffBeamJointBeta)).PosDef) :
    (gaussianFIM 2 (Sum.elim (Sum.elim ffJointDμPB dμΦ) ffBeamJointBeta)).PosDef := by
  refine gaussianFIM_posDef_of_inj (by norm_num) _ fun z hz ↦ ?_
  let z' : (Fin 2 ⊕ Fin 2) ⊕ Fin 2 → ℝ := fun
    | Sum.inl (Sum.inl a) => -(z (Sum.inl (Sum.inl a)))
    | Sum.inl (Sum.inr j) => z (Sum.inl (Sum.inr j))
    | Sum.inr b => z (Sum.inr b)
  have hz' : ∀ t u, ∑ i, (z' i : ℂ) *
      Sum.elim (Sum.elim ffJointDμPU dμΦ) ffBeamJointBeta i t u = 0 := by
    intro t u
    have hneg : ∀ a : Fin 2, ffJointDμPU a t u = -(ffJointDμPB a t u) := by
      intro a
      simp only [ffJointDμPU, ffJointDμPB, farFieldDerivSourcePos_apply,
        farFieldDerivDestPos_apply, farFieldKSource_def, Matrix.neg_mulVec, dotProduct_neg,
        mul_neg, neg_neg]
    have hz0 := hz t u
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, z'] at hz0 ⊢
    simp_rw [hneg, Complex.ofReal_neg, neg_mul_neg]
    exact hz0
  have hz'_eq : z' = 0 := by
    by_contra hne
    have hz'F : Finsupp.equivFunOnFinite.symm z' ≠ 0 := fun h0 ↦
      hne (by simpa using congrArg DFunLike.coe h0)
    have hpos := hpd.2 hz'F
    rw [gaussianFIM_finsupp_quadForm_eq] at hpos
    simp [hz'] at hpos
  ext ((a | j) | b)
  · have h := congr_fun hz'_eq (Sum.inl (Sum.inl a))
    simpa [z'] using h
  · exact congr_fun hz'_eq (Sum.inl (Sum.inr j))
  · exact congr_fun hz'_eq (Sum.inr b)

/-- **Far-Field Joint Case I ($[\mathbf{p}_U, \mathbf{\Phi}_U]$) 4D Achievability Witness
(`main.tex` Section II-B & Table 1)**:
With $N_B = 3, N_U = 3, T = 2$ and time-varying beamforming `ffBeamWitnessF`, the $4 \times 4$
EFIM of $(p_{U,0}, p_{U,1}, \Phi_{U,1}, \Phi_{U,2})$ (with unknown complex gain
$\boldsymbol{\beta}$) is strictly positive definite (`isEstimable`) and has full rank $4$. -/
theorem farField_joint_2D_caseI_witness :
    let dμpU : Fin 2 → Fin 2 → Fin 3 → ℂ := fun a ↦
      farFieldDerivDestPos (1 : ℂ) 1 1 1 0 0 ffBeamWitnessSB ![0, 0, 1] 0 ffBeamJointSU
        ffBeamWitnessF ffBeamWitnessX (if a = 0 then 0 else 1)
    let dμΦU : Fin 2 → Fin 2 → Fin 3 → ℂ := fun a ↦
      farFieldDerivDestEuler (1 : ℂ) 1 1 1 0 0 ffBeamWitnessSB ![0, 0, 1] 0 ffBeamJointSU
        ffBeamWitnessF ffBeamWitnessX (if a = 0 then 1 else 2)
    let J := gaussianFIM 2 (Sum.elim (Sum.elim dμpU dμΦU) ffBeamJointBeta)
    isEstimable (efim J) ∧ (efim J).rank = 4 :=
  isEstimable_efim_of_posDef _ ffBeamJoint_caseI_posDef

/-- **Far-Field Joint Case II ($[\mathbf{p}_U, \mathbf{\Phi}_B]$) 4D Achievability Witness
(`main.tex` Section II-B & Table 1)**:
With $N_B = 3, N_U = 3, T = 2$ and time-varying beamforming `ffBeamWitnessF`, the $4 \times 4$
EFIM of $(p_{U,0}, p_{U,1}, \Phi_{B,1}, \Phi_{B,2})$ (with unknown complex gain
$\boldsymbol{\beta}$) is strictly positive definite (`isEstimable`) and has full rank $4$. -/
theorem farField_joint_2D_caseII_witness :
    let dμpU : Fin 2 → Fin 2 → Fin 3 → ℂ := fun a ↦
      farFieldDerivDestPos (1 : ℂ) 1 1 1 0 0 ffBeamWitnessSB ![0, 0, 1] 0 ffBeamJointSU
        ffBeamWitnessF ffBeamWitnessX (if a = 0 then 0 else 1)
    let dμΦB : Fin 2 → Fin 2 → Fin 3 → ℂ := fun a ↦
      farFieldDerivSourceEuler (1 : ℂ) 1 1 1 0 0 ffBeamWitnessSB ![0, 0, 1] 0 ffBeamJointSU
        ffBeamWitnessF ffBeamWitnessX (if a = 0 then 1 else 2)
    let J := gaussianFIM 2 (Sum.elim (Sum.elim dμpU dμΦB) ffBeamJointBeta)
    isEstimable (efim J) ∧ (efim J).rank = 4 :=
  isEstimable_efim_of_posDef _ ffBeamJoint_caseII_posDef

/-- **Far-Field Joint Case III ($[\mathbf{p}_B, \mathbf{\Phi}_U]$) 4D Achievability Witness
(`main.tex` Section II-B & Table 1)**:
Because $\nabla_{\mathbf{p}_B} \boldsymbol{\mu}_t^{\mathrm{FF}} = -\nabla_{\mathbf{p}_U}
\boldsymbol{\mu}_t^{\mathrm{FF}}$, the $4 \times 4$ EFIM of $(p_{B,0}, p_{B,1}, \Phi_{U,1},
\Phi_{U,2})$ with unknown $\boldsymbol{\beta}$ is strictly positive definite and has rank $4$. -/
theorem farField_joint_2D_caseIII_witness :
    let dμpB : Fin 2 → Fin 2 → Fin 3 → ℂ := fun a ↦
      farFieldDerivSourcePos (1 : ℂ) 1 1 1 0 0 ffBeamWitnessSB ![0, 0, 1] 0 ffBeamJointSU
        ffBeamWitnessF ffBeamWitnessX (if a = 0 then 0 else 1)
    let dμΦU : Fin 2 → Fin 2 → Fin 3 → ℂ := fun a ↦
      farFieldDerivDestEuler (1 : ℂ) 1 1 1 0 0 ffBeamWitnessSB ![0, 0, 1] 0 ffBeamJointSU
        ffBeamWitnessF ffBeamWitnessX (if a = 0 then 1 else 2)
    let J := gaussianFIM 2 (Sum.elim (Sum.elim dμpB dμΦU) ffBeamJointBeta)
    isEstimable (efim J) ∧ (efim J).rank = 4 :=
  isEstimable_efim_of_posDef _
    (ffBeamJoint_posDef_of_destPos ffJointDμΦU ffBeamJoint_caseI_posDef)

/-- **Far-Field Joint Case IV ($[\mathbf{p}_B, \mathbf{\Phi}_B]$) 4D Achievability Witness
(`main.tex` Section II-B & Table 1)**:
With $N_B = 3, N_U = 3, T = 2$ and time-varying beamforming `ffBeamWitnessF`, the $4 \times 4$
EFIM of $(p_{B,0}, p_{B,1}, \Phi_{B,1}, \Phi_{B,2})$ with unknown $\boldsymbol{\beta}$ is
strictly positive definite (`isEstimable`) and has rank $4$. -/
theorem farField_joint_2D_caseIV_witness :
    let dμpB : Fin 2 → Fin 2 → Fin 3 → ℂ := fun a ↦
      farFieldDerivSourcePos (1 : ℂ) 1 1 1 0 0 ffBeamWitnessSB ![0, 0, 1] 0 ffBeamJointSU
        ffBeamWitnessF ffBeamWitnessX (if a = 0 then 0 else 1)
    let dμΦB : Fin 2 → Fin 2 → Fin 3 → ℂ := fun a ↦
      farFieldDerivSourceEuler (1 : ℂ) 1 1 1 0 0 ffBeamWitnessSB ![0, 0, 1] 0 ffBeamJointSU
        ffBeamWitnessF ffBeamWitnessX (if a = 0 then 1 else 2)
    let J := gaussianFIM 2 (Sum.elim (Sum.elim dμpB dμΦB) ffBeamJointBeta)
    isEstimable (efim J) ∧ (efim J).rank = 4 :=
  isEstimable_efim_of_posDef _
    (ffBeamJoint_posDef_of_destPos ffJointDμΦB ffBeamJoint_caseII_posDef)

/-- **Far-Field 2D Destination Position Achievability Witness (`main.tex` Table 1)**:
The $2 \times 2$ EFIM of $(p_{U,0}, p_{U,1})$ with unknown $\boldsymbol{\beta}$ achieves
full rank $2$ (`isEstimable`). -/
theorem farField_destPos_2D_beamforming_witness :
    let dμpU : Fin 2 → Fin 2 → Fin 3 → ℂ := fun a ↦
      farFieldDerivDestPos (1 : ℂ) 1 1 1 0 0 ffBeamWitnessSB ![0, 0, 1] 0 ffBeamJointSU
        ffBeamWitnessF ffBeamWitnessX (if a = 0 then 0 else 1)
    let J := gaussianFIM 2 (Sum.elim dμpU ffBeamJointBeta)
    isEstimable (efim J) ∧ (efim J).rank = 2 := by
  let f : Fin 2 ⊕ Fin 2 → (Fin 2 ⊕ Fin 2) ⊕ Fin 2 := fun
    | Sum.inl a => Sum.inl (Sum.inl a)
    | Sum.inr b => Sum.inr b
  have hf : Function.Injective f := by
    rintro (a | b) (c | d) h <;> simp_all [f]
  have hsub := isEstimable_submatrix_efim_of_posDef ffBeamJoint_caseI_posDef f hf
  have hJ : gaussianFIM 2 (Sum.elim ffJointDμPU ffBeamJointBeta) =
      (gaussianFIM 2 (Sum.elim (Sum.elim ffJointDμPU ffJointDμΦU) ffBeamJointBeta)).submatrix
        f f := by
    ext (a | b) (c | d) <;> simp [f, Matrix.submatrix_apply, gaussianFIM_apply]
  change isEstimable (efim (gaussianFIM 2 (Sum.elim ffJointDμPU ffBeamJointBeta))) ∧ _
  rw [hJ]
  exact hsub

/-- **Far-Field 2D Destination Orientation Achievability Witness (`main.tex` Table 1)**:
The $2 \times 2$ EFIM of $(\Phi_{U,1}, \Phi_{U,2})$ with unknown $\boldsymbol{\beta}$ achieves
full rank $2$ (`isEstimable`). -/
theorem farField_destOrientation_2D_beamforming_witness :
    let dμΦU : Fin 2 → Fin 2 → Fin 3 → ℂ := fun a ↦
      farFieldDerivDestEuler (1 : ℂ) 1 1 1 0 0 ffBeamWitnessSB ![0, 0, 1] 0 ffBeamJointSU
        ffBeamWitnessF ffBeamWitnessX (if a = 0 then 1 else 2)
    let J := gaussianFIM 2 (Sum.elim dμΦU ffBeamJointBeta)
    isEstimable (efim J) ∧ (efim J).rank = 2 := by
  let f : Fin 2 ⊕ Fin 2 → (Fin 2 ⊕ Fin 2) ⊕ Fin 2 := fun
    | Sum.inl a => Sum.inl (Sum.inr a)
    | Sum.inr b => Sum.inr b
  have hf : Function.Injective f := by
    rintro (a | b) (c | d) h <;> simp_all [f]
  have hsub := isEstimable_submatrix_efim_of_posDef ffBeamJoint_caseI_posDef f hf
  have hJ : gaussianFIM 2 (Sum.elim ffJointDμΦU ffBeamJointBeta) =
      (gaussianFIM 2 (Sum.elim (Sum.elim ffJointDμPU ffJointDμΦU) ffBeamJointBeta)).submatrix
        f f := by
    ext (a | b) (c | d) <;> simp [f, Matrix.submatrix_apply, gaussianFIM_apply]
  change isEstimable (efim (gaussianFIM 2 (Sum.elim ffJointDμΦU ffBeamJointBeta))) ∧ _
  rw [hJ]
  exact hsub

/-- **Far-Field 2D Source Position Achievability Witness (`main.tex` Table 1)**:
The $2 \times 2$ EFIM of $(p_{B,0}, p_{B,1})$ with unknown $\boldsymbol{\beta}$ achieves
full rank $2$ (`isEstimable`). -/
theorem farField_sourcePos_2D_beamforming_witness :
    let dμpB : Fin 2 → Fin 2 → Fin 3 → ℂ := fun a ↦
      farFieldDerivSourcePos (1 : ℂ) 1 1 1 0 0 ffBeamWitnessSB ![0, 0, 1] 0 ffBeamJointSU
        ffBeamWitnessF ffBeamWitnessX (if a = 0 then 0 else 1)
    let J := gaussianFIM 2 (Sum.elim dμpB ffBeamJointBeta)
    isEstimable (efim J) ∧ (efim J).rank = 2 := by
  let f : Fin 2 ⊕ Fin 2 → (Fin 2 ⊕ Fin 2) ⊕ Fin 2 := fun
    | Sum.inl a => Sum.inl (Sum.inl a)
    | Sum.inr b => Sum.inr b
  have hf : Function.Injective f := by
    rintro (a | b) (c | d) h <;> simp_all [f]
  have hpd := ffBeamJoint_posDef_of_destPos ffJointDμΦU ffBeamJoint_caseI_posDef
  have hsub := isEstimable_submatrix_efim_of_posDef hpd f hf
  have hJ : gaussianFIM 2 (Sum.elim ffJointDμPB ffBeamJointBeta) =
      (gaussianFIM 2 (Sum.elim (Sum.elim ffJointDμPB ffJointDμΦU) ffBeamJointBeta)).submatrix
        f f := by
    ext (a | b) (c | d) <;> simp [f, Matrix.submatrix_apply, gaussianFIM_apply]
  change isEstimable (efim (gaussianFIM 2 (Sum.elim ffJointDμPB ffBeamJointBeta))) ∧ _
  rw [hJ]
  exact hsub

end Papers.arxiv_2307_00078
