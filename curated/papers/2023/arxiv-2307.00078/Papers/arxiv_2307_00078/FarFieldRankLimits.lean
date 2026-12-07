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
# Far-Field $3 \times 3$ Localization Limits and Appendix A Unestimability

Formalizes the single-parameter far-field theoretical limits of `arXiv:2307.00078v1`
(Section II-B, Section IV Table 1, Section V, and Appendix A, `lines 714–737`):

1. **Appendix A Theorem (`farField_sourceOrientation_efim_eq_zero`)**: Under the far-field model
   with any time-invariant transmit beam $\mathbf{F}_t \mathbf{x}_t = \mathbf{w}$ satisfying
   $\mathbf{a}_{BU}^H \mathbf{w} \neq 0$, the $3 \times 3$ source-orientation EFIM
   $\mathbf{J}_{\mathbf{\Phi}_B}^{\mathrm{e}}$ (with nuisance parameters
   $[\beta_{\mathrm{R}}, \beta_{\mathrm{I}}]^T$) vanishes identically, so $\mathbf{\Phi}_B$
   cannot be estimated without beamforming.
2. **Far-Field 2D Orientation Rank Limits (`farField_sourceOrientation_efim_rank_le_two`,
   `farField_destOrientation_efim_rank_le_two`)**: Even with arbitrary time-varying beamforming
   $\mathbf{F}_t$, the $3 \times 3$ source and destination orientation EFIMs have rank at most $2$
   (never 3D estimable) because passive rotation around the line-of-sight axis
   $\mathbf{\Delta}_{BU}$ annihilates all signal derivatives.
3. **Far-Field 2D Position Rank Limits (`farField_destPos_efim_rank_le_two`,
   `farField_sourcePos_efim_rank_le_two`)**: Even with arbitrary time-varying beamforming
   $\mathbf{F}_t$, the radial line-of-sight derivative is collinear with the unknown complex
   path-gain derivative, forcing $\mathbf{J}_{\mathbf{p}_U}^{\mathrm{e}}\mathbf{\Delta}_{BU} = 0$,
   $\mathbf{J}_{\mathbf{p}_B}^{\mathrm{e}}\mathbf{\Delta}_{BU} = 0$, and EFIM rank at most $2$.

## Main declarations

- `Papers.arxiv_2307_00078.farField_sourceOrientation_efim_eq_zero`,
  `Papers.arxiv_2307_00078.farField_sourceOrientation_efim_eq_zero_of_identity`: Appendix A
  vanishing of $\mathbf{J}_{\mathbf{\Phi}_B}^{\mathrm{e}}$ under time-invariant / identity
  beamforming with non-null array response $\mathbf{a}_{BU}^H \mathbf{w} \neq 0$.
- `Papers.arxiv_2307_00078.farField_sourceOrientation_not_isEstimable`,
  `Papers.arxiv_2307_00078.farField_sourceOrientation_not_isEstimable_of_identity`: unconditional
  unestimability (`¬ isEstimable`) and rank ceiling `≤ 2` of
  $\mathbf{J}_{\mathbf{\Phi}_B}^{\mathrm{e}}$ without requiring the non-null array-response
  condition $\mathbf{a}_{BU}^H \mathbf{w} \neq 0$.
- `Papers.arxiv_2307_00078.exists_farFieldSourceEuler_linDep`,
  `Papers.arxiv_2307_00078.exists_farFieldDestEuler_linDep`: passive-rotation linear
  dependence of far-field Euler-angle signal derivatives.
- `Papers.arxiv_2307_00078.farField_sourceOrientation_efim_rank_le_two`,
  `Papers.arxiv_2307_00078.farField_destOrientation_efim_rank_le_two`: far-field 2D rank
  ceilings on $3 \times 3$ orientation EFIMs under arbitrary beamforming.
- `Papers.arxiv_2307_00078.farFieldDestPos_radial_collinear`,
  `Papers.arxiv_2307_00078.farField_destPos_efim_rank_le_two`,
  `Papers.arxiv_2307_00078.farField_sourcePos_efim_rank_le_two`: radial collinearity and
  far-field 2D rank ceilings on $3 \times 3$ position EFIMs under arbitrary beamforming.

## Source correspondence

- `main.tex` Section II-B (`lines 519–524`), Section IV
  (`Table 1`, `lines 670–710`), Section V (`lines 711–712`), and Appendix A
  (Eq. `(11)`, `lines 714–737`).
-/

public section

noncomputable section

namespace Papers.arxiv_2307_00078

open Complex Real Matrix

/-! ### 1. Appendix A: Far-Field Source Orientation Unestimability Without Beamforming -/

/-- **Appendix A Theorem (`main.tex` lines 714–737)**:
Under the far-field propagation model with any time-invariant transmit beam
$\mathbf{F}_t \mathbf{x}_t = \mathbf{w}$ across $T$ transmissions satisfying non-null array
response $\mathbf{a}_{BU}^H \mathbf{w} \neq 0$, the $3 \times 3$ source-orientation EFIM
$\mathbf{J}_{\mathbf{\Phi}_B}^{\mathrm{e}}$ (with nuisance parameters
$[\beta_{\mathrm{R}}, \beta_{\mathrm{I}}]^T$) vanishes identically. Consequently,
$\mathbf{J}_{\mathbf{\Phi}_B}^{\mathrm{e}}$ is not positive definite (`¬ isEstimable`), so the
$\mathbf{\Phi}_B$ cannot be estimated without beamforming in the far-field. The hypothesis `hbeam`
($\mathbf{a}_{BU}^H \mathbf{w} \neq 0$) is omitted in `main.tex` Appendix A (`Eq. (11)`), but is
mathematically required for $[\mathbf{J}_{\beta_{\mathrm{R}}}]^{-1}$ to exist and for
$\mathbf{J}_{\mathbf{\Phi}_B}^{\mathrm{e}} = \mathbf{0}$ (when $\mathbf{a}_{BU}^H \mathbf{w} = 0$,
$\mathbf{J}_{\mathbf{\Phi}_B}^{\mathrm{e}}$ can be nonzero; see
`erratum_appendixA_null_beam_efim_ne_zero`, while `¬ isEstimable (efim J)` still holds
unconditionally by `farField_sourceOrientation_not_isEstimable`). -/
theorem farField_sourceOrientation_efim_eq_zero {NB NU ND T : ℕ} (σSq : ℝ) (β : ℂ) (fc c lam : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (F : Fin T → Matrix (Fin NB) (Fin ND) ℂ) (x : Fin T → Fin ND → ℂ)
    (w : Fin NB → ℂ) (hw : ∀ t : Fin T, F t *ᵥ x t = w)
    (hbeam : ∑ b : Fin NB, star (txSteeringVec lam ΦB tildeSB (unitLOS pB pU) b) * w b ≠ 0) :
    let dμΦ := farFieldDerivSourceEuler β fc c lam pB ΦB tildeSB pU ΦU tildeSU F x
    let dμR := farFieldDerivBetaRe fc c lam pB ΦB tildeSB pU ΦU tildeSU F x
    let dμI := farFieldDerivBetaIm fc c lam pB ΦB tildeSB pU ΦU tildeSU F x
    let J := gaussianFIM σSq (Sum.elim dμΦ (fun b : Fin 2 ↦ if b = 0 then dμR else dμI))
    efim J = 0 ∧ ¬ isEstimable (efim J) := by
  dsimp only
  set S0 : ℂ := ∑ b : Fin NB, star (txSteeringVec lam ΦB tildeSB (unitLOS pB pU) b) * w b
  set α : Fin 3 → ℂ := fun k ↦
    (β * ∑ b : Fin NB, star (txSteeringVec lam ΦB tildeSB (unitLOS pB pU) b) *
      (farFieldP lam pB ΦB tildeSB pU k *ᵥ w) b) / S0
  have hcol : ∀ (k : Fin 3) (t : Fin T) (u : Fin NU),
      farFieldDerivSourceEuler β fc c lam pB ΦB tildeSB pU ΦU tildeSU F x k t u =
      α k * farFieldDerivBetaRe fc c lam pB ΦB tildeSB pU ΦU tildeSU F x t u := by
    intro k t u
    simp only [farFieldDerivSourceEuler_apply, farFieldDerivBetaRe_apply, hw t, dotProduct, α, S0]
    have hmul :
        (∑ b : Fin NB, star (txSteeringVec lam ΦB tildeSB (unitLOS pB pU) b) *
          (farFieldP lam pB ΦB tildeSB pU k *ᵥ
            (Complex.exp (-Complex.I * (2 * Real.pi * fc * centroidDelay c pB pU)) • w)) b) =
        Complex.exp (-Complex.I * (2 * Real.pi * fc * centroidDelay c pB pU)) *
          ∑ b : Fin NB, star (txSteeringVec lam ΦB tildeSB (unitLOS pB pU) b) *
            (farFieldP lam pB ΦB tildeSB pU k *ᵥ w) b := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [farFieldP_def, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hmul]
    have hS0 : (∑ b : Fin NB, star (txSteeringVec lam ΦB tildeSB (unitLOS pB pU) b) * w b) ≠ 0 :=
      hbeam
    field_simp [hS0]
  have h0 := (efim_eq_zero_of_complex_collinear σSq
    (farFieldDerivSourceEuler β fc c lam pB ΦB tildeSB pU ΦU tildeSU F x)
    (farFieldDerivBetaRe fc c lam pB ΦB tildeSB pU ΦU tildeSU F x)
    (farFieldDerivBetaIm fc c lam pB ΦB tildeSB pU ΦU tildeSU F x)
    α hcol (fun _ _ ↦ rfl)).2
  refine ⟨h0, ?_⟩
  rw [isEstimable_iff, h0]
  intro hpd
  have hpos := hpd.2 (x := Finsupp.single (0 : Fin 3) (1 : ℝ))
    (Finsupp.single_ne_zero.mpr one_ne_zero)
  simp at hpos

/-- Specialization of `farField_sourceOrientation_efim_eq_zero` to identity beamforming
$\mathbf{F}_t = \mathbf{I}_{N_B}$ ($N_D = N_B$) with constant pilot vector $\mathbf{x}$. -/
theorem farField_sourceOrientation_efim_eq_zero_of_identity {NB NU T : ℕ} (σSq : ℝ) (β : ℂ)
    (fc c lam : ℝ) (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ) (x : Fin NB → ℂ)
    (hbeam : ∑ b : Fin NB, star (txSteeringVec lam ΦB tildeSB (unitLOS pB pU) b) * x b ≠ 0) :
    let F : Fin T → Matrix (Fin NB) (Fin NB) ℂ := fun _ ↦ 1
    let xT : Fin T → Fin NB → ℂ := fun _ ↦ x
    let dμΦ := farFieldDerivSourceEuler β fc c lam pB ΦB tildeSB pU ΦU tildeSU F xT
    let dμR := farFieldDerivBetaRe fc c lam pB ΦB tildeSB pU ΦU tildeSU F xT
    let dμI := farFieldDerivBetaIm fc c lam pB ΦB tildeSB pU ΦU tildeSU F xT
    let J := gaussianFIM σSq (Sum.elim dμΦ (fun b : Fin 2 ↦ if b = 0 then dμR else dμI))
    efim J = 0 ∧ ¬ isEstimable (efim J) :=
  farField_sourceOrientation_efim_eq_zero σSq β fc c lam pB ΦB tildeSB pU ΦU tildeSU
    (fun _ ↦ 1) (fun _ ↦ x) x (fun _ ↦ Matrix.one_mulVec x) hbeam

/-! ### 2. Far-Field 2D Orientation Rank Ceilings (Table 1) -/

/-- Existence of a nonzero passive rotation vector $\boldsymbol{\gamma} \in \mathbb{R}^3$
annihilating the far-field source-orientation signal derivatives whenever $\mathbf{p}_U \neq
\mathbf{p}_B$. -/
theorem exists_farFieldSourceEuler_linDep {NB NU ND T : ℕ} (β : ℂ) (fc c lam : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (F : Fin T → Matrix (Fin NB) (Fin ND) ℂ) (x : Fin T → Fin ND → ℂ) (hne : pU ≠ pB) :
    ∃ γ : Fin 3 → ℝ, γ ≠ 0 ∧ ∀ (t : Fin T) (u : Fin NU),
      ∑ k : Fin 3, (γ k : ℂ) *
        farFieldDerivSourceEuler β fc c lam pB ΦB tildeSB pU ΦU tildeSU F x k t u = 0 := by
  have hu : unitLOS pB pU ≠ 0 := by
    intro h0
    have h1 := dotProduct_unitLOS_self hne
    simp [h0] at h1
  obtain ⟨γ, hγ0, hγsum⟩ :=
    exists_ne_zero_sum_orientationMatrixDeriv_transpose_mulVec ΦB (unitLOS pB pU) hu
  refine ⟨γ, hγ0, fun t u ↦ ?_⟩
  simp_rw [farFieldDerivSourceEuler_apply]
  simp only [dotProduct]
  simp_rw [← mul_assoc, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  simp_rw [mul_assoc]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  simp only [farFieldP_def, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  have hdot0 : ∑ k : Fin 3, γ k *
      (unitLOS pB pU ⬝ᵥ (orientationMatrixDeriv ΦB k *ᵥ tildeSB b)) = 0 := by
    calc
      (∑ k : Fin 3, γ k * (unitLOS pB pU ⬝ᵥ (orientationMatrixDeriv ΦB k *ᵥ tildeSB b)))
          = ∑ k : Fin 3, (γ k • ((orientationMatrixDeriv ΦB k)ᵀ *ᵥ unitLOS pB pU)) ⬝ᵥ
              tildeSB b := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, smul_dotProduct, smul_eq_mul]
      _ = (∑ k : Fin 3, γ k • ((orientationMatrixDeriv ΦB k)ᵀ *ᵥ unitLOS pB pU)) ⬝ᵥ
            tildeSB b := by
            rw [← sum_dotProduct]
      _ = 0 := by rw [hγsum, zero_dotProduct]
  have hdot0C : ∑ k : Fin 3, (γ k : ℂ) *
      ((unitLOS pB pU ⬝ᵥ (orientationMatrixDeriv ΦB k *ᵥ tildeSB b) : ℝ) : ℂ) = 0 := by
    exact_mod_cast hdot0
  calc
    (∑ k : Fin 3, (γ k : ℂ) * (β * (rxSteeringVec lam ΦU tildeSU (unitLOS pB pU) u *
        (star (txSteeringVec lam ΦB tildeSB (unitLOS pB pU) b) *
          (Complex.I * ((2 * Real.pi / lam : ℝ) : ℂ) *
            ((unitLOS pB pU ⬝ᵥ (orientationMatrixDeriv ΦB k *ᵥ tildeSB b) : ℝ) : ℂ) *
            (Complex.exp (-Complex.I * (2 * (Real.pi * (fc * centroidDelay c pB pU)))) *
              (F t *ᵥ x t) b))))))
        = β * rxSteeringVec lam ΦU tildeSU (unitLOS pB pU) u *
            star (txSteeringVec lam ΦB tildeSB (unitLOS pB pU) b) *
            Complex.I * ((2 * Real.pi / lam : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (2 * (Real.pi * (fc * centroidDelay c pB pU)))) *
            (F t *ᵥ x t) b *
            ∑ k : Fin 3, (γ k : ℂ) *
              ((unitLOS pB pU ⬝ᵥ (orientationMatrixDeriv ΦB k *ᵥ tildeSB b) : ℝ) : ℂ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = 0 := by rw [hdot0C, mul_zero]

/-- Existence of a nonzero passive rotation vector $\boldsymbol{\gamma} \in \mathbb{R}^3$
annihilating the far-field destination-orientation signal derivatives whenever $\mathbf{p}_U \neq
\mathbf{p}_B$. -/
theorem exists_farFieldDestEuler_linDep {NB NU ND T : ℕ} (β : ℂ) (fc c lam : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (F : Fin T → Matrix (Fin NB) (Fin ND) ℂ) (x : Fin T → Fin ND → ℂ) (hne : pU ≠ pB) :
    ∃ γ : Fin 3 → ℝ, γ ≠ 0 ∧ ∀ (t : Fin T) (u : Fin NU),
      ∑ k : Fin 3, (γ k : ℂ) *
        farFieldDerivDestEuler β fc c lam pB ΦB tildeSB pU ΦU tildeSU F x k t u = 0 := by
  have hu : unitLOS pB pU ≠ 0 := by
    intro h0
    have h1 := dotProduct_unitLOS_self hne
    simp [h0] at h1
  obtain ⟨γ, hγ0, hγsum⟩ :=
    exists_ne_zero_sum_orientationMatrixDeriv_transpose_mulVec ΦU (unitLOS pB pU) hu
  refine ⟨γ, hγ0, fun t u ↦ ?_⟩
  simp only [farFieldDerivDestEuler_apply, farFieldPtilde_def, Matrix.mulVec_diagonal]
  have hdot0 : ∑ k : Fin 3, γ k *
      ((orientationMatrixDeriv ΦU k *ᵥ tildeSU u) ⬝ᵥ unitLOS pB pU) = 0 := by
    calc
      (∑ k : Fin 3, γ k * ((orientationMatrixDeriv ΦU k *ᵥ tildeSU u) ⬝ᵥ unitLOS pB pU))
          = ∑ k : Fin 3, (γ k • ((orientationMatrixDeriv ΦU k)ᵀ *ᵥ unitLOS pB pU)) ⬝ᵥ
              tildeSU u := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
              smul_dotProduct, smul_eq_mul]
      _ = (∑ k : Fin 3, γ k • ((orientationMatrixDeriv ΦU k)ᵀ *ᵥ unitLOS pB pU)) ⬝ᵥ
            tildeSU u := by
            rw [← sum_dotProduct]
      _ = 0 := by rw [hγsum, zero_dotProduct]
  have hdot0C : ∑ k : Fin 3, (γ k : ℂ) *
      (((orientationMatrixDeriv ΦU k *ᵥ tildeSU u) ⬝ᵥ unitLOS pB pU : ℝ) : ℂ) = 0 := by
    exact_mod_cast hdot0
  calc
    (∑ k : Fin 3, (γ k : ℂ) * (β *
        (-Complex.I * ((2 * Real.pi / lam : ℝ) : ℂ) *
          (((orientationMatrixDeriv ΦU k *ᵥ tildeSU u) ⬝ᵥ unitLOS pB pU : ℝ) : ℂ) *
          rxSteeringVec lam ΦU tildeSU (unitLOS pB pU) u) *
        (∑ b : Fin NB, star (txSteeringVec lam ΦB tildeSB (unitLOS pB pU) b) * (F t *ᵥ x t) b) *
        Complex.exp (-Complex.I * (2 * Real.pi * fc * centroidDelay c pB pU))))
        = β * (-Complex.I * ((2 * Real.pi / lam : ℝ) : ℂ)) *
          rxSteeringVec lam ΦU tildeSU (unitLOS pB pU) u *
          (∑ b : Fin NB, star (txSteeringVec lam ΦB tildeSB (unitLOS pB pU) b) * (F t *ᵥ x t) b) *
          Complex.exp (-Complex.I * (2 * Real.pi * fc * centroidDelay c pB pU)) *
          ∑ k : Fin 3, (γ k : ℂ) *
            (((orientationMatrixDeriv ΦU k *ᵥ tildeSU u) ⬝ᵥ unitLOS pB pU : ℝ) : ℂ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = 0 := by rw [hdot0C, mul_zero]

/-- **Far-Field 2D Orientation Rank Limit (Source Orientation $\mathbf{\Phi}_B$)**:
Under the far-field model, for any $N_B, N_U, N_D, T$, any time-varying beamforming matrices
$\mathbf{F}_t$, and any nuisance parameter block $\boldsymbol{\eta}_2$, the $3 \times 3$
source-orientation EFIM $\mathbf{J}_{\mathbf{\Phi}_B}^{\mathrm{e}}$ has rank at most $2$
whenever $\mathbf{p}_U \neq \mathbf{p}_B$. -/
theorem farField_sourceOrientation_efim_rank_le_two {NB NU ND T : ℕ} {n : Type*} [Fintype n]
    (σSq : ℝ) (β : ℂ) (fc c lam : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (F : Fin T → Matrix (Fin NB) (Fin ND) ℂ) (x : Fin T → Fin ND → ℂ)
    (dμNuis : n → Fin T → Fin NU → ℂ) (hne : pU ≠ pB) :
    let dμΦ := farFieldDerivSourceEuler β fc c lam pB ΦB tildeSB pU ΦU tildeSU F x
    let J := gaussianFIM σSq (Sum.elim dμΦ dμNuis)
    (efim J).rank ≤ 2 ∧ ¬ isEstimable (efim J) := by
  dsimp only
  obtain ⟨γ, hγ0, hlin⟩ :=
    exists_farFieldSourceEuler_linDep β fc c lam pB ΦB tildeSB pU ΦU tildeSU F x hne
  have hJeγ := efim_mulVec_eq_zero_of_linDep σSq
    (farFieldDerivSourceEuler β fc c lam pB ΦB tildeSB pU ΦU tildeSU F x) dμNuis γ hlin
  exact rank_le_two_of_mulVec_eq_zero hγ0 hJeγ

/-- **Unconditional Appendix A Unestimability (`main.tex` lines 714–737)**:
Even without the non-null array-response assumption $\mathbf{a}_{BU}^H \mathbf{w} \neq 0$
(and even for arbitrary time-varying beamforming $\mathbf{F}_t, \mathbf{x}_t$ and any geometry
$\mathbf{p}_B, \mathbf{p}_U$), the $3 \times 3$ far-field source-orientation EFIM
$\mathbf{J}_{\mathbf{\Phi}_B}^{\mathrm{e}}$ has rank at most $2$ and is never positive
definite (`¬ isEstimable (efim J)`). -/
theorem farField_sourceOrientation_not_isEstimable {NB NU ND T : ℕ} {n : Type*} [Fintype n]
    (σSq : ℝ) (β : ℂ) (fc c lam : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (F : Fin T → Matrix (Fin NB) (Fin ND) ℂ) (x : Fin T → Fin ND → ℂ)
    (dμNuis : n → Fin T → Fin NU → ℂ) :
    let dμΦ := farFieldDerivSourceEuler β fc c lam pB ΦB tildeSB pU ΦU tildeSU F x
    let J := gaussianFIM σSq (Sum.elim dμΦ dμNuis)
    (efim J).rank ≤ 2 ∧ ¬ isEstimable (efim J) := by
  dsimp only
  by_cases hne : pU = pB
  · have hlos : unitLOS pB pU = 0 := by
      simp [unitLOS_def, hne]
    have hdμ0 : ∀ k t u,
        farFieldDerivSourceEuler β fc c lam pB ΦB tildeSB pU ΦU tildeSU F x k t u = 0 := by
      intro k t u
      simp [farFieldDerivSourceEuler_apply, farFieldP_def, hlos]
    have hJeγ := efim_mulVec_eq_zero_of_linDep σSq
      (farFieldDerivSourceEuler β fc c lam pB ΦB tildeSB pU ΦU tildeSU F x)
      dμNuis (![1, 0, 0]) (fun t u ↦ by simp_rw [hdμ0]; simp)
    have hγ0 : (![1, 0, 0] : Fin 3 → ℝ) ≠ 0 := by
      intro h
      simpa using congr_fun h 0
    exact rank_le_two_of_mulVec_eq_zero hγ0 hJeγ
  · exact farField_sourceOrientation_efim_rank_le_two σSq β fc c lam
      pB ΦB tildeSB pU ΦU tildeSU F x dμNuis hne

/-- Specialization of `farField_sourceOrientation_not_isEstimable` to identity beamforming
$\mathbf{F}_t = \mathbf{I}_{N_B}$ ($N_D = N_B$) with constant pilot $\mathbf{x}$ and unknown
complex path gain $[\beta_{\mathrm{R}}, \beta_{\mathrm{I}}]^T$, without requiring
$\mathbf{a}_{BU}^H \mathbf{x} \neq 0$. -/
theorem farField_sourceOrientation_not_isEstimable_of_identity {NB NU T : ℕ} (σSq : ℝ) (β : ℂ)
    (fc c lam : ℝ) (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ) (x : Fin NB → ℂ) :
    let F : Fin T → Matrix (Fin NB) (Fin NB) ℂ := fun _ ↦ 1
    let xT : Fin T → Fin NB → ℂ := fun _ ↦ x
    let dμΦ := farFieldDerivSourceEuler β fc c lam pB ΦB tildeSB pU ΦU tildeSU F xT
    let dμR := farFieldDerivBetaRe fc c lam pB ΦB tildeSB pU ΦU tildeSU F xT
    let dμI := farFieldDerivBetaIm fc c lam pB ΦB tildeSB pU ΦU tildeSU F xT
    let J := gaussianFIM σSq (Sum.elim dμΦ (fun b : Fin 2 ↦ if b = 0 then dμR else dμI))
    (efim J).rank ≤ 2 ∧ ¬ isEstimable (efim J) :=
  farField_sourceOrientation_not_isEstimable σSq β fc c lam pB ΦB tildeSB pU ΦU tildeSU
    (fun _ ↦ 1) (fun _ ↦ x) _

/-- **Far-Field 2D Orientation Rank Limit (Destination Orientation $\mathbf{\Phi}_U$)**:
Under the far-field model with arbitrary beamforming $\mathbf{F}_t$, the $3 \times 3$
destination-orientation EFIM $\mathbf{J}_{\mathbf{\Phi}_U}^{\mathrm{e}}$ (for any nuisance
block $\boldsymbol{\eta}_2$) has rank at most $2$ whenever $\mathbf{p}_U \neq \mathbf{p}_B$. -/
theorem farField_destOrientation_efim_rank_le_two {NB NU ND T : ℕ} {n : Type*} [Fintype n]
    (σSq : ℝ) (β : ℂ) (fc c lam : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (F : Fin T → Matrix (Fin NB) (Fin ND) ℂ) (x : Fin T → Fin ND → ℂ)
    (dμNuis : n → Fin T → Fin NU → ℂ) (hne : pU ≠ pB) :
    let dμΦ := farFieldDerivDestEuler β fc c lam pB ΦB tildeSB pU ΦU tildeSU F x
    let J := gaussianFIM σSq (Sum.elim dμΦ dμNuis)
    (efim J).rank ≤ 2 ∧ ¬ isEstimable (efim J) := by
  dsimp only
  obtain ⟨γ, hγ0, hlin⟩ :=
    exists_farFieldDestEuler_linDep β fc c lam pB ΦB tildeSB pU ΦU tildeSU F x hne
  have hJeγ := efim_mulVec_eq_zero_of_linDep σSq
    (farFieldDerivDestEuler β fc c lam pB ΦB tildeSB pU ΦU tildeSU F x) dμNuis γ hlin
  exact rank_le_two_of_mulVec_eq_zero hγ0 hJeγ

/-! ### 3. Far-Field 2D Position Rank Ceilings (Table 1) -/

/-- Exact radial line-of-sight collinearity under the far-field model:
$\sum_{k=0}^2 (\mathbf{\Delta}_{BU})_k
\frac{\partial \mu_{t,u}^{\mathrm{FF}}}{\partial p_{U,k}} =
\left(-\frac{j 2\pi \beta}{\lambda}\right)
\frac{\partial \mu_{t,u}^{\mathrm{FF}}}{\partial \beta_{\mathrm{R}}}$. -/
theorem farFieldDestPos_radial_collinear {NB NU ND T : ℕ} (β : ℂ) (fc c lam : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (F : Fin T → Matrix (Fin NB) (Fin ND) ℂ) (x : Fin T → Fin ND → ℂ) (hne : pU ≠ pB)
    (t : Fin T) (u : Fin NU) :
    ∑ k : Fin 3, (unitLOS pB pU k : ℂ) *
      farFieldDerivDestPos β fc c lam pB ΦB tildeSB pU ΦU tildeSU F x k t u =
    (-Complex.I * ((2 * Real.pi / lam : ℝ) : ℂ) * β) *
      farFieldDerivBetaRe fc c lam pB ΦB tildeSB pU ΦU tildeSU F x t u := by
  set Δ := unitLOS pB pU
  have hΔnorm : Δ ⬝ᵥ Δ = 1 := dotProduct_unitLOS_self hne
  have hdΔsum : ∑ k : Fin 3, Δ k •
      ((centroidDist pB pU ^ 2)⁻¹ •
        (centroidDist pB pU • Pi.single k (1 : ℝ) - Δ k • (pU - pB))) = 0 := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul]
    have hsingle : (∑ k : Fin 3, Δ k * ((centroidDist pB pU ^ 2)⁻¹ *
        (centroidDist pB pU * (Pi.single k (1 : ℝ) : Fin 3 → ℝ) i))) =
        (centroidDist pB pU ^ 2)⁻¹ * (centroidDist pB pU * Δ i) := by
      have : ∑ k : Fin 3, Δ k * (Pi.single k (1 : ℝ) : Fin 3 → ℝ) i = Δ i := by
        fin_cases i <;> simp [Fin.sum_univ_three]
      calc
        (∑ k : Fin 3, Δ k * ((centroidDist pB pU ^ 2)⁻¹ *
            (centroidDist pB pU * (Pi.single k (1 : ℝ) : Fin 3 → ℝ) i)))
            = (centroidDist pB pU ^ 2)⁻¹ * (centroidDist pB pU *
                ∑ k : Fin 3, Δ k * (Pi.single k (1 : ℝ) : Fin 3 → ℝ) i) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = (centroidDist pB pU ^ 2)⁻¹ * (centroidDist pB pU * Δ i) := by rw [this]
    have hdiff : pU i - pB i = centroidDist pB pU * Δ i := by
      have h := congr_fun (destCentroid_eq_source_add_dist_smul_unitLOS hne) i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
      linarith
    have hsq : ∑ k : Fin 3, Δ k * ((centroidDist pB pU ^ 2)⁻¹ * (Δ k * (pU i - pB i))) =
        (centroidDist pB pU ^ 2)⁻¹ * (centroidDist pB pU * Δ i) := by
      have hΔ1 : ∑ k : Fin 3, Δ k * Δ k = 1 := by
        simpa [dotProduct, Fin.sum_univ_three] using hΔnorm
      calc
        (∑ k : Fin 3, Δ k * ((centroidDist pB pU ^ 2)⁻¹ * (Δ k * (pU i - pB i))))
            = (centroidDist pB pU ^ 2)⁻¹ * (pU i - pB i) * ∑ k : Fin 3, Δ k * Δ k := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = (centroidDist pB pU ^ 2)⁻¹ * (centroidDist pB pU * Δ i) := by
              rw [hΔ1, hdiff]; ring
    have hsplit : (∑ k : Fin 3, Δ k * ((centroidDist pB pU ^ 2)⁻¹ *
        (centroidDist pB pU * (Pi.single k (1 : ℝ) : Fin 3 → ℝ) i - Δ k * (pU i - pB i)))) =
        (∑ k : Fin 3, Δ k * ((centroidDist pB pU ^ 2)⁻¹ *
          (centroidDist pB pU * (Pi.single k (1 : ℝ) : Fin 3 → ℝ) i))) -
        (∑ k : Fin 3, Δ k * ((centroidDist pB pU ^ 2)⁻¹ * (Δ k * (pU i - pB i)))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsplit, hsingle, hsq, sub_self]
  have hKsum : ∀ b : Fin NB,
      ∑ k : Fin 3, (Δ k : ℂ) * (farFieldKDest lam pB ΦB tildeSB pU ΦU (tildeSU u) k b b) =
      -Complex.I * ((2 * Real.pi / lam : ℝ) : ℂ) := by
    intro b
    simp only [farFieldKDest_def, Matrix.diagonal_apply_eq]
    have hreal : ∑ k : Fin 3, Δ k *
        (localCoord ΦU (tildeSU u) ⬝ᵥ
            ((centroidDist pB pU ^ 2)⁻¹ •
              (centroidDist pB pU • Pi.single k (1 : ℝ) - Δ k • (pU - pB))) -
          ((centroidDist pB pU ^ 2)⁻¹ •
            (centroidDist pB pU • Pi.single k (1 : ℝ) - Δ k • (pU - pB))) ⬝ᵥ
            localCoord ΦB (tildeSB b) + Δ k) = 1 := by
      have h1 : ∑ k : Fin 3, Δ k * (localCoord ΦU (tildeSU u) ⬝ᵥ
          ((centroidDist pB pU ^ 2)⁻¹ •
            (centroidDist pB pU • Pi.single k (1 : ℝ) - Δ k • (pU - pB)))) = 0 := by
        calc
          (∑ k : Fin 3, Δ k * (localCoord ΦU (tildeSU u) ⬝ᵥ
              ((centroidDist pB pU ^ 2)⁻¹ •
                (centroidDist pB pU • Pi.single k (1 : ℝ) - Δ k • (pU - pB)))))
              = ∑ k : Fin 3, localCoord ΦU (tildeSU u) ⬝ᵥ (Δ k • ((centroidDist pB pU ^ 2)⁻¹ •
                  (centroidDist pB pU • Pi.single k (1 : ℝ) - Δ k • (pU - pB)))) := by
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                conv_rhs => rw [dotProduct_smul, smul_eq_mul]
          _ = localCoord ΦU (tildeSU u) ⬝ᵥ
                ∑ k : Fin 3, Δ k • ((centroidDist pB pU ^ 2)⁻¹ •
                  (centroidDist pB pU • Pi.single k (1 : ℝ) - Δ k • (pU - pB))) := by
                rw [← dotProduct_sum]
          _ = 0 := by rw [hdΔsum, dotProduct_zero]
      have h2 : ∑ k : Fin 3, Δ k * (((centroidDist pB pU ^ 2)⁻¹ •
          (centroidDist pB pU • Pi.single k (1 : ℝ) - Δ k • (pU - pB))) ⬝ᵥ
          localCoord ΦB (tildeSB b)) = 0 := by
        calc
          (∑ k : Fin 3, Δ k * (((centroidDist pB pU ^ 2)⁻¹ •
              (centroidDist pB pU • Pi.single k (1 : ℝ) - Δ k • (pU - pB))) ⬝ᵥ
              localCoord ΦB (tildeSB b)))
              = ∑ k : Fin 3, (Δ k • ((centroidDist pB pU ^ 2)⁻¹ •
                  (centroidDist pB pU • Pi.single k (1 : ℝ) - Δ k • (pU - pB)))) ⬝ᵥ
                  localCoord ΦB (tildeSB b) := by
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                conv_rhs => rw [smul_dotProduct, smul_eq_mul]
          _ = (∑ k : Fin 3, Δ k • ((centroidDist pB pU ^ 2)⁻¹ •
                (centroidDist pB pU • Pi.single k (1 : ℝ) - Δ k • (pU - pB)))) ⬝ᵥ
                localCoord ΦB (tildeSB b) := by
                rw [← sum_dotProduct]
          _ = 0 := by rw [hdΔsum, zero_dotProduct]
      have hsplit : (∑ k : Fin 3, Δ k *
          (localCoord ΦU (tildeSU u) ⬝ᵥ
              ((centroidDist pB pU ^ 2)⁻¹ •
                (centroidDist pB pU • Pi.single k (1 : ℝ) - Δ k • (pU - pB))) -
            ((centroidDist pB pU ^ 2)⁻¹ •
              (centroidDist pB pU • Pi.single k (1 : ℝ) - Δ k • (pU - pB))) ⬝ᵥ
              localCoord ΦB (tildeSB b) + Δ k)) =
          (∑ k : Fin 3, Δ k * (localCoord ΦU (tildeSU u) ⬝ᵥ
            ((centroidDist pB pU ^ 2)⁻¹ •
              (centroidDist pB pU • Pi.single k (1 : ℝ) - Δ k • (pU - pB))))) -
          (∑ k : Fin 3, Δ k * (((centroidDist pB pU ^ 2)⁻¹ •
            (centroidDist pB pU • Pi.single k (1 : ℝ) - Δ k • (pU - pB))) ⬝ᵥ
            localCoord ΦB (tildeSB b))) +
          (∑ k : Fin 3, Δ k * Δ k) := by
        simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hsplit, h1, h2]
      have hΔ1 : ∑ k : Fin 3, Δ k * Δ k = 1 := by
        simpa [dotProduct, Fin.sum_univ_three] using hΔnorm
      rw [hΔ1]
      ring
    have hrealC : ∑ k : Fin 3, (Δ k : ℂ) *
        (((localCoord ΦU (tildeSU u) ⬝ᵥ
            ((centroidDist pB pU ^ 2)⁻¹ •
              (centroidDist pB pU • Pi.single k (1 : ℝ) - Δ k • (pU - pB))) -
          ((centroidDist pB pU ^ 2)⁻¹ •
            (centroidDist pB pU • Pi.single k (1 : ℝ) - Δ k • (pU - pB))) ⬝ᵥ
            localCoord ΦB (tildeSB b) + Δ k : ℝ) : ℂ)) = 1 := by
      exact_mod_cast hreal
    calc
      (∑ k : Fin 3, (Δ k : ℂ) * (-Complex.I * ((2 * Real.pi / lam : ℝ) : ℂ) *
          (((localCoord ΦU (tildeSU u) ⬝ᵥ
              ((centroidDist pB pU ^ 2)⁻¹ •
                (centroidDist pB pU • Pi.single k (1 : ℝ) - Δ k • (pU - pB))) -
            ((centroidDist pB pU ^ 2)⁻¹ •
              (centroidDist pB pU • Pi.single k (1 : ℝ) - Δ k • (pU - pB))) ⬝ᵥ
              localCoord ΦB (tildeSB b) + Δ k : ℝ) : ℂ))))
          = (-Complex.I * ((2 * Real.pi / lam : ℝ) : ℂ)) *
            ∑ k : Fin 3, (Δ k : ℂ) *
              (((localCoord ΦU (tildeSU u) ⬝ᵥ
                  ((centroidDist pB pU ^ 2)⁻¹ •
                    (centroidDist pB pU • Pi.single k (1 : ℝ) - Δ k • (pU - pB))) -
                ((centroidDist pB pU ^ 2)⁻¹ •
                  (centroidDist pB pU • Pi.single k (1 : ℝ) - Δ k • (pU - pB))) ⬝ᵥ
                  localCoord ΦB (tildeSB b) + Δ k : ℝ) : ℂ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = -Complex.I * ((2 * Real.pi / lam : ℝ) : ℂ) := by rw [hrealC, mul_one]
  simp only [farFieldDerivDestPos_apply, farFieldDerivBetaRe_apply, farFieldKDest_def,
    Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3)))
    (t := (Finset.univ : Finset (Fin NB)))]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hKb := hKsum b
  simp only [farFieldKDest_def, Matrix.diagonal_apply_eq] at hKb
  calc
    (∑ k : Fin 3, (Δ k : ℂ) * (β * rxSteeringVec lam ΦU tildeSU Δ u *
        (star (txSteeringVec lam ΦB tildeSB Δ b) *
          ((-Complex.I * ((2 * Real.pi / lam : ℝ) : ℂ) *
            (((localCoord ΦU (tildeSU u) ⬝ᵥ
                ((centroidDist pB pU ^ 2)⁻¹ •
                  (centroidDist pB pU • Pi.single k (1 : ℝ) - Δ k • (pU - pB))) -
              ((centroidDist pB pU ^ 2)⁻¹ •
                (centroidDist pB pU • Pi.single k (1 : ℝ) - Δ k • (pU - pB))) ⬝ᵥ
                localCoord ΦB (tildeSB b) + Δ k : ℝ) : ℂ))) *
            (Complex.exp (-Complex.I * (2 * Real.pi * fc * centroidDelay c pB pU)) *
              (F t *ᵥ x t) b)))))
        = (β * rxSteeringVec lam ΦU tildeSU Δ u *
            star (txSteeringVec lam ΦB tildeSB Δ b) *
            (Complex.exp (-Complex.I * (2 * Real.pi * fc * centroidDelay c pB pU)) *
              (F t *ᵥ x t) b)) *
          (∑ k : Fin 3, (Δ k : ℂ) * (-Complex.I * ((2 * Real.pi / lam : ℝ) : ℂ) *
            (((localCoord ΦU (tildeSU u) ⬝ᵥ
                ((centroidDist pB pU ^ 2)⁻¹ •
                  (centroidDist pB pU • Pi.single k (1 : ℝ) - Δ k • (pU - pB))) -
              ((centroidDist pB pU ^ 2)⁻¹ •
                (centroidDist pB pU • Pi.single k (1 : ℝ) - Δ k • (pU - pB))) ⬝ᵥ
                localCoord ΦB (tildeSB b) + Δ k : ℝ) : ℂ)))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = (-Complex.I * ((2 * Real.pi / lam : ℝ) : ℂ) * β) *
          (Complex.exp (-Complex.I * (2 * Real.pi * fc * centroidDelay c pB pU)) *
            rxSteeringVec lam ΦU tildeSU Δ u *
            (star (txSteeringVec lam ΦB tildeSB Δ b) * (F t *ᵥ x t) b)) := by
          rw [hKb]; ring

/-- **Far-Field 2D Position Rank Limit (Destination Position $\mathbf{p}_U$)**:
When $\sigma^2 \ge 0$, $\mathbf{p}_U \neq \mathbf{p}_B$, and the nuisance block includes
$[\beta_{\mathrm{R}}, \beta_{\mathrm{I}}]^T$ (with arbitrary additional nuisance
parameters $\boldsymbol{\eta}_{\mathrm{extra}}$), the $3 \times 3$ destination-position
EFIM satisfies $\mathbf{J}_{\mathbf{p}_U}^{\mathrm{e}} \mathbf{\Delta}_{BU} = \mathbf{0}$
and $\mathrm{rank}(\mathbf{J}_{\mathbf{p}_U}^{\mathrm{e}}) \le 2$ (never 3D estimable). -/
theorem farField_destPos_efim_rank_le_two {NB NU ND T : ℕ} {mExtra : Type*} [Fintype mExtra]
    {σSq : ℝ} (hσ : 0 ≤ σSq) (β : ℂ) (fc c lam : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (F : Fin T → Matrix (Fin NB) (Fin ND) ℂ) (x : Fin T → Fin ND → ℂ)
    (dμExtra : mExtra → Fin T → Fin NU → ℂ) (hne : pU ≠ pB) :
    let dμp := farFieldDerivDestPos β fc c lam pB ΦB tildeSB pU ΦU tildeSU F x
    let dμR := farFieldDerivBetaRe fc c lam pB ΦB tildeSB pU ΦU tildeSU F x
    let dμI := farFieldDerivBetaIm fc c lam pB ΦB tildeSB pU ΦU tildeSU F x
    let dμNuis := Sum.elim dμExtra (fun b : Fin 2 ↦ if b = 0 then dμR else dμI)
    let J := gaussianFIM σSq (Sum.elim dμp dμNuis)
    efim J *ᵥ unitLOS pB pU = 0 ∧ (efim J).rank ≤ 2 ∧ ¬ isEstimable (efim J) := by
  dsimp only
  have hcol := farFieldDestPos_radial_collinear β fc c lam pB ΦB tildeSB pU ΦU tildeSU F x hne
  have hJeΔ := efim_gaussianFIM_mulVec_eq_zero_of_collinear hσ
    (farFieldDerivDestPos β fc c lam pB ΦB tildeSB pU ΦU tildeSU F x) dμExtra
    (farFieldDerivBetaRe fc c lam pB ΦB tildeSB pU ΦU tildeSU F x)
    (farFieldDerivBetaIm fc c lam pB ΦB tildeSB pU ΦU tildeSU F x)
    (fun _ _ ↦ rfl) (unitLOS pB pU) (-Complex.I * ((2 * Real.pi / lam : ℝ) : ℂ) * β) hcol
  have hΔne : unitLOS pB pU ≠ 0 := by
    intro h0
    have h1 := dotProduct_unitLOS_self hne
    simp [h0] at h1
  exact ⟨hJeΔ, rank_le_two_of_mulVec_eq_zero hΔne hJeΔ⟩

/-- **Far-Field 2D Position Rank Limit (Source Position $\mathbf{p}_B$)**:
Because $\nabla_{\mathbf{p}_B} \boldsymbol{\mu}_t^{\mathrm{FF}} = -\nabla_{\mathbf{p}_U}
\boldsymbol{\mu}_t^{\mathrm{FF}}$, the $3 \times 3$ source-position EFIM
$\mathbf{J}_{\mathbf{p}_B}^{\mathrm{e}}$ (with unknown complex gain $\boldsymbol{\beta}$ and
arbitrary extra nuisance parameters) satisfies $\mathbf{J}_{\mathbf{p}_B}^{\mathrm{e}}
\mathbf{\Delta}_{BU} = \mathbf{0}$ and $\mathrm{rank}(\mathbf{J}_{\mathbf{p}_B}^{\mathrm{e}})
\le 2$. -/
theorem farField_sourcePos_efim_rank_le_two {NB NU ND T : ℕ} {mExtra : Type*} [Fintype mExtra]
    {σSq : ℝ} (hσ : 0 ≤ σSq) (β : ℂ) (fc c lam : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (F : Fin T → Matrix (Fin NB) (Fin ND) ℂ) (x : Fin T → Fin ND → ℂ)
    (dμExtra : mExtra → Fin T → Fin NU → ℂ) (hne : pU ≠ pB) :
    let dμp := farFieldDerivSourcePos β fc c lam pB ΦB tildeSB pU ΦU tildeSU F x
    let dμR := farFieldDerivBetaRe fc c lam pB ΦB tildeSB pU ΦU tildeSU F x
    let dμI := farFieldDerivBetaIm fc c lam pB ΦB tildeSB pU ΦU tildeSU F x
    let dμNuis := Sum.elim dμExtra (fun b : Fin 2 ↦ if b = 0 then dμR else dμI)
    let J := gaussianFIM σSq (Sum.elim dμp dμNuis)
    efim J *ᵥ unitLOS pB pU = 0 ∧ (efim J).rank ≤ 2 ∧ ¬ isEstimable (efim J) := by
  dsimp only
  have hcol : ∀ (t : Fin T) (u : Fin NU),
      ∑ k : Fin 3, (unitLOS pB pU k : ℂ) *
        farFieldDerivSourcePos β fc c lam pB ΦB tildeSB pU ΦU tildeSU F x k t u =
      (Complex.I * ((2 * Real.pi / lam : ℝ) : ℂ) * β) *
        farFieldDerivBetaRe fc c lam pB ΦB tildeSB pU ΦU tildeSU F x t u := by
    intro t u
    have hneg : ∀ k : Fin 3,
        farFieldDerivSourcePos β fc c lam pB ΦB tildeSB pU ΦU tildeSU F x k t u =
        -farFieldDerivDestPos β fc c lam pB ΦB tildeSB pU ΦU tildeSU F x k t u := by
      intro k
      simp only [farFieldDerivSourcePos_apply, farFieldDerivDestPos_apply, farFieldKSource_def,
        Matrix.neg_mulVec, dotProduct_neg, mul_neg]
    simp_rw [hneg, mul_neg, Finset.sum_neg_distrib,
      farFieldDestPos_radial_collinear β fc c lam pB ΦB tildeSB pU ΦU tildeSU F x hne t u]
    ring
  have hJeΔ := efim_gaussianFIM_mulVec_eq_zero_of_collinear hσ
    (farFieldDerivSourcePos β fc c lam pB ΦB tildeSB pU ΦU tildeSU F x) dμExtra
    (farFieldDerivBetaRe fc c lam pB ΦB tildeSB pU ΦU tildeSU F x)
    (farFieldDerivBetaIm fc c lam pB ΦB tildeSB pU ΦU tildeSU F x)
    (fun _ _ ↦ rfl) (unitLOS pB pU) (Complex.I * ((2 * Real.pi / lam : ℝ) : ℂ) * β) hcol
  have hΔne : unitLOS pB pU ≠ 0 := by
    intro h0
    have h1 := dotProduct_unitLOS_self hne
    simp [h0] at h1
  exact ⟨hJeΔ, rank_le_two_of_mulVec_eq_zero hΔne hJeΔ⟩

end Papers.arxiv_2307_00078
