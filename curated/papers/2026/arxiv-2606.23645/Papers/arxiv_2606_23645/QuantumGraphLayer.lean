module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristan M. Lawrie, "Which Waveguide Network
   Realizes a Prescribed Transmission Profile? An Exact Forward Construction", arXiv:2606.23645
   (v1), https://arxiv.org/abs/2606.23645v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2606_23645.QuantumGraphVertex

/-!
# Bond Phase Propagation and Single-Layer Lead Scattering Matrix

Formalizes the second half of Section III (*Modelling the Filter via Quantum Graph Theory*,
equations (21)–(28)) of Tristan M. Lawrie, *Which Waveguide Network Realizes a Prescribed
Transmission Profile? An Exact Forward Construction* (`arXiv:2606.23645v1`).

## Main declarations

- `peierlsPhase_integral_up`, `peierlsPhase_integral_down`: Peierls line integrals
  $\int_0^{\ell_p} A_{m,u/d}\,dz = \pm\phi_p$ for opposite constant bond potentials
  $A_{m,u} = \phi_p / \ell_p$ and $A_{m,d} = -\phi_p / \ell_p$.
- `bondPhaseMatrix`, `bondPhaseMatrix_iff_edge_phases`: the $2 \times 2$ bond phase matrix $P$
  encoding the Peierls magnetic phase $\phi_p$ and Bloch phase $k_y p \ell$.
- `layerScatteringMatrix`, `lead_amplitudes_eq_layerScatteringMatrix`,
  `layerScatteringMatrix_eq`: Schur-complement derivation of
  $\mathbf{a}_{\mathcal{L}}^{\mathrm{out}} = S_p \mathbf{a}_{\mathcal{L}}^{\mathrm{in}}$ and exact
  closed-form evaluation of $S_p$.
- `layerScatteringMatrix_of_refractiveIndex`, `layerScatteringMatrix_unit_index`,
  `layerTransmission_ne_layerScatteringMatrix_counterexample`: specialization to $k_p = n_p k$,
  agreement at $n_p = 1$, and concrete counterexample separating direct $k_p = n_p k$ substitution
  in the Schur complement (equation (26)) from equation (27) when $n_p \ne 1$.
- `layerTransmission`, `layerReflection`, `layerReactance`,
  `layerTransmission_eq_transmissionOfReactance`, `one_div_layerTransmission_sub_one_real`,
  `layer_passive_energy_conservation`: single-layer scattering formulas, reactance representation,
  and passive energy conservation $|r_p|^2 + |t_p|^2 = 1$.

## Source correspondence

- Compiled LaTeX `main.tex`, Section III (`sec: Modelling the
  Filter via Quantum Graph Theory`, lines 799–846), equations (21)–(28) (`eq: edge phases`,
  `eq: Phase Matrix`, `eq:transfer`, `eq: Filter Scattering Matrix`, `eq: Transmission Definition`,
  `eq: reflection from transmission`).

## Formalization Notes

1. Equation (27) (`\eqref{eq: Transmission Definition}`, line 840) prints $\Phi_p$ in place of the
   magnetic phase $\phi_p$ introduced in equations (21)–(24).
2. In equation (27), the bond refractive index $n_p$ multiplies $i\sin(k n_p \ell_p)$ rather than
   $\cos(k_y p \ell - \phi_p) - \cos(k n_p \ell_p)$ as obtained by substituting $k_p = n_p k$ into
   the Schur complement of equation (26)
   (`layerTransmission_ne_layerScatteringMatrix_counterexample`). Both the exact Schur complement
   (`layerScatteringMatrix_of_refractiveIndex`) and the closed-form equation (27) formula
   (`layerTransmission`) used in Sections IV–VI are formalized below.
-/

public section

namespace Papers.arxiv_2606_23645

open Complex Matrix MeasureTheory

section BondPhaseAndLayerScattering

/-- Peierls magnetic phase accumulation $\int_0^{\ell_p} (\phi_p / \ell_p)\,dz = \phi_p$ along the
upward bond $u_m$. -/
theorem peierlsPhase_integral_up (φ_p : ℂ) {ℓ_p : ℝ} (hℓ_p : ℓ_p ≠ 0) :
    (∫ _s in (0 : ℝ)..ℓ_p, φ_p / (ℓ_p : ℂ)) = φ_p := by
  have hℓC : (ℓ_p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℓ_p
  rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_div_cancel₀ _ hℓC]

/-- Opposite Peierls magnetic phase accumulation $\int_0^{\ell_p} (-\phi_p / \ell_p)\,dz = -\phi_p$
along the downward bond $d_m$ with $A_{m,d} = -A_{m,u}$. -/
theorem peierlsPhase_integral_down (φ_p : ℂ) {ℓ_p : ℝ} (hℓ_p : ℓ_p ≠ 0) :
    (∫ _s in (0 : ℝ)..ℓ_p, -(φ_p / (ℓ_p : ℂ))) = -φ_p := by
  rw [intervalIntegral.integral_neg, peierlsPhase_integral_up φ_p hℓ_p]

private lemma exp_I_mul_add_exp_neg_I_mul (z : ℂ) :
    exp (I * z) + exp (-I * z) = 2 * cos z := by
  have h1 : exp (I * z) = cos z + sin z * I := by
    rw [mul_comm]; exact Complex.exp_mul_I z
  have h2 : exp (-I * z) = cos z - sin z * I := by
    have : -I * z = (-z) * I := by ring
    rw [this, Complex.exp_mul_I (-z), Complex.cos_neg, Complex.sin_neg]
    ring
  rw [h1, h2]
  ring

private lemma exp_I_mul_sub_exp_neg_I_mul (z : ℂ) :
    exp (I * z) - exp (-I * z) = 2 * I * sin z := by
  have h1 : exp (I * z) = cos z + sin z * I := by
    rw [mul_comm]; exact Complex.exp_mul_I z
  have h2 : exp (-I * z) = cos z - sin z * I := by
    have : -I * z = (-z) * I := by ring
    rw [this, Complex.exp_mul_I (-z), Complex.cos_neg, Complex.sin_neg]
    ring
  rw [h1, h2]
  ring

/-- The $2 \times 2$ bond phase matrix $P$ mapping outgoing bond amplitudes $(a_d^{\mathrm{out}},
a_u^{\mathrm{out}})$ to incoming bond amplitudes $(a_d^{\mathrm{in}}, a_u^{\mathrm{in}})$. -/
noncomputable def bondPhaseMatrix (k_y ℓ k_p ℓ_p φ_p : ℂ) (p : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  exp (I * k_p * ℓ_p) • Matrix.of fun (i j : Fin 2) ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => exp (I * φ_p) * exp (-I * k_y * p * ℓ)
    | 1, 0 => exp (-I * φ_p) * exp (I * k_y * p * ℓ)
    | 1, 1 => 0

lemma bondPhaseMatrix_def (k_y ℓ k_p ℓ_p φ_p : ℂ) (p : ℕ) :
    bondPhaseMatrix k_y ℓ k_p ℓ_p φ_p p =
      exp (I * k_p * ℓ_p) • Matrix.of fun (i j : Fin 2) ↦
        match i, j with
        | 0, 0 => 0
        | 0, 1 => exp (I * φ_p) * exp (-I * k_y * p * ℓ)
        | 1, 0 => exp (-I * φ_p) * exp (I * k_y * p * ℓ)
        | 1, 1 => 0 := by rfl

/-- Away from standing-wave bond resonances ($\sin(k_p \ell_p) \neq 0$), the edge identification
equations $e^{i\phi_p}\Phi_{m,u}(\ell_p) = \Phi_{m+p,d}(0)$ and
$e^{-i\phi_p}\Phi_{m,d}(\ell_p) = \Phi_{m-p,u}(0)$ hold if and only if
$\mathbf{a}_{\mathcal{B}}^{\mathrm{in}} = P \mathbf{a}_{\mathcal{B}}^{\mathrm{out}}$. -/
theorem bondPhaseMatrix_iff_edge_phases (k_y ℓ A_d A_u k_p φ_p : ℂ) (ℓ_p : ℝ) (m : ℤ) (p : ℕ)
    (hsin : Complex.sin (k_p * ℓ_p) ≠ 0) (aOut aIn : Fin 2 → ℂ) :
    (exp (I * φ_p) *
        gaugeTransform1D A_u (blochEdgeWavefunction k_y ℓ A_u k_p (aOut 1) (aIn 1) m) ℓ_p =
      gaugeTransform1D A_d (blochEdgeWavefunction k_y ℓ A_d k_p (aOut 0) (aIn 0) (m + p)) 0 ∧
      exp (-I * φ_p) *
        gaugeTransform1D A_d (blochEdgeWavefunction k_y ℓ A_d k_p (aOut 0) (aIn 0) m) ℓ_p =
      gaugeTransform1D A_u (blochEdgeWavefunction k_y ℓ A_u k_p (aOut 1) (aIn 1) (m - p)) 0) ↔
    aIn = bondPhaseMatrix k_y ℓ k_p ℓ_p φ_p p *ᵥ aOut := by
  simp only [gaugeTransform1D_blochEdgeWavefunction, Complex.ofReal_zero, mul_zero, exp_zero,
    mul_one]
  set E : ℂ := exp (I * k_p * ℓ_p)
  set Einv : ℂ := exp (-I * k_p * ℓ_p)
  set B : ℂ := exp (I * (k_y * m * ℓ))
  set W : ℂ := exp (I * k_y * p * ℓ)
  set Winv : ℂ := exp (-I * k_y * p * ℓ)
  set Φ : ℂ := exp (I * φ_p)
  set Φinv : ℂ := exp (-I * φ_p)
  have hEE : E * Einv = 1 := by
    dsimp [E, Einv]; rw [← Complex.exp_add]; convert Complex.exp_zero using 2; ring
  have hWW : W * Winv = 1 := by
    dsimp [W, Winv]; rw [← Complex.exp_add]; convert Complex.exp_zero using 2; ring
  have hΦΦ : Φ * Φinv = 1 := by
    dsimp [Φ, Φinv]; rw [← Complex.exp_add]; convert Complex.exp_zero using 2; ring
  have hB : B ≠ 0 := Complex.exp_ne_zero _
  have hW : W ≠ 0 := Complex.exp_ne_zero _
  have hΦ : Φ ≠ 0 := Complex.exp_ne_zero _
  have hBmp : exp (I * (k_y * ((m + p : ℤ) : ℂ) * ℓ)) = B * W := by
    dsimp [B, W]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hBmm : exp (I * (k_y * ((m - p : ℤ) : ℂ) * ℓ)) = B * Winv := by
    dsimp [B, Winv]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hp0 : (bondPhaseMatrix k_y ℓ k_p ℓ_p φ_p p *ᵥ aOut) 0 = E * Φ * Winv * aOut 1 := by
    simp only [bondPhaseMatrix, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, E, Φ, Winv]
    ring
  have hp1 : (bondPhaseMatrix k_y ℓ k_p ℓ_p φ_p p *ᵥ aOut) 1 = E * Φinv * W * aOut 0 := by
    simp only [bondPhaseMatrix, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, E, Φinv, W]
    ring
  rw [hBmp, hBmm]
  change (Φ * (B * (aOut 1 * E + aIn 1 * Einv)) = B * W * (aOut 0 + aIn 0) ∧
      Φinv * (B * (aOut 0 * E + aIn 0 * Einv)) = B * Winv * (aOut 1 + aIn 1)) ↔
    aIn = bondPhaseMatrix k_y ℓ k_p ℓ_p φ_p p *ᵥ aOut
  constructor
  · rintro ⟨heq1, heq2⟩
    have h1' : Φ * (aOut 1 * E + aIn 1 * Einv) = W * (aOut 0 + aIn 0) :=
      mul_left_cancel₀ hB (by linear_combination heq1)
    have h2' : Φinv * (aOut 0 * E + aIn 0 * Einv) = Winv * (aOut 1 + aIn 1) :=
      mul_left_cancel₀ hB (by linear_combination heq2)
    have hE : E ≠ 0 := Complex.exp_ne_zero _
    have hEinv_eq : Einv = E⁻¹ := eq_inv_of_mul_eq_one_right hEE
    have hWinv_eq : Winv = W⁻¹ := eq_inv_of_mul_eq_one_right hWW
    have hΦinv_eq : Φinv = Φ⁻¹ := eq_inv_of_mul_eq_one_right hΦΦ
    have hdiff0 : E - Einv ≠ 0 := by
      dsimp [E, Einv]
      have hsub := exp_I_mul_sub_exp_neg_I_mul (k_p * ℓ_p)
      have harg1 : I * (k_p * (ℓ_p : ℂ)) = I * k_p * (ℓ_p : ℂ) := by ring
      have harg2 : -I * (k_p * (ℓ_p : ℂ)) = -I * k_p * (ℓ_p : ℂ) := by ring
      rw [harg1, harg2] at hsub
      rw [hsub]
      exact mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hsin
    have hdiff : E - E⁻¹ ≠ 0 := by rw [← hEinv_eq]; exact hdiff0
    have hE2_ne : E ^ 2 - 1 ≠ 0 := by
      have hfac : E ^ 2 - 1 = E * (E - E⁻¹) := by field_simp [hE]
      rw [hfac]
      exact mul_ne_zero hE hdiff
    rw [hEinv_eq] at h1' h2'
    rw [hWinv_eq, hΦinv_eq] at h2'
    field_simp [hE, hW, hΦ] at h1' h2'
    have ha1' : Φ * aIn 1 = E * W * aOut 0 := by
      apply mul_left_cancel₀ (mul_ne_zero hE2_ne hΦ)
      linear_combination -(E * Φ * h2' + Φ * h1')
    have ha1 : aIn 1 = E * Φ⁻¹ * W * aOut 0 := by
      apply mul_left_cancel₀ hΦ
      field_simp [hΦ]
      exact ha1'
    have ha0' : W * aIn 0 = E * Φ * aOut 1 := by
      linear_combination h2' + E * ha1'
    have ha0 : aIn 0 = E * Φ * W⁻¹ * aOut 1 := by
      apply mul_left_cancel₀ hW
      field_simp [hW]
      linear_combination ha0'
    ext i
    fin_cases i
    · change aIn 0 = (bondPhaseMatrix k_y ℓ k_p ℓ_p φ_p p *ᵥ aOut) 0
      rw [hp0, hWinv_eq]; exact ha0
    · change aIn 1 = (bondPhaseMatrix k_y ℓ k_p ℓ_p φ_p p *ᵥ aOut) 1
      rw [hp1, hΦinv_eq]; exact ha1
  · intro hv
    have hE : E ≠ 0 := Complex.exp_ne_zero _
    have hEinv_eq : Einv = E⁻¹ := eq_inv_of_mul_eq_one_right hEE
    have hWinv_eq : Winv = W⁻¹ := eq_inv_of_mul_eq_one_right hWW
    have hΦinv_eq : Φinv = Φ⁻¹ := eq_inv_of_mul_eq_one_right hΦΦ
    have hv0 : aIn 0 = E * Φ * W⁻¹ * aOut 1 := by
      rw [← hWinv_eq]; exact (congrFun hv 0).trans hp0
    have hv1 : aIn 1 = E * Φ⁻¹ * W * aOut 0 := by
      rw [← hΦinv_eq]; exact (congrFun hv 1).trans hp1
    rw [hv0, hv1, hEinv_eq, hWinv_eq, hΦinv_eq]
    refine ⟨by field_simp [hE, hW, hΦ]; ring, by field_simp [hE, hW, hΦ]; ring⟩

/-- Lead scattering matrix $S_p = S_{\mathcal{LL}} + S_{\mathcal{LB}}(I - P S_{\mathcal{BB}})^{-1}
P S_{\mathcal{BL}}$ of filter layer $p$. -/
noncomputable def layerScatteringMatrix (k k_p k_y ℓ ℓ_p φ_p : ℂ) (p : ℕ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  vertexScatteringLL k k_p +
    vertexScatteringLB k k_p *
      (1 - bondPhaseMatrix k_y ℓ k_p ℓ_p φ_p p * vertexScatteringBB k k_p)⁻¹ *
      bondPhaseMatrix k_y ℓ k_p ℓ_p φ_p p *
      vertexScatteringBL k k_p

lemma layerScatteringMatrix_def (k k_p k_y ℓ ℓ_p φ_p : ℂ) (p : ℕ) :
    layerScatteringMatrix k k_p k_y ℓ ℓ_p φ_p p =
      vertexScatteringLL k k_p +
        vertexScatteringLB k k_p *
          (1 - bondPhaseMatrix k_y ℓ k_p ℓ_p φ_p p * vertexScatteringBB k k_p)⁻¹ *
          bondPhaseMatrix k_y ℓ k_p ℓ_p φ_p p *
          vertexScatteringBL k k_p := by rfl

/-- Schur-complement elimination of the internal bond amplitudes: when $\mathbf{a}^{\mathrm{out}}
= S_v \mathbf{a}^{\mathrm{in}}$, $\mathbf{a}_{\mathcal{B}}^{\mathrm{in}} =
P \mathbf{a}_{\mathcal{B}}^{\mathrm{out}}$, and $I - P S_{\mathcal{BB}}$ is nonsingular, the
outgoing lead amplitudes satisfy $\mathbf{a}_{\mathcal{L}}^{\mathrm{out}} =
S_p \mathbf{a}_{\mathcal{L}}^{\mathrm{in}}$. -/
theorem lead_amplitudes_eq_layerScatteringMatrix {k k_p k_y ℓ ℓ_p φ_p : ℂ} {p : ℕ}
    {aOut aIn : Fin 4 → ℂ}
    (hvert : aOut = vertexScatteringMatrix k k_p *ᵥ aIn)
    (hbond : (fun j : Fin 2 ↦ aIn (j.natAdd 2)) =
      bondPhaseMatrix k_y ℓ k_p ℓ_p φ_p p *ᵥ (fun j : Fin 2 ↦ aOut (j.natAdd 2)))
    (hunit : IsUnit (1 - bondPhaseMatrix k_y ℓ k_p ℓ_p φ_p p * vertexScatteringBB k k_p)) :
    (fun i : Fin 2 ↦ aOut (i.castAdd 2)) =
      layerScatteringMatrix k k_p k_y ℓ ℓ_p φ_p p *ᵥ (fun i : Fin 2 ↦ aIn (i.castAdd 2)) := by
  set aL_in : Fin 2 → ℂ := fun j ↦ aIn (j.castAdd 2)
  set aB_in : Fin 2 → ℂ := fun j ↦ aIn (j.natAdd 2)
  set aL_out : Fin 2 → ℂ := fun i ↦ aOut (i.castAdd 2)
  set aB_out : Fin 2 → ℂ := fun i ↦ aOut (i.natAdd 2)
  set P := bondPhaseMatrix k_y ℓ k_p ℓ_p φ_p p
  obtain ⟨hblkL, hblkB⟩ := vertexScatteringMatrix_mulVec_blocks k k_p aIn
  have hL : aL_out = vertexScatteringLL k k_p *ᵥ aL_in + vertexScatteringLB k k_p *ᵥ aB_in := by
    have : aL_out = fun i : Fin 2 ↦ (vertexScatteringMatrix k k_p *ᵥ aIn) (i.castAdd 2) := by
      ext i; exact congrFun hvert (i.castAdd 2)
    exact this.trans hblkL
  have hB : aB_out = vertexScatteringBL k k_p *ᵥ aL_in + vertexScatteringBB k k_p *ᵥ aB_in := by
    have : aB_out = fun i : Fin 2 ↦ (vertexScatteringMatrix k k_p *ᵥ aIn) (i.natAdd 2) := by
      ext i; exact congrFun hvert (i.natAdd 2)
    exact this.trans hblkB
  have hsys : (1 - P * vertexScatteringBB k k_p) *ᵥ aB_in =
      (P * vertexScatteringBL k k_p) *ᵥ aL_in := by
    have hPB : aB_in = (P * vertexScatteringBL k k_p) *ᵥ aL_in +
        (P * vertexScatteringBB k k_p) *ᵥ aB_in := by
      calc
        aB_in = P *ᵥ aB_out := hbond
        _ = P *ᵥ (vertexScatteringBL k k_p *ᵥ aL_in + vertexScatteringBB k k_p *ᵥ aB_in) := by
          rw [hB]
        _ = (P * vertexScatteringBL k k_p) *ᵥ aL_in +
              (P * vertexScatteringBB k k_p) *ᵥ aB_in := by
          rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    exact sub_eq_of_eq_add hPB
  have hdet : IsUnit (1 - P * vertexScatteringBB k k_p).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have haB_in : aB_in =
      ((1 - P * vertexScatteringBB k k_p)⁻¹ * P * vertexScatteringBL k k_p) *ᵥ aL_in := by
    have hmul := congrArg ((1 - P * vertexScatteringBB k k_p)⁻¹ *ᵥ ·) hsys
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
      Matrix.mulVec_mulVec, ← Matrix.mul_assoc] at hmul
    exact hmul
  rw [hL, haB_in, layerScatteringMatrix_def, Matrix.add_mulVec, Matrix.mulVec_mulVec]
  simp only [P, Matrix.mul_assoc]

private lemma mul_fin_two (A B : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Exact closed-form evaluation of the Schur complement $S_p = S_{\mathcal{LL}} +
S_{\mathcal{LB}}(I - P S_{\mathcal{BB}})^{-1} P S_{\mathcal{BL}}$. -/
theorem layerScatteringMatrix_eq {k k_p k_y ℓ ℓ_p φ_p : ℂ} (p : ℕ)
    (hsum : k + k_p ≠ 0)
    (hden : k_p * (Complex.cos (k_y * p * ℓ - φ_p) - Complex.cos (k_p * ℓ_p)) +
      I * k * Complex.sin (k_p * ℓ_p) ≠ 0) :
    let D := k_p * (Complex.cos (k_y * p * ℓ - φ_p) - Complex.cos (k_p * ℓ_p)) +
      I * k * Complex.sin (k_p * ℓ_p)
    let r := (-k_p * (Complex.cos (k_y * p * ℓ - φ_p) - Complex.cos (k_p * ℓ_p))) / D
    let t := (I * k * Complex.sin (k_p * ℓ_p)) / D
    layerScatteringMatrix k k_p k_y ℓ ℓ_p φ_p p =
      Matrix.of fun (i j : Fin 2) ↦ if i = j then r else t := by
  intro D r t
  set s : ℂ := k + k_p
  set E : ℂ := exp (I * k_p * ℓ_p)
  set Einv : ℂ := exp (-I * k_p * ℓ_p)
  set W : ℂ := exp (I * (k_y * p * ℓ - φ_p))
  set Winv : ℂ := exp (-I * (k_y * p * ℓ - φ_p))
  have hEE : E * Einv = 1 := by
    dsimp [E, Einv]; rw [← Complex.exp_add]; convert Complex.exp_zero using 2; ring
  have hWW : W * Winv = 1 := by
    dsimp [W, Winv]; rw [← Complex.exp_add]; convert Complex.exp_zero using 2; ring
  have hEinv : Einv ≠ 0 := Complex.exp_ne_zero _
  have hcosE : E + Einv = 2 * Complex.cos (k_p * ℓ_p) := by
    dsimp [E, Einv]
    have h := exp_I_mul_add_exp_neg_I_mul (k_p * ℓ_p)
    convert h using 2 <;> ring_nf
  have hsinE : E - Einv = 2 * I * Complex.sin (k_p * ℓ_p) := by
    dsimp [E, Einv]
    have h := exp_I_mul_sub_exp_neg_I_mul (k_p * ℓ_p)
    convert h using 2 <;> ring_nf
  have hcosW : W + Winv = 2 * Complex.cos (k_y * p * ℓ - φ_p) :=
    exp_I_mul_add_exp_neg_I_mul (k_y * p * ℓ - φ_p)
  set Δ : ℂ := s - k_p * E * (W + Winv) + (k_p - k) * E ^ 2
  have hΔ_rel : Einv * Δ = -2 * D := by
    have h1 : Einv * Δ =
        k_p * (E + Einv) - k * (E - Einv) - k_p * (W + Winv) := by
      have hpoly : Einv * Δ -
          (k_p * (E + Einv) - k * (E - Einv) - k_p * (W + Winv)) =
          ((k_p - k) * E - k_p * (W + Winv)) * (E * Einv - 1) := by
        dsimp [Δ, s]; ring
      linear_combination hpoly + ((k_p - k) * E - k_p * (W + Winv)) * hEE
    rw [hcosE, hsinE, hcosW] at h1
    dsimp [D]
    linear_combination h1
  have hΔ : Δ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hΔ_rel
    exact mul_ne_zero (by norm_num) hden hΔ_rel.symm
  let P := bondPhaseMatrix k_y ℓ k_p ℓ_p φ_p p
  let M : Matrix (Fin 2) (Fin 2) ℂ := 1 - P * vertexScatteringBB k k_p
  let Minv : Matrix (Fin 2) (Fin 2) ℂ :=
    Δ⁻¹ • (Matrix.of fun (i j : Fin 2) ↦
      match i, j with
      | 0, 0 => s - k_p * E * W
      | 0, 1 => -k * E * Winv
      | 1, 0 => -k * E * W
      | 1, 1 => s - k_p * E * Winv)
  have hP00 : P 0 0 = 0 := by simp [P, bondPhaseMatrix]
  have hP11 : P 1 1 = 0 := by simp [P, bondPhaseMatrix]
  have hP01 : P 0 1 = E * Winv := by
    dsimp [P, bondPhaseMatrix, E, Winv]
    rw [← Complex.exp_add (I * φ_p)]
    congr 2
    ring
  have hP10 : P 1 0 = E * W := by
    dsimp [P, bondPhaseMatrix, E, W]
    rw [← Complex.exp_add (-I * φ_p)]
    congr 2
    ring
  have hM00 : M 0 0 = s⁻¹ * (s - k_p * E * Winv) := by
    change 1 - (P * vertexScatteringBB k k_p) 0 0 = _
    rw [mul_fin_two, hP00, hP01, vertexScatteringBB_def]
    dsimp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ↓reduceIte, zero_ne_one]
    apply mul_left_cancel₀ hsum
    have hs1 : s * s⁻¹ = 1 := mul_inv_cancel₀ hsum
    calc
      s * (1 - (0 * ((k + k_p)⁻¹ * -k) + E * Winv * ((k + k_p)⁻¹ * k_p))) =
          s - k_p * E * Winv * (s * s⁻¹) := by dsimp [s]; ring
      _ = s - k_p * E * Winv * 1 := by rw [hs1]
      _ = (s * s⁻¹) * (s - k_p * E * Winv) := by rw [hs1]; ring
      _ = s * (s⁻¹ * (s - k_p * E * Winv)) := by ring
  have hM01 : M 0 1 = s⁻¹ * (k * E * Winv) := by
    change 0 - (P * vertexScatteringBB k k_p) 0 1 = _
    rw [mul_fin_two, hP00, hP01, vertexScatteringBB_def]
    dsimp [s]
    ring
  have hM10 : M 1 0 = s⁻¹ * (k * E * W) := by
    change 0 - (P * vertexScatteringBB k k_p) 1 0 = _
    rw [mul_fin_two, hP10, hP11, vertexScatteringBB_def]
    dsimp [s]
    ring
  have hM11 : M 1 1 = s⁻¹ * (s - k_p * E * W) := by
    change 1 - (P * vertexScatteringBB k k_p) 1 1 = _
    rw [mul_fin_two, hP10, hP11, vertexScatteringBB_def]
    dsimp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ↓reduceIte, one_ne_zero]
    apply mul_left_cancel₀ hsum
    have hs1 : s * s⁻¹ = 1 := mul_inv_cancel₀ hsum
    calc
      s * (1 - (E * W * ((k + k_p)⁻¹ * k_p) + 0 * ((k + k_p)⁻¹ * -k))) =
          s - k_p * E * W * (s * s⁻¹) := by dsimp [s]; ring
      _ = s - k_p * E * W * 1 := by rw [hs1]
      _ = (s * s⁻¹) * (s - k_p * E * W) := by rw [hs1]; ring
      _ = s * (s⁻¹ * (s - k_p * E * W)) := by ring
  have hMinv00 : (M * Minv) 0 0 = 1 := by
    rw [mul_fin_two, hM00, hM01]
    dsimp [Minv]
    field_simp [hsum, hΔ]
    linear_combination (k_p ^ 2 * E ^ 2 - k ^ 2 * E ^ 2) * hWW
  have hMinv01 : (M * Minv) 0 1 = 0 := by
    rw [mul_fin_two, hM00, hM01]
    dsimp [Minv]
    field_simp [hsum, hΔ]; ring
  have hMinv10 : (M * Minv) 1 0 = 0 := by
    rw [mul_fin_two, hM10, hM11]
    dsimp [Minv]
    field_simp [hsum, hΔ]; ring
  have hMinv11 : (M * Minv) 1 1 = 1 := by
    rw [mul_fin_two, hM10, hM11]
    dsimp [Minv]
    field_simp [hsum, hΔ]
    linear_combination (k_p ^ 2 * E ^ 2 - k ^ 2 * E ^ 2) * hWW
  have hMinv : M * Minv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hMinv00, hMinv01, hMinv10, hMinv11]
  have hinv_eq : (1 - P * vertexScatteringBB k k_p)⁻¹ = Minv := Matrix.inv_eq_right_inv hMinv
  have hnum_diag : (-k_p * Δ + k * k_p * (E * (W + Winv) - 2 * E ^ 2)) * D =
      -k_p * (Complex.cos (k_y * p * ℓ - φ_p) - Complex.cos (k_p * ℓ_p)) * (s * Δ) := by
    apply mul_left_cancel₀ hEinv
    have hpoly : Einv * ((-k_p * Δ + k * k_p * (E * (W + Winv) - 2 * E ^ 2)) * D) -
        Einv * (-k_p * (Complex.cos (k_y * p * ℓ - φ_p) - Complex.cos (k_p * ℓ_p)) * (s * Δ)) =
        k * k_p * D * ((W + Winv) - 2 * Complex.cos (k_y * p * ℓ - φ_p)) -
        k * k_p * D * ((E + Einv) - 2 * Complex.cos (k_p * ℓ_p)) -
        k * k_p * D * ((E - Einv) - 2 * I * Complex.sin (k_p * ℓ_p)) +
        k_p * (s * (Complex.cos (k_y * p * ℓ - φ_p) - Complex.cos (k_p * ℓ_p)) - D) *
          (Einv * Δ + 2 * D) +
        k * k_p * D * (W + Winv - 2 * E) * (E * Einv - 1) := by
      dsimp [Δ, D, s]; ring
    clear_value Δ D s
    rw [hcosE, hsinE, hcosW, hΔ_rel] at hpoly
    linear_combination hpoly + k * k_p * D * (W + Winv - 2 * E) * hEE + k * k_p * D * hcosW
  have hnum_off : (k * Δ + k * k_p * (E * (W + Winv) - 2 * E ^ 2)) * D =
      I * k * Complex.sin (k_p * ℓ_p) * (s * Δ) := by
    apply mul_left_cancel₀ hEinv
    have hpoly : Einv * ((k * Δ + k * k_p * (E * (W + Winv) - 2 * E ^ 2)) * D) -
        Einv * (I * k * Complex.sin (k_p * ℓ_p) * (s * Δ)) =
        k * k_p * D * ((W + Winv) - 2 * Complex.cos (k_y * p * ℓ - φ_p)) -
        k * k_p * D * ((E + Einv) - 2 * Complex.cos (k_p * ℓ_p)) -
        k * k_p * D * ((E - Einv) - 2 * I * Complex.sin (k_p * ℓ_p)) +
        k * (D - I * s * Complex.sin (k_p * ℓ_p)) * (Einv * Δ + 2 * D) +
        k * k_p * D * (W + Winv - 2 * E) * (E * Einv - 1) := by
      dsimp [Δ, D, s]; ring
    clear_value Δ D s
    rw [hcosE, hsinE, hcosW, hΔ_rel] at hpoly
    linear_combination hpoly + k * k_p * D * (W + Winv - 2 * E) * hEE + k * k_p * D * hcosW
  unfold layerScatteringMatrix
  change vertexScatteringLL k k_p +
    vertexScatteringLB k k_p * (1 - P * vertexScatteringBB k k_p)⁻¹ * P *
      vertexScatteringBL k k_p = _
  rw [hinv_eq]
  ext i j
  have hQuad (x00 x01 x10 x11 : ℂ) :
      (k + k_p) ^ 2 * Δ * D *
        ((((k + k_p)⁻¹ * k_p * (Δ⁻¹ * x00) + (k + k_p)⁻¹ * k_p * (Δ⁻¹ * x10)) * 0 +
          ((k + k_p)⁻¹ * k_p * (Δ⁻¹ * x01) + (k + k_p)⁻¹ * k_p * (Δ⁻¹ * x11)) * (E * W)) *
            ((k + k_p)⁻¹ * k) +
         (((k + k_p)⁻¹ * k_p * (Δ⁻¹ * x00) + (k + k_p)⁻¹ * k_p * (Δ⁻¹ * x10)) * (E * Winv) +
          ((k + k_p)⁻¹ * k_p * (Δ⁻¹ * x01) + (k + k_p)⁻¹ * k_p * (Δ⁻¹ * x11)) * 0) *
            ((k + k_p)⁻¹ * k)) =
      k * k_p * D * ((x01 + x11) * (E * W) + (x00 + x10) * (E * Winv)) := by
    have hs1 : (k + k_p) * (k + k_p)⁻¹ = 1 := mul_inv_cancel₀ hsum
    have hd1 : Δ * Δ⁻¹ = 1 := mul_inv_cancel₀ hΔ
    calc
      _ = ((k + k_p) * (k + k_p)⁻¹) * ((k + k_p) * (k + k_p)⁻¹) * (Δ * Δ⁻¹) *
            (k * k_p * D * ((x01 + x11) * (E * W) + (x00 + x10) * (E * Winv))) := by ring
      _ = 1 * 1 * 1 * (k * k_p * D * ((x01 + x11) * (E * W) + (x00 + x10) * (E * Winv))) := by
            rw [hs1, hd1]
      _ = _ := by ring
  have hDiagLead : (k + k_p) ^ 2 * Δ * D * ((k + k_p)⁻¹ * (-k_p)) = -k_p * s * Δ * D := by
    have hs1 : (k + k_p) * (k + k_p)⁻¹ = 1 := mul_inv_cancel₀ hsum
    calc
      _ = -k_p * (k + k_p) * ((k + k_p) * (k + k_p)⁻¹) * Δ * D := by ring
      _ = -k_p * (k + k_p) * 1 * Δ * D := by rw [hs1]
      _ = -k_p * s * Δ * D := by dsimp [s]; ring
  have hOffLead : (k + k_p) ^ 2 * Δ * D * ((k + k_p)⁻¹ * k) = k * s * Δ * D := by
    have hs1 : (k + k_p) * (k + k_p)⁻¹ = 1 := mul_inv_cancel₀ hsum
    calc
      _ = k * (k + k_p) * ((k + k_p) * (k + k_p)⁻¹) * Δ * D := by ring
      _ = k * (k + k_p) * 1 * Δ * D := by rw [hs1]
      _ = k * s * Δ * D := by dsimp [s]; ring
  have hRhsDiag : (k + k_p) ^ 2 * Δ * D * r =
      -k_p * (Complex.cos (k_y * p * ℓ - φ_p) - Complex.cos (k_p * ℓ_p)) * (s ^ 2 * Δ) := by
    dsimp [r]
    calc
      _ = (k + k_p) ^ 2 * Δ *
            (-k_p * (Complex.cos (k_y * p * ℓ - φ_p) - Complex.cos (k_p * ℓ_p)) * (D / D)) := by
            ring
      _ = _ := by rw [div_self hden]; dsimp [s]; ring
  have hRhsOff : (k + k_p) ^ 2 * Δ * D * t = I * k * Complex.sin (k_p * ℓ_p) * (s ^ 2 * Δ) := by
    dsimp [t]
    calc
      _ = (k + k_p) ^ 2 * Δ * (I * k * Complex.sin (k_p * ℓ_p) * (D / D)) := by ring
      _ = _ := by rw [div_self hden]; dsimp [s]; ring
  have hEntry (a b : Fin 2) :
      (vertexScatteringLL k k_p +
        vertexScatteringLB k k_p * Minv * P * vertexScatteringBL k k_p) a b =
      (Matrix.of fun u v ↦ if u = v then r else t) a b := by
    change vertexScatteringLL k k_p a b +
      (((vertexScatteringLB k k_p * Minv) * P) * vertexScatteringBL k k_p) a b = _
    simp only [mul_fin_two]
    rw [hP00, hP01, hP10, hP11, vertexScatteringLL_def, vertexScatteringLB_def,
      vertexScatteringBL_def]
    dsimp [Minv]
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hsum) hΔ) hden)
    fin_cases a <;> fin_cases b
    · rw [mul_add]
      simp only [↓reduceIte]
      dsimp [s, D]
      rw [hDiagLead, hQuad, hRhsDiag]
      have hdiff : -k_p * s * Δ * D +
          k * k_p * D * ((-k * E * Winv + (k + k_p - k_p * E * Winv)) * (E * W) +
            ((k + k_p - k_p * E * W) + -k * E * W) * (E * Winv)) -
          -k_p * (Complex.cos (k_y * p * ℓ - φ_p) - Complex.cos (k_p * ℓ_p)) * (s ^ 2 * Δ) =
          s * ((-k_p * Δ + k * k_p * (E * (W + Winv) - 2 * E ^ 2)) * D -
            -k_p * (Complex.cos (k_y * p * ℓ - φ_p) - Complex.cos (k_p * ℓ_p)) * (s * Δ)) -
          (2 * k * k_p * s * E ^ 2 * D) * (W * Winv - 1) := by
        dsimp [s]; ring
      linear_combination hdiff + s * hnum_diag - (2 * k * k_p * s * E ^ 2 * D) * hWW
    · rw [mul_add]
      dsimp [s, D]
      rw [hOffLead, hQuad, hRhsOff]
      have hdiff : k * s * Δ * D +
          k * k_p * D * ((-k * E * Winv + (k + k_p - k_p * E * Winv)) * (E * W) +
            ((k + k_p - k_p * E * W) + -k * E * W) * (E * Winv)) -
          I * k * Complex.sin (k_p * ℓ_p) * (s ^ 2 * Δ) =
          s * ((k * Δ + k * k_p * (E * (W + Winv) - 2 * E ^ 2)) * D -
            I * k * Complex.sin (k_p * ℓ_p) * (s * Δ)) -
          (2 * k * k_p * s * E ^ 2 * D) * (W * Winv - 1) := by
        dsimp [s]; ring
      linear_combination hdiff + s * hnum_off - (2 * k * k_p * s * E ^ 2 * D) * hWW
    · rw [mul_add]
      dsimp [s, D]
      rw [hOffLead, hQuad, hRhsOff]
      have hdiff : k * s * Δ * D +
          k * k_p * D * ((-k * E * Winv + (k + k_p - k_p * E * Winv)) * (E * W) +
            ((k + k_p - k_p * E * W) + -k * E * W) * (E * Winv)) -
          I * k * Complex.sin (k_p * ℓ_p) * (s ^ 2 * Δ) =
          s * ((k * Δ + k * k_p * (E * (W + Winv) - 2 * E ^ 2)) * D -
            I * k * Complex.sin (k_p * ℓ_p) * (s * Δ)) -
          (2 * k * k_p * s * E ^ 2 * D) * (W * Winv - 1) := by
        dsimp [s]; ring
      linear_combination hdiff + s * hnum_off - (2 * k * k_p * s * E ^ 2 * D) * hWW
    · rw [mul_add]
      simp only [↓reduceIte]
      dsimp [s, D]
      rw [hDiagLead, hQuad, hRhsDiag]
      have hdiff : -k_p * s * Δ * D +
          k * k_p * D * ((-k * E * Winv + (k + k_p - k_p * E * Winv)) * (E * W) +
            ((k + k_p - k_p * E * W) + -k * E * W) * (E * Winv)) -
          -k_p * (Complex.cos (k_y * p * ℓ - φ_p) - Complex.cos (k_p * ℓ_p)) * (s ^ 2 * Δ) =
          s * ((-k_p * Δ + k * k_p * (E * (W + Winv) - 2 * E ^ 2)) * D -
            -k_p * (Complex.cos (k_y * p * ℓ - φ_p) - Complex.cos (k_p * ℓ_p)) * (s * Δ)) -
          (2 * k * k_p * s * E ^ 2 * D) * (W * Winv - 1) := by
        dsimp [s]; ring
      linear_combination hdiff + s * hnum_diag - (2 * k * k_p * s * E ^ 2 * D) * hWW
  exact hEntry i j

/-- Specialization of `layerScatteringMatrix_eq` to bond wavenumber $k_p = n_p k$. -/
theorem layerScatteringMatrix_of_refractiveIndex {k n_p k_y ℓ ℓ_p φ_p : ℂ} (p : ℕ)
    (hk : k ≠ 0) (hn : 1 + n_p ≠ 0)
    (hden : n_p * (Complex.cos (k_y * p * ℓ - φ_p) - Complex.cos (k * n_p * ℓ_p)) +
      I * Complex.sin (k * n_p * ℓ_p) ≠ 0) :
    let D' := n_p * (Complex.cos (k_y * p * ℓ - φ_p) - Complex.cos (k * n_p * ℓ_p)) +
      I * Complex.sin (k * n_p * ℓ_p)
    let r' := (-n_p * (Complex.cos (k_y * p * ℓ - φ_p) - Complex.cos (k * n_p * ℓ_p))) / D'
    let t' := (I * Complex.sin (k * n_p * ℓ_p)) / D'
    layerScatteringMatrix k (n_p * k) k_y ℓ ℓ_p φ_p p =
      Matrix.of fun i j ↦ if i = j then r' else t' := by
  have hsum : k + n_p * k ≠ 0 := by
    have : k + n_p * k = k * (1 + n_p) := by ring
    rw [this]; exact mul_ne_zero hk hn
  have hden' : (n_p * k) * (Complex.cos (k_y * p * ℓ - φ_p) - Complex.cos ((n_p * k) * ℓ_p)) +
      I * k * Complex.sin ((n_p * k) * ℓ_p) ≠ 0 := by
    have hfac : (n_p * k) * (Complex.cos (k_y * p * ℓ - φ_p) - Complex.cos ((n_p * k) * ℓ_p)) +
        I * k * Complex.sin ((n_p * k) * ℓ_p) =
        k * (n_p * (Complex.cos (k_y * p * ℓ - φ_p) - Complex.cos (k * n_p * ℓ_p)) +
          I * Complex.sin (k * n_p * ℓ_p)) := by
      rw [show (n_p * k) * ℓ_p = k * n_p * ℓ_p by ring]; ring
    rw [hfac]; exact mul_ne_zero hk hden
  rw [layerScatteringMatrix_eq p hsum hden']
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [of_apply, ↓reduceIte]
  · rw [show (n_p * k) * ℓ_p = k * n_p * ℓ_p by ring]; field_simp [hk, hden]
  · rw [show (n_p * k) * ℓ_p = k * n_p * ℓ_p by ring]; field_simp [hk, hden]
  · rw [show (n_p * k) * ℓ_p = k * n_p * ℓ_p by ring]; field_simp [hk, hden]
  · rw [show (n_p * k) * ℓ_p = k * n_p * ℓ_p by ring]; field_simp [hk, hden]

/-- Closed-form single-layer transmission coefficient
$t_p = \frac{i n_p \sin(k n_p \ell_p)}{\cos(k_y p \ell - \phi_p) - \cos(k n_p \ell_p) +
i n_p \sin(k n_p \ell_p)}$. -/
noncomputable def layerTransmission (k n_p ℓ_p k_y ℓ φ_p : ℂ) (p : ℕ) : ℂ :=
  (I * n_p * Complex.sin (k * n_p * ℓ_p)) /
    (Complex.cos (k_y * p * ℓ - φ_p) - Complex.cos (k * n_p * ℓ_p) +
      I * n_p * Complex.sin (k * n_p * ℓ_p))

lemma layerTransmission_def (k n_p ℓ_p k_y ℓ φ_p : ℂ) (p : ℕ) :
    layerTransmission k n_p ℓ_p k_y ℓ φ_p p =
      (I * n_p * Complex.sin (k * n_p * ℓ_p)) /
        (Complex.cos (k_y * p * ℓ - φ_p) - Complex.cos (k * n_p * ℓ_p) +
          I * n_p * Complex.sin (k * n_p * ℓ_p)) := by rfl

/-- Single-layer reflection coefficient $r_p = t_p - 1$ of filter layer $p$. -/
noncomputable def layerReflection (k n_p ℓ_p k_y ℓ φ_p : ℂ) (p : ℕ) : ℂ :=
  layerTransmission k n_p ℓ_p k_y ℓ φ_p p - 1

lemma layerReflection_def (k n_p ℓ_p k_y ℓ φ_p : ℂ) (p : ℕ) :
    layerReflection k n_p ℓ_p k_y ℓ φ_p p =
      layerTransmission k n_p ℓ_p k_y ℓ φ_p p - 1 := by rfl

/-- At unit bond refractive index $n_p = 1$, `layerScatteringMatrix` coincides identically with
`layerReflection` on the diagonal and `layerTransmission` off the diagonal. -/
theorem layerScatteringMatrix_unit_index {k k_y ℓ ℓ_p φ_p : ℂ} (p : ℕ) (hk : k ≠ 0)
    (hden : Complex.cos (k_y * p * ℓ - φ_p) - Complex.cos (k * 1 * ℓ_p) +
      I * 1 * Complex.sin (k * 1 * ℓ_p) ≠ 0) :
    layerScatteringMatrix k (1 * k) k_y ℓ ℓ_p φ_p p =
      Matrix.of fun i j ↦
        if i = j then layerReflection k 1 ℓ_p k_y ℓ φ_p p
        else layerTransmission k 1 ℓ_p k_y ℓ φ_p p := by
  have hn : (1 : ℂ) + 1 ≠ 0 := by norm_num
  have hden' : (1 : ℂ) * (Complex.cos (k_y * p * ℓ - φ_p) - Complex.cos (k * 1 * ℓ_p)) +
      I * Complex.sin (k * 1 * ℓ_p) ≠ 0 := by
    simpa [one_mul] using hden
  have hden0 : Complex.cos (k_y * p * ℓ - φ_p) - Complex.cos (k * ℓ_p) +
      I * Complex.sin (k * ℓ_p) ≠ 0 := by
    simpa [mul_one, one_mul] using hden
  rw [layerScatteringMatrix_of_refractiveIndex p hk hn hden']
  ext i j
  fin_cases i <;> fin_cases j <;> simp [layerReflection, layerTransmission]
  · field_simp [hden0]; ring
  · field_simp [hden0]; ring

/-- Effective single-layer reactance
$F_p = \frac{\cos(k_y p \ell - \phi_p) - \cos(k n_p \ell_p)}{n_p \sin(k n_p \ell_p)}$. -/
noncomputable def layerReactance (k n_p ℓ_p k_y ℓ φ_p : ℂ) (p : ℕ) : ℂ :=
  (Complex.cos (k_y * p * ℓ - φ_p) - Complex.cos (k * n_p * ℓ_p)) /
    (n_p * Complex.sin (k * n_p * ℓ_p))

lemma layerReactance_def (k n_p ℓ_p k_y ℓ φ_p : ℂ) (p : ℕ) :
    layerReactance k n_p ℓ_p k_y ℓ φ_p p =
      (Complex.cos (k_y * p * ℓ - φ_p) - Complex.cos (k * n_p * ℓ_p)) /
        (n_p * Complex.sin (k * n_p * ℓ_p)) := by rfl

/-- Away from standing-wave bond resonances ($n_p \sin(k n_p \ell_p) \neq 0$), the layer
transmission coefficient $t_p$ equals `transmissionOfReactance (layerReactance ...)`. -/
theorem layerTransmission_eq_transmissionOfReactance {k n_p ℓ_p k_y ℓ φ_p : ℂ} (p : ℕ)
    (hsin : n_p * Complex.sin (k * n_p * ℓ_p) ≠ 0) :
    layerTransmission k n_p ℓ_p k_y ℓ φ_p p =
      transmissionOfReactance (layerReactance k n_p ℓ_p k_y ℓ φ_p p) := by
  rw [layerTransmission_def, transmissionOfReactance_def, layerReactance_def]
  set C : ℂ := Complex.cos (k_y * p * ℓ - φ_p) - Complex.cos (k * n_p * ℓ_p)
  set S : ℂ := n_p * Complex.sin (k * n_p * ℓ_p)
  have hI : I ^ 2 = -1 := I_sq
  have hden : 1 - I * (C / S) = (-I * (C + I * S)) / S := by
    field_simp [hsin]
    linear_combination S * hI
  rw [hden, one_div_div]
  dsimp [C, S] at hsin ⊢
  by_cases hCS : Complex.cos (k_y * p * ℓ - φ_p) - Complex.cos (k * n_p * ℓ_p) +
      I * (n_p * Complex.sin (k * n_p * ℓ_p)) = 0
  · have hCS' : Complex.cos (k_y * p * ℓ - φ_p) - Complex.cos (k * n_p * ℓ_p) +
        I * n_p * Complex.sin (k * n_p * ℓ_p) = 0 := by
      linear_combination hCS
    simp [hCS, hCS']
  · have hCS' : Complex.cos (k_y * p * ℓ - φ_p) - Complex.cos (k * n_p * ℓ_p) +
        I * n_p * Complex.sin (k * n_p * ℓ_p) ≠ 0 := by
      intro h0; exact hCS (by linear_combination h0)
    have hnegI : -I * (Complex.cos (k_y * p * ℓ - φ_p) - Complex.cos (k * n_p * ℓ_p) +
        I * (n_p * Complex.sin (k * n_p * ℓ_p))) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hCS
    have hmul : (n_p * Complex.sin (k * n_p * ℓ_p)) *
        (Complex.cos (k_y * p * ℓ - φ_p) - Complex.cos (k * n_p * ℓ_p) +
          I * n_p * Complex.sin (k * n_p * ℓ_p)) =
        (I * n_p * Complex.sin (k * n_p * ℓ_p)) *
        (-I * (Complex.cos (k_y * p * ℓ - φ_p) - Complex.cos (k * n_p * ℓ_p) +
          I * (n_p * Complex.sin (k * n_p * ℓ_p)))) := by
      linear_combination (n_p * Complex.sin (k * n_p * ℓ_p) *
        (Complex.cos (k_y * p * ℓ - φ_p) - Complex.cos (k * n_p * ℓ_p) +
          I * n_p * Complex.sin (k * n_p * ℓ_p))) * hI
    exact ((div_eq_div_iff hnegI hCS').mpr hmul).symm

/-- For real layer parameters away from $n_p \sin(k n_p \ell_p) = 0$, the single-layer
transmission `layerTransmission` is strictly nonzero and satisfies the exact reciprocal relation
$1 / t_p - 1 = -i F_p$. -/
theorem one_div_layerTransmission_sub_one_real {k n_p ℓ_p k_y ℓ φ_p : ℝ} (p : ℕ)
    (hsin : n_p * Real.sin (k * n_p * ℓ_p) ≠ 0) :
    layerTransmission (k : ℂ) (n_p : ℂ) (ℓ_p : ℂ) (k_y : ℂ) (ℓ : ℂ) (φ_p : ℂ) p ≠ 0 ∧
      1 / layerTransmission (k : ℂ) (n_p : ℂ) (ℓ_p : ℂ) (k_y : ℂ) (ℓ : ℂ) (φ_p : ℂ) p - 1 =
        -I * layerReactance (k : ℂ) (n_p : ℂ) (ℓ_p : ℂ) (k_y : ℂ) (ℓ : ℂ) (φ_p : ℂ) p := by
  have hsinC : (n_p : ℂ) * Complex.sin ((k : ℂ) * (n_p : ℂ) * (ℓ_p : ℂ)) ≠ 0 := by
    have : (n_p : ℂ) * Complex.sin ((k : ℂ) * (n_p : ℂ) * (ℓ_p : ℂ)) =
        ↑(n_p * Real.sin (k * n_p * ℓ_p)) := by push_cast; rfl
    rw [this]; exact Complex.ofReal_ne_zero.mpr hsin
  let F : ℝ := (Real.cos (k_y * p * ℓ - φ_p) - Real.cos (k * n_p * ℓ_p)) /
    (n_p * Real.sin (k * n_p * ℓ_p))
  have hF : layerReactance (k : ℂ) (n_p : ℂ) (ℓ_p : ℂ) (k_y : ℂ) (ℓ : ℂ) (φ_p : ℂ) p = (F : ℂ) := by
    rw [layerReactance_def]; dsimp [F]; push_cast; rfl
  rw [layerTransmission_eq_transmissionOfReactance p hsinC, hF, transmissionOfReactance_def]
  have hden : 1 - I * (F : ℂ) ≠ 0 := one_sub_I_mul_ofReal_ne_zero F
  refine ⟨one_div_ne_zero hden, ?_⟩
  rw [one_div_one_div]
  ring

/-- Passive energy conservation $|r_p|^2 + |t_p|^2 = 1$ for real layer parameters
$k, n_p, \ell_p, k_y, \ell, \phi_p \in \mathbb{R}$ away from $n_p \sin(k n_p \ell_p) = 0$. -/
theorem layer_passive_energy_conservation (k n_p ℓ_p k_y ℓ φ_p : ℝ) (p : ℕ)
    (hsin : n_p * Real.sin (k * n_p * ℓ_p) ≠ 0) :
    ‖layerReflection (k : ℂ) (n_p : ℂ) (ℓ_p : ℂ) (k_y : ℂ) (ℓ : ℂ) (φ_p : ℂ) p‖ ^ 2 +
      ‖layerTransmission (k : ℂ) (n_p : ℂ) (ℓ_p : ℂ) (k_y : ℂ) (ℓ : ℂ) (φ_p : ℂ) p‖ ^ 2 = 1 := by
  have hsinC : (n_p : ℂ) * Complex.sin ((k : ℂ) * (n_p : ℂ) * (ℓ_p : ℂ)) ≠ 0 := by
    have : (n_p : ℂ) * Complex.sin ((k : ℂ) * (n_p : ℂ) * (ℓ_p : ℂ)) =
        ↑(n_p * Real.sin (k * n_p * ℓ_p)) := by push_cast; rfl
    rw [this]
    exact Complex.ofReal_ne_zero.mpr hsin
  let F : ℝ := (Real.cos (k_y * p * ℓ - φ_p) - Real.cos (k * n_p * ℓ_p)) /
    (n_p * Real.sin (k * n_p * ℓ_p))
  have hF : layerReactance (k : ℂ) (n_p : ℂ) (ℓ_p : ℂ) (k_y : ℂ) (ℓ : ℂ) (φ_p : ℂ) p = (F : ℂ) := by
    rw [layerReactance_def]; dsimp [F]; push_cast; rfl
  have ht : layerTransmission (k : ℂ) (n_p : ℂ) (ℓ_p : ℂ) (k_y : ℂ) (ℓ : ℂ) (φ_p : ℂ) p =
      transmissionOfReactance (F : ℂ) := by
    rw [layerTransmission_eq_transmissionOfReactance p hsinC, hF]
  have hr : layerReflection (k : ℂ) (n_p : ℂ) (ℓ_p : ℂ) (k_y : ℂ) (ℓ : ℂ) (φ_p : ℂ) p =
      reflectionOfReactance (F : ℂ) := by
    rw [layerReflection_def, ht]
    exact transmissionOfReactance_sub_one (one_sub_I_mul_ofReal_ne_zero F)
  rw [hr, ht]
  exact passive_energy_conservation F

/-- Concrete counterexample on physical parameters ($k = 1$, $n_p = 2$, $\ell_p = \pi/4$,
$k_y = 0$, $\ell = 1$, $\phi_p = 0$, $p = 1$) separating the off-diagonal Schur complement
`(layerScatteringMatrix 1 (2 * 1) 0 1 (π / 4) 0 1) 0 1 = i / (2 + i)` from
`layerTransmission 1 2 (π / 4) 0 1 0 1 = 2i / (1 + 2i)`. -/
theorem layerTransmission_ne_layerScatteringMatrix_counterexample :
    (layerScatteringMatrix 1 (2 * 1) 0 1 (Real.pi / 4) 0 1) 0 1 = I / (2 + I) ∧
      layerTransmission 1 2 (Real.pi / 4) 0 1 0 1 = (2 * I) / (1 + 2 * I) ∧
      (layerScatteringMatrix 1 (2 * 1) 0 1 (Real.pi / 4) 0 1) 0 1 ≠
        layerTransmission 1 2 (Real.pi / 4) 0 1 0 1 := by
  set z : ℂ := (Real.pi : ℂ) / 4
  have harg : (1 : ℂ) * 2 * z = ((Real.pi / 2 : ℝ) : ℂ) := by
    dsimp [z]; push_cast; ring
  have hcos : Complex.cos ((Real.pi / 2 : ℝ) : ℂ) = 0 := by
    rw [← Complex.ofReal_cos, Real.cos_pi_div_two, Complex.ofReal_zero]
  have hsin : Complex.sin ((Real.pi / 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one]
  have hn : (1 : ℂ) + 2 ≠ 0 := by norm_num
  have hden : (2 : ℂ) * (Complex.cos (0 * (1 : ℕ) * 1 - 0) - Complex.cos (1 * 2 * z)) +
      I * Complex.sin (1 * 2 * z) ≠ 0 := by
    rw [harg, hcos, hsin]
    simp only [Nat.cast_one, mul_one, sub_self, Complex.cos_zero, sub_zero]
    intro h
    have hre := congrArg Complex.re h
    simp at hre
  have hschur : (layerScatteringMatrix 1 (2 * 1) 0 1 z 0 1) 0 1 = I / (2 + I) := by
    rw [layerScatteringMatrix_of_refractiveIndex 1 one_ne_zero hn hden]
    simp only [of_apply, zero_ne_one, ↓reduceIte, harg, hcos, hsin, Nat.cast_one,
      mul_one, sub_self, Complex.cos_zero, sub_zero]
  have heq23 : layerTransmission 1 2 z 0 1 0 1 = (2 * I) / (1 + 2 * I) := by
    rw [layerTransmission_def, harg, hcos, hsin]
    simp only [Nat.cast_one, mul_one, sub_self, Complex.cos_zero, sub_zero]
    ring
  refine ⟨hschur, heq23, ?_⟩
  rw [hschur, heq23]
  intro h
  have h2I : (2 : ℂ) + I ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this
  have h12I : (1 : ℂ) + 2 * I ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this
  have hcross : I * (1 + 2 * I) = (2 * I) * (2 + I) :=
    (div_eq_div_iff h2I h12I).mp h
  have him := congrArg Complex.im hcross
  simp at him
  norm_num at him

end BondPhaseAndLayerScattering

end Papers.arxiv_2606_23645
