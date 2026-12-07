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

public import Mathlib.Analysis.Complex.RealDeriv
public import Papers.arxiv_2307_00078.GeometryDerivatives

/-!
# Far-Field Plane-Wave Signal First Derivatives (Section III-A)

Formalizes the far-field diagonal derivative rate matrices $\mathbf{K}_\nu$,
$\tilde{\mathbf{P}}_\nu$, $\mathbf{P}_\nu$, the partial derivative definitions
`farFieldDeriv*`, and the exact `HasDerivAt` theorems for the far-field received signal
$\boldsymbol{\mu}_t^{\mathrm{FF}}$ with respect to destination/source positions
$(\mathbf{p}_U, \mathbf{p}_B)$, Euler orientation angles $(\mathbf{\Phi}_U, \mathbf{\Phi}_B)$,
and complex path gain $(\beta_{\mathrm{R}}, \beta_{\mathrm{I}})$ (`arXiv:2307.00078v1`,
Section III-A).

## Main declarations

- `Papers.arxiv_2307_00078.farFieldKDest`,
  `Papers.arxiv_2307_00078.farFieldKSource`: diagonal phase-rate matrices $\mathbf{K}_{p_U,k}$
  and $\mathbf{K}_{p_B,k}$ (`main.tex` Eq. `(6)`).
- `Papers.arxiv_2307_00078.farFieldPtilde`, `Papers.arxiv_2307_00078.farFieldP`:
  diagonal angular-rate matrices $\tilde{\mathbf{P}}_{\Phi_{U,k}}$ and
  $\mathbf{P}_{\Phi_{B,k}}$ (`main.tex` lines 587–588).
- `Papers.arxiv_2307_00078.farFieldDerivDestPos`,
  `Papers.arxiv_2307_00078.farFieldDerivSourcePos`,
  `Papers.arxiv_2307_00078.farFieldDerivSourceEuler`,
  `Papers.arxiv_2307_00078.farFieldDerivDestEuler`,
  `Papers.arxiv_2307_00078.farFieldDerivBetaRe`,
  `Papers.arxiv_2307_00078.farFieldDerivBetaIm`: exact far-field signal partial derivatives.
- `Papers.arxiv_2307_00078.hasDerivAt_farFieldSignal_destPos`,
  `Papers.arxiv_2307_00078.hasDerivAt_farFieldSignal_sourcePos`,
  `Papers.arxiv_2307_00078.hasDerivAt_farFieldSignal_destEuler`,
  `Papers.arxiv_2307_00078.hasDerivAt_farFieldSignal_sourceEuler`,
  `Papers.arxiv_2307_00078.hasDerivAt_farFieldSignal_betaRe`,
  `Papers.arxiv_2307_00078.hasDerivAt_farFieldSignal_betaIm`: `HasDerivAt` proofs verifying the
  exact far-field derivative formulas.

## Source correspondence

- `main.tex` Section III-A (`First Derivatives under the
  Far-Field Model`, lines 558–603, Eqs. `(6)`–`(8)`). In `main.tex`
  Eqs. `(7)`–`(8)` (lines 570 and 572), the $3 \times 3$ identity matrix $\mathbf{I}_3$ on
  $\mp d_{BU}$ (and transpose) are omitted in $\nabla_{\mathbf{p}} \mathbf{\Delta}_{BU}$, and
  line 570 writes $\nabla_{\mathbf{p}_U} d_{BU}$ instead of $\nabla_{\mathbf{p}_B} d_{BU} =
  -\nabla_{\mathbf{p}_U} d_{BU}$; lines 575–589 also introduce $\tilde{\mathbf{P}}_\nu$ and
  $\mathbf{P}_\nu$ in swapped order ("respectively") for $\mathbf{\Phi}_B$ and $\mathbf{\Phi}_U$.
  Here `farFieldKDest`, `farFieldKSource`, `hasDerivAt_farFieldSignal_destEuler` (using
  `farFieldPtilde` for $\mathbf{\Phi}_U$), and `hasDerivAt_farFieldSignal_sourceEuler` (using
  `farFieldP` for $\mathbf{\Phi}_B$) formalize the exact corrected formulas.
  See `Papers/arxiv_2307_00078/README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_00078

open Complex Real Matrix

/-! ### 1. Far-Field Phase-Rate Matrices and Signal Partial Derivatives -/

/-- Diagonal phase-rate matrix $\mathbf{K}_{p_U, k} \in \mathbb{C}^{N_B \times N_B}$ for the
far-field derivative $\nabla_{p_{U,k}} \mu_{t,u}^{\mathrm{FF}}$ (`main.tex` Eq. `(6)`, using the
exact corrected unit-LOS Jacobian with $c = f_c \lambda$). -/
@[expose] def farFieldKDest {NB : ℕ} (lam : ℝ) (pB ΦB : Fin 3 → ℝ)
    (tildeSB : Fin NB → Fin 3 → ℝ) (pU ΦU tildeSu : Fin 3 → ℝ) (k : Fin 3) :
    Matrix (Fin NB) (Fin NB) ℂ :=
  let dBU := centroidDist pB pU
  let ΔBU := unitLOS pB pU
  let su := localCoord ΦU tildeSu
  let dΔ : Fin 3 → ℝ :=
    (dBU ^ 2)⁻¹ • (dBU • Pi.single k (1 : ℝ) - ΔBU k • (pU - pB))
  Matrix.diagonal fun b ↦
    -Complex.I * ((2 * Real.pi / lam : ℝ) : ℂ) *
      (((su ⬝ᵥ dΔ - dΔ ⬝ᵥ localCoord ΦB (tildeSB b) + ΔBU k : ℝ) : ℂ))

/-- Diagonal phase-rate matrix $\mathbf{K}_{p_B, k} \in \mathbb{C}^{N_B \times N_B}$ for the
far-field derivative $\nabla_{p_{B,k}} \mu_{t,u}^{\mathrm{FF}}$. -/
@[expose] def farFieldKSource {NB : ℕ} (lam : ℝ) (pB ΦB : Fin 3 → ℝ)
    (tildeSB : Fin NB → Fin 3 → ℝ) (pU ΦU tildeSu : Fin 3 → ℝ) (k : Fin 3) :
    Matrix (Fin NB) (Fin NB) ℂ :=
  -farFieldKDest lam pB ΦB tildeSB pU ΦU tildeSu k

/-- Diagonal matrix $\tilde{\mathbf{P}}_{\Phi_{U,k}} \in \mathbb{C}^{N_U \times N_U}$
appearing in the far-field destination-orientation derivative (`main.tex` line 587). -/
@[expose] def farFieldPtilde {NU : ℕ} (lam : ℝ) (pB : Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ) (k : Fin 3) :
    Matrix (Fin NU) (Fin NU) ℂ :=
  Matrix.diagonal fun u ↦
    -Complex.I * ((2 * Real.pi / lam : ℝ) : ℂ) *
      (((orientationMatrixDeriv ΦU k *ᵥ tildeSU u) ⬝ᵥ unitLOS pB pU : ℝ) : ℂ)

/-- Diagonal matrix $\mathbf{P}_{\Phi_{B,k}} \in \mathbb{C}^{N_B \times N_B}$ appearing in the
far-field source-orientation derivative (`main.tex` line 588). -/
@[expose] def farFieldP {NB : ℕ} (lam : ℝ) (pB ΦB : Fin 3 → ℝ)
    (tildeSB : Fin NB → Fin 3 → ℝ) (pU : Fin 3 → ℝ) (k : Fin 3) :
    Matrix (Fin NB) (Fin NB) ℂ :=
  Matrix.diagonal fun b ↦
    Complex.I * ((2 * Real.pi / lam : ℝ) : ℂ) *
      ((unitLOS pB pU ⬝ᵥ (orientationMatrixDeriv ΦB k *ᵥ tildeSB b) : ℝ) : ℂ)

/-- Definitional unfolding lemma for `farFieldKDest`. -/
theorem farFieldKDest_def {NB : ℕ} (lam : ℝ) (pB ΦB : Fin 3 → ℝ)
    (tildeSB : Fin NB → Fin 3 → ℝ) (pU ΦU tildeSu : Fin 3 → ℝ) (k : Fin 3) :
    farFieldKDest lam pB ΦB tildeSB pU ΦU tildeSu k =
      let dBU := centroidDist pB pU
      let ΔBU := unitLOS pB pU
      let su := localCoord ΦU tildeSu
      let dΔ : Fin 3 → ℝ :=
        (dBU ^ 2)⁻¹ • (dBU • Pi.single k (1 : ℝ) - ΔBU k • (pU - pB))
      Matrix.diagonal fun b ↦
        -Complex.I * ((2 * Real.pi / lam : ℝ) : ℂ) *
          (((su ⬝ᵥ dΔ - dΔ ⬝ᵥ localCoord ΦB (tildeSB b) + ΔBU k : ℝ) : ℂ)) := rfl

/-- Definitional unfolding lemma for `farFieldKSource`. -/
theorem farFieldKSource_def {NB : ℕ} (lam : ℝ) (pB ΦB : Fin 3 → ℝ)
    (tildeSB : Fin NB → Fin 3 → ℝ) (pU ΦU tildeSu : Fin 3 → ℝ) (k : Fin 3) :
    farFieldKSource lam pB ΦB tildeSB pU ΦU tildeSu k =
      -farFieldKDest lam pB ΦB tildeSB pU ΦU tildeSu k := rfl

/-- Definitional unfolding lemma for `farFieldPtilde`. -/
theorem farFieldPtilde_def {NU : ℕ} (lam : ℝ) (pB : Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ) (k : Fin 3) :
    farFieldPtilde lam pB pU ΦU tildeSU k =
      Matrix.diagonal fun u ↦
        -Complex.I * ((2 * Real.pi / lam : ℝ) : ℂ) *
          (((orientationMatrixDeriv ΦU k *ᵥ tildeSU u) ⬝ᵥ unitLOS pB pU : ℝ) : ℂ) := rfl

/-- Definitional unfolding lemma for `farFieldP`. -/
theorem farFieldP_def {NB : ℕ} (lam : ℝ) (pB ΦB : Fin 3 → ℝ)
    (tildeSB : Fin NB → Fin 3 → ℝ) (pU : Fin 3 → ℝ) (k : Fin 3) :
    farFieldP lam pB ΦB tildeSB pU k =
      Matrix.diagonal fun b ↦
        Complex.I * ((2 * Real.pi / lam : ℝ) : ℂ) *
          ((unitLOS pB pU ⬝ᵥ (orientationMatrixDeriv ΦB k *ᵥ tildeSB b) : ℝ) : ℂ) := rfl

/-- Exact far-field signal derivative
$\frac{\partial \mu_{t,u}^{\mathrm{FF}}}{\partial p_{U,k}}$ for $k \in \mathrm{Fin}\; 3$. -/
@[expose] def farFieldDerivDestPos {NB NU ND T : ℕ} (β : ℂ) (fc c lam : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (F : Fin T → Matrix (Fin NB) (Fin ND) ℂ) (x : Fin T → Fin ND → ℂ)
    (k : Fin 3) (t : Fin T) (u : Fin NU) : ℂ :=
  β * rxSteeringVec lam ΦU tildeSU (unitLOS pB pU) u *
    ((fun b ↦ star (txSteeringVec lam ΦB tildeSB (unitLOS pB pU) b)) ⬝ᵥ
      (farFieldKDest lam pB ΦB tildeSB pU ΦU (tildeSU u) k *ᵥ
        (Complex.exp (-Complex.I * (2 * Real.pi * fc * centroidDelay c pB pU)) •
          (F t *ᵥ x t))))

/-- Exact far-field signal derivative
$\frac{\partial \mu_{t,u}^{\mathrm{FF}}}{\partial p_{B,k}}$ for $k \in \mathrm{Fin}\; 3$. -/
@[expose] def farFieldDerivSourcePos {NB NU ND T : ℕ} (β : ℂ) (fc c lam : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (F : Fin T → Matrix (Fin NB) (Fin ND) ℂ) (x : Fin T → Fin ND → ℂ)
    (k : Fin 3) (t : Fin T) (u : Fin NU) : ℂ :=
  β * rxSteeringVec lam ΦU tildeSU (unitLOS pB pU) u *
    ((fun b ↦ star (txSteeringVec lam ΦB tildeSB (unitLOS pB pU) b)) ⬝ᵥ
      (farFieldKSource lam pB ΦB tildeSB pU ΦU (tildeSU u) k *ᵥ
        (Complex.exp (-Complex.I * (2 * Real.pi * fc * centroidDelay c pB pU)) •
          (F t *ᵥ x t))))

/-- Exact far-field signal derivative
$\frac{\partial \mu_{t,u}^{\mathrm{FF}}}{\partial \Phi_{B,k}}$ for $k \in \mathrm{Fin}\; 3$. -/
@[expose] def farFieldDerivSourceEuler {NB NU ND T : ℕ} (β : ℂ) (fc c lam : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (F : Fin T → Matrix (Fin NB) (Fin ND) ℂ) (x : Fin T → Fin ND → ℂ)
    (k : Fin 3) (t : Fin T) (u : Fin NU) : ℂ :=
  β * rxSteeringVec lam ΦU tildeSU (unitLOS pB pU) u *
    ((fun b ↦ star (txSteeringVec lam ΦB tildeSB (unitLOS pB pU) b)) ⬝ᵥ
      (farFieldP lam pB ΦB tildeSB pU k *ᵥ
        (Complex.exp (-Complex.I * (2 * Real.pi * fc * centroidDelay c pB pU)) •
          (F t *ᵥ x t))))

/-- Exact far-field signal derivative
$\frac{\partial \mu_{t,u}^{\mathrm{FF}}}{\partial \Phi_{U,k}}$ for $k \in \mathrm{Fin}\; 3$. -/
@[expose] def farFieldDerivDestEuler {NB NU ND T : ℕ} (β : ℂ) (fc c lam : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (F : Fin T → Matrix (Fin NB) (Fin ND) ℂ) (x : Fin T → Fin ND → ℂ)
    (k : Fin 3) (t : Fin T) (u : Fin NU) : ℂ :=
  β * ((farFieldPtilde lam pB pU ΦU tildeSU k *ᵥ rxSteeringVec lam ΦU tildeSU (unitLOS pB pU)) u) *
    (∑ b : Fin NB, star (txSteeringVec lam ΦB tildeSB (unitLOS pB pU) b) * (F t *ᵥ x t) b) *
    Complex.exp (-Complex.I * (2 * Real.pi * fc * centroidDelay c pB pU))

/-- Exact far-field signal derivative
$\frac{\partial \mu_{t,u}^{\mathrm{FF}}}{\partial \beta_{\mathrm{R}}}$. -/
@[expose] def farFieldDerivBetaRe {NB NU ND T : ℕ} (fc c lam : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (F : Fin T → Matrix (Fin NB) (Fin ND) ℂ) (x : Fin T → Fin ND → ℂ)
    (t : Fin T) (u : Fin NU) : ℂ :=
  Complex.exp (-Complex.I * (2 * Real.pi * fc * centroidDelay c pB pU)) *
    rxSteeringVec lam ΦU tildeSU (unitLOS pB pU) u *
    (∑ b : Fin NB, star (txSteeringVec lam ΦB tildeSB (unitLOS pB pU) b) * (F t *ᵥ x t) b)

/-- Exact far-field signal derivative
$\frac{\partial \mu_{t,u}^{\mathrm{FF}}}{\partial \beta_{\mathrm{I}}} =
j \frac{\partial \mu_{t,u}^{\mathrm{FF}}}{\partial \beta_{\mathrm{R}}}$. -/
@[expose] def farFieldDerivBetaIm {NB NU ND T : ℕ} (fc c lam : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (F : Fin T → Matrix (Fin NB) (Fin ND) ℂ) (x : Fin T → Fin ND → ℂ)
    (t : Fin T) (u : Fin NU) : ℂ :=
  Complex.I * farFieldDerivBetaRe fc c lam pB ΦB tildeSB pU ΦU tildeSU F x t u

/-- Entrywise expansion of `farFieldDerivDestPos`. -/
@[simp]
theorem farFieldDerivDestPos_apply {NB NU ND T : ℕ} (β : ℂ) (fc c lam : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (F : Fin T → Matrix (Fin NB) (Fin ND) ℂ) (x : Fin T → Fin ND → ℂ)
    (k : Fin 3) (t : Fin T) (u : Fin NU) :
    farFieldDerivDestPos β fc c lam pB ΦB tildeSB pU ΦU tildeSU F x k t u =
      β * rxSteeringVec lam ΦU tildeSU (unitLOS pB pU) u *
        ((fun b ↦ star (txSteeringVec lam ΦB tildeSB (unitLOS pB pU) b)) ⬝ᵥ
          (farFieldKDest lam pB ΦB tildeSB pU ΦU (tildeSU u) k *ᵥ
            (Complex.exp (-Complex.I * (2 * Real.pi * fc * centroidDelay c pB pU)) •
              (F t *ᵥ x t)))) := rfl

/-- Entrywise expansion of `farFieldDerivSourcePos`. -/
@[simp]
theorem farFieldDerivSourcePos_apply {NB NU ND T : ℕ} (β : ℂ) (fc c lam : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (F : Fin T → Matrix (Fin NB) (Fin ND) ℂ) (x : Fin T → Fin ND → ℂ)
    (k : Fin 3) (t : Fin T) (u : Fin NU) :
    farFieldDerivSourcePos β fc c lam pB ΦB tildeSB pU ΦU tildeSU F x k t u =
      β * rxSteeringVec lam ΦU tildeSU (unitLOS pB pU) u *
        ((fun b ↦ star (txSteeringVec lam ΦB tildeSB (unitLOS pB pU) b)) ⬝ᵥ
          (farFieldKSource lam pB ΦB tildeSB pU ΦU (tildeSU u) k *ᵥ
            (Complex.exp (-Complex.I * (2 * Real.pi * fc * centroidDelay c pB pU)) •
              (F t *ᵥ x t)))) := rfl

/-- Entrywise expansion of `farFieldDerivSourceEuler`. -/
@[simp]
theorem farFieldDerivSourceEuler_apply {NB NU ND T : ℕ} (β : ℂ) (fc c lam : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (F : Fin T → Matrix (Fin NB) (Fin ND) ℂ) (x : Fin T → Fin ND → ℂ)
    (k : Fin 3) (t : Fin T) (u : Fin NU) :
    farFieldDerivSourceEuler β fc c lam pB ΦB tildeSB pU ΦU tildeSU F x k t u =
      β * rxSteeringVec lam ΦU tildeSU (unitLOS pB pU) u *
        ((fun b ↦ star (txSteeringVec lam ΦB tildeSB (unitLOS pB pU) b)) ⬝ᵥ
          (farFieldP lam pB ΦB tildeSB pU k *ᵥ
            (Complex.exp (-Complex.I * (2 * Real.pi * fc * centroidDelay c pB pU)) •
              (F t *ᵥ x t)))) := rfl

/-- Entrywise expansion of `farFieldDerivDestEuler`. -/
@[simp]
theorem farFieldDerivDestEuler_apply {NB NU ND T : ℕ} (β : ℂ) (fc c lam : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (F : Fin T → Matrix (Fin NB) (Fin ND) ℂ) (x : Fin T → Fin ND → ℂ)
    (k : Fin 3) (t : Fin T) (u : Fin NU) :
    farFieldDerivDestEuler β fc c lam pB ΦB tildeSB pU ΦU tildeSU F x k t u =
      β * ((farFieldPtilde lam pB pU ΦU tildeSU k *ᵥ
        rxSteeringVec lam ΦU tildeSU (unitLOS pB pU)) u) *
        (∑ b : Fin NB, star (txSteeringVec lam ΦB tildeSB (unitLOS pB pU) b) * (F t *ᵥ x t) b) *
        Complex.exp (-Complex.I * (2 * Real.pi * fc * centroidDelay c pB pU)) := rfl

/-- Entrywise expansion of `farFieldDerivBetaRe`. -/
@[simp]
theorem farFieldDerivBetaRe_apply {NB NU ND T : ℕ} (fc c lam : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (F : Fin T → Matrix (Fin NB) (Fin ND) ℂ) (x : Fin T → Fin ND → ℂ)
    (t : Fin T) (u : Fin NU) :
    farFieldDerivBetaRe fc c lam pB ΦB tildeSB pU ΦU tildeSU F x t u =
      Complex.exp (-Complex.I * (2 * Real.pi * fc * centroidDelay c pB pU)) *
        rxSteeringVec lam ΦU tildeSU (unitLOS pB pU) u *
        (∑ b : Fin NB,
          star (txSteeringVec lam ΦB tildeSB (unitLOS pB pU) b) * (F t *ᵥ x t) b) := rfl

/-- Entrywise expansion of `farFieldDerivBetaIm`. -/
@[simp]
theorem farFieldDerivBetaIm_apply {NB NU ND T : ℕ} (fc c lam : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (F : Fin T → Matrix (Fin NB) (Fin ND) ℂ) (x : Fin T → Fin ND → ℂ)
    (t : Fin T) (u : Fin NU) :
    farFieldDerivBetaIm fc c lam pB ΦB tildeSB pU ΦU tildeSU F x t u =
      Complex.I * farFieldDerivBetaRe fc c lam pB ΦB tildeSB pU ΦU tildeSU F x t u := rfl

/-! ### 2. `HasDerivAt` Theorems for Far-Field Signals -/

/-- Exact far-field signal derivative with respect to destination coordinate $p_{U,k}$,
matching `farFieldDerivDestPos` and `main.tex` lines 560–564 when
$c = f_c \lambda$ and $\mathbf{p}_U \neq \mathbf{p}_B$. -/
theorem hasDerivAt_farFieldSignal_destPos {NB NU ND : ℕ} (β : ℂ) {fc c lam : ℝ}
    (hc : c = fc * lam) (hfc : fc ≠ 0) (hlam : lam ≠ 0)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (F : Matrix (Fin NB) (Fin ND) ℂ) (x : Fin ND → ℂ) (u : Fin NU)
    (hne : pU ≠ pB) (k : Fin 3) :
    HasDerivAt
      (fun s ↦ farFieldSignal β fc c lam pB ΦB tildeSB (Function.update pU k s) ΦU tildeSU F x u)
      (farFieldDerivDestPos β fc c lam pB ΦB tildeSB pU ΦU tildeSU
        (fun _ : Fin 1 ↦ F) (fun _ : Fin 1 ↦ x) k 0 u) (pU k) := by
  have hline := hasDerivAt_update_real pU k
  have hp_eq : Function.update pU k (pU k) = pU := by simp
  have hd_der : HasDerivAt (fun s ↦ centroidDist pB (Function.update pU k s))
      (unitLOS pB pU k) (pU k) := by
    have hc1 := (hp_eq ▸ hasFDerivAt_centroidDist_dest hne).comp_hasDerivAt (pU k) hline
    refine hc1.congr_deriv ?_
    simp only [hp_eq, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      dotProduct_single, mul_one]
  have hΔ_der : HasDerivAt (fun s ↦ unitLOS pB (Function.update pU k s))
      ((centroidDist pB pU ^ 2)⁻¹ •
        (centroidDist pB pU • Pi.single k (1 : ℝ) - unitLOS pB pU k • (pU - pB))) (pU k) := by
    have hΔ1 := (hp_eq ▸ hasFDerivAt_unitLOS_dest hne).comp_hasDerivAt (pU k) hline
    refine hΔ1.congr_deriv ?_
    simp only [hp_eq, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      dotProduct_single, mul_one]
  have hratio : fc / c = 1 / lam := by rw [hc]; field_simp [hfc, hlam]
  have hterm : ∀ b : Fin NB,
      HasDerivAt (fun s ↦ (F *ᵥ x) b *
        (β * Complex.exp (-Complex.I * (2 * Real.pi * fc *
          farFieldDelay c pB ΦB (tildeSB b) (Function.update pU k s) ΦU (tildeSU u)))))
        (β * rxSteeringVec lam ΦU tildeSU (unitLOS pB pU) u *
          star (txSteeringVec lam ΦB tildeSB (unitLOS pB pU) b) *
          (farFieldKDest lam pB ΦB tildeSB pU ΦU (tildeSU u) k b b *
            (Complex.exp (-Complex.I * (2 * Real.pi * fc * centroidDelay c pB pU)) *
              (F *ᵥ x) b))) (pU k) := by
    intro b
    let dΔ : Fin 3 → ℝ := (centroidDist pB pU ^ 2)⁻¹ •
      (centroidDist pB pU • Pi.single k (1 : ℝ) - unitLOS pB pU k • (pU - pB))
    have hdot_der : HasDerivAt
        (fun s ↦ unitLOS pB (Function.update pU k s) ⬝ᵥ
          (localCoord ΦU (tildeSU u) - localCoord ΦB (tildeSB b)))
        (dΔ ⬝ᵥ (localCoord ΦU (tildeSU u) - localCoord ΦB (tildeSB b))) (pU k) := by
      have hi : ∀ i : Fin 3, HasDerivAt (fun s ↦ unitLOS pB (Function.update pU k s) i *
          (localCoord ΦU (tildeSU u) - localCoord ΦB (tildeSB b)) i)
          (dΔ i * (localCoord ΦU (tildeSU u) - localCoord ΦB (tildeSB b)) i) (pU k) :=
        fun i ↦ ((hasDerivAt_pi.mp hΔ_der) i).mul_const _
      exact HasDerivAt.fun_sum fun i _ ↦ hi i
    have hdelay_der : HasDerivAt
        (fun s ↦ farFieldDelay c pB ΦB (tildeSB b) (Function.update pU k s) ΦU (tildeSU u))
        ((unitLOS pB pU k + dΔ ⬝ᵥ (localCoord ΦU (tildeSU u) - localCoord ΦB (tildeSB b))) / c)
        (pU k) := by
      simp only [farFieldDelay_def, centroidDelay_def]
      exact ((hd_der.div_const c).add (hdot_der.div_const c)).congr_deriv (by ring)
    have harg_der : HasDerivAt
        (fun s ↦ (-Complex.I * (2 * (Real.pi : ℂ) * (fc : ℂ))) *
          ((farFieldDelay c pB ΦB (tildeSB b) (Function.update pU k s) ΦU (tildeSU u) : ℝ) : ℂ))
        ((-Complex.I * (2 * (Real.pi : ℂ) * (fc : ℂ))) *
          (((unitLOS pB pU k + dΔ ⬝ᵥ (localCoord ΦU (tildeSU u) -
            localCoord ΦB (tildeSB b))) / c : ℝ) : ℂ)) (pU k) :=
      (hdelay_der.ofReal_comp).const_mul _
    have hexp := harg_der.cexp
    have hmul := (hexp.const_mul β).const_mul ((F *ᵥ x) b)
    have hexp0 : Complex.exp (-Complex.I * (2 * Real.pi * fc *
        farFieldDelay c pB ΦB (tildeSB b) pU ΦU (tildeSU u))) =
        Complex.exp (-Complex.I * (2 * Real.pi * fc * centroidDelay c pB pU)) *
          rxSteeringVec lam ΦU tildeSU (unitLOS pB pU) u *
          star (txSteeringVec lam ΦB tildeSB (unitLOS pB pU) b) := by
      have hch := (farFieldChannel_apply_eq_exp_farFieldDelay (1 : ℂ) hc hfc hlam pB ΦB tildeSB
        pU ΦU tildeSU u b).symm
      simpa [farFieldChannel_apply] using hch
    have hrate :
        (2 * Real.pi * fc * ((unitLOS pB pU k +
          dΔ ⬝ᵥ (localCoord ΦU (tildeSU u) - localCoord ΦB (tildeSB b))) / c) : ℝ) =
        (2 * Real.pi / lam) * (localCoord ΦU (tildeSU u) ⬝ᵥ dΔ -
          dΔ ⬝ᵥ localCoord ΦB (tildeSB b) + unitLOS pB pU k) := by
      have h1 : fc * ((unitLOS pB pU k +
          dΔ ⬝ᵥ (localCoord ΦU (tildeSU u) - localCoord ΦB (tildeSB b))) / c) =
          (fc / c) * (unitLOS pB pU k +
            dΔ ⬝ᵥ (localCoord ΦU (tildeSU u) - localCoord ΦB (tildeSB b))) := by ring
      have hcomm : dΔ ⬝ᵥ localCoord ΦU (tildeSU u) = localCoord ΦU (tildeSU u) ⬝ᵥ dΔ :=
        dotProduct_comm _ _
      calc
        2 * Real.pi * fc * ((unitLOS pB pU k +
            dΔ ⬝ᵥ (localCoord ΦU (tildeSU u) - localCoord ΦB (tildeSB b))) / c)
            = 2 * Real.pi * (fc * ((unitLOS pB pU k +
                dΔ ⬝ᵥ (localCoord ΦU (tildeSU u) - localCoord ΦB (tildeSB b))) / c)) := by ring
        _ = 2 * Real.pi * ((fc / c) * (unitLOS pB pU k +
              dΔ ⬝ᵥ (localCoord ΦU (tildeSU u) - localCoord ΦB (tildeSB b)))) := by rw [h1]
        _ = (2 * Real.pi / lam) * (localCoord ΦU (tildeSU u) ⬝ᵥ dΔ -
              dΔ ⬝ᵥ localCoord ΦB (tildeSB b) + unitLOS pB pU k) := by
            rw [hratio, dotProduct_sub, hcomm]; ring
    have hrateC : ((2 * Real.pi * fc * ((unitLOS pB pU k +
        dΔ ⬝ᵥ (localCoord ΦU (tildeSU u) - localCoord ΦB (tildeSB b))) / c) : ℝ) : ℂ) =
        ((2 * Real.pi / lam : ℝ) : ℂ) *
          (((localCoord ΦU (tildeSU u) ⬝ᵥ dΔ - dΔ ⬝ᵥ localCoord ΦB (tildeSB b) +
            unitLOS pB pU k : ℝ) : ℂ)) := by
      exact_mod_cast hrate
    have hderiv_eq :
        (F *ᵥ x) b * (β * (Complex.exp ((-Complex.I * (2 * (Real.pi : ℂ) * (fc : ℂ))) *
            ((farFieldDelay c pB ΦB (tildeSB b) (Function.update pU k (pU k)) ΦU (tildeSU u) : ℝ) :
              ℂ)) *
            ((-Complex.I * (2 * (Real.pi : ℂ) * (fc : ℂ))) *
              (((unitLOS pB pU k + dΔ ⬝ᵥ (localCoord ΦU (tildeSU u) -
                localCoord ΦB (tildeSB b))) / c : ℝ) : ℂ)))) =
        β * rxSteeringVec lam ΦU tildeSU (unitLOS pB pU) u *
          star (txSteeringVec lam ΦB tildeSB (unitLOS pB pU) b) *
          (farFieldKDest lam pB ΦB tildeSB pU ΦU (tildeSU u) k b b *
            (Complex.exp (-Complex.I * (2 * Real.pi * fc * centroidDelay c pB pU)) *
              (F *ᵥ x) b)) := by
      simp only [Function.update_eq_self, farFieldKDest, Matrix.diagonal_apply_eq]
      have hargL : (-Complex.I * (2 * (Real.pi : ℂ) * (fc : ℂ))) *
          ((farFieldDelay c pB ΦB (tildeSB b) pU ΦU (tildeSU u) : ℝ) : ℂ) =
          -Complex.I * (2 * Real.pi * fc *
            farFieldDelay c pB ΦB (tildeSB b) pU ΦU (tildeSU u)) := by ring
      rw [hargL, hexp0]
      have hprodC : (-Complex.I * (2 * (Real.pi : ℂ) * (fc : ℂ))) *
          (((unitLOS pB pU k + dΔ ⬝ᵥ (localCoord ΦU (tildeSU u) -
            localCoord ΦB (tildeSB b))) / c : ℝ) : ℂ) =
          (-Complex.I * ((2 * Real.pi / lam : ℝ) : ℂ) *
            (((localCoord ΦU (tildeSU u) ⬝ᵥ dΔ - dΔ ⬝ᵥ localCoord ΦB (tildeSB b) +
              unitLOS pB pU k : ℝ) : ℂ))) := by
        calc
          (-Complex.I * (2 * (Real.pi : ℂ) * (fc : ℂ))) *
              (((unitLOS pB pU k + dΔ ⬝ᵥ (localCoord ΦU (tildeSU u) -
                localCoord ΦB (tildeSB b))) / c : ℝ) : ℂ)
              = -Complex.I * (((2 * Real.pi * fc * ((unitLOS pB pU k + dΔ ⬝ᵥ
                  (localCoord ΦU (tildeSU u) - localCoord ΦB (tildeSB b))) / c) : ℝ) : ℂ)) := by
                push_cast; ring
          _ = -Complex.I * (((2 * Real.pi / lam : ℝ) : ℂ) *
                (((localCoord ΦU (tildeSU u) ⬝ᵥ dΔ - dΔ ⬝ᵥ localCoord ΦB (tildeSB b) +
                  unitLOS pB pU k : ℝ) : ℂ))) := by rw [hrateC]
          _ = _ := by ring
      rw [hprodC]
      dsimp only [dΔ]
      ring
    refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · congr 2
      exact congrArg Complex.exp (by ring)
    · exact hderiv_eq
  have hsum := HasDerivAt.fun_sum fun b (_ : b ∈ (Finset.univ : Finset (Fin NB))) ↦ hterm b
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · rw [farFieldSignal_def, mulVec, dotProduct]
    simp only [farFieldChannel_apply_eq_exp_farFieldDelay β hc hfc hlam pB ΦB tildeSB
      (Function.update pU k s) ΦU tildeSU u]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  · rw [farFieldDerivDestPos_apply, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hdiag : (farFieldKDest lam pB ΦB tildeSB pU ΦU (tildeSU u) k *ᵥ
        (Complex.exp (-Complex.I * (2 * Real.pi * fc * centroidDelay c pB pU)) •
          (F *ᵥ x))) b =
        farFieldKDest lam pB ΦB tildeSB pU ΦU (tildeSU u) k b b *
          (Complex.exp (-Complex.I * (2 * Real.pi * fc * centroidDelay c pB pU)) *
            (F *ᵥ x) b) := by
      simp only [farFieldKDest, Matrix.mulVec_diagonal, Matrix.diagonal_apply_eq, Pi.smul_apply,
        smul_eq_mul]
    rw [hdiag]
    ring

/-- Exact far-field signal derivative with respect to source coordinate $p_{B,k}$,
matching `farFieldDerivSourcePos`. -/
theorem hasDerivAt_farFieldSignal_sourcePos {NB NU ND : ℕ} (β : ℂ) {fc c lam : ℝ}
    (hc : c = fc * lam) (hfc : fc ≠ 0) (hlam : lam ≠ 0)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (F : Matrix (Fin NB) (Fin ND) ℂ) (x : Fin ND → ℂ) (u : Fin NU)
    (hne : pU ≠ pB) (k : Fin 3) :
    HasDerivAt
      (fun s ↦ farFieldSignal β fc c lam (Function.update pB k s) ΦB tildeSB pU ΦU tildeSU F x u)
      (farFieldDerivSourcePos β fc c lam pB ΦB tildeSB pU ΦU tildeSU
        (fun _ : Fin 1 ↦ F) (fun _ : Fin 1 ↦ x) k 0 u) (pB k) := by
  have hdest := hasDerivAt_farFieldSignal_destPos (pB := 0) (pU := pU - pB) β hc hfc hlam
    ΦB tildeSB ΦU tildeSU F x u (sub_ne_zero.mpr hne) k
  have heq : (fun s ↦ farFieldSignal β fc c lam 0 ΦB tildeSB (Function.update (pU - pB) k s)
      ΦU tildeSU F x u) =
      (fun s ↦ farFieldSignal β fc c lam (Function.update pB k (pU k - s)) ΦB tildeSB pU ΦU
        tildeSU F x u) := by
    ext s
    have hvec : Function.update (pU - pB) k s - 0 = pU - Function.update pB k (pU k - s) := by
      ext i
      by_cases hi : i = k <;> simp [hi]
    have hcd : centroidDist 0 (Function.update (pU - pB) k s) =
        centroidDist (Function.update pB k (pU k - s)) pU := by
      simp [centroidDist_def, hvec]
    have hlos : unitLOS 0 (Function.update (pU - pB) k s) =
        unitLOS (Function.update pB k (pU k - s)) pU := by
      simp [unitLOS_def, hcd, hvec]
    simp only [farFieldSignal_apply_eq, centroidDelay_def, hlos, hcd]
  rw [heq] at hdest
  have hlin : HasDerivAt (fun s ↦ pU k - s) (-1 : ℝ) (pB k) := by
    simpa [sub_eq_add_neg] using ((hasDerivAt_id (pB k)).neg).const_add (pU k)
  have hcomp : HasDerivAt (fun s ↦ farFieldSignal β fc c lam
      (Function.update pB k (pU k - (pU k - s))) ΦB tildeSB pU ΦU tildeSU F x u)
      ((-1 : ℝ) • farFieldDerivDestPos β fc c lam 0 ΦB tildeSB (pU - pB) ΦU tildeSU
        (fun _ : Fin 1 ↦ F) (fun _ : Fin 1 ↦ x) k 0 u) (pB k) := by
    have hp : (pU - pB) k = pU k - pB k := rfl
    rw [hp] at hdest
    exact HasDerivAt.scomp (pB k) hdest hlin
  have heq2 : (fun s ↦ farFieldSignal β fc c lam (Function.update pB k (pU k - (pU k - s)))
      ΦB tildeSB pU ΦU tildeSU F x u) =
      (fun s ↦
        farFieldSignal β fc c lam (Function.update pB k s) ΦB tildeSB pU ΦU tildeSU F x u) := by
    ext s; simp [sub_sub_cancel]
  rw [heq2] at hcomp
  refine hcomp.congr_deriv ?_
  have hcd0 : centroidDist 0 (pU - pB) = centroidDist pB pU := by simp [centroidDist_def]
  have hlos0 : unitLOS 0 (pU - pB) = unitLOS pB pU := by simp [unitLOS_def, hcd0]
  have hK : farFieldKSource lam pB ΦB tildeSB pU ΦU (tildeSU u) k =
      -farFieldKDest lam 0 ΦB tildeSB (pU - pB) ΦU (tildeSU u) k := by
    simp [farFieldKSource, farFieldKDest, hcd0, hlos0]
  simp only [farFieldDerivDestPos_apply, farFieldDerivSourcePos_apply, hlos0, hK, Matrix.neg_mulVec,
    dotProduct_neg, centroidDelay_def, hcd0, real_smul, Complex.ofReal_neg, Complex.ofReal_one]
  ring

/-- Exact far-field signal derivative with respect to destination Euler angle $\Phi_{U,k}$,
matching `farFieldDerivDestEuler`:
$\nabla_{\Phi_{U,k}} \boldsymbol{\mu}_t^{\mathrm{FF}} = \beta \tilde{\mathbf{P}}_{\Phi_{U,k}}
\mathbf{a}_{UB} \mathbf{a}_{BU}^H e^{-j 2\pi f_c \tau_{BU}} \mathbf{F}_t \mathbf{x}_t$. -/
theorem hasDerivAt_farFieldSignal_destEuler {NB NU ND : ℕ} (β : ℂ) (fc c lam : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (F : Matrix (Fin NB) (Fin ND) ℂ) (x : Fin ND → ℂ) (u : Fin NU) (k : Fin 3) :
    HasDerivAt
      (fun s ↦ farFieldSignal β fc c lam pB ΦB tildeSB pU (Function.update ΦU k s) tildeSU F x u)
      (farFieldDerivDestEuler β fc c lam pB ΦB tildeSB pU ΦU tildeSU
        (fun _ : Fin 1 ↦ F) (fun _ : Fin 1 ↦ x) k 0 u) (ΦU k) := by
  have hdot : HasDerivAt
      (fun s ↦ localCoord (Function.update ΦU k s) (tildeSU u) ⬝ᵥ unitLOS pB pU)
      ((orientationMatrixDeriv ΦU k *ᵥ tildeSU u) ⬝ᵥ unitLOS pB pU) (ΦU k) :=
    HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_localCoord ΦU (tildeSU u) k i).mul_const _
  have harg : HasDerivAt
      (fun s ↦ -Complex.I * ((2 * Real.pi / lam) *
        (localCoord (Function.update ΦU k s) (tildeSU u) ⬝ᵥ unitLOS pB pU)))
      ((-Complex.I * ((2 * Real.pi / lam : ℝ) : ℂ)) *
        (((orientationMatrixDeriv ΦU k *ᵥ tildeSU u) ⬝ᵥ unitLOS pB pU : ℝ) : ℂ)) (ΦU k) := by
    have h1 := (hdot.ofReal_comp).const_mul (-Complex.I * ((2 * Real.pi / lam : ℝ) : ℂ))
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    push_cast
    ring
  have hexp := harg.cexp
  have hconst := hexp.mul_const (β * Complex.exp (-Complex.I * (2 * Real.pi * fc *
    centroidDelay c pB pU)) *
    (∑ b : Fin NB, star (txSteeringVec lam ΦB tildeSB (unitLOS pB pU) b) * (F *ᵥ x) b))
  refine (hconst.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · rw [farFieldSignal_apply_eq, rxSteeringVec_apply]
    ring
  · simp only [farFieldDerivDestEuler_apply, farFieldPtilde, Matrix.mulVec_diagonal,
      rxSteeringVec_apply, Function.update_eq_self]
    push_cast
    ring

/-- Exact far-field signal derivative with respect to source Euler angle $\Phi_{B,k}$,
matching `farFieldDerivSourceEuler`:
$\nabla_{\Phi_{B,k}} \mu_{t,u}^{\mathrm{FF}} = \beta [\mathbf{a}_{UB}]_u \mathbf{a}_{BU}^H
\mathbf{P}_{\Phi_{B,k}} e^{-j 2\pi f_c \tau_{BU}} \mathbf{F}_t \mathbf{x}_t$. -/
theorem hasDerivAt_farFieldSignal_sourceEuler {NB NU ND : ℕ} (β : ℂ) (fc c lam : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (F : Matrix (Fin NB) (Fin ND) ℂ) (x : Fin ND → ℂ) (u : Fin NU) (k : Fin 3) :
    HasDerivAt
      (fun s ↦ farFieldSignal β fc c lam pB (Function.update ΦB k s) tildeSB pU ΦU tildeSU F x u)
      (farFieldDerivSourceEuler β fc c lam pB ΦB tildeSB pU ΦU tildeSU
        (fun _ : Fin 1 ↦ F) (fun _ : Fin 1 ↦ x) k 0 u) (ΦB k) := by
  have hterm : ∀ b : Fin NB,
      HasDerivAt (fun s ↦ star (txSteeringVec lam (Function.update ΦB k s) tildeSB
          (unitLOS pB pU) b) * (F *ᵥ x) b)
        (star (txSteeringVec lam ΦB tildeSB (unitLOS pB pU) b) *
          (farFieldP lam pB ΦB tildeSB pU k b b * (F *ᵥ x) b)) (ΦB k) := by
    intro b
    have hdot : HasDerivAt
        (fun s ↦ localCoord (Function.update ΦB k s) (tildeSB b) ⬝ᵥ unitLOS pB pU)
        ((orientationMatrixDeriv ΦB k *ᵥ tildeSB b) ⬝ᵥ unitLOS pB pU) (ΦB k) :=
      HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_localCoord ΦB (tildeSB b) k i).mul_const _
    have harg : HasDerivAt
        (fun s ↦ (Complex.I * ((2 * Real.pi / lam : ℝ) : ℂ)) *
          ((localCoord (Function.update ΦB k s) (tildeSB b) ⬝ᵥ unitLOS pB pU : ℝ) : ℂ))
        ((Complex.I * ((2 * Real.pi / lam : ℝ) : ℂ)) *
          (((orientationMatrixDeriv ΦB k *ᵥ tildeSB b) ⬝ᵥ unitLOS pB pU : ℝ) : ℂ)) (ΦB k) :=
      (hdot.ofReal_comp).const_mul _
    have hexp := harg.cexp.mul_const ((F *ᵥ x) b)
    have hstar : ∀ s, star (txSteeringVec lam s tildeSB (unitLOS pB pU) b) =
        Complex.exp ((Complex.I * ((2 * Real.pi / lam : ℝ) : ℂ)) *
          ((localCoord s (tildeSB b) ⬝ᵥ unitLOS pB pU : ℝ) : ℂ)) := by
      intro s
      rw [txSteeringVec_apply, Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg,
        map_div₀, map_ofNat]
      push_cast
      ring
    have hderiv_eq :
        Complex.exp ((Complex.I * ((2 * Real.pi / lam : ℝ) : ℂ)) *
            ((localCoord (Function.update ΦB k (ΦB k)) (tildeSB b) ⬝ᵥ unitLOS pB pU : ℝ) : ℂ)) *
            ((Complex.I * ((2 * Real.pi / lam : ℝ) : ℂ)) *
              (((orientationMatrixDeriv ΦB k *ᵥ tildeSB b) ⬝ᵥ unitLOS pB pU : ℝ) : ℂ)) *
            (F *ᵥ x) b =
        star (txSteeringVec lam ΦB tildeSB (unitLOS pB pU) b) *
          (farFieldP lam pB ΦB tildeSB pU k b b * (F *ᵥ x) b) := by
      simp only [farFieldP, Matrix.diagonal_apply_eq]
      rw [hstar ΦB, Function.update_eq_self, dotProduct_comm (unitLOS pB pU)]
      ring
    refine (hexp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · rw [hstar]
    · exact hderiv_eq
  have hsum := HasDerivAt.fun_sum fun b (_ : b ∈ (Finset.univ : Finset (Fin NB))) ↦ hterm b
  have hmul := hsum.const_mul (β * Complex.exp (-Complex.I * (2 * Real.pi * fc *
    centroidDelay c pB pU)) * rxSteeringVec lam ΦU tildeSU (unitLOS pB pU) u)
  refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · rw [farFieldSignal_apply_eq]
  · simp only [farFieldDerivSourceEuler_apply, dotProduct]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hdiag : (farFieldP lam pB ΦB tildeSB pU k *ᵥ
        (Complex.exp (-Complex.I * (2 * Real.pi * fc * centroidDelay c pB pU)) • (F *ᵥ x))) b =
        farFieldP lam pB ΦB tildeSB pU k b b *
          (Complex.exp (-Complex.I * (2 * Real.pi * fc * centroidDelay c pB pU)) * (F *ᵥ x) b) := by
      simp only [farFieldP, Matrix.mulVec_diagonal, Matrix.diagonal_apply_eq, Pi.smul_apply,
        smul_eq_mul]
    rw [hdiag]
    ring

/-- Exact far-field signal derivative with respect to the real part $\beta_{\mathrm{R}}$ of
the complex path gain, matching `farFieldDerivBetaRe`. -/
theorem hasDerivAt_farFieldSignal_betaRe {NB NU ND : ℕ} (βR βI : ℝ) (fc c lam : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (F : Matrix (Fin NB) (Fin ND) ℂ) (x : Fin ND → ℂ) (u : Fin NU) :
    HasDerivAt
      (fun r : ℝ ↦ farFieldSignal (r + Complex.I * βI) fc c lam pB ΦB tildeSB pU ΦU tildeSU F x u)
      (farFieldDerivBetaRe fc c lam pB ΦB tildeSB pU ΦU tildeSU
        (fun _ : Fin 1 ↦ F) (fun _ : Fin 1 ↦ x) 0 u) βR := by
  let S₀ : ℂ := farFieldDerivBetaRe fc c lam pB ΦB tildeSB pU ΦU tildeSU
    (fun _ : Fin 1 ↦ F) (fun _ : Fin 1 ↦ x) 0 u
  have heq : (fun r : ℝ ↦ farFieldSignal (r + Complex.I * βI) fc c lam pB ΦB tildeSB pU ΦU tildeSU
      F x u) =
      (fun r : ℝ ↦ (r : ℂ) * S₀ + (Complex.I * (βI : ℂ)) * S₀) := by
    ext r
    rw [farFieldSignal_apply_eq]
    simp only [S₀, farFieldDerivBetaRe_apply]
    ring
  rw [heq]
  have hid : HasDerivAt (fun r : ℝ ↦ (r : ℂ)) 1 βR := (hasDerivAt_id βR).ofReal_comp
  exact ((hid.mul_const S₀).add_const _).congr_deriv (by simp [S₀])

/-- Exact far-field signal derivative with respect to the imaginary part $\beta_{\mathrm{I}}$ of
the complex path gain, matching `farFieldDerivBetaIm`. -/
theorem hasDerivAt_farFieldSignal_betaIm {NB NU ND : ℕ} (βR βI : ℝ) (fc c lam : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (F : Matrix (Fin NB) (Fin ND) ℂ) (x : Fin ND → ℂ) (u : Fin NU) :
    HasDerivAt
      (fun r : ℝ ↦
        farFieldSignal (βR + Complex.I * r) fc c lam pB ΦB tildeSB pU ΦU tildeSU F x u)
      (farFieldDerivBetaIm fc c lam pB ΦB tildeSB pU ΦU tildeSU
        (fun _ : Fin 1 ↦ F) (fun _ : Fin 1 ↦ x) 0 u) βI := by
  let S₀ : ℂ := farFieldDerivBetaRe fc c lam pB ΦB tildeSB pU ΦU tildeSU
    (fun _ : Fin 1 ↦ F) (fun _ : Fin 1 ↦ x) 0 u
  have heq : (fun r : ℝ ↦ farFieldSignal (βR + Complex.I * r) fc c lam pB ΦB tildeSB pU ΦU tildeSU
      F x u) =
      (fun r : ℝ ↦ (Complex.I * (r : ℂ)) * S₀ + (βR : ℂ) * S₀) := by
    ext r
    rw [farFieldSignal_apply_eq]
    simp only [S₀, farFieldDerivBetaRe_apply]
    ring
  rw [heq]
  have hid : HasDerivAt (fun r : ℝ ↦ Complex.I * (r : ℂ)) Complex.I βI := by
    have h1 : HasDerivAt (fun r : ℝ ↦ (r : ℂ)) 1 βI := (hasDerivAt_id βI).ofReal_comp
    simpa using h1.const_mul Complex.I
  exact ((hid.mul_const S₀).add_const _).congr_deriv (by simp [S₀, farFieldDerivBetaIm_apply])

end Papers.arxiv_2307_00078
