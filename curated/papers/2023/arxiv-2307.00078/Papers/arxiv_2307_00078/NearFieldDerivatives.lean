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
# Near-Field Propagation Distance and Signal First Derivatives (Section III-B)

Formalizes the exact partial derivatives (`HasDerivAt`) of near-field spherical-wavefront
distances $d_{bu}$ and received signals $\boldsymbol{\mu}_t^{\mathrm{NF}}$ with respect to
destination/source positions $(\mathbf{p}_U, \mathbf{p}_B)$, Euler orientation angles
$(\mathbf{\Phi}_U, \mathbf{\Phi}_B)$, and complex path gain $(\beta_{\mathrm{R}},
\beta_{\mathrm{I}})$ (`arXiv:2307.00078v1`, Section III-B).

## Main declarations

- `Papers.arxiv_2307_00078.hasDerivAt_nearFieldDist_destPos`,
  `Papers.arxiv_2307_00078.hasDerivAt_nearFieldDist_sourcePos`,
  `Papers.arxiv_2307_00078.hasDerivAt_nearFieldDist_destEuler`,
  `Papers.arxiv_2307_00078.hasDerivAt_nearFieldDist_sourceEuler`: partial derivatives of
  antenna-pair Euclidean distance $d_{bu}$.
- `Papers.arxiv_2307_00078.nearFieldDerivDestPos`,
  `Papers.arxiv_2307_00078.nearFieldDerivSourcePos`,
  `Papers.arxiv_2307_00078.nearFieldDerivDestEuler`,
  `Papers.arxiv_2307_00078.nearFieldDerivSourceEuler`,
  `Papers.arxiv_2307_00078.nearFieldDerivBetaRe`,
  `Papers.arxiv_2307_00078.nearFieldDerivBetaIm`: exact near-field signal partial derivatives.
- `Papers.arxiv_2307_00078.hasDerivAt_nearFieldSignal_destPos`,
  `Papers.arxiv_2307_00078.hasDerivAt_nearFieldSignal_sourcePos`,
  `Papers.arxiv_2307_00078.hasDerivAt_nearFieldSignal_destEuler`,
  `Papers.arxiv_2307_00078.hasDerivAt_nearFieldSignal_sourceEuler`,
  `Papers.arxiv_2307_00078.hasDerivAt_nearFieldSignal_betaRe`,
  `Papers.arxiv_2307_00078.hasDerivAt_nearFieldSignal_betaIm`: `HasDerivAt` proofs matching the
  near-field partial derivative formulas.

## Source correspondence

- `main.tex` Section III-B (`First Derivatives under the
  Near-Field Model`, lines 604–644).
-/

public section

noncomputable section

namespace Papers.arxiv_2307_00078

open Complex Real Matrix

/-! ### 1. Near-Field Distance Derivatives -/

/-- Partial derivative of the near-field antenna-pair distance
$d_{bu} = \|\mathbf{p}_u - \mathbf{p}_b\|_2$ with respect to destination centroid coordinate
$p_{U,k}$ (`k : Fin 3`): $\frac{\partial d_{bu}}{\partial p_{U,k}} = \frac{(\mathbf{p}_u -
\mathbf{p}_b)_k}{d_{bu}}$. -/
theorem hasDerivAt_nearFieldDist_destPos (pB ΦB tildeSb pU ΦU tildeSu : Fin 3 → ℝ)
    (hne : globalCoord pU ΦU tildeSu ≠ globalCoord pB ΦB tildeSb) (k : Fin 3) :
    HasDerivAt (fun s ↦ nearFieldDist pB ΦB tildeSb (Function.update pU k s) ΦU tildeSu)
      ((globalCoord pU ΦU tildeSu - globalCoord pB ΦB tildeSb) k /
        nearFieldDist pB ΦB tildeSb pU ΦU tildeSu) (pU k) := by
  have hline : HasDerivAt (fun s ↦ Function.update pU k s + localCoord ΦU tildeSu)
      (Pi.single k (1 : ℝ)) (pU k) :=
    (hasDerivAt_update_real pU k).add_const _
  have hd_eq : Function.update pU k (pU k) + localCoord ΦU tildeSu =
      globalCoord pU ΦU tildeSu := by
    simp [globalCoord_def]
  have hcomp := (hd_eq ▸ hasFDerivAt_centroidDist_dest hne).comp_hasDerivAt (pU k) hline
  refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp [nearFieldDist_def, globalCoord_def]
  · simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      unitLOS_def, smul_dotProduct, dotProduct_single, mul_one, smul_eq_mul, nearFieldDist_def,
      Pi.sub_apply, hd_eq]
    ring

/-- Partial derivative of the near-field antenna-pair distance $d_{bu}$ with respect to source
centroid coordinate $p_{B,k}$ (`k : Fin 3`): $\frac{\partial d_{bu}}{\partial p_{B,k}} =
-\frac{(\mathbf{p}_u - \mathbf{p}_b)_k}{d_{bu}}$. -/
theorem hasDerivAt_nearFieldDist_sourcePos (pB ΦB tildeSb pU ΦU tildeSu : Fin 3 → ℝ)
    (hne : globalCoord pU ΦU tildeSu ≠ globalCoord pB ΦB tildeSb) (k : Fin 3) :
    HasDerivAt (fun s ↦ nearFieldDist (Function.update pB k s) ΦB tildeSb pU ΦU tildeSu)
      (-((globalCoord pU ΦU tildeSu - globalCoord pB ΦB tildeSb) k /
        nearFieldDist pB ΦB tildeSb pU ΦU tildeSu)) (pB k) := by
  have hline : HasDerivAt (fun s ↦ Function.update pB k s + localCoord ΦB tildeSb)
      (Pi.single k (1 : ℝ)) (pB k) :=
    (hasDerivAt_update_real pB k).add_const _
  have hd_eq : Function.update pB k (pB k) + localCoord ΦB tildeSb =
      globalCoord pB ΦB tildeSb := by
    simp [globalCoord_def]
  have hcomp := (hd_eq ▸ hasFDerivAt_centroidDist_source hne).comp_hasDerivAt (pB k) hline
  refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp [nearFieldDist_def, globalCoord_def]
  · simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      unitLOS_def, smul_dotProduct, dotProduct_single, mul_one, smul_eq_mul, nearFieldDist_def,
      Pi.sub_apply, hd_eq]
    ring

/-- Partial derivative of the near-field antenna-pair distance $d_{bu}$ with respect to
destination Euler angle $\Phi_{U,k}$ (`k : Fin 3`):
$\frac{\partial d_{bu}}{\partial \Phi_{U,k}} = \frac{(\mathbf{p}_u - \mathbf{p}_b)^T}{d_{bu}}
\frac{\partial \mathbf{Q}_U}{\partial \Phi_{U,k}} \tilde{\mathbf{s}}_u$. -/
theorem hasDerivAt_nearFieldDist_destEuler (pB ΦB tildeSb pU ΦU tildeSu : Fin 3 → ℝ)
    (hne : globalCoord pU ΦU tildeSu ≠ globalCoord pB ΦB tildeSb) (k : Fin 3) :
    HasDerivAt (fun s ↦ nearFieldDist pB ΦB tildeSb pU (Function.update ΦU k s) tildeSu)
      (((globalCoord pU ΦU tildeSu - globalCoord pB ΦB tildeSb) ⬝ᵥ
        (orientationMatrixDeriv ΦU k *ᵥ tildeSu)) /
        nearFieldDist pB ΦB tildeSb pU ΦU tildeSu) (ΦU k) := by
  have hcurve : HasDerivAt (fun s ↦ globalCoord pU (Function.update ΦU k s) tildeSu)
      (orientationMatrixDeriv ΦU k *ᵥ tildeSu) (ΦU k) := by
    rw [hasDerivAt_pi]
    intro i
    simpa [globalCoord_def] using (hasDerivAt_localCoord ΦU tildeSu k i).const_add (pU i)
  have hd_eq : globalCoord pU (Function.update ΦU k (ΦU k)) tildeSu =
      globalCoord pU ΦU tildeSu := by
    simp
  have hcomp := (hd_eq ▸ hasFDerivAt_centroidDist_dest hne).comp_hasDerivAt (ΦU k) hcurve
  refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp [nearFieldDist_def]
  · simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      unitLOS_def, smul_dotProduct, smul_eq_mul, nearFieldDist_def, hd_eq]
    ring

/-- Partial derivative of the near-field antenna-pair distance $d_{bu}$ with respect to source
Euler angle $\Phi_{B,k}$ (`k : Fin 3`):
$\frac{\partial d_{bu}}{\partial \Phi_{B,k}} = -\frac{(\mathbf{p}_u - \mathbf{p}_b)^T}{d_{bu}}
\frac{\partial \mathbf{Q}_B}{\partial \Phi_{B,k}} \tilde{\mathbf{s}}_b$. -/
theorem hasDerivAt_nearFieldDist_sourceEuler (pB ΦB tildeSb pU ΦU tildeSu : Fin 3 → ℝ)
    (hne : globalCoord pU ΦU tildeSu ≠ globalCoord pB ΦB tildeSb) (k : Fin 3) :
    HasDerivAt (fun s ↦ nearFieldDist pB (Function.update ΦB k s) tildeSb pU ΦU tildeSu)
      (-((globalCoord pU ΦU tildeSu - globalCoord pB ΦB tildeSb) ⬝ᵥ
        (orientationMatrixDeriv ΦB k *ᵥ tildeSb)) /
        nearFieldDist pB ΦB tildeSb pU ΦU tildeSu) (ΦB k) := by
  have hcurve : HasDerivAt (fun s ↦ globalCoord pB (Function.update ΦB k s) tildeSb)
      (orientationMatrixDeriv ΦB k *ᵥ tildeSb) (ΦB k) := by
    rw [hasDerivAt_pi]
    intro i
    simpa [globalCoord_def] using (hasDerivAt_localCoord ΦB tildeSb k i).const_add (pB i)
  have hd_eq : globalCoord pB (Function.update ΦB k (ΦB k)) tildeSb =
      globalCoord pB ΦB tildeSb := by
    simp
  have hcomp := (hd_eq ▸ hasFDerivAt_centroidDist_source hne).comp_hasDerivAt (ΦB k) hcurve
  refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp [nearFieldDist_def]
  · simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      unitLOS_def, smul_dotProduct, smul_eq_mul, nearFieldDist_def, hd_eq]
    ring

/-! ### 2. Near-Field Signal Partial Derivatives and `HasDerivAt` Theorems -/

/-- Exact near-field signal derivative
$\frac{\partial \mu_{t,u}^{\mathrm{NF}}}{\partial \Phi_{B,k}}$ for $k \in \mathrm{Fin}\; 3$. -/
@[expose] def nearFieldDerivSourceEuler {NB NU ND T : ℕ} (β : ℂ) (fc c : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (F : Fin T → Matrix (Fin NB) (Fin ND) ℂ) (x : Fin T → Fin ND → ℂ)
    (k : Fin 3) (t : Fin T) (u : Fin NU) : ℂ :=
  (-Complex.I * (2 * Real.pi * fc)) * β *
    ∑ b : Fin NB,
      ((((-((globalCoord pU ΦU (tildeSU u) - globalCoord pB ΦB (tildeSB b)) ⬝ᵥ
        (orientationMatrixDeriv ΦB k *ᵥ tildeSB b)) /
        nearFieldDist pB ΦB (tildeSB b) pU ΦU (tildeSU u)) / c : ℝ) : ℂ)) *
      (∑ d : Fin ND, F t b d * x t d) *
      Complex.exp (-Complex.I * (2 * Real.pi * fc *
        nearFieldDelay c pB ΦB (tildeSB b) pU ΦU (tildeSU u)))

/-- Exact near-field signal derivative
$\frac{\partial \mu_{t,u}^{\mathrm{NF}}}{\partial p_{U,k}}$ for $k \in \mathrm{Fin}\; 3$. -/
@[expose] def nearFieldDerivDestPos {NB NU ND T : ℕ} (β : ℂ) (fc c : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (F : Fin T → Matrix (Fin NB) (Fin ND) ℂ) (x : Fin T → Fin ND → ℂ)
    (k : Fin 3) (t : Fin T) (u : Fin NU) : ℂ :=
  (-Complex.I * (2 * Real.pi * fc)) * β *
    ∑ b : Fin NB,
      ((((globalCoord pU ΦU (tildeSU u) - globalCoord pB ΦB (tildeSB b)) k /
        nearFieldDist pB ΦB (tildeSB b) pU ΦU (tildeSU u)) / c : ℝ) : ℂ) *
      (∑ d : Fin ND, F t b d * x t d) *
      Complex.exp (-Complex.I * (2 * Real.pi * fc *
        nearFieldDelay c pB ΦB (tildeSB b) pU ΦU (tildeSU u)))

/-- Exact near-field signal derivative
$\frac{\partial \mu_{t,u}^{\mathrm{NF}}}{\partial p_{B,k}}$ for $k \in \mathrm{Fin}\; 3$. -/
@[expose] def nearFieldDerivSourcePos {NB NU ND T : ℕ} (β : ℂ) (fc c : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (F : Fin T → Matrix (Fin NB) (Fin ND) ℂ) (x : Fin T → Fin ND → ℂ)
    (k : Fin 3) (t : Fin T) (u : Fin NU) : ℂ :=
  (-Complex.I * (2 * Real.pi * fc)) * β *
    ∑ b : Fin NB,
      ((((-(globalCoord pU ΦU (tildeSU u) - globalCoord pB ΦB (tildeSB b)) k) /
        nearFieldDist pB ΦB (tildeSB b) pU ΦU (tildeSU u)) / c : ℝ) : ℂ) *
      (∑ d : Fin ND, F t b d * x t d) *
      Complex.exp (-Complex.I * (2 * Real.pi * fc *
        nearFieldDelay c pB ΦB (tildeSB b) pU ΦU (tildeSU u)))

/-- Exact near-field signal derivative
$\frac{\partial \mu_{t,u}^{\mathrm{NF}}}{\partial \Phi_{U,k}}$ for $k \in \mathrm{Fin}\; 3$. -/
@[expose] def nearFieldDerivDestEuler {NB NU ND T : ℕ} (β : ℂ) (fc c : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (F : Fin T → Matrix (Fin NB) (Fin ND) ℂ) (x : Fin T → Fin ND → ℂ)
    (k : Fin 3) (t : Fin T) (u : Fin NU) : ℂ :=
  (-Complex.I * (2 * Real.pi * fc)) * β *
    ∑ b : Fin NB,
      (((((globalCoord pU ΦU (tildeSU u) - globalCoord pB ΦB (tildeSB b)) ⬝ᵥ
        (orientationMatrixDeriv ΦU k *ᵥ tildeSU u)) /
        nearFieldDist pB ΦB (tildeSB b) pU ΦU (tildeSU u)) / c : ℝ) : ℂ) *
      (∑ d : Fin ND, F t b d * x t d) *
      Complex.exp (-Complex.I * (2 * Real.pi * fc *
        nearFieldDelay c pB ΦB (tildeSB b) pU ΦU (tildeSU u)))

/-- Exact near-field signal derivative
$\frac{\partial \mu_{t,u}^{\mathrm{NF}}}{\partial \beta_{\mathrm{R}}}$. -/
@[expose] def nearFieldDerivBetaRe {NB NU ND T : ℕ} (fc c : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (F : Fin T → Matrix (Fin NB) (Fin ND) ℂ) (x : Fin T → Fin ND → ℂ)
    (t : Fin T) (u : Fin NU) : ℂ :=
  ∑ b : Fin NB, ∑ d : Fin ND,
    F t b d * x t d * Complex.exp (-Complex.I * (2 * Real.pi * fc *
      nearFieldDelay c pB ΦB (tildeSB b) pU ΦU (tildeSU u)))

/-- Exact near-field signal derivative
$\frac{\partial \mu_{t,u}^{\mathrm{NF}}}{\partial \beta_{\mathrm{I}}}$. -/
@[expose] def nearFieldDerivBetaIm {NB NU ND T : ℕ} (fc c : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (F : Fin T → Matrix (Fin NB) (Fin ND) ℂ) (x : Fin T → Fin ND → ℂ)
    (t : Fin T) (u : Fin NU) : ℂ :=
  Complex.I * nearFieldDerivBetaRe fc c pB ΦB tildeSB pU ΦU tildeSU F x t u

/-- Entrywise expansion of `nearFieldDerivSourceEuler`. -/
@[simp]
theorem nearFieldDerivSourceEuler_apply {NB NU ND T : ℕ} (β : ℂ) (fc c : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (F : Fin T → Matrix (Fin NB) (Fin ND) ℂ) (x : Fin T → Fin ND → ℂ)
    (k : Fin 3) (t : Fin T) (u : Fin NU) :
    nearFieldDerivSourceEuler β fc c pB ΦB tildeSB pU ΦU tildeSU F x k t u =
      (-Complex.I * (2 * Real.pi * fc)) * β *
        ∑ b : Fin NB,
          ((((-((globalCoord pU ΦU (tildeSU u) - globalCoord pB ΦB (tildeSB b)) ⬝ᵥ
            (orientationMatrixDeriv ΦB k *ᵥ tildeSB b)) /
            nearFieldDist pB ΦB (tildeSB b) pU ΦU (tildeSU u)) / c : ℝ) : ℂ)) *
          (∑ d : Fin ND, F t b d * x t d) *
          Complex.exp (-Complex.I * (2 * Real.pi * fc *
            nearFieldDelay c pB ΦB (tildeSB b) pU ΦU (tildeSU u))) := rfl

/-- Entrywise expansion of `nearFieldDerivDestPos`. -/
@[simp]
theorem nearFieldDerivDestPos_apply {NB NU ND T : ℕ} (β : ℂ) (fc c : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (F : Fin T → Matrix (Fin NB) (Fin ND) ℂ) (x : Fin T → Fin ND → ℂ)
    (k : Fin 3) (t : Fin T) (u : Fin NU) :
    nearFieldDerivDestPos β fc c pB ΦB tildeSB pU ΦU tildeSU F x k t u =
      (-Complex.I * (2 * Real.pi * fc)) * β *
        ∑ b : Fin NB,
          ((((globalCoord pU ΦU (tildeSU u) - globalCoord pB ΦB (tildeSB b)) k /
            nearFieldDist pB ΦB (tildeSB b) pU ΦU (tildeSU u)) / c : ℝ) : ℂ) *
          (∑ d : Fin ND, F t b d * x t d) *
          Complex.exp (-Complex.I * (2 * Real.pi * fc *
            nearFieldDelay c pB ΦB (tildeSB b) pU ΦU (tildeSU u))) := rfl

/-- Entrywise expansion of `nearFieldDerivSourcePos`. -/
@[simp]
theorem nearFieldDerivSourcePos_apply {NB NU ND T : ℕ} (β : ℂ) (fc c : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (F : Fin T → Matrix (Fin NB) (Fin ND) ℂ) (x : Fin T → Fin ND → ℂ)
    (k : Fin 3) (t : Fin T) (u : Fin NU) :
    nearFieldDerivSourcePos β fc c pB ΦB tildeSB pU ΦU tildeSU F x k t u =
      (-Complex.I * (2 * Real.pi * fc)) * β *
        ∑ b : Fin NB,
          ((((-(globalCoord pU ΦU (tildeSU u) - globalCoord pB ΦB (tildeSB b)) k) /
            nearFieldDist pB ΦB (tildeSB b) pU ΦU (tildeSU u)) / c : ℝ) : ℂ) *
          (∑ d : Fin ND, F t b d * x t d) *
          Complex.exp (-Complex.I * (2 * Real.pi * fc *
            nearFieldDelay c pB ΦB (tildeSB b) pU ΦU (tildeSU u))) := rfl

/-- Entrywise expansion of `nearFieldDerivDestEuler`. -/
@[simp]
theorem nearFieldDerivDestEuler_apply {NB NU ND T : ℕ} (β : ℂ) (fc c : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (F : Fin T → Matrix (Fin NB) (Fin ND) ℂ) (x : Fin T → Fin ND → ℂ)
    (k : Fin 3) (t : Fin T) (u : Fin NU) :
    nearFieldDerivDestEuler β fc c pB ΦB tildeSB pU ΦU tildeSU F x k t u =
      (-Complex.I * (2 * Real.pi * fc)) * β *
        ∑ b : Fin NB,
          (((((globalCoord pU ΦU (tildeSU u) - globalCoord pB ΦB (tildeSB b)) ⬝ᵥ
            (orientationMatrixDeriv ΦU k *ᵥ tildeSU u)) /
            nearFieldDist pB ΦB (tildeSB b) pU ΦU (tildeSU u)) / c : ℝ) : ℂ) *
          (∑ d : Fin ND, F t b d * x t d) *
          Complex.exp (-Complex.I * (2 * Real.pi * fc *
            nearFieldDelay c pB ΦB (tildeSB b) pU ΦU (tildeSU u))) := rfl

/-- Entrywise expansion of `nearFieldDerivBetaRe`. -/
@[simp]
theorem nearFieldDerivBetaRe_apply {NB NU ND T : ℕ} (fc c : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (F : Fin T → Matrix (Fin NB) (Fin ND) ℂ) (x : Fin T → Fin ND → ℂ)
    (t : Fin T) (u : Fin NU) :
    nearFieldDerivBetaRe fc c pB ΦB tildeSB pU ΦU tildeSU F x t u =
      ∑ b : Fin NB, ∑ d : Fin ND,
        F t b d * x t d * Complex.exp (-Complex.I * (2 * Real.pi * fc *
          nearFieldDelay c pB ΦB (tildeSB b) pU ΦU (tildeSU u))) := rfl

/-- Entrywise expansion of `nearFieldDerivBetaIm`. -/
@[simp]
theorem nearFieldDerivBetaIm_apply {NB NU ND T : ℕ} (fc c : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (F : Fin T → Matrix (Fin NB) (Fin ND) ℂ) (x : Fin T → Fin ND → ℂ)
    (t : Fin T) (u : Fin NU) :
    nearFieldDerivBetaIm fc c pB ΦB tildeSB pU ΦU tildeSU F x t u =
      Complex.I * nearFieldDerivBetaRe fc c pB ΦB tildeSB pU ΦU tildeSU F x t u := rfl

/-- General chain rule for the derivative of `nearFieldSignal` with respect to any scalar
parameter `s ↦ dCurve b s` entering through the near-field propagation delays $\tau_{bu}(s)$. -/
theorem hasDerivAt_nearFieldSignal_of_delay {NB ND : ℕ} (β : ℂ) (fc c : ℝ)
    (F : Matrix (Fin NB) (Fin ND) ℂ) (x : Fin ND → ℂ)
    (dCurve : Fin NB → ℝ → ℝ) (d₀ d' : Fin NB → ℝ) (s₀ : ℝ)
    (hd : ∀ b, HasDerivAt (dCurve b) (d' b) s₀)
    (h0 : ∀ b, dCurve b s₀ = d₀ b) :
    HasDerivAt
      (fun s ↦ ∑ b : Fin NB, ∑ d : Fin ND,
        F b d * x d * (β * Complex.exp (-Complex.I * (2 * Real.pi * fc * (dCurve b s / c)))))
      ((-Complex.I * (2 * Real.pi * fc)) * β *
        ∑ b : Fin NB, ((d' b / c : ℝ) : ℂ) *
          (∑ d : Fin ND, F b d * x d) *
          Complex.exp (-Complex.I * (2 * Real.pi * fc * (d₀ b / c)))) s₀ := by
  have hterm : ∀ b : Fin NB,
      HasDerivAt (fun s ↦ (∑ d : Fin ND, F b d * x d) *
        (β * Complex.exp (-Complex.I * (2 * Real.pi * fc * (dCurve b s / c)))))
        ((-Complex.I * (2 * Real.pi * fc)) * β * ((d' b / c : ℝ) : ℂ) *
          (∑ d : Fin ND, F b d * x d) *
          Complex.exp (-Complex.I * (2 * Real.pi * fc * (d₀ b / c)))) s₀ := by
    intro b
    have hτ : HasDerivAt (fun s ↦ (dCurve b s / c : ℝ)) (d' b / c) s₀ :=
      (hd b).div_const c
    have hτC : HasDerivAt (fun s ↦ ((dCurve b s / c : ℝ) : ℂ)) ((d' b / c : ℝ) : ℂ) s₀ :=
      hτ.ofReal_comp
    have harg : HasDerivAt
        (fun s ↦ (-Complex.I * (2 * (Real.pi : ℂ) * (fc : ℂ))) * ((dCurve b s / c : ℝ) : ℂ))
        ((-Complex.I * (2 * (Real.pi : ℂ) * (fc : ℂ))) * ((d' b / c : ℝ) : ℂ)) s₀ :=
      hτC.const_mul _
    have hexp : HasDerivAt
        (fun s ↦ Complex.exp
          ((-Complex.I * (2 * (Real.pi : ℂ) * (fc : ℂ))) * ((dCurve b s / c : ℝ) : ℂ)))
        (Complex.exp
          ((-Complex.I * (2 * (Real.pi : ℂ) * (fc : ℂ))) * ((d₀ b / c : ℝ) : ℂ)) *
          ((-Complex.I * (2 * (Real.pi : ℂ) * (fc : ℂ))) * ((d' b / c : ℝ) : ℂ))) s₀ := by
      rw [← h0 b]
      exact harg.cexp
    have hmul := (hexp.const_mul β).const_mul (∑ d : Fin ND, F b d * x d)
    refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · congr 2
      exact congrArg Complex.exp (by push_cast; ring)
    · have hexp_eq : Complex.exp
          ((-Complex.I * (2 * (Real.pi : ℂ) * (fc : ℂ))) * ((d₀ b / c : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * (2 * Real.pi * fc * (d₀ b / c))) :=
        congrArg Complex.exp (by push_cast; ring)
      rw [hexp_eq]
      push_cast
      ring
  have hsum := HasDerivAt.fun_sum fun b (_ : b ∈ (Finset.univ : Finset (Fin NB))) ↦ hterm b
  convert hsum using 1
  · ext s
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_mul]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ by ring

/-- Exact near-field signal derivative with respect to destination coordinate $p_{U,k}$,
showing that `HasDerivAt` matches `nearFieldDerivDestPos`. -/
theorem hasDerivAt_nearFieldSignal_destPos {NB NU ND : ℕ} (β : ℂ) (fc c : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (F : Matrix (Fin NB) (Fin ND) ℂ) (x : Fin ND → ℂ) (u : Fin NU)
    (hne : ∀ b : Fin NB, globalCoord pU ΦU (tildeSU u) ≠ globalCoord pB ΦB (tildeSB b))
    (k : Fin 3) :
    HasDerivAt
      (fun s ↦ nearFieldSignal β fc c pB ΦB tildeSB (Function.update pU k s) ΦU tildeSU F x u)
      (nearFieldDerivDestPos β fc c pB ΦB tildeSB pU ΦU tildeSU
        (fun _ : Fin 1 ↦ F) (fun _ : Fin 1 ↦ x) k 0 u) (pU k) := by
  have h := hasDerivAt_nearFieldSignal_of_delay β fc c F x
    (fun b s ↦ nearFieldDist pB ΦB (tildeSB b) (Function.update pU k s) ΦU (tildeSU u))
    (fun b ↦ nearFieldDist pB ΦB (tildeSB b) pU ΦU (tildeSU u))
    (fun b ↦ (globalCoord pU ΦU (tildeSU u) - globalCoord pB ΦB (tildeSB b)) k /
      nearFieldDist pB ΦB (tildeSB b) pU ΦU (tildeSU u))
    (pU k)
    (fun b ↦ hasDerivAt_nearFieldDist_destPos pB ΦB (tildeSB b) pU ΦU (tildeSU u) (hne b) k)
    (fun b ↦ by simp)
  convert h using 1
  · ext s
    rw [nearFieldSignal_apply_eq_sum]
    simp only [nearFieldChannel_apply, nearFieldDelay_def, Complex.ofReal_div]
  · simp only [nearFieldDerivDestPos, nearFieldDelay_def, Complex.ofReal_div]

/-- Exact near-field signal derivative with respect to source coordinate $p_{B,k}$,
showing that `HasDerivAt` matches `nearFieldDerivSourcePos`. -/
theorem hasDerivAt_nearFieldSignal_sourcePos {NB NU ND : ℕ} (β : ℂ) (fc c : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (F : Matrix (Fin NB) (Fin ND) ℂ) (x : Fin ND → ℂ) (u : Fin NU)
    (hne : ∀ b : Fin NB, globalCoord pU ΦU (tildeSU u) ≠ globalCoord pB ΦB (tildeSB b))
    (k : Fin 3) :
    HasDerivAt
      (fun s ↦ nearFieldSignal β fc c (Function.update pB k s) ΦB tildeSB pU ΦU tildeSU F x u)
      (nearFieldDerivSourcePos β fc c pB ΦB tildeSB pU ΦU tildeSU
        (fun _ : Fin 1 ↦ F) (fun _ : Fin 1 ↦ x) k 0 u) (pB k) := by
  have h := hasDerivAt_nearFieldSignal_of_delay β fc c F x
    (fun b s ↦ nearFieldDist (Function.update pB k s) ΦB (tildeSB b) pU ΦU (tildeSU u))
    (fun b ↦ nearFieldDist pB ΦB (tildeSB b) pU ΦU (tildeSU u))
    (fun b ↦ -((globalCoord pU ΦU (tildeSU u) - globalCoord pB ΦB (tildeSB b)) k /
      nearFieldDist pB ΦB (tildeSB b) pU ΦU (tildeSU u)))
    (pB k)
    (fun b ↦ hasDerivAt_nearFieldDist_sourcePos pB ΦB (tildeSB b) pU ΦU (tildeSU u) (hne b) k)
    (fun b ↦ by simp)
  convert h using 1
  · ext s
    rw [nearFieldSignal_apply_eq_sum]
    simp only [nearFieldChannel_apply, nearFieldDelay_def, Complex.ofReal_div]
  · simp only [nearFieldDerivSourcePos, nearFieldDelay_def, Complex.ofReal_div, Complex.ofReal_neg,
      neg_div]

/-- Exact near-field signal derivative with respect to destination Euler angle $\Phi_{U,k}$,
showing that `HasDerivAt` matches `nearFieldDerivDestEuler`. -/
theorem hasDerivAt_nearFieldSignal_destEuler {NB NU ND : ℕ} (β : ℂ) (fc c : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (F : Matrix (Fin NB) (Fin ND) ℂ) (x : Fin ND → ℂ) (u : Fin NU)
    (hne : ∀ b : Fin NB, globalCoord pU ΦU (tildeSU u) ≠ globalCoord pB ΦB (tildeSB b))
    (k : Fin 3) :
    HasDerivAt
      (fun s ↦ nearFieldSignal β fc c pB ΦB tildeSB pU (Function.update ΦU k s) tildeSU F x u)
      (nearFieldDerivDestEuler β fc c pB ΦB tildeSB pU ΦU tildeSU
        (fun _ : Fin 1 ↦ F) (fun _ : Fin 1 ↦ x) k 0 u) (ΦU k) := by
  have h := hasDerivAt_nearFieldSignal_of_delay β fc c F x
    (fun b s ↦ nearFieldDist pB ΦB (tildeSB b) pU (Function.update ΦU k s) (tildeSU u))
    (fun b ↦ nearFieldDist pB ΦB (tildeSB b) pU ΦU (tildeSU u))
    (fun b ↦ ((globalCoord pU ΦU (tildeSU u) - globalCoord pB ΦB (tildeSB b)) ⬝ᵥ
      (orientationMatrixDeriv ΦU k *ᵥ tildeSU u)) /
      nearFieldDist pB ΦB (tildeSB b) pU ΦU (tildeSU u))
    (ΦU k)
    (fun b ↦ hasDerivAt_nearFieldDist_destEuler pB ΦB (tildeSB b) pU ΦU (tildeSU u) (hne b) k)
    (fun b ↦ by simp)
  convert h using 1
  · ext s
    rw [nearFieldSignal_apply_eq_sum]
    simp only [nearFieldChannel_apply, nearFieldDelay_def, Complex.ofReal_div]
  · simp only [nearFieldDerivDestEuler, nearFieldDelay_def, Complex.ofReal_div]

/-- Exact near-field signal derivative with respect to source Euler angle $\Phi_{B,k}$,
showing that `HasDerivAt` matches `nearFieldDerivSourceEuler`. -/
theorem hasDerivAt_nearFieldSignal_sourceEuler {NB NU ND : ℕ} (β : ℂ) (fc c : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (F : Matrix (Fin NB) (Fin ND) ℂ) (x : Fin ND → ℂ) (u : Fin NU)
    (hne : ∀ b : Fin NB, globalCoord pU ΦU (tildeSU u) ≠ globalCoord pB ΦB (tildeSB b))
    (k : Fin 3) :
    HasDerivAt
      (fun s ↦ nearFieldSignal β fc c pB (Function.update ΦB k s) tildeSB pU ΦU tildeSU F x u)
      (nearFieldDerivSourceEuler β fc c pB ΦB tildeSB pU ΦU tildeSU
        (fun _ : Fin 1 ↦ F) (fun _ : Fin 1 ↦ x) k 0 u) (ΦB k) := by
  have h := hasDerivAt_nearFieldSignal_of_delay β fc c F x
    (fun b s ↦ nearFieldDist pB (Function.update ΦB k s) (tildeSB b) pU ΦU (tildeSU u))
    (fun b ↦ nearFieldDist pB ΦB (tildeSB b) pU ΦU (tildeSU u))
    (fun b ↦ -((globalCoord pU ΦU (tildeSU u) - globalCoord pB ΦB (tildeSB b)) ⬝ᵥ
      (orientationMatrixDeriv ΦB k *ᵥ tildeSB b)) /
      nearFieldDist pB ΦB (tildeSB b) pU ΦU (tildeSU u))
    (ΦB k)
    (fun b ↦ hasDerivAt_nearFieldDist_sourceEuler pB ΦB (tildeSB b) pU ΦU (tildeSU u) (hne b) k)
    (fun b ↦ by simp)
  convert h using 1
  · ext s
    rw [nearFieldSignal_apply_eq_sum]
    simp only [nearFieldChannel_apply, nearFieldDelay_def, Complex.ofReal_div]
  · simp only [nearFieldDerivSourceEuler, nearFieldDelay_def, Complex.ofReal_div]

/-- Exact near-field signal derivative with respect to the real part $\beta_{\mathrm{R}}$ of
the complex path gain, matching `nearFieldDerivBetaRe`. -/
theorem hasDerivAt_nearFieldSignal_betaRe {NB NU ND : ℕ} (βR βI : ℝ) (fc c : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (F : Matrix (Fin NB) (Fin ND) ℂ) (x : Fin ND → ℂ) (u : Fin NU) :
    HasDerivAt
      (fun r : ℝ ↦ nearFieldSignal (r + Complex.I * βI) fc c pB ΦB tildeSB pU ΦU tildeSU F x u)
      (nearFieldDerivBetaRe fc c pB ΦB tildeSB pU ΦU tildeSU
        (fun _ : Fin 1 ↦ F) (fun _ : Fin 1 ↦ x) 0 u) βR := by
  let S₀ : ℂ := nearFieldDerivBetaRe fc c pB ΦB tildeSB pU ΦU tildeSU
    (fun _ : Fin 1 ↦ F) (fun _ : Fin 1 ↦ x) 0 u
  have heq : (fun r : ℝ ↦ nearFieldSignal (r + Complex.I * βI) fc c pB ΦB tildeSB pU ΦU tildeSU
      F x u) =
      (fun r : ℝ ↦ (r : ℂ) * S₀ + Complex.I * (βI : ℂ) * S₀) := by
    ext r
    rw [nearFieldSignal_apply_eq_sum]
    simp only [nearFieldChannel_apply, S₀, nearFieldDerivBetaRe, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ by ring
  rw [heq]
  have hid : HasDerivAt (fun r : ℝ ↦ (r : ℂ)) 1 βR := (hasDerivAt_id βR).ofReal_comp
  exact ((hid.mul_const S₀).add_const _).congr_deriv (by simp [S₀])

/-- Exact near-field signal derivative with respect to the imaginary part $\beta_{\mathrm{I}}$
of the complex path gain, matching `nearFieldDerivBetaIm`. -/
theorem hasDerivAt_nearFieldSignal_betaIm {NB NU ND : ℕ} (βR βI : ℝ) (fc c : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (F : Matrix (Fin NB) (Fin ND) ℂ) (x : Fin ND → ℂ) (u : Fin NU) :
    HasDerivAt
      (fun r : ℝ ↦ nearFieldSignal (βR + Complex.I * r) fc c pB ΦB tildeSB pU ΦU tildeSU F x u)
      (nearFieldDerivBetaIm fc c pB ΦB tildeSB pU ΦU tildeSU
        (fun _ : Fin 1 ↦ F) (fun _ : Fin 1 ↦ x) 0 u) βI := by
  let S₀ : ℂ := nearFieldDerivBetaRe fc c pB ΦB tildeSB pU ΦU tildeSU
    (fun _ : Fin 1 ↦ F) (fun _ : Fin 1 ↦ x) 0 u
  have heq : (fun r : ℝ ↦ nearFieldSignal (βR + Complex.I * r) fc c pB ΦB tildeSB pU ΦU tildeSU
      F x u) =
      (fun r : ℝ ↦ (Complex.I * (r : ℂ)) * S₀ + (βR : ℂ) * S₀) := by
    ext r
    rw [nearFieldSignal_apply_eq_sum]
    simp only [nearFieldChannel_apply, S₀, nearFieldDerivBetaRe, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ by ring
  rw [heq]
  have hid : HasDerivAt (fun r : ℝ ↦ Complex.I * (r : ℂ)) Complex.I βI := by
    have h1 : HasDerivAt (fun r : ℝ ↦ (r : ℂ)) 1 βI := (hasDerivAt_id βI).ofReal_comp
    simpa using h1.const_mul Complex.I
  exact ((hid.mul_const S₀).add_const _).congr_deriv (by simp [S₀, nearFieldDerivBetaIm_apply])

end Papers.arxiv_2307_00078
