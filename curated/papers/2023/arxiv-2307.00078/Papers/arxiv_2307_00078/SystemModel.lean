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

public import PaperLib.Dynamics.RigidBody.EulerAngles
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# Single-Anchor Near-Field and Far-Field System Model

Formalizes the 3D geometry, orientation matrices, array coordinates, near-field spherical-wavefront
channel and signal models, and far-field plane-wave steering-vector approximations of
`arXiv:2307.00078v1` (Section II).

## Main declarations

- `Papers.arxiv_2307_00078.orientationMatrix`: 3D yaw-pitch-roll rotation matrix in $SO(3)$
  parametrized by Euler angles $(\alpha, \psi, \varphi)$.
- `Papers.arxiv_2307_00078.directionVec`: unit line-of-sight direction vector parametrized by
  azimuth and elevation angles.
- `Papers.arxiv_2307_00078.nearFieldChannel`, `Papers.arxiv_2307_00078.nearFieldSignal`:
  spherical-wavefront MIMO channel matrix and noise-free received signal vector.
- `Papers.arxiv_2307_00078.txSteeringVec`, `Papers.arxiv_2307_00078.rxSteeringVec`,
  `Papers.arxiv_2307_00078.farFieldSignal`: plane-wave array steering vectors and rank-1
  far-field noise-free received signal model.

## Source correspondence

- `main.tex` Section II (`System Model`, lines 471–492):
  `orientationMatrix`, `directionVec`, `localCoord`, `globalCoord`, `centroidDist`, `unitLOS`.
- `main.tex` Section II-A (`Signal Model`, lines 493–518):
  `fraunhoferDist`, `nearFieldDist`, `nearFieldDelay`, `nearFieldChannel`, `nearFieldSignal`,
  `farFieldDelay`,
  `txSteeringVec`, `rxSteeringVec`, `farFieldSignal`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_00078

open Complex Real Matrix

/-! ### 1. 3D Orientation Matrices and Line-of-Sight Geometry -/

/-- The 3D orientation matrix $\mathbf{Q}(\mathbf{\Phi}) = R_z(\alpha) R_y(\psi) R_x(\varphi)$
parametrized by Euler angles $\mathbf{\Phi} = [\alpha, \psi, \varphi]^T \in \mathbb{R}^3$. -/
@[expose] def orientationMatrix (Φ : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Dynamics.rotMatZ (Φ 0) * Dynamics.rotMatY (Φ 1) * Dynamics.rotMatX (Φ 2)

/-- Definitional expansion of `orientationMatrix`. -/
theorem orientationMatrix_def (Φ : Fin 3 → ℝ) :
    orientationMatrix Φ =
      Dynamics.rotMatZ (Φ 0) * Dynamics.rotMatY (Φ 1) * Dynamics.rotMatX (Φ 2) := rfl

/-- Zero Euler angles yield the $3 \times 3$ identity orientation matrix. -/
@[simp]
theorem orientationMatrix_zero : orientationMatrix 0 = 1 := by
  simp [orientationMatrix_def]

/-- Every orientation matrix `orientationMatrix Φ` belongs to the special orthogonal group
$SO(3)$. -/
theorem orientationMatrix_mem_specialOrthogonalGroup (Φ : Fin 3 → ℝ) :
    orientationMatrix Φ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [orientationMatrix_def]
  exact Submonoid.mul_mem _
    (Submonoid.mul_mem _
      (Dynamics.rotMatZ_mem_specialOrthogonalGroup (Φ 0))
      (Dynamics.rotMatY_mem_specialOrthogonalGroup (Φ 1)))
    (Dynamics.rotMatX_mem_specialOrthogonalGroup (Φ 2))

/-- Right orthogonality $\mathbf{Q}(\mathbf{\Phi}) \mathbf{Q}(\mathbf{\Phi})^T = \mathbf{I}_3$. -/
@[simp]
theorem orientationMatrix_mul_transpose (Φ : Fin 3 → ℝ) :
    orientationMatrix Φ * (orientationMatrix Φ)ᵀ = 1 := by
  have h := orientationMatrix_mem_specialOrthogonalGroup Φ
  exact (Matrix.mem_orthogonalGroup_iff _ _).mp
    ((Matrix.mem_specialOrthogonalGroup_iff).mp h).1

/-- Left orthogonality $\mathbf{Q}(\mathbf{\Phi})^T \mathbf{Q}(\mathbf{\Phi}) = \mathbf{I}_3$. -/
@[simp]
theorem transpose_mul_orientationMatrix (Φ : Fin 3 → ℝ) :
    (orientationMatrix Φ)ᵀ * orientationMatrix Φ = 1 := by
  have h := orientationMatrix_mem_specialOrthogonalGroup Φ
  have ho : orientationMatrix Φ ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    ((Matrix.mem_specialOrthogonalGroup_iff).mp h).1
  exact (Matrix.mem_orthogonalGroup_iff' _ _).mp ho

/-- Determinant of `orientationMatrix Φ` equals $1$. -/
@[simp]
theorem det_orientationMatrix (Φ : Fin 3 → ℝ) : (orientationMatrix Φ).det = 1 :=
  ((Matrix.mem_specialOrthogonalGroup_iff).mp
    (orientationMatrix_mem_specialOrthogonalGroup Φ)).2

/-- Left multiplication by `(orientationMatrix Φ)ᵀ` preserves Euclidean dot products. -/
theorem dotProduct_transpose_orientationMatrix_mulVec (Φ : Fin 3 → ℝ) (u v : Fin 3 → ℝ) :
    ((orientationMatrix Φ)ᵀ *ᵥ u) ⬝ᵥ ((orientationMatrix Φ)ᵀ *ᵥ v) = u ⬝ᵥ v := by
  calc
    ((orientationMatrix Φ)ᵀ *ᵥ u) ⬝ᵥ ((orientationMatrix Φ)ᵀ *ᵥ v)
        = (((orientationMatrix Φ)ᵀ *ᵥ u) ᵥ* (orientationMatrix Φ)ᵀ) ⬝ᵥ v :=
          Matrix.dotProduct_mulVec _ _ _
    _ = ((orientationMatrix Φ *ᵥ ((orientationMatrix Φ)ᵀ *ᵥ u))) ⬝ᵥ v := by
          rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    _ = (((orientationMatrix Φ * (orientationMatrix Φ)ᵀ) *ᵥ u)) ⬝ᵥ v := by
          rw [Matrix.mulVec_mulVec]
    _ = u ⬝ᵥ v := by rw [orientationMatrix_mul_transpose, Matrix.one_mulVec]

/-- Unit direction vector
$\mathbf{\Delta}(\phi, \theta) = [\cos \phi \sin \theta, \sin \phi \sin \theta, \cos \theta]^T$
parametrized by azimuth $\phi$ and elevation $\theta$. -/
@[expose] def directionVec (φ θ : ℝ) : Fin 3 → ℝ :=
  ![Real.cos φ * Real.sin θ, Real.sin φ * Real.sin θ, Real.cos θ]

/-- Definitional expansion of `directionVec`. -/
theorem directionVec_def (φ θ : ℝ) :
    directionVec φ θ = ![Real.cos φ * Real.sin θ, Real.sin φ * Real.sin θ, Real.cos θ] := rfl

/-- The squared Euclidean norm `directionVec φ θ ⬝ᵥ directionVec φ θ` equals $1$. -/
@[simp]
theorem dotProduct_directionVec_self (φ θ : ℝ) :
    directionVec φ θ ⬝ᵥ directionVec φ θ = 1 := by
  simp only [directionVec_def, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
  have h1 : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  have h2 : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  linear_combination (Real.sin θ ^ 2) * h1 + h2

/-! ### 2. Antenna Array Geometry and Distances -/

/-- Rotated local position $\mathbf{s}_i = \mathbf{Q}(\mathbf{\Phi}) \tilde{\mathbf{s}}_i$ of
an antenna element relative to its node centroid. -/
@[expose] def localCoord (Φ : Fin 3 → ℝ) (tildeS : Fin 3 → ℝ) : Fin 3 → ℝ :=
  orientationMatrix Φ *ᵥ tildeS

/-- Definitional expansion of `localCoord`. -/
theorem localCoord_def (Φ : Fin 3 → ℝ) (tildeS : Fin 3 → ℝ) :
    localCoord Φ tildeS = orientationMatrix Φ *ᵥ tildeS := rfl

/-- Global position $\mathbf{p}_i = \mathbf{p} + \mathbf{Q}(\mathbf{\Phi}) \tilde{\mathbf{s}}_i$
of an antenna element with node centroid $\mathbf{p}$ and Euler angles $\mathbf{\Phi}$. -/
@[expose] def globalCoord (p Φ tildeS : Fin 3 → ℝ) : Fin 3 → ℝ :=
  p + localCoord Φ tildeS

/-- Definitional expansion of `globalCoord`. -/
theorem globalCoord_def (p Φ tildeS : Fin 3 → ℝ) :
    globalCoord p Φ tildeS = p + localCoord Φ tildeS := rfl

/-- Matrix of local rotated antenna positions
$\mathbf{S} = [\mathbf{s}_1, \dots, \mathbf{s}_N] \in \mathbb{R}^{3 \times N}$
for an $N$-element array with reference coordinates $\tilde{\mathbf{s}}_n$. -/
@[expose] def localCoordMatrix {N : ℕ} (Φ : Fin 3 → ℝ) (tildeS : Fin N → Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin N) ℝ :=
  Matrix.of fun i n ↦ localCoord Φ (tildeS n) i

/-- Entry `(i, n)` of `localCoordMatrix`. -/
@[simp]
theorem localCoordMatrix_apply {N : ℕ} (Φ : Fin 3 → ℝ) (tildeS : Fin N → Fin 3 → ℝ)
    (i : Fin 3) (n : Fin N) :
    localCoordMatrix Φ tildeS i n = localCoord Φ (tildeS n) i := rfl

/-- Euclidean distance $d_{BU} = \|\mathbf{p}_U - \mathbf{p}_B\|_2$ between source centroid
$\mathbf{p}_B$ and destination centroid $\mathbf{p}_U$. -/
@[expose] def centroidDist (pB pU : Fin 3 → ℝ) : ℝ :=
  Real.sqrt ((pU - pB) ⬝ᵥ (pU - pB))

/-- Definitional expansion of `centroidDist`. -/
theorem centroidDist_def (pB pU : Fin 3 → ℝ) :
    centroidDist pB pU = Real.sqrt ((pU - pB) ⬝ᵥ (pU - pB)) := rfl

/-- Nonnegativity of `centroidDist pB pU`. -/
theorem centroidDist_nonneg (pB pU : Fin 3 → ℝ) : 0 ≤ centroidDist pB pU :=
  Real.sqrt_nonneg _

/-- Squared centroid distance equals the Euclidean self-dot-product of `pU - pB`. -/
theorem centroidDist_sq (pB pU : Fin 3 → ℝ) :
    centroidDist pB pU ^ 2 = (pU - pB) ⬝ᵥ (pU - pB) := by
  rw [centroidDist_def]
  exact Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)

/-- `centroidDist pB pU` is strictly positive whenever `pU ≠ pB`. -/
theorem centroidDist_pos_of_ne {pB pU : Fin 3 → ℝ} (hne : pU ≠ pB) :
    0 < centroidDist pB pU := by
  rw [centroidDist_def]
  apply Real.sqrt_pos.mpr
  have hdiff : pU - pB ≠ 0 := sub_ne_zero.mpr hne
  have hex : ∃ i : Fin 3, (pU - pB) i ≠ 0 := Function.ne_iff.mp hdiff
  rcases hex with ⟨i₀, hi₀⟩
  calc
    0 < (pU - pB) i₀ * (pU - pB) i₀ := mul_self_pos.mpr hi₀
    _ ≤ ∑ i : Fin 3, (pU - pB) i * (pU - pB) i :=
      Finset.single_le_sum (fun i _ ↦ mul_self_nonneg ((pU - pB) i)) (Finset.mem_univ i₀)

/-- Unit line-of-sight vector $\mathbf{\Delta}_{BU} = (\mathbf{p}_U - \mathbf{p}_B) / d_{BU}$
from source centroid $\mathbf{p}_B$ to destination centroid $\mathbf{p}_U$. -/
@[expose] def unitLOS (pB pU : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (centroidDist pB pU)⁻¹ • (pU - pB)

/-- Definitional expansion of `unitLOS`. -/
theorem unitLOS_def (pB pU : Fin 3 → ℝ) :
    unitLOS pB pU = (centroidDist pB pU)⁻¹ • (pU - pB) := rfl

/-- Decomposition $\mathbf{p}_U = \mathbf{p}_B + d_{BU} \mathbf{\Delta}_{BU}$ when
$\mathbf{p}_U \neq \mathbf{p}_B$. -/
theorem destCentroid_eq_source_add_dist_smul_unitLOS {pB pU : Fin 3 → ℝ} (hne : pU ≠ pB) :
    pU = pB + centroidDist pB pU • unitLOS pB pU := by
  have hd : centroidDist pB pU ≠ 0 := (centroidDist_pos_of_ne hne).ne'
  rw [unitLOS_def, smul_smul, mul_inv_cancel₀ hd, one_smul, add_sub_cancel]

/-- Euclidean self-dot-product of `unitLOS pB pU` equals $1$ whenever `pU ≠ pB`. -/
theorem dotProduct_unitLOS_self {pB pU : Fin 3 → ℝ} (hne : pU ≠ pB) :
    unitLOS pB pU ⬝ᵥ unitLOS pB pU = 1 := by
  have hd : centroidDist pB pU ≠ 0 := (centroidDist_pos_of_ne hne).ne'
  rw [unitLOS_def, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← centroidDist_sq]
  field_simp [hd]

/-- Centroid propagation delay $\tau_{BU} = d_{BU} / c$. -/
@[expose] def centroidDelay (c : ℝ) (pB pU : Fin 3 → ℝ) : ℝ :=
  centroidDist pB pU / c

/-- Definitional expansion of `centroidDelay`. -/
theorem centroidDelay_def (c : ℝ) (pB pU : Fin 3 → ℝ) :
    centroidDelay c pB pU = centroidDist pB pU / c := rfl

/-- Fraunhofer far-field boundary distance $d_{\mathrm{f}} = 2 D^2 / \lambda$. -/
@[expose] def fraunhoferDist (D lam : ℝ) : ℝ :=
  2 * D ^ 2 / lam

/-- Definitional expansion of `fraunhoferDist`. -/
theorem fraunhoferDist_def (D lam : ℝ) :
    fraunhoferDist D lam = 2 * D ^ 2 / lam := rfl

/-! ### 3. Near-Field and Far-Field Channel and Signal Models -/

/-- Near-field Euclidean distance $d_{bu} = \|\mathbf{p}_u - \mathbf{p}_b\|_2$ between source
antenna $b$ and destination antenna $u$. -/
@[expose] def nearFieldDist (pB ΦB tildeSb pU ΦU tildeSu : Fin 3 → ℝ) : ℝ :=
  centroidDist (globalCoord pB ΦB tildeSb) (globalCoord pU ΦU tildeSu)

/-- Definitional expansion of `nearFieldDist`. -/
theorem nearFieldDist_def (pB ΦB tildeSb pU ΦU tildeSu : Fin 3 → ℝ) :
    nearFieldDist pB ΦB tildeSb pU ΦU tildeSu =
      centroidDist (globalCoord pB ΦB tildeSb) (globalCoord pU ΦU tildeSu) := rfl

/-- Near-field propagation delay $\tau_{bu} = d_{bu} / c$ incorporating spherical wavefront
curvature. -/
@[expose] def nearFieldDelay (c : ℝ) (pB ΦB tildeSb pU ΦU tildeSu : Fin 3 → ℝ) : ℝ :=
  nearFieldDist pB ΦB tildeSb pU ΦU tildeSu / c

/-- Definitional expansion of `nearFieldDelay`. -/
theorem nearFieldDelay_def (c : ℝ) (pB ΦB tildeSb pU ΦU tildeSu : Fin 3 → ℝ) :
    nearFieldDelay c pB ΦB tildeSb pU ΦU tildeSu =
      nearFieldDist pB ΦB tildeSb pU ΦU tildeSu / c := rfl

/-- Near-field MIMO channel matrix $\mathbf{H}^{\mathrm{NF}} \in \mathbb{C}^{N_U \times N_B}$
with entries $[\mathbf{H}^{\mathrm{NF}}]_{u,b} = \beta e^{-j 2\pi f_c \tau_{bu}}$. -/
@[expose] def nearFieldChannel {NB NU : ℕ} (β : ℂ) (fc c : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ) : Matrix (Fin NU) (Fin NB) ℂ :=
  Matrix.of fun u b ↦
    β * Complex.exp (-Complex.I * (2 * Real.pi * fc *
      nearFieldDelay c pB ΦB (tildeSB b) pU ΦU (tildeSU u)))

/-- Entry `(u, b)` of `nearFieldChannel`. -/
@[simp]
theorem nearFieldChannel_apply {NB NU : ℕ} (β : ℂ) (fc c : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (u : Fin NU) (b : Fin NB) :
    nearFieldChannel β fc c pB ΦB tildeSB pU ΦU tildeSU u b =
      β * Complex.exp (-Complex.I * (2 * Real.pi * fc *
        nearFieldDelay c pB ΦB (tildeSB b) pU ΦU (tildeSU u))) := rfl

/-- Noise-free received signal $\boldsymbol{\mu}_t^{\mathrm{NF}} = \mathbf{H}^{\mathrm{NF}}
\mathbf{F}_t \mathbf{x}_t \in \mathbb{C}^{N_U}$ under the near-field model. -/
@[expose] def nearFieldSignal {NB NU ND : ℕ} (β : ℂ) (fc c : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (F : Matrix (Fin NB) (Fin ND) ℂ) (x : Fin ND → ℂ) : Fin NU → ℂ :=
  nearFieldChannel β fc c pB ΦB tildeSB pU ΦU tildeSU *ᵥ (F *ᵥ x)

/-- Antenna-wise double-sum expansion of `nearFieldSignal`, matching
$\mu_{t,u} = \sum_{b=1}^{N_B} \sum_{d=1}^{N_D} [\mathbf{F}_t]_{b,d} [\mathbf{x}]_d
[\mathbf{H}]_{u,b}$. -/
theorem nearFieldSignal_apply_eq_sum {NB NU ND : ℕ} (β : ℂ) (fc c : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (F : Matrix (Fin NB) (Fin ND) ℂ) (x : Fin ND → ℂ) (u : Fin NU) :
    nearFieldSignal β fc c pB ΦB tildeSB pU ΦU tildeSU F x u =
      ∑ b : Fin NB, ∑ d : Fin ND,
        F b d * x d * nearFieldChannel β fc c pB ΦB tildeSB pU ΦU tildeSU u b := by
  simp only [nearFieldSignal, mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  ring

/-- Far-field plane-wave propagation delay approximation
$\tau_{bu}^{\mathrm{FF}} = \tau_{BU} + \mathbf{\Delta}_{BU}^T (\mathbf{s}_u - \mathbf{s}_b) / c$.
-/
@[expose] def farFieldDelay (c : ℝ) (pB ΦB tildeSb pU ΦU tildeSu : Fin 3 → ℝ) : ℝ :=
  centroidDelay c pB pU +
    (unitLOS pB pU ⬝ᵥ (localCoord ΦU tildeSu - localCoord ΦB tildeSb)) / c

/-- Definitional expansion of `farFieldDelay`. -/
theorem farFieldDelay_def (c : ℝ) (pB ΦB tildeSb pU ΦU tildeSu : Fin 3 → ℝ) :
    farFieldDelay c pB ΦB tildeSb pU ΦU tildeSu =
      centroidDelay c pB pU +
        (unitLOS pB pU ⬝ᵥ (localCoord ΦU tildeSu - localCoord ΦB tildeSb)) / c := rfl

/-- Transmit array steering vector
$[\mathbf{a}_{BU}(\mathbf{\Delta}_{BU})]_b = \exp(-j (2\pi / \lambda) \mathbf{s}_b^T
\mathbf{\Delta}_{BU})$ under the far-field plane-wave model. -/
@[expose] def txSteeringVec {NB : ℕ} (lam : ℝ) (ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (ΔBU : Fin 3 → ℝ) : Fin NB → ℂ :=
  fun b ↦ Complex.exp (-Complex.I * ((2 * Real.pi / lam) * (localCoord ΦB (tildeSB b) ⬝ᵥ ΔBU)))

/-- Entry `b` of `txSteeringVec`. -/
@[simp]
theorem txSteeringVec_apply {NB : ℕ} (lam : ℝ) (ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (ΔBU : Fin 3 → ℝ) (b : Fin NB) :
    txSteeringVec lam ΦB tildeSB ΔBU b =
      Complex.exp (-Complex.I * ((2 * Real.pi / lam) * (localCoord ΦB (tildeSB b) ⬝ᵥ ΔBU))) :=
  rfl

/-- Receive array steering vector
$[\mathbf{a}_{UB}(\mathbf{\Delta}_{BU})]_u = \exp(-j (2\pi / \lambda) \mathbf{s}_u^T
\mathbf{\Delta}_{BU})$ under the far-field plane-wave model. -/
@[expose] def rxSteeringVec {NU : ℕ} (lam : ℝ) (ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (ΔBU : Fin 3 → ℝ) : Fin NU → ℂ :=
  fun u ↦ Complex.exp (-Complex.I * ((2 * Real.pi / lam) * (localCoord ΦU (tildeSU u) ⬝ᵥ ΔBU)))

/-- Entry `u` of `rxSteeringVec`. -/
@[simp]
theorem rxSteeringVec_apply {NU : ℕ} (lam : ℝ) (ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (ΔBU : Fin 3 → ℝ) (u : Fin NU) :
    rxSteeringVec lam ΦU tildeSU ΔBU u =
      Complex.exp (-Complex.I * ((2 * Real.pi / lam) * (localCoord ΦU (tildeSU u) ⬝ᵥ ΔBU))) :=
  rfl

/-- Far-field rank-1 MIMO channel matrix
$\mathbf{H}^{\mathrm{FF}} = \beta e^{-j 2\pi f_c \tau_{BU}} \mathbf{a}_{UB}(\mathbf{\Delta}_{BU})
\mathbf{a}_{BU}(\mathbf{\Delta}_{BU})^H$. -/
@[expose] def farFieldChannel {NB NU : ℕ} (β : ℂ) (fc c lam : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ) : Matrix (Fin NU) (Fin NB) ℂ :=
  let ΔBU := unitLOS pB pU
  Matrix.of fun u b ↦
    β * Complex.exp (-Complex.I * (2 * Real.pi * fc * centroidDelay c pB pU)) *
      rxSteeringVec lam ΦU tildeSU ΔBU u * star (txSteeringVec lam ΦB tildeSB ΔBU b)

/-- Entry `(u, b)` of `farFieldChannel`. -/
@[simp]
theorem farFieldChannel_apply {NB NU : ℕ} (β : ℂ) (fc c lam : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (u : Fin NU) (b : Fin NB) :
    farFieldChannel β fc c lam pB ΦB tildeSB pU ΦU tildeSU u b =
      β * Complex.exp (-Complex.I * (2 * Real.pi * fc * centroidDelay c pB pU)) *
        rxSteeringVec lam ΦU tildeSU (unitLOS pB pU) u *
        star (txSteeringVec lam ΦB tildeSB (unitLOS pB pU) b) := rfl

/-- When $c = f_c \lambda$, the plane-wave delay channel entries
$\beta e^{-j 2\pi f_c \tau_{bu}^{\mathrm{FF}}}$ agree entrywise with the rank-1 steering-vector
channel `farFieldChannel`. -/
theorem farFieldChannel_apply_eq_exp_farFieldDelay {NB NU : ℕ} (β : ℂ) {fc c lam : ℝ}
    (hc : c = fc * lam) (hfc : fc ≠ 0) (hlam : lam ≠ 0)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (u : Fin NU) (b : Fin NB) :
    farFieldChannel β fc c lam pB ΦB tildeSB pU ΦU tildeSU u b =
      β * Complex.exp (-Complex.I * (2 * Real.pi * fc *
        farFieldDelay c pB ΦB (tildeSB b) pU ΦU (tildeSU u))) := by
  have hratio : fc / c = 1 / lam := by
    rw [hc]
    field_simp [hfc, hlam]
  simp only [farFieldChannel_apply, rxSteeringVec_apply, txSteeringVec_apply, farFieldDelay,
    Complex.star_def, ← Complex.exp_conj]
  rw [mul_assoc β, mul_assoc β, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  have hdot1 : localCoord ΦU (tildeSU u) ⬝ᵥ unitLOS pB pU =
      unitLOS pB pU ⬝ᵥ localCoord ΦU (tildeSU u) := dotProduct_comm _ _
  have hdot2 : localCoord ΦB (tildeSB b) ⬝ᵥ unitLOS pB pU =
      unitLOS pB pU ⬝ᵥ localCoord ΦB (tildeSB b) := dotProduct_comm _ _
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  have harg :
      (2 * Real.pi * fc * centroidDelay c pB pU +
        2 * Real.pi / lam * (localCoord ΦU (tildeSU u) ⬝ᵥ unitLOS pB pU) -
        2 * Real.pi / lam * (localCoord ΦB (tildeSB b) ⬝ᵥ unitLOS pB pU)) =
      2 * Real.pi * fc * (centroidDelay c pB pU +
        (unitLOS pB pU ⬝ᵥ (localCoord ΦU (tildeSU u) - localCoord ΦB (tildeSB b))) / c) := by
    rw [hdot1, hdot2, dotProduct_sub]
    have h1 : fc * ((unitLOS pB pU ⬝ᵥ localCoord ΦU (tildeSU u) -
        unitLOS pB pU ⬝ᵥ localCoord ΦB (tildeSB b)) / c) =
        (fc / c) * (unitLOS pB pU ⬝ᵥ localCoord ΦU (tildeSU u) -
          unitLOS pB pU ⬝ᵥ localCoord ΦB (tildeSB b)) := by ring
    calc
      2 * Real.pi * fc * centroidDelay c pB pU +
          2 * Real.pi / lam * (unitLOS pB pU ⬝ᵥ localCoord ΦU (tildeSU u)) -
          2 * Real.pi / lam * (unitLOS pB pU ⬝ᵥ localCoord ΦB (tildeSB b))
          = 2 * Real.pi * fc * centroidDelay c pB pU +
              2 * Real.pi * ((fc / c) * (unitLOS pB pU ⬝ᵥ localCoord ΦU (tildeSU u) -
                unitLOS pB pU ⬝ᵥ localCoord ΦB (tildeSB b))) := by rw [hratio]; ring
      _ = 2 * Real.pi * fc * centroidDelay c pB pU +
            2 * Real.pi * (fc * ((unitLOS pB pU ⬝ᵥ localCoord ΦU (tildeSU u) -
              unitLOS pB pU ⬝ᵥ localCoord ΦB (tildeSB b)) / c)) := by rw [← h1]
      _ = 2 * Real.pi * fc * (centroidDelay c pB pU +
            (unitLOS pB pU ⬝ᵥ localCoord ΦU (tildeSU u) -
              unitLOS pB pU ⬝ᵥ localCoord ΦB (tildeSB b)) / c) := by ring
  have hargC :
      (-Complex.I * (2 * Real.pi * fc * centroidDelay c pB pU) +
        -Complex.I * (2 * Real.pi / lam * (localCoord ΦU (tildeSU u) ⬝ᵥ unitLOS pB pU)) +
        -(-Complex.I * (2 * Real.pi / lam * (localCoord ΦB (tildeSB b) ⬝ᵥ unitLOS pB pU)))) =
      -Complex.I * ((2 * Real.pi * fc : ℂ) * ((centroidDelay c pB pU +
        (unitLOS pB pU ⬝ᵥ (localCoord ΦU (tildeSU u) - localCoord ΦB (tildeSB b))) / c : ℝ) :
          ℂ)) := by
    have hre : (((2 * Real.pi * fc * centroidDelay c pB pU +
        2 * Real.pi / lam * (localCoord ΦU (tildeSU u) ⬝ᵥ unitLOS pB pU) -
        2 * Real.pi / lam * (localCoord ΦB (tildeSB b) ⬝ᵥ unitLOS pB pU) : ℝ) : ℂ)) =
        (((2 * Real.pi * fc * (centroidDelay c pB pU +
        (unitLOS pB pU ⬝ᵥ (localCoord ΦU (tildeSU u) - localCoord ΦB (tildeSB b))) / c) :
          ℝ) : ℂ)) := by
      exact_mod_cast harg
    push_cast at hre
    calc
      -Complex.I * (2 * Real.pi * fc * centroidDelay c pB pU) +
          -Complex.I * (2 * Real.pi / lam * (localCoord ΦU (tildeSU u) ⬝ᵥ unitLOS pB pU)) +
          -(-Complex.I * (2 * Real.pi / lam * (localCoord ΦB (tildeSB b) ⬝ᵥ unitLOS pB pU)))
          = -Complex.I * (2 * Real.pi * fc * centroidDelay c pB pU +
              2 * Real.pi / lam * (localCoord ΦU (tildeSU u) ⬝ᵥ unitLOS pB pU) -
              2 * Real.pi / lam * (localCoord ΦB (tildeSB b) ⬝ᵥ unitLOS pB pU)) := by ring
      _ = -Complex.I * (2 * Real.pi * fc * (centroidDelay c pB pU +
              (unitLOS pB pU ⬝ᵥ (localCoord ΦU (tildeSU u) -
                localCoord ΦB (tildeSB b))) / c)) := by rw [hre]
      _ = _ := by push_cast; ring
  have hconj2 : (starRingEnd ℂ) (2 * (Real.pi : ℂ) / (lam : ℂ)) =
      2 * (Real.pi : ℂ) / (lam : ℂ) := by
    simp [map_div₀, map_mul, map_ofNat]
  rw [hconj2]
  convert hargC using 1
  ring

/-- Noise-free received signal
$\boldsymbol{\mu}_t^{\mathrm{FF}} = \beta \mathbf{a}_{UB}(\mathbf{\Delta}_{BU})
\mathbf{a}_{BU}(\mathbf{\Delta}_{BU})^H e^{-j 2\pi f_c \tau_{BU}} \mathbf{F}_t \mathbf{x}_t$
under the far-field plane-wave model. -/
@[expose] def farFieldSignal {NB NU ND : ℕ} (β : ℂ) (fc c lam : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (F : Matrix (Fin NB) (Fin ND) ℂ) (x : Fin ND → ℂ) : Fin NU → ℂ :=
  farFieldChannel β fc c lam pB ΦB tildeSB pU ΦU tildeSU *ᵥ (F *ᵥ x)

/-- Definitional expansion of `farFieldSignal`. -/
theorem farFieldSignal_def {NB NU ND : ℕ} (β : ℂ) (fc c lam : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (F : Matrix (Fin NB) (Fin ND) ℂ) (x : Fin ND → ℂ) :
    farFieldSignal β fc c lam pB ΦB tildeSB pU ΦU tildeSU F x =
      farFieldChannel β fc c lam pB ΦB tildeSB pU ΦU tildeSU *ᵥ (F *ᵥ x) := rfl

/-- Rank-1 steering-vector expansion of `farFieldSignal`:
$\mu_{t,u}^{\mathrm{FF}} = \beta e^{-j 2\pi f_c \tau_{BU}} [\mathbf{a}_{UB}]_u
\sum_{b=1}^{N_B} \overline{[\mathbf{a}_{BU}]_b} (\mathbf{F}_t \mathbf{x}_t)_b$. -/
theorem farFieldSignal_apply_eq {NB NU ND : ℕ} (β : ℂ) (fc c lam : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (F : Matrix (Fin NB) (Fin ND) ℂ) (x : Fin ND → ℂ) (u : Fin NU) :
    farFieldSignal β fc c lam pB ΦB tildeSB pU ΦU tildeSU F x u =
      β * Complex.exp (-Complex.I * (2 * Real.pi * fc * centroidDelay c pB pU)) *
        rxSteeringVec lam ΦU tildeSU (unitLOS pB pU) u *
        (∑ b : Fin NB, star (txSteeringVec lam ΦB tildeSB (unitLOS pB pU) b) * (F *ᵥ x) b) := by
  simp only [farFieldSignal, mulVec, dotProduct, farFieldChannel_apply, ← Finset.mul_sum,
    mul_assoc]

/-- Under identity beamforming $\mathbf{F} = \mathbf{I}_{N_B}$ ($N_D = N_B$), the far-field
noise-free signal factors as $\boldsymbol{\mu}^{\mathrm{FF}} = (\beta \cdot c_{\mathrm{FF}}
(\mathbf{\Phi}_B)) \cdot \mathbf{a}_{UB}(\mathbf{\Delta}_{BU})$ where $c_{\mathrm{FF}}
(\mathbf{\Phi}_B) \in \mathbb{C}$ is a scalar depending on $\mathbf{\Phi}_B$ and
$\mathbf{a}_{UB}(\mathbf{\Delta}_{BU}) \in \mathbb{C}^{N_U}$ is independent of $\mathbf{\Phi}_B$
and $\beta$. -/
theorem farFieldSignal_one_eq_scalar_mul_rxSteering {NB NU : ℕ} (β : ℂ) (fc c lam : ℝ)
    (pB ΦB : Fin 3 → ℝ) (tildeSB : Fin NB → Fin 3 → ℝ)
    (pU ΦU : Fin 3 → ℝ) (tildeSU : Fin NU → Fin 3 → ℝ)
    (x : Fin NB → ℂ) (u : Fin NU) :
    farFieldSignal β fc c lam pB ΦB tildeSB pU ΦU tildeSU (1 : Matrix (Fin NB) (Fin NB) ℂ) x u =
      β * (Complex.exp (-Complex.I * (2 * Real.pi * fc * centroidDelay c pB pU)) *
        ∑ b : Fin NB, star (txSteeringVec lam ΦB tildeSB (unitLOS pB pU) b) * x b) *
        rxSteeringVec lam ΦU tildeSU (unitLOS pB pU) u := by
  rw [farFieldSignal_apply_eq, Matrix.one_mulVec]
  ring

end Papers.arxiv_2307_00078
