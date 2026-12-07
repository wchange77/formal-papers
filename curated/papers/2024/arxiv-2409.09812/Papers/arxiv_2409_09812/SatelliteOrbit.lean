module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pio Ong, Manuel Mazo, Aaron D. Ames,
   "Hierarchical Event-Triggered Systems: Safe Learning of Quasi-Optimal Deadline Policies",
   arXiv:2409.09812 (v1), https://arxiv.org/abs/2409.09812. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09812.DeadlineOptimization
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Application to Satellite Orbiting Control

This module formalizes Section V of Ong, Mazo, and Ames (`arXiv:2409.09812v1`), modeling the
3D Newtonian gravitational dynamics and impulsive thruster updates of a satellite orbiting an
asteroid (such as 25143 Itokawa), the quadratic radial control barrier function
$h(r) = (0.4 R)^2 - (r - 2 R)^2$ defining the safe orbital shell $1.6 R < r < 2.4 R$, the Lie
derivative and nominal triggering condition $\Xi(\vec{r}, \vec{v})$, and the perifocal orbital
mechanics impulse feedback policy $\Delta \vec{v} = \Pi(\vec{r}, \vec{v})$ that injects the
satellite into a new Keplerian orbit with strictly positive post-jump barrier Lie derivative
$\mathcal{L}_f h(\vec{r}, \vec{v}^+) > 0$.

## Main declarations

- `Papers.arxiv_2409_09812.Vec3`, `Papers.arxiv_2409_09812.orbitalRadius`: 3D Euclidean space
  $\mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 3)`) and orbital radius $r = \|\vec{r}\|$.
- `Papers.arxiv_2409_09812.newtonGravityAccel`, `Papers.arxiv_2409_09812.satelliteFlowField`,
  `Papers.arxiv_2409_09812.satelliteDisturbedFlow`, `Papers.arxiv_2409_09812.satelliteJump`:
  Newtonian gravitational vector field and impulsive velocity jump map.
- `Papers.arxiv_2409_09812.orbitBarrierRadius`, `Papers.arxiv_2409_09812.orbitBarrier`,
  `Papers.arxiv_2409_09812.orbitSafeSet`, `Papers.arxiv_2409_09812.orbitSafeInterior`:
  barrier function $h(r) = (0.4 R)^2 - (r - 2 R)^2$ and safe set $\mathcal{C} = \{h(r) \ge 0\}$.
- `Papers.arxiv_2409_09812.orbitBarrierRadius_pos_iff`,
  `Papers.arxiv_2409_09812.orbitBarrierRadius_nonneg_iff`: equivalence between $h(r) > 0$
  (resp. $h(r) \ge 0$) and the safe radius range $1.6 R < r < 2.4 R$ (resp.
  $1.6 R \le r \le 2.4 R$).
- `Papers.arxiv_2409_09812.orbitBarrierTrueLieDeriv`,
  `Papers.arxiv_2409_09812.orbitBarrierPaperLieExpr`,
  `Papers.arxiv_2409_09812.hasFDerivAt_orbitBarrier_lieDerivative`: true Fréchet/Lie derivative
  $\mathcal{L}_f h(\vec{r}, \vec{v}) = -2(r - 2R)(\vec{r}\cdot\vec{v})/r$ versus the printed
  expression $-2(r - 0.4R)(\vec{r}\cdot\vec{v})/r$.
- `Papers.arxiv_2409_09812.orbitNominalTriggerTrue`,
  `Papers.arxiv_2409_09812.orbitNominalTriggerPaper`: nominal triggering condition
  $\Xi(\vec{r}, \vec{v})$ with class-$\mathcal{K}$ rate $\alpha(z) = z / 600$ and disturbance
  margin $0.0005$.
- `Papers.arxiv_2409_09812.safetyFactor`, `Papers.arxiv_2409_09812.targetRadius`,
  `Papers.arxiv_2409_09812.targetTrueAnomaly`, `Papers.arxiv_2409_09812.realSgn`,
  `Papers.arxiv_2409_09812.targetEccentricityPaper`,
  `Papers.arxiv_2409_09812.targetEccentricityConic`,
  `Papers.arxiv_2409_09812.targetSemiLatusRectum`,
  `Papers.arxiv_2409_09812.desiredPostJumpVelocity`,
  `Papers.arxiv_2409_09812.orbitalImpulsePolicy`: perifocal orbital mechanics impulse control
  law and post-jump Lie derivative positivity theorems
  `postJump_orbitBarrierTrueLieDeriv_pos` and `postJump_orbitBarrierPaperLieExpr_neg_inner`.

## Source correspondence

- Section V.A (`main.tex:400-414`): `Vec3`, `orbitalRadius`, `newtonGravityAccel`,
  `satelliteFlowField`, `satelliteDisturbedFlow`, `satelliteJump`,
  `orbitBarrierRadius_pos_iff`
- Section V.B barrier & trigger (`main.tex:418-434`): `orbitBarrierRadius`, `orbitBarrier`,
  `orbitSafeSet`, `orbitSafeInterior`, `orbitBarrierAlpha`, `orbitBarrierTrueLieDeriv`,
  `orbitBarrierPaperLieExpr`, `hasFDerivAt_orbitBarrier_lieDerivative`,
  `orbitNominalTriggerTrue`, `orbitNominalTriggerPaper`
- Section V.B perifocal impulse control (`main.tex:435-457`): `safetyFactor`,
  `targetRadiusFromS`, `targetRadius`, `targetRadiusFromS_eq_targetRadius`,
  `targetTrueAnomaly`, `realSgn`, `targetEccentricityPaper`, `targetEccentricityConic`,
  `targetSemiLatusRectum`, `IsPerifocalFrame`, `desiredPostJumpVelocity`,
  `orbitalImpulsePolicy`, `inner_desiredPostJumpVelocity`,
  `postJump_orbitBarrierTrueLieDeriv_pos`
-/

public section

namespace Papers.arxiv_2409_09812

open RealInnerProductSpace

section SatelliteDynamicsAndBarrier

/-- Three-dimensional Euclidean space $\mathbb{R}^3$ representing satellite position $\vec{r}$ and
velocity $\vec{v}$. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Satellite orbital radius $r = \|\vec{r}\|$. -/
noncomputable def orbitalRadius (r_vec : Vec3) : ℝ :=
  ‖r_vec‖

@[simp]
theorem orbitalRadius_def (r_vec : Vec3) : orbitalRadius r_vec = ‖r_vec‖ := by rfl

/-- Newtonian gravitational acceleration $-\frac{\mu}{\|\vec{r}\|^3} \vec{r}$ with gravitational
parameter $\mu$. -/
noncomputable def newtonGravityAccel (μ : ℝ) (r_vec : Vec3) : Vec3 :=
  (-(μ / ‖r_vec‖ ^ 3)) • r_vec

/-- Undisturbed satellite orbital flow vector field
$f(\vec{r}, \vec{v}) = (\vec{v}, -\frac{\mu}{\|\vec{r}\|^3} \vec{r})$. -/
noncomputable def satelliteFlowField (μ : ℝ) (x : Vec3 × Vec3) : Vec3 × Vec3 :=
  (x.2, newtonGravityAccel μ x.1)

/-- Disturbed satellite orbital flow vector field
$(\dot{\vec{r}}, \dot{\vec{v}}) = (\vec{v}, -\frac{\mu}{\|\vec{r}\|^3} \vec{r} + d)$ with
acceleration disturbance $d \in \mathbb{R}^3$. -/
noncomputable def satelliteDisturbedFlow (μ : ℝ) (d : Vec3) (x : Vec3 × Vec3) : Vec3 × Vec3 :=
  impulsiveFlowRHS (satelliteFlowField μ) (fun _ ↦ (0, d)) x

@[simp]
theorem satelliteDisturbedFlow_fst (μ : ℝ) (d : Vec3) (x : Vec3 × Vec3) :
    (satelliteDisturbedFlow μ d x).1 = x.2 := by
  simp [satelliteDisturbedFlow, satelliteFlowField]

@[simp]
theorem satelliteDisturbedFlow_snd (μ : ℝ) (d : Vec3) (x : Vec3 × Vec3) :
    (satelliteDisturbedFlow μ d x).2 = newtonGravityAccel μ x.1 + d := by
  simp [satelliteDisturbedFlow, satelliteFlowField]

/-- Impulsive thruster jump map $(\vec{r}, \vec{v})^+ = (\vec{r}, \vec{v} + \Delta \vec{v})$. -/
def satelliteJump (x : Vec3 × Vec3) (Δv : Vec3) : Vec3 × Vec3 :=
  (x.1, x.2 + Δv)

@[simp]
theorem satelliteJump_fst (x : Vec3 × Vec3) (Δv : Vec3) :
    (satelliteJump x Δv).1 = x.1 := by rfl

@[simp]
theorem satelliteJump_snd (x : Vec3 × Vec3) (Δv : Vec3) :
    (satelliteJump x Δv).2 = x.2 + Δv := by rfl

/-- Radial barrier function $h(r) = (0.4 R)^2 - (r - 2 R)^2$ for an asteroid of mean radius
$R$. -/
def orbitBarrierRadius (R r : ℝ) : ℝ :=
  (0.4 * R) ^ 2 - (r - 2 * R) ^ 2

/-- State-space control barrier function $h(\vec{r}, \vec{v}) = (0.4 R)^2 - (\|\vec{r}\| - 2 R)^2$
on $\mathbb{R}^3 \times \mathbb{R}^3$. -/
noncomputable def orbitBarrier (R : ℝ) (x : Vec3 × Vec3) : ℝ :=
  orbitBarrierRadius R ‖x.1‖

/-- Safe state set $\mathcal{C} = \{(\vec{r}, \vec{v}) \in \mathbb{R}^3 \times \mathbb{R}^3 \mid
h(\|\vec{r}\|) \ge 0\}$. -/
def orbitSafeSet (R : ℝ) : Set (Vec3 × Vec3) :=
  {x : Vec3 × Vec3 | 0 ≤ orbitBarrier R x}

/-- Interior of the safe state set $\mathrm{Int}(\mathcal{C}) = \{(\vec{r}, \vec{v}) \in
\mathbb{R}^3 \times \mathbb{R}^3 \mid h(\|\vec{r}\|) > 0\}$. -/
def orbitSafeInterior (R : ℝ) : Set (Vec3 × Vec3) :=
  {x : Vec3 × Vec3 | 0 < orbitBarrier R x}

/-- Factorization of the radial barrier function:
$h(r) = (0.4 R)^2 - (r - 2 R)^2 = (r - 1.6 R)(2.4 R - r)$. -/
theorem orbitBarrierRadius_eq_mul (R r : ℝ) :
    orbitBarrierRadius R r = (r - 1.6 * R) * (2.4 * R - r) := by
  unfold orbitBarrierRadius
  ring

/-- For $R > 0$, the barrier function is strictly positive ($h(r) > 0$) if and only if the orbital
radius lies in the open safe shell $1.6 R < r < 2.4 R$. -/
theorem orbitBarrierRadius_pos_iff {R : ℝ} (hR : 0 < R) (r : ℝ) :
    0 < orbitBarrierRadius R r ↔ 1.6 * R < r ∧ r < 2.4 * R := by
  rw [orbitBarrierRadius_eq_mul, mul_pos_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨by linarith, by linarith⟩
    · linarith
  · rintro ⟨h1, h2⟩
    exact Or.inl ⟨by linarith, by linarith⟩

/-- For $R > 0$, the barrier function is non-negative ($h(r) \ge 0$) if and only if the orbital
radius lies in the closed safe shell $1.6 R \le r \le 2.4 R$. -/
theorem orbitBarrierRadius_nonneg_iff {R : ℝ} (hR : 0 < R) (r : ℝ) :
    0 ≤ orbitBarrierRadius R r ↔ 1.6 * R ≤ r ∧ r ≤ 2.4 * R := by
  rw [orbitBarrierRadius_eq_mul, mul_nonneg_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨by linarith, by linarith⟩
    · linarith
  · rintro ⟨h1, h2⟩
    exact Or.inl ⟨by linarith, by linarith⟩

/-- At the nominal circular orbit radius $r = 2 R$, the barrier function attains its maximum value
$(0.4 R)^2$. -/
@[simp]
theorem orbitBarrierRadius_two_mul (R : ℝ) :
    orbitBarrierRadius R (2 * R) = (0.4 * R) ^ 2 := by
  unfold orbitBarrierRadius
  ring

/-- Impulsive velocity updates preserve the barrier value and membership in the safe set
$\mathcal{C}$. -/
@[simp]
theorem orbitBarrier_satelliteJump (R : ℝ) (x : Vec3 × Vec3) (Δv : Vec3) :
    orbitBarrier R (satelliteJump x Δv) = orbitBarrier R x := by rfl

/-- True Lie derivative $\mathcal{L}_f h(\vec{r}, \vec{v}) = -2(r - 2 R)(\vec{r}\cdot\vec{v})/r$
of the barrier function $h(\|\vec{r}\|) = (0.4 R)^2 - (\|\vec{r}\| - 2 R)^2$ along the satellite
flow field $f(\vec{r}, \vec{v}) = (\vec{v}, -\frac{\mu}{r^3}\vec{r})$. -/
noncomputable def orbitBarrierTrueLieDeriv (R : ℝ) (r_vec v_vec : Vec3) : ℝ :=
  -2 * (‖r_vec‖ - 2 * R) * ⟪r_vec, v_vec⟫ / ‖r_vec‖

/-- Expression $-2(r - 0.4 R)(\vec{r}\cdot\vec{v})/r$ printed in the display equation of
`arXiv:2409.09812v1` Section V.B (`main.tex:428`). -/
noncomputable def orbitBarrierPaperLieExpr (R : ℝ) (r_vec v_vec : Vec3) : ℝ :=
  -2 * (‖r_vec‖ - 0.4 * R) * ⟪r_vec, v_vec⟫ / ‖r_vec‖

/-- The scalar radial barrier $r \mapsto (0.4 R)^2 - (r - 2 R)^2$ has derivative
$-2(r - 2 R)$ at every $r \in \mathbb{R}$. -/
theorem hasDerivAt_orbitBarrierRadius (R r : ℝ) :
    HasDerivAt (orbitBarrierRadius R) (-2 * (r - 2 * R)) r := by
  unfold orbitBarrierRadius
  have hsub : HasDerivAt (fun x : ℝ ↦ x - 2 * R) 1 r :=
    (hasDerivAt_id r).sub_const (2 * R)
  have hpow : HasDerivAt (fun x : ℝ ↦ (x - 2 * R) ^ 2)
      ((2 : ℕ) * (r - 2 * R) ^ (2 - 1) * 1) r := HasDerivAt.pow hsub 2
  have hdiff : HasDerivAt (fun x : ℝ ↦ (0.4 * R) ^ 2 - (x - 2 * R) ^ 2)
      (0 - ((2 : ℕ) * (r - 2 * R) ^ (2 - 1) * 1)) r :=
    (hasDerivAt_const r ((0.4 * R) ^ 2)).sub hpow
  convert hdiff using 1
  push_cast
  ring

/-- Exact Fréchet and Lie derivative theorem for the 3D orbital barrier function: at any nonzero
position vector $\vec{r} \neq 0$, the Lie derivative of $x \mapsto h(\|\vec{r}\|)$ along the
Newtonian satellite flow vector field $f(\vec{r}, \vec{v}) = (\vec{v}, -\frac{\mu}{r^3}\vec{r})$
is $\mathcal{L}_f h(\vec{r}, \vec{v}) = -2(\|\vec{r}\| - 2 R)\langle \vec{r}, \vec{v}\rangle /
\|\vec{r}\|$. -/
theorem hasFDerivAt_orbitBarrier_lieDerivative (μ R : ℝ) {r_vec : Vec3} (hr : r_vec ≠ 0)
    (v_vec : Vec3) :
    lieDerivative (satelliteFlowField μ) (orbitBarrier R) (r_vec, v_vec) =
      orbitBarrierTrueLieDeriv R r_vec v_vec := by
  have hsq_ne : ‖r_vec‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hr)
  have hnorm_raw : HasFDerivAt (fun y : Vec3 ↦ Real.sqrt (‖y‖ ^ 2))
      ((1 / (2 * Real.sqrt (‖r_vec‖ ^ 2))) • (2 • innerSL ℝ r_vec)) r_vec :=
    ((hasStrictFDerivAt_norm_sq r_vec).sqrt hsq_ne).hasFDerivAt
  have hfun_eq : (fun y : Vec3 ↦ Real.sqrt (‖y‖ ^ 2)) = (fun y : Vec3 ↦ ‖y‖) := by
    ext y
    exact Real.sqrt_sq (norm_nonneg y)
  rw [hfun_eq, Real.sqrt_sq (norm_nonneg r_vec)] at hnorm_raw
  have hrad : HasFDerivAt (fun y : Vec3 ↦ orbitBarrierRadius R ‖y‖)
      ((-2 * (‖r_vec‖ - 2 * R)) •
        ((1 / (2 * ‖r_vec‖)) • (2 • innerSL ℝ r_vec))) r_vec :=
    (hasDerivAt_orbitBarrierRadius R ‖r_vec‖).comp_hasFDerivAt r_vec hnorm_raw
  have hprod : HasFDerivAt (orbitBarrier R)
      (((-2 * (‖r_vec‖ - 2 * R)) •
        ((1 / (2 * ‖r_vec‖)) • (2 • innerSL ℝ r_vec))).comp
        (ContinuousLinearMap.fst ℝ Vec3 Vec3)) (r_vec, v_vec) := by
    unfold orbitBarrier
    exact HasFDerivAt.comp (r_vec, v_vec) hrad (hasFDerivAt_fst (𝕜 := ℝ))
  rw [HasFDerivAt.lieDerivative_eq hprod]
  have hr_norm : ‖r_vec‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul,
    satelliteFlowField, orbitBarrierTrueLieDeriv]
  field_simp [hr_norm]

/-- Linear class-$\mathcal{K}$ barrier rate function $\alpha(z) = z / 600$ used in Section V.B. -/
noncomputable def orbitBarrierAlpha (z : ℝ) : ℝ :=
  z / 600

/-- Nominal satellite triggering condition $\Xi(\vec{r}, \vec{v}) = -600 \mathcal{L}_f h(\vec{r},
\vec{v}) + h(r) - 0.0005$ using the true Lie derivative
$\mathcal{L}_f h(\vec{r}, \vec{v}) = -2(r - 2 R)(\vec{r}\cdot\vec{v})/r$. -/
noncomputable def orbitNominalTriggerTrue (R : ℝ) (r_vec v_vec : Vec3) : ℝ :=
  -1200 * (‖r_vec‖ - 2 * R) * ⟪r_vec, v_vec⟫ / ‖r_vec‖ +
    orbitBarrierRadius R ‖r_vec‖ - 0.0005

/-- Printed nominal satellite triggering condition from `main.tex:432`:
$\Xi_{\mathrm{paper}}(\vec{r}, \vec{v}) = -1200(r - 0.4 R)(\vec{r}\cdot\vec{v})/r + h(r) -
0.0005$. -/
noncomputable def orbitNominalTriggerPaper (R : ℝ) (r_vec v_vec : Vec3) : ℝ :=
  -1200 * (‖r_vec‖ - 0.4 * R) * ⟪r_vec, v_vec⟫ / ‖r_vec‖ +
    orbitBarrierRadius R ‖r_vec‖ - 0.0005

end SatelliteDynamicsAndBarrier

section PerifocalImpulsePolicy

/-- Dimensionless orbital safety factor $S = \frac{r - 2 R}{0.4 R}$. -/
noncomputable def safetyFactor (R r : ℝ) : ℝ :=
  (r - 2 * R) / (0.4 * R)

/-- Expression of the radial barrier function in terms of the safety factor $S$:
$h(r) = (0.4 R)^2 (1 - S^2)$ for $R \neq 0$. -/
theorem orbitBarrierRadius_eq_safetyFactor {R : ℝ} (hR : R ≠ 0) (r : ℝ) :
    orbitBarrierRadius R r = (0.4 * R) ^ 2 * (1 - (safetyFactor R r) ^ 2) := by
  unfold orbitBarrierRadius safetyFactor
  have h4 : 0.4 * R ≠ 0 := mul_ne_zero (by norm_num) hR
  field_simp [h4]

/-- For $R > 0$, the orbital radius $r$ lies in the open safe shell $1.6 R < r < 2.4 R$ if and
only if $|S| < 1$. -/
theorem safetyFactor_abs_lt_one_iff {R : ℝ} (hR : 0 < R) (r : ℝ) :
    |safetyFactor R r| < 1 ↔ 1.6 * R < r ∧ r < 2.4 * R := by
  rw [abs_lt, safetyFactor, lt_div_iff₀ (by linarith), div_lt_iff₀ (by linarith)]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Target periapsis/apoapsis radius $r_{\mathrm{tgt}} = 2 R - (0.2 R) S$ expressed in terms of the
safety factor $S$. -/
def targetRadiusFromS (R S : ℝ) : ℝ :=
  2 * R - (0.2 * R) * S

/-- Target periapsis/apoapsis radius $r_{\mathrm{tgt}} = 3 R - 0.5 r$ expressed directly in terms
of the current radius $r$. -/
def targetRadius (R r : ℝ) : ℝ :=
  3 * R - 0.5 * r

/-- Proof of the identity $2 R - (0.2 R) S = 3 R - 0.5 r$ in `main.tex:437` for $R \neq 0$. -/
theorem targetRadiusFromS_eq_targetRadius {R : ℝ} (hR : R ≠ 0) (r : ℝ) :
    targetRadiusFromS R (safetyFactor R r) = targetRadius R r := by
  unfold targetRadiusFromS targetRadius safetyFactor
  have h4 : 0.4 * R ≠ 0 := mul_ne_zero (by norm_num) hR
  field_simp [h4]
  ring

/-- Identity $r - r_{\mathrm{tgt}} = 1.5 (r - 2 R) = 0.6 R S$ relating the displacement from target
radius to the safety factor $S$. -/
theorem sub_targetRadius_eq (R r : ℝ) :
    r - targetRadius R r = 1.5 * (r - 2 * R) := by
  unfold targetRadius
  ring

/-- For $R > 0$ and any radius $r \in (1.6 R, 2.4 R)$ in the safe shell, the target radius
$r_{\mathrm{tgt}} = 3 R - 0.5 r$ lies strictly inside $(1.8 R, 2.2 R) \subset (1.6 R, 2.4 R)$. -/
theorem targetRadius_mem_safe_shell {R r : ℝ} (h1 : 1.6 * R < r) (h2 : r < 2.4 * R) :
    1.8 * R < targetRadius R r ∧ targetRadius R r < 2.2 * R := by
  unfold targetRadius
  constructor <;> linarith

/-- Target true anomaly $\nu(S)$ in the injected orbit (`main.tex:441`):
$\nu = -\pi + \pi S$ for $S > 0$, and $\nu = -(\pi / 2) S$ for $S \le 0$. -/
noncomputable def targetTrueAnomaly (S : ℝ) : ℝ :=
  if 0 < S then -Real.pi + Real.pi * S else -(Real.pi / 2) * S

/-- In the upper safe shell $0 < S < 1$ ($2 R < r < 2.4 R$), the target true anomaly lies in
$(-\pi, 0)$ and satisfies $\sin \nu < 0$. -/
theorem sin_targetTrueAnomaly_neg_of_pos {S : ℝ} (hS₀ : 0 < S) (hS₁ : S < 1) :
    Real.sin (targetTrueAnomaly S) < 0 := by
  simp only [targetTrueAnomaly, hS₀, ↓reduceIte]
  have hpi : 0 < Real.pi := Real.pi_pos
  have h_eq : -Real.pi + Real.pi * S = -(Real.pi * (1 - S)) := by ring
  rw [h_eq, Real.sin_neg, neg_lt_zero]
  exact Real.sin_pos_of_pos_of_lt_pi (mul_pos hpi (by linarith))
    (by nlinarith)

/-- In the lower safe shell $-1 < S < 0$ ($1.6 R < r < 2 R$), the target true anomaly lies in
$(0, \pi / 2)$ and satisfies $\sin \nu > 0$ and $\cos \nu > 0$. -/
theorem sin_cos_targetTrueAnomaly_pos_of_neg {S : ℝ} (hS₁ : -1 < S) (hS₀ : S < 0) :
    0 < Real.sin (targetTrueAnomaly S) ∧ 0 < Real.cos (targetTrueAnomaly S) := by
  have hnot : ¬ 0 < S := not_lt.mpr (le_of_lt hS₀)
  simp only [targetTrueAnomaly, hnot, ↓reduceIte]
  have hpi : 0 < Real.pi := Real.pi_pos
  have h_pos : 0 < -(Real.pi / 2) * S := by nlinarith
  have h_lt_half : -(Real.pi / 2) * S < Real.pi / 2 := by nlinarith
  exact ⟨Real.sin_pos_of_pos_of_lt_pi h_pos (by linarith),
    Real.cos_pos_of_mem_Ioo ⟨by linarith, h_lt_half⟩⟩

/-- For every non-centered state in the safe shell ($0 < |S| < 1$), $S$ and $\sin(\nu(S))$ have
strictly opposite signs: $S \cdot \sin(\nu(S)) < 0$. -/
theorem mul_sin_targetTrueAnomaly_neg {S : ℝ} (hS_ne : S ≠ 0) (hS_abs : |S| < 1) :
    S * Real.sin (targetTrueAnomaly S) < 0 := by
  rw [abs_lt] at hS_abs
  rcases lt_trichotomy S 0 with hlt | rfl | hgt
  · exact mul_neg_of_neg_of_pos hlt (sin_cos_targetTrueAnomaly_pos_of_neg hS_abs.1 hlt).1
  · exact absurd rfl hS_ne
  · exact mul_neg_of_pos_of_neg hgt (sin_targetTrueAnomaly_neg_of_pos hgt hS_abs.2)

/-- Real sign function $\mathrm{sgn}(S) \in \{-1, 0, 1\}$. -/
noncomputable def realSgn (S : ℝ) : ℝ :=
  if 0 < S then 1 else if S < 0 then -1 else 0

/-- Polynomial eccentricity expression $e = (r - r_{\mathrm{tgt}})(\mathrm{sgn}(S)
r_{\mathrm{tgt}} - r \cos\nu)$ printed in `main.tex:449`. -/
noncomputable def targetEccentricityPaper (R r : ℝ) : ℝ :=
  let S := safetyFactor R r
  let r_tgt := targetRadius R r
  let ν := targetTrueAnomaly S
  (r - r_tgt) * (realSgn S * r_tgt - r * Real.cos ν)

/-- Standard conic-section eccentricity quotient
$e = \frac{r - r_{\mathrm{tgt}}}{\mathrm{sgn}(S) r_{\mathrm{tgt}} - r \cos\nu}$ solving the
Keplerian orbit relation $r (1 + e \cos\nu) = r_{\mathrm{tgt}} (1 + \mathrm{sgn}(S) e)$. -/
noncomputable def targetEccentricityConic (R r : ℝ) : ℝ :=
  let S := safetyFactor R r
  let r_tgt := targetRadius R r
  let ν := targetTrueAnomaly S
  (r - r_tgt) / (realSgn S * r_tgt - r * Real.cos ν)

/-- Semi-latus rectum $p = r_{\mathrm{tgt}}(1 + \mathrm{sgn}(S) e)$ of the injected orbit
(`main.tex:450`). -/
noncomputable def targetSemiLatusRectum (r_tgt S e : ℝ) : ℝ :=
  r_tgt * (1 + realSgn S * e)

/-- The conic eccentricity $e = \text{targetEccentricityConic } R\ r$ and semi-latus rectum
$p = r_{\mathrm{tgt}}(1 + \mathrm{sgn}(S) e)$ satisfy the exact polar conic equation
$r (1 + e \cos\nu) = p$ whenever the denominator
$\mathrm{sgn}(S) r_{\mathrm{tgt}} - r \cos\nu$ is nonzero. -/
theorem conic_polar_equation (R r : ℝ)
    (hden : realSgn (safetyFactor R r) * targetRadius R r -
      r * Real.cos (targetTrueAnomaly (safetyFactor R r)) ≠ 0) :
    let S := safetyFactor R r
    let r_tgt := targetRadius R r
    let ν := targetTrueAnomaly S
    let e := targetEccentricityConic R r
    let p := targetSemiLatusRectum r_tgt S e
    r * (1 + e * Real.cos ν) = p := by
  intro S r_tgt ν e p
  set D := realSgn S * r_tgt - r * Real.cos ν
  have hD : (r - r_tgt) / D * D = r - r_tgt := div_mul_cancel₀ (r - r_tgt) hden
  change r * (1 + (r - r_tgt) / D * Real.cos ν) = r_tgt * (1 + realSgn S * ((r - r_tgt) / D))
  apply mul_right_cancel₀ hden
  calc r * (1 + (r - r_tgt) / D * Real.cos ν) * D
      = r * D + r * Real.cos ν * ((r - r_tgt) / D * D) := by ring
    _ = r * D + r * Real.cos ν * (r - r_tgt) := by rw [hD]
    _ = r_tgt * D + r_tgt * realSgn S * (r - r_tgt) := by
        dsimp only [D]
        ring
    _ = r_tgt * D + r_tgt * realSgn S * ((r - r_tgt) / D * D) := by rw [hD]
    _ = r_tgt * (1 + realSgn S * ((r - r_tgt) / D)) * D := by ring

/-- In the lower safe shell $1.6 R < r < 2 R$ ($-1 < S < 0$) with $R > 0$, both the printed
eccentricity `targetEccentricityPaper R r` and the conic eccentricity
`targetEccentricityConic R r` are strictly positive. -/
theorem targetEccentricity_pos_inner {R r : ℝ} (hR : 0 < R) (h1 : 1.6 * R < r) (h2 : r < 2 * R) :
    0 < targetEccentricityPaper R r ∧ 0 < targetEccentricityConic R r := by
  set S := safetyFactor R r
  have hS_neg : S < 0 := by
    unfold S safetyFactor
    exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hS_gt : -1 < S := by
    have habs : |S| < 1 := (safetyFactor_abs_lt_one_iff hR r).mpr ⟨h1, by linarith⟩
    exact (abs_lt.mp habs).1
  have hr_sub : r - targetRadius R r < 0 := by
    rw [sub_targetRadius_eq]
    linarith
  have hnot_pos : ¬ 0 < S := not_lt.mpr (le_of_lt hS_neg)
  have hsgn : realSgn S = -1 := by
    simp [realSgn, hnot_pos, hS_neg]
  have hrtgt_pos : 0 < targetRadius R r := by
    unfold targetRadius
    linarith
  have hcos_pos : 0 < Real.cos (targetTrueAnomaly S) :=
    (sin_cos_targetTrueAnomaly_pos_of_neg hS_gt hS_neg).2
  have hr_pos : 0 < r := by linarith
  have hsecond_neg : realSgn S * targetRadius R r - r * Real.cos (targetTrueAnomaly S) < 0 := by
    rw [hsgn]
    nlinarith
  exact ⟨mul_pos_of_neg_of_neg hr_sub hsecond_neg, div_pos_of_neg_of_neg hr_sub hsecond_neg⟩

/-- In the outer half-shell $2 R < r \le 2.2 R$ ($0 < S \le 1/2$) with $R > 0$, both the printed
eccentricity `targetEccentricityPaper R r` and the conic eccentricity
`targetEccentricityConic R r` are strictly positive. -/
theorem targetEccentricity_pos_outer_half {R r : ℝ} (hR : 0 < R) (h1 : 2 * R < r)
    (h2 : r ≤ 2.2 * R) :
    0 < targetEccentricityPaper R r ∧ 0 < targetEccentricityConic R r := by
  set S := safetyFactor R r
  have hS_pos : 0 < S := by
    unfold S safetyFactor
    exact div_pos (by linarith) (by linarith)
  have hS_le : S ≤ 0.5 := by
    unfold S safetyFactor
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hr_sub : 0 < r - targetRadius R r := by
    rw [sub_targetRadius_eq]
    linarith
  have hsgn : realSgn S = 1 := by
    simp [realSgn, hS_pos]
  have hrtgt_pos : 0 < targetRadius R r := by
    unfold targetRadius
    linarith
  have hcos_nonpos : Real.cos (targetTrueAnomaly S) ≤ 0 := by
    simp only [targetTrueAnomaly, hS_pos, ↓reduceIte]
    have h_eq : -Real.pi + Real.pi * S = -(Real.pi - Real.pi * S) := by ring
    rw [h_eq, Real.cos_neg, Real.cos_pi_sub]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hcos_ge : 0 ≤ Real.cos (Real.pi * S) :=
      Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩
    linarith
  have hr_pos : 0 < r := by linarith
  have hsecond_pos : 0 < realSgn S * targetRadius R r - r * Real.cos (targetTrueAnomaly S) := by
    rw [hsgn]
    nlinarith
  exact ⟨mul_pos hr_sub hsecond_pos, div_pos hr_sub hsecond_pos⟩

/-- Predicate stating that $(\vec{P}, \vec{Q})$ is an orthonormal perifocal frame in the orbital
plane for position vector $\vec{r}$ at true anomaly $\nu$, so that $\|\vec{P}\| = \|\vec{Q}\| = 1$,
$\langle \vec{P}, \vec{Q}\rangle = 0$, and
$\vec{r} = (\|\vec{r}\| \cos\nu) \vec{P} + (\|\vec{r}\| \sin\nu) \vec{Q}$. -/
def IsPerifocalFrame (r_vec P Q : Vec3) (ν : ℝ) : Prop :=
  ‖P‖ = 1 ∧ ‖Q‖ = 1 ∧ ⟪P, Q⟫ = 0 ∧
    r_vec = (‖r_vec‖ * Real.cos ν) • P + (‖r_vec‖ * Real.sin ν) • Q

/-- Desired post-jump orbital velocity
$\vec{v}^+ = \sqrt{\mu / p} (-\sin\nu \vec{P} + (e + \cos\nu) \vec{Q})$ in perifocal coordinates
(`main.tex:454`). -/
noncomputable def desiredPostJumpVelocity (μ p e ν : ℝ) (P Q : Vec3) : Vec3 :=
  Real.sqrt (μ / p) • ((-Real.sin ν) • P + (e + Real.cos ν) • Q)

/-- Impulsive thruster control policy $\Delta \vec{v} = \Pi(\vec{r}, \vec{v}) = \vec{v}^+ - \vec{v}$
(`main.tex:456`). -/
noncomputable def orbitalImpulsePolicy (μ p e ν : ℝ) (P Q v_vec : Vec3) : Vec3 :=
  desiredPostJumpVelocity μ p e ν P Q - v_vec

/-- Applying the thruster jump with $\Delta \vec{v} = \Pi(\vec{r}, \vec{v})$ updates the satellite
velocity to $\vec{v}^+$. -/
@[simp]
theorem satelliteJump_orbitalImpulsePolicy (μ p e ν : ℝ) (P Q r_vec v_vec : Vec3) :
    satelliteJump (r_vec, v_vec) (orbitalImpulsePolicy μ p e ν P Q v_vec) =
      (r_vec, desiredPostJumpVelocity μ p e ν P Q) := by
  ext <;> simp [satelliteJump, orbitalImpulsePolicy]

/-- In any perifocal frame $(\vec{P}, \vec{Q})$ at true anomaly $\nu$, the inner product of
position $\vec{r}$ and desired post-jump velocity $\vec{v}^+$ is
$\langle \vec{r}, \vec{v}^+\rangle = \|\vec{r}\| \sqrt{\mu / p}\, e \sin\nu$. -/
theorem inner_desiredPostJumpVelocity (μ p e ν : ℝ) {r_vec P Q : Vec3}
    (hframe : IsPerifocalFrame r_vec P Q ν) :
    ⟪r_vec, desiredPostJumpVelocity μ p e ν P Q⟫ =
      ‖r_vec‖ * Real.sqrt (μ / p) * e * Real.sin ν := by
  rcases hframe with ⟨hP, hQ, hPQ, hr_eq⟩
  have hPP : ⟪P, P⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hP, one_pow]
  have hQQ : ⟪Q, Q⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hQ, one_pow]
  have hQP : ⟪Q, P⟫ = 0 := by rw [real_inner_comm, hPQ]
  conv_lhs => rw [hr_eq, desiredPostJumpVelocity]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, hPP, hQQ, hPQ, hQP]
  ring

/-- Main orbital safety theorem (`main.tex:446`): at any non-centered radius in the safe orbital
shell ($1.6 R < \|\vec{r}\| < 2.4 R$, $\|\vec{r}\| \neq 2 R$) with $R > 0$, $\mu > 0$, $p > 0$,
and $e > 0$, the perifocal orbital impulse policy yields a strictly positive post-jump barrier Lie
derivative $\mathcal{L}_f h(\vec{r}, \vec{v}^+) > 0$. -/
theorem postJump_orbitBarrierTrueLieDeriv_pos {μ R p e : ℝ} (hμ : 0 < μ) (hR : 0 < R)
    (hp : 0 < p) (he : 0 < e) {r_vec P Q : Vec3}
    (hr_safe : 1.6 * R < ‖r_vec‖ ∧ ‖r_vec‖ < 2.4 * R) (hr_ne : ‖r_vec‖ ≠ 2 * R)
    (hframe : IsPerifocalFrame r_vec P Q (targetTrueAnomaly (safetyFactor R ‖r_vec‖))) :
    0 < orbitBarrierTrueLieDeriv R r_vec
      (desiredPostJumpVelocity μ p e (targetTrueAnomaly (safetyFactor R ‖r_vec‖)) P Q) := by
  set r := ‖r_vec‖
  set S := safetyFactor R r
  set ν := targetTrueAnomaly S
  have hr_pos : 0 < r := by linarith [hr_safe.1]
  have hr_ne_zero : r ≠ 0 := ne_of_gt hr_pos
  have hS_ne : S ≠ 0 := by
    unfold S safetyFactor
    exact div_ne_zero (sub_ne_zero.mpr hr_ne) (ne_of_gt (by linarith))
  have hS_abs : |S| < 1 := (safetyFactor_abs_lt_one_iff hR r).mpr hr_safe
  have hS_sin_neg : S * Real.sin ν < 0 := mul_sin_targetTrueAnomaly_neg hS_ne hS_abs
  have hr_sub : r - 2 * R = 0.4 * R * S := by
    unfold S safetyFactor
    have h4 : 0.4 * R ≠ 0 := ne_of_gt (by linarith)
    field_simp [h4]
  rw [orbitBarrierTrueLieDeriv, inner_desiredPostJumpVelocity μ p e ν hframe]
  have h_eq : -2 * (r - 2 * R) * (r * Real.sqrt (μ / p) * e * Real.sin ν) / r =
      (-0.8 * R * Real.sqrt (μ / p) * e) * (S * Real.sin ν) := by
    rw [hr_sub]
    field_simp [hr_ne_zero]
    ring
  rw [h_eq]
  have hsqrt : 0 < Real.sqrt (μ / p) := Real.sqrt_pos.mpr (div_pos hμ hp)
  have hfirst_pos : 0 < 0.8 * R * Real.sqrt (μ / p) * e := by positivity
  have hfirst_neg : -0.8 * R * Real.sqrt (μ / p) * e < 0 := by linarith
  exact mul_pos_of_neg_of_neg hfirst_neg hS_sin_neg

/-- Discrepancy witness in the lower safe orbital shell (`main.tex:428` vs `main.tex:446`): for
any radius in the inner half of the safe shell $1.6 R < \|\vec{r}\| < 2 R$ ($-1 < S < 0$) with
$R > 0$, $\mu > 0$, $p > 0$, and $e > 0$, while the true Lie derivative
`orbitBarrierTrueLieDeriv` is strictly positive after the jump, the printed expression
$-2(r - 0.4 R)(\vec{r}\cdot\vec{v}^+)/r$ is strictly negative because $r > 1.6 R > 0.4 R$ and
$\vec{r}\cdot\vec{v}^+ > 0$. -/
theorem postJump_orbitBarrierPaperLieExpr_neg_inner {μ R p e : ℝ} (hμ : 0 < μ) (hR : 0 < R)
    (hp : 0 < p) (he : 0 < e) {r_vec P Q : Vec3}
    (hr1 : 1.6 * R < ‖r_vec‖) (hr2 : ‖r_vec‖ < 2 * R)
    (hframe : IsPerifocalFrame r_vec P Q (targetTrueAnomaly (safetyFactor R ‖r_vec‖))) :
    orbitBarrierPaperLieExpr R r_vec
      (desiredPostJumpVelocity μ p e (targetTrueAnomaly (safetyFactor R ‖r_vec‖)) P Q) < 0 ∧
    0 < orbitBarrierTrueLieDeriv R r_vec
      (desiredPostJumpVelocity μ p e (targetTrueAnomaly (safetyFactor R ‖r_vec‖)) P Q) := by
  refine ⟨?_, postJump_orbitBarrierTrueLieDeriv_pos hμ hR hp he ⟨hr1, by linarith⟩
    (ne_of_lt hr2) hframe⟩
  set r := ‖r_vec‖
  set S := safetyFactor R r
  set ν := targetTrueAnomaly S
  have hr_pos : 0 < r := by linarith
  have hr_ne_zero : r ≠ 0 := ne_of_gt hr_pos
  have hS_neg : S < 0 := by
    unfold S safetyFactor
    exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hS_gt : -1 < S :=
    (abs_lt.mp ((safetyFactor_abs_lt_one_iff hR r).mpr ⟨hr1, by linarith⟩)).1
  have hsin_pos : 0 < Real.sin ν := (sin_cos_targetTrueAnomaly_pos_of_neg hS_gt hS_neg).1
  rw [orbitBarrierPaperLieExpr, inner_desiredPostJumpVelocity μ p e ν hframe]
  have h_eq : -2 * (r - 0.4 * R) * (r * Real.sqrt (μ / p) * e * Real.sin ν) / r =
      -2 * (r - 0.4 * R) * Real.sqrt (μ / p) * e * Real.sin ν := by
    field_simp [hr_ne_zero]
  rw [h_eq]
  have hsqrt : 0 < Real.sqrt (μ / p) := Real.sqrt_pos.mpr (div_pos hμ hp)
  have hr_sub : 0 < r - 0.4 * R := by linarith
  have hprod_pos : 0 < 2 * (r - 0.4 * R) * Real.sqrt (μ / p) * e * Real.sin ν := by positivity
  linarith

end PerifocalImpulsePolicy

end Papers.arxiv_2409_09812
