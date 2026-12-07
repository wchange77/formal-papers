module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shipra Mahata, Samala Rathan, "Explicit
   Runge-Kutta Methods with Multiquadric and Inverse Multiquadric Radial Basis Functions",
   arXiv:2507.14474, https://arxiv.org/abs/2507.14474. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun

/-!
# Explicit MQ-RBF and IMQ-RBF Runge–Kutta Schemes: Core Definitions

Core definitions and evaluation APIs for classical two- and three-stage explicit Runge–Kutta
schemes (including the three three-parameter families of order three) and the two- and three-stage
multiquadric (MQ) and inverse multiquadric (IMQ) radial basis function (RBF) explicit Runge–Kutta
methods introduced in `arXiv:2507.14474`.

## Main declarations

- `classicalRK2Tableau`, `classicalRK2Step`, `classicalRK2RewrittenStep`: two-stage explicit
  Runge–Kutta Butcher tableau, one-step map, and Shu–Osher-style rewritten form.
- `classicalRK3Tableau`, `classicalRK3Step`, `classicalRK3RewrittenStep`,
  `rk3FamilyITableau`, `rk3FamilyIITableau`, `rk3FamilyIIITableau`, `rk3ClassicalTableau`,
  `rk3RalstonTableau`: three-stage explicit Runge–Kutta tableaus, rewritten form, and the
  three classical third-order parameter families.
- `mqRadialFactor`, `mqRK2Step`, `mqRK2RewrittenStep`, `imqRK2Step`, `imqRK2RewrittenStep`:
  two-stage MQ-RBF and IMQ-RBF explicit Runge–Kutta one-step maps and rewritten forms.
- `mqRK3Step`, `mqRK3RewrittenStep`, `imqRK3Step`, `rbfRKGridIterate`, `uniformGridPoint`:
  three-stage MQ-RBF and IMQ-RBF explicit Runge–Kutta one-step maps and uniform-grid time-stepping.

## Source correspondence

- `IJCMmanuscript.tex` (`arXiv:2507.14474v2`, Sections 2–4):
  - `\label{eq:grk}`, `\label{eq:crk_3}` (`L165–314`): `classicalRK2Tableau`,
    `classicalRK2Step`, `classicalRK2RewrittenStep`, `classicalRK3Tableau`, `classicalRK3Step`,
    `classicalRK3RewrittenStep`, `rk3FamilyITableau`, `rk3FamilyIITableau`,
    `rk3FamilyIIITableau`.
  - `\label{mq_rk2}`, `\label{eq:imq_2}` (`L334–391`): `mqRadialFactor`, `mqRK2Step`,
    `mqRK2RewrittenStep`, `imqRK2Step`, `imqRK2RewrittenStep`.
  - `\label{eq:mq3}`, `\label{eq:imq3}` (`L424–571`): `mqRK3Step`, `mqRK3RewrittenStep`,
    `imqRK3Step`.
  - Section 4 uniform mesh $t_n = a + n h$ (`L670`): `uniformGridPoint`, `rbfRKGridIterate`.
  - Corrected discrepancies vs. `IJCMmanuscript.tex` (Family I tableau at `L288–290`, rewritten
    MQ-RK2 at `L348–349`, IMQ-RK2 stage `k₂` & rewritten form at `L378–389`, and MQ-RK3 `k₃` &
    rewritten form at `L430–447`) are documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2507_14474

/-! ### Uniform Mesh and Classical Explicit Runge–Kutta Tableaus -/

section UniformMesh

/-- Uniform mesh grid point $t_n = a + n h$ on $[a, b]$. -/
def uniformGridPoint (a h : ℝ) (n : ℕ) : ℝ := a + (n : ℝ) * h

/-- Definitional unfolding of `uniformGridPoint`. -/
lemma uniformGridPoint_def (a h : ℝ) (n : ℕ) :
    uniformGridPoint a h n = a + (n : ℝ) * h := by rw [uniformGridPoint]

/-- Initial grid point $t_0 = a$. -/
@[simp, grind =] lemma uniformGridPoint_zero (a h : ℝ) :
    uniformGridPoint a h 0 = a := by simp [uniformGridPoint]

/-- Successor grid point $t_{n+1} = t_n + h$. -/
@[simp, grind =] lemma uniformGridPoint_succ (a h : ℝ) (n : ℕ) :
    uniformGridPoint a h (n + 1) = uniformGridPoint a h n + h := by
  simp only [uniformGridPoint, Nat.cast_add, Nat.cast_one]
  ring

/-- Time-stepping iteration $v_{n+1} = \Phi(t_n, h, v_n)$ on the uniform mesh $t_n = a + n h$. -/
def rbfRKGridIterate (step : ℝ → ℝ → ℝ → ℝ) (a h v₀ : ℝ) : ℕ → ℝ
  | 0 => v₀
  | n + 1 => step (uniformGridPoint a h n) h (rbfRKGridIterate step a h v₀ n)

/-- Base step $v_0$ of `rbfRKGridIterate`. -/
@[simp, grind =] lemma rbfRKGridIterate_zero (step : ℝ → ℝ → ℝ → ℝ) (a h v₀ : ℝ) :
    rbfRKGridIterate step a h v₀ 0 = v₀ := by rw [rbfRKGridIterate]

/-- Recursive step $v_{n+1}$ of `rbfRKGridIterate`. -/
@[simp, grind =] lemma rbfRKGridIterate_succ (step : ℝ → ℝ → ℝ → ℝ) (a h v₀ : ℝ) (n : ℕ) :
    rbfRKGridIterate step a h v₀ (n + 1) =
      step (uniformGridPoint a h n) h (rbfRKGridIterate step a h v₀ n) := by
  rw [rbfRKGridIterate]

end UniformMesh

section ClassicalRK

/-- General two-stage explicit Runge–Kutta Butcher tableau with parameters `(a₂₁, b₁, b₂, c₂)`. -/
noncomputable def classicalRK2Tableau (a₂₁ b₁ b₂ c₂ : ℝ) : ButcherTableau 2 where
  matrix := Matrix.of fun i j ↦ match i.1, j.1 with | 1, 0 => a₂₁ | _, _ => 0
  weights := fun i ↦ match i.1 with | 0 => b₁ | _ => b₂
  nodes := fun i ↦ match i.1 with | 0 => 0 | _ => c₂

/-- Definitional unfolding of `classicalRK2Tableau`. -/
lemma classicalRK2Tableau_def (a₂₁ b₁ b₂ c₂ : ℝ) :
    classicalRK2Tableau a₂₁ b₁ b₂ c₂ =
      ⟨Matrix.of fun i j ↦ match i.1, j.1 with | 1, 0 => a₂₁ | _, _ => 0,
       fun i ↦ match i.1 with | 0 => b₁ | _ => b₂,
       fun i ↦ match i.1 with | 0 => 0 | _ => c₂⟩ := by rw [classicalRK2Tableau]; rfl

/-- Upper-triangular entries `i ≤ j` of `classicalRK2Tableau` vanish. -/
@[simp, grind =] lemma classicalRK2Tableau_matrix_of_le (a₂₁ b₁ b₂ c₂ : ℝ)
    {i j : Fin 2} (hij : i ≤ j) :
    (classicalRK2Tableau a₂₁ b₁ b₂ c₂).matrix i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [classicalRK2Tableau]

/-- Subdiagonal entry `a_{1,0} = a₂₁` of `classicalRK2Tableau`. -/
@[simp, grind =] lemma classicalRK2Tableau_matrix_one_zero (a₂₁ b₁ b₂ c₂ : ℝ) :
    (classicalRK2Tableau a₂₁ b₁ b₂ c₂).matrix 1 0 = a₂₁ := by rw [classicalRK2Tableau]; rfl

/-- First weight `b₁` of `classicalRK2Tableau`. -/
@[simp, grind =] lemma classicalRK2Tableau_weights_zero (a₂₁ b₁ b₂ c₂ : ℝ) :
    (classicalRK2Tableau a₂₁ b₁ b₂ c₂).weights 0 = b₁ := by rw [classicalRK2Tableau]; rfl

/-- Second weight `b₂` of `classicalRK2Tableau`. -/
@[simp, grind =] lemma classicalRK2Tableau_weights_one (a₂₁ b₁ b₂ c₂ : ℝ) :
    (classicalRK2Tableau a₂₁ b₁ b₂ c₂).weights 1 = b₂ := by rw [classicalRK2Tableau]; rfl

/-- First node `0` of `classicalRK2Tableau`. -/
@[simp, grind =] lemma classicalRK2Tableau_nodes_zero (a₂₁ b₁ b₂ c₂ : ℝ) :
    (classicalRK2Tableau a₂₁ b₁ b₂ c₂).nodes 0 = 0 := by rw [classicalRK2Tableau]; rfl

/-- Second node `c₂` of `classicalRK2Tableau`. -/
@[simp, grind =] lemma classicalRK2Tableau_nodes_one (a₂₁ b₁ b₂ c₂ : ℝ) :
    (classicalRK2Tableau a₂₁ b₁ b₂ c₂).nodes 1 = c₂ := by rw [classicalRK2Tableau]; rfl

/-- Two-stage explicit Runge–Kutta one-step map for a non-autonomous ODE `u' = f(t, u)`. -/
def classicalRK2Step (f : ℝ → ℝ → ℝ) (a₂₁ b₁ b₂ c₂ t h v : ℝ) : ℝ :=
  let k₁ := f t v
  let k₂ := f (t + c₂ * h) (v + h * a₂₁ * k₁)
  v + h * (b₁ * k₁ + b₂ * k₂)

/-- Definitional unfolding of `classicalRK2Step`. -/
lemma classicalRK2Step_def (f : ℝ → ℝ → ℝ) (a₂₁ b₁ b₂ c₂ t h v : ℝ) :
    classicalRK2Step f a₂₁ b₁ b₂ c₂ t h v =
      v + h * (b₁ * f t v + b₂ * f (t + c₂ * h) (v + h * a₂₁ * f t v)) := by
  rw [classicalRK2Step]

/-- Evaluation formula for `classicalRK2Step`. -/
@[simp, grind =] lemma classicalRK2Step_apply (f : ℝ → ℝ → ℝ) (a₂₁ b₁ b₂ c₂ t h v : ℝ) :
    classicalRK2Step f a₂₁ b₁ b₂ c₂ t h v =
      v + h * (b₁ * f t v + b₂ * f (t + c₂ * h) (v + h * a₂₁ * f t v)) := by
  rw [classicalRK2Step]

/-- Shu–Osher-style rewritten form of the one-parameter two-stage second-order RK method. -/
noncomputable def classicalRK2RewrittenStep (f : ℝ → ℝ → ℝ) (c₂ t h v : ℝ) : ℝ :=
  let v₁ := v + c₂ * h * f t v
  (1 - (1 / c₂) * (1 - 1 / (2 * c₂))) * v +
    (1 / c₂) * (1 - 1 / (2 * c₂)) * v₁ + (1 / (2 * c₂)) * h * f (t + c₂ * h) v₁

/-- Definitional unfolding of `classicalRK2RewrittenStep`. -/
lemma classicalRK2RewrittenStep_def (f : ℝ → ℝ → ℝ) (c₂ t h v : ℝ) :
    classicalRK2RewrittenStep f c₂ t h v =
      (1 - (1 / c₂) * (1 - 1 / (2 * c₂))) * v +
        (1 / c₂) * (1 - 1 / (2 * c₂)) * (v + c₂ * h * f t v) +
        (1 / (2 * c₂)) * h * f (t + c₂ * h) (v + c₂ * h * f t v) := by
  rw [classicalRK2RewrittenStep]

/-- General three-stage explicit Runge–Kutta Butcher tableau. -/
noncomputable def classicalRK3Tableau (a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ : ℝ) : ButcherTableau 3 where
  matrix := Matrix.of fun i j ↦
    match i.1, j.1 with | 1, 0 => a₂₁ | 2, 0 => a₃₁ | 2, 1 => a₃₂ | _, _ => 0
  weights := fun i ↦ match i.1 with | 0 => b₁ | 1 => b₂ | _ => b₃
  nodes := fun i ↦ match i.1 with | 0 => 0 | 1 => c₂ | _ => c₃

/-- Definitional unfolding of `classicalRK3Tableau`. -/
lemma classicalRK3Tableau_def (a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ : ℝ) :
    classicalRK3Tableau a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ =
      ⟨Matrix.of fun i j ↦
         match i.1, j.1 with | 1, 0 => a₂₁ | 2, 0 => a₃₁ | 2, 1 => a₃₂ | _, _ => 0,
       fun i ↦ match i.1 with | 0 => b₁ | 1 => b₂ | _ => b₃,
       fun i ↦ match i.1 with | 0 => 0 | 1 => c₂ | _ => c₃⟩ := by
  rw [classicalRK3Tableau]; rfl

/-- Upper-triangular entries `i ≤ j` of `classicalRK3Tableau` vanish. -/
@[simp, grind =] lemma classicalRK3Tableau_matrix_of_le (a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ : ℝ)
    {i j : Fin 3} (hij : i ≤ j) :
    (classicalRK3Tableau a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃).matrix i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [classicalRK3Tableau]

/-- Matrix entry `a_{1,0} = a₂₁` of `classicalRK3Tableau`. -/
@[simp, grind =] lemma classicalRK3Tableau_matrix_one_zero (a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ : ℝ) :
    (classicalRK3Tableau a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃).matrix 1 0 = a₂₁ := by
  rw [classicalRK3Tableau]; rfl

/-- Matrix entry `a_{2,0} = a₃₁` of `classicalRK3Tableau`. -/
@[simp, grind =] lemma classicalRK3Tableau_matrix_two_zero (a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ : ℝ) :
    (classicalRK3Tableau a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃).matrix 2 0 = a₃₁ := by
  rw [classicalRK3Tableau]; rfl

/-- Matrix entry `a_{2,1} = a₃₂` of `classicalRK3Tableau`. -/
@[simp, grind =] lemma classicalRK3Tableau_matrix_two_one (a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ : ℝ) :
    (classicalRK3Tableau a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃).matrix 2 1 = a₃₂ := by
  rw [classicalRK3Tableau]; rfl

/-- First weight `b₁` of `classicalRK3Tableau`. -/
@[simp, grind =] lemma classicalRK3Tableau_weights_zero (a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ : ℝ) :
    (classicalRK3Tableau a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃).weights 0 = b₁ := by
  rw [classicalRK3Tableau]; rfl

/-- Second weight `b₂` of `classicalRK3Tableau`. -/
@[simp, grind =] lemma classicalRK3Tableau_weights_one (a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ : ℝ) :
    (classicalRK3Tableau a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃).weights 1 = b₂ := by
  rw [classicalRK3Tableau]; rfl

/-- Third weight `b₃` of `classicalRK3Tableau`. -/
@[simp, grind =] lemma classicalRK3Tableau_weights_two (a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ : ℝ) :
    (classicalRK3Tableau a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃).weights 2 = b₃ := by
  rw [classicalRK3Tableau]; rfl

/-- First node `0` of `classicalRK3Tableau`. -/
@[simp, grind =] lemma classicalRK3Tableau_nodes_zero (a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ : ℝ) :
    (classicalRK3Tableau a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃).nodes 0 = 0 := by
  rw [classicalRK3Tableau]; rfl

/-- Second node `c₂` of `classicalRK3Tableau`. -/
@[simp, grind =] lemma classicalRK3Tableau_nodes_one (a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ : ℝ) :
    (classicalRK3Tableau a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃).nodes 1 = c₂ := by
  rw [classicalRK3Tableau]; rfl

/-- Third node `c₃` of `classicalRK3Tableau`. -/
@[simp, grind =] lemma classicalRK3Tableau_nodes_two (a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ : ℝ) :
    (classicalRK3Tableau a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃).nodes 2 = c₃ := by
  rw [classicalRK3Tableau]; rfl

/-- Three-stage explicit Runge–Kutta one-step map for a non-autonomous ODE `u' = f(t, u)`. -/
def classicalRK3Step (f : ℝ → ℝ → ℝ) (a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ t h v : ℝ) : ℝ :=
  let k₁ := f t v
  let k₂ := f (t + c₂ * h) (v + h * (a₂₁ * k₁))
  let k₃ := f (t + c₃ * h) (v + h * (a₃₁ * k₁ + a₃₂ * k₂))
  v + h * (b₁ * k₁ + b₂ * k₂ + b₃ * k₃)

/-- Definitional unfolding of `classicalRK3Step`. -/
lemma classicalRK3Step_def (f : ℝ → ℝ → ℝ) (a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ t h v : ℝ) :
    classicalRK3Step f a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ t h v =
      let k₁ := f t v
      let k₂ := f (t + c₂ * h) (v + h * (a₂₁ * k₁))
      let k₃ := f (t + c₃ * h) (v + h * (a₃₁ * k₁ + a₃₂ * k₂))
      v + h * (b₁ * k₁ + b₂ * k₂ + b₃ * k₃) := by rw [classicalRK3Step]

/-- Shu–Osher-style rewritten form of the three-stage Runge–Kutta step. -/
noncomputable def classicalRK3RewrittenStep (f : ℝ → ℝ → ℝ)
    (a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ t h v : ℝ) : ℝ :=
  let v₁ := v + c₂ * h * f t v
  let v₂ := (1 - a₃₁ / c₂) * v + (a₃₁ / c₂) * v₁ + a₃₂ * h * f (t + c₂ * h) v₁
  let α₁ := (1 / c₂) * (b₁ - (a₃₁ / a₃₂) * b₂)
  let α₂ := b₂ / a₃₂
  (1 - α₁ - α₂) * v + α₁ * v₁ + α₂ * v₂ + b₃ * h * f (t + c₃ * h) v₂

/-- Definitional unfolding of `classicalRK3RewrittenStep`. -/
lemma classicalRK3RewrittenStep_def (f : ℝ → ℝ → ℝ)
    (a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ t h v : ℝ) :
    classicalRK3RewrittenStep f a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ t h v =
      let v₁ := v + c₂ * h * f t v
      let v₂ := (1 - a₃₁ / c₂) * v + (a₃₁ / c₂) * v₁ + a₃₂ * h * f (t + c₂ * h) v₁
      let α₁ := (1 / c₂) * (b₁ - (a₃₁ / a₃₂) * b₂)
      let α₂ := b₂ / a₃₂
      (1 - α₁ - α₂) * v + α₁ * v₁ + α₂ * v₂ + b₃ * h * f (t + c₃ * h) v₂ := by
  rw [classicalRK3RewrittenStep]

/-- Family I of three-stage third-order explicit Runge–Kutta tableaus
(`c₂ ≠ 0, 2/3`, `c₃ ≠ 0, c₂`). -/
noncomputable def rk3FamilyITableau (c₂ c₃ : ℝ) : ButcherTableau 3 :=
  classicalRK3Tableau
    c₂
    (c₃ * (3 * c₂ - 3 * c₂ ^ 2 - c₃) / (c₂ * (2 - 3 * c₂)))
    (c₃ * (c₃ - c₂) / (c₂ * (2 - 3 * c₂)))
    ((6 * c₂ * c₃ - 3 * c₂ - 3 * c₃ + 2) / (6 * c₂ * c₃))
    ((3 * c₃ - 2) / (6 * c₂ * (c₃ - c₂)))
    ((2 - 3 * c₂) / (6 * c₃ * (c₃ - c₂)))
    c₂ c₃

/-- Definitional unfolding of `rk3FamilyITableau`. -/
lemma rk3FamilyITableau_def (c₂ c₃ : ℝ) :
    rk3FamilyITableau c₂ c₃ =
      classicalRK3Tableau
        c₂
        (c₃ * (3 * c₂ - 3 * c₂ ^ 2 - c₃) / (c₂ * (2 - 3 * c₂)))
        (c₃ * (c₃ - c₂) / (c₂ * (2 - 3 * c₂)))
        ((6 * c₂ * c₃ - 3 * c₂ - 3 * c₃ + 2) / (6 * c₂ * c₃))
        ((3 * c₃ - 2) / (6 * c₂ * (c₃ - c₂)))
        ((2 - 3 * c₂) / (6 * c₃ * (c₃ - c₂)))
        c₂ c₃ := by rw [rk3FamilyITableau]

/-- Family II of three-stage third-order explicit Runge–Kutta tableaus
(`c₂ = c₃ = 2/3`, `b₃ ≠ 0`). -/
noncomputable def rk3FamilyIITableau (b₃ : ℝ) : ButcherTableau 3 :=
  classicalRK3Tableau (2 / 3) (2 / 3 - 1 / (4 * b₃)) (1 / (4 * b₃))
    (1 / 4) (3 / 4 - b₃) b₃ (2 / 3) (2 / 3)

/-- Definitional unfolding of `rk3FamilyIITableau`. -/
lemma rk3FamilyIITableau_def (b₃ : ℝ) :
    rk3FamilyIITableau b₃ =
      classicalRK3Tableau (2 / 3) (2 / 3 - 1 / (4 * b₃)) (1 / (4 * b₃))
        (1 / 4) (3 / 4 - b₃) b₃ (2 / 3) (2 / 3) := by rw [rk3FamilyIITableau]

/-- Family III of three-stage third-order explicit Runge–Kutta tableaus
(`c₂ = 2/3, c₃ = 0`, `b₃ ≠ 0`). -/
noncomputable def rk3FamilyIIITableau (b₃ : ℝ) : ButcherTableau 3 :=
  classicalRK3Tableau (2 / 3) (-(1 / (4 * b₃))) (1 / (4 * b₃))
    (1 / 4 - b₃) (3 / 4) b₃ (2 / 3) 0

/-- Definitional unfolding of `rk3FamilyIIITableau`. -/
lemma rk3FamilyIIITableau_def (b₃ : ℝ) :
    rk3FamilyIIITableau b₃ =
      classicalRK3Tableau (2 / 3) (-(1 / (4 * b₃))) (1 / (4 * b₃))
        (1 / 4 - b₃) (3 / 4) b₃ (2 / 3) 0 := by rw [rk3FamilyIIITableau]

/-- Classical Kutta 3-stage 3rd-order tableau (`c = (0, 1/2, 1)`). -/
noncomputable def rk3ClassicalTableau : ButcherTableau 3 :=
  classicalRK3Tableau (1 / 2) (-1) 2 (1 / 6) (2 / 3) (1 / 6) (1 / 2) 1

/-- Definitional unfolding of `rk3ClassicalTableau`. -/
lemma rk3ClassicalTableau_def :
    rk3ClassicalTableau =
      classicalRK3Tableau (1 / 2) (-1) 2 (1 / 6) (2 / 3) (1 / 6) (1 / 2) 1 := by
  rw [rk3ClassicalTableau]

/-- Ralston 3-stage 3rd-order tableau (`c = (0, 1/2, 3/4)`). -/
noncomputable def rk3RalstonTableau : ButcherTableau 3 :=
  classicalRK3Tableau (1 / 2) 0 (3 / 4) (2 / 9) (1 / 3) (4 / 9) (1 / 2) (3 / 4)

/-- Definitional unfolding of `rk3RalstonTableau`. -/
lemma rk3RalstonTableau_def :
    rk3RalstonTableau =
      classicalRK3Tableau (1 / 2) 0 (3 / 4) (2 / 9) (1 / 3) (4 / 9) (1 / 2) (3 / 4) := by
  rw [rk3RalstonTableau]

end ClassicalRK

/-! ### MQ-RBF and IMQ-RBF Explicit Runge–Kutta One-Step Methods -/

section RBFRK

/-- Radial basis scaling factor $\sqrt{1 + \sigma c^2 h^2}$ where
$\sigma = \epsilon^2 \in \mathbb{R}$. -/
noncomputable def mqRadialFactor (σ c h : ℝ) : ℝ := Real.sqrt (1 + σ * c ^ 2 * h ^ 2)

/-- Definitional unfolding of `mqRadialFactor`. -/
lemma mqRadialFactor_def (σ c h : ℝ) :
    mqRadialFactor σ c h = Real.sqrt (1 + σ * c ^ 2 * h ^ 2) := by rw [mqRadialFactor]

/-- At $\sigma = 0$, the radial scaling factor reduces to `1`. -/
@[simp, grind =] lemma mqRadialFactor_zero_shape (c h : ℝ) :
    mqRadialFactor 0 c h = 1 := by simp [mqRadialFactor]

/-- At $h = 0$, the radial scaling factor reduces to `1`. -/
@[simp, grind =] lemma mqRadialFactor_zero_step (σ c : ℝ) :
    mqRadialFactor σ c 0 = 1 := by simp [mqRadialFactor]

/-- At $c = 0$, the radial scaling factor reduces to `1`. -/
@[simp, grind =] lemma mqRadialFactor_zero_node (σ h : ℝ) :
    mqRadialFactor σ 0 h = 1 := by simp [mqRadialFactor]

/-- Nonnegativity of `mqRadialFactor`. -/
theorem mqRadialFactor_nonneg (σ c h : ℝ) : 0 ≤ mqRadialFactor σ c h :=
  Real.sqrt_nonneg _

/-- Positivity of `mqRadialFactor` whenever $1 + \sigma c^2 h^2 > 0$. -/
theorem mqRadialFactor_pos {σ c h : ℝ} (hpos : 0 < 1 + σ * c ^ 2 * h ^ 2) :
    0 < mqRadialFactor σ c h := Real.sqrt_pos.mpr hpos

/-- Square of `mqRadialFactor` when $0 \le 1 + \sigma c^2 h^2$. -/
theorem mqRadialFactor_sq {σ c h : ℝ} (hnonneg : 0 ≤ 1 + σ * c ^ 2 * h ^ 2) :
    mqRadialFactor σ c h ^ 2 = 1 + σ * c ^ 2 * h ^ 2 := Real.sq_sqrt hnonneg

/-- Upper bound `mqRadialFactor σ c h ≤ Real.sqrt (1 + M * c ^ 2 * h ^ 2)` for `|σ| ≤ M`. -/
theorem mqRadialFactor_le_of_abs_le {σ M c h : ℝ} (hσ : |σ| ≤ M) :
    mqRadialFactor σ c h ≤ Real.sqrt (1 + M * c ^ 2 * h ^ 2) := by
  apply Real.sqrt_le_sqrt
  have h1 : σ ≤ M := (le_abs_self σ).trans hσ
  have hnonneg : 0 ≤ c ^ 2 * h ^ 2 := by positivity
  nlinarith

/-- Lower bound `Real.sqrt δ ≤ mqRadialFactor σ c h` when `δ ≤ 1 + σ * c ^ 2 * h ^ 2`. -/
theorem sqrt_le_mqRadialFactor {σ c h δ : ℝ} (hδ : δ ≤ 1 + σ * c ^ 2 * h ^ 2) :
    Real.sqrt δ ≤ mqRadialFactor σ c h := Real.sqrt_le_sqrt hδ

/-- Two-stage MQ-RBF explicit Runge–Kutta one-step map (`mq_rk2`). -/
noncomputable def mqRK2Step (f : ℝ → ℝ → ℝ) (a₂₁ b₁ b₂ c₂ σ t h v : ℝ) : ℝ :=
  let k₁ := f t v
  let k₂ := f (t + c₂ * h) ((v + h * a₂₁ * k₁) * mqRadialFactor σ a₂₁ h)
  v + h * (b₁ * k₁ + b₂ * k₂)

/-- Definitional unfolding of `mqRK2Step`. -/
lemma mqRK2Step_def (f : ℝ → ℝ → ℝ) (a₂₁ b₁ b₂ c₂ σ t h v : ℝ) :
    mqRK2Step f a₂₁ b₁ b₂ c₂ σ t h v =
      let k₁ := f t v
      let k₂ := f (t + c₂ * h) ((v + h * a₂₁ * k₁) * mqRadialFactor σ a₂₁ h)
      v + h * (b₁ * k₁ + b₂ * k₂) := by rw [mqRK2Step]

/-- Evaluation formula for `mqRK2Step`. -/
@[simp, grind =] lemma mqRK2Step_apply (f : ℝ → ℝ → ℝ) (a₂₁ b₁ b₂ c₂ σ t h v : ℝ) :
    mqRK2Step f a₂₁ b₁ b₂ c₂ σ t h v =
      v + h * (b₁ * f t v +
        b₂ * f (t + c₂ * h) ((v + h * a₂₁ * f t v) * mqRadialFactor σ a₂₁ h)) := by
  rw [mqRK2Step]

/-- Rewritten two-stage form of the two-stage MQ-RBF Runge–Kutta method. -/
noncomputable def mqRK2RewrittenStep (f : ℝ → ℝ → ℝ) (a₂₁ b₁ b₂ c₂ σ t h v : ℝ) : ℝ :=
  let s₁ := mqRadialFactor σ a₂₁ h
  let v₁ := s₁ * (v + h * a₂₁ * f t v)
  v * (1 - b₁ / a₂₁) + (b₁ * v₁) / (a₂₁ * s₁) + b₂ * h * f (t + c₂ * h) v₁

/-- Definitional unfolding of `mqRK2RewrittenStep`. -/
lemma mqRK2RewrittenStep_def (f : ℝ → ℝ → ℝ) (a₂₁ b₁ b₂ c₂ σ t h v : ℝ) :
    mqRK2RewrittenStep f a₂₁ b₁ b₂ c₂ σ t h v =
      let s₁ := mqRadialFactor σ a₂₁ h
      let v₁ := s₁ * (v + h * a₂₁ * f t v)
      v * (1 - b₁ / a₂₁) + (b₁ * v₁) / (a₂₁ * s₁) + b₂ * h * f (t + c₂ * h) v₁ := by
  rw [mqRK2RewrittenStep]

/-- Two-stage IMQ-RBF explicit Runge–Kutta one-step map (`eq:imq_2`). -/
noncomputable def imqRK2Step (f : ℝ → ℝ → ℝ) (a₂₁ b₁ b₂ c₂ σ t h v : ℝ) : ℝ :=
  let s₁ := mqRadialFactor σ a₂₁ h
  let k₁ := f t v
  let k₂ := f (t + c₂ * h) (s₁ * h * a₂₁ * k₁ + v / s₁)
  v + h * (b₁ * k₁ + b₂ * k₂)

/-- Definitional unfolding of `imqRK2Step`. -/
lemma imqRK2Step_def (f : ℝ → ℝ → ℝ) (a₂₁ b₁ b₂ c₂ σ t h v : ℝ) :
    imqRK2Step f a₂₁ b₁ b₂ c₂ σ t h v =
      let s₁ := mqRadialFactor σ a₂₁ h
      let k₁ := f t v
      let k₂ := f (t + c₂ * h) (s₁ * h * a₂₁ * k₁ + v / s₁)
      v + h * (b₁ * k₁ + b₂ * k₂) := by rw [imqRK2Step]

/-- Evaluation formula for `imqRK2Step`. -/
@[simp, grind =] lemma imqRK2Step_apply (f : ℝ → ℝ → ℝ) (a₂₁ b₁ b₂ c₂ σ t h v : ℝ) :
    imqRK2Step f a₂₁ b₁ b₂ c₂ σ t h v =
      v + h * (b₁ * f t v +
        b₂ * f (t + c₂ * h)
          (mqRadialFactor σ a₂₁ h * h * a₂₁ * f t v + v / mqRadialFactor σ a₂₁ h)) := by
  rw [imqRK2Step]

/-- Rewritten two-stage form of the two-stage IMQ-RBF Runge–Kutta method. -/
noncomputable def imqRK2RewrittenStep (f : ℝ → ℝ → ℝ) (a₂₁ b₁ b₂ c₂ σ t h v : ℝ) : ℝ :=
  let s₁ := mqRadialFactor σ a₂₁ h
  let v₁ := s₁ * h * a₂₁ * f t v + v / s₁
  v * (1 - b₁ / (a₂₁ * (1 + σ * a₂₁ ^ 2 * h ^ 2))) +
    (b₁ * v₁) / (a₂₁ * s₁) + b₂ * h * f (t + c₂ * h) v₁

/-- Definitional unfolding of `imqRK2RewrittenStep`. -/
lemma imqRK2RewrittenStep_def (f : ℝ → ℝ → ℝ) (a₂₁ b₁ b₂ c₂ σ t h v : ℝ) :
    imqRK2RewrittenStep f a₂₁ b₁ b₂ c₂ σ t h v =
      let s₁ := mqRadialFactor σ a₂₁ h
      let v₁ := s₁ * h * a₂₁ * f t v + v / s₁
      v * (1 - b₁ / (a₂₁ * (1 + σ * a₂₁ ^ 2 * h ^ 2))) +
        (b₁ * v₁) / (a₂₁ * s₁) + b₂ * h * f (t + c₂ * h) v₁ := by
  rw [imqRK2RewrittenStep]

/-- Three-stage MQ-RBF explicit Runge–Kutta one-step map (`eq:mq3`). -/
noncomputable def mqRK3Step (f : ℝ → ℝ → ℝ)
    (a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ σ₂ σ₃ t h v : ℝ) : ℝ :=
  let k₁ := f t v
  let k₂ := f (t + c₂ * h) ((v + h * a₂₁ * k₁) * mqRadialFactor σ₂ c₂ h)
  let k₃ := f (t + c₃ * h) ((v + h * (a₃₁ * k₁ + a₃₂ * k₂)) * mqRadialFactor σ₃ c₃ h)
  v + h * (b₁ * k₁ + b₂ * k₂ + b₃ * k₃)

/-- Definitional unfolding of `mqRK3Step`. -/
lemma mqRK3Step_def (f : ℝ → ℝ → ℝ) (a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ σ₂ σ₃ t h v : ℝ) :
    mqRK3Step f a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ σ₂ σ₃ t h v =
      let k₁ := f t v
      let k₂ := f (t + c₂ * h) ((v + h * a₂₁ * k₁) * mqRadialFactor σ₂ c₂ h)
      let k₃ := f (t + c₃ * h) ((v + h * (a₃₁ * k₁ + a₃₂ * k₂)) * mqRadialFactor σ₃ c₃ h)
      v + h * (b₁ * k₁ + b₂ * k₂ + b₃ * k₃) := by rw [mqRK3Step]

/-- Evaluation formula for `mqRK3Step`. -/
@[simp, grind =] lemma mqRK3Step_apply (f : ℝ → ℝ → ℝ)
    (a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ σ₂ σ₃ t h v : ℝ) :
    mqRK3Step f a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ σ₂ σ₃ t h v =
      let k₁ := f t v
      let k₂ := f (t + c₂ * h) ((v + h * a₂₁ * k₁) * mqRadialFactor σ₂ c₂ h)
      let k₃ := f (t + c₃ * h) ((v + h * (a₃₁ * k₁ + a₃₂ * k₂)) * mqRadialFactor σ₃ c₃ h)
      v + h * (b₁ * k₁ + b₂ * k₂ + b₃ * k₃) := by rw [mqRK3Step]

/-- Rewritten three-stage form of the three-stage MQ-RBF Runge–Kutta method. -/
noncomputable def mqRK3RewrittenStep (f : ℝ → ℝ → ℝ)
    (a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ σ₂ σ₃ t h v : ℝ) : ℝ :=
  let s₂ := mqRadialFactor σ₂ c₂ h
  let s₃ := mqRadialFactor σ₃ c₃ h
  let v₁ := (v + h * a₂₁ * f t v) * s₂
  let v₂ := (v * (1 - a₃₁ / a₂₁) +
    ((a₃₁ * v₁) / (a₂₁ * s₂) + h * a₃₂ * f (t + c₂ * h) v₁)) * s₃
  let α₁ := b₁ / a₂₁
  let α₂ := b₂ / a₃₂
  v * (1 - α₁ - α₂ * (1 - a₃₁ / a₂₁)) +
    v₁ * (α₁ / s₂ - (α₂ * a₃₁) / (a₂₁ * s₂)) +
    (α₂ * v₂) / s₃ + b₃ * h * f (t + c₃ * h) v₂

/-- Definitional unfolding of `mqRK3RewrittenStep`. -/
lemma mqRK3RewrittenStep_def (f : ℝ → ℝ → ℝ)
    (a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ σ₂ σ₃ t h v : ℝ) :
    mqRK3RewrittenStep f a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ σ₂ σ₃ t h v =
      let s₂ := mqRadialFactor σ₂ c₂ h
      let s₃ := mqRadialFactor σ₃ c₃ h
      let v₁ := (v + h * a₂₁ * f t v) * s₂
      let v₂ := (v * (1 - a₃₁ / a₂₁) +
        ((a₃₁ * v₁) / (a₂₁ * s₂) + h * a₃₂ * f (t + c₂ * h) v₁)) * s₃
      let α₁ := b₁ / a₂₁
      let α₂ := b₂ / a₃₂
      v * (1 - α₁ - α₂ * (1 - a₃₁ / a₂₁)) +
        v₁ * (α₁ / s₂ - (α₂ * a₃₁) / (a₂₁ * s₂)) +
        (α₂ * v₂) / s₃ + b₃ * h * f (t + c₃ * h) v₂ := by rw [mqRK3RewrittenStep]

/-- Three-stage IMQ-RBF explicit Runge–Kutta one-step map (`eq:imq3`). -/
noncomputable def imqRK3Step (f : ℝ → ℝ → ℝ)
    (a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ σ₂ σ₃ t h v : ℝ) : ℝ :=
  let s₂ := mqRadialFactor σ₂ c₂ h
  let s₃ := mqRadialFactor σ₃ c₃ h
  let k₁ := f t v
  let k₂ := f (t + c₂ * h) (s₂ * h * a₂₁ * k₁ + v / s₂)
  let k₃ := f (t + c₃ * h) (s₃ * h * (a₃₁ * k₁ + a₃₂ * k₂) + v / s₃)
  v + h * (b₁ * k₁ + b₂ * k₂ + b₃ * k₃)

/-- Definitional unfolding of `imqRK3Step`. -/
lemma imqRK3Step_def (f : ℝ → ℝ → ℝ) (a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ σ₂ σ₃ t h v : ℝ) :
    imqRK3Step f a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ σ₂ σ₃ t h v =
      let s₂ := mqRadialFactor σ₂ c₂ h
      let s₃ := mqRadialFactor σ₃ c₃ h
      let k₁ := f t v
      let k₂ := f (t + c₂ * h) (s₂ * h * a₂₁ * k₁ + v / s₂)
      let k₃ := f (t + c₃ * h) (s₃ * h * (a₃₁ * k₁ + a₃₂ * k₂) + v / s₃)
      v + h * (b₁ * k₁ + b₂ * k₂ + b₃ * k₃) := by rw [imqRK3Step]

/-- Evaluation formula for `imqRK3Step`. -/
@[simp, grind =] lemma imqRK3Step_apply (f : ℝ → ℝ → ℝ)
    (a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ σ₂ σ₃ t h v : ℝ) :
    imqRK3Step f a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ σ₂ σ₃ t h v =
      let s₂ := mqRadialFactor σ₂ c₂ h
      let s₃ := mqRadialFactor σ₃ c₃ h
      let k₁ := f t v
      let k₂ := f (t + c₂ * h) (s₂ * h * a₂₁ * k₁ + v / s₂)
      let k₃ := f (t + c₃ * h) (s₃ * h * (a₃₁ * k₁ + a₃₂ * k₂) + v / s₃)
      v + h * (b₁ * k₁ + b₂ * k₂ + b₃ * k₃) := by rw [imqRK3Step]

end RBFRK

end Papers.arxiv_2507_14474
