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

public import Papers.arxiv_2507_14474.Defs

/-!
# Algebraic Order Conditions, Rewritten Forms, and Optimal RBF Shape Parameters

Algebraic order conditions for classical two- and three-stage explicit Runge–Kutta tableaus,
bridges to `ButcherTableau.explicitStep`, Shu–Osher rewritten stage equivalences, zero-shape
reductions, optimal radial basis function (RBF) shape parameters, and quadratic/cubic residual
annihilation identities (Sections 2 and 3 of `arXiv:2507.14474`).

## Main declarations

- **Section 2**: `classicalRK2Tableau_isNodeConsistent`, `classicalRK2Tableau_isExplicit`,
  `classicalRK2Tableau_isOrderTwo_iff`, `classicalRK2OneParamTableau_isOrderTwo`,
  `classicalRK2RewrittenStep_eq`, `classicalRK2Tableau_explicitStep_eq`,
  `classicalRK3Tableau_isNodeConsistent`, `classicalRK3Tableau_isExplicit`,
  `classicalRK3Tableau_isOrderThree_iff`, `classicalRK3RewrittenStep_eq`,
  `classicalRK3Tableau_explicitStep_eq`, and order-3 theorems for Families I–III, Kutta RK3,
  and Ralston RK3.
- **Section 3**: `mqRK2Step_zero_shape`, `imqRK2Step_zero_shape`, `mqRK3Step_zero_shape`,
  `imqRK3Step_zero_shape`, `mqRK2RewrittenStep_eq`, `imqRK2RewrittenStep_eq`,
  `mqRK3RewrittenStep_eq`, `mqRK2OptimalShape`, `imqRK2OptimalShape`,
  `mqRK2_quadratic_annihilation`, `imqRK2_quadratic_annihilation`, `mqRK3ShapeCoupling`,
  `mqRK3OptimalShapeI`..`III`, `imqRK3OptimalShapeI`..`IV`, `mqRK3CubicAnnihilation`,
  `imqRK3CubicAnnihilation`.

## Source correspondence

- `IJCMmanuscript.tex` (`arXiv:2507.14474v2`, Sections 2–3):
  lines 163–668.
-/

public section

namespace Papers.arxiv_2507_14474

/-! ### Section 2: Classical Two- and Three-Stage Order Conditions and Rewritten Forms -/

section Section2

/-- `classicalRK2Tableau a₂₁ b₁ b₂ c₂` is node-consistent iff `a₂₁ = c₂`. -/
theorem classicalRK2Tableau_isNodeConsistent (a₂₁ b₁ b₂ c₂ : ℝ) :
    (classicalRK2Tableau a₂₁ b₁ b₂ c₂).IsNodeConsistent ↔ a₂₁ = c₂ := by
  rw [ButcherTableau.isNodeConsistent_iff, Fin.forall_fin_two]
  simp [Fin.sum_univ_two, eq_comm]

/-- `classicalRK2Tableau a₂₁ b₁ b₂ c₂` is always explicit. -/
theorem classicalRK2Tableau_isExplicit (a₂₁ b₁ b₂ c₂ : ℝ) :
    (classicalRK2Tableau a₂₁ b₁ b₂ c₂).IsExplicit :=
  ButcherTableau.isExplicit_iff.mpr fun _ _ ↦ classicalRK2Tableau_matrix_of_le _ _ _ _

/-- `classicalRK2Tableau` has order 2 iff `b₁ + b₂ = 1` and `b₂ * c₂ = 1 / 2`. -/
theorem classicalRK2Tableau_isOrderTwo_iff (a₂₁ b₁ b₂ c₂ : ℝ) :
    (classicalRK2Tableau a₂₁ b₁ b₂ c₂).IsOrderTwo ↔ b₁ + b₂ = 1 ∧ b₂ * c₂ = 1 / 2 := by
  rw [ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp

/-- The one-parameter two-stage tableau with `a₂₁ = c₂`, `b₁ = 1 - 1 / (2 c₂)`, `b₂ = 1 / (2 c₂)`
(`c₂ ≠ 0`) is node-consistent and second-order. -/
theorem classicalRK2OneParamTableau_isOrderTwo {c₂ : ℝ} (hc₂ : c₂ ≠ 0) :
    let T := classicalRK2Tableau c₂ (1 - 1 / (2 * c₂)) (1 / (2 * c₂)) c₂
    T.IsNodeConsistent ∧ T.IsOrderTwo := by
  refine ⟨(classicalRK2Tableau_isNodeConsistent _ _ _ _).mpr rfl, ?_⟩
  rw [classicalRK2Tableau_isOrderTwo_iff]
  exact ⟨by ring, by field_simp⟩

/-- Equivalence between `classicalRK2RewrittenStep` and `classicalRK2Step` for `c₂ ≠ 0`. -/
theorem classicalRK2RewrittenStep_eq (f : ℝ → ℝ → ℝ) {c₂ : ℝ} (hc₂ : c₂ ≠ 0) (t h v : ℝ) :
    classicalRK2RewrittenStep f c₂ t h v =
      classicalRK2Step f c₂ (1 - 1 / (2 * c₂)) (1 / (2 * c₂)) c₂ t h v := by
  rw [classicalRK2RewrittenStep_def, classicalRK2Step_apply]
  field_simp
  ring

/-- `ButcherTableau.explicitStep` for `classicalRK2Tableau` on autonomous `g : ℝ → ℝ` agrees
with `classicalRK2Step`. -/
theorem classicalRK2Tableau_explicitStep_autonomous (g : ℝ → ℝ)
    (a₂₁ b₁ b₂ c₂ t h v : ℝ) :
    (classicalRK2Tableau a₂₁ b₁ b₂ c₂).explicitStep g h v =
      classicalRK2Step (fun _ u ↦ g u) a₂₁ b₁ b₂ c₂ t h v := by
  let T := classicalRK2Tableau a₂₁ b₁ b₂ c₂
  have hs0 : T.explicitStages g h v 0 = v := by
    rw [ButcherTableau.explicitStages_apply]; simp
  have hs1 : T.explicitStages g h v 1 = v + h * a₂₁ * g v := by
    rw [ButcherTableau.explicitStages_apply, Fin.sum_univ_two]
    simp [T, hs0]; ring
  rw [ButcherTableau.explicitStep_eq_add_smul, Fin.sum_univ_two, hs0, hs1,
    classicalRK2Step_apply]
  simp

/-- `ButcherTableau.explicitStep` for a node-consistent `classicalRK2Tableau` applied to the
time-augmented ODE vector field `(t, u) ↦ (1, f t u)` yields `classicalRK2Step`. -/
theorem classicalRK2Tableau_explicitStep_eq (f : ℝ → ℝ → ℝ) (b₁ b₂ c₂ t h v : ℝ) :
    ((classicalRK2Tableau c₂ b₁ b₂ c₂).explicitStep (fun p : ℝ × ℝ ↦ (1, f p.1 p.2)) h (t, v)).2 =
      classicalRK2Step f c₂ b₁ b₂ c₂ t h v := by
  let F : ℝ × ℝ → ℝ × ℝ := fun p ↦ (1, f p.1 p.2)
  let T := classicalRK2Tableau c₂ b₁ b₂ c₂
  have hs0 : T.explicitStages F h (t, v) 0 = (t, v) := by
    rw [ButcherTableau.explicitStages_apply]; simp
  have hs1 : T.explicitStages F h (t, v) 1 = (t + c₂ * h, v + h * c₂ * f t v) := by
    rw [ButcherTableau.explicitStages_apply, Fin.sum_univ_two]
    ext <;> simp [T, F, hs0] <;> ring
  rw [ButcherTableau.explicitStep_eq_add_smul, Fin.sum_univ_two, hs0, hs1,
    classicalRK2Step_apply]
  simp

/-- `classicalRK3Tableau` is node-consistent iff `a₂₁ = c₂` and `a₃₁ + a₃₂ = c₃`. -/
theorem classicalRK3Tableau_isNodeConsistent (a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ : ℝ) :
    (classicalRK3Tableau a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃).IsNodeConsistent ↔
      a₂₁ = c₂ ∧ a₃₁ + a₃₂ = c₃ := by
  rw [ButcherTableau.isNodeConsistent_iff, Fin.forall_fin_succ, Fin.forall_fin_two]
  simp [Fin.sum_univ_three, eq_comm]

/-- `classicalRK3Tableau` is always explicit. -/
theorem classicalRK3Tableau_isExplicit (a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ : ℝ) :
    (classicalRK3Tableau a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃).IsExplicit :=
  ButcherTableau.isExplicit_iff.mpr fun _ _ ↦ classicalRK3Tableau_matrix_of_le _ _ _ _ _ _ _ _

/-- `classicalRK3Tableau` satisfies the order-3 Butcher conditions iff `b₁ + b₂ + b₃ = 1`,
`b₂ * c₂ + b₃ * c₃ = 1 / 2`, `b₂ * c₂ ^ 2 + b₃ * c₃ ^ 2 = 1 / 3`, `a₃₂ * b₃ * c₂ = 1 / 6`. -/
theorem classicalRK3Tableau_isOrderThree_iff (a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ : ℝ) :
    (classicalRK3Tableau a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃).IsOrderThree ↔
      b₁ + b₂ + b₃ = 1 ∧ b₂ * c₂ + b₃ * c₃ = 1 / 2 ∧
      b₂ * c₂ ^ 2 + b₃ * c₃ ^ 2 = 1 / 3 ∧ a₃₂ * b₃ * c₂ = 1 / 6 := by
  rw [ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  simp only [Fin.sum_univ_three, classicalRK3Tableau_weights_zero,
    classicalRK3Tableau_weights_one, classicalRK3Tableau_weights_two,
    classicalRK3Tableau_nodes_zero, classicalRK3Tableau_nodes_one,
    classicalRK3Tableau_nodes_two, classicalRK3Tableau_matrix_two_one,
    classicalRK3Tableau_matrix_of_le _ _ _ _ _ _ _ _ (le_refl _),
    classicalRK3Tableau_matrix_of_le _ _ _ _ _ _ _ _ (show (0 : Fin 3) ≤ 1 by decide),
    classicalRK3Tableau_matrix_of_le _ _ _ _ _ _ _ _ (show (0 : Fin 3) ≤ 2 by decide),
    classicalRK3Tableau_matrix_of_le _ _ _ _ _ _ _ _ (show (1 : Fin 3) ≤ 2 by decide),
    zero_mul, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, zero_add]
  rw [mul_comm b₃ a₃₂, and_assoc]

/-- Equivalence between `classicalRK3RewrittenStep` and `classicalRK3Step` (`c₂, a₃₂ ≠ 0`). -/
theorem classicalRK3RewrittenStep_eq (f : ℝ → ℝ → ℝ) (a₃₁ : ℝ) {a₃₂ : ℝ} (ha₃₂ : a₃₂ ≠ 0)
    (b₁ b₂ b₃ : ℝ) {c₂ : ℝ} (hc₂ : c₂ ≠ 0) (c₃ t h v : ℝ) :
    classicalRK3RewrittenStep f a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ t h v =
      classicalRK3Step f c₂ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ t h v := by
  rw [classicalRK3RewrittenStep_def, classicalRK3Step_def]
  dsimp only
  have hv2 : (1 - a₃₁ / c₂) * v + (a₃₁ / c₂) * (v + c₂ * h * f t v) +
      a₃₂ * h * f (t + c₂ * h) (v + c₂ * h * f t v) =
      v + h * (a₃₁ * f t v + a₃₂ * f (t + c₂ * h) (v + h * (c₂ * f t v))) := by field_simp; ring
  rw [hv2]
  field_simp
  ring

/-- `ButcherTableau.explicitStep` for `classicalRK3Tableau` on autonomous `g : ℝ → ℝ` agrees
with `classicalRK3Step`. -/
theorem classicalRK3Tableau_explicitStep_autonomous (g : ℝ → ℝ)
    (a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ t h v : ℝ) :
    (classicalRK3Tableau a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃).explicitStep g h v =
      classicalRK3Step (fun _ u ↦ g u) a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ t h v := by
  let T := classicalRK3Tableau a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃
  have hs0 : T.explicitStages g h v 0 = v := by
    rw [ButcherTableau.explicitStages_apply]; simp
  have hs1 : T.explicitStages g h v 1 = v + h * (a₂₁ * g v) := by
    rw [ButcherTableau.explicitStages_apply, Fin.sum_univ_three]
    simp [T, hs0]
  have hs2 : T.explicitStages g h v 2 =
      v + h * (a₃₁ * g v + a₃₂ * g (v + h * (a₂₁ * g v))) := by
    rw [ButcherTableau.explicitStages_apply, Fin.sum_univ_three]
    simp [T, hs0, hs1]
  rw [ButcherTableau.explicitStep_eq_add_smul, Fin.sum_univ_three, hs0, hs1, hs2,
    classicalRK3Step_def]
  simp

/-- `ButcherTableau.explicitStep` for a node-consistent `classicalRK3Tableau` applied to the
time-augmented ODE vector field `(t, u) ↦ (1, f t u)` yields `classicalRK3Step`. -/
theorem classicalRK3Tableau_explicitStep_eq (f : ℝ → ℝ → ℝ)
    (a₃₁ a₃₂ b₁ b₂ b₃ c₂ t h v : ℝ) :
    ((classicalRK3Tableau c₂ a₃₁ a₃₂ b₁ b₂ b₃ c₂ (a₃₁ + a₃₂)).explicitStep
        (fun p : ℝ × ℝ ↦ (1, f p.1 p.2)) h (t, v)).2 =
      classicalRK3Step f c₂ a₃₁ a₃₂ b₁ b₂ b₃ c₂ (a₃₁ + a₃₂) t h v := by
  let F : ℝ × ℝ → ℝ × ℝ := fun p ↦ (1, f p.1 p.2)
  let T := classicalRK3Tableau c₂ a₃₁ a₃₂ b₁ b₂ b₃ c₂ (a₃₁ + a₃₂)
  have hs0 : T.explicitStages F h (t, v) 0 = (t, v) := by
    rw [ButcherTableau.explicitStages_apply]; simp
  have hs1 : T.explicitStages F h (t, v) 1 = (t + c₂ * h, v + h * (c₂ * f t v)) := by
    rw [ButcherTableau.explicitStages_apply, Fin.sum_univ_three]
    ext <;> simp [T, F, hs0]; ring
  have hs2 : T.explicitStages F h (t, v) 2 =
      (t + (a₃₁ + a₃₂) * h,
        v + h * (a₃₁ * f t v + a₃₂ * f (t + c₂ * h) (v + h * (c₂ * f t v)))) := by
    rw [ButcherTableau.explicitStages_apply, Fin.sum_univ_three]
    ext <;> simp [T, F, hs0, hs1]; ring
  rw [ButcherTableau.explicitStep_eq_add_smul, Fin.sum_univ_three, hs0, hs1, hs2,
    classicalRK3Step_def]
  simp

/-- Family I three-stage tableau is node-consistent for `c₂ ≠ 0`, `c₂ ≠ 2 / 3`. -/
theorem rk3FamilyITableau_isNodeConsistent {c₂ c₃ : ℝ} (hc₂ : c₂ ≠ 0) (hc₂' : c₂ ≠ 2 / 3) :
    (rk3FamilyITableau c₂ c₃).IsNodeConsistent := by
  rw [rk3FamilyITableau_def, classicalRK3Tableau_isNodeConsistent]
  exact ⟨rfl, by have : 2 - 3 * c₂ ≠ 0 := fun h ↦ hc₂' (by linarith); field_simp; ring⟩

/-- Family I three-stage tableau is order-3 for `c₂ ≠ 0`, `c₂ ≠ 2 / 3`, `c₃ ≠ 0`, `c₂ ≠ c₃`. -/
theorem rk3FamilyITableau_isOrderThree {c₂ c₃ : ℝ} (hc₂ : c₂ ≠ 0) (hc₂' : c₂ ≠ 2 / 3)
    (hc₃ : c₃ ≠ 0) (hdiff : c₂ ≠ c₃) : (rk3FamilyITableau c₂ c₃).IsOrderThree := by
  rw [rk3FamilyITableau_def, classicalRK3Tableau_isOrderThree_iff]
  have : 2 - 3 * c₂ ≠ 0 := fun h ↦ hc₂' (by linarith)
  have : c₃ - c₂ ≠ 0 := sub_ne_zero.mpr hdiff.symm
  have : 2 - c₂ * 3 ≠ 0 := fun h ↦ hc₂' (by linarith)
  refine ⟨by field_simp; ring, by field_simp; ring, by field_simp; ring, by field_simp⟩

/-- Family II three-stage tableau is node-consistent for `b₃ ≠ 0`. -/
theorem rk3FamilyIITableau_isNodeConsistent {b₃ : ℝ} (hb₃ : b₃ ≠ 0) :
    (rk3FamilyIITableau b₃).IsNodeConsistent := by
  rw [rk3FamilyIITableau_def, classicalRK3Tableau_isNodeConsistent]
  exact ⟨rfl, by field_simp; ring⟩

/-- Family II three-stage tableau satisfies the order-3 Butcher conditions for `b₃ ≠ 0`. -/
theorem rk3FamilyIITableau_isOrderThree {b₃ : ℝ} (hb₃ : b₃ ≠ 0) :
    (rk3FamilyIITableau b₃).IsOrderThree := by
  rw [rk3FamilyIITableau_def, classicalRK3Tableau_isOrderThree_iff]
  exact ⟨by ring, by ring, by ring, by field_simp; ring⟩

/-- Family III three-stage tableau is node-consistent for `b₃ ≠ 0`. -/
theorem rk3FamilyIIITableau_isNodeConsistent {b₃ : ℝ} (hb₃ : b₃ ≠ 0) :
    (rk3FamilyIIITableau b₃).IsNodeConsistent := by
  rw [rk3FamilyIIITableau_def, classicalRK3Tableau_isNodeConsistent]
  exact ⟨rfl, by field_simp; ring⟩

/-- Family III three-stage tableau satisfies the order-3 Butcher conditions for `b₃ ≠ 0`. -/
theorem rk3FamilyIIITableau_isOrderThree {b₃ : ℝ} (hb₃ : b₃ ≠ 0) :
    (rk3FamilyIIITableau b₃).IsOrderThree := by
  rw [rk3FamilyIIITableau_def, classicalRK3Tableau_isOrderThree_iff]
  exact ⟨by ring, by ring, by ring, by field_simp; ring⟩

/-- Classical Kutta 3-stage tableau is node-consistent and satisfies order-3 conditions. -/
theorem rk3ClassicalTableau_isOrderThree :
    rk3ClassicalTableau.IsNodeConsistent ∧ rk3ClassicalTableau.IsOrderThree := by
  rw [rk3ClassicalTableau_def, classicalRK3Tableau_isNodeConsistent,
    classicalRK3Tableau_isOrderThree_iff]
  norm_num

/-- Ralston 3-stage tableau is node-consistent and satisfies order-3 conditions. -/
theorem rk3RalstonTableau_isOrderThree :
    rk3RalstonTableau.IsNodeConsistent ∧ rk3RalstonTableau.IsOrderThree := by
  rw [rk3RalstonTableau_def, classicalRK3Tableau_isNodeConsistent,
    classicalRK3Tableau_isOrderThree_iff]
  norm_num

end Section2

/-! ### Section 3: Zero-Shape Reductions, Rewritten Forms, and Optimal Shape Parameters -/

section Section3Algebra

/-- At shape parameter `σ = 0`, `mqRK2Step` reduces identically to `classicalRK2Step`. -/
theorem mqRK2Step_zero_shape (f : ℝ → ℝ → ℝ) (a₂₁ b₁ b₂ c₂ t h v : ℝ) :
    mqRK2Step f a₂₁ b₁ b₂ c₂ 0 t h v = classicalRK2Step f a₂₁ b₁ b₂ c₂ t h v := by simp

/-- At shape parameter `σ = 0`, `imqRK2Step` reduces identically to `classicalRK2Step`. -/
theorem imqRK2Step_zero_shape (f : ℝ → ℝ → ℝ) (a₂₁ b₁ b₂ c₂ t h v : ℝ) :
    imqRK2Step f a₂₁ b₁ b₂ c₂ 0 t h v = classicalRK2Step f a₂₁ b₁ b₂ c₂ t h v := by
  rw [imqRK2Step_apply, classicalRK2Step_apply]; simp [add_comm]

/-- At shape parameters `σ₂ = σ₃ = 0`, `mqRK3Step` reduces identically to `classicalRK3Step`. -/
theorem mqRK3Step_zero_shape (f : ℝ → ℝ → ℝ) (a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ t h v : ℝ) :
    mqRK3Step f a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ 0 0 t h v =
      classicalRK3Step f a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ t h v := by
  rw [mqRK3Step_def, classicalRK3Step_def]; simp [mul_assoc]

/-- At shape parameters `σ₂ = σ₃ = 0`, `imqRK3Step` reduces identically to `classicalRK3Step`. -/
theorem imqRK3Step_zero_shape (f : ℝ → ℝ → ℝ) (a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ t h v : ℝ) :
    imqRK3Step f a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ 0 0 t h v =
      classicalRK3Step f a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ t h v := by
  rw [imqRK3Step_def, classicalRK3Step_def]; simp [add_comm, mul_assoc]

/-- Equivalence of `mqRK2RewrittenStep` and `mqRK2Step` (`a₂₁ ≠ 0`, `0 < 1 + σ a₂₁² h²`). -/
theorem mqRK2RewrittenStep_eq (f : ℝ → ℝ → ℝ) {a₂₁ : ℝ} (ha₂₁ : a₂₁ ≠ 0)
    (b₁ b₂ c₂ σ t h v : ℝ) (hs : 0 < 1 + σ * a₂₁ ^ 2 * h ^ 2) :
    mqRK2RewrittenStep f a₂₁ b₁ b₂ c₂ σ t h v = mqRK2Step f a₂₁ b₁ b₂ c₂ σ t h v := by
  rw [mqRK2RewrittenStep_def, mqRK2Step_apply]; dsimp only
  have : mqRadialFactor σ a₂₁ h ≠ 0 := (mqRadialFactor_pos hs).ne'
  rw [mul_comm (mqRadialFactor σ a₂₁ h) (v + h * a₂₁ * f t v)]; field_simp; ring

/-- Equivalence of `imqRK2RewrittenStep` and `imqRK2Step` (`a₂₁ ≠ 0`, `0 < 1 + σ a₂₁² h²`). -/
theorem imqRK2RewrittenStep_eq (f : ℝ → ℝ → ℝ) {a₂₁ : ℝ} (ha₂₁ : a₂₁ ≠ 0)
    (b₁ b₂ c₂ σ t h v : ℝ) (hs : 0 < 1 + σ * a₂₁ ^ 2 * h ^ 2) :
    imqRK2RewrittenStep f a₂₁ b₁ b₂ c₂ σ t h v = imqRK2Step f a₂₁ b₁ b₂ c₂ σ t h v := by
  rw [imqRK2RewrittenStep_def, imqRK2Step_apply]; dsimp only
  have : mqRadialFactor σ a₂₁ h ≠ 0 := (mqRadialFactor_pos hs).ne'
  rw [← mqRadialFactor_sq hs.le]; field_simp; ring

/-- Equivalence of `mqRK3RewrittenStep` and `mqRK3Step` under non-degeneracy and positivity. -/
theorem mqRK3RewrittenStep_eq (f : ℝ → ℝ → ℝ) {a₂₁ : ℝ} (ha₂₁ : a₂₁ ≠ 0) (a₃₁ : ℝ)
    {a₃₂ : ℝ} (ha₃₂ : a₃₂ ≠ 0) (b₁ b₂ b₃ c₂ c₃ σ₂ σ₃ t h v : ℝ)
    (hs₂ : 0 < 1 + σ₂ * c₂ ^ 2 * h ^ 2) (hs₃ : 0 < 1 + σ₃ * c₃ ^ 2 * h ^ 2) :
    mqRK3RewrittenStep f a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ σ₂ σ₃ t h v =
      mqRK3Step f a₂₁ a₃₁ a₃₂ b₁ b₂ b₃ c₂ c₃ σ₂ σ₃ t h v := by
  rw [mqRK3RewrittenStep_def, mqRK3Step_apply]; dsimp only
  have : mqRadialFactor σ₂ c₂ h ≠ 0 := (mqRadialFactor_pos hs₂).ne'
  have : mqRadialFactor σ₃ c₃ h ≠ 0 := (mqRadialFactor_pos hs₃).ne'
  have hv2 : (v * (1 - a₃₁ / a₂₁) + ((a₃₁ * ((v + h * a₂₁ * f t v) * mqRadialFactor σ₂ c₂ h)) /
      (a₂₁ * mqRadialFactor σ₂ c₂ h) + h * a₃₂ * f (t + c₂ * h)
        ((v + h * a₂₁ * f t v) * mqRadialFactor σ₂ c₂ h))) * mqRadialFactor σ₃ c₃ h =
      (v + h * (a₃₁ * f t v + a₃₂ * f (t + c₂ * h)
        ((v + h * a₂₁ * f t v) * mqRadialFactor σ₂ c₂ h))) * mqRadialFactor σ₃ c₃ h := by
    field_simp; ring
  rw [hv2]; field_simp; ring

/-- Optimal MQ-RK2 shape parameter $\sigma = (f_t + f f_u) / u$. -/
noncomputable def mqRK2OptimalShape (f ft fu u : ℝ) : ℝ := (ft + f * fu) / u
/-- Definitional unfolding of `mqRK2OptimalShape`. -/
lemma mqRK2OptimalShape_def (f ft fu u : ℝ) :
    mqRK2OptimalShape f ft fu u = (ft + f * fu) / u := by rw [mqRK2OptimalShape]
/-- Optimal IMQ-RK2 shape parameter $\sigma = -(f_t + f f_u) / u$. -/
noncomputable def imqRK2OptimalShape (f ft fu u : ℝ) : ℝ := -((ft + f * fu) / u)
/-- Definitional unfolding of `imqRK2OptimalShape`. -/
lemma imqRK2OptimalShape_def (f ft fu u : ℝ) :
    imqRK2OptimalShape f ft fu u = -((ft + f * fu) / u) := by rw [imqRK2OptimalShape]

/-- Exact cancellation of the $\mathcal{O}(h^2)$ residual for MQ-RK2 at optimal $\sigma$. -/
theorem mqRK2_quadratic_annihilation (f ft fu : ℝ) {u : ℝ} (hu : u ≠ 0) :
    let a₂₁ : ℝ := 2 / 3; let b₂ : ℝ := 3 / 4; let σ := mqRK2OptimalShape f ft fu u
    (ft + f * fu) * fu / 6 - σ * a₂₁ ^ 2 * b₂ * u * fu / 2 = 0 := by
  dsimp only; rw [mqRK2OptimalShape_def]; field_simp; ring

/-- Exact cancellation of the $\mathcal{O}(h^2)$ residual for IMQ-RK2 at optimal $\sigma$. -/
theorem imqRK2_quadratic_annihilation (f ft fu : ℝ) {u : ℝ} (hu : u ≠ 0) :
    let a₂₁ : ℝ := 2 / 3; let b₂ : ℝ := 3 / 4; let σ := imqRK2OptimalShape f ft fu u
    (ft + f * fu) * fu / 6 + σ * a₂₁ ^ 2 * b₂ * u * fu / 2 = 0 := by
  dsimp only; rw [imqRK2OptimalShape_def]; field_simp; ring

/-- Shape coupling relation $b_2 c_2^2 \sigma_2 + b_3 c_3^2 \sigma_3 = 0$. -/
def mqRK3ShapeCoupling (b₂ b₃ c₂ c₃ σ₂ σ₃ : ℝ) : Prop :=
  b₂ * c₂ ^ 2 * σ₂ + b₃ * c₃ ^ 2 * σ₃ = 0
/-- Definitional unfolding of `mqRK3ShapeCoupling`. -/
lemma mqRK3ShapeCoupling_def (b₂ b₃ c₂ c₃ σ₂ σ₃ : ℝ) :
    mqRK3ShapeCoupling b₂ b₃ c₂ c₃ σ₂ σ₃ = (b₂ * c₂ ^ 2 * σ₂ + b₃ * c₃ ^ 2 * σ₃ = 0) := by
  rw [mqRK3ShapeCoupling]
/-- Shape coupling for Kutta tableau (IMQ Case I, `σ₃ = -σ₂`). -/
theorem imqRK3ShapeCoupling_caseI (σ₂ : ℝ) :
    mqRK3ShapeCoupling (2 / 3) (1 / 6) (1 / 2) 1 σ₂ (-σ₂) := by
  rw [mqRK3ShapeCoupling_def]; ring
/-- Shape coupling in MQ Case I / IMQ Case II (`σ₃ = -(1 / 5) * σ₂`). -/
theorem mqRK3ShapeCoupling_caseI (σ₂ : ℝ) :
    mqRK3ShapeCoupling (1 / 2) (2 / 5) (1 / 3) (5 / 6) σ₂ (-(1 / 5) * σ₂) := by
  rw [mqRK3ShapeCoupling_def]; ring
/-- Shape coupling in MQ Case II / IMQ Case III (`σ₃ = -σ₂`). -/
theorem mqRK3ShapeCoupling_caseII (σ₂ : ℝ) :
    mqRK3ShapeCoupling (1 / 6) (2 / 3) 1 (1 / 2) σ₂ (-σ₂) := by
  rw [mqRK3ShapeCoupling_def]; ring
/-- Shape coupling in MQ Case III / IMQ Case IV (`σ₃ = -(1 / 3) * σ₂`). -/
theorem mqRK3ShapeCoupling_caseIII (σ₂ : ℝ) :
    mqRK3ShapeCoupling (1 / 3) (4 / 9) (1 / 2) (3 / 4) σ₂ (-(1 / 3) * σ₂) := by
  rw [mqRK3ShapeCoupling_def]; ring

/-- Optimal MQ-RK3 shape parameter $\sigma_2$ for Case I. -/
noncomputable def mqRK3OptimalShapeI (f ft fu ftt ftu fuu u : ℝ) : ℝ :=
  (f * ft * fuu - 3 * f * fu ^ 3 - f * fu * ftu - 3 * ft * fu ^ 2 + ft * ftu - ftt * fu) /
    (u * f * fuu - 2 * u * fu ^ 2 + u * ftu + f * fu)
/-- Optimal MQ-RK3 shape parameter $\sigma_2$ for Case II. -/
noncomputable def mqRK3OptimalShapeII (f ft fu ftt ftu fuu u : ℝ) : ℝ :=
  (f * ft * fuu + f * fu ^ 3 - f * fu * ftu + ft * fu ^ 2 + ft * ftu - ftt * fu) /
    (u * f * fuu + 2 * u * fu ^ 2 + u * ftu + f * fu)
/-- Optimal MQ-RK3 shape parameter $\sigma_2$ for Case III. -/
noncomputable def mqRK3OptimalShapeIII (f ft fu ftu fuu fttt fttu ftuu fuuu u : ℝ) : ℝ :=
  (-(1 / 3 : ℝ) * f ^ 3 * fuuu - f ^ 2 * ftuu - 4 * f * fu ^ 3 -
      f * fttu - 4 * ft * fu ^ 2 - (1 / 3 : ℝ) * fttt) /
    (u * f * fuu - 4 * u * fu ^ 2 + u * ftu + f * fu)
/-- Optimal IMQ-RK3 shape parameter $\sigma_2$ for Case I (Kutta tableau). -/
noncomputable def imqRK3OptimalShapeI (f ft fu ftu fuu u : ℝ) : ℝ :=
  (-(f ^ 2) * fu * fuu - f * ft * fuu + f * fu ^ 3 - f * fu * ftu + ft * fu ^ 2 - ft * ftu) /
    (u * f * fuu - u * fu ^ 2 + u * ftu - f * fu)
/-- Optimal IMQ-RK3 shape parameter $\sigma_2$ for Case II. -/
noncomputable def imqRK3OptimalShapeII (f ft fu ftt ftu fuu u : ℝ) : ℝ :=
  (-f * ft * fuu + 3 * f * fu ^ 3 + f * fu * ftu + 3 * ft * fu ^ 2 - ft * ftu + ftt * fu) /
    (u * f * fuu - 2 * u * fu ^ 2 + u * ftu - f * fu)
/-- Optimal IMQ-RK3 shape parameter $\sigma_2$ for Case III. -/
noncomputable def imqRK3OptimalShapeIII (f ft fu ftt ftu fuu u : ℝ) : ℝ :=
  (-f * ft * fuu - f * fu ^ 3 + f * fu * ftu - ft * fu ^ 2 - ft * ftu + ftt * fu) /
    (u * f * fuu + 2 * u * fu ^ 2 + u * ftu - f * fu)
/-- Optimal IMQ-RK3 shape parameter $\sigma_2$ for Case IV (Ralston tableau). -/
noncomputable def imqRK3OptimalShapeIV (f ft fu ftu fuu fttt fttu ftuu fuuu u : ℝ) : ℝ :=
  ((1 / 3 : ℝ) * f ^ 3 * fuuu + f ^ 2 * ftuu + 4 * f * fu ^ 3 +
      f * fttu + 4 * ft * fu ^ 2 + (1 / 3 : ℝ) * fttt) /
    (u * f * fuu - 4 * u * fu ^ 2 + u * ftu - f * fu)

/-- Definitional unfolding of `mqRK3OptimalShapeI`. -/
lemma mqRK3OptimalShapeI_def (f ft fu ftt ftu fuu u : ℝ) :
    mqRK3OptimalShapeI f ft fu ftt ftu fuu u =
      (f * ft * fuu - 3 * f * fu ^ 3 - f * fu * ftu - 3 * ft * fu ^ 2 + ft * ftu - ftt * fu) /
        (u * f * fuu - 2 * u * fu ^ 2 + u * ftu + f * fu) := by rw [mqRK3OptimalShapeI]
/-- Definitional unfolding of `mqRK3OptimalShapeII`. -/
lemma mqRK3OptimalShapeII_def (f ft fu ftt ftu fuu u : ℝ) :
    mqRK3OptimalShapeII f ft fu ftt ftu fuu u =
      (f * ft * fuu + f * fu ^ 3 - f * fu * ftu + ft * fu ^ 2 + ft * ftu - ftt * fu) /
        (u * f * fuu + 2 * u * fu ^ 2 + u * ftu + f * fu) := by rw [mqRK3OptimalShapeII]
/-- Definitional unfolding of `mqRK3OptimalShapeIII`. -/
lemma mqRK3OptimalShapeIII_def (f ft fu ftu fuu fttt fttu ftuu fuuu u : ℝ) :
    mqRK3OptimalShapeIII f ft fu ftu fuu fttt fttu ftuu fuuu u =
      (-(1 / 3 : ℝ) * f ^ 3 * fuuu - f ^ 2 * ftuu - 4 * f * fu ^ 3 -
          f * fttu - 4 * ft * fu ^ 2 - (1 / 3 : ℝ) * fttt) /
        (u * f * fuu - 4 * u * fu ^ 2 + u * ftu + f * fu) := by rw [mqRK3OptimalShapeIII]
/-- Definitional unfolding of `imqRK3OptimalShapeI`. -/
lemma imqRK3OptimalShapeI_def (f ft fu ftu fuu u : ℝ) :
    imqRK3OptimalShapeI f ft fu ftu fuu u =
      (-(f ^ 2) * fu * fuu - f * ft * fuu + f * fu ^ 3 - f * fu * ftu + ft * fu ^ 2 - ft * ftu) /
        (u * f * fuu - u * fu ^ 2 + u * ftu - f * fu) := by rw [imqRK3OptimalShapeI]
/-- Definitional unfolding of `imqRK3OptimalShapeII`. -/
lemma imqRK3OptimalShapeII_def (f ft fu ftt ftu fuu u : ℝ) :
    imqRK3OptimalShapeII f ft fu ftt ftu fuu u =
      (-f * ft * fuu + 3 * f * fu ^ 3 + f * fu * ftu + 3 * ft * fu ^ 2 - ft * ftu + ftt * fu) /
        (u * f * fuu - 2 * u * fu ^ 2 + u * ftu - f * fu) := by rw [imqRK3OptimalShapeII]
/-- Definitional unfolding of `imqRK3OptimalShapeIII`. -/
lemma imqRK3OptimalShapeIII_def (f ft fu ftt ftu fuu u : ℝ) :
    imqRK3OptimalShapeIII f ft fu ftt ftu fuu u =
      (-f * ft * fuu - f * fu ^ 3 + f * fu * ftu - ft * fu ^ 2 - ft * ftu + ftt * fu) /
        (u * f * fuu + 2 * u * fu ^ 2 + u * ftu - f * fu) := by rw [imqRK3OptimalShapeIII]
/-- Definitional unfolding of `imqRK3OptimalShapeIV`. -/
lemma imqRK3OptimalShapeIV_def (f ft fu ftu fuu fttt fttu ftuu fuuu u : ℝ) :
    imqRK3OptimalShapeIV f ft fu ftu fuu fttt fttu ftuu fuuu u =
      ((1 / 3 : ℝ) * f ^ 3 * fuuu + f ^ 2 * ftuu + 4 * f * fu ^ 3 +
          f * fttu + 4 * ft * fu ^ 2 + (1 / 3 : ℝ) * fttt) /
        (u * f * fuu - 4 * u * fu ^ 2 + u * ftu - f * fu) := by rw [imqRK3OptimalShapeIV]

/-- Cubic ($\mathcal{O}(h^3)$) residual annihilation condition for three-stage MQ-RK3. -/
def mqRK3CubicAnnihilation
    (a₃₂ b₂ b₃ c₂ c₃ σ₂ σ₃ f ft fu ftt ftu fuu fttt fttu ftuu fuuu u : ℝ) : Prop :=
  (1 - 4 * (b₂ * c₂ ^ 3 + b₃ * c₃ ^ 3)) *
      (fttt + 3 * f * fttu + 3 * f ^ 2 * ftuu + f ^ 3 * fuuu) +
    (3 - 24 * a₃₂ * b₃ * c₂ * c₃) * (ft + f * fu) * (ftu + f * fuu) +
    (1 - 12 * a₃₂ * b₃ * c₂ ^ 2) * fu * (ftt + 2 * f * ftu + f ^ 2 * fuu) +
    fu ^ 2 * (ft + f * fu) -
    12 * (b₂ * c₂ ^ 3 * σ₂ + b₃ * c₃ ^ 3 * σ₃) * (f * fu + u * (ftu + f * fuu)) -
    12 * a₃₂ * b₃ * c₂ ^ 2 * σ₂ * u * fu ^ 2 = 0

/-- Definitional unfolding of `mqRK3CubicAnnihilation`. -/
lemma mqRK3CubicAnnihilation_def
    (a₃₂ b₂ b₃ c₂ c₃ σ₂ σ₃ f ft fu ftt ftu fuu fttt fttu ftuu fuuu u : ℝ) :
    mqRK3CubicAnnihilation a₃₂ b₂ b₃ c₂ c₃ σ₂ σ₃ f ft fu ftt ftu fuu fttt fttu ftuu fuuu u =
      ((1 - 4 * (b₂ * c₂ ^ 3 + b₃ * c₃ ^ 3)) *
          (fttt + 3 * f * fttu + 3 * f ^ 2 * ftuu + f ^ 3 * fuuu) +
        (3 - 24 * a₃₂ * b₃ * c₂ * c₃) * (ft + f * fu) * (ftu + f * fuu) +
        (1 - 12 * a₃₂ * b₃ * c₂ ^ 2) * fu * (ftt + 2 * f * ftu + f ^ 2 * fuu) +
        fu ^ 2 * (ft + f * fu) -
        12 * (b₂ * c₂ ^ 3 * σ₂ + b₃ * c₃ ^ 3 * σ₃) * (f * fu + u * (ftu + f * fuu)) -
        12 * a₃₂ * b₃ * c₂ ^ 2 * σ₂ * u * fu ^ 2 = 0) := by
  rw [mqRK3CubicAnnihilation]

/-- Cubic ($\mathcal{O}(h^3)$) residual annihilation condition for three-stage IMQ-RK3. -/
def imqRK3CubicAnnihilation
    (a₃₂ b₂ b₃ c₂ c₃ σ₂ σ₃ f ft fu ftt ftu fuu fttt fttu ftuu fuuu u : ℝ) : Prop :=
  (1 - 4 * (b₂ * c₂ ^ 3 + b₃ * c₃ ^ 3)) *
      (fttt + 3 * f * fttu + 3 * f ^ 2 * ftuu + f ^ 3 * fuuu) +
    (3 - 24 * a₃₂ * b₃ * c₂ * c₃) * (ft + f * fu) * (ftu + f * fuu) +
    (1 - 12 * a₃₂ * b₃ * c₂ ^ 2) * fu * (ftt + 2 * f * ftu + f ^ 2 * fuu) +
    fu ^ 2 * (ft + f * fu) +
    12 * (b₂ * c₂ ^ 3 * σ₂ + b₃ * c₃ ^ 3 * σ₃) * (u * (ftu + f * fuu) - f * fu) +
    12 * a₃₂ * b₃ * c₂ ^ 2 * σ₂ * u * fu ^ 2 = 0

/-- Definitional unfolding of `imqRK3CubicAnnihilation`. -/
lemma imqRK3CubicAnnihilation_def
    (a₃₂ b₂ b₃ c₂ c₃ σ₂ σ₃ f ft fu ftt ftu fuu fttt fttu ftuu fuuu u : ℝ) :
    imqRK3CubicAnnihilation a₃₂ b₂ b₃ c₂ c₃ σ₂ σ₃ f ft fu ftt ftu fuu fttt fttu ftuu fuuu u =
      ((1 - 4 * (b₂ * c₂ ^ 3 + b₃ * c₃ ^ 3)) *
          (fttt + 3 * f * fttu + 3 * f ^ 2 * ftuu + f ^ 3 * fuuu) +
        (3 - 24 * a₃₂ * b₃ * c₂ * c₃) * (ft + f * fu) * (ftu + f * fuu) +
        (1 - 12 * a₃₂ * b₃ * c₂ ^ 2) * fu * (ftt + 2 * f * ftu + f ^ 2 * fuu) +
        fu ^ 2 * (ft + f * fu) +
        12 * (b₂ * c₂ ^ 3 * σ₂ + b₃ * c₃ ^ 3 * σ₃) * (u * (ftu + f * fuu) - f * fu) +
        12 * a₃₂ * b₃ * c₂ ^ 2 * σ₂ * u * fu ^ 2 = 0) := by
  rw [imqRK3CubicAnnihilation]

private lemma mqRK3Cubic_of_rat (a₃₂ b₂ b₃ c₂ c₃ : ℝ)
    {d n r f ft fu ftt ftu fuu fttt fttu ftuu fuuu u : ℝ} (hden : d ≠ 0)
    (h : 12 * (b₂ * c₂ ^ 3 + b₃ * c₃ ^ 3 * r) * (f * fu + u * (ftu + f * fuu)) * n +
      12 * a₃₂ * b₃ * c₂ ^ 2 * u * fu ^ 2 * n =
      ((1 - 4 * (b₂ * c₂ ^ 3 + b₃ * c₃ ^ 3)) *
          (fttt + 3 * f * fttu + 3 * f ^ 2 * ftuu + f ^ 3 * fuuu) +
        (3 - 24 * a₃₂ * b₃ * c₂ * c₃) * (ft + f * fu) * (ftu + f * fuu) +
        (1 - 12 * a₃₂ * b₃ * c₂ ^ 2) * fu * (ftt + 2 * f * ftu + f ^ 2 * fuu) +
        fu ^ 2 * (ft + f * fu)) * d) :
    mqRK3CubicAnnihilation a₃₂ b₂ b₃ c₂ c₃ (n / d) (r * (n / d))
      f ft fu ftt ftu fuu fttt fttu ftuu fuuu u := by
  rw [mqRK3CubicAnnihilation_def]; apply mul_left_cancel₀ hden; rw [mul_zero]
  have h1 : d * (12 * (b₂ * c₂ ^ 3 * (n / d) + b₃ * c₃ ^ 3 * (r * (n / d))) *
      (f * fu + u * (ftu + f * fuu))) =
      12 * (b₂ * c₂ ^ 3 + b₃ * c₃ ^ 3 * r) * (f * fu + u * (ftu + f * fuu)) * n := by field_simp
  have h2 : d * (12 * a₃₂ * b₃ * c₂ ^ 2 * (n / d) * u * fu ^ 2) =
      12 * a₃₂ * b₃ * c₂ ^ 2 * u * fu ^ 2 * n := by field_simp
  rw [mul_sub, mul_sub, h1, h2]; linarith

private lemma imqRK3Cubic_of_rat (a₃₂ b₂ b₃ c₂ c₃ : ℝ)
    {d n r f ft fu ftt ftu fuu fttt fttu ftuu fuuu u : ℝ} (hden : d ≠ 0)
    (h : 12 * (b₂ * c₂ ^ 3 + b₃ * c₃ ^ 3 * r) * (u * (ftu + f * fuu) - f * fu) * n +
      12 * a₃₂ * b₃ * c₂ ^ 2 * u * fu ^ 2 * n +
      ((1 - 4 * (b₂ * c₂ ^ 3 + b₃ * c₃ ^ 3)) *
          (fttt + 3 * f * fttu + 3 * f ^ 2 * ftuu + f ^ 3 * fuuu) +
        (3 - 24 * a₃₂ * b₃ * c₂ * c₃) * (ft + f * fu) * (ftu + f * fuu) +
        (1 - 12 * a₃₂ * b₃ * c₂ ^ 2) * fu * (ftt + 2 * f * ftu + f ^ 2 * fuu) +
        fu ^ 2 * (ft + f * fu)) * d = 0) :
    imqRK3CubicAnnihilation a₃₂ b₂ b₃ c₂ c₃ (n / d) (r * (n / d))
      f ft fu ftt ftu fuu fttt fttu ftuu fuuu u := by
  rw [imqRK3CubicAnnihilation_def]; apply mul_left_cancel₀ hden; rw [mul_zero]
  have h1 : d * (12 * (b₂ * c₂ ^ 3 * (n / d) + b₃ * c₃ ^ 3 * (r * (n / d))) *
      (u * (ftu + f * fuu) - f * fu)) =
      12 * (b₂ * c₂ ^ 3 + b₃ * c₃ ^ 3 * r) * (u * (ftu + f * fuu) - f * fu) * n := by field_simp
  have h2 : d * (12 * a₃₂ * b₃ * c₂ ^ 2 * (n / d) * u * fu ^ 2) =
      12 * a₃₂ * b₃ * c₂ ^ 2 * u * fu ^ 2 * n := by field_simp
  rw [mul_add, mul_add, h1, h2]; linarith

/-- MQ-RK3 Case I parameters annihilate the cubic local truncation term. -/
theorem mqRK3CubicAnnihilation_caseI (f ft fu ftt ftu fuu fttt fttu ftuu fuuu u : ℝ)
    (hden : u * f * fuu - 2 * u * fu ^ 2 + u * ftu + f * fu ≠ 0) :
    let σ₂ := mqRK3OptimalShapeI f ft fu ftt ftu fuu u
    mqRK3CubicAnnihilation (5 / 4) (1 / 2) (2 / 5) (1 / 3) (5 / 6) σ₂ (-(1 / 5) * σ₂)
      f ft fu ftt ftu fuu fttt fttu ftuu fuuu u := by
  dsimp only; rw [mqRK3OptimalShapeI_def]; exact mqRK3Cubic_of_rat _ _ _ _ _ hden (by ring)

/-- MQ-RK3 Case II parameters annihilate the cubic local truncation term. -/
theorem mqRK3CubicAnnihilation_caseII (f ft fu ftt ftu fuu fttt fttu ftuu fuuu u : ℝ)
    (hden : u * f * fuu + 2 * u * fu ^ 2 + u * ftu + f * fu ≠ 0) :
    let σ₂ := mqRK3OptimalShapeII f ft fu ftt ftu fuu u
    mqRK3CubicAnnihilation (1 / 4) (1 / 6) (2 / 3) 1 (1 / 2) σ₂ (-σ₂)
      f ft fu ftt ftu fuu fttt fttu ftuu fuuu u := by
  dsimp only; rw [mqRK3OptimalShapeII_def, neg_eq_neg_one_mul]
  exact mqRK3Cubic_of_rat _ _ _ _ _ hden (by ring)

/-- MQ-RK3 Case III parameters annihilate the cubic local truncation term. -/
theorem mqRK3CubicAnnihilation_caseIII (f ft fu ftt ftu fuu fttt fttu ftuu fuuu u : ℝ)
    (hden : u * f * fuu - 4 * u * fu ^ 2 + u * ftu + f * fu ≠ 0) :
    let σ₂ := mqRK3OptimalShapeIII f ft fu ftu fuu fttt fttu ftuu fuuu u
    mqRK3CubicAnnihilation (3 / 4) (1 / 3) (4 / 9) (1 / 2) (3 / 4) σ₂ (-(1 / 3) * σ₂)
      f ft fu ftt ftu fuu fttt fttu ftuu fuuu u := by
  dsimp only; rw [mqRK3OptimalShapeIII_def]; exact mqRK3Cubic_of_rat _ _ _ _ _ hden (by ring)

/-- IMQ-RK3 Case I (Kutta tableau) parameters annihilate the cubic local truncation term. -/
theorem imqRK3CubicAnnihilation_caseI (f ft fu ftt ftu fuu fttt fttu ftuu fuuu u : ℝ)
    (hden : u * f * fuu - u * fu ^ 2 + u * ftu - f * fu ≠ 0) :
    let σ₂ := imqRK3OptimalShapeI f ft fu ftu fuu u
    imqRK3CubicAnnihilation 2 (2 / 3) (1 / 6) (1 / 2) 1 σ₂ (-σ₂)
      f ft fu ftt ftu fuu fttt fttu ftuu fuuu u := by
  dsimp only
  rw [imqRK3OptimalShapeI_def]
  simpa only [neg_one_mul] using imqRK3Cubic_of_rat 2 (2 / 3) (1 / 6) (1 / 2) 1 (r := -1)
    (f := f) (ft := ft) (fu := fu) (ftt := ftt) (ftu := ftu) (fuu := fuu)
    (fttt := fttt) (fttu := fttu) (ftuu := ftuu) (fuuu := fuuu) (u := u) hden (by ring)

/-- IMQ-RK3 Case II parameters annihilate the cubic local truncation term. -/
theorem imqRK3CubicAnnihilation_caseII (f ft fu ftt ftu fuu fttt fttu ftuu fuuu u : ℝ)
    (hden : u * f * fuu - 2 * u * fu ^ 2 + u * ftu - f * fu ≠ 0) :
    let σ₂ := imqRK3OptimalShapeII f ft fu ftt ftu fuu u
    imqRK3CubicAnnihilation (5 / 4) (1 / 2) (2 / 5) (1 / 3) (5 / 6) σ₂ (-(1 / 5) * σ₂)
      f ft fu ftt ftu fuu fttt fttu ftuu fuuu u := by
  dsimp only; rw [imqRK3OptimalShapeII_def]; exact imqRK3Cubic_of_rat _ _ _ _ _ hden (by ring)

/-- IMQ-RK3 Case III parameters annihilate the cubic local truncation term. -/
theorem imqRK3CubicAnnihilation_caseIII (f ft fu ftt ftu fuu fttt fttu ftuu fuuu u : ℝ)
    (hden : u * f * fuu + 2 * u * fu ^ 2 + u * ftu - f * fu ≠ 0) :
    let σ₂ := imqRK3OptimalShapeIII f ft fu ftt ftu fuu u
    imqRK3CubicAnnihilation (1 / 4) (1 / 6) (2 / 3) 1 (1 / 2) σ₂ (-σ₂)
      f ft fu ftt ftu fuu fttt fttu ftuu fuuu u := by
  dsimp only
  rw [imqRK3OptimalShapeIII_def]
  simpa only [neg_one_mul] using imqRK3Cubic_of_rat (1 / 4) (1 / 6) (2 / 3) 1 (1 / 2) (r := -1)
    (f := f) (ft := ft) (fu := fu) (ftt := ftt) (ftu := ftu) (fuu := fuu)
    (fttt := fttt) (fttu := fttu) (ftuu := ftuu) (fuuu := fuuu) (u := u) hden (by ring)

/-- IMQ-RK3 Case IV (Ralston tableau) parameters annihilate the cubic local truncation term. -/
theorem imqRK3CubicAnnihilation_caseIV (f ft fu ftt ftu fuu fttt fttu ftuu fuuu u : ℝ)
    (hden : u * f * fuu - 4 * u * fu ^ 2 + u * ftu - f * fu ≠ 0) :
    let σ₂ := imqRK3OptimalShapeIV f ft fu ftu fuu fttt fttu ftuu fuuu u
    imqRK3CubicAnnihilation (3 / 4) (1 / 3) (4 / 9) (1 / 2) (3 / 4) σ₂ (-(1 / 3) * σ₂)
      f ft fu ftt ftu fuu fttt fttu ftuu fuuu u := by
  dsimp only; rw [imqRK3OptimalShapeIV_def]; exact imqRK3Cubic_of_rat _ _ _ _ _ hden (by ring)

end Section3Algebra

end Papers.arxiv_2507_14474
