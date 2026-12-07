module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anilkumar Parsi, Marcell Bartos, Amber
   Srivastava, Sebastien Gros, Roy S. Smith, "Once upon a time step: A closed-loop approach to
   robust MPC design", arXiv:2303.11021 (v1), https://arxiv.org/abs/2303.11021v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11021.Defs

/-!
# Section 6 Illustrative Example: Two-Mass Spring-Damper System

Formalization of the discrete-time two-mass spring-damper LFT system from Section 6
(`eq:MSD_Dyn`, `CLR_main.tex`, lines 1064–1105) of *Once upon a time step: A closed-loop approach
to robust MPC design* (`arXiv:2303.11021v1`, `CLR_main.tex`).

## Main declarations

- `Papers.arxiv_2303_11021.msdPlant`: `UncertainLFTPlant 4 2 2 2 4 4 12` representing the
  two-mass spring-damper system ($m_1 = m_2 = 0.2\,\mathrm{kg}$, $k_{12} = 0.5$, $c_{12} = 0.5$,
  $T_s = 0.1\,\mathrm{s}$, $w_b = 0.2$, $k_u = 0.04 k_{12}$, $c_u = 0.02 c_{12}$).
- `Papers.arxiv_2303_11021.msdInitialState`: initial state $x_0 = [1.9, 0.5, -1.7, 1.7]^\top$.
- `Papers.arxiv_2303_11021.mem_msdPlant_uncertaintySet_iff`,
  `Papers.arxiv_2303_11021.mem_msdPlant_disturbanceSet_iff`,
  `Papers.arxiv_2303_11021.mem_msdPlant_constraintSet_iff`: exact polytopic characterizations of
  $\mathcal{P} = \mathrm{co}\{\mathrm{diag}(\pm 1, \pm 1)\}$, $\mathcal{W} = [-1, 1]^2$, and
  $\mathcal{C} = [-2, 2]^4 \times [-2, 2]^2$.
- `Papers.arxiv_2303_11021.msdPlant_step_eq_perturbed_spring_damper`: equivalence with the
  perturbed forward-Euler two-mass spring-damper equations ($\pm 4\%$ spring stiffness and
  $\pm 2\%$ damping coefficient uncertainty).

## Source note

In `CLR_main.tex` line 1091 (`\eqref{eq:MSD_Dyn}`), $D_x$ is printed as a $2 \times 2$ matrix
$\left[\begin{smallmatrix}-1 & 0 \\ 0 & 1\end{smallmatrix}\right]$ whereas $q_k = D_x x_k$ with
$x_k \in \mathbb{R}^4$ and $p_k, q_k \in \mathbb{R}^2$ requires $D_x \in \mathbb{R}^{2 \times 4}$.
Here `msdPlant` uses the $2 \times 4$ relative-coordinate matrix
$\left[\begin{smallmatrix}-1 & 0 & 1 & 0 \\ 0 & -1 & 0 & 1\end{smallmatrix}\right]$, which
matches the physical spring-damper coupling in $A$ and $B_p$.
-/

@[expose] public section

open Matrix Set
open scoped BigOperators

namespace Papers.arxiv_2303_11021

section MassSpringDamper

/-- Two-mass spring-damper plant (`eq:MSD_Dyn`, `CLR_main.tex`, lines 1068–1098) with state
$[p_1, v_1, p_2, v_2]^\top \in \mathbb{R}^4$, force inputs $u \in \mathbb{R}^2$, normalized
disturbances $w \in [-1, 1]^2$, and $4$-vertex diagonal uncertainty set
$\mathrm{co}\{\mathrm{diag}(\pm 1, \pm 1)\}$. -/
noncomputable def msdPlant : UncertainLFTPlant 4 2 2 2 4 4 12 where
  A := Matrix.of fun r c ↦ match r.1, c.1 with
    | 0, 0 => 1 | 0, 1 => 1 / 10 | 0, _ => 0
    | 1, 0 => -(1 / 4) | 1, 1 => 3 / 4 | 1, 2 => 1 / 4 | 1, _ => 1 / 4
    | 2, 2 => 1 | 2, 3 => 1 / 10 | 2, _ => 0
    | _, 0 => 1 / 4 | _, 1 => 1 / 4 | _, 2 => -(1 / 4) | _, _ => 3 / 4
  B := Matrix.of fun r c ↦ match r.1, c.1 with
    | 1, 0 => 1 / 2 | 3, 1 => 1 / 2 | _, _ => 0
  Bp := Matrix.of fun r c ↦ match r.1, c.1 with
    | 1, 0 => 1 / 100 | 1, 1 => 1 / 200
    | 3, 0 => -(1 / 100) | 3, 1 => -(1 / 200)
    | _, _ => 0
  Bw := Matrix.of fun r c ↦ match r.1, c.1 with
    | 1, 0 => 1 / 10 | 3, 1 => 1 / 10 | _, _ => 0
  Dx := Matrix.of fun r c ↦ match r.1, c.1 with
    | 0, 0 => -1 | 0, 2 => 1 | 1, 1 => -1 | 1, 3 => 1 | _, _ => 0
  Du := 0
  Dw := 0
  ΔVert := fun j ↦ Matrix.diagonal fun i ↦ match j.1, i.1 with
    | 0, 0 => -1 | 0, _ => -1
    | 1, 0 => -1 | 1, _ => 1
    | 2, 0 => 1 | 2, _ => -1
    | _, 0 => 1 | _, _ => 1
  Hw := Matrix.of fun r c ↦ match r.1, c.1 with
    | 0, 0 => 1 | 1, 0 => -1 | 2, 1 => 1 | 3, 1 => -1 | _, _ => 0
  hw := fun _ ↦ 1
  F := Matrix.of fun r c ↦
    if r.1 < 4 then (if r.1 = c.1 then 1 else 0)
    else if r.1 < 8 then (if r.1 = c.1 + 4 then -1 else 0)
    else 0
  G := Matrix.of fun r c ↦
    if r.1 = c.1 + 8 then 1
    else if r.1 = c.1 + 10 then -1
    else 0
  b := fun _ ↦ 2

/-- Definitional equality for `msdPlant`. -/
lemma msdPlant_def : msdPlant =
    ({ A := Matrix.of fun r c ↦ match r.1, c.1 with
        | 0, 0 => 1 | 0, 1 => 1 / 10 | 0, _ => 0
        | 1, 0 => -(1 / 4) | 1, 1 => 3 / 4 | 1, 2 => 1 / 4 | 1, _ => 1 / 4
        | 2, 2 => 1 | 2, 3 => 1 / 10 | 2, _ => 0
        | _, 0 => 1 / 4 | _, 1 => 1 / 4 | _, 2 => -(1 / 4) | _, _ => 3 / 4
       B := Matrix.of fun r c ↦ match r.1, c.1 with
        | 1, 0 => 1 / 2 | 3, 1 => 1 / 2 | _, _ => 0
       Bp := Matrix.of fun r c ↦ match r.1, c.1 with
        | 1, 0 => 1 / 100 | 1, 1 => 1 / 200
        | 3, 0 => -(1 / 100) | 3, 1 => -(1 / 200)
        | _, _ => 0
       Bw := Matrix.of fun r c ↦ match r.1, c.1 with
        | 1, 0 => 1 / 10 | 3, 1 => 1 / 10 | _, _ => 0
       Dx := Matrix.of fun r c ↦ match r.1, c.1 with
        | 0, 0 => -1 | 0, 2 => 1 | 1, 1 => -1 | 1, 3 => 1 | _, _ => 0
       Du := 0
       Dw := 0
       ΔVert := fun j ↦ Matrix.diagonal fun i ↦ match j.1, i.1 with
        | 0, 0 => -1 | 0, _ => -1
        | 1, 0 => -1 | 1, _ => 1
        | 2, 0 => 1 | 2, _ => -1
        | _, 0 => 1 | _, _ => 1
       Hw := Matrix.of fun r c ↦ match r.1, c.1 with
        | 0, 0 => 1 | 1, 0 => -1 | 2, 1 => 1 | 3, 1 => -1 | _, _ => 0
       hw := fun _ ↦ 1
       F := Matrix.of fun r c ↦
        if r.1 < 4 then (if r.1 = c.1 then 1 else 0)
        else if r.1 < 8 then (if r.1 = c.1 + 4 then -1 else 0)
        else 0
       G := Matrix.of fun r c ↦
        if r.1 = c.1 + 8 then 1
        else if r.1 = c.1 + 10 then -1
        else 0
       b := fun _ ↦ 2 } : UncertainLFTPlant 4 2 2 2 4 4 12) := rfl

/-- Initial state $x_0 = [1.9, 0.5, -1.7, 1.7]^\top$ used in the Section 6 simulation
(`CLR_main.tex`, line 1102). -/
noncomputable def msdInitialState : Fin 4 → ℝ := fun i ↦ match i.1 with
  | 0 => 19 / 10
  | 1 => 1 / 2
  | 2 => -(17 / 10)
  | _ => 17 / 10

/-- Definitional equality for `msdInitialState`. -/
lemma msdInitialState_def : msdInitialState = fun i : Fin 4 ↦ match i.1 with
    | 0 => (19 / 10 : ℝ) | 1 => 1 / 2 | 2 => -(17 / 10) | _ => 17 / 10 := rfl

/-- Coordinatewise evaluation of `msdInitialState`. -/
@[simp, grind =] lemma msdInitialState_apply (i : Fin 4) : msdInitialState i = match i.1 with
    | 0 => (19 / 10 : ℝ) | 1 => 1 / 2 | 2 => -(17 / 10) | _ => 17 / 10 := rfl

/-- The uncertainty input matrix `msdPlant.Bp` is nonzero. -/
theorem msdPlant_Bp_ne_zero : msdPlant.Bp ≠ 0 := by
  intro h
  have h10 := congrFun (congrFun h 1) 0
  norm_num [msdPlant_def] at h10

/-- The four uncertainty vertices `msdPlant.ΔVert j` are pairwise distinct. -/
theorem msdPlant_ΔVert_injective : Function.Injective msdPlant.ΔVert := by
  intro i j h
  have h0 : ∀ k : Fin 4, msdPlant.ΔVert k 0 0 = if k.1 < 2 then -1 else 1 := fun k ↦ by
    fin_cases k <;> norm_num [msdPlant_def]
  have h1 : ∀ k : Fin 4, msdPlant.ΔVert k 1 1 = if k.1 % 2 = 0 then -1 else 1 := fun k ↦ by
    fin_cases k <;> norm_num [msdPlant_def]
  have h00 := (h0 i).symm.trans ((congrFun (congrFun h 0) 0).trans (h0 j))
  have h11 := (h1 i).symm.trans ((congrFun (congrFun h 1) 1).trans (h1 j))
  have hi0 : i.1 < 2 ↔ j.1 < 2 := by
    split_ifs at h00 <;> first | tauto | linarith
  have hi1 : i.1 % 2 = 0 ↔ j.1 % 2 = 0 := by
    split_ifs at h11 <;> first | tauto | linarith
  exact Fin.ext (by omega)

/-- Characterization of `msdPlant.uncertaintySet` as diagonal $2 \times 2$ matrices with
entries in $[-1, 1]$. -/
theorem mem_msdPlant_uncertaintySet_iff {Δ : Matrix (Fin 2) (Fin 2) ℝ} :
    Δ ∈ msdPlant.uncertaintySet ↔ ∃ δ_k δ_c : ℝ, |δ_k| ≤ 1 ∧ |δ_c| ≤ 1 ∧
      Δ = Matrix.diagonal fun i ↦ if i.1 = 0 then δ_k else δ_c := by
  constructor
  · intro hΔ
    let S : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
      {M | ∃ δ_k δ_c : ℝ, |δ_k| ≤ 1 ∧ |δ_c| ≤ 1 ∧
        M = Matrix.diagonal fun i ↦ if i.1 = 0 then δ_k else δ_c}
    have hS_conv : Convex ℝ S := by
      rintro M₁ ⟨dk₁, dc₁, hdk₁, hdc₁, rfl⟩ M₂ ⟨dk₂, dc₂, hdk₂, hdc₂, rfl⟩ a b ha hb hab
      refine ⟨a * dk₁ + b * dk₂, a * dc₁ + b * dc₂, ?_, ?_, ?_⟩
      · rw [abs_le] at hdk₁ hdk₂ ⊢; constructor <;> nlinarith
      · rw [abs_le] at hdc₁ hdc₂ ⊢; constructor <;> nlinarith
      · ext i j; fin_cases i <;> fin_cases j <;> simp
    have hS_range : Set.range msdPlant.ΔVert ⊆ S := by
      rintro _ ⟨j, rfl⟩
      fin_cases j
      · exact ⟨-1, -1, by norm_num, by norm_num, by ext i k; fin_cases i <;> fin_cases k <;>
          simp [msdPlant_def]⟩
      · exact ⟨-1, 1, by norm_num, by norm_num, by ext i k; fin_cases i <;> fin_cases k <;>
          simp [msdPlant_def]⟩
      · exact ⟨1, -1, by norm_num, by norm_num, by ext i k; fin_cases i <;> fin_cases k <;>
          simp [msdPlant_def]⟩
      · exact ⟨1, 1, by norm_num, by norm_num, by ext i k; fin_cases i <;> fin_cases k <;>
          simp [msdPlant_def]⟩
    exact convexHull_min hS_range hS_conv hΔ
  · rintro ⟨δ_k, δ_c, hdk, hdc, rfl⟩
    let α : ℝ := (1 + δ_k) / 2
    let β : ℝ := (1 + δ_c) / 2
    rw [abs_le] at hdk hdc
    have hα0 : 0 ≤ α := by dsimp [α]; linarith
    have hα1 : 0 ≤ 1 - α := by dsimp [α]; linarith
    have hβ0 : 0 ≤ β := by dsimp [β]; linarith
    have hβ1 : 0 ≤ 1 - β := by dsimp [β]; linarith
    let τ : Fin 4 → ℝ := fun j ↦ match j.1 with
      | 0 => (1 - α) * (1 - β)
      | 1 => (1 - α) * β
      | 2 => α * (1 - β)
      | _ => α * β
    have hτ_nn : ∀ j : Fin 4, 0 ≤ τ j := fun j ↦ by
      fin_cases j <;> exact mul_nonneg (by assumption) (by assumption)
    have hτ_sum : ∑ j : Fin 4, τ j = 1 := by
      rw [Fin.sum_univ_four]
      simp [τ]; ring
    have hcombo : ∑ j : Fin 4, τ j • msdPlant.ΔVert j =
        Matrix.diagonal fun i ↦ if i.1 = 0 then δ_k else δ_c := by
      ext r c
      rw [Matrix.sum_apply, Fin.sum_univ_four]
      fin_cases r <;> fin_cases c <;> simp [msdPlant_def, τ, α, β] <;> ring
    rw [← hcombo]
    exact msdPlant.convex_uncertaintySet.sum_mem (fun j _ ↦ hτ_nn j) hτ_sum
      fun j _ ↦ msdPlant.vertex_mem_uncertaintySet j

/-- Characterization of `msdPlant.disturbanceSet` as $[-1, 1]^2$. -/
theorem mem_msdPlant_disturbanceSet_iff {w : Fin 2 → ℝ} :
    w ∈ msdPlant.disturbanceSet ↔ ∀ j : Fin 2, |w j| ≤ 1 := by
  rw [msdPlant.mem_disturbanceSet_iff, Pi.le_def]
  constructor
  · intro h j
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    norm_num [msdPlant_def, mulVec, dotProduct, Fin.sum_univ_two] at h0 h1 h2 h3
    have hw0 : |w 0| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hw1 : |w 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    fin_cases j
    · exact hw0
    · exact hw1
  · intro h i
    have hw0 := abs_le.mp (h 0); have hw1 := abs_le.mp (h 1)
    fin_cases i <;> norm_num [msdPlant_def, mulVec, dotProduct, Fin.sum_univ_two] <;> linarith

/-- `msdPlant.disturbanceSet` is compact. -/
theorem isCompact_msdPlant_disturbanceSet : IsCompact msdPlant.disturbanceSet := by
  refine (isCompact_closedBall (0 : Fin 2 → ℝ) 1).of_isClosed_subset
    msdPlant.isClosed_disturbanceSet fun w hw ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  rw [Real.norm_eq_abs]
  exact mem_msdPlant_disturbanceSet_iff.mp hw j

/-- The origin belongs to `msdPlant.disturbanceSet`. -/
theorem zero_mem_msdPlant_disturbanceSet : (0 : Fin 2 → ℝ) ∈ msdPlant.disturbanceSet :=
  mem_msdPlant_disturbanceSet_iff.mpr fun _ ↦ by simp

/-- Characterization of `msdPlant.constraintSet` as $[-2, 2]^4 \times [-2, 2]^2$. -/
theorem mem_msdPlant_constraintSet_iff {p : (Fin 4 → ℝ) × (Fin 2 → ℝ)} :
    p ∈ msdPlant.constraintSet ↔ (∀ i : Fin 4, |p.1 i| ≤ 2) ∧ (∀ j : Fin 2, |p.2 j| ≤ 2) := by
  rw [msdPlant.mem_constraintSet_iff, Pi.le_def]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
    have h8 := h 8; have h9 := h 9; have h10 := h 10; have h11 := h 11
    simp only [Pi.add_apply, mulVec, dotProduct, msdPlant_def, Matrix.of_apply,
      Fin.sum_univ_four, Fin.sum_univ_two] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    norm_num at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    refine ⟨fun i ↦ abs_le.mpr ⟨?_, ?_⟩, fun j ↦ abs_le.mpr ⟨?_, ?_⟩⟩
    · fin_cases i <;> dsimp <;> linarith
    · fin_cases i <;> dsimp <;> linarith
    · fin_cases j <;> dsimp <;> linarith
    · fin_cases j <;> dsimp <;> linarith
  · rintro ⟨hx, hu⟩ r
    have hx0 := abs_le.mp (hx 0); have hx1 := abs_le.mp (hx 1)
    have hx2 := abs_le.mp (hx 2); have hx3 := abs_le.mp (hx 3)
    have hu0 := abs_le.mp (hu 0); have hu1 := abs_le.mp (hu 1)
    fin_cases r <;> norm_num [msdPlant_def, mulVec, dotProduct, Fin.sum_univ_four,
      Fin.sum_univ_two] <;> linarith

/-- `msdPlant.constraintSet` is compact. -/
theorem isCompact_msdPlant_constraintSet : IsCompact msdPlant.constraintSet := by
  refine (isCompact_closedBall ((0 : Fin 4 → ℝ), (0 : Fin 2 → ℝ)) 2).of_isClosed_subset
    msdPlant.isClosed_constraintSet fun ⟨x, u⟩ hxu ↦ ?_
  obtain ⟨hx, hu⟩ := mem_msdPlant_constraintSet_iff.mp hxu
  rw [Metric.mem_closedBall, Prod.dist_eq, dist_zero_right, dist_zero_right]
  refine max_le ?_ ?_ <;> rw [pi_norm_le_iff_of_nonneg (by norm_num)]
  · intro i; simpa [Real.norm_eq_abs] using hx i
  · intro j; simpa [Real.norm_eq_abs] using hu j

/-- The origin belongs to `msdPlant.constraintSet`. -/
theorem zero_mem_msdPlant_constraintSet :
    ((0 : Fin 4 → ℝ), (0 : Fin 2 → ℝ)) ∈ msdPlant.constraintSet :=
  mem_msdPlant_constraintSet_iff.mpr ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩

/-- The Section 6 initial state `msdInitialState` paired with zero input belongs to
`msdPlant.constraintSet`. -/
theorem msdInitialState_mem_constraintSet :
    (msdInitialState, (0 : Fin 2 → ℝ)) ∈ msdPlant.constraintSet := by
  rw [mem_msdPlant_constraintSet_iff]
  refine ⟨fun i ↦ ?_, fun _ ↦ by norm_num⟩
  fin_cases i <;> simp [msdInitialState_def] <;> norm_num

/-- Physical discrete-time equivalence: evaluating `msdPlant.step x u w Δ` at a diagonal
uncertainty matrix `Δ = Matrix.diagonal (fun i ↦ if i.1 = 0 then δ_k else δ_c)` agrees
coordinatewise with the forward-Euler discretization ($T_s = 0.1$) of the two-mass
spring-damper ($m_1 = m_2 = 0.2$) with perturbed spring stiffness $k_{12} + k_u \delta_k$
($k_{12} = 0.5$, $k_u = 0.04 k_{12}$), perturbed damping $c_{12} + c_u \delta_c$ ($c_{12} = 0.5$,
$c_u = 0.02 c_{12}$), control forces $u$, and velocity disturbances scaled by $w_b = 0.2$. -/
theorem msdPlant_step_eq_perturbed_spring_damper (x : Fin 4 → ℝ) (u w : Fin 2 → ℝ)
    (δ_k δ_c : ℝ) :
    let Δ := Matrix.diagonal fun i : Fin 2 ↦ if i.1 = 0 then δ_k else δ_c
    let m₁ : ℝ := 1 / 5
    let m₂ : ℝ := 1 / 5
    let T_s : ℝ := 1 / 10
    let w_b : ℝ := 1 / 5
    let k_eff : ℝ := 1 / 2 + (1 / 50 : ℝ) * δ_k
    let c_eff : ℝ := 1 / 2 + (1 / 100 : ℝ) * δ_c
    let next := msdPlant.step x u w Δ
    next 0 = x 0 + T_s * x 1 ∧
      next 1 = x 1 + (T_s / m₁) * (k_eff * (x 2 - x 0) + c_eff * (x 3 - x 1) + u 0 + w_b * w 0) ∧
      next 2 = x 2 + T_s * x 3 ∧
      next 3 = x 3 + (T_s / m₂) *
        (-k_eff * (x 2 - x 0) - c_eff * (x 3 - x 1) + u 1 + w_b * w 1) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [UncertainLFTPlant.step_apply, UncertainLFTPlant.outputChan_apply, msdPlant_def,
      Pi.add_apply, mulVec, dotProduct, Matrix.of_apply, Matrix.diagonal_apply, Matrix.zero_apply,
      Fin.sum_univ_four, Fin.sum_univ_two, Fin.isValue]
    norm_num
  · simp only [UncertainLFTPlant.step_apply, UncertainLFTPlant.outputChan_apply, msdPlant_def,
      Pi.add_apply, mulVec, dotProduct, Matrix.of_apply, Matrix.diagonal_apply, Matrix.zero_apply,
      Fin.sum_univ_four, Fin.sum_univ_two, Fin.isValue]
    norm_num
    ring
  · simp only [UncertainLFTPlant.step_apply, UncertainLFTPlant.outputChan_apply, msdPlant_def,
      Pi.add_apply, mulVec, dotProduct, Matrix.of_apply, Matrix.diagonal_apply, Matrix.zero_apply,
      Fin.sum_univ_four, Fin.sum_univ_two, Fin.isValue]
    norm_num
  · simp only [UncertainLFTPlant.step_apply, UncertainLFTPlant.outputChan_apply, msdPlant_def,
      Pi.add_apply, mulVec, dotProduct, Matrix.of_apply, Matrix.diagonal_apply, Matrix.zero_apply,
      Fin.sum_univ_four, Fin.sum_univ_two, Fin.isValue]
    norm_num
    ring

end MassSpringDamper

end Papers.arxiv_2303_11021
