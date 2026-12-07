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

public import Papers.arxiv_2303_11021.FeedbackSRF
public import PaperLib.Optimization.NonlinearProgramming.ParametricQuadratic.CriticalRegion

/-!
# Offline Optimization Design and Online Multiparametric Quadratic Program

Formalization of Sections 5.2–5.3 (`eq:OfflineOpt`, fixed-`t` convexity of the offline design
constraints, and the online mpQP reformulation of `eq:OnlOptProb_reg`) from *Once upon a time step:
A closed-loop approach to robust MPC design* (`arXiv:2303.11021v1`,
`CLR_main.tex`):

- **Offline optimization (`l1BallVertices`, `IsOfflineOptFeasible`, `offlineOptObj`)**: $l_1$-ball
  vertex parameterization, general offline `\eqref{eq:OfflineOpt_gen}` SRF and closed-loop
  constraint satisfaction guarantees (`isStronglyRecursivelyFeasible_of_lambdaRefo`,
  `srf_and_constraintSatisfaction_of_lambdaRefo`,
  `isStronglyRecursivelyFeasible_of_isOfflineOptFeasible`), proof
  (`zero_mem_interior_polytopeP0x_of_isOfflineOptFeasible`) that offline feasibility forces
  `0 ∈ interior (polytopeP0x ...)` when `0 < n_x` (and
  `zero_mem_interior_polytopeP0x_of_zero_dim` when `n_x = 0`), and convexity of both the feasible
  set (`convex_offlineOpt_fixed_t`) and objective (`convexOn_offlineOptObj_fixed_t`) when the
  tightenings `t` are fixed.
- **Online mpQP matrices & value function (`mpqpP`, `mpqpF`, `mpqpY`, `mpqpG`, `mpqpW`, `mpqpS`,
  `mpcOptInputSeq`, `mpcPolicy`, `mpcValueFun`)**: exact identification with
  `Optimization.mpqpVal` and `Optimization.mpqpOptSol`, feasibility equivalence, piecewise
  quadraticity (`isPiecewiseQuadraticOn_mpcValueFun`), and continuity (`continuousOn_mpcValueFun`).
-/

@[expose] public section

open Matrix Set PaperLib
open scoped BigOperators

namespace Papers.arxiv_2303_11021

section OfflineDesign

variable {n_x n_u n_p n_w n_Δ n_Hw n_c n_Y : ℕ}
  (sys : UncertainLFTPlant n_x n_u n_p n_w n_Δ n_Hw n_c)

/-- Signed standard basis vertices $\{x^i\}_{i=1}^{2 n_x}$ of the unit-$l_1$ ball in
$\mathbb{R}^{n_x}$, indexed by `Fin n_x ⊕ Fin n_x`. -/
def l1BallVertices (n_x : ℕ) (i : Fin n_x ⊕ Fin n_x) : Fin n_x → ℝ := fun a ↦
  match i with
  | Sum.inl k => if a = k then 1 else 0
  | Sum.inr k => if a = k then -1 else 0

/-- Definitional equality for `l1BallVertices`. -/
lemma l1BallVertices_def (n_x : ℕ) (i : Fin n_x ⊕ Fin n_x) : l1BallVertices n_x i = fun a ↦
    match i with | Sum.inl k => if a = k then 1 else 0 | Sum.inr k => if a = k then -1 else 0 :=
  rfl

/-- Evaluation of `l1BallVertices` on positive axis directions. -/
@[simp, grind =] lemma l1BallVertices_inl (n_x : ℕ) (k a : Fin n_x) :
    l1BallVertices n_x (Sum.inl k) a = if a = k then 1 else 0 := rfl

/-- Evaluation of `l1BallVertices` on negative axis directions. -/
@[simp, grind =] lemma l1BallVertices_inr (n_x : ℕ) (k a : Fin n_x) :
    l1BallVertices n_x (Sum.inr k) a = if a = k then -1 else 0 := rfl

/-- Offline optimization feasibility predicate `\eqref{eq:OfflineOpt}` (`CLR_main.tex`,
lines 882–898): nonnegative Farkas duals `Λ`, positive $l_1$-ball scale `alpha`, nonnegative
initial constraint tightening $t_0 \ge 0$, affine equality `\eqref{eq:OfflineOpt3}`, inequality
`\eqref{eq:OfflineOpt4}`, and vertex feasibility `\eqref{eq:OfflineOpt5}`. -/
def IsOfflineOptFeasible (N : ℕ) (hN : 0 < N) (Y : Matrix (Fin n_Y) (Fin n_x) ℝ)
    (z : Fin n_Y → ℝ) (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ)
    (alpha : ℝ) (u_vert : (Fin n_x ⊕ Fin n_x) → Fin N → Fin n_u → ℝ)
    (Λ : Fin n_Δ → Matrix ((Fin N × Fin n_c) ⊕ Fin n_Y)
      (((Fin N × Fin n_c) ⊕ Fin n_Y) ⊕ Fin n_Hw) ℝ)
    (K : Fin n_Δ → Matrix (Fin n_u) (Fin n_x) ℝ)
    (M : Fin n_Δ → Fin N → Matrix (Fin n_u) (Fin n_x) ℝ)
    (KΔ : Fin n_Δ → Fin N → Matrix (Fin n_u) (Fin n_x ⊕ Fin n_u) ℝ) : Prop :=
  (∀ j r c, 0 ≤ Λ j r c) ∧
    0 < alpha ∧
    0 ≤ t_stage ⟨0, hN⟩ ∧
    (∀ j : Fin n_Δ,
      Λ j * polytopeP1Mat sys N Y = polytopeP2Mat sys N hN Y j (K j) (M j) (KΔ j)) ∧
    (∀ j : Fin n_Δ,
      Λ j *ᵥ polytopeP1Rhs sys N z t_stage t_term ≤ bVec sys N z - tVec N t_stage t_term) ∧
    (∀ i : Fin n_x ⊕ Fin n_x,
      Sum.elim (alpha • l1BallVertices n_x i) (Function.uncurry (u_vert i)) ∈
        polytopeP0 sys N Y z t_stage t_term)

/-- Definitional equality for `IsOfflineOptFeasible`. -/
lemma isOfflineOptFeasible_def (N : ℕ) (hN : 0 < N) (Y : Matrix (Fin n_Y) (Fin n_x) ℝ)
    (z : Fin n_Y → ℝ) (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ)
    (alpha : ℝ) (u_vert : (Fin n_x ⊕ Fin n_x) → Fin N → Fin n_u → ℝ)
    (Λ : Fin n_Δ → Matrix ((Fin N × Fin n_c) ⊕ Fin n_Y)
      (((Fin N × Fin n_c) ⊕ Fin n_Y) ⊕ Fin n_Hw) ℝ)
    (K : Fin n_Δ → Matrix (Fin n_u) (Fin n_x) ℝ)
    (M : Fin n_Δ → Fin N → Matrix (Fin n_u) (Fin n_x) ℝ)
    (KΔ : Fin n_Δ → Fin N → Matrix (Fin n_u) (Fin n_x ⊕ Fin n_u) ℝ) :
    IsOfflineOptFeasible sys N hN Y z t_stage t_term alpha u_vert Λ K M KΔ =
      ((∀ j r c, 0 ≤ Λ j r c) ∧ 0 < alpha ∧ 0 ≤ t_stage ⟨0, hN⟩ ∧
        (∀ j : Fin n_Δ,
          Λ j * polytopeP1Mat sys N Y = polytopeP2Mat sys N hN Y j (K j) (M j) (KΔ j)) ∧
        (∀ j : Fin n_Δ,
          Λ j *ᵥ polytopeP1Rhs sys N z t_stage t_term ≤ bVec sys N z - tVec N t_stage t_term) ∧
        (∀ i : Fin n_x ⊕ Fin n_x,
          Sum.elim (alpha • l1BallVertices n_x i) (Function.uncurry (u_vert i)) ∈
            polytopeP0 sys N Y z t_stage t_term)) := rfl

/-- Objective function $\|\mathbf{t}\|_2^2 - \mu \alpha$ of the offline optimization problem
`\eqref{eq:OfflineOpt1}`. -/
def offlineOptObj (N n_Y n_c : ℕ) (μ : ℝ) (t_stage : Fin N → Fin n_c → ℝ)
    (t_term : Fin n_Y → ℝ) (alpha : ℝ) : ℝ :=
  ∑ p : (Fin N × Fin n_c) ⊕ Fin n_Y, (tVec N t_stage t_term p) ^ 2 - μ * alpha

/-- Definitional equality for `offlineOptObj`. -/
lemma offlineOptObj_def (N n_Y n_c : ℕ) (μ : ℝ) (t_stage : Fin N → Fin n_c → ℝ)
    (t_term : Fin n_Y → ℝ) (alpha : ℝ) :
    offlineOptObj N n_Y n_c μ t_stage t_term alpha =
      ∑ p : (Fin N × Fin n_c) ⊕ Fin n_Y, (tVec N t_stage t_term p) ^ 2 - μ * alpha := rfl

/-- From `IsOfflineOptFeasible` and `0 < n_x`, every point in the open ball of radius
$\alpha / n_x$ lies in `polytopeP0x`, so the origin belongs to the interior of `polytopeP0x`. -/
theorem zero_mem_interior_polytopeP0x_of_isOfflineOptFeasible (hnx : 0 < n_x)
    {N : ℕ} {hN : 0 < N} {Y : Matrix (Fin n_Y) (Fin n_x) ℝ} {z : Fin n_Y → ℝ}
    {t_stage : Fin N → Fin n_c → ℝ} {t_term : Fin n_Y → ℝ}
    {alpha : ℝ} {u_vert : (Fin n_x ⊕ Fin n_x) → Fin N → Fin n_u → ℝ}
    {Λ : Fin n_Δ → Matrix ((Fin N × Fin n_c) ⊕ Fin n_Y)
      (((Fin N × Fin n_c) ⊕ Fin n_Y) ⊕ Fin n_Hw) ℝ}
    {K : Fin n_Δ → Matrix (Fin n_u) (Fin n_x) ℝ}
    {M : Fin n_Δ → Fin N → Matrix (Fin n_u) (Fin n_x) ℝ}
    {KΔ : Fin n_Δ → Fin N → Matrix (Fin n_u) (Fin n_x ⊕ Fin n_u) ℝ}
    (hoff : IsOfflineOptFeasible sys N hN Y z t_stage t_term alpha u_vert Λ K M KΔ) :
    (0 : Fin n_x → ℝ) ∈ interior (polytopeP0x sys N Y z t_stage t_term) := by
  obtain ⟨_, hα, _, _, _, hvert⟩ := hoff
  have hnx_pos : (0 : ℝ) < (n_x : ℝ) := Nat.cast_pos.mpr hnx
  have hr_pos : 0 < alpha / (n_x : ℝ) := div_pos hα hnx_pos
  refine mem_interior.mpr ⟨Metric.ball (0 : Fin n_x → ℝ) (alpha / (n_x : ℝ)), fun x hx ↦ ?_,
    Metric.isOpen_ball, Metric.mem_ball_self hr_pos⟩
  rw [Metric.mem_ball, dist_zero_right] at hx
  let i0 : Fin n_x := ⟨0, hnx⟩
  let S : ℝ := ∑ a : Fin n_x, |x a|
  have hS_le : S ≤ alpha := by
    calc S ≤ ∑ _ : Fin n_x, alpha / (n_x : ℝ) := Finset.sum_le_sum fun a _ ↦ by
          have ha : |x a| < alpha / (n_x : ℝ) := by
            simpa [Real.norm_eq_abs] using (norm_le_pi_norm x a).trans_lt hx
          exact ha.le
      _ = alpha := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_div_cancel₀ _ hnx_pos.ne']
  let rest : ℝ := (1 - S / alpha) / 2
  have hrest_nn : 0 ≤ rest := by
    have hdiv : S / alpha ≤ 1 := (div_le_one hα).mpr hS_le
    dsimp [rest]; linarith
  let θ : Fin n_x ⊕ Fin n_x → ℝ
    | Sum.inl a => max (x a) 0 / alpha + if a = i0 then rest else 0
    | Sum.inr a => max (-x a) 0 / alpha + if a = i0 then rest else 0
  have hθ_nn : ∀ i, 0 ≤ θ i := fun i ↦ by
    cases i with
    | inl a =>
      refine add_nonneg (div_nonneg (le_max_right _ _) hα.le) ?_
      split_ifs <;> [exact hrest_nn; exact le_rfl]
    | inr a =>
      refine add_nonneg (div_nonneg (le_max_right _ _) hα.le) ?_
      split_ifs <;> [exact hrest_nn; exact le_rfl]
  have hθ_sum : ∑ i : Fin n_x ⊕ Fin n_x, θ i = 1 := by
    rw [Fintype.sum_sum_type]
    have hadd : (∑ a : Fin n_x, θ (Sum.inl a)) + ∑ a : Fin n_x, θ (Sum.inr a) =
        (∑ a : Fin n_x, |x a| / alpha) + (rest + rest) := by
      simp only [θ, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hpair : (∑ a : Fin n_x, max (x a) 0 / alpha) + ∑ a : Fin n_x, max (-x a) 0 / alpha =
          ∑ a : Fin n_x, |x a| / alpha := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← add_div]; congr 1
        rcases le_total (x a) 0 with ha | ha
        · simp [max_eq_right ha, max_eq_left (neg_nonneg.mpr ha), abs_of_nonpos ha]
        · simp [max_eq_left ha, max_eq_right (neg_nonpos.mpr ha), abs_of_nonneg ha]
      linarith
    rw [hadd]
    have hSdiv : (∑ a : Fin n_x, |x a| / alpha) = S / alpha := by simp only [S, Finset.sum_div]
    rw [hSdiv]; dsimp [rest]; ring
  let sCombo : Fin n_x ⊕ (Fin N × Fin n_u) → ℝ :=
    ∑ i : Fin n_x ⊕ Fin n_x,
      θ i • Sum.elim (alpha • l1BallVertices n_x i) (Function.uncurry (u_vert i))
  have hsCombo_mem : sCombo ∈ polytopeP0 sys N Y z t_stage t_term :=
    (convex_polytopeP0 sys N Y z t_stage t_term).sum_mem (fun i _ ↦ hθ_nn i) hθ_sum
      fun i _ ↦ hvert i
  have hx_eq : sCombo ∘ Sum.inl = x := by
    ext a
    simp only [Function.comp_apply, sCombo, Fintype.sum_sum_type, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Sum.elim_inl]
    have hinl : (∑ k : Fin n_x, θ (Sum.inl k) * (alpha * l1BallVertices n_x (Sum.inl k) a)) =
        θ (Sum.inl a) * alpha := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro ha; exact False.elim (ha (Finset.mem_univ _))
    have hinr : (∑ k : Fin n_x, θ (Sum.inr k) * (alpha * l1BallVertices n_x (Sum.inr k) a)) =
        -(θ (Sum.inr a) * alpha) := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro ha; exact False.elim (ha (Finset.mem_univ _))
    rw [hinl, hinr]
    dsimp only [θ]
    have h1 : (max (x a) 0 / alpha + if a = i0 then rest else 0) * alpha -
        (max (-x a) 0 / alpha + if a = i0 then rest else 0) * alpha =
        max (x a) 0 - max (-x a) 0 := by
      have hmul : (max (x a) 0 / alpha) * alpha - (max (-x a) 0 / alpha) * alpha =
          max (x a) 0 - max (-x a) 0 := by
        rw [div_mul_cancel₀ _ hα.ne', div_mul_cancel₀ _ hα.ne']
      linarith
    have hmax : max (x a) 0 - max (-x a) 0 = x a := by
      rcases le_total (x a) 0 with ha | ha
      · simp [max_eq_right ha, max_eq_left (neg_nonneg.mpr ha)]
      · simp [max_eq_left ha, max_eq_right (neg_nonpos.mpr ha)]
    linarith
  refine ⟨Function.curry (sCombo ∘ Sum.inr), ?_⟩
  have hs_eq : Sum.elim x (Function.uncurry (Function.curry (sCombo ∘ Sum.inr))) = sCombo := by
    ext (a | ⟨i, l⟩)
    · exact (congrFun hx_eq a).symm
    · rfl
  rwa [hs_eq]

/-- When `n_x = 0` and any state is feasible, `0 ∈ interior (polytopeP0x ...)` holds
automatically because `Fin 0 → ℝ` is a singleton. -/
theorem zero_mem_interior_polytopeP0x_of_zero_dim (hnx0 : n_x = 0)
    {N : ℕ} {Y : Matrix (Fin n_Y) (Fin n_x) ℝ} {z : Fin n_Y → ℝ}
    {t_stage : Fin N → Fin n_c → ℝ} {t_term : Fin n_Y → ℝ}
    {x₀ : Fin n_x → ℝ} (hx₀ : (feasibleInputSeqs sys N Y z t_stage t_term x₀).Nonempty) :
    (0 : Fin n_x → ℝ) ∈ interior (polytopeP0x sys N Y z t_stage t_term) := by
  subst hnx0
  have huniv : polytopeP0x sys N Y z t_stage t_term = univ := by
    ext x
    simp only [mem_univ, iff_true, mem_polytopeP0x_iff_nonempty]
    have hx_eq : x = x₀ := Subsingleton.elim x x₀
    rwa [hx_eq]
  rw [huniv, interior_univ]
  exact mem_univ _

private lemma matLK_comb (N : ℕ) (hN : 0 < N)
    (K₁ K₂ : Matrix (Fin n_u) (Fin n_x) ℝ) {a b : ℝ} (hab : a + b = 1) :
    matLK sys N hN (a • K₁ + b • K₂) = a • matLK sys N hN K₁ + b • matLK sys N hN K₂ := by
  ext (⟨r, ar⟩ | ⟨i, l⟩) (a' | ⟨m, j⟩)
  · simp only [matLK_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs with hr
    · rw [← add_mul, hab, one_mul]
    · simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.add_mul, Matrix.mul_add,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      calc (sys.A * sys.A ^ N) ar a' +
            (a * ((sys.B * K₁) * sys.A ^ N) ar a' + b * ((sys.B * K₂) * sys.A ^ N) ar a')
          = (a + b) * (sys.A * sys.A ^ N) ar a' +
              (a * ((sys.B * K₁) * sys.A ^ N) ar a' + b * ((sys.B * K₂) * sys.A ^ N) ar a') := by
            rw [hab, one_mul]
        _ = _ := by ring
  · simp only [matLK_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs with hr hm
    · rw [← add_mul, hab, one_mul]
    · simp
    · simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.add_mul, Matrix.mul_add,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      calc (sys.A * (sys.A ^ (N - 1 - m.1) * sys.B)) ar j +
            (a * ((sys.B * K₁) * (sys.A ^ (N - 1 - m.1) * sys.B)) ar j +
              b * ((sys.B * K₂) * (sys.A ^ (N - 1 - m.1) * sys.B)) ar j)
          = (a + b) * (sys.A * (sys.A ^ (N - 1 - m.1) * sys.B)) ar j +
              (a * ((sys.B * K₁) * (sys.A ^ (N - 1 - m.1) * sys.B)) ar j +
                b * ((sys.B * K₂) * (sys.A ^ (N - 1 - m.1) * sys.B)) ar j) := by
            rw [hab, one_mul]
        _ = _ := by ring
  · simp only [matLK_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp [Matrix.smul_mul, Matrix.add_mul]
  · simp only [matLK_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs with hi hm
    · rw [← add_mul, hab, one_mul]
    · simp
    · simp [Matrix.smul_mul, Matrix.add_mul]

private lemma matCK_comb (N : ℕ) (hN : 0 < N) (j : Fin n_Δ)
    (K₁ K₂ : Matrix (Fin n_u) (Fin n_x) ℝ)
    (KΔ₁ KΔ₂ : Fin N → Matrix (Fin n_u) (Fin n_x ⊕ Fin n_u) ℝ)
    {a b : ℝ} (hab : a + b = 1) :
    matCK sys N hN j (a • K₁ + b • K₂) (a • KΔ₁ + b • KΔ₂) =
      a • matCK sys N hN j K₁ KΔ₁ + b • matCK sys N hN j K₂ KΔ₂ := by
  have hKΔ : matKΔStack N (a • KΔ₁ + b • KΔ₂) = a • matKΔStack N KΔ₁ + b • matKΔStack N KΔ₂ := by
    ext ⟨i, l⟩ col; simp
  have hP1 : Sx sys N * sys.Bp * sys.ΔVert j * Dxu sys N =
      a • (Sx sys N * sys.Bp * sys.ΔVert j * Dxu sys N) +
        b • (Sx sys N * sys.Bp * sys.ΔVert j * Dxu sys N) := by
    rw [← add_smul, hab, one_smul]
  simp only [matCK_def, matLK_comb sys N hN K₁ K₂ hab, hKΔ, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  conv_lhs => rw [hP1]
  simp only [smul_add]
  abel

private lemma matCM_comb (N : ℕ) (j : Fin n_Δ)
    (M₁ M₂ : Fin N → Matrix (Fin n_u) (Fin n_x) ℝ) {a b : ℝ} (hab : a + b = 1) :
    matCM sys N j (a • M₁ + b • M₂) = a • matCM sys N j M₁ + b • matCM sys N j M₂ := by
  have hM : matMStack N (a • M₁ + b • M₂) = a • matMStack N M₁ + b • matMStack N M₂ := by
    ext ⟨i, l⟩ col; simp
  have hB : Sx sys N * (sys.Bw + sys.Bp * sys.ΔVert j * sys.Dw) =
      a • (Sx sys N * (sys.Bw + sys.Bp * sys.ΔVert j * sys.Dw)) +
        b • (Sx sys N * (sys.Bw + sys.Bp * sys.ΔVert j * sys.Dw)) := by
    rw [← add_smul, hab, one_smul]
  have hSu : Su sys N * (a • matMStack N M₁ + b • matMStack N M₂) * sys.Bw =
      a • (Su sys N * matMStack N M₁ * sys.Bw) +
        b • (Su sys N * matMStack N M₂ * sys.Bw) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [matCM_def, hM, hSu, matCM_def, matCM_def]
  conv_lhs => rw [hB]
  simp only [smul_add]
  abel

/-- For fixed constraint tightenings `(t_stage, t_term)`, the feasible set of
`\eqref{eq:OfflineOpt}` in `(alpha, u_vert, Λ, K, M, KΔ)` is convex (`CLR_main.tex`,
Section 5.2, lines 902–903). -/
theorem convex_offlineOpt_fixed_t (N : ℕ) (hN : 0 < N)
    (Y : Matrix (Fin n_Y) (Fin n_x) ℝ) (z : Fin n_Y → ℝ)
    (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ) :
    Convex ℝ
      {p : ℝ × ((Fin n_x ⊕ Fin n_x) → Fin N → Fin n_u → ℝ) ×
          (Fin n_Δ → Matrix ((Fin N × Fin n_c) ⊕ Fin n_Y)
            (((Fin N × Fin n_c) ⊕ Fin n_Y) ⊕ Fin n_Hw) ℝ) ×
          (Fin n_Δ → Matrix (Fin n_u) (Fin n_x) ℝ) ×
          (Fin n_Δ → Fin N → Matrix (Fin n_u) (Fin n_x) ℝ) ×
          (Fin n_Δ → Fin N → Matrix (Fin n_u) (Fin n_x ⊕ Fin n_u) ℝ) |
        IsOfflineOptFeasible sys N hN Y z t_stage t_term p.1 p.2.1 p.2.2.1 p.2.2.2.1
          p.2.2.2.2.1 p.2.2.2.2.2} := by
  rintro ⟨α₁, u₁, Λ₁, K₁, M₁, KΔ₁⟩ h₁ ⟨α₂, u₂, Λ₂, K₂, M₂, KΔ₂⟩ h₂ a b ha hb hab
  obtain ⟨hΛ1_nn, hα1, ht0, hΛ1_mul, hΛ1_rhs, hu1⟩ := h₁
  obtain ⟨hΛ2_nn, hα2, _, hΛ2_mul, hΛ2_rhs, hu2⟩ := h₂
  refine ⟨fun j r c ↦ add_nonneg (mul_nonneg ha (hΛ1_nn j r c)) (mul_nonneg hb (hΛ2_nn j r c)),
    ?_, ht0, fun j ↦ ?_, fun j r ↦ ?_, fun i ↦ ?_⟩
  · change 0 < a * α₁ + b * α₂
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simpa using hα2
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hα1) (mul_nonneg hb hα2.le)
  · change (a • Λ₁ j + b • Λ₂ j) * polytopeP1Mat sys N Y =
      polytopeP2Mat sys N hN Y j (a • K₁ j + b • K₂ j) (a • M₁ j + b • M₂ j)
        (a • KΔ₁ j + b • KΔ₂ j)
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hΛ1_mul j, hΛ2_mul j]
    simp only [polytopeP2Mat_def, matCK_comb sys N hN j (K₁ j) (K₂ j) (KΔ₁ j) (KΔ₂ j) hab,
      matCM_comb sys N j (M₁ j) (M₂ j) hab]
    have hcols : Matrix.fromCols (a • matCK sys N hN j (K₁ j) (KΔ₁ j) +
          b • matCK sys N hN j (K₂ j) (KΔ₂ j))
        (a • matCM sys N j (M₁ j) + b • matCM sys N j (M₂ j)) =
        a • Matrix.fromCols (matCK sys N hN j (K₁ j) (KΔ₁ j)) (matCM sys N j (M₁ j)) +
          b • Matrix.fromCols (matCK sys N hN j (K₂ j) (KΔ₂ j)) (matCM sys N j (M₂ j)) := by
      ext r (s | w) <;> simp
    rw [hcols, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
  · change ((a • Λ₁ j + b • Λ₂ j) *ᵥ polytopeP1Rhs sys N z t_stage t_term) r ≤
      (bVec sys N z - tVec N t_stage t_term) r
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
    calc a * (Λ₁ j *ᵥ polytopeP1Rhs sys N z t_stage t_term) r +
          b * (Λ₂ j *ᵥ polytopeP1Rhs sys N z t_stage t_term) r
        ≤ a * (bVec sys N z - tVec N t_stage t_term) r +
            b * (bVec sys N z - tVec N t_stage t_term) r :=
          add_le_add (mul_le_mul_of_nonneg_left (hΛ1_rhs j r) ha)
            (mul_le_mul_of_nonneg_left (hΛ2_rhs j r) hb)
      _ = (bVec sys N z - tVec N t_stage t_term) r := by rw [← add_mul, hab, one_mul]
  · have hcomb : Sum.elim ((a * α₁ + b * α₂) • l1BallVertices n_x i)
          (Function.uncurry (fun k l ↦ a * u₁ i k l + b * u₂ i k l)) =
        a • Sum.elim (α₁ • l1BallVertices n_x i) (Function.uncurry (u₁ i)) +
          b • Sum.elim (α₂ • l1BallVertices n_x i) (Function.uncurry (u₂ i)) := by
      ext (k | ⟨k, l⟩) <;> simp [Function.uncurry, add_smul, mul_smul]
    change Sum.elim ((a * α₁ + b * α₂) • l1BallVertices n_x i)
        (Function.uncurry (a • u₁ i + b • u₂ i)) ∈ polytopeP0 sys N Y z t_stage t_term
    have heq : Function.uncurry (a • u₁ i + b • u₂ i) =
        Function.uncurry (fun k l ↦ a * u₁ i k l + b * u₂ i k l) := by
      ext ⟨k, l⟩; rfl
    rw [heq, hcomb]
    exact (convex_polytopeP0 sys N Y z t_stage t_term) (hu1 i) (hu2 i) ha hb hab

/-- For fixed constraint tightenings `(t_stage, t_term)` and weight `μ`, the offline objective
`\eqref{eq:OfflineOpt1}` is convex on the fixed-`t` feasible set of `\eqref{eq:OfflineOpt}`. -/
theorem convexOn_offlineOptObj_fixed_t (N : ℕ) (hN : 0 < N)
    (Y : Matrix (Fin n_Y) (Fin n_x) ℝ) (z : Fin n_Y → ℝ)
    (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ) (μ : ℝ) :
    ConvexOn ℝ
      {p : ℝ × ((Fin n_x ⊕ Fin n_x) → Fin N → Fin n_u → ℝ) ×
          (Fin n_Δ → Matrix ((Fin N × Fin n_c) ⊕ Fin n_Y)
            (((Fin N × Fin n_c) ⊕ Fin n_Y) ⊕ Fin n_Hw) ℝ) ×
          (Fin n_Δ → Matrix (Fin n_u) (Fin n_x) ℝ) ×
          (Fin n_Δ → Fin N → Matrix (Fin n_u) (Fin n_x) ℝ) ×
          (Fin n_Δ → Fin N → Matrix (Fin n_u) (Fin n_x ⊕ Fin n_u) ℝ) |
        IsOfflineOptFeasible sys N hN Y z t_stage t_term p.1 p.2.1 p.2.2.1 p.2.2.2.1
          p.2.2.2.2.1 p.2.2.2.2.2}
      (fun p ↦ offlineOptObj N n_Y n_c μ t_stage t_term p.1) := by
  refine ⟨convex_offlineOpt_fixed_t sys N hN Y z t_stage t_term, fun p₁ _ p₂ _ a b _ _ hab ↦ ?_⟩
  simp only [offlineOptObj_def, Prod.smul_fst, Prod.fst_add, smul_eq_mul]
  refine le_of_eq ?_
  calc (∑ p, (tVec N t_stage t_term p) ^ 2) - μ * (a * p₁.1 + b * p₂.1)
      = (a + b) * (∑ p, (tVec N t_stage t_term p) ^ 2) - μ * (a * p₁.1 + b * p₂.1) := by
        rw [hab, one_mul]
    _ = a * ((∑ p, (tVec N t_stage t_term p) ^ 2) - μ * p₁.1) +
          b * ((∑ p, (tVec N t_stage t_term p) ^ 2) - μ * p₂.1) := by ring

/-- Any solution to the dual reformulation constraints `\eqref{eq:LambdaRefo}` guarantees strong
recursive feasibility of the online MPC problem, independently of the offline objective or
additional tightening constraints (`CLR_main.tex`, `\eqref{eq:OfflineOpt_gen}`). -/
theorem isStronglyRecursivelyFeasible_of_lambdaRefo (N : ℕ) (hN : 0 < N)
    {Y : Matrix (Fin n_Y) (Fin n_x) ℝ} {z : Fin n_Y → ℝ}
    {t_stage : Fin N → Fin n_c → ℝ} {t_term : Fin n_Y → ℝ}
    {Λ : Fin n_Δ → Matrix ((Fin N × Fin n_c) ⊕ Fin n_Y)
      (((Fin N × Fin n_c) ⊕ Fin n_Y) ⊕ Fin n_Hw) ℝ}
    {K : Fin n_Δ → Matrix (Fin n_u) (Fin n_x) ℝ}
    {M : Fin n_Δ → Fin N → Matrix (Fin n_u) (Fin n_x) ℝ}
    {KΔ : Fin n_Δ → Fin N → Matrix (Fin n_u) (Fin n_x ⊕ Fin n_u) ℝ}
    (hΛ_nn : ∀ j r c, 0 ≤ Λ j r c)
    (hΛ_mul : ∀ j, Λ j * polytopeP1Mat sys N Y = polytopeP2Mat sys N hN Y j (K j) (M j) (KΔ j))
    (hΛ_rhs : ∀ j,
      Λ j *ᵥ polytopeP1Rhs sys N z t_stage t_term ≤ bVec sys N z - tVec N t_stage t_term) :
    IsStronglyRecursivelyFeasible sys N hN Y z t_stage t_term := by
  refine isStronglyRecursivelyFeasible_of_subset_polytopeP2 sys N hN Y z t_stage t_term K M KΔ ?_
  intro j sw hsw
  rw [polytopeP2_def, Matrix.mem_matrixPolyhedron_iff, ← hΛ_mul j, ← mulVec_mulVec]
  rw [polytopeP1_def, Matrix.mem_matrixPolyhedron_iff] at hsw
  intro r
  have hle : (Λ j *ᵥ (polytopeP1Mat sys N Y *ᵥ sw)) r ≤
      (Λ j *ᵥ polytopeP1Rhs sys N z t_stage t_term) r := by
    simp only [mulVec, dotProduct]
    exact Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hsw c) (hΛ_nn j r c)
  exact hle.trans (hΛ_rhs j r)

/-- Any feasible solution to the general offline design problem `\eqref{eq:OfflineOpt_gen}` yields
strong recursive feasibility together with closed-loop feasibility and constraint satisfaction under
every feasible MPC selector `π`. -/
theorem srf_and_constraintSatisfaction_of_lambdaRefo (N : ℕ) (hN : 0 < N)
    {Y : Matrix (Fin n_Y) (Fin n_x) ℝ} {z : Fin n_Y → ℝ}
    {t_stage : Fin N → Fin n_c → ℝ} {t_term : Fin n_Y → ℝ}
    {Λ : Fin n_Δ → Matrix ((Fin N × Fin n_c) ⊕ Fin n_Y)
      (((Fin N × Fin n_c) ⊕ Fin n_Y) ⊕ Fin n_Hw) ℝ}
    {K : Fin n_Δ → Matrix (Fin n_u) (Fin n_x) ℝ}
    {M : Fin n_Δ → Fin N → Matrix (Fin n_u) (Fin n_x) ℝ}
    {KΔ : Fin n_Δ → Fin N → Matrix (Fin n_u) (Fin n_x ⊕ Fin n_u) ℝ}
    (hΛ_nn : ∀ j r c, 0 ≤ Λ j r c)
    (hΛ_mul : ∀ j, Λ j * polytopeP1Mat sys N Y = polytopeP2Mat sys N hN Y j (K j) (M j) (KΔ j))
    (hΛ_rhs : ∀ j,
      Λ j *ᵥ polytopeP1Rhs sys N z t_stage t_term ≤ bVec sys N z - tVec N t_stage t_term)
    (ht₀ : 0 ≤ t_stage ⟨0, hN⟩) (π : (Fin n_x → ℝ) → (Fin n_u → ℝ)) (hπ : ∀ x,
      (feasibleInputSeqs sys N Y z t_stage t_term x).Nonempty →
        π x ∈ feasibleFirstInputs sys N hN Y z t_stage t_term x)
    (x₀ : Fin n_x → ℝ) (hx₀ : (feasibleInputSeqs sys N Y z t_stage t_term x₀).Nonempty) :
    IsStronglyRecursivelyFeasible sys N hN Y z t_stage t_term ∧
      (∀ (w : ℕ → Fin n_w → ℝ), (∀ k, w k ∈ sys.disturbanceSet) →
        ∀ (Δ : ℕ → Matrix (Fin n_p) (Fin n_p) ℝ), (∀ k, Δ k ∈ sys.uncertaintySet) → ∀ k : ℕ,
          (feasibleInputSeqs sys N Y z t_stage t_term (closedLoopTraj sys π w Δ x₀ k)).Nonempty ∧
            (closedLoopTraj sys π w Δ x₀ k, π (closedLoopTraj sys π w Δ x₀ k)) ∈
              sys.constraintSet) := by
  have hsrf := isStronglyRecursivelyFeasible_of_lambdaRefo sys N hN hΛ_nn hΛ_mul hΛ_rhs
  exact ⟨hsrf, fun w hw Δ hΔ ↦
    constraintSatisfaction_of_isStronglyRecursivelyFeasible sys N hN Y z t_stage t_term hsrf π hπ
      x₀ hx₀ ht₀ w hw Δ hΔ⟩

/-- Any feasible point of the $l_1$-ball offline optimization `\eqref{eq:OfflineOpt}` renders the
online MPC optimization strongly recursively feasible. -/
theorem isStronglyRecursivelyFeasible_of_isOfflineOptFeasible (N : ℕ) (hN : 0 < N)
    {Y : Matrix (Fin n_Y) (Fin n_x) ℝ} {z : Fin n_Y → ℝ}
    {t_stage : Fin N → Fin n_c → ℝ} {t_term : Fin n_Y → ℝ}
    {alpha : ℝ} {u_vert : (Fin n_x ⊕ Fin n_x) → Fin N → Fin n_u → ℝ}
    {Λ : Fin n_Δ → Matrix ((Fin N × Fin n_c) ⊕ Fin n_Y)
      (((Fin N × Fin n_c) ⊕ Fin n_Y) ⊕ Fin n_Hw) ℝ}
    {K : Fin n_Δ → Matrix (Fin n_u) (Fin n_x) ℝ}
    {M : Fin n_Δ → Fin N → Matrix (Fin n_u) (Fin n_x) ℝ}
    {KΔ : Fin n_Δ → Fin N → Matrix (Fin n_u) (Fin n_x ⊕ Fin n_u) ℝ}
    (hoff : IsOfflineOptFeasible sys N hN Y z t_stage t_term alpha u_vert Λ K M KΔ) :
    IsStronglyRecursivelyFeasible sys N hN Y z t_stage t_term :=
  isStronglyRecursivelyFeasible_of_lambdaRefo sys N hN hoff.1 hoff.2.2.2.1 hoff.2.2.2.2.1

end OfflineDesign

section OnlineMPQP

variable {n_x n_u n_p n_w n_Δ n_Hw n_c n_Y : ℕ}
  (sys : UncertainLFTPlant n_x n_u n_p n_w n_Δ n_Hw n_c)

/-- Quadratic Hessian $P = 2 \mathbf{S}_u^\top Q_s \mathbf{S}_u$ for the online mpQP. -/
noncomputable def mpqpP (N : ℕ) (Q_x : Matrix (Fin n_x) (Fin n_x) ℝ)
    (Q_u : Matrix (Fin n_u) (Fin n_u) ℝ) (Q_N : Matrix (Fin n_x) (Fin n_x) ℝ) :
    Matrix (Fin N × Fin n_u) (Fin N × Fin n_u) ℝ :=
  (2 : ℝ) • ((Su sys N)ᵀ * trajCostMatrix N Q_x Q_u Q_N * Su sys N)

/-- Cross-term matrix $F = 2 \mathbf{S}_u^\top Q_s \mathbf{S}_x$ for the online mpQP. -/
noncomputable def mpqpF (N : ℕ) (Q_x : Matrix (Fin n_x) (Fin n_x) ℝ)
    (Q_u : Matrix (Fin n_u) (Fin n_u) ℝ) (Q_N : Matrix (Fin n_x) (Fin n_x) ℝ) :
    Matrix (Fin N × Fin n_u) (Fin n_x) ℝ :=
  (2 : ℝ) • ((Su sys N)ᵀ * trajCostMatrix N Q_x Q_u Q_N * Sx sys N)

/-- Pure-state quadratic matrix $Y = 2 \mathbf{S}_x^\top Q_s \mathbf{S}_x$ for the online mpQP. -/
noncomputable def mpqpY (N : ℕ) (Q_x : Matrix (Fin n_x) (Fin n_x) ℝ)
    (Q_u : Matrix (Fin n_u) (Fin n_u) ℝ) (Q_N : Matrix (Fin n_x) (Fin n_x) ℝ) :
    Matrix (Fin n_x) (Fin n_x) ℝ :=
  (2 : ℝ) • ((Sx sys N)ᵀ * trajCostMatrix N Q_x Q_u Q_N * Sx sys N)

/-- Inequality decision matrix $G = \mathbf{H}_{xu} \mathbf{S}_u$ for the online mpQP. -/
def mpqpG (N : ℕ) (Y : Matrix (Fin n_Y) (Fin n_x) ℝ) :
    Matrix ((Fin N × Fin n_c) ⊕ Fin n_Y) (Fin N × Fin n_u) ℝ :=
  Hxu sys N Y * Su sys N

/-- Constant inequality right-hand side $W = \mathbf{b} - \mathbf{t}$ for the online mpQP. -/
def mpqpW (N : ℕ) (z : Fin n_Y → ℝ) (t_stage : Fin N → Fin n_c → ℝ)
    (t_term : Fin n_Y → ℝ) : (Fin N × Fin n_c) ⊕ Fin n_Y → ℝ :=
  bVec sys N z - tVec N t_stage t_term

/-- Parametric right-hand side matrix $S = -\mathbf{H}_{xu} \mathbf{S}_x$ for the online mpQP. -/
def mpqpS (N : ℕ) (Y : Matrix (Fin n_Y) (Fin n_x) ℝ) :
    Matrix ((Fin N × Fin n_c) ⊕ Fin n_Y) (Fin n_x) ℝ :=
  -(Hxu sys N Y * Sx sys N)

/-- Definitional equality for `mpqpP`. -/
lemma mpqpP_def (N : ℕ) (Q_x : Matrix (Fin n_x) (Fin n_x) ℝ) (Q_u : Matrix (Fin n_u) (Fin n_u) ℝ)
    (Q_N : Matrix (Fin n_x) (Fin n_x) ℝ) :
    mpqpP sys N Q_x Q_u Q_N =
      (2 : ℝ) • ((Su sys N)ᵀ * trajCostMatrix N Q_x Q_u Q_N * Su sys N) := rfl

/-- Definitional equality for `mpqpF`. -/
lemma mpqpF_def (N : ℕ) (Q_x : Matrix (Fin n_x) (Fin n_x) ℝ) (Q_u : Matrix (Fin n_u) (Fin n_u) ℝ)
    (Q_N : Matrix (Fin n_x) (Fin n_x) ℝ) :
    mpqpF sys N Q_x Q_u Q_N =
      (2 : ℝ) • ((Su sys N)ᵀ * trajCostMatrix N Q_x Q_u Q_N * Sx sys N) := rfl

/-- Definitional equality for `mpqpY`. -/
lemma mpqpY_def (N : ℕ) (Q_x : Matrix (Fin n_x) (Fin n_x) ℝ) (Q_u : Matrix (Fin n_u) (Fin n_u) ℝ)
    (Q_N : Matrix (Fin n_x) (Fin n_x) ℝ) :
    mpqpY sys N Q_x Q_u Q_N =
      (2 : ℝ) • ((Sx sys N)ᵀ * trajCostMatrix N Q_x Q_u Q_N * Sx sys N) := rfl

/-- Definitional equality for `mpqpG`. -/
lemma mpqpG_def (N : ℕ) (Y : Matrix (Fin n_Y) (Fin n_x) ℝ) :
    mpqpG sys N Y = Hxu sys N Y * Su sys N := rfl

/-- Definitional equality for `mpqpW`. -/
lemma mpqpW_def (N : ℕ) (z : Fin n_Y → ℝ) (t_stage : Fin N → Fin n_c → ℝ)
    (t_term : Fin n_Y → ℝ) : mpqpW sys N z t_stage t_term = bVec sys N z - tVec N t_stage t_term :=
  rfl

/-- Definitional equality for `mpqpS`. -/
lemma mpqpS_def (N : ℕ) (Y : Matrix (Fin n_Y) (Fin n_x) ℝ) :
    mpqpS sys N Y = -(Hxu sys N Y * Sx sys N) := rfl

private lemma posDef_mpqpP (N : ℕ) {Q_x : Matrix (Fin n_x) (Fin n_x) ℝ}
    {Q_u : Matrix (Fin n_u) (Fin n_u) ℝ} {Q_N : Matrix (Fin n_x) (Fin n_x) ℝ}
    (hQx : Q_x.PosDef) (hQu : Q_u.PosDef) (hQN : Q_N.PosDef) :
    (mpqpP sys N Q_x Q_u Q_N).PosDef := by
  have hBase := posDef_Su_transpose_mul_trajCostMatrix sys N hQx hQu hQN
  have hHerm : (mpqpP sys N Q_x Q_u Q_N).IsHermitian := by
    ext i j
    simpa [mpqpP_def, Matrix.conjTranspose_apply, star_trivial] using
      congrArg ((2 : ℝ) * ·) (congrFun (congrFun hBase.isHermitian.eq i) j)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun z hz ↦ ?_
  have hz' := hBase.dotProduct_mulVec_pos hz
  rw [star_trivial] at hz' ⊢
  rw [mpqpP_def, smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_pos zero_lt_two hz'

private lemma isMPQPFeasible_iff_mem_polytopeP0 (N : ℕ) (Y : Matrix (Fin n_Y) (Fin n_x) ℝ)
    (z : Fin n_Y → ℝ) (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ)
    (x : Fin n_x → ℝ) (u : Fin N → Fin n_u → ℝ) :
    Optimization.IsMPQPFeasible (mpqpG sys N Y) (mpqpW sys N z t_stage t_term) (mpqpS sys N Y)
        x (Function.uncurry u) ↔
      Sum.elim x (Function.uncurry u) ∈ polytopeP0 sys N Y z t_stage t_term := by
  rw [Optimization.isMPQPFeasible_iff, mem_polytopeP0_iff, ← mulVec_mulVec, S_mat_def,
    Matrix.fromCols_mulVec_sumElim, mulVec_add]
  refine forall_congr' fun r ↦ ?_
  simp only [mpqpG_def, mpqpW_def, mpqpS_def, neg_mulVec, mulVec_mulVec, Pi.neg_apply, Pi.add_apply]
  constructor <;> intro h <;> linarith

private lemma mpqpFeasibleParams_eq_polytopeP0x (N : ℕ) (Y : Matrix (Fin n_Y) (Fin n_x) ℝ)
    (z : Fin n_Y → ℝ) (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ) :
    Optimization.mpqpFeasibleParams
        (mpqpG sys N Y) (mpqpW sys N z t_stage t_term) (mpqpS sys N Y) =
      polytopeP0x sys N Y z t_stage t_term := by
  ext x
  rw [Optimization.mem_mpqpFeasibleParams_iff, polytopeP0x_def, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨uFlat, hu⟩
    refine ⟨Function.curry uFlat, ?_⟩
    exact (isMPQPFeasible_iff_mem_polytopeP0 sys N Y z t_stage t_term x
      (Function.curry uFlat)).mp (by simpa [Function.uncurry_curry] using hu)
  · rintro ⟨u, hu⟩
    exact ⟨Function.uncurry u,
      (isMPQPFeasible_iff_mem_polytopeP0 sys N Y z t_stage t_term x u).mpr hu⟩

private lemma dotProduct_transpose_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (a : n → ℝ) (b : m → ℝ) : a ⬝ᵥ (Mᵀ *ᵥ b) = (M *ᵥ a) ⬝ᵥ b := by
  simp only [dotProduct, mulVec, transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma dotProduct_mulVec_comm_of_posSemidef {m : Type*} [Fintype m] {Q : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (a b : m → ℝ) : a ⬝ᵥ (Q *ᵥ b) = b ⬝ᵥ (Q *ᵥ a) := by
  have hEq : Qᵀ = Q := by
    ext i j
    simpa [Matrix.conjTranspose_apply, star_trivial] using congrFun (congrFun hQ.isHermitian.eq i) j
  calc a ⬝ᵥ (Q *ᵥ b) = a ⬝ᵥ (Qᵀ *ᵥ b) := by rw [hEq]
    _ = (Q *ᵥ a) ⬝ᵥ b := dotProduct_transpose_mulVec Q a b
    _ = b ⬝ᵥ (Q *ᵥ a) := dotProduct_comm _ _

private lemma onlineMPCQuadCost_eq_mpqpObj (N : ℕ) {Q_x : Matrix (Fin n_x) (Fin n_x) ℝ}
    {Q_u : Matrix (Fin n_u) (Fin n_u) ℝ} {Q_N : Matrix (Fin n_x) (Fin n_x) ℝ}
    (hQx : Q_x.PosDef) (hQu : Q_u.PosDef) (hQN : Q_N.PosDef)
    (x : Fin n_x → ℝ) (u : Fin N → Fin n_u → ℝ) :
    onlineMPCQuadCost N Q_x Q_u Q_N (nomRollout sys.A sys.B N x u) u =
      Optimization.mpqpObj (mpqpP sys N Q_x Q_u Q_N) (mpqpF sys N Q_x Q_u Q_N) 0
        (mpqpY sys N Q_x Q_u Q_N) x (Function.uncurry u) := by
  rw [onlineMPCQuadCost_eq_qpObj, Optimization.qpObj_zero_grad]
  let Q_s := trajCostMatrix N Q_x Q_u Q_N
  let u' := Function.uncurry u
  have hQ_s : Q_s.PosDef := posDef_trajCostMatrix N hQx hQu hQN
  have hsym := dotProduct_mulVec_comm_of_posSemidef hQ_s.posSemidef
  have hS_split : Smat sys N *ᵥ Sum.elim x u' = Sx sys N *ᵥ x + Su sys N *ᵥ u' := by
    rw [S_mat_def, Matrix.fromCols_mulVec_sumElim]
  have hLHS : Sum.elim x u' ⬝ᵥ (((2 : ℝ) •
        ((Smat sys N)ᵀ * Q_s * Smat sys N)) *ᵥ Sum.elim x u') =
      (2 : ℝ) * (u' ⬝ᵥ (((Su sys N)ᵀ * Q_s * Su sys N) *ᵥ u') +
        2 * ((((Su sys N)ᵀ * Q_s * Sx sys N) *ᵥ x) ⬝ᵥ u') +
        x ⬝ᵥ (((Sx sys N)ᵀ * Q_s * Sx sys N) *ᵥ x)) := by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    calc Sum.elim x u' ⬝ᵥ (((Smat sys N)ᵀ * Q_s * Smat sys N) *ᵥ Sum.elim x u')
        = Sum.elim x u' ⬝ᵥ ((Smat sys N)ᵀ *ᵥ (Q_s *ᵥ (Smat sys N *ᵥ Sum.elim x u'))) := by
          simp only [Matrix.mul_assoc, mulVec_mulVec]
      _ = (Smat sys N *ᵥ Sum.elim x u') ⬝ᵥ (Q_s *ᵥ (Smat sys N *ᵥ Sum.elim x u')) :=
          dotProduct_transpose_mulVec _ _ _
      _ = (Sx sys N *ᵥ x + Su sys N *ᵥ u') ⬝ᵥ (Q_s *ᵥ (Sx sys N *ᵥ x + Su sys N *ᵥ u')) := by
          rw [hS_split]
      _ = (Su sys N *ᵥ u') ⬝ᵥ (Q_s *ᵥ (Su sys N *ᵥ u')) +
          2 * ((Su sys N *ᵥ u') ⬝ᵥ (Q_s *ᵥ (Sx sys N *ᵥ x))) +
          (Sx sys N *ᵥ x) ⬝ᵥ (Q_s *ᵥ (Sx sys N *ᵥ x)) := by
          rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
            hsym (Sx sys N *ᵥ x) (Su sys N *ᵥ u')]; ring
      _ = u' ⬝ᵥ (((Su sys N)ᵀ * Q_s * Su sys N) *ᵥ u') +
          2 * ((((Su sys N)ᵀ * Q_s * Sx sys N) *ᵥ x) ⬝ᵥ u') +
          x ⬝ᵥ (((Sx sys N)ᵀ * Q_s * Sx sys N) *ᵥ x) := by
          rw [← dotProduct_transpose_mulVec (Su sys N) u' (Q_s *ᵥ (Sx sys N *ᵥ x)),
            dotProduct_comm u' ((Su sys N)ᵀ *ᵥ (Q_s *ᵥ (Sx sys N *ᵥ x))),
            ← dotProduct_transpose_mulVec (Su sys N) u' (Q_s *ᵥ (Su sys N *ᵥ u')),
            ← dotProduct_transpose_mulVec (Sx sys N) x (Q_s *ᵥ (Sx sys N *ᵥ x))]
          simp only [Matrix.mul_assoc, mulVec_mulVec]
  rw [Optimization.mpqpObj_def, mpqpP_def, mpqpF_def, mpqpY_def]
  have h12 : (1 / 2 : ℝ) * Sum.elim x u' ⬝ᵥ
      (((2 : ℝ) • ((Smat sys N)ᵀ * Q_s * Smat sys N)) *ᵥ Sum.elim x u') =
      u' ⬝ᵥ (((Su sys N)ᵀ * Q_s * Su sys N) *ᵥ u') +
        2 * ((((Su sys N)ᵀ * Q_s * Sx sys N) *ᵥ x) ⬝ᵥ u') +
        x ⬝ᵥ (((Sx sys N)ᵀ * Q_s * Sx sys N) *ᵥ x) := by
    rw [hLHS]; ring
  have hs1 : (1 / 2 : ℝ) * (u' ⬝ᵥ (((2 : ℝ) • ((Su sys N)ᵀ * Q_s * Su sys N)) *ᵥ u')) =
      u' ⬝ᵥ (((Su sys N)ᵀ * Q_s * Su sys N) *ᵥ u') := by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]; ring
  have hs2 : (((2 : ℝ) • ((Su sys N)ᵀ * Q_s * Sx sys N)) *ᵥ x + 0) ⬝ᵥ u' =
      2 * ((((Su sys N)ᵀ * Q_s * Sx sys N) *ᵥ x) ⬝ᵥ u') := by
    rw [add_zero, smul_mulVec, smul_dotProduct, smul_eq_mul]
  have hs3 : (1 / 2 : ℝ) * (x ⬝ᵥ (((2 : ℝ) • ((Sx sys N)ᵀ * Q_s * Sx sys N)) *ᵥ x)) =
      x ⬝ᵥ (((Sx sys N)ᵀ * Q_s * Sx sys N) *ᵥ x) := by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]; ring
  linarith [h12, hs1, hs2, hs3]

/-- Canonical optimal predicted control sequence $\hat{\mathbf{u}}_k^*(x_k)$ solving the
strictly convex online MPC quadratic program `\eqref{eq:OnlOptProb_reg}`. -/
noncomputable def mpcOptInputSeq (N : ℕ) (Y : Matrix (Fin n_Y) (Fin n_x) ℝ) (z : Fin n_Y → ℝ)
    (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ)
    (Q_x : Matrix (Fin n_x) (Fin n_x) ℝ) (Q_u : Matrix (Fin n_u) (Fin n_u) ℝ)
    (Q_N : Matrix (Fin n_x) (Fin n_x) ℝ) (x : Fin n_x → ℝ) : Fin N → Fin n_u → ℝ :=
  Function.curry (Optimization.mpqpOptSol (mpqpP sys N Q_x Q_u Q_N)
    (mpqpF sys N Q_x Q_u Q_N) 0 (mpqpG sys N Y) (mpqpW sys N z t_stage t_term) (mpqpS sys N Y) x)

/-- Definitional equality for `mpcOptInputSeq`. -/
lemma mpcOptInputSeq_def (N : ℕ) (Y : Matrix (Fin n_Y) (Fin n_x) ℝ) (z : Fin n_Y → ℝ)
    (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ)
    (Q_x : Matrix (Fin n_x) (Fin n_x) ℝ) (Q_u : Matrix (Fin n_u) (Fin n_u) ℝ)
    (Q_N : Matrix (Fin n_x) (Fin n_x) ℝ) (x : Fin n_x → ℝ) :
    mpcOptInputSeq sys N Y z t_stage t_term Q_x Q_u Q_N x =
      Function.curry (Optimization.mpqpOptSol (mpqpP sys N Q_x Q_u Q_N)
        (mpqpF sys N Q_x Q_u Q_N) 0 (mpqpG sys N Y) (mpqpW sys N z t_stage t_term)
        (mpqpS sys N Y) x) := rfl

/-- Receding-horizon robust MPC feedback control law $\pi(x_k) = \hat{u}_{0|k}^*$ (`Alg:RMPC`). -/
noncomputable def mpcPolicy (N : ℕ) (hN : 0 < N) (Y : Matrix (Fin n_Y) (Fin n_x) ℝ)
    (z : Fin n_Y → ℝ) (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ)
    (Q_x : Matrix (Fin n_x) (Fin n_x) ℝ) (Q_u : Matrix (Fin n_u) (Fin n_u) ℝ)
    (Q_N : Matrix (Fin n_x) (Fin n_x) ℝ) (x : Fin n_x → ℝ) : Fin n_u → ℝ :=
  mpcOptInputSeq sys N Y z t_stage t_term Q_x Q_u Q_N x ⟨0, hN⟩

/-- Definitional equality for `mpcPolicy`. -/
lemma mpcPolicy_def (N : ℕ) (hN : 0 < N) (Y : Matrix (Fin n_Y) (Fin n_x) ℝ)
    (z : Fin n_Y → ℝ) (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ)
    (Q_x : Matrix (Fin n_x) (Fin n_x) ℝ) (Q_u : Matrix (Fin n_u) (Fin n_u) ℝ)
    (Q_N : Matrix (Fin n_x) (Fin n_x) ℝ) (x : Fin n_x → ℝ) :
    mpcPolicy sys N hN Y z t_stage t_term Q_x Q_u Q_N x =
      mpcOptInputSeq sys N Y z t_stage t_term Q_x Q_u Q_N x ⟨0, hN⟩ := rfl

/-- Optimal value function $V(x_k)$ of the online MPC optimization `\eqref{eq:OnlOptProb_reg}`
(`eq:CompactCost`). -/
noncomputable def mpcValueFun (N : ℕ) (Y : Matrix (Fin n_Y) (Fin n_x) ℝ) (z : Fin n_Y → ℝ)
    (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ)
    (Q_x : Matrix (Fin n_x) (Fin n_x) ℝ) (Q_u : Matrix (Fin n_u) (Fin n_u) ℝ)
    (Q_N : Matrix (Fin n_x) (Fin n_x) ℝ) (x : Fin n_x → ℝ) : ℝ :=
  Optimization.mpqpVal (mpqpP sys N Q_x Q_u Q_N) (mpqpF sys N Q_x Q_u Q_N) 0
    (mpqpY sys N Q_x Q_u Q_N) (mpqpG sys N Y) (mpqpW sys N z t_stage t_term) (mpqpS sys N Y) x

/-- Definitional equality for `mpcValueFun`. -/
lemma mpcValueFun_def (N : ℕ) (Y : Matrix (Fin n_Y) (Fin n_x) ℝ) (z : Fin n_Y → ℝ)
    (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ)
    (Q_x : Matrix (Fin n_x) (Fin n_x) ℝ) (Q_u : Matrix (Fin n_u) (Fin n_u) ℝ)
    (Q_N : Matrix (Fin n_x) (Fin n_x) ℝ) (x : Fin n_x → ℝ) :
    mpcValueFun sys N Y z t_stage t_term Q_x Q_u Q_N x =
      Optimization.mpqpVal (mpqpP sys N Q_x Q_u Q_N) (mpqpF sys N Q_x Q_u Q_N) 0
        (mpqpY sys N Q_x Q_u Q_N) (mpqpG sys N Y) (mpqpW sys N z t_stage t_term)
        (mpqpS sys N Y) x := rfl

/-- `mpcOptInputSeq` produces a feasible open-loop control sequence whenever
`feasibleInputSeqs ... x` is nonempty. -/
theorem mpcOptInputSeq_mem_feasibleInputSeqs {N : ℕ} {Y : Matrix (Fin n_Y) (Fin n_x) ℝ}
    {z : Fin n_Y → ℝ} {t_stage : Fin N → Fin n_c → ℝ} {t_term : Fin n_Y → ℝ}
    {Q_x : Matrix (Fin n_x) (Fin n_x) ℝ} {Q_u : Matrix (Fin n_u) (Fin n_u) ℝ}
    {Q_N : Matrix (Fin n_x) (Fin n_x) ℝ}
    (hQx : Q_x.PosDef) (hQu : Q_u.PosDef) (hQN : Q_N.PosDef) {x : Fin n_x → ℝ}
    (hx : (feasibleInputSeqs sys N Y z t_stage t_term x).Nonempty) :
    mpcOptInputSeq sys N Y z t_stage t_term Q_x Q_u Q_N x ∈
      feasibleInputSeqs sys N Y z t_stage t_term x := by
  have hx_mpqp : x ∈ Optimization.mpqpFeasibleParams
      (mpqpG sys N Y) (mpqpW sys N z t_stage t_term) (mpqpS sys N Y) := by
    rw [mpqpFeasibleParams_eq_polytopeP0x, mem_polytopeP0x_iff_nonempty]
    exact hx
  have hfeas := Optimization.isMPQPFeasible_mpqpOptSol (posDef_mpqpP sys N hQx hQu hQN)
    (mpqpF sys N Q_x Q_u Q_N) 0 (mpqpG sys N Y) (mpqpW sys N z t_stage t_term) (mpqpS sys N Y)
    hx_mpqp
  rw [mem_feasibleInputSeqs_iff, ← mem_polytopeP0_iff_isOnlineMPCFeasible,
    ← isMPQPFeasible_iff_mem_polytopeP0]
  simpa [mpcOptInputSeq_def, Function.uncurry_curry] using hfeas

/-- `mpcPolicy` selects a feasible first-step control input whenever `feasibleInputSeqs ... x` is
nonempty. -/
theorem mpcPolicy_mem_feasibleFirstInputs {N : ℕ} (hN : 0 < N)
    {Y : Matrix (Fin n_Y) (Fin n_x) ℝ} {z : Fin n_Y → ℝ}
    {t_stage : Fin N → Fin n_c → ℝ} {t_term : Fin n_Y → ℝ}
    {Q_x : Matrix (Fin n_x) (Fin n_x) ℝ} {Q_u : Matrix (Fin n_u) (Fin n_u) ℝ}
    {Q_N : Matrix (Fin n_x) (Fin n_x) ℝ}
    (hQx : Q_x.PosDef) (hQu : Q_u.PosDef) (hQN : Q_N.PosDef) {x : Fin n_x → ℝ}
    (hx : (feasibleInputSeqs sys N Y z t_stage t_term x).Nonempty) :
    mpcPolicy sys N hN Y z t_stage t_term Q_x Q_u Q_N x ∈
      feasibleFirstInputs sys N hN Y z t_stage t_term x :=
  first_mem_feasibleFirstInputs sys hN
    (mpcOptInputSeq_mem_feasibleInputSeqs sys hQx hQu hQN hx)

/-- `mpcValueFun` equals the quadratic trajectory cost evaluated along `mpcOptInputSeq`. -/
theorem mpcValueFun_eq_onlineMPCQuadCost {N : ℕ} {Y : Matrix (Fin n_Y) (Fin n_x) ℝ}
    {z : Fin n_Y → ℝ} {t_stage : Fin N → Fin n_c → ℝ} {t_term : Fin n_Y → ℝ}
    {Q_x : Matrix (Fin n_x) (Fin n_x) ℝ} {Q_u : Matrix (Fin n_u) (Fin n_u) ℝ}
    {Q_N : Matrix (Fin n_x) (Fin n_x) ℝ}
    (hQx : Q_x.PosDef) (hQu : Q_u.PosDef) (hQN : Q_N.PosDef) (x : Fin n_x → ℝ) :
    mpcValueFun sys N Y z t_stage t_term Q_x Q_u Q_N x =
      onlineMPCQuadCost N Q_x Q_u Q_N
        (nomRollout sys.A sys.B N x (mpcOptInputSeq sys N Y z t_stage t_term Q_x Q_u Q_N x))
        (mpcOptInputSeq sys N Y z t_stage t_term Q_x Q_u Q_N x) := by
  rw [onlineMPCQuadCost_eq_mpqpObj sys N hQx hQu hQN, mpcValueFun_def, Optimization.mpqpVal_def,
    mpcOptInputSeq_def, Function.uncurry_curry]

/-- Every feasible input sequence `u` bounds `mpcValueFun` above by its quadratic cost. -/
theorem mpcValueFun_le_onlineMPCQuadCost {N : ℕ} {Y : Matrix (Fin n_Y) (Fin n_x) ℝ}
    {z : Fin n_Y → ℝ} {t_stage : Fin N → Fin n_c → ℝ} {t_term : Fin n_Y → ℝ}
    {Q_x : Matrix (Fin n_x) (Fin n_x) ℝ} {Q_u : Matrix (Fin n_u) (Fin n_u) ℝ}
    {Q_N : Matrix (Fin n_x) (Fin n_x) ℝ}
    (hQx : Q_x.PosDef) (hQu : Q_u.PosDef) (hQN : Q_N.PosDef) {x : Fin n_x → ℝ}
    {u : Fin N → Fin n_u → ℝ} (hu : u ∈ feasibleInputSeqs sys N Y z t_stage t_term x) :
    mpcValueFun sys N Y z t_stage t_term Q_x Q_u Q_N x ≤
      onlineMPCQuadCost N Q_x Q_u Q_N (nomRollout sys.A sys.B N x u) u := by
  rw [onlineMPCQuadCost_eq_mpqpObj sys N hQx hQu hQN, mpcValueFun_def]
  refine Optimization.mpqpVal_le_of_isMPQPFeasible (posDef_mpqpP sys N hQx hQu hQN) _ _ _ _ _ _ ?_
  rw [isMPQPFeasible_iff_mem_polytopeP0, mem_polytopeP0_iff_isOnlineMPCFeasible,
    ← mem_feasibleInputSeqs_iff]
  exact hu

/-- `mpcValueFun` is piecewise quadratic on `polytopeP0x`. -/
theorem isPiecewiseQuadraticOn_mpcValueFun (N : ℕ) (Y : Matrix (Fin n_Y) (Fin n_x) ℝ)
    (z : Fin n_Y → ℝ) (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ)
    {Q_x : Matrix (Fin n_x) (Fin n_x) ℝ} {Q_u : Matrix (Fin n_u) (Fin n_u) ℝ}
    {Q_N : Matrix (Fin n_x) (Fin n_x) ℝ}
    (hQx : Q_x.PosDef) (hQu : Q_u.PosDef) (hQN : Q_N.PosDef) :
    Optimization.IsPiecewiseQuadraticOn (mpcValueFun sys N Y z t_stage t_term Q_x Q_u Q_N)
      (polytopeP0x sys N Y z t_stage t_term) := by
  have heq : mpcValueFun sys N Y z t_stage t_term Q_x Q_u Q_N =
      Optimization.mpqpVal (mpqpP sys N Q_x Q_u Q_N) (mpqpF sys N Q_x Q_u Q_N) 0
        (mpqpY sys N Q_x Q_u Q_N) (mpqpG sys N Y) (mpqpW sys N z t_stage t_term)
        (mpqpS sys N Y) := funext fun x ↦ mpcValueFun_def sys N Y z t_stage t_term Q_x Q_u Q_N x
  rw [heq, ← mpqpFeasibleParams_eq_polytopeP0x]
  exact Optimization.isPiecewiseQuadraticOn_mpqpVal (posDef_mpqpP sys N hQx hQu hQN)
    (mpqpF sys N Q_x Q_u Q_N) 0 (mpqpY sys N Q_x Q_u Q_N) (mpqpG sys N Y)
    (mpqpW sys N z t_stage t_term) (mpqpS sys N Y)

/-- `mpcValueFun` is continuous on `polytopeP0x` (`\cite{bemporad2002explicit}`). -/
theorem continuousOn_mpcValueFun (N : ℕ) (Y : Matrix (Fin n_Y) (Fin n_x) ℝ)
    (z : Fin n_Y → ℝ) (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ)
    {Q_x : Matrix (Fin n_x) (Fin n_x) ℝ} {Q_u : Matrix (Fin n_u) (Fin n_u) ℝ}
    {Q_N : Matrix (Fin n_x) (Fin n_x) ℝ}
    (hQx : Q_x.PosDef) (hQu : Q_u.PosDef) (hQN : Q_N.PosDef) :
    ContinuousOn (mpcValueFun sys N Y z t_stage t_term Q_x Q_u Q_N)
      (polytopeP0x sys N Y z t_stage t_term) :=
  (isPiecewiseQuadraticOn_mpcValueFun sys N Y z t_stage t_term hQx hQu hQN).continuousOn

end OnlineMPQP

end Papers.arxiv_2303_11021
