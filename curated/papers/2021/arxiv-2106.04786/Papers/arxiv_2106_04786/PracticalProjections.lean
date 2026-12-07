module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orizon P. Ferreira, Max V. Lemes, Leandro
   F. Prudente, "On the inexact scaled gradient projection method", arXiv:2106.04786,
   https://arxiv.org/abs/2106.04786. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04786.InexactProjections

/-!
# Practical Computation of Relative Feasible Inexact Projections

Formalization of Section 2.1.1 (`sec:pcip`, lines 356–398) of O. P. Ferreira, M. V. Lemes, and
L. F. Prudente, *"On the inexact scaled gradient projection method"* (`arXiv:2106.04786v1`),
covering:

- Lower-bound stopping criterion (Eq. (14)): soundness
  (`mem_inexactProjP_of_lowerBound_criterion`) and repaired finite termination under Eq. (13)
  when $u \neq \mathcal{P}_C^D(v)$ (`exists_lowerBound_criterion`).
- $D$-weighted Frank–Wolfe (conditional gradient) method (Algorithm 1): stopping soundness
  (`mem_inexactProjR_of_frankWolfe_stop`, plus Euclidean specialization
  `mem_inexactProjR_one_of_frankWolfe_stop`), trajectory structure `FrankWolfeWeightedRun`,
  duality-gap convergence and finite termination (`exists_frankWolfeWeighted_stop`), and an
  explicit non-degenerate 2D instantiation (`exists_frankWolfeWeightedRun_witness`).

## Main declarations

- `Papers.arxiv_2106_04786.mem_inexactProjP_of_lowerBound_criterion`,
  `Papers.arxiv_2106_04786.exists_lowerBound_criterion`.
- `Papers.arxiv_2106_04786.mem_inexactProjR_of_frankWolfe_stop`,
  `Papers.arxiv_2106_04786.mem_inexactProjR_one_of_frankWolfe_stop`,
  `Papers.arxiv_2106_04786.FrankWolfeWeightedRun`,
  `Papers.arxiv_2106_04786.exists_frankWolfeWeighted_stop`,
  `Papers.arxiv_2106_04786.exists_frankWolfeWeightedRun_witness`.

## Source correspondence

- `SGPMNonMon4Junho2021.tex` (`arXiv:2106.04786v1`),
  Section 2.1.1:
  - Eqs. (13)–(14) (`SGPMNonMon4Junho2021.tex:360–373`):
    `mem_inexactProjP_of_lowerBound_criterion`, `exists_lowerBound_criterion`.
  - Algorithm 1, Eqs. (15)–(16) (`SGPMNonMon4Junho2021.tex:377–398`):
    `mem_inexactProjR_of_frankWolfe_stop`, `mem_inexactProjR_one_of_frankWolfe_stop`,
    `FrankWolfeWeightedRun`, `exists_frankWolfeWeighted_stop`.

## Formalization Notes

- Eq. (14) termination claim (`SGPMNonMon4Junho2021.tex:364`) and Frank–Wolfe stopping claim
  (`SGPMNonMon4Junho2021.tex:397`): finite termination requires $u \neq \mathcal{P}_C^D(v)$ (not
  merely $v \notin C$; or $w^0 = u$ in `exists_frankWolfeWeighted_stop`), and for general
  $D \in \mathcal{D}_\mu \setminus \{I\}$ Algorithm 1 requires the $D$-weighted objective
  $\frac{1}{2}\|z - v\|_D^2$ rather than the Euclidean objective.
-/

public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2106_04786

variable {n : ℕ}

/-! ### 1. Practical Lower-Bound Criteria (Eq. (14)) and Weighted Frank–Wolfe (Algorithm 1)
-/

section PracticalCriteria

/-- Soundness of the lower-bound stopping criterion: if `w ∈ C`,
`c ≤ ‖exactProj C D v - v‖_D^2`, and
`‖w - v‖_D^2 - ‖u - v‖_D^2 ≤ ζ * (c - ‖u - v‖_D^2)`, then `w ∈ inexactProjP C D ζ u v`. -/
theorem mem_inexactProjP_of_lowerBound_criterion {C : Set (EuclideanSpace ℝ (Fin n))}
    {D : Matrix (Fin n) (Fin n) ℝ} {ζ c : ℝ} (hζ_pos : 0 ≤ ζ)
    {u v w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ C)
    (hc : c ≤ Matrix.weightedNorm D (exactProj C D v - v) ^ 2)
    (hstop : Matrix.weightedNorm D (w - v) ^ 2 - Matrix.weightedNorm D (u - v) ^ 2 ≤
      ζ * (c - Matrix.weightedNorm D (u - v) ^ 2)) :
    w ∈ inexactProjP C D ζ u v := by
  refine mem_inexactProjP_iff.mpr ⟨hw, ?_⟩
  have h1 : ζ * (c - Matrix.weightedNorm D (u - v) ^ 2) ≤
      ζ * (Matrix.weightedNorm D (exactProj C D v - v) ^ 2 -
        Matrix.weightedNorm D (u - v) ^ 2) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right hc _) hζ_pos
  linarith

/-- Finite termination of the lower-bound stopping criterion whenever
`u ≠ exactProj C D v` and `(c l)`, `(w l)` converge to `‖exactProj C D v - v‖_D^2` and
`exactProj C D v`. -/
theorem exists_lowerBound_criterion {μ : ℝ} (hμ : 1 ≤ μ) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D ∈ scaledMatrixSet n μ) {C : Set (EuclideanSpace ℝ (Fin n))} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {u v : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ C) (hu_ne : u ≠ exactProj C D v) {ζ : ℝ} (hζ_pos : 0 < ζ) (hζ_lt : ζ < 1)
    {c : ℕ → ℝ} {w : ℕ → EuclideanSpace ℝ (Fin n)}
    (hc_le : ∀ l, c l ≤ Matrix.weightedNorm D (exactProj C D v - v) ^ 2)
    (hc_lim : Tendsto c atTop (𝓝 (Matrix.weightedNorm D (exactProj C D v - v) ^ 2)))
    (hw_mem : ∀ l, w l ∈ C) (hw_lim : Tendsto w atTop (𝓝 (exactProj C D v))) :
    ∃ l : ℕ,
      Matrix.weightedNorm D (w l - v) ^ 2 - Matrix.weightedNorm D (u - v) ^ 2 <
        ζ * (c l - Matrix.weightedNorm D (u - v) ^ 2) ∧
      w l ∈ inexactProjP C D ζ u v := by
  have hD_pos := posDef_of_mem_scaledMatrixSet hμ hD
  set p := exactProj C D v
  have hp_mem : p ∈ C := exactProj_mem hμ hD hC_ne hC_closed hC_conv v
  have hpyth := exactProj_weightedNorm_sq_add_le hμ hD hC_ne hC_closed hC_conv v hu
  rw [show v - u = -(u - v) by abel, Matrix.weightedNorm_neg,
    show p - u = -(u - p) by abel, Matrix.weightedNorm_neg] at hpyth
  have hup_pos : 0 < Matrix.weightedNorm D (u - p) ^ 2 := by
    refine sq_pos_of_ne_zero fun h0 ↦ hu_ne ?_
    exact sub_eq_zero.mp ((Matrix.weightedNorm_eq_zero_iff_of_posDef hD_pos).mp h0)
  set Δ := Matrix.weightedNorm D (u - v) ^ 2 - Matrix.weightedNorm D (p - v) ^ 2
  have hΔ_pos : 0 < Δ := by linarith
  have hw_sq_lim :
      Tendsto (fun l ↦ Matrix.weightedNorm D (w l - v) ^ 2) atTop
        (𝓝 (Matrix.weightedNorm D (p - v) ^ 2)) := by
    have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦
        ⟪z - v, D.toEuclideanLin (z - v)⟫_ℝ) :=
      (continuous_id.sub continuous_const).inner
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) D).continuous.comp (continuous_id.sub continuous_const))
    simpa only [Function.comp_def, Matrix.weightedNorm_sq_of_posSemidef hD_pos.posSemidef] using
      (hcont.tendsto p).comp hw_lim
  have hgap_lim :
      Tendsto (fun l ↦
        (Matrix.weightedNorm D (w l - v) ^ 2 - Matrix.weightedNorm D (u - v) ^ 2) -
          ζ * (c l - Matrix.weightedNorm D (u - v) ^ 2))
        atTop (𝓝 (-(1 - ζ) * Δ)) := by
    have hlim := ((hw_sq_lim.sub_const (Matrix.weightedNorm D (u - v) ^ 2)).sub
      ((hc_lim.sub_const (Matrix.weightedNorm D (u - v) ^ 2)).const_mul ζ))
    have heq : (Matrix.weightedNorm D (p - v) ^ 2 - Matrix.weightedNorm D (u - v) ^ 2) -
        ζ * (Matrix.weightedNorm D (p - v) ^ 2 - Matrix.weightedNorm D (u - v) ^ 2) =
        -(1 - ζ) * Δ := by
      dsimp only [Δ]; ring
    rwa [heq] at hlim
  have hneg : -(1 - ζ) * Δ < 0 := by nlinarith
  obtain ⟨l, hl⟩ := ((tendsto_order.mp hgap_lim).2 0 hneg).exists
  have hlt : Matrix.weightedNorm D (w l - v) ^ 2 - Matrix.weightedNorm D (u - v) ^ 2 <
      ζ * (c l - Matrix.weightedNorm D (u - v) ^ 2) := by linarith
  exact ⟨l, hlt, mem_inexactProjP_of_lowerBound_criterion hζ_pos.le (hw_mem l) (hc_le l) hlt.le⟩

/-- Soundness of the Frank–Wolfe duality-gap stopping criterion for $D$-weighted projection
onto $C$: if $s^* = \langle D(w - v), z^* - w \rangle \le \langle D(w - v), z - w \rangle$
for all $z \in C$ and $-s^* \le \gamma \|w - u\|_D^2$, then $w \in \mathcal{R}_{C,\gamma}^D(u, v)$.
-/
theorem mem_inexactProjR_of_frankWolfe_stop {C : Set (EuclideanSpace ℝ (Fin n))}
    {D : Matrix (Fin n) (Fin n) ℝ} {γ : ℝ} {u v w zStar : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ C)
    (hmin : ∀ z ∈ C,
      ⟪D.toEuclideanLin (w - v), zStar - w⟫_ℝ ≤ ⟪D.toEuclideanLin (w - v), z - w⟫_ℝ)
    (hstop : -(⟪D.toEuclideanLin (w - v), zStar - w⟫_ℝ) ≤
      γ * Matrix.weightedNorm D (w - u) ^ 2) :
    w ∈ inexactProjR C D γ u v := by
  refine mem_inexactProjR_iff.mpr ⟨hw, fun y hy ↦ ?_⟩
  have hv_neg : D.toEuclideanLin (v - w) = -D.toEuclideanLin (w - v) := by
    rw [← map_neg]; congr 1; abel
  rw [hv_neg, inner_neg_left]
  exact (neg_le_neg (hmin y hy)).trans hstop

/-- Euclidean specialization ($D = 1$) of `mem_inexactProjR_of_frankWolfe_stop`. -/
theorem mem_inexactProjR_one_of_frankWolfe_stop {C : Set (EuclideanSpace ℝ (Fin n))}
    {γ : ℝ} {u v w zStar : EuclideanSpace ℝ (Fin n)} (hw : w ∈ C)
    (hmin : ∀ z ∈ C, ⟪w - v, zStar - w⟫_ℝ ≤ ⟪w - v, z - w⟫_ℝ)
    (hstop : -(⟪w - v, zStar - w⟫_ℝ) ≤ γ * ‖w - u‖ ^ 2) :
    w ∈ inexactProjR C (1 : Matrix (Fin n) (Fin n) ℝ) γ u v := by
  refine mem_inexactProjR_of_frankWolfe_stop (zStar := zStar) hw ?_ ?_
  · simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply] using hmin
  · simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
      Matrix.weightedNorm_one] using hstop

/-- Trajectory of the $D$-weighted Frank–Wolfe method minimizing
$\psi_D(z) = \frac{1}{2}\|z - v\|_D^2$ over $C$. -/
structure FrankWolfeWeightedRun (C : Set (EuclideanSpace ℝ (Fin n)))
    (D : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) where
  /-- Iterates $w^\ell \in C$. -/
  w : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Linear-minimization oracle solutions
  $z^\ell \in \arg\min_{z \in C} \langle D(w^\ell - v), z - w^\ell \rangle$. -/
  z : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Step sizes $\alpha_\ell = \min\{1, -s_\ell^* / \|z^\ell - w^\ell\|_D^2\}$ (or $0$ if
  $z^\ell = w^\ell$). -/
  alpha : ℕ → ℝ
  /-- Primal feasibility of iterates. -/
  w_mem : ∀ l, w l ∈ C
  /-- Primal feasibility of oracle solutions. -/
  z_mem : ∀ l, z l ∈ C
  /-- Linear-optimization oracle optimality for metric $D$. -/
  z_opt : ∀ l, ∀ y ∈ C,
    ⟪D.toEuclideanLin (w l - v), z l - w l⟫_ℝ ≤ ⟪D.toEuclideanLin (w l - v), y - w l⟫_ℝ
  /-- Exact line-search step size formula for metric $D$. -/
  alpha_eq : ∀ l, alpha l =
    if z l = w l then 0
    else min 1 (-(⟪D.toEuclideanLin (w l - v), z l - w l⟫_ℝ) /
      Matrix.weightedNorm D (z l - w l) ^ 2)
  /-- Update recurrence $w^{\ell+1} = w^\ell + \alpha_\ell (z^\ell - w^\ell)$. -/
  w_succ : ∀ l, w (l + 1) = w l + alpha l • (z l - w l)

attribute [nolint defsWithUnderscore]
  FrankWolfeWeightedRun.w FrankWolfeWeightedRun.z FrankWolfeWeightedRun.alpha

/-- Unconditional duality-gap and iterate convergence of a $D$-weighted Frank–Wolfe run on a
bounded nonempty closed convex set $C$: the duality gap
$g_\ell = -s_\ell^* = -\langle D(w^\ell - v), z^\ell - w^\ell \rangle$ converges to $0$ and the
iterates $w^\ell$ converge to $\mathcal{P}_C^D(v)$. -/
theorem frankWolfeWeighted_tendsto {μ : ℝ} (hμ : 1 ≤ μ)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : D ∈ scaledMatrixSet n μ)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hC_bdd : Bornology.IsBounded C)
    (v : EuclideanSpace ℝ (Fin n)) (run : FrankWolfeWeightedRun C D v) :
    Tendsto (fun l ↦ -(⟪D.toEuclideanLin (run.w l - v), run.z l - run.w l⟫_ℝ)) atTop (𝓝 0) ∧
      Tendsto run.w atTop (𝓝 (exactProj C D v)) := by
  have hD_pos := posDef_of_mem_scaledMatrixSet hμ hD
  let g : ℕ → ℝ := fun l ↦ -(⟪D.toEuclideanLin (run.w l - v), run.z l - run.w l⟫_ℝ)
  let ψ : ℕ → ℝ := fun l ↦ (1 / 2 : ℝ) * Matrix.weightedNorm D (run.w l - v) ^ 2
  have hg_nonneg : ∀ l, 0 ≤ g l := fun l ↦ by
    have hopt := run.z_opt l (run.w l) (run.w_mem l)
    rw [sub_self, inner_zero_right] at hopt
    dsimp only [g]; linarith
  have hψ_nonneg : ∀ l, 0 ≤ ψ l := fun l ↦ mul_nonneg (by norm_num) (sq_nonneg _)
  set B : ℝ := (Real.sqrt μ * Metric.diam C) ^ 2 + 1
  have hB_pos : 0 < B := by positivity
  have hzw_bound : ∀ l, Matrix.weightedNorm D (run.z l - run.w l) ^ 2 ≤ B := fun l ↦ by
    have h1 := (weightedNorm_sq_bounds_of_mem_scaledMatrixSet hμ hD (run.z l - run.w l)).2
    have hdiam : ‖run.z l - run.w l‖ ≤ Metric.diam C := by
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem hC_bdd (run.z_mem l) (run.w_mem l)
    have h2 : Matrix.weightedNorm D (run.z l - run.w l) ^ 2 ≤
        (Real.sqrt μ * Metric.diam C) ^ 2 := by
      calc Matrix.weightedNorm D (run.z l - run.w l) ^ 2
          ≤ μ * ‖run.z l - run.w l‖ ^ 2 := h1
        _ ≤ μ * Metric.diam C ^ 2 := by gcongr
        _ = (Real.sqrt μ * Metric.diam C) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (zero_le_one.trans hμ)]
    linarith
  let dec : ℕ → ℝ := fun l ↦ min (g l / 2) (g l ^ 2 / (2 * B))
  have hdec_nn : ∀ l, 0 ≤ dec l := fun l ↦
    le_min (div_nonneg (hg_nonneg l) (by norm_num)) (div_nonneg (sq_nonneg _) (by positivity))
  have hdescent : ∀ l, ψ (l + 1) ≤ ψ l - dec l := fun l ↦ by
    have hexp : ψ (l + 1) = ψ l - run.alpha l * g l +
        (1 / 2 : ℝ) * run.alpha l ^ 2 * Matrix.weightedNorm D (run.z l - run.w l) ^ 2 := by
      dsimp only [ψ, g]
      rw [run.w_succ l, show run.w l + run.alpha l • (run.z l - run.w l) - v =
        (run.w l - v) + run.alpha l • (run.z l - run.w l) by abel,
        Matrix.weightedNorm_add_sq_of_posSemidef hD_pos.posSemidef,
        Matrix.weightedNorm_smul, real_inner_smul_right, mul_pow, sq_abs]
      ring
    rw [hexp]
    by_cases heq : run.z l = run.w l
    · have hg0 : g l = 0 := by dsimp only [g]; rw [heq, sub_self, inner_zero_right, neg_zero]
      have ha0 : run.alpha l = 0 := by rw [run.alpha_eq l]; simp [heq]
      have hdec0 : dec l = 0 := by dsimp only [dec]; rw [hg0]; norm_num
      rw [ha0, hg0, hdec0]; ring_nf; exact le_rfl
    · have hwn_pos : 0 < Matrix.weightedNorm D (run.z l - run.w l) ^ 2 := by
        refine sq_pos_of_ne_zero fun h0 ↦ heq ?_
        exact sub_eq_zero.mp ((Matrix.weightedNorm_eq_zero_iff_of_posDef hD_pos).mp h0)
      have ha_eq : run.alpha l = min 1 (g l / Matrix.weightedNorm D (run.z l - run.w l) ^ 2) := by
        rw [run.alpha_eq l]; simp [heq, g]
      rcases le_or_gt (Matrix.weightedNorm D (run.z l - run.w l) ^ 2) (g l) with hge | hlt
      · have ha1 : run.alpha l = 1 := by
          rw [ha_eq]; exact min_eq_left ((one_le_div hwn_pos).mpr hge)
        rw [ha1]
        have hdec_le : dec l ≤ g l / 2 := min_le_left _ _
        linarith
      · have ha_frac : run.alpha l = g l / Matrix.weightedNorm D (run.z l - run.w l) ^ 2 := by
          rw [ha_eq]; exact min_eq_right ((div_le_one hwn_pos).mpr hlt.le)
        rw [ha_frac]
        set q := Matrix.weightedNorm D (run.z l - run.w l) ^ 2
        have heq_q :
            g l / q * g l - 1 / 2 * (g l / q) ^ 2 * q = g l ^ 2 / (2 * q) := by
          field_simp [hwn_pos.ne']
          ring
        have hq_le : g l ^ 2 / (2 * B) ≤ g l ^ 2 / (2 * q) := by
          apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          linarith [hzw_bound l]
        have hdec_le : dec l ≤ g l ^ 2 / (2 * B) := min_le_right _ _
        linarith
  obtain ⟨-, hdec_lim, -⟩ := quasi_fejer_additive (u := ψ) (b := dec) (ε := (0 : ℕ → ℝ))
    hψ_nonneg hdec_nn (fun _ ↦ le_rfl)
    (fun l ↦ by simpa only [Pi.zero_apply, add_zero] using hdescent l) summable_zero
  have hg_lim : Tendsto g atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at hdec_lim ⊢
    intro ε hε
    set δ := min (ε / 2) (ε ^ 2 / (2 * B))
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (div_pos (sq_pos_of_pos hε) (by positivity))
    obtain ⟨N, hN⟩ := hdec_lim δ hδ_pos
    refine ⟨N, fun l hl ↦ ?_⟩
    have hdl : dec l < δ := by
      have h1 := hN l hl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hdec_nn l)] at h1
      exact h1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg_nonneg l)]
    by_contra hge
    have hge' : ε ≤ g l := not_lt.mp hge
    have h1 : δ ≤ g l / 2 := (min_le_left _ _).trans (by linarith)
    have h2 : δ ≤ g l ^ 2 / (2 * B) := (min_le_right _ _).trans
      (div_le_div_of_nonneg_right (by nlinarith) (by positivity))
    have h3 : δ ≤ dec l := le_min h1 h2
    linarith
  set p := exactProj C D v
  have hp_mem : p ∈ C := exactProj_mem hμ hD hC_ne hC_closed hC_conv v
  have hwp_sq_le : ∀ l, Matrix.weightedNorm D (run.w l - p) ^ 2 ≤ 2 * g l := fun l ↦ by
    have hpyth := exactProj_weightedNorm_sq_add_le hμ hD hC_ne hC_closed hC_conv v (run.w_mem l)
    rw [show v - run.w l = -(run.w l - v) by abel, Matrix.weightedNorm_neg,
      show p - run.w l = -(run.w l - p) by abel, Matrix.weightedNorm_neg] at hpyth
    have hopt := run.z_opt l p hp_mem
    have hconv_ineq :
        Matrix.weightedNorm D (run.w l - v) ^ 2 - Matrix.weightedNorm D (p - v) ^ 2 ≤
          2 * g l := by
      have hid := Matrix.weightedNorm_sub_sq_of_posSemidef hD_pos.posSemidef (run.w l - v) (p - v)
      have hsub : (run.w l - v) - (p - v) = run.w l - p := by abel
      rw [hsub] at hid
      have hinner : ⟪D.toEuclideanLin (run.w l - v), run.w l - p⟫_ℝ =
          Matrix.weightedNorm D (run.w l - v) ^ 2 -
            ⟪D.toEuclideanLin (run.w l - v), p - v⟫_ℝ := by
        rw [show run.w l - p = (run.w l - v) - (p - v) by abel, inner_sub_right,
          ← Matrix.inner_toEuclideanLin_comm hD_pos.isHermitian (run.w l - v) (run.w l - v),
          ← Matrix.weightedNorm_sq_of_posSemidef hD_pos.posSemidef (run.w l - v)]
      have hg_ge : ⟪D.toEuclideanLin (run.w l - v), run.w l - p⟫_ℝ ≤ g l := by
        dsimp only [g]
        rw [show run.w l - p = -(p - run.w l) by abel, inner_neg_right]
        linarith
      linarith [sq_nonneg (Matrix.weightedNorm D (run.w l - p))]
    linarith
  have hw_lim : Tendsto run.w atTop (𝓝 p) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have hsq_lim : Tendsto (fun l ↦ ‖run.w l - p‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _)
        (fun l ↦ (norm_sq_le_mul_weightedNorm_sq_of_mem_scaledMatrixSet hμ hD (run.w l - p)).trans
          (mul_le_mul_of_nonneg_left (hwp_sq_le l) (zero_le_one.trans hμ)))
        (by simpa only [mul_zero] using (hg_lim.const_mul 2).const_mul μ)
    simpa only [Real.sqrt_zero] using
      ((Real.continuous_sqrt.tendsto 0).comp hsq_lim).congr
        (fun l ↦ Real.sqrt_sq (norm_nonneg (run.w l - p)))
  exact ⟨hg_lim, hw_lim⟩

/-- Finite termination of the $D$-weighted Frank–Wolfe stopping test
$-s_\ell^* \le \gamma \|w^\ell - u\|_D^2$ producing $w^\ell \in \mathcal{R}_{C,\gamma}^D(u, v)$
whenever $u \neq \mathcal{P}_C^D(v)$ or $w^0 = u$. -/
theorem exists_frankWolfeWeighted_stop {μ : ℝ} (hμ : 1 ≤ μ)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : D ∈ scaledMatrixSet n μ)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hC_bdd : Bornology.IsBounded C)
    (u v : EuclideanSpace ℝ (Fin n)) (run : FrankWolfeWeightedRun C D v)
    (hu_init : u ≠ exactProj C D v ∨ run.w 0 = u) {γ : ℝ} (hγ_pos : 0 < γ) :
    Tendsto (fun l ↦ -(⟪D.toEuclideanLin (run.w l - v), run.z l - run.w l⟫_ℝ)) atTop (𝓝 0) ∧
      Tendsto run.w atTop (𝓝 (exactProj C D v)) ∧
      ∃ l : ℕ,
        -(⟪D.toEuclideanLin (run.w l - v), run.z l - run.w l⟫_ℝ) ≤
          γ * Matrix.weightedNorm D (run.w l - u) ^ 2 ∧
        run.w l ∈ inexactProjR C D γ u v := by
  have hD_pos := posDef_of_mem_scaledMatrixSet hμ hD
  obtain ⟨hg_lim, hw_lim⟩ := frankWolfeWeighted_tendsto hμ hD hC_ne hC_closed hC_conv hC_bdd v run
  let g : ℕ → ℝ := fun l ↦ -(⟪D.toEuclideanLin (run.w l - v), run.z l - run.w l⟫_ℝ)
  set p := exactProj C D v
  have hstop_ex : ∃ l : ℕ, g l ≤ γ * Matrix.weightedNorm D (run.w l - u) ^ 2 := by
    by_cases hu_ne : u = p
    · have hw0 : run.w 0 = p := (hu_init.resolve_left (not_not.mpr hu_ne)).trans hu_ne
      refine ⟨0, ?_⟩
      have hvi := exactProj_vi hμ hD hC_ne hC_closed hC_conv v (run.z 0) (run.z_mem 0)
      have hneg : D.toEuclideanLin (p - v) = -D.toEuclideanLin (v - p) := by
        rw [← map_neg]; congr 1; abel
      have hg0_le : g 0 ≤ 0 := by
        dsimp only [g]
        rw [hw0, hneg, inner_neg_left, neg_neg]
        exact hvi
      exact hg0_le.trans (mul_nonneg hγ_pos.le (sq_nonneg _))
    · have hw_u_lim :
          Tendsto (fun l ↦ γ * Matrix.weightedNorm D (run.w l - u) ^ 2) atTop
            (𝓝 (γ * Matrix.weightedNorm D (p - u) ^ 2)) := by
        have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦
            γ * ⟪z - u, D.toEuclideanLin (z - u)⟫_ℝ) :=
          continuous_const.mul ((continuous_id.sub continuous_const).inner
            ((Matrix.toEuclideanCLM (𝕜 := ℝ) D).continuous.comp
              (continuous_id.sub continuous_const)))
        simpa only [Function.comp_def, Matrix.weightedNorm_sq_of_posSemidef hD_pos.posSemidef] using
          (hcont.tendsto p).comp hw_lim
      have hpu_pos : 0 < γ * Matrix.weightedNorm D (p - u) ^ 2 := by
        refine mul_pos hγ_pos (sq_pos_of_pos (lt_of_le_of_ne
          (Matrix.weightedNorm_nonneg D (p - u)) fun h0 ↦ hu_ne ?_))
        exact (sub_eq_zero.mp ((Matrix.weightedNorm_eq_zero_iff_of_posDef hD_pos).mp h0.symm)).symm
      have hev_hi := (tendsto_order.mp hw_u_lim).1 (γ * Matrix.weightedNorm D (p - u) ^ 2 / 2)
        (half_lt_self hpu_pos)
      have hev_lo := (tendsto_order.mp hg_lim).2 (γ * Matrix.weightedNorm D (p - u) ^ 2 / 2)
        (half_pos hpu_pos)
      obtain ⟨l, hl1, hl2⟩ := (hev_hi.and hev_lo).exists
      exact ⟨l, hl2.le.trans hl1.le⟩
  obtain ⟨l, hl⟩ := hstop_ex
  exact ⟨hg_lim, hw_lim, l, hl,
    mem_inexactProjR_of_frankWolfe_stop (run.w_mem l) (run.z_opt l) hl⟩

/-- Non-degenerate 2D instantiation of `FrankWolfeWeightedRun`: on $C = [0, 1]^2$,
$D = \mathrm{diag}(1, 2) \in \mathcal{D}_2$, $v = (-1, -1) \notin C$, $u = (1, 1) \in C$,
$\gamma = 1/4$, the iterate $w^0 = (1, 0)$ does not satisfy the stopping criterion
($w^0 \notin \mathcal{R}_{C,\gamma}^D(u, v)$), and step $\ell = 1$ yields
$w^1 = (0, 0) = \mathcal{P}_C^D(v) \in \mathcal{R}_{C,\gamma}^D(u, v)$. -/
theorem exists_frankWolfeWeightedRun_witness :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 2))) (D : Matrix (Fin 2) (Fin 2) ℝ)
      (u v : EuclideanSpace ℝ (Fin 2)) (γ : ℝ) (run : FrankWolfeWeightedRun C D v),
      C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧ Bornology.IsBounded C ∧
      D ∈ scaledMatrixSet 2 2 ∧ u ∈ C ∧ v ∉ C ∧ u ≠ exactProj C D v ∧
      0 < γ ∧ γ < 1 / 2 ∧
      run.w 0 ∉ inexactProjR C D γ u v ∧
      run.w 1 ∈ inexactProjR C D γ u v := by
  let C : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i : Fin 2, x i ∈ Icc (0 : ℝ) 1}
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, -1]
  let w0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hC_ne : C.Nonempty := ⟨0, fun i ↦ by fin_cases i <;> simp⟩
  have hC_closed : IsClosed C := by
    have heq : C = ⋂ i : Fin 2, {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x i ∧ x i ≤ 1} := by
      ext x; simp [C]
    rw [heq]
    refine isClosed_iInter fun i ↦ ?_
    have hc := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i
    exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
  have hC_conv : Convex ℝ C := by
    intro x hx y hy a b ha hb hab i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mem_Icc] at hx hy ⊢
    exact ⟨by nlinarith [(hx i).1, (hy i).1], by nlinarith [(hx i).2, (hy i).2]⟩
  have hC_bdd : Bornology.IsBounded C := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨Real.sqrt 2, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have hx0 := hx 0; have hx1 := hx 1
      rw [mem_Icc] at hx0 hx1
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith
    rw [← Real.sqrt_sq (norm_nonneg x)]
    exact Real.sqrt_le_sqrt hsq
  have hD_mem : D ∈ scaledMatrixSet 2 2 := by
    rw [mem_scaledMatrixSet_iff]
    refine ⟨?_, ?_⟩ <;> rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    · refine ⟨Matrix.isHermitian_iff_isSymm.mpr ?_, fun x ↦ ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;> simp [D]
      · simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two, D, Matrix.diagonal_apply]
        norm_num
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    · refine ⟨Matrix.isHermitian_iff_isSymm.mpr ?_, fun x ↦ ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;> simp [D]
      · simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two, D, Matrix.diagonal_apply]
        norm_num
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hw0_mem : w0 ∈ C := fun i ↦ by fin_cases i <;> norm_num [w0]
  have hu_mem : u ∈ C := fun i ↦ by fin_cases i <;> norm_num [u]
  have hv_not : v ∉ C := fun hv ↦ by
    have h0 := (hv 0).1
    norm_num [v] at h0
  have hproj0 : exactProj C D v = 0 := by
    symm
    rw [exactProj_eq_iff_vi (by norm_num) hD_mem hC_ne hC_closed hC_conv]
    refine ⟨fun i ↦ by fin_cases i <;> simp, fun y hy ↦ ?_⟩
    simp only [sub_zero, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, D,
      Matrix.diagonal_apply, v, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    linarith [(hy 0).1, (hy 1).1]
  have hu_ne : u ≠ exactProj C D v := by
    rw [hproj0]
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    norm_num [u] at h0
  let wSeq : ℕ → EuclideanSpace ℝ (Fin 2)
    | 0 => w0
    | _ + 1 => 0
  let zSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let aSeq : ℕ → ℝ
    | 0 => 1
    | _ + 1 => 0
  have hz_ne_w0 : (0 : EuclideanSpace ℝ (Fin 2)) ≠ w0 := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    norm_num [w0] at h0
  let run : FrankWolfeWeightedRun C D v :=
    { w := wSeq
      z := zSeq
      alpha := aSeq
      w_mem := fun l ↦ by
        cases l with
        | zero => exact hw0_mem
        | succ _ => exact fun i ↦ by simp [wSeq]
      z_mem := fun _ i ↦ by simp [zSeq]
      z_opt := fun l y hy ↦ by
        cases l with
        | zero =>
          simp only [wSeq, zSeq, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
            dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
            PiLp.sub_apply, PiLp.zero_apply, D, Matrix.diagonal_apply, w0, v,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          norm_num
          linarith [(hy 0).1, (hy 1).1]
        | succ _ =>
          simp only [wSeq, zSeq, sub_zero, zero_sub, sub_self, inner_zero_right,
            Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
            PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, D,
            Matrix.diagonal_apply, v, PiLp.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          norm_num
          linarith [(hy 0).1, (hy 1).1]
      alpha_eq := fun l ↦ by
        cases l with
        | zero =>
          dsimp only [aSeq, zSeq, wSeq]
          simp only [hz_ne_w0, ↓reduceIte]
          have hpsd := (posDef_of_mem_scaledMatrixSet (by norm_num) hD_mem).posSemidef
          have hnum : -(⟪D.toEuclideanLin (w0 - v), (0 : EuclideanSpace ℝ (Fin 2)) - w0⟫_ℝ) =
              2 := by
            simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
              PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, PiLp.sub_apply,
              PiLp.zero_apply, D, Matrix.diagonal_apply, w0, v, Matrix.cons_val_zero,
              Matrix.cons_val_one]
            norm_num
          have hden : Matrix.weightedNorm D ((0 : EuclideanSpace ℝ (Fin 2)) - w0) ^ 2 = 1 := by
            rw [Matrix.weightedNorm_sq_of_posSemidef hpsd]
            simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
              PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, PiLp.sub_apply,
              PiLp.zero_apply, D, Matrix.diagonal_apply, w0, Matrix.cons_val_zero,
              Matrix.cons_val_one]
            norm_num
          rw [hnum, hden]
          norm_num
        | succ _ => simp [aSeq, zSeq, wSeq]
      w_succ := fun l ↦ by
        cases l with
        | zero =>
          dsimp only [wSeq, zSeq, aSeq]
          ext i; fin_cases i <;> simp [w0]
        | succ _ => simp [wSeq, zSeq, aSeq] }
  have hw0_not : run.w 0 ∉ inexactProjR C D (1 / 4) u v := by
    intro hmem
    have hvi := (mem_inexactProjR_iff.mp hmem).2 0 (fun i ↦ by simp)
    have hlhs : ⟪D.toEuclideanLin (v - run.w 0), (0 : EuclideanSpace ℝ (Fin 2)) - run.w 0⟫_ℝ =
        2 := by
      simp only [run, wSeq, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, PiLp.sub_apply,
        PiLp.zero_apply, D, Matrix.diagonal_apply, w0, v, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      norm_num
    have hpsd := (posDef_of_mem_scaledMatrixSet (by norm_num) hD_mem).posSemidef
    have hrhs : Matrix.weightedNorm D (run.w 0 - u) ^ 2 = 2 := by
      rw [Matrix.weightedNorm_sq_of_posSemidef hpsd]
      simp only [run, wSeq, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, PiLp.sub_apply, D,
        Matrix.diagonal_apply, w0, u, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    rw [hlhs, hrhs] at hvi
    norm_num at hvi
  have hw1_in : run.w 1 ∈ inexactProjR C D (1 / 4) u v := by
    change (0 : EuclideanSpace ℝ (Fin 2)) ∈ inexactProjR C D (1 / 4) u v
    rw [← hproj0]
    exact exactProj_mem_inexactProjR (by norm_num) hD_mem hC_ne hC_closed hC_conv u v (by norm_num)
  exact ⟨C, D, u, v, 1 / 4, run, hC_ne, hC_closed, hC_conv, hC_bdd, hD_mem, hu_mem, hv_not,
    hu_ne, by norm_num, by norm_num, hw0_not, hw1_in⟩

end PracticalCriteria

end Papers.arxiv_2106_04786
