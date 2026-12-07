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
# Counterexamples for Inexact Projection Containment and Subproblem Criteria

Concrete counterexamples on `EuclideanSpace ℝ (Fin n)` satisfying all standing assumptions of
O. P. Ferreira, M. V. Lemes, and L. F. Prudente, *"On the inexact scaled gradient projection
method"* (`arXiv:2106.04786v1`), Section 2.1, proved under standard Lean axioms:

- `counterexample_le_epsi`: for $\mu = 10000$, $D = 10000\,I_2 \in \mathcal{D}_\mu$, and bounded
  nonempty closed convex $C = \{0\} \times [-1/100, 1/100]$, the printed radius bound
  Eq. (10) in Lemma 7 (`SGPMNonMon4Junho2021.tex:269–275`, omitting the $\sqrt{\mu}$ scaling
  factor on $\mathrm{diam}\,C$) fails to imply
  $\{w \in C : \|w - \mathcal{P}_C^D(v)\|_D \le \varepsilon\} \subseteq
  \mathcal{R}_{C,\gamma}^D(u, v)$.
- `counterexample_def_clsc_v_not_mem`: in Section 2.1.1 (`SGPMNonMon4Junho2021.tex:364`), the
  hypothesis $v \notin C$ alone does not imply
  $\|\mathcal{P}_C^D(v) - v\|_D^2 - \|u - v\|_D^2 < 0$ when $u = \mathcal{P}_C^D(v)$, so the
  strict stopping inequality Eq. (14) (`SGPMNonMon4Junho2021.tex:370`) need never hold along
  sequences satisfying Eq. (13) (`SGPMNonMon4Junho2021.tex:362`).
- `counterexample_alg_condG_unweighted`: in Algorithm 1 (`SGPMNonMon4Junho2021.tex:377–398`),
  minimizing the unweighted Euclidean linear oracle Eq. (15) (`SGPMNonMon4Junho2021.tex:382`)
  rather than the $D$-weighted inner product allows termination at $\ell = 0$ with output
  $w^0 \notin \mathcal{R}_{C,\gamma}^D(u, v)$ when $D \in \mathcal{D}_\mu \setminus \{I\}$.

## Main declarations

- `Papers.arxiv_2106_04786.counterexample_le_epsi`,
- `Papers.arxiv_2106_04786.counterexample_def_clsc_v_not_mem`,
- `Papers.arxiv_2106_04786.counterexample_alg_condG_unweighted`.

## Source correspondence

- `SGPMNonMon4Junho2021.tex` (`arXiv:2106.04786v1`), Section 2.1:
  - Lemma 7, Eq. (10) (`SGPMNonMon4Junho2021.tex:269–317`): `counterexample_le_epsi`.
  - Eqs. (13)–(14) (`SGPMNonMon4Junho2021.tex:360–373`): `counterexample_def_clsc_v_not_mem`.
  - Algorithm 1, Eq. (15) (`SGPMNonMon4Junho2021.tex:375–398`):
    `counterexample_alg_condG_unweighted`.

## Formalization Notes

- Lemma 7, Eq. (10) (`SGPMNonMon4Junho2021.tex:269–275`): the sole discrepancy in the printed
  statement is the missing $\sqrt{\mu}$ factor multiplying $\mathrm{diam}\,C$ when bounding
  $D$-weighted distances by Euclidean diameter for $\mu > 1$ (line 290); repaired without
  requiring $\varepsilon < 1$ in `ProjectionContainment.lean`
  (`ball_subset_inexactProjR_of_bounded`).
- Stopping criterion Eq. (14) (`SGPMNonMon4Junho2021.tex:364–370`): requires
  $u \neq \mathcal{P}_C^D(v)$ rather than $v \notin C$.
- Algorithm 1, Eq. (15) (`SGPMNonMon4Junho2021.tex:377–398`): requires the $D$-weighted
  linear oracle $\langle D(w^\ell - v), z - w^\ell \rangle$ when $D$ is not a scalar multiple of
  the identity.
-/

public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2106_04786

private noncomputable def errVec1 (x : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![x]

private noncomputable def errVec2 (x₀ x₁ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x₀, x₁]

private lemma norm_errVec2_eq {x₀ x₁ r : ℝ} (hr : 0 ≤ r) (hsq : x₀ ^ 2 + x₁ ^ 2 = r ^ 2) :
    ‖errVec2 x₀ x₁‖ = r := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [errVec2, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  rw [hsq, Real.sqrt_sq hr]

/-! ### 1. Unscaled Diameter Bound Counterexample -/

/-- On `EuclideanSpace ℝ (Fin 2)` with $\mu = 10000$, $D = 10000\,I_2 \in \mathcal{D}_\mu$,
bounded nonempty closed convex segment $C = \{0\} \times [-1/100, 1/100]$ of Euclidean diameter
$\mathrm{diam}\,C = 1/50$, $v = (-1/10000, 0)$, $u = (0, 1/100) \in C$, $\gamma = 1/4$, and
$\varepsilon = 19/100 < 1$, the unscaled radius bound omitting $\sqrt{\mu}$ on $\mathrm{diam}\,C$
holds strictly, yet $w = (0, 19/10000) \in C$ satisfies
$\|w - \mathcal{P}_C^D(v)\|_D = 19/100 \le \varepsilon$ and
$w \notin \mathcal{R}_{C,\gamma}^D(u, v)$. -/
theorem counterexample_le_epsi :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 2))) (D : Matrix (Fin 2) (Fin 2) ℝ)
      (u v w : EuclideanSpace ℝ (Fin 2)) (γ ε μ : ℝ),
      1 ≤ μ ∧ C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧ Bornology.IsBounded C ∧
      D ∈ scaledMatrixSet 2 μ ∧ u ∈ C ∧ 0 < γ ∧ γ < 1 / 2 ∧
      0 < ε ∧ ε < 1 ∧
      ε < γ * Matrix.weightedNorm D (u - exactProj C D v) ^ 2 /
        (1 - γ + Matrix.weightedNorm D (v - exactProj C D v) +
          2 * γ * Matrix.weightedNorm D (u - exactProj C D v) + Metric.diam C) ∧
      w ∈ C ∧ Matrix.weightedNorm D (w - exactProj C D v) ≤ ε ∧
      w ∉ inexactProjR C D γ u v := by
  let C : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 = 0 ∧ x 1 ∈ Icc (-1 / 100 : ℝ) (1 / 100)}
  let D : Matrix (Fin 2) (Fin 2) ℝ := (10000 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let u : EuclideanSpace ℝ (Fin 2) := errVec2 0 (1 / 100)
  let v : EuclideanSpace ℝ (Fin 2) := errVec2 (-1 / 10000) 0
  let w : EuclideanSpace ℝ (Fin 2) := errVec2 0 (19 / 10000)
  let γ : ℝ := 1 / 4
  let ε : ℝ := 19 / 100
  let μ : ℝ := 10000
  have hC_ne : C.Nonempty := ⟨0, rfl, by norm_num⟩
  have hC_closed : IsClosed C := by
    have heq : C = {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0} ∩
        ({x | -1 / 100 ≤ x 1} ∩ {x | x 1 ≤ 1 / 100}) := by
      ext x; simp [C, mem_Icc]
    rw [heq]
    have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := PiLp.continuous_apply 2 _ 0
    have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) := PiLp.continuous_apply 2 _ 1
    exact (isClosed_eq hc0 continuous_const).inter
      ((isClosed_le continuous_const hc1).inter (isClosed_le hc1 continuous_const))
  have hC_conv : Convex ℝ C := by
    intro x hx y hy a b ha hb hab
    refine ⟨by simp [hx.1, hy.1], ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mem_Icc]
    have hx1 := hx.2; have hy1 := hy.2
    rw [mem_Icc] at hx1 hy1
    exact ⟨by nlinarith, by nlinarith⟩
  have hC_bdd : Bornology.IsBounded C := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1 / 100, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hx.1, norm_zero, zero_pow two_ne_zero,
        zero_add, Real.norm_eq_abs, sq_abs]
      have hx1 := hx.2
      rw [mem_Icc] at hx1
      nlinarith
    rw [← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 100)]
    exact Real.sqrt_le_sqrt hsq
  have hD_mem : D ∈ scaledMatrixSet 2 μ := by
    rw [mem_scaledMatrixSet_iff]
    refine ⟨?_, ?_⟩ <;> rw [Matrix.le_iff, ← sub_smul]
    · exact Matrix.PosSemidef.one.smul (by norm_num [μ])
    · exact Matrix.PosSemidef.one.smul (by norm_num [μ])
  have hp : exactProj C D v = 0 := by
    symm
    rw [exactProj_eq_iff_vi (by norm_num) hD_mem hC_ne hC_closed hC_conv]
    refine ⟨⟨rfl, by norm_num⟩, fun y hy ↦ ?_⟩
    simp only [D, sub_zero, map_smul, Matrix.toEuclideanLin, Matrix.toLpLin_one,
      LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_left]
    have hdot : ⟪v, y⟫_ℝ = 0 := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, v, errVec2,
        hy.1]
      norm_num
    rw [hdot, mul_zero]
  have hwn : ∀ x : EuclideanSpace ℝ (Fin 2), Matrix.weightedNorm D x = 100 * ‖x‖ := fun x ↦ by
    have hid : D = (10000 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl
    rw [hid, Matrix.weightedNorm_smul_pos (by norm_num : (0 : ℝ) < 10000),
      Matrix.weightedNorm_one, show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hwn_u : Matrix.weightedNorm D (u - exactProj C D v) = 1 := by
    rw [hp, sub_zero, hwn, norm_errVec2_eq (r := 1 / 100) (by norm_num) (by norm_num)]
    norm_num
  have hwn_v : Matrix.weightedNorm D (v - exactProj C D v) = 1 / 100 := by
    rw [hp, sub_zero, hwn, norm_errVec2_eq (r := 1 / 10000) (by norm_num) (by norm_num)]
    norm_num
  have hwn_w : Matrix.weightedNorm D (w - exactProj C D v) = 19 / 100 := by
    rw [hp, sub_zero, hwn, norm_errVec2_eq (r := 19 / 10000) (by norm_num) (by norm_num)]
    norm_num
  have hdiam : Metric.diam C ≤ 1 / 50 := by
    refine Metric.diam_le_of_forall_dist_le (by norm_num) fun x hx y hy ↦ ?_
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, hx.1, hy.1, sub_self, norm_zero, zero_pow two_ne_zero, zero_add,
      Real.norm_eq_abs, sq_abs]
    have hx1 := hx.2; have hy1 := hy.2
    rw [mem_Icc] at hx1 hy1
    have hdiff : |x 1 - y 1| ≤ 1 / 50 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    rw [← sq_abs, Real.sqrt_sq (abs_nonneg _)]
    exact hdiff
  have hε_lt : ε < γ * Matrix.weightedNorm D (u - exactProj C D v) ^ 2 /
      (1 - γ + Matrix.weightedNorm D (v - exactProj C D v) +
        2 * γ * Matrix.weightedNorm D (u - exactProj C D v) + Metric.diam C) := by
    rw [hwn_u, hwn_v]
    have hden_pos : 0 < 1 - γ + (1 / 100 : ℝ) + 2 * γ * 1 + Metric.diam C := by
      linarith [Metric.diam_nonneg (s := C)]
    rw [lt_div_iff₀ hden_pos]
    dsimp only [γ, ε]
    linarith [hdiam]
  have hw_not : w ∉ inexactProjR C D γ u v := by
    intro hmem
    let z : EuclideanSpace ℝ (Fin 2) := errVec2 0 (-1 / 100)
    have hz_mem : z ∈ C := ⟨rfl, by norm_num [z, errVec2]⟩
    have hvi := (mem_inexactProjR_iff.mp hmem).2 z hz_mem
    have hsub_wu : w - u = errVec2 0 (-81 / 10000) := by
      ext i; fin_cases i <;> norm_num [w, u, errVec2]
    have hwu : Matrix.weightedNorm D (w - u) = 81 / 100 := by
      rw [hwn, hsub_wu, norm_errVec2_eq (r := 81 / 10000) (by norm_num) (by norm_num)]
      norm_num
    have hlhs : ⟪D.toEuclideanLin (v - w), z - w⟫_ℝ = 2261 / 10000 := by
      simp only [D, map_smul, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.smul_apply,
        LinearMap.id_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
        PiLp.sub_apply, v, w, z, errVec2, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    rw [hlhs, hwu] at hvi
    norm_num [γ] at hvi
  exact ⟨C, D, u, v, w, γ, ε, μ, by norm_num [μ], hC_ne, hC_closed, hC_conv, hC_bdd, hD_mem,
    ⟨rfl, by norm_num [u, errVec2]⟩, by norm_num [γ], by norm_num [γ], by norm_num [ε],
    by norm_num [ε], hε_lt, ⟨rfl, by norm_num [w, errVec2]⟩, hwn_w.le, hw_not⟩

/-! ### 2. Subproblem Stopping Criteria Counterexamples -/

/-- On `EuclideanSpace ℝ (Fin 1)` with $D = I_1 \in \mathcal{D}_1$, $C = [0, 1]$,
$v = -1 \notin C$, $u = 0 = \mathcal{P}_C^D(v) \in C$, $\zeta = 1/2$, and constant sequences
$c_\ell = 1 = \|\mathcal{P}_C^D(v) - v\|_D^2$ and $w^\ell = 0 = \mathcal{P}_C^D(v) \in C$, the
hypothesis $v \notin C$ alone does not ensure that the strict quadratic-gap stopping inequality
$\|w^\ell - v\|_D^2 - \|u - v\|_D^2 < \zeta (c_\ell - \|u - v\|_D^2)$ ever holds, because both
sides vanish identically when $u = \mathcal{P}_C^D(v)$. -/
theorem counterexample_def_clsc_v_not_mem :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 1))) (D : Matrix (Fin 1) (Fin 1) ℝ)
      (u v : EuclideanSpace ℝ (Fin 1)) (ζ : ℝ) (c : ℕ → ℝ) (w : ℕ → EuclideanSpace ℝ (Fin 1)),
      C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧ D ∈ scaledMatrixSet 1 1 ∧
      u ∈ C ∧ v ∉ C ∧ 0 < ζ ∧ ζ < 1 ∧
      (∀ l, c l ≤ Matrix.weightedNorm D (exactProj C D v - v) ^ 2) ∧
      Tendsto c atTop (𝓝 (Matrix.weightedNorm D (exactProj C D v - v) ^ 2)) ∧
      (∀ l, w l ∈ C) ∧ Tendsto w atTop (𝓝 (exactProj C D v)) ∧
      ∀ l, ¬ (Matrix.weightedNorm D (w l - v) ^ 2 - Matrix.weightedNorm D (u - v) ^ 2 <
        ζ * (c l - Matrix.weightedNorm D (u - v) ^ 2)) := by
  let C : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Icc (0 : ℝ) 1}
  let D : Matrix (Fin 1) (Fin 1) ℝ := 1
  let u : EuclideanSpace ℝ (Fin 1) := 0
  let v : EuclideanSpace ℝ (Fin 1) := errVec1 (-1)
  have hC_ne : C.Nonempty := ⟨0, by simp [C]⟩
  have hC_closed : IsClosed C := by
    have heq : C = {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0} ∩ {x | x 0 ≤ 1} := by
      ext x; simp [C, mem_Icc]
    rw [heq]
    have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) := PiLp.continuous_apply 2 _ 0
    exact (isClosed_le continuous_const hc0).inter (isClosed_le hc0 continuous_const)
  have hC_conv : Convex ℝ C := by
    intro x hx y hy a b ha hb hab
    change (a • x + b • y) 0 ∈ Icc (0 : ℝ) 1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hx0 : 0 ≤ x 0 ∧ x 0 ≤ 1 := hx
    have hy0 : 0 ≤ y 0 ∧ y 0 ≤ 1 := hy
    exact ⟨by nlinarith, by nlinarith⟩
  have hD_mem : D ∈ scaledMatrixSet 1 1 := one_mem_scaledMatrixSet le_rfl
  have hp : exactProj C D v = 0 := by
    symm
    rw [exactProj_eq_iff_vi le_rfl hD_mem hC_ne hC_closed hC_conv]
    refine ⟨by simp [C], fun y hy ↦ ?_⟩
    simp only [D, sub_zero, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_one, v, errVec1,
      Matrix.cons_val_zero]
    have hy0 := (hy : y 0 ∈ Icc (0 : ℝ) 1).1
    linarith
  have hv_not : v ∉ C := by
    intro hv
    have h0 := (hv : v 0 ∈ Icc (0 : ℝ) 1).1
    norm_num [v, errVec1] at h0
  have hnv : ‖v‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg v), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp [v, errVec1]
  refine ⟨C, D, u, v, 1 / 2, fun _ ↦ 1, fun _ ↦ 0, hC_ne, hC_closed, hC_conv, hD_mem,
    by simp [C, u], hv_not, by norm_num, by norm_num, ?_, ?_, fun _ ↦ by simp [C], ?_, ?_⟩
  · intro _
    dsimp only
    rw [hp, zero_sub, Matrix.weightedNorm_neg, Matrix.weightedNorm_one, hnv, one_pow]
  · rw [hp, zero_sub, Matrix.weightedNorm_neg, Matrix.weightedNorm_one, hnv, one_pow]
    exact tendsto_const_nhds
  · rw [hp]
    exact tendsto_const_nhds
  · intro _
    dsimp only [u, D]
    rw [zero_sub, Matrix.weightedNorm_neg, Matrix.weightedNorm_one, hnv, one_pow]
    norm_num

/-- On `EuclideanSpace ℝ (Fin 2)` with $D = \mathrm{diag}(1, 2) \in \mathcal{D}_2$, compact convex
unit simplex $C = \{(x_0, x_1) : x_0 \ge 0,\ x_1 \ge 0,\ x_0 + x_1 = 1\}$, $v = 0$,
$u = w_0 = z_0 = (1/2, 1/2) \in C$, and $\gamma = 1/4$, the point $z_0$ minimizes the unweighted
Euclidean linear objective $z \mapsto \langle w_0 - v, z - w_0 \rangle$ over $C$ with optimal
value $0 \le \gamma \|w_0 - u\|_D^2$, yet $w_0 \notin \mathcal{R}_{C,\gamma}^D(u, v)$ because
$y = (1, 0) \in C$ gives $\langle D(v - w_0), y - w_0 \rangle = 1/4 > 0$. -/
theorem counterexample_alg_condG_unweighted :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 2))) (D : Matrix (Fin 2) (Fin 2) ℝ)
      (u v w₀ z₀ : EuclideanSpace ℝ (Fin 2)) (γ : ℝ),
      C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧ Bornology.IsBounded C ∧
      D ∈ scaledMatrixSet 2 2 ∧ u ∈ C ∧ w₀ ∈ C ∧ z₀ ∈ C ∧ 0 < γ ∧ γ < 1 / 2 ∧
      (∀ z ∈ C, ⟪w₀ - v, z₀ - w₀⟫_ℝ ≤ ⟪w₀ - v, z - w₀⟫_ℝ) ∧
      -(⟪w₀ - v, z₀ - w₀⟫_ℝ) ≤ γ * Matrix.weightedNorm D (w₀ - u) ^ 2 ∧
      w₀ ∉ inexactProjR C D γ u v := by
  let C : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 = 1}
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let u : EuclideanSpace ℝ (Fin 2) := errVec2 (1 / 2) (1 / 2)
  let v : EuclideanSpace ℝ (Fin 2) := 0
  let w₀ : EuclideanSpace ℝ (Fin 2) := u
  let z₀ : EuclideanSpace ℝ (Fin 2) := errVec2 (1 / 2) (1 / 2)
  have hC_ne : C.Nonempty := ⟨u, by norm_num [C, u, errVec2]⟩
  have hC_closed : IsClosed C := by
    have heq : C = ({x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0} ∩ {x | 0 ≤ x 1}) ∩
        {x | x 0 + x 1 = 1} := by
      ext x; simp [C, and_assoc]
    rw [heq]
    have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := PiLp.continuous_apply 2 _ 0
    have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) := PiLp.continuous_apply 2 _ 1
    exact ((isClosed_le continuous_const hc0).inter (isClosed_le continuous_const hc1)).inter
      (isClosed_eq (hc0.add hc1) continuous_const)
  have hC_conv : Convex ℝ C := by
    intro x hx y hy a b ha hb hab
    change 0 ≤ (a • x + b • y) 0 ∧ 0 ≤ (a • x + b • y) 1 ∧
      (a • x + b • y) 0 + (a • x + b • y) 1 = 1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2.1, hy.2.1],
      by nlinarith [hx.2.2, hy.2.2]⟩
  have hC_bdd : Bornology.IsBounded C := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs]
      nlinarith [hx.1, hx.2.1, hx.2.2]
    rw [← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_one]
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
  have horacle : ∀ z ∈ C, ⟪w₀ - v, z₀ - w₀⟫_ℝ ≤ ⟪w₀ - v, z - w₀⟫_ℝ := fun z hz ↦ by
    have h1 : ⟪w₀ - v, z₀ - w₀⟫_ℝ = 0 := by simp [w₀, z₀, u, v]
    have h2 : ⟪w₀ - v, z - w₀⟫_ℝ = 0 := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
        PiLp.sub_apply, PiLp.zero_apply, v, w₀, u, errVec2, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      have hsum := hz.2.2
      linarith
    linarith
  have hstop : -(⟪w₀ - v, z₀ - w₀⟫_ℝ) ≤ (1 / 4 : ℝ) * Matrix.weightedNorm D (w₀ - u) ^ 2 := by
    simp [w₀, z₀, u]
  have hw_not : w₀ ∉ inexactProjR C D (1 / 4) u v := by
    intro hmem
    let y : EuclideanSpace ℝ (Fin 2) := errVec2 1 0
    have hy : y ∈ C := by norm_num [C, y, errVec2]
    have hvi := (mem_inexactProjR_iff.mp hmem).2 y hy
    have hlhs : ⟪D.toEuclideanLin (v - w₀), y - w₀⟫_ℝ = 1 / 4 := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, PiLp.sub_apply,
        PiLp.zero_apply, D, Matrix.diagonal_apply, v, w₀, u, y, errVec2, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      norm_num
    have hrhs : (1 / 4 : ℝ) * Matrix.weightedNorm D (w₀ - u) ^ 2 = 0 := by simp [w₀]
    linarith
  exact ⟨C, D, u, v, w₀, z₀, 1 / 4, hC_ne, hC_closed, hC_conv, hC_bdd, hD_mem,
    by norm_num [C, u, errVec2], by norm_num [C, w₀, u, errVec2],
    by norm_num [C, z₀, errVec2], by norm_num, by norm_num, horacle, hstop, hw_not⟩

end Papers.arxiv_2106_04786
