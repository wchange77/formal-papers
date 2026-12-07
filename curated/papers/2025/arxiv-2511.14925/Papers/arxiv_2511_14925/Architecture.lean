module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changhong Mou, Yeyu Zhang, Xuewen Zhu, Qiao
   Zhuang, "PAS-Net: Physics-informed Adaptive Scale Deep Operator Network", arXiv:2511.14925
   (v1), https://arxiv.org/abs/2511.14925. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.DeepOperator.Defs

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# PAS-Net Architecture, Adaptive Scale Embeddings, Losses, and Benchmark PDEs

This module formalizes the definitions and structural properties of the Physics-informed Adaptive
Scale Deep Operator Network (PAS-Net) from Sections 2.1–2.4 and Section 3 of
`arXiv:2511.14925v1`:

1. **Evolution PDE residuals and benchmark PDE operators**: general evolution PDE residual
   $\partial_t u + \mathcal{L}_\varepsilon(u) + \mathcal{N}(u) - f$ together with the 1D viscous
   Burgers, 1D nonlinear diffusion–reaction, and 2D eikonal equation residuals and signed distance
   function.
2. **Adaptive scale embeddings ($\Psi_\Gamma$, $\Psi$, $\phi_\varepsilon$)**: multi-scale and
   single-scale spatial coordinate augmentations around a reference point $\mathbf{x}_c$ with
   scale $\epsilon > 0$ and exponents $\gamma_1, \dots, \gamma_\Gamma \in \mathbb{R}$, center
   vanishing, continuity, and $C^\infty$ smoothness.
3. **DeepONet, PI-DeepONet, and PAS-Net realizations**: scalar DeepONet evaluation with bias $b_0$,
   adaptive-scale trunk composition, PAS-Net operator evaluation, exact reduction to standard
   PI-DeepONet when adaptive-scale input weights vanish, $C^\infty$ smoothness under `Real.tanh`,
   and exact parameter counts for the benchmark network architectures.
4. **Empirical losses, evaluation metrics, and steep-gradient benchmark target**: population and
   solver data losses, weighted PI-DeepONet / PAS-Net loss, spatiotemporal discrete $L^2$ error
   $\mathcal{E}_{L^2}$, ensemble mean $\overline{\mathcal{E}}_{L^2}$, ensemble sample standard
   deviation $\sigma_{\mathcal{E}_{L^2}}$, and the steep-gradient 1D target function.

## Main declarations

- `Papers.arxiv_2511_14925.evolutionPdeResidual`,
  `Papers.arxiv_2511_14925.burgersPdeResidual`,
  `Papers.arxiv_2511_14925.diffusionReactionPdeResidual`,
  `Papers.arxiv_2511_14925.eikonalPdeResidual`,
  `Papers.arxiv_2511_14925.eikonalSignedDistance`.
- `Papers.arxiv_2511_14925.adaptiveScaleComponent`,
  `Papers.arxiv_2511_14925.multiScaleEmbedding`,
  `Papers.arxiv_2511_14925.singleScaleEmbedding`,
  `Papers.arxiv_2511_14925.inverseScaleFeatureMap`.
- `Papers.arxiv_2511_14925.deepONetScalarEval`,
  `Papers.arxiv_2511_14925.pasNetTrunkEval`,
  `Papers.arxiv_2511_14925.pasNetScalarEval`,
  `Papers.arxiv_2511_14925.pasNetScalarEval_eq_deepONetScalarEval_of_invariant`.
- `Papers.arxiv_2511_14925.empiricalPopulationDataLoss`,
  `Papers.arxiv_2511_14925.empiricalSolverDataLoss`,
  `Papers.arxiv_2511_14925.physicsInformedOperatorLoss`,
  `Papers.arxiv_2511_14925.spatiotemporalL2Error`,
  `Papers.arxiv_2511_14925.ensembleMeanL2Error`,
  `Papers.arxiv_2511_14925.ensembleStdL2Error`,
  `Papers.arxiv_2511_14925.steepTransitionTarget`.

## Source correspondence

From `main.tex` (`arXiv:2511.14925v1`):

- Section 2.1 (`main.tex:176-188`): `evolutionPdeResidual`.
- Section 2.2 (`main.tex:189-249`): `deepONetScalarEval`,
  `empiricalPopulationDataLoss`, `empiricalSolverDataLoss`, `physicsInformedOperatorLoss`.
- Section 2.3 (`main.tex:250-332`): `adaptiveScaleComponent`,
  `multiScaleEmbedding`, `singleScaleEmbedding`, `inverseScaleFeatureMap`.
- Section 2.3.2 (`main.tex:552-559`): `steepTransitionTarget`.
- Section 2.4 (`main.tex:605-634`): `pasNetTrunkEval`,
  `pasNetScalarEval`, `pasNetSingleScaleEval`.
- Section 3 (`main.tex:740-1212`):
  `burgersPdeResidual`, `diffusionReactionPdeResidual`, `eikonalPdeResidual`,
  `eikonalSignedDistance`, `spatiotemporalL2Error`, `ensembleMeanL2Error`, `ensembleStdL2Error`.

## Formalization notes

No discrepancies in the architectural and metric definitions recorded here; see
`README.md#formalization-notes` for spectral counterexamples to Propositions 2 and 3 of
`arXiv:2511.14925v1`.
-/

public section

namespace Papers.arxiv_2511_14925

open DeepOperator NeuralNetwork

/-! ### Evolution PDE Residuals and Benchmark PDEs -/

section PDEResiduals

/-- General evolution PDE residual $\partial_t u + \mathcal{L}_\varepsilon(u) + \mathcal{N}(u) - f$
at $(\mathbf{x}, t) \in \mathbb{R}^d \times \mathbb{R}$, combining the concrete partial time
derivative `deriv (fun s ↦ u (p.1, s)) p.2` with a parameterized spatial linear operator
$\mathcal{L}_\varepsilon$, a nonlinear operator $\mathcal{N}$, and a forcing function $f$. -/
noncomputable def evolutionPdeResidual {d : ℕ}
    (linOp : ℝ → (EuclideanSpace ℝ (Fin d) × ℝ → ℝ) → EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (nonlinOp : (EuclideanSpace ℝ (Fin d) × ℝ → ℝ) → EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) (ε : ℝ)
    (u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) (p : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  deriv (fun s ↦ u (p.1, s)) p.2 + linOp ε u p + nonlinOp u p - f p

lemma evolutionPdeResidual_def {d : ℕ}
    (linOp : ℝ → (EuclideanSpace ℝ (Fin d) × ℝ → ℝ) → EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (nonlinOp : (EuclideanSpace ℝ (Fin d) × ℝ → ℝ) → EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) (ε : ℝ)
    (u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    evolutionPdeResidual linOp nonlinOp f ε u p =
      deriv (fun s ↦ u (p.1, s)) p.2 + linOp ε u p + nonlinOp u p - f p := by
  unfold evolutionPdeResidual; rfl

/-- One-dimensional viscous Burgers equation residual
$\partial_t u(x, t) + u(x, t)\,\partial_x u(x, t) - \nu\,\partial_{xx} u(x, t)$
for viscosity $\nu \in \mathbb{R}$. -/
noncomputable def burgersPdeResidual (ν : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ u x s) t + u x t * deriv (fun y ↦ u y t) x -
    ν * deriv (deriv (fun y ↦ u y t)) x

lemma burgersPdeResidual_def (ν : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    burgersPdeResidual ν u x t =
      deriv (fun s ↦ u x s) t + u x t * deriv (fun y ↦ u y t) x -
        ν * deriv (deriv (fun y ↦ u y t)) x := by
  unfold burgersPdeResidual; rfl

/-- The 1D viscous Burgers residual is a specialization of `evolutionPdeResidual` on
`EuclideanSpace ℝ (Fin 1) × ℝ` with $\mathcal{L}_\nu(u) = -\nu\,\partial_{xx} u$,
$\mathcal{N}(u) = u\,\partial_x u$, and zero external forcing. -/
theorem burgersPdeResidual_eq_evolutionPdeResidual (ν : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    burgersPdeResidual ν u x t =
      evolutionPdeResidual (d := 1)
        (fun ε v p ↦ -ε * deriv (deriv (fun y ↦ v (WithLp.toLp 2 ![y], p.2))) (p.1 0))
        (fun v p ↦ v p * deriv (fun y ↦ v (WithLp.toLp 2 ![y], p.2)) (p.1 0))
        (fun _ ↦ 0) ν (fun p ↦ u (p.1 0) p.2) (WithLp.toLp 2 ![x], t) := by
  simp only [burgersPdeResidual_def, evolutionPdeResidual_def, Matrix.cons_val_zero, sub_zero]
  ring

/-- One-dimensional nonlinear diffusion–reaction equation residual
$\partial_t u(x, t) - \nu\,\partial_{xx} u(x, t) - k\,u(x, t)^2 - f(x)$
with diffusion coefficient $\nu$, reaction rate $k$, and spatial forcing $f$. -/
noncomputable def diffusionReactionPdeResidual (ν k : ℝ) (f : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ u x s) t - ν * deriv (deriv (fun y ↦ u y t)) x - k * (u x t) ^ 2 - f x

lemma diffusionReactionPdeResidual_def (ν k : ℝ) (f : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    diffusionReactionPdeResidual ν k f u x t =
      deriv (fun s ↦ u x s) t - ν * deriv (deriv (fun y ↦ u y t)) x -
        k * (u x t) ^ 2 - f x := by
  unfold diffusionReactionPdeResidual; rfl

/-- The 1D diffusion–reaction residual is a specialization of `evolutionPdeResidual` on
`EuclideanSpace ℝ (Fin 1) × ℝ` with $\mathcal{L}_\nu(u) = -\nu\,\partial_{xx} u$,
$\mathcal{N}(u) = -k\,u^2$, and spatial forcing $f(x)$. -/
theorem diffusionReactionPdeResidual_eq_evolutionPdeResidual (ν k : ℝ) (f : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    diffusionReactionPdeResidual ν k f u x t =
      evolutionPdeResidual (d := 1)
        (fun ε v p ↦ -ε * deriv (deriv (fun y ↦ v (WithLp.toLp 2 ![y], p.2))) (p.1 0))
        (fun v p ↦ -k * (v p) ^ 2)
        (fun p ↦ f (p.1 0)) ν (fun p ↦ u (p.1 0) p.2) (WithLp.toLp 2 ![x], t) := by
  simp only [diffusionReactionPdeResidual_def, evolutionPdeResidual_def, Matrix.cons_val_zero]
  ring

/-- Initial condition residual $u(x, 0) - u_0(x)$ for 1D evolution PDEs (`main.tex:184`,
`main.tex:750`). -/
def initialConditionResidual (u : ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) (x : ℝ) : ℝ :=
  u x 0 - u₀ x

/-- Periodic boundary conditions $u(0, t) = u(1, t)$ and $\partial_x u(0, t) = \partial_x u(1, t)$
for the 1D Burgers equation on $(0, 1) \times (0, 1]$ (`main.tex:752-753`). -/
noncomputable def burgersPeriodicBC (u : ℝ → ℝ → ℝ) (t : ℝ) : Prop :=
  u 0 t = u 1 t ∧ deriv (fun y ↦ u y t) 0 = deriv (fun y ↦ u y t) 1

/-- Two-dimensional eikonal equation residual $\|\nabla u(\mathbf{x})\|_2 - 1$ at
$\mathbf{x} \in \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ 2)$, expressed using the
Fréchet derivative `fderiv ℝ u x`. -/
noncomputable def eikonalPdeResidual (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖fderiv ℝ u x‖ - 1

lemma eikonalPdeResidual_def (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    eikonalPdeResidual u x = ‖fderiv ℝ u x‖ - 1 := by
  unfold eikonalPdeResidual; rfl

/-- Signed distance function $u(\mathbf{x})$ associated with a domain $\Omega \subset \mathbb{R}^2$
and boundary set $\partial\Omega$: equal to
$\inf_{\mathbf{y} \in \partial\Omega} \|\mathbf{x} - \mathbf{y}\|$ inside $\Omega$ and
$-\inf_{\mathbf{y} \in \partial\Omega} \|\mathbf{x} - \mathbf{y}\|$ outside $\Omega$. -/
noncomputable def eikonalSignedDistance (Ω bdry : Set (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  by
    classical
    exact if x ∈ Ω then Metric.infDist x bdry else -Metric.infDist x bdry

/-- On the boundary set $\partial\Omega$, the signed distance function vanishes identically. -/
theorem eikonalSignedDistance_eq_zero_of_mem_bdry
    {Ω bdry : Set (EuclideanSpace ℝ (Fin 2))} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ bdry) :
    eikonalSignedDistance Ω bdry x = 0 := by
  classical
  simp only [eikonalSignedDistance, Metric.infDist_zero_of_mem hx, neg_zero, ite_self]

/-- Inside the domain $\Omega$, the signed distance function is nonnegative. -/
theorem eikonalSignedDistance_nonneg_of_mem
    {Ω bdry : Set (EuclideanSpace ℝ (Fin 2))} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Ω) :
    0 ≤ eikonalSignedDistance Ω bdry x := by
  classical
  simp only [eikonalSignedDistance, hx, ↓reduceIte, Metric.infDist_nonneg]

/-- Outside the domain $\Omega$, the signed distance function is nonpositive. -/
theorem eikonalSignedDistance_nonpos_of_notMem
    {Ω bdry : Set (EuclideanSpace ℝ (Fin 2))} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ Ω) :
    eikonalSignedDistance Ω bdry x ≤ 0 := by
  classical
  simp only [eikonalSignedDistance, hx, ↓reduceIte, neg_nonpos, Metric.infDist_nonneg]

/-- Exact signed distance function $u(\mathbf{x}) = r - \|\mathbf{x}\|_2$ for a circular boundary
$\partial\Omega = \{\mathbf{y} \in \mathbb{R}^2 : \|\mathbf{y}\|_2 = r\}$ of radius $r > 0$
(`main.tex:1069-1083`). -/
theorem eikonalSignedDistance_ball {r : ℝ} (hr : 0 < r)
    (x : EuclideanSpace ℝ (Fin 2)) :
    eikonalSignedDistance (Metric.ball 0 r) (Metric.sphere 0 r) x = r - ‖x‖ := by
  classical
  have hne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r).Nonempty := by
    refine ⟨WithLp.toLp 2 ![r, 0], ?_⟩
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq hr.le]
  have hdist : Metric.infDist x (Metric.sphere 0 r) = |r - ‖x‖| := by
    refine le_antisymm ?_ ?_
    · by_cases hx0 : x = 0
      · subst hx0
        have hmem : WithLp.toLp 2 ![r, 0] ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r := by
          simp [EuclideanSpace.norm_eq, Real.sqrt_sq hr.le]
        have hle := Metric.infDist_le_dist_of_mem (x := (0 : EuclideanSpace ℝ (Fin 2))) hmem
        simpa [EuclideanSpace.norm_eq, Real.sqrt_sq hr.le, abs_of_pos hr] using hle
      · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        let y : EuclideanSpace ℝ (Fin 2) := (r / ‖x‖) • x
        have hy_mem : y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r := by
          simp only [Metric.mem_sphere, dist_zero_right, y, norm_smul, Real.norm_eq_abs,
            abs_of_pos (div_pos hr hnorm_pos)]
          field_simp [hnorm_pos.ne']
        have hle := Metric.infDist_le_dist_of_mem (x := x) hy_mem
        have hxy : dist x y = |r - ‖x‖| := by
          rw [dist_eq_norm]
          have hsub : x - y = (1 - r / ‖x‖) • x := by
            simp only [y, sub_smul, one_smul]
          rw [hsub, norm_smul, Real.norm_eq_abs, abs_sub_comm]
          have hmul : |r / ‖x‖ - 1| * ‖x‖ = |(r / ‖x‖ - 1) * ‖x‖| := by
            rw [abs_mul, abs_of_pos hnorm_pos]
          rw [hmul]
          congr 1
          field_simp [hnorm_pos.ne']
        rwa [hxy] at hle
    · rw [Metric.le_infDist hne]
      intro y hy
      rw [Metric.mem_sphere, dist_zero_right] at hy
      rw [dist_eq_norm, abs_le]
      constructor
      · have htri : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := norm_le_norm_add_norm_sub' x y
        linarith
      · have htri : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
          simpa [norm_sub_rev] using norm_le_norm_add_norm_sub' y x
        linarith
  simp only [eikonalSignedDistance, Metric.mem_ball, dist_zero_right, hdist]
  split_ifs with hlt
  · exact abs_of_pos (sub_pos.mpr hlt)
  · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt hlt))]
    ring

/-- The circular signed distance function $u(\mathbf{x}) = r - \|\mathbf{x}\|_2$ solves the
2D eikonal equation $\|\nabla u(\mathbf{x})\|_2 - 1 = 0$ at every $\mathbf{x} \neq \mathbf{0}$
(`main.tex:1062-1078`). -/
theorem eikonalPdeResidual_signedDistance_ball {r : ℝ} (hr : 0 < r)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    eikonalPdeResidual (eikonalSignedDistance (Metric.ball 0 r) (Metric.sphere 0 r)) x = 0 := by
  have hfun : eikonalSignedDistance (Metric.ball 0 r) (Metric.sphere 0 r) =
      fun y : EuclideanSpace ℝ (Fin 2) ↦ r - ‖y‖ :=
    funext (eikonalSignedDistance_ball hr)
  rw [eikonalPdeResidual_def, hfun]
  have hsq_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ x) x := by
    rw [hasFDerivAt_iff_tendsto]
    have hrem : ∀ y : EuclideanSpace ℝ (Fin 2),
        ‖y‖ ^ 2 - ‖x‖ ^ 2 - ((2 : ℝ) • innerSL ℝ x) (y - x) = ‖y - x‖ ^ 2 := by
      intro y
      have hsub := norm_sub_sq_real y x
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
      rw [inner_sub_right, real_inner_comm y x, real_inner_self_eq_norm_sq]
      linarith
    have hlim : Filter.Tendsto (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - x‖⁻¹ * ‖y - x‖ ^ 2)
        (nhds x) (nhds 0) := by
      have hsimpl : ∀ y : EuclideanSpace ℝ (Fin 2), ‖y - x‖⁻¹ * ‖y - x‖ ^ 2 = ‖y - x‖ := by
        intro y
        by_cases hy : y = x
        · subst hy; simp
        · have hpos : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy)
          field_simp [hpos]
      simp_rw [hsimpl]
      simpa using
        (Filter.Tendsto.sub (Filter.tendsto_id (x := nhds x)) (tendsto_const_nhds (x := x))).norm
    refine hlim.congr fun y ↦ ?_
    rw [hrem y, Real.norm_of_nonneg (sq_nonneg _)]
  have hnorm_eq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖) =
      fun y : EuclideanSpace ℝ (Fin 2) ↦ (‖y‖ ^ 2) ^ (1 / 2 : ℝ) :=
    funext fun y ↦ by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg y)]
  have hnorm_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖)
      (((1 / 2 : ℝ) * (‖x‖ ^ 2) ^ ((1 / 2 : ℝ) - 1)) • ((2 : ℝ) • innerSL ℝ x)) x := by
    rw [hnorm_eq]
    have hc := ((hasDerivAt_id (‖x‖ ^ 2)).rpow_const (p := (1 / 2 : ℝ))
      (Or.inl (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)))).comp_hasFDerivAt x hsq_fd
    simpa [Function.comp_def, one_mul] using hc
  have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ r - ‖y‖)
      (-(((1 / 2 : ℝ) * (‖x‖ ^ 2) ^ ((1 / 2 : ℝ) - 1)) • ((2 : ℝ) • innerSL ℝ x))) x :=
    hnorm_fd.const_sub r
  have hpow_val : (‖x‖ ^ 2) ^ ((1 / 2 : ℝ) - 1) = ‖x‖⁻¹ := by
    have hexp : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
    rw [hexp, Real.rpow_neg (sq_nonneg _), ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg x)]
  rw [hd.fderiv, norm_neg, norm_smul, norm_smul, hpow_val, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < (1 / 2 : ℝ) * ‖x‖⁻¹),
    abs_of_pos (by norm_num : (0 : ℝ) < 2), innerSL_apply_norm]
  have hmul_one : (1 / 2 : ℝ) * ‖x‖⁻¹ * (2 * ‖x‖) = 1 := by
    have hnorm_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    field_simp [hnorm_ne]
  rw [hmul_one, sub_self]

end PDEResiduals

/-! ### Adaptive Scale Feature Embeddings -/

section AdaptiveScale

variable {d Γ : ℕ}

/-- Single adaptive-scale displacement component $\epsilon^\gamma (\mathbf{x} - \mathbf{x}_c)$
around a reference point $\mathbf{x}_c \in \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ d)$
with scale parameter $\epsilon \in \mathbb{R}$ and exponent $\gamma \in \mathbb{R}$. -/
noncomputable def adaptiveScaleComponent (x_c : EuclideanSpace ℝ (Fin d))
    (ε γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (ε ^ γ) • (x - x_c)

lemma adaptiveScaleComponent_def (x_c : EuclideanSpace ℝ (Fin d))
    (ε γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    adaptiveScaleComponent x_c ε γ x = (ε ^ γ) • (x - x_c) := by
  unfold adaptiveScaleComponent; rfl

@[simp, grind =]
lemma adaptiveScaleComponent_self (x_c : EuclideanSpace ℝ (Fin d)) (ε γ : ℝ) :
    adaptiveScaleComponent x_c ε γ x_c = 0 := by
  simp [adaptiveScaleComponent_def]

/-- Continuity of `adaptiveScaleComponent` in $\mathbf{x}$. -/
theorem continuous_adaptiveScaleComponent (x_c : EuclideanSpace ℝ (Fin d)) (ε γ : ℝ) :
    Continuous (adaptiveScaleComponent x_c ε γ) := by
  unfold adaptiveScaleComponent
  exact (continuous_const (y := ε ^ γ)).smul
    ((continuous_id (X := EuclideanSpace ℝ (Fin d))).sub continuous_const)

/-- $C^k$ smoothness (`ContDiff ℝ k`) of `adaptiveScaleComponent` in $\mathbf{x}$. -/
theorem contDiff_adaptiveScaleComponent {k : WithTop ℕ∞}
    (x_c : EuclideanSpace ℝ (Fin d)) (ε γ : ℝ) :
    ContDiff ℝ k (adaptiveScaleComponent x_c ε γ) := by
  unfold adaptiveScaleComponent
  exact (contDiff_const (c := ε ^ γ)).smul
    ((contDiff_id (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))).sub contDiff_const)

/-- Multi-scale adaptive coordinate embedding
$\Psi_\Gamma(\mathbf{x}; \mathbf{x}_c, \epsilon) = \mathbf{x} \oplus \bigoplus_{i=1}^\Gamma
\epsilon^{\gamma_i}(\mathbf{x} - \mathbf{x}_c)$ mapping
$\mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ d)$ into
$\mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ (d + \Gamma \cdot d))$. -/
noncomputable def multiScaleEmbedding (x_c : EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (γ : Fin Γ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d + Γ * d)) :=
  WithLp.toLp 2 (Fin.append x.ofLp fun q : Fin (Γ * d) ↦
    let idx := finProdFinEquiv.symm q
    adaptiveScaleComponent x_c ε (γ idx.1) x idx.2)

lemma multiScaleEmbedding_def (x_c : EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (γ : Fin Γ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    multiScaleEmbedding x_c ε γ x =
      WithLp.toLp 2 (Fin.append x.ofLp fun q : Fin (Γ * d) ↦
        let idx := finProdFinEquiv.symm q
        adaptiveScaleComponent x_c ε (γ idx.1) x idx.2) := by
  unfold multiScaleEmbedding; rfl

@[simp, grind =]
lemma multiScaleEmbedding_castAdd (x_c : EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (γ : Fin Γ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    multiScaleEmbedding x_c ε γ x (Fin.castAdd (Γ * d) j) = x j := by
  simp [multiScaleEmbedding_def]

@[simp, grind =]
lemma multiScaleEmbedding_natAdd (x_c : EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (γ : Fin Γ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin Γ) (j : Fin d) :
    multiScaleEmbedding x_c ε γ x (Fin.natAdd d (finProdFinEquiv (i, j))) =
      (ε ^ (γ i)) * (x j - x_c j) := by
  simp only [multiScaleEmbedding_def, WithLp.ofLp_toLp, Fin.append_right,
    Equiv.symm_apply_apply, adaptiveScaleComponent_def, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul]

/-- Continuity of the multi-scale embedding $\Psi_\Gamma(\cdot; \mathbf{x}_c, \epsilon)$. -/
theorem continuous_multiScaleEmbedding (x_c : EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (γ : Fin Γ → ℝ) :
    Continuous (multiScaleEmbedding x_c ε γ) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun idx ↦ ?_)
  refine Fin.addCases (fun j ↦ ?_) (fun q ↦ ?_) idx
  · simp only [Fin.append_left]
    exact (continuous_apply j).comp (PiLp.continuous_ofLp 2 _)
  · simp only [Fin.append_right]
    exact (continuous_apply _).comp
      ((PiLp.continuous_ofLp 2 _).comp (continuous_adaptiveScaleComponent x_c ε _))

/-- $C^k$ smoothness (`ContDiff ℝ k`) of $\Psi_\Gamma(\cdot; \mathbf{x}_c, \epsilon)$. -/
theorem contDiff_multiScaleEmbedding {k : WithTop ℕ∞}
    (x_c : EuclideanSpace ℝ (Fin d)) (ε : ℝ) (γ : Fin Γ → ℝ) :
    ContDiff ℝ k (multiScaleEmbedding x_c ε γ) := by
  refine (PiLp.contDiff_toLp (p := 2)).comp (contDiff_pi.mpr fun idx ↦ ?_)
  refine Fin.addCases (fun j ↦ ?_) (fun q ↦ ?_) idx
  · simp only [Fin.append_left]
    exact (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) j).comp (PiLp.contDiff_ofLp (p := 2))
  · simp only [Fin.append_right]
    exact (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) _).comp
      ((PiLp.contDiff_ofLp (p := 2)).comp (contDiff_adaptiveScaleComponent x_c ε _))

/-- Single-scale adaptive coordinate embedding
$\Psi(\mathbf{x}; \mathbf{x}_c, \epsilon) =
\mathbf{x} \oplus \epsilon^\gamma(\mathbf{x} - \mathbf{x}_c)$
mapping $\mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ d)$ into
$\mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ (d + d))$. -/
noncomputable def singleScaleEmbedding (x_c : EuclideanSpace ℝ (Fin d))
    (ε γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d + d)) :=
  WithLp.toLp 2 (Fin.append x.ofLp (adaptiveScaleComponent x_c ε γ x).ofLp)

lemma singleScaleEmbedding_def (x_c : EuclideanSpace ℝ (Fin d))
    (ε γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    singleScaleEmbedding x_c ε γ x =
      WithLp.toLp 2 (Fin.append x.ofLp (adaptiveScaleComponent x_c ε γ x).ofLp) := by
  unfold singleScaleEmbedding; rfl

@[simp, grind =]
lemma singleScaleEmbedding_castAdd (x_c : EuclideanSpace ℝ (Fin d))
    (ε γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    singleScaleEmbedding x_c ε γ x (Fin.castAdd d j) = x j := by
  simp [singleScaleEmbedding_def]

@[simp, grind =]
lemma singleScaleEmbedding_natAdd (x_c : EuclideanSpace ℝ (Fin d))
    (ε γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    singleScaleEmbedding x_c ε γ x (Fin.natAdd d j) = (ε ^ γ) * (x j - x_c j) := by
  simp only [singleScaleEmbedding_def, WithLp.ofLp_toLp, Fin.append_right,
    adaptiveScaleComponent_def, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]

/-- Inverse-scale feature map $\phi_\varepsilon(x) = [x,\ \varepsilon^{-1}(x - x_c)]$
specializing `singleScaleEmbedding` to $\gamma = -1$. -/
noncomputable def inverseScaleFeatureMap (x_c : EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d + d)) :=
  singleScaleEmbedding x_c ε (-1) x

lemma inverseScaleFeatureMap_def (x_c : EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    inverseScaleFeatureMap x_c ε x = singleScaleEmbedding x_c ε (-1) x := by
  unfold inverseScaleFeatureMap; rfl

@[simp, grind =]
lemma inverseScaleFeatureMap_natAdd (x_c : EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    inverseScaleFeatureMap x_c ε x (Fin.natAdd d j) = ε⁻¹ * (x j - x_c j) := by
  simp [inverseScaleFeatureMap_def, Real.rpow_neg_one]

/-- Squared Euclidean distance identity for $\phi_\varepsilon(x) = [x, \varepsilon^{-1}(x - x_c)]$:
$\|\phi_\varepsilon(x) - \phi_\varepsilon(x')\|^2 = (1 + \varepsilon^{-2}) \|x - x'\|^2$. -/
theorem inverseScaleFeatureMap_norm_sq_sub (x_c : EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖inverseScaleFeatureMap x_c ε x - inverseScaleFeatureMap x_c ε y‖ ^ 2 =
      (1 + ε⁻¹ ^ 2) * ‖x - y‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add]
  simp only [PiLp.sub_apply, inverseScaleFeatureMap_natAdd]
  have hhead : ∑ i : Fin d,
      (inverseScaleFeatureMap x_c ε x (Fin.castAdd d i) -
        inverseScaleFeatureMap x_c ε y (Fin.castAdd d i)) ^ 2 =
      ∑ i : Fin d, (x i - y i) ^ 2 := by
    simp [inverseScaleFeatureMap_def]
  have htail : ∑ i : Fin d, (ε⁻¹ * (x i - x_c i) - ε⁻¹ * (y i - x_c i)) ^ 2 =
      ε⁻¹ ^ 2 * ∑ i : Fin d, (x i - y i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hhead, htail]
  ring

/-- Continuity of `singleScaleEmbedding`. -/
theorem continuous_singleScaleEmbedding (x_c : EuclideanSpace ℝ (Fin d)) (ε γ : ℝ) :
    Continuous (singleScaleEmbedding x_c ε γ) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun idx ↦ ?_)
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) idx
  · simp only [Fin.append_left]
    exact (continuous_apply j).comp (PiLp.continuous_ofLp 2 _)
  · simp only [Fin.append_right]
    exact (continuous_apply j).comp
      ((PiLp.continuous_ofLp 2 _).comp (continuous_adaptiveScaleComponent x_c ε γ))

/-- $C^k$ smoothness (`ContDiff ℝ k`) of `singleScaleEmbedding`. -/
theorem contDiff_singleScaleEmbedding {k : WithTop ℕ∞}
    (x_c : EuclideanSpace ℝ (Fin d)) (ε γ : ℝ) :
    ContDiff ℝ k (singleScaleEmbedding x_c ε γ) := by
  refine (PiLp.contDiff_toLp (p := 2)).comp (contDiff_pi.mpr fun idx ↦ ?_)
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) idx
  · simp only [Fin.append_left]
    exact (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) j).comp (PiLp.contDiff_ofLp (p := 2))
  · simp only [Fin.append_right]
    exact (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) j).comp
      ((PiLp.contDiff_ofLp (p := 2)).comp (contDiff_adaptiveScaleComponent x_c ε γ))

end AdaptiveScale

/-! ### DeepONet, PI-DeepONet, and PAS-Net Realizations -/

section Networks

variable {m d Γ p : ℕ}

/-- Scalar DeepONet realization with scalar bias $b_0 \in \mathbb{R}$:
$G_\theta(\kappa(\Xi))(\mathbf{x}) = \sum_{k=1}^p b_k(\kappa(\Xi))\,t_k(\mathbf{x}) + b_0$. -/
def deepONetScalarEval (D : DeepONet m d 1 p) (a : ℝ → ℝ) (b₀ : ℝ)
    (g_enc : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  D.evalScalar a g_enc x + b₀

lemma deepONetScalarEval_def (D : DeepONet m d 1 p) (a : ℝ → ℝ) (b₀ : ℝ)
    (g_enc : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    deepONetScalarEval D a b₀ g_enc x = D.evalScalar a g_enc x + b₀ := by
  unfold deepONetScalarEval; rfl

/-- PAS-Net adaptive-scale trunk realization
$t_k(\mathbf{x}; \mathbf{x}_c, \epsilon) =
\tilde{t}_k(\Psi_\Gamma(\mathbf{x}; \mathbf{x}_c, \epsilon))$
on a `DeepONet` whose trunk input dimension is $d + \Gamma \cdot d$. -/
noncomputable def pasNetTrunkEval (D : DeepONet m (d + Γ * d) 1 p) (a : ℝ → ℝ)
    (x_c : EuclideanSpace ℝ (Fin d)) (ε : ℝ) (γ : Fin Γ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Fin (1 * p) → ℝ :=
  D.trunkEval a (multiScaleEmbedding x_c ε γ x)

lemma pasNetTrunkEval_def (D : DeepONet m (d + Γ * d) 1 p) (a : ℝ → ℝ)
    (x_c : EuclideanSpace ℝ (Fin d)) (ε : ℝ) (γ : Fin Γ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    pasNetTrunkEval D a x_c ε γ x = D.trunkEval a (multiScaleEmbedding x_c ε γ x) := by
  unfold pasNetTrunkEval; rfl

/-- Scalar PAS-Net realization
$G_\theta^{\mathrm{PAS}}(\kappa(\Xi))(\mathbf{x}) = \sum_{k=1}^p b_k(\kappa(\Xi))\,
\tilde{t}_k(\Psi_\Gamma(\mathbf{x}; \mathbf{x}_c, \epsilon)) + b_0$. -/
noncomputable def pasNetScalarEval (D : DeepONet m (d + Γ * d) 1 p) (a : ℝ → ℝ) (b₀ : ℝ)
    (x_c : EuclideanSpace ℝ (Fin d)) (ε : ℝ) (γ : Fin Γ → ℝ)
    (g_enc : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  deepONetScalarEval D a b₀ g_enc (multiScaleEmbedding x_c ε γ x)

lemma pasNetScalarEval_def (D : DeepONet m (d + Γ * d) 1 p) (a : ℝ → ℝ) (b₀ : ℝ)
    (x_c : EuclideanSpace ℝ (Fin d)) (ε : ℝ) (γ : Fin Γ → ℝ)
    (g_enc : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    pasNetScalarEval D a b₀ x_c ε γ g_enc x =
      deepONetScalarEval D a b₀ g_enc (multiScaleEmbedding x_c ε γ x) := by
  unfold pasNetScalarEval; rfl

/-- Single-scale ($\Gamma = 1$) scalar PAS-Net realization using `singleScaleEmbedding`. -/
noncomputable def pasNetSingleScaleEval (D : DeepONet m (d + d) 1 p) (a : ℝ → ℝ) (b₀ : ℝ)
    (x_c : EuclideanSpace ℝ (Fin d)) (ε γ : ℝ)
    (g_enc : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  deepONetScalarEval D a b₀ g_enc (singleScaleEmbedding x_c ε γ x)

lemma pasNetSingleScaleEval_def (D : DeepONet m (d + d) 1 p) (a : ℝ → ℝ) (b₀ : ℝ)
    (x_c : EuclideanSpace ℝ (Fin d)) (ε γ : ℝ)
    (g_enc : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    pasNetSingleScaleEval D a b₀ x_c ε γ g_enc x =
      deepONetScalarEval D a b₀ g_enc (singleScaleEmbedding x_c ε γ x) := by
  unfold pasNetSingleScaleEval; rfl

/-- Spatial $C^k$ smoothness (`ContDiff ℝ k`) of `pasNetScalarEval` whenever the scalar
activation `a` is `ContDiff ℝ k`. -/
theorem contDiff_pasNetScalarEval (D : DeepONet m (d + Γ * d) 1 p)
    {k : WithTop ℕ∞} {a : ℝ → ℝ} (ha : ContDiff ℝ k a) (b₀ : ℝ)
    (x_c : EuclideanSpace ℝ (Fin d)) (ε : ℝ) (γ : Fin Γ → ℝ) (g_enc : Fin m → ℝ) :
    ContDiff ℝ k (fun x ↦ pasNetScalarEval D a b₀ x_c ε γ g_enc x) := by
  have hfun : (fun x ↦ pasNetScalarEval D a b₀ x_c ε γ g_enc x) =
      (fun y ↦ D.evalScalar a g_enc y + b₀) ∘ multiScaleEmbedding x_c ε γ := by
    ext x; simp [pasNetScalarEval_def, deepONetScalarEval_def]
  rw [hfun]
  exact ((D.contDiff_evalScalar ha g_enc).add contDiff_const).comp
    (contDiff_multiScaleEmbedding x_c ε γ)

/-- Every `Real.tanh`-activated PAS-Net produces a $C^\infty$ spatial output field. -/
theorem contDiff_pasNetScalarEval_tanh (D : DeepONet m (d + Γ * d) 1 p) (b₀ : ℝ)
    (x_c : EuclideanSpace ℝ (Fin d)) (ε : ℝ) (γ : Fin Γ → ℝ) (g_enc : Fin m → ℝ) :
    ContDiff ℝ ⊤ (fun x ↦ pasNetScalarEval D Real.tanh b₀ x_c ε γ g_enc x) :=
  contDiff_pasNetScalarEval D NeuralNetwork.contDiff_tanh b₀ x_c ε γ g_enc

/-- Exact reduction of PAS-Net to standard DeepONet when the adaptive-scale input weights of the
trunk subnetwork vanish (so $\tilde{t}(\mathbf{x} \oplus \xi) = t(\mathbf{x})$). -/
theorem pasNetScalarEval_eq_deepONetScalarEval_of_invariant
    (D_pas : DeepONet m (d + Γ * d) 1 p) (D_base : DeepONet m d 1 p)
    (a : ℝ → ℝ) (b₀ : ℝ) (x_c : EuclideanSpace ℝ (Fin d)) (ε : ℝ) (γ : Fin Γ → ℝ)
    (g_enc : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hbranch : D_pas.branchEval a g_enc = D_base.branchEval a g_enc)
    (htrunk : D_pas.trunkEval a (multiScaleEmbedding x_c ε γ x) = D_base.trunkEval a x) :
    pasNetScalarEval D_pas a b₀ x_c ε γ g_enc x =
      deepONetScalarEval D_base a b₀ g_enc x := by
  simp only [pasNetScalarEval_def, deepONetScalarEval_def, DeepONet.evalScalar_def,
    hbranch, htrunk]

/-- Exact parameter count for the Burgers benchmark architecture (7-layer branch and trunk networks,
width 100 per hidden layer, node-layer depth convention). -/
theorem burgers_pasNet_paramCount {m_b d_t p_out : ℕ}
    (D : DeepONet m_b d_t 1 p_out)
    (hdb : nodeDepth D.branch = 7) (hwb : ∀ w ∈ D.branch.hiddenDim, w = 100)
    (hdt : nodeDepth D.trunk = 7) (hwt : ∀ w ∈ D.trunk.hiddenDim, w = 100) :
    D.paramCount =
      (100 * (m_b + 1) + 4 * (100 * 101) + p_out * 101) +
      (100 * (d_t + 1) + 4 * (100 * 101) + p_out * 101) := by
  have hp := D.paramCount_of_nodeDepth (by omega : 3 ≤ nodeDepth D.branch) hwb
    (by omega : 3 ≤ nodeDepth D.trunk) hwt
  rw [hdb, hdt] at hp
  simpa using hp

/-- Exact parameter count for the diffusion–reaction benchmark architecture (5-layer branch and
trunk networks, width 50 per hidden layer, node-layer depth convention). -/
theorem diffusionReaction_pasNet_paramCount {m_b d_t p_out : ℕ}
    (D : DeepONet m_b d_t 1 p_out)
    (hdb : nodeDepth D.branch = 5) (hwb : ∀ w ∈ D.branch.hiddenDim, w = 50)
    (hdt : nodeDepth D.trunk = 5) (hwt : ∀ w ∈ D.trunk.hiddenDim, w = 50) :
    D.paramCount =
      (50 * (m_b + 1) + 2 * (50 * 51) + p_out * 51) +
      (50 * (d_t + 1) + 2 * (50 * 51) + p_out * 51) := by
  have hp := D.paramCount_of_nodeDepth (by omega : 3 ≤ nodeDepth D.branch) hwb
    (by omega : 3 ≤ nodeDepth D.trunk) hwt
  rw [hdb, hdt] at hp
  simpa using hp

/-- Exact parameter count for the 2D eikonal benchmark architecture (5-layer branch network and
6-layer trunk network, width 50 per hidden layer, node-layer depth convention). -/
theorem eikonal_pasNet_paramCount {m_b d_t p_out : ℕ}
    (D : DeepONet m_b d_t 1 p_out)
    (hdb : nodeDepth D.branch = 5) (hwb : ∀ w ∈ D.branch.hiddenDim, w = 50)
    (hdt : nodeDepth D.trunk = 6) (hwt : ∀ w ∈ D.trunk.hiddenDim, w = 50) :
    D.paramCount =
      (50 * (m_b + 1) + 2 * (50 * 51) + p_out * 51) +
      (50 * (d_t + 1) + 3 * (50 * 51) + p_out * 51) := by
  have hp := D.paramCount_of_nodeDepth (by omega : 3 ≤ nodeDepth D.branch) hwb
    (by omega : 3 ≤ nodeDepth D.trunk) hwt
  rw [hdb, hdt] at hp
  simpa using hp

end Networks

/-! ### Empirical Losses, Evaluation Metrics, and Steep-Gradient Benchmark Target -/

section LossesAndMetrics

/-- Empirical data loss $\widehat{\mathcal{L}}_{\text{data}}$ against the true solution operator
$G$ over $N_{\text{data}}$ input functions and $N$ evaluation points per sample (`main.tex:220`). -/
noncomputable def empiricalPopulationDataLoss {K X : Type*} {N_data N : ℕ}
    (pred : K → X → ℝ) (truth : K → X → ℝ)
    (samples : Fin N_data → K) (evalPts : Fin N_data → Fin N → X) : ℝ :=
  (1 / ((N_data : ℝ) * (N : ℝ))) *
    ∑ k : Fin N_data, ∑ i : Fin N,
      (pred (samples k) (evalPts k i) - truth (samples k) (evalPts k i)) ^ 2

lemma empiricalPopulationDataLoss_def {K X : Type*} {N_data N : ℕ}
    (pred : K → X → ℝ) (truth : K → X → ℝ)
    (samples : Fin N_data → K) (evalPts : Fin N_data → Fin N → X) :
    empiricalPopulationDataLoss pred truth samples evalPts =
      (1 / ((N_data : ℝ) * (N : ℝ))) *
        ∑ k : Fin N_data, ∑ i : Fin N,
          (pred (samples k) (evalPts k i) - truth (samples k) (evalPts k i)) ^ 2 := by
  unfold empiricalPopulationDataLoss; rfl

/-- Practical empirical data loss $\mathcal{L}_{\text{data}}$ against high-fidelity numerical
solver evaluations $\hat{u}$ (`main.tex:232`). -/
noncomputable def empiricalSolverDataLoss {K X : Type*} {N_data N : ℕ}
    (pred : K → X → ℝ) (solver : Fin N_data → Fin N → ℝ)
    (samples : Fin N_data → K) (evalPts : Fin N_data → Fin N → X) : ℝ :=
  (1 / ((N_data : ℝ) * (N : ℝ))) *
    ∑ k : Fin N_data, ∑ i : Fin N,
      (pred (samples k) (evalPts k i) - solver k i) ^ 2

lemma empiricalSolverDataLoss_def {K X : Type*} {N_data N : ℕ}
    (pred : K → X → ℝ) (solver : Fin N_data → Fin N → ℝ)
    (samples : Fin N_data → K) (evalPts : Fin N_data → Fin N → X) :
    empiricalSolverDataLoss pred solver samples evalPts =
      (1 / ((N_data : ℝ) * (N : ℝ))) *
        ∑ k : Fin N_data, ∑ i : Fin N,
          (pred (samples k) (evalPts k i) - solver k i) ^ 2 := by
  unfold empiricalSolverDataLoss; rfl

theorem empiricalSolverDataLoss_nonneg {K X : Type*} {N_data N : ℕ}
    (pred : K → X → ℝ) (solver : Fin N_data → Fin N → ℝ)
    (samples : Fin N_data → K) (evalPts : Fin N_data → Fin N → X) :
    0 ≤ empiricalSolverDataLoss pred solver samples evalPts := by
  unfold empiricalSolverDataLoss
  positivity

/-- Weighted PI-DeepONet / PAS-Net total loss
$\mathcal{L} = w_{\text{data}} \mathcal{L}_{\text{data}} + w_{\text{PDE}} \mathcal{L}_{\text{PDE}} +
w_{\text{bc}} \mathcal{L}_{\text{bc}}$ (`main.tex:242`, `main.tex:626`). -/
def physicsInformedOperatorLoss (w_data w_pde w_bc l_data l_pde l_bc : ℝ) : ℝ :=
  w_data * l_data + w_pde * l_pde + w_bc * l_bc

lemma physicsInformedOperatorLoss_def (w_data w_pde w_bc l_data l_pde l_bc : ℝ) :
    physicsInformedOperatorLoss w_data w_pde w_bc l_data l_pde l_bc =
      w_data * l_data + w_pde * l_pde + w_bc * l_bc := by
  unfold physicsInformedOperatorLoss; rfl

theorem physicsInformedOperatorLoss_nonneg {w_data w_pde w_bc l_data l_pde l_bc : ℝ}
    (hwd : 0 ≤ w_data) (hwp : 0 ≤ w_pde) (hwb : 0 ≤ w_bc)
    (hld : 0 ≤ l_data) (hlp : 0 ≤ l_pde) (hlb : 0 ≤ l_bc) :
    0 ≤ physicsInformedOperatorLoss w_data w_pde w_bc l_data l_pde l_bc := by
  unfold physicsInformedOperatorLoss
  positivity

theorem physicsInformedOperatorLoss_eq_zero_of_exact {w_data w_pde w_bc l_data l_pde l_bc : ℝ}
    (hld : l_data = 0) (hlp : l_pde = 0) (hlb : l_bc = 0) :
    physicsInformedOperatorLoss w_data w_pde w_bc l_data l_pde l_bc = 0 := by
  simp [physicsInformedOperatorLoss_def, hld, hlp, hlb]

/-- Time-averaged discrete $L^2$ error
$\mathcal{E}_{L^2} = \sqrt{\frac{1}{NM} \sum_{j=1}^N \sum_{k=1}^M
|\tilde{u}(x_j, t_k) - \hat{u}(x_j, t_k)|^2}$ (`main.tex:790`). -/
noncomputable def spatiotemporalL2Error {X T : Type*} {N M : ℕ}
    (uPred uRef : X → T → ℝ) (xs : Fin N → X) (ts : Fin M → T) : ℝ :=
  Real.sqrt ((1 / ((N : ℝ) * (M : ℝ))) *
    ∑ j : Fin N, ∑ k : Fin M, (uPred (xs j) (ts k) - uRef (xs j) (ts k)) ^ 2)

lemma spatiotemporalL2Error_def {X T : Type*} {N M : ℕ}
    (uPred uRef : X → T → ℝ) (xs : Fin N → X) (ts : Fin M → T) :
    spatiotemporalL2Error uPred uRef xs ts =
      Real.sqrt ((1 / ((N : ℝ) * (M : ℝ))) *
        ∑ j : Fin N, ∑ k : Fin M, (uPred (xs j) (ts k) - uRef (xs j) (ts k)) ^ 2) := by
  unfold spatiotemporalL2Error; rfl

theorem spatiotemporalL2Error_nonneg {X T : Type*} {N M : ℕ}
    (uPred uRef : X → T → ℝ) (xs : Fin N → X) (ts : Fin M → T) :
    0 ≤ spatiotemporalL2Error uPred uRef xs ts :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem spatiotemporalL2Error_self {X T : Type*} {N M : ℕ}
    (u : X → T → ℝ) (xs : Fin N → X) (ts : Fin M → T) :
    spatiotemporalL2Error u u xs ts = 0 := by
  simp [spatiotemporalL2Error_def]

theorem spatiotemporalL2Error_symm {X T : Type*} {N M : ℕ}
    (uPred uRef : X → T → ℝ) (xs : Fin N → X) (ts : Fin M → T) :
    spatiotemporalL2Error uPred uRef xs ts = spatiotemporalL2Error uRef uPred xs ts := by
  simp only [spatiotemporalL2Error_def]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Ensemble mean $L^2$ error
$\overline{\mathcal{E}}_{L^2} = \frac{1}{S} \sum_{s=1}^S \mathcal{E}_{L^2}^{(s)}$
(`main.tex:798`). -/
noncomputable def ensembleMeanL2Error {S : ℕ} (errs : Fin S → ℝ) : ℝ :=
  (1 / (S : ℝ)) * ∑ s : Fin S, errs s

lemma ensembleMeanL2Error_def {S : ℕ} (errs : Fin S → ℝ) :
    ensembleMeanL2Error errs = (1 / (S : ℝ)) * ∑ s : Fin S, errs s := by
  unfold ensembleMeanL2Error; rfl

theorem ensembleMeanL2Error_nonneg {S : ℕ} {errs : Fin S → ℝ}
    (herrs : ∀ s : Fin S, 0 ≤ errs s) :
    0 ≤ ensembleMeanL2Error errs := by
  unfold ensembleMeanL2Error
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ ↦ herrs s)

/-- Ensemble sample standard deviation
$\sigma_{\mathcal{E}_{L^2}} = \sqrt{\frac{1}{S - 1} \sum_{s=1}^S
(\mathcal{E}_{L^2}^{(s)} - \overline{\mathcal{E}}_{L^2})^2}$ (`main.tex:810`). -/
noncomputable def ensembleStdL2Error {S : ℕ} (errs : Fin S → ℝ) : ℝ :=
  Real.sqrt ((1 / ((S : ℝ) - 1)) * ∑ s : Fin S, (errs s - ensembleMeanL2Error errs) ^ 2)

lemma ensembleStdL2Error_def {S : ℕ} (errs : Fin S → ℝ) :
    ensembleStdL2Error errs =
      Real.sqrt ((1 / ((S : ℝ) - 1)) * ∑ s : Fin S, (errs s - ensembleMeanL2Error errs) ^ 2) := by
  unfold ensembleStdL2Error; rfl

theorem ensembleStdL2Error_nonneg {S : ℕ} (errs : Fin S → ℝ) :
    0 ≤ ensembleStdL2Error errs :=
  Real.sqrt_nonneg _

/-- Algebraic sample variance identity for $S \ge 2$:
$\sigma_{\mathcal{E}_{L^2}}^2 = \frac{1}{S - 1}
\bigl(\sum_{s=1}^S (\mathcal{E}_{L^2}^{(s)})^2 - S\,\overline{\mathcal{E}}_{L^2}^2\bigr)$. -/
theorem ensembleStdL2Error_sq {S : ℕ} (hS : 2 ≤ S) (errs : Fin S → ℝ) :
    (ensembleStdL2Error errs) ^ 2 =
      (1 / ((S : ℝ) - 1)) *
        ((∑ s : Fin S, (errs s) ^ 2) - (S : ℝ) * (ensembleMeanL2Error errs) ^ 2) := by
  have hSpos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
  have hSsub : (0 : ℝ) < (S : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
    linarith
  have hnonneg : 0 ≤ (1 / ((S : ℝ) - 1)) * ∑ s : Fin S, (errs s - ensembleMeanL2Error errs) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ ↦ sq_nonneg _)
  rw [ensembleStdL2Error_def, Real.sq_sqrt hnonneg]
  congr 1
  have hsum : ∑ s : Fin S, errs s = (S : ℝ) * ensembleMeanL2Error errs := by
    rw [ensembleMeanL2Error_def, ← mul_assoc, mul_one_div_cancel hSpos.ne', one_mul]
  calc ∑ s : Fin S, (errs s - ensembleMeanL2Error errs) ^ 2
      = ∑ s : Fin S,
          ((errs s) ^ 2 - 2 * ensembleMeanL2Error errs * errs s +
            (ensembleMeanL2Error errs) ^ 2) := by
        refine Finset.sum_congr rfl fun s _ ↦ by ring
    _ = (∑ s : Fin S, (errs s) ^ 2) -
          2 * ensembleMeanL2Error errs * (∑ s : Fin S, errs s) +
          (S : ℝ) * (ensembleMeanL2Error errs) ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (∑ s : Fin S, (errs s) ^ 2) - (S : ℝ) * (ensembleMeanL2Error errs) ^ 2 := by
        rw [hsum]; ring

/-- Steep-gradient 1D target function from Section 2.3.2 (`main.tex:556-558`):
$f(x) = \frac{1}{1 + \exp(-(x - x_c)/(0.2\epsilon))} +
0.2 \exp\bigl(-\frac{(x - x_c)^2}{2(0.3\epsilon)^2}\bigr)$. -/
noncomputable def steepTransitionTarget (x_c ε x : ℝ) : ℝ :=
  1 / (1 + Real.exp (-((x - x_c) / ((1 / 5 : ℝ) * ε)))) +
    (1 / 5 : ℝ) * Real.exp (-((x - x_c) ^ 2 / (2 * ((3 / 10 : ℝ) * ε) ^ 2)))

lemma steepTransitionTarget_def (x_c ε x : ℝ) :
    steepTransitionTarget x_c ε x =
      1 / (1 + Real.exp (-((x - x_c) / ((1 / 5 : ℝ) * ε)))) +
        (1 / 5 : ℝ) * Real.exp (-((x - x_c) ^ 2 / (2 * ((3 / 10 : ℝ) * ε) ^ 2))) := by
  unfold steepTransitionTarget; rfl

/-- Strict positivity and uniform upper bound $0 < f(x) < \frac{6}{5}$ for the steep-gradient
benchmark function `steepTransitionTarget`. -/
theorem steepTransitionTarget_bounds (x_c ε x : ℝ) :
    0 < steepTransitionTarget x_c ε x ∧ steepTransitionTarget x_c ε x < 6 / 5 := by
  rw [steepTransitionTarget_def]
  have he1 : 0 < Real.exp (-((x - x_c) / ((1 / 5 : ℝ) * ε))) := Real.exp_pos _
  have he2 : 0 < Real.exp (-((x - x_c) ^ 2 / (2 * ((3 / 10 : ℝ) * ε) ^ 2))) := Real.exp_pos _
  have hsq : 0 ≤ (x - x_c) ^ 2 / (2 * ((3 / 10 : ℝ) * ε) ^ 2) := by positivity
  have he2_le : Real.exp (-((x - x_c) ^ 2 / (2 * ((3 / 10 : ℝ) * ε) ^ 2))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have hsig_pos : 0 < 1 / (1 + Real.exp (-((x - x_c) / ((1 / 5 : ℝ) * ε)))) := by positivity
  have hsig_lt : 1 / (1 + Real.exp (-((x - x_c) / ((1 / 5 : ℝ) * ε)))) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  exact ⟨by positivity, by linarith⟩

/-- $C^\infty$ smoothness (`ContDiff ℝ ⊤`) of the steep-gradient benchmark target function. -/
theorem contDiff_steepTransitionTarget (x_c ε : ℝ) :
    ContDiff ℝ ⊤ (steepTransitionTarget x_c ε) := by
  unfold steepTransitionTarget
  have h1 : ContDiff ℝ ⊤ (fun x : ℝ ↦ 1 + Real.exp (-((x - x_c) / ((1 / 5 : ℝ) * ε)))) :=
    contDiff_const.add
      (Real.contDiff_exp.comp (((contDiff_id.sub contDiff_const).div_const _).neg))
  have h1_ne : ∀ x : ℝ, 1 + Real.exp (-((x - x_c) / ((1 / 5 : ℝ) * ε))) ≠ 0 := fun x ↦ by
    have := Real.exp_pos (-((x - x_c) / ((1 / 5 : ℝ) * ε)))
    linarith
  have h2 : ContDiff ℝ ⊤
      (fun x : ℝ ↦ (1 / 5 : ℝ) * Real.exp (-((x - x_c) ^ 2 / (2 * ((3 / 10 : ℝ) * ε) ^ 2)))) :=
    contDiff_const.mul
      (Real.contDiff_exp.comp ((((contDiff_id.sub contDiff_const).pow 2).div_const _).neg))
  exact (contDiff_const.div h1 h1_ne).add h2

end LossesAndMetrics

end Papers.arxiv_2511_14925
