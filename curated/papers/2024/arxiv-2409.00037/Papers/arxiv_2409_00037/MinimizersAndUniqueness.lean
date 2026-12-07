module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel E. Hurtado, Axel Osses, Rodrigo
   Quezada, "Methods based on Radon transform for non-affine deformable image registration of
   noisy images", arXiv:2409.00037 (v1), https://arxiv.org/abs/2409.00037. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_00037.SecondVariation

/-!
# Second-Order Taylor Expansion, Theorem 2, and Theorem 3 (Strict Global Minimizers)

This module formalizes Section 4, Theorems 2 and 3 (Eqs. `\eqref{eq:C_B}` and
`\eqref{eq:condalpha}`) of `arXiv:2409.00037v1`:
1. **Second-Order Taylor Formula at a Stationary Point**:
   $\hat{\mathcal{J}}(u^* + v) = \hat{\mathcal{J}}(u^*) + \frac{1}{2} a(v, v) +
   \hat\alpha \cdot \frac{1}{2} D^2\mathcal{D}(R, T; u^* + cv)[v, v]$ for some $c \in (0, 1)$.
2. **Theorem 2 (`Article.tex` lines 618–705, Eq. `\eqref{eq:C_B}`)**:
   under $0 < \hat\alpha < K / C_B$ ($\hat\alpha C_B < K$), every fixed point $u^* \in H$ is a
   **strict global minimizer** on $H$ of both $\hat{\mathcal{J}}$
   (`\eqref{eq:PropsedDIRProblemAdapted}`) and the unscaled DIR functional $\mathcal{J}$
   (`\eqref{eq:ProposedDIRProblem}` for $\alpha = 1 / \hat\alpha$); moreover, under
   $\hat\alpha < \min\{K / C_B, 1 / (C L_F)\}$ ($C = 1 / K$, `Article.tex` lines 626–628), both the
   Barnafi fixed-point/weak solution and the global minimizers of $\hat{\mathcal{J}}$ and
   $\mathcal{J}$ on $H$ exist and are unique (`∃!`).
3. **Theorem 3 (`Article.tex` lines 714–761, Eq. `\eqref{eq:condalpha}`)**:
   via the Taylor remainder bound $|r_{u^*, 2}(v)| \le C_{BC} \|v\|_H^2$, under
   $0 < \hat\alpha < C_{coe} / (2 C_{BC})$ ($2 \hat\alpha C_{BC} < C_{coe}$), every fixed point
   $u^* \in H$ is a **strict global minimizer** on $H$ of both $\hat{\mathcal{J}}$ and
   $\mathcal{J}$; moreover, under $\hat\alpha < \min\{C_{coe} / (2 C_{BC}), 1 / (C L_F)\}$
   ($C = 1 / C_{coe}$, `Article.tex` lines 718–720), both the Barnafi fixed-point/weak solution and
   the global minimizers of $\hat{\mathcal{J}}$ and $\mathcal{J}$ on $H$ exist and are unique
   (`∃!`).
4. **Intended-Domain Joint Non-Vacuity Witnesses**:
   simultaneous instantiation of all geometric, Korn-coercivity, and 2D Sobolev $L^4$-embedding
   hypotheses on the paper's intended open square domain $\Omega = (-a, a)^2 \subset \mathbb{R}^2$
   (`squareOpen a`, $a > 0$) as well as on the open unit ball $B(0, 1) \subset \mathbb{R}^2$.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_00037

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

section SecondOrderTaylorAndMinimizers

/-- **1D Second-Order Taylor Formula at a Stationary Point**:
if $\varphi, \varphi', \varphi'' : \mathbb{R} \to \mathbb{R}$ satisfy
$\frac{d}{dt}\varphi(t) = \varphi'(t)$ and $\frac{d}{dt}\varphi'(t) = \varphi''(t)$ for all
$t \in \mathbb{R}$ with $\varphi'(0) = 0$, then there exists $c \in (0, 1)$ such that
$\varphi(1) = \varphi(0) + \frac{1}{2}\varphi''(c)$. -/
theorem exists_secondOrder_taylor_remainder {φ φ' φ'' : ℝ → ℝ}
    (hφ : ∀ t : ℝ, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t : ℝ, HasDerivAt φ' (φ'' t) t)
    (hstat : φ' 0 = 0) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, φ 1 = φ 0 + (1 / 2 : ℝ) * φ'' c := by
  let h : ℝ → ℝ := fun t ↦ φ t - φ 0 - t ^ 2 * (φ 1 - φ 0)
  have hφ_cont : ContinuousOn φ (Set.Icc 0 1) :=
    fun t _ ↦ (hφ t).continuousAt.continuousWithinAt
  have hh_cont : ContinuousOn h (Set.Icc 0 1) :=
    (hφ_cont.sub continuousOn_const).sub ((continuous_pow 2).mul continuous_const).continuousOn
  have hh_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt h (φ' t - 2 * t * (φ 1 - φ 0)) t := fun t _ ↦ by
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2 * (φ 1 - φ 0))
        ((2 : ℝ) * t ^ (2 - 1) * (φ 1 - φ 0)) t :=
      (hasDerivAt_pow 2 t).mul_const (φ 1 - φ 0)
    have hd := ((hφ t).sub_const (φ 0)).sub hpow
    convert hd using 1
    norm_num
  have hh_eq : h 0 = h 1 := by simp [h]
  obtain ⟨t₁, ht₁_mem, ht₁_eq⟩ :=
    exists_hasDerivAt_eq_slope h (fun t ↦ φ' t - 2 * t * (φ 1 - φ 0)) zero_lt_one hh_cont hh_deriv
  rw [hh_eq, sub_self, zero_div, sub_eq_zero] at ht₁_eq
  have hφ'_cont : ContinuousOn φ' (Set.Icc 0 t₁) :=
    fun t _ ↦ (hφ' t).continuousAt.continuousWithinAt
  obtain ⟨c, hc_mem, hc_eq⟩ :=
    exists_hasDerivAt_eq_slope φ' φ'' ht₁_mem.1 hφ'_cont (fun t _ ↦ hφ' t)
  refine ⟨c, ⟨hc_mem.1, hc_mem.2.trans ht₁_mem.2⟩, ?_⟩
  rw [hstat, sub_zero, sub_zero, ht₁_eq] at hc_eq
  have ht₁_ne : t₁ ≠ 0 := ne_of_gt ht₁_mem.1
  have hmul : φ'' c * t₁ = 2 * t₁ * (φ 1 - φ 0) := (eq_div_iff ht₁_ne).mp hc_eq
  have hdiv : φ'' c = 2 * (φ 1 - φ 0) :=
    mul_right_cancel₀ ht₁_ne (by linarith)
  linarith

/-- Helper: shifting a directional derivative at $0$ along $v$ from $u + t_0 v$ to $t_0$. -/
private theorem hasDerivAt_shift_line {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → ℝ) (f' : ℝ) (u v : E) (t₀ : ℝ)
    (hd0 : HasLineDerivAt ℝ f f' (u + t₀ • v) v) :
    HasDerivAt (fun t : ℝ ↦ f (u + t • v)) f' t₀ := by
  let shift : ℝ → ℝ := fun t ↦ t - t₀
  have hshift_f : HasDerivAt shift 1 t₀ := (hasDerivAt_id' t₀).sub_const t₀
  have hd0_pt : HasDerivAt (fun s : ℝ ↦ f ((u + t₀ • v) + s • v)) f' (shift t₀) := by
    simpa only [HasLineDerivAt, shift, sub_self] using hd0
  have hshift := hd0_pt.comp t₀ hshift_f
  simp only [mul_one] at hshift
  convert hshift using 1
  ext t
  have hu_shift : (u + t₀ • v) + shift t • v = u + t • v := by
    dsimp only [shift]
    rw [add_assoc, ← add_smul, add_sub_cancel]
  dsimp only [Function.comp_apply]
  rw [hu_shift]

/-- Helper: directional derivative of $t \mapsto \frac{1}{2} a(u + tv, u + tv)$ at every
$t_0 \in \mathbb{R}$ is $a(u + t_0 v, v)$. -/
private theorem hasDerivAt_half_elasticBilin_at {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {μ lam : ℝ} (u v : SobolevH1Vec Ω) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * elasticBilin μ lam (u + t • v) (u + t • v))
      (elasticBilin μ lam (u + t₀ • v) v) t₀ := by
  have hshift := (hasDerivAt_shift_line (fun z ↦ elasticBilin μ lam z z)
    (((2 : ℝ) • elasticBilin μ lam (u + t₀ • v)) v) u v t₀
    (hasGateauxDerivAt_elasticBilin_diag μ lam (u + t₀ • v) v)).const_mul (1 / 2 : ℝ)
  convert hshift using 1
  simp only [smul_apply, smul_eq_mul]
  ring

/-- Helper: directional derivative of $t \mapsto a(u + tv, v)$ at every $t_0 \in \mathbb{R}$ is
$a(v, v)$. -/
private theorem hasDerivAt_elasticBilin_right_at {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {μ lam : ℝ} (u v : SobolevH1Vec Ω) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ elasticBilin μ lam (u + t • v) v)
      (elasticBilin μ lam v v) t₀ :=
  hasDerivAt_shift_line (fun z ↦ elasticBilin μ lam z v) (elasticBilin μ lam v v) u v t₀
    (hasLineDerivAt_gateauxDeriv_leeRegularizer μ lam (u + t₀ • v) v v)

/-- Helper: directional derivative of $t \mapsto \mathcal{D}_{RSSD}(R, T; u + tv)$ at every
$t_0 \in \mathbb{R}$ is $D\mathcal{D}_{RSSD}(R, T; u + t_0 v)[v]$. -/
private theorem hasDerivAt_rssdSimilarity_at {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT_grad : ∀ y, HasGradientAt T (gradT y) y)
    (hT_cont : Continuous T) {M_T : ℝ} (hT_bdd : ∀ y, |T y| ≤ M_T)
    (hgradT_cont : Continuous gradT) {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    (u v : SobolevH1Vec Ω) (t₀ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ rssdSimilarity hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd (u + t • v))
      (rssdDiffDual hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont hgradT_bdd
        (u + t₀ • v) v) t₀ :=
  hasDerivAt_shift_line (rssdSimilarity hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd)
    (rssdDiffDual hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont hgradT_bdd (u + t₀ • v) v)
    u v t₀
    (hasGateauxDerivAt_rssdSimilarity hR₀ hΩ hR_m hR_bdd hT_grad hT_cont hT_bdd
      hgradT_cont hgradT_bdd (u + t₀ • v) v)

/-- Helper: directional derivative of $t \mapsto \mathcal{D}_{R^\#RSSD}(R, T; u + tv)$ at every
$t_0 \in \mathbb{R}$ is $D\mathcal{D}_{R^\#RSSD}(R, T; u + t_0 v)[v]$. -/
private theorem hasDerivAt_rSharpRssdSimilarity_at {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT_grad : ∀ y, HasGradientAt T (gradT y) y)
    (hT_cont : Continuous T) {M_T : ℝ} (hT_bdd : ∀ y, |T y| ≤ M_T)
    (hgradT_cont : Continuous gradT) {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    (u v : SobolevH1Vec Ω) (t₀ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ rSharpRssdSimilarity hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd (u + t • v))
      (rSharpRssdDiffDual hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont hgradT_bdd
        (u + t₀ • v) v) t₀ :=
  hasDerivAt_shift_line (rSharpRssdSimilarity hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd)
    (rSharpRssdDiffDual hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont hgradT_bdd (u + t₀ • v) v)
    u v t₀
    (hasGateauxDerivAt_rSharpRssdSimilarity hR₀ hΩ hR_m hR_bdd hT_grad hT_cont hT_bdd
      hgradT_cont hgradT_bdd (u + t₀ • v) v)

/-- **Second-Order Taylor Expansion of $\hat{\mathcal{J}}_{RSSD}$ at a Stationary Point
$u^* \in H$** (Section 4, Theorem 3 proof):
if $u^* \in H$ satisfies $a(u^*, v) + \hat\alpha D\mathcal{D}_{RSSD}(R, T; u^*)[v] = 0$ for all
$v \in H$, then for every $v \in H$ there exists $c \in (0, 1)$ with
$$\hat{\mathcal{J}}_{RSSD}(u^* + v) = \hat{\mathcal{J}}_{RSSD}(u^*) + \frac{1}{2} a(v, v) +
  \hat\alpha \cdot \frac{1}{2} D^2\mathcal{D}_{RSSD}(R, T; u^* + cv)[v, v].$$ -/
theorem taylor_adaptedDirFunctionalRSSD_at_stationary {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_lip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT_grad : ∀ y, HasGradientAt T (gradT y) y)
    (hT_cont : Continuous T) {M_T : ℝ} (hT_bdd : ∀ y, |T y| ≤ M_T)
    (hgradT_cont : Continuous gradT) {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    {hessT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hgradT_fderiv : ∀ y, HasFDerivAt gradT (hessT y) y)
    (hhessT_cont : Continuous hessT) {M_hessT : ℝ} (hhessT_bdd : ∀ y, ‖hessT y‖ ≤ M_hessT)
    {μ lam αhat : ℝ}
    {u : displacementSubspace Ω}
    (hstat : ∀ v : displacementSubspace Ω,
      elasticBilin μ lam u.1 v.1 +
        αhat * rssdDiffDual hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont hgradT_bdd u.1 v.1 = 0)
    (v : displacementSubspace Ω) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1,
      adaptedDirFunctionalRSSD hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd μ lam αhat (u.1 + v.1) =
        adaptedDirFunctionalRSSD hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd μ lam αhat u.1 +
          (1 / 2 : ℝ) * elasticBilin μ lam v.1 v.1 +
          αhat * ((1 / 2 : ℝ) *
            rssdSecondDiffDual hR₀ hΩ_lip hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont hgradT_bdd
              hhessT_cont hhessT_bdd (u.1 + c • v.1) v.1 v.1) := by
  let φ : ℝ → ℝ := fun t ↦
    adaptedDirFunctionalRSSD hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd μ lam αhat (u.1 + t • v.1)
  let φ' : ℝ → ℝ := fun t ↦
    elasticBilin μ lam (u.1 + t • v.1) v.1 +
      αhat * rssdDiffDual hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont hgradT_bdd
        (u.1 + t • v.1) v.1
  let φ'' : ℝ → ℝ := fun t ↦
    elasticBilin μ lam v.1 v.1 +
      αhat * rssdSecondDiffDual hR₀ hΩ_lip hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont hgradT_bdd
        hhessT_cont hhessT_bdd (u.1 + t • v.1) v.1 v.1
  have hφ : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦ by
    have h1 := hasDerivAt_half_elasticBilin_at (μ := μ) (lam := lam) u.1 v.1 t
    have h2 := (hasDerivAt_rssdSimilarity_at hR₀ hΩ hR_m hR_bdd hT_grad hT_cont hT_bdd
      hgradT_cont hgradT_bdd u.1 v.1 t).const_mul αhat
    have hφ_eq : φ = fun s : ℝ ↦
        (1 / 2 : ℝ) * elasticBilin μ lam (u.1 + s • v.1) (u.1 + s • v.1) +
          αhat * rssdSimilarity hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd (u.1 + s • v.1) := by
      ext s
      simp only [φ, adaptedDirFunctionalRSSD_def, leeRegularizer_def]
    rw [hφ_eq]
    exact h1.add h2
  have hφ' : ∀ t : ℝ, HasDerivAt φ' (φ'' t) t := fun t ↦ by
    have h1 := hasDerivAt_elasticBilin_right_at (μ := μ) (lam := lam) u.1 v.1 t
    have h2 := (hasDerivAt_rssdDiffDual_at hR₀ hΩ_lip hΩ hR_m hR_bdd hT_grad hT_cont hT_bdd
      hgradT_cont hgradT_bdd hgradT_fderiv hhessT_cont hhessT_bdd u.1 v.1 v.1 t).const_mul αhat
    exact h1.add h2
  have hstat0 : φ' 0 = 0 := by
    simpa [φ'] using hstat v
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_secondOrder_taylor_remainder hφ hφ' hstat0
  refine ⟨c, hc_mem, ?_⟩
  have hφ1 : φ 1 =
      adaptedDirFunctionalRSSD hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd μ lam αhat (u.1 + v.1) := by
    dsimp only [φ]
    rw [one_smul]
  have hφ0 : φ 0 =
      adaptedDirFunctionalRSSD hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd μ lam αhat u.1 := by
    dsimp only [φ]
    rw [zero_smul, add_zero]
  rw [hφ1, hφ0] at hc_eq
  linarith

/-- **Second-Order Taylor Expansion of $\hat{\mathcal{J}}_{R^\#RSSD}$ at a Stationary Point
$u^* \in H$**:
if $u^* \in H$ satisfies $a(u^*, v) + \hat\alpha D\mathcal{D}_{R^\#RSSD}(R, T; u^*)[v] = 0$ for
all $v \in H$, then for every $v \in H$ there exists $c \in (0, 1)$ with
$$\hat{\mathcal{J}}_{R^\#RSSD}(u^* + v) = \hat{\mathcal{J}}_{R^\#RSSD}(u^*) + \frac{1}{2} a(v, v) +
  \hat\alpha \cdot \frac{1}{2} D^2\mathcal{D}_{R^\#RSSD}(R, T; u^* + cv)[v, v].$$ -/
theorem taylor_adaptedDirFunctionalRSharpRSSD_at_stationary {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_lip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT_grad : ∀ y, HasGradientAt T (gradT y) y)
    (hT_cont : Continuous T) {M_T : ℝ} (hT_bdd : ∀ y, |T y| ≤ M_T)
    (hgradT_cont : Continuous gradT) {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    {hessT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hgradT_fderiv : ∀ y, HasFDerivAt gradT (hessT y) y)
    (hhessT_cont : Continuous hessT) {M_hessT : ℝ} (hhessT_bdd : ∀ y, ‖hessT y‖ ≤ M_hessT)
    {μ lam αhat : ℝ}
    {u : displacementSubspace Ω}
    (hstat : ∀ v : displacementSubspace Ω,
      elasticBilin μ lam u.1 v.1 +
        αhat * rSharpRssdDiffDual hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont hgradT_bdd
          u.1 v.1 = 0)
    (v : displacementSubspace Ω) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1,
      adaptedDirFunctionalRSharpRSSD hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd μ lam αhat (u.1 + v.1) =
        adaptedDirFunctionalRSharpRSSD hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd μ lam αhat u.1 +
          (1 / 2 : ℝ) * elasticBilin μ lam v.1 v.1 +
          αhat * ((1 / 2 : ℝ) *
            rSharpRssdSecondDiffDual hR₀ hΩ_lip hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont
              hgradT_bdd hhessT_cont hhessT_bdd (u.1 + c • v.1) v.1 v.1) := by
  let φ : ℝ → ℝ := fun t ↦
    adaptedDirFunctionalRSharpRSSD hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd μ lam αhat (u.1 + t • v.1)
  let φ' : ℝ → ℝ := fun t ↦
    elasticBilin μ lam (u.1 + t • v.1) v.1 +
      αhat * rSharpRssdDiffDual hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont hgradT_bdd
        (u.1 + t • v.1) v.1
  let φ'' : ℝ → ℝ := fun t ↦
    elasticBilin μ lam v.1 v.1 +
      αhat * rSharpRssdSecondDiffDual hR₀ hΩ_lip hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont
        hgradT_bdd hhessT_cont hhessT_bdd (u.1 + t • v.1) v.1 v.1
  have hφ : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦ by
    have h1 := hasDerivAt_half_elasticBilin_at (μ := μ) (lam := lam) u.1 v.1 t
    have h2 := (hasDerivAt_rSharpRssdSimilarity_at hR₀ hΩ hR_m hR_bdd hT_grad hT_cont hT_bdd
      hgradT_cont hgradT_bdd u.1 v.1 t).const_mul αhat
    have hφ_eq : φ = fun s : ℝ ↦
        (1 / 2 : ℝ) * elasticBilin μ lam (u.1 + s • v.1) (u.1 + s • v.1) +
          αhat * rSharpRssdSimilarity hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd (u.1 + s • v.1) := by
      ext s
      simp only [φ, adaptedDirFunctionalRSharpRSSD_def, leeRegularizer_def]
    rw [hφ_eq]
    exact h1.add h2
  have hφ' : ∀ t : ℝ, HasDerivAt φ' (φ'' t) t := fun t ↦ by
    have h1 := hasDerivAt_elasticBilin_right_at (μ := μ) (lam := lam) u.1 v.1 t
    have h2 := (hasDerivAt_rSharpRssdDiffDual_at hR₀ hΩ_lip hΩ hR_m hR_bdd hT_grad hT_cont hT_bdd
      hgradT_cont hgradT_bdd hgradT_fderiv hhessT_cont hhessT_bdd u.1 v.1 v.1 t).const_mul αhat
    exact h1.add h2
  have hstat0 : φ' 0 = 0 := by
    simpa [φ'] using hstat v
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_secondOrder_taylor_remainder hφ hφ' hstat0
  refine ⟨c, hc_mem, ?_⟩
  have hφ1 : φ 1 =
      adaptedDirFunctionalRSharpRSSD hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd μ lam αhat (u.1 + v.1) := by
    dsimp only [φ]
    rw [one_smul]
  have hφ0 : φ 0 =
      adaptedDirFunctionalRSharpRSSD hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd μ lam αhat u.1 := by
    dsimp only [φ]
    rw [zero_smul, add_zero]
  rw [hφ1, hφ0] at hc_eq
  linarith

private lemma lt_of_eq_add_second_var (J_u J_w a_vv d2 K αhat CB nv2 : ℝ)
    (htaylor : J_w = J_u + (1 / 2 : ℝ) * a_vv + αhat * ((1 / 2 : ℝ) * d2))
    (hd2 : (K - αhat * CB) * nv2 ≤ a_vv + αhat * d2)
    (hα_CB : αhat * CB < K)
    (hnv2 : 0 < nv2) :
    J_u < J_w := by
  have h1 : 0 < (K - αhat * CB) * nv2 := mul_pos (sub_pos.mpr hα_CB) hnv2
  linarith

private lemma lt_of_eq_add_rem (J_u J_w a_vv r2 C_coe αhat CBC nv2 : ℝ)
    (htaylor : J_w = J_u + (1 / 2 : ℝ) * a_vv + αhat * r2)
    (hrem : -(CBC * nv2) ≤ r2)
    (ha_v : C_coe * nv2 ≤ a_vv)
    (hα : 0 < αhat)
    (hα_CBC : 2 * αhat * CBC < C_coe)
    (hnv2 : 0 < nv2) :
    J_u < J_w := by
  have h1 : αhat * (-(CBC * nv2)) ≤ αhat * r2 := mul_le_mul_of_nonneg_left hrem hα.le
  have h2 : 0 < (C_coe - 2 * αhat * CBC) * nv2 := mul_pos (sub_pos.mpr hα_CBC) hnv2
  linarith

/-- Helper: for distinct $w \ne u$ in $H$, the difference $v = w - u$ satisfies $u + v = w$ and
$0 < \|v\|_H^2$. -/
private theorem exists_sub_displacement_props {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u w : displacementSubspace Ω} (hne : w ≠ u) :
    ∃ v : displacementSubspace Ω, u.1 + v.1 = w.1 ∧ 0 < ‖v‖ ^ 2 :=
  ⟨w - u, add_sub_cancel _ _, sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))⟩

/-- Helper: a strict global minimizer `u` on `X` is the unique global minimizer on `X`. -/
private theorem existsUnique_min_of_strictMin {X : Type*} {J : X → ℝ} {u : X}
    (hstrict : ∀ w : X, w ≠ u → J u < J w) :
    ∃! w : X, ∀ z : X, J w ≤ J z := by
  refine ⟨u, fun z ↦ ?_, fun w hw ↦ ?_⟩
  · by_cases hzu : z = u
    · rw [hzu]
    · exact (hstrict z hzu).le
  · by_contra hwu
    exact not_lt_of_ge (hw u) (hstrict w hwu)

/-- Helper: transferring `∃!` across a pointwise equivalence `P w ↔ Q w`. -/
private theorem existsUnique_of_iff {X : Type*} {P Q : X → Prop}
    (hiff : ∀ w : X, P w ↔ Q w) (hQ : ∃! w : X, Q w) :
    ∃! w : X, P w := by
  obtain ⟨u, hu, hu_eq⟩ := hQ
  exact ⟨u, (hiff u).mpr hu, fun w hw ↦ hu_eq w ((hiff w).mp hw)⟩

private theorem strictMin_of_stationary_rssd_of_CB {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_lip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    {M_T : ℝ} (hM_T : 0 ≤ M_T) (hT_bdd : ∀ y, |T y| ≤ M_T)
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT_grad : ∀ y, HasGradientAt T (gradT y) y)
    (hT_cont : Continuous T) (hgradT_cont : Continuous gradT)
    {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    {hessT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hgradT_fderiv : ∀ y, HasFDerivAt gradT (hessT y) y)
    (hhessT_cont : Continuous hessT) {M_hessT : ℝ} (hhessT_bdd : ∀ y, ‖hessT y‖ ≤ M_hessT)
    {C_4 : ℝ} (hC4 : 0 ≤ C_4)
    (hL4 : ∀ v : SobolevH1Vec Ω,
      Integrable (fun x ↦ ‖sobolevVecFun Ω v x‖ ^ 4)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ‖sobolevVecFun Ω v x‖ ^ 4 ≤
        4 * C_4 ^ 4 * ‖v‖ ^ 4)
    {μ lam K αhat : ℝ}
    (hcoer : ∀ u : displacementSubspace Ω, K * ‖u‖ ^ 2 ≤ elasticBilin μ lam u.1 u.1)
    (hα : 0 < αhat)
    (hα_CB : αhat *
      ((4 * Real.pi * R₀) *
        (M_T * ((volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))).toReal) ^ (1 / 2 : ℝ) +
          ‖imageL2 hΩ hR_m hR_bdd‖) * (2 * C_4 ^ 2 * M_hessT)) < K)
    {u : displacementSubspace Ω}
    (hu_el : ∀ v : displacementSubspace Ω,
      elasticBilin μ lam u.1 v.1 +
        αhat * rssdDiffDual hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont hgradT_bdd u.1 v.1 = 0) :
    ∀ w : displacementSubspace Ω, w ≠ u →
      adaptedDirFunctionalRSSD hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd μ lam αhat u.1 <
        adaptedDirFunctionalRSSD hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd μ lam αhat w.1 := by
  intro w hne
  obtain ⟨v, hwu, hv_pos⟩ := exists_sub_displacement_props hne
  obtain ⟨c, _, htaylor⟩ := taylor_adaptedDirFunctionalRSSD_at_stationary hR₀ hΩ_lip hΩ
    hR_m hR_bdd hT_grad hT_cont hT_bdd hgradT_cont hgradT_bdd
    hgradT_fderiv hhessT_cont hhessT_bdd hu_el v
  have hd2 := secondVariation_adaptedDirFunctionalRSSD_ge hR₀ hΩ_lip hΩ hR_m hR_bdd
    hT_cont hM_T hT_bdd hgradT_cont hgradT_bdd hhessT_cont hhessT_bdd
    hC4 hL4 hcoer hα.le (u.1 + c • v.1) v
  rw [hwu] at htaylor
  exact lt_of_eq_add_second_var
    (adaptedDirFunctionalRSSD hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd μ lam αhat u.1)
    (adaptedDirFunctionalRSSD hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd μ lam αhat w.1)
    (elasticBilin μ lam v.1 v.1)
    (rssdSecondDiffDual hR₀ hΩ_lip hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont hgradT_bdd
      hhessT_cont hhessT_bdd (u.1 + c • v.1) v.1 v.1)
    K αhat
    ((4 * Real.pi * R₀) *
      (M_T * ((volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))).toReal) ^ (1 / 2 : ℝ) +
        ‖imageL2 hΩ hR_m hR_bdd‖) * (2 * C_4 ^ 2 * M_hessT))
    (‖v‖ ^ 2) htaylor hd2 hα_CB hv_pos

/-- **Theorem 2 (`Article.tex` lines 618–705, Eq. `\eqref{eq:C_B}`, for $RSSD$)**:
on a bounded Lipschitz domain $\Omega \subseteq \text{ball } 0\ R_0 \subset \mathbb{R}^2$, if
$0 < \hat\alpha$ and $\hat\alpha C_B < K$ (i.e. $\hat\alpha < K / C_B$, where $K$ is the Korn
coercivity constant and $C_B$ is the second-variation constant of `\eqref{eq:C_B}`), then there
exists a weak solution $u^* \in H$ of `\eqref{eq:WeakDIRProblem}` that is a **strict global
minimizer** on $H$ of both the rescaled functional $\hat{\mathcal{J}}_{RSSD}$
(`\eqref{eq:PropsedDIRProblemAdapted}`) and the unscaled DIR functional $\mathcal{J}_{RSSD}$
(`\eqref{eq:ProposedDIRProblem}` for $\alpha = 1 / \hat\alpha > 0$). -/
theorem theorem2_rssd {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_lip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    {L_T : ℝ≥0} (hT_lip : LipschitzWith L_T T)
    {M_T : ℝ} (hM_T : 0 ≤ M_T) (hT_bdd : ∀ y, |T y| ≤ M_T)
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT_grad : ∀ y, HasGradientAt T (gradT y) y)
    {L_gradT : ℝ≥0} (hgradT_lip : LipschitzWith L_gradT gradT)
    {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    {hessT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hgradT_fderiv : ∀ y, HasFDerivAt gradT (hessT y) y)
    (hhessT_cont : Continuous hessT) {M_hessT : ℝ} (hhessT_bdd : ∀ y, ‖hessT y‖ ≤ M_hessT)
    {C_4 : ℝ} (hC4 : 0 ≤ C_4)
    (hL4 : ∀ v : SobolevH1Vec Ω,
      Integrable (fun x ↦ ‖sobolevVecFun Ω v x‖ ^ 4)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ‖sobolevVecFun Ω v x‖ ^ 4 ≤
        4 * C_4 ^ 4 * ‖v‖ ^ 4)
    {μ lam : ℝ} (ha : IsCoercive (elasticBilinOnH Ω μ lam))
    {K : ℝ} (hK : 0 < K)
    (hcoer : ∀ u : displacementSubspace Ω, K * ‖u‖ ^ 2 ≤ elasticBilin μ lam u.1 u.1)
    {αhat : ℝ} (hα : 0 < αhat)
    (hα_CB : αhat *
      ((4 * Real.pi * R₀) *
        (M_T * ((volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))).toReal) ^ (1 / 2 : ℝ) +
          ‖imageL2 hΩ hR_m hR_bdd‖) * (2 * C_4 ^ 2 * M_hessT)) < K) :
    ∃ u : displacementSubspace Ω,
      Function.IsFixedPt
        (barnafiOperator ha αhat
          (rssdForcingOnH hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd
            hgradT_lip.continuous hgradT_bdd)) u ∧
      (∀ w : displacementSubspace Ω, w ≠ u →
        adaptedDirFunctionalRSSD hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam αhat u.1 <
          adaptedDirFunctionalRSSD hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam αhat w.1) ∧
      (∀ w : displacementSubspace Ω, w ≠ u →
        dirFunctionalRSSD hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam αhat⁻¹ u.1 <
          dirFunctionalRSSD hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam αhat⁻¹ w.1) := by
  obtain ⟨u, hu_fp⟩ := exists_fixedPt_rssd hR₀ hΩ_lip hΩ hR_m hR_bdd hT_lip hM_T hT_bdd
    hgradT_lip hgradT_bdd ha hK hcoer hα
  have hu_el : ∀ v : displacementSubspace Ω,
      elasticBilin μ lam u.1 v.1 +
        αhat * rssdDiffDual hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd
          hgradT_lip.continuous hgradT_bdd u.1 v.1 = 0 :=
    (eulerLagrange_rssd_iff_isFixedPt hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd
      hgradT_lip.continuous hgradT_bdd ha αhat u).mpr hu_fp
  have hstrict := strictMin_of_stationary_rssd_of_CB hR₀ hΩ_lip hΩ hR_m hR_bdd hM_T hT_bdd
    hT_grad hT_lip.continuous hgradT_lip.continuous hgradT_bdd hgradT_fderiv hhessT_cont
    hhessT_bdd hC4 hL4 hcoer hα hα_CB hu_el
  refine ⟨u, hu_fp, hstrict, fun w hne ↦ ?_⟩
  have hα_inv : αhat⁻¹ ≠ 0 := inv_ne_zero hα.ne'
  rw [dirFunctionalRSSD_eq_mul_adapted hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam hα_inv,
    dirFunctionalRSSD_eq_mul_adapted hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam hα_inv,
    one_div, inv_inv]
  exact mul_lt_mul_of_pos_left (hstrict w hne) (inv_pos.mpr hα)

private theorem strictMin_of_stationary_rSharpRssd_of_CB {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_lip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    {M_T : ℝ} (hM_T : 0 ≤ M_T) (hT_bdd : ∀ y, |T y| ≤ M_T)
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT_grad : ∀ y, HasGradientAt T (gradT y) y)
    (hT_cont : Continuous T) (hgradT_cont : Continuous gradT)
    {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    {hessT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hgradT_fderiv : ∀ y, HasFDerivAt gradT (hessT y) y)
    (hhessT_cont : Continuous hessT) {M_hessT : ℝ} (hhessT_bdd : ∀ y, ‖hessT y‖ ≤ M_hessT)
    {C_4 : ℝ} (hC4 : 0 ≤ C_4)
    (hL4 : ∀ v : SobolevH1Vec Ω,
      Integrable (fun x ↦ ‖sobolevVecFun Ω v x‖ ^ 4)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ‖sobolevVecFun Ω v x‖ ^ 4 ≤
        4 * C_4 ^ 4 * ‖v‖ ^ 4)
    {μ lam K αhat : ℝ}
    (hcoer : ∀ u : displacementSubspace Ω, K * ‖u‖ ^ 2 ≤ elasticBilin μ lam u.1 u.1)
    (hα : 0 < αhat)
    (hα_CB : αhat *
      ((4 * Real.pi * R₀) ^ 2 *
        (M_T * ((volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))).toReal) ^ (1 / 2 : ℝ) +
          ‖imageL2 hΩ hR_m hR_bdd‖) * (2 * C_4 ^ 2 * M_hessT)) < K)
    {u : displacementSubspace Ω}
    (hu_el : ∀ v : displacementSubspace Ω,
      elasticBilin μ lam u.1 v.1 +
        αhat * rSharpRssdDiffDual hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont hgradT_bdd
          u.1 v.1 = 0) :
    ∀ w : displacementSubspace Ω, w ≠ u →
      adaptedDirFunctionalRSharpRSSD hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd μ lam αhat u.1 <
        adaptedDirFunctionalRSharpRSSD hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd μ lam αhat w.1 := by
  intro w hne
  obtain ⟨v, hwu, hv_pos⟩ := exists_sub_displacement_props hne
  obtain ⟨c, _, htaylor⟩ := taylor_adaptedDirFunctionalRSharpRSSD_at_stationary hR₀ hΩ_lip hΩ
    hR_m hR_bdd hT_grad hT_cont hT_bdd hgradT_cont hgradT_bdd
    hgradT_fderiv hhessT_cont hhessT_bdd hu_el v
  have hd2 := secondVariation_adaptedDirFunctionalRSharpRSSD_ge hR₀ hΩ_lip hΩ hR_m hR_bdd
    hT_cont hM_T hT_bdd hgradT_cont hgradT_bdd hhessT_cont hhessT_bdd
    hC4 hL4 hcoer hα.le (u.1 + c • v.1) v
  rw [hwu] at htaylor
  exact lt_of_eq_add_second_var
    (adaptedDirFunctionalRSharpRSSD hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd μ lam αhat u.1)
    (adaptedDirFunctionalRSharpRSSD hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd μ lam αhat w.1)
    (elasticBilin μ lam v.1 v.1)
    (rSharpRssdSecondDiffDual hR₀ hΩ_lip hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont hgradT_bdd
      hhessT_cont hhessT_bdd (u.1 + c • v.1) v.1 v.1)
    K αhat
    ((4 * Real.pi * R₀) ^ 2 *
      (M_T * ((volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))).toReal) ^ (1 / 2 : ℝ) +
        ‖imageL2 hΩ hR_m hR_bdd‖) * (2 * C_4 ^ 2 * M_hessT))
    (‖v‖ ^ 2) htaylor hd2 hα_CB hv_pos

/-- **Theorem 2 (`Article.tex` lines 618–705, for $R^\#RSSD$)**:
under $0 < \hat\alpha < K / C_{B, R^\#RSSD}$, there exists a weak solution $u^* \in H$ that is a
**strict global minimizer** on $H$ of both $\hat{\mathcal{J}}_{R^\#RSSD}$ and
$\mathcal{J}_{R^\#RSSD}$ (with $\alpha = 1 / \hat\alpha$). -/
theorem theorem2_rSharpRssd {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_lip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    {L_T : ℝ≥0} (hT_lip : LipschitzWith L_T T)
    {M_T : ℝ} (hM_T : 0 ≤ M_T) (hT_bdd : ∀ y, |T y| ≤ M_T)
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT_grad : ∀ y, HasGradientAt T (gradT y) y)
    {L_gradT : ℝ≥0} (hgradT_lip : LipschitzWith L_gradT gradT)
    {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    {hessT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hgradT_fderiv : ∀ y, HasFDerivAt gradT (hessT y) y)
    (hhessT_cont : Continuous hessT) {M_hessT : ℝ} (hhessT_bdd : ∀ y, ‖hessT y‖ ≤ M_hessT)
    {C_4 : ℝ} (hC4 : 0 ≤ C_4)
    (hL4 : ∀ v : SobolevH1Vec Ω,
      Integrable (fun x ↦ ‖sobolevVecFun Ω v x‖ ^ 4)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ‖sobolevVecFun Ω v x‖ ^ 4 ≤
        4 * C_4 ^ 4 * ‖v‖ ^ 4)
    {μ lam : ℝ} (ha : IsCoercive (elasticBilinOnH Ω μ lam))
    {K : ℝ} (hK : 0 < K)
    (hcoer : ∀ u : displacementSubspace Ω, K * ‖u‖ ^ 2 ≤ elasticBilin μ lam u.1 u.1)
    {αhat : ℝ} (hα : 0 < αhat)
    (hα_CB : αhat *
      ((4 * Real.pi * R₀) ^ 2 *
        (M_T * ((volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))).toReal) ^ (1 / 2 : ℝ) +
          ‖imageL2 hΩ hR_m hR_bdd‖) * (2 * C_4 ^ 2 * M_hessT)) < K) :
    ∃ u : displacementSubspace Ω,
      Function.IsFixedPt
        (barnafiOperator ha αhat
          (rSharpRssdForcingOnH hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd
            hgradT_lip.continuous hgradT_bdd)) u ∧
      (∀ w : displacementSubspace Ω, w ≠ u →
        adaptedDirFunctionalRSharpRSSD hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam αhat
            u.1 <
          adaptedDirFunctionalRSharpRSSD hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam αhat
            w.1) ∧
      (∀ w : displacementSubspace Ω, w ≠ u →
        dirFunctionalRSharpRSSD hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam αhat⁻¹
            u.1 <
          dirFunctionalRSharpRSSD hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam αhat⁻¹
            w.1) := by
  obtain ⟨u, hu_fp⟩ := exists_fixedPt_rSharpRssd hR₀ hΩ_lip hΩ hR_m hR_bdd hT_lip hM_T hT_bdd
    hgradT_lip hgradT_bdd ha hK hcoer hα
  have hu_el : ∀ v : displacementSubspace Ω,
      elasticBilin μ lam u.1 v.1 +
        αhat * rSharpRssdDiffDual hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd
          hgradT_lip.continuous hgradT_bdd u.1 v.1 = 0 :=
    (eulerLagrange_rSharpRssd_iff_isFixedPt hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd
      hgradT_lip.continuous hgradT_bdd ha αhat u).mpr hu_fp
  have hstrict := strictMin_of_stationary_rSharpRssd_of_CB hR₀ hΩ_lip hΩ hR_m hR_bdd hM_T hT_bdd
    hT_grad hT_lip.continuous hgradT_lip.continuous hgradT_bdd hgradT_fderiv hhessT_cont
    hhessT_bdd hC4 hL4 hcoer hα hα_CB hu_el
  refine ⟨u, hu_fp, hstrict, fun w hne ↦ ?_⟩
  have hα_inv : αhat⁻¹ ≠ 0 := inv_ne_zero hα.ne'
  rw [dirFunctionalRSharpRSSD_eq_mul_adapted hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam
      hα_inv,
    dirFunctionalRSharpRSSD_eq_mul_adapted hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam
      hα_inv,
    one_div, inv_inv]
  exact mul_lt_mul_of_pos_left (hstrict w hne) (inv_pos.mpr hα)

/-- **Theorem 2, Uniqueness (`Article.tex` lines 626–628, for $RSSD$)**:
under $0 < \hat\alpha$, $\hat\alpha C_B < K$, and $\hat\alpha C L_F < 1$ ($C = 1 / K$, i.e.
$\hat\alpha < \min\{K / C_B, 1 / (C L_F)\}$ when $C_B, L_F > 0$), there exists a **unique**
Barnafi fixed point, a **unique** weak Euler--Lagrange solution, and a **unique** global minimizer
on $H$ of both $\hat{\mathcal{J}}_{RSSD}$ and $\mathcal{J}_{RSSD}$ ($\alpha = \hat\alpha^{-1}$). -/
theorem theorem2_unique_rssd {R₀ : ℝ} (hR₀ : 0 < R₀) {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_lip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    {L_T : ℝ≥0} (hT_lip : LipschitzWith L_T T) {M_T : ℝ} (hM_T : 0 ≤ M_T)
    (hT_bdd : ∀ y, |T y| ≤ M_T) {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT_grad : ∀ y, HasGradientAt T (gradT y) y) {L_gradT : ℝ≥0}
    (hgradT_lip : LipschitzWith L_gradT gradT) {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    {hessT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hgradT_fderiv : ∀ y, HasFDerivAt gradT (hessT y) y) (hhessT_cont : Continuous hessT)
    {M_hessT : ℝ} (hhessT_bdd : ∀ y, ‖hessT y‖ ≤ M_hessT) {C_4 : ℝ} (hC4 : 0 ≤ C_4)
    (hL4 : ∀ v : SobolevH1Vec Ω,
      Integrable (fun x ↦ ‖sobolevVecFun Ω v x‖ ^ 4)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ‖sobolevVecFun Ω v x‖ ^ 4 ≤
        4 * C_4 ^ 4 * ‖v‖ ^ 4)
    {μ lam : ℝ} (ha : IsCoercive (elasticBilinOnH Ω μ lam)) {K : ℝ} (hK : 0 < K)
    (hcoer : ∀ u : displacementSubspace Ω, K * ‖u‖ ^ 2 ≤ elasticBilin μ lam u.1 u.1)
    {αhat : ℝ} (hα : 0 < αhat)
    (hα_CB : αhat *
      ((4 * Real.pi * R₀) *
        (M_T * ((volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))).toReal) ^ (1 / 2 : ℝ) +
          ‖imageL2 hΩ hR_m hR_bdd‖) * (2 * C_4 ^ 2 * M_hessT)) < K)
    (hsmall : αhat * (1 / K) *
      ((4 * Real.pi * R₀) * (M_gradT * (L_T : ℝ) + (M_T + M_R) * (L_gradT : ℝ))) < 1) :
    (∃! u : displacementSubspace Ω,
      Function.IsFixedPt
        (barnafiOperator ha αhat
          (rssdForcingOnH hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd
            hgradT_lip.continuous hgradT_bdd)) u) ∧
    (∃! u : displacementSubspace Ω,
      ∀ v : displacementSubspace Ω,
        elasticBilin μ lam u.1 v.1 +
          αhat * rssdDiffDual hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd
            hgradT_lip.continuous hgradT_bdd u.1 v.1 = 0) ∧
    (∃! u : displacementSubspace Ω,
      ∀ w : displacementSubspace Ω,
        adaptedDirFunctionalRSSD hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam αhat u.1 ≤
          adaptedDirFunctionalRSSD hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam αhat w.1) ∧
    (∃! u : displacementSubspace Ω,
      ∀ w : displacementSubspace Ω,
        dirFunctionalRSSD hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam αhat⁻¹ u.1 ≤
          dirFunctionalRSSD hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam αhat⁻¹ w.1) := by
  have hfp := existsUnique_fixedPt_rssd hR₀ hΩ_lip hΩ hR_m hR_bdd hT_lip hM_T hT_bdd
    hgradT_lip hgradT_bdd ha hK hcoer hα hsmall
  have hel := existsUnique_of_iff
    (eulerLagrange_rssd_iff_isFixedPt hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd
      hgradT_lip.continuous hgradT_bdd ha αhat) hfp
  rcases hel with ⟨u, hu_el, hu_el_eq⟩
  have hstrict_hat := strictMin_of_stationary_rssd_of_CB hR₀ hΩ_lip hΩ hR_m hR_bdd hM_T hT_bdd
    hT_grad hT_lip.continuous hgradT_lip.continuous hgradT_bdd hgradT_fderiv hhessT_cont
    hhessT_bdd hC4 hL4 hcoer hα hα_CB hu_el
  have hstrict_dir : ∀ w : displacementSubspace Ω, w ≠ u →
      dirFunctionalRSSD hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam αhat⁻¹ u.1 <
        dirFunctionalRSSD hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam αhat⁻¹ w.1 := by
    intro w hne
    have hα_inv : αhat⁻¹ ≠ 0 := inv_ne_zero hα.ne'
    rw [dirFunctionalRSSD_eq_mul_adapted hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam hα_inv,
      dirFunctionalRSSD_eq_mul_adapted hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam hα_inv,
      one_div, inv_inv]
    exact mul_lt_mul_of_pos_left (hstrict_hat w hne) (inv_pos.mpr hα)
  exact ⟨hfp, ⟨u, hu_el, hu_el_eq⟩,
    existsUnique_min_of_strictMin hstrict_hat, existsUnique_min_of_strictMin hstrict_dir⟩

/-- **Theorem 2, Uniqueness (`Article.tex` lines 626–628, for $R^\#RSSD$)**:
under $0 < \hat\alpha$, $\hat\alpha C_{B, R^\#RSSD} < K$, and $\hat\alpha C L_{F, R^\#RSSD} < 1$
($C = 1 / K$, i.e. $\hat\alpha < \min\{K / C_B, 1 / (C L_F)\}$ when $C_B, L_F > 0$), there exists
a **unique** Barnafi fixed point, a **unique** weak Euler--Lagrange solution, and a **unique**
global minimizer on $H$ of both $\hat{\mathcal{J}}_{R^\#RSSD}$ and $\mathcal{J}_{R^\#RSSD}$
($\alpha = \hat\alpha^{-1}$). -/
theorem theorem2_unique_rSharpRssd {R₀ : ℝ} (hR₀ : 0 < R₀) {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_lip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    {L_T : ℝ≥0} (hT_lip : LipschitzWith L_T T) {M_T : ℝ} (hM_T : 0 ≤ M_T)
    (hT_bdd : ∀ y, |T y| ≤ M_T) {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT_grad : ∀ y, HasGradientAt T (gradT y) y) {L_gradT : ℝ≥0}
    (hgradT_lip : LipschitzWith L_gradT gradT) {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    {hessT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hgradT_fderiv : ∀ y, HasFDerivAt gradT (hessT y) y) (hhessT_cont : Continuous hessT)
    {M_hessT : ℝ} (hhessT_bdd : ∀ y, ‖hessT y‖ ≤ M_hessT) {C_4 : ℝ} (hC4 : 0 ≤ C_4)
    (hL4 : ∀ v : SobolevH1Vec Ω,
      Integrable (fun x ↦ ‖sobolevVecFun Ω v x‖ ^ 4)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ‖sobolevVecFun Ω v x‖ ^ 4 ≤
        4 * C_4 ^ 4 * ‖v‖ ^ 4)
    {μ lam : ℝ} (ha : IsCoercive (elasticBilinOnH Ω μ lam)) {K : ℝ} (hK : 0 < K)
    (hcoer : ∀ u : displacementSubspace Ω, K * ‖u‖ ^ 2 ≤ elasticBilin μ lam u.1 u.1)
    {αhat : ℝ} (hα : 0 < αhat)
    (hα_CB : αhat *
      ((4 * Real.pi * R₀) ^ 2 *
        (M_T * ((volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))).toReal) ^ (1 / 2 : ℝ) +
          ‖imageL2 hΩ hR_m hR_bdd‖) * (2 * C_4 ^ 2 * M_hessT)) < K)
    (hsmall : αhat * (1 / K) *
      ((4 * Real.pi * R₀) ^ 2 * (M_gradT * (L_T : ℝ) + (M_T + M_R) * (L_gradT : ℝ))) < 1) :
    (∃! u : displacementSubspace Ω,
      Function.IsFixedPt
        (barnafiOperator ha αhat
          (rSharpRssdForcingOnH hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd
            hgradT_lip.continuous hgradT_bdd)) u) ∧
    (∃! u : displacementSubspace Ω,
      ∀ v : displacementSubspace Ω,
        elasticBilin μ lam u.1 v.1 +
          αhat * rSharpRssdDiffDual hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd
            hgradT_lip.continuous hgradT_bdd u.1 v.1 = 0) ∧
    (∃! u : displacementSubspace Ω,
      ∀ w : displacementSubspace Ω,
        adaptedDirFunctionalRSharpRSSD hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam αhat
            u.1 ≤
          adaptedDirFunctionalRSharpRSSD hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam αhat
            w.1) ∧
    (∃! u : displacementSubspace Ω,
      ∀ w : displacementSubspace Ω,
        dirFunctionalRSharpRSSD hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam αhat⁻¹
            u.1 ≤
          dirFunctionalRSharpRSSD hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam αhat⁻¹
            w.1) := by
  have hfp := existsUnique_fixedPt_rSharpRssd hR₀ hΩ_lip hΩ hR_m hR_bdd hT_lip hM_T hT_bdd
    hgradT_lip hgradT_bdd ha hK hcoer hα hsmall
  have hel := existsUnique_of_iff
    (eulerLagrange_rSharpRssd_iff_isFixedPt hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd
      hgradT_lip.continuous hgradT_bdd ha αhat) hfp
  rcases hel with ⟨u, hu_el, hu_el_eq⟩
  have hstrict_hat := strictMin_of_stationary_rSharpRssd_of_CB hR₀ hΩ_lip hΩ hR_m hR_bdd hM_T
    hT_bdd hT_grad hT_lip.continuous hgradT_lip.continuous hgradT_bdd hgradT_fderiv hhessT_cont
    hhessT_bdd hC4 hL4 hcoer hα hα_CB hu_el
  have hstrict_dir : ∀ w : displacementSubspace Ω, w ≠ u →
      dirFunctionalRSharpRSSD hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam αhat⁻¹ u.1 <
        dirFunctionalRSharpRSSD hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam αhat⁻¹ w.1 := by
    intro w hne
    have hα_inv : αhat⁻¹ ≠ 0 := inv_ne_zero hα.ne'
    rw [dirFunctionalRSharpRSSD_eq_mul_adapted hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam
        hα_inv,
      dirFunctionalRSharpRSSD_eq_mul_adapted hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam
        hα_inv,
      one_div, inv_inv]
    exact mul_lt_mul_of_pos_left (hstrict_hat w hne) (inv_pos.mpr hα)
  exact ⟨hfp, ⟨u, hu_el, hu_el_eq⟩,
    existsUnique_min_of_strictMin hstrict_hat, existsUnique_min_of_strictMin hstrict_dir⟩

/-- Uniform bound on the Taylor remainder
$r_{u, 2}(v) = \frac{1}{2} D^2\mathcal{D}_{RSSD}(R, T; u)[v, v]$ (Section 4, Theorem 3 proof):
$|r_{u, 2}(v)| \le C_{BC} \|v\|_H^2$ where
$C_{BC} = \frac{1}{2}\bigl(4\pi R_0 M_{\nabla T}^2 + C_B\bigr)$. -/
theorem abs_half_rssdSecondDiffDual_le {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_lip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    (hT_cont : Continuous T) {M_T : ℝ} (hM_T : 0 ≤ M_T) (hT_bdd : ∀ y, |T y| ≤ M_T)
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hgradT_cont : Continuous gradT) {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    {hessT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hhessT_cont : Continuous hessT) {M_hessT : ℝ} (hhessT_bdd : ∀ y, ‖hessT y‖ ≤ M_hessT)
    {C_4 : ℝ} (hC4 : 0 ≤ C_4)
    (hL4 : ∀ v : SobolevH1Vec Ω,
      Integrable (fun x ↦ ‖sobolevVecFun Ω v x‖ ^ 4)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ‖sobolevVecFun Ω v x‖ ^ 4 ≤
        4 * C_4 ^ 4 * ‖v‖ ^ 4)
    (u : SobolevH1Vec Ω) (v : displacementSubspace Ω) :
    |(1 / 2 : ℝ) * rssdSecondDiffDual hR₀ hΩ_lip hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont
        hgradT_bdd hhessT_cont hhessT_bdd u v.1 v.1| ≤
      ((1 / 2 : ℝ) * ((4 * Real.pi * R₀) * M_gradT ^ 2 +
        (4 * Real.pi * R₀) *
          (M_T * ((volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))).toReal) ^ (1 / 2 : ℝ) +
            ‖imageL2 hΩ hR_m hR_bdd‖) * (2 * C_4 ^ 2 * M_hessT))) * ‖v‖ ^ 2 := by
  have hM_gradT : 0 ≤ M_gradT := (norm_nonneg _).trans (hgradT_bdd 0)
  have hM_hessT : 0 ≤ M_hessT := (norm_nonneg _).trans (hhessT_bdd 0)
  have hd_norm : ‖warpedDerivL2 Ω hgradT_cont hgradT_bdd u v.1‖ ≤ M_gradT * ‖v‖ :=
    (norm_warpedDerivL2_le Ω hgradT_cont hgradT_bdd u v.1).trans
      (mul_le_mul_of_nonneg_left (norm_sobolevH1VecValueL_le v.1) hM_gradT)
  have hterm1 :
      |⟪radonNormalOp hR₀ hΩ (warpedDerivL2 Ω hgradT_cont hgradT_bdd u v.1),
          warpedDerivL2 Ω hgradT_cont hgradT_bdd u v.1⟫_ℝ| ≤
        (4 * Real.pi * R₀) * M_gradT ^ 2 * ‖v‖ ^ 2 := by
    calc |⟪radonNormalOp hR₀ hΩ (warpedDerivL2 Ω hgradT_cont hgradT_bdd u v.1),
            warpedDerivL2 Ω hgradT_cont hgradT_bdd u v.1⟫_ℝ|
        ≤ ‖radonNormalOp hR₀ hΩ (warpedDerivL2 Ω hgradT_cont hgradT_bdd u v.1)‖ *
            ‖warpedDerivL2 Ω hgradT_cont hgradT_bdd u v.1‖ := abs_real_inner_le_norm _ _
      _ ≤ ((4 * Real.pi * R₀) * ‖warpedDerivL2 Ω hgradT_cont hgradT_bdd u v.1‖) *
            ‖warpedDerivL2 Ω hgradT_cont hgradT_bdd u v.1‖ :=
          mul_le_mul_of_nonneg_right
            (((radonNormalOp hR₀ hΩ).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (norm_radonNormalOp_le hR₀ hΩ) (norm_nonneg _)))
            (norm_nonneg _)
      _ ≤ ((4 * Real.pi * R₀) * (M_gradT * ‖v‖)) * (M_gradT * ‖v‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hd_norm (by positivity)) hd_norm
            (norm_nonneg _) (by positivity)
      _ = (4 * Real.pi * R₀) * M_gradT ^ 2 * ‖v‖ ^ 2 := by ring
  have hterm2 := abs_rssdSecondDiffDual_second_le hR₀ hΩ_lip hΩ hR_m hR_bdd
    hT_cont hM_T hT_bdd hhessT_cont hhessT_bdd hC4 hL4 u v
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2), rssdSecondDiffDual_apply]
  calc (1 / 2 : ℝ) *
        |⟪radonNormalOp hR₀ hΩ (warpedDerivL2 Ω hgradT_cont hgradT_bdd u v.1),
            warpedDerivL2 Ω hgradT_cont hgradT_bdd u v.1⟫_ℝ +
          ⟪radonNormalOp hR₀ hΩ (warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd u),
            warpedSecondDerivL2 hΩ_lip hhessT_cont hhessT_bdd u v.1 v.1⟫_ℝ|
      ≤ (1 / 2 : ℝ) *
          (|⟪radonNormalOp hR₀ hΩ (warpedDerivL2 Ω hgradT_cont hgradT_bdd u v.1),
              warpedDerivL2 Ω hgradT_cont hgradT_bdd u v.1⟫_ℝ| +
            |⟪radonNormalOp hR₀ hΩ (warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd u),
              warpedSecondDerivL2 hΩ_lip hhessT_cont hhessT_bdd u v.1 v.1⟫_ℝ|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
    _ ≤ (1 / 2 : ℝ) *
          ((4 * Real.pi * R₀) * M_gradT ^ 2 * ‖v‖ ^ 2 +
            ((4 * Real.pi * R₀) *
              (M_T * ((volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))).toReal) ^ (1 / 2 : ℝ) +
                ‖imageL2 hΩ hR_m hR_bdd‖) * (2 * C_4 ^ 2 * M_hessT)) * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by positivity)
    _ = ((1 / 2 : ℝ) * ((4 * Real.pi * R₀) * M_gradT ^ 2 +
          (4 * Real.pi * R₀) *
            (M_T * ((volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))).toReal) ^ (1 / 2 : ℝ) +
              ‖imageL2 hΩ hR_m hR_bdd‖) * (2 * C_4 ^ 2 * M_hessT))) * ‖v‖ ^ 2 := by ring

/-- Uniform bound on the Taylor remainder
$r_{u, 2}(v) = \frac{1}{2} D^2\mathcal{D}_{R^\#RSSD}(R, T; u)[v, v]$. -/
theorem abs_half_rSharpRssdSecondDiffDual_le {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_lip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    (hT_cont : Continuous T) {M_T : ℝ} (hM_T : 0 ≤ M_T) (hT_bdd : ∀ y, |T y| ≤ M_T)
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hgradT_cont : Continuous gradT) {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    {hessT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hhessT_cont : Continuous hessT) {M_hessT : ℝ} (hhessT_bdd : ∀ y, ‖hessT y‖ ≤ M_hessT)
    {C_4 : ℝ} (hC4 : 0 ≤ C_4)
    (hL4 : ∀ v : SobolevH1Vec Ω,
      Integrable (fun x ↦ ‖sobolevVecFun Ω v x‖ ^ 4)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ‖sobolevVecFun Ω v x‖ ^ 4 ≤
        4 * C_4 ^ 4 * ‖v‖ ^ 4)
    (u : SobolevH1Vec Ω) (v : displacementSubspace Ω) :
    |(1 / 2 : ℝ) * rSharpRssdSecondDiffDual hR₀ hΩ_lip hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont
        hgradT_bdd hhessT_cont hhessT_bdd u v.1 v.1| ≤
      ((1 / 2 : ℝ) * ((4 * Real.pi * R₀) ^ 2 * M_gradT ^ 2 +
        (4 * Real.pi * R₀) ^ 2 *
          (M_T * ((volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))).toReal) ^ (1 / 2 : ℝ) +
            ‖imageL2 hΩ hR_m hR_bdd‖) * (2 * C_4 ^ 2 * M_hessT))) * ‖v‖ ^ 2 := by
  have hM_gradT : 0 ≤ M_gradT := (norm_nonneg _).trans (hgradT_bdd 0)
  have hM_hessT : 0 ≤ M_hessT := (norm_nonneg _).trans (hhessT_bdd 0)
  have hd_norm : ‖warpedDerivL2 Ω hgradT_cont hgradT_bdd u v.1‖ ≤ M_gradT * ‖v‖ :=
    (norm_warpedDerivL2_le Ω hgradT_cont hgradT_bdd u v.1).trans
      (mul_le_mul_of_nonneg_left (norm_sobolevH1VecValueL_le v.1) hM_gradT)
  have hterm1 :
      |⟪backprojNormalOp hR₀ hΩ (warpedDerivL2 Ω hgradT_cont hgradT_bdd u v.1),
          warpedDerivL2 Ω hgradT_cont hgradT_bdd u v.1⟫_ℝ| ≤
        (4 * Real.pi * R₀) ^ 2 * M_gradT ^ 2 * ‖v‖ ^ 2 := by
    calc |⟪backprojNormalOp hR₀ hΩ (warpedDerivL2 Ω hgradT_cont hgradT_bdd u v.1),
            warpedDerivL2 Ω hgradT_cont hgradT_bdd u v.1⟫_ℝ|
        ≤ ‖backprojNormalOp hR₀ hΩ (warpedDerivL2 Ω hgradT_cont hgradT_bdd u v.1)‖ *
            ‖warpedDerivL2 Ω hgradT_cont hgradT_bdd u v.1‖ := abs_real_inner_le_norm _ _
      _ ≤ ((4 * Real.pi * R₀) ^ 2 * ‖warpedDerivL2 Ω hgradT_cont hgradT_bdd u v.1‖) *
            ‖warpedDerivL2 Ω hgradT_cont hgradT_bdd u v.1‖ :=
          mul_le_mul_of_nonneg_right
            (((backprojNormalOp hR₀ hΩ).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (norm_backprojNormalOp_le hR₀ hΩ) (norm_nonneg _)))
            (norm_nonneg _)
      _ ≤ ((4 * Real.pi * R₀) ^ 2 * (M_gradT * ‖v‖)) * (M_gradT * ‖v‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hd_norm (by positivity)) hd_norm
            (norm_nonneg _) (by positivity)
      _ = (4 * Real.pi * R₀) ^ 2 * M_gradT ^ 2 * ‖v‖ ^ 2 := by ring
  have hterm2 := abs_rSharpRssdSecondDiffDual_second_le hR₀ hΩ_lip hΩ hR_m hR_bdd
    hT_cont hM_T hT_bdd hhessT_cont hhessT_bdd hC4 hL4 u v
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2), rSharpRssdSecondDiffDual_apply]
  calc (1 / 2 : ℝ) *
        |⟪backprojNormalOp hR₀ hΩ (warpedDerivL2 Ω hgradT_cont hgradT_bdd u v.1),
            warpedDerivL2 Ω hgradT_cont hgradT_bdd u v.1⟫_ℝ +
          ⟪backprojNormalOp hR₀ hΩ (warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd u),
            warpedSecondDerivL2 hΩ_lip hhessT_cont hhessT_bdd u v.1 v.1⟫_ℝ|
      ≤ (1 / 2 : ℝ) *
          (|⟪backprojNormalOp hR₀ hΩ (warpedDerivL2 Ω hgradT_cont hgradT_bdd u v.1),
              warpedDerivL2 Ω hgradT_cont hgradT_bdd u v.1⟫_ℝ| +
            |⟪backprojNormalOp hR₀ hΩ (warpedResidualL2 hΩ hR_m hR_bdd hT_cont hT_bdd u),
              warpedSecondDerivL2 hΩ_lip hhessT_cont hhessT_bdd u v.1 v.1⟫_ℝ|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
    _ ≤ (1 / 2 : ℝ) *
          ((4 * Real.pi * R₀) ^ 2 * M_gradT ^ 2 * ‖v‖ ^ 2 +
            ((4 * Real.pi * R₀) ^ 2 *
              (M_T * ((volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))).toReal) ^ (1 / 2 : ℝ) +
                ‖imageL2 hΩ hR_m hR_bdd‖) * (2 * C_4 ^ 2 * M_hessT)) * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by positivity)
    _ = ((1 / 2 : ℝ) * ((4 * Real.pi * R₀) ^ 2 * M_gradT ^ 2 +
          (4 * Real.pi * R₀) ^ 2 *
            (M_T * ((volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))).toReal) ^ (1 / 2 : ℝ) +
              ‖imageL2 hΩ hR_m hR_bdd‖) * (2 * C_4 ^ 2 * M_hessT))) * ‖v‖ ^ 2 := by ring

private theorem strictMin_of_stationary_rssd_of_CBC {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_lip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    {M_T : ℝ} (hM_T : 0 ≤ M_T) (hT_bdd : ∀ y, |T y| ≤ M_T)
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT_grad : ∀ y, HasGradientAt T (gradT y) y)
    (hT_cont : Continuous T) (hgradT_cont : Continuous gradT)
    {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    {hessT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hgradT_fderiv : ∀ y, HasFDerivAt gradT (hessT y) y)
    (hhessT_cont : Continuous hessT) {M_hessT : ℝ} (hhessT_bdd : ∀ y, ‖hessT y‖ ≤ M_hessT)
    {C_4 : ℝ} (hC4 : 0 ≤ C_4)
    (hL4 : ∀ v : SobolevH1Vec Ω,
      Integrable (fun x ↦ ‖sobolevVecFun Ω v x‖ ^ 4)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ‖sobolevVecFun Ω v x‖ ^ 4 ≤
        4 * C_4 ^ 4 * ‖v‖ ^ 4)
    {μ lam C_coe αhat : ℝ}
    (hcoer : ∀ u : displacementSubspace Ω, C_coe * ‖u‖ ^ 2 ≤ elasticBilin μ lam u.1 u.1)
    (hα : 0 < αhat)
    (hα_CBC : 2 * αhat *
      ((1 / 2 : ℝ) * ((4 * Real.pi * R₀) * M_gradT ^ 2 +
        (4 * Real.pi * R₀) *
          (M_T * ((volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))).toReal) ^ (1 / 2 : ℝ) +
            ‖imageL2 hΩ hR_m hR_bdd‖) * (2 * C_4 ^ 2 * M_hessT))) < C_coe)
    {u : displacementSubspace Ω}
    (hu_el : ∀ v : displacementSubspace Ω,
      elasticBilin μ lam u.1 v.1 +
        αhat * rssdDiffDual hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont hgradT_bdd u.1 v.1 = 0) :
    ∀ w : displacementSubspace Ω, w ≠ u →
      adaptedDirFunctionalRSSD hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd μ lam αhat u.1 <
        adaptedDirFunctionalRSSD hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd μ lam αhat w.1 := by
  intro w hne
  obtain ⟨v, hwu, hv_pos⟩ := exists_sub_displacement_props hne
  obtain ⟨c, _, htaylor⟩ := taylor_adaptedDirFunctionalRSSD_at_stationary hR₀ hΩ_lip hΩ
    hR_m hR_bdd hT_grad hT_cont hT_bdd hgradT_cont hgradT_bdd
    hgradT_fderiv hhessT_cont hhessT_bdd hu_el v
  have hrem := (abs_le.mp (abs_half_rssdSecondDiffDual_le hR₀ hΩ_lip hΩ hR_m hR_bdd
    hT_cont hM_T hT_bdd hgradT_cont hgradT_bdd hhessT_cont hhessT_bdd
    hC4 hL4 (u.1 + c • v.1) v)).1
  have ha_v := hcoer v
  rw [hwu] at htaylor
  exact lt_of_eq_add_rem
    (adaptedDirFunctionalRSSD hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd μ lam αhat u.1)
    (adaptedDirFunctionalRSSD hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd μ lam αhat w.1)
    (elasticBilin μ lam v.1 v.1)
    ((1 / 2 : ℝ) * rssdSecondDiffDual hR₀ hΩ_lip hΩ hR_m hR_bdd hT_cont hT_bdd
      hgradT_cont hgradT_bdd hhessT_cont hhessT_bdd (u.1 + c • v.1) v.1 v.1)
    C_coe αhat
    ((1 / 2 : ℝ) * ((4 * Real.pi * R₀) * M_gradT ^ 2 +
      (4 * Real.pi * R₀) *
        (M_T * ((volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))).toReal) ^ (1 / 2 : ℝ) +
          ‖imageL2 hΩ hR_m hR_bdd‖) * (2 * C_4 ^ 2 * M_hessT)))
    (‖v‖ ^ 2) htaylor hrem ha_v hα hα_CBC hv_pos

/-- **Theorem 3 (`Article.tex` lines 714–761, Eq. `\eqref{eq:condalpha}`, for $RSSD$)**:
using the second-order Taylor remainder $|r_{u^*, 2}(v)| \le C_{BC} \|v\|_H^2$, if
$0 < \hat\alpha$ and $2 \hat\alpha C_{BC} < C_{coe}$ (i.e. $\hat\alpha < C_{coe} / (2 C_{BC})$),
then there exists a weak solution $u^* \in H$ that is a **strict global minimizer** on $H$ of
both $\hat{\mathcal{J}}_{RSSD}$ and $\mathcal{J}_{RSSD}$ (with $\alpha = 1 / \hat\alpha$). -/
theorem theorem3_rssd {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_lip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    {L_T : ℝ≥0} (hT_lip : LipschitzWith L_T T)
    {M_T : ℝ} (hM_T : 0 ≤ M_T) (hT_bdd : ∀ y, |T y| ≤ M_T)
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT_grad : ∀ y, HasGradientAt T (gradT y) y)
    {L_gradT : ℝ≥0} (hgradT_lip : LipschitzWith L_gradT gradT)
    {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    {hessT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hgradT_fderiv : ∀ y, HasFDerivAt gradT (hessT y) y)
    (hhessT_cont : Continuous hessT) {M_hessT : ℝ} (hhessT_bdd : ∀ y, ‖hessT y‖ ≤ M_hessT)
    {C_4 : ℝ} (hC4 : 0 ≤ C_4)
    (hL4 : ∀ v : SobolevH1Vec Ω,
      Integrable (fun x ↦ ‖sobolevVecFun Ω v x‖ ^ 4)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ‖sobolevVecFun Ω v x‖ ^ 4 ≤
        4 * C_4 ^ 4 * ‖v‖ ^ 4)
    {μ lam : ℝ} (ha : IsCoercive (elasticBilinOnH Ω μ lam))
    {C_coe : ℝ} (hCcoe : 0 < C_coe)
    (hcoer : ∀ u : displacementSubspace Ω, C_coe * ‖u‖ ^ 2 ≤ elasticBilin μ lam u.1 u.1)
    {αhat : ℝ} (hα : 0 < αhat)
    (hα_CBC : 2 * αhat *
      ((1 / 2 : ℝ) * ((4 * Real.pi * R₀) * M_gradT ^ 2 +
        (4 * Real.pi * R₀) *
          (M_T * ((volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))).toReal) ^ (1 / 2 : ℝ) +
            ‖imageL2 hΩ hR_m hR_bdd‖) * (2 * C_4 ^ 2 * M_hessT))) < C_coe) :
    ∃ u : displacementSubspace Ω,
      Function.IsFixedPt
        (barnafiOperator ha αhat
          (rssdForcingOnH hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd
            hgradT_lip.continuous hgradT_bdd)) u ∧
      (∀ w : displacementSubspace Ω, w ≠ u →
        adaptedDirFunctionalRSSD hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam αhat u.1 <
          adaptedDirFunctionalRSSD hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam αhat w.1) ∧
      (∀ w : displacementSubspace Ω, w ≠ u →
        dirFunctionalRSSD hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam αhat⁻¹ u.1 <
          dirFunctionalRSSD hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam αhat⁻¹ w.1) := by
  obtain ⟨u, hu_fp⟩ := exists_fixedPt_rssd hR₀ hΩ_lip hΩ hR_m hR_bdd hT_lip hM_T hT_bdd
    hgradT_lip hgradT_bdd ha hCcoe hcoer hα
  have hu_el : ∀ v : displacementSubspace Ω,
      elasticBilin μ lam u.1 v.1 +
        αhat * rssdDiffDual hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd
          hgradT_lip.continuous hgradT_bdd u.1 v.1 = 0 :=
    (eulerLagrange_rssd_iff_isFixedPt hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd
      hgradT_lip.continuous hgradT_bdd ha αhat u).mpr hu_fp
  have hstrict := strictMin_of_stationary_rssd_of_CBC hR₀ hΩ_lip hΩ hR_m hR_bdd hM_T hT_bdd
    hT_grad hT_lip.continuous hgradT_lip.continuous hgradT_bdd hgradT_fderiv hhessT_cont
    hhessT_bdd hC4 hL4 hcoer hα hα_CBC hu_el
  refine ⟨u, hu_fp, hstrict, fun w hne ↦ ?_⟩
  have hα_inv : αhat⁻¹ ≠ 0 := inv_ne_zero hα.ne'
  rw [dirFunctionalRSSD_eq_mul_adapted hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam hα_inv,
    dirFunctionalRSSD_eq_mul_adapted hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam hα_inv,
    one_div, inv_inv]
  exact mul_lt_mul_of_pos_left (hstrict w hne) (inv_pos.mpr hα)

private theorem strictMin_of_stationary_rSharpRssd_of_CBC {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_lip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    {M_T : ℝ} (hM_T : 0 ≤ M_T) (hT_bdd : ∀ y, |T y| ≤ M_T)
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT_grad : ∀ y, HasGradientAt T (gradT y) y)
    (hT_cont : Continuous T) (hgradT_cont : Continuous gradT)
    {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    {hessT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hgradT_fderiv : ∀ y, HasFDerivAt gradT (hessT y) y)
    (hhessT_cont : Continuous hessT) {M_hessT : ℝ} (hhessT_bdd : ∀ y, ‖hessT y‖ ≤ M_hessT)
    {C_4 : ℝ} (hC4 : 0 ≤ C_4)
    (hL4 : ∀ v : SobolevH1Vec Ω,
      Integrable (fun x ↦ ‖sobolevVecFun Ω v x‖ ^ 4)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ‖sobolevVecFun Ω v x‖ ^ 4 ≤
        4 * C_4 ^ 4 * ‖v‖ ^ 4)
    {μ lam C_coe αhat : ℝ}
    (hcoer : ∀ u : displacementSubspace Ω, C_coe * ‖u‖ ^ 2 ≤ elasticBilin μ lam u.1 u.1)
    (hα : 0 < αhat)
    (hα_CBC : 2 * αhat *
      ((1 / 2 : ℝ) * ((4 * Real.pi * R₀) ^ 2 * M_gradT ^ 2 +
        (4 * Real.pi * R₀) ^ 2 *
          (M_T * ((volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))).toReal) ^ (1 / 2 : ℝ) +
            ‖imageL2 hΩ hR_m hR_bdd‖) * (2 * C_4 ^ 2 * M_hessT))) < C_coe)
    {u : displacementSubspace Ω}
    (hu_el : ∀ v : displacementSubspace Ω,
      elasticBilin μ lam u.1 v.1 +
        αhat * rSharpRssdDiffDual hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd hgradT_cont hgradT_bdd
          u.1 v.1 = 0) :
    ∀ w : displacementSubspace Ω, w ≠ u →
      adaptedDirFunctionalRSharpRSSD hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd μ lam αhat u.1 <
        adaptedDirFunctionalRSharpRSSD hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd μ lam αhat w.1 := by
  intro w hne
  obtain ⟨v, hwu, hv_pos⟩ := exists_sub_displacement_props hne
  obtain ⟨c, _, htaylor⟩ := taylor_adaptedDirFunctionalRSharpRSSD_at_stationary hR₀ hΩ_lip hΩ
    hR_m hR_bdd hT_grad hT_cont hT_bdd hgradT_cont hgradT_bdd
    hgradT_fderiv hhessT_cont hhessT_bdd hu_el v
  have hrem := (abs_le.mp (abs_half_rSharpRssdSecondDiffDual_le hR₀ hΩ_lip hΩ hR_m hR_bdd
    hT_cont hM_T hT_bdd hgradT_cont hgradT_bdd hhessT_cont hhessT_bdd
    hC4 hL4 (u.1 + c • v.1) v)).1
  have ha_v := hcoer v
  rw [hwu] at htaylor
  exact lt_of_eq_add_rem
    (adaptedDirFunctionalRSharpRSSD hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd μ lam αhat u.1)
    (adaptedDirFunctionalRSharpRSSD hR₀ hΩ hR_m hR_bdd hT_cont hT_bdd μ lam αhat w.1)
    (elasticBilin μ lam v.1 v.1)
    ((1 / 2 : ℝ) * rSharpRssdSecondDiffDual hR₀ hΩ_lip hΩ hR_m hR_bdd hT_cont hT_bdd
      hgradT_cont hgradT_bdd hhessT_cont hhessT_bdd (u.1 + c • v.1) v.1 v.1)
    C_coe αhat
    ((1 / 2 : ℝ) * ((4 * Real.pi * R₀) ^ 2 * M_gradT ^ 2 +
      (4 * Real.pi * R₀) ^ 2 *
        (M_T * ((volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))).toReal) ^ (1 / 2 : ℝ) +
          ‖imageL2 hΩ hR_m hR_bdd‖) * (2 * C_4 ^ 2 * M_hessT)))
    (‖v‖ ^ 2) htaylor hrem ha_v hα hα_CBC hv_pos

/-- **Theorem 3 (`Article.tex` lines 714–761, Eq. `\eqref{eq:condalpha}`, for $R^\#RSSD$)**:
if $0 < \hat\alpha$ and $2 \hat\alpha C_{BC, R^\#RSSD} < C_{coe}$, then there exists a weak
solution $u^* \in H$ that is a **strict global minimizer** on $H$ of both
$\hat{\mathcal{J}}_{R^\#RSSD}$ and $\mathcal{J}_{R^\#RSSD}$ (with $\alpha = 1 / \hat\alpha$). -/
theorem theorem3_rSharpRssd {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_lip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    {L_T : ℝ≥0} (hT_lip : LipschitzWith L_T T)
    {M_T : ℝ} (hM_T : 0 ≤ M_T) (hT_bdd : ∀ y, |T y| ≤ M_T)
    {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT_grad : ∀ y, HasGradientAt T (gradT y) y)
    {L_gradT : ℝ≥0} (hgradT_lip : LipschitzWith L_gradT gradT)
    {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    {hessT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hgradT_fderiv : ∀ y, HasFDerivAt gradT (hessT y) y)
    (hhessT_cont : Continuous hessT) {M_hessT : ℝ} (hhessT_bdd : ∀ y, ‖hessT y‖ ≤ M_hessT)
    {C_4 : ℝ} (hC4 : 0 ≤ C_4)
    (hL4 : ∀ v : SobolevH1Vec Ω,
      Integrable (fun x ↦ ‖sobolevVecFun Ω v x‖ ^ 4)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ‖sobolevVecFun Ω v x‖ ^ 4 ≤
        4 * C_4 ^ 4 * ‖v‖ ^ 4)
    {μ lam : ℝ} (ha : IsCoercive (elasticBilinOnH Ω μ lam))
    {C_coe : ℝ} (hCcoe : 0 < C_coe)
    (hcoer : ∀ u : displacementSubspace Ω, C_coe * ‖u‖ ^ 2 ≤ elasticBilin μ lam u.1 u.1)
    {αhat : ℝ} (hα : 0 < αhat)
    (hα_CBC : 2 * αhat *
      ((1 / 2 : ℝ) * ((4 * Real.pi * R₀) ^ 2 * M_gradT ^ 2 +
        (4 * Real.pi * R₀) ^ 2 *
          (M_T * ((volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))).toReal) ^ (1 / 2 : ℝ) +
            ‖imageL2 hΩ hR_m hR_bdd‖) * (2 * C_4 ^ 2 * M_hessT))) < C_coe) :
    ∃ u : displacementSubspace Ω,
      Function.IsFixedPt
        (barnafiOperator ha αhat
          (rSharpRssdForcingOnH hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd
            hgradT_lip.continuous hgradT_bdd)) u ∧
      (∀ w : displacementSubspace Ω, w ≠ u →
        adaptedDirFunctionalRSharpRSSD hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam αhat
            u.1 <
          adaptedDirFunctionalRSharpRSSD hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam αhat
            w.1) ∧
      (∀ w : displacementSubspace Ω, w ≠ u →
        dirFunctionalRSharpRSSD hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam αhat⁻¹
            u.1 <
          dirFunctionalRSharpRSSD hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam αhat⁻¹
            w.1) := by
  obtain ⟨u, hu_fp⟩ := exists_fixedPt_rSharpRssd hR₀ hΩ_lip hΩ hR_m hR_bdd hT_lip hM_T hT_bdd
    hgradT_lip hgradT_bdd ha hCcoe hcoer hα
  have hu_el : ∀ v : displacementSubspace Ω,
      elasticBilin μ lam u.1 v.1 +
        αhat * rSharpRssdDiffDual hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd
          hgradT_lip.continuous hgradT_bdd u.1 v.1 = 0 :=
    (eulerLagrange_rSharpRssd_iff_isFixedPt hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd
      hgradT_lip.continuous hgradT_bdd ha αhat u).mpr hu_fp
  have hstrict := strictMin_of_stationary_rSharpRssd_of_CBC hR₀ hΩ_lip hΩ hR_m hR_bdd hM_T hT_bdd
    hT_grad hT_lip.continuous hgradT_lip.continuous hgradT_bdd hgradT_fderiv hhessT_cont
    hhessT_bdd hC4 hL4 hcoer hα hα_CBC hu_el
  refine ⟨u, hu_fp, hstrict, fun w hne ↦ ?_⟩
  have hα_inv : αhat⁻¹ ≠ 0 := inv_ne_zero hα.ne'
  rw [dirFunctionalRSharpRSSD_eq_mul_adapted hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam
      hα_inv,
    dirFunctionalRSharpRSSD_eq_mul_adapted hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam
      hα_inv,
    one_div, inv_inv]
  exact mul_lt_mul_of_pos_left (hstrict w hne) (inv_pos.mpr hα)

/-- **Theorem 3, Uniqueness (`Article.tex` lines 718–720, for $RSSD$)**:
under $0 < \hat\alpha$, $2 \hat\alpha C_{BC} < C_{coe}$, and $\hat\alpha C L_F < 1$
($C = 1 / C_{coe}$, i.e. $\hat\alpha < \min\{C_{coe} / (2 C_{BC}), 1 / (C L_F)\}$ when
$C_{BC}, L_F > 0$), there exists a **unique** Barnafi fixed point, a **unique** weak
Euler--Lagrange solution, and a **unique** global minimizer on $H$ of both
$\hat{\mathcal{J}}_{RSSD}$ and $\mathcal{J}_{RSSD}$ ($\alpha = \hat\alpha^{-1}$). -/
theorem theorem3_unique_rssd {R₀ : ℝ} (hR₀ : 0 < R₀) {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_lip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    {L_T : ℝ≥0} (hT_lip : LipschitzWith L_T T) {M_T : ℝ} (hM_T : 0 ≤ M_T)
    (hT_bdd : ∀ y, |T y| ≤ M_T) {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT_grad : ∀ y, HasGradientAt T (gradT y) y) {L_gradT : ℝ≥0}
    (hgradT_lip : LipschitzWith L_gradT gradT) {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    {hessT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hgradT_fderiv : ∀ y, HasFDerivAt gradT (hessT y) y) (hhessT_cont : Continuous hessT)
    {M_hessT : ℝ} (hhessT_bdd : ∀ y, ‖hessT y‖ ≤ M_hessT) {C_4 : ℝ} (hC4 : 0 ≤ C_4)
    (hL4 : ∀ v : SobolevH1Vec Ω,
      Integrable (fun x ↦ ‖sobolevVecFun Ω v x‖ ^ 4)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ‖sobolevVecFun Ω v x‖ ^ 4 ≤
        4 * C_4 ^ 4 * ‖v‖ ^ 4)
    {μ lam : ℝ} (ha : IsCoercive (elasticBilinOnH Ω μ lam)) {C_coe : ℝ} (hCcoe : 0 < C_coe)
    (hcoer : ∀ u : displacementSubspace Ω, C_coe * ‖u‖ ^ 2 ≤ elasticBilin μ lam u.1 u.1)
    {αhat : ℝ} (hα : 0 < αhat)
    (hα_CBC : 2 * αhat *
      ((1 / 2 : ℝ) * ((4 * Real.pi * R₀) * M_gradT ^ 2 +
        (4 * Real.pi * R₀) *
          (M_T * ((volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))).toReal) ^ (1 / 2 : ℝ) +
            ‖imageL2 hΩ hR_m hR_bdd‖) * (2 * C_4 ^ 2 * M_hessT))) < C_coe)
    (hsmall : αhat * (1 / C_coe) *
      ((4 * Real.pi * R₀) * (M_gradT * (L_T : ℝ) + (M_T + M_R) * (L_gradT : ℝ))) < 1) :
    (∃! u : displacementSubspace Ω,
      Function.IsFixedPt
        (barnafiOperator ha αhat
          (rssdForcingOnH hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd
            hgradT_lip.continuous hgradT_bdd)) u) ∧
    (∃! u : displacementSubspace Ω,
      ∀ v : displacementSubspace Ω,
        elasticBilin μ lam u.1 v.1 +
          αhat * rssdDiffDual hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd
            hgradT_lip.continuous hgradT_bdd u.1 v.1 = 0) ∧
    (∃! u : displacementSubspace Ω,
      ∀ w : displacementSubspace Ω,
        adaptedDirFunctionalRSSD hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam αhat u.1 ≤
          adaptedDirFunctionalRSSD hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam αhat w.1) ∧
    (∃! u : displacementSubspace Ω,
      ∀ w : displacementSubspace Ω,
        dirFunctionalRSSD hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam αhat⁻¹ u.1 ≤
          dirFunctionalRSSD hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam αhat⁻¹ w.1) := by
  have hfp := existsUnique_fixedPt_rssd hR₀ hΩ_lip hΩ hR_m hR_bdd hT_lip hM_T hT_bdd
    hgradT_lip hgradT_bdd ha hCcoe hcoer hα hsmall
  have hel := existsUnique_of_iff
    (eulerLagrange_rssd_iff_isFixedPt hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd
      hgradT_lip.continuous hgradT_bdd ha αhat) hfp
  rcases hel with ⟨u, hu_el, hu_el_eq⟩
  have hstrict_hat := strictMin_of_stationary_rssd_of_CBC hR₀ hΩ_lip hΩ hR_m hR_bdd hM_T hT_bdd
    hT_grad hT_lip.continuous hgradT_lip.continuous hgradT_bdd hgradT_fderiv hhessT_cont
    hhessT_bdd hC4 hL4 hcoer hα hα_CBC hu_el
  have hstrict_dir : ∀ w : displacementSubspace Ω, w ≠ u →
      dirFunctionalRSSD hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam αhat⁻¹ u.1 <
        dirFunctionalRSSD hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam αhat⁻¹ w.1 := by
    intro w hne
    have hα_inv : αhat⁻¹ ≠ 0 := inv_ne_zero hα.ne'
    rw [dirFunctionalRSSD_eq_mul_adapted hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam hα_inv,
      dirFunctionalRSSD_eq_mul_adapted hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam hα_inv,
      one_div, inv_inv]
    exact mul_lt_mul_of_pos_left (hstrict_hat w hne) (inv_pos.mpr hα)
  exact ⟨hfp, ⟨u, hu_el, hu_el_eq⟩,
    existsUnique_min_of_strictMin hstrict_hat, existsUnique_min_of_strictMin hstrict_dir⟩

/-- **Theorem 3, Uniqueness (`Article.tex` lines 718–720, for $R^\#RSSD$)**:
under $0 < \hat\alpha$, $2 \hat\alpha C_{BC, R^\#RSSD} < C_{coe}$, and
$\hat\alpha C L_{F, R^\#RSSD} < 1$ ($C = 1 / C_{coe}$, i.e.
$\hat\alpha < \min\{C_{coe} / (2 C_{BC}), 1 / (C L_F)\}$ when $C_{BC}, L_F > 0$), there exists a
**unique** Barnafi fixed point, a **unique** weak Euler--Lagrange solution, and a **unique** global
minimizer on $H$ of both $\hat{\mathcal{J}}_{R^\#RSSD}$ and $\mathcal{J}_{R^\#RSSD}$
($\alpha = \hat\alpha^{-1}$). -/
theorem theorem3_unique_rSharpRssd {R₀ : ℝ} (hR₀ : 0 < R₀) {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_lip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {R T : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_m : Measurable R)
    {M_R : ℝ} (hR_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |R x| ≤ M_R)
    {L_T : ℝ≥0} (hT_lip : LipschitzWith L_T T) {M_T : ℝ} (hM_T : 0 ≤ M_T)
    (hT_bdd : ∀ y, |T y| ≤ M_T) {gradT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT_grad : ∀ y, HasGradientAt T (gradT y) y) {L_gradT : ℝ≥0}
    (hgradT_lip : LipschitzWith L_gradT gradT) {M_gradT : ℝ} (hgradT_bdd : ∀ y, ‖gradT y‖ ≤ M_gradT)
    {hessT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hgradT_fderiv : ∀ y, HasFDerivAt gradT (hessT y) y) (hhessT_cont : Continuous hessT)
    {M_hessT : ℝ} (hhessT_bdd : ∀ y, ‖hessT y‖ ≤ M_hessT) {C_4 : ℝ} (hC4 : 0 ≤ C_4)
    (hL4 : ∀ v : SobolevH1Vec Ω,
      Integrable (fun x ↦ ‖sobolevVecFun Ω v x‖ ^ 4)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ‖sobolevVecFun Ω v x‖ ^ 4 ≤
        4 * C_4 ^ 4 * ‖v‖ ^ 4)
    {μ lam : ℝ} (ha : IsCoercive (elasticBilinOnH Ω μ lam)) {C_coe : ℝ} (hCcoe : 0 < C_coe)
    (hcoer : ∀ u : displacementSubspace Ω, C_coe * ‖u‖ ^ 2 ≤ elasticBilin μ lam u.1 u.1)
    {αhat : ℝ} (hα : 0 < αhat)
    (hα_CBC : 2 * αhat *
      ((1 / 2 : ℝ) * ((4 * Real.pi * R₀) ^ 2 * M_gradT ^ 2 +
        (4 * Real.pi * R₀) ^ 2 *
          (M_T * ((volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))).toReal) ^ (1 / 2 : ℝ) +
            ‖imageL2 hΩ hR_m hR_bdd‖) * (2 * C_4 ^ 2 * M_hessT))) < C_coe)
    (hsmall : αhat * (1 / C_coe) *
      ((4 * Real.pi * R₀) ^ 2 * (M_gradT * (L_T : ℝ) + (M_T + M_R) * (L_gradT : ℝ))) < 1) :
    (∃! u : displacementSubspace Ω,
      Function.IsFixedPt
        (barnafiOperator ha αhat
          (rSharpRssdForcingOnH hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd
            hgradT_lip.continuous hgradT_bdd)) u) ∧
    (∃! u : displacementSubspace Ω,
      ∀ v : displacementSubspace Ω,
        elasticBilin μ lam u.1 v.1 +
          αhat * rSharpRssdDiffDual hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd
            hgradT_lip.continuous hgradT_bdd u.1 v.1 = 0) ∧
    (∃! u : displacementSubspace Ω,
      ∀ w : displacementSubspace Ω,
        adaptedDirFunctionalRSharpRSSD hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam αhat
            u.1 ≤
          adaptedDirFunctionalRSharpRSSD hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam αhat
            w.1) ∧
    (∃! u : displacementSubspace Ω,
      ∀ w : displacementSubspace Ω,
        dirFunctionalRSharpRSSD hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam αhat⁻¹
            u.1 ≤
          dirFunctionalRSharpRSSD hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam αhat⁻¹
            w.1) := by
  have hfp := existsUnique_fixedPt_rSharpRssd hR₀ hΩ_lip hΩ hR_m hR_bdd hT_lip hM_T hT_bdd
    hgradT_lip hgradT_bdd ha hCcoe hcoer hα hsmall
  have hel := existsUnique_of_iff
    (eulerLagrange_rSharpRssd_iff_isFixedPt hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd
      hgradT_lip.continuous hgradT_bdd ha αhat) hfp
  rcases hel with ⟨u, hu_el, hu_el_eq⟩
  have hstrict_hat := strictMin_of_stationary_rSharpRssd_of_CBC hR₀ hΩ_lip hΩ hR_m hR_bdd hM_T
    hT_bdd hT_grad hT_lip.continuous hgradT_lip.continuous hgradT_bdd hgradT_fderiv hhessT_cont
    hhessT_bdd hC4 hL4 hcoer hα hα_CBC hu_el
  have hstrict_dir : ∀ w : displacementSubspace Ω, w ≠ u →
      dirFunctionalRSharpRSSD hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam αhat⁻¹ u.1 <
        dirFunctionalRSharpRSSD hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam αhat⁻¹ w.1 := by
    intro w hne
    have hα_inv : αhat⁻¹ ≠ 0 := inv_ne_zero hα.ne'
    rw [dirFunctionalRSharpRSSD_eq_mul_adapted hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam
        hα_inv,
      dirFunctionalRSharpRSSD_eq_mul_adapted hR₀ hΩ hR_m hR_bdd hT_lip.continuous hT_bdd μ lam
        hα_inv,
      one_div, inv_inv]
    exact mul_lt_mul_of_pos_left (hstrict_hat w hne) (inv_pos.mpr hα)
  exact ⟨hfp, ⟨u, hu_el, hu_el_eq⟩,
    existsUnique_min_of_strictMin hstrict_hat, existsUnique_min_of_strictMin hstrict_dir⟩

private theorem nonvacuity_of_isBoundedLipschitzDomain {R₀ : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_lip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hΩ_sub : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    {μ lam : ℝ} (hμ : 0 < μ) (hbulk : 0 < 2 * μ + 2 * lam) :
    IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀ ∧
    (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty ∧
    IsCoercive (elasticBilinOnH Ω μ lam) ∧
    (∃ K : ℝ, 0 < K ∧ ∀ u : displacementSubspace Ω,
      K * ‖u‖ ^ 2 ≤ elasticBilin μ lam u.1 u.1) ∧
    (∃ C_4 : ℝ, 0 ≤ C_4 ∧ ∀ v : SobolevH1Vec Ω,
      Integrable (fun x ↦ ‖sobolevVecFun Ω v x‖ ^ 4)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        ‖sobolevVecFun Ω v x‖ ^ 4 ≤ 4 * C_4 ^ 4 * ‖v‖ ^ 4) := by
  have ha_coer : IsCoercive (elasticBilinOnH Ω μ lam) :=
    isCoercive_elasticBilinOnH hΩ_lip hμ hbulk
  obtain ⟨K, hK, hKc⟩ := isCoercive_elasticBilinOnH hΩ_lip hμ hbulk
  refine ⟨hΩ_lip, hΩ_sub, hΩ_ne, ha_coer,
    ⟨K, hK, fun u ↦ ?_⟩, exists_l4_bound_sobolevH1Vec hΩ_lip⟩
  calc K * ‖u‖ ^ 2
      = K * ‖u‖ * ‖u‖ := by ring
    _ ≤ elasticBilinOnH Ω μ lam u u := hKc u
    _ = elasticBilin μ lam u.1 u.1 := rfl

/-- **Intended-Domain Joint Non-Vacuity Witness on $\Omega = (-a, a)^2 \subset \mathbb{R}^2$**:
verifies that on the paper's intended open square image domain `squareOpen a` ($a > 0$,
`Article.tex` Sections 3–4, lines 288 & 406) with valid Lamé parameters ($\mu > 0$,
$2\mu + 2\lambda > 0$), all geometric, Korn-coercivity, and 2D Sobolev $L^4$-embedding hypotheses
of Lemma 2, Lemma 3, Theorem 2, and Theorem 3 hold directly on `squareOpen a` inside
`Metric.ball 0 (2 * a)`. -/
theorem nonvacuity_witness_squareOpen {a μ lam : ℝ} (ha : 0 < a)
    (hμ : 0 < μ) (hbulk : 0 < 2 * μ + 2 * lam) :
    IsBoundedLipschitzDomain (squareOpen a : Set (EuclideanSpace ℝ (Fin 2))) ∧
    (squareOpen a : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 (2 * a) ∧
    (squareOpen a : Set (EuclideanSpace ℝ (Fin 2))).Nonempty ∧
    IsCoercive (elasticBilinOnH (squareOpen a) μ lam) ∧
    (∃ K : ℝ, 0 < K ∧ ∀ u : displacementSubspace (squareOpen a),
      K * ‖u‖ ^ 2 ≤ elasticBilin μ lam u.1 u.1) ∧
    (∃ C_4 : ℝ, 0 ≤ C_4 ∧ ∀ v : SobolevH1Vec (squareOpen a),
      Integrable (fun x ↦ ‖sobolevVecFun (squareOpen a) v x‖ ^ 4)
        (volume.restrict (squareOpen a : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      ∫ x in (squareOpen a : Set (EuclideanSpace ℝ (Fin 2))),
        ‖sobolevVecFun (squareOpen a) v x‖ ^ 4 ≤ 4 * C_4 ^ 4 * ‖v‖ ^ 4) :=
  nonvacuity_of_isBoundedLipschitzDomain (isBoundedLipschitzDomain_squareOpen ha)
    (squareSet_subset_ball ha) (nonempty_squareSet ha) hμ hbulk

/-- **Intended-Domain Joint Non-Vacuity Witness on $B(0, 1) \subset \mathbb{R}^2$**:
verifies that on the genuine 2D bounded Lipschitz open unit ball $\Omega = B(0, 1) \subset
\mathbb{R}^2$ with valid Lamé parameters ($\mu > 0$, $2\mu + 2\lambda > 0$), all geometric and
Korn-coercivity hypotheses of Lemma 2, Lemma 3, Theorem 2, and Theorem 3 are jointly inhabited
and satisfied. -/
theorem nonvacuity_witness_ballOpen {μ lam : ℝ} (hμ : 0 < μ) (hbulk : 0 < 2 * μ + 2 * lam) :
    ∃ (R₀ : ℝ) (_ : 0 < R₀) (Ω : Opens (EuclideanSpace ℝ (Fin 2))),
      IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀ ∧
      (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty ∧
      IsCoercive (elasticBilinOnH Ω μ lam) := by
  obtain ⟨Ω, hΩ_eq⟩ :
      ∃ Ω : Opens (EuclideanSpace ℝ (Fin 2)),
        (Ω : Set (EuclideanSpace ℝ (Fin 2))) = Metric.ball 0 1 :=
    ⟨⟨Metric.ball 0 1, Metric.isOpen_ball⟩, rfl⟩
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have hΩ_bdd_lip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [hΩ_eq]
    exact (isBoundedCkHolderDomain_ball (le_refl 2) (le_refl 1) le_rfl zero_le_one h1
      (0 : EuclideanSpace ℝ (Fin 2))).isBoundedLipschitzDomain
  have ha : IsCoercive (elasticBilinOnH Ω μ lam) :=
    isCoercive_elasticBilinOnH hΩ_bdd_lip hμ hbulk
  have hΩ_sub : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 2 := by
    rw [hΩ_eq]
    exact Metric.ball_subset_ball (by norm_num)
  have hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := by
    rw [hΩ_eq]
    exact ⟨0, Metric.mem_ball_self h1⟩
  exact ⟨2, by positivity, Ω, hΩ_bdd_lip, hΩ_sub, hΩ_ne, ha⟩

end SecondOrderTaylorAndMinimizers

end Papers.arxiv_2409_00037
