module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuming Chen, Daniel Sanz-Alonso, Rebecca
   Willett, "Reduced-order autodifferentiable ensemble Kalman filters", arXiv:2301.11961,
   https://arxiv.org/abs/2301.11961, DOI: https://doi.org/10.1088/1361-6420/acff14. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.Probability.Distributions.GaussianSum
import Mathlib.Probability.Independence.Process.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Full-Order and Reduced-Order State-Space Models and ODE/PDE Integrators

Formalizes full-order and reduced-order state-space model (SSM) realizations, autonomous ODE
flows, explicit Euler and fourth-order Runge–Kutta (RK4) integrators, uniform spatial
discretization grids, and canonical product-measure existence from Chen, Sanz-Alonso, and Willett,
*Reduced-Order Autodifferentiable Ensemble Kalman Filters* (`arXiv:2301.11961`, Section 2).

## Main declarations

- `Papers.arxiv_2301_11961.FullOrderSSM`, `Papers.arxiv_2301_11961.SSMNoiseSpace`,
  `Papers.arxiv_2301_11961.ssmNoiseFamily`,
  `Papers.arxiv_2301_11961.IsFullOrderSSMRealization`,
  `Papers.arxiv_2301_11961.FullOrderSSM.exists_realization`,
  `Papers.arxiv_2301_11961.HasLaw.affine_multivariateGaussian`,
  `Papers.arxiv_2301_11961.IsFullOrderSSMRealization.hasLaw_state_step_of_affine`,
  `Papers.arxiv_2301_11961.IsFullOrderSSMRealization.hasLaw_obs_of_gaussian`.
- `Papers.arxiv_2301_11961.IsODEFlowMap`, `Papers.arxiv_2301_11961.isODEFlowMap_const`,
  `Papers.arxiv_2301_11961.isODEFlowMap_smul`,
  `Papers.arxiv_2301_11961.isODEFlowMap_diagonal`, `Papers.arxiv_2301_11961.eulerStep`,
  `Papers.arxiv_2301_11961.rk4Step`, `Papers.arxiv_2301_11961.iterateStep`,
  `Papers.arxiv_2301_11961.rk4Step_linear_real`, `Papers.arxiv_2301_11961.gridStep`,
  `Papers.arxiv_2301_11961.uniformSpatialGrid`.
- `Papers.arxiv_2301_11961.ReducedOrderSSM`,
  `Papers.arxiv_2301_11961.ReducedOrderSSM.combinedObsOp`,
  `Papers.arxiv_2301_11961.IsReducedOrderSSMRealization`,
  `Papers.arxiv_2301_11961.IsCombinedSSMRealization`,
  `Papers.arxiv_2301_11961.isReducedOrderSSMRealization_iff_isCombinedSSMRealization`,
  `Papers.arxiv_2301_11961.exists_isReducedOrderSSMRealization_iff`,
  `Papers.arxiv_2301_11961.FullOrderSSM.toReducedOrderSSM`.

## Source correspondence

Labels refer to `ROAD-EnKF.tex`:
- `\label{sec:problemformulation}`, `\label{ssec:settingmotivation}`:
  `\label{eq:ref_model_state}`, `\label{eq:main_PDE_flow}`.
- `\label{ssec:rom}`: `\label{eq:param_model_state}`,
  `\label{eq:combined_model_init}`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix MeasureTheory TauCeti.Probability
open scoped ENNReal MatrixOrder ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2301_11961


open Matrix MeasureTheory TauCeti.Probability
open scoped ENNReal MatrixOrder ProbabilityTheory RealInnerProductSpace

open ProbabilityTheory


/-! ### Full-order parameterized state-space models and stochastic realizations -/

section FullOrderSSM

/-- Parameterized full-order state-space model with state index `du` and observation index `dy`. -/
@[ext]
structure FullOrderSSM (du dy : Type*) where
  /-- Autonomous discrete-time state transition map $F_\alpha : \mathbb{R}^{d_u} \to
  \mathbb{R}^{d_u}$. -/
  F : EuclideanSpace ℝ du → EuclideanSpace ℝ du
  /-- State dynamics noise covariance matrix $Q_\beta \in \mathbb{R}^{d_u \times d_u}$. -/
  Q : Matrix du du ℝ
  /-- Time-indexed linear observation matrices $H_t \in \mathbb{R}^{d_y \times d_u}$. -/
  H : ℕ → Matrix dy du ℝ
  /-- Time-indexed observation noise covariance matrices $R_t \in \mathbb{R}^{d_y \times d_y}$. -/
  R : ℕ → Matrix dy dy ℝ
  /-- Initial state distribution $p_u$ on $\mathbb{R}^{d_u}$. -/
  initLaw : Measure (EuclideanSpace ℝ du)

/-- Dependent Euclidean codomain for the joint initial-state, state-noise, and observation-noise
family over state horizon `T + Tf` and observation horizon `T`. -/
abbrev SSMNoiseSpace.{u} (dx dy : Type u) (T Tf : ℕ) :
    Unit ⊕ ↥(Finset.Icc 1 (T + Tf)) ⊕ ↥(Finset.Icc 1 T) → Type u
  | Sum.inl _ => EuclideanSpace ℝ dx
  | Sum.inr (Sum.inl _) => EuclideanSpace ℝ dx
  | Sum.inr (Sum.inr _) => EuclideanSpace ℝ dy

/-- Canonical Borel product measurable space on each component of `SSMNoiseSpace`. -/
instance instMeasurableSpaceSSMNoiseSpace.{u} (dx dy : Type u) (T Tf : ℕ) :
    ∀ idx : Unit ⊕ ↥(Finset.Icc 1 (T + Tf)) ⊕ ↥(Finset.Icc 1 T),
      MeasurableSpace (SSMNoiseSpace dx dy T Tf idx)
  | Sum.inl _ => inferInstanceAs (MeasurableSpace (EuclideanSpace ℝ dx))
  | Sum.inr (Sum.inl _) => inferInstanceAs (MeasurableSpace (EuclideanSpace ℝ dx))
  | Sum.inr (Sum.inr _) => inferInstanceAs (MeasurableSpace (EuclideanSpace ℝ dy))

/-- Joint random family packaging initial state `x₀`, state noises `ξ` on `Icc 1 (T + Tf)`, and
observation noises `η` on `Icc 1 T`. -/
def ssmNoiseFamily.{u} {dx dy : Type u} {Ω : Type*} (T Tf : ℕ)
    (x₀ : Ω → EuclideanSpace ℝ dx) (ξ : ℕ → Ω → EuclideanSpace ℝ dx)
    (η : ℕ → Ω → EuclideanSpace ℝ dy) :
    (idx : Unit ⊕ ↥(Finset.Icc 1 (T + Tf)) ⊕ ↥(Finset.Icc 1 T)) →
      Ω → SSMNoiseSpace dx dy T Tf idx
  | Sum.inl () => x₀
  | Sum.inr (Sum.inl t) => ξ t.1
  | Sum.inr (Sum.inr t) => η t.1

section NoiseFamilyAPI
universe u
variable {dx dy : Type u} {Ω : Type*} (T Tf : ℕ) (x₀ : Ω → EuclideanSpace ℝ dx)
  (ξ : ℕ → Ω → EuclideanSpace ℝ dx) (η : ℕ → Ω → EuclideanSpace ℝ dy)

lemma ssmNoiseFamily_def : ssmNoiseFamily T Tf x₀ ξ η = fun idx ↦ match idx with
    | Sum.inl () => x₀ | Sum.inr (Sum.inl t) => ξ t.1 | Sum.inr (Sum.inr t) => η t.1 := rfl
@[simp, grind =] lemma ssmNoiseFamily_inl : ssmNoiseFamily T Tf x₀ ξ η (Sum.inl ()) = x₀ := rfl
@[simp, grind =] lemma ssmNoiseFamily_inr_inl (t : ↥(Finset.Icc 1 (T + Tf))) :
    ssmNoiseFamily T Tf x₀ ξ η (Sum.inr (Sum.inl t)) = ξ t.1 := rfl
@[simp, grind =] lemma ssmNoiseFamily_inr_inr (t : ↥(Finset.Icc 1 T)) :
    ssmNoiseFamily T Tf x₀ ξ η (Sum.inr (Sum.inr t)) = η t.1 := rfl
end NoiseFamilyAPI

/-- Stochastic realization of a full-order SSM `M` on `(Ω, P)` across observation horizon `T` and
forecast lead time `Tf`: initial law `M.initLaw`, state recursion $u_t = F(u_{t-1}) + \xi_t$ with
$\xi_t \sim \mathcal{N}(0, Q)$ on `1 ≤ t ≤ T + Tf`, observation equation $y_t = H_t u_t + \eta_t$
with $\eta_t \sim \mathcal{N}(0, R_t)$ on `1 ≤ t ≤ T`, and mutual independence of noises. -/
def IsFullOrderSSMRealization.{u} {du dy : Type u} {Ω : Type*}
    [Fintype du] [Fintype dy] [DecidableEq du] [DecidableEq dy] [MeasurableSpace Ω]
    (M : FullOrderSSM du dy) (T Tf : ℕ) (P : Measure Ω)
    (u ξ : ℕ → Ω → EuclideanSpace ℝ du) (y η : ℕ → Ω → EuclideanSpace ℝ dy) : Prop :=
  HasLaw (u 0) M.initLaw P ∧
    (∀ t ∈ Finset.Icc 1 (T + Tf),
      HasLaw (ξ t) (multivariateGaussian 0 M.Q) P ∧ u t = fun ω ↦ M.F (u (t - 1) ω) + ξ t ω) ∧
    (∀ t ∈ Finset.Icc 1 T,
      HasLaw (η t) (multivariateGaussian 0 (M.R t)) P ∧
        y t = fun ω ↦ (M.H t).toEuclideanLin (u t ω) + η t ω) ∧
    iIndepFun (ssmNoiseFamily T Tf (u 0) ξ η) P

@[simp, grind =] lemma isFullOrderSSMRealization_iff.{u} {du dy : Type u} {Ω : Type*}
    [Fintype du] [Fintype dy] [DecidableEq du] [DecidableEq dy] [MeasurableSpace Ω]
    (M : FullOrderSSM du dy) (T Tf : ℕ) (P : Measure Ω)
    (u ξ : ℕ → Ω → EuclideanSpace ℝ du) (y η : ℕ → Ω → EuclideanSpace ℝ dy) :
    IsFullOrderSSMRealization M T Tf P u ξ y η ↔
      HasLaw (u 0) M.initLaw P ∧
        (∀ t ∈ Finset.Icc 1 (T + Tf),
          HasLaw (ξ t) (multivariateGaussian 0 M.Q) P ∧ u t = fun ω ↦ M.F (u (t - 1) ω) + ξ t ω) ∧
        (∀ t ∈ Finset.Icc 1 T,
          HasLaw (η t) (multivariateGaussian 0 (M.R t)) P ∧
            y t = fun ω ↦ (M.H t).toEuclideanLin (u t ω) + η t ω) ∧
        iIndepFun (ssmNoiseFamily T Tf (u 0) ξ η) P := Iff.rfl

/-- Rectangular affine pushforward of a `HasLaw` random vector with positive-semidefinite
multivariate Gaussian law. -/
theorem HasLaw.affine_multivariateGaussian {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ ι} {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hX : HasLaw X (multivariateGaussian m S) P) (hS : S.PosSemidef)
    (L : Matrix κ ι ℝ) (c : EuclideanSpace ℝ κ) :
    HasLaw (fun ω ↦ L.toEuclideanLin (X ω) + c)
      (multivariateGaussian (L.toEuclideanLin m + c) (L * S * Lᵀ)) P := by
  have hf : Measurable (fun x : EuclideanSpace ℝ ι ↦ L.toEuclideanLin x + c) :=
    L.toEuclideanLin.toContinuousLinearMap.measurable.add measurable_const
  rw [← map_affine_multivariateGaussian m hS L c]
  exact (hasLaw_map (P := multivariateGaussian m S) hf.aemeasurable).fun_comp hX

private def pastSSMNoiseSet (T Tf s : ℕ) :
    Set (Unit ⊕ ↥(Finset.Icc 1 (T + Tf)) ⊕ ↥(Finset.Icc 1 T)) :=
  {idx | match idx with
    | Sum.inl () => True | Sum.inr (Sum.inl r) => r.1 ≤ s | Sum.inr (Sum.inr _) => False}

private lemma pastSSMNoiseSet_step {T Tf s : ℕ}
    {idx : Unit ⊕ ↥(Finset.Icc 1 (T + Tf)) ⊕ ↥(Finset.Icc 1 T)}
    (h : idx ∈ pastSSMNoiseSet T Tf s) : idx ∈ pastSSMNoiseSet T Tf (s + 1) := by
  rcases idx with _ | (_ | _) <;> [exact trivial; exact Nat.le_succ_of_le h; exact h]

private lemma mem_pastSSMNoiseSet_succ (T Tf s : ℕ) (hs : s + 1 ≤ T + Tf) :
    (Sum.inr (Sum.inl ⟨s + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos s, hs⟩⟩) :
      Unit ⊕ ↥(Finset.Icc 1 (T + Tf)) ⊕ ↥(Finset.Icc 1 T)) ∈
      pastSSMNoiseSet T Tf (s + 1) := by
  change s + 1 ≤ s + 1
  exact le_rfl

private def evalPastSSMState.{u} {dx dy : Type u} (G : EuclideanSpace ℝ dx → EuclideanSpace ℝ dx)
    (T Tf : ℕ) : (s : ℕ) → s ≤ T + Tf →
      ((i : pastSSMNoiseSet T Tf s) → SSMNoiseSpace dx dy T Tf i.1) → EuclideanSpace ℝ dx
  | 0, _ => fun g ↦ g ⟨Sum.inl (), trivial⟩
  | s + 1, hs => fun g ↦
    G (evalPastSSMState G T Tf s (Nat.le_of_succ_le hs)
        (fun i ↦ g ⟨i.1, pastSSMNoiseSet_step i.2⟩)) +
      g ⟨_, mem_pastSSMNoiseSet_succ T Tf s hs⟩

private lemma measurable_evalPastSSMState.{u} {dx dy : Type u} [Finite dx]
    {G : EuclideanSpace ℝ dx → EuclideanSpace ℝ dx} (hG : Measurable G) (T Tf s : ℕ)
    (hs : s ≤ T + Tf) : Measurable (evalPastSSMState (dy := dy) G T Tf s hs) := by
  classical
  let _ := Fintype.ofFinite dx
  induction s with
  | zero => exact measurable_pi_apply _
  | succ s ih =>
    unfold evalPastSSMState
    have hrest : Measurable (fun (g : (i : pastSSMNoiseSet T Tf (s + 1)) →
        SSMNoiseSpace dx dy T Tf i.1) (i : pastSSMNoiseSet T Tf s) ↦
        g ⟨i.1, pastSSMNoiseSet_step i.2⟩) := Measurable.of_eval fun _ ↦ measurable_pi_apply _
    exact (hG.comp ((ih (Nat.le_of_succ_le hs)).comp hrest)).add
      (measurable_pi_apply (⟨_, mem_pastSSMNoiseSet_succ T Tf s hs⟩ :
        pastSSMNoiseSet T Tf (s + 1)))

private lemma evalPastSSMState_eq.{u} {dx dy : Type u} {Ω : Type*}
    (G : EuclideanSpace ℝ dx → EuclideanSpace ℝ dx) (T Tf : ℕ)
    (z ξ : ℕ → Ω → EuclideanSpace ℝ dx) (η : ℕ → Ω → EuclideanSpace ℝ dy)
    (hrec : ∀ t ∈ Finset.Icc 1 (T + Tf), z t = fun ω ↦ G (z (t - 1) ω) + ξ t ω)
    (s : ℕ) (hs : s ≤ T + Tf) (ω : Ω) :
    evalPastSSMState G T Tf s hs (fun i ↦ ssmNoiseFamily T Tf (z 0) ξ η i.1 ω) = z s ω := by
  induction s with
  | zero => simp [evalPastSSMState]
  | succ s ih =>
    have ht : s + 1 ∈ Finset.Icc 1 (T + Tf) := Finset.mem_Icc.mpr ⟨Nat.succ_pos s, hs⟩
    simpa [evalPastSSMState, mem_pastSSMNoiseSet_succ, ih (Nat.le_of_succ_le hs)] using
      (congr_fun (hrec (s + 1) ht) ω).symm

private lemma aemeasurable_ssmNoiseFamily.{u} {dx dy : Type u} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T Tf : ℕ} {x₀ : Ω → EuclideanSpace ℝ dx}
    {ξ : ℕ → Ω → EuclideanSpace ℝ dx} {η : ℕ → Ω → EuclideanSpace ℝ dy}
    (hx₀ : AEMeasurable x₀ P) (hξ : ∀ t ∈ Finset.Icc 1 (T + Tf), AEMeasurable (ξ t) P)
    (hη : ∀ t ∈ Finset.Icc 1 T, AEMeasurable (η t) P) :
    ∀ idx, AEMeasurable (ssmNoiseFamily T Tf x₀ ξ η idx) P
  | Sum.inl () => hx₀ | Sum.inr (Sum.inl t) => hξ t.1 t.2 | Sum.inr (Sum.inr t) => hη t.1 t.2

section CausalGaussianPushforward
universe u
variable {du dy : Type u} {Ω : Type*} [Fintype du] [Fintype dy] [DecidableEq du] [DecidableEq dy]
  [MeasurableSpace Ω] {M : FullOrderSSM du dy} {T Tf : ℕ} {P : Measure Ω}
  {u ξ : ℕ → Ω → EuclideanSpace ℝ du} {y η : ℕ → Ω → EuclideanSpace ℝ dy}

lemma IsFullOrderSSMRealization.hasLaw_init
    (h : IsFullOrderSSMRealization M T Tf P u ξ y η) : HasLaw (u 0) M.initLaw P := h.1
lemma IsFullOrderSSMRealization.hasLaw_stateNoise
    (h : IsFullOrderSSMRealization M T Tf P u ξ y η) {t : ℕ} (ht : t ∈ Finset.Icc 1 (T + Tf)) :
    HasLaw (ξ t) (multivariateGaussian 0 M.Q) P := (h.2.1 t ht).1
lemma IsFullOrderSSMRealization.state_eq
    (h : IsFullOrderSSMRealization M T Tf P u ξ y η) {t : ℕ} (ht : t ∈ Finset.Icc 1 (T + Tf)) :
    u t = fun ω ↦ M.F (u (t - 1) ω) + ξ t ω := (h.2.1 t ht).2
lemma IsFullOrderSSMRealization.hasLaw_obsNoise
    (h : IsFullOrderSSMRealization M T Tf P u ξ y η) {t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    HasLaw (η t) (multivariateGaussian 0 (M.R t)) P := (h.2.2.1 t ht).1
lemma IsFullOrderSSMRealization.obs_eq
    (h : IsFullOrderSSMRealization M T Tf P u ξ y η) {t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    y t = fun ω ↦ (M.H t).toEuclideanLin (u t ω) + η t ω := (h.2.2.1 t ht).2
lemma IsFullOrderSSMRealization.indep
    (h : IsFullOrderSSMRealization M T Tf P u ξ y η) :
    iIndepFun (ssmNoiseFamily T Tf (u 0) ξ η) P := h.2.2.2

/-- Under `IsFullOrderSSMRealization` and measurable `M.F`, `u (t - 1)` is independent of `ξ t`. -/
theorem IsFullOrderSSMRealization.indepFun_state_stateNoise
    (h : IsFullOrderSSMRealization M T Tf P u ξ y η) (hF : Measurable M.F)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 (T + Tf)) : IndepFun (u (t - 1)) (ξ t) P := by
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  have hprev : t - 1 ≤ T + Tf := Nat.le_trans (Nat.sub_le t 1) (Finset.mem_Icc.mp ht).2
  let idxT : Unit ⊕ ↥(Finset.Icc 1 (T + Tf)) ⊕ ↥(Finset.Icc 1 T) := Sum.inr (Sum.inl ⟨t, ht⟩)
  have hdisj : Disjoint (pastSSMNoiseSet T Tf (t - 1)) ({idxT} : Set _) := by
    rw [Set.disjoint_singleton_right]; change ¬ t ≤ t - 1; omega
  have hae := aemeasurable_ssmNoiseFamily h.hasLaw_init.aemeasurable
    (fun _ hr ↦ (h.hasLaw_stateNoise hr).aemeasurable)
    (fun _ hr ↦ (h.hasLaw_obsNoise hr).aemeasurable)
  convert (h.indep.indepFun_set₀ hdisj hae).comp
    (measurable_evalPastSSMState hF T Tf (t - 1) hprev)
    (measurable_pi_apply ⟨idxT, Set.mem_singleton idxT⟩) using 1
  · exact funext fun ω ↦
      (evalPastSSMState_eq M.F T Tf u ξ η (fun _ hr ↦ h.state_eq hr) (t - 1) hprev ω).symm
  · rfl

/-- Under `IsFullOrderSSMRealization` and measurable `M.F`, `u t` is independent of `η t`. -/
theorem IsFullOrderSSMRealization.indepFun_state_obsNoise
    (h : IsFullOrderSSMRealization M T Tf P u ξ y η) (hF : Measurable M.F)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 T) : IndepFun (u t) (η t) P := by
  have ht2 : t ≤ T + Tf := Nat.le_trans (Finset.mem_Icc.mp ht).2 (Nat.le_add_right T Tf)
  let idxT : Unit ⊕ ↥(Finset.Icc 1 (T + Tf)) ⊕ ↥(Finset.Icc 1 T) := Sum.inr (Sum.inr ⟨t, ht⟩)
  have hdisj : Disjoint (pastSSMNoiseSet T Tf t) ({idxT} : Set _) := by
    rw [Set.disjoint_singleton_right]; exact id
  have hae := aemeasurable_ssmNoiseFamily h.hasLaw_init.aemeasurable
    (fun _ hr ↦ (h.hasLaw_stateNoise hr).aemeasurable)
    (fun _ hr ↦ (h.hasLaw_obsNoise hr).aemeasurable)
  convert (h.indep.indepFun_set₀ hdisj hae).comp
    (measurable_evalPastSSMState hF T Tf t ht2)
    (measurable_pi_apply ⟨idxT, Set.mem_singleton idxT⟩) using 1
  · exact funext fun ω ↦
      (evalPastSSMState_eq M.F T Tf u ξ η (fun _ hr ↦ h.state_eq hr) t ht2 ω).symm
  · rfl

/-- One-step affine-Gaussian state law propagation: if $F(x) = A x + b$ and
$u_{t-1} \sim \mathcal{N}(m, C)$ with $C, Q \succeq 0$, then
$u_t \sim \mathcal{N}(A m + b, A C A^\top + Q)$ for $1 \le t \le T + T_f$. -/
theorem IsFullOrderSSMRealization.hasLaw_state_step_of_affine
    (h : IsFullOrderSSMRealization M T Tf P u ξ y η)
    {A : Matrix du du ℝ} {b m : EuclideanSpace ℝ du} {C : Matrix du du ℝ}
    (hF : M.F = fun x ↦ A.toEuclideanLin x + b) (hC : C.PosSemidef) (hQ : M.Q.PosSemidef)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 (T + Tf))
    (huPrev : HasLaw (u (t - 1)) (multivariateGaussian m C) P) :
    HasLaw (u t) (multivariateGaussian (A.toEuclideanLin m + b) (A * C * Aᵀ + M.Q)) P := by
  have hFm : Measurable M.F := by
    rw [hF]; exact A.toEuclideanLin.toContinuousLinearMap.measurable.add measurable_const
  have hind : IndepFun (fun ω ↦ A.toEuclideanLin (u (t - 1) ω) + b) (ξ t) P :=
    (h.indepFun_state_stateNoise hFm ht).comp
      (A.toEuclideanLin.toContinuousLinearMap.measurable.add measurable_const) measurable_id
  have hAC : (A * C * Aᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hC.mul_mul_conjTranspose_same A
  rw [h.state_eq ht, hF]
  simpa only [Pi.add_def, add_zero] using
    ProbabilityTheory.IndepFun.hasLaw_add_multivariateGaussian hind
      (HasLaw.affine_multivariateGaussian huPrev hC A b) (h.hasLaw_stateNoise ht) hAC hQ

/-- One-step linear-Gaussian observation law pushforward: if $u_t \sim \mathcal{N}(m, C)$ with
$C, R_t \succeq 0$ and measurable `M.F`, then
$y_t \sim \mathcal{N}(H_t m, H_t C H_t^\top + R_t)$ for $1 \le t \le T$. -/
theorem IsFullOrderSSMRealization.hasLaw_obs_of_gaussian
    (h : IsFullOrderSSMRealization M T Tf P u ξ y η) (hF : Measurable M.F)
    {m : EuclideanSpace ℝ du} {C : Matrix du du ℝ} (hC : C.PosSemidef)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 T) (hRt : (M.R t).PosSemidef)
    (hu : HasLaw (u t) (multivariateGaussian m C) P) :
    HasLaw (y t)
      (multivariateGaussian ((M.H t).toEuclideanLin m) (M.H t * C * (M.H t)ᵀ + M.R t)) P := by
  have hind : IndepFun (fun ω ↦ (M.H t).toEuclideanLin (u t ω) + 0) (η t) P :=
    (h.indepFun_state_obsNoise hF ht).comp
      ((M.H t).toEuclideanLin.toContinuousLinearMap.measurable.add measurable_const) measurable_id
  have hHC : (M.H t * C * (M.H t)ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hC.mul_mul_conjTranspose_same (M.H t)
  rw [h.obs_eq ht]
  simpa only [Pi.add_def, add_zero] using
    ProbabilityTheory.IndepFun.hasLaw_add_multivariateGaussian hind
      (HasLaw.affine_multivariateGaussian hu hC (M.H t) 0) (h.hasLaw_obsNoise ht) hHC hRt
end CausalGaussianPushforward

/-! ### Autonomous ODE flows, explicit numerical integrators, and spatial grids -/

section ODEFlowAndSpatialGrid

/-- Predicate asserting that `F : E → E` is a time-`Δs` flow map of $\frac{\mathrm{d}u}{\mathrm{d}s}
= f(u)$ on a real normed space `E`. -/
def IsODEFlowMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (Δs : ℝ) (F : E → E) : Prop :=
  ∀ u₀ : E, ∃ γ : ℝ → E, γ 0 = u₀ ∧ (∀ s : ℝ, HasDerivAt γ (f (γ s)) s) ∧ γ Δs = F u₀

@[simp, grind =] lemma isODEFlowMap_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (Δs : ℝ) (F : E → E) : IsODEFlowMap f Δs F ↔
      ∀ u₀ : E, ∃ γ : ℝ → E, γ 0 = u₀ ∧ (∀ s : ℝ, HasDerivAt γ (f (γ s)) s) ∧ γ Δs = F u₀ :=
  Iff.rfl

/-- Exact time-`Δs` flow map $u_0 \mapsto u_0 + \Delta_s \cdot v$ for constant $f(u) = v$. -/
theorem isODEFlowMap_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) (Δs : ℝ) : IsODEFlowMap (fun _ ↦ v) Δs (fun u₀ ↦ u₀ + Δs • v) :=
  fun u₀ ↦ ⟨fun s ↦ u₀ + s • v, by simp,
    fun s ↦ by simpa using ((hasDerivAt_id s).smul_const v).const_add u₀, rfl⟩

/-- Exact time-`Δs` flow map $u_0 \mapsto e^{\lambda \Delta_s} u_0$ for $f(u) = \lambda u$. -/
theorem isODEFlowMap_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (lam Δs : ℝ) :
    IsODEFlowMap (fun u : E ↦ lam • u) Δs (fun u₀ ↦ Real.exp (lam * Δs) • u₀) := by
  intro u₀
  refine ⟨fun s ↦ Real.exp (lam * s) • u₀, by simp, fun s ↦ ?_, rfl⟩
  have hlin : HasDerivAt (fun r : ℝ ↦ lam * r) lam s := by
    simpa using (hasDerivAt_id s).const_mul lam
  simpa [mul_comm, mul_smul] using hlin.exp.smul_const u₀

/-- Exact time-`Δs` flow map $u_0 \mapsto \mathrm{diag}(e^{d_i \Delta_s})\,u_0$ for diagonal linear
vector field $f(u) = \mathrm{diag}(d)\,u$ on `EuclideanSpace ℝ ι`. -/
theorem isODEFlowMap_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) (Δs : ℝ) :
    IsODEFlowMap (fun u ↦ (Matrix.diagonal d).toEuclideanLin u) Δs
      (fun u₀ ↦ (Matrix.diagonal fun i ↦ Real.exp (d i * Δs)).toEuclideanLin u₀) := by
  intro u₀
  let γ : ℝ → EuclideanSpace ℝ ι :=
    fun s ↦ ∑ i : ι, (Real.exp (d i * s) * u₀ i) • EuclideanSpace.single i (1 : ℝ)
  have hγ : ∀ s i, (γ s).ofLp i = Real.exp (d i * s) * u₀.ofLp i := fun s i ↦ by
    simp [γ, Pi.single_apply]
  have hdiag : ∀ (c : ι → ℝ) (v : EuclideanSpace ℝ ι) (i : ι),
      ((Matrix.diagonal c).toEuclideanLin v).ofLp i = c i * v.ofLp i := fun c v i ↦ by
    have hv := congr_fun (Matrix.ofLp_toLpLin (p := 2) (q := 2) (Matrix.diagonal c) v) i
    rwa [Matrix.toLin'_apply, Matrix.mulVec_diagonal] at hv
  refine ⟨γ, by ext i; simp [hγ], fun s ↦ ?_, by ext i; rw [hγ, hdiag]⟩
  have hsum : HasDerivAt γ (∑ i ∈ Finset.univ,
      (d i * (Real.exp (d i * s) * u₀ i)) • EuclideanSpace.single i (1 : ℝ)) s := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hlin : HasDerivAt (fun r : ℝ ↦ d i * r) (d i) s := by
      simpa using (hasDerivAt_id s).const_mul (d i)
    have hcoef : HasDerivAt (fun r : ℝ ↦ Real.exp (d i * r) * u₀ i)
        (d i * (Real.exp (d i * s) * u₀ i)) s := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hlin.exp.mul_const (u₀ i)
    exact hcoef.smul_const (EuclideanSpace.single i (1 : ℝ))
  convert hsum using 1; ext i; rw [hdiag d (γ s) i, hγ]; simp [Pi.single_apply]

/-- Single forward Euler step $u + h \cdot f(u)$ with step size `h`. -/
def eulerStep {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E → E) (h : ℝ) (u : E) : E :=
  u + h • f u
lemma eulerStep_def {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E → E) (h : ℝ) :
    eulerStep f h = fun u ↦ u + h • f u := rfl
@[simp, grind =] lemma eulerStep_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (h : ℝ) (u : E) : eulerStep f h u = u + h • f u := rfl

/-- On the scalar linear test equation $u' = a u$, `eulerStep` multiplies by $1 + a h$. -/
theorem eulerStep_linear_real (a h u₀ : ℝ) :
    eulerStep (fun u : ℝ ↦ a * u) h u₀ = (1 + a * h) * u₀ := by simp [eulerStep_apply]; ring

/-- Classical fourth-order Runge–Kutta step for `f : E → E` with step size `h`. -/
noncomputable def rk4Step {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (h : ℝ) (u : E) : E :=
  let k₁ := f u; let k₂ := f (u + (h / 2) • k₁)
  let k₃ := f (u + (h / 2) • k₂); let k₄ := f (u + h • k₃)
  u + (h / 6) • (k₁ + (2 : ℝ) • k₂ + (2 : ℝ) • k₃ + k₄)
lemma rk4Step_def {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E → E) (h : ℝ) (u : E) :
    rk4Step f h u =
      let k₁ := f u; let k₂ := f (u + (h / 2) • k₁)
      let k₃ := f (u + (h / 2) • k₂); let k₄ := f (u + h • k₃)
      u + (h / 6) • (k₁ + (2 : ℝ) • k₂ + (2 : ℝ) • k₃ + k₄) := rfl
@[simp, grind =] lemma rk4Step_zero_step {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (u : E) : rk4Step f 0 u = u := by simp [rk4Step_def]

/-- On $u' = a u$, `rk4Step` reproduces $1 + a h + \frac{(a h)^2}{2} + \frac{(a h)^3}{6} +
\frac{(a h)^4}{24}$. -/
theorem rk4Step_linear_real (a h u₀ : ℝ) :
    rk4Step (fun u : ℝ ↦ a * u) h u₀ =
      (1 + a * h + (a * h) ^ 2 / 2 + (a * h) ^ 3 / 6 + (a * h) ^ 4 / 24) * u₀ := by
  simp only [rk4Step_def, smul_eq_mul]; ring

/-- `k`-fold composition `step^[k] u` of a one-step numerical integrator across substeps. -/
def iterateStep {E : Type*} (step : E → E) (k : ℕ) (u : E) : E := step^[k] u
lemma iterateStep_def {E : Type*} (step : E → E) (k : ℕ) : iterateStep step k = step^[k] := rfl
@[simp, grind =] lemma iterateStep_zero {E : Type*} (step : E → E) (u : E) :
    iterateStep step 0 u = u := rfl
@[simp, grind =] lemma iterateStep_one {E : Type*} (step : E → E) (u : E) :
    iterateStep step 1 u = step u := rfl
lemma iterateStep_succ {E : Type*} (step : E → E) (k : ℕ) (u : E) :
    iterateStep step (k + 1) u = step (iterateStep step k u) :=
  Function.iterate_succ_apply' step k u
lemma iterateStep_add {E : Type*} (step : E → E) (j k : ℕ) (u : E) :
    iterateStep step (j + k) u = iterateStep step j (iterateStep step k u) :=
  Function.iterate_add_apply step j k u

/-- Multi-step `rk4Step` propagation on $u' = a u$ raises the fourth-order factor to power `k`. -/
theorem iterateStep_rk4Step_linear_real (a h : ℝ) (k : ℕ) (u₀ : ℝ) :
    iterateStep (rk4Step (fun u : ℝ ↦ a * u) h) k u₀ =
      (1 + a * h + (a * h) ^ 2 / 2 + (a * h) ^ 3 / 6 + (a * h) ^ 4 / 24) ^ k * u₀ := by
  induction k with
  | zero => simp
  | succ k ih => rw [iterateStep_succ, ih, rk4Step_linear_real]; ring

/-- Spatial mesh spacing $\Delta x = \frac{\mathsf{L}}{M - 1}$ on $[0, \mathsf{L}]$. -/
noncomputable def gridStep (L : ℝ) (M : ℕ) : ℝ := L / ((M : ℝ) - 1)
lemma gridStep_def (L : ℝ) (M : ℕ) : gridStep L M = L / ((M : ℝ) - 1) := rfl

/-- Uniform spatial discretization grid $x_i = i \cdot \Delta x$ indexed by `i : Fin M`. -/
noncomputable def uniformSpatialGrid (L : ℝ) (M : ℕ) (i : Fin M) : ℝ :=
  (i.val : ℝ) * gridStep L M
lemma uniformSpatialGrid_def (L : ℝ) (M : ℕ) :
    uniformSpatialGrid L M = fun i : Fin M ↦ (i.val : ℝ) * gridStep L M := rfl
@[simp, grind =] lemma uniformSpatialGrid_apply (L : ℝ) (M : ℕ) (i : Fin M) :
    uniformSpatialGrid L M i = (i.val : ℝ) * gridStep L M := rfl

/-- Left boundary node identity $x_0 = 0$ of `uniformSpatialGrid`. -/
theorem uniformSpatialGrid_zero (L : ℝ) {M : ℕ} (hM : 0 < M) :
    uniformSpatialGrid L M ⟨0, hM⟩ = 0 := by simp

/-- Right boundary node identity $x_{M-1} = \mathsf{L}$ of `uniformSpatialGrid` for $M \ge 2$. -/
theorem uniformSpatialGrid_last (L : ℝ) {M : ℕ} (hM : 2 ≤ M) :
    uniformSpatialGrid L M ⟨M - 1, by omega⟩ = L := by
  rw [uniformSpatialGrid_apply, gridStep_def]
  have hsub : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by simpa using Nat.cast_sub (by omega : 1 ≤ M)
  have hne : (M : ℝ) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  rw [hsub, mul_div_cancel₀ L hne]

/-- Constant adjacent-node spacing $x_{i+1} - x_i = \Delta x$ of `uniformSpatialGrid`. -/
theorem uniformSpatialGrid_succ_sub (L : ℝ) {M i : ℕ} (hi : i + 1 < M) :
    uniformSpatialGrid L M ⟨i + 1, hi⟩ -
      uniformSpatialGrid L M ⟨i, Nat.lt_of_succ_lt hi⟩ = gridStep L M := by
  simp only [uniformSpatialGrid_apply, Nat.cast_add, Nat.cast_one]; ring

/-- Strict monotonicity $0 = x_0 < \dots < x_{M-1} = \mathsf{L}$ when $\mathsf{L} > 0, M \ge 2$. -/
theorem strictMono_uniformSpatialGrid {L : ℝ} {M : ℕ} (hL : 0 < L) (hM : 2 ≤ M) :
    StrictMono (uniformSpatialGrid L M) := by
  intro i j hij
  have hden : 0 < (M : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) (div_pos hL hden)

end ODEFlowAndSpatialGrid

end FullOrderSSM

/-! ### Reduced-order and combined state-space models -/

section ReducedOrderSSM

/-- Parameterized reduced-order state-space model with latent index `dz`, state index `du`, and
observation index `dy`. -/
@[ext]
structure ReducedOrderSSM (dz du dy : Type*) where
  /-- Latent dynamics transition map $G_\alpha : \mathbb{R}^{d_z} \to \mathbb{R}^{d_z}$. -/
  G : EuclideanSpace ℝ dz → EuclideanSpace ℝ dz
  /-- Latent dynamics error covariance matrix $S_\beta \in \mathbb{R}^{d_z \times d_z}$. -/
  S : Matrix dz dz ℝ
  /-- Decoder map $\mathcal{D}_\gamma : \mathbb{R}^{d_z} \to \mathbb{R}^{d_u}$. -/
  D : EuclideanSpace ℝ dz → EuclideanSpace ℝ du
  /-- Time-indexed linear observation matrices $H_t \in \mathbb{R}^{d_y \times d_u}$. -/
  H : ℕ → Matrix dy du ℝ
  /-- Time-indexed observation noise covariance matrices $R_t \in \mathbb{R}^{d_y \times d_y}$. -/
  R : ℕ → Matrix dy dy ℝ
  /-- Initial latent state distribution $p_z$ on $\mathbb{R}^{d_z}$. -/
  initLaw : Measure (EuclideanSpace ℝ dz)

/-- Combined latent-to-observation map $\mathcal{H}_{\gamma,t}(z) = H_t \mathcal{D}_\gamma(z)$. -/
noncomputable def ReducedOrderSSM.combinedObsOp {dz du dy : Type*} [Fintype du] [DecidableEq du]
    (M : ReducedOrderSSM dz du dy) (t : ℕ) (z : EuclideanSpace ℝ dz) : EuclideanSpace ℝ dy :=
  (M.H t).toEuclideanLin (M.D z)
lemma ReducedOrderSSM.combinedObsOp_def {dz du dy : Type*} [Fintype du] [DecidableEq du]
    (M : ReducedOrderSSM dz du dy) (t : ℕ) :
    M.combinedObsOp t = fun z ↦ (M.H t).toEuclideanLin (M.D z) := rfl
@[simp, grind =] lemma ReducedOrderSSM.combinedObsOp_apply {dz du dy : Type*}
    [Fintype du] [DecidableEq du] (M : ReducedOrderSSM dz du dy) (t : ℕ)
    (z : EuclideanSpace ℝ dz) : M.combinedObsOp t z = (M.H t).toEuclideanLin (M.D z) := rfl

private lemma measurable_combinedObsOp {dz du dy : Type*} [Fintype du] [DecidableEq du] [Finite dy]
    {M : ReducedOrderSSM dz du dy} (hD : Measurable M.D) (t : ℕ) :
    Measurable (M.combinedObsOp t) := by
  let _ := Fintype.ofFinite dy
  exact (M.H t).toEuclideanLin.toContinuousLinearMap.measurable.comp hD

section RealizationEquivalences
universe u
variable {dz du dy : Type u} {Ω : Type*}
  [Fintype dz] [Fintype du] [Fintype dy] [DecidableEq dz] [DecidableEq du] [DecidableEq dy]
  [MeasurableSpace Ω]

/-- Stochastic realization of a reduced-order SSM `M` on `(Ω, P)` with explicit decoded states
$u_t = \mathcal{D}_\gamma(z_t)$ on `1 ≤ t ≤ T + Tf` and observations $y_t = H_t u_t + \eta_t$ on
`1 ≤ t ≤ T`. -/
def IsReducedOrderSSMRealization (M : ReducedOrderSSM dz du dy) (T Tf : ℕ) (P : Measure Ω)
    (z ζ : ℕ → Ω → EuclideanSpace ℝ dz) (u : ℕ → Ω → EuclideanSpace ℝ du)
    (y η : ℕ → Ω → EuclideanSpace ℝ dy) : Prop :=
  HasLaw (z 0) M.initLaw P ∧
    (∀ t ∈ Finset.Icc 1 (T + Tf),
      HasLaw (ζ t) (multivariateGaussian 0 M.S) P ∧ z t = fun ω ↦ M.G (z (t - 1) ω) + ζ t ω) ∧
    (∀ t ∈ Finset.Icc 1 (T + Tf), u t = fun ω ↦ M.D (z t ω)) ∧
    (∀ t ∈ Finset.Icc 1 T,
      HasLaw (η t) (multivariateGaussian 0 (M.R t)) P ∧
        y t = fun ω ↦ (M.H t).toEuclideanLin (u t ω) + η t ω) ∧
    iIndepFun (ssmNoiseFamily T Tf (z 0) ζ η) P

@[simp, grind =] lemma isReducedOrderSSMRealization_iff (M : ReducedOrderSSM dz du dy) (T Tf : ℕ)
    (P : Measure Ω) (z ζ : ℕ → Ω → EuclideanSpace ℝ dz) (u : ℕ → Ω → EuclideanSpace ℝ du)
    (y η : ℕ → Ω → EuclideanSpace ℝ dy) :
    IsReducedOrderSSMRealization M T Tf P z ζ u y η ↔
      HasLaw (z 0) M.initLaw P ∧
        (∀ t ∈ Finset.Icc 1 (T + Tf),
          HasLaw (ζ t) (multivariateGaussian 0 M.S) P ∧ z t = fun ω ↦ M.G (z (t - 1) ω) + ζ t ω) ∧
        (∀ t ∈ Finset.Icc 1 (T + Tf), u t = fun ω ↦ M.D (z t ω)) ∧
        (∀ t ∈ Finset.Icc 1 T,
          HasLaw (η t) (multivariateGaussian 0 (M.R t)) P ∧
            y t = fun ω ↦ (M.H t).toEuclideanLin (u t ω) + η t ω) ∧
        iIndepFun (ssmNoiseFamily T Tf (z 0) ζ η) P := Iff.rfl

/-- Stochastic realization of the combined latent-observation form of `M` using `M.combinedObsOp`.
-/
def IsCombinedSSMRealization (M : ReducedOrderSSM dz du dy) (T Tf : ℕ) (P : Measure Ω)
    (z ζ : ℕ → Ω → EuclideanSpace ℝ dz) (y η : ℕ → Ω → EuclideanSpace ℝ dy) : Prop :=
  HasLaw (z 0) M.initLaw P ∧
    (∀ t ∈ Finset.Icc 1 (T + Tf),
      HasLaw (ζ t) (multivariateGaussian 0 M.S) P ∧ z t = fun ω ↦ M.G (z (t - 1) ω) + ζ t ω) ∧
    (∀ t ∈ Finset.Icc 1 T,
      HasLaw (η t) (multivariateGaussian 0 (M.R t)) P ∧
        y t = fun ω ↦ M.combinedObsOp t (z t ω) + η t ω) ∧
    iIndepFun (ssmNoiseFamily T Tf (z 0) ζ η) P

@[simp, grind =] lemma isCombinedSSMRealization_iff (M : ReducedOrderSSM dz du dy) (T Tf : ℕ)
    (P : Measure Ω) (z ζ : ℕ → Ω → EuclideanSpace ℝ dz) (y η : ℕ → Ω → EuclideanSpace ℝ dy) :
    IsCombinedSSMRealization M T Tf P z ζ y η ↔
      HasLaw (z 0) M.initLaw P ∧
        (∀ t ∈ Finset.Icc 1 (T + Tf),
          HasLaw (ζ t) (multivariateGaussian 0 M.S) P ∧ z t = fun ω ↦ M.G (z (t - 1) ω) + ζ t ω) ∧
        (∀ t ∈ Finset.Icc 1 T,
          HasLaw (η t) (multivariateGaussian 0 (M.R t)) P ∧
            y t = fun ω ↦ M.combinedObsOp t (z t ω) + η t ω) ∧
        iIndepFun (ssmNoiseFamily T Tf (z 0) ζ η) P := Iff.rfl

/-- Equivalence between `IsReducedOrderSSMRealization` and `IsCombinedSSMRealization` coupled with
$u_t = \mathcal{D}_\gamma(z_t)$ on `1 ≤ t ≤ T + Tf`. -/
theorem isReducedOrderSSMRealization_iff_isCombinedSSMRealization
    (M : ReducedOrderSSM dz du dy) (T Tf : ℕ) (P : Measure Ω)
    (z ζ : ℕ → Ω → EuclideanSpace ℝ dz) (u : ℕ → Ω → EuclideanSpace ℝ du)
    (y η : ℕ → Ω → EuclideanSpace ℝ dy) :
    IsReducedOrderSSMRealization M T Tf P z ζ u y η ↔
      IsCombinedSSMRealization M T Tf P z ζ y η ∧
        ∀ t ∈ Finset.Icc 1 (T + Tf), u t = fun ω ↦ M.D (z t ω) := by
  constructor
  · rintro ⟨hz0, hstate, hdec, hobs, hind⟩
    refine ⟨⟨hz0, hstate, fun t ht ↦ ?_, hind⟩, hdec⟩
    have ht' : t ∈ Finset.Icc 1 (T + Tf) := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1,
      Nat.le_trans (Finset.mem_Icc.mp ht).2 (Nat.le_add_right T Tf)⟩
    refine ⟨(hobs t ht).1, ?_⟩; rw [(hobs t ht).2, hdec t ht']; rfl
  · rintro ⟨⟨hz0, hstate, hobs, hind⟩, hdec⟩
    refine ⟨hz0, hstate, hdec, fun t ht ↦ ?_, hind⟩
    have ht' : t ∈ Finset.Icc 1 (T + Tf) := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1,
      Nat.le_trans (Finset.mem_Icc.mp ht).2 (Nat.le_add_right T Tf)⟩
    refine ⟨(hobs t ht).1, ?_⟩; rw [(hobs t ht).2, hdec t ht']; rfl

/-- With decoded states defined as `fun t ω ↦ M.D (z t ω)`, reduced-order and combined realizations
are equivalent. -/
theorem isReducedOrderSSMRealization_decode_iff (M : ReducedOrderSSM dz du dy) (T Tf : ℕ)
    (P : Measure Ω) (z ζ : ℕ → Ω → EuclideanSpace ℝ dz) (y η : ℕ → Ω → EuclideanSpace ℝ dy) :
    IsReducedOrderSSMRealization M T Tf P z ζ (fun t ω ↦ M.D (z t ω)) y η ↔
      IsCombinedSSMRealization M T Tf P z ζ y η := by
  rw [isReducedOrderSSMRealization_iff_isCombinedSSMRealization]; simp

/-- Existential elimination of `u`: `(z, ζ, y, η)` admits a decoded trajectory `u` satisfying
`IsReducedOrderSSMRealization` iff it satisfies `IsCombinedSSMRealization`. -/
theorem exists_isReducedOrderSSMRealization_iff (M : ReducedOrderSSM dz du dy) (T Tf : ℕ)
    (P : Measure Ω) (z ζ : ℕ → Ω → EuclideanSpace ℝ dz) (y η : ℕ → Ω → EuclideanSpace ℝ dy) :
    (∃ u, IsReducedOrderSSMRealization M T Tf P z ζ u y η) ↔
      IsCombinedSSMRealization M T Tf P z ζ y η :=
  ⟨fun ⟨_, hu⟩ ↦ (isReducedOrderSSMRealization_iff_isCombinedSSMRealization M T Tf P z ζ _ y η).mp
    hu |>.1,
   fun hc ↦ ⟨fun t ω ↦ M.D (z t ω), (isReducedOrderSSMRealization_decode_iff M T Tf P z ζ y η).mpr
    hc⟩⟩
end RealizationEquivalences

/-- Canonical embedding of `FullOrderSSM du dy` into `ReducedOrderSSM du du dy` with `D := id`. -/
def FullOrderSSM.toReducedOrderSSM {du dy : Type*} (M : FullOrderSSM du dy) :
    ReducedOrderSSM du du dy :=
  { G := M.F, S := M.Q, D := id, H := M.H, R := M.R, initLaw := M.initLaw }
lemma FullOrderSSM.toReducedOrderSSM_def {du dy : Type*} (M : FullOrderSSM du dy) :
    M.toReducedOrderSSM =
      { G := M.F, S := M.Q, D := id, H := M.H, R := M.R, initLaw := M.initLaw } := rfl
@[simp, grind =] lemma FullOrderSSM.toReducedOrderSSM_G {du dy : Type*} (M : FullOrderSSM du dy) :
    M.toReducedOrderSSM.G = M.F := rfl
@[simp, grind =] lemma FullOrderSSM.toReducedOrderSSM_S {du dy : Type*} (M : FullOrderSSM du dy) :
    M.toReducedOrderSSM.S = M.Q := rfl
@[simp, grind =] lemma FullOrderSSM.toReducedOrderSSM_D {du dy : Type*} (M : FullOrderSSM du dy) :
    M.toReducedOrderSSM.D = id := rfl
@[simp, grind =] lemma FullOrderSSM.toReducedOrderSSM_H {du dy : Type*} (M : FullOrderSSM du dy) :
    M.toReducedOrderSSM.H = M.H := rfl
@[simp, grind =] lemma FullOrderSSM.toReducedOrderSSM_R {du dy : Type*} (M : FullOrderSSM du dy) :
    M.toReducedOrderSSM.R = M.R := rfl
@[simp, grind =] lemma FullOrderSSM.toReducedOrderSSM_initLaw {du dy : Type*}
    (M : FullOrderSSM du dy) : M.toReducedOrderSSM.initLaw = M.initLaw := rfl

/-- For an embedded full-order SSM, `combinedObsOp t` equals `(M.H t).toEuclideanLin`. -/
@[simp, grind =] theorem FullOrderSSM.combinedObsOp_toReducedOrderSSM {du dy : Type*}
    [Fintype du] [DecidableEq du] (M : FullOrderSSM du dy) (t : ℕ) :
    M.toReducedOrderSSM.combinedObsOp t = ⇑(M.H t).toEuclideanLin := rfl

/-- Realization equivalence between a full-order SSM and `IsCombinedSSMRealization` of
`M.toReducedOrderSSM`. -/
theorem isCombinedSSMRealization_toReducedOrderSSM_iff.{u} {du dy : Type u} {Ω : Type*}
    [Fintype du] [Fintype dy] [DecidableEq du] [DecidableEq dy] [MeasurableSpace Ω]
    (M : FullOrderSSM du dy) (T Tf : ℕ) (P : Measure Ω)
    (u ξ : ℕ → Ω → EuclideanSpace ℝ du) (y η : ℕ → Ω → EuclideanSpace ℝ dy) :
    IsCombinedSSMRealization M.toReducedOrderSSM T Tf P u ξ y η ↔
      IsFullOrderSSMRealization M T Tf P u ξ y η := Iff.rfl

/-- Realization equivalence between a full-order SSM and `IsReducedOrderSSMRealization` of
`M.toReducedOrderSSM` with `u` serving as both latent and decoded state. -/
theorem isReducedOrderSSMRealization_toReducedOrderSSM_iff.{u} {du dy : Type u} {Ω : Type*}
    [Fintype du] [Fintype dy] [DecidableEq du] [DecidableEq dy] [MeasurableSpace Ω]
    (M : FullOrderSSM du dy) (T Tf : ℕ) (P : Measure Ω)
    (u ξ : ℕ → Ω → EuclideanSpace ℝ du) (y η : ℕ → Ω → EuclideanSpace ℝ dy) :
    IsReducedOrderSSMRealization M.toReducedOrderSSM T Tf P u ξ u y η ↔
      IsFullOrderSSMRealization M T Tf P u ξ y η := by
  rw [isReducedOrderSSMRealization_iff_isCombinedSSMRealization,
    isCombinedSSMRealization_toReducedOrderSSM_iff]; simp

private def simLatentTrajectory {dz : Type*} {Ω : Type*}
    (G : EuclideanSpace ℝ dz → EuclideanSpace ℝ dz) (z₀ : Ω → EuclideanSpace ℝ dz)
    (ζ : ℕ → Ω → EuclideanSpace ℝ dz) : ℕ → Ω → EuclideanSpace ℝ dz
  | 0 => z₀ | t + 1 => fun ω ↦ G (simLatentTrajectory G z₀ ζ t ω) + ζ (t + 1) ω

/-- Canonical product-measure realization existence for any `ReducedOrderSSM` whose initial latent
law `M.initLaw` is a probability measure. -/
theorem ReducedOrderSSM.exists_realization.{u} {dz du dy : Type u}
    [Fintype dz] [Fintype du] [Fintype dy] [DecidableEq dz] [DecidableEq du] [DecidableEq dy]
    (M : ReducedOrderSSM dz du dy) [IsProbabilityMeasure M.initLaw] (T Tf : ℕ) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (z ζ : ℕ → Ω → EuclideanSpace ℝ dz) (u : ℕ → Ω → EuclideanSpace ℝ du)
      (y η : ℕ → Ω → EuclideanSpace ℝ dy),
      IsReducedOrderSSMRealization M T Tf P z ζ u y η := by
  classical
  let μ : (idx : Unit ⊕ ↥(Finset.Icc 1 (T + Tf)) ⊕ ↥(Finset.Icc 1 T)) →
      Measure (SSMNoiseSpace dz dy T Tf idx)
    | Sum.inl () => M.initLaw
    | Sum.inr (Sum.inl _) => multivariateGaussian 0 M.S
    | Sum.inr (Sum.inr t) => multivariateGaussian 0 (M.R t.1)
  have hprob : ∀ idx, IsProbabilityMeasure (μ idx)
    | Sum.inl () => inferInstanceAs (IsProbabilityMeasure M.initLaw)
    | Sum.inr (Sum.inl _) => inferInstanceAs (IsProbabilityMeasure (multivariateGaussian 0 M.S))
    | Sum.inr (Sum.inr t) =>
      inferInstanceAs (IsProbabilityMeasure (multivariateGaussian 0 (M.R t.1)))
  let Ω := ∀ idx, SSMNoiseSpace dz dy T Tf idx
  let P : Measure Ω := Measure.pi μ
  let z₀ : Ω → EuclideanSpace ℝ dz := fun ω ↦ ω (Sum.inl ())
  let ζ : ℕ → Ω → EuclideanSpace ℝ dz := fun t ω ↦
    if ht : t ∈ Finset.Icc 1 (T + Tf) then ω (Sum.inr (Sum.inl ⟨t, ht⟩)) else 0
  let η : ℕ → Ω → EuclideanSpace ℝ dy := fun t ω ↦
    if ht : t ∈ Finset.Icc 1 T then ω (Sum.inr (Sum.inr ⟨t, ht⟩)) else 0
  let z : ℕ → Ω → EuclideanSpace ℝ dz := simLatentTrajectory M.G z₀ ζ
  let u : ℕ → Ω → EuclideanSpace ℝ du := fun t ω ↦ M.D (z t ω)
  let y : ℕ → Ω → EuclideanSpace ℝ dy := fun t ω ↦ (M.H t).toEuclideanLin (u t ω) + η t ω
  have hproj : ∀ idx, HasLaw (fun ω : Ω ↦ ω idx) (μ idx) P := fun idx ↦
    (measurePreserving_eval μ idx).hasLaw
  have hfam_eq : ssmNoiseFamily T Tf (z 0) ζ η = fun idx (ω : Ω) ↦ ω idx := by
    ext idx ω; rcases idx with _ | (⟨t, ht⟩ | ⟨t, ht⟩)
    · rfl
    · dsimp [ssmNoiseFamily, ζ]; split_ifs; rfl
    · dsimp [ssmNoiseFamily, η]; split_ifs; rfl
  refine ⟨Ω, inferInstance, P, inferInstance, z, ζ, u, y, η,
    hproj (Sum.inl ()), fun t ht ↦ ⟨?_, ?_⟩, fun _ _ ↦ rfl, fun t ht ↦ ⟨?_, rfl⟩, ?_⟩
  · have hζt : ζ t = fun ω : Ω ↦ ω (Sum.inr (Sum.inl ⟨t, ht⟩)) := by
      funext ω; dsimp [ζ]; split_ifs; rfl
    rw [hζt]; exact hproj (Sum.inr (Sum.inl ⟨t, ht⟩))
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.mem_Icc.mp ht).1)
    rfl
  · have hηt : η t = fun ω : Ω ↦ ω (Sum.inr (Sum.inr ⟨t, ht⟩)) := by
      funext ω; dsimp [η]; split_ifs; rfl
    rw [hηt]; exact hproj (Sum.inr (Sum.inr ⟨t, ht⟩))
  · rw [hfam_eq]; exact (iIndepFun_iff_hasLaw_pi_pi hproj).mpr HasLaw.id

/-- Canonical product-measure realization existence for any `FullOrderSSM` whose initial state law
`M.initLaw` is a probability measure. -/
theorem FullOrderSSM.exists_realization.{u} {du dy : Type u}
    [Fintype du] [Fintype dy] [DecidableEq du] [DecidableEq dy]
    (M : FullOrderSSM du dy) [IsProbabilityMeasure M.initLaw] (T Tf : ℕ) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (u ξ : ℕ → Ω → EuclideanSpace ℝ du) (y η : ℕ → Ω → EuclideanSpace ℝ dy),
      IsFullOrderSSMRealization M T Tf P u ξ y η := by
  have hprob : IsProbabilityMeasure M.toReducedOrderSSM.initLaw := by
    simpa using inferInstanceAs (IsProbabilityMeasure M.initLaw)
  obtain ⟨Ω, mΩ, P, hP, z, ζ, u, y, η, hR⟩ := M.toReducedOrderSSM.exists_realization T Tf
  have hc := (isReducedOrderSSMRealization_iff_isCombinedSSMRealization
    M.toReducedOrderSSM T Tf P z ζ u y η).mp hR |>.1
  exact ⟨Ω, mΩ, P, hP, z, ζ, y, η,
    (isCombinedSSMRealization_toReducedOrderSSM_iff M T Tf P z ζ y η).mp hc⟩

end ReducedOrderSSM

end Papers.arxiv_2301_11961
