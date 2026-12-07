module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bowen Yi, Leyan Fang, Romeo Ortega, "On the
   solvability of parameter estimation-based observers for nonlinear systems",
   arXiv:2603.09076 (v2), https://arxiv.org/abs/2603.09076. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2603_09076.Appendix
public import Papers.arxiv_2603_09076.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Time-Varying Observability Map and Global Identifiability Engine

Formalization of Section 4.1 (Eqs. (15)–(17), Proposition 3 `prop:global_id` abstract engine) of
`arXiv:2603.09076` (v2) under standard Lean axioms, localized to local flows `IsFlowOn` and
`C¹` PEBO maps `ContDiffOn` on `𝒳 ×ˢ J`:

- `diffOp`, `iterDiffOp`, `observabilityMap`: time-varying Lie differential operator `D_f` and
  `k`-th order observability map `𝒪_k(x, t)` (Eq. (15)), with `C^m` regularity and
  trajectory/variational derivative identities for local flows `IsFlowOn`.
- `feasibleParamSet`, `feasibleParamInter`, `peboCost`: feasible parameter sets `Ω_τ`, their
  intersection `Θ(t)`, and the least-squares PEBO identification cost functional `J`
  (Eqs. (16)–(17)).
- `continuousOn_leftInv_curve_of_injOn`, `contDiffAt_leftInv_curve_of_injectiveImmersion`:
  continuity and `C¹` lift regularity of curves `φL(ζ(τ) + θ̂, τ)` via compactness and the
  implicit function theorem on `L† ∘ L`.
- `mem_feasibleParamInter_of_invariant_foliation_from`,
  `mem_feasibleParamInter_of_invariant_foliation`: membership of the invariant foliation parameter
  `φ(x(t₀), t₀) - ζ(t₀)` (and `t₀ = 0`) in `feasibleParamInter`.
- `global_identifiable_of_peboPDE_and_obs_from`, `global_identifiable_of_peboPDE_and_obs`:
  abstract Proposition 3 (`prop:global_id`) global identifiability engines for arbitrary extension
  initial time `t₀ ≥ 0` and `t₀ = 0`, under `IsFlowOn f X 𝒳 J` and `ContDiffOn` on `𝒳 ×ˢ J`.
- `intervalIntegrable_peboCost_of_open_injOn`: interval integrability of the least-squares PEBO
  cost residual on bounded open `𝒳` without continuity of `φL` or injectivity on `closure 𝒳`.
- `peboCost_unique_minimizer_of_integrable_from`, `peboCost_unique_minimizer_of_integrable`,
  `peboCost_unique_minimizer_of_open_from`, `peboCost_unique_minimizer_of_open`,
  `peboCost_unique_minimizer_of_injOn`: unique global minimizer theorems for `J`.

## Source correspondence

Corresponds to Section 4.1 (`sec:4a`, Eqs. (15)–(17), `prop:global_id`) of `arXiv:2603.09076`
(v2).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_09076

open MeasureTheory NormedSpace Set Filter Topology
open scoped ContDiff Interval

/-! ### Part 1: Differential Operator `D_f` and Observability Map `𝒪_k` -/

section ObservabilityDefinitions

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Time-varying differential operator `D_f g(x, t) = (∂g/∂x)(x, t) f(x, t) + (∂g/∂t)(x, t)`. -/
noncomputable def diffOp (f : E → ℝ → E) (g : E → ℝ → F) (x : E) (t : ℝ) : F :=
  fderiv ℝ (fun y ↦ g y t) x (f x t) + deriv (fun τ ↦ g x τ) t

theorem diffOp_def (f : E → ℝ → E) (g : E → ℝ → F) :
    diffOp f g = fun x t ↦ fderiv ℝ (fun y ↦ g y t) x (f x t) + deriv (fun τ ↦ g x τ) t := by rfl

@[simp]
theorem diffOp_apply (f : E → ℝ → E) (g : E → ℝ → F) (x : E) (t : ℝ) :
    diffOp f g x t = fderiv ℝ (fun y ↦ g y t) x (f x t) + deriv (fun τ ↦ g x τ) t := by rfl

/-- For a jointly differentiable map `g`, `D_f g(x, t)` equals the total Fréchet derivative of
`g` at `(x, t)` applied to `(f(x, t), 1)`. -/
theorem diffOp_eq_fderiv_prod {f : E → ℝ → E} {g : E → ℝ → F} {x : E} {t : ℝ}
    (hg : DifferentiableAt ℝ (fun p : E × ℝ ↦ g p.1 p.2) (x, t)) :
    diffOp f g x t = fderiv ℝ (fun p : E × ℝ ↦ g p.1 p.2) (x, t) (f x t, (1 : ℝ)) := by
  have hpair : (f x t, (1 : ℝ)) = (f x t, (0 : ℝ)) + ((0 : E), (1 : ℝ)) := by simp
  rw [diffOp_apply, hpair, map_add]
  congr 1
  · have hx' : HasFDerivAt (fun y ↦ g y t)
        ((fderiv ℝ (fun p : E × ℝ ↦ g p.1 p.2) (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x :=
      HasFDerivAt.comp (g := fun p : E × ℝ ↦ g p.1 p.2) (f := fun y : E ↦ (y, t)) x
        hg.hasFDerivAt ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))
    rw [hx'.fderiv]
    rfl
  · have ht' : HasDerivAt (fun τ ↦ g x τ)
        (fderiv ℝ (fun p : E × ℝ ↦ g p.1 p.2) (x, t) ((0 : E), (1 : ℝ))) t :=
      HasFDerivAt.comp_hasDerivAt (l := fun p : E × ℝ ↦ g p.1 p.2) (f := fun τ ↦ (x, τ)) t
        hg.hasFDerivAt ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
    exact ht'.deriv

/-- Joint `C^m` regularity of `D_f g` when `f` and `g` are jointly `C^(m + 1)`. -/
theorem diffOp_contDiff {m : ℕ} {f : E → ℝ → E} {g : E → ℝ → F}
    (hf : ContDiff ℝ (m + 1) (fun p : E × ℝ ↦ f p.1 p.2))
    (hg : ContDiff ℝ (m + 1) (fun p : E × ℝ ↦ g p.1 p.2)) :
    ContDiff ℝ m (fun p : E × ℝ ↦ diffOp f g p.1 p.2) := by
  have heq : (fun p : E × ℝ ↦ diffOp f g p.1 p.2) =
      fun p : E × ℝ ↦ fderiv ℝ (fun q : E × ℝ ↦ g q.1 q.2) p (f p.1 p.2, (1 : ℝ)) :=
    funext fun p ↦ diffOp_eq_fderiv_prod
      (hg.differentiable (by exact_mod_cast Nat.succ_ne_zero m) p)
  rw [heq]
  have hfd : ContDiff ℝ m (fun q : (E × ℝ) × (E × ℝ) ↦
      fderiv ℝ (fun r : E × ℝ ↦ g r.1 r.2) q.1 q.2) :=
    hg.contDiff_fderiv_apply (m := (m : ℕ∞ω)) (by rfl)
  have hf_m : ContDiff ℝ m (fun p : E × ℝ ↦ f p.1 p.2) :=
    hf.of_le (by exact_mod_cast Nat.le_succ m)
  exact hfd.comp (contDiff_id.prodMk (hf_m.prodMk contDiff_const))

/-- Iterated time-varying differential operator `D_f^j h(x, t)` (Section 4.1). -/
noncomputable def iterDiffOp (f : E → ℝ → E) (h : E → F) : ℕ → E → ℝ → F
  | 0 => fun x _ ↦ h x
  | j + 1 => diffOp f (iterDiffOp f h j)

@[simp]
theorem iterDiffOp_zero (f : E → ℝ → E) (h : E → F) (x : E) (t : ℝ) :
    iterDiffOp f h 0 x t = h x := by rfl

theorem iterDiffOp_succ (f : E → ℝ → E) (h : E → F) (j : ℕ) (x : E) (t : ℝ) :
    iterDiffOp f h (j + 1) x t = diffOp f (iterDiffOp f h j) x t := by rfl

/-- Joint `C^(m - j)` regularity of `D_f^j h` when `f` and `h` are `C^m` and `j ≤ m`. -/
theorem iterDiffOp_contDiff {m j : ℕ} {f : E → ℝ → E} {h : E → F}
    (hf : ContDiff ℝ m (fun p : E × ℝ ↦ f p.1 p.2))
    (hh : ContDiff ℝ m h) (hj : j ≤ m) :
    ContDiff ℝ (m - j : ℕ) (fun p : E × ℝ ↦ iterDiffOp f h j p.1 p.2) := by
  induction j with
  | zero =>
    simpa [iterDiffOp, Function.comp_def] using hh.comp contDiff_fst
  | succ j ih =>
    have hprev := ih (Nat.le_of_succ_le hj)
    have hsub : m - j = (m - (j + 1)) + 1 := by omega
    have hle : (m - (j + 1)) + 1 ≤ m := by omega
    have hg : ContDiff ℝ ((m - (j + 1) : ℕ) + 1) (fun p : E × ℝ ↦ iterDiffOp f h j p.1 p.2) := by
      simpa [hsub, Nat.cast_add, Nat.cast_one] using hprev
    have hf' : ContDiff ℝ ((m - (j + 1) : ℕ) + 1) (fun p : E × ℝ ↦ f p.1 p.2) :=
      hf.of_le (by exact_mod_cast hle)
    simpa [iterDiffOp_succ] using diffOp_contDiff hf' hg

/-- The `k`-th order time-varying observability map `𝒪_k(x, t) = (h(x), D_f h(x, t), ...,
D_f^k h(x, t))` (Eq. (15)). -/
noncomputable def observabilityMap (f : E → ℝ → E) (h : E → F) (k : ℕ) (x : E) (t : ℝ) :
    Fin (k + 1) → F :=
  fun j ↦ iterDiffOp f h j.1 x t

theorem observabilityMap_def (f : E → ℝ → E) (h : E → F) (k : ℕ) :
    observabilityMap f h k = fun x t j ↦ iterDiffOp f h j.1 x t := by rfl

@[simp]
theorem observabilityMap_apply (f : E → ℝ → E) (h : E → F) (k : ℕ) (x : E) (t : ℝ)
    (j : Fin (k + 1)) :
    observabilityMap f h k x t j = iterDiffOp f h j.1 x t := by rfl

/-- Joint `C¹` regularity of `𝒪_k` when `f` and `h` are `C^(k + 1)`. -/
theorem observabilityMap_contDiff {k : ℕ} {f : E → ℝ → E} {h : E → F}
    (hf : ContDiff ℝ (k + 1) (fun p : E × ℝ ↦ f p.1 p.2))
    (hh : ContDiff ℝ (k + 1) h) :
    ContDiff ℝ 1 (fun p : E × ℝ ↦ observabilityMap f h k p.1 p.2) := by
  refine contDiff_pi.2 fun j ↦ ?_
  have hj : j.1 ≤ k + 1 := Nat.le_of_lt j.2
  have h1 : 1 ≤ k + 1 - j.1 := by omega
  have hcd := iterDiffOp_contDiff (m := k + 1) (j := j.1)
    (by simpa [Nat.cast_add, Nat.cast_one] using hf)
    (by simpa [Nat.cast_add, Nat.cast_one] using hh) hj
  exact hcd.of_le (by exact_mod_cast h1)

/-! ### Part 2: Identities Along Trajectories and Flows -/

/-- Time derivative of `D_f^j h(γ(u), u)` along a trajectory `γ̇ = f(γ, u)` equals
`D_f^(j + 1) h(γ(τ), τ)`. -/
theorem hasDerivAt_iterDiffOp_comp {j : ℕ} {f : E → ℝ → E} {h : E → F}
    (hf : ContDiff ℝ (j + 1) (fun p : E × ℝ ↦ f p.1 p.2))
    (hh : ContDiff ℝ (j + 1) h) {γ : ℝ → E} {τ : ℝ}
    (hγ : HasDerivAt γ (f (γ τ) τ) τ) :
    HasDerivAt (fun u ↦ iterDiffOp f h j (γ u) u) (iterDiffOp f h (j + 1) (γ τ) τ) τ := by
  have hg_cd : ContDiff ℝ 1 (fun p : E × ℝ ↦ iterDiffOp f h j p.1 p.2) := by
    have hcd := iterDiffOp_contDiff (m := j + 1) (j := j)
      (by simpa [Nat.cast_add, Nat.cast_one] using hf)
      (by simpa [Nat.cast_add, Nat.cast_one] using hh) (Nat.le_succ j)
    simpa [Nat.add_sub_cancel_left] using hcd
  have hdiff : DifferentiableAt ℝ (fun p : E × ℝ ↦ iterDiffOp f h j p.1 p.2) (γ τ, τ) :=
    hg_cd.differentiable one_ne_zero (γ τ, τ)
  have hcomp : HasDerivAt (fun u ↦ iterDiffOp f h j (γ u) u)
      (fderiv ℝ (fun p : E × ℝ ↦ iterDiffOp f h j p.1 p.2) (γ τ, τ) (f (γ τ) τ, (1 : ℝ))) τ :=
    HasFDerivAt.comp_hasDerivAt (l := fun p : E × ℝ ↦ iterDiffOp f h j p.1 p.2)
      (f := fun u ↦ (γ u, u)) τ hdiff.hasFDerivAt (hγ.prodMk (hasDerivAt_id τ))
  rw [← diffOp_eq_fderiv_prod hdiff] at hcomp
  exact hcomp

/-- The `j`-th time derivative of `u ↦ h(γ(u))` on an open interval equals `D_f^j h(γ(τ), τ)`. -/
theorem iteratedDeriv_comp_eq_iterDiffOp {k j : ℕ} {f : E → ℝ → E} {h : E → F}
    (hf : ContDiff ℝ k (fun p : E × ℝ ↦ f p.1 p.2))
    (hh : ContDiff ℝ k h) {γ : ℝ → E} {a b : ℝ}
    (hγ : ∀ τ ∈ Ioo a b, HasDerivAt γ (f (γ τ) τ) τ)
    (hj : j ≤ k) {τ : ℝ} (hτ : τ ∈ Ioo a b) :
    iteratedDeriv j (fun u ↦ h (γ u)) τ = iterDiffOp f h j (γ τ) τ := by
  induction j generalizing τ with
  | zero =>
    simp [iteratedDeriv_zero]
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv j (fun u ↦ h (γ u)) =ᶠ[𝓝 τ]
        fun u ↦ iterDiffOp f h j (γ u) u := by
      filter_upwards [isOpen_Ioo.mem_nhds hτ] with u hu
      exact ih (Nat.le_of_succ_le hj) hu
    rw [hev.deriv_eq]
    have hf' : ContDiff ℝ (j + 1) (fun p : E × ℝ ↦ f p.1 p.2) :=
      hf.of_le (by exact_mod_cast hj)
    have hh' : ContDiff ℝ (j + 1) h := hh.of_le (by exact_mod_cast hj)
    exact (hasDerivAt_iterDiffOp_comp hf' hh' (hγ τ hτ)).deriv

/-- Trajectories with identical outputs on an open interval `(a, b)` have identical observability
maps `𝒪_k` throughout `(a, b)`. -/
theorem observabilityMap_eq_of_traj_output_eq {k : ℕ} {f : E → ℝ → E} {h : E → F}
    (hf : ContDiff ℝ k (fun p : E × ℝ ↦ f p.1 p.2))
    (hh : ContDiff ℝ k h) {γ₁ γ₂ : ℝ → E} {a b : ℝ}
    (hγ₁ : ∀ τ ∈ Ioo a b, HasDerivAt γ₁ (f (γ₁ τ) τ) τ)
    (hγ₂ : ∀ τ ∈ Ioo a b, HasDerivAt γ₂ (f (γ₂ τ) τ) τ)
    (heq : ∀ τ ∈ Ioo a b, h (γ₁ τ) = h (γ₂ τ)) :
    ∀ τ ∈ Ioo a b, observabilityMap f h k (γ₁ τ) τ = observabilityMap f h k (γ₂ τ) τ := by
  intro τ hτ
  ext j
  simp only [observabilityMap_apply]
  rw [← iteratedDeriv_comp_eq_iterDiffOp hf hh hγ₁ (Nat.lt_succ_iff.1 j.2) hτ,
    ← iteratedDeriv_comp_eq_iterDiffOp hf hh hγ₂ (Nat.lt_succ_iff.1 j.2) hτ]
  have hev : (fun u ↦ h (γ₁ u)) =ᶠ[𝓝 τ] fun u ↦ h (γ₂ u) := by
    filter_upwards [isOpen_Ioo.mem_nhds hτ] with u hu
    exact heq u hu
  exact hev.iteratedDeriv_eq j.1

/-- Equal output evolutions on `[a, t]` (`a < t`) imply equal observability maps `𝒪_k` at `t`. -/
theorem observabilityMap_eq_of_outputEvolution_eq_on_Icc
    {k : ℕ} {f : E → ℝ → E} {h : E → F} {X : E → ℝ → ℝ → E}
    {U : Set E} {J : Set ℝ} {a t : ℝ}
    (hf : ContDiff ℝ (k + 1) (fun p : E × ℝ ↦ f p.1 p.2))
    (hh : ContDiff ℝ (k + 1) h)
    (hX : IsFlowOn f X U J) (hIcc : Icc a t ⊆ J)
    {x_a x_b : E} (hx_a : x_a ∈ U) (hx_b : x_b ∈ U) (hat : a < t)
    (heq : ∀ s ∈ Icc a t, outputEvolution h X x_a t s = outputEvolution h X x_b t s) :
    observabilityMap f h k x_a t = observabilityMap f h k x_b t := by
  have ht : t ∈ J := hIcc ⟨hat.le, le_rfl⟩
  have hobs_cd := (observabilityMap_contDiff hf hh).continuous
  have hIoo : ∀ s ∈ Ioo a t,
      observabilityMap f h k (X x_a t s) s = observabilityMap f h k (X x_b t s) s :=
    observabilityMap_eq_of_traj_output_eq
      (hf.of_le (by exact_mod_cast Nat.le_succ k))
      (hh.of_le (by exact_mod_cast Nat.le_succ k))
      (fun τ hτ ↦ hX.hasDerivAt hx_a ht (hIcc ⟨hτ.1.le, hτ.2.le⟩))
      (fun τ hτ ↦ hX.hasDerivAt hx_b ht (hIcc ⟨hτ.1.le, hτ.2.le⟩))
      (fun τ hτ ↦ by simpa [outputEvolution_apply] using heq τ ⟨hτ.1.le, hτ.2.le⟩)
  have hc₁ : ContinuousAt (fun s ↦ observabilityMap f h k (X x_a t s) s) t :=
    hobs_cd.continuousAt.comp ((hX.hasDerivAt hx_a ht ht).continuousAt.prodMk continuousAt_id)
  have hc₂ : ContinuousAt (fun s ↦ observabilityMap f h k (X x_b t s) s) t :=
    hobs_cd.continuousAt.comp ((hX.hasDerivAt hx_b ht ht).continuousAt.prodMk continuousAt_id)
  have hne : (𝓝[Ioo a t] t).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hat.ne]
    exact ⟨hat.le, le_rfl⟩
  have ht1 : Tendsto (fun s ↦ observabilityMap f h k (X x_a t s) s)
      (𝓝[Ioo a t] t) (𝓝 (observabilityMap f h k (X x_a t t) t)) :=
    hc₁.tendsto.mono_left nhdsWithin_le_nhds
  have ht2 : Tendsto (fun s ↦ observabilityMap f h k (X x_b t s) s)
      (𝓝[Ioo a t] t) (𝓝 (observabilityMap f h k (X x_b t t) t)) :=
    hc₂.tendsto.mono_left nhdsWithin_le_nhds
  have hlim := tendsto_nhds_unique
    (ht1.congr' (eventually_nhdsWithin_of_forall hIoo)) ht2
  simpa [hX.init hx_a ht, hX.init hx_b ht] using hlim

/-- Schwarz commutation of `d/du` and spatial `fderiv` for `C²` maps `G` on `U ×ˢ J`. -/
private lemma hasDerivAt_fderiv_space_eq_fderiv_deriv_time
    {G : E → ℝ → F} {U : Set E} {J : Set ℝ} (hU : IsOpen U) (hJ : IsOpen J)
    (hG : ContDiffOn ℝ 2 (fun p : E × ℝ ↦ G p.1 p.2) (U ×ˢ J))
    {x : E} (hx : x ∈ U) (δx : E) {s : ℝ} (hs : s ∈ J) :
    HasDerivAt (fun u ↦ fderiv ℝ (fun y ↦ G y u) x δx)
      (fderiv ℝ (fun y ↦ deriv (fun u ↦ G y u) s) x δx) s := by
  let Φ : E × ℝ → F := fun p ↦ G p.1 p.2
  have hΦ_at : ContDiffAt ℝ 2 Φ (x, s) := hG.contDiffAt ((hU.prod hJ).mem_nhds ⟨hx, hs⟩)
  have hΦ_diff : ∀ p ∈ U ×ˢ J, DifferentiableAt ℝ Φ p := fun p hp ↦
    (hG.differentiableOn (by norm_num)).differentiableAt ((hU.prod hJ).mem_nhds hp)
  have hΦ_fd : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) (x, s)) (x, s) :=
    ((hΦ_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hspace : ∀ u ∈ J, fderiv ℝ (fun y ↦ G y u) x δx = fderiv ℝ Φ (x, u) (δx, (0 : ℝ)) :=
    fun u hu ↦ by
      have h : HasFDerivAt (fun y ↦ G y u)
          ((fderiv ℝ Φ (x, u)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x :=
        HasFDerivAt.comp (g := Φ) (f := fun y : E ↦ (y, u)) x (hΦ_diff (x, u) ⟨hx, hu⟩).hasFDerivAt
          ((hasFDerivAt_id x).prodMk (hasFDerivAt_const u x))
      rw [h.fderiv]
      rfl
  have htime : ∀ y ∈ U, deriv (fun u ↦ G y u) s = fderiv ℝ Φ (y, s) ((0 : E), (1 : ℝ)) :=
    fun y hy ↦ by
      have h := HasFDerivAt.comp_hasDerivAt (l := Φ) (f := fun u : ℝ ↦ (y, u)) s
        (hΦ_diff (y, s) ⟨hy, hs⟩).hasFDerivAt ((hasDerivAt_const s y).prodMk (hasDerivAt_id s))
      exact h.deriv
  have h1 : HasDerivAt (fun u ↦ fderiv ℝ Φ (x, u) (δx, (0 : ℝ)))
      (fderiv ℝ (fderiv ℝ Φ) (x, s) ((0 : E), (1 : ℝ)) (δx, (0 : ℝ))) s := by
    have ha := ((ContinuousLinearMap.apply ℝ F (δx, (0 : ℝ))).hasFDerivAt.comp (x, s)
      hΦ_fd).comp_hasDerivAt s ((hasDerivAt_const s x).prodMk (hasDerivAt_id s))
    simpa [Function.comp_def] using ha
  have h2 : fderiv ℝ (fun y ↦ deriv (fun u ↦ G y u) s) x δx =
      fderiv ℝ (fderiv ℝ Φ) (x, s) (δx, (0 : ℝ)) ((0 : E), (1 : ℝ)) := by
    have hev_y : (fun y ↦ deriv (fun u ↦ G y u) s) =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ Φ (y, s) ((0 : E), (1 : ℝ)) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact htime y hy
    rw [hev_y.fderiv_eq]
    have hb1 : HasFDerivAt (fun p : E × ℝ ↦ fderiv ℝ Φ p ((0 : E), (1 : ℝ)))
        ((ContinuousLinearMap.apply ℝ F ((0 : E), (1 : ℝ))).comp
          (fderiv ℝ (fderiv ℝ Φ) (x, s))) (x, s) :=
      (ContinuousLinearMap.apply ℝ F ((0 : E), (1 : ℝ))).hasFDerivAt.comp (x, s) hΦ_fd
    have hb : HasFDerivAt (fun y : E ↦ fderiv ℝ Φ (y, s) ((0 : E), (1 : ℝ)))
        (((ContinuousLinearMap.apply ℝ F ((0 : E), (1 : ℝ))).comp
          (fderiv ℝ (fderiv ℝ Φ) (x, s))).comp (ContinuousLinearMap.inl ℝ E ℝ)) x :=
      hb1.comp (f := fun y : E ↦ (y, s)) x
        ((hasFDerivAt_id x).prodMk (hasFDerivAt_const s x))
    rw [hb.fderiv]
    rfl
  have hsymm : fderiv ℝ (fderiv ℝ Φ) (x, s) ((0 : E), (1 : ℝ)) (δx, (0 : ℝ)) =
      fderiv ℝ (fderiv ℝ Φ) (x, s) (δx, (0 : ℝ)) ((0 : E), (1 : ℝ)) :=
    (hΦ_at.isSymmSndFDerivAt
      (by rw [minSmoothness_of_isRCLikeNormedField])).eq ((0 : E), (1 : ℝ)) (δx, (0 : ℝ))
  rw [h2, ← hsymm]
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hJ.mem_nhds hs] with u hu
  exact hspace u hu

end ObservabilityDefinitions

section VariationalObservability

/-- Vanishing of the variational output `Dh(X(x, t; s)) (∂X/∂x)(x, t; s) δx` on `[a, t]` (`a < t`)
along a local flow `IsFlowOn f X U J` forces `D(𝒪_k(·, t))(x) δx = 0`. -/
theorem fderiv_observabilityMap_eq_zero_of_variational_eq_zero
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {f : E → ℝ → E} {h : E → F} {X : E → ℝ → ℝ → E}
    {U : Set E} {J : Set ℝ}
    (hf : ContDiff ℝ (k + 1) (fun p : E × ℝ ↦ f p.1 p.2))
    (hh : ContDiff ℝ (k + 1) h)
    (hU : IsOpen U) (hJ : IsOpen J) (hJ_conv : Convex ℝ J) (hX : IsFlowOn f X U J)
    {x δx : E} (hx : x ∈ U) {a t : ℝ} (ha : a ∈ J) (ht : t ∈ J) (hat : a < t)
    (hvar : ∀ s ∈ Icc a t, fderiv ℝ h (X x t s) (fderiv ℝ (fun y ↦ X y t s) x δx) = 0) :
    fderiv ℝ (fun y ↦ observabilityMap f h k y t) x δx = 0 := by
  have hIcc : Icc a t ⊆ J := hJ_conv.ordConnected.out ha ht
  have hX_cd : ContDiffOn ℝ (k + 1) (fun p : E × ℝ × ℝ ↦ X p.1 p.2.1 p.2.2) (U ×ˢ J ×ˢ J) :=
    hX.contDiffOn hf hU hJ hJ_conv
  have hstep : ∀ j ≤ k, ∀ s ∈ Ioo a t,
      fderiv ℝ (fun y ↦ iterDiffOp f h j (X y t s) s) x δx = 0 := by
    intro j hj
    induction j with
    | zero =>
      intro s hs
      have hs_J : s ∈ J := hIcc ⟨hs.1.le, hs.2.le⟩
      have hX_at : ContDiffAt ℝ (k + 1) (fun p : E × ℝ × ℝ ↦ X p.1 p.2.1 p.2.2) (x, t, s) :=
        hX_cd.contDiffAt ((hU.prod (hJ.prod hJ)).mem_nhds ⟨hx, ht, hs_J⟩)
      have hXs : DifferentiableAt ℝ (fun y ↦ X y t s) x :=
        (hX_at.comp x (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const)).contDiffAt
          ).differentiableAt (by exact_mod_cast Nat.succ_ne_zero k)
      have hhs : DifferentiableAt ℝ h (X x t s) :=
        hh.differentiable (by exact_mod_cast Nat.succ_ne_zero k) (X x t s)
      have hc : HasFDerivAt (fun y ↦ h (X y t s))
          ((fderiv ℝ h (X x t s)).comp (fderiv ℝ (fun y ↦ X y t s) x)) x :=
        hhs.hasFDerivAt.comp x hXs.hasFDerivAt
      simpa [iterDiffOp_zero, hc.fderiv] using hvar s ⟨hs.1.le, hs.2.le⟩
    | succ j ih =>
      intro s hs
      have hs_J : s ∈ J := hIcc ⟨hs.1.le, hs.2.le⟩
      have hj2 : (2 : ℕ∞ω) ≤ (k + 1 - j : ℕ) := by exact_mod_cast (show 2 ≤ k + 1 - j by omega)
      have hG_cd : ContDiffOn ℝ 2
          (fun p : E × ℝ ↦ iterDiffOp f h j (X p.1 t p.2) p.2) (U ×ˢ J) := by
        have hid_cd := (iterDiffOp_contDiff (m := k + 1) (j := j)
          (by simpa [Nat.cast_add, Nat.cast_one] using hf)
          (by simpa [Nat.cast_add, Nat.cast_one] using hh) (by omega)).of_le hj2
        have hX2 : ContDiffOn ℝ 2 (fun p : E × ℝ ↦ X p.1 t p.2) (U ×ˢ J) :=
          (hX_cd.of_le (by exact_mod_cast (show 2 ≤ k + 1 by omega))).comp
            (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)).contDiffOn
            fun p hp ↦ ⟨hp.1, ht, hp.2⟩
        exact (hid_cd.contDiffOn (s := univ)).comp (hX2.prodMk contDiff_snd.contDiffOn)
          fun _ _ ↦ mem_univ _
      have hdt := hasDerivAt_fderiv_space_eq_fderiv_deriv_time
        (G := fun y u ↦ iterDiffOp f h j (X y t u) u) hU hJ hG_cd hx δx hs_J
      have hderiv_G : (fun y ↦ deriv (fun u ↦ iterDiffOp f h j (X y t u) u) s) =ᶠ[𝓝 x]
          fun y ↦ iterDiffOp f h (j + 1) (X y t s) s := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact (hasDerivAt_iterDiffOp_comp
          (hf.of_le (by exact_mod_cast (show j + 1 ≤ k + 1 by omega)))
          (hh.of_le (by exact_mod_cast (show j + 1 ≤ k + 1 by omega)))
          (hX.hasDerivAt hy ht hs_J)).deriv
      rw [hderiv_G.fderiv_eq] at hdt
      have hzero : HasDerivAt (fun u ↦ fderiv ℝ (fun y ↦ iterDiffOp f h j (X y t u) u) x δx) 0 s :=
        (hasDerivAt_const s (0 : F)).congr_of_eventuallyEq (by
          filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
          exact ih (Nat.le_of_succ_le hj) u hu)
      exact hdt.unique hzero
  have hobs_diff : DifferentiableAt ℝ (fun y ↦ observabilityMap f h k y t) x :=
    ((observabilityMap_contDiff hf hh).comp (contDiff_id.prodMk contDiff_const)).differentiable
      one_ne_zero x
  ext j
  have hproj : HasFDerivAt (fun y ↦ iterDiffOp f h j.1 y t)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) ↦ F) j).comp
        (fderiv ℝ (fun y ↦ observabilityMap f h k y t) x)) x := by
    have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) ↦ F) j).hasFDerivAt.comp
      x hobs_diff.hasFDerivAt
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
      simp [observabilityMap_apply])
  change (fderiv ℝ (fun y ↦ observabilityMap f h k y t) x δx) j = 0
  rw [show (fderiv ℝ (fun y ↦ observabilityMap f h k y t) x δx) j =
      fderiv ℝ (fun y ↦ iterDiffOp f h j.1 y t) x δx by rw [hproj.fderiv]; rfl]
  have hj1 : (1 : ℕ∞ω) ≤ (k + 1 - j.1 : ℕ) := by exact_mod_cast (show 1 ≤ k + 1 - j.1 by omega)
  have hGj_cd : ContDiffOn ℝ 1
      (fun p : E × ℝ ↦ iterDiffOp f h j.1 (X p.1 t p.2) p.2) (U ×ˢ J) := by
    have hid_cd := (iterDiffOp_contDiff (m := k + 1) (j := j.1)
      (by simpa [Nat.cast_add, Nat.cast_one] using hf)
      (by simpa [Nat.cast_add, Nat.cast_one] using hh) (by omega)).of_le hj1
    have hX1 : ContDiffOn ℝ 1 (fun p : E × ℝ ↦ X p.1 t p.2) (U ×ˢ J) :=
      (hX_cd.of_le (by exact_mod_cast (Nat.succ_pos k))).comp
        (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)).contDiffOn
        fun p hp ↦ ⟨hp.1, ht, hp.2⟩
    exact (hid_cd.contDiffOn (s := univ)).comp (hX1.prodMk contDiff_snd.contDiffOn)
      fun _ _ ↦ mem_univ _
  have hcont_prod : ContinuousOn
      (fun u ↦ fderiv ℝ (fun p : E × ℝ ↦ iterDiffOp f h j.1 (X p.1 t p.2) p.2) (x, u)
        (δx, (0 : ℝ))) J :=
    ((hGj_cd.continuousOn_fderiv_of_isOpen (hU.prod hJ) le_rfl).comp
      (continuous_const.prodMk continuous_id).continuousOn fun u hu ↦ ⟨hx, hu⟩).clm_apply
      continuousOn_const
  have heq : (fun u ↦ fderiv ℝ (fun y ↦ iterDiffOp f h j.1 (X y t u) u) x δx) =ᶠ[𝓝 t]
      fun u ↦ fderiv ℝ (fun p : E × ℝ ↦ iterDiffOp f h j.1 (X p.1 t p.2) p.2) (x, u)
        (δx, (0 : ℝ)) := by
    filter_upwards [hJ.mem_nhds ht] with u hu
    have hAt : DifferentiableAt ℝ (fun p : E × ℝ ↦ iterDiffOp f h j.1 (X p.1 t p.2) p.2)
        (x, u) :=
      (hGj_cd.contDiffAt ((hU.prod hJ).mem_nhds ⟨hx, hu⟩)).differentiableAt one_ne_zero
    have h1 : HasFDerivAt (fun y : E ↦ iterDiffOp f h j.1 (X y t u) u)
        ((fderiv ℝ (fun p : E × ℝ ↦ iterDiffOp f h j.1 (X p.1 t p.2) p.2) (x, u)).comp
          (ContinuousLinearMap.inl ℝ E ℝ)) x :=
      HasFDerivAt.comp (g := fun p : E × ℝ ↦ iterDiffOp f h j.1 (X p.1 t p.2) p.2)
        (f := fun y : E ↦ (y, u)) x hAt.hasFDerivAt
        ((hasFDerivAt_id x).prodMk (hasFDerivAt_const u x))
    rw [h1.fderiv]
    rfl
  have hcontAt : ContinuousAt (fun u ↦ fderiv ℝ (fun y ↦ iterDiffOp f h j.1 (X y t u) u) x δx) t :=
    (hcont_prod.continuousAt (hJ.mem_nhds ht)).congr heq.symm
  have hne : (𝓝[Ioo a t] t).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hat.ne]
    exact ⟨hat.le, le_rfl⟩
  have hlim : fderiv ℝ (fun y ↦ iterDiffOp f h j.1 (X y t t) t) x δx = 0 :=
    tendsto_nhds_unique
      ((hcontAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (eventually_nhdsWithin_of_forall (hstep j.1 (Nat.lt_succ_iff.1 j.2))))
      tendsto_const_nhds
  have hev_init : (fun y ↦ iterDiffOp f h j.1 (X y t t) t) =ᶠ[𝓝 x]
      fun y ↦ iterDiffOp f h j.1 y t := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [hX.init hy ht]
  simpa [hev_init.fderiv_eq] using hlim

end VariationalObservability

/-! ### Part 3: Feasible Parameter Set, Cost Functional, and Abstract Proposition 3 Engine -/

section CostAndIdentifiability

/-- Feasible parameter set `Ω_τ = {θ | θ + ζ(τ) ∈ φ(𝒳, τ)}` at time `τ` (Section 4.1). -/
def feasibleParamSet {E Z : Type*} [Add Z] (φ : E → ℝ → Z) (𝒳 : Set E) (ζ : ℝ → Z)
    (τ : ℝ) : Set Z :=
  {θ : Z | θ + ζ τ ∈ (fun x ↦ φ x τ) '' 𝒳}

theorem feasibleParamSet_def {E Z : Type*} [Add Z] (φ : E → ℝ → Z) (𝒳 : Set E) (ζ : ℝ → Z)
    (τ : ℝ) :
    feasibleParamSet φ 𝒳 ζ τ = {θ : Z | θ + ζ τ ∈ (fun x ↦ φ x τ) '' 𝒳} := by rfl

@[simp]
theorem mem_feasibleParamSet_iff {E Z : Type*} [Add Z] {φ : E → ℝ → Z} {𝒳 : Set E} {ζ : ℝ → Z}
    {τ : ℝ} {θ : Z} :
    θ ∈ feasibleParamSet φ 𝒳 ζ τ ↔ θ + ζ τ ∈ (fun x ↦ φ x τ) '' 𝒳 := by rfl

/-- Intersection `Θ(t) = ⋂_{τ ∈ [t_c, t]} Ω_τ` of feasible parameter sets (Eq. (16)). -/
def feasibleParamInter {E Z : Type*} [Add Z] (φ : E → ℝ → Z) (𝒳 : Set E) (ζ : ℝ → Z)
    (t_c t : ℝ) : Set Z :=
  ⋂ τ ∈ Icc t_c t, feasibleParamSet φ 𝒳 ζ τ

theorem feasibleParamInter_def {E Z : Type*} [Add Z] (φ : E → ℝ → Z) (𝒳 : Set E) (ζ : ℝ → Z)
    (t_c t : ℝ) :
    feasibleParamInter φ 𝒳 ζ t_c t = ⋂ τ ∈ Icc t_c t, feasibleParamSet φ 𝒳 ζ τ := by rfl

@[simp]
theorem mem_feasibleParamInter_iff {E Z : Type*} [Add Z] {φ : E → ℝ → Z} {𝒳 : Set E} {ζ : ℝ → Z}
    {t_c t : ℝ} {θ : Z} :
    θ ∈ feasibleParamInter φ 𝒳 ζ t_c t ↔
      ∀ τ ∈ Icc t_c t, θ + ζ τ ∈ (fun x ↦ φ x τ) '' 𝒳 := by
  simp [feasibleParamInter]

/-- Least-squares PEBO parameter-identification cost `J(θ̂) = ∫_{t_c}^t ‖y(τ) - h(φL(sig(τ) + θ̂,
τ))‖² dτ` (Eq. (17)). -/
noncomputable def peboCost {E F Z : Type*} [NormedAddCommGroup F] [Add Z]
    (h : E → F) (φL : Z → ℝ → E) (y : ℝ → F) (sig : ℝ → Z) (t_c t : ℝ) (θ_hat : Z) : ℝ :=
  ∫ τ in t_c..t, ‖y τ - h (φL (sig τ + θ_hat) τ)‖ ^ 2

theorem peboCost_def {E F Z : Type*} [NormedAddCommGroup F] [Add Z]
    (h : E → F) (φL : Z → ℝ → E) (y : ℝ → F) (sig : ℝ → Z) (t_c t : ℝ) :
    peboCost h φL y sig t_c t =
      fun θ_hat ↦ ∫ τ in t_c..t, ‖y τ - h (φL (sig τ + θ_hat) τ)‖ ^ 2 := by rfl

@[simp]
theorem peboCost_apply {E F Z : Type*} [NormedAddCommGroup F] [Add Z]
    (h : E → F) (φL : Z → ℝ → E) (y : ℝ → F) (sig : ℝ → Z) (t_c t : ℝ) (θ_hat : Z) :
    peboCost h φL y sig t_c t θ_hat =
      ∫ τ in t_c..t, ‖y τ - h (φL (sig τ + θ_hat) τ)‖ ^ 2 := by rfl

/-- Along any forward trajectory in `𝒳` from `t₀ ≥ 0`, the invariant foliation parameter
`θ = φ(x(t₀), t₀) - ζ(t₀)` belongs to `feasibleParamInter φ 𝒳 ζ t_c t` whenever `t₀ ≤ t_c`. -/
theorem mem_feasibleParamInter_of_invariant_foliation_from {E F Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : E → ℝ → E} {h : E → F} {β : F → ℝ → Z} {φ : E → ℝ → Z} {𝒳 : Set E}
    (hφ : SolvesPeboPDE f h β φ 𝒳) {x : ℝ → E} {ζ : ℝ → Z} {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀)
    (hx_mem : ∀ τ ≥ t₀, x τ ∈ 𝒳)
    (hx_deriv : ∀ τ ≥ t₀, HasDerivAt x (f (x τ) τ) τ)
    (hζ : IsDynamicExtensionFrom β (fun τ ↦ h (x τ)) ζ t₀)
    {t_c t : ℝ} (ht₀_tc : t₀ ≤ t_c) :
    φ (x t₀) t₀ - ζ t₀ ∈ feasibleParamInter φ 𝒳 ζ t_c t := by
  rw [mem_feasibleParamInter_iff]
  intro τ hτ
  have hτ0 : t₀ ≤ τ := le_trans ht₀_tc hτ.1
  refine ⟨x τ, hx_mem τ hτ0, ?_⟩
  dsimp only
  rw [invariant_foliation_from hφ ht₀ hx_mem hx_deriv hζ τ hτ0, add_comm]

/-- Along any forward trajectory in `𝒳`, the invariant foliation parameter `θ = φ(x(0), 0) - ζ(0)`
belongs to `feasibleParamInter φ 𝒳 ζ t_c t` whenever `0 ≤ t_c`. -/
theorem mem_feasibleParamInter_of_invariant_foliation {E F Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : E → ℝ → E} {h : E → F} {β : F → ℝ → Z} {φ : E → ℝ → Z} {𝒳 : Set E}
    (hφ : SolvesPeboPDE f h β φ 𝒳) {x : ℝ → E} {ζ : ℝ → Z}
    (hx_mem : ∀ τ ≥ (0 : ℝ), x τ ∈ 𝒳)
    (hx_deriv : ∀ τ ≥ (0 : ℝ), HasDerivAt x (f (x τ) τ) τ)
    (hζ : IsDynamicExtension β (fun τ ↦ h (x τ)) ζ)
    {t_c t : ℝ} (ht_c : 0 ≤ t_c) :
    φ (x 0) 0 - ζ 0 ∈ feasibleParamInter φ 𝒳 ζ t_c t :=
  mem_feasibleParamInter_of_invariant_foliation_from hφ le_rfl hx_mem hx_deriv
    (isDynamicExtensionFrom_zero_iff.2 hζ) ht_c

/-- Continuity of a compact-valued curve `x_hat` solving `φ(x_hat(τ), τ) = ζ(τ) + θ_hat` when
`φ(·, τ)` is injective on the compact set `closure 𝒳`. -/
theorem continuousOn_leftInv_curve_of_injOn {E Z : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup Z]
    {𝒳 : Set E} (hK : IsCompact (closure 𝒳))
    {φ : E → ℝ → Z} (hφ : Continuous (fun p : E × ℝ ↦ φ p.1 p.2))
    {ζ : ℝ → Z} {a b : ℝ} (hζ : ContinuousOn ζ (Icc a b))
    {θ_hat : Z} {x_hat : ℝ → E}
    (hx : ∀ τ ∈ Icc a b, x_hat τ ∈ closure 𝒳 ∧ φ (x_hat τ) τ = ζ τ + θ_hat)
    (hinj : ∀ τ ∈ Icc a b, Set.InjOn (fun y ↦ φ y τ) (closure 𝒳)) :
    ContinuousOn x_hat (Icc a b) := by
  intro τ₀ hτ₀
  by_contra hnt
  rw [ContinuousWithinAt, tendsto_nhds] at hnt
  push Not at hnt
  obtain ⟨U, hU_open, hU_mem, hfreq⟩ := hnt
  set l : Filter ℝ := 𝓝[Icc a b] τ₀ ⊓ 𝓟 (x_hat ⁻¹' Uᶜ)
  have hl_ne : l.NeBot := Filter.inf_principal_neBot_iff.2 fun s hs ↦ by
    by_contra h
    exact hfreq (Filter.mem_of_superset hs fun τ hτ ↦
      Classical.byContradiction fun hU ↦ h ⟨τ, hτ, hU⟩)
  have hle_K : Filter.map x_hat l ≤ 𝓟 (closure 𝒳) := by
    rw [Filter.map_le_iff_le_comap, Filter.comap_principal]
    calc l ≤ 𝓝[Icc a b] τ₀ := inf_le_left
      _ ≤ 𝓟 (Icc a b) := inf_le_right
      _ ≤ 𝓟 (x_hat ⁻¹' closure 𝒳) := Filter.principal_mono.2 fun τ hτ ↦ (hx τ hτ).1
  obtain ⟨y, hyK, hy_cl⟩ := hK (f := Filter.map x_hat l) hle_K
  have hy_ne : y ≠ x_hat τ₀ := by
    have hmap_Uc : Filter.map x_hat l ≤ 𝓟 Uᶜ := by
      rw [Filter.map_le_iff_le_comap, Filter.comap_principal]
      exact inf_le_right
    have hyUc : y ∈ Uᶜ := by
      rw [← hU_open.isClosed_compl.closure_eq, mem_closure_iff_clusterPt]
      exact hy_cl.mono hmap_Uc
    intro heq
    exact hyUc (heq ▸ hU_mem)
  set l' : Filter ℝ := Filter.comap x_hat (𝓝 y) ⊓ l
  have hl'_ne : l'.NeBot := by
    rw [← Filter.map_neBot_iff x_hat, Filter.push_pull']
    exact hy_cl
  have hx_tend : Tendsto x_hat l' (𝓝 y) := Filter.tendsto_comap.mono_left inf_le_left
  have ht_tend : Tendsto id l' (𝓝 τ₀) :=
    (nhdsWithin_le_nhds : 𝓝[Icc a b] τ₀ ≤ 𝓝 τ₀).trans_eq rfl |> fun hle ↦
      (Filter.tendsto_id.mono_left hle).mono_left (inf_le_right.trans inf_le_left)
  have hφ_tend1 : Tendsto (fun τ ↦ φ (x_hat τ) τ) l' (𝓝 (φ y τ₀)) :=
    (hφ.continuousAt (x := (y, τ₀))).tendsto.comp (hx_tend.prodMk_nhds ht_tend)
  have hφ_tend2 : Tendsto (fun τ ↦ φ (x_hat τ) τ) l' (𝓝 (φ (x_hat τ₀) τ₀)) := by
    have hζ_tend : Tendsto (fun τ ↦ ζ τ + θ_hat) (𝓝[Icc a b] τ₀) (𝓝 (ζ τ₀ + θ_hat)) :=
      (hζ τ₀ hτ₀).add tendsto_const_nhds
    rw [(hx τ₀ hτ₀).2]
    refine (hζ_tend.mono_left (inf_le_right.trans inf_le_left)).congr' ?_
    have hev_Icc : ∀ᶠ τ in l', τ ∈ Icc a b :=
      Filter.mem_of_superset (Filter.mem_inf_of_right (Filter.mem_inf_of_left self_mem_nhdsWithin))
        fun _ h ↦ h
    filter_upwards [hev_Icc] with τ hτ
    exact (hx τ hτ).2.symm
  exact hy_ne (hinj τ₀ hτ₀ hyK (hx τ₀ hτ₀).1 (tendsto_nhds_unique hφ_tend1 hφ_tend2))

/-- For an injective continuous linear map `L : E →L[ℝ] Z` between finite-dimensional real inner
product spaces, `L† ∘L L` is invertible. -/
private lemma isInvertible_adjoint_comp_of_injective {E Z : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    {L : E →L[ℝ] Z} (hL : Function.Injective L) :
    have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    have : CompleteSpace Z := FiniteDimensional.completeSpace ℝ Z
    (L.adjoint.comp L).IsInvertible := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : CompleteSpace Z := FiniteDimensional.completeSpace ℝ Z
  have hinj : Function.Injective (L.adjoint.comp L) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    have h0 : inner ℝ (L.adjoint (L v)) v = 0 := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun w ↦ inner ℝ w v) hv
    rw [ContinuousLinearMap.adjoint_inner_left] at h0
    exact hL ((inner_self_eq_zero.1 h0).trans (map_zero L).symm)
  have hbij : Function.Bijective (L.adjoint.comp L).toLinearMap :=
    ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  let e : E ≃L[ℝ] E := (LinearEquiv.ofBijective _ hbij).toContinuousLinearEquiv
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := (e.symm : E →L[ℝ] E)) ?_ ?_
  · ext v; exact e.apply_symm_apply v
  · ext v; exact e.symm_apply_apply v

/-- Localized smooth lift along a continuous curve `x_hat` valued in an open set `U` when `φ` is
`C¹` on `U ×ˢ J` and `Dφ(·, τ)(x_hat(τ))` is injective on `[a, b] ⊆ J`. -/
private lemma contDiffAt_leftInv_curve_of_contOn_open {E Z : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    {U : Set E} {J : Set ℝ} (hU_open : IsOpen U) (hJ_open : IsOpen J)
    {φ : E → ℝ → Z} (hφ : ContDiffOn ℝ 1 (fun p : E × ℝ ↦ φ p.1 p.2) (U ×ˢ J))
    {ζ : ℝ → Z} {a b : ℝ} (hIcc_J : Icc a b ⊆ J)
    (hζ_cd : ∀ τ ∈ Ioo a b, ContDiffAt ℝ 1 ζ τ)
    {θ_hat : Z} {x_hat : ℝ → E}
    (hx : ∀ τ ∈ Icc a b, x_hat τ ∈ U ∧ φ (x_hat τ) τ = ζ τ + θ_hat)
    (hcont : ContinuousOn x_hat (Icc a b))
    (himm : ∀ τ ∈ Icc a b, Function.Injective (fderiv ℝ (fun y ↦ φ y τ) (x_hat τ))) :
    ∀ τ₀ ∈ Ioo a b, ContDiffAt ℝ 1 x_hat τ₀ := by
  intro τ₀ hτ₀
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : CompleteSpace Z := FiniteDimensional.completeSpace ℝ Z
  have hτ₀_Icc : τ₀ ∈ Icc a b := ⟨hτ₀.1.le, hτ₀.2.le⟩
  let x₀ : E := x_hat τ₀
  have hφ_at : ContDiffAt ℝ 1 (fun p : E × ℝ ↦ φ p.1 p.2) (x₀, τ₀) :=
    hφ.contDiffAt ((hU_open.prod hJ_open).mem_nhds ⟨(hx τ₀ hτ₀_Icc).1, hIcc_J hτ₀_Icc⟩)
  let L : E →L[ℝ] Z := fderiv ℝ (fun y ↦ φ y τ₀) x₀
  have hL_inj : Function.Injective L := himm τ₀ hτ₀_Icc
  let G : ℝ × E → E := fun p ↦ L.adjoint (φ p.2 p.1 - ζ p.1 - θ_hat)
  have hG_cd : ContDiffAt ℝ 1 G (τ₀, x₀) := by
    have h1 : ContDiffAt ℝ 1 (fun p : ℝ × E ↦ φ p.2 p.1) (τ₀, x₀) :=
      hφ_at.comp (τ₀, x₀) (contDiff_snd.prodMk contDiff_fst).contDiffAt
    have h2 : ContDiffAt ℝ 1 (fun p : ℝ × E ↦ ζ p.1) (τ₀, x₀) :=
      (hζ_cd τ₀ hτ₀).comp (τ₀, x₀) contDiffAt_fst
    exact L.adjoint.contDiff.contDiffAt.comp (τ₀, x₀) ((h1.sub h2).sub contDiffAt_const)
  have hG_inr : fderiv ℝ G (τ₀, x₀) ∘L ContinuousLinearMap.inr ℝ ℝ E = L.adjoint.comp L := by
    have hcomp := HasFDerivAt.comp (g := G) (f := fun y : E ↦ (τ₀, y)) x₀
      (hG_cd.differentiableAt one_ne_zero).hasFDerivAt
      ((hasFDerivAt_const τ₀ x₀).prodMk (hasFDerivAt_id x₀))
    have hφ_slice : HasFDerivAt (fun y : E ↦ φ y τ₀) L x₀ := by
      have hc : ContDiffAt ℝ 1 (fun y : E ↦ φ y τ₀) x₀ :=
        hφ_at.comp x₀ (contDiff_id.prodMk contDiff_const).contDiffAt
      exact (hc.differentiableAt one_ne_zero).hasFDerivAt
    have hG_slice : HasFDerivAt (fun y : E ↦ G (τ₀, y)) (L.adjoint.comp L) x₀ := by
      have hs : HasFDerivAt (fun y : E ↦ φ y τ₀ - ζ τ₀ - θ_hat) L x₀ :=
        (hφ_slice.sub_const (ζ τ₀)).sub_const θ_hat
      exact L.adjoint.hasFDerivAt.comp x₀ hs
    exact hcomp.unique hG_slice
  have hinv : (fderiv ℝ G (τ₀, x₀) ∘L ContinuousLinearMap.inr ℝ ℝ E).IsInvertible := by
    rw [hG_inr]
    exact isInvertible_adjoint_comp_of_injective hL_inj
  let g : ℝ → E := hG_cd.implicitFunction one_ne_zero hinv
  have hg_cd : ContDiffAt ℝ 1 g τ₀ := hG_cd.contDiffAt_implicitFunction one_ne_zero hinv
  have hg_iff : ∀ᶠ v : ℝ × E in 𝓝 (τ₀, x₀), G v = G (τ₀, x₀) ↔ g v.1 = v.2 :=
    hG_cd.eventually_apply_eq_iff_implicitFunction one_ne_zero hinv
  have hG0 : G (τ₀, x₀) = 0 := by simp [G, x₀, (hx τ₀ hτ₀_Icc).2]
  have hx_contAt : ContinuousAt x_hat τ₀ :=
    hcont.continuousAt (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hτ₀) Ioo_subset_Icc_self)
  have hev_pair : ∀ᶠ τ in 𝓝 τ₀, G (τ, x_hat τ) = G (τ₀, x₀) ↔ g τ = x_hat τ :=
    (continuousAt_id.prodMk hx_contAt).eventually hg_iff
  have hev_eq : x_hat =ᶠ[𝓝 τ₀] g := by
    filter_upwards [hev_pair, isOpen_Ioo.mem_nhds hτ₀] with τ hiff hτ
    have hGτ : G (τ, x_hat τ) = G (τ₀, x₀) := by
      rw [hG0]; simp [G, (hx τ ⟨hτ.1.le, hτ.2.le⟩).2]
    exact (hiff.1 hGτ).symm
  exact hg_cd.congr_of_eventuallyEq hev_eq

/-- Smooth lift lemma: if `φ(·, τ)` is an injective immersion on the compact set `closure 𝒳` for
all `τ ∈ [a, b]` and `φ(x_hat(τ), τ) = ζ(τ) + θ_hat`, then `x_hat` is continuous on `[a, b]` and
`C¹` at every interior point `τ₀ ∈ (a, b)`. -/
theorem contDiffAt_leftInv_curve_of_injectiveImmersion {E Z : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    {𝒳 : Set E} (hK : IsCompact (closure 𝒳))
    {φ : E → ℝ → Z} (hφ : ContDiff ℝ 1 (fun p : E × ℝ ↦ φ p.1 p.2))
    {ζ : ℝ → Z} {a b : ℝ} (hζ_cont : ContinuousOn ζ (Icc a b))
    (hζ_cd : ∀ τ ∈ Ioo a b, ContDiffAt ℝ 1 ζ τ)
    {θ_hat : Z} {x_hat : ℝ → E}
    (hx : ∀ τ ∈ Icc a b, x_hat τ ∈ closure 𝒳 ∧ φ (x_hat τ) τ = ζ τ + θ_hat)
    (himm : ∀ τ ∈ Icc a b, IsCompactInjectiveImmersion (closure 𝒳) (fun y ↦ φ y τ)) :
    ContinuousOn x_hat (Icc a b) ∧ ∀ τ₀ ∈ Ioo a b, ContDiffAt ℝ 1 x_hat τ₀ := by
  have hcont : ContinuousOn x_hat (Icc a b) :=
    continuousOn_leftInv_curve_of_injOn hK hφ.continuous hζ_cont hx
      (fun τ hτ ↦ (isCompactInjectiveImmersion_iff.1 (himm τ hτ)).1)
  refine ⟨hcont, contDiffAt_leftInv_curve_of_contOn_open isOpen_univ isOpen_univ hφ.contDiffOn
    (subset_univ _) hζ_cd (fun τ hτ ↦ ⟨mem_univ _, (hx τ hτ).2⟩) hcont
    (fun τ hτ ↦ (isCompactInjectiveImmersion_iff.1 (himm τ hτ)).2 (x_hat τ) (hx τ hτ).1)⟩

/-- Pointwise feasibility characterization for `φL (ζ τ + θ_hat) τ` from `IsLeftInverseOn`. -/
private lemma leftInv_curve_mem_and_eq {E Z : Type*} [AddCommMonoid Z]
    {φ : E → ℝ → Z} {φL : Z → ℝ → E} {𝒳 : Set E} {ζ : ℝ → Z} {a b : ℝ} {θ_hat : Z}
    (hφL : IsLeftInverseOn φ φL 𝒳 (Icc a b))
    (hθ_hat : θ_hat ∈ feasibleParamInter φ 𝒳 ζ a b) :
    ∀ τ ∈ Icc a b, φL (ζ τ + θ_hat) τ ∈ 𝒳 ∧ φ (φL (ζ τ + θ_hat) τ) τ = ζ τ + θ_hat := by
  intro τ hτ
  obtain ⟨y, hy𝒳, hyφ⟩ := (mem_feasibleParamInter_iff.1 hθ_hat) τ hτ
  dsimp only at hyφ
  have huy : φL (ζ τ + θ_hat) τ = y := by
    rw [add_comm (ζ τ) θ_hat, ← hyφ]
    exact (isLeftInverseOn_iff.1 hφL) τ hτ y hy𝒳
  rw [huy]
  exact ⟨hy𝒳, by rw [hyφ, add_comm]⟩

/-- Exhaustion of `[a, b]` by compact sets `A m` on which `τ ↦ φL (ζ τ + θ_hat) τ` is continuous,
when `𝒳` is bounded open with nonempty complement and `φ` is continuous on `𝒳 ×ˢ J`. -/
private lemma open_exhaustion_leftInv_curve {E Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup Z]
    {𝒳 : Set E} {J : Set ℝ} (h𝒳_open : IsOpen 𝒳) (h𝒳_bdd : Bornology.IsBounded 𝒳)
    (h𝒳c : 𝒳ᶜ.Nonempty)
    {φ : E → ℝ → Z} {φL : Z → ℝ → E} {ζ : ℝ → Z} {a b : ℝ} (hIcc_J : Icc a b ⊆ J)
    (hφ_cont : ContinuousOn (fun p : E × ℝ ↦ φ p.1 p.2) (𝒳 ×ˢ J))
    (hζ_cont : ContinuousOn ζ (Icc a b))
    (hφL : IsLeftInverseOn φ φL 𝒳 (Icc a b))
    {θ_hat : Z} (hθ_hat : θ_hat ∈ feasibleParamInter φ 𝒳 ζ a b) :
    ∃ A : ℕ → Set ℝ,
      (∀ m, IsCompact (A m)) ∧
      (∀ m, ContinuousOn (fun τ ↦ φL (ζ τ + θ_hat) τ) (A m)) ∧
      Icc a b = ⋃ m : ℕ, A m := by
  let u : ℝ → E := fun τ ↦ φL (ζ τ + θ_hat) τ
  have hu_prop := leftInv_curve_mem_and_eq hφL hθ_hat
  let K : ℕ → Set E := fun m ↦
    closure 𝒳 ∩ {y : E | (1 : ℝ) / ((m : ℝ) + 1) ≤ Metric.infDist y 𝒳ᶜ}
  have hK_cpt : ∀ m : ℕ, IsCompact (K m) := fun m ↦
    h𝒳_bdd.isCompact_closure.inter_right (isClosed_Ici.preimage (Metric.continuous_infDist_pt 𝒳ᶜ))
  have hK_sub : ∀ m : ℕ, K m ⊆ 𝒳 := fun m y hy ↦ by
    have hnot : y ∉ closure 𝒳ᶜ :=
      (Metric.infDist_pos_iff_notMem_closure h𝒳c).2 (lt_of_lt_of_le (by positivity) hy.2)
    rw [h𝒳_open.isClosed_compl.closure_eq] at hnot
    exact notMem_compl_iff.1 hnot
  have hX_eq_iUnion : 𝒳 = ⋃ m : ℕ, K m := by
    ext y
    refine ⟨fun hy ↦ ?_, fun hy ↦ let ⟨m, hm⟩ := mem_iUnion.1 hy; hK_sub m hm⟩
    have hnot : y ∉ closure 𝒳ᶜ := by
      rw [h𝒳_open.isClosed_compl.closure_eq]; exact notMem_compl_iff.2 hy
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt ((Metric.infDist_pos_iff_notMem_closure h𝒳c).1 hnot)
    exact mem_iUnion.2 ⟨m, subset_closure hy, hm.le⟩
  let A : ℕ → Set ℝ := fun m ↦ {τ ∈ Icc a b | u τ ∈ K m}
  let G : ℕ → Set (ℝ × E) := fun m ↦ {q ∈ Icc a b ×ˢ K m | φ q.2 q.1 = ζ q.1 + θ_hat}
  have hG_cpt : ∀ m : ℕ, IsCompact (G m) := fun m ↦ by
    have hprod_cpt : IsCompact (Icc a b ×ˢ K m) := isCompact_Icc.prod (hK_cpt m)
    have hφ_sub : ContinuousOn (fun q : ℝ × E ↦ φ q.2 q.1) (Icc a b ×ˢ K m) :=
      hφ_cont.comp (continuous_snd.prodMk continuous_fst).continuousOn
        (fun _ hq ↦ ⟨hK_sub m hq.2, hIcc_J hq.1⟩)
    have hζ_sub1 : ContinuousOn (fun q : ℝ × E ↦ ζ q.1) (Icc a b ×ˢ K m) :=
      hζ_cont.comp continuous_fst.continuousOn (fun _ hq ↦ hq.1)
    have hζ_sub : ContinuousOn (fun q : ℝ × E ↦ ζ q.1 + θ_hat) (Icc a b ×ˢ K m) :=
      hζ_sub1.add continuousOn_const
    have hcont_diff : ContinuousOn (fun q : ℝ × E ↦ φ q.2 q.1 - (ζ q.1 + θ_hat))
        (Icc a b ×ˢ K m) := hφ_sub.sub hζ_sub
    have hG_eq : G m = (Icc a b ×ˢ K m) ∩
        (fun q : ℝ × E ↦ φ q.2 q.1 - (ζ q.1 + θ_hat)) ⁻¹' {0} := by
      ext ⟨τ, y⟩; simp [G, sub_eq_zero]
    exact hprod_cpt.of_isClosed_subset
      (hG_eq ▸ hcont_diff.preimage_isClosed_of_isClosed hprod_cpt.isClosed isClosed_singleton)
      (fun _ hq ↦ hq.1)
  have hG_u : ∀ m : ℕ, ∀ q ∈ G m, q.2 = u q.1 := fun m q hq ↦ by
    have hinv := (isLeftInverseOn_iff.1 hφL) q.1 hq.1.1 q.2 (hK_sub m hq.1.2)
    dsimp only [u]; rw [← hq.2]; exact hinv.symm
  have hA_eq : ∀ m : ℕ, A m = Prod.fst '' G m := fun m ↦ by
    ext τ
    exact ⟨fun hτ ↦ ⟨(τ, u τ), ⟨⟨hτ.1, hτ.2⟩, (hu_prop τ hτ.1).2⟩, rfl⟩,
      fun ⟨q, hq, hEq⟩ ↦ hEq ▸ ⟨hq.1.1, (hG_u m q hq) ▸ hq.1.2⟩⟩
  have hA_cpt : ∀ m : ℕ, IsCompact (A m) := fun m ↦ hA_eq m ▸ (hG_cpt m).image continuous_fst
  have hu_cont : ∀ m : ℕ, ContinuousOn u (A m) := fun m ↦ by
    have : CompactSpace (G m) := isCompact_iff_compactSpace.1 (hG_cpt m)
    let e : G m ≃ A m :=
      { toFun := fun q ↦ ⟨q.1.1, hA_eq m ▸ ⟨q.1, q.2, rfl⟩⟩
        invFun := fun τ ↦ ⟨(τ.1, u τ.1), ⟨⟨τ.2.1, τ.2.2⟩, (hu_prop τ.1 τ.2.1).2⟩⟩
        left_inv := fun q ↦ Subtype.ext (Prod.ext rfl (hG_u m q.1 q.2).symm)
        right_inv := fun _ ↦ rfl }
    have he_cont : Continuous e := (continuous_fst.comp continuous_subtype_val).subtype_mk _
    exact continuousOn_iff_continuous_domRestrict.2
      ((continuous_snd.comp continuous_subtype_val).comp
        he_cont.continuous_symm_of_equiv_compact_to_t2)
  have hIcc_eq : Icc a b = ⋃ m : ℕ, A m := by
    ext τ
    refine ⟨fun hτ ↦ ?_, fun hτ ↦ let ⟨_, hm⟩ := mem_iUnion.1 hτ; hm.1⟩
    obtain ⟨m, hm⟩ := mem_iUnion.1 (hX_eq_iUnion ▸ (hu_prop τ hτ).1)
    exact mem_iUnion.2 ⟨m, hτ, hm⟩
  exact ⟨A, hA_cpt, hu_cont, hIcc_eq⟩

/-- Baire subinterval continuity for the left-inverse curve `τ ↦ φL (ζ τ + θ_hat) τ` on a
nonempty open subinterval `(a', b') ⊆ (a, b)` when `𝒳` is bounded open and `φ` is continuous on
`𝒳 ×ˢ J`. -/
private lemma exists_subinterval_continuousOn_leftInv_curve_of_open {E Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup Z]
    {𝒳 : Set E} {J : Set ℝ} (h𝒳_open : IsOpen 𝒳) (h𝒳_bdd : Bornology.IsBounded 𝒳)
    {φ : E → ℝ → Z} {φL : Z → ℝ → E} {ζ : ℝ → Z} {a b : ℝ} (hab : a < b) (hIcc_J : Icc a b ⊆ J)
    (hφ_cont : ContinuousOn (fun p : E × ℝ ↦ φ p.1 p.2) (𝒳 ×ˢ J))
    (hζ_cont : ContinuousOn ζ (Icc a b))
    (hφL : IsLeftInverseOn φ φL 𝒳 (Icc a b))
    {θ_hat : Z} (hθ_hat : θ_hat ∈ feasibleParamInter φ 𝒳 ζ a b) :
    ∃ a' b' : ℝ,
      a < a' ∧ a' < b' ∧ b' < b ∧ ContinuousOn (fun τ ↦ φL (ζ τ + θ_hat) τ) (Icc a' b') := by
  by_cases h𝒳c : 𝒳ᶜ.Nonempty
  · obtain ⟨A, hA_cpt, hu_cont, hIcc_eq⟩ := open_exhaustion_leftInv_curve h𝒳_open h𝒳_bdd h𝒳c
      hIcc_J hφ_cont hζ_cont hφL hθ_hat
    let B : ℕ → Set ℝ := fun n ↦
      match n with
      | 0 => (Ioo a b)ᶜ
      | m + 1 => A m
    have hB_closed : ∀ n : ℕ, IsClosed (B n) := fun n ↦ by
      cases n with
      | zero => exact isOpen_Ioo.isClosed_compl
      | succ m => exact (hA_cpt m).isClosed
    have hB_univ : ⋃ n : ℕ, B n = Set.univ := by
      rw [eq_univ_iff_forall]
      intro τ
      by_cases hτ : τ ∈ Ioo a b
      · obtain ⟨m, hm⟩ := mem_iUnion.1 (hIcc_eq ▸ Ioo_subset_Icc_self hτ)
        exact mem_iUnion.2 ⟨m + 1, hm⟩
      · exact mem_iUnion.2 ⟨0, hτ⟩
    have hdense : Dense (⋃ n : ℕ, interior (B n)) :=
      dense_iUnion_interior_of_closed hB_closed hB_univ
    obtain ⟨τ₀, hτ₀_Ioo, hτ₀_int⟩ :=
      hdense.inter_open_nonempty (Ioo a b) isOpen_Ioo ⟨(a + b) / 2, by linarith, by linarith⟩
    obtain ⟨n, hn⟩ := mem_iUnion.1 hτ₀_int
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := by
      cases n with
      | zero => exact absurd hτ₀_Ioo (interior_subset hn)
      | succ m => exact ⟨m, rfl⟩
    obtain ⟨δ, hδ_pos, hball⟩ :=
      Metric.isOpen_iff.1 (isOpen_Ioo.inter isOpen_interior) τ₀ ⟨hτ₀_Ioo, hn⟩
    refine ⟨τ₀ - δ / 2, τ₀ + δ / 2, ?_, by linarith, ?_, ?_⟩
    · refine (hball ?_).1.1
      rw [Metric.mem_ball, Real.dist_eq, show τ₀ - δ / 2 - τ₀ = -(δ / 2) by ring, abs_neg,
        abs_of_pos (half_pos hδ_pos)]
      linarith
    · refine (hball ?_).1.2
      rw [Metric.mem_ball, Real.dist_eq, show τ₀ + δ / 2 - τ₀ = δ / 2 by ring,
        abs_of_pos (half_pos hδ_pos)]
      linarith
    · refine (hu_cont m).mono fun τ hτ ↦ interior_subset (hball ?_).2
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hτ.1, hτ.2]
  · rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at h𝒳c
    have hsub : Subsingleton E := not_nontrivial_iff_subsingleton.1 fun _ ↦
      NormedSpace.unbounded_univ ℝ E (h𝒳c ▸ h𝒳_bdd)
    refine ⟨(3 * a + b) / 4, (a + 3 * b) / 4, by linarith, by linarith, by linarith, ?_⟩
    have hconst : (fun τ ↦ φL (ζ τ + θ_hat) τ) = fun _ ↦ φL (ζ a + θ_hat) a :=
      funext fun _ ↦ Subsingleton.elim _ _
    rw [hconst]
    exact continuousOn_const

/-- Continuity of `ζ` on `[t_c, b]` from the invariant foliation relation and flow continuity. -/
private lemma continuousOn_zeta_of_foliation {E Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z]
    {f : E → ℝ → E} {X : E → ℝ → ℝ → E} {𝒳 : Set E} {J : Set ℝ} {x₀ : E}
    {φ : E → ℝ → Z} {ζ : ℝ → Z} {t₀ t_c b : ℝ} {θ : Z}
    (hJ_nonneg : Set.Ici (0 : ℝ) ⊆ J) (hX : IsFlowOn f X 𝒳 J) (hx₀ : x₀ ∈ 𝒳)
    (hx_mem : ∀ τ ≥ (0 : ℝ), X x₀ 0 τ ∈ 𝒳)
    (hφ_cont : ContinuousOn (fun p : E × ℝ ↦ φ p.1 p.2) (𝒳 ×ˢ J))
    (hfol : ∀ τ ≥ t₀, φ (X x₀ 0 τ) τ = ζ τ + θ)
    (ht₀ : 0 ≤ t₀) (ht₀_tc : t₀ ≤ t_c) :
    ContinuousOn ζ (Icc t_c b) := by
  have h0_J : (0 : ℝ) ∈ J := hJ_nonneg le_rfl
  have hIcc_J : Icc t_c b ⊆ J := fun _ hτ ↦ hJ_nonneg (le_trans ht₀ (le_trans ht₀_tc hτ.1))
  have hcomp : ContinuousOn (fun τ : ℝ ↦ φ (X x₀ 0 τ) τ - θ) (Icc t_c b) :=
    (hφ_cont.comp (((hX.continuousOn_time hx₀ h0_J).mono hIcc_J).prodMk continuousOn_id)
      fun τ hτ ↦ ⟨hx_mem τ (le_trans ht₀ (le_trans ht₀_tc hτ.1)), hIcc_J hτ⟩).sub
      continuousOn_const
  exact hcomp.congr fun τ hτ ↦ eq_sub_of_add_eq (hfol τ (le_trans ht₀_tc hτ.1)).symm

/-- Abstract Proposition 3 global identifiability engine for arbitrary extension initial time
`t₀ ≥ 0`: if `X` is a local flow on `𝒳 × J`, `φ` is `C¹` on `𝒳 ×ˢ J` and solves the PEBO PDE,
`φ(·, τ)` is a compact injective immersion on `[t_c, t₂]` (`t₀ ≤ t_c < t₂ ≤ t`), `𝒪_k(·, t_c)` is a
compact injective immersion on `closure 𝒳`, and `φL` is a left inverse on `𝒳 × [t_c, t]`, then the
PEBO regressor is globally identifiable on `Θ(t)` at `θ = φ(X(x₀, 0; t₀), t₀) - ζ(t₀)` over
`[t_c, t]`. -/
theorem global_identifiable_of_peboPDE_and_obs_from
    {E F Z : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    {k : ℕ} {f : E → ℝ → E} {h : E → F} {X : E → ℝ → ℝ → E}
    {𝒳 : Set E} {J : Set ℝ} {x₀ : E} {β : F → ℝ → Z} {φ : E → ℝ → Z}
    {φL : Z → ℝ → E} {ζ : ℝ → Z} {t₀ t_c t₂ t : ℝ}
    (hf : ContDiff ℝ (k + 1) (fun p : E × ℝ ↦ f p.1 p.2))
    (hh : ContDiff ℝ (k + 1) h)
    (h𝒳_open : IsOpen 𝒳) (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J)
    (hJ_nonneg : Set.Ici (0 : ℝ) ⊆ J) (hX : IsFlowOn f X 𝒳 J)
    (h𝒳 : Bornology.IsBounded 𝒳)
    (hx₀ : x₀ ∈ 𝒳)
    (hfb : IsForwardBoundedIn X 𝒳 x₀)
    (hφ_cd : ContDiffOn ℝ 1 (fun p : E × ℝ ↦ φ p.1 p.2) (𝒳 ×ˢ J))
    (hφ_pde : SolvesPeboPDE f h β φ 𝒳)
    (hζ : IsDynamicExtensionFrom β (fun τ ↦ h (X x₀ 0 τ)) ζ t₀)
    (ht₀ : 0 ≤ t₀) (ht₀_tc : t₀ ≤ t_c) (ht₂ : t_c < t₂) (ht₂t : t₂ ≤ t)
    (hφ_imm : ∀ τ ∈ Icc t_c t₂, IsCompactInjectiveImmersion (closure 𝒳) (fun y ↦ φ y τ))
    (hO_imm : IsCompactInjectiveImmersion (closure 𝒳) (fun y ↦ observabilityMap f h k y t_c))
    (hφL : IsLeftInverseOn φ φL 𝒳 (Icc t_c t)) :
    IsGloballyIdentifiableOnAt (peboRegressor h φL ζ)
      (feasibleParamInter φ 𝒳 ζ t_c t) (φ (X x₀ 0 t₀) t₀ - ζ t₀) (Icc t_c t) := by
  rw [isGloballyIdentifiableOnAt_iff]
  intro θ_hat hθ_hat hreg
  have h0_J : (0 : ℝ) ∈ J := hJ_nonneg le_rfl
  let θ : Z := φ (X x₀ 0 t₀) t₀ - ζ t₀
  let x : ℝ → E := fun τ ↦ X x₀ 0 τ
  let x_hat : ℝ → E := fun τ ↦ φL (ζ τ + θ_hat) τ
  have hx_mem : ∀ τ ≥ (0 : ℝ), x τ ∈ 𝒳 := (isForwardBoundedIn_iff.1 hfb).2
  have hx_deriv : ∀ τ ≥ t₀, HasDerivAt x (f (x τ) τ) τ := fun τ hτ ↦
    hX.hasDerivAt hx₀ h0_J (hJ_nonneg (le_trans ht₀ hτ))
  have hfol : ∀ τ ≥ t₀, φ (x τ) τ = ζ τ + θ :=
    invariant_foliation_from hφ_pde ht₀ (fun τ hτ ↦ hx_mem τ (le_trans ht₀ hτ)) hx_deriv hζ
  have hx_hat_prop : ∀ τ ∈ Icc t_c t, x_hat τ ∈ 𝒳 ∧ φ (x_hat τ) τ = ζ τ + θ_hat :=
    leftInv_curve_mem_and_eq hφL hθ_hat
  have hζ_eq : ∀ τ ≥ t₀, ζ τ = φ (x τ) τ - θ := fun τ hτ ↦
    eq_sub_of_add_eq (hfol τ hτ).symm
  have hX_cd : ContDiffOn ℝ 1 (fun p : E × ℝ × ℝ ↦ X p.1 p.2.1 p.2.2) (𝒳 ×ˢ J ×ˢ J) :=
    (hX.contDiffOn hf h𝒳_open hJ_open hJ_conv).of_le (by exact_mod_cast Nat.succ_pos k)
  have hIcc_J : Icc t_c t₂ ⊆ J := fun τ hτ ↦ hJ_nonneg (le_trans ht₀ (le_trans ht₀_tc hτ.1))
  have hζ_cont : ContinuousOn ζ (Icc t_c t₂) :=
    continuousOn_zeta_of_foliation hJ_nonneg hX hx₀ hx_mem hφ_cd.continuousOn hfol ht₀ ht₀_tc
  have hζ_cd : ∀ τ ∈ Ioo t_c t₂, ContDiffAt ℝ 1 ζ τ := fun τ hτ ↦ by
    have hτ_t₀ : t₀ < τ := lt_of_le_of_lt ht₀_tc hτ.1
    have hτ0 : 0 < τ := lt_of_le_of_lt ht₀ hτ_t₀
    have hτ_J : τ ∈ J := hJ_nonneg hτ0.le
    have hx_at : ContDiffAt ℝ 1 x τ :=
      (hX_cd.contDiffAt ((h𝒳_open.prod (hJ_open.prod hJ_open)).mem_nhds ⟨hx₀, h0_J, hτ_J⟩)).comp
        τ (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffAt
    have hφ_at : ContDiffAt ℝ 1 (fun p : E × ℝ ↦ φ p.1 p.2) (x τ, τ) :=
      hφ_cd.contDiffAt ((h𝒳_open.prod hJ_open).mem_nhds ⟨hx_mem τ hτ0.le, hτ_J⟩)
    have hcomp_at : ContDiffAt ℝ 1 (fun u : ℝ ↦ φ (x u) u) τ :=
      ContDiffAt.comp (g := fun p : E × ℝ ↦ φ p.1 p.2) (f := fun u : ℝ ↦ (x u, u)) τ
        hφ_at (hx_at.prodMk contDiffAt_id)
    exact (hcomp_at.sub contDiffAt_const).congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioi.mem_nhds hτ_t₀] with u hu
      exact hζ_eq u hu.le)
  obtain ⟨ε, hε, hO_stab⟩ := isCompactInjectiveImmersion_homotopy_stable
    h𝒳.isCompact_closure (observabilityMap_contDiff hf hh) hO_imm
  set t₂' : ℝ := min t₂ (t_c + ε)
  have ht₂' : t_c < t₂' := lt_min ht₂ (by linarith)
  have ht₂'_le : t₂' ≤ t₂ := min_le_left t₂ (t_c + ε)
  have hIcc'_J : Icc t_c t₂' ⊆ J := fun τ hτ ↦ hIcc_J ⟨hτ.1, hτ.2.trans ht₂'_le⟩
  have hφL' : IsLeftInverseOn φ φL 𝒳 (Icc t_c t₂') := isLeftInverseOn_iff.2 fun τ hτ u hu ↦
    (isLeftInverseOn_iff.1 hφL) τ ⟨hτ.1, hτ.2.trans (ht₂'_le.trans ht₂t)⟩ u hu
  have hθ_hat' : θ_hat ∈ feasibleParamInter φ 𝒳 ζ t_c t₂' :=
    mem_feasibleParamInter_iff.2 fun τ hτ ↦
      (mem_feasibleParamInter_iff.1 hθ_hat) τ ⟨hτ.1, hτ.2.trans (ht₂'_le.trans ht₂t)⟩
  obtain ⟨a', b', ha', hab', hb', hx_hat_cont⟩ :=
    exists_subinterval_continuousOn_leftInv_curve_of_open h𝒳_open h𝒳
      ht₂' hIcc'_J hφ_cd.continuousOn (hζ_cont.mono (Icc_subset_Icc_right ht₂'_le)) hφL' hθ_hat'
  have hIcc_ab_t₂ : Icc a' b' ⊆ Icc t_c t₂ :=
    fun _ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2, ht₂'_le]⟩
  have hlift : ∀ τ₀ ∈ Ioo a' b', ContDiffAt ℝ 1 x_hat τ₀ :=
    contDiffAt_leftInv_curve_of_contOn_open h𝒳_open hJ_open hφ_cd
      (fun _ hτ ↦ hIcc_J (hIcc_ab_t₂ hτ))
      (fun τ hτ ↦ hζ_cd τ ⟨by linarith [hτ.1], by linarith [hτ.2, ht₂'_le]⟩)
      (fun τ hτ ↦ hx_hat_prop τ ⟨(hIcc_ab_t₂ hτ).1, (hIcc_ab_t₂ hτ).2.trans ht₂t⟩)
      hx_hat_cont
      (fun τ hτ ↦ (isCompactInjectiveImmersion_iff.1
        (hφ_imm τ (hIcc_ab_t₂ hτ))).2 (x_hat τ)
        (subset_closure (hx_hat_prop τ ⟨(hIcc_ab_t₂ hτ).1, (hIcc_ab_t₂ hτ).2.trans ht₂t⟩).1))
  have hh_eq : ∀ τ ∈ Icc t_c t, h (x_hat τ) = h (x τ) := by
    intro τ hτ
    have hτ_t₀ : t₀ ≤ τ := le_trans ht₀_tc hτ.1
    have hr := hreg τ hτ
    simp only [peboRegressor_apply] at hr
    rw [← hfol τ hτ_t₀, (isLeftInverseOn_iff.1 hφL) τ hτ (x τ) (hx_mem τ (le_trans ht₀ hτ_t₀))]
      at hr
    exact hr
  have hx_hat_ode : ∀ τ ∈ Ioo a' b', HasDerivAt x_hat (f (x_hat τ) τ) τ := by
    intro τ hτ
    have hτ_t₂ : τ ∈ Icc t_c t₂ := hIcc_ab_t₂ ⟨hτ.1.le, hτ.2.le⟩
    have hτ_Icc : τ ∈ Icc t_c t := ⟨hτ_t₂.1, hτ_t₂.2.trans ht₂t⟩
    have hτ_t₀ : t₀ ≤ τ := le_trans ht₀_tc hτ_t₂.1
    have hτ0 : 0 ≤ τ := le_trans ht₀ hτ_t₀
    have hdiff_xhat : HasDerivAt x_hat (deriv x_hat τ) τ :=
      ((hlift τ hτ).differentiableAt one_ne_zero).hasDerivAt
    have hcomp_φ : HasDerivAt (fun u ↦ φ (x_hat u) u)
        (fderiv ℝ (fun y ↦ φ y τ) (x_hat τ) (deriv x_hat τ) +
          deriv (fun u ↦ φ (x_hat τ) u) τ) τ := by
      have hd : DifferentiableAt ℝ (fun p : E × ℝ ↦ φ p.1 p.2) (x_hat τ, τ) :=
        (hφ_cd.differentiableOn one_ne_zero).differentiableAt
          ((h𝒳_open.prod hJ_open).mem_nhds ⟨(hx_hat_prop τ hτ_Icc).1, hJ_nonneg hτ0⟩)
      have hc := HasFDerivAt.comp_hasDerivAt (l := fun p : E × ℝ ↦ φ p.1 p.2)
        (f := fun u ↦ (x_hat u, u)) τ hd.hasFDerivAt (hdiff_xhat.prodMk (hasDerivAt_id τ))
      have hsp := diffOp_eq_fderiv_prod (f := fun _ _ ↦ deriv x_hat τ) (g := φ) hd
      rw [diffOp_apply] at hsp
      exact hc.congr_deriv hsp.symm
    have hrhs : HasDerivAt (fun u ↦ φ (x_hat u) u) (β (h (x τ)) τ) τ := by
      have h1 : HasDerivAt (fun u ↦ ζ u + θ_hat) (β (h (x τ)) τ) τ :=
        ((isDynamicExtensionFrom_iff.1 hζ) τ hτ_t₀).add_const θ_hat
      exact h1.congr_of_eventuallyEq (by
        filter_upwards [isOpen_Ioo.mem_nhds hτ] with u hu
        have hu_Icc : u ∈ Icc t_c t :=
          ⟨(hIcc_ab_t₂ ⟨hu.1.le, hu.2.le⟩).1, (hIcc_ab_t₂ ⟨hu.1.le, hu.2.le⟩).2.trans ht₂t⟩
        exact (hx_hat_prop u hu_Icc).2)
    have hpde := ((solvesPeboPDE_iff.1 hφ_pde) (x_hat τ) (hx_hat_prop τ hτ_Icc).1 τ hτ0).2
    have heq_deriv : fderiv ℝ (fun y ↦ φ y τ) (x_hat τ) (deriv x_hat τ) +
        deriv (fun u ↦ φ (x_hat τ) u) τ =
        fderiv ℝ (fun y ↦ φ y τ) (x_hat τ) (f (x_hat τ) τ) +
        deriv (fun u ↦ φ (x_hat τ) u) τ := by
      rw [hcomp_φ.unique hrhs, hh_eq τ hτ_Icc |>.symm, ← hpde, add_comm]
    have hv_eq : deriv x_hat τ = f (x_hat τ) τ :=
      (isCompactInjectiveImmersion_iff.1 (hφ_imm τ hτ_t₂)).2 (x_hat τ)
        (subset_closure (hx_hat_prop τ hτ_Icc).1) (add_right_cancel heq_deriv)
    rwa [hv_eq] at hdiff_xhat
  have hobs_eq := observabilityMap_eq_of_traj_output_eq
    (hf.of_le (by exact_mod_cast Nat.le_succ k))
    (hh.of_le (by exact_mod_cast Nat.le_succ k))
    hx_hat_ode (fun τ hτ ↦ hx_deriv τ (le_trans ht₀_tc (by linarith [hτ.1])))
    (fun τ hτ ↦ hh_eq τ ⟨(hIcc_ab_t₂ ⟨hτ.1.le, hτ.2.le⟩).1,
      (hIcc_ab_t₂ ⟨hτ.1.le, hτ.2.le⟩).2.trans ht₂t⟩)
  set τ₁ : ℝ := (a' + b') / 2
  have hτ₁_ab : τ₁ ∈ Ioo a' b' := ⟨by dsimp only [τ₁]; linarith, by dsimp only [τ₁]; linarith⟩
  have hτ₁_eps : |τ₁ - t_c| < ε := by
    rw [abs_of_pos (by linarith [ha', hτ₁_ab.1] : 0 < τ₁ - t_c)]
    linarith [hτ₁_ab.2, hb', min_le_right t₂ (t_c + ε)]
  have hτ₁_t₂ : τ₁ ∈ Icc t_c t₂ := hIcc_ab_t₂ ⟨hτ₁_ab.1.le, hτ₁_ab.2.le⟩
  have hτ₁_Icc : τ₁ ∈ Icc t_c t := ⟨hτ₁_t₂.1, hτ₁_t₂.2.trans ht₂t⟩
  have hτ₁_t₀ : t₀ ≤ τ₁ := le_trans ht₀_tc hτ₁_t₂.1
  have hx_eq : x_hat τ₁ = x τ₁ :=
    (isCompactInjectiveImmersion_iff.1 (hO_stab τ₁ hτ₁_eps)).1
      (subset_closure (hx_hat_prop τ₁ hτ₁_Icc).1)
      (subset_closure (hx_mem τ₁ (le_trans ht₀ hτ₁_t₀)))
      (hobs_eq τ₁ hτ₁_ab)
  have hsum : ζ τ₁ + θ = ζ τ₁ + θ_hat := by
    rw [← hfol τ₁ hτ₁_t₀, ← (hx_hat_prop τ₁ hτ₁_Icc).2, hx_eq]
  exact add_left_cancel hsum

/-- Abstract Proposition 3 global identifiability engine: if `X` is a local flow on `𝒳 × J`, `φ`
is `C¹` on `𝒳 ×ˢ J` and solves the PEBO PDE, `φ(·, τ)` is a compact injective immersion on
`[t_c, t₂]` (`t_c < t₂ ≤ t`), `𝒪_k(·, t_c)` is a compact injective immersion on `closure 𝒳`, and
`φL` is a left inverse on `𝒳 × [t_c, t]`, then the PEBO regressor is globally identifiable on `Θ(t)`
at `θ = φ(x₀, 0) - ζ(0)` over `[t_c, t]`. -/
theorem global_identifiable_of_peboPDE_and_obs
    {E F Z : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    {k : ℕ} {f : E → ℝ → E} {h : E → F} {X : E → ℝ → ℝ → E}
    {𝒳 : Set E} {J : Set ℝ} {x₀ : E} {β : F → ℝ → Z} {φ : E → ℝ → Z}
    {φL : Z → ℝ → E} {ζ : ℝ → Z} {t_c t₂ t : ℝ}
    (hf : ContDiff ℝ (k + 1) (fun p : E × ℝ ↦ f p.1 p.2))
    (hh : ContDiff ℝ (k + 1) h)
    (h𝒳_open : IsOpen 𝒳) (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J)
    (hJ_nonneg : Set.Ici (0 : ℝ) ⊆ J) (hX : IsFlowOn f X 𝒳 J)
    (h𝒳 : Bornology.IsBounded 𝒳)
    (hx₀ : x₀ ∈ 𝒳)
    (hfb : IsForwardBoundedIn X 𝒳 x₀)
    (hφ_cd : ContDiffOn ℝ 1 (fun p : E × ℝ ↦ φ p.1 p.2) (𝒳 ×ˢ J))
    (hφ_pde : SolvesPeboPDE f h β φ 𝒳)
    (hζ : IsDynamicExtension β (fun τ ↦ h (X x₀ 0 τ)) ζ)
    (ht_c : 0 ≤ t_c) (ht₂ : t_c < t₂) (ht₂t : t₂ ≤ t)
    (hφ_imm : ∀ τ ∈ Icc t_c t₂, IsCompactInjectiveImmersion (closure 𝒳) (fun y ↦ φ y τ))
    (hO_imm : IsCompactInjectiveImmersion (closure 𝒳) (fun y ↦ observabilityMap f h k y t_c))
    (hφL : IsLeftInverseOn φ φL 𝒳 (Icc t_c t)) :
    IsGloballyIdentifiableOnAt (peboRegressor h φL ζ)
      (feasibleParamInter φ 𝒳 ζ t_c t) (φ x₀ 0 - ζ 0) (Icc t_c t) := by
  simpa [hX.init hx₀ (hJ_nonneg le_rfl)] using
    global_identifiable_of_peboPDE_and_obs_from hf hh h𝒳_open hJ_open hJ_conv hJ_nonneg hX h𝒳
      hx₀ hfb hφ_cd hφ_pde (isDynamicExtensionFrom_zero_iff.2 hζ) le_rfl ht_c ht₂ ht₂t
      hφ_imm hO_imm hφL

/-- A continuous nonnegative function on `[a, b]` (`a < b`) with zero interval integral vanishes
identically on `[a, b]`. -/
private lemma eq_zero_on_Icc_of_integral_eq_zero {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn g (Icc a b)) (hnn : ∀ τ ∈ Icc a b, 0 ≤ g τ)
    (hint : ∫ τ in a..b, g τ = 0) :
    ∀ τ ∈ Icc a b, g τ = 0 := by
  intro c hc
  by_contra hne
  have hpos : 0 < g c := lt_of_le_of_ne (hnn c hc) (Ne.symm hne)
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
    continuousOn_const hcont (fun x hx ↦ hnn x ⟨hx.1.le, hx.2⟩) ⟨c, hc, hpos⟩
  rw [intervalIntegral.integral_zero, hint] at hlt
  exact lt_irrefl 0 hlt

/-- Unique global minimizer of the PEBO cost functional `peboCost ... ζ` on `Θ(t)` for
arbitrary extension initial time `t₀ ≥ 0` under integrability of the residual over `[t_c, t]`
(abstract Proposition 3, part (ii)). -/
theorem peboCost_unique_minimizer_of_integrable_from
    {E F Z : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    {k : ℕ} {f : E → ℝ → E} {h : E → F} {X : E → ℝ → ℝ → E}
    {𝒳 : Set E} {J : Set ℝ} {x₀ : E} {β : F → ℝ → Z} {φ : E → ℝ → Z}
    {φL : Z → ℝ → E} {ζ : ℝ → Z} {t₀ t_c t₂ t : ℝ}
    (hf : ContDiff ℝ (k + 1) (fun p : E × ℝ ↦ f p.1 p.2))
    (hh : ContDiff ℝ (k + 1) h)
    (h𝒳_open : IsOpen 𝒳) (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J)
    (hJ_nonneg : Set.Ici (0 : ℝ) ⊆ J) (hX : IsFlowOn f X 𝒳 J)
    (h𝒳 : Bornology.IsBounded 𝒳)
    (hx₀ : x₀ ∈ 𝒳)
    (hfb : IsForwardBoundedIn X 𝒳 x₀)
    (hφ_cd : ContDiffOn ℝ 1 (fun p : E × ℝ ↦ φ p.1 p.2) (𝒳 ×ˢ J))
    (hφ_pde : SolvesPeboPDE f h β φ 𝒳)
    (hζ : IsDynamicExtensionFrom β (fun τ ↦ h (X x₀ 0 τ)) ζ t₀)
    (ht₀ : 0 ≤ t₀) (ht₀_tc : t₀ ≤ t_c) (ht₂ : t_c < t₂) (ht₂t : t₂ ≤ t)
    (hφ_imm : ∀ τ ∈ Icc t_c t₂, IsCompactInjectiveImmersion (closure 𝒳) (fun y ↦ φ y τ))
    (hO_imm : IsCompactInjectiveImmersion (closure 𝒳) (fun y ↦ observabilityMap f h k y t_c))
    (hφL : IsLeftInverseOn φ φL 𝒳 (Icc t_c t))
    (hint : ∀ θ_hat ∈ feasibleParamInter φ 𝒳 ζ t_c t,
      IntervalIntegrable (fun τ ↦ ‖h (X x₀ 0 τ) - h (φL (ζ τ + θ_hat) τ)‖ ^ 2) volume t_c t) :
    let θ := φ (X x₀ 0 t₀) t₀ - ζ t₀; θ ∈ feasibleParamInter φ 𝒳 ζ t_c t ∧
    peboCost h φL (fun τ ↦ h (X x₀ 0 τ)) ζ t_c t θ = 0 ∧ ∀ θ_hat ∈ feasibleParamInter φ 𝒳 ζ t_c t,
      0 ≤ peboCost h φL (fun τ ↦ h (X x₀ 0 τ)) ζ t_c t θ_hat ∧
      (peboCost h φL (fun τ ↦ h (X x₀ 0 τ)) ζ t_c t θ_hat = 0 ↔ θ_hat = θ) := by
  dsimp only
  have h0_J : (0 : ℝ) ∈ J := hJ_nonneg le_rfl
  let θ : Z := φ (X x₀ 0 t₀) t₀ - ζ t₀
  let y : ℝ → F := fun τ ↦ h (X x₀ 0 τ)
  have hx_mem : ∀ τ ≥ (0 : ℝ), X x₀ 0 τ ∈ 𝒳 := (isForwardBoundedIn_iff.1 hfb).2
  have hx_deriv : ∀ τ ≥ t₀, HasDerivAt (fun u ↦ X x₀ 0 u) (f (X x₀ 0 τ) τ) τ :=
    fun τ hτ ↦ hX.hasDerivAt hx₀ h0_J (hJ_nonneg (le_trans ht₀ hτ))
  have hfol : ∀ τ ≥ t₀, φ (X x₀ 0 τ) τ = ζ τ + θ :=
    invariant_foliation_from hφ_pde ht₀ (fun τ hτ ↦ hx_mem τ (le_trans ht₀ hτ)) hx_deriv hζ
  have hθ_mem : θ ∈ feasibleParamInter φ 𝒳 ζ t_c t :=
    mem_feasibleParamInter_of_invariant_foliation_from hφ_pde ht₀
      (fun τ hτ ↦ hx_mem τ (le_trans ht₀ hτ)) hx_deriv hζ ht₀_tc
  have hJ0 : peboCost h φL y ζ t_c t θ = 0 := by
    rw [peboCost_apply]
    have hcongr : ∀ τ ∈ uIcc t_c t, ‖y τ - h (φL (ζ τ + θ) τ)‖ ^ 2 = 0 := by
      intro τ hτ
      rw [uIcc_of_le (ht₂.le.trans ht₂t)] at hτ
      have hτ_t₀ : t₀ ≤ τ := le_trans ht₀_tc hτ.1
      rw [← hfol τ hτ_t₀, (isLeftInverseOn_iff.1 hφL) τ hτ (X x₀ 0 τ)
        (hx_mem τ (le_trans ht₀ hτ_t₀))]
      simp [y]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  refine ⟨hθ_mem, hJ0, fun θ_hat hθ_hat ↦ ⟨?_, ⟨fun hJ_hat ↦ ?_, fun hEq ↦ hEq ▸ hJ0⟩⟩⟩
  · rw [peboCost_apply]
    exact intervalIntegral.integral_nonneg (ht₂.le.trans ht₂t) fun _ _ ↦ sq_nonneg _
  · let g : ℝ → ℝ := fun τ ↦ ‖y τ - h (φL (ζ τ + θ_hat) τ)‖ ^ 2
    have hg_int : IntervalIntegrable g volume t_c t := hint θ_hat hθ_hat
    have hg_int1 : IntervalIntegrable g volume t_c t₂ :=
      hg_int.mono_set (uIcc_subset_uIcc_left
        (by rw [uIcc_of_le (ht₂.le.trans ht₂t)]; exact ⟨ht₂.le, ht₂t⟩))
    have hg_int2 : IntervalIntegrable g volume t₂ t :=
      hg_int.mono_set (uIcc_subset_uIcc_right
        (by rw [uIcc_of_le (ht₂.le.trans ht₂t)]; exact ⟨ht₂.le, ht₂t⟩))
    have hsplit : (∫ τ in t_c..t₂, g τ) + (∫ τ in t₂..t, g τ) = 0 := by
      rw [intervalIntegral.integral_add_adjacent_intervals hg_int1 hg_int2]
      exact hJ_hat
    have hnn1 : 0 ≤ ∫ τ in t_c..t₂, g τ :=
      intervalIntegral.integral_nonneg ht₂.le fun _ _ ↦ sq_nonneg _
    have hnn2 : 0 ≤ ∫ τ in t₂..t, g τ :=
      intervalIntegral.integral_nonneg ht₂t fun _ _ ↦ sq_nonneg _
    have hint1 : ∫ τ in t_c..t₂, g τ = 0 := by linarith
    obtain ⟨ε, hε, hO_stab⟩ := isCompactInjectiveImmersion_homotopy_stable
      h𝒳.isCompact_closure (observabilityMap_contDiff hf hh) hO_imm
    set t₂' : ℝ := min t₂ (t_c + ε)
    have ht₂' : t_c < t₂' := lt_min ht₂ (by linarith)
    have ht₂'_le : t₂' ≤ t₂ := min_le_left t₂ (t_c + ε)
    have hIcc'_J : Icc t_c t₂' ⊆ J := fun τ hτ ↦
      hJ_nonneg (le_trans ht₀ (le_trans ht₀_tc hτ.1))
    have hζ_cont : ContinuousOn ζ (Icc t_c t₂') :=
      continuousOn_zeta_of_foliation hJ_nonneg hX hx₀ hx_mem hφ_cd.continuousOn hfol ht₀ ht₀_tc
    have hφL' : IsLeftInverseOn φ φL 𝒳 (Icc t_c t₂') := isLeftInverseOn_iff.2 fun τ hτ u hu ↦
      (isLeftInverseOn_iff.1 hφL) τ ⟨hτ.1, hτ.2.trans (ht₂'_le.trans ht₂t)⟩ u hu
    have hθ_hat' : θ_hat ∈ feasibleParamInter φ 𝒳 ζ t_c t₂' :=
      mem_feasibleParamInter_iff.2 fun τ hτ ↦
        (mem_feasibleParamInter_iff.1 hθ_hat) τ ⟨hτ.1, hτ.2.trans (ht₂'_le.trans ht₂t)⟩
    obtain ⟨a', b', ha', hab', hb', hx_hat_cont⟩ :=
      exists_subinterval_continuousOn_leftInv_curve_of_open h𝒳_open h𝒳
        ht₂' hIcc'_J hφ_cd.continuousOn hζ_cont hφL' hθ_hat'
    have hg_int_a : IntervalIntegrable g volume t_c a' :=
      hg_int1.mono_set (uIcc_subset_uIcc_left
        (by rw [uIcc_of_le ht₂.le]; exact ⟨ha'.le, (hab'.trans (hb'.trans_le ht₂'_le)).le⟩))
    have hg_int_ab : IntervalIntegrable g volume a' b' :=
      hg_int1.mono_set (by
        rw [uIcc_of_le hab'.le, uIcc_of_le ht₂.le]
        exact fun _ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2, ht₂'_le]⟩)
    have hg_int_b : IntervalIntegrable g volume b' t₂ :=
      hg_int1.mono_set (uIcc_subset_uIcc_right
        (by rw [uIcc_of_le ht₂.le]; exact ⟨(ha'.trans hab').le, (hb'.trans_le ht₂'_le).le⟩))
    have hsplit_sub : (∫ τ in t_c..a', g τ) + ((∫ τ in a'..b', g τ) + (∫ τ in b'..t₂, g τ)) =
        0 := by
      rw [intervalIntegral.integral_add_adjacent_intervals hg_int_ab hg_int_b,
        intervalIntegral.integral_add_adjacent_intervals hg_int_a (hg_int_ab.trans hg_int_b)]
      exact hint1
    have hint_ab : ∫ τ in a'..b', g τ = 0 := by
      have hna : 0 ≤ ∫ τ in t_c..a', g τ :=
        intervalIntegral.integral_nonneg ha'.le fun _ _ ↦ sq_nonneg _
      have hnab : 0 ≤ ∫ τ in a'..b', g τ :=
        intervalIntegral.integral_nonneg hab'.le fun _ _ ↦ sq_nonneg _
      have hnb : 0 ≤ ∫ τ in b'..t₂, g τ :=
        intervalIntegral.integral_nonneg (hb'.le.trans ht₂'_le) fun _ _ ↦ sq_nonneg _
      linarith
    have hg_cont : ContinuousOn g (Icc a' b') := by
      have hy_cont : ContinuousOn y (Icc a' b') :=
        hh.continuous.comp_continuousOn ((hX.continuousOn_time hx₀ h0_J).mono
          fun τ hτ ↦ hIcc'_J ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
      exact ((hy_cont.sub (hh.continuous.comp_continuousOn hx_hat_cont)).norm).pow 2
    have hg_zero : ∀ τ ∈ Icc a' b', g τ = 0 :=
      eq_zero_on_Icc_of_integral_eq_zero hab' hg_cont (fun _ _ ↦ sq_nonneg _) hint_ab
    have ha'_eps : |a' - t_c| < ε := by
      rw [abs_of_pos (sub_pos.2 ha')]
      linarith [min_le_right t₂ (t_c + ε)]
    have hid := global_identifiable_of_peboPDE_and_obs_from hf hh h𝒳_open hJ_open hJ_conv
      hJ_nonneg hX h𝒳 hx₀ hfb hφ_cd hφ_pde hζ ht₀ (le_trans ht₀_tc ha'.le) hab' le_rfl
      (fun τ hτ ↦ hφ_imm τ ⟨by linarith [hτ.1], by linarith [hτ.2, ht₂'_le]⟩)
      (hO_stab a' ha'_eps)
      (isLeftInverseOn_iff.2 fun τ hτ u hu ↦ (isLeftInverseOn_iff.1 hφL) τ
        ⟨by linarith [hτ.1], by linarith [hτ.2, ht₂'_le, ht₂t]⟩ u hu)
    have hθ_hat_sub : θ_hat ∈ feasibleParamInter φ 𝒳 ζ a' b' := by
      rw [mem_feasibleParamInter_iff]
      exact fun τ hτ ↦ (mem_feasibleParamInter_iff.1 hθ_hat) τ
        ⟨by linarith [hτ.1], by linarith [hτ.2, ht₂'_le, ht₂t]⟩
    have hreg_eq : ∀ τ ∈ Icc a' b',
        peboRegressor h φL ζ θ_hat τ = peboRegressor h φL ζ θ τ := by
      intro τ hτ
      have h0 : ‖y τ - h (φL (ζ τ + θ_hat) τ)‖ = 0 := sq_eq_zero_iff.1 (hg_zero τ hτ)
      have heq : y τ = h (φL (ζ τ + θ_hat) τ) := sub_eq_zero.1 (norm_eq_zero.1 h0)
      have hτ_t₀ : t₀ ≤ τ := le_trans ht₀_tc (by linarith [hτ.1])
      simp only [peboRegressor_apply]
      rw [← hfol τ hτ_t₀, (isLeftInverseOn_iff.1 hφL) τ
        ⟨by linarith [hτ.1], by linarith [hτ.2, ht₂'_le, ht₂t]⟩
        (X x₀ 0 τ) (hx_mem τ (le_trans ht₀ hτ_t₀))]
      exact heq.symm
    exact ((isGloballyIdentifiableOnAt_iff.1 hid) θ_hat hθ_hat_sub hreg_eq).symm

/-- Unique global minimizer of the PEBO cost functional `peboCost ... ζ` on `Θ(t)` under
integrability of the residual over `[t_c, t]` (`t₀ = 0`, abstract Proposition 3, part (ii)). -/
theorem peboCost_unique_minimizer_of_integrable
    {E F Z : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    {k : ℕ} {f : E → ℝ → E} {h : E → F} {X : E → ℝ → ℝ → E}
    {𝒳 : Set E} {J : Set ℝ} {x₀ : E} {β : F → ℝ → Z} {φ : E → ℝ → Z}
    {φL : Z → ℝ → E} {ζ : ℝ → Z} {t_c t₂ t : ℝ}
    (hf : ContDiff ℝ (k + 1) (fun p : E × ℝ ↦ f p.1 p.2))
    (hh : ContDiff ℝ (k + 1) h)
    (h𝒳_open : IsOpen 𝒳) (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J)
    (hJ_nonneg : Set.Ici (0 : ℝ) ⊆ J) (hX : IsFlowOn f X 𝒳 J)
    (h𝒳 : Bornology.IsBounded 𝒳)
    (hx₀ : x₀ ∈ 𝒳)
    (hfb : IsForwardBoundedIn X 𝒳 x₀)
    (hφ_cd : ContDiffOn ℝ 1 (fun p : E × ℝ ↦ φ p.1 p.2) (𝒳 ×ˢ J))
    (hφ_pde : SolvesPeboPDE f h β φ 𝒳)
    (hζ : IsDynamicExtension β (fun τ ↦ h (X x₀ 0 τ)) ζ)
    (ht_c : 0 ≤ t_c) (ht₂ : t_c < t₂) (ht₂t : t₂ ≤ t)
    (hφ_imm : ∀ τ ∈ Icc t_c t₂, IsCompactInjectiveImmersion (closure 𝒳) (fun y ↦ φ y τ))
    (hO_imm : IsCompactInjectiveImmersion (closure 𝒳) (fun y ↦ observabilityMap f h k y t_c))
    (hφL : IsLeftInverseOn φ φL 𝒳 (Icc t_c t))
    (hint : ∀ θ_hat ∈ feasibleParamInter φ 𝒳 ζ t_c t,
      IntervalIntegrable (fun τ ↦ ‖h (X x₀ 0 τ) - h (φL (ζ τ + θ_hat) τ)‖ ^ 2) volume t_c t) :
    let θ := φ x₀ 0 - ζ 0; θ ∈ feasibleParamInter φ 𝒳 ζ t_c t ∧
    peboCost h φL (fun τ ↦ h (X x₀ 0 τ)) ζ t_c t θ = 0 ∧ ∀ θ_hat ∈ feasibleParamInter φ 𝒳 ζ t_c t,
      0 ≤ peboCost h φL (fun τ ↦ h (X x₀ 0 τ)) ζ t_c t θ_hat ∧
      (peboCost h φL (fun τ ↦ h (X x₀ 0 τ)) ζ t_c t θ_hat = 0 ↔ θ_hat = θ) := by
  simpa [hX.init hx₀ (hJ_nonneg le_rfl)] using
    peboCost_unique_minimizer_of_integrable_from hf hh h𝒳_open hJ_open hJ_conv hJ_nonneg hX h𝒳
      hx₀ hfb hφ_cd hφ_pde (isDynamicExtensionFrom_zero_iff.2 hζ) le_rfl ht_c ht₂ ht₂t
      hφ_imm hO_imm hφL hint

/-- Interval integrability of the squared PEBO output residual over `[t_c, t]` for any feasible
parameter `θ_hat ∈ Θ(t)` whenever `𝒳` is open and bounded, `X` is a local flow on `𝒳 × J` with
`[0, ∞) ⊆ J`, `φ` is continuous on `𝒳 ×ˢ J`, and `φL` is a left inverse on `𝒳 × [t_c, t]`,
without requiring continuity of `φL` or injectivity on `closure 𝒳`. -/
theorem intervalIntegrable_peboCost_of_open_injOn
    {E F Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : E → ℝ → E} {h : E → F} {X : E → ℝ → ℝ → E}
    {𝒳 : Set E} {J : Set ℝ} {x₀ : E} {β : F → ℝ → Z} {φ : E → ℝ → Z}
    {φL : Z → ℝ → E} {ζ : ℝ → Z} {t₀ t_c t : ℝ}
    (h𝒳_open : IsOpen 𝒳)
    (h𝒳_bdd : Bornology.IsBounded 𝒳)
    (hh : Continuous h)
    (hJ_nonneg : Set.Ici (0 : ℝ) ⊆ J) (hX : IsFlowOn f X 𝒳 J)
    (hx₀ : x₀ ∈ 𝒳)
    (hfb : IsForwardBoundedIn X 𝒳 x₀)
    (hφ_cd : ContinuousOn (fun p : E × ℝ ↦ φ p.1 p.2) (𝒳 ×ˢ J))
    (hφ_pde : SolvesPeboPDE f h β φ 𝒳)
    (hζ : IsDynamicExtensionFrom β (fun τ ↦ h (X x₀ 0 τ)) ζ t₀)
    (ht₀ : 0 ≤ t₀) (ht₀_tc : t₀ ≤ t_c) (ht_le : t_c ≤ t)
    (hφL : IsLeftInverseOn φ φL 𝒳 (Icc t_c t))
    {θ_hat : Z} (hθ_hat : θ_hat ∈ feasibleParamInter φ 𝒳 ζ t_c t) :
    IntervalIntegrable (fun τ ↦ ‖h (X x₀ 0 τ) - h (φL (ζ τ + θ_hat) τ)‖ ^ 2) volume t_c t := by
  by_cases h𝒳c : 𝒳ᶜ.Nonempty
  · have h0_J : (0 : ℝ) ∈ J := hJ_nonneg le_rfl
    have hIcc_J : Icc t_c t ⊆ J := fun τ hτ ↦ hJ_nonneg (le_trans ht₀ (le_trans ht₀_tc hτ.1))
    have hx_mem : ∀ τ ≥ (0 : ℝ), X x₀ 0 τ ∈ 𝒳 := (isForwardBoundedIn_iff.1 hfb).2
    have hx_deriv : ∀ τ ≥ t₀, HasDerivAt (fun s ↦ X x₀ 0 s) (f (X x₀ 0 τ) τ) τ :=
      fun τ hτ ↦ hX.hasDerivAt hx₀ h0_J (hJ_nonneg (le_trans ht₀ hτ))
    have hfol : ∀ τ ≥ t₀, φ (X x₀ 0 τ) τ = ζ τ + (φ (X x₀ 0 t₀) t₀ - ζ t₀) :=
      invariant_foliation_from hφ_pde ht₀ (fun τ hτ ↦ hx_mem τ (le_trans ht₀ hτ)) hx_deriv hζ
    have hζ_cont : ContinuousOn ζ (Icc t_c t) :=
      continuousOn_zeta_of_foliation hJ_nonneg hX hx₀ hx_mem hφ_cd hfol ht₀ ht₀_tc
    let u : ℝ → E := fun τ ↦ φL (ζ τ + θ_hat) τ
    have hu_prop := leftInv_curve_mem_and_eq hφL hθ_hat
    obtain ⟨A, hA_cpt, hu_cont, hIcc_eq⟩ := open_exhaustion_leftInv_curve h𝒳_open h𝒳_bdd h𝒳c
      hIcc_J hφ_cd hζ_cont hφL hθ_hat
    let g : ℝ → ℝ := fun τ ↦ ‖h (X x₀ 0 τ) - h (u τ)‖ ^ 2
    have hg_meas_Icc : AEStronglyMeasurable g (volume.restrict (Icc t_c t)) := by
      rw [hIcc_eq]
      refine MeasureTheory.AEStronglyMeasurable.iUnion fun m ↦ ?_
      have hA_J : A m ⊆ J := fun τ hτ ↦ hIcc_J (hIcc_eq ▸ mem_iUnion.2 ⟨m, hτ⟩)
      have hg_cont : ContinuousOn g (A m) :=
        (((hh.comp_continuousOn ((hX.continuousOn_time hx₀ h0_J).mono hA_J)).sub
          (hh.comp_continuousOn (hu_cont m))).norm).pow 2
      exact hg_cont.aestronglyMeasurable_of_isCompact (hA_cpt m) (hA_cpt m).measurableSet
    obtain ⟨C, hC⟩ := h𝒳_bdd.isCompact_closure.exists_bound_of_continuousOn hh.norm.continuousOn
    have hg_bdd : ∀ τ ∈ Icc t_c t, ‖g τ‖ ≤ (2 * C) ^ 2 := by
      intro τ hτ
      have hτ0 : 0 ≤ τ := le_trans ht₀ (le_trans ht₀_tc hτ.1)
      have h1 : ‖h (X x₀ 0 τ)‖ ≤ C := by
        simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
          hC (X x₀ 0 τ) (subset_closure (hx_mem τ hτ0))
      have h2 : ‖h (u τ)‖ ≤ C := by
        simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
          hC (u τ) (subset_closure (hu_prop τ hτ).1)
      have hdiff : ‖h (X x₀ 0 τ) - h (u τ)‖ ≤ 2 * C := (norm_sub_le _ _).trans (by linarith)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) hdiff 2
    have hint_Icc : IntegrableOn g (Icc t_c t) volume :=
      IntegrableOn.of_bound measure_Icc_lt_top hg_meas_Icc ((2 * C) ^ 2)
        (ae_restrict_of_forall_mem measurableSet_Icc hg_bdd)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht_le).2
      (hint_Icc.mono_set Ioc_subset_Icc_self)
  · rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at h𝒳c
    have hsub : Subsingleton E := not_nontrivial_iff_subsingleton.1 fun _ ↦
      NormedSpace.unbounded_univ ℝ E (h𝒳c ▸ h𝒳_bdd)
    have hzero : (fun τ ↦ ‖h (X x₀ 0 τ) - h (φL (ζ τ + θ_hat) τ)‖ ^ 2) = fun _ ↦ 0 := by
      ext τ
      rw [Subsingleton.elim (φL (ζ τ + θ_hat) τ) (X x₀ 0 τ), sub_self, norm_zero, sq, mul_zero]
    rw [hzero]
    exact intervalIntegrable_const

/-- Unique global minimizer of the PEBO cost functional `peboCost ... ζ` on `Θ(t)` for
arbitrary extension initial time `t₀ ≥ 0` on a bounded open set `𝒳`, without requiring continuity
of `φL` or injectivity on `closure 𝒳`. -/
theorem peboCost_unique_minimizer_of_open_from
    {E F Z : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    {k : ℕ} {f : E → ℝ → E} {h : E → F} {X : E → ℝ → ℝ → E}
    {𝒳 : Set E} {J : Set ℝ} {x₀ : E} {β : F → ℝ → Z} {φ : E → ℝ → Z}
    {φL : Z → ℝ → E} {ζ : ℝ → Z} {t₀ t_c t₂ t : ℝ}
    (hf : ContDiff ℝ (k + 1) (fun p : E × ℝ ↦ f p.1 p.2))
    (hh : ContDiff ℝ (k + 1) h)
    (h𝒳_open : IsOpen 𝒳) (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J)
    (hJ_nonneg : Set.Ici (0 : ℝ) ⊆ J) (hX : IsFlowOn f X 𝒳 J)
    (h𝒳 : Bornology.IsBounded 𝒳)
    (hx₀ : x₀ ∈ 𝒳)
    (hfb : IsForwardBoundedIn X 𝒳 x₀)
    (hφ_cd : ContDiffOn ℝ 1 (fun p : E × ℝ ↦ φ p.1 p.2) (𝒳 ×ˢ J))
    (hφ_pde : SolvesPeboPDE f h β φ 𝒳)
    (hζ : IsDynamicExtensionFrom β (fun τ ↦ h (X x₀ 0 τ)) ζ t₀)
    (ht₀ : 0 ≤ t₀) (ht₀_tc : t₀ ≤ t_c) (ht₂ : t_c < t₂) (ht₂t : t₂ ≤ t)
    (hφ_imm : ∀ τ ∈ Icc t_c t₂, IsCompactInjectiveImmersion (closure 𝒳) (fun y ↦ φ y τ))
    (hO_imm : IsCompactInjectiveImmersion (closure 𝒳) (fun y ↦ observabilityMap f h k y t_c))
    (hφL : IsLeftInverseOn φ φL 𝒳 (Icc t_c t)) :
    let θ := φ (X x₀ 0 t₀) t₀ - ζ t₀; θ ∈ feasibleParamInter φ 𝒳 ζ t_c t ∧
    peboCost h φL (fun τ ↦ h (X x₀ 0 τ)) ζ t_c t θ = 0 ∧ ∀ θ_hat ∈ feasibleParamInter φ 𝒳 ζ t_c t,
      0 ≤ peboCost h φL (fun τ ↦ h (X x₀ 0 τ)) ζ t_c t θ_hat ∧
      (peboCost h φL (fun τ ↦ h (X x₀ 0 τ)) ζ t_c t θ_hat = 0 ↔ θ_hat = θ) :=
  peboCost_unique_minimizer_of_integrable_from hf hh h𝒳_open hJ_open hJ_conv hJ_nonneg hX h𝒳
    hx₀ hfb hφ_cd hφ_pde hζ ht₀ ht₀_tc ht₂ ht₂t hφ_imm hO_imm hφL fun _ hθ_hat ↦
      intervalIntegrable_peboCost_of_open_injOn h𝒳_open h𝒳 hh.continuous hJ_nonneg hX hx₀ hfb
        hφ_cd.continuousOn hφ_pde hζ ht₀ ht₀_tc (ht₂.le.trans ht₂t) hφL hθ_hat

/-- Unique global minimizer of the PEBO cost functional `peboCost ... ζ` on `Θ(t)` on a
bounded open set `𝒳` (`t₀ = 0`), without requiring continuity of `φL` or injectivity on
`closure 𝒳`. -/
theorem peboCost_unique_minimizer_of_open
    {E F Z : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    {k : ℕ} {f : E → ℝ → E} {h : E → F} {X : E → ℝ → ℝ → E}
    {𝒳 : Set E} {J : Set ℝ} {x₀ : E} {β : F → ℝ → Z} {φ : E → ℝ → Z}
    {φL : Z → ℝ → E} {ζ : ℝ → Z} {t_c t₂ t : ℝ}
    (hf : ContDiff ℝ (k + 1) (fun p : E × ℝ ↦ f p.1 p.2))
    (hh : ContDiff ℝ (k + 1) h)
    (h𝒳_open : IsOpen 𝒳) (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J)
    (hJ_nonneg : Set.Ici (0 : ℝ) ⊆ J) (hX : IsFlowOn f X 𝒳 J)
    (h𝒳 : Bornology.IsBounded 𝒳)
    (hx₀ : x₀ ∈ 𝒳)
    (hfb : IsForwardBoundedIn X 𝒳 x₀)
    (hφ_cd : ContDiffOn ℝ 1 (fun p : E × ℝ ↦ φ p.1 p.2) (𝒳 ×ˢ J))
    (hφ_pde : SolvesPeboPDE f h β φ 𝒳)
    (hζ : IsDynamicExtension β (fun τ ↦ h (X x₀ 0 τ)) ζ)
    (ht_c : 0 ≤ t_c) (ht₂ : t_c < t₂) (ht₂t : t₂ ≤ t)
    (hφ_imm : ∀ τ ∈ Icc t_c t₂, IsCompactInjectiveImmersion (closure 𝒳) (fun y ↦ φ y τ))
    (hO_imm : IsCompactInjectiveImmersion (closure 𝒳) (fun y ↦ observabilityMap f h k y t_c))
    (hφL : IsLeftInverseOn φ φL 𝒳 (Icc t_c t)) :
    let θ := φ x₀ 0 - ζ 0; θ ∈ feasibleParamInter φ 𝒳 ζ t_c t ∧
    peboCost h φL (fun τ ↦ h (X x₀ 0 τ)) ζ t_c t θ = 0 ∧ ∀ θ_hat ∈ feasibleParamInter φ 𝒳 ζ t_c t,
      0 ≤ peboCost h φL (fun τ ↦ h (X x₀ 0 τ)) ζ t_c t θ_hat ∧
      (peboCost h φL (fun τ ↦ h (X x₀ 0 τ)) ζ t_c t θ_hat = 0 ↔ θ_hat = θ) := by
  simpa [hX.init hx₀ (hJ_nonneg le_rfl)] using
    peboCost_unique_minimizer_of_open_from hf hh h𝒳_open hJ_open hJ_conv hJ_nonneg hX h𝒳
      hx₀ hfb hφ_cd hφ_pde (isDynamicExtensionFrom_zero_iff.2 hζ) le_rfl ht_c ht₂ ht₂t
      hφ_imm hO_imm hφL

/-- Unique global minimizer of `peboCost ... ζ` on `Θ(t)` on a bounded open set `𝒳` (`t₀ = 0`)
given a left inverse `φL` on `𝒳 × [t_c, t]` (alias of `peboCost_unique_minimizer_of_open`). -/
theorem peboCost_unique_minimizer_of_injOn
    {E F Z : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    {k : ℕ} {f : E → ℝ → E} {h : E → F} {X : E → ℝ → ℝ → E}
    {𝒳 : Set E} {J : Set ℝ} {x₀ : E} {β : F → ℝ → Z} {φ : E → ℝ → Z}
    {φL : Z → ℝ → E} {ζ : ℝ → Z} {t_c t₂ t : ℝ}
    (hf : ContDiff ℝ (k + 1) (fun p : E × ℝ ↦ f p.1 p.2))
    (hh : ContDiff ℝ (k + 1) h)
    (h𝒳_open : IsOpen 𝒳) (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J)
    (hJ_nonneg : Set.Ici (0 : ℝ) ⊆ J) (hX : IsFlowOn f X 𝒳 J)
    (h𝒳 : Bornology.IsBounded 𝒳)
    (hx₀ : x₀ ∈ 𝒳)
    (hfb : IsForwardBoundedIn X 𝒳 x₀)
    (hφ_cd : ContDiffOn ℝ 1 (fun p : E × ℝ ↦ φ p.1 p.2) (𝒳 ×ˢ J))
    (hφ_pde : SolvesPeboPDE f h β φ 𝒳)
    (hζ : IsDynamicExtension β (fun τ ↦ h (X x₀ 0 τ)) ζ)
    (ht_c : 0 ≤ t_c) (ht₂ : t_c < t₂) (ht₂t : t₂ ≤ t)
    (hφ_imm : ∀ τ ∈ Icc t_c t₂, IsCompactInjectiveImmersion (closure 𝒳) (fun y ↦ φ y τ))
    (hO_imm : IsCompactInjectiveImmersion (closure 𝒳) (fun y ↦ observabilityMap f h k y t_c))
    (hφL : IsLeftInverseOn φ φL 𝒳 (Icc t_c t)) :
    let θ := φ x₀ 0 - ζ 0; θ ∈ feasibleParamInter φ 𝒳 ζ t_c t ∧
    peboCost h φL (fun τ ↦ h (X x₀ 0 τ)) ζ t_c t θ = 0 ∧ ∀ θ_hat ∈ feasibleParamInter φ 𝒳 ζ t_c t,
      0 ≤ peboCost h φL (fun τ ↦ h (X x₀ 0 τ)) ζ t_c t θ_hat ∧
      (peboCost h φL (fun τ ↦ h (X x₀ 0 τ)) ζ t_c t θ_hat = 0 ↔ θ_hat = θ) :=
  peboCost_unique_minimizer_of_open hf hh h𝒳_open hJ_open hJ_conv hJ_nonneg hX h𝒳 hx₀ hfb hφ_cd
    hφ_pde hζ ht_c ht₂ ht₂t hφ_imm hO_imm hφL

end CostAndIdentifiability

end Papers.arxiv_2603_09076

end
