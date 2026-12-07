module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongchun Bi, Jun Zheng, Guchuan Zhu, Jiye
   Zhang, "Robust synchronization for multi-agent systems governed by PDEs with observable and
   unobservable disturbances", arXiv:2605.19992 (v1), https://arxiv.org/abs/2605.19992. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.Duhamel
public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2605_19992.SemigroupResolvent
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.Dissipative.Basic
public import TauCeti.Analysis.Semigroups.Generation.LimitSemigroup
public import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
import TauCeti.Analysis.Semigroups.Generator.Closed
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Hilbert Sobolev Semigroups, Pazy $C^1_t$ Duhamel Theory, and Classical-to-$L^2$ Bridges

Constructs the genuine $L^2(0, 1)$ Hilbert-space operator generators, $m$-dissipativity,
Lumer–Phillips `ContractionSemigroup`s, Pazy Ch. 4 Theorem 2.4 $C^1_t$ inhomogeneous classical
solvability, and classical-to-$L^2$ IBP bridges (`arXiv:2605.19992v1`, Sec. 4.1–4.2).
-/

public section
noncomputable section
open Filter MeasureTheory Set TopologicalSpace TauCeti.Semigroups
open scoped ENNReal InnerProductSpace NNReal Topology
namespace Papers.arxiv_2605_19992
open TauCeti (W1p W1p0 Wkp)

/-! ### Section 1: Canonical Hilbert $L^2$, $H^1$, $V_{DR}$, and $H^2$ spaces on $(0, 1)$ -/

/-- Open spatial interval $(0, 1) \subseteq \mathbb{R}$. -/
abbrev interval01 : Opens ℝ := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
local instance instIsFiniteMeasureInterval01 :
    IsFiniteMeasure (volume.restrict (interval01 : Set ℝ)) := ⟨by simp⟩
/-- The Hilbert space $L^2(0, 1)$ over the unit interval. -/
abbrev ScalarL2 : Type := Lp ℝ 2 (volume.restrict (interval01 : Set ℝ))
/-- The Sobolev space $H^1(0, 1) = W^{1,2}(0, 1)$. -/
abbrev SobolevH101 : Type := W1p volume interval01 2
/-- The second-order Sobolev space $H^2(0, 1) = W^{2,2}(0, 1)$. -/
abbrev SobolevH201 : Type := Wkp volume interval01 2 2
/-- The coupled agent state Hilbert space $X = (L^2(0, 1))^N$. -/
abbrev StateSpaceL2 (N : ℕ) : Type := PiLp 2 (fun _ : Fin N ↦ ScalarL2)

/-- Continuous left-endpoint trace $u \mapsto u(0)$ on $H^1(0, 1)$. -/
def evalZeroL : SobolevH101 →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ (⟨0, left_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1)).comp
    (W1p.intervalRepresentativeL (p := 2) zero_lt_one)
/-- Continuous right-endpoint trace $u \mapsto u(1)$ on $H^1(0, 1)$. -/
def evalOneL : SobolevH101 →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ (⟨1, right_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1)).comp
    (W1p.intervalRepresentativeL (p := 2) zero_lt_one)
theorem evalZeroL_apply (u : SobolevH101) : evalZeroL u =
    W1p.intervalRepresentativeL (p := 2) zero_lt_one u ⟨0, left_mem_Icc.2 zero_le_one⟩ := by
  unfold evalZeroL; rfl
theorem evalOneL_apply (u : SobolevH101) : evalOneL u =
    W1p.intervalRepresentativeL (p := 2) zero_lt_one u ⟨1, right_mem_Icc.2 zero_le_one⟩ := by
  unfold evalOneL; rfl
theorem intervalTraceL_01 (u : SobolevH101) : W1p.intervalTraceL (p := 2) zero_lt_one u =
    (evalZeroL u, evalOneL u) := by rw [W1p.intervalTraceL_apply]; rfl

/-- Closed submodule $V_{DR} := \{u \in H^1(0, 1) : u(0) = 0\}$. -/
@[expose] def VDRSubmodule : Submodule ℝ SobolevH101 := LinearMap.ker evalZeroL.toLinearMap
theorem isClosed_V_DRSubmodule : IsClosed (VDRSubmodule : Set SobolevH101) :=
  evalZeroL.isClosed_ker
/-- The Hilbert subspace $V_{DR} = \{u \in H^1(0, 1) : u(0) = 0\}$. -/
abbrev VDR : Type := VDRSubmodule
instance instCompleteSpaceV_DR : CompleteSpace VDR :=
  isClosed_V_DRSubmodule.isComplete.completeSpace_coe
theorem evalZeroL_of_mem_V_DR (u : VDR) : evalZeroL u.1 = 0 := LinearMap.mem_ker.mp u.2
/-- The coupled $N$-fold product Hilbert space $V_{DR}^N$. -/
abbrev StateSpaceVDR (N : ℕ) : Type := PiLp 2 (fun _ : Fin N ↦ VDR)

/-- Canonical continuous inclusion $V_{DR} \hookrightarrow L^2(0, 1)$. -/
def valDRL : VDR →L[ℝ] ScalarL2 :=
  (W1p.valueL (mu := volume) (Omega := interval01) (p := 2)).comp VDRSubmodule.subtypeL
/-- Weak spatial derivative $V_{DR} \to L^2(0, 1)$. -/
def gradDRL : VDR →L[ℝ] ScalarL2 :=
  (W1p.gradientL (mu := volume) (Omega := interval01) (p := 2)).comp VDRSubmodule.subtypeL
/-- Continuous right-endpoint trace $u \mapsto u(1)$ restricted to $V_{DR}$. -/
def evalOneDRL : VDR →L[ℝ] ℝ := evalOneL.comp VDRSubmodule.subtypeL
@[simp] theorem valDRL_apply (u : VDR) : valDRL u = W1p.value u.1 := W1p.valueL_apply u.1
@[simp] theorem gradDRL_apply (u : VDR) : gradDRL u = W1p.gradient u.1 := W1p.gradientL_apply u.1
@[simp] theorem evalOneDRL_apply (u : VDR) : evalOneDRL u = evalOneL u.1 := by
  unfold evalOneDRL; rfl
theorem valDRL_injective : Function.Injective valDRL := fun _ _ h ↦
  Subtype.ext (W1p.ext_value (by simpa using h))

/-- Coordinate projection $V_{DR}^N \to V_{DR}$. -/
def projVDR (N : ℕ) (i : Fin N) : StateSpaceVDR N →L[ℝ] VDR := LinearMap.mkContinuous
  { toFun := fun Φ ↦ Φ i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1 fun Φ ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖Φ j‖) (Finset.mem_univ i)
@[simp] theorem projV_DR_apply {N : ℕ} (i : Fin N) (Φ : StateSpaceVDR N) :
    projVDR N i Φ = Φ i := by unfold projVDR; rfl
/-- Canonical continuous inclusion $V_{DR}^N \hookrightarrow (L^2(0, 1))^N$. -/
def stateValL (N : ℕ) : StateSpaceVDR N →L[ℝ] StateSpaceL2 N := LinearMap.mkContinuous
  { toFun := fun Φ ↦ WithLp.toLp 2 (fun i ↦ valDRL (Φ i))
    map_add' := fun _ _ ↦ PiLp.ext fun _ ↦ map_add valDRL _ _
    map_smul' := fun c _ ↦ PiLp.ext fun _ ↦ map_smul valDRL c _ } 1 fun Φ ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2]; exact Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _)
      (by simpa [valDRL_apply] using W1p.norm_value_le (Φ i).1) 2
@[simp] theorem stateValL_apply {N : ℕ} (Φ : StateSpaceVDR N) (i : Fin N) :
    stateValL N Φ i = valDRL (Φ i) := by unfold stateValL; rfl
theorem stateValL_injective (N : ℕ) : Function.Injective (stateValL N) := fun _ _ h ↦
  PiLp.ext fun i ↦ valDRL_injective <| by simpa using congrArg (fun z : StateSpaceL2 N ↦ z i) h

theorem denseRange_valueL_01 :
    DenseRange (W1p.valueL (mu := volume) (Omega := interval01) (p := 2)) :=
  (W1p0.denseRange_valueL_two (mu := volume) (Omega := interval01)).mono <| by
    rintro _ ⟨w, rfl⟩; exact ⟨w.1, by rw [W1p.valueL_apply, W1p0.valueL_apply]⟩
theorem denseRange_valDRL : DenseRange valDRL :=
  (W1p0.denseRange_valueL_two (mu := volume) (Omega := interval01)).mono <| by
    rintro _ ⟨w, rfl⟩
    have htr := W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one w.2
    exact ⟨⟨w.1, LinearMap.mem_ker.mpr (congrArg Prod.fst (intervalTraceL_01 w.1 ▸ htr))⟩,
      by rw [valDRL_apply, W1p0.valueL_apply]⟩
theorem denseRange_stateValL (N : ℕ) : DenseRange (stateValL N) := by
  rw [DenseRange, show Set.range (stateValL N) = (LinearMap.range (stateValL N :
    StateSpaceVDR N →ₗ[ℝ] StateSpaceL2 N) : Set (StateSpaceL2 N)) from rfl,
    Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]; intro g hg
  refine PiLp.ext fun i ↦ inner_self_eq_zero.mp <| denseRange_valDRL.induction_on
    (p := fun y ↦ ⟪g i, y⟫_ℝ = 0) (g i) (isClosed_eq (continuous_const.inner continuous_id)
      continuous_const) fun v ↦ ?_
  have h0 : ⟪stateValL N (WithLp.toLp 2 (Pi.single i v)), g⟫_ℝ = 0 := hg _ ⟨_, rfl⟩
  rw [PiLp.inner_apply, Finset.sum_eq_single i (fun j _ hji ↦ by rw [stateValL_apply,
      WithLp.ofLp_toLp, Pi.single_eq_of_ne hji, map_zero, inner_zero_left]) (fun h ↦ absurd
      (Finset.mem_univ i) h)] at h0; simpa [real_inner_comm] using h0

/-- Membership in $L^2(0, 1)$ for functions continuous on $[0, 1]$. -/
theorem memLp_of_continuousOn_Icc {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    MemLp f 2 (volume.restrict (interval01 : Set ℝ)) :=
  let ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  MemLp.of_bound ((hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) C
    (ae_restrict_mem measurableSet_Ioo |>.mono fun x hx ↦ hC x (Ioo_subset_Icc_self hx))
/-- Embeds an $L^2(0, 1)$ function $f : \mathbb{R} \to \mathbb{R}$ into `ScalarL2` (and defaults
to $0$ otherwise). -/
def toScalarL2 (f : ℝ → ℝ) : ScalarL2 := by
  classical exact if h : MemLp f 2 (volume.restrict (interval01 : Set ℝ)) then h.toLp f else 0
theorem toScalarL2_of_memLp {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (interval01 : Set ℝ))) : toScalarL2 f = hf.toLp f := by
  classical rw [toScalarL2]; split_ifs with h' <;> [rfl; exact absurd hf h']
theorem toScalarL2_ae_eq {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    (toScalarL2 f : ℝ → ℝ) =ᵐ[volume.restrict (interval01 : Set ℝ)] f :=
  let h := memLp_of_continuousOn_Icc hf; (toScalarL2_of_memLp h).symm ▸ h.coeFn_toLp
theorem toScalarL2_eq_of_eqOn_Ioo_right {f g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1))
    (hfg : Set.EqOn f g (Ioo 0 1)) : toScalarL2 f = toScalarL2 g := by
  have hmem_g := memLp_of_continuousOn_Icc hg
  have hae : f =ᵐ[volume.restrict (interval01 : Set ℝ)] g :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hx ↦ hfg hx
  have hmem_f : MemLp f 2 (volume.restrict (interval01 : Set ℝ)) := hmem_g.ae_eq hae.symm
  rw [toScalarL2_of_memLp hmem_f, toScalarL2_of_memLp hmem_g]
  exact Lp.ext (hmem_f.coeFn_toLp.trans (hae.trans hmem_g.coeFn_toLp.symm))
theorem toScalarL2_sub {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    : toScalarL2 (fun x ↦ f x - g x) = toScalarL2 f - toScalarL2 g := Lp.ext <|
  (toScalarL2_ae_eq (hf.sub hg)).trans <|
    ((toScalarL2_ae_eq hf).sub (toScalarL2_ae_eq hg)).symm.trans (Lp.coeFn_sub _ _).symm
theorem toScalarL2_smul (c : ℝ) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) : toScalarL2
    (fun x ↦ c * f x) = c • toScalarL2 f := Lp.ext <| (toScalarL2_ae_eq (hf.const_smul c)).trans
  (((toScalarL2_ae_eq hf).const_smul c).symm.trans (Lp.coeFn_smul _ _).symm)
theorem toScalarL2_injective_continuousOn {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) (h : toScalarL2 f = toScalarL2 g) :
    ∀ x ∈ Icc (0 : ℝ) 1, f x = g x :=
  (Measure.eqOn_open_of_ae_eq ((toScalarL2_ae_eq hf).symm.trans (h ▸ toScalarL2_ae_eq hg))
    isOpen_Ioo (hf.mono Ioo_subset_Icc_self) (hg.mono Ioo_subset_Icc_self)).of_subset_closure
    hf hg Ioo_subset_Icc_self (by simp [closure_Ioo zero_ne_one])
/-- Embeds an $N$-tuple of functions $\Phi : \mathrm{Fin}\;N \to \mathbb{R} \to \mathbb{R}$ into
`StateSpaceL2 N`. -/
def toStateSpaceL2 {N : ℕ} (Φ : Fin N → ℝ → ℝ) : StateSpaceL2 N :=
  WithLp.toLp 2 (fun i ↦ toScalarL2 (Φ i))
@[simp] theorem toStateSpaceL2_apply {N : ℕ} (Φ : Fin N → ℝ → ℝ) (i : Fin N) :
    toStateSpaceL2 Φ i = toScalarL2 (Φ i) := by unfold toStateSpaceL2; rfl
theorem toStateSpaceL2_injective_continuousOn {N : ℕ} {Φ Ψ : Fin N → ℝ → ℝ}
    (hΦ : ∀ i, ContinuousOn (Φ i) (Icc 0 1)) (hΨ : ∀ i, ContinuousOn (Ψ i) (Icc 0 1))
    (h : toStateSpaceL2 Φ = toStateSpaceL2 Ψ) (i : Fin N) :
    ∀ x ∈ Icc (0 : ℝ) 1, Φ i x = Ψ i x :=
  toScalarL2_injective_continuousOn (hΦ i) (hΨ i) (congrArg (fun z : StateSpaceL2 N ↦ z i) h)

/-! ### Section 2: Unified coercive-form generator constructor and the three operators -/

section CoerciveFormGenerator
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
section
variable (ι : V →L[ℝ] H) {a : V →L[ℝ] V →L[ℝ] ℝ} (ha : IsCoercive a)
/-- Lax–Milgram weak solution map `H →L[ℝ] V` solving `a u v = ⟪g, ι v⟫` for all `v : V`. -/
def weakSolOfForm : H →L[ℝ] V :=
  ha.solutionOfFunctional.comp (((ContinuousLinearMap.compL ℝ V H ℝ).flip ι).comp (innerSL ℝ))
theorem apply_weakSolOfForm (g : H) (v : V) : a (weakSolOfForm ι ha g) v = ⟪g, ι v⟫_ℝ := by
  simp [weakSolOfForm]
theorem eq_weakSolOfForm {g : H} {u : V} (hu : ∀ v : V, a u v = ⟪g, ι v⟫_ℝ) :
    u = weakSolOfForm ι ha g := ha.eq_solutionOfFunctional fun v ↦ by simpa using hu v
private lemma weakSolOfForm_eq_zero {g : H}
    (h0 : a (weakSolOfForm ι ha g) (weakSolOfForm ι ha g) = 0) : weakSolOfForm ι ha g = 0 :=
  let ⟨_, _, hc⟩ := ha; norm_eq_zero.mp <| sq_eq_zero_iff.mp <| le_antisymm
    (by nlinarith [hc (weakSolOfForm ι ha g), sq_nonneg ‖weakSolOfForm ι ha g‖]) (sq_nonneg _)
/-- Resolvent map `R(1) : H →L[ℝ] H` and inverse-shift generator `opOfForm`. -/
def resolventOfForm : H →L[ℝ] H := ι.comp (weakSolOfForm ι ha)
@[simp] theorem resolventOfForm_apply (g : H) :
    resolventOfForm ι ha g = ι (weakSolOfForm ι ha g) := by unfold resolventOfForm; rfl
theorem resolventOfForm_injective (hι : DenseRange ι) :
    Function.Injective (resolventOfForm ι ha) := by
  rw [injective_iff_map_eq_zero]; intro g hg
  have hu0 := weakSolOfForm_eq_zero ι ha <| by
    rw [apply_weakSolOfForm, ← resolventOfForm_apply, hg, inner_zero_right]
  exact inner_self_eq_zero.mp (hι.induction_on (p := fun y ↦ ⟪g, y⟫_ℝ = 0) g
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const) fun v ↦ by
      rw [← apply_weakSolOfForm ι ha g v, hu0, map_zero, zero_apply])
end
section
variable (ι : V →L[ℝ] H) (hι : DenseRange ι) {a : V →L[ℝ] V →L[ℝ] ℝ} (ha : IsCoercive a)
/-- Closed $m$-dissipative linear operator $A = I - R(1)^{-1}$ generated by a coercive form. -/
def opOfForm : H →ₗ.[ℝ] H where
  domain := LinearMap.range (resolventOfForm ι ha).toLinearMap
  toFun := (LinearMap.range (resolventOfForm ι ha).toLinearMap).subtype - (LinearEquiv.ofInjective
    (resolventOfForm ι ha).toLinearMap (resolventOfForm_injective ι ha hι)).symm.toLinearMap
theorem resolventOfForm_mem_domain (g : H) : resolventOfForm ι ha g ∈ (opOfForm ι hι ha).domain :=
  ⟨g, rfl⟩
theorem opOfForm_apply_resolvent (g : H) :
    opOfForm ι hι ha ⟨resolventOfForm ι ha g, resolventOfForm_mem_domain ι hι ha g⟩ =
      resolventOfForm ι ha g - g :=
  congrArg (resolventOfForm ι ha g - ·) <| resolventOfForm_injective ι ha hι <|
    LinearEquiv.ofInjective_symm_apply _ _
theorem mem_opOfForm_domain_of_form {uV : V} {f : H} (hu : ∀ v : V, a uV v = ⟪ι uV - f, ι v⟫_ℝ) :
    ∃ hmem : ι uV ∈ (opOfForm ι hι ha).domain, opOfForm ι hι ha ⟨ι uV, hmem⟩ = f := by
  have him : ι uV = resolventOfForm ι ha (ι uV - f) := congrArg ι (eq_weakSolOfForm ι ha hu)
  refine ⟨him ▸ resolventOfForm_mem_domain ι hι ha _, ?_⟩
  rw [show (⟨ι uV, him ▸ resolventOfForm_mem_domain ι hι ha _⟩ : (opOfForm ι hι ha).domain) =
    ⟨_, resolventOfForm_mem_domain ι hι ha _⟩ from Subtype.ext him, opOfForm_apply_resolvent,
    ← him]; abel
theorem exists_weakSol_of_mem_opOfForm_domain (u : (opOfForm ι hι ha).domain) :
    ∃ uV : V, ι uV = (u : H) ∧ ∀ v : V, a uV v = ⟪(u : H) - opOfForm ι hι ha u, ι v⟫_ℝ := by
  rcases u with ⟨u, hu⟩; obtain ⟨g, rfl⟩ : ∃ g, resolventOfForm ι ha g = u := hu
  exact ⟨weakSolOfForm ι ha g, rfl, fun v ↦ by
    rw [opOfForm_apply_resolvent, sub_sub_cancel, apply_weakSolOfForm]⟩
theorem opOfForm_resolvent_one : LinearPMap.resolvent (opOfForm ι hι ha) 1 = resolventOfForm ι ha :=
  LinearPMap.resolvent_eq_of_isResolventAt ⟨resolventOfForm_mem_domain ι hι ha,
    fun _ ↦ by rw [one_smul, opOfForm_apply_resolvent, sub_sub_cancel], fun ⟨_, hu⟩ ↦ by
      obtain ⟨g, rfl⟩ : ∃ g, resolventOfForm ι ha g = _ := hu
      rw [one_smul, opOfForm_apply_resolvent, sub_sub_cancel]⟩
theorem dense_opOfForm_domain [CompleteSpace H] : Dense ((opOfForm ι hι ha).domain : Set H) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]; intro g hg
  have hu0 := weakSolOfForm_eq_zero ι ha <| by
    rw [apply_weakSolOfForm, real_inner_comm]; exact hg _ ⟨g, rfl⟩
  exact resolventOfForm_injective ι ha hι (by rw [resolventOfForm_apply, hu0, map_zero, map_zero])
end
section
variable {ι : V →L[ℝ] H} {hι : DenseRange ι} {a : V →L[ℝ] V →L[ℝ] ℝ} {ha : IsCoercive a}
theorem isMDissipative_opOfForm (hbound : ∀ v : V, ‖ι v‖ ^ 2 ≤ a v v) :
    IsMDissipative (opOfForm ι hι ha) := by
  refine IsDissipative.isMDissipative (lambda := 1) ?_ one_pos fun g ↦ ⟨⟨resolventOfForm ι ha g,
    resolventOfForm_mem_domain ι hι ha g⟩, by dsimp only; rw [one_smul, opOfForm_apply_resolvent,
      sub_sub_cancel]⟩
  rw [isDissipative_iff_real_inner_nonpos]; intro u
  obtain ⟨uV, huV, hweak⟩ := exists_weakSol_of_mem_opOfForm_domain ι hι ha u
  have hdiag := hweak uV; rw [← huV, inner_sub_left, real_inner_self_eq_norm_sq] at hdiag
  rw [← huV]; linarith [hbound uV]
variable [CompleteSpace H]
/-- Contraction semigroup on `H` generated by `opOfForm ι hι ha` via Lumer–Phillips. -/
def semigroupOfForm (hι : DenseRange ι) (ha : IsCoercive a)
    (hbound : ∀ v : V, ‖ι v‖ ^ 2 ≤ a v v) : ContractionSemigroup H :=
  IsMDissipative.yosidaLimitSemigroup
    (isMDissipative_opOfForm hbound) (dense_opOfForm_domain ι hι ha)
theorem semigroupOfForm_generator (hι : DenseRange ι) (ha : IsCoercive a)
    (hbound : ∀ v : V, ‖ι v‖ ^ 2 ≤ a v v) :
    (semigroupOfForm hι ha hbound).toStronglyContinuousSemigroup.generator = opOfForm ι hι ha :=
  IsMDissipative.yosidaLimitSemigroup_generator
    (isMDissipative_opOfForm hbound) (dense_opOfForm_domain ι hι ha)
theorem semigroupOfForm_resolvent_one (hι : DenseRange ι) (ha : IsCoercive a)
    (hbound : ∀ v : V, ‖ι v‖ ^ 2 ≤ a v v) :
    (semigroupOfForm hι ha hbound).resolvent 1 one_pos = resolventOfForm ι ha := by
  rw [← (semigroupOfForm hι ha hbound).generator_resolvent_eq one_pos,
    semigroupOfForm_generator, opOfForm_resolvent_one]
end
end CoerciveFormGenerator

/-! #### Instantiations: `opObsL2`/`semigroupObs`, `opRefL2`/`semigroupRef`, `opAL2`/`semigroupA` -/

/-- Shifted bilinear form and generator $\hat{\mathcal{A}}$ on $H^1(0, 1)$. -/
def formObs {N : ℕ} (P : MASParams N) (lam0 : ℝ) : SobolevH101 →L[ℝ] SobolevH101 →L[ℝ] ℝ :=
  let vL := W1p.valueL (mu := volume) (Omega := interval01) (p := 2)
  let gL := W1p.gradientL (mu := volume) (Omega := interval01) (p := 2)
  P.α • (innerSL ℝ (E := ScalarL2)).bilinearComp gL gL + (P.lam + lam0) •
    (innerSL ℝ (E := ScalarL2)).bilinearComp vL vL +
    (P.α * P.l) • (innerSL ℝ (E := ℝ)).bilinearComp evalOneL evalOneL
@[simp] theorem formObs_apply {N : ℕ} (P : MASParams N) (lam0 : ℝ) (u v : SobolevH101) :
    formObs P lam0 u v = P.α * ⟪W1p.gradient u, W1p.gradient v⟫_ℝ +
      (P.lam + lam0) * ⟪W1p.value u, W1p.value v⟫_ℝ + P.α * P.l * (evalOneL u * evalOneL v) := by
  simp [formObs, real_inner_comm (W1p.gradient v), real_inner_comm (W1p.value v),
    mul_comm (evalOneL u)]
theorem isCoercive_formObs {N : ℕ} (P : MASParams N) {lam0 : ℝ} (hlam0 : 0 ≤ lam0) :
    IsCoercive (formObs P lam0) := ⟨min P.α P.lam, lt_min P.α_pos P.lam_pos, fun u ↦ by
  rw [formObs_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, mul_assoc, ← sq,
    W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u]
  nlinarith [min_le_left P.α P.lam, min_le_right P.α P.lam, sq_nonneg ‖W1p.gradient u‖,
    sq_nonneg ‖W1p.value u‖, mul_nonneg (mul_nonneg P.α_pos.le P.l_pos.le)
      (mul_self_nonneg (evalOneL u))]⟩
theorem norm_value_sq_le_formObs_one {N : ℕ} (P : MASParams N) (u : SobolevH101) :
    ‖W1p.valueL (mu := volume) (Omega := interval01) (p := 2) u‖ ^ 2 ≤ formObs P 1 u u := by
  rw [W1p.valueL_apply, formObs_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  nlinarith [P.lam_pos, sq_nonneg ‖W1p.value u‖, mul_nonneg P.α_pos.le (sq_nonneg ‖W1p.gradient u‖),
    mul_nonneg (mul_nonneg P.α_pos.le P.l_pos.le) (mul_self_nonneg (evalOneL u))]
/-- The $L^2(0, 1)$ generator $\hat{\mathcal{A}}$ for the scalar Neumann–Robin observer error
problem. -/
def opObsL2 {N : ℕ} (P : MASParams N) : ScalarL2 →ₗ.[ℝ] ScalarL2 :=
  opOfForm _ denseRange_valueL_01 (isCoercive_formObs P zero_le_one)
theorem dense_opObsL2_domain {N : ℕ} (P : MASParams N) :
    Dense ((opObsL2 P).domain : Set ScalarL2) :=
  dense_opOfForm_domain _ denseRange_valueL_01 (isCoercive_formObs P zero_le_one)
theorem isMDissipative_opObsL2 {N : ℕ} (P : MASParams N) : IsMDissipative (opObsL2 P) :=
  isMDissipative_opOfForm (norm_value_sq_le_formObs_one P)
/-- The contraction semigroup on $L^2(0, 1)$ generated by `opObsL2 P`. -/
def semigroupObs {N : ℕ} (P : MASParams N) : ContractionSemigroup ScalarL2 :=
  semigroupOfForm denseRange_valueL_01 (isCoercive_formObs P zero_le_one)
    (norm_value_sq_le_formObs_one P)
@[simp] theorem semigroupObs_generator {N : ℕ} (P : MASParams N) :
    (semigroupObs P).toStronglyContinuousSemigroup.generator = opObsL2 P := by
  unfold semigroupObs opObsL2; exact semigroupOfForm_generator _ _ _
theorem mem_opObsL2_domain_of_formObs {N : ℕ} (P : MASParams N) {uV : SobolevH101}
    {f : ScalarL2} (hu : ∀ Ψ, formObs P 1 uV Ψ =
      ⟪W1p.valueL (mu := volume) (Omega := interval01) (p := 2) uV - f,
        W1p.valueL (mu := volume) (Omega := interval01) (p := 2) Ψ⟫_ℝ) :
    ∃ hmem : W1p.valueL (mu := volume) (Omega := interval01) (p := 2) uV ∈ (opObsL2 P).domain,
      opObsL2 P ⟨_, hmem⟩ = f :=
  mem_opOfForm_domain_of_form _ denseRange_valueL_01 _ hu
theorem exists_h1_of_mem_opObsL2_domain {N : ℕ} (P : MASParams N) (u : (opObsL2 P).domain) :
    ∃ uH : SobolevH101,
      W1p.valueL (mu := volume) (Omega := interval01) (p := 2) uH = (u : ScalarL2) ∧
      ∀ Ψ, formObs P 1 uH Ψ = ⟪(u : ScalarL2) - opObsL2 P u,
        W1p.valueL (mu := volume) (Omega := interval01) (p := 2) Ψ⟫_ℝ :=
  exists_weakSol_of_mem_opOfForm_domain _ denseRange_valueL_01 _ u

/-- Shifted bilinear form and generator $\mathcal{A}_{\mathrm{ref}}$ on $V_{DR}$. -/
def formRef {N : ℕ} (P : MASParams N) (lam0 : ℝ) : VDR →L[ℝ] VDR →L[ℝ] ℝ :=
  (formObs P lam0).bilinearComp VDRSubmodule.subtypeL VDRSubmodule.subtypeL
@[simp] theorem formRef_apply {N : ℕ} (P : MASParams N) (lam0 : ℝ) (u v : VDR) :
    formRef P lam0 u v = P.α * ⟪gradDRL u, gradDRL v⟫_ℝ + (P.lam + lam0) * ⟪valDRL u, valDRL v⟫_ℝ +
      P.α * P.l * (evalOneDRL u * evalOneDRL v) := by simp [formRef, formObs_apply]
theorem isCoercive_formRef {N : ℕ} (P : MASParams N) {lam0 : ℝ} (hlam0 : 0 ≤ lam0) :
    IsCoercive (formRef P lam0) :=
  let ⟨C, hC, hle⟩ := isCoercive_formObs P hlam0; ⟨C, hC, fun u ↦ hle u.1⟩
theorem norm_valDRL_sq_le_formRef_one {N : ℕ} (P : MASParams N) (u : VDR) :
    ‖valDRL u‖ ^ 2 ≤ formRef P 1 u u := by
  have h := norm_value_sq_le_formObs_one P u.1; rwa [W1p.valueL_apply, ← valDRL_apply] at h
/-- The $L^2(0, 1)$ generator $\mathcal{A}_{\mathrm{ref}}$ for the scalar Dirichlet–Robin
problem. -/
def opRefL2 {N : ℕ} (P : MASParams N) : ScalarL2 →ₗ.[ℝ] ScalarL2 :=
  opOfForm valDRL denseRange_valDRL (isCoercive_formRef P zero_le_one)
theorem dense_opRefL2_domain {N : ℕ} (P : MASParams N) :
    Dense ((opRefL2 P).domain : Set ScalarL2) :=
  dense_opOfForm_domain valDRL denseRange_valDRL (isCoercive_formRef P zero_le_one)
theorem isMDissipative_opRefL2 {N : ℕ} (P : MASParams N) : IsMDissipative (opRefL2 P) :=
  isMDissipative_opOfForm (norm_valDRL_sq_le_formRef_one P)
/-- The contraction semigroup on $L^2(0, 1)$ generated by `opRefL2 P`. -/
def semigroupRef {N : ℕ} (P : MASParams N) : ContractionSemigroup ScalarL2 :=
  semigroupOfForm denseRange_valDRL (isCoercive_formRef P zero_le_one)
    (norm_valDRL_sq_le_formRef_one P)
@[simp] theorem semigroupRef_generator {N : ℕ} (P : MASParams N) :
    (semigroupRef P).toStronglyContinuousSemigroup.generator = opRefL2 P := by
  unfold semigroupRef opRefL2; exact semigroupOfForm_generator _ _ _
theorem mem_opRefL2_domain_of_formRef {N : ℕ} (P : MASParams N) {uV : VDR} {f : ScalarL2}
    (hu : ∀ Ψ, formRef P 1 uV Ψ = ⟪valDRL uV - f, valDRL Ψ⟫_ℝ) :
    ∃ hmem : valDRL uV ∈ (opRefL2 P).domain, opRefL2 P ⟨valDRL uV, hmem⟩ = f :=
  mem_opOfForm_domain_of_form _ denseRange_valDRL _ hu
theorem exists_vdr_of_mem_opRefL2_domain {N : ℕ} (P : MASParams N) (u : (opRefL2 P).domain) :
    ∃ uDR : VDR, valDRL uDR = (u : ScalarL2) ∧
      ∀ Ψ, formRef P 1 uDR Ψ = ⟪(u : ScalarL2) - opRefL2 P u, valDRL Ψ⟫_ℝ :=
  exists_weakSol_of_mem_opOfForm_domain _ denseRange_valDRL _ u

/-- Non-symmetric form on $V_{DR}^N$ associated with $-\mathcal{A} + \lambda_0 I$. -/
def formA {N : ℕ} [NeZero N] (P : MASParams N) (lam0 : ℝ) :
    StateSpaceVDR N →L[ℝ] StateSpaceVDR N →L[ℝ] ℝ :=
  ∑ i : Fin N, ((formRef P lam0).bilinearComp (projVDR N i) (projVDR N i) - (P.α * P.k i) •
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (evalOneDRL.comp (projVDR N (prevAgent i)))
      (evalOneDRL.comp (projVDR N i)))
@[simp] theorem formA_apply {N : ℕ} [NeZero N] (P : MASParams N) (lam0 : ℝ)
    (Φ Ψ : StateSpaceVDR N) : formA P lam0 Φ Ψ =
      P.α * (∑ i : Fin N, ⟪gradDRL (Φ i), gradDRL (Ψ i)⟫_ℝ) +
      (P.lam + lam0) * (∑ i : Fin N, ⟪valDRL (Φ i), valDRL (Ψ i)⟫_ℝ) + P.α * (∑ i : Fin N,
        (P.l * evalOneDRL (Φ i) - P.k i * evalOneDRL (Φ (prevAgent i))) * evalOneDRL (Ψ i)) := by
  simp only [formA, sum_apply, sub_apply, smul_apply, ContinuousLinearMap.bilinearComp_apply,
    projV_DR_apply, ContinuousLinearMap.comp_apply, formRef_apply, ContinuousLinearMap.mul_apply',
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring
private lemma formA_diag_lower_bound {N : ℕ} [NeZero N] (P : MASParams N) (lam0 : ℝ)
    (Φ : StateSpaceVDR N) : P.α * (∑ i : Fin N, ‖gradDRL (Φ i)‖ ^ 2) +
      (P.lam + lam0) * (∑ i : Fin N, ‖valDRL (Φ i)‖ ^ 2) ≤ formA P lam0 Φ Φ := by
  rw [formA_apply]; simp_rw [real_inner_self_eq_norm_sq]
  rw [show ∑ i : Fin N, (P.l * evalOneDRL (Φ i) - P.k i * evalOneDRL (Φ (prevAgent i))) *
      evalOneDRL (Φ i) = -∑ i : Fin N, (-P.l * evalOneDRL (Φ i) ^ 2 +
      P.k i * evalOneDRL (Φ (prevAgent i)) * evalOneDRL (Φ i)) by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring]
  linarith [mul_nonneg P.α_pos.le
    (neg_nonneg.mpr (cyclic_boundary_quadratic_nonpos P (fun i ↦ evalOneDRL (Φ i))))]
theorem isCoercive_formA {N : ℕ} [NeZero N] (P : MASParams N) {lam0 : ℝ} (hlam0 : 0 ≤ lam0) :
    IsCoercive (formA P lam0) := ⟨min P.α P.lam, lt_min P.α_pos P.lam_pos, fun Φ ↦ by
  have hnorm : ‖Φ‖ ^ 2 = (∑ i, ‖valDRL (Φ i)‖ ^ 2) + ∑ i, ‖gradDRL (Φ i)‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, ← Finset.sum_add_distrib]; simp_rw [valDRL_apply, gradDRL_apply]
    exact Finset.sum_congr rfl fun i _ ↦ W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (Φ i).1
  rw [mul_assoc, ← sq, hnorm]; refine le_trans ?_ (formA_diag_lower_bound P lam0 Φ)
  have h1 : 0 ≤ ∑ i : Fin N, ‖valDRL (Φ i)‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∑ i : Fin N, ‖gradDRL (Φ i)‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  nlinarith [min_le_left P.α P.lam, min_le_right P.α P.lam]⟩
theorem norm_stateValL_sq_le_formA_one {N : ℕ} [NeZero N] (P : MASParams N)
    (Φ : StateSpaceVDR N) : ‖stateValL N Φ‖ ^ 2 ≤ formA P 1 Φ Φ := by
  have hdiag := formA_diag_lower_bound P 1 Φ; rw [PiLp.norm_sq_eq_of_L2]; simp_rw [stateValL_apply]
  have h2 : 0 ≤ ∑ i : Fin N, ‖gradDRL (Φ i)‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h1 : 0 ≤ ∑ i : Fin N, ‖valDRL (Φ i)‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  nlinarith [P.lam_pos, mul_nonneg P.α_pos.le h2]

/-- Coupled $L^2(0, 1)^N$ spatial generator $\mathcal{A}$, contraction semigroup, and weak form. -/
def opAL2 {N : ℕ} [NeZero N] (P : MASParams N) : StateSpaceL2 N →ₗ.[ℝ] StateSpaceL2 N :=
  opOfForm (stateValL N) (denseRange_stateValL N) (isCoercive_formA P zero_le_one)
theorem dense_opAL2_domain {N : ℕ} [NeZero N] (P : MASParams N) :
    Dense ((opAL2 P).domain : Set (StateSpaceL2 N)) :=
  dense_opOfForm_domain (stateValL N) (denseRange_stateValL N) (isCoercive_formA P zero_le_one)
theorem isMDissipative_opAL2 {N : ℕ} [NeZero N] (P : MASParams N) : IsMDissipative (opAL2 P) :=
  isMDissipative_opOfForm (norm_stateValL_sq_le_formA_one P)
/-- The contraction semigroup on $(L^2(0, 1))^N$ generated by `opAL2 P`. -/
def semigroupA {N : ℕ} [NeZero N] (P : MASParams N) : ContractionSemigroup (StateSpaceL2 N) :=
  semigroupOfForm (denseRange_stateValL N) (isCoercive_formA P zero_le_one)
    (norm_stateValL_sq_le_formA_one P)
@[simp] theorem semigroupA_generator {N : ℕ} [NeZero N] (P : MASParams N) :
    (semigroupA P).toStronglyContinuousSemigroup.generator = opAL2 P := by
  unfold semigroupA opAL2; exact semigroupOfForm_generator _ _ _
@[simp] theorem semigroupA_resolvent_one {N : ℕ} [NeZero N] (P : MASParams N) :
    (semigroupA P).resolvent 1 one_pos =
      resolventOfForm (stateValL N) (isCoercive_formA P zero_le_one) := by
  unfold semigroupA; exact semigroupOfForm_resolvent_one _ _ _
theorem mem_opAL2_domain_of_formA {N : ℕ} [NeZero N] (P : MASParams N) {uV : StateSpaceVDR N}
    {f : StateSpaceL2 N} (hu : ∀ Ψ, formA P 1 uV Ψ = ⟪stateValL N uV - f, stateValL N Ψ⟫_ℝ) :
    ∃ hmem : stateValL N uV ∈ (opAL2 P).domain, opAL2 P ⟨stateValL N uV, hmem⟩ = f :=
  mem_opOfForm_domain_of_form _ (denseRange_stateValL N) _ hu
theorem exists_stateV_DR_of_mem_opAL2_domain {N : ℕ} [NeZero N] (P : MASParams N)
    (u : (opAL2 P).domain) : ∃ uV : StateSpaceVDR N, stateValL N uV = (u : StateSpaceL2 N) ∧
      ∀ Ψ, formA P 1 uV Ψ = ⟪(u : StateSpaceL2 N) - opAL2 P u, stateValL N Ψ⟫_ℝ :=
  exists_weakSol_of_mem_opOfForm_domain _ (denseRange_stateValL N) _ u
theorem opAL2_apply_of_formA {N : ℕ} [NeZero N] (P : MASParams N)
    {uV : StateSpaceVDR N} {g : StateSpaceL2 N}
    (hu : ∀ Ψ : StateSpaceVDR N, formA P 1 uV Ψ = ⟪g, stateValL N Ψ⟫_ℝ) :
    ∃ hmem : stateValL N uV ∈ (opAL2 P).domain,
      opAL2 P ⟨stateValL N uV, hmem⟩ = stateValL N uV - g :=
  mem_opAL2_domain_of_formA P fun Ψ ↦ by rw [sub_sub_cancel]; exact hu Ψ
theorem mem_opAL2_domain_iff_weak {N : ℕ} [NeZero N] (P : MASParams N) (uV : StateSpaceVDR N) :
    stateValL N uV ∈ (opAL2 P).domain ↔ ∃ g : StateSpaceL2 N, ∀ Ψ : StateSpaceVDR N,
      formA P 1 uV Ψ = ⟪g, stateValL N Ψ⟫_ℝ :=
  ⟨fun h ↦ let ⟨_, huV', hw⟩ := exists_stateV_DR_of_mem_opAL2_domain P ⟨_, h⟩
    stateValL_injective N huV' ▸ ⟨_, hw⟩, fun ⟨_, hg⟩ ↦ (opAL2_apply_of_formA P hg).1⟩

/-! ### Section 3: Pazy Ch. 4 Theorem 2.4 ($C^1_t$ inhomogeneous classical solvability) -/

private lemma integrableOn_Ioc_of_continuousOn_Icc {X : Type*} [NormedAddCommGroup X]
    {φ : ℝ → X} {t : ℝ} (hφ : ContinuousOn φ (Icc 0 t)) : IntegrableOn φ (Ioc 0 t) volume :=
  (hφ.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
private lemma integral_Ioc_sub_left {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a t : ℝ} (hat : a ≤ t) (F : ℝ → X) :
    (∫ r in Ioc a t, F (t - r)) = ∫ u in Ioc 0 (t - a), F u := by
  rw [← intervalIntegral.integral_of_le hat, intervalIntegral.integral_comp_sub_left F t,
    sub_self, intervalIntegral.integral_of_le (sub_nonneg.mpr hat)]
private lemma fubini_triangle_Ioc {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {G : ℝ → ℝ → X} {t : ℝ}
    (hG : ContinuousOn (Function.uncurry G) (Icc 0 t ×ˢ Icc 0 t)) :
    (∫ r in Ioc 0 t, ∫ s in Ioc 0 r, G r s) = ∫ s in Ioc 0 t, ∫ r in Ioc s t, G r s := by
  let K : ℝ → ℝ → X := fun r s ↦ if s < r then G r s else 0
  have hK : Integrable (Function.uncurry K)
      ((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t))) := by
    rw [Measure.prod_restrict, ← IntegrableOn, show Function.uncurry K = {p : ℝ × ℝ |
        p.2 < p.1}.indicator (Function.uncurry G) from funext fun ⟨_, _⟩ ↦ by simp [K,
          indicator_apply], IntegrableOn, integrable_indicator_iff (isOpen_lt continuous_snd
          continuous_fst).measurableSet, ← Measure.volume_eq_prod]
    exact ((hG.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono
      Ioc_subset_Icc_self Ioc_subset_Icc_self)).integrable.mono_measure Measure.restrict_le_self
  refine (setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_).trans <|
    (integral_integral_swap hK).trans <| setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  · rw [integral_Ioc_eq_integral_Ioo, show (fun s ↦ K r s) = (Iio r).indicator (G r) from
      funext fun _ ↦ by simp [K, indicator_apply], integral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, show Iio r ∩ Ioc 0 t = Ioo 0 r from
        Set.ext fun s ↦ ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.le.trans hr.2⟩⟩]
  · rw [show (fun r ↦ K r s) = (Ioi s).indicator (fun r ↦ G r s) from
      funext fun _ ↦ by simp [K, indicator_apply], integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, show Ioi s ∩ Ioc 0 t = Ioc s t from
        Set.ext fun r ↦ ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hs.1.trans h.1, h.2⟩⟩]

private lemma duhamel_c1_core
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) {x : X} (hx : x ∈ S.domain)
    {f f' : ℝ → X} (hf' : ContinuousOn f' (Ici 0))
    (hf_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici 0) t) :
    let x₁ : X := S.generator ⟨x, by rwa [S.generator_domain]⟩ + f 0
    ContinuousOn (S.duhamel f' x₁) (Ici 0) ∧
      ∀ t : ℝ, 0 ≤ t → ∃ hut : S.duhamel f x t ∈ S.generator.domain,
        HasDerivWithinAt (S.duhamel f x) (S.duhamel f' x₁ t) (Ici 0) t ∧
          S.duhamel f' x₁ t = S.generator ⟨S.duhamel f x t, hut⟩ + f t := by
  have hf_cont : ContinuousOn f (Ici 0) := fun t ht ↦ (hf_deriv t ht).continuousWithinAt
  have hftc : ∀ {r : ℝ}, 0 ≤ r → f r = f 0 + ∫ s in Ioc 0 r, f' s := fun {r} hr ↦ by
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr
      (hf_cont.mono Icc_subset_Ici_self) (fun s hs ↦ (hf_deriv s hs.1.le).hasDerivAt
        (Ici_mem_nhds hs.1)) ((hf'.mono (uIcc_of_le hr ▸ Icc_subset_Ici_self)).intervalIntegrable)
    rw [intervalIntegral.integral_of_le hr] at heq; exact eq_add_of_sub_eq' heq.symm
  let Ax : X := S.generator ⟨x, by rwa [S.generator_domain]⟩
  let u₁ : ℝ → X := S.duhamel f' (f 0); let w : ℝ → X := fun t ↦ S.realOperator t Ax + u₁ t
  have hw_eq : w = S.duhamel f' (Ax + f 0) := funext fun t ↦ by
    dsimp only [w, u₁]; rw [S.duhamel_apply, S.duhamel_apply, map_add, add_assoc]
  have hw_cont : ContinuousOn w (Ici 0) :=
    (S.realOperator_continuousOn_Ici Ax).add (S.continuousOn_duhamel hf' (f 0))
  have hm1 := S.isInhomogeneousMildSolution_duhamel hf' (f 0)
  have hx_map : ∀ {r : ℝ} (hr : S.realOperator r x ∈ S.generator.domain),
      S.generator ⟨S.realOperator r x, hr⟩ = S.realOperator r Ax :=
    fun {_} _ ↦ by simpa only [Ax] using S.realOperator_generator_map ⟨x, hx⟩
  have hint_c {t : ℝ} (ht : 0 ≤ t) {g : ℝ → X} (hg : ContinuousOn g (Ici 0)) : IntervalIntegrable
      g volume 0 t := (hg.mono (uIcc_of_le ht ▸ Icc_subset_Ici_self)).intervalIntegrable
  have hkey : ∀ t : ℝ, 0 ≤ t → (∃ hut : S.duhamel f x t ∈ S.generator.domain,
      S.generator ⟨S.duhamel f x t, hut⟩ + f t = w t) ∧
      S.duhamel f x t = x + ∫ r in (0 : ℝ)..t, w r := fun t ht ↦ by
    have hsub_t : ContinuousOn (fun r : ℝ ↦ t - r) (Icc 0 t) :=
      (continuous_const.sub continuous_id).continuousOn
    have hIoc_c {r : ℝ} {g : ℝ → X} (hg : ContinuousOn g (Ici 0)) : IntegrableOn g (Ioc 0 r)
        volume := integrableOn_Ioc_of_continuousOn_Icc (hg.mono Icc_subset_Ici_self)
    have hfc' : ContinuousOn (fun p : ℝ × ℝ ↦ f' p.2) (Icc 0 t ×ˢ Icc 0 t) :=
      hf'.comp continuous_snd.continuousOn fun _ hp ↦ hp.2.1
    let I₁ := ∫ r in Ioc 0 t, S.realOperator (t - r) (f 0)
    let I₂ := ∫ r in Ioc 0 t, S.realOperator (t - r) (∫ s in Ioc 0 r, f' s)
    let J := ∫ s in Ioc 0 t, ∫ u in Ioc 0 (t - s), S.realOperator u (f' s)
    have hI₁_eq : I₁ = ∫ u in Ioc 0 t, S.realOperator u (f 0) := by
      simpa [I₁] using integral_Ioc_sub_left ht (fun u ↦ S.realOperator u (f 0))
    have hv_eq : (∫ r in Ioc 0 t, S.realOperator (t - r) (f r)) = I₁ + I₂ := by
      have hi₁ : IntegrableOn (fun r ↦ S.realOperator (t - r) (f 0)) (Ioc 0 t) volume :=
        integrableOn_Ioc_of_continuousOn_Icc
          (S.continuousOn_realOperator_apply hsub_t continuousOn_const)
      have hsub_f : ContinuousOn (fun r : ℝ ↦ f r - f 0) (Icc 0 t) :=
        (hf_cont.mono Icc_subset_Ici_self).sub continuousOn_const
      have hi₂ : IntegrableOn (fun r ↦ S.realOperator (t - r) (∫ s in Ioc 0 r, f' s))
          (Ioc 0 t) volume := (integrableOn_Ioc_of_continuousOn_Icc
        (S.continuousOn_realOperator_apply hsub_t hsub_f)).congr_fun
        (fun r hr ↦ by dsimp only; rw [hftc hr.1.le, add_sub_cancel_left]) measurableSet_Ioc
      rw [← integral_add hi₁ hi₂]
      exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by rw [hftc hr.1.le, map_add]
    have hI₂_eq_J : I₂ = J := (setIntegral_congr_fun measurableSet_Ioc fun r _ ↦
      ((S.realOperator (t - r)).integral_comp_comm (hIoc_c (r := r) hf')).symm).trans <|
      (fubini_triangle_Ioc (G := fun r s ↦ S.realOperator (t - r) (f' s))
        (S.continuousOn_realOperator_apply (continuous_const.sub continuous_fst).continuousOn
          hfc')).trans <| setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
        integral_Ioc_sub_left hs.2 (fun u ↦ S.realOperator u (f' s))
    have hJ_eq_dub : (∫ r in Ioc 0 t, ∫ s in Ioc 0 r, S.realOperator (r - s) (f' s)) = J :=
      (fubini_triangle_Ioc (G := fun r s ↦ S.realOperator (r - s) (f' s))
        (S.continuousOn_realOperator_apply (continuous_fst.sub continuous_snd).continuousOn
          hfc')).trans <| setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        rw [← intervalIntegral.integral_of_le hs.2, intervalIntegral.integral_comp_sub_right
          (fun u ↦ S.realOperator u (f' s)) s, sub_self,
          intervalIntegral.integral_of_le (sub_nonneg.mpr hs.2)]
    have hint_u₁ : (∫ r in Ioc 0 t, S.realOperator (t - r) (f r)) = ∫ r in Ioc 0 t, u₁ r := by
      have hr2 : IntegrableOn (fun r ↦ ∫ s in Ioc 0 r, S.realOperator (r - s) (f' s))
          (Ioc 0 t) volume := (hIoc_c (r := t) ((S.continuousOn_duhamel hf' (f 0)).sub
        (S.realOperator_continuousOn_Ici (f 0)))).congr_fun (fun r _ ↦ by
          dsimp only [Pi.sub_apply]; rw [S.duhamel_apply, add_sub_cancel_left]) measurableSet_Ioc
      rw [hv_eq, hI₁_eq, hI₂_eq_J, ← hJ_eq_dub, ← integral_add
        (hIoc_c (r := t) (S.realOperator_continuousOn_Ici (f 0))) hr2]
      exact setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ (S.duhamel_apply _ _ _).symm
    have hdu_eq : S.duhamel f x t = S.realOperator t x + ∫ r in Ioc 0 t, u₁ r :=
      (S.duhamel_apply f x t).trans (congrArg (S.realOperator t x + ·) hint_u₁)
    have hx_dom := S.generator_domain ▸ S.realOperator_mem_domain (s := t) hx
    have hdom := hdu_eq ▸ S.generator.domain.add_mem hx_dom (hm1.integral_mem_domain ht)
    have hmap : S.generator ⟨S.duhamel f x t, hdom⟩ + f t = w t := by
      rw [show (⟨S.duhamel f x t, hdom⟩ : S.generator.domain) = ⟨S.realOperator t x, hx_dom⟩ +
        ⟨∫ r in Ioc 0 t, u₁ r, hm1.integral_mem_domain ht⟩ from Subtype.ext hdu_eq,
        S.generator.map_add, hx_map hx_dom, hm1.map_integral_eq ht, hftc ht]; dsimp only [w]; abel
    have hx_int : S.realOperator t x = x + ∫ r in (0 : ℝ)..t, S.realOperator r Ax := by
      have hcls := S.isClassicalSolution_realOperator ⟨x, hx⟩
      have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
        ((S.realOperator_continuousOn_Ici x).mono Icc_subset_Ici_self) (fun r hr ↦ hx_map
          (hcls.mem_domain hr.1.le) ▸ (hcls.hasDerivWithinAt hr.1.le).hasDerivAt
          (Ici_mem_nhds hr.1)) (hint_c ht (S.realOperator_continuousOn_Ici Ax))
      rw [S.realOperator_zero_apply] at heq; exact eq_add_of_sub_eq' heq.symm
    refine ⟨⟨hdom, hmap⟩, ?_⟩; rw [hdu_eq, hx_int, ← intervalIntegral.integral_of_le ht,
      add_assoc, ← intervalIntegral.integral_add (hint_c ht (S.realOperator_continuousOn_Ici Ax))
        (hint_c ht (S.continuousOn_duhamel hf' (f 0)))]
  have hres : ContinuousOn w (Ici 0) ∧ ∀ t : ℝ, 0 ≤ t →
      ∃ hut : S.duhamel f x t ∈ S.generator.domain,
        HasDerivWithinAt (S.duhamel f x) (w t) (Ici 0) t ∧
          w t = S.generator ⟨S.duhamel f x t, hut⟩ + f t := by
    refine ⟨hw_cont, fun t ht ↦ ?_⟩; obtain ⟨⟨hut, hmap⟩, _⟩ := hkey t ht
    have hderiv : HasDerivWithinAt (fun r ↦ x + ∫ s in (0 : ℝ)..r, w s) (w t) (Ici 0) t := by
      refine HasDerivWithinAt.const_add x ?_; rcases ht.eq_or_lt with rfl | ht_pos
      · exact intervalIntegral.integral_hasDerivWithinAt_right (hint_c ht hw_cont) ((hw_cont.mono
          Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi 0)
          ((hw_cont 0 self_mem_Ici).mono Ioi_subset_Ici_self)
      · exact (intervalIntegral.integral_hasDerivAt_right (hint_c ht hw_cont) ((hw_cont.mono
          Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht_pos)
          ((hw_cont t ht_pos.le).continuousAt (Ici_mem_nhds ht_pos))).hasDerivWithinAt
    exact ⟨hut, hderiv.congr (fun r hr ↦ (hkey r hr).2) (hkey t ht).2, hmap.symm⟩
  dsimp only; rw [hw_eq] at hres; exact hres

/-- **Pazy Ch. 4 Theorem 2.4 ($C^1_t$ inhomogeneous classical solvability)**: if `x ∈ S.domain` and
`f : ℝ → X` is continuously differentiable on `[0, ∞)` with derivative `f'`, then `S.duhamel f x`
is an inhomogeneous classical solution of `u'(t) = A u(t) + f(t)`, `u(0) = x` on `[0, ∞)`. -/
theorem isInhomogeneousClassicalSolution_duhamel_of_c1
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) {x : X} (hx : x ∈ S.domain)
    {f f' : ℝ → X} (hf' : ContinuousOn f' (Ici 0))
    (hf_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici 0) t) :
    IsInhomogeneousClassicalSolution S.generator f x (S.duhamel f x) := by
  obtain ⟨hw_cont, hstep⟩ := duhamel_c1_core S hx hf' hf_deriv
  rw [isInhomogeneousClassicalSolution_iff]
  exact ⟨S.duhamel_zero_right f x, _, hw_cont, hstep⟩

/-- Explicit derivative formula for `S.duhamel f x` under $C^1([0, \infty); X)$ forcing:
$\frac{d}{dt} (S.\mathrm{duhamel}\,f\,x)(t) = (S.\mathrm{duhamel}\,f'\,(A x + f(0)))(t)$ for all
$t \ge 0$. -/
theorem hasDerivWithinAt_duhamel_of_c1
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) {x : X} (hx : x ∈ S.domain)
    {f f' : ℝ → X} (hf' : ContinuousOn f' (Ici 0))
    (hf_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (S.duhamel f x)
      (S.duhamel f' (S.generator ⟨x, by rwa [S.generator_domain]⟩ + f 0) t) (Ici 0) t :=
  ((duhamel_c1_core S hx hf' hf_deriv).2 t ht).choose_spec.1

/-! ### Section 4: Classical-to-$L^2$ IBP bridges and weak-to-classical resolvent agreement -/

private lemma integral_mul_eq_scalarL2_inner {f g : ℝ → ℝ} {u v : ScalarL2}
    (hf : f =ᵐ[volume.restrict (interval01 : Set ℝ)] u)
    (hg : g =ᵐ[volume.restrict (interval01 : Set ℝ)] v) :
    (∫ t in (0 : ℝ)..1, f t * g t) = ⟪u, v⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae <| hf.mp <| hg.mono fun _ hgt hft ↦ by
    simp [hft, hgt, RCLike.inner_apply, mul_comm]

private lemma exists_sobolevH1_of_differentiable {φ : ℝ → ℝ}
    (hφ : DifferentiableOn ℝ φ (Icc 0 1))
    (hφ' : ContinuousOn (derivWithin φ (Icc 0 1)) (Icc 0 1)) : ∃ u : SobolevH101,
      W1p.value u = toScalarL2 φ ∧ W1p.gradient u = toScalarL2 (derivWithin φ (Icc 0 1)) ∧
      evalZeroL u = φ 0 ∧ evalOneL u = φ 1 := by
  have hφc : ContinuousOn φ (Icc 0 1) := hφ.continuousOn
  have hd1 : TauCeti.HasWeakLineDerivOn volume interval01 φ (derivWithin φ (Icc 0 1)) 1 :=
    TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      ((hφc.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo)
      ((hφ'.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo)
      fun x hx ↦ by
        have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
        have hda : HasDerivAt φ (deriv φ x) x := (hφ.differentiableAt hnhds).hasDerivAt
        have hd_eq : derivWithin φ (Icc 0 1) x = deriv φ x := derivWithin_of_mem_nhds hnhds
        simpa [one_smul, hd_eq] using hda.hasFDerivAt.hasLineDerivAt (1 : ℝ)
  let u : SobolevH101 := W1p.mk (toScalarL2 φ) (toScalarL2 (derivWithin φ (Icc 0 1))) <|
    TauCeti.hasWeakFDerivOn_iff.2 fun v ↦ by
      have hsm := hd1.smul_direction v; simp only [smul_eq_mul, mul_one] at hsm
      refine (hsm.congr_ae (toScalarL2_ae_eq hφc).symm).congr_ae_deriv ?_
      filter_upwards [toScalarL2_ae_eq hφ'] with x hx; simp [innerSL_apply_apply, hx]
  have hrep : W1p.intervalRepresentativeL (p := 2) zero_lt_one u =
      ⟨fun x ↦ φ x.1, hφc.comp_continuous continuous_subtype_val fun x ↦ x.2⟩ :=
    (W1p.intervalRepresentativeL_eq_iff zero_lt_one u _).2 <| by
      rw [W1p.value_mk]; filter_upwards [toScalarL2_ae_eq hφc, ae_restrict_mem measurableSet_Ioo]
        with x hx hm
      simpa [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hm)] using hx
  refine ⟨u, W1p.value_mk _ _ _, W1p.gradient_mk _ _ _, ?_, ?_⟩ <;>
    simp only [evalZeroL_apply, evalOneL_apply, hrep] <;> rfl

private lemma scalar_c2_formObs_eq {N : ℕ} (P : MASParams N) {ψ : ℝ → ℝ}
    (hψ : DifferentiableOn ℝ ψ (Icc 0 1))
    (hψ' : DifferentiableOn ℝ (derivWithin ψ (Icc 0 1)) (Icc 0 1))
    (hψ'' : ContinuousOn (derivWithin (derivWithin ψ (Icc 0 1)) (Icc 0 1)) (Icc 0 1)) :
    ∃ u : SobolevH101,
      W1p.value u = toScalarL2 ψ ∧ evalZeroL u = ψ 0 ∧ evalOneL u = ψ 1 ∧ ∀ (c : ℝ)
      (v : SobolevH101), derivWithin ψ (Icc 0 1) 0 * evalZeroL v = 0 →
      derivWithin ψ (Icc 0 1) 1 = -P.l * ψ 1 + c →
      formObs P 1 u v - P.α * (c * evalOneL v) = ⟪toScalarL2 ψ -
        toScalarL2 (fun x ↦
          P.α * derivWithin (derivWithin ψ (Icc 0 1)) (Icc 0 1) x - P.lam * ψ x),
        W1p.value v⟫_ℝ := by
  obtain ⟨u, hu_v, hu_g, hu_0, hu_1⟩ :=
    exists_sobolevH1_of_differentiable hψ hψ'.continuousOn
  obtain ⟨u', hu'_v, hu'_g, hu'_0, hu'_1⟩ := exists_sobolevH1_of_differentiable hψ' hψ''
  refine ⟨u, hu_v, hu_0, hu_1, fun c v h0 h1 ↦ ?_⟩
  have hibp := W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub zero_lt_one u' v
  have hL : (∫ t in (0 : ℝ)..1, W1p.intervalRepresentativeL (p := 2) zero_lt_one u'
      (projIcc 0 1 zero_le_one t) * W1p.gradient v t) = ⟪W1p.gradient u, W1p.gradient v⟫_ℝ :=
    integral_mul_eq_scalarL2_inner ((W1p.value_ae_eq_intervalRepresentativeL
      zero_lt_one u').symm.trans (by rw [hu'_v, ← hu_g])) (EventuallyEq.refl _ _)
  have hR : (∫ t in (0 : ℝ)..1, W1p.gradient u' t * W1p.intervalRepresentativeL (p := 2)
      zero_lt_one v (projIcc 0 1 zero_le_one t)) =
      ⟪toScalarL2 (derivWithin (derivWithin ψ (Icc 0 1)) (Icc 0 1)), W1p.value v⟫_ℝ :=
    integral_mul_eq_scalarL2_inner (by rw [hu'_g])
      (W1p.value_ae_eq_intervalRepresentativeL zero_lt_one v).symm
  rw [hL, hR, intervalTraceL_01, intervalTraceL_01, hu'_0, hu'_1] at hibp
  have hψc : ContinuousOn ψ (Icc 0 1) := hψ.continuousOn
  have hf : ContinuousOn
      (fun x ↦ P.α * derivWithin (derivWithin ψ (Icc 0 1)) (Icc 0 1) x - P.lam * ψ x)
      (Icc 0 1) :=
    (hψ''.const_mul P.α).sub (hψc.const_mul P.lam)
  have hlhs : (P.lam + 1) • toScalarL2 ψ -
      P.α • toScalarL2 (derivWithin (derivWithin ψ (Icc 0 1)) (Icc 0 1)) = toScalarL2 ψ -
      toScalarL2 (fun x ↦
        P.α * derivWithin (derivWithin ψ (Icc 0 1)) (Icc 0 1) x - P.lam * ψ x) := by
    rw [← toScalarL2_smul _ hψc, ← toScalarL2_smul _ hψ'', ← toScalarL2_sub (hψc.const_mul _)
      (hψ''.const_mul _), ← toScalarL2_sub hψc hf]
    exact congrArg toScalarL2 (funext fun _ ↦ by ring)
  rw [formObs_apply, hibp, h0, h1, hu_v, hu_1, ← hlhs, inner_sub_left, inner_smul_left,
    inner_smul_left]; simp only [conj_trivial]; ring

private lemma scalar_c2_formRef_eq {N : ℕ} (P : MASParams N) {ψ : ℝ → ℝ}
    (hψ : DifferentiableOn ℝ ψ (Icc 0 1))
    (hψ' : DifferentiableOn ℝ (derivWithin ψ (Icc 0 1)) (Icc 0 1))
    (hψ'' : ContinuousOn (derivWithin (derivWithin ψ (Icc 0 1)) (Icc 0 1)) (Icc 0 1))
    (hbc0 : ψ 0 = 0) : ∃ u : VDR,
      valDRL u = toScalarL2 ψ ∧ evalOneDRL u = ψ 1 ∧ ∀ (c : ℝ) (v : VDR),
      derivWithin ψ (Icc 0 1) 1 = -P.l * ψ 1 + c →
      formRef P 1 u v - P.α * (c * evalOneDRL v) = ⟪toScalarL2 ψ -
        toScalarL2 (fun x ↦
          P.α * derivWithin (derivWithin ψ (Icc 0 1)) (Icc 0 1) x - P.lam * ψ x),
        valDRL v⟫_ℝ :=
  let ⟨u, hu_v, hu_0, hu_1, hform⟩ := scalar_c2_formObs_eq P hψ hψ' hψ''
  ⟨⟨u, LinearMap.mem_ker.mpr (hu_0.trans hbc0)⟩, (valDRL_apply _).trans hu_v, hu_1, fun c v h1 ↦ by
    rw [formRef, ContinuousLinearMap.bilinearComp_apply, Submodule.coe_subtypeL,
      Submodule.coe_subtype, valDRL_apply, evalOneDRL_apply]
    exact hform c v.1 (by rw [evalZeroL_of_mem_V_DR v, mul_zero]) h1⟩

private lemma deriv2_eq_derivWithin2_Ioo_s {f : ℝ → ℝ} {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    deriv (deriv f) x = derivWithin (derivWithin f (Icc 0 1)) (Icc 0 1) x := by
  have hev : deriv f =ᶠ[𝓝 x] derivWithin f (Icc 0 1) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact (derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)).symm
  rw [hev.deriv_eq, derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]

private lemma InScalarNROperatorDomain.opObsL2_bridge {N : ℕ} (P : MASParams N) {ψ : ℝ → ℝ}
    (hψ : InScalarNROperatorDomain P ψ) : ∃ hmem : toScalarL2 ψ ∈ (opObsL2 P).domain,
      opObsL2 P ⟨toScalarL2 ψ, hmem⟩ =
        toScalarL2 (fun x ↦ P.α * deriv (deriv ψ) x - P.lam * ψ x) := by
  obtain ⟨u, hu_v, _, _, hform⟩ :=
    scalar_c2_formObs_eq P hψ.differentiable_x hψ.differentiable_xx hψ.continuousOn_xx
  have hu_vL := (W1p.valueL_apply (mu := volume) (Omega := interval01) (p := 2) u).trans hu_v
  obtain ⟨hmem, heq⟩ := mem_opOfForm_domain_of_form _ denseRange_valueL_01
    (isCoercive_formObs P zero_le_one) (uV := u) fun v ↦ by
      have h := hform 0 v (by rw [hψ.bc_left, zero_mul]) (by rw [hψ.bc_right, add_zero])
      rw [zero_mul, mul_zero, sub_zero] at h; simpa only [W1p.valueL_apply, hu_v] using h
  have hl2_eq : toScalarL2 (fun x ↦ P.α * deriv (deriv ψ) x - P.lam * ψ x) =
      toScalarL2 (fun x ↦
        P.α * derivWithin (derivWithin ψ (Icc 0 1)) (Icc 0 1) x - P.lam * ψ x) :=
    toScalarL2_eq_of_eqOn_Ioo_right
      ((hψ.continuousOn_xx.const_mul P.α).fun_sub
        (hψ.differentiable_x.continuousOn.const_mul P.lam))
      fun x hx ↦ by rw [deriv2_eq_derivWithin2_Ioo_s hx]
  exact ⟨hu_vL ▸ hmem,
    ((congrArg (opObsL2 P) (Subtype.ext hu_vL.symm)).trans heq).trans hl2_eq.symm⟩
theorem InScalarNROperatorDomain.mem_opObsL2_domain {N : ℕ} (P : MASParams N) {ψ : ℝ → ℝ}
    (hψ : InScalarNROperatorDomain P ψ) : toScalarL2 ψ ∈ (opObsL2 P).domain :=
  (hψ.opObsL2_bridge P).1
theorem InScalarNROperatorDomain.opObsL2_apply_eq {N : ℕ} (P : MASParams N) {ψ : ℝ → ℝ}
    (hψ : InScalarNROperatorDomain P ψ) : opObsL2 P ⟨toScalarL2 ψ, hψ.mem_opObsL2_domain P⟩ =
      toScalarL2 (fun x ↦ P.α * deriv (deriv ψ) x - P.lam * ψ x) := (hψ.opObsL2_bridge P).2

private lemma InScalarDROperatorDomain.opRefL2_bridge {N : ℕ} (P : MASParams N) {ψ : ℝ → ℝ}
    (hψ : InScalarDROperatorDomain P ψ) : ∃ hmem : toScalarL2 ψ ∈ (opRefL2 P).domain,
      opRefL2 P ⟨toScalarL2 ψ, hmem⟩ =
        toScalarL2 (fun x ↦ P.α * deriv (deriv ψ) x - P.lam * ψ x) := by
  obtain ⟨uDR, hu_v, _, hform⟩ := scalar_c2_formRef_eq P
    hψ.differentiable_x hψ.differentiable_xx hψ.continuousOn_xx hψ.bc_left
  obtain ⟨hmem, heq⟩ := mem_opOfForm_domain_of_form valDRL denseRange_valDRL
    (isCoercive_formRef P zero_le_one) (uV := uDR) fun v ↦ by
      have h := hform 0 v (by rw [hψ.bc_right, add_zero])
      rw [zero_mul, mul_zero, sub_zero] at h; simpa only [hu_v] using h
  have hl2_eq : toScalarL2 (fun x ↦ P.α * deriv (deriv ψ) x - P.lam * ψ x) =
      toScalarL2 (fun x ↦
        P.α * derivWithin (derivWithin ψ (Icc 0 1)) (Icc 0 1) x - P.lam * ψ x) :=
    toScalarL2_eq_of_eqOn_Ioo_right
      ((hψ.continuousOn_xx.const_mul P.α).fun_sub
        (hψ.differentiable_x.continuousOn.const_mul P.lam))
      fun x hx ↦ by rw [deriv2_eq_derivWithin2_Ioo_s hx]
  exact ⟨hu_v ▸ hmem, ((congrArg (opRefL2 P) (Subtype.ext hu_v.symm)).trans heq).trans hl2_eq.symm⟩
theorem InScalarDROperatorDomain.mem_opRefL2_domain {N : ℕ} (P : MASParams N) {ψ : ℝ → ℝ}
    (hψ : InScalarDROperatorDomain P ψ) : toScalarL2 ψ ∈ (opRefL2 P).domain :=
  (hψ.opRefL2_bridge P).1
theorem InScalarDROperatorDomain.opRefL2_apply_eq {N : ℕ} (P : MASParams N) {ψ : ℝ → ℝ}
    (hψ : InScalarDROperatorDomain P ψ) : opRefL2 P ⟨toScalarL2 ψ, hψ.mem_opRefL2_domain P⟩ =
      toScalarL2 (fun x ↦ P.α * deriv (deriv ψ) x - P.lam * ψ x) := (hψ.opRefL2_bridge P).2

private lemma InOperatorDomain.opAL2_bridge {N : ℕ} [NeZero N] (P : MASParams N)
    {Φ : Fin N → ℝ → ℝ} (hΦ : InOperatorDomain P Φ) : ∃ hmem : toStateSpaceL2 Φ ∈ (opAL2 P).domain,
      opAL2 P ⟨toStateSpaceL2 Φ, hmem⟩ = toStateSpaceL2 (operatorA P Φ) := by
  have hibp_i (i : Fin N) := scalar_c2_formRef_eq P (hΦ.differentiable_x i)
    (hΦ.differentiable_xx i) (hΦ.continuousOn_xx i) (hΦ.bc_left i)
  let ΦV : StateSpaceVDR N := WithLp.toLp 2 (fun i ↦ (hibp_i i).choose)
  have hval : stateValL N ΦV = toStateSpaceL2 Φ := PiLp.ext fun i ↦ (hibp_i i).choose_spec.1
  obtain ⟨hmem, heq⟩ := mem_opAL2_domain_of_formA P (uV := ΦV)
    (f := toStateSpaceL2 (operatorA P Φ)) fun Ψ ↦ by
      rw [PiLp.inner_apply, formA_apply]; simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi := (hibp_i i).choose_spec.2.2 (P.k i * Φ (prevAgent i) 1) (Ψ i) (hΦ.bc_right i)
      have hop_eq : toScalarL2 (operatorA P Φ i) =
          toScalarL2 (fun x ↦ P.α * derivWithin (derivWithin (Φ i) (Icc 0 1)) (Icc 0 1) x -
            P.lam * Φ i x) :=
        toScalarL2_eq_of_eqOn_Ioo_right
          (((hΦ.continuousOn_xx i).const_mul P.α).fun_sub ((hΦ.continuous_x i).const_mul P.lam))
          fun x hx ↦ by rw [operatorA_def, deriv2_eq_derivWithin2_Ioo_s hx]
      rw [formRef_apply] at hi
      rw [PiLp.sub_apply, hval, toStateSpaceL2_apply, toStateSpaceL2_apply, stateValL_apply,
        hop_eq, ← hi, (hibp_i (prevAgent i)).choose_spec.2.1]; ring
  exact ⟨hval ▸ hmem, (congrArg (opAL2 P) (Subtype.ext hval.symm)).trans heq⟩
theorem InOperatorDomain.mem_opAL2_domain {N : ℕ} [NeZero N] (P : MASParams N)
    {Φ : Fin N → ℝ → ℝ} (hΦ : InOperatorDomain P Φ) : toStateSpaceL2 Φ ∈ (opAL2 P).domain :=
  (InOperatorDomain.opAL2_bridge P hΦ).1
theorem InOperatorDomain.opAL2_apply_eq {N : ℕ} [NeZero N] (P : MASParams N)
    {Φ : Fin N → ℝ → ℝ} (hΦ : InOperatorDomain P Φ) :
    opAL2 P ⟨toStateSpaceL2 Φ, hΦ.mem_opAL2_domain P⟩ = toStateSpaceL2 (operatorA P Φ) :=
  (InOperatorDomain.opAL2_bridge P hΦ).2

/-- Every element of `(opAL2 P).domain` belongs componentwise to $H^2(0, 1) = W^{2,2}(0, 1)$
with weak second derivative `α⁻¹ (λ u_i + (A u)_i)`. -/
theorem mem_opAL2_domain_H2 {N : ℕ} [NeZero N] (P : MASParams N) (u : (opAL2 P).domain)
    (i : Fin N) : ∃ w : SobolevH201,
      Wkp.value 2 w =ᵐ[volume.restrict (interval01 : Set ℝ)] (u : StateSpaceL2 N) i ∧
      (fun x ↦ Wkp.iteratedGradient 1 w x 1) =ᵐ[volume.restrict (interval01 : Set ℝ)]
        ((1 / P.α) • (P.lam • (u : StateSpaceL2 N) i + opAL2 P u i) : ScalarL2) := by
  obtain ⟨uV, huV, hweak⟩ := exists_stateV_DR_of_mem_opAL2_domain P u
  let u₀ : ScalarL2 := (u : StateSpaceL2 N) i; let u₁ : ScalarL2 := gradDRL (uV i)
  let u₂ : ScalarL2 := (1 / P.α) • (P.lam • u₀ + opAL2 P u i)
  have hu₀_eq : W1p.value (uV i).1 = u₀ := by rw [← valDRL_apply, ← stateValL_apply, huV]
  have hd₁ : TauCeti.HasWeakLineDerivOn volume interval01 (u₀ : ℝ → ℝ) (u₁ : ℝ → ℝ) 1 := by
    have hf := (W1p.hasWeakFDerivOn (uV i).1).hasWeakLineDerivOn 1; rw [hu₀_eq] at hf
    exact hf.congr_ae_deriv (Eventually.of_forall fun x ↦ by simp [u₁, innerSL_apply_apply])
  have hd₂ : TauCeti.HasWeakLineDerivOn volume interval01 (u₁ : ℝ → ℝ) (u₂ : ℝ → ℝ) 1 := by
    rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]; refine ⟨inferInstance,
      Lp.locallyIntegrableOn u₁ (by norm_num), Lp.locallyIntegrableOn u₂ (by norm_num), fun φ ↦ ?_⟩
    let φW : SobolevH101 := W1p.ofTestFunctionₗ volume interval01 2 φ
    have htr := W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one
      (W1p.ofTestFunctionₗ_mem_w1p0Submodule (p := 2) φ); rw [intervalTraceL_01] at htr
    let φV : VDR := ⟨φW, LinearMap.mem_ker.mpr (congrArg Prod.fst htr)⟩
    let Ψ : StateSpaceVDR N := WithLp.toLp 2 (Pi.single i φV)
    have hpick {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : Fin N → E)
        (b : VDR →L[ℝ] E) : (∑ j, ⟪a j, b (Ψ j)⟫_ℝ) = ⟪a i, b φV⟫_ℝ :=
      (Finset.sum_eq_single i (fun j _ hj ↦ by simp [Ψ, Pi.single_eq_of_ne hj])
        (fun h ↦ absurd (Finset.mem_univ i) h)).trans (by simp [Ψ])
    have hΨ_bd : ∀ j : Fin N, evalOneDRL (Ψ j) = 0 := fun j ↦ by
      by_cases hj : j = i <;> [subst hj; simp [Ψ, Pi.single_eq_of_ne hj]]
      simpa [Ψ, φV] using congrArg Prod.snd htr
    have hA_test := hweak Ψ
    rw [formA_apply, hpick (fun j ↦ gradDRL (uV j)) gradDRL, hpick (fun j ↦ valDRL (uV j)) valDRL,
      Finset.sum_eq_zero fun j _ ↦ by rw [hΨ_bd j, mul_zero], mul_zero, add_zero,
      PiLp.inner_apply] at hA_test
    simp_rw [PiLp.sub_apply, stateValL_apply] at hA_test
    rw [hpick (fun j ↦ (u : StateSpaceL2 N) j - opAL2 P u j) valDRL, gradDRL_apply φV,
      valDRL_apply (uV i), hu₀_eq, valDRL_apply φV, inner_sub_left] at hA_test
    have hA' : P.α * ⟪u₁, W1p.gradient φW⟫_ℝ + (P.lam + 1) * ⟪u₀, W1p.value φW⟫_ℝ =
        ⟪u₀, W1p.value φW⟫_ℝ - ⟪opAL2 P u i, W1p.value φW⟫_ℝ := hA_test
    have hgrad_inner : ⟪u₁, W1p.gradient φW⟫_ℝ = ∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • u₁ x := by
      rw [MeasureTheory.L2.inner_def,
        ← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul]
      refine integral_congr_ae ?_; filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae
        (mu := volume) (Omega := interval01) 2 φ] with x hx
      rw [W1p.gradient_ofTestFunctionₗ, hx, gradient_eq_deriv',
        ((φ.contDiff.differentiable (by simp)) x).lineDeriv_eq_fderiv, fderiv_apply_one_eq_deriv,
        RCLike.inner_apply, conj_trivial, smul_eq_mul]
    have hval_inner (v : ScalarL2) : ⟪v, W1p.value φW⟫_ℝ = ∫ x, (φ : ℝ → ℝ) x • v x := by
      rw [MeasureTheory.L2.inner_def, ← TauCeti.setIntegral_smul_eq_integral_smul]
      exact integral_congr_ae <| (W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := interval01)
        (p := 2) φ).mono fun x hx ↦ by simp [φW, hx]
    have hu₂_ip : ⟪u₂, W1p.value φW⟫_ℝ = (1 / P.α) *
        (P.lam * ⟪u₀, W1p.value φW⟫_ℝ + ⟪opAL2 P u i, W1p.value φW⟫_ℝ) := by
      simp only [u₂, inner_smul_left, inner_add_left, conj_trivial]
    rw [← hval_inner u₂, ← hgrad_inner, hu₂_ip]; field_simp [P.α_pos.ne']; linarith
  obtain ⟨w, hw0, _, hw2⟩ := Wkp.exists_two_of_hasWeakLineDerivOn
    (Lp.memLp u₀) (Lp.memLp u₁) (Lp.memLp u₂) hd₁ hd₂; exact ⟨w, hw0, hw2⟩

/-- Weak-to-classical resolvent agreement: if `(1 : ℝ) • u - opAL2 P u = toStateSpaceL2 η` with
`η` continuous, then `u = toStateSpaceL2 (resolventSolution P 1 η)`. -/
theorem eq_resolventSolution_of_sub_opAL2_eq {N : ℕ} [NeZero N] (P : MASParams N)
    (u : (opAL2 P).domain) {η : Fin N → ℝ → ℝ} (hη : ∀ i : Fin N, Continuous (η i))
    (heq : (1 : ℝ) • (u : StateSpaceL2 N) - opAL2 P u = toStateSpaceL2 η) :
    (u : StateSpaceL2 N) = toStateSpaceL2 (resolventSolution P 1 η) := by
  have hbvp := resolvent_bvp_unique_solution P zero_le_one hη
  have hres_eq : (1 : ℝ) • toStateSpaceL2 (resolventSolution P 1 η) -
      opAL2 P ⟨toStateSpaceL2 (resolventSolution P 1 η), hbvp.1.mem_opAL2_domain P⟩ =
      toStateSpaceL2 η := by
    rw [one_smul, hbvp.1.opAL2_apply_eq P]; refine PiLp.ext fun i ↦ ?_
    have hop_eq : toScalarL2 (operatorA P (resolventSolution P 1 η) i) =
        toScalarL2 (fun x ↦ P.α * derivWithin (derivWithin (resolventSolution P 1 η i)
          (Icc 0 1)) (Icc 0 1) x - P.lam * resolventSolution P 1 η i x) :=
      toScalarL2_eq_of_eqOn_Ioo_right
        (((hbvp.1.continuousOn_xx i).const_mul P.α).fun_sub
          ((hbvp.1.continuous_x i).const_mul P.lam))
        fun x hx ↦ by rw [operatorA_def, deriv2_eq_derivWithin2_Ioo_s hx]
    have hη_eq : toScalarL2 (fun x ↦ resolventSolution P 1 η i x -
          (P.α * derivWithin (derivWithin (resolventSolution P 1 η i) (Icc 0 1)) (Icc 0 1) x -
            P.lam * resolventSolution P 1 η i x)) = toScalarL2 (η i) :=
      toScalarL2_eq_of_eqOn_Ioo_right (hη i).continuousOn fun x hx ↦ by
        rw [← deriv2_eq_derivWithin2_Ioo_s hx]
        simpa only [one_mul, operatorA_def] using hbvp.2.1 i x
    rw [PiLp.sub_apply, toStateSpaceL2_apply, toStateSpaceL2_apply, toStateSpaceL2_apply, hop_eq,
      ← toScalarL2_sub (hbvp.1.continuous_x i)
        (((hbvp.1.continuousOn_xx i).const_mul P.α).fun_sub
          ((hbvp.1.continuous_x i).const_mul P.lam)), hη_eq]
  exact congrArg Subtype.val
    ((isMDissipative_opAL2 P).isDissipative.smul_sub_injective one_pos (heq.trans hres_eq.symm))

/-- For continuous `η`, `(semigroupA P).resolvent 1 one_pos (toStateSpaceL2 η)` coincides with
the variation-of-parameters classical solution `toStateSpaceL2 (resolventSolution P 1 η)`. -/
theorem opAL2_resolvent_one_eq_resolventSolution {N : ℕ} [NeZero N] (P : MASParams N)
    {η : Fin N → ℝ → ℝ} (hη : ∀ i : Fin N, Continuous (η i)) :
    (semigroupA P).resolvent 1 one_pos (toStateSpaceL2 η) =
      toStateSpaceL2 (resolventSolution P 1 η) := by
  have hres :=
    LinearPMap.isResolventAt_resolvent ((isMDissipative_opAL2 P).mem_resolventSet one_pos)
  rw [semigroupA_resolvent_one, ← opOfForm_resolvent_one]
  exact eq_resolventSolution_of_sub_opAL2_eq P ⟨_, hres.mem_domain (toStateSpaceL2 η)⟩
    hη (hres.smul_sub_apply (toStateSpaceL2 η))
attribute [nolint defsWithUnderscore]
  interval01 ScalarL2 SobolevH101 SobolevH201 StateSpaceL2
  evalZeroL evalOneL VDRSubmodule VDR StateSpaceVDR
  valDRL gradDRL evalOneDRL projVDR stateValL
  toScalarL2 toStateSpaceL2 weakSolOfForm resolventOfForm opOfForm semigroupOfForm
  formObs opObsL2 semigroupObs formRef opRefL2 semigroupRef formA opAL2 semigroupA

end Papers.arxiv_2605_19992
end
