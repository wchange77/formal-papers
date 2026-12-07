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

public import Papers.arxiv_2605_19992.ClosedLoopLifting
public import Papers.arxiv_2605_19992.Semigroup

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Sobolev $H^2(0, 1) \cap C^1_t(L^2(0, 1))$ Trace, Domain, and Evolutionary Bridges

Develops canonical `SobolevH201` trace maps, norm equivalence (`‖·‖_{H^2}` via `L^2` and second
weak derivatives), integration-by-parts operator domain characterizations for `opObsL2`, `opRefL2`,
and `opAL2`, genuine $C(\mathbb{R}_{\ge 0}; H^2(0, 1)) \cap C^1(\mathbb{R}_{\ge 0}; L^2(0, 1))$
PDE solution predicates (`IsH2TrackingErrorSolution`, `IsH2ClosedLoopSolution`), un-lifted
Duhamel reconstruction/uniqueness, and $C^2([0, \infty); \mathbb{R})$ causal observer boundary
trace regularity for Section 4 (`arXiv:2605.19992v1`).
-/

public section
noncomputable section
open Filter MeasureTheory Set TopologicalSpace TauCeti.Semigroups
open scoped ENNReal InnerProductSpace NNReal Topology
namespace Papers.arxiv_2605_19992
open TauCeti (W1p Wkp)

local instance instIsFiniteMeasureInterval01_h2 :
    IsFiniteMeasure (volume.restrict (interval01 : Set ℝ)) := ⟨by simp⟩

/-! ### Section 1: Foundational $L^2$, $C^k$, and $H^2(0, 1)$ predicates and trace maps -/

/-- Membership in $H^2(0, 1) = W^{2,2}(0, 1)$ for an element of `ScalarL2`. -/
abbrev MemH2 (u : ScalarL2) : Prop :=
  ∃ w : SobolevH201, (Wkp.value 2 w : ℝ → ℝ) =ᵐ[volume.restrict (interval01 : Set ℝ)] u
/-- $C^1([0, \infty))$ regularity predicate for scalar functions on $\mathbb{R}$. -/
abbrev IsC1Ici (g : ℝ → ℝ) : Prop :=
  ContinuousOn g (Ici 0) ∧ Differentiable ℝ g ∧ ContinuousOn (deriv g) (Ici 0)
/-- $C^2$ regularity predicate on a set $S \subseteq \mathbb{R}$. -/
abbrev IsC2On (S : Set ℝ) (f : ℝ → ℝ) : Prop :=
  Differentiable ℝ f ∧ Differentiable ℝ (deriv f) ∧ ContinuousOn (deriv (deriv f)) S
/-- $C^1([0, \infty); E)$ regularity predicate on `[0, ∞)` using right/within derivatives. -/
abbrev IsC1L2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F F' : ℝ → E) : Prop :=
  ContinuousOn F' (Ici 0) ∧ ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt F (F' t) (Ici 0) t
/-- $C^1([0, \infty); E)$ regularity on `[0, ∞)` via `DifferentiableOn` and `derivWithin`. -/
abbrev IsC1OnIci {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : ℝ → E) : Prop :=
  DifferentiableOn ℝ F (Ici 0) ∧ ContinuousOn (derivWithin F (Ici 0)) (Ici 0)
/-- $C^2([0, \infty); E)$ regularity on `[0, ∞)` via iterated `derivWithin`. -/
abbrev IsC2OnIci {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : ℝ → E) : Prop :=
  IsC1OnIci F ∧ IsC1OnIci (derivWithin F (Ici 0))
/-- $C^3([0, \infty); E)$ regularity on `[0, ∞)` via iterated `derivWithin`. -/
abbrev IsC3OnIci {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : ℝ → E) : Prop :=
  IsC1OnIci F ∧ IsC2OnIci (derivWithin F (Ici 0))
/-- Existence and uniqueness on $[0, \infty)$ of an inhomogeneous mild solution. -/
abbrev WellPosedMild {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (A : X →ₗ.[ℝ] X)
    (F : ℝ → X) (x₀ : X) (u : ℝ → X) : Prop := IsInhomogeneousMildSolution A F x₀ u ∧
  ∀ v : ℝ → X, IsInhomogeneousMildSolution A F x₀ v → Set.EqOn v u (Ici 0)
/-- Existence and uniqueness on $[0, \infty)$ of an inhomogeneous classical solution. -/
abbrev WellPosedClassical {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : X →ₗ.[ℝ] X) (F : ℝ → X) (x₀ : X) (u : ℝ → X) : Prop :=
  IsInhomogeneousClassicalSolution A F x₀ u ∧
    ∀ v : ℝ → X, IsInhomogeneousClassicalSolution A F x₀ v → Set.EqOn v u (Ici 0)

theorem toScalarL2_add {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) :
    toScalarL2 (fun x ↦ f x + g x) = toScalarL2 f + toScalarL2 g := Lp.ext <|
  (toScalarL2_ae_eq (hf.fun_add hg)).trans <|
    ((toScalarL2_ae_eq hf).add (toScalarL2_ae_eq hg)).symm.trans (Lp.coeFn_add _ _).symm
theorem toStateSpaceL2_add {N : ℕ} {Φ Ψ : Fin N → ℝ → ℝ} (hΦ : ∀ i, ContinuousOn (Φ i) (Icc 0 1))
    (hΨ : ∀ i, ContinuousOn (Ψ i) (Icc 0 1)) : toStateSpaceL2 (fun i x ↦ Φ i x + Ψ i x) =
    toStateSpaceL2 Φ + toStateSpaceL2 Ψ := PiLp.ext fun i ↦ by simp [toScalarL2_add (hΦ i) (hΨ i)]
theorem toStateSpaceL2_sub {N : ℕ} {Φ Ψ : Fin N → ℝ → ℝ} (hΦ : ∀ i, ContinuousOn (Φ i) (Icc 0 1))
    (hΨ : ∀ i, ContinuousOn (Ψ i) (Icc 0 1)) : toStateSpaceL2 (fun i x ↦ Φ i x - Ψ i x) =
    toStateSpaceL2 Φ - toStateSpaceL2 Ψ := PiLp.ext fun i ↦ by simp [toScalarL2_sub (hΦ i) (hΨ i)]
theorem toScalarL2_eq_of_eqOn_Ioo {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) (hfg : ∀ x ∈ Ioo (0 : ℝ) 1, f x = g x) :
    toScalarL2 f = toScalarL2 g := Lp.ext <| (toScalarL2_ae_eq hf).trans <|
  EventuallyEq.trans (ae_restrict_mem measurableSet_Ioo |>.mono hfg) (toScalarL2_ae_eq hg).symm
/-- Pointwise bound $|g(x)| \le C$ on $[0, 1]$ implies `‖toScalarL2 g‖ ≤ C`. -/
theorem norm_toScalarL2_le_of_bound {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) {C : ℝ}
    (hC : 0 ≤ C) (hb : ∀ x ∈ Icc (0 : ℝ) 1, |g x| ≤ C) : ‖toScalarL2 g‖ ≤ C := by
  have hnorm := Lp.norm_le_of_ae_bound (f := toScalarL2 g) hC <| by
    filter_upwards [toScalarL2_ae_eq hg, ae_restrict_mem measurableSet_Ioo] with x hx hxm
    rw [hx, Real.norm_eq_abs]; exact hb x (Ioo_subset_Icc_self hxm)
  rwa [show (measureUnivNNReal (volume.restrict (interval01 : Set ℝ)) : ℝ) = 1 by
    simp [measureUnivNNReal], Real.one_rpow, one_mul] at hnorm

/-- Canonical `L^2(0, 1)` value map on `SobolevH201`. -/
def valH2L : SobolevH201 →L[ℝ] ScalarL2 :=
  Wkp.valueL (mu := volume) (Omega := interval01) (p := 2) 2
/-- Canonical `H^1(0, 1)` inclusion map on `SobolevH201`. -/
def h1OfH2L : SobolevH201 →L[ℝ] SobolevH101 :=
  Wkp.lowerOrderL (mu := volume) (Omega := interval01) (p := 2) 1
/-- Canonical weak first-derivative `H^2(0, 1) →L H^1(0, 1)` map. -/
def derivH2L : SobolevH201 →L[ℝ] SobolevH101 := Wkp.derivW1pL 0 1 2
/-- Canonical weak second-derivative `H^2(0, 1) →L L^2(0, 1)` map. -/
def secondDerivH2L : SobolevH201 →L[ℝ] ScalarL2 :=
  (W1p.gradientL (mu := volume) (Omega := interval01) (p := 2)).comp derivH2L
/-- Continuous `C([0, 1])` representative map on `SobolevH201`. -/
def repH2L : SobolevH201 →L[ℝ] C(Icc (0 : ℝ) 1, ℝ) :=
  (W1p.intervalRepresentativeL (p := 2) zero_lt_one).comp h1OfH2L
/-- Continuous `C([0, 1])` first-derivative representative map on `SobolevH201`. -/
def derivRepH2L : SobolevH201 →L[ℝ] C(Icc (0 : ℝ) 1, ℝ) :=
  Wkp.derivIntervalRepresentativeL zero_lt_one
/-- Left endpoint trace $w \mapsto w(0)$ on `SobolevH201`. -/
def evalZeroH2L : SobolevH201 →L[ℝ] ℝ := evalZeroL.comp h1OfH2L
/-- Right endpoint trace $w \mapsto w(1)$ on `SobolevH201`. -/
def evalOneH2L : SobolevH201 →L[ℝ] ℝ := evalOneL.comp h1OfH2L
/-- Left endpoint derivative trace $w \mapsto w'(0)$ on `SobolevH201`. -/
def evalZeroDerivH2L : SobolevH201 →L[ℝ] ℝ := evalZeroL.comp derivH2L
/-- Right endpoint derivative trace $w \mapsto w'(1)$ on `SobolevH201`. -/
def evalOneDerivH2L : SobolevH201 →L[ℝ] ℝ := evalOneL.comp derivH2L

theorem valH2L_apply (w : SobolevH201) : valH2L w = Wkp.value 2 w := by
  unfold valH2L; exact Wkp.valueL_apply 2 w
theorem h1OfH2L_apply (w : SobolevH201) : h1OfH2L w = Wkp.lowerOrder 1 w := by
  unfold h1OfH2L; exact Wkp.lowerOrderL_apply 1 w
theorem derivH2L_apply (w : SobolevH201) : derivH2L w = Wkp.derivW1pL 0 1 2 w := by
  unfold derivH2L; rfl
theorem secondDerivH2L_apply (w : SobolevH201) :
    secondDerivH2L w = W1p.gradient (derivH2L w) := by
  unfold secondDerivH2L; exact W1p.gradientL_apply _
theorem evalZeroH2L_apply (w : SobolevH201) :
    evalZeroH2L w = evalZeroL (h1OfH2L w) := by unfold evalZeroH2L; rfl
theorem evalOneH2L_apply (w : SobolevH201) :
    evalOneH2L w = evalOneL (h1OfH2L w) := by unfold evalOneH2L; rfl
theorem evalZeroDerivH2L_apply (w : SobolevH201) :
    evalZeroDerivH2L w = evalZeroL (derivH2L w) := by unfold evalZeroDerivH2L; rfl
theorem evalOneDerivH2L_apply (w : SobolevH201) :
    evalOneDerivH2L w = evalOneL (derivH2L w) := by unfold evalOneDerivH2L; rfl
theorem valH2L_injective : Function.Injective valH2L := fun w₁ w₂ h ↦
  Wkp.ext 2 (by rw [← valH2L_apply w₁, ← valH2L_apply w₂]; exact h)

private lemma hasWeakLineDerivOn_of_diff {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ)
    (hψ' : ContinuousOn (deriv ψ) (Icc 0 1)) : TauCeti.HasWeakLineDerivOn volume interval01 ψ
    (deriv ψ) 1 := TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt ((hψ.continuous.continuousOn.mono
    Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo) ((hψ'.mono
    Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo) fun x _ ↦ by
    simpa [one_smul] using (hψ x).hasDerivAt.hasFDerivAt.hasLineDerivAt (1 : ℝ)

/-- Canonical embedding of a $C^2$ function on $[0, 1]$ into `SobolevH201`. -/
def ofC2H2 {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (hφ' : Differentiable ℝ (deriv φ))
    (hφ'' : ContinuousOn (deriv (deriv φ)) (Icc 0 1)) : SobolevH201 :=
  (Wkp.exists_two_of_hasWeakLineDerivOn (memLp_of_continuousOn_Icc hφ.continuous.continuousOn)
    (memLp_of_continuousOn_Icc hφ'.continuous.continuousOn) (memLp_of_continuousOn_Icc hφ'')
    (hasWeakLineDerivOn_of_diff hφ hφ'.continuous.continuousOn)
    (hasWeakLineDerivOn_of_diff hφ' hφ'')).choose

theorem ofC2H2_spec {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (hφ' : Differentiable ℝ (deriv φ))
    (hφ'' : ContinuousOn (deriv (deriv φ)) (Icc 0 1)) :
    valH2L (ofC2H2 hφ hφ' hφ'') = toScalarL2 φ ∧
      secondDerivH2L (ofC2H2 hφ hφ' hφ'') = toScalarL2 (deriv (deriv φ)) ∧
      evalZeroH2L (ofC2H2 hφ hφ' hφ'') = φ 0 ∧
      evalOneH2L (ofC2H2 hφ hφ' hφ'') = φ 1 ∧
      evalZeroDerivH2L (ofC2H2 hφ hφ' hφ'') = deriv φ 0 ∧
      evalOneDerivH2L (ofC2H2 hφ hφ' hφ'') = deriv φ 1 := by
  have hspec := (Wkp.exists_two_of_hasWeakLineDerivOn
    (memLp_of_continuousOn_Icc hφ.continuous.continuousOn)
    (memLp_of_continuousOn_Icc hφ'.continuous.continuousOn) (memLp_of_continuousOn_Icc hφ'')
    (hasWeakLineDerivOn_of_diff hφ hφ'.continuous.continuousOn)
    (hasWeakLineDerivOn_of_diff hφ' hφ'')).choose_spec
  set w := ofC2H2 hφ hφ' hφ''
  have hv : valH2L w = toScalarL2 φ := Lp.ext <| by
    rw [valH2L_apply]
    exact hspec.1.trans (toScalarL2_ae_eq hφ.continuous.continuousOn).symm
  have hd1 : W1p.value (derivH2L w) = toScalarL2 (deriv φ) := Lp.ext <| by
    rw [derivH2L_apply, Wkp.value_derivW1pL]
    exact hspec.2.1.trans (toScalarL2_ae_eq hφ'.continuous.continuousOn).symm
  have hd2 : secondDerivH2L w = toScalarL2 (deriv (deriv φ)) := Lp.ext <| by
    rw [secondDerivH2L_apply, derivH2L_apply]
    exact (Wkp.gradient_derivW1pL_ae w).trans (hspec.2.2.trans (toScalarL2_ae_eq hφ'').symm)
  have hrep1 : W1p.intervalRepresentativeL (p := 2) zero_lt_one (h1OfH2L w) =
      ⟨fun x ↦ φ x.1, hφ.continuous.comp continuous_subtype_val⟩ :=
    (W1p.intervalRepresentativeL_eq_iff zero_lt_one (h1OfH2L w) _).2 <| by
      rw [h1OfH2L_apply, Wkp.value_lowerOrder_one, ← valH2L_apply, hv]
      filter_upwards [toScalarL2_ae_eq hφ.continuous.continuousOn,
        ae_restrict_mem measurableSet_Ioo] with x hx hm
      simpa [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hm)] using hx
  have hrep2 : W1p.intervalRepresentativeL (p := 2) zero_lt_one (derivH2L w) =
      ⟨fun x ↦ deriv φ x.1, hφ'.continuous.comp continuous_subtype_val⟩ :=
    (W1p.intervalRepresentativeL_eq_iff zero_lt_one (derivH2L w) _).2 <| by
      rw [hd1]; filter_upwards [toScalarL2_ae_eq hφ'.continuous.continuousOn,
        ae_restrict_mem measurableSet_Ioo] with x hx hm
      simpa [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hm)] using hx
  have hz0 : evalZeroH2L w = φ 0 := by rw [evalZeroH2L_apply, evalZeroL_apply, hrep1]; rfl
  have hz1 : evalOneH2L w = φ 1 := by rw [evalOneH2L_apply, evalOneL_apply, hrep1]; rfl
  have hd0 : evalZeroDerivH2L w = deriv φ 0 := by
    rw [evalZeroDerivH2L_apply, evalZeroL_apply, hrep2]; rfl
  have hd1v : evalOneDerivH2L w = deriv φ 1 := by
    rw [evalOneDerivH2L_apply, evalOneL_apply, hrep2]; rfl
  exact ⟨hv, hd2, hz0, hz1, hd0, hd1v⟩

/-- Every $C^2$ function on $[0, 1]$ belongs to `SobolevH201 = H²(0, 1)`. -/
theorem mem_H2_of_c2 {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (hφ' : Differentiable ℝ (deriv φ))
    (hφ'' : ContinuousOn (deriv (deriv φ)) (Icc 0 1)) : MemH2 (toScalarL2 φ) :=
  ⟨ofC2H2 hφ hφ' hφ'', by rw [← valH2L_apply, (ofC2H2_spec hφ hφ' hφ'').1]⟩

private lemma h2ConstOne_d1 : Differentiable ℝ (deriv (fun _ : ℝ ↦ (1 : ℝ))) := by
  rw [show deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 from funext fun _ ↦ deriv_const _ 1]
  exact differentiable_const 0

private lemma h2ConstOne_d2 : ContinuousOn (deriv (deriv (fun _ : ℝ ↦ (1 : ℝ)))) (Icc 0 1) := by
  rw [show deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 from funext fun _ ↦ deriv_const _ 1,
    show deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 from funext fun _ ↦ deriv_const _ 0]
  exact continuousOn_const

private lemma h2QuadBasis_diff : Differentiable ℝ (fun x : ℝ ↦ x ^ 2 - x) := fun x ↦
  ((hasDerivAt_pow 2 x).sub (hasDerivAt_id x)).differentiableAt

private lemma h2QuadBasis_d1 : Differentiable ℝ (deriv (fun x : ℝ ↦ x ^ 2 - x)) := by
  rw [show deriv (fun x : ℝ ↦ x ^ 2 - x) = fun x ↦ 2 * x - 1 from funext fun x ↦ by
    simp [pow_one]]
  exact (differentiable_id.const_mul 2).sub (differentiable_const 1)

private lemma h2QuadBasis_d2 : ContinuousOn (deriv (deriv (fun x : ℝ ↦ x ^ 2 - x))) (Icc 0 1) := by
  rw [show deriv (fun x : ℝ ↦ x ^ 2 - x) = fun x ↦ 2 * x - 1 from funext fun x ↦ by simp [pow_one],
    show deriv (fun x : ℝ ↦ 2 * x - 1) = fun _ ↦ 2 from funext fun x ↦ by simp]
  exact continuousOn_const

/-- Constant polynomial $1 \in H^2(0, 1)$. -/
def h2ConstOne : SobolevH201 :=
  ofC2H2 (differentiable_const 1) h2ConstOne_d1 h2ConstOne_d2

/-- Quadratic polynomial $x^2 - x \in H^2(0, 1)$. -/
def h2QuadBasis : SobolevH201 :=
  ofC2H2 h2QuadBasis_diff h2QuadBasis_d1 h2QuadBasis_d2

theorem h2ConstOne_spec : valH2L h2ConstOne = toScalarL2 (fun _ ↦ 1) ∧
    secondDerivH2L h2ConstOne = 0 ∧ evalZeroH2L h2ConstOne = 1 ∧
    evalOneH2L h2ConstOne = 1 ∧ evalZeroDerivH2L h2ConstOne = 0 ∧
    evalOneDerivH2L h2ConstOne = 0 := by
  have hd0 : deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ 1
  have hd00 : deriv (deriv (fun _ : ℝ ↦ (1 : ℝ))) = fun _ ↦ 0 := by
    rw [hd0]; exact funext fun _ ↦ deriv_const _ 0
  have hs := ofC2H2_spec (differentiable_const 1) h2ConstOne_d1 h2ConstOne_d2
  rw [show ofC2H2 (differentiable_const 1) h2ConstOne_d1 h2ConstOne_d2 = h2ConstOne from rfl] at hs
  refine ⟨hs.1, ?_, hs.2.2.1, hs.2.2.2.1, ?_, ?_⟩
  · rw [hs.2.1, hd00]; exact Lp.ext ((toScalarL2_ae_eq continuousOn_const).trans
      (Lp.coeFn_zero ℝ 2 (volume.restrict (interval01 : Set ℝ))).symm)
  · simpa [hd0] using hs.2.2.2.2.1
  · simpa [hd0] using hs.2.2.2.2.2

theorem h2QuadBasis_spec : valH2L h2QuadBasis = toScalarL2 (fun x ↦ x ^ 2 - x) ∧
    secondDerivH2L h2QuadBasis = (2 : ℝ) • valH2L h2ConstOne ∧
    evalZeroH2L h2QuadBasis = 0 ∧ evalOneH2L h2QuadBasis = 0 ∧
    evalZeroDerivH2L h2QuadBasis = -1 ∧ evalOneDerivH2L h2QuadBasis = 1 := by
  have hd1 : deriv (fun x : ℝ ↦ x ^ 2 - x) = fun x ↦ 2 * x - 1 := funext fun x ↦ by
    simp [pow_one]
  have hd2 : deriv (deriv (fun x : ℝ ↦ x ^ 2 - x)) = fun _ ↦ 2 := by
    rw [hd1]; exact funext fun x ↦ by simp
  have hs := ofC2H2_spec h2QuadBasis_diff h2QuadBasis_d1 h2QuadBasis_d2
  rw [show ofC2H2 h2QuadBasis_diff h2QuadBasis_d1 h2QuadBasis_d2 = h2QuadBasis from rfl] at hs
  refine ⟨hs.1, ?_, by simpa using hs.2.2.1, by simpa using hs.2.2.2.1,
    by simpa [hd1] using hs.2.2.2.2.1, by rw [hs.2.2.2.2.2, hd1]; norm_num⟩
  rw [hs.2.1, hd2, h2ConstOne_spec.1, ← toScalarL2_smul 2 continuousOn_const]
  exact congrArg toScalarL2 (funext fun _ ↦ by ring)

/-- Exact $H^2(0, 1)$-valued quadratic lifting `quadLiftH2 a b t = a(t) • 1 + b(t) • (x^2 - x)`. -/
def quadLiftH2 (a b : ℝ → ℝ) (t : ℝ) : SobolevH201 :=
  a t • h2ConstOne + b t • h2QuadBasis

theorem quadLiftH2_def (a b : ℝ → ℝ) (t : ℝ) :
    quadLiftH2 a b t = a t • h2ConstOne + b t • h2QuadBasis := by unfold quadLiftH2; rfl

theorem valH2L_quadLiftH2 (a b : ℝ → ℝ) (t : ℝ) :
    valH2L (quadLiftH2 a b t) = toScalarL2 (fun x ↦ quadLift a b x t) := by
  have hc2 : ContinuousOn (fun x : ℝ ↦ x ^ 2 - x) (Icc 0 1) :=
    ((continuous_id.pow 2).sub continuous_id).continuousOn
  rw [quadLiftH2, map_add, map_smul, map_smul, h2ConstOne_spec.1, h2QuadBasis_spec.1,
    ← toScalarL2_smul (a t) continuousOn_const, ← toScalarL2_smul (b t) hc2,
    ← toScalarL2_add (continuousOn_const.const_mul _) (hc2.const_mul _)]
  exact congrArg toScalarL2 (funext fun x ↦ by rw [quadLift_def]; ring)
theorem secondDerivH2L_quadLiftH2 (a b : ℝ → ℝ) (t : ℝ) :
    secondDerivH2L (quadLiftH2 a b t) = (2 * b t) • valH2L h2ConstOne := by
  rw [quadLiftH2, map_add, map_smul, map_smul, h2ConstOne_spec.2.1, smul_zero, zero_add,
    h2QuadBasis_spec.2.1, smul_smul, mul_comm]
theorem evalZeroH2L_quadLiftH2 (a b : ℝ → ℝ) (t : ℝ) :
    evalZeroH2L (quadLiftH2 a b t) = a t := by
  simp [quadLiftH2, h2ConstOne_spec.2.2.1, h2QuadBasis_spec.2.2.1]
theorem evalOneH2L_quadLiftH2 (a b : ℝ → ℝ) (t : ℝ) :
    evalOneH2L (quadLiftH2 a b t) = a t := by
  simp [quadLiftH2, h2ConstOne_spec.2.2.2.1, h2QuadBasis_spec.2.2.2.1]
theorem evalZeroDerivH2L_quadLiftH2 (a b : ℝ → ℝ) (t : ℝ) :
    evalZeroDerivH2L (quadLiftH2 a b t) = -b t := by
  simp [quadLiftH2, h2ConstOne_spec.2.2.2.2.1, h2QuadBasis_spec.2.2.2.2.1]
theorem evalOneDerivH2L_quadLiftH2 (a b : ℝ → ℝ) (t : ℝ) :
    evalOneDerivH2L (quadLiftH2 a b t) = b t := by
  simp [quadLiftH2, h2ConstOne_spec.2.2.2.2.2, h2QuadBasis_spec.2.2.2.2.2]

theorem continuousOn_quadLiftH2 {a b : ℝ → ℝ} {S : Set ℝ}
    (ha : ContinuousOn a S) (hb : ContinuousOn b S) : ContinuousOn (quadLiftH2 a b) S :=
  (ha.smul continuousOn_const).add (hb.smul continuousOn_const)

/-! ### Section 2: Norm equivalence and IBP operator domain characterizations -/

/-- Norm equivalence on $H^2(0, 1)$: `‖w‖_{H^2} ≤ C (‖w‖_{L^2} + ‖w''‖_{L^2})`. -/
theorem exists_norm_sobolevH2_le : ∃ C > (0 : ℝ), ∀ w : SobolevH201,
    ‖w‖ ≤ C * (‖valH2L w‖ + ‖secondDerivH2L w‖) := by
  obtain ⟨C₀, hC₀, hle⟩ := Wkp.exists_norm_lowerOrder_le_interval
    (a := (0 : ℝ)) (b := 1) (p := 2) (by simp) zero_lt_one (η := 1 / 2) (by norm_num)
  refine ⟨2 * max C₀ 1, by positivity, fun w ↦ ?_⟩
  have hit : ‖Wkp.iteratedGradient 1 w‖ ≤ ‖secondDerivH2L w‖ := by
    have hle_ae : ∀ᵐ x ∂volume.restrict (interval01 : Set ℝ),
        ‖Wkp.iteratedGradient 1 w x‖ ≤ ‖secondDerivH2L w x‖ := by
      filter_upwards [Wkp.gradient_derivW1pL_ae w] with x hx
      have hnorm : ‖Wkp.iteratedGradient 1 w x‖ = |Wkp.iteratedGradient 1 w x 1| := by
        refine le_antisymm ?_ (by simpa using (Wkp.iteratedGradient 1 w x).le_opNorm 1)
        refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun y ↦ ?_
        have hy := map_smul (Wkp.iteratedGradient 1 w x) y (1 : ℝ)
        rw [smul_eq_mul, mul_one] at hy
        rw [hy, smul_eq_mul, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]
      have hx' : Wkp.iteratedGradient 1 w x 1 = secondDerivH2L w x := by
        rw [secondDerivH2L_apply, derivH2L_apply]; exact hx.symm
      rw [Real.norm_eq_abs, hnorm]; exact le_of_eq (congrArg abs hx')
    rw [Lp.norm_def (f := Wkp.iteratedGradient 1 w), Lp.norm_def (f := secondDerivH2L w)]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
      (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hle_ae)
  have hw := Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 w
  have hw1 := hle w; rw [← valH2L_apply] at hw1
  have hhalf : ‖w‖ ≤ 2 * C₀ * ‖valH2L w‖ + 2 * ‖secondDerivH2L w‖ := by linarith
  have hc0 := le_max_left C₀ 1; have h1 := le_max_right C₀ 1
  nlinarith [norm_nonneg (valH2L w), norm_nonneg (secondDerivH2L w)]

theorem continuousOn_sobolevH2_of_val_secondDeriv {u : ℝ → SobolevH201} {S : Set ℝ}
    (hv : ContinuousOn (fun t ↦ valH2L (u t)) S)
    (hd2 : ContinuousOn (fun t ↦ secondDerivH2L (u t)) S) : ContinuousOn u S := by
  obtain ⟨C, hC, hnorm⟩ := exists_norm_sobolevH2_le
  intro t₀ ht₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
  obtain ⟨δ₁, hδ₁, hd₁⟩ := Metric.continuousWithinAt_iff.mp (hv t₀ ht₀) (ε / (2 * C))
    (by positivity)
  obtain ⟨δ₂, hδ₂, hd₂⟩ := Metric.continuousWithinAt_iff.mp (hd2 t₀ ht₀) (ε / (2 * C))
    (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht hdist ↦ ?_⟩
  simp only [dist_eq_norm, ← map_sub valH2L, ← map_sub secondDerivH2L] at hd₁ hd₂ hdist ⊢
  have h1 := hd₁ ht (hdist.trans_le (min_le_left _ _))
  have h2 := hd₂ ht (hdist.trans_le (min_le_right _ _))
  calc ‖u t - u t₀‖ ≤ C * (‖valH2L (u t - u t₀)‖ + ‖secondDerivH2L (u t - u t₀)‖) :=
        hnorm (u t - u t₀)
    _ < C * (ε / (2 * C) + ε / (2 * C)) := mul_lt_mul_of_pos_left (add_lt_add h1 h2) hC
    _ = ε := by field_simp [hC.ne']; norm_num

private lemma integral_mul_eq_scalarL2_inner_h2 {f g : ℝ → ℝ} {u v : ScalarL2}
    (hf : f =ᵐ[volume.restrict (interval01 : Set ℝ)] u)
    (hg : g =ᵐ[volume.restrict (interval01 : Set ℝ)] v) :
    (∫ t in (0 : ℝ)..1, f t * g t) = ⟪u, v⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae <| hf.mp <| hg.mono fun _ hgt hft ↦ by
    simp [hft, hgt, RCLike.inner_apply, mul_comm]

/-- Canonical $H^2(0, 1) \times H^1(0, 1)$ integration by parts identity. -/
theorem sobolevH2_ibp (w : SobolevH201) (v : SobolevH101) :
    ⟪W1p.gradient (h1OfH2L w), W1p.gradient v⟫_ℝ =
      evalOneDerivH2L w * evalOneL v - evalZeroDerivH2L w * evalZeroL v -
        ⟪secondDerivH2L w, W1p.value v⟫_ℝ := by
  have hibp := W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub zero_lt_one (derivH2L w) v
  have hL : (∫ t in (0 : ℝ)..1, W1p.intervalRepresentativeL (p := 2) zero_lt_one (derivH2L w)
      (projIcc 0 1 zero_le_one t) * W1p.gradient v t) =
      ⟪W1p.gradient (h1OfH2L w), W1p.gradient v⟫_ℝ :=
    integral_mul_eq_scalarL2_inner_h2 ((W1p.value_ae_eq_intervalRepresentativeL zero_lt_one
      (derivH2L w)).symm.trans (by rw [derivH2L_apply, Wkp.value_derivW1pL, ← h1OfH2L_apply]))
      EventuallyEq.rfl
  have hR : (∫ t in (0 : ℝ)..1, W1p.gradient (derivH2L w) t *
      W1p.intervalRepresentativeL (p := 2) zero_lt_one v (projIcc 0 1 zero_le_one t)) =
      ⟪secondDerivH2L w, W1p.value v⟫_ℝ :=
    integral_mul_eq_scalarL2_inner_h2 (by rw [secondDerivH2L_apply])
      (W1p.value_ae_eq_intervalRepresentativeL zero_lt_one v).symm
  rw [hL, hR, intervalTraceL_01, intervalTraceL_01] at hibp; exact hibp

private lemma mem_H2_of_formObs_test_h2 {N : ℕ} (P : MASParams N) (uH : SobolevH101)
    (u₀ op_u : ScalarL2) (hu₀ : W1p.value uH = u₀)
    (hweak : ∀ φW : SobolevH101, evalZeroL φW = 0 → evalOneL φW = 0 →
      formObs P 1 uH φW = ⟪u₀ - op_u, W1p.value φW⟫_ℝ) : ∃ w : SobolevH201,
      (Wkp.value 2 w : ℝ → ℝ) =ᵐ[volume.restrict (interval01 : Set ℝ)] u₀ ∧
      (fun x ↦ Wkp.iteratedGradient 1 w x 1) =ᵐ[volume.restrict (interval01 : Set ℝ)]
        ((1 / P.α) • (P.lam • u₀ + op_u) : ScalarL2) := by
  let u₁ : ScalarL2 := W1p.gradient uH; let u₂ : ScalarL2 := (1 / P.α) • (P.lam • u₀ + op_u)
  have hd₁ : TauCeti.HasWeakLineDerivOn volume interval01 (u₀ : ℝ → ℝ) (u₁ : ℝ → ℝ) 1 := by
    have hf := (W1p.hasWeakFDerivOn uH).hasWeakLineDerivOn 1; rw [hu₀] at hf
    exact hf.congr_ae_deriv (Eventually.of_forall fun _ ↦ by simp [u₁, innerSL_apply_apply])
  have hd₂ : TauCeti.HasWeakLineDerivOn volume interval01 (u₁ : ℝ → ℝ) (u₂ : ℝ → ℝ) 1 := by
    rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]; refine ⟨inferInstance,
      Lp.locallyIntegrableOn u₁ (by norm_num), Lp.locallyIntegrableOn u₂ (by norm_num), fun φ ↦ ?_⟩
    let φW : SobolevH101 := W1p.ofTestFunctionₗ volume interval01 2 φ
    have htr := W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one
      (W1p.ofTestFunctionₗ_mem_w1p0Submodule (p := 2) φ); rw [intervalTraceL_01] at htr
    have htr1 : evalOneL φW = 0 := congrArg Prod.snd htr
    have hA := hweak φW (congrArg Prod.fst htr) htr1
    rw [formObs_apply, htr1, mul_zero, mul_zero, add_zero, hu₀, inner_sub_left] at hA
    have hgrad : ⟪u₁, W1p.gradient φW⟫_ℝ = ∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • u₁ x := by
      rw [L2.inner_def, ← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul]
      refine integral_congr_ae ?_; filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae
        (mu := volume) (Omega := interval01) 2 φ] with x hx
      rw [W1p.gradient_ofTestFunctionₗ, hx, gradient_eq_deriv', ((φ.contDiff.differentiable
        (by simp)) x).lineDeriv_eq_fderiv, fderiv_apply_one_eq_deriv, RCLike.inner_apply,
        conj_trivial, smul_eq_mul]
    have hval (v : ScalarL2) : ⟪v, W1p.value φW⟫_ℝ = ∫ x, (φ : ℝ → ℝ) x • v x := by
      rw [L2.inner_def, ← TauCeti.setIntegral_smul_eq_integral_smul]
      exact integral_congr_ae <| (W1p.value_ofTestFunctionₗ_ae (mu := volume)
        (Omega := interval01) (p := 2) φ).mono fun x hx ↦ by simp [φW, hx]
    rw [← hval u₂, ← hgrad, show ⟪u₂, W1p.value φW⟫_ℝ = (1 / P.α) * (P.lam * ⟪u₀, W1p.value φW⟫_ℝ
      + ⟪op_u, W1p.value φW⟫_ℝ) by simp only [u₂, inner_smul_left, inner_add_left, conj_trivial]]
    field_simp [P.α_pos.ne']; linarith
  obtain ⟨w, hw0, _, hw2⟩ := Wkp.exists_two_of_hasWeakLineDerivOn
    (Lp.memLp u₀) (Lp.memLp u₁) (Lp.memLp u₂) hd₁ hd₂; exact ⟨w, hw0, hw2⟩

/-- Every element of `(opObsL2 P).domain` belongs to `SobolevH201 = H²(0, 1)`. -/
theorem mem_opObsL2_domain_H2 {N : ℕ} (P : MASParams N) (u : (opObsL2 P).domain) :
    ∃ w : SobolevH201, (Wkp.value 2 w : ℝ → ℝ) =ᵐ[volume.restrict (interval01 : Set ℝ)]
        (u : ScalarL2) ∧ (fun x ↦ Wkp.iteratedGradient 1 w x 1) =ᵐ[volume.restrict
        (interval01 : Set ℝ)] ((1 / P.α) • (P.lam • (u : ScalarL2) + opObsL2 P u) : ScalarL2) :=
  let ⟨uH, huH, hweak⟩ := exists_h1_of_mem_opObsL2_domain P u
  mem_H2_of_formObs_test_h2 P uH u.1 (opObsL2 P u) ((W1p.valueL_apply uH).symm.trans huH)
    fun φW _ _ ↦ by rw [← W1p.valueL_apply]; exact hweak φW

/-- Every element of `(opRefL2 P).domain` belongs to `SobolevH201 = H²(0, 1)`. -/
theorem mem_opRefL2_domain_H2 {N : ℕ} (P : MASParams N) (u : (opRefL2 P).domain) :
    ∃ w : SobolevH201, (Wkp.value 2 w : ℝ → ℝ) =ᵐ[volume.restrict (interval01 : Set ℝ)]
        (u : ScalarL2) ∧ (fun x ↦ Wkp.iteratedGradient 1 w x 1) =ᵐ[volume.restrict
        (interval01 : Set ℝ)] ((1 / P.α) • (P.lam • (u : ScalarL2) + opRefL2 P u) : ScalarL2) :=
  let ⟨uDR, huDR, hweak⟩ := exists_vdr_of_mem_opRefL2_domain P u
  mem_H2_of_formObs_test_h2 P uDR.1 u.1 (opRefL2 P u) ((valDRL_apply uDR).symm.trans huDR)
    fun φW h0 _ ↦ by
      have h := hweak ⟨φW, LinearMap.mem_ker.mpr h0⟩
      simpa only [formRef_apply, formObs_apply, gradDRL_apply, valDRL_apply,
        evalOneDRL_apply] using h

/-- Exact $H^2(0, 1)$ characterization of `(opObsL2 P).domain` and operator action. -/
theorem mem_opObsL2_domain_iff_h2 {N : ℕ} (P : MASParams N) (w : SobolevH201) :
    valH2L w ∈ (opObsL2 P).domain ↔
      evalZeroDerivH2L w = 0 ∧ evalOneDerivH2L w = -P.l * evalOneH2L w := by
  constructor
  · intro hw
    obtain ⟨uH, huH, hweak⟩ := exists_h1_of_mem_opObsL2_domain P ⟨valH2L w, hw⟩
    simp_rw [W1p.valueL_apply] at hweak
    have huH_eq : uH = h1OfH2L w := W1p.ext_value <| by
      rw [← W1p.valueL_apply, huH, h1OfH2L_apply, Wkp.value_lowerOrder_one, ← valH2L_apply]
    obtain ⟨w', hw'0, hw'2⟩ := mem_opObsL2_domain_H2 P ⟨valH2L w, hw⟩
    have hw'_eq : w' = w := Wkp.ext 2 ((Lp.ext hw'0).trans (valH2L_apply w))
    have hop_eq : secondDerivH2L w = (1 / P.α) • (P.lam • valH2L w + opObsL2 P ⟨_, hw⟩) :=
      Lp.ext <| by
        rw [secondDerivH2L_apply, derivH2L_apply]; rw [hw'_eq] at hw'2
        dsimp only at hw'2
        exact (Wkp.gradient_derivW1pL_ae w).trans hw'2
    have hbd (v : SobolevH101) :
        evalOneDerivH2L w * evalOneL v - evalZeroDerivH2L w * evalZeroL v =
          -P.l * evalOneH2L w * evalOneL v := by
      have hf := hweak v; rw [huH_eq, formObs_apply] at hf
      have hibp := sobolevH2_ibp w v
      have hsc : P.α * ⟪secondDerivH2L w, W1p.value v⟫_ℝ =
          P.lam * ⟪valH2L w, W1p.value v⟫_ℝ + ⟪opObsL2 P ⟨_, hw⟩, W1p.value v⟫_ℝ := by
        rw [hop_eq, inner_smul_left, conj_trivial, inner_add_left, inner_smul_left, conj_trivial]
        field_simp [P.α_pos.ne']
      rw [← evalOneH2L_apply, show W1p.value (h1OfH2L w) = valH2L w from by
        rw [h1OfH2L_apply, Wkp.value_lowerOrder_one, ← valH2L_apply], inner_sub_left] at hf
      nlinarith [P.α_pos, hf, hibp, hsc]
    let v₀ : SobolevH101 := W1p.intervalLiftL 0 1 (1, 0)
    let v₁ : SobolevH101 := W1p.intervalLiftL 0 1 (0, 1)
    have ht₀ : evalZeroL v₀ = 1 ∧ evalOneL v₀ = 0 := by
      have h := W1p.intervalTraceL_intervalLiftL (p := 2) zero_lt_one (1, 0)
      rw [intervalTraceL_01] at h; exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    have ht₁ : evalZeroL v₁ = 0 ∧ evalOneL v₁ = 1 := by
      have h := W1p.intervalTraceL_intervalLiftL (p := 2) zero_lt_one (0, 1)
      rw [intervalTraceL_01] at h; exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    have h0 := hbd v₀; rw [ht₀.1, ht₀.2, mul_zero, mul_zero, mul_one, zero_sub,
      neg_eq_zero] at h0
    have h1 := hbd v₁; rw [ht₁.1, ht₁.2, mul_zero, sub_zero, mul_one, mul_one] at h1
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩
    obtain ⟨hmem, _⟩ := mem_opObsL2_domain_of_formObs P
      (uV := h1OfH2L w) (f := P.α • secondDerivH2L w - P.lam • valH2L w) fun v ↦ by
        rw [formObs_apply, sobolevH2_ibp, h0, h1, zero_mul, sub_zero]
        simp_rw [W1p.valueL_apply]
        rw [← evalOneH2L_apply, show W1p.value (h1OfH2L w) = valH2L w from by
          rw [h1OfH2L_apply, Wkp.value_lowerOrder_one, ← valH2L_apply],
          inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left, conj_trivial,
          conj_trivial]; ring
    rwa [W1p.valueL_apply, h1OfH2L_apply, Wkp.value_lowerOrder_one, ← valH2L_apply] at hmem

theorem opObsL2_apply_h2 {N : ℕ} (P : MASParams N) (w : SobolevH201)
    (hw : valH2L w ∈ (opObsL2 P).domain) :
    opObsL2 P ⟨valH2L w, hw⟩ = P.α • secondDerivH2L w - P.lam • valH2L w := by
  obtain ⟨w', hw'0, hw'2⟩ := mem_opObsL2_domain_H2 P ⟨valH2L w, hw⟩
  have hw'_eq : w' = w := Wkp.ext 2 ((Lp.ext hw'0).trans (valH2L_apply w))
  have h2 : secondDerivH2L w = (1 / P.α) • (P.lam • valH2L w + opObsL2 P ⟨valH2L w, hw⟩) :=
    Lp.ext <| by
      rw [secondDerivH2L_apply, derivH2L_apply]; rw [hw'_eq] at hw'2
      dsimp only at hw'2
      exact (Wkp.gradient_derivW1pL_ae w).trans hw'2
  rw [h2, smul_smul, mul_one_div_cancel P.α_pos.ne', one_smul]; abel

/-- Exact $H^2(0, 1)$ characterization of `(opRefL2 P).domain` and operator action. -/
theorem mem_opRefL2_domain_iff_h2 {N : ℕ} (P : MASParams N) (w : SobolevH201) :
    valH2L w ∈ (opRefL2 P).domain ↔
      evalZeroH2L w = 0 ∧ evalOneDerivH2L w = -P.l * evalOneH2L w := by
  constructor
  · intro hw
    obtain ⟨uDR, huDR, hweak⟩ := exists_vdr_of_mem_opRefL2_domain P ⟨valH2L w, hw⟩
    have hu_eq : uDR.1 = h1OfH2L w := W1p.ext_value <| by
      rw [← valDRL_apply, huDR, h1OfH2L_apply, Wkp.value_lowerOrder_one, ← valH2L_apply]
    have hbc0 : evalZeroH2L w = 0 := by
      rw [evalZeroH2L_apply, ← hu_eq]; exact evalZeroL_of_mem_V_DR uDR
    obtain ⟨w', hw'0, hw'2⟩ := mem_opRefL2_domain_H2 P ⟨valH2L w, hw⟩
    have hw'_eq : w' = w := Wkp.ext 2 ((Lp.ext hw'0).trans (valH2L_apply w))
    have hop_eq : secondDerivH2L w = (1 / P.α) • (P.lam • valH2L w + opRefL2 P ⟨_, hw⟩) :=
      Lp.ext <| by
        rw [secondDerivH2L_apply, derivH2L_apply]; rw [hw'_eq] at hw'2
        dsimp only at hw'2
        exact (Wkp.gradient_derivW1pL_ae w).trans hw'2
    let v₁H : SobolevH101 := W1p.intervalLiftL 0 1 (0, 1)
    have ht₁ : evalZeroL v₁H = 0 ∧ evalOneL v₁H = 1 := by
      have h := W1p.intervalTraceL_intervalLiftL (p := 2) zero_lt_one (0, 1)
      rw [intervalTraceL_01] at h; exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    let v₁ : VDR := ⟨v₁H, LinearMap.mem_ker.mpr ht₁.1⟩
    have hf := hweak v₁
    rw [formRef_apply] at hf
    simp_rw [gradDRL_apply, valDRL_apply, evalOneDRL_apply] at hf
    rw [hu_eq, show v₁.1 = v₁H from rfl, sobolevH2_ibp, ht₁.1, ht₁.2, mul_zero, sub_zero,
      mul_one, mul_one, ← evalOneH2L_apply, show W1p.value (h1OfH2L w) = valH2L w from by
        rw [h1OfH2L_apply, Wkp.value_lowerOrder_one, ← valH2L_apply], inner_sub_left] at hf
    have hsc : P.α * ⟪secondDerivH2L w, W1p.value v₁H⟫_ℝ =
        P.lam * ⟪valH2L w, W1p.value v₁H⟫_ℝ + ⟪opRefL2 P ⟨_, hw⟩, W1p.value v₁H⟫_ℝ := by
      rw [hop_eq, inner_smul_left, conj_trivial, inner_add_left, inner_smul_left, conj_trivial]
      field_simp [P.α_pos.ne']
    exact ⟨hbc0, by nlinarith [P.α_pos]⟩
  · rintro ⟨h0, h1⟩
    let uDR : VDR := ⟨h1OfH2L w, LinearMap.mem_ker.mpr h0⟩
    have hu : valDRL uDR = valH2L w := by
      rw [valDRL_apply]; change W1p.value (h1OfH2L w) = valH2L w
      rw [h1OfH2L_apply, Wkp.value_lowerOrder_one, ← valH2L_apply]
    obtain ⟨hmem, _⟩ := mem_opRefL2_domain_of_formRef P (uV := uDR)
      (f := P.α • secondDerivH2L w - P.lam • valH2L w) fun v ↦ by
        rw [formRef_apply]; simp_rw [gradDRL_apply, valDRL_apply, evalOneDRL_apply]
        rw [show uDR.1 = h1OfH2L w from rfl, sobolevH2_ibp w v.1, evalZeroL_of_mem_V_DR v,
          mul_zero, sub_zero, ← evalOneH2L_apply, h1, show W1p.value (h1OfH2L w) = valH2L w from
            by rw [← valDRL_apply (⟨h1OfH2L w, _⟩ : VDR)]; exact hu,
          inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left, conj_trivial,
          conj_trivial]; ring
    rwa [hu] at hmem

theorem opRefL2_apply_h2 {N : ℕ} (P : MASParams N) (w : SobolevH201)
    (hw : valH2L w ∈ (opRefL2 P).domain) :
    opRefL2 P ⟨valH2L w, hw⟩ = P.α • secondDerivH2L w - P.lam • valH2L w := by
  obtain ⟨w', hw'0, hw'2⟩ := mem_opRefL2_domain_H2 P ⟨valH2L w, hw⟩
  have hw'_eq : w' = w := Wkp.ext 2 ((Lp.ext hw'0).trans (valH2L_apply w))
  have h2 : secondDerivH2L w = (1 / P.α) • (P.lam • valH2L w + opRefL2 P ⟨valH2L w, hw⟩) :=
    Lp.ext <| by
      rw [secondDerivH2L_apply, derivH2L_apply]; rw [hw'_eq] at hw'2
      dsimp only at hw'2
      exact (Wkp.gradient_derivW1pL_ae w).trans hw'2
  rw [h2, smul_smul, mul_one_div_cancel P.α_pos.ne', one_smul]; abel

/-- Exact $H^2(0, 1)^N$ characterization of `(opAL2 P).domain` and operator action. -/
theorem mem_opAL2_domain_iff_h2 {N : ℕ} [NeZero N] (P : MASParams N) (W : Fin N → SobolevH201) :
    (WithLp.toLp 2 fun i ↦ valH2L (W i)) ∈ (opAL2 P).domain ↔
      ∀ i : Fin N, evalZeroH2L (W i) = 0 ∧
        evalOneDerivH2L (W i) = -P.l * evalOneH2L (W i) + P.k i * evalOneH2L (W (prevAgent i)) := by
  let u : StateSpaceL2 N := WithLp.toLp 2 fun i ↦ valH2L (W i)
  constructor
  · intro hu
    obtain ⟨ΦV, hΦV, hweak⟩ := exists_stateV_DR_of_mem_opAL2_domain P ⟨u, hu⟩
    have hΦ_eq (i : Fin N) : (ΦV i).1 = h1OfH2L (W i) := W1p.ext_value <| by
      have hi := congrArg (fun z : StateSpaceL2 N ↦ z i) hΦV
      rw [stateValL_apply, valDRL_apply] at hi
      rw [hi]; change valH2L (W i) = W1p.value (h1OfH2L (W i))
      rw [valH2L_apply, h1OfH2L_apply, Wkp.value_lowerOrder_one]
    have hbc0 (i : Fin N) : evalZeroH2L (W i) = 0 := by
      rw [evalZeroH2L_apply, ← hΦ_eq i]; exact evalZeroL_of_mem_V_DR (ΦV i)
    have h2 i := mem_opAL2_domain_H2 P ⟨u, hu⟩ i
    have hop_eq (i : Fin N) : secondDerivH2L (W i) =
        (1 / P.α) • (P.lam • valH2L (W i) + opAL2 P ⟨u, hu⟩ i) := by
      obtain ⟨w', hw'0, hw'2⟩ := h2 i
      have hw'_eq : w' = W i := Wkp.ext 2 ((Lp.ext hw'0).trans (valH2L_apply (W i)))
      rw [hw'_eq] at hw'2
      dsimp only [u] at hw'2
      exact Lp.ext <| by rw [secondDerivH2L_apply, derivH2L_apply]; exact
        (Wkp.gradient_derivW1pL_ae (W i)).trans hw'2
    let v₁H : SobolevH101 := W1p.intervalLiftL 0 1 (0, 1)
    have ht₁ : evalZeroL v₁H = 0 ∧ evalOneL v₁H = 1 := by
      have h := W1p.intervalTraceL_intervalLiftL (p := 2) zero_lt_one (0, 1)
      rw [intervalTraceL_01] at h; exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    let v₁ : VDR := ⟨v₁H, LinearMap.mem_ker.mpr ht₁.1⟩
    refine fun i ↦ ⟨hbc0 i, ?_⟩
    let Ψ : StateSpaceVDR N := WithLp.toLp 2 (Pi.single i v₁)
    have hpick {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : Fin N → E)
        (b : VDR →L[ℝ] E) : (∑ j, ⟪a j, b (Ψ j)⟫_ℝ) = ⟪a i, b v₁⟫_ℝ :=
      (Finset.sum_eq_single i (fun j _ hj ↦ by simp [Ψ, Pi.single_eq_of_ne hj])
        (fun h ↦ absurd (Finset.mem_univ i) h)).trans (by simp [Ψ])
    have hw := hweak Ψ; rw [formA_apply, PiLp.inner_apply] at hw
    rw [hpick (fun j ↦ gradDRL (ΦV j)) gradDRL, hpick (fun j ↦ valDRL (ΦV j)) valDRL] at hw
    simp_rw [PiLp.sub_apply, stateValL_apply] at hw
    rw [hpick (fun j ↦ u j - opAL2 P ⟨u, hu⟩ j) valDRL] at hw
    have hbd_sum : (∑ j : Fin N, (P.l * evalOneDRL (ΦV j) -
        P.k j * evalOneDRL (ΦV (prevAgent j))) * evalOneDRL (Ψ j)) =
        P.l * evalOneH2L (W i) - P.k i * evalOneH2L (W (prevAgent i)) :=
      (Finset.sum_eq_single i (fun j _ hj ↦ by
        simp [Ψ, Pi.single_eq_of_ne hj]) (fun h ↦ absurd (Finset.mem_univ i) h)).trans <| by
        simp only [Ψ, Pi.single_eq_same, evalOneDRL_apply, v₁, ht₁.2, mul_one, hΦ_eq]; rfl
    rw [hbd_sum] at hw
    simp_rw [gradDRL_apply, valDRL_apply] at hw
    rw [hΦ_eq i, sobolevH2_ibp (W i) v₁.1, show v₁.1 = v₁H from rfl, ht₁.1, ht₁.2, mul_zero,
      sub_zero, mul_one, show W1p.value (h1OfH2L (W i)) = valH2L (W i) from by
        rw [h1OfH2L_apply, Wkp.value_lowerOrder_one, ← valH2L_apply],
      inner_sub_left] at hw
    dsimp only [u] at hw
    have hsc : P.α * ⟪secondDerivH2L (W i), W1p.value v₁H⟫_ℝ =
        P.lam * ⟪valH2L (W i), W1p.value v₁H⟫_ℝ + ⟪opAL2 P ⟨u, hu⟩ i, W1p.value v₁H⟫_ℝ := by
      rw [hop_eq i, inner_smul_left, conj_trivial, inner_add_left, inner_smul_left, conj_trivial]
      field_simp [P.α_pos.ne']
    nlinarith [P.α_pos]
  · intro hbc
    let ΦV : StateSpaceVDR N := WithLp.toLp 2 fun i ↦
      ⟨h1OfH2L (W i), LinearMap.mem_ker.mpr (hbc i).1⟩
    have hval : stateValL N ΦV = u := PiLp.ext fun i ↦ by
      rw [stateValL_apply]; change valDRL (ΦV i) = valH2L (W i)
      rw [valDRL_apply]; change W1p.value (h1OfH2L (W i)) = valH2L (W i)
      rw [h1OfH2L_apply, Wkp.value_lowerOrder_one, ← valH2L_apply]
    obtain ⟨hmem, _⟩ := mem_opAL2_domain_of_formA P (uV := ΦV)
      (f := WithLp.toLp 2 fun i ↦ P.α • secondDerivH2L (W i) - P.lam • valH2L (W i)) fun Ψ ↦ by
        rw [formA_apply, PiLp.inner_apply, hval]
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp_rw [gradDRL_apply, valDRL_apply, evalOneDRL_apply, stateValL_apply]
        rw [show (ΦV i).1 = h1OfH2L (W i) from rfl, sobolevH2_ibp (W i) (Ψ i).1,
          evalZeroL_of_mem_V_DR (Ψ i), mul_zero, sub_zero, (hbc i).2,
          PiLp.sub_apply]
        have he1 (j : Fin N) : evalOneL (ΦV j).1 = evalOneH2L (W j) := rfl
        rw [he1 i, he1 (prevAgent i)]
        dsimp only [u]
        rw [show W1p.value (h1OfH2L (W i)) = valH2L (W i) from by
          rw [h1OfH2L_apply, Wkp.value_lowerOrder_one, ← valH2L_apply]]
        simp_rw [valDRL_apply]
        rw [inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left,
          conj_trivial, conj_trivial]; ring
    rwa [hval] at hmem

theorem opAL2_apply_h2 {N : ℕ} [NeZero N] (P : MASParams N) (W : Fin N → SobolevH201)
    (hu : (WithLp.toLp 2 fun i ↦ valH2L (W i)) ∈ (opAL2 P).domain) (i : Fin N) :
    opAL2 P ⟨WithLp.toLp 2 fun j ↦ valH2L (W j), hu⟩ i =
      P.α • secondDerivH2L (W i) - P.lam • valH2L (W i) := by
  obtain ⟨w', hw'0, hw'2⟩ := mem_opAL2_domain_H2 P ⟨_, hu⟩ i
  have hw'_eq : w' = W i := Wkp.ext 2 ((Lp.ext hw'0).trans (valH2L_apply (W i)))
  rw [hw'_eq] at hw'2
  dsimp only at hw'2
  have h2 : secondDerivH2L (W i) =
      (1 / P.α) • (P.lam • valH2L (W i) + opAL2 P ⟨_, hu⟩ i) :=
    Lp.ext <| by rw [secondDerivH2L_apply, derivH2L_apply]; exact
      (Wkp.gradient_derivW1pL_ae (W i)).trans hw'2
  rw [h2, smul_smul, mul_one_div_cancel P.α_pos.ne', one_smul]; abel

/-! ### Section 3: Un-lifted $H^2(0, 1) \cap C^1_t(L^2(0, 1))$ PDE predicates & bridges -/

/-- Canonical temporal derivative in $L^2(0, 1)$ on $[0, \infty)$. -/
def timeDerivL2 (u : ℝ → SobolevH201) (t : ℝ) : ScalarL2 :=
  derivWithin (fun s ↦ valH2L (u s)) (Ici 0) t

theorem timeDerivL2_def (u : ℝ → SobolevH201) (t : ℝ) :
    timeDerivL2 u t = derivWithin (fun s ↦ valH2L (u s)) (Ici 0) t := by unfold timeDerivL2; rfl

/-- Regularity predicate $u \in C(\mathbb{R}_{\ge 0}; H^2(0, 1)) \cap
C^1(\mathbb{R}_{\ge 0}; L^2(0, 1))$. -/
structure IsH2C1Solution (u : ℝ → SobolevH201) : Prop where
  /-- Continuity in $H^2(0, 1)$ on $[0, \infty)$. -/
  continuousOn_h2 : ContinuousOn u (Ici 0)
  /-- Right/interval differentiability in $L^2(0, 1)$ on $[0, \infty)$. -/
  differentiableOn_l2 : DifferentiableOn ℝ (fun s ↦ valH2L (u s)) (Ici 0)
  /-- Continuity of the time derivative in $L^2(0, 1)$ on $[0, \infty)$. -/
  continuousOn_deriv_l2 : ContinuousOn (timeDerivL2 u) (Ici 0)

theorem IsH2C1Solution.hasDerivWithinAt {u : ℝ → SobolevH201} (hu : IsH2C1Solution u)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ valH2L (u s)) (timeDerivL2 u t) (Ici 0) t :=
  (hu.differentiableOn_l2 t ht).hasDerivWithinAt

theorem IsH2C1Solution.timeDerivL2_eq_of_hasDerivWithinAt {u : ℝ → SobolevH201}
    {u' : ℝ → ScalarL2} (hd : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt (fun s ↦ valH2L (u s)) (u' t)
      (Ici 0) t) {t : ℝ} (ht : 0 ≤ t) : timeDerivL2 u t = u' t :=
  (hd t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)

theorem IsH2C1Solution.add {u v : ℝ → SobolevH201} (hu : IsH2C1Solution u)
    (hv : IsH2C1Solution v) : IsH2C1Solution (fun t ↦ u t + v t) where
  continuousOn_h2 := hu.continuousOn_h2.add hv.continuousOn_h2
  differentiableOn_l2 := fun t ht ↦
    (((hu.hasDerivWithinAt ht).add (hv.hasDerivWithinAt ht)).congr
      (fun s _ ↦ map_add valH2L (u s) (v s)) (map_add valH2L (u t) (v t))).differentiableWithinAt
  continuousOn_deriv_l2 := (hu.continuousOn_deriv_l2.add hv.continuousOn_deriv_l2).congr
    fun t ht ↦ (((hu.hasDerivWithinAt ht).add (hv.hasDerivWithinAt ht)).congr
      (fun s _ ↦ map_add valH2L (u s) (v s)) (map_add valH2L (u t) (v t))).derivWithin
      (uniqueDiffOn_Ici 0 t ht)

theorem IsH2C1Solution.sub {u v : ℝ → SobolevH201} (hu : IsH2C1Solution u)
    (hv : IsH2C1Solution v) : IsH2C1Solution (fun t ↦ u t - v t) where
  continuousOn_h2 := hu.continuousOn_h2.sub hv.continuousOn_h2
  differentiableOn_l2 := fun t ht ↦
    (((hu.hasDerivWithinAt ht).sub (hv.hasDerivWithinAt ht)).congr
      (fun s _ ↦ map_sub valH2L (u s) (v s)) (map_sub valH2L (u t) (v t))).differentiableWithinAt
  continuousOn_deriv_l2 := (hu.continuousOn_deriv_l2.sub hv.continuousOn_deriv_l2).congr
    fun t ht ↦ (((hu.hasDerivWithinAt ht).sub (hv.hasDerivWithinAt ht)).congr
      (fun s _ ↦ map_sub valH2L (u s) (v s)) (map_sub valH2L (u t) (v t))).derivWithin
      (uniqueDiffOn_Ici 0 t ht)

theorem isH2C1Solution_quadLiftH2 {a b : ℝ → ℝ} (ha : IsC1OnIci a) (hb : IsC1OnIci b) :
    IsH2C1Solution (quadLiftH2 a b) where
  continuousOn_h2 := continuousOn_quadLiftH2 ha.1.continuousOn hb.1.continuousOn
  differentiableOn_l2 := fun t ht ↦
    ((((ha.1 t ht).hasDerivWithinAt.smul_const (valH2L h2ConstOne)).add
      ((hb.1 t ht).hasDerivWithinAt.smul_const (valH2L h2QuadBasis))).congr
      (fun s _ ↦ by dsimp only [quadLiftH2]; rw [map_add, map_smul, map_smul]; rfl)
      (by dsimp only [quadLiftH2]; rw [map_add, map_smul, map_smul]; rfl)).differentiableWithinAt
  continuousOn_deriv_l2 := ((ha.2.smul continuousOn_const).add
    (hb.2.smul continuousOn_const)).congr fun t ht ↦
      ((((ha.1 t ht).hasDerivWithinAt.smul_const (valH2L h2ConstOne)).add
        ((hb.1 t ht).hasDerivWithinAt.smul_const (valH2L h2QuadBasis))).congr
        (fun s _ ↦ by dsimp only [quadLiftH2]; rw [map_add, map_smul, map_smul]; rfl)
        (by dsimp only [quadLiftH2]; rw [map_add, map_smul, map_smul]; rfl)).derivWithin
        (uniqueDiffOn_Ici 0 t ht)

theorem timeDerivL2_quadLiftH2 {a b : ℝ → ℝ} (ha : IsC1OnIci a) (hb : IsC1OnIci b)
    {t : ℝ} (ht : 0 ≤ t) : timeDerivL2 (quadLiftH2 a b) t =
    derivWithin a (Ici 0) t • valH2L h2ConstOne +
      derivWithin b (Ici 0) t • valH2L h2QuadBasis :=
  ((((ha.1 t ht).hasDerivWithinAt.smul_const (valH2L h2ConstOne)).add
    ((hb.1 t ht).hasDerivWithinAt.smul_const (valH2L h2QuadBasis))).congr
    (fun s _ ↦ by dsimp only [quadLiftH2]; rw [map_add, map_smul, map_smul]; rfl)
    (by dsimp only [quadLiftH2]; rw [map_add, map_smul, map_smul]; rfl)).derivWithin
    (uniqueDiffOn_Ici 0 t ht)

/-- $H^2(0, 1)$ compatibility conditions (Equations (11a)–(11d)). -/
structure H2CompatibilityConditions {N : ℕ} [NeZero N] (P : MASParams N)
    (u₀ v₀ qHat₀ : Fin N → SobolevH201) (uRef₀ : SobolevH201)
    (q d₀ d₁ : Fin N → ℝ → ℝ) (r : ℝ → ℝ) : Prop where
  cc_tracking_left : ∀ i : Fin N,
    evalZeroH2L (u₀ i - uRef₀) = q i 0 + d₀ i 0 - evalZeroH2L (qHat₀ i)
  cc_tracking_right : ∀ i : Fin N,
    evalOneDerivH2L (u₀ i - uRef₀) = -P.l * evalOneH2L (u₀ i - uRef₀) +
      P.k i * evalOneH2L (u₀ (prevAgent i) - uRef₀) + d₁ i 0
  cc_ref_left : evalZeroH2L uRef₀ = r 0
  cc_ref_right : evalOneDerivH2L uRef₀ = -P.l * evalOneH2L uRef₀
  cc_aux_left : ∀ i : Fin N,
    evalZeroH2L (v₀ i) = r 0 - evalZeroH2L (qHat₀ i) + d₀ i 0
  cc_aux_right : ∀ i : Fin N, evalOneDerivH2L (v₀ i) = -P.l * evalOneH2L (v₀ i) +
    P.k i * evalOneH2L (u₀ (prevAgent i) - uRef₀) + d₁ i 0

/-- Genuine $C(\mathbb{R}_{\ge 0}; H^2(0, 1)) \cap C^1(\mathbb{R}_{\ge 0}; L^2(0, 1))$ solution
predicate for the tracking-error $\widetilde{u}^{(i)}$-system (Equation (9)). -/
structure IsH2TrackingErrorSolution {N : ℕ} [NeZero N] (P : MASParams N)
    (uTilde : Fin N → ℝ → SobolevH201) (qHatTrace : Fin N → ℝ → ℝ)
    (fL2 : Fin N → ℝ → ScalarL2) (q d₀ d₁ : Fin N → ℝ → ℝ)
    (uTilde₀ : Fin N → SobolevH201) : Prop where
  reg : ∀ i : Fin N, IsH2C1Solution (uTilde i)
  pde : ∀ i : Fin N, ∀ t : ℝ, 0 ≤ t → timeDerivL2 (uTilde i) t =
    P.α • secondDerivH2L (uTilde i t) - P.lam • valH2L (uTilde i t) + fL2 i t
  bc_left : ∀ i : Fin N, ∀ t : ℝ, 0 < t → evalZeroH2L (uTilde i t) = q i t + d₀ i t - qHatTrace i t
  bc_right : ∀ i : Fin N, ∀ t : ℝ, 0 < t → evalOneDerivH2L (uTilde i t) =
    -P.l * evalOneH2L (uTilde i t) + P.k i * evalOneH2L (uTilde (prevAgent i) t) + d₁ i t
  ic : ∀ i : Fin N, uTilde i 0 = uTilde₀ i

/-- Genuine $C(\mathbb{R}_{\ge 0}; (H^2(0, 1))^4) \cap C^1(\mathbb{R}_{\ge 0}; (L^2(0, 1))^4)$
solution predicate for the closed-loop $(u^{(i)}, u^{\mathrm{ref}}, v^{(i)}, \hat{q}^{(i)})$-system
(Equations (1)–(4), (6)). -/
structure IsH2ClosedLoopSolution {N : ℕ} [NeZero N] (P : MASParams N)
    (u : Fin N → ℝ → SobolevH201) (uRef : ℝ → SobolevH201)
    (v qHat : Fin N → ℝ → SobolevH201) (fL2 : Fin N → ℝ → ScalarL2)
    (q d₀ d₁ : Fin N → ℝ → ℝ) (r : ℝ → ℝ) (u₀ : Fin N → SobolevH201)
    (uRef₀ : SobolevH201) (v₀ qHat₀ : Fin N → SobolevH201) : Prop where
  reg_u : ∀ i : Fin N, IsH2C1Solution (u i)
  reg_uRef : IsH2C1Solution uRef
  reg_v : ∀ i : Fin N, IsH2C1Solution (v i)
  reg_qHat : ∀ i : Fin N, IsH2C1Solution (qHat i)
  pde_u : ∀ i : Fin N, ∀ t : ℝ, 0 ≤ t → timeDerivL2 (u i) t =
    P.α • secondDerivH2L (u i t) - P.lam • valH2L (u i t) + fL2 i t
  bc_u_left : ∀ i : Fin N, ∀ t : ℝ, 0 < t →
    evalZeroH2L (u i t) = q i t + (r t - evalZeroH2L (qHat i t) + d₀ i t)
  bc_u_right : ∀ i : Fin N, ∀ t : ℝ, 0 < t → evalOneDerivH2L (u i t) =
    -P.l * evalOneH2L (u i t) + P.k i * (evalOneH2L (u (prevAgent i) t) - evalOneH2L (uRef t)) +
      d₁ i t
  ic_u : ∀ i : Fin N, u i 0 = u₀ i
  pde_uRef : ∀ t : ℝ, 0 ≤ t → timeDerivL2 uRef t =
    P.α • secondDerivH2L (uRef t) - P.lam • valH2L (uRef t)
  bc_uRef_left : ∀ t : ℝ, 0 < t → evalZeroH2L (uRef t) = r t
  bc_uRef_right : ∀ t : ℝ, 0 < t → evalOneDerivH2L (uRef t) = -P.l * evalOneH2L (uRef t)
  ic_uRef : uRef 0 = uRef₀
  pde_v : ∀ i : Fin N, ∀ t : ℝ, 0 ≤ t → timeDerivL2 (v i) t =
    P.α • secondDerivH2L (v i t) - P.lam • valH2L (v i t)
  bc_v_left : ∀ i : Fin N, ∀ t : ℝ, 0 < t →
    evalZeroH2L (v i t) = r t - evalZeroH2L (qHat i t) + d₀ i t
  bc_v_right : ∀ i : Fin N, ∀ t : ℝ, 0 < t → evalOneDerivH2L (v i t) =
    -P.l * evalOneH2L (v i t) + P.k i * (evalOneH2L (u (prevAgent i) t) - evalOneH2L (uRef t)) +
      d₁ i t
  ic_v : ∀ i : Fin N, v i 0 = v₀ i
  pde_qHat : ∀ i : Fin N, ∀ t : ℝ, 0 ≤ t → timeDerivL2 (qHat i) t =
    P.α • secondDerivH2L (qHat i t) - P.lam • valH2L (qHat i t)
  bc_qHat_left : ∀ i : Fin N, ∀ t : ℝ, 0 < t →
    evalZeroDerivH2L (qHat i t) = evalZeroDerivH2L (u i t) - evalZeroDerivH2L (v i t)
  bc_qHat_right : ∀ i : Fin N, ∀ t : ℝ, 0 < t →
    evalOneDerivH2L (qHat i t) = -P.l * evalOneH2L (qHat i t)
  ic_qHat : ∀ i : Fin N, qHat i 0 = qHat₀ i

/-! ### Section 4: $C^1([0,\infty); E)$, $C^2([0,\infty); E)$, and $C^3([0,\infty); E)$ calculus -/

theorem IsC1OnIci.continuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E} (hF : IsC1OnIci F) : ContinuousOn F (Ici 0) :=
  hF.1.continuousOn

theorem IsC1OnIci.hasDerivWithinAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E} (hF : IsC1OnIci F) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt F (derivWithin F (Ici 0) t) (Ici 0) t :=
  (hF.1 t ht).hasDerivWithinAt

theorem IsC1OnIci.derivWithin_eq_of_hasDerivWithinAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F F' : ℝ → E}
    (hd : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt F (F' t) (Ici 0) t) :
    Set.EqOn (derivWithin F (Ici 0)) F' (Ici 0) :=
  fun t ht ↦ (hd t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)

theorem IsC1OnIci.of_hasDerivWithinAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F F' : ℝ → E} (hF' : ContinuousOn F' (Ici 0))
    (hd : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt F (F' t) (Ici 0) t) : IsC1OnIci F :=
  ⟨fun t ht ↦ (hd t ht).differentiableWithinAt,
    hF'.congr (IsC1OnIci.derivWithin_eq_of_hasDerivWithinAt hd)⟩

theorem IsC1OnIci.congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : ℝ → E} (hG : IsC1OnIci G) (heq : Set.EqOn F G (Ici 0)) : IsC1OnIci F :=
  IsC1OnIci.of_hasDerivWithinAt hG.2 fun _ ht ↦
    (hG.hasDerivWithinAt ht).congr (fun _ hs ↦ heq hs) (heq ht)

theorem IsC1OnIci.derivWithin_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : ℝ → E} (hG : IsC1OnIci G) (heq : Set.EqOn F G (Ici 0)) :
    Set.EqOn (derivWithin F (Ici 0)) (derivWithin G (Ici 0)) (Ici 0) :=
  fun t ht ↦ ((hG.hasDerivWithinAt ht).congr (fun _ hs ↦ heq hs) (heq ht)).derivWithin
    (uniqueDiffOn_Ici 0 t ht)

theorem IsC2OnIci.congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : ℝ → E} (hG : IsC2OnIci G) (heq : Set.EqOn F G (Ici 0)) : IsC2OnIci F :=
  ⟨hG.1.congr heq, hG.2.congr (hG.1.derivWithin_congr heq)⟩

theorem IsC3OnIci.congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : ℝ → E} (hG : IsC3OnIci G) (heq : Set.EqOn F G (Ici 0)) : IsC3OnIci F :=
  ⟨hG.1.congr heq, hG.2.congr (hG.1.derivWithin_congr heq)⟩

theorem IsC2OnIci.isC1OnIci {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E} (hF : IsC2OnIci F) : IsC1OnIci F := hF.1

theorem IsC3OnIci.isC2OnIci {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E} (hF : IsC3OnIci F) : IsC2OnIci F := ⟨hF.1, hF.2.1⟩

theorem isC1OnIci_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : E) :
    IsC1OnIci (fun _ : ℝ ↦ c) :=
  IsC1OnIci.of_hasDerivWithinAt continuousOn_const fun t _ ↦ hasDerivWithinAt_const t _ c

theorem isC2OnIci_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : E) :
    IsC2OnIci (fun _ : ℝ ↦ c) :=
  ⟨isC1OnIci_const c, (isC1OnIci_const (0 : E)).congr fun t ht ↦
    ((hasDerivWithinAt_const t (Ici 0) c).derivWithin (uniqueDiffOn_Ici 0 t ht))⟩

theorem isC3OnIci_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : E) :
    IsC3OnIci (fun _ : ℝ ↦ c) :=
  ⟨isC1OnIci_const c, (isC2OnIci_const (0 : E)).congr fun t ht ↦
    ((hasDerivWithinAt_const t (Ici 0) c).derivWithin (uniqueDiffOn_Ici 0 t ht))⟩

theorem IsC1OnIci.comp_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {g : ℝ → E} (hg : IsC1OnIci g) :
    IsC1OnIci (fun t ↦ L (g t)) :=
  IsC1OnIci.of_hasDerivWithinAt (L.continuous.comp_continuousOn hg.2) fun t ht ↦
    L.hasFDerivAt.comp_hasDerivWithinAt t (hg.hasDerivWithinAt ht)

theorem IsC1OnIci.derivWithin_comp_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {g : ℝ → E} (hg : IsC1OnIci g) :
    Set.EqOn (derivWithin (fun t ↦ L (g t)) (Ici 0))
      (fun t ↦ L (derivWithin g (Ici 0) t)) (Ici 0) :=
  IsC1OnIci.derivWithin_eq_of_hasDerivWithinAt fun t ht ↦
    L.hasFDerivAt.comp_hasDerivWithinAt t (hg.hasDerivWithinAt ht)

theorem IsC2OnIci.comp_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {g : ℝ → E} (hg : IsC2OnIci g) :
    IsC2OnIci (fun t ↦ L (g t)) :=
  ⟨hg.1.comp_clm L, (hg.2.comp_clm L).congr (hg.1.derivWithin_comp_clm L)⟩

theorem IsC3OnIci.comp_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {g : ℝ → E} (hg : IsC3OnIci g) :
    IsC3OnIci (fun t ↦ L (g t)) :=
  ⟨hg.1.comp_clm L, (hg.2.comp_clm L).congr (hg.1.derivWithin_comp_clm L)⟩

theorem IsC1OnIci.add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : ℝ → E} (hF : IsC1OnIci F) (hG : IsC1OnIci G) : IsC1OnIci (fun t ↦ F t + G t) :=
  IsC1OnIci.of_hasDerivWithinAt (hF.2.add hG.2) fun _ ht ↦
    (hF.hasDerivWithinAt ht).add (hG.hasDerivWithinAt ht)

theorem IsC1OnIci.derivWithin_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : ℝ → E} (hF : IsC1OnIci F) (hG : IsC1OnIci G) :
    Set.EqOn (derivWithin (fun t ↦ F t + G t) (Ici 0))
      (fun t ↦ derivWithin F (Ici 0) t + derivWithin G (Ici 0) t) (Ici 0) :=
  IsC1OnIci.derivWithin_eq_of_hasDerivWithinAt fun _ ht ↦
    (hF.hasDerivWithinAt ht).add (hG.hasDerivWithinAt ht)

theorem IsC2OnIci.add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : ℝ → E} (hF : IsC2OnIci F) (hG : IsC2OnIci G) : IsC2OnIci (fun t ↦ F t + G t) :=
  ⟨hF.1.add hG.1, (hF.2.add hG.2).congr (hF.1.derivWithin_add hG.1)⟩

theorem IsC3OnIci.add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : ℝ → E} (hF : IsC3OnIci F) (hG : IsC3OnIci G) : IsC3OnIci (fun t ↦ F t + G t) :=
  ⟨hF.1.add hG.1, (hF.2.add hG.2).congr (hF.1.derivWithin_add hG.1)⟩

theorem IsC1OnIci.sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : ℝ → E} (hF : IsC1OnIci F) (hG : IsC1OnIci G) : IsC1OnIci (fun t ↦ F t - G t) :=
  IsC1OnIci.of_hasDerivWithinAt (hF.2.sub hG.2) fun _ ht ↦
    (hF.hasDerivWithinAt ht).sub (hG.hasDerivWithinAt ht)

theorem IsC1OnIci.derivWithin_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : ℝ → E} (hF : IsC1OnIci F) (hG : IsC1OnIci G) :
    Set.EqOn (derivWithin (fun t ↦ F t - G t) (Ici 0))
      (fun t ↦ derivWithin F (Ici 0) t - derivWithin G (Ici 0) t) (Ici 0) :=
  IsC1OnIci.derivWithin_eq_of_hasDerivWithinAt fun _ ht ↦
    (hF.hasDerivWithinAt ht).sub (hG.hasDerivWithinAt ht)

theorem IsC2OnIci.sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : ℝ → E} (hF : IsC2OnIci F) (hG : IsC2OnIci G) : IsC2OnIci (fun t ↦ F t - G t) :=
  ⟨hF.1.sub hG.1, (hF.2.sub hG.2).congr (hF.1.derivWithin_sub hG.1)⟩

theorem IsC3OnIci.sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : ℝ → E} (hF : IsC3OnIci F) (hG : IsC3OnIci G) : IsC3OnIci (fun t ↦ F t - G t) :=
  ⟨hF.1.sub hG.1, (hF.2.sub hG.2).congr (hF.1.derivWithin_sub hG.1)⟩

theorem IsC1OnIci.const_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) {F : ℝ → E} (hF : IsC1OnIci F) : IsC1OnIci (fun t ↦ c • F t) :=
  hF.comp_clm (c • ContinuousLinearMap.id ℝ E)

theorem IsC2OnIci.const_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) {F : ℝ → E} (hF : IsC2OnIci F) : IsC2OnIci (fun t ↦ c • F t) :=
  hF.comp_clm (c • ContinuousLinearMap.id ℝ E)

theorem IsC1OnIci.smul_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ → ℝ} (ha : IsC1OnIci a) (v : E) : IsC1OnIci (fun t ↦ a t • v) :=
  ha.comp_clm (ContinuousLinearMap.id ℝ ℝ |>.smulRight v)

theorem IsC2OnIci.smul_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ → ℝ} (ha : IsC2OnIci a) (v : E) : IsC2OnIci (fun t ↦ a t • v) :=
  ha.comp_clm (ContinuousLinearMap.id ℝ ℝ |>.smulRight v)

theorem isC1OnIci_of_isC1Ici {g : ℝ → ℝ} (hg : IsC1Ici g) : IsC1OnIci g :=
  IsC1OnIci.of_hasDerivWithinAt hg.2.2 fun t _ ↦ (hg.2.1 t).hasDerivAt.hasDerivWithinAt

theorem derivWithin_eq_deriv_of_isC1Ici {g : ℝ → ℝ} (hg : IsC1Ici g) {t : ℝ} (ht : 0 ≤ t) :
    derivWithin g (Ici 0) t = deriv g t :=
  ((hg.2.1 t).hasDerivAt.hasDerivWithinAt).derivWithin (uniqueDiffOn_Ici 0 t ht)

theorem isC1OnIci_toStateSpaceL2 {N : ℕ} {g : Fin N → ℝ → ScalarL2} (hg : ∀ i, IsC1OnIci (g i)) :
    IsC1OnIci (fun t ↦ WithLp.toLp 2 fun i ↦ g i t) := by
  let E : (Fin N → ScalarL2) →L[ℝ] StateSpaceL2 N :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ScalarL2)).symm.toContinuousLinearMap
  refine IsC1OnIci.of_hasDerivWithinAt (E.continuous.comp_continuousOn
      (continuousOn_pi.mpr fun i ↦ (hg i).2)) fun t ht ↦ E.hasFDerivAt.comp_hasDerivWithinAt t
    (hasDerivWithinAt_pi.mpr fun i ↦ (hg i).hasDerivWithinAt ht)

theorem eq_on_Ici_of_eq_on_Ioi {E : Type*} [NormedAddCommGroup E] {g₁ g₂ : ℝ → E}
    (hg₁ : ContinuousOn g₁ (Ici 0)) (hg₂ : ContinuousOn g₂ (Ici 0))
    (hgt : ∀ t : ℝ, 0 < t → g₁ t = g₂ t) {t : ℝ} (ht : 0 ≤ t) : g₁ t = g₂ t :=
  ht.eq_or_lt.elim (fun h ↦ h ▸ tendsto_nhds_unique
    ((hg₁ 0 self_mem_Ici).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self))
    (((hg₂ 0 self_mem_Ici).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)).congr' <| by
      filter_upwards [self_mem_nhdsWithin] with s hs; exact (hgt s hs).symm)) (hgt t)

attribute [nolint defsWithUnderscore]
  MemH2 IsC1Ici IsC2On IsC1L2 IsC1OnIci IsC2OnIci IsC3OnIci
  WellPosedMild WellPosedClassical
  valH2L h1OfH2L derivH2L secondDerivH2L repH2L derivRepH2L
  evalZeroH2L evalOneH2L evalZeroDerivH2L evalOneDerivH2L ofC2H2
  h2ConstOne h2QuadBasis quadLiftH2 timeDerivL2

end Papers.arxiv_2605_19992
end
