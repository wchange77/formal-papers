module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baoli Shi, Zhi-Feng Pang, and Jing Xu,
   "Image segmentation based on the hybrid total variation model and the K-means clustering
   strategy", arXiv:1605.09116 (v1), https://arxiv.org/abs/1605.09116. Original paper copyright
   (c) 2016 Baoli Shi, Zhi-Feng Pang, and Jing Xu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1605_09116.HessianVariation
public import TauCeti.Analysis.BoundedVariation.Space
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation

/-!
# The Second-Order Bounded Variation Banach Space `BV²(Ω)`

Formalization under standard Lean axioms of the second-order bounded variation predicate `MemBV2`,
the Banach space `BV2 Ω` equipped with the norm `‖u‖_{BV²(Ω)} = ‖u‖_{BV(Ω)} + |D²u|(Ω)` (Definition
3.1 and line 215 of `arXiv:1605.09116v1`), and the strict inclusion `BV²(Ω) ⊊ BV(Ω)` on the 2D open
unit disc `unitDisc2D`.

## Main declarations

- `Papers.arxiv_1605_09116.MemBV2`: unbundled membership in $BV^2(\Omega)$ (`IntegrableOn` plus
  finite `hessianVariationOn`).
- `Papers.arxiv_1605_09116.BV2`, `Papers.arxiv_1605_09116.BV2.instNormedAddCommGroup`,
  `Papers.arxiv_1605_09116.BV2.instNormedSpace`,
  `Papers.arxiv_1605_09116.BV2.instCompleteSpace`: bundled Banach space $BV^2(\Omega)$ with norm
  `‖u.toBV‖ + (hessianVariationOn volume Ω u).toReal`.
- `Papers.arxiv_1605_09116.unitDisc2D`, `Papers.arxiv_1605_09116.halfDiscIndicator`,
  `Papers.arxiv_1605_09116.exists_memBV_not_memBV2_unitDisc`: strict inclusion
  $BV^2(\Omega) \subsetneq BV(\Omega)$ witnessed by the half-disc indicator on `unitDisc2D`.

## Source correspondence

Anchored to `arXiv:1605.09116v1`, Section 3.1, Definition 3.1 and line 215.
-/

public section

namespace Papers.arxiv_1605_09116

open Set TopologicalSpace Filter MeasureTheory TauCeti ContinuousLinearMap
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace RealInnerProductSpace

/-! ### Unbundled `MemBV2` and the Banach space `BV²(Ω)` (Definition 3.1 & line 215) -/

section BV2Space

variable {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Unbundled membership in $BV^2(\Omega)$ (Definition 3.1, lines 200–206 of
`arXiv:1605.09116v1`). -/
def MemBV2 (μ : Measure (EuclideanSpace ℝ (Fin d))) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IntegrableOn u Ω μ ∧ hessianVariationOn μ Ω u < ⊤

/-- Unfolding characterization of `MemBV2`. -/
@[simp]
theorem memBV2_iff {u : EuclideanSpace ℝ (Fin d) → ℝ} :
    MemBV2 μ Ω u ↔ IntegrableOn u Ω μ ∧ hessianVariationOn μ Ω u < ⊤ := by rfl

/-- Integrability extracted from `MemBV2`. -/
theorem MemBV2.integrableOn {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : MemBV2 μ Ω u) :
    IntegrableOn u Ω μ := hu.1

/-- Finite Hessian variation extracted from `MemBV2`. -/
theorem MemBV2.hessianVariationOn_lt_top {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : MemBV2 μ Ω u) :
    hessianVariationOn μ Ω u < ⊤ := hu.2

/-- `MemBV2` is invariant under `μ.restrict Ω`-a.e. equality. -/
theorem memBV2_congr_ae {u v : EuclideanSpace ℝ (Fin d) → ℝ} (h : u =ᵐ[μ.restrict Ω] v) :
    MemBV2 μ Ω u ↔ MemBV2 μ Ω v := by
  rw [memBV2_iff, memBV2_iff, integrableOn_congr_fun_ae h, hessianVariationOn_congr_ae h]

/-- Submodule of `TauCeti.BV volume Ω` cut out by finite Hessian variation. -/
noncomputable def bv2Submodule (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    Submodule ℝ (TauCeti.BV volume Ω) where
  carrier := {u | hessianVariationOn volume Ω u < ⊤}
  zero_mem' := by
    change hessianVariationOn volume Ω (0 : TauCeti.BV volume Ω) < ⊤
    rw [hessianVariationOn_congr_ae TauCeti.BV.coeFn_zero, hessianVariationOn_zero]
    exact ENNReal.zero_lt_top
  add_mem' {u v} hu hv := by
    change hessianVariationOn volume Ω _ < ⊤ at hu hv ⊢
    rw [hessianVariationOn_congr_ae (TauCeti.BV.coeFn_add u v)]
    exact (hessianVariationOn_add_le u.integrableOn.locallyIntegrableOn).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hu, hv⟩)
  smul_mem' c u hu := by
    change hessianVariationOn volume Ω _ < ⊤ at hu ⊢
    rw [hessianVariationOn_congr_ae (TauCeti.BV.coeFn_smul c u), hessianVariationOn_smul]
    exact ENNReal.mul_lt_top eNorm_lt_top hu

/-- Membership characterization for `bv2Submodule`. -/
@[simp]
theorem mem_bv2Submodule_iff (u : TauCeti.BV volume Ω) :
    u ∈ bv2Submodule Ω ↔ hessianVariationOn volume Ω u < ⊤ := by rfl

/-- Bundled Banach space $BV^2(\Omega)$ equipped with the norm
$\|u\|_{BV^2(\Omega)} = \|u\|_{BV(\Omega)} + |D^2 u|(\Omega)$ (line 215 of `arXiv:1605.09116v1`). -/
structure BV2 (Ω : Opens (EuclideanSpace ℝ (Fin d))) where
  /-- Underlying `BV` equivalence class with finite Hessian variation. -/
  toSubmodule : bv2Submodule Ω

namespace BV2

/-- Underlying `TauCeti.BV volume Ω` element of a `BV2 Ω` class. -/
noncomputable def toBV (u : BV2 Ω) : TauCeti.BV volume Ω := u.toSubmodule.1

noncomputable instance : CoeFun (BV2 Ω) (fun _ ↦ EuclideanSpace ℝ (Fin d) → ℝ) :=
  ⟨fun u ↦ u.toBV⟩

/-- `BV2.toBV` is injective. -/
theorem toBV_injective : Function.Injective (toBV : BV2 Ω → TauCeti.BV volume Ω) := by
  rintro ⟨u⟩ ⟨v⟩ h; congr 1; exact Subtype.ext h

/-- Equality in `BV2 Ω` is `volume.restrict Ω`-a.e. equality. -/
@[ext]
theorem ext {u v : BV2 Ω} (h : (u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω] v) :
    u = v := toBV_injective (TauCeti.BV.ext h)

/-- Every `BV2 Ω` representative is integrable on `Ω`. -/
theorem integrableOn (u : BV2 Ω) : IntegrableOn (u : EuclideanSpace ℝ (Fin d) → ℝ) Ω volume :=
  u.toBV.integrableOn

/-- Every `BV2 Ω` element has finite second-order Hessian variation. -/
theorem hessianVariationOn_lt_top (u : BV2 Ω) : hessianVariationOn volume Ω u < ⊤ :=
  u.toSubmodule.2

/-- Every `BV2 Ω` representative belongs to `BV(Ω) ∩ BV²(Ω)`. -/
theorem memBV2 (u : BV2 Ω) : TauCeti.MemBV volume Ω u ∧ MemBV2 volume Ω u :=
  ⟨u.toBV.memBV, u.integrableOn, u.hessianVariationOn_lt_top⟩

/-- Construct a `BV2 Ω` element from a function in `BV(Ω) ∩ BV²(Ω)`. -/
noncomputable def ofFunction (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (hu1 : TauCeti.MemBV volume Ω u) (hu2 : MemBV2 volume Ω u) : BV2 Ω :=
  ⟨⟨TauCeti.BV.ofFunction u hu1, by
    rw [mem_bv2Submodule_iff, hessianVariationOn_congr_ae (TauCeti.BV.coeFn_ofFunction u hu1)]
    exact hu2.hessianVariationOn_lt_top⟩⟩

/-- Underlying `BV` element of `BV2.ofFunction`. -/
@[simp]
theorem toBV_ofFunction (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (hu1 : TauCeti.MemBV volume Ω u) (hu2 : MemBV2 volume Ω u) :
    (ofFunction u hu1 hu2).toBV = TauCeti.BV.ofFunction u hu1 := by rfl

/-- `BV2.ofFunction u hu1 hu2` agrees `volume.restrict Ω`-a.e. with `u`. -/
theorem coeFn_ofFunction (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (hu1 : TauCeti.MemBV volume Ω u) (hu2 : MemBV2 volume Ω u) :
    (ofFunction u hu1 hu2 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω] u :=
  TauCeti.BV.coeFn_ofFunction u hu1

noncomputable instance : Zero (BV2 Ω) := ⟨⟨0⟩⟩
noncomputable instance : Add (BV2 Ω) := ⟨fun u v ↦ ⟨u.toSubmodule + v.toSubmodule⟩⟩
noncomputable instance : Neg (BV2 Ω) := ⟨fun u ↦ ⟨-u.toSubmodule⟩⟩
noncomputable instance : Sub (BV2 Ω) := ⟨fun u v ↦ ⟨u.toSubmodule - v.toSubmodule⟩⟩
noncomputable instance : SMul ℝ (BV2 Ω) := ⟨fun c u ↦ ⟨c • u.toSubmodule⟩⟩
noncomputable instance : SMul ℕ (BV2 Ω) := ⟨fun c u ↦ ⟨c • u.toSubmodule⟩⟩
noncomputable instance : SMul ℤ (BV2 Ω) := ⟨fun c u ↦ ⟨c • u.toSubmodule⟩⟩

@[simp] theorem toBV_zero : (0 : BV2 Ω).toBV = 0 := by rfl
@[simp] theorem toBV_add (u v : BV2 Ω) : (u + v).toBV = u.toBV + v.toBV := by rfl
@[simp] theorem toBV_neg (u : BV2 Ω) : (-u).toBV = -u.toBV := by rfl
@[simp] theorem toBV_sub (u v : BV2 Ω) : (u - v).toBV = u.toBV - v.toBV := by rfl
@[simp] theorem toBV_smul (c : ℝ) (u : BV2 Ω) : (c • u).toBV = c • u.toBV := by rfl
@[simp] theorem toBV_nsmul (c : ℕ) (u : BV2 Ω) : (c • u).toBV = c • u.toBV := by rfl
@[simp] theorem toBV_zsmul (c : ℤ) (u : BV2 Ω) : (c • u).toBV = c • u.toBV := by rfl

noncomputable instance : AddCommGroup (BV2 Ω) :=
  Function.Injective.addCommGroup toBV toBV_injective toBV_zero toBV_add toBV_neg toBV_sub
    (fun u n ↦ toBV_nsmul n u) (fun u n ↦ toBV_zsmul n u)

noncomputable instance : Module ℝ (BV2 Ω) :=
  Function.Injective.module ℝ
    ({ toFun := toBV, map_zero' := toBV_zero, map_add' := toBV_add } :
      BV2 Ω →+ TauCeti.BV volume Ω) toBV_injective toBV_smul

/-- Exact `BV²(Ω)` norm `‖u.toBV‖ + (hessianVariationOn volume Ω u).toReal` (line 215). -/
noncomputable instance instNorm : Norm (BV2 Ω) where
  norm u := ‖u.toBV‖ + (hessianVariationOn volume Ω u).toReal

/-- Defining formula for the `BV2 Ω` norm. -/
theorem norm_def (u : BV2 Ω) : ‖u‖ = ‖u.toBV‖ + (hessianVariationOn volume Ω u).toReal := by rfl

/-- Expanded formula `‖u‖ = ‖u‖_{L¹(Ω)} + |Du|(Ω) + |D²u|(Ω)` matching line 215 of
`arXiv:1605.09116v1`. -/
theorem norm_eq_l1_add_variations (u : BV2 Ω) :
    ‖u‖ = ‖u.toBV.toL1‖ + (TauCeti.totalVariationOn volume Ω u).toReal +
      (hessianVariationOn volume Ω u).toReal := by
  rw [norm_def, TauCeti.BV.norm_def]

/-- Homogeneity of the `BV2 Ω` norm under scalar multiplication. -/
theorem norm_smul_eq (c : ℝ) (u : BV2 Ω) : ‖c • u‖ = ‖c‖ * ‖u‖ := by
  have hae : ((c • u : BV2 Ω) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω]
      c • (u : EuclideanSpace ℝ (Fin d) → ℝ) := TauCeti.BV.coeFn_smul c u.toBV
  have hc : ‖c‖ₑ.toReal = ‖c‖ := by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg c), Real.norm_eq_abs]
  rw [norm_def, norm_def, hessianVariationOn_congr_ae hae, toBV_smul, hessianVariationOn_smul,
    norm_smul, ENNReal.toReal_mul, hc, mul_add]

/-- `BV2 Ω` is a normed additive commutative group. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (BV2 Ω) :=
  let core : NormedSpace.Core ℝ (BV2 Ω) := {
    norm_nonneg u := add_nonneg (norm_nonneg _) ENNReal.toReal_nonneg
    norm_smul c u := norm_smul_eq c u
    norm_triangle u v := by
      have hae : ((u + v : BV2 Ω) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω]
          (u : EuclideanSpace ℝ (Fin d) → ℝ) + (v : EuclideanSpace ℝ (Fin d) → ℝ) :=
        TauCeti.BV.coeFn_add u.toBV v.toBV
      rw [norm_def, norm_def, norm_def, hessianVariationOn_congr_ae hae, toBV_add]
      have ht := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨u.hessianVariationOn_lt_top.ne, v.hessianVariationOn_lt_top.ne⟩)
        (hessianVariationOn_add_le u.integrableOn.locallyIntegrableOn)
      rw [ENNReal.toReal_add u.hessianVariationOn_lt_top.ne v.hessianVariationOn_lt_top.ne] at ht
      linarith [norm_add_le u.toBV v.toBV]
    norm_eq_zero_iff u := by
      refine ⟨fun h ↦ toBV_injective ?_, ?_⟩
      · rw [toBV_zero]
        exact norm_eq_zero.mp (by
          rw [norm_def] at h
          linarith [norm_nonneg u.toBV,
            ENNReal.toReal_nonneg (a := hessianVariationOn volume Ω u)])
      · rintro rfl
        have hae : ((0 : BV2 Ω) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω] 0 :=
          TauCeti.BV.coeFn_zero
        rw [norm_def, hessianVariationOn_congr_ae hae, toBV_zero]
        simp }
  NormedAddCommGroup.ofCore core

/-- `BV2 Ω` is a normed real vector space. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (BV2 Ω) where
  norm_smul_le c u := (norm_smul_eq c u).le

/-- Inclusion `BV2 Ω → TauCeti.BV volume Ω` is norm-nonincreasing. -/
theorem norm_toBV_le (u : BV2 Ω) : ‖u.toBV‖ ≤ ‖u‖ := by
  rw [norm_def]; exact le_add_of_nonneg_right ENNReal.toReal_nonneg

/-- Continuous linear inclusion of `BV2 Ω` into `TauCeti.BV volume Ω`. -/
noncomputable def toBVCLM : BV2 Ω →L[ℝ] TauCeti.BV volume Ω :=
  ({ toFun := toBV, map_add' := toBV_add, map_smul' := toBV_smul } :
    BV2 Ω →ₗ[ℝ] TauCeti.BV volume Ω).mkContinuous 1 fun u ↦ by simpa using norm_toBV_le u

private theorem hessianVariation_sub_limit_le {u : ℕ → BV2 Ω} {v : TauCeti.BV volume Ω}
    (hv : Tendsto (fun n ↦ (u n).toBV) atTop (𝓝 v)) (N M : ℕ) {C : ℝ}
    (hbound : ∀ n ≥ N, ‖u n - u M‖ ≤ C) :
    hessianVariationOn volume Ω ((v - (u M).toBV : TauCeti.BV volume Ω) :
      EuclideanSpace ℝ (Fin d) → ℝ) ≤ ENNReal.ofReal C := by
  have hvL1 : Tendsto (fun n ↦ (u n - u M).toBV.toL1) atTop (𝓝 ((v - (u M).toBV).toL1)) := by
    have hcomp := (TauCeti.BV.toL1CLM.continuous.tendsto (v - (u M).toBV)).comp
      (hv.sub tendsto_const_nhds)
    simpa only [Function.comp_def, TauCeti.BV.toL1CLM_apply, toBV_sub] using hcomp
  have hlim : hessianVariationOn volume Ω ((v - (u M).toBV : TauCeti.BV volume Ω) : _ → ℝ) ≤
      liminf (fun n ↦ hessianVariationOn volume Ω (u n - u M : BV2 Ω)) atTop := by
    refine hessianVariationOn_le_liminf
      (Eventually.of_forall fun n ↦ (u n - u M).integrableOn.locallyIntegrableOn)
      (v - (u M).toBV).integrableOn.locallyIntegrableOn fun K _ hK ↦ ?_
    have hd := tendsto_iff_edist_tendsto_0.mp hvL1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
      (fun _ ↦ zero_le) fun n ↦ ?_
    rw [L1.edist_def]
    exact (lintegral_mono_set hK).trans_eq (lintegral_congr_ae (Eventually.of_forall fun x ↦ by
      simp only [eDist_eq_eNorm_sub]))
  refine hlim.trans (liminf_le_of_frequently_le' (Eventually.frequently ?_))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hC : 0 ≤ C := (norm_nonneg _).trans (hbound N le_rfl)
  rw [ENNReal.le_ofReal_iff_toReal_le (u n - u M).hessianVariationOn_lt_top.ne hC]
  exact (le_add_of_nonneg_left (norm_nonneg (u n - u M).toBV)).trans (hbound n hn)

/-- **`BV2 Ω` is a Banach space** (line 215 of `arXiv:1605.09116v1`). -/
noncomputable instance instCompleteSpace : CompleteSpace (BV2 Ω) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    have huBV : CauchySeq (fun n ↦ (u n).toBV) :=
      (toBVCLM : BV2 Ω →L[ℝ] _).uniformContinuous.comp_cauchySeq hu
    obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete huBV
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hu 1 zero_lt_one
    have hvar :
        hessianVariationOn volume Ω ((v - (u N₀).toBV : TauCeti.BV volume Ω) : _ → ℝ) < ⊤ :=
      (hessianVariation_sub_limit_le hv N₀ N₀ fun n hn ↦ by
        simpa only [dist_eq_norm] using (hN₀ n hn N₀ le_rfl).le).trans_lt ENNReal.ofReal_lt_top
    have hv_hess : hessianVariationOn volume Ω v < ⊤ := by
      have hsum := hessianVariationOn_add_le (v := (u N₀ : _ → ℝ))
        (v - (u N₀).toBV).integrableOn.locallyIntegrableOn
      have hae : ((v - (u N₀).toBV : TauCeti.BV volume Ω) : _ → ℝ) + (u N₀ : _ → ℝ)
          =ᵐ[volume.restrict Ω] v := by
        filter_upwards [TauCeti.BV.coeFn_sub v (u N₀).toBV] with x hx
        simp only [Pi.add_apply, hx, Pi.sub_apply, sub_add_cancel]
      rw [hessianVariationOn_congr_ae hae] at hsum
      exact hsum.trans_lt (ENNReal.add_lt_top.mpr ⟨hvar, (u N₀).hessianVariationOn_lt_top⟩)
    let f : BV2 Ω := ⟨⟨v, hv_hess⟩⟩
    have hf : f.toBV = v := rfl
    refine ⟨f, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 4) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hbound : ∀ m ≥ N, ‖u m - u n‖ ≤ ε / 4 := fun m hm ↦ by
      simpa only [dist_eq_norm] using (hN m hm n hn).le
    have hBV : ‖v - (u n).toBV‖ ≤ ε / 4 := by
      refine le_of_tendsto ((hv.sub tendsto_const_nhds).norm) ?_
      filter_upwards [eventually_ge_atTop N] with m hm
      rw [← toBV_sub]
      exact (norm_toBV_le _).trans (hbound m hm)
    have hcoe_sub : ((f - u n : BV2 Ω) : EuclideanSpace ℝ (Fin d) → ℝ) =
        ((v - (u n).toBV : TauCeti.BV volume Ω) : EuclideanSpace ℝ (Fin d) → ℝ) := rfl
    have hvarto :
        (hessianVariationOn volume Ω ((v - (u n).toBV : TauCeti.BV volume Ω) : _ → ℝ)).toReal ≤
          ε / 4 :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) (hessianVariation_sub_limit_le hv N n hbound)
    rw [dist_comm, dist_eq_norm, norm_def, hcoe_sub, toBV_sub, hf]
    linarith

end BV2

end BV2Space

/-! ### Strict inclusion `BV²(Ω) ⊊ BV(Ω)` on the 2D open unit disc -/

section StrictInclusionUnitDisc

/-- The open unit disc `Metric.ball 0 1` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def unitDisc2D : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

/-- Carrier coercion for `unitDisc2D`. -/
@[simp]
theorem coe_unitDisc2D :
    (unitDisc2D : Set (EuclideanSpace ℝ (Fin 2))) = Metric.ball 0 1 := by rfl

/-- Half-disc indicator `u(x) = 1` if `x₀ > 0`, else `0`, on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def halfDiscIndicator (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if 0 < x 0 then 1 else 0

/-- Defining formula for `halfDiscIndicator`. -/
theorem halfDiscIndicator_apply (x : EuclideanSpace ℝ (Fin 2)) :
    halfDiscIndicator x = if 0 < x 0 then 1 else 0 := by rfl

private lemma memBV_halfDiscIndicator :
    TauCeti.MemBV volume unitDisc2D halfDiscIndicator := by
  have hmeas_set : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0} :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).measurableSet
  have heq : halfDiscIndicator = {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0}.indicator (fun _ ↦ 1) :=
    funext fun x ↦ by simp [halfDiscIndicator_apply, Set.indicator]
  have hmeas_ind : Measurable halfDiscIndicator := heq ▸ measurable_const.indicator hmeas_set
  have hint : IntegrableOn halfDiscIndicator unitDisc2D volume := by
    rw [heq]
    exact (integrableOn_const (hs := Metric.isBounded_ball.measure_lt_top.ne)).indicator hmeas_set
  refine TauCeti.memBV_iff.mpr ⟨hint, ?_⟩
  let useq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun n x ↦ max 0 (min 1 (((n : ℝ) + 1) * x 0))
  let L : ℕ → ℝ≥0 := fun n ↦ ⟨(n : ℝ) + 1, by positivity⟩
  have hlip : ∀ n : ℕ, LipschitzWith (L n) (useq n) := fun n ↦
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      have hclamp : ∀ a b : ℝ, |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := fun a b ↦ by
        simp only [max_def, min_def]; split_ifs <;> rw [abs_le] <;> constructor <;>
          linarith [le_abs_self (a - b), neg_le_abs (a - b)]
      calc dist (useq n x) (useq n y)
          ≤ |((n : ℝ) + 1) * x 0 - ((n : ℝ) + 1) * y 0| := by
            simpa [useq, Real.dist_eq] using hclamp _ _
        _ = ((n : ℝ) + 1) * |x 0 - y 0| := by
            rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
        _ ≤ (L n : ℝ) * dist x y :=
            mul_le_mul_of_nonneg_left
              (by simpa [Real.dist_eq, dist_eq_norm] using PiLp.norm_apply_le (x - y) 0)
              (by positivity)
  have hloc : ∀ n, LocallyIntegrableOn (useq n) unitDisc2D volume := fun n ↦
    (hlip n).continuous.locallyIntegrable.locallyIntegrableOn _
  have hpt : ∀ x, Tendsto (fun n ↦ useq n x) atTop (𝓝 (halfDiscIndicator x)) := fun x ↦ by
    rw [halfDiscIndicator_apply]
    by_cases hx : 0 < x 0
    · simp only [hx, ↓reduceIte]
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / x 0)
      filter_upwards [eventually_ge_atTop N] with n hn
      have hge1 : 1 ≤ ((n : ℝ) + 1) * x 0 :=
        (div_le_iff₀ hx).mp (hN.le.trans (by exact_mod_cast Nat.le_succ_of_le hn))
      simp [useq, min_eq_left hge1]
    · simp only [hx, ↓reduceIte]
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
      have hle0 : ((n : ℝ) + 1) * x 0 ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp hx)
      simp [useq, min_eq_right (hle0.trans zero_le_one), max_eq_left hle0]
  have hL1loc : ∀ K, IsCompact K → K ⊆ unitDisc2D →
      Tendsto (fun n ↦ ∫⁻ x in K, ‖useq n x - halfDiscIndicator x‖ₑ) atTop (𝓝 0) := by
    intro K hK _
    have hdom := tendsto_lintegral_of_dominated_convergence (μ := volume.restrict K)
      (fun _ ↦ (1 : ℝ≥0∞))
      (fun n ↦ (((hlip n).continuous.measurable.sub hmeas_ind)).eNorm)
      (fun n ↦ Eventually.of_forall fun x ↦ by
        have h0 : useq n x ∈ Icc (0 : ℝ) 1 :=
          ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
        have h1 : halfDiscIndicator x ∈ Icc (0 : ℝ) 1 := by
          rw [halfDiscIndicator_apply]; split_ifs <;> norm_num
        dsimp only [Pi.sub_apply]
        rw [Real.eNorm_eq_ofReal_abs]
        simpa using abs_le.mpr ⟨by linarith [h0.1, h1.2], by linarith [h0.2, h1.1]⟩)
      (by simp [hK.measure_lt_top.ne])
      (Eventually.of_forall fun x ↦ by
        simpa using ((hpt x).sub (tendsto_const_nhds (x := halfDiscIndicator x))).eNorm)
    simpa using hdom
  let e2 : EuclideanSpace ℝ (Fin 2) ≃ᵐ (ℝ × ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have hmp : MeasurePreserving e2 volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  have htv_le : ∀ n, TauCeti.totalVariationOn volume unitDisc2D (useq n) ≤ 2 := fun n ↦ by
    have hll : LocallyLipschitzOn (unitDisc2D : Set (EuclideanSpace ℝ (Fin 2))) (useq n) :=
      (hlip n).locallyLipschitz.locallyLipschitzOn
    rw [hll.totalVariationOn_eq_setLIntegral_enorm_fderiv]
    let R : Set (ℝ × ℝ) := Icc (0 : ℝ) (1 / ((n : ℝ) + 1)) ×ˢ Icc (-1 : ℝ) 1
    have hRm : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
    let S : Set (EuclideanSpace ℝ (Fin 2)) := e2 ⁻¹' R
    have hSm : MeasurableSet S := e2.measurable hRm
    have hzero : ∀ x ∈ (unitDisc2D : Set _), x ∉ S → ‖fderiv ℝ (useq n) x‖ₑ = 0 := by
      intro x hx hnotS
      have hnorm : ‖x‖ < 1 := by simpa [coe_unitDisc2D] using hx
      have hx1 : x 1 ∈ Icc (-1 : ℝ) 1 := by
        rw [Set.mem_Icc, ← abs_le]
        exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x 1).trans hnorm.le
      have hx0 : x 0 < 0 ∨ 1 / ((n : ℝ) + 1) < x 0 := by
        by_contra h
        push Not at h
        exact hnotS ⟨h, hx1⟩
      rcases hx0 with hlt | hgt
      · have heq0 : useq n =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
            continuous_const).mem_nhds hlt] with y hy
          have hle : ((n : ℝ) + 1) * y 0 ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_lt hy)
          simp [useq, min_eq_right (hle.trans zero_le_one), max_eq_left hle]
        simp [heq0.fderiv_eq]
      · have heq1 : useq n =ᶠ[𝓝 x] (fun _ ↦ 1) := by
          filter_upwards [(isOpen_lt continuous_const
            (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).mem_nhds hgt] with y hy
          have hy0 : 1 ≤ ((n : ℝ) + 1) * y 0 :=
            (div_le_iff₀' (by positivity)).mp (le_of_lt hy)
          simp [useq, min_eq_left hy0]
        simp [heq1.fderiv_eq]
    have hvolS : volume S = ENNReal.ofReal (1 / ((n : ℝ) + 1)) * ENNReal.ofReal 2 := by
      rw [hmp.measure_preimage hRm.nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_prod,
        Real.volume_Icc, Real.volume_Icc]
      norm_num
    calc ∫⁻ x in unitDisc2D, ‖fderiv ℝ (useq n) x‖ₑ
        ≤ ∫⁻ _ in S, ENNReal.ofReal ((n : ℝ) + 1) := by
          rw [← lintegral_indicator unitDisc2D.isOpen.measurableSet, ← lintegral_indicator hSm]
          refine lintegral_mono fun x ↦ ?_
          by_cases hx : x ∈ (unitDisc2D : Set _)
          · rw [indicator_of_mem hx]
            by_cases hxS : x ∈ S
            · rw [indicator_of_mem hxS, ← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _)]
              exact ENNReal.ofReal_le_ofReal (norm_fderiv_le_of_lipschitz ℝ (hlip n))
            · rw [indicator_of_notMem hxS, hzero x hx hxS]
          · rw [indicator_of_notMem hx]
            exact zero_le
      _ = ENNReal.ofReal ((n : ℝ) + 1) * volume S := by simp
      _ = 2 := by
          rw [hvolS, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            mul_one_div_cancel (by positivity), ENNReal.ofReal_one, one_mul, ENNReal.ofReal_ofNat]
  exact (TauCeti.totalVariationOn_le_liminf (Eventually.of_forall hloc) hint.locallyIntegrableOn
    hL1loc).trans_lt ((liminf_le_of_frequently_le' (Eventually.frequently
      (Eventually.of_forall htv_le))).trans_lt (by norm_num))

private lemma hessianVariationOn_halfDiscIndicator_eq_top :
    hessianVariationOn volume unitDisc2D halfDiscIndicator = ⊤ := by
  rw [eq_top_iff]
  refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
  rcases le_or_gt r 0 with hr0 | hr0
  · exact (hr0.antisymm zero_le) ▸ zero_le
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * r.toReal)
  let s : ℝ := (k : ℝ) + 1
  have hs0 : 0 < s := by positivity
  have hs1 : 1 ≤ s := by simp [s]
  let φ : ℝ → ℝ := fun t ↦ -(s * t) * b (s * t)
  have hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ :=
    ((contDiff_const.mul contDiff_id).neg).mul
      ((b.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_const.mul contDiff_id))
  let e00 : EuclideanSpace ℝ (Fin 2 × Fin 2) := EuclideanSpace.single (0, 0) 1
  let p : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2 × Fin 2) :=
    fun x ↦ (φ (x 0) * b (x 1)) • e00
  have hx0_c2 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    ContinuousLinearMap.contDiff (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
  have hx1_c2 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    ContinuousLinearMap.contDiff (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
  have hp_c2 : ContDiff ℝ 2 p :=
    (((hφ_smooth.of_le (by simp)).comp hx0_c2).mul ((b.contDiff (n := 2)).comp hx1_c2)).smul
      contDiff_const
  have hp_supp_ball : Function.support p ⊆ Metric.closedBall 0 (4 / 5) := fun x hx ↦ by
    rw [Function.mem_support] at hx
    have hx0 : |x 0| ≤ 1 / 2 := by
      by_contra hgt
      push Not at hgt
      have hdist : b.rOut ≤ dist (s * x 0) 0 := by
        rw [Real.dist_0_eq_abs, abs_mul, abs_of_pos hs0]; change (1 / 2 : ℝ) ≤ _; nlinarith
      exact hx (by simp [p, φ, b.zero_of_le_dist hdist])
    have hx1 : |x 1| ≤ 1 / 2 := by
      by_contra hgt
      push Not at hgt
      have hdist : b.rOut ≤ dist (x 1) 0 := by rw [Real.dist_0_eq_abs]; exact le_of_lt hgt
      exact hx (by simp [p, b.zero_of_le_dist hdist])
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num,
      by nlinarith [sq_abs (x 0), sq_abs (x 1), abs_nonneg (x 0), abs_nonneg (x 1)]⟩
  have htsupp : tsupport p ⊆ Metric.closedBall 0 (4 / 5) :=
    closure_minimal hp_supp_ball Metric.isClosed_closedBall
  have hp_cc2 : IsCc2TestField unitDisc2D p :=
    isCc2TestField_iff.mpr
      ⟨hp_c2, (isCompact_closedBall 0 (4 / 5)).of_isClosed_subset (isClosed_tsupport p) htsupp,
        htsupp.trans (Metric.closedBall_subset_ball (by norm_num))⟩
  have hp_norm : ∀ x, ‖p x‖ ≤ 1 := fun x ↦ by
    have he00 : ‖e00‖ = 1 := by simp [e00, EuclideanSpace.single]
    rw [norm_smul, he00, mul_one, Real.norm_eq_abs, abs_mul]
    have hb1 : |b (x 1)| ≤ 1 := (abs_of_nonneg b.nonneg).trans_le b.le_one
    have hφ1 : |φ (x 0)| ≤ 1 := by
      by_cases hlt : |s * x 0| < 1 / 2
      · simp only [φ, neg_mul, abs_neg]
        rw [abs_mul, abs_of_nonneg b.nonneg]
        nlinarith [b.le_one (x := s * x 0), b.nonneg (x := s * x 0), abs_nonneg (s * x 0)]
      · push Not at hlt
        simp [φ, b.zero_of_le_dist (by rwa [Real.dist_0_eq_abs])]
    nlinarith [abs_nonneg (φ (x 0)), abs_nonneg (b (x 1))]
  have hpart0 : ∀ {g : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) g → ∀ z : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ g (y 0) * b (y 1)) z
        (EuclideanSpace.single 0 1) = deriv g (z 0) * b (z 1) := fun {g} hg z ↦ by
    have hf1 := (hg.differentiable (by simp) (z 0)).hasDerivAt.comp_hasFDerivAt z
      (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt
    have hf2 := ((b.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp)
      (z 1)).hasDerivAt.comp_hasFDerivAt z (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt
    have hmul : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ g (y 0) * b (y 1)) _ z :=
      hf1.mul hf2
    rw [hmul.fderiv]
    simp [EuclideanSpace.single, mul_comm]
  have hdφ_smooth : ContDiff ℝ (⊤ : ℕ∞) (deriv φ) := by simpa using hφ_smooth.iterate_deriv 1
  have hmat : ∀ x, matDiv2 p x = deriv (deriv φ) (x 0) * b (x 1) := fun x ↦ by
    rw [matDiv2_def, Fintype.sum_eq_single (0, 0)]
    · dsimp only
      have hp00 : (fun y ↦ p y (0, 0)) = fun y ↦ φ (y 0) * b (y 1) := by
        ext y; simp [p, e00, EuclideanSpace.single]
      have hinner : (fun z : EuclideanSpace ℝ (Fin 2) ↦
          fderiv ℝ (fun y ↦ φ (y 0) * b (y 1)) z (EuclideanSpace.single 0 1)) =
          fun z ↦ deriv φ (z 0) * b (z 1) := funext fun z ↦ hpart0 hφ_smooth z
      rw [hp00, hinner, hpart0 hdφ_smooth x]
    · intro ij hij
      have hpij : (fun y ↦ p y ij) = 0 := by
        ext y; simp [p, e00, EuclideanSpace.single, hij]
      simp [hpij]
  have hdφ0 : deriv φ 0 = -s := by
    have heq : φ =ᶠ[𝓝 0] fun t ↦ -s * t := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < 1 / (4 * s) by positivity)] with t ht
      rw [Metric.mem_ball, Real.dist_0_eq_abs] at ht
      have hmem : s * t ∈ Metric.closedBall (0 : ℝ) b.rIn := by
        rw [Metric.mem_closedBall, Real.dist_0_eq_abs, abs_mul, abs_of_pos hs0]
        have : s * |t| < s * (1 / (4 * s)) := mul_lt_mul_of_pos_left ht hs0
        have heq4 : s * (1 / (4 * s)) = 1 / 4 := by field_simp
        change _ ≤ (1 / 4 : ℝ); linarith
      simp [φ, b.one_of_mem_closedBall hmem]
    rw [heq.deriv_eq]
    simp
  have hzero_gt : ∀ y : ℝ, 1 / 2 < y → φ y = 0 := fun y hy ↦ by
    have hdist : b.rOut ≤ dist (s * y) 0 := by
      rw [Real.dist_0_eq_abs, abs_of_pos (mul_pos hs0 (by linarith))]
      change (1 / 2 : ℝ) ≤ s * y; nlinarith
    simp [φ, b.zero_of_le_dist hdist]
  have hd1_gt : ∀ z : ℝ, 1 / 2 < z → deriv φ z = 0 := fun z hz ↦ by
    have hev : φ =ᶠ[𝓝 z] 0 :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioi (1 / 2), isOpen_Ioi.mem_nhds hz, hzero_gt⟩
    simp [hev.deriv_eq]
  have hdφ1 : deriv φ 1 = 0 := hd1_gt 1 (by norm_num)
  have hint_t : ∫ t : ℝ, (if 0 < t then (1 : ℝ) else 0) * deriv (deriv φ) t = s := by
    have hdd_supp : ∀ t : ℝ, 1 ≤ t → deriv (deriv φ) t = 0 := fun t ht ↦ by
      have hev : deriv φ =ᶠ[𝓝 t] 0 :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Ioi (1 / 2), isOpen_Ioi.mem_nhds (show (1 / 2 : ℝ) < t by linarith), hd1_gt⟩
      simp [hev.deriv_eq]
    have heq_Ioc : (fun t : ℝ ↦ (if 0 < t then (1 : ℝ) else 0) * deriv (deriv φ) t) =
        (Ioc (0 : ℝ) 1).indicator (deriv (deriv φ)) := by
      ext t
      by_cases ht0 : 0 < t
      · by_cases ht1 : t ≤ 1
        · simp [ht0, ht1]
        · push Not at ht1; simp [ht0, not_le.mpr ht1, hdd_supp t ht1.le]
      · simp [ht0]
    have hddφ_smooth : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv φ)) := by
      simpa using hdφ_smooth.iterate_deriv 1
    rw [heq_Ioc, integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_deriv_eq_sub
        (fun t _ ↦ hdφ_smooth.differentiable (by simp) t)
        (hddφ_smooth.continuous.intervalIntegrable 0 1), hdφ1, hdφ0]
    ring
  have hint_b : 1 / 2 ≤ ∫ y : ℝ, b y := by
    have hb_int : Integrable b (volume : Measure ℝ) :=
      b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
    have hsub : ∫ y in Icc (-1 / 4 : ℝ) (1 / 4), (1 : ℝ) ≤ ∫ y : ℝ, b y :=
      (setIntegral_congr_fun measurableSet_Icc fun y hy ↦ (b.one_of_mem_closedBall (by
        dsimp only [b]
        rw [Metric.mem_closedBall, Real.dist_0_eq_abs, abs_le]
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)).symm).trans_le
        (setIntegral_le_integral hb_int (Eventually.of_forall fun _ ↦ b.nonneg))
    have hconst : ∫ _y in Icc (-1 / 4 : ℝ) (1 / 4), (1 : ℝ) = 1 / 2 := by
      simp
      norm_num
    linarith
  have hint_2d : ∫ x in unitDisc2D, halfDiscIndicator x * matDiv2 p x =
      (∫ t : ℝ, (if 0 < t then (1 : ℝ) else 0) * deriv (deriv φ) t) * (∫ y : ℝ, b y) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hp_cc2.hasCompactSupport_matDiv2.2 h)]]
    let e2 : EuclideanSpace ℝ (Fin 2) ≃ᵐ (ℝ × ℝ) :=
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
    have hmp : MeasurePreserving e2 volume volume :=
      (volume_preserving_finTwoArrow ℝ).comp
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
    let F : ℝ × ℝ → ℝ := fun q ↦ ((if 0 < q.1 then (1 : ℝ) else 0) * deriv (deriv φ) q.1) * b q.2
    have hcomp : (fun x ↦ halfDiscIndicator x * matDiv2 p x) = fun x ↦ F (e2 x) := by
      ext x
      simp [F, e2, halfDiscIndicator_apply, hmat]
    rw [hcomp, hmp.integral_comp' F]
    dsimp only [F]
    rw [Measure.volume_eq_prod,
      integral_prod_mul (fun t : ℝ ↦ (if 0 < t then (1 : ℝ) else 0) * deriv (deriv φ) t) b]
  rw [← ENNReal.ofReal_toReal hr.ne_top]
  refine (ENNReal.ofReal_le_ofReal ?_).trans
    (ofReal_setIntegral_le_hessianVariationOn hp_cc2 hp_norm)
  rw [hint_2d, hint_t]
  have hks : 2 * r.toReal < s := by dsimp [s]; linarith
  nlinarith

/-- **Strict inclusion $BV^2(\Omega) \subsetneq BV(\Omega)$ on the 2D unit disc**: the half-disc
indicator belongs to `BV(Ω)` but has infinite second-order Hessian variation (`∉ BV²(Ω)`). -/
theorem exists_memBV_not_memBV2_unitDisc :
    ∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      TauCeti.MemBV volume unitDisc2D u ∧ ¬ MemBV2 volume unitDisc2D u ∧
        hessianVariationOn volume unitDisc2D u = ⊤ :=
  ⟨halfDiscIndicator, memBV_halfDiscIndicator,
    fun h ↦ h.hessianVariationOn_lt_top.ne hessianVariationOn_halfDiscIndicator_eq_top,
    hessianVariationOn_halfDiscIndicator_eq_top⟩

end StrictInclusionUnitDisc

end Papers.arxiv_1605_09116
