/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Béguinot, Yi Liu, Olivier Rioul, Wei
   Cheng, Sylvain Guilley, "Maximal Leakage of Masked Implementations Using Mrs. Gerber's Lemma
   for Min-Entropy", arXiv:2305.06276 (v1), https://arxiv.org/abs/2305.06276. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_06276.Defs
public import Mathlib.Data.ZMod.Basic

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Binary Mrs. Gerber's Lemmas (Theorems 4 and 5)

This module formalizes Section 4.1 of Béguinot, Liu, Rioul, Cheng, and Guilley
(`arXiv:2305.06276v1`) under standard Lean axioms:

- `binEntropyInv`: the continuous, strictly increasing inverse of `Real.binEntropy` mapping
  $[0, \ln 2]$ onto $[0, 1/2]$, together with its derivative on $(0, \ln 2)$.
- `gerberShannon`: the Mrs. Gerber Shannon entropy function
  $u \mapsto h(h^{-1}(u) \star p)$, proved continuous, monotone, and convex on $[0, \ln 2]$.
- `thm4_wynerZiv_mgl`: Theorem 4 (Wyner–Ziv Mrs. Gerber's Lemma for conditional Shannon entropy
  on $\mathbb{Z}_2$).
- `thm5_hirche_minEntropy_mgl`: Theorem 5 (Hirche's exact equality for conditional min-entropy
  on $\mathbb{Z}_2$).
-/

public section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

namespace Papers.arxiv_2305_06276

/-! ### Part 1: Inverse of the Binary Shannon Entropy Function -/

section BinEntropyInv

/-- Right-inverse of `Real.binEntropy` on $[0, \ln 2]$ taking values in $[0, 1/2]$. -/
noncomputable def binEntropyInv (u : ℝ) : ℝ :=
  Function.invFunOn Real.binEntropy (Icc 0 (1 / 2)) u

theorem binEntropyInv_def (u : ℝ) :
    binEntropyInv u = Function.invFunOn Real.binEntropy (Icc 0 (1 / 2)) u := by
  rw [binEntropyInv]

private theorem binEntropy_strictMonoOn_half :
    StrictMonoOn Real.binEntropy (Icc (0 : ℝ) (1 / 2)) := by
  simpa only [one_div] using Real.binEntropy_strictMonoOn

private theorem binEntropy_half : Real.binEntropy (1 / 2 : ℝ) = Real.log 2 := by
  simpa only [one_div] using Real.binEntropy_two_inv

private theorem image_binEntropy_Icc_half :
    Real.binEntropy '' Icc (0 : ℝ) (1 / 2) = Icc 0 (Real.log 2) := by
  apply Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨Real.binEntropy_nonneg hp.1 (by linarith [hp.2]), Real.binEntropy_le_log_two⟩
  · intro u hu
    have h := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)
      Real.binEntropy_continuous.continuousOn
    rw [Real.binEntropy_zero, binEntropy_half] at h
    exact h hu

theorem binEntropyInv_mem {u : ℝ} (hu : u ∈ Icc 0 (Real.log 2)) :
    binEntropyInv u ∈ Icc (0 : ℝ) (1 / 2) := by
  rw [binEntropyInv_def]
  rw [← image_binEntropy_Icc_half] at hu
  exact Function.invFunOn_mem hu

theorem binEntropy_binEntropyInv {u : ℝ} (hu : u ∈ Icc 0 (Real.log 2)) :
    Real.binEntropy (binEntropyInv u) = u := by
  rw [binEntropyInv_def]
  rw [← image_binEntropy_Icc_half] at hu
  exact Function.invFunOn_eq hu

theorem binEntropyInv_binEntropy {p : ℝ} (hp : p ∈ Icc (0 : ℝ) (1 / 2)) :
    binEntropyInv (Real.binEntropy p) = p := by
  have hu : Real.binEntropy p ∈ Icc 0 (Real.log 2) :=
    image_binEntropy_Icc_half ▸ ⟨p, hp, rfl⟩
  exact binEntropy_strictMonoOn_half.injOn (binEntropyInv_mem hu) hp
    (binEntropy_binEntropyInv hu)

@[simp] theorem binEntropyInv_zero : binEntropyInv 0 = 0 := by
  simpa only [Real.binEntropy_zero] using
    binEntropyInv_binEntropy (show (0 : ℝ) ∈ Icc 0 (1 / 2) by norm_num)

@[simp] theorem binEntropyInv_log_two : binEntropyInv (Real.log 2) = 1 / 2 := by
  simpa only [binEntropy_half] using
    binEntropyInv_binEntropy (show (1 / 2 : ℝ) ∈ Icc 0 (1 / 2) by norm_num)

theorem binEntropyInv_binEntropy_eq_min {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    binEntropyInv (Real.binEntropy p) = min p (1 - p) := by
  rcases le_total p (1 / 2) with hle | hge
  · rw [binEntropyInv_binEntropy ⟨hp.1, hle⟩, min_eq_left (by linarith)]
  · rw [← Real.binEntropy_one_sub p,
      binEntropyInv_binEntropy ⟨by linarith [hp.2], by linarith⟩, min_eq_right (by linarith)]

theorem binEntropyInv_strictMonoOn :
    StrictMonoOn binEntropyInv (Icc 0 (Real.log 2)) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  by_contra hle
  push Not at hle
  have h1 := binEntropy_strictMonoOn_half.monotoneOn
    (binEntropyInv_mem hu₂) (binEntropyInv_mem hu₁) hle
  rw [binEntropy_binEntropyInv hu₁, binEntropy_binEntropyInv hu₂] at h1
  linarith

theorem binEntropyInv_mem_Ioo {u : ℝ} (hu : u ∈ Ioo 0 (Real.log 2)) :
    binEntropyInv u ∈ Ioo (0 : ℝ) (1 / 2) := by
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hu' : u ∈ Icc 0 (Real.log 2) := Ioo_subset_Icc_self hu
  refine ⟨?_, ?_⟩
  · rw [← binEntropyInv_zero]
    exact binEntropyInv_strictMonoOn ⟨le_rfl, hlog.le⟩ hu' hu.1
  · rw [← binEntropyInv_log_two]
    exact binEntropyInv_strictMonoOn hu' ⟨hlog.le, le_rfl⟩ hu.2

theorem binEntropyInv_continuousOn :
    ContinuousOn binEntropyInv (Icc 0 (Real.log 2)) := by
  let e : Icc (0 : ℝ) (1 / 2) ≃ Icc (0 : ℝ) (Real.log 2) :=
    { toFun := fun p ↦ ⟨Real.binEntropy p.1, image_binEntropy_Icc_half ▸ ⟨p.1, p.2, rfl⟩⟩
      invFun := fun u ↦ ⟨binEntropyInv u.1, binEntropyInv_mem u.2⟩
      left_inv := fun p ↦ Subtype.ext (binEntropyInv_binEntropy p.2)
      right_inv := fun u ↦ Subtype.ext (binEntropy_binEntropyInv u.2) }
  have he : Continuous e :=
    (Real.binEntropy_continuous.comp continuous_subtype_val).subtype_mk _
  have hsymm : Continuous e.symm := (he.homeoOfEquivCompactToT2 (f := e)).continuous_symm
  have hcomp : Continuous (fun u : Icc (0 : ℝ) (Real.log 2) ↦ binEntropyInv u.1) :=
    continuous_subtype_val.comp hsymm
  exact continuousOn_iff_continuous_domRestrict.mpr hcomp

theorem hasDerivAt_binEntropyInv {u : ℝ} (hu : u ∈ Ioo 0 (Real.log 2)) :
    HasDerivAt binEntropyInv (Real.log ((1 - binEntropyInv u) / binEntropyInv u))⁻¹ u := by
  set v := binEntropyInv u
  have hv : v ∈ Ioo (0 : ℝ) (1 / 2) := binEntropyInv_mem_Ioo hu
  have hv0 : v ≠ 0 := hv.1.ne'
  have hv1 : v ≠ 1 := by linarith [hv.2]
  have h1v : 0 < 1 - v := by linarith [hv.2]
  have hcont : ContinuousAt binEntropyInv u :=
    binEntropyInv_continuousOn.continuousAt (Icc_mem_nhds hu.1 hu.2)
  have hderiv : HasDerivAt Real.binEntropy (Real.log ((1 - v) / v)) v := by
    have h := Real.hasDerivAt_binEntropy hv0 hv1
    rwa [← Real.log_div h1v.ne' hv0] at h
  have hne : Real.log ((1 - v) / v) ≠ 0 := by
    have hgt : 1 < (1 - v) / v := (one_lt_div hv.1).mpr (by linarith [hv.2])
    exact (Real.log_pos hgt).ne'
  have hfg : ∀ᶠ y in 𝓝 u, Real.binEntropy (binEntropyInv y) = y := by
    filter_upwards [Icc_mem_nhds hu.1 hu.2] with y hy
    exact binEntropy_binEntropyInv hy
  exact hderiv.of_local_left_inverse hcont hne hfg

end BinEntropyInv

/-! ### Part 2: Convexity and Monotonicity of the Wyner–Ziv Mrs. Gerber Function -/

section GerberShannon

/-- The Wyner–Ziv Mrs. Gerber Shannon entropy function
$u \mapsto h(h^{-1}(u) \star p)$. -/
noncomputable def gerberShannon (p u : ℝ) : ℝ :=
  Real.binEntropy (binaryConv (binEntropyInv u) p)

theorem gerberShannon_def (p u : ℝ) :
    gerberShannon p u = Real.binEntropy (binaryConv (binEntropyInv u) p) := by
  rw [gerberShannon]

private theorem binaryConv_one_sub_right (a p : ℝ) :
    binaryConv a (1 - p) = 1 - binaryConv a p := by
  simp only [binaryConv_def]; ring

private theorem binaryConv_one_sub_left (a p : ℝ) :
    binaryConv (1 - a) p = 1 - binaryConv a p := by
  simp only [binaryConv_def]; ring

theorem gerberShannon_one_sub (p u : ℝ) :
    gerberShannon (1 - p) u = gerberShannon p u := by
  simp only [gerberShannon_def, binaryConv_one_sub_right, Real.binEntropy_one_sub]

theorem gerberShannon_binEntropy (p : ℝ) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    gerberShannon p (Real.binEntropy q) = Real.binEntropy (binaryConv q p) := by
  rw [gerberShannon_def, binEntropyInv_binEntropy_eq_min hq]
  rcases le_total q (1 - q) with hle | hge
  · rw [min_eq_left hle]
  · rw [min_eq_right hge, binaryConv_one_sub_left, Real.binEntropy_one_sub]

theorem continuousOn_gerberShannon (p : ℝ) :
    ContinuousOn (gerberShannon p) (Icc 0 (Real.log 2)) := by
  have heq : gerberShannon p =
      fun u ↦ Real.binEntropy (binEntropyInv u * (1 - p) + (1 - binEntropyInv u) * p) := by
    ext u; rw [gerberShannon_def, binaryConv_def]
  rw [heq]
  exact Real.binEntropy_continuous.comp_continuousOn
    ((binEntropyInv_continuousOn.mul continuousOn_const).add
      ((continuousOn_const.sub binEntropyInv_continuousOn).mul continuousOn_const))

/-! #### Auxiliary Analytic Lemmas for Convexity of `gerberShannon` -/

private noncomputable def auxArtanh2 (x : ℝ) : ℝ := Real.log ((1 + x) / (1 - x))

private noncomputable def auxGerberG (x : ℝ) : ℝ := ((1 - x ^ 2) / x) * auxArtanh2 x

private theorem hasDerivAt_auxArtanh2 {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt auxArtanh2 (2 / (1 - x ^ 2)) x := by
  have h1x : 1 - x ≠ 0 := by linarith [hx.2]
  have h1px : 1 + x ≠ 0 := by linarith [hx.1]
  have hnum : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := by
    simpa using (hasDerivAt_id x).const_add 1
  have hden : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  have hq : HasDerivAt (fun t : ℝ ↦ (1 + t) / (1 - t))
      ((1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2) x := hnum.div hden h1x
  have hlog := hq.log (div_ne_zero h1px h1x)
  have h1x2 : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
  have hval : (1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2 / ((1 + x) / (1 - x)) =
      2 / (1 - x ^ 2) := by
    field_simp; ring
  rw [hval] at hlog
  exact hlog

private theorem two_mul_lt_auxArtanh2 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    2 * x < auxArtanh2 x := by
  let b : ℝ → ℝ := fun t ↦ auxArtanh2 t - 2 * t
  have hb_cont : ContinuousOn b (Icc 0 x) := by
    refine ContinuousOn.sub ?_ (continuous_const.mul continuous_id).continuousOn
    intro t ht
    exact (hasDerivAt_auxArtanh2 ⟨by linarith [ht.1], by linarith [ht.2, hx.2]⟩).continuousAt
      |>.continuousWithinAt
  have hb_deriv : ∀ t ∈ interior (Icc 0 x), 0 < deriv b t := by
    intro t ht
    rw [interior_Icc] at ht
    have h1 := hasDerivAt_auxArtanh2 ⟨by linarith [ht.1], by linarith [ht.2, hx.2]⟩
    have h2 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul 2
    rw [(h1.fun_sub h2).deriv]
    have hden : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2, hx.2]
    have hnum : 2 / (1 - t ^ 2) - 2 = 2 * t ^ 2 / (1 - t ^ 2) := by field_simp; ring
    rw [hnum]
    exact div_pos (by nlinarith [ht.1]) hden
  have hmono : StrictMonoOn b (Icc 0 x) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 x) hb_cont hb_deriv
  have hlt := hmono ⟨le_rfl, hx.1.le⟩ ⟨hx.1.le, le_rfl⟩ hx.1
  have hb0 : b 0 = 0 := by simp [b, auxArtanh2]
  linarith

private theorem hasDerivAt_auxGerberG {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt auxGerberG ((2 * x - (1 + x ^ 2) * auxArtanh2 x) / x ^ 2) x := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have h1x2 : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
  have hpow : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-(2 * x)) x := by
    simpa using ((hasDerivAt_pow 2 x).const_sub 1)
  have hfrac : HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) / t)
      ((-(2 * x) * x - (1 - x ^ 2) * 1) / x ^ 2) x := hpow.div (hasDerivAt_id x) hx0
  have hA := hasDerivAt_auxArtanh2 ⟨by linarith [hx.1], hx.2⟩
  have hmul := hfrac.fun_mul hA
  have hval : (-(2 * x) * x - (1 - x ^ 2) * 1) / x ^ 2 * auxArtanh2 x +
      (1 - x ^ 2) / x * (2 / (1 - x ^ 2)) =
      (2 * x - (1 + x ^ 2) * auxArtanh2 x) / x ^ 2 := by
    field_simp; ring
  rw [hval] at hmul
  exact hmul

private theorem strictAntiOn_auxGerberG : StrictAntiOn auxGerberG (Ioo (0 : ℝ) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1) ?_ ?_
  · exact fun x hx ↦ (hasDerivAt_auxGerberG hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(hasDerivAt_auxGerberG hx).deriv]
    have hA : 2 * x < auxArtanh2 x := two_mul_lt_auxArtanh2 hx
    have hnum : 2 * x - (1 + x ^ 2) * auxArtanh2 x < 0 := by nlinarith [hx.1]
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos hx.1)

private noncomputable def auxLogOdds (t : ℝ) : ℝ := Real.log ((1 - t) / t)

private theorem hasDerivAt_auxLogOdds {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) :
    HasDerivAt auxLogOdds (-1 / (t * (1 - t))) t := by
  have ht0 : t ≠ 0 := ht.1.ne'
  have h1t : 1 - t ≠ 0 := by linarith [ht.2]
  have hnum : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub 1
  have hq : HasDerivAt (fun s : ℝ ↦ (1 - s) / s) ((-1 * t - (1 - t) * 1) / t ^ 2) t :=
    hnum.div (hasDerivAt_id t) ht0
  have hlog := hq.log (div_ne_zero h1t ht0)
  have hval : (-1 * t - (1 - t) * 1) / t ^ 2 / ((1 - t) / t) = -1 / (t * (1 - t)) := by
    field_simp; ring
  rw [hval] at hlog
  exact hlog

private theorem auxLogOdds_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) :
    0 < auxLogOdds t :=
  Real.log_pos ((one_lt_div ht.1).mpr (by linarith [ht.2]))

private theorem binaryConv_mem_Ioo_half {v p : ℝ}
    (hv : v ∈ Ioo (0 : ℝ) (1 / 2)) (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) :
    binaryConv v p ∈ Ioo (0 : ℝ) (1 / 2) := by
  rw [binaryConv_def]
  constructor <;> nlinarith [hv.1, hv.2, hp.1, hp.2]

private theorem hasDerivAt_gerberShannon {p u : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) (hu : u ∈ Ioo (0 : ℝ) (Real.log 2)) :
    HasDerivAt (gerberShannon p)
      ((1 - 2 * p) * auxLogOdds (binaryConv (binEntropyInv u) p) /
        auxLogOdds (binEntropyInv u)) u := by
  set v := binEntropyInv u
  set w := binaryConv v p
  have hv : v ∈ Ioo (0 : ℝ) (1 / 2) := binEntropyInv_mem_Ioo hu
  have hw : w ∈ Ioo (0 : ℝ) (1 / 2) := binaryConv_mem_Ioo_half hv hp
  have hinv : HasDerivAt binEntropyInv (auxLogOdds v)⁻¹ u := hasDerivAt_binEntropyInv hu
  have hconv : HasDerivAt (fun t : ℝ ↦ binaryConv t p) (1 - 2 * p) v := by
    have heq : (fun t : ℝ ↦ binaryConv t p) = fun t : ℝ ↦ p + (1 - 2 * p) * t := by
      ext t; rw [binaryConv_def]; ring
    rw [heq]
    simpa using ((hasDerivAt_id v).const_mul (1 - 2 * p)).const_add p
  have hent : HasDerivAt Real.binEntropy (auxLogOdds w) w := by
    have h := Real.hasDerivAt_binEntropy hw.1.ne' (by linarith [hw.2])
    rwa [← Real.log_div (by linarith [hw.2]) hw.1.ne'] at h
  have hcomp := (hent.comp v hconv).comp u hinv
  have hfun : (Real.binEntropy ∘ (fun t : ℝ ↦ binaryConv t p)) ∘ binEntropyInv =
      gerberShannon p := by
    ext t; exact (gerberShannon_def p t).symm
  rw [hfun] at hcomp
  convert hcomp using 1
  ring

private theorem monotoneOn_gerberSlope {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) :
    MonotoneOn (fun v ↦ (1 - 2 * p) * auxLogOdds (binaryConv v p) / auxLogOdds v)
      (Ioo (0 : ℝ) (1 / 2)) := by
  let c : ℝ := 1 - 2 * p
  let φ : ℝ → ℝ := fun v ↦ c * auxLogOdds (binaryConv v p) / auxLogOdds v
  have hc0 : 0 < c := by dsimp [c]; linarith [hp.2]
  have hc1 : c < 1 := by dsimp [c]; linarith [hp.1]
  have hderiv : ∀ v ∈ Ioo (0 : ℝ) (1 / 2),
      HasDerivAt φ
        (c * (((-c / (binaryConv v p * (1 - binaryConv v p))) * auxLogOdds v -
          auxLogOdds (binaryConv v p) * (-1 / (v * (1 - v)))) / (auxLogOdds v) ^ 2)) v := by
    intro v hv
    set w := binaryConv v p
    have hw : w ∈ Ioo (0 : ℝ) (1 / 2) := binaryConv_mem_Ioo_half hv hp
    have hconv : HasDerivAt (fun t : ℝ ↦ binaryConv t p) c v := by
      have heq : (fun t : ℝ ↦ binaryConv t p) = fun t : ℝ ↦ p + c * t := by
        ext t; rw [binaryConv_def]; dsimp [c]; ring
      rw [heq]
      simpa using ((hasDerivAt_id v).const_mul c).const_add p
    have hLw : HasDerivAt (fun t : ℝ ↦ auxLogOdds (binaryConv t p))
        (-1 / (w * (1 - w)) * c) v := by
      simpa only [Function.comp_def] using
        HasDerivAt.comp (h₂ := auxLogOdds) v (hasDerivAt_auxLogOdds hw) hconv
    have hLv : HasDerivAt auxLogOdds (-1 / (v * (1 - v))) v := hasDerivAt_auxLogOdds hv
    have hq := (hLw.const_mul c).div hLv (auxLogOdds_pos hv).ne'
    have hval : (c * (-1 / (w * (1 - w)) * c) * auxLogOdds v -
        c * auxLogOdds w * (-1 / (v * (1 - v)))) / auxLogOdds v ^ 2 =
        c * ((-c / (w * (1 - w)) * auxLogOdds v -
          auxLogOdds w * (-1 / (v * (1 - v)))) / auxLogOdds v ^ 2) := by ring
    rw [hval] at hq
    exact hq
  have hdiff : DifferentiableOn ℝ φ (interior (Ioo (0 : ℝ) (1 / 2))) := by
    intro v hv
    rw [interior_Ioo] at hv
    exact (hderiv v hv).differentiableAt.differentiableWithinAt
  refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 (1 / 2))
    (fun v hv ↦ (hderiv v hv).continuousAt.continuousWithinAt) hdiff ?_
  intro v hv
  rw [interior_Ioo] at hv
  change 0 ≤ deriv φ v
  rw [(hderiv v hv).deriv]
  set w := binaryConv v p
  set x : ℝ := 1 - 2 * v
  set y : ℝ := 1 - 2 * w
  have hx : x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have hy_eq : y = c * x := by dsimp [x, y, w, c]; rw [binaryConv_def]; ring
  have hy : y ∈ Ioo (0 : ℝ) 1 := by
    rw [hy_eq]; exact ⟨mul_pos hc0 hx.1, by nlinarith [hc0, hc1, hx.1, hx.2]⟩
  have hyx : y < x := by rw [hy_eq]; nlinarith [hc1, hx.1]
  have hG : auxGerberG x < auxGerberG y := strictAntiOn_auxGerberG hy hx hyx
  have hLv_eq : auxLogOdds v = auxArtanh2 x := by
    dsimp [auxLogOdds, auxArtanh2, x]
    congr 1; field_simp; ring
  have hLw_eq : auxLogOdds w = auxArtanh2 y := by
    dsimp [auxLogOdds, auxArtanh2, y]
    congr 1; field_simp; ring
  have h1x2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have h1y2 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hvv : v * (1 - v) = (1 - x ^ 2) / 4 := by dsimp [x]; ring
  have hww : w * (1 - w) = (1 - y ^ 2) / 4 := by dsimp [y]; ring
  have hnum : (-c / (w * (1 - w))) * auxLogOdds v - auxLogOdds w * (-1 / (v * (1 - v))) =
      (4 * y / ((1 - x ^ 2) * (1 - y ^ 2))) * (auxGerberG y - auxGerberG x) := by
    rw [hvv, hww, hLv_eq, hLw_eq]
    dsimp [auxGerberG]
    have hx0 : x ≠ 0 := hx.1.ne'
    have hy0 : y ≠ 0 := hy.1.ne'
    have h1x2' : 1 - x ^ 2 ≠ 0 := h1x2.ne'
    have h1y2' : 1 - y ^ 2 ≠ 0 := h1y2.ne'
    have hc_eq : c = y / x := by rw [hy_eq, mul_div_cancel_right₀ c hx0]
    rw [hc_eq]
    field_simp
    ring
  rw [hnum]
  have hpos1 : 0 < 4 * y / ((1 - x ^ 2) * (1 - y ^ 2)) :=
    div_pos (by linarith [hy.1]) (mul_pos h1x2 h1y2)
  have hpos2 : 0 < auxGerberG y - auxGerberG x := sub_pos.mpr hG
  have hpos3 : 0 < (auxLogOdds v) ^ 2 := sq_pos_of_pos (auxLogOdds_pos hv)
  exact mul_nonneg hc0.le (div_nonneg (mul_pos hpos1 hpos2).le hpos3.le)

theorem monotoneOn_gerberShannon {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    MonotoneOn (gerberShannon p) (Icc 0 (Real.log 2)) := by
  wlog hp' : p ≤ 1 / 2 generalizing p
  · have h1p : 1 - p ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
    have h := this h1p (by linarith)
    intro u₁ hu₁ u₂ hu₂ hle
    simpa only [gerberShannon_one_sub] using h hu₁ hu₂ hle
  rcases eq_or_lt_of_le hp.1 with rfl | hp0
  · intro u₁ hu₁ u₂ hu₂ hle
    have h0 : ∀ u ∈ Icc (0 : ℝ) (Real.log 2), gerberShannon 0 u = u := by
      intro u hu
      rw [gerberShannon_def, binaryConv_def]
      simpa using binEntropy_binEntropyInv hu
    rw [h0 u₁ hu₁, h0 u₂ hu₂]
    exact hle
  rcases eq_or_lt_of_le hp' with rfl | hp1
  · intro u₁ _ u₂ _ _
    have hc : ∀ u : ℝ, gerberShannon (1 / 2) u = Real.log 2 := by
      intro u
      rw [gerberShannon_def, binaryConv_def]
      have : binEntropyInv u * (1 - 1 / 2) + (1 - binEntropyInv u) * (1 / 2) = 1 / 2 := by ring
      rw [this, binEntropy_half]
    rw [hc u₁, hc u₂]
  · refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.log 2))
      (continuousOn_gerberShannon p) ?_ ?_
    · intro u hu
      rw [interior_Icc] at hu
      exact (hasDerivAt_gerberShannon ⟨hp0, hp1⟩ hu).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      rw [(hasDerivAt_gerberShannon ⟨hp0, hp1⟩ hu).deriv]
      have hv := binEntropyInv_mem_Ioo hu
      have hw := binaryConv_mem_Ioo_half hv ⟨hp0, hp1⟩
      exact div_nonneg (mul_nonneg (by linarith) (auxLogOdds_pos hw).le)
        (auxLogOdds_pos hv).le

theorem convexOn_gerberShannon {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    ConvexOn ℝ (Icc 0 (Real.log 2)) (gerberShannon p) := by
  wlog hp' : p ≤ 1 / 2 generalizing p
  · have h1p : 1 - p ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
    have h := this h1p (by linarith)
    simpa only [show gerberShannon (1 - p) = gerberShannon p from
      funext (gerberShannon_one_sub p)] using h
  rcases eq_or_lt_of_le hp.1 with rfl | hp0
  · refine (convexOn_id (convex_Icc (0 : ℝ) (Real.log 2))).congr ?_
    intro u hu
    rw [gerberShannon_def, binaryConv_def]
    simpa using (binEntropy_binEntropyInv hu).symm
  rcases eq_or_lt_of_le hp' with rfl | hp1
  · refine (convexOn_const (Real.log 2) (convex_Icc (0 : ℝ) (Real.log 2))).congr ?_
    intro u _
    rw [gerberShannon_def, binaryConv_def]
    have : binEntropyInv u * (1 - 1 / 2) + (1 - binEntropyInv u) * (1 / 2) = 1 / 2 := by ring
    rw [this, binEntropy_half]
  · refine MonotoneOn.convexOn_of_deriv (convex_Icc 0 (Real.log 2))
      (continuousOn_gerberShannon p) ?_ ?_
    · intro u hu
      rw [interior_Icc] at hu
      exact (hasDerivAt_gerberShannon ⟨hp0, hp1⟩ hu).differentiableAt.differentiableWithinAt
    · intro u₁ hu₁ u₂ hu₂ hle
      rw [interior_Icc] at hu₁ hu₂
      rw [(hasDerivAt_gerberShannon ⟨hp0, hp1⟩ hu₁).deriv,
        (hasDerivAt_gerberShannon ⟨hp0, hp1⟩ hu₂).deriv]
      exact monotoneOn_gerberSlope ⟨hp0, hp1⟩
        (binEntropyInv_mem_Ioo hu₁) (binEntropyInv_mem_Ioo hu₂)
        (binEntropyInv_strictMonoOn.monotoneOn
          (Ioo_subset_Icc_self hu₁) (Ioo_subset_Icc_self hu₂) hle)

end GerberShannon

/-! ### Part 3: Binary PMF Identities and Theorem 4 (Wyner–Ziv Mrs. Gerber's Lemma) -/

section ZMod2API

private theorem sum_zmod2 (f : ZMod 2 → ℝ) : ∑ x : ZMod 2, f x = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]

private theorem pmf_zmod2_one (p : PMF (ZMod 2)) : (p 1).toReal = 1 - (p 0).toReal := by
  have hsum := sum_pmf_toReal p
  rw [sum_zmod2] at hsum
  linarith

private theorem pmf_zmod2_zero_mem (p : PMF (ZMod 2)) : (p 0).toReal ∈ Icc (0 : ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg, pmf_toReal_le_one p 0⟩

theorem shannonEntropy_zmod2 (p : PMF (ZMod 2)) :
    shannonEntropy p = Real.binEntropy (p 0).toReal := by
  rw [shannonEntropy_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    sum_zmod2, pmf_zmod2_one p]
  simp only [Real.negMulLog_def]

theorem pmfConv_zmod2_zero (p q : PMF (ZMod 2)) :
    (pmfConv p q 0).toReal = 1 - binaryConv (p 0).toReal (q 0).toReal := by
  rw [pmfConv_toReal, binaryConv_def, sum_zmod2]
  have hneg1 : -(1 : ZMod 2) = 1 := by decide
  rw [add_zero, zero_add, neg_zero, hneg1, pmf_zmod2_one p, pmf_zmod2_one q]
  ring

theorem shannonEntropy_pmfConv_zmod2 (p q : PMF (ZMod 2)) :
    shannonEntropy (pmfConv p q) = Real.binEntropy (binaryConv (p 0).toReal (q 0).toReal) := by
  rw [shannonEntropy_zmod2, pmfConv_zmod2_zero, Real.binEntropy_one_sub]

theorem shannonEntropy_zmod2_mem (p : PMF (ZMod 2)) :
    shannonEntropy p ∈ Icc 0 (Real.log 2) := by
  rw [shannonEntropy_zmod2]
  have hp := pmf_zmod2_zero_mem p
  exact ⟨Real.binEntropy_nonneg hp.1 hp.2, Real.binEntropy_le_log_two⟩

private theorem integrable_shannonEntropy_zmod2 {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (post : Y → PMF (ZMod 2))
    (hpost : Measurable fun y ↦ (post y 0).toReal) :
    Integrable (fun y ↦ shannonEntropy (post y)) μ := by
  have hm : Measurable fun y ↦ shannonEntropy (post y) := by
    simp_rw [shannonEntropy_zmod2]
    exact Real.binEntropy_continuous.measurable.comp hpost
  refine Integrable.of_bound hm.aestronglyMeasurable (Real.log 2)
    (Eventually.of_forall fun y ↦ ?_)
  have hmem := shannonEntropy_zmod2_mem (post y)
  rw [Real.norm_of_nonneg hmem.1]
  exact hmem.2

theorem condShannonEntropy_zmod2_mem {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (post : Y → PMF (ZMod 2))
    (hpost : Measurable fun y ↦ (post y 0).toReal) :
    condShannonEntropy μ post ∈ Icc 0 (Real.log 2) := by
  rw [condShannonEntropy_def]
  have hint := integrable_shannonEntropy_zmod2 μ post hpost
  refine ⟨integral_nonneg fun y ↦ (shannonEntropy_zmod2_mem (post y)).1, ?_⟩
  calc
    ∫ y, shannonEntropy (post y) ∂μ ≤ ∫ _y, Real.log 2 ∂μ :=
      integral_mono hint (integrable_const _) fun y ↦ (shannonEntropy_zmod2_mem (post y)).2
    _ = Real.log 2 := by simp

/-- **Theorem 4 (Wyner–Ziv Mrs. Gerber's Lemma, `thm:originalMGL`, `main.tex:379-385`)**:
for independent $\mathbb{Z}_2$-valued random variables $X_0, X_1$ with side information
$(Y_0, Y_1)$ and posterior distributions `post₀`, `post₁`, the conditional Shannon entropy of
$X_0 \oplus X_1$ given $(Y_0, Y_1)$ satisfies
$$h(h^{-1}(H(X_0 \mid Y_0)) \star h^{-1}(H(X_1 \mid Y_1))) \le H(X_0 \oplus X_1 \mid Y_0, Y_1).$$ -/
theorem thm4_wynerZiv_mgl {Y₀ Y₁ : Type*} [MeasurableSpace Y₀] [MeasurableSpace Y₁]
    (μ₀ : Measure Y₀) [IsProbabilityMeasure μ₀]
    (μ₁ : Measure Y₁) [IsProbabilityMeasure μ₁]
    (post₀ : Y₀ → PMF (ZMod 2)) (post₁ : Y₁ → PMF (ZMod 2))
    (h₀ : Measurable fun y₀ ↦ (post₀ y₀ 0).toReal)
    (h₁ : Measurable fun y₁ ↦ (post₁ y₁ 0).toReal) :
    Real.binEntropy
      (binaryConv (binEntropyInv (condShannonEntropy μ₀ post₀))
        (binEntropyInv (condShannonEntropy μ₁ post₁))) ≤
      condShannonEntropy (μ₀.prod μ₁) (fun y ↦ pmfConv (post₀ y.1) (post₁ y.2)) := by
  set H₀ := condShannonEntropy μ₀ post₀
  set H₁ := condShannonEntropy μ₁ post₁
  set q₁ := binEntropyInv H₁
  have hH₁ : H₁ ∈ Icc 0 (Real.log 2) := condShannonEntropy_zmod2_mem μ₁ post₁ h₁
  have hq₁ : q₁ ∈ Icc (0 : ℝ) 1 :=
    ⟨(binEntropyInv_mem hH₁).1, by linarith [(binEntropyInv_mem hH₁).2]⟩
  have hint_ent₀ := integrable_shannonEntropy_zmod2 μ₀ post₀ h₀
  have hint_ent₁ := integrable_shannonEntropy_zmod2 μ₁ post₁ h₁
  have hmeas_prod0 : Measurable fun y : Y₀ × Y₁ ↦ (pmfConv (post₀ y.1) (post₁ y.2) 0).toReal := by
    simp_rw [pmfConv_zmod2_zero, binaryConv_def]
    have hf₀ : Measurable fun y : Y₀ × Y₁ ↦ (post₀ y.1 0).toReal := h₀.comp measurable_fst
    have hf₁ : Measurable fun y : Y₀ × Y₁ ↦ (post₁ y.2 0).toReal := h₁.comp measurable_snd
    exact measurable_const.sub
      ((hf₀.mul (measurable_const.sub hf₁)).add ((measurable_const.sub hf₀).mul hf₁))
  have hint_prod :=
    integrable_shannonEntropy_zmod2 (μ₀.prod μ₁) (fun y ↦ pmfConv (post₀ y.1) (post₁ y.2))
      hmeas_prod0
  have hinner : ∀ y₀ : Y₀,
      gerberShannon q₁ (shannonEntropy (post₀ y₀)) ≤
        ∫ y₁, shannonEntropy (pmfConv (post₀ y₀) (post₁ y₁)) ∂μ₁ := by
    intro y₀
    set p₀ := (post₀ y₀ 0).toReal
    have hp₀ : p₀ ∈ Icc (0 : ℝ) 1 := pmf_zmod2_zero_mem (post₀ y₀)
    have hcomp_pt : ∀ y₁ : Y₁,
        gerberShannon p₀ (shannonEntropy (post₁ y₁)) =
          shannonEntropy (pmfConv (post₀ y₀) (post₁ y₁)) := fun y₁ ↦ by
      rw [shannonEntropy_zmod2, shannonEntropy_pmfConv_zmod2,
        gerberShannon_binEntropy p₀ (pmf_zmod2_zero_mem (post₁ y₁)), binaryConv_comm]
    have hmeas_y₁ : Measurable fun y₁ : Y₁ ↦ (pmfConv (post₀ y₀) (post₁ y₁) 0).toReal := by
      simp_rw [pmfConv_zmod2_zero, binaryConv_def]
      exact measurable_const.sub
        ((measurable_const.mul (measurable_const.sub h₁)).add
          ((measurable_const.sub measurable_const).mul h₁))
    have hint_g : Integrable (gerberShannon p₀ ∘ fun y₁ ↦ shannonEntropy (post₁ y₁)) μ₁ := by
      have heq : (gerberShannon p₀ ∘ fun y₁ ↦ shannonEntropy (post₁ y₁)) =
          fun y₁ ↦ shannonEntropy (pmfConv (post₀ y₀) (post₁ y₁)) := funext hcomp_pt
      rw [heq]
      exact integrable_shannonEntropy_zmod2 μ₁ (fun y₁ ↦ pmfConv (post₀ y₀) (post₁ y₁)) hmeas_y₁
    have hjensen := (convexOn_gerberShannon hp₀).map_integral_le
      (continuousOn_gerberShannon p₀) isClosed_Icc
      (Eventually.of_forall fun y₁ ↦ shannonEntropy_zmod2_mem (post₁ y₁))
      hint_ent₁ hint_g
    have hlhs : gerberShannon q₁ (shannonEntropy (post₀ y₀)) = gerberShannon p₀ H₁ := by
      rw [shannonEntropy_zmod2, gerberShannon_binEntropy q₁ hp₀, gerberShannon_def,
        binaryConv_comm]
    rw [hlhs]
    simpa only [H₁, condShannonEntropy_def, hcomp_pt] using hjensen
  have hint_outer_l : Integrable (gerberShannon q₁ ∘ fun y₀ ↦ shannonEntropy (post₀ y₀)) μ₀ := by
    have heq : (gerberShannon q₁ ∘ fun y₀ ↦ shannonEntropy (post₀ y₀)) =
        fun y₀ ↦ Real.binEntropy (binaryConv (post₀ y₀ 0).toReal q₁) := by
      ext y₀
      simp only [Function.comp_apply, shannonEntropy_zmod2]
      exact gerberShannon_binEntropy q₁ (pmf_zmod2_zero_mem (post₀ y₀))
    rw [heq]
    have hm : Measurable fun y₀ ↦ Real.binEntropy (binaryConv (post₀ y₀ 0).toReal q₁) := by
      simp_rw [binaryConv_def]
      exact Real.binEntropy_continuous.measurable.comp
        ((h₀.mul measurable_const).add ((measurable_const.sub h₀).mul measurable_const))
    refine Integrable.of_bound hm.aestronglyMeasurable (Real.log 2)
      (Eventually.of_forall fun y₀ ↦ ?_)
    have hbc : binaryConv (post₀ y₀ 0).toReal q₁ ∈ Icc (0 : ℝ) 1 := by
      have hp₀ := pmf_zmod2_zero_mem (post₀ y₀)
      rw [binaryConv_def]
      constructor <;> nlinarith [hp₀.1, hp₀.2, hq₁.1, hq₁.2]
    rw [Real.norm_of_nonneg (Real.binEntropy_nonneg hbc.1 hbc.2)]
    exact Real.binEntropy_le_log_two
  have hjensen₀ := (convexOn_gerberShannon hq₁).map_integral_le
    (continuousOn_gerberShannon q₁) isClosed_Icc
    (Eventually.of_forall fun y₀ ↦ shannonEntropy_zmod2_mem (post₀ y₀))
    hint_ent₀ hint_outer_l
  have hmono : ∫ y₀, gerberShannon q₁ (shannonEntropy (post₀ y₀)) ∂μ₀ ≤
      ∫ y₀, ∫ y₁, shannonEntropy (pmfConv (post₀ y₀) (post₁ y₁)) ∂μ₁ ∂μ₀ :=
    integral_mono hint_outer_l hint_prod.integral_prod_left hinner
  calc
    Real.binEntropy (binaryConv (binEntropyInv H₀) q₁)
        = gerberShannon q₁ (∫ y₀, shannonEntropy (post₀ y₀) ∂μ₀) := by
          rw [gerberShannon_def, ← condShannonEntropy_def]
    _ ≤ ∫ y₀, gerberShannon q₁ (shannonEntropy (post₀ y₀)) ∂μ₀ := hjensen₀
    _ ≤ ∫ y₀, ∫ y₁, shannonEntropy (pmfConv (post₀ y₀) (post₁ y₁)) ∂μ₁ ∂μ₀ := hmono
    _ = condShannonEntropy (μ₀.prod μ₁) (fun y ↦ pmfConv (post₀ y.1) (post₁ y.2)) := by
          rw [condShannonEntropy_def, MeasureTheory.integral_prod _ hint_prod]

end ZMod2API

/-! ### Part 4: Theorem 5 (Hirche's Binary Min-Entropy Mrs. Gerber's Lemma) -/

section HircheMinEntropy

theorem maxProb_zmod2 (p : PMF (ZMod 2)) :
    maxProb p = max (p 0).toReal (1 - (p 0).toReal) := by
  rw [maxProb_def, ← pmf_zmod2_one p]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun x _ ↦ ?_
    fin_cases x
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (Finset.le_sup' (f := fun x ↦ (p x).toReal) (Finset.mem_univ 0))
      (Finset.le_sup' (f := fun x ↦ (p x).toReal) (Finset.mem_univ 1))

theorem minEntropy_zmod2 (p : PMF (ZMod 2)) :
    minEntropy p = binMinEntropy (p 0).toReal := by
  rw [minEntropy_def, binMinEntropy_def, maxProb_zmod2]

theorem maxProb_pmfConv_zmod2 (p q : PMF (ZMod 2)) :
    maxProb (pmfConv p q) = maxProb p * maxProb q + (1 - maxProb p) * (1 - maxProb q) := by
  rw [maxProb_zmod2, pmfConv_zmod2_zero, maxProb_zmod2, maxProb_zmod2, binaryConv_def]
  set a := (p 0).toReal
  set b := (q 0).toReal
  rcases le_total a (1 / 2) with ha | ha <;> rcases le_total b (1 / 2) with hb | hb
  · rw [max_eq_left (by nlinarith), max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  · rw [max_eq_right (by nlinarith), max_eq_right (by linarith), max_eq_left (by linarith)]
    ring
  · rw [max_eq_right (by nlinarith), max_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · rw [max_eq_left (by nlinarith), max_eq_left (by linarith), max_eq_left (by linarith)]
    ring

theorem maxProb_pmfConv_zmod2_eq_one_sub_binaryConv (p q : PMF (ZMod 2)) :
    maxProb (pmfConv p q) = 1 - binaryConv (1 - maxProb p) (1 - maxProb q) := by
  rw [maxProb_pmfConv_zmod2, binaryConv_def]
  ring

private theorem integrable_maxProb_zmod2 {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (post : Y → PMF (ZMod 2))
    (hpost : Measurable fun y ↦ (post y 0).toReal) :
    Integrable (fun y ↦ maxProb (post y)) μ := by
  have hm : Measurable fun y ↦ maxProb (post y) := by
    simp_rw [maxProb_zmod2]
    exact hpost.max (measurable_const.sub hpost)
  exact Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun y ↦ by
    rw [Real.norm_of_nonneg (maxProb_pos (post y)).le]
    exact maxProb_le_one (post y))

private theorem mapSuccessProb_zmod2_mem {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (post : Y → PMF (ZMod 2))
    (hpost : Measurable fun y ↦ (post y 0).toReal) :
    mapSuccessProb μ post ∈ Icc (1 / 2 : ℝ) 1 := by
  rw [mapSuccessProb_def]
  have hle : ∀ y, (1 / 2 : ℝ) ≤ maxProb (post y) := fun y ↦ by
    have h := inv_card_le_maxProb (post y)
    simpa [ZMod.card] using h
  have hint := integrable_maxProb_zmod2 μ post hpost
  constructor
  · calc
      (1 / 2 : ℝ) = ∫ _y, (1 / 2 : ℝ) ∂μ := by simp
      _ ≤ ∫ y, maxProb (post y) ∂μ := integral_mono (integrable_const _) hint hle
  · calc
      ∫ y, maxProb (post y) ∂μ ≤ ∫ _y, (1 : ℝ) ∂μ :=
        integral_mono hint (integrable_const _) fun y ↦ maxProb_le_one (post y)
      _ = 1 := by simp

/-- **Theorem 5 (Hirche's Min-Entropy Mrs. Gerber's Lemma, `thm:inftyMGL`, `main.tex:390-397`)**:
for independent $\mathbb{Z}_2$-valued random variables $X_0, X_1$ with side information
$(Y_0, Y_1)$ and posterior distributions `post₀`, `post₁`, the conditional min-entropy of
$X_0 \oplus X_1$ given $(Y_0, Y_1)$ satisfies the exact identity
$$H_\infty(X_0 \oplus X_1 \mid Y_0, Y_1) =
  h_\infty(h_\infty^{-1}(H_\infty(X_0 \mid Y_0)) \star h_\infty^{-1}(H_\infty(X_1 \mid Y_1))).$$ -/
theorem thm5_hirche_minEntropy_mgl {Y₀ Y₁ : Type*} [MeasurableSpace Y₀] [MeasurableSpace Y₁]
    (μ₀ : Measure Y₀) [IsProbabilityMeasure μ₀]
    (μ₁ : Measure Y₁) [IsProbabilityMeasure μ₁]
    (post₀ : Y₀ → PMF (ZMod 2)) (post₁ : Y₁ → PMF (ZMod 2))
    (h₀ : Measurable fun y₀ ↦ (post₀ y₀ 0).toReal)
    (h₁ : Measurable fun y₁ ↦ (post₁ y₁ 0).toReal) :
    condMinEntropy (μ₀.prod μ₁) (fun y ↦ pmfConv (post₀ y.1) (post₁ y.2)) =
      binMinEntropy
        (binaryConv (binMinEntropyInv (condMinEntropy μ₀ post₀))
          (binMinEntropyInv (condMinEntropy μ₁ post₁))) := by
  set P₀ := mapSuccessProb μ₀ post₀
  set P₁ := mapSuccessProb μ₁ post₁
  have hP₀ : P₀ ∈ Icc (1 / 2 : ℝ) 1 := mapSuccessProb_zmod2_mem μ₀ post₀ h₀
  have hP₁ : P₁ ∈ Icc (1 / 2 : ℝ) 1 := mapSuccessProb_zmod2_mem μ₁ post₁ h₁
  have hP₀pos : 0 < P₀ := by linarith [hP₀.1]
  have hP₁pos : 0 < P₁ := by linarith [hP₁.1]
  have hinv₀ : binMinEntropyInv (condMinEntropy μ₀ post₀) = 1 - P₀ := by
    rw [binMinEntropyInv_def, condMinEntropy_def, neg_neg, Real.exp_log hP₀pos]
  have hinv₁ : binMinEntropyInv (condMinEntropy μ₁ post₁) = 1 - P₁ := by
    rw [binMinEntropyInv_def, condMinEntropy_def, neg_neg, Real.exp_log hP₁pos]
  have hm₀ : Measurable fun y₀ ↦ maxProb (post₀ y₀) := by
    simp_rw [maxProb_zmod2]; exact h₀.max (measurable_const.sub h₀)
  have hm₁ : Measurable fun y₁ ↦ maxProb (post₁ y₁) := by
    simp_rw [maxProb_zmod2]; exact h₁.max (measurable_const.sub h₁)
  have hint₀ := integrable_maxProb_zmod2 μ₀ post₀ h₀
  have hint₁ := integrable_maxProb_zmod2 μ₁ post₁ h₁
  have hint_prod₁ : Integrable (fun y : Y₀ × Y₁ ↦ maxProb (post₀ y.1) * maxProb (post₁ y.2))
      (μ₀.prod μ₁) := by
    refine Integrable.of_bound
      ((hm₀.comp measurable_fst).mul (hm₁.comp measurable_snd)).aestronglyMeasurable 1
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (maxProb_pos _).le (maxProb_pos _).le)]
    nlinarith [maxProb_pos (post₀ y.1), maxProb_le_one (post₀ y.1),
      maxProb_pos (post₁ y.2), maxProb_le_one (post₁ y.2)]
  have hint_prod₂ : Integrable
      (fun y : Y₀ × Y₁ ↦ (1 - maxProb (post₀ y.1)) * (1 - maxProb (post₁ y.2)))
      (μ₀.prod μ₁) := by
    refine Integrable.of_bound
      ((measurable_const.sub (hm₀.comp measurable_fst)).mul
        (measurable_const.sub (hm₁.comp measurable_snd))).aestronglyMeasurable 1
      (Eventually.of_forall fun y ↦ ?_)
    have h0a : 0 ≤ 1 - maxProb (post₀ y.1) := sub_nonneg.mpr (maxProb_le_one _)
    have h1a : 1 - maxProb (post₀ y.1) ≤ 1 := by linarith [maxProb_pos (post₀ y.1)]
    have h0b : 0 ≤ 1 - maxProb (post₁ y.2) := sub_nonneg.mpr (maxProb_le_one _)
    have h1b : 1 - maxProb (post₁ y.2) ≤ 1 := by linarith [maxProb_pos (post₁ y.2)]
    rw [Real.norm_of_nonneg (mul_nonneg h0a h0b)]
    nlinarith
  have hmap : mapSuccessProb (μ₀.prod μ₁) (fun y ↦ pmfConv (post₀ y.1) (post₁ y.2)) =
      P₀ * P₁ + (1 - P₀) * (1 - P₁) := by
    rw [mapSuccessProb_def]
    simp_rw [maxProb_pmfConv_zmod2]
    rw [integral_add hint_prod₁ hint_prod₂,
      MeasureTheory.integral_prod_mul (fun y₀ ↦ maxProb (post₀ y₀)) (fun y₁ ↦ maxProb (post₁ y₁)),
      MeasureTheory.integral_prod_mul (fun y₀ ↦ 1 - maxProb (post₀ y₀))
        (fun y₁ ↦ 1 - maxProb (post₁ y₁)),
      integral_sub (integrable_const 1) hint₀,
      integral_sub (integrable_const 1) hint₁]
    simp [P₀, P₁, mapSuccessProb_def]
  rw [condMinEntropy_def, hmap, hinv₀, hinv₁, binMinEntropy_def, binaryConv_def]
  congr 2
  have hge : (1 - P₀) * (1 - (1 - P₁)) + (1 - (1 - P₀)) * (1 - P₁) ≤
      1 - ((1 - P₀) * (1 - (1 - P₁)) + (1 - (1 - P₀)) * (1 - P₁)) := by
    nlinarith [hP₀.1, hP₁.1]
  rw [max_eq_right hge]
  ring

end HircheMinEntropy

end Papers.arxiv_2305_06276
