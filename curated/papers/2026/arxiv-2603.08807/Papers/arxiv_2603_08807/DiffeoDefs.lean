module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuly Billig, "Time warping with Hellinger
   elasticity", arXiv:2603.08807 (v1), https://arxiv.org/abs/2603.08807. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.SkorokhodSpace.UnitInterval
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Diffeomorphism Group $\mathrm{Diff}([0, 1])$

This module defines the group `Diff01` of orientation-preserving $C^1$ diffeomorphisms of
$[0, 1]$ from Section 2 of Yuly Billig,
*Time warping with Hellinger elasticity* (`arXiv:2603.08807v1`), together with its group
structure, calculus API, canonical embedding into `ProbabilityTheory.TimeChange01`, and concrete
families (`quadDiffeo`, `moebiusDiffeo`).
-/

public section

namespace Papers.arxiv_2603_08807

open Set Filter Topology

/-- The group $\mathrm{Diff}([0,1])$ of orientation-preserving $C^1$ diffeomorphisms of $[0, 1]$,
represented as functions $\mathbb{R} \to \mathbb{R}$ that are $C^1$ on $[0, 1]$ with positive
derivative within $[0, 1]$, fix $0$ and $1$, and equal the identity outside $[0, 1]$. -/
structure Diff01 where
  /-- Underlying function $\mathbb{R} \to \mathbb{R}$, extended by the identity outside
  $[0, 1]$. -/
  toFun : ℝ → ℝ
  /-- Outside $[0, 1]$, the function is extended by the identity. -/
  eq_id_outside' : ∀ t ∉ Icc (0 : ℝ) 1, toFun t = t
  /-- The left endpoint $0$ is fixed. -/
  map_zero' : toFun 0 = 0
  /-- The right endpoint $1$ is fixed. -/
  map_one' : toFun 1 = 1
  /-- The function is continuously differentiable of order $1$ on $[0, 1]$. -/
  contDiffOn' : ContDiffOn ℝ 1 toFun (Icc 0 1)
  /-- The derivative within $[0, 1]$ is strictly positive at every point of $[0, 1]$. -/
  deriv_pos' : ∀ t ∈ Icc (0 : ℝ) 1, 0 < derivWithin toFun (Icc 0 1) t

namespace Diff01

/-- Coercion of an element of `Diff01` to a function $\mathbb{R} \to \mathbb{R}$. -/
instance : FunLike Diff01 ℝ ℝ where
  coe := Diff01.toFun
  coe_injective α β h := by cases α; cases β; congr

/-- The `toFun` projection coincides with the `FunLike` coercion. -/
@[simp]
theorem toFun_eq_coe (α : Diff01) : α.toFun = α := rfl

/-- An element of `Diff01` acts as the identity outside $[0, 1]$. -/
theorem eq_id_outside (α : Diff01) {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1) : α t = t :=
  α.eq_id_outside' t ht

/-- Two diffeomorphisms in `Diff01` are equal if and only if they agree on $[0, 1]$. -/
@[ext]
theorem ext {α β : Diff01} (h : ∀ t ∈ Icc (0 : ℝ) 1, α t = β t) : α = β := by
  apply DFunLike.ext; intro t
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact h t ht
  · rw [α.eq_id_outside ht, β.eq_id_outside ht]

/-- An element of `Diff01` fixes $0$. -/
@[simp]
theorem map_zero (α : Diff01) : α 0 = 0 := α.map_zero'

/-- An element of `Diff01` fixes $1$. -/
@[simp]
theorem map_one (α : Diff01) : α 1 = 1 := α.map_one'

/-- An element of `Diff01` is $C^1$ on $[0, 1]$. -/
theorem contDiffOn (α : Diff01) : ContDiffOn ℝ 1 α (Icc 0 1) := α.contDiffOn'

/-- The derivative of $\alpha \in \mathrm{Diff}([0, 1])$ within $[0, 1]$. -/
@[expose] noncomputable def deriv01 (α : Diff01) (t : ℝ) : ℝ :=
  derivWithin α (Icc 0 1) t

/-- Unfolding lemma for `deriv01`. -/
theorem deriv01_def (α : Diff01) (t : ℝ) : α.deriv01 t = derivWithin α (Icc 0 1) t := rfl

/-- Characterization of $C^1$ regularity on $[0, 1]$ via differentiability and continuity of the
derivative within $[0, 1]$. -/
theorem contDiffOn_one_Icc_iff {f : ℝ → ℝ} :
    ContDiffOn ℝ 1 f (Icc (0 : ℝ) 1) ↔
      DifferentiableOn ℝ f (Icc 0 1) ∧ ContinuousOn (derivWithin f (Icc 0 1)) (Icc 0 1) :=
  contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)

/-- An element of `Diff01` is differentiable on $[0, 1]$. -/
theorem differentiableOn (α : Diff01) : DifferentiableOn ℝ α (Icc 0 1) :=
  (contDiffOn_one_Icc_iff.mp α.contDiffOn').1

/-- The derivative `deriv01` of an element of `Diff01` is continuous on $[0, 1]$. -/
theorem continuousOn_deriv01 (α : Diff01) : ContinuousOn α.deriv01 (Icc 0 1) :=
  (contDiffOn_one_Icc_iff.mp α.contDiffOn').2

/-- An element of `Diff01` is continuous on $[0, 1]$. -/
theorem continuousOn (α : Diff01) : ContinuousOn α (Icc 0 1) :=
  α.differentiableOn.continuousOn

/-- At every point $t \in [0, 1]$, $\alpha$ has derivative `α.deriv01 t` within $[0, 1]$. -/
theorem hasDerivWithinAt_deriv01 (α : Diff01) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt α (α.deriv01 t) (Icc 0 1) t :=
  (α.differentiableOn t ht).hasDerivWithinAt

/-- The derivative `α.deriv01 t` is strictly positive for all $t \in [0, 1]$. -/
theorem deriv01_pos (α : Diff01) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 < α.deriv01 t :=
  α.deriv_pos' t ht

/-- The derivative `α.deriv01 t` is non-negative for all $t \in [0, 1]$. -/
theorem deriv01_nonneg (α : Diff01) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ α.deriv01 t :=
  le_of_lt (α.deriv01_pos ht)

/-- The derivative `α.deriv01 t` is nonzero for all $t \in [0, 1]$. -/
theorem deriv01_ne_zero (α : Diff01) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : α.deriv01 t ≠ 0 :=
  ne_of_gt (α.deriv01_pos ht)

/-- Construct an element of `Diff01` from any function $f : \mathbb{R} \to \mathbb{R}$ that fixes
$0$ and $1$, is $C^1$ on $[0, 1]$, and has strictly positive derivative within $[0, 1]$, by
extending $f$ as the identity outside $[0, 1]$. -/
noncomputable def ofC1On (f : ℝ → ℝ) (h0 : f 0 = 0) (h1 : f 1 = 1)
    (hc : ContDiffOn ℝ 1 f (Icc 0 1))
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, 0 < derivWithin f (Icc 0 1) t) : Diff01 where
  toFun t := by classical exact if t ∈ Icc (0 : ℝ) 1 then f t else t
  eq_id_outside' t ht := by simp [ht]
  map_zero' := by simp [show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨le_refl 0, zero_le_one⟩, h0]
  map_one' := by simp [show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_refl 1⟩, h1]
  contDiffOn' := hc.congr fun t ht => by simp [ht]
  deriv_pos' t ht := by
    have heq : EqOn (fun s => by classical exact if s ∈ Icc (0 : ℝ) 1 then f s else s) f
        (Icc 0 1) := fun s hs => by simp [hs]
    rw [derivWithin_congr heq (heq ht)]; exact hd t ht

/-- Evaluation of `ofC1On` at a point $t \in [0, 1]$. -/
@[simp]
theorem ofC1On_apply_of_mem (f : ℝ → ℝ) (h0 : f 0 = 0) (h1 : f 1 = 1)
    (hc : ContDiffOn ℝ 1 f (Icc 0 1))
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, 0 < derivWithin f (Icc 0 1) t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ofC1On f h0 h1 hc hd t = f t := by
  change (by classical exact if t ∈ Icc (0 : ℝ) 1 then f t else t) = f t; simp [ht]

/-- Evaluation of `ofC1On` at a point $t \notin [0, 1]$. -/
@[simp]
theorem ofC1On_apply_of_not_mem (f : ℝ → ℝ) (h0 : f 0 = 0) (h1 : f 1 = 1)
    (hc : ContDiffOn ℝ 1 f (Icc 0 1))
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, 0 < derivWithin f (Icc 0 1) t)
    {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1) :
    ofC1On f h0 h1 hc hd t = t :=
  eq_id_outside _ ht

/-- The derivative `deriv01` of `ofC1On` on $[0, 1]$. -/
@[simp]
theorem deriv01_ofC1On (f : ℝ → ℝ) (h0 : f 0 = 0) (h1 : f 1 = 1)
    (hc : ContDiffOn ℝ 1 f (Icc 0 1))
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, 0 < derivWithin f (Icc 0 1) t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (ofC1On f h0 h1 hc hd).deriv01 t = derivWithin f (Icc 0 1) t := by
  have heq : EqOn (ofC1On f h0 h1 hc hd) f (Icc 0 1) :=
    fun s hs => ofC1On_apply_of_mem f h0 h1 hc hd hs
  exact derivWithin_congr heq (heq ht)

/-- Every $\alpha \in \mathrm{Diff}([0, 1])$ is strictly increasing on $[0, 1]$. -/
theorem strictMonoOn (α : Diff01) : StrictMonoOn α (Icc 0 1) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 1) α.continuousOn
  · intro t ht; rw [interior_Icc] at ht
    exact (α.hasDerivWithinAt_deriv01 (Ioo_subset_Icc_self ht)).mono
      (by rw [interior_Icc]; exact Ioo_subset_Icc_self)
  · intro t ht; rw [interior_Icc] at ht
    exact α.deriv01_pos (Ioo_subset_Icc_self ht)

/-- Every $\alpha \in \mathrm{Diff}([0, 1])$ maps $[0, 1]$ into $[0, 1]$. -/
theorem mapsTo_Icc (α : Diff01) : MapsTo α (Icc 0 1) (Icc 0 1) := by
  intro t ht
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_refl 0, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl 1⟩
  refine ⟨?_, ?_⟩
  · rw [← α.map_zero]; exact α.strictMonoOn.monotoneOn h0 ht ht.1
  · rw [← α.map_one]; exact α.strictMonoOn.monotoneOn ht h1 ht.2

/-- Every $\alpha \in \mathrm{Diff}([0, 1])$ is strictly increasing on $\mathbb{R}$. -/
theorem strictMono (α : Diff01) : StrictMono α := by
  intro x y hxy
  by_cases hx0 : x < 0
  · rw [α.eq_id_outside fun h => not_lt_of_ge h.1 hx0]
    by_cases hy0 : y < 0
    · rw [α.eq_id_outside fun h => not_lt_of_ge h.1 hy0]; exact hxy
    · push Not at hy0
      by_cases hy1 : y ≤ 1
      · exact lt_of_lt_of_le hx0 (α.mapsTo_Icc ⟨hy0, hy1⟩).1
      · push Not at hy1
        rw [α.eq_id_outside fun h => not_lt_of_ge h.2 hy1]; exact hxy
  · push Not at hx0
    by_cases hx1 : x ≤ 1
    · have hx : x ∈ Icc (0 : ℝ) 1 := ⟨hx0, hx1⟩
      by_cases hy1 : y ≤ 1
      · exact α.strictMonoOn hx ⟨le_trans hx0 (le_of_lt hxy), hy1⟩ hxy
      · push Not at hy1
        rw [α.eq_id_outside fun h => not_lt_of_ge h.2 hy1]
        exact lt_of_le_of_lt (α.mapsTo_Icc hx).2 hy1
    · push Not at hx1
      have hy1 : 1 < y := lt_trans hx1 hxy
      rw [α.eq_id_outside fun h => not_lt_of_ge h.2 hx1,
          α.eq_id_outside fun h => not_lt_of_ge h.2 hy1]
      exact hxy

/-- Every $\alpha \in \mathrm{Diff}([0, 1])$ is injective on $\mathbb{R}$. -/
theorem injective (α : Diff01) : Function.Injective α :=
  α.strictMono.injective

/-- For any $\alpha \in \mathrm{Diff}([0, 1])$ and $t \in \mathbb{R}$, $\alpha(t) \in [0, 1]$ if
and only if $t \in [0, 1]$. -/
theorem mem_Icc_iff (α : Diff01) {t : ℝ} : α t ∈ Icc (0 : ℝ) 1 ↔ t ∈ Icc 0 1 := by
  simp only [mem_Icc]
  have h0 : 0 ≤ α t ↔ 0 ≤ t := by
    simpa only [α.map_zero] using α.strictMono.le_iff_le (a := 0) (b := t)
  have h1 : α t ≤ 1 ↔ t ≤ 1 := by
    simpa only [α.map_one] using α.strictMono.le_iff_le (a := t) (b := 1)
  rw [h0, h1]

/-- Every $\alpha \in \mathrm{Diff}([0, 1])$ is continuous on all of $\mathbb{R}$. -/
theorem continuous (α : Diff01) : Continuous α := by
  have h1 : ContinuousOn α (Iic 1) := by
    have heq : Iic (1 : ℝ) = Iic 0 ∪ Icc 0 1 := by
      ext x; simp only [mem_Iic, mem_union, mem_Icc]
      refine ⟨fun hx => (le_total x 0).imp id fun h => ⟨h, hx⟩, ?_⟩
      rintro (hx | ⟨_, hx⟩)
      · exact le_trans hx zero_le_one
      · exact hx
    rw [heq]
    refine ContinuousOn.union_of_isClosed ?_ α.continuousOn isClosed_Iic isClosed_Icc
    refine continuousOn_id.congr fun x hx => ?_
    rcases lt_or_eq_of_le (mem_Iic.mp hx) with hlt | rfl
    · exact α.eq_id_outside fun h => not_lt_of_ge h.1 hlt
    · exact α.map_zero
  have h2 : ContinuousOn α (Ici 1) := by
    refine continuousOn_id.congr fun x hx => ?_
    rcases lt_or_eq_of_le (mem_Ici.mp hx) with hlt | rfl
    · exact α.eq_id_outside fun h => not_lt_of_ge h.2 hlt
    · exact α.map_one
  rw [← continuousOn_univ, ← Iic_union_Ici (a := (1 : ℝ))]
  exact h1.union_of_isClosed h2 isClosed_Iic isClosed_Ici

/-- The image of $[0, 1]$ under $\alpha \in \mathrm{Diff}([0, 1])$ is $[0, 1]$. -/
@[simp]
theorem image_Icc (α : Diff01) : α '' Icc 0 1 = Icc 0 1 := by
  apply Subset.antisymm α.mapsTo_Icc.image_subset
  have hsub : Icc (α 0) (α 1) ⊆ α '' Icc 0 1 :=
    intermediate_value_Icc zero_le_one α.continuousOn
  rwa [α.map_zero, α.map_one] at hsub

/-- Every $\alpha \in \mathrm{Diff}([0, 1])$ is surjective on $\mathbb{R}$. -/
theorem surjective (α : Diff01) : Function.Surjective α := by
  intro y
  by_cases hy : y ∈ Icc (0 : ℝ) 1
  · rw [← α.image_Icc] at hy; rcases hy with ⟨x, _, hxy⟩; exact ⟨x, hxy⟩
  · exact ⟨y, α.eq_id_outside hy⟩

/-- Every $\alpha \in \mathrm{Diff}([0, 1])$ is bijective on $\mathbb{R}$. -/
theorem bijective (α : Diff01) : Function.Bijective α :=
  ⟨α.injective, α.surjective⟩

/-- An element of `Diff01` packaged as an order isomorphism $\mathbb{R} \simeq_o \mathbb{R}$. -/
@[expose] noncomputable def toOrderIso (α : Diff01) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective α α.strictMono α.surjective

/-- Evaluation of `toOrderIso` agrees with evaluation of $\alpha$. -/
@[simp]
theorem toOrderIso_apply (α : Diff01) (t : ℝ) : α.toOrderIso t = α t := rfl

/-- Applying $\alpha$ to `α.toOrderIso.symm s` recovers $s$. -/
@[simp]
theorem apply_toOrderIso_symm (α : Diff01) (s : ℝ) : α (α.toOrderIso.symm s) = s :=
  α.toOrderIso.apply_symm_apply s

/-- Applying `α.toOrderIso.symm` to $\alpha(t)$ recovers $t$. -/
@[simp]
theorem toOrderIso_symm_apply (α : Diff01) (t : ℝ) : α.toOrderIso.symm (α t) = t :=
  α.toOrderIso.symm_apply_apply t

/-- The inverse of $\alpha \in \mathrm{Diff}([0, 1])$ has derivative
$(\alpha'(\alpha^{-1}(s)))^{-1}$ within $[0, 1]$ at every $s \in [0, 1]$. -/
private theorem hasDerivWithinAt_toOrderIso_symm (α : Diff01) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (⇑α.toOrderIso.symm)
      (α.deriv01 (α.toOrderIso.symm s))⁻¹ (Icc 0 1) s := by
  set g : ℝ → ℝ := ⇑α.toOrderIso.symm
  set t : ℝ := g s
  have ht : t ∈ Icc (0 : ℝ) 1 := by rw [← α.mem_Icc_iff]; simpa [g, t] using hs
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hα : Tendsto (slope α t) (𝓝[Icc 0 1 \ {t}] t) (𝓝 (α.deriv01 t)) :=
    hasDerivWithinAt_iff_tendsto_slope.mp (α.hasDerivWithinAt_deriv01 ht)
  have hα_inv : Tendsto (fun u => (slope α t u)⁻¹) (𝓝[Icc 0 1 \ {t}] t) (𝓝 (α.deriv01 t)⁻¹) :=
    hα.inv₀ (α.deriv01_ne_zero ht)
  have hg_cont : Continuous g := α.toOrderIso.symm.continuous
  have hg_maps : MapsTo g (Icc 0 1 \ {s}) (Icc 0 1 \ {t}) := by
    rintro y ⟨hy, hys⟩
    refine ⟨by rw [← α.mem_Icc_iff]; simpa [g] using hy, fun hgt => hys ?_⟩
    simpa [g, t] using congrArg α hgt
  have hg_tendsto : Tendsto g (𝓝[Icc 0 1 \ {s}] s) (𝓝[Icc 0 1 \ {t}] t) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within g
      (hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall hg_maps)
  refine (hα_inv.comp hg_tendsto).congr fun y => ?_
  dsimp [Function.comp_def]
  rw [slope_def_field, slope_def_field, inv_div, α.apply_toOrderIso_symm,
      α.apply_toOrderIso_symm]

/-- The identity diffeomorphism in `Diff01`. -/
instance : One Diff01 where
  one :=
    { toFun := id
      eq_id_outside' := fun _ _ => rfl
      map_zero' := rfl
      map_one' := rfl
      contDiffOn' := contDiffOn_id
      deriv_pos' := fun t ht => by
        rw [derivWithin_id t (Icc 0 1) (uniqueDiffOn_Icc zero_lt_one t ht)]
        exact zero_lt_one }

/-- Evaluation of the identity diffeomorphism `1 : Diff01`. -/
@[simp]
theorem one_apply (t : ℝ) : (1 : Diff01) t = t := rfl

/-- Coercion of `1 : Diff01` to $\mathbb{R} \to \mathbb{R}$ is `id`. -/
@[simp]
theorem coe_one : ((1 : Diff01) : ℝ → ℝ) = id := rfl

/-- The derivative of `1 : Diff01` on $[0, 1]$ is identically $1$. -/
@[simp]
theorem deriv01_one {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (1 : Diff01).deriv01 t = 1 :=
  derivWithin_id t (Icc 0 1) (uniqueDiffOn_Icc zero_lt_one t ht)

/-- Composition of orientation-preserving $C^1$ diffeomorphisms of $[0, 1]$. -/
noncomputable instance : Mul Diff01 where
  mul α β :=
    { toFun := α ∘ β
      eq_id_outside' := fun t ht => by dsimp; rw [β.eq_id_outside ht, α.eq_id_outside ht]
      map_zero' := by simp
      map_one' := by simp
      contDiffOn' := α.contDiffOn.comp β.contDiffOn β.mapsTo_Icc
      deriv_pos' := fun t ht => by
        have hcomp : HasDerivWithinAt (α ∘ β) (α.deriv01 (β t) * β.deriv01 t) (Icc 0 1) t :=
          HasDerivWithinAt.comp t (α.hasDerivWithinAt_deriv01 (β.mapsTo_Icc ht))
            (β.hasDerivWithinAt_deriv01 ht) β.mapsTo_Icc
        rw [hcomp.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
        exact mul_pos (α.deriv01_pos (β.mapsTo_Icc ht)) (β.deriv01_pos ht) }

/-- Evaluation of the product $\alpha * \beta$ of two diffeomorphisms is composition. -/
@[simp]
theorem mul_apply (α β : Diff01) (t : ℝ) : (α * β) t = α (β t) := rfl

/-- Coercion of the product $\alpha * \beta$ to $\mathbb{R} \to \mathbb{R}$ is
$\alpha \circ \beta$. -/
@[simp]
theorem coe_mul (α β : Diff01) : ((α * β : Diff01) : ℝ → ℝ) = α ∘ β := rfl

/-- Chain rule for `deriv01` on $[0, 1]$. -/
@[simp]
theorem deriv01_mul (α β : Diff01) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (α * β).deriv01 t = α.deriv01 (β t) * β.deriv01 t := by
  have hcomp : HasDerivWithinAt (α ∘ β) (α.deriv01 (β t) * β.deriv01 t) (Icc 0 1) t :=
    HasDerivWithinAt.comp t (α.hasDerivWithinAt_deriv01 (β.mapsTo_Icc ht))
      (β.hasDerivWithinAt_deriv01 ht) β.mapsTo_Icc
  exact hcomp.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)

/-- Inverse of an orientation-preserving $C^1$ diffeomorphism of $[0, 1]$. -/
noncomputable instance : Inv Diff01 where
  inv α :=
    { toFun := ⇑α.toOrderIso.symm
      eq_id_outside' := fun s hs => by
        have hαs : α s = s := α.eq_id_outside hs
        simpa [hαs] using α.toOrderIso_symm_apply s
      map_zero' := by have := α.toOrderIso_symm_apply 0; rwa [α.map_zero] at this
      map_one' := by have := α.toOrderIso_symm_apply 1; rwa [α.map_one] at this
      contDiffOn' := by
        rw [contDiffOn_one_Icc_iff]
        have hmaps : MapsTo (⇑α.toOrderIso.symm) (Icc 0 1) (Icc 0 1) := fun s hs => by
          rw [← α.mem_Icc_iff]; simpa using hs
        refine ⟨fun s hs => (α.hasDerivWithinAt_toOrderIso_symm hs).differentiableWithinAt, ?_⟩
        have hcongr : EqOn (derivWithin (⇑α.toOrderIso.symm) (Icc 0 1))
            (fun s => (α.deriv01 (α.toOrderIso.symm s))⁻¹) (Icc 0 1) :=
          fun s hs => (α.hasDerivWithinAt_toOrderIso_symm hs).derivWithin
            (uniqueDiffOn_Icc zero_lt_one s hs)
        rw [continuousOn_congr hcongr]
        exact (α.continuousOn_deriv01.comp α.toOrderIso.symm.continuous.continuousOn hmaps).inv₀
          fun s hs => α.deriv01_ne_zero (hmaps hs)
      deriv_pos' := fun s hs => by
        rw [(α.hasDerivWithinAt_toOrderIso_symm hs).derivWithin
          (uniqueDiffOn_Icc zero_lt_one s hs)]
        refine inv_pos.mpr (α.deriv01_pos ?_)
        rw [← α.mem_Icc_iff]; simpa using hs }

/-- Left inverse evaluation: $\alpha^{-1}(\alpha(t)) = t$. -/
@[simp]
theorem inv_apply_self (α : Diff01) (t : ℝ) : α⁻¹ (α t) = t :=
  α.toOrderIso_symm_apply t

/-- Right inverse evaluation: $\alpha(\alpha^{-1}(s)) = s$. -/
@[simp]
theorem apply_inv_self (α : Diff01) (s : ℝ) : α (α⁻¹ s) = s :=
  α.apply_toOrderIso_symm s

/-- Formula for the derivative of $\alpha^{-1} \in \mathrm{Diff}([0, 1])$ on $[0, 1]$. -/
@[simp]
theorem deriv01_inv (α : Diff01) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    α⁻¹.deriv01 s = (α.deriv01 (α⁻¹ s))⁻¹ :=
  (α.hasDerivWithinAt_toOrderIso_symm hs).derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)

/-- `Diff01` forms a group under composition. -/
noncomputable instance : Group Diff01 where
  mul_assoc _ _ _ := by ext; rfl
  one_mul _ := by ext; rfl
  mul_one _ := by ext; rfl
  inv_mul_cancel α := by ext t; simp

/-! ### Canonical embedding into `ProbabilityTheory.TimeChange01` -/

/-- Canonical restriction of $\alpha \in \mathrm{Diff}([0, 1])$ to a homeomorphism of
`unitInterval` (`I`). -/
@[expose] noncomputable def toHomeomorphI (α : Diff01) : unitInterval ≃ₜ unitInterval where
  toFun t := ⟨α t.1, α.mapsTo_Icc t.2⟩
  invFun s := ⟨α⁻¹ s.1, α⁻¹.mapsTo_Icc s.2⟩
  left_inv t := Subtype.ext (α.inv_apply_self t.1)
  right_inv s := Subtype.ext (α.apply_inv_self s.1)
  continuous_toFun :=
    (α.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (α⁻¹.continuous.comp continuous_subtype_val).subtype_mk _

/-- Canonical group homomorphism embedding `Diff01` into the canonical Skorokhod time-change
group `ProbabilityTheory.TimeChange01`. -/
@[expose] noncomputable def toTimeChange01 : Diff01 →* ProbabilityTheory.TimeChange01 where
  toFun α :=
    { toHomeomorph := α.toHomeomorphI
      strictMono' := fun a b hab => α.strictMono hab }
  map_one' := by ext t; rfl
  map_mul' _ _ := by ext t; rfl

/-- Evaluation of `α.toTimeChange01` on `unitInterval`. -/
@[simp]
theorem coe_toTimeChange01_apply (α : Diff01) (t : unitInterval) :
    ((α.toTimeChange01 t : unitInterval) : ℝ) = α (t : ℝ) := rfl

/-- The canonical embedding `Diff01.toTimeChange01` is injective. -/
theorem toTimeChange01_injective : Function.Injective toTimeChange01 := by
  intro α β h
  ext t ht
  exact congrArg (fun x : unitInterval => (x : ℝ))
    (congrArg (fun φ : ProbabilityTheory.TimeChange01 => φ ⟨t, ht⟩) h)

/-! ### Concrete inhabitants of $\mathrm{Diff}([0, 1])$ -/

private theorem hasDerivWithinAt_quad (t : ℝ) :
    HasDerivWithinAt (fun s : ℝ => (s + s ^ 2) / 2) ((1 + 2 * t) / 2) (Icc 0 1) t := by
  have h1 : HasDerivWithinAt (fun s : ℝ => s) 1 (Icc 0 1) t := hasDerivWithinAt_id t (Icc 0 1)
  have h2 : HasDerivWithinAt (fun s : ℝ => s ^ 2) (2 * t) (Icc 0 1) t := by
    simpa using (hasDerivWithinAt_pow 2 t (s := Icc 0 1))
  exact (h1.add h2).div_const 2

/-- The quadratic diffeomorphism $\alpha(t) = (t + t^2) / 2$ on $[0, 1]$. -/
noncomputable def quadDiffeo : Diff01 :=
  ofC1On (fun t => (t + t ^ 2) / 2) (by norm_num) (by norm_num)
    (by
      rw [contDiffOn_one_Icc_iff]
      refine ⟨fun t _ => (hasDerivWithinAt_quad t).differentiableWithinAt, ?_⟩
      have hcongr : EqOn (derivWithin (fun s : ℝ => (s + s ^ 2) / 2) (Icc 0 1))
          (fun t => (1 + 2 * t) / 2) (Icc 0 1) :=
        fun t ht => (hasDerivWithinAt_quad t).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
      rw [continuousOn_congr hcongr]
      exact (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).div_const 2)
    (fun t ht => by
      rw [(hasDerivWithinAt_quad t).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
      linarith [ht.1])

/-- Evaluation of `quadDiffeo` on $[0, 1]$. -/
@[simp]
theorem quadDiffeo_apply_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    quadDiffeo t = (t + t ^ 2) / 2 :=
  ofC1On_apply_of_mem _ _ _ _ _ ht

/-- The quadratic diffeomorphism `quadDiffeo` is distinct from the identity diffeomorphism. -/
theorem quadDiffeo_ne_one : quadDiffeo ≠ 1 := by
  intro h
  have hhalf : quadDiffeo (1 / 2) = (1 : Diff01) (1 / 2) := congrArg (fun α : Diff01 => α (1 / 2)) h
  rw [quadDiffeo_apply_of_mem ⟨by norm_num, by norm_num⟩, one_apply] at hhalf
  norm_num at hhalf

private theorem moebius_denom_pos {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < 1 + (r - 1) * t := by
  have : 1 + (r - 1) * t = (1 - t) + r * t := by ring
  rw [this]
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · linarith
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (mul_pos hr ht0)

private theorem hasDerivWithinAt_moebius {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun s : ℝ => r * s / (1 + (r - 1) * s))
      (r / (1 + (r - 1) * t) ^ 2) (Icc 0 1) t := by
  have hnum : HasDerivWithinAt (fun s : ℝ => r * s) r (Icc 0 1) t := by
    simpa using (hasDerivWithinAt_id t (Icc 0 1)).const_mul r
  have hden : HasDerivWithinAt (fun s : ℝ => 1 + (r - 1) * s) (r - 1) (Icc 0 1) t := by
    simpa using ((hasDerivWithinAt_id t (Icc 0 1)).const_mul (r - 1)).const_add 1
  refine (hnum.div hden (ne_of_gt (moebius_denom_pos hr ht))).congr_deriv (by ring)

/-- For $r > 0$, the fractional-linear (Möbius) diffeomorphism
$\alpha_r(t) = \frac{r t}{1 + (r - 1) t}$ on $[0, 1]$. -/
noncomputable def moebiusDiffeo (r : ℝ) (hr : 0 < r) : Diff01 :=
  ofC1On (fun t => r * t / (1 + (r - 1) * t)) (by simp)
    (by rw [mul_one, show 1 + (r - 1) * 1 = r by ring, div_self (ne_of_gt hr)])
    (by
      rw [contDiffOn_one_Icc_iff]
      refine ⟨fun t ht => (hasDerivWithinAt_moebius hr ht).differentiableWithinAt, ?_⟩
      have hcongr : EqOn (derivWithin (fun s : ℝ => r * s / (1 + (r - 1) * s)) (Icc 0 1))
          (fun t => r / (1 + (r - 1) * t) ^ 2) (Icc 0 1) :=
        fun t ht => (hasDerivWithinAt_moebius hr ht).derivWithin
          (uniqueDiffOn_Icc zero_lt_one t ht)
      rw [continuousOn_congr hcongr]
      exact continuousOn_const.div (by fun_prop) fun t ht =>
        pow_ne_zero 2 (ne_of_gt (moebius_denom_pos hr ht)))
    (fun t ht => by
      rw [(hasDerivWithinAt_moebius hr ht).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
      exact div_pos hr (sq_pos_of_pos (moebius_denom_pos hr ht)))

/-- Evaluation of `moebiusDiffeo` on $[0, 1]$. -/
@[simp]
theorem moebiusDiffeo_apply_of_mem (r : ℝ) (hr : 0 < r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    moebiusDiffeo r hr t = r * t / (1 + (r - 1) * t) :=
  ofC1On_apply_of_mem _ _ _ _ _ ht

/-- Evaluation of the Möbius diffeomorphism at $t = 1/2$. -/
theorem moebiusDiffeo_half (r : ℝ) (hr : 0 < r) :
    moebiusDiffeo r hr (1 / 2) = r / (r + 1) := by
  rw [moebiusDiffeo_apply_of_mem r hr ⟨by norm_num, by norm_num⟩,
      show 1 + (r - 1) * (1 / 2) = (r + 1) / 2 by ring,
      show r * (1 / 2) = r / 2 by ring, div_div_div_cancel_right₀ (by norm_num)]

/-- The family of Möbius diffeomorphisms forms a one-parameter subgroup under multiplication:
$\alpha_{r_1} \circ \alpha_{r_2} = \alpha_{r_1 r_2}$. -/
theorem moebiusDiffeo_mul (r₁ r₂ : ℝ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    moebiusDiffeo r₁ hr₁ * moebiusDiffeo r₂ hr₂ =
      moebiusDiffeo (r₁ * r₂) (mul_pos hr₁ hr₂) := by
  ext t ht
  have ht₂ : moebiusDiffeo r₂ hr₂ t ∈ Icc (0 : ℝ) 1 := (moebiusDiffeo r₂ hr₂).mapsTo_Icc ht
  rw [mul_apply, moebiusDiffeo_apply_of_mem r₁ hr₁ ht₂, moebiusDiffeo_apply_of_mem r₂ hr₂ ht,
      moebiusDiffeo_apply_of_mem (r₁ * r₂) (mul_pos hr₁ hr₂) ht]
  have hne₂ : 1 + (r₂ - 1) * t ≠ 0 := ne_of_gt (moebius_denom_pos hr₂ ht)
  have hnum : r₁ * (r₂ * t / (1 + (r₂ - 1) * t)) = (r₁ * r₂ * t) / (1 + (r₂ - 1) * t) := by ring
  have hden : 1 + (r₁ - 1) * (r₂ * t / (1 + (r₂ - 1) * t)) =
      (1 + (r₁ * r₂ - 1) * t) / (1 + (r₂ - 1) * t) := by
    rw [← mul_div_assoc, one_add_div hne₂]; ring
  rw [hnum, hden, div_div_div_cancel_right₀ hne₂]

/-- Inversion of a Möbius diffeomorphism inverts the parameter:
$\alpha_r^{-1} = \alpha_{r^{-1}}$. -/
theorem moebiusDiffeo_inv (r : ℝ) (hr : 0 < r) :
    (moebiusDiffeo r hr)⁻¹ = moebiusDiffeo r⁻¹ (inv_pos.mpr hr) := by
  apply mul_left_cancel (a := moebiusDiffeo r hr)
  rw [mul_inv_cancel, moebiusDiffeo_mul]
  ext t ht
  rw [moebiusDiffeo_apply_of_mem _ _ ht, mul_inv_cancel₀ (ne_of_gt hr),
      one_mul, sub_self, zero_mul, add_zero, div_one, one_apply]

end Diff01

end Papers.arxiv_2603_08807
