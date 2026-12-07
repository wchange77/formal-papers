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

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Papers.arxiv_2603_08807.DiffeoDefs

/-!
# Function Space, Time Series, and Interlacing Definitions

This module defines the paper-specific structures and core APIs for Yuly Billig,
*Time warping with Hellinger elasticity* (`arXiv:2603.08807v1`):
* `BoundedFun01 X` ($B([0, 1], X)$) and its bridge to `unitInterval → X`;
* `RightInvariantDiffeoMetric` (abstracting $\theta, S, H$);
* `FiniteDiscontFun01 X` ($C([0, 1], X)$) and its embedding from `C(unitInterval, X)`;
* `TimeGrid`, `TimeSeries`, `InterlacingPath`, `InterlacingPath.MatchesMap`, and
  `AdmissibleInterlacing`.

Continuous functions $C^0([0, 1], X)$ are represented directly via Mathlib's canonical type
`C(unitInterval, X)` rather than a separate wrapper structure.
-/

public section

namespace Papers.arxiv_2603_08807

open Set Filter Topology

/-! ### Bounded functions $B([0, 1], X)$ -/

/-- The space $B([0, 1], X)$ of bounded functions on $[0, 1]$ with values in a metric space $X$,
canonically extended to $\mathbb{R}$ by clamping outside $[0, 1]$. -/
structure BoundedFun01 (X : Type*) [MetricSpace X] where
  /-- The underlying function $\mathbb{R} \to X$, constant on $(-\infty, 0]$ and $[1, \infty)$. -/
  toFun : ℝ → X
  /-- For $t < 0$, the function takes its value at $0$. -/
  eq_zero_of_lt' : ∀ t < 0, toFun t = toFun 0
  /-- For $t > 1$, the function takes its value at $1$. -/
  eq_one_of_gt' : ∀ t > 1, toFun t = toFun 1
  /-- The image of $[0, 1]$ under the function is metrically bounded. -/
  isBounded' : Bornology.IsBounded (toFun '' Icc (0 : ℝ) 1)

namespace BoundedFun01

variable {X : Type*} [MetricSpace X]

/-- Coercion of an element of `BoundedFun01 X` to a function $\mathbb{R} \to X$. -/
instance : FunLike (BoundedFun01 X) ℝ X where
  coe := BoundedFun01.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- The `toFun` projection coincides with the `FunLike` coercion. -/
@[simp] theorem toFun_eq_coe (f : BoundedFun01 X) : f.toFun = f := rfl

/-- Outside $[0, 1]$ on the left ($t < 0$), $f(t) = f(0)$. -/
theorem eq_zero_of_lt (f : BoundedFun01 X) {t : ℝ} (ht : t < 0) : f t = f 0 :=
  f.eq_zero_of_lt' t ht

/-- Outside $[0, 1]$ on the right ($t > 1$), $f(t) = f(1)$. -/
theorem eq_one_of_gt (f : BoundedFun01 X) {t : ℝ} (ht : 1 < t) : f t = f 1 :=
  f.eq_one_of_gt' t ht

/-- The image of $[0, 1]$ under $f \in B([0, 1], X)$ is bounded. -/
theorem isBounded_image_Icc (f : BoundedFun01 X) :
    Bornology.IsBounded (f '' Icc (0 : ℝ) 1) := f.isBounded'

/-- Two elements of `BoundedFun01 X` are equal if and only if they agree on $[0, 1]$. -/
@[ext]
theorem ext {f g : BoundedFun01 X} (h : ∀ t ∈ Icc (0 : ℝ) 1, f t = g t) : f = g := by
  apply DFunLike.ext; intro t
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_refl 0, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl 1⟩
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · rw [f.eq_zero_of_lt ht0, g.eq_zero_of_lt ht0, h 0 h0]
  · exact h 0 h0
  · rcases le_or_gt t 1 with ht1 | ht1
    · exact h t ⟨le_of_lt ht0, ht1⟩
    · rw [f.eq_one_of_gt ht1, g.eq_one_of_gt ht1, h 1 h1]

/-- Construct an element of `BoundedFun01 X` from any function $f : \mathbb{R} \to X$ whose image on
$[0, 1]$ is bounded, by clamping the input to $[0, 1]$. -/
def ofBoundedOn (f : ℝ → X) (hf : Bornology.IsBounded (f '' Icc (0 : ℝ) 1)) :
    BoundedFun01 X where
  toFun t := f (max 0 (min 1 t))
  eq_zero_of_lt' t ht := by
    simp [min_eq_right (le_trans (le_of_lt ht) zero_le_one), max_eq_left (le_of_lt ht)]
  eq_one_of_gt' t ht := by simp [min_eq_left (le_of_lt ht)]
  isBounded' := by
    have heq : (fun t : ℝ => f (max 0 (min 1 t))) '' Icc (0 : ℝ) 1 = f '' Icc (0 : ℝ) 1 :=
      image_congr fun t ht => by rw [min_eq_right ht.2, max_eq_right ht.1]
    rwa [heq]

/-- Evaluation of `ofBoundedOn` at a point $t \in [0, 1]$. -/
@[simp]
theorem ofBoundedOn_apply_of_mem (f : ℝ → X) (hf : Bornology.IsBounded (f '' Icc (0 : ℝ) 1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ofBoundedOn f hf t = f t := by
  change f (max 0 (min 1 t)) = f t; rw [min_eq_right ht.2, max_eq_right ht.1]

/-- Restriction of a `BoundedFun01 X` to the canonical `unitInterval` type. -/
@[expose] def restrictUnitInterval (f : BoundedFun01 X) : unitInterval → X :=
  fun t => f t.1

/-- Evaluation of `restrictUnitInterval`. -/
@[simp]
theorem restrictUnitInterval_apply (f : BoundedFun01 X) (t : unitInterval) :
    f.restrictUnitInterval t = f t.1 := rfl

/-- Construct a `BoundedFun01 X` from a bounded function `unitInterval → X`. -/
noncomputable def ofBoundedUnitInterval (f : unitInterval → X)
    (hf : Bornology.IsBounded (Set.range f)) :
    BoundedFun01 X :=
  ofBoundedOn (fun t => f (projIcc (0 : ℝ) 1 zero_le_one t))
    (by
      refine hf.subset ?_
      rintro _ ⟨t, _, rfl⟩
      exact ⟨_, rfl⟩)

/-- Evaluation of `ofBoundedUnitInterval` at a point $t \in [0, 1]$. -/
@[simp]
theorem ofBoundedUnitInterval_apply_of_mem (f : unitInterval → X)
    (hf : Bornology.IsBounded (Set.range f)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ofBoundedUnitInterval f hf t = f ⟨t, ht⟩ := by
  rw [ofBoundedUnitInterval, ofBoundedOn_apply_of_mem _ _ ht, projIcc_of_mem zero_le_one ht]

/-- Right-composition $f \circ \gamma$ of a bounded function $f \in B([0, 1], X)$ with an
orientation-preserving diffeomorphism $\gamma \in \mathrm{Diff}([0, 1])$. -/
@[expose] def compDiffeo (f : BoundedFun01 X) (γ : Diff01) : BoundedFun01 X where
  toFun := f ∘ γ
  eq_zero_of_lt' t ht := by
    dsimp; rw [γ.eq_id_outside fun h => not_lt_of_ge h.1 ht, γ.map_zero, f.eq_zero_of_lt ht]
  eq_one_of_gt' t ht := by
    dsimp; rw [γ.eq_id_outside fun h => not_lt_of_ge h.2 ht, γ.map_one, f.eq_one_of_gt ht]
  isBounded' := by rw [image_comp, γ.image_Icc]; exact f.isBounded'

/-- Evaluation of `f.compDiffeo γ`. -/
@[simp]
theorem compDiffeo_apply (f : BoundedFun01 X) (γ : Diff01) (t : ℝ) :
    f.compDiffeo γ t = f (γ t) := rfl

/-- Coercion of `f.compDiffeo γ` to $\mathbb{R} \to X$ is $f \circ \gamma$. -/
@[simp]
theorem coe_compDiffeo (f : BoundedFun01 X) (γ : Diff01) :
    ((f.compDiffeo γ : BoundedFun01 X) : ℝ → X) = f ∘ γ := rfl

/-- Composing $f \in B([0, 1], X)$ with the identity diffeomorphism returns $f$. -/
@[simp]
theorem compDiffeo_one (f : BoundedFun01 X) : f.compDiffeo 1 = f := by ext _ _; rfl

/-- Associativity of right-composition with diffeomorphisms:
$f \circ (\alpha \circ \beta) = (f \circ \alpha) \circ \beta$. -/
theorem compDiffeo_mul (f : BoundedFun01 X) (α β : Diff01) :
    f.compDiffeo (α * β) = (f.compDiffeo α).compDiffeo β := by ext _ _; rfl

/-- For any $f \in B([0, 1], X)$ and $\alpha \in \mathrm{Diff}([0, 1])$, the image of $[0, 1]$ under
$f \circ \alpha$ is bounded. -/
theorem isBounded_image_comp_diffeo (f : BoundedFun01 X) (α : Diff01) :
    Bornology.IsBounded ((f ∘ α) '' Icc (0 : ℝ) 1) :=
  (f.compDiffeo α).isBounded_image_Icc

end BoundedFun01

/-! ### Right-invariant diffeomorphism metrics -/

/-- A right-invariant metric $D$ on the group $\mathrm{Diff}([0, 1])$ of orientation-preserving
$C^1$ diffeomorphisms of $[0, 1]$, abstracting the common properties of the three Hellinger
distances $\theta$, $S$, and $H$ from Section 2. -/
structure RightInvariantDiffeoMetric where
  /-- The distance function $D : \mathrm{Diff}([0, 1]) \to \mathrm{Diff}([0, 1]) \to \mathbb{R}$. -/
  dist : Diff01 → Diff01 → ℝ
  /-- The distance is non-negative. -/
  nonneg' : ∀ α β, 0 ≤ dist α β
  /-- The distance of a diffeomorphism to itself vanishes. -/
  self' : ∀ α, dist α α = 0
  /-- Separation: two diffeomorphisms at distance zero are equal. -/
  eq_of_dist_eq_zero' : ∀ α β, dist α β = 0 → α = β
  /-- Symmetry: $D(\alpha, \beta) = D(\beta, \alpha)$. -/
  comm' : ∀ α β, dist α β = dist β α
  /-- Triangle inequality: $D(\alpha, \gamma) \le D(\alpha, \beta) + D(\beta, \gamma)$. -/
  triangle' : ∀ α β γ, dist α γ ≤ dist α β + dist β γ
  /-- Right-invariance under reparametrizations:
  $D(\alpha \circ \gamma, \beta \circ \gamma) = D(\alpha, \beta)$. -/
  comp_right' : ∀ α β γ, dist (α * γ) (β * γ) = dist α β

namespace RightInvariantDiffeoMetric

/-- Coercion of a `RightInvariantDiffeoMetric` to its distance function
$\mathrm{Diff}([0, 1]) \to \mathrm{Diff}([0, 1]) \to \mathbb{R}$. -/
instance : CoeFun RightInvariantDiffeoMetric (fun _ => Diff01 → Diff01 → ℝ) where
  coe := RightInvariantDiffeoMetric.dist

/-- The distance $D(\alpha, \beta)$ is non-negative. -/
theorem nonneg (D : RightInvariantDiffeoMetric) (α β : Diff01) : 0 ≤ D α β := D.nonneg' α β

/-- The distance $D(\alpha, \alpha)$ vanishes. -/
@[simp] theorem self (D : RightInvariantDiffeoMetric) (α : Diff01) : D α α = 0 := D.self' α

/-- $D(\alpha, \beta) = 0$ if and only if $\alpha = \beta$. -/
theorem eq_zero_iff (D : RightInvariantDiffeoMetric) (α β : Diff01) : D α β = 0 ↔ α = β :=
  ⟨D.eq_of_dist_eq_zero' α β, fun h => h ▸ D.self α⟩

/-- Symmetry of $D$: $D(\alpha, \beta) = D(\beta, \alpha)$. -/
theorem comm (D : RightInvariantDiffeoMetric) (α β : Diff01) : D α β = D β α := D.comm' α β

/-- Triangle inequality for $D$: $D(\alpha, \gamma) \le D(\alpha, \beta) + D(\beta, \gamma)$. -/
theorem triangle (D : RightInvariantDiffeoMetric) (α β γ : Diff01) :
    D α γ ≤ D α β + D β γ := D.triangle' α β γ

/-- Right-invariance of $D$: $D(\alpha \circ \gamma, \beta \circ \gamma) = D(\alpha, \beta)$. -/
theorem comp_right (D : RightInvariantDiffeoMetric) (α β γ : Diff01) :
    D (α * γ) (β * γ) = D α β := D.comp_right' α β γ

/-- Reduction of $D(\alpha, \beta)$ to comparison with the identity:
$D(\alpha, \beta) = D(\alpha \circ \beta^{-1}, \mathrm{id})$. -/
theorem eq_mul_inv_one (D : RightInvariantDiffeoMetric) (α β : Diff01) :
    D α β = D (α * β⁻¹) 1 := by
  rw [← D.comp_right (α * β⁻¹) 1 β, inv_mul_cancel_right, one_mul]

/-- Symmetry of $D(\alpha, \mathrm{id})$ under inversion:
$D(\alpha, \mathrm{id}) = D(\alpha^{-1}, \mathrm{id})$. -/
theorem one_eq_inv_one (D : RightInvariantDiffeoMetric) (α : Diff01) : D α 1 = D α⁻¹ 1 := by
  rw [← D.comp_right α 1 α⁻¹, mul_inv_cancel, one_mul, D.comm]

end RightInvariantDiffeoMetric

/-! ### Class $C([0, 1], X)$ of bounded functions with finitely many discontinuities -/

/-- The class $C([0, 1], X)$ of bounded functions on $[0, 1]$ with values in a metric space $X$
and at most finitely many discontinuities on $[0, 1]$, extended constantly by their endpoint
values outside $[0, 1]$. -/
structure FiniteDiscontFun01 (X : Type*) [MetricSpace X] where
  /-- The underlying function $\mathbb{R} \to X$, extended constantly outside $[0, 1]$. -/
  toFun : ℝ → X
  /-- For $t < 0$, the function equals its value at $0$. -/
  eq_zero_of_lt' : ∀ t < 0, toFun t = toFun 0
  /-- For $t > 1$, the function equals its value at $1$. -/
  eq_one_of_gt' : ∀ t > 1, toFun t = toFun 1
  /-- The image of $[0, 1]$ under the function is bounded in $X$. -/
  isBounded' : Bornology.IsBounded (toFun '' Icc (0 : ℝ) 1)
  /-- The set of points in $[0, 1]$ where the function is not continuous within $[0, 1]$ is
  finite. -/
  finite_discontinuities' :
    {t ∈ Icc (0 : ℝ) 1 | ¬ ContinuousWithinAt toFun (Icc 0 1) t}.Finite

namespace FiniteDiscontFun01

variable {X : Type*} [MetricSpace X]

/-- Coercion of an element of `FiniteDiscontFun01 X` to a function $\mathbb{R} \to X$. -/
instance : FunLike (FiniteDiscontFun01 X) ℝ X where
  coe := FiniteDiscontFun01.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- The `toFun` projection coincides with the `FunLike` coercion. -/
@[simp]
theorem toFun_eq_coe (f : FiniteDiscontFun01 X) : f.toFun = f := rfl

/-- For $t < 0$, $f(t) = f(0)$. -/
theorem eq_zero_of_lt (f : FiniteDiscontFun01 X) {t : ℝ} (ht : t < 0) : f t = f 0 :=
  f.eq_zero_of_lt' t ht

/-- For $t > 1$, $f(t) = f(1)$. -/
theorem eq_one_of_gt (f : FiniteDiscontFun01 X) {t : ℝ} (ht : 1 < t) : f t = f 1 :=
  f.eq_one_of_gt' t ht

/-- The image of $[0, 1]$ under $f \in C([0, 1], X)$ is bounded. -/
theorem isBounded (f : FiniteDiscontFun01 X) :
    Bornology.IsBounded (f '' Icc (0 : ℝ) 1) :=
  f.isBounded'

/-- The set of points in $[0, 1]$ where $f \in C([0, 1], X)$ is not continuous within $[0, 1]$ is
finite. -/
theorem finite_discontinuities (f : FiniteDiscontFun01 X) :
    {t ∈ Icc (0 : ℝ) 1 | ¬ ContinuousWithinAt f (Icc 0 1) t}.Finite :=
  f.finite_discontinuities'

/-- Two elements of `FiniteDiscontFun01 X` are equal if and only if they agree on $[0, 1]$. -/
@[ext]
theorem ext {f g : FiniteDiscontFun01 X} (h : ∀ t ∈ Icc (0 : ℝ) 1, f t = g t) : f = g := by
  apply DFunLike.ext
  intro t
  by_cases ht0 : t < 0
  · rw [f.eq_zero_of_lt ht0, g.eq_zero_of_lt ht0]
    exact h 0 ⟨le_refl 0, zero_le_one⟩
  · push Not at ht0
    by_cases ht1 : t ≤ 1
    · exact h t ⟨ht0, ht1⟩
    · push Not at ht1
      rw [f.eq_one_of_gt ht1, g.eq_one_of_gt ht1]
      exact h 1 ⟨zero_le_one, le_refl 1⟩

private theorem max_min_of_lt {t : ℝ} (ht : t < 0) : max (0 : ℝ) (min 1 t) = 0 := by
  rw [min_eq_right (le_trans (le_of_lt ht) zero_le_one), max_eq_left (le_of_lt ht)]

private theorem max_min_of_gt {t : ℝ} (ht : 1 < t) : max (0 : ℝ) (min 1 t) = 1 := by
  rw [min_eq_left (le_of_lt ht), max_eq_right zero_le_one]

private theorem max_min_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : max (0 : ℝ) (min 1 t) = t := by
  rw [min_eq_right ht.2, max_eq_right ht.1]

/-- Construct an element of `FiniteDiscontFun01 X` from any function $f : \mathbb{R} \to X$ that is
bounded on $[0, 1]$ and has at most finitely many discontinuities within $[0, 1]$, by extending
$f$ constantly outside $[0, 1]$. -/
noncomputable def ofFunOn (f : ℝ → X) (hb : Bornology.IsBounded (f '' Icc (0 : ℝ) 1))
    (hd : {t ∈ Icc (0 : ℝ) 1 | ¬ ContinuousWithinAt f (Icc 0 1) t}.Finite) :
    FiniteDiscontFun01 X where
  toFun t := f (max 0 (min 1 t))
  eq_zero_of_lt' t ht := by
    rw [max_min_of_lt ht, max_min_of_mem ⟨le_refl 0, zero_le_one⟩]
  eq_one_of_gt' t ht := by
    rw [max_min_of_gt ht, max_min_of_mem ⟨zero_le_one, le_refl 1⟩]
  isBounded' := by
    have heq : (fun t => f (max 0 (min 1 t))) '' Icc (0 : ℝ) 1 = f '' Icc (0 : ℝ) 1 :=
      image_congr fun t ht => congrArg f (max_min_of_mem ht)
    rwa [heq]
  finite_discontinuities' := by
    refine hd.subset fun t ht => ⟨ht.1, fun hc => ht.2 ?_⟩
    exact hc.congr (fun s hs => congrArg f (max_min_of_mem hs))
      (congrArg f (max_min_of_mem ht.1))

/-- Evaluation of `ofFunOn` on $[0, 1]$. -/
@[simp]
theorem ofFunOn_apply_of_mem (f : ℝ → X) (hb : Bornology.IsBounded (f '' Icc (0 : ℝ) 1))
    (hd : {t ∈ Icc (0 : ℝ) 1 | ¬ ContinuousWithinAt f (Icc 0 1) t}.Finite)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ofFunOn f hb hd t = f t :=
  congrArg f (max_min_of_mem ht)

/-- Construct an element of `FiniteDiscontFun01 X` from a function $f : \mathbb{R} \to X$ that is
continuous on $[0, 1]$. -/
noncomputable def ofContinuousOn (f : ℝ → X) (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    FiniteDiscontFun01 X :=
  ofFunOn f (isCompact_Icc.image_of_continuousOn hf).isBounded
    (finite_empty.subset fun t ht => ht.2 (hf t ht.1))

/-- Evaluation of `ofContinuousOn` on $[0, 1]$. -/
@[simp]
theorem ofContinuousOn_apply_of_mem (f : ℝ → X) (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ofContinuousOn f hf t = f t :=
  ofFunOn_apply_of_mem f _ _ ht

/-- Embed a canonical continuous map `f : C(unitInterval, X)` into `FiniteDiscontFun01 X`. -/
noncomputable def ofContinuousMap (f : C(unitInterval, X)) : FiniteDiscontFun01 X :=
  ofContinuousOn (fun t => f (projIcc (0 : ℝ) 1 zero_le_one t))
    (f.continuous.comp continuous_projIcc).continuousOn

/-- Evaluation of `ofContinuousMap` on $[0, 1]$. -/
@[simp]
theorem ofContinuousMap_apply_of_mem (f : C(unitInterval, X)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ofContinuousMap f t = f ⟨t, ht⟩ := by
  rw [ofContinuousMap, ofContinuousOn_apply_of_mem _ _ ht, projIcc_of_mem zero_le_one ht]

/-- The constant function on $[0, 1]$ with value $x \in X$ as an element of
`FiniteDiscontFun01 X`. -/
noncomputable def const (x : X) : FiniteDiscontFun01 X :=
  ofContinuousOn (fun _ => x) continuousOn_const

/-- Evaluation of the constant function `const x`. -/
@[simp]
theorem const_apply (x : X) (t : ℝ) : const x t = x := by
  change (fun _ : ℝ => x) (max 0 (min 1 t)) = x
  rfl

/-- Right-composition $f \circ \gamma$ of $f \in C([0, 1], X)$ with
$\gamma \in \mathrm{Diff}([0, 1])$. -/
@[expose] noncomputable def compDiffeo (f : FiniteDiscontFun01 X) (γ : Diff01) :
    FiniteDiscontFun01 X where
  toFun := f ∘ γ
  eq_zero_of_lt' t ht := by
    dsimp; rw [γ.eq_id_outside fun h => not_lt_of_ge h.1 ht, γ.map_zero, f.eq_zero_of_lt ht]
  eq_one_of_gt' t ht := by
    dsimp; rw [γ.eq_id_outside fun h => not_lt_of_ge h.2 ht, γ.map_one, f.eq_one_of_gt ht]
  isBounded' := by rw [image_comp, γ.image_Icc]; exact f.isBounded
  finite_discontinuities' := by
    refine (f.finite_discontinuities.preimage γ.injective.injOn).subset fun t ht => ?_
    refine ⟨γ.mapsTo_Icc ht.1, fun hc => ht.2 ?_⟩
    exact hc.comp (γ.continuousOn t ht.1) γ.mapsTo_Icc

/-- Evaluation of `FiniteDiscontFun01.compDiffeo`. -/
@[simp]
theorem compDiffeo_apply (f : FiniteDiscontFun01 X) (γ : Diff01) (t : ℝ) :
    f.compDiffeo γ t = f (γ t) := rfl

end FiniteDiscontFun01

/-! ### Time Grids, Time Series, and Interlacing Paths -/

/-- A strictly increasing partition $0 = s_0 < s_1 < \dots < s_n = 1$ of the unit interval
$[0, 1]$ into $n$ subintervals. -/
structure TimeGrid (n : ℕ) where
  /-- Grid points $s_0, s_1, \dots, s_n \in [0, 1]$. -/
  pts : Fin (n + 1) → ℝ
  /-- The initial grid point is $s_0 = 0$. -/
  pts_zero : pts 0 = 0
  /-- The terminal grid point is $s_n = 1$. -/
  pts_last : pts (Fin.last n) = 1
  /-- The grid points are strictly increasing: $s_i < s_j$ for $i < j$. -/
  strictMono : StrictMono pts

/-- Every `TimeGrid n` has at least one subinterval ($0 < n$), since $s_0 = 0 < 1 = s_n$. -/
theorem TimeGrid.pos {n : ℕ} (G : TimeGrid n) : 0 < n := by
  by_contra h
  have hn : n = 0 := Nat.eq_zero_of_not_pos h
  subst hn
  have h01 : (0 : ℝ) = 1 := G.pts_zero.symm.trans G.pts_last
  norm_num at h01

/-- Natural-number indexed grid point $s_i$, clamped to $1$ for $i \ge n + 1$. -/
@[expose] def TimeGrid.pt {n : ℕ} (G : TimeGrid n) (i : ℕ) : ℝ :=
  if h : i < n + 1 then G.pts ⟨i, h⟩ else 1

/-- Subinterval length $\Delta s_i = s_{i+1} - s_i$ of a time grid. -/
@[expose] def TimeGrid.step {n : ℕ} (G : TimeGrid n) (i : ℕ) : ℝ :=
  G.pt (i + 1) - G.pt i

@[simp]
theorem TimeGrid.pt_coe {n : ℕ} (G : TimeGrid n) (i : Fin (n + 1)) : G.pt i.val = G.pts i := by
  simp [TimeGrid.pt, i.isLt]

@[simp]
theorem TimeGrid.pt_zero {n : ℕ} (G : TimeGrid n) : G.pt 0 = 0 := by
  simpa [TimeGrid.pt] using G.pts_zero

@[simp]
theorem TimeGrid.pt_last {n : ℕ} (G : TimeGrid n) : G.pt n = 1 := by
  simp only [TimeGrid.pt, Nat.lt_succ_self n, ↓reduceDIte]; exact G.pts_last

theorem TimeGrid.pt_eq_one_of_ge {n : ℕ} (G : TimeGrid n) {i : ℕ} (hi : n ≤ i) :
    G.pt i = 1 := by
  rcases eq_or_lt_of_le hi with rfl | hgt
  · exact G.pt_last
  · have hnot : ¬ i < n + 1 := by omega
    simp [TimeGrid.pt, hnot]

theorem TimeGrid.pt_strictMonoOn {n : ℕ} (G : TimeGrid n) {i j : ℕ}
    (hij : i < j) (hjn : j ≤ n) : G.pt i < G.pt j := by
  have hi : i < n + 1 := by omega
  have hj : j < n + 1 := by omega
  simp only [TimeGrid.pt, hi, hj, ↓reduceDIte]; exact G.strictMono hij

theorem TimeGrid.pt_mono {n : ℕ} (G : TimeGrid n) {i j : ℕ} (hij : i ≤ j) :
    G.pt i ≤ G.pt j := by
  by_cases hjn : j ≤ n
  · rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (G.pt_strictMonoOn hlt hjn).le
  · rw [G.pt_eq_one_of_ge (i := j) (by omega)]
    by_cases hin : i ≤ n
    · rcases eq_or_lt_of_le hin with rfl | hlt
      · rw [G.pt_last]
      · exact (G.pt_strictMonoOn hlt le_rfl).le.trans_eq G.pt_last
    · rw [G.pt_eq_one_of_ge (by omega)]

theorem TimeGrid.pt_mem_Icc {n : ℕ} (G : TimeGrid n) (i : ℕ) :
    G.pt i ∈ Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · simpa [G.pt_zero] using G.pt_mono (Nat.zero_le i)
  · rw [← G.pt_eq_one_of_ge le_rfl]
    rcases le_or_gt i n with hin | hin
    · exact G.pt_mono hin
    · rw [G.pt_eq_one_of_ge hin.le, G.pt_last]

theorem TimeGrid.step_def {n : ℕ} (G : TimeGrid n) (i : ℕ) :
    G.step i = G.pt (i + 1) - G.pt i := rfl

theorem TimeGrid.step_coe {n : ℕ} (G : TimeGrid n) (i : Fin n) :
    G.step i.val = G.pts i.succ - G.pts i.castSucc := by
  have hi1 : i.val + 1 < n + 1 := Nat.succ_lt_succ i.isLt
  have hi0 : i.val < n + 1 := Nat.lt_succ_of_lt i.isLt
  have h0 : G.pt i.val = G.pts i.castSucc := by simp [TimeGrid.pt, hi0]; rfl
  have h1 : G.pt (i.val + 1) = G.pts i.succ := by simp [TimeGrid.pt, hi1, Fin.succ]
  rw [TimeGrid.step_def, h1, h0]

theorem TimeGrid.step_pos {n : ℕ} (G : TimeGrid n) {i : ℕ} (hi : i < n) : 0 < G.step i := by
  rw [TimeGrid.step, sub_pos]; exact G.pt_strictMonoOn (Nat.lt_succ_self i) hi

theorem TimeGrid.step_nonneg {n : ℕ} (G : TimeGrid n) (i : ℕ) : 0 ≤ G.step i := by
  rw [TimeGrid.step, sub_nonneg]; exact G.pt_mono (Nat.le_succ i)

theorem TimeGrid.sum_step_range {n : ℕ} (G : TimeGrid n) (i k : ℕ) :
    ∑ l ∈ Finset.range k, G.step (i + l) = G.pt (i + k) - G.pt i := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, TimeGrid.step]; ring_nf

/-- A time series $\{(f_i, s_i) \mid 0 \le i < n\}$ with values in $X$ over a strictly increasing
time grid $0 = s_0 < s_1 < \dots < s_n = 1$. -/
structure TimeSeries (X : Type*) (n : ℕ) where
  /-- Strictly increasing partition $0 = s_0 < s_1 < \dots < s_n = 1$ of $[0, 1]$. -/
  grid : TimeGrid n
  /-- Value $f_i \in X$ assigned to the $i$-th subinterval $[s_i, s_{i+1})$. -/
  val : Fin n → X

/-- Natural-number indexed value $f_i \in X$ of a time series (falling back to $f_0$ for
$i \ge n$). -/
@[expose] def TimeSeries.valAt {X : Type*} {n : ℕ} (ts : TimeSeries X n) (i : ℕ) : X :=
  if h : i < n then ts.val ⟨i, h⟩ else ts.val ⟨0, ts.grid.pos⟩

@[simp]
theorem TimeSeries.valAt_coe {X : Type*} {n : ℕ} (ts : TimeSeries X n) (i : Fin n) :
    ts.valAt i.val = ts.val i := by simp [TimeSeries.valAt, i.isLt]

theorem TimeSeries.valAt_of_lt {X : Type*} {n : ℕ} (ts : TimeSeries X n) {i : ℕ} (hi : i < n) :
    ts.valAt i = ts.val ⟨i, hi⟩ := by simp [TimeSeries.valAt, hi]

/-- Piecewise constant function $f : \mathbb{R} \to X$ associated to a time series, taking the
value $f_i$ on each half-open subinterval $[s_i, s_{i+1})$ for $0 \le i < n$. -/
noncomputable def TimeSeries.eval {X : Type*} {n : ℕ} (ts : TimeSeries X n) (t : ℝ) : X := by
  classical
  exact if h : ∃ i : Fin n, t ∈ Set.Ico (ts.grid.pts i.castSucc) (ts.grid.pts i.succ)
    then ts.val h.choose else ts.val ⟨0, ts.grid.pos⟩

private lemma timeGrid_Ico_unique {n : ℕ} (G : TimeGrid n) {i j : Fin n} {t : ℝ}
    (hi : t ∈ Set.Ico (G.pts i.castSucc) (G.pts i.succ))
    (hj : t ∈ Set.Ico (G.pts j.castSucc) (G.pts j.succ)) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : i.succ ≤ j.castSucc := hlt
    linarith [hi.2, hj.1, G.strictMono.monotone hle]
  · have hle : j.succ ≤ i.castSucc := hgt
    linarith [hj.2, hi.1, G.strictMono.monotone hle]

/-- Evaluating the piecewise constant function of a time series on $[s_i, s_{i+1})$ returns
$f_i$. -/
theorem TimeSeries.eval_of_mem_Ico {X : Type*} {n : ℕ} (ts : TimeSeries X n) (i : Fin n) {t : ℝ}
    (ht : t ∈ Set.Ico (ts.grid.pts i.castSucc) (ts.grid.pts i.succ)) :
    ts.eval t = ts.val i := by
  classical
  have hex : ∃ j : Fin n, t ∈ Set.Ico (ts.grid.pts j.castSucc) (ts.grid.pts j.succ) := ⟨i, ht⟩
  simp only [TimeSeries.eval, hex, ↓reduceDIte]
  exact congrArg ts.val (timeGrid_Ico_unique ts.grid hex.choose_spec ht)

/-- Evaluating the piecewise constant function of a time series on the open subinterval
$(s_i, s_{i+1})$ returns $f_i$. -/
theorem TimeSeries.eval_of_mem_Ioo {X : Type*} {n : ℕ} (ts : TimeSeries X n) (i : Fin n) {t : ℝ}
    (ht : t ∈ Set.Ioo (ts.grid.pts i.castSucc) (ts.grid.pts i.succ)) :
    ts.eval t = ts.val i :=
  ts.eval_of_mem_Ico i (Set.Ioo_subset_Ico_self ht)

/-- Natural-number indexed form of `TimeSeries.eval_of_mem_Ico`. -/
theorem TimeSeries.eval_of_mem_Ico_pt {X : Type*} {n : ℕ} (ts : TimeSeries X n) {i : ℕ}
    (hi : i < n) {t : ℝ} (ht : t ∈ Set.Ico (ts.grid.pt i) (ts.grid.pt (i + 1))) :
    ts.eval t = ts.valAt i := by
  let iFin : Fin n := ⟨i, hi⟩
  have h0 : ts.grid.pt i = ts.grid.pts iFin.castSucc := by
    simp [TimeGrid.pt, Nat.lt_succ_of_lt hi, iFin]
  have h1 : ts.grid.pt (i + 1) = ts.grid.pts iFin.succ := by
    simp [TimeGrid.pt, Nat.succ_lt_succ hi, iFin, Fin.succ]
  rw [h0, h1] at ht
  rw [ts.eval_of_mem_Ico iFin ht, ts.valAt_of_lt hi]

/-- Natural-number indexed form of `TimeSeries.eval_of_mem_Ioo`. -/
theorem TimeSeries.eval_of_mem_Ioo_pt {X : Type*} {n : ℕ} (ts : TimeSeries X n) {i : ℕ}
    (hi : i < n) {t : ℝ} (ht : t ∈ Set.Ioo (ts.grid.pt i) (ts.grid.pt (i + 1))) :
    ts.eval t = ts.valAt i :=
  ts.eval_of_mem_Ico_pt hi (Set.Ioo_subset_Ico_self ht)

/-- Embedding a piecewise constant time series into `FiniteDiscontFun01 X` ($C([0, 1], X)$),
showing it is bounded on $[0, 1]$ with discontinuities confined to the finite grid point set. -/
noncomputable def TimeSeries.toFiniteDiscontFun01 {X : Type*} [MetricSpace X] {n : ℕ}
    (ts : TimeSeries X n) : FiniteDiscontFun01 X :=
  FiniteDiscontFun01.ofFunOn ts.eval
    (by
      have hfin : (Set.range ts.val).Finite := Set.finite_range _
      refine hfin.isBounded.subset ?_
      rintro _ ⟨t, _, rfl⟩
      classical
      change (if h : ∃ i : Fin n, t ∈ Set.Ico (ts.grid.pts i.castSucc) (ts.grid.pts i.succ)
          then ts.val h.choose else ts.val ⟨0, ts.grid.pos⟩) ∈ Set.range ts.val
      split_ifs with h
      · exact ⟨h.choose, rfl⟩
      · exact ⟨⟨0, ts.grid.pos⟩, rfl⟩)
    (by
      have hfin : (Set.range ts.grid.pts).Finite := Set.finite_range _
      refine hfin.subset ?_
      intro t ht
      by_contra hnot
      apply ht.2
      have hne : ∀ k : Fin (n + 1), t ≠ ts.grid.pts k := fun k hk => hnot ⟨k, hk.symm⟩
      rcases lt_or_eq_of_le ht.1.1 with ht0 | rfl
      · rcases lt_or_eq_of_le ht.1.2 with ht1 | rfl
        · obtain ⟨i, hi⟩ :
              ∃ i : Fin n, t ∈ Set.Ioo (ts.grid.pts i.castSucc) (ts.grid.pts i.succ) := by
            have hlt1 : ts.grid.pts 0 < t := by simpa [ts.grid.pts_zero] using ht0
            have hgt0 : t < ts.grid.pts (Fin.last n) := by simpa [ts.grid.pts_last] using ht1
            let S : Finset (Fin (n + 1)) := Finset.univ.filter fun k => ts.grid.pts k < t
            have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hlt1⟩⟩
            let k₀ := S.max' hS
            have hk₀ : ts.grid.pts k₀ < t := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
            have hk₀_lt : k₀ < Fin.last n := by
              by_contra hge
              have : k₀ = Fin.last n := le_antisymm k₀.le_last (not_lt.mp hge)
              rw [this] at hk₀; linarith
            have hk₀_val : k₀.val < n := hk₀_lt
            let iFin : Fin n := ⟨k₀.val, hk₀_val⟩
            have hi_cast : iFin.castSucc = k₀ := Fin.ext rfl
            have hsucc_not : ¬ ts.grid.pts iFin.succ < t := by
              intro hmem
              have hle := Finset.le_max' S iFin.succ
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
              have hlt : k₀ < iFin.succ := by
                change k₀.val < k₀.val + 1; omega
              exact not_le_of_gt hlt hle
            have hsucc_gt : t < ts.grid.pts iFin.succ :=
              lt_of_le_of_ne (not_lt.mp hsucc_not) (hne iFin.succ)
            exact ⟨iFin, hi_cast ▸ hk₀, hsucc_gt⟩
          have hev : (fun _ : ℝ => ts.val i) =ᶠ[𝓝 t] ts.eval := by
            filter_upwards [Ioo_mem_nhds hi.1 hi.2] with s hs
            exact (ts.eval_of_mem_Ioo i hs).symm
          exact ((continuousAt_const : ContinuousAt (fun _ : ℝ => ts.val i) t).congr
            hev).continuousWithinAt
        · exact False.elim (hnot ⟨Fin.last n, ts.grid.pts_last⟩)
      · exact False.elim (hnot ⟨0, ts.grid.pts_zero⟩))

@[simp]
theorem TimeSeries.toFiniteDiscontFun01_apply_of_mem {X : Type*} [MetricSpace X] {n : ℕ}
    (ts : TimeSeries X n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ts.toFiniteDiscontFun01 t = ts.eval t :=
  FiniteDiscontFun01.ofFunOn_apply_of_mem _ _ _ ht

/-- An admissible interlacing block path from $(0, 0)$ to $(i, j)$ in the Elastic Time Warping
dynamic program, where each step either advances the $f$-index by $k \ge 1$ and the $g$-index
by $1$, or advances the $f$-index by $1$ and the $g$-index by $p \ge 1$. -/
inductive InterlacingPath : ℕ → ℕ → Type
  | nil : InterlacingPath 0 0
  | stepA {i₀ j₀ k i j : ℕ} (hk : 1 ≤ k) (hi : i₀ + k = i) (hj : j₀ + 1 = j)
      (prev : InterlacingPath i₀ j₀) : InterlacingPath i j
  | stepB {i₀ j₀ p i j : ℕ} (hp : 1 ≤ p) (hi : i₀ + 1 = i) (hj : j₀ + p = j)
      (prev : InterlacingPath i₀ j₀) : InterlacingPath i j

/-- Helper structural check that either $i = j = 0$ or both indices are at least $1$. -/
theorem InterlacingPath.zero_or_pos {i j : ℕ} (P : InterlacingPath i j) :
    (i = 0 ∧ j = 0) ∨ (1 ≤ i ∧ 1 ≤ j) := by
  cases P with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | stepA hk hi hj _ => exact Or.inr ⟨by omega, by omega⟩
  | stepB hp hi hj _ => exact Or.inr ⟨by omega, by omega⟩

/-- Endpoint-alignment condition stating that a parametrization $\alpha : \mathbb{R} \to \mathbb{R}$
realizes an admissible interlacing path `P : InterlacingPath i j` via $\alpha(t_{j'}) = s_{i'}$
at every intermediate node $(i', j')$ visited by `P`. -/
@[expose] def InterlacingPath.MatchesMap {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (α : ℝ → ℝ) :
    {i j : ℕ} → InterlacingPath i j → Prop
  | _, _, .nil => α 0 = 0
  | i, j, .stepA _ _ _ prev => prev.MatchesMap tsF tsG α ∧ α (tsG.grid.pt j) = tsF.grid.pt i
  | i, j, .stepB _ _ _ prev => prev.MatchesMap tsF tsG α ∧ α (tsG.grid.pt j) = tsF.grid.pt i

/-- Node alignment implies $\alpha(t_j) = s_i$ at the terminal state $(i, j)$. -/
theorem InterlacingPath.MatchesMap.apply_pt {X : Type*} {n m : ℕ}
    {tsF : TimeSeries X n} {tsG : TimeSeries X m} {α : ℝ → ℝ}
    {i j : ℕ} {P : InterlacingPath i j} (hP : P.MatchesMap tsF tsG α) :
    α (tsG.grid.pt j) = tsF.grid.pt i := by
  cases P with
  | nil => simpa [InterlacingPath.MatchesMap, tsG.grid.pt_zero, tsF.grid.pt_zero] using hP
  | stepA _ _ _ _ => exact hP.2
  | stepB _ _ _ _ => exact hP.2

/-- The Elastic Time Warping interlacing restriction on $\alpha \in \mathrm{Diff}([0, 1])$:
whenever $\alpha(t_j) = s_i$ with $i < n$ and $j < m$, either $\alpha(t_{j+1}) = s_{i+k}$ for some
$k \ge 1$ ($i + k \le n$) or $\alpha(t_{j+p}) = s_{i+1}$ for some $p \ge 1$ ($j + p \le m$). -/
def AdmissibleInterlacing {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (α : Diff01) : Prop :=
  ∀ i j : ℕ, i < n → j < m → α (tsG.grid.pt j) = tsF.grid.pt i →
    (∃ k : ℕ, 1 ≤ k ∧ i + k ≤ n ∧ α (tsG.grid.pt (j + 1)) = tsF.grid.pt (i + k)) ∨
      (∃ p : ℕ, 1 ≤ p ∧ j + p ≤ m ∧ α (tsG.grid.pt (j + p)) = tsF.grid.pt (i + 1))

/-- Unfolding lemma for `AdmissibleInterlacing`. -/
theorem AdmissibleInterlacing_def {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (α : Diff01) :
    AdmissibleInterlacing tsF tsG α ↔
      ∀ i j : ℕ, i < n → j < m → α (tsG.grid.pt j) = tsF.grid.pt i →
        (∃ k : ℕ, 1 ≤ k ∧ i + k ≤ n ∧ α (tsG.grid.pt (j + 1)) = tsF.grid.pt (i + k)) ∨
          (∃ p : ℕ, 1 ≤ p ∧ j + p ≤ m ∧ α (tsG.grid.pt (j + p)) = tsF.grid.pt (i + 1)) :=
  Iff.rfl

end Papers.arxiv_2603_08807
