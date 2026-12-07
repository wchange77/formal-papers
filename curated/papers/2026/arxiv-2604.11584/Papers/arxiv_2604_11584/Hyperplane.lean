module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Meng, Andrés Gómez, Rahul Mazumder,
   "Computation of Least Trimmed Squares: A Branch-and-Bound framework with Hyperplane
   Arrangement Enhancements", arXiv:2604.11584 (v1), https://arxiv.org/abs/2604.11584. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.HyperplaneArrangement.Regions
public import PaperLib.Geometry.HyperplaneArrangement.Zuev
public import Papers.arxiv_2604_11584.Formulations

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases

/-!
# Central Cover--Schläfli Bounds and Threshold Hyperplane Arrangements

This module formalizes the combinatorial hyperplane-arrangement results used in penalized Least
Trimmed Squares (LTS) regression under standard Lean axioms, building directly on
`HyperplaneArrangement.FaceOfDim` and `HyperplaneArrangement.card_faceOfDim_top_le`.

## Main declarations

* `Papers.arxiv_2604_11584.centralArr`, `Papers.arxiv_2604_11584.centralArrOfMatrix`,
  `Papers.arxiv_2604_11584.IsCentralGeneralPosition`: central real hyperplane arrangements and
  linear general position of normal functionals.
* `Papers.arxiv_2604_11584.cover_schlafli_le`, `Papers.arxiv_2604_11584.cover_schlafli_eq`,
  `Papers.arxiv_2604_11584.prop_hyperplane_paper_bound_le`: Cover--Schläfli bound
  $2\sum_{k=0}^{p-1}\binom{n-1}{k}$ for $n \ge 1$ central hyperplanes in dimension $p \ge 1$,
  attainment under linear general position, and comparison with the paper's bound
  $2\sum_{k=0}^{p-1}\binom{n}{k}$.
* `Papers.arxiv_2604_11584.erratum_prop_hyperplane_counterexample`: explicit 3-line central
  arrangement in $\mathbb{R}^2$ in general position having $6 < 8$ regions, refuting attainment of
  $2\sum_{k=0}^{p-1}\binom{n}{k}$.
* `Papers.arxiv_2604_11584.thresholdArr`,
  `Papers.arxiv_2604_11584.card_faceOfDim_thresholdArr_le`,
  `Papers.arxiv_2604_11584.IsThresholdPatternFeasible`,
  `Papers.arxiv_2604_11584.IsThresholdGeneralPosition`,
  `Papers.arxiv_2604_11584.card_generalPosition_thresholdPatterns_le`: the $2n$-hyperplane
  threshold arrangement $\{\langle x_i, \beta\rangle = y_i \pm \sqrt{2\mu}\}_{i=1}^n$, Buck region
  bound $\le \sum_{k=0}^p \binom{2n}{k} \le (2n+1)^p$, and injection from feasible threshold sign
  patterns $(z^-, z^+)$ into regions under affine general position.

## Source correspondence

Read against `Sections/Mathemetical_Formulation.tex` (lines
73–91, 243–245):
* `Mathemetical_Formulation.tex`, Proposition 2 (`prop:hyperplane`, lines 73–77):
  `centralArr`, `cover_schlafli_le`, `cover_schlafli_eq`, `prop_hyperplane_paper_bound_le`,
  `erratum_prop_hyperplane_counterexample`.
* `Mathemetical_Formulation.tex`, lines 81–91 and 243–245: `thresholdArr`,
  `card_faceOfDim_thresholdArr_le`, `IsThresholdPatternFeasible`, `IsStrictThresholdWitness`,
  `IsThresholdGeneralPosition`, `card_generalPosition_thresholdPatterns_le`.

## Formalization Notes

* In `Sections/Mathemetical_Formulation.tex` lines 73–77 (`prop:hyperplane`), Proposition 2 states
  that $n$ central hyperplanes in $\mathbb{R}^p$ produce at most $2\sum_{i=0}^{p-1}\binom{n}{i}$
  regions and that this bound is attained in general position. The exact Cover--Schläfli count in
  general position for $n \ge 1, p \ge 1$ is $2\sum_{i=0}^{p-1}\binom{n-1}{i}$
  (`cover_schlafli_eq`), which is strictly smaller than $2\sum_{i=0}^{p-1}\binom{n}{i}$ for all
  $n \ge 2, p \ge 2$ (witnessed for $n = 3, p = 2$ by `erratum_prop_hyperplane_counterexample`,
  where $6 < 8$).
-/

public section
noncomputable section

open HyperplaneArrangement
open scoped BigOperators Finset InnerProductSpace

namespace Papers.arxiv_2604_11584

/-! ### Central hyperplane arrangements and the Cover--Schläfli theorem -/

/-- A central real hyperplane arrangement determined by linear functionals `f : ι → (V →ₗ[ℝ] ℝ)`.
-/
def centralArr {ι V : Type*} [AddCommGroup V] [Module ℝ V] (f : ι → (V →ₗ[ℝ] ℝ)) :
    ι → (V →ₗ[ℝ] ℝ) × ℝ := fun i ↦ (f i, 0)

theorem centralArr_def {ι V : Type*} [AddCommGroup V] [Module ℝ V] (f : ι → (V →ₗ[ℝ] ℝ)) :
    centralArr f = fun i ↦ (f i, 0) := by rfl

@[simp, grind =]
theorem eval_centralArr {ι V : Type*} [AddCommGroup V] [Module ℝ V] (f : ι → (V →ₗ[ℝ] ℝ))
    (i : ι) (x : V) : eval (centralArr f i) x = f i x := by simp [centralArr]

/-- Central arrangement of the rows of `X : Matrix (Fin n) (Fin p) ℝ` in
`EuclideanSpace ℝ (Fin p)`. -/
def centralArrOfMatrix {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    Fin n → (EuclideanSpace ℝ (Fin p) →ₗ[ℝ] ℝ) × ℝ :=
  centralArr fun i ↦ (innerSL ℝ (rowVec X i)).toLinearMap

theorem centralArrOfMatrix_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    centralArrOfMatrix X = centralArr fun i ↦ (innerSL ℝ (rowVec X i)).toLinearMap := by rfl

@[simp, grind =]
theorem eval_centralArrOfMatrix {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (i : Fin n)
    (β : EuclideanSpace ℝ (Fin p)) :
    eval (centralArrOfMatrix X i) β = ⟪rowVec X i, β⟫_ℝ := by
  simp [centralArrOfMatrix]

/-- Linear general position for central hyperplanes `f : ι → (V →ₗ[ℝ] ℝ)`: every subset of size at
most `Module.finrank ℝ V` is linearly independent in `V →ₗ[ℝ] ℝ`. -/
@[expose]
def IsCentralGeneralPosition {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : ι → (V →ₗ[ℝ] ℝ)) : Prop :=
  ∀ (k : ℕ) (g : Fin k → ι), k ≤ Module.finrank ℝ V → Function.Injective g →
    LinearIndependent ℝ (f ∘ g)

theorem isCentralGeneralPosition_def {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : ι → (V →ₗ[ℝ] ℝ)) :
    IsCentralGeneralPosition f ↔
      ∀ (k : ℕ) (g : Fin k → ι), k ≤ Module.finrank ℝ V → Function.Injective g →
        LinearIndependent ℝ (f ∘ g) := Iff.rfl

theorem IsCentralGeneralPosition.ne_zero {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    {f : ι → (V →ₗ[ℝ] ℝ)} (hf : IsCentralGeneralPosition f)
    (hd : 1 ≤ Module.finrank ℝ V) (i : ι) : f i ≠ 0 := by
  have hli := hf 1 (fun _ ↦ i) hd (fun _ _ _ ↦ Subsingleton.elim _ _)
  exact hli.ne_zero 0

theorem IsCentralGeneralPosition.comp {ι ι' V : Type*} [AddCommGroup V] [Module ℝ V]
    {f : ι → (V →ₗ[ℝ] ℝ)} (hf : IsCentralGeneralPosition f)
    {e : ι' → ι} (he : Function.Injective e) : IsCentralGeneralPosition (f ∘ e) := by
  intro k g hk hg
  exact hf k (e ∘ g) hk (he.comp hg)

private lemma sign_add_eq_of_abs_lt {a b : ℝ} (ha : a ≠ 0) (hab : |b| < |a|) :
    SignType.sign (a + b) = SignType.sign a := by
  rcases lt_or_gt_of_ne ha with h | h
  · rw [abs_of_neg h] at hab; rw [sign_neg h, sign_neg (by linarith [(abs_lt.mp hab).2])]
  · rw [abs_of_pos h] at hab; rw [sign_pos h, sign_pos (by linarith [(abs_lt.mp hab).1])]

private lemma finrank_ker_eq_pred {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {f : V →ₗ[ℝ] ℝ} (hf : f ≠ 0) :
    Module.finrank ℝ (LinearMap.ker f) + 1 = Module.finrank ℝ V := by
  obtain ⟨u, hu⟩ : ∃ u : V, f u ≠ 0 := by by_contra! hall; exact hf (LinearMap.ext hall)
  have htop : LinearMap.range f = ⊤ :=
    Submodule.eq_top_iff'.mpr fun r ↦ ⟨(r / f u) • u, by simp [hu]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [htop, finrank_top, Module.finrank_self] at hrn; omega

private lemma finrank_inf_ker_eq_pred {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (S : Submodule ℝ V) {f : V →ₗ[ℝ] ℝ} {v : V}
    (hvS : v ∈ S) (hfv : f v ≠ 0) :
    Module.finrank ℝ (S ⊓ LinearMap.ker f : Submodule ℝ V) + 1 = Module.finrank ℝ S := by
  let g : S →ₗ[ℝ] ℝ := f.comp S.subtype
  have hker := finrank_ker_eq_pred (f := g) fun h ↦
    hfv (by simpa [g] using LinearMap.congr_fun h ⟨v, hvS⟩)
  have heq : (LinearMap.ker g).map S.subtype = S ⊓ LinearMap.ker f := by
    ext x; simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype,
      Submodule.mem_inf, g, LinearMap.comp_apply]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ ⟨y.2, hy⟩, fun ⟨hxS, hfx⟩ ↦ ⟨⟨x, hxS⟩, hfx, rfl⟩⟩
  have hfin := LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective S.subtype (Submodule.injective_subtype S) (LinearMap.ker g)).symm
  rw [heq] at hfin; omega

private lemma vectorSpan_inter_sign_ne_zero {ι V : Type*} [Finite ι] [AddCommGroup V] [Module ℝ V]
    (A : Option ι → (V →ₗ[ℝ] ℝ) × ℝ) {G : Face (A ∘ Option.some)} {x : V}
    (hxG : x ∈ G.1) (hx : eval (A none) x ≠ 0) :
    vectorSpan ℝ (faceAt A x).1 = vectorSpan ℝ G.1 := by
  have hsub : (faceAt A x).1 ⊆ G.1 := by
    rw [← coarsenFace_eq_iff_subset A Option.some, coarsenFace_faceAt]; exact faceAt_eq_of_mem hxG
  refine le_antisymm (vectorSpan_mono ℝ hsub) fun v hv ↦ ?_
  obtain ⟨ε, hε, hmem⟩ := exists_pos_add_smul_mem_face G hxG hv
  let t : ℝ := min (ε / 2) (|eval (A none) x| / (2 * (|(A none).1 v| + 1)))
  have habs_pos : 0 < |eval (A none) x| := abs_pos.mpr hx
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  have hxtG : x + t • v ∈ G.1 :=
    hmem t (by rw [abs_of_pos ht_pos]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
  have htv_lt : |t * (A none).1 v| < |eval (A none) x| := by
    have hbd : t * (2 * (|(A none).1 v| + 1)) ≤ |eval (A none) x| :=
      (le_div_iff₀ (by positivity : 0 < 2 * (|(A none).1 v| + 1))).mp (min_le_right _ _)
    rw [abs_mul, abs_of_pos ht_pos]; nlinarith
  have hxtF : x + t • v ∈ (faceAt A x).1 := by
    rw [coe_faceAt, mem_faceOfPoint_iff]; funext o; cases o with
    | none =>
      rw [signVector_apply, signVector_apply, eval_add_smul]; exact sign_add_eq_of_abs_lt hx htv_lt
    | some i =>
      exact congrFun ((signOfFace_eq_signVector hxtG).symm.trans (signOfFace_eq_signVector hxG)) i
  have htv : t • v ∈ vectorSpan ℝ (faceAt A x).1 := by
    simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hxtF (self_mem_faceOfPoint A x)
  have hsm := (vectorSpan ℝ (faceAt A x).1).smul_mem t⁻¹ htv
  rwa [smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul] at hsm

private lemma vectorSpan_inter_sign_zero {ι V : Type*} [Finite ι] [AddCommGroup V] [Module ℝ V]
    (A : Option ι → (V →ₗ[ℝ] ℝ) × ℝ) {G : Face (A ∘ Option.some)} {x : V}
    (hxG : x ∈ G.1) (hx : eval (A none) x = 0) :
    vectorSpan ℝ (faceAt A x).1 = vectorSpan ℝ G.1 ⊓ LinearMap.ker (A none).1 := by
  have hsub : (faceAt A x).1 ⊆ G.1 := by
    rw [← coarsenFace_eq_iff_subset A Option.some, coarsenFace_faceAt]; exact faceAt_eq_of_mem hxG
  refine le_antisymm (le_inf (vectorSpan_mono ℝ hsub) fun v hv ↦
    map_eq_zero_of_mem_vectorSpan_faceOfSign A (signVector A x)
      (by simp [signVector_apply, hx]) hv) fun v hv ↦ ?_
  rcases Submodule.mem_inf.mp hv with ⟨hvG, hfv⟩
  obtain ⟨ε, hε, hmem⟩ := exists_pos_add_smul_mem_face G hxG hvG
  have hxtG : x + (ε / 2) • v ∈ G.1 := hmem (ε / 2) (by rw [abs_of_pos (half_pos hε)]; linarith)
  have hxtF : x + (ε / 2) • v ∈ (faceAt A x).1 := by
    rw [coe_faceAt, mem_faceOfPoint_iff]; funext o; cases o with
    | none =>
      rw [signVector_apply, signVector_apply, eval_add_smul, hx, LinearMap.mem_ker.mp hfv]; simp
    | some i =>
      exact congrFun ((signOfFace_eq_signVector hxtG).symm.trans (signOfFace_eq_signVector hxG)) i
  have htv : (ε / 2) • v ∈ vectorSpan ℝ (faceAt A x).1 := by
    simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hxtF (self_mem_faceOfPoint A x)
  have hsm := (vectorSpan ℝ (faceAt A x).1).smul_mem (ε / 2)⁻¹ htv
  rwa [smul_smul, inv_mul_cancel₀ (half_pos hε).ne', one_smul] at hsm

private lemma sign_const_of_not_split {V : Type*} [AddCommGroup V] [Module ℝ V]
    {h : (V →ₗ[ℝ] ℝ) × ℝ} {S : Set V} (hconv : Convex ℝ S)
    (hns : ¬ ((∃ x ∈ S, eval h x = 0) ∧ (∃ y ∈ S, eval h y ≠ 0)))
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    SignType.sign (eval h y) = SignType.sign (eval h x) := by
  by_cases h0 : ∃ z ∈ S, eval h z = 0
  · have hall : ∀ w ∈ S, eval h w = 0 := fun w hw ↦ by
      by_contra hne; exact hns ⟨h0, ⟨w, hw, hne⟩⟩
    rw [hall y hy, hall x hx]
  · push Not at h0
    have hcontra : ∀ u v, u ∈ S → v ∈ S → eval h u < 0 → 0 < eval h v → False :=
      fun u v hu hv hult hvgt ↦ by
        let d := eval h v - eval h u; have hd : 0 < d := by linarith
        have hab : eval h v / d + -eval h u / d = 1 := by
          dsimp only [d]; rw [← add_div, sub_eq_add_neg]; exact div_self hd.ne'
        refine h0 ((eval h v / d) • u + (-eval h u / d) • v) (hconv hu hv
          (div_nonneg hvgt.le hd.le) (div_nonneg (by linarith) hd.le) hab) ?_
        rw [eval_convex_combo h hab, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
        dsimp only [d]; rw [mul_comm (eval h v), neg_mul, sub_eq_add_neg, add_neg_cancel, zero_div]
    rcases lt_or_gt_of_ne (h0 y hy) with hylt | hygt <;>
      rcases lt_or_gt_of_ne (h0 x hx) with hxlt | hxgt
    · rw [sign_neg hylt, sign_neg hxlt]
    · exact (hcontra y x hy hx hylt hxgt).elim
    · exact (hcontra x y hx hy hxlt hygt).elim
    · rw [sign_pos hygt, sign_pos hxgt]

private def restrictKerFun {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : Option ι → (V →ₗ[ℝ] ℝ)) : ι → (LinearMap.ker (f none) →ₗ[ℝ] ℝ) :=
  fun i ↦ (f (some i)).comp (LinearMap.ker (f none)).subtype

private noncomputable def centralRestrictToKerInj {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : Option ι → (V →ₗ[ℝ] ℝ)) :
    {F : Face (centralArr f) // ∀ x ∈ F.1, f none x = 0} ↪
      Face (centralArr (restrictKerFun f)) where
  toFun F :=
    let x := F.1.2.1.choose
    have hx : f none x = 0 := F.2 x F.1.2.1.choose_spec
    faceAt (centralArr (restrictKerFun f)) ⟨x, hx⟩
  inj' F₁ F₂ hEq := by
    have h1 := congrArg (signOfFace (centralArr (restrictKerFun f))) hEq
    simp only [signOfFace_faceAt] at h1
    apply Subtype.ext; apply Face.ext
    rw [← faceOfSign_signOfFace (centralArr f) F₁.1,
      ← faceOfSign_signOfFace (centralArr f) F₂.1]
    congr 1; funext o; cases o with
    | none =>
      rw [signOfFace_eq_signVector F₁.1.2.1.choose_spec,
        signOfFace_eq_signVector F₂.1.2.1.choose_spec, signVector_apply, signVector_apply,
        eval_centralArr, eval_centralArr, F₁.2 _ F₁.1.2.1.choose_spec,
        F₂.2 _ F₂.1.2.1.choose_spec]
    | some i =>
      rw [signOfFace_eq_signVector F₁.1.2.1.choose_spec,
        signOfFace_eq_signVector F₂.1.2.1.choose_spec]
      simpa [restrictKerFun] using congrFun h1 i

private lemma faceDim_centralRestrictToKerInj {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : Option ι → (V →ₗ[ℝ] ℝ))
    (F : {F : Face (centralArr f) // ∀ x ∈ F.1, f none x = 0}) :
    faceDim (centralRestrictToKerInj f F).1 = faceDim F.1.1 := by
  let x := F.1.2.1.choose
  have hx : f none x = 0 := F.2 x F.1.2.1.choose_spec
  let H := centralRestrictToKerInj f F
  have himg : (LinearMap.ker (f none)).subtype '' H.1 = F.1.1 := by
    ext y; constructor
    · rintro ⟨⟨y', hy'⟩, hy'H, rfl⟩
      have hsg : signVector (centralArr (restrictKerFun f)) ⟨y', hy'⟩ =
          signVector (centralArr (restrictKerFun f)) ⟨x, hx⟩ :=
        (mem_faceOfPoint_iff (centralArr (restrictKerFun f)) ⟨x, hx⟩ ⟨y', hy'⟩).mp hy'H
      rw [← faceAt_eq_of_mem F.1.2.1.choose_spec, coe_faceAt, mem_faceOfPoint_iff]
      have hfx : f none F.1.2.1.choose = 0 := F.2 _ F.1.2.1.choose_spec
      funext o; cases o with
      | none => simp [signVector_apply, eval_centralArr, LinearMap.mem_ker.mp hy', hfx]
      | some i => simpa [restrictKerFun] using congrFun hsg i
    · intro hyF
      have hy0 : f none y = 0 := F.2 y hyF
      refine ⟨⟨y, hy0⟩, ?_, rfl⟩
      change (⟨y, hy0⟩ : LinearMap.ker (f none)) ∈
        (faceAt (centralArr (restrictKerFun f)) ⟨x, hx⟩).1
      rw [coe_faceAt, mem_faceOfPoint_iff]
      have hsg := (mem_faceOfPoint_iff (centralArr f) x y).mp
        ((faceAt_eq_of_mem F.1.2.1.choose_spec).symm ▸ hyF : y ∈ (faceAt (centralArr f) x).1)
      funext i; simpa [restrictKerFun] using congrFun hsg (some i)
  have hmap : Submodule.map (LinearMap.ker (f none)).subtype (vectorSpan ℝ H.1) =
      vectorSpan ℝ F.1.1 := by
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap, vectorSpan_def, Submodule.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      change a.1 - b.1 ∈ vectorSpan ℝ F.1.1
      have haF : a.1 ∈ F.1.1 := himg ▸ ⟨a, ha, rfl⟩
      have hbF : b.1 ∈ F.1.1 := himg ▸ ⟨b, hb, rfl⟩
      simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ haF hbF
    · rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨y₁, hy₁, y₂, hy₂, rfl⟩
      have hy₁' : y₁ ∈ (LinearMap.ker (f none)).subtype '' H.1 := himg.symm ▸ hy₁
      have hy₂' : y₂ ∈ (LinearMap.ker (f none)).subtype '' H.1 := himg.symm ▸ hy₂
      obtain ⟨a, ha, rfl⟩ := hy₁'; obtain ⟨b, hb, rfl⟩ := hy₂'
      exact ⟨a -ᵥ b, vsub_mem_vectorSpan ℝ ha hb, by simp [vsub_eq_sub]⟩
  have hfin := LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective (LinearMap.ker (f none)).subtype
      (Submodule.injective_subtype _) (vectorSpan ℝ H.1))
  rw [faceDim_def, faceDim_def]
  change Module.finrank ℝ (vectorSpan ℝ H.1) = Module.finrank ℝ (vectorSpan ℝ F.1.1)
  rw [hfin, hmap]

private lemma isCentralGeneralPosition_restrictKerFun {n : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {f : Option (Fin n) → (V →ₗ[ℝ] ℝ)} (hf : IsCentralGeneralPosition f)
    (hd : 1 ≤ Module.finrank ℝ V) :
    IsCentralGeneralPosition (restrictKerFun f) := by
  have hf0 : f none ≠ 0 := hf.ne_zero hd none
  obtain ⟨u, hu⟩ : ∃ u : V, f none u ≠ 0 := by by_contra! hall; exact hf0 (LinearMap.ext hall)
  let v₀ : V := (f none u)⁻¹ • u
  have hv₀ : f none v₀ = 1 := by simp [v₀, hu]
  have hker_dim := finrank_ker_eq_pred hf0
  intro k g hk hg
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  let L : V →ₗ[ℝ] ℝ := ∑ j', c j' • f (some (g j'))
  have hL_ker : ∀ w ∈ LinearMap.ker (f none), L w = 0 := fun w hw ↦ by
    have h0 := LinearMap.congr_fun hc ⟨w, hw⟩
    simpa [L, restrictKerFun] using h0
  have hL_eq : L = (L v₀) • f none := by
    ext x
    have hx_ker : x - (f none x) • v₀ ∈ LinearMap.ker (f none) := by
      simp [LinearMap.mem_ker, map_sub, map_smul, hv₀]
    have hx0 := hL_ker _ hx_ker
    simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hx0
    simpa [LinearMap.smul_apply, smul_eq_mul, mul_comm (L v₀)] using hx0
  let g' : Fin (k + 1) → Option (Fin n) := Fin.cases none (fun j' ↦ some (g j'))
  have hg' : Function.Injective g' := fun a b hab ↦ by
    cases a using Fin.cases with
    | zero => cases b using Fin.cases with
      | zero => rfl
      | succ j' => simp [g'] at hab
    | succ i' => cases b using Fin.cases with
      | zero => simp [g'] at hab
      | succ j' =>
        have h' : g i' = g j' := Option.some.inj (by simpa [g'] using hab)
        rw [hg h']
  let c' : Fin (k + 1) → ℝ := Fin.cases (-L v₀) c
  have hc'_sum : ∑ j' : Fin (k + 1), c' j' • f (g' j') = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [c', g', Fin.cases_zero, Fin.cases_succ]
    ext x
    have hx := LinearMap.congr_fun hL_eq x
    simp only [L, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      LinearMap.zero_apply, smul_eq_mul] at hx ⊢
    linarith
  have hli' := hf (k + 1) g' (by omega) hg'
  rw [Fintype.linearIndependent_iff] at hli'
  have hj := hli' c' hc'_sum (Fin.succ j)
  simpa [c'] using hj

private lemma central_card_fin_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (f : Fin 1 → (V →ₗ[ℝ] ℝ)) :
    Fintype.card (FaceOfDim (centralArr f) (Module.finrank ℝ V)) ≤ 2 := by
  classical
  by_cases h0 : f 0 = 0
  · have hsub : Subsingleton (FaceOfDim (centralArr f) (Module.finrank ℝ V)) := ⟨fun F₁ F₂ ↦ by
      apply FaceOfDim.ext; apply Face.ext
      have h1 := faceOfSign_signOfFace (centralArr f) F₁.1
      have h2 := faceOfSign_signOfFace (centralArr f) F₂.1
      have hs : ∀ F : FaceOfDim (centralArr f) (Module.finrank ℝ V),
          signOfFace (centralArr f) F.1 = fun _ ↦ 0 := fun F ↦ by
        ext i; rw [Fin.eq_zero i]; obtain ⟨x, hx⟩ := F.1.2.1
        rw [signOfFace_eq_signVector hx, signVector_apply, eval_centralArr, h0]; simp
      rw [← h1, ← h2, hs F₁, hs F₂]⟩
    exact (Fintype.card_le_one_iff_subsingleton.mpr hsub).trans (by norm_num)
  · have hinj : Function.Injective (fun F : FaceOfDim (centralArr f) (Module.finrank ℝ V) ↦
        signOfFace (centralArr f) F.1 0) := fun F₁ F₂ h ↦ by
      apply FaceOfDim.ext; apply signOfFace_injective (centralArr f)
      ext i; fin_cases i; exact h
    have himg : ∀ F : FaceOfDim (centralArr f) (Module.finrank ℝ V),
        signOfFace (centralArr f) F.1 0 = SignType.pos ∨
          signOfFace (centralArr f) F.1 0 = SignType.neg := fun F ↦ by
      cases hsg : signOfFace (centralArr f) F.1 0 with
      | pos => exact .inl rfl
      | neg => exact .inr rfl
      | zero =>
        exfalso
        have hvspan : vectorSpan ℝ F.1.1 = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by rw [← faceDim_def, F.2])
        apply h0; ext v
        have hv : v ∈ vectorSpan ℝ (faceOfSign (centralArr f) (signOfFace (centralArr f) F.1)) := by
          rw [faceOfSign_signOfFace, hvspan]; trivial
        exact map_eq_zero_of_mem_vectorSpan_faceOfSign (centralArr f) _ hsg hv
    let ψ : FaceOfDim (centralArr f) (Module.finrank ℝ V) → Bool :=
      fun F ↦ decide (signOfFace (centralArr f) F.1 0 = SignType.pos)
    have hψ : Function.Injective ψ := fun F₁ F₂ h ↦ by
      apply hinj
      rcases himg F₁ with h1 | h1 <;> rcases himg F₂ with h2 | h2
      · change signOfFace (centralArr f) F₁.1 0 = signOfFace (centralArr f) F₂.1 0; rw [h1, h2]
      · simp [ψ, h1, h2] at h
      · simp [ψ, h1, h2] at h
      · change signOfFace (centralArr f) F₁.1 0 = signOfFace (centralArr f) F₂.1 0; rw [h1, h2]
    exact (Fintype.card_le_of_injective ψ hψ).trans (by simp)

private lemma central_card_fin_one_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {f : Fin 1 → (V →ₗ[ℝ] ℝ)} (hf : f 0 ≠ 0) :
    Fintype.card (FaceOfDim (centralArr f) (Module.finrank ℝ V)) = 2 := by
  classical
  refine le_antisymm (central_card_fin_one f) ?_
  obtain ⟨u, hu⟩ : ∃ u : V, f 0 u ≠ 0 := by by_contra! hall; exact hf (LinearMap.ext hall)
  let up : V := if 0 < f 0 u then u else -u
  have hup : 0 < f 0 up := by
    dsimp only [up]; split_ifs with h
    · exact h
    · rw [map_neg]; exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) hu)
  let um : V := -up
  have hum : f 0 um < 0 := by simp [um, hup]
  let Fp : FaceOfDim (centralArr f) (Module.finrank ℝ V) :=
    ⟨faceAt (centralArr f) up, faceDim_faceAt_of_mem_complement (centralArr f) fun i ↦ by
      fin_cases i; simpa using hup.ne'⟩
  let Fm : FaceOfDim (centralArr f) (Module.finrank ℝ V) :=
    ⟨faceAt (centralArr f) um, faceDim_faceAt_of_mem_complement (centralArr f) fun i ↦ by
      fin_cases i; simpa using hum.ne⟩
  have hne : Fp ≠ Fm := fun h ↦ by
    have hsg := congrFun (congrArg (signOfFace (centralArr f)) (congrArg Subtype.val h)) 0
    simp only [Fp, Fm, signOfFace_faceAt, signVector_apply, eval_centralArr,
      sign_pos hup, sign_neg hum] at hsg
    exact absurd hsg (by decide)
  have h2 : ({Fp, Fm} : Finset (FaceOfDim (centralArr f) (Module.finrank ℝ V))).card ≤
      Fintype.card (FaceOfDim (centralArr f) (Module.finrank ℝ V)) :=
    Finset.card_le_univ _
  rwa [Finset.card_pair hne] at h2

private lemma central_card_dim_one {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (hd : Module.finrank ℝ V = 1) (f : Fin (n + 1) → (V →ₗ[ℝ] ℝ)) :
    Fintype.card (FaceOfDim (centralArr f) 1) ≤ 2 := by
  classical
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : V, v₀ ≠ 0 := by
    by_contra! hall
    have hsub : Subsingleton V := ⟨fun a b ↦ by rw [hall a, hall b]⟩
    have := Module.finrank_zero_of_subsingleton (R := ℝ) (M := V)
    omega
  have hspan : Submodule.span ℝ {v₀} = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq; rw [finrank_span_singleton hv₀, hd]
  have hV_rep : ∀ x : V, ∃ t : ℝ, x = t • v₀ := fun x ↦ by
    have hx : x ∈ Submodule.span ℝ {v₀} := by rw [hspan]; trivial
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hx; exact ⟨t, rfl⟩
  by_cases hall0 : ∀ i, f i = 0
  · have hsub : Subsingleton (FaceOfDim (centralArr f) 1) := ⟨fun F₁ F₂ ↦ by
      apply FaceOfDim.ext; apply Face.ext
      have h1 := faceOfSign_signOfFace (centralArr f) F₁.1
      have h2 := faceOfSign_signOfFace (centralArr f) F₂.1
      have hs : ∀ F : FaceOfDim (centralArr f) 1, signOfFace (centralArr f) F.1 = fun _ ↦ 0 := by
        intro F; ext i; obtain ⟨x, hx⟩ := F.1.2.1
        rw [signOfFace_eq_signVector hx, signVector_apply, eval_centralArr, hall0 i]; simp
      rw [← h1, ← h2, hs F₁, hs F₂]⟩
    exact (Fintype.card_le_one_iff_subsingleton.mpr hsub).trans (by norm_num)
  · push Not at hall0; obtain ⟨i₀, hi₀⟩ := hall0
    have hnone_imp : ∀ F : FaceOfDim (centralArr f) 1, (hV_rep F.1.2.1.choose).choose ≠ 0 := by
      intro F ht0
      have hx0 : F.1.2.1.choose = 0 := by rw [(hV_rep F.1.2.1.choose).choose_spec, ht0, zero_smul]
      have hsg : signOfFace (centralArr f) F.1 i₀ = 0 := by
        rw [signOfFace_def, signVector_apply, eval_centralArr, hx0, map_zero]; simp
      have hvspan : vectorSpan ℝ F.1.1 = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [← faceDim_def, F.2, hd])
      apply hi₀; ext v
      have hv : v ∈ vectorSpan ℝ (faceOfSign (centralArr f) (signOfFace (centralArr f) F.1)) := by
        rw [faceOfSign_signOfFace, hvspan]; trivial
      exact map_eq_zero_of_mem_vectorSpan_faceOfSign (centralArr f) _ hsg hv
    let χ : FaceOfDim (centralArr f) 1 → Bool :=
      fun F ↦ decide (0 < (hV_rep F.1.2.1.choose).choose)
    have hχ : Function.Injective χ := fun F₁ F₂ h ↦ by
      apply FaceOfDim.ext
      have hx₁ := (hV_rep F₁.1.2.1.choose).choose_spec
      have hx₂ := (hV_rep F₂.1.2.1.choose).choose_spec
      have ht₁ : (hV_rep F₁.1.2.1.choose).choose ≠ 0 := hnone_imp F₁
      have ht₂ : (hV_rep F₂.1.2.1.choose).choose ≠ 0 := hnone_imp F₂
      rw [← faceAt_eq_of_mem F₁.1.2.1.choose_spec, ← faceAt_eq_of_mem F₂.1.2.1.choose_spec,
        faceAt_eq_iff]
      rcases lt_or_gt_of_ne ht₁ with h1 | h1 <;> rcases lt_or_gt_of_ne ht₂ with h2 | h2
      · funext i
        have hfa : f i F₁.1.2.1.choose = (hV_rep F₁.1.2.1.choose).choose * f i v₀ := by
          conv_lhs => rw [hx₁]
          rw [map_smul, smul_eq_mul]
        have hfb : f i F₂.1.2.1.choose = (hV_rep F₂.1.2.1.choose).choose * f i v₀ := by
          conv_lhs => rw [hx₂]
          rw [map_smul, smul_eq_mul]
        simp only [signVector_apply, eval_centralArr]
        rw [hfa, hfb, sign_mul, sign_mul, sign_neg h1, sign_neg h2]
      · simp [χ, not_lt.mpr h1.le, h2] at h
      · simp [χ, h1, not_lt.mpr h2.le] at h
      · funext i
        have hfa : f i F₁.1.2.1.choose = (hV_rep F₁.1.2.1.choose).choose * f i v₀ := by
          conv_lhs => rw [hx₁]
          rw [map_smul, smul_eq_mul]
        have hfb : f i F₂.1.2.1.choose = (hV_rep F₂.1.2.1.choose).choose * f i v₀ := by
          conv_lhs => rw [hx₂]
          rw [map_smul, smul_eq_mul]
        simp only [signVector_apply, eval_centralArr]
        rw [hfa, hfb, sign_mul, sign_mul, sign_pos h1, sign_pos h2]
    exact (Fintype.card_le_of_injective χ hχ).trans (by simp)

private lemma central_card_dim_one_eq {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (hd : Module.finrank ℝ V = 1) {f : Fin (n + 1) → (V →ₗ[ℝ] ℝ)}
    (hf : ∀ i, f i ≠ 0) :
    Fintype.card (FaceOfDim (centralArr f) 1) = 2 := by
  classical
  refine le_antisymm (central_card_dim_one hd f) ?_
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : V, v₀ ≠ 0 := by
    by_contra! hall
    have hsub : Subsingleton V := ⟨fun a b ↦ by rw [hall a, hall b]⟩
    have := Module.finrank_zero_of_subsingleton (R := ℝ) (M := V)
    omega
  have hspan : Submodule.span ℝ {v₀} = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq; rw [finrank_span_singleton hv₀, hd]
  have hV_rep : ∀ x : V, ∃ t : ℝ, x = t • v₀ := fun x ↦ by
    have hx : x ∈ Submodule.span ℝ {v₀} := by rw [hspan]; trivial
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hx; exact ⟨t, rfl⟩
  have hfv₀ : ∀ i, f i v₀ ≠ 0 := fun i h ↦ hf i (LinearMap.ext fun x ↦ by
    obtain ⟨t, rfl⟩ := hV_rep x; simp [h])
  let Fp : FaceOfDim (centralArr f) 1 :=
    ⟨faceAt (centralArr f) v₀,
      (faceDim_faceAt_of_mem_complement (centralArr f) fun i ↦ by
        simpa using hfv₀ i).trans hd⟩
  let Fm : FaceOfDim (centralArr f) 1 :=
    ⟨faceAt (centralArr f) (-v₀),
      (faceDim_faceAt_of_mem_complement (centralArr f) fun i ↦ by
        simpa using neg_ne_zero.mpr (hfv₀ i)).trans hd⟩
  have hne : Fp ≠ Fm := fun h ↦ by
    have hsg := congrFun (congrArg (signOfFace (centralArr f)) (congrArg Subtype.val h)) 0
    simp only [Fp, Fm, signOfFace_faceAt, signVector_apply, eval_centralArr, map_neg] at hsg
    rcases lt_or_gt_of_ne (hfv₀ 0) with hlt | hgt
    · rw [sign_neg hlt, sign_pos (neg_pos.mpr hlt)] at hsg; exact absurd hsg (by decide)
    · rw [sign_pos hgt, sign_neg (neg_lt_zero.mpr hgt)] at hsg; exact absurd hsg (by decide)
  have h2 : ({Fp, Fm} : Finset (FaceOfDim (centralArr f) 1)).card ≤
      Fintype.card (FaceOfDim (centralArr f) 1) := Finset.card_le_univ _
  rwa [Finset.card_pair hne] at h2

private lemma central_fib_sum {ι V : Type*} [Finite ι] [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (A : Option ι → (V →ₗ[ℝ] ℝ) × ℝ) {D : ℕ}
    (hD : D = Module.finrank ℝ V) :
    let _ := Classical.propDecidable
    Fintype.card (FaceOfDim A D) =
      ∑ G : FaceOfDim (A ∘ Option.some) D,
        #{F : FaceOfDim A D | coarsenFace A Option.some F.1 = G.1} := by
  classical
  let g : FaceOfDim A D → FaceOfDim (A ∘ Option.some) D := fun F ↦
    ⟨coarsenFace A Option.some F.1, by
      have hsub : F.1.1 ⊆ (coarsenFace A Option.some F.1).1 := by
        rw [← coarsenFace_eq_iff_subset]
      have hle := faceDim_mono hsub
      have htop : faceDim (coarsenFace A Option.some F.1).1 ≤ D :=
        (faceDim_le_finrank _).trans_eq hD.symm
      rw [F.2] at hle
      exact le_antisymm htop hle⟩
  rw [← Finset.card_univ (α := FaceOfDim A D), Finset.card_eq_sum_ones,
    ← Finset.sum_fiberwise_of_maps_to (g := g) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun G _ ↦ ?_
  rw [Finset.sum_const, smul_eq_mul, mul_one]
  congr 1; ext F
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, g]
  exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ FaceOfDim.ext h⟩

private noncomputable def centralSplitMap {ι V : Type*} [Finite ι] [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] (f : Option ι → (V →ₗ[ℝ] ℝ))
    (hf0 : f none ≠ 0) (D : ℕ) (hD : D = Module.finrank ℝ V)
    (G : {G : FaceOfDim (centralArr f ∘ Option.some) D //
      (∃ x ∈ G.1.1, eval (centralArr f none) x = 0) ∧
        (∃ y ∈ G.1.1, eval (centralArr f none) y ≠ 0)}) :
    FaceOfDim (centralArr (restrictKerFun f)) (Module.finrank ℝ (LinearMap.ker (f none))) :=
  let A := centralArr f
  let z := G.2.1.choose
  have hzG : z ∈ G.1.1.1 := G.2.1.choose_spec.1
  have hz0 : eval (A none) z = 0 := G.2.1.choose_spec.2
  have hzero : ∀ w ∈ (faceAt A z).1, f none w = 0 := fun w hw ↦ by
    have hsz := congrFun ((signOfFace_eq_signVector hw).symm.trans
      (signOfFace_eq_signVector (self_mem_faceOfPoint A z))) none
    simp only [signVector_apply, A, eval_centralArr] at hsz
    exact sign_eq_zero_iff.mp (hsz.trans (sign_eq_zero_iff.mpr (by simpa [A] using hz0)))
  ⟨centralRestrictToKerInj f ⟨faceAt A z, hzero⟩, by
    rw [faceDim_centralRestrictToKerInj]
    have hdim0 : faceDim (faceAt A z).1 + 1 = faceDim G.1.1.1 := by
      rw [faceDim_def, faceDim_def, vectorSpan_inter_sign_zero A hzG hz0]
      have hvG : G.2.2.choose - z ∈ vectorSpan ℝ G.1.1.1 := by
        simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ G.2.2.choose_spec.1 hzG
      have hfv : (A none).1 (G.2.2.choose - z) ≠ 0 := by
        rw [← eval_sub_eq, hz0, sub_zero]; exact G.2.2.choose_spec.2
      exact finrank_inf_ker_eq_pred (vectorSpan ℝ G.1.1.1) hvG hfv
    have hker_dim := finrank_ker_eq_pred hf0
    have hGz : faceDim (⟨faceAt A z, hzero⟩ :
        {F : Face (centralArr f) // ∀ x ∈ F.1, f none x = 0}).1.1 = faceDim (faceAt A z).1 := by rfl
    rw [hGz, G.1.2, hD] at hdim0
    omega⟩

private lemma centralSplitMap_injective {ι V : Type*} [Finite ι] [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] (f : Option ι → (V →ₗ[ℝ] ℝ))
    (hf0 : f none ≠ 0) (D : ℕ) (hD : D = Module.finrank ℝ V) :
    Function.Injective (centralSplitMap f hf0 D hD) := by
  intro G₁ G₂ hEq
  have hEq1 : (centralSplitMap f hf0 D hD G₁).1 = (centralSplitMap f hf0 D hD G₂).1 :=
    congrArg Subtype.val hEq
  have hEqF := (centralRestrictToKerInj f).injective hEq1
  have hEqFace : faceAt (centralArr f) G₁.2.1.choose = faceAt (centralArr f) G₂.2.1.choose :=
    congrArg Subtype.val hEqF
  have hc := congrArg (coarsenFace (centralArr f) Option.some) hEqFace
  rw [coarsenFace_faceAt, coarsenFace_faceAt,
    faceAt_eq_of_mem G₁.2.1.choose_spec.1, faceAt_eq_of_mem G₂.2.1.choose_spec.1] at hc
  exact Subtype.ext (FaceOfDim.ext hc)

private lemma centralSplitG_witness {ι V : Type*} [Finite ι] [AddCommGroup V] [Module ℝ V]
    (A : Option ι → (V →ₗ[ℝ] ℝ) × ℝ)
    (G : Face (A ∘ Option.some))
    (hG : (∃ x ∈ G.1, eval (A none) x = 0) ∧ (∃ y ∈ G.1, eval (A none) y ≠ 0)) :
    ∃ xp ∈ G.1, 0 < eval (A none) xp ∧ ∃ xm ∈ G.1, eval (A none) xm < 0 := by
  obtain ⟨⟨x₀, hx₀G, hx₀⟩, ⟨y, hyG, hy⟩⟩ := hG
  have hvG : y - x₀ ∈ vectorSpan ℝ G.1 := by
    simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hyG hx₀G
  have hfv : (A none).1 (y - x₀) ≠ 0 := by rw [← eval_sub_eq, hx₀, sub_zero]; exact hy
  obtain ⟨ε, hε, hmem⟩ := exists_pos_add_smul_mem_face G hx₀G hvG
  have h1G := hmem (ε / 2) (by rw [abs_of_pos (half_pos hε)]; linarith)
  have h2G := hmem (-(ε / 2)) (by rw [abs_neg, abs_of_pos (half_pos hε)]; linarith)
  rcases lt_or_gt_of_ne hfv with _ | _
  · exact ⟨_, h2G, by rw [eval_add_smul, hx₀, zero_add]; nlinarith,
           _, h1G, by rw [eval_add_smul, hx₀, zero_add]; nlinarith⟩
  · exact ⟨_, h1G, by rw [eval_add_smul, hx₀, zero_add]; nlinarith,
           _, h2G, by rw [eval_add_smul, hx₀, zero_add]; nlinarith⟩

private lemma centralNonSplitFaceEq {ι V : Type*} [Finite ι] [AddCommGroup V] [Module ℝ V]
    (A : Option ι → (V →ₗ[ℝ] ℝ) × ℝ) {D : ℕ}
    (G : FaceOfDim (A ∘ Option.some) D)
    (hns : ¬ ((∃ x ∈ G.1.1, eval (A none) x = 0) ∧ (∃ y ∈ G.1.1, eval (A none) y ≠ 0))) :
    let _ := Classical.propDecidable
    let x₀ := G.1.2.1.choose
    (Finset.univ.filter fun F : FaceOfDim A D ↦ coarsenFace A Option.some F.1 = G.1) =
      ({⟨faceAt A x₀, by
          have hx₀G := G.1.2.1.choose_spec
          have hcar : (faceAt A x₀).1 = G.1.1 := by
            ext y; rw [coe_faceAt, mem_faceOfPoint_iff]; constructor
            · exact fun h ↦ ((coarsenFace_eq_iff_subset A Option.some (faceAt A x₀) G.1).mp
                (by rw [coarsenFace_faceAt]; exact faceAt_eq_of_mem hx₀G)) h
            · intro hyG; funext o; cases o with
              | none => exact sign_const_of_not_split G.1.2.convex hns hx₀G hyG
              | some i => exact congrFun ((signOfFace_eq_signVector hyG).symm.trans
                  (signOfFace_eq_signVector hx₀G)) i
          rw [hcar]; exact G.2⟩} : Finset (FaceOfDim A D)) := by
  classical
  intro _ x₀
  have hx₀G := G.1.2.1.choose_spec
  have hcar : (faceAt A x₀).1 = G.1.1 := by
    ext y; rw [coe_faceAt, mem_faceOfPoint_iff]; constructor
    · exact fun h ↦ ((coarsenFace_eq_iff_subset A Option.some (faceAt A x₀) G.1).mp
        (by rw [coarsenFace_faceAt]; exact faceAt_eq_of_mem hx₀G)) h
    · intro hyG; funext o; cases o with
      | none => exact sign_const_of_not_split G.1.2.convex hns hx₀G hyG
      | some i => exact congrFun ((signOfFace_eq_signVector hyG).symm.trans
          (signOfFace_eq_signVector hx₀G)) i
  ext F; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hF
    refine Finset.mem_singleton.mpr (FaceOfDim.ext ?_)
    dsimp only
    obtain ⟨z, hzF⟩ := F.1.2.1
    rw [← faceAt_eq_of_mem hzF]
    exact faceAt_eq_of_mem (hcar.symm ▸
      ((coarsenFace_eq_iff_subset A Option.some F.1 G.1).mp hF) hzF)
  · intro hF
    have hF' : F.1 = faceAt A x₀ := congrArg Subtype.val (Finset.mem_singleton.mp hF)
    rw [hF', coarsenFace_faceAt]; exact faceAt_eq_of_mem hx₀G

private lemma central_card_option_le {ι V : Type*} [Finite ι] [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (f : Option ι → (V →ₗ[ℝ] ℝ)) :
    let _ := Classical.propDecidable
    Fintype.card (FaceOfDim (centralArr f) (Module.finrank ℝ V)) ≤
      Fintype.card (FaceOfDim (centralArr (f ∘ Option.some)) (Module.finrank ℝ V)) +
        if f none ≠ 0 then
          Fintype.card (FaceOfDim (centralArr (restrictKerFun f))
            (Module.finrank ℝ (LinearMap.ker (f none))))
        else 0 := by
  classical
  let A := centralArr f
  let D := Module.finrank ℝ V
  let splitG : Finset (FaceOfDim (A ∘ Option.some) D) :=
    Finset.univ.filter fun G ↦
      (∃ x ∈ G.1.1, eval (A none) x = 0) ∧ (∃ y ∈ G.1.1, eval (A none) y ≠ 0)
  have hperG : ∀ G : FaceOfDim (A ∘ Option.some) D,
      #{F : FaceOfDim A D | coarsenFace A Option.some F.1 = G.1} ≤
        1 + if G ∈ splitG then 1 else 0 := fun G ↦ by
    by_cases hG : G ∈ splitG
    · simp only [hG, ↓reduceIte]
      obtain ⟨hx₀, ⟨y, hyG, hy⟩⟩ := (Finset.mem_filter.mp hG).2
      obtain ⟨xp, hxpG, hxp, xm, hxmG, hxm⟩ :=
        centralSplitG_witness A G.1 ⟨hx₀, ⟨y, hyG, hy⟩⟩
      have hsub : (Finset.univ.filter fun F : FaceOfDim A D ↦
          coarsenFace A Option.some F.1 = G.1) ⊆
            ({⟨faceAt A xp, by
                rw [faceDim_def, vectorSpan_inter_sign_ne_zero A hxpG hxp.ne']; exact G.2⟩,
              ⟨faceAt A xm, by
                rw [faceDim_def, vectorSpan_inter_sign_ne_zero A hxmG hxm.ne]; exact G.2⟩} :
                Finset (FaceOfDim A D)) := by
        intro F hF
        have hFc : coarsenFace A Option.some F.1 = G.1 := (Finset.mem_filter.mp hF).2
        obtain ⟨z, hzF⟩ := F.1.2.1
        have hzG : z ∈ G.1.1 := ((coarsenFace_eq_iff_subset A Option.some F.1 G.1).mp hFc) hzF
        have hsome : ∀ w ∈ G.1.1, ∀ i : ι, signVector A z (some i) = signVector A w (some i) :=
          fun w hwG i ↦ congrFun ((signOfFace_eq_signVector hzG).symm.trans
            (signOfFace_eq_signVector hwG)) i
        rcases lt_trichotomy (eval (A none) z) 0 with hlt | heq | hgt
        · refine Finset.mem_insert_of_mem (Finset.mem_singleton.mpr ?_)
          apply FaceOfDim.ext; dsimp only
          rw [← faceAt_eq_of_mem hzF, faceAt_eq_iff]; funext o; cases o with
          | none => simp [signVector_apply, sign_neg hlt, sign_neg hxm]
          | some i => exact hsome xm hxmG i
        · exfalso
          have hdim0 : faceDim F.1.1 + 1 = faceDim G.1.1 := by
            rw [← faceAt_eq_of_mem hzF, faceDim_def, faceDim_def,
              vectorSpan_inter_sign_zero A hzG heq]
            have hvz : y - z ∈ vectorSpan ℝ G.1.1 := by
              simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hyG hzG
            have hfvz : (A none).1 (y - z) ≠ 0 := by rw [← eval_sub_eq, heq, sub_zero]; exact hy
            exact finrank_inf_ker_eq_pred (vectorSpan ℝ G.1.1) hvz hfvz
          rw [F.2, G.2] at hdim0; omega
        · refine Finset.mem_insert.mpr (Or.inl ?_)
          apply FaceOfDim.ext; dsimp only
          rw [← faceAt_eq_of_mem hzF, faceAt_eq_iff]; funext o; cases o with
          | none => simp [signVector_apply, sign_pos hgt, sign_pos hxp]
          | some i => exact hsome xp hxpG i
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · simp only [hG, ↓reduceIte, add_zero]
      have hns : ¬ ((∃ x ∈ G.1.1, eval (A none) x = 0) ∧ (∃ y ∈ G.1.1, eval (A none) y ≠ 0)) :=
        fun h ↦ hG (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rw [centralNonSplitFaceEq A G hns]; exact Finset.card_singleton _ |>.le
  have hsum_le :
      Fintype.card (FaceOfDim A D) ≤
        Fintype.card (FaceOfDim (A ∘ Option.some) D) + splitG.card := by
    rw [central_fib_sum A rfl]
    calc ∑ G : FaceOfDim (A ∘ Option.some) D,
            #{F : FaceOfDim A D | coarsenFace A Option.some F.1 = G.1}
      _ ≤ ∑ G : FaceOfDim (A ∘ Option.some) D, (1 + if G ∈ splitG then 1 else 0) :=
          Finset.sum_le_sum fun G _ ↦ hperG G
      _ = Fintype.card (FaceOfDim (A ∘ Option.some) D) + splitG.card := by
          simp [Finset.sum_add_distrib, Finset.sum_ite_mem]
  refine hsum_le.trans (Nat.add_le_add_left ?_ _)
  split_ifs with hcond
  · let e : splitG ≃ {G : FaceOfDim (A ∘ Option.some) D //
        (∃ x ∈ G.1.1, eval (A none) x = 0) ∧ (∃ y ∈ G.1.1, eval (A none) y ≠ 0)} :=
      { toFun := fun G ↦ ⟨G.1, (Finset.mem_filter.mp G.2).2⟩
        invFun := fun G ↦ ⟨G.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    simpa only [Fintype.card_coe] using
      Fintype.card_le_of_injective _ ((centralSplitMap_injective f hcond D rfl).comp e.injective)
  · rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro G _ hG
    apply hcond
    have hvG : (A none).1 (hG.2.choose - hG.1.choose) ≠ 0 := by
      rw [← eval_sub_eq, hG.1.choose_spec.2, sub_zero]; exact hG.2.choose_spec.2
    intro hf0; have hf0' : (A none).1 = 0 := hf0; rw [hf0'] at hvG; exact hvG rfl

private lemma central_card_option_eq {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (hd : 2 ≤ Module.finrank ℝ V)
    {f : Option (Fin n) → (V →ₗ[ℝ] ℝ)} (hf : IsCentralGeneralPosition f) :
    Fintype.card (FaceOfDim (centralArr f) (Module.finrank ℝ V)) =
      Fintype.card (FaceOfDim (centralArr (f ∘ Option.some)) (Module.finrank ℝ V)) +
        Fintype.card (FaceOfDim (centralArr (restrictKerFun f))
          (Module.finrank ℝ (LinearMap.ker (f none)))) := by
  classical
  have hf_ne : ∀ o, f o ≠ 0 := fun o ↦ hf.ne_zero (by omega) o
  have hf_ker_gp : IsCentralGeneralPosition (restrictKerFun f) :=
    isCentralGeneralPosition_restrictKerFun hf (by omega)
  have hker_dim : 1 ≤ Module.finrank ℝ (LinearMap.ker (f none)) := by
    have := finrank_ker_eq_pred (hf_ne none); omega
  have hfKer_ne : ∀ i, restrictKerFun f i ≠ 0 := fun i ↦ hf_ker_gp.ne_zero hker_dim i
  let A := centralArr f
  let D := Module.finrank ℝ V
  let splitG : Finset (FaceOfDim (A ∘ Option.some) D) :=
    Finset.univ.filter fun G ↦
      (∃ x ∈ G.1.1, eval (A none) x = 0) ∧ (∃ y ∈ G.1.1, eval (A none) y ≠ 0)
  have hperG : ∀ G : FaceOfDim (A ∘ Option.some) D,
      #{F : FaceOfDim A D | coarsenFace A Option.some F.1 = G.1} =
        1 + if G ∈ splitG then 1 else 0 := fun G ↦ by
    by_cases hG : G ∈ splitG
    · simp only [hG, ↓reduceIte]
      obtain ⟨hx₀, ⟨y, hyG, hy⟩⟩ := (Finset.mem_filter.mp hG).2
      obtain ⟨xp, hxpG, hxp, xm, hxmG, hxm⟩ :=
        centralSplitG_witness A G.1 ⟨hx₀, ⟨y, hyG, hy⟩⟩
      let Fp : FaceOfDim A D := ⟨faceAt A xp, by
        rw [faceDim_def, vectorSpan_inter_sign_ne_zero A hxpG hxp.ne']; exact G.2⟩
      let Fm : FaceOfDim A D := ⟨faceAt A xm, by
        rw [faceDim_def, vectorSpan_inter_sign_ne_zero A hxmG hxm.ne]; exact G.2⟩
      have hne_pm : Fp ≠ Fm := fun h ↦ by
        have hsg := congrFun (congrArg (signOfFace A) (congrArg Subtype.val h)) none
        simp only [Fp, Fm, signOfFace_faceAt, signVector_apply, sign_pos hxp, sign_neg hxm] at hsg
        exact absurd hsg (by decide)
      have hfib_eq : (Finset.univ.filter fun F : FaceOfDim A D ↦
          coarsenFace A Option.some F.1 = G.1) = ({Fp, Fm} : Finset (FaceOfDim A D)) := by
        ext F; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hFc
          obtain ⟨z, hzF⟩ := F.1.2.1
          have hzG : z ∈ G.1.1 := ((coarsenFace_eq_iff_subset A Option.some F.1 G.1).mp hFc) hzF
          have hsome : ∀ w ∈ G.1.1, ∀ i : Fin n,
              signVector A z (some i) = signVector A w (some i) :=
            fun w hwG i ↦ congrFun ((signOfFace_eq_signVector hzG).symm.trans
              (signOfFace_eq_signVector hwG)) i
          rcases lt_trichotomy (eval (A none) z) 0 with hlt | heq | hgt
          · right; apply FaceOfDim.ext; dsimp only [Fm]
            rw [← faceAt_eq_of_mem hzF, faceAt_eq_iff]; funext o; cases o with
            | none => simp [signVector_apply, sign_neg hlt, sign_neg hxm]
            | some i => exact hsome xm hxmG i
          · exfalso
            have hdim0 : faceDim F.1.1 + 1 = faceDim G.1.1 := by
              rw [← faceAt_eq_of_mem hzF, faceDim_def, faceDim_def,
                vectorSpan_inter_sign_zero A hzG heq]
              have hvz : y - z ∈ vectorSpan ℝ G.1.1 := by
                simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hyG hzG
              have hfvz : (A none).1 (y - z) ≠ 0 := by rw [← eval_sub_eq, heq, sub_zero]; exact hy
              exact finrank_inf_ker_eq_pred (vectorSpan ℝ G.1.1) hvz hfvz
            rw [F.2, G.2] at hdim0; omega
          · left; apply FaceOfDim.ext; dsimp only [Fp]
            rw [← faceAt_eq_of_mem hzF, faceAt_eq_iff]; funext o; cases o with
            | none => simp [signVector_apply, sign_pos hgt, sign_pos hxp]
            | some i => exact hsome xp hxpG i
        · rintro (rfl | rfl)
          · rw [coarsenFace_faceAt]; exact faceAt_eq_of_mem hxpG
          · rw [coarsenFace_faceAt]; exact faceAt_eq_of_mem hxmG
      rw [hfib_eq, Finset.card_pair hne_pm]
    · simp only [hG, ↓reduceIte, add_zero]
      have hns : ¬ ((∃ x ∈ G.1.1, eval (A none) x = 0) ∧ (∃ y ∈ G.1.1, eval (A none) y ≠ 0)) :=
        fun h ↦ hG (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rw [centralNonSplitFaceEq A G hns]; exact Finset.card_singleton _
  have hsum_eq :
      Fintype.card (FaceOfDim A D) =
        Fintype.card (FaceOfDim (A ∘ Option.some) D) + splitG.card := by
    rw [central_fib_sum A rfl]
    calc ∑ G : FaceOfDim (A ∘ Option.some) D,
            #{F : FaceOfDim A D | coarsenFace A Option.some F.1 = G.1}
      _ = ∑ G : FaceOfDim (A ∘ Option.some) D, (1 + if G ∈ splitG then 1 else 0) :=
          Finset.sum_congr rfl fun G _ ↦ hperG G
      _ = Fintype.card (FaceOfDim (A ∘ Option.some) D) + splitG.card := by
          simp [Finset.sum_add_distrib, Finset.sum_ite_mem]
  rw [hsum_eq]; congr 1
  let e : splitG ≃ {G : FaceOfDim (A ∘ Option.some) D //
      (∃ x ∈ G.1.1, eval (A none) x = 0) ∧ (∃ y ∈ G.1.1, eval (A none) y ≠ 0)} :=
    { toFun := fun G ↦ ⟨G.1, (Finset.mem_filter.mp G.2).2⟩
      invFun := fun G ↦ ⟨G.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let φ := (centralSplitMap f (hf_ne none) D rfl) ∘ e
  have hφ_bij : Function.Bijective φ := by
    refine ⟨(centralSplitMap_injective f (hf_ne none) D rfl).comp e.injective, fun H ↦ ?_⟩
    have hH_sub := faceOfDim_subset_complement (centralArr (restrictKerFun f))
      (fun i ↦ Or.inl (hfKer_ne i)) H
    obtain ⟨z₀, hz₀H⟩ := H.1.2.1
    have hz₀_ne : ∀ i : Fin n, f (some i) z₀.1 ≠ 0 := fun i ↦ by
      simpa [restrictKerFun] using hH_sub hz₀H i
    let G₀ : FaceOfDim (A ∘ Option.some) D :=
      ⟨faceAt (A ∘ Option.some) z₀.1,
        faceDim_faceAt_of_mem_complement (A ∘ Option.some) fun i ↦ by
          simpa [A] using hz₀_ne i⟩
    have hz₀G₀ : z₀.1 ∈ G₀.1.1 := self_mem_faceOfPoint (A ∘ Option.some) z₀.1
    have hsplitG₀ : G₀ ∈ splitG := by
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ⟨z₀.1, hz₀G₀, ?_⟩, ?_⟩
      · simp [A, LinearMap.mem_ker.mp z₀.2]
      · obtain ⟨u, hu⟩ : ∃ u : V, f none u ≠ 0 := by
          by_contra! hall; exact hf_ne none (LinearMap.ext hall)
        have hu_span : u ∈ vectorSpan ℝ G₀.1.1 := by
          have htop : vectorSpan ℝ G₀.1.1 = ⊤ :=
            Submodule.eq_top_of_finrank_eq (by rw [← faceDim_def]; exact G₀.2)
          rw [htop]; trivial
        obtain ⟨ε, hε, hmem⟩ := exists_pos_add_smul_mem_face G₀.1 hz₀G₀ hu_span
        refine ⟨z₀.1 + (ε / 2) • u,
          hmem (ε / 2) (by rw [abs_of_pos (half_pos hε)]; linarith), ?_⟩
        simp [A, LinearMap.mem_ker.mp z₀.2, hu, hε.ne']
    refine ⟨⟨G₀, hsplitG₀⟩, ?_⟩
    apply FaceOfDim.ext
    rw [← faceAt_eq_of_mem hz₀H]
    dsimp only [φ, Function.comp_apply, e, centralSplitMap, centralRestrictToKerInj]
    set z := (Finset.mem_filter.mp hsplitG₀).2.1.choose
    have hzG : z ∈ G₀.1.1 := (Finset.mem_filter.mp hsplitG₀).2.1.choose_spec.1
    change faceAt (centralArr (restrictKerFun f)) ⟨(faceAt A z).2.1.choose, _⟩ =
      faceAt (centralArr (restrictKerFun f)) z₀
    rw [faceAt_eq_iff]; funext i
    have hsg1 : signVector A (faceAt A z).2.1.choose (some i) = signVector A z (some i) :=
      congrFun ((mem_faceOfPoint_iff A z _).mp (faceAt A z).2.1.choose_spec) (some i)
    have hsg2 : signVector (A ∘ Option.some) z i = signVector (A ∘ Option.some) z₀.1 i :=
      congrFun ((mem_faceOfPoint_iff (A ∘ Option.some) z₀.1 z).mp hzG) i
    simpa [restrictKerFun, A, signVector_apply] using hsg1.trans hsg2
  exact (Fintype.card_coe splitG).symm.trans (Fintype.card_of_bijective hφ_bij)

private lemma card_faceOfDim_equiv' {ι ι' V : Type*} [Finite ι] [Finite ι']
    [AddCommGroup V] [Module ℝ V] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (e : ι' ≃ ι) (k : ℕ) :
    Fintype.card (FaceOfDim (A ∘ e) k) = Fintype.card (FaceOfDim A k) := by
  classical
  have hface_iff : ∀ S : Set V, IsFace (A ∘ e) S ↔ IsFace A S := fun S ↦ by
    rw [isFace_iff_exists_point, isFace_iff_exists_point]
    exact exists_congr fun x ↦ by
      rw [show faceOfPoint (A ∘ e) x = faceOfPoint A x from by
        ext y; simp only [mem_faceOfPoint_iff, funext_iff, signVector_apply, Function.comp_apply]
        exact ⟨fun h i ↦ by simpa using h (e.symm i), fun h i' ↦ h (e i')⟩]
  exact Fintype.card_congr
    { toFun := fun F ↦ ⟨⟨F.1.1, (hface_iff F.1.1).mp F.1.2⟩, F.2⟩
      invFun := fun F ↦ ⟨⟨F.1.1, (hface_iff F.1.1).mpr F.1.2⟩, F.2⟩
      left_inv := fun _ ↦ FaceOfDim.ext (Face.ext rfl)
      right_inv := fun _ ↦ FaceOfDim.ext (Face.ext rfl) }

private lemma choose_sum_recurrence' (n d : ℕ) :
    ∑ k ∈ Finset.range (d + 1), n.choose k + ∑ k ∈ Finset.range d, n.choose k =
      ∑ k ∈ Finset.range (d + 1), (n + 1).choose k := by
  cases d with
  | zero => simp
  | succ d =>
    rw [Finset.sum_range_succ' (fun k ↦ (n + 1).choose k) (d + 1), Nat.choose_zero_right,
      Finset.sum_range_succ' (fun k ↦ n.choose k) (d + 1), Nat.choose_zero_right]
    simp_rw [Nat.choose_succ_succ]; rw [Finset.sum_add_distrib]; ring

private lemma cover_schlafli_le_aux :
    ∀ (d m : ℕ) (V : Type*) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V],
      Module.finrank ℝ V = d + 1 → ∀ (f : Fin (m + 1) → (V →ₗ[ℝ] ℝ)),
        Fintype.card (FaceOfDim (centralArr f) (d + 1)) ≤
          2 * ∑ k ∈ Finset.range (d + 1), m.choose k
  | d, 0, V, _, _, _, hd, f => by
    have h1 := central_card_fin_one f
    have hsum : ∑ k ∈ Finset.range (d + 1), (0 : ℕ).choose k = 1 := by
      rw [Finset.sum_range_succ', Nat.choose_zero_right,
        Finset.sum_eq_zero fun k _ ↦ by simp, zero_add]
    rw [hd] at h1; rw [hsum]; exact h1
  | 0, m + 1, V, _, _, _, hd, f => by simpa using central_card_dim_one hd f
  | d + 1, m + 1, V, _, _, _, hd, f => by
    classical
    let e : Option (Fin (m + 1)) ≃ Fin (m + 2) :=
      { toFun := fun o ↦ o.elim 0 Fin.succ, invFun := Fin.cases none some,
        left_inv := fun o ↦ by cases o <;> rfl,
        right_inv := fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i }
    rw [← card_faceOfDim_equiv' (centralArr f) e (d + 2), ← hd,
      show (centralArr f) ∘ e = centralArr (f ∘ e) from rfl]
    have hrec := central_card_option_le (f ∘ e)
    have ih1 : Fintype.card (FaceOfDim (centralArr ((f ∘ e) ∘ Option.some))
        (Module.finrank ℝ V)) ≤ 2 * ∑ k ∈ Finset.range (d + 2), m.choose k := by
      rw [hd]; exact cover_schlafli_le_aux (d + 1) m V hd ((f ∘ e) ∘ Option.some)
    have htail : (let _ := Classical.propDecidable
        if (f ∘ e) none ≠ 0 then
          Fintype.card (FaceOfDim (centralArr (restrictKerFun (f ∘ e)))
            (Module.finrank ℝ (LinearMap.ker ((f ∘ e) none))))
        else 0) ≤ 2 * ∑ k ∈ Finset.range (d + 1), m.choose k := by
      split_ifs with h
      · have hker : Module.finrank ℝ (LinearMap.ker ((f ∘ e) none)) = d + 1 := by
          have := finrank_ker_eq_pred h; omega
        have haux := cover_schlafli_le_aux d m (LinearMap.ker ((f ∘ e) none)) hker
          (restrictKerFun (f ∘ e))
        rwa [hker]
      · exact Nat.zero_le _
    calc Fintype.card (FaceOfDim (centralArr (f ∘ e)) (Module.finrank ℝ V))
      _ ≤ Fintype.card (FaceOfDim (centralArr ((f ∘ e) ∘ Option.some)) (Module.finrank ℝ V)) + _ :=
          hrec
      _ ≤ 2 * ∑ k ∈ Finset.range (d + 2), m.choose k +
            2 * ∑ k ∈ Finset.range (d + 1), m.choose k := Nat.add_le_add ih1 htail
      _ = 2 * ∑ k ∈ Finset.range (Module.finrank ℝ V), (m + 1).choose k := by
          rw [← mul_add, choose_sum_recurrence' m (d + 1), hd]

private lemma cover_schlafli_eq_aux :
    ∀ (d m : ℕ) (V : Type*) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V],
      Module.finrank ℝ V = d + 1 → ∀ {f : Fin (m + 1) → (V →ₗ[ℝ] ℝ)},
        IsCentralGeneralPosition f →
        Fintype.card (FaceOfDim (centralArr f) (d + 1)) =
          2 * ∑ k ∈ Finset.range (d + 1), m.choose k
  | d, 0, V, _, _, _, hd, f, hf => by
    have h1 := central_card_fin_one_eq (hf.ne_zero (by omega) 0)
    have hsum : ∑ k ∈ Finset.range (d + 1), (0 : ℕ).choose k = 1 := by
      rw [Finset.sum_range_succ', Nat.choose_zero_right,
        Finset.sum_eq_zero fun k _ ↦ by simp, zero_add]
    rw [hd] at h1; rw [hsum]; exact h1
  | 0, m + 1, V, _, _, _, hd, f, hf => by
    simpa using central_card_dim_one_eq hd (fun i ↦ hf.ne_zero (by omega) i)
  | d + 1, m + 1, V, _, _, _, hd, f, hf => by
    classical
    let e : Option (Fin (m + 1)) ≃ Fin (m + 2) :=
      { toFun := fun o ↦ o.elim 0 Fin.succ, invFun := Fin.cases none some,
        left_inv := fun o ↦ by cases o <;> rfl,
        right_inv := fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i }
    rw [← card_faceOfDim_equiv' (centralArr f) e (d + 2), ← hd,
      show (centralArr f) ∘ e = centralArr (f ∘ e) from rfl]
    have hf_e : IsCentralGeneralPosition (f ∘ e) := hf.comp e.injective
    have hrec := central_card_option_eq (by omega) hf_e
    have ih1 : Fintype.card (FaceOfDim (centralArr ((f ∘ e) ∘ Option.some))
        (Module.finrank ℝ V)) = 2 * ∑ k ∈ Finset.range (d + 2), m.choose k := by
      rw [hd]
      exact cover_schlafli_eq_aux (d + 1) m V hd (hf_e.comp (fun _ _ h ↦ Option.some.inj h))
    have hker : Module.finrank ℝ (LinearMap.ker ((f ∘ e) none)) = d + 1 := by
      have := finrank_ker_eq_pred (hf_e.ne_zero (by omega) none); omega
    have ih2 := cover_schlafli_eq_aux d m (LinearMap.ker ((f ∘ e) none)) hker
      (isCentralGeneralPosition_restrictKerFun hf_e (by omega))
    rw [hrec, ih1, hker, ih2, ← mul_add, choose_sum_recurrence' m (d + 1), hd]

/-- **Cover--Schläfli central region bound**: for `n ≥ 1` central hyperplanes in a finite-
dimensional real space `V` of dimension `p ≥ 1`, there are at most
`2 * ∑ k ∈ Finset.range p, (n - 1).choose k` full-dimensional regions. -/
theorem cover_schlafli_le {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (hn : 1 ≤ n) (hd : 1 ≤ Module.finrank ℝ V)
    (f : Fin n → (V →ₗ[ℝ] ℝ)) :
    Fintype.card (FaceOfDim (centralArr f) (Module.finrank ℝ V)) ≤
      2 * ∑ k ∈ Finset.range (Module.finrank ℝ V), (n - 1).choose k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨d, hd_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Module.finrank ℝ V ≠ 0)
  rw [hd_eq, Nat.succ_sub_one]
  exact cover_schlafli_le_aux d m V hd_eq f

/-- **Cover--Schläfli exact equality in general position**: for `n ≥ 1` central hyperplanes in
linear general position in dimension `p ≥ 1`, there are exactly
`2 * ∑ k ∈ Finset.range p, (n - 1).choose k` full-dimensional regions. -/
theorem cover_schlafli_eq {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (hn : 1 ≤ n) (hd : 1 ≤ Module.finrank ℝ V)
    {f : Fin n → (V →ₗ[ℝ] ℝ)} (hf : IsCentralGeneralPosition f) :
    Fintype.card (FaceOfDim (centralArr f) (Module.finrank ℝ V)) =
      2 * ∑ k ∈ Finset.range (Module.finrank ℝ V), (n - 1).choose k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨d, hd_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Module.finrank ℝ V ≠ 0)
  rw [hd_eq, Nat.succ_sub_one]
  exact cover_schlafli_eq_aux d m V hd_eq hf

/-- The looser upper bound `2 * ∑ k ∈ Finset.range p, n.choose k` holds as an inequality for all
`n ≥ 1, p ≥ 1`, and is bounded by `2 * (n + 1) ^ (p - 1)`. -/
theorem prop_hyperplane_paper_bound_le {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (hn : 1 ≤ n) (hd : 1 ≤ Module.finrank ℝ V)
    (f : Fin n → (V →ₗ[ℝ] ℝ)) :
    Fintype.card (FaceOfDim (centralArr f) (Module.finrank ℝ V)) ≤
      2 * ∑ k ∈ Finset.range (Module.finrank ℝ V), n.choose k := by
  refine (cover_schlafli_le hn hd f).trans (Nat.mul_le_mul_left 2 ?_)
  exact Finset.sum_le_sum fun k _ ↦ Nat.choose_le_choose k (Nat.sub_le n 1)

/-- Explicit 3-line central arrangement in `ℝ²` (`(1, 0), (0, 1), (1, 1)`) in linear general
position: it has `6` regions, strictly fewer than `2 * ∑ k ∈ Finset.range 2, (3 : ℕ).choose k = 8`.
-/
def erratum3Lin : Fin 3 → (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) :=
  fun i ↦ (innerSL ℝ (rowVec (Matrix.of ![![1, 0], ![0, 1], ![1, 1]]) i)).toLinearMap

theorem erratum_prop_hyperplane_counterexample :
    IsCentralGeneralPosition erratum3Lin ∧
      Fintype.card (FaceOfDim (centralArr erratum3Lin) 2) = 6 ∧
      Fintype.card (FaceOfDim (centralArr erratum3Lin) 2) <
        2 * ∑ k ∈ Finset.range 2, (3 : ℕ).choose k := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have hgp : IsCentralGeneralPosition erratum3Lin := by
    intro k g hk hg
    rw [hdim] at hk
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hev : ∀ x₀ x₁ : ℝ,
        ∑ j' : Fin k, c j' * erratum3Lin (g j') !₂[x₀, x₁] = 0 := fun x₀ x₁ ↦ by
      have h0 := LinearMap.congr_fun hc !₂[x₀, x₁]
      simpa [smul_eq_mul] using h0
    have hval : ∀ i : Fin 3, ∀ x₀ x₁ : ℝ,
        erratum3Lin i !₂[x₀, x₁] = ![x₀, x₁, x₀ + x₁] i := fun i x₀ x₁ ↦ by
      fin_cases i <;> simp [erratum3Lin, inner_rowVec_left, Fin.sum_univ_two]
    have hfin3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    interval_cases k
    · exact Fin.elim0 j
    · have h10 := hev 1 0; have h01 := hev 0 1
      simp only [Fin.sum_univ_one, hval] at h10 h01
      rw [Fin.eq_zero j]
      rcases hfin3 (g 0) with h | h | h
      · rw [h] at h10; simpa using h10
      · rw [h] at h01; simpa using h01
      · rw [h] at h10; simpa using h10
    · have h01_ne : g 0 ≠ g 1 := fun h ↦ absurd (hg h) (by decide)
      have h10 := hev 1 0; have h01 := hev 0 1
      simp only [Fin.sum_univ_two, hval] at h10 h01
      have hc01 : c 0 = 0 ∧ c 1 = 0 := by
        rcases hfin3 (g 0) with h0 | h0 | h0 <;> rcases hfin3 (g 1) with h1 | h1 | h1 <;>
          rw [h0, h1] at h01_ne h10 h01 <;> simp at h01_ne h10 h01 <;> constructor <;> linarith
      cases j using Fin.cases with
      | zero => exact hc01.1
      | succ j => rw [Fin.eq_zero j]; exact hc01.2
  have hcard : Fintype.card (FaceOfDim (centralArr erratum3Lin) 2) = 6 := by
    have h := cover_schlafli_eq (by norm_num : 1 ≤ 3) (by rw [hdim]; norm_num) hgp
    rw [hdim] at h; norm_num [Finset.sum_range_succ] at h; exact h
  refine ⟨hgp, hcard, ?_⟩
  norm_num [Finset.sum_range_succ, hcard]

/-! ### The `2n`-threshold affine hyperplane arrangement and general-position injection -/

/-- The `2n` affine threshold hyperplanes `⟨xᵢ, β⟩ = yᵢ ± √(2μ)` indexed by `Fin n × Bool`, where
`false` represents `yᵢ - √(2μ)` and `true` represents `yᵢ + √(2μ)`. -/
def thresholdArr {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (μ : ℝ) :
    Fin n × Bool → (EuclideanSpace ℝ (Fin p) →ₗ[ℝ] ℝ) × ℝ :=
  fun ib ↦ ((innerSL ℝ (rowVec X ib.1)).toLinearMap,
    if ib.2 then y ib.1 + Real.sqrt (2 * μ) else y ib.1 - Real.sqrt (2 * μ))

theorem thresholdArr_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (μ : ℝ) :
    thresholdArr X y μ = fun ib ↦ ((innerSL ℝ (rowVec X ib.1)).toLinearMap,
      if ib.2 then y ib.1 + Real.sqrt (2 * μ) else y ib.1 - Real.sqrt (2 * μ)) := by rfl

@[simp, grind =]
theorem eval_thresholdArr_false {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (μ : ℝ)
    (i : Fin n) (β : EuclideanSpace ℝ (Fin p)) :
    eval (thresholdArr X y μ (i, false)) β = ⟪rowVec X i, β⟫_ℝ - (y i - Real.sqrt (2 * μ)) := by
  simp [thresholdArr]

@[simp, grind =]
theorem eval_thresholdArr_true {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (μ : ℝ)
    (i : Fin n) (β : EuclideanSpace ℝ (Fin p)) :
    eval (thresholdArr X y μ (i, true)) β = ⟪rowVec X i, β⟫_ℝ - (y i + Real.sqrt (2 * μ)) := by
  simp [thresholdArr]

/-- Buck's region bound for the `2n`-hyperplane threshold arrangement in `ℝᵖ`: at most
`∑ k ∈ Finset.range (p + 1), (2 * n).choose k` full-dimensional regions. -/
theorem card_faceOfDim_thresholdArr_le {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (μ : ℝ) :
    Fintype.card (FaceOfDim (thresholdArr X y μ) p) ≤
      ∑ k ∈ Finset.range (p + 1), (2 * n).choose k := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin p)) = p := by simp
  have hbuck := card_faceOfDim_top_le (thresholdArr X y μ)
  have hcard : @Fintype.card (Fin n × Bool) (Fintype.ofFinite (Fin n × Bool)) = 2 * n := by
    rw [Fintype.card_eq_nat_card, Nat.card_prod, Nat.card_fin]
    have hb : Nat.card Bool = 2 := by simp
    rw [hb, mul_comm]
  rw [hdim] at hbuck; rw [← hcard]; exact hbuck

/-- Polynomial upper bound `(2 * n + 1) ^ p` on the number of full-dimensional regions of the
`2n`-hyperplane threshold arrangement in `ℝᵖ`. -/
theorem card_faceOfDim_thresholdArr_le_pow {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (μ : ℝ) :
    Fintype.card (FaceOfDim (thresholdArr X y μ) p) ≤ (2 * n + 1) ^ p := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin p)) = p := by simp
  have hbuck := card_faceOfDim_top_le_pow (thresholdArr X y μ)
  have hcard : @Fintype.card (Fin n × Bool) (Fintype.ofFinite (Fin n × Bool)) = 2 * n := by
    rw [Fintype.card_eq_nat_card, Nat.card_prod, Nat.card_fin]
    have hb : Nat.card Bool = 2 := by simp
    rw [hb, mul_comm]
  rw [hdim] at hbuck; rw [← hcard]; exact hbuck

/-- Complement of the `2n` threshold hyperplanes equals `{β | ∀ i, |residual X y β i| ≠ √(2μ)}`. -/
theorem thresholdArr_complement_eq {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (μ : ℝ) :
    {β : EuclideanSpace ℝ (Fin p) | ∀ ib, eval (thresholdArr X y μ ib) β ≠ 0} =
      {β : EuclideanSpace ℝ (Fin p) | ∀ i, |residual X y β i| ≠ Real.sqrt (2 * μ)} := by
  ext β; simp only [Set.mem_ofPred_eq, Prod.forall, Bool.forall_bool, eval_thresholdArr_false,
    eval_thresholdArr_true]
  constructor
  · intro h i habs
    rcases abs_eq (Real.sqrt_nonneg (2 * μ)) |>.mp habs with hr | hr
    · exact (h i).1 (by rw [residual_def] at hr; linarith)
    · exact (h i).2 (by rw [residual_def] at hr; linarith)
  · intro h i
    refine ⟨fun h0 ↦ h i ?_, fun h0 ↦ h i ?_⟩
    · rw [residual_def, show y i - ⟪rowVec X i, β⟫_ℝ = Real.sqrt (2 * μ) by linarith,
        abs_of_nonneg (Real.sqrt_nonneg _)]
    · rw [residual_def, show y i - ⟪rowVec X i, β⟫_ℝ = -Real.sqrt (2 * μ) by linarith,
        abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- Threshold-consistent binary indicator pair `(zMinus, zPlus)` witnessed by `β : ℝᵖ`. -/
@[expose]
def IsThresholdPatternFeasible {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (μ : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (zMinus zPlus : Fin n → ℝ) : Prop :=
  IsBinaryVec zMinus ∧ IsBinaryVec zPlus ∧ (∀ i, zMinus i + zPlus i ≤ 1) ∧
    (∀ i, zMinus i = 1 → residual X y β i ≤ -Real.sqrt (2 * μ)) ∧
    (∀ i, zPlus i = 1 → Real.sqrt (2 * μ) ≤ residual X y β i) ∧
    (∀ i, zMinus i = 0 → zPlus i = 0 → |residual X y β i| ≤ Real.sqrt (2 * μ))

theorem isThresholdPatternFeasible_iff {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ}
    {μ : ℝ} {β : EuclideanSpace ℝ (Fin p)} {zMinus zPlus : Fin n → ℝ} :
    IsThresholdPatternFeasible X y μ β zMinus zPlus ↔
      IsBinaryVec zMinus ∧ IsBinaryVec zPlus ∧ (∀ i, zMinus i + zPlus i ≤ 1) ∧
        (∀ i, zMinus i = 1 → residual X y β i ≤ -Real.sqrt (2 * μ)) ∧
        (∀ i, zPlus i = 1 → Real.sqrt (2 * μ) ≤ residual X y β i) ∧
        (∀ i, zMinus i = 0 → zPlus i = 0 → |residual X y β i| ≤ Real.sqrt (2 * μ)) := Iff.rfl

/-- Strict threshold witness: `β` lies strictly inside the region of `thresholdArr X y μ`
corresponding to `(zMinus, zPlus)`. -/
@[expose]
def IsStrictThresholdWitness {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (μ : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (zMinus zPlus : Fin n → ℝ) : Prop :=
  IsBinaryVec zMinus ∧ IsBinaryVec zPlus ∧ (∀ i, zMinus i + zPlus i ≤ 1) ∧
    (∀ i, zMinus i = 1 → residual X y β i < -Real.sqrt (2 * μ)) ∧
    (∀ i, zPlus i = 1 → Real.sqrt (2 * μ) < residual X y β i) ∧
    (∀ i, zMinus i = 0 → zPlus i = 0 → |residual X y β i| < Real.sqrt (2 * μ))

theorem IsStrictThresholdWitness.isThresholdPatternFeasible {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    {y : Fin n → ℝ} {μ : ℝ} {β : EuclideanSpace ℝ (Fin p)} {zMinus zPlus : Fin n → ℝ}
    (h : IsStrictThresholdWitness X y μ β zMinus zPlus) :
    IsThresholdPatternFeasible X y μ β zMinus zPlus :=
  ⟨h.1, h.2.1, h.2.2.1, fun i hi ↦ (h.2.2.2.1 i hi).le, fun i hi ↦ (h.2.2.2.2.1 i hi).le,
    fun i hm hp ↦ (h.2.2.2.2.2 i hm hp).le⟩

theorem IsStrictThresholdWitness.mem_complement {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    {y : Fin n → ℝ} {μ : ℝ} (hμ : 0 < μ) {β : EuclideanSpace ℝ (Fin p)}
    {zMinus zPlus : Fin n → ℝ} (h : IsStrictThresholdWitness X y μ β zMinus zPlus) :
    ∀ ib, eval (thresholdArr X y μ ib) β ≠ 0 := by
  rw [show (∀ ib, eval (thresholdArr X y μ ib) β ≠ 0) ↔
      β ∈ {β | ∀ ib, eval (thresholdArr X y μ ib) β ≠ 0} from Iff.rfl,
    thresholdArr_complement_eq X y μ]
  intro i
  have hsqrt : 0 < Real.sqrt (2 * μ) := Real.sqrt_pos.mpr (by positivity)
  rcases h.1 i with hm | hm <;> rcases h.2.1 i with hp | hp
  · exact (h.2.2.2.2.2 i hm hp).ne
  · have := h.2.2.2.2.1 i hp
    rw [abs_of_pos (hsqrt.trans this)]; exact this.ne'
  · have := h.2.2.2.1 i hm
    rw [abs_of_neg (this.trans (neg_lt_zero.mpr hsqrt))]; linarith
  · exfalso; linarith [h.2.2.1 i]

/-- Two strict witnesses lying in the same face of `thresholdArr X y μ` must encode the exact same
sign pattern `(zMinus, zPlus)`. -/
theorem thresholdArr_pattern_eq_of_faceAt_eq {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    {y : Fin n → ℝ} {μ : ℝ} {β₁ β₂ : EuclideanSpace ℝ (Fin p)}
    {zm₁ zp₁ zm₂ zp₂ : Fin n → ℝ}
    (h1 : IsStrictThresholdWitness X y μ β₁ zm₁ zp₁)
    (h2 : IsStrictThresholdWitness X y μ β₂ zm₂ zp₂)
    (hface : faceAt (thresholdArr X y μ) β₁ = faceAt (thresholdArr X y μ) β₂) :
    zm₁ = zm₂ ∧ zp₁ = zp₂ := by
  have hsg := (faceAt_eq_iff (thresholdArr X y μ) β₁ β₂).mp hface
  have hsn : 0 ≤ Real.sqrt (2 * μ) := Real.sqrt_nonneg (2 * μ)
  have hsign_f : ∀ {β zm zp}, IsStrictThresholdWitness X y μ β zm zp → ∀ i,
      (zm i = 1 → 0 < eval (thresholdArr X y μ (i, true)) β) ∧
      (0 < eval (thresholdArr X y μ (i, true)) β → zm i = 1) ∧
      (zp i = 1 → eval (thresholdArr X y μ (i, false)) β < 0) ∧
      (eval (thresholdArr X y μ (i, false)) β < 0 → zp i = 1) := by
    intro β zm zp hw i
    refine ⟨fun hm ↦ ?_, fun hev ↦ ?_, fun hp ↦ ?_, fun hev ↦ ?_⟩
    · have hr := hw.2.2.2.1 i hm
      rw [eval_thresholdArr_true]; rw [residual_def] at hr; linarith
    · rw [eval_thresholdArr_true] at hev
      rcases hw.1 i with hm0 | hm1
      · rcases hw.2.1 i with hp0 | hp1
        · exfalso; have hr := (abs_lt.mp (hw.2.2.2.2.2 i hm0 hp0)).1
          rw [residual_def] at hr; linarith
        · exfalso; have hr := hw.2.2.2.2.1 i hp1
          rw [residual_def] at hr; linarith [hsn]
      · exact hm1
    · have hr := hw.2.2.2.2.1 i hp
      rw [eval_thresholdArr_false]; rw [residual_def] at hr; linarith
    · rw [eval_thresholdArr_false] at hev
      rcases hw.2.1 i with hp0 | hp1
      · rcases hw.1 i with hm0 | hm1
        · exfalso; have hr := (abs_lt.mp (hw.2.2.2.2.2 i hm0 hp0)).2
          rw [residual_def] at hr; linarith
        · exfalso; have hr := hw.2.2.2.1 i hm1
          rw [residual_def] at hr; linarith [hsn]
      · exact hp1
  constructor <;> ext i
  · have hst := congrFun hsg (i, true)
    simp only [signVector_apply] at hst
    rcases hsign_f h1 i with ⟨h1f, h1b, _, _⟩
    rcases hsign_f h2 i with ⟨h2f, h2b, _, _⟩
    rcases h1.1 i with hm1 | hm1 <;> rcases h2.1 i with hm2 | hm2
    · rw [hm1, hm2]
    · exfalso
      have hpos : SignType.sign (eval (thresholdArr X y μ (i, true)) β₂) = 1 :=
        sign_pos (h2f hm2)
      have hev1 : 0 < eval (thresholdArr X y μ (i, true)) β₁ :=
        sign_eq_one_iff.mp (hst.trans hpos)
      linarith [h1b hev1]
    · exfalso
      have hpos : SignType.sign (eval (thresholdArr X y μ (i, true)) β₁) = 1 :=
        sign_pos (h1f hm1)
      have hev2 : 0 < eval (thresholdArr X y μ (i, true)) β₂ :=
        sign_eq_one_iff.mp (hst.symm.trans hpos)
      linarith [h2b hev2]
    · rw [hm1, hm2]
  · have hsf := congrFun hsg (i, false)
    simp only [signVector_apply] at hsf
    rcases hsign_f h1 i with ⟨_, _, h1f, h1b⟩
    rcases hsign_f h2 i with ⟨_, _, h2f, h2b⟩
    rcases h1.2.1 i with hp1 | hp1 <;> rcases h2.2.1 i with hp2 | hp2
    · rw [hp1, hp2]
    · exfalso
      have hneg : SignType.sign (eval (thresholdArr X y μ (i, false)) β₂) = -1 :=
        sign_neg (h2f hp2)
      have hev1 : eval (thresholdArr X y μ (i, false)) β₁ < 0 :=
        sign_eq_neg_one_iff.mp (hsf.trans hneg)
      linarith [h1b hev1]
    · exfalso
      have hneg : SignType.sign (eval (thresholdArr X y μ (i, false)) β₁) = -1 :=
        sign_neg (h1f hp1)
      have hev2 : eval (thresholdArr X y μ (i, false)) β₂ < 0 :=
        sign_eq_neg_one_iff.mp (hsf.symm.trans hneg)
      linarith [h2b hev2]
    · rw [hp1, hp2]

/-- Affine general position of the threshold hyperplanes: at every `β : ℝᵖ`, the row vectors of the
active threshold hyperplanes `{i | |residual X y β i| = √(2μ)}` are linearly independent. -/
@[expose]
def IsThresholdGeneralPosition {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (μ : ℝ) : Prop :=
  ∀ β : EuclideanSpace ℝ (Fin p),
    LinearIndependent ℝ
      (fun i : {i : Fin n // |residual X y β i| = Real.sqrt (2 * μ)} ↦ rowVec X i.1)

theorem isThresholdGeneralPosition_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (μ : ℝ) :
    IsThresholdGeneralPosition X y μ ↔
      ∀ β : EuclideanSpace ℝ (Fin p),
        LinearIndependent ℝ
          (fun i : {i : Fin n // |residual X y β i| = Real.sqrt (2 * μ)} ↦ rowVec X i.1) :=
  Iff.rfl

/-- Perturbation lemma: if `(zMinus, zPlus)` is weakly feasible at `β`, `0 < μ`, and the active
row vectors at `β` are linearly independent, then there is a nearby `β'` strictly witnessing
`(zMinus, zPlus)`. -/
theorem exists_strictWitness_of_linearIndependent_active {n p : ℕ}
    {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ} {μ : ℝ} (hμ : 0 < μ)
    {β : EuclideanSpace ℝ (Fin p)} {zMinus zPlus : Fin n → ℝ}
    (hfeas : IsThresholdPatternFeasible X y μ β zMinus zPlus)
    (hli : LinearIndependent ℝ
      (fun i : {i : Fin n // |residual X y β i| = Real.sqrt (2 * μ)} ↦ rowVec X i.1)) :
    ∃ β' : EuclideanSpace ℝ (Fin p), IsStrictThresholdWitness X y μ β' zMinus zPlus := by
  classical
  have hsqrt : 0 < Real.sqrt (2 * μ) := Real.sqrt_pos.mpr (by positivity)
  let S := {i : Fin n // |residual X y β i| = Real.sqrt (2 * μ)}
  let σ : S → ℝ := fun i ↦
    if residual X y β i.1 = Real.sqrt (2 * μ) then
      if zPlus i.1 = 1 then -1 else 1
    else
      if zMinus i.1 = 1 then 1 else -1
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin p)) :=
    Submodule.span ℝ (Set.range fun i : S ↦ rowVec X i.1)
  let B := Module.Basis.span hli
  let L : K →ₗ[ℝ] ℝ := B.constr ℝ σ
  let fV : StrongDual ℝ (EuclideanSpace ℝ (Fin p)) :=
    L.toContinuousLinearMap.comp K.orthogonalProjectionOnto
  let v : EuclideanSpace ℝ (Fin p) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))).symm fV
  have hv_inner : ∀ i : S, ⟪rowVec X i.1, v⟫_ℝ = σ i := fun i ↦ by
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    change L (K.orthogonalProjectionOnto (rowVec X i.1)) = σ i
    have hmem : rowVec X i.1 ∈ K := Submodule.subset_span ⟨i, rfl⟩
    have hproj : K.orthogonalProjectionOnto (rowVec X i.1) = ⟨rowVec X i.1, hmem⟩ := by
      apply Subtype.ext
      rw [← K.starProjection_apply]
      exact Submodule.starProjection_eq_self_iff.mpr hmem
    rw [hproj, ← Module.Basis.span_apply hli i]
    exact B.constr_basis ℝ σ i
  let gap : Fin n → ℝ := fun i ↦
    if hi : |residual X y β i| = Real.sqrt (2 * μ) then Real.sqrt (2 * μ)
    else |(|residual X y β i| - Real.sqrt (2 * μ))| / (2 * (|⟪rowVec X i, v⟫_ℝ| + 1))
  have hgap_pos : ∀ i, 0 < gap i := fun i ↦ by
    dsimp only [gap]; split_ifs with hi
    · exact hsqrt
    · have hne : |residual X y β i| - Real.sqrt (2 * μ) ≠ 0 := sub_ne_zero.mpr hi
      have : 0 < |(|residual X y β i| - Real.sqrt (2 * μ))| := abs_pos.mpr hne
      positivity
  let ε : ℝ := if hn : Nonempty (Fin n) then Finset.univ.inf' Finset.univ_nonempty gap else 1
  have hε_pos : 0 < ε := by
    dsimp only [ε]; split_ifs with hn
    · rw [Finset.lt_inf'_iff]; intro i _; exact hgap_pos i
    · norm_num
  have hε_le : ∀ i : Fin n, ε ≤ gap i := fun i ↦ by
    dsimp only [ε]; split_ifs with hn
    · exact Finset.inf'_le gap (Finset.mem_univ i)
    · exact absurd ⟨i⟩ hn
  refine ⟨β + ε • v, hfeas.1, hfeas.2.1, hfeas.2.2.1, ?_, ?_, ?_⟩
  · intro i hm
    have hres := hfeas.2.2.2.1 i hm
    have hnew : residual X y (β + ε • v) i = residual X y β i - ε * ⟪rowVec X i, v⟫_ℝ := by
      simp only [residual_def, inner_add_right, real_inner_smul_right]; ring
    rw [hnew]
    by_cases hi : |residual X y β i| = Real.sqrt (2 * μ)
    · have hneg : residual X y β i = -Real.sqrt (2 * μ) := by
        rcases (abs_eq hsqrt.le).mp hi with h | h <;> linarith
      have hnot_pos : residual X y β i ≠ Real.sqrt (2 * μ) := by linarith
      have hv_eq : ⟪rowVec X i, v⟫_ℝ = 1 := by
        rw [hv_inner ⟨i, hi⟩]; simp only [σ, hnot_pos, ↓reduceIte, hm]
      rw [hneg, hv_eq, mul_one]; linarith
    · have hlt : residual X y β i < -Real.sqrt (2 * μ) := by
        refine lt_of_le_of_ne hres fun heq ↦ hi ?_
        rw [heq, abs_neg, abs_of_nonneg hsqrt.le]
      have hgap :
          ε ≤ (-Real.sqrt (2 * μ) - residual X y β i) / (2 * (|⟪rowVec X i, v⟫_ℝ| + 1)) := by
        have h1 := hε_le i; dsimp only [gap] at h1
        rw [dite_eq_right_of_eq_false (eq_false hi)] at h1
        have hneg_r : residual X y β i < 0 := by linarith
        have h2 :
            |(|residual X y β i| - Real.sqrt (2 * μ))| = -Real.sqrt (2 * μ) - residual X y β i := by
          rw [abs_of_neg hneg_r, abs_of_pos (by linarith)]; ring
        rwa [h2] at h1
      have hbd : |ε * ⟪rowVec X i, v⟫_ℝ| < -Real.sqrt (2 * μ) - residual X y β i := by
        rw [abs_mul, abs_of_pos hε_pos]
        have hmul := (le_div_iff₀ (by positivity : 0 < 2 * (|⟪rowVec X i, v⟫_ℝ| + 1))).mp hgap
        nlinarith
      linarith [(abs_lt.mp hbd).1]
  · intro i hp
    have hres := hfeas.2.2.2.2.1 i hp
    have hnew : residual X y (β + ε • v) i = residual X y β i - ε * ⟪rowVec X i, v⟫_ℝ := by
      simp only [residual_def, inner_add_right, real_inner_smul_right]; ring
    rw [hnew]
    by_cases hi : |residual X y β i| = Real.sqrt (2 * μ)
    · have hpos : residual X y β i = Real.sqrt (2 * μ) := by
        rcases (abs_eq hsqrt.le).mp hi with h | h <;> linarith
      have hv_eq : ⟪rowVec X i, v⟫_ℝ = -1 := by
        rw [hv_inner ⟨i, hi⟩]; simp only [σ, hpos, ↓reduceIte, hp]
      rw [hpos, hv_eq]; linarith
    · have hgt : Real.sqrt (2 * μ) < residual X y β i := by
        refine lt_of_le_of_ne hres fun heq ↦ hi ?_
        rw [← heq, abs_of_nonneg hsqrt.le]
      have hgap :
          ε ≤ (residual X y β i - Real.sqrt (2 * μ)) / (2 * (|⟪rowVec X i, v⟫_ℝ| + 1)) := by
        have h1 := hε_le i; dsimp only [gap] at h1
        rw [dite_eq_right_of_eq_false (eq_false hi)] at h1
        have hpos_r : 0 < residual X y β i := by linarith
        have h2 :
            |(|residual X y β i| - Real.sqrt (2 * μ))| = residual X y β i - Real.sqrt (2 * μ) := by
          rw [abs_of_pos hpos_r, abs_of_pos (by linarith)]
        rwa [h2] at h1
      have hbd : |ε * ⟪rowVec X i, v⟫_ℝ| < residual X y β i - Real.sqrt (2 * μ) := by
        rw [abs_mul, abs_of_pos hε_pos]
        have hmul := (le_div_iff₀ (by positivity : 0 < 2 * (|⟪rowVec X i, v⟫_ℝ| + 1))).mp hgap
        nlinarith
      linarith [(abs_lt.mp hbd).2]
  · intro i hm hp
    have hres := hfeas.2.2.2.2.2 i hm hp
    have hnew : residual X y (β + ε • v) i = residual X y β i - ε * ⟪rowVec X i, v⟫_ℝ := by
      simp only [residual_def, inner_add_right, real_inner_smul_right]; ring
    rw [hnew]
    by_cases hi : |residual X y β i| = Real.sqrt (2 * μ)
    · have hgap : ε ≤ Real.sqrt (2 * μ) := by simpa [gap, hi] using hε_le i
      rcases (abs_eq hsqrt.le).mp hi with hpos | hneg
      · have hp1 : zPlus i ≠ 1 := by linarith
        have hv_eq : ⟪rowVec X i, v⟫_ℝ = 1 := by
          rw [hv_inner ⟨i, hi⟩]; simp only [σ, hpos, ↓reduceIte, hp1]
        rw [hpos, hv_eq, mul_one, abs_lt]; constructor <;> linarith
      · have hnot_pos : residual X y β i ≠ Real.sqrt (2 * μ) := by linarith
        have hm1 : zMinus i ≠ 1 := by linarith
        have hv_eq : ⟪rowVec X i, v⟫_ℝ = -1 := by
          rw [hv_inner ⟨i, hi⟩]; simp only [σ, hnot_pos, ↓reduceIte, hm1]
        rw [hneg, hv_eq, mul_neg, mul_one, sub_neg_eq_add, abs_lt]
        constructor <;> linarith
    · have hlt : |residual X y β i| < Real.sqrt (2 * μ) := lt_of_le_of_ne hres hi
      have hgap :
          ε ≤ (Real.sqrt (2 * μ) - |residual X y β i|) / (2 * (|⟪rowVec X i, v⟫_ℝ| + 1)) := by
        have h1 := hε_le i; dsimp only [gap] at h1
        rw [dite_eq_right_of_eq_false (eq_false hi)] at h1
        have h2 : |(|residual X y β i| - Real.sqrt (2 * μ))| =
            Real.sqrt (2 * μ) - |residual X y β i| := by
          rw [abs_of_neg (by linarith)]; ring
        rwa [h2] at h1
      have hbd : |ε * ⟪rowVec X i, v⟫_ℝ| < Real.sqrt (2 * μ) - |residual X y β i| := by
        rw [abs_mul, abs_of_pos hε_pos]
        have hmul := (le_div_iff₀ (by positivity : 0 < 2 * (|⟪rowVec X i, v⟫_ℝ| + 1))).mp hgap
        nlinarith
      rw [abs_lt]; constructor <;> linarith [(abs_le.mp hres).1, (abs_le.mp hres).2,
        (abs_lt.mp hbd).1, (abs_lt.mp hbd).2,
        neg_le_abs (residual X y β i), le_abs_self (residual X y β i)]

/-- Under affine general position of the threshold hyperplanes (`μ > 0`), the number of feasible
threshold sign patterns `(zMinus, zPlus)` is at most the number of full-dimensional regions of
`thresholdArr X y μ`, hence bounded by `∑ k ∈ Finset.range (p + 1), (2 * n).choose k` and
`(2 * n + 1) ^ p`. -/
theorem card_generalPosition_thresholdPatterns_le {n p : ℕ}
    {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hgp : IsThresholdGeneralPosition X y μ) :
    let P := {zp : (Fin n → ℝ) × (Fin n → ℝ) //
      ∃ β : EuclideanSpace ℝ (Fin p), IsThresholdPatternFeasible X y μ β zp.1 zp.2}
    let _ : Finite P :=
      Finite.of_injective (f := fun q : P ↦
        (fun i ↦ decide (q.1.1 i = 1), fun i ↦ decide (q.1.2 i = 1))) fun q₁ q₂ h ↦ by
        apply Subtype.ext; obtain ⟨_, h1⟩ := q₁.2; obtain ⟨_, h2⟩ := q₂.2
        ext i <;> [have h' := congrFun (congrArg Prod.fst h) i;
          have h' := congrFun (congrArg Prod.snd h) i]
        · rcases h1.1 i with hm1 | hm1 <;> rcases h2.1 i with hm2 | hm2 <;> simp_all
        · rcases h1.2.1 i with hp1 | hp1 <;> rcases h2.2.1 i with hp2 | hp2 <;> simp_all
    let _ : Fintype P := Fintype.ofFinite P
    Fintype.card P ≤ Fintype.card (FaceOfDim (thresholdArr X y μ) p) ∧
      Fintype.card P ≤ ∑ k ∈ Finset.range (p + 1), (2 * n).choose k ∧
      Fintype.card P ≤ (2 * n + 1) ^ p := by
  classical
  intro P _ _
  let witness : ∀ q : P,
      {β : EuclideanSpace ℝ (Fin p) // IsStrictThresholdWitness X y μ β q.1.1 q.1.2} := fun q ↦
    let hβ := exists_strictWitness_of_linearIndependent_active hμ q.2.choose_spec (hgp q.2.choose)
    ⟨hβ.choose, hβ.choose_spec⟩
  let φ : P → FaceOfDim (thresholdArr X y μ) p := fun q ↦
    ⟨faceAt (thresholdArr X y μ) (witness q).1,
      (faceDim_faceAt_of_mem_complement (thresholdArr X y μ)
        ((witness q).2.mem_complement hμ)).trans (by simp)⟩
  have hφ_inj : Function.Injective φ := fun q₁ q₂ hEq ↦ by
    obtain ⟨h1, h2⟩ := thresholdArr_pattern_eq_of_faceAt_eq (witness q₁).2 (witness q₂).2
      (congrArg Subtype.val hEq)
    exact Subtype.ext (Prod.ext h1 h2)
  have hcard1 : Fintype.card P ≤ Fintype.card (FaceOfDim (thresholdArr X y μ) p) :=
    Fintype.card_le_of_injective φ hφ_inj
  exact ⟨hcard1, hcard1.trans (card_faceOfDim_thresholdArr_le X y μ),
    hcard1.trans (card_faceOfDim_thresholdArr_le_pow X y μ)⟩

attribute [nolint defsWithUnderscore] IsCentralGeneralPosition IsStrictThresholdWitness
  IsThresholdGeneralPosition IsThresholdPatternFeasible centralArr centralArrOfMatrix
  erratum3Lin thresholdArr

end Papers.arxiv_2604_11584
