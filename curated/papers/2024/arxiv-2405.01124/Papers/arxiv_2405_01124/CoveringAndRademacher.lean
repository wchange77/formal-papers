module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Waida, Kimihiro Yamazaki, Atsushi
   Tokuhisa, Mutsuyo Wada, Yuichiro Wada, "Investigating Self-Supervised Image Denoising with
   Denaturation", arXiv:2405.01124 (v1), https://arxiv.org/abs/2405.01124. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01124.Defs
public import PaperLib.Probability.EmpiricalProcess.Generalization

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Uniform Loss Bounds, Lipschitz Covering Numbers, and Rademacher Complexity Evaluations

Formalizes the uniform squared-loss bound over the coordinatewise Lipschitz hypothesis class,
the Kolmogorov--Tikhomirov uniform covering number and Dudley entropy integral bound for bounded
Lipschitz functions on $[0, 1]$, the $O(N^{-1/2})$ empirical and population Rademacher complexity
bounds for norm and inner-product evaluations (proved under standard Lean axioms), and
statement-discrepancy counterexamples from Hiroki Waida, Kimihiro Yamazaki, Atsushi Tokuhisa,
Mutsuyo Wada, and Yuichiro Wada, *"Investigating Self-Supervised Image Denoising with
Denaturation"* (`arXiv:2405.01124v1`, CC BY 4.0).

## Main declarations

- `Papers.arxiv_2405_01124.lipschitzModelClass_coord_abs_le`,
  `Papers.arxiv_2405_01124.lipschitzModelClass_norm_le`,
  `Papers.arxiv_2405_01124.uniform_boundedness_sharp`: sharp coordinate, Euclidean norm, and
  squared-loss upper bounds over `lipschitzModelClass d L`.
- `Papers.arxiv_2405_01124.counterexample_lem1_missing_cross_term`,
  `Papers.arxiv_2405_01124.counterexample_lem5_unbounded`: concrete counterexamples for the
  un-repaired uniform squared-loss display and unanchored $1$-Lipschitz Rademacher supremum.
- `Papers.arxiv_2405_01124.boundedLipschitzIcc`,
  `Papers.arxiv_2405_01124.hasCountablePointwiseDense_boundedLipschitzIcc`,
  `Papers.arxiv_2405_01124.supCoveringNumber_boundedLipschitzIcc_le`,
  `Papers.arxiv_2405_01124.empiricalRademacherComplexity_boundedLipschitzIcc_le`:
  pointwise separability, explicit grid covering number, and $O(N^{-1/2})$ Dudley chaining bound
  for uniformly bounded Lipschitz functions supported on $[0, 1]$.
- `Papers.arxiv_2405_01124.rademacher_complexity_norm_eval`,
  `Papers.arxiv_2405_01124.population_rademacher_complexity_norm_eval`,
  `Papers.arxiv_2405_01124.rademacher_complexity_inner_eval`,
  `Papers.arxiv_2405_01124.population_rademacher_complexity_inner_eval`: $O(N^{-1/2})$ empirical
  and population Rademacher complexity bounds for $t \mapsto \|f(\bm{u}_0, t)\|_2$ and
  $(t, \bm{v}) \mapsto \langle f(\bm{u}_0, t), \bm{v} \rangle$.

## Source correspondence

- Appendix A.2: `lipschitzModelClass_coord_abs_le`,
  `lipschitzModelClass_norm_le`, `uniform_boundedness_sharp`,
  `counterexample_lem1_missing_cross_term`.
- Appendix A.4: `counterexample_lem5_unbounded`,
  `boundedLipschitzIcc`, `hasCountablePointwiseDense_boundedLipschitzIcc`,
  `supCoveringNumber_boundedLipschitzIcc_le`,
  `empiricalRademacherComplexity_boundedLipschitzIcc_le`.
- Appendix A.2 & A.4:
  `rademacher_complexity_norm_eval`, `population_rademacher_complexity_norm_eval`,
  `rademacher_complexity_inner_eval`, `population_rademacher_complexity_inner_eval`.

## Formalization notes

- In `arXiv:2405.01124v1`, Lemma 1 (`\label{lem:uniform boundedness}`, line 1490) displays
  $L^2(B_1^2 + 1) + B_2^2$ while its proof (line 1507) derives $(L\sqrt{B_1^2 + 1} + B_2)^2$, and
  coordinatewise $L$-Lipschitzness of $f_1, \dots, f_d$ introduces an additional $\sqrt{d}$ factor
  in $\|f(\bm{u}, t)\|_2$ (`counterexample_lem1_missing_cross_term`, `uniform_boundedness_sharp`).
- In `arXiv:2405.01124v1`, Lemma 5 (`\label{citelem:von lemma}`, lines 1767--1776) omits a uniform
  envelope or basepoint condition on $\widetilde{\mathcal{G}}$, allowing constant shifts with
  unbounded Rademacher supremum (`counterexample_lem5_unbounded`); Lemmas 3 and 4 hold because
  $f(\bm{0}, 0) = \bm{0}$ makes the induced classes uniformly bounded (`boundedLipschitzIcc`).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_01124

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Uniform Loss Bounds and Counterexamples -/

section UniformBoundedness

/-- Each coordinate of $f(\bm{u}, t)$ for $f \in \mathrm{lipschitzModelClass}\,d\,L$ with
$\bm{u} \in [0, 1]^d$, $\|\bm{u}\|_2 \le B_1$, and $t \in [0, 1]$ has magnitude at most
$L \sqrt{B_1^2 + 1}$. -/
theorem lipschitzModelClass_coord_abs_le {d : ℕ} {L B₁ : ℝ} (hL : 0 ≤ L)
    {f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : f ∈ lipschitzModelClass d L) {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ EuclideanSpace.unitCube d)
    (huB₁ : ‖u‖ ≤ B₁) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (k : Fin d) :
    |f u t k| ≤ L * √(B₁ ^ 2 + 1) := by
  rw [lipschitzModelClass_def] at hf
  have hstep := hf.2 k u hu 0 (EuclideanSpace.zero_mem_unitCube d) t ht 0 ⟨le_rfl, zero_le_one⟩
  rw [hf.1, PiLp.zero_apply, sub_zero, sub_zero, sub_zero] at hstep
  refine hstep.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (add_le_add
    (pow_le_pow_left₀ (norm_nonneg u) huB₁ 2) ?_)) hL)
  rw [sq_abs]; nlinarith [ht.1, ht.2]

/-- Sharp Euclidean norm bound $\|f(\bm{u}, t)\|_2 \le L \sqrt{d(B_1^2 + 1)}$ for
$f \in \mathrm{lipschitzModelClass}\,d\,L$ on $[0, 1]^d \times [0, 1]$ with
$\|\bm{u}\|_2 \le B_1$. -/
theorem lipschitzModelClass_norm_le {d : ℕ} {L B₁ : ℝ} (hL : 0 ≤ L)
    {f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : f ∈ lipschitzModelClass d L) {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ EuclideanSpace.unitCube d)
    (huB₁ : ‖u‖ ≤ B₁) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖f u t‖ ≤ L * √((d : ℝ) * (B₁ ^ 2 + 1)) := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (mul_nonneg hL (Real.sqrt_nonneg _))]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ k : Fin d, ‖f u t k‖ ^ 2
      ≤ ∑ _k : Fin d, (L * √(B₁ ^ 2 + 1)) ^ 2 := Finset.sum_le_sum fun k _ ↦ by
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (lipschitzModelClass_coord_abs_le hL hf hu huB₁ ht k) 2
    _ = (d : ℝ) * (L * √(B₁ ^ 2 + 1)) ^ 2 := by simp
    _ = (L * √((d : ℝ) * (B₁ ^ 2 + 1))) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring

/-- Sharp squared-loss bound $\|f(\bm{u}, t) - \bm{v}\|_2^2 \le (L \sqrt{d(B_1^2 + 1)} + B_2)^2$
for $f \in \mathrm{lipschitzModelClass}\,d\,L$, $\bm{u} \in [0, 1]^d$ with $\|\bm{u}\|_2 \le B_1$,
$t \in [0, 1]$, and $\|\bm{v}\|_2 \le B_2$. -/
theorem uniform_boundedness_sharp {d : ℕ} {L B₁ B₂ : ℝ} (hL : 0 ≤ L)
    {f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : f ∈ lipschitzModelClass d L) {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ EuclideanSpace.unitCube d)
    (huB₁ : ‖u‖ ≤ B₁) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ ≤ B₂) :
    ‖f u t - v‖ ^ 2 ≤ (L * √((d : ℝ) * (B₁ ^ 2 + 1)) + B₂) ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _)
    ((norm_sub_le (f u t) v).trans (add_le_add (lipschitzModelClass_norm_le hL hf hu huB₁ ht) hv))
    2

/-- Counterexamples for the un-repaired squared-loss formulas:
(1) for $d = 1$, $L = 1$, $B_1 = 1$, $B_2 = 1$, $f(\bm{u}, t) = \bm{u}$ in
`lipschitzModelClass 1 1` achieves $\|f(\bm{u}, t) - \bm{v}\|_2^2 = 4 > 3 =
L^2(B_1^2 + 1) + B_2^2$ on $[0, 1]^1 \times (0, 1]$;
(2) for $d = 2$, $L = 1$, $B_1 = \sqrt{2}$, $B_2 = 0$, $f_k(\bm{u}, t) = (u_0 + u_1 + t)/\sqrt{3}$
in `lipschitzModelClass 2 1` achieves $\|f(\bm{u}, t) - \bm{v}\|_2^2 = 6 > 3 =
\mathrm{uniformLossRadius}\,1\,(\sqrt{2})\,0$. -/
theorem counterexample_lem1_missing_cross_term :
    (∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
        (u v : EuclideanSpace ℝ (Fin 1)) (t : ℝ),
      f ∈ lipschitzModelClass 1 1 ∧ u ∈ EuclideanSpace.unitCube 1 ∧ ‖u‖ ≤ 1 ∧
        t ∈ Ioc (0 : ℝ) 1 ∧ ‖v‖ ≤ 1 ∧ ‖f u t - v‖ ^ 2 = 4 ∧
        (1 : ℝ) ^ 2 * ((1 : ℝ) ^ 2 + 1) + (1 : ℝ) ^ 2 < ‖f u t - v‖ ^ 2) ∧
    (∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
        (u v : EuclideanSpace ℝ (Fin 2)) (t : ℝ),
      f ∈ lipschitzModelClass 2 1 ∧ u ∈ EuclideanSpace.unitCube 2 ∧ ‖u‖ ≤ √2 ∧
        t ∈ Ioc (0 : ℝ) 1 ∧ ‖v‖ ≤ 0 ∧ ‖f u t - v‖ ^ 2 = 6 ∧
        uniformLossRadius 1 (√2) 0 < ‖f u t - v‖ ^ 2) := by
  refine ⟨?_, ?_⟩
  · let f : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) := fun u _ ↦ u
    let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    let v : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (-1 : ℝ)
    have hsq4 : ‖f u 1 - v‖ ^ 2 = 4 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Fin.sum_univ_one]
      simp only [f, u, v, PiLp.sub_apply, sub_neg_eq_add, Real.norm_eq_abs]; norm_num
    refine ⟨f, u, v, 1, ?_, EuclideanSpace.mem_unitCube_iff.mpr fun _ ↦ ⟨zero_le_one, le_rfl⟩,
      ?_, ⟨zero_lt_one, le_rfl⟩, ?_, hsq4, by rw [hsq4]; norm_num⟩
    · rw [lipschitzModelClass_def]
      refine ⟨rfl, fun k u₁ _ u₂ _ t₁ _ t₂ _ ↦ ?_⟩
      rw [one_mul, ← Real.sqrt_sq (abs_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Fin.sum_univ_one]
      fin_cases k
      simp only [Fin.zero_eta, PiLp.sub_apply, Real.norm_eq_abs]
      linarith [sq_nonneg |t₁ - t₂|]
    · rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [u]
    · rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [v]
  · let f : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun u t ↦ WithLp.toLp 2 fun _ ↦ (u 0 + u 1 + t) / √3
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    have hsq6 : ‖f u 1 - (0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 6 := by
      rw [sub_zero, EuclideanSpace.norm_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_two]
      simp only [f, u, Real.norm_eq_abs, sq_abs]
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    refine ⟨f, u, 0, 1, ?_, EuclideanSpace.mem_unitCube_iff.mpr fun _ ↦ ⟨zero_le_one, le_rfl⟩,
      ?_, ⟨zero_lt_one, le_rfl⟩, by simp, hsq6, ?_⟩
    · rw [lipschitzModelClass_def]
      refine ⟨by ext i; simp [f], fun k u₁ _ u₂ _ t₁ _ t₂ _ ↦ ?_⟩
      have hdiff : f u₁ t₁ k - f u₂ t₂ k =
          ((u₁ 0 - u₂ 0) + (u₁ 1 - u₂ 1) + (t₁ - t₂)) / √3 := by simp only [f]; ring
      rw [one_mul, hdiff, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)),
        div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)),
        ← Real.sqrt_mul (by positivity : 0 ≤ ‖u₁ - u₂‖ ^ 2 + |t₁ - t₂| ^ 2),
        ← Real.sqrt_sq (abs_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg ((u₁ 0 - u₂ 0) - (u₁ 1 - u₂ 1)),
        sq_nonneg ((u₁ 1 - u₂ 1) - (t₁ - t₂)), sq_nonneg ((t₁ - t₂) - (u₁ 0 - u₂ 0))]
    · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      refine Real.sqrt_le_sqrt ?_; simp only [u, Real.norm_eq_abs]; norm_num
    · rw [uniformLossRadius_def, hsq6, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), add_zero,
        one_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 + 1)]
      norm_num

end UniformBoundedness

/-! ### Counterexample for Unanchored $1$-Lipschitz Classes on $[0, 1]$ -/

section UnboundedLipschitzCounterexample

/-- Without a uniform envelope bound or basepoint anchor, the set of Rademacher sample averages of
all $1$-Lipschitz functions on $[0, 1]$ is unbounded above at `N = 1`, and finite two-element
subclasses achieve arbitrarily large `empiricalRademacherComplexity`. -/
theorem counterexample_lem5_unbounded (x : Fin 1 → ℝ) :
    let 𝒢₁ : Set (ℝ → ℝ) :=
      {g | ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |g s - g t| ≤ |s - t|}
    ¬ BddAbove ((fun g : ℝ → ℝ ↦
        (Fintype.card (Fin 1) : ℝ)⁻¹ * ∑ i : Fin 1, (((1 : ℤˣ) : ℤ) : ℝ) * g (x i)) '' 𝒢₁) ∧
      ∀ C : ℝ, ∃ 𝒢 ⊆ 𝒢₁, 𝒢.Finite ∧ C < empiricalRademacherComplexity 𝒢 x := by
  intro 𝒢₁
  have hconst : ∀ c : ℝ, (fun _ : ℝ ↦ c) ∈ 𝒢₁ := fun _ _ _ _ _ ↦ by simp
  refine ⟨fun ⟨B, hB⟩ ↦ ?_, fun C ↦ ?_⟩
  · have hle : B + 1 ≤ B := by simpa using hB ⟨fun _ ↦ B + 1, hconst (B + 1), rfl⟩
    linarith
  · classical
    let K : ℝ := max C 0 + 1
    let S : Finset (ℝ → ℝ) := {fun _ ↦ K, fun _ ↦ -K}
    refine ⟨(S : Set (ℝ → ℝ)), fun g hg ↦ ?_, S.finite_toSet, ?_⟩
    · simp only [S, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff] at hg
      rcases hg with rfl | rfl <;> exact hconst _
    · let _ := Classical.decEq (Fin 1)
      rw [empiricalRademacherComplexity_def]
      let e : ℤˣ ≃ (Fin 1 → ℤˣ) := (Equiv.funUnique (Fin 1) ℤˣ).symm
      let rad (u : ℤˣ) (f : ℝ → ℝ) : ℝ :=
        (Fintype.card (Fin 1) : ℝ)⁻¹ * ∑ i : Fin 1, ((e u i : ℤ) : ℝ) * f (x i)
      rw [← Fintype.expect_equiv e (fun u ↦ sSup (rad u '' (S : Set (ℝ → ℝ)))) _ (fun _ ↦ rfl),
        Fintype.expect_eq_sum_div_card]
      have hsup_ge : ∀ u : ℤˣ, K ≤ sSup (rad u '' (S : Set (ℝ → ℝ))) := fun u ↦ by
        have hbdd := ((S.finite_toSet).image (rad u)).bddAbove
        rcases Int.units_eq_one_or u with rfl | rfl
        · exact (le_csSup hbdd ⟨fun _ ↦ K, by simp [S], rfl⟩).trans' (by simp [rad, e])
        · exact (le_csSup hbdd ⟨fun _ ↦ -K, by simp [S], rfl⟩).trans' (by simp [rad, e])
      have hsum : 2 * K ≤ ∑ u : ℤˣ, sSup (rad u '' (S : Set (ℝ → ℝ))) :=
        (by rw [show (Finset.univ : Finset ℤˣ) = {1, -1} from rfl, Finset.sum_pair (by decide)];
            ring : 2 * K = ∑ _u : ℤˣ, K).trans_le (Finset.sum_le_sum fun u _ ↦ hsup_ge u)
      have hcard : (Fintype.card ℤˣ : ℝ) = 2 := by
        exact_mod_cast (show Fintype.card ℤˣ = 2 by decide)
      have hdiv : K ≤ (∑ u : ℤˣ, sSup (rad u '' (S : Set (ℝ → ℝ)))) / (Fintype.card ℤˣ : ℝ) := by
        rw [hcard]; linarith
      exact (lt_of_le_of_lt (le_max_left C 0) (by dsimp [K]; linarith)).trans_le hdiv

end UnboundedLipschitzCounterexample

/-! ### Separability, Covering Numbers, and Dudley Chaining on $[0, 1]$ -/

section BoundedLipschitzCovering

/-- Real-valued functions supported on $[0, 1]$ that are uniformly bounded by $M$ and
$L'$-Lipschitz on $[0, 1]$. -/
def boundedLipschitzIcc (L' M : ℝ) : Set (ℝ → ℝ) :=
  {g | (∀ t ∉ Icc (0 : ℝ) 1, g t = 0) ∧ (∀ t ∈ Icc (0 : ℝ) 1, |g t| ≤ M) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |g s - g t| ≤ L' * |s - t|}

/-- Definitional expansion of `boundedLipschitzIcc`. -/
theorem boundedLipschitzIcc_def (L' M : ℝ) :
    boundedLipschitzIcc L' M =
      {g | (∀ t ∉ Icc (0 : ℝ) 1, g t = 0) ∧ (∀ t ∈ Icc (0 : ℝ) 1, |g t| ≤ M) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |g s - g t| ≤ L' * |s - t|} := by rfl

@[simp]
theorem mem_boundedLipschitzIcc_iff {L' M : ℝ} {g : ℝ → ℝ} :
    g ∈ boundedLipschitzIcc L' M ↔
      (∀ t ∉ Icc (0 : ℝ) 1, g t = 0) ∧ (∀ t ∈ Icc (0 : ℝ) 1, |g t| ≤ M) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |g s - g t| ≤ L' * |s - t| := by rfl

/-- The zero function belongs to `boundedLipschitzIcc L' M` when $0 \le L'$ and $0 \le M$. -/
theorem zero_mem_boundedLipschitzIcc {L' M : ℝ} (hL' : 0 ≤ L') (hM : 0 ≤ M) :
    (0 : ℝ → ℝ) ∈ boundedLipschitzIcc L' M :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ by simpa using hM,
    fun _ _ _ _ ↦ by simpa using mul_nonneg hL' (abs_nonneg _)⟩

/-- Pointwise separability (`HasCountablePointwiseDense`) of `boundedLipschitzIcc L' M` via
second-countability of $C([0, 1], \mathbb{R})$ extended by zero outside $[0, 1]$. -/
theorem hasCountablePointwiseDense_boundedLipschitzIcc (L' M : ℝ) :
    HasCountablePointwiseDense (boundedLipschitzIcc L' M) := by
  classical
  rcases lt_or_ge L' 0 with hL_neg | hL_nn
  · have hemp : boundedLipschitzIcc L' M = ∅ := by
      ext g; simp only [mem_boundedLipschitzIcc_iff, mem_empty_iff_false, iff_false, not_and]
      intro _ _ hlip
      have h01 := hlip 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩
      linarith [abs_nonneg (g 0 - g 1), show L' * |(0 : ℝ) - 1| = L' by norm_num]
    rw [hemp]; exact hasCountablePointwiseDense_empty
  · let S : Set C(Icc (0 : ℝ) 1, ℝ) :=
      {h | (∀ x : Icc (0 : ℝ) 1, |h x| ≤ M) ∧
        ∀ x y : Icc (0 : ℝ) 1, |h x - h y| ≤ L' * |(x : ℝ) - (y : ℝ)|}
    let Φ : C(Icc (0 : ℝ) 1, ℝ) → ℝ → ℝ :=
      fun h t ↦ if ht : t ∈ Icc (0 : ℝ) 1 then h ⟨t, ht⟩ else 0
    have hcont : ∀ t : ℝ, Continuous (fun h : C(Icc (0 : ℝ) 1, ℝ) ↦ Φ h t) := fun t ↦ by
      by_cases ht : t ∈ Icc (0 : ℝ) 1
      · simpa only [Φ, ht, ↓reduceDIte] using continuous_eval_const (⟨t, ht⟩ : Icc (0 : ℝ) 1)
      · simpa only [Φ, ht, ↓reduceDIte] using continuous_const
    have himg : Φ '' S = boundedLipschitzIcc L' M := by
      ext g; refine ⟨?_, ?_⟩
      · rintro ⟨h, ⟨hbdd, hlip⟩, rfl⟩
        exact ⟨fun t ht ↦ by simp only [Φ, ht, ↓reduceDIte],
          fun t ht ↦ by simpa only [Φ, ht, ↓reduceDIte] using hbdd ⟨t, ht⟩,
          fun s hs t ht ↦ by simpa only [Φ, hs, ht, ↓reduceDIte] using hlip ⟨s, hs⟩ ⟨t, ht⟩⟩
      · rintro ⟨hzero, hbdd, hlip⟩
        have hglip : LipschitzWith (Real.toNNReal L') (fun x : Icc (0 : ℝ) 1 ↦ g x.1) :=
          lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ by
            rw [Real.coe_toNNReal L' hL_nn, Real.dist_eq, Subtype.dist_eq, Real.dist_eq]
            exact hlip x.1 x.2 y.1 y.2
        refine ⟨⟨fun x ↦ g x.1, hglip.continuous⟩,
          ⟨fun x ↦ hbdd x.1 x.2, fun x y ↦ hlip x.1 x.2 y.1 y.2⟩, ?_⟩
        ext t; by_cases ht : t ∈ Icc (0 : ℝ) 1
        · simp only [Φ, ht, ↓reduceDIte, ContinuousMap.coe_mk]
        · simp only [Φ, ht, ↓reduceDIte, hzero t ht]
    rw [← himg]; exact hasCountablePointwiseDense_image_of_continuous S Φ hcont

private lemma bin_midpoint_approx {K : ℕ} (hK : 0 < K) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let j : ℕ := min (Nat.floor ((K : ℝ) * t)) (K - 1)
    j < K ∧ ((j : ℝ) + 1 / 2) / (K : ℝ) ∈ Icc (0 : ℝ) 1 ∧
      |t - ((j : ℝ) + 1 / 2) / (K : ℝ)| ≤ 1 / (2 * (K : ℝ)) := by
  intro j
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have h2K_pos : (0 : ℝ) < 2 * K := mul_pos zero_lt_two hK_pos
  have hj_lt : j < K := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hK zero_lt_one)
  have hsub_cast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hK
  have hj_le : (j : ℝ) ≤ (K : ℝ) - 1 :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans_eq hsub_cast
  refine ⟨hj_lt, ⟨div_nonneg (by positivity) hK_pos.le,
    (div_le_one hK_pos).mpr (by linarith)⟩, ?_⟩
  have hKt_nn : 0 ≤ (K : ℝ) * t := mul_nonneg hK_pos.le ht.1
  rcases le_or_gt (Nat.floor ((K : ℝ) * t)) (K - 1) with hfl | hfl
  · have hj_eq : j = Nat.floor ((K : ℝ) * t) := min_eq_left hfl
    have hlo : (j : ℝ) ≤ (K : ℝ) * t := hj_eq ▸ Nat.floor_le hKt_nn
    have hhi : (K : ℝ) * t < (j : ℝ) + 1 := hj_eq ▸ Nat.lt_floor_add_one ((K : ℝ) * t)
    have hrew : t - ((j : ℝ) + 1 / 2) / (K : ℝ) =
        (2 * ((K : ℝ) * t) - (2 * (j : ℝ) + 1)) / (2 * (K : ℝ)) := by field_simp
    rw [hrew, abs_div, abs_of_pos h2K_pos]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) h2K_pos.le
  · have hj_eq : j = K - 1 := min_eq_right hfl.le
    have hKt_ge : (K : ℝ) ≤ (K : ℝ) * t :=
      (Nat.cast_le.mpr (show K ≤ Nat.floor ((K : ℝ) * t) by omega)).trans (Nat.floor_le hKt_nn)
    have ht1 : t = 1 := le_antisymm ht.2 ((le_mul_iff_one_le_right hK_pos).mp hKt_ge)
    have hj_cast : (j : ℝ) = (K : ℝ) - 1 := by rw [hj_eq, hsub_cast]
    have hdiff : t - ((j : ℝ) + 1 / 2) / (K : ℝ) = 1 / (2 * (K : ℝ)) := by
      rw [ht1, hj_cast]; field_simp; ring
    rw [hdiff, abs_of_pos (div_pos zero_lt_one h2K_pos)]

private lemma val_grid_approx {M ε : ℝ} (hε : 0 < ε) {y : ℝ} (hy : |y| ≤ M) :
    let V : ℕ := Nat.ceil (4 * M / ε) + 1
    let k : ℕ := Nat.floor (2 * (y + M) / ε)
    k < V ∧ |y - (-M + (k : ℝ) * (ε / 2))| ≤ ε / 2 := by
  intro V k
  have hy_bd := abs_le.mp hy
  let u : ℝ := 2 * (y + M) / ε
  have hu_nn : 0 ≤ u := div_nonneg (by linarith [hy_bd.1]) hε.le
  have hu_le : u ≤ 4 * M / ε := div_le_div_of_nonneg_right (by linarith [hy_bd.2]) hε.le
  have hk_le_u : (k : ℝ) ≤ u := Nat.floor_le hu_nn
  have hu_lt_k1 : u < (k : ℝ) + 1 := Nat.lt_floor_add_one u
  have hk_le_ceil : k ≤ Nat.ceil (4 * M / ε) := by
    exact_mod_cast hk_le_u.trans (hu_le.trans (Nat.le_ceil _))
  have hu_eq : u * (ε / 2) = y + M := by dsimp [u]; field_simp
  have h1 := (mul_le_mul_of_nonneg_right hk_le_u (by positivity)).trans_eq hu_eq
  have h2 := hu_eq.symm.le.trans (mul_le_mul_of_nonneg_right hu_lt_k1.le (by positivity))
  exact ⟨Nat.lt_succ_of_le hk_le_ceil, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- Kolmogorov--Tikhomirov uniform covering number upper bound for `boundedLipschitzIcc L' M` on
$[0, 1]$: for $L' > 0$, $M > 0$, and $\varepsilon > 0$,
$N_\infty(\varepsilon, \mathrm{boundedLipschitzIcc}\,L'\,M, [0, 1]) \le
(4 M / \varepsilon + 2)^{L' / \varepsilon + 2}$. -/
theorem supCoveringNumber_boundedLipschitzIcc_le {L' M ε : ℝ} (hL' : 0 < L') (hM : 0 < M)
    (hε : 0 < ε) :
    supCoveringNumber (Icc (0 : ℝ) 1) ε (boundedLipschitzIcc L' M) ≤
      ENNReal.ofReal ((4 * M / ε + 2) ^ (L' / ε + 2)) := by
  classical
  let K : ℕ := Nat.ceil (L' / ε) + 1
  let V : ℕ := Nat.ceil (4 * M / ε) + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  have hsub_cast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hK_pos
  let binOf (t : ℝ) : Fin K :=
    ⟨min (Nat.floor ((K : ℝ) * t)) (K - 1),
      lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hK_pos zero_lt_one)⟩
  let stepFn (w : Fin K → Fin V) (t : ℝ) : ℝ := -M + ((w (binOf t) : ℕ) : ℝ) * (ε / 2)
  let 𝒩 : Finset (ℝ → ℝ) := Finset.univ.image stepFn
  have hnet : IsSupNet (Icc (0 : ℝ) 1) ε (boundedLipschitzIcc L' M) 𝒩 := by
    rw [isSupNet_iff]; intro g hg
    let mid (j : Fin K) : ℝ := (((j : ℕ) : ℝ) + 1 / 2) / (K : ℝ)
    have hmid_mem : ∀ j : Fin K, mid j ∈ Icc (0 : ℝ) 1 := fun j ↦ by
      have hKp : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
      have hj1 : ((j : ℕ) : ℝ) ≤ (K : ℝ) - 1 :=
        (Nat.cast_le.mpr (Nat.le_sub_one_of_lt j.2)).trans_eq hsub_cast
      exact ⟨div_nonneg (by positivity) hKp.le, (div_le_one hKp).mpr (by linarith)⟩
    let w : Fin K → Fin V := fun j ↦
      ⟨Nat.floor (2 * (g (mid j) + M) / ε),
        (val_grid_approx hε (hg.2.1 (mid j) (hmid_mem j))).1⟩
    refine ⟨stepFn w, Finset.mem_image_of_mem _ (Finset.mem_univ w), fun t ht ↦ ?_⟩
    obtain ⟨_, _, hdist_t⟩ := bin_midpoint_approx hK_pos ht
    have hval := (val_grid_approx hε (hg.2.1 (mid (binOf t)) (hmid_mem (binOf t)))).2
    have hL_le_Kε : L' ≤ (K : ℝ) * ε := (div_le_iff₀ hε).mp
      ((Nat.le_ceil (L' / ε)).trans (by dsimp [K]; exact_mod_cast Nat.le_succ _))
    have hlip_err : |g t - g (mid (binOf t))| ≤ ε / 2 := by
      have hKp : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
      calc |g t - g (mid (binOf t))|
          ≤ L' * |t - mid (binOf t)| := hg.2.2 t ht (mid (binOf t)) (hmid_mem (binOf t))
        _ ≤ L' * (1 / (2 * (K : ℝ))) := mul_le_mul_of_nonneg_left hdist_t hL'.le
        _ ≤ ((K : ℝ) * ε) * (1 / (2 * (K : ℝ))) :=
            mul_le_mul_of_nonneg_right hL_le_Kε (by positivity)
        _ = ε / 2 := by field_simp
    exact (abs_sub_le (g t) (g (mid (binOf t))) (stepFn w t)).trans
      ((add_le_add hlip_err hval).trans_eq (add_halves ε))
  have hcard_nat : 𝒩.card ≤ V ^ K := Finset.card_image_le.trans_eq (by simp)
  have hV_le : (V : ℝ) ≤ 4 * M / ε + 2 := by
    dsimp [V]; push_cast
    linarith [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 4 * M / ε by positivity)]
  have hK_le : (K : ℝ) ≤ L' / ε + 2 := by
    dsimp [K]; push_cast
    linarith [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ L' / ε by positivity)]
  have hcard_real : (𝒩.card : ℝ) ≤ (4 * M / ε + 2) ^ (L' / ε + 2) :=
    (Nat.cast_le.mpr hcard_nat).trans (((Nat.cast_pow (V : ℕ) K).trans
      (Real.rpow_natCast (V : ℝ) K).symm).le.trans
      ((Real.rpow_le_rpow (Nat.cast_nonneg V) hV_le (Nat.cast_nonneg K)).trans
        (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_of_le (by positivity) one_le_two)
          hK_le)))
  calc (supCoveringNumber (Icc (0 : ℝ) 1) ε (boundedLipschitzIcc L' M) : ℝ≥0∞)
      ≤ ((𝒩.card : ℕ∞) : ℝ≥0∞) := ENat.toENNReal_mono hnet.supCoveringNumber_le_card
    _ = ENNReal.ofReal (𝒩.card : ℝ) := by simp [ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ((4 * M / ε + 2) ^ (L' / ε + 2)) := ENNReal.ofReal_le_ofReal hcard_real

private lemma log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * √x := by
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt hx.le] at h1; linarith

private lemma dudley_integrand_bdd_and_integrable {L' M : ℝ} (hL' : 0 < L') (hM : 0 < M) :
    let N : ℝ → ℝ := fun ε ↦ if 0 < ε then (4 * M / ε + 2) ^ (L' / ε + 2) else 1
    (∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → b < M → N b ≤ N a) ∧ (∀ ε ∈ Ioo 0 M, 1 ≤ N ε) ∧
      ∀ t ∈ Icc 0 M, IntervalIntegrable (fun ε ↦ √(Real.log (N ε))) volume t M := by
  intro N
  have hanti : ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → b < M → N b ≤ N a := fun a b ha hab _ ↦ by
    have hb : 0 < b := ha.trans_le hab
    simp only [N, ha, hb, ↓reduceIte]
    exact (Real.rpow_le_rpow (by positivity) (by gcongr) (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_of_le (by positivity) one_le_two)
        (by gcongr))
  have hge1 : ∀ ε ∈ Ioo 0 M, 1 ≤ N ε := fun ε hε ↦ by
    have hpos : 0 < ε := hε.1; simp only [N, hpos, ↓reduceIte]
    exact Real.one_le_rpow (le_add_of_nonneg_of_le (by positivity) one_le_two) (by positivity)
  refine ⟨hanti, hge1, ?_⟩
  let C₀ : ℝ := √(2 * (L' + 2 * M) * √(6 * M))
  have hdom_int : IntegrableOn (fun ε ↦ C₀ * ε ^ (-(3 / 4 : ℝ))) (Ioc 0 M) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hM.le).mp
      ((intervalIntegral.intervalIntegrable_rpow'
        (a := 0) (b := M) (by norm_num : (-1 : ℝ) < -(3 / 4))).const_mul C₀)
  have hcont_pos : ContinuousOn (fun ε ↦ √(Real.log ((4 * M / ε + 2) ^ (L' / ε + 2))))
      (Ioc 0 M) := by
    have hc1 : ContinuousOn (fun ε : ℝ ↦ 4 * M / ε + 2) (Ioc 0 M) :=
      ((continuousOn_const (s := Ioc 0 M)).div (continuousOn_id' (Ioc 0 M))
        fun _ hx ↦ hx.1.ne').add continuousOn_const
    have hc2 : ContinuousOn (fun ε : ℝ ↦ L' / ε + 2) (Ioc 0 M) :=
      ((continuousOn_const (s := Ioc 0 M)).div (continuousOn_id' (Ioc 0 M))
        fun _ hx ↦ hx.1.ne').add continuousOn_const
    have hcr := hc1.rpow hc2 fun _ hx ↦ Or.inl (by have := hx.1; positivity)
    exact Real.continuous_sqrt.comp_continuousOn (Real.continuousOn_log.comp hcr fun _ hx ↦ by
      have := hx.1; exact (Real.rpow_pos_of_pos (by positivity) _).ne')
  have haesm : AEStronglyMeasurable (fun ε ↦ √(Real.log (N ε))) (volume.restrict (Ioc 0 M)) := by
    refine (hcont_pos.aestronglyMeasurable measurableSet_Ioc).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ε hε
    simp only [N, hε.1, ↓reduceIte]
  have hIoc_int : IntegrableOn (fun ε ↦ √(Real.log (N ε))) (Ioc 0 M) volume := by
    refine hdom_int.mono' haesm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ε hε
    have hε_pos : 0 < ε := hε.1
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    simp only [N, hε_pos, ↓reduceIte]
    have h2_le : 2 ≤ 2 * M / ε := by rw [le_div_iff₀ hε_pos]; linarith [hε.2]
    have hb_le : 4 * M / ε + 2 ≤ 6 * M / ε := by
      have hring : 4 * M / ε + 2 * M / ε = 6 * M / ε := by ring
      linarith
    have he_le : L' / ε + 2 ≤ (L' + 2 * M) / ε := by
      have hring : L' / ε + 2 * M / ε = (L' + 2 * M) / ε := by ring
      linarith
    have hlog_bd : Real.log (4 * M / ε + 2) ≤ 2 * √(6 * M) * (√ε)⁻¹ :=
      (log_le_two_mul_sqrt (by positivity)).trans
        ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hb_le) zero_le_two).trans_eq
          (by rw [div_eq_mul_inv, Real.sqrt_mul (by positivity), Real.sqrt_inv]; ring))
    have hprod_bd : Real.log ((4 * M / ε + 2) ^ (L' / ε + 2)) ≤
        (2 * (L' + 2 * M) * √(6 * M)) * (ε⁻¹ * (√ε)⁻¹) := by
      rw [Real.log_rpow (by positivity) (L' / ε + 2)]
      exact (mul_le_mul he_le hlog_bd
        (Real.log_nonneg (le_add_of_nonneg_of_le (by positivity) one_le_two))
        (by positivity)).trans_eq (by rw [div_eq_mul_inv]; ring)
    have hrpow : √(ε⁻¹ * (√ε)⁻¹) = ε ^ (-(3 / 4 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_neg_one ε,
        ← Real.rpow_neg hε_pos.le, ← Real.rpow_add hε_pos, ← Real.rpow_mul hε_pos.le]
      norm_num
    exact (Real.sqrt_le_sqrt hprod_bd).trans_eq (by rw [Real.sqrt_mul (by positivity), hrpow])
  exact fun t ht ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2).mpr
    (hIoc_int.mono_set (Set.Ioc_subset_Ioc_left ht.1))

/-- Uniform $O(N^{-1/2})$ empirical Rademacher complexity bound for `boundedLipschitzIcc L' M` via
truncated Dudley chaining at scale $\delta = 0$. -/
theorem empiricalRademacherComplexity_boundedLipschitzIcc_le {L' M : ℝ} (hL' : 0 < L')
    (hM : 0 < M) :
    ∃ C > 0, ∀ {N : ℕ}, 1 ≤ N → ∀ τ : Fin N → ℝ, (∀ i, τ i ∈ Icc (0 : ℝ) 1) →
      empiricalRademacherComplexity (boundedLipschitzIcc L' M) τ ≤ C / √(N : ℝ) := by
  let Ncov : ℝ → ℝ := fun ε ↦ if 0 < ε then (4 * M / ε + 2) ^ (L' / ε + 2) else 1
  obtain ⟨hanti, hge1, hint⟩ := dudley_integrand_bdd_and_integrable hL' hM
  let I : ℝ := ∫ ε in (0 : ℝ)..M, √(Real.log (Ncov ε))
  have hI_nn : 0 ≤ I := intervalIntegral.integral_nonneg hM.le fun _ _ ↦ Real.sqrt_nonneg _
  refine ⟨12 * I + 1, by positivity, fun {N} hN τ hτ ↦ ?_⟩
  have hcov : ∀ ε ∈ Ioo 0 M,
      supCoveringNumber (Icc (0 : ℝ) 1) ε (boundedLipschitzIcc L' M) ≤
        ENNReal.ofReal (Ncov ε) := fun ε hε ↦ by
    have hp : 0 < ε := hε.1
    simpa only [Ncov, hp, ↓reduceIte] using supCoveringNumber_boundedLipschitzIcc_le hL' hM hp
  have hdud := empiricalRademacherComplexity_le_dudley_truncated
    (Nat.lt_of_lt_of_le zero_lt_one hN) hτ ⟨0, zero_mem_boundedLipschitzIcc hL'.le hM.le⟩
    (hasCountablePointwiseDense_boundedLipschitzIcc L' M) hM (fun _ hf _ hy ↦ hf.2.1 _ hy)
    hanti hge1 hcov le_rfl hM.le hint
  have hsqrt_pos : 0 < √(N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  calc empiricalRademacherComplexity (boundedLipschitzIcc L' M) τ
      ≤ 4 * 0 + (12 / √(N : ℝ)) * I := hdud
    _ = (12 * I) / √(N : ℝ) := by ring
    _ ≤ (12 * I + 1) / √(N : ℝ) := div_le_div_of_nonneg_right (by linarith) hsqrt_pos.le

end BoundedLipschitzCovering

/-! ### Empirical Rademacher Complexity Evaluations for Norm and Inner-Product Classes -/

section RademacherEvaluations

private lemma empiricalRademacherComplexity_le_of_on_Icc {ℱ : Set (ℝ → ℝ)} (L' M : ℝ) {N : ℕ}
    {τ : Fin N → ℝ} (hτ : ∀ i, τ i ∈ Icc (0 : ℝ) 1)
    (hbdd : ∀ g ∈ ℱ, ∀ t ∈ Icc (0 : ℝ) 1, |g t| ≤ M)
    (hlip : ∀ g ∈ ℱ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |g s - g t| ≤ L' * |s - t|) :
    empiricalRademacherComplexity ℱ τ ≤
      empiricalRademacherComplexity (boundedLipschitzIcc L' M) τ := by
  classical
  let cut : (ℝ → ℝ) → (ℝ → ℝ) := fun g t ↦ if t ∈ Icc (0 : ℝ) 1 then g t else 0
  have heq : empiricalRademacherComplexity ℱ τ = empiricalRademacherComplexity (cut '' ℱ) τ := by
    simp_rw [empiricalRademacherComplexity_def]
    refine Finset.expect_congr rfl fun ε _ ↦ congrArg sSup ?_
    ext r; simp only [mem_image, exists_exists_and_eq_and]
    refine exists_congr fun g ↦ and_congr_right fun _ ↦ ?_
    have hsum : ∑ i : Fin N, ((ε i : ℤ) : ℝ) * cut g (τ i) =
        ∑ i : Fin N, ((ε i : ℤ) : ℝ) * g (τ i) :=
      Finset.sum_congr rfl fun i _ ↦ by have hi := hτ i; simp only [cut, hi, ↓reduceIte]
    rw [hsum]
  have hsub : cut '' ℱ ⊆ boundedLipschitzIcc L' M := by
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨fun t ht ↦ by simp only [cut, ht, ↓reduceIte],
      fun t ht ↦ by simpa only [cut, ht, ↓reduceIte] using hbdd g hg t ht,
      fun s hs t ht ↦ by simpa only [cut, hs, ht, ↓reduceIte] using hlip g hg s hs t ht⟩
  exact heq ▸ empiricalRademacherComplexity_mono hsub ⟨M, fun h hh i ↦ hh.2.1 (τ i) (hτ i)⟩

private lemma bddAbove_rademacher_eval {ι : Type*} {N : ℕ} (S : Set ι) (φ : ι → Fin N → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ g ∈ S, ∀ i : Fin N, |φ g i| ≤ C) (σ : Fin N → ℤˣ) :
    BddAbove ((fun g ↦ (Fintype.card (Fin N) : ℝ)⁻¹ *
      ∑ i : Fin N, ((σ i : ℤ) : ℝ) * φ g i) '' S) := by
  refine ⟨C, ?_⟩; rintro _ ⟨g, hg, rfl⟩
  rcases Nat.eq_zero_or_pos N with rfl | hNp
  · simpa using hC
  · have hp : (0 : ℝ) < N := Nat.cast_pos.mpr hNp
    refine (le_abs_self _).trans ?_
    simp only [Fintype.card_fin]; rw [abs_mul, abs_of_pos (inv_pos.mpr hp)]
    calc (N : ℝ)⁻¹ * |∑ i : Fin N, ((σ i : ℤ) : ℝ) * φ g i|
        ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, |((σ i : ℤ) : ℝ) * φ g i| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hp.le)
      _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, C := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (inv_nonneg.mpr hp.le)
          rcases Int.units_eq_one_or (σ i) with h | h <;> simpa [h] using hbdd g hg i
      _ = C := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            inv_mul_cancel_left₀ hp.ne']

/-- Empirical Rademacher complexity bound for norm evaluations: for $d \in \mathbb{N}$ and
$L > 0$, there exists $C > 0$ independent of $N$, $\bm{u}_0$, and $\tau$ such that for all
$N \ge 1$, $\bm{u}_0 \in [0, 1]^d$, and $\tau : \mathrm{Fin}\,N \to [0, 1]$, the empirical
Rademacher complexity of
$\{t \mapsto \|f(\bm{u}_0, t)\|_2 \mid f \in \mathrm{lipschitzModelClass}\,d\,L\}$ on $\tau$ is
at most $C / \sqrt{N}$. -/
theorem rademacher_complexity_norm_eval {d : ℕ} {L : ℝ} (hL : 0 < L) :
    ∃ C > 0, ∀ {N : ℕ}, 1 ≤ N → ∀ {u₀ : EuclideanSpace ℝ (Fin d)},
      u₀ ∈ EuclideanSpace.unitCube d →
      ∀ τ : Fin N → ℝ, (∀ i, τ i ∈ Icc (0 : ℝ) 1) →
        empiricalRademacherComplexity
          {g : ℝ → ℝ | ∃ f ∈ lipschitzModelClass d L, g = fun t ↦ ‖f u₀ t‖} τ ≤
          C / √(N : ℝ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, one_pos, fun {N} _ {u₀} _ τ _ ↦ ?_⟩
    have heq : {g : ℝ → ℝ | ∃ f ∈ lipschitzModelClass 0 L, g = fun t ↦ ‖f u₀ t‖} =
        {(0 : ℝ → ℝ)} := by
      ext g
      simp only [mem_ofPred_eq, mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨f, _, rfl⟩
        ext t
        rw [EuclideanSpace.norm_eq]
        simp
      · rintro rfl
        exact ⟨0, zero_mem_lipschitzModelClass hL.le, by ext t; simp⟩
    rw [heq, empiricalRademacherComplexity_singleton]
    positivity
  · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    let L' : ℝ := L * √(d : ℝ)
    let M : ℝ := L * √((d : ℝ) * ((√(d : ℝ)) ^ 2 + 1))
    have hL'_pos : 0 < L' := mul_pos hL (Real.sqrt_pos.mpr hd_pos)
    obtain ⟨C, hC_pos, hC_bd⟩ := empiricalRademacherComplexity_boundedLipschitzIcc_le hL'_pos
      (show 0 < M from mul_pos hL (Real.sqrt_pos.mpr (by positivity)))
    refine ⟨C, hC_pos, fun {N} hN {u₀} hu₀ τ hτ ↦
      (empiricalRademacherComplexity_le_of_on_Icc L' M hτ ?_ ?_).trans (hC_bd hN τ hτ)⟩
    · rintro _ ⟨f, hf, rfl⟩ t ht
      rw [abs_norm]
      exact lipschitzModelClass_norm_le hL.le hf hu₀ (norm_le_sqrt_of_mem_unitCube hu₀) ht
    · rintro _ ⟨f, hf, rfl⟩ s hs t ht
      rw [lipschitzModelClass_def] at hf
      refine (abs_norm_sub_norm_le (f u₀ s) (f u₀ t)).trans ?_
      rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (mul_nonneg hL'_pos.le (abs_nonneg (s - t)))]
      refine Real.sqrt_le_sqrt ?_
      calc ∑ k : Fin d, ‖(f u₀ s - f u₀ t) k‖ ^ 2
          ≤ ∑ _k : Fin d, (L * |s - t|) ^ 2 := Finset.sum_le_sum fun k _ ↦ by
            rw [PiLp.sub_apply, Real.norm_eq_abs]
            have hk := hf.2 k u₀ hu₀ u₀ hu₀ s hs t ht
            rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_add,
              Real.sqrt_sq (abs_nonneg _)] at hk
            exact pow_le_pow_left₀ (abs_nonneg _) hk 2
        _ = (d : ℝ) * (L * |s - t|) ^ 2 := by simp
        _ = (L' * |s - t|) ^ 2 := by
            dsimp [L']; rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hd_pos.le]; ring

private lemma expect_fin_units_decEq {N : ℕ} (F : (Fin N → ℤˣ) → ℝ) :
    (let _ := Classical.decEq (Fin N); 𝔼 σ : Fin N → ℤˣ, F σ) = 𝔼 σ : Fin N → ℤˣ, F σ :=
  congrArg (fun s : Finset (Fin N → ℤˣ) ↦ s.expect F) (by ext; simp)

private lemma expect_sSup_coord_lipschitz_le {N : ℕ} {τ : Fin N → ℝ} {ℱ : Set (ℝ → ℝ)}
    (hℱ : ℱ.Nonempty) {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ g ∈ ℱ, ∀ i : Fin N, |g (τ i)| ≤ M)
    {B₂ : ℝ} (hB₂ : 0 ≤ B₂) {w : Fin N → ℝ} (hw : ∀ i, |w i| ≤ B₂) :
    (𝔼 σ : Fin N → ℤˣ, sSup ((fun g : ℝ → ℝ ↦
        (Fintype.card (Fin N) : ℝ)⁻¹ * ∑ i : Fin N, ((σ i : ℤ) : ℝ) * (w i * g (τ i))) '' ℱ)) ≤
      B₂ * empiricalRademacherComplexity ℱ τ := by
  classical
  let radW (σ : Fin N → ℤˣ) (h : ℝ → ℝ) : ℝ :=
    (Fintype.card (Fin N) : ℝ)⁻¹ * ∑ i : Fin N, ((σ i : ℤ) : ℝ) * (w i * h (τ i))
  have hinv_nn : 0 ≤ (Fintype.card (Fin N) : ℝ)⁻¹ := by positivity
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hex : ∀ σ : Fin N → ℤˣ, ∃ g ∈ ℱ, sSup (radW σ '' ℱ) - η < radW σ g := fun σ ↦ by
    obtain ⟨_, ⟨g, hg, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (hℱ.image _) (sub_lt_self _ hη)
    exact ⟨g, hg, hlt⟩
  choose g hg_mem hg_lt using hex
  let T₀ : Finset (Fin N → ℝ) := Finset.univ.image fun δ i ↦ g δ (τ i)
  have hT₀ : T₀.Nonempty := Finset.univ_nonempty.image _
  have hlhs : (𝔼 σ : Fin N → ℤˣ, sSup (radW σ '' ℱ)) - η ≤ (Fintype.card (Fin N) : ℝ)⁻¹ *
      𝔼 σ : Fin N → ℤˣ, T₀.sup' hT₀ fun t ↦ ∑ i : Fin N, ((σ i : ℤ) : ℝ) * (w i * t i) := by
    rw [← Finset.expect_const (s := (Finset.univ : Finset (Fin N → ℤˣ))) Finset.univ_nonempty η,
      ← Finset.expect_sub_distrib, Finset.mul_expect]
    exact Finset.expect_le_expect fun σ _ ↦ (hg_lt σ).le.trans (mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun t : Fin N → ℝ ↦ ∑ i : Fin N, ((σ i : ℤ) : ℝ) * (w i * t i))
        (Finset.mem_image_of_mem (fun δ i ↦ g δ (τ i)) (Finset.mem_univ σ))) hinv_nn)
  have hcontr := expect_sup'_sum_rademacher_lipschitz_le hT₀ hB₂ (fun i x ↦ w i * x)
    fun i a b ↦ by
      rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_right (hw i) (abs_nonneg _)
  have hrhs : (Fintype.card (Fin N) : ℝ)⁻¹ *
      (𝔼 σ : Fin N → ℤˣ, T₀.sup' hT₀ fun t ↦ ∑ i : Fin N, ((σ i : ℤ) : ℝ) * t i) ≤
      empiricalRademacherComplexity ℱ τ := by
    rw [empiricalRademacherComplexity_def, expect_fin_units_decEq, Finset.mul_expect]
    refine Finset.expect_le_expect fun σ _ ↦ ?_
    rw [Finset.mul₀_sup' hinv_nn _ T₀ hT₀]
    refine (Finset.sup'_le_iff hT₀ _).mpr fun t ht ↦ ?_
    obtain ⟨δ, _, rfl⟩ := Finset.mem_image.mp ht
    exact le_csSup (bddAbove_rademacher_eval ℱ (fun (h : ℝ → ℝ) i ↦ h (τ i)) hM hbdd σ)
      (mem_image_of_mem _ (hg_mem δ))
  have hmid := (mul_le_mul_of_nonneg_left hcontr hinv_nn).trans
    ((by ring : (Fintype.card (Fin N) : ℝ)⁻¹ *
        (B₂ * 𝔼 σ : Fin N → ℤˣ, T₀.sup' hT₀ fun t ↦ ∑ i : Fin N, ((σ i : ℤ) : ℝ) * t i) =
      B₂ * ((Fintype.card (Fin N) : ℝ)⁻¹ *
        𝔼 σ : Fin N → ℤˣ, T₀.sup' hT₀ fun t ↦ ∑ i : Fin N, ((σ i : ℤ) : ℝ) * t i)).trans_le
      (mul_le_mul_of_nonneg_left hrhs hB₂))
  linarith [hlhs.trans hmid]

/-- Empirical Rademacher complexity bound for inner-product evaluations: for $d \in \mathbb{N}$,
$L > 0$, and $B_2 \ge 0$, there exists $C > 0$ independent of $N$, $\bm{u}_0$, $\tau$, and
$\bm{v}$ such that for all $N \ge 1$, $\bm{u}_0 \in [0, 1]^d$,
$\tau : \mathrm{Fin}\,N \to [0, 1]$, and $\bm{v} : \mathrm{Fin}\,N \to \mathbb{R}^d$ with
$\|\bm{v}_i\|_2 \le B_2$, the empirical Rademacher complexity of
$\{(t, \bm{w}) \mapsto \langle f(\bm{u}_0, t), \bm{w} \rangle \mid
f \in \mathrm{lipschitzModelClass}\,d\,L\}$ on $i \mapsto (\tau_i, \bm{v}_i)$ is at most
$C / \sqrt{N}$. -/
theorem rademacher_complexity_inner_eval {d : ℕ} {L B₂ : ℝ} (hL : 0 < L) (hB₂ : 0 ≤ B₂) :
    ∃ C > 0, ∀ {N : ℕ}, 1 ≤ N → ∀ {u₀ : EuclideanSpace ℝ (Fin d)},
      u₀ ∈ EuclideanSpace.unitCube d →
      ∀ τ : Fin N → ℝ, (∀ i, τ i ∈ Icc (0 : ℝ) 1) →
      ∀ v : Fin N → EuclideanSpace ℝ (Fin d), (∀ i, ‖v i‖ ≤ B₂) →
        empiricalRademacherComplexity
          {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ |
            ∃ f ∈ lipschitzModelClass d L, g = fun p ↦ inner ℝ (f u₀ p.1) p.2}
          (fun i ↦ (τ i, v i)) ≤
          C / √(N : ℝ) := by
  rcases Nat.eq_zero_or_pos d with rfl | _hd
  · refine ⟨1, one_pos, fun {N} _ {u₀} _ τ _ v _ ↦ ?_⟩
    have heq :
        {g : ℝ × EuclideanSpace ℝ (Fin 0) → ℝ |
          ∃ f ∈ lipschitzModelClass 0 L, g = fun p ↦ inner ℝ (f u₀ p.1) p.2} =
        {(0 : ℝ × EuclideanSpace ℝ (Fin 0) → ℝ)} := by
      ext g
      simp only [mem_ofPred_eq, mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨f, _, rfl⟩
        ext p
        simp [PiLp.inner_apply]
      · rintro rfl
        exact ⟨0, zero_mem_lipschitzModelClass hL.le, by ext p; simp⟩
    rw [heq, empiricalRademacherComplexity_singleton]
    positivity
  · let M_coord : ℝ := L * √((√(d : ℝ)) ^ 2 + 1)
    have hMc_pos : 0 < M_coord := mul_pos hL (Real.sqrt_pos.mpr (by positivity))
    obtain ⟨C₀, hC₀_pos, hC₀_bd⟩ :=
      empiricalRademacherComplexity_boundedLipschitzIcc_le hL hMc_pos
    refine ⟨(d : ℝ) * B₂ * C₀ + 1, by positivity, fun {N} hN {u₀} hu₀ τ hτ v hv ↦ ?_⟩
    let 𝒢_in : Set (ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :=
      {g | ∃ f ∈ lipschitzModelClass d L, g = fun p ↦ inner ℝ (f u₀ p.1) p.2}
    let 𝒢_k (k : Fin d) : Set (ℝ → ℝ) :=
      {g | ∃ f ∈ lipschitzModelClass d L, g = fun t ↦ f u₀ t k}
    let radIn (σ : Fin N → ℤˣ) (g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
      (Fintype.card (Fin N) : ℝ)⁻¹ * ∑ i : Fin N, ((σ i : ℤ) : ℝ) * g (τ i, v i)
    let radK (k : Fin d) (σ : Fin N → ℤˣ) (g : ℝ → ℝ) : ℝ :=
      (Fintype.card (Fin N) : ℝ)⁻¹ * ∑ i : Fin N, ((σ i : ℤ) : ℝ) * (v i k * g (τ i))
    have h0_mem_F := zero_mem_lipschitzModelClass (d := d) hL.le
    have h𝒢k_ne : ∀ k : Fin d, (𝒢_k k).Nonempty := fun _ ↦ ⟨0, 0, h0_mem_F, rfl⟩
    have h𝒢k_bdd : ∀ k : Fin d, ∀ g ∈ 𝒢_k k, ∀ i : Fin N, |g (τ i)| ≤ M_coord := by
      rintro k _ ⟨f, hf, rfl⟩ i
      exact lipschitzModelClass_coord_abs_le hL.le hf hu₀ (norm_le_sqrt_of_mem_unitCube hu₀)
        (hτ i) k
    have h𝒢k_rad : ∀ k : Fin d,
        empiricalRademacherComplexity (𝒢_k k) τ ≤ C₀ / √(N : ℝ) := fun k ↦
      (empiricalRademacherComplexity_le_of_on_Icc L M_coord hτ
        (by rintro _ ⟨f, hf, rfl⟩ t ht
            exact lipschitzModelClass_coord_abs_le hL.le hf hu₀
              (norm_le_sqrt_of_mem_unitCube hu₀) ht k)
        (by rintro _ ⟨f, hf, rfl⟩ s hs t ht; rw [lipschitzModelClass_def] at hf
            have hk := hf.2 k u₀ hu₀ u₀ hu₀ s hs t ht
            rwa [sub_self, norm_zero, zero_pow two_ne_zero, zero_add,
              Real.sqrt_sq (abs_nonneg _)] at hk)).trans (hC₀_bd hN τ hτ)
    have hv_coord : ∀ i : Fin N, ∀ k : Fin d, |v i k| ≤ B₂ := fun i k ↦ by
      have hsq : |v i k| ^ 2 ≤ ‖v i‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          ← Real.norm_eq_abs]
        exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖v i j‖) (Finset.mem_univ k)
      exact ((Real.sqrt_sq (abs_nonneg _)).symm.trans_le
        (Real.sqrt_le_sqrt hsq)).trans ((Real.sqrt_sq (norm_nonneg _)).trans_le (hv i))
    have hpt_sup : ∀ σ : Fin N → ℤˣ,
        sSup (radIn σ '' 𝒢_in) ≤ ∑ k : Fin d, sSup (radK k σ '' 𝒢_k k) := fun σ ↦ by
      have hne_in : 𝒢_in.Nonempty := ⟨0, 0, h0_mem_F, by ext p; simp⟩
      refine csSup_le (hne_in.image _) ?_
      rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      have hin : ∀ i : Fin N,
          inner ℝ (f u₀ (τ i)) (v i) = ∑ k : Fin d, v i k * f u₀ (τ i) k :=
        fun i ↦ by simp [PiLp.inner_apply]
      have hsplit : radIn σ (fun p ↦ inner ℝ (f u₀ p.1) p.2) =
          ∑ k : Fin d, radK k σ (fun t ↦ f u₀ t k) := by
        dsimp only [radIn, radK]; simp_rw [hin]
        rw [show (∑ i : Fin N, ((σ i : ℤ) : ℝ) * ∑ k : Fin d, v i k * f u₀ (τ i) k) =
          ∑ k : Fin d, ∑ i : Fin N, ((σ i : ℤ) : ℝ) * (v i k * f u₀ (τ i) k) by
            simp_rw [Finset.mul_sum]; exact Finset.sum_comm, Finset.mul_sum]
      rw [hsplit]
      exact Finset.sum_le_sum fun k _ ↦ le_csSup (bddAbove_rademacher_eval (𝒢_k k)
        (fun (g : ℝ → ℝ) i ↦ v i k * g (τ i)) (mul_nonneg hB₂ hMc_pos.le) (fun g hg i ↦ by
          rw [abs_mul]
          exact mul_le_mul (hv_coord i k) (h𝒢k_bdd k g hg i) (abs_nonneg _) hB₂) σ)
        ⟨fun t ↦ f u₀ t k, ⟨f, hf, rfl⟩, rfl⟩
    have hsqrt_pos : 0 < √(N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
    rw [empiricalRademacherComplexity_def, expect_fin_units_decEq]
    calc (𝔼 σ : Fin N → ℤˣ, sSup (radIn σ '' 𝒢_in))
        ≤ 𝔼 σ : Fin N → ℤˣ, ∑ k : Fin d, sSup (radK k σ '' 𝒢_k k) :=
          Finset.expect_le_expect fun σ _ ↦ hpt_sup σ
      _ = ∑ k : Fin d, 𝔼 σ : Fin N → ℤˣ, sSup (radK k σ '' 𝒢_k k) := by
          rw [Finset.expect_sum_comm]
      _ ≤ ∑ k : Fin d, B₂ * empiricalRademacherComplexity (𝒢_k k) τ :=
          Finset.sum_le_sum fun k _ ↦ expect_sSup_coord_lipschitz_le (h𝒢k_ne k) hMc_pos.le
            (h𝒢k_bdd k) hB₂ (fun i ↦ hv_coord i k)
      _ ≤ ∑ _k : Fin d, B₂ * (C₀ / √(N : ℝ)) :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (h𝒢k_rad k) hB₂
      _ = ((d : ℝ) * B₂ * C₀) / √(N : ℝ) := by simp [mul_div_assoc, mul_assoc]
      _ ≤ ((d : ℝ) * B₂ * C₀ + 1) / √(N : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hsqrt_pos.le

private lemma populationRademacherComplexity_le_const_of_empirical {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {N : ℕ} {ℱ : Set (α → ℝ)} {B : ℝ} (hB : 0 ≤ B)
    (hemp : ∀ x : Fin N → α, empiricalRademacherComplexity ℱ x ≤ B) :
    populationRademacherComplexity (Fin N) P ℱ ≤ B := by
  rw [populationRademacherComplexity_def]
  by_cases hint : Integrable (fun x : Fin N → α ↦ empiricalRademacherComplexity ℱ x)
      (Measure.pi fun _ ↦ P)
  · calc ∫ x : Fin N → α, empiricalRademacherComplexity ℱ x ∂Measure.pi (fun _ ↦ P)
        ≤ ∫ _ : Fin N → α, B ∂Measure.pi (fun _ ↦ P) :=
          integral_mono hint (integrable_const B) hemp
      _ = B := by simp
  · rw [integral_undef hint]
    exact hB

/-- Population Rademacher complexity bound for norm evaluations: for $d \in \mathbb{N}$ and
$L > 0$, there exists $C > 0$ independent of $P_\tau$, $N$, $\bm{u}_0$, and $\tau$ such that for
all probability spaces $(\Omega_\tau, P_\tau)$, $N \ge 1$, $\bm{u}_0 \in [0, 1]^d$, and
$\tau : \Omega_\tau \to [0, 1]$, the population Rademacher complexity of
$\{\omega_2 \mapsto \|f(\bm{u}_0, \tau(\omega_2))\|_2 \mid f \in
\mathrm{lipschitzModelClass}\,d\,L\}$
under $P_\tau^{\otimes N}$ is at most $C / \sqrt{N}$. -/
theorem population_rademacher_complexity_norm_eval {d : ℕ} {L : ℝ} (hL : 0 < L) :
    ∃ C > 0, ∀ {Ω_τ : Type*} [MeasurableSpace Ω_τ] (P_τ : Measure Ω_τ) [IsProbabilityMeasure P_τ]
      {N : ℕ}, 1 ≤ N → ∀ {u₀ : EuclideanSpace ℝ (Fin d)},
      u₀ ∈ EuclideanSpace.unitCube d →
      ∀ {τ : Ω_τ → ℝ}, (∀ ω₂, τ ω₂ ∈ Icc (0 : ℝ) 1) →
        populationRademacherComplexity (Fin N) P_τ
          {g : Ω_τ → ℝ | ∃ f ∈ lipschitzModelClass d L, g = fun ω₂ ↦ ‖f u₀ (τ ω₂)‖} ≤
          C / √(N : ℝ) := by
  obtain ⟨C, hC_pos, hC_emp⟩ := rademacher_complexity_norm_eval hL
  refine ⟨C, hC_pos, fun {Ω_τ} _ P_τ _ {N} hN {u₀} hu₀ {τ} hτ ↦ ?_⟩
  refine populationRademacherComplexity_le_const_of_empirical P_τ (by positivity) fun x ↦ ?_
  let ℱ : Set (ℝ → ℝ) := {g | ∃ f ∈ lipschitzModelClass d L, g = fun t ↦ ‖f u₀ t‖}
  have hcomp :
      {g : Ω_τ → ℝ | ∃ f ∈ lipschitzModelClass d L, g = fun ω₂ ↦ ‖f u₀ (τ ω₂)‖} =
        (fun (g : ℝ → ℝ) ω₂ ↦ g (τ ω₂)) '' ℱ := by
    ext g
    simp only [ℱ, mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨fun t ↦ ‖f u₀ t‖, ⟨f, hf, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      exact ⟨f, hf, rfl⟩
  have hemp_eq :
      empiricalRademacherComplexity
          {g : Ω_τ → ℝ | ∃ f ∈ lipschitzModelClass d L, g = fun ω₂ ↦ ‖f u₀ (τ ω₂)‖} x =
        empiricalRademacherComplexity ℱ (fun i ↦ τ (x i)) := by
    rw [hcomp, empiricalRademacherComplexity_def, empiricalRademacherComplexity_def]
    refine Finset.expect_congr rfl fun σ _ ↦ congrArg sSup ?_
    rw [← image_comp]
    rfl
  rw [hemp_eq]
  exact hC_emp hN hu₀ (fun i ↦ τ (x i)) (fun i ↦ hτ (x i))

/-- Population Rademacher complexity bound for inner-product evaluations: for $d \in \mathbb{N}$,
$L > 0$, and $B_2 \ge 0$, there exists $C > 0$ independent of $P$, $N$, $\bm{u}_0$, $\tau$, and
$\bm{v}$ such that for all probability spaces $(\Omega, P)$, $N \ge 1$, $\bm{u}_0 \in [0, 1]^d$,
$\tau : \Omega \to [0, 1]$, and $\bm{v} : \Omega \to \mathbb{R}^d$ with
$\|\bm{v}(\omega)\|_2 \le B_2$, the population Rademacher complexity of
$\{\omega \mapsto \langle f(\bm{u}_0, \tau(\omega)), \bm{v}(\omega) \rangle \mid
f \in \mathrm{lipschitzModelClass}\,d\,L\}$ under $P^{\otimes N}$ is at most $C / \sqrt{N}$. -/
theorem population_rademacher_complexity_inner_eval {d : ℕ} {L B₂ : ℝ} (hL : 0 < L)
    (hB₂ : 0 ≤ B₂) :
    ∃ C > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {N : ℕ}, 1 ≤ N → ∀ {u₀ : EuclideanSpace ℝ (Fin d)},
      u₀ ∈ EuclideanSpace.unitCube d →
      ∀ {τ : Ω → ℝ}, (∀ ω, τ ω ∈ Icc (0 : ℝ) 1) →
      ∀ {v : Ω → EuclideanSpace ℝ (Fin d)}, (∀ ω, ‖v ω‖ ≤ B₂) →
        populationRademacherComplexity (Fin N) P
          {g : Ω → ℝ | ∃ f ∈ lipschitzModelClass d L, g = fun ω ↦ inner ℝ (f u₀ (τ ω)) (v ω)} ≤
          C / √(N : ℝ) := by
  obtain ⟨C, hC_pos, hC_emp⟩ := rademacher_complexity_inner_eval hL hB₂
  refine ⟨C, hC_pos, fun {Ω} _ P _ {N} hN {u₀} hu₀ {τ} hτ {v} hv ↦ ?_⟩
  refine populationRademacherComplexity_le_const_of_empirical P (by positivity) fun x ↦ ?_
  let ℱ : Set (ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :=
    {g | ∃ f ∈ lipschitzModelClass d L, g = fun p ↦ inner ℝ (f u₀ p.1) p.2}
  have hcomp :
      {g : Ω → ℝ | ∃ f ∈ lipschitzModelClass d L, g = fun ω ↦ inner ℝ (f u₀ (τ ω)) (v ω)} =
        (fun (g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) ω ↦ g (τ ω, v ω)) '' ℱ := by
    ext g
    simp only [ℱ, mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨fun p ↦ inner ℝ (f u₀ p.1) p.2, ⟨f, hf, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      exact ⟨f, hf, rfl⟩
  have hemp_eq :
      empiricalRademacherComplexity
          {g : Ω → ℝ | ∃ f ∈ lipschitzModelClass d L, g = fun ω ↦ inner ℝ (f u₀ (τ ω)) (v ω)} x =
        empiricalRademacherComplexity ℱ (fun i ↦ (τ (x i), v (x i))) := by
    rw [hcomp, empiricalRademacherComplexity_def, empiricalRademacherComplexity_def]
    refine Finset.expect_congr rfl fun σ _ ↦ congrArg sSup ?_
    rw [← image_comp]
    rfl
  rw [hemp_eq]
  exact hC_emp hN hu₀ (fun i ↦ τ (x i)) (fun i ↦ hτ (x i)) (fun i ↦ v (x i)) (fun i ↦ hv (x i))

end RademacherEvaluations

end Papers.arxiv_2405_01124
