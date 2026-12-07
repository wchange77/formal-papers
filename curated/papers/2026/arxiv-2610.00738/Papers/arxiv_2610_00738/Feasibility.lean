/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Don Li, "Q-MINO: A Minimal-Norm Method for
   Quantization-Aware Training", arXiv:2610.00738, https://arxiv.org/abs/2610.00738. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_00738.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# Inner-Loop Feasibility, Frank–Wolfe Well-Posedness, and Joint Non-Vacuity

Formalizes Lemma 3 (Inner Loop Feasibility, `ARXIVqmino.tex:248-250`) and establishes the
structural well-posedness of the warm-started Frank–Wolfe inner solver (compactness and convexity
of `𝒟_k`, LMO existence, iterate feasibility invariance, and exact-minimizer norm bound), plus a
non-degenerate 2D quantized proximal non-vacuity witness for the Section 2 and Section 3.1
standing hypotheses.

## Main declarations

* `Papers.arxiv_2610_00738.fallbackWeight_mem_alignmentDomain`: `e_M ∈ 𝒟_k` for all `k` and
  `ρ ≤ 1`.
* `Papers.arxiv_2610_00738.nonempty_alignmentDomain`: Lemma 3 (`ARXIVqmino.tex:248-250`).
* `Papers.arxiv_2610_00738.convex_alignmentDomain`, `isCompact_alignmentDomain`,
  `exists_innerLMO`, `innerFrankWolfeSeq_mem_alignmentDomain`, `exists_innerFrankWolfeSeq`:
  well-posedness and feasibility invariance of the Frank–Wolfe inner loop.
* `Papers.arxiv_2610_00738.qMinoTrajectory_alignment`: every Q-MINO trajectory produces aligned
  simplex weights `α_k ∈ 𝒟_k` and search directions satisfying `ρ ‖ḡ_k‖² ≤ ⟪d_k, ḡ_k⟫`.
* `Papers.arxiv_2610_00738.qMino_standing_hypotheses_inhabited`: non-vacuity witness on
  `EuclideanSpace ℝ (Fin 2)` with nontrivial regularizer, nontrivial quantizer, and `m = 2`.

## Source correspondence

* `ARXIVqmino.tex:248-250` (Lemma 3, Inner Loop Feasibility): `fallbackWeight_mem_alignmentDomain`,
  `nonempty_alignmentDomain`.
* `ARXIVqmino.tex:134, 171-183` (Warm-started Frank–Wolfe solver): `isCompact_alignmentDomain`,
  `convex_alignmentDomain`, `exists_innerLMO`, `innerFrankWolfeSeq_mem_alignmentDomain`,
  `warmStartWeight_mem_alignmentDomain`, `qMinoTrajectory_alignment`.
* `ARXIVqmino.tex:442` (Exact minimizer norm bound):
  `innerObjective_fallbackWeight`, `norm_bundleDirection_le_of_innerObjective_le`.
-/

public section

namespace Papers.arxiv_2610_00738

noncomputable section

open Filter Set Topology MeasureTheory
open scoped InnerProductSpace BigOperators

section InnerFeasibility

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Evaluation of the Gram quadratic form at `fallbackWeight` equals `‖ḡ_k‖ ^ 2`
(`e_Mᵀ H_k e_M = ‖ḡ_k‖²`, `ARXIVqmino.tex:249, 417-419`). -/
theorem gram_fallbackWeight_eq (m : ℕ) (gBar : ℕ → H) (k : ℕ) (hm : 0 < m) :
    dotProduct (fallbackWeight m k hm)
      ((bundleGramMatrix m gBar k).mulVec (fallbackWeight m k hm)) = ‖gBar k‖ ^ 2 := by
  rw [dotProduct_self_bundleGramMatrix, bundleDirection_fallbackWeight]

/-- The fallback unit basis vector `e_M` belongs to `alignmentDomain m gBar ρ k` whenever
`0 < m` and `ρ ≤ 1`. -/
theorem fallbackWeight_mem_alignmentDomain (m : ℕ) (gBar : ℕ → H) {ρ : ℝ} (hρ : ρ ≤ 1)
    (k : ℕ) (hm : 0 < m) :
    fallbackWeight m k hm ∈ alignmentDomain m gBar ρ k := by
  rw [mem_alignmentDomain_iff]
  refine ⟨fallbackWeight_nonneg m k hm, sum_fallbackWeight m k hm, ?_⟩
  rw [bundleDirection_fallbackWeight, real_inner_self_eq_norm_sq]
  exact mul_le_of_le_one_left (sq_nonneg _) hρ

/-- **Lemma 3 (Inner Loop Feasibility, `ARXIVqmino.tex:248-250`)**: For every iteration `k : ℕ`
(in particular `k ≥ 1`) and alignment parameter `ρ ∈ (0, 1]`, `alignmentDomain m gBar ρ k` is
nonempty, witnessed explicitly by `fallbackWeight m k hm`. -/
theorem nonempty_alignmentDomain {m : ℕ} (hm : 0 < m) (gBar : ℕ → H) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioc 0 1) (k : ℕ) :
    (alignmentDomain m gBar ρ k).Nonempty :=
  ⟨fallbackWeight m k hm, fallbackWeight_mem_alignmentDomain m gBar hρ.2 k hm⟩

/-- The alignment domain `𝒟_k` is convex. -/
theorem convex_alignmentDomain (m : ℕ) (gBar : ℕ → H) (ρ : ℝ) (k : ℕ) :
    Convex ℝ (alignmentDomain m gBar ρ k) := by
  intro α hα γ hγ a b ha hb hab
  rw [mem_alignmentDomain_iff] at hα hγ ⊢
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hα.1 i)) (mul_nonneg hb (hγ.1 i)), ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hα.2.1, hγ.2.1, mul_one]
    exact hab
  · have hdir : bundleDirection m gBar k (a • α + b • γ) =
        a • bundleDirection m gBar k α + b • bundleDirection m gBar k γ := by
      simp only [bundleDirection_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul,
        mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
    rw [hdir, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have h1 := mul_le_mul_of_nonneg_left hα.2.2 ha
    have h2 := mul_le_mul_of_nonneg_left hγ.2.2 hb
    calc ρ * ‖gBar k‖ ^ 2 = (a + b) * (ρ * ‖gBar k‖ ^ 2) := by rw [hab, one_mul]
      _ = a * (ρ * ‖gBar k‖ ^ 2) + b * (ρ * ‖gBar k‖ ^ 2) := by ring
      _ ≤ a * ⟪bundleDirection m gBar k α, gBar k⟫_ℝ +
          b * ⟪bundleDirection m gBar k γ, gBar k⟫_ℝ := add_le_add h1 h2

/-- The alignment domain `𝒟_k` is closed in `Fin (bundleLen m k) → ℝ`. -/
theorem isClosed_alignmentDomain (m : ℕ) (gBar : ℕ → H) (ρ : ℝ) (k : ℕ) :
    IsClosed (alignmentDomain m gBar ρ k) := by
  have h1 : IsClosed {α : Fin (bundleLen m k) → ℝ | ∀ i, 0 ≤ α i} := by
    have heq : {α : Fin (bundleLen m k) → ℝ | ∀ i, 0 ≤ α i} =
        ⋂ i : Fin (bundleLen m k), {α | 0 ≤ α i} := by
      ext α; simp
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
  have h2 : IsClosed {α : Fin (bundleLen m k) → ℝ | ∑ i, α i = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have hdirCont : Continuous (bundleDirection m gBar k) := by
    rw [show bundleDirection m gBar k =
        fun α ↦ ∑ i : Fin (bundleLen m k), α i • gBar (bundleIdx m k i) from
      funext (bundleDirection_def m gBar k)]
    fun_prop
  have h3 : IsClosed {α : Fin (bundleLen m k) → ℝ |
      ρ * ‖gBar k‖ ^ 2 ≤ ⟪bundleDirection m gBar k α, gBar k⟫_ℝ} :=
    isClosed_le continuous_const (hdirCont.inner continuous_const)
  have hset : alignmentDomain m gBar ρ k =
      {α | ∀ i, 0 ≤ α i} ∩ ({α | ∑ i, α i = 1} ∩
        {α | ρ * ‖gBar k‖ ^ 2 ≤ ⟪bundleDirection m gBar k α, gBar k⟫_ℝ}) := by
    ext α; simp
  rw [hset]
  exact h1.inter (h2.inter h3)

/-- The alignment domain `𝒟_k` is compact. -/
theorem isCompact_alignmentDomain (m : ℕ) (gBar : ℕ → H) (ρ : ℝ) (k : ℕ) :
    IsCompact (alignmentDomain m gBar ρ k) := by
  have hcube : IsCompact (Set.univ.pi fun _ : Fin (bundleLen m k) ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hcube.of_isClosed_subset (isClosed_alignmentDomain m gBar ρ k) fun α hα i _ ↦ ?_
  rw [mem_alignmentDomain_iff] at hα
  refine ⟨hα.1 i, ?_⟩
  calc α i ≤ ∑ j : Fin (bundleLen m k), α j :=
        Finset.single_le_sum (fun j _ ↦ hα.1 j) (Finset.mem_univ i)
    _ = 1 := hα.2.1

/-- On `alignmentDomain`, the Frank–Wolfe linear minimization oracle is always attained whenever
`0 < m` and `ρ ≤ 1`. -/
theorem exists_innerLMO {m : ℕ} (hm : 0 < m) (gBar z : ℕ → H) (epsZ lam : ℝ) {ρ : ℝ}
    (hρ : ρ ≤ 1) (k : ℕ) (α : Fin (bundleLen m k) → ℝ) :
    ∃ s, IsInnerLMO m gBar z epsZ lam ρ k α s := by
  have hne : (alignmentDomain m gBar ρ k).Nonempty :=
    ⟨fallbackWeight m k hm, fallbackWeight_mem_alignmentDomain m gBar hρ k hm⟩
  have hcont : ContinuousOn
      (fun u : Fin (bundleLen m k) → ℝ ↦
        dotProduct (innerObjectiveGrad m gBar z epsZ lam k α) u)
      (alignmentDomain m gBar ρ k) := by
    refine Continuous.continuousOn ?_
    simp only [dotProduct]
    fun_prop
  obtain ⟨s, hs, hsmin⟩ := (isCompact_alignmentDomain m gBar ρ k).exists_isMinOn hne hcont
  refine ⟨s, ?_⟩
  rw [isInnerLMO_def]
  exact ⟨hs, fun u hu ↦ hsmin hu⟩

/-- Every iterate along `IsInnerFrankWolfeSeq` remains inside `alignmentDomain` (`0 ≤ t ≤ T_FW`). -/
theorem innerFrankWolfeSeq_mem_alignmentDomain (m : ℕ) (gBar z : ℕ → H) (epsZ lam ρ : ℝ)
    (k T_FW : ℕ) {α₀ : Fin (bundleLen m k) → ℝ} {αSeq : ℕ → Fin (bundleLen m k) → ℝ}
    (hα₀ : α₀ ∈ alignmentDomain m gBar ρ k)
    (hfw : IsInnerFrankWolfeSeq m gBar z epsZ lam ρ k T_FW α₀ αSeq) :
    ∀ t ≤ T_FW, αSeq t ∈ alignmentDomain m gBar ρ k := by
  rw [isInnerFrankWolfeSeq_def] at hfw
  intro t ht
  induction t with
  | zero => rwa [hfw.1]
  | succ t ih =>
    have ht_lt : t < T_FW := lt_of_lt_of_le (Nat.lt_succ_self t) ht
    obtain ⟨s, hs, hstep⟩ := hfw.2 t ht_lt
    rw [isInnerLMO_def] at hs
    rw [hstep]
    have hγ := TauCeti.frankWolfeStepSize_mem_Icc t
    exact (convex_alignmentDomain m gBar ρ k) (ih ht_lt.le) hs.1
      (sub_nonneg.2 hγ.2) hγ.1 (sub_add_cancel 1 _)

/-- Existence of a `T_FW`-step inner Frank–Wolfe trajectory starting from any feasible `α₀`. -/
theorem exists_innerFrankWolfeSeq {m : ℕ} (hm : 0 < m) (gBar z : ℕ → H) (epsZ lam : ℝ)
    {ρ : ℝ} (hρ : ρ ≤ 1) (k T_FW : ℕ) (α₀ : Fin (bundleLen m k) → ℝ) :
    ∃ αSeq, IsInnerFrankWolfeSeq m gBar z epsZ lam ρ k T_FW α₀ αSeq := by
  classical
  choose sChoice hsChoice using fun α ↦ exists_innerLMO hm gBar z epsZ lam hρ k α
  let αSeq : ℕ → Fin (bundleLen m k) → ℝ :=
    Nat.rec α₀ fun t cur ↦
      (1 - TauCeti.frankWolfeStepSize t) • cur + TauCeti.frankWolfeStepSize t • sChoice cur
  refine ⟨αSeq, ?_⟩
  rw [isInnerFrankWolfeSeq_def]
  exact ⟨rfl, fun t _ ↦ ⟨sChoice (αSeq t), hsChoice (αSeq t), rfl⟩⟩

/-- The warm-start weight with fallback always lies in `alignmentDomain` (`ρ ≤ 1`). -/
theorem warmStartWeight_mem_alignmentDomain (m : ℕ) (gBar : ℕ → H) {ρ : ℝ} (hρ : ρ ≤ 1)
    (k : ℕ) (hm : 0 < m) (αPrev : Fin (bundleLen m k) → ℝ) :
    warmStartWeight m gBar ρ k hm αPrev ∈ alignmentDomain m gBar ρ (k + 1) := by
  rw [warmStartWeight_def]
  dsimp only
  by_cases h : 0 < retainedWeightSum m k αPrev ∧
      warmStartCandidate m k αPrev ∈ alignmentDomain m gBar ρ (k + 1)
  · rw [ite_eq_left h]; exact h.2
  · rw [ite_eq_right h]; exact fallbackWeight_mem_alignmentDomain m gBar hρ (k + 1) hm

/-- Every weight vector `α_k` and search direction `d_k` produced by a Q-MINO trajectory satisfies
simplex feasibility and the alignment condition `ρ ‖ḡ_k‖² ≤ ⟪d_k, ḡ_k⟫`. -/
theorem qMinoTrajectory_alignment {Q : H → H} {r : H → EReal}
    {η : ℕ → ℝ} {m T_FW : ℕ} {β lam ρ epsZ : ℝ} {x gHat gBar d : ℕ → H}
    {α : (k : ℕ) → Fin (bundleLen m k) → ℝ}
    (htraj : IsQMinoTrajectory Q r η m T_FW β lam ρ epsZ x gHat gBar d α) (k : ℕ) :
    α k ∈ alignmentDomain m gBar ρ k ∧ ρ * ‖gBar k‖ ^ 2 ≤ ⟪d k, gBar k⟫_ℝ := by
  rw [isQMinoTrajectory_iff] at htraj
  rcases htraj with ⟨hm, _, _, _, _, hρ, _, _, _, hfwAll, hd, _⟩
  have hmem : α k ∈ alignmentDomain m gBar ρ k := by
    cases k with
    | zero =>
      obtain ⟨αSeq, hfw, hαeq⟩ := hfwAll 0
      rw [hαeq]
      exact innerFrankWolfeSeq_mem_alignmentDomain m gBar (fun i ↦ Q (x i)) epsZ lam ρ 0 T_FW
        (fallbackWeight_mem_alignmentDomain m gBar hρ 0 hm) hfw T_FW le_rfl
    | succ k' =>
      obtain ⟨αSeq, hfw, hαeq⟩ := hfwAll (k' + 1)
      rw [hαeq]
      exact innerFrankWolfeSeq_mem_alignmentDomain m gBar (fun i ↦ Q (x i)) epsZ lam ρ
        (k' + 1) T_FW (warmStartWeight_mem_alignmentDomain m gBar hρ k' hm (α k')) hfw T_FW le_rfl
  refine ⟨hmem, ?_⟩
  rw [hd k]
  exact ((mem_alignmentDomain_iff m gBar ρ k).1 hmem).2.2

/-- Evaluating `innerObjective` at the fallback unit vector `e_M` eliminates the drift penalty
and yields `(1 / 2) ‖ḡ_k‖²`. -/
theorem innerObjective_fallbackWeight (m : ℕ) (gBar z : ℕ → H) (epsZ lam : ℝ) (k : ℕ)
    (hm : 0 < m) :
    innerObjective m gBar z epsZ lam k (fallbackWeight m k hm) = (1 / 2 : ℝ) * ‖gBar k‖ ^ 2 := by
  rw [innerObjective_def, bundleDirection_fallbackWeight]
  have hdot : dotProduct (driftVec m epsZ z k) (fallbackWeight m k hm) = 0 := by
    rw [dotProduct, fallbackWeight_def, Finset.sum_eq_single
      ⟨bundleLen m k - 1, Nat.sub_lt (bundleLen_pos hm k) Nat.one_pos⟩]
    · rw [driftVec_last hm epsZ z k]; simp
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hdot, mul_zero, add_zero]

/-- For any feasible weight `α ∈ 𝒟_k` achieving inner objective value at most `φ_k(e_M)`,
the composite direction satisfies `‖G_k α‖ ≤ ‖ḡ_k‖` (`ARXIVqmino.tex:442`). -/
theorem norm_bundleDirection_le_of_innerObjective_le {m : ℕ} (hm : 0 < m) (gBar z : ℕ → H)
    {epsZ lam ρ : ℝ} (heps : 0 < epsZ) (hlam : 0 ≤ lam) (k : ℕ)
    {α : Fin (bundleLen m k) → ℝ} (hα : α ∈ alignmentDomain m gBar ρ k)
    (hle : innerObjective m gBar z epsZ lam k α ≤
      innerObjective m gBar z epsZ lam k (fallbackWeight m k hm)) :
    ‖bundleDirection m gBar k α‖ ≤ ‖gBar k‖ := by
  rw [innerObjective_fallbackWeight, innerObjective_def] at hle
  have hdrift : 0 ≤ lam * dotProduct (driftVec m epsZ z k) α := by
    refine mul_nonneg hlam (Finset.sum_nonneg fun i _ ↦ ?_)
    exact mul_nonneg (driftVec_nonneg heps z k i) (((mem_alignmentDomain_iff m gBar ρ k).1 hα).1 i)
  have hsq : ‖bundleDirection m gBar k α‖ ^ 2 ≤ ‖gBar k‖ ^ 2 := by linarith
  exact le_of_sq_le_sq hsq (norm_nonneg _)

end InnerFeasibility

/-! ### Standing-hypothesis joint non-vacuity on `EuclideanSpace ℝ (Fin 2)` -/

section NonVacuity

/-- Concrete non-degenerate 2D Euclidean witness showing that Section 2 (`IsQMinoTrajectory`),
Section 3.1 (`IsCompositeModel`, `HasBoundedSteMismatch`, `HasBoundedEmaMismatch`), and
Definition 1 (`HasKLPropertyAt`) are jointly satisfiable with nontrivial regularizer `r`,
nontrivial quantizer `Q`, bundle capacity `m = 2`, and `x 0 ≠ x 1`. -/
theorem qMino_standing_hypotheses_inhabited :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Q : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (r : EuclideanSpace ℝ (Fin 2) → EReal) (η : ℕ → ℝ) (m T_FW : ℕ)
      (β lam ρ epsZ L ΦStar δ σ : ℝ)
      (x gHat gBar d : ℕ → Ω → EuclideanSpace ℝ (Fin 2))
      (α : (k : ℕ) → Ω → Fin (bundleLen m k) → ℝ),
      1 < m ∧ 0 < T_FW ∧ (∃ ω, x 0 ω ≠ x 1 ω) ∧
      IsCompositeModel f gradf r L ΦStar ∧
      VariationalAnalysis.IsSubdiffKLFun (TauCeti.erealCompositeObj f r) ∧
      HasKLPropertyAt (TauCeti.erealCompositeObj f r) 0 ∧
      HasBoundedSteMismatch μ gradf x gHat δ σ ∧
      HasBoundedEmaMismatch μ gradf x gBar δ σ ∧
      ∀ ω, IsQMinoTrajectory Q r η m T_FW β lam ρ epsZ
        (fun k ↦ x k ω) (fun k ↦ gHat k ω) (fun k ↦ gBar k ω) (fun k ↦ d k ω)
        (fun k ↦ α k ω) := by
  classical
  let E := EuclideanSpace ℝ (Fin 2)
  let Q : E → E := fun v ↦ WithLp.toLp 2 (fun i ↦ (Int.floor (v i) : ℝ))
  let f : E → ℝ := fun v ↦ ‖v‖ ^ 2 / 2
  let gradf : E → E := id
  let r : E → EReal := fun v ↦ ((‖v‖ ^ 2 / 2 : ℝ) : EReal)
  let η : ℕ → ℝ := fun _ ↦ 1 / 4
  let x₀ : E := WithLp.toLp 2 ![1, 0]
  have hf_lip : TauCeti.HasLipschitzGrad 1 f gradf := TauCeti.hasLipschitzGrad_half_norm_sq
  have hr_prop : TauCeti.IsProper r := TauCeti.isProper_half_norm_sq
  have hr_lsc : LowerSemicontinuous r := TauCeti.lowerSemicontinuous_half_norm_sq
  have hr_conv : Convex ℝ {p : E × ℝ | r p.1 ≤ p.2} := TauCeti.convex_epigraph_half_norm_sq
  have hcomp : IsCompositeModel f gradf r 1 0 := by
    rw [isCompositeModel_iff]
    refine ⟨one_pos, hf_lip, hr_prop, hr_lsc, hr_conv, fun v ↦ ?_⟩
    rw [TauCeti.erealCompositeObj_coe]
    exact EReal.coe_le_coe_iff.2 (add_nonneg (div_nonneg (sq_nonneg _) zero_le_two)
      (div_nonneg (sq_nonneg _) zero_le_two))
  have hPhi_eq : TauCeti.erealCompositeObj f r = fun v ↦ ((‖v‖ ^ 2 : ℝ) : EReal) := by
    ext v
    rw [TauCeti.erealCompositeObj_coe]
    congr 1
    ring
  have hKL_fun : VariationalAnalysis.IsSubdiffKLFun (TauCeti.erealCompositeObj f r) := by
    rw [hPhi_eq]
    intro xStar _
    have hnormsq : ContDiff ℝ 2 (fun v : E ↦ ‖v‖ ^ 2) :=
      contDiff_norm_sq ℝ
    have hfderiv : ∀ v : E,
        HasFDerivAt (fun w : E ↦ ‖w‖ ^ 2) (innerSL ℝ ((2 : ℝ) • v)) v := fun v ↦ by
      have hd := (hasStrictFDerivAt_norm_sq v).hasFDerivAt
      convert hd using 1
      ext w
      simp
    by_cases hx0 : xStar = 0
    · subst hx0
      refine ⟨by simp, by simp, Set.univ, Filter.univ_mem, 1,
        TauCeti.lojasiewiczProfile 1 (1 / 2), ?_⟩
      refine ⟨TauCeti.isDesingularizingOn_lojasiewiczProfile one_pos one_pos
        ⟨by norm_num, by norm_num⟩, fun v _ _ _ hv ξ hξ ↦ ?_⟩
      simp only [EReal.toReal_coe, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_add, mem_Ioo, sub_zero] at hv ⊢
      have hcd1 : ContDiffAt ℝ 1 (fun w : E ↦ ‖w‖ ^ 2) v :=
        (contDiff_norm_sq ℝ : ContDiff ℝ 1 (fun w : E ↦ ‖w‖ ^ 2)).contDiffAt
      have hsing := VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt
        (E := E) hcd1
      rw [hsing, mem_singleton_iff] at hξ
      have hfd_v := hfderiv v
      have hξ_eq : ξ = innerSL ℝ ((2 : ℝ) • v) := by
        rw [hξ]; exact hfd_v.fderiv
      rw [hξ_eq, innerSL_apply_norm,
        norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      rw [TauCeti.deriv_lojasiewiczProfile (by norm_num) hv.1]
      have hv_pos : 0 < ‖v‖ := by
        rw [sq_pos_iff] at hv
        exact norm_pos_iff.2 (norm_ne_zero_iff.1 hv.1)
      have hpow : (‖v‖ ^ 2) ^ (-(1 / 2 : ℝ)) = ‖v‖⁻¹ := by
        rw [← Real.rpow_natCast ‖v‖ 2, ← Real.rpow_mul (norm_nonneg _),
          show ((2 : ℕ) : ℝ) * (-(1 / 2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
      rw [hpow]
      have hval2 : ‖v‖⁻¹ * (2 * ‖v‖) = 2 := by
        rw [mul_comm (2 : ℝ) ‖v‖, ← mul_assoc, inv_mul_cancel₀ hv_pos.ne', one_mul]
      linarith
    · have hfd := hfderiv xStar
      have hcd : ContDiffAt ℝ 1 (fun w : E ↦ ‖w‖ ^ 2) xStar :=
        (contDiff_norm_sq ℝ : ContDiff ℝ 1 (fun w : E ↦ ‖w‖ ^ 2)).contDiffAt
      refine VariationalAnalysis.hasLocalSubdiffKLAt_of_zero_notMem_limitingSubdiff
        (EReal.coe_ne_bot _) (EReal.coe_ne_top _) ?_
      rw [VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hcd,
        mem_singleton_iff, hfd.fderiv]
      intro h0
      have hval := congrArg (fun ξ : E →L[ℝ] ℝ ↦ ξ xStar) h0
      rw [zero_apply, innerSL_apply_apply, real_inner_smul_left,
        real_inner_self_eq_norm_sq] at hval
      have hnorm0 : ‖xStar‖ = 0 := by nlinarith [sq_nonneg ‖xStar‖]
      exact hx0 (norm_eq_zero.1 hnorm0)
  have hKL_0 : HasKLPropertyAt (TauCeti.erealCompositeObj f r) 0 := by
    rw [hasKLPropertyAt_iff]
    refine hKL_fun 0 ?_
    rw [hPhi_eq]
    have hcd : ContDiffAt ℝ 1 (fun w : E ↦ ‖w‖ ^ 2) 0 :=
      (contDiff_norm_sq ℝ : ContDiff ℝ 1 (fun w : E ↦ ‖w‖ ^ 2)).contDiffAt
    rw [VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hcd]
    exact Set.singleton_nonempty _
  let stepNext :
      (k : ℕ) →
      (ℕ → E) × (ℕ → E) × ((j : ℕ) → Fin (bundleLen 2 j) → ℝ) →
      (ℕ → E) × (ℕ → E) × ((j : ℕ) → Fin (bundleLen 2 j) → ℝ) := fun k cur ↦
    let xPrev := cur.1
    let gBarPrev := cur.2.1
    let αPrev := cur.2.2
    let d_k := bundleDirection 2 gBarPrev k (αPrev k)
    let xNext := TauCeti.proximalMap r (Real.toNNReal (η k)) (xPrev k - η k • d_k)
    let xNew : ℕ → E := fun i ↦ if i = k + 1 then xNext else xPrev i
    let gBarNext := (1 / 2 : ℝ) • gBarPrev k + (1 - (1 / 2 : ℝ)) • gradf xNext
    let gBarNew : ℕ → E := fun i ↦ if i = k + 1 then gBarNext else gBarPrev i
    let α₀ : Fin (bundleLen 2 (k + 1)) → ℝ :=
      warmStartWeight 2 gBarNew (1 / 2) k (by norm_num) (αPrev k)
    let αSeq := Classical.choose (exists_innerFrankWolfeSeq (m := 2) (by norm_num) gBarNew
      (fun i ↦ Q (xNew i)) 1 (1 / 10) (ρ := 1 / 2) (by norm_num) (k + 1) 2 α₀)
    let αNew : (j : ℕ) → Fin (bundleLen 2 j) → ℝ := fun j ↦
      if hj : j = k + 1 then hj ▸ αSeq 2 else αPrev j
    (xNew, gBarNew, αNew)
  let initTriple : (ℕ → E) × (ℕ → E) × ((j : ℕ) → Fin (bundleLen 2 j) → ℝ) :=
    let xInit : ℕ → E := fun _ ↦ x₀
    let gBarInit : ℕ → E := fun _ ↦ (1 - (1 / 2 : ℝ)) • gradf x₀
    let αSeq0 := Classical.choose (exists_innerFrankWolfeSeq (m := 2) (by norm_num) gBarInit
      (fun i ↦ Q (xInit i)) 1 (1 / 10) (ρ := 1 / 2) (by norm_num) 0 2
      (fallbackWeight 2 0 (by norm_num)))
    let αInit : (j : ℕ) → Fin (bundleLen 2 j) → ℝ := fun j ↦
      if hj : j = 0 then hj ▸ αSeq0 2 else fallbackWeight 2 j (by norm_num)
    (xInit, gBarInit, αInit)
  let state : ℕ → (ℕ → E) × (ℕ → E) × ((j : ℕ) → Fin (bundleLen 2 j) → ℝ) :=
    Nat.rec initTriple fun k cur ↦ stepNext k cur
  let xFun : ℕ → E := fun k ↦ (state k).1 k
  let gBarFun : ℕ → E := fun k ↦ (state k).2.1 k
  let αFun : (k : ℕ) → Fin (bundleLen 2 k) → ℝ := fun k ↦ (state k).2.2 k
  have hstab_x : ∀ k i, i ≤ k → (state k).1 i = xFun i := by
    intro k
    induction k with
    | zero =>
      intro i hi
      have : i = 0 := Nat.le_zero.1 hi
      subst this; rfl
    | succ k ih =>
      intro i hi
      rcases eq_or_lt_of_le hi with rfl | hlt
      · rfl
      · have hik : i ≤ k := Nat.lt_succ_iff.1 hlt
        change (if i = k + 1 then _ else (state k).1 i) = xFun i
        rw [ite_eq_right (by omega), ih i hik]
  have hstab_g : ∀ k i, i ≤ k → (state k).2.1 i = gBarFun i := by
    intro k
    induction k with
    | zero =>
      intro i hi
      have : i = 0 := Nat.le_zero.1 hi
      subst this; rfl
    | succ k ih =>
      intro i hi
      rcases eq_or_lt_of_le hi with rfl | hlt
      · rfl
      · have hik : i ≤ k := Nat.lt_succ_iff.1 hlt
        change (if i = k + 1 then _ else (state k).2.1 i) = gBarFun i
        rw [ite_eq_right (by omega), ih i hik]
  have hstab_α : ∀ k, (state (k + 1)).2.2 k = αFun k := by
    intro k
    change (if hk : k = k + 1 then _ else (state k).2.2 k) = αFun k
    rw [dite_eq_right (by omega)]
  have h_x_zero : xFun 0 = x₀ := rfl
  have h_x_succ : ∀ k, xFun (k + 1) =
      TauCeti.proximalMap r (Real.toNNReal (η k))
        (xFun k - η k • bundleDirection 2 gBarFun k (αFun k)) := by
    intro k
    have hdir : bundleDirection 2 (state k).2.1 k ((state k).2.2 k) =
        bundleDirection 2 gBarFun k (αFun k) := by
      simp only [bundleDirection_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hstab_g k _ (bundleIdx_le 2 k i)]
    change (if k + 1 = k + 1 then _ else _) = _
    rw [ite_eq_left rfl]
    exact congrArg
      (fun v ↦ TauCeti.proximalMap r (Real.toNNReal (η k)) (xFun k - η k • v)) hdir
  have h_gBar_zero : gBarFun 0 = (1 - (1 / 2 : ℝ)) • gradf (xFun 0) := rfl
  have h_gBar_succ : ∀ k, gBarFun (k + 1) =
      (1 / 2 : ℝ) • gBarFun k + (1 - (1 / 2 : ℝ)) • gradf (xFun (k + 1)) := by
    intro k
    change (if k + 1 = k + 1 then _ else _) = _
    rw [ite_eq_left rfl]
    rw [h_x_succ k]
    have hdir : bundleDirection 2 (state k).2.1 k ((state k).2.2 k) =
        bundleDirection 2 gBarFun k (αFun k) := by
      rw [bundleDirection_def, bundleDirection_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hstab_g k _ (bundleIdx_le 2 k i)]
    exact congrArg (fun v ↦ (1 / 2 : ℝ) • gBarFun k +
      (1 - 1 / 2 : ℝ) • gradf (TauCeti.proximalMap r (Real.toNNReal (η k)) (xFun k - η k • v)))
      hdir
  have h_gBar_eq : ∀ k, gBarFun k = emaGrad (1 / 2) (fun i ↦ gradf (xFun i)) k := by
    intro k
    induction k with
    | zero => rw [emaGrad_zero]; exact h_gBar_zero
    | succ k ih => rw [h_gBar_succ k, ih, emaGrad_succ]
  have h_fw : ∀ k,
      let α₀ := match k with
        | 0 => fallbackWeight 2 0 (by norm_num)
        | k' + 1 => warmStartWeight 2 gBarFun (1 / 2) k' (by norm_num) (αFun k')
      ∃ αSeq, IsInnerFrankWolfeSeq 2 gBarFun (fun i ↦ Q (xFun i)) 1 (1 / 10) (1 / 2)
        k 2 α₀ αSeq ∧ αFun k = αSeq 2 := by
    intro k
    cases k with
    | zero =>
      let gBarInit : ℕ → E := fun _ ↦ (1 - (1 / 2 : ℝ)) • gradf x₀
      let xInit : ℕ → E := fun _ ↦ x₀
      let αSeq0 := Classical.choose (exists_innerFrankWolfeSeq (m := 2) (by norm_num) gBarInit
        (fun i ↦ Q (xInit i)) 1 (1 / 10) (ρ := 1 / 2) (by norm_num) 0 2
        (fallbackWeight 2 0 (by norm_num)))
      have hspec := Classical.choose_spec (exists_innerFrankWolfeSeq (m := 2) (by norm_num)
        gBarInit (fun i ↦ Q (xInit i)) 1 (1 / 10) (ρ := 1 / 2) (by norm_num) 0 2
        (fallbackWeight 2 0 (by norm_num)))
      have hα0 : αFun 0 = αSeq0 2 := by
        change (if h0 : (0 : ℕ) = 0 then h0 ▸ αSeq0 2 else fallbackWeight 2 0 (by norm_num)) = _
        rw [dite_eq_left rfl]
      refine ⟨αSeq0, ?_, hα0⟩
      -- At k = 0, `bundleIdx 2 0 i = 0`, so `gBarInit` and `gBarFun` agree on active indices
      have hgb : ∀ i : Fin (bundleLen 2 0),
          gBarFun (bundleIdx 2 0 i) = gBarInit (bundleIdx 2 0 i) := fun i ↦ by
        have hi : bundleIdx 2 0 i = 0 := by
          have hle := bundleIdx_le 2 0 i
          omega
        rw [hi, h_gBar_zero, h_x_zero]
      have hgb0 : gBarFun 0 = gBarInit 0 := by rw [h_gBar_zero, h_x_zero]
      have hzx : ∀ i : Fin (bundleLen 2 0),
          Q (xFun (bundleIdx 2 0 i)) = Q (xInit (bundleIdx 2 0 i)) := fun i ↦ by
        have hi : bundleIdx 2 0 i = 0 := by
          have hle := bundleIdx_le 2 0 i
          omega
        rw [hi, h_x_zero]
      have hzx0 : Q (xFun 0) = Q (xInit 0) := by rw [h_x_zero]
      rw [isInnerFrankWolfeSeq_def] at hspec ⊢
      rcases hspec with ⟨hinit, hstep⟩
      refine ⟨hinit, fun t ht ↦ ?_⟩
      obtain ⟨s, hs, hsstep⟩ := hstep t ht
      refine ⟨s, ?_, hsstep⟩
      have hdir_eq : ∀ u, bundleDirection 2 gBarFun 0 u = bundleDirection 2 gBarInit 0 u := by
        intro u
        rw [bundleDirection_def, bundleDirection_def]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hgb i]
      have hgram_eq : bundleGramMatrix 2 gBarFun 0 = bundleGramMatrix 2 gBarInit 0 := by
        ext i j; simp [bundleGramMatrix_apply, hgb i, hgb j]
      have hdrift_eq : driftVec 2 1 (fun i ↦ Q (xFun i)) 0 =
          driftVec 2 1 (fun i ↦ Q (xInit i)) 0 := by
        ext i; simp [driftVec_apply, quantizedDrift_def, hzx i, hzx0]
      have hdom_eq : alignmentDomain 2 gBarFun (1 / 2) 0 =
          alignmentDomain 2 gBarInit (1 / 2) 0 := by
        ext u; simp [mem_alignmentDomain_iff, hdir_eq u, hgb0]
      have hgrad_eq : innerObjectiveGrad 2 gBarFun (fun i ↦ Q (xFun i)) 1 (1 / 10) 0 (αSeq0 t) =
          innerObjectiveGrad 2 gBarInit (fun i ↦ Q (xInit i)) 1 (1 / 10) 0 (αSeq0 t) := by
        simp [innerObjectiveGrad_def, hgram_eq, hdrift_eq]
      rw [isInnerLMO_def, hdom_eq, hgrad_eq]
      rw [isInnerLMO_def] at hs
      exact hs
    | succ k' =>
      let d_k' := bundleDirection 2 (state k').2.1 k' ((state k').2.2 k')
      let xNext' := TauCeti.proximalMap r (Real.toNNReal (η k')) ((state k').1 k' - η k' • d_k')
      let xNew : ℕ → E := fun i ↦ if i = k' + 1 then xNext' else (state k').1 i
      let gBarNext' := (1 / 2 : ℝ) • (state k').2.1 k' + (1 - (1 / 2 : ℝ)) • gradf xNext'
      let gBarNew : ℕ → E := fun i ↦ if i = k' + 1 then gBarNext' else (state k').2.1 i
      let α₀Prev : Fin (bundleLen 2 (k' + 1)) → ℝ :=
        warmStartWeight 2 gBarNew (1 / 2) k' (by norm_num) ((state k').2.2 k')
      let αSeq := Classical.choose (exists_innerFrankWolfeSeq (m := 2) (by norm_num) gBarNew
        (fun i ↦ Q (xNew i)) 1 (1 / 10) (ρ := 1 / 2) (by norm_num) (k' + 1) 2 α₀Prev)
      have hspec := Classical.choose_spec (exists_innerFrankWolfeSeq (m := 2) (by norm_num) gBarNew
        (fun i ↦ Q (xNew i)) 1 (1 / 10) (ρ := 1 / 2) (by norm_num) (k' + 1) 2 α₀Prev)
      have hα_eq : αFun (k' + 1) = αSeq 2 := by
        change (if hk : k' + 1 = k' + 1 then hk ▸ αSeq 2 else _) = _
        rw [dite_eq_left rfl]
      have hgb_top : gBarFun (k' + 1) = gBarNew (k' + 1) := rfl
      have hgb : ∀ i : Fin (bundleLen 2 (k' + 1)),
          gBarFun (bundleIdx 2 (k' + 1) i) = gBarNew (bundleIdx 2 (k' + 1) i) := fun i ↦ by
        have hle := bundleIdx_le 2 (k' + 1) i
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [heq, hgb_top]
        · have hk' : bundleIdx 2 (k' + 1) i ≤ k' := Nat.lt_succ_iff.1 hlt
          dsimp only [gBarNew]
          rw [ite_eq_right (by omega), hstab_g k' _ hk']
      have hzx_top : Q (xFun (k' + 1)) = Q (xNew (k' + 1)) := rfl
      have hzx : ∀ i : Fin (bundleLen 2 (k' + 1)),
          Q (xFun (bundleIdx 2 (k' + 1) i)) = Q (xNew (bundleIdx 2 (k' + 1) i)) := fun i ↦ by
        have hle := bundleIdx_le 2 (k' + 1) i
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [heq, hzx_top]
        · have hk' : bundleIdx 2 (k' + 1) i ≤ k' := Nat.lt_succ_iff.1 hlt
          dsimp only [xNew]
          rw [ite_eq_right (by omega), hstab_x k' _ hk']
      have hdir_eq : ∀ u, bundleDirection 2 gBarFun (k' + 1) u =
          bundleDirection 2 gBarNew (k' + 1) u := by
        intro u
        rw [bundleDirection_def, bundleDirection_def]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hgb i]
      have hdom_eq : alignmentDomain 2 gBarFun (1 / 2) (k' + 1) =
          alignmentDomain 2 gBarNew (1 / 2) (k' + 1) := by
        ext u; simp [mem_alignmentDomain_iff, hdir_eq u, hgb_top]
      have hα₀_eq : warmStartWeight 2 gBarFun (1 / 2) k' (by norm_num) (αFun k') = α₀Prev := by
        dsimp only [α₀Prev, αFun]
        rw [warmStartWeight_def, warmStartWeight_def]
        dsimp only
        rw [hdom_eq]
      refine ⟨αSeq, ?_, hα_eq⟩
      rw [isInnerFrankWolfeSeq_def] at hspec ⊢
      rcases hspec with ⟨hinit, hstep⟩
      refine ⟨hinit.trans hα₀_eq.symm, fun t ht ↦ ?_⟩
      obtain ⟨s, hs, hsstep⟩ := hstep t ht
      refine ⟨s, ?_, hsstep⟩
      have hgram_eq : bundleGramMatrix 2 gBarFun (k' + 1) =
          bundleGramMatrix 2 gBarNew (k' + 1) := by
        ext i j; simp [bundleGramMatrix_apply, hgb i, hgb j]
      have hdrift_eq : driftVec 2 1 (fun i ↦ Q (xFun i)) (k' + 1) =
          driftVec 2 1 (fun i ↦ Q (xNew i)) (k' + 1) := by
        ext i; simp [driftVec_apply, quantizedDrift_def, hzx i, hzx_top]
      have hgrad_eq : innerObjectiveGrad 2 gBarFun (fun i ↦ Q (xFun i)) 1 (1 / 10)
            (k' + 1) (αSeq t) =
          innerObjectiveGrad 2 gBarNew (fun i ↦ Q (xNew i)) 1 (1 / 10)
            (k' + 1) (αSeq t) := by
        simp [innerObjectiveGrad_def, hgram_eq, hdrift_eq]
      rw [isInnerLMO_def, hdom_eq, hgrad_eq]
      rw [isInnerLMO_def] at hs
      exact hs
  have htraj : IsQMinoTrajectory Q r η 2 2 (1 / 2) (1 / 10) (1 / 2) 1
      xFun (fun k ↦ gradf (xFun k)) gBarFun
      (fun k ↦ bundleDirection 2 gBarFun k (αFun k)) αFun := by
    rw [isQMinoTrajectory_iff]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      one_pos, fun _ ↦ by norm_num, h_gBar_eq, h_fw, fun _ ↦ rfl, h_x_succ⟩
  have hbound : ∀ k, ‖xFun k‖ ≤ 1 ∧ ‖gBarFun k‖ ≤ 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero =>
        have hx0_norm : ‖x₀‖ = 1 := by
          have hsq : ‖x₀‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq]
            simp [x₀, Fin.sum_univ_two]
          nlinarith [norm_nonneg x₀]
        refine ⟨by rw [h_x_zero, hx0_norm], ?_⟩
        rw [h_gBar_zero, h_x_zero]
        simp only [gradf, id_eq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2)]
        rw [hx0_norm]
        norm_num
      | succ k' =>
        have hprev := ih k' (Nat.lt_succ_self k')
        have hα_mem := (qMinoTrajectory_alignment htraj k').1
        rw [mem_alignmentDomain_iff] at hα_mem
        have hd_norm : ‖bundleDirection 2 gBarFun k' (αFun k')‖ ≤ 1 := by
          rw [bundleDirection_def]
          calc ‖∑ i : Fin (bundleLen 2 k'), αFun k' i • gBarFun (bundleIdx 2 k' i)‖
              ≤ ∑ i : Fin (bundleLen 2 k'), ‖αFun k' i • gBarFun (bundleIdx 2 k' i)‖ :=
                norm_sum_le _ _
            _ = ∑ i : Fin (bundleLen 2 k'), αFun k' i * ‖gBarFun (bundleIdx 2 k' i)‖ := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [norm_smul, Real.norm_of_nonneg (hα_mem.1 i)]
            _ ≤ ∑ i : Fin (bundleLen 2 k'), αFun k' i * 1 := by
                refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hα_mem.1 i)
                have hle := bundleIdx_le 2 k' i
                rcases eq_or_lt_of_le hle with heq | hlt
                · rw [heq]; exact hprev.2
                · exact (ih _ (Nat.lt_succ_of_lt hlt)).2
            _ = 1 := by simp [hα_mem.2.1]
        have hx_next_norm : ‖xFun (k' + 1)‖ ≤ 1 := by
          rw [h_x_succ k']
          have hprox : TauCeti.proximalMap r (Real.toNNReal (η k'))
              (xFun k' - η k' • bundleDirection 2 gBarFun k' (αFun k')) =
              (1 + (Real.toNNReal (η k') : ℝ))⁻¹ •
                (xFun k' - η k' • bundleDirection 2 gBarFun k' (αFun k')) :=
            TauCeti.proximalMap_half_norm_sq _ _
          rw [hprox, norm_smul]
          have hη_eq : (Real.toNNReal (η k') : ℝ) = 1 / 4 := by norm_num [η]
          rw [hη_eq, Real.norm_of_nonneg (by norm_num)]
          have htri := norm_sub_le (xFun k') (η k' • bundleDirection 2 gBarFun k' (αFun k'))
          rw [norm_smul, Real.norm_of_nonneg (by norm_num [η])] at htri
          have hη_val : η k' = 1 / 4 := rfl
          rw [hη_val] at htri
          linarith [hprev.1, hd_norm]
        refine ⟨hx_next_norm, ?_⟩
        rw [h_gBar_succ k']
        have htri := norm_add_le
          ((1 / 2 : ℝ) • gBarFun k') ((1 - 1 / 2 : ℝ) • gradf (xFun (k' + 1)))
        simp only [gradf, id_eq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2)] at htri ⊢
        linarith [hprev.2, hx_next_norm]
  have hx0_ne_x1 : xFun 0 ≠ xFun 1 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, h_x_succ 0, h_x_zero]
    have hα0 : αFun 0 = fallbackWeight 2 0 (by norm_num) := by
      have hα_mem := (qMinoTrajectory_alignment htraj 0).1
      rw [mem_alignmentDomain_iff] at hα_mem
      ext i
      have hlen : bundleLen 2 0 = 1 := bundleLen_zero (by norm_num)
      have hi : i = ⟨0, bundleLen_pos (by norm_num) 0⟩ := Fin.ext (by
        have hi2 := i.2; omega)
      subst hi
      have hsum : αFun 0 ⟨0, bundleLen_pos (by norm_num) 0⟩ = 1 := by
        calc αFun 0 ⟨0, bundleLen_pos (by norm_num) 0⟩
            = ∑ j : Fin (bundleLen 2 0), αFun 0 j := by
              symm
              refine Finset.sum_eq_single
                (⟨0, bundleLen_pos (by norm_num) 0⟩ : Fin (bundleLen 2 0)) ?_ ?_
              · intro j _ hj
                exact absurd (Fin.ext (by have hj2 := j.2; omega)) hj
              · intro hmem
                exact absurd (Finset.mem_univ _) hmem
          _ = 1 := hα_mem.2.1
      simp [fallbackWeight_def, hsum]
    have hd0 : bundleDirection 2 gBarFun 0 (αFun 0) = (1 / 2 : ℝ) • x₀ := by
      rw [hα0, bundleDirection_fallbackWeight, h_gBar_zero, h_x_zero]
      norm_num [gradf]
    rw [hd0]
    have hprox : TauCeti.proximalMap r (Real.toNNReal (η 0))
        (x₀ - η 0 • ((1 / 2 : ℝ) • x₀)) = (7 / 10 : ℝ) • x₀ := by
      rw [TauCeti.proximalMap_half_norm_sq]
      have hη0 : (Real.toNNReal (η 0) : ℝ) = 1 / 4 := by norm_num [η]
      rw [hη0]
      change (1 + (1 / 4 : ℝ))⁻¹ • (x₀ - (1 / 4 : ℝ) • ((1 / 2 : ℝ) • x₀)) = (7 / 10 : ℝ) • x₀
      module
    rw [hprox]
    intro heq
    have hx0_nz : x₀ ≠ 0 := by
      intro h0
      have h00 := congrArg (fun v : E ↦ v 0) h0
      simp [x₀] at h00
    have hsub : ((3 / 10 : ℝ) • x₀) = 0 := by
      rw [show (3 / 10 : ℝ) • x₀ = x₀ - (7 / 10 : ℝ) • x₀ by module, ← heq, sub_self]
    rcases smul_eq_zero.1 hsub with h3 | h0
    · norm_num at h3
    · exact hx0_nz h0
  refine ⟨PUnit, inferInstance, Measure.dirac (), inferInstance, Q, f, gradf, r, η, 2, 2,
    1 / 2, 1 / 10, 1 / 2, 1, 1, 0, 2, 1,
    fun k _ ↦ xFun k, fun k _ ↦ gradf (xFun k), fun k _ ↦ gBarFun k,
    fun k _ ↦ bundleDirection 2 gBarFun k (αFun k), fun k _ ↦ αFun k,
    by norm_num, by norm_num, ⟨(), hx0_ne_x1⟩, hcomp, hKL_fun, hKL_0, ?_, ?_, fun _ ↦ htraj⟩
  · rw [hasBoundedSteMismatch_iff]
    refine ⟨inferInstance, inferInstance, inferInstance, by norm_num, by norm_num, fun k ↦
      ⟨measurable_const, fun _ ↦ 0, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · exact integrable_dirac (by simp)
    · exact integrable_dirac (by simp)
    · exact integrable_dirac (by simp)
    · intro _; simp
    · rw [MeasureTheory.condExp_const (measurable_const (a := xFun k)).comap_le]
      exact EventuallyEq.of_eq (by simp)
    · have hzero : (fun _ : PUnit ↦ ‖gradf (xFun k) - (gradf (xFun k) + 0)‖ ^ 2) =
          fun _ ↦ (0 : ℝ) := by
        ext _; simp
      rw [hzero, MeasureTheory.condExp_const (measurable_const (a := xFun k)).comap_le]
      exact Eventually.of_forall fun _ ↦ by norm_num
  · rw [hasBoundedEmaMismatch_iff, hasBoundedSteMismatch_iff]
    refine ⟨inferInstance, inferInstance, inferInstance, by norm_num, by norm_num, fun k ↦
      ⟨measurable_const, fun _ ↦ gBarFun k - gradf (xFun k), ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · exact integrable_dirac (by simp)
    · exact integrable_dirac (by simp)
    · exact integrable_dirac (by simp)
    · intro _
      have hb := hbound k
      calc ‖gBarFun k - gradf (xFun k)‖ ≤ ‖gBarFun k‖ + ‖xFun k‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add hb.2 hb.1
        _ = 2 := by norm_num
    · have hfn : (fun _ : PUnit ↦ gradf (xFun k) + (gBarFun k - gradf (xFun k))) =
          fun _ ↦ gBarFun k := by
        ext _; simp [add_sub_cancel]
      rw [hfn, MeasureTheory.condExp_const (measurable_const (a := xFun k)).comap_le]
    · have hzero : (fun _ : PUnit ↦
          ‖gBarFun k - (gradf (xFun k) + (gBarFun k - gradf (xFun k)))‖ ^ 2) =
          fun _ ↦ (0 : ℝ) := by
        ext _; simp [add_sub_cancel]
      rw [hzero, MeasureTheory.condExp_const (measurable_const (a := xFun k)).comap_le]
      exact Eventually.of_forall fun _ ↦ by norm_num

end NonVacuity

end

end Papers.arxiv_2610_00738
