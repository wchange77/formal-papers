module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luan Yang, Jingdong Zhang, Qunxi Zhu, Wei
   Lin, "Neural Event-Triggered Control with Optimal Scheduling", arXiv:2507.14653,
   https://arxiv.org/abs/2507.14653. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_14653.Projection
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Optimal Scheduling Reduction and Section 4 Witnesses

Formalizes the optimal scheduling Lipschitz-minimization equivalence and unconstrained reduction
via `stabProj` from Section 4 of Luan Yang, Jingdong Zhang, Qunxi Zhu, and Wei Lin,
*Neural Event-Triggered Control with Optimal Scheduling* (`arXiv:2507.14653`), together with
concrete counterexamples for the Section 3.2 and Section 4 source discrepancies and an end-to-end
non-vacuity witness, under standard Lean axioms.

## Main declarations

* `lipConstOn`, `lipConstOn_nonneg`, `lipConstOn_le`, `lipConstOn_spec`,
  `lipschitzOnWith_lipConstOn`, `lipConstOn_congr`, `eLipConstOn`, `eLipConstOn_le_coe`,
  `eLipConstOn_eq_top_of_not_lipschitz`, `eLipConstOn_eq_ofReal_lipConstOn`, `eLipConstOn_congr`,
  `isMaxOn_paperTau_iff_isMinOn_lipConstOn`, `isMaxOn_paperTau_simplified_iff_isMinOn_lipConstOn`,
  `isMaxOn_tauTilde_iff_isMinOn_lipConstOn`, `isMinOn_eLipConstOn_stabilizing_iff_projected`,
  `isMinOn_lipConstOn_stabilizing_iff_projected`,
  `isMinOn_lipConstOn_stabilizing_iff_projected_of_ne_zero`,
  `isMinOn_lipConstOn_stabilizing_iff_projected_zero`,
  `isMinOn_lipConstOn_stabilizing_iff_projected_of_grad_lower`.
* `erratum2_counterexample_fin2`, `erratum3_counterexample_fin2`,
  `erratum4_counterexample_fin2`, `erratum5_counterexample_fin2`,
  `remark34_exp_decay_counterexample_fin1`, `unbounded_gradient_on_bounded_open_interval`,
  `projection_witness_fin2`.

## Source correspondence

* Section 4, Theorem 4.2 & Eqs. (13)–(14):
  `lipConstOn`, `eLipConstOn`, `isMaxOn_paperTau_iff_isMinOn_lipConstOn`,
  `isMaxOn_tauTilde_iff_isMinOn_lipConstOn`, `isMinOn_eLipConstOn_stabilizing_iff_projected`,
  `isMinOn_lipConstOn_stabilizing_iff_projected`,
  `isMinOn_lipConstOn_stabilizing_iff_projected_of_grad_lower`, `erratum5_counterexample_fin2`.
* Section 4, Theorem 4.1 & Appendix A.1.4 (Theorem A.3) errata and witness:
  `erratum2_counterexample_fin2`, `erratum3_counterexample_fin2`,
  `erratum4_counterexample_fin2`, `projection_witness_fin2`.
* Section 3.2, Remark 3.4 & Theorem 3.3 discrepancy counterexamples:
  `remark34_exp_decay_counterexample_fin1`, `unbounded_gradient_on_bounded_open_interval`.

## Formalization Notes

* Section 4 & Appendix A.1.4:
  1. `erratum2_counterexample_fin2`: the displayed numerator sign `- V` fails to preserve
     membership in `stabilizingControllers`.
  2. `erratum3_counterexample_fin2`: `stabProj` can be globally Lipschitz on an unbounded convex
     domain `D = univ`.
  3. `erratum4_counterexample_fin2`: boundedness of an open convex domain `D ∋ 0` alone does not
     imply Lipschitz continuity of `stabProj` when `‖∇V x‖ / ‖x‖` degenerates near `0`.
* Section 4: the Lipschitz minimization equivalence characterizes
  maximizers of the inter-event time lower bounds `paperTau` and `tauTilde` rather than the exact
  maximal minimal inter-event time of every closed-loop trajectory (`erratum5_counterexample_fin2`).
* Section 3.2: `remark34_exp_decay_counterexample_fin1` shows Remark 3.4's exponential decay rate
  `1 - σ` fails without a comparison `δ * V z ≤ α ‖z‖`, and
  `unbounded_gradient_on_bounded_open_interval` shows `C^1` on a bounded open domain does not
  bound `‖∇V‖`.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2507_14653

/-! ## 1. Schedule Lower-Bound Optimality and Unconstrained Reduction -/

section OptimalScheduling

/-- Canonical infimal Lipschitz constant of `u : E → U` on `D` (totalized to `0` when the
nonnegative Lipschitz bound set is empty; use `eLipConstOn` or restrict to Lipschitz functions
when minimizing). -/
@[expose, nolint defsWithUnderscore]
noncomputable def lipConstOn {E U : Type*} [PseudoMetricSpace E] [PseudoMetricSpace U]
    (u : E → U) (D : Set E) : ℝ :=
  sInf {L : ℝ | 0 ≤ L ∧ ∀ x ∈ D, ∀ y ∈ D, dist (u x) (u y) ≤ L * dist x y}

lemma lipConstOn_def {E U : Type*} [PseudoMetricSpace E] [PseudoMetricSpace U]
    (u : E → U) (D : Set E) :
    lipConstOn u D =
      sInf {L : ℝ | 0 ≤ L ∧ ∀ x ∈ D, ∀ y ∈ D, dist (u x) (u y) ≤ L * dist x y} := rfl

@[simp, grind =]
theorem lipConstOn_apply {E U : Type*} [PseudoMetricSpace E] [PseudoMetricSpace U]
    (u : E → U) (D : Set E) :
    lipConstOn u D =
      sInf {L : ℝ | 0 ≤ L ∧ ∀ x ∈ D, ∀ y ∈ D, dist (u x) (u y) ≤ L * dist x y} := rfl

/-- `lipConstOn u D` is always nonnegative. -/
theorem lipConstOn_nonneg {E U : Type*} [PseudoMetricSpace E] [PseudoMetricSpace U]
    (u : E → U) (D : Set E) : 0 ≤ lipConstOn u D := by
  rw [lipConstOn_def]
  exact Real.sInf_nonneg fun _ h ↦ h.1

/-- Any nonnegative Lipschitz constant `L` on `D` bounds `lipConstOn u D` from above. -/
theorem lipConstOn_le {E U : Type*} [PseudoMetricSpace E] [PseudoMetricSpace U]
    {u : E → U} {D : Set E} {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ x ∈ D, ∀ y ∈ D, dist (u x) (u y) ≤ L * dist x y) :
    lipConstOn u D ≤ L := by
  rw [lipConstOn_def]
  exact csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hL0, hL⟩

/-- `lipConstOn u D` attains the Lipschitz inequality on `D` whenever `u` is Lipschitz on `D`. -/
theorem lipConstOn_spec {E U : Type*} [PseudoMetricSpace E] [PseudoMetricSpace U]
    {u : E → U} {D : Set E} (hex : ∃ L : ℝ≥0, LipschitzOnWith L u D) :
    ∀ x ∈ D, ∀ y ∈ D, dist (u x) (u y) ≤ lipConstOn u D * dist x y := by
  obtain ⟨L₀, hL₀⟩ := hex
  have hS_ne : {L : ℝ | 0 ≤ L ∧ ∀ x ∈ D, ∀ y ∈ D, dist (u x) (u y) ≤ L * dist x y}.Nonempty :=
    ⟨(L₀ : ℝ), L₀.coe_nonneg, fun x hx y hy ↦ hL₀.dist_le_mul x hx y hy⟩
  intro x hx y hy
  rcases eq_or_ne (dist x y) 0 with hd | hd
  · have h0 := hL₀.dist_le_mul x hx y hy
    rw [hd, mul_zero] at h0 ⊢
    exact h0
  · have hd_pos : 0 < dist x y := lt_of_le_of_ne dist_nonneg hd.symm
    rw [← div_le_iff₀ hd_pos, lipConstOn_def]
    exact le_csInf hS_ne fun L hL ↦ (div_le_iff₀ hd_pos).mpr (hL.2 x hx y hy)

/-- `u` is `Real.toNNReal (lipConstOn u D)`-Lipschitz on `D` whenever `u` is Lipschitz on `D`. -/
theorem lipschitzOnWith_lipConstOn {E U : Type*} [PseudoMetricSpace E] [PseudoMetricSpace U]
    {u : E → U} {D : Set E} (hex : ∃ L : ℝ≥0, LipschitzOnWith L u D) :
    LipschitzOnWith (Real.toNNReal (lipConstOn u D)) u D :=
  LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    rw [Real.coe_toNNReal _ (lipConstOn_nonneg u D)]
    exact lipConstOn_spec hex x hx y hy

/-- Functions agreeing on `D` have equal `lipConstOn` on `D`. -/
theorem lipConstOn_congr {E U : Type*} [PseudoMetricSpace E] [PseudoMetricSpace U]
    {u v : E → U} {D : Set E} (h : ∀ x ∈ D, u x = v x) :
    lipConstOn u D = lipConstOn v D := by
  rw [lipConstOn_def, lipConstOn_def]
  congr 1; ext L
  refine and_congr_right fun _ ↦ forall₂_congr fun x hx ↦ forall₂_congr fun y hy ↦ ?_
  rw [h x hx, h y hy]

/-- Extended infimal Lipschitz constant of `u : E → U` on `D` valued in `ℝ≥0∞`, evaluating to
`⊤` when `u` is not Lipschitz on `D`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def eLipConstOn {E U : Type*} [PseudoMetricSpace E] [PseudoMetricSpace U]
    (u : E → U) (D : Set E) : ℝ≥0∞ :=
  sInf {L : ℝ≥0∞ | ∃ K : ℝ≥0, L = (K : ℝ≥0∞) ∧ LipschitzOnWith K u D}

lemma eLipConstOn_def {E U : Type*} [PseudoMetricSpace E] [PseudoMetricSpace U]
    (u : E → U) (D : Set E) :
    eLipConstOn u D =
      sInf {L : ℝ≥0∞ | ∃ K : ℝ≥0, L = (K : ℝ≥0∞) ∧ LipschitzOnWith K u D} := rfl

@[simp, grind =]
theorem eLipConstOn_apply {E U : Type*} [PseudoMetricSpace E] [PseudoMetricSpace U]
    (u : E → U) (D : Set E) :
    eLipConstOn u D =
      sInf {L : ℝ≥0∞ | ∃ K : ℝ≥0, L = (K : ℝ≥0∞) ∧ LipschitzOnWith K u D} := rfl

/-- Any `LipschitzOnWith K u D` witness bounds `eLipConstOn u D` by `(K : ℝ≥0∞)`. -/
theorem eLipConstOn_le_coe {E U : Type*} [PseudoMetricSpace E] [PseudoMetricSpace U]
    {u : E → U} {D : Set E} {K : ℝ≥0} (hK : LipschitzOnWith K u D) :
    eLipConstOn u D ≤ (K : ℝ≥0∞) :=
  sInf_le ⟨K, rfl, hK⟩

private lemma lipschitzOnWith_congr {E U : Type*} [PseudoMetricSpace E] [PseudoMetricSpace U]
    {u v : E → U} {D : Set E} {K : ℝ≥0} (hK : LipschitzOnWith K u D) (h : ∀ x ∈ D, u x = v x) :
    LipschitzOnWith K v D :=
  LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    rw [← h x hx, ← h y hy]; exact hK.dist_le_mul x hx y hy

/-- A function that is not Lipschitz on `D` has `eLipConstOn u D = ⊤`. -/
theorem eLipConstOn_eq_top_of_not_lipschitz {E U : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace U] {u : E → U} {D : Set E}
    (hnot : ¬ ∃ K : ℝ≥0, LipschitzOnWith K u D) :
    eLipConstOn u D = ⊤ := by
  have hempty : {L : ℝ≥0∞ | ∃ K : ℝ≥0, L = (K : ℝ≥0∞) ∧ LipschitzOnWith K u D} = ∅ := by
    ext L; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨K, _, hK⟩; exact hnot ⟨K, hK⟩
  rw [eLipConstOn_def, hempty, sInf_empty]

/-- For Lipschitz `u` on `D`, `eLipConstOn u D` equals `ENNReal.ofReal (lipConstOn u D)`. -/
theorem eLipConstOn_eq_ofReal_lipConstOn {E U : Type*} [PseudoMetricSpace E] [PseudoMetricSpace U]
    {u : E → U} {D : Set E} (hex : ∃ K : ℝ≥0, LipschitzOnWith K u D) :
    eLipConstOn u D = ENNReal.ofReal (lipConstOn u D) := by
  refine le_antisymm ?_ ?_
  · rw [ENNReal.ofReal]
    exact eLipConstOn_le_coe (lipschitzOnWith_lipConstOn hex)
  · rw [eLipConstOn_def]
    refine le_sInf ?_
    rintro _ ⟨K, rfl, hK⟩
    have hle : lipConstOn u D ≤ (K : ℝ) :=
      lipConstOn_le K.coe_nonneg fun x hx y hy ↦ hK.dist_le_mul x hx y hy
    simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hle

/-- Functions agreeing on `D` have equal `eLipConstOn` on `D`. -/
theorem eLipConstOn_congr {E U : Type*} [PseudoMetricSpace E] [PseudoMetricSpace U]
    {u v : E → U} {D : Set E} (h : ∀ x ∈ D, u x = v x) :
    eLipConstOn u D = eLipConstOn v D := by
  rw [eLipConstOn_def, eLipConstOn_def]
  congr 1; ext L
  refine exists_congr fun K ↦ and_congr_right fun _ ↦
    ⟨fun hK ↦ lipschitzOnWith_congr hK h,
      fun hK ↦ lipschitzOnWith_congr hK fun x hx ↦ (h x hx).symm⟩

/-- On any set `S` of Lipschitz controllers on `D` with Lipschitz `u`, minimizing `eLipConstOn · D`
is equivalent to minimizing `lipConstOn · D`. -/
theorem isMinOn_eLipConstOn_iff_isMinOn_lipConstOn {E U : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace U] {S : Set (E → U)} {D : Set E} {u : E → U}
    (hu_lip : ∃ L : ℝ≥0, LipschitzOnWith L u D)
    (hS_lip : ∀ v ∈ S, ∃ L : ℝ≥0, LipschitzOnWith L v D) :
    IsMinOn (fun v ↦ eLipConstOn v D) S u ↔ IsMinOn (fun v ↦ lipConstOn v D) S u := by
  refine ⟨fun hmin v hv ↦ ?_, fun hmin v hv ↦ ?_⟩
  · have hle : eLipConstOn u D ≤ eLipConstOn v D := hmin hv
    rw [eLipConstOn_eq_ofReal_lipConstOn hu_lip,
      eLipConstOn_eq_ofReal_lipConstOn (hS_lip v hv)] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (lipConstOn_nonneg v D)).mp hle
  · change eLipConstOn u D ≤ eLipConstOn v D
    rw [eLipConstOn_eq_ofReal_lipConstOn hu_lip,
      eLipConstOn_eq_ofReal_lipConstOn (hS_lip v hv)]
    exact ENNReal.ofReal_le_ofReal (hmin hv)

/-- Equivalence between maximizing `paperTau lf (lipConstOn · D) P` and minimizing the extended
Lipschitz constant `eLipConstOn · D` (and `lipConstOn · D`) over any set `S` of Lipschitz
controllers on `D`. -/
theorem isMaxOn_paperTau_iff_isMinOn_lipConstOn {E U : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace U] {lf P : ℝ} (hlf : 0 < lf) (hP : 0 < P)
    {S : Set (E → U)} {D : Set E} {u : E → U}
    (hu_lip : ∃ L : ℝ≥0, LipschitzOnWith L u D)
    (hS_lip : ∀ v ∈ S, ∃ L : ℝ≥0, LipschitzOnWith L v D) :
    (IsMaxOn (fun v ↦ paperTau lf (lipConstOn v D) P) S u ↔
      IsMinOn (fun v ↦ eLipConstOn v D) S u) ∧
    (IsMaxOn (fun v ↦ paperTau lf (lipConstOn v D) P) S u ↔
      IsMinOn (fun v ↦ lipConstOn v D) S u) := by
  have hreal : IsMaxOn (fun v ↦ paperTau lf (lipConstOn v D) P) S u ↔
      IsMinOn (fun v ↦ lipConstOn v D) S u := by
    refine ⟨fun hmax v hv ↦ ?_, fun hmin v hv ↦ ?_⟩
    · by_contra hlt
      exact not_le_of_gt (paperTau_strictAnti_lu hlf hP (lipConstOn_nonneg v D) (not_le.mp hlt))
        (hmax hv)
    · change paperTau lf (lipConstOn v D) P ≤ paperTau lf (lipConstOn u D) P
      rcases (hmin hv).eq_or_lt with heq | hlt
      · rw [show lipConstOn u D = lipConstOn v D from heq]
      · exact (paperTau_strictAnti_lu hlf hP (lipConstOn_nonneg u D) hlt).le
  exact ⟨hreal.trans (isMinOn_eLipConstOn_iff_isMinOn_lipConstOn hu_lip hS_lip).symm, hreal⟩

/-- Equivalence between maximizing the simplified dwell-time bound
`paperTau lf (lipConstOn · D) (kappa * lipConstOn · D)` and minimizing `eLipConstOn · D` (and
`lipConstOn · D`) on `{v ∈ S | 0 < lipConstOn v D}` for Lipschitz controllers `S`. -/
theorem isMaxOn_paperTau_simplified_iff_isMinOn_lipConstOn {E U : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace U] {lf kappa : ℝ} (hlf : 0 < lf) (hκ : 0 < kappa)
    {S : Set (E → U)} {D : Set E} {u : E → U}
    (hu_lip : ∃ L : ℝ≥0, LipschitzOnWith L u D)
    (hS_lip : ∀ v ∈ S, ∃ L : ℝ≥0, LipschitzOnWith L v D)
    (hu : 0 < lipConstOn u D) :
    let S_pos : Set (E → U) := {v ∈ S | 0 < lipConstOn v D}
    (IsMaxOn (fun v ↦ paperTau lf (lipConstOn v D) (kappa * lipConstOn v D)) S_pos u ↔
      IsMinOn (fun v ↦ eLipConstOn v D) S_pos u) ∧
    (IsMaxOn (fun v ↦ paperTau lf (lipConstOn v D) (kappa * lipConstOn v D)) S_pos u ↔
      IsMinOn (fun v ↦ lipConstOn v D) S_pos u) := by
  intro S_pos
  have hreal : IsMaxOn (fun v ↦ paperTau lf (lipConstOn v D) (kappa * lipConstOn v D)) S_pos u ↔
      IsMinOn (fun v ↦ lipConstOn v D) S_pos u := by
    refine ⟨fun hmax v hv ↦ ?_, fun hmin v hv ↦ ?_⟩
    · by_contra hlt
      exact not_le_of_gt (paperTau_simplified_strictAnti_lu hlf hκ hv.2 (not_le.mp hlt)) (hmax hv)
    · change paperTau lf (lipConstOn v D) (kappa * lipConstOn v D) ≤
        paperTau lf (lipConstOn u D) (kappa * lipConstOn u D)
      rcases (hmin hv).eq_or_lt with heq | hlt
      · rw [show lipConstOn u D = lipConstOn v D from heq]
      · exact (paperTau_simplified_strictAnti_lu hlf hκ hu hlt).le
  have hext :=
    isMinOn_eLipConstOn_iff_isMinOn_lipConstOn (S := S_pos) hu_lip fun v hv ↦ hS_lip v hv.1
  exact ⟨hreal.trans hext.symm, hreal⟩

/-- Equivalence between maximizing `tauTilde lf (lipConstOn · D) M lainv` and minimizing
`eLipConstOn · D` (and `lipConstOn · D`) on `{v ∈ S | 0 < lipConstOn v D}` for Lipschitz
controllers `S`. -/
theorem isMaxOn_tauTilde_iff_isMinOn_lipConstOn {E U : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace U] {lf M lainv : ℝ} (hlf : 0 < lf) (hM : 0 < M) (hlainv : 0 < lainv)
    {S : Set (E → U)} {D : Set E} {u : E → U}
    (hu_lip : ∃ L : ℝ≥0, LipschitzOnWith L u D)
    (hS_lip : ∀ v ∈ S, ∃ L : ℝ≥0, LipschitzOnWith L v D)
    (hu : 0 < lipConstOn u D) :
    let S_pos : Set (E → U) := {v ∈ S | 0 < lipConstOn v D}
    (IsMaxOn (fun v ↦ tauTilde lf (lipConstOn v D) M lainv) S_pos u ↔
      IsMinOn (fun v ↦ eLipConstOn v D) S_pos u) ∧
    (IsMaxOn (fun v ↦ tauTilde lf (lipConstOn v D) M lainv) S_pos u ↔
      IsMinOn (fun v ↦ lipConstOn v D) S_pos u) := by
  simpa only [tauTilde_apply] using
    isMaxOn_paperTau_simplified_iff_isMinOn_lipConstOn hlf (mul_pos (mul_pos hM hlf) hlainv)
      hu_lip hS_lip hu

/-- **Extended-real unconstrained optimal-scheduling reduction**: over all functions (with
non-Lipschitz maps assigned `eLipConstOn · D = ⊤`), constrained minimization of `eLipConstOn · D`
over `stabilizingControllers f₀ V D` is equivalent to unconstrained minimization of
`eLipConstOn (stabProj f₀ V ·) D` over `univ`. -/
theorem isMinOn_eLipConstOn_stabilizing_iff_projected {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f₀ : E → E} {V : E → ℝ} {D : Set E}
    (hzero : ∀ w : E → E, ∀ x ∈ D, gradient V x = 0 → ⟪gradient V x, f₀ x + w x⟫ + V x ≤ 0) :
    (∀ u ∈ stabilizingControllers f₀ V D,
      IsMinOn (fun w ↦ eLipConstOn w D) (stabilizingControllers f₀ V D) u →
        IsMinOn (fun v ↦ eLipConstOn (stabProj f₀ V v) D) univ u ∧
          ∀ x ∈ D, stabProj f₀ V u x = u x) ∧
    (∀ v₀ : E → E,
      IsMinOn (fun v ↦ eLipConstOn (stabProj f₀ V v) D) univ v₀ →
        stabProj f₀ V v₀ ∈ stabilizingControllers f₀ V D ∧
          IsMinOn (fun w ↦ eLipConstOn w D) (stabilizingControllers f₀ V D)
            (stabProj f₀ V v₀)) := by
  refine ⟨fun u hu hu_min ↦ ⟨fun v _ ↦ ?_, stabProj_eq_self hu⟩,
    fun v₀ hv₀_min ↦ ⟨stabProj_mem_stabilizingControllers_of_ne (hzero v₀), fun w hw ↦ ?_⟩⟩
  · change eLipConstOn (stabProj f₀ V u) D ≤ eLipConstOn (stabProj f₀ V v) D
    rw [eLipConstOn_congr (stabProj_eq_self hu)]
    exact hu_min (stabProj_mem_stabilizingControllers_of_ne (hzero v))
  · change eLipConstOn (stabProj f₀ V v₀) D ≤ eLipConstOn w D
    rw [← eLipConstOn_congr (stabProj_eq_self hw)]
    exact hv₀_min (mem_univ w)

/-- **Repaired optimal-scheduling reduction (Lipschitz controllers)**: constrained minimization of
`lipConstOn · D` over Lipschitz stabilizing controllers reduces to unconstrained minimization of
`lipConstOn (stabProj f₀ V ·) D` over candidate controllers whose projection is Lipschitz on `D`. -/
theorem isMinOn_lipConstOn_stabilizing_iff_projected {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f₀ : E → E} {V : E → ℝ} {D : Set E}
    (hzero : ∀ w : E → E, ∀ x ∈ D, gradient V x = 0 → ⟪gradient V x, f₀ x + w x⟫ + V x ≤ 0) :
    let U_lip : Set (E → E) :=
      {w ∈ stabilizingControllers f₀ V D | ∃ L : ℝ≥0, LipschitzOnWith L w D}
    let V_lip : Set (E → E) :=
      {v : E → E | ∃ L : ℝ≥0, LipschitzOnWith L (stabProj f₀ V v) D}
    (∀ u ∈ U_lip,
      IsMinOn (fun w ↦ lipConstOn w D) U_lip u →
        IsMinOn (fun v ↦ lipConstOn (stabProj f₀ V v) D) V_lip u ∧
          ∀ x ∈ D, stabProj f₀ V u x = u x) ∧
    (∀ v₀ ∈ V_lip,
      IsMinOn (fun v ↦ lipConstOn (stabProj f₀ V v) D) V_lip v₀ →
        stabProj f₀ V v₀ ∈ U_lip ∧
          IsMinOn (fun w ↦ lipConstOn w D) U_lip (stabProj f₀ V v₀)) := by
  intro U_lip V_lip
  refine ⟨fun u hu hu_min ↦ ⟨fun v hv ↦ ?_, stabProj_eq_self hu.1⟩,
    fun v₀ hv₀ hv₀_min ↦
      ⟨⟨stabProj_mem_stabilizingControllers_of_ne (hzero v₀), hv₀⟩, fun w hw ↦ ?_⟩⟩
  · change lipConstOn (stabProj f₀ V u) D ≤ lipConstOn (stabProj f₀ V v) D
    rw [lipConstOn_congr (stabProj_eq_self hu.1)]
    exact hu_min ⟨stabProj_mem_stabilizingControllers_of_ne (hzero v), hv⟩
  · change lipConstOn (stabProj f₀ V v₀) D ≤ lipConstOn w D
    have hproj_w : ∀ x ∈ D, stabProj f₀ V w x = w x := stabProj_eq_self hw.1
    rw [← lipConstOn_congr hproj_w]
    obtain ⟨Lw, hLw⟩ := hw.2
    exact hv₀_min ⟨Lw, lipschitzOnWith_congr hLw fun x hx ↦ (hproj_w x hx).symm⟩

/-- Specialization of `isMinOn_lipConstOn_stabilizing_iff_projected` when `∇V` only possibly
vanishes at `0` and `V 0 = 0` on `D`. -/
theorem isMinOn_lipConstOn_stabilizing_iff_projected_of_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f₀ : E → E} {V : E → ℝ} {D : Set E}
    (hgrad : ∀ x ∈ D \ {0}, gradient V x ≠ 0) (hV0 : (0 : E) ∈ D → V 0 = 0) :
    let U_lip : Set (E → E) :=
      {w ∈ stabilizingControllers f₀ V D | ∃ L : ℝ≥0, LipschitzOnWith L w D}
    let V_lip : Set (E → E) :=
      {v : E → E | ∃ L : ℝ≥0, LipschitzOnWith L (stabProj f₀ V v) D}
    (∀ u ∈ U_lip,
      IsMinOn (fun w ↦ lipConstOn w D) U_lip u →
        IsMinOn (fun v ↦ lipConstOn (stabProj f₀ V v) D) V_lip u ∧
          ∀ x ∈ D, stabProj f₀ V u x = u x) ∧
    (∀ v₀ ∈ V_lip,
      IsMinOn (fun v ↦ lipConstOn (stabProj f₀ V v) D) V_lip v₀ →
        stabProj f₀ V v₀ ∈ U_lip ∧
          IsMinOn (fun w ↦ lipConstOn w D) U_lip (stabProj f₀ V v₀)) :=
  isMinOn_lipConstOn_stabilizing_iff_projected fun _ x hx hxg ↦ by
    by_cases hx0 : x = 0
    · subst hx0; rw [hxg, inner_zero_left, zero_add, hV0 hx]
    · exact absurd hxg (hgrad x ⟨hx, hx0⟩)

/-- Origin-vanishing variant of `isMinOn_lipConstOn_stabilizing_iff_projected` over Lipschitz
stabilizing controllers vanishing at `0` versus candidate controllers vanishing at `0` whose
projection is Lipschitz on `D`. -/
theorem isMinOn_lipConstOn_stabilizing_iff_projected_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f₀ : E → E} {V : E → ℝ} {D : Set E}
    (hf₀_0 : f₀ 0 = 0) (hV0 : V 0 = 0) (hgrad : ∀ x ∈ D \ {0}, gradient V x ≠ 0) :
    let U₀ : Set (E → E) :=
      {w ∈ stabilizingControllers f₀ V D | w 0 = 0 ∧ ∃ L : ℝ≥0, LipschitzOnWith L w D}
    let V₀ : Set (E → E) :=
      {v : E → E | v 0 = 0 ∧ ∃ L : ℝ≥0, LipschitzOnWith L (stabProj f₀ V v) D}
    (∀ u ∈ U₀, IsMinOn (fun w ↦ lipConstOn w D) U₀ u →
      IsMinOn (fun v ↦ lipConstOn (stabProj f₀ V v) D) V₀ u ∧
        ∀ x ∈ D, stabProj f₀ V u x = u x) ∧
    (∀ v₀ ∈ V₀, IsMinOn (fun v ↦ lipConstOn (stabProj f₀ V v) D) V₀ v₀ →
      stabProj f₀ V v₀ ∈ U₀ ∧ IsMinOn (fun w ↦ lipConstOn w D) U₀ (stabProj f₀ V v₀)) := by
  intro U₀ V₀
  have hmem_U₀ : ∀ v ∈ V₀, stabProj f₀ V v ∈ U₀ := fun v hv ↦
    ⟨stabProj_mem_stabilizingControllers hgrad fun _ ↦ by simp [hf₀_0, hv.1, hV0],
      stabProj_zero hf₀_0 hv.1 hV0, hv.2⟩
  refine ⟨fun u hu hu_min ↦ ⟨fun v hv ↦ ?_, stabProj_eq_self hu.1⟩,
    fun v₀ hv₀ hv₀_min ↦ ⟨hmem_U₀ v₀ hv₀, fun w hw ↦ ?_⟩⟩
  · change lipConstOn (stabProj f₀ V u) D ≤ lipConstOn (stabProj f₀ V v) D
    rw [lipConstOn_congr (stabProj_eq_self hu.1)]
    exact hu_min (hmem_U₀ v hv)
  · change lipConstOn (stabProj f₀ V v₀) D ≤ lipConstOn w D
    have hproj_w : ∀ x ∈ D, stabProj f₀ V w x = w x := stabProj_eq_self hw.1
    rw [← lipConstOn_congr hproj_w]
    obtain ⟨Lw, hLw⟩ := hw.2.2
    exact hv₀_min ⟨hw.2.1, Lw, lipschitzOnWith_congr hLw fun x hx ↦ (hproj_w x hx).symm⟩

/-- **Direct Lipschitz-candidate unconstrained reduction**: under the hypotheses of
`lipschitzOnWith_stabProj`, every Lipschitz candidate controller `v` vanishing at `0` projects
into `{w ∈ stabilizingControllers f₀ V D | w 0 = 0 ∧ ∃ L, LipschitzOnWith L w D}`, reducing
constrained Lipschitz minimization directly to unconstrained minimization over all Lipschitz
candidate controllers vanishing at `0`. -/
theorem isMinOn_lipConstOn_stabilizing_iff_projected_of_grad_lower {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {D : Set E} {f₀ : E → E}
    {V : E → ℝ} {L_f₀ L_g : ℝ≥0} {c₁ : ℝ}
    (hD : Convex ℝ D) (h0D : (0 : E) ∈ D) (hf₀_0 : f₀ 0 = 0) (hV0 : V 0 = 0)
    (hg0 : gradient V 0 = 0) (hV : ∀ z ∈ D, DifferentiableAt ℝ V z)
    (hf₀ : LipschitzOnWith L_f₀ f₀ D) (hg : LipschitzOnWith L_g (gradient V) D)
    (hc₁ : 0 < c₁) (hgrad_low : ∀ z ∈ D, c₁ * ‖z‖ ≤ ‖gradient V z‖) :
    let U₀ : Set (E → E) :=
      {w ∈ stabilizingControllers f₀ V D | w 0 = 0 ∧ ∃ L : ℝ≥0, LipschitzOnWith L w D}
    let V₀ : Set (E → E) :=
      {v : E → E | v 0 = 0 ∧ ∃ L : ℝ≥0, LipschitzOnWith L v D}
    (∀ u ∈ U₀, IsMinOn (fun w ↦ lipConstOn w D) U₀ u →
      IsMinOn (fun v ↦ lipConstOn (stabProj f₀ V v) D) V₀ u ∧
        ∀ x ∈ D, stabProj f₀ V u x = u x) ∧
    (∀ v₀ ∈ V₀, IsMinOn (fun v ↦ lipConstOn (stabProj f₀ V v) D) V₀ v₀ →
      stabProj f₀ V v₀ ∈ U₀ ∧ IsMinOn (fun w ↦ lipConstOn w D) U₀ (stabProj f₀ V v₀)) := by
  intro U₀ V₀
  have hmem_U₀ : ∀ v ∈ V₀, stabProj f₀ V v ∈ U₀ := fun v hv ↦ by
    obtain ⟨Lv, hLv⟩ := hv.2
    exact ⟨stabProj_mem_stabilizingControllers_of_grad_lower hc₁ hf₀_0 hv.1 hV0 hgrad_low,
      stabProj_zero hf₀_0 hv.1 hV0, Real.toNNReal (stabProjLipBound L_f₀ Lv L_g c₁),
      lipschitzOnWith_stabProj hD h0D hf₀_0 hv.1 hV0 hg0 hV hf₀ hLv hg hc₁ hgrad_low⟩
  refine ⟨fun u hu hu_min ↦ ⟨fun v hv ↦ ?_, stabProj_eq_self hu.1⟩,
    fun v₀ hv₀ hv₀_min ↦ ⟨hmem_U₀ v₀ hv₀, fun w hw ↦ ?_⟩⟩
  · change lipConstOn (stabProj f₀ V u) D ≤ lipConstOn (stabProj f₀ V v) D
    rw [lipConstOn_congr (stabProj_eq_self hu.1)]
    exact hu_min (hmem_U₀ v hv)
  · change lipConstOn (stabProj f₀ V v₀) D ≤ lipConstOn w D
    rw [← lipConstOn_congr (stabProj_eq_self hw.1)]
    exact hv₀_min hw.2

end OptimalScheduling

/-! ## 2. Concrete Non-Vacuity and Source Discrepancy Witnesses -/

section Witnesses

private lemma gradient_half_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (x : E) :
    gradient (fun y : E ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x = x := by
  have h1 : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2)
      (InnerProductSpace.toDual ℝ E ((2 : ℝ) • x)) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.congr_fderiv (by ext dx; simp [two_smul])
  have h2 : HasFDerivAt (fun y : E ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
      (InnerProductSpace.toDual ℝ E x) x :=
    (h1.const_mul (1 / 2 : ℝ)).congr_fderiv <| by
      ext dx; simp [two_smul]; ring
  simpa only [LinearIsometryEquiv.symm_apply_apply] using h2.hasGradientAt.gradient

private lemma stabProj_linear_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (x : E) :
    stabProj id (fun y : E ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) (fun _ ↦ 0) x = (-(3 / 2 : ℝ)) • x := by
  by_cases hx : x = 0
  · subst hx
    rw [stabProj_zero rfl rfl (by simp), smul_zero]
  · have hxn : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
    have hnum : ⟪gradient (fun y : E ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x, id x + 0⟫ +
        (1 / 2 : ℝ) * ‖x‖ ^ 2 = (3 / 2 : ℝ) * ‖x‖ ^ 2 := by
      rw [gradient_half_norm_sq, id_eq, add_zero, real_inner_self_eq_norm_sq]; ring
    rw [stabProj_apply, hnum, gradient_half_norm_sq,
      max_eq_right (by positivity : (0 : ℝ) ≤ (3 / 2 : ℝ) * ‖x‖ ^ 2), zero_sub, ← neg_smul]
    congr 1; field_simp [hxn]

/-- **Concrete Erratum 2 counterexample**: with the source display's `- V x` numerator sign,
`f₀ x = x`, `u x = 0`, `V x = (1 / 2) * ‖x‖ ^ 2` on `EuclideanSpace ℝ (Fin 2)` produces
`-(1 / 2) • x`, which fails to lie in `stabilizingControllers f₀ V univ`. -/
theorem erratum2_counterexample_fin2 :
    let E := EuclideanSpace ℝ (Fin 2)
    let f₀ : E → E := id
    let u : E → E := fun _ ↦ 0
    let V : E → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let rawProj : E → E := fun x ↦
      u x - (max 0 (⟪gradient V x, f₀ x + u x⟫ - V x) / ‖gradient V x‖ ^ 2) • gradient V x
    (∀ x : E, rawProj x = (-(1 / 2 : ℝ)) • x) ∧
      rawProj ∉ stabilizingControllers f₀ V univ := by
  set E := EuclideanSpace ℝ (Fin 2)
  let f₀ : E → E := id
  let u : E → E := fun _ ↦ 0
  let V : E → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  let rawProj : E → E := fun x ↦
    u x - (max 0 (⟪gradient V x, f₀ x + u x⟫ - V x) / ‖gradient V x‖ ^ 2) • gradient V x
  have hraw : ∀ x : E, rawProj x = (-(1 / 2 : ℝ)) • x := fun x ↦ by
    by_cases hx : x = 0
    · subst hx
      change (0 : E) - (max 0 (⟪gradient V 0, f₀ 0 + 0⟫ - V 0) / ‖gradient V 0‖ ^ 2) •
        gradient V 0 = (-(1 / 2 : ℝ)) • (0 : E)
      rw [gradient_half_norm_sq, smul_zero, sub_zero, smul_zero]
    · have hxn : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
      have hnum : ⟪gradient V x, f₀ x + u x⟫ - V x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
        rw [gradient_half_norm_sq]; dsimp [f₀, u, V]
        rw [add_zero, real_inner_self_eq_norm_sq]; ring
      change u x - (max 0 (⟪gradient V x, f₀ x + u x⟫ - V x) / ‖gradient V x‖ ^ 2) •
        gradient V x = (-(1 / 2 : ℝ)) • x
      rw [hnum, gradient_half_norm_sq,
        max_eq_right (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * ‖x‖ ^ 2)]
      dsimp [u]
      rw [zero_sub, ← neg_smul]
      congr 1; field_simp [hxn]
  refine ⟨hraw, fun hmem ↦ ?_⟩
  let x₀ : E := WithLp.toLp 2 ![1, 0]
  have hx₀_norm : ‖x₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [x₀]
  have h0 : ⟪gradient V x₀, f₀ x₀ + rawProj x₀⟫ + V x₀ ≤ 0 := hmem x₀ (mem_univ _)
  rw [hraw x₀, gradient_half_norm_sq] at h0
  dsimp [f₀, V] at h0
  rw [show x₀ + (-(1 / 2 : ℝ)) • x₀ = (1 / 2 : ℝ) • x₀ by module,
    inner_smul_right, real_inner_self_eq_norm_sq, hx₀_norm] at h0
  linarith

/-- **Concrete Erratum 3 counterexample**: on unbounded `D = univ` in `EuclideanSpace ℝ (Fin 2)`,
`stabProj f₀ V u` for `f₀ x = x`, `u x = 0`, `V x = (1 / 2) * ‖x‖ ^ 2` is globally Lipschitz,
showing boundedness of `D` is unnecessary. -/
theorem erratum3_counterexample_fin2 :
    let E := EuclideanSpace ℝ (Fin 2)
    let f₀ : E → E := id
    let u : E → E := fun _ ↦ 0
    let V : E → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    ¬ Bornology.IsBounded (univ : Set E) ∧
      LipschitzOnWith (3 / 2 : ℝ≥0) (stabProj f₀ V u) univ := by
  set E := EuclideanSpace ℝ (Fin 2)
  let f₀ : E → E := id
  let u : E → E := fun _ ↦ 0
  let V : E → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  have hproj : ∀ x : E, stabProj f₀ V u x = (-(3 / 2 : ℝ)) • x := stabProj_linear_half_norm_sq
  refine ⟨fun hbdd ↦ ?_, LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_⟩
  · obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : E)
    let v : E := WithLp.toLp 2 ![|R| + 1, 0]
    have hv := hR (mem_univ v)
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq] at hv
    have hv_norm : √(∑ i : Fin 2, ‖v.ofLp i‖ ^ 2) = |R| + 1 := by
      rw [Fin.sum_univ_two]
      simp only [v, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs, norm_zero, zero_pow two_ne_zero,
        add_zero]
      exact Real.sqrt_sq (by positivity)
    rw [hv_norm] at hv
    linarith [le_abs_self R]
  · rw [hproj x, hproj y, dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    norm_cast

private lemma gradient_quartic_fin2 (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦
      (1 / 2 : ℝ) * (y.ofLp 0) ^ 2 + (1 / 4 : ℝ) * (y.ofLp 1) ^ 4) x =
      WithLp.toLp 2 ![x.ofLp 0, (x.ofLp 1) ^ 3] := by
  let V : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun y ↦ (1 / 2 : ℝ) * (y.ofLp 0) ^ 2 + (1 / 4 : ℝ) * (y.ofLp 1) ^ 4
  let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x.ofLp 0, (x.ofLp 1) ^ 3]
  have hp0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hp1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hd0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (y.ofLp 0) ^ 2)
      ((x.ofLp 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x := by
    refine ((hp0.pow 2).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext dy; simp; ring
  have hd1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 4 : ℝ) * (y.ofLp 1) ^ 4)
      (((x.ofLp 1) ^ 3) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
    refine ((hp1.pow 4).const_mul (1 / 4 : ℝ)).congr_fderiv ?_
    ext dy; simp; ring
  have hd : HasFDerivAt V (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) g) x := by
    refine (hd0.add hd1).congr_fderiv ?_
    ext dy
    simp only [add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_two, g, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  simpa only [LinearIsometryEquiv.symm_apply_apply] using hd.hasGradientAt.gradient

private lemma ofLp_sub_apply {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (a - b).ofLp i = a.ofLp i - b.ofLp i := rfl

private lemma ofLp_add_apply {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (a + b).ofLp i = a.ofLp i + b.ofLp i := rfl

private lemma ofLp_neg_apply {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (-a).ofLp i = -(a.ofLp i) := rfl

private lemma ofLp_smul_apply {n : ℕ} (c : ℝ) (a : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (c • a).ofLp i = c * a.ofLp i := rfl

/-- **Concrete Erratum 4 counterexample**: on the bounded convex open ball `D = ball 0 1` in
`EuclideanSpace ℝ (Fin 2)`, with linear `f₀ (x₁, x₂) = (x₂, 0)`, `u = 0`, and positive-definite
quartic Lyapunov function `V (x₁, x₂) = (1 / 2) x₁ ^ 2 + (1 / 4) x₂ ^ 4`, `stabProj f₀ V u` is
not Lipschitz on `D`. -/
theorem erratum4_counterexample_fin2 :
    let E := EuclideanSpace ℝ (Fin 2)
    let D : Set E := Metric.ball 0 1
    let f₀ : E → E := fun x ↦ WithLp.toLp 2 ![x.ofLp 1, 0]
    let u : E → E := fun _ ↦ 0
    let V : E → ℝ := fun x ↦ (1 / 2 : ℝ) * (x.ofLp 0) ^ 2 + (1 / 4 : ℝ) * (x.ofLp 1) ^ 4
    Bornology.IsBounded D ∧ Convex ℝ D ∧ (0 : E) ∈ D ∧
      f₀ 0 = 0 ∧ u 0 = 0 ∧ V 0 = 0 ∧
      (∀ z ∈ D, (1 / 8 : ℝ) * ‖z‖ ^ 4 ≤ V z) ∧
      (∀ z ∈ D \ {0}, gradient V z ≠ 0) ∧
      (∀ L : ℝ≥0, ¬ LipschitzOnWith L (stabProj f₀ V u) D) := by
  intro E D f₀ u V
  have hV_coerc : ∀ z ∈ D, (1 / 8 : ℝ) * ‖z‖ ^ 4 ≤ V z := fun z hz ↦ by
    have hzn_lt : ‖z‖ < 1 := by simpa [D, Metric.mem_ball, dist_zero_right] using hz
    have hsq : ‖z‖ ^ 2 = (z.ofLp 0) ^ 2 + (z.ofLp 1) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have h4 : ‖z‖ ^ 4 = ((z.ofLp 0) ^ 2 + (z.ofLp 1) ^ 2) ^ 2 := by
      rw [show ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 by ring, hsq]
    have hx0_le : (z.ofLp 0) ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg z, sq_nonneg (z.ofLp 1)]
    dsimp only [V]; rw [h4]
    nlinarith [sq_nonneg ((z.ofLp 0) ^ 2 - (z.ofLp 1) ^ 2), sq_nonneg (z.ofLp 0)]
  have hgrad_ne : ∀ z ∈ D \ {0}, gradient V z ≠ 0 := fun z hz hgz ↦ by
    rw [gradient_quartic_fin2] at hgz
    have h0 : z.ofLp 0 = 0 := by
      have := congrArg (fun v : E ↦ v.ofLp 0) hgz; simpa using this
    have h1 : (z.ofLp 1) ^ 3 = 0 := by
      have := congrArg (fun v : E ↦ v.ofLp 1) hgz; simpa using this
    have h1' : z.ofLp 1 = 0 := (pow_eq_zero_iff (by norm_num : 3 ≠ 0)).mp h1
    apply hz.2
    ext i; fin_cases i <;> simp [h0, h1']
  refine ⟨Metric.isBounded_ball, convex_ball _ _, Metric.mem_ball_self zero_lt_one,
    by ext i; fin_cases i <;> simp [f₀], rfl, by simp [V], hV_coerc, hgrad_ne, fun L hL ↦ ?_⟩
  let t : ℝ := 1 / (2 * ((L : ℝ) + 2))
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have ht_le : t ≤ 1 / 4 := by
    dsimp [t]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [L.coe_nonneg]
  let xt : E := WithLp.toLp 2 ![t ^ 2, t]
  let yt : E := WithLp.toLp 2 ![0, t]
  have hxt_mem : xt ∈ D := by
    rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
    rw [Real.sqrt_lt' zero_lt_one, one_pow, Fin.sum_univ_two]
    simp only [xt, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
    have ht2 : t ^ 2 ≤ 1 / 16 := by nlinarith
    have ht4 : (t ^ 2) ^ 2 ≤ 1 / 256 := by nlinarith
    linarith
  have hyt_mem : yt ∈ D := by
    rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [yt, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs, zero_pow two_ne_zero, zero_add]
    rw [Real.sqrt_sq ht_pos.le]; linarith
  have hg_y : gradient V yt = WithLp.toLp 2 ![0, t ^ 3] := by
    have h := gradient_quartic_fin2 yt
    simpa only [V, yt, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] using h
  have hpy0 : (stabProj f₀ V u yt).ofLp 0 = 0 := by
    rw [stabProj_apply, hg_y]
    dsimp only [u, E]
    rw [zero_sub, ofLp_neg_apply, ofLp_smul_apply]
    simp
  have hg_x : gradient V xt = WithLp.toLp 2 ![t ^ 2, t ^ 3] := by
    have h := gradient_quartic_fin2 xt
    simpa only [V, xt, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] using h
  have hinner_x : ⟪gradient V xt, f₀ xt + u xt⟫ + V xt = t ^ 3 + (3 / 4 : ℝ) * t ^ 4 := by
    rw [hg_x]
    have hf0_xt : f₀ xt + u xt = WithLp.toLp 2 ![t, 0] := by
      ext i; fin_cases i <;> simp [f₀, u, xt]
    rw [hf0_xt, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, V, xt]
    ring
  have hgn_x : ‖gradient V xt‖ ^ 2 = t ^ 4 * (1 + t ^ 2) := by
    rw [hg_x, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.norm_eq_abs, sq_abs]
    ring
  have hpx0 : (stabProj f₀ V u xt).ofLp 0 =
      -((t ^ 3 + (3 / 4 : ℝ) * t ^ 4) / (t ^ 4 * (1 + t ^ 2)) * t ^ 2) := by
    rw [stabProj_apply, hinner_x, hgn_x, hg_x,
      max_eq_right (by positivity : (0 : ℝ) ≤ t ^ 3 + (3 / 4 : ℝ) * t ^ 4)]
    dsimp only [u, E]
    rw [zero_sub, ofLp_neg_apply, ofLp_smul_apply]
    simp
  have hpx_abs : t / 2 ≤ |(stabProj f₀ V u xt).ofLp 0 - (stabProj f₀ V u yt).ofLp 0| := by
    rw [hpx0, hpy0, sub_zero, abs_neg,
      abs_of_nonneg (by positivity :
        0 ≤ (t ^ 3 + (3 / 4 : ℝ) * t ^ 4) / (t ^ 4 * (1 + t ^ 2)) * t ^ 2)]
    rw [show (t ^ 3 + (3 / 4 : ℝ) * t ^ 4) / (t ^ 4 * (1 + t ^ 2)) * t ^ 2 =
        (t + (3 / 4 : ℝ) * t ^ 2) / (1 + t ^ 2) by field_simp [ht_pos.ne']]
    rw [le_div_iff₀ (by positivity : 0 < 1 + t ^ 2)]
    nlinarith [sq_nonneg t]
  have hcoord : |(stabProj f₀ V u xt).ofLp 0 - (stabProj f₀ V u yt).ofLp 0| ≤
      ‖stabProj f₀ V u xt - stabProj f₀ V u yt‖ := by
    have h1 := PiLp.norm_apply_le (stabProj f₀ V u xt - stabProj f₀ V u yt) 0
    rwa [ofLp_sub_apply, Real.norm_eq_abs] at h1
  have hdist_xy : dist xt yt = t ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hsub0 : (xt - yt).ofLp 0 = t ^ 2 := by
      change (xt.ofLp 0) - (yt.ofLp 0) = t ^ 2; simp [xt, yt]
    have hsub1 : (xt - yt).ofLp 1 = 0 := by
      change (xt.ofLp 1) - (yt.ofLp 1) = 0; simp [xt, yt]
    rw [hsub0, hsub1, Real.norm_eq_abs, sq_abs, norm_zero, zero_pow two_ne_zero, add_zero,
      Real.sqrt_sq (sq_nonneg t)]
  have hlip := hL.dist_le_mul xt hxt_mem yt hyt_mem
  rw [dist_eq_norm, hdist_xy] at hlip
  have hcontra : t / 2 ≤ (L : ℝ) * t ^ 2 := hpx_abs.trans (hcoord.trans hlip)
  have hcontra' : 1 / 2 ≤ (L : ℝ) * t := by nlinarith [ht_pos]
  have hlt : (L : ℝ) * t < 1 / 2 := by
    dsimp [t]
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    linarith [L.coe_nonneg]
  linarith

private lemma exp_quarter_lt_two : Real.exp (1 / 4 : ℝ) < 2 := by
  have h4 : (Real.exp (1 / 4 : ℝ)) ^ 4 < (2 : ℝ) ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num; exact Real.exp_one_lt_d9.trans (by norm_num)
  by_contra hle; push Not at hle
  have : (2 : ℝ) ^ 4 ≤ (Real.exp (1 / 4 : ℝ)) ^ 4 := by gcongr
  linarith

private lemma flow_zoh_linear_proj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (hvf : ∀ xHold : E, LipschitzWith 1
      (etcStepField (affineControlField (id : E → E))
        (stabProj id (fun y : E ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) (fun _ ↦ 0)) xHold))
    (y₀ : E) (s : ℝ) :
    TauCeti.flowOfLipschitz (etcStepField (affineControlField (id : E → E))
      (stabProj id (fun y : E ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) (fun _ ↦ 0)) y₀) (hvf y₀) s y₀ =
      ((3 - Real.exp s) / 2) • y₀ := by
  let γ : ℝ → E := fun r ↦ ((3 - Real.exp r) / 2) • y₀
  have hγ : ∀ r : ℝ,
      HasDerivAt γ (etcStepField (affineControlField (id : E → E))
        (stabProj id (fun y : E ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) (fun _ ↦ 0)) y₀ (γ r)) r := fun r ↦ by
    have hd : HasDerivAt (fun r : ℝ ↦ (3 - Real.exp r) / 2) (-(Real.exp r) / 2) r := by
      simpa using ((hasDerivAt_const r (3 : ℝ)).fun_sub (Real.hasDerivAt_exp r)).div_const 2
    refine (hd.smul_const y₀).congr_deriv ?_
    simp only [etcStepField_apply, affineControlField_apply, id_eq, stabProj_linear_half_norm_sq,
      γ, ← add_smul]
    congr 1; ring
  have huniq := (TauCeti.eq_flowOfLipschitz (hvf y₀) hγ s).symm
  simpa only [γ, Real.exp_zero, show (3 - (1 : ℝ)) / 2 = 1 by norm_num, one_smul] using huniq

private lemma eventFunc1_linear_proj_nonpos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {xHold : E} {Δ : ℝ} (hΔ : Δ ∈ Icc (0 : ℝ) (1 / 4)) :
    let V : E → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2
    let uπ := stabProj (id : E → E) V (fun _ ↦ 0)
    let xs : E := ((3 - Real.exp Δ) / 2) • xHold
    eventFunc1 V (affineControlField id) uπ (1 / 2) xs (xHold - xs) ≤ 0 := by
  dsimp only
  set φ : ℝ := (3 - Real.exp Δ) / 2
  have hφ_pos : 0 < φ := by
    dsimp only [φ]; linarith [(Real.exp_le_exp.mpr hΔ.2).trans exp_quarter_lt_two.le]
  have hφ_le : φ ≤ 1 := by
    dsimp only [φ]; linarith [Real.one_le_exp hΔ.1]
  have hdiff : affineControlField (id : E → E) (φ • xHold)
      (stabProj id (fun y : E ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) (fun _ ↦ 0)
        (φ • xHold + (xHold - φ • xHold))) -
      affineControlField (id : E → E) (φ • xHold)
        (stabProj id (fun y : E ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) (fun _ ↦ 0) (φ • xHold)) =
      (-(3 / 2 : ℝ) * (1 - φ)) • xHold := by
    rw [add_sub_cancel, affineControlField_apply, affineControlField_apply, add_sub_add_left_eq_sub,
      stabProj_linear_half_norm_sq, stabProj_linear_half_norm_sq, smul_smul, ← sub_smul]
    congr 1; ring
  rw [eventFunc1_apply, hdiff, gradient_half_norm_sq, inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq, starRingEnd_apply, star_trivial, norm_smul,
    Real.norm_of_nonneg hφ_pos.le, mul_pow]
  have hcoeff : φ * (-(3 / 2 : ℝ) * (1 - φ)) - (1 / 2 : ℝ) * ((1 / 2 : ℝ) * φ ^ 2) ≤ 0 := by
    nlinarith
  have hfac : φ * (-(3 / 2 : ℝ) * (1 - φ) * ‖xHold‖ ^ 2) -
      1 / 2 * (1 / 2 * (φ ^ 2 * ‖xHold‖ ^ 2)) =
      (φ * (-(3 / 2 : ℝ) * (1 - φ)) - (1 / 2 : ℝ) * ((1 / 2 : ℝ) * φ ^ 2)) * ‖xHold‖ ^ 2 := by
    ring
  rw [hfac]
  exact mul_nonpos_of_nonpos_of_nonneg hcoeff (sq_nonneg _)

private lemma exp_decay_bounds_rescaled {E : Type*} [NormedAddCommGroup E] {x : ℝ → E} {x₀ : E}
    (V : E → ℝ) (hV0 : ∀ z, V z = (1 / 2 : ℝ) * ‖z‖ ^ 2) (hx0 : x 0 = x₀)
    (hdec : ∀ t ≥ (0 : ℝ),
      V (x t) ≤ V (x 0) * Real.exp (-(1 - (1 / 2 : ℝ)) * (t - 0)) ∧
        ‖x t‖ ≤ (V (x 0) / (1 / 2 : ℝ)) ^ ((1 : ℝ) / 2) *
          Real.exp (-((1 - (1 / 2 : ℝ)) / 2) * (t - 0))) :
    ∀ t ≥ (0 : ℝ), V (x t) ≤ V x₀ * Real.exp (-(1 / 2 : ℝ) * t) ∧
      ‖x t‖ ≤ ‖x₀‖ * Real.exp (-(1 / 4 : ℝ) * t) := fun t ht ↦ by
  have h1 := (hdec t ht).1
  have h2 := (hdec t ht).2
  have hpow : (V (x 0) / (1 / 2 : ℝ)) ^ ((1 : ℝ) / 2) = ‖x₀‖ := by
    rw [hx0, hV0]
    rw [show ((1 / 2 : ℝ) * ‖x₀‖ ^ 2) / (1 / 2 : ℝ) = ‖x₀‖ ^ (2 : ℝ) by
        norm_cast; field_simp, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  rw [hx0, sub_zero] at h1
  rw [sub_zero, hpow] at h2
  refine ⟨?_, ?_⟩
  · simpa only [show -(1 - (1 / 2 : ℝ)) = -(1 / 2 : ℝ) by norm_num] using h1
  · simpa only [show -((1 - (1 / 2 : ℝ)) / 2) = -(1 / 4 : ℝ) by norm_num] using h2

/-- **Concrete Erratum 5 counterexample**: on `EuclideanSpace ℝ (Fin 2)` with unstable plant
`f₀ (x₁, x₂) = (x₁, -5 x₂)`, `V x = (1 / 2) * ‖x‖ ^ 2`, `α r = (1 / 4) * r ^ 2`, and
`γ r = 4 * r ^ 2`, the controller `u₁ (x₁, x₂) = (-(3 / 2) x₁, 0)` minimizes `lipConstOn · univ`
over `{w ∈ stabilizingControllers f₀ V univ | w 0 = 0 ∧ ∃ L, LipschitzOnWith L w univ}` (with
Lipschitz constant `3 / 2`), whereas `u₂ (x₁, x₂) = (-(3 / 2) x₁, 2 x₂)` lies in the same class
with strictly larger Lipschitz constant `2 > 3 / 2`, yet `u₂` achieves a strictly larger uniform
minimal inter-event time `(1 / 5) * log (3 / 2) > (1 / 5) * log (5 / 4)` under `eventFuncThm31`
for every nonzero initial state (while `u₁` triggers at `(1 / 5) * log (5 / 4)` from `(0, 1)`). -/
theorem erratum5_counterexample_fin2 :
    let E := EuclideanSpace ℝ (Fin 2)
    let f₀ : E → E := fun x ↦ WithLp.toLp 2 ![x.ofLp 0, -5 * x.ofLp 1]
    let V : E → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let α : ℝ → ℝ := fun r ↦ (1 / 4 : ℝ) * r ^ 2
    let γ : ℝ → ℝ := fun r ↦ 4 * r ^ 2
    let u₁ : E → E := fun x ↦ WithLp.toLp 2 ![-(3 / 2 : ℝ) * x.ofLp 0, 0]
    let u₂ : E → E := fun x ↦ WithLp.toLp 2 ![-(3 / 2 : ℝ) * x.ofLp 0, 2 * x.ofLp 1]
    let S : Set (E → E) :=
      {w ∈ stabilizingControllers f₀ V univ | w 0 = 0 ∧ ∃ L : ℝ≥0, LipschitzOnWith L w univ}
    let hvf₀ : LipschitzWith 5 f₀ := LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (norm_nonneg _))
      rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      change (a.ofLp 0 - b.ofLp 0) ^ 2 + (-5 * a.ofLp 1 - -5 * b.ofLp 1) ^ 2 ≤
        ((5 : ℝ≥0) : ℝ) ^ 2 * ((a.ofLp 0 - b.ofLp 0) ^ 2 + (a.ofLp 1 - b.ofLp 1) ^ 2)
      norm_num
      nlinarith [sq_nonneg (a.ofLp 0 - b.ofLp 0), sq_nonneg (a.ofLp 1 - b.ofLp 1)]
    let hvf₁ := etcStepField_affineControlField_lipschitzWith u₁ hvf₀
    let hvf₂ := etcStepField_affineControlField_lipschitzWith u₂ hvf₀
    let τ₁ : ℝ := (1 / 5 : ℝ) * Real.log (5 / 4)
    let τ₂ : ℝ := (1 / 5 : ℝ) * Real.log (3 / 2)
    let e₁ : E := WithLp.toLp 2 ![0, 1]
    u₁ ∈ S ∧ u₂ ∈ S ∧
      lipConstOn u₁ univ = 3 / 2 ∧ lipConstOn u₂ univ = 2 ∧
      IsMinOn (fun w ↦ lipConstOn w univ) S u₁ ∧
      ¬ IsMinOn (fun w ↦ lipConstOn w univ) S u₂ ∧
      (∀ z e : E, ⟪gradient V z, affineControlField f₀ z (u₁ (z + e))⟫ ≤ -α ‖z‖ + γ ‖e‖) ∧
      (∀ z e : E, ⟪gradient V z, affineControlField f₀ z (u₂ (z + e))⟫ ≤ -α ‖z‖ + γ ‖e‖) ∧
      τ₁ < τ₂ ∧
      firstTriggerTime (eventFuncThm31 α γ)
        (fun t ↦ TauCeti.flowOfLipschitz (etcStepField (affineControlField f₀) u₁ e₁)
          (hvf₁ e₁) t e₁) 0 = τ₁ ∧
      (∀ y₀ : E, y₀ ≠ 0 → ∀ t ∈ Ico (0 : ℝ) τ₂,
        0 < eventFuncThm31 α γ
          (TauCeti.flowOfLipschitz (etcStepField (affineControlField f₀) u₂ y₀) (hvf₂ y₀) t y₀)
          (y₀ - TauCeti.flowOfLipschitz (etcStepField (affineControlField f₀) u₂ y₀)
            (hvf₂ y₀) t y₀)) := by
  intro E f₀ V α γ u₁ u₂ S hvf₀ hvf₁ hvf₂ τ₁ τ₂ e₁
  have hnorm_sq : ∀ z : E, ‖z‖ ^ 2 = (z.ofLp 0) ^ 2 + (z.ofLp 1) ^ 2 := fun z ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hinner_fin2 : ∀ a b : E, ⟪a, b⟫ = a.ofLp 0 * b.ofLp 0 + a.ofLp 1 * b.ofLp 1 := fun a b ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two, mul_comm]
  have hu₁_stab : u₁ ∈ stabilizingControllers f₀ V univ := fun z _ ↦ by
    rw [gradient_half_norm_sq, hinner_fin2]
    dsimp only [V, f₀, u₁]
    rw [hnorm_sq]
    change z.ofLp 0 * (z.ofLp 0 + -(3 / 2 : ℝ) * z.ofLp 0) +
      z.ofLp 1 * (-5 * z.ofLp 1 + 0) + 1 / 2 * (z.ofLp 0 ^ 2 + z.ofLp 1 ^ 2) ≤ 0
    nlinarith [sq_nonneg (z.ofLp 1)]
  have hu₂_stab : u₂ ∈ stabilizingControllers f₀ V univ := fun z _ ↦ by
    rw [gradient_half_norm_sq, hinner_fin2]
    dsimp only [V, f₀, u₂]
    rw [hnorm_sq]
    change z.ofLp 0 * (z.ofLp 0 + -(3 / 2 : ℝ) * z.ofLp 0) +
      z.ofLp 1 * (-5 * z.ofLp 1 + 2 * z.ofLp 1) + 1 / 2 * (z.ofLp 0 ^ 2 + z.ofLp 1 ^ 2) ≤ 0
    nlinarith [sq_nonneg (z.ofLp 1)]
  have hu₁_0 : u₁ 0 = 0 := by ext i; fin_cases i <;> simp [u₁]
  have hu₂_0 : u₂ 0 = 0 := by ext i; fin_cases i <;> simp [u₂]
  have hu₁_lip : LipschitzOnWith (3 / 2 : ℝ≥0) u₁ univ :=
    LipschitzOnWith.of_dist_le_mul fun a _ b _ ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      refine le_of_sq_le_sq ?_ (mul_nonneg (by positivity) (norm_nonneg _))
      rw [mul_pow, hnorm_sq, hnorm_sq]
      change (-(3 / 2 : ℝ) * a.ofLp 0 - -(3 / 2 : ℝ) * b.ofLp 0) ^ 2 + ((0 : ℝ) - 0) ^ 2 ≤
        ((3 / 2 : ℝ≥0) : ℝ) ^ 2 * ((a.ofLp 0 - b.ofLp 0) ^ 2 + (a.ofLp 1 - b.ofLp 1) ^ 2)
      norm_num
      nlinarith [sq_nonneg (a.ofLp 0 - b.ofLp 0), sq_nonneg (a.ofLp 1 - b.ofLp 1)]
  have hu₂_lip : LipschitzOnWith (2 : ℝ≥0) u₂ univ :=
    LipschitzOnWith.of_dist_le_mul fun a _ b _ ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      refine le_of_sq_le_sq ?_ (mul_nonneg (by positivity) (norm_nonneg _))
      rw [mul_pow, hnorm_sq, hnorm_sq]
      change (-(3 / 2 : ℝ) * a.ofLp 0 - -(3 / 2 : ℝ) * b.ofLp 0) ^ 2 +
          (2 * a.ofLp 1 - 2 * b.ofLp 1) ^ 2 ≤
        ((2 : ℝ≥0) : ℝ) ^ 2 * ((a.ofLp 0 - b.ofLp 0) ^ 2 + (a.ofLp 1 - b.ofLp 1) ^ 2)
      norm_num
      nlinarith [sq_nonneg (a.ofLp 0 - b.ofLp 0), sq_nonneg (a.ofLp 1 - b.ofLp 1)]
  have hu₁_mem : u₁ ∈ S := ⟨hu₁_stab, hu₁_0, 3 / 2, hu₁_lip⟩
  have hu₂_mem : u₂ ∈ S := ⟨hu₂_stab, hu₂_0, 2, hu₂_lip⟩
  have hw_lower : ∀ w ∈ S, (3 / 2 : ℝ) ≤ lipConstOn w univ := fun w hw ↦ by
    let e₀ : E := WithLp.toLp 2 ![1, 0]
    have he₀_norm : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₀]
    have hstab_w := hw.1 e₀ (mem_univ _)
    rw [gradient_half_norm_sq, hinner_fin2] at hstab_w
    dsimp only [V, f₀] at hstab_w
    rw [he₀_norm, one_pow] at hstab_w
    have hstab_w' : (1 : ℝ) * (1 + (w e₀).ofLp 0) + 0 * (-5 * 0 + (w e₀).ofLp 1) +
        1 / 2 * 1 ≤ 0 := hstab_w
    have hcoord_le : (3 / 2 : ℝ) ≤ |(w e₀).ofLp 0| := by
      have : (w e₀).ofLp 0 ≤ -(3 / 2 : ℝ) := by linarith
      rw [abs_of_nonpos (by linarith)]; linarith
    have hnorm_w : (3 / 2 : ℝ) ≤ ‖w e₀‖ :=
      hcoord_le.trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (w e₀) 0)
    have hlip_w := lipConstOn_spec hw.2.2 e₀ (mem_univ _) 0 (mem_univ _)
    rw [hw.2.1, dist_zero_right, dist_zero_right, he₀_norm, mul_one] at hlip_w
    exact hnorm_w.trans hlip_w
  have hu₁_lip_eq : lipConstOn u₁ univ = 3 / 2 :=
    le_antisymm (lipConstOn_le (by norm_num) fun a ha b hb ↦ by
      have h := hu₁_lip.dist_le_mul a ha b hb
      simpa only [NNReal.coe_div, NNReal.coe_ofNat] using h) (hw_lower u₁ hu₁_mem)
  have hu₂_lip_eq : lipConstOn u₂ univ = 2 := by
    refine le_antisymm (lipConstOn_le (by norm_num) fun a ha b hb ↦ by
      have h := hu₂_lip.dist_le_mul a ha b hb
      simpa only [NNReal.coe_ofNat] using h) ?_
    have he₁_norm : ‖e₁‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₁]
    have hu₂_e₁ : ‖u₂ e₁‖ = 2 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [u₂, e₁, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_zero, mul_one, norm_zero, zero_pow two_ne_zero, zero_add,
        Real.norm_eq_abs, sq_abs]
      exact Real.sqrt_sq (by norm_num)
    have hlip := lipConstOn_spec hu₂_mem.2.2 e₁ (mem_univ _) 0 (mem_univ _)
    rw [hu₂_0, dist_zero_right, dist_zero_right, he₁_norm, hu₂_e₁, mul_one] at hlip
    exact hlip
  have hu₁_min : IsMinOn (fun w ↦ lipConstOn w univ) S u₁ := fun w hw ↦ by
    change lipConstOn u₁ univ ≤ lipConstOn w univ
    rw [hu₁_lip_eq]; exact hw_lower w hw
  have hu₂_not_min : ¬ IsMinOn (fun w ↦ lipConstOn w univ) S u₂ := fun hmin ↦ by
    have hle : lipConstOn u₂ univ ≤ lipConstOn u₁ univ := hmin hu₁_mem
    linarith
  have hlyap₁ : ∀ z e : E, ⟪gradient V z, affineControlField f₀ z (u₁ (z + e))⟫ ≤
      -α ‖z‖ + γ ‖e‖ := fun z e ↦ by
    rw [gradient_half_norm_sq, affineControlField_apply, hinner_fin2]
    dsimp only [α, γ, f₀, u₁]
    rw [hnorm_sq z, hnorm_sq e]
    change z.ofLp 0 * (z.ofLp 0 + -(3 / 2 : ℝ) * (z.ofLp 0 + e.ofLp 0)) +
        z.ofLp 1 * (-5 * z.ofLp 1 + 0) ≤
      -(1 / 4 * (z.ofLp 0 ^ 2 + z.ofLp 1 ^ 2)) + 4 * (e.ofLp 0 ^ 2 + e.ofLp 1 ^ 2)
    nlinarith [sq_nonneg (z.ofLp 0 / 2 + 3 * e.ofLp 0 / 2), sq_nonneg (z.ofLp 1),
      sq_nonneg (e.ofLp 0), sq_nonneg (e.ofLp 1)]
  have hlyap₂ : ∀ z e : E, ⟪gradient V z, affineControlField f₀ z (u₂ (z + e))⟫ ≤
      -α ‖z‖ + γ ‖e‖ := fun z e ↦ by
    rw [gradient_half_norm_sq, affineControlField_apply, hinner_fin2]
    dsimp only [α, γ, f₀, u₂]
    rw [hnorm_sq z, hnorm_sq e]
    change z.ofLp 0 * (z.ofLp 0 + -(3 / 2 : ℝ) * (z.ofLp 0 + e.ofLp 0)) +
        z.ofLp 1 * (-5 * z.ofLp 1 + 2 * (z.ofLp 1 + e.ofLp 1)) ≤
      -(1 / 4 * (z.ofLp 0 ^ 2 + z.ofLp 1 ^ 2)) + 4 * (e.ofLp 0 ^ 2 + e.ofLp 1 ^ 2)
    nlinarith [sq_nonneg (z.ofLp 0 / 2 + 3 * e.ofLp 0 / 2), sq_nonneg (z.ofLp 1 - e.ofLp 1),
      sq_nonneg (z.ofLp 1), sq_nonneg (e.ofLp 0), sq_nonneg (e.ofLp 1)]
  have hτ_lt : τ₁ < τ₂ :=
    mul_lt_mul_of_pos_left (Real.log_lt_log (by norm_num) (by norm_num)) (by norm_num)
  have hflow₁ : ∀ t : ℝ,
      TauCeti.flowOfLipschitz (etcStepField (affineControlField f₀) u₁ e₁) (hvf₁ e₁) t e₁ =
        Real.exp (-5 * t) • e₁ := fun t ↦ by
    let φ : ℝ → E := fun r ↦ Real.exp (-5 * r) • e₁
    have hφ : ∀ r : ℝ, HasDerivAt φ (etcStepField (affineControlField f₀) u₁ e₁ (φ r)) r :=
      fun r ↦ by
        have hd : HasDerivAt (fun r : ℝ ↦ Real.exp (-5 * r)) (-5 * Real.exp (-5 * r)) r := by
          simpa [mul_comm] using ((hasDerivAt_id r).const_mul (-5 : ℝ)).exp
        refine (hd.smul_const e₁).congr_deriv ?_
        ext i; fin_cases i
        · change (-5 * Real.exp (-5 * r)) * 0 = Real.exp (-5 * r) * 0 + -(3 / 2 : ℝ) * 0; ring
        · change (-5 * Real.exp (-5 * r)) * 1 = -5 * (Real.exp (-5 * r) * 1) + 0; ring
    simpa only [φ, mul_zero, Real.exp_zero, one_smul] using
      (TauCeti.eq_flowOfLipschitz (hvf₁ e₁) hφ t).symm
  have htrig₁ : firstTriggerTime (eventFuncThm31 α γ)
      (fun t ↦ TauCeti.flowOfLipschitz (etcStepField (affineControlField f₀) u₁ e₁)
        (hvf₁ e₁) t e₁) 0 = τ₁ := by
    have hev₁ : ∀ t : ℝ,
        eventFuncThm31 α γ
          (TauCeti.flowOfLipschitz (etcStepField (affineControlField f₀) u₁ e₁) (hvf₁ e₁) t e₁)
          (TauCeti.flowOfLipschitz (etcStepField (affineControlField f₀) u₁ e₁) (hvf₁ e₁) 0 e₁ -
            TauCeti.flowOfLipschitz (etcStepField (affineControlField f₀) u₁ e₁) (hvf₁ e₁) t e₁) =
        (1 / 4 : ℝ) * (5 * Real.exp (-5 * t) - 4) * (4 - 3 * Real.exp (-5 * t)) := fun t ↦ by
      rw [hflow₁ t, hflow₁ 0, mul_zero, Real.exp_zero, one_smul, eventFuncThm31_apply]
      dsimp only [α, γ]
      rw [hnorm_sq, hnorm_sq]
      change (1 / 4 : ℝ) * ((Real.exp (-5 * t) * 0) ^ 2 + (Real.exp (-5 * t) * 1) ^ 2) -
          4 * ((0 - Real.exp (-5 * t) * 0) ^ 2 + (1 - Real.exp (-5 * t) * 1) ^ 2) = _
      ring
    have hτ₁_pos : 0 < τ₁ := mul_pos (by norm_num) (Real.log_pos (by norm_num))
    have hexp_τ₁ : Real.exp (-5 * τ₁) = 4 / 5 := by
      rw [show -5 * τ₁ = -Real.log (5 / 4) by dsimp only [τ₁]; ring, Real.exp_neg,
        Real.exp_log (by norm_num)]; norm_num
    have hset : {t : ℝ | 0 < t ∧
        eventFuncThm31 α γ
          (TauCeti.flowOfLipschitz (etcStepField (affineControlField f₀) u₁ e₁) (hvf₁ e₁) t e₁)
          (TauCeti.flowOfLipschitz (etcStepField (affineControlField f₀) u₁ e₁) (hvf₁ e₁) 0 e₁ -
            TauCeti.flowOfLipschitz (etcStepField (affineControlField f₀) u₁ e₁) (hvf₁ e₁) t e₁) =
          0} = {τ₁} := by
      ext t
      rw [Set.mem_ofPred_eq, Set.mem_singleton_iff, hev₁ t]
      constructor
      · rintro ⟨ht_pos, hzero⟩
        have hexp_lt1 : Real.exp (-5 * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        have hfac2 : 0 < 4 - 3 * Real.exp (-5 * t) := by linarith
        have hfac1 : 5 * Real.exp (-5 * t) - 4 = 0 := by nlinarith
        have heq_exp : Real.exp (-5 * t) = Real.exp (-5 * τ₁) := by linarith
        have harg := Real.exp_injective heq_exp
        linarith
      · rintro rfl
        exact ⟨hτ₁_pos, by rw [hexp_τ₁]; norm_num⟩
    rw [firstTriggerTime_def, hset, csInf_singleton]
  have hflow₂ : ∀ (y₀ : E) (t : ℝ),
      TauCeti.flowOfLipschitz (etcStepField (affineControlField f₀) u₂ y₀) (hvf₂ y₀) t y₀ =
        WithLp.toLp 2 ![((3 - Real.exp t) / 2) * y₀.ofLp 0,
          ((2 + 3 * Real.exp (-5 * t)) / 5) * y₀.ofLp 1] := fun y₀ t ↦ by
    let e₀ : E := WithLp.toLp 2 ![1, 0]
    let φ : ℝ → E := fun r ↦
      (((3 - Real.exp r) / 2) * y₀.ofLp 0) • e₀ +
        (((2 + 3 * Real.exp (-5 * r)) / 5) * y₀.ofLp 1) • e₁
    have hφ_eq : ∀ r : ℝ, φ r = WithLp.toLp 2 ![((3 - Real.exp r) / 2) * y₀.ofLp 0,
        ((2 + 3 * Real.exp (-5 * r)) / 5) * y₀.ofLp 1] := fun r ↦ by
      ext i; fin_cases i
      · change ((3 - Real.exp r) / 2 * y₀.ofLp 0) * 1 +
            ((2 + 3 * Real.exp (-5 * r)) / 5 * y₀.ofLp 1) * 0 =
          (3 - Real.exp r) / 2 * y₀.ofLp 0
        ring
      · change ((3 - Real.exp r) / 2 * y₀.ofLp 0) * 0 +
            ((2 + 3 * Real.exp (-5 * r)) / 5 * y₀.ofLp 1) * 1 =
          (2 + 3 * Real.exp (-5 * r)) / 5 * y₀.ofLp 1
        ring
    have hφ0 : φ 0 = y₀ := by
      rw [hφ_eq 0]; ext i; fin_cases i <;> simp <;> ring
    have hφ : ∀ r : ℝ, HasDerivAt φ (etcStepField (affineControlField f₀) u₂ y₀ (φ r)) r :=
      fun r ↦ by
        have hd0 : HasDerivAt (fun r : ℝ ↦ ((3 - Real.exp r) / 2) * y₀.ofLp 0)
            ((-(Real.exp r) / 2) * y₀.ofLp 0) r := by
          have h1 : HasDerivAt (fun r : ℝ ↦ (3 - Real.exp r) / 2) (-(Real.exp r) / 2) r := by
            simpa using ((hasDerivAt_const r (3 : ℝ)).fun_sub (Real.hasDerivAt_exp r)).div_const 2
          exact h1.mul_const (y₀.ofLp 0)
        have hd1 : HasDerivAt (fun r : ℝ ↦ ((2 + 3 * Real.exp (-5 * r)) / 5) * y₀.ofLp 1)
            ((-3 * Real.exp (-5 * r)) * y₀.ofLp 1) r := by
          have he : HasDerivAt (fun r : ℝ ↦ Real.exp (-5 * r)) (-5 * Real.exp (-5 * r)) r := by
            simpa [mul_comm] using ((hasDerivAt_id r).const_mul (-5 : ℝ)).exp
          have h1 : HasDerivAt (fun r : ℝ ↦ (2 + 3 * Real.exp (-5 * r)) / 5)
              (-3 * Real.exp (-5 * r)) r := by
            convert ((hasDerivAt_const r (2 : ℝ)).add (he.const_mul 3)).div_const 5 using 1; ring
          exact h1.mul_const (y₀.ofLp 1)
        refine ((hd0.smul_const e₀).add (hd1.smul_const e₁)).congr_deriv ?_
        rw [etcStepField_apply, affineControlField_apply, hφ_eq r]
        ext i; fin_cases i
        · change (-(Real.exp r) / 2 * y₀.ofLp 0) * 1 + (-3 * Real.exp (-5 * r) * y₀.ofLp 1) * 0 =
            (3 - Real.exp r) / 2 * y₀.ofLp 0 + -(3 / 2 : ℝ) * y₀.ofLp 0
          ring
        · change (-(Real.exp r) / 2 * y₀.ofLp 0) * 0 + (-3 * Real.exp (-5 * r) * y₀.ofLp 1) * 1 =
            -5 * ((2 + 3 * Real.exp (-5 * r)) / 5 * y₀.ofLp 1) + 2 * y₀.ofLp 1
          ring
    have huniq := (TauCeti.eq_flowOfLipschitz (hvf₂ y₀) hφ t).symm
    rwa [hφ0, hφ_eq t] at huniq
  have hu₂_pos : ∀ y₀ : E, y₀ ≠ 0 → ∀ t ∈ Ico (0 : ℝ) τ₂,
      0 < eventFuncThm31 α γ
        (TauCeti.flowOfLipschitz (etcStepField (affineControlField f₀) u₂ y₀) (hvf₂ y₀) t y₀)
        (y₀ - TauCeti.flowOfLipschitz (etcStepField (affineControlField f₀) u₂ y₀)
          (hvf₂ y₀) t y₀) := fun y₀ hy₀ t ht ↦ by
    rw [hflow₂ y₀ t, eventFuncThm31_apply]
    dsimp only [α, γ]
    rw [hnorm_sq, hnorm_sq]
    change 0 < (1 / 4 : ℝ) * ((((3 - Real.exp t) / 2) * y₀.ofLp 0) ^ 2 +
          (((2 + 3 * Real.exp (-5 * t)) / 5) * y₀.ofLp 1) ^ 2) -
        4 * ((y₀.ofLp 0 - ((3 - Real.exp t) / 2) * y₀.ofLp 0) ^ 2 +
          (y₀.ofLp 1 - ((2 + 3 * Real.exp (-5 * t)) / 5) * y₀.ofLp 1) ^ 2)
    have h5t_lt : 5 * t < Real.log (3 / 2) := by dsimp only [τ₂] at ht; linarith [ht.2]
    have hexp5_lt : Real.exp (5 * t) < 3 / 2 := by
      simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2)] using Real.exp_lt_exp.mpr h5t_lt
    have hexp_ge1 : 1 ≤ Real.exp t := Real.one_le_exp ht.1
    have hexp_lt : Real.exp t < 6 / 5 := by
      have h5 : (Real.exp t) ^ 5 < (6 / 5 : ℝ) ^ 5 := by
        rw [← Real.exp_nat_mul]; push_cast; linarith
      by_contra hge; push Not at hge
      have : (6 / 5 : ℝ) ^ 5 ≤ (Real.exp t) ^ 5 := by gcongr
      linarith
    have hexp_neg_gt : 2 / 3 < Real.exp (-5 * t) := by
      rw [show -5 * t = -(5 * t) by ring, Real.exp_neg]
      have hpos : 0 < Real.exp (5 * t) := Real.exp_pos _
      rw [lt_inv_comm₀ (by norm_num) hpos]; linarith
    have hexp_neg_le : Real.exp (-5 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
    have hc0 : 0 < (1 / 4 : ℝ) * ((3 - Real.exp t) / 2) ^ 2 -
        4 * (1 - (3 - Real.exp t) / 2) ^ 2 := by nlinarith
    have hc1 : 0 < (1 / 4 : ℝ) * ((2 + 3 * Real.exp (-5 * t)) / 5) ^ 2 -
        4 * (1 - (2 + 3 * Real.exp (-5 * t)) / 5) ^ 2 := by nlinarith
    have hsum_pos : 0 < (y₀.ofLp 0) ^ 2 + (y₀.ofLp 1) ^ 2 := by
      rw [← hnorm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hy₀)
    have hfac : (1 / 4 : ℝ) * ((((3 - Real.exp t) / 2) * y₀.ofLp 0) ^ 2 +
          (((2 + 3 * Real.exp (-5 * t)) / 5) * y₀.ofLp 1) ^ 2) -
        4 * ((y₀.ofLp 0 - ((3 - Real.exp t) / 2) * y₀.ofLp 0) ^ 2 +
          (y₀.ofLp 1 - ((2 + 3 * Real.exp (-5 * t)) / 5) * y₀.ofLp 1) ^ 2) =
        ((1 / 4 : ℝ) * ((3 - Real.exp t) / 2) ^ 2 - 4 * (1 - (3 - Real.exp t) / 2) ^ 2) *
          (y₀.ofLp 0) ^ 2 +
        ((1 / 4 : ℝ) * ((2 + 3 * Real.exp (-5 * t)) / 5) ^ 2 -
          4 * (1 - (2 + 3 * Real.exp (-5 * t)) / 5) ^ 2) * (y₀.ofLp 1) ^ 2 := by ring
    rw [hfac]
    rcases (sq_nonneg (y₀.ofLp 0)).eq_or_lt with h0 | h0
    · have h1 : 0 < (y₀.ofLp 1) ^ 2 := by linarith
      nlinarith
    · nlinarith [sq_nonneg (y₀.ofLp 1)]
  exact ⟨hu₁_mem, hu₂_mem, hu₁_lip_eq, hu₂_lip_eq, hu₁_min, hu₂_not_min, hlyap₁, hlyap₂,
    hτ_lt, htrig₁, hu₂_pos⟩

/-- **Comprehensive non-vacuity witness**: on `EuclideanSpace ℝ (Fin 2)` with `D = univ`,
`f₀ x = x`, `u x = 0`, and `V x = (1 / 2 : ℝ) * ‖x‖ ^ 2`:
1. `stabProj f₀ V u x = (-(3 / 2 : ℝ)) • x` and
   `stabProj f₀ V u ∈ stabilizingControllers f₀ V univ`;
2. `stabProj f₀ V u` satisfies `LipschitzOnWith` via `lipschitzOnWith_stabProj`;
3. `etcSwitchTrajectory` under `ts k = k / 4` satisfies `eventFunc1 ≤ 0`, exponential Lyapunov
   and norm decay, convergence to `0`, and positive minimum inter-event time `1 / 4`;
4. `u = 0` minimizes `lipConstOn (stabProj f₀ V ·) univ` over all Lipschitz candidate controllers
   vanishing at `0`, `uπ` minimizes `lipConstOn · univ` over `S` via
   `isMinOn_lipConstOn_stabilizing_iff_projected_of_grad_lower`, and `uπ` maximizes
   `paperTau 1 (lipConstOn · univ) 1` over `S` via `isMaxOn_paperTau_iff_isMinOn_lipConstOn`. -/
theorem projection_witness_fin2 :
    let E := EuclideanSpace ℝ (Fin 2)
    let f₀ : E → E := id
    let u : E → E := fun _ ↦ 0
    let V : E → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let uπ := stabProj f₀ V u
    let ts : ℕ → ℝ := fun k ↦ (k : ℝ) / 4
    let hvf : ∀ xHold : E, LipschitzWith 1 (etcStepField (affineControlField f₀) uπ xHold) :=
      etcStepField_affineControlField_lipschitzWith uπ LipschitzWith.id
    let x₀ : E := WithLp.toLp 2 ![1, 0]
    let x := etcSwitchTrajectory (affineControlField f₀) uπ ts hvf x₀
    let S : Set (E → E) :=
      {w ∈ stabilizingControllers f₀ V univ | w 0 = 0 ∧ ∃ L : ℝ≥0, LipschitzOnWith L w univ}
    let V₀ : Set (E → E) := {v : E → E | v 0 = 0 ∧ ∃ L : ℝ≥0, LipschitzOnWith L v univ}
    (∀ x' : E, uπ x' = (-(3 / 2 : ℝ)) • x') ∧
      uπ ∈ stabilizingControllers f₀ V univ ∧
      LipschitzOnWith (Real.toNNReal (stabProjLipBound 1 0 1 1)) uπ univ ∧
      (∀ t ≥ (0 : ℝ), V (x t) ≤ V x₀ * Real.exp (-(1 / 2 : ℝ) * t) ∧
        ‖x t‖ ≤ ‖x₀‖ * Real.exp (-(1 / 4 : ℝ) * t)) ∧
      Tendsto x atTop (𝓝 0) ∧
      HasMinInterEventTime ts (1 / 4) ∧
      lipConstOn uπ univ = 3 / 2 ∧
      u ∈ V₀ ∧ IsMinOn (fun v ↦ lipConstOn (stabProj f₀ V v) univ) V₀ u ∧
      uπ ∈ S ∧ IsMinOn (fun w ↦ lipConstOn w univ) S uπ ∧
      IsMaxOn (fun w ↦ paperTau 1 (lipConstOn w univ) 1) S uπ := by
  intro E f₀ u V uπ ts hvf x₀ x S V₀
  have huπ_eq : ∀ z : E, uπ z = (-(3 / 2 : ℝ)) • z := stabProj_linear_half_norm_sq
  have hV_diff : ∀ z : E, DifferentiableAt ℝ V z := fun z ↦
    ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul (1 / 2 : ℝ)).differentiableAt
  have hgrad_lip : LipschitzOnWith 1 (gradient V) univ :=
    LipschitzOnWith.of_dist_le_mul fun a _ b _ ↦ by
      rw [gradient_half_norm_sq, gradient_half_norm_sq]; simp
  have hstab : uπ ∈ stabilizingControllers f₀ V univ :=
    stabProj_mem_stabilizingControllers_of_grad_lower zero_lt_one rfl rfl (by simp [V])
      fun z _ ↦ by rw [gradient_half_norm_sq, one_mul]
  have hlip : LipschitzOnWith (Real.toNNReal (stabProjLipBound 1 0 1 1)) uπ univ := by
    have h := lipschitzOnWith_stabProj convex_univ (mem_univ (0 : E)) rfl rfl (by simp)
      (gradient_half_norm_sq (0 : E)) (fun z _ ↦ hV_diff z) LipschitzWith.id.lipschitzOnWith
      (LipschitzWith.const (0 : E)).lipschitzOnWith hgrad_lip zero_lt_one
      fun z _ ↦ by rw [gradient_half_norm_sq, one_mul]
    simpa only [NNReal.coe_one, NNReal.coe_zero] using h
  have ht₀ : ts 0 = 0 := by simp [ts]
  have hts_mono : StrictMono ts := fun a b hab ↦
    div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) (by norm_num)
  have hmin : HasMinInterEventTime ts (1 / 4) := fun k ↦ by dsimp [ts]; push_cast; linarith
  have hts_top : Tendsto ts atTop atTop :=
    tendsto_atTop_of_hasMinInterEventTime (by norm_num : (0 : ℝ) < 1 / 4) hmin
  have hevent : ∀ k, ∀ s ∈ Ico (ts k) (ts (k + 1)),
      eventFunc1 V (affineControlField f₀) uπ (1 / 2) (x s) (x (ts k) - x s) ≤ 0 := fun k s hs ↦ by
    have hxs : x s = ((3 - Real.exp (s - ts k)) / 2) • x (ts k) := by
      rw [show x s = etcSwitchTrajectory (affineControlField f₀) uπ ts hvf x₀ s from rfl,
        etcSwitchTrajectory_eq_flow_of_mem_Icc hts_mono _ _ hvf x₀ (Ico_subset_Icc_self hs)]
      exact flow_zoh_linear_proj hvf (x (ts k)) (s - ts k)
    have hdiff_s : s - ts k ∈ Icc (0 : ℝ) (1 / 4) := by
      dsimp only [ts] at hs ⊢; push_cast at hs; exact ⟨sub_nonneg.mpr hs.1, by linarith [hs.2]⟩
    rw [hxs]
    exact eventFunc1_linear_proj_nonpos hdiff_s
  have hdec := stabProj_exp_decay_of_eventFunc1 isOpen_univ (c₂ := 1 / 2) (p := 2) (σ := 1 / 2)
    (by norm_num) (by norm_num) (fun z _ ↦ (hV_diff z).differentiableWithinAt)
    (fun z _ ↦ by dsimp [V]; norm_num)
    (fun z _ hgz ↦ by rw [gradient_half_norm_sq] at hgz; rw [hgz, gradient_half_norm_sq]; simp [V])
    hts_mono.monotone hts_top ht₀
    (etcSwitchTrajectory_continuous ht₀ hts_mono hts_top _ _ hvf x₀).continuousOn
    (fun _ _ ↦ mem_univ _)
    (fun _ _ ht ↦ etcSwitchTrajectory_hasDerivWithinAt hts_mono _ _ hvf x₀ ht) hevent
  have hx₀_norm : ‖x₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [x₀]
  have hw_lower : ∀ w ∈ S, (3 / 2 : ℝ) ≤ lipConstOn w univ := fun w hw ↦ by
    have hstab_w := hw.1 x₀ (mem_univ _)
    rw [gradient_half_norm_sq] at hstab_w
    dsimp [f₀, V] at hstab_w
    rw [inner_add_right, real_inner_self_eq_norm_sq, hx₀_norm, one_pow] at hstab_w
    have hinner_w : ⟪x₀, w x₀⟫ ≤ -(3 / 2 : ℝ) := by linarith
    have hnorm_w : (3 / 2 : ℝ) ≤ ‖w x₀‖ := by
      have hcs := (abs_le.mp (abs_real_inner_le_norm x₀ (w x₀))).1
      rw [hx₀_norm, one_mul] at hcs
      linarith
    have hlip_w := lipConstOn_spec hw.2.2 x₀ (mem_univ _) 0 (mem_univ _)
    rw [hw.2.1, dist_zero_right, dist_zero_right, hx₀_norm, mul_one] at hlip_w
    exact hnorm_w.trans hlip_w
  have hu_mem_V₀ : u ∈ V₀ := ⟨rfl, 0, (LipschitzWith.const (0 : E)).lipschitzOnWith⟩
  have hred := isMinOn_lipConstOn_stabilizing_iff_projected_of_grad_lower convex_univ
    (mem_univ (0 : E)) (f₀ := f₀) (V := V) rfl (by simp [V]) (gradient_half_norm_sq (0 : E))
    (fun z _ ↦ hV_diff z) LipschitzWith.id.lipschitzOnWith hgrad_lip zero_lt_one
    (fun z _ ↦ by rw [gradient_half_norm_sq, one_mul])
  have huπ_mem_S : uπ ∈ S :=
    ⟨hstab, huπ_eq 0 |>.trans (smul_zero _), Real.toNNReal (stabProjLipBound 1 0 1 1), hlip⟩
  have huπ_lip_eq : lipConstOn uπ univ = 3 / 2 := by
    refine le_antisymm (lipConstOn_le (by norm_num) fun a _ b _ ↦ ?_) (hw_lower uπ huπ_mem_S)
    rw [huπ_eq a, huπ_eq b, dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  have hu_min_V₀ : IsMinOn (fun v ↦ lipConstOn (stabProj f₀ V v) univ) V₀ u := fun v hv ↦ by
    change lipConstOn uπ univ ≤ lipConstOn (stabProj f₀ V v) univ
    obtain ⟨Lv, hLv⟩ := hv.2
    have hv_proj_mem : stabProj f₀ V v ∈ S :=
      ⟨stabProj_mem_stabilizingControllers_of_grad_lower zero_lt_one rfl hv.1 (by simp [V])
        (fun z _ ↦ by rw [gradient_half_norm_sq, one_mul]),
       stabProj_zero rfl hv.1 (by simp [V]),
       _,
       lipschitzOnWith_stabProj convex_univ (mem_univ (0 : E)) rfl hv.1 (by simp [V])
         (gradient_half_norm_sq (0 : E)) (fun z _ ↦ hV_diff z) LipschitzWith.id.lipschitzOnWith
         hLv hgrad_lip zero_lt_one (fun z _ ↦ by rw [gradient_half_norm_sq, one_mul])⟩
    rw [huπ_lip_eq]
    exact hw_lower _ hv_proj_mem
  have huπ_min_S : IsMinOn (fun w ↦ lipConstOn w univ) S uπ :=
    (hred.2 u hu_mem_V₀ hu_min_V₀).2
  have huπ_max_tau : IsMaxOn (fun w ↦ paperTau 1 (lipConstOn w univ) 1) S uπ :=
    (isMaxOn_paperTau_iff_isMinOn_lipConstOn (S := S) zero_lt_one zero_lt_one huπ_mem_S.2.2
      fun _ hw ↦ hw.2.2).2.mpr huπ_min_S
  have hdec_bounds := exp_decay_bounds_rescaled (x := x) (x₀ := x₀) V (fun _ ↦ rfl)
    (etcSwitchTrajectory_zero ht₀ hts_mono _ _ hvf x₀) hdec.1
  exact ⟨huπ_eq, hstab, hlip, hdec_bounds, hdec.2 (by norm_num), hmin, huπ_lip_eq,
    hu_mem_V₀, hu_min_V₀, huπ_mem_S, huπ_min_S, huπ_max_tau⟩

private lemma gradient_norm_sq_local {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (x : E) : gradient (fun y : E ↦ ‖y‖ ^ 2) x = (2 : ℝ) • x := by
  have hd : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2) (InnerProductSpace.toDual ℝ E ((2 : ℝ) • x)) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.congr_fderiv (by ext dx; simp [two_smul])
  simpa only [LinearIsometryEquiv.symm_apply_apply] using hd.hasGradientAt.gradient

/-- **Remark 3.4 comparison counterexample**: on `EuclideanSpace ℝ (Fin 1)` with `V x = ‖x‖ ^ 2`,
`α r = r ^ 4` (`ODE.IsClassKInf`), `f x u = u`, `u x = (-(1 / 2) * ‖x‖ ^ 2) • x`, and `σ = 1 / 2`,
the continuous trajectory `x t = (1 + t) ^ (-(1 / 2 : ℝ)) • x₀` (`‖x₀‖ = 1`) solves
`x' t = f (x t) (u (x t))` and satisfies `eventFunc2Sigma V f u α σ (x t) 0 ≤ 0` and
`⟪gradient V z, f z (u z)⟫ ≤ -(1 - σ) * α ‖z‖` everywhere, yet `V (x t) = (1 + t)⁻¹` fails
exponential decay at rate `1 - σ` (and indeed at any positive rate `lam > 0`). -/
theorem remark34_exp_decay_counterexample_fin1 :
    let E := EuclideanSpace ℝ (Fin 1)
    let f : E → E → E := fun _ u ↦ u
    let u : E → E := fun x ↦ (-(1 / 2 : ℝ) * ‖x‖ ^ 2) • x
    let V : E → ℝ := fun x ↦ ‖x‖ ^ 2
    let α : ℝ → ℝ := fun r ↦ r ^ 4
    let σ : ℝ := 1 / 2
    let x₀ : E := WithLp.toLp 2 ![1]
    let x : ℝ → E := fun t ↦ ((1 + t) ^ (-(1 / 2 : ℝ))) • x₀
    ODE.IsClassKInf α ∧
      (∀ z : E, ⟪gradient V z, f z (u z)⟫ ≤ -α ‖z‖) ∧
      (∀ t ≥ (0 : ℝ), HasDerivWithinAt x (f (x t) (u (x t))) (Ici t) t ∧
        eventFunc2Sigma V f u α σ (x t) 0 ≤ 0 ∧
        ⟪gradient V (x t), f (x t) (u (x t))⟫ ≤ -(1 - σ) * α ‖x t‖) ∧
      (¬ ∀ t ≥ (0 : ℝ), V (x t) ≤ V (x 0) * Real.exp (-(1 - σ) * t)) ∧
      (∀ C > (0 : ℝ), ∀ lam > (0 : ℝ), ¬ ∀ t ≥ (0 : ℝ), V (x t) ≤ C * Real.exp (-lam * t)) := by
  set E := EuclideanSpace ℝ (Fin 1)
  let f : E → E → E := fun _ u ↦ u
  let u : E → E := fun x ↦ (-(1 / 2 : ℝ) * ‖x‖ ^ 2) • x
  let V : E → ℝ := fun x ↦ ‖x‖ ^ 2
  let α : ℝ → ℝ := fun r ↦ r ^ 4
  let σ : ℝ := 1 / 2
  let x₀ : E := WithLp.toLp 2 ![1]
  let x : ℝ → E := fun t ↦ ((1 + t) ^ (-(1 / 2 : ℝ))) • x₀
  have hx₀_norm : ‖x₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [x₀]
  have hα_inf : ODE.IsClassKInf α := by
    refine ⟨ODE.isClassK_pow (by norm_num : (4 : ℕ) ≠ 0), ?_⟩
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨max b 1, fun r hr ↦ ?_⟩
    have hr1 : 1 ≤ r := (le_max_right b 1).trans hr
    have hr2 : r ≤ r ^ 2 := by nlinarith
    have hr4 : r ^ 2 ≤ r ^ 4 := by nlinarith [sq_nonneg r]
    exact (le_max_left b 1).trans (hr.trans (hr2.trans hr4))
  have hVstab : ∀ z : E, ⟪gradient V z, f z (u z)⟫ ≤ -α ‖z‖ := fun z ↦ by
    rw [gradient_norm_sq_local]
    dsimp only [f, u, α]
    rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
    simp only [starRingEnd_apply, star_trivial]
    nlinarith [sq_nonneg (‖z‖ ^ 2)]
  have hVt_eq : ∀ t ≥ (0 : ℝ), V (x t) = (1 + t)⁻¹ := fun t ht ↦ by
    have hpos : 0 < 1 + t := by linarith
    dsimp only [V, x]
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), hx₀_norm, mul_one,
      ← Real.rpow_two, ← Real.rpow_mul hpos.le]
    norm_num [Real.rpow_neg_one]
  have htraj : ∀ t ≥ (0 : ℝ), HasDerivWithinAt x (f (x t) (u (x t))) (Ici t) t ∧
      eventFunc2Sigma V f u α σ (x t) 0 ≤ 0 ∧
      ⟪gradient V (x t), f (x t) (u (x t))⟫ ≤ -(1 - σ) * α ‖x t‖ := fun t ht ↦ by
    have hpos : 0 < 1 + t := by linarith
    have hid : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by simpa using (hasDerivAt_id t).const_add 1
    have hpow : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ (-(1 / 2 : ℝ)))
        ((-(1 / 2 : ℝ)) * (1 + t) ^ (-(1 / 2 : ℝ) - 1)) t := by
      simpa using hid.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hpos.ne')
    have hdx : HasDerivWithinAt x
        (((-(1 / 2 : ℝ)) * (1 + t) ^ (-(1 / 2 : ℝ) - 1)) • x₀) (Ici t) t :=
      (hpow.smul_const x₀).hasDerivWithinAt
    have heq_deriv : ((-(1 / 2 : ℝ)) * (1 + t) ^ (-(1 / 2 : ℝ) - 1)) • x₀ = f (x t) (u (x t)) := by
      dsimp only [f, u]
      rw [show ‖x t‖ ^ 2 = V (x t) from rfl, hVt_eq t ht]
      dsimp only [x]
      rw [smul_smul]
      congr 1
      have hrpow_eq : (1 + t) ^ (-(1 / 2 : ℝ) - 1) = (1 + t)⁻¹ * (1 + t) ^ (-(1 / 2 : ℝ)) := by
        rw [show (-(1 / 2 : ℝ) - 1) = (-1 : ℝ) + (-(1 / 2 : ℝ)) by norm_num,
          Real.rpow_add hpos, Real.rpow_neg_one]
      rw [hrpow_eq]; ring
    have hev : eventFunc2Sigma V f u α σ (x t) 0 ≤ 0 := by
      rw [eventFunc2Sigma_zero_error]
      exact neg_nonpos.mpr (mul_nonneg (by norm_num) (hα_inf.1.nonneg (norm_nonneg _)))
    have hdec : ⟪gradient V (x t), f (x t) (u (x t))⟫ ≤ -(1 - σ) * α ‖x t‖ := by
      have h1 := hVstab (x t)
      have hαnn : 0 ≤ α ‖x t‖ := hα_inf.1.nonneg (norm_nonneg _)
      dsimp only [σ]; linarith
    exact ⟨heq_deriv ▸ hdx, hev, hdec⟩
  have hno_exp : ∀ C > (0 : ℝ), ∀ lam > (0 : ℝ),
      ¬ ∀ t ≥ (0 : ℝ), V (x t) ≤ C * Real.exp (-lam * t) := fun C hC lam hlam hbd ↦ by
    let t : ℝ := max 1 (4 * C / lam ^ 2)
    have ht0 : 0 ≤ t := le_trans zero_le_one (le_max_left _ _)
    have ht1 : 1 ≤ t := le_max_left _ _
    have ht2 : 4 * C / lam ^ 2 ≤ t := le_max_right _ _
    have hle := hbd t ht0
    rw [hVt_eq t ht0, show -lam * t = -(lam * t) by ring, Real.exp_neg] at hle
    have hexp_ge : 1 + lam * t + (lam * t) ^ 2 / 2 ≤ Real.exp (lam * t) := by
      have h1 := Real.sum_le_exp_of_nonneg (mul_nonneg hlam.le ht0) 3
      simpa [Finset.sum_range_succ, Nat.factorial, pow_two, div_eq_mul_inv, mul_comm,
        add_assoc] using h1
    have h1t_lt : C * (1 + t) < Real.exp (lam * t) := by
      have hC_lt : C * (1 + t) ≤ C * (2 * t) := by nlinarith
      have h2Ct : C * (2 * t) ≤ (lam * t) ^ 2 / 2 := by
        have hlam_ne : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam.ne'
        calc C * (2 * t) = (4 * C / lam ^ 2) * (lam ^ 2 * t / 2) := by field_simp [hlam_ne]; ring
          _ ≤ t * (lam ^ 2 * t / 2) := mul_le_mul_of_nonneg_right ht2 (by positivity)
          _ = (lam * t) ^ 2 / 2 := by ring
      nlinarith [mul_pos hlam (lt_of_lt_of_le zero_lt_one ht1)]
    have hmul := mul_le_mul_of_nonneg_left hle (by linarith : 0 ≤ 1 + t)
    rw [mul_inv_cancel₀ (by linarith : 1 + t ≠ 0)] at hmul
    have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (lam * t)).le
    rw [one_mul, mul_assoc, mul_assoc, inv_mul_cancel₀ (Real.exp_pos (lam * t)).ne', mul_one]
      at hmul2
    linarith
  refine ⟨hα_inf, hVstab, htraj, ?_, hno_exp⟩
  have hVx0 : V (x 0) = 1 := by simp [hVt_eq 0 le_rfl]
  intro h
  exact hno_exp 1 zero_lt_one (1 - σ) (by norm_num [σ]) fun t ht ↦ by
    have ht' := h t ht
    change V (x t) ≤ V (x 0) * Real.exp (-(1 - σ) * t) at ht'
    rwa [hVx0] at ht'

/-- **Theorem 3.3 bounded-gradient counterexample**: on the bounded open interval
`D = Ioo (-1 : ℝ) 1`, `V x = x ^ 2 / (1 - x ^ 2)` is everywhere differentiable on `D` with
continuous gradient on `D`, `V 0 = 0`, and `x ^ 2 ≤ V x` on `D`, yet `‖gradient V‖` is unbounded
on `D`. Thus `max_{x ∈ D} ‖∇V(x)‖` in Theorem 3.3 requires an explicit bounded-gradient or
boundary-continuity hypothesis. -/
theorem unbounded_gradient_on_bounded_open_interval :
    let D : Set ℝ := Ioo (-1 : ℝ) 1
    let V : ℝ → ℝ := fun x ↦ x ^ 2 / (1 - x ^ 2)
    Bornology.IsBounded D ∧ IsOpen D ∧ (0 : ℝ) ∈ D ∧ V 0 = 0 ∧
      DifferentiableOn ℝ V D ∧ ContinuousOn (gradient V) D ∧
      (∀ x ∈ D, x ^ 2 ≤ V x) ∧ ¬ BddAbove ((fun x ↦ ‖gradient V x‖) '' D) := by
  let D : Set ℝ := Ioo (-1 : ℝ) 1
  let V : ℝ → ℝ := fun x ↦ x ^ 2 / (1 - x ^ 2)
  have hne : ∀ x ∈ D, 1 - x ^ 2 ≠ 0 := fun x hx ↦ by nlinarith [hx.1, hx.2]
  have hderiv : ∀ x ∈ D, HasDerivAt V ((2 * x) / (1 - x ^ 2) ^ 2) x := fun x hx ↦ by
    have hd1 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have hd2 : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-(2 * x)) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_pow 2 x)
    refine (hd1.div hd2 (hne x hx)).congr_deriv ?_
    field_simp [hne x hx]; ring
  have hgrad_eq : ∀ x ∈ D, gradient V x = (2 * x) / (1 - x ^ 2) ^ 2 := fun x hx ↦ by
    have hf : HasFDerivAt V (InnerProductSpace.toDual ℝ ℝ ((2 * x) / (1 - x ^ 2) ^ 2)) x :=
      (hderiv x hx).hasFDerivAt.congr_fderiv (by ext; simp [smul_eq_mul, mul_comm])
    simpa only [LinearIsometryEquiv.symm_apply_apply] using hf.hasGradientAt.gradient
  have hgrad_cont : ContinuousOn (gradient V) D := by
    refine ContinuousOn.congr ?_ hgrad_eq
    refine (continuous_const.mul continuous_id).continuousOn.div ?_ fun x hx ↦
      pow_ne_zero 2 (hne x hx)
    exact ((continuous_const.sub (continuous_pow 2)).pow 2).continuousOn
  have hV_low : ∀ x ∈ D, x ^ 2 ≤ V x := fun x hx ↦ by
    have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    rw [show V x = x ^ 2 / (1 - x ^ 2) from rfl, le_div_iff₀ hpos]
    nlinarith [sq_nonneg x]
  have hunbdd : ¬ BddAbove ((fun x ↦ ‖gradient V x‖) '' D) := by
    rintro ⟨M, hM⟩
    let n : ℕ := Nat.ceil (max M 1) + 2
    have hn_ge : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
    have hM_le : M ≤ (n : ℝ) - 2 := by
      have : max M 1 ≤ Nat.ceil (max M 1) := Nat.le_ceil _
      have : (Nat.ceil (max M 1) : ℝ) = (n : ℝ) - 2 := by push_cast [n]; ring
      linarith [le_max_left M 1]
    let x : ℝ := 1 - 1 / (n : ℝ)
    have hn_pos : (0 : ℝ) < n := by linarith
    have h1n_le : 1 / (n : ℝ) ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hn_ge
    have hxD : x ∈ D := ⟨by linarith, by linarith [one_div_pos.mpr hn_pos]⟩
    have hx_le := hM ⟨x, hxD, rfl⟩
    dsimp only at hx_le
    rw [hgrad_eq x hxD, Real.norm_of_nonneg (div_nonneg (by linarith) (sq_nonneg _))] at hx_le
    have h1mx : 1 - x ^ 2 = (1 / (n : ℝ)) * (2 - 1 / (n : ℝ)) := by dsimp only [x]; ring
    have h1mx_le : 1 - x ^ 2 ≤ 2 / (n : ℝ) := by
      rw [h1mx]
      have h2le : 2 - 1 / (n : ℝ) ≤ 2 := by linarith [one_div_pos.mpr hn_pos]
      calc (1 / (n : ℝ)) * (2 - 1 / (n : ℝ)) ≤ (1 / (n : ℝ)) * 2 :=
            mul_le_mul_of_nonneg_left h2le (one_div_pos.mpr hn_pos).le
        _ = 2 / (n : ℝ) := by ring
    have h1mx_pos : 0 < 1 - x ^ 2 := by nlinarith [hxD.1, hxD.2]
    have hden_le : (1 - x ^ 2) ^ 2 ≤ (2 / (n : ℝ)) ^ 2 := pow_le_pow_left₀ h1mx_pos.le h1mx_le 2
    have hgrad_lb : (n : ℝ) ^ 2 / 4 ≤ 2 * x / (1 - x ^ 2) ^ 2 := by
      calc (n : ℝ) ^ 2 / 4 = 1 / (2 / (n : ℝ)) ^ 2 := by field_simp [hn_pos.ne']; ring
        _ ≤ (2 * x) / (2 / (n : ℝ)) ^ 2 := by gcongr; linarith
        _ ≤ (2 * x) / (1 - x ^ 2) ^ 2 :=
            div_le_div_of_nonneg_left (by linarith) (pow_pos h1mx_pos 2) hden_le
    have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 / 4 := by nlinarith
    linarith
  exact ⟨Metric.isBounded_Ioo (-1) 1, isOpen_Ioo, ⟨by norm_num, by norm_num⟩, by norm_num [V],
    fun x hx ↦ (hderiv x hx).differentiableAt.differentiableWithinAt, hgrad_cont, hV_low, hunbdd⟩

end Witnesses

end Papers.arxiv_2507_14653
