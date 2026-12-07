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

public import Papers.arxiv_2605_19992.H2Evolution

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# $H^2(0, 1)$ Reconstruction, Causal Trace Regularity, and Semigroup Well-Posedness

Reconstructs genuine $C(\mathbb{R}_{\ge 0}; H^2(0, 1)) \cap C^1(\mathbb{R}_{\ge 0}; L^2(0, 1))$
solutions from $L^2$ inhomogeneous classical semigroup solutions, proves causal boundary trace
$C^2_t$ regularity for the disturbance observer, and establishes well-posedness and uniqueness for
`IsH2TrackingErrorSolution` and `IsH2ClosedLoopSolution` (Section 4 of `arXiv:2605.19992v1`).
-/

public section
noncomputable section
open Filter MeasureTheory Set TopologicalSpace TauCeti.Semigroups
open scoped ENNReal InnerProductSpace NNReal Topology
namespace Papers.arxiv_2605_19992
open TauCeti (W1p Wkp)

/-! ### Section 1: Canonical $H^2(0, 1)$ inverse and classical-to-$H^2$ reconstruction -/

theorem memH2_iff_exists_valH2L (z : ScalarL2) :
    MemH2 z ↔ ∃ w : SobolevH201, valH2L w = z :=
  ⟨fun ⟨w, hw⟩ ↦ ⟨w, Lp.ext (by rw [valH2L_apply]; exact hw)⟩,
    fun ⟨w, hw⟩ ↦ ⟨w, by rw [← valH2L_apply, hw]⟩⟩

private lemma dite_true_eq {α : Type*} {P : Prop} [Decidable P] (hP : P) (f : P → α)
    (g : ¬P → α) : dite P f g = f hP := by
  split_ifs; rfl

/-- Canonical right-inverse to `valH2L` on `MemH2`, yielding `SobolevH201` trajectories from
domain-valued $L^2$ evolutions. -/
def h2OfL2 (z : ScalarL2) : SobolevH201 := by
  classical exact if h : ∃ w : SobolevH201, valH2L w = z then h.choose else 0

theorem h2OfL2_valH2L (w : SobolevH201) : h2OfL2 (valH2L w) = w := by
  classical
  have h : ∃ w' : SobolevH201, valH2L w' = valH2L w := ⟨w, rfl⟩
  rw [h2OfL2, dite_true_eq h]
  exact valH2L_injective h.choose_spec

theorem valH2L_h2OfL2 {z : ScalarL2} (hz : MemH2 z) : valH2L (h2OfL2 z) = z := by
  classical
  have h : ∃ w : SobolevH201, valH2L w = z := (memH2_iff_exists_valH2L z).mp hz
  rw [h2OfL2, dite_true_eq h]
  exact h.choose_spec

theorem mem_opObsL2_domain_memH2 {N : ℕ} (P : MASParams N) {z : ScalarL2}
    (hz : z ∈ (opObsL2 P).domain) : MemH2 z :=
  let ⟨w, hw, _⟩ := mem_opObsL2_domain_H2 P ⟨z, hz⟩; ⟨w, hw⟩

theorem mem_opRefL2_domain_memH2 {N : ℕ} (P : MASParams N) {z : ScalarL2}
    (hz : z ∈ (opRefL2 P).domain) : MemH2 z :=
  let ⟨w, hw, _⟩ := mem_opRefL2_domain_H2 P ⟨z, hz⟩; ⟨w, hw⟩

theorem mem_opAL2_domain_memH2 {N : ℕ} [NeZero N] (P : MASParams N) {Z : StateSpaceL2 N}
    (hZ : Z ∈ (opAL2 P).domain) (i : Fin N) : MemH2 (Z i) :=
  let ⟨w, hw, _⟩ := mem_opAL2_domain_H2 P ⟨Z, hZ⟩ i; ⟨w, hw⟩

theorem h2OfL2_opObsL2_spec {N : ℕ} (P : MASParams N) {z : ScalarL2}
    (hz : z ∈ (opObsL2 P).domain) :
    valH2L (h2OfL2 z) = z ∧ evalZeroDerivH2L (h2OfL2 z) = 0 ∧
      evalOneDerivH2L (h2OfL2 z) = -P.l * evalOneH2L (h2OfL2 z) ∧
      opObsL2 P ⟨z, hz⟩ = P.α • secondDerivH2L (h2OfL2 z) - P.lam • z := by
  have hv := valH2L_h2OfL2 (mem_opObsL2_domain_memH2 P hz)
  have hdom : valH2L (h2OfL2 z) ∈ (opObsL2 P).domain := hv.symm ▸ hz
  have hbc := (mem_opObsL2_domain_iff_h2 P (h2OfL2 z)).mp hdom
  have hop := opObsL2_apply_h2 P (h2OfL2 z) hdom
  rw [show (⟨valH2L (h2OfL2 z), hdom⟩ : (opObsL2 P).domain) = ⟨z, hz⟩ from Subtype.ext hv, hv]
    at hop
  exact ⟨hv, hbc.1, hbc.2, hop⟩

theorem h2OfL2_opRefL2_spec {N : ℕ} (P : MASParams N) {z : ScalarL2}
    (hz : z ∈ (opRefL2 P).domain) :
    valH2L (h2OfL2 z) = z ∧ evalZeroH2L (h2OfL2 z) = 0 ∧
      evalOneDerivH2L (h2OfL2 z) = -P.l * evalOneH2L (h2OfL2 z) ∧
      opRefL2 P ⟨z, hz⟩ = P.α • secondDerivH2L (h2OfL2 z) - P.lam • z := by
  have hv := valH2L_h2OfL2 (mem_opRefL2_domain_memH2 P hz)
  have hdom : valH2L (h2OfL2 z) ∈ (opRefL2 P).domain := hv.symm ▸ hz
  have hbc := (mem_opRefL2_domain_iff_h2 P (h2OfL2 z)).mp hdom
  have hop := opRefL2_apply_h2 P (h2OfL2 z) hdom
  rw [show (⟨valH2L (h2OfL2 z), hdom⟩ : (opRefL2 P).domain) = ⟨z, hz⟩ from Subtype.ext hv, hv]
    at hop
  exact ⟨hv, hbc.1, hbc.2, hop⟩

theorem h2OfL2_opAL2_spec {N : ℕ} [NeZero N] (P : MASParams N) {Z : StateSpaceL2 N}
    (hZ : Z ∈ (opAL2 P).domain) (i : Fin N) :
    valH2L (h2OfL2 (Z i)) = Z i ∧ evalZeroH2L (h2OfL2 (Z i)) = 0 ∧
      evalOneDerivH2L (h2OfL2 (Z i)) =
        -P.l * evalOneH2L (h2OfL2 (Z i)) + P.k i * evalOneH2L (h2OfL2 (Z (prevAgent i))) ∧
      opAL2 P ⟨Z, hZ⟩ i = P.α • secondDerivH2L (h2OfL2 (Z i)) - P.lam • Z i := by
  have hv j := valH2L_h2OfL2 (mem_opAL2_domain_memH2 P hZ j)
  have hZeq : (WithLp.toLp 2 fun j ↦ valH2L (h2OfL2 (Z j))) = Z := PiLp.ext hv
  have hdom : (WithLp.toLp 2 fun j ↦ valH2L (h2OfL2 (Z j))) ∈ (opAL2 P).domain := hZeq.symm ▸ hZ
  have hbc := (mem_opAL2_domain_iff_h2 P (fun j ↦ h2OfL2 (Z j))).mp hdom i
  have hop := opAL2_apply_h2 P (fun j ↦ h2OfL2 (Z j)) hdom i
  rw [show (⟨WithLp.toLp 2 fun j ↦ valH2L (h2OfL2 (Z j)), hdom⟩ : (opAL2 P).domain) = ⟨Z, hZ⟩
    from Subtype.ext hZeq, hv i] at hop
  exact ⟨hv i, hbc.1, hbc.2, hop⟩

/-- Norm-equivalence $H^2(0, 1)$-continuity criterion: if `u` and its weak second derivative are
continuous in $L^2(0, 1)$ on `[0, ∞)`, then `h2OfL2 ∘ u` is continuous in $H^2(0, 1)$. -/
theorem continuousOn_h2OfL2 {u : ℝ → ScalarL2} (hu : ContinuousOn u (Ici 0))
    (hmem : ∀ t : ℝ, 0 ≤ t → MemH2 (u t))
    (hu2 : ContinuousOn (fun t ↦ secondDerivH2L (h2OfL2 (u t))) (Ici 0)) :
    ContinuousOn (fun t ↦ h2OfL2 (u t)) (Ici 0) := by
  obtain ⟨C, hC, hle⟩ := exists_norm_sobolevH2_le
  intro t₀ ht₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousWithinAt_iff.mp (hu t₀ ht₀) (ε / (2 * C))
    (by positivity)
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousWithinAt_iff.mp (hu2 t₀ ht₀) (ε / (2 * C))
    (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {t} ht hdist ↦ ?_⟩
  have hn := hle (h2OfL2 (u t) - h2OfL2 (u t₀))
  rw [map_sub, map_sub, valH2L_h2OfL2 (hmem t ht), valH2L_h2OfL2 (hmem t₀ ht₀)] at hn
  have d1 : ‖u t - u t₀‖ < ε / (2 * C) := by
    rw [← dist_eq_norm]; exact h1 ht (hdist.trans_le (min_le_left _ _))
  have d2 : ‖secondDerivH2L (h2OfL2 (u t)) - secondDerivH2L (h2OfL2 (u t₀))‖ < ε / (2 * C) := by
    rw [← dist_eq_norm]; exact h2 ht (hdist.trans_le (min_le_right _ _))
  rw [dist_eq_norm]
  calc ‖h2OfL2 (u t) - h2OfL2 (u t₀)‖
      ≤ C * (‖u t - u t₀‖ + ‖secondDerivH2L (h2OfL2 (u t)) - secondDerivH2L (h2OfL2 (u t₀))‖) := hn
    _ < C * (ε / (2 * C) + ε / (2 * C)) := mul_lt_mul_of_pos_left (add_lt_add d1 d2) hC
    _ = ε := by field_simp [hC.ne']; ring

private lemma classical_op_cont_of_forcing {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : X →ₗ.[ℝ] X} {f : ℝ → X} {x₀ : X} {u : ℝ → X} (hf : ContinuousOn f (Ici 0))
    (hu : IsInhomogeneousClassicalSolution A f x₀ u) :
    ContinuousOn (fun t ↦ if ht : 0 ≤ t then A ⟨u t, hu.mem_domain ht⟩ else 0) (Ici 0) ∧
      ContinuousOn (fun t ↦ if ht : 0 ≤ t then A ⟨u t, hu.mem_domain ht⟩ + f t else 0) (Ici 0) := by
  obtain ⟨_, u', hu'_cont, hstep⟩ := isInhomogeneousClassicalSolution_iff.mp hu
  have heq : Set.EqOn (fun t ↦ if ht : 0 ≤ t then A ⟨u t, hu.mem_domain ht⟩ + f t else 0) u'
      (Ici 0) := fun t ht ↦ by
    obtain ⟨hut, _, hsum⟩ := hstep t ht
    dsimp only; rw [dite_true_eq (mem_Ici.mp ht)]; exact hsum.symm
  have hc1 : ContinuousOn (fun t ↦ if ht : 0 ≤ t then A ⟨u t, hu.mem_domain ht⟩ + f t else 0)
      (Ici 0) := hu'_cont.congr heq
  have hc2 : ContinuousOn (fun t ↦ if ht : 0 ≤ t then A ⟨u t, hu.mem_domain ht⟩ else 0) (Ici 0) :=
    (hc1.sub hf).congr fun t ht ↦ by
      dsimp only [Pi.sub_apply]
      rw [dite_true_eq (mem_Ici.mp ht), dite_true_eq (mem_Ici.mp ht), add_sub_cancel_right]
  exact ⟨hc2, hc1⟩

private lemma secondDeriv_continuousOn_of_op {N : ℕ} (P : MASParams N) {u op_u : ℝ → ScalarL2}
    (hu : ContinuousOn u (Ici 0)) (hop : ContinuousOn op_u (Ici 0))
    (heq : ∀ t : ℝ, 0 ≤ t → op_u t = P.α • secondDerivH2L (h2OfL2 (u t)) - P.lam • u t) :
    ContinuousOn (fun t ↦ secondDerivH2L (h2OfL2 (u t))) (Ici 0) :=
  ((hop.add (hu.const_smul P.lam)).const_smul (1 / P.α)).congr fun t ht ↦ by
    dsimp only [Pi.smul_apply, Pi.add_apply]
    rw [heq t ht, sub_add_cancel, smul_smul, one_div_mul_cancel P.α_pos.ne', one_smul]

theorem isH2C1Solution_of_classical_opObsL2 {N : ℕ} (P : MASParams N) {f : ℝ → ScalarL2}
    {x₀ : ScalarL2} {u : ℝ → ScalarL2} (hf : ContinuousOn f (Ici 0))
    (hu : IsInhomogeneousClassicalSolution (opObsL2 P) f x₀ u) :
    IsH2C1Solution (fun t ↦ h2OfL2 (u t)) ∧
      (∀ t : ℝ, 0 ≤ t → valH2L (h2OfL2 (u t)) = u t) ∧
      (∀ t : ℝ, 0 ≤ t → timeDerivL2 (fun s ↦ h2OfL2 (u s)) t =
        P.α • secondDerivH2L (h2OfL2 (u t)) - P.lam • valH2L (h2OfL2 (u t)) + f t) ∧
      (∀ t : ℝ, 0 ≤ t → evalZeroDerivH2L (h2OfL2 (u t)) = 0 ∧
        evalOneDerivH2L (h2OfL2 (u t)) = -P.l * evalOneH2L (h2OfL2 (u t))) ∧
      h2OfL2 (u 0) = h2OfL2 x₀ := by
  have ⟨hop_c, hu'_c⟩ := classical_op_cont_of_forcing hf hu
  have hmem t (ht : 0 ≤ t) := mem_opObsL2_domain_memH2 P (hu.mem_domain ht)
  have hu2_c := secondDeriv_continuousOn_of_op P hu.continuousOn hop_c fun t ht ↦ by
    rw [dite_true_eq ht]
    exact (h2OfL2_opObsL2_spec P (hu.mem_domain ht)).2.2.2
  have hd_val t (ht : 0 ≤ t) : HasDerivWithinAt (fun s ↦ valH2L (h2OfL2 (u s)))
      (if hs : 0 ≤ t then opObsL2 P ⟨u t, hu.mem_domain hs⟩ + f t else 0) (Ici 0) t := by
    rw [dite_true_eq ht]
    exact (hu.hasDerivWithinAt ht).congr (fun s hs ↦ valH2L_h2OfL2 (hmem s hs))
      (valH2L_h2OfL2 (hmem t ht))
  refine ⟨⟨continuousOn_h2OfL2 hu.continuousOn hmem hu2_c,
      fun t ht ↦ (hd_val t ht).differentiableWithinAt,
      hu'_c.congr fun t ht ↦ by
        rw [timeDerivL2_def]; exact (hd_val t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)⟩,
    fun t ht ↦ valH2L_h2OfL2 (hmem t ht), fun t ht ↦ ?_,
    fun t ht ↦ let hs := h2OfL2_opObsL2_spec P (hu.mem_domain ht); ⟨hs.2.1, hs.2.2.1⟩,
    by rw [hu.apply_zero]⟩
  rw [timeDerivL2_def, (hd_val t ht).derivWithin (uniqueDiffOn_Ici 0 t ht),
    dite_true_eq ht, valH2L_h2OfL2 (hmem t ht),
    (h2OfL2_opObsL2_spec P (hu.mem_domain ht)).2.2.2]

theorem isH2C1Solution_of_classical_opRefL2 {N : ℕ} (P : MASParams N) {f : ℝ → ScalarL2}
    {x₀ : ScalarL2} {u : ℝ → ScalarL2} (hf : ContinuousOn f (Ici 0))
    (hu : IsInhomogeneousClassicalSolution (opRefL2 P) f x₀ u) :
    IsH2C1Solution (fun t ↦ h2OfL2 (u t)) ∧
      (∀ t : ℝ, 0 ≤ t → valH2L (h2OfL2 (u t)) = u t) ∧
      (∀ t : ℝ, 0 ≤ t → timeDerivL2 (fun s ↦ h2OfL2 (u s)) t =
        P.α • secondDerivH2L (h2OfL2 (u t)) - P.lam • valH2L (h2OfL2 (u t)) + f t) ∧
      (∀ t : ℝ, 0 ≤ t → evalZeroH2L (h2OfL2 (u t)) = 0 ∧
        evalOneDerivH2L (h2OfL2 (u t)) = -P.l * evalOneH2L (h2OfL2 (u t))) ∧
      h2OfL2 (u 0) = h2OfL2 x₀ := by
  have ⟨hop_c, hu'_c⟩ := classical_op_cont_of_forcing hf hu
  have hmem t (ht : 0 ≤ t) := mem_opRefL2_domain_memH2 P (hu.mem_domain ht)
  have hu2_c := secondDeriv_continuousOn_of_op P hu.continuousOn hop_c fun t ht ↦ by
    rw [dite_true_eq ht]
    exact (h2OfL2_opRefL2_spec P (hu.mem_domain ht)).2.2.2
  have hd_val t (ht : 0 ≤ t) : HasDerivWithinAt (fun s ↦ valH2L (h2OfL2 (u s)))
      (if hs : 0 ≤ t then opRefL2 P ⟨u t, hu.mem_domain hs⟩ + f t else 0) (Ici 0) t := by
    rw [dite_true_eq ht]
    exact (hu.hasDerivWithinAt ht).congr (fun s hs ↦ valH2L_h2OfL2 (hmem s hs))
      (valH2L_h2OfL2 (hmem t ht))
  refine ⟨⟨continuousOn_h2OfL2 hu.continuousOn hmem hu2_c,
      fun t ht ↦ (hd_val t ht).differentiableWithinAt,
      hu'_c.congr fun t ht ↦ by
        rw [timeDerivL2_def]; exact (hd_val t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)⟩,
    fun t ht ↦ valH2L_h2OfL2 (hmem t ht), fun t ht ↦ ?_,
    fun t ht ↦ let hs := h2OfL2_opRefL2_spec P (hu.mem_domain ht); ⟨hs.2.1, hs.2.2.1⟩,
    by rw [hu.apply_zero]⟩
  rw [timeDerivL2_def, (hd_val t ht).derivWithin (uniqueDiffOn_Ici 0 t ht),
    dite_true_eq ht, valH2L_h2OfL2 (hmem t ht),
    (h2OfL2_opRefL2_spec P (hu.mem_domain ht)).2.2.2]

theorem isH2C1Solution_of_classical_opAL2 {N : ℕ} [NeZero N] (P : MASParams N)
    {F : ℝ → StateSpaceL2 N} {Φ₀ : StateSpaceL2 N} {Φ : ℝ → StateSpaceL2 N}
    (hF : ContinuousOn F (Ici 0)) (hΦ : IsInhomogeneousClassicalSolution (opAL2 P) F Φ₀ Φ) :
    (∀ i : Fin N, IsH2C1Solution (fun t ↦ h2OfL2 (Φ t i))) ∧
      (∀ i : Fin N, ∀ t : ℝ, 0 ≤ t → valH2L (h2OfL2 (Φ t i)) = Φ t i) ∧
      (∀ i : Fin N, ∀ t : ℝ, 0 ≤ t → timeDerivL2 (fun s ↦ h2OfL2 (Φ s i)) t =
        P.α • secondDerivH2L (h2OfL2 (Φ t i)) - P.lam • valH2L (h2OfL2 (Φ t i)) + F t i) ∧
      (∀ i : Fin N, ∀ t : ℝ, 0 ≤ t → evalZeroH2L (h2OfL2 (Φ t i)) = 0 ∧
        evalOneDerivH2L (h2OfL2 (Φ t i)) =
          -P.l * evalOneH2L (h2OfL2 (Φ t i)) +
            P.k i * evalOneH2L (h2OfL2 (Φ t (prevAgent i)))) ∧
      (∀ i : Fin N, h2OfL2 (Φ 0 i) = h2OfL2 (Φ₀ i)) := by
  have ⟨hop_c, hΦ'_c⟩ := classical_op_cont_of_forcing hF hΦ
  have hmem i t (ht : 0 ≤ t) := mem_opAL2_domain_memH2 P (hΦ.mem_domain ht) i
  let projCLM (i : Fin N) : StateSpaceL2 N →L[ℝ] ScalarL2 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ScalarL2) i).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ScalarL2)).toContinuousLinearMap
  have hproj (i : Fin N) (u : StateSpaceL2 N) : projCLM i u = u i := rfl
  have hΦ_i (i : Fin N) : ContinuousOn (fun t ↦ Φ t i) (Ici 0) :=
    ((projCLM i).continuous.comp_continuousOn hΦ.continuousOn).congr fun _ _ ↦ (hproj i _).symm
  have hop_i (i : Fin N) : ContinuousOn
      (fun t ↦ if ht : 0 ≤ t then opAL2 P ⟨Φ t, hΦ.mem_domain ht⟩ i else 0) (Ici 0) :=
    ((projCLM i).continuous.comp_continuousOn hop_c).congr fun t ht ↦ by
      dsimp only [Function.comp_apply]
      rw [dite_true_eq (mem_Ici.mp ht), hproj, dite_true_eq (mem_Ici.mp ht)]
  have hu'_i (i : Fin N) : ContinuousOn
      (fun t ↦ if ht : 0 ≤ t then opAL2 P ⟨Φ t, hΦ.mem_domain ht⟩ i + F t i else 0) (Ici 0) :=
    ((projCLM i).continuous.comp_continuousOn hΦ'_c).congr fun t ht ↦ by
      dsimp only [Function.comp_apply]
      rw [dite_true_eq (mem_Ici.mp ht), hproj, dite_true_eq (mem_Ici.mp ht), PiLp.add_apply]
  have hu2_i (i : Fin N) := secondDeriv_continuousOn_of_op P (hΦ_i i) (hop_i i) fun t ht ↦ by
    rw [dite_true_eq ht]; exact (h2OfL2_opAL2_spec P (hΦ.mem_domain ht) i).2.2.2
  have hd_i (i : Fin N) t (ht : 0 ≤ t) : HasDerivWithinAt (fun s ↦ valH2L (h2OfL2 (Φ s i)))
      (if hs : 0 ≤ t then opAL2 P ⟨Φ t, hΦ.mem_domain hs⟩ i + F t i else 0) (Ici 0) t := by
    rw [dite_true_eq ht]
    exact ((projCLM i).hasFDerivAt.comp_hasDerivWithinAt t (hΦ.hasDerivWithinAt ht)).congr
      (fun s hs ↦ valH2L_h2OfL2 (hmem i s hs)) (valH2L_h2OfL2 (hmem i t ht))
  refine ⟨fun i ↦ ⟨continuousOn_h2OfL2 (hΦ_i i) (hmem i) (hu2_i i),
      fun t ht ↦ (hd_i i t ht).differentiableWithinAt,
      (hu'_i i).congr fun t ht ↦ by
        rw [timeDerivL2_def]; exact (hd_i i t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)⟩,
    fun i t ht ↦ valH2L_h2OfL2 (hmem i t ht), fun i t ht ↦ ?_,
    fun i t ht ↦ let hs := h2OfL2_opAL2_spec P (hΦ.mem_domain ht) i; ⟨hs.2.1, hs.2.2.1⟩,
    fun i ↦ by rw [hΦ.apply_zero]⟩
  rw [timeDerivL2_def, (hd_i i t ht).derivWithin (uniqueDiffOn_Ici 0 t ht),
    dite_true_eq ht, valH2L_h2OfL2 (hmem i t ht),
    (h2OfL2_opAL2_spec P (hΦ.mem_domain ht) i).2.2.2]

/-! ### Section 2: Un-lifted $H^2 \cap C^1_t$ tracking-error reconstruction (Theorem 4.1) -/

/-- Boundary Dirichlet data $Q^{(i)}(t) = q^{(i)}(t) + d_0^{(i)}(t) - \hat{q}^{(i)}(0, t)$
for the tracking-error quadratic lifting. -/
def trackingBoundaryQH2 {N : ℕ} (q d₀ qHatTrace : Fin N → ℝ → ℝ) (i : Fin N) (t : ℝ) : ℝ :=
  q i t + d₀ i t - qHatTrace i t

theorem trackingBoundaryQH2_def {N : ℕ} (q d₀ qHatTrace : Fin N → ℝ → ℝ) (i : Fin N) (t : ℝ) :
    trackingBoundaryQH2 q d₀ qHatTrace i t = q i t + d₀ i t - qHatTrace i t := by
  unfold trackingBoundaryQH2; rfl

/-- Boundary Robin data $b^{(i)}(t) = -l Q^{(i)}(t) + k_i Q^{(i-1)}(t) + d_1^{(i)}(t)$ for the
tracking-error quadratic lifting. -/
def trackingBoundaryB2 {N : ℕ} [NeZero N] (P : MASParams N) (q d₀ d₁ qHatTrace : Fin N → ℝ → ℝ)
    (i : Fin N) (t : ℝ) : ℝ :=
  -P.l * trackingBoundaryQH2 q d₀ qHatTrace i t +
    P.k i * trackingBoundaryQH2 q d₀ qHatTrace (prevAgent i) t + d₁ i t

theorem trackingBoundaryB2_def {N : ℕ} [NeZero N] (P : MASParams N)
    (q d₀ d₁ qHatTrace : Fin N → ℝ → ℝ) (i : Fin N) (t : ℝ) :
    trackingBoundaryB2 P q d₀ d₁ qHatTrace i t = -P.l * trackingBoundaryQH2 q d₀ qHatTrace i t +
      P.k i * trackingBoundaryQH2 q d₀ qHatTrace (prevAgent i) t + d₁ i t := by
  unfold trackingBoundaryB2; rfl

/-- $H^2(0, 1)$-valued quadratic lifting for the tracking-error system. -/
def trackingLiftH2 {N : ℕ} [NeZero N] (P : MASParams N) (q d₀ d₁ qHatTrace : Fin N → ℝ → ℝ)
    (i : Fin N) (t : ℝ) : SobolevH201 :=
  quadLiftH2 (trackingBoundaryQH2 q d₀ qHatTrace i) (trackingBoundaryB2 P q d₀ d₁ qHatTrace i) t

theorem trackingLiftH2_def {N : ℕ} [NeZero N] (P : MASParams N)
    (q d₀ d₁ qHatTrace : Fin N → ℝ → ℝ) (i : Fin N) (t : ℝ) :
    trackingLiftH2 P q d₀ d₁ qHatTrace i t =
      quadLiftH2 (trackingBoundaryQH2 q d₀ qHatTrace i)
        (trackingBoundaryB2 P q d₀ d₁ qHatTrace i) t := by
  unfold trackingLiftH2; rfl

/-- Lifted $L^2(0, 1)^N$ inhomogeneous forcing for the tracking-error PDE. -/
def trackingLiftedFL2 {N : ℕ} [NeZero N] (P : MASParams N) (q d₀ d₁ qHatTrace : Fin N → ℝ → ℝ)
    (fL2 : Fin N → ℝ → ScalarL2) (t : ℝ) : StateSpaceL2 N :=
  WithLp.toLp 2 fun i ↦ fL2 i t +
    (P.α • secondDerivH2L (trackingLiftH2 P q d₀ d₁ qHatTrace i t) -
      P.lam • valH2L (trackingLiftH2 P q d₀ d₁ qHatTrace i t) -
      timeDerivL2 (trackingLiftH2 P q d₀ d₁ qHatTrace i) t)

theorem trackingLiftedFL2_def {N : ℕ} [NeZero N] (P : MASParams N)
    (q d₀ d₁ qHatTrace : Fin N → ℝ → ℝ) (fL2 : Fin N → ℝ → ScalarL2) (t : ℝ) :
    trackingLiftedFL2 P q d₀ d₁ qHatTrace fL2 t = WithLp.toLp 2 fun i ↦ fL2 i t +
      (P.α • secondDerivH2L (trackingLiftH2 P q d₀ d₁ qHatTrace i t) -
        P.lam • valH2L (trackingLiftH2 P q d₀ d₁ qHatTrace i t) -
        timeDerivL2 (trackingLiftH2 P q d₀ d₁ qHatTrace i) t) := by
  unfold trackingLiftedFL2; rfl

private lemma isC1OnIci_trackingBoundary {N : ℕ} [NeZero N] (P : MASParams N)
    {q d₀ d₁ qHatTrace : Fin N → ℝ → ℝ} (hq : ∀ i, IsC1OnIci (q i))
    (hd₀ : ∀ i, IsC1OnIci (d₀ i)) (hd₁ : ∀ i, IsC1OnIci (d₁ i))
    (hqHat : ∀ i, IsC1OnIci (qHatTrace i)) (i : Fin N) :
    IsC1OnIci (trackingBoundaryQH2 q d₀ qHatTrace i) ∧
      IsC1OnIci (trackingBoundaryB2 P q d₀ d₁ qHatTrace i) := by
  have hQ j : IsC1OnIci (trackingBoundaryQH2 q d₀ qHatTrace j) :=
    ((hq j).add (hd₀ j)).sub (hqHat j)
  refine ⟨hQ i, ?_⟩
  have hb : trackingBoundaryB2 P q d₀ d₁ qHatTrace i = fun t ↦
      (-P.l • trackingBoundaryQH2 q d₀ qHatTrace i t +
        P.k i • trackingBoundaryQH2 q d₀ qHatTrace (prevAgent i) t) + d₁ i t :=
    funext fun t ↦ by simp [trackingBoundaryB2, smul_eq_mul]
  rw [hb]; exact (((hQ i).const_smul (-P.l)).add ((hQ (prevAgent i)).const_smul (P.k i))).add
    (hd₁ i)

private lemma isC2OnIci_trackingBoundary {N : ℕ} [NeZero N] (P : MASParams N)
    {q d₀ d₁ qHatTrace : Fin N → ℝ → ℝ} (hq : ∀ i, IsC2OnIci (q i))
    (hd₀ : ∀ i, IsC2OnIci (d₀ i)) (hd₁ : ∀ i, IsC2OnIci (d₁ i))
    (hqHat : ∀ i, IsC2OnIci (qHatTrace i)) (i : Fin N) :
    IsC2OnIci (trackingBoundaryQH2 q d₀ qHatTrace i) ∧
      IsC2OnIci (trackingBoundaryB2 P q d₀ d₁ qHatTrace i) := by
  have hQ j : IsC2OnIci (trackingBoundaryQH2 q d₀ qHatTrace j) :=
    ((hq j).add (hd₀ j)).sub (hqHat j)
  refine ⟨hQ i, ?_⟩
  have hb : trackingBoundaryB2 P q d₀ d₁ qHatTrace i = fun t ↦
      (-P.l • trackingBoundaryQH2 q d₀ qHatTrace i t +
        P.k i • trackingBoundaryQH2 q d₀ qHatTrace (prevAgent i) t) + d₁ i t :=
    funext fun t ↦ by simp [trackingBoundaryB2, smul_eq_mul]
  rw [hb]; exact (((hQ i).const_smul (-P.l)).add ((hQ (prevAgent i)).const_smul (P.k i))).add
    (hd₁ i)

theorem isH2C1Solution_trackingLiftH2 {N : ℕ} [NeZero N] (P : MASParams N)
    {q d₀ d₁ qHatTrace : Fin N → ℝ → ℝ} (hq : ∀ i, IsC1OnIci (q i))
    (hd₀ : ∀ i, IsC1OnIci (d₀ i)) (hd₁ : ∀ i, IsC1OnIci (d₁ i))
    (hqHat : ∀ i, IsC1OnIci (qHatTrace i)) (i : Fin N) :
    IsH2C1Solution (trackingLiftH2 P q d₀ d₁ qHatTrace i) :=
  let hb := isC1OnIci_trackingBoundary P hq hd₀ hd₁ hqHat i
  isH2C1Solution_quadLiftH2 hb.1 hb.2

theorem isC1OnIci_trackingLiftedFL2 {N : ℕ} [NeZero N] (P : MASParams N)
    {q d₀ d₁ qHatTrace : Fin N → ℝ → ℝ} {fL2 : Fin N → ℝ → ScalarL2}
    (hq : ∀ i, IsC2OnIci (q i)) (hd₀ : ∀ i, IsC2OnIci (d₀ i))
    (hd₁ : ∀ i, IsC2OnIci (d₁ i)) (hqHat : ∀ i, IsC2OnIci (qHatTrace i))
    (hf : ∀ i, IsC1OnIci (fL2 i)) :
    IsC1OnIci (trackingLiftedFL2 P q d₀ d₁ qHatTrace fL2) := by
  refine isC1OnIci_toStateSpaceL2 fun i ↦ ?_
  have ⟨hQ, hB⟩ := isC2OnIci_trackingBoundary P hq hd₀ hd₁ hqHat i
  have h1 : IsC1OnIci (fun t ↦
      P.α • secondDerivH2L (trackingLiftH2 P q d₀ d₁ qHatTrace i t)) := by
    refine ((hB.isC1OnIci.smul_const (valH2L h2ConstOne)).const_smul (2 * P.α)).congr
      fun t _ ↦ ?_
    dsimp only [trackingLiftH2]; rw [secondDerivH2L_quadLiftH2, smul_smul, smul_smul]; ring_nf
  have h2 : IsC1OnIci (fun t ↦
      P.lam • valH2L (trackingLiftH2 P q d₀ d₁ qHatTrace i t)) := by
    refine (((hQ.isC1OnIci.smul_const (valH2L h2ConstOne)).add
      (hB.isC1OnIci.smul_const (valH2L h2QuadBasis))).const_smul P.lam).congr fun t _ ↦ ?_
    rw [trackingLiftH2, quadLiftH2_def, map_add, map_smul, map_smul]
  have h3 : IsC1OnIci (fun t ↦ timeDerivL2 (trackingLiftH2 P q d₀ d₁ qHatTrace i) t) :=
    ((hQ.2.smul_const (valH2L h2ConstOne)).add
      (hB.2.smul_const (valH2L h2QuadBasis))).congr fun t ht ↦ by
      rw [show trackingLiftH2 P q d₀ d₁ qHatTrace i =
          quadLiftH2 (trackingBoundaryQH2 q d₀ qHatTrace i)
            (trackingBoundaryB2 P q d₀ d₁ qHatTrace i) from rfl]
      exact timeDerivL2_quadLiftH2 hQ.isC1OnIci hB.isC1OnIci ht
  exact (hf i).add ((h1.sub h2).sub h3)

theorem evalZeroH2L_trackingLiftH2 {N : ℕ} [NeZero N] (P : MASParams N)
    (q d₀ d₁ qHatTrace : Fin N → ℝ → ℝ) (i : Fin N) (t : ℝ) :
    evalZeroH2L (trackingLiftH2 P q d₀ d₁ qHatTrace i t) = q i t + d₀ i t - qHatTrace i t := by
  rw [trackingLiftH2, evalZeroH2L_quadLiftH2, trackingBoundaryQH2]

theorem evalOneH2L_trackingLiftH2 {N : ℕ} [NeZero N] (P : MASParams N)
    (q d₀ d₁ qHatTrace : Fin N → ℝ → ℝ) (i : Fin N) (t : ℝ) :
    evalOneH2L (trackingLiftH2 P q d₀ d₁ qHatTrace i t) = q i t + d₀ i t - qHatTrace i t := by
  rw [trackingLiftH2, evalOneH2L_quadLiftH2, trackingBoundaryQH2]

theorem evalOneDerivH2L_trackingLiftH2 {N : ℕ} [NeZero N] (P : MASParams N)
    (q d₀ d₁ qHatTrace : Fin N → ℝ → ℝ) (i : Fin N) (t : ℝ) :
    evalOneDerivH2L (trackingLiftH2 P q d₀ d₁ qHatTrace i t) =
      -P.l * evalOneH2L (trackingLiftH2 P q d₀ d₁ qHatTrace i t) +
        P.k i * evalOneH2L (trackingLiftH2 P q d₀ d₁ qHatTrace (prevAgent i) t) + d₁ i t := by
  dsimp only [trackingLiftH2]
  rw [evalOneDerivH2L_quadLiftH2, trackingBoundaryB2, evalOneH2L_quadLiftH2,
    evalOneH2L_quadLiftH2, trackingBoundaryQH2, trackingBoundaryQH2]

theorem IsH2TrackingErrorSolution.toIsInhomogeneousClassicalSolution {N : ℕ} [NeZero N]
    {P : MASParams N} {uTilde : Fin N → ℝ → SobolevH201} {qHatTrace : Fin N → ℝ → ℝ}
    {fL2 : Fin N → ℝ → ScalarL2} {q d₀ d₁ : Fin N → ℝ → ℝ} {uTilde₀ : Fin N → SobolevH201}
    (hsol : IsH2TrackingErrorSolution P uTilde qHatTrace fL2 q d₀ d₁ uTilde₀)
    (hq : ∀ i, IsC1OnIci (q i)) (hd₀ : ∀ i, IsC1OnIci (d₀ i)) (hd₁ : ∀ i, IsC1OnIci (d₁ i))
    (hqHat : ∀ i, IsC1OnIci (qHatTrace i)) :
    IsInhomogeneousClassicalSolution (opAL2 P) (trackingLiftedFL2 P q d₀ d₁ qHatTrace fL2)
      (WithLp.toLp 2 fun i ↦ valH2L (uTilde₀ i - trackingLiftH2 P q d₀ d₁ qHatTrace i 0))
      (fun t ↦ WithLp.toLp 2 fun i ↦
        valH2L (uTilde i t - trackingLiftH2 P q d₀ d₁ qHatTrace i t)) := by
  have hH_sol i := isH2C1Solution_trackingLiftH2 P hq hd₀ hd₁ hqHat i
  let W i t := uTilde i t - trackingLiftH2 P q d₀ d₁ qHatTrace i t
  have hW_sol i : IsH2C1Solution (W i) := (hsol.reg i).sub (hH_sol i)
  have hdom t (ht : 0 ≤ t) : (WithLp.toLp 2 fun i ↦ valH2L (W i t)) ∈ (opAL2 P).domain := by
    rw [mem_opAL2_domain_iff_h2]
    intro i
    have h0 := eq_on_Ici_of_eq_on_Ioi (evalZeroH2L.continuous.comp_continuousOn
        (hsol.reg i).continuousOn_h2) (((hq i).continuousOn.add (hd₀ i).continuousOn).sub
        (hqHat i).continuousOn) (fun s hs ↦ hsol.bc_left i s hs) ht
    have h1 := eq_on_Ici_of_eq_on_Ioi (evalOneDerivH2L.continuous.comp_continuousOn
        (hsol.reg i).continuousOn_h2) ((((evalOneH2L.continuous.comp_continuousOn
        (hsol.reg i).continuousOn_h2).const_mul (-P.l)).add
        ((evalOneH2L.continuous.comp_continuousOn
        (hsol.reg (prevAgent i)).continuousOn_h2).const_mul (P.k i))).add (hd₁ i).continuousOn)
        (fun s hs ↦ hsol.bc_right i s hs) ht
    dsimp only [W, Function.comp_apply, Pi.add_apply, Pi.sub_apply] at h0 h1 ⊢
    constructor
    · rw [map_sub, evalZeroH2L_trackingLiftH2, h0, sub_self]
    · rw [map_sub, map_sub, map_sub, evalOneDerivH2L_trackingLiftH2, evalOneH2L_trackingLiftH2,
        evalOneH2L_trackingLiftH2, h1]
      ring
  have hderiv t (ht : 0 ≤ t) : HasDerivWithinAt (fun s ↦ WithLp.toLp 2 fun i ↦ valH2L (W i s))
      (WithLp.toLp 2 fun i ↦ timeDerivL2 (W i) t) (Ici 0) t :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦
      ScalarL2)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t
      (hasDerivWithinAt_pi.mpr fun i ↦ (hW_sol i).hasDerivWithinAt ht)
  rw [isInhomogeneousClassicalSolution_iff]
  refine ⟨PiLp.ext fun i ↦ by dsimp only [W]; rw [hsol.ic i],
    fun t ↦ WithLp.toLp 2 fun i ↦ timeDerivL2 (W i) t,
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ScalarL2)).symm.continuous.comp_continuousOn
      (continuousOn_pi.mpr fun i ↦ (hW_sol i).continuousOn_deriv_l2), fun t ht ↦ ?_⟩
  refine ⟨hdom t ht, hderiv t ht, PiLp.ext fun i ↦ ?_⟩
  rw [PiLp.add_apply, opAL2_apply_h2 P (fun j ↦ W j t) (hdom t ht) i]
  have hdt := IsH2C1Solution.timeDerivL2_eq_of_hasDerivWithinAt (u := W i)
    (u' := fun s ↦ timeDerivL2 (uTilde i) s -
      timeDerivL2 (trackingLiftH2 P q d₀ d₁ qHatTrace i) s) (fun s hs ↦
      (((hsol.reg i).hasDerivWithinAt hs).sub ((hH_sol i).hasDerivWithinAt hs)).congr
        (fun r _ ↦ map_sub valH2L (uTilde i r) _) (map_sub valH2L (uTilde i s) _)) ht
  dsimp only [W, trackingLiftedFL2] at hdt ⊢
  rw [hdt, hsol.pde i t ht, map_sub, map_sub, smul_sub, smul_sub]
  abel

private lemma zero_classical_solution {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : X →ₗ.[ℝ] X) : IsInhomogeneousClassicalSolution A (0 : ℝ → X) 0 0 := by
  rw [isInhomogeneousClassicalSolution_iff]
  refine ⟨rfl, 0, continuousOn_const, fun t _ ↦ ⟨A.domain.zero_mem,
    hasDerivWithinAt_const t (Ici 0) 0, by
      simp [show (⟨0, A.domain.zero_mem⟩ : A.domain) = 0 from rfl]⟩⟩

/-- Unconditional $H^2 \cap C^1_t$ uniqueness for Theorem 4.1. -/
theorem theorem_4_1_h2_uniqueness {N : ℕ} [NeZero N] (P : MASParams N)
    {uTilde₁ uTilde₂ : Fin N → ℝ → SobolevH201} {qHatTrace : Fin N → ℝ → ℝ}
    {fL2 : Fin N → ℝ → ScalarL2} {q d₀ d₁ : Fin N → ℝ → ℝ} {uTilde₀ : Fin N → SobolevH201}
    (h₁ : IsH2TrackingErrorSolution P uTilde₁ qHatTrace fL2 q d₀ d₁ uTilde₀)
    (h₂ : IsH2TrackingErrorSolution P uTilde₂ qHatTrace fL2 q d₀ d₁ uTilde₀)
    {i : Fin N} {t : ℝ} (ht : 0 ≤ t) : uTilde₁ i t = uTilde₂ i t := by
  let Δ i s := uTilde₁ i s - uTilde₂ i s
  have hΔ i : IsH2C1Solution (Δ i) := (h₁.reg i).sub (h₂.reg i)
  have hdom s (hs : 0 ≤ s) : (WithLp.toLp 2 fun j ↦ valH2L (Δ j s)) ∈ (opAL2 P).domain := by
    rw [mem_opAL2_domain_iff_h2]
    intro j
    rcases hs.eq_or_lt with rfl | hpos
    · have h0 k : Δ k 0 = 0 := by dsimp only [Δ]; rw [h₁.ic k, h₂.ic k, sub_self]
      rw [h0 j, h0 (prevAgent j)]; simp
    · exact ⟨by dsimp only [Δ]; rw [map_sub, h₁.bc_left j s hpos, h₂.bc_left j s hpos, sub_self],
        by dsimp only [Δ]; rw [map_sub, map_sub, map_sub, h₁.bc_right j s hpos,
          h₂.bc_right j s hpos]; ring⟩
  have hcls : IsInhomogeneousClassicalSolution (opAL2 P) 0 0
      (fun s ↦ WithLp.toLp 2 fun j ↦ valH2L (Δ j s)) := by
    rw [isInhomogeneousClassicalSolution_iff]
    refine ⟨PiLp.ext fun j ↦ by dsimp only [Δ]; rw [h₁.ic j, h₂.ic j, sub_self, map_zero]; rfl,
      fun s ↦ WithLp.toLp 2 fun j ↦ timeDerivL2 (Δ j) s,
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ScalarL2)).symm.continuous.comp_continuousOn
        (continuousOn_pi.mpr fun j ↦ (hΔ j).continuousOn_deriv_l2), fun s hs ↦ ⟨hdom s hs,
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦
          ScalarL2)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt s
          (hasDerivWithinAt_pi.mpr fun j ↦ (hΔ j).hasDerivWithinAt hs), PiLp.ext fun j ↦ ?_⟩⟩
    rw [PiLp.add_apply, Pi.zero_apply, PiLp.zero_apply, add_zero, opAL2_apply_h2 P _ (hdom s hs) j]
    have hdt := IsH2C1Solution.timeDerivL2_eq_of_hasDerivWithinAt (u := Δ j)
      (u' := fun τ ↦ timeDerivL2 (uTilde₁ j) τ - timeDerivL2 (uTilde₂ j) τ) (fun τ hτ ↦
        (((h₁.reg j).hasDerivWithinAt hτ).sub ((h₂.reg j).hasDerivWithinAt hτ)).congr
          (fun r _ ↦ map_sub valH2L _ _) (map_sub valH2L _ _)) hs
    dsimp only [Δ] at hdt ⊢
    rw [hdt, h₁.pde j s hs, h₂.pde j s hs, map_sub, map_sub, smul_sub, smul_sub]
    abel
  have hz := zero_classical_solution (opAL2 P)
  rw [← semigroupA_generator P] at hcls hz
  have heq := congrArg (fun Z : StateSpaceL2 N ↦ Z i) (hcls.unique hz ht)
  dsimp only [Δ] at heq
  simp only [Pi.zero_apply, PiLp.zero_apply, map_sub, sub_eq_zero] at heq
  exact valH2L_injective heq

/-- Constructive un-lifted $H^2(0, 1) \cap C^1_t(L^2(0, 1))$ well-posedness and uniqueness for
Theorem 4.1 on `SobolevH201` initial data. -/
theorem theorem_4_1_h2_well_posedness {N : ℕ} [NeZero N] (P : MASParams N)
    (uTilde₀ : Fin N → SobolevH201) {q d₀ d₁ qHatTrace : Fin N → ℝ → ℝ}
    {fL2 : Fin N → ℝ → ScalarL2} (hq : ∀ i, IsC2OnIci (q i)) (hd₀ : ∀ i, IsC2OnIci (d₀ i))
    (hd₁ : ∀ i, IsC2OnIci (d₁ i)) (hqHat : ∀ i, IsC2OnIci (qHatTrace i))
    (hf : ∀ i, IsC1OnIci (fL2 i))
    (hcc_left : ∀ i : Fin N, evalZeroH2L (uTilde₀ i) = q i 0 + d₀ i 0 - qHatTrace i 0)
    (hcc_right : ∀ i : Fin N, evalOneDerivH2L (uTilde₀ i) =
      -P.l * evalOneH2L (uTilde₀ i) + P.k i * evalOneH2L (uTilde₀ (prevAgent i)) + d₁ i 0) :
    let F := trackingLiftedFL2 P q d₀ d₁ qHatTrace fL2
    let Φ₀ : StateSpaceL2 N := WithLp.toLp 2 fun i ↦
      valH2L (uTilde₀ i - trackingLiftH2 P q d₀ d₁ qHatTrace i 0)
    let Φ := (semigroupA P).duhamel F Φ₀
    let uTilde i t := h2OfL2 (Φ t i) + trackingLiftH2 P q d₀ d₁ qHatTrace i t
    IsH2TrackingErrorSolution P uTilde qHatTrace fL2 q d₀ d₁ uTilde₀ ∧
      ∀ v : Fin N → ℝ → SobolevH201,
        IsH2TrackingErrorSolution P v qHatTrace fL2 q d₀ d₁ uTilde₀ →
        ∀ i : Fin N, ∀ t : ℝ, 0 ≤ t → v i t = uTilde i t := by
  intro F Φ₀ Φ uTilde
  have hF_c1 := isC1OnIci_trackingLiftedFL2 P hq hd₀ hd₁ hqHat hf
  have hΦ₀_dom : Φ₀ ∈ (opAL2 P).domain := by
    rw [show Φ₀ = WithLp.toLp 2 fun i ↦
        valH2L (uTilde₀ i - trackingLiftH2 P q d₀ d₁ qHatTrace i 0) from rfl,
      mem_opAL2_domain_iff_h2]
    intro i; refine ⟨?_, ?_⟩
    · rw [map_sub, evalZeroH2L_trackingLiftH2, hcc_left i, sub_self]
    · rw [map_sub, map_sub, map_sub, evalOneDerivH2L_trackingLiftH2, hcc_right i,
        evalOneH2L_trackingLiftH2, evalOneH2L_trackingLiftH2]
      ring
  have hΦ₀' : Φ₀ ∈ (semigroupA P).toStronglyContinuousSemigroup.domain := by
    rwa [← (semigroupA P).toStronglyContinuousSemigroup.generator_domain, semigroupA_generator P]
  have hcls : IsInhomogeneousClassicalSolution (opAL2 P) F Φ₀ Φ := by
    rw [← semigroupA_generator P]
    exact isInhomogeneousClassicalSolution_duhamel_of_c1
      (semigroupA P).toStronglyContinuousSemigroup hΦ₀' hF_c1.2
      fun t ht ↦ hF_c1.hasDerivWithinAt ht
  have ⟨hΦ_h2, _, hΦ_pde, hΦ_bc, hΦ_ic⟩ :=
    isH2C1Solution_of_classical_opAL2 P hF_c1.continuousOn hcls
  have hH i := isH2C1Solution_trackingLiftH2 P (fun j ↦ (hq j).isC1OnIci)
    (fun j ↦ (hd₀ j).isC1OnIci) (fun j ↦ (hd₁ j).isC1OnIci) (fun j ↦ (hqHat j).isC1OnIci) i
  have huT_sol : IsH2TrackingErrorSolution P uTilde qHatTrace fL2 q d₀ d₁ uTilde₀ :=
    { reg := fun i ↦ (hΦ_h2 i).add (hH i)
      pde := fun i t ht ↦ by
        have hdt := IsH2C1Solution.timeDerivL2_eq_of_hasDerivWithinAt (u := uTilde i)
          (u' := fun s ↦ timeDerivL2 (fun r ↦ h2OfL2 (Φ r i)) s +
            timeDerivL2 (trackingLiftH2 P q d₀ d₁ qHatTrace i) s) (fun s hs ↦
            (((hΦ_h2 i).hasDerivWithinAt hs).add ((hH i).hasDerivWithinAt hs)).congr
              (fun r _ ↦ map_add valH2L _ _) (map_add valH2L _ _)) ht
        dsimp only [uTilde] at hdt ⊢
        rw [hdt, hΦ_pde i t ht, map_add, map_add, smul_add, smul_add]
        dsimp only [F, trackingLiftedFL2]; rw [PiLp.toLp_apply]
        abel
      bc_left := fun i t ht ↦ by
        dsimp only [uTilde]; rw [map_add, (hΦ_bc i t ht.le).1, evalZeroH2L_trackingLiftH2, zero_add]
      bc_right := fun i t ht ↦ by
        dsimp only [uTilde]
        rw [map_add, map_add, map_add, (hΦ_bc i t ht.le).2, evalOneDerivH2L_trackingLiftH2]
        ring
      ic := fun i ↦ by
        dsimp only [uTilde]; rw [hΦ_ic i]
        have heq : Φ₀ i = valH2L (uTilde₀ i - trackingLiftH2 P q d₀ d₁ qHatTrace i 0) := rfl
        rw [heq, h2OfL2_valH2L, sub_add_cancel] }
  exact ⟨huT_sol, fun v hv _ _ ht ↦ theorem_4_1_h2_uniqueness P hv huT_sol ht⟩

/-! ### Section 3: Iterated $C^k_t$ Duhamel regularity and causal trace $C^2_t$ regularity -/

theorem mem_generator_domain_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : StronglyContinuousSemigroup X) {x : X} :
    x ∈ S.generator.domain ↔ x ∈ S.domain := by rw [S.generator_domain]

theorem IsC1OnIci.duhamel {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (S : ContractionSemigroup X) {x₀ : X} (hx₀ : x₀ ∈ S.toStronglyContinuousSemigroup.domain)
    {f : ℝ → X} (hf : IsC1OnIci f) :
    IsC1OnIci (S.duhamel f x₀) ∧
      Set.EqOn (derivWithin (S.duhamel f x₀) (Ici 0))
        (S.duhamel (derivWithin f (Ici 0))
          (S.toStronglyContinuousSemigroup.generator ⟨x₀,
            (mem_generator_domain_iff S.toStronglyContinuousSemigroup).mpr hx₀⟩ + f 0))
        (Ici 0) := by
  have hd t (ht : 0 ≤ t) := hasDerivWithinAt_duhamel_of_c1 S.toStronglyContinuousSemigroup hx₀
    hf.2 (fun s hs ↦ hf.hasDerivWithinAt hs) ht
  have hcont := S.toStronglyContinuousSemigroup.continuousOn_duhamel hf.2
    (S.toStronglyContinuousSemigroup.generator ⟨x₀,
      (mem_generator_domain_iff S.toStronglyContinuousSemigroup).mpr hx₀⟩ + f 0)
  exact ⟨IsC1OnIci.of_hasDerivWithinAt hcont hd, IsC1OnIci.derivWithin_eq_of_hasDerivWithinAt hd⟩

theorem IsC2OnIci.duhamel {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (S : ContractionSemigroup X) {x₀ : X} (hx₀ : x₀ ∈ S.toStronglyContinuousSemigroup.domain)
    {f : ℝ → X} (hf : IsC2OnIci f)
    (hx₁ : S.toStronglyContinuousSemigroup.generator ⟨x₀,
      (mem_generator_domain_iff S.toStronglyContinuousSemigroup).mpr hx₀⟩ + f 0 ∈
        S.toStronglyContinuousSemigroup.domain) :
    IsC2OnIci (S.duhamel f x₀) ∧
      Set.EqOn (derivWithin (S.duhamel f x₀) (Ici 0))
        (S.duhamel (derivWithin f (Ici 0))
          (S.toStronglyContinuousSemigroup.generator ⟨x₀,
            (mem_generator_domain_iff S.toStronglyContinuousSemigroup).mpr hx₀⟩ + f 0))
        (Ici 0) := by
  have h1 := hf.1.duhamel S hx₀
  have h2 := hf.2.duhamel S hx₁
  exact ⟨⟨h1.1, h2.1.congr h1.2⟩, h1.2⟩

theorem IsC3OnIci.duhamel {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (S : ContractionSemigroup X) {x₀ : X} (hx₀ : x₀ ∈ S.toStronglyContinuousSemigroup.domain)
    {f : ℝ → X} (hf : IsC3OnIci f)
    (hx₁ : S.toStronglyContinuousSemigroup.generator ⟨x₀,
      (mem_generator_domain_iff S.toStronglyContinuousSemigroup).mpr hx₀⟩ + f 0 ∈
        S.toStronglyContinuousSemigroup.domain)
    (hx₂ : S.toStronglyContinuousSemigroup.generator
      ⟨S.toStronglyContinuousSemigroup.generator ⟨x₀,
          (mem_generator_domain_iff S.toStronglyContinuousSemigroup).mpr hx₀⟩ + f 0,
        (mem_generator_domain_iff S.toStronglyContinuousSemigroup).mpr hx₁⟩ +
      derivWithin f (Ici 0) 0 ∈ S.toStronglyContinuousSemigroup.domain) :
    IsC3OnIci (S.duhamel f x₀) ∧
      Set.EqOn (derivWithin (S.duhamel f x₀) (Ici 0))
        (S.duhamel (derivWithin f (Ici 0))
          (S.toStronglyContinuousSemigroup.generator ⟨x₀,
            (mem_generator_domain_iff S.toStronglyContinuousSemigroup).mpr hx₀⟩ + f 0))
        (Ici 0) := by
  have h1 := hf.1.duhamel S hx₀
  have h2 := hf.2.duhamel S hx₁ hx₂
  exact ⟨⟨h1.1, h2.1.congr h1.2⟩, h1.2⟩

/-- Bounded linear left-trace functional on `(opObsL2 P).domain` via the Lax–Milgram solver
`z - A z ↦ (A_form⁻¹)(z - A z)(0)`. -/
def obsTraceCLM {N : ℕ} (P : MASParams N) : ScalarL2 →L[ℝ] ℝ :=
  evalZeroL.comp (weakSolOfForm (W1p.valueL (mu := volume) (Omega := interval01) (p := 2))
    (isCoercive_formObs P zero_le_one))

theorem obsTraceCLM_def {N : ℕ} (P : MASParams N) :
    obsTraceCLM P = evalZeroL.comp (weakSolOfForm (W1p.valueL (mu := volume) (Omega := interval01)
      (p := 2)) (isCoercive_formObs P zero_le_one)) := by unfold obsTraceCLM; rfl

/-- Continuous boundary trace evaluation $u \mapsto u(0)$ on `(opObsL2 P).domain`. -/
def obsTraceZero {N : ℕ} (P : MASParams N) (u : (opObsL2 P).domain) : ℝ :=
  obsTraceCLM P ((u : ScalarL2) - opObsL2 P u)

theorem obsTraceZero_def {N : ℕ} (P : MASParams N) (u : (opObsL2 P).domain) :
    obsTraceZero P u = obsTraceCLM P ((u : ScalarL2) - opObsL2 P u) := by
  unfold obsTraceZero; rfl

/-- Totalized extension of `obsTraceZero` to `ScalarL2`. -/
def obsTraceZeroVal {N : ℕ} (P : MASParams N) (z : ScalarL2) : ℝ := by
  classical exact if hz : z ∈ (opObsL2 P).domain then obsTraceZero P ⟨z, hz⟩ else 0

theorem obsTraceZeroVal_of_mem {N : ℕ} (P : MASParams N) {z : ScalarL2}
    (hz : z ∈ (opObsL2 P).domain) : obsTraceZeroVal P z = obsTraceZero P ⟨z, hz⟩ := by
  classical simp [obsTraceZeroVal, hz]

theorem obsTraceZero_value_eq {N : ℕ} (P : MASParams N) (u : (opObsL2 P).domain) :
    W1p.value (weakSolOfForm (W1p.valueL (mu := volume) (Omega := interval01) (p := 2))
      (isCoercive_formObs P zero_le_one) ((u : ScalarL2) - opObsL2 P u)) = (u : ScalarL2) := by
  obtain ⟨uH, huH, hweak⟩ := exists_h1_of_mem_opObsL2_domain P u
  rw [← eq_weakSolOfForm _ (isCoercive_formObs P zero_le_one) hweak]
  exact (W1p.valueL_apply uH).symm.trans huH

theorem evalZeroH2L_h2OfL2_eq_obsTraceZero {N : ℕ} (P : MASParams N) {z : ScalarL2}
    (hz : z ∈ (opObsL2 P).domain) :
    evalZeroH2L (h2OfL2 z) = obsTraceZero P ⟨z, hz⟩ := by
  have ⟨hv, hbc0, hbc1, hop⟩ := h2OfL2_opObsL2_spec P hz
  have hweak : ∀ v : SobolevH101, formObs P 1 (h1OfH2L (h2OfL2 z)) v =
      ⟪z - opObsL2 P ⟨z, hz⟩, W1p.valueL (mu := volume) (Omega := interval01) (p := 2) v⟫_ℝ :=
    fun v ↦ by
      rw [formObs_apply, sobolevH2_ibp, hbc0, hbc1, zero_mul, sub_zero, ← evalOneH2L_apply,
        W1p.valueL_apply, hop, show W1p.value (h1OfH2L (h2OfL2 z)) = z from by
          rw [h1OfH2L_apply, Wkp.value_lowerOrder_one, ← valH2L_apply, hv],
        inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left, conj_trivial,
        conj_trivial]
      ring
  have hsol := eq_weakSolOfForm (W1p.valueL (mu := volume) (Omega := interval01) (p := 2))
    (isCoercive_formObs P zero_le_one) hweak
  rw [obsTraceZero, obsTraceCLM, ContinuousLinearMap.comp_apply, ← hsol, evalZeroH2L_apply]

/-- Causal observer boundary trace $\hat{q}^{(i)}(0, t) := q^{(i)}(t) - \widetilde{q}^{(i)}(0,
t)$. -/
def causalObsTrace {N : ℕ} (P : MASParams N) (q : Fin N → ℝ → ℝ)
    (fL2 : Fin N → ℝ → ScalarL2) (qTilde₀ : Fin N → ScalarL2) (i : Fin N) (t : ℝ) : ℝ :=
  q i t - obsTraceZeroVal P ((semigroupObs P).duhamel (fL2 i) (qTilde₀ i) t)

theorem causalObsTrace_def {N : ℕ} (P : MASParams N) (q : Fin N → ℝ → ℝ)
    (fL2 : Fin N → ℝ → ScalarL2) (qTilde₀ : Fin N → ScalarL2) (i : Fin N) (t : ℝ) :
    causalObsTrace P q fL2 qTilde₀ i t =
      q i t - obsTraceZeroVal P ((semigroupObs P).duhamel (fL2 i) (qTilde₀ i) t) := by
  unfold causalObsTrace; rfl

theorem causalObsTrace_nonneg {N : ℕ} (P : MASParams N) (q : Fin N → ℝ → ℝ)
    (fL2 : Fin N → ℝ → ScalarL2) (qTilde₀ : Fin N → ScalarL2) (i : Fin N) {t : ℝ}
    (hz : (semigroupObs P).duhamel (fL2 i) (qTilde₀ i) t ∈ (opObsL2 P).domain) :
    causalObsTrace P q fL2 qTilde₀ i t =
      q i t - obsTraceZero P ⟨(semigroupObs P).duhamel (fL2 i) (qTilde₀ i) t, hz⟩ := by
  rw [causalObsTrace, obsTraceZeroVal_of_mem P hz]

private lemma linearPMap_apply_congr {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A B : X →ₗ.[ℝ] X} (hAB : A = B) {x y : X} (hxy : x = y)
    (hx : x ∈ A.domain) (hy : y ∈ B.domain) : A ⟨x, hx⟩ = B ⟨y, hy⟩ := by
  subst hAB; subst hxy; rfl

theorem causalObsTrace_isC2OnIci {N : ℕ} (P : MASParams N) (q : Fin N → ℝ → ℝ)
    (fL2 : Fin N → ℝ → ScalarL2) (qTilde₀ : Fin N → ScalarL2) (i : Fin N)
    (hq : IsC2OnIci (q i)) (hf : IsC3OnIci (fL2 i))
    (hx₀ : qTilde₀ i ∈ (opObsL2 P).domain)
    (hx₁ : opObsL2 P ⟨qTilde₀ i, hx₀⟩ + fL2 i 0 ∈ (opObsL2 P).domain)
    (hx₂ : opObsL2 P ⟨_, hx₁⟩ + derivWithin (fL2 i) (Ici 0) 0 ∈ (opObsL2 P).domain) :
    IsC2OnIci (causalObsTrace P q fL2 qTilde₀ i) := by
  let S := (semigroupObs P).toStronglyContinuousSemigroup
  have hgen : S.generator = opObsL2 P := semigroupObs_generator P
  have hx₀_gen : qTilde₀ i ∈ S.generator.domain := by rw [hgen]; exact hx₀
  have hx₀' : qTilde₀ i ∈ S.domain := (mem_generator_domain_iff S).mp hx₀_gen
  let x₁ : ScalarL2 := opObsL2 P ⟨qTilde₀ i, hx₀⟩ + fL2 i 0
  have hx₁_eq : S.generator ⟨qTilde₀ i, hx₀_gen⟩ + fL2 i 0 = x₁ := by
    dsimp only [x₁]; rw [linearPMap_apply_congr hgen rfl hx₀_gen hx₀]
  have hx₁_gen : S.generator ⟨qTilde₀ i, hx₀_gen⟩ + fL2 i 0 ∈ S.generator.domain := by
    rw [hx₁_eq, hgen]; exact hx₁
  have hx₁' : S.generator ⟨qTilde₀ i, hx₀_gen⟩ + fL2 i 0 ∈ S.domain :=
    (mem_generator_domain_iff S).mp hx₁_gen
  have hx₂_eq : S.generator ⟨_, hx₁_gen⟩ + derivWithin (fL2 i) (Ici 0) 0 =
      opObsL2 P ⟨x₁, hx₁⟩ + derivWithin (fL2 i) (Ici 0) 0 := by
    rw [linearPMap_apply_congr hgen hx₁_eq hx₁_gen hx₁]
  have hx₂' : S.generator ⟨_, hx₁_gen⟩ + derivWithin (fL2 i) (Ici 0) 0 ∈ S.domain :=
    (mem_generator_domain_iff S).mp (by rw [hx₂_eq, hgen]; exact hx₂)
  have hdu := IsC3OnIci.duhamel (semigroupObs P) hx₀' hf hx₁' hx₂'
  have hdu_c2 : IsC2OnIci ((semigroupObs P).duhamel (fL2 i) (qTilde₀ i)) :=
    ⟨hdu.1.1, hdu.1.2.1⟩
  let u₁ := (semigroupObs P).duhamel (derivWithin (fL2 i) (Ici 0))
    (S.generator ⟨qTilde₀ i, (mem_generator_domain_iff S).mpr hx₀'⟩ + fL2 i 0)
  have hu₁_c2 : IsC2OnIci u₁ := hdu.1.2.congr hdu.2.symm
  have hf_c2 : IsC2OnIci (fL2 i) := IsC3OnIci.isC2OnIci hf
  have hcls : IsInhomogeneousClassicalSolution (opObsL2 P) (fL2 i) (qTilde₀ i)
      ((semigroupObs P).duhamel (fL2 i) (qTilde₀ i)) := by
    rw [← semigroupObs_generator P]
    exact isInhomogeneousClassicalSolution_duhamel_of_c1 S hx₀' hf.1.2
      fun t ht ↦ hf.1.hasDerivWithinAt ht
  have heq : Set.EqOn
      (fun t ↦ obsTraceZeroVal P ((semigroupObs P).duhamel (fL2 i) (qTilde₀ i) t))
      (fun t ↦ obsTraceCLM P ((semigroupObs P).duhamel (fL2 i) (qTilde₀ i) t - u₁ t + fL2 i t))
      (Ici 0) := fun t ht ↦ by
    have hut := hcls.mem_domain ht
    dsimp only; rw [obsTraceZeroVal_of_mem P hut, obsTraceZero]
    have hd2 := hdu.2 ht
    obtain ⟨_, u', _, hstep⟩ := isInhomogeneousClassicalSolution_iff.mp hcls
    obtain ⟨_, hd', heq_op⟩ := hstep t ht
    have hAu : opObsL2 P ⟨(semigroupObs P).duhamel (fL2 i) (qTilde₀ i) t, hut⟩ =
        u₁ t - fL2 i t := by
      have hu' : derivWithin ((semigroupObs P).duhamel (fL2 i) (qTilde₀ i)) (Ici 0) t =
          opObsL2 P ⟨_, hut⟩ + fL2 i t :=
        (hd'.derivWithin (uniqueDiffOn_Ici 0 t ht)).trans heq_op
      have hdu2 : derivWithin ((semigroupObs P).duhamel (fL2 i) (qTilde₀ i)) (Ici 0) t = u₁ t :=
        hd2
      rw [← hdu2, hu', add_sub_cancel_right]
    rw [hAu]; exact congrArg (obsTraceCLM P) (by abel)
  have htr_c2 : IsC2OnIci
      (fun t ↦ obsTraceZeroVal P ((semigroupObs P).duhamel (fL2 i) (qTilde₀ i) t)) :=
    (((hdu_c2.sub hu₁_c2).add hf_c2).comp_clm (obsTraceCLM P)).congr heq
  exact (hq.sub htr_c2).congr fun _ _ ↦ rfl

/-! ### Section 4: Closed-loop $H^2 \cap C^1_t$ reconstruction and uniqueness (Theorem 4.3) -/

/-- $H^2(0, 1)$-valued quadratic lifting for the reference system and decoupled $w^{(i)}$-system. -/
def refLiftH2 {N : ℕ} (P : MASParams N) (g : ℝ → ℝ) (t : ℝ) : SobolevH201 :=
  quadLiftH2 g (fun s ↦ -P.l * g s) t

theorem refLiftH2_def {N : ℕ} (P : MASParams N) (g : ℝ → ℝ) (t : ℝ) :
    refLiftH2 P g t = quadLiftH2 g (fun s ↦ -P.l * g s) t := by unfold refLiftH2; rfl

/-- Lifted $L^2(0, 1)$ inhomogeneous forcing for the homogeneous Dirichlet–Robin lifting. -/
def refLiftedFL2 {N : ℕ} (P : MASParams N) (g : ℝ → ℝ) (t : ℝ) : ScalarL2 :=
  P.α • secondDerivH2L (refLiftH2 P g t) - P.lam • valH2L (refLiftH2 P g t) -
    timeDerivL2 (refLiftH2 P g) t

theorem refLiftedFL2_def {N : ℕ} (P : MASParams N) (g : ℝ → ℝ) (t : ℝ) :
    refLiftedFL2 P g t = P.α • secondDerivH2L (refLiftH2 P g t) -
      P.lam • valH2L (refLiftH2 P g t) - timeDerivL2 (refLiftH2 P g) t := by
  unfold refLiftedFL2; rfl

theorem isH2C1Solution_refLiftH2 {N : ℕ} (P : MASParams N) {g : ℝ → ℝ} (hg : IsC1OnIci g) :
    IsH2C1Solution (refLiftH2 P g) :=
  isH2C1Solution_quadLiftH2 hg (by
    simpa only [smul_eq_mul] using hg.const_smul (-P.l))

theorem isC1OnIci_refLiftedFL2 {N : ℕ} (P : MASParams N) {g : ℝ → ℝ} (hg : IsC2OnIci g) :
    IsC1OnIci (refLiftedFL2 P g) := by
  have hb : IsC2OnIci (fun s ↦ -P.l * g s) := by
    simpa only [smul_eq_mul] using hg.const_smul (-P.l)
  have h1 : IsC1OnIci (fun t ↦ P.α • secondDerivH2L (refLiftH2 P g t)) := by
    refine ((hb.isC1OnIci.smul_const (valH2L h2ConstOne)).const_smul (2 * P.α)).congr
      fun t _ ↦ ?_
    dsimp only [refLiftH2]; rw [secondDerivH2L_quadLiftH2, smul_smul, smul_smul]; ring_nf
  have h2 : IsC1OnIci (fun t ↦ P.lam • valH2L (refLiftH2 P g t)) := by
    refine (((hg.isC1OnIci.smul_const (valH2L h2ConstOne)).add
      (hb.isC1OnIci.smul_const (valH2L h2QuadBasis))).const_smul P.lam).congr fun t _ ↦ ?_
    rw [refLiftH2, quadLiftH2_def, map_add, map_smul, map_smul]
  have h3 : IsC1OnIci (fun t ↦ timeDerivL2 (refLiftH2 P g) t) :=
    ((hg.2.smul_const (valH2L h2ConstOne)).add
      (hb.2.smul_const (valH2L h2QuadBasis))).congr fun t ht ↦ by
      rw [show refLiftH2 P g = quadLiftH2 g (fun s ↦ -P.l * g s) from rfl]
      exact timeDerivL2_quadLiftH2 hg.isC1OnIci hb.isC1OnIci ht
  exact (h1.sub h2).sub h3

theorem evalZeroH2L_refLiftH2 {N : ℕ} (P : MASParams N) (g : ℝ → ℝ) (t : ℝ) :
    evalZeroH2L (refLiftH2 P g t) = g t := by
  rw [refLiftH2, evalZeroH2L_quadLiftH2]

theorem evalOneH2L_refLiftH2 {N : ℕ} (P : MASParams N) (g : ℝ → ℝ) (t : ℝ) :
    evalOneH2L (refLiftH2 P g t) = g t := by
  rw [refLiftH2, evalOneH2L_quadLiftH2]

theorem evalOneDerivH2L_refLiftH2 {N : ℕ} (P : MASParams N) (g : ℝ → ℝ) (t : ℝ) :
    evalOneDerivH2L (refLiftH2 P g t) = -P.l * evalOneH2L (refLiftH2 P g t) := by
  rw [refLiftH2, evalOneDerivH2L_quadLiftH2, evalOneH2L_quadLiftH2]

theorem IsH2ClosedLoopSolution.toIsH2TrackingErrorSolution {N : ℕ} [NeZero N] {P : MASParams N}
    {u : Fin N → ℝ → SobolevH201} {uRef : ℝ → SobolevH201}
    {v qHat : Fin N → ℝ → SobolevH201} {fL2 : Fin N → ℝ → ScalarL2}
    {q d₀ d₁ : Fin N → ℝ → ℝ} {r : ℝ → ℝ} {u₀ : Fin N → SobolevH201}
    {uRef₀ : SobolevH201} {v₀ qHat₀ : Fin N → SobolevH201}
    (hcl : IsH2ClosedLoopSolution P u uRef v qHat fL2 q d₀ d₁ r u₀ uRef₀ v₀ qHat₀) :
    IsH2TrackingErrorSolution P (fun i t ↦ u i t - uRef t) (fun i t ↦ evalZeroH2L (qHat i t))
      fL2 q d₀ d₁ (fun i ↦ u₀ i - uRef₀) where
  reg := fun i ↦ (hcl.reg_u i).sub hcl.reg_uRef
  pde := fun i t ht ↦ by
    have hdt := IsH2C1Solution.timeDerivL2_eq_of_hasDerivWithinAt (u := fun s ↦ u i s - uRef s)
      (u' := fun s ↦ timeDerivL2 (u i) s - timeDerivL2 uRef s) (fun s hs ↦
      (((hcl.reg_u i).hasDerivWithinAt hs).sub (hcl.reg_uRef.hasDerivWithinAt hs)).congr
        (fun τ _ ↦ map_sub valH2L (u i τ) (uRef τ)) (map_sub valH2L (u i s) (uRef s))) ht
    rw [hdt, hcl.pde_u i t ht, hcl.pde_uRef t ht, map_sub, map_sub, smul_sub, smul_sub]
    abel
  bc_left := fun i t ht ↦ by
    rw [map_sub, hcl.bc_u_left i t ht, hcl.bc_uRef_left t ht]; ring
  bc_right := fun i t ht ↦ by
    rw [map_sub, map_sub, map_sub, hcl.bc_u_right i t ht, hcl.bc_uRef_right t ht]; ring
  ic := fun i ↦ by rw [hcl.ic_u i, hcl.ic_uRef]

private lemma scalarDR_toIsInhomogeneousClassical {N : ℕ} (P : MASParams N)
    {w : ℝ → SobolevH201} {w₀ : SobolevH201} {fL2 : ℝ → ScalarL2} {g : ℝ → ℝ}
    (hw : IsH2C1Solution w) (hg : IsC1OnIci g)
    (hpde : ∀ t : ℝ, 0 ≤ t → timeDerivL2 w t =
      P.α • secondDerivH2L (w t) - P.lam • valH2L (w t) + fL2 t)
    (hbc0 : ∀ t : ℝ, 0 < t → evalZeroH2L (w t) = g t)
    (hbc1 : ∀ t : ℝ, 0 < t → evalOneDerivH2L (w t) = -P.l * evalOneH2L (w t))
    (hic : w 0 = w₀) :
    IsInhomogeneousClassicalSolution (opRefL2 P) (fun t ↦ fL2 t + refLiftedFL2 P g t)
      (valH2L (w₀ - refLiftH2 P g 0)) (fun t ↦ valH2L (w t - refLiftH2 P g t)) := by
  have hH := isH2C1Solution_refLiftH2 P hg
  have hφ : IsH2C1Solution (fun t ↦ w t - refLiftH2 P g t) := hw.sub hH
  have hdom t (ht : 0 ≤ t) : valH2L (w t - refLiftH2 P g t) ∈ (opRefL2 P).domain := by
    rw [mem_opRefL2_domain_iff_h2]
    have h0 := eq_on_Ici_of_eq_on_Ioi (evalZeroH2L.continuous.comp_continuousOn hw.continuousOn_h2)
      hg.continuousOn (fun s hs ↦ hbc0 s hs) ht
    have h1 := eq_on_Ici_of_eq_on_Ioi (evalOneDerivH2L.continuous.comp_continuousOn
      hw.continuousOn_h2) ((evalOneH2L.continuous.comp_continuousOn
      hw.continuousOn_h2).const_mul (-P.l)) (fun s hs ↦ hbc1 s hs) ht
    dsimp only [Function.comp_apply] at h0 h1 ⊢
    exact ⟨by rw [map_sub, evalZeroH2L_refLiftH2, h0, sub_self],
      by rw [map_sub, map_sub, evalOneDerivH2L_refLiftH2, h1]; ring⟩
  rw [isInhomogeneousClassicalSolution_iff]
  refine ⟨by rw [hic], fun t ↦ timeDerivL2 (fun s ↦ w s - refLiftH2 P g s) t,
    hφ.continuousOn_deriv_l2, fun t ht ↦ ⟨hdom t ht, hφ.hasDerivWithinAt ht, ?_⟩⟩
  rw [opRefL2_apply_h2 P _ (hdom t ht)]
  have hdt := IsH2C1Solution.timeDerivL2_eq_of_hasDerivWithinAt
    (u := fun s ↦ w s - refLiftH2 P g s) (u' := fun s ↦ timeDerivL2 w s -
      timeDerivL2 (refLiftH2 P g) s) (fun s hs ↦
      ((hw.hasDerivWithinAt hs).sub (hH.hasDerivWithinAt hs)).congr
        (fun r _ ↦ map_sub valH2L (w r) _) (map_sub valH2L (w s) _)) ht
  dsimp only
  rw [hdt, hpde t ht, map_sub, map_sub, smul_sub, smul_sub, refLiftedFL2]
  abel

theorem IsH2ClosedLoopSolution.uRef_toIsInhomogeneousClassicalSolution {N : ℕ} [NeZero N]
    {P : MASParams N} {u : Fin N → ℝ → SobolevH201} {uRef : ℝ → SobolevH201}
    {v qHat : Fin N → ℝ → SobolevH201} {fL2 : Fin N → ℝ → ScalarL2}
    {q d₀ d₁ : Fin N → ℝ → ℝ} {r : ℝ → ℝ} {u₀ : Fin N → SobolevH201}
    {uRef₀ : SobolevH201} {v₀ qHat₀ : Fin N → SobolevH201}
    (hcl : IsH2ClosedLoopSolution P u uRef v qHat fL2 q d₀ d₁ r u₀ uRef₀ v₀ qHat₀)
    (hr : IsC1OnIci r) :
    IsInhomogeneousClassicalSolution (opRefL2 P) (refLiftedFL2 P r)
      (valH2L (uRef₀ - refLiftH2 P r 0)) (fun t ↦ valH2L (uRef t - refLiftH2 P r t)) := by
  have h := scalarDR_toIsInhomogeneousClassical P (fL2 := (0 : ℝ → ScalarL2)) hcl.reg_uRef hr
    (fun t ht ↦ by simpa only [Pi.zero_apply, add_zero] using hcl.pde_uRef t ht)
    hcl.bc_uRef_left hcl.bc_uRef_right hcl.ic_uRef
  simpa only [Pi.zero_apply, zero_add] using h

theorem IsH2ClosedLoopSolution.w_toIsInhomogeneousClassicalSolution {N : ℕ} [NeZero N]
    {P : MASParams N} {u : Fin N → ℝ → SobolevH201} {uRef : ℝ → SobolevH201}
    {v qHat : Fin N → ℝ → SobolevH201} {fL2 : Fin N → ℝ → ScalarL2}
    {q d₀ d₁ : Fin N → ℝ → ℝ} {r : ℝ → ℝ} {u₀ : Fin N → SobolevH201}
    {uRef₀ : SobolevH201} {v₀ qHat₀ : Fin N → SobolevH201}
    (hcl : IsH2ClosedLoopSolution P u uRef v qHat fL2 q d₀ d₁ r u₀ uRef₀ v₀ qHat₀)
    (hq : ∀ i, IsC1OnIci (q i)) (i : Fin N) :
    IsInhomogeneousClassicalSolution (opRefL2 P) (fun t ↦ fL2 i t + refLiftedFL2 P (q i) t)
      (valH2L ((u₀ i - v₀ i) - refLiftH2 P (q i) 0))
      (fun t ↦ valH2L ((u i t - v i t) - refLiftH2 P (q i) t)) :=
  scalarDR_toIsInhomogeneousClassical P ((hcl.reg_u i).sub (hcl.reg_v i)) (hq i)
    (fun t ht ↦ by
      have hdt := IsH2C1Solution.timeDerivL2_eq_of_hasDerivWithinAt (u := fun s ↦ u i s - v i s)
        (u' := fun s ↦ timeDerivL2 (u i) s - timeDerivL2 (v i) s) (fun s hs ↦
        (((hcl.reg_u i).hasDerivWithinAt hs).sub ((hcl.reg_v i).hasDerivWithinAt hs)).congr
          (fun τ _ ↦ map_sub valH2L (u i τ) (v i τ)) (map_sub valH2L (u i s) (v i s))) ht
      rw [hdt, hcl.pde_u i t ht, hcl.pde_v i t ht, map_sub, map_sub, smul_sub, smul_sub]; abel)
    (fun t ht ↦ by rw [map_sub, hcl.bc_u_left i t ht, hcl.bc_v_left i t ht]; ring)
    (fun t ht ↦ by rw [map_sub, map_sub, hcl.bc_u_right i t ht, hcl.bc_v_right i t ht]; ring)
    (by rw [hcl.ic_u i, hcl.ic_v i])

theorem IsH2ClosedLoopSolution.qTilde_toIsInhomogeneousClassicalSolution {N : ℕ} [NeZero N]
    {P : MASParams N} {u : Fin N → ℝ → SobolevH201} {uRef : ℝ → SobolevH201}
    {v qHat : Fin N → ℝ → SobolevH201} {fL2 : Fin N → ℝ → ScalarL2}
    {q d₀ d₁ : Fin N → ℝ → ℝ} {r : ℝ → ℝ} {u₀ : Fin N → SobolevH201}
    {uRef₀ : SobolevH201} {v₀ qHat₀ : Fin N → SobolevH201}
    (hcl : IsH2ClosedLoopSolution P u uRef v qHat fL2 q d₀ d₁ r u₀ uRef₀ v₀ qHat₀)
    (i : Fin N) :
    IsInhomogeneousClassicalSolution (opObsL2 P) (fL2 i) (valH2L (u₀ i - v₀ i - qHat₀ i))
      (fun t ↦ valH2L (u i t - v i t - qHat i t)) := by
  let qT t := u i t - v i t - qHat i t
  have hqT : IsH2C1Solution qT := ((hcl.reg_u i).sub (hcl.reg_v i)).sub (hcl.reg_qHat i)
  have hdom t (ht : 0 ≤ t) : valH2L (qT t) ∈ (opObsL2 P).domain := by
    rw [mem_opObsL2_domain_iff_h2]
    have h0 := eq_on_Ici_of_eq_on_Ioi (evalZeroDerivH2L.continuous.comp_continuousOn
        hqT.continuousOn_h2) (continuousOn_const (c := (0 : ℝ))) (fun s hs ↦ by
      dsimp only [qT, Function.comp_apply]
      rw [map_sub, map_sub, hcl.bc_qHat_left i s hs]; ring) ht
    have h1 := eq_on_Ici_of_eq_on_Ioi (evalOneDerivH2L.continuous.comp_continuousOn
        hqT.continuousOn_h2) ((evalOneH2L.continuous.comp_continuousOn
        hqT.continuousOn_h2).const_mul (-P.l)) (fun s hs ↦ by
      dsimp only [qT, Function.comp_apply]
      rw [map_sub, map_sub, map_sub, map_sub, hcl.bc_u_right i s hs, hcl.bc_v_right i s hs,
        hcl.bc_qHat_right i s hs]; ring) ht
    exact ⟨h0, h1⟩
  rw [isInhomogeneousClassicalSolution_iff]
  refine ⟨by rw [hcl.ic_u i, hcl.ic_v i,
      hcl.ic_qHat i], fun t ↦ timeDerivL2 qT t, hqT.continuousOn_deriv_l2, fun t ht ↦ ⟨hdom t ht,
      hqT.hasDerivWithinAt ht, ?_⟩⟩
  rw [opObsL2_apply_h2 P (qT t) (hdom t ht)]
  have hdt := IsH2C1Solution.timeDerivL2_eq_of_hasDerivWithinAt (u := qT)
    (u' := fun s ↦ timeDerivL2 (u i) s - timeDerivL2 (v i) s - timeDerivL2 (qHat i) s)
    (fun s hs ↦ ((((hcl.reg_u i).hasDerivWithinAt hs).sub ((hcl.reg_v i).hasDerivWithinAt hs)).sub
      ((hcl.reg_qHat i).hasDerivWithinAt hs)).congr (fun τ _ ↦ by
        dsimp only [qT, Pi.sub_apply]; rw [map_sub, map_sub])
      (by dsimp only [qT, Pi.sub_apply]; rw [map_sub, map_sub])) ht
  dsimp only [qT] at hdt ⊢
  rw [hdt, hcl.pde_u i t ht, hcl.pde_v i t ht, hcl.pde_qHat i t ht, map_sub, map_sub, map_sub,
    map_sub, smul_sub, smul_sub, smul_sub, smul_sub]
  abel

/-- Unconditional $H^2 \cap C^1_t$ uniqueness for Theorem 4.3. -/
theorem theorem_4_2_h2_uniqueness {N : ℕ} [NeZero N] (P : MASParams N)
    {u₁ u₂ : Fin N → ℝ → SobolevH201} {uRef₁ uRef₂ : ℝ → SobolevH201}
    {v₁ v₂ qHat₁ qHat₂ : Fin N → ℝ → SobolevH201} {fL2 : Fin N → ℝ → ScalarL2}
    {q d₀ d₁ : Fin N → ℝ → ℝ} {r : ℝ → ℝ} {u₀ : Fin N → SobolevH201}
    {uRef₀ : SobolevH201} {v₀ qHat₀ : Fin N → SobolevH201}
    (hcl₁ : IsH2ClosedLoopSolution P u₁ uRef₁ v₁ qHat₁ fL2 q d₀ d₁ r u₀ uRef₀ v₀ qHat₀)
    (hcl₂ : IsH2ClosedLoopSolution P u₂ uRef₂ v₂ qHat₂ fL2 q d₀ d₁ r u₀ uRef₀ v₀ qHat₀) :
    ∀ t : ℝ, 0 ≤ t → uRef₁ t = uRef₂ t ∧ ∀ i : Fin N,
      u₁ i t = u₂ i t ∧ v₁ i t = v₂ i t ∧ qHat₁ i t = qHat₂ i t := by
  have hRef_eq {t : ℝ} (ht : 0 ≤ t) : uRef₁ t = uRef₂ t := by
    let Δ t := uRef₁ t - uRef₂ t
    have hΔ : IsH2C1Solution Δ := hcl₁.reg_uRef.sub hcl₂.reg_uRef
    have hdom s (hs : 0 ≤ s) : valH2L (Δ s) ∈ (opRefL2 P).domain := by
      rw [mem_opRefL2_domain_iff_h2]
      rcases hs.eq_or_lt with rfl | hpos
      · have h0 : Δ 0 = 0 := by dsimp only [Δ]; rw [hcl₁.ic_uRef, hcl₂.ic_uRef, sub_self]
        rw [h0]; simp
      · exact ⟨by dsimp only [Δ]; rw [map_sub, hcl₁.bc_uRef_left s hpos,
            hcl₂.bc_uRef_left s hpos, sub_self],
          by dsimp only [Δ]; rw [map_sub, map_sub, hcl₁.bc_uRef_right s hpos,
            hcl₂.bc_uRef_right s hpos]; ring⟩
    have hcls : IsInhomogeneousClassicalSolution (opRefL2 P) 0 0 (fun s ↦ valH2L (Δ s)) := by
      rw [isInhomogeneousClassicalSolution_iff]
      refine ⟨by dsimp only [Δ]; rw [hcl₁.ic_uRef, hcl₂.ic_uRef, sub_self, map_zero],
        timeDerivL2 Δ, hΔ.continuousOn_deriv_l2, fun s hs ↦ ⟨hdom s hs, hΔ.hasDerivWithinAt hs,
          ?_⟩⟩
      rw [opRefL2_apply_h2 P _ (hdom s hs), Pi.zero_apply, add_zero]
      have hdt := IsH2C1Solution.timeDerivL2_eq_of_hasDerivWithinAt (u := Δ)
        (u' := fun τ ↦ timeDerivL2 uRef₁ τ - timeDerivL2 uRef₂ τ) (fun τ hτ ↦
          ((hcl₁.reg_uRef.hasDerivWithinAt hτ).sub (hcl₂.reg_uRef.hasDerivWithinAt hτ)).congr
            (fun r _ ↦ map_sub valH2L _ _) (map_sub valH2L _ _)) hs
      dsimp only [Δ] at hdt ⊢
      rw [hdt, hcl₁.pde_uRef s hs, hcl₂.pde_uRef s hs, map_sub, map_sub, smul_sub, smul_sub]
      abel
    have hz := zero_classical_solution (opRefL2 P)
    rw [← semigroupRef_generator P] at hcls hz
    have heq := hcls.unique hz ht
    dsimp only [Δ] at heq; rw [Pi.zero_apply, map_sub, sub_eq_zero] at heq
    exact valH2L_injective heq
  have hw_eq (i : Fin N) {t : ℝ} (ht : 0 ≤ t) : u₁ i t - v₁ i t = u₂ i t - v₂ i t := by
    let Δ t := (u₁ i t - v₁ i t) - (u₂ i t - v₂ i t)
    have hΔ : IsH2C1Solution Δ :=
      ((hcl₁.reg_u i).sub (hcl₁.reg_v i)).sub ((hcl₂.reg_u i).sub (hcl₂.reg_v i))
    have hdom s (hs : 0 ≤ s) : valH2L (Δ s) ∈ (opRefL2 P).domain := by
      rw [mem_opRefL2_domain_iff_h2]
      rcases hs.eq_or_lt with rfl | hpos
      · have h0 : Δ 0 = 0 := by
          dsimp only [Δ]; rw [hcl₁.ic_u i, hcl₁.ic_v i, hcl₂.ic_u i, hcl₂.ic_v i, sub_self]
        rw [h0]; simp
      · exact ⟨by dsimp only [Δ]; rw [map_sub, map_sub, map_sub, hcl₁.bc_u_left i s hpos,
            hcl₁.bc_v_left i s hpos, hcl₂.bc_u_left i s hpos, hcl₂.bc_v_left i s hpos]; ring,
          by dsimp only [Δ]; simp only [map_sub, hcl₁.bc_u_right i s hpos, hcl₁.bc_v_right i s hpos,
            hcl₂.bc_u_right i s hpos, hcl₂.bc_v_right i s hpos]; ring⟩
    have hcls : IsInhomogeneousClassicalSolution (opRefL2 P) 0 0 (fun s ↦ valH2L (Δ s)) := by
      rw [isInhomogeneousClassicalSolution_iff]
      refine ⟨by dsimp only [Δ]; rw [hcl₁.ic_u i, hcl₁.ic_v i, hcl₂.ic_u i, hcl₂.ic_v i, sub_self,
          map_zero], timeDerivL2 Δ, hΔ.continuousOn_deriv_l2, fun s hs ↦
          ⟨hdom s hs, hΔ.hasDerivWithinAt hs, ?_⟩⟩
      rw [opRefL2_apply_h2 P _ (hdom s hs), Pi.zero_apply, add_zero]
      have hw1 := (hcl₁.reg_u i).sub (hcl₁.reg_v i)
      have hw2 := (hcl₂.reg_u i).sub (hcl₂.reg_v i)
      have hdt := IsH2C1Solution.timeDerivL2_eq_of_hasDerivWithinAt (u := Δ)
        (u' := fun τ ↦ (timeDerivL2 (u₁ i) τ - timeDerivL2 (v₁ i) τ) -
          (timeDerivL2 (u₂ i) τ - timeDerivL2 (v₂ i) τ)) (fun τ hτ ↦
          (((hcl₁.reg_u i).hasDerivWithinAt hτ).sub ((hcl₁.reg_v i).hasDerivWithinAt hτ) |>.sub
            (((hcl₂.reg_u i).hasDerivWithinAt hτ).sub ((hcl₂.reg_v i).hasDerivWithinAt hτ))).congr
            (fun r _ ↦ by dsimp only [Δ, Pi.sub_apply]; simp only [map_sub])
            (by dsimp only [Δ, Pi.sub_apply]; simp only [map_sub])) hs
      dsimp only [Δ] at hdt ⊢
      rw [hdt, hcl₁.pde_u i s hs, hcl₁.pde_v i s hs, hcl₂.pde_u i s hs, hcl₂.pde_v i s hs]
      simp only [map_sub, smul_sub]; abel
    have hz := zero_classical_solution (opRefL2 P)
    rw [← semigroupRef_generator P] at hcls hz
    have heq := hcls.unique hz ht
    dsimp only [Δ] at heq; rw [Pi.zero_apply, map_sub, sub_eq_zero] at heq
    exact valH2L_injective heq
  have hqHat_eq (i : Fin N) {t : ℝ} (ht : 0 ≤ t) : qHat₁ i t = qHat₂ i t := by
    have h1 := hcl₁.qTilde_toIsInhomogeneousClassicalSolution i
    have h2 := hcl₂.qTilde_toIsInhomogeneousClassicalSolution i
    rw [← semigroupObs_generator P] at h1 h2
    have heq := h1.unique h2 ht
    dsimp only at heq
    have hwv := congrArg valH2L (hw_eq i ht)
    rw [map_sub, map_sub] at hwv
    rw [map_sub, map_sub, map_sub, map_sub, hwv, sub_right_inj] at heq
    exact valH2L_injective heq
  have hΔu_sol : ∀ i : Fin N, IsH2C1Solution (fun t ↦ u₁ i t - u₂ i t) :=
    fun i ↦ (hcl₁.reg_u i).sub (hcl₂.reg_u i)
  have hu_eq {t : ℝ} (ht : 0 ≤ t) (i : Fin N) : u₁ i t = u₂ i t := by
    let Δ j s := u₁ j s - u₂ j s
    have hdom s (hs : 0 ≤ s) : (WithLp.toLp 2 fun j ↦ valH2L (Δ j s)) ∈ (opAL2 P).domain := by
      rw [mem_opAL2_domain_iff_h2]
      intro j
      rcases hs.eq_or_lt with rfl | hpos
      · have h0 k : Δ k 0 = 0 := by dsimp only [Δ]; rw [hcl₁.ic_u k, hcl₂.ic_u k, sub_self]
        rw [h0 j, h0 (prevAgent j)]; simp
      · exact ⟨by dsimp only [Δ]; rw [map_sub, hcl₁.bc_u_left j s hpos,
            hcl₂.bc_u_left j s hpos, hqHat_eq j hpos.le]; ring,
          by dsimp only [Δ]; simp only [map_sub, hcl₁.bc_u_right j s hpos,
            hcl₂.bc_u_right j s hpos, hRef_eq hpos.le]; ring⟩
    have hcls : IsInhomogeneousClassicalSolution (opAL2 P) 0 0
        (fun s ↦ WithLp.toLp 2 fun j ↦ valH2L (Δ j s)) := by
      rw [isInhomogeneousClassicalSolution_iff]
      refine ⟨PiLp.ext fun j ↦ by
          dsimp only [Δ]; rw [hcl₁.ic_u j, hcl₂.ic_u j, sub_self, map_zero]; simp,
        fun s ↦ WithLp.toLp 2 fun j ↦ timeDerivL2 (Δ j) s,
        (PiLp.continuousLinearEquiv 2 ℝ
          (fun _ : Fin N ↦ ScalarL2)).symm.continuous.comp_continuousOn
          (continuousOn_pi.mpr fun j ↦ (hΔu_sol j).continuousOn_deriv_l2), fun s hs ↦
          ⟨hdom s hs, (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦
            ScalarL2)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt s
            (hasDerivWithinAt_pi.mpr fun j ↦ (hΔu_sol j).hasDerivWithinAt hs),
          PiLp.ext fun j ↦ ?_⟩⟩
      rw [PiLp.add_apply, Pi.zero_apply, PiLp.zero_apply, add_zero,
        opAL2_apply_h2 P _ (hdom s hs) j]
      have hdt := IsH2C1Solution.timeDerivL2_eq_of_hasDerivWithinAt (u := Δ j)
        (u' := fun τ ↦ timeDerivL2 (u₁ j) τ - timeDerivL2 (u₂ j) τ) (fun τ hτ ↦
          (((hcl₁.reg_u j).hasDerivWithinAt hτ).sub ((hcl₂.reg_u j).hasDerivWithinAt hτ)).congr
            (fun r _ ↦ map_sub valH2L _ _) (map_sub valH2L _ _)) hs
      dsimp only [Δ] at hdt ⊢
      rw [hdt, hcl₁.pde_u j s hs, hcl₂.pde_u j s hs, map_sub, map_sub, smul_sub, smul_sub]; abel
    have hz := zero_classical_solution (opAL2 P)
    rw [← semigroupA_generator P] at hcls hz
    have heq := congrArg (fun Z : StateSpaceL2 N ↦ Z i) (hcls.unique hz ht)
    dsimp only [Δ] at heq; rw [Pi.zero_apply, PiLp.zero_apply, map_sub, sub_eq_zero] at heq
    exact valH2L_injective heq
  intro t ht
  refine ⟨hRef_eq ht, fun i ↦ ⟨hu_eq ht i, ?_, hqHat_eq i ht⟩⟩
  have hw := hw_eq i ht; rw [hu_eq ht i] at hw; exact sub_right_inj.mp hw

private lemma scalarDR_well_posedness {N : ℕ} (P : MASParams N) (w₀ : SobolevH201)
    {g : ℝ → ℝ} {fL2 : ℝ → ScalarL2} (hg : IsC2OnIci g) (hf : IsC1OnIci fL2)
    (hcc0 : evalZeroH2L w₀ = g 0) (hcc1 : evalOneDerivH2L w₀ = -P.l * evalOneH2L w₀) :
    let F := fun t ↦ fL2 t + refLiftedFL2 P g t
    let φ₀ := valH2L (w₀ - refLiftH2 P g 0)
    let φ := (semigroupRef P).duhamel F φ₀
    let w t := h2OfL2 (φ t) + refLiftH2 P g t
    IsH2C1Solution w ∧
      (∀ t : ℝ, 0 ≤ t → timeDerivL2 w t = P.α • secondDerivH2L (w t) - P.lam • valH2L (w t) +
        fL2 t) ∧
      (∀ t : ℝ, 0 < t → evalZeroH2L (w t) = g t ∧
        evalOneDerivH2L (w t) = -P.l * evalOneH2L (w t)) ∧
      w 0 = w₀ := by
  intro F φ₀ φ w
  have hF_c1 : IsC1OnIci F := hf.add (isC1OnIci_refLiftedFL2 P hg)
  have hφ₀_dom : φ₀ ∈ (opRefL2 P).domain := by
    rw [show φ₀ = valH2L (w₀ - refLiftH2 P g 0) from rfl, mem_opRefL2_domain_iff_h2]
    exact ⟨by rw [map_sub, evalZeroH2L_refLiftH2, hcc0, sub_self],
      by rw [map_sub, map_sub, evalOneDerivH2L_refLiftH2, hcc1]; ring⟩
  have hφ₀' : φ₀ ∈ (semigroupRef P).toStronglyContinuousSemigroup.domain := by
    rwa [← (semigroupRef P).toStronglyContinuousSemigroup.generator_domain,
      semigroupRef_generator P]
  have hcls : IsInhomogeneousClassicalSolution (opRefL2 P) F φ₀ φ := by
    rw [← semigroupRef_generator P]
    exact isInhomogeneousClassicalSolution_duhamel_of_c1
      (semigroupRef P).toStronglyContinuousSemigroup hφ₀' hF_c1.2
      fun t ht ↦ hF_c1.hasDerivWithinAt ht
  have ⟨hφ_h2, _, hφ_pde, hφ_bc, hφ_ic⟩ :=
    isH2C1Solution_of_classical_opRefL2 P hF_c1.continuousOn hcls
  have hH := isH2C1Solution_refLiftH2 P hg.isC1OnIci
  refine ⟨hφ_h2.add hH, fun t ht ↦ ?_, fun t ht ↦ ?_, ?_⟩
  · have hdt := IsH2C1Solution.timeDerivL2_eq_of_hasDerivWithinAt (u := w)
      (u' := fun s ↦ timeDerivL2 (fun r ↦ h2OfL2 (φ r)) s + timeDerivL2 (refLiftH2 P g) s)
      (fun s hs ↦ ((hφ_h2.hasDerivWithinAt hs).add (hH.hasDerivWithinAt hs)).congr
        (fun r _ ↦ map_add valH2L _ _) (map_add valH2L _ _)) ht
    dsimp only [w] at hdt ⊢
    rw [hdt, hφ_pde t ht, map_add, map_add, smul_add, smul_add]
    dsimp only [F, refLiftedFL2]; abel
  · dsimp only [w]
    exact ⟨by rw [map_add, (hφ_bc t ht.le).1, evalZeroH2L_refLiftH2, zero_add],
      by rw [map_add, map_add, (hφ_bc t ht.le).2, evalOneDerivH2L_refLiftH2]; ring⟩
  · dsimp only [w]; rw [hφ_ic, h2OfL2_valH2L, sub_add_cancel]

private lemma scalarDR_hom_well_posedness {N : ℕ} (P : MASParams N) (w₀ : SobolevH201)
    {g : ℝ → ℝ} (hg : IsC2OnIci g) (hcc0 : evalZeroH2L w₀ = g 0)
    (hcc1 : evalOneDerivH2L w₀ = -P.l * evalOneH2L w₀) :
    let φ₀ := valH2L (w₀ - refLiftH2 P g 0)
    let φ := (semigroupRef P).duhamel (refLiftedFL2 P g) φ₀
    let w t := h2OfL2 (φ t) + refLiftH2 P g t
    IsH2C1Solution w ∧
      (∀ t : ℝ, 0 ≤ t → timeDerivL2 w t = P.α • secondDerivH2L (w t) - P.lam • valH2L (w t)) ∧
      (∀ t : ℝ, 0 < t → evalZeroH2L (w t) = g t ∧
        evalOneDerivH2L (w t) = -P.l * evalOneH2L (w t)) ∧
      w 0 = w₀ := by
  have h := scalarDR_well_posedness P w₀ (fL2 := 0) hg (isC1OnIci_const 0) hcc0 hcc1
  simpa only [Pi.zero_apply, zero_add, add_zero] using h

/-- Constructive un-lifted $C(\mathbb{R}_{\ge 0}; (H^2(0, 1))^4) \cap C^1(\mathbb{R}_{\ge 0};
(L^2(0, 1))^4)$ closed-loop well-posedness and uniqueness for Theorem 4.3
on genuine `SobolevH201` initial data. -/
theorem theorem_4_2_h2_well_posedness {N : ℕ} [NeZero N] (P : MASParams N)
    (u₀ v₀ qHat₀ : Fin N → SobolevH201) (uRef₀ : SobolevH201)
    {fL2 : Fin N → ℝ → ScalarL2} {q d₀ d₁ : Fin N → ℝ → ℝ} {r : ℝ → ℝ}
    (hcc : H2CompatibilityConditions P u₀ v₀ qHat₀ uRef₀ q d₀ d₁ r)
    (hobs_left : ∀ i : Fin N, evalZeroDerivH2L (qHat₀ i) = evalZeroDerivH2L (u₀ i - v₀ i))
    (hobs_right : ∀ i : Fin N, evalOneDerivH2L (qHat₀ i) = -P.l * evalOneH2L (qHat₀ i))
    (hr : IsC2OnIci r) (hq : ∀ i, IsC2OnIci (q i)) (hd₀ : ∀ i, IsC2OnIci (d₀ i))
    (hd₁ : ∀ i, IsC2OnIci (d₁ i)) (hf : ∀ i, IsC3OnIci (fL2 i))
    (hx₁ : ∀ i : Fin N, opObsL2 P ⟨valH2L (u₀ i - v₀ i - qHat₀ i),
      (mem_opObsL2_domain_iff_h2 P _).mpr ⟨by rw [map_sub, hobs_left i, sub_self], by
        have hw1 : evalOneDerivH2L (u₀ i - v₀ i) = -P.l * evalOneH2L (u₀ i - v₀ i) := by
          have h1 := hcc.cc_tracking_right i; have h2 := hcc.cc_aux_right i
          have h3 := hcc.cc_ref_right; simp only [map_sub] at h1 h2 ⊢; linarith
        simp only [map_sub] at hw1 ⊢; rw [hw1, hobs_right i]; ring⟩⟩ + fL2 i 0 ∈
          (opObsL2 P).domain)
    (hx₂ : ∀ i : Fin N, opObsL2 P ⟨_, hx₁ i⟩ + derivWithin (fL2 i) (Ici 0) 0 ∈
      (opObsL2 P).domain) :
    let qTilde₀ i := valH2L (u₀ i - v₀ i - qHat₀ i)
    let qTilde i t := h2OfL2 ((semigroupObs P).duhamel (fL2 i) (qTilde₀ i) t)
    let qHatTrace i t := causalObsTrace P q fL2 qTilde₀ i t
    let uRef t := h2OfL2 ((semigroupRef P).duhamel (refLiftedFL2 P r)
      (valH2L (uRef₀ - refLiftH2 P r 0)) t) + refLiftH2 P r t
    let w i t := h2OfL2 ((semigroupRef P).duhamel (fun s ↦ fL2 i s + refLiftedFL2 P (q i) s)
      (valH2L ((u₀ i - v₀ i) - refLiftH2 P (q i) 0)) t) + refLiftH2 P (q i) t
    let qHat i t := w i t - qTilde i t
    let uTilde i t := h2OfL2 ((semigroupA P).duhamel (trackingLiftedFL2 P q d₀ d₁ qHatTrace fL2)
      (WithLp.toLp 2 fun j ↦ valH2L ((u₀ j - uRef₀) -
        trackingLiftH2 P q d₀ d₁ qHatTrace j 0)) t i) + trackingLiftH2 P q d₀ d₁ qHatTrace i t
    let u i t := uTilde i t + uRef t
    let v i t := u i t - w i t
    IsH2ClosedLoopSolution P u uRef v qHat fL2 q d₀ d₁ r u₀ uRef₀ v₀ qHat₀ ∧
      (∀ i : Fin N, ∀ t : ℝ, 0 ≤ t → evalZeroH2L (qHat i t) = qHatTrace i t) ∧
      ∀ (u' : Fin N → ℝ → SobolevH201) (uRef' : ℝ → SobolevH201)
        (v' qHat' : Fin N → ℝ → SobolevH201),
        IsH2ClosedLoopSolution P u' uRef' v' qHat' fL2 q d₀ d₁ r u₀ uRef₀ v₀ qHat₀ →
        ∀ t : ℝ, 0 ≤ t → uRef' t = uRef t ∧ ∀ i : Fin N,
          u' i t = u i t ∧ v' i t = v i t ∧ qHat' i t = qHat i t := by
  intro qTilde₀ qTilde qHatTrace uRef w qHat uTilde u v
  have hw_cc0 i : evalZeroH2L (u₀ i - v₀ i) = q i 0 := by
    have h1 := hcc.cc_tracking_left i; have h2 := hcc.cc_aux_left i; have h3 := hcc.cc_ref_left
    rw [map_sub] at h1 ⊢; linarith
  have hw_cc1 i : evalOneDerivH2L (u₀ i - v₀ i) = -P.l * evalOneH2L (u₀ i - v₀ i) := by
    have h1 := hcc.cc_tracking_right i; have h2 := hcc.cc_aux_right i; have h3 := hcc.cc_ref_right
    simp only [map_sub] at h1 h2 ⊢; linarith
  have hqT_dom i : qTilde₀ i ∈ (opObsL2 P).domain := by
    dsimp only [qTilde₀]; rw [mem_opObsL2_domain_iff_h2]
    refine ⟨by rw [map_sub, hobs_left i, sub_self], ?_⟩
    have hw1 := hw_cc1 i
    simp only [map_sub] at hw1 ⊢; rw [hw1, hobs_right i]; ring
  have hqT_cls i : IsInhomogeneousClassicalSolution (opObsL2 P) (fL2 i) (qTilde₀ i)
      ((semigroupObs P).duhamel (fL2 i) (qTilde₀ i)) := by
    have hd : qTilde₀ i ∈ (semigroupObs P).toStronglyContinuousSemigroup.domain := by
      rw [← (semigroupObs P).toStronglyContinuousSemigroup.generator_domain,
        semigroupObs_generator P]
      exact hqT_dom i
    rw [← semigroupObs_generator P]
    exact isInhomogeneousClassicalSolution_duhamel_of_c1
      (semigroupObs P).toStronglyContinuousSemigroup hd (hf i).1.2
      fun t ht ↦ (hf i).1.hasDerivWithinAt ht
  have hqT_h2 i := isH2C1Solution_of_classical_opObsL2 P (hf i).1.continuousOn (hqT_cls i)
  have hRef := scalarDR_hom_well_posedness P uRef₀ hr hcc.cc_ref_left hcc.cc_ref_right
  have hw i := scalarDR_well_posedness P (u₀ i - v₀ i) (hq i)
    (IsC3OnIci.isC2OnIci (hf i)).isC1OnIci (hw_cc0 i) (hw_cc1 i)
  have hRef_h2 : IsH2C1Solution uRef := hRef.1
  have hRef_pde : ∀ t : ℝ, 0 ≤ t →
      timeDerivL2 uRef t = P.α • secondDerivH2L (uRef t) - P.lam • valH2L (uRef t) := hRef.2.1
  have hRef_bc : ∀ t : ℝ, 0 < t →
      evalZeroH2L (uRef t) = r t ∧ evalOneDerivH2L (uRef t) = -P.l * evalOneH2L (uRef t) :=
    hRef.2.2.1
  have hRef_ic : uRef 0 = uRef₀ := hRef.2.2.2
  have hw_h2 i : IsH2C1Solution (w i) := (hw i).1
  have hw_pde i : ∀ t : ℝ, 0 ≤ t → timeDerivL2 (w i) t =
      P.α • secondDerivH2L (w i t) - P.lam • valH2L (w i t) + fL2 i t := (hw i).2.1
  have hw_bc i : ∀ t : ℝ, 0 < t →
      evalZeroH2L (w i t) = q i t ∧ evalOneDerivH2L (w i t) = -P.l * evalOneH2L (w i t) :=
    (hw i).2.2.1
  have hw_ic i : w i 0 = u₀ i - v₀ i := (hw i).2.2.2
  have hqT_reg i : IsH2C1Solution (qTilde i) := (hqT_h2 i).1
  have hqT_pde i : ∀ t : ℝ, 0 ≤ t → timeDerivL2 (qTilde i) t =
      P.α • secondDerivH2L (qTilde i t) - P.lam • valH2L (qTilde i t) + fL2 i t :=
    (hqT_h2 i).2.2.1
  have hqT_bc i : ∀ t : ℝ, 0 ≤ t → evalZeroDerivH2L (qTilde i t) = 0 ∧
      evalOneDerivH2L (qTilde i t) = -P.l * evalOneH2L (qTilde i t) := (hqT_h2 i).2.2.2.1
  have hqT_ic i : qTilde i 0 = u₀ i - v₀ i - qHat₀ i := by
    change h2OfL2 ((semigroupObs P).duhamel (fL2 i) (qTilde₀ i) 0) = _
    rw [(hqT_h2 i).2.2.2.2]; exact h2OfL2_valH2L _
  have hqHatTrace_c2 i : IsC2OnIci (qHatTrace i) :=
    causalObsTrace_isC2OnIci P q fL2 qTilde₀ i (hq i) (hf i) (hqT_dom i) (hx₁ i) (hx₂ i)
  have hqHat_eval i t (ht : 0 ≤ t) : evalZeroH2L (qHat i t) = qHatTrace i t := by
    have hdom := (hqT_cls i).mem_domain ht
    have htr := evalZeroH2L_h2OfL2_eq_obsTraceZero P hdom
    have hw_zero : evalZeroH2L (w i t) = q i t := by
      rcases ht.eq_or_lt with rfl | hpos
      · rw [hw_ic i, hw_cc0 i]
      · exact (hw_bc i t hpos).1
    change evalZeroH2L (w i t - qTilde i t) = _
    dsimp only [qHatTrace]
    rw [map_sub, hw_zero, htr, causalObsTrace_nonneg P q fL2 qTilde₀ i hdom]
  have htr_cc0 i : evalZeroH2L (u₀ i - uRef₀) = q i 0 + d₀ i 0 - qHatTrace i 0 := by
    have h0 := hqHat_eval i 0 le_rfl
    change evalZeroH2L (w i 0 - qTilde i 0) = qHatTrace i 0 at h0
    rw [map_sub, hw_ic i, hqT_ic i, show evalZeroH2L (u₀ i - v₀ i) -
        evalZeroH2L (u₀ i - v₀ i - qHat₀ i) = evalZeroH2L (qHat₀ i) by
      simp only [map_sub]; ring] at h0
    rw [hcc.cc_tracking_left i, h0]
  have huT := theorem_4_1_h2_well_posedness P (fun i ↦ u₀ i - uRef₀) hq hd₀ hd₁ hqHatTrace_c2
    (fun i ↦ (IsC3OnIci.isC2OnIci (hf i)).isC1OnIci) htr_cc0 hcc.cc_tracking_right
  have huT_sol : IsH2TrackingErrorSolution P uTilde qHatTrace fL2 q d₀ d₁ (fun i ↦ u₀ i - uRef₀) :=
    huT.1
  have hu_reg i : IsH2C1Solution (u i) := (huT_sol.reg i).add hRef_h2
  have hu_pde i t (ht : 0 ≤ t) : timeDerivL2 (u i) t =
      P.α • secondDerivH2L (u i t) - P.lam • valH2L (u i t) + fL2 i t := by
    have hdt := IsH2C1Solution.timeDerivL2_eq_of_hasDerivWithinAt (u := u i)
      (u' := fun s ↦ timeDerivL2 (uTilde i) s + timeDerivL2 uRef s) (fun s hs ↦
      (((huT_sol.reg i).hasDerivWithinAt hs).add (hRef_h2.hasDerivWithinAt hs)).congr
        (fun τ _ ↦ map_add valH2L (uTilde i τ) (uRef τ))
        (map_add valH2L (uTilde i s) (uRef s))) ht
    have hsd : secondDerivH2L (u i t) = secondDerivH2L (uTilde i t) + secondDerivH2L (uRef t) :=
      map_add secondDerivH2L (uTilde i t) (uRef t)
    have hva : valH2L (u i t) = valH2L (uTilde i t) + valH2L (uRef t) :=
      map_add valH2L (uTilde i t) (uRef t)
    rw [hdt, huT_sol.pde i t ht, hRef_pde t ht, hsd, hva, smul_add, smul_add]
    set a₁ := P.α • secondDerivH2L (uTilde i t)
    set b₁ := P.lam • valH2L (uTilde i t)
    set a₂ := P.α • secondDerivH2L (uRef t)
    set b₂ := P.lam • valH2L (uRef t)
    abel
  have hu_bc_left i t (ht : 0 < t) :
      evalZeroH2L (u i t) = q i t + (r t - evalZeroH2L (qHat i t) + d₀ i t) := by
    have he0 : evalZeroH2L (u i t) = evalZeroH2L (uTilde i t) + evalZeroH2L (uRef t) :=
      map_add evalZeroH2L (uTilde i t) (uRef t)
    rw [he0, huT_sol.bc_left i t ht, (hRef_bc t ht).1, hqHat_eval i t ht.le]; ring
  have hu_bc_right i t (ht : 0 < t) : evalOneDerivH2L (u i t) = -P.l * evalOneH2L (u i t) +
      P.k i * (evalOneH2L (u (prevAgent i) t) - evalOneH2L (uRef t)) + d₁ i t := by
    have hed : evalOneDerivH2L (u i t) = evalOneDerivH2L (uTilde i t) + evalOneDerivH2L (uRef t) :=
      map_add evalOneDerivH2L (uTilde i t) (uRef t)
    have he1 : evalOneH2L (u i t) = evalOneH2L (uTilde i t) + evalOneH2L (uRef t) :=
      map_add evalOneH2L (uTilde i t) (uRef t)
    have hep : evalOneH2L (u (prevAgent i) t) =
        evalOneH2L (uTilde (prevAgent i) t) + evalOneH2L (uRef t) :=
      map_add evalOneH2L (uTilde (prevAgent i) t) (uRef t)
    rw [hed, he1, hep, huT_sol.bc_right i t ht, (hRef_bc t ht).2]; ring
  have hu_ic i : u i 0 = u₀ i := by
    rw [show u i 0 = uTilde i 0 + uRef 0 from rfl, huT_sol.ic i, hRef_ic]; abel
  have hcl_sol : IsH2ClosedLoopSolution P u uRef v qHat fL2 q d₀ d₁ r u₀ uRef₀ v₀ qHat₀ :=
    { reg_u := hu_reg
      reg_uRef := hRef_h2
      reg_v := fun i ↦ (hu_reg i).sub (hw_h2 i)
      reg_qHat := fun i ↦ (hw_h2 i).sub (hqT_reg i)
      pde_u := hu_pde
      bc_u_left := hu_bc_left
      bc_u_right := hu_bc_right
      ic_u := hu_ic
      pde_uRef := hRef_pde
      bc_uRef_left := fun t ht ↦ (hRef_bc t ht).1
      bc_uRef_right := fun t ht ↦ (hRef_bc t ht).2
      ic_uRef := hRef_ic
      pde_v := fun i t ht ↦ by
        have hdt := IsH2C1Solution.timeDerivL2_eq_of_hasDerivWithinAt (u := v i)
          (u' := fun s ↦ timeDerivL2 (u i) s - timeDerivL2 (w i) s) (fun s hs ↦
          (((hu_reg i).hasDerivWithinAt hs).sub ((hw_h2 i).hasDerivWithinAt hs)).congr
            (fun τ _ ↦ map_sub valH2L (u i τ) (w i τ)) (map_sub valH2L (u i s) (w i s))) ht
        rw [hdt, hu_pde i t ht, hw_pde i t ht, show v i t = u i t - w i t from rfl,
          map_sub, map_sub, smul_sub, smul_sub]; abel
      bc_v_left := fun i t ht ↦ by
        rw [show v i t = u i t - w i t from rfl, map_sub, hu_bc_left i t ht, (hw_bc i t ht).1]
        ring
      bc_v_right := fun i t ht ↦ by
        rw [show v i t = u i t - w i t from rfl, map_sub, map_sub, hu_bc_right i t ht,
          (hw_bc i t ht).2]; ring
      ic_v := fun i ↦ by
        rw [show v i 0 = u i 0 - w i 0 from rfl, hu_ic i, hw_ic i]; abel
      pde_qHat := fun i t ht ↦ by
        have hdt := IsH2C1Solution.timeDerivL2_eq_of_hasDerivWithinAt (u := qHat i)
          (u' := fun s ↦ timeDerivL2 (w i) s - timeDerivL2 (qTilde i) s) (fun s hs ↦
          (((hw_h2 i).hasDerivWithinAt hs).sub ((hqT_reg i).hasDerivWithinAt hs)).congr
            (fun τ _ ↦ map_sub valH2L (w i τ) (qTilde i τ))
            (map_sub valH2L (w i s) (qTilde i s))) ht
        rw [hdt, hw_pde i t ht, hqT_pde i t ht, show qHat i t = w i t - qTilde i t from rfl,
          map_sub, map_sub, smul_sub, smul_sub]; abel
      bc_qHat_left := fun i t ht ↦ by
        have hvw : evalZeroDerivH2L (u i t) - evalZeroDerivH2L (v i t) =
            evalZeroDerivH2L (w i t) := by
          rw [show v i t = u i t - w i t from rfl, map_sub]; ring
        rw [show qHat i t = w i t - qTilde i t from rfl, map_sub, hvw,
          (hqT_bc i t ht.le).1, sub_zero]
      bc_qHat_right := fun i t ht ↦ by
        rw [show qHat i t = w i t - qTilde i t from rfl, map_sub, map_sub, (hw_bc i t ht).2,
          (hqT_bc i t ht.le).2]; ring
      ic_qHat := fun i ↦ by
        rw [show qHat i 0 = w i 0 - qTilde i 0 from rfl, hw_ic i, hqT_ic i]; abel }
  exact ⟨hcl_sol, hqHat_eval, fun u' uRef' v' qHat' hcl' t ht ↦
    theorem_4_2_h2_uniqueness P hcl' hcl_sol t ht⟩

attribute [nolint defsWithUnderscore]
  h2OfL2 trackingBoundaryQH2 trackingBoundaryB2 trackingLiftH2 trackingLiftedFL2
  obsTraceCLM obsTraceZero obsTraceZeroVal causalObsTrace refLiftH2 refLiftedFL2

end Papers.arxiv_2605_19992
end
