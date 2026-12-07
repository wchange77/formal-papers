module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esten Nicolai Wøien, Markus Grasmair, "A
   PDE-based Method for Shape Registration", arXiv:2103.16537, https://arxiv.org/abs/2103.16537.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16537.ValueFunctionPaths
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.DerivComp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousSubstitution.Basic

/-!
# Lipschitz Normalisation and Existence of Optimal Trajectories

Reparametrisation of admissible trajectories into Lipschitz and constant-$L^1$-speed curves,
dyadic Riemann-sum upper semicontinuity of `pathActionOn`, and attainment of the supremum in
`valueFunction` via Arzelà–Ascoli compactness under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2103_16537.exists_lipschitz_admissiblePath_eq_action`: every trajectory in
  $\mathcal{A}(1, x)$ admits an action-preserving $3$-Lipschitz reparametrisation.
* `Papers.arxiv_2103_16537.exists_constL1Speed_admissiblePath_eq_action`: when
  $x_1 + x_2 > 0$, every trajectory in $\mathcal{A}(1, x)$ admits an action-preserving
  reparametrisation satisfying $\psi_1(u) + \psi_2(u) = u(x_1 + x_2)$ on $[0, 1]$.
* `Papers.arxiv_2103_16537.exists_maximizer_valueFunction`: attainment of $u(x)$ by a
  $3$-Lipschitz trajectory in $\mathcal{A}(1, x)$.
* `Papers.arxiv_2103_16537.exists_constL1Speed_maximizer_valueFunction`: attainment of $u(x)$
  by a constant-$L^1$-speed trajectory when $x_1 + x_2 > 0$.

## Source correspondence

* `chapters/problem.tex`: `\label{eq:prob}` (lines 5–12).
* `chapters/value.tex`: `\label{eq:value}` and optimality discussion (lines 6–25).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_16537

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

private lemma cont_coord (i : Fin 2) :
    Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) :=
  (lipschitzWith_iff_dist_le_mul (K := 1) |>.mpr fun x y ↦ by
    simpa [dist_eq_norm, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i).continuous

/-! ### Section 1: Monotone Factorisation and Speed Normalisation -/

private def clamp01 (u : ℝ) : ℝ := max 0 (min u 1)

private lemma clamp01_mem (u : ℝ) : clamp01 u ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left 0 _, max_le zero_le_one (min_le_right u 1)⟩

private lemma clamp01_of_mem {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : clamp01 u = u := by
  simp [clamp01, min_eq_left hu.2, max_eq_right hu.1]

private lemma clamp01_mono : Monotone clamp01 := fun _ _ hab ↦
  max_le_max_left 0 (min_le_min_right 1 hab)

private lemma clamp01_sub_le {a b : ℝ} (hab : a ≤ b) : clamp01 b - clamp01 a ≤ b - a := by
  rw [sub_le_iff_le_add]
  have ha0 : 0 ≤ clamp01 a := (clamp01_mem a).1
  rw [clamp01, max_le_iff]
  refine ⟨by linarith, ?_⟩
  by_cases ha1 : a ≤ 1
  · have hca : a ≤ clamp01 a := by
      rw [clamp01, min_eq_left ha1]
      exact le_max_right 0 a
    linarith [min_le_left b 1]
  · have hca : clamp01 a = 1 := by
      rw [clamp01, min_eq_right (le_of_not_ge ha1), max_eq_right zero_le_one]
    linarith [min_le_right b 1]

private lemma exists_reparam_admissiblePath {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f box01) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ box01)
    {φ : ℝ → EuclideanSpace ℝ (Fin 2)} (hφ : IsAdmissiblePathTo 1 x φ)
    {θ : ℝ → ℝ} (hθ_ac : AbsolutelyContinuousOnInterval θ 0 1)
    (hθ_mono : MonotoneOn θ (Set.Icc 0 1)) (hθ0 : θ 0 = 0) (hθ1 : θ 1 = 1)
    {L : ℝ≥0}
    (hbound : ∀ s₁ ∈ Set.Icc 0 1, ∀ s₂ ∈ Set.Icc 0 1, s₁ ≤ s₂ →
      φ s₂ 0 - φ s₁ 0 ≤ L * (θ s₂ - θ s₁) ∧ φ s₂ 1 - φ s₁ 1 ≤ L * (θ s₂ - θ s₁)) :
    ∃ ψ : ℝ → EuclideanSpace ℝ (Fin 2),
      IsAdmissiblePathTo 1 x ψ ∧
        LipschitzOnWith L (fun u ↦ ψ u 0) unitInterval01 ∧
        LipschitzOnWith L (fun u ↦ ψ u 1) unitInterval01 ∧
        (∀ s ∈ Set.Icc 0 1, ψ (θ s) = φ s) ∧
        pathActionOn f 0 1 ψ = pathActionOn f 0 1 φ := by
  have hθ_cont : ContinuousOn θ (Set.Icc 0 1) := by
    simpa [uIcc_of_le zero_le_one] using hθ_ac.continuousOn
  have hsurj : ∀ v ∈ Set.Icc (0 : ℝ) 1, ∃ s ∈ Set.Icc (0 : ℝ) 1, θ s = v := by
    intro v hv
    have hivt := intermediate_value_Icc zero_le_one hθ_cont
    rw [hθ0, hθ1] at hivt
    exact hivt hv
  let σ : ℝ → ℝ := fun u ↦ Classical.choose (hsurj (clamp01 u) (clamp01_mem u))
  have hσ_mem : ∀ u, σ u ∈ Set.Icc (0 : ℝ) 1 := fun u ↦
    (Classical.choose_spec (hsurj (clamp01 u) (clamp01_mem u))).1
  have hθσ : ∀ u, θ (σ u) = clamp01 u := fun u ↦
    (Classical.choose_spec (hsurj (clamp01 u) (clamp01_mem u))).2
  let ψ : ℝ → EuclideanSpace ℝ (Fin 2) := fun u ↦ φ (σ u)
  have hφ_eq_of_θ_eq : ∀ s₁ ∈ Set.Icc (0 : ℝ) 1, ∀ s₂ ∈ Set.Icc (0 : ℝ) 1,
      θ s₁ = θ s₂ → φ s₁ = φ s₂ := by
    intro s₁ hs₁ s₂ hs₂ hθ_eq
    wlog hle : s₁ ≤ s₂ generalizing s₁ s₂
    · exact (this s₂ hs₂ s₁ hs₁ hθ_eq.symm (le_of_not_ge hle)).symm
    have hb := hbound s₁ hs₁ s₂ hs₂ hle
    have hm0 := hφ.monotoneOn_coord 0 (mem_unitInterval01_iff.mpr hs₁)
      (mem_unitInterval01_iff.mpr hs₂) hle
    have hm1 := hφ.monotoneOn_coord 1 (mem_unitInterval01_iff.mpr hs₁)
      (mem_unitInterval01_iff.mpr hs₂) hle
    dsimp only at hm0 hm1
    rw [hθ_eq, sub_self, mul_zero] at hb
    ext i
    fin_cases i
    · change φ s₁ 0 = φ s₂ 0; linarith [hb.1]
    · change φ s₁ 1 = φ s₂ 1; linarith [hb.2]
  have hψ_comp : ∀ s ∈ Set.Icc (0 : ℝ) 1, ψ (θ s) = φ s := by
    intro s hs
    have hθs_mem : θ s ∈ Set.Icc (0 : ℝ) 1 := by
      rw [← hθ0, ← hθ1]
      exact ⟨hθ_mono ⟨le_rfl, zero_le_one⟩ hs hs.1, hθ_mono hs ⟨zero_le_one, le_rfl⟩ hs.2⟩
    refine hφ_eq_of_θ_eq (σ (θ s)) (hσ_mem (θ s)) s hs ?_
    rw [hθσ, clamp01_of_mem hθs_mem]
  have hψ_step : ∀ i : Fin 2, ∀ u₁ u₂ : ℝ, u₁ ≤ u₂ →
      0 ≤ ψ u₂ i - ψ u₁ i ∧ ψ u₂ i - ψ u₁ i ≤ L * (u₂ - u₁) := by
    intro i u₁ u₂ hu
    have hv : θ (σ u₁) ≤ θ (σ u₂) := by
      rw [hθσ, hθσ]
      exact clamp01_mono hu
    rcases hv.eq_or_lt with heq | hlt
    · have hφeq := hφ_eq_of_θ_eq (σ u₁) (hσ_mem u₁) (σ u₂) (hσ_mem u₂) heq
      dsimp [ψ]
      rw [hφeq, sub_self]
      exact ⟨le_rfl, mul_nonneg L.coe_nonneg (sub_nonneg.mpr hu)⟩
    · have hs_lt : σ u₁ < σ u₂ := by
        by_contra hnot
        exact not_le_of_gt hlt (hθ_mono (hσ_mem u₂) (hσ_mem u₁) (le_of_not_gt hnot))
      have hm := hφ.monotoneOn_coord i (mem_unitInterval01_iff.mpr (hσ_mem u₁))
        (mem_unitInterval01_iff.mpr (hσ_mem u₂)) hs_lt.le
      have hb := hbound (σ u₁) (hσ_mem u₁) (σ u₂) (hσ_mem u₂) hs_lt.le
      have hbi : φ (σ u₂) i - φ (σ u₁) i ≤ L * (θ (σ u₂) - θ (σ u₁)) := by
        fin_cases i
        · exact hb.1
        · exact hb.2
      refine ⟨sub_nonneg.mpr hm, ?_⟩
      calc ψ u₂ i - ψ u₁ i
          ≤ L * (θ (σ u₂) - θ (σ u₁)) := hbi
        _ = L * (clamp01 u₂ - clamp01 u₁) := by rw [hθσ, hθσ]
        _ ≤ L * (u₂ - u₁) :=
            mul_le_mul_of_nonneg_left (clamp01_sub_le hu) L.coe_nonneg
  have hψ_mono : ∀ i : Fin 2, Monotone (fun u ↦ ψ u i) := fun i u₁ u₂ hu ↦
    sub_nonneg.mp (hψ_step i u₁ u₂ hu).1
  have hψ_lip : ∀ i : Fin 2, LipschitzWith L (fun u ↦ ψ u i) := by
    intro i
    rw [lipschitzWith_iff_dist_le_mul]
    intro u₁ u₂
    rcases le_total u₁ u₂ with hu | hu
    · rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hψ_mono i hu)),
        abs_of_nonpos (sub_nonpos.mpr hu), neg_sub, neg_sub]
      exact (hψ_step i u₁ u₂ hu).2
    · rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hψ_mono i hu)),
        abs_of_nonneg (sub_nonneg.mpr hu)]
      exact (hψ_step i u₂ u₁ hu).2
  rcases isAdmissiblePathTo_iff.mp hφ with ⟨_, hφ0, hφ1, _⟩
  have hψ0 : ψ 0 = 0 := by
    have := hψ_comp 0 ⟨le_rfl, zero_le_one⟩
    rwa [hθ0, hφ0] at this
  have hψ1 : ψ 1 = x := by
    have := hψ_comp 1 ⟨zero_le_one, le_rfl⟩
    rwa [hθ1, hφ1] at this
  have hψ_adm : IsAdmissiblePathTo 1 x ψ := by
    rw [isAdmissiblePathTo_iff]
    exact ⟨ac_of_ac_coords
      (hψ_lip 0).lipschitzOnWith.absolutelyContinuousOnInterval
      (hψ_lip 1).lipschitzOnWith.absolutelyContinuousOnInterval, hψ0, hψ1,
      Filter.Eventually.of_forall fun s ↦
        ⟨(hψ_mono 0).deriv_nonneg, (hψ_mono 1).deriv_nonneg⟩⟩
  refine ⟨ψ, hψ_adm, (hψ_lip 0).lipschitzOnWith, (hψ_lip 1).lipschitzOnWith, hψ_comp, ?_⟩
  have ht1 : (1 : ℝ) ∈ Set.Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  have hcongr : pathActionOn f 0 1 φ = pathActionOn f 0 1 (ψ ∘ θ) :=
    pathActionOn_congr_Ioo zero_le_one fun s hs ↦ (hψ_comp s ⟨hs.1.le, hs.2.le⟩).symm
  rw [hcongr]
  have hθ_map : MapsTo θ (Set.Icc 0 1) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    intro s hs
    rw [← hθ0, ← hθ1]
    exact ⟨hθ_mono ⟨le_rfl, zero_le_one⟩ hs hs.1, hθ_mono hs ⟨zero_le_one, le_rfl⟩ hs.2⟩
  have hac_ψ0 := (hψ_lip 0).lipschitzOnWith.absolutelyContinuousOnInterval (a := 0) (b := 1)
  have hac_ψ1 := (hψ_lip 1).lipschitzOnWith.absolutelyContinuousOnInterval (a := 0) (b := 1)
  have hd0 := hac_ψ0.ae_deriv_comp_of_monotoneOn hθ_ac zero_le_one hθ_mono hθ_map
  have hd1 := hac_ψ1.ae_deriv_comp_of_monotoneOn hθ_ac zero_le_one hθ_mono hθ_map
  set g : ℝ → ℝ := fun u ↦
    f (ψ u) * Real.sqrt (deriv (fun τ ↦ ψ τ 0) u * deriv (fun τ ↦ ψ τ 1) u)
  have hg_int : IntervalIntegrable g volume (θ 0) (θ 1) := by
    rw [hθ0, hθ1]
    exact hψ_adm.intervalIntegrable_action hf ht1 hx le_rfl zero_le_one le_rfl
  have hsub := hθ_ac.integral_deriv_smul_comp_of_monotoneOn zero_le_one hθ_mono hg_int
  rw [hθ0, hθ1] at hsub
  rw [pathActionOn_def, pathActionOn_def, ← hsub]
  refine intervalIntegral.integral_congr_ae ?_
  have hne0 : ∀ᵐ s : ℝ, s ≠ 0 := ae_iff.mpr (by simp)
  have hne1 : ∀ᵐ s : ℝ, s ≠ 1 := ae_iff.mpr (by simp)
  filter_upwards [hd0, hd1, hne0, hne1] with s hs0 hs1 hs_ne0 hs_ne1 hs_mem
  have hs_uIcc : s ∈ uIcc 0 1 := uIoc_subset_uIcc hs_mem
  rw [uIoc_of_le zero_le_one] at hs_mem
  have hs_Ioo : s ∈ Set.Ioo 0 1 := ⟨hs_mem.1, lt_of_le_of_ne hs_mem.2 hs_ne1⟩
  have hθ_deriv_nonneg : 0 ≤ deriv θ s := by
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hs_Ioo.1 hs_Ioo.2)]
    exact hθ_mono.derivWithin_nonneg
  symm
  change f (ψ (θ s)) * Real.sqrt (deriv ((fun τ ↦ ψ τ 0) ∘ θ) s *
    deriv ((fun τ ↦ ψ τ 1) ∘ θ) s) = deriv θ s • g (θ s)
  rw [hs0 hs_uIcc, hs1 hs_uIcc]
  simp only [g, smul_eq_mul]
  have hmul_eq : (deriv θ s * deriv (fun τ ↦ ψ τ 0) (θ s)) *
      (deriv θ s * deriv (fun τ ↦ ψ τ 1) (θ s)) =
      (deriv θ s) ^ 2 * (deriv (fun τ ↦ ψ τ 0) (θ s) * deriv (fun τ ↦ ψ τ 1) (θ s)) := by ring
  rw [hmul_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hθ_deriv_nonneg]
  ring

/-- Every trajectory in $\mathcal{A}(1, x)$ admits an action-preserving $3$-Lipschitz
reparametrisation. -/
theorem exists_lipschitz_admissiblePath_eq_action {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f box01) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ box01)
    {φ : ℝ → EuclideanSpace ℝ (Fin 2)} (hφ : IsAdmissiblePathTo 1 x φ) :
    ∃ ψ : ℝ → EuclideanSpace ℝ (Fin 2),
      IsAdmissiblePathTo 1 x ψ ∧
        LipschitzOnWith 3 (fun u ↦ ψ u 0) unitInterval01 ∧
        LipschitzOnWith 3 (fun u ↦ ψ u 1) unitInterval01 ∧
        pathActionOn f 0 1 ψ = pathActionOn f 0 1 φ := by
  rcases isAdmissiblePathTo_iff.mp hφ with ⟨hac, hφ0, hφ1, _⟩
  have hx_mem := mem_box01_iff.mp hx
  set D : ℝ := 1 + x 0 + x 1
  have hD_pos : 0 < D := by linarith [hx_mem.1.1, hx_mem.2.1]
  have hD_le : D ≤ 3 := by linarith [hx_mem.1.2, hx_mem.2.2]
  let θ : ℝ → ℝ := fun s ↦ D⁻¹ * (s + φ s 0 + φ s 1)
  have hθ_ac : AbsolutelyContinuousOnInterval θ 0 1 := by
    have hid : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ s) 0 1 :=
      ContDiffOn.absolutelyContinuousOnInterval contDiffOn_id
    exact ((hid.add (ac_coord_of_ac hac 0)).add (ac_coord_of_ac hac 1)).const_mul D⁻¹
  have hθ_mono : MonotoneOn θ (Set.Icc 0 1) := by
    intro s₁ hs₁ s₂ hs₂ hs
    have hm0 := hφ.monotoneOn_coord 0 (mem_unitInterval01_iff.mpr hs₁)
      (mem_unitInterval01_iff.mpr hs₂) hs
    have hm1 := hφ.monotoneOn_coord 1 (mem_unitInterval01_iff.mpr hs₁)
      (mem_unitInterval01_iff.mpr hs₂) hs
    dsimp [θ]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hD_pos.le)
  have hθ0 : θ 0 = 0 := by simp [θ, hφ0]
  have hθ1 : θ 1 = 1 := by
    dsimp [θ]
    rw [hφ1]
    exact inv_mul_cancel₀ hD_pos.ne'
  obtain ⟨ψ, hψ_adm, hlip0, hlip1, _, hact⟩ :=
    exists_reparam_admissiblePath hf hx hφ hθ_ac hθ_mono hθ0 hθ1 (L := 3)
      (fun s₁ hs₁ s₂ hs₂ hs ↦ by
        have hm0 := hφ.monotoneOn_coord 0 (mem_unitInterval01_iff.mpr hs₁)
          (mem_unitInterval01_iff.mpr hs₂) hs
        have hm1 := hφ.monotoneOn_coord 1 (mem_unitInterval01_iff.mpr hs₁)
          (mem_unitInterval01_iff.mpr hs₂) hs
        have hdiff_nonneg : 0 ≤ θ s₂ - θ s₁ := sub_nonneg.mpr (hθ_mono hs₁ hs₂ hs)
        have hD_diff : D * (θ s₂ - θ s₁) =
            (s₂ - s₁) + (φ s₂ 0 - φ s₁ 0) + (φ s₂ 1 - φ s₁ 1) := by
          dsimp [θ]
          field_simp [hD_pos.ne']
          ring
        have hle3 : D * (θ s₂ - θ s₁) ≤ (3 : ℝ≥0) * (θ s₂ - θ s₁) :=
          mul_le_mul_of_nonneg_right hD_le hdiff_nonneg
        exact ⟨by linarith, by linarith⟩)
  exact ⟨ψ, hψ_adm, hlip0, hlip1, hact⟩

/-- When $x_1 + x_2 > 0$, every trajectory in $\mathcal{A}(1, x)$ admits an action-preserving
$2$-Lipschitz reparametrisation with constant $L^1$ speed $\psi_1(u) + \psi_2(u) = u(x_1 + x_2)$
on $[0, 1]$. -/
theorem exists_constL1Speed_admissiblePath_eq_action {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f box01) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ box01)
    (hx_pos : 0 < x 0 + x 1) {φ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hφ : IsAdmissiblePathTo 1 x φ) :
    ∃ ψ : ℝ → EuclideanSpace ℝ (Fin 2),
      IsAdmissiblePathTo 1 x ψ ∧
        LipschitzOnWith 2 (fun u ↦ ψ u 0) unitInterval01 ∧
        LipschitzOnWith 2 (fun u ↦ ψ u 1) unitInterval01 ∧
        (∀ u ∈ unitInterval01, ψ u 0 + ψ u 1 = u * (x 0 + x 1)) ∧
        pathActionOn f 0 1 ψ = pathActionOn f 0 1 φ := by
  rcases isAdmissiblePathTo_iff.mp hφ with ⟨hac, hφ0, hφ1, _⟩
  have hx_mem := mem_box01_iff.mp hx
  set S : ℝ := x 0 + x 1
  have hS_le : S ≤ 2 := by linarith [hx_mem.1.2, hx_mem.2.2]
  let θ : ℝ → ℝ := fun s ↦ S⁻¹ * (φ s 0 + φ s 1)
  have hθ_ac : AbsolutelyContinuousOnInterval θ 0 1 :=
    ((ac_coord_of_ac hac 0).add (ac_coord_of_ac hac 1)).const_mul S⁻¹
  have hθ_mono : MonotoneOn θ (Set.Icc 0 1) := by
    intro s₁ hs₁ s₂ hs₂ hs
    have hm0 := hφ.monotoneOn_coord 0 (mem_unitInterval01_iff.mpr hs₁)
      (mem_unitInterval01_iff.mpr hs₂) hs
    have hm1 := hφ.monotoneOn_coord 1 (mem_unitInterval01_iff.mpr hs₁)
      (mem_unitInterval01_iff.mpr hs₂) hs
    dsimp [θ]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hx_pos.le)
  have hθ0 : θ 0 = 0 := by simp [θ, hφ0]
  have hθ1 : θ 1 = 1 := by
    dsimp [θ]
    rw [hφ1]
    exact inv_mul_cancel₀ hx_pos.ne'
  obtain ⟨ψ, hψ_adm, hlip0, hlip1, hψ_comp, hact⟩ :=
    exists_reparam_admissiblePath hf hx hφ hθ_ac hθ_mono hθ0 hθ1 (L := 2)
      (fun s₁ hs₁ s₂ hs₂ hs ↦ by
        have hm0 := hφ.monotoneOn_coord 0 (mem_unitInterval01_iff.mpr hs₁)
          (mem_unitInterval01_iff.mpr hs₂) hs
        have hm1 := hφ.monotoneOn_coord 1 (mem_unitInterval01_iff.mpr hs₁)
          (mem_unitInterval01_iff.mpr hs₂) hs
        have hdiff_nonneg : 0 ≤ θ s₂ - θ s₁ := sub_nonneg.mpr (hθ_mono hs₁ hs₂ hs)
        have hS_diff : S * (θ s₂ - θ s₁) =
            (φ s₂ 0 - φ s₁ 0) + (φ s₂ 1 - φ s₁ 1) := by
          dsimp [θ]
          field_simp [hx_pos.ne']
          ring
        have hle2 : S * (θ s₂ - θ s₁) ≤ (2 : ℝ≥0) * (θ s₂ - θ s₁) :=
          mul_le_mul_of_nonneg_right hS_le hdiff_nonneg
        exact ⟨by linarith, by linarith⟩)
  refine ⟨ψ, hψ_adm, hlip0, hlip1, ?_, hact⟩
  have hθ_cont : ContinuousOn θ (Set.Icc 0 1) := by
    simpa [uIcc_of_le zero_le_one] using hθ_ac.continuousOn
  intro u hu
  rw [mem_unitInterval01_iff] at hu
  have hivt := intermediate_value_Icc zero_le_one hθ_cont
  rw [hθ0, hθ1] at hivt
  obtain ⟨s, hs, rfl⟩ := hivt hu
  rw [hψ_comp s hs]
  dsimp [θ]
  field_simp [hx_pos.ne']

/-! ### Section 2: Dyadic Riemann Sums and Upper Semicontinuity -/

private def dyadicActionSum (f : EuclideanSpace ℝ (Fin 2) → ℝ) (n : ℕ)
    (ψ : ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ j ∈ Finset.range (2 ^ n),
    f (ψ ((j : ℝ) / (2 : ℝ) ^ n)) *
      Real.sqrt ((ψ (((j : ℝ) + 1) / (2 : ℝ) ^ n) 0 - ψ ((j : ℝ) / (2 : ℝ) ^ n) 0) *
        (ψ (((j : ℝ) + 1) / (2 : ℝ) ^ n) 1 - ψ ((j : ℝ) / (2 : ℝ) ^ n) 1))

private lemma pathActionOn_le_dyadicActionSum_add {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f box01) (hf_nonneg : ∀ z ∈ box01, 0 ≤ f z) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ x ∈ box01, ∀ ψ : ℝ → EuclideanSpace ℝ (Fin 2),
      IsAdmissiblePathTo 1 x ψ →
        LipschitzOnWith 3 (fun u ↦ ψ u 0) unitInterval01 →
        LipschitzOnWith 3 (fun u ↦ ψ u 1) unitInterval01 →
        pathActionOn f 0 1 ψ ≤ dyadicActionSum f n ψ + δ := by
  have huc := isCompact_box01.uniformContinuousOn_of_continuous hf
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨r, hr_pos, hr⟩ := huc δ hδ
  obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one (div_pos hr_pos (by norm_num : (0 : ℝ) < 6))
    (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨n₀, fun n hn x hx ψ hψ hlip0 hlip1 ↦ ?_⟩
  have hstep_lt : 6 / (2 : ℝ) ^ n < r := by
    have hle_pow : (2 : ℝ) ^ n₀ ≤ (2 : ℝ) ^ n :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
    have hstep0 : 6 / (2 : ℝ) ^ n₀ < r := by
      have hp0 : (0 : ℝ) < (2 : ℝ) ^ n₀ := by positivity
      have hp : (1 / 2 : ℝ) ^ n₀ = 1 / (2 : ℝ) ^ n₀ := one_div_pow 2 n₀
      rw [hp, lt_div_iff₀ (by norm_num : (0 : ℝ) < 6), one_div, inv_mul_lt_iff₀ hp0] at hn₀
      exact (div_lt_iff₀ hp0).mpr (by linarith)
    exact (div_le_div_of_nonneg_left (by norm_num) (by positivity) hle_pow).trans_lt hstep0
  have ht1 : (1 : ℝ) ∈ Set.Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hsum_int : pathActionOn f 0 1 ψ =
      ∑ j ∈ Finset.range (2 ^ n),
        pathActionOn f ((j : ℝ) / (2 : ℝ) ^ n) (((j : ℝ) + 1) / (2 : ℝ) ^ n) ψ := by
    have hadj : ∀ k : ℕ, k ≤ 2 ^ n →
        pathActionOn f 0 ((k : ℝ) / (2 : ℝ) ^ n) ψ =
          ∑ j ∈ Finset.range k,
            pathActionOn f ((j : ℝ) / (2 : ℝ) ^ n) (((j : ℝ) + 1) / (2 : ℝ) ^ n) ψ := by
      intro k hk
      induction k with
      | zero => simp [pathActionOn_def]
      | succ k ih =>
        rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hk)]
        have hk0 : 0 ≤ (k : ℝ) / (2 : ℝ) ^ n := by positivity
        have hk1 : (k : ℝ) / (2 : ℝ) ^ n ≤ ((k : ℝ) + 1) / (2 : ℝ) ^ n :=
          div_le_div_of_nonneg_right (by linarith) hpow_pos.le
        have hk2 : ((k : ℝ) + 1) / (2 : ℝ) ^ n ≤ 1 := by
          rw [div_le_one hpow_pos]
          exact_mod_cast hk
        symm
        simpa [Nat.cast_add, Nat.cast_one] using
          pathActionOn_add_adjacent hf hψ ht1 hx le_rfl hk0 hk1 hk2
    simpa [div_self hpow_pos.ne'] using hadj (2 ^ n) le_rfl
  have hterm_le : ∀ j ∈ Finset.range (2 ^ n),
      pathActionOn f ((j : ℝ) / (2 : ℝ) ^ n) (((j : ℝ) + 1) / (2 : ℝ) ^ n) ψ ≤
        (f (ψ ((j : ℝ) / (2 : ℝ) ^ n)) + δ) *
          Real.sqrt ((ψ (((j : ℝ) + 1) / (2 : ℝ) ^ n) 0 - ψ ((j : ℝ) / (2 : ℝ) ^ n) 0) *
            (ψ (((j : ℝ) + 1) / (2 : ℝ) ^ n) 1 - ψ ((j : ℝ) / (2 : ℝ) ^ n) 1)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    set a := (j : ℝ) / (2 : ℝ) ^ n
    set b := ((j : ℝ) + 1) / (2 : ℝ) ^ n
    have ha0 : 0 ≤ a := by positivity
    have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith) hpow_pos.le
    have hb1 : b ≤ 1 := by
      rw [div_le_one hpow_pos]
      exact_mod_cast Nat.succ_le_of_lt hj
    have hψa_box : ψ a ∈ box01 := (hψ.mem_box01_of_mem_Icc ht1 hx ⟨ha0, hab.trans hb1⟩).1
    have hM0 : 0 ≤ f (ψ a) + δ := by linarith [hf_nonneg (ψ a) hψa_box]
    refine pathActionOn_le_mul_sqrt hf hψ ht1 hx ha0 hab hb1 hM0 fun s hs ↦ ?_
    have hs_box : ψ s ∈ box01 :=
      (hψ.mem_box01_of_mem_Icc ht1 hx ⟨ha0.trans hs.1, hs.2.trans hb1⟩).1
    have hsa_len : s - a ≤ 1 / (2 : ℝ) ^ n := by
      have : b - a = 1 / (2 : ℝ) ^ n := by
        dsimp [a, b]
        ring
      linarith [hs.2]
    have hs01 : s ∈ unitInterval01 := mem_unitInterval01_iff.mpr ⟨ha0.trans hs.1, hs.2.trans hb1⟩
    have ha01 : a ∈ unitInterval01 := mem_unitInterval01_iff.mpr ⟨ha0, hab.trans hb1⟩
    have hd0 : |ψ s 0 - ψ a 0| ≤ 3 / (2 : ℝ) ^ n := by
      have := lipschitzOnWith_iff_dist_le_mul.mp hlip0 s hs01 a ha01
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)] at this
      norm_num at this
      calc |ψ s 0 - ψ a 0| ≤ 3 * (s - a) := this
        _ ≤ 3 * (1 / (2 : ℝ) ^ n) := by linarith
        _ = 3 / (2 : ℝ) ^ n := by ring
    have hd1 : |ψ s 1 - ψ a 1| ≤ 3 / (2 : ℝ) ^ n := by
      have := lipschitzOnWith_iff_dist_le_mul.mp hlip1 s hs01 a ha01
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)] at this
      norm_num at this
      calc |ψ s 1 - ψ a 1| ≤ 3 * (s - a) := this
        _ ≤ 3 * (1 / (2 : ℝ) ^ n) := by linarith
        _ = 3 / (2 : ℝ) ^ n := by ring
    have hdist : dist (ψ s) (ψ a) < r := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have hsub0 : (ψ s - ψ a) 0 = ψ s 0 - ψ a 0 := rfl
      have hsub1 : (ψ s - ψ a) 1 = ψ s 1 - ψ a 1 := rfl
      have hsq : ‖(ψ s - ψ a) 0‖ ^ 2 + ‖(ψ s - ψ a) 1‖ ^ 2 ≤ (6 / (2 : ℝ) ^ n) ^ 2 := by
        rw [hsub0, hsub1, Real.norm_eq_abs, Real.norm_eq_abs]
        have h3pos : (0 : ℝ) ≤ 3 / (2 : ℝ) ^ n := by positivity
        have h6 : 6 / (2 : ℝ) ^ n = 2 * (3 / (2 : ℝ) ^ n) := by ring
        rw [h6]
        nlinarith [abs_nonneg (ψ s 0 - ψ a 0), abs_nonneg (ψ s 1 - ψ a 1)]
      calc Real.sqrt (‖(ψ s - ψ a) 0‖ ^ 2 + ‖(ψ s - ψ a) 1‖ ^ 2)
          ≤ Real.sqrt ((6 / (2 : ℝ) ^ n) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 6 / (2 : ℝ) ^ n := Real.sqrt_sq (by positivity)
        _ < r := hstep_lt
    have hclose := hr (ψ s) hs_box (ψ a) hψa_box hdist
    rw [Real.dist_eq] at hclose
    linarith [(abs_lt.mp hclose).2]
  have hsum_sqrt :
      ∑ j ∈ Finset.range (2 ^ n),
        Real.sqrt ((ψ (((j : ℝ) + 1) / (2 : ℝ) ^ n) 0 - ψ ((j : ℝ) / (2 : ℝ) ^ n) 0) *
          (ψ (((j : ℝ) + 1) / (2 : ℝ) ^ n) 1 - ψ ((j : ℝ) / (2 : ℝ) ^ n) 1)) ≤ 1 := by
    have hgeom : ∀ j ∈ Finset.range (2 ^ n),
        Real.sqrt ((ψ (((j : ℝ) + 1) / (2 : ℝ) ^ n) 0 - ψ ((j : ℝ) / (2 : ℝ) ^ n) 0) *
          (ψ (((j : ℝ) + 1) / (2 : ℝ) ^ n) 1 - ψ ((j : ℝ) / (2 : ℝ) ^ n) 1)) ≤
        ((ψ (((j : ℝ) + 1) / (2 : ℝ) ^ n) 0 - ψ ((j : ℝ) / (2 : ℝ) ^ n) 0) +
          (ψ (((j : ℝ) + 1) / (2 : ℝ) ^ n) 1 - ψ ((j : ℝ) / (2 : ℝ) ^ n) 1)) / 2 := by
      intro j hj
      rw [Finset.mem_range] at hj
      have ha01 : (j : ℝ) / (2 : ℝ) ^ n ∈ unitInterval01 := by
        rw [mem_unitInterval01_iff]
        exact ⟨by positivity, (div_le_one hpow_pos).mpr (by exact_mod_cast hj.le)⟩
      have hb01 : ((j : ℝ) + 1) / (2 : ℝ) ^ n ∈ unitInterval01 := by
        rw [mem_unitInterval01_iff]
        exact ⟨by positivity, (div_le_one hpow_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt hj)⟩
      have hab : (j : ℝ) / (2 : ℝ) ^ n ≤ ((j : ℝ) + 1) / (2 : ℝ) ^ n :=
        div_le_div_of_nonneg_right (by linarith) hpow_pos.le
      have hd0 : 0 ≤ ψ (((j : ℝ) + 1) / (2 : ℝ) ^ n) 0 - ψ ((j : ℝ) / (2 : ℝ) ^ n) 0 :=
        sub_nonneg.mpr (hψ.monotoneOn_coord 0 ha01 hb01 hab)
      have hd1 : 0 ≤ ψ (((j : ℝ) + 1) / (2 : ℝ) ^ n) 1 - ψ ((j : ℝ) / (2 : ℝ) ^ n) 1 :=
        sub_nonneg.mpr (hψ.monotoneOn_coord 1 ha01 hb01 hab)
      rw [Real.sqrt_mul hd0]
      nlinarith [sq_nonneg (Real.sqrt (ψ (((j : ℝ) + 1) / (2 : ℝ) ^ n) 0 -
        ψ ((j : ℝ) / (2 : ℝ) ^ n) 0) - Real.sqrt (ψ (((j : ℝ) + 1) / (2 : ℝ) ^ n) 1 -
          ψ ((j : ℝ) / (2 : ℝ) ^ n) 1)), Real.sq_sqrt hd0, Real.sq_sqrt hd1]
    have htel : ∀ i : Fin 2,
        ∑ j ∈ Finset.range (2 ^ n),
          (ψ (((j : ℝ) + 1) / (2 : ℝ) ^ n) i - ψ ((j : ℝ) / (2 : ℝ) ^ n) i) =
        ψ 1 i - ψ 0 i := by
      intro i
      have htel_k : ∀ k : ℕ,
          ∑ j ∈ Finset.range k,
            (ψ (((j : ℝ) + 1) / (2 : ℝ) ^ n) i - ψ ((j : ℝ) / (2 : ℝ) ^ n) i) =
          ψ ((k : ℝ) / (2 : ℝ) ^ n) i - ψ 0 i := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, ih]
          simp only [Nat.cast_add, Nat.cast_one]
          ring
      simpa [div_self hpow_pos.ne'] using htel_k (2 ^ n)
    rcases isAdmissiblePathTo_iff.mp hψ with ⟨_, hψ0, hψ1, _⟩
    have hx_mem := mem_box01_iff.mp hx
    calc ∑ j ∈ Finset.range (2 ^ n), _
        ≤ ∑ j ∈ Finset.range (2 ^ n),
            (((ψ (((j : ℝ) + 1) / (2 : ℝ) ^ n) 0 - ψ ((j : ℝ) / (2 : ℝ) ^ n) 0) +
              (ψ (((j : ℝ) + 1) / (2 : ℝ) ^ n) 1 - ψ ((j : ℝ) / (2 : ℝ) ^ n) 1)) / 2) :=
          Finset.sum_le_sum hgeom
      _ = ((ψ 1 0 - ψ 0 0) + (ψ 1 1 - ψ 0 1)) / 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib, htel 0, htel 1]
      _ = (x 0 + x 1) / 2 := by simp [hψ0, hψ1]
      _ ≤ 1 := by linarith [hx_mem.1.2, hx_mem.2.2]
  rw [hsum_int]
  calc ∑ j ∈ Finset.range (2 ^ n),
        pathActionOn f ((j : ℝ) / (2 : ℝ) ^ n) (((j : ℝ) + 1) / (2 : ℝ) ^ n) ψ
      ≤ ∑ j ∈ Finset.range (2 ^ n),
          (f (ψ ((j : ℝ) / (2 : ℝ) ^ n)) + δ) *
            Real.sqrt ((ψ (((j : ℝ) + 1) / (2 : ℝ) ^ n) 0 - ψ ((j : ℝ) / (2 : ℝ) ^ n) 0) *
              (ψ (((j : ℝ) + 1) / (2 : ℝ) ^ n) 1 - ψ ((j : ℝ) / (2 : ℝ) ^ n) 1)) :=
        Finset.sum_le_sum hterm_le
    _ = dyadicActionSum f n ψ + δ * ∑ j ∈ Finset.range (2 ^ n),
          Real.sqrt ((ψ (((j : ℝ) + 1) / (2 : ℝ) ^ n) 0 - ψ ((j : ℝ) / (2 : ℝ) ^ n) 0) *
            (ψ (((j : ℝ) + 1) / (2 : ℝ) ^ n) 1 - ψ ((j : ℝ) / (2 : ℝ) ^ n) 1)) := by
        simp only [dyadicActionSum, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ dyadicActionSum f n ψ + δ * 1 := by gcongr
    _ = dyadicActionSum f n ψ + δ := by ring

private lemma tendsto_dyadic_diff_quot {g : ℝ → ℝ} {s : ℝ}
    (hdiff : DifferentiableAt ℝ g s)
    (h_not_dyadic : ∀ n : ℕ, ∀ k : ℤ, s ≠ (k : ℝ) / (2 : ℝ) ^ n) :
    Tendsto (fun n : ℕ ↦
      (g (((⌊s * (2 : ℝ) ^ n⌋ : ℝ) + 1) / (2 : ℝ) ^ n) -
        g ((⌊s * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n)) * (2 : ℝ) ^ n)
      atTop (𝓝 (deriv g s)) := by
  let a : ℕ → ℝ := fun n ↦ (⌊s * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n
  let b : ℕ → ℝ := fun n ↦ ((⌊s * (2 : ℝ) ^ n⌋ : ℝ) + 1) / (2 : ℝ) ^ n
  have ha_lt : ∀ n, a n < s := by
    intro n
    have hle : a n ≤ s := (div_le_iff₀ (by positivity)).mpr (Int.floor_le _)
    exact lt_of_le_of_ne hle (h_not_dyadic n ⌊s * (2 : ℝ) ^ n⌋).symm
  have hb_gt : ∀ n, s < b n := by
    intro n
    exact (lt_div_iff₀ (by positivity)).mpr (Int.lt_floor_add_one _)
  have hlen : ∀ n, (b n - a n) * (2 : ℝ) ^ n = 1 := by
    intro n
    have hp : (2 : ℝ) ^ n ≠ 0 := by positivity
    dsimp [a, b]
    field_simp [hp]
    ring
  have hinv_tend : Tendsto (fun n : ℕ ↦ 1 / (2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa [one_div_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
      (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have ha_tend : Tendsto a atTop (𝓝 s) := by
    refine squeeze_zero_norm' (a := fun n ↦ 1 / (2 : ℝ) ^ n)
      (Filter.Eventually.of_forall fun n ↦ ?_) hinv_tend |>
        tendsto_sub_nhds_zero_iff.mp
    have hba : b n - a n = 1 / (2 : ℝ) ^ n := by
      dsimp [a, b]
      ring
    rw [Real.norm_eq_abs, abs_of_neg (sub_neg.mpr (ha_lt n))]
    linarith [hb_gt n]
  have hb_tend : Tendsto b atTop (𝓝 s) := by
    refine squeeze_zero_norm' (a := fun n ↦ 1 / (2 : ℝ) ^ n)
      (Filter.Eventually.of_forall fun n ↦ ?_) hinv_tend |>
        tendsto_sub_nhds_zero_iff.mp
    have hba : b n - a n = 1 / (2 : ℝ) ^ n := by
      dsimp [a, b]
      ring
    rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr (hb_gt n))]
    linarith [ha_lt n]
  have hsl_slope := hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt
  have ha_nhds : Tendsto a atTop (𝓝[{s}ᶜ] s) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha_tend, Filter.Eventually.of_forall fun n ↦ (ha_lt n).ne⟩
  have hb_nhds : Tendsto b atTop (𝓝[{s}ᶜ] s) :=
    tendsto_nhdsWithin_iff.mpr ⟨hb_tend, Filter.Eventually.of_forall fun n ↦ (hb_gt n).ne'⟩
  have hsl_a : Tendsto (fun n ↦ slope g s (a n)) atTop (𝓝 (deriv g s)) :=
    hsl_slope.comp ha_nhds
  have hsl_b : Tendsto (fun n ↦ slope g s (b n)) atTop (𝓝 (deriv g s)) :=
    hsl_slope.comp hb_nhds
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm (fun n ↦ ?_)
    (((tendsto_sub_nhds_zero_iff.mpr hsl_b).norm).add
      ((tendsto_sub_nhds_zero_iff.mpr hsl_a).norm) |>.trans (by simp))
  set w₁ := (b n - s) * (2 : ℝ) ^ n
  set w₂ := (s - a n) * (2 : ℝ) ^ n
  have hw₁_pos : 0 ≤ w₁ := mul_nonneg (sub_nonneg.mpr (hb_gt n).le) (by positivity)
  have hw₂_pos : 0 ≤ w₂ := mul_nonneg (sub_nonneg.mpr (ha_lt n).le) (by positivity)
  have hw_sum : w₁ + w₂ = 1 := by
    dsimp [w₁, w₂]
    calc (b n - s) * (2 : ℝ) ^ n + (s - a n) * (2 : ℝ) ^ n
        = (b n - a n) * (2 : ℝ) ^ n := by ring
      _ = 1 := hlen n
  have hsl_b_eq : (b n - s) * slope g s (b n) = g (b n) - g s := by
    rw [slope_def_field]
    exact mul_div_cancel₀ _ (sub_ne_zero.mpr (hb_gt n).ne')
  have hsl_a_eq : (s - a n) * slope g s (a n) = g s - g (a n) := by
    rw [slope_def_field]
    have hne : a n - s ≠ 0 := sub_ne_zero.mpr (ha_lt n).ne
    field_simp [hne]
    ring
  have hident : (g (b n) - g (a n)) * (2 : ℝ) ^ n - deriv g s =
      w₁ * (slope g s (b n) - deriv g s) + w₂ * (slope g s (a n) - deriv g s) := by
    calc (g (b n) - g (a n)) * (2 : ℝ) ^ n - deriv g s
        = ((g (b n) - g s) + (g s - g (a n))) * (2 : ℝ) ^ n - (w₁ + w₂) * deriv g s := by
          rw [hw_sum]; ring
      _ = ((b n - s) * slope g s (b n) + (s - a n) * slope g s (a n)) * (2 : ℝ) ^ n -
            (w₁ + w₂) * deriv g s := by rw [hsl_b_eq, hsl_a_eq]
      _ = w₁ * (slope g s (b n) - deriv g s) + w₂ * (slope g s (a n) - deriv g s) := by
          dsimp [w₁, w₂]; ring
  change ‖(g (b n) - g (a n)) * (2 : ℝ) ^ n - deriv g s‖ ≤ _
  rw [hident]
  calc ‖w₁ * (slope g s (b n) - deriv g s) + w₂ * (slope g s (a n) - deriv g s)‖
      ≤ ‖w₁ * (slope g s (b n) - deriv g s)‖ + ‖w₂ * (slope g s (a n) - deriv g s)‖ :=
        norm_add_le _ _
    _ = w₁ * ‖slope g s (b n) - deriv g s‖ + w₂ * ‖slope g s (a n) - deriv g s‖ := by
        rw [norm_mul w₁, norm_mul w₂, Real.norm_of_nonneg hw₁_pos, Real.norm_of_nonneg hw₂_pos]
    _ ≤ 1 * ‖slope g s (b n) - deriv g s‖ + 1 * ‖slope g s (a n) - deriv g s‖ := by
        gcongr <;> linarith
    _ = ‖slope g s (b n) - deriv g s‖ + ‖slope g s (a n) - deriv g s‖ := by ring

private lemma tendsto_dyadicActionSum {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f box01) (hf_nonneg : ∀ z ∈ box01, 0 ≤ f z)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ box01)
    {ψ : ℝ → EuclideanSpace ℝ (Fin 2)} (hψ : IsAdmissiblePathTo 1 x ψ)
    (hlip0 : LipschitzOnWith 3 (fun u ↦ ψ u 0) unitInterval01)
    (hlip1 : LipschitzOnWith 3 (fun u ↦ ψ u 1) unitInterval01) :
    Tendsto (fun n ↦ dyadicActionSum f n ψ) atTop (𝓝 (pathActionOn f 0 1 ψ)) := by
  obtain ⟨M, hM⟩ := isCompact_box01.exists_bound_of_continuousOn hf
  have hM_nonneg : 0 ≤ M := (norm_nonneg (f x)).trans (hM x hx)
  have ht1 : (1 : ℝ) ∈ Set.Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  let c : ℕ → ℕ → ℝ := fun n j ↦
    (2 : ℝ) ^ n * f (ψ ((j : ℝ) / (2 : ℝ) ^ n)) *
      Real.sqrt ((ψ (((j : ℝ) + 1) / (2 : ℝ) ^ n) 0 - ψ ((j : ℝ) / (2 : ℝ) ^ n) 0) *
        (ψ (((j : ℝ) + 1) / (2 : ℝ) ^ n) 1 - ψ ((j : ℝ) / (2 : ℝ) ^ n) 1))
  let ind : ℕ → ℕ → ℝ → ℝ := fun n j ↦
    Set.indicator (Set.Ioc ((j : ℝ) / (2 : ℝ) ^ n) (((j : ℝ) + 1) / (2 : ℝ) ^ n))
      (fun _ ↦ c n j)
  let F : ℕ → ℝ → ℝ := fun n s ↦ ∑ j ∈ Finset.range (2 ^ n), ind n j s
  let μ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hind_int : ∀ n j, Integrable (ind n j) μ := fun n j ↦
    (integrable_const (c n j)).indicator measurableSet_Ioc
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) μ := by
    intro n
    have hk : ∀ k : ℕ, AEStronglyMeasurable (fun s ↦ ∑ j ∈ Finset.range k, ind n j s) μ := by
      intro k
      induction k with
      | zero => simpa using aestronglyMeasurable_const
      | succ k ih =>
        refine (ih.add (hind_int n k).aestronglyMeasurable).congr ?_
        exact Filter.Eventually.of_forall fun s ↦ (Finset.sum_range_succ _ _).symm
    exact hk (2 ^ n)
  have hF_int : ∀ n, ∫ s, F n s ∂μ = dyadicActionSum f n ψ := by
    intro n
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hsum_k : ∀ k : ℕ,
        ∫ s, (∑ j ∈ Finset.range k, ind n j s) ∂μ =
          ∑ j ∈ Finset.range k, ∫ s, ind n j s ∂μ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hsum_int : Integrable (fun s ↦ ∑ j ∈ Finset.range k, ind n j s) μ := by
          clear ih
          induction k with
          | zero => simp
          | succ m ihm =>
            refine (ihm.add (hind_int n m)).congr ?_
            exact Filter.Eventually.of_forall fun s ↦ (Finset.sum_range_succ _ _).symm
        simp_rw [Finset.sum_range_succ]
        rw [integral_add hsum_int (hind_int n k), ih]
    rw [hsum_k (2 ^ n)]
    simp only [dyadicActionSum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    set a := (j : ℝ) / (2 : ℝ) ^ n
    set b := ((j : ℝ) + 1) / (2 : ℝ) ^ n
    have ha0 : 0 ≤ a := by positivity
    have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith) hpow_pos.le
    have hb1 : b ≤ 1 := (div_le_one hpow_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt hj)
    have hsub : Set.Ioc a b ⊆ Set.Ioc 0 1 := fun s hs ↦ ⟨ha0.trans_lt hs.1, hs.2.trans hb1⟩
    dsimp [ind]
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_self_of_subset_left hsub, integral_const, Measure.real,
      Measure.restrict_apply_univ, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
    have hba : b - a = 1 / (2 : ℝ) ^ n := by
      dsimp [a, b]
      ring
    rw [hba]
    dsimp [c, a, b]
    field_simp [hpow_pos.ne']
  have hF_bound : ∀ n, ∀ᵐ s ∂μ, ‖F n s‖ ≤ 3 * M := by
    intro n
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    refine Filter.Eventually.of_forall fun s ↦ ?_
    by_cases hex : ∃ j ∈ Finset.range (2 ^ n),
        s ∈ Set.Ioc ((j : ℝ) / (2 : ℝ) ^ n) (((j : ℝ) + 1) / (2 : ℝ) ^ n)
    · obtain ⟨j₀, hj₀_mem, hs_j₀⟩ := hex
      have hsum_eq : F n s = c n j₀ := by
        dsimp [F, ind]
        rw [Finset.sum_eq_single j₀]
        · exact Set.indicator_of_mem hs_j₀ _
        · intro j _ hne
          refine Set.indicator_of_notMem (fun hs_j ↦ hne ?_) _
          rcases lt_trichotomy j j₀ with hlt | rfl | hgt
          · have hle : ((j : ℝ) + 1) / (2 : ℝ) ^ n ≤ (j₀ : ℝ) / (2 : ℝ) ^ n :=
              div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hpow_pos.le
            linarith [hs_j.2, hs_j₀.1]
          · exact absurd rfl hne
          · have hle : ((j₀ : ℝ) + 1) / (2 : ℝ) ^ n ≤ (j : ℝ) / (2 : ℝ) ^ n :=
              div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) hpow_pos.le
            linarith [hs_j₀.2, hs_j.1]
        · intro hnot
          exact absurd hj₀_mem hnot
      rw [hsum_eq]
      rw [Finset.mem_range] at hj₀_mem
      set a := (j₀ : ℝ) / (2 : ℝ) ^ n
      set b := ((j₀ : ℝ) + 1) / (2 : ℝ) ^ n
      have ha0 : 0 ≤ a := by positivity
      have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith) hpow_pos.le
      have hb1 : b ≤ 1 := (div_le_one hpow_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt hj₀_mem)
      have ha01 : a ∈ unitInterval01 := mem_unitInterval01_iff.mpr ⟨ha0, hab.trans hb1⟩
      have hb01 : b ∈ unitInterval01 := mem_unitInterval01_iff.mpr ⟨ha0.trans hab, hb1⟩
      have ha_box : ψ a ∈ box01 := (hψ.mem_box01_of_mem_Icc ht1 hx ⟨ha0, hab.trans hb1⟩).1
      have hc_nonneg : 0 ≤ c n j₀ :=
        mul_nonneg (mul_nonneg hpow_pos.le (hf_nonneg (ψ a) ha_box)) (Real.sqrt_nonneg _)
      rw [Real.norm_of_nonneg hc_nonneg]
      have hd0 : ψ b 0 - ψ a 0 ≤ 3 / (2 : ℝ) ^ n := by
        have := lipschitzOnWith_iff_dist_le_mul.mp hlip0 b hb01 a ha01
        rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hab)] at this
        norm_num at this
        have hba : b - a = 1 / (2 : ℝ) ^ n := by dsimp [a, b]; ring
        rw [hba, mul_one_div] at this
        linarith [le_abs_self (ψ b 0 - ψ a 0)]
      have hd1 : ψ b 1 - ψ a 1 ≤ 3 / (2 : ℝ) ^ n := by
        have := lipschitzOnWith_iff_dist_le_mul.mp hlip1 b hb01 a ha01
        rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hab)] at this
        norm_num at this
        have hba : b - a = 1 / (2 : ℝ) ^ n := by dsimp [a, b]; ring
        rw [hba, mul_one_div] at this
        linarith [le_abs_self (ψ b 1 - ψ a 1)]
      have hd0_pos : 0 ≤ ψ b 0 - ψ a 0 := sub_nonneg.mpr (hψ.monotoneOn_coord 0 ha01 hb01 hab)
      have hd1_pos : 0 ≤ ψ b 1 - ψ a 1 := sub_nonneg.mpr (hψ.monotoneOn_coord 1 ha01 hb01 hab)
      have hsq_le : Real.sqrt ((ψ b 0 - ψ a 0) * (ψ b 1 - ψ a 1)) ≤ 3 / (2 : ℝ) ^ n := by
        calc Real.sqrt ((ψ b 0 - ψ a 0) * (ψ b 1 - ψ a 1))
            ≤ Real.sqrt ((3 / (2 : ℝ) ^ n) ^ 2) := by
              refine Real.sqrt_le_sqrt ?_
              rw [sq]
              exact mul_le_mul hd0 hd1 hd1_pos (by positivity)
          _ = 3 / (2 : ℝ) ^ n := Real.sqrt_sq (by positivity)
      have hfa : f (ψ a) ≤ M :=
        (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM _ ha_box)
      calc c n j₀
          ≤ (2 : ℝ) ^ n * M * (3 / (2 : ℝ) ^ n) := by
            dsimp [c]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hfa hpow_pos.le) hsq_le
              (Real.sqrt_nonneg _) (mul_nonneg hpow_pos.le hM_nonneg)
        _ = 3 * M := by field_simp [hpow_pos.ne']
    · push Not at hex
      have hzero : F n s = 0 :=
        Finset.sum_eq_zero fun j hj ↦ Set.indicator_of_notMem (hex j hj) _
      rw [hzero, norm_zero]
      positivity
  have hdyadic_null : ∀ᵐ s ∂μ, ∀ n : ℕ, ∀ k : ℤ, s ≠ (k : ℝ) / (2 : ℝ) ^ n := by
    let D : Set ℝ := ⋃ (p : ℕ × ℤ), {((p.2 : ℝ) / (2 : ℝ) ^ p.1)}
    have hD_cnt : D.Countable := Set.countable_iUnion fun _ ↦ Set.countable_singleton _
    have hD_zero : μ D = 0 := hD_cnt.measure_zero μ
    filter_upwards [compl_mem_ae_iff.mpr hD_zero] with s hs n k hcontra
    exact hs (Set.mem_iUnion.mpr ⟨(n, k), hcontra⟩)
  rcases isAdmissiblePathTo_iff.mp hψ with ⟨hac, _, _, _⟩
  have hdiff0 : ∀ᵐ s ∂μ, s ∈ uIcc 0 1 → DifferentiableAt ℝ (fun τ ↦ ψ τ 0) s :=
    ae_mono Measure.restrict_le_self (ac_coord_of_ac hac 0).ae_differentiableAt
  have hdiff1 : ∀ᵐ s ∂μ, s ∈ uIcc 0 1 → DifferentiableAt ℝ (fun τ ↦ ψ τ 1) s :=
    ae_mono Measure.restrict_le_self (ac_coord_of_ac hac 1).ae_differentiableAt
  have hlim : ∀ᵐ s ∂μ, Tendsto (fun n ↦ F n s) atTop
      (𝓝 (f (ψ s) * Real.sqrt (deriv (fun τ ↦ ψ τ 0) s * deriv (fun τ ↦ ψ τ 1) s))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hdyadic_null, hdiff0, hdiff1] with
      s hs_Ioc hnd hd0 hd1
    have hs_uIcc : s ∈ uIcc 0 1 := by
      rw [uIcc_of_le zero_le_one]
      exact ⟨hs_Ioc.1.le, hs_Ioc.2⟩
    have hs_lt1 : s < 1 := lt_of_le_of_ne hs_Ioc.2 (by simpa using hnd 0 1)
    have hF_eq : ∀ n, F n s =
        f (ψ ((⌊s * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n)) *
          Real.sqrt (((ψ (((⌊s * (2 : ℝ) ^ n⌋ : ℝ) + 1) / (2 : ℝ) ^ n) 0 -
              ψ ((⌊s * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n) 0) * (2 : ℝ) ^ n) *
            ((ψ (((⌊s * (2 : ℝ) ^ n⌋ : ℝ) + 1) / (2 : ℝ) ^ n) 1 -
              ψ ((⌊s * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n) 1) * (2 : ℝ) ^ n)) := by
      intro n
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hfl_nonneg : 0 ≤ ⌊s * (2 : ℝ) ^ n⌋ :=
        Int.floor_nonneg.mpr (mul_nonneg hs_Ioc.1.le hpow_pos.le)
      have hfl_lt : ⌊s * (2 : ℝ) ^ n⌋ < (2 : ℤ) ^ n := by
        rw [Int.floor_lt]
        push_cast
        nlinarith
      let j₀ : ℕ := ⌊s * (2 : ℝ) ^ n⌋.toNat
      have hj₀_cast : (j₀ : ℤ) = ⌊s * (2 : ℝ) ^ n⌋ := Int.toNat_of_nonneg hfl_nonneg
      have hj₀_rcast : (j₀ : ℝ) = (⌊s * (2 : ℝ) ^ n⌋ : ℝ) := by exact_mod_cast hj₀_cast
      have hj₀_mem : j₀ ∈ Finset.range (2 ^ n) := by
        rw [Finset.mem_range]
        exact_mod_cast (hj₀_cast.symm ▸ hfl_lt)
      have hs_in : s ∈ Set.Ioc ((j₀ : ℝ) / (2 : ℝ) ^ n) (((j₀ : ℝ) + 1) / (2 : ℝ) ^ n) := by
        rw [hj₀_rcast]
        refine ⟨lt_of_le_of_ne ((div_le_iff₀ hpow_pos).mpr (Int.floor_le _))
          (hnd n ⌊s * (2 : ℝ) ^ n⌋).symm, ?_⟩
        exact ((lt_div_iff₀ hpow_pos).mpr (Int.lt_floor_add_one _)).le
      have hsum_eq : F n s = c n j₀ := by
        dsimp [F, ind]
        rw [Finset.sum_eq_single j₀]
        · exact Set.indicator_of_mem hs_in _
        · intro j _ hne
          refine Set.indicator_of_notMem (fun hs_j ↦ hne ?_) _
          rcases lt_trichotomy j j₀ with hlt | rfl | hgt
          · have hle : ((j : ℝ) + 1) / (2 : ℝ) ^ n ≤ (j₀ : ℝ) / (2 : ℝ) ^ n :=
              div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hpow_pos.le
            linarith [hs_j.2, hs_in.1]
          · exact absurd rfl hne
          · have hle : ((j₀ : ℝ) + 1) / (2 : ℝ) ^ n ≤ (j : ℝ) / (2 : ℝ) ^ n :=
              div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) hpow_pos.le
            linarith [hs_in.2, hs_j.1]
        · intro hnot
          exact absurd hj₀_mem hnot
      rw [hsum_eq]
      dsimp [c]
      rw [hj₀_rcast]
      set X := ψ (((⌊s * (2 : ℝ) ^ n⌋ : ℝ) + 1) / (2 : ℝ) ^ n) 0 -
        ψ ((⌊s * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n) 0
      set Y := ψ (((⌊s * (2 : ℝ) ^ n⌋ : ℝ) + 1) / (2 : ℝ) ^ n) 1 -
        ψ ((⌊s * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n) 1
      have hmul_pow : (2 : ℝ) ^ n * Real.sqrt (X * Y) =
          Real.sqrt ((X * (2 : ℝ) ^ n) * (Y * (2 : ℝ) ^ n)) := by
        calc (2 : ℝ) ^ n * Real.sqrt (X * Y)
            = Real.sqrt (((2 : ℝ) ^ n) ^ 2) * Real.sqrt (X * Y) := by
              rw [Real.sqrt_sq hpow_pos.le]
          _ = Real.sqrt (((2 : ℝ) ^ n) ^ 2 * (X * Y)) :=
              (Real.sqrt_mul (sq_nonneg _) (X * Y)).symm
          _ = Real.sqrt ((X * (2 : ℝ) ^ n) * (Y * (2 : ℝ) ^ n)) := by
              congr 1
              ring
      calc (2 : ℝ) ^ n * f (ψ ((⌊s * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n)) * Real.sqrt (X * Y)
          = f (ψ ((⌊s * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n)) *
              ((2 : ℝ) ^ n * Real.sqrt (X * Y)) := by ring
        _ = _ := by rw [hmul_pow]
    simp_rw [hF_eq]
    have ha_tend : Tendsto (fun n : ℕ ↦ (⌊s * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 s) := by
      have hinv : Tendsto (fun n : ℕ ↦ 1 / (2 : ℝ) ^ n) atTop (𝓝 0) := by
        simpa [one_div_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
          (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      refine tendsto_sub_nhds_zero_iff.mp <|
        squeeze_zero_norm (fun n ↦ ?_) hinv
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hle : (⌊s * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n ≤ s :=
        (div_le_iff₀ hpow_pos).mpr (Int.floor_le _)
      have hlt : s < ((⌊s * (2 : ℝ) ^ n⌋ : ℝ) + 1) / (2 : ℝ) ^ n :=
        (lt_div_iff₀ hpow_pos).mpr (Int.lt_floor_add_one _)
      rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hle)]
      have hlen : ((⌊s * (2 : ℝ) ^ n⌋ : ℝ) + 1) / (2 : ℝ) ^ n -
          (⌊s * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n = 1 / (2 : ℝ) ^ n := by ring
      linarith
    have ha_Icc : ∀ n : ℕ, (⌊s * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n ∈ Set.Icc (0 : ℝ) 1 := by
      intro n
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hfl0 : 0 ≤ ⌊s * (2 : ℝ) ^ n⌋ :=
        Int.floor_nonneg.mpr (mul_nonneg hs_Ioc.1.le hpow_pos.le)
      have hfl0' : (0 : ℝ) ≤ (⌊s * (2 : ℝ) ^ n⌋ : ℝ) := by exact_mod_cast hfl0
      exact ⟨div_nonneg hfl0' hpow_pos.le,
        ((div_le_iff₀ hpow_pos).mpr (Int.floor_le _)).trans hs_lt1.le⟩
    have hψ_cont : ContinuousOn ψ (Set.Icc 0 1) := by
      simpa [uIcc_of_le zero_le_one] using hac.continuousOn
    have hfψ_cont : ContinuousOn (fun u ↦ f (ψ u)) (Set.Icc 0 1) :=
      hf.comp hψ_cont fun u hu ↦ (hψ.mem_box01_of_mem_Icc ht1 hx hu).1
    have hf_tend : Tendsto (fun n : ℕ ↦ f (ψ ((⌊s * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n)))
        atTop (𝓝 (f (ψ s))) :=
      (hfψ_cont s ⟨hs_Ioc.1.le, hs_Ioc.2⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨ha_tend, Filter.Eventually.of_forall ha_Icc⟩)
    have hq0 := tendsto_dyadic_diff_quot (hd0 hs_uIcc) hnd
    have hq1 := tendsto_dyadic_diff_quot (hd1 hs_uIcc) hnd
    have hsq_tend : Tendsto (fun n : ℕ ↦
        Real.sqrt (((ψ (((⌊s * (2 : ℝ) ^ n⌋ : ℝ) + 1) / (2 : ℝ) ^ n) 0 -
            ψ ((⌊s * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n) 0) * (2 : ℝ) ^ n) *
          ((ψ (((⌊s * (2 : ℝ) ^ n⌋ : ℝ) + 1) / (2 : ℝ) ^ n) 1 -
            ψ ((⌊s * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n) 1) * (2 : ℝ) ^ n)))
        atTop (𝓝 (Real.sqrt (deriv (fun τ ↦ ψ τ 0) s * deriv (fun τ ↦ ψ τ 1) s))) := by
      have hcomp := (Real.continuous_sqrt.tendsto _).comp (hq0.mul hq1)
      simpa [Function.comp_def] using hcomp
    exact hf_tend.mul hsq_tend
  have hdom_int : Integrable (fun _ : ℝ ↦ 3 * M) μ := integrable_const (3 * M)
  have hdct := tendsto_integral_of_dominated_convergence (fun _ ↦ 3 * M)
    hF_meas hdom_int hF_bound hlim
  simp_rw [hF_int] at hdct
  simpa [pathActionOn_def, intervalIntegral.integral_of_le zero_le_one, μ] using hdct

/-! ### Section 3: Existence of Optimal Trajectories via Arzelà–Ascoli -/

/-- Attainment of the supremum in `valueFunction`: for every $x \in [0, 1]^2$, there exists a
$3$-Lipschitz admissible trajectory $\varphi \in \mathcal{A}(1, x)$ with
$J(\varphi) = u(x)$. -/
theorem exists_maximizer_valueFunction {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f box01) (hf_nonneg : ∀ z ∈ box01, 0 ≤ f z)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ box01) :
    ∃ φ : ℝ → EuclideanSpace ℝ (Fin 2),
      IsAdmissiblePathTo 1 x φ ∧
        LipschitzOnWith 3 (fun s ↦ φ s 0) unitInterval01 ∧
        LipschitzOnWith 3 (fun s ↦ φ s 1) unitInterval01 ∧
        pathActionOn f 0 1 φ = valueFunction f x := by
  have ht1 : (1 : ℝ) ∈ Set.Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  have hne : (pathActionOn f 0 1 '' {φ | IsAdmissiblePathTo 1 x φ}).Nonempty :=
    (admissiblePathTo_nonempty ht1 hx).image _
  have hbdd : BddAbove (pathActionOn f 0 1 '' {φ | IsAdmissiblePathTo 1 x φ}) :=
    bddAbove_pathActionOn_admissiblePathTo hf ht1 hx
  have hmax_seq : ∀ k : ℕ, ∃ ψ : ℝ → EuclideanSpace ℝ (Fin 2),
      IsAdmissiblePathTo 1 x ψ ∧
        LipschitzOnWith 3 (fun s ↦ ψ s 0) unitInterval01 ∧
        LipschitzOnWith 3 (fun s ↦ ψ s 1) unitInterval01 ∧
        valueFunction f x - 1 / ((k : ℝ) + 1) < pathActionOn f 0 1 ψ := by
    intro k
    have hlt : valueFunction f x - 1 / ((k : ℝ) + 1) < valueFunction f x := by
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := one_div_pos.mpr (Nat.cast_add_one_pos k)
      linarith
    rw [valueFunction_def, timeValueFunction_def] at hlt
    obtain ⟨_, ⟨φ, hφ, rfl⟩, hact_gt⟩ := exists_lt_of_lt_csSup hne hlt
    obtain ⟨ψ, hψ, hlip0, hlip1, hact_eq⟩ := exists_lipschitz_admissiblePath_eq_action hf hx hφ
    refine ⟨ψ, hψ, hlip0, hlip1, ?_⟩
    rw [valueFunction_def, timeValueFunction_def]
    rwa [hact_eq]
  choose ψs hψs_adm hψs_lip0 hψs_lip1 hψs_gt using hmax_seq
  let toBCF : ∀ k : ℕ, Set.Icc (0 : ℝ) 1 →ᵇ EuclideanSpace ℝ (Fin 2) := fun k ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun u : Set.Icc (0 : ℝ) 1 ↦ ψs k u.1, by
        have hc : ContinuousOn (ψs k) (Set.Icc 0 1) := by
          simpa [uIcc_of_le zero_le_one] using
            (isAdmissiblePathTo_iff.mp (hψs_adm k)).1.continuousOn
        exact hc.comp_continuous continuous_subtype_val fun u ↦ u.2⟩
  let Aset : Set (Set.Icc (0 : ℝ) 1 →ᵇ EuclideanSpace ℝ (Fin 2)) := Set.range toBCF
  have hin_box : ∀ g : Set.Icc (0 : ℝ) 1 →ᵇ EuclideanSpace ℝ (Fin 2),
      ∀ u : Set.Icc (0 : ℝ) 1, g ∈ Aset → g u ∈ box01 := by
    rintro _ u ⟨k, rfl⟩
    exact ((hψs_adm k).mem_box01_of_mem_Icc ht1 hx u.2).1
  have hequi : Equicontinuous ((↑) : Aset → Set.Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 2)) := by
    intro u₀
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨ε / 6, div_pos hε (by norm_num), fun u hu ⟨_, ⟨k, rfl⟩⟩ ↦ ?_⟩
    have hu₀01 : u₀.1 ∈ unitInterval01 := mem_unitInterval01_iff.mpr u₀.2
    have hu01 : u.1 ∈ unitInterval01 := mem_unitInterval01_iff.mpr u.2
    have hd0 : |ψs k u₀.1 0 - ψs k u.1 0| ≤ 3 * dist u u₀ := by
      have := lipschitzOnWith_iff_dist_le_mul.mp (hψs_lip0 k) u₀.1 hu₀01 u.1 hu01
      simpa [Real.dist_eq, Subtype.dist_eq, dist_comm] using this
    have hd1 : |ψs k u₀.1 1 - ψs k u.1 1| ≤ 3 * dist u u₀ := by
      have := lipschitzOnWith_iff_dist_le_mul.mp (hψs_lip1 k) u₀.1 hu₀01 u.1 hu01
      simpa [Real.dist_eq, Subtype.dist_eq, dist_comm] using this
    change dist (ψs k u₀.1) (ψs k u.1) < ε
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hsub0 : (ψs k u₀.1 - ψs k u.1) 0 = ψs k u₀.1 0 - ψs k u.1 0 := rfl
    have hsub1 : (ψs k u₀.1 - ψs k u.1) 1 = ψs k u₀.1 1 - ψs k u.1 1 := rfl
    have hsq : ‖(ψs k u₀.1 - ψs k u.1) 0‖ ^ 2 + ‖(ψs k u₀.1 - ψs k u.1) 1‖ ^ 2 ≤
        (6 * dist u u₀) ^ 2 := by
      rw [hsub0, hsub1, Real.norm_eq_abs, Real.norm_eq_abs]
      nlinarith [abs_nonneg (ψs k u₀.1 0 - ψs k u.1 0), abs_nonneg (ψs k u₀.1 1 - ψs k u.1 1)]
    calc Real.sqrt (‖(ψs k u₀.1 - ψs k u.1) 0‖ ^ 2 + ‖(ψs k u₀.1 - ψs k u.1) 1‖ ^ 2)
        ≤ Real.sqrt ((6 * dist u u₀) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 6 * dist u u₀ := Real.sqrt_sq (by positivity)
      _ < 6 * (ε / 6) := by gcongr
      _ = ε := by ring
  have hcpt := BoundedContinuousFunction.arzela_ascoli box01 isCompact_box01 Aset hin_box hequi
  obtain ⟨gLim, _, subseq, hsub_mono, hsub_tend⟩ :=
    hcpt.tendsto_subseq fun k ↦ subset_closure (Set.mem_range_self k)
  let φStar : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ gLim ⟨clamp01 s, clamp01_mem s⟩
  have hpt_tend : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun m ↦ ψs (subseq m) s) atTop (𝓝 (φStar s)) := by
    intro s hs
    have hev := (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hsub_tend).tendsto_at
      ⟨s, hs⟩
    simpa [toBCF, φStar, clamp01_of_mem hs] using hev
  have hφ_lip : ∀ i : Fin 2, LipschitzWith 3 (fun s ↦ φStar s i) := by
    intro i
    rw [lipschitzWith_iff_dist_le_mul]
    intro s₁ s₂
    have hpt1 := ((cont_coord i).tendsto _).comp
      (hpt_tend (clamp01 s₁) (clamp01_mem s₁))
    have hpt2 := ((cont_coord i).tendsto _).comp
      (hpt_tend (clamp01 s₂) (clamp01_mem s₂))
    have hdist_tend : Tendsto
        (fun m ↦ dist (ψs (subseq m) (clamp01 s₁) i) (ψs (subseq m) (clamp01 s₂) i))
        atTop (𝓝 (dist (φStar s₁ i) (φStar s₂ i))) := by
      have hc : Continuous (fun p : ℝ × ℝ ↦ dist p.1 p.2) := continuous_dist
      simpa [Function.comp_def, φStar, clamp01_of_mem (clamp01_mem _)] using
        (hc.tendsto _).comp (hpt1.prodMk_nhds hpt2)
    refine le_of_tendsto hdist_tend (Filter.Eventually.of_forall fun m ↦ ?_)
    have hlip_m := lipschitzOnWith_iff_dist_le_mul.mp
      (if hi : i = 0 then hi ▸ hψs_lip0 (subseq m) else by
        fin_cases i
        · exact absurd rfl hi
        · exact hψs_lip1 (subseq m))
      (clamp01 s₁) (mem_unitInterval01_iff.mpr (clamp01_mem s₁))
      (clamp01 s₂) (mem_unitInterval01_iff.mpr (clamp01_mem s₂))
    have hcl_dist : dist (clamp01 s₁) (clamp01 s₂) ≤ dist s₁ s₂ := by
      rcases le_total s₁ s₂ with hle | hle
      · rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (clamp01_mono hle)),
          dist_comm s₁ s₂, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)]
        exact clamp01_sub_le hle
      · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (clamp01_mono hle)),
          Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)]
        exact clamp01_sub_le hle
    exact hlip_m.trans (by gcongr)
  have hφ_mono : ∀ i : Fin 2, MonotoneOn (fun s ↦ φStar s i) unitInterval01 := by
    intro i s₁ hs₁ s₂ hs₂ hs
    rw [mem_unitInterval01_iff] at hs₁ hs₂
    have hpt1 := ((cont_coord i).tendsto _).comp (hpt_tend s₁ hs₁)
    have hpt2 := ((cont_coord i).tendsto _).comp (hpt_tend s₂ hs₂)
    exact le_of_tendsto_of_tendsto hpt1 hpt2 (Filter.Eventually.of_forall fun m ↦
      (hψs_adm (subseq m)).monotoneOn_coord i
        (mem_unitInterval01_iff.mpr hs₁) (mem_unitInterval01_iff.mpr hs₂) hs)
  have hφ0 : φStar 0 = 0 :=
    tendsto_nhds_unique (hpt_tend 0 ⟨le_rfl, zero_le_one⟩)
      (by simp_rw [(isAdmissiblePathTo_iff.mp (hψs_adm _)).2.1]; exact tendsto_const_nhds)
  have hφ1 : φStar 1 = x :=
    tendsto_nhds_unique (hpt_tend 1 ⟨zero_le_one, le_rfl⟩)
      (by simp_rw [(isAdmissiblePathTo_iff.mp (hψs_adm _)).2.2.1]; exact tendsto_const_nhds)
  have hφ_adm : IsAdmissiblePathTo 1 x φStar := by
    rw [isAdmissiblePathTo_iff]
    exact ⟨ac_of_ac_coords
      (hφ_lip 0).lipschitzOnWith.absolutelyContinuousOnInterval
      (hφ_lip 1).lipschitzOnWith.absolutelyContinuousOnInterval, hφ0, hφ1,
      ae_deriv_nonneg_of_monotoneOn (hφ_mono 0) (hφ_mono 1)⟩
  refine ⟨φStar, hφ_adm, (hφ_lip 0).lipschitzOnWith, (hφ_lip 1).lipschitzOnWith, ?_⟩
  apply le_antisymm
  · rw [valueFunction_def, timeValueFunction_def]
    exact le_csSup hbdd ⟨φStar, hφ_adm, rfl⟩
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨n₀, hn_unif⟩ := pathActionOn_le_dyadicActionSum_add hf hf_nonneg
      (show 0 < ε / 3 by positivity)
    have hdyad_lim := tendsto_dyadicActionSum hf hf_nonneg hx hφ_adm
      (hφ_lip 0).lipschitzOnWith (hφ_lip 1).lipschitzOnWith
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdyad_lim (ε / 3) (by positivity)
    set n := max n₀ N
    have hn_close := hN n (le_max_right n₀ N)
    rw [Real.dist_eq] at hn_close
    have hsum_m_tend : Tendsto (fun m ↦ dyadicActionSum f n (ψs (subseq m)))
        atTop (𝓝 (dyadicActionSum f n φStar)) := by
      have hterm : ∀ (j : ℕ), j < 2 ^ n →
          Tendsto (fun m ↦ f (ψs (subseq m) ((j : ℝ) / (2 : ℝ) ^ n)) *
              Real.sqrt ((ψs (subseq m) (((j : ℝ) + 1) / (2 : ℝ) ^ n) 0 -
                  ψs (subseq m) ((j : ℝ) / (2 : ℝ) ^ n) 0) *
                (ψs (subseq m) (((j : ℝ) + 1) / (2 : ℝ) ^ n) 1 -
                  ψs (subseq m) ((j : ℝ) / (2 : ℝ) ^ n) 1)))
            atTop (𝓝 (f (φStar ((j : ℝ) / (2 : ℝ) ^ n)) *
              Real.sqrt ((φStar (((j : ℝ) + 1) / (2 : ℝ) ^ n) 0 -
                  φStar ((j : ℝ) / (2 : ℝ) ^ n) 0) *
                (φStar (((j : ℝ) + 1) / (2 : ℝ) ^ n) 1 -
                  φStar ((j : ℝ) / (2 : ℝ) ^ n) 1)))) := by
        intro j hj
        have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have ha_Icc : (j : ℝ) / (2 : ℝ) ^ n ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by positivity, (div_le_one hpow_pos).mpr (by exact_mod_cast hj.le)⟩
        have hb_Icc : ((j : ℝ) + 1) / (2 : ℝ) ^ n ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by positivity, (div_le_one hpow_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt hj)⟩
        have hpta := hpt_tend _ ha_Icc
        have hptb := hpt_tend _ hb_Icc
        have hpta_box : ∀ m, ψs (subseq m) ((j : ℝ) / (2 : ℝ) ^ n) ∈ box01 := fun m ↦
          ((hψs_adm (subseq m)).mem_box01_of_mem_Icc ht1 hx ha_Icc).1
        have hφa_box : φStar ((j : ℝ) / (2 : ℝ) ^ n) ∈ box01 :=
          (hφ_adm.mem_box01_of_mem_Icc ht1 hx ha_Icc).1
        have hf_m : Tendsto (fun m ↦ f (ψs (subseq m) ((j : ℝ) / (2 : ℝ) ^ n)))
            atTop (𝓝 (f (φStar ((j : ℝ) / (2 : ℝ) ^ n)))) :=
          (hf _ hφa_box).tendsto.comp
            (tendsto_nhdsWithin_iff.mpr ⟨hpta, Filter.Eventually.of_forall hpta_box⟩)
        have hd0_m : Tendsto (fun m ↦ ψs (subseq m) (((j : ℝ) + 1) / (2 : ℝ) ^ n) 0 -
            ψs (subseq m) ((j : ℝ) / (2 : ℝ) ^ n) 0) atTop
            (𝓝 (φStar (((j : ℝ) + 1) / (2 : ℝ) ^ n) 0 -
              φStar ((j : ℝ) / (2 : ℝ) ^ n) 0)) :=
          (((cont_coord 0).tendsto _).comp hptb).sub (((cont_coord 0).tendsto _).comp hpta)
        have hd1_m : Tendsto (fun m ↦ ψs (subseq m) (((j : ℝ) + 1) / (2 : ℝ) ^ n) 1 -
            ψs (subseq m) ((j : ℝ) / (2 : ℝ) ^ n) 1) atTop
            (𝓝 (φStar (((j : ℝ) + 1) / (2 : ℝ) ^ n) 1 -
              φStar ((j : ℝ) / (2 : ℝ) ^ n) 1)) :=
          (((cont_coord 1).tendsto _).comp hptb).sub (((cont_coord 1).tendsto _).comp hpta)
        have hsq_m := (Real.continuous_sqrt.tendsto _).comp (hd0_m.mul hd1_m)
        exact hf_m.mul (by simpa [Function.comp_def] using hsq_m)
      have hsum_k : ∀ (k : ℕ), k ≤ 2 ^ n →
          Tendsto (fun m ↦ ∑ j ∈ Finset.range k,
              f (ψs (subseq m) ((j : ℝ) / (2 : ℝ) ^ n)) *
                Real.sqrt ((ψs (subseq m) (((j : ℝ) + 1) / (2 : ℝ) ^ n) 0 -
                    ψs (subseq m) ((j : ℝ) / (2 : ℝ) ^ n) 0) *
                  (ψs (subseq m) (((j : ℝ) + 1) / (2 : ℝ) ^ n) 1 -
                    ψs (subseq m) ((j : ℝ) / (2 : ℝ) ^ n) 1)))
            atTop (𝓝 (∑ j ∈ Finset.range k,
              f (φStar ((j : ℝ) / (2 : ℝ) ^ n)) *
                Real.sqrt ((φStar (((j : ℝ) + 1) / (2 : ℝ) ^ n) 0 -
                    φStar ((j : ℝ) / (2 : ℝ) ^ n) 0) *
                  (φStar (((j : ℝ) + 1) / (2 : ℝ) ^ n) 1 -
                    φStar ((j : ℝ) / (2 : ℝ) ^ n) 1)))) := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          simp_rw [Finset.sum_range_succ]
          exact (ih (Nat.le_of_succ_le hk)).add (hterm k hk)
      exact hsum_k (2 ^ n) le_rfl
    obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp hsum_m_tend (ε / 6) (by positivity)
    have hinv_m : Tendsto (fun m : ℕ ↦ 1 / ((subseq m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hsub_mono.tendsto_atTop
    obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.mp hinv_m (ε / 6) (by positivity)
    set m := max M₁ M₂
    have hm1 := hM₁ m (le_max_left M₁ M₂)
    have hm2 := hM₂ m (le_max_right M₁ M₂)
    rw [Real.dist_eq] at hm1
    rw [Real.dist_eq, sub_zero, abs_of_pos (one_div_pos.mpr (Nat.cast_add_one_pos _))] at hm2
    have hstep1 := hψs_gt (subseq m)
    have hstep2 := hn_unif n (le_max_left n₀ N) x hx (ψs (subseq m))
      (hψs_adm (subseq m)) (hψs_lip0 (subseq m)) (hψs_lip1 (subseq m))
    linarith [(abs_lt.mp hm1).2, (abs_lt.mp hn_close).2]

/-- When $x_1 + x_2 > 0$, the supremum in `valueFunction` is attained by a $2$-Lipschitz
trajectory with constant $L^1$ speed $\varphi_1(s) + \varphi_2(s) = s(x_1 + x_2)$ on $[0, 1]$. -/
theorem exists_constL1Speed_maximizer_valueFunction {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f box01) (hf_nonneg : ∀ z ∈ box01, 0 ≤ f z)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ box01) (hx_pos : 0 < x 0 + x 1) :
    ∃ φ : ℝ → EuclideanSpace ℝ (Fin 2),
      IsAdmissiblePathTo 1 x φ ∧
        LipschitzOnWith 2 (fun s ↦ φ s 0) unitInterval01 ∧
        LipschitzOnWith 2 (fun s ↦ φ s 1) unitInterval01 ∧
        (∀ s ∈ unitInterval01, φ s 0 + φ s 1 = s * (x 0 + x 1)) ∧
        pathActionOn f 0 1 φ = valueFunction f x := by
  obtain ⟨φ₀, hφ₀, _, _, hact₀⟩ := exists_maximizer_valueFunction hf hf_nonneg hx
  obtain ⟨ψ, hψ, hlip0, hlip1, hspeed, hact⟩ :=
    exists_constL1Speed_admissiblePath_eq_action hf hx hx_pos hφ₀
  exact ⟨ψ, hψ, hlip0, hlip1, hspeed, hact.trans hact₀⟩

end Papers.arxiv_2103_16537
