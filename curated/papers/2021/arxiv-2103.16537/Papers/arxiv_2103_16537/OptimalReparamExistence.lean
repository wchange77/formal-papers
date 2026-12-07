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

public import Papers.arxiv_2103_16537.OptimalReparamChainRule
public import Papers.arxiv_2103_16537.ValueFunctionMaximizer
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Topology.Bases

/-!
# Convex Relaxation Equivalence, Optimal Reparametrisations, and Möbius Benchmark

Bridge between $J_c$ and `valueFunction`, explicit L-shaped surgery proving
$\sup_{\Phi^2} J = \sup_{\Phi^2} J_c$, Bruveris attainment in $\Phi^2$, maximiser comparison with a
sharpness witness, and exact analytical formulas for the Möbius test problem.

## Main declarations

* `Papers.arxiv_2103_16537.srvConvexForcing`, `continuousOn_srvConvexForcing`,
  `isAdmissiblePathTo_vec2_iff`, `sSup_srvConvexObjective_eq_valueFunction`,
  `exists_admissibleReparam_maximizer_srvConvexObjective`: bridge from $J_c$ to `valueFunction`.
* `Papers.arxiv_2103_16537.exists_admissibleReparam_srvObjective_eq_srvConvexObjective`,
  `exists_admissibleReparam_maximizer_srvObjective`, `sSup_srvObjective_eq_sSup_srvConvexObjective`,
  `shapeDistCurves_eq_arccos_valueFunction`, `exists_admissibleReparam_srvDist_eq_shapeDistCurves`.
* `Papers.arxiv_2103_16537.isMaximizer_srvConvexObjective_of_srvObjective`,
  `maximizer_srvObjective_iff_ae_zero_of_maximizer_srvConvexObjective`,
  `exists_maximizer_srvConvexObjective_not_srvObjective`: maximiser relation and sharpness witness.
* `Papers.arxiv_2103_16537.mobiusReparam1`, `mobiusReparam2`, `srvObjective_mobiusTestProblem`,
  `valueFunction_mobiusTestProblem`, `shapeDistCurves_mobiusTestProblem`,
  `preShapeEquiv_mobius_shapeGeodesicCurve_base`, `preShapeEquiv_mobius_shapeGeodesicCurve`.

## Source correspondence

* `chapters/preliminaries.tex` (`arXiv:2103.16537`): `\label{eq:minprob}` (lines 134–142),
  `\label{eq:Jmax}` and convex relaxation $J_c$ (lines 164–174).
* `chapters/problem.tex` (`arXiv:2103.16537`): `\label{eq:prob}` (lines 4–12).
* `chapters/experiments.tex` (`arXiv:2103.16537`): `\label{exp:c}` (lines 8–14 and line 123).

## Formalization Notes

* `chapters/preliminaries.tex` lines 167–174 (`arXiv:2103.16537`): replacing $J$ by $J_c$ preserves
  the supremum and every $J$-maximiser maximises $J_c$, while surgery produces simultaneous
  maximisers, whereas raw maximiser sets differ when $\sup_{\Phi^2} J_c = 0$.
* `chapters/experiments.tex` line 13 (`arXiv:2103.16537`): $d(c_1, c_2) = 1$ denotes optimal
  similarity $u(1, 1) = J(\varphi_1, \varphi_2) = 1$, whereas $\mathrm{dist}^{\mathcal{S}} = 0$ on
  line 123 (`shapeDistCurves_mobiusTestProblem`).
-/

public section
noncomputable section

namespace Papers.arxiv_2103_16537

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

/-! ### Part 1: Bridge Between $J_c$ and the Variational Value Function -/

private lemma vec2_one_one_mem_box01 : vec2 1 1 ∈ box01 := by simp

private lemma continuousOn_max_inner_proj {d : ℕ} {q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hq₁ : ContinuousOn q₁ unitInterval01) (hq₂ : ContinuousOn q₂ unitInterval01) :
    ContinuousOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ max ⟪q₁ (x 0), q₂ (x 1)⟫_ℝ 0) box01 := by
  have hm (i : Fin 2) : MapsTo (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) → ℝ)
      box01 unitInterval01 := fun _ hx ↦
    mem_unitInterval01_iff.mpr (by fin_cases i <;> simp [(mem_box01_iff.mp hx).1,
      (mem_box01_iff.mp hx).2])
  exact ((hq₁.comp (EuclideanSpace.proj 0).continuous.continuousOn (hm 0)).inner
    (hq₂.comp (EuclideanSpace.proj 1).continuous.continuousOn (hm 1))).sup continuousOn_const

/-- Non-negative truncated SRVT inner-product forcing
$f(x_1, x_2) = \max\{\langle Q(c_1)(x_1), Q(c_2)(x_2)\rangle, 0\}$ on $\mathbb{R}^2$. -/
def srvConvexForcing {d : ℕ} (c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ := max ⟪srvt c₁ (x 0), srvt c₂ (x 1)⟫_ℝ 0
/-- Definitional unfolding of `srvConvexForcing`. -/
theorem srvConvexForcing_def {d : ℕ} (c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)) :
    srvConvexForcing c₁ c₂ = fun x ↦ max ⟪srvt c₁ (x 0), srvt c₂ (x 1)⟫_ℝ 0 := by rfl
@[simp] theorem srvConvexForcing_apply {d : ℕ} (c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin 2)) :
    srvConvexForcing c₁ c₂ x = max ⟪srvt c₁ (x 0), srvt c₂ (x 1)⟫_ℝ 0 := by rfl

/-- Pointwise non-negativity of `srvConvexForcing`. -/
theorem srvConvexForcing_nonneg {d : ℕ} (c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ srvConvexForcing c₁ c₂ x := le_max_right _ _

/-- Continuity of `srvConvexForcing c₁ c₂` on $[0, 1]^2$ for $C^1$ immersions $c_1, c_2$. -/
theorem continuousOn_srvConvexForcing {d : ℕ} {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc₁ : IsC1Immersion d c₁) (hc₂ : IsC1Immersion d c₂) :
    ContinuousOn (srvConvexForcing c₁ c₂) box01 :=
  continuousOn_max_inner_proj (continuousOn_srvt hc₁) (continuousOn_srvt hc₂)

/-- Equivalence between pairs $(\varphi_1, \varphi_2) \in \Phi^2$ and trajectories in
$\mathcal{A}(1, (1, 1))$. -/
theorem isAdmissiblePathTo_vec2_iff {φ₁ φ₂ : ℝ → ℝ} :
    IsAdmissiblePathTo 1 (vec2 1 1) (fun t ↦ vec2 (φ₁ t) (φ₂ t)) ↔
      IsAdmissibleReparam φ₁ ∧ IsAdmissibleReparam φ₂ := by
  rw [isAdmissiblePathTo_iff, isAdmissibleReparam_iff, isAdmissibleReparam_iff]
  simp only [vec2_zero_apply, vec2_one_apply]
  refine ⟨fun ⟨hac, h0, h1, hnn⟩ ↦ ?_, fun ⟨⟨hac₁, h0₁, h1₁, hnn₁⟩, ⟨hac₂, h0₂, h1₂, hnn₂⟩⟩ ↦
    ⟨ac_of_ac_coords (hac₁.congr fun _ _ ↦ (vec2_zero_apply _ _).symm)
      (hac₂.congr fun _ _ ↦ (vec2_one_apply _ _).symm),
      by simp [h0₁, h0₂], by simp [h1₁, h1₂], hnn₁.and hnn₂⟩⟩
  exact ⟨⟨(ac_coord_of_ac hac 0).congr fun _ _ ↦ vec2_zero_apply _ _,
      by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0,
      by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h1,
      hnn.mono fun _ h ↦ h.1⟩,
    ⟨(ac_coord_of_ac hac 1).congr fun _ _ ↦ vec2_one_apply _ _,
      by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0,
      by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h1,
      hnn.mono fun _ h ↦ h.2⟩⟩

/-- Coordinate components of any trajectory $\varphi \in \mathcal{A}(1, (1, 1))$ belong to
$\Phi$. -/
theorem IsAdmissiblePathTo.isAdmissibleReparam_coords {φ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hφ : IsAdmissiblePathTo 1 (vec2 1 1) φ) :
    IsAdmissibleReparam (fun t ↦ φ t 0) ∧ IsAdmissibleReparam (fun t ↦ φ t 1) :=
  isAdmissiblePathTo_vec2_iff.mp ((funext fun t ↦ vec2_eta (φ t)).symm ▸ hφ)

/-- Identity between `variationalObjective (srvConvexForcing c₁ c₂)` and `srvConvexObjective`. -/
theorem variationalObjective_srvConvexForcing {d : ℕ} (c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d))
    (φ₁ φ₂ : ℝ → ℝ) :
    variationalObjective (srvConvexForcing c₁ c₂) (fun t ↦ vec2 (φ₁ t) (φ₂ t)) =
      srvConvexObjective (srvt c₁) (srvt c₂) φ₁ φ₂ := by
  rw [variationalObjective_def, pathActionOn_def, srvConvexObjective_def]
  simp only [srvConvexForcing_apply, vec2_zero_apply, vec2_one_apply]

/-- Equality between $\sup_{\Phi^2} J_c$ and `valueFunction (srvConvexForcing c₁ c₂) (vec2 1 1)`. -/
theorem sSup_srvConvexObjective_eq_valueFunction {d : ℕ} (c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)) :
    sSup {r : ℝ | ∃ φ₁ φ₂ : ℝ → ℝ, IsAdmissibleReparam φ₁ ∧ IsAdmissibleReparam φ₂ ∧
      r = srvConvexObjective (srvt c₁) (srvt c₂) φ₁ φ₂} =
      valueFunction (srvConvexForcing c₁ c₂) (vec2 1 1) := by
  rw [valueFunction_def, timeValueFunction_def]; congr 1; ext r; constructor
  · rintro ⟨φ₁, φ₂, hφ₁, hφ₂, rfl⟩
    exact ⟨fun t ↦ vec2 (φ₁ t) (φ₂ t), isAdmissiblePathTo_vec2_iff.mpr ⟨hφ₁, hφ₂⟩,
      by rw [← variationalObjective_def, variationalObjective_srvConvexForcing]⟩
  · rintro ⟨φ, hφ, rfl⟩
    rcases hφ.isAdmissibleReparam_coords with ⟨hφ₀, hφ₁⟩
    exact ⟨fun t ↦ φ t 0, fun t ↦ φ t 1, hφ₀, hφ₁, by
      rw [← variationalObjective_srvConvexForcing, funext fun t ↦ vec2_eta (φ t),
        variationalObjective_def]⟩

/-- Attainment of $\sup_{\Phi^2} J_c$ by $3$-Lipschitz reparametrisations achieving
`valueFunction (srvConvexForcing c₁ c₂) (vec2 1 1)`. -/
theorem exists_admissibleReparam_maximizer_srvConvexObjective {d : ℕ}
    {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)} (hc₁ : IsC1Immersion d c₁) (hc₂ : IsC1Immersion d c₂) :
    ∃ φ₁ φ₂ : ℝ → ℝ, IsAdmissibleReparam φ₁ ∧ IsAdmissibleReparam φ₂ ∧
      LipschitzOnWith 3 φ₁ unitInterval01 ∧ LipschitzOnWith 3 φ₂ unitInterval01 ∧
      srvConvexObjective (srvt c₁) (srvt c₂) φ₁ φ₂ =
        valueFunction (srvConvexForcing c₁ c₂) (vec2 1 1) ∧
      ∀ ψ₁ ψ₂ : ℝ → ℝ, IsAdmissibleReparam ψ₁ → IsAdmissibleReparam ψ₂ →
        srvConvexObjective (srvt c₁) (srvt c₂) ψ₁ ψ₂ ≤
          srvConvexObjective (srvt c₁) (srvt c₂) φ₁ φ₂ := by
  obtain ⟨φ, hφ, hlip0, hlip1, hact⟩ := exists_maximizer_valueFunction
    (continuousOn_srvConvexForcing hc₁ hc₂)
    (fun z _ ↦ srvConvexForcing_nonneg c₁ c₂ z) vec2_one_one_mem_box01
  rcases hφ.isAdmissibleReparam_coords with ⟨hφ₀, hφ₁⟩
  have hval : srvConvexObjective (srvt c₁) (srvt c₂) (fun t ↦ φ t 0) (fun t ↦ φ t 1) =
      valueFunction (srvConvexForcing c₁ c₂) (vec2 1 1) := by
    rw [← variationalObjective_srvConvexForcing, funext fun t ↦ vec2_eta (φ t),
      variationalObjective_def, hact]
  refine ⟨fun t ↦ φ t 0, fun t ↦ φ t 1, hφ₀, hφ₁, hlip0, hlip1, hval, fun ψ₁ ψ₂ hψ₁ hψ₂ ↦ ?_⟩
  rw [hval, ← sSup_srvConvexObjective_eq_valueFunction]
  exact le_csSup ⟨1, by rintro _ ⟨η₁, η₂, hη₁, hη₂, rfl⟩
                        exact srvConvexObjective_le_one (continuousOn_srvt hc₁)
                          (continuousOn_srvt hc₂) (srvt_l2_norm_sq hc₁)
                          (srvt_l2_norm_sq hc₂) hη₁ hη₂⟩ ⟨ψ₁, ψ₂, hψ₁, hψ₂, rfl⟩

/-- Non-negativity of `valueFunction (srvConvexForcing c₁ c₂) (vec2 1 1)` for $C^1$ immersions. -/
theorem valueFunction_srvConvexForcing_nonneg {d : ℕ} {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc₁ : IsC1Immersion d c₁) (hc₂ : IsC1Immersion d c₂) :
    0 ≤ valueFunction (srvConvexForcing c₁ c₂) (vec2 1 1) := by
  obtain ⟨φ₁, φ₂, _, _, _, _, hval, _⟩ :=
    exists_admissibleReparam_maximizer_srvConvexObjective hc₁ hc₂
  exact hval ▸ srvConvexObjective_nonneg (srvt c₁) (srvt c₂) φ₁ φ₂

/-! ### Part 2: L-Shaped Surgery, Convex Relaxation Equivalence, and Attainment -/

private def compLeft (U : Set ℝ) (t : ℝ) : ℝ := sInf {r : ℝ | r ≤ t ∧ Set.Icc r t ⊆ U}
private def compRight (U : Set ℝ) (t : ℝ) : ℝ := sSup {r : ℝ | t ≤ r ∧ Set.Icc t r ⊆ U}
private def compMid (U : Set ℝ) (t : ℝ) : ℝ := (compLeft U t + compRight U t) / 2

private lemma compLeft_Right_bounds {U : Set ℝ} (hUo : IsOpen U) (hU01 : U ⊆ Set.Ioo 0 1)
    {t : ℝ} (ht : t ∈ U) :
    0 ≤ compLeft U t ∧ compLeft U t < t ∧ t < compRight U t ∧ compRight U t ≤ 1 := by
  let L := {r : ℝ | r ≤ t ∧ Set.Icc r t ⊆ U}; let R := {r : ℝ | t ≤ r ∧ Set.Icc t r ⊆ U}
  have hL_bdd : BddBelow L := ⟨0, fun _ hr ↦ (hU01 (hr.2 ⟨le_rfl, hr.1⟩)).1.le⟩
  have hR_bdd : BddAbove R := ⟨1, fun _ hr ↦ (hU01 (hr.2 ⟨hr.1, le_rfl⟩)).2.le⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hUo t ht
  have hL_mem : t - δ / 2 ∈ L := ⟨by linarith, fun _ hs ↦ hball <| Metric.mem_ball.mpr <| by
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  have hR_mem : t + δ / 2 ∈ R := ⟨by linarith, fun _ hs ↦ hball <| Metric.mem_ball.mpr <| by
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  exact ⟨le_csInf ⟨t, le_rfl, by simp [ht]⟩ fun _ hr ↦ (hU01 (hr.2 ⟨le_rfl, hr.1⟩)).1.le,
    (csInf_le hL_bdd hL_mem).trans_lt (by linarith),
    (by linarith : t < t + δ / 2).trans_le (le_csSup hR_bdd hR_mem),
    csSup_le ⟨t, le_rfl, by simp [ht]⟩ fun _ hr ↦ (hU01 (hr.2 ⟨hr.1, le_rfl⟩)).2.le⟩

private lemma Ioo_compLeft_compRight_subset {U : Set ℝ} {t : ℝ} (ht : t ∈ U) :
    Set.Ioo (compLeft U t) (compRight U t) ⊆ U := fun s hs ↦ by
  rcases le_total s t with hst | hts
  · obtain ⟨r, hr, hrs⟩ := exists_lt_of_csInf_lt
      (show {r : ℝ | r ≤ t ∧ Set.Icc r t ⊆ U}.Nonempty from ⟨t, le_rfl, by simp [ht]⟩) hs.1
    exact hr.2 ⟨hrs.le, hst⟩
  · obtain ⟨r, hr, hsr⟩ := exists_lt_of_lt_csSup
      (show {r : ℝ | t ≤ r ∧ Set.Icc t r ⊆ U}.Nonempty from ⟨t, le_rfl, by simp [ht]⟩) hs.2
    exact hr.2 ⟨hts, hsr.le⟩

private lemma compLeft_Right_notMem {U : Set ℝ} (hUo : IsOpen U) (hU01 : U ⊆ Set.Ioo 0 1)
    {t : ℝ} (ht : t ∈ U) : compLeft U t ∉ U ∧ compRight U t ∉ U := by
  rcases compLeft_Right_bounds hUo hU01 ht with ⟨_, ha_lt, ht_lt, _⟩
  have hsub := Ioo_compLeft_compRight_subset ht
  refine ⟨fun haU ↦ ?_, fun hbU ↦ ?_⟩
  · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hUo (compLeft U t) haU
    have hmem : compLeft U t - δ / 2 ∈ {r : ℝ | r ≤ t ∧ Set.Icc r t ⊆ U} :=
      ⟨by linarith, fun s hs ↦ if hsa : s ≤ compLeft U t + δ / 2 then
        hball (Metric.mem_ball.mpr (by
          rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hs.1], by linarith⟩))
        else hsub ⟨by linarith, lt_of_le_of_lt hs.2 ht_lt⟩⟩
    have hle : compLeft U t ≤ compLeft U t - δ / 2 :=
      csInf_le ⟨0, fun r hr ↦ (hU01 (hr.2 ⟨le_rfl, hr.1⟩)).1.le⟩ hmem
    linarith
  · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hUo (compRight U t) hbU
    have hmem : compRight U t + δ / 2 ∈ {r : ℝ | t ≤ r ∧ Set.Icc t r ⊆ U} :=
      ⟨by linarith, fun s hs ↦ if hbs : compRight U t - δ / 2 ≤ s then
        hball (Metric.mem_ball.mpr (by
          rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith [hs.2]⟩))
        else hsub ⟨lt_of_lt_of_le ha_lt hs.1, by linarith⟩⟩
    have hge : compRight U t + δ / 2 ≤ compRight U t :=
      le_csSup ⟨1, fun r hr ↦ (hU01 (hr.2 ⟨hr.1, le_rfl⟩)).2.le⟩ hmem
    linarith

private lemma compLeft_Right_eq_of_mem_Ioo {U : Set ℝ} (hUo : IsOpen U) (hU01 : U ⊆ Set.Ioo 0 1)
    {t s : ℝ} (ht : t ∈ U) (hs : s ∈ Set.Ioo (compLeft U t) (compRight U t)) :
    compLeft U s = compLeft U t ∧ compRight U s = compRight U t := by
  have hsU : s ∈ U := Ioo_compLeft_compRight_subset ht hs
  rcases compLeft_Right_bounds hUo hU01 hsU with ⟨_, has_lt, hsb_lt, _⟩
  rcases compLeft_Right_notMem hUo hU01 ht with ⟨hat_nU, hbt_nU⟩
  rcases compLeft_Right_notMem hUo hU01 hsU with ⟨has_nU, hbs_nU⟩
  refine ⟨(lt_trichotomy (compLeft U s) (compLeft U t)).elim
      (fun h ↦ (hat_nU (Ioo_compLeft_compRight_subset hsU ⟨h, hs.1.trans hsb_lt⟩)).elim)
      (Or.elim · id fun h ↦
        (has_nU (Ioo_compLeft_compRight_subset ht ⟨h, has_lt.trans hs.2⟩)).elim),
    (lt_trichotomy (compRight U s) (compRight U t)).elim
      (fun h ↦ (hbs_nU (Ioo_compLeft_compRight_subset ht ⟨hs.1.trans hsb_lt, h⟩)).elim)
      (Or.elim · id fun h ↦
        (hbt_nU (Ioo_compLeft_compRight_subset hsU ⟨has_lt.trans hs.2, h⟩)).elim)⟩

private def surgeryTime1 (U : Set ℝ) (t : ℝ) : ℝ :=
  have := Classical.propDecidable (t ∈ U)
  if t ∈ U then min (2 * t - compLeft U t) (compRight U t) else t
private def surgeryTime2 (U : Set ℝ) (t : ℝ) : ℝ :=
  have := Classical.propDecidable (t ∈ U)
  if t ∈ U then max (compLeft U t) (2 * t - compRight U t) else t
private lemma surgeryTime_of_notMem {U : Set ℝ} {t : ℝ} (ht : t ∉ U) :
    surgeryTime1 U t = t ∧ surgeryTime2 U t = t := by simp [surgeryTime1, surgeryTime2, ht]
private lemma surgeryTime_of_mem {U : Set ℝ} {t : ℝ} (ht : t ∈ U) :
    surgeryTime1 U t = min (2 * t - compLeft U t) (compRight U t) ∧
      surgeryTime2 U t = max (compLeft U t) (2 * t - compRight U t) := by
  simp [surgeryTime1, surgeryTime2, ht]

private lemma surgeryTime_vs_notMem {U : Set ℝ} (hUo : IsOpen U) (hU01 : U ⊆ Set.Ioo 0 1)
    {x z y : ℝ} (hxz : x ≤ z) (hzy : z ≤ y) (hz : z ∉ U) :
    (0 ≤ surgeryTime1 U y - surgeryTime1 U x ∧
      surgeryTime1 U y - surgeryTime1 U x ≤ 2 * (y - x)) ∧
    (0 ≤ surgeryTime2 U y - surgeryTime2 U x ∧
      surgeryTime2 U y - surgeryTime2 U x ≤ 2 * (y - x)) := by
  have hx_bd : surgeryTime1 U x ≤ z ∧ z - surgeryTime1 U x ≤ 2 * (z - x) ∧
      surgeryTime2 U x ≤ z ∧ z - surgeryTime2 U x ≤ 2 * (z - x) := by
    by_cases hx : x ∈ U
    · rcases compLeft_Right_bounds hUo hU01 hx with ⟨_, hax, hxb, _⟩
      have hbz : compRight U x ≤ z := by
        by_contra hlt
        exact hz (Ioo_compLeft_compRight_subset hx ⟨hax.trans_le hxz, lt_of_not_ge hlt⟩)
      rw [(surgeryTime_of_mem hx).1, (surgeryTime_of_mem hx).2]
      exact ⟨(min_le_right _ _).trans hbz,
        by linarith [le_min (by linarith : x ≤ 2 * x - compLeft U x) hxb.le],
        (max_le hax.le (by linarith)).trans hxz,
        by linarith [le_max_right (compLeft U x) (2 * x - compRight U x)]⟩
    · rw [(surgeryTime_of_notMem hx).1, (surgeryTime_of_notMem hx).2]
      exact ⟨hxz, by linarith, hxz, by linarith⟩
  have hy_bd : z ≤ surgeryTime1 U y ∧ surgeryTime1 U y - z ≤ 2 * (y - z) ∧
      z ≤ surgeryTime2 U y ∧ surgeryTime2 U y - z ≤ 2 * (y - z) := by
    by_cases hy : y ∈ U
    · rcases compLeft_Right_bounds hUo hU01 hy with ⟨_, hay, hyb, _⟩
      have hza : z ≤ compLeft U y := by
        by_contra hlt
        exact hz (Ioo_compLeft_compRight_subset hy ⟨lt_of_not_ge hlt, hzy.trans_lt hyb⟩)
      rw [(surgeryTime_of_mem hy).1, (surgeryTime_of_mem hy).2]
      exact ⟨hzy.trans (le_min (by linarith) hyb.le),
        by linarith [min_le_left (2 * y - compLeft U y) (compRight U y)],
        hza.trans (le_max_left _ _),
        by linarith [max_le hay.le (by linarith : 2 * y - compRight U y ≤ y)]⟩
    · rw [(surgeryTime_of_notMem hy).1, (surgeryTime_of_notMem hy).2]
      exact ⟨hzy, by linarith, hzy, by linarith⟩
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma surgeryTime_step {U : Set ℝ} (hUo : IsOpen U) (hU01 : U ⊆ Set.Ioo 0 1)
    {x y : ℝ} (hxy : x ≤ y) :
    (0 ≤ surgeryTime1 U y - surgeryTime1 U x ∧
      surgeryTime1 U y - surgeryTime1 U x ≤ 2 * (y - x)) ∧
    (0 ≤ surgeryTime2 U y - surgeryTime2 U x ∧
      surgeryTime2 U y - surgeryTime2 U x ≤ 2 * (y - x)) := by
  by_cases hx : x ∈ U
  · rcases compLeft_Right_bounds hUo hU01 hx with ⟨_, hax, hxb, _⟩
    by_cases hsame : y < compRight U x
    · have hy : y ∈ U := Ioo_compLeft_compRight_subset hx ⟨hax.trans_le hxy, hsame⟩
      rcases compLeft_Right_eq_of_mem_Ioo hUo hU01 hx ⟨hax.trans_le hxy, hsame⟩ with ⟨ha, hb⟩
      rw [(surgeryTime_of_mem hx).1, (surgeryTime_of_mem hy).1,
        (surgeryTime_of_mem hx).2, (surgeryTime_of_mem hy).2, ha, hb]
      refine ⟨⟨sub_nonneg.mpr (min_le_min_right _ (by linarith)), ?_⟩,
        ⟨sub_nonneg.mpr (max_le_max_left _ (by linarith)), ?_⟩⟩
      · rcases le_total (2 * x - compLeft U x) (compRight U x) with hle | hge
        · rw [min_eq_left hle]; linarith [min_le_left (2 * y - compLeft U x) (compRight U x)]
        · rw [min_eq_right hge, min_eq_right (hge.trans (by linarith))]; linarith
      · rcases le_total (compLeft U x) (2 * y - compRight U x) with hle | hge
        · rw [max_eq_right hle]; linarith [le_max_right (compLeft U x) (2 * x - compRight U x)]
        · rw [max_eq_left hge, max_eq_left ((by linarith : 2 * x - compRight U x ≤ _).trans hge)]
          linarith
    · exact surgeryTime_vs_notMem hUo hU01 hxb.le (le_of_not_gt hsame)
        (compLeft_Right_notMem hUo hU01 hx).2
  · exact surgeryTime_vs_notMem hUo hU01 le_rfl hxy hx

private lemma lipschitzWith_of_monotone_step {f : ℝ → ℝ} {L : ℝ≥0}
    (hstep : ∀ x y : ℝ, x ≤ y → 0 ≤ f y - f x ∧ f y - f x ≤ L * (y - x)) :
    Monotone f ∧ LipschitzWith L f := by
  have hmono : Monotone f := fun a b hab ↦ sub_nonneg.mp (hstep a b hab).1
  refine ⟨hmono, lipschitzWith_iff_dist_le_mul.mpr fun a b ↦ ?_⟩
  rcases le_total a b with hab | hba
  · rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hmono hab)),
      abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, neg_sub]; exact (hstep a b hab).2
  · rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hmono hba)),
      abs_of_nonneg (sub_nonneg.mpr hba)]; exact (hstep b a hba).2

private lemma isAdmissibleReparam_of_lip_mono {φ : ℝ → ℝ} {L : ℝ≥0}
    (hlip : LipschitzOnWith L φ unitInterval01) (hmono : MonotoneOn φ unitInterval01)
    (h0 : φ 0 = 0) (h1 : φ 1 = 1) : IsAdmissibleReparam φ := by
  refine isAdmissibleReparam_iff.mpr ⟨(hlip.mono (by
      rw [uIcc_of_le zero_le_one, unitInterval01_def])).absolutelyContinuousOnInterval, h0, h1, ?_⟩
  rw [unitInterval01_def, ae_restrict_iff' measurableSet_Icc]
  have hne0 : ∀ᵐ t : ℝ, t ≠ 0 := ae_iff.mpr (by simp)
  have hne1 : ∀ᵐ t : ℝ, t ≠ 1 := ae_iff.mpr (by simp)
  refine (hne0.and hne1).mono fun t ⟨h0', h1'⟩ ht ↦ ?_
  have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht.1 (Ne.symm h0'), lt_of_le_of_ne ht.2 h1'⟩
  rw [← derivWithin_of_isOpen isOpen_Ioo ht']
  exact (hmono.mono (by rw [unitInterval01_def]; exact Set.Ioo_subset_Icc_self)).derivWithin_nonneg

private lemma countable_compMid_fixed {U : Set ℝ} (hUo : IsOpen U) (hU01 : U ⊆ Set.Ioo 0 1) :
    {t ∈ U | compMid U t = t}.Countable := by
  refine Set.PairwiseDisjoint.countable_of_isOpen
    (s := fun t ↦ Set.Ioo (compLeft U t) (compRight U t)) ?_ (fun _ _ ↦ isOpen_Ioo)
    fun t ht ↦ ⟨t, (compLeft_Right_bounds hUo hU01 ht.1).2.1,
      (compLeft_Right_bounds hUo hU01 ht.1).2.2.1⟩
  intro x hx y hy hne; rw [Function.onFun, Set.disjoint_left]; intro z hzx hzy
  rcases compLeft_Right_eq_of_mem_Ioo hUo hU01 hx.1 hzx with ⟨hax, hbx⟩
  rcases compLeft_Right_eq_of_mem_Ioo hUo hU01 hy.1 hzy with ⟨hay, hby⟩
  exact hne (by rw [← hx.2, ← hy.2, compMid, compMid, ← hax, hay, ← hbx, hby])

private lemma countable_isolated_set (K : Set ℝ) :
    {t ∈ K | ¬ (𝓝[K \ {t}] t).NeBot}.Countable := by
  let S := {t ∈ K | ¬ (𝓝[K \ {t}] t).NeBot}
  have hex : ∀ t : S, ∃ δ > 0, Metric.ball t.1 δ ∩ (K \ {t.1}) = ∅ := fun t ↦ by
    have hempty : (∅ : Set ℝ) ∈ 𝓝[K \ {t.1}] t.1 := by simp [Filter.not_neBot.mp t.2.2]
    rcases Metric.mem_nhdsWithin_iff.mp hempty with ⟨δ, hδ, hsub⟩
    exact ⟨δ, hδ, Set.subset_empty_iff.mp hsub⟩
  choose δ hδ_pos hδ_disj using hex
  have hstep : ∀ {x y : S}, x ≠ y → ∀ {z : ℝ}, z ∈ Metric.ball x.1 (δ x / 2) →
      z ∈ Metric.ball y.1 (δ y / 2) → δ x ≤ δ y → False := fun {x y} hne {z} hzx hzy hle ↦ by
    have hd : dist x.1 y.1 < δ y := (dist_triangle x.1 z y.1).trans_lt
      ((add_lt_add (Metric.mem_ball'.mp hzx) (Metric.mem_ball.mp hzy)).trans_le (by linarith))
    have hin : x.1 ∈ Metric.ball y.1 (δ y) ∩ (K \ {y.1}) :=
      ⟨Metric.mem_ball.mpr hd, x.2.1, fun h ↦ hne (Subtype.ext h)⟩
    rw [hδ_disj y] at hin; exact hin
  have hcnt : (Set.univ : Set S).Countable :=
    Set.PairwiseDisjoint.countable_of_isOpen (s := fun t : S ↦ Metric.ball t.1 (δ t / 2))
      (fun x _ y _ hne ↦ Set.disjoint_left.mpr fun _ hzx hzy ↦
        (le_total (δ x) (δ y)).elim (hstep hne hzx hzy) (hstep hne.symm hzy hzx))
      (fun _ _ ↦ Metric.isOpen_ball) (fun t _ ↦ Metric.nonempty_ball.mpr (half_pos (hδ_pos t)))
  have himg : Subtype.val '' (Set.univ : Set S) = S := by ext x; simp
  change S.Countable; rw [← himg]; exact hcnt.image Subtype.val

private lemma deriv_eq_of_eqOn_accPt {f g : ℝ → ℝ} {K : Set ℝ} {t : ℝ}
    (heq : EqOn f g K) (htK : t ∈ K) (hne : (𝓝[K \ {t}] t).NeBot)
    (hdf : DifferentiableAt ℝ f t) (hdg : DifferentiableAt ℝ g t) : deriv f t = deriv g t := by
  have : (𝓝[K \ {t}] t).NeBot := hne
  have hle : 𝓝[K \ {t}] t ≤ 𝓝[{t}ᶜ] t := nhdsWithin_mono t fun _ hs ↦ hs.2
  have hcongr : slope f t =ᶠ[𝓝[K \ {t}] t] slope g t := by
    filter_upwards [self_mem_nhdsWithin] with s hs; simp only [slope_def_field, heq hs.1, heq htK]
  exact tendsto_nhds_unique
    (((hasDerivAt_iff_tendsto_slope.mp hdf.hasDerivAt).mono_left hle).congr' hcongr)
    ((hasDerivAt_iff_tendsto_slope.mp hdg.hasDerivAt).mono_left hle)

/-- Explicit L-shaped surgery on open intervals of negative inner product: for continuous fields
$q_1, q_2$ on $[0, 1]$ and any $(\psi_1, \psi_2) \in \Phi^2$, there exist $6$-Lipschitz
$(\varphi_1, \varphi_2) \in \Phi^2$ with `srvObjective q₁ q₂ φ₁ φ₂ = srvConvexObjective q₁ q₂ ψ₁ ψ₂`
and `srvConvexObjective q₁ q₂ φ₁ φ₂ = srvConvexObjective q₁ q₂ ψ₁ ψ₂`. -/
theorem exists_admissibleReparam_srvObjective_eq_srvConvexObjective {d : ℕ}
    {q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hq₁ : ContinuousOn q₁ unitInterval01) (hq₂ : ContinuousOn q₂ unitInterval01)
    {ψ₁ ψ₂ : ℝ → ℝ} (hψ₁ : IsAdmissibleReparam ψ₁) (hψ₂ : IsAdmissibleReparam ψ₂) :
    ∃ φ₁ φ₂ : ℝ → ℝ, IsAdmissibleReparam φ₁ ∧ IsAdmissibleReparam φ₂ ∧
      LipschitzOnWith 6 φ₁ unitInterval01 ∧ LipschitzOnWith 6 φ₂ unitInterval01 ∧
      srvObjective q₁ q₂ φ₁ φ₂ = srvConvexObjective q₁ q₂ ψ₁ ψ₂ ∧
      srvConvexObjective q₁ q₂ φ₁ φ₂ = srvConvexObjective q₁ q₂ ψ₁ ψ₂ := by
  obtain ⟨γ, hγ, hlip0, hlip1, hact⟩ := exists_lipschitz_admissiblePath_eq_action
    (continuousOn_max_inner_proj hq₁ hq₂) vec2_one_one_mem_box01
    (isAdmissiblePathTo_vec2_iff.mpr ⟨hψ₁, hψ₂⟩)
  rcases hγ.isAdmissibleReparam_coords with ⟨hη₁_adm, hη₂_adm⟩
  let η₁ : ℝ → ℝ := fun t ↦ γ t 0; let η₂ : ℝ → ℝ := fun t ↦ γ t 1
  have hsub01 : Set.Ioo (0 : ℝ) 1 ⊆ unitInterval01 := by
    rw [unitInterval01_def]; exact Set.Ioo_subset_Icc_self
  have hg_cont : ContinuousOn (fun t ↦ ⟪q₁ (η₁ t), q₂ (η₂ t)⟫_ℝ) (Set.Ioo 0 1) :=
    ((hq₁.comp hlip0.continuousOn hη₁_adm.mapsTo).inner
      (hq₂.comp hlip1.continuousOn hη₂_adm.mapsTo)).mono hsub01
  let U : Set ℝ := Set.Ioo (0 : ℝ) 1 ∩ (fun t ↦ ⟪q₁ (η₁ t), q₂ (η₂ t)⟫_ℝ) ⁻¹' Set.Iio 0
  have hUo : IsOpen U := hg_cont.isOpen_inter_preimage isOpen_Ioo isOpen_Iio
  have hU01 : U ⊆ Set.Ioo 0 1 := Set.inter_subset_left
  have h0_nU : (0 : ℝ) ∉ U := fun h ↦ (hU01 h).1.false
  have h1_nU : (1 : ℝ) ∉ U := fun h ↦ (hU01 h).2.false
  rcases lipschitzWith_of_monotone_step (L := 2) (fun x y hxy ↦ (surgeryTime_step hUo hU01 hxy).1)
    with ⟨hτ₁_mono, hτ₁_lip⟩
  rcases lipschitzWith_of_monotone_step (L := 2) (fun x y hxy ↦ (surgeryTime_step hUo hU01 hxy).2)
    with ⟨hτ₂_mono, hτ₂_lip⟩
  have hτ₁_maps : MapsTo (surgeryTime1 U) unitInterval01 unitInterval01 := fun t ht ↦
    mem_unitInterval01_iff.mpr ⟨(surgeryTime_of_notMem h0_nU).1 ▸ hτ₁_mono
      (mem_unitInterval01_iff.mp ht).1, (surgeryTime_of_notMem h1_nU).1 ▸ hτ₁_mono
      (mem_unitInterval01_iff.mp ht).2⟩
  have hτ₂_maps : MapsTo (surgeryTime2 U) unitInterval01 unitInterval01 := fun t ht ↦
    mem_unitInterval01_iff.mpr ⟨(surgeryTime_of_notMem h0_nU).2 ▸ hτ₂_mono
      (mem_unitInterval01_iff.mp ht).1, (surgeryTime_of_notMem h1_nU).2 ▸ hτ₂_mono
      (mem_unitInterval01_iff.mp ht).2⟩
  let φ₁ : ℝ → ℝ := η₁ ∘ surgeryTime1 U; let φ₂ : ℝ → ℝ := η₂ ∘ surgeryTime2 U
  have hφ₁_lip : LipschitzOnWith 6 φ₁ unitInterval01 := by
    convert hlip0.comp hτ₁_lip.lipschitzOnWith hτ₁_maps; norm_num
  have hφ₂_lip : LipschitzOnWith 6 φ₂ unitInterval01 := by
    convert hlip1.comp hτ₂_lip.lipschitzOnWith hτ₂_maps; norm_num
  have hφ₁_adm : IsAdmissibleReparam φ₁ := isAdmissibleReparam_of_lip_mono hφ₁_lip
    (hη₁_adm.monotoneOn.comp (hτ₁_mono.monotoneOn unitInterval01) hτ₁_maps)
    (by simp [φ₁, (surgeryTime_of_notMem h0_nU).1, η₁, (isAdmissibleReparam_iff.mp hη₁_adm).2.1])
    (by simp [φ₁, (surgeryTime_of_notMem h1_nU).1, η₁, (isAdmissibleReparam_iff.mp hη₁_adm).2.2.1])
  have hφ₂_adm : IsAdmissibleReparam φ₂ := isAdmissibleReparam_of_lip_mono hφ₂_lip
    (hη₂_adm.monotoneOn.comp (hτ₂_mono.monotoneOn unitInterval01) hτ₂_maps)
    (by simp [φ₂, (surgeryTime_of_notMem h0_nU).2, η₂, (isAdmissibleReparam_iff.mp hη₂_adm).2.1])
    (by simp [φ₂, (surgeryTime_of_notMem h1_nU).2, η₂, (isAdmissibleReparam_iff.mp hη₂_adm).2.2.1])
  have hη_act : srvConvexObjective q₁ q₂ η₁ η₂ = srvConvexObjective q₁ q₂ ψ₁ ψ₂ := by
    simpa [pathActionOn_def, srvConvexObjective_def] using hact
  let K : Set ℝ := Set.Icc (0 : ℝ) 1 \ U
  let B : Set ℝ :=
    {t ∈ U | compMid U t = t} ∪ {t ∈ K | ¬ (𝓝[K \ {t}] t).NeBot} ∪ {(0 : ℝ), 1}
  have hB_ae : ∀ᵐ t : ℝ, t ∉ B := compl_mem_ae_iff.mpr
    ((((countable_compMid_fixed hUo hU01).union (countable_isolated_set K)).union
      ((Set.countable_singleton (1 : ℝ)).insert (0 : ℝ))).measure_zero volume)
  have hd_φ₁ := (isAdmissibleReparam_iff.mp hφ₁_adm).1.ae_differentiableAt
  have hd_φ₂ := (isAdmissibleReparam_iff.mp hφ₂_adm).1.ae_differentiableAt
  have hd_η₁ := (isAdmissibleReparam_iff.mp hη₁_adm).1.ae_differentiableAt
  have hd_η₂ := (isAdmissibleReparam_iff.mp hη₂_adm).1.ae_differentiableAt
  have hae_eq : ∀ᵐ t : ℝ, t ∈ uIoc 0 1 →
      ⟪q₁ (φ₁ t), q₂ (φ₂ t)⟫_ℝ * Real.sqrt (deriv φ₁ t * deriv φ₂ t) =
        max ⟪q₁ (η₁ t), q₂ (η₂ t)⟫_ℝ 0 * Real.sqrt (deriv η₁ t * deriv η₂ t) ∧
      max ⟪q₁ (φ₁ t), q₂ (φ₂ t)⟫_ℝ 0 * Real.sqrt (deriv φ₁ t * deriv φ₂ t) =
        max ⟪q₁ (η₁ t), q₂ (η₂ t)⟫_ℝ 0 * Real.sqrt (deriv η₁ t * deriv η₂ t) := by
    filter_upwards [hB_ae, hd_φ₁, hd_φ₂, hd_η₁, hd_η₂] with t htB hdφ₁ hdφ₂ hdη₁ hdη₂ hmem
    have ht_uIcc : t ∈ uIcc 0 1 := uIoc_subset_uIcc hmem
    rw [uIoc_of_le zero_le_one] at hmem
    have ht_Ioo : t ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨hmem.1, lt_of_le_of_ne hmem.2 fun h1 ↦ htB (Or.inr (by simp [h1]))⟩
    by_cases htU : t ∈ U
    · have hmid_ne : compMid U t ≠ t := fun hm ↦ htB (Or.inl (Or.inl ⟨htU, hm⟩))
      rcases compLeft_Right_bounds hUo hU01 htU with ⟨_, hat, htb, _⟩
      have hsub := Ioo_compLeft_compRight_subset htU
      have hprod_zero : deriv φ₁ t * deriv φ₂ t = 0 := by
        rcases lt_or_gt_of_ne hmid_ne with hgt | hlt
        · have hev : φ₁ =ᶠ[𝓝 t] fun _ ↦ η₁ (compRight U t) := by
            filter_upwards [Ioo_mem_nhds hgt htb] with s hs
            rw [compMid, Set.mem_Ioo] at hs
            have hs_Ioo : s ∈ Set.Ioo (compLeft U t) (compRight U t) := ⟨by linarith, hs.2⟩
            rcases compLeft_Right_eq_of_mem_Ioo hUo hU01 htU hs_Ioo with ⟨ha, hb⟩
            change η₁ (surgeryTime1 U s) = η₁ (compRight U t)
            rw [(surgeryTime_of_mem (hsub hs_Ioo)).1, ha, hb, min_eq_right (by linarith)]
          rw [hev.deriv_eq, deriv_const, zero_mul]
        · have hev : φ₂ =ᶠ[𝓝 t] fun _ ↦ η₂ (compLeft U t) := by
            filter_upwards [Ioo_mem_nhds hat hlt] with s hs
            rw [compMid, Set.mem_Ioo] at hs
            have hs_Ioo : s ∈ Set.Ioo (compLeft U t) (compRight U t) := ⟨hs.1, by linarith⟩
            rcases compLeft_Right_eq_of_mem_Ioo hUo hU01 htU hs_Ioo with ⟨ha, hb⟩
            change η₂ (surgeryTime2 U s) = η₂ (compLeft U t)
            rw [(surgeryTime_of_mem (hsub hs_Ioo)).2, ha, hb, max_eq_left (by linarith)]
          rw [hev.deriv_eq, deriv_const, mul_zero]
      rw [hprod_zero, Real.sqrt_zero, mul_zero, mul_zero,
        max_eq_right (Set.mem_preimage.mp htU.2).le, zero_mul]
      exact ⟨rfl, rfl⟩
    · have htK : t ∈ K := ⟨⟨ht_Ioo.1.le, ht_Ioo.2.le⟩, htU⟩
      have hne_acc : (𝓝[K \ {t}] t).NeBot := by
        by_contra hnot; exact htB (Or.inl (Or.inr ⟨htK, hnot⟩))
      have heq₁ : EqOn φ₁ η₁ K := fun s hs ↦ by simp [φ₁, (surgeryTime_of_notMem hs.2).1]
      have heq₂ : EqOn φ₂ η₂ K := fun s hs ↦ by simp [φ₂, (surgeryTime_of_notMem hs.2).2]
      rw [heq₁ htK, heq₂ htK,
        deriv_eq_of_eqOn_accPt heq₁ htK hne_acc (hdφ₁ ht_uIcc) (hdη₁ ht_uIcc),
        deriv_eq_of_eqOn_accPt heq₂ htK hne_acc (hdφ₂ ht_uIcc) (hdη₂ ht_uIcc),
        max_eq_left (le_of_not_gt fun hlt ↦ htU ⟨ht_Ioo, hlt⟩)]
      exact ⟨rfl, rfl⟩
  refine ⟨φ₁, φ₂, hφ₁_adm, hφ₂_adm, hφ₁_lip, hφ₂_lip, ?_, ?_⟩
  · rw [srvObjective_def, ← hη_act, srvConvexObjective_def]
    exact intervalIntegral.integral_congr_ae (hae_eq.mono fun t ht hm ↦ (ht hm).1)
  · rw [srvConvexObjective_def, ← hη_act, srvConvexObjective_def]
    exact intervalIntegral.integral_congr_ae (hae_eq.mono fun t ht hm ↦ (ht hm).2)

/-- Existence of a $6$-Lipschitz pair $(\varphi_1, \varphi_2) \in \Phi^2$ simultaneously
maximising `srvObjective` and `srvConvexObjective` with value `u(1, 1)`. -/
theorem exists_admissibleReparam_maximizer_srvObjective {d : ℕ}
    {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)} (hc₁ : IsC1Immersion d c₁) (hc₂ : IsC1Immersion d c₂) :
    ∃ φ₁ φ₂ : ℝ → ℝ, IsAdmissibleReparam φ₁ ∧ IsAdmissibleReparam φ₂ ∧
      LipschitzOnWith 6 φ₁ unitInterval01 ∧ LipschitzOnWith 6 φ₂ unitInterval01 ∧
      srvObjective (srvt c₁) (srvt c₂) φ₁ φ₂ =
        valueFunction (srvConvexForcing c₁ c₂) (vec2 1 1) ∧
      srvConvexObjective (srvt c₁) (srvt c₂) φ₁ φ₂ =
        valueFunction (srvConvexForcing c₁ c₂) (vec2 1 1) ∧
      (∀ ψ₁ ψ₂ : ℝ → ℝ, IsAdmissibleReparam ψ₁ → IsAdmissibleReparam ψ₂ →
        srvObjective (srvt c₁) (srvt c₂) ψ₁ ψ₂ ≤ srvObjective (srvt c₁) (srvt c₂) φ₁ φ₂) ∧
      (∀ ψ₁ ψ₂ : ℝ → ℝ, IsAdmissibleReparam ψ₁ → IsAdmissibleReparam ψ₂ →
        srvConvexObjective (srvt c₁) (srvt c₂) ψ₁ ψ₂ ≤
          srvConvexObjective (srvt c₁) (srvt c₂) φ₁ φ₂) := by
  obtain ⟨ψ₁, ψ₂, hψ₁, hψ₂, _, _, hval_ψ, hmax_ψ⟩ :=
    exists_admissibleReparam_maximizer_srvConvexObjective hc₁ hc₂
  obtain ⟨φ₁, φ₂, hφ₁, hφ₂, hlip₁, hlip₂, heq_J, heq_Jc⟩ :=
    exists_admissibleReparam_srvObjective_eq_srvConvexObjective
      (continuousOn_srvt hc₁) (continuousOn_srvt hc₂) hψ₁ hψ₂
  exact ⟨φ₁, φ₂, hφ₁, hφ₂, hlip₁, hlip₂, heq_J.trans hval_ψ, heq_Jc.trans hval_ψ,
    fun η₁ η₂ hη₁ hη₂ ↦ heq_J.symm ▸ (srvObjective_le_srvConvexObjective (continuousOn_srvt hc₁)
      (continuousOn_srvt hc₂) hη₁ hη₂).trans (hmax_ψ η₁ η₂ hη₁ hη₂),
    fun η₁ η₂ hη₁ hη₂ ↦ heq_Jc.symm ▸ hmax_ψ η₁ η₂ hη₁ hη₂⟩

/-- Equality between $\sup_{\Phi^2} J$ and `valueFunction (srvConvexForcing c₁ c₂) (vec2 1 1)`. -/
theorem sSup_srvObjective_eq_valueFunction {d : ℕ} {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc₁ : IsC1Immersion d c₁) (hc₂ : IsC1Immersion d c₂) :
    sSup {r : ℝ | ∃ φ₁ φ₂ : ℝ → ℝ, IsAdmissibleReparam φ₁ ∧ IsAdmissibleReparam φ₂ ∧
      r = srvObjective (srvt c₁) (srvt c₂) φ₁ φ₂} =
      valueFunction (srvConvexForcing c₁ c₂) (vec2 1 1) := by
  obtain ⟨φ₁, φ₂, hφ₁, hφ₂, _, _, hJ, _, hmax_J, _⟩ :=
    exists_admissibleReparam_maximizer_srvObjective hc₁ hc₂
  exact IsGreatest.csSup_eq ⟨⟨φ₁, φ₂, hφ₁, hφ₂, hJ.symm⟩, by
    rintro _ ⟨η₁, η₂, hη₁, hη₂, rfl⟩; exact hJ ▸ hmax_J η₁ η₂ hη₁ hη₂⟩

/-- Equality of suprema of `srvObjective` and `srvConvexObjective` over $\Phi^2$ for $C^1$
immersions. -/
theorem sSup_srvObjective_eq_sSup_srvConvexObjective {d : ℕ}
    {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)} (hc₁ : IsC1Immersion d c₁) (hc₂ : IsC1Immersion d c₂) :
    sSup {r : ℝ | ∃ φ₁ φ₂ : ℝ → ℝ, IsAdmissibleReparam φ₁ ∧ IsAdmissibleReparam φ₂ ∧
      r = srvObjective (srvt c₁) (srvt c₂) φ₁ φ₂} =
    sSup {r : ℝ | ∃ φ₁ φ₂ : ℝ → ℝ, IsAdmissibleReparam φ₁ ∧ IsAdmissibleReparam φ₂ ∧
      r = srvConvexObjective (srvt c₁) (srvt c₂) φ₁ φ₂} := by
  rw [sSup_srvObjective_eq_valueFunction hc₁ hc₂, sSup_srvConvexObjective_eq_valueFunction]

/-- Representation $\mathrm{dist}^{\mathcal{S}}([c_1], [c_2]) = \arccos(u(1, 1))$ of the shape
distance via the stationary value function at $(1, 1)$. -/
theorem shapeDistCurves_eq_arccos_valueFunction {d : ℕ} {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc₁ : IsC1Immersion d c₁) (hc₂ : IsC1Immersion d c₂) :
    shapeDistCurves c₁ c₂ = Real.arccos (valueFunction (srvConvexForcing c₁ c₂) (vec2 1 1)) := by
  rw [shapeDistCurves_eq_arccos_sSup_srvObjective hc₁ hc₂,
    sSup_srvObjective_eq_valueFunction hc₁ hc₂]

/-- Bruveris attainment theorem: for any $C^1$ immersions $c_1, c_2$, there exist relaxed
$(\varphi_1, \varphi_2) \in \Phi^2$ with `srvDist (c₁ ∘ φ₁) (c₂ ∘ φ₂) = shapeDistCurves c₁ c₂`. -/
theorem exists_admissibleReparam_srvDist_eq_shapeDistCurves {d : ℕ}
    {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)} (hc₁ : IsC1Immersion d c₁) (hc₂ : IsC1Immersion d c₂) :
    ∃ φ₁ φ₂ : ℝ → ℝ, IsAdmissibleReparam φ₁ ∧ IsAdmissibleReparam φ₂ ∧
      srvDist (c₁ ∘ φ₁) (c₂ ∘ φ₂) = shapeDistCurves c₁ c₂ := by
  obtain ⟨φ₁, φ₂, hφ₁, hφ₂, _, _, hJ, _, _, _⟩ :=
    exists_admissibleReparam_maximizer_srvObjective hc₁ hc₂
  exact ⟨φ₁, φ₂, hφ₁, hφ₂, by rw [srvDist_comp_admissibleReparam hc₁ hc₂ hφ₁ hφ₂, hJ,
    shapeDistCurves_eq_arccos_valueFunction hc₁ hc₂]⟩

/-- Every maximiser of `srvObjective` over $\Phi^2$ also maximises `srvConvexObjective` over
$\Phi^2$ and attains `valueFunction (srvConvexForcing c₁ c₂) (vec2 1 1)`. -/
theorem isMaximizer_srvConvexObjective_of_srvObjective {d : ℕ}
    {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)} (hc₁ : IsC1Immersion d c₁) (hc₂ : IsC1Immersion d c₂)
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : IsAdmissibleReparam φ₁) (hφ₂ : IsAdmissibleReparam φ₂)
    (hmax : ∀ ψ₁ ψ₂ : ℝ → ℝ, IsAdmissibleReparam ψ₁ → IsAdmissibleReparam ψ₂ →
      srvObjective (srvt c₁) (srvt c₂) ψ₁ ψ₂ ≤ srvObjective (srvt c₁) (srvt c₂) φ₁ φ₂) :
    srvObjective (srvt c₁) (srvt c₂) φ₁ φ₂ =
        valueFunction (srvConvexForcing c₁ c₂) (vec2 1 1) ∧
      srvConvexObjective (srvt c₁) (srvt c₂) φ₁ φ₂ =
        valueFunction (srvConvexForcing c₁ c₂) (vec2 1 1) ∧
      ∀ ψ₁ ψ₂ : ℝ → ℝ, IsAdmissibleReparam ψ₁ → IsAdmissibleReparam ψ₂ →
        srvConvexObjective (srvt c₁) (srvt c₂) ψ₁ ψ₂ ≤
          srvConvexObjective (srvt c₁) (srvt c₂) φ₁ φ₂ := by
  obtain ⟨φ₁₀, φ₂₀, hφ₁₀, hφ₂₀, _, _, hJ₀, hJc₀, _, hmax_c₀⟩ :=
    exists_admissibleReparam_maximizer_srvObjective hc₁ hc₂
  have hle₁ := hmax φ₁₀ φ₂₀ hφ₁₀ hφ₂₀
  have hle₂ := srvObjective_le_srvConvexObjective (continuousOn_srvt hc₁) (continuousOn_srvt hc₂)
    hφ₁ hφ₂
  have hle₃ := hmax_c₀ φ₁ φ₂ hφ₁ hφ₂
  have hJc_eq : srvConvexObjective (srvt c₁) (srvt c₂) φ₁ φ₂ =
      valueFunction (srvConvexForcing c₁ c₂) (vec2 1 1) := by linarith
  exact ⟨by linarith, hJc_eq, fun ψ₁ ψ₂ hψ₁ hψ₂ ↦ hJc_eq.symm ▸ hJc₀ ▸ hmax_c₀ ψ₁ ψ₂ hψ₁ hψ₂⟩

/-- Necessary and sufficient condition for a maximiser $(\varphi_1, \varphi_2) \in \Phi^2$ of
`srvConvexObjective` to maximise `srvObjective`: a.e. on $[0, 1]$,
$\langle Q(c_1)(\varphi_1(t)), Q(c_2)(\varphi_2(t))\rangle < 0 \implies
\varphi_1'(t)\varphi_2'(t) = 0$. -/
theorem maximizer_srvObjective_iff_ae_zero_of_maximizer_srvConvexObjective {d : ℕ}
    {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)} (hc₁ : IsC1Immersion d c₁) (hc₂ : IsC1Immersion d c₂)
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : IsAdmissibleReparam φ₁) (hφ₂ : IsAdmissibleReparam φ₂)
    (hmax_c : ∀ ψ₁ ψ₂ : ℝ → ℝ, IsAdmissibleReparam ψ₁ → IsAdmissibleReparam ψ₂ →
      srvConvexObjective (srvt c₁) (srvt c₂) ψ₁ ψ₂ ≤
        srvConvexObjective (srvt c₁) (srvt c₂) φ₁ φ₂) :
    (∀ ψ₁ ψ₂ : ℝ → ℝ, IsAdmissibleReparam ψ₁ → IsAdmissibleReparam ψ₂ →
        srvObjective (srvt c₁) (srvt c₂) ψ₁ ψ₂ ≤ srvObjective (srvt c₁) (srvt c₂) φ₁ φ₂) ↔
      (∀ᵐ t ∂volume.restrict unitInterval01,
        ⟪srvt c₁ (φ₁ t), srvt c₂ (φ₂ t)⟫_ℝ < 0 → deriv φ₁ t * deriv φ₂ t = 0) := by
  have hq₁ := continuousOn_srvt hc₁; have hq₂ := continuousOn_srvt hc₂
  let Δ : ℝ → ℝ := fun t ↦
    (max ⟪srvt c₁ (φ₁ t), srvt c₂ (φ₂ t)⟫_ℝ 0 - ⟪srvt c₁ (φ₁ t), srvt c₂ (φ₂ t)⟫_ℝ) *
      Real.sqrt (deriv φ₁ t * deriv φ₂ t)
  have hΔ_nn : ∀ t, 0 ≤ Δ t := fun t ↦
    mul_nonneg (sub_nonneg.mpr (le_max_left _ _)) (Real.sqrt_nonneg _)
  have hi_c := intervalIntegrable_srvConvexObjective hq₁ hq₂ hφ₁ hφ₂
  have hi_j := intervalIntegrable_srvObjective hq₁ hq₂ hφ₁ hφ₂
  have hi_Δ : IntervalIntegrable Δ volume 0 1 := (hi_c.sub hi_j).congr fun t _ ↦ by dsimp [Δ]; ring
  have hdiff_eq : srvConvexObjective (srvt c₁) (srvt c₂) φ₁ φ₂ -
      srvObjective (srvt c₁) (srvt c₂) φ₁ φ₂ = ∫ t in (0 : ℝ)..1, Δ t := by
    rw [srvConvexObjective_def, srvObjective_def, ← intervalIntegral.integral_sub hi_c hi_j]
    exact intervalIntegral.integral_congr fun t _ ↦ by dsimp [Δ]; ring
  have hmeas_eq : volume.restrict (Set.Ioc (0 : ℝ) 1 ∪ Set.Ioc 1 0) =
      volume.restrict unitInterval01 := by
    rw [Set.Ioc_eq_empty (by norm_num : ¬ (1 : ℝ) < 0), Set.union_empty, unitInterval01_def]
    exact Measure.restrict_congr_set Ioc_ae_eq_Icc
  obtain ⟨φ₁₀, φ₂₀, hφ₁₀, hφ₂₀, _, _, hJ₀, hJc₀, _, hmax_c₀⟩ :=
    exists_admissibleReparam_maximizer_srvObjective hc₁ hc₂
  refine ⟨fun hm ↦ ?_, fun hae ↦ ?_⟩
  · have hΔ_int_nn : 0 ≤ ∫ t in (0 : ℝ)..1, Δ t :=
      intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ hΔ_nn t
    have hae0 := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall hΔ_nn) hi_Δ).mp (by
      linarith [hm φ₁₀ φ₂₀ hφ₁₀ hφ₂₀, hmax_c₀ φ₁ φ₂ hφ₁ hφ₂, hJ₀, hJc₀, hdiff_eq])
    rw [hmeas_eq] at hae0
    filter_upwards [hae0, (isAdmissibleReparam_iff.mp hφ₁).2.2.2,
      (isAdmissibleReparam_iff.mp hφ₂).2.2.2] with t ht0 hd₁ hd₂ hneg
    rcases mul_eq_zero.mp ht0 with h1 | h2
    · rw [max_eq_right hneg.le, zero_sub] at h1; linarith
    · exact (Real.sqrt_eq_zero (mul_nonneg hd₁ hd₂)).mp h2
  · have hae0 : Δ =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1 ∪ Set.Ioc 1 0)] 0 := by
      rw [hmeas_eq]; filter_upwards [hae] with t ht; change Δ t = 0; dsimp [Δ]
      by_cases hneg : ⟪srvt c₁ (φ₁ t), srvt c₂ (φ₂ t)⟫_ℝ < 0
      · rw [ht hneg, Real.sqrt_zero, mul_zero]
      · rw [max_eq_left (le_of_not_gt hneg), sub_self, zero_mul]
    have hint0 : ∫ t in (0 : ℝ)..1, Δ t = 0 :=
      (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall hΔ_nn) hi_Δ).mpr hae0
    have heq_J : srvObjective (srvt c₁) (srvt c₂) φ₁ φ₂ =
        srvConvexObjective (srvt c₁) (srvt c₂) φ₁ φ₂ := by linarith
    intro ψ₁ ψ₂ hψ₁ hψ₂
    exact (srvObjective_le_srvConvexObjective hq₁ hq₂ hψ₁ hψ₂).trans
      ((hmax_c ψ₁ ψ₂ hψ₁ hψ₂).trans_eq heq_J.symm)

/-- Sharpness witness for $J_c$-maximisers: for opposite unit-speed immersions
$c_1(t) = (t, 0)$ and $c_2(t) = (-t, 0)$ in $\mathbb{R}^2$, $(\mathrm{id}, \mathrm{id}) \in \Phi^2$
maximises `srvConvexObjective` with value $0$, whereas
`srvObjective (srvt c₁) (srvt c₂) id id = -1 < 0`. -/
theorem exists_maximizer_srvConvexObjective_not_srvObjective :
    ∃ c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin 2), IsC1Immersion 2 c₁ ∧ IsC1Immersion 2 c₂ ∧
      (∀ ψ₁ ψ₂ : ℝ → ℝ, IsAdmissibleReparam ψ₁ → IsAdmissibleReparam ψ₂ →
        srvConvexObjective (srvt c₁) (srvt c₂) ψ₁ ψ₂ ≤
          srvConvexObjective (srvt c₁) (srvt c₂) id id) ∧
      srvConvexObjective (srvt c₁) (srvt c₂) id id = 0 ∧
      srvObjective (srvt c₁) (srvt c₂) id id = -1 ∧
      ¬ (∀ ψ₁ ψ₂ : ℝ → ℝ, IsAdmissibleReparam ψ₁ → IsAdmissibleReparam ψ₂ →
          srvObjective (srvt c₁) (srvt c₂) ψ₁ ψ₂ ≤ srvObjective (srvt c₁) (srvt c₂) id id) := by
  have hline : ∀ a : ℝ, ‖vec2 a 0‖ = 1 → IsC1Immersion 2 (fun t ↦ vec2 (a * t) 0) ∧
      ∀ s ∈ unitInterval01, srvt (fun t ↦ vec2 (a * t) 0) s = vec2 a 0 := fun a hn ↦ by
    rcases srvt_invSrvt (q := fun _ ↦ vec2 a 0) continuous_const.continuousOn
      (fun _ _ h ↦ by have := congrArg norm h; simp [hn] at this) (by simp [hn]) with ⟨hc, hq⟩
    have heq : EqOn (invSrvt fun _ ↦ vec2 a 0) (fun t ↦ vec2 (a * t) 0) unitInterval01 :=
      fun t _ ↦ by
        rw [invSrvt_def]; simp only [hn, one_smul, intervalIntegral.integral_const, sub_zero]
        ext i; fin_cases i <;> simp [mul_comm]
    exact ⟨hc.congr heq, fun s hs ↦ (srvt_congr heq hs).symm.trans (hq s hs)⟩
  rcases hline 1 (by simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]) with ⟨hc₁, hq₁⟩
  rcases hline (-1) (by simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]) with ⟨hc₂, hq₂⟩
  let c₁ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ vec2 (1 * t) 0
  let c₂ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ vec2 ((-1) * t) 0
  have hinner_neg : ∀ s₁ ∈ unitInterval01, ∀ s₂ ∈ unitInterval01,
      ⟪srvt c₁ s₁, srvt c₂ s₂⟫_ℝ = -1 := fun s₁ hs₁ s₂ hs₂ ↦ by
    rw [hq₁ s₁ hs₁, hq₂ s₂ hs₂, PiLp.inner_apply, Fin.sum_univ_two]; simp
  have hJc_zero : ∀ ψ₁ ψ₂ : ℝ → ℝ, IsAdmissibleReparam ψ₁ → IsAdmissibleReparam ψ₂ →
      srvConvexObjective (srvt c₁) (srvt c₂) ψ₁ ψ₂ = 0 := fun ψ₁ ψ₂ hψ₁ hψ₂ ↦ by
    rw [srvConvexObjective_def]
    refine (intervalIntegral.integral_congr (g := fun _ ↦ 0) fun t ht ↦ ?_).trans
      intervalIntegral.integral_zero
    have htu : t ∈ unitInterval01 := by simpa [uIcc_of_le zero_le_one, unitInterval01_def] using ht
    rw [hinner_neg (ψ₁ t) (hψ₁.mapsTo htu) (ψ₂ t) (hψ₂.mapsTo htu), max_eq_right (by norm_num),
      zero_mul]
  have hJ_id : srvObjective (srvt c₁) (srvt c₂) id id = -1 := by
    rw [srvObjective_def]
    refine (intervalIntegral.integral_congr (g := fun _ ↦ (-1 : ℝ)) fun t ht ↦ ?_).trans
      (by norm_num)
    have htu : t ∈ unitInterval01 := by simpa [uIcc_of_le zero_le_one, unitInterval01_def] using ht
    simp [hinner_neg t htu t htu]
  refine ⟨c₁, c₂, hc₁, hc₂, fun ψ₁ ψ₂ hψ₁ hψ₂ ↦ by
      rw [hJc_zero ψ₁ ψ₂ hψ₁ hψ₂, hJc_zero id id isAdmissibleReparam_id isAdmissibleReparam_id],
    hJc_zero id id isAdmissibleReparam_id isAdmissibleReparam_id, hJ_id, fun hmax_j ↦ ?_⟩
  obtain ⟨φ₁, φ₂, hφ₁, hφ₂, _, _, heq_j, _⟩ :=
    exists_admissibleReparam_srvObjective_eq_srvConvexObjective
      (continuousOn_srvt hc₁) (continuousOn_srvt hc₂) isAdmissibleReparam_id isAdmissibleReparam_id
  have hle := hmax_j φ₁ φ₂ hφ₁ hφ₂
  rw [heq_j, hJc_zero id id isAdmissibleReparam_id isAdmissibleReparam_id, hJ_id] at hle; linarith

/-! ### Part 3: Möbius Test Problem -/

/-- First Möbius test reparametrisation $\psi_1(t) = 3t / (1 + 2t)$ on $[0, 1]$. -/
def mobiusReparam1 (t : ℝ) : ℝ := 3 * t / (1 + 2 * t)
/-- Definitional unfolding of `mobiusReparam1`. -/
theorem mobiusReparam1_def : mobiusReparam1 = fun t ↦ 3 * t / (1 + 2 * t) := by rfl
@[simp] theorem mobiusReparam1_apply (t : ℝ) : mobiusReparam1 t = 3 * t / (1 + 2 * t) := by rfl
/-- Second Möbius test reparametrisation $\psi_2(t) = t / (3 - 2t)$ on $[0, 1]$. -/
def mobiusReparam2 (t : ℝ) : ℝ := t / (3 - 2 * t)
/-- Definitional unfolding of `mobiusReparam2`. -/
theorem mobiusReparam2_def : mobiusReparam2 = fun t ↦ t / (3 - 2 * t) := by rfl
@[simp] theorem mobiusReparam2_apply (t : ℝ) : mobiusReparam2 t = t / (3 - 2 * t) := by rfl

private lemma isPosDiffeo01_ratLinear {a b c : ℝ} (habc : a = b + c) (hb : 0 < b)
    (hbc : 0 < b + c) : IsPosDiffeo01 (fun t ↦ a * t / (b + c * t)) := by
  have hden : ∀ t ∈ unitInterval01, 0 < b + c * t := fun t ht ↦ by
    rcases mem_unitInterval01_iff.mp ht with ⟨h0, h1⟩
    have hconv : b + c * t = (1 - t) * b + t * (b + c) := by ring
    rcases h0.eq_or_lt with rfl | ht_pos
    · simpa using hb
    · rw [hconv]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hb.le) (mul_pos ht_pos hbc)
  refine isPosDiffeo01_iff.mpr ⟨?_, by simp, by simp [habc, div_self hbc.ne'], fun t ht ↦ ?_⟩
  · exact (contDiffOn_const.mul contDiffOn_id).div
      (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)) fun x hx ↦ (hden x hx).ne'
  · have hhd : HasDerivAt (fun x ↦ a * x / (b + c * x)) (a * b / (b + c * t) ^ 2) t := by
      convert ((hasDerivAt_id' t).const_mul a).div
        (((hasDerivAt_id' t).const_mul c).const_add b) (hden t ht).ne' using 1; ring
    rw [hhd.hasDerivWithinAt.derivWithin (uniqueDiffOn_unitInterval01 t ht)]
    exact div_pos (mul_pos (habc.symm ▸ hbc) hb) (sq_pos_of_pos (hden t ht))

/-- `mobiusReparam1` is a smooth orientation-preserving diffeomorphism of $[0, 1]$. -/
theorem isPosDiffeo01_mobiusReparam1 : IsPosDiffeo01 mobiusReparam1 :=
  mobiusReparam1_def ▸ isPosDiffeo01_ratLinear (by norm_num) (by norm_num) (by norm_num)

/-- `mobiusReparam2` is a smooth orientation-preserving diffeomorphism of $[0, 1]$. -/
theorem isPosDiffeo01_mobiusReparam2 : IsPosDiffeo01 mobiusReparam2 := by
  have h := isPosDiffeo01_ratLinear (a := 1) (b := 3) (c := -2) (by norm_num) (by norm_num)
    (by norm_num)
  have heq : (fun t : ℝ ↦ (1 : ℝ) * t / (3 + (-2) * t)) = mobiusReparam2 :=
    funext fun t ↦ by rw [mobiusReparam2_apply]; ring
  exact heq ▸ h

/-- `mobiusReparam1` is a left inverse to `mobiusReparam2` on $[0, 1]$. -/
theorem mobiusReparam1_comp_mobiusReparam2 {t : ℝ} (ht : t ∈ unitInterval01) :
    mobiusReparam1 (mobiusReparam2 t) = t := by
  have hden1 : 3 - 2 * t ≠ 0 := by linarith [(mem_unitInterval01_iff.mp ht).2]
  have heq : 1 + 2 * (t / (3 - 2 * t)) = 3 / (3 - 2 * t) := by field_simp [hden1]; ring
  rw [mobiusReparam1_apply, mobiusReparam2_apply, heq, ← mul_div_assoc,
    div_div_div_cancel_right₀ hden1, mul_div_cancel_left₀ t three_ne_zero]

/-- `mobiusReparam2` is a left inverse to `mobiusReparam1` on $[0, 1]$. -/
theorem mobiusReparam2_comp_mobiusReparam1 {t : ℝ} (ht : t ∈ unitInterval01) :
    mobiusReparam2 (mobiusReparam1 t) = t := by
  have hden1 : 1 + 2 * t ≠ 0 := by linarith [(mem_unitInterval01_iff.mp ht).1]
  have heq : 3 - 2 * (3 * t / (1 + 2 * t)) = 3 / (1 + 2 * t) := by field_simp [hden1]; ring
  rw [mobiusReparam2_apply, mobiusReparam1_apply, heq, div_div_div_cancel_right₀ hden1,
    mul_div_cancel_left₀ t three_ne_zero]

/-- In the Möbius test problem $c_1 = c_0 \circ \psi_1$, $c_2 = c_0 \circ \psi_2$, the inverse pair
$(\psi_2, \psi_1)$ achieves `srvObjective = 1`. -/
theorem srvObjective_mobiusTestProblem {d : ℕ} {c₀ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc₀ : IsC1Immersion d c₀) :
    srvObjective (srvt (c₀ ∘ mobiusReparam1)) (srvt (c₀ ∘ mobiusReparam2))
      mobiusReparam2 mobiusReparam1 = 1 :=
  (srvInner_comp_admissibleReparam (hc₀.comp_posDiffeo01 isPosDiffeo01_mobiusReparam1)
    (hc₀.comp_posDiffeo01 isPosDiffeo01_mobiusReparam2)
    isPosDiffeo01_mobiusReparam2.isAdmissibleReparam
    isPosDiffeo01_mobiusReparam1.isAdmissibleReparam).symm.trans
    ((srvInner_congr (fun _ ht ↦ congrArg c₀ (mobiusReparam1_comp_mobiusReparam2 ht))
      (fun _ ht ↦ congrArg c₀ (mobiusReparam2_comp_mobiusReparam1 ht))).trans (srvInner_self hc₀))

/-- In the Möbius test problem, the stationary value function at $(1, 1)$ equals $1$. -/
theorem valueFunction_mobiusTestProblem {d : ℕ} {c₀ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc₀ : IsC1Immersion d c₀) :
    valueFunction (srvConvexForcing (c₀ ∘ mobiusReparam1) (c₀ ∘ mobiusReparam2))
      (vec2 1 1) = 1 := by
  have hc₁ := hc₀.comp_posDiffeo01 isPosDiffeo01_mobiusReparam1
  have hc₂ := hc₀.comp_posDiffeo01 isPosDiffeo01_mobiusReparam2
  obtain ⟨φ₁, φ₂, hφ₁, hφ₂, _, _, hval, _, hmax, _⟩ :=
    exists_admissibleReparam_maximizer_srvObjective hc₁ hc₂
  refine le_antisymm
    (hval ▸ (abs_le.mp (abs_srvObjective_le_one (continuousOn_srvt hc₁) (continuousOn_srvt hc₂)
      (srvt_l2_norm_sq hc₁) (srvt_l2_norm_sq hc₂) hφ₁ hφ₂)).2) ?_
  rw [← hval, ← srvObjective_mobiusTestProblem hc₀]
  exact hmax mobiusReparam2 mobiusReparam1
    isPosDiffeo01_mobiusReparam2.isAdmissibleReparam
    isPosDiffeo01_mobiusReparam1.isAdmissibleReparam

/-- In the Möbius test problem, the shape space geodesic distance between $c_1$ and $c_2$
vanishes. -/
theorem shapeDistCurves_mobiusTestProblem {d : ℕ} {c₀ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc₀ : IsC1Immersion d c₀) :
    shapeDistCurves (c₀ ∘ mobiusReparam1) (c₀ ∘ mobiusReparam2) = 0 := by
  rw [shapeDistCurves_eq_arccos_valueFunction (hc₀.comp_posDiffeo01 isPosDiffeo01_mobiusReparam1)
    (hc₀.comp_posDiffeo01 isPosDiffeo01_mobiusReparam2),
    valueFunction_mobiusTestProblem hc₀, Real.arccos_one]

private lemma preShapeEquiv_of_eqOn {d : ℕ} {f g h : ℝ → EuclideanSpace ℝ (Fin d)}
    (heq : EqOn f g unitInterval01) (hp : PreShapeEquiv g h) : PreShapeEquiv f h := by
  rcases preShapeEquiv_iff.mp hp with ⟨lam, b, hlam, hfg⟩
  exact preShapeEquiv_iff.mpr ⟨lam, b, hlam, fun t ht ↦ by rw [heq ht, hfg t ht]⟩

private lemma preShapeGeodesicCurve_of_eqOn {d : ℕ} {γ₁ γ₂ c : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc : IsC1Immersion d c) (h₁ : EqOn γ₁ c unitInterval01) (h₂ : EqOn γ₂ c unitInterval01)
    (τ : ℝ) :
    EqOn (preShapeGeodesicCurve γ₁ γ₂ τ) (invSrvt (srvt c)) unitInterval01 ∧
      PreShapeEquiv (preShapeGeodesicCurve γ₁ γ₂ τ) c := by
  have hdist0 : srvDist γ₁ γ₂ = 0 := by rw [srvDist_congr h₁ h₂, srvDist_self hc]
  have heq : EqOn (preShapeGeodesicCurve γ₁ γ₂ τ) (invSrvt (srvt c)) unitInterval01 :=
    fun t ht ↦ by
      have ht' := mem_unitInterval01_iff.mp ht
      rw [preShapeGeodesicCurve_def, hdist0, invSrvt_def, invSrvt_def]
      refine intervalIntegral.integral_congr ?_; rw [uIcc_of_le ht'.1]; intro s hs
      have hsu : s ∈ unitInterval01 := mem_unitInterval01_iff.mpr ⟨hs.1, hs.2.trans ht'.2⟩
      simp only [slerpWeight_def, Real.sin_zero, ↓reduceIte, srvt_congr h₁ hsu,
        srvt_congr h₂ hsu, ← add_smul, sub_add_cancel, one_smul]
  exact ⟨heq, preShapeEquiv_of_eqOn heq (preShapeEquiv_invSrvt_srvt hc)⟩

private lemma shapeGeodesicCurve_of_eqOn {d : ℕ} {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    {φ : ℝ → ℝ} (hc₁ : IsC1Immersion d c₁) (hc₂ : IsC1Immersion d c₂) (hφ : IsPosDiffeo01 φ)
    (heq : EqOn (c₁ ∘ φ) c₂ unitInterval01) (τ : ℝ) :
    srvDist (c₁ ∘ φ) c₂ = 0 ∧
      EqOn (shapeGeodesicCurve c₁ c₂ φ τ) (invSrvt (srvt c₂)) unitInterval01 ∧
      PreShapeEquiv (shapeGeodesicCurve c₁ c₂ φ τ) c₂ := by
  have hsrv0 : srvDist (c₁ ∘ φ) c₂ = 0 := by
    rw [srvDist_congr heq (fun _ _ ↦ rfl), srvDist_self hc₂]
  have hsd0 : shapeDistCurves c₁ c₂ = 0 := le_antisymm
    ((shapeDistCurves_le_srvDist _ _ hφ isPosDiffeo01_id).trans hsrv0.le)
    (shapeDistCurves_nonneg _ _)
  have heq_pre := shapeGeodesicCurve_eq_preShapeGeodesicCurve hc₁ hφ (hsrv0.trans hsd0.symm) τ
  rcases preShapeGeodesicCurve_of_eqOn hc₂ heq (fun _ _ ↦ rfl) τ with ⟨heq_geo, hpre⟩
  exact ⟨hsrv0, heq_pre.trans heq_geo, preShapeEquiv_of_eqOn heq_pre hpre⟩

/-- Registering $c_1 = c_0 \circ \psi_1$ to $c_0$ via $\varphi_{\mathrm{opt}} = \psi_2$ (and
equivalently registering $((c_0 \circ \psi_1) \circ \psi_2, (c_0 \circ \psi_2) \circ \psi_1)$)
gives geodesics independent of $\tau$ on $[0, 1]$ and `PreShapeEquiv` to $c_0$. -/
theorem preShapeEquiv_mobius_shapeGeodesicCurve_base {d : ℕ} {c₀ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc₀ : IsC1Immersion d c₀) (τ : ℝ) :
    EqOn (shapeGeodesicCurve (c₀ ∘ mobiusReparam1) c₀ mobiusReparam2 τ)
        (invSrvt (srvt c₀)) unitInterval01 ∧
      PreShapeEquiv (shapeGeodesicCurve (c₀ ∘ mobiusReparam1) c₀ mobiusReparam2 τ) c₀ ∧
      PreShapeEquiv (preShapeGeodesicCurve ((c₀ ∘ mobiusReparam1) ∘ mobiusReparam2)
        ((c₀ ∘ mobiusReparam2) ∘ mobiusReparam1) τ) c₀ := by
  rcases (shapeGeodesicCurve_of_eqOn (hc₀.comp_posDiffeo01 isPosDiffeo01_mobiusReparam1) hc₀
      isPosDiffeo01_mobiusReparam2
      (fun _ ht ↦ congrArg c₀ (mobiusReparam1_comp_mobiusReparam2 ht)) τ).2 with ⟨heq, hpre⟩
  exact ⟨heq, hpre, (preShapeGeodesicCurve_of_eqOn hc₀
    (fun _ ht ↦ congrArg c₀ (mobiusReparam1_comp_mobiusReparam2 ht))
    (fun _ ht ↦ congrArg c₀ (mobiusReparam2_comp_mobiusReparam1 ht)) τ).2⟩

/-- In the Möbius test problem $c_1 = c_0 \circ \psi_1$, $c_2 = c_0 \circ \psi_2$, the single
diffeomorphism $\varphi_{\mathrm{opt}} = \psi_2 \circ \psi_2$ attains `shapeDistCurves c₁ c₂ = 0`,
and `shapeGeodesicCurve c₁ c₂ (mobiusReparam2 ∘ mobiusReparam2) τ` is constant in $\tau$ on
$[0, 1]$, `PreShapeEquiv` to $c_2$, and `ShapeEquiv` to $c_0$. -/
theorem preShapeEquiv_mobius_shapeGeodesicCurve {d : ℕ} {c₀ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc₀ : IsC1Immersion d c₀) (τ : ℝ) :
    srvDist ((c₀ ∘ mobiusReparam1) ∘ (mobiusReparam2 ∘ mobiusReparam2))
        (c₀ ∘ mobiusReparam2) = 0 ∧
      EqOn (shapeGeodesicCurve (c₀ ∘ mobiusReparam1) (c₀ ∘ mobiusReparam2)
          (mobiusReparam2 ∘ mobiusReparam2) τ)
        (invSrvt (srvt (c₀ ∘ mobiusReparam2))) unitInterval01 ∧
      PreShapeEquiv (shapeGeodesicCurve (c₀ ∘ mobiusReparam1) (c₀ ∘ mobiusReparam2)
          (mobiusReparam2 ∘ mobiusReparam2) τ) (c₀ ∘ mobiusReparam2) ∧
      ShapeEquiv (shapeGeodesicCurve (c₀ ∘ mobiusReparam1) (c₀ ∘ mobiusReparam2)
          (mobiusReparam2 ∘ mobiusReparam2) τ) c₀ := by
  rcases shapeGeodesicCurve_of_eqOn (hc₀.comp_posDiffeo01 isPosDiffeo01_mobiusReparam1)
      (hc₀.comp_posDiffeo01 isPosDiffeo01_mobiusReparam2)
      (isPosDiffeo01_mobiusReparam2.comp isPosDiffeo01_mobiusReparam2)
      (fun _ ht ↦ congrArg c₀ (mobiusReparam1_comp_mobiusReparam2
        (isPosDiffeo01_mobiusReparam2.mapsTo ht))) τ with ⟨hsrv0, heq, hpre⟩
  rcases preShapeEquiv_iff.mp hpre with ⟨lam, b, hlam, h⟩
  refine ⟨hsrv0, heq, hpre, shapeEquiv_iff.mpr ⟨mobiusReparam1, isPosDiffeo01_mobiusReparam1,
    preShapeEquiv_iff.mpr ⟨lam, b, hlam, fun t ht ↦ ?_⟩⟩⟩
  have h1 := h (mobiusReparam1 t) (isPosDiffeo01_mobiusReparam1.mapsTo ht)
  rw [Function.comp_apply, mobiusReparam2_comp_mobiusReparam1 ht] at h1
  rw [Function.comp_apply, ← h1]

end Papers.arxiv_2103_16537
