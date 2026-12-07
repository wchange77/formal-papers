module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Gründler, Moritz Maibaum, Philipp
   Petersen, "Certified and accurate computation of function space norms of deep neural
   networks", arXiv:2603.06431v2, https://arxiv.org/abs/2603.06431. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntervalCalculus.BoxEnclosure
public import PaperLib.Analysis.StokesOseenExterior.SpatialOperators
public import PaperLib.Data.Finset.MultiIndex
public import PaperLib.NumericalAnalysis.NeuralNetwork.ActivationRegions
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Preliminaries: Sobolev Spaces, Neural Networks, and Interval Analysis

Formalizes Section 2 (`Preliminaries`, §2.1–§2.3) of Gründler–Maibaum–Petersen (`arXiv:2603.06431`
v2):
1. Box Lebesgue measure (`boxVolume`), Lebesgue and Sobolev norms (`lebesgueNorm`, `sobolevNorm`),
   weak multi-index derivatives on `Fin d → ℝ` via
   `TauCeti.PDE.HasEuclideanMultiIndexWeakDeriv` (`HasMultiIndexWeakDerivOn`), classical
   `ContDiff` integration-by-parts compatibility, and the $W^{0,p} = L^p$ identification (§2.1).
2. Neural network width (`nnWidth`), tail networks (`ANN.tailANN`), and activation-derivative
   diagonal matrices (`diagDerivMatrix`) (§2.2).
3. Interval endpoint formulas, box distance and classical-to-box Hölder continuity, the converse
   remark to the Fundamental Theorem of Interval Analysis
   (`exists_boxIntervalEnclosure_not_extension`), and Note 1's counterexample disproving
   Equation (8) (`eq: matrix width inequality`, $w(AB) \le \|A\| w(B) + \|B\| w(A)$) together with
   its repaired sharp bound (§2.3).
-/

public section

namespace Papers.arxiv_2603_06431

open MeasureTheory Set
open scoped Matrix

/-! ### §2.1 Box Volume, Lebesgue Norms, Weak Derivatives, and Sobolev Norms -/

/-- Lebesgue volume `∏ i, (K i).length` of a coordinate box `K : Fin d → NonemptyInterval ℝ`. -/
@[expose] noncomputable def boxVolume {d : ℕ} (K : Fin d → NonemptyInterval ℝ) : ℝ :=
  ∏ i : Fin d, (K i).length

lemma boxVolume_def {d : ℕ} (K : Fin d → NonemptyInterval ℝ) :
    boxVolume K = ∏ i : Fin d, (K i).length := rfl

@[simp]
theorem boxVolume_nonneg {d : ℕ} (K : Fin d → NonemptyInterval ℝ) : 0 ≤ boxVolume K :=
  Finset.prod_nonneg fun i _ ↦ (K i).length_nonneg

/-- Lebesgue measure of `NonemptyInterval.boxSet K` equals `ENNReal.ofReal (boxVolume K)`. -/
theorem volume_boxSet {d : ℕ} (K : Fin d → NonemptyInterval ℝ) :
    volume (NonemptyInterval.boxSet K) = ENNReal.ofReal (boxVolume K) := by
  have hpi : NonemptyInterval.boxSet K = (Set.univ : Set (Fin d)).pi fun i ↦ (K i : Set ℝ) := by
    ext x; simp [NonemptyInterval.mem_boxSet_iff]
  rw [hpi, MeasureTheory.volume_pi_pi]
  have hprod : (∏ i : Fin d, volume ((K i : Set ℝ))) =
      ∏ i : Fin d, ENNReal.ofReal (K i).length := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    change volume (Set.Icc (K i).fst (K i).snd) = ENNReal.ofReal ((K i).snd - (K i).fst)
    exact Real.volume_Icc
  rw [hprod, boxVolume_def]
  exact (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (K i).length_nonneg).symm

theorem volume_boxSet_toReal {d : ℕ} (K : Fin d → NonemptyInterval ℝ) :
    (volume (NonemptyInterval.boxSet K)).toReal = boxVolume K := by
  rw [volume_boxSet, ENNReal.toReal_ofReal (boxVolume_nonneg K)]

theorem volume_boxSet_ne_top {d : ℕ} (K : Fin d → NonemptyInterval ℝ) :
    volume (NonemptyInterval.boxSet K) ≠ ⊤ := by
  rw [volume_boxSet]
  exact ENNReal.ofReal_ne_top

theorem measurableSet_boxSet {d : ℕ} (K : Fin d → NonemptyInterval ℝ) :
    MeasurableSet (NonemptyInterval.boxSet K) :=
  (NonemptyInterval.isCompact_boxSet K).measurableSet

/-- The Lebesgue `L^p(Ω; ℝ^m)` norm (`1 ≤ p < ∞`, Definition `def:lebesgueSob`). -/
@[expose] noncomputable def lebesgueNorm {d m : ℕ} (p : ℝ) (Ω : Set (Fin d → ℝ))
    (Φ : (Fin d → ℝ) → Fin m → ℝ) : ℝ :=
  (∑ i : Fin m, ∫ x in Ω, |Φ x i| ^ p) ^ (1 / p)

lemma lebesgueNorm_def {d m : ℕ} (p : ℝ) (Ω : Set (Fin d → ℝ))
    (Φ : (Fin d → ℝ) → Fin m → ℝ) :
    lebesgueNorm p Ω Φ = (∑ i : Fin m, ∫ x in Ω, |Φ x i| ^ p) ^ (1 / p) := rfl

@[simp]
theorem lebesgueNorm_nonneg {d m : ℕ} (p : ℝ) (Ω : Set (Fin d → ℝ))
    (Φ : (Fin d → ℝ) → Fin m → ℝ) : 0 ≤ lebesgueNorm p Ω Φ := by
  rw [lebesgueNorm_def]
  exact Real.rpow_nonneg
    (Finset.sum_nonneg fun i _ ↦
      MeasureTheory.integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
    (1 / p)

/-- Weak multi-index derivative `D^α u = w` on `Ω ⊆ ℝ^d`, defined via the measure-preserving
equivalence `EuclideanSpace ℝ (Fin d) ≃ (Fin d → ℝ)` and
`TauCeti.PDE.HasEuclideanMultiIndexWeakDeriv`. -/
def HasMultiIndexWeakDerivOn {d : ℕ} (Ω : Set (Fin d → ℝ)) (α : MultiIndex d)
    (u w : (Fin d → ℝ) → ℝ) : Prop :=
  TauCeti.PDE.HasEuclideanMultiIndexWeakDeriv
    (WithLp.ofLp ⁻¹' Ω) α (fun x ↦ u x.ofLp) (fun x ↦ w x.ofLp)

lemma hasMultiIndexWeakDerivOn_iff {d : ℕ} (Ω : Set (Fin d → ℝ)) (α : MultiIndex d)
    (u w : (Fin d → ℝ) → ℝ) :
    HasMultiIndexWeakDerivOn Ω α u w ↔
      TauCeti.PDE.HasEuclideanMultiIndexWeakDeriv
        (WithLp.ofLp ⁻¹' Ω) α (fun x ↦ u x.ofLp) (fun x ↦ w x.ofLp) := Iff.rfl

theorem hasMultiIndexWeakDerivOn_zero {d : ℕ} {Ω : Set (Fin d → ℝ)} {u : (Fin d → ℝ) → ℝ}
    (hu : LocallyIntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ u x.ofLp)
      (WithLp.ofLp ⁻¹' Ω) volume) :
    HasMultiIndexWeakDerivOn Ω 0 u u := by
  rw [hasMultiIndexWeakDerivOn_iff, TauCeti.PDE.hasEuclideanMultiIndexWeakDeriv_iff]
  refine ⟨hu, hu, fun φ _ ↦ ?_⟩
  simp [MeasureTheory.multiIndexAbs_zero, TauCeti.PDE.multiIndexPartialDerivEuc_zero]

/-- Almost-everywhere uniqueness of weak derivatives on open sets `Ω ⊆ ℝ^d`. -/
theorem HasMultiIndexWeakDerivOn.ae_eq {d : ℕ} {Ω : Set (Fin d → ℝ)} (hΩ : IsOpen Ω)
    {α : MultiIndex d} {u w₁ w₂ : (Fin d → ℝ) → ℝ}
    (h₁ : HasMultiIndexWeakDerivOn Ω α u w₁)
    (h₂ : HasMultiIndexWeakDerivOn Ω α u w₂) :
    w₁ =ᵐ[volume.restrict Ω] w₂ := by
  have hΩeuc : IsOpen (WithLp.ofLp ⁻¹' Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    hΩ.preimage (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))
  have hae := TauCeti.PDE.HasEuclideanMultiIndexWeakDeriv.ae_eq hΩeuc h₁ h₂
  rw [Filter.EventuallyEq, ae_iff] at hae ⊢
  obtain ⟨M, hsubM, hmeasM, hnullM⟩ := exists_measurable_superset_of_null hae
  let Mfin : Set (Fin d → ℝ) := (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹' M
  have hmeasMfin : MeasurableSet Mfin :=
    hmeasM.preimage (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable
  have hsubMfin : {x : Fin d → ℝ | ¬ w₁ x = w₂ x} ⊆ Mfin := fun _ hx ↦ hsubM hx
  refine measure_mono_null hsubMfin ?_
  rw [Measure.restrict_apply hmeasMfin]
  have hmp : MeasurePreserving (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))
      volume volume := PiLp.volume_preserving_toLp (Fin d)
  have hpre : Mfin ∩ Ω =
      (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹'
        (M ∩ (WithLp.ofLp ⁻¹' Ω)) := by
    ext x; rfl
  rw [hpre, hmp.measure_preimage (hmeasM.inter hΩeuc.measurableSet).nullMeasurableSet]
  rwa [Measure.restrict_apply hmeasM] at hnullM

/-- Classical partial derivative of order `α` on `(Fin d → ℝ) → ℝ` defined via
`TauCeti.PDE.multiIndexPartialDerivEuc`. -/
@[expose] noncomputable def multiIndexPartialDeriv {d : ℕ} (α : MultiIndex d)
    (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  TauCeti.PDE.multiIndexPartialDerivEuc α (fun y ↦ u y.ofLp) (WithLp.toLp 2 x)

lemma multiIndexPartialDeriv_def {d : ℕ} (α : MultiIndex d) (u : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) :
    multiIndexPartialDeriv α u x =
      TauCeti.PDE.multiIndexPartialDerivEuc α (fun y ↦ u y.ofLp) (WithLp.toLp 2 x) := rfl

@[simp]
lemma multiIndexPartialDeriv_zero {d : ℕ} (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    multiIndexPartialDeriv 0 u x = u x := by
  simp [multiIndexPartialDeriv_def]

/-- The Sobolev `W^{k,p}(Ω; ℝ^m)` norm (`1 ≤ p < ∞`, Definition `def:lebesgueSob`) for a given
family of weak derivatives `DΦ α`. -/
@[expose] noncomputable def sobolevNorm {d m : ℕ} (k : ℕ) (p : ℝ) (Ω : Set (Fin d → ℝ))
    (DΦ : MultiIndex d → (Fin d → ℝ) → Fin m → ℝ) : ℝ :=
  (∑ i : Fin m, ∑ α ∈ MeasureTheory.multiIndicesLe d k, ∫ x in Ω, |DΦ α x i| ^ p) ^ (1 / p)

lemma sobolevNorm_def {d m : ℕ} (k : ℕ) (p : ℝ) (Ω : Set (Fin d → ℝ))
    (DΦ : MultiIndex d → (Fin d → ℝ) → Fin m → ℝ) :
    sobolevNorm k p Ω DΦ =
      (∑ i : Fin m, ∑ α ∈ MeasureTheory.multiIndicesLe d k,
        ∫ x in Ω, |DΦ α x i| ^ p) ^ (1 / p) := rfl

@[simp]
theorem sobolevNorm_nonneg {d m : ℕ} (k : ℕ) (p : ℝ) (Ω : Set (Fin d → ℝ))
    (DΦ : MultiIndex d → (Fin d → ℝ) → Fin m → ℝ) :
    0 ≤ sobolevNorm k p Ω DΦ := by
  rw [sobolevNorm_def]
  exact Real.rpow_nonneg
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun α _ ↦
      MeasureTheory.integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
    (1 / p)

/-- Membership predicate for `Φ ∈ W^{k,p}(Ω; ℝ^m)` with weak derivative family `DΦ`. -/
def IsInSobolev {d m : ℕ} (k : ℕ) (p : ℝ) (Ω : Set (Fin d → ℝ))
    (Φ : (Fin d → ℝ) → Fin m → ℝ)
    (DΦ : MultiIndex d → (Fin d → ℝ) → Fin m → ℝ) : Prop :=
  1 ≤ p ∧
    (∀ i : Fin m, (fun x ↦ DΦ 0 x i) =ᵐ[volume.restrict Ω] (fun x ↦ Φ x i)) ∧
    (∀ α ∈ MeasureTheory.multiIndicesLe d k, ∀ i : Fin m,
      HasMultiIndexWeakDerivOn Ω α (fun x ↦ Φ x i) (fun x ↦ DΦ α x i) ∧
        IntegrableOn (fun x ↦ |DΦ α x i| ^ p) Ω volume)

lemma isInSobolev_iff {d m : ℕ} (k : ℕ) (p : ℝ) (Ω : Set (Fin d → ℝ))
    (Φ : (Fin d → ℝ) → Fin m → ℝ)
    (DΦ : MultiIndex d → (Fin d → ℝ) → Fin m → ℝ) :
    IsInSobolev k p Ω Φ DΦ ↔
      1 ≤ p ∧
        (∀ i : Fin m, (fun x ↦ DΦ 0 x i) =ᵐ[volume.restrict Ω] (fun x ↦ Φ x i)) ∧
        (∀ α ∈ MeasureTheory.multiIndicesLe d k, ∀ i : Fin m,
          HasMultiIndexWeakDerivOn Ω α (fun x ↦ Φ x i) (fun x ↦ DΦ α x i) ∧
            IntegrableOn (fun x ↦ |DΦ α x i| ^ p) Ω volume) := Iff.rfl

/-- For `k = 0`, the Sobolev norm with `DΦ 0 = Φ` equals the Lebesgue norm (Remark in §2.1). -/
theorem sobolevNorm_zero_eq_lebesgueNorm {d m : ℕ} (p : ℝ) (Ω : Set (Fin d → ℝ))
    (Φ : (Fin d → ℝ) → Fin m → ℝ) (DΦ : MultiIndex d → (Fin d → ℝ) → Fin m → ℝ)
    (h0 : DΦ 0 = Φ) :
    sobolevNorm 0 p Ω DΦ = lebesgueNorm p Ω Φ := by
  have hle0 : MeasureTheory.multiIndicesLe d 0 = {0} := by
    ext α
    rw [MeasureTheory.mem_multiIndicesLe, Finset.mem_singleton, Nat.le_zero,
      MeasureTheory.multiIndexAbs_apply]
    constructor
    · intro h
      funext i
      exact Finset.sum_eq_zero_iff.mp h i (Finset.mem_univ i)
    · intro h
      subst h
      simp
  rw [sobolevNorm_def, hle0, lebesgueNorm_def]
  simp [h0]

private lemma foldl_partialDerivEuc_congr {d : ℕ} {α β : MultiIndex d} :
    ∀ (l : List (Fin d)) (g : EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ j ∈ l, α j = β j) →
      l.foldl (fun h i ↦ (TauCeti.PDE.partialDerivEuc i)^[α i] h) g =
        l.foldl (fun h i ↦ (TauCeti.PDE.partialDerivEuc i)^[β i] h) g
  | [], _, _ => rfl
  | j :: tl, g, hEq => by
    rw [List.foldl_cons, List.foldl_cons, hEq j List.mem_cons_self]
    exact foldl_partialDerivEuc_congr tl _ fun k hk ↦ hEq k (List.mem_cons_of_mem j hk)

private lemma foldl_partialDerivEuc_aux {d : ℕ} {α : MultiIndex d} :
    ∀ (l : List (Fin d)), l.Nodup → (∃ i ∈ l, α i ≠ 0) →
      ∃ i ∈ l, 0 < α i ∧ ∀ g : EuclideanSpace ℝ (Fin d) → ℝ,
        l.foldl (fun h j ↦ (TauCeti.PDE.partialDerivEuc j)^[α j] h) g =
          l.foldl (fun h j ↦
            (TauCeti.PDE.partialDerivEuc j)^[(α - MeasureTheory.unitMultiIndex i) j] h)
            (TauCeti.PDE.partialDerivEuc i g)
  | [], _, ⟨_, hi, _⟩ => absurd hi List.not_mem_nil
  | j :: tl, hnd, hne => by
    rw [List.nodup_cons] at hnd
    by_cases hj : α j = 0
    · have hne' : ∃ i ∈ tl, α i ≠ 0 := by
        rcases hne with ⟨i, hi, hne_i⟩
        rcases List.mem_cons.mp hi with rfl | htl
        · exact absurd hj hne_i
        · exact ⟨i, htl, hne_i⟩
      obtain ⟨i, hi_tl, hi_pos, hfold⟩ := foldl_partialDerivEuc_aux tl hnd.2 hne'
      refine ⟨i, List.mem_cons_of_mem j hi_tl, hi_pos, fun g ↦ ?_⟩
      have hij : j ≠ i := fun h ↦ hnd.1 (h ▸ hi_tl)
      have hβj : (α - MeasureTheory.unitMultiIndex i) j = 0 := by
        simp [MeasureTheory.unitMultiIndex_of_ne hij, hj]
      rw [List.foldl_cons, List.foldl_cons, hj, hβj, Function.iterate_zero_apply,
        Function.iterate_zero_apply]
      exact hfold g
    · refine ⟨j, List.mem_cons_self, Nat.pos_of_ne_zero hj, fun g ↦ ?_⟩
      rw [List.foldl_cons, List.foldl_cons]
      have hsub : α j = (α - MeasureTheory.unitMultiIndex j) j + 1 := by
        simp [MeasureTheory.unitMultiIndex_self]
        omega
      rw [hsub, Function.iterate_succ_apply]
      refine foldl_partialDerivEuc_congr tl _ fun k hk ↦ ?_
      have hkj : k ≠ j := fun h ↦ hnd.1 (h ▸ hk)
      simp [MeasureTheory.unitMultiIndex_of_ne hkj]

private lemma foldl_partialDerivEuc_first_nonzero {d : ℕ} {α : MultiIndex d}
    (hα : α ≠ 0) :
    ∃ i : Fin d, 0 < α i ∧
      ∀ g : EuclideanSpace ℝ (Fin d) → ℝ,
        TauCeti.PDE.multiIndexPartialDerivEuc α g =
          TauCeti.PDE.multiIndexPartialDerivEuc (α - MeasureTheory.unitMultiIndex i)
            (TauCeti.PDE.partialDerivEuc i g) := by
  have hex : ∃ i ∈ List.finRange d, α i ≠ 0 := by
    by_contra h
    push Not at h
    exact hα (funext fun i ↦ h i (List.mem_finRange i))
  obtain ⟨i, _, hi_pos, hfold⟩ :=
    foldl_partialDerivEuc_aux (List.finRange d) (List.nodup_finRange d) hex
  refine ⟨i, hi_pos, fun g ↦ ?_⟩
  rw [TauCeti.PDE.multiIndexPartialDerivEuc_def, TauCeti.PDE.multiIndexPartialDerivEuc_def]
  exact hfold g

private lemma contDiff_partialDerivEuc_of_nat {d : ℕ} (j : Fin d) {k : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ (k + 1 : ℕ) g) :
    ContDiff ℝ (k : ℕ) (TauCeti.PDE.partialDerivEuc j g) := by
  refine TauCeti.PDE.contDiff_partialDerivEuc_of_le j hg ?_
  norm_cast

private lemma integral_mul_partialDerivEuc_eq_neg {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 1 u)
    (hψ : TauCeti.PDE.IsSmoothCompactSupportedEucOn Ω ψ) (i : Fin d) :
    ∫ x in Ω, u x * TauCeti.PDE.partialDerivEuc i ψ x =
      -(∫ x in Ω, TauCeti.PDE.partialDerivEuc i u x * ψ x) := by
  let v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  have hprod_cd : ContDiff ℝ 1 (fun x ↦ u x * ψ x) :=
    hu.mul (hψ.2.1.of_le (by simp))
  have hprod_cs : HasCompactSupport (fun x ↦ u x * ψ x) := hψ.1.mul_left
  have h0 := TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
    (μ := volume) hprod_cd hprod_cs v
  have hfderiv : ∀ x : EuclideanSpace ℝ (Fin d),
      fderiv ℝ (fun y ↦ u y * ψ y) x v =
        TauCeti.PDE.partialDerivEuc i u x * ψ x + u x * TauCeti.PDE.partialDerivEuc i ψ x := by
    intro x
    have hf1 : DifferentiableAt ℝ u x := (hu.differentiable (by simp)).differentiableAt
    have hf2 : DifferentiableAt ℝ ψ x :=
      ((hψ.2.1.of_le (by simp) : ContDiff ℝ 1 ψ).differentiable (by simp)).differentiableAt
    have hmul : fderiv ℝ (fun y ↦ u y * ψ y) x = u x • fderiv ℝ ψ x + ψ x • fderiv ℝ u x :=
      fderiv_mul hf1 hf2
    rw [hmul, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      TauCeti.PDE.partialDerivEuc_apply, TauCeti.PDE.partialDerivEuc_apply]
    ring
  simp_rw [hfderiv] at h0
  have hint1 : Integrable (fun x ↦ TauCeti.PDE.partialDerivEuc i u x * ψ x) volume := by
    have hcont : Continuous (fun x ↦ TauCeti.PDE.partialDerivEuc i u x * ψ x) :=
      ((contDiff_partialDerivEuc_of_nat i hu).continuous).mul (hψ.2.1.continuous)
    exact hcont.integrable_of_hasCompactSupport hψ.1.mul_left
  have hint2 : Integrable (fun x ↦ u x * TauCeti.PDE.partialDerivEuc i ψ x) volume := by
    have hψ' := hψ.partialDerivEuc i
    have hcont : Continuous (fun x ↦ u x * TauCeti.PDE.partialDerivEuc i ψ x) :=
      hu.continuous.mul hψ'.2.1.continuous
    exact hcont.integrable_of_hasCompactSupport hψ'.1.mul_left
  rw [integral_add hint1 hint2] at h0
  have hset1 : ∫ x in Ω, TauCeti.PDE.partialDerivEuc i u x * ψ x =
      ∫ x, TauCeti.PDE.partialDerivEuc i u x * ψ x := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    have h0ψ : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hψ.2.2 hm)
    rw [h0ψ, mul_zero]
  have hset2 : ∫ x in Ω, u x * TauCeti.PDE.partialDerivEuc i ψ x =
      ∫ x, u x * TauCeti.PDE.partialDerivEuc i ψ x := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    have hψ' := hψ.partialDerivEuc i
    have h0ψ : TauCeti.PDE.partialDerivEuc i ψ x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hψ'.2.2 hm)
    rw [h0ψ, mul_zero]
  rw [hset1, hset2]
  linarith

private lemma multiIndex_add_unit_sub {d : ℕ} {α : MultiIndex d} {i : Fin d} (hi : 0 < α i) :
    α = MeasureTheory.unitMultiIndex i + (α - MeasureTheory.unitMultiIndex i) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [MeasureTheory.unitMultiIndex_self]
    omega
  · simp [MeasureTheory.unitMultiIndex_of_ne hj]

private theorem hasEuclideanMultiIndexWeakDeriv_of_contDiff_aux {d : ℕ} :
    ∀ (n k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) (α : MultiIndex d)
      (g : EuclideanSpace ℝ (Fin d) → ℝ),
      MeasureTheory.multiIndexAbs α = n → n ≤ k → ContDiff ℝ (k : ℕ) g →
      TauCeti.PDE.HasEuclideanMultiIndexWeakDeriv Ω α g (TauCeti.PDE.multiIndexPartialDerivEuc α g)
  | 0, k, Ω, α, g, hn, _, hg => by
    have hα0 : α = 0 := by
      funext i
      rw [MeasureTheory.multiIndexAbs_apply] at hn
      exact Finset.sum_eq_zero_iff.mp hn i (Finset.mem_univ i)
    subst hα0
    rw [TauCeti.PDE.hasEuclideanMultiIndexWeakDeriv_iff]
    simp only [TauCeti.PDE.multiIndexPartialDerivEuc_zero]
    refine ⟨hg.continuous.locallyIntegrable.locallyIntegrableOn Ω,
      hg.continuous.locallyIntegrable.locallyIntegrableOn Ω, fun φ _ ↦ ?_⟩
    simp [MeasureTheory.multiIndexAbs_zero]
  | n + 1, k, Ω, α, g, hn, hnk, hg => by
    have hαne : α ≠ 0 := by
      intro h0; subst h0; simp [MeasureTheory.multiIndexAbs_zero] at hn
    obtain ⟨i, hi_pos, hfold⟩ := foldl_partialDerivEuc_first_nonzero hαne
    let β := α - MeasureTheory.unitMultiIndex i
    have hα_eq : α = MeasureTheory.unitMultiIndex i + β := multiIndex_add_unit_sub hi_pos
    have hβ_abs : MeasureTheory.multiIndexAbs β = n := by
      have hsum := congrArg MeasureTheory.multiIndexAbs hα_eq
      rw [MeasureTheory.multiIndexAbs_add, MeasureTheory.multiIndexAbs_unitMultiIndex, hn] at hsum
      omega
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
    have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_cast; omega)
    have hdg : ContDiff ℝ (k' : ℕ) (TauCeti.PDE.partialDerivEuc i g) :=
      contDiff_partialDerivEuc_of_nat i hg
    have ih := hasEuclideanMultiIndexWeakDeriv_of_contDiff_aux n k' Ω β
      (TauCeti.PDE.partialDerivEuc i g) hβ_abs (by omega) hdg
    rw [TauCeti.PDE.hasEuclideanMultiIndexWeakDeriv_iff] at ih ⊢
    refine ⟨hg.continuous.locallyIntegrable.locallyIntegrableOn Ω, ?_, fun φ hφ ↦ ?_⟩
    · rw [hfold g]
      exact ih.2.1
    · rw [hα_eq, TauCeti.PDE.multiIndexPartialDerivEuc_add _ _ hφ.2.1,
        TauCeti.PDE.multiIndexPartialDerivEuc_unitMultiIndex]
      have hibp := integral_mul_partialDerivEuc_eq_neg hg1
        (hφ.multiIndexPartialDerivEuc β) i
      rw [hibp, ih.2.2 φ hφ, ← hα_eq, hfold g, hn, hβ_abs, pow_succ']
      ring

/-- On classical `C^k` functions (`ContDiff ℝ k u`), every partial derivative `|α| ≤ k` is a weak
derivative on any set `Ω`. -/
theorem hasMultiIndexWeakDerivOn_of_contDiff {d k : ℕ} {Ω : Set (Fin d → ℝ)}
    {u : (Fin d → ℝ) → ℝ} (hu : ContDiff ℝ k u) {α : MultiIndex d}
    (hα : MeasureTheory.multiIndexAbs α ≤ k) :
    HasMultiIndexWeakDerivOn Ω α u (multiIndexPartialDeriv α u) := by
  have huE : ContDiff ℝ (k : ℕ) (fun x : EuclideanSpace ℝ (Fin d) ↦ u x.ofLp) :=
    hu.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).contDiff
  have hw := hasEuclideanMultiIndexWeakDeriv_of_contDiff_aux
    (MeasureTheory.multiIndexAbs α) k (WithLp.ofLp ⁻¹' Ω) α (fun x ↦ u x.ofLp) rfl hα huE
  simpa [HasMultiIndexWeakDerivOn, multiIndexPartialDeriv_def] using hw

/-! ### §2.2 Neural Networks, Width, and Diagonal Derivative Matrices -/

/-- Width `w_Φ := max_{ℓ=1,...,L} d_ℓ` of a feedforward neural network
(Definition `def: neural network`), taking value `0` when `Φ.hiddenLength = 0`. -/
@[expose] def nnWidth (Φ : NeuralNetwork.ANN) : ℕ :=
  (Finset.Icc 1 Φ.hiddenLength).sup Φ.dimAt

lemma nnWidth_def (Φ : NeuralNetwork.ANN) :
    nnWidth Φ = (Finset.Icc 1 Φ.hiddenLength).sup Φ.dimAt := rfl

theorem dimAt_le_nnWidth (Φ : NeuralNetwork.ANN) {ℓ : ℕ} (h1 : 1 ≤ ℓ)
    (h2 : ℓ ≤ Φ.hiddenLength) : Φ.dimAt ℓ ≤ nnWidth Φ :=
  Finset.le_sup (f := Φ.dimAt) (Finset.mem_Icc.mpr ⟨h1, h2⟩)

/-- Diagonal activation-derivative matrix `D^{(ℓ)}(u) = diag(σ'(u_1), ..., σ'(u_n))`
(Definition `def: diag D`). -/
@[expose] def diagDerivMatrix (σ' : ℝ → ℝ) {n : ℕ} (u : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i ↦ σ' (u i))

lemma diagDerivMatrix_def (σ' : ℝ → ℝ) {n : ℕ} (u : Fin n → ℝ) :
    diagDerivMatrix σ' u = Matrix.diagonal (fun i ↦ σ' (u i)) := rfl

@[simp]
lemma diagDerivMatrix_diag (σ' : ℝ → ℝ) {n : ℕ} (u : Fin n → ℝ) (i : Fin n) :
    diagDerivMatrix σ' u i i = σ' (u i) := Matrix.diagonal_apply_eq _ i

@[simp]
lemma diagDerivMatrix_off_diag (σ' : ℝ → ℝ) {n : ℕ} (u : Fin n → ℝ) {i j : Fin n}
    (hij : i ≠ j) : diagDerivMatrix σ' u i j = 0 := Matrix.diagonal_apply_ne _ hij

theorem relu_eq_max_zero (x : ℝ) : NeuralNetwork.relu x = max x 0 :=
  NeuralNetwork.relu_def x

/-! ### §2.3 Interval Endpoint Formulas, Box Hölder Continuity, and Matrix Width Note 1 -/

theorem interval_add_endpoints (X Y : NonemptyInterval ℝ) :
    (X + Y).fst = X.fst + Y.fst ∧ (X + Y).snd = X.snd + Y.snd := ⟨rfl, rfl⟩

theorem interval_sub_endpoints (X Y : NonemptyInterval ℝ) :
    (X - Y).fst = X.fst - Y.snd ∧ (X - Y).snd = X.snd - Y.fst := ⟨rfl, rfl⟩

theorem interval_mul_endpoints (X Y : NonemptyInterval ℝ) :
    (X * Y).fst =
      min (min (X.fst * Y.fst) (X.fst * Y.snd)) (min (X.snd * Y.fst) (X.snd * Y.snd)) ∧
    (X * Y).snd =
      max (max (X.fst * Y.fst) (X.fst * Y.snd)) (max (X.snd * Y.fst) (X.snd * Y.snd)) :=
  ⟨NonemptyInterval.fst_mul_eq X Y, NonemptyInterval.snd_mul_eq X Y⟩

theorem interval_div_endpoints (X Y : NonemptyInterval ℝ) (h0 : (0 : ℝ) ∉ Y) :
    NonemptyInterval.divOfNotMemZero X Y h0 = X * NonemptyInterval.invOfNotMemZero Y h0 ∧
      (NonemptyInterval.invOfNotMemZero Y h0).fst = Y.snd⁻¹ ∧
      (NonemptyInterval.invOfNotMemZero Y h0).snd = Y.fst⁻¹ :=
  ⟨NonemptyInterval.divOfNotMemZero_def X Y h0,
    NonemptyInterval.fst_invOfNotMemZero Y h0,
    NonemptyInterval.snd_invOfNotMemZero Y h0⟩

/-- Sup-norm box distance `‖x - y‖_∞ = max_i |x_i - y_i|` on `Fin d → ℝ`. -/
@[expose] noncomputable def boxDist {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  ((Finset.univ.sup fun i : Fin d ↦ (⟨|x i - y i|, abs_nonneg _⟩ : NNReal) : NNReal) : ℝ)

lemma boxDist_def {d : ℕ} (x y : Fin d → ℝ) :
    boxDist x y =
      ((Finset.univ.sup fun i : Fin d ↦
        (⟨|x i - y i|, abs_nonneg _⟩ : NNReal) : NNReal) : ℝ) := rfl

@[simp]
theorem boxDist_nonneg {d : ℕ} (x y : Fin d → ℝ) : 0 ≤ boxDist x y :=
  NNReal.coe_nonneg _

theorem boxDist_le_boxWidth {d : ℕ} {K : Fin d → NonemptyInterval ℝ} {x y : Fin d → ℝ}
    (hx : x ∈ NonemptyInterval.boxSet K) (hy : y ∈ NonemptyInterval.boxSet K) :
    boxDist x y ≤ NonemptyInterval.boxWidth K := by
  rw [boxDist_def]
  let g : Fin d → NNReal := fun i ↦ ⟨|x i - y i|, abs_nonneg _⟩
  have hsup : Finset.univ.sup g ≤
      ⟨NonemptyInterval.boxWidth K, NonemptyInterval.boxWidth_nonneg K⟩ := by
    refine Finset.sup_le fun i _ ↦ NNReal.coe_le_coe.mp ?_
    have hxi := hx i
    have hyi := hy i
    have hlen : (K i).length = (K i).snd - (K i).fst := rfl
    have hdiff : |x i - y i| ≤ (K i).length := by
      rw [abs_le, hlen]
      constructor <;> linarith [hxi.1, hxi.2, hyi.1, hyi.2]
    exact hdiff.trans (NonemptyInterval.length_apply_le_boxWidth K i)
  exact NNReal.coe_le_coe.mpr hsup

/-- Boundedness of the image of a compact coordinate box under a classically Hölder map. -/
lemma isBounded_image_box_of_holder {d : ℕ} {Ω K : Fin d → NonemptyInterval ℝ}
    (hK : K ≤ Ω) {g : (Fin d → ℝ) → ℝ} {C γ : ℝ} (hC : 0 < C) (hγ0 : 0 < γ)
    (hLip : ∀ x ∈ NonemptyInterval.boxSet Ω, ∀ y ∈ NonemptyInterval.boxSet Ω,
      |g x - g y| ≤ C * (boxDist x y) ^ γ) :
    Bornology.IsBounded (g '' NonemptyInterval.boxSet K) := by
  obtain ⟨x₀, hx₀⟩ := NonemptyInterval.boxSet_nonempty K
  rw [Metric.isBounded_iff_subset_closedBall (g x₀)]
  refine ⟨C * (NonemptyInterval.boxWidth K) ^ γ, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, Real.dist_eq]
  have hxΩ : x ∈ NonemptyInterval.boxSet Ω := NonemptyInterval.boxSet_mono hK hx
  have hx₀Ω : x₀ ∈ NonemptyInterval.boxSet Ω := NonemptyInterval.boxSet_mono hK hx₀
  have hle : boxDist x x₀ ≤ NonemptyInterval.boxWidth K := boxDist_le_boxWidth hx hx₀
  exact (hLip x hxΩ x₀ hx₀Ω).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (boxDist_nonneg x x₀) hle hγ0.le) hC.le)

/-- Classical `L^∞`-Hölder continuity on `boxSet Ω` implies interval-box Hölder continuity of the
exact componentwise image interval map (Remark `rem: hölder continuity`). -/
theorem isBoxHolder_range_of_classical_holder {d m : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    {φ : (Fin d → ℝ) → Fin m → ℝ} {C γ : ℝ} (hC : 0 < C) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hLip : ∀ x ∈ NonemptyInterval.boxSet Ω, ∀ y ∈ NonemptyInterval.boxSet Ω, ∀ j : Fin m,
      |φ x j - φ y j| ≤ C * (boxDist x y) ^ γ) :
    NonemptyInterval.IsBoxHolder Ω
      (fun K j ↦ @dite (NonemptyInterval ℝ) (K ≤ Ω) (Classical.propDecidable _)
        (fun hK ↦
          NonemptyInterval.intervalRange ((fun x ↦ φ x j) '' NonemptyInterval.boxSet K)
            ((NonemptyInterval.boxSet_nonempty K).image _)
            (isBounded_image_box_of_holder hK hC hγ0 fun x hx y hy ↦ hLip x hx y hy j))
        (fun _ ↦ 0)) C γ := by
  classical
  rw [NonemptyInterval.isBoxHolder_iff]
  refine ⟨hC, ⟨hγ0, hγ1⟩, fun K hK ↦ ?_⟩
  refine (NonemptyInterval.boxWidth_le_iff
    (mul_nonneg hC.le (Real.rpow_nonneg (NonemptyInterval.boxWidth_nonneg K) _))).mpr fun j ↦ ?_
  simp only [hK, ↓reduceDIte]
  let S := (fun x ↦ φ x j) '' NonemptyInterval.boxSet K
  have hne : S.Nonempty := (NonemptyInterval.boxSet_nonempty K).image _
  have hbdd : Bornology.IsBounded S :=
    isBounded_image_box_of_holder hK hC hγ0 fun x hx y hy ↦ hLip x hx y hy j
  have hinf_le : sInf S ≤ sSup S := by
    obtain ⟨y, hy⟩ := hne
    exact (csInf_le hbdd.bddBelow hy).trans (le_csSup hbdd.bddAbove hy)
  let I : NonemptyInterval ℝ := ⟨(sInf S, sSup S), hinf_le⟩
  have hSI : S ⊆ (I : Set ℝ) := fun y hy ↦
    ⟨csInf_le hbdd.bddBelow hy, le_csSup hbdd.bddAbove hy⟩
  have hmin := NonemptyInterval.intervalRange_min S hne hbdd I hSI
  refine (NonemptyInterval.length_mono hmin).trans ?_
  change sSup S - sInf S ≤ C * (NonemptyInterval.boxWidth K) ^ γ
  rw [sub_le_iff_le_add]
  refine csSup_le hne ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [← sub_le_iff_le_add']
  refine le_csInf hne ?_
  rintro _ ⟨y, hy, rfl⟩
  have hdiff := hLip x (NonemptyInterval.boxSet_mono hK hx) y
    (NonemptyInterval.boxSet_mono hK hy) j
  have hbound : φ x j - φ y j ≤ C * (NonemptyInterval.boxWidth K) ^ γ :=
    (le_abs_self _).trans (hdiff.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (boxDist_nonneg x y) (boxDist_le_boxWidth hx hy) hγ0.le) hC.le))
  change φ x j - C * (NonemptyInterval.boxWidth K) ^ γ ≤ φ y j
  linarith

/-- **Note 1 (`eq: matrix width inequality`, `main.tex:425–427`)**: Equation (8) in Section 2.3
states `w(AB) ≤ ‖A‖ w(B) + ‖B‖ w(A)` for the interval row-sum norm `matRowSumNorm`. This fails
already for `2 × 2` matrices: take `A = [[ [0,1], [0,1] ], [ [0,0], [0,0] ]]` and
`B = [[ [1,1], [0,0] ], [ [1,1], [0,0] ]]`, giving `w(AB) = 2 > 1 = ‖A‖ w(B) + ‖B‖ w(A)`. -/
theorem matrixWidthInequality_counterexample :
    ∃ A B : Matrix (Fin 2) (Fin 2) (NonemptyInterval ℝ),
      NonemptyInterval.matRowSumNorm A * NonemptyInterval.matWidth B +
        NonemptyInterval.matRowSumNorm B * NonemptyInterval.matWidth A <
      NonemptyInterval.matWidth (NonemptyInterval.matMul A B) := by
  let I01 : NonemptyInterval ℝ := ⟨(0, 1), by norm_num⟩
  let A : Matrix (Fin 2) (Fin 2) (NonemptyInterval ℝ) := !![I01, I01; 0, 0]
  let B : Matrix (Fin 2) (Fin 2) (NonemptyInterval ℝ) := !![1, 0; 1, 0]
  refine ⟨A, B, ?_⟩
  have h1len : (1 : NonemptyInterval ℝ).length = 0 := NonemptyInterval.length_pure 1
  have h1norm : ‖(1 : NonemptyInterval ℝ)‖ = 1 := by
    rw [show (1 : NonemptyInterval ℝ) = NonemptyInterval.pure 1 from rfl,
      NonemptyInterval.norm_pure, abs_one]
  have hI01len : I01.length = 1 := by change (1 : ℝ) - 0 = 1; norm_num
  have hwB : NonemptyInterval.matWidth B = 0 := by
    refine le_antisymm ((NonemptyInterval.matWidth_le_iff le_rfl).mpr fun i j ↦ ?_)
      (NonemptyInterval.matWidth_nonneg B)
    fin_cases i <;> fin_cases j <;> simp [B, h1len, NonemptyInterval.length_zero]
  have hwA : NonemptyInterval.matWidth A ≤ 1 := by
    refine (NonemptyInterval.matWidth_le_iff zero_le_one).mpr fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [A, hI01len, NonemptyInterval.length_zero]
  have hnB : NonemptyInterval.matRowSumNorm B ≤ 1 := by
    refine (NonemptyInterval.matRowSumNorm_le_iff zero_le_one).mpr fun i ↦ ?_
    fin_cases i <;> simp [B, Fin.sum_univ_two, h1norm, NonemptyInterval.norm_zero]
  have hAB00 : (2 : ℝ) ≤ (NonemptyInterval.matMul A B 0 0).length := by
    have h0I01 : (0 : ℝ) ∈ I01 := ⟨le_rfl, zero_le_one⟩
    have h1I01 : (1 : ℝ) ∈ I01 := ⟨zero_le_one, le_rfl⟩
    have h1_mem : (1 : ℝ) ∈ (1 : NonemptyInterval ℝ) := ⟨le_rfl, le_rfl⟩
    have h00 : (0 : ℝ) ∈ A 0 0 * B 0 0 := by
      simpa [A, B] using NonemptyInterval.mem_mul_of_mem h0I01 h1_mem
    have h01 : (0 : ℝ) ∈ A 0 1 * B 1 0 := by
      simpa [A, B] using NonemptyInterval.mem_mul_of_mem h0I01 h1_mem
    have hmem0 : (0 : ℝ) ∈ NonemptyInterval.matMul A B 0 0 := by
      rw [NonemptyInterval.matMul_apply, Fin.sum_univ_two, ← SetLike.mem_coe,
        NonemptyInterval.coe_add]
      exact (add_zero (0 : ℝ)) ▸ Set.add_mem_add h00 h01
    have h20 : (1 : ℝ) ∈ A 0 0 * B 0 0 := by
      simpa [A, B] using NonemptyInterval.mem_mul_of_mem h1I01 h1_mem
    have h21 : (1 : ℝ) ∈ A 0 1 * B 1 0 := by
      simpa [A, B] using NonemptyInterval.mem_mul_of_mem h1I01 h1_mem
    have hmem2 : (2 : ℝ) ∈ NonemptyInterval.matMul A B 0 0 := by
      rw [NonemptyInterval.matMul_apply, Fin.sum_univ_two, ← SetLike.mem_coe,
        NonemptyInterval.coe_add]
      exact (show (1 : ℝ) + 1 = 2 by norm_num) ▸ Set.add_mem_add h20 h21
    change (2 : ℝ) ≤ (NonemptyInterval.matMul A B 0 0).snd - (NonemptyInterval.matMul A B 0 0).fst
    linarith [hmem0.1, hmem2.2]
  have hwAB : (2 : ℝ) ≤ NonemptyInterval.matWidth (NonemptyInterval.matMul A B) :=
    hAB00.trans (NonemptyInterval.length_entry_le_matWidth _ 0 0)
  rw [hwB, mul_zero, zero_add]
  have hmul : NonemptyInterval.matRowSumNorm B * NonemptyInterval.matWidth A ≤ 1 := by
    have := mul_le_mul hnB hwA (NonemptyInterval.matWidth_nonneg A) zero_le_one
    linarith
  linarith

/-- Repaired Equation (8): `w(AB) ≤ ‖A‖ w(B) + ‖Bᵀ‖ w(A) ≤ ‖A‖ w(B) + N ‖B‖ w(A)`. -/
theorem matrixWidthInequality_repaired {M N O : Type*} [Fintype M] [Fintype N] [Fintype O]
    (A : Matrix M N (NonemptyInterval ℝ)) (B : Matrix N O (NonemptyInterval ℝ)) :
    NonemptyInterval.matWidth (NonemptyInterval.matMul A B) ≤
        NonemptyInterval.matRowSumNorm A * NonemptyInterval.matWidth B +
          NonemptyInterval.matColSumNorm B * NonemptyInterval.matWidth A ∧
      NonemptyInterval.matWidth (NonemptyInterval.matMul A B) ≤
        NonemptyInterval.matRowSumNorm A * NonemptyInterval.matWidth B +
          (Fintype.card N : ℝ) * NonemptyInterval.matRowSumNorm B *
            NonemptyInterval.matWidth A :=
  ⟨NonemptyInterval.matWidth_mul_le A B, NonemptyInterval.matWidth_mul_le_card A B⟩

/-- Remark after Theorem `thm: fund thm of IA` (`main.tex:489–491`): the converse of the
Fundamental Theorem of Interval Analysis is false, since an interval enclosure need not agree
with the enclosed function on singletons. -/
theorem exists_boxIntervalEnclosure_not_extension :
    ∃ (Ω : Fin 1 → NonemptyInterval ℝ) (φ : (Fin 1 → ℝ) → ℝ)
      (F : (Fin 1 → NonemptyInterval ℝ) → NonemptyInterval ℝ),
      NonemptyInterval.IsBoxIntervalEnclosure₁ Ω φ F ∧
        ¬ NonemptyInterval.IsBoxIntervalExtension₁ Ω φ F := by
  refine ⟨fun _ ↦ ⟨(0, 1), by norm_num⟩, fun _ ↦ 0, fun _ ↦ ⟨(-1, 1), by norm_num⟩, ?_, ?_⟩
  · rw [NonemptyInterval.isBoxIntervalEnclosure₁_iff,
      NonemptyInterval.isBoxInclusionMonotonicOn₁_iff]
    exact ⟨fun _ _ _ _ _ ↦ le_rfl, fun _ _ _ _ ↦ ⟨by norm_num, by norm_num⟩⟩
  · rw [NonemptyInterval.isBoxIntervalExtension₁_iff]
    intro h
    have h0 : (fun _ : Fin 1 ↦ (0 : ℝ)) ∈ NonemptyInterval.boxSet
        (fun _ : Fin 1 ↦ (⟨(0, 1), by norm_num⟩ : NonemptyInterval ℝ)) :=
      NonemptyInterval.mem_boxSet_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩
    have heq := congrArg (fun I : NonemptyInterval ℝ ↦ I.fst) (h (fun _ ↦ 0) h0)
    norm_num [NonemptyInterval.pure] at heq

end Papers.arxiv_2603_06431

end
