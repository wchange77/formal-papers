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
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Papers.arxiv_2603_06431.SobolevAndBoxes

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Box Partitions and Local Quadrature Rules

Formalizes finite axis-aligned box partitions and local quadrature rules for Section 3
(`Adaptive quadrature`) of Gründler–Maibaum–Petersen (`arXiv:2603.06431` v2):
1. `BoxPartition`: finite partitions of coordinate boxes `Ω` preserving domain inclusion, set
   cover, and pairwise Lebesgue-a.e. disjointness, with `BoxPartition.trivial`,
   `BoxPartition.refineBoxes`, `setIntegral_boxPartition`, and `sum_boxVolume_eq`.
2. `QuadratureRule` (Definition `def: quadrature rule`): exactness classes `IsExactFor`,
   polynomial degree of exactness `HasDegreeOfExactness`, positive-weight constant-exactness
   `IsPositiveWeightExactConst`, `eval_mem_enclosure_mul_vol`, and `midpointQuadratureRule`
   with proof of degree of exactness `1` on positive-volume domains of dimension `d ≥ 1`.
-/

public section

namespace Papers.arxiv_2603_06431

open MeasureTheory Set

/-! ### Box Partitions and Integral Additivity -/

/-- A finite partition of an axis-aligned box `Ω` into subboxes whose union covers `boxSet Ω`
and whose members are pairwise Lebesgue-a.e. disjoint. -/
structure BoxPartition {d : ℕ} (Ω : Fin d → NonemptyInterval ℝ) where
  /-- The finite collection of subboxes forming the partition. -/
  boxes : Finset (Fin d → NonemptyInterval ℝ)
  /-- Every subbox lies inside the domain `Ω`. -/
  le_domain : ∀ K ∈ boxes, K ≤ Ω
  /-- The subboxes cover `boxSet Ω`. -/
  cover : (⋃ K ∈ boxes, NonemptyInterval.boxSet K) = NonemptyInterval.boxSet Ω
  /-- Distinct subboxes in the partition are Lebesgue-a.e. disjoint. -/
  pairwise_aeDisjoint :
    (boxes : Set (Fin d → NonemptyInterval ℝ)).Pairwise
      fun K₁ K₂ ↦ AEDisjoint volume (NonemptyInterval.boxSet K₁) (NonemptyInterval.boxSet K₂)

theorem BoxPartition.nonempty_boxes {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    (P : BoxPartition Ω) : P.boxes.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hc := P.cover
  rw [h] at hc
  simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty] at hc
  exact (NonemptyInterval.boxSet_nonempty Ω).ne_empty hc.symm

/-- The trivial single-box partition `{Ω}` of `Ω`. -/
@[expose] def BoxPartition.trivial {d : ℕ} (Ω : Fin d → NonemptyInterval ℝ) : BoxPartition Ω where
  boxes := {Ω}
  le_domain K hK := by rw [Finset.mem_singleton.mp hK]
  cover := by simp
  pairwise_aeDisjoint := by
    intro K₁ h1 K₂ h2 hne
    rw [Finset.mem_coe, Finset.mem_singleton] at h1 h2
    exact absurd (h1.trans h2.symm) hne

@[simp]
lemma BoxPartition.trivial_boxes {d : ℕ} (Ω : Fin d → NonemptyInterval ℝ) :
    (BoxPartition.trivial Ω).boxes = {Ω} := rfl

/-- Refining the marked subset `marked ⊆ P.boxes` via `R` yields a new partition of `Ω`. -/
@[expose] noncomputable def BoxPartition.refineBoxes {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    (P : BoxPartition Ω) (marked : Finset (Fin d → NonemptyInterval ℝ))
    (hsub : marked ⊆ P.boxes) (R : (K : Fin d → NonemptyInterval ℝ) → BoxPartition K) :
    BoxPartition Ω where
  boxes := (P.boxes \ marked) ∪ marked.biUnion fun K ↦ (R K).boxes
  le_domain K' hK' := by
    rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion] at hK'
    rcases hK' with ⟨h1, _⟩ | ⟨K, hKm, hK'R⟩
    · exact P.le_domain K' h1
    · exact le_trans ((R K).le_domain K' hK'R) (P.le_domain K (hsub hKm))
  cover := by
    rw [← P.cover]
    ext x
    simp only [mem_iUnion, Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion, exists_prop]
    constructor
    · rintro ⟨K', (⟨hK', _⟩ | ⟨K, hKm, hK'R⟩), hx⟩
      · exact ⟨K', hK', hx⟩
      · exact ⟨K, hsub hKm, NonemptyInterval.boxSet_mono ((R K).le_domain K' hK'R) hx⟩
    · rintro ⟨K, hKP, hx⟩
      by_cases hKm : K ∈ marked
      · have hxU : x ∈ ⋃ K' ∈ (R K).boxes, NonemptyInterval.boxSet K' := by
          rw [(R K).cover]
          exact hx
        rw [mem_iUnion₂] at hxU
        rcases hxU with ⟨K', hK'R, hx'⟩
        exact ⟨K', Or.inr ⟨K, hKm, hK'R⟩, hx'⟩
      · exact ⟨K, Or.inl ⟨hKP, hKm⟩, hx⟩
  pairwise_aeDisjoint := by
    intro K₁' h1 K₂' h2 hne
    rw [Finset.mem_coe, Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion] at h1 h2
    rcases h1 with ⟨h1P, h1n⟩ | ⟨K₁, hK1m, h1R⟩ <;> rcases h2 with ⟨h2P, h2n⟩ | ⟨K₂, hK2m, h2R⟩
    · exact P.pairwise_aeDisjoint h1P h2P hne
    · have hK2P : K₂ ∈ P.boxes := hsub hK2m
      have hne12 : K₁' ≠ K₂ := fun heq ↦ h1n (heq ▸ hK2m)
      exact measure_mono_null
        (inter_subset_inter_right _ (NonemptyInterval.boxSet_mono ((R K₂).le_domain K₂' h2R)))
        (P.pairwise_aeDisjoint h1P hK2P hne12)
    · have hK1P : K₁ ∈ P.boxes := hsub hK1m
      have hne12 : K₁ ≠ K₂' := fun heq ↦ h2n (heq ▸ hK1m)
      exact measure_mono_null
        (inter_subset_inter_left _ (NonemptyInterval.boxSet_mono ((R K₁).le_domain K₁' h1R)))
        (P.pairwise_aeDisjoint hK1P h2P hne12)
    · by_cases heq : K₁ = K₂
      · subst heq
        exact (R K₁).pairwise_aeDisjoint h1R h2R hne
      · have h12 := P.pairwise_aeDisjoint (hsub hK1m) (hsub hK2m) heq
        exact measure_mono_null
          (inter_subset_inter
            (NonemptyInterval.boxSet_mono ((R K₁).le_domain K₁' h1R))
            (NonemptyInterval.boxSet_mono ((R K₂).le_domain K₂' h2R)))
          h12

@[simp]
lemma BoxPartition.refineBoxes_boxes {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    (P : BoxPartition Ω) (marked : Finset (Fin d → NonemptyInterval ℝ))
    (hsub : marked ⊆ P.boxes) (R : (K : Fin d → NonemptyInterval ℝ) → BoxPartition K) :
    (P.refineBoxes marked hsub R).boxes =
      (P.boxes \ marked) ∪ marked.biUnion fun K ↦ (R K).boxes := rfl

private lemma aedisjoint_boxSet_biUnion {d : ℕ} {K : Fin d → NonemptyInterval ℝ}
    {s : Finset (Fin d → NonemptyInterval ℝ)}
    (hs : ∀ K' ∈ s, AEDisjoint volume (NonemptyInterval.boxSet K) (NonemptyInterval.boxSet K')) :
    AEDisjoint volume (NonemptyInterval.boxSet K) (⋃ K' ∈ s, NonemptyInterval.boxSet K') := by
  change volume (NonemptyInterval.boxSet K ∩ ⋃ K' ∈ s, NonemptyInterval.boxSet K') = 0
  rw [inter_iUnion₂]
  refine le_antisymm ?_ bot_le
  calc volume (⋃ K' ∈ s, NonemptyInterval.boxSet K ∩ NonemptyInterval.boxSet K')
      ≤ ∑ K' ∈ s, volume (NonemptyInterval.boxSet K ∩ NonemptyInterval.boxSet K') :=
        measure_biUnion_finset_le s _
    _ = ∑ _K' ∈ s, 0 := Finset.sum_congr rfl fun K' hK' ↦ hs K' hK'
    _ = 0 := by simp

private lemma setIntegral_finset_boxSet {d : ℕ} (s : Finset (Fin d → NonemptyInterval ℝ))
    {f : (Fin d → ℝ) → ℝ} (hf : ∀ K ∈ s, IntegrableOn f (NonemptyInterval.boxSet K) volume)
    (hd : (s : Set (Fin d → NonemptyInterval ℝ)).Pairwise
      fun K₁ K₂ ↦ AEDisjoint volume (NonemptyInterval.boxSet K₁) (NonemptyInterval.boxSet K₂)) :
    ∫ x in (⋃ K ∈ s, NonemptyInterval.boxSet K), f x =
      ∑ K ∈ s, ∫ x in NonemptyInterval.boxSet K, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert K s hK ih =>
    have hd_s : (s : Set (Fin d → NonemptyInterval ℝ)).Pairwise
        fun K₁ K₂ ↦ AEDisjoint volume (NonemptyInterval.boxSet K₁) (NonemptyInterval.boxSet K₂) :=
      hd.mono (by simp)
    have hf_s : ∀ K' ∈ s, IntegrableOn f (NonemptyInterval.boxSet K') volume :=
      fun K' hK' ↦ hf K' (Finset.mem_insert_of_mem hK')
    have hdisj : AEDisjoint volume (NonemptyInterval.boxSet K)
        (⋃ K' ∈ s, NonemptyInterval.boxSet K') :=
      aedisjoint_boxSet_biUnion fun K' hK' ↦
        hd (Finset.mem_insert_self K s) (Finset.mem_insert_of_mem hK') (fun h ↦ hK (h ▸ hK'))
    have hmeasU : NullMeasurableSet (⋃ K' ∈ s, NonemptyInterval.boxSet K') volume :=
      (Finset.measurableSet_biUnion s fun K' _ ↦ measurableSet_boxSet K').nullMeasurableSet
    have hintK : IntegrableOn f (NonemptyInterval.boxSet K) volume :=
      hf K (Finset.mem_insert_self K s)
    have hintU : IntegrableOn f (⋃ K' ∈ s, NonemptyInterval.boxSet K') volume :=
      integrableOn_finset_iUnion.mpr hf_s
    rw [Finset.set_biUnion_insert, setIntegral_union₀ hdisj hmeasU hintK hintU,
      Finset.sum_insert hK, ih hf_s hd_s]

/-- Additivity of the Lebesgue integral over any box partition `P` of `Ω`. -/
theorem setIntegral_boxPartition {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    (P : BoxPartition Ω) {f : (Fin d → ℝ) → ℝ}
    (hf : ContinuousOn f (NonemptyInterval.boxSet Ω)) :
    ∫ x in NonemptyInterval.boxSet Ω, f x =
      ∑ K ∈ P.boxes, ∫ x in NonemptyInterval.boxSet K, f x := by
  have hintΩ : IntegrableOn f (NonemptyInterval.boxSet Ω) volume :=
    hf.integrableOn_compact (NonemptyInterval.isCompact_boxSet Ω)
  have hint : ∀ K ∈ P.boxes, IntegrableOn f (NonemptyInterval.boxSet K) volume := fun K hK ↦
    hintΩ.mono_set (NonemptyInterval.boxSet_mono (P.le_domain K hK))
  rw [← P.cover]
  exact setIntegral_finset_boxSet P.boxes hint P.pairwise_aeDisjoint

/-- The sum of subbox Lebesgue volumes equals `boxVolume Ω`. -/
theorem sum_boxVolume_eq {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ} (P : BoxPartition Ω) :
    ∑ K ∈ P.boxes, boxVolume K = boxVolume Ω := by
  have hmeas : volume (⋃ K ∈ P.boxes, NonemptyInterval.boxSet K) =
      ∑ K ∈ P.boxes, volume (NonemptyInterval.boxSet K) :=
    measure_biUnion_finset₀ P.pairwise_aeDisjoint fun K _ ↦
      (measurableSet_boxSet K).nullMeasurableSet
  rw [P.cover] at hmeas
  have hreal := congrArg ENNReal.toReal hmeas
  rw [volume_boxSet_toReal, ENNReal.toReal_sum fun K _ ↦ volume_boxSet_ne_top K] at hreal
  simp_rw [volume_boxSet_toReal] at hreal
  exact hreal.symm

/-! ### Quadrature Rules, Degree of Exactness, and Midpoint Rule -/

/-- A local quadrature rule `ℐ(f, K) = ∑ i, w_i(K) f(x_i(K))` on subboxes `K ≤ Ω`
(Definition `def: quadrature rule`). -/
structure QuadratureRule (d : ℕ) (Ω : Fin d → NonemptyInterval ℝ) where
  /-- Number of quadrature nodes on box `K`. -/
  numPoints : (Fin d → NonemptyInterval ℝ) → ℕ
  /-- Quadrature weights on box `K`. -/
  weights : (K : Fin d → NonemptyInterval ℝ) → Fin (numPoints K) → ℝ
  /-- Quadrature nodes on box `K`. -/
  nodes : (K : Fin d → NonemptyInterval ℝ) → Fin (numPoints K) → Fin d → ℝ
  /-- Every node lies in `boxSet K` whenever `K ≤ Ω`. -/
  mem_box : ∀ K, K ≤ Ω → ∀ i, nodes K i ∈ NonemptyInterval.boxSet K

/-- Evaluation `ℐ(f, K) = ∑ i, w_i(K) f(x_i(K))` of a quadrature rule. -/
@[expose] def QuadratureRule.eval {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    (I : QuadratureRule d Ω) (f : (Fin d → ℝ) → ℝ)
    (K : Fin d → NonemptyInterval ℝ) : ℝ :=
  ∑ i : Fin (I.numPoints K), I.weights K i * f (I.nodes K i)

lemma QuadratureRule.eval_def {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    (I : QuadratureRule d Ω) (f : (Fin d → ℝ) → ℝ)
    (K : Fin d → NonemptyInterval ℝ) :
    I.eval f K = ∑ i : Fin (I.numPoints K), I.weights K i * f (I.nodes K i) := rfl

/-- Exactness of `I` on a class of integrands `F` over every subbox `K ≤ Ω`
(Definition `def: quadrature rule`). -/
def QuadratureRule.IsExactFor {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    (I : QuadratureRule d Ω) (F : Set ((Fin d → ℝ) → ℝ)) : Prop :=
  ∀ f ∈ F, ∀ K, K ≤ Ω → I.eval f K = ∫ x in NonemptyInterval.boxSet K, f x

lemma QuadratureRule.isExactFor_iff {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    (I : QuadratureRule d Ω) (F : Set ((Fin d → ℝ) → ℝ)) :
    I.IsExactFor F ↔
      ∀ f ∈ F, ∀ K, K ≤ Ω → I.eval f K = ∫ x in NonemptyInterval.boxSet K, f x := Iff.rfl

/-- Exactness degree (precision) `m`: exact on multivariate polynomials of total degree `≤ m`,
and not exact on all multivariate polynomials of total degree `≤ m + 1`. -/
def QuadratureRule.HasDegreeOfExactness {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    (I : QuadratureRule d Ω) (m : ℕ) : Prop :=
  I.IsExactFor {f | ∃ p : MvPolynomial (Fin d) ℝ, p.totalDegree ≤ m ∧
      f = fun x ↦ MvPolynomial.eval x p} ∧
    ¬ I.IsExactFor {f | ∃ p : MvPolynomial (Fin d) ℝ, p.totalDegree ≤ m + 1 ∧
      f = fun x ↦ MvPolynomial.eval x p}

lemma QuadratureRule.hasDegreeOfExactness_iff {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    (I : QuadratureRule d Ω) (m : ℕ) :
    I.HasDegreeOfExactness m ↔
      I.IsExactFor {f | ∃ p : MvPolynomial (Fin d) ℝ, p.totalDegree ≤ m ∧
        f = fun x ↦ MvPolynomial.eval x p} ∧
      ¬ I.IsExactFor {f | ∃ p : MvPolynomial (Fin d) ℝ, p.totalDegree ≤ m + 1 ∧
        f = fun x ↦ MvPolynomial.eval x p} := Iff.rfl

/-- A quadrature rule has nonnegative weights and integrates constants exactly on all `K ≤ Ω`. -/
def QuadratureRule.IsPositiveWeightExactConst {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    (I : QuadratureRule d Ω) : Prop :=
  (∀ K, K ≤ Ω → ∀ i, 0 ≤ I.weights K i) ∧
    I.IsExactFor (Set.range fun c : ℝ ↦ (fun _ : Fin d → ℝ ↦ c))

lemma QuadratureRule.isPositiveWeightExactConst_iff {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    (I : QuadratureRule d Ω) :
    I.IsPositiveWeightExactConst ↔
      (∀ K, K ≤ Ω → ∀ i, 0 ≤ I.weights K i) ∧
        I.IsExactFor (Set.range fun c : ℝ ↦ (fun _ : Fin d → ℝ ↦ c)) := Iff.rfl

theorem QuadratureRule.eval_const_eq_mul_boxVolume {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    {I : QuadratureRule d Ω} (hI : I.IsPositiveWeightExactConst)
    {K : Fin d → NonemptyInterval ℝ} (hK : K ≤ Ω) (c : ℝ) :
    I.eval (fun _ ↦ c) K = c * boxVolume K := by
  have hex := hI.2 (fun _ ↦ c) ⟨c, rfl⟩ K hK
  rw [hex, setIntegral_const, smul_eq_mul, Measure.real_def, volume_boxSet_toReal, mul_comm]

theorem QuadratureRule.sum_weights_eq_boxVolume {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    {I : QuadratureRule d Ω} (hI : I.IsPositiveWeightExactConst)
    {K : Fin d → NonemptyInterval ℝ} (hK : K ≤ Ω) :
    ∑ i : Fin (I.numPoints K), I.weights K i = boxVolume K := by
  have h1 := QuadratureRule.eval_const_eq_mul_boxVolume hI hK 1
  simpa [QuadratureRule.eval_def] using h1

/-- If `I` has nonnegative weights and is exact for constants, and `F` encloses `f` on `K ≤ Ω`,
then `I.eval f K` lies inside `[(F K).fst * vol(K), (F K).snd * vol(K)] = F(K) vol(K)`. -/
theorem QuadratureRule.eval_mem_enclosure_mul_vol {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    {I : QuadratureRule d Ω} (hI : I.IsPositiveWeightExactConst)
    {f : (Fin d → ℝ) → ℝ} {F : (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ}
    (hF : NonemptyInterval.IsBoxIntervalEnclosure₁ Ω f F)
    {K : Fin d → NonemptyInterval ℝ} (hK : K ≤ Ω) :
    (F K).fst * boxVolume K ≤ I.eval f K ∧
      I.eval f K ≤ (F K).snd * boxVolume K ∧
      I.eval f K ∈ F K * NonemptyInterval.pure (boxVolume K) := by
  rw [NonemptyInterval.isBoxIntervalEnclosure₁_iff] at hF
  have hw := hI.1 K hK
  have hsum := QuadratureRule.sum_weights_eq_boxVolume hI hK
  have hlo : (F K).fst * boxVolume K ≤ I.eval f K := by
    calc (F K).fst * boxVolume K
        = ∑ i : Fin (I.numPoints K), I.weights K i * (F K).fst := by
          rw [← Finset.sum_mul, hsum, mul_comm]
      _ ≤ ∑ i : Fin (I.numPoints K), I.weights K i * f (I.nodes K i) :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hF.2 K hK _ (I.mem_box K hK i)).1 (hw i)
      _ = I.eval f K := (QuadratureRule.eval_def I f K).symm
  have hhi : I.eval f K ≤ (F K).snd * boxVolume K := by
    calc I.eval f K
        = ∑ i : Fin (I.numPoints K), I.weights K i * f (I.nodes K i) :=
          QuadratureRule.eval_def I f K
      _ ≤ ∑ i : Fin (I.numPoints K), I.weights K i * (F K).snd :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hF.2 K hK _ (I.mem_box K hK i)).2 (hw i)
      _ = (F K).snd * boxVolume K := by rw [← Finset.sum_mul, hsum, mul_comm]
  have hmem_fst : (F K).fst * boxVolume K ∈ F K * NonemptyInterval.pure (boxVolume K) :=
    NonemptyInterval.mem_mul_of_mem (left_mem_Icc.mpr (F K).fst_le_snd)
      (NonemptyInterval.mem_pure.mpr rfl)
  have hmem_snd : (F K).snd * boxVolume K ∈ F K * NonemptyInterval.pure (boxVolume K) :=
    NonemptyInterval.mem_mul_of_mem (right_mem_Icc.mpr (F K).fst_le_snd)
      (NonemptyInterval.mem_pure.mpr rfl)
  refine ⟨hlo, hhi, le_trans hmem_fst.1 hlo, le_trans hhi hmem_snd.2⟩

/-- The single-point midpoint quadrature rule `ℐ(f, K) = vol(K) * f(mid(K))`. -/
noncomputable def midpointQuadratureRule (d : ℕ) (Ω : Fin d → NonemptyInterval ℝ) :
    QuadratureRule d Ω where
  numPoints _ := 1
  weights K _ := boxVolume K
  nodes K _ i := ((K i).fst + (K i).snd) / 2
  mem_box K _ _ i := by
    change (K i).fst ≤ ((K i).fst + (K i).snd) / 2 ∧ ((K i).fst + (K i).snd) / 2 ≤ (K i).snd
    constructor <;> linarith [(K i).fst_le_snd]

@[simp]
theorem midpointQuadratureRule_eval {d : ℕ} (Ω : Fin d → NonemptyInterval ℝ)
    (f : (Fin d → ℝ) → ℝ) (K : Fin d → NonemptyInterval ℝ) :
    (midpointQuadratureRule d Ω).eval f K =
      boxVolume K * f (fun i ↦ ((K i).fst + (K i).snd) / 2) := by
  simp [QuadratureRule.eval_def, midpointQuadratureRule]

theorem isPositiveWeightExactConst_midpoint {d : ℕ} (Ω : Fin d → NonemptyInterval ℝ) :
    (midpointQuadratureRule d Ω).IsPositiveWeightExactConst := by
  refine ⟨fun K _ _ ↦ boxVolume_nonneg K, ?_⟩
  rintro _ ⟨c, rfl⟩ K _
  rw [midpointQuadratureRule_eval, setIntegral_const, smul_eq_mul, Measure.real_def,
    volume_boxSet_toReal, mul_comm]

private lemma boxSet_reflection_preimage {d : ℕ} (K : Fin d → NonemptyInterval ℝ) :
    (fun x : Fin d → ℝ ↦ fun i ↦ (K i).fst + (K i).snd - x i) ⁻¹' NonemptyInterval.boxSet K =
      NonemptyInterval.boxSet K := by
  ext x
  simp only [Set.mem_preimage, NonemptyInterval.mem_boxSet_iff]
  refine forall_congr' fun i ↦ ?_
  change ((K i).fst ≤ (K i).fst + (K i).snd - x i ∧
    (K i).fst + (K i).snd - x i ≤ (K i).snd) ↔ ((K i).fst ≤ x i ∧ x i ≤ (K i).snd)
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma setIntegral_coord_eq_mid_mul_vol {d : ℕ} (K : Fin d → NonemptyInterval ℝ)
    (j : Fin d) :
    ∫ x in NonemptyInterval.boxSet K, x j =
      (((K j).fst + (K j).snd) / 2) * boxVolume K := by
  let T : (Fin d → ℝ) → Fin d → ℝ := fun x i ↦ ((K i).fst + (K i).snd) - x i
  let e : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) :=
    (Homeomorph.piCongrRight fun i ↦ Homeomorph.subLeft ((K i).fst + (K i).snd)).toMeasurableEquiv
  have he_coe : (e : (Fin d → ℝ) → (Fin d → ℝ)) = T := rfl
  have hneg : MeasurePreserving (fun x : ℝ ↦ -x) volume volume := by
    refine ⟨measurable_neg, ?_⟩
    have hmul := Real.map_volume_mul_left (by norm_num : (-1 : ℝ) ≠ 0)
    have hfn : ((-1 : ℝ) * ·) = (fun x : ℝ ↦ -x) := funext fun x ↦ by ring
    rw [hfn, abs_inv, abs_neg, abs_one, inv_one, ENNReal.ofReal_one, one_smul] at hmul
    exact hmul
  have hsub : ∀ i : Fin d,
      MeasurePreserving (fun x : ℝ ↦ ((K i).fst + (K i).snd) - x) volume volume := fun i ↦ by
    simpa [sub_eq_add_neg, Function.comp_def] using
      (MeasureTheory.measurePreserving_add_left volume ((K i).fst + (K i).snd)).comp hneg
  have hmp : MeasurePreserving e volume volume :=
    MeasureTheory.measurePreserving_pi (fun _ : Fin d ↦ (volume : Measure ℝ))
      (fun _ : Fin d ↦ (volume : Measure ℝ)) hsub
  have hpre : (e ⁻¹' NonemptyInterval.boxSet K) = NonemptyInterval.boxSet K := by
    rw [he_coe]
    exact boxSet_reflection_preimage K
  have hinv := hmp.setIntegral_preimage_emb e.measurableEmbedding
    (fun x : Fin d → ℝ ↦ x j) (NonemptyInterval.boxSet K)
  rw [hpre] at hinv
  have hT_int : ∫ x in NonemptyInterval.boxSet K, T x j =
      ∫ x in NonemptyInterval.boxSet K, x j := by
    simpa [he_coe] using hinv
  have hconst : ∫ _x in NonemptyInterval.boxSet K, ((K j).fst + (K j).snd) =
      ((K j).fst + (K j).snd) * boxVolume K := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_boxSet_toReal, mul_comm]
  have hint_c : IntegrableOn (fun _x : Fin d → ℝ ↦ (K j).fst + (K j).snd)
      (NonemptyInterval.boxSet K) volume :=
    continuousOn_const.integrableOn_compact (NonemptyInterval.isCompact_boxSet K)
  have hint_x : IntegrableOn (fun x : Fin d → ℝ ↦ x j) (NonemptyInterval.boxSet K) volume :=
    (continuous_apply j).continuousOn.integrableOn_compact (NonemptyInterval.isCompact_boxSet K)
  have hsplit : ∫ x in NonemptyInterval.boxSet K, T x j =
      ((K j).fst + (K j).snd) * boxVolume K - ∫ x in NonemptyInterval.boxSet K, x j := by
    change ∫ x in NonemptyInterval.boxSet K, (((K j).fst + (K j).snd) - x j) = _
    rw [integral_sub hint_c hint_x, hconst]
  linarith

private lemma mvPolynomial_eval_totalDegree_le_one {d : ℕ} (p : MvPolynomial (Fin d) ℝ)
    (hp : p.totalDegree ≤ 1) (x : Fin d → ℝ) :
    MvPolynomial.eval x p =
      p.coeff 0 + ∑ j : Fin d, p.coeff (Finsupp.single j 1) * x j := by
  classical
  rw [MvPolynomial.eval_eq']
  have hsub : p.support ⊆ insert 0 (Finset.univ.image fun j : Fin d ↦ Finsupp.single j 1) := by
    intro m hm
    have hmdeg : (∑ i ∈ m.support, m i) ≤ 1 := by
      have hmle := Finset.le_sup (f := fun s : Fin d →₀ ℕ ↦ ∑ i ∈ s.support, s i) hm
      exact hmle.trans hp
    by_cases hsupp : m.support = ∅
    · rw [Finset.mem_insert]
      left
      exact Finsupp.support_eq_empty.mp hsupp
    · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hsupp
      have hmj_pos : 1 ≤ m j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
      have hmj_le : m j ≤ ∑ i ∈ m.support, m i := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj
      have hmj : m j = 1 := le_antisymm (hmj_le.trans hmdeg) hmj_pos
      have hother : ∀ i ≠ j, m i = 0 := by
        intro i hij
        by_contra hmi
        have hi_mem : i ∈ m.support := Finsupp.mem_support_iff.mpr hmi
        have hsum_ge : m i + m j ≤ ∑ k ∈ m.support, m k :=
          Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _) hi_mem hj hij
        have := hsum_ge.trans hmdeg
        omega
      rw [Finset.mem_insert, Finset.mem_image]
      right
      refine ⟨j, Finset.mem_univ j, ?_⟩
      ext i
      by_cases hi : i = j
      · subst hi; simp [hmj]
      · rw [Finsupp.single_eq_of_ne hi, hother i hi]
  rw [Finset.sum_subset hsub (fun m _ hm ↦ by simp [MvPolynomial.notMem_support_iff.mp hm])]
  have h0not : (0 : Fin d →₀ ℕ) ∉ Finset.univ.image (fun j : Fin d ↦ Finsupp.single j 1) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro j hj
    have := congrArg (fun f : Fin d →₀ ℕ ↦ f j) hj
    simp at this
  rw [Finset.sum_insert h0not]
  have h0prod : (∏ i : Fin d, x i ^ ((0 : Fin d →₀ ℕ) i)) = 1 := by simp
  rw [h0prod, mul_one,
    Finset.sum_image (fun j₁ _ j₂ _ h ↦ by
      by_contra hne
      have := congrArg (fun f : Fin d →₀ ℕ ↦ f j₁) h
      simp [Finsupp.single_eq_of_ne hne] at this)]
  refine congrArg (p.coeff 0 + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  have hjprod : (∏ i : Fin d, x i ^ (Finsupp.single j 1 i)) = x j := by
    rw [Finset.prod_eq_single j (fun i _ hij ↦ by simp [Finsupp.single_eq_of_ne hij])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    simp
  rw [hjprod]

private lemma integrableOn_finset_sum {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} {t : Set α}
    (hf : ∀ i ∈ s, IntegrableOn (f i) t μ) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) t μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma setIntegral_finset_sum {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} {t : Set α}
    (hf : ∀ i ∈ s, IntegrableOn (f i) t μ) :
    ∫ x in t, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x in t, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
      (integrableOn_finset_sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

theorem midpointQuadratureRule_hasDegreeOfExactness_one {d : ℕ} (hd : 0 < d)
    {Ω : Fin d → NonemptyInterval ℝ} (hΩ : ∀ i, (Ω i).fst < (Ω i).snd) :
    (midpointQuadratureRule d Ω).HasDegreeOfExactness 1 := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩ K _
    have hfun : (fun x : Fin d → ℝ ↦ MvPolynomial.eval x p) =
        fun x ↦ p.coeff 0 + ∑ j : Fin d, p.coeff (Finsupp.single j 1) * x j :=
      funext (mvPolynomial_eval_totalDegree_le_one p hp)
    rw [hfun, midpointQuadratureRule_eval]
    have hint_c : IntegrableOn (fun _ : Fin d → ℝ ↦ p.coeff 0)
        (NonemptyInterval.boxSet K) volume :=
      continuousOn_const.integrableOn_compact (NonemptyInterval.isCompact_boxSet K)
    have hcont_j :
        ∀ j : Fin d, Continuous (fun x : Fin d → ℝ ↦ p.coeff (Finsupp.single j 1) * x j) :=
      fun j ↦ continuous_const.mul (continuous_apply j)
    have hint_j : ∀ j ∈ (Finset.univ : Finset (Fin d)),
        IntegrableOn (fun x : Fin d → ℝ ↦ p.coeff (Finsupp.single j 1) * x j)
          (NonemptyInterval.boxSet K) volume := fun j _ ↦
      (hcont_j j).continuousOn.integrableOn_compact (NonemptyInterval.isCompact_boxSet K)
    have hint_s : IntegrableOn (fun x : Fin d → ℝ ↦ ∑ j : Fin d, p.coeff (Finsupp.single j 1) * x j)
        (NonemptyInterval.boxSet K) volume :=
      integrableOn_finset_sum Finset.univ hint_j
    rw [integral_add hint_c hint_s, setIntegral_const, smul_eq_mul, Measure.real_def,
      volume_boxSet_toReal, setIntegral_finset_sum _ hint_j]
    simp_rw [integral_const_mul, setIntegral_coord_eq_mid_mul_vol]
    rw [mul_add, Finset.mul_sum]
    ring_nf
  · intro hex
    let i0 : Fin d := ⟨0, hd⟩
    set mid0 : ℝ := ((Ω i0).fst + (Ω i0).snd) / 2
    let p : MvPolynomial (Fin d) ℝ := (MvPolynomial.X i0 - MvPolynomial.C mid0) ^ 2
    have hp_deg : p.totalDegree ≤ 2 := by
      have hsub_deg :
          (MvPolynomial.X i0 - MvPolynomial.C mid0 : MvPolynomial (Fin d) ℝ).totalDegree ≤ 1 := by
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
        · exact (MvPolynomial.totalDegree_X i0).le
        · simp
      calc p.totalDegree ≤ 2 * (MvPolynomial.X i0 - MvPolynomial.C mid0).totalDegree :=
            MvPolynomial.totalDegree_pow _ 2
        _ ≤ 2 * 1 := by omega
    have heq := hex (fun x ↦ MvPolynomial.eval x p) ⟨p, hp_deg, rfl⟩ Ω le_rfl
    have heval0 : (midpointQuadratureRule d Ω).eval (fun x ↦ MvPolynomial.eval x p) Ω = 0 := by
      rw [midpointQuadratureRule_eval]
      simp [p, mid0]
    let f : (Fin d → ℝ) → ℝ := fun x ↦ (x i0 - mid0) ^ 2
    have hfp : (fun x ↦ MvPolynomial.eval x p) = f := by
      ext x; simp [p, f]
    rw [heval0, hfp] at heq
    have hmid_lt : mid0 < (Ω i0).snd := by dsimp [mid0]; linarith [hΩ i0]
    have hfst_lt_mid : (Ω i0).fst < mid0 := by dsimp [mid0]; linarith [hΩ i0]
    let Kpos : Fin d → NonemptyInterval ℝ := fun i ↦
      if i = i0 then ⟨((mid0 + (Ω i0).snd) / 2, (Ω i0).snd), by linarith⟩
      else Ω i
    have hKpos_le : Kpos ≤ Ω := fun i ↦ by
      by_cases hi : i = i0
      · subst hi
        change (mid0 + (Ω i0).snd) / 2 ≥ (Ω i0).fst ∧ (Ω i0).snd ≤ (Ω i0).snd
        exact ⟨by linarith, le_rfl⟩
      · simp [Kpos, hi]
    have hvol_pos : 0 < boxVolume Kpos := by
      refine Finset.prod_pos fun i _ ↦ ?_
      by_cases hi : i = i0
      · subst hi
        change 0 < (Ω i0).snd - (mid0 + (Ω i0).snd) / 2
        linarith
      · simpa [Kpos, hi, NonemptyInterval.length] using sub_pos.mpr (hΩ i)
    set c : ℝ := (((Ω i0).snd - mid0) / 2) ^ 2
    have hc_pos : 0 < c := sq_pos_of_pos (by linarith)
    have hmono : c * boxVolume Kpos ≤ ∫ x in NonemptyInterval.boxSet Kpos, f x := by
      have hlow : ∫ _x in NonemptyInterval.boxSet Kpos, c = c * boxVolume Kpos := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_boxSet_toReal, mul_comm]
      rw [← hlow]
      refine setIntegral_mono_on
        (continuousOn_const.integrableOn_compact (NonemptyInterval.isCompact_boxSet Kpos))
        ((by continuity : Continuous f).continuousOn.integrableOn_compact
          (NonemptyInterval.isCompact_boxSet Kpos))
        (measurableSet_boxSet Kpos) fun x hx ↦ ?_
      have hx0 := hx i0
      simp only [Kpos, ↓reduceIte] at hx0
      have hdist : ((Ω i0).snd - mid0) / 2 ≤ x i0 - mid0 := by
        change (mid0 + (Ω i0).snd) / 2 ≤ x i0 ∧ x i0 ≤ (Ω i0).snd at hx0
        linarith
      have hnn : 0 ≤ ((Ω i0).snd - mid0) / 2 := by linarith
      exact sq_le_sq' (by linarith) hdist
    have hsub_ae : NonemptyInterval.boxSet Kpos ≤ᵐ[volume] NonemptyInterval.boxSet Ω :=
      ae_subset.mpr
        (by rw [Set.sdiff_eq_empty.mpr (NonemptyInterval.boxSet_mono hKpos_le), measure_empty])
    have hint_sub : ∫ x in NonemptyInterval.boxSet Kpos, f x ≤
        ∫ x in NonemptyInterval.boxSet Ω, f x :=
      setIntegral_mono_set
        ((by continuity : Continuous f).continuousOn.integrableOn_compact
          (NonemptyInterval.isCompact_boxSet Ω))
        (Filter.Eventually.of_forall fun x ↦ sq_nonneg _) hsub_ae
    linarith [mul_pos hc_pos hvol_pos]

end Papers.arxiv_2603_06431

end
