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
public import Papers.arxiv_2603_06431.BoxPartitionAndQuadrature
public import Papers.arxiv_2603_06431.SobolevAndBoxes

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive Quadrature, Certification, and Linear Convergence

Formalizes the adaptive quadrature algorithm and Subsection 3.1 (`Certification and convergence`)
of Gründler–Maibaum–Petersen (`arXiv:2603.06431` v2):
1. Problem instances `ProblemInstance`, iterate states `QuadIterate`, marking/refinement rules,
   algorithm instances `AlgorithmInstance`, and Algorithms 1–3 (`initIterate`, `stepIterate`,
   `adaQuad`).
2. Certifiable pairs (`IsCertifiablePair`, Proposition `prop: certificate`) proving
   `|∫_Ω f - Q_n| ≤ η_n` for all `n`.
3. Converging pairs (`IsConvergingPair`, Proposition `prop: convergence`) proving geometric error
   decay `η_{n+1} ≤ (1 - θ (1 - ρ)) η_n` and `η_n → 0`.
-/

public section

namespace Papers.arxiv_2603_06431

open MeasureTheory Set Filter
open scoped Topology

/-! ### Problem Instances, Iterates, Algorithm Instances, and `AdaQuad` -/

/-- A certified adaptive quadrature problem instance `(f, F, Ω)`
(Section 3, `P = (f, F, Ω)`). -/
structure ProblemInstance {d : ℕ} (Ω : Fin d → NonemptyInterval ℝ) where
  /-- Scalar integrand `f : Ω → ℝ`. -/
  integrand : (Fin d → ℝ) → ℝ
  /-- Box interval enclosure `F : 𝕀ℝ^d ∩ 2^Ω → 𝕀ℝ` of `f`. -/
  enclosure : (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ
  /-- Proof that `enclosure` is a box interval enclosure of `integrand` on `Ω`. -/
  isEnclosure : NonemptyInterval.IsBoxIntervalEnclosure₁ Ω integrand enclosure

/-- Adaptive quadrature iterate `S = (𝒫, 𝒬, ℰ)` storing the box partition, local quadrature
values, and local error bounds (`1ᵀ𝒬` and `1ᵀℰ`). -/
structure QuadIterate {d : ℕ} (Ω : Fin d → NonemptyInterval ℝ) where
  /-- Current box partition `𝒫` of `Ω`. -/
  partition : BoxPartition Ω
  /-- Local quadrature value `Q_K` assigned to each box `K`. -/
  quad : (Fin d → NonemptyInterval ℝ) → ℝ
  /-- Local error bound `η_K` assigned to each box `K`. -/
  err : (Fin d → NonemptyInterval ℝ) → ℝ

/-- Sum `1ᵀ𝒬 = ∑_{K ∈ 𝒫} Q_K` of local quadrature values. -/
@[expose] def QuadIterate.totalQuad {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    (S : QuadIterate Ω) : ℝ :=
  ∑ K ∈ S.partition.boxes, S.quad K

lemma QuadIterate.totalQuad_def {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ} (S : QuadIterate Ω) :
    S.totalQuad = ∑ K ∈ S.partition.boxes, S.quad K := rfl

/-- Sum `1ᵀℰ = ∑_{K ∈ 𝒫} η_K` of local error bounds. -/
@[expose] def QuadIterate.totalErr {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    (S : QuadIterate Ω) : ℝ :=
  ∑ K ∈ S.partition.boxes, S.err K

lemma QuadIterate.totalErr_def {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ} (S : QuadIterate Ω) :
    S.totalErr = ∑ K ∈ S.partition.boxes, S.err K := rfl

/-- A marking rule `ℳ(𝒫, η) ⊆ 𝒫` selecting boxes for refinement. -/
abbrev MarkingRule (d : ℕ) : Type :=
  Finset (Fin d → NonemptyInterval ℝ) →
    ((Fin d → NonemptyInterval ℝ) → ℝ) → Finset (Fin d → NonemptyInterval ℝ)

/-- A refinement rule `ℛ(K)` returning a `BoxPartition` of any box `K`. -/
abbrev RefinementRule (d : ℕ) : Type :=
  (K : Fin d → NonemptyInterval ℝ) → BoxPartition K

/-- An adaptive quadrature algorithm instance `A = (ℐ, ℳ, ℛ)`. -/
structure AlgorithmInstance {d : ℕ} (Ω : Fin d → NonemptyInterval ℝ) where
  /-- Local quadrature rule `ℐ`. -/
  quadRule : QuadratureRule d Ω
  /-- Marking rule `ℳ`. -/
  mark : MarkingRule d
  /-- Refinement rule `ℛ`. -/
  refine : RefinementRule d

/-- Algorithm 1 (`Init_A(P)`): initializes `S₀` with the trivial partition `{Ω}`, local
quadrature `ℐ(f, Ω)`, and local error bound `w(F(Ω)) vol(Ω)`. -/
@[expose] noncomputable def initIterate {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    (A : AlgorithmInstance Ω) (P : ProblemInstance Ω) : QuadIterate Ω where
  partition := BoxPartition.trivial Ω
  quad K := A.quadRule.eval P.integrand K
  err K := (P.enclosure K).length * boxVolume K

/-- Algorithm 2 (`Step_A(S_n, P)`): marks boxes, refines marked boxes with `ℛ`, and updates
quadrature values and local error bounds on newly refined boxes. -/
@[expose] noncomputable def stepIterate {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    (A : AlgorithmInstance Ω) (P : ProblemInstance Ω) (S : QuadIterate Ω) : QuadIterate Ω :=
  let marked := A.mark S.partition.boxes S.err ∩ S.partition.boxes
  let refined := marked.biUnion fun K ↦ (A.refine K).boxes
  ⟨S.partition.refineBoxes marked Finset.inter_subset_right A.refine,
    fun K ↦ if K ∈ refined then A.quadRule.eval P.integrand K else S.quad K,
    fun K ↦ if K ∈ refined then (P.enclosure K).length * boxVolume K else S.err K⟩

lemma stepIterate_partition {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    (A : AlgorithmInstance Ω) (P : ProblemInstance Ω) (S : QuadIterate Ω) :
    (stepIterate A P S).partition =
      S.partition.refineBoxes (A.mark S.partition.boxes S.err ∩ S.partition.boxes)
        Finset.inter_subset_right A.refine := rfl

/-- The `n`-th iterate `S_n` generated by `AdaQuad_n(P, A)` starting from `initIterate A P`. -/
@[expose] noncomputable def adaQuadIterate {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    (A : AlgorithmInstance Ω) (P : ProblemInstance Ω) : ℕ → QuadIterate Ω
  | 0 => initIterate A P
  | n + 1 => stepIterate A P (adaQuadIterate A P n)

/-- Algorithm 3 (`AdaQuad_n(P, A)`): returns `(Q_n, η_n) = (1ᵀ𝒬_n, 1ᵀℰ_n)`. -/
@[expose] noncomputable def adaQuad {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    (A : AlgorithmInstance Ω) (P : ProblemInstance Ω) (n : ℕ) : ℝ × ℝ :=
  let S := adaQuadIterate A P n
  (S.totalQuad, S.totalErr)

lemma adaQuadIterate_zero {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    (A : AlgorithmInstance Ω) (P : ProblemInstance Ω) :
    adaQuadIterate A P 0 = initIterate A P := rfl

lemma adaQuadIterate_succ {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    (A : AlgorithmInstance Ω) (P : ProblemInstance Ω) (n : ℕ) :
    adaQuadIterate A P (n + 1) = stepIterate A P (adaQuadIterate A P n) := rfl

lemma adaQuadIterate_quad_eq {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    (A : AlgorithmInstance Ω) (P : ProblemInstance Ω) (n : ℕ) :
    (adaQuadIterate A P n).quad = fun K ↦ A.quadRule.eval P.integrand K := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext K
    rw [adaQuadIterate_succ]
    dsimp [stepIterate]
    split_ifs <;> simp [ih]

lemma adaQuadIterate_err_eq {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    (A : AlgorithmInstance Ω) (P : ProblemInstance Ω) (n : ℕ) :
    (adaQuadIterate A P n).err = fun K ↦ (P.enclosure K).length * boxVolume K := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext K
    rw [adaQuadIterate_succ]
    dsimp [stepIterate]
    split_ifs <;> simp [ih]

theorem adaQuad_fst_eq {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    (A : AlgorithmInstance Ω) (P : ProblemInstance Ω) (n : ℕ) :
    (adaQuad A P n).1 =
      ∑ K ∈ (adaQuadIterate A P n).partition.boxes, A.quadRule.eval P.integrand K := by
  change (adaQuadIterate A P n).totalQuad = _
  rw [QuadIterate.totalQuad_def, adaQuadIterate_quad_eq]

theorem adaQuad_snd_eq {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    (A : AlgorithmInstance Ω) (P : ProblemInstance Ω) (n : ℕ) :
    (adaQuad A P n).2 =
      ∑ K ∈ (adaQuadIterate A P n).partition.boxes, (P.enclosure K).length * boxVolume K := by
  change (adaQuadIterate A P n).totalErr = _
  rw [QuadIterate.totalErr_def, adaQuadIterate_err_eq]

@[simp]
theorem adaQuad_snd_nonneg {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    (A : AlgorithmInstance Ω) (P : ProblemInstance Ω) (n : ℕ) :
    0 ≤ (adaQuad A P n).2 := by
  rw [adaQuad_snd_eq]
  exact Finset.sum_nonneg fun K _ ↦ mul_nonneg (P.enclosure K).length_nonneg (boxVolume_nonneg K)

/-! ### §3.1 Certification and Linear Convergence -/

/-- A certifiable problem–algorithm pair `(P, A)` satisfying the hypotheses of Proposition
`prop: certificate`: `P.integrand` is continuous on `boxSet Ω` and `A.quadRule` satisfies
Equation `eq: quadrature` (`ℐ(f, K) ∈ F(K) vol(K)` on every subbox `K ≤ Ω`). -/
def IsCertifiablePair {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    (P : ProblemInstance Ω) (A : AlgorithmInstance Ω) : Prop :=
  ContinuousOn P.integrand (NonemptyInterval.boxSet Ω) ∧
    ∀ K, K ≤ Ω →
      A.quadRule.eval P.integrand K ∈ P.enclosure K * NonemptyInterval.pure (boxVolume K)

lemma isCertifiablePair_iff {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    (P : ProblemInstance Ω) (A : AlgorithmInstance Ω) :
    IsCertifiablePair P A ↔
      ContinuousOn P.integrand (NonemptyInterval.boxSet Ω) ∧
        ∀ K, K ≤ Ω →
          A.quadRule.eval P.integrand K ∈ P.enclosure K * NonemptyInterval.pure (boxVolume K) :=
  Iff.rfl

/-- **Proposition `prop: certificate`**: For every certifiable pair `(P, A)` and every step
`n ∈ ℕ`, the quadrature error satisfies `|∫_Ω f(x) dx - Q_n| ≤ η_n`. -/
theorem certificate_bound {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    {P : ProblemInstance Ω} {A : AlgorithmInstance Ω}
    (hcert : IsCertifiablePair P A) (n : ℕ) :
    |(∫ x in NonemptyInterval.boxSet Ω, P.integrand x) - (adaQuad A P n).1| ≤
      (adaQuad A P n).2 := by
  rw [isCertifiablePair_iff] at hcert
  have hpart := setIntegral_boxPartition (adaQuadIterate A P n).partition hcert.1
  rw [hpart, adaQuad_fst_eq, adaQuad_snd_eq, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun K hK ↦ ?_)
  have hKΩ : K ≤ Ω := (adaQuadIterate A P n).partition.le_domain K hK
  have hEnc := (NonemptyInterval.isBoxIntervalEnclosure₁_iff _ _ _).mp P.isEnclosure
  have hquad := hcert.2 K hKΩ
  rw [NonemptyInterval.mul_pure, NonemptyInterval.smul_of_nonneg (boxVolume_nonneg K)] at hquad
  have hq_lo : (P.enclosure K).fst * boxVolume K ≤ A.quadRule.eval P.integrand K := by
    simpa [mul_comm] using hquad.1
  have hq_hi : A.quadRule.eval P.integrand K ≤ (P.enclosure K).snd * boxVolume K := by
    simpa [mul_comm] using hquad.2
  have hint_c1 : IntegrableOn (fun _ : Fin d → ℝ ↦ (P.enclosure K).fst)
      (NonemptyInterval.boxSet K) volume :=
    continuousOn_const.integrableOn_compact (NonemptyInterval.isCompact_boxSet K)
  have hint_c2 : IntegrableOn (fun _ : Fin d → ℝ ↦ (P.enclosure K).snd)
      (NonemptyInterval.boxSet K) volume :=
    continuousOn_const.integrableOn_compact (NonemptyInterval.isCompact_boxSet K)
  have hint_f : IntegrableOn P.integrand (NonemptyInterval.boxSet K) volume :=
    (hcert.1.mono (NonemptyInterval.boxSet_mono hKΩ)).integrableOn_compact
      (NonemptyInterval.isCompact_boxSet K)
  have hlo_int : (P.enclosure K).fst * boxVolume K ≤
      ∫ x in NonemptyInterval.boxSet K, P.integrand x := by
    have hconst : ∫ _x in NonemptyInterval.boxSet K, (P.enclosure K).fst =
        (P.enclosure K).fst * boxVolume K := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_boxSet_toReal, mul_comm]
    rw [← hconst]
    exact setIntegral_mono_on hint_c1 hint_f (measurableSet_boxSet K) fun x hx ↦
      (hEnc.2 K hKΩ x hx).1
  have hhi_int : ∫ x in NonemptyInterval.boxSet K, P.integrand x ≤
      (P.enclosure K).snd * boxVolume K := by
    have hconst : ∫ _x in NonemptyInterval.boxSet K, (P.enclosure K).snd =
        (P.enclosure K).snd * boxVolume K := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_boxSet_toReal, mul_comm]
    rw [← hconst]
    exact setIntegral_mono_on hint_f hint_c2 (measurableSet_boxSet K) fun x hx ↦
      (hEnc.2 K hKΩ x hx).2
  change |(∫ x in NonemptyInterval.boxSet K, P.integrand x) - A.quadRule.eval P.integrand K| ≤
    ((P.enclosure K).snd - (P.enclosure K).fst) * boxVolume K
  rw [abs_le]
  constructor <;> linarith

/-- A converging pair `(P, A)` with parameters `θ, ρ ∈ (0, 1)` satisfying the Dörfler bulk
marking condition `1ᵀ ℳ(ℰ) ≥ θ 1ᵀ ℰ` and local error reduction `∑_{K' ∈ ℛ(K)} η_{K'} ≤ ρ η_K`
(Proposition `prop: convergence`). -/
def IsConvergingPair {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    (P : ProblemInstance Ω) (A : AlgorithmInstance Ω) (θ ρ : ℝ) : Prop :=
  θ ∈ Ioo 0 1 ∧ ρ ∈ Ioo 0 1 ∧
    (∀ (P_part : BoxPartition Ω) (err : (Fin d → NonemptyInterval ℝ) → ℝ),
      (∀ K ∈ P_part.boxes, 0 ≤ err K) →
      A.mark P_part.boxes err ⊆ P_part.boxes ∧
        θ * (∑ K ∈ P_part.boxes, err K) ≤ ∑ K ∈ A.mark P_part.boxes err, err K) ∧
    (∀ K, K ≤ Ω →
      ∑ K' ∈ (A.refine K).boxes, (P.enclosure K').length * boxVolume K' ≤
        ρ * ((P.enclosure K).length * boxVolume K))

lemma isConvergingPair_iff {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    (P : ProblemInstance Ω) (A : AlgorithmInstance Ω) (θ ρ : ℝ) :
    IsConvergingPair P A θ ρ ↔
      θ ∈ Ioo 0 1 ∧ ρ ∈ Ioo 0 1 ∧
      (∀ (P_part : BoxPartition Ω) (err : (Fin d → NonemptyInterval ℝ) → ℝ),
        (∀ K ∈ P_part.boxes, 0 ≤ err K) →
        A.mark P_part.boxes err ⊆ P_part.boxes ∧
          θ * (∑ K ∈ P_part.boxes, err K) ≤ ∑ K ∈ A.mark P_part.boxes err, err K) ∧
      (∀ K, K ≤ Ω →
        ∑ K' ∈ (A.refine K).boxes, (P.enclosure K').length * boxVolume K' ≤
          ρ * ((P.enclosure K).length * boxVolume K)) := Iff.rfl

private lemma finset_sum_union_le {α : Type*} [DecidableEq α] (s t : Finset α)
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.insert_union, Finset.sum_insert ha]
    by_cases hat : a ∈ s ∪ t
    · rw [Finset.insert_eq_of_mem hat]
      linarith [hf a]
    · rw [Finset.sum_insert hat]
      linarith

private lemma finset_sum_biUnion_le {α β : Type*} [DecidableEq β] (s : Finset α)
    (g : α → Finset β) {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ y ∈ s.biUnion g, f y ≤ ∑ x ∈ s, ∑ y ∈ g x, f y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (finset_sum_union_le _ _ hf).trans (add_le_add le_rfl ih)

/-- One-step geometric error contraction `η_{n+1} ≤ (1 - θ (1 - ρ)) η_n`
(Proposition `prop: convergence`). -/
theorem convergence_step {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    {P : ProblemInstance Ω} {A : AlgorithmInstance Ω} {θ ρ : ℝ}
    (hconv : IsConvergingPair P A θ ρ) (n : ℕ) :
    (adaQuad A P (n + 1)).2 ≤ (1 - θ * (1 - ρ)) * (adaQuad A P n).2 := by
  rw [isConvergingPair_iff] at hconv
  rcases hconv with ⟨_, hρ, hmark, href⟩
  let S := adaQuadIterate A P n
  let η : (Fin d → NonemptyInterval ℝ) → ℝ := fun K ↦ (P.enclosure K).length * boxVolume K
  have hη_nonneg : ∀ K, 0 ≤ η K := fun K ↦
    mul_nonneg (P.enclosure K).length_nonneg (boxVolume_nonneg K)
  have hSerr : S.err = η := adaQuadIterate_err_eq A P n
  have hm := hmark S.partition S.err fun K _ ↦ by rw [hSerr]; exact hη_nonneg K
  have hinter : A.mark S.partition.boxes S.err ∩ S.partition.boxes =
      A.mark S.partition.boxes S.err := Finset.inter_eq_left.mpr hm.1
  let M := A.mark S.partition.boxes S.err
  have hPnext : (adaQuadIterate A P (n + 1)).partition.boxes =
      (S.partition.boxes \ M) ∪ M.biUnion fun K ↦ (A.refine K).boxes := by
    rw [adaQuadIterate_succ, stepIterate_partition, BoxPartition.refineBoxes_boxes]
    change (S.partition.boxes \ (A.mark S.partition.boxes S.err ∩ S.partition.boxes)) ∪
      (A.mark S.partition.boxes S.err ∩ S.partition.boxes).biUnion (fun K ↦ (A.refine K).boxes) =
      (S.partition.boxes \ M) ∪ M.biUnion fun K ↦ (A.refine K).boxes
    rw [hinter]
  rw [adaQuad_snd_eq, adaQuad_snd_eq, hPnext]
  have h1 : ∑ K' ∈ (S.partition.boxes \ M) ∪ M.biUnion (fun K ↦ (A.refine K).boxes), η K' ≤
      (∑ K' ∈ S.partition.boxes \ M, η K') +
        ∑ K' ∈ M.biUnion (fun K ↦ (A.refine K).boxes), η K' :=
    finset_sum_union_le _ _ hη_nonneg
  have h2 : ∑ K' ∈ S.partition.boxes \ M, η K' =
      (∑ K ∈ S.partition.boxes, η K) - ∑ K ∈ M, η K :=
    Finset.sum_sdiff_eq_sub hm.1
  have h3 : ∑ K' ∈ M.biUnion (fun K ↦ (A.refine K).boxes), η K' ≤
      ∑ K ∈ M, ∑ K' ∈ (A.refine K).boxes, η K' :=
    finset_sum_biUnion_le M (fun K ↦ (A.refine K).boxes) hη_nonneg
  have h4 : ∑ K ∈ M, ∑ K' ∈ (A.refine K).boxes, η K' ≤ ∑ K ∈ M, ρ * η K :=
    Finset.sum_le_sum fun K hKM ↦ href K (S.partition.le_domain K (hm.1 hKM))
  have h4' : ∑ K ∈ M, ρ * η K = ρ * ∑ K ∈ M, η K := (Finset.mul_sum _ _ _).symm
  have hM_bulk : θ * ∑ K ∈ S.partition.boxes, η K ≤ ∑ K ∈ M, η K := by
    simpa [M, hSerr] using hm.2
  have h1ρ : 0 ≤ 1 - ρ := by linarith [hρ.2]
  calc ∑ K' ∈ (S.partition.boxes \ M) ∪ M.biUnion (fun K ↦ (A.refine K).boxes), η K'
      ≤ (∑ K ∈ S.partition.boxes, η K - ∑ K ∈ M, η K) + ρ * ∑ K ∈ M, η K := by
        linarith [h1, h2, h3, h4, h4']
    _ = (∑ K ∈ S.partition.boxes, η K) - (1 - ρ) * ∑ K ∈ M, η K := by ring
    _ ≤ (∑ K ∈ S.partition.boxes, η K) - (1 - ρ) * (θ * ∑ K ∈ S.partition.boxes, η K) := by
        linarith [mul_le_mul_of_nonneg_left hM_bulk h1ρ]
    _ = (1 - θ * (1 - ρ)) * ∑ K ∈ S.partition.boxes, η K := by ring

/-- **Proposition `prop: convergence`**: The contraction factor `q = 1 - θ (1 - ρ)` lies in
`(0, 1)`, `η_n ≤ q^n η_0`, and `η_n → 0` as `n → ∞`. -/
theorem convergence_bound {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    {P : ProblemInstance Ω} {A : AlgorithmInstance Ω} {θ ρ : ℝ}
    (hconv : IsConvergingPair P A θ ρ) :
    let q := 1 - θ * (1 - ρ)
    q ∈ Ioo 0 1 ∧
      (∀ n : ℕ, (adaQuad A P n).2 ≤ q ^ n * (adaQuad A P 0).2) ∧
      Tendsto (fun n : ℕ ↦ (adaQuad A P n).2) atTop (𝓝 0) := by
  have hconv' := (isConvergingPair_iff P A θ ρ).mp hconv
  rcases hconv' with ⟨⟨hθ0, hθ1⟩, ⟨hρ0, hρ1⟩, _⟩
  set q := 1 - θ * (1 - ρ)
  have hq0 : 0 < q := by nlinarith
  have hq1 : q < 1 := by nlinarith
  have hbound : ∀ n : ℕ, (adaQuad A P n).2 ≤ q ^ n * (adaQuad A P 0).2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc (adaQuad A P (n + 1)).2 ≤ q * (adaQuad A P n).2 := convergence_step hconv n
        _ ≤ q * (q ^ n * (adaQuad A P 0).2) := mul_le_mul_of_nonneg_left ih hq0.le
        _ = q ^ (n + 1) * (adaQuad A P 0).2 := by rw [pow_succ']; ring
  have hlim : Tendsto (fun n : ℕ ↦ (adaQuad A P n).2) atTop (𝓝 0) := by
    have hpow :
        Tendsto (fun n : ℕ ↦ q ^ n * (adaQuad A P 0).2) atTop
          (𝓝 (0 * (adaQuad A P 0).2)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul tendsto_const_nhds
    rw [zero_mul] at hpow
    exact squeeze_zero (adaQuad_snd_nonneg A P) hbound hpow
  exact ⟨⟨hq0, hq1⟩, hbound, hlim⟩

end Papers.arxiv_2603_06431

end
