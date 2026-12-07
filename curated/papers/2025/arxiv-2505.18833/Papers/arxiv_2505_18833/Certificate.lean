module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas A. Henzinger, Kaushik Mallik, Pouya
   Sadeghi, Đorđe Žikelić, "Supermartingale Certificates for Quantitative Omega-regular
   Verification and Control", arXiv:2505.18833, https://arxiv.org/abs/2505.18833. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_18833.Product
public import Papers.arxiv_2505_18833.Supermartingale

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# LDBSM Certificates, Soundness (Theorem 1), and Incompleteness (Remark 1)

This module formalizes Section 3.2 of Henzinger, Mallik, Sadeghi, and Žikelić (`arXiv:2505.18833`):

- `SafetyCond`, `FiniteMemoryLDBSMCertificate`, and `LDBSMCertificate`: Definition 1
  (`def:certificate`), formalizing limit-deterministic Büchi supermartingale (LDBSM) certificates
  `(V^safe, V^live, I)` and their conditions (a)–(f).
- `ldbsm_soundness`: Theorem 1 (`thm:soundness`, equation `eq:soundness`), proving unconditionally
  under standard Lean axioms that any LDBSM certificate with
  `p ≤ 1 - exp(8 * η^S * ε^S / (M^S)²)` yields a Borel-measurable product controller
  `πProd = (π, π^𝒜)` such that for all `x₀ ∈ S.init`,
  `ℙ^{𝒮, π}_{x₀}[φ] ≥ ℙ^{𝒮^×, π^×}_{(x₀, q_init)}[Büchi(𝒳 × ℱ)] ≥ p`.
- `ldbsm_soundness_finiteMemory`: the finite-memory controller generalization used by the control
  synthesis algorithm in Section 4.
- `ldbsm_threshold_strict_lt_one` and `ranking_liveness_incomplete`: Remark 1
  (`rem:incompleteness`), proving both threshold incompleteness at `p = 1` and the incompleteness of
  (L1)+(L2) liveness/ranking supermartingales for almost-sure recurrence via an explicit
  heavy-tailed countdown SDS with probability-1 hitting and infinite expected hitting time.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2505_18833

/-! ## Definition 1: LDBSM Certificates (`def:certificate`) -/

/-- The safety condition `SafetyCond(x, q, a, q')` (Condition **S3+**) inside Definition 1
(`def:certificate`, conditions (e) and (f)). -/
def SafetyCond {X U W Q P : Type*} [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace W]
    (S : SDS X U W) (π : X × Q → U) (L : AtomicLabeling X P)
    (Vsafe : X × Q → ℝ) (inv : Set (X × Q)) (εS MS βS : ℝ)
    (x : X) (q : Q) (a : Set P) (q' : Q) : Prop :=
  L.label x = a ∧
  (∀ w : W, (S.f x (π (x, q)) w, q') ∈ inv) ∧
  (∫ w, Vsafe (S.f x (π (x, q)) w, q') ∂S.d) + εS ≤ Vsafe (x, q) ∧
  (∀ w : W, βS ≤ Vsafe (x, q) - Vsafe (S.f x (π (x, q)) w, q') ∧
    Vsafe (x, q) - Vsafe (S.f x (π (x, q)) w, q') ≤ βS + MS)

theorem safetyCond_iff {X U W Q P : Type*} [MeasurableSpace X] [MeasurableSpace U]
    [MeasurableSpace W] {S : SDS X U W} {π : X × Q → U} {L : AtomicLabeling X P}
    {Vsafe : X × Q → ℝ} {inv : Set (X × Q)} {εS MS βS : ℝ}
    {x : X} {q : Q} {a : Set P} {q' : Q} :
    SafetyCond S π L Vsafe inv εS MS βS x q a q' ↔
      L.label x = a ∧
      (∀ w : W, (S.f x (π (x, q)) w, q') ∈ inv) ∧
      (∫ w, Vsafe (S.f x (π (x, q)) w, q') ∂S.d) + εS ≤ Vsafe (x, q) ∧
      (∀ w : W, βS ≤ Vsafe (x, q) - Vsafe (S.f x (π (x, q)) w, q') ∧
        Vsafe (x, q) - Vsafe (S.f x (π (x, q)) w, q') ≤ βS + MS) :=
  Iff.rfl

/-- An LDBSM certificate `V = (V^safe, V^live, I)` for an SDS `S`, finite-memory (`Q`-indexed)
controller `π : X × Q → U`, LDBA `A`, and atomic labeling `L` (Definition 1, `def:certificate`).
Memoryless controllers `π₀ : X → U` are covered by the specialization `LDBSMCertificate`. -/
structure FiniteMemoryLDBSMCertificate {X U W Q P : Type*} [MeasurableSpace X] [MeasurableSpace U]
    [MeasurableSpace W] [MeasurableSpace Q]
    (S : SDS X U W) (π : X × Q → U) (A : LDBA Q (Set P)) (L : AtomicLabeling X P) where
  /-- Safety certificate component `V^safe : 𝒳 × Q → ℝ`. -/
  Vsafe : X × Q → ℝ
  /-- Liveness certificate component `V^live : 𝒳 × Q → ℝ`. -/
  Vlive : X × Q → ℝ
  /-- Supporting invariant `I ⊆ 𝒳 × Q`. -/
  inv : Set (X × Q)
  /-- Borel measurability of `V^safe`. -/
  measurable_Vsafe : Measurable Vsafe
  /-- Borel measurability of `V^live`. -/
  measurable_Vlive : Measurable Vlive
  /-- Borel measurability of `I`. -/
  measurableSet_inv : MeasurableSet inv
  /-- Safety initial threshold `η^S ≤ 0`. -/
  ηS : ℝ
  /-- Safety one-step expected decrease `ε^S > 0`. -/
  εS : ℝ
  /-- Safety bounded-difference interval width `M^S > 0`. -/
  MS : ℝ
  /-- Safety bounded-difference lower shift `β^S ∈ ℝ`. -/
  βS : ℝ
  /-- Liveness one-step expected decrease `ε^L > 0`. -/
  εL : ℝ
  /-- Liveness bounded expected increase at accepting states `M^L > 0`. -/
  ML : ℝ
  ηS_nonpos : ηS ≤ 0
  εS_pos : 0 < εS
  MS_pos : 0 < MS
  εL_pos : 0 < εL
  ML_pos : 0 < ML
  /-- Condition (a): `Init^× ⊆ I`. -/
  init_inv : ∀ x ∈ S.init, (x, A.qInit) ∈ inv
  /-- Condition (b) (S1): `∀ x ∈ Init, V^safe(x, q_init) ≤ η^S`. -/
  init_safe : ∀ x ∈ S.init, Vsafe (x, A.qInit) ≤ ηS
  /-- Condition (c) (S2): `∀ (x, q) ∈ (𝒳 × Q_reject) ∩ I, V^safe(x, q) ≥ 0`. -/
  reject_safe : ∀ x q, (x, q) ∈ inv → q ∈ A.rejectStates → 0 ≤ Vsafe (x, q)
  /-- Condition (d) (L1): `∀ (x, q) ∈ I, V^live(x, q) ≥ 0`. -/
  live_nonneg : ∀ p ∈ inv, 0 ≤ Vlive p
  /-- Condition (e) (S3+ ∧ L2): strict expected decrease of `V^live` with safety condition on
  non-accepting, non-rejecting states in `I ∩ {V^safe ≤ 0}`. -/
  cond_nonacc : ∀ x q, (x, q) ∈ inv → q ∉ A.accept → q ∉ A.rejectStates → Vsafe (x, q) ≤ 0 →
    ∃ a : Set P, ∃ q' : Q, A.Tr q a q' ∧
      SafetyCond S π L Vsafe inv εS MS βS x q a q' ∧
      Integrable (fun w ↦ Vlive (S.f x (π (x, q)) w, q')) S.d ∧
      (∫ w, Vlive (S.f x (π (x, q)) w, q') ∂S.d) + εL ≤ Vlive (x, q)
  /-- Condition (f) (S3+ ∧ L3+): bounded expected increase of `V^live` with safety condition on
  accepting states in `I ∩ {V^safe ≤ 0}`. -/
  cond_acc : ∀ x q, (x, q) ∈ inv → q ∈ A.accept → Vsafe (x, q) ≤ 0 →
    ∃ a : Set P, ∃ q' : Q, A.Tr q a q' ∧
      SafetyCond S π L Vsafe inv εS MS βS x q a q' ∧
      Integrable (fun w ↦ Vlive (S.f x (π (x, q)) w, q')) S.d ∧
      ∫ w, Vlive (S.f x (π (x, q)) w, q') ∂S.d ≤ Vlive (x, q) + ML

/-- An LDBSM certificate for a memoryless controller `π : X → U` (Definition 1,
`def:certificate`). -/
abbrev LDBSMCertificate {X U W Q P : Type*} [MeasurableSpace X] [MeasurableSpace U]
    [MeasurableSpace W] [MeasurableSpace Q]
    (S : SDS X U W) (π : X → U) (A : LDBA Q (Set P)) (L : AtomicLabeling X P) :=
  FiniteMemoryLDBSMCertificate S (fun p : X × Q ↦ π p.1) A L

/-- Quantitative probability lower bound `1 - exp(8 * η^S * ε^S / (M^S)²)` certified by `V`
(Theorem 1, `thm:soundness`). -/
def FiniteMemoryLDBSMCertificate.probBound {X U W Q P : Type*} [MeasurableSpace X]
    [MeasurableSpace U] [MeasurableSpace W] [MeasurableSpace Q]
    {S : SDS X U W} {π : X × Q → U} {A : LDBA Q (Set P)} {L : AtomicLabeling X P}
    (V : FiniteMemoryLDBSMCertificate S π A L) : ℝ :=
  1 - Real.exp (8 * V.ηS * V.εS / V.MS ^ 2)

theorem FiniteMemoryLDBSMCertificate.probBound_eq {X U W Q P : Type*} [MeasurableSpace X]
    [MeasurableSpace U] [MeasurableSpace W] [MeasurableSpace Q]
    {S : SDS X U W} {π : X × Q → U} {A : LDBA Q (Set P)} {L : AtomicLabeling X P}
    (V : FiniteMemoryLDBSMCertificate S π A L) :
    V.probBound = 1 - Real.exp (8 * V.ηS * V.εS / V.MS ^ 2) := by rfl

/-! ## Measurable Selection of the Automaton Controller `π^𝒜` (Proof of Theorem 1) -/

section ControllerExtraction

variable {X U W Q P : Type*} [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace W]

/-- Select the first element of `qs : List Q` satisfying `pred q' x`, defaulting to `fallback`. -/
private def selectFirst (pred : Q → X → Prop) [∀ q' x, Decidable (pred q' x)]
    (fallback : Q) : List Q → X → Q
  | [], _ => fallback
  | q' :: rest, x => if pred q' x then q' else selectFirst pred fallback rest x

private theorem measurable_selectFirst [MeasurableSpace Q]
    (pred : Q → X → Prop) [∀ q' x, Decidable (pred q' x)]
    (fallback : Q) (qs : List Q) (hpred : ∀ q', MeasurableSet {x | pred q' x}) :
    Measurable (selectFirst pred fallback qs) := by
  induction qs with
  | nil => exact measurable_const
  | cons q' rest ih =>
    exact Measurable.ite (hpred q') measurable_const ih

private theorem selectFirst_spec {X' Q' : Type*}
    (pred : Q' → X' → Prop) [∀ q' x, Decidable (pred q' x)]
    (fallback : Q') (qs : List Q') (x : X') (hex : ∃ q' ∈ qs, pred q' x) :
    pred (selectFirst pred fallback qs x) x := by
  induction qs with
  | nil =>
    obtain ⟨_, hmem, _⟩ := hex
    simp at hmem
  | cons q' rest ih =>
    by_cases h : pred q' x
    · simp [selectFirst, h]
    · simp only [selectFirst, h, ↓reduceIte]
      apply ih
      obtain ⟨r, hr, hpr⟩ := hex
      rcases List.mem_cons.1 hr with rfl | hr'
      · exact absurd hpr h
      · exact ⟨r, hr', hpr⟩

/-- Almost-everywhere relaxation of `SafetyCond` for measurable selection: replaces universal
quantifiers over `W` with `S.d`-a.e. conditions (zero-measure failure set), which are guaranteed
Borel-measurable by Tonelli's theorem while remaining implied by `SafetyCond` and sufficient for
both supermartingale theorems. -/
private def SafetyCondAE (S : SDS X U W) (π : X × Q → U) (A : LDBA Q (Set P))
    (L : AtomicLabeling X P) (Vsafe : X × Q → ℝ) (inv : Set (X × Q)) (εS MS βS : ℝ)
    (q q' : Q) (x : X) : Prop :=
  A.Tr q (L.label x) q' ∧
  S.d {w : W | (S.f x (π (x, q)) w, q') ∉ inv} = 0 ∧
  (∫ w, Vsafe (S.f x (π (x, q)) w, q') ∂S.d) + εS ≤ Vsafe (x, q) ∧
  S.d {w : W | ¬ (βS ≤ Vsafe (x, q) - Vsafe (S.f x (π (x, q)) w, q') ∧
    Vsafe (x, q) - Vsafe (S.f x (π (x, q)) w, q') ≤ βS + MS)} = 0

private theorem safetyCondAE_of_safetyCond {S : SDS X U W} {π : X × Q → U} {A : LDBA Q (Set P)}
    {L : AtomicLabeling X P} {Vsafe : X × Q → ℝ} {inv : Set (X × Q)} {εS MS βS : ℝ}
    {x : X} {q q' : Q} {a : Set P} (htr : A.Tr q a q')
    (h : SafetyCond S π L Vsafe inv εS MS βS x q a q') :
    SafetyCondAE S π A L Vsafe inv εS MS βS q q' x := by
  rcases h with ⟨hla, hinv, hdec, hbdd⟩
  refine ⟨hla.symm ▸ htr, ?_, hdec, ?_⟩
  · have : {w : W | (S.f x (π (x, q)) w, q') ∉ inv} = ∅ := by
      ext w
      simp [hinv w]
    rw [this, measure_empty]
  · have : {w : W | ¬ (βS ≤ Vsafe (x, q) - Vsafe (S.f x (π (x, q)) w, q') ∧
        Vsafe (x, q) - Vsafe (S.f x (π (x, q)) w, q') ≤ βS + MS)} = ∅ := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      exact hbdd w
    rw [this, measure_empty]

private theorem measurableSet_ae_zero (S : SDS X U W) {B : Set (X × W)} (hB : MeasurableSet B) :
    MeasurableSet {x : X | S.d {w : W | (x, w) ∈ B} = 0} := by
  have hfn : Measurable (fun x : X ↦ ∫⁻ w : W, B.indicator (fun _ ↦ (1 : ENNReal)) (x, w) ∂S.d) :=
    (measurable_const.indicator hB).lintegral_prod_right'
  have heq : {x : X | S.d {w : W | (x, w) ∈ B} = 0} =
      (fun x : X ↦ ∫⁻ w : W, B.indicator (fun _ ↦ (1 : ENNReal)) (x, w) ∂S.d) ⁻¹' {0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    have hmeas_fib : MeasurableSet {w : W | (x, w) ∈ B} :=
      hB.preimage measurable_prodMk_left
    have hlint : ∫⁻ w : W, B.indicator (fun _ ↦ (1 : ENNReal)) (x, w) ∂S.d =
        S.d {w : W | (x, w) ∈ B} := by
      rw [← lintegral_indicator_one hmeas_fib]
      refine lintegral_congr fun w ↦ ?_
      by_cases hw : (x, w) ∈ B <;> simp [Set.indicator, hw]
    rw [hlint]
  rw [heq]
  exact (MeasurableSet.singleton 0).preimage hfn

private theorem measurableSet_tr_label [Finite P] (A : LDBA Q (Set P)) (L : AtomicLabeling X P)
    (q q' : Q) :
    MeasurableSet {x : X | A.Tr q (L.label x) q'} := by
  have hEq : {x : X | A.Tr q (L.label x) q'} =
      ⋃ a ∈ {a : Set P | A.Tr q a q'}, {x : X | L.label x = a} := by
    ext x
    simp
  rw [hEq]
  exact MeasurableSet.biUnion (Set.to_countable _) fun a _ ↦ L.measurableSet_label_eq a

private theorem measurableSet_safetyCondAE [MeasurableSpace Q] [Finite P]
    (S : SDS X U W) {π : X × Q → U} (hπ : Measurable π)
    (A : LDBA Q (Set P)) (L : AtomicLabeling X P) {Vsafe : X × Q → ℝ} (hVsafe : Measurable Vsafe)
    {inv : Set (X × Q)} (hinv : MeasurableSet inv) (εS MS βS : ℝ) (q q' : Q) :
    MeasurableSet {x : X | SafetyCondAE S π A L Vsafe inv εS MS βS q q' x} := by
  have hstep : Measurable (fun p : X × W ↦ (S.f p.1 (π (p.1, q)) p.2, q')) :=
    (S.measurable_f.comp (measurable_fst.prodMk
      ((hπ.comp (measurable_fst.prodMk measurable_const)).prodMk measurable_snd))).prodMk
      measurable_const
  have h1 : MeasurableSet {x : X | A.Tr q (L.label x) q'} := measurableSet_tr_label A L q q'
  have h2 : MeasurableSet {x : X | S.d {w : W | (S.f x (π (x, q)) w, q') ∉ inv} = 0} :=
    measurableSet_ae_zero S (B := {p : X × W | (S.f p.1 (π (p.1, q)) p.2, q') ∉ inv})
      (hinv.compl.preimage hstep)
  have h3 : MeasurableSet {x : X | (∫ w, Vsafe (S.f x (π (x, q)) w, q') ∂S.d) + εS ≤
      Vsafe (x, q)} := by
    have hint_meas : Measurable (fun x : X ↦ ∫ w, Vsafe (S.f x (π (x, q)) w, q') ∂S.d) :=
      ((hVsafe.comp hstep).stronglyMeasurable.integral_prod_right').measurable
    exact measurableSet_le (hint_meas.add measurable_const)
      (hVsafe.comp (measurable_id.prodMk measurable_const))
  have h4 : MeasurableSet {x : X | S.d {w : W |
      ¬ (βS ≤ Vsafe (x, q) - Vsafe (S.f x (π (x, q)) w, q') ∧
        Vsafe (x, q) - Vsafe (S.f x (π (x, q)) w, q') ≤ βS + MS)} = 0} := by
    have hdiff : Measurable
        (fun p : X × W ↦ Vsafe (p.1, q) - Vsafe (S.f p.1 (π (p.1, q)) p.2, q')) :=
      (hVsafe.comp (measurable_fst.prodMk measurable_const)).sub (hVsafe.comp hstep)
    have hB : MeasurableSet {p : X × W |
        ¬ (βS ≤ Vsafe (p.1, q) - Vsafe (S.f p.1 (π (p.1, q)) p.2, q') ∧
          Vsafe (p.1, q) - Vsafe (S.f p.1 (π (p.1, q)) p.2, q') ≤ βS + MS)} :=
      ((measurableSet_le measurable_const hdiff).inter
        (measurableSet_le hdiff measurable_const)).compl
    exact measurableSet_ae_zero S hB
  exact h1.inter (h2.inter (h3.inter h4))

private theorem measurableSet_integrable_next [MeasurableSpace Q]
    (S : SDS X U W) {π : X × Q → U} (hπ : Measurable π)
    {Vlive : X × Q → ℝ} (hVlive : Measurable Vlive) (q q' : Q) :
    MeasurableSet {x : X | Integrable (fun w ↦ Vlive (S.f x (π (x, q)) w, q')) S.d} := by
  have hstep : Measurable (fun p : X × W ↦ (S.f p.1 (π (p.1, q)) p.2, q')) :=
    (S.measurable_f.comp (measurable_fst.prodMk
      ((hπ.comp (measurable_fst.prodMk measurable_const)).prodMk measurable_snd))).prodMk
      measurable_const
  have hcomp : Measurable (fun p : X × W ↦ Vlive (S.f p.1 (π (p.1, q)) p.2, q')) :=
    hVlive.comp hstep
  have hfn : Measurable (fun x : X ↦ ∫⁻ w, ‖Vlive (S.f x (π (x, q)) w, q')‖ₑ ∂S.d) :=
    hcomp.eNorm.lintegral_prod_right'
  have hEq : {x : X | Integrable (fun w ↦ Vlive (S.f x (π (x, q)) w, q')) S.d} =
      {x : X | ∫⁻ w, ‖Vlive (S.f x (π (x, q)) w, q')‖ₑ ∂S.d < ⊤} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    have hfib : Measurable (fun w ↦ Vlive (S.f x (π (x, q)) w, q')) :=
      hcomp.comp measurable_prodMk_left
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hfib.aestronglyMeasurable, h⟩⟩
  rw [hEq]
  exact measurableSet_lt hfn measurable_const

private theorem measurable_of_discrete_right [MeasurableSpace Q] [DiscreteMeasurableSpace Q]
    [Countable Q] {Y : Type*} [MeasurableSpace Y]
    {g : X × Q → Y} (hg : ∀ q : Q, Measurable (fun x : X ↦ g (x, q))) :
    Measurable g := by
  intro s hs
  have hEq : g ⁻¹' s = ⋃ q : Q, {x : X | g (x, q) ∈ s} ×ˢ ({q} : Set Q) := by
    ext ⟨x, q⟩
    simp
  rw [hEq]
  exact MeasurableSet.iUnion fun q ↦
    (hs.preimage (hg q)).prod MeasurableSet.of_discrete

/-- Construction of a Borel-measurable product controller `πProd = (π, π^𝒜)` from a
`FiniteMemoryLDBSMCertificate` (Proof of Theorem 1, Section 3.2). -/
private theorem exists_certified_productController [MeasurableSpace Q] [DiscreteMeasurableSpace Q]
    [Finite Q] [Finite P]
    (S : SDS X U W) {π : X × Q → U} (hπ : Measurable π)
    (A : LDBA Q (Set P)) (L : AtomicLabeling X P)
    (V : FiniteMemoryLDBSMCertificate S π A L) :
    ∃ πProd : ProductController S A L,
      πProd.sysCtrl = π ∧
      (∀ x q, (x, q) ∈ V.inv → V.Vsafe (x, q) < 0 →
        (∀ᵐ w ∂S.d, (S.f x (π (x, q)) w, πProd.autCtrl (x, q)) ∈ V.inv) ∧
        (∫ w, V.Vsafe (S.f x (π (x, q)) w, πProd.autCtrl (x, q)) ∂S.d) + V.εS ≤ V.Vsafe (x, q) ∧
        (∀ᵐ w ∂S.d, V.βS ≤ V.Vsafe (x, q) - V.Vsafe (S.f x (π (x, q)) w, πProd.autCtrl (x, q)) ∧
          V.Vsafe (x, q) - V.Vsafe (S.f x (π (x, q)) w, πProd.autCtrl (x, q)) ≤ V.βS + V.MS) ∧
        Integrable (fun w ↦ V.Vlive (S.f x (π (x, q)) w, πProd.autCtrl (x, q))) S.d ∧
        (q ∉ A.accept →
          (∫ w, V.Vlive (S.f x (π (x, q)) w, πProd.autCtrl (x, q)) ∂S.d) + V.εL ≤
            V.Vlive (x, q)) ∧
        (q ∈ A.accept →
          ∫ w, V.Vlive (S.f x (π (x, q)) w, πProd.autCtrl (x, q)) ∂S.d ≤
            V.Vlive (x, q) + V.ML)) := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let qs : List Q := (Finset.univ : Finset Q).toList
  have hmem_qs : ∀ q : Q, q ∈ qs := fun q ↦ Finset.mem_toList.2 (Finset.mem_univ q)
  let predNonAcc : Q → Q → X → Prop := fun q q' x ↦
    SafetyCondAE S π A L V.Vsafe V.inv V.εS V.MS V.βS q q' x ∧
    Integrable (fun w ↦ V.Vlive (S.f x (π (x, q)) w, q')) S.d ∧
    (∫ w, V.Vlive (S.f x (π (x, q)) w, q') ∂S.d) + V.εL ≤ V.Vlive (x, q)
  let predAcc : Q → Q → X → Prop := fun q q' x ↦
    SafetyCondAE S π A L V.Vsafe V.inv V.εS V.MS V.βS q q' x ∧
    Integrable (fun w ↦ V.Vlive (S.f x (π (x, q)) w, q')) S.d ∧
    ∫ w, V.Vlive (S.f x (π (x, q)) w, q') ∂S.d ≤ V.Vlive (x, q) + V.ML
  let predTr : Q → Q → X → Prop := fun q q' x ↦ A.Tr q (L.label x) q'
  let autAt : Q → X → Q := fun q x ↦
    if (x, q) ∈ V.inv ∧ V.Vsafe (x, q) ≤ 0 ∧ q ∉ A.accept ∧ q ∉ A.rejectStates then
      selectFirst (predNonAcc q) A.qInit qs x
    else if (x, q) ∈ V.inv ∧ V.Vsafe (x, q) ≤ 0 ∧ q ∈ A.accept then
      selectFirst (predAcc q) A.qInit qs x
    else
      selectFirst (predTr q) A.qInit qs x
  have hMeasAutAt : ∀ q : Q, Measurable (autAt q) := by
    intro q
    have hInvFib : MeasurableSet {x : X | (x, q) ∈ V.inv} :=
      V.measurableSet_inv.preimage (measurable_id.prodMk measurable_const)
    have hSafeFib : MeasurableSet {x : X | V.Vsafe (x, q) ≤ 0} :=
      measurableSet_le (V.measurable_Vsafe.comp (measurable_id.prodMk measurable_const))
        measurable_const
    have hCond1 : MeasurableSet
        {x : X | (x, q) ∈ V.inv ∧ V.Vsafe (x, q) ≤ 0 ∧ q ∉ A.accept ∧ q ∉ A.rejectStates} :=
      hInvFib.inter (hSafeFib.inter ((MeasurableSet.const _).inter (MeasurableSet.const _)))
    have hCond2 : MeasurableSet {x : X | (x, q) ∈ V.inv ∧ V.Vsafe (x, q) ≤ 0 ∧ q ∈ A.accept} :=
      hInvFib.inter (hSafeFib.inter (MeasurableSet.const _))
    have hMeasNonAcc : ∀ q', MeasurableSet {x : X | predNonAcc q q' x} := by
      intro q'
      have hstep : Measurable (fun p : X × W ↦ (S.f p.1 (π (p.1, q)) p.2, q')) :=
        (S.measurable_f.comp (measurable_fst.prodMk
          ((hπ.comp (measurable_fst.prodMk measurable_const)).prodMk measurable_snd))).prodMk
          measurable_const
      have hint_meas : Measurable (fun x : X ↦ ∫ w, V.Vlive (S.f x (π (x, q)) w, q') ∂S.d) :=
        ((V.measurable_Vlive.comp hstep).stronglyMeasurable.integral_prod_right').measurable
      exact (measurableSet_safetyCondAE S hπ A L V.measurable_Vsafe V.measurableSet_inv
        V.εS V.MS V.βS q q').inter
        ((measurableSet_integrable_next S hπ V.measurable_Vlive q q').inter
          (measurableSet_le (hint_meas.add measurable_const)
            (V.measurable_Vlive.comp (measurable_id.prodMk measurable_const))))
    have hMeasAcc : ∀ q', MeasurableSet {x : X | predAcc q q' x} := by
      intro q'
      have hstep : Measurable (fun p : X × W ↦ (S.f p.1 (π (p.1, q)) p.2, q')) :=
        (S.measurable_f.comp (measurable_fst.prodMk
          ((hπ.comp (measurable_fst.prodMk measurable_const)).prodMk measurable_snd))).prodMk
          measurable_const
      have hint_meas : Measurable (fun x : X ↦ ∫ w, V.Vlive (S.f x (π (x, q)) w, q') ∂S.d) :=
        ((V.measurable_Vlive.comp hstep).stronglyMeasurable.integral_prod_right').measurable
      exact (measurableSet_safetyCondAE S hπ A L V.measurable_Vsafe V.measurableSet_inv
        V.εS V.MS V.βS q q').inter
        ((measurableSet_integrable_next S hπ V.measurable_Vlive q q').inter
          (measurableSet_le hint_meas
            ((V.measurable_Vlive.comp (measurable_id.prodMk measurable_const)).add
              measurable_const)))
    exact Measurable.ite hCond1 (measurable_selectFirst (predNonAcc q) A.qInit qs hMeasNonAcc)
      (Measurable.ite hCond2 (measurable_selectFirst (predAcc q) A.qInit qs hMeasAcc)
        (measurable_selectFirst (predTr q) A.qInit qs (measurableSet_tr_label A L q)))
  have hNonAccSpec : ∀ x q, (x, q) ∈ V.inv → V.Vsafe (x, q) ≤ 0 → q ∉ A.accept →
      q ∉ A.rejectStates → predNonAcc q (selectFirst (predNonAcc q) A.qInit qs x) x := by
    intro x q hxI hVs hna hnr
    refine selectFirst_spec (predNonAcc q) A.qInit qs x ?_
    obtain ⟨a, q', htr, hs, hint, hdec⟩ := V.cond_nonacc x q hxI hna hnr hVs
    exact ⟨q', hmem_qs q', safetyCondAE_of_safetyCond htr hs, hint, hdec⟩
  have hAccSpec : ∀ x q, (x, q) ∈ V.inv → V.Vsafe (x, q) ≤ 0 → q ∈ A.accept →
      predAcc q (selectFirst (predAcc q) A.qInit qs x) x := by
    intro x q hxI hVs ha
    refine selectFirst_spec (predAcc q) A.qInit qs x ?_
    obtain ⟨a, q', htr, hs, hint, hinc⟩ := V.cond_acc x q hxI ha hVs
    exact ⟨q', hmem_qs q', safetyCondAE_of_safetyCond htr hs, hint, hinc⟩
  have hTrSpec : ∀ x q, A.Tr q (L.label x) (selectFirst (predTr q) A.qInit qs x) := by
    intro x q
    refine selectFirst_spec (predTr q) A.qInit qs x ?_
    obtain ⟨q', htr⟩ := A.total q (L.label x)
    exact ⟨q', hmem_qs q', htr⟩
  let πProd : ProductController S A L :=
    { sysCtrl := π
      autCtrl := fun p ↦ autAt p.2 p.1
      measurable_sysCtrl := hπ
      measurable_autCtrl := measurable_of_discrete_right hMeasAutAt
      valid_aut := by
        intro x q
        dsimp only [autAt]
        split_ifs with h1 h2
        · exact (hNonAccSpec x q h1.1 h1.2.1 h1.2.2.1 h1.2.2.2).1.1
        · exact (hAccSpec x q h2.1 h2.2.1 h2.2.2).1.1
        · exact hTrSpec x q }
  refine ⟨πProd, rfl, ?_⟩
  intro x q hxI hlt
  have hle : V.Vsafe (x, q) ≤ 0 := le_of_lt hlt
  have hnotRej : q ∉ A.rejectStates := fun hrej ↦ not_le_of_gt hlt (V.reject_safe x q hxI hrej)
  by_cases hacc : q ∈ A.accept
  · have haut : πProd.autCtrl (x, q) = selectFirst (predAcc q) A.qInit qs x := by
      change autAt q x = _
      simp [autAt, hxI, hle, hacc]
    have hspec := hAccSpec x q hxI hle hacc
    rw [← haut] at hspec
    rcases hspec with ⟨⟨_, hinvAE, hdecS, hbddAE⟩, hint, hincL⟩
    exact ⟨mem_ae_iff.2 hinvAE, hdecS, mem_ae_iff.2 hbddAE, hint, fun hna ↦ absurd hacc hna,
      fun _ ↦ hincL⟩
  · have haut : πProd.autCtrl (x, q) = selectFirst (predNonAcc q) A.qInit qs x := by
      change autAt q x = _
      simp [autAt, hxI, hle, hacc, hnotRej]
    have hspec := hNonAccSpec x q hxI hle hacc hnotRej
    rw [← haut] at hspec
    rcases hspec with ⟨⟨_, hinvAE, hdecS, hbddAE⟩, hint, hdecL⟩
    exact ⟨mem_ae_iff.2 hinvAE, hdecS, mem_ae_iff.2 hbddAE, hint, fun _ ↦ hdecL,
      fun ha ↦ absurd ha hacc⟩

end ControllerExtraction

/-! ## Theorem 1: Soundness of LDBSM Certificates (`thm:soundness`) -/

/-- Finite-memory generalization of Theorem 1 (`thm:soundness`): given a finite-memory LDBSM
certificate `V` for a measurable `Q`-indexed controller `π : X × Q → U` with
`p ≤ 1 - exp(8 * η^S * ε^S / (M^S)²)`, there exists a measurable product controller
`πProd = (π, π^𝒜)` such that for every `x₀ ∈ S.init`,
`ℙ^{𝒮^×, π^×}_{(x₀, q_init)}[Büchi(𝒳 × ℱ)] ≥ p` and the induced marginal path probability of `φ`
is at least `p`. -/
theorem ldbsm_soundness_finiteMemory {X U W Q P : Type*} [MeasurableSpace X] [MeasurableSpace U]
    [MeasurableSpace W] [MeasurableSpace Q] [DiscreteMeasurableSpace Q] [Finite Q] [Finite P]
    (S : SDS X U W) {π : X × Q → U} (hπ : Measurable π)
    (A : LDBA Q (Set P)) (L : AtomicLabeling X P) (φ : Spec X) (hAcc : A.AcceptsSpec L φ)
    (V : FiniteMemoryLDBSMCertificate S π A L) {p : ℝ} (hp : p ≤ V.probBound) :
    ∃ πProd : ProductController S A L,
      πProd.sysCtrl = π ∧
      ∀ x₀ ∈ S.init,
        ENNReal.ofReal p ≤ productPathMeasure S A L πProd x₀ (buchi (Set.univ ×ˢ A.accept)) ∧
        productPathMeasure S A L πProd x₀ (buchi (Set.univ ×ˢ A.accept)) ≤
          finiteMemoryPathMeasure S A L πProd x₀ φ := by
  obtain ⟨πProd, hsys, hcert⟩ := exists_certified_productController S hπ A L V
  refine ⟨πProd, hsys, fun x₀ hx₀ ↦ ?_⟩
  have hBuchi_le_phi := product_spec_prob_ge_buchi_finiteMemory S A L φ hAcc πProd x₀
  refine ⟨?_, hBuchi_le_phi⟩
  have hInitInv : (x₀, A.qInit) ∈ V.inv := V.init_inv x₀ hx₀
  have hInitSafe : V.Vsafe (x₀, A.qInit) ≤ V.ηS := V.init_safe x₀ hx₀
  have hStepInv : ∀ r ∈ V.inv, V.Vsafe r < 0 →
      ∀ᵐ w ∂(S.product A).d, (S.product A).f r (πProd.toFun r) w ∈ V.inv := by
    rintro ⟨x, q⟩ hrI hlt
    have h := (hcert x q hrI hlt).1
    simpa [SDS.product_d, SDS.product_f, ProductController.toFun_apply, hsys] using h
  have hStepDecS : ∀ r ∈ V.inv, V.Vsafe r < 0 →
      (∫ w, V.Vsafe ((S.product A).f r (πProd.toFun r) w) ∂(S.product A).d) + V.εS ≤
        V.Vsafe r := by
    rintro ⟨x, q⟩ hrI hlt
    have h := (hcert x q hrI hlt).2.1
    simpa [SDS.product_d, SDS.product_f, ProductController.toFun_apply, hsys] using h
  have hStepBddS : ∀ r ∈ V.inv, V.Vsafe r < 0 →
      ∀ᵐ w ∂(S.product A).d,
        V.βS ≤ V.Vsafe r - V.Vsafe ((S.product A).f r (πProd.toFun r) w) ∧
        V.Vsafe r - V.Vsafe ((S.product A).f r (πProd.toFun r) w) ≤ V.βS + V.MS := by
    rintro ⟨x, q⟩ hrI hlt
    have h := (hcert x q hrI hlt).2.2.1
    simpa [SDS.product_d, SDS.product_f, ProductController.toFun_apply, hsys] using h
  have hStepIntL : ∀ r ∈ V.inv, V.Vsafe r < 0 →
      Integrable (fun w ↦ V.Vlive ((S.product A).f r (πProd.toFun r) w)) (S.product A).d := by
    rintro ⟨x, q⟩ hrI hlt
    have h := (hcert x q hrI hlt).2.2.2.1
    simpa [SDS.product_d, SDS.product_f, ProductController.toFun_apply, hsys] using h
  have hStepDecL : ∀ r ∈ V.inv, V.Vsafe r < 0 → r ∉ (Set.univ ×ˢ A.accept : Set (X × Q)) →
      (∫ w, V.Vlive ((S.product A).f r (πProd.toFun r) w) ∂(S.product A).d) + V.εL ≤
        V.Vlive r := by
    rintro ⟨x, q⟩ hrI hlt hnotT
    have hna : q ∉ A.accept := fun h ↦ hnotT ⟨Set.mem_univ x, h⟩
    have h := (hcert x q hrI hlt).2.2.2.2.1 hna
    simpa [SDS.product_d, SDS.product_f, ProductController.toFun_apply, hsys] using h
  have hStepIncL : ∀ r ∈ V.inv, V.Vsafe r < 0 → r ∈ (Set.univ ×ˢ A.accept : Set (X × Q)) →
      ∫ w, V.Vlive ((S.product A).f r (πProd.toFun r) w) ∂(S.product A).d ≤ V.Vlive r + V.ML := by
    rintro ⟨x, q⟩ hrI hlt hT
    have h := (hcert x q hrI hlt).2.2.2.2.2 hT.2
    simpa [SDS.product_d, SDS.product_f, ProductController.toFun_apply, hsys] using h
  -- Eq. (1): Quantitative safety bound.
  have hEq1 : ENNReal.ofReal p ≤
      productPathMeasure S A L πProd x₀ (safe {r | 0 ≤ V.Vsafe r}) := by
    rw [productPathMeasure_eq_pathMeasure]
    exact (ENNReal.ofReal_le_ofReal hp).trans
      (repulsing_supermartingale_safe_ge (S.product A) πProd.measurable_toFun V.measurableSet_inv
        V.measurable_Vsafe V.ηS_nonpos V.εS_pos V.MS_pos hInitInv hInitSafe
        hStepInv hStepDecS hStepBddS)
  -- Eq. (2): Almost-sure Büchi recurrence or exit from the stochastic invariant.
  have hTmeas : MeasurableSet (Set.univ ×ˢ A.accept : Set (X × Q)) :=
    MeasurableSet.univ.prod MeasurableSet.of_discrete
  have hEq2 : productPathMeasure S A L πProd x₀
      (buchi (Set.univ ×ˢ A.accept) ∪ reach {r | 0 ≤ V.Vsafe r}) = 1 := by
    rw [productPathMeasure_eq_pathMeasure]
    exact buchi_liveness_supermartingale_prob_eq_one (S.product A) πProd.measurable_toFun
      V.measurableSet_inv hTmeas V.measurable_Vsafe V.measurable_Vlive
      V.εL_pos V.ML_pos hInitInv hStepInv V.live_nonneg hStepIntL hStepDecL hStepIncL
  -- Combine Eq. (1) and Eq. (2) via union bound (proof of Theorem 1).
  let μ := productPathMeasure S A L πProd x₀
  have : IsProbabilityMeasure μ := isProbabilityMeasure_productPathMeasure S A L πProd x₀
  have hUmeas : MeasurableSet {r : X × Q | 0 ≤ V.Vsafe r} :=
    measurableSet_le measurable_const V.measurable_Vsafe
  have hSafePlusReach : μ (safe {r | 0 ≤ V.Vsafe r}) + μ (reach {r | 0 ≤ V.Vsafe r}) = 1 := by
    rw [safe_eq_compl_reach, add_comm, measure_add_measure_compl (measurableSet_reach hUmeas),
      measure_univ]
  have hUnionLe : 1 ≤ μ (buchi (Set.univ ×ˢ A.accept)) + μ (reach {r | 0 ≤ V.Vsafe r}) := by
    rw [← hEq2]
    exact measure_union_le _ _
  have hSumLe : ENNReal.ofReal p + μ (reach {r | 0 ≤ V.Vsafe r}) ≤
      μ (buchi (Set.univ ×ˢ A.accept)) + μ (reach {r | 0 ≤ V.Vsafe r}) := by
    calc
      ENNReal.ofReal p + μ (reach {r | 0 ≤ V.Vsafe r})
        ≤ μ (safe {r | 0 ≤ V.Vsafe r}) + μ (reach {r | 0 ≤ V.Vsafe r}) := by gcongr
      _ = 1 := hSafePlusReach
      _ ≤ μ (buchi (Set.univ ×ˢ A.accept)) + μ (reach {r | 0 ≤ V.Vsafe r}) := hUnionLe
  exact (ENNReal.add_le_add_iff_right (measure_ne_top μ _)).1 hSumLe

/-- **Theorem 1 (`thm:soundness`, equation `eq:soundness`)**:
Consider an SDS `S`, a Borel-measurable controller `π`, an ω-regular specification `φ` accepted by
an LDBA `A` via atomic labeling `L`, and a probability threshold
`p ≤ 1 - exp(8 * η^S * ε^S / (M^S)²)`. If there exists an LDBSM certificate
`V = (V^safe, V^live, I)` with constants `η^S, ε^S, M^S`, then there exists a Borel-measurable
product controller `πProd = (π^𝒮, π^𝒜)` with `π^𝒮 = π` such that for every initial state
`x₀ ∈ S.init`, `ℙ^{𝒮, π}_{x₀}[φ] ≥ ℙ^{𝒮^×, π^×}_{(x₀, q_init)}[Büchi(𝒳 × ℱ)] ≥ p`. -/
theorem ldbsm_soundness {X U W Q P : Type*} [MeasurableSpace X] [MeasurableSpace U]
    [MeasurableSpace W] [MeasurableSpace Q] [DiscreteMeasurableSpace Q] [Finite Q] [Finite P]
    (S : SDS X U W) {π : X → U} (hπ : Measurable π)
    (A : LDBA Q (Set P)) (L : AtomicLabeling X P) (φ : Spec X) (hAcc : A.AcceptsSpec L φ)
    (V : LDBSMCertificate S π A L) {p : ℝ}
    (hp : p ≤ 1 - Real.exp (8 * V.ηS * V.εS / V.MS ^ 2)) :
    ∃ πProd : ProductController S A L,
      (∀ r : X × Q, πProd.sysCtrl r = π r.1) ∧
      ∀ x₀ ∈ S.init,
        ENNReal.ofReal p ≤ productPathMeasure S A L πProd x₀ (buchi (Set.univ ×ˢ A.accept)) ∧
        productPathMeasure S A L πProd x₀ (buchi (Set.univ ×ˢ A.accept)) ≤
          S.pathMeasure π x₀ φ := by
  obtain ⟨πProd, hsys, hprob⟩ :=
    ldbsm_soundness_finiteMemory S (hπ.comp measurable_fst) A L φ hAcc V hp
  have hsys' : ∀ r : X × Q, πProd.sysCtrl r = π r.1 := fun r ↦ congrFun hsys r
  refine ⟨πProd, hsys', fun x₀ hx₀ ↦ ⟨(hprob x₀ hx₀).1, ?_⟩⟩
  exact product_spec_prob_ge_buchi S hπ A L φ hAcc πProd hsys' x₀

/-! ## Remark 1: Incompleteness of LDBSM Certificates (`rem:incompleteness`) -/

/-- **Remark 1 (Part 1 — threshold incompleteness at `p = 1`)**: No LDBSM certificate can satisfy
the quantitative threshold inequality `1 ≤ 1 - exp(8 * η^S * ε^S / (M^S)²)` for `p = 1`, even
when the system satisfies the specification with probability `1`. -/
theorem ldbsm_threshold_strict_lt_one {X U W Q P : Type*} [MeasurableSpace X] [MeasurableSpace U]
    [MeasurableSpace W] [MeasurableSpace Q]
    {S : SDS X U W} {π : X × Q → U} {A : LDBA Q (Set P)} {L : AtomicLabeling X P}
    (V : FiniteMemoryLDBSMCertificate S π A L) :
    V.probBound < 1 := by
  rw [FiniteMemoryLDBSMCertificate.probBound_eq]
  linarith [Real.exp_pos (8 * V.ηS * V.εS / V.MS ^ 2)]

/-- Heavy-tailed discrete probability measure on `ℝ` assigning mass `1 / ((k + 1) * (k + 2))` to
each positive integer `k + 1` (infinite mean, used to witness Remark 1). -/
def heavyTailMeasure : Measure ℝ :=
  Measure.sum fun k : ℕ ↦
    ENNReal.ofReal (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) • Measure.dirac ((k : ℝ) + 1)

private theorem tsum_inv_succ_mul_succ_succ :
    ∑' k : ℕ, (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) = 1 := by
  have hterm : ∀ k : ℕ, (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) =
      1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := by
    intro k
    have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring
  have hsum : HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hpart : ∀ n : ℕ,
          ∑ k ∈ Finset.range n, ((1 : ℝ) / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) =
            1 - 1 / ((n : ℝ) + 1) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih]
          push_cast
          ring
      simp_rw [hpart]
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using tendsto_const_nhds.sub h0
    · intro k
      rw [← hterm k]
      positivity
  simpa only [hterm] using hsum.tsum_eq

theorem isProbabilityMeasure_heavyTailMeasure : IsProbabilityMeasure heavyTailMeasure := by
  refine ⟨?_⟩
  rw [heavyTailMeasure, Measure.sum_apply _ MeasurableSet.univ]
  have hterm : ∀ k : ℕ,
      (ENNReal.ofReal (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) • Measure.dirac ((k : ℝ) + 1))
        Set.univ = ENNReal.ofReal (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
    intro k
    simp
  simp_rw [hterm]
  have hsumm : Summable (fun k : ℕ ↦ (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
    have hterm' : ∀ k : ℕ, (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) =
        1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := by
      intro k
      have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp
      ring
    refine summable_of_sum_le (c := 1) (fun k ↦ by positivity) fun s ↦ ?_
    calc
      ∑ k ∈ s, (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))
        ≤ ∑ k ∈ Finset.range (s.sup id + 1), (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_range.2
            (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))) (fun _ _ _ ↦ by positivity)
      _ = 1 - 1 / (((s.sup id + 1 : ℕ) : ℝ) + 1) := by
          simp_rw [hterm']
          induction (s.sup id + 1) with
          | zero => simp
          | succ n ih =>
            rw [Finset.sum_range_succ, ih]
            push_cast
            ring
      _ ≤ 1 := by
          have : (0 : ℝ) ≤ 1 / (((s.sup id + 1 : ℕ) : ℝ) + 1) := by positivity
          linarith
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsumm,
    tsum_inv_succ_mul_succ_succ, ENNReal.ofReal_one]

/-- Heavy-tailed countdown SDS for Remark 1 (`rem:incompleteness`): starts at `-1`, jumps at step 1
to `k + 1` with probability `1 / ((k + 1)(k + 2))`, counts down deterministically by `1` per step
to the absorbing target `0`, and stays at `0` forever. -/
def heavyTailCountdownSDS : SDS ℝ Unit ℝ where
  d := heavyTailMeasure
  isProb := isProbabilityMeasure_heavyTailMeasure
  f x _ w := if x = -1 then w else if 1 ≤ x then x - 1 else 0
  measurable_f :=
    Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
      (measurable_snd.comp measurable_snd)
      (Measurable.ite (measurableSet_le measurable_const measurable_fst)
        (measurable_fst.sub measurable_const) measurable_const)
  init := {-1}
  measurableSet_init := MeasurableSet.singleton (-1)

/-- **Remark 1 (Part 2 — almost-sure reachability & incompleteness of liveness certificates)**:
On `heavyTailCountdownSDS` with absorbing target `{0}`:
1. Every trajectory visits `{0}` infinitely often with probability `1` (`ℙ[Büchi({0})] = 1`).
2. Yet no non-negative liveness/ranking supermartingale `V : ℝ → ℝ` with `εL > 0` satisfying (L1)
   on reachable states `{-1} ∪ ℕ` and (L2) on non-target reachable states exists (since its
   expectation from `-1` would diverge as the harmonic series). -/
theorem ranking_liveness_incomplete :
    heavyTailCountdownSDS.pathMeasure (fun _ ↦ ()) (-1) (buchi {0}) = 1 ∧
    ¬ ∃ (V : ℝ → ℝ) (εL : ℝ),
      0 < εL ∧
      (∀ x, heavyTailCountdownSDS.IsReachable x → 0 ≤ V x) ∧
      Integrable (fun w ↦ V (heavyTailCountdownSDS.f (-1) () w)) heavyTailCountdownSDS.d ∧
      (∀ x, heavyTailCountdownSDS.IsReachable x → x ≠ 0 →
        (∫ w, V (heavyTailCountdownSDS.f x () w) ∂heavyTailCountdownSDS.d) + εL ≤ V x) := by
  have : IsProbabilityMeasure heavyTailMeasure := isProbabilityMeasure_heavyTailMeasure
  have hSupp : ∀ᵐ w ∂heavyTailMeasure, ∃ k : ℕ, w = (k : ℝ) + 1 := by
    have hNull : heavyTailMeasure {w : ℝ | ¬ ∃ k : ℕ, w = (k : ℝ) + 1} = 0 := by
      have hmeas : MeasurableSet {w : ℝ | ¬ ∃ k : ℕ, w = (k : ℝ) + 1} := by
        have hEq : {w : ℝ | ¬ ∃ k : ℕ, w = (k : ℝ) + 1} =
            (⋃ k : ℕ, ({((k : ℝ) + 1)} : Set ℝ))ᶜ := by
          ext w
          simp [eq_comm]
        rw [hEq]
        exact (MeasurableSet.iUnion fun k ↦ MeasurableSet.singleton _).compl
      rw [heavyTailMeasure, Measure.sum_apply _ hmeas]
      refine tsum_eq_zero_iff.2 fun k ↦ ?_
      simp
    exact mem_ae_iff.2 hNull
  constructor
  · -- Part 1: `heavyTailCountdownSDS` hits `0` at step `k + 2` whenever `w 0 = k + 1`, hence a.s.
    have hBuchiMeas : MeasurableSet (buchi ({0} : Set ℝ)) :=
      measurableSet_buchi (MeasurableSet.singleton 0)
    rw [heavyTailCountdownSDS.pathMeasure_apply measurable_const (-1) hBuchiMeas]
    have hEval0 : ∀ᵐ w : ℕ → ℝ ∂heavyTailCountdownSDS.disturbanceLaw,
        ∃ k : ℕ, w 0 = (k : ℝ) + 1 := by
      have hmp : MeasurePreserving (Function.eval 0) heavyTailCountdownSDS.disturbanceLaw
          heavyTailMeasure := by
        rw [SDS.disturbanceLaw_eq]
        exact measurePreserving_eval_infinitePi (fun _ : ℕ ↦ heavyTailMeasure) 0
      exact hmp.quasiMeasurePreserving.ae hSupp
    have hAe : ∀ᵐ w : ℕ → ℝ ∂heavyTailCountdownSDS.disturbanceLaw,
        w ∈ heavyTailCountdownSDS.traj (fun _ ↦ ()) (-1) ⁻¹' buchi {0} := by
      filter_upwards [hEval0] with w ⟨k, hk⟩
      have hstep1 : heavyTailCountdownSDS.traj (fun _ ↦ ()) (-1) w 1 = (k : ℝ) + 1 := by
        rw [SDS.traj_succ, SDS.traj_zero]
        change (if (-1 : ℝ) = -1 then w 0 else _) = (k : ℝ) + 1
        simp [hk]
      have hcount : ∀ j ≤ k + 1,
          heavyTailCountdownSDS.traj (fun _ ↦ ()) (-1) w (j + 1) = ((k + 1 - j : ℕ) : ℝ) := by
        intro j
        induction j with
        | zero =>
          intro _
          simpa using hstep1
        | succ j ih =>
          intro hj
          have ih' := ih (Nat.le_of_succ_le hj)
          rw [SDS.traj_succ, ih']
          have hpos : (1 : ℝ) ≤ ((k + 1 - j : ℕ) : ℝ) := by
            have : 1 ≤ k + 1 - j := by omega
            exact_mod_cast this
          have hne : ((k + 1 - j : ℕ) : ℝ) ≠ -1 := by linarith
          change (if ((k + 1 - j : ℕ) : ℝ) = -1 then w (j + 1)
            else if 1 ≤ ((k + 1 - j : ℕ) : ℝ) then ((k + 1 - j : ℕ) : ℝ) - 1 else 0) = _
          rw [ite_eq_right hne, ite_eq_left hpos]
          have hsub : k + 1 - (j + 1) + 1 = k + 1 - j := by omega
          have : ((k + 1 - (j + 1) : ℕ) : ℝ) + 1 = ((k + 1 - j : ℕ) : ℝ) := by exact_mod_cast hsub
          linarith
      have hhit : heavyTailCountdownSDS.traj (fun _ ↦ ()) (-1) w (k + 2) = 0 := by
        simpa using hcount (k + 1) le_rfl
      have hstay : ∀ m : ℕ, heavyTailCountdownSDS.traj (fun _ ↦ ()) (-1) w (k + 2 + m) = 0 := by
        intro m
        induction m with
        | zero => simpa using hhit
        | succ m ih =>
          rw [← Nat.add_assoc, SDS.traj_succ, ih]
          change (if (0 : ℝ) = -1 then _ else if (1 : ℝ) ≤ 0 then _ else 0) = 0
          norm_num
      rw [Set.mem_preimage, mem_buchi_iff, Filter.frequently_atTop]
      intro N
      refine ⟨max N (k + 2), le_max_left N (k + 2), ?_⟩
      have h := hstay (max N (k + 2) - (k + 2))
      rw [Nat.add_sub_cancel' (le_max_right N (k + 2))] at h
      simpa using h
    have hPreMeas : MeasurableSet (heavyTailCountdownSDS.traj (fun _ ↦ ()) (-1) ⁻¹' buchi {0}) :=
      hBuchiMeas.preimage (heavyTailCountdownSDS.measurable_traj measurable_const (-1))
    have hCompl : heavyTailCountdownSDS.disturbanceLaw
        (heavyTailCountdownSDS.traj (fun _ ↦ ()) (-1) ⁻¹' buchi {0})ᶜ = 0 :=
      ae_iff.1 hAe
    exact (prob_compl_eq_zero_iff hPreMeas).1 hCompl
  · -- Part 2: No `(V, εL)` satisfies (L1)+(L2) on reachable states.
    rintro ⟨V, εL, hεL, hNonneg, hInt, hDec⟩
    have hReachNat : ∀ n : ℕ, heavyTailCountdownSDS.IsReachable (n : ℝ) := by
      intro n
      rw [SDS.isReachable_iff]
      refine ⟨heavyTailCountdownSDS.traj (fun _ ↦ ()) (-1) (fun _ ↦ (n : ℝ)), ?_, 1, ?_⟩
      · rw [SDS.isPath_iff]
        exact ⟨by simp [heavyTailCountdownSDS],
          fun t ↦ ⟨(), (n : ℝ), SDS.traj_succ _ _ _ _ t⟩⟩
      · rw [SDS.traj_succ, SDS.traj_zero]
        change (if (-1 : ℝ) = -1 then (n : ℝ) else _) = (n : ℝ)
        simp
    -- By induction on `n`, `n * εL ≤ V n`.
    have hLower : ∀ n : ℕ, (n : ℝ) * εL ≤ V (n : ℝ) := by
      intro n
      induction n with
      | zero =>
        have h0 : heavyTailCountdownSDS.IsReachable 0 := by simpa using hReachNat 0
        simpa using hNonneg 0 h0
      | succ n ih =>
        have hstep := hDec ((n + 1 : ℕ) : ℝ) (hReachNat (n + 1)) (by positivity)
        have hf : ∀ w : ℝ, heavyTailCountdownSDS.f ((n + 1 : ℕ) : ℝ) () w = (n : ℝ) := by
          intro w
          change (if ((n + 1 : ℕ) : ℝ) = -1 then w
            else if 1 ≤ ((n + 1 : ℕ) : ℝ) then ((n + 1 : ℕ) : ℝ) - 1 else 0) = (n : ℝ)
          have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
          have hne : ((n + 1 : ℕ) : ℝ) ≠ -1 := by linarith
          rw [ite_eq_right hne, ite_eq_left h1]
          push_cast
          ring
        simp_rw [hf] at hstep
        rw [integral_const, probReal_univ, one_smul] at hstep
        have hcast : ((n + 1 : ℕ) : ℝ) * εL = (n : ℝ) * εL + εL := by
          push_cast
          ring
        linarith
    -- On `heavyTailMeasure`, `∫ w, V w ∂d` must exceed `εL * ∑_{k < N} 1/(k + 2)` for every `N`.
    have hfNeg1 : (fun w ↦ V (heavyTailCountdownSDS.f (-1) () w)) = V := by
      funext w
      change V (if (-1 : ℝ) = -1 then w else _) = V w
      simp
    rw [hfNeg1] at hInt
    change Integrable V heavyTailMeasure at hInt
    have hHarmBound : ∀ N : ℕ,
        ∑ k ∈ Finset.range N, (εL / ((k : ℝ) + 2)) ≤ ∫ w, V w ∂heavyTailMeasure := by
      intro N
      have hPartial : ∑ k ∈ Finset.range N,
          ENNReal.ofReal (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) * (((k : ℝ) + 1) * εL)) ≤
          ∫⁻ w, ENNReal.ofReal (V w) ∂heavyTailMeasure := by
        have hSumMeas : ∀ k : ℕ,
            ENNReal.ofReal (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) *
              ENNReal.ofReal (V ((k : ℝ) + 1)) =
            ∫⁻ w, ENNReal.ofReal (V w) ∂(ENNReal.ofReal (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) •
              Measure.dirac ((k : ℝ) + 1)) := by
          intro k
          rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
        rw [heavyTailMeasure, lintegral_sum_measure]
        calc
          ∑ k ∈ Finset.range N,
              ENNReal.ofReal (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) * (((k : ℝ) + 1) * εL))
            ≤ ∑ k ∈ Finset.range N,
                ENNReal.ofReal (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) *
                  ENNReal.ofReal (V ((k : ℝ) + 1)) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [ENNReal.ofReal_mul (by positivity)]
              refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
              simpa [Nat.cast_add, Nat.cast_one] using hLower (k + 1)
          _ = ∑ k ∈ Finset.range N,
                ∫⁻ w, ENNReal.ofReal (V w) ∂(ENNReal.ofReal (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) •
                  Measure.dirac ((k : ℝ) + 1)) := by
              refine Finset.sum_congr rfl fun k _ ↦ hSumMeas k
          _ ≤ ∑' k : ℕ,
                ∫⁻ w, ENNReal.ofReal (V w) ∂(ENNReal.ofReal (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) •
                  Measure.dirac ((k : ℝ) + 1)) := sum_le_tsum _
      have hVnn : ∀ᵐ w ∂heavyTailMeasure, 0 ≤ V w := by
        filter_upwards [hSupp] with w ⟨k, hk⟩
        rw [hk]
        exact hNonneg ((k : ℝ) + 1) (by simpa [Nat.cast_add, Nat.cast_one] using hReachNat (k + 1))
      rw [← ofReal_integral_eq_lintegral_ofReal hInt hVnn] at hPartial
      have hLHS_eq : ∑ k ∈ Finset.range N,
          ENNReal.ofReal (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) * (((k : ℝ) + 1) * εL)) =
          ENNReal.ofReal (∑ k ∈ Finset.range N, εL / ((k : ℝ) + 2)) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ by positivity)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        congr 1
        have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
        have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
        field_simp
      rw [hLHS_eq] at hPartial
      exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hVnn)).1 hPartial
    -- Contradict divergence of the harmonic series `∑ 1/(k + 2)`.
    have hHarmNotSumm : ¬ Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) := by
      intro hs
      have hs' : Summable (fun k : ℕ ↦ (1 : ℝ) / (((k + 2 : ℕ) : ℝ))) := by
        simpa [Nat.cast_add, Nat.cast_ofNat] using hs
      exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 2).1 hs')
    have hHarmSumm : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) := by
      refine summable_of_sum_le (c := (∫ w, V w ∂heavyTailMeasure) / εL)
        (fun k ↦ by positivity) fun s ↦ ?_
      have h1 : ∑ k ∈ s, (1 : ℝ) / ((k : ℝ) + 2) ≤
          ∑ k ∈ Finset.range (s.sup id + 1), (1 : ℝ) / ((k : ℝ) + 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk ↦ Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)))
          (fun _ _ _ ↦ by positivity)
      have h2 := hHarmBound (s.sup id + 1)
      have hmul : εL * ∑ k ∈ Finset.range (s.sup id + 1), (1 : ℝ) / ((k : ℝ) + 2) =
          ∑ k ∈ Finset.range (s.sup id + 1), εL / ((k : ℝ) + 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [← hmul] at h2
      have h3 : ∑ k ∈ Finset.range (s.sup id + 1), (1 : ℝ) / ((k : ℝ) + 2) ≤
          (∫ w, V w ∂heavyTailMeasure) / εL := (le_div_iff₀' hεL).2 h2
      exact h1.trans h3
    exact hHarmNotSumm hHarmSumm

end Papers.arxiv_2505_18833

end
