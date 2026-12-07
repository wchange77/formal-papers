module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Katende, "No-Harm Physics-Informed
   Inverse Learning with Residual-Calibrated Uncertainty", arXiv:2606.07153 (v1),
   https://arxiv.org/abs/2606.07153v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_07153.Residuals

/-!
# No-Harm Principle, Certificate Dominance, and Selection Algorithm

Formalization of Section 5 and the sufficiency-threshold identity of Section 8.2 of Ronald Katende,
*No-Harm Physics-Informed Inverse Learning with Residual-Calibrated Uncertainty*
(`arXiv:2606.07153v1`). This module defines the no-harm acceptance predicate, certificate-valid
reconstructions, the no-harm selector `S_NH`, the accept/reject decision label of Algorithm 1, and
the certificate ratio `Γ = R_learn / R_base`, and proves the no-harm certificate dominance theorem,
the strict no-harm corollary (`ε_safe = 0`), the deterministic residual-certificate specialization,
and the demonstrative accept/reject applications under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_07153.NoHarmAccepts`: the no-harm acceptance inequality
  `R_learn ≤ R_base + ε_safe`.
- `Papers.arxiv_2606_07153.IsCertificateValid`: certificate validity `‖q_A - q†‖ ≤ R(A)`.
- `Papers.arxiv_2606_07153.noHarmSelect`, `Papers.arxiv_2606_07153.noHarmSelector`:
  the no-harm selection rule on candidate/certificate pairs and reconstruction procedures.
- `Papers.arxiv_2606_07153.no_harm_certificate_dominance`: error control
  `‖q_safe - q†‖ ≤ R(A_base) + ε_safe` and rejected-case bound `‖q_safe - q†‖ ≤ R(A_base)`.
- `Papers.arxiv_2606_07153.strict_no_harm_rule`: strict no-harm guarantee at `ε_safe = 0`.
- `Papers.arxiv_2606_07153.NoHarmDecision`, `Papers.arxiv_2606_07153.noHarmDecision`:
  the accept/reject decision label matching Algorithm 1.
- `Papers.arxiv_2606_07153.certificateRatio`,
  `Papers.arxiv_2606_07153.certificateRatio_le_one_iff`: operational sufficiency threshold
  `Γ ≤ 1 ↔ R_learn ≤ R_base` for `R_base > 0`.

## Source correspondence

From `arxiv_final_copy.tex` (`arXiv:2606.07153v1`):

- Definition 3, Eq. (5.1) (`arxiv_final_copy.tex:389–405`): `NoHarmAccepts`.
- Definition 4, Eq. (5.4) (`arxiv_final_copy.tex:425–434`):
  `IsCertificateValid`, `isCertificateValid_uncertaintyRadius`.
- Definition 5, Eq. (5.6) (`arxiv_final_copy.tex:451–471`): `noHarmSelect`, `noHarmSelector`.
- Theorem 2, Eqs. (5.8)–(5.9) (`arxiv_final_copy.tex:481–499`): `no_harm_select_dominance`,
  `no_harm_certificate_dominance`, `no_harm_certificate_dominance_rejected`,
  `deterministic_no_harm_dominance`.
- Corollary 2, Eqs. (5.10)–(5.11) (`arxiv_final_copy.tex:564–580`): `strict_no_harm_rule`.
- Algorithm 1 (`arxiv_final_copy.tex:612–673`): `NoHarmDecision`, `noHarmDecision`,
  `noHarmSelect_of_decision_accept`, `noHarmSelect_of_decision_reject`.
- Section 5.4.1–5.4.2 (`arxiv_final_copy.tex:705–770`): `application1_accept_example`,
  `application2_reject_example`.
- Eqs. (8.5)–(8.6) (`arxiv_final_copy.tex:1337–1347`): `certificateRatio`,
  `certificateRatio_le_one_iff`.

## Formalization Notes

None for Section 5 or Section 8.2.
-/

public section

namespace Papers.arxiv_2606_07153

/-! ### 1. No-Harm Acceptance, Certificate Validity, and No-Harm Selector -/

section NoHarmDefs

variable {X Q Y Z B₀ : Type*}

/-- The no-harm acceptance condition: a learned reconstruction with certified radius `rLearn` is
accepted over a baseline with certified radius `rBase` at safety tolerance `εSafe` iff
`rLearn ≤ rBase + εSafe`. -/
def NoHarmAccepts (rBase rLearn εSafe : ℝ) : Prop :=
  rLearn ≤ rBase + εSafe

/-- Unfolding characterization of `NoHarmAccepts`. -/
@[simp]
theorem noHarmAccepts_iff (rBase rLearn εSafe : ℝ) :
    NoHarmAccepts rBase rLearn εSafe ↔ rLearn ≤ rBase + εSafe :=
  Iff.rfl

/-- Certificate validity of a candidate reconstruction `cand = (u_A, q_A)` with respect to an
exact parameter `q†` and certificate functional `cert`: `‖q_A - q†‖ ≤ cert (u_A, q_A)`. -/
def IsCertificateValid [SeminormedAddCommGroup Q] (qExact : Q) (cert : X × Q → ℝ)
    (cand : X × Q) : Prop :=
  ‖cand.2 - qExact‖ ≤ cert cand

/-- Unfolding characterization of `IsCertificateValid`. -/
@[simp]
theorem isCertificateValid_iff [SeminormedAddCommGroup Q] (qExact : Q) (cert : X × Q → ℝ)
    (cand : X × Q) :
    IsCertificateValid qExact cert cand ↔ ‖cand.2 - qExact‖ ≤ cert cand :=
  Iff.rfl

/-- Under the observation noise model and conditional inverse stability, every admissible
candidate `(u, q) ∈ A` is certificate-valid for the deterministic uncertainty radius `R_δ`. -/
theorem isCertificateValid_uncertaintyRadius [SeminormedAddCommGroup Q] [SeminormedAddCommGroup Y]
    [SeminormedAddCommGroup Z] [SeminormedAddCommGroup B₀]
    {H : X → Y} {N : X → Q → Z} {B : X → Q → B₀} {uExact : X} {qExact : Q} {yδ : Y}
    {cStab p δ : ℝ} {A : Set (X × Q)}
    (hobs : HasObservationNoise H uExact yδ δ)
    (hstab : HasConditionalStability H N B uExact qExact cStab p A)
    {cand : X × Q} (hadm : cand ∈ A) :
    IsCertificateValid qExact
      (fun c ↦ uncertaintyRadius H N B yδ cStab p δ c.1 c.2) cand := by
  rw [isCertificateValid_iff]
  exact norm_sub_le_uncertaintyRadius hobs hstab hadm

/-- No-harm selection between a baseline candidate `candBase` and a learned candidate `candLearn`
given their respective certified radii `rBase`, `rLearn` and safety tolerance `εSafe`: selects
`candLearn` if `rLearn ≤ rBase + εSafe`, and falls back to `candBase` otherwise. -/
noncomputable def noHarmSelect (candBase candLearn : X × Q) (rBase rLearn εSafe : ℝ) : X × Q := by
  classical
  exact if rLearn ≤ rBase + εSafe then candLearn else candBase

/-- Definitional equation for `noHarmSelect`. -/
theorem noHarmSelect_def (candBase candLearn : X × Q) (rBase rLearn εSafe : ℝ) :
    noHarmSelect candBase candLearn rBase rLearn εSafe =
      @ite (X × Q) (rLearn ≤ rBase + εSafe) (Classical.propDecidable _) candLearn candBase := by
  rfl

/-- When the no-harm condition `rLearn ≤ rBase + εSafe` holds, `noHarmSelect` returns the
learned candidate. -/
@[simp]
theorem noHarmSelect_of_le (candBase candLearn : X × Q) {rBase rLearn εSafe : ℝ}
    (h : rLearn ≤ rBase + εSafe) :
    noHarmSelect candBase candLearn rBase rLearn εSafe = candLearn := by
  rw [noHarmSelect_def]
  exact ite_eq_left h

/-- When the no-harm condition fails (`rBase + εSafe < rLearn`), `noHarmSelect` falls back to
the baseline candidate. -/
@[simp]
theorem noHarmSelect_of_gt (candBase candLearn : X × Q) {rBase rLearn εSafe : ℝ}
    (h : rBase + εSafe < rLearn) :
    noHarmSelect candBase candLearn rBase rLearn εSafe = candBase := by
  rw [noHarmSelect_def]
  exact ite_eq_right (not_le.mpr h)

/-- When `¬ NoHarmAccepts rBase rLearn εSafe`, `noHarmSelect` falls back to the baseline. -/
theorem noHarmSelect_of_not_accepts (candBase candLearn : X × Q) {rBase rLearn εSafe : ℝ}
    (h : ¬ NoHarmAccepts rBase rLearn εSafe) :
    noHarmSelect candBase candLearn rBase rLearn εSafe = candBase := by
  rw [noHarmSelect_def]
  exact ite_eq_right ((noHarmAccepts_iff rBase rLearn εSafe).not.mp h)

/-- No-harm selector `S_NH` acting on noisy data `yδ` given a baseline reconstruction procedure
`aBase`, a learned reconstruction procedure `aLearn`, a shared certificate rule `cert`, and a
safety tolerance `εSafe`. -/
noncomputable def noHarmSelector (aBase aLearn : Y → X × Q) (cert : X × Q → ℝ) (εSafe : ℝ)
    (yδ : Y) : X × Q :=
  noHarmSelect (aBase yδ) (aLearn yδ) (cert (aBase yδ)) (cert (aLearn yδ)) εSafe

/-- Definitional equation for `noHarmSelector`. -/
theorem noHarmSelector_def (aBase aLearn : Y → X × Q) (cert : X × Q → ℝ) (εSafe : ℝ) (yδ : Y) :
    noHarmSelector aBase aLearn cert εSafe yδ =
      noHarmSelect (aBase yδ) (aLearn yδ) (cert (aBase yδ)) (cert (aLearn yδ)) εSafe := by
  rfl

/-- `noHarmSelector` returns `aLearn yδ` when `cert (aLearn yδ) ≤ cert (aBase yδ) + εSafe`. -/
@[simp]
theorem noHarmSelector_of_le (aBase aLearn : Y → X × Q) (cert : X × Q → ℝ) {εSafe : ℝ} {yδ : Y}
    (h : cert (aLearn yδ) ≤ cert (aBase yδ) + εSafe) :
    noHarmSelector aBase aLearn cert εSafe yδ = aLearn yδ := by
  rw [noHarmSelector_def, noHarmSelect_of_le _ _ h]

/-- `noHarmSelector` returns `aBase yδ` when `cert (aBase yδ) + εSafe < cert (aLearn yδ)`. -/
@[simp]
theorem noHarmSelector_of_gt (aBase aLearn : Y → X × Q) (cert : X × Q → ℝ) {εSafe : ℝ} {yδ : Y}
    (h : cert (aBase yδ) + εSafe < cert (aLearn yδ)) :
    noHarmSelector aBase aLearn cert εSafe yδ = aBase yδ := by
  rw [noHarmSelector_def, noHarmSelect_of_gt _ _ h]

end NoHarmDefs

/-! ### 2. No-Harm Certificate Dominance and Strict No-Harm Rule -/

section NoHarmTheorems

variable {X Q Y Z B₀ : Type*}

/-- General no-harm certificate dominance for `noHarmSelect`: if `ε_safe ≥ 0` and both candidates
satisfy their respective certified bounds `‖q_base - q†‖ ≤ rBase` and `‖q_learn - q†‖ ≤ rLearn`,
then the selected parameter satisfies `‖q_safe - q†‖ ≤ rBase + εSafe`, and when the learned
candidate is rejected, `‖q_safe - q†‖ ≤ rBase`. -/
theorem no_harm_select_dominance [SeminormedAddCommGroup Q]
    {candBase candLearn : X × Q} {qExact : Q} {rBase rLearn εSafe : ℝ}
    (hε : 0 ≤ εSafe)
    (hbase : ‖candBase.2 - qExact‖ ≤ rBase)
    (hlearn : ‖candLearn.2 - qExact‖ ≤ rLearn) :
    ‖(noHarmSelect candBase candLearn rBase rLearn εSafe).2 - qExact‖ ≤ rBase + εSafe ∧
      (¬ NoHarmAccepts rBase rLearn εSafe →
        ‖(noHarmSelect candBase candLearn rBase rLearn εSafe).2 - qExact‖ ≤ rBase) := by
  constructor
  · by_cases hacc : rLearn ≤ rBase + εSafe
    · rw [noHarmSelect_of_le _ _ hacc]
      exact hlearn.trans hacc
    · rw [noHarmSelect_of_gt _ _ (lt_of_not_ge hacc)]
      linarith
  · intro hrej
    rw [noHarmSelect_of_not_accepts _ _ hrej]
    exact hbase

/-- **No-harm certificate dominance**: assume `ε_safe ≥ 0` and that both `aBase yδ` and
`aLearn yδ` are certificate-valid with respect to `cert`. Then the no-harm selected output
`(u_safe, q_safe) = S_NH(yδ)` satisfies `‖q_safe - q†‖ ≤ cert (aBase yδ) + εSafe`, and if the
learned reconstruction is rejected then `‖q_safe - q†‖ ≤ cert (aBase yδ)`. -/
theorem no_harm_certificate_dominance [SeminormedAddCommGroup Q]
    {aBase aLearn : Y → X × Q} {cert : X × Q → ℝ} {qExact : Q} {εSafe : ℝ} {yδ : Y}
    (hε : 0 ≤ εSafe)
    (hbase : IsCertificateValid qExact cert (aBase yδ))
    (hlearn : IsCertificateValid qExact cert (aLearn yδ)) :
    ‖(noHarmSelector aBase aLearn cert εSafe yδ).2 - qExact‖ ≤ cert (aBase yδ) + εSafe ∧
      (¬ NoHarmAccepts (cert (aBase yδ)) (cert (aLearn yδ)) εSafe →
        ‖(noHarmSelector aBase aLearn cert εSafe yδ).2 - qExact‖ ≤ cert (aBase yδ)) := by
  rw [noHarmSelector_def]
  exact no_harm_select_dominance hε
    ((isCertificateValid_iff qExact cert (aBase yδ)).mp hbase)
    ((isCertificateValid_iff qExact cert (aLearn yδ)).mp hlearn)

/-- Standalone rejected-case dominance bound: when the learned candidate is rejected, only
certificate validity of the baseline is needed to guarantee `‖q_safe - q†‖ ≤ cert (aBase yδ)`. -/
theorem no_harm_certificate_dominance_rejected [SeminormedAddCommGroup Q]
    {aBase aLearn : Y → X × Q} {cert : X × Q → ℝ} {qExact : Q} {εSafe : ℝ} {yδ : Y}
    (hbase : IsCertificateValid qExact cert (aBase yδ))
    (hrej : ¬ NoHarmAccepts (cert (aBase yδ)) (cert (aLearn yδ)) εSafe) :
    ‖(noHarmSelector aBase aLearn cert εSafe yδ).2 - qExact‖ ≤ cert (aBase yδ) := by
  rw [noHarmSelector_def, noHarmSelect_of_not_accepts _ _ hrej]
  exact (isCertificateValid_iff qExact cert (aBase yδ)).mp hbase

/-- **Strict no-harm rule** (`ε_safe = 0`): if both `aBase yδ` and `aLearn yδ` are
certificate-valid, then the selected reconstruction satisfies `‖q_safe - q†‖ ≤ cert (aBase yδ)`,
and whenever the learned reconstruction is accepted, `cert (aLearn yδ) ≤ cert (aBase yδ)`. -/
theorem strict_no_harm_rule [SeminormedAddCommGroup Q]
    {aBase aLearn : Y → X × Q} {cert : X × Q → ℝ} {qExact : Q} {yδ : Y}
    (hbase : IsCertificateValid qExact cert (aBase yδ))
    (hlearn : IsCertificateValid qExact cert (aLearn yδ)) :
    ‖(noHarmSelector aBase aLearn cert 0 yδ).2 - qExact‖ ≤ cert (aBase yδ) ∧
      (NoHarmAccepts (cert (aBase yδ)) (cert (aLearn yδ)) 0 →
        cert (aLearn yδ) ≤ cert (aBase yδ)) := by
  have hdom := (no_harm_certificate_dominance (le_refl (0 : ℝ)) hbase hlearn).1
  refine ⟨by simpa only [add_zero] using hdom, ?_⟩
  intro hacc
  simpa only [noHarmAccepts_iff, add_zero] using hacc

/-- Deterministic residual-certificate specialization of no-harm dominance: under the observation
noise model and conditional inverse stability, if both baseline and learned outputs lie in the
admissible set `A` and `ε_safe ≥ 0`, then `S_NH` with the deterministic radius `R_δ` guarantees
`‖q_safe - q†‖ ≤ R_δ(u_base, q_base) + ε_safe`. -/
theorem deterministic_no_harm_dominance [SeminormedAddCommGroup Q] [SeminormedAddCommGroup Y]
    [SeminormedAddCommGroup Z] [SeminormedAddCommGroup B₀]
    {H : X → Y} {N : X → Q → Z} {B : X → Q → B₀} {uExact : X} {qExact : Q} {yδ : Y}
    {cStab p δ εSafe : ℝ} {A : Set (X × Q)} {aBase aLearn : Y → X × Q}
    (hobs : HasObservationNoise H uExact yδ δ)
    (hstab : HasConditionalStability H N B uExact qExact cStab p A)
    (hε : 0 ≤ εSafe)
    (hbaseAdm : aBase yδ ∈ A) (hlearnAdm : aLearn yδ ∈ A) :
    ‖(noHarmSelector aBase aLearn
        (fun c ↦ uncertaintyRadius H N B yδ cStab p δ c.1 c.2) εSafe yδ).2 - qExact‖ ≤
      uncertaintyRadius H N B yδ cStab p δ (aBase yδ).1 (aBase yδ).2 + εSafe :=
  (no_harm_certificate_dominance hε
    (isCertificateValid_uncertaintyRadius hobs hstab hbaseAdm)
    (isCertificateValid_uncertaintyRadius hobs hstab hlearnAdm)).1

end NoHarmTheorems

/-! ### 3. Algorithmic Decision Label, Sufficiency Ratio, and Demonstrative Applications -/

section AlgorithmAndApplications

variable {X Q : Type*}

/-- Decision label returned by the no-harm certification-and-selection algorithm. -/
inductive NoHarmDecision
  /-- The learned reconstruction satisfies `R_learn ≤ R_base + ε_safe` and is selected. -/
  | accept
  /-- The learned reconstruction fails `R_learn ≤ R_base + ε_safe` and the baseline is returned. -/
  | reject
  deriving DecidableEq, Repr

/-- Decision rule computing the accept/reject label from baseline and learned certified radii
and safety tolerance `εSafe`. -/
noncomputable def noHarmDecision (rBase rLearn εSafe : ℝ) : NoHarmDecision := by
  classical
  exact if rLearn ≤ rBase + εSafe then .accept else .reject

/-- Definitional equation for `noHarmDecision`. -/
theorem noHarmDecision_def (rBase rLearn εSafe : ℝ) :
    noHarmDecision rBase rLearn εSafe =
      @ite NoHarmDecision (rLearn ≤ rBase + εSafe) (Classical.propDecidable _) .accept .reject := by
  rfl

/-- Characterization of when the no-harm algorithm outputs `.accept`. -/
@[simp]
theorem noHarmDecision_eq_accept_iff (rBase rLearn εSafe : ℝ) :
    noHarmDecision rBase rLearn εSafe = .accept ↔ NoHarmAccepts rBase rLearn εSafe := by
  rw [noHarmDecision_def, noHarmAccepts_iff]
  split_ifs with h <;> simp [h]

/-- Characterization of when the no-harm algorithm outputs `.reject`. -/
@[simp]
theorem noHarmDecision_eq_reject_iff (rBase rLearn εSafe : ℝ) :
    noHarmDecision rBase rLearn εSafe = .reject ↔ ¬ NoHarmAccepts rBase rLearn εSafe := by
  rw [noHarmDecision_def, noHarmAccepts_iff]
  split_ifs with h <;> simp [h]

/-- Consistency between `.accept` and `noHarmSelect`: when the decision is `.accept`, the
selected reconstruction is the learned candidate. -/
theorem noHarmSelect_of_decision_accept (candBase candLearn : X × Q) {rBase rLearn εSafe : ℝ}
    (h : noHarmDecision rBase rLearn εSafe = .accept) :
    noHarmSelect candBase candLearn rBase rLearn εSafe = candLearn :=
  noHarmSelect_of_le candBase candLearn ((noHarmDecision_eq_accept_iff rBase rLearn εSafe).mp h)

/-- Consistency between `.reject` and `noHarmSelect`: when the decision is `.reject`, the
selected reconstruction falls back to the baseline candidate. -/
theorem noHarmSelect_of_decision_reject (candBase candLearn : X × Q) {rBase rLearn εSafe : ℝ}
    (h : noHarmDecision rBase rLearn εSafe = .reject) :
    noHarmSelect candBase candLearn rBase rLearn εSafe = candBase :=
  noHarmSelect_of_not_accepts candBase candLearn
    ((noHarmDecision_eq_reject_iff rBase rLearn εSafe).mp h)

/-- Certificate ratio `Γ = R_learn / R_base` governing the strict no-harm sufficiency map. -/
noncomputable def certificateRatio (rBase rLearn : ℝ) : ℝ :=
  rLearn / rBase

/-- Definitional equation for `certificateRatio`. -/
theorem certificateRatio_def (rBase rLearn : ℝ) :
    certificateRatio rBase rLearn = rLearn / rBase := by
  rfl

/-- Operational sufficiency threshold: for positive baseline radius `0 < rBase`, the certificate
ratio satisfies `Γ ≤ 1` if and only if the strict no-harm condition (`ε_safe = 0`) accepts the
learned reconstruction. -/
theorem certificateRatio_le_one_iff {rBase : ℝ} (hBase : 0 < rBase) (rLearn : ℝ) :
    certificateRatio rBase rLearn ≤ 1 ↔ NoHarmAccepts rBase rLearn 0 := by
  rw [certificateRatio_def, noHarmAccepts_iff, add_zero, div_le_one hBase]

/-- Hindsight reconstruction error ratio `E_ratio = ‖q_learn - q†‖ / ‖q_base - q†‖` used as a
validation diagnostic when the exact parameter `q†` is known. -/
noncomputable def hindsightErrorRatio [SeminormedAddCommGroup Q] (qExact qBase qLearn : Q) : ℝ :=
  ‖qLearn - qExact‖ / ‖qBase - qExact‖

/-- Definitional equation for `hindsightErrorRatio`. -/
theorem hindsightErrorRatio_def [SeminormedAddCommGroup Q] (qExact qBase qLearn : Q) :
    hindsightErrorRatio qExact qBase qLearn = ‖qLearn - qExact‖ / ‖qBase - qExact‖ := by
  rfl

/-- For nonzero baseline error `0 < ‖q_base - q†‖`, `E_ratio < 1` holds iff the learned candidate
has strictly smaller parameter error than the baseline. -/
theorem hindsightErrorRatio_lt_one_iff [SeminormedAddCommGroup Q] {qExact qBase : Q}
    (hBase : 0 < ‖qBase - qExact‖) (qLearn : Q) :
    hindsightErrorRatio qExact qBase qLearn < 1 ↔ ‖qLearn - qExact‖ < ‖qBase - qExact‖ := by
  rw [hindsightErrorRatio_def, div_lt_one hBase]

/-- Demonstrative Application 1 (`R_base = 5.375`, `R_learn = 4.930`, `ε_safe = 0`): the learned
reconstruction is accepted and, when the learned certificate is valid, satisfies
`‖q_safe - q†‖ ≤ 4.930 ≤ 5.375`. -/
theorem application1_accept_example [SeminormedAddCommGroup Q]
    (candBase candLearn : X × Q) (qExact : Q)
    (hlearn : ‖candLearn.2 - qExact‖ ≤ (4.930 : ℝ)) :
    noHarmDecision (5.375 : ℝ) (4.930 : ℝ) 0 = .accept ∧
      noHarmSelect candBase candLearn (5.375 : ℝ) (4.930 : ℝ) 0 = candLearn ∧
      ‖(noHarmSelect candBase candLearn (5.375 : ℝ) (4.930 : ℝ) 0).2 - qExact‖ ≤ (4.930 : ℝ) ∧
      (4.930 : ℝ) ≤ (5.375 : ℝ) := by
  have hle : (4.930 : ℝ) ≤ (5.375 : ℝ) + 0 := by norm_num
  refine ⟨?_, noHarmSelect_of_le _ _ hle, ?_, by norm_num⟩
  · rw [noHarmDecision_eq_accept_iff, noHarmAccepts_iff]
    exact hle
  · rw [noHarmSelect_of_le _ _ hle]
    exact hlearn

/-- Demonstrative Application 2 (`R_base = 6.520`, `R_learn = 7.922`, `ε_safe = 0`): the learned
reconstruction is rejected, the selector falls back to the baseline, and under baseline
certificate validity `‖q_safe - q†‖ ≤ 6.520`. -/
theorem application2_reject_example [SeminormedAddCommGroup Q]
    (candBase candLearn : X × Q) (qExact : Q)
    (hbase : ‖candBase.2 - qExact‖ ≤ (6.520 : ℝ)) :
    noHarmDecision (6.520 : ℝ) (7.922 : ℝ) 0 = .reject ∧
      noHarmSelect candBase candLearn (6.520 : ℝ) (7.922 : ℝ) 0 = candBase ∧
      ‖(noHarmSelect candBase candLearn (6.520 : ℝ) (7.922 : ℝ) 0).2 - qExact‖ ≤ (6.520 : ℝ) := by
  have hgt : (6.520 : ℝ) + 0 < (7.922 : ℝ) := by norm_num
  refine ⟨?_, noHarmSelect_of_gt _ _ hgt, ?_⟩
  · rw [noHarmDecision_eq_reject_iff, noHarmAccepts_iff]
    linarith
  · rw [noHarmSelect_of_gt _ _ hgt]
    exact hbase

end AlgorithmAndApplications

end Papers.arxiv_2606_07153
