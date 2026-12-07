module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pouya Ahadi, Kamran Paynabar, "Certifying
   Distributionally Robust Decisions from Projection Observations", arXiv:2610.34493 (v1),
   https://arxiv.org/abs/2610.34493v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2610_34493.CertificateRule
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.UniformSpace.Matrix

/-!
# Fixed-Checkpoint Certification and Compactness Asymptotics

Formalization of Theorem 3, the coordinatewise box outer-set
enclosure, and the sequential-compactness asymptotic certification
guarantee in Section 6 and Appendix A.5 of Ahadi and Paynabar,
*Certifying Distributionally Robust Decisions from Projection Observations*
(`arXiv:2610.34493v1`, <https://arxiv.org/abs/2610.34493v1>):

1. **Generic outer-set certification (Theorem 3, Part 1)**:
   `certifiesByCheckpoint`, `theorem_three_outer_stopping_pointwise`, and
   `theorem_three_outer_stopping_prob`.
2. **Coordinatewise box outer set and local linear modulus (Theorem 3, Part 2)**:
   `boxMeanSlack`, `boxVarSlack`, `boxOuterSet`, `boxConfidenceSet_subset_boxOuterSet`,
   `boxGoodSample_simultaneous_coverage`, `outer_stopping_of_local_modulus`, and
   `theorem_three_box_stopping`.
3. **Sequential compactness and asymptotic margin positivity (Section 6, lines 471–482)**:
   `momentEnlargement`, `compact_fiber_enlargement_eventually_positive`, `tendsto_boxEps_zero`,
   `tendsto_boxVarSlack_zero`, `tendsto_boxMeanSlack_zero`, and
   `boxOuterSet_eventually_positive_contrast`.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_34493.certifiesByCheckpoint`,
  `Papers.arxiv_2610_34493.theorem_three_outer_stopping_pointwise`,
  `Papers.arxiv_2610_34493.theorem_three_outer_stopping_prob`.
- `Papers.arxiv_2610_34493.boxMeanSlack`, `Papers.arxiv_2610_34493.boxVarSlack`,
  `Papers.arxiv_2610_34493.boxOuterSet`,
  `Papers.arxiv_2610_34493.boxConfidenceSet_subset_boxOuterSet`,
  `Papers.arxiv_2610_34493.boxGoodSample_simultaneous_coverage`,
  `Papers.arxiv_2610_34493.outer_stopping_of_local_modulus`,
  `Papers.arxiv_2610_34493.theorem_three_box_stopping`.
- `Papers.arxiv_2610_34493.momentEnlargement`,
  `Papers.arxiv_2610_34493.compact_fiber_enlargement_eventually_positive`,
  `Papers.arxiv_2610_34493.tendsto_boxEps_zero`,
  `Papers.arxiv_2610_34493.tendsto_boxVarSlack_zero`,
  `Papers.arxiv_2610_34493.tendsto_boxMeanSlack_zero`,
  `Papers.arxiv_2610_34493.boxOuterSet_eventually_positive_contrast`,
  `Papers.arxiv_2610_34493.fixedCheckpointStopping_fin_two_witness`.

## Source correspondence

`main.tex` (`arXiv:2610.34493v1`):

- Section 6 (`\label{sec:guarantees}`, lines 401–460) and Appendix A.5 (`\label{app:proof5}`,
  lines 853–885): `\label{thm:stopping}`, and the coordinatewise box outer-set enclosure.
- Section 6 (lines 471–482): compactness argument for deterministic moment enlargements around
  `B_S(θ★)` and asymptotic vanishing of coordinatewise box widths.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal InnerProductSpace MatrixOrder NNReal Topology

namespace Papers.arxiv_2610_34493

/-! ### 1. Generic Outer-Set Certification (Theorem 3, Part 1) -/

section GenericOuterStopping

private lemma lt_of_lt_sInf' {s : Set ℝ} {x : ℝ} (hs : 0 < sInf s) (hx : x ∈ s) : 0 < x := by
  have hbdd : BddBelow s := by
    by_contra hnb
    rw [Real.sInf_of_not_bddBelow hnb] at hs
    exact lt_irrefl 0 hs
  exact hs.trans_le (csInf_le hbdd hx)

private lemma one_sub_le_of_measureReal_compl_le' {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : Set Ω} {δ : ℝ} (hGc : P.real Gᶜ ≤ δ) :
    1 - δ ≤ P.real G := by
  have huniv : P.real Set.univ ≤ P.real G + P.real Gᶜ := by
    have hsub : Set.univ ⊆ G ∪ Gᶜ := fun x _ ↦ em (x ∈ G)
    exact (measureReal_mono hsub).trans (measureReal_union_le G Gᶜ)
  rw [probReal_univ] at huniv
  linarith

private lemma checkpointCandidate_eq_some_of_unique {M K : ℕ}
    {H : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)}
    {eligible : Prop} {lowerBound : Fin K → Fin K → ℝ} {xstar : Fin K}
    (hcert : checkpointCertifies H eligible lowerBound xstar)
    (huniq : ∀ x : Fin K, x ≠ xstar → ¬checkpointCertifies H eligible lowerBound x) :
    checkpointCandidate H eligible lowerBound = some xstar := by
  rw [checkpointCandidate_def, List.find?_eq_some_iff_append]
  refine ⟨(@decide_eq_true_iff _ (Classical.propDecidable _)).mpr hcert, ?_⟩
  obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem (List.mem_finRange xstar)
  refine ⟨l₁, l₂, hsplit, fun y hy ↦ ?_⟩
  have hnodup : (l₁ ++ xstar :: l₂).Nodup := hsplit ▸ List.nodup_finRange K
  have hy_ne : y ≠ xstar := by
    intro hy_eq
    subst hy_eq
    exact (List.nodup_append.mp hnodup).2.2 y hy y List.mem_cons_self rfl
  simp only [Bool.not_eq_true', decide_eq_false_iff_not]
  exact huniq y hy_ne

private lemma checkpointRule_eq_some_of_le {M J K : ℕ}
    {H : Fin J → Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)}
    {eligible : Fin J → Prop} {lowerBound : Fin J → Fin K → Fin K → ℝ}
    {j₀ : Fin J} {xstar : Fin K}
    (hcand₀ : checkpointCandidate (H j₀) (eligible j₀) (lowerBound j₀) = some xstar)
    (hno_wrong : ∀ (j : Fin J), j ≤ j₀ → ∀ x : Fin K, x ≠ xstar →
      ¬checkpointCertifies (H j) (eligible j) (lowerBound j) x) :
    checkpointRule H eligible lowerBound = some xstar ∧
      ∃ j : Fin J, j ≤ j₀ ∧ checkpointCandidate (H j) (eligible j) (lowerBound j) = some xstar := by
  let S_cert : Finset (Fin J) :=
    Finset.univ.filter fun j : Fin J ↦
      (checkpointCandidate (H j) (eligible j) (lowerBound j)).isSome
  have hj₀_mem : j₀ ∈ S_cert := by
    simp [S_cert, hcand₀]
  let jstar : Fin J := S_cert.min' ⟨j₀, hj₀_mem⟩
  have hjstar_mem : jstar ∈ S_cert := Finset.min'_mem S_cert ⟨j₀, hj₀_mem⟩
  have hjstar_le : jstar ≤ j₀ := Finset.min'_le S_cert j₀ hj₀_mem
  have hjstar_isSome :
      (checkpointCandidate (H jstar) (eligible jstar) (lowerBound jstar)).isSome :=
    (Finset.mem_filter.mp hjstar_mem).2
  obtain ⟨x', hx'⟩ := Option.isSome_iff_exists.mp hjstar_isSome
  have hx'_eq : x' = xstar := by
    by_contra hne
    exact hno_wrong jstar hjstar_le x' hne (checkpointCertifies_of_checkpointCandidate_eq_some hx')
  subst hx'_eq
  refine ⟨?_, jstar, hjstar_le, hx'⟩
  rw [checkpointRule_def, List.findSome?_eq_some_iff]
  obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem (List.mem_finRange jstar)
  refine ⟨l₁, jstar, l₂, hsplit, hx', fun b hb ↦ ?_⟩
  have hsorted : (l₁ ++ jstar :: l₂).Pairwise (· < ·) := hsplit ▸ List.pairwise_lt_finRange J
  have hb_lt : b < jstar :=
    (List.pairwise_append.mp hsorted).2.2 b hb jstar List.mem_cons_self
  have hb_not_mem : b ∉ S_cert := fun hb_mem ↦
    not_lt.mpr (Finset.min'_le S_cert b hb_mem) hb_lt
  have hb_not_isSome : ¬(checkpointCandidate (H b) (eligible b) (lowerBound b)).isSome := by
    simpa [S_cert] using hb_not_mem
  exact Option.not_isSome_iff_eq_none.mp hb_not_isSome

/-- Decision `xstar : Fin K` is certified by checkpoint `j₀ : Fin J`
when `checkpointRule` outputs `some xstar` and some checkpoint `j ≤ j₀` produces
`checkpointCandidate (H j) (eligible j) (lowerBound j) = some xstar`. -/
def certifiesByCheckpoint {M J K : ℕ}
    (H : Fin J → Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ))
    (eligible : Fin J → Prop) (lowerBound : Fin J → Fin K → Fin K → ℝ)
    (j₀ : Fin J) (xstar : Fin K) : Prop :=
  checkpointRule H eligible lowerBound = some xstar ∧
    ∃ j : Fin J, j ≤ j₀ ∧ checkpointCandidate (H j) (eligible j) (lowerBound j) = some xstar

theorem certifiesByCheckpoint_def {M J K : ℕ}
    (H : Fin J → Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ))
    (eligible : Fin J → Prop) (lowerBound : Fin J → Fin K → Fin K → ℝ)
    (j₀ : Fin J) (xstar : Fin K) :
    certifiesByCheckpoint H eligible lowerBound j₀ xstar =
      (checkpointRule H eligible lowerBound = some xstar ∧
        ∃ j : Fin J, j ≤ j₀ ∧
          checkpointCandidate (H j) (eligible j) (lowerBound j) = some xstar) := by
  rfl

@[simp, grind =]
theorem certifiesByCheckpoint_iff {M J K : ℕ}
    (H : Fin J → Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ))
    (eligible : Fin J → Prop) (lowerBound : Fin J → Fin K → Fin K → ℝ)
    (j₀ : Fin J) (xstar : Fin K) :
    certifiesByCheckpoint H eligible lowerBound j₀ xstar ↔
      checkpointRule H eligible lowerBound = some xstar ∧
        ∃ j : Fin J, j ≤ j₀ ∧
          checkpointCandidate (H j) (eligible j) (lowerBound j) = some xstar := by
  rfl

/-- **Theorem 3, Part 1 (Pointwise generic outer-set certification, Appendix A.5
`\label{app:proof5}`)**: on the event that
`θ★ ∈ H j ⊆ E j` at every eligible checkpoint, if checkpoint `j₀` is eligible, the contrast
infima over `E j₀` exceed `η ≥ 0`, every `lowerBound j` (`j ≤ j₀`) is sound, and
`lowerBound j₀ xstar z` is within `η` of the exact infimum over `H j₀`, then `checkpointRule`
certifies `x★` by checkpoint `j₀`. -/
theorem theorem_three_outer_stopping_pointwise {M J K : ℕ}
    {c : ℝ} {φX : Fin K → EuclideanSpace ℝ (Fin M)}
    {H E : Fin J → Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)}
    {eligible : Fin J → Prop} {lowerBound : Fin J → Fin K → Fin K → ℝ}
    {θstar : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ}
    {j₀ : Fin J} {xstar : Fin K} {η : ℝ}
    (hcov : ∀ j : Fin J, eligible j → θstar ∈ H j ∧ H j ⊆ E j)
    (helig₀ : eligible j₀)
    (hη : 0 ≤ η)
    (houter : ∀ z : Fin K, z ≠ xstar →
      η < sInf ((fun θ ↦ droRisk c θ.1 θ.2 (φX z) - droRisk c θ.1 θ.2 (φX xstar)) '' E j₀))
    (hsound : ∀ (j : Fin J), j ≤ j₀ → eligible j → (H j).Nonempty → ∀ x z : Fin K, z ≠ x →
      lowerBound j x z ≤
        sInf ((fun θ ↦ droRisk c θ.1 θ.2 (φX z) - droRisk c θ.1 θ.2 (φX x)) '' H j))
    (hacc₀ : (H j₀).Nonempty → ∀ z : Fin K, z ≠ xstar →
      sInf ((fun θ ↦ droRisk c θ.1 θ.2 (φX z) - droRisk c θ.1 θ.2 (φX xstar)) '' H j₀) - η ≤
        lowerBound j₀ xstar z) :
    certifiesByCheckpoint H eligible lowerBound j₀ xstar := by
  obtain ⟨hθstar_Hj₀, hHj₀_sub⟩ := hcov j₀ helig₀
  have hθstar_Ej₀ : θstar ∈ E j₀ := hHj₀_sub hθstar_Hj₀
  have hno_wrong : ∀ (j : Fin J), j ≤ j₀ → ∀ x : Fin K, x ≠ xstar →
      ¬checkpointCertifies (H j) (eligible j) (lowerBound j) x := by
    intro j hj x hx_ne hcert_raw
    rw [checkpointCertifies_iff] at hcert_raw
    obtain ⟨helig_j, _, hcert_j⟩ := hcert_raw
    obtain ⟨hθstar_Hj, _⟩ := hcov j helig_j
    have hpos_lb : 0 < lowerBound j x xstar := hcert_j xstar hx_ne.symm
    have hpos_inf :
        0 < sInf ((fun θ ↦ droRisk c θ.1 θ.2 (φX xstar) - droRisk c θ.1 θ.2 (φX x)) '' H j) :=
      hpos_lb.trans_le (hsound j hj helig_j ⟨θstar, hθstar_Hj⟩ x xstar hx_ne.symm)
    have hdiff₁ : 0 < droRisk c θstar.1 θstar.2 (φX xstar) - droRisk c θstar.1 θstar.2 (φX x) :=
      lt_of_lt_sInf' hpos_inf ⟨θstar, hθstar_Hj, rfl⟩
    have hpos_outer :
        0 < sInf ((fun θ ↦ droRisk c θ.1 θ.2 (φX x) - droRisk c θ.1 θ.2 (φX xstar)) '' E j₀) :=
      hη.trans_lt (houter x hx_ne)
    have hdiff₂ : 0 < droRisk c θstar.1 θstar.2 (φX x) - droRisk c θstar.1 θstar.2 (φX xstar) :=
      lt_of_lt_sInf' hpos_outer ⟨θstar, hθstar_Ej₀, rfl⟩
    linarith
  have hcert₀ : checkpointCertifies (H j₀) (eligible j₀) (lowerBound j₀) xstar := by
    rw [checkpointCertifies_iff]
    refine ⟨helig₀, ⟨θstar, hθstar_Hj₀⟩, fun z hz ↦ ?_⟩
    let f := fun θ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ ↦
      droRisk c θ.1 θ.2 (φX z) - droRisk c θ.1 θ.2 (φX xstar)
    have hbdd_E : BddBelow (f '' E j₀) := by
      by_contra hnb
      have h0 := Real.sInf_of_not_bddBelow hnb
      have hpos : 0 < sInf (f '' E j₀) := hη.trans_lt (houter z hz)
      linarith
    have hinf_le : sInf (f '' E j₀) ≤ sInf (f '' H j₀) :=
      csInf_le_csInf hbdd_E ⟨f θstar, θstar, hθstar_Hj₀, rfl⟩ (Set.image_mono hHj₀_sub)
    have hlb_z := hacc₀ ⟨θstar, hθstar_Hj₀⟩ z hz
    have hout_z := houter z hz
    linarith
  have hcand₀ : checkpointCandidate (H j₀) (eligible j₀) (lowerBound j₀) = some xstar :=
    checkpointCandidate_eq_some_of_unique hcert₀ (hno_wrong j₀ le_rfl)
  exact checkpointRule_eq_some_of_le hcand₀ hno_wrong

/-- **Theorem 3, Part 1 (Probabilistic generic outer-set certification)**:
if `θ★ ∈ H j ω ⊆ E j ω` holds simultaneously across all eligible checkpoints with probability at
least `1 - δ` (where `E j ω` may be deterministic or depend on offline calibration), then the
outer-set certification implication holds simultaneously with probability at least `1 - δ`. -/
theorem theorem_three_outer_stopping_prob {M J K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {c : ℝ} {φX : Fin K → EuclideanSpace ℝ (Fin M)}
    {H E : Fin J → Ω → Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)}
    {eligible : Fin J → Ω → Prop} {lowerBound : Fin J → Ω → Fin K → Fin K → ℝ}
    {θstar : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ}
    {j₀ : Fin J} {xstar : Fin K} {η δ : ℝ}
    (hη : 0 ≤ η)
    (hcov : 1 - δ ≤
      P.real {ω | ∀ j : Fin J, eligible j ω → θstar ∈ H j ω ∧ H j ω ⊆ E j ω}) :
    1 - δ ≤ P.real {ω |
      (eligible j₀ ω ∧
        (∀ z : Fin K, z ≠ xstar →
          η < sInf ((fun θ ↦ droRisk c θ.1 θ.2 (φX z) - droRisk c θ.1 θ.2 (φX xstar)) ''
            E j₀ ω)) ∧
        (∀ (j : Fin J), j ≤ j₀ → eligible j ω → (H j ω).Nonempty → ∀ x z : Fin K, z ≠ x →
          lowerBound j ω x z ≤
            sInf ((fun θ ↦ droRisk c θ.1 θ.2 (φX z) - droRisk c θ.1 θ.2 (φX x)) '' H j ω)) ∧
        ((H j₀ ω).Nonempty → ∀ z : Fin K, z ≠ xstar →
          sInf ((fun θ ↦ droRisk c θ.1 θ.2 (φX z) - droRisk c θ.1 θ.2 (φX xstar)) '' H j₀ ω) - η ≤
            lowerBound j₀ ω xstar z)) →
        certifiesByCheckpoint (fun j ↦ H j ω) (fun j ↦ eligible j ω)
          (fun j ↦ lowerBound j ω) j₀ xstar} := by
  refine hcov.trans (measureReal_mono ?_)
  rintro ω hG ⟨helig₀, houter, hsound, hacc₀⟩
  exact theorem_three_outer_stopping_pointwise
    (fun j hj ↦ hG j hj) helig₀ hη houter hsound hacc₀

end GenericOuterStopping

/-! ### 2. Coordinatewise Box Outer Set and Local Linear Modulus (Theorem 3, Part 2) -/

section BoxOuterStopping

/-- Coordinatewise mean outer-set radius `d^m_{q,j} = 2 √((2 v_q★ L / n) (1 + ε)/(1 - ε))`
(`\label{sec:guarantees}`, line 441). -/
def boxMeanSlack (vstar L : ℝ) (n : ℕ) (ε : ℝ) : ℝ :=
  2 * Real.sqrt (2 * vstar * L / (n : ℝ) * ((1 + ε) / (1 - ε)))

theorem boxMeanSlack_def (vstar L : ℝ) (n : ℕ) (ε : ℝ) :
    boxMeanSlack vstar L n ε =
      2 * Real.sqrt (2 * vstar * L / (n : ℝ) * ((1 + ε) / (1 - ε))) := by
  rfl

@[simp, grind =]
theorem boxMeanSlack_apply (vstar L : ℝ) (n : ℕ) (ε : ℝ) :
    boxMeanSlack vstar L n ε =
      2 * Real.sqrt (2 * vstar * L / (n : ℝ) * ((1 + ε) / (1 - ε))) := by
  rfl

theorem boxMeanSlack_nonneg (vstar L : ℝ) (n : ℕ) (ε : ℝ) :
    0 ≤ boxMeanSlack vstar L n ε := by
  rw [boxMeanSlack_def]
  positivity

/-- Coordinatewise variance outer-set radius `d^v_{q,j} = 2 ε v_q★ / (1 - ε)`
(`\label{sec:guarantees}`, line 444). -/
def boxVarSlack (vstar ε : ℝ) : ℝ :=
  2 * ε * vstar / (1 - ε)

theorem boxVarSlack_def (vstar ε : ℝ) :
    boxVarSlack vstar ε = 2 * ε * vstar / (1 - ε) := by
  rfl

@[simp, grind =]
theorem boxVarSlack_apply (vstar ε : ℝ) :
    boxVarSlack vstar ε = 2 * ε * vstar / (1 - ε) := by
  rfl

theorem boxVarSlack_nonneg {vstar ε : ℝ} (hv : 0 ≤ vstar) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    0 ≤ boxVarSlack vstar ε := by
  rw [boxVarSlack_def]
  have h1 : 0 < 1 - ε := by linarith
  positivity

/-- Deterministic coordinatewise box outer set `E_j^{box}` (`\label{sec:guarantees}`, line 446):
models `θ ∈ Θ` whose query means and variances lie within `d^m_{q,j}` and `d^v_{q,j}` of `θ★`. -/
def boxOuterSet {M : ℕ} {Q : Type*} (φQ : Q → EuclideanSpace ℝ (Fin M)) (S : Finset Q)
    (Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ))
    (θstar : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)
    (n : S → ℕ) (L : ℝ) :
    Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) :=
  {θ ∈ Θ | ∀ q : S,
    |queryMean φQ θ.1 q.1 - queryMean φQ θstar.1 q.1| ≤
        boxMeanSlack (queryVar φQ θstar.2 q.1) L (n q) (boxEps L (n q)) ∧
      |queryVar φQ θ.2 q.1 - queryVar φQ θstar.2 q.1| ≤
        boxVarSlack (queryVar φQ θstar.2 q.1) (boxEps L (n q))}

theorem boxOuterSet_def {M : ℕ} {Q : Type*} (φQ : Q → EuclideanSpace ℝ (Fin M)) (S : Finset Q)
    (Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ))
    (θstar : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)
    (n : S → ℕ) (L : ℝ) :
    boxOuterSet φQ S Θ θstar n L =
      {θ ∈ Θ | ∀ q : S,
        |queryMean φQ θ.1 q.1 - queryMean φQ θstar.1 q.1| ≤
            boxMeanSlack (queryVar φQ θstar.2 q.1) L (n q) (boxEps L (n q)) ∧
          |queryVar φQ θ.2 q.1 - queryVar φQ θstar.2 q.1| ≤
            boxVarSlack (queryVar φQ θstar.2 q.1) (boxEps L (n q))} := by
  rfl

@[simp, grind =]
theorem mem_boxOuterSet_iff {M : ℕ} {Q : Type*} (φQ : Q → EuclideanSpace ℝ (Fin M))
    (S : Finset Q) (Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ))
    (θstar : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)
    (n : S → ℕ) (L : ℝ) (θ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) :
    θ ∈ boxOuterSet φQ S Θ θstar n L ↔
      θ ∈ Θ ∧ ∀ q : S,
        |queryMean φQ θ.1 q.1 - queryMean φQ θstar.1 q.1| ≤
            boxMeanSlack (queryVar φQ θstar.2 q.1) L (n q) (boxEps L (n q)) ∧
          |queryVar φQ θ.2 q.1 - queryVar φQ θstar.2 q.1| ≤
            boxVarSlack (queryVar φQ θstar.2 q.1) (boxEps L (n q)) := by
  rfl

theorem self_mem_boxOuterSet {M : ℕ} {Q : Type*} (φQ : Q → EuclideanSpace ℝ (Fin M))
    (S : Finset Q) {Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)}
    {θstar : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ} (hθstar : θstar ∈ Θ)
    {n : S → ℕ} {L : ℝ} (hL : 0 ≤ L) (hn : ∀ q : S, 1 ≤ n q)
    (heps : ∀ q : S, boxEps L (n q) < 1) (hv : ∀ q : S, 0 ≤ queryVar φQ θstar.2 q.1) :
    θstar ∈ boxOuterSet φQ S Θ θstar n L := by
  rw [mem_boxOuterSet_iff]
  refine ⟨hθstar, fun q ↦ ⟨?_, ?_⟩⟩
  · simp only [sub_self, abs_zero]
    exact boxMeanSlack_nonneg _ _ _ _
  · simp only [sub_self, abs_zero]
    exact boxVarSlack_nonneg (hv q) (boxEps_nonneg hL (hn q)) (heps q)

/-- **Coordinatewise box outer-set enclosure (Appendix A.5 `\label{app:proof5}`, lines 862–880)**:
on the good Gaussian and chi-square sample event at checkpoint `j`, both `θ★ ∈ C_j` and
`C_j ⊆ E_j^{box}` hold simultaneously whenever `ε_{q,j} < 1` for all `q ∈ S`. -/
theorem boxConfidenceSet_subset_boxOuterSet {M : ℕ} {Q : Type*}
    (φQ : Q → EuclideanSpace ℝ (Fin M)) (S : Finset Q)
    {Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)}
    {θstar : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ} (hθstar : θstar ∈ Θ)
    {ybar sSq : S → ℝ} {n : S → ℕ} {L : ℝ}
    (hL : 0 ≤ L) (hn : ∀ q : S, 2 ≤ n q) (heps : ∀ q : S, boxEps L (n q) < 1)
    (hv : ∀ q : S, 0 ≤ queryVar φQ θstar.2 q.1)
    (hmean_good : ∀ q : S,
      |ybar q - queryMean φQ θstar.1 q.1| ≤
        Real.sqrt (2 * queryVar φQ θstar.2 q.1 * L / (n q : ℝ)))
    (hvar_good : ∀ q : S,
      (1 - boxEps L (n q)) * queryVar φQ θstar.2 q.1 ≤ sSq q ∧
        sSq q ≤ (1 + boxEps L (n q)) * queryVar φQ θstar.2 q.1) :
    θstar ∈ boxConfidenceSet φQ S Θ ybar sSq n L ∧
      boxConfidenceSet φQ S Θ ybar sSq n L ⊆ boxOuterSet φQ S Θ θstar n L := by
  have hstar_mem : θstar ∈ boxConfidenceSet φQ S Θ ybar sSq n L := by
    rw [mem_boxConfidenceSet_of_eligible φQ S Θ ybar sSq n L heps]
    refine ⟨hθstar, fun q ↦ ⟨?_, ?_⟩⟩
    · let ε := boxEps L (n q)
      let vstar := queryVar φQ θstar.2 q.1
      have hε_nonneg : 0 ≤ ε := boxEps_nonneg hL (by have := hn q; omega)
      have hε_lt : ε < 1 := heps q
      have hv_nonneg : 0 ≤ vstar := hv q
      have hv_upper : vstar ≤ boxVarUpper (sSq q) ε := by
        rw [boxVarUpper_def, le_div_iff₀ (by linarith), mul_comm]
        exact (hvar_good q).1
      have hn_pos : (0 : ℝ) < n q := by
        have : (2 : ℝ) ≤ n q := by exact_mod_cast hn q
        linarith
      have hhw : Real.sqrt (2 * vstar * L / (n q : ℝ)) ≤
          boxMeanHalfWidth (boxVarUpper (sSq q) ε) L (n q) := by
        rw [boxMeanHalfWidth_def]
        exact Real.sqrt_le_sqrt (by gcongr)
      obtain ⟨hm_lo, hm_hi⟩ := abs_sub_le_iff.mp ((hmean_good q).trans hhw)
      rw [mem_boxMeanInterval_iff]
      constructor <;> linarith
    · let ε := boxEps L (n q)
      let vstar := queryVar φQ θstar.2 q.1
      have hε_nonneg : 0 ≤ ε := boxEps_nonneg hL (by have := hn q; omega)
      have hε_lt : ε < 1 := heps q
      have hv_nonneg : 0 ≤ vstar := hv q
      rw [mem_boxVarInterval_iff]
      refine ⟨?_, ?_⟩
      · rw [div_le_iff₀ (by linarith)]
        calc sSq q ≤ (1 + ε) * vstar := (hvar_good q).2
          _ = vstar * (1 + ε) := by ring
      · rw [boxVarUpper_def, le_div_iff₀ (by linarith), mul_comm]
        exact (hvar_good q).1
  refine ⟨hstar_mem, fun θ hθ ↦ ?_⟩
  rw [mem_boxConfidenceSet_of_eligible φQ S Θ ybar sSq n L heps] at hθ
  rw [mem_boxOuterSet_iff]
  refine ⟨hθ.1, fun q ↦ ?_⟩
  obtain ⟨hm_mem, hv_mem⟩ := hθ.2 q
  rw [mem_boxMeanInterval_iff] at hm_mem
  rw [mem_boxVarInterval_iff] at hv_mem
  let ε := boxEps L (n q)
  let mstar := queryMean φQ θstar.1 q.1
  let vstar := queryVar φQ θstar.2 q.1
  let m := queryMean φQ θ.1 q.1
  let v := queryVar φQ θ.2 q.1
  have hε_nonneg : 0 ≤ ε := boxEps_nonneg hL (by have := hn q; omega)
  have hε_lt : ε < 1 := heps q
  have h1m : 0 < 1 - ε := by linarith
  have h1p : 0 < 1 + ε := by linarith
  have hv_nonneg : 0 ≤ vstar := hv q
  have hn_pos : (0 : ℝ) < n q := by
    have : (2 : ℝ) ≤ n q := by exact_mod_cast hn q
    linarith
  have hU_le : boxVarUpper (sSq q) ε ≤ vstar * ((1 + ε) / (1 - ε)) := by
    rw [boxVarUpper_def, div_le_iff₀ h1m]
    calc sSq q ≤ (1 + ε) * vstar := (hvar_good q).2
      _ = vstar * ((1 + ε) / (1 - ε)) * (1 - ε) := by
          field_simp [h1m.ne']
  refine ⟨?_, ?_⟩
  · have hm_diff_ybar : |m - ybar q| ≤ boxMeanHalfWidth (boxVarUpper (sSq q) ε) L (n q) :=
      abs_sub_le_iff.mpr ⟨by linarith [hm_mem.2], by linarith [hm_mem.1]⟩
    have hhw_le : boxMeanHalfWidth (boxVarUpper (sSq q) ε) L (n q) ≤
        Real.sqrt (2 * vstar * L / (n q : ℝ) * ((1 + ε) / (1 - ε))) := by
      rw [boxMeanHalfWidth_def]
      refine Real.sqrt_le_sqrt ?_
      calc 2 * boxVarUpper (sSq q) ε * L / (n q : ℝ)
          ≤ 2 * (vstar * ((1 + ε) / (1 - ε))) * L / (n q : ℝ) := by gcongr
        _ = 2 * vstar * L / (n q : ℝ) * ((1 + ε) / (1 - ε)) := by ring
    have hratio_ge : 1 ≤ (1 + ε) / (1 - ε) := (one_le_div h1m).mpr (by linarith)
    have hbase_nonneg : 0 ≤ 2 * vstar * L / (n q : ℝ) := by positivity
    have hmean_good_le : Real.sqrt (2 * vstar * L / (n q : ℝ)) ≤
        Real.sqrt (2 * vstar * L / (n q : ℝ) * ((1 + ε) / (1 - ε))) := by
      refine Real.sqrt_le_sqrt ?_
      calc 2 * vstar * L / (n q : ℝ) = (2 * vstar * L / (n q : ℝ)) * 1 := by ring
        _ ≤ 2 * vstar * L / (n q : ℝ) * ((1 + ε) / (1 - ε)) :=
            mul_le_mul_of_nonneg_left hratio_ge hbase_nonneg
    calc |m - mstar| ≤ |m - ybar q| + |ybar q - mstar| := abs_sub_le m (ybar q) mstar
      _ ≤ boxMeanHalfWidth (boxVarUpper (sSq q) ε) L (n q) +
            Real.sqrt (2 * vstar * L / (n q : ℝ)) := add_le_add hm_diff_ybar (hmean_good q)
      _ ≤ Real.sqrt (2 * vstar * L / (n q : ℝ) * ((1 + ε) / (1 - ε))) +
            Real.sqrt (2 * vstar * L / (n q : ℝ) * ((1 + ε) / (1 - ε))) :=
          add_le_add hhw_le hmean_good_le
      _ = boxMeanSlack vstar L (n q) ε := by
          rw [boxMeanSlack_def]
          ring
  · rw [boxVarSlack_def, abs_le]
    refine ⟨?_, ?_⟩
    · have hlo1 : (1 - ε) * vstar / (1 + ε) ≤ v := by
        calc (1 - ε) * vstar / (1 + ε) ≤ sSq q / (1 + ε) := by
              gcongr
              exact (hvar_good q).1
          _ ≤ v := hv_mem.1
      have hlo2 : -(2 * ε * vstar / (1 - ε)) ≤ (1 - ε) * vstar / (1 + ε) - vstar := by
        rw [neg_le_sub_iff_le_add]
        have hdiff_nonneg :
            0 ≤ ((1 - ε) * vstar / (1 + ε) + 2 * ε * vstar / (1 - ε)) - vstar := by
          have hid : ((1 - ε) * vstar / (1 + ε) + 2 * ε * vstar / (1 - ε)) - vstar =
              4 * ε ^ 2 * vstar / ((1 + ε) * (1 - ε)) := by
            field_simp [h1p.ne', h1m.ne']
            ring
          rw [hid]
          positivity
        linarith
      linarith
    · have hhi1 : v ≤ vstar * ((1 + ε) / (1 - ε)) := hv_mem.2.trans hU_le
      have hid : vstar * ((1 + ε) / (1 - ε)) - vstar = 2 * ε * vstar / (1 - ε) := by
        field_simp [h1m.ne']
        ring
      linarith

/-- Simultaneous `1 - δ` Gaussian and chi-square sample concentration across all checkpoints
`j : Fin J` and queries `q : S`. -/
theorem boxGoodSample_simultaneous_coverage {M J : ℕ} {Q Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (φQ : Q → EuclideanSpace ℝ (Fin M)) (S : Finset Q)
    (θstar : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)
    {n : Fin J → S → ℕ} (hn : ∀ (j : Fin J) (q : S), 2 ≤ n j q)
    {Y : ∀ (j : Fin J) (q : S), Fin (n j q) → Ω → ℝ}
    (hind : ∀ (j : Fin J) (q : S), iIndepFun (Y j q) P)
    (hY : ∀ (j : Fin J) (q : S) (i : Fin (n j q)),
      HasLaw (Y j q i) (queryLaw φQ θstar.1 θstar.2 q.1) P)
    (hv : ∀ q : S, 0 < queryVar φQ θstar.2 q.1)
    {δ : ℝ} (hδ_pos : 0 < δ) (hS_pos : 0 < S.card) (hJ_pos : 0 < J)
    (hδ_le : δ ≤ 4 * (S.card : ℝ) * (J : ℝ)) :
    let L := boxLogTerm S J δ
    1 - δ ≤ P.real {ω | ∀ (j : Fin J) (q : S),
      let ybar := sampleMean (fun i : Fin (n j q) ↦ Y j q i ω)
      let sSq := sampleSumSqDev (fun i : Fin (n j q) ↦ Y j q i ω) / ((n j q : ℝ) - 1)
      |ybar - queryMean φQ θstar.1 q.1| ≤
          Real.sqrt (2 * queryVar φQ θstar.2 q.1 * L / (n j q : ℝ)) ∧
        (1 - boxEps L (n j q)) * queryVar φQ θstar.2 q.1 ≤ sSq ∧
          sSq ≤ (1 + boxEps L (n j q)) * queryVar φQ θstar.2 q.1} := by
  intro L
  have hL_nonneg : 0 ≤ L := boxLogTerm_nonneg S J hδ_pos hδ_le
  have hS_real : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS_pos
  have hJ_real : (0 : ℝ) < J := Nat.cast_pos.mpr hJ_pos
  have hexp_eq : Real.exp (-L) = δ / (4 * (S.card : ℝ) * (J : ℝ)) := by
    dsimp [L]
    rw [boxLogTerm_def, Real.exp_neg, Real.exp_log (by positivity), inv_div]
  let GoodPair : Fin J × S → Set Ω := fun p ↦ {ω |
    let ybar := sampleMean (fun i : Fin (n p.1 p.2) ↦ Y p.1 p.2 i ω)
    let sSq := sampleSumSqDev (fun i : Fin (n p.1 p.2) ↦ Y p.1 p.2 i ω) / ((n p.1 p.2 : ℝ) - 1)
    |ybar - queryMean φQ θstar.1 p.2.1| ≤
        Real.sqrt (2 * queryVar φQ θstar.2 p.2.1 * L / (n p.1 p.2 : ℝ)) ∧
      (1 - boxEps L (n p.1 p.2)) * queryVar φQ θstar.2 p.2.1 ≤ sSq ∧
        sSq ≤ (1 + boxEps L (n p.1 p.2)) * queryVar φQ θstar.2 p.2.1}
  have hBad_le : ∀ p : Fin J × S, P.real (GoodPair p)ᶜ ≤ 4 * Real.exp (-L) := by
    rintro ⟨j, q⟩
    let m : ℝ := queryMean φQ θstar.1 q.1
    let v : ℝ := queryVar φQ θstar.2 q.1
    let σ : ℝ := Real.sqrt v
    have hvq : 0 < v := hv q
    have hσ : 0 < σ := Real.sqrt_pos.mpr hvq
    have hσ_sq : σ ^ 2 = v := Real.sq_sqrt hvq.le
    have hnn : v.toNNReal = ⟨σ ^ 2, sq_nonneg σ⟩ := by
      ext
      rw [Real.coe_toNNReal v hvq.le]
      exact hσ_sq.symm
    have hY' : ∀ i : Fin (n j q), HasLaw (Y j q i) (gaussianReal m ⟨σ ^ 2, sq_nonneg σ⟩) P := by
      intro i
      have hi := hY j q i
      rw [queryLaw_def, projLaw_def, ← queryMean_def, ← queryVar_def] at hi
      dsimp only [m, v]
      rwa [hnn] at hi
    have hcochran := hasLaw_sampleMean_sampleSumSqDev_of_iIndepFun_fin
      (by have := hn j q; omega : 0 < n j q) hσ (hind j q) hY'
    have hvn_eq :
        (⟨σ ^ 2 / (n j q : ℝ), by positivity⟩ : ℝ≥0) = ⟨v / (n j q : ℝ), by positivity⟩ := by
      ext
      simp [hσ_sq]
    rw [hvn_eq] at hcochran
    let k : ℝ := (n j q : ℝ) - 1
    have hk_pos : 0 < k := by
      have : (2 : ℝ) ≤ n j q := by exact_mod_cast hn j q
      dsimp [k]
      linarith
    have : IsProbabilityMeasure (chiSquaredMeasure ((n j q : ℝ) - 1)) :=
      isProbabilityMeasure_chiSquaredMeasure hk_pos.le
    have : IsProbabilityMeasure (gaussianReal m ⟨v / (n j q : ℝ), by positivity⟩) :=
      instIsProbabilityMeasureGaussianReal _ _
    have hmean_law : HasLaw (fun ω ↦ sampleMean (fun i : Fin (n j q) ↦ Y j q i ω))
        (gaussianReal m ⟨v / (n j q : ℝ), by positivity⟩) P := by
      have hfst : HasLaw Prod.fst
          (((gaussianReal m ⟨v / (n j q : ℝ), by positivity⟩).prod
            (chiSquaredMeasure ((n j q : ℝ) - 1))).fst)
          ((gaussianReal m ⟨v / (n j q : ℝ), by positivity⟩).prod
            (chiSquaredMeasure ((n j q : ℝ) - 1))) :=
        ⟨by fun_prop, rfl⟩
      have hcomp := hfst.comp hcochran
      rw [Measure.fst_prod] at hcomp
      exact hcomp
    have hchi_law : HasLaw (fun ω ↦ sampleSumSqDev (fun i : Fin (n j q) ↦ Y j q i ω) / v)
        (chiSquaredMeasure ((n j q : ℝ) - 1)) P := by
      have hsnd : HasLaw Prod.snd
          (((gaussianReal m ⟨v / (n j q : ℝ), by positivity⟩).prod
            (chiSquaredMeasure ((n j q : ℝ) - 1))).snd)
          ((gaussianReal m ⟨v / (n j q : ℝ), by positivity⟩).prod
            (chiSquaredMeasure ((n j q : ℝ) - 1))) :=
        ⟨by fun_prop, rfl⟩
      have hcomp := hsnd.comp hcochran
      rw [Measure.snd_prod] at hcomp
      simpa only [Function.comp_def, hσ_sq] using hcomp
    let E_mean : Set Ω :=
      {ω | Real.sqrt (2 * (v / (n j q : ℝ)) * L) ≤
        |sampleMean (fun i : Fin (n j q) ↦ Y j q i ω) - m|}
    let E_hi : Set Ω :=
      {ω | 2 * Real.sqrt (k * L) + 2 * L ≤
        sampleSumSqDev (fun i : Fin (n j q) ↦ Y j q i ω) / v - k}
    let E_lo : Set Ω :=
      {ω | 2 * Real.sqrt (k * L) ≤
        k - sampleSumSqDev (fun i : Fin (n j q) ↦ Y j q i ω) / v}
    have hn_pos : (0 : ℝ) < n j q := by
      have : (2 : ℝ) ≤ n j q := by exact_mod_cast hn j q
      linarith
    have hP_mean : P.real E_mean ≤ 2 * Real.exp (-L) :=
      measureReal_abs_sub_ge_le_of_hasLaw_gaussianReal (by positivity) hmean_law hL_nonneg
    have hP_hi : P.real E_hi ≤ Real.exp (-L) :=
      measureReal_sub_ge_le_of_hasLaw_chiSquaredMeasure hk_pos hchi_law hL_nonneg
    have hP_lo : P.real E_lo ≤ Real.exp (-L) :=
      measureReal_const_sub_ge_le_of_hasLaw_chiSquaredMeasure hk_pos hchi_law hL_nonneg
    have hsub : (GoodPair (j, q))ᶜ ⊆ E_mean ∪ E_hi ∪ E_lo := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, not_or] at hnot
      obtain ⟨⟨hnot_mean, hnot_hi⟩, hnot_lo⟩ := hnot
      have hlt_mean :
          |sampleMean (fun i : Fin (n j q) ↦ Y j q i ω) - m| <
            Real.sqrt (2 * (v / (n j q : ℝ)) * L) :=
        not_le.mp hnot_mean
      have hlt_hi :
          sampleSumSqDev (fun i : Fin (n j q) ↦ Y j q i ω) / v - k <
            2 * Real.sqrt (k * L) + 2 * L :=
        not_le.mp hnot_hi
      have hlt_lo :
          k - sampleSumSqDev (fun i : Fin (n j q) ↦ Y j q i ω) / v < 2 * Real.sqrt (k * L) :=
        not_le.mp hnot_lo
      let ε : ℝ := boxEps L (n j q)
      have hsqrt_div : Real.sqrt (L / k) = Real.sqrt (k * L) / k := by
        have hsq : (Real.sqrt (k * L) / k) ^ 2 = L / k := by
          rw [div_pow, Real.sq_sqrt (by positivity)]
          field_simp [hk_pos.ne']
        rw [← hsq, Real.sqrt_sq (by positivity)]
      have heps_mul_k : ε * k = 2 * Real.sqrt (k * L) + 2 * L := by
        dsimp [ε, k]
        rw [boxEps_def]
        change (2 * Real.sqrt (L / k) + 2 * L / k) * k = 2 * Real.sqrt (k * L) + 2 * L
        rw [hsqrt_div]
        field_simp [hk_pos.ne']
      let Hω : ℝ := sampleSumSqDev (fun i : Fin (n j q) ↦ Y j q i ω) / v
      let sSqω : ℝ := sampleSumSqDev (fun i : Fin (n j q) ↦ Y j q i ω) / k
      have hsSq_eq : sSqω = v * Hω / k := by
        dsimp [sSqω, Hω]
        rw [mul_div_cancel₀ _ hvq.ne']
      have hm_good :
          |sampleMean (fun i : Fin (n j q) ↦ Y j q i ω) - m| ≤
            Real.sqrt (2 * v * L / (n j q : ℝ)) := by
        rw [show 2 * v * L / (n j q : ℝ) = 2 * (v / (n j q : ℝ)) * L by ring]
        exact hlt_mean.le
      have hv_hi : sSqω ≤ (1 + ε) * v := by
        rw [hsSq_eq, div_le_iff₀ hk_pos]
        have h1 : Hω ≤ (1 + ε) * k := by
          dsimp [Hω] at hlt_hi ⊢
          linarith
        calc v * Hω ≤ v * ((1 + ε) * k) := mul_le_mul_of_nonneg_left h1 hvq.le
          _ = (1 + ε) * v * k := by ring
      have hv_lo : (1 - ε) * v ≤ sSqω := by
        rw [hsSq_eq, le_div_iff₀ hk_pos]
        have h1 : (1 - ε) * k ≤ Hω := by
          dsimp [Hω] at hlt_lo ⊢
          linarith
        calc (1 - ε) * v * k = v * ((1 - ε) * k) := by ring
          _ ≤ v * Hω := mul_le_mul_of_nonneg_left h1 hvq.le
      exact hω ⟨hm_good, hv_lo, hv_hi⟩
    calc P.real (GoodPair (j, q))ᶜ
        ≤ P.real (E_mean ∪ E_hi ∪ E_lo) := measureReal_mono hsub
      _ ≤ P.real (E_mean ∪ E_hi) + P.real E_lo := measureReal_union_le _ _
      _ ≤ P.real E_mean + P.real E_hi + P.real E_lo := by
          gcongr
          exact measureReal_union_le _ _
      _ ≤ 2 * Real.exp (-L) + Real.exp (-L) + Real.exp (-L) :=
          add_le_add (add_le_add hP_mean hP_hi) hP_lo
      _ = 4 * Real.exp (-L) := by ring
  let G : Set Ω := {ω | ∀ (j : Fin J) (q : S),
    let ybar := sampleMean (fun i : Fin (n j q) ↦ Y j q i ω)
    let sSq := sampleSumSqDev (fun i : Fin (n j q) ↦ Y j q i ω) / ((n j q : ℝ) - 1)
    |ybar - queryMean φQ θstar.1 q.1| ≤
        Real.sqrt (2 * queryVar φQ θstar.2 q.1 * L / (n j q : ℝ)) ∧
      (1 - boxEps L (n j q)) * queryVar φQ θstar.2 q.1 ≤ sSq ∧
        sSq ≤ (1 + boxEps L (n j q)) * queryVar φQ θstar.2 q.1}
  refine one_sub_le_of_measureReal_compl_le' ?_
  have hsub : Gᶜ ⊆ ⋃ p : Fin J × S, (GoodPair p)ᶜ := by
    intro ω hω
    change ¬∀ (j : Fin J) (q : S), _ at hω
    push Not at hω
    obtain ⟨j, q, hjq⟩ := hω
    exact Set.mem_iUnion.mpr ⟨(j, q), hjq⟩
  calc P.real Gᶜ
      ≤ P.real (⋃ p : Fin J × S, (GoodPair p)ᶜ) := measureReal_mono hsub
    _ ≤ ∑ p : Fin J × S, P.real (GoodPair p)ᶜ :=
        measureReal_iUnion_fintype_le (fun p ↦ (GoodPair p)ᶜ)
    _ ≤ ∑ _p : Fin J × S, 4 * Real.exp (-L) := Finset.sum_le_sum fun p _ ↦ hBad_le p
    _ = ((Fintype.card (Fin J × S) : ℕ) : ℝ) * (4 * Real.exp (-L)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (J : ℝ) * (S.card : ℝ) * (4 * (δ / (4 * (S.card : ℝ) * (J : ℝ)))) := by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.cast_mul, hexp_eq]
    _ = δ := by field_simp [hS_real.ne', hJ_real.ne']

/-- **Local linear modulus implies outer-set separation (`\label{eq:local-modulus}`, Appendix
A.5 lines 880–883)**: if `boxOuterSet ⊆ U`, the local
linear modulus holds on `U` with nonnegative slopes `L^m_{qz}, L^v_{qz} ≥ 0`, and
`\label{eq:stopping-condition}` holds, then `\label{eq:outer-stopping}` holds on `boxOuterSet`. -/
theorem outer_stopping_of_local_modulus {M K : ℕ} {Q : Type*}
    {c : ℝ} {φX : Fin K → EuclideanSpace ℝ (Fin M)}
    (φQ : Q → EuclideanSpace ℝ (Fin M)) (S : Finset Q)
    {Θ U : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)}
    {θstar : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ} (hθstar : θstar ∈ Θ)
    {n : S → ℕ} {L : ℝ} (hL : 0 ≤ L) (hn : ∀ q : S, 1 ≤ n q)
    (heps : ∀ q : S, boxEps L (n q) < 1) (hv : ∀ q : S, 0 ≤ queryVar φQ θstar.2 q.1)
    {xstar : Fin K} {η : ℝ}
    {Lm Lv : S → Fin K → ℝ}
    (hLm : ∀ (q : S) (z : Fin K), 0 ≤ Lm q z)
    (hLv : ∀ (q : S) (z : Fin K), 0 ≤ Lv q z)
    (hsubU : boxOuterSet φQ S Θ θstar n L ⊆ U)
    (hmod : ∀ θ ∈ U, ∀ z : Fin K, z ≠ xstar →
      worstCaseContrast c φX φQ S Θ θstar xstar z -
        ∑ q : S, (Lm q z * |queryMean φQ θ.1 q.1 - queryMean φQ θstar.1 q.1| +
          Lv q z * |queryVar φQ θ.2 q.1 - queryVar φQ θstar.2 q.1|) ≤
        droRisk c θ.1 θ.2 (φX z) - droRisk c θ.1 θ.2 (φX xstar))
    (hcond : ∀ z : Fin K, z ≠ xstar →
      η < worstCaseContrast c φX φQ S Θ θstar xstar z -
        ∑ q : S, (Lm q z * boxMeanSlack (queryVar φQ θstar.2 q.1) L (n q) (boxEps L (n q)) +
          Lv q z * boxVarSlack (queryVar φQ θstar.2 q.1) (boxEps L (n q)))) :
    ∀ z : Fin K, z ≠ xstar →
      η < sInf ((fun θ ↦ droRisk c θ.1 θ.2 (φX z) - droRisk c θ.1 θ.2 (φX xstar)) ''
        boxOuterSet φQ S Θ θstar n L) := by
  intro z hz
  let rhs := worstCaseContrast c φX φQ S Θ θstar xstar z -
    ∑ q : S, (Lm q z * boxMeanSlack (queryVar φQ θstar.2 q.1) L (n q) (boxEps L (n q)) +
      Lv q z * boxVarSlack (queryVar φQ θstar.2 q.1) (boxEps L (n q)))
  have hmem₀ : θstar ∈ boxOuterSet φQ S Θ θstar n L :=
    self_mem_boxOuterSet φQ S hθstar hL hn heps hv
  have hle_inf : rhs ≤
      sInf ((fun θ ↦ droRisk c θ.1 θ.2 (φX z) - droRisk c θ.1 θ.2 (φX xstar)) ''
        boxOuterSet φQ S Θ θstar n L) := by
    refine le_csInf ⟨_, θstar, hmem₀, rfl⟩ ?_
    rintro _ ⟨θ, hθ, rfl⟩
    have hθU : θ ∈ U := hsubU hθ
    rw [mem_boxOuterSet_iff] at hθ
    have hsum_le :
        ∑ q : S, (Lm q z * |queryMean φQ θ.1 q.1 - queryMean φQ θstar.1 q.1| +
          Lv q z * |queryVar φQ θ.2 q.1 - queryVar φQ θstar.2 q.1|) ≤
        ∑ q : S, (Lm q z * boxMeanSlack (queryVar φQ θstar.2 q.1) L (n q) (boxEps L (n q)) +
          Lv q z * boxVarSlack (queryVar φQ θstar.2 q.1) (boxEps L (n q))) := by
      refine Finset.sum_le_sum fun q _ ↦ ?_
      exact add_le_add
        (mul_le_mul_of_nonneg_left (hθ.2 q).1 (hLm q z))
        (mul_le_mul_of_nonneg_left (hθ.2 q).2 (hLv q z))
    have hmod_θ := hmod θ hθU z hz
    dsimp only [rhs]
    linarith
  exact (hcond z hz).trans_le hle_inf

/-- **Theorem 3, Part 2 (Coordinatewise box outer-set certification, Appendix A.5 lines 862–885)**:
under the local linear modulus on a neighborhood `U ⊇ E_{j₀}^{box}` and the coordinatewise
margin condition `\label{eq:stopping-condition}`, the box confidence-set rule certifies `x★` by
checkpoint `j₀` with probability at least `1 - δ` whenever solver error is at most `η ≥ 0`. -/
theorem theorem_three_box_stopping {M J K : ℕ} {Q Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {c : ℝ} {φX : Fin K → EuclideanSpace ℝ (Fin M)}
    (φQ : Q → EuclideanSpace ℝ (Fin M)) (S : Finset Q)
    {Θ U : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)}
    {θstar : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ} (hθstar : θstar ∈ Θ)
    {n : Fin J → S → ℕ} (hn : ∀ (j : Fin J) (q : S), 2 ≤ n j q)
    {Y : ∀ (j : Fin J) (q : S), Fin (n j q) → Ω → ℝ}
    (hind : ∀ (j : Fin J) (q : S), iIndepFun (Y j q) P)
    (hY : ∀ (j : Fin J) (q : S) (i : Fin (n j q)),
      HasLaw (Y j q i) (queryLaw φQ θstar.1 θstar.2 q.1) P)
    (hv : ∀ q : S, 0 < queryVar φQ θstar.2 q.1)
    {δ : ℝ} (hδ_pos : 0 < δ) (hS_pos : 0 < S.card) (hJ_pos : 0 < J)
    (hδ_le : δ ≤ 4 * (S.card : ℝ) * (J : ℝ))
    {j₀ : Fin J} (helig₀ : ∀ q : S, boxEps (boxLogTerm S J δ) (n j₀ q) < 1)
    {xstar : Fin K} {η : ℝ} (hη : 0 ≤ η)
    {Lm Lv : S → Fin K → ℝ}
    (hLm : ∀ (q : S) (z : Fin K), 0 ≤ Lm q z)
    (hLv : ∀ (q : S) (z : Fin K), 0 ≤ Lv q z)
    (hsubU : boxOuterSet φQ S Θ θstar (n j₀) (boxLogTerm S J δ) ⊆ U)
    (hmod : ∀ θ ∈ U, ∀ z : Fin K, z ≠ xstar →
      worstCaseContrast c φX φQ S Θ θstar xstar z -
        ∑ q : S, (Lm q z * |queryMean φQ θ.1 q.1 - queryMean φQ θstar.1 q.1| +
          Lv q z * |queryVar φQ θ.2 q.1 - queryVar φQ θstar.2 q.1|) ≤
        droRisk c θ.1 θ.2 (φX z) - droRisk c θ.1 θ.2 (φX xstar))
    (hcond : ∀ z : Fin K, z ≠ xstar →
      η < worstCaseContrast c φX φQ S Θ θstar xstar z -
        ∑ q : S,
          (Lm q z *
              boxMeanSlack (queryVar φQ θstar.2 q.1) (boxLogTerm S J δ) (n j₀ q)
                (boxEps (boxLogTerm S J δ) (n j₀ q)) +
            Lv q z *
              boxVarSlack (queryVar φQ θstar.2 q.1) (boxEps (boxLogTerm S J δ) (n j₀ q))))
    (lowerBound : Fin J → Ω → Fin K → Fin K → ℝ) :
    let L := boxLogTerm S J δ
    let H := fun (j : Fin J) (ω : Ω) ↦
      let ybar := fun q : S ↦ sampleMean (fun i : Fin (n j q) ↦ Y j q i ω)
      let sSq := fun q : S ↦ sampleSumSqDev (fun i : Fin (n j q) ↦ Y j q i ω) / ((n j q : ℝ) - 1)
      boxConfidenceSet φQ S Θ ybar sSq (n j) L
    let eligible := fun (j : Fin J) (_ : Ω) ↦ ∀ q : S, boxEps L (n j q) < 1
    1 - δ ≤ P.real {ω |
      ((∀ (j : Fin J), j ≤ j₀ → eligible j ω → (H j ω).Nonempty → ∀ x z : Fin K, z ≠ x →
        lowerBound j ω x z ≤
          sInf ((fun θ ↦ droRisk c θ.1 θ.2 (φX z) - droRisk c θ.1 θ.2 (φX x)) '' H j ω)) ∧
      ((H j₀ ω).Nonempty → ∀ z : Fin K, z ≠ xstar →
        sInf ((fun θ ↦ droRisk c θ.1 θ.2 (φX z) - droRisk c θ.1 θ.2 (φX xstar)) '' H j₀ ω) - η ≤
          lowerBound j₀ ω xstar z)) →
      certifiesByCheckpoint (fun j ↦ H j ω) (fun j ↦ eligible j ω)
        (fun j ↦ lowerBound j ω) j₀ xstar} := by
  intro L H eligible
  have hL_nonneg : 0 ≤ L := boxLogTerm_nonneg S J hδ_pos hδ_le
  have houter := outer_stopping_of_local_modulus φQ S hθstar hL_nonneg
    (fun q ↦ by have := hn j₀ q; omega) helig₀ (fun q ↦ (hv q).le) hLm hLv hsubU hmod hcond
  have hgood := boxGoodSample_simultaneous_coverage φQ S θstar hn hind hY hv
    hδ_pos hS_pos hJ_pos hδ_le
  have hcov_outer :
      1 - δ ≤ P.real {ω | ∀ j : Fin J, eligible j ω →
        θstar ∈ H j ω ∧ H j ω ⊆ boxOuterSet φQ S Θ θstar (n j) L} := by
    refine hgood.trans (measureReal_mono ?_)
    intro ω hω j helig_j
    exact boxConfidenceSet_subset_boxOuterSet φQ S hθstar hL_nonneg
      (fun q ↦ hn j q) helig_j (fun q ↦ (hv q).le)
      (fun q ↦ (hω j q).1) (fun q ↦ (hω j q).2)
  have hprob := theorem_three_outer_stopping_prob
    (c := c) (φX := φX) (H := H)
    (E := fun (j : Fin J) (_ : Ω) ↦ boxOuterSet φQ S Θ θstar (n j) L)
    (eligible := eligible) (lowerBound := lowerBound)
    (j₀ := j₀) (xstar := xstar) hη hcov_outer
  refine hprob.trans (measureReal_mono ?_)
  rintro ω hω ⟨hsound, hacc₀⟩
  exact hω ⟨helig₀, houter, hsound, hacc₀⟩

end BoxOuterStopping

/-! ### 3. Sequential Compactness and Asymptotic Margin Positivity -/

section CompactnessAsymptotics

/-- Deterministic coordinatewise moment enlargement `E_r(θ★)` of radius `r` around `B_S(θ★)`
(Section 6, lines 471–476). -/
def momentEnlargement {M : ℕ} {Q : Type*} (φQ : Q → EuclideanSpace ℝ (Fin M))
    (S : Finset Q) (Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ))
    (θstar : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)
    (r : ℝ) : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) :=
  {θ ∈ Θ | ∀ q : S,
    |queryMean φQ θ.1 q.1 - queryMean φQ θstar.1 q.1| ≤ r ∧
      |queryVar φQ θ.2 q.1 - queryVar φQ θstar.2 q.1| ≤ r}

theorem momentEnlargement_def {M : ℕ} {Q : Type*} (φQ : Q → EuclideanSpace ℝ (Fin M))
    (S : Finset Q) (Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ))
    (θstar : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)
    (r : ℝ) :
    momentEnlargement φQ S Θ θstar r =
      {θ ∈ Θ | ∀ q : S,
        |queryMean φQ θ.1 q.1 - queryMean φQ θstar.1 q.1| ≤ r ∧
          |queryVar φQ θ.2 q.1 - queryVar φQ θstar.2 q.1| ≤ r} := by
  rfl

@[simp, grind =]
theorem mem_momentEnlargement_iff {M : ℕ} {Q : Type*} (φQ : Q → EuclideanSpace ℝ (Fin M))
    (S : Finset Q) (Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ))
    (θstar : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)
    (r : ℝ) (θ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) :
    θ ∈ momentEnlargement φQ S Θ θstar r ↔
      θ ∈ Θ ∧ ∀ q : S,
        |queryMean φQ θ.1 q.1 - queryMean φQ θstar.1 q.1| ≤ r ∧
          |queryVar φQ θ.2 q.1 - queryVar φQ θstar.2 q.1| ≤ r := by
  rfl

private lemma compact_fiber_enlargement_eventually_positive_single {M K : ℕ} {Q : Type*}
    {c : ℝ} {φX : Fin K → EuclideanSpace ℝ (Fin M)}
    (φQ : Q → EuclideanSpace ℝ (Fin M)) (S : Finset Q)
    {Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)}
    (hΘ : IsCompact Θ)
    {θstar : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ} (hθstar : θstar ∈ Θ)
    {xstar z : Fin K} (hz : z ≠ xstar)
    (hmargin : 0 < decisionMargin c φX φQ S Θ θstar xstar)
    {r : ℕ → ℝ} (hr_nonneg : ∀ k : ℕ, 0 ≤ r k)
    (hr_tendsto : Tendsto r atTop (nhds 0)) :
    ∃ K_z : ℕ, ∀ k : ℕ, K_z ≤ k →
      0 < sInf ((fun θ ↦ droRisk c θ.1 θ.2 (φX z) - droRisk c θ.1 θ.2 (φX xstar)) ''
        momentEnlargement φQ S Θ θstar (r k)) := by
  by_contra hnot
  push Not at hnot
  let g := fun θ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ ↦
    droRisk c θ.1 θ.2 (φX z) - droRisk c θ.1 θ.2 (φX xstar)
  have hg_cont : Continuous g :=
    (continuous_droRisk c (φX z)).sub (continuous_droRisk c (φX xstar))
  have hex : ∀ N : ℕ, ∃ k ≥ N,
      ∃ θ ∈ momentEnlargement φQ S Θ θstar (r k), g θ < 1 / ((N : ℝ) + 1) := by
    intro N
    obtain ⟨k, hkN, hinf⟩ := hnot N
    have hmem_star : θstar ∈ momentEnlargement φQ S Θ θstar (r k) := by
      rw [mem_momentEnlargement_iff]
      refine ⟨hθstar, fun q ↦ ?_⟩
      simp only [sub_self, abs_zero]
      exact ⟨hr_nonneg k, hr_nonneg k⟩
    have hsub_Θ : momentEnlargement φQ S Θ θstar (r k) ⊆ Θ := fun θ hθ ↦ hθ.1
    have hbdd : BddBelow (g '' momentEnlargement φQ S Θ θstar (r k)) :=
      (hΘ.bddBelow_image hg_cont.continuousOn).mono (Set.image_mono hsub_Θ)
    have hlt : sInf (g '' momentEnlargement φQ S Θ θstar (r k)) < 1 / ((N : ℝ) + 1) :=
      hinf.trans_lt (by positivity)
    obtain ⟨_, ⟨θ, hθ, rfl⟩, hgθ⟩ :=
      (csInf_lt_iff hbdd ⟨g θstar, θstar, hmem_star, rfl⟩).mp hlt
    exact ⟨k, hkN, θ, hθ, hgθ⟩
  choose k hkN θ hθ_mem hgθ using hex
  have hθ_in_Θ : ∀ N : ℕ, θ N ∈ Θ := fun N ↦ (hθ_mem N).1
  let e : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ ≃ₜ
      EuclideanSpace ℝ (Fin M) × (Fin M → Fin M → ℝ) :=
    { toFun := fun p ↦ (p.1, p.2)
      invFun := fun p ↦ (p.1, p.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_id
      continuous_invFun := continuous_id }
  obtain ⟨y_inf, hy_inf_mem, φ, hφ_mono, hy_conv⟩ :=
    (hΘ.image e.continuous).tendsto_subseq (fun N ↦ ⟨θ N, hθ_in_Θ N, rfl⟩)
  obtain ⟨θ_inf, hθ_inf_mem, rfl⟩ := hy_inf_mem
  have hφ_conv : Tendsto (θ ∘ φ) atTop (nhds θ_inf) :=
    (e.continuous_invFun.tendsto (e θ_inf)).comp hy_conv
  have hkφ_atTop : Tendsto (k ∘ φ) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦
      ⟨b, fun m hm ↦ hm.trans ((hφ_mono.id_le m).trans (hkN (φ m)))⟩
  have hr_conv : Tendsto (fun m : ℕ ↦ r (k (φ m))) atTop (nhds 0) :=
    hr_tendsto.comp hkφ_atTop
  have hfiber : θ_inf ∈ fiber φQ S Θ θstar := by
    rw [mem_fiber_iff]
    refine ⟨hθ_inf_mem, funext fun q ↦ ?_⟩
    simp only [obsMap_apply]
    refine Prod.ext ?_ ?_
    · have hm_cont : Continuous
          (fun w : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ ↦
            |queryMean φQ w.1 q.1 - queryMean φQ θstar.1 q.1|) := by
        simp only [queryMean_def]
        exact (((continuous_projMean_left (φQ q.1)).comp continuous_fst).sub continuous_const).abs
      have hm_lim : Tendsto
          (fun m : ℕ ↦ |queryMean φQ (θ (φ m)).1 q.1 - queryMean φQ θstar.1 q.1|)
          atTop (nhds |queryMean φQ θ_inf.1 q.1 - queryMean φQ θstar.1 q.1|) :=
        (hm_cont.tendsto θ_inf).comp hφ_conv
      have hm_zero : |queryMean φQ θ_inf.1 q.1 - queryMean φQ θstar.1 q.1| = 0 :=
        tendsto_nhds_unique hm_lim
          (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr_conv
            (fun m ↦ abs_nonneg _)
            (fun m ↦ ((mem_momentEnlargement_iff _ _ _ _ _ _).mp (hθ_mem (φ m))).2 q |>.1))
      exact sub_eq_zero.mp (abs_eq_zero.mp hm_zero)
    · have hv_cont : Continuous
          (fun w : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ ↦
            |queryVar φQ w.2 q.1 - queryVar φQ θstar.2 q.1|) := by
        simp only [queryVar_def]
        exact (((continuous_projVar_left (φQ q.1)).comp continuous_snd).sub continuous_const).abs
      have hv_lim : Tendsto
          (fun m : ℕ ↦ |queryVar φQ (θ (φ m)).2 q.1 - queryVar φQ θstar.2 q.1|)
          atTop (nhds |queryVar φQ θ_inf.2 q.1 - queryVar φQ θstar.2 q.1|) :=
        (hv_cont.tendsto θ_inf).comp hφ_conv
      have hv_zero : |queryVar φQ θ_inf.2 q.1 - queryVar φQ θstar.2 q.1| = 0 :=
        tendsto_nhds_unique hv_lim
          (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr_conv
            (fun m ↦ abs_nonneg _)
            (fun m ↦ ((mem_momentEnlargement_iff _ _ _ _ _ _).mp (hθ_mem (φ m))).2 q |>.2))
      exact sub_eq_zero.mp (abs_eq_zero.mp hv_zero)
  have hg_lim : Tendsto (fun m : ℕ ↦ g (θ (φ m))) atTop (nhds (g θ_inf)) :=
    (hg_cont.tendsto θ_inf).comp hφ_conv
  have hinv_lim : Tendsto (fun m : ℕ ↦ 1 / ((φ m : ℝ) + 1)) atTop (nhds 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ (φ m : ℝ) + 1) atTop atTop :=
      Filter.Tendsto.atTop_add (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)
        tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop h1
  have hg_nonpos : g θ_inf ≤ 0 :=
    le_of_tendsto_of_tendsto hg_lim hinv_lim (Eventually.of_forall fun m ↦ (hgθ (φ m)).le)
  have hcontrast_pos : 0 < worstCaseContrast c φX φQ S Θ θstar xstar z := by
    rw [decisionMargin_def] at hmargin
    exact lt_of_lt_sInf' hmargin ⟨z, hz, rfl⟩
  rw [worstCaseContrast_def] at hcontrast_pos
  have hg_pos : 0 < g θ_inf := lt_of_lt_sInf' hcontrast_pos ⟨θ_inf, hfiber, rfl⟩
  linarith

/-- **Sequential compactness eventual certification (Section 6, lines 471–476)**: when `Θ` is
compact, `Δ_S(x★; θ★) > 0`, and `r k → 0` with `r k ≥ 0`, every contrast infimum over the
deterministic moment enlargement `momentEnlargement φQ S Θ θstar (r k)` is strictly positive for
all sufficiently large `k`. -/
theorem compact_fiber_enlargement_eventually_positive {M K : ℕ} {Q : Type*}
    {c : ℝ} {φX : Fin K → EuclideanSpace ℝ (Fin M)}
    (φQ : Q → EuclideanSpace ℝ (Fin M)) (S : Finset Q)
    {Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)}
    (hΘ : IsCompact Θ)
    {θstar : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ} (hθstar : θstar ∈ Θ)
    {xstar : Fin K}
    (hmargin : 0 < decisionMargin c φX φQ S Θ θstar xstar)
    {r : ℕ → ℝ} (hr_nonneg : ∀ k : ℕ, 0 ≤ r k)
    (hr_tendsto : Tendsto r atTop (nhds 0)) :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k → ∀ z : Fin K, z ≠ xstar →
      0 < sInf ((fun θ ↦ droRisk c θ.1 θ.2 (φX z) - droRisk c θ.1 θ.2 (φX xstar)) ''
        momentEnlargement φQ S Θ θstar (r k)) := by
  let T : Finset (Fin K) := Finset.univ.filter (· ≠ xstar)
  have hex : ∀ z : Fin K, z ∈ T → ∃ K_z : ℕ, ∀ k : ℕ, K_z ≤ k →
      0 < sInf ((fun θ ↦ droRisk c θ.1 θ.2 (φX z) - droRisk c θ.1 θ.2 (φX xstar)) ''
        momentEnlargement φQ S Θ θstar (r k)) := by
    intro z hz
    exact compact_fiber_enlargement_eventually_positive_single φQ S hΘ hθstar
      (Finset.mem_filter.mp hz).2 hmargin hr_nonneg hr_tendsto
  choose K_z hK_z using hex
  refine ⟨T.attach.sup (fun z ↦ K_z z.1 z.2), fun k hk z hz ↦ ?_⟩
  have hzT : z ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩
  have hle : K_z z hzT ≤ k :=
    (Finset.le_sup (f := fun w : {x // x ∈ T} ↦ K_z w.1 w.2)
      (Finset.mem_attach T ⟨z, hzT⟩)).trans hk
  exact hK_z z hzT k hle

private lemma tendsto_sum_univ {α : Type*} [Fintype α] {f : α → ℕ → ℝ} {a : α → ℝ}
    (hf : ∀ i : α, Tendsto (f i) atTop (nhds (a i))) :
    Tendsto (fun k : ℕ ↦ ∑ i : α, f i k) atTop (nhds (∑ i : α, a i)) := by
  classical
  suffices h : ∀ s : Finset α,
      Tendsto (fun k : ℕ ↦ ∑ i ∈ s, f i k) atTop (nhds (∑ i ∈ s, a i)) from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact (hf x).add ih

/-- Asymptotic vanishing of the relative variance slack `boxEps L (n k) → 0` as `n k → ∞`. -/
theorem tendsto_boxEps_zero {L : ℝ} {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    Tendsto (fun k : ℕ ↦ boxEps L (n k)) atTop (nhds 0) := by
  have hn_real : Tendsto (fun k : ℕ ↦ (n k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hsub1 : Tendsto (fun k : ℕ ↦ (n k : ℝ) - 1) atTop atTop :=
    Filter.Tendsto.atTop_add hn_real tendsto_const_nhds
  have hdiv : Tendsto (fun k : ℕ ↦ L / ((n k : ℝ) - 1)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hsub1
  have hsqrt : Tendsto (fun k : ℕ ↦ Real.sqrt (L / ((n k : ℝ) - 1))) atTop (nhds 0) := by
    have h0 : Tendsto ((fun x : ℝ ↦ Real.sqrt x) ∘ (fun k : ℕ ↦ L / ((n k : ℝ) - 1)))
        atTop (nhds (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hdiv
    rwa [Real.sqrt_zero] at h0
  have h1 : Tendsto (fun k : ℕ ↦ 2 * Real.sqrt (L / ((n k : ℝ) - 1))) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul hsqrt
  have h2 : Tendsto (fun k : ℕ ↦ 2 * L / ((n k : ℝ) - 1)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hsub1
  simpa [boxEps_def] using h1.add h2

/-- Asymptotic vanishing of the variance outer-set slack `boxVarSlack vstar (boxEps L (n k)) → 0`
as `n k → ∞`. -/
theorem tendsto_boxVarSlack_zero (vstar L : ℝ) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    Tendsto (fun k : ℕ ↦ boxVarSlack vstar (boxEps L (n k))) atTop (nhds 0) := by
  have heps := tendsto_boxEps_zero (L := L) hn
  have hnum : Tendsto (fun k : ℕ ↦ 2 * boxEps L (n k) * vstar) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul heps).mul tendsto_const_nhds
  have hden : Tendsto (fun k : ℕ ↦ 1 - boxEps L (n k)) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub heps
  have hdiv : Tendsto ((fun k : ℕ ↦ 2 * boxEps L (n k) * vstar) /
      (fun k : ℕ ↦ 1 - boxEps L (n k))) atTop (nhds (0 / 1)) :=
    hnum.div hden one_ne_zero
  rw [zero_div] at hdiv
  exact hdiv

/-- Asymptotic vanishing of the mean outer-set slack
`boxMeanSlack vstar L (n k) (boxEps L (n k)) → 0` as `n k → ∞`. -/
theorem tendsto_boxMeanSlack_zero (vstar L : ℝ) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    Tendsto (fun k : ℕ ↦ boxMeanSlack vstar L (n k) (boxEps L (n k))) atTop (nhds 0) := by
  have hn_real : Tendsto (fun k : ℕ ↦ (n k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hbase : Tendsto (fun k : ℕ ↦ 2 * vstar * L / (n k : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hn_real
  have heps := tendsto_boxEps_zero (L := L) hn
  have hratio :
      Tendsto (fun k : ℕ ↦ (1 + boxEps L (n k)) / (1 - boxEps L (n k))) atTop (nhds 1) := by
    have hnum : Tendsto (fun k : ℕ ↦ 1 + boxEps L (n k)) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add heps
    have hden : Tendsto (fun k : ℕ ↦ 1 - boxEps L (n k)) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub heps
    have hdiv : Tendsto ((fun k : ℕ ↦ 1 + boxEps L (n k)) /
        (fun k : ℕ ↦ 1 - boxEps L (n k))) atTop (nhds (1 / 1)) :=
      hnum.div hden one_ne_zero
    rwa [div_one] at hdiv
  have hprod : Tendsto
      (fun k : ℕ ↦ 2 * vstar * L / (n k : ℝ) * ((1 + boxEps L (n k)) / (1 - boxEps L (n k))))
      atTop (nhds 0) := by
    simpa using hbase.mul hratio
  have hsqrt : Tendsto
      (fun k : ℕ ↦ Real.sqrt (2 * vstar * L / (n k : ℝ) *
        ((1 + boxEps L (n k)) / (1 - boxEps L (n k)))))
      atTop (nhds 0) := by
    have h0 : Tendsto ((fun x : ℝ ↦ Real.sqrt x) ∘
        (fun k : ℕ ↦ 2 * vstar * L / (n k : ℝ) * ((1 + boxEps L (n k)) / (1 - boxEps L (n k)))))
        atTop (nhds (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hprod
    rwa [Real.sqrt_zero] at h0
  have h2 : Tendsto
      (fun k : ℕ ↦ (2 : ℝ) * Real.sqrt (2 * vstar * L / (n k : ℝ) *
        ((1 + boxEps L (n k)) / (1 - boxEps L (n k)))))
      atTop (nhds (2 * 0)) :=
    tendsto_const_nhds.mul hsqrt
  rw [mul_zero] at h2
  exact h2

/-- **Compactness asymptotic certification for the box outer set (Section 6, lines 471–476)**:
when `Θ` is compact, `Δ_S(x★; θ★) > 0`, `L ≥ 0`, `v_q★ ≥ 0`, and every sampled-query count
`n k q → ∞`, all contrast infima over `boxOuterSet φQ S Θ θstar (n k) L` are eventually strictly
positive without requiring a local linear modulus. -/
theorem boxOuterSet_eventually_positive_contrast {M K : ℕ} {Q : Type*}
    {c : ℝ} {φX : Fin K → EuclideanSpace ℝ (Fin M)}
    (φQ : Q → EuclideanSpace ℝ (Fin M)) (S : Finset Q)
    {Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)}
    (hΘ : IsCompact Θ)
    {θstar : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ} (hθstar : θstar ∈ Θ)
    (hv : ∀ q : S, 0 ≤ queryVar φQ θstar.2 q.1)
    {xstar : Fin K}
    (hmargin : 0 < decisionMargin c φX φQ S Θ θstar xstar)
    {L : ℝ} (hL : 0 ≤ L)
    {n : ℕ → S → ℕ} (hn : ∀ q : S, Tendsto (fun k ↦ n k q) atTop atTop) :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k → ∀ z : Fin K, z ≠ xstar →
      0 < sInf ((fun θ ↦ droRisk c θ.1 θ.2 (φX z) - droRisk c θ.1 θ.2 (φX xstar)) ''
        boxOuterSet φQ S Θ θstar (n k) L) := by
  have hev_n : ∀ q : S, ∀ᶠ k in atTop, 1 ≤ n k q := fun q ↦
    (tendsto_atTop.mp (hn q)) 1
  have hev_eps : ∀ q : S, ∀ᶠ k in atTop, boxEps L (n k q) < 1 := fun q ↦
    ((tendsto_order.mp (tendsto_boxEps_zero (L := L) (hn q))).2 1 zero_lt_one)
  have hev_attach : ∀ᶠ k in atTop,
      ∀ q ∈ S.attach, 1 ≤ n k q ∧ boxEps L (n k q) < 1 :=
    (eventually_all_finset S.attach).mpr (fun q _ ↦ (hev_n q).and (hev_eps q))
  have hev_all : ∀ᶠ k in atTop,
      (∀ q : S, 1 ≤ n k q) ∧ (∀ q : S, boxEps L (n k q) < 1) :=
    hev_attach.mono fun k hk ↦
      ⟨fun q ↦ (hk q (Finset.mem_attach _ q)).1, fun q ↦ (hk q (Finset.mem_attach _ q)).2⟩
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp hev_all
  let r : ℕ → ℝ := fun k ↦
    ∑ q : S, (boxMeanSlack (queryVar φQ θstar.2 q.1) L (n k q) (boxEps L (n k q)) +
      boxVarSlack (queryVar φQ θstar.2 q.1) (boxEps L (n k q)))
  have hr_tendsto : Tendsto r atTop (nhds 0) := by
    have hsum := tendsto_sum_univ fun q : S ↦
      (tendsto_boxMeanSlack_zero (queryVar φQ θstar.2 q.1) L (hn q)).add
        (tendsto_boxVarSlack_zero (queryVar φQ θstar.2 q.1) L (hn q))
    simpa [r] using hsum
  let r' : ℕ → ℝ := fun k ↦ r (k + K₁)
  have hr'_nonneg : ∀ k : ℕ, 0 ≤ r' k := by
    intro k
    obtain ⟨hn_k, heps_k⟩ := hK₁ (k + K₁) (Nat.le_add_left K₁ k)
    refine Finset.sum_nonneg fun q _ ↦ add_nonneg
      (boxMeanSlack_nonneg _ _ _ _)
      (boxVarSlack_nonneg (hv q) (boxEps_nonneg hL (hn_k q)) (heps_k q))
  have hr'_tendsto : Tendsto r' atTop (nhds 0) :=
    hr_tendsto.comp (tendsto_add_atTop_nat K₁)
  obtain ⟨K₂, hK₂⟩ := compact_fiber_enlargement_eventually_positive
    φQ S hΘ hθstar hmargin hr'_nonneg hr'_tendsto
  refine ⟨K₁ + K₂, fun k hk z hz ↦ ?_⟩
  obtain ⟨hn_k, heps_k⟩ := hK₁ k (Nat.le_trans (Nat.le_add_right K₁ K₂) hk)
  have hmem_star : θstar ∈ boxOuterSet φQ S Θ θstar (n k) L :=
    self_mem_boxOuterSet φQ S hθstar hL hn_k heps_k hv
  have hsub_enl : boxOuterSet φQ S Θ θstar (n k) L ⊆
      momentEnlargement φQ S Θ θstar (r' (k - K₁)) := by
    intro θ hθ
    rw [mem_boxOuterSet_iff] at hθ
    rw [mem_momentEnlargement_iff]
    have hidx : k - K₁ + K₁ = k := Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_right K₁ K₂) hk)
    refine ⟨hθ.1, fun q ↦ ?_⟩
    have hterm_nonneg : ∀ q' ∈ (Finset.univ : Finset S),
        0 ≤ boxMeanSlack (queryVar φQ θstar.2 q'.1) L (n k q') (boxEps L (n k q')) +
          boxVarSlack (queryVar φQ θstar.2 q'.1) (boxEps L (n k q')) := fun q' _ ↦
      add_nonneg (boxMeanSlack_nonneg _ _ _ _)
        (boxVarSlack_nonneg (hv q') (boxEps_nonneg hL (hn_k q')) (heps_k q'))
    have hsingle :
        boxMeanSlack (queryVar φQ θstar.2 q.1) L (n k q) (boxEps L (n k q)) +
          boxVarSlack (queryVar φQ θstar.2 q.1) (boxEps L (n k q)) ≤ r k :=
      Finset.single_le_sum hterm_nonneg (Finset.mem_univ q)
    have hm_nonneg := boxMeanSlack_nonneg (queryVar φQ θstar.2 q.1) L (n k q) (boxEps L (n k q))
    have hv_nonneg := boxVarSlack_nonneg (hv q) (boxEps_nonneg hL (hn_k q)) (heps_k q)
    dsimp only [r']
    rw [hidx]
    exact ⟨(hθ.2 q).1.trans (by linarith), (hθ.2 q).2.trans (by linarith)⟩
  let f := fun θ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ ↦
    droRisk c θ.1 θ.2 (φX z) - droRisk c θ.1 θ.2 (φX xstar)
  have hpos_enl : 0 < sInf (f '' momentEnlargement φQ S Θ θstar (r' (k - K₁))) :=
    hK₂ (k - K₁) (by omega) z hz
  have hbdd_enl : BddBelow (f '' momentEnlargement φQ S Θ θstar (r' (k - K₁))) := by
    by_contra hnb
    rw [Real.sInf_of_not_bddBelow hnb] at hpos_enl
    exact lt_irrefl 0 hpos_enl
  exact hpos_enl.trans_le
    (csInf_le_csInf hbdd_enl ⟨f θstar, θstar, hmem_star, rfl⟩ (Set.image_mono hsub_enl))

end CompactnessAsymptotics

/-! ### 4. Concrete Non-Vacuity Witness -/

section ConcreteNonVacuityWitness

/-- Concrete `EuclideanSpace ℝ (Fin 2)` witness verifying joint consistency of `boxMeanSlack`,
`boxVarSlack`, `boxOuterSet`, `boxConfidenceSet_subset_boxOuterSet`, `certifiesByCheckpoint`,
and `theorem_three_outer_stopping_pointwise` on a non-degenerate two-decision Gaussian model. -/
theorem fixedCheckpointStopping_fin_two_witness :
    let μ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    let S₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let φ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
    let S : Finset (Fin 2) := Finset.univ
    let L : ℝ := boxLogTerm S 1 1
    let ybar : S → ℝ := fun q ↦ queryMean φ μ q.1
    let sSq : S → ℝ := fun q ↦ queryVar φ S₀ q.1
    let n : S → ℕ := fun _ ↦ 100000
    let lb : Fin 2 → Fin 2 → ℝ := fun x z ↦ if x = 0 ∧ z = 1 then 0.55 else -2
    (μ, S₀) ∈ boxConfidenceSet φ S Set.univ ybar sSq n L ∧
      boxConfidenceSet φ S Set.univ ybar sSq n L ⊆
        boxOuterSet φ S Set.univ (μ, S₀) n L ∧
      certifiesByCheckpoint
        (fun _ : Fin 1 ↦ boxConfidenceSet φ S Set.univ ybar sSq n L)
        (fun _ : Fin 1 ↦ ∀ q : S, boxEps L (n q) < 1)
        (fun _ : Fin 1 ↦ lb) (0 : Fin 1) (0 : Fin 2) := by
  intro μ S₀ φ S L ybar sSq n lb
  have hScard : (S.card : ℝ) = 2 := by
    simp [S]
  have hL_nonneg : 0 ≤ L := by
    apply boxLogTerm_nonneg S 1 zero_lt_one
    rw [hScard]
    norm_num
  have hL_lt : L < 4 := by
    dsimp [L]
    rw [boxLogTerm_def, hScard]
    have h8 : (4 * (2 : ℝ) * (1 : ℝ) / 1) < Real.exp 4 := by
      have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc 4 * (2 : ℝ) * (1 : ℝ) / 1 = 8 := by norm_num
        _ < (2 : ℝ) ^ 4 := by norm_num
        _ ≤ (Real.exp 1) ^ 4 := by gcongr
        _ = Real.exp 4 := by
            rw [← Real.exp_nat_mul]
            norm_num
    rw [Nat.cast_one]
    exact (Real.log_lt_log (by norm_num) h8).trans_eq (Real.log_exp 4)
  have heps_nonneg : ∀ q : S, 0 ≤ boxEps L (n q) :=
    fun q ↦ boxEps_nonneg hL_nonneg (by dsimp [n]; omega)
  have heps_small : ∀ q : S, boxEps L (n q) < 0.026 := by
    intro q
    rw [boxEps_def]
    have hn_eq : ((n q : ℝ) - 1) = 99999 := by
      dsimp [n]
      norm_num
    rw [hn_eq]
    have hdiv_lt : L / 99999 < 1 / 10000 := by linarith
    have hsqrt_lt : Real.sqrt (L / 99999) < 0.01 := by
      rw [show (0.01 : ℝ) = Real.sqrt (1 / 10000) by
        rw [show (1 / 10000 : ℝ) = (0.01 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by positivity) hdiv_lt
    linarith
  have helig : ∀ q : S, boxEps L (n q) < 1 := fun q ↦ (heps_small q).trans (by norm_num)
  have hv_pos : ∀ q : S, 0 < queryVar φ S₀ q.1 := by
    rintro ⟨q, _⟩
    fin_cases q <;> simp [queryVar_apply, φ, S₀]
  have hsub := boxConfidenceSet_subset_boxOuterSet φ S (Set.mem_univ (μ, S₀)) hL_nonneg
    (fun _ ↦ by dsimp [n]; omega) helig (fun q ↦ (hv_pos q).le)
    (fun q ↦ by
      dsimp only [ybar]
      rw [sub_self, abs_zero]
      exact Real.sqrt_nonneg _)
    (fun q ↦ by
      have hε : 0 ≤ boxEps L (n q) := heps_nonneg q
      have hvq : 0 ≤ queryVar φ S₀ q.1 := (hv_pos q).le
      dsimp [sSq]
      constructor <;> nlinarith)
  refine ⟨hsub.1, hsub.2, ?_⟩
  have hvar_slack : ∀ q : S, boxVarSlack (queryVar φ S₀ q.1) (boxEps L (n q)) < 0.06 := by
    intro q
    have hv1 : queryVar φ S₀ q.1 = 1 := by
      rcases q with ⟨q, _⟩
      fin_cases q <;> simp [queryVar_apply, φ, S₀]
    rw [boxVarSlack_def, hv1, div_lt_iff₀ (by linarith [heps_small q])]
    linarith [heps_small q]
  have hmean_slack : ∀ q : S,
      boxMeanSlack (queryVar φ S₀ q.1) L (n q) (boxEps L (n q)) < 0.06 := by
    intro q
    have hv1 : queryVar φ S₀ q.1 = 1 := by
      rcases q with ⟨q, _⟩
      fin_cases q <;> simp [queryVar_apply, φ, S₀]
    have hn_eq : (n q : ℝ) = 100000 := by simp [n]
    rw [boxMeanSlack_def, hv1, hn_eq]
    have hε0 := heps_nonneg q
    have hε1 := heps_small q
    have hnum_le : 2 * 1 * L / 100000 * ((1 + boxEps L (n q)) / (1 - boxEps L (n q))) <
        (0.03 : ℝ) ^ 2 := by
      have hfrac : (1 + boxEps L (n q)) / (1 - boxEps L (n q)) < 1.026 / 0.974 := by
        exact div_lt_div₀ (by linarith) (by linarith) (by linarith) (by linarith)
      have h1 : 2 * 1 * L / 100000 < 2 * 4 / 100000 := by linarith
      have h2 : 2 * 1 * L / 100000 * ((1 + boxEps L (n q)) / (1 - boxEps L (n q))) <
          (2 * 4 / 100000) * (1.026 / 0.974) :=
        mul_lt_mul' h1.le hfrac (div_nonneg (by linarith) (by linarith)) (by norm_num)
      linarith
    have hsqrt :
        Real.sqrt (2 * 1 * L / 100000 * ((1 + boxEps L (n q)) / (1 - boxEps L (n q)))) < 0.03 := by
      rw [show (0.03 : ℝ) = Real.sqrt ((0.03 : ℝ) ^ 2) by
        exact (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_lt_sqrt
        (mul_nonneg (by positivity) (div_nonneg (by linarith) (by linarith))) hnum_le
    linarith
  have hrisk_eval : ∀ θ : EuclideanSpace ℝ (Fin 2) × Matrix (Fin 2) (Fin 2) ℝ,
      droRisk 1 θ.1 θ.2 (φ 0) = θ.1 0 + Real.sqrt (θ.2 0 0) ∧
      droRisk 1 θ.1 θ.2 (φ 1) = θ.1 1 + Real.sqrt (θ.2 1 1) := by
    intro θ
    constructor
    · rw [droRisk_def, ← queryMean_def, ← queryVar_def]
      have hm : queryMean φ θ.1 0 = θ.1 0 := by
        simp only [queryMean_apply, φ]
        rw [EuclideanSpace.inner_single_left]
        simp
      have hv : queryVar φ θ.2 0 = θ.2 0 0 := by simp [queryVar_apply, φ]
      rw [hm, hv, one_mul]
    · rw [droRisk_def, ← queryMean_def, ← queryVar_def]
      have hm : queryMean φ θ.1 1 = θ.1 1 := by
        simp only [queryMean_apply, φ]
        rw [EuclideanSpace.inner_single_left]
        simp
      have hv : queryVar φ θ.2 1 = θ.2 1 1 := by simp [queryVar_apply, φ]
      rw [hm, hv, one_mul]
  have hbox_bounds : ∀ θ ∈ boxOuterSet φ S Set.univ (μ, S₀) n L,
      0.80 ≤ droRisk 1 θ.1 θ.2 (φ 1) - droRisk 1 θ.1 θ.2 (φ 0) ∧
      -1.20 ≤ droRisk 1 θ.1 θ.2 (φ 0) - droRisk 1 θ.1 θ.2 (φ 1) := by
    intro θ hθ
    rw [mem_boxOuterSet_iff] at hθ
    have hq0 := hθ.2 ⟨0, Finset.mem_univ 0⟩
    have hq1 := hθ.2 ⟨1, Finset.mem_univ 1⟩
    have hm0 : |θ.1 0 - 0| < 0.06 := by
      have hm_eq : queryMean φ θ.1 0 - queryMean φ μ 0 = θ.1 0 - 0 := by
        simp only [queryMean_apply, φ, μ]
        rw [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
        simp
      exact hm_eq ▸ hq0.1.trans_lt (hmean_slack ⟨0, Finset.mem_univ 0⟩)
    have hm1 : |θ.1 1 - 1| < 0.06 := by
      have hm_eq : queryMean φ θ.1 1 - queryMean φ μ 1 = θ.1 1 - 1 := by
        simp only [queryMean_apply, φ, μ]
        rw [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
        simp
      exact hm_eq ▸ hq1.1.trans_lt (hmean_slack ⟨1, Finset.mem_univ 1⟩)
    have hv0 : |θ.2 0 0 - 1| < 0.06 := by
      have hv_eq : queryVar φ θ.2 0 - queryVar φ S₀ 0 = θ.2 0 0 - 1 := by
        simp [queryVar_apply, φ, S₀]
      exact hv_eq ▸ hq0.2.trans_lt (hvar_slack ⟨0, Finset.mem_univ 0⟩)
    have hv1 : |θ.2 1 1 - 1| < 0.06 := by
      have hv_eq : queryVar φ θ.2 1 - queryVar φ S₀ 1 = θ.2 1 1 - 1 := by
        simp [queryVar_apply, φ, S₀]
      exact hv_eq ▸ hq1.2.trans_lt (hvar_slack ⟨1, Finset.mem_univ 1⟩)
    obtain ⟨hm0_lo, hm0_hi⟩ := abs_lt.mp hm0
    obtain ⟨hm1_lo, hm1_hi⟩ := abs_lt.mp hm1
    obtain ⟨hv0_lo, hv0_hi⟩ := abs_lt.mp hv0
    obtain ⟨hv1_lo, hv1_hi⟩ := abs_lt.mp hv1
    have hs0_lo : (0.96 : ℝ) < Real.sqrt (θ.2 0 0) :=
      Real.lt_sqrt_of_sq_lt (by linarith)
    have hs0_hi : Real.sqrt (θ.2 0 0) < 1.04 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
    have hs1_lo : (0.96 : ℝ) < Real.sqrt (θ.2 1 1) :=
      Real.lt_sqrt_of_sq_lt (by linarith)
    have hs1_hi : Real.sqrt (θ.2 1 1) < 1.04 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
    obtain ⟨hr0, hr1⟩ := hrisk_eval θ
    constructor <;> linarith
  have h0 : droRisk 1 μ S₀ (φ 0) = 1 := by
    rw [(hrisk_eval (μ, S₀)).1]
    simp [μ, S₀]
  have h1 : droRisk 1 μ S₀ (φ 1) = 2 := by
    rw [(hrisk_eval (μ, S₀)).2]
    simp [μ, S₀]
    norm_num
  refine theorem_three_outer_stopping_pointwise
    (c := 1) (φX := φ)
    (H := fun _ : Fin 1 ↦ boxConfidenceSet φ S Set.univ ybar sSq n L)
    (E := fun _ : Fin 1 ↦ boxOuterSet φ S Set.univ (μ, S₀) n L)
    (eligible := fun _ : Fin 1 ↦ ∀ q : S, boxEps L (n q) < 1)
    (η := 0.5)
    (fun _ _ ↦ ⟨hsub.1, hsub.2⟩)
    helig (by norm_num) (fun z hz ↦ ?_) (fun _ _ _ _ x z hne ↦ ?_) (fun _ z hz ↦ ?_)
  · fin_cases z
    · exact absurd rfl hz
    · have hle : (0.80 : ℝ) ≤
          sInf ((fun θ ↦ droRisk 1 θ.1 θ.2 (φ 1) - droRisk 1 θ.1 θ.2 (φ 0)) ''
            boxOuterSet φ S Set.univ (μ, S₀) n L) := by
        refine le_csInf ⟨_, (μ, S₀), hsub.2 hsub.1, rfl⟩ ?_
        rintro _ ⟨θ, hθ, rfl⟩
        exact (hbox_bounds θ hθ).1
      dsimp only [Fin.mk_one]
      linarith
  · fin_cases x <;> fin_cases z
    · exact absurd rfl hne
    · have hle : (0.80 : ℝ) ≤
          sInf ((fun θ ↦ droRisk 1 θ.1 θ.2 (φ 1) - droRisk 1 θ.1 θ.2 (φ 0)) ''
            boxConfidenceSet φ S Set.univ ybar sSq n L) := by
        refine le_csInf ⟨_, (μ, S₀), hsub.1, rfl⟩ ?_
        rintro _ ⟨θ, hθ, rfl⟩
        exact (hbox_bounds θ (hsub.2 hθ)).1
      change lb 0 1 ≤ _
      simp only [lb, and_self, ↓reduceIte]
      dsimp only [Fin.mk_one, Fin.zero_eta] at hle ⊢
      linarith
    · have hle : (-1.20 : ℝ) ≤
          sInf ((fun θ ↦ droRisk 1 θ.1 θ.2 (φ 0) - droRisk 1 θ.1 θ.2 (φ 1)) ''
            boxConfidenceSet φ S Set.univ ybar sSq n L) := by
        refine le_csInf ⟨_, (μ, S₀), hsub.1, rfl⟩ ?_
        rintro _ ⟨θ, hθ, rfl⟩
        exact (hbox_bounds θ (hsub.2 hθ)).2
      change lb 1 0 ≤ _
      simp only [lb, one_ne_zero, false_and, ↓reduceIte]
      dsimp only [Fin.mk_one, Fin.zero_eta] at hle ⊢
      linarith
    · exact absurd rfl hne
  · fin_cases z
    · exact absurd rfl hz
    · have hbdd : BddBelow ((fun θ ↦ droRisk 1 θ.1 θ.2 (φ 1) - droRisk 1 θ.1 θ.2 (φ 0)) ''
          boxConfidenceSet φ S Set.univ ybar sSq n L) :=
        ⟨0.80, by rintro _ ⟨θ, hθ, rfl⟩; exact (hbox_bounds θ (hsub.2 hθ)).1⟩
      have hle : sInf ((fun θ ↦ droRisk 1 θ.1 θ.2 (φ 1) - droRisk 1 θ.1 θ.2 (φ 0)) ''
            boxConfidenceSet φ S Set.univ ybar sSq n L) ≤
          droRisk 1 μ S₀ (φ 1) - droRisk 1 μ S₀ (φ 0) :=
        csInf_le hbdd ⟨(μ, S₀), hsub.1, rfl⟩
      dsimp only [Fin.mk_one] at hle ⊢
      rw [h0, h1] at hle
      change _ ≤ lb 0 1
      simp only [lb, and_self, ↓reduceIte]
      linarith

end ConcreteNonVacuityWitness

end Papers.arxiv_2610_34493

end
