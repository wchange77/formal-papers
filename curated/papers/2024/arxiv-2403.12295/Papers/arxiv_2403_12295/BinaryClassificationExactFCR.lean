module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulysse Gazin, Ruth Heller, Ariane Marandon,
   Etienne Roquain, "Selecting informative conformal prediction sets with false coverage rate
   control", arXiv:2403.12295 (v2), https://arxiv.org/abs/2403.12295, DOI:
   https://doi.org/10.1093/jrsssb/qkae120. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_12295.BinaryClassificationZhao

import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2403_12295.AdaptiveInfoSP

/-!
# Exact Truncated FCR, Sharp Upper Bound, and Repaired Equality for Binary Classification

Formalizes the core exact FCR analysis of Section 5.3 (`\label{subsec:min-iid}`,
`Proposition \label{prop:InfoSPClassif}`) and Section F.4 (`\label{proof:prop:InfoSPClassif}`)
of Gazin, Heller, Marandon, and Roquain,
*Selecting informative conformal prediction sets with false coverage rate control*
(`arXiv:2403.12295v2`, `GHRM24_Rev.tex`), building on
`Papers.«arxiv-2403.12295».BinaryClassificationZhao`:

1. Proves the exact truncated FCR identity `infoSP_binaryClassif_fcr_eq_truncated` (under
   exchangeability and a.s. distinct binary scores) and its i.i.d. version
   `infoSP_binaryClassif_fcr_eq_truncated_iid`.
2. Proves the unconditional upper bound `infoSP_binaryClassif_fcr_le`:
   `selectiveFCR ≤ α * (1 - (1 - p₀) ^ (n + 1))` for all `n : ℕ`, `0 < m`, `0 ≤ α < 1`.
3. Proves the sharp repaired exact equalities `infoSP_binaryClassif_fcr_eq_of_ae_le`,
   `infoSP_binaryClassif_fcr_eq_of_mul_le_one` (`(n + 1) * α ≤ 1`), and
   `infoSP_binaryClassif_fcr_eq_of_prob_eq_one` (`p₀ = 1`).
4. Provides `hasLaw_nonMinCalCount_binomial` for the binomial law of the non-minimal
   calibration count.

See `Papers/arxiv-2403.12295/BinaryClassificationCounterexample.lean` for the compiling
counterexample `prop_InfoSPClassif_counterexample` (`n = 3, m = 1, α = 1/2`,
`selectiveFCR = 13 / 32 ≠ 15 / 32`) and positive exact-equality witness
`binary_classif_exact_fcr_nonvacuous` (`n = 1, m = 1, α = 1/2`, `selectiveFCR = 3 / 8`).

## Main declarations

- `infoSP_binaryClassif_fcr_eq_truncated`,
  `infoSP_binaryClassif_fcr_eq_truncated_iid`,
  `hasLaw_nonMinCalCount_binomial`,
  `infoSP_binaryClassif_fcr_le`,
  `infoSP_binaryClassif_fcr_eq_of_ae_le`,
  `infoSP_binaryClassif_fcr_eq_of_mul_le_one`,
  `infoSP_binaryClassif_fcr_eq_of_prob_eq_one`.

## Source correspondence

From `GHRM24_Rev.tex`:
- `\label{proof:prop:InfoSPClassif}`: `infoSP_binaryClassif_fcr_eq_truncated`,
  `infoSP_binaryClassif_fcr_eq_truncated_iid`, `hasLaw_nonMinCalCount_binomial`,
  `infoSP_binaryClassif_fcr_le`, `infoSP_binaryClassif_fcr_eq_of_ae_le`,
  `infoSP_binaryClassif_fcr_eq_of_mul_le_one`, `infoSP_binaryClassif_fcr_eq_of_prob_eq_one`.

## Formalization notes

Line 1480 of Appendix F.4 omits truncation at `1` in
`ℙ(p_{Zhao, i}^{(Y_{n+i})} ≤ t | W_i, ξ, R_{n+i} > 1) = min(⌊(n+1)t⌋₊, n'+1) / (n'+1)`.
The repaired equality holds iff `k * K_i ≤ n' + 1` a.s. on `{R_{n+i} > 1}` (e.g.
`(n + 1) * α ≤ 1` or `p₀ = 1`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Finset ENNReal

namespace Papers.arxiv_2403_12295

open Statistics

/-! ### 1. Conditioning on active non-minimality patterns and exact truncated FCR -/

section TruncatedFCR

private theorem calIdx_eq {n m : ℕ} (j : Fin n) : calIdx (m := m) j = Fin.castAdd m j := rfl

private theorem testIdx_eq {n m : ℕ} (i : Fin m) : testIdx (n := n) i = Fin.natAdd n i := rfl

private theorem fullCalibP_eq {n m : ℕ} {𝒳 𝒴 : Type*}
    (S : (Fin (n + m) → 𝒳) → 𝒴 → 𝒳 → ℝ) (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → 𝒴)
    (i : Fin m) (y : 𝒴) :
    fullCalibP S X Y i y = fullCalibratedPValue (S X) (fun j : Fin n ↦ X (calIdx j))
      (fun j : Fin n ↦ Y (calIdx j)) (X (testIdx i)) y := rfl

private theorem postProcessClassifFull_sel {ι 𝒳 𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴]
    (S : 𝒴 → 𝒳 → ℝ) (Xtest : ι → 𝒳) (R : SelectivePredSet ι 𝒴) :
    (postProcessClassifFull S Xtest R).sel = R.sel := rfl

private noncomputable def nonMinPattern {n m : ℕ} {𝒳 : Type*} (S : Fin 2 → 𝒳 → ℝ)
    (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → Fin 2) (k : Fin (n + m)) : Bool := by
  classical
  exact decide (IsNonMinScore S (X k) (Y k))

private theorem nonMinPattern_eq_true_iff {n m : ℕ} {𝒳 : Type*} (S : Fin 2 → 𝒳 → ℝ)
    (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → Fin 2) (k : Fin (n + m)) :
    nonMinPattern S X Y k = true ↔ IsNonMinScore S (X k) (Y k) := by
  classical
  simp [nonMinPattern]

private theorem measurable_nonMinPattern {n m : ℕ} {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] {S : Fin 2 → 𝒳 → ℝ} (hS_meas : ∀ k : Fin 2, Measurable (S k))
    {X : Ω → Fin (n + m) → 𝒳} {Y : Ω → Fin (n + m) → Fin 2}
    (hX_meas : Measurable X) (hY_meas : Measurable Y) :
    Measurable fun ω ↦ nonMinPattern S (X ω) (Y ω) := by
  classical
  refine Measurable.of_eval fun k ↦ ?_
  have h_eq : (fun ω ↦ nonMinPattern S (X ω) (Y ω) k) =
      fun ω ↦ if IsNonMinScore S (X ω k) (Y ω k) then true else false := by
    ext ω
    by_cases h : IsNonMinScore S (X ω k) (Y ω k)
    · rw [(nonMinPattern_eq_true_iff S (X ω) (Y ω) k).mpr h,
        ite_eq_left_iff.mpr fun hc ↦ absurd h hc]
    · have hf : nonMinPattern S (X ω) (Y ω) k = false :=
        Bool.eq_false_iff.mpr (mt (nonMinPattern_eq_true_iff S (X ω) (Y ω) k).mp h)
      rw [hf, ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
  rw [h_eq]
  exact Measurable.ite (measurable_isNonMinScore_fin2 hS_meas
    ((measurable_pi_apply k).comp hX_meas) ((measurable_pi_apply k).comp hY_meas))
    measurable_const measurable_const

private noncomputable def activeCalTestEmb {n m n' : ℕ} (i : Fin m) (f : Fin n' ↪ Fin n) :
    Fin (n' + 1) ↪ Fin (n + m) where
  toFun := Fin.lastCases (testIdx i) (fun l ↦ calIdx (f l))
  inj' := fun a b hab ↦ by
    induction a using Fin.lastCases with
    | last => induction b using Fin.lastCases with
      | last => rfl
      | cast l =>
        have h := congrArg Fin.val hab
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc, testIdx_eq, calIdx_eq,
          Fin.val_natAdd, Fin.val_castAdd] at h
        omega
    | cast l₁ => induction b using Fin.lastCases with
      | last =>
        have h := congrArg Fin.val hab
        simp only [Fin.lastCases_castSucc, Fin.lastCases_last, calIdx_eq, testIdx_eq,
          Fin.val_castAdd, Fin.val_natAdd] at h
        omega
      | cast l₂ =>
        have h := congrArg Fin.val hab
        simp only [Fin.lastCases_castSucc, calIdx_eq, Fin.val_castAdd] at h
        exact congrArg Fin.castSucc (f.injective (Fin.ext h))

private theorem activeCalTestEmb_last {n m n' : ℕ} (i : Fin m) (f : Fin n' ↪ Fin n) :
    activeCalTestEmb i f (Fin.last n') = testIdx i :=
  Fin.lastCases_last (motive := fun _ ↦ Fin (n + m)) (last := testIdx i)
    (cast := fun l ↦ calIdx (f l))

private theorem activeCalTestEmb_castSucc {n m n' : ℕ} (i : Fin m) (f : Fin n' ↪ Fin n)
    (l : Fin n') :
    activeCalTestEmb i f (Fin.castSucc l) = calIdx (f l) :=
  Fin.lastCases_castSucc (motive := fun _ ↦ Fin (n + m)) (last := testIdx i)
    (cast := fun l ↦ calIdx (f l)) l

private theorem testIdx_notMem_range_activeCalTestEmb {n m n' : ℕ} {i j : Fin m}
    (f : Fin n' ↪ Fin n) (hj : j ≠ i) :
    testIdx j ∉ Set.range (activeCalTestEmb i f) := by
  rintro ⟨k, hk⟩
  induction k using Fin.lastCases with
  | last =>
    rw [activeCalTestEmb_last] at hk
    have h := congrArg Fin.val hk
    simp only [testIdx_eq, Fin.val_natAdd] at h
    exact hj (Fin.ext (by omega))
  | cast l =>
    rw [activeCalTestEmb_castSucc] at hk
    have h := congrArg Fin.val hk
    simp only [calIdx_eq, testIdx_eq, Fin.val_castAdd, Fin.val_natAdd] at h
    omega

private def activeCalFinset {n m : ℕ} (b : Fin (n + m) → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ b (calIdx j) = true

private noncomputable def activeCalEmb {n m : ℕ} (b : Fin (n + m) → Bool) :
    Fin #(activeCalFinset b) ↪ Fin n :=
  ⟨fun l ↦ ((activeCalFinset b).equivFin.symm l).1,
    fun _ _ h ↦ (activeCalFinset b).equivFin.symm.injective (Subtype.ext h)⟩

private noncomputable def condMajorizedP {n' m : ℕ} (i : Fin m)
    (v : Fin (n' + 1) → ℝ) (z : {j : Fin m // j ≠ i} → ℝ) (n : ℕ) (j : Fin m) : ℝ := by
  classical
  exact if hji : j = i then 0
  else (#(Finset.univ.filter fun k : Fin (n' + 1) ↦ z ⟨j, hji⟩ ≤ v k) : ℝ) / ((n + 1 : ℕ) : ℝ)

private theorem condMajorizedP_self {n' m : ℕ} (i : Fin m)
    (v : Fin (n' + 1) → ℝ) (z : {j : Fin m // j ≠ i} → ℝ) (n : ℕ) :
    condMajorizedP i v z n i = 0 := by
  rw [condMajorizedP]
  simp

private theorem condMajorizedP_of_ne {n' m : ℕ} {i j : Fin m} (hji : j ≠ i)
    (v : Fin (n' + 1) → ℝ) (z : {l : Fin m // l ≠ i} → ℝ) (n : ℕ) :
    condMajorizedP i v z n j =
      (#(@Finset.filter (Fin (n' + 1)) (fun k ↦ z ⟨j, hji⟩ ≤ v k)
        (Classical.decPred _) Finset.univ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
  classical
  rw [condMajorizedP]
  simp only [hji, ↓reduceDIte]

private theorem measurable_condMajorizedP {n' m : ℕ} (i : Fin m) (n : ℕ) (j : Fin m) :
    Measurable fun p : (Fin (n' + 1) → ℝ) × ({l : Fin m // l ≠ i} → ℝ) ↦
      condMajorizedP i p.1 p.2 n j := by
  classical
  by_cases hji : j = i
  · subst hji
    simp_rw [condMajorizedP_self]
    exact measurable_const
  · have h_eq :
        (fun p : (Fin (n' + 1) → ℝ) × ({l : Fin m // l ≠ i} → ℝ) ↦
          condMajorizedP i p.1 p.2 n j) =
        fun p ↦ ((∑ k : Fin (n' + 1), if p.2 ⟨j, hji⟩ ≤ p.1 k then (1 : ℕ) else 0 : ℕ) : ℝ) /
          ((n + 1 : ℕ) : ℝ) := by
      ext p
      rw [condMajorizedP_of_ne hji, Finset.card_filter]
    rw [h_eq]
    have hsum : Measurable fun p : (Fin (n' + 1) → ℝ) × ({l : Fin m // l ≠ i} → ℝ) ↦
        ∑ k : Fin (n' + 1), if p.2 ⟨j, hji⟩ ≤ p.1 k then (1 : ℕ) else 0 :=
      Finset.measurable_fun_sum _ fun k _ ↦ Measurable.ite
        (measurableSet_le ((measurable_pi_apply (⟨j, hji⟩ : {l : Fin m // l ≠ i})).comp
          measurable_snd) ((measurable_pi_apply k).comp measurable_fst))
        measurable_const measurable_const
    exact ((Measurable.of_discrete (f := fun r : ℕ ↦ (r : ℝ))).comp hsum).div_const _

private theorem cond_active_perm_invariance {n m : ℕ} {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] {μ : Measure Ω} {S : Fin 2 → 𝒳 → ℝ}
    (hS_meas : ∀ k : Fin 2, Measurable (S k))
    {X : Ω → Fin (n + m) → 𝒳} {Y : Ω → Fin (n + m) → Fin 2}
    (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (h_exch : IsExchangeable (fun ω k ↦ (X ω k, Y ω k)) μ)
    (b : Fin (n + m) → Bool) (i : Fin m) (hbi : b (testIdx i) = true) :
    let e : Fin (#(activeCalFinset b) + 1) ↪ Fin (n + m) :=
      activeCalTestEmb i (activeCalEmb b)
    let V : Ω → Fin (#(activeCalFinset b) + 1) → ℝ := fun ω k ↦ S (Y ω (e k)) (X ω (e k))
    let Z_aux : Ω → ({j : Fin m // j ≠ i} → ℝ) :=
      fun ω j ↦ max (S 0 (X ω (testIdx j.1))) (S 1 (X ω (testIdx j.1)))
    ∀ σ : Equiv.Perm (Fin (#(activeCalFinset b) + 1)),
      Measure.map (fun ω ↦ (fun k ↦ V ω (σ k), Z_aux ω))
          (μ[|{ω | nonMinPattern S (X ω) (Y ω) = b}]) =
        Measure.map (fun ω ↦ (V ω, Z_aux ω))
          (μ[|{ω | nonMinPattern S (X ω) (Y ω) = b}]) := by
  classical
  intro e V Z_aux σ
  have hb_e : ∀ k : Fin (#(activeCalFinset b) + 1), b (e k) = true := fun k ↦ by
    induction k using Fin.lastCases with
    | last =>
      change b (activeCalTestEmb i (activeCalEmb b) (Fin.last #(activeCalFinset b))) = true
      rw [activeCalTestEmb_last, hbi]
    | cast l =>
      change b (activeCalTestEmb i (activeCalEmb b) (Fin.castSucc l)) = true
      rw [activeCalTestEmb_castSucc]
      exact (Finset.mem_filter.mp ((activeCalFinset b).equivFin.symm l).2).2
  let σ' : Equiv.Perm (Fin (n + m)) := σ.viaEmbedding e
  have hσ'_b : ∀ k : Fin (n + m), b (σ' k) = b k := fun k ↦ by
    by_cases hk : k ∈ Set.range e
    · obtain ⟨r, rfl⟩ := hk
      dsimp only [σ']
      rw [Equiv.Perm.viaEmbedding_apply, hb_e (σ r), hb_e r]
    · dsimp only [σ']
      rw [Equiv.Perm.viaEmbedding_apply_of_notMem (hx := hk)]
  let G : (Fin (n + m) → 𝒳 × Fin 2) →
      (Fin (#(activeCalFinset b) + 1) → ℝ) × ({j : Fin m // j ≠ i} → ℝ) := fun xy ↦
    (fun k ↦ S (xy (e k)).2 (xy (e k)).1,
      fun j ↦ max (S 0 (xy (testIdx j.1)).1) (S 1 (xy (testIdx j.1)).1))
  have hG_meas : Measurable G :=
    (Measurable.of_eval fun k ↦ measurable_score_eval hS_meas
      (measurable_fst.comp (measurable_pi_apply (e k)))
      (measurable_snd.comp (measurable_pi_apply (e k)))).prodMk
      (Measurable.of_eval fun j ↦
        ((hS_meas 0).comp (measurable_fst.comp (measurable_pi_apply (testIdx j.1)))).max
          ((hS_meas 1).comp (measurable_fst.comp (measurable_pi_apply (testIdx j.1)))))
  have hXY_meas : Measurable fun ω k ↦ (X ω k, Y ω k) := Measurable.of_eval fun k ↦
    ((measurable_pi_apply k).comp hX_meas).prodMk ((measurable_pi_apply k).comp hY_meas)
  let E : Set Ω := {ω | nonMinPattern S (X ω) (Y ω) = b}
  have hE_meas : MeasurableSet E :=
    (MeasurableSet.of_discrete (s := ({b} : Set (Fin (n + m) → Bool)))).preimage
      (measurable_nonMinPattern hS_meas hX_meas hY_meas)
  have h_exch_ν : Measure.map (fun ω k ↦ (X ω (σ' k), Y ω (σ' k))) (μ[|E]) =
      Measure.map (fun ω k ↦ (X ω k, Y ω k)) (μ[|E]) := by
    have hξ_σ : ∀ ω, nonMinPattern S (fun k ↦ X ω (σ' k)) (fun k ↦ Y ω (σ' k)) = b ↔
        nonMinPattern S (X ω) (Y ω) = b := fun ω ↦ by
      simp only [funext_iff]
      constructor
      · intro h k
        have hk := h (σ'.symm k)
        change nonMinPattern S (fun j ↦ X ω (σ' j)) (fun j ↦ Y ω (σ' j)) (σ'.symm k) =
          b (σ'.symm k) at hk
        have hswap : nonMinPattern S (fun j ↦ X ω (σ' j)) (fun j ↦ Y ω (σ' j)) (σ'.symm k) =
            nonMinPattern S (X ω) (Y ω) k := by
          simp [nonMinPattern, Equiv.apply_symm_apply]
        rw [hswap, ← hσ'_b (σ'.symm k), Equiv.apply_symm_apply] at hk
        exact hk
      · intro h k
        have hswap : nonMinPattern S (fun j ↦ X ω (σ' j)) (fun j ↦ Y ω (σ' j)) k =
            nonMinPattern S (X ω) (Y ω) (σ' k) := by
          simp [nonMinPattern]
        rw [hswap, h (σ' k), hσ'_b k]
    ext A hA
    have hXYσ_meas : Measurable fun ω k ↦ (X ω (σ' k), Y ω (σ' k)) :=
      measurable_comp_perm hXY_meas σ'
    rw [Measure.map_apply hXYσ_meas hA, Measure.map_apply hXY_meas hA,
      ProbabilityTheory.cond_apply hE_meas, ProbabilityTheory.cond_apply hE_meas]
    congr 1
    let B : Set (Fin (n + m) → 𝒳 × Fin 2) :=
      {p | nonMinPattern S (fun k ↦ (p k).1) (fun k ↦ (p k).2) = b ∧ p ∈ A}
    have hB_meas : MeasurableSet B := by
      have hB1 : MeasurableSet {p : Fin (n + m) → 𝒳 × Fin 2 |
          nonMinPattern S (fun k ↦ (p k).1) (fun k ↦ (p k).2) = b} :=
        (MeasurableSet.of_discrete (s := ({b} : Set (Fin (n + m) → Bool)))).preimage
          (measurable_nonMinPattern hS_meas
            (Measurable.of_eval fun k ↦ measurable_fst.comp (measurable_pi_apply k))
            (Measurable.of_eval fun k ↦ measurable_snd.comp (measurable_pi_apply k)))
      exact hB1.inter hA
    have hpre1 : (fun ω k ↦ (X ω (σ' k), Y ω (σ' k))) ⁻¹' B =
        E ∩ (fun ω k ↦ (X ω (σ' k), Y ω (σ' k))) ⁻¹' A := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_inter_iff, B, Set.mem_ofPred_eq, E]
      exact and_congr_left fun _ ↦ hξ_σ ω
    have hpre2 : (fun ω k ↦ (X ω k, Y ω k)) ⁻¹' B =
        E ∩ (fun ω k ↦ (X ω k, Y ω k)) ⁻¹' A := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_inter_iff, B, Set.mem_ofPred_eq, E]
    rw [← hpre1, ← hpre2, ← Measure.map_apply hXYσ_meas hB_meas, h_exch σ',
      Measure.map_apply hXY_meas hB_meas]
  have hcomp1 : (fun ω ↦ (fun k ↦ V ω (σ k), Z_aux ω)) =
      G ∘ (fun ω k ↦ (X ω (σ' k), Y ω (σ' k))) := by
    funext ω
    refine Prod.ext (funext fun k ↦ ?_) (funext fun j ↦ ?_)
    · change S (Y ω (e (σ k))) (X ω (e (σ k))) = S (Y ω (σ' (e k))) (X ω (σ' (e k)))
      rw [show σ' (e k) = e (σ k) from Equiv.Perm.viaEmbedding_apply σ e k]
    · change max (S 0 (X ω (testIdx j.1))) (S 1 (X ω (testIdx j.1))) =
        max (S 0 (X ω (σ' (testIdx j.1)))) (S 1 (X ω (σ' (testIdx j.1))))
      rw [Equiv.Perm.viaEmbedding_apply_of_notMem
        (hx := testIdx_notMem_range_activeCalTestEmb (activeCalEmb b) j.2)]
  have hcomp2 : (fun ω ↦ (V ω, Z_aux ω)) = G ∘ (fun ω k ↦ (X ω k, Y ω k)) := rfl
  rw [hcomp1, hcomp2, ← Measure.map_map hG_meas (measurable_comp_perm hXY_meas σ'),
    h_exch_ν, Measure.map_map hG_meas hXY_meas]

private theorem card_filter_activeCal_eq {n m : ℕ} {𝒳 : Type*}
    (S : Fin 2 → 𝒳 → ℝ) (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → Fin 2)
    (b : Fin (n + m) → Bool)
    (hb : ∀ k : Fin (n + m), IsNonMinScore S (X k) (Y k) ↔ b k = true)
    (t : ℝ) :
    #(@Finset.filter (Fin n)
      (fun j : Fin n ↦ IsNonMinScore S (X (calIdx j)) (Y (calIdx j)) ∧
        t ≤ S (Y (calIdx j)) (X (calIdx j)))
      (Classical.decPred _) Finset.univ) =
    #(@Finset.filter (Fin #(activeCalFinset b))
      (fun l : Fin #(activeCalFinset b) ↦
        t ≤ S (Y (calIdx (activeCalEmb b l))) (X (calIdx (activeCalEmb b l))))
      (Classical.decPred _) Finset.univ) := by
  classical
  have hbij :
      #(Finset.univ.filter fun j : Fin n ↦
        IsNonMinScore S (X (calIdx j)) (Y (calIdx j)) ∧ t ≤ S (Y (calIdx j)) (X (calIdx j))) =
      #(Finset.univ.filter fun l : Fin #(activeCalFinset b) ↦
        t ≤ S (Y (calIdx (activeCalEmb b l))) (X (calIdx (activeCalEmb b l)))) := by
    refine Finset.card_bij
      (fun j hj ↦ (activeCalFinset b).equivFin ⟨j, Finset.mem_filter.mpr
        ⟨Finset.mem_univ j, (hb (calIdx j)).mp (Finset.mem_filter.mp hj).2.1⟩⟩)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have h_eq : activeCalEmb b ((activeCalFinset b).equivFin ⟨j, Finset.mem_filter.mpr
            ⟨Finset.mem_univ j, (hb (calIdx j)).mp (Finset.mem_filter.mp hj).2.1⟩⟩) = j :=
          congrArg Subtype.val ((activeCalFinset b).equivFin.symm_apply_apply _)
        rw [h_eq]
        exact (Finset.mem_filter.mp hj).2.2⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val ((activeCalFinset b).equivFin.injective h))
      (fun l hl ↦ ⟨activeCalEmb b l, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hb _).mpr (Finset.mem_filter.mp ((activeCalFinset b).equivFin.symm l).2).2,
        (Finset.mem_filter.mp hl).2⟩, (activeCalFinset b).equivFin.apply_symm_apply l⟩)
  convert hbij

private theorem cond_active_vars_eq {n m : ℕ} {𝒳 : Type*}
    (S : Fin 2 → 𝒳 → ℝ) (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → Fin 2)
    (b : Fin (n + m) → Bool) (i : Fin m) (hbi : b (testIdx i) = true)
    (hξ : nonMinPattern S X Y = b) (α : ℝ) :
    let e : Fin (#(activeCalFinset b) + 1) ↪ Fin (n + m) :=
      activeCalTestEmb i (activeCalEmb b)
    let V : Fin (#(activeCalFinset b) + 1) → ℝ := fun k ↦ S (Y (e k)) (X (e k))
    let Z_aux : {j : Fin m // j ≠ i} → ℝ :=
      fun j ↦ max (S 0 (X (testIdx j.1))) (S 1 (X (testIdx j.1)))
    nonMinCalCount S X Y = #(activeCalFinset b) ∧
      zhaoCalibP (fun _ ↦ S) X Y i (Y (testIdx i)) =
        (descRank V (Fin.last #(activeCalFinset b)) : ℝ) / ((n + 1 : ℕ) : ℝ) ∧
      zhaoLeaveOneOutCount S X Y α i =
        bhCount α (condMajorizedP i (sortedDesc V) Z_aux n) ∧
      IsNonMinScore S (X (testIdx i)) (Y (testIdx i)) := by
  classical
  intro e V Z_aux
  have hξ_iff : ∀ k, IsNonMinScore S (X k) (Y k) ↔ b k = true := fun k ↦ by
    have hk := congrFun hξ k
    rw [← hk]
    exact (nonMinPattern_eq_true_iff S X Y k).symm
  have hn'_eq : nonMinCalCount S X Y = #(activeCalFinset b) := by
    rw [nonMinCalCount_def, activeCalFinset]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hξ_iff]
  have hrank_eq : zhaoCalibP (fun _ ↦ S) X Y i (Y (testIdx i)) =
      (descRank V (Fin.last #(activeCalFinset b)) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
    rw [zhaoCalibP_def, zhaoPValue_def, Fintype.card_fin]
    congr 1
    norm_cast
    have hcard := card_filter_activeCal_eq S X Y b hξ_iff (S (Y (testIdx i)) (X (testIdx i)))
    have hcard2 :
        #(@Finset.filter (Fin #(activeCalFinset b))
          (fun l : Fin #(activeCalFinset b) ↦ S (Y (testIdx i)) (X (testIdx i)) ≤
            S (Y (calIdx (activeCalEmb b l))) (X (calIdx (activeCalEmb b l))))
          (Classical.decPred _) Finset.univ) =
        #(@Finset.filter (Fin #(activeCalFinset b))
          (fun l : Fin #(activeCalFinset b) ↦
            V (Fin.last #(activeCalFinset b)) ≤ V (Fin.castSucc l))
          (Classical.decPred _) Finset.univ) := by
      convert rfl using 2
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, V, e, activeCalTestEmb_last,
        activeCalTestEmb_castSucc]
    rw [hcard, hcard2]
    exact one_add_card_ge_last_eq_descRank V
  have hK_eq : zhaoLeaveOneOutCount S X Y α i =
      bhCount α (condMajorizedP i (sortedDesc V) Z_aux n) := by
    rw [zhaoLeaveOneOutCount_def]
    congr 1
    funext j
    by_cases hji : j = i
    · subst hji
      rw [zhaoMajorizedP_self, condMajorizedP_self]
    · rw [zhaoMajorizedP_of_ne _ _ _ hji, condMajorizedP_of_ne hji]
      congr 1
      norm_cast
      have hsort :
          #(@Finset.filter (Fin (#(activeCalFinset b) + 1))
            (fun k ↦ Z_aux ⟨j, hji⟩ ≤ sortedDesc V k) (Classical.decPred _) Finset.univ) =
          #(@Finset.filter (Fin (#(activeCalFinset b) + 1)) (fun k ↦ Z_aux ⟨j, hji⟩ ≤ V k)
            (Classical.decPred _) Finset.univ) := by
        convert card_filter_le_sortedDesc V (Z_aux ⟨j, hji⟩)
      rw [hsort]
      have hpart :
          #(@Finset.filter (Fin (#(activeCalFinset b) + 1)) (fun k ↦ Z_aux ⟨j, hji⟩ ≤ V k)
            (Classical.decPred _) Finset.univ) =
          #(@Finset.filter (Fin #(activeCalFinset b))
            (fun l ↦ Z_aux ⟨j, hji⟩ ≤ V (Fin.castSucc l)) (Classical.decPred _) Finset.univ) +
            (if Z_aux ⟨j, hji⟩ ≤ V (Fin.last #(activeCalFinset b)) then 1 else 0) := by
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
      rw [hpart]
      congr 1
      · have hcard := card_filter_activeCal_eq S X Y b hξ_iff (Z_aux ⟨j, hji⟩)
        rw [hcard]
        convert rfl using 2
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, V, e, activeCalTestEmb_castSucc]
      · simp only [V, e, activeCalTestEmb_last, Z_aux]
  exact ⟨hn'_eq, hrank_eq, hK_eq, (hξ_iff (testIdx i)).mpr hbi⟩

private theorem cond_rank_integral_eq_abstract {n m n' : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {R_rank K_cond : Ω → ℕ}
    (hR_meas : Measurable R_rank) (hK_meas : Measurable K_cond)
    (hRK_indep : IndepFun R_rank K_cond ν)
    (hK_mem : ∀ ω, K_cond ω ∈ Finset.Icc 1 m)
    (hR_cdf : ∀ M : ℕ,
      ν.real {ω | R_rank ω ≤ M} = ((min M (n' + 1) : ℕ) : ℝ) / ((n' + 1 : ℕ) : ℝ))
    {α : ℝ} (hα0 : 0 ≤ α) :
    ∫ ω, (@ite ℝ ((R_rank ω : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ α * (K_cond ω : ℝ) / (m : ℝ))
        (Classical.propDecidable _) (K_cond ω : ℝ)⁻¹ 0) ∂ν =
      ∫ ω, ((min (Nat.floor (((n + 1 : ℕ) : ℝ) * α * (K_cond ω : ℝ) / (m : ℝ))) (n' + 1) : ℕ) :
        ℝ) / (((n' + 1 : ℕ) : ℝ) * (K_cond ω : ℝ)) ∂ν := by
  classical
  let Mk : ℕ → ℕ := fun k ↦ Nat.floor (((n + 1 : ℕ) : ℝ) * α * (k : ℝ) / (m : ℝ))
  let s_ind : ℕ → Set Ω := fun k ↦ {ω | R_rank ω ≤ Mk k ∧ K_cond ω = k}
  have hs_meas : ∀ k : ℕ, MeasurableSet (s_ind k) := fun k ↦
    (measurableSet_le hR_meas measurable_const).inter
      (measurableSet_eq_fun hK_meas measurable_const)
  have hraw_sum :
      ∫ ω, (@ite ℝ ((R_rank ω : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ α * (K_cond ω : ℝ) / (m : ℝ))
          (Classical.propDecidable _) (K_cond ω : ℝ)⁻¹ 0) ∂ν =
        ∑ k ∈ Finset.Icc 1 m, (k : ℝ)⁻¹ * ν.real (s_ind k) := by
    have h_decomp : (fun ω ↦ @ite ℝ ((R_rank ω : ℝ) / ((n + 1 : ℕ) : ℝ) ≤
        α * (K_cond ω : ℝ) / (m : ℝ)) (Classical.propDecidable _) (K_cond ω : ℝ)⁻¹ 0) =
        fun ω ↦ ∑ k ∈ Finset.Icc 1 m, (s_ind k).indicator (fun _ ↦ (k : ℝ)⁻¹) ω := by
      ext ω
      rw [Finset.sum_eq_single (K_cond ω)]
      · have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hnn : 0 ≤ ((n + 1 : ℕ) : ℝ) * α * (K_cond ω : ℝ) / (m : ℝ) := by positivity
        have hmul_eq : α * (K_cond ω : ℝ) / (m : ℝ) * ((n + 1 : ℕ) : ℝ) =
            ((n + 1 : ℕ) : ℝ) * α * (K_cond ω : ℝ) / (m : ℝ) := by ring
        have hiff : (R_rank ω : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ α * (K_cond ω : ℝ) / (m : ℝ) ↔
            R_rank ω ≤ Mk (K_cond ω) := by
          rw [div_le_iff₀ hpos, hmul_eq, ← Nat.le_floor_iff hnn]
        by_cases hle : R_rank ω ≤ Mk (K_cond ω)
        · have hle' := hiff.mpr hle
          rw [ite_eq_left_iff.mpr fun hc ↦ absurd hle' hc,
            Set.indicator_of_mem (⟨hle, rfl⟩ : ω ∈ s_ind (K_cond ω))]
        · have hnot' := mt hiff.mp hle
          rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hnot',
            Set.indicator_of_notMem (fun (hm_s : ω ∈ s_ind (K_cond ω)) ↦ hle hm_s.1)]
      · intro k _ hk; simp [s_ind, Ne.symm hk]
      · intro hnot; exact absurd (hK_mem ω) hnot
    rw [h_decomp, integral_finsetSum _ fun k _ ↦ (integrable_const _).indicator (hs_meas k)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_indicator (hs_meas k), setIntegral_const, smul_eq_mul, mul_comm]
  have htrunc_sum :
      ∫ ω, ((min (Mk (K_cond ω)) (n' + 1) : ℕ) : ℝ) /
          (((n' + 1 : ℕ) : ℝ) * (K_cond ω : ℝ)) ∂ν =
        ∑ k ∈ Finset.Icc 1 m,
          ((min (Mk k) (n' + 1) : ℕ) : ℝ) / (((n' + 1 : ℕ) : ℝ) * (k : ℝ)) *
            ν.real {ω | K_cond ω = k} := by
    have h_decomp : (fun ω ↦ ((min (Mk (K_cond ω)) (n' + 1) : ℕ) : ℝ) /
          (((n' + 1 : ℕ) : ℝ) * (K_cond ω : ℝ))) =
        fun ω ↦ ∑ k ∈ Finset.Icc 1 m, ({ω | K_cond ω = k}).indicator (fun _ ↦
          ((min (Mk k) (n' + 1) : ℕ) : ℝ) / (((n' + 1 : ℕ) : ℝ) * (k : ℝ))) ω := by
      ext ω
      rw [Finset.sum_eq_single (K_cond ω)]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro hnot; exact absurd (hK_mem ω) hnot
    rw [h_decomp, integral_finsetSum _ fun k _ ↦
      (integrable_const _).indicator (measurableSet_eq_fun hK_meas measurable_const)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_indicator (measurableSet_eq_fun hK_meas measurable_const), setIntegral_const,
      smul_eq_mul, mul_comm]
  rw [hraw_sum, htrunc_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h_ind_eq : ν.real (s_ind k) = ν.real {ω | R_rank ω ≤ Mk k} * ν.real {ω | K_cond ω = k} := by
    rw [show s_ind k = R_rank ⁻¹' Set.Iic (Mk k) ∩ K_cond ⁻¹' {k} from rfl,
      Measure.real, Measure.real, Measure.real,
      hRK_indep.measure_inter_preimage_eq_mul (Set.Iic (Mk k)) {k}
        measurableSet_Iic (measurableSet_singleton k), ENNReal.toReal_mul]
    rfl
  rw [h_ind_eq, hR_cdf (Mk k)]
  ring

private theorem cond_rank_cdf {n' m : ℕ} (i : Fin m)
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {V : Ω → Fin (n' + 1) → ℝ} {Z_aux : Ω → ({j : Fin m // j ≠ i} → ℝ)}
    (hV_meas : Measurable V) (hZ_meas : Measurable Z_aux)
    (hperm : ∀ σ : Equiv.Perm (Fin (n' + 1)),
      Measure.map (fun ω ↦ (fun k ↦ V ω (σ k), Z_aux ω)) ν =
        Measure.map (fun ω ↦ (V ω, Z_aux ω)) ν)
    (hinj_V : ∀ᵐ ω ∂ν, Function.Injective (V ω)) (M : ℕ) :
    ν.real {ω | descRank (V ω) (Fin.last n') ≤ M} =
      ((min M (n' + 1) : ℕ) : ℝ) / ((n' + 1 : ℕ) : ℝ) := by
  let tk : ℝ := ((min M (n' + 1) : ℕ) : ℝ) / ((n' + 1 : ℕ) : ℝ)
  have htk_Icc : tk ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by dsimp [tk]; positivity, ?_⟩
    dsimp [tk]
    rw [div_le_one (by positivity)]
    exact_mod_cast min_le_right M (n' + 1)
  have hset_R : {ω | descRank (V ω) (Fin.last n') ≤ M} =
      {ω | (descRank (V ω) (Fin.last n') : ℝ) / ((n' + 1 : ℕ) : ℝ) ≤ tk} := by
    ext ω
    simp only [Set.mem_ofPred_eq, tk]
    rw [div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < ((n' + 1 : ℕ) : ℝ))]
    norm_cast
    have hle_top : descRank (V ω) (Fin.last n') ≤ n' + 1 :=
      (descRank_mem_Icc (V ω) (Fin.last n')).2
    exact ⟨fun h ↦ le_min h hle_top, fun h ↦ h.trans (min_le_left _ _)⟩
  rw [hset_R, exchangeable_descRank_div_cdf hV_meas hZ_meas hperm hinj_V (Fin.last n') htk_Icc]
  have hfl : Nat.floor (tk * ((n' + 1 : ℕ) : ℝ)) = min M (n' + 1) := by
    dsimp [tk]; rw [div_mul_cancel₀ _ (by positivity), Nat.floor_natCast]
  rw [hfl]

private theorem condMajorizedP_mem_Icc {n' m : ℕ} (hm : 0 < m) (i : Fin m)
    (v : Fin (n' + 1) → ℝ) (z : {j : Fin m // j ≠ i} → ℝ) (n : ℕ) {α : ℝ} (hα0 : 0 ≤ α) :
    bhCount α (condMajorizedP i v z n) ∈ Finset.Icc 1 m := by
  refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
  · rw [bhCount_def]
    refine le_stepUpCount_of_le_card_filter _ _ le_rfl (by simpa using Nat.succ_le_of_lt hm) ?_
    refine Finset.one_le_card.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩⟩
    rw [condMajorizedP_self]
    exact bhThreshold_nonneg (Fin m) hα0 1
  · rw [bhCount_def]
    simpa using stepUpCount_le_card (bhThreshold (Fin m) α) (condMajorizedP i v z n)

private theorem measurable_condK {n' m : ℕ} (i : Fin m) {Ω : Type*} [MeasurableSpace Ω]
    {V : Ω → Fin (n' + 1) → ℝ} {Z_aux : Ω → ({j : Fin m // j ≠ i} → ℝ)}
    (hV_meas : Measurable V) (hZ_meas : Measurable Z_aux) (n : ℕ) (α : ℝ) :
    Measurable fun ω ↦ bhCount α (condMajorizedP i (sortedDesc (V ω)) (Z_aux ω) n) := by
  classical
  refine measurable_bhCount α fun j ↦ ?_
  by_cases hji : j = i
  · subst hji; simp_rw [condMajorizedP_self]; exact measurable_const
  · have hsd : Measurable (sortedDesc ∘ V) := (measurable_sortedDesc (N := n')).comp hV_meas
    have h_eq : (fun ω ↦ condMajorizedP i (sortedDesc (V ω)) (Z_aux ω) n j) =
        fun ω ↦ ((∑ k : Fin (n' + 1), if Z_aux ω ⟨j, hji⟩ ≤ sortedDesc (V ω) k
          then (1 : ℕ) else 0 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
      ext ω; rw [condMajorizedP_of_ne hji, Finset.card_filter]
    rw [h_eq]
    have hsum : Measurable fun ω ↦ ∑ k : Fin (n' + 1),
        if Z_aux ω ⟨j, hji⟩ ≤ sortedDesc (V ω) k then (1 : ℕ) else 0 :=
      Finset.measurable_fun_sum _ fun k _ ↦ Measurable.ite
        (measurableSet_le ((measurable_pi_apply (⟨j, hji⟩ : {l : Fin m // l ≠ i})).comp hZ_meas)
          ((measurable_pi_apply k).comp hsd))
        measurable_const measurable_const
    exact ((Measurable.of_discrete (f := fun r : ℕ ↦ (r : ℝ))).comp hsum).div_const _

private theorem cond_perIndex_slice_eq {n m : ℕ} (hm : 0 < m)
    {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Fin 2 → 𝒳 → ℝ} (hS_meas : ∀ k : Fin 2, Measurable (S k))
    {X : Ω → Fin (n + m) → 𝒳} {Y : Ω → Fin (n + m) → Fin 2}
    (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (h_exch : IsExchangeable (fun ω k ↦ (X ω k, Y ω k)) μ)
    (hinj : ∀ᵐ ω ∂μ, Function.Injective fun k : Fin (n + m) ↦ S (Y ω k) (X ω k))
    {α : ℝ} (hα0 : 0 ≤ α) (i : Fin m) (b : Fin (n + m) → Bool) :
    let F_raw : Ω → ℝ := fun ω ↦
      @ite ℝ (IsNonMinScore S (X ω (testIdx i)) (Y ω (testIdx i))) (Classical.propDecidable _)
        (if zhaoCalibP (fun _ ↦ S) (X ω) (Y ω) i (Y ω (testIdx i)) ≤
            α * (zhaoLeaveOneOutCount S (X ω) (Y ω) α i : ℝ) / (m : ℝ)
          then (zhaoLeaveOneOutCount S (X ω) (Y ω) α i : ℝ)⁻¹ else 0)
        0
    let Eb : Set Ω := {ω | nonMinPattern S (X ω) (Y ω) = b}
    ∫ ω in Eb, F_raw ω ∂μ = ∫ ω in Eb, zhaoTruncatedTerm S (X ω) (Y ω) α i ∂μ := by
  classical
  intro F_raw Eb
  have hE_meas : MeasurableSet Eb :=
    (MeasurableSet.of_discrete (s := ({b} : Set (Fin (n + m) → Bool)))).preimage
      (measurable_nonMinPattern hS_meas hX_meas hY_meas)
  by_cases hμ0 : μ Eb = 0
  · rw [setIntegral_measure_zero F_raw hμ0,
      setIntegral_measure_zero (fun ω ↦ zhaoTruncatedTerm S (X ω) (Y ω) α i) hμ0]
  · by_cases hbi : b (testIdx i) = false
    · have hnot_nm : ∀ ω ∈ Eb, ¬ IsNonMinScore S (X ω (testIdx i)) (Y ω (testIdx i)) := by
        intro ω hω hnm
        have hξ_i : nonMinPattern S (X ω) (Y ω) (testIdx i) = false := by
          have hω' : nonMinPattern S (X ω) (Y ω) = b := hω; rw [hω', hbi]
        have ht := (nonMinPattern_eq_true_iff S (X ω) (Y ω) (testIdx i)).mpr hnm
        rw [hξ_i] at ht; cases ht
      rw [setIntegral_eq_zero_of_forall_eq_zero (fun ω hω ↦ by
          dsimp only [F_raw]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (hnot_nm ω hω)),
        setIntegral_eq_zero_of_forall_eq_zero (fun ω hω ↦ by
          rw [zhaoTruncatedTerm_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (hnot_nm ω hω))]
    · have hbi_true : b (testIdx i) = true := Bool.eq_true_of_not_eq_false hbi
      let ν : Measure Ω := μ[|Eb]
      have hν_prob : IsProbabilityMeasure ν := ProbabilityTheory.cond_isProbabilityMeasure hμ0
      have hμ_real_pos : 0 < μ.real Eb := ENNReal.toReal_pos hμ0 (measure_ne_top μ Eb)
      have hset_eq : ∀ (g : Ω → ℝ), ∫ ω in Eb, g ω ∂μ = μ.real Eb * ∫ ω, g ω ∂ν := fun g ↦ by
        have hcond_int : ∫ ω, g ω ∂ν = (μ.real Eb)⁻¹ * ∫ ω in Eb, g ω ∂μ := by
          simp only [ν, ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, Measure.real,
            ENNReal.toReal_inv]
        rw [hcond_int, mul_inv_cancel_left₀ hμ_real_pos.ne']
      rw [hset_eq F_raw, hset_eq (fun ω ↦ zhaoTruncatedTerm S (X ω) (Y ω) α i)]
      congr 1
      let e : Fin (#(activeCalFinset b) + 1) ↪ Fin (n + m) :=
        activeCalTestEmb i (activeCalEmb b)
      let V : Ω → Fin (#(activeCalFinset b) + 1) → ℝ := fun ω k ↦ S (Y ω (e k)) (X ω (e k))
      let Z_aux : Ω → ({j : Fin m // j ≠ i} → ℝ) :=
        fun ω j ↦ max (S 0 (X ω (testIdx j.1))) (S 1 (X ω (testIdx j.1)))
      have hV_meas : Measurable V := Measurable.of_eval fun k ↦
        measurable_score_eval hS_meas ((measurable_pi_apply (e k)).comp hX_meas)
          ((measurable_pi_apply (e k)).comp hY_meas)
      have hZ_meas : Measurable Z_aux := Measurable.of_eval fun j ↦
        ((hS_meas 0).comp ((measurable_pi_apply (testIdx j.1)).comp hX_meas)).max
          ((hS_meas 1).comp ((measurable_pi_apply (testIdx j.1)).comp hX_meas))
      have hperm := cond_active_perm_invariance hS_meas hX_meas hY_meas h_exch b i hbi_true
      have hinj_ν : ∀ᵐ ω ∂ν, Function.Injective fun k : Fin (n + m) ↦ S (Y ω k) (X ω k) :=
        ProbabilityTheory.cond_absolutelyContinuous (μ := μ) (s := Eb) hinj
      have hinj_V : ∀ᵐ ω ∂ν, Function.Injective (V ω) := hinj_ν.mono fun _ hω ↦ hω.comp e.injective
      let R_rank : Ω → ℕ := fun ω ↦ descRank (V ω) (Fin.last #(activeCalFinset b))
      let K_cond : Ω → ℕ := fun ω ↦
        bhCount α (condMajorizedP i (sortedDesc (V ω)) (Z_aux ω) n)
      have h_ae_Eb : ∀ᵐ ω ∂ν, ω ∈ Eb := ProbabilityTheory.ae_cond_mem hE_meas
      have hraw_ae : F_raw =ᵐ[ν] fun ω ↦
          @ite ℝ ((R_rank ω : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ α * (K_cond ω : ℝ) / (m : ℝ))
            (Classical.propDecidable _) (K_cond ω : ℝ)⁻¹ 0 := by
        filter_upwards [h_ae_Eb] with ω hω
        obtain ⟨_, hr, hk, hnm⟩ := cond_active_vars_eq S (X ω) (Y ω) b i hbi_true hω α
        dsimp only [F_raw]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hnm h]
        have hr' : zhaoCalibP (fun _ ↦ S) (X ω) (Y ω) i (Y ω (testIdx i)) =
            (R_rank ω : ℝ) / ((n + 1 : ℕ) : ℝ) := hr
        have hk' : zhaoLeaveOneOutCount S (X ω) (Y ω) α i = K_cond ω := hk
        rw [hr', hk']
      have htrunc_ae : (fun ω ↦ zhaoTruncatedTerm S (X ω) (Y ω) α i) =ᵐ[ν] fun ω ↦
          ((min (Nat.floor (((n + 1 : ℕ) : ℝ) * α * (K_cond ω : ℝ) / (m : ℝ)))
            (#(activeCalFinset b) + 1) : ℕ) : ℝ) /
            (((#(activeCalFinset b) + 1 : ℕ) : ℝ) * (K_cond ω : ℝ)) := by
        filter_upwards [h_ae_Eb] with ω hω
        obtain ⟨hn', _, hk, hnm⟩ := cond_active_vars_eq S (X ω) (Y ω) b i hbi_true hω α
        rw [zhaoTruncatedTerm_def, ite_eq_left_iff.mpr fun h ↦ absurd hnm h, hn']
        have hk' : zhaoLeaveOneOutCount S (X ω) (Y ω) α i = K_cond ω := hk
        rw [hk']
      rw [integral_congr_ae hraw_ae, integral_congr_ae htrunc_ae]
      have hR_indep := exchangeable_descRank_indepFun hV_meas hZ_meas hperm hinj_V
        (Fin.last #(activeCalFinset b))
      have hK_meas_fn : Measurable fun p :
          (Fin (#(activeCalFinset b) + 1) → ℝ) × ({l : Fin m // l ≠ i} → ℝ) ↦
          bhCount α (condMajorizedP i p.1 p.2 n) :=
        measurable_bhCount α (measurable_condMajorizedP i n)
      have hRK_indep : IndepFun R_rank K_cond ν := hR_indep.comp measurable_id hK_meas_fn
      have hR_meas : Measurable R_rank :=
        (measurable_descRank (Fin.last #(activeCalFinset b))).comp hV_meas
      have hK_meas : Measurable K_cond := measurable_condK i hV_meas hZ_meas n α
      have hK_mem : ∀ ω, K_cond ω ∈ Finset.Icc 1 m :=
        fun ω ↦ condMajorizedP_mem_Icc hm i (sortedDesc (V ω)) (Z_aux ω) n hα0
      exact cond_rank_integral_eq_abstract (R_rank := R_rank) (K_cond := K_cond)
        hR_meas hK_meas hRK_indep hK_mem
        (cond_rank_cdf i hV_meas hZ_meas hperm hinj_V) hα0

private theorem cond_perIndex_integral_eq_truncated {n m : ℕ} (hm : 0 < m)
    {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Fin 2 → 𝒳 → ℝ} (hS_meas : ∀ k : Fin 2, Measurable (S k))
    {X : Ω → Fin (n + m) → 𝒳} {Y : Ω → Fin (n + m) → Fin 2}
    (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (h_exch : IsExchangeable (fun ω k ↦ (X ω k, Y ω k)) μ)
    (hinj : ∀ᵐ ω ∂μ, Function.Injective fun k : Fin (n + m) ↦ S (Y ω k) (X ω k))
    {α : ℝ} (hα0 : 0 ≤ α) (i : Fin m) :
    let F_raw : Ω → ℝ := fun ω ↦
      @ite ℝ (IsNonMinScore S (X ω (testIdx i)) (Y ω (testIdx i))) (Classical.propDecidable _)
        (if zhaoCalibP (fun _ ↦ S) (X ω) (Y ω) i (Y ω (testIdx i)) ≤
            α * (zhaoLeaveOneOutCount S (X ω) (Y ω) α i : ℝ) / (m : ℝ)
          then (zhaoLeaveOneOutCount S (X ω) (Y ω) α i : ℝ)⁻¹ else 0)
        0
    Integrable F_raw μ ∧ Integrable (fun ω ↦ zhaoTruncatedTerm S (X ω) (Y ω) α i) μ ∧
      ∫ ω, F_raw ω ∂μ = ∫ ω, zhaoTruncatedTerm S (X ω) (Y ω) α i ∂μ := by
  classical
  intro F_raw
  have hF_raw_meas : Measurable F_raw := by
    refine Measurable.ite (measurable_isNonMinScore_fin2 hS_meas
      ((measurable_pi_apply (testIdx i)).comp hX_meas)
      ((measurable_pi_apply (testIdx i)).comp hY_meas)) ?_ measurable_const
    have hp := measurable_zhaoCalibP_true hS_meas hX_meas hY_meas i
    have hK := measurable_zhaoLeaveOneOutCount hS_meas hX_meas hY_meas α i
    have hK_real : Measurable fun ω ↦ (zhaoLeaveOneOutCount S (X ω) (Y ω) α i : ℝ) :=
      (Measurable.of_discrete (f := fun r : ℕ ↦ (r : ℝ))).comp hK
    exact Measurable.ite (measurableSet_le hp ((measurable_const.mul hK_real).div_const _))
      hK_real.inv measurable_const
  have hF_raw_int : Integrable F_raw μ := by
    refine Integrable.of_bound hF_raw_meas.aestronglyMeasurable 1 (ae_of_all μ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (by dsimp [F_raw]; split_ifs <;> positivity)]
    dsimp [F_raw]
    split_ifs <;> [exact inv_le_one_of_one_le₀
      (by exact_mod_cast one_le_zhaoLeaveOneOutCount hm S (X ω) (Y ω) hα0 i);
      exact zero_le_one; exact zero_le_one]
  have hF_trunc_int : Integrable (fun ω ↦ zhaoTruncatedTerm S (X ω) (Y ω) α i) μ :=
    Integrable.of_bound
      (measurable_zhaoTruncatedTerm hS_meas hX_meas hY_meas α i).aestronglyMeasurable 1
      (ae_of_all μ fun ω ↦ by
        rw [Real.norm_of_nonneg (zhaoTruncatedTerm_nonneg S (X ω) (Y ω) α i)]
        exact zhaoTruncatedTerm_le_one hm S (X ω) (Y ω) hα0 i)
  let E : (Fin (n + m) → Bool) → Set Ω := fun b ↦ {ω | nonMinPattern S (X ω) (Y ω) = b}
  have hE_meas : ∀ b, MeasurableSet (E b) := fun b ↦
    (MeasurableSet.of_discrete (s := ({b} : Set (Fin (n + m) → Bool)))).preimage
      (measurable_nonMinPattern hS_meas hX_meas hY_meas)
  have hdecomp : ∀ (g : Ω → ℝ), Integrable g μ →
      ∫ ω, g ω ∂μ = ∑ b : Fin (n + m) → Bool, ∫ ω in E b, g ω ∂μ := fun g hg ↦ by
    have hsum_fn : g = fun ω ↦
        ∑ b : Fin (n + m) → Bool, (E b).indicator g ω := by
      ext ω
      rw [Finset.sum_eq_single (nonMinPattern S (X ω) (Y ω))]
      · simp [E]
      · intro b _ hb; simp [E, Ne.symm hb]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    conv_lhs => rw [hsum_fn]
    rw [integral_finsetSum Finset.univ fun b _ ↦ hg.indicator (hE_meas b)]
    exact Finset.sum_congr rfl fun b _ ↦ integral_indicator (hE_meas b)
  refine ⟨hF_raw_int, hF_trunc_int, ?_⟩
  rw [hdecomp F_raw hF_raw_int, hdecomp _ hF_trunc_int]
  refine Finset.sum_congr rfl fun b _ ↦
    cond_perIndex_slice_eq hm hS_meas hX_meas hY_meas h_exch hinj hα0 i b

/-- Exact truncated FCR identity for post-processed `InfoSP` in binary non-trivial
classification (`K = 2`, `ℐ = {C | C.ncard ≤ 1}`) under exchangeability and a.s. distinct binary
scores `S 0 (X ω k) ≠ S 1 (X ω k)`. -/
theorem infoSP_binaryClassif_fcr_eq_truncated {n m : ℕ} (hm : 0 < m)
    {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Fin 2 → 𝒳 → ℝ} (hS_meas : ∀ k : Fin 2, Measurable (S k))
    (hS_sum : ∀ x : 𝒳, S 0 x + S 1 x = 1)
    {X : Ω → Fin (n + m) → 𝒳} {Y : Ω → Fin (n + m) → Fin 2}
    (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (h_exch : IsExchangeable (fun ω k ↦ (X ω k, Y ω k)) μ)
    (hinj : ∀ᵐ ω ∂μ, Function.Injective fun k : Fin (n + m) ↦ S (Y ω k) (X ω k))
    (h_ne : ∀ᵐ ω ∂μ, ∀ k : Fin (n + m), S 0 (X ω k) ≠ S 1 (X ω k))
    {α : ℝ} (hα0 : 0 ≤ α) :
    selectiveFCR μ
      (fun ω ↦ postProcessClassifFull S (fun i ↦ X ω (testIdx i))
        (infoSPProc {C : Set (Fin 2) | C.ncard ≤ 1}
          (fullCalibP (fun _ ↦ S) (X ω) (Y ω)) α))
      (fun ω i ↦ Y ω (testIdx i)) =
      ∫ ω, ∑ i : Fin m, zhaoTruncatedTerm S (X ω) (Y ω) α i ∂μ := by
  classical
  let ℐ : Set (Set (Fin 2)) := {C | C.ncard ≤ 1}
  have hper := fun i : Fin m ↦
    cond_perIndex_integral_eq_truncated hm hS_meas hX_meas hY_meas h_exch hinj hα0 i
  have hfcp_ae :
      (fun ω ↦ selectiveFCP
        (postProcessClassifFull S (fun i ↦ X ω (testIdx i))
          (infoSPProc ℐ (fullCalibP (fun _ ↦ S) (X ω) (Y ω)) α))
        (fun i ↦ Y ω (testIdx i))) =ᵐ[μ]
      fun ω ↦ ∑ i : Fin m,
        @ite ℝ (IsNonMinScore S (X ω (testIdx i)) (Y ω (testIdx i))) (Classical.propDecidable _)
          (if zhaoCalibP (fun _ ↦ S) (X ω) (Y ω) i (Y ω (testIdx i)) ≤
              α * (zhaoLeaveOneOutCount S (X ω) (Y ω) α i : ℝ) / (m : ℝ)
            then (zhaoLeaveOneOutCount S (X ω) (Y ω) α i : ℝ)⁻¹ else 0)
          0 := by
    filter_upwards [h_ne] with ω hω
    exact fcp_postProcess_infoSP_eq_sum_zhao hm S (X ω) (Y ω) hS_sum hω hα0
  rw [selectiveFCR_def, integral_congr_ae hfcp_ae,
    integral_finsetSum Finset.univ fun i _ ↦ (hper i).1,
    integral_finsetSum Finset.univ fun i _ ↦ (hper i).2.1]
  exact Finset.sum_congr rfl fun i _ ↦ (hper i).2.2

private theorem sum_zhaoTruncatedTerm_eq_zero_of_zero_one {𝒳 : Type*} (S : Fin 2 → 𝒳 → ℝ)
    (X : Fin (0 + 1) → 𝒳) (Y : Fin (0 + 1) → Fin 2) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∑ i : Fin 1, zhaoTruncatedTerm S X Y α i = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [zhaoTruncatedTerm_def]
  have hK1 : zhaoLeaveOneOutCount S X Y α i = 1 := by
    have h1 := one_le_zhaoLeaveOneOutCount (n := 0) (m := 1) (by omega) S X Y hα0 i
    have h2 := zhaoLeaveOneOutCount_le S X Y α i
    omega
  have hfl0 : Nat.floor (((0 + 1 : ℕ) : ℝ) * α *
      (zhaoLeaveOneOutCount S X Y α i : ℝ) / ((1 : ℕ) : ℝ)) = 0 := by
    rw [hK1]
    exact Nat.floor_eq_zero.mpr (by norm_num; linarith)
  rw [hfl0]
  split_ifs <;> simp

private theorem fcr_eq_zero_of_zero_one {Ω 𝒳 : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (S : Fin 2 → 𝒳 → ℝ) (X : Ω → Fin (0 + 1) → 𝒳) (Y : Ω → Fin (0 + 1) → Fin 2)
    {α : ℝ} (hα1 : α < 1) :
    selectiveFCR μ
      (fun ω ↦ postProcessClassifFull S (fun i ↦ X ω (testIdx i))
        (infoSPProc {C : Set (Fin 2) | C.ncard ≤ 1}
          (fullCalibP (fun _ ↦ S) (X ω) (Y ω)) α))
      (fun ω i ↦ Y ω (testIdx i)) = 0 := by
  let ℐ : Set (Set (Fin 2)) := {C | C.ncard ≤ 1}
  have hfcp0 : ∀ ω, selectiveFCP
      (postProcessClassifFull S (fun i ↦ X ω (testIdx i))
        (infoSPProc ℐ (fullCalibP (fun _ ↦ S) (X ω) (Y ω)) α))
      (fun i ↦ Y ω (testIdx i)) = 0 := by
    intro ω
    refine selectiveFCP_of_sel_empty _ ?_ _
    rw [postProcessClassifFull_sel, infoSPProc_sel, infoSPSelection_def, bhRejectionSet_def,
      stepUpSet_eq_empty_iff]
    by_contra h0
    have hpos : 0 < stepUpCount (bhThreshold (Fin 1) α)
        (fun j ↦ adjustedPValue ℐ (fullCalibP (fun _ ↦ S) (X ω) (Y ω) j)) :=
      Nat.pos_of_ne_zero h0
    have hcard := stepUpCount_le_card_filter_of_pos (bhThreshold (Fin 1) α)
      (fun j ↦ adjustedPValue ℐ (fullCalibP (fun _ ↦ S) (X ω) (Y ω) j)) hpos
    have hle1 : stepUpCount (bhThreshold (Fin 1) α)
        (fun j ↦ adjustedPValue ℐ (fullCalibP (fun _ ↦ S) (X ω) (Y ω) j)) ≤ 1 := by
      simpa using stepUpCount_le_card (bhThreshold (Fin 1) α)
        (fun j ↦ adjustedPValue ℐ (fullCalibP (fun _ ↦ S) (X ω) (Y ω) j))
    have heq1 : stepUpCount (bhThreshold (Fin 1) α)
        (fun j ↦ adjustedPValue ℐ (fullCalibP (fun _ ↦ S) (X ω) (Y ω) j)) = 1 := by omega
    rw [heq1, bhThreshold_def] at hcard
    simp only [Fintype.card_fin, Nat.cast_one, mul_one, div_one] at hcard
    have hq0 : adjustedPValue ℐ (fullCalibP (fun _ ↦ S) (X ω) (Y ω) 0) = 1 := by
      have hfull1 : ∀ y : Fin 2, fullCalibP (fun _ ↦ S) (X ω) (Y ω) 0 y = 1 := fun y ↦ by
        rw [fullCalibP_eq, fullCalibratedPValue_def]
        simp
      rw [adjustedPValue_cardLeOne_fin2 fun y ↦ by
        rw [fullCalibP_eq]; exact fullCalibratedPValue_mem_Icc _ _ _ _ _, hfull1 0, hfull1 1,
        min_self]
    have hfilt : (Finset.univ.filter fun j : Fin 1 ↦
        adjustedPValue ℐ (fullCalibP (fun _ ↦ S) (X ω) (Y ω) j) ≤ α) = ∅ := by
      ext j
      fin_cases j
      simp [hq0, not_le.mpr hα1]
    rw [hfilt] at hcard
    simp at hcard
  rw [selectiveFCR_def]
  change ∫ ω, selectiveFCP
    (postProcessClassifFull S (fun i ↦ X ω (testIdx i))
      (infoSPProc ℐ (fullCalibP (fun _ ↦ S) (X ω) (Y ω)) α))
    (fun i ↦ Y ω (testIdx i)) ∂μ = 0
  simp_rw [hfcp0, integral_zero]

/-- i.i.d. version of `infoSP_binaryClassif_fcr_eq_truncated` for all `n : ℕ`, `0 < m`, and
`0 ≤ α < 1`, eliminating `S 0 (X ω k) ≠ S 1 (X ω k)` automatically via
`ae_binaryScore_zero_ne_one_of_hasNoScoreTies` when `2 ≤ n + m`. -/
theorem infoSP_binaryClassif_fcr_eq_truncated_iid {n m : ℕ} (hm : 0 < m)
    {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Fin 2 → 𝒳 → ℝ} (hS_meas : ∀ k : Fin 2, Measurable (S k))
    (hS_sum : ∀ x : 𝒳, S 0 x + S 1 x = 1)
    {X : Ω → Fin (n + m) → 𝒳} {Y : Ω → Fin (n + m) → Fin 2}
    (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (h_indep : iIndepFun (fun k ω ↦ (X ω k, Y ω k)) μ)
    (h_ident : ∀ k l : Fin (n + m),
      IdentDistrib (fun ω ↦ (X ω k, Y ω k)) (fun ω ↦ (X ω l, Y ω l)) μ μ)
    (hinj : HasNoScoreTies S (fun k ω ↦ X ω k) (fun k ω ↦ Y ω k) μ)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    selectiveFCR μ
      (fun ω ↦ postProcessClassifFull S (fun i ↦ X ω (testIdx i))
        (infoSPProc {C : Set (Fin 2) | C.ncard ≤ 1}
          (fullCalibP (fun _ ↦ S) (X ω) (Y ω)) α))
      (fun ω i ↦ Y ω (testIdx i)) =
      ∫ ω, ∑ i : Fin m, zhaoTruncatedTerm S (X ω) (Y ω) α i ∂μ := by
  by_cases hnm : 2 ≤ n + m
  · exact infoSP_binaryClassif_fcr_eq_truncated hm hS_meas hS_sum hX_meas hY_meas
      (IsExchangeable.of_iIndepFun_of_identDistrib h_indep h_ident)
      ((hasNoScoreTies_iff S _ _ μ).mp hinj)
      (ae_binaryScore_zero_ne_one_of_hasNoScoreTies hnm hS_meas hS_sum h_indep h_ident hinj) hα0
  · have hn0 : n = 0 := by omega
    have hm1 : m = 1 := by omega
    subst hn0 hm1
    simp_rw [sum_zhaoTruncatedTerm_eq_zero_of_zero_one S _ _ hα0 hα1, integral_zero]
    exact fcr_eq_zero_of_zero_one S X Y hα1

end TruncatedFCR

/-! ### 2. Unconditional upper bound and sharp repaired exact equalities -/

section UpperBoundAndRepairedEquality

/-- Under i.i.d. observations `(X, Y)` with binary score `S`, the calibration non-minimal count
`nonMinCalCount S (X ω) (Y ω)` has law `ProbabilityTheory.binomial n p₀`. -/
theorem hasLaw_nonMinCalCount_binomial {n m : ℕ}
    {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Fin 2 → 𝒳 → ℝ} (hS_meas : ∀ k : Fin 2, Measurable (S k))
    {X : Ω → Fin (n + m) → 𝒳} {Y : Ω → Fin (n + m) → Fin 2}
    (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (h_indep : iIndepFun (fun k ω ↦ (X ω k, Y ω k)) μ)
    (p₀ : unitInterval)
    (hprob : ∀ j : Fin n, μ.real {ω | IsNonMinScore S (X ω (calIdx j)) (Y ω (calIdx j))} =
      (p₀ : ℝ)) :
    HasLaw (fun ω ↦ nonMinCalCount S (X ω) (Y ω)) (ProbabilityTheory.binomial n p₀) μ := by
  classical
  have hZ_meas : Measurable fun ω ↦ nonMinPattern S (X ω) (Y ω) :=
    measurable_nonMinPattern hS_meas hX_meas hY_meas
  let g : Fin (n + m) → (𝒳 × Fin 2) → Bool := fun _ p ↦ decide (IsNonMinScore S p.1 p.2)
  have hg_meas : ∀ k : Fin (n + m), Measurable (g k) := fun k ↦ by
    have h_eq : g k = fun p : 𝒳 × Fin 2 ↦ if IsNonMinScore S p.1 p.2 then true else false := by
      ext p; by_cases h : IsNonMinScore S p.1 p.2 <;> simp [g]
    rw [h_eq]
    exact Measurable.ite (measurable_isNonMinScore_fin2 hS_meas measurable_fst measurable_snd)
      measurable_const measurable_const
  have hZ_indep : iIndepFun (fun idx ω ↦ nonMinPattern S (X ω) (Y ω) idx) μ := by
    have hcomp : (fun idx ω ↦ nonMinPattern S (X ω) (Y ω) idx) =
        fun idx ω ↦ g idx (X ω idx, Y ω idx) := by
      ext idx ω; simp only [g, nonMinPattern]
    rw [hcomp]
    exact h_indep.comp g hg_meas
  have hZ_prob : ∀ j : Fin n,
      μ.real {ω | nonMinPattern S (X ω) (Y ω) (calIdx j) = true} = (p₀ : ℝ) := fun j ↦ by
    rw [show {ω | nonMinPattern S (X ω) (Y ω) (calIdx j) = true} =
        {ω | IsNonMinScore S (X ω (calIdx j)) (Y ω (calIdx j))} by
      ext ω; exact nonMinPattern_eq_true_iff S (X ω) (Y ω) (calIdx j)]
    exact hprob j
  have hlaw := hasLaw_card_filter_calIdx_binomial hZ_meas hZ_indep true p₀ hZ_prob
  have h_eq : (fun ω ↦ #(Finset.univ.filter fun j : Fin n ↦
      nonMinPattern S (X ω) (Y ω) (calIdx j) = true)) =
      fun ω ↦ nonMinCalCount S (X ω) (Y ω) := by
    ext ω
    rw [nonMinCalCount_def, Finset.card_filter, Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [nonMinPattern_eq_true_iff]
  rwa [h_eq] at hlaw

private theorem integral_iid_nonMinRatio_eq {n m : ℕ} (hm : 0 < m)
    {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Fin 2 → 𝒳 → ℝ} (hS_meas : ∀ k : Fin 2, Measurable (S k))
    (hS_sum : ∀ x : 𝒳, S 0 x + S 1 x = 1)
    {X : Ω → Fin (n + m) → 𝒳} {Y : Ω → Fin (n + m) → Fin 2}
    (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (h_indep : iIndepFun (fun k ω ↦ (X ω k, Y ω k)) μ)
    (h_ident : ∀ k l : Fin (n + m),
      IdentDistrib (fun ω ↦ (X ω k, Y ω k)) (fun ω ↦ (X ω l, Y ω l)) μ μ)
    (hinj : HasNoScoreTies S (fun k ω ↦ X ω k) (fun k ω ↦ Y ω k) μ) (hnm : 2 ≤ n + m)
    {α : ℝ} {p₀ : ℝ}
    (hp₀ : μ.real {ω | S (Y ω ⟨0, Nat.add_pos_right n hm⟩)
        (X ω ⟨0, Nat.add_pos_right n hm⟩) =
      max (S 0 (X ω ⟨0, Nat.add_pos_right n hm⟩))
        (S 1 (X ω ⟨0, Nat.add_pos_right n hm⟩))} = p₀) :
    ∫ ω, ∑ i : Fin m,
        (@ite ℝ (IsNonMinScore S (X ω (testIdx i)) (Y ω (testIdx i))) (Classical.propDecidable _)
          (α * ((n + 1 : ℕ) : ℝ) / (((nonMinCalCount S (X ω) (Y ω) + 1 : ℕ) : ℝ) * (m : ℝ)))
          0) ∂μ =
      α * (1 - (1 - p₀) ^ (n + 1)) := by
  classical
  have h_ne := ae_binaryScore_zero_ne_one_of_hasNoScoreTies hnm hS_meas hS_sum h_indep h_ident hinj
  have hp_k : ∀ k : Fin (n + m),
      μ.real {ω | IsNonMinScore S (X ω k) (Y ω k)} = p₀ := by
    intro k
    have h_ae_k : {ω | IsNonMinScore S (X ω k) (Y ω k)} =ᵐ[μ]
        {ω | S (Y ω k) (X ω k) = max (S 0 (X ω k)) (S 1 (X ω k))} := by
      filter_upwards [h_ne] with ω hω
      exact isNonMinScore_fin2_iff_eq_max S (hω k) (Y ω k)
    rw [measureReal_congr h_ae_k]
    let M : Set (𝒳 × Fin 2) := {p | S p.2 p.1 = max (S 0 p.1) (S 1 p.1)}
    have hM_meas : MeasurableSet M :=
      measurableSet_eq_fun (measurable_score_eval hS_meas measurable_fst measurable_snd)
        (((hS_meas 0).comp measurable_fst).max ((hS_meas 1).comp measurable_fst))
    have hid := (h_ident k ⟨0, Nat.add_pos_right n hm⟩).measure_mem_eq hM_meas
    change μ.real ((fun ω ↦ (X ω k, Y ω k)) ⁻¹' M) = p₀
    rw [Measure.real, hid, ← Measure.real]
    exact hp₀
  let Ntest : Ω → ℝ := fun ω ↦
    ∑ i : Fin m, if IsNonMinScore S (X ω (testIdx i)) (Y ω (testIdx i)) then (1 : ℝ) else 0
  let Ncal : Ω → ℕ := fun ω ↦ nonMinCalCount S (X ω) (Y ω)
  have h_sum_eq :
      (fun ω ↦ ∑ i : Fin m,
        (@ite ℝ (IsNonMinScore S (X ω (testIdx i)) (Y ω (testIdx i))) (Classical.propDecidable _)
          (α * ((n + 1 : ℕ) : ℝ) / (((Ncal ω + 1 : ℕ) : ℝ) * (m : ℝ))) 0)) =
      fun ω ↦ (α * ((n + 1 : ℕ) : ℝ) / (m : ℝ)) * (Ntest ω * ((Ncal ω : ℝ) + 1)⁻¹) := by
    ext ω
    simp only [Ntest, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs
    · have h1 : ((Ncal ω + 1 : ℕ) : ℝ) = (Ncal ω : ℝ) + 1 := by push_cast; rfl
      have hne : (Ncal ω : ℝ) + 1 ≠ 0 := by positivity
      have hm0 : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
      rw [h1]
      field_simp [hne, hm0]
    · ring
  rw [h_sum_eq, integral_const_mul]
  let S_cal : Finset (Fin (n + m)) := Finset.univ.image calIdx
  let S_test : Finset (Fin (n + m)) := Finset.univ.image testIdx
  have hdisj : Disjoint S_cal S_test := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h2
    have hval := congrArg Fin.val hi
    simp only [testIdx_eq, calIdx_eq, Fin.val_natAdd, Fin.val_castAdd] at hval
    omega
  have hXY_meas : ∀ k : Fin (n + m), Measurable fun ω ↦ (X ω k, Y ω k) := fun k ↦
    ((measurable_pi_apply k).comp hX_meas).prodMk ((measurable_pi_apply k).comp hY_meas)
  have hindep_sets := h_indep.indepFun_finset S_test S_cal hdisj.symm hXY_meas
  have hmem_test : ∀ i : Fin m, testIdx i ∈ S_test := fun i ↦
    Finset.mem_image_of_mem testIdx (Finset.mem_univ i)
  have hmem_cal : ∀ j : Fin n, calIdx j ∈ S_cal := fun j ↦
    Finset.mem_image_of_mem calIdx (Finset.mem_univ j)
  let f_test : (S_test → 𝒳 × Fin 2) → ℝ := fun v ↦
    ∑ i : Fin m, if IsNonMinScore S (v ⟨testIdx i, hmem_test i⟩).1
      (v ⟨testIdx i, hmem_test i⟩).2 then (1 : ℝ) else 0
  let f_cal : (S_cal → 𝒳 × Fin 2) → ℝ := fun v ↦
    (((∑ j : Fin n, if IsNonMinScore S (v ⟨calIdx j, hmem_cal j⟩).1
      (v ⟨calIdx j, hmem_cal j⟩).2 then (1 : ℕ) else 0 : ℕ) : ℝ) + 1)⁻¹
  have hf_test_meas : Measurable f_test := Finset.measurable_fun_sum _ fun i _ ↦
    Measurable.ite (measurable_isNonMinScore_fin2 hS_meas
      (measurable_fst.comp (measurable_pi_apply (⟨testIdx i, hmem_test i⟩ : S_test)))
      (measurable_snd.comp (measurable_pi_apply (⟨testIdx i, hmem_test i⟩ : S_test))))
      measurable_const measurable_const
  have hf_cal_meas : Measurable f_cal :=
    ((Measurable.of_discrete (f := fun r : ℕ ↦ ((r : ℝ) + 1)⁻¹)).comp
      (Finset.measurable_fun_sum _ fun j _ ↦ Measurable.ite
        (measurable_isNonMinScore_fin2 hS_meas
          (measurable_fst.comp (measurable_pi_apply (⟨calIdx j, hmem_cal j⟩ : S_cal)))
          (measurable_snd.comp (measurable_pi_apply (⟨calIdx j, hmem_cal j⟩ : S_cal))))
        measurable_const measurable_const))
  have hcomp_test : Ntest = f_test ∘ (fun ω (idx : S_test) ↦ (X ω idx.1, Y ω idx.1)) := rfl
  have hcomp_cal : (fun ω ↦ ((Ncal ω : ℝ) + 1)⁻¹) =
      f_cal ∘ (fun ω (idx : S_cal) ↦ (X ω idx.1, Y ω idx.1)) := by
    funext ω; dsimp only [f_cal, Ncal]; rw [nonMinCalCount_def, Finset.card_filter]; congr 2
  have hindep_rv : IndepFun Ntest (fun ω ↦ ((Ncal ω : ℝ) + 1)⁻¹) μ := by
    rw [hcomp_test, hcomp_cal]; exact hindep_sets.comp hf_test_meas hf_cal_meas
  have hNtest_meas : Measurable Ntest := by
    rw [hcomp_test]; exact hf_test_meas.comp (Measurable.of_eval fun idx ↦ hXY_meas idx.1)
  have hNcal_meas : Measurable fun ω ↦ ((Ncal ω : ℝ) + 1)⁻¹ := by
    rw [hcomp_cal]; exact hf_cal_meas.comp (Measurable.of_eval fun idx ↦ hXY_meas idx.1)
  rw [hindep_rv.integral_fun_mul_eq_mul_integral hNtest_meas.aestronglyMeasurable
    hNcal_meas.aestronglyMeasurable]
  have htest_int : ∫ ω, Ntest ω ∂μ = (m : ℝ) * p₀ := by
    have hms_test : ∀ i : Fin m,
        MeasurableSet {ω | IsNonMinScore S (X ω (testIdx i)) (Y ω (testIdx i))} := fun i ↦
      measurable_isNonMinScore_fin2 hS_meas
        ((measurable_pi_apply (testIdx i)).comp hX_meas)
        ((measurable_pi_apply (testIdx i)).comp hY_meas)
    have hterm : ∀ i : Fin m,
        ∫ ω, {ω | IsNonMinScore S (X ω (testIdx i)) (Y ω (testIdx i))}.indicator
          (fun _ ↦ (1 : ℝ)) ω ∂μ = p₀ := fun i ↦ by
      rw [integral_indicator (hms_test i), setIntegral_const, smul_eq_mul, mul_one,
        hp_k (testIdx i)]
    rw [show Ntest = fun ω ↦ ∑ i : Fin m,
        {ω | IsNonMinScore S (X ω (testIdx i)) (Y ω (testIdx i))}.indicator (fun _ ↦ (1 : ℝ)) ω by
      ext ω; exact Finset.sum_congr rfl fun i _ ↦ by simp [Set.indicator_apply],
      integral_finsetSum Finset.univ fun i _ ↦ (integrable_const (1 : ℝ)).indicator (hms_test i)]
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [htest_int]
  have hp0_nonneg : 0 ≤ p₀ := (hp_k ⟨0, Nat.add_pos_right n hm⟩) ▸ MeasureTheory.measureReal_nonneg
  have hp0_le1 : p₀ ≤ 1 := (hp_k ⟨0, Nat.add_pos_right n hm⟩) ▸ measureReal_le_one
  rcases eq_or_lt_of_le hp0_nonneg with hp0_zero | hp0_pos
  · have hp0' : p₀ = 0 := hp0_zero.symm
    simp [hp0']
  · let p₀_ui : unitInterval := ⟨p₀, hp0_pos.le, hp0_le1⟩
    have hlaw : HasLaw Ncal (ProbabilityTheory.binomial n p₀_ui) μ :=
      hasLaw_nonMinCalCount_binomial hS_meas hX_meas hY_meas h_indep p₀_ui
        fun j ↦ hp_k (calIdx j)
    have hinv_eq : ∫ ω, ((Ncal ω : ℝ) + 1)⁻¹ ∂μ =
        (1 - (1 - p₀) ^ (n + 1)) / (((n : ℝ) + 1) * p₀) :=
      hlaw.integral_inv_add_one hp0_pos
    rw [hinv_eq]
    have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
    have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    have hp0_ne : p₀ ≠ 0 := hp0_pos.ne'
    push_cast
    field_simp [hm_ne, hn1_ne, hp0_ne]

/-- Unconditional upper bound for post-processed `InfoSP` in binary non-trivial classification
(`K = 2`, `ℐ = {C | C.ncard ≤ 1}`): for all `n : ℕ`, `0 < m`, `0 ≤ α < 1`,
`selectiveFCR ≤ α * (1 - (1 - p₀) ^ (n + 1))`. -/
theorem infoSP_binaryClassif_fcr_le {n m : ℕ} (hm : 0 < m)
    {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Fin 2 → 𝒳 → ℝ} (hS_meas : ∀ k : Fin 2, Measurable (S k))
    (hS_sum : ∀ x : 𝒳, S 0 x + S 1 x = 1)
    {X : Ω → Fin (n + m) → 𝒳} {Y : Ω → Fin (n + m) → Fin 2}
    (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (h_indep : iIndepFun (fun k ω ↦ (X ω k, Y ω k)) μ)
    (h_ident : ∀ k l : Fin (n + m),
      IdentDistrib (fun ω ↦ (X ω k, Y ω k)) (fun ω ↦ (X ω l, Y ω l)) μ μ)
    (hinj : HasNoScoreTies S (fun k ω ↦ X ω k) (fun k ω ↦ Y ω k) μ)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {p₀ : ℝ}
    (hp₀ : μ.real {ω | S (Y ω ⟨0, Nat.add_pos_right n hm⟩)
        (X ω ⟨0, Nat.add_pos_right n hm⟩) =
      max (S 0 (X ω ⟨0, Nat.add_pos_right n hm⟩))
        (S 1 (X ω ⟨0, Nat.add_pos_right n hm⟩))} = p₀) :
    selectiveFCR μ
      (fun ω ↦ postProcessClassifFull S (fun i ↦ X ω (testIdx i))
        (infoSPProc {C : Set (Fin 2) | C.ncard ≤ 1}
          (fullCalibP (fun _ ↦ S) (X ω) (Y ω)) α))
      (fun ω i ↦ Y ω (testIdx i)) ≤
      α * (1 - (1 - p₀) ^ (n + 1)) := by
  classical
  rw [infoSP_binaryClassif_fcr_eq_truncated_iid hm hS_meas hS_sum hX_meas hY_meas
    h_indep h_ident hinj hα0 hα1]
  by_cases hnm : 2 ≤ n + m
  · have hint_lhs : Integrable (fun ω ↦ ∑ i : Fin m, zhaoTruncatedTerm S (X ω) (Y ω) α i) μ :=
      integrable_finsetSum Finset.univ fun i _ ↦ Integrable.of_bound
        (measurable_zhaoTruncatedTerm hS_meas hX_meas hY_meas α i).aestronglyMeasurable 1
        (ae_of_all μ fun ω ↦ by
          rw [Real.norm_of_nonneg (zhaoTruncatedTerm_nonneg S (X ω) (Y ω) α i)]
          exact zhaoTruncatedTerm_le_one hm S (X ω) (Y ω) hα0 i)
    have hint_rhs : Integrable (fun ω ↦ ∑ i : Fin m,
        (@ite ℝ (IsNonMinScore S (X ω (testIdx i)) (Y ω (testIdx i))) (Classical.propDecidable _)
          (α * ((n + 1 : ℕ) : ℝ) / (((nonMinCalCount S (X ω) (Y ω) + 1 : ℕ) : ℝ) * (m : ℝ)))
          0)) μ := by
      refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
      have hm1 := measurable_isNonMinScore_fin2 hS_meas
        ((measurable_pi_apply (testIdx i)).comp hX_meas)
        ((measurable_pi_apply (testIdx i)).comp hY_meas)
      have hn' := measurable_nonMinCalCount hS_meas hX_meas hY_meas
      have hmeas : Measurable fun ω ↦
          (@ite ℝ (IsNonMinScore S (X ω (testIdx i)) (Y ω (testIdx i)))
            (Classical.propDecidable _)
            (α * ((n + 1 : ℕ) : ℝ) / (((nonMinCalCount S (X ω) (Y ω) + 1 : ℕ) : ℝ) * (m : ℝ)))
            0) :=
        Measurable.ite hm1
          (measurable_const.div (((Measurable.of_discrete (f := fun r : ℕ ↦
            ((r + 1 : ℕ) : ℝ))).comp hn').mul measurable_const))
          measurable_const
      refine Integrable.of_bound hmeas.aestronglyMeasurable (α * ((n + 1 : ℕ) : ℝ) / (m : ℝ))
        (ae_of_all μ fun ω ↦ ?_)
      have h0 : 0 ≤ @ite ℝ (IsNonMinScore S (X ω (testIdx i)) (Y ω (testIdx i)))
          (Classical.propDecidable _)
          (α * ((n + 1 : ℕ) : ℝ) / (((nonMinCalCount S (X ω) (Y ω) + 1 : ℕ) : ℝ) * (m : ℝ)))
          0 := by split_ifs <;> positivity
      rw [Real.norm_of_nonneg h0]
      split_ifs
      · rw [div_mul_eq_div_div, div_right_comm]
        exact div_le_self (by positivity) (by exact_mod_cast Nat.succ_pos _)
      · positivity
    have hpt : ∀ ω, (∑ i : Fin m, zhaoTruncatedTerm S (X ω) (Y ω) α i) ≤
        ∑ i : Fin m,
          @ite ℝ (IsNonMinScore S (X ω (testIdx i)) (Y ω (testIdx i))) (Classical.propDecidable _)
            (α * ((n + 1 : ℕ) : ℝ) / (((nonMinCalCount S (X ω) (Y ω) + 1 : ℕ) : ℝ) * (m : ℝ)))
            0 := fun ω ↦ Finset.sum_le_sum fun i _ ↦ by
      rw [zhaoTruncatedTerm_def]
      split_ifs
      · have hK_pos : (0 : ℝ) < (zhaoLeaveOneOutCount S (X ω) (Y ω) α i : ℝ) := by
          exact_mod_cast one_le_zhaoLeaveOneOutCount hm S (X ω) (Y ω) hα0 i
        have hn'_pos : (0 : ℝ) < ((nonMinCalCount S (X ω) (Y ω) + 1 : ℕ) : ℝ) := by positivity
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
        have hmin_le : ((min (Nat.floor (((n + 1 : ℕ) : ℝ) * α *
            (zhaoLeaveOneOutCount S (X ω) (Y ω) α i : ℝ) / (m : ℝ)))
            (nonMinCalCount S (X ω) (Y ω) + 1) : ℕ) : ℝ) ≤
            ((n + 1 : ℕ) : ℝ) * α * (zhaoLeaveOneOutCount S (X ω) (Y ω) α i : ℝ) / (m : ℝ) :=
          (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (by positivity))
        calc ((min _ _ : ℕ) : ℝ) / (((nonMinCalCount S (X ω) (Y ω) + 1 : ℕ) : ℝ) *
              (zhaoLeaveOneOutCount S (X ω) (Y ω) α i : ℝ))
            ≤ (((n + 1 : ℕ) : ℝ) * α * (zhaoLeaveOneOutCount S (X ω) (Y ω) α i : ℝ) / (m : ℝ)) /
                (((nonMinCalCount S (X ω) (Y ω) + 1 : ℕ) : ℝ) *
                  (zhaoLeaveOneOutCount S (X ω) (Y ω) α i : ℝ)) :=
              div_le_div_of_nonneg_right hmin_le (by positivity)
          _ = α * ((n + 1 : ℕ) : ℝ) /
              (((nonMinCalCount S (X ω) (Y ω) + 1 : ℕ) : ℝ) * (m : ℝ)) := by
              field_simp [hK_pos.ne', hn'_pos.ne', hm_pos.ne']
      · exact le_rfl
    exact (integral_mono hint_lhs hint_rhs hpt).trans_eq
      (integral_iid_nonMinRatio_eq hm hS_meas hS_sum hX_meas hY_meas h_indep h_ident hinj hnm hp₀)
  · have hn0 : n = 0 := by omega
    have hm1 : m = 1 := by omega
    subst hn0 hm1
    simp_rw [sum_zhaoTruncatedTerm_eq_zero_of_zero_one S _ _ hα0 hα1, integral_zero]
    have hp0_nonneg : 0 ≤ p₀ := hp₀ ▸ MeasureTheory.measureReal_nonneg
    rw [show (1 - p₀) ^ (0 + 1) = 1 - p₀ by ring]
    linarith [mul_nonneg hα0 hp0_nonneg]

/-- General repaired exact equality for `InfoSP` in binary non-trivial classification: if
`((n + 1 : ℕ) : ℝ) * α / (m : ℝ) = k` for `k : ℕ` and a.s. on
`{IsNonMinScore S (X_{n+i}) (Y_{n+i})}` we have
`k * zhaoLeaveOneOutCount S X Y α i ≤ nonMinCalCount S X Y + 1`, then
`selectiveFCR = α * (1 - (1 - p₀) ^ (n + 1))`. -/
theorem infoSP_binaryClassif_fcr_eq_of_ae_le {n m : ℕ} (hm : 0 < m)
    {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Fin 2 → 𝒳 → ℝ} (hS_meas : ∀ k : Fin 2, Measurable (S k))
    (hS_sum : ∀ x : 𝒳, S 0 x + S 1 x = 1)
    {X : Ω → Fin (n + m) → 𝒳} {Y : Ω → Fin (n + m) → Fin 2}
    (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (h_indep : iIndepFun (fun k ω ↦ (X ω k, Y ω k)) μ)
    (h_ident : ∀ k l : Fin (n + m),
      IdentDistrib (fun ω ↦ (X ω k, Y ω k)) (fun ω ↦ (X ω l, Y ω l)) μ μ)
    (hinj : HasNoScoreTies S (fun k ω ↦ X ω k) (fun k ω ↦ Y ω k) μ)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {k : ℕ}
    (hk_int : ((n + 1 : ℕ) : ℝ) * α / (m : ℝ) = k)
    (hk_le : ∀ᵐ ω ∂μ, ∀ i : Fin m,
      IsNonMinScore S (X ω (testIdx i)) (Y ω (testIdx i)) →
        k * zhaoLeaveOneOutCount S (X ω) (Y ω) α i ≤ nonMinCalCount S (X ω) (Y ω) + 1)
    {p₀ : ℝ}
    (hp₀ : μ.real {ω | S (Y ω ⟨0, Nat.add_pos_right n hm⟩)
        (X ω ⟨0, Nat.add_pos_right n hm⟩) =
      max (S 0 (X ω ⟨0, Nat.add_pos_right n hm⟩))
        (S 1 (X ω ⟨0, Nat.add_pos_right n hm⟩))} = p₀) :
    selectiveFCR μ
      (fun ω ↦ postProcessClassifFull S (fun i ↦ X ω (testIdx i))
        (infoSPProc {C : Set (Fin 2) | C.ncard ≤ 1}
          (fullCalibP (fun _ ↦ S) (X ω) (Y ω)) α))
      (fun ω i ↦ Y ω (testIdx i)) =
      α * (1 - (1 - p₀) ^ (n + 1)) := by
  classical
  rw [infoSP_binaryClassif_fcr_eq_truncated_iid hm hS_meas hS_sum hX_meas hY_meas
    h_indep h_ident hinj hα0 hα1]
  by_cases hnm : 2 ≤ n + m
  · have h_ae_eq :
        (fun ω ↦ ∑ i : Fin m, zhaoTruncatedTerm S (X ω) (Y ω) α i) =ᵐ[μ]
        fun ω ↦ ∑ i : Fin m,
          @ite ℝ (IsNonMinScore S (X ω (testIdx i)) (Y ω (testIdx i))) (Classical.propDecidable _)
            (α * ((n + 1 : ℕ) : ℝ) / (((nonMinCalCount S (X ω) (Y ω) + 1 : ℕ) : ℝ) * (m : ℝ)))
            0 := by
      filter_upwards [hk_le] with ω hω
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [zhaoTruncatedTerm_def]
      by_cases hnm_i : IsNonMinScore S (X ω (testIdx i)) (Y ω (testIdx i))
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hnm_i h,
          ite_eq_left_iff.mpr fun h ↦ absurd hnm_i h]
        have hmul_eq : ((n + 1 : ℕ) : ℝ) * α *
            (zhaoLeaveOneOutCount S (X ω) (Y ω) α i : ℝ) / (m : ℝ) =
            ((k * zhaoLeaveOneOutCount S (X ω) (Y ω) α i : ℕ) : ℝ) := by
          have hk' : ((n : ℝ) + 1) * α / (m : ℝ) = (k : ℝ) := by exact_mod_cast hk_int
          push_cast
          rw [← hk']
          ring
        have hfl_eq : Nat.floor (((n + 1 : ℕ) : ℝ) * α *
            (zhaoLeaveOneOutCount S (X ω) (Y ω) α i : ℝ) / (m : ℝ)) =
            k * zhaoLeaveOneOutCount S (X ω) (Y ω) α i := by
          rw [hmul_eq, Nat.floor_natCast]
        rw [hfl_eq, min_eq_left (hω i hnm_i)]
        have hK_ne : (zhaoLeaveOneOutCount S (X ω) (Y ω) α i : ℝ) ≠ 0 :=
          (Nat.cast_pos.mpr (one_le_zhaoLeaveOneOutCount hm S (X ω) (Y ω) hα0 i)).ne'
        have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
        have hn'_ne : ((nonMinCalCount S (X ω) (Y ω) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hmul_k : α * ((n + 1 : ℕ) : ℝ) / (m : ℝ) = (k : ℝ) := by rw [← hk_int]; ring
        rw [Nat.cast_mul, ← hmul_k]
        field_simp [hK_ne, hm_ne, hn'_ne]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnm_i,
          ite_eq_right_iff.mpr fun h ↦ absurd h hnm_i]
    rw [integral_congr_ae h_ae_eq]
    exact integral_iid_nonMinRatio_eq hm hS_meas hS_sum hX_meas hY_meas h_indep h_ident hinj hnm hp₀
  · have hn0 : n = 0 := by omega
    have hm1 : m = 1 := by omega
    subst hn0 hm1
    have hα_eq0 : α = 0 := by
      have hk0 : k = 0 := Nat.lt_one_iff.mp (Nat.cast_lt.mp (by
        rw [← hk_int]; norm_num; exact hα1 : (k : ℝ) < (1 : ℕ)))
      rw [hk0] at hk_int; simpa using hk_int
    subst hα_eq0
    simp_rw [sum_zhaoTruncatedTerm_eq_zero_of_zero_one S _ _ le_rfl zero_lt_one, integral_zero]
    simp

/-- Exact FCR equality for post-processed binary non-trivial `InfoSP` in the i.i.d. model when
`((n + 1 : ℕ) : ℝ) * α / (m : ℝ)` is an integer and `((n + 1 : ℕ) : ℝ) * α ≤ 1` (i.e., `α = 0` or
`m = 1` with `(n + 1) * α = 1`). -/
theorem infoSP_binaryClassif_fcr_eq_of_mul_le_one {n m : ℕ} (hm : 0 < m)
    {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Fin 2 → 𝒳 → ℝ} (hS_meas : ∀ k : Fin 2, Measurable (S k))
    (hS_sum : ∀ x : 𝒳, S 0 x + S 1 x = 1)
    {X : Ω → Fin (n + m) → 𝒳} {Y : Ω → Fin (n + m) → Fin 2}
    (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (h_indep : iIndepFun (fun k ω ↦ (X ω k, Y ω k)) μ)
    (h_ident : ∀ k l : Fin (n + m),
      IdentDistrib (fun ω ↦ (X ω k, Y ω k)) (fun ω ↦ (X ω l, Y ω l)) μ μ)
    (hinj : HasNoScoreTies S (fun k ω ↦ X ω k) (fun k ω ↦ Y ω k) μ)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (h_int : ∃ k : ℤ, ((n + 1 : ℕ) : ℝ) * α / (m : ℝ) = k)
    (h_le_one : ((n + 1 : ℕ) : ℝ) * α ≤ 1)
    {p₀ : ℝ}
    (hp₀ : μ.real {ω | S (Y ω ⟨0, Nat.add_pos_right n hm⟩)
        (X ω ⟨0, Nat.add_pos_right n hm⟩) =
      max (S 0 (X ω ⟨0, Nat.add_pos_right n hm⟩))
        (S 1 (X ω ⟨0, Nat.add_pos_right n hm⟩))} = p₀) :
    selectiveFCR μ
      (fun ω ↦ postProcessClassifFull S (fun i ↦ X ω (testIdx i))
        (infoSPProc {C : Set (Fin 2) | C.ncard ≤ 1}
          (fullCalibP (fun _ ↦ S) (X ω) (Y ω)) α))
      (fun ω i ↦ Y ω (testIdx i)) =
      α * (1 - (1 - p₀) ^ (n + 1)) := by
  obtain ⟨k, hk⟩ := h_int
  have hk_nn : 0 ≤ k := by
    have : (0 : ℝ) ≤ k := hk ▸ div_nonneg (mul_nonneg (Nat.cast_nonneg _) hα0) (Nat.cast_nonneg _)
    exact_mod_cast this
  lift k to ℕ using hk_nn
  have hk' : ((n + 1 : ℕ) : ℝ) * α / (m : ℝ) = (k : ℝ) := by simpa using hk
  have hk_le : ∀ ω (i : Fin m),
      k * zhaoLeaveOneOutCount S (X ω) (Y ω) α i ≤ nonMinCalCount S (X ω) (Y ω) + 1 := by
    intro ω i
    have hK_le : zhaoLeaveOneOutCount S (X ω) (Y ω) α i ≤ m :=
      zhaoLeaveOneOutCount_le S (X ω) (Y ω) α i
    have hmk_le1 : k * m ≤ 1 := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have hreal : ((k * m : ℕ) : ℝ) ≤ 1 := by
        push_cast; rw [← hk', div_mul_cancel₀ _ hm_pos.ne']; exact h_le_one
      exact_mod_cast hreal
    have hmul : k * zhaoLeaveOneOutCount S (X ω) (Y ω) α i ≤ k * m := Nat.mul_le_mul_left k hK_le
    omega
  exact infoSP_binaryClassif_fcr_eq_of_ae_le hm hS_meas hS_sum hX_meas hY_meas h_indep h_ident
    hinj hα0 hα1 hk' (ae_of_all μ fun ω i _ ↦ hk_le ω i) hp₀

/-- Exact FCR equality for post-processed binary non-trivial `InfoSP` in the i.i.d. model when
`((n + 1 : ℕ) : ℝ) * α / (m : ℝ)` is an integer and `p₀ = 1` (since `n' = n` a.s. and `α < 1`). -/
theorem infoSP_binaryClassif_fcr_eq_of_prob_eq_one {n m : ℕ} (hm : 0 < m)
    {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Fin 2 → 𝒳 → ℝ} (hS_meas : ∀ k : Fin 2, Measurable (S k))
    (hS_sum : ∀ x : 𝒳, S 0 x + S 1 x = 1)
    {X : Ω → Fin (n + m) → 𝒳} {Y : Ω → Fin (n + m) → Fin 2}
    (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (h_indep : iIndepFun (fun k ω ↦ (X ω k, Y ω k)) μ)
    (h_ident : ∀ k l : Fin (n + m),
      IdentDistrib (fun ω ↦ (X ω k, Y ω k)) (fun ω ↦ (X ω l, Y ω l)) μ μ)
    (hinj : HasNoScoreTies S (fun k ω ↦ X ω k) (fun k ω ↦ Y ω k) μ)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (h_int : ∃ k : ℤ, ((n + 1 : ℕ) : ℝ) * α / (m : ℝ) = k)
    (hp₀ : μ.real {ω | S (Y ω ⟨0, Nat.add_pos_right n hm⟩)
        (X ω ⟨0, Nat.add_pos_right n hm⟩) =
      max (S 0 (X ω ⟨0, Nat.add_pos_right n hm⟩))
        (S 1 (X ω ⟨0, Nat.add_pos_right n hm⟩))} = 1) :
    selectiveFCR μ
      (fun ω ↦ postProcessClassifFull S (fun i ↦ X ω (testIdx i))
        (infoSPProc {C : Set (Fin 2) | C.ncard ≤ 1}
          (fullCalibP (fun _ ↦ S) (X ω) (Y ω)) α))
      (fun ω i ↦ Y ω (testIdx i)) =
      α * (1 - (1 - (1 : ℝ)) ^ (n + 1)) := by
  classical
  obtain ⟨k, hk⟩ := h_int
  have hk_nn : 0 ≤ k := by
    have : (0 : ℝ) ≤ k := hk ▸ div_nonneg (mul_nonneg (Nat.cast_nonneg _) hα0) (Nat.cast_nonneg _)
    exact_mod_cast this
  lift k to ℕ using hk_nn
  have hk' : ((n + 1 : ℕ) : ℝ) * α / (m : ℝ) = (k : ℝ) := by simpa using hk
  by_cases hnm : 2 ≤ n + m
  · have h_ne := ae_binaryScore_zero_ne_one_of_hasNoScoreTies hnm hS_meas hS_sum h_indep h_ident
      hinj
    let M : Set (𝒳 × Fin 2) := {p | S p.2 p.1 = max (S 0 p.1) (S 1 p.1)}
    have hM_meas : MeasurableSet M :=
      measurableSet_eq_fun (measurable_score_eval hS_meas measurable_fst measurable_snd)
        (((hS_meas 0).comp measurable_fst).max ((hS_meas 1).comp measurable_fst))
    have h_ae_all : ∀ᵐ ω ∂μ, ∀ j : Fin n, IsNonMinScore S (X ω (calIdx j)) (Y ω (calIdx j)) := by
      rw [ae_all_iff]
      intro j
      have hid := (h_ident (calIdx j) ⟨0, Nat.add_pos_right n hm⟩).measure_mem_eq hM_meas
      have hreal1 : μ.real {ω | S (Y ω (calIdx j)) (X ω (calIdx j)) =
          max (S 0 (X ω (calIdx j))) (S 1 (X ω (calIdx j)))} = 1 := by
        change μ.real ((fun ω ↦ (X ω (calIdx j), Y ω (calIdx j))) ⁻¹' M) = 1
        rw [Measure.real, hid, ← Measure.real]
        exact hp₀
      have hprob1 : μ {ω | S (Y ω (calIdx j)) (X ω (calIdx j)) =
          max (S 0 (X ω (calIdx j))) (S 1 (X ω (calIdx j)))} = 1 := by
        rw [← ENNReal.ofReal_one, ← hreal1, Measure.real,
          ENNReal.ofReal_toReal (measure_ne_top _ _)]
      have hmeas_j : MeasurableSet {ω | S (Y ω (calIdx j)) (X ω (calIdx j)) =
          max (S 0 (X ω (calIdx j))) (S 1 (X ω (calIdx j)))} :=
        hM_meas.preimage (((measurable_pi_apply (calIdx j)).comp hX_meas).prodMk
          ((measurable_pi_apply (calIdx j)).comp hY_meas))
      have h_ae_max : ∀ᵐ ω ∂μ, S (Y ω (calIdx j)) (X ω (calIdx j)) =
          max (S 0 (X ω (calIdx j))) (S 1 (X ω (calIdx j))) := by
        rw [ae_iff]
        exact (prob_compl_eq_zero_iff hmeas_j).mpr hprob1
      filter_upwards [h_ae_max, h_ne] with ω hmax hne_ω
      exact (isNonMinScore_fin2_iff_eq_max S (hne_ω (calIdx j)) (Y ω (calIdx j))).mpr hmax
    have hk_le_ae : ∀ᵐ ω ∂μ, ∀ i : Fin m,
        IsNonMinScore S (X ω (testIdx i)) (Y ω (testIdx i)) →
          k * zhaoLeaveOneOutCount S (X ω) (Y ω) α i ≤ nonMinCalCount S (X ω) (Y ω) + 1 := by
      filter_upwards [h_ae_all] with ω hω i _
      have hn'_eq : nonMinCalCount S (X ω) (Y ω) = n := by
        rw [nonMinCalCount_def, Finset.filter_true_of_mem fun j _ ↦ hω j,
          Finset.card_univ, Fintype.card_fin]
      have hK_le : zhaoLeaveOneOutCount S (X ω) (Y ω) α i ≤ m :=
        zhaoLeaveOneOutCount_le S (X ω) (Y ω) α i
      have hkm_lt : k * m < n + 1 := by
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
        have hreal : ((k * m : ℕ) : ℝ) < ((n + 1 : ℕ) : ℝ) := by
          push_cast; rw [← hk', div_mul_cancel₀ _ hm_pos.ne']
          have hmul_lt : ((n + 1 : ℕ) : ℝ) * α < ((n + 1 : ℕ) : ℝ) * 1 :=
            mul_lt_mul_of_pos_left hα1 (by positivity)
          push_cast at hmul_lt ⊢; linarith
        exact_mod_cast hreal
      have hmul : k * zhaoLeaveOneOutCount S (X ω) (Y ω) α i ≤ k * m := Nat.mul_le_mul_left k hK_le
      rw [hn'_eq]; omega
    exact infoSP_binaryClassif_fcr_eq_of_ae_le hm hS_meas hS_sum hX_meas hY_meas h_indep h_ident
      hinj hα0 hα1 hk' hk_le_ae hp₀
  · have hn0 : n = 0 := by omega
    have hm1 : m = 1 := by omega
    subst hn0 hm1
    have hα_eq0 : α = 0 := by
      have hk0 : k = 0 := Nat.lt_one_iff.mp (Nat.cast_lt.mp (by
        rw [← hk']; norm_num; exact hα1 : (k : ℝ) < (1 : ℕ)))
      rw [hk0] at hk'; simpa using hk'
    subst hα_eq0
    exact infoSP_binaryClassif_fcr_eq_of_mul_le_one hm hS_meas hS_sum hX_meas hY_meas h_indep
      h_ident hinj le_rfl zero_lt_one ⟨0, by simp⟩ (by norm_num) hp₀

end UpperBoundAndRepairedEquality

end Papers.arxiv_2403_12295
