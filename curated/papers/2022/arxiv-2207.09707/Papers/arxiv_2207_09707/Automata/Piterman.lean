module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodica Condurache, Catalin Dima, Madalina
   Jitaru, Youssouf Oualhadj, Nicolas Troquard, "Careful Autonomous Agents in Environments With
   Multiple Common Resources", arXiv:2207.09707, https://arxiv.org/abs/2207.09707, DOI:
   https://doi.org/10.4204/EPTCS.362.3. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09707.Automata.PitermanDefs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Push

/-!
# Piterman Compact Safra Tree Determinization: Correctness and Cardinality Bound

Proves full soundness and completeness of Piterman's compact Safra tree determinization
(`piterman_accepts_iff`), together with the explicit state-space cardinality bound
(`nodup_length_le_pitTreeCardBound`) on well-formed Piterman trees.

## Main definitions

* `Papers.arxiv_2207_09707.pitTreeCardBound`: explicit upper bound
  `(q + 1) * (2 ^ q * (q + 1)) ^ q` on the number of well-formed Piterman trees on `q` states.

## Main results

* `Papers.arxiv_2207_09707.nodup_length_le_pitTreeCardBound`: every duplicate-free list of
  well-formed Piterman trees on `q` states has length at most `pitTreeCardBound q`.
* `Papers.arxiv_2207_09707.piterman_sound`: min-even parity acceptance of `pitPrio A w`
  implies `A.Accepts w`.
* `Papers.arxiv_2207_09707.piterman_complete`: `A.Accepts w` implies min-even parity
  acceptance of `pitPrio A w`.
* `Papers.arxiv_2207_09707.piterman_accepts_iff`: `ParityAccepts (pitPrio A w) ↔ A.Accepts w`.

## References

* N. Piterman, *From Nondeterministic Büchi and Streett Automata to Deterministic Parity
  Automata*, Logical Methods in Computer Science 3(3:5):1–21, 2007.
* R. Condurache, C. Dima, M. Jitaru, Y. Oualhadj, N. Troquard, *Careful Autonomous Agents in
  Environments With Multiple Common Resources*, AREA 2022, EPTCS 362, pp. 17–28,
  `arXiv:2207.09707`, DOI `10.4204/EPTCS.362.3`.
-/

public section

namespace Papers.arxiv_2207_09707

/-! ### Explicit Finite Cardinality Bound on Well-Formed Piterman Trees -/

/-- Upper bound `(q + 1) * (2 ^ q * (q + 1)) ^ q` on the number of well-formed Piterman trees
for a `q`-state NBA. -/
def pitTreeCardBound (q : ℕ) : ℕ :=
  (q + 1) * (2 ^ q * (q + 1)) ^ q

theorem pitTreeCardBound_eq (q : ℕ) : pitTreeCardBound q = (q + 1) * (2 ^ q * (q + 1)) ^ q := by
  rfl

/-- Every duplicate-free list of well-formed Piterman trees on `q` states has length at most
`pitTreeCardBound q`. -/
theorem nodup_length_le_pitTreeCardBound {q : ℕ} {L : List PitTree}
    (hnodup : L.Nodup) (hwf : ∀ T ∈ L, PitTreeWF q T) :
    L.length ≤ pitTreeCardBound q := by
  classical
  let Code := Fin (q + 1) × (Fin q → (Fin q → Bool) × Option (Fin q))
  let enc : PitTree → Code := fun T =>
    (⟨min T.length q, by omega⟩, fun i =>
      if hi : i.val < T.length then
        (fun s => (T[i.val]).1.getD s.val false,
         match (T[i.val]).2 with
         | none => none
         | some p => if hp : p < q then some ⟨p, hp⟩ else none)
      else (fun _ => false, none))
  have hinj : ∀ T₁ ∈ L, ∀ T₂ ∈ L, enc T₁ = enc T₂ → T₁ = T₂ := by
    intro T₁ h1 T₂ h2 heq
    have hw1 := (pitTreeWF_iff q T₁).mp (hwf T₁ h1)
    have hw2 := (pitTreeWF_iff q T₂).mp (hwf T₂ h2)
    have hl1 := pitTreeWF_length_le (hwf T₁ h1)
    have hl2 := pitTreeWF_length_le (hwf T₂ h2)
    have hlen_eq : T₁.length = T₂.length := by
      have hf := congrArg (fun c : Code => c.1.val) heq
      dsimp only [enc] at hf
      omega
    apply List.ext_getElem hlen_eq
    intro j hj1 hj2
    have hjq : j < q := lt_of_lt_of_le hj1 hl1
    have hnode := congrArg (fun c : Code => c.2 ⟨j, hjq⟩) heq
    dsimp only [enc] at hnode
    simp only [hj1, hj2, ↓reduceDIte] at hnode
    have hlbl_eq : (T₁[j]).1 = (T₂[j]).1 := by
      have hll1 := (hw1 j hj1).1
      have hll2 := (hw2 j hj2).1
      apply List.ext_getElem (hll1.trans hll2.symm)
      intro s hs1 hs2
      have hs := congrFun (congrArg Prod.fst hnode) ⟨s, by omega⟩
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs1,
        List.getElem?_eq_getElem hs2, Option.getD_some] at hs
      exact hs
    have hpar_eq : (T₁[j]).2 = (T₂[j]).2 := by
      have hp := congrArg Prod.snd hnode
      cases hp1 : (T₁[j]).2 with
      | none =>
        cases hp2 : (T₂[j]).2 with
        | none => rfl
        | some p2 =>
          rw [hp1, hp2] at hp
          have hp2q : p2 < q := lt_trans ((hw2 j hj2).2.2.2.1 p2 hp2).1 hjq
          simp [hp2q] at hp
      | some p1 =>
        cases hp2 : (T₂[j]).2 with
        | none =>
          rw [hp1, hp2] at hp
          have hp1q : p1 < q := lt_trans ((hw1 j hj1).2.2.2.1 p1 hp1).1 hjq
          simp [hp1q] at hp
        | some p2 =>
          rw [hp1, hp2] at hp
          have hp1q : p1 < q := lt_trans ((hw1 j hj1).2.2.2.1 p1 hp1).1 hjq
          have hp2q : p2 < q := lt_trans ((hw2 j hj2).2.2.2.1 p2 hp2).1 hjq
          simp only [hp1q, hp2q, ↓reduceDIte, Option.some.injEq, Fin.mk.injEq] at hp
          rw [hp]
    exact Prod.ext hlbl_eq hpar_eq
  have hnodup_map : (L.map enc).Nodup := by
    rw [List.nodup_map_iff_inj_on hnodup]
    exact hinj
  have hle_card : (L.map enc).length ≤ Fintype.card Code := by
    have hsub : (L.map enc).toFinset ⊆ Finset.univ := Finset.subset_univ _
    have hc := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnodup_map] at hc
    exact hc
  rw [List.length_map] at hle_card
  have hcode_card : Fintype.card Code = pitTreeCardBound q := by
    simp [Code, pitTreeCardBound, Fintype.card_prod, Fintype.card_option,
      Fintype.card_fin, Fintype.card_bool]
  omega

/-! ### One-Step Structural Helpers on `pitMerged` and `pitStep` -/

private theorem pitMerged_props {α : Type*} (A : FinNBA α) {T : PitTree}
    (hwf : PitTreeWF A.numStates T) (a : α) :
    let br := pitBranched A T a
    let merged := pitMerged A T a
    merged.length = 2 * T.length ∧
    (∀ j (hj : j < merged.length) (hj' : j < br.length),
      (merged[j]'hj).1.length = A.numStates ∧
      (merged[j]'hj).2 = (br[j]'hj').2) ∧
    (∀ j (hj : j < merged.length) p, (merged[j]'hj).2 = some p → p < j) ∧
    (∀ j (hj : j < merged.length), j = 0 ↔ (merged[j]'hj).2 = none) ∧
    (∀ j (hj : j < merged.length) (hj' : j < br.length) s,
      memBoolSet (merged[j]'hj).1 s = true ↔
        memBoolSet (br[j]'hj').1 s = true ∧
        (∀ p, (merged[j]'hj).2 = some p →
          memBoolSet (merged.getD p (emptyBoolSet A.numStates, none)).1 s = true) ∧
        (∀ k (hk : k < j), (merged[k]'(lt_trans hk hj)).2 = (merged[j]'hj).2 →
          memBoolSet (merged[k]'(lt_trans hk hj)).1 s = false)) := by
  have hwf' := (pitTreeWF_iff A.numStates T).mp hwf
  set br := pitBranched A T a
  have hbr_len : br.length = 2 * T.length := pitBranched_length A T a
  have hbr_lbl : ∀ j (hj : j < br.length), (br[j]).1.length = A.numStates := by
    intro j hj
    by_cases hlt : j < T.length
    · rw [pitBranched_getElem_lt A T a hlt]; exact nbaImgSet_length A _ a
    · have hi : j - T.length < T.length := by omega
      have hget := pitBranched_getElem_add A T a hi
      have heq : br[j]'hj = br[T.length + (j - T.length)]'(by rw [hbr_len]; omega) := by
        congr 1; omega
      rw [heq, hget]
      exact interBoolSet_length (nbaImgSet_length A _ a) (nbaAcceptSet_length A)
  have hbr_par : ∀ j (hj : j < br.length) p, (br[j]).2 = some p → p < j := by
    intro j hj p hp
    by_cases hlt : j < T.length
    · rw [pitBranched_getElem_lt A T a hlt] at hp
      exact ((hwf' j hlt).2.2.2.1 p hp).1
    · have hi : j - T.length < T.length := by omega
      have heq : br[j]'hj = br[T.length + (j - T.length)]'(by rw [hbr_len]; omega) := by
        congr 1; omega
      rw [heq, pitBranched_getElem_add A T a hi] at hp
      simp only [Option.some.injEq] at hp
      omega
  have hbr_root : ∀ j (hj : j < br.length), j = 0 ↔ (br[j]).2 = none := by
    intro j hj
    by_cases hlt : j < T.length
    · rw [pitBranched_getElem_lt A T a hlt]; exact (hwf' j hlt).2.2.1
    · have hi : j - T.length < T.length := by omega
      have heq : br[j]'hj = br[T.length + (j - T.length)]'(by rw [hbr_len]; omega) := by
        congr 1; omega
      rw [heq, pitBranched_getElem_add A T a hi]
      constructor
      · intro h0; omega
      · intro h; cases h
  obtain ⟨hm_len, hm_meta, hm_mem⟩ := pitMerge_spec A.numStates br hbr_lbl hbr_par
  have hm_eq : pitMerged A T a = pitMerge A.numStates br := pitMerged_eq A T a
  have hmlen2 : (pitMerged A T a).length = 2 * T.length := by rw [hm_eq, hm_len, hbr_len]
  have hm_meta' : ∀ j (hj : j < (pitMerged A T a).length) (hj' : j < br.length),
      ((pitMerged A T a)[j]'hj).1.length = A.numStates ∧
      ((pitMerged A T a)[j]'hj).2 = (br[j]'hj').2 := by
    intro j hj hj'
    revert hj
    rw [hm_eq]
    intro hj
    exact hm_meta j hj
  have hm_mem' : ∀ j (hj : j < (pitMerged A T a).length) (hj' : j < br.length) s,
      memBoolSet ((pitMerged A T a)[j]'hj).1 s = true ↔
        memBoolSet (br[j]'hj').1 s = true ∧
        (∀ p, ((pitMerged A T a)[j]'hj).2 = some p →
          memBoolSet ((pitMerged A T a).getD p (emptyBoolSet A.numStates, none)).1 s = true) ∧
        (∀ k (hk : k < j), ((pitMerged A T a)[k]'(lt_trans hk hj)).2 =
            ((pitMerged A T a)[j]'hj).2 →
          memBoolSet ((pitMerged A T a)[k]'(lt_trans hk hj)).1 s = false) := by
    intro j hj hj' s
    revert hj
    rw [hm_eq]
    intro hj
    exact hm_mem j hj s
  refine ⟨hmlen2, hm_meta', fun j hj p hp => ?_, fun j hj => ?_, hm_mem'⟩
  · have hj' : j < br.length := by omega
    rw [(hm_meta' j hj hj').2] at hp
    exact hbr_par j hj' p hp
  · have hj' : j < br.length := by omega
    rw [(hm_meta' j hj hj').2]
    exact hbr_root j hj'

/-- Under `pitStep A T a`, if `(pitStep A T a).2 ≥ 2 * r + 2` and `r < T.length`, then every
index `j ≤ r` survives at its own position `j`, and every `j < r` is non-green. -/
private theorem pitStep_stable_even {α : Type*} (A : FinNBA α) {T : PitTree}
    (hwf : PitTreeWF A.numStates T) (a : α) {r : ℕ} (hr : r < T.length)
    (hprio : 2 * r + 2 ≤ (pitStep A T a).2) :
    (∀ j ≤ r,
      nonEmptyBoolSet ((pitMerged A T a).getD j (emptyBoolSet A.numStates, none)).1 = true ∧
      (pitGreenAncs A.numStates (pitMerged A T a)).getD j false = false ∧
      pitSurvives A.numStates (pitMerged A T a) (pitGreenAncs A.numStates (pitMerged A T a)) j =
        true ∧
      pitNewIdx (pitSurvives A.numStates (pitMerged A T a)
        (pitGreenAncs A.numStates (pitMerged A T a))) j = j ∧
      (j < r → pitIsGreen A.numStates (pitMerged A T a) j = false)) ∧
    ∃ (hr' : r < (pitStep A T a).1.length) (hr_m : r < (pitMerged A T a).length),
      ((pitStep A T a).1[r]'hr').1 = ((pitMerged A T a)[r]'hr_m).1 ∧
      ((pitStep A T a).1[r]'hr').2 =
        ((pitMerged A T a)[r]'hr_m).2.map (pitNewIdx (pitSurvives A.numStates (pitMerged A T a)
          (pitGreenAncs A.numStates (pitMerged A T a)))) := by
  have hTle : T.length ≤ A.numStates := pitTreeWF_length_le hwf
  obtain ⟨hm_len, _, hm_par, _, _⟩ := pitMerged_props A hwf a
  have hga := pitGreenAncs_getD A.numStates (pitMerged A T a) hm_par
  rw [pitStep_snd_eq] at hprio
  set merged := pitMerged A T a
  set gAncs := pitGreenAncs A.numStates merged
  set surv := pitSurvives A.numStates merged gAncs
  have hrem_ge : r < findMinNat T.length A.numStates (fun j =>
      !nonEmptyBoolSet (merged.getD j (emptyBoolSet A.numStates, none)).1) := by
    change 2 * r + 2 ≤ min (2 * findMinNat T.length A.numStates (fun j =>
        !nonEmptyBoolSet (merged.getD j (emptyBoolSet A.numStates, none)).1) + 1) _ at hprio
    omega
  have hgrn_ge : r ≤ findMinNat T.length A.numStates (fun j =>
      surv j && pitIsGreen A.numStates merged j) := by
    change 2 * r + 2 ≤ min _ (2 * findMinNat T.length A.numStates (fun j =>
        surv j && pitIsGreen A.numStates merged j) + 2) at hprio
    omega
  have hne_all : ∀ j ≤ r,
      nonEmptyBoolSet (merged.getD j (emptyBoolSet A.numStates, none)).1 = true := by
    intro j hj
    rcases findMinNat_spec hTle (pred := fun j =>
        !nonEmptyBoolSet (merged.getD j (emptyBoolSet A.numStates, none)).1) with
      ⟨_, hall⟩ | ⟨_, _, hall⟩
    · have := hall j (by omega); simpa using this
    · have := hall j (by omega); simpa using this
  have hngrn_all : ∀ j < r, (surv j && pitIsGreen A.numStates merged j) = false := by
    intro j hj
    rcases findMinNat_spec hTle (pred := fun j => surv j && pitIsGreen A.numStates merged j) with
      ⟨_, hall⟩ | ⟨_, _, hall⟩
    · exact hall j (by omega)
    · exact hall j (by omega)
  have hcore : ∀ j ≤ r, gAncs.getD j false = false ∧ surv j = true ∧
      (j < r → pitIsGreen A.numStates merged j = false) := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hjr
      have hj_m : j < merged.length := by change j < (pitMerged A T a).length; rw [hm_len]; omega
      have hga_j : gAncs.getD j false = false := by
        rw [hga j hj_m]
        cases hp : (merged[j]'hj_m).2 with
        | none => rfl
        | some p =>
          have hplt : p < j := hm_par j hj_m p hp
          obtain ⟨hgap, _, hngp⟩ := ih p hplt (by omega)
          dsimp only
          rw [hngp (by omega), hgap]
          rfl
      have hsurv_j : surv j = true := by
        rw [pitSurvives_iff]
        exact ⟨hne_all j hjr, hga_j⟩
      refine ⟨hga_j, hsurv_j, fun hjlt => ?_⟩
      have hng := hngrn_all j hjlt
      rw [hsurv_j, Bool.true_and] at hng
      exact hng
  have hall : ∀ j ≤ r,
      nonEmptyBoolSet (merged.getD j (emptyBoolSet A.numStates, none)).1 = true ∧
      gAncs.getD j false = false ∧ surv j = true ∧ pitNewIdx surv j = j ∧
      (j < r → pitIsGreen A.numStates merged j = false) := by
    intro j hjr
    obtain ⟨hga_j, hsurv_j, hng_j⟩ := hcore j hjr
    refine ⟨hne_all j hjr, hga_j, hsurv_j, ?_, hng_j⟩
    exact pitNewIdx_eq_self_of_all_surv fun k hk => (hcore k (by omega)).2.1
  refine ⟨hall, ?_⟩
  have hr_m : r < merged.length := by change r < (pitMerged A T a).length; rw [hm_len]; omega
  obtain ⟨_, _, hsurv_r, hni_r, _⟩ := hall r le_rfl
  obtain ⟨hlt, hget⟩ := pitStep_fst_getElem_pitNewIdx A T a hr_m hsurv_r
  have hr' : r < (pitStep A T a).1.length := by rwa [hni_r] at hlt
  refine ⟨hr', hr_m, ?_, ?_⟩
  · have hstep_eq : (pitStep A T a).1[r]'hr' = (pitStep A T a).1[pitNewIdx surv r]'hlt := by
      congr 1; exact hni_r.symm
    rw [hstep_eq, hget]
  · have hstep_eq : (pitStep A T a).1[r]'hr' = (pitStep A T a).1[pitNewIdx surv r]'hlt := by
      congr 1; exact hni_r.symm
    rw [hstep_eq, hget]

/-- Under `pitStep A T a`, if `(pitStep A T a).2 ≥ 2 * e + 1`, then every index `j < min e T.length`
survives at position `j` and is non-green. -/
private theorem pitStep_stable_odd {α : Type*} (A : FinNBA α) {T : PitTree}
    (hwf : PitTreeWF A.numStates T) (a : α) {e : ℕ}
    (hprio : 2 * e + 1 ≤ (pitStep A T a).2) :
    ∀ j, j < e → j < T.length →
      nonEmptyBoolSet ((pitMerged A T a).getD j (emptyBoolSet A.numStates, none)).1 = true ∧
      (pitGreenAncs A.numStates (pitMerged A T a)).getD j false = false ∧
      pitSurvives A.numStates (pitMerged A T a) (pitGreenAncs A.numStates (pitMerged A T a)) j =
        true ∧
      pitIsGreen A.numStates (pitMerged A T a) j = false ∧
      pitNewIdx (pitSurvives A.numStates (pitMerged A T a)
        (pitGreenAncs A.numStates (pitMerged A T a))) j = j ∧
      ∃ (hj' : j < (pitStep A T a).1.length) (hj_m : j < (pitMerged A T a).length),
        ((pitStep A T a).1[j]'hj').1 = ((pitMerged A T a)[j]'hj_m).1 := by
  have hTle : T.length ≤ A.numStates := pitTreeWF_length_le hwf
  obtain ⟨hm_len, _, hm_par, _, _⟩ := pitMerged_props A hwf a
  have hga := pitGreenAncs_getD A.numStates (pitMerged A T a) hm_par
  rw [pitStep_snd_eq] at hprio
  set merged := pitMerged A T a
  set gAncs := pitGreenAncs A.numStates merged
  set surv := pitSurvives A.numStates merged gAncs
  have hrem_ge : e ≤ findMinNat T.length A.numStates (fun j =>
      !nonEmptyBoolSet (merged.getD j (emptyBoolSet A.numStates, none)).1) := by
    change 2 * e + 1 ≤ min (2 * findMinNat T.length A.numStates (fun j =>
        !nonEmptyBoolSet (merged.getD j (emptyBoolSet A.numStates, none)).1) + 1) _ at hprio
    omega
  have hgrn_ge : e ≤ findMinNat T.length A.numStates (fun j =>
      surv j && pitIsGreen A.numStates merged j) := by
    change 2 * e + 1 ≤ min _ (2 * findMinNat T.length A.numStates (fun j =>
        surv j && pitIsGreen A.numStates merged j) + 2) at hprio
    omega
  have hne_all : ∀ j, j < e → j < T.length →
      nonEmptyBoolSet (merged.getD j (emptyBoolSet A.numStates, none)).1 = true := by
    intro j hje hjT
    rcases findMinNat_spec hTle (pred := fun j =>
        !nonEmptyBoolSet (merged.getD j (emptyBoolSet A.numStates, none)).1) with
      ⟨_, hall⟩ | ⟨_, _, hall⟩
    · have := hall j hjT; simpa using this
    · have := hall j (by omega); simpa using this
  have hngrn_all : ∀ j, j < e → j < T.length →
      (surv j && pitIsGreen A.numStates merged j) = false := by
    intro j hje hjT
    rcases findMinNat_spec hTle (pred := fun j => surv j && pitIsGreen A.numStates merged j) with
      ⟨_, hall⟩ | ⟨_, _, hall⟩
    · exact hall j hjT
    · exact hall j (by omega)
  have hcore : ∀ j, j < e → j < T.length →
      gAncs.getD j false = false ∧ surv j = true ∧ pitIsGreen A.numStates merged j = false := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hje hjT
      have hj_m : j < merged.length := by change j < (pitMerged A T a).length; rw [hm_len]; omega
      have hga_j : gAncs.getD j false = false := by
        rw [hga j hj_m]
        cases hp : (merged[j]'hj_m).2 with
        | none => rfl
        | some p =>
          have hplt : p < j := hm_par j hj_m p hp
          obtain ⟨hgap, _, hngp⟩ := ih p hplt (by omega) (by omega)
          dsimp only
          rw [hngp, hgap]
          rfl
      have hsurv_j : surv j = true := by
        rw [pitSurvives_iff]; exact ⟨hne_all j hje hjT, hga_j⟩
      have hng := hngrn_all j hje hjT
      rw [hsurv_j, Bool.true_and] at hng
      exact ⟨hga_j, hsurv_j, hng⟩
  intro j hje hjT
  obtain ⟨hga_j, hsurv_j, hng_j⟩ := hcore j hje hjT
  have hni_j : pitNewIdx surv j = j :=
    pitNewIdx_eq_self_of_all_surv fun k hk => (hcore k (by omega) (by omega)).2.1
  have hj_m : j < merged.length := by change j < (pitMerged A T a).length; rw [hm_len]; omega
  obtain ⟨hlt, hget⟩ := pitStep_fst_getElem_pitNewIdx A T a hj_m hsurv_j
  have hj' : j < (pitStep A T a).1.length := by rwa [hni_j] at hlt
  refine ⟨hne_all j hje hjT, hga_j, hsurv_j, hng_j, hni_j, hj', hj_m, ?_⟩
  have hstep_eq : (pitStep A T a).1[j]'hj' = (pitStep A T a).1[pitNewIdx surv j]'hlt := by
    congr 1; exact hni_j.symm
  rw [hstep_eq, hget]

/-- If `(pitStep A T a).2 = 2 * r + 2`, then `r < T.length` and `r` is surviving and green. -/
private theorem pitStep_prio_eq_even {α : Type*} (A : FinNBA α) {T : PitTree}
    (hwf : PitTreeWF A.numStates T) (a : α) {r : ℕ}
    (hprio : (pitStep A T a).2 = 2 * r + 2) :
    r < T.length ∧
    pitSurvives A.numStates (pitMerged A T a) (pitGreenAncs A.numStates (pitMerged A T a)) r =
      true ∧
    pitIsGreen A.numStates (pitMerged A T a) r = true := by
  have hTle : T.length ≤ A.numStates := pitTreeWF_length_le hwf
  have hlt_q : (pitStep A T a).2 < 2 * A.numStates + 2 := pitStep_prio_lt A T a hTle
  have hrq : r < A.numStates := by omega
  rw [pitStep_snd_eq] at hprio
  set mRem := findMinNat T.length A.numStates fun j =>
    !nonEmptyBoolSet ((pitMerged A T a).getD j (emptyBoolSet A.numStates, none)).1
  set mGrn := findMinNat T.length A.numStates fun j =>
    pitSurvives A.numStates (pitMerged A T a) (pitGreenAncs A.numStates (pitMerged A T a)) j &&
    pitIsGreen A.numStates (pitMerged A T a) j
  have hmGrn_eq : mGrn = r := by omega
  rcases findMinNat_spec hTle (pred := fun j =>
      pitSurvives A.numStates (pitMerged A T a) (pitGreenAncs A.numStates (pitMerged A T a)) j &&
      pitIsGreen A.numStates (pitMerged A T a) j) with ⟨heq, _⟩ | ⟨hlt, htrue, _⟩
  · exfalso; change mGrn = A.numStates at heq; omega
  · change mGrn < T.length at hlt
    change (pitSurvives A.numStates (pitMerged A T a)
      (pitGreenAncs A.numStates (pitMerged A T a)) mGrn &&
      pitIsGreen A.numStates (pitMerged A T a) mGrn) = true at htrue
    rw [hmGrn_eq] at hlt htrue
    rw [Bool.and_eq_true] at htrue
    exact ⟨hlt, htrue.1, htrue.2⟩

/-- If `(pitStep A T a).2 = 2 * e + 1` with `e < A.numStates`, then `e < T.length` and
`merged[e]` is empty (hence does not survive). -/
private theorem pitStep_prio_eq_odd {α : Type*} (A : FinNBA α) {T : PitTree}
    (hwf : PitTreeWF A.numStates T) (a : α) {e : ℕ} (heq : e < A.numStates)
    (hprio : (pitStep A T a).2 = 2 * e + 1) :
    e < T.length ∧
    nonEmptyBoolSet ((pitMerged A T a).getD e (emptyBoolSet A.numStates, none)).1 = false ∧
    pitSurvives A.numStates (pitMerged A T a) (pitGreenAncs A.numStates (pitMerged A T a)) e =
      false := by
  have hTle : T.length ≤ A.numStates := pitTreeWF_length_le hwf
  rw [pitStep_snd_eq] at hprio
  set mRem := findMinNat T.length A.numStates fun j =>
    !nonEmptyBoolSet ((pitMerged A T a).getD j (emptyBoolSet A.numStates, none)).1
  have hmRem_eq : mRem = e := by omega
  rcases findMinNat_spec hTle (pred := fun j =>
      !nonEmptyBoolSet ((pitMerged A T a).getD j (emptyBoolSet A.numStates, none)).1) with
    ⟨hdef, _⟩ | ⟨hlt, htrue, _⟩
  · exfalso; change mRem = A.numStates at hdef; omega
  · change mRem < T.length at hlt
    change (!nonEmptyBoolSet ((pitMerged A T a).getD mRem (emptyBoolSet A.numStates, none)).1) =
      true at htrue
    rw [hmRem_eq] at hlt htrue
    rw [Bool.not_eq_true'] at htrue
    refine ⟨hlt, htrue, ?_⟩
    cases hsurv : pitSurvives A.numStates (pitMerged A T a)
        (pitGreenAncs A.numStates (pitMerged A T a)) e
    · rfl
    · rw [pitSurvives_iff] at hsurv; rw [htrue] at hsurv; cases hsurv.1

/-! ### Soundness (`ParityAccepts (pitPrio A w) → A.Accepts w`) -/

/-- Every state appearing in any node of `pitRun A w t` is reachable from some initial state of `A`
along `w[0 .. t - 1]`. -/
private theorem pitRun_mem_reachable_from_init {α : Type*} (A : FinNBA α) (w : ℕ → α) :
    ∀ t j (hj : j < (pitRun A w t).length) s,
      memBoolSet ((pitRun A w t)[j]'hj).1 s = true →
      ∃ (hs : s < A.numStates) (ρ : ℕ → Fin A.numStates),
        A.init (ρ 0) = true ∧
        (∀ u < t, A.step (ρ u) (w u) (ρ (u + 1)) = true) ∧
        ρ t = ⟨s, hs⟩ := by
  intro t
  induction t with
  | zero =>
    intro j hj s hmem
    simp only [pitRun_zero, pitInit_eq] at hj hmem
    split_ifs at hj hmem with hne
    · have hj0 : j = 0 := by simp at hj; omega
      subst hj0
      simp only [List.getElem_cons_zero] at hmem
      obtain ⟨hs, hinit⟩ := (memBoolSet_nbaInitSet_iff A s).mp hmem
      exact ⟨hs, fun _ => ⟨s, hs⟩, hinit, fun u hu => by omega, rfl⟩
    · simp at hj
  | succ t ih =>
    intro i hi s hmem
    simp only [pitRun_succ] at hi hmem
    set T := pitRun A w t
    have hwf := pitRun_wf A w t
    obtain ⟨j, hj_m, _, _, hget_i⟩ := pitStep_fst_preimage A T (w t) hi
    rw [hget_i] at hmem
    obtain ⟨hm_len, _, _, _, hm_mem⟩ := pitMerged_props A hwf (w t)
    have hm_len' : (pitMerged A T (w t)).length = 2 * T.length := hm_len
    have hj_br : j < (pitBranched A T (w t)).length := by rw [pitBranched_length]; omega
    have hbr_mem : memBoolSet ((pitBranched A T (w t))[j]'hj_br).1 s = true :=
      ((hm_mem j hj_m hj_br s).mp hmem).1
    have hstep_from : ∃ (k : ℕ) (hk : k < T.length) (hs : s < A.numStates) (s' : Fin A.numStates),
        memBoolSet (T[k]'hk).1 s'.val = true ∧ A.step s' (w t) ⟨s, hs⟩ = true := by
      by_cases hlt : j < T.length
      · rw [pitBranched_getElem_lt A T (w t) hlt] at hbr_mem
        obtain ⟨hs, s', hs'm, hst⟩ := (memBoolSet_nbaImgSet_iff A _ (w t) s).mp hbr_mem
        exact ⟨j, hlt, hs, s', hs'm, hst⟩
      · have hk : j - T.length < T.length := by omega
        have heq : (pitBranched A T (w t))[j]'hj_br =
            (pitBranched A T (w t))[T.length + (j - T.length)]'(by
              rw [pitBranched_length]; omega) := by congr 1; omega
        rw [heq, pitBranched_getElem_add A T (w t) hk] at hbr_mem
        rw [memBoolSet_inter (nbaImgSet_length A _ _) (nbaAcceptSet_length A),
          Bool.and_eq_true] at hbr_mem
        obtain ⟨hs, s', hs'm, hst⟩ := (memBoolSet_nbaImgSet_iff A _ (w t) s).mp hbr_mem.1
        exact ⟨j - T.length, hk, hs, s', hs'm, hst⟩
    obtain ⟨k, hk, hs, s', hs'm, hst⟩ := hstep_from
    obtain ⟨hs', ρ, hinit, hsteps, hrend⟩ := ih k hk s'.val hs'm
    refine ⟨hs, fun u => if u ≤ t then ρ u else ⟨s, hs⟩, ?_, ?_, ?_⟩
    · simpa using hinit
    · intro u hu
      by_cases hut : u < t
      · simp only [show u ≤ t by omega, show u + 1 ≤ t by omega, ↓reduceIte]
        exact hsteps u hut
      · have hueq : u = t := by omega
        subst hueq
        simp only [le_rfl, ↓reduceIte, show ¬ (u + 1 ≤ u) by omega]
        rw [hrend]
        exact hst
    · simp only [show ¬ (t + 1 ≤ t) by omega, ↓reduceIte]

/-- Reachability along a stable node `r` across any interval `[t₁, t₂]` where all emitted
priorities are `≥ 2 * r + 2`. -/
private theorem pitRun_stable_node_reachable {α : Type*} (A : FinNBA α) (w : ℕ → α) {r t₁ t₂ : ℕ}
    (hle : t₁ ≤ t₂) (hr₁ : r < (pitRun A w t₁).length)
    (hprio : ∀ t, t₁ ≤ t → t < t₂ → 2 * r + 2 ≤ pitPrio A w t) :
    ∃ hr₂ : r < (pitRun A w t₂).length,
      ∀ s, memBoolSet ((pitRun A w t₂)[r]'hr₂).1 s = true →
        ∃ (hs : s < A.numStates) (s₁ : Fin A.numStates) (ρ : ℕ → Fin A.numStates),
          memBoolSet ((pitRun A w t₁)[r]'hr₁).1 s₁.val = true ∧
          ρ t₁ = s₁ ∧ ρ t₂ = ⟨s, hs⟩ ∧
          ∀ u, t₁ ≤ u → u < t₂ → A.step (ρ u) (w u) (ρ (u + 1)) = true := by
  induction t₂ with
  | zero =>
    have ht1 : t₁ = 0 := by omega
    subst ht1
    refine ⟨hr₁, fun s hmem => ?_⟩
    have hs : s < A.numStates := by
      by_contra hge
      have hlen := ((pitTreeWF_iff _ _).mp (pitRun_wf A w 0) r hr₁).1
      rw [memBoolSet_of_ge (by omega)] at hmem
      cases hmem
    exact ⟨hs, ⟨s, hs⟩, fun _ => ⟨s, hs⟩, hmem, rfl, rfl, fun u h1 h2 => by omega⟩
  | succ t₂ ih =>
    by_cases heq : t₁ = t₂ + 1
    · subst heq
      refine ⟨hr₁, fun s hmem => ?_⟩
      have hs : s < A.numStates := by
        by_contra hge
        have hlen := ((pitTreeWF_iff _ _).mp (pitRun_wf A w (t₂ + 1)) r hr₁).1
        rw [memBoolSet_of_ge (by omega)] at hmem
        cases hmem
      exact ⟨hs, ⟨s, hs⟩, fun _ => ⟨s, hs⟩, hmem, rfl, rfl, fun u h1 h2 => by omega⟩
    · have hle' : t₁ ≤ t₂ := by omega
      obtain ⟨hr₂, hreach⟩ := ih hle' (fun t h1 h2 => hprio t h1 (by omega))
      have hp₂ : 2 * r + 2 ≤ (pitStep A (pitRun A w t₂) (w t₂)).2 := by
        rw [← pitPrio_eq]; exact hprio t₂ hle' (by omega)
      have hwf₂ := pitRun_wf A w t₂
      obtain ⟨_, hr₂', hr₂_m, hlbl_eq, _⟩ := pitStep_stable_even A hwf₂ (w t₂) hr₂ hp₂
      refine ⟨by rw [pitRun_succ]; exact hr₂', fun s hmem => ?_⟩
      simp only [pitRun_succ] at hmem
      rw [hlbl_eq] at hmem
      obtain ⟨hm_len, _, _, _, hm_mem⟩ := pitMerged_props A hwf₂ (w t₂)
      have hr_br : r < (pitBranched A (pitRun A w t₂) (w t₂)).length := by
        rw [pitBranched_length]; omega
      have hbr_mem : memBoolSet ((pitBranched A (pitRun A w t₂) (w t₂))[r]'hr_br).1 s = true :=
        ((hm_mem r hr₂_m hr_br s).mp hmem).1
      rw [pitBranched_getElem_lt A (pitRun A w t₂) (w t₂) hr₂] at hbr_mem
      obtain ⟨hs, s', hs'm, hst⟩ := (memBoolSet_nbaImgSet_iff A _ (w t₂) s).mp hbr_mem
      obtain ⟨_, s₁, ρ, hs₁m, hρ1, hρ2, hsteps⟩ := hreach s'.val hs'm
      refine ⟨hs, s₁, fun u => if u ≤ t₂ then ρ u else ⟨s, hs⟩, hs₁m, ?_, ?_, ?_⟩
      · simp only [hle', ↓reduceIte]; exact hρ1
      · simp only [show ¬ (t₂ + 1 ≤ t₂) by omega, ↓reduceIte]
      · intro u h1 h2
        by_cases hut : u < t₂
        · simp only [show u ≤ t₂ by omega, show u + 1 ≤ t₂ by omega, ↓reduceIte]
          exact hsteps u h1 hut
        · have hueq : u = t₂ := by omega
          rw [hueq]
          simp only [le_rfl, ↓reduceIte, show ¬ (t₂ + 1 ≤ t₂) by omega]
          rw [hρ2]
          exact hst

/-- Between two consecutive green times `a < b` of stable node `r` (with all priorities on `[a, b]`
at least `2 * r + 2`), every state in `T (b + 1)[r]` is reachable from some state in `T (a + 1)[r]`
via a valid NBA path visiting `F` at some time `u ∈ (a + 1, b + 1]`. -/
private theorem pitRun_green_interval_accepting {α : Type*} (A : FinNBA α) (w : ℕ → α)
    {r a b : ℕ} (hab : a < b)
    (hprio : ∀ t, a ≤ t → t ≤ b → 2 * r + 2 ≤ pitPrio A w t)
    (ha_eq : pitPrio A w a = 2 * r + 2) (hb_eq : pitPrio A w b = 2 * r + 2)
    (hra : r < (pitRun A w (a + 1)).length) (hrb : r < (pitRun A w (b + 1)).length) :
    ∀ s, memBoolSet ((pitRun A w (b + 1))[r]'hrb).1 s = true →
      ∃ (hs : s < A.numStates) (s₁ : Fin A.numStates) (ρ : ℕ → Fin A.numStates),
        memBoolSet ((pitRun A w (a + 1))[r]'hra).1 s₁.val = true ∧
        ρ (a + 1) = s₁ ∧ ρ (b + 1) = ⟨s, hs⟩ ∧
        (∀ u, a + 1 ≤ u → u < b + 1 → A.step (ρ u) (w u) (ρ (u + 1)) = true) ∧
        (∃ u, a + 1 < u ∧ u ≤ b + 1 ∧ A.accept (ρ u) = true) := by
  have hwf_a := pitRun_wf A w a
  have ha_eq' : (pitStep A (pitRun A w a) (w a)).2 = 2 * r + 2 := by
    rw [← pitPrio_eq]; exact ha_eq
  obtain ⟨hra0, hsurv_ra, hgrn_ra⟩ := pitStep_prio_eq_even A hwf_a (w a) ha_eq'
  have hno_child_a : ∀ c (hc : c < (pitRun A w (a + 1)).length),
      ((pitRun A w (a + 1))[c]'hc).2 ≠ some r := by
    intro c hc hpar
    simp only [pitRun_succ] at hc hpar
    obtain ⟨j, hj_m, hsurv_j, _, hget_c⟩ := pitStep_fst_preimage A (pitRun A w a) (w a) hc
    rw [hget_c] at hpar
    cases hp : ((pitMerged A (pitRun A w a) (w a))[j]'hj_m).2 with
    | none => rw [hp] at hpar; cases hpar
    | some p =>
      rw [hp] at hpar
      simp only [Option.map_some, Option.some.injEq] at hpar
      have hp_a : 2 * r + 2 ≤ (pitStep A (pitRun A w a) (w a)).2 := by rw [ha_eq']
      obtain ⟨hall_a, _⟩ := pitStep_stable_even A hwf_a (w a) hra0 hp_a
      have hni_r := (hall_a r le_rfl).2.2.2.1
      have hp_eq : p = r := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h1 | h2
        · have hsp := (hall_a p (by omega)).2.2.1
          have := pitNewIdx_lt_of_lt h1 hsp; omega
        · have := pitNewIdx_lt_of_lt h2 hsurv_ra; omega
      subst hp_eq
      have hga := pitGreenAncs_getD A.numStates (pitMerged A (pitRun A w a) (w a))
        (pitMerged_props A hwf_a (w a)).2.2.1 j hj_m
      rw [hp] at hga
      dsimp only at hga
      rw [hgrn_ra, Bool.true_or] at hga
      rw [pitSurvives_iff, hga] at hsurv_j
      cases hsurv_j.2
  have hchild_acc : ∀ t, a + 1 ≤ t → t ≤ b →
      ∀ c (hc : c < (pitRun A w t).length), ((pitRun A w t)[c]'hc).2 = some r →
      ∀ s, memBoolSet ((pitRun A w t)[c]'hc).1 s = true →
        ∃ (hs : s < A.numStates) (s₁ : Fin A.numStates) (ρ : ℕ → Fin A.numStates),
          memBoolSet ((pitRun A w (a + 1))[r]'hra).1 s₁.val = true ∧
          ρ (a + 1) = s₁ ∧ ρ t = ⟨s, hs⟩ ∧
          (∀ u, a + 1 ≤ u → u < t → A.step (ρ u) (w u) (ρ (u + 1)) = true) ∧
          (∃ u, a + 1 < u ∧ u ≤ t ∧ A.accept (ρ u) = true) := by
    intro t
    induction t with
    | zero => intro h; omega
    | succ t ih =>
      intro h1 h2
      by_cases hbase : t + 1 = a + 1
      · rw [hbase]
        intro c hc hpar
        exact (hno_child_a c hc hpar).elim
      · have ht1 : a + 1 ≤ t := by omega
        have ht2 : t ≤ b := by omega
        have hwf_t := pitRun_wf A w t
        obtain ⟨hr_t, hreach_t⟩ := pitRun_stable_node_reachable A w ht1 hra
          (fun u hu1 hu2 => hprio u (by omega) (by omega))
        have hp_t : 2 * r + 2 ≤ (pitStep A (pitRun A w t) (w t)).2 := by
          rw [← pitPrio_eq]; exact hprio t (by omega) (by omega)
        obtain ⟨hall_t, _⟩ := pitStep_stable_even A hwf_t (w t) hr_t hp_t
        obtain ⟨hm_len, hm_meta, _, _, hm_mem⟩ := pitMerged_props A hwf_t (w t)
        intro c hc hpar s hmem
        simp only [pitRun_succ] at hc hpar hmem
        obtain ⟨j, hj_m, _, _, hget_c⟩ := pitStep_fst_preimage A (pitRun A w t) (w t) hc
        rw [hget_c] at hpar hmem
        have hj_par : ((pitMerged A (pitRun A w t) (w t))[j]'hj_m).2 = some r := by
          cases hp : ((pitMerged A (pitRun A w t) (w t))[j]'hj_m).2 with
          | none => rw [hp] at hpar; cases hpar
          | some p =>
            rw [hp] at hpar
            simp only [Option.map_some, Option.some.injEq] at hpar
            have hni_r := (hall_t r le_rfl).2.2.2.1
            have hsurv_r := (hall_t r le_rfl).2.2.1
            have hp_eq : p = r := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have hsp := (hall_t p (by omega)).2.2.1
                have := pitNewIdx_lt_of_lt hlt hsp; omega
              · have := pitNewIdx_lt_of_lt hgt hsurv_r; omega
            rw [hp_eq]
        have hj_br : j < (pitBranched A (pitRun A w t) (w t)).length := by
          rw [pitBranched_length]; omega
        have hbr_mem : memBoolSet ((pitBranched A (pitRun A w t) (w t))[j]'hj_br).1 s = true :=
          ((hm_mem j hj_m hj_br s).mp hmem).1
        have hbr_par : ((pitBranched A (pitRun A w t) (w t))[j]'hj_br).2 = some r := by
          rw [← (hm_meta j hj_m hj_br).2]; exact hj_par
        by_cases hj_lt : j < (pitRun A w t).length
        · rw [pitBranched_getElem_lt A (pitRun A w t) (w t) hj_lt] at hbr_mem hbr_par
          obtain ⟨hs, s', hs'm, hst⟩ := (memBoolSet_nbaImgSet_iff A _ (w t) s).mp hbr_mem
          obtain ⟨_, s₁, ρ, hs₁m, hρ1, hρ2, hsteps, u₀, hu1, hu2, hacc⟩ :=
            ih ht1 ht2 j hj_lt hbr_par s'.val hs'm
          refine ⟨hs, s₁, fun u => if u ≤ t then ρ u else ⟨s, hs⟩, hs₁m, ?_, ?_, ?_, ?_⟩
          · simp only [ht1, ↓reduceIte]; exact hρ1
          · simp only [show ¬ (t + 1 ≤ t) by omega, ↓reduceIte]
          · intro u h1u h2u
            by_cases hut : u < t
            · simp only [show u ≤ t by omega, show u + 1 ≤ t by omega, ↓reduceIte]
              exact hsteps u h1u hut
            · have hueq : u = t := by omega
              rw [hueq]
              simp only [le_rfl, ↓reduceIte, show ¬ (t + 1 ≤ t) by omega]
              rw [hρ2]; exact hst
          · exact ⟨u₀, hu1, by omega, by simp only [hu2, ↓reduceIte]; exact hacc⟩
        · have hk : j - (pitRun A w t).length < (pitRun A w t).length := by omega
          have heq : (pitBranched A (pitRun A w t) (w t))[j]'hj_br =
            (pitBranched A (pitRun A w t) (w t))[(pitRun A w t).length +
              (j - (pitRun A w t).length)]'(by rw [pitBranched_length]; omega) := by
            congr 1; omega
          rw [heq, pitBranched_getElem_add A (pitRun A w t) (w t) hk] at hbr_mem hbr_par
          simp only [Option.some.injEq] at hbr_par
          simp only [hbr_par] at hbr_mem
          rw [memBoolSet_inter (nbaImgSet_length A _ _) (nbaAcceptSet_length A),
            Bool.and_eq_true] at hbr_mem
          obtain ⟨hs, s', hs'm, hst⟩ := (memBoolSet_nbaImgSet_iff A _ (w t) s).mp hbr_mem.1
          obtain ⟨_, hacc_s⟩ := (memBoolSet_nbaAcceptSet_iff A s).mp hbr_mem.2
          obtain ⟨_, s₁, ρ, hs₁m, hρ1, hρ2, hsteps⟩ := hreach_t s'.val hs'm
          refine ⟨hs, s₁, fun u => if u ≤ t then ρ u else ⟨s, hs⟩, hs₁m, ?_, ?_, ?_, ?_⟩
          · simp only [ht1, ↓reduceIte]; exact hρ1
          · simp only [show ¬ (t + 1 ≤ t) by omega, ↓reduceIte]
          · intro u h1u h2u
            by_cases hut : u < t
            · simp only [show u ≤ t by omega, show u + 1 ≤ t by omega, ↓reduceIte]
              exact hsteps u h1u hut
            · have hueq : u = t := by omega
              rw [hueq]
              simp only [le_rfl, ↓reduceIte, show ¬ (t + 1 ≤ t) by omega]
              rw [hρ2]; exact hst
          · exact ⟨t + 1, by omega, le_rfl, by
              simp only [show ¬ (t + 1 ≤ t) by omega, ↓reduceIte]; exact hacc_s⟩
  have hwf_b := pitRun_wf A w b
  obtain ⟨hr_b, hreach_b⟩ := pitRun_stable_node_reachable A w (by omega : a + 1 ≤ b) hra
    (fun u hu1 hu2 => hprio u (by omega) (by omega))
  have hb_eq' : (pitStep A (pitRun A w b) (w b)).2 = 2 * r + 2 := by
    rw [← pitPrio_eq]; exact hb_eq
  obtain ⟨_, _, hgrn_rb⟩ := pitStep_prio_eq_even A hwf_b (w b) hb_eq'
  obtain ⟨_, hrb', hrb_m, hlbl_b, _⟩ := pitStep_stable_even A hwf_b (w b) hr_b (by rw [hb_eq'])
  obtain ⟨hm_len, hm_meta, _, _, hm_mem⟩ := pitMerged_props A hwf_b (w b)
  intro s hmem
  have hs_lt : s < A.numStates := by
    by_contra hge
    have hlen := ((pitTreeWF_iff _ _).mp (pitRun_wf A w (b + 1)) r hrb).1
    rw [memBoolSet_of_ge (by omega)] at hmem
    cases hmem
  simp only [pitRun_succ] at hmem
  rw [hlbl_b] at hmem
  have hcov := (pitIsGreen_iff A.numStates (pitMerged A (pitRun A w b) (w b)) r).mp hgrn_rb
  have hmem_d : memBoolSet ((pitMerged A (pitRun A w b) (w b)).getD r
      (emptyBoolSet A.numStates, none)).1 s = true := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrb_m, Option.getD_some]
    exact hmem
  obtain ⟨j, hj_m, hj_par_d, hj_mem_d⟩ := hcov.2 s hs_lt hmem_d
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_m, Option.getD_some] at hj_par_d
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_m, Option.getD_some] at hj_mem_d
  have hj_br : j < (pitBranched A (pitRun A w b) (w b)).length := by
    rw [pitBranched_length]; omega
  have hbr_mem : memBoolSet ((pitBranched A (pitRun A w b) (w b))[j]'hj_br).1 s = true :=
    ((hm_mem j hj_m hj_br s).mp hj_mem_d).1
  have hbr_par : ((pitBranched A (pitRun A w b) (w b))[j]'hj_br).2 = some r := by
    rw [← (hm_meta j hj_m hj_br).2]; exact hj_par_d
  by_cases hj_lt : j < (pitRun A w b).length
  · rw [pitBranched_getElem_lt A (pitRun A w b) (w b) hj_lt] at hbr_mem hbr_par
    obtain ⟨hs, s', hs'm, hst⟩ := (memBoolSet_nbaImgSet_iff A _ (w b) s).mp hbr_mem
    obtain ⟨_, s₁, ρ, hs₁m, hρ1, hρ2, hsteps, u₀, hu1, hu2, hacc⟩ :=
      hchild_acc b (by omega) le_rfl j hj_lt hbr_par s'.val hs'm
    refine ⟨hs, s₁, fun u => if u ≤ b then ρ u else ⟨s, hs⟩, hs₁m, ?_, ?_, ?_, ?_⟩
    · simp only [show a + 1 ≤ b by omega, ↓reduceIte]; exact hρ1
    · simp only [show ¬ (b + 1 ≤ b) by omega, ↓reduceIte]
    · intro u h1u h2u
      by_cases hub : u < b
      · simp only [show u ≤ b by omega, show u + 1 ≤ b by omega, ↓reduceIte]
        exact hsteps u h1u hub
      · have hueq : u = b := by omega
        rw [hueq]
        simp only [le_rfl, ↓reduceIte, show ¬ (b + 1 ≤ b) by omega]
        rw [hρ2]; exact hst
    · exact ⟨u₀, hu1, by omega, by simp only [hu2, ↓reduceIte]; exact hacc⟩
  · have hk : j - (pitRun A w b).length < (pitRun A w b).length := by omega
    have heq : (pitBranched A (pitRun A w b) (w b))[j]'hj_br =
      (pitBranched A (pitRun A w b) (w b))[(pitRun A w b).length +
        (j - (pitRun A w b).length)]'(by rw [pitBranched_length]; omega) := by
      congr 1; omega
    rw [heq, pitBranched_getElem_add A (pitRun A w b) (w b) hk] at hbr_mem hbr_par
    simp only [Option.some.injEq] at hbr_par
    simp only [hbr_par] at hbr_mem
    rw [memBoolSet_inter (nbaImgSet_length A _ _) (nbaAcceptSet_length A),
      Bool.and_eq_true] at hbr_mem
    obtain ⟨hs, s', hs'm, hst⟩ := (memBoolSet_nbaImgSet_iff A _ (w b) s).mp hbr_mem.1
    obtain ⟨_, hacc_s⟩ := (memBoolSet_nbaAcceptSet_iff A s).mp hbr_mem.2
    obtain ⟨_, s₁, ρ, hs₁m, hρ1, hρ2, hsteps⟩ := hreach_b s'.val hs'm
    refine ⟨hs, s₁, fun u => if u ≤ b then ρ u else ⟨s, hs⟩, hs₁m, ?_, ?_, ?_, ?_⟩
    · simp only [show a + 1 ≤ b by omega, ↓reduceIte]; exact hρ1
    · simp only [show ¬ (b + 1 ≤ b) by omega, ↓reduceIte]
    · intro u h1u h2u
      by_cases hub : u < b
      · simp only [show u ≤ b by omega, show u + 1 ≤ b by omega, ↓reduceIte]
        exact hsteps u h1u hub
      · have hueq : u = b := by omega
        rw [hueq]
        simp only [le_rfl, ↓reduceIte, show ¬ (b + 1 ≤ b) by omega]
        rw [hρ2]; exact hst
    · exact ⟨b + 1, by omega, le_rfl, by
        simp only [show ¬ (b + 1 ≤ b) by omega, ↓reduceIte]; exact hacc_s⟩

/-- Finite-branching layered König's lemma on `Fin q`. -/
private theorem fin_layered_konig {q : ℕ} (S : ℕ → Fin q → Prop) (E : ℕ → Fin q → Fin q → Prop)
    (hne : ∀ k, ∃ s, S k s)
    (hback : ∀ k s₂, S (k + 1) s₂ → ∃ s₁, S k s₁ ∧ E k s₁ s₂) :
    ∃ g : ℕ → Fin q, ∀ k, S k (g k) ∧ E k (g k) (g (k + 1)) := by
  classical
  let Reach : ℕ → Fin q → ℕ → Prop := fun k s N =>
    ∃ p : ℕ → Fin q, p k = s ∧ (∀ j, k ≤ j → j ≤ N → S j (p j)) ∧
      (∀ j, k ≤ j → j < N → E j (p j) (p (j + 1)))
  have hreach_mono : ∀ k s N₁ N₂, k ≤ N₁ → N₁ ≤ N₂ → Reach k s N₂ → Reach k s N₁ := by
    rintro k s N₁ N₂ _ hle ⟨p, hp0, hpS, hpE⟩
    exact ⟨p, hp0, fun j h1 h2 => hpS j h1 (le_trans h2 hle),
      fun j h1 h2 => hpE j h1 (lt_of_lt_of_le h2 hle)⟩
  have hback_multi : ∀ N k, k ≤ N → ∀ sN, S N sN → ∃ s, Reach k s N ∧
      ∃ p : ℕ → Fin q, p k = s ∧ p N = sN ∧
        (∀ j, k ≤ j → j ≤ N → S j (p j)) ∧ (∀ j, k ≤ j → j < N → E j (p j) (p (j + 1))) := by
    intro N
    induction N with
    | zero =>
      intro k hk sN hsN
      have hk0 : k = 0 := by omega
      subst hk0
      exact ⟨sN, ⟨fun _ => sN, rfl, fun j h1 h2 => by
        have : j = 0 := by omega
        subst this; exact hsN, fun j h1 h2 => by omega⟩,
        fun _ => sN, rfl, rfl, fun j h1 h2 => by
          have : j = 0 := by omega
          subst this; exact hsN, fun j h1 h2 => by omega⟩
    | succ N ih =>
      intro k hk sN hsN
      by_cases hkeq : k = N + 1
      · subst hkeq
        exact ⟨sN, ⟨fun _ => sN, rfl, fun j h1 h2 => by
          have : j = N + 1 := by omega
          subst this; exact hsN, fun j h1 h2 => by omega⟩,
          fun _ => sN, rfl, rfl, fun j h1 h2 => by
            have : j = N + 1 := by omega
            subst this; exact hsN, fun j h1 h2 => by omega⟩
      · obtain ⟨sPrev, hsPrev, hEdge⟩ := hback N sN hsN
        obtain ⟨s, _, p, hpk, hpN, hpS, hpE⟩ := ih k (by omega) sPrev hsPrev
        let p' : ℕ → Fin q := fun j => if j ≤ N then p j else sN
        have hp'S : ∀ j, k ≤ j → j ≤ N + 1 → S j (p' j) := by
          intro j h1 h2
          by_cases hj : j ≤ N
          · simp only [p', hj, ↓reduceIte]; exact hpS j h1 hj
          · have hjeq : j = N + 1 := by omega
            rw [hjeq]; simp only [p', show ¬ (N + 1 ≤ N) by omega, ↓reduceIte]; exact hsN
        have hp'E : ∀ j, k ≤ j → j < N + 1 → E j (p' j) (p' (j + 1)) := by
          intro j h1 h2
          by_cases hj : j < N
          · simp only [p', show j ≤ N by omega, show j + 1 ≤ N by omega, ↓reduceIte]
            exact hpE j h1 hj
          · have hjeq : j = N := by omega
            rw [hjeq]
            simp only [p', le_rfl, show ¬ (N + 1 ≤ N) by omega, ↓reduceIte]
            rw [hpN]; exact hEdge
        refine ⟨s, ⟨p', ?_, hp'S, hp'E⟩, p', ?_, ?_, hp'S, hp'E⟩
        · simp only [p', show k ≤ N by omega, ↓reduceIte]; exact hpk
        · simp only [p', show k ≤ N by omega, ↓reduceIte]; exact hpk
        · simp only [p', show ¬ (N + 1 ≤ N) by omega, ↓reduceIte]
  let Ext : ℕ → Fin q → Prop := fun k s => ∀ N ≥ k, Reach k s N
  have hex0 : ∃ s, Ext 0 s := by
    by_contra hnone
    dsimp only [Ext] at hnone
    push Not at hnone
    let badN : Fin q → ℕ := fun s => Classical.choose (hnone s)
    let M : ℕ := Finset.univ.sup badN
    obtain ⟨sM, hsM⟩ := hne M
    obtain ⟨s0, hR, _⟩ := hback_multi M 0 (Nat.zero_le M) sM hsM
    have hleM : badN s0 ≤ M := Finset.le_sup (f := badN) (Finset.mem_univ s0)
    have hspec := Classical.choose_spec (hnone s0)
    exact hspec.2 (hreach_mono 0 s0 (badN s0) M (Nat.zero_le _) hleM hR)
  have hstep_ext : ∀ k s, Ext k s → ∃ s', E k s s' ∧ Ext (k + 1) s' := by
    intro k s hExt
    by_contra hnone
    dsimp only [Ext] at hnone
    push Not at hnone
    let badN : Fin q → ℕ := fun s' =>
      if h : E k s s' then Classical.choose (hnone s' h) else k + 1
    let M : ℕ := max (k + 1) (Finset.univ.sup badN)
    obtain ⟨p, hpk, hpS, hpE⟩ := hExt M (by omega)
    let s' := p (k + 1)
    have hEs' : E k s s' := by rw [← hpk]; exact hpE k le_rfl (by omega)
    have hRs' : Reach (k + 1) s' M :=
      ⟨p, rfl, fun j h1 h2 => hpS j (by omega) h2, fun j h1 h2 => hpE j (by omega) h2⟩
    have hspec := Classical.choose_spec (hnone s' hEs')
    have hleM : Classical.choose (hnone s' hEs') ≤ M := by
      have h1 : badN s' ≤ Finset.univ.sup badN := Finset.le_sup (f := badN) (Finset.mem_univ s')
      have hbad : badN s' = Classical.choose (hnone s' hEs') := by simp [badN, hEs']
      rw [hbad] at h1
      exact le_trans h1 (le_max_right _ _)
    exact hspec.2 (hreach_mono (k + 1) s' _ M hspec.1 hleM hRs')
  let pair : ∀ k, { s : Fin q // Ext k s } := fun k =>
    Nat.rec ⟨Classical.choose hex0, Classical.choose_spec hex0⟩
      (fun m cur =>
        let h := hstep_ext m cur.1 cur.2
        ⟨Classical.choose h, (Classical.choose_spec h).2⟩) k
  refine ⟨fun k => (pair k).1, fun k => ?_⟩
  have hSk : S k (pair k).1 := by
    obtain ⟨p, hpk, hpS, _⟩ := (pair k).2 k le_rfl
    rw [← hpk]; exact hpS k le_rfl le_rfl
  have hEk : E k (pair k).1 (pair (k + 1)).1 :=
    (Classical.choose_spec (hstep_ext k (pair k).1 (pair k).2)).1
  exact ⟨hSk, hEk⟩

/-- **Soundness of Piterman determinization**: if `pitPrio A w` satisfies the min-even parity
condition, then `A` accepts `w`. -/
theorem piterman_sound {α : Type*} (A : FinNBA α) (w : ℕ → α)
    (hacc : ParityAccepts (pitPrio A w)) : A.Accepts w := by
  classical
  rw [parityAccepts_iff] at hacc
  obtain ⟨m, hev, hinf, T₀, hT₀⟩ := hacc
  have hm_ge : 1 ≤ m := by
    obtain ⟨t, _, ht⟩ := hinf 0
    have := pitPrio_ge_one A w t
    omega
  have hm_lt : m < 2 * A.numStates + 2 := by
    obtain ⟨t, _, ht⟩ := hinf 0
    have := pitPrio_lt A w t
    omega
  set r := (m - 2) / 2
  have hm_eq : m = 2 * r + 2 := by omega
  rw [hm_eq] at hinf hT₀
  let τ : ℕ → ℕ := fun k =>
    Nat.rec (Classical.choose (hinf T₀))
      (fun _ prev => Classical.choose (hinf (prev + 1))) k
  have hτ0 : τ 0 = Classical.choose (hinf T₀) := rfl
  have hτs : ∀ k, τ (k + 1) = Classical.choose (hinf (τ k + 1)) := fun _ => rfl
  have hτ_spec : ∀ k, T₀ ≤ τ k ∧ pitPrio A w (τ k) = 2 * r + 2 ∧ τ k < τ (k + 1) := by
    intro k
    induction k with
    | zero =>
      have h0 := Classical.choose_spec (hinf T₀)
      have h1 := Classical.choose_spec (hinf (τ 0 + 1))
      refine ⟨by rw [hτ0]; exact h0.1, by rw [hτ0]; exact h0.2, ?_⟩
      rw [hτs 0]
      omega
    | succ k ih =>
      have hk := Classical.choose_spec (hinf (τ k + 1))
      have hk1 := Classical.choose_spec (hinf (τ (k + 1) + 1))
      refine ⟨by rw [hτs]; omega, by rw [hτs]; exact hk.2, by rw [hτs (k + 1)]; omega⟩
  let E : ℕ → ℕ := fun k => τ k + 1
  have hE_lt : ∀ k, E k < E (k + 1) := fun k => by
    have := (hτ_spec k).2.2; dsimp only [E]; omega
  have hE_ge_add : ∀ k, E 0 + k ≤ E k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => have := hE_lt k; omega
  have hr_at_E : ∀ k, r < (pitRun A w (E k)).length := by
    intro k
    have hwf := pitRun_wf A w (τ k)
    have hpk : (pitStep A (pitRun A w (τ k)) (w (τ k))).2 = 2 * r + 2 := by
      rw [← pitPrio_eq]; exact (hτ_spec k).2.1
    obtain ⟨hr0, _, _⟩ := pitStep_prio_eq_even A hwf (w (τ k)) hpk
    obtain ⟨_, hr', _, _, _⟩ := pitStep_stable_even A hwf (w (τ k)) hr0 (by rw [hpk])
    rw [show E k = τ k + 1 from rfl, pitRun_succ]
    exact hr'
  let S : ℕ → Fin A.numStates → Prop := fun k s =>
    memBoolSet ((pitRun A w (E k))[r]'(hr_at_E k)).1 s.val = true
  let Edge : ℕ → Fin A.numStates → Fin A.numStates → Prop := fun k s₁ s₂ =>
    ∃ ρ : ℕ → Fin A.numStates,
      ρ (E k) = s₁ ∧ ρ (E (k + 1)) = s₂ ∧
      (∀ u, E k ≤ u → u < E (k + 1) → A.step (ρ u) (w u) (ρ (u + 1)) = true) ∧
      (∃ u, E k < u ∧ u ≤ E (k + 1) ∧ A.accept (ρ u) = true)
  have hne_S : ∀ k, ∃ s, S k s := by
    intro k
    have hwf := (pitTreeWF_iff _ _).mp (pitRun_wf A w (E k)) r (hr_at_E k)
    obtain ⟨s, hs, hmem⟩ := (nonEmptyBoolSet_iff _).mp hwf.2.1
    rw [hwf.1] at hs
    exact ⟨⟨s, hs⟩, hmem⟩
  have hback_E : ∀ k s₂, S (k + 1) s₂ → ∃ s₁, S k s₁ ∧ Edge k s₁ s₂ := by
    intro k s₂ hs₂
    have hspec_k := hτ_spec k
    have hspec_k1 := hτ_spec (k + 1)
    obtain ⟨hs, s₁, ρ, hs₁m, hρ1, hρ2, hsteps, u₀, hu1, hu2, hacc⟩ :=
      pitRun_green_interval_accepting A w hspec_k.2.2
        (fun t h1 _ => hT₀ t (le_trans hspec_k.1 h1)) hspec_k.2.1 hspec_k1.2.1
        (hr_at_E k) (hr_at_E (k + 1)) s₂.val hs₂
    have hs₂_eq : (⟨s₂.val, hs⟩ : Fin A.numStates) = s₂ := rfl
    rw [hs₂_eq] at hρ2
    exact ⟨s₁, hs₁m, ρ, hρ1, hρ2, hsteps, u₀, hu1, hu2, hacc⟩
  obtain ⟨g, hg⟩ := fin_layered_konig S Edge hne_S hback_E
  -- Choose prefix run `ρ₀` on `[0, E 0]` and segment runs `ρSeg k` on `[E k, E (k + 1)]`
  have hpref : ∃ ρ₀ : ℕ → Fin A.numStates,
      A.init (ρ₀ 0) = true ∧
      (∀ u < E 0, A.step (ρ₀ u) (w u) (ρ₀ (u + 1)) = true) ∧
      ρ₀ (E 0) = g 0 := by
    obtain ⟨hs, ρ₀, hinit, hsteps, hrend⟩ :=
      pitRun_mem_reachable_from_init A w (E 0) r (hr_at_E 0) (g 0).val (hg 0).1
    exact ⟨ρ₀, hinit, hsteps, hrend⟩
  let ρ₀ := Classical.choose hpref
  have hρ₀ := Classical.choose_spec hpref
  let ρSeg : ℕ → ℕ → Fin A.numStates := fun k => Classical.choose (hg k).2
  have hρSeg : ∀ k,
      ρSeg k (E k) = g k ∧ ρSeg k (E (k + 1)) = g (k + 1) ∧
      (∀ u, E k ≤ u → u < E (k + 1) → A.step (ρSeg k u) (w u) (ρSeg k (u + 1)) = true) ∧
      (∃ u, E k < u ∧ u ≤ E (k + 1) ∧ A.accept (ρSeg k u) = true) :=
    fun k => Classical.choose_spec (hg k).2
  have hex_epoch : ∀ t, ∃ k, t ≤ E (k + 1) := fun t => ⟨t, by have := hE_ge_add (t + 1); omega⟩
  let idxOf : ℕ → ℕ := fun t => Nat.find (hex_epoch t)
  have hidx_le : ∀ t, t ≤ E (idxOf t + 1) := fun t => Nat.find_spec (hex_epoch t)
  have hidx_gt : ∀ t, E 0 < t → E (idxOf t) < t := by
    intro t ht
    cases hk : idxOf t with
    | zero => exact ht
    | succ m =>
      have hmin := Nat.find_min (hex_epoch t) (show m < idxOf t by omega)
      omega
  have hidx_eq : ∀ t k, E k < t → t ≤ E (k + 1) → idxOf t = k := by
    intro t k h1 h2
    have hle : idxOf t ≤ k := Nat.find_min' (hex_epoch t) h2
    by_contra hne
    have hlt : idxOf t < k := by omega
    have hmono : ∀ a b, a ≤ b → E a ≤ E b := by
      intro a b hab
      induction b with
      | zero => rw [show a = 0 by omega]
      | succ b ih =>
        by_cases h : a = b + 1
        · subst h; exact le_rfl
        · exact le_trans (ih (by omega)) (Nat.le_of_lt (hE_lt b))
    have hle_E := hmono (idxOf t + 1) k (by omega)
    have := hidx_le t
    omega
  -- Assemble the full accepting run `ρ`
  let ρ : ℕ → Fin A.numStates := fun t => if t ≤ E 0 then ρ₀ t else ρSeg (idxOf t) t
  rw [FinNBA.accepts_iff]
  refine ⟨ρ, (FinNBA.isAcceptingRun_iff A w ρ).mpr ⟨?_, ?_, ?_⟩⟩
  · simp only [ρ, Nat.zero_le, ↓reduceIte]
    exact hρ₀.1
  · intro t
    by_cases hlt : t < E 0
    · simp only [ρ, show t ≤ E 0 by omega, show t + 1 ≤ E 0 by omega, ↓reduceIte]
      exact hρ₀.2.1 t hlt
    · by_cases heq : t = E 0
      · subst heq
        have hidx1 : idxOf (E 0 + 1) = 0 :=
          hidx_eq (E 0 + 1) 0 (by omega) (by have := hE_lt 0; omega)
        simp only [ρ, le_rfl, show ¬ (E 0 + 1 ≤ E 0) by omega, ↓reduceIte, hidx1]
        dsimp only [ρ₀]
        rw [hρ₀.2.2, ← (hρSeg 0).1]
        exact (hρSeg 0).2.2.1 (E 0) le_rfl (hE_lt 0)
      · have hgt : E 0 < t := by omega
        set k := idxOf t
        have hk1 : E k < t := hidx_gt t hgt
        have hk2 : t ≤ E (k + 1) := hidx_le t
        by_cases htl : t < E (k + 1)
        · have hidx1 : idxOf (t + 1) = k := hidx_eq (t + 1) k (by omega) (by omega)
          simp only [ρ, show ¬ (t ≤ E 0) by omega, show ¬ (t + 1 ≤ E 0) by omega, ↓reduceIte,
            hidx1]
          exact (hρSeg k).2.2.1 t (by omega) htl
        · have hteq : t = E (k + 1) := by omega
          have hidx1 : idxOf (t + 1) = k + 1 :=
            hidx_eq (t + 1) (k + 1) (by omega) (by have := hE_lt (k + 1); omega)
          simp only [ρ, show ¬ (t ≤ E 0) by omega, show ¬ (t + 1 ≤ E 0) by omega, ↓reduceIte,
            hidx1]
          change A.step (ρSeg k t) (w t) (ρSeg (k + 1) (t + 1)) = true
          rw [hteq, (hρSeg k).2.1, ← (hρSeg (k + 1)).1]
          exact (hρSeg (k + 1)).2.2.1 (E (k + 1)) le_rfl (hE_lt (k + 1))
  · intro N
    obtain ⟨u, hu1, hu2, hacc_u⟩ := (hρSeg N).2.2.2
    have hE_ge : E 0 + N ≤ E N := hE_ge_add N
    have hidx_u : idxOf u = N := hidx_eq u N hu1 hu2
    refine ⟨u, by omega, ?_⟩
    simp only [ρ, show ¬ (u ≤ E 0) by omega, ↓reduceIte, hidx_u]
    exact hacc_u

/-! ### Completeness (`A.Accepts w → ParityAccepts (pitPrio A w)`) -/

/-- Every valid NBA run stays in the root node `0` of `pitRun A w t` at all times `t`. -/
private theorem pitRun_root_mem_of_run {α : Type*} (A : FinNBA α) (w : ℕ → α)
    {ρ : ℕ → Fin A.numStates} (hinit : A.init (ρ 0) = true)
    (hstep : ∀ t, A.step (ρ t) (w t) (ρ (t + 1)) = true) :
    ∀ t, ∃ h0 : 0 < (pitRun A w t).length,
      memBoolSet ((pitRun A w t)[0]'h0).1 (ρ t).val = true := by
  intro t
  induction t with
  | zero =>
    have hmem0 : memBoolSet (nbaInitSet A) (ρ 0).val = true :=
      (memBoolSet_nbaInitSet_iff A (ρ 0).val).mpr ⟨(ρ 0).isLt, hinit⟩
    have hne : nonEmptyBoolSet (nbaInitSet A) = true :=
      (nonEmptyBoolSet_iff _).mpr ⟨(ρ 0).val, by rw [nbaInitSet_length]; exact (ρ 0).isLt, hmem0⟩
    simp only [pitRun_zero, pitInit_eq, hne, ↓reduceIte]
    exact ⟨by simp, hmem0⟩
  | succ t ih =>
    obtain ⟨h0, hmem⟩ := ih
    have hwf := pitRun_wf A w t
    obtain ⟨hm_len, hm_meta, _, hm_root, hm_mem⟩ := pitMerged_props A hwf (w t)
    have h0m : 0 < (pitMerged A (pitRun A w t) (w t)).length := by omega
    have h0br : 0 < (pitBranched A (pitRun A w t) (w t)).length := by
      rw [pitBranched_length]; omega
    have hbr0 : memBoolSet ((pitBranched A (pitRun A w t) (w t))[0]'h0br).1 (ρ (t + 1)).val =
        true := by
      rw [pitBranched_getElem_lt A (pitRun A w t) (w t) h0]
      exact (memBoolSet_nbaImgSet_iff A _ (w t) (ρ (t + 1)).val).mpr
        ⟨(ρ (t + 1)).isLt, ρ t, hmem, hstep t⟩
    have hpar0 : ((pitMerged A (pitRun A w t) (w t))[0]'h0m).2 = none :=
      (hm_root 0 h0m).mp rfl
    have hm0 : memBoolSet ((pitMerged A (pitRun A w t) (w t))[0]'h0m).1 (ρ (t + 1)).val = true := by
      rw [hm_mem 0 h0m h0br (ρ (t + 1)).val]
      exact ⟨hbr0, (fun p hp => by rw [hpar0] at hp; cases hp), (fun k hk => by omega)⟩
    have hne0 : nonEmptyBoolSet ((pitMerged A (pitRun A w t) (w t)).getD 0
        (emptyBoolSet A.numStates, none)).1 = true := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0m, Option.getD_some]
      exact (nonEmptyBoolSet_iff _).mpr
        ⟨(ρ (t + 1)).val, by rw [(hm_meta 0 h0m h0br).1]; exact (ρ (t + 1)).isLt, hm0⟩
    have hga0 : (pitGreenAncs A.numStates (pitMerged A (pitRun A w t) (w t))).getD 0 false =
        false := by
      rw [pitGreenAncs_getD A.numStates _ (pitMerged_props A hwf (w t)).2.2.1 0 h0m, hpar0]
    have hsurv0 : pitSurvives A.numStates (pitMerged A (pitRun A w t) (w t))
        (pitGreenAncs A.numStates (pitMerged A (pitRun A w t) (w t))) 0 = true := by
      rw [pitSurvives_iff]; exact ⟨hne0, hga0⟩
    obtain ⟨hlt, hget⟩ := pitStep_fst_getElem_pitNewIdx A (pitRun A w t) (w t) h0m hsurv0
    have hni0 : pitNewIdx (pitSurvives A.numStates (pitMerged A (pitRun A w t) (w t))
        (pitGreenAncs A.numStates (pitMerged A (pitRun A w t) (w t)))) 0 = 0 :=
      pitNewIdx_eq_self_of_all_surv fun k hk => by omega
    have hlt0 : 0 < (pitStep A (pitRun A w t) (w t)).1.length := by rwa [hni0] at hlt
    refine ⟨by rw [pitRun_succ]; exact hlt0, ?_⟩
    simp only [pitRun_succ]
    have hstep_eq : (pitStep A (pitRun A w t) (w t)).1[0]'hlt0 =
        (pitStep A (pitRun A w t) (w t)).1[pitNewIdx _ 0]'hlt := by
      congr 1
    rw [hstep_eq, hget]
    exact hm0

/-- Every weakly decreasing sequence `f : ℕ → ℕ` eventually stabilizes. -/
private theorem nat_antitone_stabilizes {f : ℕ → ℕ} (hdec : ∀ d, f (d + 1) ≤ f d) :
    ∃ dStar, ∀ d ≥ dStar, f d = f dStar := by
  classical
  have hle : ∀ a b, a ≤ b → f b ≤ f a := by
    intro a b hab
    induction b with
    | zero => rw [show a = 0 by omega]
    | succ b ih =>
      by_cases h : a = b + 1
      · subst h; exact le_rfl
      · exact le_trans (hdec b) (ih (by omega))
  have hex : ∃ v, ∃ d, f d = v := ⟨f 0, 0, rfl⟩
  let v := Nat.find hex
  obtain ⟨dStar, hdStar⟩ := Nat.find_spec hex
  refine ⟨dStar, fun d hd => ?_⟩
  have h1 : f d ≤ v := by dsimp only [v]; rw [← hdStar]; exact hle dStar d hd
  have h2 : v ≤ f d := Nat.find_min' hex ⟨d, rfl⟩
  omega

/-- **Completeness of Piterman determinization**: if `A` accepts `w`, then `pitPrio A w` satisfies
the min-even parity condition. -/
theorem piterman_complete {α : Type*} (A : FinNBA α) (w : ℕ → α)
    (hacc : A.Accepts w) : ParityAccepts (pitPrio A w) := by
  classical
  rw [FinNBA.accepts_iff] at hacc
  obtain ⟨ρ, hrun⟩ := hacc
  obtain ⟨hinit, hstep, hacc_inf⟩ := (FinNBA.isAcceptingRun_iff A w ρ).mp hrun
  by_contra hnot
  obtain ⟨m, hm_lt, hm_odd, hinf, T₀, hT₀⟩ := (not_parityAccepts_iff (pitPrio_lt A w)).mp hnot
  set e := m / 2
  have hm_eq : m = 2 * e + 1 := by omega
  have he_le_q : e ≤ A.numStates := by omega
  rw [hm_eq] at hinf hT₀
  have hroot := pitRun_root_mem_of_run A w hinit hstep
  have he_pos : 1 ≤ e := by
    by_contra he0
    have he_eq : e = 0 := by omega
    obtain ⟨t, ht, hpt⟩ := hinf T₀
    rw [he_eq] at hpt
    have hpt' : (pitStep A (pitRun A w t) (w t)).2 = 2 * 0 + 1 := by rw [← pitPrio_eq]; exact hpt
    have hq_pos : 0 < A.numStates := Nat.lt_of_le_of_lt (Nat.zero_le _) (ρ 0).isLt
    obtain ⟨_, hempty, _⟩ := pitStep_prio_eq_odd A (pitRun_wf A w t) (w t) hq_pos hpt'
    obtain ⟨h0, hmem0⟩ := hroot t
    have hwf := pitRun_wf A w t
    obtain ⟨hm_len, hm_meta, _, hm_root, hm_mem⟩ := pitMerged_props A hwf (w t)
    have h0m : 0 < (pitMerged A (pitRun A w t) (w t)).length := by omega
    have h0br : 0 < (pitBranched A (pitRun A w t) (w t)).length := by
      rw [pitBranched_length]; omega
    have hbr0 : memBoolSet ((pitBranched A (pitRun A w t) (w t))[0]'h0br).1 (ρ (t + 1)).val =
        true := by
      rw [pitBranched_getElem_lt A (pitRun A w t) (w t) h0]
      exact (memBoolSet_nbaImgSet_iff A _ (w t) (ρ (t + 1)).val).mpr
        ⟨(ρ (t + 1)).isLt, ρ t, hmem0, hstep t⟩
    have hpar0 : ((pitMerged A (pitRun A w t) (w t))[0]'h0m).2 = none := (hm_root 0 h0m).mp rfl
    have hm0 : memBoolSet ((pitMerged A (pitRun A w t) (w t))[0]'h0m).1 (ρ (t + 1)).val = true := by
      rw [hm_mem 0 h0m h0br (ρ (t + 1)).val]
      exact ⟨hbr0, (fun p hp => by rw [hpar0] at hp; cases hp), (fun k hk => by omega)⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0m, Option.getD_some] at hempty
    have hne0 : nonEmptyBoolSet ((pitMerged A (pitRun A w t) (w t))[0]'h0m).1 = true :=
      (nonEmptyBoolSet_iff _).mpr
        ⟨(ρ (t + 1)).val, by rw [(hm_meta 0 h0m h0br).1]; exact (ρ (t + 1)).isLt, hm0⟩
    rw [hne0] at hempty
    cases hempty
  have hdescent : ∀ i < e, ∀ T₁ ≥ T₀,
      (∀ t ≥ T₁, ∃ hi : i < (pitRun A w t).length,
        memBoolSet ((pitRun A w t)[i]'hi).1 (ρ t).val = true) →
      ∃ c, i < c ∧ c < e ∧ ∃ T₂ ≥ T₁,
        ∀ t ≥ T₂, ∃ hc : c < (pitRun A w t).length,
          memBoolSet ((pitRun A w t)[c]'hc).1 (ρ t).val = true := by
    intro i hie T₁ hT1 hi_track
    obtain ⟨u, hu, hacc_u⟩ := hacc_inf (T₁ + 1)
    set t₁ := u - 1
    have ht1_ge : T₁ ≤ t₁ := by omega
    have ht1_succ : t₁ + 1 = u := by omega
    have hspawn : ∃ (c₀ : ℕ) (hc₀ : c₀ < (pitRun A w (t₁ + 1)).length),
        ((pitRun A w (t₁ + 1))[c₀]'hc₀).2 = some i ∧
        memBoolSet ((pitRun A w (t₁ + 1))[c₀]'hc₀).1 (ρ (t₁ + 1)).val = true := by
      have hwf := pitRun_wf A w t₁
      obtain ⟨hi_t1, hmem_i⟩ := hi_track t₁ ht1_ge
      obtain ⟨hi_t1', hmem_i'⟩ := hi_track (t₁ + 1) (by omega)
      have hp_t1 : 2 * e + 1 ≤ (pitStep A (pitRun A w t₁) (w t₁)).2 := by
        rw [← pitPrio_eq]; exact hT₀ t₁ (by omega)
      obtain ⟨_, hga_i, hsurv_i, hng_i, hni_i, hi_s, hi_m, hlbl_i⟩ :=
        pitStep_stable_odd A hwf (w t₁) hp_t1 i hie hi_t1
      obtain ⟨hm_len, hm_meta, hm_par, _, hm_mem⟩ := pitMerged_props A hwf (w t₁)
      set jsp := (pitRun A w t₁).length + i
      have hjsp_m : jsp < (pitMerged A (pitRun A w t₁) (w t₁)).length := by omega
      have hjsp_br : jsp < (pitBranched A (pitRun A w t₁) (w t₁)).length := by
        rw [pitBranched_length]; omega
      have hbr_sp : memBoolSet ((pitBranched A (pitRun A w t₁) (w t₁))[jsp]'hjsp_br).1
          (ρ (t₁ + 1)).val = true := by
        rw [pitBranched_getElem_add A (pitRun A w t₁) (w t₁) hi_t1]
        rw [memBoolSet_inter (nbaImgSet_length A _ _) (nbaAcceptSet_length A), Bool.and_eq_true]
        refine ⟨(memBoolSet_nbaImgSet_iff A _ (w t₁) (ρ (t₁ + 1)).val).mpr
            ⟨(ρ (t₁ + 1)).isLt, ρ t₁, hmem_i, hstep t₁⟩,
          (memBoolSet_nbaAcceptSet_iff A (ρ (t₁ + 1)).val).mpr ⟨(ρ (t₁ + 1)).isLt, ?_⟩⟩
        rw [ht1_succ]; exact hacc_u
      have hpar_sp : ((pitMerged A (pitRun A w t₁) (w t₁))[jsp]'hjsp_m).2 = some i := by
        rw [(hm_meta jsp hjsp_m hjsp_br).2, pitBranched_getElem_add A (pitRun A w t₁) (w t₁) hi_t1]
      have hmem_mi : memBoolSet ((pitMerged A (pitRun A w t₁) (w t₁)).getD i
          (emptyBoolSet A.numStates, none)).1 (ρ (t₁ + 1)).val = true := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_m, Option.getD_some, ← hlbl_i]
        simp only [pitRun_succ] at hmem_i'
        exact hmem_i'
      have hex_j : ∃ (j : ℕ) (hj : j < (pitMerged A (pitRun A w t₁) (w t₁)).length),
          ((pitMerged A (pitRun A w t₁) (w t₁))[j]'hj).2 = some i ∧
          memBoolSet ((pitMerged A (pitRun A w t₁) (w t₁))[j]'hj).1 (ρ (t₁ + 1)).val = true := by
        by_cases hmsp : memBoolSet ((pitMerged A (pitRun A w t₁) (w t₁))[jsp]'hjsp_m).1
            (ρ (t₁ + 1)).val = true
        · exact ⟨jsp, hjsp_m, hpar_sp, hmsp⟩
        · have hnot_all : ¬ ∀ k (hk : k < jsp),
              ((pitMerged A (pitRun A w t₁) (w t₁))[k]'(lt_trans hk hjsp_m)).2 =
                ((pitMerged A (pitRun A w t₁) (w t₁))[jsp]'hjsp_m).2 →
              memBoolSet ((pitMerged A (pitRun A w t₁) (w t₁))[k]'(lt_trans hk hjsp_m)).1
                (ρ (t₁ + 1)).val = false := by
            intro hall
            apply hmsp
            rw [hm_mem jsp hjsp_m hjsp_br (ρ (t₁ + 1)).val]
            exact ⟨hbr_sp, (fun p hp => by rw [hpar_sp] at hp; cases hp; exact hmem_mi), hall⟩
          push Not at hnot_all
          obtain ⟨k, hk, hkp, hkmem⟩ := hnot_all
          rw [hpar_sp] at hkp
          exact ⟨k, lt_trans hk hjsp_m, hkp, Bool.eq_true_of_not_eq_false hkmem⟩
      obtain ⟨j, hj_m, hj_par, hj_mem⟩ := hex_j
      have hj_br : j < (pitBranched A (pitRun A w t₁) (w t₁)).length := by
        rw [pitBranched_length]; omega
      have hga_j : (pitGreenAncs A.numStates (pitMerged A (pitRun A w t₁) (w t₁))).getD j false =
          false := by
        rw [pitGreenAncs_getD A.numStates _ hm_par j hj_m, hj_par]
        dsimp only
        rw [hng_i, hga_i]
        rfl
      have hne_j : nonEmptyBoolSet ((pitMerged A (pitRun A w t₁) (w t₁)).getD j
          (emptyBoolSet A.numStates, none)).1 = true := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_m, Option.getD_some]
        exact (nonEmptyBoolSet_iff _).mpr
          ⟨(ρ (t₁ + 1)).val, by rw [(hm_meta j hj_m hj_br).1]; exact (ρ (t₁ + 1)).isLt, hj_mem⟩
      have hsurv_j : pitSurvives A.numStates (pitMerged A (pitRun A w t₁) (w t₁))
          (pitGreenAncs A.numStates (pitMerged A (pitRun A w t₁) (w t₁))) j = true := by
        rw [pitSurvives_iff]; exact ⟨hne_j, hga_j⟩
      obtain ⟨hlt, hget⟩ := pitStep_fst_getElem_pitNewIdx A (pitRun A w t₁) (w t₁) hj_m hsurv_j
      refine ⟨pitNewIdx _ j, by rw [pitRun_succ]; exact hlt, ?_, ?_⟩
      · simp only [pitRun_succ]; rw [hget, hj_par]; simp [hni_i]
      · simp only [pitRun_succ]; rw [hget]; exact hj_mem
    have htrack_step : ∀ t ≥ t₁ + 1, ∀ (c : ℕ) (hc : c < (pitRun A w t).length),
        ((pitRun A w t)[c]'hc).2 = some i →
        memBoolSet ((pitRun A w t)[c]'hc).1 (ρ t).val = true →
        ∃ (c' : ℕ) (hc' : c' < (pitRun A w (t + 1)).length),
          c' ≤ c ∧ (pitPrio A w t = 2 * e + 1 → e ≤ c → c' < c) ∧
          ((pitRun A w (t + 1))[c']'hc').2 = some i ∧
          memBoolSet ((pitRun A w (t + 1))[c']'hc').1 (ρ (t + 1)).val = true := by
      intro t ht c hc hpar_c hmem_c
      have hwf := pitRun_wf A w t
      obtain ⟨hi_t, _⟩ := hi_track t (by omega)
      obtain ⟨hi_t', hmem_i'⟩ := hi_track (t + 1) (by omega)
      have hp_t : 2 * e + 1 ≤ (pitStep A (pitRun A w t) (w t)).2 := by
        rw [← pitPrio_eq]; exact hT₀ t (by omega)
      obtain ⟨_, hga_i, _, hng_i, hni_i, _, hi_m, hlbl_i⟩ :=
        pitStep_stable_odd A hwf (w t) hp_t i hie hi_t
      obtain ⟨hm_len, hm_meta, hm_par, _, hm_mem⟩ := pitMerged_props A hwf (w t)
      have hc_m : c < (pitMerged A (pitRun A w t) (w t)).length := by omega
      have hc_br : c < (pitBranched A (pitRun A w t) (w t)).length := by
        rw [pitBranched_length]; omega
      have hbr_c : memBoolSet ((pitBranched A (pitRun A w t) (w t))[c]'hc_br).1
          (ρ (t + 1)).val = true := by
        rw [pitBranched_getElem_lt A (pitRun A w t) (w t) hc]
        exact (memBoolSet_nbaImgSet_iff A _ (w t) (ρ (t + 1)).val).mpr
          ⟨(ρ (t + 1)).isLt, ρ t, hmem_c, hstep t⟩
      have hpar_mc : ((pitMerged A (pitRun A w t) (w t))[c]'hc_m).2 = some i := by
        rw [(hm_meta c hc_m hc_br).2, pitBranched_getElem_lt A (pitRun A w t) (w t) hc]
        exact hpar_c
      have hmem_mi : memBoolSet ((pitMerged A (pitRun A w t) (w t)).getD i
          (emptyBoolSet A.numStates, none)).1 (ρ (t + 1)).val = true := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_m, Option.getD_some, ← hlbl_i]
        simp only [pitRun_succ] at hmem_i'
        exact hmem_i'
      have hex_j : ∃ (j : ℕ) (hj : j < (pitMerged A (pitRun A w t) (w t)).length),
          j ≤ c ∧ ((pitMerged A (pitRun A w t) (w t))[j]'hj).2 = some i ∧
          memBoolSet ((pitMerged A (pitRun A w t) (w t))[j]'hj).1 (ρ (t + 1)).val = true := by
        by_cases hmc : memBoolSet ((pitMerged A (pitRun A w t) (w t))[c]'hc_m).1
            (ρ (t + 1)).val = true
        · exact ⟨c, hc_m, le_rfl, hpar_mc, hmc⟩
        · have hnot_all : ¬ ∀ k (hk : k < c),
              ((pitMerged A (pitRun A w t) (w t))[k]'(lt_trans hk hc_m)).2 =
                ((pitMerged A (pitRun A w t) (w t))[c]'hc_m).2 →
              memBoolSet ((pitMerged A (pitRun A w t) (w t))[k]'(lt_trans hk hc_m)).1
                (ρ (t + 1)).val = false := by
            intro hall
            apply hmc
            rw [hm_mem c hc_m hc_br (ρ (t + 1)).val]
            exact ⟨hbr_c, (fun p hp => by rw [hpar_mc] at hp; cases hp; exact hmem_mi), hall⟩
          push Not at hnot_all
          obtain ⟨k, hk, hkp, hkmem⟩ := hnot_all
          rw [hpar_mc] at hkp
          exact ⟨k, lt_trans hk hc_m, Nat.le_of_lt hk, hkp, Bool.eq_true_of_not_eq_false hkmem⟩
      obtain ⟨j, hj_m, hj_le, hj_par, hj_mem⟩ := hex_j
      have hj_br : j < (pitBranched A (pitRun A w t) (w t)).length := by
        rw [pitBranched_length]; omega
      have hga_j : (pitGreenAncs A.numStates (pitMerged A (pitRun A w t) (w t))).getD j false =
          false := by
        rw [pitGreenAncs_getD A.numStates _ hm_par j hj_m, hj_par]
        dsimp only
        rw [hng_i, hga_i]
        rfl
      have hne_j : nonEmptyBoolSet ((pitMerged A (pitRun A w t) (w t)).getD j
          (emptyBoolSet A.numStates, none)).1 = true := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_m, Option.getD_some]
        exact (nonEmptyBoolSet_iff _).mpr
          ⟨(ρ (t + 1)).val, by rw [(hm_meta j hj_m hj_br).1]; exact (ρ (t + 1)).isLt, hj_mem⟩
      have hsurv_j : pitSurvives A.numStates (pitMerged A (pitRun A w t) (w t))
          (pitGreenAncs A.numStates (pitMerged A (pitRun A w t) (w t))) j = true := by
        rw [pitSurvives_iff]; exact ⟨hne_j, hga_j⟩
      obtain ⟨hlt, hget⟩ := pitStep_fst_getElem_pitNewIdx A (pitRun A w t) (w t) hj_m hsurv_j
      refine ⟨pitNewIdx _ j, by rw [pitRun_succ]; exact hlt,
        le_trans (pitNewIdx_le _ j) hj_le, ?_, ?_, ?_⟩
      · intro hpt hec
        by_cases hjlt : j < c
        · exact lt_of_le_of_lt (pitNewIdx_le _ j) hjlt
        · have hjc : j = c := by omega
          subst hjc
          have heq_lt : e < A.numStates := lt_of_le_of_lt hec
            (lt_of_lt_of_le hc (pitTreeWF_length_le hwf))
          have hpt' : (pitStep A (pitRun A w t) (w t)).2 = 2 * e + 1 := by
            rw [← pitPrio_eq]; exact hpt
          obtain ⟨_, hempty_e, hnsurv_e⟩ := pitStep_prio_eq_odd A hwf (w t) heq_lt hpt'
          rcases eq_or_lt_of_le hec with rfl | hlt_ec
          · rw [hempty_e] at hne_j; cases hne_j
          · exact pitNewIdx_lt_self_of_not_surv hlt_ec hnsurv_e
      · simp only [pitRun_succ]; rw [hget, hj_par]; simp [hni_i]
      · simp only [pitRun_succ]; rw [hget]; exact hj_mem
    let ChildAt (d : ℕ) :=
      { c : ℕ // ∃ hc : c < (pitRun A w (t₁ + 1 + d)).length,
        ((pitRun A w (t₁ + 1 + d))[c]'hc).2 = some i ∧
        memBoolSet ((pitRun A w (t₁ + 1 + d))[c]'hc).1 (ρ (t₁ + 1 + d)).val = true }
    let seq : ∀ d, ChildAt d := fun d =>
      Nat.rec
        ⟨Classical.choose hspawn, Classical.choose_spec hspawn⟩
        (fun m cur =>
          let h := htrack_step (t₁ + 1 + m) (by omega) cur.1 cur.2.choose
            cur.2.choose_spec.1 cur.2.choose_spec.2
          ⟨Classical.choose h,
            ⟨(Classical.choose_spec h).choose,
              (Classical.choose_spec h).choose_spec.2.2.1,
              (Classical.choose_spec h).choose_spec.2.2.2⟩⟩) d
    have hseq_dec : ∀ d, (seq (d + 1)).1 ≤ (seq d).1 := fun d => by
      dsimp only [seq]
      exact (Classical.choose_spec (htrack_step (t₁ + 1 + d) (by omega) (seq d).1
        (seq d).2.choose (seq d).2.choose_spec.1 (seq d).2.choose_spec.2)).choose_spec.1
    have hseq_drop : ∀ d, pitPrio A w (t₁ + 1 + d) = 2 * e + 1 → e ≤ (seq d).1 →
        (seq (d + 1)).1 < (seq d).1 := fun d => by
      dsimp only [seq]
      exact (Classical.choose_spec (htrack_step (t₁ + 1 + d) (by omega) (seq d).1
        (seq d).2.choose (seq d).2.choose_spec.1 (seq d).2.choose_spec.2)).choose_spec.2.1
    obtain ⟨dStar, hdStar⟩ := nat_antitone_stabilizes (f := fun d => (seq d).1) hseq_dec
    set cStar := (seq dStar).1
    have hi_lt_c : i < cStar := by
      obtain ⟨hc, hpar, _⟩ := (seq dStar).2
      exact (((pitTreeWF_iff _ _).mp (pitRun_wf A w (t₁ + 1 + dStar)) cStar hc).2.2.2.1 i hpar).1
    have hc_lt_e : cStar < e := by
      by_contra hge
      have hle_ec : e ≤ cStar := by omega
      obtain ⟨t, ht, hpt⟩ := hinf (t₁ + 1 + dStar)
      set d := t - (t₁ + 1)
      have hd_ge : d ≥ dStar := by omega
      have htd : t₁ + 1 + d = t := by omega
      have hfd : (seq d).1 = cStar := hdStar d hd_ge
      have hfd1 : (seq (d + 1)).1 = cStar := hdStar (d + 1) (by omega)
      have hdrop := hseq_drop d (by rw [htd]; exact hpt) (by omega)
      omega
    refine ⟨cStar, hi_lt_c, hc_lt_e, t₁ + 1 + dStar, by omega, fun t ht => ?_⟩
    set d := t - (t₁ + 1)
    have htd : t₁ + 1 + d = t := by omega
    have hfd : (seq d).1 = cStar := hdStar d (by omega)
    obtain ⟨hc, _, hmem⟩ := (seq d).2
    simp only [htd, hfd] at hc hmem
    exact ⟨hc, hmem⟩
  have hchain : ∀ k, ∃ i, k ≤ i ∧ i < e ∧ ∃ T ≥ T₀,
      ∀ t ≥ T, ∃ hi : i < (pitRun A w t).length,
        memBoolSet ((pitRun A w t)[i]'hi).1 (ρ t).val = true := by
    intro k
    induction k with
    | zero => exact ⟨0, le_rfl, by omega, T₀, le_rfl, fun t _ => hroot t⟩
    | succ k ih =>
      obtain ⟨i, hki, hie, T, hT, htr⟩ := ih
      obtain ⟨c, hic, hce, T', hT', htr'⟩ := hdescent i hie T hT htr
      exact ⟨c, by omega, hce, T', le_trans hT hT', htr'⟩
  obtain ⟨i, h1, h2, _⟩ := hchain e
  omega

/-- **Piterman Determinization Correctness**: a finite nondeterministic Büchi automaton `A`
accepts an infinite word `w` iff its Piterman compact Safra tree deterministic parity automaton
emits a min-even accepting priority sequence `pitPrio A w`. -/
theorem piterman_accepts_iff {α : Type*} (A : FinNBA α) (w : ℕ → α) :
    ParityAccepts (pitPrio A w) ↔ A.Accepts w :=
  ⟨piterman_sound A w, piterman_complete A w⟩

end Papers.arxiv_2207_09707
